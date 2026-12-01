const {
  default: makeWASocket,
  useMultiFileAuthState,
  downloadContentFromMessage,
  DisconnectReason,
  fetchLatestBaileysVersion,
  Browsers,
  generateWAMessageFromContent,
  getMediaKeys,
  prepareWAMessageMedia,
  proto,
} = require('@whiskeysockets/baileys');
const pino = require('pino');
const readline = require('readline');
const { exec } = require('child_process');
const { createCipheriv, createHash, createHmac, timingSafeEqual } = require('crypto');
const fs = require('fs');
const path = require('path');

const rl = readline.createInterface({
  input: process.stdin,
  output: process.stdout,
});
const ask = (q) => new Promise((res) => rl.question(q, res));

const pendingDisproportion = new Map();
const botSentMessages = new Map();
const MAX_STORED_BOT_MSGS = 100;
const MAX_LERTXT_CHARS = 4000;

const DEFAULT_ANIM_FPS = 15;
const DEFAULT_ANIM_DURATION = 6;
const DEFAULT_SOUND_VIDEO_DURATION = 6;
const MIN_FPS = 1;
const MAX_FPS = 30;
const MIN_DURATION = 1;
const MAX_DURATION = 20;
const MAX_AUDIO_DURATION = 60;
const TARGET_MAX_ANIM_BYTES = 520 * 1024;
const NETWORK_RETRIES = 2;

// Constantes do protocolo de figurinha sonora do WhatsApp (campo 134 -> 1 -> 26 -> 26)
const FIELD_STICKER = 26;
const FIELD_STICKER_AUDIO = 26;
const FIELD_SOUND_WRAPPER = 134;
const FIELD_FUTURE_PROOF_MESSAGE = 1;
const SIDECAR_CHUNK = 64 * 1024;
const SOUND_STICKER_BYTES = Symbol.for('dhx-js.sound-sticker-wrapper');

let sockGlobal = null;
let encoderInstalled = false;
let isStarting = false;
let reconnectTimer = null;
let cachedPhoneNumber = null;

process.on('unhandledRejection', (err) => {
  console.error('[unhandledRejection]', err?.message || err);
});

process.on('uncaughtException', (err) => {
  console.error('[uncaughtException]', err?.message || err);
});

function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

function isSocketOpen(sock) {
  return Boolean(sock?.ws?.isOpen || sock?.ws?.readyState === 1);
}

function isTransientNetworkError(err) {
  const msg = String(err?.message || err || '').toLowerCase();
  const status = err?.output?.statusCode;
  return (
    status === 428 ||
    status === 408 ||
    status === 503 ||
    msg.includes('connection closed') ||
    msg.includes('timed out') ||
    msg.includes('precondition required') ||
    msg.includes('socket') ||
    msg.includes('etimedout') ||
    msg.includes('econnreset')
  );
}

async function withRetry(fn, retries = NETWORK_RETRIES, delayMs = 1500) {
  let lastErr;
  for (let attempt = 0; attempt <= retries; attempt++) {
    try {
      return await fn();
    } catch (err) {
      lastErr = err;
      if (attempt < retries && isTransientNetworkError(err)) {
        console.warn(`[rede] Falha temporária (tentativa ${attempt + 1}/${retries}), tentando de novo...`);
        await sleep(delayMs * (attempt + 1));
        continue;
      }
      throw err;
    }
  }
  throw lastErr;
}

function cleanupTempFiles() {
  try {
    const files = fs.readdirSync(__dirname);
    for (const file of files) {
      if (
        /^(in_|out_|vid_|vid_snd_|out_snd_|chk_)/.test(file) &&
        /\.(img|webp|mp4|ogg|png)$/i.test(file)
      ) {
        fs.unlinkSync(path.join(__dirname, file));
      }
    }
  } catch (_) {}
}

function varint(value) {
  const bytes = [];
  do {
    let byte = value % 128;
    value = Math.floor(value / 128);
    if (value) byte |= 0x80;
    bytes.push(byte);
  } while (value);
  return Buffer.from(bytes);
}

function lengthField(field, payload) {
  return Buffer.concat([varint(field * 8 + 2), varint(payload.length), payload]);
}

function buildSoundStickerWrapper(sticker, audio) {
  const stickerBytes = Buffer.concat([
    proto.Message.StickerMessage.encode(sticker).finish(),
    lengthField(FIELD_STICKER_AUDIO, proto.Message.AudioMessage.encode(audio).finish()),
  ]);
  const innerMessage = lengthField(FIELD_STICKER, stickerBytes);
  return lengthField(FIELD_FUTURE_PROOF_MESSAGE, innerMessage);
}

function installSoundStickerEncoder() {
  if (encoderInstalled) return;
  const original = proto.Message.encode;
  proto.Message.encode = function encode(message, writer) {
    const wrapper = message?.[SOUND_STICKER_BYTES];
    if (!wrapper) return original.call(proto.Message, message, writer);
    const { stickerMessage: _visibleOnlyToBaileys, ...rest } = message;
    const out = original.call(proto.Message, rest, writer);
    out.uint32(FIELD_SOUND_WRAPPER * 8 + 2).bytes(wrapper);
    return out;
  };
  encoderInstalled = true;
}

async function createStreamingSidecar(audio, mediaKey, fileEncSha256) {
  const { iv, cipherKey, macKey } = await getMediaKeys(Buffer.from(mediaKey), 'audio');
  if (!iv || !cipherKey || !macKey) {
    throw new Error('Não consegui derivar as chaves do áudio.');
  }
  const cipher = createCipheriv('aes-256-cbc', cipherKey, iv);
  const encrypted = Buffer.concat([cipher.update(audio), cipher.final()]);
  const mac = createHmac('sha256', macKey).update(iv).update(encrypted).digest().subarray(0, 10);
  const hash = createHash('sha256').update(encrypted).update(mac).digest();

  if (hash.length !== fileEncSha256.length || !timingSafeEqual(hash, Buffer.from(fileEncSha256))) {
    throw new Error('O áudio cifrado não confere com o upload.');
  }

  const parts = [];
  for (let start = 0; start < encrypted.length; start += SIDECAR_CHUNK) {
    const previous = start === 0 ? iv : encrypted.subarray(start - 16, start);
    const chunk = encrypted.subarray(start, start + SIDECAR_CHUNK);
    parts.push(createHmac('sha256', macKey).update(previous).update(chunk).digest().subarray(0, 10));
  }
  return Buffer.concat(parts);
}

async function uploadStickerAudio(socket, audioBuffer, seconds = 1) {
  if (!isSocketOpen(socket)) throw new Error('Connection Closed antes do upload do áudio');
  const uploadOptions = {
    upload: socket.waUploadToServer,
    mediaUploadTimeoutMs: 90_000,
  };
  const sound = await withRetry(() =>
    prepareWAMessageMedia(
      { audio: audioBuffer, mimetype: 'audio/ogg; codecs=opus', seconds },
      uploadOptions
    )
  );
  const audioMessage = sound.audioMessage;
  if (!audioMessage?.mediaKey || !audioMessage.fileEncSha256) {
    throw new Error('Falha ao preparar o áudio da figurinha.');
  }
  audioMessage.streamingSidecar = await createStreamingSidecar(
    audioBuffer,
    audioMessage.mediaKey,
    audioMessage.fileEncSha256
  );
  return audioMessage;
}

async function sendNativeSoundSticker(socket, jid, { sticker, audio, audioSeconds, quoted }) {
  if (!isSocketOpen(socket)) throw new Error('Connection Closed antes do envio');
  const uploadOptions = {
    upload: socket.waUploadToServer,
    mediaUploadTimeoutMs: 90_000,
  };

  const safeSeconds = Math.max(1, Number(audioSeconds) || 1);

  let visual;
  try {
    visual = await withRetry(() =>
      prepareWAMessageMedia(
        { sticker, isAnimated: true, width: 512, height: 512 },
        uploadOptions
      )
    );
  } catch (err) {
    throw new Error(`Falha no upload do WebP: ${err?.message || err}`);
  }

  let audioMessage;
  try {
    audioMessage = await uploadStickerAudio(socket, audio, safeSeconds);
  } catch (err) {
    throw new Error(`Falha no upload do áudio: ${err?.message || err}`);
  }

  if (!visual?.stickerMessage) {
    throw new Error('Falha ao preparar o WebP da figurinha.');
  }
  if (!isSocketOpen(socket)) throw new Error('Connection Closed após upload das mídias');

  audioMessage.seconds = safeSeconds;

  const userJid =
    socket.user?.id ||
    `${socket.authState?.creds?.me?.id?.split(':')[0]}@s.whatsapp.net`;

  const message = generateWAMessageFromContent(jid, visual, {
    userJid,
    quoted,
  });
  const content = message.message;
  if (!content?.stickerMessage || !message.key?.id) {
    throw new Error('Falha ao montar a mensagem da figurinha sonora.');
  }

  content.stickerMessage.isAnimated = true;
  content[SOUND_STICKER_BYTES] = buildSoundStickerWrapper(content.stickerMessage, audioMessage);

  installSoundStickerEncoder();
  try {
    await withRetry(() =>
      socket.relayMessage(jid, content, { messageId: message.key.id })
    );
  } catch (err) {
    throw new Error(`Falha no relayMessage: ${err?.message || err}`);
  }

  recordBotMessage(message);
  return message;
}

function recordBotMessage(sentMsg) {
  const key = sentMsg?.key;
  if (!key?.remoteJid || !key?.id) return;

  const chatJid = key.remoteJid;
  const list = botSentMessages.get(chatJid) || [];
  list.push({
    remoteJid: chatJid,
    fromMe: true,
    id: key.id,
    participant: key.participant,
  });

  if (list.length > MAX_STORED_BOT_MSGS) {
    list.splice(0, list.length - MAX_STORED_BOT_MSGS);
  }
  botSentMessages.set(chatJid, list);
}

async function sendTracked(sock, jid, content, options = {}) {
  if (!isSocketOpen(sock)) {
    throw new Error('Connection Closed');
  }
  const sent = await withRetry(() => sock.sendMessage(jid, content, options));
  recordBotMessage(sent);
  return sent;
}

async function safeSend(sock, jid, content, options = {}) {
  try {
    return await sendTracked(sock, jid, content, options);
  } catch (err) {
    console.warn(`[envio] Não foi possível enviar mensagem (${err?.message || err})`);
    return null;
  }
}

function runCmd(cmd) {
  return new Promise((resolve, reject) => {
    exec(cmd, { maxBuffer: 1024 * 1024 * 30 }, (err, stdout, stderr) => {
      if (err) reject(new Error(stderr || err.message));
      else resolve({ stdout, stderr });
    });
  });
}

async function streamToBuffer(stream) {
  const chunks = [];
  for await (const chunk of stream) {
    chunks.push(chunk);
  }
  return Buffer.concat(chunks);
}

function getImageDimensions(inputPath) {
  return new Promise((resolve, reject) => {
    const cmd = `ffprobe -v error -select_streams v:0 -show_entries stream=width,height -of csv=p=0 "${inputPath}"`;
    exec(cmd, (err, stdout) => {
      if (err) return reject(err);
      const [w, h] = stdout.trim().split(',').map(Number);
      if (!w || !h) return reject(new Error('Dimensões inválidas'));
      resolve({ width: w, height: h });
    });
  });
}

async function getMediaDurationSec(inputPath) {
  return new Promise((resolve) => {
    const cmd = `ffprobe -v error -show_entries format=duration -of default=noprint_wrappers=1:nokey=1 "${inputPath}"`;
    exec(cmd, (err, stdout) => {
      if (err) return resolve(null);
      const sec = parseFloat(stdout.trim());
      if (!Number.isFinite(sec) || sec <= 0) return resolve(null);
      resolve(sec);
    });
  });
}

function isVeryDisproportionate(width, height) {
  const ratio = Math.max(width / height, height / width);
  return ratio >= 1.75;
}

function clamp(val, min, max) {
  return Math.min(max, Math.max(min, val));
}

function parseStickerOptions(rawArg = '') {
  const normalized = rawArg
    .trim()
    .toLowerCase()
    .normalize('NFD')
    .replace(/[\u0300-\u036f]/g, '');

  let fps = DEFAULT_ANIM_FPS;
  let duration = DEFAULT_ANIM_DURATION;

  let leftover = normalized;

  const fpsMatch = leftover.match(/\bfps\s*=?\s*(\d{1,2})\b/);
  if (fpsMatch) {
    fps = clamp(parseInt(fpsMatch[1], 10), MIN_FPS, MAX_FPS);
    leftover = leftover.replace(fpsMatch[0], ' ');
  }

  const timeMatch = leftover.match(/\b(?:tempo|duracao|t|seg|s)\s*=?\s*(\d{1,2})(?:s)?\b/);
  if (timeMatch) {
    duration = clamp(parseInt(timeMatch[1], 10), MIN_DURATION, MAX_DURATION);
    leftover = leftover.replace(timeMatch[0], ' ');
  }

  const clean = leftover.replace(/\s+/g, ' ').trim();
  let mode = 'square';

  if (!clean || clean === 'quadrado' || clean === 'animada') mode = 'square';
  else if (clean === '1' || clean === 'esticar' || clean === 'esticada' || clean === 'esticado') mode = 'stretch';
  else if (clean === '2' || clean === 'preencher' || clean === 'preenchido' || clean === 'preenchida') mode = 'fill';
  else if (clean === '3' || clean === 'recortar' || clean === 'cortar') mode = 'crop';
  else if (clean === 'sem fundo' || clean === 'semfundo' || clean === 'transparente') mode = 'nobg';

  return {
    mode,
    fps,
    duration,
    hasExplicitMode: clean.length > 0,
  };
}

// Parser para !ssom [modelo] [fps] [duração_vídeo] [duração_áudio]
// Padrão: quadrado, 15 FPS, vídeo 6s, áudio completo (null)
function parseSoundStickerArgs(rawArg = '') {
  const normalized = rawArg
    .trim()
    .toLowerCase()
    .normalize('NFD')
    .replace(/[\u0300-\u036f]/g, '');

  let mode = 'square';
  let fps = DEFAULT_ANIM_FPS;
  let videoDuration = DEFAULT_SOUND_VIDEO_DURATION;
  let audioDuration = null;

  if (!normalized) {
    return { mode, fps, videoDuration, audioDuration };
  }

  const tokens = normalized.split(/\s+/).filter(Boolean);
  const numbers = [];

  for (const token of tokens) {
    if (token === 'esticado' || token === 'esticada' || token === 'esticar') {
      mode = 'stretch';
    } else if (token === 'quadrado' || token === 'padrao' || token === 'normal') {
      mode = 'square';
    } else if (/^\d+(?:s)?$/.test(token)) {
      const num = parseInt(token.replace(/s$/, ''), 10);
      if (Number.isInteger(num) && num > 0) numbers.push(num);
    }
  }

  if (numbers.length >= 1) fps = clamp(numbers[0], MIN_FPS, MAX_FPS);
  if (numbers.length >= 2) videoDuration = clamp(numbers[1], MIN_DURATION, MAX_DURATION);
  if (numbers.length >= 3) audioDuration = clamp(numbers[2], MIN_DURATION, MAX_AUDIO_DURATION);

  return { mode, fps, videoDuration, audioDuration };
}

async function tryRemoveBg(inputPath, outputPath) {
  try {
    await runCmd(`rembg i "${inputPath}" "${outputPath}"`);
    return fs.existsSync(outputPath);
  } catch (_) {
    return false;
  }
}

async function imageToSticker(inputPath, outputPath, mode = 'square') {
  let sourcePath = inputPath;
  const tempBgRemoved = `${inputPath}_nobg.png`;

  try {
    if (mode === 'nobg') {
      const ok = await tryRemoveBg(inputPath, tempBgRemoved);
      if (ok) sourcePath = tempBgRemoved;
    }

    let vf = '';
    if (mode === 'stretch') {
      vf = 'format=rgba,scale=512:512';
    } else if (mode === 'fill' || mode === 'crop' || mode === 'square') {
      vf =
        'format=rgba,scale=512:512:force_original_aspect_ratio=increase,crop=512:512:(iw-512)/2:(ih-512)/2';
    } else if (mode === 'nobg') {
      vf =
        'format=rgba,scale=512:512:force_original_aspect_ratio=decrease,pad=512:512:(ow-iw)/2:(oh-ih)/2:color=0x00000000@0';
    } else {
      vf =
        'format=rgba,scale=512:512:force_original_aspect_ratio=increase,crop=512:512:(iw-512)/2:(ih-512)/2';
    }

    await runCmd(`ffmpeg -y -i "${sourcePath}" -vf "${vf}" "${outputPath}"`);
  } finally {
    if (fs.existsSync(tempBgRemoved)) fs.unlinkSync(tempBgRemoved);
  }
}

async function encodeWebpPass(inputPath, outputPath, mode, fps, duration, size, quality) {
  const scalePart =
    mode === 'stretch'
      ? `scale=${size}:${size}:flags=lanczos`
      : `scale=${size}:${size}:force_original_aspect_ratio=increase:flags=lanczos,crop=${size}:${size}:(iw-${size})/2:(ih-${size})/2`;

  const vf = `fps=${fps},${scalePart}`;

  const cmd = [
    `ffmpeg -y -t ${duration} -i`,
    `"${inputPath}"`,
    '-vf',
    `"${vf}"`,
    `-c:v libwebp -f webp -loop 0 -preset default -an -vsync 0 -q:v ${quality} -compression_level 5`,
    `"${outputPath}"`,
  ].join(' ');

  await runCmd(cmd);
}

async function videoToAnimatedSticker(
  inputPath,
  outputPath,
  mode = 'square',
  fps = DEFAULT_ANIM_FPS,
  duration = DEFAULT_ANIM_DURATION,
  targetMaxBytes = TARGET_MAX_ANIM_BYTES
) {
  const safeFps = clamp(Number(fps) || DEFAULT_ANIM_FPS, MIN_FPS, MAX_FPS);
  const safeDuration = clamp(Number(duration) || DEFAULT_ANIM_DURATION, MIN_DURATION, MAX_DURATION);

  const candidates = [
    { size: 512, quality: 45 },
    { size: 384, quality: 32 },
    { size: 320, quality: 24 },
  ];

  let lastMeta = { size: 512, quality: 32, bytes: 0 };

  for (const cand of candidates) {
    await encodeWebpPass(
      inputPath,
      outputPath,
      mode,
      safeFps,
      safeDuration,
      cand.size,
      cand.quality
    );

    if (!fs.existsSync(outputPath) || fs.statSync(outputPath).size === 0) {
      throw new Error('Arquivo WebP animado não foi gerado');
    }

    const bytes = fs.statSync(outputPath).size;
    lastMeta = { size: cand.size, quality: cand.quality, bytes };

    if (bytes <= targetMaxBytes) {
      return lastMeta;
    }
  }

  return lastMeta;
}

async function extractVideoAudioToOpus(inputPath, outputOggPath, audioDurationSec = null) {
  try {
    let cmd;
    if (audioDurationSec === null || audioDurationSec === undefined) {
      cmd = [
        `ffmpeg -y -i "${inputPath}"`,
        '-vn -map 0:a:0 -c:a libopus -ar 48000 -ac 1 -b:a 48k -vbr on -application audio',
        `"${outputOggPath}"`,
      ].join(' ');
    } else {
      const targetSec = clamp(Number(audioDurationSec), MIN_DURATION, MAX_AUDIO_DURATION);
      cmd = [
        `ffmpeg -y -stream_loop -1 -i "${inputPath}"`,
        `-t ${targetSec} -vn -map 0:a:0 -c:a libopus -ar 48000 -ac 1 -b:a 48k -vbr on -application audio`,
        `"${outputOggPath}"`,
      ].join(' ');
    }

    await runCmd(cmd);
    if (!fs.existsSync(outputOggPath) || fs.statSync(outputOggPath).size <= 200) {
      return { ok: false, seconds: 1 };
    }

    const probedSec = await getMediaDurationSec(outputOggPath);
    const finalSeconds = Math.max(
      1,
      Math.ceil(audioDurationSec !== null ? audioDurationSec : probedSec || DEFAULT_ANIM_DURATION)
    );

    return { ok: true, seconds: finalSeconds };
  } catch (_) {
    return { ok: false, seconds: 1 };
  }
}

function getMessageText(message) {
  if (!message) return '';
  return (
    message.conversation ||
    message.extendedTextMessage?.text ||
    message.imageMessage?.caption ||
    message.videoMessage?.caption ||
    ''
  );
}

function getQuotedContent(msg) {
  const ctx = msg.message?.extendedTextMessage?.contextInfo;
  const quoted = ctx?.quotedMessage;
  if (!quoted) return { quoted: null, stanzaId: null, participant: null, fromMe: false };

  const unwrapped =
    quoted.viewOnceMessage?.message ||
    quoted.viewOnceMessageV2?.message ||
    quoted;

  const botJid = sockGlobal?.user?.id?.split(':')[0];
  const rawParticipant = ctx?.participant || '';
  const participantNumber = rawParticipant.split('@')[0].split(':')[0];

  return {
    quoted: unwrapped,
    stanzaId: ctx?.stanzaId || null,
    participant: rawParticipant || null,
    fromMe: Boolean(botJid && participantNumber === botJid),
  };
}

function prettyBox(title, lines) {
  return [
    `✨ *${title}* ✨`,
    '━━━━━━━━━━━━━━━━━━━━',
    ...lines,
    '━━━━━━━━━━━━━━━━━━━━',
  ].join('\n');
}

function buildMenuText(userName) {
  return [
    '- 👾 DHX.js v2‼️',
    '--------------------------',
    `> 👋 • Olá, @${userName}!`,
    '--------------------------',
    '',
    '- 🎭 `𝙼𝙴𝙽𝚄 𝚂𝚃𝙸𝙲𝙺𝙴𝚁`',
    '',
    '> • !s',
    '> • !s esticada',
    '> • !s preenchido',
    '> • !s sem fundo',
    '> • !s animada (MP4)',
    '> • !s fps=20 tempo=6',
    '> • !ssom [modelo] [fps] [vid] [som]',
    '> • !lertxt (ler .TXT)',
    '> • !limpar (grupo)',
    '> • !limparbot (apagar msgs do bot)',
  ].join('\n');
}

async function createAndSendStickerFromImage(sock, from, msg, imageMsg, mode = 'square') {
  const stamp = `${Date.now()}_${Math.floor(Math.random() * 1000)}`;
  const tempIn = path.join(__dirname, `in_${stamp}.img`);
  const tempOut = path.join(__dirname, `out_${stamp}.webp`);

  try {
    const stream = await downloadContentFromMessage(imageMsg, 'image');
    const buffer = await streamToBuffer(stream);
    fs.writeFileSync(tempIn, buffer);

    await imageToSticker(tempIn, tempOut, mode);
    const stickerBuffer = fs.readFileSync(tempOut);

    return await sendTracked(sock, from, { sticker: stickerBuffer }, { quoted: msg });
  } finally {
    if (fs.existsSync(tempIn)) fs.unlinkSync(tempIn);
    if (fs.existsSync(tempOut)) fs.unlinkSync(tempOut);
  }
}

async function createAndSendAnimatedStickerFromVideo(
  sock,
  from,
  msg,
  videoMsg,
  mode = 'square',
  fps = DEFAULT_ANIM_FPS,
  duration = DEFAULT_ANIM_DURATION
) {
  const stamp = `${Date.now()}_${Math.floor(Math.random() * 1000)}`;
  const tempIn = path.join(__dirname, `vid_${stamp}.mp4`);
  const tempOut = path.join(__dirname, `out_${stamp}.webp`);

  try {
    const stream = await downloadContentFromMessage(videoMsg, 'video');
    const buffer = await streamToBuffer(stream);
    fs.writeFileSync(tempIn, buffer);

    const meta = await videoToAnimatedSticker(tempIn, tempOut, mode, fps, duration);
    const stickerBuffer = fs.readFileSync(tempOut);

    console.log(
      `[animada v2] ${mode} | ${fps}fps | ${duration}s | ${meta.size}px q=${meta.quality} | ${stickerBuffer.length} bytes`
    );

    return await sendTracked(
      sock,
      from,
      { sticker: stickerBuffer, isAnimated: true },
      { quoted: msg }
    );
  } finally {
    if (fs.existsSync(tempIn)) fs.unlinkSync(tempIn);
    if (fs.existsSync(tempOut)) fs.unlinkSync(tempOut);
  }
}

async function createAndSendSoundStickerFromVideo(
  sock,
  from,
  msg,
  videoMsg,
  {
    mode = 'square',
    fps = DEFAULT_ANIM_FPS,
    videoDuration = DEFAULT_SOUND_VIDEO_DURATION,
    audioDuration = null,
  }
) {
  const stamp = `${Date.now()}_${Math.floor(Math.random() * 1000)}`;
  const tempIn = path.join(__dirname, `vid_snd_${stamp}.mp4`);
  const tempWebp = path.join(__dirname, `out_snd_${stamp}.webp`);
  const tempOgg = path.join(__dirname, `out_snd_${stamp}.ogg`);

  try {
    const stream = await downloadContentFromMessage(videoMsg, 'video');
    const buffer = await streamToBuffer(stream);
    fs.writeFileSync(tempIn, buffer);

    const meta = await videoToAnimatedSticker(tempIn, tempWebp, mode, fps, videoDuration);
    const audioResult = await extractVideoAudioToOpus(tempIn, tempOgg, audioDuration);

    const stickerBuffer = fs.readFileSync(tempWebp);

    if (audioResult.ok && isSocketOpen(sock)) {
      try {
        const audioBuffer = fs.readFileSync(tempOgg);
        await sendNativeSoundSticker(sock, from, {
          sticker: stickerBuffer,
          audio: audioBuffer,
          audioSeconds: audioResult.seconds,
          quoted: msg,
        });
        console.log(
          `[ssom v2] animada COM som (${mode} | ${fps}fps | vid=${videoDuration}s | som=${audioResult.seconds}s | ${meta.size}px q=${meta.quality} | ${stickerBuffer.length} bytes)`
        );
        return { withSound: true, audioSeconds: audioResult.seconds };
      } catch (soundErr) {
        console.error(
          'Falha ao enviar com som, caindo para figurinha animada normal:',
          soundErr?.message || soundErr
        );
      }
    }

    if (isSocketOpen(sock)) {
      try {
        await sendTracked(
          sock,
          from,
          { sticker: stickerBuffer, isAnimated: true },
          { quoted: msg }
        );
        console.log(`[ssom v2] animada SEM som (${mode} | ${fps}fps | vid=${videoDuration}s)`);
      } catch (fallbackErr) {
        console.error('Falha no fallback sem som:', fallbackErr?.message || fallbackErr);
      }
    }
    return { withSound: false, audioSeconds: 0 };
  } finally {
    if (fs.existsSync(tempIn)) fs.unlinkSync(tempIn);
    if (fs.existsSync(tempWebp)) fs.unlinkSync(tempWebp);
    if (fs.existsSync(tempOgg)) fs.unlinkSync(tempOgg);
  }
}

function scheduleReconnect(delayMs = 3000) {
  if (reconnectTimer) return;
  reconnectTimer = setTimeout(() => {
    reconnectTimer = null;
    startBot();
  }, delayMs);
}

async function startBot() {
  if (isStarting) return;
  isStarting = true;
  cleanupTempFiles();

  try {
    const { state, saveCreds } = await useMultiFileAuthState('./auth_info');
    const { version } = await fetchLatestBaileysVersion();

    if (!state.creds.registered && !cachedPhoneNumber) {
      const rawNumber = await ask(
        'Digite o número do WhatsApp com DDI e DDD (ex: 5521999999999): '
      );
      const digits = rawNumber.replace(/\D/g, '');
      if (digits.length < 10) {
        throw new Error('Número inválido. Informe DDI + DDD + número (apenas dígitos).');
      }
      cachedPhoneNumber = digits;
    }

    const sock = makeWASocket({
      version,
      auth: state,
      logger: pino({ level: 'silent' }),
      browser: Browsers.ubuntu('Chrome'),
      printQRInTerminal: false,
      connectTimeoutMs: 60_000,
      defaultQueryTimeoutMs: 60_000,
      keepAliveIntervalMs: 25_000,
    });

    sockGlobal = sock;
    let pairingRequested = false;

    sock.ev.on('creds.update', saveCreds);

    sock.ev.on('connection.update', async ({ connection, lastDisconnect, qr }) => {
      if (
        !sock.authState.creds.registered &&
        !pairingRequested &&
        cachedPhoneNumber &&
        (qr || connection === 'connecting')
      ) {
        pairingRequested = true;
        try {
          await sleep(1500);
          if (!isSocketOpen(sock)) {
            pairingRequested = false;
            return;
          }
          const code = await sock.requestPairingCode(cachedPhoneNumber);
          const formatted = code?.match(/.{1,4}/g)?.join('-') || code;
          console.log(`\nCódigo de pareamento: ${formatted}`);
          console.log(
            'No WhatsApp: Dispositivos conectados > Conectar dispositivo > Conectar com número de telefone.\n'
          );
        } catch (err) {
          pairingRequested = false;
          console.error('Erro ao solicitar código de pareamento:', err?.message || err);
        }
      }

      if (connection === 'close') {
        pairingRequested = false;
        isStarting = false;
        const statusCode = lastDisconnect?.error?.output?.statusCode;
        const reason = lastDisconnect?.error?.message || 'Desconhecido';
        const shouldReconnect = statusCode !== DisconnectReason.loggedOut;

        console.log(
          `Conexão encerrada (${statusCode || 'sem código'}: ${reason}). Reconectar:`,
          shouldReconnect
        );
        if (shouldReconnect) {
          scheduleReconnect(statusCode === 428 ? 4000 : 2500);
        }
      } else if (connection === 'open') {
        isStarting = false;
        console.log('DHX.js v2 conectado com sucesso!');
        try {
          rl.close();
        } catch (_) {}
      }
    });

    sock.ev.on('messages.upsert', async ({ messages, type }) => {
      if (type !== 'notify') return;
      const msg = messages[0];
      if (!msg?.message) return;

      const from = msg.key.remoteJid;
      const isGroup = from.endsWith('@g.us');
      const body = getMessageText(msg.message).trim();
      const lowerBody = body.toLowerCase();
      const { quoted, stanzaId, participant, fromMe } = getQuotedContent(msg);

      const senderJid = msg.key.fromMe
        ? sock.user?.id
        : msg.key.participant || from;
      const senderNumber = (senderJid || '').split('@')[0].split(':')[0];

      if (stanzaId && pendingDisproportion.has(stanzaId) && ['1', '2', '3'].includes(lowerBody)) {
        const pending = pendingDisproportion.get(stanzaId);
        pendingDisproportion.delete(stanzaId);

        const modeMap = { '1': 'stretch', '2': 'fill', '3': 'crop' };
        const chosenMode = modeMap[lowerBody] || pending.mode || 'square';

        try {
          await safeSend(
            sock,
            from,
            {
              text: prettyBox('FIGURINHA QUADRADA', [
                '🎨 Aplicando a opção escolhida...',
                '⏳ Já já sai do forno!',
              ]),
            },
            { quoted: msg }
          );
          await createAndSendStickerFromImage(sock, from, msg, pending.imageMsg, chosenMode);
        } catch (err) {
          console.error(err?.message || err);
          await safeSend(
            sock,
            from,
            {
              text: prettyBox('OPS!', [
                '❌ Não consegui gerar a figurinha com essa opção.',
              ]),
            },
            { quoted: msg }
          );
        }
        return;
      }

      if (lowerBody === '!menu') {
        const contactRecord =
          sock.store?.contacts?.[senderJid] ||
          sock.store?.contacts?.[`${senderNumber}@s.whatsapp.net`];
        const displayName =
          contactRecord?.name ||
          contactRecord?.notify ||
          msg.pushName ||
          'Usuário';
        const targetMentionJid = senderNumber ? `${senderNumber}@s.whatsapp.net` : from;
        const text = buildMenuText(displayName);

        await safeSend(
          sock,
          from,
          {
            text,
            mentions: [targetMentionJid],
          },
          { quoted: msg }
        );
        return;
      }

      if (lowerBody === '!ssom' || lowerBody.startsWith('!ssom ')) {
        const rawArg = body.replace(/^!ssom/i, '').trim();
        const opts = parseSoundStickerArgs(rawArg);
        const qVideo = quoted?.videoMessage || msg.message?.videoMessage;

        if (!qVideo) {
          await safeSend(
            sock,
            from,
            {
              text: prettyBox('COMO USAR !SSOM', [
                '🔊 Responda um *vídeo* com *!ssom* (padrão: 15 FPS + áudio completo)',
                '• Opcional: *!ssom [modelo] [fps] [dur_video] [dur_som]*',
                '• Modelo: *quadrado* ou *esticado*',
              ]),
            },
            { quoted: msg }
          );
          return;
        }

        const modeloLabel = opts.mode === 'stretch' ? 'esticado' : 'quadrado';
        const somLabel = opts.audioDuration === null ? 'completo' : `${opts.audioDuration}s`;

        try {
          await safeSend(
            sock,
            from,
            {
              text: prettyBox('FIGURINHA ANIMADA C/ SOM', [
                `🔊 ${modeloLabel} • ${opts.fps} FPS • vídeo ${opts.videoDuration}s • áudio ${somLabel}...`,
              ]),
            },
            { quoted: msg }
          );

          const res = await createAndSendSoundStickerFromVideo(
            sock,
            from,
            msg,
            qVideo,
            opts
          );

          if (!res.withSound && isSocketOpen(sock)) {
            await safeSend(
              sock,
              from,
              {
                text: prettyBox('AVISO', [
                  '🔇 Sem áudio extraído ou rede instável — verifique o vídeo ou tente novamente.',
                ]),
              },
              { quoted: msg }
            );
          }
        } catch (err) {
          console.error(err?.message || err);
          await safeSend(
            sock,
            from,
            {
              text: prettyBox('ERRO NO !SSOM', [
                '❌ Não consegui criar a figurinha sonora desse vídeo.',
              ]),
            },
            { quoted: msg }
          );
        }
        return;
      }

      if (lowerBody === '!limparbot' || lowerBody.startsWith('!limparbot ')) {
        if (quoted && stanzaId && fromMe) {
          try {
            await safeSend(sock, from, {
              delete: {
                remoteJid: from,
                fromMe: true,
                id: stanzaId,
              },
            });
            const list = botSentMessages.get(from) || [];
            botSentMessages.set(
              from,
              list.filter((item) => item.id !== stanzaId)
            );
          } catch (err) {
            console.error(err?.message || err);
          }
          return;
        }

        const argNum = parseInt(lowerBody.replace(/^!limparbot/i, '').trim(), 10);
        const list = botSentMessages.get(from) || [];

        if (!list.length) {
          await safeSend(
            sock,
            from,
            {
              text: prettyBox('NADA PARA LIMPAR', [
                '🤖 Não há mensagens recentes do bot registradas neste chat.',
              ]),
            },
            { quoted: msg }
          );
          return;
        }

        const countToDelete =
          Number.isInteger(argNum) && argNum > 0
            ? Math.min(argNum, list.length)
            : list.length;

        const targets = list.splice(list.length - countToDelete, countToDelete);
        botSentMessages.set(from, list);

        let deletedCount = 0;
        for (const targetKey of targets) {
          const ok = await safeSend(sock, from, { delete: targetKey });
          if (ok) deletedCount++;
        }

        await safeSend(
          sock,
          from,
          {
            text: prettyBox('MENSAGENS DO BOT LIMPAS', [
              `🧹 Apaguei *${deletedCount}* mensagem(ns) enviada(s) pelo bot.`,
            ]),
          },
          { quoted: msg }
        );
        return;
      }

      if (lowerBody === '!limpar' || lowerBody.startsWith('!limpar ')) {
        if (!isGroup) {
          await safeSend(
            sock,
            from,
            {
              text: prettyBox('APENAS EM GRUPO', [
                '👥 O comando *!limpar* só funciona dentro de grupos.',
              ]),
            },
            { quoted: msg }
          );
          return;
        }

        const arg = lowerBody.replace(/^!limpar/i, '').trim();

        if (quoted && stanzaId) {
          const ok = await safeSend(sock, from, {
            delete: {
              remoteJid: from,
              fromMe,
              id: stanzaId,
              participant: fromMe ? undefined : participant || undefined,
            },
          });
          if (!ok) {
            await safeSend(
              sock,
              from,
              {
                text: prettyBox('ERRO AO APAGAR', [
                  '❌ Não consegui apagar a mensagem. Veja se o bot é *ADM* do grupo.',
                ]),
              },
              { quoted: msg }
            );
          }
          return;
        }

        const timerMap = {
          '24h': 86400,
          '1d': 86400,
          '7d': 604800,
          '90d': 7776000,
          'off': 0,
          'desligar': 0,
        };

        if (arg in timerMap) {
          const ok = await safeSend(sock, from, {
            disappearingMessagesInChat: timerMap[arg],
          });
          await safeSend(
            sock,
            from,
            {
              text: ok
                ? prettyBox('MENSAGENS TEMPORÁRIAS', [
                    timerMap[arg] === 0
                      ? '🔓 Mensagens temporárias desativadas no grupo.'
                      : `⏳ Mensagens temporárias ativadas (*${arg}*).`,
                  ])
                : prettyBox('SEM PERMISSÃO', [
                    '❌ O WhatsApp exige que o bot seja *ADM* para alterar mensagens temporárias.',
                  ]),
            },
            { quoted: msg }
          );
          return;
        }

        await safeSend(
          sock,
          from,
          {
            text: prettyBox('LIMPAR NO GRUPO', [
              'ℹ️ O WhatsApp não permite apagar *todo o histórico antigo* de uma vez via bot.',
              '• Responda uma mensagem com *!limpar* para apagar ela.',
              '• Use *!limpar 24h*, *!limpar 7d*, *!limpar 90d* ou *!limpar off* para mensagens temporárias.',
            ]),
          },
          { quoted: msg }
        );
        return;
      }

      if (lowerBody === '!lertxt') {
        const quotedDoc = quoted?.documentMessage;
        const fileName = (quotedDoc?.fileName || '').toLowerCase();
        const mimeType = (quotedDoc?.mimetype || '').toLowerCase();
        const looksLikeText =
          fileName.endsWith('.txt') ||
          fileName.endsWith('.md') ||
          fileName.endsWith('.log') ||
          fileName.endsWith('.csv') ||
          mimeType.startsWith('text/');

        if (!quotedDoc || !looksLikeText) {
          await safeSend(
            sock,
            from,
            {
              text: prettyBox('COMO USAR !LERTXT', [
                '📄 Envie um arquivo *.txt* e *responda* ele com *!lertxt*.',
              ]),
            },
            { quoted: msg }
          );
          return;
        }

        try {
          const stream = await downloadContentFromMessage(quotedDoc, 'document');
          const buffer = await streamToBuffer(stream);
          let content = buffer.toString('utf8').replace(/\r\n/g, '\n').trim();

          if (!content) {
            await safeSend(
              sock,
              from,
              {
                text: prettyBox('ARQUIVO VAZIO', [
                  '⚠️ Esse arquivo *.txt* não tem nenhum texto dentro.',
                ]),
              },
              { quoted: msg }
            );
            return;
          }

          let truncatedNotice = '';
          if (content.length > MAX_LERTXT_CHARS) {
            content = content.slice(0, MAX_LERTXT_CHARS);
            truncatedNotice = `\n\n_(texto cortado em ${MAX_LERTXT_CHARS} caracteres)_`;
          }

          await safeSend(
            sock,
            from,
            {
              text: `${content}${truncatedNotice}`,
            },
            { quoted: msg }
          );
        } catch (err) {
          console.error(err?.message || err);
          await safeSend(
            sock,
            from,
            {
              text: prettyBox('ERRO NO !LERTXT', [
                '❌ Não consegui ler o conteúdo desse arquivo.',
              ]),
            },
            { quoted: msg }
          );
        }
        return;
      }

      const isStickerCmd = lowerBody === '!s' || lowerBody.startsWith('!s ');

      if (isStickerCmd) {
        const rawArg = body.replace(/^!s/i, '').trim();
        const { mode, fps, duration, hasExplicitMode } = parseStickerOptions(rawArg);

        const quotedImage = quoted?.imageMessage || msg.message?.imageMessage;
        const quotedVideo = quoted?.videoMessage || msg.message?.videoMessage;

        if (!quotedImage && !quotedVideo) {
          await safeSend(
            sock,
            from,
            {
              text: prettyBox('COMO USAR !S', [
                '🖼️/🎬 Responda uma imagem ou vídeo (MP4) com *!s*',
                '• *!s esticada*',
                '• *!s preenchido* (zoom 512x512)',
                '• *!s sem fundo* (imagem)',
                '• *!s animada fps=20 tempo=6*',
              ]),
            },
            { quoted: msg }
          );
          return;
        }

        if (quotedVideo) {
          try {
            await safeSend(
              sock,
              from,
              {
                text: prettyBox('FIGURINHA ANIMADA', [
                  `🎬 Gerando figurinha (${mode} • ${fps} FPS • ${duration}s)...`,
                ]),
              },
              { quoted: msg }
            );
            await createAndSendAnimatedStickerFromVideo(
              sock,
              from,
              msg,
              quotedVideo,
              mode,
              fps,
              duration
            );
          } catch (err) {
            console.error(err?.message || err);
            await safeSend(
              sock,
              from,
              {
                text: prettyBox('ERRO NA ANIMADA', [
                  '❌ Não consegui criar a figurinha animada desse vídeo.',
                ]),
              },
              { quoted: msg }
            );
          }
          return;
        }

        const stamp = `${Date.now()}_${Math.floor(Math.random() * 1000)}`;
        const tempCheck = path.join(__dirname, `chk_${stamp}.img`);

        try {
          const stream = await downloadContentFromMessage(quotedImage, 'image');
          const buffer = await streamToBuffer(stream);
          fs.writeFileSync(tempCheck, buffer);

          const { width, height } = await getImageDimensions(tempCheck);
          if (fs.existsSync(tempCheck)) fs.unlinkSync(tempCheck);

          if (!hasExplicitMode && isVeryDisproportionate(width, height)) {
            const promptMsg = await safeSend(
              sock,
              from,
              {
                text: [
                  'imagem desproporcional !!',
                  '1) esticar',
                  '2) preencher',
                  '3) recortar',
                  'Responda a mensagem com o numero da opção.',
                ].join('\n'),
              },
              { quoted: msg }
            );

            if (promptMsg?.key?.id) {
              pendingDisproportion.set(promptMsg.key.id, {
                from,
                imageMsg: quotedImage,
                quotedMsg: msg,
                mode,
              });
            }
            return;
          }

          await safeSend(
            sock,
            from,
            {
              text: prettyBox('CRIANDO FIGURINHA', [
                `⬜ Gerando sticker (${mode})...`,
              ]),
            },
            { quoted: msg }
          );
          await createAndSendStickerFromImage(sock, from, msg, quotedImage, mode);
        } catch (err) {
          if (fs.existsSync(tempCheck)) fs.unlinkSync(tempCheck);
          console.error(err?.message || err);
          await safeSend(
            sock,
            from,
            {
              text: prettyBox('ERRO AO GERAR', [
                '❌ Não consegui criar a figurinha agora. Tente novamente.',
              ]),
            },
            { quoted: msg }
          );
        }
      }
    });
  } catch (err) {
    isStarting = false;
    console.error('[startBot]', err?.message || err);
    scheduleReconnect(4000);
  }
}

startBot();
