const express = require('express');
const http = require('http');
const { Server } = require('socket.io');
const path = require('path');
const crypto = require('crypto');
const QRCode = require('qrcode');

const app = express();
const server = http.createServer(app);
const io = new Server(server, {
  pingTimeout: 25000,
  pingInterval: 10000
});

const PORT = process.env.PORT || 3000;
const ADMIN_PIN = String(process.env.ADMIN_PIN || '2146').trim();

const MAX_PLAYERS = 35;
const TOTAL_ROUNDS = 10;
const PUBLIC_CLUE_ROUNDS = new Set([3, 6]);
const PRIVATE_ROUNDS = [1, 2, 4, 5, 7, 8, 9, 10]; // 정확히 8라운드!

const FINISH_LINE = 15;
const BET_LOCK_POS = 12; // 결승선 앞 3칸(12칸 이상 진입 시 베팅금지존)
const INITIAL_CHIPS = 20;
const MIN_BET_PER_ROUND = 1;
const MAX_BET_PER_ROUND = 3;

const INFO_BET_SECONDS = 90;
const MIN_ODDS = 1.1;
const MAX_ODDS = 8.0;
const RACE_RUN_SECONDS = 25;
const MAX_MOD_PER_HORSE = 2; // 한 라운드 말 1필당 순 조작 보정치 캡 (-2 ~ +2)

// 8마리 경주마
const HORSES_META = [
  { id: 'H1', name: '레드', emoji: '🔴', color: '#ef4444', lane: 1 },
  { id: 'H2', name: '블루', emoji: '🔵', color: '#3b82f6', lane: 2 },
  { id: 'H3', name: '그린', emoji: '🟢', color: '#10b981', lane: 3 },
  { id: 'H4', name: '옐로우', emoji: '🟡', color: '#eab308', lane: 4 },
  { id: 'H5', name: '퍼플', emoji: '🟣', color: '#a855f7', lane: 5 },
  { id: 'H6', name: '오렌지', emoji: '🟠', color: '#f97316', lane: 6 },
  { id: 'H7', name: '핑크', emoji: '💗', color: '#ec4899', lane: 7 },
  { id: 'H8', name: '스카이', emoji: '🩵', color: '#06b6d4', lane: 8 }
];

// 8필 고유 기본 총점(모두 서로 달라 동점 없는 완벽한 1~8위!)
const TARGET_SCORES = [7, 9, 10, 11, 12, 13, 14, 15]; // 합계 = 91

// 전체 칩 풀(20 * 참가자수)과 말별 누적 베팅 칩수에 따른 동적 배당률 계산 (최소 1.1배)
function getTotalGameChips() {
  return Math.max(INITIAL_CHIPS, INITIAL_CHIPS * game.players.size);
}

function getHorseBetTotals() {
  const totals = {};
  HORSES_META.forEach(m => { totals[m.id] = 0; });
  for (const p of game.players.values()) {
    for (const b of p.bets) {
      totals[b.horseId] = (totals[b.horseId] || 0) + b.amount;
    }
  }
  return totals;
}

function getHorseOddsMap() {
  const totalPool = getTotalGameChips();
  const betTotals = getHorseBetTotals();
  const smoothing = totalPool / HORSES_META.length; // 균등 분산 기준(1/8)
  const oddsMap = {};
  for (const m of HORSES_META) {
    const betAmt = betTotals[m.id] || 0;
    const raw = totalPool / (betAmt + smoothing);
    const clamped = Math.max(MIN_ODDS, Math.min(MAX_ODDS, raw));
    oddsMap[m.id] = {
      betChips: betAmt,
      odds: Math.round(clamped * 10) / 10
    };
  }
  return oddsMap;
}

function shuffle(arr) {
  const copy = [...arr];
  for (let i = copy.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [copy[i], copy[j]] = [copy[j], copy[i]];
  }
  return copy;
}

function randPick(arr) {
  return arr[Math.floor(Math.random() * arr.length)];
}

function genToken() {
  return crypto.randomBytes(16).toString('hex');
}

function normalizeNickname(raw) {
  return String(raw || '').replace(/\s+/g, ' ').trim().slice(0, 12);
}

// 합이 정확히 total이 되도록 10라운드 이동 계획 배열 생성 (0,1,2,3 위주)
function generateMovePlan(total) {
  const plan = Array(TOTAL_ROUNDS).fill(1);
  let cur = TOTAL_ROUNDS;
  let guard = 0;
  while (cur < total && guard < 500) {
    guard++;
    const idx = Math.floor(Math.random() * TOTAL_ROUNDS);
    if (plan[idx] < 3) {
      plan[idx] += 1;
      cur += 1;
    }
  }
  while (cur > total && guard < 1000) {
    guard++;
    const idx = Math.floor(Math.random() * TOTAL_ROUNDS);
    if (plan[idx] > 0) {
      plan[idx] -= 1;
      cur -= 1;
    }
  }
  return shuffle(plan);
}

// ==========================================
// 게임 상태
// ==========================================
let game = createInitialState();
let hostSockets = new Set();

function createInitialState() {
  return {
    phase: 'LOBBY', // LOBBY | INFO_BET | RACE_RUN | GAME_OVER
    round: 0,
    totalRounds: TOTAL_ROUNDS,
    finishLine: FINISH_LINE,
    betLockPos: BET_LOCK_POS,
    minBet: MIN_BET_PER_ROUND,
    maxBet: MAX_BET_PER_ROUND,
    timerSeconds: 0,
    timerTotal: 0,
    paused: false,
    phaseNonce: 0,
    lastManualAdvanceAt: 0,
    timerHandle: null,
    players: new Map(), // token -> playerObj
    horses: [],
    equations: [], // 8개의 연립방정식 (개인 정보로 배포, 모두 모으면 8필 전부 유일해!)
    publicCluesByRound: {}, // { 3: clueObj, 6: clueObj }
    revealedPublicClues: [],
    lastRaceResult: null,
    raceHistory: [],
    winnerHorseIds: [],
    finalRankings: [],
    createdAt: Date.now()
  };
}

/**
 * 8필의 기본 총점을 유일하게 풀어낼 수 있는 8개 선형 연립방정식 생성
 * - 순서가 섞인 8필 [A, B, C, D, E, F, G, H]
 *   EQ1: A + B = xA + xB
 *   EQ2: A - B = xA - xB   (→ A, B 확정)
 *   EQ3: C + A = xC + xA   (→ C 확정)
 *   EQ4: D - C = xD - xC   (→ D 확정)
 *   EQ5: E + F = xE + xF
 *   EQ6: E - D = xE - xD   (→ E, F 확정)
 *   EQ7: G + F = xG + xF   (→ G 확정)
 *   EQ8: H + G + A = xH + xG + xA (→ H 확정)
 * - 위 8개 방정식은 계수행렬이 full rank(행렬식 ≠ 0)이므로
 *   8개를 모두 공유해 연립하면 8마리 기본 총점과 전체 순위가 100% 유일하게 도출됩니다!
 */
function buildGameEngine() {
  const shuffledScores = shuffle(TARGET_SCORES);
  const horses = HORSES_META.map((meta, idx) => {
    const baseTotal = shuffledScores[idx];
    return {
      ...meta,
      baseTotal,
      movePlan: generateMovePlan(baseTotal),
      position: 0,
      lastMove: 0,
      lastBaseMove: 0,
      lastMod: 0,
      totalBoostUsed: 0,
      totalBrakeUsed: 0,
      finishedAtRound: null
    };
  });

  // 기본 총점 기준 실제 1위~8위 순서 (R1 = 1위 ... R8 = 8위)
  const ranked = [...horses].sort((a, b) => b.baseTotal - a.baseTotal);
  const [R1, R2, R3, R4, R5, R6, R7, R8] = ranked;
  const tag = (h) => `${h.emoji} ${h.name}`;

  // 18개의 개인 추론 단서 + 2개의 전체 공개 정보(3R·6R) = 총 20개의 단서 세트!
  // 서로 겹치지 않으며, 20개를 모두 모아 추론하면 1위~8위 기본 순위가 유일하게 확정됩니다.
  const clueDefs = [
    {
      key: 'CLUE_01',
      title: '추론 단서 #1',
      text: `${tag(R1)} 말은 ${tag(R2)} 말보다 정확히 1순위 앞선 순위로 완주합니다.`
    },
    {
      key: 'CLUE_02',
      title: '추론 단서 #2',
      text: `${tag(R2)} 말과 ${tag(R3)} 말 사이에는 다른 말이 없으며, ${tag(R2)} 말이 더 빠릅니다.`
    },
    {
      key: 'CLUE_03',
      title: '추론 단서 #3',
      text: `${tag(R3)} 말은 ${tag(R4)} 말보다 앞선 순위이며, 둘 사이에 다른 말은 없습니다.`
    },
    {
      key: 'CLUE_04',
      title: '추론 단서 #4',
      text: `${tag(R4)} 말은 ${tag(R5)} 말보다 정확히 1순위 높습니다.`
    },
    {
      key: 'CLUE_05',
      title: '추론 단서 #5',
      text: `${tag(R5)} 말은 ${tag(R6)} 말보다 바로 한 순위 앞섭니다.`
    },
    {
      key: 'CLUE_06',
      title: '추론 단서 #6',
      text: `${tag(R6)} 말과 ${tag(R7)} 말은 나란히 인접한 순위이며, ${tag(R6)} 말이 더 빠릅니다.`
    },
    {
      key: 'CLUE_07',
      title: '추론 단서 #7',
      text: `${tag(R7)} 말은 ${tag(R8)} 말의 바로 앞 순위로 완주합니다.`
    },
    {
      key: 'CLUE_08',
      title: '추론 단서 #8',
      text: `${tag(R1)} 말은 ${tag(R4)} 말보다 기본 완주 칸수가 정확히 ${R1.baseTotal - R4.baseTotal}칸 더 많습니다.`
    },
    {
      key: 'CLUE_09',
      title: '추론 단서 #9',
      text: `${tag(R2)} 말은 ${tag(R5)} 말보다 기본 완주 칸수가 정확히 ${R2.baseTotal - R5.baseTotal}칸 더 많습니다.`
    },
    {
      key: 'CLUE_10',
      title: '추론 단서 #10',
      text: `${tag(R3)} 말은 ${tag(R6)} 말보다 기본 완주 칸수가 정확히 ${R3.baseTotal - R6.baseTotal}칸 더 많습니다.`
    },
    {
      key: 'CLUE_11',
      title: '추론 단서 #11',
      text: `${tag(R1)}, ${tag(R3)}, ${tag(R5)} 세 말 중 가장 느린 말은 ${tag(R5)} 말이고 가장 빠른 말은 ${tag(R1)} 말입니다.`
    },
    {
      key: 'CLUE_12',
      title: '추론 단서 #12',
      text: `${tag(R4)}, ${tag(R6)}, ${tag(R8)} 세 말 중 가운데 순위는 ${tag(R6)} 말입니다.`
    },
    {
      key: 'CLUE_13',
      title: '추론 단서 #13',
      text: `${tag(R1)} 말은 ${tag(R8)} 말보다 기본 완주 칸수가 정확히 ${R1.baseTotal - R8.baseTotal}칸 더 많습니다.`
    },
    {
      key: 'CLUE_14',
      title: '추론 단서 #14',
      text: `${tag(R2)} 말은 ${tag(R7)} 말보다 기본 완주 칸수가 정확히 ${R2.baseTotal - R7.baseTotal}칸 더 많습니다.`
    },
    {
      key: 'CLUE_15',
      title: '추론 단서 #15',
      text: `${tag(R4)} 말은 ${tag(R8)} 말보다 기본 완주 칸수가 정확히 ${R4.baseTotal - R8.baseTotal}칸 더 많습니다.`
    },
    {
      key: 'CLUE_16',
      title: '추론 단서 #16',
      text: `${tag(R2)}, ${tag(R4)}, ${tag(R7)} 세 말 중 가장 빠른 말은 ${tag(R2)} 말이며, 가장 느린 말은 ${tag(R7)} 말입니다.`
    },
    {
      key: 'CLUE_17',
      title: '추론 단서 #17',
      text: `${tag(R3)} 말과 ${tag(R5)} 말 사이에는 정확히 1마리의 말만 존재합니다.`
    },
    {
      key: 'CLUE_18',
      title: '추론 단서 #18',
      text: `${tag(R6)} 말은 ${tag(R8)} 말보다 정확히 2순위 앞선 순위로 완주합니다.`
    }
  ];

  // 어떤 라운드에 어떤 단서가 나갈지 무작위 셔플
  const equations = shuffle(clueDefs);

  // 3R · 6R 전체 공개 정보 (20개 전체 추론 단서에 포함, 개인 단서 18개와 겹치지 않음!)
  const oddRankHorses = shuffle([R1, R3, R5, R7]);
  const evenRankHorses = shuffle([R2, R4, R6, R8]);
  const top4 = shuffle([R1, R2, R3, R4]);
  const bottom4 = shuffle([R5, R6, R7, R8]);

  const publicCluesByRound = {
    3: {
      key: 'PUB_R3_PARITY_SPLIT',
      round: 3,
      scope: 'PUBLIC',
      title: '[3R 전체 공개 · 단서 #19] 홀수·짝수 순위 그룹',
      text: `기본 순위 기준 홀수 순위(1·3·5·7위) 그룹은 [${oddRankHorses.map(tag).join(', ')}]이며, 짝수 순위(2·4·6·8위) 그룹은 [${evenRankHorses.map(tag).join(', ')}]입니다.`
    },
    6: {
      key: 'PUB_R6_TIER_SPLIT',
      round: 6,
      scope: 'PUBLIC',
      title: '[6R 전체 공개 · 단서 #20] 상위권·하위권 구성',
      text: `기본 총점 상위 4마리(12칸 이상 베팅금지존 도달권)는 [${top4.map(tag).join(', ')}]이며, 하위 4마리는 [${bottom4.map(tag).join(', ')}]입니다.`
    }
  };

  return { horses, equations, publicCluesByRound };
}

function getHorseById(id) {
  return game.horses.find(h => h.id === id);
}

function getBettableHorses() {
  return game.horses.filter(h => h.position < BET_LOCK_POS);
}

function getSortedHorsesByPosition() {
  return [...game.horses].sort((a, b) => {
    if (b.position !== a.position) return b.position - a.position;
    if ((a.finishedAtRound || 999) !== (b.finishedAtRound || 999)) {
      return (a.finishedAtRound || 999) - (b.finishedAtRound || 999);
    }
    return a.lane - b.lane;
  });
}

function cleanupDeadSockets() {
  for (const [, p] of game.players.entries()) {
    if (!p.socketId) continue;
    const s = io.sockets.sockets.get(p.socketId);
    if (!s || !s.connected) {
      p.socketId = null;
      p.connected = false;
    }
  }
}

function clearTimer() {
  if (game.timerHandle) {
    clearInterval(game.timerHandle);
    game.timerHandle = null;
  }
}

function startTimer(seconds, onExpire) {
  clearTimer();
  game.phaseNonce += 1;
  const nonce = game.phaseNonce;
  game.timerTotal = seconds;
  game.timerSeconds = seconds;
  game.paused = false;

  game.timerHandle = setInterval(() => {
    if (nonce !== game.phaseNonce) {
      clearTimer();
      return;
    }
    if (game.paused) return;
    game.timerSeconds = Math.max(0, game.timerSeconds - 1);
    io.emit('timer:update', {
      timerSeconds: game.timerSeconds,
      timerTotal: game.timerTotal,
      paused: game.paused
    });
    if (game.timerSeconds <= 0) {
      clearTimer();
      onExpire();
    }
  }, 1000);
}

function startGame() {
  cleanupDeadSockets();
  clearTimer();

  const engine = buildGameEngine();
  game.phase = 'INFO_BET';
  game.round = 1;
  game.horses = engine.horses;
  game.equations = engine.equations;
  game.publicCluesByRound = engine.publicCluesByRound;
  game.revealedPublicClues = [];
  game.lastRaceResult = null;
  game.raceHistory = [];
  game.winnerHorseIds = [];
  game.finalRankings = [];

  for (const p of game.players.values()) {
    p.chips = INITIAL_CHIPS;
    p.bets = [];
    p.currentBet = null;
    p.currentCard = null;
    p.boostLeft = 1;
    p.brakeLeft = 1;
    p.clueHistory = [];
    p.seenClueKeys = new Set();
    p.currentRoundClue = null;
    p.autoBetNotice = null;
    p.finalScore = INITIAL_CHIPS;
    p.payoutTotal = 0;
  }

  distributeRoundClues(1);
  startTimer(INFO_BET_SECONDS, settleRound);
  broadcastState();
  emitHostAnnouncement(`사기경마를 시작합니다. 8마리 경주마, 초기 칩 20개. 매 라운드 최소 1개에서 최대 3개까지 베팅하세요.`);
}

function distributeRoundClues(round) {
  if (PUBLIC_CLUE_ROUNDS.has(round)) {
    const pub = game.publicCluesByRound[round];
    if (pub && !game.revealedPublicClues.some(c => c.round === round)) {
      game.revealedPublicClues.push({
        round: pub.round,
        scope: 'PUBLIC',
        title: pub.title,
        text: pub.text
      });
    }
    for (const p of game.players.values()) {
      p.currentRoundClue = null;
    }
    return;
  }

  // 일반 라운드 (1,2,4,5,7,8,9,10R → 총 8라운드)
  // 각 플레이어는 아직 못 받은 방정식(EQ_1~EQ_8) 중 1개를 받음.
  // 여러 플레이어가 같은 방정식을 받을 수도, 다른 방정식을 받을 수도 있으며,
  // 플레이어 수가 2명 이상이면 모든 방정식(EQ_1~EQ_8)이 빠짐없이 골고루 커버되도록 순환 오프셋 적용!
  const players = [...game.players.values()];
  const roundIdx = PRIVATE_ROUNDS.indexOf(round); // 0..7

  players.forEach((p, idx) => {
    // 1인 플레이: 8라운드 동안 EQ_1..EQ_8을 순서대로 전부 수령 (100% 해독 가능)
    // 다인 플레이: 라운드마다 다양한 방정식이 섞여 나가되, 모든 플레이어가 서로 다른/같은 식을 수령 가능
    let chosen;
    if (players.length === 1) {
      chosen = game.equations[roundIdx];
    } else {
      // 아직 해당 플레이어가 보지 못한 식 중, 이번 라운드에 균형 있게 분배되도록 선택
      const unseen = game.equations.filter(eq => !p.seenClueKeys.has(eq.key));
      if (unseen.length > 0) {
        // 18개 개인 단서가 전체 참가자에게 빠짐없이 골고루 퍼지도록 오프셋 배정(일부는 동일 단서 중복 가능)
        const targetEq = game.equations[(idx + roundIdx * 2) % game.equations.length];
        if (!p.seenClueKeys.has(targetEq.key) && Math.random() < 0.7) {
          chosen = targetEq;
        } else {
          chosen = randPick(unseen);
        }
      } else {
        chosen = randPick(game.equations);
      }
    }

    p.seenClueKeys.add(chosen.key);
    const entry = {
      round,
      scope: 'PRIVATE',
      key: chosen.key,
      title: chosen.title,
      text: chosen.text
    };
    p.currentRoundClue = entry;
    p.clueHistory.push(entry);
  });
}

function settleRound() {
  if (game.phase !== 'INFO_BET') return;
  clearTimer();

  const round = game.round;
  const bettable = getBettableHorses();

  // 1) 베팅 확정 & 미제출/시간초과 시 최소 1개 랜덤 자동 베팅!
  for (const p of game.players.values()) {
    p.autoBetNotice = null;
    if (p.chips <= 0 || bettable.length === 0) {
      p.currentBet = null;
      continue;
    }

    let chosenHorseId = null;
    let amt = 0;
    let isAuto = false;

    if (p.currentBet && p.currentBet.amount >= MIN_BET_PER_ROUND) {
      const h = getHorseById(p.currentBet.horseId);
      if (h && h.position < BET_LOCK_POS) {
        chosenHorseId = h.id;
        amt = Math.min(p.currentBet.amount, MAX_BET_PER_ROUND, p.chips);
      }
    }

    // 미제출 또는 선택한 말이 베팅금지존에 들어가버린 경우 → 랜덤 베팅 가능한 말에 최소 1개 자동 베팅
    if (!chosenHorseId || amt < MIN_BET_PER_ROUND) {
      const randHorse = randPick(bettable);
      chosenHorseId = randHorse.id;
      amt = Math.min(MIN_BET_PER_ROUND, p.chips);
      isAuto = true;
    }

    p.chips -= amt;
    // 확정된 라운드 베팅은 p.bets에 영구 누적되며 다음 라운드 이후 수정 불가
    p.bets.push({
      round,
      horseId: chosenHorseId,
      amount: amt,
      auto: isAuto
    });
    if (isAuto) {
      const rh = getHorseById(chosenHorseId);
      p.autoBetNotice = `시간 초과/미제출로 ${rh.emoji} ${rh.name}에 최소 베팅(${amt}칩)이 자동 적용되었습니다.`;
    }
    p.currentBet = null;
  }

  // 2) 비밀 조작 카드 집계 (익명 총합, 한 말당 -2 ~ +2 캡)
  const rawBoost = {};
  const rawBrake = {};
  game.horses.forEach(h => {
    rawBoost[h.id] = 0;
    rawBrake[h.id] = 0;
  });

  for (const p of game.players.values()) {
    if (!p.currentCard) continue;
    const { type, horseId } = p.currentCard;
    if (type === 'BOOST' && p.boostLeft > 0) {
      p.boostLeft -= 1;
      rawBoost[horseId] = (rawBoost[horseId] || 0) + 1;
    } else if (type === 'BRAKE' && p.brakeLeft > 0) {
      p.brakeLeft -= 1;
      rawBrake[horseId] = (rawBrake[horseId] || 0) + 1;
    }
    p.currentCard = null;
  }

  // 3) 사전 생성된 movePlan + 익명 조작 보정치 적용
  const moves = [];
  for (const h of game.horses) {
    const baseMove = h.movePlan[round - 1] ?? 1;
    const netRaw = (rawBoost[h.id] || 0) - (rawBrake[h.id] || 0);
    const mod = Math.max(-MAX_MOD_PER_HORSE, Math.min(MAX_MOD_PER_HORSE, netRaw));
    const finalMove = Math.max(0, baseMove + mod);

    const prevPos = h.position;
    h.position += finalMove;
    h.lastBaseMove = baseMove;
    h.lastMod = mod;
    h.lastMove = finalMove;
    h.totalBoostUsed += (rawBoost[h.id] || 0);
    h.totalBrakeUsed += (rawBrake[h.id] || 0);
    if (h.finishedAtRound === null && h.position >= FINISH_LINE) {
      h.finishedAtRound = round;
    }

    moves.push({
      id: h.id,
      name: h.name,
      emoji: h.emoji,
      color: h.color,
      prevPos,
      newPos: h.position,
      move: finalMove,
      mod,
      enteredLockZone: prevPos < BET_LOCK_POS && h.position >= BET_LOCK_POS
    });
  }

  const ordered = getSortedHorsesByPosition();
  game.lastRaceResult = {
    round,
    moves,
    leaderNames: ordered.filter(h => h.position === ordered[0].position).map(h => h.name)
  };
  game.raceHistory.push({
    round,
    moves: moves.map(m => ({ id: m.id, name: m.name, prevPos: m.prevPos, newPos: m.newPos, move: m.move, mod: m.mod }))
  });

  game.phase = 'RACE_RUN';
  startTimer(RACE_RUN_SECONDS, () => {
    if (game.round >= TOTAL_ROUNDS) finishGame();
    else advanceToNextRound();
  });
  broadcastState();

  const newlyLocked = moves.filter(m => m.enteredLockZone).map(m => m.name);
  const lockMsg = newlyLocked.length > 0 ? ` ${newlyLocked.join(', ')} 말이 베팅금지존에 진입했습니다!` : '';
  const leaderStr = game.lastRaceResult.leaderNames.join(', ');
  emitHostAnnouncement(`${round}라운드 경주 결과! 현재 선두는 ${leaderStr} 말입니다.${lockMsg}`);
}

function advanceToNextRound() {
  if (game.round >= TOTAL_ROUNDS) {
    finishGame();
    return;
  }
  game.round += 1;
  game.phase = 'INFO_BET';
  for (const p of game.players.values()) {
    p.currentBet = null;
    p.currentCard = null;
    p.autoBetNotice = null;
  }
  distributeRoundClues(game.round);
  startTimer(INFO_BET_SECONDS, settleRound);
  broadcastState();

  if (PUBLIC_CLUE_ROUNDS.has(game.round)) {
    const pub = game.publicCluesByRound[game.round];
    emitHostAnnouncement(`${game.round}라운드! 이번 라운드는 개인 정보 대신 전체 공개 정보가 발표됩니다. ${pub ? pub.text : ''}`);
  } else {
    emitHostAnnouncement(`${game.round}라운드 시작! 개인 추론 단서를 확인하고 최소 1개에서 최대 3개까지 베팅하세요.`);
  }
}

function finishGame() {
  clearTimer();
  game.phase = 'GAME_OVER';
  game.timerSeconds = 0;

  const sortedHorses = getSortedHorsesByPosition();
  const topHorse = sortedHorses[0];
  const winnerIds = sortedHorses
    .filter(h => h.position === topHorse.position && (h.finishedAtRound || 999) === (topHorse.finishedAtRound || 999))
    .map(h => h.id);
  game.winnerHorseIds = winnerIds;

  const rankings = [];
  for (const p of game.players.values()) {
    let payout = 0;
    let winningBetTotal = 0;
    let totalBetAmount = 0;
    const finalOddsMap = getHorseOddsMap();
    for (const b of p.bets) {
      totalBetAmount += b.amount;
      if (winnerIds.includes(b.horseId)) {
        winningBetTotal += b.amount;
        const hOdds = finalOddsMap[b.horseId]?.odds || MIN_ODDS;
        payout += Math.round(b.amount * hOdds);
      }
    }
    const finalScore = p.chips + payout;
    p.payoutTotal = payout;
    p.finalScore = finalScore;
    rankings.push({
      nickname: p.nickname,
      remainingChips: p.chips,
      totalBetAmount,
      winningBetTotal,
      payout,
      finalScore
    });
  }
  rankings.sort((a, b) => {
    if (b.finalScore !== a.finalScore) return b.finalScore - a.finalScore;
    return b.payout - a.payout;
  });
  game.finalRankings = rankings;

  broadcastState();
  const winNames = sortedHorses.filter(h => winnerIds.includes(h.id)).map(h => h.name).join(', ');
  const topPlayer = rankings[0] ? rankings[0].nickname : '';
  emitHostAnnouncement(`최종 경기 종료! 우승마는 ${winNames} 말입니다. 최종 1위는 ${topPlayer} 님, 축하합니다!`);
}

function resetGame() {
  clearTimer();
  cleanupDeadSockets();
  game.phase = 'LOBBY';
  game.round = 0;
  game.timerSeconds = 0;
  game.timerTotal = 0;
  game.paused = false;
  game.horses = [];
  game.equations = [];
  game.publicCluesByRound = {};
  game.revealedPublicClues = [];
  game.lastRaceResult = null;
  game.raceHistory = [];
  game.winnerHorseIds = [];
  game.finalRankings = [];

  for (const p of game.players.values()) {
    p.chips = INITIAL_CHIPS;
    p.bets = [];
    p.currentBet = null;
    p.currentCard = null;
    p.boostLeft = 1;
    p.brakeLeft = 1;
    p.clueHistory = [];
    p.seenClueKeys = new Set();
    p.currentRoundClue = null;
    p.autoBetNotice = null;
    p.payoutTotal = 0;
    p.finalScore = INITIAL_CHIPS;
  }
  broadcastState();
}

function emitHostAnnouncement(text) {
  for (const sid of hostSockets) {
    io.to(sid).emit('host:announce', { text });
  }
}

function getSanitizedHorses(revealSecrets = false) {
  const oddsMap = getHorseOddsMap();
  if (game.horses.length === 0) {
    return HORSES_META.map(m => ({ ...m, position: 0, lastMove: 0, lastMod: 0, isLocked: false, finishedAtRound: null, betChips: 0, odds: MAX_ODDS }));
  }
  return game.horses.map(h => {
    const base = {
      id: h.id,
      name: h.name,
      emoji: h.emoji,
      color: h.color,
      lane: h.lane,
      position: h.position,
      lastMove: h.lastMove,
      lastMod: h.lastMod,
      isLocked: h.position >= BET_LOCK_POS,
      finishedAtRound: h.finishedAtRound,
      betChips: oddsMap[h.id]?.betChips || 0,
      odds: oddsMap[h.id]?.odds || MAX_ODDS
    };
    if (revealSecrets) {
      base.baseTotal = h.baseTotal;
      base.totalBoostUsed = h.totalBoostUsed;
      base.totalBrakeUsed = h.totalBrakeUsed;
    }
    return base;
  });
}

function getPlayersPublicList() {
  return [...game.players.values()].map(p => ({
    id: p.id,
    nickname: p.nickname,
    connected: p.connected,
    submittedBet: Boolean(p.currentBet && p.currentBet.amount >= MIN_BET_PER_ROUND),
    submittedCard: Boolean(p.currentCard)
  }));
}

function buildPublicState() {
  const revealSecrets = game.phase === 'GAME_OVER';
  return {
    phase: game.phase,
    round: game.round,
    totalRounds: game.totalRounds,
    finishLine: game.finishLine,
    betLockPos: game.betLockPos,
    minBet: game.minBet,
    maxBet: game.maxBet,
    isPublicClueRound: PUBLIC_CLUE_ROUNDS.has(game.round),
    totalGameChips: getTotalGameChips(),
    timerSeconds: game.timerSeconds,
    timerTotal: game.timerTotal,
    paused: game.paused,
    horses: getSanitizedHorses(revealSecrets),
    revealedPublicClues: game.revealedPublicClues,
    lastRaceResult: game.lastRaceResult,
    equations: revealSecrets ? game.equations : [],
    winnerHorseIds: revealSecrets ? game.winnerHorseIds : [],
    finalRankings: revealSecrets ? game.finalRankings : [],
    playerCount: game.players.size,
    players: getPlayersPublicList()
  };
}

function buildPrivatePlayerState(p) {
  return {
    id: p.id,
    nickname: p.nickname,
    chips: p.chips,
    bets: p.bets,
    currentBet: p.currentBet,
    currentCard: p.currentCard,
    boostLeft: p.boostLeft,
    brakeLeft: p.brakeLeft,
    currentRoundClue: p.currentRoundClue,
    clueHistory: p.clueHistory,
    autoBetNotice: p.autoBetNotice,
    payoutTotal: p.payoutTotal,
    finalScore: p.finalScore
  };
}

function broadcastState() {
  const pub = buildPublicState();
  for (const sid of hostSockets) {
    io.to(sid).emit('game:state', { ...pub, isHost: true });
  }
  for (const p of game.players.values()) {
    if (p.socketId) {
      io.to(p.socketId).emit('game:state', {
        ...pub,
        isHost: false,
        me: buildPrivatePlayerState(p)
      });
    }
  }
  io.emit('lobby:meta', {
    phase: game.phase,
    playerCount: game.players.size
  });
}

// ==========================================
// 라우트 & QR API
// ==========================================
app.use(express.static(path.join(__dirname, 'public')));

app.get('/', (_req, res) => {
  res.sendFile(path.join(__dirname, 'public', 'index.html'));
});

app.get('/host', (_req, res) => {
  res.sendFile(path.join(__dirname, 'public', 'host.html'));
});

app.get('/api/qr', async (req, res) => {
  try {
    const protocol = req.headers['x-forwarded-proto'] || req.protocol;
    const host = req.headers['x-forwarded-host'] || req.get('host');
    const targetUrl = `${protocol}://${host}/`;
    const dataUrl = await QRCode.toDataURL(targetUrl, {
      margin: 1,
      width: 320,
      color: { dark: '#0f172a', light: '#ffffff' }
    });
    res.json({ url: targetUrl, qr: dataUrl });
  } catch (err) {
    res.status(500).json({ error: 'QR 생성 실패' });
  }
});

// ==========================================
// Socket.io 핸들러
// ==========================================
io.on('connection', (socket) => {
  let boundToken = null;
  let isHostSocket = false;

  const findPlayerByToken = (token) => {
    if (!token) return null;
    return game.players.get(token) || null;
  };

  socket.emit('lobby:meta', {
    phase: game.phase,
    playerCount: game.players.size
  });

  socket.on('host:auth', ({ pin }, cb) => {
    if (String(pin || '').trim() !== ADMIN_PIN) {
      if (cb) cb({ ok: false, error: '관리자 비밀번호가 올바르지 않습니다.' });
      return;
    }
    isHostSocket = true;
    hostSockets.add(socket.id);
    if (cb) cb({ ok: true });
    socket.emit('game:state', { ...buildPublicState(), isHost: true });
  });

  socket.on('player:restore', ({ token, nickname }, cb) => {
    let p = findPlayerByToken(token);
    if (p) {
      p.socketId = socket.id;
      p.connected = true;
      boundToken = token;
      if (cb) cb({ ok: true, token: p.token, nickname: p.nickname });
      broadcastState();
      return;
    }
    const nick = normalizeNickname(nickname);
    if (nick && game.phase !== 'LOBBY') {
      const candidate = [...game.players.values()].find(
        pl => pl.nickname.toLowerCase() === nick.toLowerCase() && !pl.connected
      );
      if (candidate) {
        candidate.socketId = socket.id;
        candidate.connected = true;
        boundToken = candidate.token;
        if (cb) cb({ ok: true, token: candidate.token, nickname: candidate.nickname, reclaimed: true });
        broadcastState();
        return;
      }
    }
    if (cb) cb({ ok: false });
  });

  socket.on('player:join', ({ nickname }, cb) => {
    const nick = normalizeNickname(nickname);
    if (!nick) {
      if (cb) cb({ ok: false, error: '닉네임을 입력해 주세요.' });
      return;
    }

    const existing = [...game.players.values()].find(
      p => p.nickname.toLowerCase() === nick.toLowerCase()
    );
    if (existing) {
      if (!existing.connected) {
        existing.socketId = socket.id;
        existing.connected = true;
        boundToken = existing.token;
        if (cb) cb({ ok: true, token: existing.token, nickname: existing.nickname, reclaimed: true });
        broadcastState();
        return;
      }
      if (cb) cb({ ok: false, error: '이미 사용 중인 닉네임입니다.' });
      return;
    }

    if (game.phase !== 'LOBBY') {
      if (cb) cb({ ok: false, error: '이미 게임이 진행 중입니다. 기존 닉네임으로만 재접속할 수 있습니다.' });
      return;
    }

    if (game.players.size >= MAX_PLAYERS) {
      if (cb) cb({ ok: false, error: `최대 인원(${MAX_PLAYERS}명)이 가득 찼습니다.` });
      return;
    }

    const token = genToken();
    const player = {
      id: crypto.randomBytes(6).toString('hex'),
      token,
      socketId: socket.id,
      nickname: nick,
      connected: true,
      chips: INITIAL_CHIPS,
      bets: [],
      currentBet: null,
      currentCard: null,
      boostLeft: 1,
      brakeLeft: 1,
      clueHistory: [],
      seenClueKeys: new Set(),
      currentRoundClue: null,
      autoBetNotice: null,
      payoutTotal: 0,
      finalScore: INITIAL_CHIPS
    };
    game.players.set(token, player);
    boundToken = token;
    if (cb) cb({ ok: true, token, nickname: nick });
    broadcastState();
  });

  socket.on('player:change_nickname', ({ newNickname }, cb) => {
    const p = findPlayerByToken(boundToken);
    if (!p) {
      if (cb) cb({ ok: false, error: '입장 정보를 찾을 수 없습니다.' });
      return;
    }
    if (game.phase !== 'LOBBY') {
      if (cb) cb({ ok: false, error: '게임 시작 후에는 닉네임을 변경할 수 없습니다.' });
      return;
    }
    const nick = normalizeNickname(newNickname);
    if (!nick) {
      if (cb) cb({ ok: false, error: '새 닉네임을 입력해 주세요.' });
      return;
    }
    const dup = [...game.players.values()].find(
      pl => pl.token !== p.token && pl.nickname.toLowerCase() === nick.toLowerCase()
    );
    if (dup) {
      if (cb) cb({ ok: false, error: '이미 사용 중인 닉네임입니다.' });
      return;
    }
    p.nickname = nick;
    if (cb) cb({ ok: true, nickname: nick });
    broadcastState();
  });

  // 베팅 제출/수정 (최소 1개, 최대 3개, 베팅금지존 말 불가)
  socket.on('player:submit_bet', ({ horseId, amount }, cb) => {
    const p = findPlayerByToken(boundToken);
    if (!p || game.phase !== 'INFO_BET') {
      if (cb) cb({ ok: false, error: '지금은 베팅할 수 없습니다.' });
      return;
    }
    const bettable = getBettableHorses();
    if (bettable.length === 0 || p.chips <= 0) {
      if (cb) cb({ ok: false, error: '현재 베팅할 수 있는 말 또는 보유 칩이 없습니다.' });
      return;
    }
    const horse = getHorseById(horseId);
    if (!horse) {
      if (cb) cb({ ok: false, error: '유효한 경주마를 선택해 주세요.' });
      return;
    }
    if (horse.position >= BET_LOCK_POS) {
      if (cb) cb({ ok: false, error: `${horse.emoji} ${horse.name} 말은 베팅금지존에 진입하여 베팅할 수 없습니다.` });
      return;
    }
    const amt = Math.floor(Number(amount) || 0);
    if (amt < MIN_BET_PER_ROUND) {
      if (cb) cb({ ok: false, error: `매 라운드 최소 ${MIN_BET_PER_ROUND}개 이상 베팅해야 합니다.` });
      return;
    }
    if (amt > MAX_BET_PER_ROUND) {
      if (cb) cb({ ok: false, error: `한 라운드에 최대 ${MAX_BET_PER_ROUND}개까지만 베팅할 수 있습니다.` });
      return;
    }
    if (amt > p.chips) {
      if (cb) cb({ ok: false, error: `보유 칩(${p.chips}개)을 초과할 수 없습니다.` });
      return;
    }
    p.currentBet = { horseId, amount: amt };
    if (cb) cb({ ok: true, currentBet: p.currentBet });
    broadcastState();
  });

  socket.on('player:submit_card', ({ type, horseId }, cb) => {
    const p = findPlayerByToken(boundToken);
    if (!p || game.phase !== 'INFO_BET') {
      if (cb) cb({ ok: false, error: '지금은 조작 카드를 사용할 수 없습니다.' });
      return;
    }
    if (!type || type === 'NONE') {
      p.currentCard = null;
      if (cb) cb({ ok: true, currentCard: null });
      broadcastState();
      return;
    }
    if (type !== 'BOOST' && type !== 'BRAKE') {
      if (cb) cb({ ok: false, error: '올바른 카드가 아닙니다.' });
      return;
    }
    if (type === 'BOOST' && p.boostLeft <= 0) {
      if (cb) cb({ ok: false, error: '가속 카드를 모두 사용했습니다.' });
      return;
    }
    if (type === 'BRAKE' && p.brakeLeft <= 0) {
      if (cb) cb({ ok: false, error: '방해 카드를 모두 사용했습니다.' });
      return;
    }
    const horse = getHorseById(horseId);
    if (!horse) {
      if (cb) cb({ ok: false, error: '대상 말을 선택해 주세요.' });
      return;
    }
    p.currentCard = { type, horseId };
    if (cb) cb({ ok: true, currentCard: p.currentCard });
    broadcastState();
  });

  socket.on('host:start_game', (cb) => {
    if (!isHostSocket) return;
    if (game.players.size < 1) {
      if (cb) cb({ ok: false, error: '최소 1명 이상 입장해야 시작할 수 있습니다.' });
      return;
    }
    startGame();
    if (cb) cb({ ok: true });
  });

  socket.on('host:toggle_pause', () => {
    if (!isHostSocket) return;
    if (game.phase === 'LOBBY' || game.phase === 'GAME_OVER') return;
    game.paused = !game.paused;
    io.emit('timer:update', {
      timerSeconds: game.timerSeconds,
      timerTotal: game.timerTotal,
      paused: game.paused
    });
    broadcastState();
  });

  socket.on('host:next_phase', () => {
    if (!isHostSocket) return;
    const now = Date.now();
    if (now - game.lastManualAdvanceAt < 1500) return;
    game.lastManualAdvanceAt = now;

    if (game.phase === 'INFO_BET') {
      settleRound();
    } else if (game.phase === 'RACE_RUN') {
      if (game.round >= TOTAL_ROUNDS) finishGame();
      else advanceToNextRound();
    }
  });

  socket.on('host:reset_game', () => {
    if (!isHostSocket) return;
    resetGame();
  });

  socket.on('host:kick_player', ({ playerId }) => {
    if (!isHostSocket) return;
    for (const [token, p] of game.players.entries()) {
      if (p.id === playerId) {
        if (p.socketId) {
          io.to(p.socketId).emit('player:kicked');
        }
        game.players.delete(token);
        break;
      }
    }
    broadcastState();
  });

  socket.on('disconnect', () => {
    hostSockets.delete(socket.id);
    if (boundToken) {
      const p = game.players.get(boundToken);
      if (p && p.socketId === socket.id) {
        p.connected = false;
        p.socketId = null;
        broadcastState();
      }
    }
  });
});

server.listen(PORT, () => {
  console.log(`Scamming Horse Racing server listening on port ${PORT}`);
});
