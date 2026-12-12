'use strict';

const {
  FiniteGroup,
  buildGroupFromGenerators,
  buildPermGroup,
  directProduct,
  cyclicGroup,
} = require('./group');

// --- Permutations & Small Classical Groups ---

function buildA5() {
  // (0 1 2) and (0 1 2 3 4)
  const g1 = [1, 2, 0, 3, 4];
  const g2 = [1, 2, 3, 4, 0];
  return buildPermGroup('A5', 5, [g1, g2]);
}

function buildS5() {
  // (0 1) and (0 1 2 3 4)
  const g1 = [1, 0, 2, 3, 4];
  const g2 = [1, 2, 3, 4, 0];
  return buildPermGroup('S5', 5, [g1, g2]);
}

function buildA4() {
  return buildPermGroup('A4', 4, [[1, 2, 0, 3], [0, 2, 3, 1]]);
}

function buildS4() {
  return buildPermGroup('S4', 4, [[1, 0, 2, 3], [1, 2, 3, 0]]);
}

function buildS3() {
  return buildPermGroup('S3', 3, [[1, 0, 2], [1, 2, 0]]);
}

function buildSL2p(name, p) {
  const id = [1, 0, 0, 1];
  const mod = (x) => ((x % p) + p) % p;
  const mulMat = (A, B) => [
    mod(A[0] * B[0] + A[1] * B[2]),
    mod(A[0] * B[1] + A[1] * B[3]),
    mod(A[2] * B[0] + A[3] * B[2]),
    mod(A[2] * B[1] + A[3] * B[3]),
  ];
  const keyMat = (A) => A.join(',');
  const S = [0, p - 1, 1, 0];
  const U = [1, 1, 0, 1];
  return buildGroupFromGenerators(name, id, [S, U], mulMat, keyMat);
}

// --- F_25 = F_5[alpha] / (alpha^2 - 2) arithmetic for 2.S_5^+ and 2.S_5^- ---
function f25Add(x, y) {
  return [(x[0] + y[0]) % 5, (x[1] + y[1]) % 5];
}
function f25Mul(x, y) {
  return [
    (x[0] * y[0] + 2 * x[1] * y[1]) % 5,
    (x[0] * y[1] + x[1] * y[0]) % 5,
  ];
}
function mat2F25Mul(A, B) {
  return [
    f25Add(f25Mul(A[0], B[0]), f25Mul(A[1], B[2])),
    f25Add(f25Mul(A[0], B[1]), f25Mul(A[1], B[3])),
    f25Add(f25Mul(A[2], B[0]), f25Mul(A[3], B[2])),
    f25Add(f25Mul(A[2], B[1]), f25Mul(A[3], B[3])),
  ];
}
function mat2F25Key(A) {
  return `${A[0][0]},${A[0][1]};${A[1][0]},${A[1][1]};${A[2][0]},${A[2][1]};${A[3][0]},${A[3][1]}`;
}

function build2S5Plus() {
  const id = [[1, 0], [0, 0], [0, 0], [1, 0]];
  const S = [[0, 0], [4, 0], [1, 0], [0, 0]];
  const U = [[1, 0], [1, 0], [0, 0], [1, 0]];
  // T_+ = [[0, 3*alpha], [alpha, 0]], T_+^2 = I, normalizes SL(2,5), projects to transposition in PGL(2,5) = S_5
  const Tp = [[0, 0], [0, 3], [0, 1], [0, 0]];
  return buildGroupFromGenerators('2S5_plus', id, [S, U, Tp], mat2F25Mul, mat2F25Key);
}

function build2S5Minus() {
  const id = [[1, 0], [0, 0], [0, 0], [1, 0]];
  const S = [[0, 0], [4, 0], [1, 0], [0, 0]];
  const U = [[1, 0], [1, 0], [0, 0], [1, 0]];
  // T_- = 2 * T_+ = [[0, alpha], [2*alpha, 0]], T_-^2 = -I, det = 1, projects to transposition in S_5
  const Tm = [[0, 0], [0, 1], [0, 2], [0, 0]];
  return buildGroupFromGenerators('2S5_minus', id, [S, U, Tm], mat2F25Mul, mat2F25Key);
}

/**
 * ALL 8 non-solvable groups of order 240.
 */
function buildAllOrder240NonSolvable() {
  const A5 = buildA5();
  const S5 = buildS5();
  const SL25 = buildSL2p('SL25', 5);
  const C2 = cyclicGroup(2);
  const C4 = cyclicGroup(4);
  const C2xC2 = directProduct('C2xC2', C2, C2);

  // 1. A5 x C4
  const g1 = directProduct('A5_x_C4', A5, C4);

  // 2. A5 x C2 x C2
  const g2 = directProduct('A5_x_C2xC2', A5, C2xC2);

  // 3. SL(2,5) x C2
  const g3 = directProduct('SL25_x_C2', SL25, C2);

  // 4. SL(2,5) o C4 = { A in GL(2,5) : det(A) in {1, -1} }
  const g4 = (() => {
    const id = [1, 0, 0, 1];
    const mod5 = (x) => ((x % 5) + 5) % 5;
    const mulMat = (A, B) => [
      mod5(A[0] * B[0] + A[1] * B[2]),
      mod5(A[0] * B[1] + A[1] * B[3]),
      mod5(A[2] * B[0] + A[3] * B[2]),
      mod5(A[2] * B[1] + A[3] * B[3]),
    ];
    const S = [0, 4, 1, 0];
    const U = [1, 1, 0, 1];
    const Z4 = [2, 0, 0, 2]; // scalar 2*I, order 4, Z4^2 = -I in SL(2,5)
    return buildGroupFromGenerators('SL25_circ_C4', id, [S, U, Z4], mulMat, (A) => A.join(','));
  })();

  // 5. S5 x C2
  const g5 = directProduct('S5_x_C2', S5, C2);

  // 6. A5 rtimes C4 = { (sigma, k) in S5 x Z/4Z : sgn(sigma) == (-1)^k }
  const g6 = (() => {
    const id = { p: [0, 1, 2, 3, 4], k: 0 };
    const mulFn = (a, b) => {
      const p = [0, 1, 2, 3, 4];
      for (let i = 0; i < 5; i++) p[i] = a.p[b.p[i]];
      return { p, k: (a.k + b.k) & 3 };
    };
    const keyFn = (a) => a.p.join(',') + '|' + a.k;
    // Generators: ((0 1), 1) (odd perm, k=1, order 4!) and ((0 1 2 3 4), 0) (even perm, k=0)
    const gen1 = { p: [1, 0, 2, 3, 4], k: 1 };
    const gen2 = { p: [1, 2, 3, 4, 0], k: 0 };
    return buildGroupFromGenerators('A5_rtimes_C4', id, [gen1, gen2], mulFn, keyFn);
  })();

  // 7. 2.S5^+
  const g7 = build2S5Plus();

  // 8. 2.S5^-
  const g8 = build2S5Minus();

  return [g1, g2, g3, g4, g5, g6, g7, g8];
}

/**
 * Open-frontier non-abelian non-metacyclic non-p-groups of order 144.
 */
function buildOrder144Groups() {
  const A4 = buildA4();
  const S4 = buildS4();
  const S3 = buildS3();
  const SL23 = buildSL2p('SL23', 3);

  const g1 = directProduct('A4_x_A4', A4, A4);
  const g2 = directProduct('S4_x_S3', S4, S3);
  const g3 = directProduct('SL23_x_S3', SL23, S3);

  // AGammaL(1, 9) = F_9 rtimes (F_9^* rtimes Gal(F_9/F_3)), order 9 * 8 * 2 = 144
  // F_9 = F_3[t] / (t^2 + 1), elements indexed 0..8 as 3*a + b representing a + b*t (a,b in {0,1,2})
  const g4 = (() => {
    const toIdx = (a, b) => ((a % 3 + 3) % 3) * 3 + ((b % 3 + 3) % 3);
    const fromIdx = (i) => [Math.floor(i / 3), i % 3];
    // Translation x -> x + 1
    const tr = Array.from({ length: 9 }, (_, i) => {
      const [a, b] = fromIdx(i);
      return toIdx(a + 1, b);
    });
    // Multiplication by primitive root (1 + t): (a + b*t)(1 + t) = (a - b) + (a + b)t
    const mult = Array.from({ length: 9 }, (_, i) => {
      const [a, b] = fromIdx(i);
      return toIdx(a - b, a + b);
    });
    // Frobenius x -> x^3: a + b*t -> a - b*t
    const frob = Array.from({ length: 9 }, (_, i) => {
      const [a, b] = fromIdx(i);
      return toIdx(a, -b);
    });
    return buildPermGroup('AGammaL1_9', 9, [tr, mult, frob]);
  })();

  // 5. GL(2,3) x C3 (order 48 * 3 = 144, non-metacyclic, |Phi|=2)
  const g5 = (() => {
    const id = [1, 0, 0, 1];
    const mod3 = (x) => ((x % 3) + 3) % 3;
    const mulMat = (A, B) => [
      mod3(A[0] * B[0] + A[1] * B[2]),
      mod3(A[0] * B[1] + A[1] * B[3]),
      mod3(A[2] * B[0] + A[3] * B[2]),
      mod3(A[2] * B[1] + A[3] * B[3]),
    ];
    // GL(2,3) generated by SL(2,3) + diag(1,2)
    const GL23 = buildGroupFromGenerators(
      'GL23',
      id,
      [[0, 2, 1, 0], [1, 1, 0, 1], [1, 0, 0, 2]],
      mulMat,
      (A) => A.join(',')
    );
    return directProduct('GL23_x_C3', GL23, cyclicGroup(3));
  })();

  return [g1, g2, g3, g4, g5];
}

/**
 * Higher-order non-solvable groups (order 336 and 360).
 */
function buildA6() {
  // (0 1 2) and (1 2 3 4 5) — both even permutations on 6 points, generate A_6 (order 360)
  return buildPermGroup('A6', 6, [
    [1, 2, 0, 3, 4, 5],
    [0, 2, 3, 4, 5, 1],
  ]);
}

function buildSL27() {
  return buildSL2p('SL27', 7);
}

function buildPGL27() {
  // Acting on P^1(F_7) = {0,1,2,3,4,5,6, 7=inf}
  const mod7 = (x) => ((x % 7) + 7) % 7;
  // z -> z + 1
  const t = [1, 2, 3, 4, 5, 6, 0, 7];
  // z -> 3*z (3 is primitive root mod 7)
  const m = [0, 3, 6, 2, 5, 1, 4, 7];
  // z -> -1/z (0 -> inf, inf -> 0, x -> (-x^-1 mod 7))
  const inv7 = [0, 1, 4, 5, 2, 3, 6];
  const s = Array.from({ length: 8 }, (_, z) => {
    if (z === 0) return 7;
    if (z === 7) return 0;
    return mod7(-inv7[z]);
  });
  return buildPermGroup('PGL27', 8, [t, m, s]);
}

function buildPSL27() {
  // Acting on P^1(F_7) = {0..6, 7=inf}: generated by z -> z+1, z -> 2z (2 is square mod 7), z -> -1/z
  const mod7 = (x) => ((x % 7) + 7) % 7;
  const t = [1, 2, 3, 4, 5, 6, 0, 7];
  const m = [0, 2, 4, 6, 1, 3, 5, 7];
  const inv7 = [0, 1, 4, 5, 2, 3, 6];
  const s = Array.from({ length: 8 }, (_, z) => {
    if (z === 0) return 7;
    if (z === 7) return 0;
    return mod7(-inv7[z]);
  });
  return buildPermGroup('PSL27', 8, [t, m, s]);
}

function buildPSL27xC2() {
  return directProduct('PSL27_x_C2', buildPSL27(), cyclicGroup(2));
}

function buildA5xC5() {
  return directProduct('A5_x_C5', buildA5(), cyclicGroup(5));
}

function buildA5xC7() {
  return directProduct('A5_x_C7', buildA5(), cyclicGroup(7));
}

function buildOrder360OtherNonSolvable() {
  const A5 = buildA5();
  const S5 = buildS5();
  const SL25 = buildSL2p('SL25', 5);
  const S3 = buildS3();
  const C3 = cyclicGroup(3);
  const C6 = cyclicGroup(6);

  // 2. A5 x C6
  const g2 = directProduct('A5_x_C6', A5, C6);
  // 3. SL(2,5) x C3
  const g3 = directProduct('SL25_x_C3', SL25, C3);
  // 4. A5 x S3
  const g4 = directProduct('A5_x_S3', A5, S3);
  // 5. S5 x C3
  const g5 = directProduct('S5_x_C3', S5, C3);
  // 6. C3 rtimes S5 = {(sigma, tau) in S5 x S3 : sgn(sigma) == sgn(tau)}
  const g6 = (() => {
    const id = { p: [0, 1, 2, 3, 4], q: [0, 1, 2] };
    const mulFn = (a, b) => {
      const p = [0, 1, 2, 3, 4];
      const q = [0, 1, 2];
      for (let i = 0; i < 5; i++) p[i] = a.p[b.p[i]];
      for (let i = 0; i < 3; i++) q[i] = a.q[b.q[i]];
      return { p, q };
    };
    const keyFn = (a) => a.p.join(',') + '|' + a.q.join(',');
    // Generators: ((0 1), (0 1)) (both odd), ((0 1 2 3 4), id) (both even), (id, (0 1 2)) (both even)
    const gen1 = { p: [1, 0, 2, 3, 4], q: [1, 0, 2] };
    const gen2 = { p: [1, 2, 3, 4, 0], q: [0, 1, 2] };
    const gen3 = { p: [0, 1, 2, 3, 4], q: [1, 2, 0] };
    return buildGroupFromGenerators('C3_rtimes_S5', id, [gen1, gen2, gen3], mulFn, keyFn);
  })();

  return [g2, g3, g4, g5, g6];
}

module.exports = {
  buildA5,
  buildS5,
  buildA4,
  buildS4,
  buildS3,
  buildSL2p,
  buildAllOrder240NonSolvable,
  buildOrder144Groups,
  buildA6,
  buildPSL27,
  buildPSL27xC2,
  buildSL27,
  buildPGL27,
  buildA5xC5,
  buildA5xC7,
  buildOrder360OtherNonSolvable,
};
