module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Berggren, Branislav M. Popovic,
   "Permutation Polynomial Interleaved Zadoff-Chu Sequences", arXiv:2306.15945,
   https://arxiv.org/abs/2306.15945. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15945.UniquenessModulation

import TauCeti.Data.ZMod.Count

/-!
# Sets of Orthogonal QPP-Interleaved Zadoff–Chu Sequences

This module formalizes Section IV (lines 332–375) of Fredrik Berggren and Branislav M. Popović,
*Permutation Polynomial Interleaved Zadoff-Chu Sequences* (IEEE Trans. Inf. Theory, 2024;
arXiv:2306.15945):

1. **Multi-QPP GCL family and periodic cross-correlation factorization**:
   exact periodic cross-correlation factorization
   `ZMod.periodicCrossCorr_interleavedZadoffChu_intCast` and
   `ZMod.periodicCrossCorr_interleavedZadoffChu` for two QPP-interleaved sequences sharing a common
   Zadoff–Chu carrier of arbitrary root index $u \in \mathbb{Z}$, specialization at $u = 1$ matching
   the printed Eq. `\label{eq:pccf}` (`ZMod.periodicCrossCorr_interleavedZadoffChu_one_eq_literal`),
   concrete counterexample at $u = 3$ on $N = 8$ showing the necessity of retaining the root index
   $u$ (`ZMod.periodicCrossCorr_eight_ne_literalPccfRhs`), and zero-lag cross-correlation equality
   between the interleaved sequences and their GCL modulation sequences
   (`ZMod.periodicCrossCorr_interleavedZadoffChu_zero`).
2. **Power-of-two orthogonal pair (`Example 5`, lines 344–346)**:
   `ZMod.example5QPP0` ($2k^2 + k$) and `ZMod.example5QPP1` ($2k^2 + (2^{n_0 - 1} + 1)k$) modulo
   $2^{n_0}$, non-orthogonality at the boundary $n_0 = 2$ ($N = 4$, where $\theta_{0,1}(0) = 4$ for
   every integer $u$, `ZMod.periodicCrossCorr_example5_two`), and the sharp general theorem for all
   $n_0 \ge 3$ and every coprime root $\gcd(u, 2^{n_0}) = 1$ proving irreducibility, distinctness,
   pointwise alternating sign $w_0[k]\,w_1^*[k] = (-1)^{k^2}$
   (`ZMod.qppModulationSeq_example5_mul_star`), and exact zero-lag orthogonality
   $\theta_{0,1}(0) = 0$ (`ZMod.periodicCrossCorr_example5_zero`).
3. **Four-sequence orthogonal family on `ZMod 32` (`Example 6`, `\label{eq:w0}`–`\label{eq:w3}`,
   lines 349–366)**:
   `ZMod.example6QPP` ($\pi_0, \pi_1, \pi_2, \pi_3$ with $f_2 = 2$ and
   $f_1 \in \{1, 3, 17, 19\}$), irreducibility of all four QPPs, $16$-periodicity of their
   modulation sequences at $u = 1, q = 0$, full $4 \times 4$ zero-lag orthonormality
   $\theta_{i,j}(0) = 32\,\delta_{i,j}$ (`ZMod.periodicCrossCorr_example6`), and exact entrywise
   agreement with the four printed length-$16$ modulation vectors `\label{eq:w0}`–`\label{eq:w3}`
   (`ZMod.example6ModVec0`–`ZMod.example6ModVec3`).

## Main declarations

- `ZMod.periodicCrossCorr_interleavedZadoffChu_intCast`,
  `ZMod.periodicCrossCorr_interleavedZadoffChu`,
  `ZMod.periodicCrossCorr_interleavedZadoffChu_zero`, `ZMod.literalPccfRhs`,
  `ZMod.periodicCrossCorr_eight_ne_literalPccfRhs`.
- `ZMod.example5QPP0`, `ZMod.example5QPP1`, `ZMod.periodicCrossCorr_example5_two`,
  `ZMod.isIrreducibleQPP_example5QPP0`, `ZMod.isIrreducibleQPP_example5QPP1`,
  `ZMod.qppModulationSeq_example5_mul_star`, `ZMod.periodicCrossCorr_example5_zero`.
- `ZMod.example6QPP`, `ZMod.isIrreducibleQPP_example6QPP`,
  `ZMod.qppModulationSeq_example6_add_sixteen`, `ZMod.periodicCrossCorr_example6`.
- `ZMod.example6ModVec0`, `ZMod.example6ModVec1`, `ZMod.example6ModVec2`, `ZMod.example6ModVec3`,
  `ZMod.qppModulationSeq_example6_zero`, `ZMod.qppModulationSeq_example6_one`,
  `ZMod.qppModulationSeq_example6_two`, `ZMod.qppModulationSeq_example6_three`.

## Source correspondence

- `Permutation_Polynomial_Interleaved_Zadoff-Chu_Sequences.tex`:
  - Section IV, `\label{eq:setgcl}` and `\label{eq:pccf}` (lines 333–343):
    `ZMod.periodicCrossCorr_interleavedZadoffChu_intCast`,
    `ZMod.periodicCrossCorr_interleavedZadoffChu`,
    `ZMod.periodicCrossCorr_interleavedZadoffChu_one_eq_literal`, `ZMod.literalPccfRhs`,
    `ZMod.isIrreducibleQPP_eight_two_three_one`, `ZMod.periodicCrossCorr_eight_ne_literalPccfRhs`,
    `ZMod.periodicCrossCorr_interleavedZadoffChu_zero`.
  - Section IV, Example 5 (lines 344–346): `ZMod.example5QPP0`, `ZMod.example5QPP1`,
    `ZMod.isQuadraticPermPoly_example5QPP0_two`, `ZMod.isQuadraticPermPoly_example5QPP1_two`,
    `ZMod.periodicCrossCorr_example5_two`, `ZMod.isIrreducibleQPP_example5QPP0`,
    `ZMod.isIrreducibleQPP_example5QPP1`, `ZMod.example5QPP0_ne_example5QPP1`,
    `ZMod.qppModulationSeq_example5_mul_star`,
    `ZMod.periodicCrossCorr_qppModulationSeq_example5_zero`,
    `ZMod.periodicCrossCorr_example5_zero`.
  - Section IV, Example 6 and `\label{eq:w0}`–`\label{eq:w3}` (lines 349–366):
    `ZMod.example6QPP`, `ZMod.isIrreducibleQPP_example6QPP`,
    `ZMod.qppModulationSeq_example6_add_sixteen`, `ZMod.periodicCrossCorr_example6`,
    `ZMod.example6ModVec0`, `ZMod.example6ModVec1`, `ZMod.example6ModVec2`, `ZMod.example6ModVec3`,
    `ZMod.qppModulationSeq_example6_zero`, `ZMod.qppModulationSeq_example6_one`,
    `ZMod.qppModulationSeq_example6_two`, `ZMod.qppModulationSeq_example6_three`.

## Formalization Notes

Two minor statement details in Section IV of `arXiv:2306.15945` are refined formally:

1. **Section IV, Eq. (36) (`\label{eq:pccf}`, lines 340–342)**: the printed PCCF expression writes
   $C(d) = W_N^{-(d + (N \bmod 2) + 2q)d/2}$ and $W_N^{-d k}$ (which assumes unit root index
   $u = 1$, cf. `ZMod.periodicCrossCorr_interleavedZadoffChu_one_eq_literal`). For general coprime
   root index $u$, both factors scale in exponent by $u$, namely
   $C_u(d) = W_N^{-u(d + (N \bmod 2) + 2q)d/2}$ and $W_N^{-u d k}$
   (`ZMod.periodicCrossCorr_interleavedZadoffChu_intCast`); at $N = 8, u = 3, q = 0, d = 3$ on the
   irreducible QPPs $2k^2 + k$ and $2k^2 + 3k + 1 \pmod 8$, the actual cross-correlation equals $8$
   whereas the $u$-omitted right-hand side vanishes
   (`ZMod.periodicCrossCorr_eight_ne_literalPccfRhs`).
   At $d = 0$, $C_u(0) = W_N^0 = 1$ and $W_N^0 = 1$ for every $u$, so all zero-lag orthogonality
   conclusions in Section IV are unaffected (`ZMod.periodicCrossCorr_interleavedZadoffChu_zero`).
2. **Section IV, Example 5 (line 345)**: the parameter range is printed as $n_0 \ge 2$ for
   $N = 2^{n_0}$, $\pi_0[k] = 2k^2 + k$, and $\pi_1[k] = 2k^2 + (N/2 + 1)k \pmod N$. At the
   boundary $n_0 = 2$ ($N = 4$), $(2k^2 + 3k)^2 \equiv (2k^2 + k)^2 \pmod 8$ for all $k$, so the two
   interleaved sequences coincide identically and have zero-lag cross-correlation $4 \neq 0$
   (`ZMod.periodicCrossCorr_example5_two`). For all $n_0 \ge 3$ ($N \ge 8$) and every odd root $u$,
   $w_0[k]\,w_1^*[k] = (-1)^{k^2}$ and $\theta_{0,1}(0) = 0$ hold as stated
   (`ZMod.qppModulationSeq_example5_mul_star`, `ZMod.periodicCrossCorr_example5_zero`).
-/

public section

open scoped BigOperators PaperLib.ZMod
open Polynomial PaperLib.ZMod

namespace ZMod

/-! ### Private Arithmetic and Root-of-Unity Helpers -/

section PrivateHelpers

private lemma even_poly_factor (k : ℤ) : ∃ r : ℤ, (k ^ 2 + 4 * k + 7) * (k + 2) = 2 * r := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨((2 * m) ^ 2 + 4 * (2 * m) + 7) * (m + 1), by ring⟩
  · exact ⟨(2 * m ^ 2 + 6 * m + 6) * (2 * m + 3), by ring⟩

private lemma even_mul_add_one_int (a : ℤ) : ∃ r : ℤ, a * (a + 1) = 2 * r := by
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (2 * m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

private lemma odd_of_gcd_pow_two {u : ℤ} {n : ℕ} (hn : 0 < n)
    (hu : Int.gcd u (2 ^ n : ℕ) = 1) : ∃ t : ℤ, u = 2 * t + 1 := by
  rcases Int.even_or_odd u with ⟨t, ht⟩ | ⟨t, ht⟩
  · exfalso
    have h2u : (2 : ℤ) ∣ u := ⟨t, by linarith⟩
    have h2pow : (2 : ℤ) ∣ ((2 ^ n : ℕ) : ℤ) := by
      push_cast
      exact dvd_pow_self (2 : ℤ) (by omega)
    have h2g : (2 : ℤ) ∣ (Int.gcd u (2 ^ n : ℕ) : ℤ) := Int.dvd_coe_gcd h2u h2pow
    rw [hu, Nat.cast_one] at h2g
    omega
  · exact ⟨t, ht⟩

private lemma twiddleHalf_self_natCast (N : ℕ) [NeZero N] :
    twiddleHalf N (N : ℤ) = -1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [twiddleHalf_eq_exp]
  have hexp : -Real.pi * Complex.I * ((N : ℤ) : ℂ) / (N : ℂ) = -(Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma twiddleHalf_natCast_mul_nat (N : ℕ) [NeZero N] (m : ℕ) :
    twiddleHalf N ((N : ℤ) * (m : ℤ)) = (-1 : ℂ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (N : ℤ) * ((m + 1 : ℕ) : ℤ) = (N : ℤ) * (m : ℤ) + (N : ℤ) := by
      push_cast
      ring
    rw [hstep, twiddleHalf_add, ih, twiddleHalf_self_natCast, pow_succ]

private lemma neg_one_pow_sq (k : ℕ) : (-1 : ℂ) ^ (k ^ 2) = (-1 : ℂ) ^ k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m) ^ 2 = 2 * (2 * m ^ 2) := by ring
    have h2 : m + m = 2 * m := by ring
    rw [h1, h2, pow_mul, pow_mul]
    norm_num
  · have h1 : (2 * m + 1) ^ 2 = 2 * (2 * m ^ 2 + 2 * m) + 1 := by ring
    rw [h1, pow_add, pow_mul, pow_add (-1 : ℂ) (2 * m) 1, pow_mul]
    norm_num

private lemma isIrreducibleQPP_two_pow_two_odd {n₀ : ℕ} (hn₀ : 3 ≤ n₀) {b : ℤ}
    (hb : ¬ (2 : ℤ) ∣ b) :
    IsIrreducibleQPP (qppPoly (2 : ZMod (2 ^ n₀)) (b : ZMod (2 ^ n₀)) 0) := by
  have hcast : qppPoly (2 : ZMod (2 ^ n₀)) (b : ZMod (2 ^ n₀)) 0 =
      qppPoly ((2 : ℤ) : ZMod (2 ^ n₀)) (b : ZMod (2 ^ n₀)) ((0 : ℤ) : ZMod (2 ^ n₀)) := by
    norm_num
  rw [hcast, isIrreducibleQPP_qppPoly_intCast_iff, isQPPCoeffMod_iff]
  refine ⟨⟨fun ⟨_, h4⟩ ↦ False.elim (h4 ⟨2 ^ (n₀ - 2), by
      conv_lhs => rw [show n₀ = 2 + (n₀ - 2) by omega, pow_add]
      ring⟩),
    fun _ ↦ ⟨hb, ⟨1, rfl⟩⟩, fun p hp hp2 hp_dvd ↦ ?_⟩, ?_⟩
  · have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hp_dvd
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd2
    omega
  · intro hdvd
    have hnat : 2 ^ n₀ ∣ 4 := by
      have hrew : (2 : ℤ) * 2 = ((4 : ℕ) : ℤ) := by norm_num
      rw [hrew, Int.natCast_dvd_natCast] at hdvd
      exact hdvd
    have hle := Nat.le_of_dvd (by omega) hnat
    have hge : 8 ≤ 2 ^ n₀ := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n₀ := Nat.pow_le_pow_right (by omega) hn₀
    omega

end PrivateHelpers

/-! ### Section IV: Repaired PCCF Formula, Counterexample, and Zero-Lag Form -/

section PccfFactorization

/-- Periodic cross-correlation of two
interleaved Zadoff–Chu sequences sharing the carrier `zadoffChu N u q` at integer lag $d \in
\mathbb{Z}$, retaining the root index $u$ in both twiddle factors. -/
theorem periodicCrossCorr_interleavedZadoffChu_intCast (N : ℕ) [NeZero N] (u q : ℤ)
    (f g : (ZMod N)[X]) (d : ℤ) :
    periodicCrossCorr (interleavedZadoffChu N u q f) (interleavedZadoffChu N u q g) (d : ZMod N) =
      twiddleHalf N (-u * (d + (N % 2 : ℕ) + 2 * q) * d) *
        ∑ k : ZMod N,
          qppModulationSeq N u q f k * star (qppModulationSeq N u q g (k + (d : ZMod N))) *
            twiddle N (-(u * d * (k.val : ℤ))) := by
  rw [← gclSeq_qppModulationSeq N u q f, ← gclSeq_qppModulationSeq N u q g]
  exact periodicCrossCorr_gclSeq_zadoffChu_intCast N u q
    (qppModulationSeq N u q f) (qppModulationSeq N u q g) d

/-- Periodic cross-correlation of two
interleaved Zadoff–Chu sequences sharing `zadoffChu N u q` at cyclic lag $d \in
\mathbb{Z}/N\mathbb{Z}$. -/
theorem periodicCrossCorr_interleavedZadoffChu (N : ℕ) [NeZero N] (u q : ℤ)
    (f g : (ZMod N)[X]) (d : ZMod N) :
    periodicCrossCorr (interleavedZadoffChu N u q f) (interleavedZadoffChu N u q g) d =
      star (zadoffChu N u q d) *
        ∑ k : ZMod N,
          qppModulationSeq N u q f k * star (qppModulationSeq N u q g (k + d)) *
            stdAddChar ((u : ZMod N) * d * k) := by
  rw [← gclSeq_qppModulationSeq N u q f, ← gclSeq_qppModulationSeq N u q g]
  exact periodicCrossCorr_gclSeq_zadoffChu N u q
    (qppModulationSeq N u q f) (qppModulationSeq N u q g) d

/-- Cross-correlation expression omitting the root index $u$ from $C_u(d)$ and $W_N^{-u d k}$. -/
noncomputable def literalPccfRhs (N : ℕ) [NeZero N] (u q : ℤ) (f g : (ZMod N)[X]) (d : ℤ) : ℂ :=
  twiddleHalf N (-(d + (N % 2 : ℕ) + 2 * q) * d) *
    ∑ k : ZMod N,
      qppModulationSeq N u q f k * star (qppModulationSeq N u q g (k + (d : ZMod N))) *
        twiddle N (-(d * (k.val : ℤ)))

/-- Definitional formula for `ZMod.literalPccfRhs`. -/
theorem literalPccfRhs_def (N : ℕ) [NeZero N] (u q : ℤ) (f g : (ZMod N)[X]) (d : ℤ) :
    literalPccfRhs N u q f g d =
      twiddleHalf N (-(d + (N % 2 : ℕ) + 2 * q) * d) *
        ∑ k : ZMod N,
          qppModulationSeq N u q f k * star (qppModulationSeq N u q g (k + (d : ZMod N))) *
            twiddle N (-(d * (k.val : ℤ))) := by rfl

/-- When $u = 1$, the periodic cross-correlation agrees identically with the printed expression
`ZMod.literalPccfRhs`. -/
theorem periodicCrossCorr_interleavedZadoffChu_one_eq_literal (N : ℕ) [NeZero N] (q : ℤ)
    (f g : (ZMod N)[X]) (d : ℤ) :
    periodicCrossCorr (interleavedZadoffChu N 1 q f) (interleavedZadoffChu N 1 q g) (d : ZMod N) =
      literalPccfRhs N 1 q f g d := by
  rw [periodicCrossCorr_interleavedZadoffChu_intCast, literalPccfRhs_def]
  simp

/-- $\pi[k] = 2k^2 + 3k + 1 \pmod 8$ is an irreducible QPP on `ZMod 8`. -/
theorem isIrreducibleQPP_eight_two_three_one :
    IsIrreducibleQPP (qppPoly (2 : ZMod 8) 3 1) := by
  have hcast : qppPoly (2 : ZMod 8) 3 1 =
      qppPoly ((2 : ℤ) : ZMod 8) ((3 : ℤ) : ZMod 8) ((1 : ℤ) : ZMod 8) := by norm_num
  rw [hcast, isIrreducibleQPP_qppPoly_intCast_iff, isQPPCoeffMod_iff]
  refine ⟨⟨fun ⟨_, h4⟩ ↦ absurd (by decide : 4 ∣ 8) h4, fun _ ↦ ⟨by omega, ⟨1, rfl⟩⟩,
    fun p hp hp2 hp8 ↦ ?_⟩, by omega⟩
  have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hp8)
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd2
  omega

/-- Discrepancy witness for `literalPccfRhs` on the irreducible QPPs
$f(k) = 2k^2 + k$ (`ZMod.isIrreducibleQPP_example2QPP0`) and $g(k) = 2k^2 + 3k + 1$
(`ZMod.isIrreducibleQPP_eight_two_three_one`) modulo $N = 8$ at coprime root $u = 3$, $q = 0$, and
lag $d = 3$: the actual cross-correlation equals $8$, whereas `literalPccfRhs` equals $0$. -/
theorem periodicCrossCorr_eight_ne_literalPccfRhs :
    periodicCrossCorr (interleavedZadoffChu 8 3 0 (qppPoly 2 1 0))
        (interleavedZadoffChu 8 3 0 (qppPoly 2 3 1)) 3 ≠
      literalPccfRhs 8 3 0 (qppPoly 2 1 0) (qppPoly 2 3 1) 3 := by
  let f : (ZMod 8)[X] := qppPoly 2 1 0
  let g : (ZMod 8)[X] := qppPoly 2 3 1
  have hy_eq : ∀ k : ZMod 8,
      interleavedZadoffChu 8 3 0 g (k + 3) = interleavedZadoffChu 8 3 0 f k := by
    intro k
    let m : ℤ := (k.val : ℤ)
    have hf_eval : f.eval k = ((2 * m ^ 2 + m : ℤ) : ZMod 8) := by
      dsimp only [f]
      rw [eval_qppPoly]
      simp only [m, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
        ZMod.natCast_zmod_val]
      ring
    have hg_eval : g.eval (k + 3) = ((2 * (m + 3) ^ 2 + 3 * (m + 3) + 1 : ℤ) : ZMod 8) := by
      dsimp only [g]
      rw [eval_qppPoly]
      simp only [m, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one,
        Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [interleavedZadoffChu_apply, interleavedZadoffChu_apply, hg_eval, hf_eval,
      zadoffChu_intCast, zadoffChu_intCast]
    rcases even_poly_factor m with ⟨r, hr⟩
    refine twiddleHalf_congr_mod ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨-(21 * r), ?_⟩
    have hmod : ((8 % 2 : ℕ) : ℤ) = 0 := rfl
    rw [hmod]
    calc 3 * (2 * m ^ 2 + m + 0 + 2 * 0) * (2 * m ^ 2 + m) -
          3 * (2 * (m + 3) ^ 2 + 3 * (m + 3) + 1 + 0 + 2 * 0) *
            (2 * (m + 3) ^ 2 + 3 * (m + 3) + 1)
        = -(168 * ((m ^ 2 + 4 * m + 7) * (m + 2))) := by ring
      _ = -(168 * (2 * r)) := by rw [hr]
      _ = 2 * (8 : ℤ) * -(21 * r) := by ring
  have hlhs : periodicCrossCorr (interleavedZadoffChu 8 3 0 f)
      (interleavedZadoffChu 8 3 0 g) 3 = (8 : ℂ) := by
    rw [periodicCrossCorr_apply]
    have h1 : ∀ k : ZMod 8, interleavedZadoffChu 8 3 0 f k *
        star (interleavedZadoffChu 8 3 0 g (k + 3)) = 1 := fun k ↦ by
      rw [hy_eq k]
      exact (isConstantAmplitude_interleavedZadoffChu 8 3 0 f).mul_star k
    rw [Finset.sum_congr rfl fun k _ ↦ h1 k]
    simp
  have hrhs : literalPccfRhs 8 3 0 f g 3 = 0 := by
    rw [literalPccfRhs_def]
    have h3cast : ((3 : ℤ) : ZMod 8) = 3 := rfl
    have hterm : ∀ k : ZMod 8,
        qppModulationSeq 8 3 0 f k * star (qppModulationSeq 8 3 0 g (k + ((3 : ℤ) : ZMod 8))) *
            twiddle 8 (-(3 * (k.val : ℤ))) =
          twiddleHalf 8 27 * stdAddChar ((-6 : ZMod 8) * k) := by
      intro k
      let m : ℤ := (k.val : ℤ)
      have hk : k = (m : ZMod 8) := by simp [m]
      have hk3 : k + 3 = ((m + 3 : ℤ) : ZMod 8) := by simp [m]
      have hunit : interleavedZadoffChu 8 3 0 f k * star (interleavedZadoffChu 8 3 0 f k) = 1 :=
        (isConstantAmplitude_interleavedZadoffChu 8 3 0 f).mul_star k
      have hprod : qppModulationSeq 8 3 0 f k *
          star (qppModulationSeq 8 3 0 g (k + ((3 : ℤ) : ZMod 8))) =
          star (zadoffChu 8 3 0 k) * zadoffChu 8 3 0 (k + 3) := by
        rw [h3cast, qppModulationSeq_apply, qppModulationSeq_apply, hy_eq k, star_mul, star_star]
        linear_combination star (zadoffChu 8 3 0 k) * zadoffChu 8 3 0 (k + 3) * hunit
      rw [hprod, hk3]
      nth_rw 1 [hk]
      rw [zadoffChu_intCast, zadoffChu_intCast, star_twiddleHalf,
        ← twiddleHalf_two_mul 8 (-(3 * m)), ← twiddleHalf_add, ← twiddleHalf_add]
      have hsplit : -(3 * (m + ((8 % 2 : ℕ) : ℤ) + 2 * 0) * m) +
            3 * (m + 3 + ((8 % 2 : ℕ) : ℤ) + 2 * 0) * (m + 3) + 2 * -(3 * m) =
          27 + 2 * (6 * m) := by
        change -(3 * (m + 0 + 2 * 0) * m) + 3 * (m + 3 + 0 + 2 * 0) * (m + 3) + 2 * -(3 * m) =
          27 + 2 * (6 * m)
        ring
      rw [hsplit, twiddleHalf_add, twiddleHalf_two_mul]
      congr 1
      have h6 : (6 * m : ℤ) = -((-6 * m : ℤ)) := by ring
      rw [h6, twiddle_neg_eq_stdAddChar]
      congr 1
      simp [m]
    have hsum_eq : (∑ k : ZMod 8,
          qppModulationSeq 8 3 0 f k * star (qppModulationSeq 8 3 0 g (k + ((3 : ℤ) : ZMod 8))) *
            twiddle 8 (-(3 * (k.val : ℤ)))) =
        twiddleHalf 8 27 * ∑ k : ZMod 8, stdAddChar ((-6 : ZMod 8) * k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hterm k
    have hne0 : (-6 : ZMod 8) ≠ 0 := by decide
    have hchar0 : ∑ k : ZMod 8, stdAddChar ((-6 : ZMod 8) * k) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar 8 hne0)
    dsimp only [f, g] at hsum_eq
    rw [hsum_eq, hchar0]
    ring
  rw [hlhs, hrhs]
  norm_num

/-- **Zero-lag orthogonality equivalence**: at lag $d = 0$, the periodic
cross-correlation of two interleaved Zadoff–Chu sequences sharing `zadoffChu N u q` equals the
zero-lag periodic cross-correlation of their GCL modulation sequences $w_f$ and $w_g$. -/
theorem periodicCrossCorr_interleavedZadoffChu_zero (N : ℕ) [NeZero N] (u q : ℤ)
    (f g : (ZMod N)[X]) :
    periodicCrossCorr (interleavedZadoffChu N u q f) (interleavedZadoffChu N u q g) 0 =
      periodicCrossCorr (qppModulationSeq N u q f) (qppModulationSeq N u q g) 0 := by
  rw [periodicCrossCorr_interleavedZadoffChu, periodicCrossCorr_apply]
  simp

end PccfFactorization

/-! ### Example 5: Power-of-Two Orthogonal Pair and `n₀ = 2` Boundary Counterexample -/

section Example5

/-- The quadratic polynomial $\pi_0[k] = 2k^2 + k \pmod{2^{n_0}}$ on `ZMod (2 ^ n₀)`. -/
noncomputable def example5QPP0 (n₀ : ℕ) : (ZMod (2 ^ n₀))[X] :=
  qppPoly 2 1 0

/-- Definitional formula for `ZMod.example5QPP0`. -/
theorem example5QPP0_def (n₀ : ℕ) :
    example5QPP0 n₀ = qppPoly 2 1 0 := by rfl

/-- Pointwise evaluation formula for `ZMod.example5QPP0`. -/
@[simp, grind =]
theorem eval_example5QPP0 (n₀ : ℕ) (k : ZMod (2 ^ n₀)) :
    (example5QPP0 n₀).eval k = 2 * k ^ 2 + k := by
  rw [example5QPP0_def, eval_qppPoly]
  ring

/-- The quadratic polynomial $\pi_1[k] = 2k^2 + (2^{n_0 - 1} + 1)k \pmod{2^{n_0}}$ on
`ZMod (2 ^ n₀)`. -/
noncomputable def example5QPP1 (n₀ : ℕ) : (ZMod (2 ^ n₀))[X] :=
  qppPoly 2 ((2 ^ (n₀ - 1) + 1 : ℕ) : ZMod (2 ^ n₀)) 0

/-- Definitional formula for `ZMod.example5QPP1`. -/
theorem example5QPP1_def (n₀ : ℕ) :
    example5QPP1 n₀ = qppPoly 2 ((2 ^ (n₀ - 1) + 1 : ℕ) : ZMod (2 ^ n₀)) 0 := by rfl

/-- Pointwise evaluation formula for `ZMod.example5QPP1`. -/
@[simp, grind =]
theorem eval_example5QPP1 (n₀ : ℕ) (k : ZMod (2 ^ n₀)) :
    (example5QPP1 n₀).eval k =
      2 * k ^ 2 + ((2 ^ (n₀ - 1) + 1 : ℕ) : ZMod (2 ^ n₀)) * k := by
  rw [example5QPP1_def, eval_qppPoly]
  ring

/-- At $n_0 = 2$ ($N = 4$), `example5QPP0 2` ($2k^2 + k \pmod 4$) is a valid QPP on `ZMod 4`. -/
theorem isQuadraticPermPoly_example5QPP0_two :
    IsQuadraticPermPoly (example5QPP0 2) := by
  simpa [example5QPP0_def] using
    isQuadraticPermPoly_two_pow (n₀ := 2) (v := 1) (by omega) (by omega)

/-- At $n_0 = 2$ ($N = 4$), `example5QPP1 2` ($2k^2 + 3k \pmod 4$) is a valid QPP on `ZMod 4`. -/
theorem isQuadraticPermPoly_example5QPP1_two :
    IsQuadraticPermPoly (example5QPP1 2) := by
  rw [example5QPP1_def]
  have hcast : qppPoly (2 : ZMod (2 ^ 2)) (((2 ^ (2 - 1) + 1 : ℕ) : ZMod (2 ^ 2))) 0 =
      qppPoly ((2 : ℤ) : ZMod 4) ((3 : ℤ) : ZMod 4) ((0 : ℤ) : ZMod 4) := by rfl
  rw [hcast, isQuadraticPermPoly_qppPoly_intCast_iff, isQPPCoeffMod_iff]
  refine ⟨by omega, ⟨fun ⟨_, h4⟩ ↦ absurd (dvd_refl 4) h4, fun _ ↦ ⟨by omega, ⟨1, rfl⟩⟩,
    fun p hp hp2 hp4 ↦ ?_⟩⟩
  have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hp4)
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd2
  omega

/-- **Boundary non-orthogonality at $n_0 = 2$ ($N = 4$)**: for *every* root $u \in \mathbb{Z}$,
the two interleaved sequences coincide identically on `ZMod 4`, so their zero-lag cross-correlation
equals $4 \neq 0$. -/
theorem periodicCrossCorr_example5_two (u : ℤ) :
    periodicCrossCorr (interleavedZadoffChu (2 ^ 2) u 0 (example5QPP0 2))
      (interleavedZadoffChu (2 ^ 2) u 0 (example5QPP1 2)) 0 = 4 := by
  have heq : interleavedZadoffChu (2 ^ 2) u 0 (example5QPP0 2) =
      interleavedZadoffChu (2 ^ 2) u 0 (example5QPP1 2) := by
    ext k
    let m : ℤ := (k.val : ℤ)
    have he0 : (example5QPP0 2).eval k = ((2 * m ^ 2 + m : ℤ) : ZMod (2 ^ 2)) := by
      rw [eval_example5QPP0]
      simp only [m, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    have he1 : (example5QPP1 2).eval k = ((2 * m ^ 2 + 3 * m : ℤ) : ZMod (2 ^ 2)) := by
      rw [eval_example5QPP1]
      have h3 : ((2 ^ (2 - 1) + 1 : ℕ) : ZMod (2 ^ 2)) = 3 := by rfl
      rw [h3]
      simp only [m, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    rw [interleavedZadoffChu_apply, interleavedZadoffChu_apply, he0, he1,
      zadoffChu_intCast, zadoffChu_intCast]
    rcases even_mul_add_one_int m with ⟨r, hr⟩
    refine twiddleHalf_congr_mod ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨2 * u * m * r, ?_⟩
    have hmod : (((2 ^ 2) % 2 : ℕ) : ℤ) = 0 := rfl
    rw [hmod]
    calc u * (2 * m ^ 2 + 3 * m + 0 + 2 * 0) * (2 * m ^ 2 + 3 * m) -
          u * (2 * m ^ 2 + m + 0 + 2 * 0) * (2 * m ^ 2 + m)
        = 8 * u * m * (m * (m + 1)) := by ring
      _ = 8 * u * m * (2 * r) := by rw [hr]
      _ = 2 * ((2 ^ 2 : ℕ) : ℤ) * (2 * u * m * r) := by push_cast; ring
  rw [← heq, ← periodicAutoCorr_apply,
    (isConstantAmplitude_interleavedZadoffChu (2 ^ 2) u 0 (example5QPP0 2)).periodicAutoCorr_zero]
  norm_num

/-- For $n_0 \ge 3$, `example5QPP0 n₀` ($2k^2 + k \pmod{2^{n_0}}$) is an irreducible QPP. -/
theorem isIrreducibleQPP_example5QPP0 {n₀ : ℕ} (hn₀ : 3 ≤ n₀) :
    IsIrreducibleQPP (example5QPP0 n₀) := by
  simpa [example5QPP0_def] using
    isIrreducibleQPP_two_pow (n₀ := n₀) (v := 1) (by omega) (by omega)

/-- For $n_0 \ge 3$, `example5QPP1 n₀` ($2k^2 + (2^{n_0 - 1} + 1)k \pmod{2^{n_0}}$) is an
irreducible QPP. -/
theorem isIrreducibleQPP_example5QPP1 {n₀ : ℕ} (hn₀ : 3 ≤ n₀) :
    IsIrreducibleQPP (example5QPP1 n₀) := by
  rw [example5QPP1_def]
  have hodd : ¬ (2 : ℤ) ∣ ((2 ^ (n₀ - 1) + 1 : ℕ) : ℤ) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n₀ - 1 ≠ 0) with ⟨m, hm⟩
    rw [hm, pow_succ']
    push_cast
    omega
  simpa using isIrreducibleQPP_two_pow_two_odd hn₀ hodd

/-- For $n_0 \ge 2$, `example5QPP0 n₀` and `example5QPP1 n₀` are distinct polynomials. -/
theorem example5QPP0_ne_example5QPP1 {n₀ : ℕ} (hn₀ : 2 ≤ n₀) :
    example5QPP0 n₀ ≠ example5QPP1 n₀ := by
  intro heq
  have hcoeff := congrArg (fun p ↦ p.coeff 1) heq
  rw [example5QPP0_def, example5QPP1_def, coeff_qppPoly_one, coeff_qppPoly_one] at hcoeff
  have hzero : ((2 ^ (n₀ - 1) : ℕ) : ZMod (2 ^ n₀)) = 0 := by
    push_cast at hcoeff ⊢
    linear_combination -hcoeff
  rw [ZMod.natCast_eq_zero_iff] at hzero
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero (n₀ - 1) (by omega))) hzero
  have hlt : 2 ^ (n₀ - 1) < 2 ^ n₀ := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- For all $n_0 \ge 3$, every coprime root
$\gcd(u, 2^{n_0}) = 1$, and every $k \in \mathbb{N}$,
$w_0[k]\,\overline{w_1[k]} = (-1)^{k^2}$. -/
theorem qppModulationSeq_example5_mul_star {n₀ : ℕ} (hn₀ : 3 ≤ n₀) {u : ℤ}
    (hu : Int.gcd u (2 ^ n₀) = 1) (k : ℕ) :
    qppModulationSeq (2 ^ n₀) u 0 (example5QPP0 n₀) (k : ZMod (2 ^ n₀)) *
      star (qppModulationSeq (2 ^ n₀) u 0 (example5QPP1 n₀) (k : ZMod (2 ^ n₀))) =
        (-1 : ℂ) ^ (k ^ 2) := by
  rcases odd_of_gcd_pow_two (by omega : 0 < n₀) hu with ⟨t, rfl⟩
  let H : ℤ := (2 ^ (n₀ - 1) : ℕ)
  let Q : ℤ := (2 ^ (n₀ - 3) : ℕ)
  have hN_eq : ((2 ^ n₀ : ℕ) : ℤ) = 2 * H := by
    dsimp only [H]
    exact_mod_cast (by
      conv_lhs => rw [show n₀ = (n₀ - 1) + 1 by omega, pow_succ'] :
      2 ^ n₀ = 2 * 2 ^ (n₀ - 1))
  have hH_eq : H = 4 * Q := by
    dsimp only [H, Q]
    exact_mod_cast (by
      conv_lhs => rw [show n₀ - 1 = (n₀ - 3) + 2 by omega, pow_add]
      ring : 2 ^ (n₀ - 1) = 4 * 2 ^ (n₀ - 3))
  have hmod2 : (2 ^ n₀) % 2 = 0 := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n₀ ≠ 0) with ⟨m, rfl⟩
    rw [pow_succ']
    omega
  have hp0 : example5QPP0 n₀ =
      qppPoly ((2 : ℤ) : ZMod (2 ^ n₀)) ((1 : ℤ) : ZMod (2 ^ n₀)) ((0 : ℤ) : ZMod (2 ^ n₀)) := by
    rw [example5QPP0_def]
    norm_num
  have hp1 : example5QPP1 n₀ =
      qppPoly ((2 : ℤ) : ZMod (2 ^ n₀)) ((H + 1 : ℤ) : ZMod (2 ^ n₀))
        ((0 : ℤ) : ZMod (2 ^ n₀)) := by
    rw [example5QPP1_def]
    dsimp only [H]
    push_cast
    norm_num
  have hk_cast : (k : ZMod (2 ^ n₀)) = ((k : ℤ) : ZMod (2 ^ n₀)) := by simp
  rw [hp0, hp1, hk_cast,
    qppModulationSeq_qppPoly_zero_intCast (2 ^ n₀) (2 * t + 1) 2 1 0 (k : ℤ),
    qppModulationSeq_qppPoly_zero_intCast (2 ^ n₀) (2 * t + 1) 2 (H + 1) 0 (k : ℤ),
    star_twiddleHalf, ← twiddleHalf_add,
    ← twiddleHalf_natCast_mul_nat (2 ^ n₀) (k ^ 2)]
  have hH2 : H ^ 2 = 4 * H * Q := by
    conv_lhs => rw [sq]
    rw [hH_eq]
    ring
  refine twiddleHalf_congr_mod ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨(2 * t + 1) * ((k : ℤ) ^ 3 + Q * (k : ℤ) ^ 2) + (t + 1) * (k : ℤ) ^ 2, ?_⟩
  rw [hmod2, hN_eq]
  push_cast
  linear_combination (2 * t + 1) * (k : ℤ) ^ 2 * hH2

/-- For all $n_0 \ge 3$ and every coprime root
$\gcd(u, 2^{n_0}) = 1$, the GCL modulation sequences of `example5QPP0 n₀` and `example5QPP1 n₀` are
mutually orthogonal. -/
theorem periodicCrossCorr_qppModulationSeq_example5_zero {n₀ : ℕ} (hn₀ : 3 ≤ n₀) {u : ℤ}
    (hu : Int.gcd u (2 ^ n₀) = 1) :
    periodicCrossCorr (qppModulationSeq (2 ^ n₀) u 0 (example5QPP0 n₀))
      (qppModulationSeq (2 ^ n₀) u 0 (example5QPP1 n₀)) 0 = 0 := by
  rw [periodicCrossCorr_apply]
  have hterm : ∀ k : ZMod (2 ^ n₀),
      qppModulationSeq (2 ^ n₀) u 0 (example5QPP0 n₀) k *
        star (qppModulationSeq (2 ^ n₀) u 0 (example5QPP1 n₀) (k + 0)) =
          stdAddChar (((2 ^ (n₀ - 1) : ℕ) : ZMod (2 ^ n₀)) * k) := by
    intro k
    rw [add_zero]
    have hk : k = ((k.val : ℕ) : ZMod (2 ^ n₀)) := (ZMod.natCast_zmod_val k).symm
    nth_rw 1 [hk]
    nth_rw 2 [hk]
    rw [qppModulationSeq_example5_mul_star hn₀ hu k.val, neg_one_pow_sq,
      ← twiddleHalf_natCast_mul_nat (2 ^ n₀) k.val]
    have h2 : (((2 ^ n₀ : ℕ) : ℤ) * (k.val : ℤ)) =
        2 * (-(((2 ^ (n₀ - 1) : ℕ) : ℤ) * (k.val : ℤ)) +
          ((2 ^ n₀ : ℕ) : ℤ) * (k.val : ℤ)) := by
      have hpow : ((2 ^ n₀ : ℕ) : ℤ) = 2 * ((2 ^ (n₀ - 1) : ℕ) : ℤ) := by
        exact_mod_cast (by
          conv_lhs => rw [show n₀ = (n₀ - 1) + 1 by omega, pow_succ'] :
          2 ^ n₀ = 2 * 2 ^ (n₀ - 1))
      rw [hpow]
      ring
    rw [h2, twiddleHalf_two_mul]
    have hcongr : twiddle (2 ^ n₀)
          (-(((2 ^ (n₀ - 1) : ℕ) : ℤ) * (k.val : ℤ)) + ((2 ^ n₀ : ℕ) : ℤ) * (k.val : ℤ)) =
        twiddle (2 ^ n₀) (-(((2 ^ (n₀ - 1) : ℕ) : ℤ) * (k.val : ℤ))) := by
      refine twiddle_congr_mod ?_
      rw [Int.modEq_iff_dvd]
      exact ⟨-(k.val : ℤ), by ring⟩
    rw [hcongr, twiddle_neg_eq_stdAddChar]
    congr 1
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hsum : (∑ k : ZMod (2 ^ n₀),
        qppModulationSeq (2 ^ n₀) u 0 (example5QPP0 n₀) k *
          star (qppModulationSeq (2 ^ n₀) u 0 (example5QPP1 n₀) (k + 0))) =
      ∑ k : ZMod (2 ^ n₀), stdAddChar (((2 ^ (n₀ - 1) : ℕ) : ZMod (2 ^ n₀)) * k) :=
    Finset.sum_congr rfl fun k _ ↦ hterm k
  have hne0 : ((2 ^ (n₀ - 1) : ℕ) : ZMod (2 ^ n₀)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero (n₀ - 1) (by omega))) hdvd
    have hlt : 2 ^ (n₀ - 1) < 2 ^ n₀ := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  rw [hsum]
  exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar (2 ^ n₀) hne0)

/-- For all $n_0 \ge 3$ and every
coprime root $\gcd(u, 2^{n_0}) = 1$, the interleaved Zadoff–Chu sequences associated with
`example5QPP0 n₀` and `example5QPP1 n₀` at $q = 0$ have zero-lag cross-correlation $0$. -/
theorem periodicCrossCorr_example5_zero {n₀ : ℕ} (hn₀ : 3 ≤ n₀) {u : ℤ}
    (hu : Int.gcd u (2 ^ n₀) = 1) :
    periodicCrossCorr (interleavedZadoffChu (2 ^ n₀) u 0 (example5QPP0 n₀))
      (interleavedZadoffChu (2 ^ n₀) u 0 (example5QPP1 n₀)) 0 = 0 := by
  rw [periodicCrossCorr_interleavedZadoffChu_zero]
  exact periodicCrossCorr_qppModulationSeq_example5_zero hn₀ hu

end Example5

/-! ### Example 6: Four-Sequence Orthogonal Family on `ZMod 32` and Explicit Modulation Vectors -/

section Example6

/-- The four-element family of irreducible QPPs on `ZMod 32`:
$\pi_0[k] = 2k^2 + k$, $\pi_1[k] = 2k^2 + 3k$, $\pi_2[k] = 2k^2 + 17k$, and
$\pi_3[k] = 2k^2 + 19k \pmod{32}$. -/
noncomputable def example6QPP : Fin 4 → (ZMod 32)[X] :=
  ![qppPoly 2 1 0, qppPoly 2 3 0, qppPoly 2 17 0, qppPoly 2 19 0]

/-- Definitional formula for `ZMod.example6QPP`. -/
theorem example6QPP_def :
    example6QPP = ![qppPoly 2 1 0, qppPoly 2 3 0, qppPoly 2 17 0, qppPoly 2 19 0] := by rfl

/-- Evaluation of `ZMod.example6QPP` at index `0`. -/
@[simp] theorem example6QPP_zero : example6QPP 0 = qppPoly 2 1 0 := by rfl

/-- Evaluation of `ZMod.example6QPP` at index `1`. -/
@[simp] theorem example6QPP_one : example6QPP 1 = qppPoly 2 3 0 := by rfl

/-- Evaluation of `ZMod.example6QPP` at index `2`. -/
@[simp] theorem example6QPP_two : example6QPP 2 = qppPoly 2 17 0 := by rfl

/-- Evaluation of `ZMod.example6QPP` at index `3`. -/
@[simp] theorem example6QPP_three : example6QPP 3 = qppPoly 2 19 0 := by rfl

/-- All four polynomials in `ZMod.example6QPP` are irreducible QPPs on `ZMod 32`. -/
theorem isIrreducibleQPP_example6QPP (i : Fin 4) :
    IsIrreducibleQPP (example6QPP i) := by
  fin_cases i
  · simpa using isIrreducibleQPP_two_pow_two_odd (n₀ := 5) (b := 1) (by omega) (by omega)
  · simpa using isIrreducibleQPP_two_pow_two_odd (n₀ := 5) (b := 3) (by omega) (by omega)
  · simpa using isIrreducibleQPP_two_pow_two_odd (n₀ := 5) (b := 17) (by omega) (by omega)
  · simpa using isIrreducibleQPP_two_pow_two_odd (n₀ := 5) (b := 19) (by omega) (by omega)

private lemma qppModulationSeq_thirtyTwo_two_odd_add_sixteen {b : ℤ} (hb : ¬ (2 : ℤ) ∣ b)
    (k : ZMod 32) :
    qppModulationSeq 32 1 0 (qppPoly (2 : ZMod 32) (b : ZMod 32) 0) (k + 16) =
      qppModulationSeq 32 1 0 (qppPoly (2 : ZMod 32) (b : ZMod 32) 0) k := by
  rcases Int.even_or_odd b with ⟨r, hr⟩ | ⟨r, rfl⟩
  · exact absurd ⟨r, by linarith⟩ hb
  have hcast : qppPoly (2 : ZMod 32) ((2 * r + 1 : ℤ) : ZMod 32) 0 =
      qppPoly ((2 : ℤ) : ZMod 32) ((2 * r + 1 : ℤ) : ZMod 32) ((0 : ℤ) : ZMod 32) := by norm_num
  let m : ℤ := (k.val : ℤ)
  have hk : k = (m : ZMod 32) := by simp [m]
  have hk16 : k + 16 = ((m + 16 : ℤ) : ZMod 32) := by simp [m]
  rw [hcast, hk16, hk, qppModulationSeq_qppPoly_zero_add_intCast 32 1 2 (2 * r + 1) 0 m 16]
  have hw16 : qppModulationSeq 32 1 0
      (qppPoly ((2 : ℤ) : ZMod 32) ((2 * r + 1 : ℤ) : ZMod 32) ((0 : ℤ) : ZMod 32))
      ((16 : ℤ) : ZMod 32) = 1 := by
    rw [qppModulationSeq_qppPoly_zero_intCast, twiddleHalf_eq_one_iff]
    have hmod : ((32 % 2 : ℕ) : ℤ) = 0 := rfl
    rw [hmod]
    refine ⟨4096 + 256 * (2 * r + 1) + 16 * r * (r + 1), ?_⟩
    ring
  have htw1 : twiddleHalf 32
      (1 * (4 * 16 * 2 ^ 2 * m ^ 3 + 6 * 2 * 16 * (2 * 16 + (2 * r + 1)) * m ^ 2 +
        2 * 16 * (2 * 2 ^ 2 * 16 ^ 2 + 3 * (2 * r + 1) * 2 * 16 + (2 * r + 1) ^ 2 - 1 +
          2 * 2 * 0 + 2 * (32 % 2 : ℕ)) * m - 0 * (0 + (32 % 2 : ℕ)))) = 1 := by
    rw [twiddleHalf_eq_one_iff]
    have hmod : ((32 % 2 : ℕ) : ℤ) = 0 := rfl
    rw [hmod]
    refine ⟨4 * m ^ 3 + 3 * (33 + 2 * r) * m ^ 2 +
        (1024 + 48 * (2 * r + 1) + 2 * r * (r + 1)) * m, ?_⟩
    ring
  rw [hw16, htw1, mul_one, mul_one]

/-- All four modulation sequences `qppModulationSeq 32 1 0 (example6QPP i)` have period $16$. -/
theorem qppModulationSeq_example6_add_sixteen (i : Fin 4) (k : ZMod 32) :
    qppModulationSeq 32 1 0 (example6QPP i) (k + 16) =
      qppModulationSeq 32 1 0 (example6QPP i) k := by
  fin_cases i
  · simpa using qppModulationSeq_thirtyTwo_two_odd_add_sixteen (b := 1) (by omega) k
  · simpa using qppModulationSeq_thirtyTwo_two_odd_add_sixteen (b := 3) (by omega) k
  · simpa using qppModulationSeq_thirtyTwo_two_odd_add_sixteen (b := 17) (by omega) k
  · simpa using qppModulationSeq_thirtyTwo_two_odd_add_sixteen (b := 19) (by omega) k

private lemma cross_prod_eight_periodic {b₁ b₂ : ℤ} (hdiff : (2 : ℤ) ∣ b₁ - b₂)
    (hsum : (2 : ℤ) ∣ b₁ + b₂) (k : ZMod 32) :
    let y₁ := interleavedZadoffChu 32 1 0 (qppPoly (2 : ZMod 32) (b₁ : ZMod 32) 0)
    let y₂ := interleavedZadoffChu 32 1 0 (qppPoly (2 : ZMod 32) (b₂ : ZMod 32) 0)
    y₁ k * star (y₂ k) =
      y₁ (((k.val : ZMod 8).val : ℕ) : ZMod 32) *
        star (y₂ (((k.val : ZMod 8).val : ℕ) : ZMod 32)) := by
  dsimp only
  rcases hdiff with ⟨d, hd⟩
  rcases hsum with ⟨s, hs⟩
  let m : ℤ := (k.val : ℤ)
  let r : ℤ := ((k.val : ZMod 8).val : ℤ)
  have hmod8 : k.val % 8 = (k.val : ZMod 8).val := (ZMod.val_natCast 8 k.val).symm
  let q : ℤ := ((k.val / 8 : ℕ) : ℤ)
  have hm_eq : m = r + 8 * q := by
    dsimp only [m, r, q]
    have hnat : k.val = (k.val : ZMod 8).val + 8 * (k.val / 8) := by
      rw [← hmod8]
      exact (Nat.mod_add_div k.val 8).symm
    exact_mod_cast hnat
  have eval_prod : ∀ x : ℤ,
      interleavedZadoffChu 32 1 0 (qppPoly (2 : ZMod 32) (b₁ : ZMod 32) 0) (x : ZMod 32) *
        star (interleavedZadoffChu 32 1 0 (qppPoly (2 : ZMod 32) (b₂ : ZMod 32) 0)
          (x : ZMod 32)) =
        twiddleHalf 32 ((2 * x ^ 2 + b₁ * x) ^ 2 - (2 * x ^ 2 + b₂ * x) ^ 2) := by
    intro x
    rw [interleavedZadoffChu_apply, interleavedZadoffChu_apply, eval_qppPoly, eval_qppPoly]
    have hx1 : (2 : ZMod 32) * (x : ZMod 32) ^ 2 + (b₁ : ZMod 32) * (x : ZMod 32) + 0 =
        ((2 * x ^ 2 + b₁ * x : ℤ) : ZMod 32) := by push_cast; ring
    have hx2 : (2 : ZMod 32) * (x : ZMod 32) ^ 2 + (b₂ : ZMod 32) * (x : ZMod 32) + 0 =
        ((2 * x ^ 2 + b₂ * x : ℤ) : ZMod 32) := by push_cast; ring
    rw [hx1, hx2, zadoffChu_intCast, zadoffChu_intCast, star_twiddleHalf, ← twiddleHalf_add]
    have hmod32 : ((32 % 2 : ℕ) : ℤ) = 0 := rfl
    rw [hmod32]
    congr 1
    ring
  have hk_m : k = (m : ZMod 32) := by simp [m]
  have hr_cast : (((k.val : ZMod 8).val : ℕ) : ZMod 32) = (r : ZMod 32) := by simp [r]
  rw [hr_cast, hk_m, eval_prod m, eval_prod r]
  refine twiddleHalf_congr_mod ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨-(d * q * (3 * r ^ 2 + 24 * r * q + 64 * q ^ 2 + s * r + 4 * s * q)), ?_⟩
  have hfac : ∀ x : ℤ, (2 * x ^ 2 + b₁ * x) ^ 2 - (2 * x ^ 2 + b₂ * x) ^ 2 =
      (b₁ - b₂) * (4 * x ^ 3 + (b₁ + b₂) * x ^ 2) := fun x ↦ by ring
  rw [hfac r, hfac m, hd, hs, hm_eq]
  ring

private noncomputable def eighthRootVec : Fin 8 → ℂ :=
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  ![1, s - s * Complex.I, -Complex.I, -s - s * Complex.I,
    -1, -s + s * Complex.I, Complex.I, s + s * Complex.I]

private lemma twiddleHalf_thirtyTwo_eight :
    twiddleHalf 32 8 = (Real.sqrt 2 : ℂ)⁻¹ - (Real.sqrt 2 : ℂ)⁻¹ * Complex.I := by
  rw [twiddleHalf_eq_exp]
  have hexp : -Real.pi * Complex.I * ((8 : ℤ) : ℂ) / ((32 : ℕ) : ℂ) =
      ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hsqrt_eq : (Real.sqrt 2 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hne]
    linarith
  rw [hexp, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four, hsqrt_eq, Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_inv]
  ring

private lemma twiddleHalf_thirtyTwo_eight_mul_nat (m : ℕ) :
    twiddleHalf 32 (8 * (m : ℤ)) = (twiddleHalf 32 8) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 8 * ((m + 1 : ℕ) : ℤ) = 8 * (m : ℤ) + 8 := by
      push_cast
      ring
    rw [hstep, twiddleHalf_add, ih, pow_succ]

private lemma twiddleHalf_thirtyTwo_eight_fin (m : Fin 8) :
    twiddleHalf 32 (8 * ((m : ℕ) : ℤ)) = eighthRootVec m := by
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let ζ : ℂ := s - s * Complex.I
  have hs2 : s ^ 2 = (1 / 2 : ℂ) := by
    dsimp only [s]
    rw [inv_pow]
    have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [hsq]
    norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hz2 : ζ ^ 2 = -Complex.I := by
    dsimp only [ζ]
    linear_combination -2 * Complex.I * hs2 + s ^ 2 * hI2
  have hz3 : ζ ^ 3 = -s - s * Complex.I := by
    calc ζ ^ 3 = ζ ^ 2 * ζ := by ring
      _ = (-Complex.I) * (s - s * Complex.I) := by rw [hz2]
      _ = -s - s * Complex.I := by linear_combination s * hI2
  have hz4 : ζ ^ 4 = -1 := by
    calc ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
      _ = (-Complex.I) ^ 2 := by rw [hz2]
      _ = -1 := by linear_combination hI2
  have hz5 : ζ ^ 5 = -s + s * Complex.I := by
    calc ζ ^ 5 = ζ ^ 4 * ζ := by ring
      _ = (-1) * (s - s * Complex.I) := by rw [hz4]
      _ = -s + s * Complex.I := by ring
  have hz6 : ζ ^ 6 = Complex.I := by
    calc ζ ^ 6 = ζ ^ 4 * ζ ^ 2 := by ring
      _ = (-1) * (-Complex.I) := by rw [hz4, hz2]
      _ = Complex.I := by ring
  have hz7 : ζ ^ 7 = s + s * Complex.I := by
    calc ζ ^ 7 = ζ ^ 4 * ζ ^ 3 := by ring
      _ = (-1) * (-s - s * Complex.I) := by rw [hz4, hz3]
      _ = s + s * Complex.I := by ring
  rw [twiddleHalf_thirtyTwo_eight_mul_nat, twiddleHalf_thirtyTwo_eight]
  change ζ ^ (m : ℕ) = eighthRootVec m
  have hm : ∀ x : Fin 8,
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
  rcases hm m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [eighthRootVec]
  · simp [eighthRootVec, ζ, s]
  · simpa [eighthRootVec] using hz2
  · simpa [eighthRootVec, s] using hz3
  · simpa [eighthRootVec] using hz4
  · simpa [eighthRootVec, s] using hz5
  · simpa [eighthRootVec] using hz6
  · simpa [eighthRootVec, s] using hz7

private lemma twiddleHalf_thirtyTwo_sixteen_mul (m : Fin 4) :
    twiddleHalf 32 (16 * (m : ℕ)) = (![1, -Complex.I, -1, Complex.I] : Fin 4 → ℂ) m := by
  have hm : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases hm m with rfl | rfl | rfl | rfl
  · simp
  · simpa [eighthRootVec] using twiddleHalf_thirtyTwo_eight_fin 2
  · simpa [eighthRootVec] using twiddleHalf_thirtyTwo_eight_fin 4
  · simpa [eighthRootVec] using twiddleHalf_thirtyTwo_eight_fin 6

private lemma periodicCrossCorr_thirtyTwo_pair_zero {b₁ b₂ : ℤ}
    (hdiff : (2 : ℤ) ∣ b₁ - b₂) (hsum : (2 : ℤ) ∣ b₁ + b₂)
    (q : Fin 8 → Fin 4)
    (hq : ∀ r : Fin 8,
      ((2 * (r : ℤ) ^ 2 + b₁ * (r : ℤ)) ^ 2 - (2 * (r : ℤ) ^ 2 + b₂ * (r : ℤ)) ^ 2) % 64 =
        16 * ((q r : ℕ) : ℤ))
    (hq_sum : ∑ r : Fin 8, (![1, -Complex.I, -1, Complex.I] : Fin 4 → ℂ) (q r) = 0) :
    periodicCrossCorr
      (interleavedZadoffChu 32 1 0 (qppPoly (2 : ZMod 32) (b₁ : ZMod 32) 0))
      (interleavedZadoffChu 32 1 0 (qppPoly (2 : ZMod 32) (b₂ : ZMod 32) 0)) 0 = 0 := by
  let y₁ := interleavedZadoffChu 32 1 0 (qppPoly (2 : ZMod 32) (b₁ : ZMod 32) 0)
  let y₂ := interleavedZadoffChu 32 1 0 (qppPoly (2 : ZMod 32) (b₂ : ZMod 32) 0)
  rw [periodicCrossCorr_apply]
  have hdvd : 8 ∣ 32 := by decide
  let F : ℕ → ℂ := fun r ↦ y₁ (r : ZMod 32) * star (y₂ (r : ZMod 32))
  have hsum_red : (∑ k : ZMod 32, y₁ k * star (y₂ (k + 0))) =
      (32 / 8) • ∑ y : ZMod 8, F y.val := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
      (ZMod.sum_comp_natCast_val hdvd (fun y : ZMod 8 ↦ F y.val))
    rw [add_zero]
    exact cross_prod_eight_periodic hdiff hsum k
  rw [hsum_red, ZMod.sum_val_eq_sum_range, Finset.sum_range]
  have hF_eval : ∀ r : Fin 8,
      F (r : ℕ) = (![1, -Complex.I, -1, Complex.I] : Fin 4 → ℂ) (q r) := by
    intro r
    dsimp only [F, y₁, y₂]
    rw [interleavedZadoffChu_apply, interleavedZadoffChu_apply, eval_qppPoly, eval_qppPoly]
    have hx1 : (2 : ZMod 32) * ((r : ℕ) : ZMod 32) ^ 2 + (b₁ : ZMod 32) * ((r : ℕ) : ZMod 32) + 0 =
        ((2 * (r : ℤ) ^ 2 + b₁ * (r : ℤ) : ℤ) : ZMod 32) := by push_cast; ring
    have hx2 : (2 : ZMod 32) * ((r : ℕ) : ZMod 32) ^ 2 + (b₂ : ZMod 32) * ((r : ℕ) : ZMod 32) + 0 =
        ((2 * (r : ℤ) ^ 2 + b₂ * (r : ℤ) : ℤ) : ZMod 32) := by push_cast; ring
    rw [hx1, hx2, zadoffChu_intCast, zadoffChu_intCast, star_twiddleHalf, ← twiddleHalf_add,
      ← twiddleHalf_thirtyTwo_sixteen_mul (q r)]
    refine twiddleHalf_congr_mod ?_
    have hmod32 : ((32 % 2 : ℕ) : ℤ) = 0 := rfl
    rw [hmod32]
    have hexp_eq : 1 * (2 * (r : ℤ) ^ 2 + b₁ * (r : ℤ) + 0 + 2 * 0) *
          (2 * (r : ℤ) ^ 2 + b₁ * (r : ℤ)) +
        -(1 * (2 * (r : ℤ) ^ 2 + b₂ * (r : ℤ) + 0 + 2 * 0) *
          (2 * (r : ℤ) ^ 2 + b₂ * (r : ℤ))) =
        (2 * (r : ℤ) ^ 2 + b₁ * (r : ℤ)) ^ 2 - (2 * (r : ℤ) ^ 2 + b₂ * (r : ℤ)) ^ 2 := by ring
    rw [hexp_eq]
    have hmod64 : ((2 * (r : ℤ) ^ 2 + b₁ * (r : ℤ)) ^ 2 -
        (2 * (r : ℤ) ^ 2 + b₂ * (r : ℤ)) ^ 2) % (2 * (32 : ℤ)) =
        (16 * ((q r : ℕ) : ℤ)) % (2 * (32 : ℤ)) := by
      have hqr := hq r
      have hlt : 16 * ((q r : ℕ) : ℤ) < 64 := by
        have hqlt : (q r : ℕ) < 4 := (q r).isLt
        omega
      have hnn : 0 ≤ 16 * ((q r : ℕ) : ℤ) := by positivity
      change _ % 64 = (16 * ((q r : ℕ) : ℤ)) % 64
      rw [hqr, Int.emod_eq_of_lt hnn hlt]
    exact hmod64
  have hsum_fin : (∑ r : Fin 8, F (r : ℕ)) = 0 := by
    refine (Finset.sum_congr rfl fun r _ ↦ hF_eval r).trans hq_sum
  rw [hsum_fin, smul_zero]

/-- **Full $4 \times 4$ zero-lag orthonormality on `ZMod 32`**: for all $i, j \in \{0, 1, 2, 3\}$,
$\theta_{y_i, y_j}(0) = 32$ when $i = j$ and $0$ when $i \neq j$. -/
theorem periodicCrossCorr_example6 (i j : Fin 4) :
    periodicCrossCorr (interleavedZadoffChu 32 1 0 (example6QPP i))
      (interleavedZadoffChu 32 1 0 (example6QPP j)) 0 =
    if i = j then (32 : ℂ) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← periodicAutoCorr_apply]
    exact (isConstantAmplitude_interleavedZadoffChu 32 1 0 (example6QPP i)).periodicAutoCorr_zero
  · simp only [hij, ↓reduceIte]
    have hsymm : ∀ a b : Fin 4,
        periodicCrossCorr (interleavedZadoffChu 32 1 0 (example6QPP a))
          (interleavedZadoffChu 32 1 0 (example6QPP b)) 0 = 0 →
        periodicCrossCorr (interleavedZadoffChu 32 1 0 (example6QPP b))
          (interleavedZadoffChu 32 1 0 (example6QPP a)) 0 = 0 := by
      intro a b hab
      have hneg := periodicCrossCorr_neg
        (interleavedZadoffChu 32 1 0 (example6QPP b))
        (interleavedZadoffChu 32 1 0 (example6QPP a)) 0
      rw [neg_zero, hab, star_zero] at hneg
      exact hneg
    have h01 : periodicCrossCorr (interleavedZadoffChu 32 1 0 (example6QPP 0))
        (interleavedZadoffChu 32 1 0 (example6QPP 1)) 0 = 0 :=
      periodicCrossCorr_thirtyTwo_pair_zero (b₁ := 1) (b₂ := 3) ⟨-1, by omega⟩ ⟨2, by omega⟩
        ![0, 3, 2, 2, 0, 1, 2, 0] (by intro r; fin_cases r <;> decide)
        (by rw [Fin.sum_univ_eight]; dsimp; ring)
    have h02 : periodicCrossCorr (interleavedZadoffChu 32 1 0 (example6QPP 0))
        (interleavedZadoffChu 32 1 0 (example6QPP 2)) 0 = 0 :=
      periodicCrossCorr_thirtyTwo_pair_zero (b₁ := 1) (b₂ := 17) ⟨-8, by omega⟩ ⟨9, by omega⟩
        ![0, 2, 0, 2, 0, 2, 0, 2] (by intro r; fin_cases r <;> decide)
        (by rw [Fin.sum_univ_eight]; dsimp; ring)
    have h03 : periodicCrossCorr (interleavedZadoffChu 32 1 0 (example6QPP 0))
        (interleavedZadoffChu 32 1 0 (example6QPP 3)) 0 = 0 :=
      periodicCrossCorr_thirtyTwo_pair_zero (b₁ := 1) (b₂ := 19) ⟨-9, by omega⟩ ⟨10, by omega⟩
        ![0, 1, 2, 0, 0, 3, 2, 2] (by intro r; fin_cases r <;> decide)
        (by rw [Fin.sum_univ_eight]; dsimp; ring)
    have h12 : periodicCrossCorr (interleavedZadoffChu 32 1 0 (example6QPP 1))
        (interleavedZadoffChu 32 1 0 (example6QPP 2)) 0 = 0 :=
      periodicCrossCorr_thirtyTwo_pair_zero (b₁ := 3) (b₂ := 17) ⟨-7, by omega⟩ ⟨10, by omega⟩
        ![0, 3, 2, 0, 0, 1, 2, 2] (by intro r; fin_cases r <;> decide)
        (by rw [Fin.sum_univ_eight]; dsimp; ring)
    have h13 : periodicCrossCorr (interleavedZadoffChu 32 1 0 (example6QPP 1))
        (interleavedZadoffChu 32 1 0 (example6QPP 3)) 0 = 0 :=
      periodicCrossCorr_thirtyTwo_pair_zero (b₁ := 3) (b₂ := 19) ⟨-8, by omega⟩ ⟨11, by omega⟩
        ![0, 2, 0, 2, 0, 2, 0, 2] (by intro r; fin_cases r <;> decide)
        (by rw [Fin.sum_univ_eight]; dsimp; ring)
    have h23 : periodicCrossCorr (interleavedZadoffChu 32 1 0 (example6QPP 2))
        (interleavedZadoffChu 32 1 0 (example6QPP 3)) 0 = 0 :=
      periodicCrossCorr_thirtyTwo_pair_zero (b₁ := 17) (b₂ := 19) ⟨-1, by omega⟩ ⟨18, by omega⟩
        ![0, 3, 2, 2, 0, 1, 2, 0] (by intro r; fin_cases r <;> decide)
        (by rw [Fin.sum_univ_eight]; dsimp; ring)
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
      | exact hsymm 0 1 h01 | exact hsymm 0 2 h02 | exact hsymm 0 3 h03
      | exact hsymm 1 2 h12 | exact hsymm 1 3 h13 | exact hsymm 2 3 h23

/-! ### Explicit Length-`16` Modulation Vectors (`\label{eq:w0}`–`\label{eq:w3}`) -/

/-- Explicit $16$-element period vector of `qppModulationSeq 32 1 0 (example6QPP 0)`. -/
noncomputable def example6ModVec0 : Fin 16 → ℂ :=
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  ![1, s - s * Complex.I, -1, Complex.I,
    1, s + s * Complex.I, -1, -1,
    1, -s + s * Complex.I, -1, -Complex.I,
    1, -s - s * Complex.I, -1, 1]

/-- Definitional formula for `ZMod.example6ModVec0`. -/
theorem example6ModVec0_def :
    example6ModVec0 =
      let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
      ![1, s - s * Complex.I, -1, Complex.I,
        1, s + s * Complex.I, -1, -1,
        1, -s + s * Complex.I, -1, -Complex.I,
        1, -s - s * Complex.I, -1, 1] := by rfl

/-- Explicit $16$-element period vector of `qppModulationSeq 32 1 0 (example6QPP 1)`. -/
noncomputable def example6ModVec1 : Fin 16 → ℂ :=
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  ![1, -s - s * Complex.I, 1, -Complex.I,
    1, -s + s * Complex.I, 1, -1,
    1, s + s * Complex.I, 1, Complex.I,
    1, s - s * Complex.I, 1, 1]

/-- Definitional formula for `ZMod.example6ModVec1`. -/
theorem example6ModVec1_def :
    example6ModVec1 =
      let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
      ![1, -s - s * Complex.I, 1, -Complex.I,
        1, -s + s * Complex.I, 1, -1,
        1, s + s * Complex.I, 1, Complex.I,
        1, s - s * Complex.I, 1, 1] := by rfl

/-- Explicit $16$-element period vector of `qppModulationSeq 32 1 0 (example6QPP 2)`. -/
noncomputable def example6ModVec2 : Fin 16 → ℂ :=
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  ![1, -s + s * Complex.I, -1, -Complex.I,
    1, -s - s * Complex.I, -1, 1,
    1, s - s * Complex.I, -1, Complex.I,
    1, s + s * Complex.I, -1, -1]

/-- Definitional formula for `ZMod.example6ModVec2`. -/
theorem example6ModVec2_def :
    example6ModVec2 =
      let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
      ![1, -s + s * Complex.I, -1, -Complex.I,
        1, -s - s * Complex.I, -1, 1,
        1, s - s * Complex.I, -1, Complex.I,
        1, s + s * Complex.I, -1, -1] := by rfl

/-- Explicit $16$-element period vector of `qppModulationSeq 32 1 0 (example6QPP 3)`. -/
noncomputable def example6ModVec3 : Fin 16 → ℂ :=
  let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  ![1, s + s * Complex.I, 1, Complex.I,
    1, s - s * Complex.I, 1, 1,
    1, -s - s * Complex.I, 1, -Complex.I,
    1, -s + s * Complex.I, 1, -1]

/-- Definitional formula for `ZMod.example6ModVec3`. -/
theorem example6ModVec3_def :
    example6ModVec3 =
      let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
      ![1, s + s * Complex.I, 1, Complex.I,
        1, s - s * Complex.I, 1, 1,
        1, -s - s * Complex.I, 1, -Complex.I,
        1, -s + s * Complex.I, 1, -1] := by rfl

private lemma qppModulationSeq_example6_eq_vec (i : Fin 4) (b : ℤ)
    (hi : example6QPP i = qppPoly (2 : ZMod 32) (b : ZMod 32) 0)
    (idx : Fin 16 → Fin 8) (vec : Fin 16 → ℂ)
    (hmod : ∀ j : Fin 16,
      ((2 * (j : ℤ) ^ 2 + b * (j : ℤ)) ^ 2 - (j : ℤ) ^ 2) % 64 = 8 * ((idx j : ℕ) : ℤ))
    (hvec : ∀ j : Fin 16, eighthRootVec (idx j) = vec j)
    (k : ZMod 32) :
    qppModulationSeq 32 1 0 (example6QPP i) k =
      vec ⟨k.val % 16, Nat.mod_lt _ (by omega)⟩ := by
  let j : Fin 16 := ⟨k.val % 16, Nat.mod_lt _ (by omega)⟩
  have hk_red : qppModulationSeq 32 1 0 (example6QPP i) k =
      qppModulationSeq 32 1 0 (example6QPP i) ((j : ℕ) : ZMod 32) := by
    have hlt32 : k.val < 32 := ZMod.val_lt k
    by_cases h16 : k.val < 16
    · have hj_eq : (j : ℕ) = k.val := Nat.mod_eq_of_lt h16
      rw [hj_eq, ZMod.natCast_zmod_val]
    · have hj_eq : k.val = (j : ℕ) + 16 := by
        dsimp only [j]
        omega
      have hk_add : k = ((j : ℕ) : ZMod 32) + 16 := by
        calc k = ((k.val : ℕ) : ZMod 32) := (ZMod.natCast_zmod_val k).symm
          _ = (((j : ℕ) + 16 : ℕ) : ZMod 32) := by rw [hj_eq]
          _ = ((j : ℕ) : ZMod 32) + 16 := by push_cast; rfl
      rw [hk_add, qppModulationSeq_example6_add_sixteen]
  rw [hk_red, hi, ← hvec j, ← twiddleHalf_thirtyTwo_eight_fin (idx j)]
  have hcast : qppPoly (2 : ZMod 32) (b : ZMod 32) 0 =
      qppPoly ((2 : ℤ) : ZMod 32) (b : ZMod 32) ((0 : ℤ) : ZMod 32) := by norm_num
  have hj_cast : ((j : ℕ) : ZMod 32) = (((j : ℕ) : ℤ) : ZMod 32) := by simp
  rw [hcast, hj_cast, qppModulationSeq_qppPoly_zero_intCast]
  refine twiddleHalf_congr_mod ?_
  have hmod32 : ((32 % 2 : ℕ) : ℤ) = 0 := rfl
  rw [hmod32]
  have hexp : 1 * (2 ^ 2 * ((j : ℕ) : ℤ) ^ 4 + 2 * b * 2 * ((j : ℕ) : ℤ) ^ 3 +
        (2 * 2 * 0 + b ^ 2 - 1 + 2 * 0) * ((j : ℕ) : ℤ) ^ 2 +
        (2 * b * 0 + (b - 1) * 0) * ((j : ℕ) : ℤ) + 0 * (0 + 0)) =
      (2 * (j : ℤ) ^ 2 + b * (j : ℤ)) ^ 2 - (j : ℤ) ^ 2 := by ring
  rw [hexp]
  have hj_mod := hmod j
  have hlt : 8 * ((idx j : ℕ) : ℤ) < 64 := by
    have h8 : (idx j : ℕ) < 8 := (idx j).isLt
    omega
  have hnn : 0 ≤ 8 * ((idx j : ℕ) : ℤ) := by positivity
  change _ % 64 = (8 * ((idx j : ℕ) : ℤ)) % 64
  rw [hj_mod, Int.emod_eq_of_lt hnn hlt]

/-- Exact evaluation of `qppModulationSeq 32 1 0 (example6QPP 0)` modulo $16$. -/
theorem qppModulationSeq_example6_zero (k : ZMod 32) :
    qppModulationSeq 32 1 0 (example6QPP 0) k =
      example6ModVec0 ⟨k.val % 16, Nat.mod_lt _ (by omega)⟩ :=
  qppModulationSeq_example6_eq_vec 0 1 rfl
    ![0, 1, 4, 6, 0, 7, 4, 4, 0, 5, 4, 2, 0, 3, 4, 0] example6ModVec0
    (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> simp [eighthRootVec, example6ModVec0]) k

/-- Exact evaluation of `qppModulationSeq 32 1 0 (example6QPP 1)` modulo $16$. -/
theorem qppModulationSeq_example6_one (k : ZMod 32) :
    qppModulationSeq 32 1 0 (example6QPP 1) k =
      example6ModVec1 ⟨k.val % 16, Nat.mod_lt _ (by omega)⟩ :=
  qppModulationSeq_example6_eq_vec 1 3 (by norm_num [example6QPP])
    ![0, 3, 0, 2, 0, 5, 0, 4, 0, 7, 0, 6, 0, 1, 0, 0] example6ModVec1
    (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> simp [eighthRootVec, example6ModVec1]) k

/-- Exact evaluation of `qppModulationSeq 32 1 0 (example6QPP 2)` modulo $16$. -/
theorem qppModulationSeq_example6_two (k : ZMod 32) :
    qppModulationSeq 32 1 0 (example6QPP 2) k =
      example6ModVec2 ⟨k.val % 16, Nat.mod_lt _ (by omega)⟩ :=
  qppModulationSeq_example6_eq_vec 2 17 (by norm_num [example6QPP])
    ![0, 5, 4, 2, 0, 3, 4, 0, 0, 1, 4, 6, 0, 7, 4, 4] example6ModVec2
    (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> simp [eighthRootVec, example6ModVec2]) k

/-- Exact evaluation of `qppModulationSeq 32 1 0 (example6QPP 3)` modulo $16$. -/
theorem qppModulationSeq_example6_three (k : ZMod 32) :
    qppModulationSeq 32 1 0 (example6QPP 3) k =
      example6ModVec3 ⟨k.val % 16, Nat.mod_lt _ (by omega)⟩ :=
  qppModulationSeq_example6_eq_vec 3 19 (by norm_num [example6QPP])
    ![0, 7, 0, 6, 0, 1, 0, 0, 0, 3, 0, 2, 0, 5, 0, 4] example6ModVec3
    (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> simp [eighthRootVec, example6ModVec3]) k

end Example6

end ZMod
