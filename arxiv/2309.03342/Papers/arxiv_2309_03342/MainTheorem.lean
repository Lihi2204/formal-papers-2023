module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "A note on a generalized
   double series", arXiv:2309.03342 (v1), https://arxiv.org/abs/2309.03342. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CatalanConstant
public import PaperLib.Analysis.SpecialFunctions.SlitLerchTranscendent
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.NumberTheory.LSeries.HurwitzZetaDeriv
import PaperLib.NumberTheory.LSeries.QuarterShiftZeta
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Generalized Finite Double Series of the Hurwitz–Lerch Transcendent and Special-Value Bridges

Formalizes Theorem 4.1 of `arXiv:2309.03342v1` for the Hurwitz–Lerch
transcendent $\Phi(z, s, v)$, its vertical-strip specialization, its first derivative with respect
to $k$, and the shared Catalan, Euler–Mascheroni, and log-Gamma Lerch special-value bridges.
-/

public section

namespace Papers.arxiv_2309_03342

open Asymptotics Complex Filter MeasureTheory Set
open scoped Nat Topology

/-! ### 1. Pole-Exclusion Helpers and Single-Step Lerch Distribution Telescoping -/

private lemma two_mul_add_one_ne_zero (z : ℕ) : 2 * (z : ℂ) + 1 ≠ 0 := by
  exact_mod_cast (Nat.succ_pos (2 * z)).ne'

private lemma odd_two_mul_add_one_pow_mul {z p m : ℕ} (hm : Odd m) :
    ∃ L : ℕ, ((2 * z + 1) ^ p * m : ℕ) = 2 * L + 1 :=
  Odd.mul (Odd.pow (⟨z, rfl⟩ : Odd (2 * z + 1))) hm

private lemma step_arg_ne_zero {a : ℂ} {z : ℕ}
    (ha : ∀ l : ℕ, (2 * (z : ℂ) + 1) * a + (2 * (l : ℂ) + 1) ≠ 0) (p l : ℕ) :
    (((2 * (z : ℂ) + 1) * a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2) + l ≠ 0 := fun h0 ↦ by
  have hq := two_mul_add_one_ne_zero z
  obtain ⟨L, hL⟩ := odd_two_mul_add_one_pow_mul (z := z) (p := p) (m := 2 * l + 1) ⟨l, rfl⟩
  have hL' : ((2 * (z : ℂ) + 1) ^ p) * (2 * (l : ℂ) + 1) = 2 * (L : ℂ) + 1 := by exact_mod_cast hL
  have hmul : ((((2 * (z : ℂ) + 1) * a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2) + l) *
      (2 * (2 * (z : ℂ) + 1) ^ p) = (2 * (z : ℂ) + 1) * a + (2 * (L : ℂ) + 1) := by
    field_simp [pow_ne_zero p hq]; linear_combination hL'
  rw [h0, zero_mul] at hmul; exact ha L hmul.symm

/-- Non-vanishing of all shifted third arguments `(v + l)` of `Complex.lerchZeta` appearing in the
generalized finite double series under `(2 * z + 1) * a + (2 * l + 1) ≠ 0`. -/
theorem lerchZeta_third_arg_ne_zero {a : ℂ} {z : ℕ}
    (ha : ∀ l : ℕ, (2 * (z : ℂ) + 1) * a + (2 * (l : ℂ) + 1) ≠ 0) :
    (∀ (p l : ℕ), (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2 + l ≠ 0) ∧
      (∀ (p : ℕ), ∀ j ∈ Finset.Icc 1 z, ∀ (l : ℕ),
        (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2 + l ≠ 0) ∧
      (∀ (p : ℕ), ∀ j ∈ Finset.Icc 1 z, ∀ (l : ℕ),
        (j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2 + l ≠ 0) ∧
      (∀ (l : ℕ), (2 * (z : ℂ) * a + a + 1) / 2 + l ≠ 0) := by
  have hq := two_mul_add_one_ne_zero z
  refine ⟨fun p l h0 ↦ ?_, fun p j hj l h0 ↦ ?_, fun p j _ l h0 ↦ ?_, fun l h0 ↦ ?_⟩
  · obtain ⟨L, hL⟩ := odd_two_mul_add_one_pow_mul (z := z) (p := p + 1) (m := 2 * l + 1) ⟨l, rfl⟩
    have hL' : ((2 * (z : ℂ) + 1) ^ (p + 1)) * (2 * (l : ℂ) + 1) = 2 * (L : ℂ) + 1 := by
      exact_mod_cast hL
    have hmul : ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2 + l) *
        (2 * (2 * (z : ℂ) + 1) ^ (p + 1)) = (2 * (z : ℂ) + 1) * a + (2 * (L : ℂ) + 1) := by
      rw [pow_succ] at hL' ⊢; field_simp [hq, pow_ne_zero p hq]; linear_combination hL'
    rw [h0, zero_mul] at hmul; exact ha L hmul.symm
  · have hjz : j ≤ z := (Finset.mem_Icc.mp hj).2
    let m₀ : ℕ := l * (2 * z + 1) + (z - j)
    obtain ⟨L, hL⟩ := odd_two_mul_add_one_pow_mul (z := z) (p := p) (m := 2 * m₀ + 1) ⟨m₀, rfl⟩
    have hm₀ : (2 * (l : ℂ) + 1) * (2 * (z : ℂ) + 1) - 2 * (j : ℂ) = 2 * (m₀ : ℂ) + 1 := by
      dsimp only [m₀]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hjz]; push_cast; ring
    have hL' : ((2 * (z : ℂ) + 1) ^ p) * (2 * (m₀ : ℂ) + 1) = 2 * (L : ℂ) + 1 := by
      exact_mod_cast hL
    have hmul : ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2 + l) *
        (2 * ((2 * (z : ℂ) + 1) ^ p * (2 * (z : ℂ) + 1))) =
        (2 * (z : ℂ) + 1) * a + (2 * (L : ℂ) + 1) := by
      field_simp [hq, pow_ne_zero p hq]; linear_combination ((2 * (z : ℂ) + 1) ^ p) * hm₀ + hL'
    rw [h0, zero_mul] at hmul; exact ha L hmul.symm
  · let m₀ : ℕ := l * (2 * z + 1) + z + j
    obtain ⟨L, hL⟩ := odd_two_mul_add_one_pow_mul (z := z) (p := p) (m := 2 * m₀ + 1) ⟨m₀, rfl⟩
    have hm₀ : (2 * (l : ℂ) + 1) * (2 * (z : ℂ) + 1) + 2 * (j : ℂ) = 2 * (m₀ : ℂ) + 1 := by
      dsimp only [m₀]; push_cast; ring
    have hL' : ((2 * (z : ℂ) + 1) ^ p) * (2 * (m₀ : ℂ) + 1) = 2 * (L : ℂ) + 1 := by
      exact_mod_cast hL
    have hmul : ((j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2 + l) *
        (2 * ((2 * (z : ℂ) + 1) ^ p * (2 * (z : ℂ) + 1))) =
        (2 * (z : ℂ) + 1) * a + (2 * (L : ℂ) + 1) := by
      field_simp [hq, pow_ne_zero p hq]; linear_combination ((2 * (z : ℂ) + 1) ^ p) * hm₀ + hL'
    rw [h0, zero_mul] at hmul; exact ha L hmul.symm
  · have hmul : ((2 * (z : ℂ) * a + a + 1) / 2 + l) * 2 =
        (2 * (z : ℂ) + 1) * a + (2 * (l : ℂ) + 1) := by ring
    rw [h0, zero_mul] at hmul; exact ha l hmul.symm

private lemma sum_range_two_mul_add_one {α : Type*} [AddCommMonoid α] (z : ℕ) :
    ∀ f : ℕ → α, (∑ r ∈ Finset.range (2 * z + 1), f r) =
      f z + ∑ j ∈ Finset.Icc 1 z, (f (z - j) + f (z + j)) := by
  induction z with
  | zero => intro f; simp
  | succ z ih =>
    intro f
    rw [show 2 * (z + 1) + 1 = (2 * z + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ', ih (fun r ↦ f (r + 1)), Finset.sum_Icc_succ_top (by omega)]
    have hcongr : (∑ j ∈ Finset.Icc 1 z, (f (z - j + 1) + f (z + j + 1))) =
        ∑ j ∈ Finset.Icc 1 z, (f (z + 1 - j) + f (z + 1 + j)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjz := (Finset.mem_Icc.mp hj).2
        rw [show z + 1 - j = z - j + 1 by omega, show z + 1 + j = z + j + 1 by omega]
    rw [hcongr, Nat.sub_self, show z + 1 + (z + 1) = 2 * z + 1 + 1 by omega]; abel

private noncomputable def lerchDoubleBoundary (k a m : ℂ) (z : ℕ) : ℕ → ℂ
  | 0 => ((1 / (2 * (z : ℂ) + 1)) ^ k) * exp (I * m / (2 * z + 1)) *
      lerchZeta (-exp (2 * I * m / (2 * z + 1))) (-k) ((2 * (z : ℂ) * a + a + 1) / 2)
  | p + 1 => (((2 * (z : ℂ) + 1) ^ p) ^ k) * exp (I * m * (2 * z + 1) ^ p) *
      lerchZeta (-exp (2 * I * m * (2 * z + 1) ^ p)) (-k) ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2)

private lemma lerchDoubleBoundary_eq_zpow (k a m : ℂ) (z p : ℕ) :
    lerchDoubleBoundary k a m z p =
      (((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) ^ k) *
        exp (I * (m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)))) *
        lerchZeta (-exp (2 * I * (m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))))) (-k)
          (((2 * (z : ℂ) + 1) * a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2) := by
  have hq := two_mul_add_one_ne_zero z
  cases p with
  | zero =>
    simp only [lerchDoubleBoundary, CharP.cast_eq_zero, zero_sub, zpow_neg_one, pow_zero, inv_one,
      mul_one, div_eq_mul_inv, one_mul]
    rw [show I * m * (2 * (z : ℂ) + 1)⁻¹ = I * (m * (2 * (z : ℂ) + 1)⁻¹) by ring,
      show 2 * I * m * (2 * (z : ℂ) + 1)⁻¹ = 2 * I * (m * (2 * (z : ℂ) + 1)⁻¹) by ring,
      show (2 * (z : ℂ) * a + a + 1) * 2⁻¹ = ((2 * (z : ℂ) + 1) * a + 1) * 2⁻¹ by ring]
  | succ d =>
    simp only [lerchDoubleBoundary, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, zpow_natCast]
    have hv : (a * ((2 * (z : ℂ) + 1) ^ d)⁻¹ + 1) / 2 =
        ((2 * (z : ℂ) + 1) * a * ((2 * (z : ℂ) + 1) ^ (d + 1))⁻¹ + 1) / 2 := by
      rw [pow_succ']; field_simp [hq, pow_ne_zero d hq]
    rw [show I * m * (2 * (z : ℂ) + 1) ^ d = I * (m * (2 * (z : ℂ) + 1) ^ d) by ring,
      show 2 * I * m * (2 * (z : ℂ) + 1) ^ d = 2 * I * (m * (2 * (z : ℂ) + 1) ^ d) by ring, hv]

private noncomputable def doubleTerm1 (k a m : ℂ) (z p : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (z + 1) + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) * exp (I * m * (2 * z + 1) ^ p) *
    lerchZeta (-exp (2 * I * m * (2 * z + 1) ^ p)) (-k) ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2)

private noncomputable def doubleTerm2 (k a m : ℂ) (z p j : ℕ) : ℂ :=
  (-1 : ℂ) ^ (j + z + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
    exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
    (lerchZeta (-exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
        ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) +
      exp (4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
        lerchZeta (-exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
          ((j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2))

private lemma lerchZeta_double_step (k a m : ℂ) (z p : ℕ)
    (hm_prev : -exp (2 * I * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) ∉ ofReal '' Ici (1 : ℝ))
    (hm_curr : -exp (2 * I * m * (2 * z + 1) ^ p) ∉ ofReal '' Ici (1 : ℝ))
    (ha : ∀ l : ℕ, (2 * (z : ℂ) + 1) * a + (2 * (l : ℂ) + 1) ≠ 0) :
    doubleTerm1 k a m z p + (∑ j ∈ Finset.Icc 1 z, doubleTerm2 k a m z p j) =
      lerchDoubleBoundary k a m z (p + 1) - lerchDoubleBoundary k a m z p := by
  let qn : ℕ := 2 * z + 1
  let q : ℂ := 2 * (z : ℂ) + 1
  have hqn_pos : 0 < qn := Nat.succ_pos (2 * z)
  have hq_ne : q ≠ 0 := two_mul_add_one_ne_zero z
  have hq_cast : (qn : ℂ) = q := by dsimp only [qn, q]; push_cast; rfl
  let M : ℂ := m * (q ^ ((p : ℤ) - 1))
  let Z : ℂ := -exp (2 * I * M)
  let V : ℂ := (q * a * (q ^ p)⁻¹ + 1) / 2
  have hqM : q * M = m * q ^ p := by
    dsimp only [M]; rw [mul_left_comm, ← zpow_one_add₀ hq_ne,
      show (1 : ℤ) + ((p : ℤ) - 1) = (p : ℤ) by ring, zpow_natCast]
  have hZ_pow : Z ^ qn = -exp (2 * I * m * q ^ p) := by
    dsimp only [Z]; rw [neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow ⟨z, rfl⟩, neg_one_mul,
      ← Complex.exp_nat_mul, hq_cast]
    congr 2; linear_combination 2 * I * hqM
  have hdist := Complex.lerchZeta_mul_dist hqn_pos (s := -k)
    (by simpa [Z, M, q, mul_assoc] using hm_prev) (hZ_pow ▸ hm_curr) (step_arg_ne_zero ha p)
  rw [neg_neg, hq_cast, hZ_pow] at hdist
  have hcpow : (q ^ ((p : ℤ) - 1)) ^ k * q ^ k = (q ^ p) ^ k := by
    have hmul_q : ((2 * (z : ℝ) + 1 : ℝ) : ℂ) * q ^ ((p : ℤ) - 1) = q ^ p := by
      rw [show ((2 * (z : ℝ) + 1 : ℝ) : ℂ) = q by push_cast; rfl, ← zpow_one_add₀ hq_ne,
        show (1 : ℤ) + ((p : ℤ) - 1) = (p : ℤ) by ring, zpow_natCast]
    have htc := TauCeti.ofReal_mul_cpow (r := 2 * (z : ℝ) + 1) (by positivity)
      (q ^ ((p : ℤ) - 1)) k
    rw [hmul_q, show ((2 * (z : ℝ) + 1 : ℝ) : ℂ) = q by push_cast; rfl] at htc
    rw [mul_comm, ← htc]
  have hexp_Zr (r : ℕ) : exp (I * M) * Z ^ r = (-1 : ℂ) ^ r * exp (I * (2 * (r : ℂ) + 1) * M) := by
    dsimp only [Z]; rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul,
      mul_left_comm (exp (I * M)), ← Complex.exp_add]; congr 2; ring
  have hBp : lerchDoubleBoundary k a m z p = ((q ^ p) ^ k) * ∑ r ∈ Finset.range qn,
      (-1 : ℂ) ^ r * exp (I * (2 * (r : ℂ) + 1) * M) *
        lerchZeta (-exp (2 * I * m * q ^ p)) (-k) ((V + r) / q) := by
    rw [lerchDoubleBoundary_eq_zpow]
    change (q ^ ((p : ℤ) - 1)) ^ k * exp (I * M) * lerchZeta Z (-k) V = _
    rw [hdist, ← mul_assoc, mul_right_comm ((q ^ ((p : ℤ) - 1)) ^ k) (exp (I * M)) (q ^ k), hcpow,
      mul_assoc ((q ^ p) ^ k), Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by
      rw [← mul_assoc (exp (I * M)), hexp_Zr r])
  rw [hBp, sum_range_two_mul_add_one z, mul_add, Finset.mul_sum]
  have hqz : 2 * (z : ℂ) + 1 = q := rfl
  have hmid : ((q ^ p) ^ k) * ((-1 : ℂ) ^ z * exp (I * (2 * (z : ℂ) + 1) * M) *
        lerchZeta (-exp (2 * I * m * q ^ p)) (-k) ((V + z) / q)) =
      (-1 : ℂ) ^ z * lerchDoubleBoundary k a m z (p + 1) := by
    simp only [lerchDoubleBoundary]
    have hVz : (V + z) / q = (a * (q ^ p)⁻¹ + 1) / 2 := by
      dsimp only [V]; field_simp [hq_ne, pow_ne_zero p hq_ne]; linear_combination a * hqz
    have hexp_z : I * (2 * (z : ℂ) + 1) * M = I * m * q ^ p := by
      change I * q * M = _; linear_combination I * hqM
    rw [hVz, hexp_z]; dsimp only [q]; ring
  have hj_congr : (∑ j ∈ Finset.Icc 1 z, ((q ^ p) ^ k) *
        ((-1 : ℂ) ^ (z - j) * exp (I * (2 * ((z - j : ℕ) : ℂ) + 1) * M) *
            lerchZeta (-exp (2 * I * m * q ^ p)) (-k) ((V + ↑(z - j)) / q) +
          (-1 : ℂ) ^ (z + j) * exp (I * (2 * ((z + j : ℕ) : ℂ) + 1) * M) *
            lerchZeta (-exp (2 * I * m * q ^ p)) (-k) ((V + ↑(z + j)) / q))) =
      ∑ j ∈ Finset.Icc 1 z, -doubleTerm2 k a m z p j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjz : j ≤ z := (Finset.mem_Icc.mp hj).2
    have hsign1 : (-1 : ℂ) ^ (z - j) = -(-1 : ℂ) ^ (j + z + 1) := by
      rw [show j + z + 1 = (z - j) + 2 * j + 1 by omega, pow_succ, pow_add, pow_mul, neg_one_sq,
        one_pow, mul_one, mul_neg_one, neg_neg]
    have hsign2 : (-1 : ℂ) ^ (z + j) = -(-1 : ℂ) ^ (j + z + 1) := by
      rw [show j + z + 1 = (z + j) + 1 by omega, pow_succ, mul_neg_one, neg_neg]
    have hV1 : (V + ↑(z - j)) / q = (a * (q ^ p)⁻¹ + 1 - 2 * (j : ℂ) / q) / 2 := by
      rw [Nat.cast_sub hjz]; dsimp only [V]; field_simp [hq_ne, pow_ne_zero p hq_ne]
      linear_combination (q ^ p) * hqz
    have hV2 : (V + ↑(z + j)) / q = (j : ℂ) / q + (a * (q ^ p)⁻¹ + 1) / 2 := by
      rw [Nat.cast_add]; dsimp only [V]; field_simp [hq_ne, pow_ne_zero p hq_ne]
      linear_combination (q ^ p) * hqz
    have hexp1 : I * (2 * ((z - j : ℕ) : ℂ) + 1) * M =
        I * m * (-2 * (j : ℂ) + 2 * z + 1) * (q ^ ((p : ℤ) - 1)) := by
      rw [Nat.cast_sub hjz]; dsimp only [M]; ring
    have hexp2 : exp (I * (2 * ((z + j : ℕ) : ℂ) + 1) * M) =
        exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) * (q ^ ((p : ℤ) - 1))) *
          exp (4 * I * (j : ℂ) * m * (q ^ ((p : ℤ) - 1))) := by
      rw [Nat.cast_add, ← Complex.exp_add]; congr 1; dsimp only [M]; ring
    rw [hsign1, hsign2, hV1, hV2, hexp1, hexp2]; dsimp only [doubleTerm2, q]; ring
  have htop : doubleTerm1 k a m z p = (1 - (-1 : ℂ) ^ z) * lerchDoubleBoundary k a m z (p + 1) := by
    simp only [doubleTerm1, lerchDoubleBoundary, pow_succ (-1 : ℂ)]; ring
  rw [hmid, hj_congr, Finset.sum_neg_distrib, htop]; ring

/-! ### 2. Main Finite Double Summation Identity and Parameter Derivative -/

/-- Generalized finite double summation identity for the Hurwitz–Lerch transcendent $\Phi(z, s, v)$
across the slit plane $\mathbb{C} \setminus [1, \infty)$. -/
theorem lerchZeta_double_sum (k a m : ℂ) (n z : ℕ)
    (hm_bot : -Complex.exp (2 * I * m / (2 * z + 1)) ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (hm_step : ∀ p ≤ n,
      -Complex.exp (2 * I * m * (2 * z + 1) ^ p) ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (ha : ∀ l : ℕ, (2 * (z : ℂ) + 1) * a + (2 * (l : ℂ) + 1) ≠ 0) :
    (∑ p ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (z + 1) + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
          Complex.exp (I * m * (2 * z + 1) ^ p) *
          Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
            ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2)) +
      (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        (-1 : ℂ) ^ (j + z + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
          Complex.exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) *
            ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
          (Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
              ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) +
            Complex.exp (4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
              Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
                ((j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2))) =
      (((2 * (z : ℂ) + 1) ^ n) ^ k) * Complex.exp (I * m * (2 * z + 1) ^ n) *
        Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ n)) (-k)
          ((a * ((2 * (z : ℂ) + 1) ^ n)⁻¹ + 1) / 2) -
      ((1 / (2 * (z : ℂ) + 1)) ^ k) * Complex.exp (I * m / (2 * z + 1)) *
        Complex.lerchZeta (-Complex.exp (2 * I * m / (2 * z + 1))) (-k)
          ((2 * (z : ℂ) * a + a + 1) / 2) := by
  change (∑ p ∈ Finset.range (n + 1), doubleTerm1 k a m z p) +
      (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z, doubleTerm2 k a m z p j) =
    lerchDoubleBoundary k a m z (n + 1) - lerchDoubleBoundary k a m z 0
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun p hp ↦ ?_,
    Finset.sum_range_sub (lerchDoubleBoundary k a m z) (n + 1)]
  refine lerchZeta_double_step k a m z p ?_
    (hm_step p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))) ha
  cases p with
  | zero => simpa [div_eq_mul_inv] using hm_bot
  | succ d =>
    have hd : d ≤ n := by have := Finset.mem_range.mp hp; omega
    simpa using hm_step d hd

private lemma cut_ray_conditions_of_strip {m : ℂ} {n z : ℕ}
    (hm : |m.re| < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n)) :
    -exp (2 * I * m / (2 * z + 1)) ∉ ofReal '' Ici (1 : ℝ) ∧
      ∀ p ≤ n, -exp (2 * I * m * (2 * z + 1) ^ p) ∉ ofReal '' Ici (1 : ℝ) := by
  have hq_ge : (1 : ℝ) ≤ 2 * (z : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) z]
  have hq_pos : (0 : ℝ) < 2 * (z : ℝ) + 1 := by positivity
  have hpow_ge : (1 : ℝ) ≤ (2 * (z : ℝ) + 1) ^ n := one_le_pow₀ hq_ge
  refine ⟨?_, fun p hpn ↦ ?_⟩
  · rw [show 2 * I * m / (2 * (z : ℂ) + 1) = 2 * I * (m * (((2 * (z : ℝ) + 1)⁻¹ : ℝ) : ℂ)) by
      push_cast; ring]
    refine Complex.neg_exp_two_I_mul_not_mem_of_abs_re_lt ?_
    rw [Complex.re_mul_ofReal, abs_mul, abs_of_pos (inv_pos.mpr hq_pos)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ hq_ge)).trans_lt
      (hm.trans_le (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by linarith)))
  · rw [show 2 * I * m * (2 * (z : ℂ) + 1) ^ p =
        2 * I * (m * (((2 * (z : ℝ) + 1) ^ p : ℝ) : ℂ)) by push_cast; ring]
    refine Complex.neg_exp_two_I_mul_not_mem_of_abs_re_lt ?_
    rw [Complex.re_mul_ofReal, abs_mul, abs_of_pos (pow_pos hq_pos p)]
    calc
      |m.re| * (2 * (z : ℝ) + 1) ^ p ≤ |m.re| * (2 * (z : ℝ) + 1) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq_ge hpn) (abs_nonneg _)
      _ < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n) * (2 * (z : ℝ) + 1) ^ n :=
        mul_lt_mul_of_pos_right hm (pow_pos hq_pos n)
      _ = Real.pi / 2 := by field_simp [(pow_pos hq_pos n).ne']

/-- Specialization of `lerchZeta_double_sum` to the vertical strip
$|\mathrm{Re}(m)| < \pi / (2 (2z + 1)^n)$, on which every exponential argument automatically avoids
the branch cut $[1, \infty)$. -/
theorem lerchZeta_double_sum_strip (k a m : ℂ) (n z : ℕ)
    (hm : |m.re| < Real.pi / (2 * (2 * (z : ℝ) + 1) ^ n))
    (ha : ∀ l : ℕ, (2 * (z : ℂ) + 1) * a + (2 * (l : ℂ) + 1) ≠ 0) :
    (∑ p ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (z + 1) + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
          Complex.exp (I * m * (2 * z + 1) ^ p) *
          Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
            ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2)) +
      (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        (-1 : ℂ) ^ (j + z + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
          Complex.exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) *
            ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
          (Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
              ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) +
            Complex.exp (4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
              Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
                ((j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2))) =
      (((2 * (z : ℂ) + 1) ^ n) ^ k) * Complex.exp (I * m * (2 * z + 1) ^ n) *
        Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ n)) (-k)
          ((a * ((2 * (z : ℂ) + 1) ^ n)⁻¹ + 1) / 2) -
      ((1 / (2 * (z : ℂ) + 1)) ^ k) * Complex.exp (I * m / (2 * z + 1)) *
        Complex.lerchZeta (-Complex.exp (2 * I * m / (2 * z + 1))) (-k)
          ((2 * (z : ℂ) * a + a + 1) / 2) := by
  obtain ⟨hm_bot, hm_step⟩ := cut_ray_conditions_of_strip hm
  exact lerchZeta_double_sum k a m n z hm_bot hm_step ha

private lemma hasDerivAt_lerchZeta_neg_snd {Z V : ℂ} (hZ : Z ∉ ofReal '' Ici (1 : ℝ))
    (hV : ∀ l : ℕ, V + l ≠ 0) (k : ℂ) :
    HasDerivAt (fun u : ℂ ↦ lerchZeta Z (-u) V) (-lerchZetaDeriv Z (-k) V) k :=
  (((Complex.hasDerivAt_lerchZeta_snd hZ hV (-k)).comp k (hasDerivAt_neg' k)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private lemma hasDerivAt_cpow_mul_lerchZeta {w Z V : ℂ} (hw : w ≠ 0)
    (hZ : Z ∉ ofReal '' Ici (1 : ℝ)) (hV : ∀ l : ℕ, V + l ≠ 0) (k : ℂ) :
    HasDerivAt (fun u : ℂ ↦ w ^ u * lerchZeta Z (-u) V)
      (w ^ k * (log w * lerchZeta Z (-k) V - lerchZetaDeriv Z (-k) V)) k := by
  have h1 : HasDerivAt (fun u : ℂ ↦ w ^ u) (w ^ k * log w) k := by
    simpa using (hasDerivAt_id' k).const_cpow (Or.inl hw)
  exact (h1.fun_mul (hasDerivAt_lerchZeta_neg_snd hZ hV k)).congr_deriv (by ring)

private lemma hasDerivAt_cpow_mul_lerchZeta_pair {w Z V₁ V₂ : ℂ} (E : ℂ) (hw : w ≠ 0)
    (hZ : Z ∉ ofReal '' Ici (1 : ℝ)) (hV₁ : ∀ l : ℕ, V₁ + l ≠ 0) (hV₂ : ∀ l : ℕ, V₂ + l ≠ 0)
    (k : ℂ) :
    HasDerivAt (fun u : ℂ ↦ w ^ u * (lerchZeta Z (-u) V₁ + E * lerchZeta Z (-u) V₂))
      (w ^ k * (log w * (lerchZeta Z (-k) V₁ + E * lerchZeta Z (-k) V₂) -
        (lerchZetaDeriv Z (-k) V₁ + E * lerchZetaDeriv Z (-k) V₂))) k := by
  have h1 : HasDerivAt (fun u : ℂ ↦ w ^ u) (w ^ k * log w) k := by
    simpa using (hasDerivAt_id' k).const_cpow (Or.inl hw)
  exact (h1.fun_mul ((hasDerivAt_lerchZeta_neg_snd hZ hV₁ k).fun_add
    ((hasDerivAt_lerchZeta_neg_snd hZ hV₂ k).const_mul E))).congr_deriv (by ring)

private lemma hasDerivAt_doubleTerm1 {a m : ℂ} {z p : ℕ}
    (hm : -exp (2 * I * m * (2 * z + 1) ^ p) ∉ ofReal '' Ici (1 : ℝ))
    (ha₁ : ∀ l : ℕ, (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2 + l ≠ 0) (k : ℂ) :
    HasDerivAt (fun u ↦ doubleTerm1 u a m z p)
      (((-1 : ℂ) ^ (z + 1) + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) * exp (I * m * (2 * z + 1) ^ p) *
        (log ((2 * (z : ℂ) + 1) ^ p) *
            lerchZeta (-exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
              ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2) -
          lerchZetaDeriv (-exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
            ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2))) k := by
  have h := (hasDerivAt_cpow_mul_lerchZeta (pow_ne_zero p (two_mul_add_one_ne_zero z)) hm ha₁
    k).const_mul (((-1 : ℂ) ^ (z + 1) + 1) * exp (I * m * (2 * z + 1) ^ p))
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
    dsimp only [doubleTerm1]; ring)).congr_deriv (by ring)

private lemma hasDerivAt_doubleTerm2 {a m : ℂ} {z p j : ℕ}
    (hm : -exp (2 * I * m * (2 * z + 1) ^ p) ∉ ofReal '' Ici (1 : ℝ))
    (ha₂ : ∀ l : ℕ, (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2 + l ≠ 0)
    (ha₃ : ∀ l : ℕ, (j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2 + l ≠ 0)
    (k : ℂ) :
    HasDerivAt (fun u ↦ doubleTerm2 u a m z p j)
      ((-1 : ℂ) ^ (j + z + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
        exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
        (log ((2 * (z : ℂ) + 1) ^ p) *
            (lerchZeta (-exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
                ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) +
              exp (4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
                lerchZeta (-exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
                  ((j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2)) -
          (lerchZetaDeriv (-exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
              ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) +
            exp (4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
              lerchZetaDeriv (-exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
                ((j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2)))) k := by
  have h := (hasDerivAt_cpow_mul_lerchZeta_pair
    (exp (4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))))
    (pow_ne_zero p (two_mul_add_one_ne_zero z)) hm ha₂ ha₃ k).const_mul
    ((-1 : ℂ) ^ (j + z + 1) *
      exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))))
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
    dsimp only [doubleTerm2]; ring)).congr_deriv (by ring)

/-- First partial derivative with respect to $k \in \mathbb{C}$ of the generalized finite double
summation identity `lerchZeta_double_sum`. -/
theorem deriv_lerchZeta_double_sum (k a m : ℂ) (n z : ℕ)
    (hm_bot : -Complex.exp (2 * I * m / (2 * z + 1)) ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (hm_step : ∀ p ≤ n,
      -Complex.exp (2 * I * m * (2 * z + 1) ^ p) ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (ha : ∀ l : ℕ, (2 * (z : ℂ) + 1) * a + (2 * (l : ℂ) + 1) ≠ 0) :
    (∑ p ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (z + 1) + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
          Complex.exp (I * m * (2 * z + 1) ^ p) *
          (Complex.log ((2 * (z : ℂ) + 1) ^ p) *
              Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
                ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2) -
            Complex.lerchZetaDeriv (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
              ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2))) +
      (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        (-1 : ℂ) ^ (j + z + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
          Complex.exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) *
            ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
          (Complex.log ((2 * (z : ℂ) + 1) ^ p) *
              (Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
                  ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) +
                Complex.exp (4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
                  Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
                    ((j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2)) -
            (Complex.lerchZetaDeriv (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
                ((a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1 - 2 * (j : ℂ) / (2 * z + 1)) / 2) +
              Complex.exp (4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
                Complex.lerchZetaDeriv (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
                  ((j : ℂ) / (2 * z + 1) + (a * ((2 * (z : ℂ) + 1) ^ p)⁻¹ + 1) / 2)))) =
      (((2 * (z : ℂ) + 1) ^ n) ^ k) * Complex.exp (I * m * (2 * z + 1) ^ n) *
        (Complex.log ((2 * (z : ℂ) + 1) ^ n) *
            Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ n)) (-k)
              ((a * ((2 * (z : ℂ) + 1) ^ n)⁻¹ + 1) / 2) -
          Complex.lerchZetaDeriv (-Complex.exp (2 * I * m * (2 * z + 1) ^ n)) (-k)
            ((a * ((2 * (z : ℂ) + 1) ^ n)⁻¹ + 1) / 2)) -
      ((1 / (2 * (z : ℂ) + 1)) ^ k) * Complex.exp (I * m / (2 * z + 1)) *
        (Complex.log (1 / (2 * (z : ℂ) + 1)) *
            Complex.lerchZeta (-Complex.exp (2 * I * m / (2 * z + 1))) (-k)
              ((2 * (z : ℂ) * a + a + 1) / 2) -
          Complex.lerchZetaDeriv (-Complex.exp (2 * I * m / (2 * z + 1))) (-k)
            ((2 * (z : ℂ) * a + a + 1) / 2)) := by
  have hq := two_mul_add_one_ne_zero z
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := lerchZeta_third_arg_ne_zero ha
  have hd_rhs1 : HasDerivAt (fun u ↦ lerchDoubleBoundary u a m z (n + 1))
      ((((2 * (z : ℂ) + 1) ^ n) ^ k) * exp (I * m * (2 * z + 1) ^ n) *
        (log ((2 * (z : ℂ) + 1) ^ n) *
            lerchZeta (-exp (2 * I * m * (2 * z + 1) ^ n)) (-k)
              ((a * ((2 * (z : ℂ) + 1) ^ n)⁻¹ + 1) / 2) -
          lerchZetaDeriv (-exp (2 * I * m * (2 * z + 1) ^ n)) (-k)
            ((a * ((2 * (z : ℂ) + 1) ^ n)⁻¹ + 1) / 2))) k := by
    have h := (hasDerivAt_cpow_mul_lerchZeta (pow_ne_zero n hq) (hm_step n le_rfl) (ha₁ n)
      k).const_mul (exp (I * m * (2 * z + 1) ^ n))
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      dsimp only [lerchDoubleBoundary]; ring)).congr_deriv (by ring)
  have hd_rhs2 : HasDerivAt (fun u ↦ lerchDoubleBoundary u a m z 0)
      (((1 / (2 * (z : ℂ) + 1)) ^ k) * exp (I * m / (2 * z + 1)) *
        (log (1 / (2 * (z : ℂ) + 1)) *
            lerchZeta (-exp (2 * I * m / (2 * z + 1))) (-k) ((2 * (z : ℂ) * a + a + 1) / 2) -
          lerchZetaDeriv (-exp (2 * I * m / (2 * z + 1))) (-k)
            ((2 * (z : ℂ) * a + a + 1) / 2))) k := by
    have h := (hasDerivAt_cpow_mul_lerchZeta (one_div_ne_zero hq) hm_bot ha₄ k).const_mul
      (exp (I * m / (2 * z + 1)))
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      dsimp only [lerchDoubleBoundary]; ring)).congr_deriv (by ring)
  have hd_lhs := (HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun p hp ↦
      hasDerivAt_doubleTerm1 (hm_step p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))) (ha₁ p)
        k).fun_add
    (HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun p hp ↦
      HasDerivAt.fun_sum (u := Finset.Icc 1 z) fun j hj ↦
        hasDerivAt_doubleTerm2 (hm_step p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)))
          (ha₂ p j hj) (ha₃ p j hj) k)
  have hev : (fun u ↦ (∑ p ∈ Finset.range (n + 1), doubleTerm1 u a m z p) +
        ∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z, doubleTerm2 u a m z p j) =ᶠ[𝓝 k]
      fun u ↦ lerchDoubleBoundary u a m z (n + 1) - lerchDoubleBoundary u a m z 0 :=
    Eventually.of_forall fun u ↦ lerchZeta_double_sum u a m n z hm_bot hm_step ha
  exact hd_lhs.unique ((hd_rhs1.fun_sub hd_rhs2).congr_of_eventuallyEq hev)

/-! ### 3. Shared Catalan, Log-Gamma, and Euler–Mascheroni Lerch Bridges -/

/-- Catalan constant evaluation of $\Phi(-1, 2, 1/2)$: $\Phi(-1, 2, 1/2) = 4 G$. -/
theorem lerchZeta_neg_one_two_one_half :
    Complex.lerchZeta (-1) 2 (1 / 2) = 4 * (Real.catalanConstant : ℂ) := by
  have hv : ∀ n : ℕ, (1 / 2 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hr := congrArg Complex.re h
    simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self', natCast_re,
      zero_re] at hr
    norm_num at hr; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Complex.lerchZeta_neg_one_two_eq_polygamma hv,
    show ((1 / 2 : ℂ) / 2) = ((1 / 4 : ℝ) : ℂ) by push_cast; norm_num,
    show (((1 / 2 : ℂ) + 1) / 2) = ((3 / 4 : ℝ) : ℂ) by push_cast; norm_num,
    ← Real.ofReal_polygamma_of_pos 1 (by norm_num : (0 : ℝ) < 1 / 4),
    ← Real.ofReal_polygamma_of_pos 1 (by norm_num : (0 : ℝ) < 3 / 4)]
  have hcat := congrArg (ofReal : ℝ → ℂ) Real.polygamma_one_one_fourth_sub_three_fourths
  push_cast at hcat ⊢; linear_combination hcat / 4

private lemma convex_re_gt (c : ℝ) : Convex ℝ {z : ℂ | c < z.re} :=
  fun z₁ (hz₁ : c < z₁.re) z₂ (hz₂ : c < z₂.re) a b ha hb hab ↦ by
    change c < (a • z₁ + b • z₂).re
    simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      linarith
    · have h1 : a * c < a * z₁.re := mul_lt_mul_of_pos_left hz₁ ha'
      have h2 : b * c ≤ b * z₂.re := mul_le_mul_of_nonneg_left hz₂.le hb
      have h3 : a * c + b * c = c := by linear_combination c * hab
      linarith

private lemma exp_lerchZetaDeriv_neg_one_zero_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    exp (lerchZetaDeriv (-1) 0 (x : ℂ)) =
      Gamma ((x : ℂ) / 2) / (Real.sqrt 2 * Gamma (((x : ℂ) + 1) / 2)) := by
  have hx1 : x / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx2 : (x + 1) / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let D : ℂ → ℂ := fun s ↦ HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) s -
    HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) s
  have hfun : (fun w ↦ Complex.lerchZeta (-1) w (x : ℂ)) = fun w ↦ (2 : ℂ) ^ (-w) * D w :=
    funext (Complex.lerchZeta_neg_one_eq_hurwitzZeta hx)
  have hd_pow : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) ^ (-w)) (-(Real.log 2 : ℂ)) 0 := by
    have h := (hasDerivAt_neg' (0 : ℂ)).const_cpow (Or.inl two_ne_zero)
    have hlog2 : log 2 = (Real.log 2 : ℂ) := by
      rw [← Complex.ofReal_ofNat, Complex.ofReal_log zero_le_two]
    rw [neg_zero, Complex.cpow_zero, hlog2] at h; exact h.congr_deriv (by ring)
  have hd_D : HasDerivAt D
      (((Real.log (Real.Gamma (x / 2)) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) -
        ((Real.log (Real.Gamma ((x + 1) / 2)) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) 0 :=
    (HurwitzZeta.hasDerivAt_hurwitzZeta_zero_of_mem_Ioc hx1).sub
      (HurwitzZeta.hasDerivAt_hurwitzZeta_zero_of_mem_Ioc hx2)
  have hD0 : D 0 = 1 / 2 := by
    dsimp only [D]
    rw [HurwitzZeta.hurwitzZeta_apply_zero_of_mem_Ioc hx1,
      HurwitzZeta.hurwitzZeta_apply_zero_of_mem_Ioc hx2]
    push_cast; ring
  have hderiv : lerchZetaDeriv (-1) 0 (x : ℂ) = ((Real.log (Real.Gamma (x / 2)) -
      Real.log (Real.sqrt 2) - Real.log (Real.Gamma ((x + 1) / 2)) : ℝ) : ℂ) := by
    rw [Complex.lerchZetaDeriv_def, hfun, (hd_pow.fun_mul hd_D).deriv, hD0, neg_zero,
      Complex.cpow_zero, one_mul, Real.log_sqrt zero_le_two]
    push_cast; ring
  have hg1_pos : 0 < Real.Gamma (x / 2) := Real.Gamma_pos_of_pos hx1.1
  have hg2_pos : 0 < Real.Gamma ((x + 1) / 2) := Real.Gamma_pos_of_pos hx2.1
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  rw [hderiv, ← Complex.ofReal_exp,
    show Real.log (Real.Gamma (x / 2)) - Real.log (Real.sqrt 2) -
        Real.log (Real.Gamma ((x + 1) / 2)) =
      Real.log (Real.Gamma (x / 2) / (Real.sqrt 2 * Real.Gamma ((x + 1) / 2))) by
      rw [Real.log_div hg1_pos.ne' (mul_pos hsqrt_pos hg2_pos).ne',
        Real.log_mul hsqrt_pos.ne' hg2_pos.ne']; ring,
    Real.exp_log (div_pos hg1_pos (mul_pos hsqrt_pos hg2_pos)),
    Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
  congr 2 <;> push_cast <;> ring

private noncomputable def lerchZeroKernel (v : ℂ) (t : ℝ) : ℂ :=
  exp (-v * t) / (1 + Real.exp (-t)) - (1 / 2 : ℂ) * Real.exp (-t)

private lemma continuous_lerchZeroKernel (v : ℂ) : Continuous (lerchZeroKernel v) := by
  refine Continuous.sub (Continuous.div (by fun_prop)
    (by fun_prop : Continuous fun t : ℝ ↦ (1 : ℂ) + (Real.exp (-t) : ℂ)) fun t ↦ ?_) (by fun_prop)
  exact_mod_cast (by linarith [Real.exp_pos (-t)] : (1 + Real.exp (-t) : ℝ) ≠ 0)

private lemma hasDerivAt_lerchZeroKernel (v : ℂ) (t : ℝ) :
    HasDerivAt (lerchZeroKernel v)
      ((-v * exp (-v * t)) / (1 + Real.exp (-t)) +
        exp (-v * t) * ((Real.exp (-t) / (1 + Real.exp (-t)) ^ 2 : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (Real.exp (-t) : ℂ)) t := by
  have hden_pos : 0 < 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
  have h1 : HasDerivAt (fun u : ℝ ↦ exp (-v * u)) (-v * exp (-v * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).ofReal_comp.const_mul (-v)).cexp
  have h2r : HasDerivAt (fun u : ℝ ↦ (1 + Real.exp (-u))⁻¹)
      (Real.exp (-t) / (1 + Real.exp (-t)) ^ 2) t :=
    (((hasDerivAt_neg' t).exp.const_add 1).inv hden_pos.ne').congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ (1 + (Real.exp (-u) : ℂ))⁻¹)
      ((Real.exp (-t) / (1 + Real.exp (-t)) ^ 2 : ℝ) : ℂ) t :=
    h2r.ofReal_comp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      dsimp only [Function.comp_def]; rw [Complex.ofReal_inv, Complex.ofReal_add, ofReal_one])
  have h3 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℂ) * (Real.exp (-u) : ℂ))
      (-(1 / 2 : ℂ) * (Real.exp (-t) : ℂ)) t := by
    simpa using (((hasDerivAt_neg' t).exp).ofReal_comp.const_mul (1 / 2 : ℂ))
  refine ((h1.fun_mul h2).fun_sub h3).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ by dsimp only [lerchZeroKernel]; rw [div_eq_mul_inv])
    |>.congr_deriv ?_
  rw [← div_eq_mul_inv]; ring

private lemma norm_lerchZeroKernel_le_linear {v : ℂ} (hv : 0 < v.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖lerchZeroKernel v t‖ ≤ (‖v‖ + 3 / 2) * t := by
  let f' : ℝ → ℂ := fun u ↦ (-v * exp (-v * u)) / (1 + Real.exp (-u)) +
    exp (-v * u) * ((Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Real.exp (-u)
  have hbound : ∀ u ∈ Ici (0 : ℝ), ‖f' u‖ ≤ ‖v‖ + 3 / 2 := fun u (hu : 0 ≤ u) ↦ by
    have hexp_u : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hden_ge : (1 : ℝ) ≤ 1 + Real.exp (-u) := by linarith [Real.exp_pos (-u)]
    have hexp_vu : ‖exp (-v * u)‖ ≤ 1 := by
      rw [Complex.norm_exp, show (-v * (u : ℂ)).re = -v.re * u by simp]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hterm1 : ‖(-v * exp (-v * u)) / ((1 + Real.exp (-u) : ℝ) : ℂ)‖ ≤ ‖v‖ := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (div_le_self (by positivity) hden_ge).trans
        (mul_le_of_le_one_right (norm_nonneg v) hexp_vu)
    have hterm2 : ‖exp (-v * u) * ((Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (by positivity) hexp_vu).trans
        ((div_le_self (Real.exp_pos _).le (one_le_pow₀ hden_ge)).trans hexp_u)
    have hterm3 : ‖(1 / 2 : ℂ) * (Real.exp (-u) : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith [hexp_u]
    dsimp only [f']
    rw [show (1 : ℂ) + (Real.exp (-u) : ℂ) = ((1 + Real.exp (-u) : ℝ) : ℂ) by push_cast; rfl]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by linarith [hterm1, hterm2, hterm3])
  have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hasDerivAt_lerchZeroKernel v u).hasDerivWithinAt) hbound self_mem_Ici ht
  have h0 : lerchZeroKernel v 0 = 0 := by dsimp only [lerchZeroKernel]; simp; norm_num
  simpa [h0, Real.norm_of_nonneg ht] using hmvt

private lemma isBigO_zero_lerchZeroKernel {v : ℂ} (hv : 0 < v.re) :
    lerchZeroKernel v =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-(-1 : ℝ)) := by
  rw [isBigO_iff]; refine ⟨‖v‖ + 3 / 2, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [neg_neg, Real.rpow_one, Real.norm_of_nonneg ht.le]
  exact norm_lerchZeroKernel_le_linear hv ht.le

private lemma isBigO_atTop_lerchZeroKernel (v : ℂ) :
    lerchZeroKernel v =O[atTop] fun t : ℝ ↦ Real.exp (-min v.re 1 * t) := by
  rw [isBigO_iff]; refine ⟨3 / 2, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  let m : ℝ := min v.re 1
  have hm_v : m ≤ v.re := min_le_left _ _
  have hm_1 : m ≤ 1 := min_le_right _ _
  have hden_ge : (1 : ℝ) ≤ 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
  have hexp_v : ‖exp (-v * t)‖ ≤ Real.exp (-m * t) := by
    rw [Complex.norm_exp, show (-v * (t : ℂ)).re = -v.re * t by simp]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hexp_1 : Real.exp (-t) ≤ Real.exp (-m * t) := Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, lerchZeroKernel,
    show (1 : ℂ) + (Real.exp (-t) : ℂ) = ((1 + Real.exp (-t) : ℝ) : ℂ) by push_cast; rfl]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have h1 := (div_le_self (norm_nonneg _) hden_ge).trans hexp_v
  dsimp only [m] at h1 hexp_1; linarith

private lemma lerchZetaDeriv_neg_one_zero_eq_integral {v : ℂ} (hv : 0 < v.re) :
    lerchZetaDeriv (-1) 0 v = ∫ t in Ioi (0 : ℝ), lerchZeroKernel v t / t := by
  let U : Set ℂ := {s : ℂ | -1 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hv_ne : ∀ n : ℕ, v + n ≠ 0 := fun n h ↦ by
    have hr := congrArg Complex.re h; simp only [add_re, natCast_re, zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hloc : LocallyIntegrableOn (lerchZeroKernel v) (Ioi 0) :=
    (continuous_lerchZeroKernel v).continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hm_diff : ∀ s ∈ U, DifferentiableAt ℂ (mellin (lerchZeroKernel v)) s := fun s hs ↦
    mellin_differentiableAt_of_isBigO_rpow_exp (lt_min hv zero_lt_one) hloc
      (isBigO_atTop_lerchZeroKernel v) (isBigO_zero_lerchZeroKernel hv) hs
  let g₁ : ℂ → ℂ := fun s ↦ lerchZeta (-1) s v - 1 / 2
  let g₂ : ℂ → ℂ := fun s ↦ (Gamma s)⁻¹ * mellin (lerchZeroKernel v) s
  have hg₁_ana : AnalyticOnNhd ℂ g₁ U :=
    DifferentiableOn.analyticOnNhd (fun s _ ↦
      ((Complex.differentiableAt_lerchZeta_neg_one_snd hv_ne s).sub_const
        (1 / 2)).differentiableWithinAt) hU_open
  have hg₂_ana : AnalyticOnNhd ℂ g₂ U :=
    DifferentiableOn.analyticOnNhd (fun s hs ↦
      (Complex.differentiable_one_div_Gamma.differentiableAt.mul
        (hm_diff s hs)).differentiableWithinAt) hU_open
  have heq_pos : ∀ s : ℂ, 0 < s.re → g₁ s = g₂ s := fun s hs ↦ by
    let f₁ : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) * (exp (-v * t) / (1 + Real.exp (-t)))
    let f₂ : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) * ((t : ℂ) ^ (s - 1) * (Real.exp (-t) : ℂ))
    have hker_cont : Continuous (fun t : ℝ ↦ exp (-v * t) / (1 + Real.exp (-t))) :=
      Continuous.div (by fun_prop)
        (by fun_prop : Continuous fun t : ℝ ↦ (1 : ℂ) + (Real.exp (-t) : ℂ)) fun t ↦ by
          exact_mod_cast (by linarith [Real.exp_pos (-t)] : (1 + Real.exp (-t) : ℝ) ≠ 0)
    have hf₁_int : IntegrableOn f₁ (Ioi 0) := by
      refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs hv).mono'
        (((continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
          Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht.ne')).mul
          hker_cont.continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp only [f₁]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
        show (1 : ℂ) + (Real.exp (-t) : ℂ) = ((1 + Real.exp (-t) : ℝ) : ℂ) by push_cast; rfl,
        norm_div, Complex.norm_exp, show (-v * (t : ℂ)).re = -(v.re * t) by simp,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-t)]))
        (Real.rpow_pos_of_pos ht _).le
    have hf₂_int : IntegrableOn f₂ (Ioi 0) :=
      ((Complex.GammaIntegral_convergent hs).congr_fun (fun _ _ ↦ mul_comm _ _)
        measurableSet_Ioi).const_mul (1 / 2 : ℂ)
    have hI₁ : ∫ t in Ioi (0 : ℝ), f₁ t =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * exp (-(v - 1) * t) / (exp t - -1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [f₁]
      have hden1 : 1 + exp (-(t : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
        exact_mod_cast (by linarith [Real.exp_pos (-t)] : (1 + Real.exp (-t) : ℝ) ≠ 0)
      have hden2 : exp (t : ℂ) - -1 ≠ 0 := fun h0 ↦ by
        have hr := congrArg Complex.re h0; simp [Complex.exp_ofReal_re] at hr
        linarith [Real.exp_pos t]
      rw [Complex.ofReal_exp, Complex.ofReal_neg, ← mul_div_assoc, div_eq_div_iff hden1 hden2]
      calc
        (t : ℂ) ^ (s - 1) * exp (-v * t) * (exp t - -1)
          = (t : ℂ) ^ (s - 1) * (exp (-v * t) * exp t + exp (-v * t)) := by ring
        _ = (t : ℂ) ^ (s - 1) * (exp (-(v - 1) * t) + exp (-(v - 1) * t) * exp (-(t : ℂ))) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> [congr 1; congr 2] <;> ring
        _ = (t : ℂ) ^ (s - 1) * exp (-(v - 1) * t) * (1 + exp (-(t : ℂ))) := by ring
    have hI₂ : ∫ t in Ioi (0 : ℝ), f₂ t = (1 / 2 : ℂ) * Gamma s := by
      dsimp only [f₂]; rw [integral_const_mul, Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
      exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _)
    have hm_eq : mellin (lerchZeroKernel v) s =
        (∫ t in Ioi (0 : ℝ), f₁ t) - ∫ t in Ioi (0 : ℝ), f₂ t := by
      rw [mellin, ← integral_sub hf₁_int hf₂_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp only [lerchZeroKernel, f₁, f₂, Pi.sub_apply]; rw [smul_eq_mul]; ring
    dsimp only [g₁, g₂]
    rw [hm_eq, hI₁, hI₂,
      Complex.lerchZeta_eq_integral_of_not_mem_Ici Complex.neg_one_not_mem_ofReal_Ici_one hv hs,
      mul_sub, mul_left_comm (Gamma s)⁻¹ (1 / 2 : ℂ),
      inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hs), mul_one]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), g₁ z = g₂ z :=
    ((Eventually.mono ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (0 : ℝ) < (1 : ℂ).re)) heq_pos).filter_mono nhdsWithin_le_nhds).frequently
  have hev0 : g₁ =ᶠ[𝓝 (0 : ℂ)] g₂ := by
    filter_upwards [hU_open.mem_nhds (by norm_num : (-1 : ℝ) < (0 : ℂ).re)] with s hs
    exact hg₁_ana.eqOn_of_preconnected_of_frequently_eq hg₂_ana (convex_re_gt (-1)).isPreconnected
      (by norm_num : (-1 : ℝ) < (1 : ℂ).re) hfreq hs
  have hd_inv_Gamma : HasDerivAt (fun s : ℂ ↦ (Gamma s)⁻¹) 1 0 := by
    have h1 : HasDerivAt (fun s : ℂ ↦ (Gamma (s + 1))⁻¹)
        (deriv (fun z : ℂ ↦ (Gamma z)⁻¹) (id (0 : ℂ) + 1) * 1) 0 :=
      (Complex.differentiable_one_div_Gamma.differentiableAt.hasDerivAt.comp 0
        ((hasDerivAt_id 0).add_const 1)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact (((hasDerivAt_id 0).mul h1).congr_of_eventuallyEq
      (Eventually.of_forall Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one)).congr_deriv
      (by simp [Complex.Gamma_one])
  have hd₁ : HasDerivAt g₁ (lerchZetaDeriv (-1) 0 v) 0 :=
    (Complex.hasDerivAt_lerchZeta_snd Complex.neg_one_not_mem_ofReal_Ici_one hv_ne 0).sub_const
      (1 / 2)
  have hd₂ : HasDerivAt g₂ (mellin (lerchZeroKernel v) 0) 0 := by
    have hp := hd_inv_Gamma.mul (hm_diff 0 (by norm_num : (-1 : ℝ) < (0 : ℂ).re)).hasDerivAt
    rw [Complex.Gamma_zero, inv_zero, zero_mul, add_zero, one_mul] at hp; exact hp
  rw [(hd₁.congr_of_eventuallyEq hev0.symm).unique hd₂, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [zero_sub, smul_eq_mul, Complex.cpow_neg_one, inv_mul_eq_div]

private lemma differentiableOn_lerchZetaDeriv_neg_one_zero :
    DifferentiableOn ℂ (fun v : ℂ ↦ lerchZetaDeriv (-1) 0 v) {v : ℂ | 0 < v.re} := by
  have hopen : IsOpen {v : ℂ | 0 < v.re} := isOpen_lt continuous_const Complex.continuous_re
  intro v₀ (hv₀ : 0 < v₀.re)
  let δ : ℝ := v₀.re / 2
  have hδ : 0 < δ := half_pos hv₀
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℂ → ℝ → ℂ := fun v t ↦ lerchZeroKernel v t / t
  let F' : ℂ → ℝ → ℂ := fun v t ↦ -exp (-v * t) / (1 + Real.exp (-t))
  have hball_re : ∀ v ∈ Metric.ball v₀ δ, δ ≤ v.re := fun v hv ↦ by
    have hlt : ‖v - v₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hre : |v.re - v₀.re| ≤ ‖v - v₀‖ := by simpa using Complex.abs_re_le_norm (v - v₀)
    dsimp only [δ] at hlt ⊢; linarith [(abs_le.mp hre).1]
  have hF_meas : ∀ᶠ v in 𝓝 v₀, AEStronglyMeasurable (F v) μ :=
    Eventually.of_forall fun v ↦
      ((continuous_lerchZeroKernel v).continuousOn.div Complex.continuous_ofReal.continuousOn
        fun t (ht : 0 < t) ↦ Complex.ofReal_ne_zero.mpr ht.ne').aestronglyMeasurable
        measurableSet_Ioi
  have hF_int : Integrable (F v₀) μ :=
    IntegrableOn.congr_fun (mellinConvergent_of_isBigO_rpow_exp (s := (0 : ℂ))
      (lt_min hv₀ zero_lt_one)
      ((continuous_lerchZeroKernel v₀).continuousOn.locallyIntegrableOn measurableSet_Ioi)
      (isBigO_atTop_lerchZeroKernel v₀) (isBigO_zero_lerchZeroKernel hv₀) (by norm_num))
      (fun _ _ ↦ by
        dsimp only [F]; rw [zero_sub, smul_eq_mul, Complex.cpow_neg_one, inv_mul_eq_div])
      measurableSet_Ioi
  have hF'_cont : Continuous (F' v₀) :=
    Continuous.div (by fun_prop)
      (by fun_prop : Continuous fun t : ℝ ↦ (1 : ℂ) + (Real.exp (-t) : ℂ)) fun t ↦ by
        exact_mod_cast (by linarith [Real.exp_pos (-t)] : (1 + Real.exp (-t) : ℝ) ≠ 0)
  have hbound : ∀ᵐ t ∂μ, ∀ v ∈ Metric.ball v₀ δ, ‖F' v t‖ ≤ Real.exp (-δ * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) v hv
    have hv_re := hball_re v hv
    dsimp only [F']
    rw [show (1 : ℂ) + (Real.exp (-t) : ℂ) = ((1 + Real.exp (-t) : ℝ) : ℂ) by push_cast; rfl,
      norm_div, norm_neg, Complex.norm_exp, show (-v * (t : ℂ)).re = -v.re * t by simp,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-t)])).trans
      (Real.exp_le_exp.mpr (by nlinarith))
  have hdiff : ∀ᵐ t ∂μ, ∀ v ∈ Metric.ball v₀ δ, HasDerivAt (F · t) (F' v t) v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) v _
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hden_ne : (1 : ℂ) + (Real.exp (-t) : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith [Real.exp_pos (-t)] : (1 + Real.exp (-t) : ℝ) ≠ 0)
    have hexp_d : HasDerivAt (fun w : ℂ ↦ exp (-w * t)) (-(t : ℂ) * exp (-v * t)) v := by
      simpa [neg_mul, mul_comm] using (((hasDerivAt_id' v).neg.mul_const (t : ℂ)).cexp)
    refine (((hexp_d.div_const (1 + (Real.exp (-t) : ℂ))).sub_const
      ((1 / 2 : ℂ) * Real.exp (-t))).div_const (t : ℂ)).congr_deriv ?_
    dsimp only [F']; field_simp [ht_ne, hden_ne]
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds v₀ hδ)
    hF_meas hF_int (hF'_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi) hbound
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0) hdiff).2
  have hev_eq : (fun v : ℂ ↦ lerchZetaDeriv (-1) 0 v) =ᶠ[𝓝 v₀] fun v ↦ ∫ t, F v t ∂μ := by
    filter_upwards [hopen.mem_nhds hv₀] with v hv using lerchZetaDeriv_neg_one_zero_eq_integral hv
  exact (hd_int.congr_of_eventuallyEq hev_eq).differentiableAt.differentiableWithinAt

private lemma exp_lerchZetaDeriv_neg_one_zero_of_re_pos {v : ℂ} (hv : 0 < v.re) :
    exp (lerchZetaDeriv (-1) 0 v) = Gamma (v / 2) / (Real.sqrt 2 * Gamma ((v + 1) / 2)) := by
  let Ω : Set ℂ := {w : ℂ | 0 < w.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  let f₁ : ℂ → ℂ := fun w ↦ exp (lerchZetaDeriv (-1) 0 w)
  let f₂ : ℂ → ℂ := fun w ↦ Gamma (w / 2) / (Real.sqrt 2 * Gamma ((w + 1) / 2))
  have hf₁_ana : AnalyticOnNhd ℂ f₁ Ω :=
    (differentiableOn_lerchZetaDeriv_neg_one_zero.cexp).analyticOnNhd hΩ_open
  have hf₂_ana : AnalyticOnNhd ℂ f₂ Ω := by
    refine DifferentiableOn.analyticOnNhd (fun w (hw : 0 < w.re) ↦ ?_) hΩ_open
    have hw1_re : 0 < (w / 2).re := by
      rw [show w / 2 = w * ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal]; positivity
    have hw2_re : 0 < ((w + 1) / 2).re := by
      rw [show (w + 1) / 2 = (w + 1) * ((2⁻¹ : ℝ) : ℂ) by push_cast; ring,
        Complex.re_mul_ofReal, add_re, one_re]; positivity
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ Gamma (z / 2)) w :=
      (Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hr := congrArg Complex.re hm; simp at hr
        linarith [Nat.cast_nonneg (α := ℝ) m, hw1_re]).comp w (differentiableAt_id.div_const 2)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ Gamma ((z + 1) / 2)) w :=
      (Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have hr := congrArg Complex.re hm; simp at hr
        linarith [Nat.cast_nonneg (α := ℝ) m, hw2_re]).comp w
        ((differentiableAt_id.add_const 1).div_const 2)
    exact (hd1.div (hd2.const_mul (Real.sqrt 2 : ℂ))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne')
        (Complex.Gamma_ne_zero_of_re_pos hw2_re))).differentiableWithinAt
  let u : ℕ → ℝ := fun n ↦ 1 / 2 + 1 / ((n : ℝ) + 3)
  have hu_mem (n : ℕ) : u n ∈ Ioc (0 : ℝ) 1 := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    have hle : 1 / ((n : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hu_ne (n : ℕ) : (u n : ℂ) ≠ (1 / 2 : ℂ) := fun h ↦ by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl] at h
    have hr : u n = 1 / 2 := Complex.ofReal_inj.mp h
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    dsimp [u] at hr; linarith
  have hu_tend : Tendsto (fun n : ℕ ↦ (u n : ℂ)) atTop (𝓝[≠] (1 / 2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hu_ne⟩
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun n ↦ by
        dsimp only [Function.comp_def]; push_cast; ring
    have hreal : Tendsto u atTop (𝓝 (1 / 2 : ℝ)) := by simpa [u] using tendsto_const_nhds.add hdiv
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
    exact ((Complex.continuous_ofReal.tendsto (1 / 2 : ℝ)).comp hreal).congr fun _ ↦ rfl
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 / 2 : ℂ), f₁ z = f₂ z := by
    rw [Filter.Frequently]; intro hnot
    obtain ⟨n, hn⟩ := (hu_tend.eventually hnot).exists
    exact hn (exp_lerchZetaDeriv_neg_one_zero_of_mem_Ioc (hu_mem n))
  exact hf₁_ana.eqOn_of_preconnected_of_frequently_eq hf₂_ana (convex_re_gt 0).isPreconnected
    (show (0 : ℝ) < (1 / 2 : ℂ).re by norm_num) hfreq hv

/-- Exponential of $\Phi'(-1, 0, v)$ across $v \in \mathbb{C} \setminus (-\mathbb{N})$ in terms of
the complex Gamma function:
$$\exp(\Phi'(-1, 0, v)) = \frac{\Gamma(v / 2)}{\sqrt{2}\,\Gamma((v + 1) / 2)}.$$ -/
theorem exp_lerchZetaDeriv_neg_one_zero {v : ℂ} (hv : ∀ n : ℕ, v + n ≠ 0) :
    Complex.exp (Complex.lerchZetaDeriv (-1) 0 v) =
      Complex.Gamma (v / 2) / (Real.sqrt 2 * Complex.Gamma ((v + 1) / 2)) := by
  let S : ℂ → ℕ := fun w ↦ if 0 < w.re then 0 else Nat.floor (-w.re) + 1
  suffices hrec : ∀ (k : ℕ) (w : ℂ), S w = k → (∀ n : ℕ, w + n ≠ 0) →
      exp (lerchZetaDeriv (-1) 0 w) = Gamma (w / 2) / (Real.sqrt 2 * Gamma ((w + 1) / 2)) from
    hrec (S v) v rfl hv
  intro k; induction k with
  | zero =>
    intro w hk _; by_cases hre : 0 < w.re
    · exact exp_lerchZetaDeriv_neg_one_zero_of_re_pos hre
    · simp [S, hre] at hk
  | succ k ih =>
    intro w hk hw; by_cases hre : 0 < w.re
    · exact exp_lerchZetaDeriv_neg_one_zero_of_re_pos hre
    · have hw1_ne : ∀ n : ℕ, (w + 1) + n ≠ 0 := fun n ↦ by
        simpa [add_assoc, add_comm (1 : ℂ)] using hw (n + 1)
      have hk1 : S (w + 1) = k := by
        dsimp only [S] at hk ⊢; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hre] at hk
        by_cases hre1 : 0 < (w + 1).re
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hre1 h]
          have hfl : Nat.floor (-w.re) = 0 :=
            Nat.floor_eq_zero.mpr (by rw [add_re, one_re] at hre1; linarith)
          omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hre1]
          have hfl : Nat.floor (-w.re) = Nat.floor (-(w + 1).re) + 1 := by
            rw [show -w.re = -(w + 1).re + 1 by simp only [add_re, one_re]; ring,
              Nat.floor_add_one (by linarith [not_lt.mp hre1])]
          omega
      have hw0 : w ≠ 0 := by simpa using hw 0
      have hgam1_ne : Gamma (w / 2) ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ hw (2 * m) (by
        have hm' : w = -(2 * (m : ℂ)) := by linear_combination 2 * hm
        rw [hm']; push_cast; ring)
      have hgam2_ne : Gamma ((w + 1) / 2) ≠ 0 :=
        Complex.Gamma_ne_zero fun m hm ↦ hw (2 * m + 1) (by
          have hm' : w + 1 = -(2 * (m : ℂ)) := by linear_combination 2 * hm
          have hc : ((2 * m + 1 : ℕ) : ℂ) = 2 * (m : ℂ) + 1 := by push_cast; ring
          linear_combination hm' + hc)
      have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hsqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [sq]; exact_mod_cast Real.mul_self_sqrt zero_le_two
      rw [Complex.lerchZetaDeriv_shift Complex.neg_one_not_mem_ofReal_Ici_one hw, neg_zero,
        Complex.cpow_zero, mul_one, neg_one_mul, ← sub_eq_add_neg, Complex.exp_sub,
        Complex.exp_neg, Complex.exp_log hw0, ih (w + 1) hk1 hw1_ne,
        show (w + 1 + 1) / 2 = w / 2 + 1 by ring,
        Complex.Gamma_add_one (w / 2) (div_ne_zero hw0 two_ne_zero)]
      field_simp [hw0, hgam1_ne, hgam2_ne, hsqrt_ne]; rw [hsqrt_sq]

private lemma lerchZeta_neg_one_one_half_eq_hurwitzZetaOdd (s : ℂ) :
    lerchZeta (-1) s (1 / 2) =
      (2 : ℂ) ^ (1 - s) * HurwitzZeta.hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle) s := by
  have h := Complex.lerchZeta_neg_one_eq_hurwitzZeta (by norm_num : (1 / 2 : ℝ) ∈ Ioc 0 1) s
  have hneg : -((1 / 4 : ℝ) : UnitAddCircle) = ((3 / 4 : ℝ) : UnitAddCircle) :=
    neg_eq_iff_add_eq_zero.mpr <| by
      rw [← AddCircle.coe_add, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, AddCircle.coe_period]
  have hodd := HurwitzZeta.hurwitzZetaOdd_eq ((1 / 4 : ℝ) : UnitAddCircle) s
  rw [hneg] at hodd
  rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl,
    show ((1 / 2 / 2 : ℝ) : UnitAddCircle) = ((1 / 4 : ℝ) : UnitAddCircle) by norm_num,
    show (((1 / 2 + 1) / 2 : ℝ) : UnitAddCircle) = ((3 / 4 : ℝ) : UnitAddCircle) by norm_num] at h
  have hpow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  rw [h, hpow]; linear_combination -2 * (2 : ℂ) ^ (-s) * hodd

/-- Guillera–Sondow special-value evaluation of $\Phi'(-1, -1, 1/2)$:
$$\Phi'(-1, -1, 1/2) = \frac{G}{\pi}.$$ -/
theorem lerchZetaDeriv_neg_one_neg_one_one_half :
    Complex.lerchZetaDeriv (-1) (-1) (1 / 2) = (Real.catalanConstant / Real.pi : ℝ) := by
  let a : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  have hfun : (fun w ↦ Complex.lerchZeta (-1) w (1 / 2)) =
      fun w ↦ (2 : ℂ) ^ (1 - w) * HurwitzZeta.hurwitzZetaOdd a w :=
    funext lerchZeta_neg_one_one_half_eq_hurwitzZetaOdd
  have hd_pow : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) ^ (1 - w)) (-4 * log 2) (-1) := by
    have h := ((hasDerivAt_id' (-1 : ℂ)).const_sub 1).const_cpow (Or.inl two_ne_zero)
    rw [show (1 : ℂ) - (-1 : ℂ) = (2 : ℕ) by norm_num, Complex.cpow_natCast] at h
    exact h.congr_deriv (by ring)
  have hprod := hd_pow.fun_mul (HurwitzZeta.differentiable_hurwitzZetaOdd a (-1)).hasDerivAt
  have hzero : HurwitzZeta.hurwitzZetaOdd a (-1) = 0 := by
    simpa using HurwitzZeta.hurwitzZetaOdd_neg_two_mul_nat_sub_one a 0
  rw [Complex.lerchZetaDeriv_def, hfun, hprod.deriv, hzero, mul_zero, zero_add,
    show (1 : ℂ) - (-1 : ℂ) = (2 : ℕ) by norm_num, Complex.cpow_natCast,
    HurwitzZeta.deriv_hurwitzZetaOdd_one_fourth_neg_one]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring

/-- Guillera–Sondow / Malmsten–Berger evaluation of $\Phi'(-1, 1, 1/2)$:
$$\Phi'(-1, 1, 1/2) =
  \frac{\pi}{2}\log\!\left(\frac{e^{\gamma}\pi^3}{32\,\Gamma(5/4)^4}\right).$$ -/
theorem lerchZetaDeriv_neg_one_one_one_half :
    Complex.lerchZetaDeriv (-1) 1 (1 / 2) =
      ((Real.pi / 2) *
        Real.log (Real.exp Real.eulerMascheroniConstant * Real.pi ^ 3 /
          (32 * Real.Gamma (5 / 4) ^ 4)) : ℝ) := by
  let a : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  have hfun : (fun w ↦ Complex.lerchZeta (-1) w (1 / 2)) =
      fun w ↦ (2 : ℂ) ^ (1 - w) * HurwitzZeta.hurwitzZetaOdd a w :=
    funext lerchZeta_neg_one_one_half_eq_hurwitzZetaOdd
  have hd_pow : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) ^ (1 - w)) (-(Real.log 2 : ℂ)) 1 := by
    have h := ((hasDerivAt_id' (1 : ℂ)).const_sub 1).const_cpow (Or.inl two_ne_zero)
    have hlog2 : log 2 = (Real.log 2 : ℂ) := by
      rw [← Complex.ofReal_ofNat, Complex.ofReal_log zero_le_two]
    rw [sub_self, Complex.cpow_zero, hlog2] at h; exact h.congr_deriv (by ring)
  have hprod := hd_pow.fun_mul (HurwitzZeta.differentiable_hurwitzZetaOdd a 1).hasDerivAt
  rw [Complex.lerchZetaDeriv_def, hfun, hprod.deriv, sub_self, Complex.cpow_zero, one_mul,
    HurwitzZeta.hurwitzZetaOdd_one_fourth_one, HurwitzZeta.deriv_hurwitzZetaOdd_one_fourth_one]
  have hnum_pos : 0 < Real.exp Real.eulerMascheroniConstant * Real.pi ^ 3 :=
    mul_pos (Real.exp_pos _) (pow_pos Real.pi_pos 3)
  have hg54_pos : 0 < Real.Gamma (5 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hlog : Real.log (Real.exp Real.eulerMascheroniConstant * Real.pi ^ 3 /
        (16 * Real.Gamma (5 / 4) ^ 4)) - Real.log 2 =
      Real.log (Real.exp Real.eulerMascheroniConstant * Real.pi ^ 3 /
        (32 * Real.Gamma (5 / 4) ^ 4)) := by
    rw [← Real.log_div (div_pos hnum_pos (by positivity)).ne' two_ne_zero]; congr 1; ring
  have hlog_c : ((Real.log (Real.exp Real.eulerMascheroniConstant * Real.pi ^ 3 /
        (16 * Real.Gamma (5 / 4) ^ 4)) : ℝ) : ℂ) - (Real.log 2 : ℂ) =
      ((Real.log (Real.exp Real.eulerMascheroniConstant * Real.pi ^ 3 /
        (32 * Real.Gamma (5 / 4) ^ 4)) : ℝ) : ℂ) := by exact_mod_cast hlog
  push_cast; linear_combination ((Real.pi : ℂ) / 2) * hlog_c

end Papers.arxiv_2309_03342
