module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Logarithm of
   multivector in real 3D Clifford algebras", arXiv:2305.09469,
   https://arxiv.org/abs/2305.09469. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09469.InvariantsAndDet
public import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
public import PaperLib.Geometry.Euclidean.AnnularSector
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

/-!
# General Properties of 3D Clifford Algebra Logarithms, Series, and `arctan2`

Formalizes Section 2 (`sec:notations`) of `arXiv:2305.09469`:
* Section 2.1 (`expLogTan`): algebraic properties of multivector exponentials and logarithms under
  multiplication, inversion, involutions (`reverse`, `involute`, `star`), and conjugation.
* Section 2.2 (`logSeriesSection`): Mercator series convergence under `‖A - 1‖ < 1`, nested Horner
  polynomial evaluation, `detNorm (1 + e₁₂) = √2` check, and Example 1.
* Section 2.3 (`arctanProperties`): piecewise quadrant formulas, branch-cut jump limits at `±π`, and
  concrete quadrant evaluations for `Real.arctan2`.

## Main declarations

* `exp_add_of_commute_log`, `exp_log_add_log_of_commute_ball`, `exp_neg_eq_inv`,
  `reverse_exp`, `involute_exp`, `star_exp`, `exp_units_conj`: Section 2.1 properties.
* `detNorm_one_add_e12_cl30`, `mercator_summable_of_norm_lt_one`,
  `mercator_exp_log_of_norm_lt_one`, `hornerLogPartial`, `example1_cl03_A`, `example1_cl03_A'`:
  Section 2.2 Mercator series, Horner form, and Example 1.
* `arctan2_piecewise`, `tendsto_arctan2_sin_cos_right_pi`, `arctan2_examples_mathematica`:
  Section 2.3 double-argument arc tangent properties.

## Source correspondence

Corresponds to Section 2 (`sec:notations`, `expLogTan`, `logSeriesSection`, `arctanProperties`) of
A. Acus and A. Dargys, `arXiv:2305.09469`.

## Formalization Notes

See `README.md#formalization-notes` for:
* Eq. `(logFormulas)` (`logarithm3D.tex:293`): `A * B = B * A` alone does not suffice for
  `log(AB) = log(A) + log(B)`.
* Eq. `(logSeries)` (`logarithm3D.tex:309`): determinant norm `|A - 1|_Det < 1` is insufficient for
  Mercator series convergence.
* Eq. `(441–447)` (`logarithm3D.tex:442-443`): `±π` signs are swapped in the `x < 0` branches.
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti Filter Topology
open scoped Quaternion symmDiff

attribute [local instance] TauCeti.normedAlgebraRatOfReal instCompleteSpaceRealClifford

private theorem qsmul_eq_real_smul {p q : ℕ} (c : ℚ)
    (x : CliffordAlgebra (realCliffordForm p q)) : c • x = (c : ℝ) • x :=
  rfl

/-! ### Section 2.1: General Algebraic Properties (`expLogTan`) -/

section ExpLogTan

variable {p q : ℕ}

/-- Multiplication law for logarithms with commuting exponents (`[L_A, L_B] = 0`). -/
theorem exp_add_of_commute_log {A B L_A L_B : CliffordAlgebra (realCliffordForm p q)}
    (hA : NormedSpace.exp L_A = A) (hB : NormedSpace.exp L_B = B) (hcomm : Commute L_A L_B) :
    NormedSpace.exp (L_A + L_B) = A * B := by
  rw [NormedSpace.exp_add_of_commute hcomm, hA, hB]

/-- On the open unit ball around `1`, commuting elements multiply under `exp (log A + log B)`. -/
theorem exp_log_add_log_of_commute_ball {A B : CliffordAlgebra (realCliffordForm p q)}
    (hA : A ∈ Metric.ball (1 : CliffordAlgebra (realCliffordForm p q)) 1)
    (hB : B ∈ Metric.ball (1 : CliffordAlgebra (realCliffordForm p q)) 1)
    (hcomm : Commute A B) :
    NormedSpace.exp (NormedSpace.log A + NormedSpace.log B) = A * B :=
  exp_add_of_commute_log (NormedSpace.exp_log_of_mem_ball hA)
    (NormedSpace.exp_log_of_mem_ball hB) hcomm.log

/-- Right inverse identity `A * exp (-L) = 1` when `exp L = A`. -/
theorem mul_exp_neg_eq_one {A L : CliffordAlgebra (realCliffordForm p q)}
    (hL : NormedSpace.exp L = A) :
    A * NormedSpace.exp (-L) = 1 := by
  rw [← hL, ← NormedSpace.exp_add_of_commute (Commute.neg_right rfl),
    add_neg_cancel, NormedSpace.exp_zero]

/-- Left inverse identity `exp (-L) * A = 1` when `exp L = A`. -/
theorem exp_neg_mul_eq_one {A L : CliffordAlgebra (realCliffordForm p q)}
    (hL : NormedSpace.exp L = A) :
    NormedSpace.exp (-L) * A = 1 := by
  rw [← hL, ← NormedSpace.exp_add_of_commute (Commute.neg_left rfl),
    neg_add_cancel, NormedSpace.exp_zero]

/-- For a unit `V` with `exp L = V`, `exp (-L) = V⁻¹`. -/
theorem exp_neg_eq_inv {V : (CliffordAlgebra (realCliffordForm p q))ˣ}
    {L : CliffordAlgebra (realCliffordForm p q)} (hL : NormedSpace.exp L = V) :
    NormedSpace.exp (-L) = (V⁻¹ : (CliffordAlgebra (realCliffordForm p q))ˣ) := by
  calc NormedSpace.exp (-L)
      = NormedSpace.exp (-L) * 1 := (mul_one _).symm
    _ = NormedSpace.exp (-L) * ((V : CliffordAlgebra (realCliffordForm p q)) *
          ((V⁻¹ : (CliffordAlgebra (realCliffordForm p q))ˣ) :
            CliffordAlgebra (realCliffordForm p q))) := by simp
    _ = (NormedSpace.exp (-L) * V) *
          ((V⁻¹ : (CliffordAlgebra (realCliffordForm p q))ˣ) :
            CliffordAlgebra (realCliffordForm p q)) := (mul_assoc _ _ _).symm
    _ = ((V⁻¹ : (CliffordAlgebra (realCliffordForm p q))ˣ) :
          CliffordAlgebra (realCliffordForm p q)) := by rw [exp_neg_mul_eq_one hL, one_mul]

/-- Reversion commutes with `NormedSpace.exp`. -/
theorem reverse_exp (L : CliffordAlgebra (realCliffordForm p q)) :
    reverse (NormedSpace.exp L) = NormedSpace.exp (reverse L) := by
  have hpow : ∀ n : ℕ, reverse (L ^ n) = reverse L ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, reverse.map_mul, ih, ← pow_succ']
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) L
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (reverse L)
  have hmap := h1.map (reverse (Q := realCliffordForm p q)).toAddMonoidHom
    ((reverse (Q := realCliffordForm p q)).continuous_of_finiteDimensional :
      Continuous[PseudoMetricSpace.toUniformSpace.toTopologicalSpace,
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace] _)
  refine (HasSum.congr_fun hmap fun n ↦ ?_).unique h2
  simp only [Function.comp_def, LinearMap.toAddMonoidHom_coe]
  change (↑((Nat.factorial n : ℚ)⁻¹) : ℝ) • reverse L ^ n =
    reverse ((↑((Nat.factorial n : ℚ)⁻¹) : ℝ) • L ^ n)
  rw [reverse.map_smul, hpow]

/-- Grade involution commutes with `NormedSpace.exp`. -/
theorem involute_exp (L : CliffordAlgebra (realCliffordForm p q)) :
    involute (NormedSpace.exp L) = NormedSpace.exp (involute L) :=
  NormedSpace.map_exp (involute (Q := realCliffordForm p q))
    (involute (Q := realCliffordForm p q)).toLinearMap.continuous_of_finiteDimensional L

/-- Clifford conjugation (`star`) commutes with `NormedSpace.exp`. -/
theorem star_exp (L : CliffordAlgebra (realCliffordForm p q)) :
    star (NormedSpace.exp L) = NormedSpace.exp (star L) :=
  NormedSpace.star_exp L

/-- `exp (reverse L) = reverse A` whenever `exp L = A`. -/
theorem exp_reverse_eq {A L : CliffordAlgebra (realCliffordForm p q)}
    (hL : NormedSpace.exp L = A) :
    NormedSpace.exp (reverse L) = reverse A := by rw [← reverse_exp, hL]

/-- `exp (involute L) = involute A` whenever `exp L = A`. -/
theorem exp_involute_eq {A L : CliffordAlgebra (realCliffordForm p q)}
    (hL : NormedSpace.exp L = A) :
    NormedSpace.exp (involute L) = involute A := by rw [← involute_exp, hL]

/-- `exp (star L) = star A` whenever `exp L = A`. -/
theorem exp_star_eq {A L : CliffordAlgebra (realCliffordForm p q)}
    (hL : NormedSpace.exp L = A) :
    NormedSpace.exp (star L) = star A := by rw [← star_exp, hL]

/-- Conjugation by a unit `V` commutes with `NormedSpace.exp`. -/
theorem exp_units_conj (V : (CliffordAlgebra (realCliffordForm p q))ˣ)
    (L : CliffordAlgebra (realCliffordForm p q)) :
    (V : CliffordAlgebra (realCliffordForm p q)) * NormedSpace.exp L *
        ((V⁻¹ : (CliffordAlgebra (realCliffordForm p q))ˣ) :
          CliffordAlgebra (realCliffordForm p q)) =
      NormedSpace.exp ((V : CliffordAlgebra (realCliffordForm p q)) * L *
        ((V⁻¹ : (CliffordAlgebra (realCliffordForm p q))ˣ) :
          CliffordAlgebra (realCliffordForm p q))) :=
  (NormedSpace.exp_units_conj V L).symm

end ExpLogTan

/-! ### Section 2.2: Mercator Series, Horner Form, and Example 1 (`logSeriesSection`) -/

section SeriesAndExample1

/-- Paper check (`logarithm3D.tex:337`): in `Cl(3, 0)`, `detNorm (1 + e₁₂) = √2`. -/
theorem detNorm_one_add_e12_cl30 :
    detNorm (p := 3) (q := 0) (by decide) (1 + e12 (by decide)) = Real.sqrt 2 := by
  have hpq30 : (3 : ℕ) + 0 = 3 := by decide
  have h1 : (1 : CliffordAlgebra (realCliffordForm 3 0)) + e12 hpq30 =
      ofCoeffs hpq30 1 0 0 0 1 0 0 0 := by simp [ofCoeffs_def]
  have hw0 : sigWeight 3 0 hpq30 0 = 1 := sigWeight_of_lt hpq30 (by decide)
  have hw1 : sigWeight 3 0 hpq30 1 = 1 := sigWeight_of_lt hpq30 (by decide)
  have hw2 : sigWeight 3 0 hpq30 2 = 1 := sigWeight_of_lt hpq30 (by decide)
  have hdet : detCoeff hpq30 (1 + e12 hpq30) = 4 := by
    rw [h1, detCoeff_eq, dotPart_eq, wedgeScalar_def]
    simp only [coeff0_ofCoeffs, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs,
      coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs, coeff123_ofCoeffs,
      hw0, hw1, hw2]
    norm_num
  rw [detNorm_def, hdet, abs_of_pos (by norm_num : (0 : ℝ) < 4), Real.sqrt_eq_rpow]
  have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Absolute and unconditional convergence of the Mercator series when `‖A - 1‖ < 1`. -/
theorem mercator_summable_of_norm_lt_one {p q : ℕ}
    {A : CliffordAlgebra (realCliffordForm p q)} (hA : ‖A - 1‖ < 1) :
    Summable fun j : ℕ ↦ ((j + 1 : ℚ)⁻¹) • (1 - A) ^ (j + 1) :=
  NormedSpace.summable_inv_add_one_smul_one_sub_pow (by simpa only [norm_sub_rev] using hA)

/-- Exponentiation of the Mercator series `NormedSpace.log A` recovers `A` when `‖A - 1‖ < 1`. -/
theorem mercator_exp_log_of_norm_lt_one {p q : ℕ}
    {A : CliffordAlgebra (realCliffordForm p q)} (hA : ‖A - 1‖ < 1) :
    NormedSpace.exp (NormedSpace.log A) = A :=
  NormedSpace.exp_log_of_mem_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hA)

/-- Horner tail `(-1)^k / (k+1) + B * (...)` representing the nested tail of Eq. `(logHorner)`. -/
noncomputable def hornerTail {R : Type*} [Ring R] [Algebra ℚ R] (k N : ℕ) (B : R) : R :=
  match N with
  | 0 => 0
  | n + 1 => ((-1 : ℚ) ^ k / (k + 1 : ℚ)) • (1 : R) + B * hornerTail (k + 1) n B

/-- Nested Horner evaluation of the first `N` terms of Eq. `(logHorner)`. -/
noncomputable def hornerLogPartial {R : Type*} [Ring R] [Algebra ℚ R] (N : ℕ) (B : R) : R :=
  B * hornerTail 0 N B

private theorem hornerTail_eq_sum {R : Type*} [Ring R] [Algebra ℚ R] (k N : ℕ) (B : R) :
    hornerTail k N B =
      ∑ j ∈ Finset.range N, ((-1 : ℚ) ^ (k + j) / (k + j + 1 : ℚ)) • B ^ j := by
  induction N generalizing k with
  | zero => simp [hornerTail]
  | succ n ih =>
      rw [hornerTail, ih (k + 1), Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← Algebra.commutes _ B, mul_assoc,
          ← pow_succ']
        congr 2; push_cast; ring
      · simp [Algebra.smul_def]

/-- The Horner partial form `hornerLogPartial N B` equals the `N`-th Mercator partial sum. -/
theorem hornerLogPartial_eq_sum {R : Type*} [Ring R] [Algebra ℚ R] (N : ℕ) (B : R) :
    hornerLogPartial N B =
      ∑ j ∈ Finset.range N, ((-1 : ℚ) ^ j / (j + 1 : ℚ)) • B ^ (j + 1) := by
  rw [hornerLogPartial, hornerTail_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.zero_add, Nat.cast_zero, zero_add, Algebra.smul_def, Algebra.smul_def,
    ← mul_assoc, ← Algebra.commutes _ B, mul_assoc, ← pow_succ']

/-- For `‖A - 1‖ < 1`, the nested Horner partial sums converge to `NormedSpace.log A`. -/
theorem tendsto_hornerLogPartial {p q : ℕ}
    {A : CliffordAlgebra (realCliffordForm p q)} (hA : ‖A - 1‖ < 1) :
    Tendsto (fun N ↦ hornerLogPartial N (A - 1)) atTop (𝓝 (NormedSpace.log A)) := by
  have hs : Summable fun j : ℕ ↦ ((j + 1 : ℚ)⁻¹) • (1 - A) ^ (j + 1) :=
    mercator_summable_of_norm_lt_one hA
  have hneg : Summable fun j : ℕ ↦ -(((j + 1 : ℚ)⁻¹) • (1 - A) ^ (j + 1)) := hs.neg
  have hlog : NormedSpace.log A =
      ∑' j : ℕ, -(((j + 1 : ℚ)⁻¹) • (1 - A) ^ (j + 1)) := by
    rw [NormedSpace.log_eq_neg_tsum_inv_mul_one_sub_pow, ← tsum_neg]; rfl
  have hterm : ∀ j : ℕ,
      ((-1 : ℚ) ^ j / (j + 1 : ℚ)) • (A - 1) ^ (j + 1) =
        -(((j + 1 : ℚ)⁻¹) • (1 - A) ^ (j + 1)) := by
    intro j
    rw [qsmul_eq_real_smul, qsmul_eq_real_smul, ← neg_smul,
      Algebra.smul_def, Algebra.smul_def]
    have hsub : A - 1 = -(1 - A) := (neg_sub _ _).symm
    have hneg_pow : (-(1 - A)) ^ (j + 1) =
        algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) ((-1 : ℝ) ^ (j + 1)) *
          (1 - A) ^ (j + 1) := by
      rw [neg_pow (1 - A) (j + 1), map_pow, map_neg, map_one]
    rw [hsub, hneg_pow, ← mul_assoc]
    congr 1
    rw [← map_mul]
    congr 1
    have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1) = -1 := by
      rw [← pow_add]; exact Odd.neg_one_pow ⟨j, by ring⟩
    push_cast
    calc ((-1 : ℝ) ^ j / (↑j + 1)) * (-1 : ℝ) ^ (j + 1)
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1)) / (↑j + 1) := by ring
      _ = -((↑j + 1 : ℝ)⁻¹) := by rw [hpow, neg_div, one_div]
  simp_rw [hornerLogPartial_eq_sum, hterm]
  rw [hlog]
  exact hneg.hasSum.tendsto_sum_nat

private theorem basisVec_norm_le_one {p q : ℕ} (hpq : p + q = 3) (k : Fin 3) :
    ‖basisVec hpq k‖ ≤ 1 := by
  let Q := realCliffordForm p q
  let bV := Pi.basisFun ℝ (Fin (p + q))
  let b := CliffordAlgebra.basis Q bV
  let idx := Fin.cast hpq.symm k
  have hb : (QuadraticMap.associated Q).IsOrthoᵢ bV := isOrthoᵢ_associated_realCliffordForm p q
  have hbv : basisVec hpq k = ι Q (bV idx) := by
    simp [basisVec_def, bV, Q, idx, Pi.basisFun_apply]
  let c : Finset (Fin (p + q)) → ℝ := fun t ↦
    (-1 : ℝ) ^ (t.filter (· < idx)).card * if idx ∈ t then Q (bV idx) else 1
  have hc_abs : ∀ t, |c t| = 1 := by
    intro t
    have hq : |Q (bV idx)| = 1 := by
      have hsq : Q (bV idx) = realCliffordWeight p q idx := by
        simp only [Q, bV, Pi.basisFun_apply, realCliffordForm_apply]
        rw [Finset.sum_eq_single idx]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ idx) hmem
      rw [hsq]
      have hms := realCliffordWeight_mul_self p q idx
      rcases mul_self_eq_one_iff.mp hms with h1 | hm1
      · simp [h1]
      · simp [hm1]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    split_ifs <;> simp [hq]
  have hmul : ∀ t, basisVec hpq k * b t = c t • b (t ∆ {idx}) := by
    intro t; rw [hbv]; exact CliffordAlgebra.ι_mul_basis hb idx t
  rw [CliffordAlgebra.norm_def, Matrix.linfty_opNorm_def]
  norm_cast
  refine Finset.sup_le fun i _ ↦ ?_
  have hentry : ∀ j : Finset (Fin (p + q)),
      ‖Algebra.leftMulMatrix b (basisVec hpq k) i j‖₊ =
        if j = i ∆ {idx} then (1 : NNReal) else 0 := by
    intro j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hmul j, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hrepr : b.repr (b (j ∆ {idx})) i = if j ∆ {idx} = i then (1 : ℝ) else 0 := by
      simp [Module.Basis.repr_self, Finsupp.single_apply]
    have hij_iff : j ∆ {idx} = i ↔ j = i ∆ {idx} := by
      constructor <;> rintro rfl <;> ext x <;> simp
    rw [hrepr]
    by_cases h : j = i ∆ {idx}
    · rw [h]
      have h'' : (i ∆ {idx}) ∆ {idx} = i := by ext x; simp
      rw [h'']
      simp only [↓reduceIte, mul_one]
      apply NNReal.coe_injective
      simp [coe_nnNorm, Real.norm_eq_abs, hc_abs (i ∆ {idx})]
    · have h' : ¬(j ∆ {idx} = i) := fun hc ↦ h (hij_iff.mp hc)
      simp [h, h']
  have hrow : ∑ j : Finset (Fin (p + q)),
      ‖Algebra.leftMulMatrix b (basisVec hpq k) i j‖₊ = 1 := by
    calc ∑ j, ‖Algebra.leftMulMatrix b (basisVec hpq k) i j‖₊
        = ∑ j, (if j = i ∆ {idx} then (1 : NNReal) else 0) :=
          Finset.sum_congr rfl fun j _ ↦ hentry j
      _ = 1 := by simp
  exact hrow.le

/-- Example 1 (`logarithm3D.tex:352-367`), convergent case `A = 9/10 - (1/3) e₃` in `Cl(0, 3)`:
determinant norm `√109 / 30 < 1`, Mercator series `exp (log A) = A`, and closed form. -/
theorem example1_cl03_A :
    let hpq03 : (0 : ℕ) + 3 = 3 := by decide
    let A : CliffordAlgebra (realCliffordForm 0 3) :=
      algebraMap ℝ _ (9 / 10 : ℝ) - (1 / 3 : ℝ) • e3 hpq03
    detNorm hpq03 (A - 1) = Real.sqrt 109 / 30 ∧
      detNorm hpq03 (A - 1) < 1 ∧
      ‖A - 1‖ < 1 ∧
      NormedSpace.exp (NormedSpace.log A) = A ∧
      NormedSpace.exp
        (Real.log (Real.sqrt 829 / 30) • (1 : CliffordAlgebra (realCliffordForm 0 3)) -
          Real.arctan (10 / 27) • e3 hpq03) = A := by
  intro hpq03 A
  have hB_coeffs : A - 1 = ofCoeffs hpq03 (-(1 / 10)) 0 0 (-(1 / 3)) 0 0 0 0 := by
    simp [A, ofCoeffs_def, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]; module
  have hdet_eq : detCoeff hpq03 (A - 1) = (109 / 900 : ℝ) ^ 2 := by
    rw [hB_coeffs, detCoeff_eq, dotPart_eq, wedgeScalar_def]
    have hw0 : sigWeight 0 3 hpq03 0 = -1 := sigWeight_of_le hpq03 (by decide)
    have hw1 : sigWeight 0 3 hpq03 1 = -1 := sigWeight_of_le hpq03 (by decide)
    have hw2 : sigWeight 0 3 hpq03 2 = -1 := sigWeight_of_le hpq03 (by decide)
    simp only [coeff0_ofCoeffs, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs,
      coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs, coeff123_ofCoeffs,
      hw0, hw1, hw2]
    norm_num
  have hdetNorm : detNorm hpq03 (A - 1) = Real.sqrt 109 / 30 := by
    rw [detNorm_def, hdet_eq, abs_of_pos (by positivity)]
    have h1 : ((109 / 900 : ℝ) ^ 2) ^ ((1 : ℝ) / 4) = (109 / 900 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (109 / 900 : ℝ) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdet_lt : detNorm hpq03 (A - 1) < 1 := by
    rw [hdetNorm, div_lt_one (by norm_num)]
    have h109 : Real.sqrt 109 < Real.sqrt 900 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h109
  have hnorm_lt : ‖A - 1‖ < 1 := by
    have hsplit : A - 1 = (-1 / 10 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
        (-1 / 3 : ℝ) • e3 hpq03 := by
      simp [A, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]; module
    have he3_le : ‖e3 hpq03‖ ≤ 1 := by rw [e3_def]; exact basisVec_norm_le_one hpq03 2
    calc ‖A - 1‖
        ≤ ‖(-1 / 10 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 0 3))‖ +
            ‖(-1 / 3 : ℝ) • e3 hpq03‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = (1 / 10 : ℝ) + (1 / 3 : ℝ) * ‖e3 hpq03‖ := by
          rw [norm_smul, norm_smul, norm_one, mul_one]; norm_num
      _ ≤ 1 / 10 + (1 / 3) * 1 := by gcongr
      _ < 1 := by norm_num
  have hcos : Real.cos (-Real.arctan (10 / 27)) = 27 / Real.sqrt 829 := by
    rw [Real.cos_neg, Real.cos_arctan]
    have h829 : 1 + (10 / 27 : ℝ) ^ 2 = 829 / 27 ^ 2 := by norm_num
    rw [h829, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]; field_simp
  have hsin : Real.sin (-Real.arctan (10 / 27)) = -(10 / Real.sqrt 829) := by
    rw [Real.sin_neg, Real.sin_arctan]
    have h829 : 1 + (10 / 27 : ℝ) ^ 2 = 829 / 27 ^ 2 := by norm_num
    rw [h829, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]; field_simp
  have he3_sq : e3 hpq03 * e3 hpq03 = -1 := by
    rw [e3_sq, sigWeight_of_le hpq03 (by decide), map_neg, map_one]
  have hcomm : Commute (Real.log (Real.sqrt 829 / 30) •
      (1 : CliffordAlgebra (realCliffordForm 0 3))) (-(Real.arctan (10 / 27) • e3 hpq03)) :=
    ((Commute.one_left _).smul_left _).neg_right
  have hexp_exact :
      NormedSpace.exp
        (Real.log (Real.sqrt 829 / 30) • (1 : CliffordAlgebra (realCliffordForm 0 3)) -
          Real.arctan (10 / 27) • e3 hpq03) = A := by
    rw [sub_eq_add_neg, NormedSpace.exp_add_of_commute hcomm, ← neg_smul,
      NormedSpace.exp_real_smul_one, exp_smul_of_sq_eq_neg_one he3_sq,
      Real.exp_log (by positivity), hcos, hsin]
    simp only [smul_smul, mul_add, one_mul, smul_mul_assoc,
      Algebra.algebraMap_eq_smul_one, A, sub_eq_add_neg, ← neg_smul]
    have hne : Real.sqrt 829 ≠ 0 := by positivity
    congr 1
    · congr 1; field_simp [hne]; norm_num
    · congr 1; field_simp [hne]; norm_num
  exact ⟨hdetNorm, hdet_lt, hnorm_lt, mercator_exp_log_of_norm_lt_one hnorm_lt, hexp_exact⟩

/-- Example 1 (`logarithm3D.tex:368-381`), divergent case `A' = -9/10 - (1/3) e₃` in `Cl(0, 3)`:
`detNorm (A' - 1) = √3349 / 30 > 1`, Mercator series diverges, and closed-form `exp` gives `A'`. -/
theorem example1_cl03_A' :
    let hpq03 : (0 : ℕ) + 3 = 3 := by decide
    let A' : CliffordAlgebra (realCliffordForm 0 3) :=
      algebraMap ℝ _ (-(9 / 10 : ℝ)) - (1 / 3 : ℝ) • e3 hpq03
    detNorm hpq03 (A' - 1) = Real.sqrt 3349 / 30 ∧
      1 < detNorm hpq03 (A' - 1) ∧
      ¬ Summable (fun j : ℕ ↦ ((j + 1 : ℚ)⁻¹) • (1 - A') ^ (j + 1)) ∧
      NormedSpace.exp
        ((Real.log 829 / 2 - Real.log 30) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
          (Real.arctan (10 / 27) - Real.pi) • e3 hpq03) = A' := by
  intro hpq03 A'
  have hB_coeffs : A' - 1 = ofCoeffs hpq03 (-(19 / 10)) 0 0 (-(1 / 3)) 0 0 0 0 := by
    simp [A', ofCoeffs_def, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]; module
  have hdet_eq : detCoeff hpq03 (A' - 1) = (3349 / 900 : ℝ) ^ 2 := by
    rw [hB_coeffs, detCoeff_eq, dotPart_eq, wedgeScalar_def]
    have hw0 : sigWeight 0 3 hpq03 0 = -1 := sigWeight_of_le hpq03 (by decide)
    have hw1 : sigWeight 0 3 hpq03 1 = -1 := sigWeight_of_le hpq03 (by decide)
    have hw2 : sigWeight 0 3 hpq03 2 = -1 := sigWeight_of_le hpq03 (by decide)
    simp only [coeff0_ofCoeffs, coeff1_ofCoeffs, coeff2_ofCoeffs, coeff3_ofCoeffs,
      coeff12_ofCoeffs, coeff13_ofCoeffs, coeff23_ofCoeffs, coeff123_ofCoeffs,
      hw0, hw1, hw2]
    norm_num
  have hdetNorm : detNorm hpq03 (A' - 1) = Real.sqrt 3349 / 30 := by
    rw [detNorm_def, hdet_eq, abs_of_pos (by positivity)]
    have h1 : ((3349 / 900 : ℝ) ^ 2) ^ ((1 : ℝ) / 4) = (3349 / 900 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (3349 / 900 : ℝ) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdet_gt : 1 < detNorm hpq03 (A' - 1) := by
    rw [hdetNorm, one_lt_div (by norm_num)]
    have h3349 : Real.sqrt 900 < Real.sqrt 3349 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h3349
  have hnsum : ¬ Summable (fun j : ℕ ↦ ((j + 1 : ℚ)⁻¹) • (1 - A') ^ (j + 1)) := by
    intro hsum
    let π₁ : CliffordAlgebra (realCliffordForm 0 3) →ₗ[ℝ] ℍ[ℝ] :=
      (LinearMap.fst ℝ ℍ[ℝ] ℍ[ℝ]).comp cl03EquivQuatProd.toLinearMap
    have hcont : Continuous π₁ := π₁.continuous_of_finiteDimensional
    have hsum1 : Summable (fun j : ℕ ↦ π₁ (((j + 1 : ℚ)⁻¹) • (1 - A') ^ (j + 1))) :=
      hsum.map π₁.toAddMonoidHom hcont
    have htend0 : Tendsto (fun j : ℕ ↦ π₁ (((j + 1 : ℚ)⁻¹) • (1 - A') ^ (j + 1)))
        atTop (𝓝 0) := hsum1.tendsto_atTop_zero
    have hnsq_cont : Continuous (Quaternion.normSq : ℍ[ℝ] → ℝ) :=
      Quaternion.continuous_normSq
    have htend_norm : Tendsto
        (fun j : ℕ ↦ Quaternion.normSq (π₁ (((j + 1 : ℚ)⁻¹) • (1 - A') ^ (j + 1))))
        atTop (𝓝 0) := by
      have h0 : Quaternion.normSq (0 : ℍ[ℝ]) = 0 := by simp
      have hcomp := hnsq_cont.continuousAt.tendsto.comp htend0
      simp only [Function.comp_def, h0] at hcomp
      exact hcomp
    have hq_val : π₁ (1 - A') = (⟨19 / 10, 0, 0, 1 / 3⟩ : ℍ[ℝ]) := by
      have h1A : 1 - A' = (19 / 10 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
          (1 / 3 : ℝ) • e3 hpq03 := by
        simp [A', Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]; module
      change (cl03EquivQuatProd (1 - A')).1 = _
      rw [h1A]
      simp only [map_add, map_smul, map_one, cl03EquivQuatProd_e3, Prod.fst_add,
        Prod.smul_fst, Prod.fst_one]
      ext <;> simp
    have hnsq_q : Quaternion.normSq (π₁ (1 - A')) = 3349 / 900 := by
      rw [hq_val]; simp [Quaternion.normSq_def']; norm_num
    have hpow_mul : ∀ x y : CliffordAlgebra (realCliffordForm 0 3),
        π₁ (x * y) = π₁ x * π₁ y := fun x y ↦ by
      change (cl03EquivQuatProd (x * y)).1 = (cl03EquivQuatProd x).1 * (cl03EquivQuatProd y).1
      rw [map_mul, Prod.fst_mul]
    have hpow_n : ∀ n : ℕ, π₁ ((1 - A') ^ n) = π₁ (1 - A') ^ n := by
      intro n
      induction n with
      | zero =>
          rw [pow_zero]
          change (cl03EquivQuatProd 1).1 = 1
          simp
      | succ n ih => rw [pow_succ, hpow_mul, ih, pow_succ]
    have hge1 : ∀ j : ℕ,
        1 ≤ Quaternion.normSq (π₁ (((j + 1 : ℚ)⁻¹) • (1 - A') ^ (j + 1))) := by
      intro j
      rw [qsmul_eq_real_smul, π₁.map_smul, hpow_n]
      push_cast
      have hnsq_alg :
          Quaternion.normSq (algebraMap ℝ ℍ[ℝ] ((j : ℝ) + 1)⁻¹) =
            ((j : ℝ) + 1)⁻¹ ^ 2 := by
        simp [Quaternion.normSq_def']
      rw [Algebra.smul_def, map_mul, map_pow, hnsq_q, hnsq_alg]
      have h3 : (3 : ℝ) ^ (j + 1) ≤ (3349 / 900 : ℝ) ^ (j + 1) := by gcongr; norm_num
      have h3j : ((j + 1 : ℝ) ^ 2) ≤ (3 : ℝ) ^ (j + 1) := by
        suffices ∀ m : ℕ, ((m + 1 : ℝ) ^ 2) ≤ (3 : ℝ) ^ (m + 1) from this j
        intro m
        induction m with
        | zero => norm_num
        | succ k ih =>
            rcases Nat.eq_zero_or_pos k with rfl | hk
            · norm_num
            · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
              have hstep : ((k + 1 + 1 : ℝ) ^ 2) ≤ 3 * ((k + 1 : ℝ) ^ 2) := by
                nlinarith
              calc ((↑(k + 1) + 1 : ℝ) ^ 2)
                  = ((k + 1 + 1 : ℝ) ^ 2) := by push_cast; ring
                _ ≤ 3 * ((k + 1 : ℝ) ^ 2) := hstep
                _ ≤ 3 * (3 : ℝ) ^ (k + 1) := by gcongr
                _ = (3 : ℝ) ^ (k + 1 + 1) := by ring
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      calc (1 : ℝ) = ((j + 1 : ℝ)⁻¹) ^ 2 * (j + 1 : ℝ) ^ 2 := by field_simp [hj_pos.ne']
        _ ≤ ((j + 1 : ℝ)⁻¹) ^ 2 * (3 : ℝ) ^ (j + 1) := by gcongr
        _ ≤ ((j + 1 : ℝ)⁻¹) ^ 2 * (3349 / 900 : ℝ) ^ (j + 1) := by gcongr
    have hev : ∀ᶠ (j : ℕ) in atTop,
        Quaternion.normSq (π₁ (((j + 1 : ℚ)⁻¹) • (1 - A') ^ (j + 1))) < 1 :=
      htend_norm.eventually (Iio_mem_nhds (by norm_num))
    rcases hev.exists with ⟨j, hj⟩
    exact absurd (hge1 j) (not_le_of_gt hj)
  have hcos : Real.cos (Real.arctan (10 / 27) - Real.pi) = -(27 / Real.sqrt 829) := by
    rw [Real.cos_sub_pi, Real.cos_arctan]
    have h829 : 1 + (10 / 27 : ℝ) ^ 2 = 829 / 27 ^ 2 := by norm_num
    rw [h829, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]; field_simp
  have hsin : Real.sin (Real.arctan (10 / 27) - Real.pi) = -(10 / Real.sqrt 829) := by
    rw [Real.sin_sub_pi, Real.sin_arctan]
    have h829 : 1 + (10 / 27 : ℝ) ^ 2 = 829 / 27 ^ 2 := by norm_num
    rw [h829, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]; field_simp
  have he3_sq : e3 hpq03 * e3 hpq03 = -1 := by
    rw [e3_sq, sigWeight_of_le hpq03 (by decide), map_neg, map_one]
  have hcomm : Commute
      ((Real.log 829 / 2 - Real.log 30) • (1 : CliffordAlgebra (realCliffordForm 0 3)))
      ((Real.arctan (10 / 27) - Real.pi) • e3 hpq03) :=
    ((Commute.one_left _).smul_left _).smul_right _
  have hlog_eq : Real.exp (Real.log 829 / 2 - Real.log 30) = Real.sqrt 829 / 30 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num), div_eq_mul_inv (Real.log 829) 2,
      Real.exp_mul, Real.exp_log (by norm_num), ← one_div, ← Real.sqrt_eq_rpow]
  have hexp_exact :
      NormedSpace.exp
        ((Real.log 829 / 2 - Real.log 30) • (1 : CliffordAlgebra (realCliffordForm 0 3)) +
          (Real.arctan (10 / 27) - Real.pi) • e3 hpq03) = A' := by
    rw [NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one,
      exp_smul_of_sq_eq_neg_one he3_sq, hlog_eq, hcos, hsin]
    simp only [smul_smul, mul_add, one_mul, smul_mul_assoc,
      Algebra.algebraMap_eq_smul_one, A', sub_eq_add_neg, ← neg_smul]
    have hne : Real.sqrt 829 ≠ 0 := by positivity
    congr 1
    · congr 1; field_simp [hne]; norm_num
    · congr 1; field_simp [hne]; norm_num
  exact ⟨hdetNorm, hdet_gt, hnsum, hexp_exact⟩

end SeriesAndExample1

/-! ### Section 2.3: Double-Argument Arc Tangent (`arctanProperties`) -/

section Arctan2Props

/-- Second-quadrant / negative-x nonneg-y branch:
`Real.arctan2 y x = Real.arctan (y / x) + π` when `x < 0` and `0 ≤ y`. -/
theorem arctan2_of_neg_of_nonneg {y x : ℝ} (hx : x < 0) (hy : 0 ≤ y) :
    Real.arctan2 y x = Real.arctan (y / x) + Real.pi := by
  by_cases hy0 : y = 0
  · subst hy0
    have hpi : Real.arctan2 0 x = Real.pi := Real.arctan2_eq_pi_iff.mpr ⟨hx, rfl⟩
    simp [hpi]
  · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    let w : ℂ := ((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I
    have hw_im : w.im < 0 := by simp [w, hy_pos]
    have hzw : (x : ℂ) + (y : ℂ) * Complex.I = -w := by simp [w]; ring
    rw [Real.arctan2_def, hzw, Complex.arg_neg_eq_arg_add_pi_of_im_neg hw_im]
    have hw_pos : 0 < (-x) := neg_pos.mpr hx
    have harg_w : Complex.arg w = Real.arctan ((-y) / (-x)) := by
      simpa [w, Real.arctan2_def] using Real.arctan2_of_pos (y := -y) (x := -x) hw_pos
    rw [harg_w, neg_div_neg_eq]

/-- Third-quadrant branch: `Real.arctan2 y x = Real.arctan (y / x) - π` when `x < 0` and `y < 0`. -/
theorem arctan2_of_neg_of_neg {y x : ℝ} (hx : x < 0) (hy : y < 0) :
    Real.arctan2 y x = Real.arctan (y / x) - Real.pi := by
  let w : ℂ := ((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I
  have hw_im : 0 < w.im := by simp [w, hy]
  have hzw : (x : ℂ) + (y : ℂ) * Complex.I = -w := by simp [w]; ring
  rw [Real.arctan2_def, hzw, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw_im]
  have hw_pos : 0 < (-x) := neg_pos.mpr hx
  have harg_w : Complex.arg w = Real.arctan ((-y) / (-x)) := by
    simpa [w, Real.arctan2_def] using Real.arctan2_of_pos (y := -y) (x := -x) hw_pos
  rw [harg_w, neg_div_neg_eq]

/-- Positive imaginary axis: `Real.arctan2 y 0 = π / 2` when `0 < y`. -/
theorem arctan2_of_zero_of_pos {y : ℝ} (hy : 0 < y) :
    Real.arctan2 y 0 = Real.pi / 2 := by
  rw [Real.arctan2_def, Complex.arg_eq_pi_div_two_iff]
  simp [hy]

/-- Negative imaginary axis: `Real.arctan2 y 0 = -(π / 2)` when `y < 0`. -/
theorem arctan2_of_zero_of_neg {y : ℝ} (hy : y < 0) :
    Real.arctan2 y 0 = -(Real.pi / 2) := by
  rw [Real.arctan2_def, Complex.arg_eq_neg_pi_div_two_iff]
  simp [hy]

/-- Complete corrected piecewise characterization of `Real.arctan2` (fixing the swapped `±π`
signs in Eq. `(441–447)` of `arXiv:2305.09469`). -/
theorem arctan2_piecewise (y x : ℝ) :
    Real.arctan2 y x =
      if 0 < x then Real.arctan (y / x)
      else if x < 0 then
        if 0 ≤ y then Real.arctan (y / x) + Real.pi else Real.arctan (y / x) - Real.pi
      else if 0 < y then Real.pi / 2
      else if y < 0 then -(Real.pi / 2)
      else 0 := by
  rcases lt_trichotomy x 0 with hx_lt | rfl | hx_gt
  · by_cases hy : 0 ≤ y
    · simp only [hx_lt.not_gt, hx_lt, hy, ↓reduceIte]
      exact arctan2_of_neg_of_nonneg hx_lt hy
    · simp only [hx_lt.not_gt, hx_lt, hy, ↓reduceIte]
      exact arctan2_of_neg_of_neg hx_lt (lt_of_not_ge hy)
  · rcases lt_trichotomy y 0 with hy_lt | rfl | hy_gt
    · simp only [lt_irrefl (0 : ℝ), hy_lt.not_gt, hy_lt, ↓reduceIte]
      exact arctan2_of_zero_of_neg hy_lt
    · simp
    · simp only [lt_irrefl (0 : ℝ), hy_gt, ↓reduceIte]
      exact arctan2_of_zero_of_pos hy_gt
  · simp only [hx_gt, ↓reduceIte]
    exact Real.arctan2_of_pos hx_gt

/-- Branch cut values at `θ = π` and `θ = -π` (`logarithm3D.tex:422-427`). -/
theorem arctan2_sin_cos_pi_and_neg_pi :
    Real.arctan2 (Real.sin Real.pi) (Real.cos Real.pi) = Real.pi ∧
      Real.arctan2 (Real.sin (-Real.pi)) (Real.cos (-Real.pi)) = Real.pi := by
  simp [Real.arctan2_eq_pi_iff]

/-- Right-hand branch jump at `θ = π`: `lim_{θ → π₊} arctan2 (sin θ) (cos θ) = -π`. -/
theorem tendsto_arctan2_sin_cos_right_pi :
    Tendsto (fun θ ↦ Real.arctan2 (Real.sin θ) (Real.cos θ)) (𝓝[>] Real.pi) (𝓝 (-Real.pi)) := by
  have h_eq : ∀ᶠ θ in 𝓝[>] Real.pi,
      Real.arctan2 (Real.sin θ) (Real.cos θ) = θ - 2 * Real.pi := by
    have hmem : Set.Ioo Real.pi (Real.pi + 1) ∈ 𝓝[>] Real.pi :=
      Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hmem] with θ ⟨h1, h2⟩
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hmemIoc : θ - 2 * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith, by linarith⟩
    have hs : Real.sin θ = Real.sin (θ - 2 * Real.pi) := by
      rw [← Real.sin_add_two_pi (θ - 2 * Real.pi)]; ring_nf
    have hc : Real.cos θ = Real.cos (θ - 2 * Real.pi) := by
      rw [← Real.cos_add_two_pi (θ - 2 * Real.pi)]; ring_nf
    rw [hs, hc, Real.arctan2_sin_cos hmemIoc]
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  have hlim : Tendsto (fun θ : ℝ ↦ θ - 2 * Real.pi) (𝓝[>] Real.pi)
      (𝓝 (Real.pi - 2 * Real.pi)) :=
    (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [sub_eq_add_neg, two_mul] using hlim

/-- Right-hand limit at `θ = -π`: `lim_{θ → (-π)₊} arctan2 (sin θ) (cos θ) = -π`. -/
theorem tendsto_arctan2_sin_cos_right_neg_pi :
    Tendsto (fun θ ↦ Real.arctan2 (Real.sin θ) (Real.cos θ))
      (𝓝[>] (-Real.pi)) (𝓝 (-Real.pi)) := by
  have h_eq : ∀ᶠ θ in 𝓝[>] (-Real.pi),
      Real.arctan2 (Real.sin θ) (Real.cos θ) = θ := by
    have hmem : Set.Ioo (-Real.pi) 0 ∈ 𝓝[>] (-Real.pi) :=
      Ioo_mem_nhdsGT (neg_lt_zero.mpr Real.pi_pos)
    filter_upwards [hmem] with θ ⟨h1, h2⟩
    exact Real.arctan2_sin_cos ⟨h1, le_of_lt (h2.trans Real.pi_pos)⟩
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  exact continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds

/-- Explicit quadrant examples from `logarithm3D.tex:431-434` (`(±17, ±10)`). -/
theorem arctan2_examples_mathematica :
    Real.arctan2 10 17 = Real.arctan (10 / 17) ∧
      Real.arctan2 10 (-17) = Real.pi - Real.arctan (10 / 17) ∧
      Real.arctan2 (-10) 17 = -Real.arctan (10 / 17) ∧
      Real.arctan2 (-10) (-17) = -Real.pi + Real.arctan (10 / 17) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Real.arctan2_of_pos (by norm_num)
  · rw [arctan2_of_neg_of_nonneg (by norm_num) (by norm_num),
      show (10 : ℝ) / -17 = -(10 / 17) by ring, Real.arctan_neg]; ring
  · rw [Real.arctan2_of_pos (by norm_num), show (-10 : ℝ) / 17 = -(10 / 17) by ring,
      Real.arctan_neg]
  · rw [arctan2_of_neg_of_neg (by norm_num) (by norm_num),
      show (-10 : ℝ) / -17 = 10 / 17 by ring]; ring

end Arctan2Props

end Papers.arxiv_2305_09469

end
