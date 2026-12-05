module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Michael Wilson, "Growth and decay of
   H\"older moduli", arXiv:2307.09525, https://arxiv.org/abs/2307.09525. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09525.DyadicKernelBounds
public import Papers.arxiv_2307_09525.HolderModulus
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Almost-Orthogonality of Vaguelet Families

This module formalizes the vaguelet almost-orthogonality results of James Michael Wilson,
*Growth and decay of Hölder moduli* (`arXiv:2307.09525`): the Coifman–Meyer theorem, the removal
of the `α < ε` restriction via Lemma 1, the extension to
polynomially growing Hölder moduli via Theorem 2, and the gradient corollary.

## Main declarations

* `Papers.arxiv_2307_09525.weighted_schur_quadratic_le`: weighted Schur test for Hermitian
  quadratic forms.
* `Papers.arxiv_2307_09525.coifmanMeyer_vaguelet_almostOrthogonal_of_lt`: Coifman–Meyer
  almost-orthogonality for `0 < α < ε`.
* `Papers.arxiv_2307_09525.coifmanMeyer_vaguelet_almostOrthogonal`: Coifman–Meyer
  almost-orthogonality for arbitrary `α > 0` and `ε > 0` (Remark after Theorem 1 and Lemma 1).
* `Papers.arxiv_2307_09525.vaguelet_almostOrthogonal_of_polyGrowth`: almost-orthogonality
  under polynomially growing Hölder moduli (Remark after Theorem 2).
* `Papers.arxiv_2307_09525.vaguelet_almostOrthogonal_of_fderiv`: almost-orthogonality for
  differentiable families with polynomially bounded gradients.

## Source correspondence

* Theorem 1: `main.tex` (lines 86–94).
* Remark removing `α < ε`: `main.tex` (lines 96 and 138).
* Remark on polynomially growing Hölder moduli: `main.tex`
  (line 111).
* Corollary 1: `main.tex` (lines 113–118).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09525

open MeasureTheory Finset Filter
open scoped Topology

/-- **Weighted Schur test** for quadratic forms: if `‖K i j‖ = ‖K j i‖` and positive weights `w`
satisfy `∑ j ∈ S, ‖K i j‖ * (w j / w i) ≤ A` for every `i ∈ S`, then
`‖∑ i ∈ S, ∑ j ∈ S, lam i * star (lam j) * K i j‖ ≤ A * ∑ i ∈ S, ‖lam i‖ ^ 2`. -/
theorem weighted_schur_quadratic_le {ι : Type*} (S : Finset ι)
    (K : ι → ι → ℂ) (w : ι → ℝ) {A : ℝ}
    (hw : ∀ i ∈ S, 0 < w i)
    (hsymm : ∀ i ∈ S, ∀ j ∈ S, ‖K i j‖ = ‖K j i‖)
    (hrow : ∀ i ∈ S, ∑ j ∈ S, ‖K i j‖ * (w j / w i) ≤ A)
    (lam : ι → ℂ) :
    ‖∑ i ∈ S, ∑ j ∈ S, lam i * star (lam j) * K i j‖ ≤
      A * ∑ i ∈ S, ‖lam i‖ ^ 2 := by
  have hterm : ∀ i ∈ S, ∀ j ∈ S,
      ‖lam i‖ * ‖lam j‖ * ‖K i j‖ ≤
        (‖lam i‖ ^ 2 * (‖K i j‖ * (w j / w i)) +
          ‖lam j‖ ^ 2 * (‖K j i‖ * (w i / w j))) / 2 := by
    intro i hi j hj
    have hwi : 0 < w i := hw i hi
    have hwj : 0 < w j := hw j hj
    let a : ℝ := ‖lam i‖ * Real.sqrt (‖K i j‖ * (w j / w i))
    let b : ℝ := ‖lam j‖ * Real.sqrt (‖K j i‖ * (w i / w j))
    have ha2 : a ^ 2 = ‖lam i‖ ^ 2 * (‖K i j‖ * (w j / w i)) := by
      dsimp [a]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hb2 : b ^ 2 = ‖lam j‖ ^ 2 * (‖K j i‖ * (w i / w j)) := by
      dsimp [b]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hab : a * b = ‖lam i‖ * ‖lam j‖ * ‖K i j‖ := by
      dsimp [a, b]
      rw [hsymm i hi j hj]
      have hprod : (‖K j i‖ * (w j / w i)) * (‖K j i‖ * (w i / w j)) = ‖K j i‖ ^ 2 := by
        field_simp [hwi.ne', hwj.ne']
      calc (‖lam i‖ * Real.sqrt (‖K j i‖ * (w j / w i))) *
            (‖lam j‖ * Real.sqrt (‖K j i‖ * (w i / w j)))
          = ‖lam i‖ * ‖lam j‖ *
              (Real.sqrt (‖K j i‖ * (w j / w i)) * Real.sqrt (‖K j i‖ * (w i / w j))) := by ring
        _ = ‖lam i‖ * ‖lam j‖ *
              Real.sqrt ((‖K j i‖ * (w j / w i)) * (‖K j i‖ * (w i / w j))) := by
            rw [← Real.sqrt_mul (by positivity)]
        _ = ‖lam i‖ * ‖lam j‖ * ‖K j i‖ := by
            rw [hprod, Real.sqrt_sq (norm_nonneg _)]
    have hamgm : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    linarith
  have hsum1 :
      (∑ i ∈ S, ∑ j ∈ S, ‖lam i‖ ^ 2 * (‖K i j‖ * (w j / w i))) ≤
        A * ∑ i ∈ S, ‖lam i‖ ^ 2 := by
    calc ∑ i ∈ S, ∑ j ∈ S, ‖lam i‖ ^ 2 * (‖K i j‖ * (w j / w i))
        = ∑ i ∈ S, ‖lam i‖ ^ 2 * ∑ j ∈ S, ‖K i j‖ * (w j / w i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum]
      _ ≤ ∑ i ∈ S, ‖lam i‖ ^ 2 * A := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
      _ = A * ∑ i ∈ S, ‖lam i‖ ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
  have hsum2 :
      (∑ i ∈ S, ∑ j ∈ S, ‖lam j‖ ^ 2 * (‖K j i‖ * (w i / w j))) ≤
        A * ∑ i ∈ S, ‖lam i‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact hsum1
  calc ‖∑ i ∈ S, ∑ j ∈ S, lam i * star (lam j) * K i j‖
      ≤ ∑ i ∈ S, ‖∑ j ∈ S, lam i * star (lam j) * K i j‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖lam i * star (lam j) * K i j‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ = ∑ i ∈ S, ∑ j ∈ S, ‖lam i‖ * ‖lam j‖ * ‖K i j‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, norm_mul, norm_star]
    _ ≤ ∑ i ∈ S, ∑ j ∈ S,
          (‖lam i‖ ^ 2 * (‖K i j‖ * (w j / w i)) +
            ‖lam j‖ ^ 2 * (‖K j i‖ * (w i / w j))) / 2 :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
    _ = ((∑ i ∈ S, ∑ j ∈ S, ‖lam i‖ ^ 2 * (‖K i j‖ * (w j / w i))) +
          (∑ i ∈ S, ∑ j ∈ S, ‖lam j‖ ^ 2 * (‖K j i‖ * (w i / w j)))) / 2 := by
        simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ (A * (∑ i ∈ S, ‖lam i‖ ^ 2) + A * (∑ i ∈ S, ‖lam i‖ ^ 2)) / 2 := by gcongr
    _ = A * ∑ i ∈ S, ‖lam i‖ ^ 2 := by ring

/-- Continuity of an `α`-Hölder function (`0 < α`). -/
private lemma continuous_of_holder_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    {g : E → F} (hg : ∀ x x', ‖g x - g x'‖ ≤ C * ‖x - x'‖ ^ α) :
    Continuous g := by
  rw [Metric.continuous_iff]
  intro x₀ ε₀ hε₀
  let δ₀ : ℝ := min 1 ((ε₀ / (2 * C)) ^ α⁻¹)
  have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨δ₀, hδ₀, fun x hx ↦ ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hx_le : ‖x - x₀‖ ≤ (ε₀ / (2 * C)) ^ α⁻¹ := hx.le.trans (min_le_right _ _)
  have hpow : ‖x - x₀‖ ^ α ≤ ε₀ / (2 * C) := by
    calc ‖x - x₀‖ ^ α ≤ ((ε₀ / (2 * C)) ^ α⁻¹) ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) hx_le hα.le
      _ = ε₀ / (2 * C) := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one]
  calc ‖g x - g x₀‖ ≤ C * ‖x - x₀‖ ^ α := hg x x₀
    _ ≤ C * (ε₀ / (2 * C)) := mul_le_mul_of_nonneg_left hpow hC.le
    _ = ε₀ / 2 := by field_simp [hC.ne']
    _ < ε₀ := half_lt_self hε₀

/-- **Theorem 1 (`\label{almostorthog}`, Coifman–Meyer 1997, Theorem 2):** if `0 < α < ε`,
`C₁, C₂ > 0`, and `{f^(Q)}` is a family of functions on `ℝ^d` with integral `0` satisfying
`|f^(Q)(x)| ≤ C₁ (1 + |x|)^(-d - ε)` and `|f^(Q)(x) - f^(Q)(x')| ≤ C₂ |x - x'|^α`, then the
vaguelet family `g^(Q)` satisfies `∫ |∑_{Q ∈ S} λ_Q g^(Q)|^2 dx ≤ A ∑_{Q ∈ S} |λ_Q|^2` for a
constant `A` depending only on `ε, α, C₁, C₂, d`. -/
theorem coifmanMeyer_vaguelet_almostOrthogonal_of_lt {d : ℕ} {α ε C₁ C₂ : ℝ}
    (hα : 0 < α) (hαε : α < ε) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ A : ℝ, 0 < A ∧ ∀ (f : DyadicCubeIdx d → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ Q, ∫ x : EuclideanSpace ℝ (Fin d), f Q x = 0) →
      (∀ Q x, ‖f Q x‖ ≤ C₁ * (1 + ‖x‖) ^ (-(d : ℝ) - ε)) →
      (∀ Q x x', ‖f Q x - f Q x'‖ ≤ C₂ * ‖x - x'‖ ^ α) →
      ∀ (S : Finset (DyadicCubeIdx d)) (lam : DyadicCubeIdx d → ℂ),
        ∫ x : EuclideanSpace ℝ (Fin d),
          ‖∑ Q ∈ S, lam Q * vaguelet f Q x‖ ^ 2 ≤
            A * ∑ Q ∈ S, ‖lam Q‖ ^ 2 := by
  have hε : 0 < ε := hα.trans hαε
  obtain ⟨A, hA, hschur⟩ := vaguelet_weighted_schur_sum_le (d := d) hε hα hαε hC₁ hC₂
  refine ⟨A, hA, ?_⟩
  intro f hf_zero hf_decay hf_holder S lam
  classical
  have hf_int : ∀ Q : DyadicCubeIdx d, Integrable (f Q) volume := fun Q ↦ by
    refine ((integrable_rpow_neg_one_add_norm hε).const_mul C₁).mono'
      (continuous_of_holder_aux hC₂ hα (hf_holder Q)).aestronglyMeasurable ?_
    filter_upwards with x
    exact hf_decay Q x
  have hvag_int : ∀ Q : DyadicCubeIdx d, Integrable (vaguelet f Q) volume := fun Q ↦ by
    have hfn : vaguelet f Q = fun x ↦
        ((dyadicMeasure Q) ^ (-(2⁻¹ : ℝ)) : ℝ) *
          f Q ((dyadicSidelength Q)⁻¹ • (x - dyadicCenter Q)) := by
      ext x
      exact vaguelet_def f Q x
    rw [hfn]
    exact (((hf_int Q).comp_smul (inv_ne_zero (dyadicSidelength_pos Q).ne')).comp_sub_right
      (dyadicCenter Q)).const_mul _
  have hvag_bound : ∀ Q : DyadicCubeIdx d, ∀ x,
      ‖vaguelet f Q x‖ ≤ (dyadicMeasure Q) ^ (-(2⁻¹ : ℝ)) * C₁ := fun Q x ↦ by
    simp only [vaguelet_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (dyadicMeasure_pos Q).le _)]
    let u := (dyadicSidelength Q)⁻¹ • (x - dyadicCenter Q)
    have hu : 0 ≤ ‖u‖ := norm_nonneg u
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have hle1 : (1 + ‖u‖) ^ (-(d : ℝ) - ε) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by linarith)
    have hfu : ‖f Q u‖ ≤ C₁ := by
      simpa using (hf_decay Q u).trans (mul_le_mul_of_nonneg_left hle1 hC₁.le)
    exact mul_le_mul_of_nonneg_left hfu (Real.rpow_nonneg (dyadicMeasure_pos Q).le _)
  have hpair_int : ∀ Q Q' : DyadicCubeIdx d, Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (lam Q * star (lam Q')) * (vaguelet f Q x * star (vaguelet f Q' x))) volume := by
    intro Q Q'
    refine (((hvag_int Q').norm.const_mul
      (‖lam Q * star (lam Q')‖ * ((dyadicMeasure Q) ^ (-(2⁻¹ : ℝ)) * C₁)))).mono'
      (((hvag_int Q).aestronglyMeasurable.mul
        (hvag_int Q').aestronglyMeasurable.star).const_mul (lam Q * star (lam Q'))) ?_
    filter_upwards with x
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hvag_bound Q x)
        (mul_nonneg (norm_nonneg (lam Q)) (norm_nonneg (lam Q'))))
      (norm_nonneg (vaguelet f Q' x))
  have hfin_int : ∀ (T : Finset (DyadicCubeIdx d))
      (g : DyadicCubeIdx d → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ Q, Integrable (g Q) volume) →
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ Q ∈ T, g Q x) volume := by
    intro T g hg
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a).add ih
  have hsum_inner_int : ∀ Q : DyadicCubeIdx d, Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ Q' ∈ S, (lam Q * star (lam Q')) * (vaguelet f Q x * star (vaguelet f Q' x))) volume :=
    fun Q ↦ hfin_int S _ (fun Q' ↦ hpair_int Q Q')
  have htot_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ Q ∈ S, ∑ Q' ∈ S,
          (lam Q * star (lam Q')) * (vaguelet f Q x * star (vaguelet f Q' x))) volume :=
    hfin_int S _ hsum_inner_int
  have hsq_expand :
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((‖∑ Q ∈ S, lam Q * vaguelet f Q x‖ ^ 2 : ℝ) : ℂ)) =
      fun x ↦ ∑ Q ∈ S, ∑ Q' ∈ S,
        (lam Q * star (lam Q')) * (vaguelet f Q x * star (vaguelet f Q' x)) := by
    ext x
    have hnormSq : ((‖∑ Q ∈ S, lam Q * vaguelet f Q x‖ ^ 2 : ℝ) : ℂ) =
        (∑ Q ∈ S, lam Q * vaguelet f Q x) * star (∑ Q' ∈ S, lam Q' * vaguelet f Q' x) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
      rfl
    rw [hnormSq, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q' _ ↦ ?_
    rw [star_mul']
    ring
  have hint_eq :
      (∫ x : EuclideanSpace ℝ (Fin d), ‖∑ Q ∈ S, lam Q * vaguelet f Q x‖ ^ 2) =
        (∑ Q ∈ S, ∑ Q' ∈ S, (lam Q * star (lam Q')) *
          ∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f Q' x)).re := by
    have hre : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖∑ Q ∈ S, lam Q * vaguelet f Q x‖ ^ 2) =
        fun x ↦ Complex.reCLM (∑ Q ∈ S, ∑ Q' ∈ S,
          (lam Q * star (lam Q')) * (vaguelet f Q x * star (vaguelet f Q' x))) := by
      ext x
      rw [← congrFun hsq_expand x, Complex.reCLM_apply, Complex.ofReal_re]
    rw [hre, Complex.reCLM.integral_comp_comm htot_int, Complex.reCLM_apply]
    congr 1
    have hfin_integral : ∀ (T : Finset (DyadicCubeIdx d))
        (g : DyadicCubeIdx d → EuclideanSpace ℝ (Fin d) → ℂ),
        (∀ Q, Integrable (g Q) volume) →
        (∫ x : EuclideanSpace ℝ (Fin d), ∑ Q ∈ T, g Q x) =
          ∑ Q ∈ T, ∫ x : EuclideanSpace ℝ (Fin d), g Q x := by
      intro T g hg
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (hg a) (hfin_int s g hg), ih]
    rw [hfin_integral S _ hsum_inner_int]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [hfin_integral S _ (fun Q' ↦ hpair_int Q Q')]
    refine Finset.sum_congr rfl fun Q' _ ↦ ?_
    exact integral_const_mul _ _
  rw [hint_eq]
  calc (∑ Q ∈ S, ∑ Q' ∈ S, (lam Q * star (lam Q')) *
          ∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f Q' x)).re
      ≤ ‖∑ Q ∈ S, ∑ Q' ∈ S, (lam Q * star (lam Q')) *
          ∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f Q' x)‖ :=
        Complex.re_le_norm _
    _ ≤ A * ∑ Q ∈ S, ‖lam Q‖ ^ 2 :=
        weighted_schur_quadratic_le S
          (fun Q Q' ↦ ∫ x : EuclideanSpace ℝ (Fin d), vaguelet f Q x * star (vaguelet f Q' x))
          (fun Q ↦ (dyadicMeasure Q) ^ (2⁻¹ : ℝ))
          (fun Q _ ↦ Real.rpow_pos_of_pos (dyadicMeasure_pos Q) _)
          (fun Q _ Q' _ ↦ norm_integral_vaguelet_mul_star_symm f Q Q')
          (fun Q hQ ↦ by
            have hrow := hschur f hf_zero hf_decay hf_holder S Q hQ
            convert hrow using 2 with Q'
            rw [Real.div_rpow (dyadicMeasure_pos Q').le (dyadicMeasure_pos Q).le])
          lam

/-- **Remark after Theorem 1 and Lemma 1** (`main.tex`, lines 96 and 138): the Coifman–Meyer
almost-orthogonality estimate holds for **all** `α > 0` and `ε > 0`, without requiring `α < ε`. -/
theorem coifmanMeyer_vaguelet_almostOrthogonal {d : ℕ} {α ε C₁ C₂ : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ A : ℝ, 0 < A ∧ ∀ (f : DyadicCubeIdx d → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ Q, ∫ x : EuclideanSpace ℝ (Fin d), f Q x = 0) →
      (∀ Q x, ‖f Q x‖ ≤ C₁ * (1 + ‖x‖) ^ (-(d : ℝ) - ε)) →
      (∀ Q x x', ‖f Q x - f Q x'‖ ≤ C₂ * ‖x - x'‖ ^ α) →
      ∀ (S : Finset (DyadicCubeIdx d)) (lam : DyadicCubeIdx d → ℂ),
        ∫ x : EuclideanSpace ℝ (Fin d),
          ‖∑ Q ∈ S, lam Q * vaguelet f Q x‖ ^ 2 ≤
            A * ∑ Q ∈ S, ‖lam Q‖ ^ 2 := by
  let ρ : ℝ := min 1 (ε / (2 * α))
  have hρ0 : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let α' : ℝ := ρ * α
  have hα' : 0 < α' := mul_pos hρ0 hα
  have hα'ε : α' < ε := by
    have hle : ρ * α ≤ ε / 2 := by
      calc ρ * α ≤ (ε / (2 * α)) * α := mul_le_mul_of_nonneg_right (min_le_right _ _) hα.le
        _ = ε / 2 := by field_simp [hα.ne']
    linarith
  let C₂' : ℝ := C₁ * max 2 (C₂ / C₁)
  have hC₂' : 0 < C₂' := mul_pos hC₁ (lt_of_lt_of_le zero_lt_two (le_max_left _ _))
  obtain ⟨A, hA, hmain⟩ :=
    coifmanMeyer_vaguelet_almostOrthogonal_of_lt (d := d) hα' hα'ε hC₁ hC₂'
  refine ⟨A, hA, fun f hf_zero hf_decay hf_holder S lam ↦ ?_⟩
  refine hmain f hf_zero hf_decay (fun Q x x' ↦ ?_) S lam
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ (C₁⁻¹ : ℝ) * f Q y
  have hg_bound : ∀ y, ‖g y‖ ≤ 1 := fun y ↦ by
    simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC₁.le)]
    have hle1 : (1 + ‖y‖) ^ (-(d : ℝ) - ε) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
        (by linarith [norm_nonneg y]) (by linarith [Nat.cast_nonneg (α := ℝ) d])
    calc C₁⁻¹ * ‖f Q y‖ ≤ C₁⁻¹ * (C₁ * (1 + ‖y‖) ^ (-(d : ℝ) - ε)) := by
          gcongr; exact hf_decay Q y
      _ ≤ C₁⁻¹ * (C₁ * 1) := by gcongr
      _ = 1 := by field_simp [hC₁.ne']
  have hg_holder : ∀ u v, ‖g u - g v‖ ≤ (C₂ / C₁) * ‖u - v‖ ^ α * (1 + max ‖u‖ ‖v‖) ^ (0 : ℝ) := by
    intro u v
    have hsub : g u - g v = (C₁⁻¹ : ℝ) * (f Q u - f Q v) := by dsimp [g]; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC₁.le),
      Real.rpow_zero, mul_one]
    calc C₁⁻¹ * ‖f Q u - f Q v‖ ≤ C₁⁻¹ * (C₂ * ‖u - v‖ ^ α) := by
          gcongr; exact hf_holder Q u v
      _ = (C₂ / C₁) * ‖u - v‖ ^ α := by ring
  have hscaled := holderModulus_rpow (div_nonneg hC₂.le hC₁.le) hρ0 hρ1 hg_bound hg_holder x x'
  rw [mul_zero, Real.rpow_zero, mul_one] at hscaled
  have hf_eq : ‖f Q x - f Q x'‖ = C₁ * ‖g x - g x'‖ := by
    have hsub : g x - g x' = (C₁⁻¹ : ℝ) * (f Q x - f Q x') := by dsimp [g]; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC₁.le),
      ← mul_assoc, mul_inv_cancel₀ hC₁.ne', one_mul]
  rw [hf_eq]
  calc C₁ * ‖g x - g x'‖ ≤ C₁ * (max 2 (C₂ / C₁) * ‖x - x'‖ ^ α') := by
        gcongr
    _ = C₂' * ‖x - x'‖ ^ α' := by dsimp [C₂']; ring

/-- **Remark after Theorem 2** (`main.tex`, line 111): Coifman–Meyer almost-orthogonality
holds even when the Hölder modulus of each `f^(Q)` grows polynomially,
`|f^(Q)(x) - f^(Q)(x')| ≤ C₂ |x - x'|^α (1 + max(|x|, |x'|))^M`. -/
theorem vaguelet_almostOrthogonal_of_polyGrowth {d : ℕ} {ε α C₁ C₂ M : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ (f : DyadicCubeIdx d → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ Q, ∫ x : EuclideanSpace ℝ (Fin d), f Q x = 0) →
      (∀ Q x, ‖f Q x‖ ≤ C₁ * (1 + ‖x‖) ^ (-(d : ℝ) - ε)) →
      (∀ Q x x', ‖f Q x - f Q x'‖ ≤ C₂ * ‖x - x'‖ ^ α * (1 + max ‖x‖ ‖x'‖) ^ M) →
      ∀ (S : Finset (DyadicCubeIdx d)) (lam : DyadicCubeIdx d → ℂ),
        ∫ x : EuclideanSpace ℝ (Fin d),
          ‖∑ Q ∈ S, lam Q * vaguelet f Q x‖ ^ 2 ≤
            A * ∑ Q ∈ S, ‖lam Q‖ ^ 2 := by
  have hR : 0 < (d : ℝ) + ε := by linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨D₂, hD₂, β, hβ, hthm2⟩ :=
    holderModulus_decay_of_polyGrowth (d := d) (div_pos hC₂ hC₁) hR hα hM le_rfl hR
  obtain ⟨A, hA, hcm⟩ :=
    coifmanMeyer_vaguelet_almostOrthogonal (d := d) hβ hε hC₁ (mul_pos hC₁ hD₂)
  refine ⟨A, hA, fun f hf_zero hf_decay hf_holder S lam ↦ ?_⟩
  refine hcm f hf_zero hf_decay (fun Q x x' ↦ ?_) S lam
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ (C₁⁻¹ : ℝ) * f Q y
  have hg_decay : ∀ y, ‖g y‖ ≤ (1 + ‖y‖) ^ (-((d : ℝ) + ε)) := fun y ↦ by
    simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC₁.le)]
    calc C₁⁻¹ * ‖f Q y‖ ≤ C₁⁻¹ * (C₁ * (1 + ‖y‖) ^ (-(d : ℝ) - ε)) := by
          gcongr; exact hf_decay Q y
      _ = (1 + ‖y‖) ^ (-((d : ℝ) + ε)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hC₁.ne', one_mul]
          congr 1; ring
  have hg_holder : ∀ u v, ‖g u - g v‖ ≤ (C₂ / C₁) * ‖u - v‖ ^ α * (1 + max ‖u‖ ‖v‖) ^ M := by
    intro u v
    have hsub : g u - g v = (C₁⁻¹ : ℝ) * (f Q u - f Q v) := by dsimp [g]; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC₁.le)]
    calc C₁⁻¹ * ‖f Q u - f Q v‖
        ≤ C₁⁻¹ * (C₂ * ‖u - v‖ ^ α * (1 + max ‖u‖ ‖v‖) ^ M) := by
          gcongr; exact hf_holder Q u v
      _ = (C₂ / C₁) * ‖u - v‖ ^ α * (1 + max ‖u‖ ‖v‖) ^ M := by ring
  have hdec := hthm2 g hg_decay hg_holder x x'
  rw [neg_zero, Real.rpow_zero, mul_one] at hdec
  have hf_eq : ‖f Q x - f Q x'‖ = C₁ * ‖g x - g x'‖ := by
    have hsub : g x - g x' = (C₁⁻¹ : ℝ) * (f Q x - f Q x') := by dsimp [g]; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hC₁.le),
      ← mul_assoc, mul_inv_cancel₀ hC₁.ne', one_mul]
  rw [hf_eq]
  calc C₁ * ‖g x - g x'‖ ≤ C₁ * (D₂ * ‖x - x'‖ ^ β) := by gcongr
    _ = (C₁ * D₂) * ‖x - x'‖ ^ β := by ring

/-- **Corollary 1:** if `{f^(Q)}` is a family of differentiable functions on
`ℝ^d` with integral `0` satisfying `|f^(Q)(x)| ≤ C₁ (1 + |x|)^(-d - ε)` and
`|∇ f^(Q)(x)| ≤ C₂ (1 + |x|)^M`, then the vaguelet family `g^(Q)` is almost-orthogonal with
constant `A` depending only on `ε, C₁, C₂, M, d`. -/
theorem vaguelet_almostOrthogonal_of_fderiv {d : ℕ} {ε C₁ C₂ M : ℝ}
    (hε : 0 < ε) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ (f : DyadicCubeIdx d → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ Q, Differentiable ℝ (f Q)) →
      (∀ Q, ∫ x : EuclideanSpace ℝ (Fin d), f Q x = 0) →
      (∀ Q x, ‖f Q x‖ ≤ C₁ * (1 + ‖x‖) ^ (-(d : ℝ) - ε)) →
      (∀ Q x, ‖fderiv ℝ (f Q) x‖ ≤ C₂ * (1 + ‖x‖) ^ M) →
      ∀ (S : Finset (DyadicCubeIdx d)) (lam : DyadicCubeIdx d → ℂ),
        ∫ x : EuclideanSpace ℝ (Fin d),
          ‖∑ Q ∈ S, lam Q * vaguelet f Q x‖ ^ 2 ≤
            A * ∑ Q ∈ S, ‖lam Q‖ ^ 2 := by
  obtain ⟨A, hA, hpoly⟩ :=
    vaguelet_almostOrthogonal_of_polyGrowth (d := d) hε zero_lt_one hC₁ hC₂ hM
  refine ⟨A, hA, fun f hf_diff hf_zero hf_decay hf_grad S lam ↦ ?_⟩
  refine hpoly f hf_zero hf_decay (fun Q x x' ↦ ?_) S lam
  have hseg : ∀ z ∈ segment ℝ x' x,
      ‖fderiv ℝ (f Q) z‖ ≤ C₂ * (1 + max ‖x‖ ‖x'‖) ^ M := by
    intro z hz
    rw [segment_eq_image] at hz
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
    have hznorm : ‖(1 - t) • x' + t • x‖ ≤ max ‖x‖ ‖x'‖ := by
      calc ‖(1 - t) • x' + t • x‖
          ≤ ‖(1 - t) • x'‖ + ‖t • x‖ := norm_add_le _ _
        _ = (1 - t) * ‖x'‖ + t * ‖x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
              Real.norm_of_nonneg ht0]
        _ ≤ (1 - t) * max ‖x‖ ‖x'‖ + t * max ‖x‖ ‖x'‖ := by
            gcongr
            · exact le_max_right _ _
            · exact le_max_left _ _
        _ = max ‖x‖ ‖x'‖ := by ring
    calc ‖fderiv ℝ (f Q) ((1 - t) • x' + t • x)‖
        ≤ C₂ * (1 + ‖(1 - t) • x' + t • x‖) ^ M := hf_grad Q _
      _ ≤ C₂ * (1 + max ‖x‖ ‖x'‖) ^ M := by
          gcongr
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hf_diff Q).differentiableAt) hseg (convex_segment x' x)
    (left_mem_segment ℝ x' x) (right_mem_segment ℝ x' x)
  rw [Real.rpow_one]
  calc ‖f Q x - f Q x'‖ ≤ C₂ * (1 + max ‖x‖ ‖x'‖) ^ M * ‖x - x'‖ := hmvt
    _ = C₂ * ‖x - x'‖ * (1 + max ‖x‖ ‖x'‖) ^ M := by ring

/-- **Non-vacuity / intended-domain instantiation**: for every dimension `d ≥ 1`, there exists an
explicit smooth, odd, rapidly decaying function `φ : EuclideanSpace ℝ (Fin d) → ℂ` with zero
integral, non-vanishing vaguelet coefficients, and bounded gradient that simultaneously inhabits
the joint hypotheses of conditions `(I)`–`(IV)`, Theorem 2, and
Corollary 1. -/
theorem exists_nondegenerate_vaguelet_example {d : ℕ} (hd : 1 ≤ d) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℂ,
      Differentiable ℝ φ ∧
      (∫ x : EuclideanSpace ℝ (Fin d), φ x = 0) ∧
      (∃ Q : DyadicCubeIdx d, ∃ x : EuclideanSpace ℝ (Fin d),
        vaguelet (fun _ ↦ φ) Q x ≠ 0) ∧
      HasConditionI d φ ∧ HasConditionII d φ ∧ HasConditionIII d φ ∧ HasConditionIV d φ ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        ‖φ x‖ ≤ (2 : ℝ) ^ (d + 1) * (1 + ‖x‖) ^ (-(d : ℝ) - 1)) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ φ x‖ ≤ (2 * (d : ℝ) * ((d : ℝ) + 1) + 1) * (1 + ‖x‖) ^ (0 : ℝ)) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let pi : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun i ↦ PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := pi i₀
  let S : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ 1 + ∑ i : Fin d, (pi i x) ^ 2
  let D : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ((S x ^ (d + 1) : ℝ) : ℂ)
  let φ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ((L x : ℝ) : ℂ) * (D x)⁻¹
  have hS_eq : ∀ x : EuclideanSpace ℝ (Fin d), S x = 1 + ‖x‖ ^ 2 := by
    intro x
    dsimp [S, pi]
    rw [EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hS_ge_one : ∀ x : EuclideanSpace ℝ (Fin d), 1 ≤ S x := by
    intro x
    rw [hS_eq]
    linarith [sq_nonneg ‖x‖]
  have hD_ne : ∀ x : EuclideanSpace ℝ (Fin d), D x ≠ 0 := by
    intro x
    dsimp [D]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (by linarith [hS_ge_one x]))
  have hL_norm : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [L, pi, Real.norm_eq_abs] using PiLp.norm_apply_le x i₀
  have hS_hasFDeriv : ∀ x : EuclideanSpace ℝ (Fin d),
      HasFDerivAt S (∑ i : Fin d, (2 * pi i x) • pi i) x := by
    intro x
    have hterm : ∀ i : Fin d,
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (pi i y) ^ 2)
          ((2 * pi i x) • pi i) x := fun i ↦ by
      have hsq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (pi i y) ^ 2) = fun y ↦ pi i y * pi i y := by
        ext y; ring
      have hder : ((2 * pi i x) • pi i) = pi i x • pi i + pi i x • pi i := by
        ext y; simp; ring
      rw [hsq, hder]
      exact (pi i).hasFDerivAt.mul (pi i).hasFDerivAt
    have hsum0 : HasFDerivAt
        (∑ i : Fin d, fun y : EuclideanSpace ℝ (Fin d) ↦ (pi i y) ^ 2)
        (∑ i : Fin d, (2 * pi i x) • pi i) x :=
      HasFDerivAt.sum fun i _ ↦ hterm i
    have hsum : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, (pi i y) ^ 2)
        (∑ i : Fin d, (2 * pi i x) • pi i) x := by
      convert hsum0 using 1
      ext y
      simp [Finset.sum_apply]
    have h1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 0 x :=
      hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x
    have hadd : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) + ∑ i : Fin d, (pi i y) ^ 2)
        (0 + ∑ i : Fin d, (2 * pi i x) • pi i) x :=
      h1.add hsum
    simpa [S] using hadd
  have hS_fderiv_norm : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ S x‖ ≤ 2 * (d : ℝ) * ‖x‖ := by
    intro x
    rw [(hS_hasFDeriv x).fderiv]
    calc ‖∑ i : Fin d, (2 * pi i x) • pi i‖
        ≤ ∑ i : Fin d, ‖(2 * pi i x) • pi i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, 2 * ‖x‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
          have hxi : |pi i x| ≤ ‖x‖ := by
            simpa [pi, Real.norm_eq_abs] using PiLp.norm_apply_le x i
          have hpi : ‖pi i‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
              simpa [pi, Real.norm_eq_abs] using PiLp.norm_apply_le y i
          calc 2 * |pi i x| * ‖pi i‖
              ≤ (2 * ‖x‖) * 1 := by gcongr
            _ = 2 * ‖x‖ := mul_one _
      _ = 2 * (d : ℝ) * ‖x‖ := by simp; ring
  have hD_hasFDeriv : ∀ x : EuclideanSpace ℝ (Fin d),
      HasFDerivAt D
        (Complex.ofRealCLM.comp
          ((((d + 1 : ℕ) : ℝ) * S x ^ d) • fderiv ℝ S x)) x := by
    intro x
    have hS' : HasFDerivAt S (fderiv ℝ S x) x := by
      rw [(hS_hasFDeriv x).fderiv]
      exact hS_hasFDeriv x
    have hpow : ∀ n : ℕ, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ S y ^ n)
        (((n : ℝ) * S x ^ (n - 1)) • fderiv ℝ S x) x := by
      intro n
      induction n with
      | zero => simpa using hasFDerivAt_const (1 : ℝ) x
      | succ n ih =>
        have hmul := hS'.mul ih
        convert hmul using 1
        · ext y; rw [pow_succ']; rfl
        · ext v
          cases n with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel, FunLike.coe_add, Pi.add_apply,
              FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.cast_add,
              Nat.cast_one]
            rw [pow_succ']
            ring
    have hSpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ S y ^ (d + 1))
        ((((d + 1 : ℕ) : ℝ) * S x ^ d) • fderiv ℝ S x) x := by
      simpa using hpow (d + 1)
    exact Complex.ofRealCLM.hasFDerivAt.comp x hSpow
  have hD_fderiv_norm : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ D x‖ ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) * S x ^ (d + 1) := by
    intro x
    rw [(hD_hasFDeriv x).fderiv]
    have hofReal : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
    have h2x : 2 * ‖x‖ ≤ S x := by
      rw [hS_eq]
      nlinarith [sq_nonneg (‖x‖ - 1)]
    calc ‖Complex.ofRealCLM.comp ((((d + 1 : ℕ) : ℝ) * S x ^ d) • fderiv ℝ S x)‖
        ≤ ‖Complex.ofRealCLM‖ *
            ‖(((d + 1 : ℕ) : ℝ) * S x ^ d) • fderiv ℝ S x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖(((d + 1 : ℕ) : ℝ) * S x ^ d)‖ * ‖fderiv ℝ S x‖) := by
          rw [norm_smul]
          exact mul_le_mul hofReal le_rfl (by positivity) zero_le_one
      _ = ((d : ℝ) + 1) * S x ^ d * ‖fderiv ℝ S x‖ := by
          rw [one_mul, Real.norm_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one]
      _ ≤ ((d : ℝ) + 1) * S x ^ d * (2 * (d : ℝ) * ‖x‖) := by gcongr; exact hS_fderiv_norm x
      _ = 2 * (d : ℝ) * ((d : ℝ) + 1) * (S x ^ d * ‖x‖) := by ring
      _ ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) * (S x ^ d * (S x / 2)) := by
          have : ‖x‖ ≤ S x / 2 := by linarith
          gcongr
      _ = (d : ℝ) * ((d : ℝ) + 1) * S x ^ (d + 1) := by
          rw [pow_succ]; ring
      _ ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) * S x ^ (d + 1) := by
          have : 0 ≤ (d : ℝ) * ((d : ℝ) + 1) * S x ^ (d + 1) := by positivity
          linarith
  have hφ_diff : Differentiable ℝ φ :=
    ((Complex.ofRealCLM.comp L).differentiable).mul
      (Differentiable.inv (fun x ↦ (hD_hasFDeriv x).differentiableAt) hD_ne)
  have hφ_decay : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖φ x‖ ≤ (2 : ℝ) ^ (d + 1) * (1 + ‖x‖) ^ (-(d : ℝ) - 1) := by
    intro x
    dsimp [φ, D]
    rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (by linarith [hS_ge_one x]) _)]
    have hLx : |L x| ≤ 1 + ‖x‖ := by
      have h1 : |L x| ≤ ‖x‖ := by
        simpa [L, pi, Real.norm_eq_abs] using PiLp.norm_apply_le x i₀
      linarith
    have hS_lower : (2⁻¹ : ℝ) * (1 + ‖x‖) ^ 2 ≤ S x := by
      rw [hS_eq]
      nlinarith [sq_nonneg (‖x‖ - 1)]
    have hS_pow : ((2⁻¹ : ℝ) * (1 + ‖x‖) ^ 2) ^ (d + 1) ≤ S x ^ (d + 1) :=
      pow_le_pow_left₀ (by positivity) hS_lower _
    have hpow_eq : ((2⁻¹ : ℝ) * (1 + ‖x‖) ^ 2) ^ (d + 1) =
        ((2 : ℝ) ^ (d + 1))⁻¹ * (1 + ‖x‖) ^ (2 * (d + 1)) := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm 2 (d + 1)]
    have hdeg_le : (1 + ‖x‖) ^ (d + 2) ≤ (1 + ‖x‖) ^ (2 * (d + 1)) :=
      pow_le_pow_right₀ (by linarith [norm_nonneg x]) (by omega)
    have hS_ge_deg : ((2 : ℝ) ^ (d + 1))⁻¹ * (1 + ‖x‖) ^ (d + 2) ≤ S x ^ (d + 1) := by
      rw [hpow_eq] at hS_pow
      exact (mul_le_mul_of_nonneg_left hdeg_le (by positivity)).trans hS_pow
    have h1x_pos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hrpow : (1 + ‖x‖) ^ (-(d : ℝ) - 1) = ((1 + ‖x‖) ^ (d + 1))⁻¹ := by
      have hexp : -(d : ℝ) - 1 = -((d + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_neg h1x_pos.le, Real.rpow_natCast]
    rw [hrpow]
    have hpow_split : (1 + ‖x‖) ^ (d + 2) = (1 + ‖x‖) * (1 + ‖x‖) ^ (d + 1) := by
      rw [show d + 2 = (d + 1) + 1 from rfl, pow_succ']
    calc |L x| * (S x ^ (d + 1))⁻¹
        ≤ (1 + ‖x‖) * (((2 : ℝ) ^ (d + 1))⁻¹ * (1 + ‖x‖) ^ (d + 2))⁻¹ := by
          gcongr
      _ = (1 + ‖x‖) * ((2 : ℝ) ^ (d + 1) * ((1 + ‖x‖)⁻¹ * ((1 + ‖x‖) ^ (d + 1))⁻¹)) := by
          rw [mul_inv, inv_inv, hpow_split, mul_inv]
      _ = (2 : ℝ) ^ (d + 1) * (((1 + ‖x‖) * (1 + ‖x‖)⁻¹) * ((1 + ‖x‖) ^ (d + 1))⁻¹) := by ring
      _ = (2 : ℝ) ^ (d + 1) * ((1 + ‖x‖) ^ (d + 1))⁻¹ := by
          rw [mul_inv_cancel₀ h1x_pos.ne', one_mul]
  have hφ_fderiv : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ φ x‖ ≤ (2 * (d : ℝ) * ((d : ℝ) + 1) + 1) * (1 + ‖x‖) ^ (0 : ℝ) := by
    intro x
    rw [Real.rpow_zero, mul_one]
    have hL_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ((L y : ℝ) : ℂ))
        (Complex.ofRealCLM.comp L) x :=
      (Complex.ofRealCLM.comp L).hasFDerivAt
    have hDinv_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (D y)⁻¹)
        (-(D x ^ 2)⁻¹ • fderiv ℝ D x) x := by
      have h1 := (hasFDerivAt_inv' (𝕜 := ℝ) (hD_ne x)).comp x (hD_hasFDeriv x)
      have hEq : -(D x ^ 2)⁻¹ • fderiv ℝ D x =
          (-ContinuousLinearMap.mulLeftRight ℝ ℂ (D x)⁻¹ (D x)⁻¹).comp (fderiv ℝ D x) := by
        ext v
        simp [sq, mul_comm, mul_assoc]
      rw [hEq, (hD_hasFDeriv x).fderiv]
      exact h1
    have hφ_has : HasFDerivAt φ
        (((L x : ℝ) : ℂ) • (-(D x ^ 2)⁻¹ • fderiv ℝ D x) +
          (D x)⁻¹ • (Complex.ofRealCLM.comp L)) x :=
      hL_fderiv.mul hDinv_fderiv
    rw [hφ_has.fderiv]
    have hD_norm : ‖D x‖ = S x ^ (d + 1) := by
      dsimp [D]
      rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (by linarith [hS_ge_one x]) _)]
    have hLx_le : |L x| ≤ S x := by
      have h1 : |L x| ≤ ‖x‖ := by
        simpa [L, pi, Real.norm_eq_abs] using PiLp.norm_apply_le x i₀
      rw [hS_eq]
      nlinarith [sq_nonneg (‖x‖ - 1)]
    have hS_pos : 0 < S x := by linarith [hS_ge_one x]
    have hterm1 : ‖((L x : ℝ) : ℂ) • (-(D x ^ 2)⁻¹ • fderiv ℝ D x)‖ ≤
        2 * (d : ℝ) * ((d : ℝ) + 1) := by
      rw [norm_smul, norm_smul, norm_neg, norm_inv, norm_pow, Complex.norm_real, hD_norm]
      have hS_deg : S x * S x ^ (d + 1) ≤ (S x ^ (d + 1)) ^ 2 := by
        calc S x * S x ^ (d + 1) = S x ^ (d + 2) := by rw [pow_succ']; ring
          _ ≤ S x ^ (2 * (d + 1)) := pow_le_pow_right₀ (hS_ge_one x) (by omega)
          _ = (S x ^ (d + 1)) ^ 2 := by rw [mul_comm, pow_mul]
      calc |L x| * (((S x ^ (d + 1)) ^ 2)⁻¹ * ‖fderiv ℝ D x‖)
          ≤ S x * (((S x ^ (d + 1)) ^ 2)⁻¹ *
              (2 * (d : ℝ) * ((d : ℝ) + 1) * S x ^ (d + 1))) := by
            gcongr; exact hD_fderiv_norm x
        _ = 2 * (d : ℝ) * ((d : ℝ) + 1) *
              ((S x * S x ^ (d + 1)) * ((S x ^ (d + 1)) ^ 2)⁻¹) := by ring
        _ ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) *
              ((S x ^ (d + 1)) ^ 2 * ((S x ^ (d + 1)) ^ 2)⁻¹) := by gcongr
        _ = 2 * (d : ℝ) * ((d : ℝ) + 1) := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hS_pos.ne')), mul_one]
    have hterm2 : ‖(D x)⁻¹ • (Complex.ofRealCLM.comp L)‖ ≤ 1 := by
      rw [norm_smul, norm_inv, hD_norm]
      have hofReal : ‖Complex.ofRealCLM‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
      have hcomp : ‖Complex.ofRealCLM.comp L‖ ≤ 1 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by simpa using mul_le_mul hofReal hL_norm (norm_nonneg L) zero_le_one)
      have hSinv : (S x ^ (d + 1))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (hS_ge_one x))
      calc (S x ^ (d + 1))⁻¹ * ‖Complex.ofRealCLM.comp L‖ ≤ 1 * 1 := by gcongr
        _ = 1 := mul_one 1
    calc ‖((L x : ℝ) : ℂ) • (-(D x ^ 2)⁻¹ • fderiv ℝ D x) +
            (D x)⁻¹ • (Complex.ofRealCLM.comp L)‖
        ≤ ‖((L x : ℝ) : ℂ) • (-(D x ^ 2)⁻¹ • fderiv ℝ D x)‖ +
            ‖(D x)⁻¹ • (Complex.ofRealCLM.comp L)‖ := norm_add_le _ _
      _ ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) + 1 := add_le_add hterm1 hterm2
  have hφ_int : Integrable φ volume := by
    refine ((integrable_rpow_neg_one_add_norm zero_lt_one).const_mul ((2 : ℝ) ^ (d + 1))).mono'
      hφ_diff.continuous.aestronglyMeasurable ?_
    filter_upwards with x
    exact hφ_decay x
  have hφ_odd : ∀ x : EuclideanSpace ℝ (Fin d), φ (-x) = -φ x := by
    intro x
    have hS_neg : S (-x) = S x := by
      rw [hS_eq, hS_eq, norm_neg]
    simp [φ, L, pi, D, hS_neg]
  have hφ_zero : ∫ x : EuclideanSpace ℝ (Fin d), φ x = 0 := by
    have hneg_eq : (∫ x : EuclideanSpace ℝ (Fin d), φ (-x)) =
        ∫ x : EuclideanSpace ℝ (Fin d), φ x := by
      have hsmul := Measure.integral_comp_smul
        (volume : Measure (EuclideanSpace ℝ (Fin d))) φ (-1 : ℝ)
      simpa only [neg_one_smul, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one,
        one_smul] using hsmul
    have hneg_val : (∫ x : EuclideanSpace ℝ (Fin d), φ (-x)) =
        -(∫ x : EuclideanSpace ℝ (Fin d), φ x) := by
      simp_rw [hφ_odd]
      exact integral_neg φ
    have h2 : (∫ x : EuclideanSpace ℝ (Fin d), φ x) +
        (∫ x : EuclideanSpace ℝ (Fin d), φ x) = 0 := by
      calc (∫ x : EuclideanSpace ℝ (Fin d), φ x) + (∫ x : EuclideanSpace ℝ (Fin d), φ x)
          = (∫ x : EuclideanSpace ℝ (Fin d), φ x) + (∫ x : EuclideanSpace ℝ (Fin d), φ (-x)) := by
            rw [hneg_eq]
        _ = (∫ x : EuclideanSpace ℝ (Fin d), φ x) + -(∫ x : EuclideanSpace ℝ (Fin d), φ x) := by
            rw [hneg_val]
        _ = 0 := add_neg_cancel _
    exact add_self_eq_zero.mp h2
  have hφ_nondeg : ∃ Q : DyadicCubeIdx d, ∃ x : EuclideanSpace ℝ (Fin d),
      vaguelet (fun _ ↦ φ) Q x ≠ 0 := by
    let Q₀ : DyadicCubeIdx d := (0, fun _ ↦ 0)
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
    refine ⟨Q₀, dyadicCenter Q₀ + e₀, ?_⟩
    simp only [vaguelet_def, dyadicSidelength_def, dyadicMeasure_def, Q₀, zpow_zero,
      one_pow, inv_one, one_smul, add_sub_cancel_left, Real.one_rpow, Complex.ofReal_one, one_mul]
    have hLe₀ : L e₀ = 1 := by
      simp [L, pi, e₀]
    have he₀_norm : ‖e₀‖ = 1 := by
      simp [e₀]
    have hSe₀ : S e₀ = 2 := by
      rw [hS_eq, he₀_norm]
      norm_num
    simp [φ, D, hLe₀, hSe₀]
  have hcondII : HasConditionII d φ := by
    rw [hasConditionII_iff]
    refine ⟨max ((2 : ℝ) ^ (d + 1)) (2 * (d : ℝ) * ((d : ℝ) + 1) + 1), by positivity,
      1, zero_lt_one, 1, zero_lt_one, ?_, ?_⟩
    · intro x
      exact (hφ_decay x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · intro x x'
      have hseg : ∀ z ∈ segment ℝ x' x,
          ‖fderiv ℝ φ z‖ ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) + 1 := fun z _ ↦ by
        simpa using hφ_fderiv z
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hφ_diff.differentiableAt) hseg (convex_segment x' x)
        (left_mem_segment ℝ x' x) (right_mem_segment ℝ x' x)
      rw [Real.rpow_one]
      calc ‖φ x - φ x'‖
          ≤ (2 * (d : ℝ) * ((d : ℝ) + 1) + 1) * ‖x - x'‖ := hmvt
        _ ≤ max ((2 : ℝ) ^ (d + 1)) (2 * (d : ℝ) * ((d : ℝ) + 1) + 1) * ‖x - x'‖ := by
            gcongr; exact le_max_right _ _
  have htfae := conditionI_tfae (d := d) (f := φ)
  refine ⟨φ, hφ_diff, hφ_zero, hφ_nondeg,
    (htfae.out 2 1).mp hcondII, hcondII, (htfae.out 2 3).mp hcondII, (htfae.out 2 4).mp hcondII,
    hφ_decay, hφ_fderiv⟩

end Papers.arxiv_2307_09525
