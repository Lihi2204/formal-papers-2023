module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Infinite order
   differential operators associated with superoscillations in the half-plane barrier",
   arXiv:2305.19715 (v1), https://arxiv.org/abs/2305.19715v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Papers.arxiv_2305_19715.GreenIntegral

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Continuity of the Infinite-Order Propagator, Wave Representation, and Erratum #1

This module formalizes Section 3 of `arXiv:2305.19715v1`:

* The explicit growth-rate-dependent bound constant `diffOpBoundConst`, its nonnegativity, and its
  joint continuity on $\mathbb{R} \times (0, \infty) \times \Omega$.
* Absolute convergence, $\mathcal{A}_1(\mathbb{C}^2)$ mapping, and sequential continuity of
  $U_{D,N}(t, \mathbf{x})$ (repaired `satz_U_continuity`).
* The representation $\Psi_{D,N}(t, \mathbf{x}; F) = (U_{D,N}(t, \mathbf{x}) F)(\mathbf{0})$ and
  uniform convergence on compact subsets of $(0, \infty) \times \Omega$
  (`cor_Continuous_dependency` (i) and (ii)).
* The Erratum #1 counterexample at $\mathbf{e}_2 = (0, 1)$: evaluation of $\Psi_N$ on
  $z \mapsto e^{\kappa z_2}$ and refutation of any $B$-independent bound constant $C(t, \mathbf{x})$
  in `Eq_U_continuity`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_19715

open scoped Real ENNReal Topology
open MeasureTheory Set Filter

/-! ### Operator Bound Constant `diffOpBoundConst` -/

/-- Explicit growth-rate-dependent bound constant
$8 \pi^2 e^{9 |\mathbf{x}|^2 / (2 t)} E_{1/2, 1/2}(4 e B \sqrt{t})^2$ appearing in the repaired
estimate for $U_{D,N}(t, \mathbf{x})$ on $\mathcal{A}_1(\mathbb{C}^2)$. -/
noncomputable def diffOpBoundConst (B t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  8 * Real.pi ^ 2 * Real.exp (9 * polarRadius x ^ 2 / (2 * t)) *
    (Real.mittagLeffler (1 / 2) (1 / 2) (4 * Real.exp 1 * B * Real.sqrt t)) ^ 2

/-- Definitional unfolding of `diffOpBoundConst`. -/
theorem diffOpBoundConst_def (B t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diffOpBoundConst B t x =
      8 * Real.pi ^ 2 * Real.exp (9 * polarRadius x ^ 2 / (2 * t)) *
        (Real.mittagLeffler (1 / 2) (1 / 2) (4 * Real.exp 1 * B * Real.sqrt t)) ^ 2 := by
  rw [diffOpBoundConst]

/-- `diffOpBoundConst` is always non-negative. -/
theorem diffOpBoundConst_nonneg (B t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ diffOpBoundConst B t x := by
  rw [diffOpBoundConst_def]; positivity

/-- Joint continuity of `(B, (t, x)) ↦ diffOpBoundConst B t x` on
`Set.univ ×ˢ (Ioi 0 ×ˢ halfPlaneOmega)`. -/
theorem continuousOn_diffOpBoundConst :
    ContinuousOn
      (fun p : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ diffOpBoundConst p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ (Ioi (0 : ℝ) ×ˢ halfPlaneOmega)) := by
  simp_rw [diffOpBoundConst_def]
  have ht : Continuous (fun p : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ p.2.1) :=
    continuous_fst.comp continuous_snd
  have hx : Continuous (fun p : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  have hml : Continuous (Real.mittagLeffler (1 / 2) (1 / 2)) :=
    (Real.contDiff_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2)).continuous
  refine (continuousOn_const.mul (ContinuousOn.rexp (ContinuousOn.div
    (continuous_const.mul ((continuous_polarRadius.comp hx).pow 2)).continuousOn
    (continuous_const.mul ht).continuousOn
    fun p hp ↦ show 2 * p.2.1 ≠ 0 from by linarith [mem_Ioi.mp hp.2.1]))).mul ?_
  exact ((hml.comp ((continuous_const.mul continuous_fst).mul
    (Real.continuous_sqrt.comp ht))).pow 2).continuousOn

/-- Continuity of `(t, x) ↦ diffOpBoundConst B t x` on `Ioi 0 ×ˢ halfPlaneOmega` for fixed `B`. -/
theorem continuousOn_diffOpBoundConst_tx (B : ℝ) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ diffOpBoundConst B p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ halfPlaneOmega) := by
  simp_rw [diffOpBoundConst_def]
  have hml : Continuous (Real.mittagLeffler (1 / 2) (1 / 2)) :=
    (Real.contDiff_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2)).continuous
  refine (continuousOn_const.mul (ContinuousOn.rexp (ContinuousOn.div
    (continuous_const.mul ((continuous_polarRadius.comp continuous_snd).pow 2)).continuousOn
    (continuous_const.mul continuous_fst).continuousOn
    fun p hp ↦ show 2 * p.1 ≠ 0 from by linarith [mem_Ioi.mp hp.1]))).mul ?_
  exact ((hml.comp (continuous_const.mul (Real.continuous_sqrt.comp continuous_fst))).pow
    2).continuousOn

/-! ### Series Convergence, Bounds, and Linearity of `diffOp` -/

/-- Partial derivatives `partialDeriv2D n₁ n₂ F` preserve entireness (`Differentiable ℂ`). -/
theorem differentiable_partialDeriv2D (n₁ n₂ : ℕ) {F : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hF : Differentiable ℂ F) : Differentiable ℂ (partialDeriv2D n₁ n₂ F) := by
  let e : (Fin 2 → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm
  let eInv : EuclideanSpace ℂ (Fin 2) →L[ℂ] (Fin 2 → ℂ) := EuclideanSpace.equiv (Fin 2) ℂ
  have hcoord : Differentiable ℂ (toCoordFun F) := by
    rw [toCoordFun_def]; exact hF.comp e.differentiable
  rw [show partialDeriv2D n₁ n₂ F = (Complex.multiPartialDeriv ![n₁, n₂] (toCoordFun F)) ∘ eInv
    from funext fun z ↦ partialDeriv2D_def n₁ n₂ F z]
  exact (Complex.differentiable_multiPartialDeriv ![n₁, n₂] hcoord).comp eInv.differentiable

private noncomputable def diffOpMaj (B t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (A : ℝ)
    (p : ℕ × ℕ) : ℝ :=
  8 * Real.pi ^ 2 * Real.exp (9 * polarRadius x ^ 2 / (2 * t)) * A *
    (((4 * Real.exp 1 * B * Real.sqrt t) ^ p.1 / Real.Gamma (((p.1 + 1 : ℕ) : ℝ) / 2)) *
      ((4 * Real.exp 1 * B * Real.sqrt t) ^ p.2 / Real.Gamma (((p.2 + 1 : ℕ) : ℝ) / 2)))

private lemma gamma_half_succ_ne_zero (n : ℕ) :
    Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
  (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))).ne'

private lemma pow_16t_eq {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (16 * t) ^ (((m + 2 : ℕ) : ℝ) / 2) = (16 * t) * (4 * Real.sqrt t) ^ m := by
  have hs : 16 * t = (4 * Real.sqrt t) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.le]; norm_num
  conv_lhs =>
    rw [hs, ← Real.rpow_two (4 * Real.sqrt t), ← Real.rpow_mul (by positivity),
      show (2 : ℝ) * (((m + 2 : ℕ) : ℝ) / 2) = ((m + 2 : ℕ) : ℝ) by ring,
      Real.rpow_natCast, pow_add, mul_comm, ← hs]

private lemma diffOpMaj_summable_and_tsum {B t : ℝ} (hB : 0 < B) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 2)) (A : ℝ) :
    Summable (diffOpMaj B t x A) ∧
      ∑' p : ℕ × ℕ, diffOpMaj B t x A p = A * diffOpBoundConst B t x := by
  let w : ℝ := 4 * Real.exp 1 * B * Real.sqrt t
  let f : ℕ → ℝ := fun n ↦ w ^ n / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2)
  have hf_hasSum : HasSum f (Real.mittagLeffler (1 / 2) (1 / 2) w) :=
    (Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2) w).congr_fun
      fun n ↦ by dsimp only [f]; rw [div_eq_mul_inv]; congr 2; push_cast; ring
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ div_nonneg (pow_nonneg (by positivity) n)
    (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))).le
  have hf_norm : Summable (fun n ↦ ‖f n‖) :=
    hf_hasSum.summable.congr fun n ↦ (Real.norm_of_nonneg (hf_nn n)).symm
  let c : ℝ := 8 * Real.pi ^ 2 * Real.exp (9 * polarRadius x ^ 2 / (2 * t)) * A
  refine ⟨(hf_hasSum.summable.mul_of_nonneg hf_hasSum.summable hf_nn hf_nn).mul_left c, ?_⟩
  change ∑' p : ℕ × ℕ, c * (f p.1 * f p.2) = A * diffOpBoundConst B t x
  rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hf_norm hf_norm, hf_hasSum.tsum_eq, ← sq,
    diffOpBoundConst_def]; dsimp only [c, w]; ring

private lemma coeff_bound_mul_deriv_le {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 2)) (A B : ℝ) (n₁ n₂ : ℕ) :
    (Real.pi ^ 2 / (2 * t * Real.Gamma (((n₁ + 1 : ℕ) : ℝ) / 2) *
        Real.Gamma (((n₂ + 1 : ℕ) : ℝ) / 2)) *
      (16 * t) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) *
      Real.exp (9 * polarRadius x ^ 2 / (2 * t))) * (A * (Real.exp 1 * B) ^ (n₁ + n₂)) =
    diffOpMaj B t x A (n₁, n₂) := by
  rw [pow_16t_eq ht (n₁ + n₂)]; dsimp only [diffOpMaj]
  field_simp [ht.ne', gamma_half_succ_ne_zero n₁, gamma_half_succ_ne_zero n₂]
  simp only [pow_add, mul_pow]; ring

private lemma norm_diffOp_term_le (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : Differentiable ℂ F)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hbound : ∀ w, ‖F w‖ ≤ A * Real.exp (B * ‖w‖))
    (p : ℕ × ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    ‖diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 F z‖ ≤
      diffOpMaj B t x A p * Real.exp (B * ‖z‖) := by
  rw [norm_mul]
  refine (mul_le_mul (norm_diffCoeff_le bc ht hx p.1 p.2)
    (norm_partialDeriv2D_le hF hA hB hbound p.1 p.2 z)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← mul_assoc, coeff_bound_mul_deriv_le ht x A B p.1 p.2]

/-- Absolute summability of the series defining `diffOp bc t x F z`. -/
theorem summable_norm_diffOp_term (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : Differentiable ℂ F)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hbound : ∀ w, ‖F w‖ ≤ A * Real.exp (B * ‖w‖))
    (z : EuclideanSpace ℂ (Fin 2)) :
    Summable (fun p : ℕ × ℕ ↦ ‖diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 F z‖) :=
  ((diffOpMaj_summable_and_tsum hB ht x A).1.mul_right (Real.exp (B * ‖z‖))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun p ↦ norm_diffOp_term_le bc ht hx hF hA hB hbound p z

/-- Absolute summability of `diffOp bc t x F z` for any $F \in \mathcal{A}_1(\mathbb{C}^2)$. -/
theorem IsExpTypeA1.summable_norm_diffOp_term (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F)
    (z : EuclideanSpace ℂ (Fin 2)) :
    Summable (fun p : ℕ × ℕ ↦ ‖diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 F z‖) := by
  obtain ⟨A, hA, B, hB, hbound⟩ := hF.exists_pos_bound
  exact Papers.arxiv_2305_19715.summable_norm_diffOp_term bc ht hx hF.differentiable
    hA hB hbound z

/-- Quantitative pointwise growth bound for `diffOp bc t x F z` (`Eq_U_continuity`, repaired). -/
theorem norm_diffOp_le_of_bound (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : Differentiable ℂ F)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hbound : ∀ w, ‖F w‖ ≤ A * Real.exp (B * ‖w‖))
    (z : EuclideanSpace ℂ (Fin 2)) :
    ‖diffOp bc t x F z‖ ≤ A * diffOpBoundConst B t x * Real.exp (B * ‖z‖) := by
  obtain ⟨hmaj_sum, hmaj_tsum⟩ := diffOpMaj_summable_and_tsum hB ht x A
  have hnorm_sum := summable_norm_diffOp_term bc ht hx hF hA hB hbound z
  rw [diffOp_def]
  calc ‖∑' p : ℕ × ℕ, diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 F z‖
      ≤ ∑' p : ℕ × ℕ, ‖diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 F z‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' p : ℕ × ℕ, diffOpMaj B t x A p * Real.exp (B * ‖z‖) :=
        hnorm_sum.tsum_le_tsum (fun p ↦ norm_diffOp_term_le bc ht hx hF hA hB hbound p z)
          (hmaj_sum.mul_right _)
    _ = A * diffOpBoundConst B t x * Real.exp (B * ‖z‖) := by rw [tsum_mul_right, hmaj_tsum]

/-- Additivity of `diffOp bc t x` on $\mathcal{A}_1(\mathbb{C}^2)$. -/
theorem diffOp_add (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F G : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F) (hG : IsExpTypeA1 G)
    (z : EuclideanSpace ℂ (Fin 2)) :
    diffOp bc t x (F + G) z = diffOp bc t x F z + diffOp bc t x G z := by
  simp only [diffOp_def]
  rw [show (fun p : ℕ × ℕ ↦ diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 (F + G) z) =
      fun p : ℕ × ℕ ↦ diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 F z +
        diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 G z from
    funext fun p ↦ by rw [partialDeriv2D_add p.1 p.2 hF.differentiable hG.differentiable z,
      mul_add]]
  exact (hF.summable_norm_diffOp_term bc ht hx z).of_norm.tsum_add
    (hG.summable_norm_diffOp_term bc ht hx z).of_norm

/-- Subtraction compatibility of `diffOp bc t x` on $\mathcal{A}_1(\mathbb{C}^2)$. -/
theorem diffOp_sub (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F G : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F) (hG : IsExpTypeA1 G)
    (z : EuclideanSpace ℂ (Fin 2)) :
    diffOp bc t x (F - G) z = diffOp bc t x F z - diffOp bc t x G z := by
  simp only [diffOp_def]
  rw [show (fun p : ℕ × ℕ ↦ diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 (F - G) z) =
      fun p : ℕ × ℕ ↦ diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 F z -
        diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 G z from
    funext fun p ↦ by rw [partialDeriv2D_sub p.1 p.2 hF.differentiable hG.differentiable z,
      mul_sub]]
  exact (hF.summable_norm_diffOp_term bc ht hx z).of_norm.tsum_sub
    (hG.summable_norm_diffOp_term bc ht hx z).of_norm

/-- Scalar homogeneity of `diffOp bc t x`. -/
theorem diffOp_smul (bc : BoundaryCond) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (F : EuclideanSpace ℂ (Fin 2) → ℂ) (z : EuclideanSpace ℂ (Fin 2)) :
    diffOp bc t x (c • F) z = c * diffOp bc t x F z := by
  simp only [diffOp_def]
  rw [show (fun p : ℕ × ℕ ↦ diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 (c • F) z) =
      fun p : ℕ × ℕ ↦ c * (diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 F z) from
    funext fun p ↦ by rw [partialDeriv2D_smul p.1 p.2 c F z]; ring, tsum_mul_left]

/-! ### Repaired Continuity Theorem `satz_U_continuity` -/

/-- `diffOp bc t x F` is entire on $\mathbb{C}^2$ whenever $t > 0$, $\mathbf{x} \in \Omega$, and
$F \in \mathcal{A}_1(\mathbb{C}^2)$. -/
theorem differentiable_diffOp (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F) :
    Differentiable ℂ (diffOp bc t x F) := by
  obtain ⟨A, hA, B, hB, hbound⟩ := hF.exists_pos_bound
  have hmaj := (diffOpMaj_summable_and_tsum hB ht x A).1
  intro z₀
  let f : ℕ × ℕ → EuclideanSpace ℂ (Fin 2) → ℂ :=
    fun p z ↦ diffCoeff bc t x p.1 p.2 * partialDeriv2D p.1 p.2 F z
  have hfu : ∀ p : ℕ × ℕ, ∀ z ∈ Metric.ball z₀ 1,
      ‖f p z‖ ≤ diffOpMaj B t x A p * Real.exp (B * (‖z₀‖ + 1)) := by
    intro p z hz
    have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      linarith [norm_add_le (z - z₀) z₀, show ‖(z - z₀) + z₀‖ = ‖z‖ from by rw [sub_add_cancel]]
    have hle := norm_diffOp_term_le bc ht hx hF.differentiable hA hB hbound p z
    refine hle.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz_norm hB.le))
      (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hle) (Real.exp_pos _)))
  have htend : TendstoUniformlyOn (fun s : Finset (ℕ × ℕ) ↦ fun z ↦ ∑ p ∈ s, f p z)
      (diffOp bc t x F) atTop (Metric.ball z₀ 1) :=
    (tendstoUniformlyOn_tsum (hmaj.mul_right _) hfu).congr_right fun z _ ↦
      (diffOp_def bc t x F z).symm
  exact (htend.differentiableOn (Eventually.of_forall fun s ↦ (Differentiable.fun_sum fun p _ ↦
      (differentiable_partialDeriv2D p.1 p.2 hF.differentiable).const_mul _).differentiableOn)
    Metric.isOpen_ball).differentiableAt (Metric.ball_mem_nhds z₀ zero_lt_one)

/-- `diffOp bc t x` maps $\mathcal{A}_1(\mathbb{C}^2)$ into $\mathcal{A}_1(\mathbb{C}^2)$
(repaired `satz_U_continuity`, part 1). -/
theorem isExpTypeA1_diffOp (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F) :
    IsExpTypeA1 (diffOp bc t x F) := by
  obtain ⟨A, hA, B, hB, hbound⟩ := hF.exists_pos_bound
  rw [isExpTypeA1_def]
  exact ⟨differentiable_diffOp bc ht hx hF,
    A * diffOpBoundConst B t x, mul_nonneg hA (diffOpBoundConst_nonneg B t x), B, hB.le,
    norm_diffOp_le_of_bound bc ht hx hF.differentiable hA hB hbound⟩

/-- Sequential continuity of `diffOp bc t x` on $\mathcal{A}_1(\mathbb{C}^2)$ (repaired
`satz_U_continuity`, part 2). -/
theorem a1Tendsto_diffOp (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ} {F₀ : EuclideanSpace ℂ (Fin 2) → ℂ}
    (h : A1Tendsto F F₀) :
    A1Tendsto (fun n ↦ diffOp bc t x (F n)) (diffOp bc t x F₀) := by
  rw [a1Tendsto_iff_exists_seq_bound] at h ⊢
  obtain ⟨hFn, hF₀, B, hB, A, hAnn, hAtend, hbound⟩ := h
  refine ⟨fun n ↦ isExpTypeA1_diffOp bc ht hx (hFn n), isExpTypeA1_diffOp bc ht hx hF₀,
    B, hB, fun n ↦ A n * diffOpBoundConst B t x,
    fun n ↦ mul_nonneg (hAnn n) (diffOpBoundConst_nonneg B t x),
    by simpa using hAtend.mul_const (diffOpBoundConst B t x), ?_⟩
  filter_upwards [hbound] with n hbn z
  rw [← diffOp_sub bc ht hx (hFn n) hF₀ z]
  exact norm_diffOp_le_of_bound bc ht hx (isExpTypeA1_sub (hFn n) hF₀).differentiable
    (hAnn n) hB hbn z

/-! ### Continuous Dependency of the Wave Function (`cor_Continuous_dependency`) -/

private lemma volume_restrict_polarDomain :
    (volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (-Real.pi / 2) (3 * Real.pi / 2))) = volume.restrict polarDomain := by
  rw [polarDomain_def, Measure.volume_eq_prod, Measure.prod_restrict]

private lemma integrableOn_polarDomain_pow_exp_neg {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ k * Real.exp (-c * p.1 ^ 2)) polarDomain := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hg₁ : Integrable (fun ρ : ℝ ↦ ρ ^ k * Real.exp (-c * ρ ^ 2))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (integrable_rpow_mul_exp_neg_mul_sq hc hk).integrableOn.congr_fun
      (fun ρ _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi
  have hg₂ : Integrable (fun _ : ℝ ↦ (1 : ℝ))
      (volume.restrict (Ioo (-Real.pi / 2) (3 * Real.pi / 2))) :=
    (continuous_const.integrableOn_Icc (a := -Real.pi / 2)
      (b := 3 * Real.pi / 2)).mono_set Ioo_subset_Icc_self
  rw [IntegrableOn, ← volume_restrict_polarDomain]
  simpa only [mul_one] using hg₁.mul_prod hg₂

private lemma setIntegral_polarDomain_pow_exp_neg {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (∫ p in polarDomain, p.1 ^ (k + 1) * Real.exp (-(1 / (8 * t)) * p.1 ^ 2)) =
      2 * Real.pi * ((1 / 2) * (8 * t) ^ (((k + 2 : ℕ) : ℝ) / 2) *
        Real.Gamma (((k + 2 : ℕ) : ℝ) / 2)) := by
  have hprod := MeasureTheory.integral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioo (-Real.pi / 2) (3 * Real.pi / 2)))
    (fun ρ : ℝ ↦ ρ ^ (k + 1) * Real.exp (-(1 / (8 * t)) * ρ ^ 2)) (fun _ : ℝ ↦ (1 : ℝ))
  simp only [mul_one] at hprod
  rw [← volume_restrict_polarDomain, hprod, show (∫ _ in Ioo (-Real.pi / 2) (3 * Real.pi / 2),
      (1 : ℝ)) = 2 * Real.pi by
    rw [setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]; ring]
  have hpow_eq : EqOn (fun ρ ↦ ρ ^ (k + 1) * Real.exp (-(1 / (8 * t)) * ρ ^ 2))
      (fun ρ ↦ ρ ^ ((k + 1 : ℕ) : ℝ) * Real.exp (-(1 / (8 * t)) * ρ ^ (2 : ℝ))) (Ioi 0) :=
    fun ρ _ ↦ by dsimp only; rw [Real.rpow_natCast, Real.rpow_two]
  have hq_gt : (-1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
  have hval := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((k + 1 : ℕ) : ℝ))
    (b := 1 / (8 * t)) (by norm_num) hq_gt (by positivity)
  rw [show ((k + 1 : ℕ) : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) by push_cast; ring,
    show (1 / (8 * t)) ^ (-((k + 2 : ℕ) : ℝ) / 2) = (8 * t) ^ (((k + 2 : ℕ) : ℝ) / 2) by
      rw [show -((k + 2 : ℕ) : ℝ) / 2 = -(((k + 2 : ℕ) : ℝ) / 2) by ring,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), one_div, inv_inv]] at hval
  rw [setIntegral_congr_fun measurableSet_Ioi hpow_eq, hval]; ring

private lemma setIntegral_polarDomain_iterated {f : ℝ × ℝ → ℂ} (hf : IntegrableOn f polarDomain) :
    (∫ ρ in Ioi (0 : ℝ), ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2), f (ρ, θ)) =
      ∫ q in polarDomain, f q := by
  rw [polarDomain_def, Measure.volume_eq_prod] at hf ⊢
  rw [setIntegral_prod _ hf]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]

private lemma norm_diffCoeffIntegrand_le (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega) (n₁ n₂ : ℕ)
    {q : ℝ × ℝ} (hq1 : 0 < q.1) :
    ‖greenFunRad t x ((q.1 : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) q.2 bc *
        (Real.cos q.2 : ℂ) ^ n₁ * (Real.sin q.2 : ℂ) ^ n₂ * ((q.1 : ℂ) ^ (n₁ + n₂ + 1))‖ ≤
      (1 / (2 * Real.pi * t) * Real.exp (9 * polarRadius x ^ 2 / (2 * t))) *
        (q.1 ^ (n₁ + n₂ + 1) * Real.exp (-(1 / (8 * t)) * q.1 ^ 2)) := by
  have hα : Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hG := norm_greenFunRad_rotated_le ht hx hα hq1 q.2 bc
  rw [show Real.sin (2 * (Real.pi / 4)) = 1 by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two], mul_one] at hG
  let r : ℝ := polarRadius x
  have hexp_sq : -(q.1 ^ 2) / (4 * t) + 3 * r * q.1 / (2 * t) ≤
      -(1 / (8 * t)) * q.1 ^ 2 + 9 * r ^ 2 / (2 * t) := by
    have hsq : 0 ≤ (q.1 - 6 * r) ^ 2 / (8 * t) := by positivity
    linarith [show (-(1 / (8 * t)) * q.1 ^ 2 + 9 * r ^ 2 / (2 * t)) -
        (-(q.1 ^ 2) / (4 * t) + 3 * r * q.1 / (2 * t)) = (q.1 - 6 * r) ^ 2 / (8 * t) by
      field_simp [ht.ne']; ring]
  have hcos : ‖(Real.cos q.2 : ℂ) ^ n₁‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _)
      (Real.abs_cos_le_one q.2)
  have hsinq : ‖(Real.sin q.2 : ℂ) ^ n₂‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _)
      (Real.abs_sin_le_one q.2)
  rw [norm_mul, norm_mul, norm_mul, show ‖(q.1 : ℂ) ^ (n₁ + n₂ + 1)‖ = q.1 ^ (n₁ + n₂ + 1) by
    rw [norm_pow, Complex.norm_of_nonneg hq1.le]]
  calc ‖greenFunRad t x ((q.1 : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) q.2 bc‖ *
        ‖(Real.cos q.2 : ℂ) ^ n₁‖ * ‖(Real.sin q.2 : ℂ) ^ n₂‖ * q.1 ^ (n₁ + n₂ + 1)
      ≤ ‖greenFunRad t x ((q.1 : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) q.2 bc‖ *
          1 * 1 * q.1 ^ (n₁ + n₂ + 1) := by gcongr
    _ ≤ (1 / (2 * Real.pi * t) * Real.exp (9 * r ^ 2 / (2 * t)) *
          Real.exp (-(1 / (8 * t)) * q.1 ^ 2)) * q.1 ^ (n₁ + n₂ + 1) := by
        rw [mul_one, mul_one]
        exact mul_le_mul_of_nonneg_right (hG.trans ((mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr hexp_sq) (by positivity)).trans_eq
          (by rw [Real.exp_add]; ring))) (by positivity)
    _ = _ := by ring

private lemma integrableOn_diffCoeffIntegrand (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega) (n₁ n₂ : ℕ) :
    IntegrableOn
      (fun q : ℝ × ℝ ↦
        greenFunRad t x ((q.1 : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) q.2 bc *
          (Real.cos q.2 : ℂ) ^ n₁ * (Real.sin q.2 : ℂ) ^ n₂ * ((q.1 : ℂ) ^ (n₁ + n₂ + 1)))
      polarDomain := by
  have hα : Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hdom := (integrableOn_polarDomain_pow_exp_neg (by positivity : 0 < 1 / (8 * t))
    (n₁ + n₂ + 1)).const_mul (1 / (2 * Real.pi * t) * Real.exp (9 * polarRadius x ^ 2 / (2 * t)))
  have hcont_G : ContinuousOn (fun q : ℝ × ℝ ↦
        greenFunRad t x ((q.1 : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) q.2 bc)
      polarDomain :=
    (continuousOn_greenFunRad_rotated_polar ht hx hα bc).comp continuousOn_id
      fun q hq ↦ ⟨(mem_polarDomain_iff.mp hq).1, mem_univ _⟩
  have hcont := ((hcont_G.mul (by fun_prop : Continuous fun q : ℝ × ℝ ↦
      (Real.cos q.2 : ℂ) ^ n₁).continuousOn).mul
    (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (Real.sin q.2 : ℂ) ^ n₂).continuousOn).mul
    (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (n₁ + n₂ + 1)).continuousOn
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_polarDomain) ?_
  filter_upwards [ae_restrict_mem measurableSet_polarDomain] with q hq
  exact norm_diffCoeffIntegrand_le bc ht hx n₁ n₂ (mem_polarDomain_iff.mp hq).1

/-- Wave function representation (`cor_Continuous_dependency` (i)):
$\Psi_{D,N}(t, \mathbf{x}; F) = (U_{D,N}(t, \mathbf{x}) F)(\mathbf{0})$ for all $t > 0$,
$\mathbf{x} \in \Omega$, and $F \in \mathcal{A}_1(\mathbb{C}^2)$. -/
theorem psiWave_eq_diffOp_zero (bc : BoundaryCond) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega)
    {F : EuclideanSpace ℂ (Fin 2) → ℂ} (hF : IsExpTypeA1 F) :
    psiWave bc t x F = diffOp bc t x F 0 := by
  let α : ℝ := Real.pi / 4
  have hα : α ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by dsimp [α]; positivity, by dsimp [α]; linarith [Real.pi_pos]⟩
  let rot : ℂ := Complex.exp (Complex.I * (α : ℂ))
  rw [psiWave_eq_fresnel bc ht hx hF hα,
    setIntegral_polarDomain_iterated (integrableOn_psiFresnel_rotated bc ht hx hF hα),
    ← integral_const_mul]
  let e : ℕ × ℕ ≃ (Fin 2 → ℕ) :=
    ⟨fun p ↦ ![p.1, p.2], fun β ↦ (β 0, β 1), fun ⟨_, _⟩ ↦ rfl,
      fun β ↦ by ext i; fin_cases i <;> rfl⟩
  have hd_coord : Differentiable ℂ (toCoordFun F) := by
    rw [toCoordFun_def]
    exact hF.differentiable.comp (EuclideanSpace.equiv (Fin 2) ℂ).symm.differentiable
  let coeff (p : ℕ × ℕ) : ℂ :=
    Complex.exp (((p.1 + p.2 + 2 : ℕ) : ℂ) * Complex.I * (α : ℂ)) /
        ((p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * partialDeriv2D p.1 p.2 F 0
  let slice (p : ℕ × ℕ) (q : ℝ × ℝ) : ℂ :=
    greenFunRad t x ((q.1 : ℂ) * rot) q.2 bc *
      (Real.cos q.2 : ℂ) ^ p.1 * (Real.sin q.2 : ℂ) ^ p.2 * ((q.1 : ℂ) ^ (p.1 + p.2 + 1))
  let term (p : ℕ × ℕ) (q : ℝ × ℝ) : ℂ := coeff p * slice p q
  have hhasSum_pt : ∀ q : ℝ × ℝ, HasSum (fun p : ℕ × ℕ ↦ term p q)
      (Complex.exp (2 * Complex.I * (α : ℂ)) * (greenFunRad t x ((q.1 : ℂ) * rot) q.2 bc *
        F (cPolarPoint ((q.1 : ℂ) * rot) q.2) * (q.1 : ℂ))) := by
    intro q
    let w := cPolarPoint ((q.1 : ℂ) * rot) q.2
    have hF_series := Complex.hasSum_multiPartialDeriv_zero hd_coord
      (EuclideanSpace.equiv (Fin 2) ℂ w)
    rw [toCoordFun_apply, (EuclideanSpace.equiv (Fin 2) ℂ).symm_apply_apply w] at hF_series
    have hpair : HasSum (fun p : ℕ × ℕ ↦
        (partialDeriv2D p.1 p.2 F 0 / ((p.1.factorial : ℂ) * (p.2.factorial : ℂ))) *
          (w 0 ^ p.1 * w 1 ^ p.2)) (F w) := by
      refine (e.hasSum_iff.mpr hF_series).congr_fun fun p ↦ ?_
      dsimp only [Function.comp_def]
      rw [← show Complex.multiPartialDeriv (e p) (toCoordFun F) 0 = partialDeriv2D p.1 p.2 F 0
          from by rw [partialDeriv2D_def]; rfl,
        show (∏ j : Fin 2, (e p j).factorial : ℂ) = (p.1.factorial : ℂ) * (p.2.factorial : ℂ)
          from by simp [e, Fin.prod_univ_two],
        show (∏ j : Fin 2, (EuclideanSpace.equiv (Fin 2) ℂ w j) ^ e p j) =
          w 0 ^ p.1 * w 1 ^ p.2 from by simp [e, Fin.prod_univ_two]]
    have hmul := hpair.mul_left
      (Complex.exp (2 * Complex.I * (α : ℂ)) * greenFunRad t x ((q.1 : ℂ) * rot) q.2 bc * (q.1 : ℂ))
    rw [show Complex.exp (2 * Complex.I * (α : ℂ)) * greenFunRad t x ((q.1 : ℂ) * rot) q.2 bc *
          (q.1 : ℂ) * F w =
        Complex.exp (2 * Complex.I * (α : ℂ)) * (greenFunRad t x ((q.1 : ℂ) * rot) q.2 bc *
          F (cPolarPoint ((q.1 : ℂ) * rot) q.2) * (q.1 : ℂ)) by dsimp only [w]; ring] at hmul
    refine hmul.congr_fun fun p ↦ ?_
    have hw01 : w 0 ^ p.1 * w 1 ^ p.2 = (q.1 : ℂ) ^ (p.1 + p.2) * (rot ^ p.1 * rot ^ p.2) *
        (Real.cos q.2 : ℂ) ^ p.1 * (Real.sin q.2 : ℂ) ^ p.2 := by
      dsimp only [w]; simp only [cPolarPoint_apply_zero, cPolarPoint_apply_one, mul_pow]
      rw [pow_add]; ring
    have hexp_rot : Complex.exp (2 * Complex.I * (α : ℂ)) * (rot ^ p.1 * rot ^ p.2) =
        Complex.exp (((p.1 + p.2 + 2 : ℕ) : ℂ) * Complex.I * (α : ℂ)) := by
      dsimp only [rot]; rw [← pow_add, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp only [term, coeff, slice]
    rw [hw01, ← hexp_rot, pow_succ (q.1 : ℂ) (p.1 + p.2)]; ring
  obtain ⟨A, hA, B, hB, hbound⟩ := hF.exists_pos_bound
  have hnorm_le_maj : ∀ p : ℕ × ℕ, ∫ q in polarDomain, ‖term p q‖ ≤ diffOpMaj B t x A p := by
    intro p
    let C₀ : ℝ := ‖coeff p‖ * (1 / (2 * Real.pi * t) * Real.exp (9 * polarRadius x ^ 2 / (2 * t)))
    have hmono : ∫ q in polarDomain, ‖term p q‖ ≤
        ∫ q in polarDomain, C₀ * (q.1 ^ (p.1 + p.2 + 1) * Real.exp (-(1 / (8 * t)) * q.1 ^ 2)) := by
      refine setIntegral_mono_of_nonneg (fun _ _ ↦ norm_nonneg _) (fun q hq ↦ ?_)
        ((integrableOn_polarDomain_pow_exp_neg (by positivity : 0 < 1 / (8 * t))
          (p.1 + p.2 + 1)).const_mul C₀)
      dsimp only [term, C₀]; rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (norm_diffCoeffIntegrand_le bc ht hx p.1 p.2 (mem_polarDomain_iff.mp hq).1) (norm_nonneg _)
    have hcoeff_norm : ‖coeff p‖ =
        ‖partialDeriv2D p.1 p.2 F 0‖ / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) := by
      have hexp_norm : ‖Complex.exp (((p.1 + p.2 + 2 : ℕ) : ℂ) * Complex.I * (α : ℂ))‖ = 1 := by
        rw [show (((p.1 + p.2 + 2 : ℕ) : ℂ) * Complex.I * (α : ℂ)) =
            (((((p.1 + p.2 + 2 : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      dsimp only [coeff]
      rw [norm_mul, norm_div, hexp_norm, norm_mul, Complex.norm_natCast, Complex.norm_natCast]; ring
    have heval : (∫ q in polarDomain,
          C₀ * (q.1 ^ (p.1 + p.2 + 1) * Real.exp (-(1 / (8 * t)) * q.1 ^ 2))) =
        (Real.Gamma (((p.1 + p.2 + 2 : ℕ) : ℝ) / 2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) *
          ((1 / (2 * t)) * (8 * t) ^ (((p.1 + p.2 + 2 : ℕ) : ℝ) / 2) *
            Real.exp (9 * polarRadius x ^ 2 / (2 * t)))) * ‖partialDeriv2D p.1 p.2 F 0‖ := by
      rw [integral_const_mul, setIntegral_polarDomain_pow_exp_neg ht (p.1 + p.2)]
      dsimp only [C₀]; rw [hcoeff_norm]; field_simp [Real.pi_ne_zero, ht.ne']
    have hcoeff_bd :
        Real.Gamma (((p.1 + p.2 + 2 : ℕ) : ℝ) / 2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) *
          ((1 / (2 * t)) * (8 * t) ^ (((p.1 + p.2 + 2 : ℕ) : ℝ) / 2) *
            Real.exp (9 * polarRadius x ^ 2 / (2 * t))) ≤
        Real.pi ^ 2 / (2 * t * Real.Gamma (((p.1 + 1 : ℕ) : ℝ) / 2) *
            Real.Gamma (((p.2 + 1 : ℕ) : ℝ) / 2)) *
          (16 * t) ^ (((p.1 + p.2 + 2 : ℕ) : ℝ) / 2) *
          Real.exp (9 * polarRadius x ^ 2 / (2 * t)) := by
      calc _ ≤ (Real.pi ^ 2 * (2 : ℝ) ^ (((p.1 + p.2 + 2 : ℕ) : ℝ) / 2) /
              (Real.Gamma (((p.1 + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((p.2 + 1 : ℕ) : ℝ) / 2))) *
            ((1 / (2 * t)) * (8 * t) ^ (((p.1 + p.2 + 2 : ℕ) : ℝ) / 2) *
              Real.exp (9 * polarRadius x ^ 2 / (2 * t))) :=
            mul_le_mul_of_nonneg_right (gamma_half_add_div_factorial_le p.1 p.2) (by positivity)
        _ = Real.pi ^ 2 / (2 * t * Real.Gamma (((p.1 + 1 : ℕ) : ℝ) / 2) *
              Real.Gamma (((p.2 + 1 : ℕ) : ℝ) / 2)) *
            ((2 : ℝ) ^ (((p.1 + p.2 + 2 : ℕ) : ℝ) / 2) *
              (8 * t) ^ (((p.1 + p.2 + 2 : ℕ) : ℝ) / 2)) *
            Real.exp (9 * polarRadius x ^ 2 / (2 * t)) := by
            field_simp [ht.ne', gamma_half_succ_ne_zero p.1, gamma_half_succ_ne_zero p.2]
        _ = _ := by
            rw [← Real.mul_rpow (by norm_num) (by positivity),
              show (2 : ℝ) * (8 * t) = 16 * t by ring]
    exact (hmono.trans heval.le).trans ((mul_le_mul hcoeff_bd (by
      simpa only [norm_zero, mul_zero, Real.exp_zero, mul_one] using
        norm_partialDeriv2D_le hF.differentiable hA hB hbound p.1 p.2 0) (by positivity)
      (by positivity)).trans_eq (coeff_bound_mul_deriv_le ht x A B p.1 p.2))
  rw [show (∫ q in polarDomain, Complex.exp (2 * Complex.I * (α : ℂ)) *
          (greenFunRad t x ((q.1 : ℂ) * rot) q.2 bc *
            F (cPolarPoint ((q.1 : ℂ) * rot) q.2) * (q.1 : ℂ))) =
        ∫ q in polarDomain, ∑' p : ℕ × ℕ, term p q from
      setIntegral_congr_fun measurableSet_polarDomain fun q _ ↦ (hhasSum_pt q).tsum_eq.symm,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun p ↦ (integrableOn_diffCoeffIntegrand bc ht hx p.1 p.2).const_mul (coeff p))
      ((diffOpMaj_summable_and_tsum hB ht x A).1.of_nonneg_of_le
        (fun p ↦ setIntegral_nonneg measurableSet_polarDomain fun _ _ ↦ norm_nonneg _)
        hnorm_le_maj), diffOp_def]
  refine tsum_congr fun p ↦ ?_
  dsimp only [term, coeff]
  rw [integral_const_mul, ← setIntegral_polarDomain_iterated
    (integrableOn_diffCoeffIntegrand bc ht hx p.1 p.2), mul_assoc,
    mul_comm (partialDeriv2D p.1 p.2 F 0), ← mul_assoc, ← diffCoeffWith_def, ← diffCoeff_def]

/-- Continuous dependence on initial data (`cor_Continuous_dependency` (ii)): if `F n → F₀` in
$\mathcal{A}_1(\mathbb{C}^2)$, then $\Psi_{D,N}(t, \mathbf{x}; F_n) \to \Psi_{D,N}(t, \mathbf{x};
F_0)$ uniformly on compact subsets of $(0, \infty) \times \Omega$. -/
theorem tendstoUniformlyOn_psiWave_compact (bc : BoundaryCond)
    {F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ} {F₀ : EuclideanSpace ℂ (Fin 2) → ℂ}
    (h : A1Tendsto F F₀) {K : Set (ℝ × EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (hK_sub : K ⊆ Ioi (0 : ℝ) ×ˢ halfPlaneOmega) :
    TendstoUniformlyOn
      (fun n (p : ℝ × EuclideanSpace ℝ (Fin 2)) ↦ psiWave bc p.1 p.2 (F n))
      (fun p ↦ psiWave bc p.1 p.2 F₀) atTop K := by
  by_cases hK_ne : K.Nonempty
  · rw [a1Tendsto_iff_exists_seq_bound] at h
    obtain ⟨hFn, hF₀, B, hB, A, hAnn, hAtend, hbound⟩ := h
    have hbdd : BddAbove
        ((fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ diffOpBoundConst B q.1 q.2) '' K) :=
      hK.bddAbove_image ((continuousOn_diffOpBoundConst_tx B).mono hK_sub)
    let M : ℝ := max
      (sSup ((fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ diffOpBoundConst B q.1 q.2) '' K)) 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    rw [Metric.tendsto_atTop] at hAtend
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hbound
    obtain ⟨N₂, hN₂⟩ := hAtend (ε / (2 * M)) (by positivity)
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn p hp ↦ ?_⟩
    have hAn_le : A n < ε / (2 * M) := by
      have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hAnn n)] at h2
    rw [dist_eq_norm, norm_sub_rev,
      psiWave_eq_diffOp_zero bc (hK_sub hp).1 (hK_sub hp).2 (hFn n),
      psiWave_eq_diffOp_zero bc (hK_sub hp).1 (hK_sub hp).2 hF₀,
      ← diffOp_sub bc (hK_sub hp).1 (hK_sub hp).2 (hFn n) hF₀ 0]
    have hdiff_bd := norm_diffOp_le_of_bound bc (hK_sub hp).1 (hK_sub hp).2
      (isExpTypeA1_sub (hFn n) hF₀).differentiable (hAnn n) hB
      (hN₁ n (le_trans (le_max_left _ _) hn)) 0
    simp only [norm_zero, mul_zero, Real.exp_zero, mul_one] at hdiff_bd
    calc ‖diffOp bc p.1 p.2 (F n - F₀) 0‖
        ≤ A n * diffOpBoundConst B p.1 p.2 := hdiff_bd
      _ ≤ A n * M := mul_le_mul_of_nonneg_left
          ((le_csSup hbdd (mem_image_of_mem _ hp)).trans (le_max_left _ 1)) (hAnn n)
      _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hAn_le hM
      _ = ε / 2 := by field_simp [hM.ne']
      _ < ε := half_lt_self hε
  · rw [Set.not_nonempty_iff_eq_empty.mp hK_ne]; exact tendstoUniformlyOn_empty

/-! ### Erratum #1 Counterexample (`Eq_U_continuity` Refutation) -/

/-- Exact evaluation of the Neumann wave function at $\mathbf{e}_2 = (0, 1)$ on
$z \mapsto e^{\kappa z_2}$: $\Psi_N(t, \mathbf{e}_2; z \mapsto e^{\kappa z_2}) =
e^{\kappa + i \kappa^2 t}$. -/
theorem neumann_psiWave_exp_at_e2 {t : ℝ} (ht : 0 < t) (κ : ℂ) :
    psiWave .neumann t e₂ (fun z ↦ Complex.exp (κ * z 1)) =
      Complex.exp (κ + Complex.I * κ ^ 2 * (t : ℂ)) := by
  let F : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ Complex.exp (κ * z 1)
  let g : ℝ → ℂ := fun ε ↦
    (4 * Complex.I * (Real.pi : ℂ) * (t : ℂ))⁻¹ *
      ((Real.pi : ℂ) / ((ε : ℂ) - Complex.I / (4 * (t : ℂ)))) *
      Complex.exp (Complex.I / (4 * (t : ℂ)) -
        (κ - Complex.I / (2 * (t : ℂ))) ^ 2 / (4 * (-(ε : ℂ) + Complex.I / (4 * (t : ℂ)))))
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hreg : ∀ ε : ℝ, 0 < ε → psiRegInt .neumann t e₂ F ε = g ε := by
    intro ε hε
    let b : ℂ := -(ε : ℂ) + Complex.I / (4 * (t : ℂ))
    let c : ℂ := κ - Complex.I / (2 * (t : ℂ))
    let d : ℂ := Complex.I / (4 * (t : ℂ))
    have hb_re : b.re < 0 := by
      have hdiv : d.re = 0 := by
        rw [show d = Complex.I * (((4 * t)⁻¹ : ℝ) : ℂ) by dsimp only [d]; push_cast; ring]; simp
      dsimp only [b]; rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, hdiv]; linarith
    have hb_ne : b ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hb_re; exact lt_irrefl _ hb_re
    let f₀ : ℝ → ℂ := fun u ↦ Complex.exp (b * (u : ℂ) ^ 2 + 0 * (u : ℂ) + 0)
    let f₁ : ℝ → ℂ := fun u ↦ Complex.exp (b * (u : ℂ) ^ 2 + c * (u : ℂ) + d)
    have hmeas_eq : psiRegInt .neumann t e₂ F ε =
        (4 * Complex.I * (Real.pi : ℂ) * (t : ℂ))⁻¹ *
          ∫ y : EuclideanSpace ℝ (Fin 2), f₀ (y 0) * f₁ (y 1) := by
      rw [psiRegInt_def, setIntegral_congr_set halfPlaneOmega_ae_eq_univ, setIntegral_univ,
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [mem_ae_iff.mpr (ae_eq_univ.mp halfPlaneOmega_ae_eq_univ)] with y hy
      have hG := greenFun_neumann_at_e2 ht hy; rw [← e₂_def] at hG
      have hexp_y : ((Real.exp (-ε * ‖y‖ ^ 2) : ℝ) : ℂ) =
          Complex.exp (-(ε : ℂ) * (y 0 : ℂ) ^ 2 + -(ε : ℂ) * (y 1 : ℂ) ^ 2) := by
        rw [show (‖y‖ ^ 2 : ℝ) = y 0 ^ 2 + y 1 ^ 2 by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
            sq_abs, sq_abs], Complex.ofReal_exp]
        congr 1; push_cast; ring
      have hG_exp : -(((y 0 : ℂ) ^ 2 + ((y 1 : ℂ) - 1) ^ 2)) / (4 * Complex.I * (t : ℂ)) =
          (Complex.I / (4 * (t : ℂ))) * (y 0 : ℂ) ^ 2 +
            (Complex.I / (4 * (t : ℂ))) * ((y 1 : ℂ) - 1) ^ 2 := by
        field_simp [Complex.I_ne_zero, ht_ne]; rw [Complex.I_sq]; ring
      rw [hG, hexp_y, hG_exp, show F (ofRealVec y) = Complex.exp (κ * (y 1 : ℂ)) by
        dsimp only [F]; rw [ofRealVec_apply]]
      dsimp only [f₀, f₁, b, c, d]
      rw [mul_assoc _ _ (Complex.exp (κ * (y 1 : ℂ))), mul_left_comm (Complex.exp _),
        mul_assoc ((4 * Complex.I * (Real.pi : ℂ) * (t : ℂ))⁻¹)]
      congr 1; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have hprod_eucl : (∫ y : EuclideanSpace ℝ (Fin 2), f₀ (y 0) * f₁ (y 1)) =
        (∫ u : ℝ, f₀ u) * (∫ v : ℝ, f₁ v) := by
      have hvp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).symm
      have h1 : (∫ q : Fin 2 → ℝ, f₀ (q 0) * f₁ (q 1)) =
          ∫ y : EuclideanSpace ℝ (Fin 2), f₀ (y 0) * f₁ (y 1) := by
        simpa using hvp.integral_comp (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ f₀ (y 0) * f₁ (y 1))
      have h2 : (∫ q : ℝ × ℝ, f₀ q.1 * f₁ q.2) = ∫ q : Fin 2 → ℝ, f₀ (q 0) * f₁ (q 1) := by
        simpa [MeasurableEquiv.finTwoArrow] using
          (volume_preserving_finTwoArrow ℝ).symm.integral_comp
            (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding
            (fun q : Fin 2 → ℝ ↦ f₀ (q 0) * f₁ (q 1))
      rw [← h1, ← h2, Measure.volume_eq_prod, MeasureTheory.integral_prod_mul f₀ f₁]
    have hpow_half : ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) =
        (Real.pi : ℂ) / -b := by
      rw [← Complex.cpow_add (1 / 2 : ℂ) (1 / 2 : ℂ) (div_ne_zero hpi_ne (neg_ne_zero.mpr hb_ne))]
      norm_num
    rw [hmeas_eq, hprod_eucl,
      show (∫ u : ℝ, f₀ u) = ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) by
        simpa [f₀] using integral_cexp_quadratic hb_re 0 0,
      show (∫ v : ℝ, f₁ v) = ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) * Complex.exp (d - c ^ 2 / (4 * b))
        by simpa [f₁] using integral_cexp_quadratic hb_re c d,
      ← mul_assoc _ _ (Complex.exp _), hpow_half,
      show -b = (ε : ℂ) - Complex.I / (4 * (t : ℂ)) by dsimp only [b]; ring, ← mul_assoc]
  have hg_cont : ContinuousAt g 0 := by
    dsimp only [g]
    refine (continuousAt_const.mul (continuousAt_const.div
      ((Complex.continuous_ofReal.continuousAt).sub continuousAt_const)
      (by simp [Complex.I_ne_zero, ht_ne]))).mul (ContinuousAt.cexp (continuousAt_const.sub
      (continuousAt_const.div (continuousAt_const.mul
        ((Complex.continuous_ofReal.continuousAt).neg.add continuousAt_const))
        (by simp [Complex.I_ne_zero, ht_ne]))))
  have hg0 : g 0 = Complex.exp (κ + Complex.I * κ ^ 2 * (t : ℂ)) := by
    dsimp only [g]
    rw [show (4 * Complex.I * (Real.pi : ℂ) * (t : ℂ))⁻¹ *
        ((Real.pi : ℂ) / (((0 : ℝ) : ℂ) - Complex.I / (4 * (t : ℂ)))) = 1 by
      rw [Complex.ofReal_zero]; field_simp [Complex.I_ne_zero, hpi_ne, ht_ne]; simp, one_mul,
      show Complex.I / (4 * (t : ℂ)) - (κ - Complex.I / (2 * (t : ℂ))) ^ 2 /
          (4 * (-((0 : ℝ) : ℂ) + Complex.I / (4 * (t : ℂ)))) =
        κ + Complex.I * κ ^ 2 * (t : ℂ) by
      rw [Complex.ofReal_zero]; field_simp [Complex.I_ne_zero, ht_ne]; ring_nf; simp; ring]
  exact psiWave_eq_of_tendsto (((hg0 ▸ hg_cont.tendsto).mono_left nhdsWithin_le_nhds).congr'
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hreg ε hε).symm))

/-- Erratum #1 refutation: there exists NO constant function `C(t, x)` independent of the
exponential-type rate `B` satisfying `Eq_U_continuity` uniformly over all
$F \in \mathcal{A}_1(\mathbb{C}^2)$ (even without assuming nonnegativity or continuity of `C`). -/
theorem not_exists_uniform_diffOp_bound :
    ¬ ∃ C : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (bc : BoundaryCond)
        (F : EuclideanSpace ℂ (Fin 2) → ℂ) (A B : ℝ),
        0 < t → x ∈ halfPlaneOmega → IsExpTypeA1 F → 0 ≤ A → 0 < B →
        (∀ z, ‖F z‖ ≤ A * Real.exp (B * ‖z‖)) →
        ∀ z, ‖diffOp bc t x F z‖ ≤ A * C t x * Real.exp (B * ‖z‖) := by
  rintro ⟨C, hC⟩
  let B : ℝ := max 1 (C 1 e₂)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 (C 1 e₂))
  let κ : ℂ := ((B / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I)
  let F : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ Complex.exp (κ * z 1)
  have hκ_norm : ‖κ‖ = B := by
    dsimp only [κ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hB.le (Real.sqrt_nonneg 2)),
      show ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 by
        rw [Complex.norm_def, Complex.normSq_apply]; norm_num,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
  have hF_bd : ∀ z, ‖F z‖ ≤ 1 * Real.exp (B * ‖z‖) := fun z ↦ by
    rw [one_mul]; dsimp only [F]; rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by
      rw [norm_mul, hκ_norm]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z 1) hB.le))
  have hF_A1 : IsExpTypeA1 F := by
    rw [isExpTypeA1_def]
    exact ⟨((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable.const_mul κ).cexp,
      1, zero_le_one, B, hB.le, hF_bd⟩
  have hU := hC 1 e₂ .neumann F 1 B zero_lt_one e₂_mem_halfPlaneOmega hF_A1 zero_le_one hB hF_bd 0
  simp only [norm_zero, mul_zero, Real.exp_zero, mul_one, one_mul] at hU
  have hre : (κ + Complex.I * κ ^ 2 * ((1 : ℝ) : ℂ)).re = B / Real.sqrt 2 + B ^ 2 := by
    have hsq : Complex.I * (1 - Complex.I) ^ 2 = (2 : ℂ) := by
      calc Complex.I * (1 - Complex.I) ^ 2
          = Complex.I * (-2 * Complex.I) := by
              rw [sub_sq, one_pow, mul_one, Complex.I_sq]; ring
        _ = -2 * Complex.I ^ 2 := by ring
        _ = 2 := by rw [Complex.I_sq]; ring
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hsum : κ + Complex.I * κ ^ 2 * ((1 : ℝ) : ℂ) =
        ((B / Real.sqrt 2 + B ^ 2 : ℝ) : ℂ) + ((-(B / Real.sqrt 2) : ℝ) : ℂ) * Complex.I := by
      dsimp only [κ]; rw [Complex.ofReal_one, mul_one,
        show Complex.I * (((B / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I)) ^ 2 =
          ((B : ℂ) ^ 2 / (Real.sqrt 2 : ℂ) ^ 2) * (Complex.I * (1 - Complex.I) ^ 2) by
        push_cast; ring, hsq, h2, div_mul_cancel₀ _ two_ne_zero]
      push_cast; ring
    rw [hsum, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [← psiWave_eq_diffOp_zero .neumann zero_lt_one e₂_mem_halfPlaneOmega hF_A1,
    neumann_psiWave_exp_at_e2 zero_lt_one κ, Complex.norm_exp, hre] at hU
  have hCB : C 1 e₂ ≤ B ^ 2 :=
    (le_max_right 1 (C 1 e₂)).trans (by nlinarith [le_max_left 1 (C 1 e₂)])
  have hpos_div : 0 < B / Real.sqrt 2 := by positivity
  linarith [Real.add_one_le_exp (B / Real.sqrt 2 + B ^ 2)]

/-- Erratum #1 refutation matching the full nonnegativity and continuity hypotheses stated in
`satz_U_continuity` (`Eq_U_continuity`). -/
theorem not_exists_continuous_uniform_diffOp_bound :
    ¬ ∃ C : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ t x, 0 < t → x ∈ halfPlaneOmega → 0 ≤ C t x) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ C p.1 p.2)
        (Ioi (0 : ℝ) ×ˢ halfPlaneOmega) ∧
      ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (bc : BoundaryCond)
        (F : EuclideanSpace ℂ (Fin 2) → ℂ) (A B : ℝ),
        0 < t → x ∈ halfPlaneOmega → IsExpTypeA1 F → 0 ≤ A → 0 < B →
        (∀ z, ‖F z‖ ≤ A * Real.exp (B * ‖z‖)) →
        ∀ z, ‖diffOp bc t x F z‖ ≤ A * C t x * Real.exp (B * ‖z‖) := by
  rintro ⟨C, _, _, hC⟩
  exact not_exists_uniform_diffOp_bound ⟨C, hC⟩

end Papers.arxiv_2305_19715
