module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiao Wangni, "Deep Nonparametric
   Convexified Filtering for Computational Photography, Image Synthesis and Adversarial
   Defense", arXiv:2309.06724 (v1), https://arxiv.org/abs/2309.06724v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.InputConvexNetwork.LayerConvexification
public import PaperLib.Order.Interval.Pi
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2309_06724.FilteringModels

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Adversarial Filtering, Adaptive Regularization, and Synthetic CVXR-Net (Sections 4 & 6)

Formalization under standard Lean axioms of Sections 4 and 6 of Jianqiao Wangni's
*Deep Nonparametric Convexified Filtering for Computational Photography, Image Synthesis and
Adversarial Defense* (`arXiv:2309.06724v1`):

1. **Adversarial Attacks & DNCF Defense (Section 4)**:
   - Fast Gradient Sign Method `fgsmStep` (`fgsmStep_coord_abs_le`, `fgsmStep_linf_norm_le`,
     `fgsmStep_linf_norm_eq`, `fgsmStep_inner_grad_eq`, `fgsmStep_inner_grad_pos`).
   - `ℓ_∞` box clipping `linfClip`, bridges `linfClip_apply_eq_projIcc` and
     `@[simp] linfClip_eq_projIccPi` to `Set.projIcc` and `Set.projIccPi`, and Basic
     Iterative Method `bimIter` (`linfClip_coord_abs_le`, `linfClip_mem_closedBall`,
     `linfClip_eq_self_iff`, `linfClip_nearest_l2`, `bimIter_mem_closedBall`,
     `bimIter_mem_piLp_closedBall`).
   - Normalized image hypercube `unitImageBox n := {I | ∀ i, I i ∈ Set.Icc 0 1}`
     (`convex_unitImageBox`), L-BFGS attack objective `lbfgsAttackObj` (`convexOn_lbfgsAttackObj`,
     `convexOn_lbfgsAttackObj_unitBox`), Carlini–Wagner margin penalty and loss (`cwMarginPenalty`,
     `cwOffTargetMarginPenalty`, `cwMarginLoss`, `cwMarginLoss_eq_norm_iff`,
     `exists_cw_unitBox_witness`), and DNCF defense objective `dncfDefenseLoss`
     (`dncfDefenseLoss_strongConvexOn_of_affine`, `dncfDefenseLoss_id_minimizer`).
2. **Adaptive Schedule, Synthetic CVXR-Net / FICNN & Pipeline (Section 6)**:
   - `adaptiveGammaStep` and `adaptiveGammaSeq` (`adaptiveGammaSeq_pos`,
     `adaptiveGammaSeq_antitone`, `antitone_adaptiveGammaSeq`, `adaptiveGammaSeq_eq_div_four_pow`,
     `exists_adaptiveGamma_le_mse`).
   - `SyntheticCvxrFicnn` (`syntheticCvxrFicnn_convexOn`, `syntheticCvxrFicnn_convexOn_label`,
     `syntheticCvxrFicnn_monotone_label`, `exists_syntheticCvxrFicnn_fin2_witness`).
   - Joint end-to-end pipeline witness `exists_dncf_filtering_pipeline_witness`.

## Source correspondence

- Section 4 (`arXiv:2309.06724v1`): `fgsmStep`, `linfClip`, `linfClip_apply_eq_projIcc`,
  `linfClip_eq_projIccPi`, `bimIter`, `unitImageBox`, `lbfgsAttackObj`,
  `convexOn_lbfgsAttackObj_unitBox`, `cwMarginPenalty`, `cwOffTargetMarginPenalty`,
  `cwMarginLoss`, `exists_cw_unitBox_witness`, `dncfDefenseLoss`.
- Section 6 (`arXiv:2309.06724v1`): `adaptiveGammaStep`, `adaptiveGammaSeq`,
  `exists_adaptiveGamma_le_mse`, `SyntheticCvxrFicnn`, `syntheticCvxrFicnn_convexOn`,
  `syntheticCvxrFicnn_convexOn_label`, `syntheticCvxrFicnn_monotone_label`,
  `exists_syntheticCvxrFicnn_fin2_witness`, `exists_dncf_filtering_pipeline_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2309_06724

/-! ### 4. Adversarial Attacks & DNCF Defense -/

section Section4

private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma abs_real_sign_of_ne_zero {r : ℝ} (hr : r ≠ 0) : |Real.sign r| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero r hr with h | h <;> simp [h]

private lemma mul_real_sign (r : ℝ) : r * Real.sign r = |r| := by
  obtain hn | rfl | hp := lt_trichotomy r (0 : ℝ)
  · rw [Real.sign_of_neg hn, abs_of_neg hn, mul_neg_one]
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]

/-- Fast Gradient Sign Method (FGSM) perturbation step `I + ε * sign(g)`. -/
noncomputable def fgsmStep {n : ℕ} (I g : Fin n → ℝ) (ε : ℝ) : Fin n → ℝ :=
  fun i ↦ I i + ε * Real.sign (g i)

/-- Definitional unfolding of `fgsmStep`. -/
theorem fgsmStep_def {n : ℕ} (I g : Fin n → ℝ) (ε : ℝ) :
    fgsmStep I g ε = fun i ↦ I i + ε * Real.sign (g i) := rfl

/-- Coordinatewise evaluation of `fgsmStep`. -/
@[simp, grind =]
theorem fgsmStep_apply {n : ℕ} (I g : Fin n → ℝ) (ε : ℝ) (i : Fin n) :
    fgsmStep I g ε i = I i + ε * Real.sign (g i) := rfl

/-- Every coordinate perturbation of `fgsmStep` is bounded in magnitude by `ε` for `0 ≤ ε`. -/
theorem fgsmStep_coord_abs_le {n : ℕ} (I g : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (i : Fin n) :
    |fgsmStep I g ε i - I i| ≤ ε := by
  rw [fgsmStep_apply, add_sub_cancel_left, abs_mul, abs_of_nonneg hε]
  exact mul_le_of_le_one_right hε (abs_real_sign_le_one (g i))

/-- In `PiLp ⊤ (fun _ : Fin n ↦ ℝ)`, `fgsmStep I g ε` lies within `ℓ_∞` distance `ε` of `I`
whenever `0 ≤ ε`. -/
theorem fgsmStep_linf_norm_le {n : ℕ} (I g : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖WithLp.toLp ⊤ (fgsmStep I g ε) - WithLp.toLp ⊤ I‖ ≤ ε := by
  rw [← WithLp.toLp_sub, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hε]
  intro i; simpa [Real.norm_eq_abs] using fgsmStep_coord_abs_le I g hε i

/-- Whenever `0 ≤ ε` and `g ≠ 0`, `fgsmStep I g ε` achieves exact `ℓ_∞` perturbation norm `ε`. -/
theorem fgsmStep_linf_norm_eq {n : ℕ} (I g : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hg : g ≠ 0) :
    ‖WithLp.toLp ⊤ (fgsmStep I g ε) - WithLp.toLp ⊤ I‖ = ε := by
  refine le_antisymm (fgsmStep_linf_norm_le I g hε) ?_
  have hex : ∃ i, g i ≠ 0 := by by_contra hall; push Not at hall; exact hg (funext hall)
  rcases hex with ⟨i, hi⟩
  rw [← WithLp.toLp_sub, PiLp.norm_toLp]
  have hle := norm_le_pi_norm (fgsmStep I g ε - I) i
  have habs : ‖(fgsmStep I g ε - I) i‖ = ε := by
    simp [Real.norm_eq_abs, fgsmStep_apply, abs_of_nonneg hε, abs_real_sign_of_ne_zero hi]
  linarith

/-- Linearized first-order loss inner product along an FGSM step equals `ε * ∑ i, |g i|`. -/
theorem fgsmStep_inner_grad_eq {n : ℕ} (I g : Fin n → ℝ) (ε : ℝ) :
    ∑ i : Fin n, g i * (fgsmStep I g ε i - I i) = ε * ∑ i : Fin n, |g i| := by
  simp only [fgsmStep_apply, add_sub_cancel_left]
  calc ∑ i : Fin n, g i * (ε * Real.sign (g i))
      = ∑ i : Fin n, ε * (g i * Real.sign (g i)) := Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ε * ∑ i : Fin n, g i * Real.sign (g i) := (Finset.mul_sum _ _ _).symm
    _ = ε * ∑ i : Fin n, |g i| := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_real_sign (g i)

/-- Strict positivity of the linearized FGSM loss ascent when `0 < ε` and `g ≠ 0`. -/
theorem fgsmStep_inner_grad_pos {n : ℕ} (I g : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) (hg : g ≠ 0) :
    0 < ∑ i : Fin n, g i * (fgsmStep I g ε i - I i) := by
  rw [fgsmStep_inner_grad_eq]
  have hex : ∃ i, g i ≠ 0 := by by_contra hall; push Not at hall; exact hg (funext hall)
  rcases hex with ⟨i, hi⟩
  have hsum : 0 < ∑ j : Fin n, |g j| :=
    lt_of_lt_of_le (abs_pos.mpr hi)
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (g j)) (Finset.mem_univ i))
  exact mul_pos hε hsum

/-- Coordinatewise `ℓ_∞` box projection `max (I₀ i - ε) (min (x i) (I₀ i + ε))` around `I₀`. -/
def linfClip {n : ℕ} (I₀ : Fin n → ℝ) (ε : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ max (I₀ i - ε) (min (x i) (I₀ i + ε))

/-- Definitional unfolding of `linfClip`. -/
theorem linfClip_def {n : ℕ} (I₀ : Fin n → ℝ) (ε : ℝ) (x : Fin n → ℝ) :
    linfClip I₀ ε x = fun i ↦ max (I₀ i - ε) (min (x i) (I₀ i + ε)) := rfl

/-- Coordinatewise evaluation of `linfClip`. -/
@[simp, grind =]
theorem linfClip_apply {n : ℕ} (I₀ : Fin n → ℝ) (ε : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    linfClip I₀ ε x i = max (I₀ i - ε) (min (x i) (I₀ i + ε)) := rfl

/-- Coordinatewise identification of `linfClip` with Mathlib's `Set.projIcc`. -/
theorem linfClip_apply_eq_projIcc {n : ℕ} (I₀ : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : Fin n → ℝ) (i : Fin n) :
    linfClip I₀ ε x i = Set.projIcc (I₀ i - ε) (I₀ i + ε) (by linarith) (x i) := by
  rw [linfClip_apply, Set.coe_projIcc, min_comm (x i) (I₀ i + ε)]

/-- Vector identification of `linfClip` with `Set.projIccPi` (`PaperLib.Order.Interval.Pi`). -/
@[simp]
theorem linfClip_eq_projIccPi {n : ℕ} (I₀ : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : Fin n → ℝ) :
    linfClip I₀ ε x =
      (Set.projIccPi (fun i ↦ I₀ i - ε) (fun i ↦ I₀ i + ε)
        (fun i ↦ by linarith) x : Fin n → ℝ) := by
  ext i
  rw [linfClip_apply_eq_projIcc I₀ hε x i, Set.coe_projIccPi_apply]

/-- Every coordinate of `linfClip I₀ ε x` lies within distance `ε` of `I₀ i` when `0 ≤ ε`. -/
theorem linfClip_coord_abs_le {n : ℕ} (I₀ : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : Fin n → ℝ) (i : Fin n) : |linfClip I₀ ε x i - I₀ i| ≤ ε := by
  rw [linfClip_apply, abs_sub_le_iff]
  have hlo : I₀ i - ε ≤ max (I₀ i - ε) (min (x i) (I₀ i + ε)) := le_max_left _ _
  have hhi : max (I₀ i - ε) (min (x i) (I₀ i + ε)) ≤ I₀ i + ε :=
    max_le (by linarith) (min_le_right _ _)
  constructor <;> linarith

/-- In `PiLp ⊤ (fun _ : Fin n ↦ ℝ)`, `linfClip I₀ ε x` lies in `Metric.closedBall (toLp ⊤ I₀) ε`
whenever `0 ≤ ε`. -/
theorem linfClip_mem_closedBall {n : ℕ} (I₀ : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (x : Fin n → ℝ) :
    WithLp.toLp ⊤ (linfClip I₀ ε x) ∈ Metric.closedBall (WithLp.toLp ⊤ I₀) ε := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← WithLp.toLp_sub, PiLp.norm_toLp,
    pi_norm_le_iff_of_nonneg hε]
  intro i; simpa [Real.norm_eq_abs] using linfClip_coord_abs_le I₀ hε x i

/-- Fixed-point characterization of `linfClip`: for `0 ≤ ε`, `linfClip I₀ ε x = x` iff `x` lies
in the `ε`-`ℓ_∞` box around `I₀`. -/
theorem linfClip_eq_self_iff {n : ℕ} (I₀ : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (x : Fin n → ℝ) :
    linfClip I₀ ε x = x ↔ ∀ i, |x i - I₀ i| ≤ ε := by
  refine ⟨fun h i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · rw [← h]; exact linfClip_coord_abs_le I₀ hε x i
  · have hi := abs_sub_le_iff.mp (h i)
    rw [linfClip_apply, min_eq_left (by linarith), max_eq_right (by linarith)]

/-- Euclidean optimality of `linfClip`: among all `z` in the `ε`-`ℓ_∞` box around `I₀` (`0 ≤ ε`),
`linfClip I₀ ε x` minimizes `∑ i, (z i - x i) ^ 2`. -/
theorem linfClip_nearest_l2 {n : ℕ} (I₀ : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (x z : Fin n → ℝ) (hz : ∀ i, |z i - I₀ i| ≤ ε) :
    ∑ i : Fin n, (linfClip I₀ ε x i - x i) ^ 2 ≤ ∑ i : Fin n, (z i - x i) ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hzi := abs_sub_le_iff.mp (hz i)
  rw [linfClip_apply]
  rcases lt_trichotomy (x i) (I₀ i - ε) with hlt | heq | hgt
  · rw [min_eq_left (by linarith), max_eq_left hlt.le]; nlinarith
  · rw [heq, min_eq_left (by linarith), max_self, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
  · rcases le_total (x i) (I₀ i + ε) with hle | hgt2
    · rw [min_eq_left hle, max_eq_right hgt.le, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [min_eq_right hgt2, max_eq_right (by linarith)]; nlinarith

/-- Basic Iterative Method (BIM) sequence starting at `I₀` and iterating clipped FGSM steps. -/
noncomputable def bimIter {n : ℕ} (gradL : (Fin n → ℝ) → Fin n → ℝ) (I₀ : Fin n → ℝ)
    (α ε : ℝ) : ℕ → Fin n → ℝ
  | 0 => I₀
  | k + 1 =>
    let prev := bimIter gradL I₀ α ε k
    linfClip I₀ ε (fgsmStep prev (gradL prev) α)

/-- Base case of `bimIter` at iteration `0`. -/
@[simp, grind =]
theorem bimIter_zero {n : ℕ} (gradL : (Fin n → ℝ) → Fin n → ℝ) (I₀ : Fin n → ℝ) (α ε : ℝ) :
    bimIter gradL I₀ α ε 0 = I₀ := rfl

/-- Recursive step of `bimIter` at iteration `k + 1`. -/
@[simp, grind =]
theorem bimIter_succ {n : ℕ} (gradL : (Fin n → ℝ) → Fin n → ℝ) (I₀ : Fin n → ℝ)
    (α ε : ℝ) (k : ℕ) :
    bimIter gradL I₀ α ε (k + 1) =
      linfClip I₀ ε (fgsmStep (bimIter gradL I₀ α ε k) (gradL (bimIter gradL I₀ α ε k)) α) :=
  rfl

/-- Every iterate `bimIter gradL I₀ α ε k` stays inside the coordinatewise `ε`-`ℓ_∞` box around
`I₀` whenever `0 ≤ ε`. -/
theorem bimIter_mem_closedBall {n : ℕ} (gradL : (Fin n → ℝ) → Fin n → ℝ) (I₀ : Fin n → ℝ)
    (α : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) (i : Fin n) :
    |bimIter gradL I₀ α ε k i - I₀ i| ≤ ε := by
  cases k with
  | zero => simpa using hε
  | succ k => rw [bimIter_succ]; exact linfClip_coord_abs_le I₀ hε _ i

/-- Every iterate `bimIter gradL I₀ α ε k` belongs to `Metric.closedBall (toLp ⊤ I₀) ε` in
`PiLp ⊤ (fun _ : Fin n ↦ ℝ)` whenever `0 ≤ ε`. -/
theorem bimIter_mem_piLp_closedBall {n : ℕ} (gradL : (Fin n → ℝ) → Fin n → ℝ) (I₀ : Fin n → ℝ)
    (α : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    WithLp.toLp ⊤ (bimIter gradL I₀ α ε k) ∈ Metric.closedBall (WithLp.toLp ⊤ I₀) ε := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← WithLp.toLp_sub, PiLp.norm_toLp,
    pi_norm_le_iff_of_nonneg hε]
  intro i; simpa [Real.norm_eq_abs] using bimIter_mem_closedBall gradL I₀ α hε k i

/-- Normalized image pixel hypercube `[0, 1]^n` inside `EuclideanSpace ℝ (Fin n)`. -/
def unitImageBox (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {I | ∀ i : Fin n, I i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitImageBox`. -/
theorem unitImageBox_def (n : ℕ) :
    unitImageBox n = {I : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, I i ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Membership characterization for `unitImageBox`. -/
@[simp, grind =]
theorem mem_unitImageBox_iff {n : ℕ} (I : EuclideanSpace ℝ (Fin n)) :
    I ∈ unitImageBox n ↔ ∀ i : Fin n, 0 ≤ I i ∧ I i ≤ 1 := by
  simp [unitImageBox_def, Set.mem_Icc]

/-- Convexity of the normalized image pixel hypercube `unitImageBox n`. -/
theorem convex_unitImageBox (n : ℕ) : Convex ℝ (unitImageBox n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitImageBox_iff] at hx hy ⊢
  intro i
  exact convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

/-- L-BFGS adversarial attack relaxed objective `‖It - I‖ + loss I`. -/
def lbfgsAttackObj {E : Type*} [NormedAddCommGroup E] (loss : E → ℝ) (It I : E) : ℝ :=
  ‖It - I‖ + loss I

/-- Definitional unfolding of `lbfgsAttackObj`. -/
theorem lbfgsAttackObj_def {E : Type*} [NormedAddCommGroup E] (loss : E → ℝ) (It I : E) :
    lbfgsAttackObj loss It I = ‖It - I‖ + loss I := rfl

/-- When `loss` is convex on a convex set `s`, `I ↦ lbfgsAttackObj loss It I` is convex on `s`. -/
theorem convexOn_lbfgsAttackObj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {loss : E → ℝ} (hloss : ConvexOn ℝ s loss) (It : E) :
    ConvexOn ℝ s (lbfgsAttackObj loss It) := by
  have hnorm : ConvexOn ℝ s (fun I : E ↦ ‖(-ContinuousLinearMap.id ℝ E) I + It‖) :=
    (convexOn_affine_norm (-ContinuousLinearMap.id ℝ E) It).subset (Set.subset_univ s) hs
  have heq : lbfgsAttackObj loss It =
      fun I : E ↦ ‖(-ContinuousLinearMap.id ℝ E) I + It‖ + loss I := by
    ext I; simp [lbfgsAttackObj_def, sub_eq_add_neg, add_comm]
  rw [heq]
  exact hnorm.add hloss

/-- Box-constrained L-BFGS attack convexity: whenever `loss` is convex on `unitImageBox n`,
`I ↦ lbfgsAttackObj loss It I` is convex on `[0, 1]^n`. -/
theorem convexOn_lbfgsAttackObj_unitBox {n : ℕ} {loss : EuclideanSpace ℝ (Fin n) → ℝ}
    (hloss : ConvexOn ℝ (unitImageBox n) loss) (It : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ (unitImageBox n) (lbfgsAttackObj loss It) :=
  convexOn_lbfgsAttackObj (convex_unitImageBox n) hloss It

/-- Carlini–Wagner hinge margin penalty `max (sup_{t'} Z I t' - Z I t, 0)` over a nonempty finite
class set `τ`. -/
def cwMarginPenalty {E τ : Type*} [Fintype τ] [Nonempty τ] (Z : E → τ → ℝ) (I : E) (t : τ) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty (Z I) - Z I t) 0

/-- Definitional unfolding of `cwMarginPenalty`. -/
theorem cwMarginPenalty_def {E τ : Type*} [Fintype τ] [Nonempty τ] (Z : E → τ → ℝ)
    (I : E) (t : τ) :
    cwMarginPenalty Z I t = max (Finset.univ.sup' Finset.univ_nonempty (Z I) - Z I t) 0 := rfl

/-- `cwMarginPenalty` is everywhere nonnegative. -/
theorem cwMarginPenalty_nonneg {E τ : Type*} [Fintype τ] [Nonempty τ] (Z : E → τ → ℝ)
    (I : E) (t : τ) : 0 ≤ cwMarginPenalty Z I t := le_max_right _ 0

/-- `cwMarginPenalty Z I t = 0` iff target class `t` attains the maximum logit
`∀ t', Z I t' ≤ Z I t`. -/
theorem cwMarginPenalty_eq_zero_iff {E τ : Type*} [Fintype τ] [Nonempty τ] (Z : E → τ → ℝ)
    (I : E) (t : τ) : cwMarginPenalty Z I t = 0 ↔ ∀ t', Z I t' ≤ Z I t := by
  rw [cwMarginPenalty_def, max_eq_right_iff, sub_nonpos, Finset.sup'_le_iff]
  exact ⟨fun h t' ↦ h t' (Finset.mem_univ t'), fun h t' _ ↦ h t'⟩

/-- Off-target characterization of `cwMarginPenalty`: `cwMarginPenalty Z I t = 0` iff
`∀ t' ≠ t, Z I t' ≤ Z I t`. -/
theorem cwMarginPenalty_eq_zero_iff_ne {E τ : Type*} [Fintype τ] [Nonempty τ] (Z : E → τ → ℝ)
    (I : E) (t : τ) : cwMarginPenalty Z I t = 0 ↔ ∀ t' ≠ t, Z I t' ≤ Z I t := by
  rw [cwMarginPenalty_eq_zero_iff]
  refine ⟨fun h t' _ ↦ h t', fun h t' ↦ ?_⟩
  by_cases ht : t' = t
  · subst ht; exact le_rfl
  · exact h t' ht

/-- Off-target Carlini–Wagner hinge margin penalty `max (sup_{t' ≠ t} Z I t' - Z I t, 0)`. -/
def cwOffTargetMarginPenalty {E τ : Type*} [Fintype τ] [DecidableEq τ] (Z : E → τ → ℝ)
    (I : E) (t : τ) (hne : (Finset.univ.erase t).Nonempty) : ℝ :=
  max ((Finset.univ.erase t).sup' hne (Z I) - Z I t) 0

/-- Definitional unfolding of `cwOffTargetMarginPenalty`. -/
theorem cwOffTargetMarginPenalty_def {E τ : Type*} [Fintype τ] [DecidableEq τ] (Z : E → τ → ℝ)
    (I : E) (t : τ) (hne : (Finset.univ.erase t).Nonempty) :
    cwOffTargetMarginPenalty Z I t hne =
      max ((Finset.univ.erase t).sup' hne (Z I) - Z I t) 0 := rfl

/-- Exact equality between `cwOffTargetMarginPenalty` and `cwMarginPenalty` whenever there is at
least one class `t' ≠ t`. -/
theorem cwOffTargetMarginPenalty_eq_cwMarginPenalty {E τ : Type*} [Fintype τ] [DecidableEq τ]
    [Nonempty τ] (Z : E → τ → ℝ) (I : E) (t : τ) (hne : (Finset.univ.erase t).Nonempty) :
    cwOffTargetMarginPenalty Z I t hne = cwMarginPenalty Z I t := by
  rw [cwOffTargetMarginPenalty_def, cwMarginPenalty_def]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (Z I) =
      max ((Finset.univ.erase t).sup' hne (Z I)) (Z I t) := by
    refine le_antisymm (Finset.sup'_le _ _ fun t' _ ↦ ?_) (max_le ?_ ?_)
    · by_cases ht : t' = t
      · subst ht; exact le_max_right _ _
      · exact le_trans (Finset.le_sup' (Z I) (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t'⟩))
          (le_max_left _ _)
    · exact Finset.sup'_le _ _ fun t' _ ↦ Finset.le_sup' (Z I) (Finset.mem_univ t')
    · exact Finset.le_sup' (Z I) (Finset.mem_univ t)
  rw [hsup]
  rcases le_total ((Finset.univ.erase t).sup' hne (Z I)) (Z I t) with hle | hle
  · rw [max_eq_right hle, sub_self, max_self, max_eq_right (sub_nonpos.mpr hle)]
  · rw [max_eq_left hle]

/-- Carlini–Wagner adversarial attack loss `‖It - I‖ + cwMarginPenalty Z I t`. -/
def cwMarginLoss {E τ : Type*} [NormedAddCommGroup E] [Fintype τ] [Nonempty τ]
    (Z : E → τ → ℝ) (It I : E) (t : τ) : ℝ :=
  ‖It - I‖ + cwMarginPenalty Z I t

/-- Definitional unfolding of `cwMarginLoss`. -/
theorem cwMarginLoss_def {E τ : Type*} [NormedAddCommGroup E] [Fintype τ] [Nonempty τ]
    (Z : E → τ → ℝ) (It I : E) (t : τ) :
    cwMarginLoss Z It I t = ‖It - I‖ + cwMarginPenalty Z I t := rfl

/-- `cwMarginLoss Z It I t` dominates the perturbation distance `‖It - I‖`. -/
theorem cwMarginLoss_ge_norm {E τ : Type*} [NormedAddCommGroup E] [Fintype τ] [Nonempty τ]
    (Z : E → τ → ℝ) (It I : E) (t : τ) : ‖It - I‖ ≤ cwMarginLoss Z It I t :=
  le_add_of_nonneg_right (cwMarginPenalty_nonneg Z I t)

/-- `cwMarginLoss Z It I t = ‖It - I‖` iff target class `t` attains the maximum logit
`∀ t', Z I t' ≤ Z I t`. -/
theorem cwMarginLoss_eq_norm_iff {E τ : Type*} [NormedAddCommGroup E] [Fintype τ] [Nonempty τ]
    (Z : E → τ → ℝ) (It I : E) (t : τ) :
    cwMarginLoss Z It I t = ‖It - I‖ ↔ ∀ t', Z I t' ≤ Z I t := by
  rw [cwMarginLoss_def, add_eq_left, cwMarginPenalty_eq_zero_iff]

/-- Concrete `Fin 2` witness on `unitImageBox 2 = [0, 1]^2` for box-constrained L-BFGS and
Carlini–Wagner attacks: `It = ![3/4, 1/4]` is initially classified as class `0`,
`Iadv = ![1/4, 3/4]` belongs to `[0, 1]^2` and flips to class `1`
(`cwMarginLoss Z It Iadv 1 = ‖It - Iadv‖`),
and `lbfgsAttackObj (fun I ↦ cwMarginPenalty Z I 1) It` is convex on `unitImageBox 2`. -/
theorem exists_cw_unitBox_witness :
    ∃ (Z : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (It Iadv : EuclideanSpace ℝ (Fin 2)),
      It ∈ unitImageBox 2 ∧
      Iadv ∈ unitImageBox 2 ∧
      Z It 1 < Z It 0 ∧
      0 < cwMarginPenalty Z It 1 ∧
      cwMarginPenalty Z Iadv 1 = 0 ∧
      cwMarginLoss Z It Iadv 1 = ‖It - Iadv‖ ∧
      ConvexOn ℝ (unitImageBox 2) (lbfgsAttackObj (fun I ↦ cwMarginPenalty Z I 1) It) := by
  let Z : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun I c ↦ if c = 0 then I 0 else I 1
  let It : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 4]
  let Iadv : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 3 / 4]
  have hIt_box : It ∈ unitImageBox 2 := by
    rw [mem_unitImageBox_iff]
    intro i; fin_cases i <;> simp [It] <;> norm_num
  have hIadv_box : Iadv ∈ unitImageBox 2 := by
    rw [mem_unitImageBox_iff]
    intro i; fin_cases i <;> simp [Iadv] <;> norm_num
  have hIt_logit : Z It 1 < Z It 0 := by simp [Z, It]; norm_num
  have hIt_pen : 0 < cwMarginPenalty Z It 1 := by
    rw [cwMarginPenalty_def]
    have hsup : Z It 0 ≤ Finset.univ.sup' Finset.univ_nonempty (Z It) :=
      Finset.le_sup' (Z It) (Finset.mem_univ 0)
    have hlt : 0 < Finset.univ.sup' Finset.univ_nonempty (Z It) - Z It 1 := by linarith
    exact lt_of_lt_of_le hlt (le_max_left _ 0)
  have hIadv_pen : cwMarginPenalty Z Iadv 1 = 0 := by
    rw [cwMarginPenalty_eq_zero_iff]
    intro t'
    fin_cases t' <;> simp [Z, Iadv]; norm_num
  have hIadv_loss : cwMarginLoss Z It Iadv 1 = ‖It - Iadv‖ := by
    rw [cwMarginLoss_def, hIadv_pen, add_zero]
  have hpen_conv : ConvexOn ℝ (unitImageBox 2) (fun I ↦ cwMarginPenalty Z I 1) := by
    have heq : (fun I : EuclideanSpace ℝ (Fin 2) ↦ cwMarginPenalty Z I 1) =
        fun I : EuclideanSpace ℝ (Fin 2) ↦ max (I 0 - I 1) 0 := by
      ext I
      rw [cwMarginPenalty_def]
      have hsup : Finset.univ.sup' Finset.univ_nonempty (Z I) = max (I 0) (I 1) := by
        refine le_antisymm (Finset.sup'_le _ _ fun c _ ↦ ?_) (max_le ?_ ?_)
        · fin_cases c
          · exact le_max_left _ _
          · exact le_max_right _ _
        · exact Finset.le_sup' (Z I) (Finset.mem_univ 0)
        · exact Finset.le_sup' (Z I) (Finset.mem_univ 1)
      have hz1 : Z I 1 = I 1 := by simp [Z]
      rw [hsup, hz1]
      rcases le_total (I 0) (I 1) with h01 | h10
      · rw [max_eq_right h01, sub_self, max_self, max_eq_right (sub_nonpos.mpr h01)]
      · rw [max_eq_left h10]
    rw [heq]
    have hlin : ConvexOn ℝ (unitImageBox 2) (fun I : EuclideanSpace ℝ (Fin 2) ↦ I 0 - I 1) := by
      refine ⟨convex_unitImageBox 2, fun x _ y _ a b _ _ _ ↦ ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring_nf
      exact le_rfl
    exact hlin.sup (convexOn_const 0 (convex_unitImageBox 2))
  exact ⟨Z, It, Iadv, hIt_box, hIadv_box, hIt_logit, hIt_pen, hIadv_pen, hIadv_loss,
    convexOn_lbfgsAttackObj_unitBox hpen_conv It⟩

/-- DNCF adversarial defense reconstruction objective
`‖Iadv - fθ y‖ ^ 2 + β * ‖GAdvEps - y‖ ^ 2`. -/
def dncfDefenseLoss {E : Type*} [NormedAddCommGroup E] (fθ : E → E) (GAdvEps Iadv : E)
    (β : ℝ) (y : E) : ℝ :=
  ‖Iadv - fθ y‖ ^ 2 + β * ‖GAdvEps - y‖ ^ 2

/-- Definitional unfolding of `dncfDefenseLoss`. -/
theorem dncfDefenseLoss_def {E : Type*} [NormedAddCommGroup E] (fθ : E → E) (GAdvEps Iadv : E)
    (β : ℝ) (y : E) :
    dncfDefenseLoss fθ GAdvEps Iadv β y = ‖Iadv - fθ y‖ ^ 2 + β * ‖GAdvEps - y‖ ^ 2 := rfl

/-- When `fθ` is continuous affine and `0 < β`, `y ↦ dncfDefenseLoss fθ GAdvEps Iadv β y` is
`(2 * β)`-strongly convex on `E`. -/
theorem dncfDefenseLoss_strongConvexOn_of_affine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : E →L[ℝ] E) (b GAdvEps Iadv : E) {β : ℝ} (hβ : 0 < β) :
    StrongConvexOn Set.univ (2 * β) (dncfDefenseLoss (fun y ↦ A y + b) GAdvEps Iadv β) := by
  have heq : dncfDefenseLoss (fun y ↦ A y + b) GAdvEps Iadv β =
      dncfLoss (fun y ↦ A y + b) GAdvEps Iadv β 0 := by
    ext y; simp [dncfDefenseLoss_def, dncfLoss_def, norm_sub_rev]
  rw [heq]
  exact strongConvexOn_dncfLoss_of_affine A b GAdvEps Iadv hβ (convexOn_const 0 convex_univ)

/-- When `fθ = id` and `0 < β`, `yStar = (1 / (1 + β)) • Iadv + (β / (1 + β)) • GAdvEps` is
the unique global minimizer of `dncfDefenseLoss id GAdvEps Iadv β`. -/
theorem dncfDefenseLoss_id_minimizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (GAdvEps Iadv : E) {β : ℝ} (hβ : 0 < β) :
    let yStar : E := (1 / (1 + β)) • Iadv + (β / (1 + β)) • GAdvEps
    IsMinOn (dncfDefenseLoss id GAdvEps Iadv β) Set.univ yStar ∧
      ∀ y, IsMinOn (dncfDefenseLoss id GAdvEps Iadv β) Set.univ y → y = yStar := by
  have heq : dncfDefenseLoss id GAdvEps Iadv β = dncfLoss id GAdvEps Iadv β 0 := by
    ext y; simp [dncfDefenseLoss_def, dncfLoss_def, norm_sub_rev]
  rw [heq]
  exact dncfLoss_id_unique_minimizer GAdvEps Iadv hβ

end Section4

/-! ### 6. Adaptive Regularization Schedule & Synthetic CVXR-Net / FICNN -/

section Section6

/-- One-step adaptive regularization coefficient update: quarter `γ` whenever `γ * pen > mse`. -/
noncomputable def adaptiveGammaStep (pen mse γ : ℝ) : ℝ :=
  if γ * pen > mse then γ / 4 else γ

/-- Definitional unfolding of `adaptiveGammaStep`. -/
theorem adaptiveGammaStep_def (pen mse γ : ℝ) :
    adaptiveGammaStep pen mse γ = if γ * pen > mse then γ / 4 else γ := rfl

/-- Adaptive regularization coefficient schedule `γ_t` starting from `γ₀`. -/
noncomputable def adaptiveGammaSeq (pen mse γ₀ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | t + 1 => adaptiveGammaStep pen mse (adaptiveGammaSeq pen mse γ₀ t)

/-- Base case of `adaptiveGammaSeq` at `t = 0`. -/
@[simp, grind =]
theorem adaptiveGammaSeq_zero (pen mse γ₀ : ℝ) : adaptiveGammaSeq pen mse γ₀ 0 = γ₀ := rfl

/-- Recursive step of `adaptiveGammaSeq` at `t + 1`. -/
@[simp, grind =]
theorem adaptiveGammaSeq_succ (pen mse γ₀ : ℝ) (t : ℕ) :
    adaptiveGammaSeq pen mse γ₀ (t + 1) =
      adaptiveGammaStep pen mse (adaptiveGammaSeq pen mse γ₀ t) := rfl

/-- Strict positivity of `adaptiveGammaSeq` for all `t : ℕ` whenever `0 < γ₀`. -/
theorem adaptiveGammaSeq_pos (pen mse : ℝ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (t : ℕ) :
    0 < adaptiveGammaSeq pen mse γ₀ t := by
  induction t with
  | zero => exact hγ₀
  | succ t ih =>
    rw [adaptiveGammaSeq_succ, adaptiveGammaStep_def]; split_ifs
    · positivity
    · exact ih

/-- One-step monotonicity of `adaptiveGammaSeq`: `γ_{t + 1} ≤ γ_t` whenever `0 ≤ γ₀`. -/
theorem adaptiveGammaSeq_antitone (pen mse : ℝ) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (t : ℕ) :
    adaptiveGammaSeq pen mse γ₀ (t + 1) ≤ adaptiveGammaSeq pen mse γ₀ t := by
  have hnonneg : 0 ≤ adaptiveGammaSeq pen mse γ₀ t := by
    rcases eq_or_lt_of_le hγ₀ with rfl | hpos
    · induction t with
      | zero => exact le_rfl
      | succ k ih => rw [adaptiveGammaSeq_succ, adaptiveGammaStep_def]; split_ifs <;> linarith
    · exact (adaptiveGammaSeq_pos pen mse hpos t).le
  rw [adaptiveGammaSeq_succ, adaptiveGammaStep_def]; split_ifs <;> linarith

/-- Global `Antitone` property of `adaptiveGammaSeq pen mse γ₀` for `0 ≤ γ₀`. -/
theorem antitone_adaptiveGammaSeq (pen mse : ℝ) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) :
    Antitone (adaptiveGammaSeq pen mse γ₀) :=
  antitone_nat_of_succ_le (adaptiveGammaSeq_antitone pen mse hγ₀)

/-- Exact power-of-four representation: for every `t : ℕ`, there exists `k ≤ t` such that
`adaptiveGammaSeq pen mse γ₀ t = γ₀ / (4 : ℝ) ^ k`. -/
theorem adaptiveGammaSeq_eq_div_four_pow (pen mse γ₀ : ℝ) (t : ℕ) :
    ∃ k : ℕ, k ≤ t ∧ adaptiveGammaSeq pen mse γ₀ t = γ₀ / (4 : ℝ) ^ k := by
  induction t with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ t ih =>
    rcases ih with ⟨k, hkt, hk⟩
    rw [adaptiveGammaSeq_succ, adaptiveGammaStep_def]; split_ifs
    · refine ⟨k + 1, Nat.succ_le_succ hkt, ?_⟩; rw [hk, pow_succ]; ring
    · exact ⟨k, Nat.le_succ_of_le hkt, hk⟩

private lemma adaptiveGammaSeq_eq_div_four_pow_of_lt (pen mse γ₀ : ℝ) (t : ℕ)
    (hlt : ∀ s < t, adaptiveGammaSeq pen mse γ₀ s * pen > mse) :
    adaptiveGammaSeq pen mse γ₀ t = γ₀ / (4 : ℝ) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht_lt : adaptiveGammaSeq pen mse γ₀ t * pen > mse := hlt t (Nat.lt_succ_self t)
    have ih' := ih fun s hs ↦ hlt s (Nat.lt_succ_of_lt hs)
    rw [adaptiveGammaSeq_succ, adaptiveGammaStep_def, ite_eq_left ht_lt, ih', pow_succ]; ring

/-- Finite termination of quartering: for any `0 < γ₀`, `0 < mse`, and `0 < pen`, there exists
`T : ℕ` such that `adaptiveGammaSeq pen mse γ₀ T * pen ≤ mse`. -/
theorem exists_adaptiveGamma_le_mse {pen mse γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) (hmse : 0 < mse) (hpen : 0 < pen) :
    ∃ T : ℕ, adaptiveGammaSeq pen mse γ₀ T * pen ≤ mse := by
  by_contra hall; push Not at hall
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt ((γ₀ * pen) / mse) (by norm_num : (1 : ℝ) < 4)
  have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ T := by positivity
  have hval := adaptiveGammaSeq_eq_div_four_pow_of_lt pen mse γ₀ T fun s _ ↦ hall s
  have hgt := hall T; rw [hval] at hgt
  have hmul1 : γ₀ * pen < (4 : ℝ) ^ T * mse := (div_lt_iff₀ hmse).mp hT
  have hmul2 : mse * (4 : ℝ) ^ T < γ₀ * pen := by
    have h := mul_lt_mul_of_pos_right hgt hpow_pos
    have hdiv : (γ₀ / (4 : ℝ) ^ T * pen) * (4 : ℝ) ^ T = γ₀ * pen := by
      field_simp [hpow_pos.ne']
    rwa [hdiv] at h
  linarith

/-- Synthetic 2-hidden-layer width-200 CVXR-Net / FICNN architecture taking 2D data `z ∈ ℝ²` and
a scalar label proposal `y ∈ ℝ` as input `(![z 0, z 1, y] : Fin 3 → ℝ)`. -/
abbrev SyntheticCvxrFicnn : Type := Optimization.Ficnn 3 1 (fun _ : Fin 2 ↦ 200)

/-- Global joint input convexity of `SyntheticCvxrFicnn` on `Fin 3 → ℝ` whenever inter-layer and
output weights satisfy `net.IsNonnegWeights`. -/
theorem syntheticCvxrFicnn_convexOn (net : SyntheticCvxrFicnn) (hW : net.IsNonnegWeights) :
    ConvexOn ℝ Set.univ (net.evalScalar Real.relu) :=
  net.convexOn_evalScalar_relu hW

/-- Label-argument convexity of `SyntheticCvxrFicnn`: even when input weights on the 2 data
coordinates `(z 0, z 1)` have arbitrary signs, whenever inter-layer and output weights satisfy
`net.IsNonnegWeights`, `y ↦ net.evalScalar Real.relu ![z 0, z 1, y]` is globally convex on `ℝ`. -/
theorem syntheticCvxrFicnn_convexOn_label (net : SyntheticCvxrFicnn) (hW : net.IsNonnegWeights)
    (z : Fin 2 → ℝ) :
    ConvexOn ℝ Set.univ (fun y : ℝ ↦ net.evalScalar Real.relu ![z 0, z 1, y]) := by
  have hconv := net.convexOn_evalScalar_relu hW
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hin : ![z 0, z 1, a * y₁ + b * y₂] = a • ![z 0, z 1, y₁] + b • ![z 0, z 1, y₂] := by
    ext i; fin_cases i
    · simp [smul_eq_mul, ← add_mul, hab]
    · simp [smul_eq_mul, ← add_mul, hab]
    · simp [smul_eq_mul]
  simpa only [smul_eq_mul, hin] using
    hconv.2 (Set.mem_univ ![z 0, z 1, y₁]) (Set.mem_univ ![z 0, z 1, y₂]) ha hb hab

/-- Label-argument monotonicity of `SyntheticCvxrFicnn` under nonnegative label-column input weights
and nonnegative inter-layer/output weights, regardless of the signs of data-coordinate weights. -/
theorem syntheticCvxrFicnn_monotone_label (net : SyntheticCvxrFicnn) (hW : net.IsNonnegWeights)
    (hLabel : (∀ i, 0 ≤ net.firstSkip i 2) ∧ (∀ l i, 0 ≤ net.interSkip l i 2) ∧
      (∀ i, 0 ≤ net.outSkip i 2)) (z : Fin 2 → ℝ) :
    Monotone (fun y : ℝ ↦ net.evalScalar Real.relu ![z 0, z 1, y]) := by
  intro y₁ y₂ hy
  have h0 : net.evalHidden Real.relu ![z 0, z 1, y₁] 0 ≤
      net.evalHidden Real.relu ![z 0, z 1, y₂] 0 := by
    intro i; simp only [Optimization.Ficnn.evalHidden_zero, Pi.add_apply]
    refine Real.relu_mono (add_le_add ?_ le_rfl)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [mul_le_mul_of_nonneg_left hy (hLabel.1 i)]
  have h1 : net.evalHidden Real.relu ![z 0, z 1, y₁] (0 : Fin 1).succ ≤
      net.evalHidden Real.relu ![z 0, z 1, y₂] (0 : Fin 1).succ := by
    intro i; simp only [Optimization.Ficnn.evalHidden_succ, Pi.add_apply]
    refine Real.relu_mono (add_le_add (add_le_add
      (Optimization.mulVec_mono_of_nonneg (hW.1 0) h0 i) ?_) le_rfl)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [mul_le_mul_of_nonneg_left hy (hLabel.2.1 0 i)]
  simp only [Optimization.Ficnn.evalScalar_def, Optimization.Ficnn.eval_apply,
    show Fin.last 1 = (0 : Fin 1).succ from rfl, Pi.add_apply]
  refine add_le_add (add_le_add (Optimization.mulVec_mono_of_nonneg hW.2 h1 0) ?_) le_rfl
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith [mul_le_mul_of_nonneg_left hy (hLabel.2.2 0)]

/-- Concrete `Fin 2` witness instantiating both `syntheticCvxrFicnn_convexOn` and
`syntheticCvxrFicnn_convexOn_label` with strictly negative data-coordinate weights on `(z 0, z 1)`,
strictly positive label-column weights on coordinate `2`, and nonnegative inter-layer/output
weights. -/
theorem exists_syntheticCvxrFicnn_fin2_witness :
    ∃ (net : SyntheticCvxrFicnn) (z : Fin 2 → ℝ),
      net.firstSkip 0 0 < 0 ∧ net.firstSkip 0 1 < 0 ∧ net.IsNonnegWeights ∧
      ((∀ i, 0 ≤ net.firstSkip i 2) ∧ (∀ l i, 0 ≤ net.interSkip l i 2) ∧
        (∀ i, 0 ≤ net.outSkip i 2)) ∧
      ConvexOn ℝ Set.univ (net.evalScalar Real.relu) ∧
      ConvexOn ℝ Set.univ (fun y : ℝ ↦ net.evalScalar Real.relu ![z 0, z 1, y]) ∧
      0 < net.evalScalar Real.relu ![z 0, z 1, 5] := by
  let S1 : Matrix (Fin 200) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 2 then 1 else -1
  let W2 : Matrix (Fin 200) (Fin 200) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let Wout : Matrix (Fin 1) (Fin 200) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let net : SyntheticCvxrFicnn :=
    { firstSkip := S1, firstBias := 0, interWeight := fun _ ↦ W2, interSkip := fun _ ↦ 0,
      interBias := fun _ ↦ 0, outWeight := Wout, outSkip := 0, outBias := 0 }
  have hW : net.IsNonnegWeights := by
    refine ⟨fun _ i j ↦ ?_, fun i j ↦ ?_⟩
    · simp only [net, W2, Matrix.of_apply]; split_ifs <;> norm_num
    · simp only [net, Wout, Matrix.of_apply]; split_ifs <;> norm_num
  have hLabel : (∀ i, 0 ≤ net.firstSkip i 2) ∧ (∀ l i, 0 ≤ net.interSkip l i 2) ∧
      (∀ i, 0 ≤ net.outSkip i 2) :=
    ⟨fun i ↦ by simp [net, S1], fun _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let z : Fin 2 → ℝ := ![1, 2]
  have hhid0 : ∀ i : Fin 200, net.evalHidden Real.relu ![z 0, z 1, 5] 0 i = 2 := fun i ↦ by
    rw [Optimization.Ficnn.evalHidden_zero]
    have hs1 : net.firstSkip = S1 := rfl
    have hb1 : net.firstBias = 0 := rfl
    rw [hs1, hb1]
    simp only [S1, z, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.zero_apply,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_zero]
    norm_num [Real.relu_def]
  have hhid1 : net.evalHidden Real.relu ![z 0, z 1, 5] (0 : Fin 1).succ 0 = 2 := by
    rw [Optimization.Ficnn.evalHidden_succ, show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl]
    have hw2 : net.interWeight 0 = W2 := rfl
    have hs2 : net.interSkip 0 = 0 := rfl
    have hb2 : net.interBias 0 = 0 := rfl
    rw [hw2, hs2, hb2]
    simp only [W2, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.zero_apply,
      Matrix.zero_apply, Fin.sum_univ_three, zero_mul, add_zero]
    rw [Finset.sum_eq_single (0 : Fin 200) (fun j _ hj ↦ by simp [hj]) (by simp), hhid0 0]
    norm_num [Real.relu_def]
  have hval : 0 < net.evalScalar Real.relu ![z 0, z 1, 5] := by
    rw [Optimization.Ficnn.evalScalar_def, Optimization.Ficnn.eval_apply,
      show Fin.last 1 = (0 : Fin 1).succ from rfl]
    have hw3 : net.outWeight = Wout := rfl
    have hs3 : net.outSkip = 0 := rfl
    have hb3 : net.outBias = 0 := rfl
    rw [hw3, hs3, hb3]
    simp only [Wout, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.zero_apply,
      Matrix.zero_apply, Fin.sum_univ_three, zero_mul, add_zero]
    rw [Finset.sum_eq_single (0 : Fin 200) (fun j _ hj ↦ by simp [hj]) (by simp), hhid1]
    norm_num
  exact ⟨net, z, by simp [net, S1], by simp [net, S1], hW, hLabel,
    syntheticCvxrFicnn_convexOn net hW,
    syntheticCvxrFicnn_convexOn_label net hW z, hval⟩

/-- Joint intended-domain pipeline witness instantiating partial layer convexification
(`dncf_partial_layer_convexification`), strong convexity of the DNCF, super-resolution, and
adversarial defense objectives (`strongConvexOn_dncfLoss_of_affine`,
`srLoss_strongConvexOn_of_affine`, `dncfDefenseLoss_strongConvexOn_of_affine`), identity
non-collapse (`dncfLoss_id_unique_minimizer`, `dncfLoss_id_noncollapse`, `dncfOptOutput`), and
adaptive quartering termination (`exists_adaptiveGamma_le_mse`) on a concrete 2-layer signed-lower /
nonnegative-upper ReLU network and `EuclideanSpace ℝ (Fin 2)` filtering data. -/
theorem exists_dncf_filtering_pipeline_witness :
    ∃ (net : Optimization.SeqNet (L := 2) (fun _ : Fin 3 ↦ 2))
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (GIs Is : EuclideanSpace ℝ (Fin 2)),
      ¬ net.IsNonneg ∧
      0 < Optimization.nonnegPenaltyL1 1 net.weightVec ∧
      Optimization.partialNonnegPenaltyL1 1
        (Optimization.SeqNet.weightIndicesFrom (fun _ : Fin 3 ↦ 2) 1) net.weightVec = 0 ∧
      (∀ i : Fin 2, ConvexOn ℝ Set.univ (fun u ↦ net.tailEval (fun _ ↦ Real.relu) 1 u i)) ∧
      StrongConvexOn Set.univ 2
        (dncfLoss (fun y ↦ A y + 0) GIs Is 1
          (fun u : EuclideanSpace ℝ (Fin 2) ↦
            ∑ i : Fin 2, net.tailEval (fun _ ↦ Real.relu) 1 u.ofLp i)) ∧
      StrongConvexOn Set.univ 2
        (srLoss A (fun y ↦ A y + 0) GIs Is 1 (fun _ ↦ 0)) ∧
      StrongConvexOn Set.univ 2
        (dncfDefenseLoss (fun y ↦ A y + 0) GIs Is 1) ∧
      (let yStar : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • Is + (1 / 2 : ℝ) • GIs
       IsMinOn (dncfLoss id GIs Is 1 0) Set.univ yStar ∧
         dncfOptOutput id Is yStar = yStar ∧
         yStar ≠ Is ∧
         gradient (dncfLoss id GIs Is 1 0) Is ≠ 0) ∧
      (∃ T : ℕ, adaptiveGammaSeq 1 1 4 T * 1 ≤ 1) := by
  let W0 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
  let W1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let net : Optimization.SeqNet (L := 2) (fun _ : Fin 3 ↦ 2) :=
    { weight := fun l ↦ match l with | 0 => W0 | 1 => W1
      bias := fun _ ↦ 0 }
  have hnot : ¬ net.IsNonneg := by
    intro hW
    have h11 : (0 : ℝ) ≤ net.weight 0 1 1 := (Optimization.SeqNet.isNonneg_iff net).mp hW 0 1 1
    simp only [net, W0, Matrix.of_apply, ↓reduceIte, one_ne_zero] at h11
    norm_num at h11
  have hpos : 0 < Optimization.nonnegPenaltyL1 1 net.weightVec := by
    rw [Optimization.nonnegPenaltyL1_def, one_mul]
    refine Optimization.negPartL1_pos_of_lt ⟨⟨0, 1, 1⟩, ?_⟩
    simp only [Optimization.SeqNet.weightVec_apply, net, W0, Matrix.of_apply, ↓reduceIte,
      one_ne_zero]
    norm_num
  have hpen : Optimization.partialNonnegPenaltyL1 1
      (Optimization.SeqNet.weightIndicesFrom (fun _ : Fin 3 ↦ 2) 1) net.weightVec = 0 := by
    rw [Optimization.partialNonnegPenaltyL1_eq_zero_iff (by norm_num)]
    rintro ⟨l, i, j⟩ hmem
    rw [Optimization.SeqNet.mem_weightIndicesFrom_iff] at hmem
    fin_cases l
    · simp at hmem
    · change 0 ≤ W1 i j
      simp only [W1, Matrix.of_apply]
      split_ifs <;> norm_num
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let GIs : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let Is : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  have hpart := dncf_partial_layer_convexification net (by norm_num : (0 : ℝ) < 1) 1 hpen
    (fun _ _ ↦ ⟨Optimization.convexOn_relu, Real.relu_mono⟩) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    GIs (by norm_num : (0 : ℝ) < 1) (convexOn_const 0 convex_univ)
  have htail : ∀ i : Fin 2,
      ConvexOn ℝ Set.univ (fun u ↦ net.tailEval (fun _ ↦ Real.relu) 1 u i) := hpart.2.1
  have hR : ConvexOn ℝ Set.univ
      (fun u : EuclideanSpace ℝ (Fin 2) ↦
        ∑ i : Fin 2, net.tailEval (fun _ ↦ Real.relu) 1 u.ofLp i) := by
    have h0 := convexOn_tailEval_euclid net 1 htail 0
    have h1 := convexOn_tailEval_euclid net 1 htail 1
    have heq : (fun u : EuclideanSpace ℝ (Fin 2) ↦
        ∑ i : Fin 2, net.tailEval (fun _ ↦ Real.relu) 1 u.ofLp i) =
        (fun u : EuclideanSpace ℝ (Fin 2) ↦ net.tailEval (fun _ ↦ Real.relu) 1 u.ofLp 0) +
        (fun u : EuclideanSpace ℝ (Fin 2) ↦ net.tailEval (fun _ ↦ Real.relu) 1 u.ofLp 1) := by
      ext u; simp [Fin.sum_univ_two]
    rw [heq]
    exact h0.add h1
  have hdncf_sc : StrongConvexOn Set.univ 2
      (dncfLoss (fun y ↦ A y + 0) GIs Is 1
        (fun u : EuclideanSpace ℝ (Fin 2) ↦
          ∑ i : Fin 2, net.tailEval (fun _ ↦ Real.relu) 1 u.ofLp i)) := by
    simpa using strongConvexOn_dncfLoss_of_affine A 0 GIs Is (by norm_num : (0 : ℝ) < 1) hR
  have hsr_sc : StrongConvexOn Set.univ 2 (srLoss A (fun y ↦ A y + 0) GIs Is 1 (fun _ ↦ 0)) := by
    simpa using srLoss_strongConvexOn_of_affine A A 0 GIs Is (by norm_num : (0 : ℝ) < 1)
      (convexOn_const 0 convex_univ)
  have hdef_sc : StrongConvexOn Set.univ 2 (dncfDefenseLoss (fun y ↦ A y + 0) GIs Is 1) := by
    simpa using dncfDefenseLoss_strongConvexOn_of_affine A 0 GIs Is (by norm_num : (0 : ℝ) < 1)
  have hne : GIs ≠ Is := by
    intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [GIs, Is] at hc
  have hid_min := dncfLoss_id_unique_minimizer GIs Is (by norm_num : (0 : ℝ) < 1)
  have hid_nc := dncfLoss_id_noncollapse hne (by norm_num : (0 : ℝ) < 1)
  have hid_opt := dncfOptOutput_id_minimizer_eq GIs Is (by norm_num : (0 : ℝ) < 1)
  have hmin_simpl :
      let yStar : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • Is + (1 / 2 : ℝ) • GIs
      IsMinOn (dncfLoss id GIs Is 1 0) Set.univ yStar ∧
        dncfOptOutput id Is yStar = yStar ∧
        yStar ≠ Is ∧
        gradient (dncfLoss id GIs Is 1 0) Is ≠ 0 := by
    have h12 : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
    refine ⟨?_, ?_, ?_, hid_nc.2.2.2.2⟩
    · simpa [h12] using hid_min.1
    · simpa [h12] using hid_opt.1
    · simpa [h12] using hid_nc.1
  have hgam : ∃ T : ℕ, adaptiveGammaSeq 1 1 4 T * 1 ≤ 1 :=
    exists_adaptiveGamma_le_mse (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1)
  exact ⟨net, A, GIs, Is, hnot, hpos, hpen, htail, hdncf_sc, hsr_sc, hdef_sc, hmin_simpl, hgam⟩

end Section6

end Papers.arxiv_2309_06724
