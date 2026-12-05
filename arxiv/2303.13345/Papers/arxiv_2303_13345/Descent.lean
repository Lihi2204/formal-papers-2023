module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexian Liu, Yan Ni, Hongwei Liu, Wumei Sun,
   "A new subspace minimization conjugate gradient method for unconstrained minimization",
   arXiv:2303.13345, https://arxiv.org/abs/2303.13345. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13345.Defs
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Descent Properties and Improved-Wolfe Zoutendijk Condition for SMCG

Exact directional inner-product formula, eigenvalue analysis of the symmetrized rank-2 operator,
coordinate-free descent and uniform-convexity sufficient-descent guarantees for the untruncated
safeguarded SMCG direction `smcgDir1`, and sound improved-Wolfe Zoutendijk summability results.

## Main declarations

- `Papers.arxiv_2303_13345.smcgDir0_inner_grad`: exact directional inner product
  `⟪g, smcgDir0 g s y τ⟫_ℝ`.
- `Papers.arxiv_2303_13345.smcgLambdaMin`, `smcgLambdaMin_def`, `smcgLambdaMin_pos`,
  `smcgLambdaMin_le_one`, `smcgLambdaMin_sq_eq`, `smcgLambdaMin_antitone_p`,
  `smcgLambdaMin_monotone_gamma`, `smcgLambdaMin_self_gt_half`, `smcgLambdaMin_self_ge_half`,
  `smcgLambdaMin_lower_of_le_mul_sq`, `smcgLambdaMin_mul_norm_sq_le_neg_inner_smcgDir0`:
  spectral lower-bound function and coordinate-free 2x2 quadratic form lower bound.
- `Papers.arxiv_2303_13345.smcgDir1_descent_le`, `smcgDir1_descent`,
  `smcgDir1_suffDesc_tauH`, `smcgDir1_suffDesc_tauH_lt`,
  `smcgDir1_suffDesc_strongConvex`, `smcgDir1_suffDesc_strongConvexOn`:
  descent and sufficient-descent theorems for `smcgDir1`.
- `Papers.arxiv_2303_13345.smcgRestartCond_gy_pos`: positive curvature under restart bounds.
- `Papers.arxiv_2303_13345.bddBelow_smcgLevelSet_of_isSMCGAssumption`,
  `improvedWolfe_alpha_lower`, `improvedWolfe_summable_neg_alpha_inner`,
  `improvedWolfe_zoutendijk`: sound improved-Wolfe step-length bound and Zoutendijk condition.

## Source correspondence

Read against `ProSMCG.tex` (arXiv:2303.13345v1):
- `\eqref{eq:g_k^T{d_k}}`, `\eqref{eq:lambdamin}`, `\label{LemmaSuffDesc}` (`\eqref{eq:Suffdier0}`,
  `\eqref{eq:strongconvex0}`, `\eqref{eq:Suffdier2}`), `\eqref{eq:gy>0}`,
  `\eqref{eq:alphabound}`, `\eqref{Zoutendijk condition}`.

## Formalization Notes

None for the untruncated direction and sound improved-Wolfe Zoutendijk lemmas
(`\eqref{eq:Suffdier0}` requires a nonzero gradient for strict inequality).
-/

namespace Papers.arxiv_2303_13345

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology

public section

section PrivateHelpers

private lemma left_ne_zero_of_inner_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s y : E} (hsy : 0 < ⟪s, y⟫_ℝ) : s ≠ 0 := by
  intro hs0
  rw [hs0, inner_zero_left] at hsy
  exact lt_irrefl 0 hsy

private lemma smcgDelta_pos_of_omegaBar_lt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g s : E} (hg : g ≠ 0) (hs : s ≠ 0)
    (hω : smcgOmegaBar g s < 1) : 0 < smcgDelta g s := by
  rw [smcgOmegaBar_def] at hω
  have hden : 0 < ‖g‖ ^ 2 * ‖s‖ ^ 2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hg)) (sq_pos_of_pos (norm_pos_iff.mpr hs))
  rw [div_lt_one hden] at hω
  rw [smcgDelta_def]
  linarith

end PrivateHelpers

section DirectionalInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact inner product `⟪g, smcgDir0 g s y τ⟫_ℝ` between the gradient and the bare projected
SMCG direction. -/
theorem smcgDir0_inner_grad {g s y : E} {τ : ℝ} (hg : g ≠ 0) (hs : s ≠ 0)
    (hω : smcgOmegaBar g s < 1) (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    ⟪g, smcgDir0 g s y τ⟫_ℝ =
      -‖g‖ ^ 2 + 2 * ⟪g, s⟫_ℝ * ⟪g, y⟫_ℝ / ⟪s, y⟫_ℝ -
        (τ + ‖y‖ ^ 2 / ⟪s, y⟫_ℝ) * (⟪g, s⟫_ℝ ^ 2 / ⟪s, y⟫_ℝ) := by
  have hΔ : smcgDelta g s ≠ 0 := (smcgDelta_pos_of_omegaBar_lt_one hg hs hω).ne'
  have hg2 : ‖g‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hg)).ne'
  rw [smcgDir0_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, smcgU_def, smcgV_def]
  field_simp [hΔ, hg2, hsy]
  ring

end DirectionalInnerProduct

section LambdaMin

/-- Smaller root `(p + γ - √((p + γ)^2 - 4γ)) / 2` governing the smallest eigenvalue of the
symmetrized rank-2 operator associated with `smcgDir0`. -/
noncomputable def smcgLambdaMin (p γ : ℝ) : ℝ :=
  (p + γ - Real.sqrt ((p + γ) ^ 2 - 4 * γ)) / 2

/-- Definitional unfolding of `smcgLambdaMin`. -/
theorem smcgLambdaMin_def (p γ : ℝ) :
    smcgLambdaMin p γ = (p + γ - Real.sqrt ((p + γ) ^ 2 - 4 * γ)) / 2 := by rfl

private lemma smcgLambdaMin_disc_nonneg {p γ : ℝ} (hp : 1 ≤ p) (hγ : 0 ≤ γ) :
    0 ≤ (p + γ) ^ 2 - 4 * γ := by
  have h : (p + γ) ^ 2 - 4 * γ = (p - γ) ^ 2 + 4 * γ * (p - 1) := by ring
  rw [h]
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  positivity

/-- Positivity of `smcgLambdaMin p γ` when `1 ≤ p` and `0 < γ`. -/
theorem smcgLambdaMin_pos {p γ : ℝ} (hp : 1 ≤ p) (hγ : 0 < γ) :
    0 < smcgLambdaMin p γ := by
  rw [smcgLambdaMin_def]
  have hdisc : (p + γ) ^ 2 - 4 * γ < (p + γ) ^ 2 := by linarith
  have hsq : Real.sqrt ((p + γ) ^ 2 - 4 * γ) < p + γ :=
    (Real.sqrt_lt' (by linarith)).mpr hdisc
  linarith

/-- Upper bound `smcgLambdaMin p γ ≤ 1` whenever `1 ≤ p`. -/
theorem smcgLambdaMin_le_one {p : ℝ} (γ : ℝ) (hp : 1 ≤ p) :
    smcgLambdaMin p γ ≤ 1 := by
  rw [smcgLambdaMin_def]
  have hsq : (p + γ - 2) ^ 2 ≤ (p + γ) ^ 2 - 4 * γ := by nlinarith
  have hle : p + γ - 2 ≤ Real.sqrt ((p + γ) ^ 2 - 4 * γ) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  linarith

/-- Quadratic identity satisfied by `smcgLambdaMin p γ` when `1 ≤ p` and `0 ≤ γ`. -/
theorem smcgLambdaMin_sq_eq {p γ : ℝ} (hp : 1 ≤ p) (hγ : 0 ≤ γ) :
    smcgLambdaMin p γ ^ 2 - (p + γ) * smcgLambdaMin p γ + γ = 0 := by
  rw [smcgLambdaMin_def]
  have hs : Real.sqrt ((p + γ) ^ 2 - 4 * γ) ^ 2 = (p + γ) ^ 2 - 4 * γ :=
    Real.sq_sqrt (smcgLambdaMin_disc_nonneg hp hγ)
  linear_combination hs / 4

private lemma smcgLambdaMin_eq_div {p γ : ℝ} (hp : 1 ≤ p) (hγ : 0 < γ) :
    smcgLambdaMin p γ = 2 * γ / (p + γ + Real.sqrt ((p + γ) ^ 2 - 4 * γ)) := by
  rw [smcgLambdaMin_def]
  have hden : 0 < p + γ + Real.sqrt ((p + γ) ^ 2 - 4 * γ) := by
    linarith [Real.sqrt_nonneg ((p + γ) ^ 2 - 4 * γ)]
  rw [eq_div_iff hden.ne']
  have hs : Real.sqrt ((p + γ) ^ 2 - 4 * γ) ^ 2 = (p + γ) ^ 2 - 4 * γ :=
    Real.sq_sqrt (smcgLambdaMin_disc_nonneg hp hγ.le)
  linear_combination -hs / 2

/-- Antitonicity of `smcgLambdaMin p γ` in `p` on `[1, ∞)` for `0 < γ`. -/
theorem smcgLambdaMin_antitone_p {p p' γ : ℝ} (hp : 1 ≤ p) (hpp' : p ≤ p') (hγ : 0 < γ) :
    smcgLambdaMin p' γ ≤ smcgLambdaMin p γ := by
  have hp' : 1 ≤ p' := hp.trans hpp'
  rw [smcgLambdaMin_eq_div hp hγ, smcgLambdaMin_eq_div hp' hγ]
  have hden_pos : 0 < p + γ + Real.sqrt ((p + γ) ^ 2 - 4 * γ) := by
    linarith [Real.sqrt_nonneg ((p + γ) ^ 2 - 4 * γ)]
  have hrad : (p + γ) ^ 2 - 4 * γ ≤ (p' + γ) ^ 2 - 4 * γ := by nlinarith
  have hsqrt : Real.sqrt ((p + γ) ^ 2 - 4 * γ) ≤ Real.sqrt ((p' + γ) ^ 2 - 4 * γ) :=
    Real.sqrt_le_sqrt hrad
  exact div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)

/-- Monotonicity of `smcgLambdaMin p γ` in `γ ≥ 0` when `1 ≤ p`. -/
theorem smcgLambdaMin_monotone_gamma {p γ γ' : ℝ} (hp : 1 ≤ p) (hγ : 0 ≤ γ)
    (hγγ' : γ ≤ γ') : smcgLambdaMin p γ ≤ smcgLambdaMin p γ' := by
  rw [smcgLambdaMin_def, smcgLambdaMin_def]
  set A := Real.sqrt ((p + γ) ^ 2 - 4 * γ)
  set B := Real.sqrt ((p + γ') ^ 2 - 4 * γ')
  have hγ' : 0 ≤ γ' := hγ.trans hγγ'
  have hA_sq : A ^ 2 = (p + γ) ^ 2 - 4 * γ :=
    Real.sq_sqrt (smcgLambdaMin_disc_nonneg hp hγ)
  have hB_sq : B ^ 2 = (p + γ') ^ 2 - 4 * γ' :=
    Real.sq_sqrt (smcgLambdaMin_disc_nonneg hp hγ')
  have hle_A : p + γ - 2 ≤ A :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  have hid : (A + (γ' - γ)) ^ 2 - B ^ 2 = 2 * (γ' - γ) * (A - (p + γ - 2)) := by
    linear_combination hA_sq - hB_sq
  have hdiff_nn : 0 ≤ (A + (γ' - γ)) ^ 2 - B ^ 2 := by
    rw [hid]
    exact mul_nonneg (by linarith) (by linarith)
  have hBA : B ≤ A + (γ' - γ) := by
    have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    by_contra! hlt
    nlinarith
  linarith

/-- Strict lower bound `1 / 2 < smcgLambdaMin p p` for all `1 ≤ p`. -/
theorem smcgLambdaMin_self_gt_half {p : ℝ} (hp : 1 ≤ p) : 1 / 2 < smcgLambdaMin p p := by
  have hp_pos : 0 < p := by linarith
  rw [smcgLambdaMin_eq_div hp hp_pos]
  have hlt : Real.sqrt ((p + p) ^ 2 - 4 * p) < 2 * p :=
    (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
  rw [lt_div_iff₀ (by linarith [Real.sqrt_nonneg ((p + p) ^ 2 - 4 * p)])]
  linarith

/-- Lower bound `1 / 2 ≤ smcgLambdaMin p p` for all `1 ≤ p`. -/
theorem smcgLambdaMin_self_ge_half {p : ℝ} (hp : 1 ≤ p) : 1 / 2 ≤ smcgLambdaMin p p :=
  (smcgLambdaMin_self_gt_half hp).le

/-- Uniform positive lower bound for `smcgLambdaMin p γ` whenever `1 ≤ p ≤ C * γ ^ 2` and
`0 < γ ≤ γ'`. -/
theorem smcgLambdaMin_lower_of_le_mul_sq {p γ γ' C : ℝ} (hp : 1 ≤ p) (hC : 0 < C)
    (hγ : 0 < γ) (hγγ' : γ ≤ γ') (hpC : p ≤ C * γ ^ 2) :
    0 < smcgLambdaMin (C * γ' ^ 2) (1 / Real.sqrt C) ∧
      smcgLambdaMin (C * γ' ^ 2) (1 / Real.sqrt C) ≤ smcgLambdaMin p γ := by
  have hsqrtC_pos : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hinv_pos : 0 < 1 / Real.sqrt C := one_div_pos.mpr hsqrtC_pos
  have hinv_le : 1 / Real.sqrt C ≤ γ := by
    have h1 : 1 ≤ C * γ ^ 2 := hp.trans hpC
    have hsq : (1 / Real.sqrt C) ^ 2 ≤ γ ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hC.le, div_le_iff₀ hC]
      linarith
    by_contra! hlt
    nlinarith
  have hCγ'_ge : 1 ≤ C * γ' ^ 2 := by
    have hγsq : γ ^ 2 ≤ γ' ^ 2 := by nlinarith
    exact hp.trans (hpC.trans (mul_le_mul_of_nonneg_left hγsq hC.le))
  have hp_le : p ≤ C * γ' ^ 2 :=
    hpC.trans (mul_le_mul_of_nonneg_left (by nlinarith) hC.le)
  refine ⟨smcgLambdaMin_pos hCγ'_ge hinv_pos, ?_⟩
  exact (smcgLambdaMin_antitone_p hp hp_le hinv_pos).trans
    (smcgLambdaMin_monotone_gamma hp hinv_pos.le hinv_le)

end LambdaMin

section QuadraticFormLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinate-free spectral lower bound on `-⟪g, smcgDir0 g s y τ⟫_ℝ` in terms of
`smcgLambdaMin (smcgP s y) (smcgGamma s y τ) * ‖g‖ ^ 2`. -/
theorem smcgLambdaMin_mul_norm_sq_le_neg_inner_smcgDir0 {g s y : E} {τ : ℝ}
    (hsy : 0 < ⟪s, y⟫_ℝ) (hτ : 0 < τ) (hg : g ≠ 0) (hω : smcgOmegaBar g s < 1) :
    smcgLambdaMin (smcgP s y) (smcgGamma s y τ) * ‖g‖ ^ 2 ≤ -⟪g, smcgDir0 g s y τ⟫_ℝ := by
  have hs : s ≠ 0 := left_ne_zero_of_inner_pos hsy
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  set u : E := ‖s‖⁻¹ • s
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs_pos.ne']
  have hu_sq : ⟪u, u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  set a : ℝ := ⟪g, u⟫_ℝ
  set gPerp : E := g - a • u
  set b : ℝ := ⟪y, u⟫_ℝ
  set yPerp : E := y - b • u
  have hgPerp_u : ⟪gPerp, u⟫_ℝ = 0 := by
    dsimp only [gPerp, a]
    rw [inner_sub_left, real_inner_smul_left, hu_sq, mul_one, sub_self]
  have hyPerp_u : ⟪yPerp, u⟫_ℝ = 0 := by
    dsimp only [yPerp, b]
    rw [inner_sub_left, real_inner_smul_left, hu_sq, mul_one, sub_self]
  have hu_gPerp : ⟪u, gPerp⟫_ℝ = 0 := by rw [real_inner_comm, hgPerp_u]
  have hu_yPerp : ⟪u, yPerp⟫_ℝ = 0 := by rw [real_inner_comm, hyPerp_u]
  have hgs : ⟪g, s⟫_ℝ = ‖s‖ * a := by
    dsimp only [a, u]
    rw [real_inner_smul_right, mul_inv_cancel_left₀ hs_pos.ne']
  have hsy_eq : ⟪s, y⟫_ℝ = ‖s‖ * b := by
    dsimp only [b, u]
    rw [real_inner_smul_right, mul_inv_cancel_left₀ hs_pos.ne', real_inner_comm]
  have hb_pos : 0 < b := by nlinarith [hsy, hsy_eq, hs_pos]
  have hg_eq : g = a • u + gPerp := (add_sub_cancel (a • u) g).symm
  have hy_eq : y = b • u + yPerp := (add_sub_cancel (b • u) y).symm
  have hg_sq : ‖g‖ ^ 2 = a ^ 2 + ‖gPerp‖ ^ 2 := by
    calc ‖g‖ ^ 2 = ‖a • u + gPerp‖ ^ 2 := by rw [← hg_eq]
      _ = ‖a • u‖ ^ 2 + 2 * ⟪a • u, gPerp⟫_ℝ + ‖gPerp‖ ^ 2 := norm_add_sq_real _ _
      _ = a ^ 2 + ‖gPerp‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm, one_pow, mul_one,
          real_inner_smul_left, hu_gPerp, mul_zero, mul_zero, add_zero]
  have hy_sq : ‖y‖ ^ 2 = b ^ 2 + ‖yPerp‖ ^ 2 := by
    calc ‖y‖ ^ 2 = ‖b • u + yPerp‖ ^ 2 := by rw [← hy_eq]
      _ = ‖b • u‖ ^ 2 + 2 * ⟪b • u, yPerp⟫_ℝ + ‖yPerp‖ ^ 2 := norm_add_sq_real _ _
      _ = b ^ 2 + ‖yPerp‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm, one_pow, mul_one,
          real_inner_smul_left, hu_yPerp, mul_zero, mul_zero, add_zero]
  have hgy_eq : ⟪g, y⟫_ℝ = a * b + ⟪gPerp, yPerp⟫_ℝ := by
    calc ⟪g, y⟫_ℝ = ⟪a • u + gPerp, b • u + yPerp⟫_ℝ := by rw [← hg_eq, ← hy_eq]
      _ = ⟪a • u, b • u⟫_ℝ + ⟪a • u, yPerp⟫_ℝ +
          (⟪gPerp, b • u⟫_ℝ + ⟪gPerp, yPerp⟫_ℝ) := by
        rw [inner_add_left, inner_add_right, inner_add_right]
      _ = a * b + ⟪gPerp, yPerp⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right, hu_sq, real_inner_smul_left,
          hu_yPerp, real_inner_smul_right, hgPerp_u]
        ring
  set p := smcgP s y
  set γ := smcgGamma s y τ
  have hp_eq : p = 1 + ‖yPerp‖ ^ 2 / b ^ 2 := by
    dsimp only [p]
    rw [smcgP_def, hy_sq, hsy_eq]
    field_simp [hs_pos.ne', hb_pos.ne']
  have hp1 : 1 ≤ p := one_le_smcgP hsy.ne'
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    rw [smcgGamma_def]
    positivity
  have hγ_eq : γ = τ * ‖s‖ / b := by
    dsimp only [γ]
    rw [smcgGamma_def, hsy_eq]
    field_simp [hs_pos.ne', hb_pos.ne']
  have hdir := smcgDir0_inner_grad hg hs hω hsy.ne' (τ := τ)
  have hquad_eq : -⟪g, smcgDir0 g s y τ⟫_ℝ =
      ‖gPerp‖ ^ 2 - 2 * (a / b) * ⟪gPerp, yPerp⟫_ℝ + (p + γ - 1) * a ^ 2 := by
    rw [hdir, hg_sq, hy_sq, hgs, hgy_eq, hsy_eq, hp_eq, hγ_eq]
    field_simp [hs_pos.ne', hb_pos.ne']
    ring
  rw [hquad_eq, hg_sq]
  set lam := smcgLambdaMin p γ
  have hlam_le : lam ≤ 1 := smcgLambdaMin_le_one γ hp1
  have hlam_sq : lam ^ 2 - (p + γ) * lam + γ = 0 := smcgLambdaMin_sq_eq hp1 hγ_pos.le
  rcases hlam_le.eq_or_lt with hlam1 | hlam_lt
  · have hp_one : p = 1 := by
      rw [hlam1] at hlam_sq
      linarith
    have hyPerp_zero : ‖yPerp‖ = 0 := by
      have hdiv : ‖yPerp‖ ^ 2 / b ^ 2 = 0 := by linarith [hp_eq, hp_one]
      have hsq : ‖yPerp‖ ^ 2 = 0 :=
        (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero 2 hb_pos.ne')
      exact sq_eq_zero_iff.mp hsq
    have hyPerp0 : yPerp = 0 := norm_eq_zero.mp hyPerp_zero
    have h1_le_γ : 1 ≤ γ := by
      have hdef : lam = (p + γ - Real.sqrt ((p + γ) ^ 2 - 4 * γ)) / 2 := smcgLambdaMin_def p γ
      have hsqrt_nn : 0 ≤ Real.sqrt ((p + γ) ^ 2 - 4 * γ) := Real.sqrt_nonneg _
      linarith
    rw [hlam1, hyPerp0, inner_zero_right, hp_one]
    nlinarith [sq_nonneg a]
  · have h1lam : 0 < 1 - lam := sub_pos.mpr hlam_lt
    have hcs : |⟪gPerp, yPerp⟫_ℝ| ≤ ‖gPerp‖ * ‖yPerp‖ := abs_real_inner_le_norm gPerp yPerp
    have hcross : 2 * (a / b) * ⟪gPerp, yPerp⟫_ℝ ≤ 2 * ‖gPerp‖ * (|a| * (‖yPerp‖ / b)) := by
      calc 2 * (a / b) * ⟪gPerp, yPerp⟫_ℝ
          ≤ |2 * (a / b) * ⟪gPerp, yPerp⟫_ℝ| := le_abs_self _
        _ = 2 * (|a| / b) * |⟪gPerp, yPerp⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_two, abs_div, abs_of_pos hb_pos]
        _ ≤ 2 * (|a| / b) * (‖gPerp‖ * ‖yPerp‖) := by
          gcongr
        _ = 2 * ‖gPerp‖ * (|a| * (‖yPerp‖ / b)) := by ring
    have hdiff_ge :
        (1 - lam) * ‖gPerp‖ ^ 2 - 2 * ‖gPerp‖ * (|a| * (‖yPerp‖ / b)) +
          (p + γ - 1 - lam) * a ^ 2 ≤
          ‖gPerp‖ ^ 2 - 2 * (a / b) * ⟪gPerp, yPerp⟫_ℝ + (p + γ - 1) * a ^ 2 -
            lam * (a ^ 2 + ‖gPerp‖ ^ 2) := by
      linarith
    have hquad_form_nn :
        0 ≤ (1 - lam) * ‖gPerp‖ ^ 2 - 2 * ‖gPerp‖ * (|a| * (‖yPerp‖ / b)) +
          (p + γ - 1 - lam) * a ^ 2 := by
      have hid :
          (1 - lam) *
            ((1 - lam) * ‖gPerp‖ ^ 2 - 2 * ‖gPerp‖ * (|a| * (‖yPerp‖ / b)) +
              (p + γ - 1 - lam) * a ^ 2) =
            ((1 - lam) * ‖gPerp‖ - |a| * (‖yPerp‖ / b)) ^ 2 := by
        have hrel : (1 - lam) * (p + γ - 1 - lam) = p - 1 := by linear_combination hlam_sq
        have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
        calc (1 - lam) *
              ((1 - lam) * ‖gPerp‖ ^ 2 - 2 * ‖gPerp‖ * (|a| * (‖yPerp‖ / b)) +
                (p + γ - 1 - lam) * a ^ 2)
            = (1 - lam) ^ 2 * ‖gPerp‖ ^ 2 -
                2 * ((1 - lam) * ‖gPerp‖) * (|a| * (‖yPerp‖ / b)) +
                ((1 - lam) * (p + γ - 1 - lam)) * a ^ 2 := by ring
          _ = (1 - lam) ^ 2 * ‖gPerp‖ ^ 2 -
                2 * ((1 - lam) * ‖gPerp‖) * (|a| * (‖yPerp‖ / b)) +
                (‖yPerp‖ / b) ^ 2 * |a| ^ 2 := by
            rw [hrel, hp_eq, ha2]
            field_simp [hb_pos.ne']
            ring
          _ = ((1 - lam) * ‖gPerp‖ - |a| * (‖yPerp‖ / b)) ^ 2 := by ring
      have hmul_nn :
          0 ≤ (1 - lam) *
            ((1 - lam) * ‖gPerp‖ ^ 2 - 2 * ‖gPerp‖ * (|a| * (‖yPerp‖ / b)) +
              (p + γ - 1 - lam) * a ^ 2) := by
        rw [hid]
        exact sq_nonneg _
      exact nonneg_of_mul_nonneg_right hmul_nn h1lam
    linarith

end QuadraticFormLowerBound

section DescentTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nonpositive directional derivative for `smcgDir1` under any positive scaling `τ > 0`
whenever `0 < ⟪s, y⟫_ℝ` and `ξ₁ < 1`. -/
theorem smcgDir1_descent_le_of_pos {k : ℕ} {g s y : E} {τ ξ₁ : ℝ}
    (hτ : 0 < τ) (hsy : 0 < ⟪s, y⟫_ℝ) (hξ : ξ₁ < 1) :
    ⟪g, smcgDir1 k g s y τ ξ₁⟫_ℝ ≤ 0 := by
  rw [smcgDir1_def]
  split_ifs with hcond
  · rw [inner_neg_right, real_inner_self_eq_norm_sq]
    exact neg_nonpos.mpr (sq_nonneg _)
  · by_cases hg : g = 0
    · rw [hg, inner_zero_left]
    · push Not at hcond
      have hω : smcgOmegaBar g s < 1 := hcond.2.trans_lt hξ
      have hs : s ≠ 0 := left_ne_zero_of_inner_pos hsy
      have hγ : 0 < smcgGamma s y τ := by
        rw [smcgGamma_def]
        exact div_pos (mul_pos hτ (sq_pos_of_pos (norm_pos_iff.mpr hs))) hsy
      have hlam : 0 < smcgLambdaMin (smcgP s y) (smcgGamma s y τ) :=
        smcgLambdaMin_pos (one_le_smcgP hsy.ne') hγ
      have hbound := smcgLambdaMin_mul_norm_sq_le_neg_inner_smcgDir0 hsy hτ hg hω
      have hnn : 0 ≤ smcgLambdaMin (smcgP s y) (smcgGamma s y τ) * ‖g‖ ^ 2 := by positivity
      linarith

/-- Strict descent property of `smcgDir1` for nonzero gradients under any positive scaling `τ > 0`
whenever `0 < ⟪s, y⟫_ℝ` and `ξ₁ < 1`. -/
theorem smcgDir1_descent_of_pos {k : ℕ} {g s y : E} {τ ξ₁ : ℝ}
    (hτ : 0 < τ) (hsy : 0 < ⟪s, y⟫_ℝ) (hξ : ξ₁ < 1) (hg : g ≠ 0) :
    ⟪g, smcgDir1 k g s y τ ξ₁⟫_ℝ < 0 := by
  rw [smcgDir1_def]
  split_ifs with hcond
  · rw [inner_neg_right, real_inner_self_eq_norm_sq]
    exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hg))
  · push Not at hcond
    have hω : smcgOmegaBar g s < 1 := hcond.2.trans_lt hξ
    have hs : s ≠ 0 := left_ne_zero_of_inner_pos hsy
    have hγ : 0 < smcgGamma s y τ := by
      rw [smcgGamma_def]
      exact div_pos (mul_pos hτ (sq_pos_of_pos (norm_pos_iff.mpr hs))) hsy
    have hlam : 0 < smcgLambdaMin (smcgP s y) (smcgGamma s y τ) :=
      smcgLambdaMin_pos (one_le_smcgP hsy.ne') hγ
    have hbound := smcgLambdaMin_mul_norm_sq_le_neg_inner_smcgDir0 hsy hτ hg hω
    have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    have hpos : 0 < smcgLambdaMin (smcgP s y) (smcgGamma s y τ) * ‖g‖ ^ 2 :=
      mul_pos hlam hg2
    linarith

/-- Nonpositive directional derivative for `smcgDir1` under any candidate scaling `choice`
whenever `0 < ⟪s, y⟫_ℝ` and `ξ₁ < 1`. -/
theorem smcgDir1_descent_le {k : ℕ} {g s y : E} (choice : TauChoice) {ξ₁ : ℝ}
    (hsy : 0 < ⟪s, y⟫_ℝ) (hξ : ξ₁ < 1) :
    ⟪g, smcgDir1 k g s y (smcgTau s y choice) ξ₁⟫_ℝ ≤ 0 :=
  smcgDir1_descent_le_of_pos (smcgTau_pos hsy choice) hsy hξ

/-- Strict descent property of `smcgDir1` for nonzero gradients under any candidate scaling
`choice` whenever `0 < ⟪s, y⟫_ℝ` and `ξ₁ < 1`. -/
theorem smcgDir1_descent {k : ℕ} {g s y : E} (choice : TauChoice) {ξ₁ : ℝ}
    (hsy : 0 < ⟪s, y⟫_ℝ) (hξ : ξ₁ < 1) (hg : g ≠ 0) :
    ⟪g, smcgDir1 k g s y (smcgTau s y choice) ξ₁⟫_ℝ < 0 :=
  smcgDir1_descent_of_pos (smcgTau_pos hsy choice) hsy hξ hg

/-- Strict sufficient-descent bound for `smcgDir1` with scaling `TauChoice.tauH` when `g ≠ 0`. -/
theorem smcgDir1_suffDesc_tauH_lt {k : ℕ} {g s y : E} {ξ₁ : ℝ}
    (hsy : 0 < ⟪s, y⟫_ℝ) (hξ : ξ₁ < 1) (hg : g ≠ 0) :
    ⟪g, smcgDir1 k g s y (smcgTau s y TauChoice.tauH) ξ₁⟫_ℝ < -(1 / 2) * ‖g‖ ^ 2 := by
  have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  rw [smcgDir1_def]
  split_ifs with hcond
  · rw [inner_neg_right, real_inner_self_eq_norm_sq]
    linarith
  · push Not at hcond
    have hω : smcgOmegaBar g s < 1 := hcond.2.trans_lt hξ
    have hτ : 0 < smcgTau s y TauChoice.tauH := smcgTau_pos hsy TauChoice.tauH
    have hbound := smcgLambdaMin_mul_norm_sq_le_neg_inner_smcgDir0 hsy hτ hg hω
    have hγ_eq : smcgGamma s y (smcgTau s y TauChoice.tauH) = smcgP s y := by
      rw [smcgGamma_def, smcgTau_tauH, smcgP_def]
      field_simp [hsy.ne']
    rw [hγ_eq] at hbound
    have hhalf : 1 / 2 < smcgLambdaMin (smcgP s y) (smcgP s y) :=
      smcgLambdaMin_self_gt_half (one_le_smcgP hsy.ne')
    nlinarith

/-- Unconditional sufficient-descent bound `⟪g, d⟫_ℝ ≤ -(1 / 2) * ‖g‖ ^ 2` for `smcgDir1`
with scaling `TauChoice.tauH` whenever `0 < ⟪s, y⟫_ℝ` and `ξ₁ < 1`. -/
theorem smcgDir1_suffDesc_tauH {k : ℕ} {g s y : E} {ξ₁ : ℝ}
    (hsy : 0 < ⟪s, y⟫_ℝ) (hξ : ξ₁ < 1) :
    ⟪g, smcgDir1 k g s y (smcgTau s y TauChoice.tauH) ξ₁⟫_ℝ ≤ -(1 / 2) * ‖g‖ ^ 2 := by
  by_cases hg : g = 0
  · rw [hg, inner_zero_left, norm_zero]
    ring_nf
    exact le_rfl
  · exact (smcgDir1_suffDesc_tauH_lt hsy hξ hg).le

/-- Uniform sufficient-descent property of `smcgDir1` across all scaling rules `TauChoice` for
Lipschitz-gradient strongly monotone objectives. -/
theorem smcgDir1_suffDesc_strongConvex {f : E → ℝ} {g : E → E} {μ L ξ₁ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hlip : TauCeti.HasLipschitzGrad L f g)
    (hstrong : ∀ u v : E, μ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ) (hξ : ξ₁ < 1) :
    ∃ c > 0, ∀ (k : ℕ) (xPrev xCurr : E) (choice : TauChoice),
      xCurr - xPrev ≠ 0 →
      let s := xCurr - xPrev
      let y := g xCurr - g xPrev
      ⟪g xCurr, smcgDir1 k (g xCurr) s y (smcgTau s y choice) ξ₁⟫_ℝ ≤ -c * ‖g xCurr‖ ^ 2 ∧
        (g xCurr ≠ 0 →
          ⟪g xCurr, smcgDir1 k (g xCurr) s y (smcgTau s y choice) ξ₁⟫_ℝ <
            -c * ‖g xCurr‖ ^ 2) := by
  let Pmax : ℝ := max (L ^ 2 / μ ^ 2) 1
  have hPmax : 1 ≤ Pmax := le_max_right _ _
  let cB : ℝ := smcgLambdaMin Pmax 1
  let c1 : ℝ := smcgLambdaMin Pmax (1 / L)
  have hcB_pos : 0 < cB := smcgLambdaMin_pos hPmax zero_lt_one
  have hc1_pos : 0 < c1 := smcgLambdaMin_pos hPmax (one_div_pos.mpr hL)
  let c : ℝ := (1 / 2 : ℝ) * min (1 / 2 : ℝ) (min cB c1)
  have hc_pos : 0 < c := by positivity
  have hc_lt_half : c < 1 / 2 := by
    have hle : min (1 / 2 : ℝ) (min cB c1) ≤ 1 / 2 := min_le_left _ _
    dsimp only [c]
    linarith
  have hc_lt_cB : c < cB := by
    have hle : min (1 / 2 : ℝ) (min cB c1) ≤ cB := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [c]
    linarith
  have hc_lt_c1 : c < c1 := by
    have hle : min (1 / 2 : ℝ) (min cB c1) ≤ c1 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [c]
    linarith
  refine ⟨c, hc_pos, fun k xPrev xCurr choice hs_ne ↦ ?_⟩
  dsimp only
  set s : E := xCurr - xPrev
  set y : E := g xCurr - g xPrev
  have hs_sq_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
  have hsy_lb : μ * ‖s‖ ^ 2 ≤ ⟪s, y⟫_ℝ := by
    rw [real_inner_comm]
    exact hstrong xCurr xPrev
  have hsy_pos : 0 < ⟪s, y⟫_ℝ := lt_of_lt_of_le (mul_pos hμ hs_sq_pos) hsy_lb
  have hy_lip : ‖y‖ ≤ L * ‖s‖ := hlip.lipschitz xCurr xPrev
  have hsy_ub : ⟪s, y⟫_ℝ ≤ L * ‖s‖ ^ 2 := by
    calc ⟪s, y⟫_ℝ ≤ ‖s‖ * ‖y‖ := real_inner_le_norm s y
      _ ≤ ‖s‖ * (L * ‖s‖) := mul_le_mul_of_nonneg_left hy_lip (norm_nonneg s)
      _ = L * ‖s‖ ^ 2 := by ring
  have hp_ge : 1 ≤ smcgP s y := one_le_smcgP hsy_pos.ne'
  have hp_le : smcgP s y ≤ Pmax := by
    have hnum : ‖y‖ ^ 2 * ‖s‖ ^ 2 ≤ (L * ‖s‖) ^ 2 * ‖s‖ ^ 2 := by
      gcongr
    have hden : (μ * ‖s‖ ^ 2) ^ 2 ≤ ⟪s, y⟫_ℝ ^ 2 := by
      gcongr
    have hp_bound : smcgP s y ≤ L ^ 2 / μ ^ 2 := by
      rw [smcgP_def, div_le_div_iff₀ (sq_pos_of_pos hsy_pos) (sq_pos_of_pos hμ)]
      calc ‖y‖ ^ 2 * ‖s‖ ^ 2 * μ ^ 2
          ≤ (L * ‖s‖) ^ 2 * ‖s‖ ^ 2 * μ ^ 2 := by
            exact mul_le_mul_of_nonneg_right hnum (sq_nonneg μ)
        _ = L ^ 2 * (μ * ‖s‖ ^ 2) ^ 2 := by ring
        _ ≤ L ^ 2 * ⟪s, y⟫_ℝ ^ 2 := by
            exact mul_le_mul_of_nonneg_left hden (sq_nonneg L)
    exact hp_bound.trans (le_max_left _ _)
  have hstrict : ∀ hg : g xCurr ≠ 0,
      ⟪g xCurr, smcgDir1 k (g xCurr) s y (smcgTau s y choice) ξ₁⟫_ℝ < -c * ‖g xCurr‖ ^ 2 := by
    intro hg
    have hg2 : 0 < ‖g xCurr‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    cases choice with
    | tauH =>
      have htauH := smcgDir1_suffDesc_tauH_lt (k := k) hsy_pos hξ hg
      nlinarith
    | tauB =>
      rw [smcgDir1_def]
      split_ifs with hcond
      · rw [inner_neg_right, real_inner_self_eq_norm_sq]
        nlinarith
      · push Not at hcond
        have hω : smcgOmegaBar (g xCurr) s < 1 := hcond.2.trans_lt hξ
        have hτ : 0 < smcgTau s y TauChoice.tauB := smcgTau_pos hsy_pos TauChoice.tauB
        have hbound := smcgLambdaMin_mul_norm_sq_le_neg_inner_smcgDir0 hsy_pos hτ hg hω
        have hγ_eq : smcgGamma s y (smcgTau s y TauChoice.tauB) = 1 := by
          rw [smcgGamma_def, smcgTau_tauB]
          field_simp [hsy_pos.ne']
        rw [hγ_eq] at hbound
        have hlam_ge : cB ≤ smcgLambdaMin (smcgP s y) 1 :=
          smcgLambdaMin_antitone_p hp_ge hp_le zero_lt_one
        nlinarith
    | tauOne =>
      rw [smcgDir1_def]
      split_ifs with hcond
      · rw [inner_neg_right, real_inner_self_eq_norm_sq]
        nlinarith
      · push Not at hcond
        have hω : smcgOmegaBar (g xCurr) s < 1 := hcond.2.trans_lt hξ
        have hτ : 0 < smcgTau s y TauChoice.tauOne := smcgTau_pos hsy_pos TauChoice.tauOne
        have hbound := smcgLambdaMin_mul_norm_sq_le_neg_inner_smcgDir0 hsy_pos hτ hg hω
        have hγ_lb : 1 / L ≤ smcgGamma s y (smcgTau s y TauChoice.tauOne) := by
          rw [smcgGamma_def, smcgTau_tauOne, one_mul, div_le_div_iff₀ hL hsy_pos]
          linarith [hsy_ub]
        have hlam_ge :
            c1 ≤ smcgLambdaMin (smcgP s y) (smcgGamma s y (smcgTau s y TauChoice.tauOne)) :=
          (smcgLambdaMin_antitone_p hp_ge hp_le (one_div_pos.mpr hL)).trans
            (smcgLambdaMin_monotone_gamma hp_ge (one_div_pos.mpr hL).le hγ_lb)
        nlinarith
  refine ⟨?_, hstrict⟩
  by_cases hg : g xCurr = 0
  · rw [hg, inner_zero_left, norm_zero]
    ring_nf
    exact le_rfl
  · exact (hstrict hg).le

/-- Uniform sufficient-descent property of `smcgDir1` for strongly convex `L`-smooth objectives
(`StrongConvexOn Set.univ μ f`). -/
theorem smcgDir1_suffDesc_strongConvexOn {f : E → ℝ} {g : E → E} {μ L ξ₁ : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : StrongConvexOn univ μ f)
    (hlip : TauCeti.HasLipschitzGrad L f g) (hξ : ξ₁ < 1) :
    ∃ c > 0, ∀ (k : ℕ) (xPrev xCurr : E) (choice : TauChoice),
      xCurr - xPrev ≠ 0 →
      let s := xCurr - xPrev
      let y := g xCurr - g xPrev
      ⟪g xCurr, smcgDir1 k (g xCurr) s y (smcgTau s y choice) ξ₁⟫_ℝ ≤ -c * ‖g xCurr‖ ^ 2 ∧
        (g xCurr ≠ 0 →
          ⟪g xCurr, smcgDir1 k (g xCurr) s y (smcgTau s y choice) ξ₁⟫_ℝ <
            -c * ‖g xCurr‖ ^ 2) :=
  smcgDir1_suffDesc_strongConvex hμ hL hlip
    (TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hconv hlip.hasFDerivAt) hξ

/-- Strict positivity of `⟪g, g - gPrev⟫_ℝ` under `smcgRestartCond` with `η₂ < 1` and `g ≠ 0`. -/
theorem smcgRestartCond_gy_pos {g gPrev : E} {η₁ η₂ : ℝ} (hg : g ≠ 0) (hη₂ : η₂ < 1)
    (hr : smcgRestartCond g gPrev η₁ η₂) : 0 < ⟪g, g - gPrev⟫_ℝ := by
  have h1 := (smcgRestartCond_gy_bounds hg hr).1
  have hpos : 0 < (1 - η₂) * ‖g‖ ^ 2 :=
    mul_pos (sub_pos.mpr hη₂) (sq_pos_of_pos (norm_pos_iff.mpr hg))
  have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  rw [le_div_iff₀ hg2] at h1
  linarith

end DescentTheorems

section ImprovedWolfeZoutendijk

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lower bound on the objective image `f '' smcgLevelSet f x₀ ηBar` under `IsSMCGAssumption`. -/
theorem bddBelow_smcgLevelSet_of_isSMCGAssumption {f : E → ℝ} {g : E → E} {x₀ : E}
    {ηBar : ℕ → ℝ} {L : ℝ} (hSMCG : IsSMCGAssumption f g x₀ ηBar L) :
    BddBelow (f '' smcgLevelSet f x₀ ηBar) := by
  rw [isSMCGAssumption_iff] at hSMCG
  rcases hSMCG with ⟨_, hηpos, hηsum, hbdd, hL, hlip⟩
  have htsum_nn : 0 ≤ ∑' k : ℕ, ηBar k := tsum_nonneg fun k ↦ (hηpos k).le
  have hx₀_mem : x₀ ∈ smcgLevelSet f x₀ ηBar := by
    rw [mem_smcgLevelSet_iff]
    linarith
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M : ℝ := max R 0
  have hx₀_norm : ‖x₀‖ ≤ M := (hR x₀ hx₀_mem).trans (le_max_left R 0)
  refine ⟨f x₀ - ‖g x₀‖ * (2 * M) - L / 2 * (2 * M) ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hsand := (abs_le.mp (hlip.abs_sub_sub_inner_le x₀ x)).1
  have hdist : ‖x - x₀‖ ≤ 2 * M := by
    calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
      _ ≤ M + M := add_le_add ((hR x hx).trans (le_max_left R 0)) hx₀_norm
      _ = 2 * M := by ring
  have hinner : -‖g x₀‖ * (2 * M) ≤ ⟪g x₀, x - x₀⟫_ℝ := by
    have hcs := (abs_le.mp (abs_real_inner_le_norm (g x₀) (x - x₀))).1
    have hmul : ‖g x₀‖ * ‖x - x₀‖ ≤ ‖g x₀‖ * (2 * M) :=
      mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
    linarith
  have hquad : L / 2 * ‖x - x₀‖ ^ 2 ≤ L / 2 * (2 * M) ^ 2 := by
    have hsq : ‖x - x₀‖ ^ 2 ≤ (2 * M) ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
    exact mul_le_mul_of_nonneg_left hsq (by linarith)
  linarith

/-- Improved-Wolfe step-length lower bound `-(1 - σ) * ⟪g x, d⟫_ℝ / (L * ‖d‖ ^ 2) ≤ α` for any
descent direction `⟪g x, d⟫_ℝ < 0` and `L`-Lipschitz gradient field `g`. -/
theorem improvedWolfe_alpha_lower {f : E → ℝ} {g : E → E} {x d : E} {α ε δ σ ηBar L : ℝ}
    (hwolfe : IsImprovedWolfeStep f g x d α ε δ σ ηBar)
    (hlip : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    (hdesc : ⟪g x, d⟫_ℝ < 0) :
    -(1 - σ) * ⟪g x, d⟫_ℝ / (L * ‖d‖ ^ 2) ≤ α := by
  rw [isImprovedWolfeStep_iff] at hwolfe
  rcases hwolfe with ⟨hα, _, hcurv⟩
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, inner_zero_right] at hdesc
    exact lt_irrefl 0 hdesc
  have hdn_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hdn_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hdn_pos
  have hdiff_inner : -(1 - σ) * ⟪g x, d⟫_ℝ ≤ ⟪g (x + α • d) - g x, d⟫_ℝ := by
    rw [inner_sub_left]
    linarith
  have hcs : ⟪g (x + α • d) - g x, d⟫_ℝ ≤ ‖g (x + α • d) - g x‖ * ‖d‖ :=
    real_inner_le_norm _ _
  have hlip_step : ‖g (x + α • d) - g x‖ ≤ L * (α * ‖d‖) := by
    have h := hlip.lipschitz (x + α • d) x
    rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα.le] at h
  have hlip_d : ‖g (x + α • d) - g x‖ * ‖d‖ ≤ α * (L * ‖d‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hlip_step hdn_pos.le
    linarith [show L * (α * ‖d‖) * ‖d‖ = α * (L * ‖d‖ ^ 2) by ring]
  rw [div_le_iff₀ (mul_pos hL hdn_sq_pos)]
  linarith

/-- Summability of `-α k * ⟪g (x k), d k⟫_ℝ` under `IsSMCGAssumption` and improved-Wolfe
steps along descent directions. -/
theorem improvedWolfe_summable_neg_alpha_inner {f : E → ℝ} {g : E → E} {x d : ℕ → E}
    {α ηBar : ℕ → ℝ} {ε δ σ L : ℝ}
    (hSMCG : IsSMCGAssumption f g (x 0) ηBar L) (hδ : 0 < δ)
    (hstep : ∀ k, x (k + 1) = x k + α k • d k)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ < 0)
    (hwolfe : ∀ k, IsImprovedWolfeStep f g (x k) (d k) (α k) ε δ σ (ηBar k)) :
    Summable (fun k ↦ -α k * ⟪g (x k), d k⟫_ℝ) := by
  have hSMCG' := hSMCG
  rw [isSMCGAssumption_iff] at hSMCG'
  rcases hSMCG' with ⟨_, hηpos, hηsum, _, _, _⟩
  have hmem : ∀ k, x k ∈ smcgLevelSet f (x 0) ηBar :=
    mem_smcgLevelSet_of_improvedWolfe hstep hδ.le (fun k ↦ (hηpos k).le) hηsum
      (fun k ↦ (hdesc k).le) hwolfe
  obtain ⟨B, hB⟩ := bddBelow_smcgLevelSet_of_isSMCGAssumption hSMCG
  have hterm_nn : ∀ k, 0 ≤ -α k * ⟪g (x k), d k⟫_ℝ := fun k ↦ by
    have hα := (isImprovedWolfeStep_iff _ _ _ _ _ _ _ _ _).mp (hwolfe k) |>.1
    have hd := (hdesc k).le
    nlinarith
  refine summable_of_sum_range_le hterm_nn (c := (f (x 0) - B + ∑' k : ℕ, ηBar k) / δ) fun N ↦ ?_
  have hstep_le : ∀ k, δ * (-α k * ⟪g (x k), d k⟫_ℝ) ≤ f (x k) - f (x (k + 1)) + ηBar k := by
    intro k
    have harm := ((isImprovedWolfeStep_iff _ _ _ _ _ _ _ _ _).mp (hwolfe k)).2.1
    have hmin := harm.trans (add_le_add_right (min_le_right _ _) _)
    rw [hstep k]
    linarith
  have hsum :
      δ * ∑ k ∈ Finset.range N, (-α k * ⟪g (x k), d k⟫_ℝ) ≤
        f (x 0) - f (x N) + ∑ k ∈ Finset.range N, ηBar k := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range N, δ * (-α k * ⟪g (x k), d k⟫_ℝ)
        ≤ ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1)) + ηBar k) :=
          Finset.sum_le_sum fun k _ ↦ hstep_le k
      _ = ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) + ∑ k ∈ Finset.range N, ηBar k :=
          Finset.sum_add_distrib
      _ = f (x 0) - f (x N) + ∑ k ∈ Finset.range N, ηBar k := by
          rw [Finset.sum_range_sub' (fun k ↦ f (x k)) N]
  have hBN : B ≤ f (x N) := hB ⟨x N, hmem N, rfl⟩
  have hη_le : ∑ k ∈ Finset.range N, ηBar k ≤ ∑' k : ℕ, ηBar k :=
    hηsum.sum_le_tsum (Finset.range N) (fun k _ ↦ (hηpos k).le)
  rw [le_div_iff₀ hδ]
  linarith

/-- Improved-Wolfe Zoutendijk condition `Summable (fun k ↦ ⟪g (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2)`
under `IsSMCGAssumption` and descent improved-Wolfe steps with `0 < δ` and `σ < 1`. -/
theorem improvedWolfe_zoutendijk {f : E → ℝ} {g : E → E} {x d : ℕ → E}
    {α ηBar : ℕ → ℝ} {ε δ σ L : ℝ}
    (hSMCG : IsSMCGAssumption f g (x 0) ηBar L) (hδ : 0 < δ) (hσ : σ < 1)
    (hstep : ∀ k, x (k + 1) = x k + α k • d k)
    (hdesc : ∀ k, ⟪g (x k), d k⟫_ℝ < 0)
    (hwolfe : ∀ k, IsImprovedWolfeStep f g (x k) (d k) (α k) ε δ σ (ηBar k)) :
    Summable (fun k ↦ ⟪g (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2) := by
  have hSMCG' := hSMCG
  rw [isSMCGAssumption_iff] at hSMCG'
  rcases hSMCG' with ⟨_, _, _, _, hL, hlip⟩
  have hsum_neg := improvedWolfe_summable_neg_alpha_inner hSMCG hδ hstep hdesc hwolfe
  have hc_pos : 0 < (1 - σ) / L := div_pos (sub_pos.mpr hσ) hL
  have hdom : ∀ k,
      ((1 - σ) / L) * (⟪g (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2) ≤ -α k * ⟪g (x k), d k⟫_ℝ := by
    intro k
    have hα_lb := improvedWolfe_alpha_lower (hwolfe k) hlip hL (hdesc k)
    have hneg_desc : 0 ≤ -⟪g (x k), d k⟫_ℝ := neg_nonneg.mpr (hdesc k).le
    have hmul := mul_le_mul_of_nonneg_left hα_lb hneg_desc
    have hlhs : -⟪g (x k), d k⟫_ℝ * (-(1 - σ) * ⟪g (x k), d k⟫_ℝ / (L * ‖d k‖ ^ 2)) =
        ((1 - σ) / L) * (⟪g (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2) := by
      ring
    linarith
  have hsum_scaled : Summable (fun k ↦ ((1 - σ) / L) * (⟪g (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2)) :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity) hdom hsum_neg
  have heq : (fun k ↦ ⟪g (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2) =
      fun k ↦ ((1 - σ) / L)⁻¹ * (((1 - σ) / L) * (⟪g (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2)) := by
    ext k
    field_simp [hc_pos.ne']
  rw [heq]
  exact hsum_scaled.mul_left _

end ImprovedWolfeZoutendijk

end

end Papers.arxiv_2303_13345
