module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Robert M. Gower, Michael
   Ulbrich, "A Stochastic Proximal Polyak Step Size", arXiv:2301.04935 (v2),
   https://arxiv.org/abs/2301.04935v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04935.Defs
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Stochastic Framework, Continuity, Measurability, and Expectation Calculus for `ProxSPS`

Stochastic foundations for `ProxSPS` on separable real Hilbert spaces:

* Parametric proximal step map `proxStepParam` and its continuity (`continuous_proxStepParam`)
  under `IsPhiAssum lam φ` and `0 < α`.
* Finite-prefix representation `proxSPSPrefixIter` of `proxSPSIter`, joint and sample-path
  measurability (`measurable_proxSPSPrefixIter`, `measurable_proxSPSIter`), and independence of
  iterate `x^k` from the fresh sample `S k` (`indepFun_proxSPSIter_sample`) under mutually
  independent sampling.
* Bounded stochastic gradient variance (`HasGradNoise`) and Fubini / product-measure expectation
  identities for independent random variables (`integral_comp_indepFun_eq`,
  `integrable_and_integral_gradNoise_le_of_indepFun`).
* Product probability measure `uniformIterateMeasure` modeling a uniformly sampled iterate over
  `Fin K` and its expectation identity (`integral_uniformIterate`).

## Main declarations

* `Papers.arxiv_2301_04935.proxStepParam`,
  `Papers.arxiv_2301_04935.continuous_proxStepParam`
* `Papers.arxiv_2301_04935.proxSPSPrefixIter`,
  `Papers.arxiv_2301_04935.measurable_proxSPSPrefixIter`,
  `Papers.arxiv_2301_04935.measurable_proxSPSIter`,
  `Papers.arxiv_2301_04935.indepFun_proxSPSIter_sample`
* `Papers.arxiv_2301_04935.HasGradNoise`,
  `Papers.arxiv_2301_04935.integral_comp_indepFun_eq`,
  `Papers.arxiv_2301_04935.integrable_and_integral_gradNoise_le_of_indepFun`
* `Papers.arxiv_2301_04935.uniformIterateMeasure`,
  `Papers.arxiv_2301_04935.integral_uniformIterate`

## Source correspondence

Fabian Schaipp, Robert M. Gower, and Michael Ulbrich, *"A Stochastic Proximal Polyak Step Size"*,
`arXiv:2301.04935v2`: Section 2 (`assum:inf-samples`), Section 4 (`alg:proxsps-general`), and
Section 4.3 (`asum:phi`, `asum:gradient-noise`, `eqn:asum-noise-reg`, and uniformly sampled
iterate expectations).

## Formalization Notes

None.

## Axioms

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_04935

noncomputable section

/-! ### Continuity of the parametric `ProxSPS` step -/

section ProxStepContinuity

/-- Parametric single-step `ProxSPS` update sending `(x, f, g, c)` to the proximal operator of
`y ↦ max (f + ⟪g, y - x⟫) c + φ y` at `x` with step size `α`. -/
def proxStepParam {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → EReal) (α : ℝ) (p : E × ℝ × E × ℝ) : E :=
  VariationalAnalysis.proximalOp
    (fun y ↦ ((max (p.2.1 + ⟪p.2.2.1, y - p.1⟫) p.2.2.2 : ℝ) : EReal) + φ y)
    (Real.toNNReal α) p.1

/-- Defining formula for `proxStepParam`. -/
theorem proxStepParam_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → EReal) (α : ℝ) (p : E × ℝ × E × ℝ) :
    proxStepParam φ α p =
      VariationalAnalysis.proximalOp
        (fun y ↦ ((max (p.2.1 + ⟪p.2.2.1, y - p.1⟫) p.2.2.2 : ℝ) : EReal) + φ y)
        (Real.toNNReal α) p.1 := rfl

/-- `proxSPSNext` factors through `proxStepParam`. -/
theorem proxSPSNext_eq_proxStepParam {E 𝒮 : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (fLoss : E → 𝒮 → ℝ) (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ)
    (φ : E → EReal) (α : ℝ) (x : E) (s : 𝒮) :
    proxSPSNext fLoss gSel C φ α x s =
      proxStepParam φ α (x, fLoss x s, gSel x s, C s) := by
  rw [proxSPSNext_def, proxStepParam_def]
  congr 1

private lemma prod4_dist_le {E : Type*} [NormedAddCommGroup E] (q₂ q₁ : E × ℝ × E × ℝ) :
    ‖q₂.1 - q₁.1‖ ≤ dist q₂ q₁ ∧ |q₂.2.1 - q₁.2.1| ≤ dist q₂ q₁ ∧
      ‖q₂.2.2.1 - q₁.2.2.1‖ ≤ dist q₂ q₁ ∧ |q₂.2.2.2 - q₁.2.2.2| ≤ dist q₂ q₁ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  · rw [← Real.dist_eq, Prod.dist_eq (x := q₂), Prod.dist_eq (x := q₂.2)]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [← dist_eq_norm, Prod.dist_eq (x := q₂), Prod.dist_eq (x := q₂.2),
      Prod.dist_eq (x := q₂.2.2)]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [← Real.dist_eq, Prod.dist_eq (x := q₂), Prod.dist_eq (x := q₂.2),
      Prod.dist_eq (x := q₂.2.2)]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

section ContinuityProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_affine_minorant_of_isPhiAssum {lam : ℝ} {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) :
    ∃ (ℓ : E →L[ℝ] ℝ) (c₀ : ℝ), ∀ y : E, ((ℓ y + c₀ : ℝ) : EReal) ≤ φ y := by
  let t : ℝ := if φ 0 = ⊤ then 0 else (φ 0).toReal - 1
  have ht : (t : EReal) < φ 0 := by
    by_cases h0 : φ 0 = ⊤
    · simp [t, h0]
    · simp only [t, h0, ↓reduceIte]
      exact (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq
        (EReal.coe_toReal h0 (hφ.isProper.ne_bot 0))
  obtain ⟨ℓ, c₀, hle, _⟩ :=
    TauCeti.exists_affine_le_of_lt hφ.convex_epigraph hφ.lsc hφ.isProper.ne_bot ht
  exact ⟨ℓ, c₀, hle⟩

private lemma proxStepParam_eq_proxSPSNext_unit (φ : E → EReal) (α : ℝ) (q : E × ℝ × E × ℝ) :
    proxStepParam φ α q =
      proxSPSNext (fun _ (_ : Unit) ↦ q.2.1) (fun _ _ ↦ q.2.2.1) (fun _ ↦ q.2.2.2) φ α q.1 () :=
  (proxSPSNext_eq_proxStepParam (fun _ (_ : Unit) ↦ q.2.1) (fun _ _ ↦ q.2.2.1)
    (fun _ ↦ q.2.2.2) φ α q.1 ()).symm

section CompleteContinuity

variable [CompleteSpace E]

private lemma apply_proxStepParam_ne_top {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {α : ℝ} (hα : 0 < α) (q : E × ℝ × E × ℝ) : φ (proxStepParam φ α q) ≠ ⊤ := by
  rw [proxStepParam_eq_proxSPSNext_unit]
  exact apply_proxSPSNext_ne_top _ _ _ hφ hα q.1 ()

private lemma toReal_model_proxStepParam_add_le {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {α : ℝ} (hα : 0 < α) (q : E × ℝ × E × ℝ) {y : E} (hy : φ y ≠ ⊤) :
    let p := proxStepParam φ α q
    max (q.2.1 + ⟪q.2.2.1, p - q.1⟫) q.2.2.2 + (φ p).toReal +
        α⁻¹ * ⟪q.1 - p, y - p⟫ + (lam / 2) * ‖y - p‖ ^ 2 ≤
      max (q.2.1 + ⟪q.2.2.1, y - q.1⟫) q.2.2.2 + (φ y).toReal := by
  intro p
  have hp_top : φ p ≠ ⊤ := apply_proxStepParam_ne_top hφ hα q
  have hle := toReal_psiModel_proxSPSNext_add_le
    (fun _ (_ : Unit) ↦ q.2.1) (fun _ _ ↦ q.2.2.1) (fun _ ↦ q.2.2.2) hφ hα q.1 () hy
  rw [← proxStepParam_eq_proxSPSNext_unit] at hle
  have hreal (z : E) (hz : φ z ≠ ⊤) :
      (psiModel (fun _ ↦ q.2.1) q.2.2.1 q.2.2.2 φ q.1 z).toReal =
        max (q.2.1 + ⟪q.2.2.1, z - q.1⟫) q.2.2.2 + (φ z).toReal := by
    rw [psiModel_def, fModel_def]
    conv_lhs =>
      rw [← EReal.coe_toReal hz (hφ.isProper.ne_bot z), ← EReal.coe_add, EReal.toReal_coe]
  rw [hreal p hp_top, hreal y hy] at hle
  exact hle

private lemma proxStepParam_norm_bound_on_ball {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {α : ℝ} (hα : 0 < α) (q₀ : E × ℝ × E × ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : E × ℝ × E × ℝ, dist q q₀ < 1 → ‖proxStepParam φ α q‖ ≤ M := by
  obtain ⟨ℓ, c₀, haff⟩ := exists_affine_minorant_of_isPhiAssum hφ
  obtain ⟨y₀, hy₀⟩ := hφ.isProper.exists_ne_top
  set a : ℝ := (2 * α)⁻¹
  have ha : 0 < a := by positivity
  set B₁ : ℝ := (|q₀.2.1| + 1) + (‖q₀.2.2.1‖ + 1) * (‖y₀‖ + ‖q₀.1‖ + 1) +
    (|q₀.2.2.2| + 1) + (φ y₀).toReal
  set B₂ : ℝ := B₁ + (|q₀.2.2.2| + 1) - c₀ + ‖ℓ‖ * (‖q₀.1‖ + 1) + a * (‖y₀‖ + ‖q₀.1‖ + 1) ^ 2
  set R : ℝ := max ((‖ℓ‖ + 1) / a) B₂
  refine ⟨max 0 (R + (‖q₀.1‖ + 1)), le_max_left _ _, fun q hq ↦ ?_⟩
  obtain ⟨hd₁, hd₂, hd₃, hd₄⟩ := prod4_dist_le q q₀
  have hq₁ : ‖q.1‖ ≤ ‖q₀.1‖ + 1 := by linarith [norm_sub_norm_le q.1 q₀.1]
  have hq₂ : |q.2.1| ≤ |q₀.2.1| + 1 := by linarith [abs_sub_abs_le_abs_sub q.2.1 q₀.2.1]
  have hq₃ : ‖q.2.2.1‖ ≤ ‖q₀.2.2.1‖ + 1 := by linarith [norm_sub_norm_le q.2.2.1 q₀.2.2.1]
  have hq₄ : |q.2.2.2| ≤ |q₀.2.2.2| + 1 := by linarith [abs_sub_abs_le_abs_sub q.2.2.2 q₀.2.2.2]
  set p := proxStepParam φ α q
  have hp_top : φ p ≠ ⊤ := apply_proxStepParam_ne_top hφ hα q
  have hopt := toReal_model_proxStepParam_add_le hφ hα q hy₀
  have hlam_nn : 0 ≤ (lam / 2) * ‖y₀ - p‖ ^ 2 :=
    mul_nonneg (div_nonneg hφ.nonneg (by norm_num)) (sq_nonneg _)
  have hm_lb : -(|q₀.2.2.2| + 1) ≤ max (q.2.1 + ⟪q.2.2.1, p - q.1⟫) q.2.2.2 := by
    linarith [neg_abs_le q.2.2.2, le_max_right (q.2.1 + ⟪q.2.2.1, p - q.1⟫) q.2.2.2]
  have hy₀_norm : ‖y₀ - q.1‖ ≤ ‖y₀‖ + ‖q₀.1‖ + 1 :=
    (norm_sub_le y₀ q.1).trans (by linarith)
  have hm_ub : max (q.2.1 + ⟪q.2.2.1, y₀ - q.1⟫) q.2.2.2 + (φ y₀).toReal ≤ B₁ := by
    have hcs : ⟪q.2.2.1, y₀ - q.1⟫ ≤ (‖q₀.2.2.1‖ + 1) * (‖y₀‖ + ‖q₀.1‖ + 1) :=
      (real_inner_le_norm _ _).trans (by gcongr)
    have hlin : q.2.1 + ⟪q.2.2.1, y₀ - q.1⟫ ≤
        (|q₀.2.1| + 1) + (‖q₀.2.2.1‖ + 1) * (‖y₀‖ + ‖q₀.1‖ + 1) := by
      linarith [le_abs_self q.2.1]
    have h2 : q.2.2.2 ≤ |q₀.2.2.2| + 1 := (le_abs_self _).trans hq₄
    have hpos : 0 ≤ (‖q₀.2.2.1‖ + 1) * (‖y₀‖ + ‖q₀.1‖ + 1) := by positivity
    have hmax : max (q.2.1 + ⟪q.2.2.1, y₀ - q.1⟫) q.2.2.2 ≤
        (|q₀.2.1| + 1) + (‖q₀.2.2.1‖ + 1) * (‖y₀‖ + ‖q₀.1‖ + 1) + (|q₀.2.2.2| + 1) :=
      max_le (by linarith [abs_nonneg q₀.2.2.2]) (by linarith [abs_nonneg q₀.2.1])
    dsimp only [B₁]; linarith
  have hφ_lb : c₀ - ‖ℓ‖ * ‖q.1 - p‖ - ‖ℓ‖ * (‖q₀.1‖ + 1) ≤ (φ p).toReal := by
    have hle := haff p
    rw [← EReal.coe_toReal hp_top (hφ.isProper.ne_bot p), EReal.coe_le_coe_iff] at hle
    have hℓ_abs : |ℓ p| ≤ ‖ℓ‖ * ‖p‖ := by simpa [Real.norm_eq_abs] using ℓ.le_opNorm p
    have hp_tri : ‖p‖ ≤ ‖q.1 - p‖ + (‖q₀.1‖ + 1) :=
      calc ‖p‖ = ‖q.1 - (q.1 - p)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖q.1‖ + ‖q.1 - p‖ := norm_sub_le _ _
        _ ≤ ‖q.1 - p‖ + (‖q₀.1‖ + 1) := by linarith
    nlinarith [norm_nonneg ℓ, neg_abs_le (ℓ p)]
  have hinn_lb : a * ‖q.1 - p‖ ^ 2 - a * (‖y₀‖ + ‖q₀.1‖ + 1) ^ 2 ≤ α⁻¹ * ⟪q.1 - p, y₀ - p⟫ := by
    have heq : ⟪q.1 - p, y₀ - p⟫ = ‖q.1 - p‖ ^ 2 - ⟪q.1 - p, q.1 - y₀⟫ := by
      rw [show y₀ - p = (q.1 - p) - (q.1 - y₀) by abel, inner_sub_right,
        real_inner_self_eq_norm_sq]
    have hcs := real_inner_le_norm (q.1 - p) (q.1 - y₀)
    have hyn : ‖q.1 - y₀‖ ^ 2 ≤ (‖y₀‖ + ‖q₀.1‖ + 1) ^ 2 := by rw [norm_sub_rev]; gcongr
    have h1 : (1 / 2 : ℝ) * ‖q.1 - p‖ ^ 2 - (1 / 2 : ℝ) * (‖y₀‖ + ‖q₀.1‖ + 1) ^ 2 ≤
        ⟪q.1 - p, y₀ - p⟫ := by
      nlinarith [sq_nonneg (‖q.1 - p‖ - ‖q.1 - y₀‖)]
    refine le_trans (le_of_eq (by dsimp only [a]; ring))
      (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hquad : a * ‖q.1 - p‖ ^ 2 - ‖ℓ‖ * ‖q.1 - p‖ ≤ B₂ := by dsimp only [B₂]; linarith
  have hr_le : ‖q.1 - p‖ ≤ R := by
    by_cases hlin : a * ‖q.1 - p‖ - ‖ℓ‖ ≤ 1
    · exact ((le_div_iff₀ ha).2 (by linarith)).trans (le_max_left _ _)
    · have h1 : 1 ≤ a * ‖q.1 - p‖ - ‖ℓ‖ := le_of_not_ge hlin
      have hr := le_mul_of_one_le_left (norm_nonneg (q.1 - p)) h1
      exact (show ‖q.1 - p‖ ≤ B₂ by nlinarith).trans (le_max_right _ _)
  have hp_norm : ‖p‖ ≤ R + (‖q₀.1‖ + 1) :=
    calc ‖p‖ = ‖q.1 - (q.1 - p)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖q.1‖ + ‖q.1 - p‖ := norm_sub_le _ _
      _ ≤ R + (‖q₀.1‖ + 1) := by linarith
  exact hp_norm.trans (le_max_right _ _)

/-- Continuity of the parametric update `(x, f, g, c) ↦ proxStepParam φ α (x, f, g, c)` on
`E × ℝ × E × ℝ` under `IsPhiAssum lam φ` and `0 < α`. -/
theorem continuous_proxStepParam {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {α : ℝ} (hα : 0 < α) : Continuous (proxStepParam φ α) := by
  rw [continuous_iff_continuousAt]
  intro q₁
  obtain ⟨M, hM_nn, hM⟩ := proxStepParam_norm_bound_on_ball hφ hα q₁
  set p₁ := proxStepParam φ α q₁
  have hp₁_norm : ‖p₁‖ ≤ M := hM q₁ (by simp)
  set L_loc : ℝ := (M + ‖q₁.1‖) + (‖q₁.2.2.1‖ + 1) + 1
  set K_loc : ℝ := α⁻¹ * (2 * M) + 2 * L_loc
  have hK_nn : 0 ≤ K_loc := by positivity
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε ^ 2 / (α * K_loc + 1)), lt_min one_pos (by positivity), fun {q₂} hq₂ ↦ ?_⟩
  have hq₂_one : dist q₂ q₁ < 1 := lt_of_lt_of_le hq₂ (min_le_left _ _)
  have hq₂_eps : dist q₂ q₁ < ε ^ 2 / (α * K_loc + 1) := lt_of_lt_of_le hq₂ (min_le_right _ _)
  set p₂ := proxStepParam φ α q₂
  have hp₂_norm : ‖p₂‖ ≤ M := hM q₂ hq₂_one
  have h1 := toReal_model_proxStepParam_add_le hφ hα q₁ (apply_proxStepParam_ne_top hφ hα q₂)
  have h2 := toReal_model_proxStepParam_add_le hφ hα q₂ (apply_proxStepParam_ne_top hφ hα q₁)
  obtain ⟨hd1, hd2, hd3, hd4⟩ := prod4_dist_le q₂ q₁
  have hq₂g : ‖q₂.2.2.1‖ ≤ ‖q₁.2.2.1‖ + 1 := by
    linarith [norm_sub_norm_le q₂.2.2.1 q₁.2.2.1, hd3.trans hq₂_one.le]
  have hmodel_diff (y : E) (hy : ‖y‖ ≤ M) :
      |max (q₁.2.1 + ⟪q₁.2.2.1, y - q₁.1⟫) q₁.2.2.2 -
        max (q₂.2.1 + ⟪q₂.2.2.1, y - q₂.1⟫) q₂.2.2.2| ≤ L_loc * dist q₂ q₁ := by
    have hy_norm : ‖y - q₁.1‖ ≤ M + ‖q₁.1‖ := (norm_sub_le y q₁.1).trans (by linarith)
    have hid : (q₁.2.1 + ⟪q₁.2.2.1, y - q₁.1⟫) - (q₂.2.1 + ⟪q₂.2.2.1, y - q₂.1⟫) =
        (q₁.2.1 - q₂.2.1) + ⟪q₁.2.2.1 - q₂.2.2.1, y - q₁.1⟫ + ⟪q₂.2.2.1, q₂.1 - q₁.1⟫ := by
      have hs : (q₁.2.1 + ⟪q₁.2.2.1, y - q₁.1⟫) - (q₂.2.1 + ⟪q₂.2.2.1, y - q₂.1⟫) =
          (q₁.2.1 - q₂.2.1) + (⟪q₁.2.2.1, y - q₁.1⟫ - ⟪q₂.2.2.1, y - q₁.1⟫) +
            (⟪q₂.2.2.1, y - q₁.1⟫ - ⟪q₂.2.2.1, y - q₂.1⟫) := by ring
      rw [hs, ← inner_sub_left, ← inner_sub_right,
        show (y - q₁.1) - (y - q₂.1) = q₂.1 - q₁.1 by abel]
    have ha : |q₁.2.1 - q₂.2.1| ≤ dist q₂ q₁ := by rwa [abs_sub_comm]
    have hb : |⟪q₁.2.2.1 - q₂.2.2.1, y - q₁.1⟫| ≤ (M + ‖q₁.1‖) * dist q₂ q₁ :=
      (abs_real_inner_le_norm _ _).trans
        (by rw [norm_sub_rev q₁.2.2.1 q₂.2.2.1, mul_comm]; gcongr)
    have hc : |⟪q₂.2.2.1, q₂.1 - q₁.1⟫| ≤ (‖q₁.2.2.1‖ + 1) * dist q₂ q₁ :=
      (abs_real_inner_le_norm _ _).trans (by gcongr)
    have hlin : |(q₁.2.1 + ⟪q₁.2.2.1, y - q₁.1⟫) - (q₂.2.1 + ⟪q₂.2.2.1, y - q₂.1⟫)| ≤
        L_loc * dist q₂ q₁ := by
      rw [hid]
      have htri := (abs_add_three _ _ _).trans (add_le_add (add_le_add ha hb) hc)
      dsimp only [L_loc]; linarith
    have hconst : |q₁.2.2.2 - q₂.2.2.2| ≤ L_loc * dist q₂ q₁ := by
      rw [abs_sub_comm]
      exact hd4.trans (by
        dsimp only [L_loc]
        nlinarith [norm_nonneg q₁.1, norm_nonneg q₁.2.2.1, dist_nonneg (x := q₂) (y := q₁)])
    have hmax_le {a₁ b₁ a₂ b₂ : ℝ} (ha' : a₁ ≤ a₂ + L_loc * dist q₂ q₁)
        (hb' : b₁ ≤ b₂ + L_loc * dist q₂ q₁) : max a₁ b₁ - max a₂ b₂ ≤ L_loc * dist q₂ q₁ := by
      have hm : max a₁ b₁ ≤ max a₂ b₂ + L_loc * dist q₂ q₁ :=
        max_le (by linarith [le_max_left a₂ b₂]) (by linarith [le_max_right a₂ b₂])
      linarith
    rw [abs_le] at hlin hconst ⊢
    have h21 : max (q₂.2.1 + ⟪q₂.2.2.1, y - q₂.1⟫) q₂.2.2.2 -
        max (q₁.2.1 + ⟪q₁.2.2.1, y - q₁.1⟫) q₁.2.2.2 ≤ L_loc * dist q₂ q₁ :=
      hmax_le (by linarith) (by linarith)
    exact ⟨by linarith, hmax_le (by linarith) (by linarith)⟩
  have hm_p₁ := abs_le.1 (hmodel_diff p₁ hp₁_norm)
  have hm_p₂ := abs_le.1 (hmodel_diff p₂ hp₂_norm)
  have hinn_eq : ⟪q₁.1 - p₁, p₂ - p₁⟫ + ⟪q₂.1 - p₂, p₁ - p₂⟫ =
      ‖p₂ - p₁‖ ^ 2 + ⟪q₁.1 - q₂.1, p₂ - p₁⟫ := by
    rw [show ⟪q₂.1 - p₂, p₁ - p₂⟫ = -⟪q₂.1 - p₂, p₂ - p₁⟫ by rw [← inner_neg_right, neg_sub],
      ← sub_eq_add_neg, ← inner_sub_left,
      show (q₁.1 - p₁) - (q₂.1 - p₂) = (p₂ - p₁) + (q₁.1 - q₂.1) by abel,
      inner_add_left, real_inner_self_eq_norm_sq]
  have hinn_cs : -⟪q₁.1 - q₂.1, p₂ - p₁⟫ ≤ (2 * M) * dist q₂ q₁ :=
    calc -⟪q₁.1 - q₂.1, p₂ - p₁⟫ ≤ |⟪q₁.1 - q₂.1, p₂ - p₁⟫| := neg_le_abs _
      _ ≤ ‖q₁.1 - q₂.1‖ * ‖p₂ - p₁‖ := abs_real_inner_le_norm _ _
      _ ≤ dist q₂ q₁ * (2 * M) := by
          have h1' : ‖q₁.1 - q₂.1‖ ≤ dist q₂ q₁ := by rwa [norm_sub_rev]
          have h2' : ‖p₂ - p₁‖ ≤ 2 * M := (norm_sub_le p₂ p₁).trans (by linarith)
          gcongr
      _ = (2 * M) * dist q₂ q₁ := mul_comm _ _
  have hsum : (α⁻¹ + lam) * ‖p₂ - p₁‖ ^ 2 ≤ K_loc * dist q₂ q₁ := by
    have hα_pos : 0 ≤ α⁻¹ := (inv_pos.2 hα).le
    have hcs_mul : -(α⁻¹ * ⟪q₁.1 - q₂.1, p₂ - p₁⟫) ≤ α⁻¹ * (2 * M) * dist q₂ q₁ := by nlinarith
    have h_add : α⁻¹ * ⟪q₁.1 - p₁, p₂ - p₁⟫ + α⁻¹ * ⟪q₂.1 - p₂, p₁ - p₂⟫ +
        lam * ‖p₂ - p₁‖ ^ 2 ≤ 2 * L_loc * dist q₂ q₁ := by
      dsimp only [p₁, p₂] at h1 h2 ⊢
      rw [norm_sub_rev (proxStepParam φ α q₁) (proxStepParam φ α q₂)] at h2
      linarith [h1, h2, hm_p₁.1, hm_p₂.2]
    rw [← mul_add, hinn_eq, mul_add] at h_add
    dsimp only [K_loc]; linarith
  have hdist_sq : dist p₂ p₁ ^ 2 ≤ (α * K_loc) * dist q₂ q₁ := by
    rw [dist_eq_norm]
    have hinv : α⁻¹ * ‖p₂ - p₁‖ ^ 2 ≤ K_loc * dist q₂ q₁ := by
      linarith [mul_nonneg hφ.nonneg (sq_nonneg ‖p₂ - p₁‖)]
    have := mul_le_mul_of_nonneg_left hinv hα.le
    rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul, ← mul_assoc] at this
  have hlt_sq : dist p₂ p₁ ^ 2 < ε ^ 2 :=
    calc dist p₂ p₁ ^ 2 ≤ (α * K_loc) * dist q₂ q₁ := hdist_sq
      _ ≤ (α * K_loc + 1) * dist q₂ q₁ := by nlinarith [dist_nonneg (x := q₂) (y := q₁)]
      _ < (α * K_loc + 1) * (ε ^ 2 / (α * K_loc + 1)) :=
          mul_lt_mul_of_pos_left hq₂_eps (by positivity)
      _ = ε ^ 2 := mul_div_cancel₀ _ (by positivity)
  exact (abs_lt_of_sq_lt_sq' hlt_sq hε.le).2

end CompleteContinuity

end ContinuityProof

end ProxStepContinuity

/-! ### Finite-prefix representation, measurability, and sample independence -/

section PrefixIterAndMeasurability

section PrefixDefs

variable {E 𝒮 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Finite-prefix representation of `proxSPSIter` depending only on the first `k` samples
`(S_0, ..., S_{k-1}) : Fin k → 𝒮`. -/
def proxSPSPrefixIter (fLoss : E → 𝒮 → ℝ) (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) (φ : E → EReal)
    (α : ℕ → ℝ) (x₀ : E) : ∀ k : ℕ, (Fin k → 𝒮) → E
  | 0, _ => x₀
  | k + 1, s =>
    proxSPSNext fLoss gSel C φ (α k)
      (proxSPSPrefixIter fLoss gSel C φ α x₀ k (fun j ↦ s j.castSucc))
      (s (Fin.last k))

/-- Initial finite-prefix iterate `proxSPSPrefixIter ... 0 s = x₀`. -/
@[simp] theorem proxSPSPrefixIter_zero (fLoss : E → 𝒮 → ℝ) (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ)
    (φ : E → EReal) (α : ℕ → ℝ) (x₀ : E) (s : Fin 0 → 𝒮) :
    proxSPSPrefixIter fLoss gSel C φ α x₀ 0 s = x₀ := rfl

/-- Recursive step for `proxSPSPrefixIter` at index `k + 1`. -/
@[simp] theorem proxSPSPrefixIter_succ (fLoss : E → 𝒮 → ℝ) (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ)
    (φ : E → EReal) (α : ℕ → ℝ) (x₀ : E) (k : ℕ) (s : Fin (k + 1) → 𝒮) :
    proxSPSPrefixIter fLoss gSel C φ α x₀ (k + 1) s =
      proxSPSNext fLoss gSel C φ (α k)
        (proxSPSPrefixIter fLoss gSel C φ α x₀ k (fun j ↦ s j.castSucc))
        (s (Fin.last k)) := rfl

/-- `proxSPSIter` at step `k` agrees with `proxSPSPrefixIter` applied to `j ↦ sSeq j.1`. -/
theorem proxSPSIter_eq_prefix (fLoss : E → 𝒮 → ℝ) (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ)
    (φ : E → EReal) (α : ℕ → ℝ) (x₀ : E) (sSeq : ℕ → 𝒮) (k : ℕ) :
    proxSPSIter fLoss gSel C φ α x₀ sSeq k =
      proxSPSPrefixIter fLoss gSel C φ α x₀ k (fun j ↦ sSeq j.1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [proxSPSIter_succ, proxSPSPrefixIter_succ, Fin.val_castSucc, Fin.val_last, ih]

end PrefixDefs

section MeasurabilityAndIndep

variable {E 𝒮 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace 𝒮] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Joint measurability of `proxSPSPrefixIter` in the `Fin k → 𝒮` sample tuple under
joint measurability of `fLoss`, `gSel`, and `C`. -/
theorem measurable_proxSPSPrefixIter {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E} {C : 𝒮 → ℝ} {α : ℕ → ℝ}
    (hα : ∀ k : ℕ, 0 < α k)
    (hf : Measurable (Function.uncurry fLoss))
    (hg : Measurable (Function.uncurry gSel))
    (hC : Measurable C) (x₀ : E) (k : ℕ) :
    Measurable (proxSPSPrefixIter fLoss gSel C φ α x₀ k) := by
  induction k with
  | zero =>
    rw [show proxSPSPrefixIter fLoss gSel C φ α x₀ 0 = fun _ ↦ x₀ from funext fun _ ↦ rfl]
    exact measurable_const
  | succ k ih =>
    have hstep : Measurable (proxStepParam φ (α k)) :=
      (continuous_proxStepParam hφ (hα k)).measurable
    have hx : Measurable (fun s : Fin (k + 1) → 𝒮 ↦
        proxSPSPrefixIter fLoss gSel C φ α x₀ k (fun j ↦ s j.castSucc)) :=
      ih.comp (measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.castSucc)
    have hslast : Measurable (fun s : Fin (k + 1) → 𝒮 ↦ s (Fin.last k)) :=
      measurable_pi_apply (Fin.last k)
    have harg : Measurable (fun s : Fin (k + 1) → 𝒮 ↦
        (proxSPSPrefixIter fLoss gSel C φ α x₀ k (fun j ↦ s j.castSucc),
          fLoss (proxSPSPrefixIter fLoss gSel C φ α x₀ k (fun j ↦ s j.castSucc))
            (s (Fin.last k)),
          gSel (proxSPSPrefixIter fLoss gSel C φ α x₀ k (fun j ↦ s j.castSucc))
            (s (Fin.last k)),
          C (s (Fin.last k)))) :=
      hx.prodMk ((hf.comp (hx.prodMk hslast)).prodMk
        ((hg.comp (hx.prodMk hslast)).prodMk (hC.comp hslast)))
    have heq : proxSPSPrefixIter fLoss gSel C φ α x₀ (k + 1) =
        fun s ↦ proxStepParam φ (α k)
          (proxSPSPrefixIter fLoss gSel C φ α x₀ k (fun j ↦ s j.castSucc),
            fLoss (proxSPSPrefixIter fLoss gSel C φ α x₀ k (fun j ↦ s j.castSucc))
              (s (Fin.last k)),
            gSel (proxSPSPrefixIter fLoss gSel C φ α x₀ k (fun j ↦ s j.castSucc))
              (s (Fin.last k)),
            C (s (Fin.last k))) := by
      ext s
      rw [proxSPSPrefixIter_succ, proxSPSNext_eq_proxStepParam]
    rw [heq]
    exact hstep.comp harg

/-- Carathéodory measurability wrapper for `proxSPSPrefixIter` when `fLoss(·; s)` and `gSel(·; s)`
are continuous in `x` and measurable in `s`. -/
theorem measurable_proxSPSPrefixIter_of_continuous {lam : ℝ} {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E} {C : 𝒮 → ℝ} {α : ℕ → ℝ}
    (hα : ∀ k : ℕ, 0 < α k)
    (hf_cont : ∀ s : 𝒮, Continuous fun x : E ↦ fLoss x s)
    (hf_meas : ∀ x : E, Measurable (fLoss x))
    (hg_cont : ∀ s : 𝒮, Continuous fun x : E ↦ gSel x s)
    (hg_meas : ∀ x : E, Measurable (gSel x))
    (hC : Measurable C) (x₀ : E) (k : ℕ) :
    Measurable (proxSPSPrefixIter fLoss gSel C φ α x₀ k) :=
  measurable_proxSPSPrefixIter hφ hα
    (measurable_uncurry_of_continuous_of_measurable hf_cont hf_meas)
    (measurable_uncurry_of_continuous_of_measurable hg_cont hg_meas) hC x₀ k

/-- Measurability of the `k`-th iterate `ω ↦ x^k(ω)` under a measurable sample sequence `S`. -/
theorem measurable_proxSPSIter {Ω : Type*} [MeasurableSpace Ω] {lam : ℝ} {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E} {C : 𝒮 → ℝ} {α : ℕ → ℝ}
    (hα : ∀ k : ℕ, 0 < α k)
    (hf : Measurable (Function.uncurry fLoss))
    (hg : Measurable (Function.uncurry gSel))
    (hC : Measurable C) (x₀ : E) {S : ℕ → Ω → 𝒮} (hS : ∀ k : ℕ, Measurable (S k)) (k : ℕ) :
    Measurable (fun ω ↦ proxSPSIter fLoss gSel C φ α x₀ (fun i ↦ S i ω) k) := by
  simp_rw [proxSPSIter_eq_prefix]
  exact (measurable_proxSPSPrefixIter hφ hα hf hg hC x₀ k).comp
    (measurable_pi_iff.2 fun j ↦ hS j.1)

/-- Carathéodory measurability of `ω ↦ x^k(ω)` when `fLoss(·; s)` and `gSel(·; s)` are
continuous in `x` and measurable in `s`. -/
theorem measurable_proxSPSIter_of_continuous {Ω : Type*} [MeasurableSpace Ω] {lam : ℝ}
    {φ : E → EReal} (hφ : IsPhiAssum lam φ) {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E}
    {C : 𝒮 → ℝ} {α : ℕ → ℝ} (hα : ∀ k : ℕ, 0 < α k)
    (hf_cont : ∀ s : 𝒮, Continuous fun x : E ↦ fLoss x s)
    (hf_meas : ∀ x : E, Measurable (fLoss x))
    (hg_cont : ∀ s : 𝒮, Continuous fun x : E ↦ gSel x s)
    (hg_meas : ∀ x : E, Measurable (gSel x))
    (hC : Measurable C) (x₀ : E) {S : ℕ → Ω → 𝒮} (hS : ∀ k : ℕ, Measurable (S k)) (k : ℕ) :
    Measurable (fun ω ↦ proxSPSIter fLoss gSel C φ α x₀ (fun i ↦ S i ω) k) :=
  measurable_proxSPSIter hφ hα
    (measurable_uncurry_of_continuous_of_measurable hf_cont hf_meas)
    (measurable_uncurry_of_continuous_of_measurable hg_cont hg_meas) hC x₀ hS k

/-- Under mutual independence `iIndepFun S μ`, the `k`-th iterate `x^k` is independent of the
`k`-th sample `S k`. -/
theorem indepFun_proxSPSIter_sample {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {lam : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    {fLoss : E → 𝒮 → ℝ} {gSel : E → 𝒮 → E} {C : 𝒮 → ℝ} {α : ℕ → ℝ}
    (hα : ∀ k : ℕ, 0 < α k)
    (hf : Measurable (Function.uncurry fLoss))
    (hg : Measurable (Function.uncurry gSel))
    (hC : Measurable C) (x₀ : E) {S : ℕ → Ω → 𝒮} (hS : ∀ k : ℕ, Measurable (S k))
    (hIndep : ProbabilityTheory.iIndepFun S μ) (k : ℕ) :
    ProbabilityTheory.IndepFun
      (fun ω ↦ proxSPSIter fLoss gSel C φ α x₀ (fun i ↦ S i ω) k) (S k) μ := by
  have hfin : ProbabilityTheory.IndepFun
      (fun ω (j : Finset.range k) ↦ S j.1 ω) (fun ω (j : ({k} : Finset ℕ)) ↦ S j.1 ω) μ :=
    hIndep.indepFun_finset (Finset.range k) {k} (by simp) hS
  let Φ₁ : (Finset.range k → 𝒮) → E := fun f ↦
    proxSPSPrefixIter fLoss gSel C φ α x₀ k (fun j ↦ f ⟨j.1, Finset.mem_range.2 j.2⟩)
  let Φ₂ : (({k} : Finset ℕ) → 𝒮) → 𝒮 := fun f ↦ f ⟨k, Finset.mem_singleton_self k⟩
  have hΦ₁ : Measurable Φ₁ :=
    (measurable_proxSPSPrefixIter hφ hα hf hg hC x₀ k).comp
      (measurable_pi_iff.2 fun j : Fin k ↦
        measurable_pi_apply (⟨j.1, Finset.mem_range.2 j.2⟩ : Finset.range k))
  have hΦ₂ : Measurable Φ₂ :=
    measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ))
  have hcomp := hfin.comp hΦ₁ hΦ₂
  have heq₁ : (Φ₁ ∘ fun ω (j : Finset.range k) ↦ S j.1 ω) =
      fun ω ↦ proxSPSIter fLoss gSel C φ α x₀ (fun i ↦ S i ω) k := by
    ext ω
    exact (proxSPSIter_eq_prefix fLoss gSel C φ α x₀ (fun i ↦ S i ω) k).symm
  have heq₂ : (Φ₂ ∘ fun ω (j : ({k} : Finset ℕ)) ↦ S j.1 ω) = S k := rfl
  rwa [heq₁, heq₂] at hcomp

end MeasurabilityAndIndep

end PrefixIterAndMeasurability

/-! ### Bounded gradient variance and Fubini expectation calculus -/

section GradientNoiseAndExpectation

/-- Bounded stochastic gradient variance condition requiring `0 ≤ β` and
`∫ s, ‖gLoss x s - g x‖ ^ 2 ∂P ≤ β` (together with `P`-integrability) for every `x ∈ E`. -/
def HasGradNoise {E 𝒮 : Type*} [NormedAddCommGroup E] [MeasurableSpace 𝒮]
    (P : Measure 𝒮) (gLoss : E → 𝒮 → E) (g : E → E) (β : ℝ) : Prop :=
  0 ≤ β ∧ ∀ x : E, Integrable (fun s ↦ ‖gLoss x s - g x‖ ^ 2) P ∧
    ∫ s, ‖gLoss x s - g x‖ ^ 2 ∂P ≤ β

/-- Logical characterization of `HasGradNoise`. -/
@[simp] theorem hasGradNoise_iff {E 𝒮 : Type*} [NormedAddCommGroup E] [MeasurableSpace 𝒮]
    {P : Measure 𝒮} {gLoss : E → 𝒮 → E} {g : E → E} {β : ℝ} :
    HasGradNoise P gLoss g β ↔
      0 ≤ β ∧ ∀ x : E, Integrable (fun s ↦ ‖gLoss x s - g x‖ ^ 2) P ∧
        ∫ s, ‖gLoss x s - g x‖ ^ 2 ∂P ≤ β :=
  Iff.rfl

/-- Product/Fubini expectation identity for independent random variables `X` and `Y` where `Y`
has law `P`. -/
theorem integral_comp_indepFun_eq {Ω E 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure 𝒮}
    [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → 𝒮} (hX : Measurable X)
    (hY : ProbabilityTheory.HasLaw Y P μ) (hXY : ProbabilityTheory.IndepFun X Y μ)
    {h : E × 𝒮 → ℝ} (hhm : Measurable h) (hhi : Integrable (fun ω ↦ h (X ω, Y ω)) μ) :
    ∫ ω, h (X ω, Y ω) ∂μ = ∫ ω, (∫ s, h (X ω, s) ∂P) ∂μ := by
  have hφ : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.aemeasurable.prodMk hY.aemeasurable
  have hmap : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod P := by
    rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hY.map_eq]
  have h_int_prod : Integrable h ((μ.map X).prod P) := by
    rw [← hmap]
    exact (integrable_map_measure hhm.aestronglyMeasurable hφ).2 hhi
  calc ∫ ω, h (X ω, Y ω) ∂μ
      = ∫ z, h z ∂(μ.map (fun ω ↦ (X ω, Y ω))) :=
        (integral_map hφ hhm.aestronglyMeasurable).symm
    _ = ∫ z, h z ∂((μ.map X).prod P) := by rw [hmap]
    _ = ∫ x, (∫ s, h (x, s) ∂P) ∂(μ.map X) := MeasureTheory.integral_prod h h_int_prod
    _ = ∫ ω, (∫ s, h (X ω, s) ∂P) ∂μ :=
        integral_map hX.aemeasurable h_int_prod.aestronglyMeasurable.integral_prod_right'

/-- Expectation identity `E[h(X, Y)] = E[f(X)]` when `X ⟂ᵢ Y`, `Y ∼ P`, and
`∀ x, ∫ s, h (x, s) ∂P = f x`. -/
theorem integral_eq_of_indepFun_eq_const {Ω E 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure 𝒮}
    [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → 𝒮} (hX : Measurable X)
    (hY : ProbabilityTheory.HasLaw Y P μ) (hXY : ProbabilityTheory.IndepFun X Y μ)
    {h : E × 𝒮 → ℝ} {f : E → ℝ} (hhm : Measurable h)
    (hhi : Integrable (fun ω ↦ h (X ω, Y ω)) μ)
    (heq : ∀ x : E, ∫ s, h (x, s) ∂P = f x) :
    ∫ ω, h (X ω, Y ω) ∂μ = ∫ ω, f (X ω) ∂μ := by
  rw [integral_comp_indepFun_eq hX hY hXY hhm hhi]
  simp_rw [heq]

/-- Expectation upper bound `E[h(X, Y)] ≤ β` when `X ⟂ᵢ Y`, `Y ∼ P`, and
`∀ x, ∫ s, h (x, s) ∂P ≤ β`. -/
theorem integral_le_const_of_indepFun {Ω E 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure 𝒮}
    [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → 𝒮} (hX : Measurable X)
    (hY : ProbabilityTheory.HasLaw Y P μ) (hXY : ProbabilityTheory.IndepFun X Y μ)
    {h : E × 𝒮 → ℝ} {β : ℝ} (hhm : Measurable h)
    (hhi : Integrable (fun ω ↦ h (X ω, Y ω)) μ)
    (hle : ∀ x : E, ∫ s, h (x, s) ∂P ≤ β) :
    ∫ ω, h (X ω, Y ω) ∂μ ≤ β := by
  have hφ : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.aemeasurable.prodMk hY.aemeasurable
  have hmap : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod P := by
    rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hY.map_eq]
  have h_int_prod : Integrable h ((μ.map X).prod P) := by
    rw [← hmap]
    exact (integrable_map_measure hhm.aestronglyMeasurable hφ).2 hhi
  have h_int_outer : Integrable (fun ω ↦ ∫ s, h (X ω, s) ∂P) μ :=
    (integrable_map_measure h_int_prod.aestronglyMeasurable.integral_prod_right'
      hX.aemeasurable).1 h_int_prod.integral_prod_left
  rw [integral_comp_indepFun_eq hX hY hXY hhm hhi]
  calc ∫ ω, (∫ s, h (X ω, s) ∂P) ∂μ
      ≤ ∫ _ : Ω, β ∂μ := integral_mono h_int_outer (integrable_const β) fun ω ↦ hle (X ω)
    _ = β := by simp

/-- Integrability of `ω ↦ h (X ω, Y ω)` deduced from fiberwise integrability and uniform
`L¹` fiber bound `∫ s, ‖h (x, s)‖ ∂P ≤ β` under `X ⟂ᵢ Y` and `Y ∼ P`. -/
theorem integrable_comp_of_indepFun_of_norm_le {Ω E 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure 𝒮} [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → 𝒮} (hX : Measurable X)
    (hY : ProbabilityTheory.HasLaw Y P μ) (hXY : ProbabilityTheory.IndepFun X Y μ)
    {h : E × 𝒮 → ℝ} {β : ℝ} (hhm : Measurable h)
    (hh_int : ∀ x : E, Integrable (fun s ↦ h (x, s)) P)
    (hh_le : ∀ x : E, ∫ s, ‖h (x, s)‖ ∂P ≤ β) :
    Integrable (fun ω ↦ h (X ω, Y ω)) μ := by
  have hφ : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.aemeasurable.prodMk hY.aemeasurable
  have hmap : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod P := by
    rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hY.map_eq]
  have h_aesm_norm : AEStronglyMeasurable (fun x : E ↦ ∫ s, ‖h (x, s)‖ ∂P) (μ.map X) :=
    hhm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  have h_int_norm : Integrable (fun x : E ↦ ∫ s, ‖h (x, s)‖ ∂P) (μ.map X) := by
    refine Integrable.of_bound h_aesm_norm (max β 0) (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ ∫ s, ‖h (x, s)‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact (hh_le x).trans (le_max_left β 0)
  have h_prod : Integrable h ((μ.map X).prod P) :=
    (integrable_prod_iff hhm.aestronglyMeasurable).2 ⟨Eventually.of_forall hh_int, h_int_norm⟩
  rw [← hmap] at h_prod
  exact (integrable_map_measure hhm.aestronglyMeasurable hφ).1 h_prod

/-- Bounded gradient noise (`HasGradNoise`) yields both integrability and the conditional
variance bound `E[‖gLoss(X, Y) - g(X)‖²] ≤ β` whenever `X ⟂ᵢ Y` and `Y ∼ P`. -/
theorem integrable_and_integral_gradNoise_le_of_indepFun {Ω E 𝒮 : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace 𝒮] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure 𝒮}
    [IsProbabilityMeasure P] {X : Ω → E} {Y : Ω → 𝒮} (hX : Measurable X)
    (hY : ProbabilityTheory.HasLaw Y P μ) (hXY : ProbabilityTheory.IndepFun X Y μ)
    {gLoss : E → 𝒮 → E} {g : E → E} {β : ℝ}
    (hgLoss : Measurable (Function.uncurry gLoss)) (hg : Measurable g)
    (hnoise : HasGradNoise P gLoss g β) :
    Integrable (fun ω ↦ ‖gLoss (X ω) (Y ω) - g (X ω)‖ ^ 2) μ ∧
      ∫ ω, ‖gLoss (X ω) (Y ω) - g (X ω)‖ ^ 2 ∂μ ≤ β := by
  let h : E × 𝒮 → ℝ := fun p ↦ ‖gLoss p.1 p.2 - g p.1‖ ^ 2
  have hhm : Measurable h := ((hgLoss.sub (hg.comp measurable_fst)).norm).pow_const 2
  have hh_int : ∀ x : E, Integrable (fun s ↦ h (x, s)) P := fun x ↦ (hnoise.2 x).1
  have hh_le : ∀ x : E, ∫ s, ‖h (x, s)‖ ∂P ≤ β := fun x ↦ by
    simpa only [h, Real.norm_of_nonneg (sq_nonneg _)] using (hnoise.2 x).2
  have hhi : Integrable (fun ω ↦ h (X ω, Y ω)) μ :=
    integrable_comp_of_indepFun_of_norm_le hX hY hXY hhm hh_int hh_le
  refine ⟨hhi, integral_le_const_of_indepFun hX hY hXY hhm hhi fun x ↦ (hnoise.2 x).2⟩

end GradientNoiseAndExpectation

/-! ### Uniform iterate random variable `x^K_~` -/

section UniformIterate

/-- Product measure on `Ω × Fin K` representing `x^K_~`, obtained by pairing `μ` with the
uniform distribution on `Fin K`. -/
def uniformIterateMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (K : ℕ) :
    Measure (Ω × Fin K) :=
  μ.prod (Measure.uniformOfFinset (Finset.univ : Finset (Fin K)))

/-- Defining formula for `uniformIterateMeasure`. -/
theorem uniformIterateMeasure_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (K : ℕ) :
    uniformIterateMeasure μ K =
      μ.prod (Measure.uniformOfFinset (Finset.univ : Finset (Fin K))) := rfl

private lemma isProbabilityMeasure_uniformFin {K : ℕ} [NeZero K] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin K))) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  have hK0 : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hKt : (K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top K
  simp [ENNReal.div_self hK0 hKt]

private lemma isFiniteMeasure_uniformFin (K : ℕ) :
    IsFiniteMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin K))) := by
  by_cases hK : K = 0
  · subst hK
    have hzero : Measure.uniformOfFinset (Finset.univ : Finset (Fin 0)) = 0 := by
      simp [Measure.uniformOfFinset]
    rw [hzero]
    infer_instance
  · have : NeZero K := ⟨hK⟩
    have := isProbabilityMeasure_uniformFin (K := K)
    infer_instance

/-- `uniformIterateMeasure μ K` is a probability measure whenever `μ` is a probability measure
and `K ≠ 0`. -/
instance isProbabilityMeasure_uniformIterateMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (K : ℕ) [IsProbabilityMeasure μ] [NeZero K] :
    IsProbabilityMeasure (uniformIterateMeasure μ K) := by
  have := isProbabilityMeasure_uniformFin (K := K)
  rw [uniformIterateMeasure_def]
  infer_instance

/-- Integrability and expectation formula for `F(x^K_~)`:
`E[F(x^K_~)] = (1 / K) * ∑ k ∈ range K, E[F(x^k)]`. -/
theorem integral_uniformIterate {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (K : ℕ) (xSeq : ℕ → Ω → E) (F : E → ℝ)
    (hInt : ∀ k ∈ Finset.range K, Integrable (fun ω ↦ F (xSeq k ω)) μ) :
    Integrable (fun p : Ω × Fin K ↦ F (xSeq p.2.1 p.1)) (uniformIterateMeasure μ K) ∧
      ∫ p : Ω × Fin K, F (xSeq p.2.1 p.1) ∂(uniformIterateMeasure μ K) =
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, F (xSeq k ω) ∂μ := by
  set ν : Measure (Fin K) := Measure.uniformOfFinset (Finset.univ : Finset (Fin K))
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_uniformFin K
  have h_aesm : AEStronglyMeasurable (fun p : Ω × Fin K ↦ F (xSeq p.2.1 p.1)) (μ.prod ν) := by
    have heq : (fun p : Ω × Fin K ↦ F (xSeq p.2.1 p.1)) =
        fun p ↦ ∑ j : Fin K,
          ({q : Ω × Fin K | q.2 = j}).indicator (fun q ↦ F (xSeq j.1 q.1)) p := by
      ext p; simp [Set.indicator_apply]
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    exact ((hInt j.1 (Finset.mem_range.2 j.2)).aestronglyMeasurable.comp_fst).indicator
      (measurable_snd (measurableSet_singleton j))
  have h_prod_int : Integrable (fun p : Ω × Fin K ↦ F (xSeq p.2.1 p.1)) (μ.prod ν) :=
    (integrable_prod_iff' h_aesm).2
      ⟨Eventually.of_forall fun j ↦ hInt j.1 (Finset.mem_range.2 j.2), Integrable.of_finite⟩
  refine ⟨h_prod_int, ?_⟩
  rw [uniformIterateMeasure_def, MeasureTheory.integral_prod_symm _ h_prod_int]
  set G : Fin K → ℝ := fun j ↦ ∫ ω, F (xSeq j.1 ω) ∂μ
  have h_sum_int : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      Integrable G ((((Finset.univ : Finset (Fin K)).card : ℝ≥0∞)⁻¹) • Measure.dirac j) := by
    intro j _
    have : IsFiniteMeasure
        ((((Finset.univ : Finset (Fin K)).card : ℝ≥0∞)⁻¹) • Measure.dirac j) := ⟨by simp [j.pos]⟩
    exact Integrable.of_finite
  calc ∫ j : Fin K, G j ∂ν
      = ∫ j : Fin K, G j ∂(∑ j ∈ Finset.univ,
          (((Finset.univ : Finset (Fin K)).card : ℝ≥0∞)⁻¹) • Measure.dirac j) := rfl
    _ = ∑ j : Fin K, ∫ a, G a ∂
          ((((Finset.univ : Finset (Fin K)).card : ℝ≥0∞)⁻¹) • Measure.dirac j) :=
        integral_finsetSum_measure h_sum_int
    _ = ∑ j : Fin K, (K : ℝ)⁻¹ * G j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_smul_measure, integral_dirac, Finset.card_fin, smul_eq_mul,
          ENNReal.toReal_inv, ENNReal.toReal_natCast]
    _ = (K : ℝ)⁻¹ * ∑ j : Fin K, G j := (Finset.mul_sum _ _ _).symm
    _ = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, F (xSeq k ω) ∂μ := by
        congr 1; exact Fin.sum_univ_eq_sum_range (fun k ↦ ∫ ω, F (xSeq k ω) ∂μ) K

end UniformIterate

end

end Papers.arxiv_2301_04935

end
