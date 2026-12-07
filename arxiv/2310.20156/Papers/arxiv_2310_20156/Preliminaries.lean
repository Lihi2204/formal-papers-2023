module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Alternating Proximity Mapping
   Method for Strongly Convex-Strongly Concave Saddle-Point Problems", arXiv:2310.20156 (v1),
   https://arxiv.org/abs/2310.20156. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalStepSize
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Order.SaddlePoint

import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Preliminaries for the Alternating Proximity Mapping Method

Problem formulation, strong convexity characterizations, saddle-point subdifferential inequalities,
weighted ergodic saddle-point bounds, alternating proximity mapping method iterates, and
step-by-step inner-product and norm estimates.

## Main declarations

- `saddleFun`: saddle-point objective $f(x, y) = \langle K x, y \rangle + g(x) - h(y)$ and its
  domain and saddle-point equivalences.
- `isStronglyConvexWith_iff_forall_mem_subdifferential_add_le`: equivalence between epigraphical
  strong convexity and the subdifferential paraboloid inequality.
- `subdifferential_mem_of_isSaddlePoint`, `saddleFun_sub_saddleFun_ge_of_isSaddlePoint`:
  subdifferential optimality and quadratic gap lower bounds at a saddle point.
- `weightedErgodicAvg`, `ergodic_saddleFun_sub_le`: weighted ergodic averages and their
  saddle-point gap inequalities.
- `apmmX`, `apmmY`, `apmmXBar`, `apmmYBar`, `eq_apmmSeq_of_rec`: alternating proximity mapping
  method sequence, finiteness, and uniqueness.
- `apmm_inner_sub_le_left`, `apmm_inner_sub_le_right`, `apmm_normSq_sub_le_left`,
  `apmm_normSq_sub_le_right`, `apmm_lyapunov_step_ineq`, `apmm_cross_term_eq_saddleFun_diff`,
  `apmm_cross_term_eq_saddleFun_bar_diff`, `apmm_saddlePoint_step_ineq`,
  `apmm_cross_inner_sub_ge_norm`, `apmm_cross_inner_sub_ge_normSq`, `abs_inner_map_sub_le`:
  stepwise variational, Lyapunov, and Cauchy–Schwarz estimates for the iterates.

## Source correspondence

Formalizes Section 1 and Section 2 (excluding the constant-choice existence lemma) of
Hui Ouyang, *"Alternating Proximity Mapping Method for Strongly Convex-Strongly Concave
Saddle-Point Problems"*, `arXiv:2310.20156v1` (2023).

## Formalization Notes

- **Extended-real domain hypotheses on `ergodic_saddleFun_sub_le` (`Fact 2.1`,
  `ccspp_proximity_stronglyconvex.tex:833-861`)**: adds `hdom : g (weightedErgodicAvg t x k) ≠ ⊤
  ∨ h (weightedErgodicAvg t y k) ≠ ⊤` so that `saddleFun K g h xHat yHat` avoids indeterminate
  `(+∞) - (+∞)` in `EReal`.
- **Extended-real domain hypotheses on `apmm_cross_term_eq_saddleFun_bar_diff`**: in
  extended-real arithmetic (`EReal`), `(+∞) - (+∞) = ⊥` and `(-∞) - (-∞) = ⊥`. When
  $g(\bar{x}^k) = +\infty$ or $h(\bar{y}^{k+1}) = +\infty$, the difference
  $f(\bar{x}^k, y) - f(\bar{x}^k, y^{k+1}) + f(x^{k+1}, \bar{y}^{k+1}) - f(x, \bar{y}^{k+1})$
  becomes indeterminate even when $g(x)$ and $h(y)$ are finite. Including `g xBar ≠ ⊤` and
  `h yBar ≠ ⊤` ensures the identity holds for all $(x, y) \in \mathcal{H}_1 \times
  \mathcal{H}_2$.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2310_20156

/-! ### Saddle-point objective and strong convexity characterization -/

section ObjectiveAndStrongConvexity

private lemma ereal_coe_add_le_of_toReal {r : ℝ} {a b : EReal}
    (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥) (hb_bot : b ≠ ⊥)
    (hfin : b ≠ ⊤ → r + a.toReal ≤ b.toReal) : (r : EReal) + a ≤ b := by
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · exact le_top
  · rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot, ← EReal.coe_add,
      EReal.coe_le_coe_iff]; exact hfin hb_top

/-- The structured saddle-point objective
$f(x, y) = \langle K x, y \rangle + g(x) - h(y)$ on $\mathcal{H}_1 \times \mathcal{H}_2$. -/
@[expose]
noncomputable def saddleFun {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal) (x : H₁) (y : H₂) : EReal :=
  ((⟪K x, y⟫_ℝ : ℝ) : EReal) + g x - h y

/-- Definitional unfolding of `saddleFun`. -/
theorem saddleFun_def {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal) (x : H₁) (y : H₂) :
    saddleFun K g h x y = ((⟪K x, y⟫_ℝ : ℝ) : EReal) + g x - h y := rfl

/-- Evaluation formula for `saddleFun`. -/
@[simp, grind =]
theorem saddleFun_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal) (x : H₁) (y : H₂) :
    saddleFun K g h x y = ((⟪K x, y⟫_ℝ : ℝ) : EReal) + g x - h y := rfl

/-- When $g(x)$ and $h(y)$ are finite, `saddleFun K g h x y` coerces from the real expression
$\langle K x, y \rangle + \mathrm{re}(g(x)) - \mathrm{re}(h(y))$. -/
theorem saddleFun_eq_coe_of_ne_top {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal} {x : H₁} {y : H₂}
    (hg_bot : g x ≠ ⊥) (hg_top : g x ≠ ⊤) (hh_bot : h y ≠ ⊥) (hh_top : h y ≠ ⊤) :
    saddleFun K g h x y = ((⟪K x, y⟫_ℝ + (g x).toReal - (h y).toReal : ℝ) : EReal) := by
  rw [saddleFun_apply]
  conv_lhs => rw [← EReal.coe_toReal hg_top hg_bot, ← EReal.coe_toReal hh_top hh_bot]
  rw [← EReal.coe_add, ← EReal.coe_sub]

private lemma saddleFun_eq_top_of_fst_eq_top {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal} {x : H₁} {y : H₂}
    (hg_top : g x = ⊤) (hh_top : h y ≠ ⊤) : saddleFun K g h x y = ⊤ := by
  rw [saddleFun_apply, hg_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  induction hhy : h y with
  | bot | coe _ => simp
  | top => exact absurd hhy hh_top

private lemma saddleFun_eq_bot_of_snd_eq_top {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal} {x : H₁} {y : H₂}
    (hg_top : g x ≠ ⊤) (hh_top : h y = ⊤) : saddleFun K g h x y = ⊥ := by
  rw [saddleFun_apply, hh_top]
  induction hgx : g x with
  | bot => simp
  | top => exact absurd hgx hg_top
  | coe _ => rw [← EReal.coe_add]; simp

/-- When $g(x) \neq -\infty$ and $h(y) \neq +\infty$, `saddleFun K g h x y ≠ ⊥`. -/
theorem saddleFun_ne_bot_of_ne_top {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal} {x : H₁} {y : H₂}
    (hg_bot : g x ≠ ⊥) (hh_top : h y ≠ ⊤) : saddleFun K g h x y ≠ ⊥ := by
  rcases eq_or_ne (g x) ⊤ with hg_top | hg_top
  · rw [saddleFun_eq_top_of_fst_eq_top hg_top hh_top]; simp
  · rcases eq_or_ne (h y) ⊥ with hh_bot | hh_bot
    · rw [saddleFun_apply, hh_bot, ← EReal.coe_toReal hg_top hg_bot, ← EReal.coe_add]; simp
    · rw [saddleFun_eq_coe_of_ne_top hg_bot hg_top hh_bot hh_top]; exact EReal.coe_ne_bot _

/-- When $g(x) \neq +\infty$ and $h(y) \neq -\infty$, `saddleFun K g h x y ≠ ⊤`. -/
theorem saddleFun_ne_top_of_ne_top {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal} {x : H₁} {y : H₂}
    (hg_top : g x ≠ ⊤) (hh_bot : h y ≠ ⊥) : saddleFun K g h x y ≠ ⊤ := by
  rcases eq_or_ne (h y) ⊤ with hh_top | hh_top
  · rw [saddleFun_eq_bot_of_snd_eq_top hg_top hh_top]; simp
  · rcases eq_or_ne (g x) ⊥ with hg_bot | hg_bot
    · rw [saddleFun_apply, hg_bot, EReal.add_bot]
      induction hhy : h y with
      | bot => exact absurd hhy hh_bot
      | coe _ => simp
      | top => exact absurd hhy hh_top
    · rw [saddleFun_eq_coe_of_ne_top hg_bot hg_top hh_bot hh_top]; exact EReal.coe_ne_top _

/-- Every saddle point $(x^*, y^*)$ of `saddleFun K g h` for proper potentials $g, h$ belongs to
$\mathrm{dom}\,g \times \mathrm{dom}\,h$. -/
theorem isSaddlePointOn_saddleFun_dom {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    (hg : VariationalAnalysis.IsProperPotential g) (hh : VariationalAnalysis.IsProperPotential h)
    {xStar : H₁} {yStar : H₂}
    (hsp : IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar) :
    g xStar ≠ ⊤ ∧ h yStar ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hg.exists_ne_top
  obtain ⟨y₀, hy₀⟩ := hh.exists_ne_top
  have hle : saddleFun K g h xStar y₀ ≤ saddleFun K g h x₀ yStar :=
    hsp x₀ (Set.mem_univ _) y₀ (Set.mem_univ _)
  have hyStar : h yStar ≠ ⊤ := fun htop ↦ by
    rw [saddleFun_eq_bot_of_snd_eq_top hx₀ htop, le_bot_iff] at hle
    exact saddleFun_ne_bot_of_ne_top (hg.ne_bot xStar) hy₀ hle
  refine ⟨fun htop ↦ ?_, hyStar⟩
  rw [saddleFun_eq_top_of_fst_eq_top htop hy₀, top_le_iff] at hle
  exact saddleFun_ne_top_of_ne_top hx₀ (hh.ne_bot yStar) hle

/-- Characterization of a saddle point of `saddleFun K g h` on `Set.univ × Set.univ`. -/
theorem isSaddlePointOn_saddleFun_iff {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal} {xStar : H₁} {yStar : H₂} :
    IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar ↔
      ∀ x y, saddleFun K g h xStar y ≤ saddleFun K g h xStar yStar ∧
        saddleFun K g h xStar yStar ≤ saddleFun K g h x yStar :=
  ⟨fun hsp x y ↦ ⟨hsp xStar (Set.mem_univ _) y (Set.mem_univ _),
      hsp x (Set.mem_univ _) yStar (Set.mem_univ _)⟩,
    fun h x _ y _ ↦ (h x y).1.trans (h x y).2⟩

/-- Equivalence between epigraphical $\gamma$-strong convexity
(`VariationalAnalysis.IsStronglyConvexWith`) and the subdifferential paraboloid inequality for
proper, convex, lower semicontinuous potentials with $\gamma \ge 0$. -/
theorem isStronglyConvexWith_iff_forall_mem_subdifferential_add_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → EReal} {γ : ℝ} (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) (hγ : 0 ≤ γ) :
    VariationalAnalysis.IsStronglyConvexWith γ φ ↔
      ∀ xBar u : H, u ∈ TauCeti.subdifferential (innerₗ H) φ xBar → ∀ x : H,
        ((⟪u, x - xBar⟫_ℝ + (γ / 2) * ‖x - xBar‖ ^ 2 : ℝ) : EReal) + φ xBar ≤ φ x := by
  refine ⟨fun hstr xBar u hu x ↦ ereal_coe_add_le_of_toReal
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu)
    (TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hu) (hφ.ne_bot x) fun hx_top ↦ ?_,
    fun hsub ↦ ?_⟩
  · have hineq := hstr.toReal_add_inner_add_sq_le hu hx_top
    rw [real_inner_comm] at hineq; linarith
  · rw [VariationalAnalysis.isStronglyConvexWith_iff_isSetStronglyMonotone_subdifferential
      hφ hconv hlsc hγ]
    intro xBar yBar u v hu hv
    have h1 := hsub xBar u hu yBar
    have h2 := hsub yBar v hv xBar
    rw [← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu)
        (TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hu),
      ← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hv)
        (TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hv),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
    rw [norm_sub_rev yBar xBar, show yBar - xBar = -(xBar - yBar) by abel, inner_neg_right] at h1
    rw [inner_sub_right]; nth_rw 1 [real_inner_comm]; nth_rw 2 [real_inner_comm]; linarith

end ObjectiveAndStrongConvexity

/-! ### Saddle-point subdifferential and quadratic gap inequalities -/

section SaddlePointInequalities

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}

/-- Subdifferential optimality conditions at a saddle point $(x^*, y^*)$ of
`saddleFun K g h`: $-K^* y^* \in \partial g(x^*)$ and $K x^* \in \partial h(y^*)$. -/
theorem subdifferential_mem_of_isSaddlePoint
    (hg : VariationalAnalysis.IsProperPotential g) (hh : VariationalAnalysis.IsProperPotential h)
    {xStar : H₁} {yStar : H₂}
    (hsp : IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar) :
    -K.adjoint yStar ∈ TauCeti.subdifferential (innerₗ H₁) g xStar ∧
      K xStar ∈ TauCeti.subdifferential (innerₗ H₂) h yStar := by
  obtain ⟨hxStar, hyStar⟩ := isSaddlePointOn_saddleFun_dom hg hh hsp
  have hiff := isSaddlePointOn_saddleFun_iff.mp hsp
  refine ⟨(TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H₁)
      hg.ne_bot hxStar).2 fun x hx ↦ ?_,
    (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H₂)
      hh.ne_bot hyStar).2 fun y hy ↦ ?_⟩
  · have hle := (hiff x yStar).2
    rw [saddleFun_eq_coe_of_ne_top (hg.ne_bot xStar) hxStar (hh.ne_bot yStar) hyStar,
      saddleFun_eq_coe_of_ne_top (hg.ne_bot x) hx (hh.ne_bot yStar) hyStar,
      EReal.coe_le_coe_iff] at hle
    rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      map_sub, inner_sub_left]; linarith
  · have hle := (hiff xStar y).1
    rw [saddleFun_eq_coe_of_ne_top (hg.ne_bot xStar) hxStar (hh.ne_bot y) hy,
      saddleFun_eq_coe_of_ne_top (hg.ne_bot xStar) hxStar (hh.ne_bot yStar) hyStar,
      EReal.coe_le_coe_iff] at hle
    rw [innerₗ_apply_apply, inner_sub_left]; nth_rw 1 [real_inner_comm]; nth_rw 2 [real_inner_comm]
    linarith

/-- Real-valued primal strong-convexity inequality around a saddle point $(x^*, y^*)$. -/
theorem toReal_subgrad_ineq_left_of_isSaddlePoint {μ : ℝ}
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_str : VariationalAnalysis.IsStronglyConvexWith μ g)
    (hh : VariationalAnalysis.IsProperPotential h) {xStar : H₁} {yStar : H₂}
    (hsp : IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar)
    {x : H₁} (hx : g x ≠ ⊤) :
    ⟪-K.adjoint yStar, x - xStar⟫_ℝ + (μ / 2) * ‖x - xStar‖ ^ 2 + (g xStar).toReal ≤
      (g x).toReal := by
  have hineq := hg_str.toReal_add_inner_add_sq_le
    (subdifferential_mem_of_isSaddlePoint hg hh hsp).1 hx
  rw [real_inner_comm] at hineq; linarith

/-- Extended-real primal strong-convexity inequality around a saddle point $(x^*, y^*)$. -/
theorem subgrad_ineq_left_of_isSaddlePoint {μ : ℝ}
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_str : VariationalAnalysis.IsStronglyConvexWith μ g)
    (hh : VariationalAnalysis.IsProperPotential h) {xStar : H₁} {yStar : H₂}
    (hsp : IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar) (x : H₁) :
    ((⟪-K.adjoint yStar, x - xStar⟫_ℝ + (μ / 2) * ‖x - xStar‖ ^ 2 : ℝ) : EReal) + g xStar ≤
      g x :=
  ereal_coe_add_le_of_toReal (isSaddlePointOn_saddleFun_dom hg hh hsp).1 (hg.ne_bot xStar)
    (hg.ne_bot x) fun hx ↦ toReal_subgrad_ineq_left_of_isSaddlePoint hg hg_str hh hsp hx

/-- Real-valued dual strong-convexity inequality around a saddle point $(x^*, y^*)$. -/
theorem toReal_subgrad_ineq_right_of_isSaddlePoint {ν : ℝ}
    (hg : VariationalAnalysis.IsProperPotential g) (hh : VariationalAnalysis.IsProperPotential h)
    (hh_str : VariationalAnalysis.IsStronglyConvexWith ν h) {xStar : H₁} {yStar : H₂}
    (hsp : IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar)
    {y : H₂} (hy : h y ≠ ⊤) :
    ⟪K xStar, y - yStar⟫_ℝ + (ν / 2) * ‖y - yStar‖ ^ 2 + (h yStar).toReal ≤ (h y).toReal := by
  have hineq := hh_str.toReal_add_inner_add_sq_le
    (subdifferential_mem_of_isSaddlePoint hg hh hsp).2 hy
  rw [real_inner_comm] at hineq; linarith

/-- Extended-real dual strong-convexity inequality around a saddle point $(x^*, y^*)$. -/
theorem subgrad_ineq_right_of_isSaddlePoint {ν : ℝ}
    (hg : VariationalAnalysis.IsProperPotential g) (hh : VariationalAnalysis.IsProperPotential h)
    (hh_str : VariationalAnalysis.IsStronglyConvexWith ν h) {xStar : H₁} {yStar : H₂}
    (hsp : IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar) (y : H₂) :
    ((⟪K xStar, y - yStar⟫_ℝ + (ν / 2) * ‖y - yStar‖ ^ 2 : ℝ) : EReal) + h yStar ≤ h y :=
  ereal_coe_add_le_of_toReal (isSaddlePointOn_saddleFun_dom hg hh hsp).2 (hh.ne_bot yStar)
    (hh.ne_bot y) fun hy ↦ toReal_subgrad_ineq_right_of_isSaddlePoint hg hh hh_str hsp hy

/-- Real-valued quadratic gap lower bound at a saddle point $(x^*, y^*)$. -/
theorem toReal_saddleFun_sub_ge_of_isSaddlePoint {μ ν : ℝ}
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_str : VariationalAnalysis.IsStronglyConvexWith μ g)
    (hh : VariationalAnalysis.IsProperPotential h)
    (hh_str : VariationalAnalysis.IsStronglyConvexWith ν h) {xStar : H₁} {yStar : H₂}
    (hsp : IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar)
    {x : H₁} (hx : g x ≠ ⊤) {y : H₂} (hy : h y ≠ ⊤) :
    (μ / 2) * ‖x - xStar‖ ^ 2 + (ν / 2) * ‖y - yStar‖ ^ 2 ≤
      (saddleFun K g h x yStar).toReal - (saddleFun K g h xStar y).toReal := by
  obtain ⟨hxStar, hyStar⟩ := isSaddlePointOn_saddleFun_dom hg hh hsp
  have h1 := toReal_subgrad_ineq_left_of_isSaddlePoint hg hg_str hh hsp hx
  have h2 := toReal_subgrad_ineq_right_of_isSaddlePoint hg hh hh_str hsp hy
  rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, map_sub, inner_sub_right] at h1
  nth_rw 1 [real_inner_comm] at h1; nth_rw 2 [real_inner_comm] at h1; rw [inner_sub_right] at h2
  rw [saddleFun_eq_coe_of_ne_top (hg.ne_bot x) hx (hh.ne_bot yStar) hyStar,
    saddleFun_eq_coe_of_ne_top (hg.ne_bot xStar) hxStar (hh.ne_bot y) hy,
    EReal.toReal_coe, EReal.toReal_coe]; linarith

/-- Extended-real quadratic gap lower bound at a saddle point $(x^*, y^*)$ for all
$(x, y) \in \mathcal{H}_1 \times \mathcal{H}_2$. -/
theorem saddleFun_sub_saddleFun_ge_of_isSaddlePoint {μ ν : ℝ}
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_str : VariationalAnalysis.IsStronglyConvexWith μ g)
    (hh : VariationalAnalysis.IsProperPotential h)
    (hh_str : VariationalAnalysis.IsStronglyConvexWith ν h) {xStar : H₁} {yStar : H₂}
    (hsp : IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar) (x : H₁) (y : H₂) :
    (((μ / 2) * ‖x - xStar‖ ^ 2 + (ν / 2) * ‖y - yStar‖ ^ 2 : ℝ) : EReal) ≤
      saddleFun K g h x yStar - saddleFun K g h xStar y := by
  obtain ⟨hxStar, hyStar⟩ := isSaddlePointOn_saddleFun_dom hg hh hsp
  rcases eq_or_ne (g x) ⊤ with hx | hx
  · rw [saddleFun_eq_top_of_fst_eq_top hx hyStar]
    induction hrhs : saddleFun K g h xStar y with
    | bot | coe _ => simp
    | top => exact absurd hrhs (saddleFun_ne_top_of_ne_top hxStar (hh.ne_bot y))
  rcases eq_or_ne (h y) ⊤ with hy | hy
  · rw [saddleFun_eq_bot_of_snd_eq_top hxStar hy, sub_eq_add_neg]
    change _ ≤ saddleFun K g h x yStar + -⊥
    rw [EReal.neg_bot, EReal.add_top_of_ne_bot (saddleFun_ne_bot_of_ne_top (hg.ne_bot x) hyStar)]
    exact le_top
  have hreal := toReal_saddleFun_sub_ge_of_isSaddlePoint hg hg_str hh hh_str hsp hx hy
  rw [saddleFun_eq_coe_of_ne_top (hg.ne_bot x) hx (hh.ne_bot yStar) hyStar,
    saddleFun_eq_coe_of_ne_top (hg.ne_bot xStar) hxStar (hh.ne_bot y) hy,
    EReal.toReal_coe, EReal.toReal_coe] at hreal
  rw [saddleFun_eq_coe_of_ne_top (hg.ne_bot x) hx (hh.ne_bot yStar) hyStar,
    saddleFun_eq_coe_of_ne_top (hg.ne_bot xStar) hxStar (hh.ne_bot y) hy,
    ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact hreal

end SaddlePointInequalities

/-! ### Weighted ergodic averages and saddle-point gap bounds -/

section WeightedErgodicAverages

/-- Weighted ergodic average
$\hat{z}_k = \bigl(\sum_{j=0}^k t_j\bigr)^{-1} \sum_{i=0}^k t_i z_{i+1}$. -/
@[expose]
noncomputable def weightedErgodicAvg {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (t : ℕ → ℝ) (z : ℤ → H) (k : ℕ) : H :=
  (∑ j ∈ Finset.range (k + 1), t j)⁻¹ • ∑ i ∈ Finset.range (k + 1), t i • z (i + 1)

/-- Definitional unfolding of `weightedErgodicAvg`. -/
theorem weightedErgodicAvg_def {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (t : ℕ → ℝ) (z : ℤ → H) (k : ℕ) :
    weightedErgodicAvg t z k =
      (∑ j ∈ Finset.range (k + 1), t j)⁻¹ • ∑ i ∈ Finset.range (k + 1), t i • z (i + 1) := rfl

/-- Evaluation formula for `weightedErgodicAvg`. -/
@[simp, grind =]
theorem weightedErgodicAvg_apply {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (t : ℕ → ℝ) (z : ℤ → H) (k : ℕ) :
    weightedErgodicAvg t z k =
      (∑ j ∈ Finset.range (k + 1), t j)⁻¹ • ∑ i ∈ Finset.range (k + 1), t i • z (i + 1) := rfl

/-- Variance-type squared-norm identity for `weightedErgodicAvg`. -/
theorem weightedErgodicAvg_normSq_sub_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t : ℕ → ℝ) (z : ℤ → H) (k : ℕ) (ht_sum : 0 < ∑ j ∈ Finset.range (k + 1), t j) :
    (∑ j ∈ Finset.range (k + 1), t j)⁻¹ *
        ∑ i ∈ Finset.range (k + 1), t i * ‖z (i + 1)‖ ^ 2 -
        ‖weightedErgodicAvg t z k‖ ^ 2 =
      (∑ j ∈ Finset.range (k + 1), t j)⁻¹ *
        ∑ i ∈ Finset.range (k + 1), t i * ‖z (i + 1) - weightedErgodicAvg t z k‖ ^ 2 := by
  set S : ℝ := ∑ j ∈ Finset.range (k + 1), t j
  set w : H := weightedErgodicAvg t z k
  have hSw : S • w = ∑ i ∈ Finset.range (k + 1), t i • z (i + 1) := by
    dsimp only [w]
    rw [weightedErgodicAvg_apply, smul_smul, mul_inv_cancel₀ ht_sum.ne', one_smul]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      t i * ‖z (i + 1) - w‖ ^ 2 =
        t i * ‖z (i + 1)‖ ^ 2 - 2 * ⟪t i • z (i + 1), w⟫_ℝ + t i * ‖w‖ ^ 2 := fun i _ ↦ by
    rw [norm_sub_sq_real (z (i + 1)) w, real_inner_smul_left]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← sum_inner, ← hSw, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ← Finset.sum_mul]
  change S⁻¹ * ∑ i ∈ Finset.range (k + 1), t i * ‖z (i + 1)‖ ^ 2 - ‖w‖ ^ 2 =
    S⁻¹ * (∑ i ∈ Finset.range (k + 1), t i * ‖z (i + 1)‖ ^ 2 - 2 * (S * ‖w‖ ^ 2) + S * ‖w‖ ^ 2)
  have hS : S⁻¹ * (S * ‖w‖ ^ 2) = ‖w‖ ^ 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ ht_sum.ne', one_mul]
  rw [mul_add, mul_sub, show S⁻¹ * (2 * (S * ‖w‖ ^ 2)) = 2 * (S⁻¹ * (S * ‖w‖ ^ 2)) by ring, hS]
  ring

/-- Convexity of the effective domain implies `weightedErgodicAvg t z k ∈ dom φ` whenever each
active iterate lies in `dom φ`. -/
theorem weightedErgodicAvg_mem_dom_of_forall
    {H : Type*} [AddCommGroup H] [Module ℝ H]
    {φ : H → EReal} (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    {t : ℕ → ℝ} {z : ℤ → H} {k : ℕ}
    (ht_nonneg : ∀ i ≤ k, 0 ≤ t i) (ht_sum : 0 < ∑ j ∈ Finset.range (k + 1), t j)
    (hz : ∀ i ≤ k, φ (z (i + 1)) ≠ ⊤) :
    φ (weightedErgodicAvg t z k) ≠ ⊤ := by
  have hmem := (TauCeti.convex_setOf_ne_top hconv).centerMass_mem
    (fun i hi ↦ ht_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    ht_sum (fun i hi ↦ hz i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  simpa only [Finset.centerMass, weightedErgodicAvg_apply, Nat.succ_eq_add_one,
    Set.mem_ofPred_eq] using hmem

/-- Strongly convex Jensen inequality for `weightedErgodicAvg`. -/
theorem weightedErgodicAvg_le_of_isStronglyConvexWith
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} {γ : ℝ} (hbot : ∀ x, φ x ≠ ⊥)
    (hstr : VariationalAnalysis.IsStronglyConvexWith γ φ)
    {t : ℕ → ℝ} {z : ℤ → H} {k : ℕ}
    (ht_nonneg : ∀ i ≤ k, 0 ≤ t i) (ht_sum : 0 < ∑ j ∈ Finset.range (k + 1), t j)
    (hz : ∀ i ≤ k, φ (z (i + 1)) ≠ ⊤) :
    (φ (weightedErgodicAvg t z k)).toReal +
        (γ / 2) * ((∑ j ∈ Finset.range (k + 1), t j)⁻¹ *
          ∑ i ∈ Finset.range (k + 1), t i * ‖z (i + 1) - weightedErgodicAvg t z k‖ ^ 2) ≤
      (∑ j ∈ Finset.range (k + 1), t j)⁻¹ *
        ∑ i ∈ Finset.range (k + 1), t i * (φ (z (i + 1))).toReal := by
  set S : ℝ := ∑ j ∈ Finset.range (k + 1), t j
  have hconvOn : ConvexOn ℝ {x : H | φ x ≠ ⊤} (fun x ↦ (φ x).toReal - γ / 2 * ‖x‖ ^ 2) :=
    strongConvexOn_iff_convex.mp
      ((VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hbot).mp hstr)
  have hjensen := hconvOn.map_centerMass_le
    (fun i hi ↦ ht_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    ht_sum (fun i hi ↦ hz i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  simp only [Finset.centerMass, Function.comp_def, smul_eq_mul, Nat.succ_eq_add_one] at hjensen
  rw [← weightedErgodicAvg_apply] at hjensen
  have hsub : ∑ i ∈ Finset.range (k + 1), t i * ((φ (z (i + 1))).toReal - γ / 2 * ‖z (i + 1)‖ ^ 2) =
      ∑ i ∈ Finset.range (k + 1), t i * (φ (z (i + 1))).toReal -
        (γ / 2) * ∑ i ∈ Finset.range (k + 1), t i * ‖z (i + 1)‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsub, mul_sub] at hjensen
  have hvar := weightedErgodicAvg_normSq_sub_eq t z k ht_sum
  change _ ≤ S⁻¹ * _
  simp_rw [show ∑ i ∈ Finset.range (k + 1), t i = S from rfl] at hjensen hvar
  have hmul := congrArg (fun u ↦ (γ / 2) * u) hvar
  ring_nf at hmul hjensen ⊢
  linarith [hmul, hjensen]

/-- Convex-combination norm bound for `weightedErgodicAvg`. -/
theorem weightedErgodicAvg_sub_norm_le
    {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {t : ℕ → ℝ} {z : ℤ → H} {zStar : H} {R : ℝ} {k : ℕ}
    (ht_nonneg : ∀ i ≤ k, 0 ≤ t i) (ht_sum : 0 < ∑ j ∈ Finset.range (k + 1), t j)
    (hz : ∀ i ≤ k, ‖z (i + 1) - zStar‖ ≤ R) :
    ‖weightedErgodicAvg t z k - zStar‖ ≤ R := by
  set S : ℝ := ∑ j ∈ Finset.range (k + 1), t j
  have hdiff : weightedErgodicAvg t z k - zStar =
      S⁻¹ • ∑ i ∈ Finset.range (k + 1), t i • (z (i + 1) - zStar) := by
    rw [weightedErgodicAvg_apply, Finset.smul_sum, Finset.smul_sum]
    have hstar : ∑ i ∈ Finset.range (k + 1), S⁻¹ • t i • zStar = zStar := by
      rw [← Finset.smul_sum, ← Finset.sum_smul, smul_smul, inv_mul_cancel₀ ht_sum.ne', one_smul]
    conv_lhs => rhs; rw [← hstar]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_sub, ← smul_sub]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_sum.le)]
  calc S⁻¹ * ‖∑ i ∈ Finset.range (k + 1), t i • (z (i + 1) - zStar)‖
      ≤ S⁻¹ * ∑ i ∈ Finset.range (k + 1), ‖t i • (z (i + 1) - zStar)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr ht_sum.le)
    _ = S⁻¹ * ∑ i ∈ Finset.range (k + 1), t i * ‖z (i + 1) - zStar‖ := by
        congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg
          (ht_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))]
    _ ≤ S⁻¹ * ∑ i ∈ Finset.range (k + 1), t i * R :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (hz i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
          (ht_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) (inv_nonneg.mpr ht_sum.le)
    _ = R := by rw [← Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ ht_sum.ne', one_mul]

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, ((f i : ℝ) : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih, ← EReal.coe_add]

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  induction a <;> induction b <;> simp_all

private lemma ereal_sub_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊤) : a - b ≠ ⊥ := by
  induction a <;> induction b <;> simp_all [← EReal.coe_sub]

private lemma ereal_top_sub_of_ne_top {b : EReal} (hb : b ≠ ⊤) : (⊤ : EReal) - b = ⊤ := by
  induction b <;> simp_all

private lemma ereal_sub_top_of_ne_top {a : EReal} (ha : a ≠ ⊤) : a - (⊤ : EReal) = ⊥ := by
  induction a <;> simp_all

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hbot : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ereal_add_ne_bot (hbot a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj))

private lemma sum_ereal_eq_top_of_mem {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hbot : ∀ i ∈ s, f i ≠ ⊥) (htop : ∃ i ∈ s, f i = ⊤) : ∑ i ∈ s, f i = ⊤ := by
  classical
  induction s using Finset.induction with
  | empty => obtain ⟨_, h, _⟩ := htop; simp at h
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hbot_s := sum_ereal_ne_bot s f fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj)
    obtain ⟨i, hi, hit⟩ := htop
    rcases Finset.mem_insert.mp hi with rfl | his
    · rw [hit]; exact EReal.top_add_of_ne_bot hbot_s
    · rw [ih (fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj)) ⟨i, his, hit⟩]
      exact EReal.add_top_of_ne_bot (hbot a (Finset.mem_insert_self a s))

private lemma weightedErgodicAvg_if_pos_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (t : ℕ → ℝ) (ht_nonneg : ∀ j, 0 ≤ t j) (k : ℕ) (z : ℤ → V) (z₀ : V) :
    weightedErgodicAvg t (fun i ↦ if 0 < t (i - 1).toNat then z i else z₀) k =
      weightedErgodicAvg t z k := by
  rw [weightedErgodicAvg_apply, weightedErgodicAvg_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hid : (((i + 1 : ℤ) - 1).toNat) = i := by omega
  rw [hid]
  split_ifs with hi
  · rfl
  · simp [le_antisymm (not_lt.mp hi) (ht_nonneg i)]

private lemma sum_mul_if_pos_eq (t : ℕ → ℝ) (ht_nonneg : ∀ j, 0 ≤ t j) (k : ℕ)
    (a b : ℕ → EReal) (hab : ∀ j ≤ k, 0 < t j → a j = b j) :
    ∑ j ∈ Finset.range (k + 1), ((t j : ℝ) : EReal) * a j =
      ∑ j ∈ Finset.range (k + 1), ((t j : ℝ) : EReal) * b j := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  by_cases htj : 0 < t j
  · rw [hab j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) htj]
  · rw [le_antisymm (not_lt.mp htj) (ht_nonneg j), EReal.coe_zero, zero_mul, zero_mul]

private lemma mem_dom_weightedErgodicAvg_of_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {φ : V → EReal} (hφ_conv : Convex ℝ {p : V × ℝ | φ p.1 ≤ p.2})
    {t : ℕ → ℝ} {k : ℕ} (ht_nonneg : ∀ j, 0 ≤ t j)
    (ht_sum : 0 < ∑ i ∈ Finset.range (k + 1), t i)
    {z : ℤ → V} {z₀ : V} (hz₀ : φ z₀ ≠ ⊤) (hz : ∀ j ≤ k, 0 < t j → φ (z (j + 1)) ≠ ⊤) :
    φ (weightedErgodicAvg t z k) ≠ ⊤ := by
  classical
  rw [← weightedErgodicAvg_if_pos_eq t ht_nonneg k z z₀]
  refine weightedErgodicAvg_mem_dom_of_forall hφ_conv (fun i _ ↦ ht_nonneg i) ht_sum fun j hj ↦ ?_
  have hid : (((j + 1 : ℤ) - 1).toNat) = j := by omega
  rw [hid]; split_ifs with htj <;> [exact hz j hj htj; exact hz₀]

private lemma inv_sum_mul_saddleFun_sub_eq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    (hg : VariationalAnalysis.IsProperPotential g) (hh : VariationalAnalysis.IsProperPotential h)
    (t : ℕ → ℝ) (S : ℝ) (k : ℕ) (u₁ u₂ : ℕ → H₁) (v₁ v₂ : ℕ → H₂)
    (hu₁ : ∀ j ≤ k, g (u₁ j) ≠ ⊤) (hv₁ : ∀ j ≤ k, h (v₁ j) ≠ ⊤)
    (hu₂ : ∀ j ≤ k, g (u₂ j) ≠ ⊤) (hv₂ : ∀ j ≤ k, h (v₂ j) ≠ ⊤) :
    (((S⁻¹ : ℝ) : EReal) * ∑ j ∈ Finset.range (k + 1), ((t j : ℝ) : EReal) *
        (saddleFun K g h (u₁ j) (v₁ j) - saddleFun K g h (u₂ j) (v₂ j))) =
      ((S⁻¹ * ∑ j ∈ Finset.range (k + 1), t j * ⟪K (u₁ j), v₁ j⟫_ℝ +
        S⁻¹ * ∑ j ∈ Finset.range (k + 1), t j * (g (u₁ j)).toReal -
        S⁻¹ * ∑ j ∈ Finset.range (k + 1), t j * (h (v₁ j)).toReal -
        S⁻¹ * ∑ j ∈ Finset.range (k + 1), t j * ⟪K (u₂ j), v₂ j⟫_ℝ -
        S⁻¹ * ∑ j ∈ Finset.range (k + 1), t j * (g (u₂ j)).toReal +
        S⁻¹ * ∑ j ∈ Finset.range (k + 1), t j * (h (v₂ j)).toReal : ℝ) : EReal) := by
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ((t j : ℝ) : EReal) * (saddleFun K g h (u₁ j) (v₁ j) - saddleFun K g h (u₂ j) (v₂ j)) =
      ((t j * ((⟪K (u₁ j), v₁ j⟫_ℝ + (g (u₁ j)).toReal - (h (v₁ j)).toReal) -
        (⟪K (u₂ j), v₂ j⟫_ℝ + (g (u₂ j)).toReal - (h (v₂ j)).toReal)) : ℝ) : EReal) := fun j hj ↦ by
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [saddleFun_eq_coe_of_ne_top (hg.ne_bot _) (hu₁ j hj') (hh.ne_bot _) (hv₁ j hj'),
      saddleFun_eq_coe_of_ne_top (hg.ne_bot _) (hu₂ j hj') (hh.ne_bot _) (hv₂ j hj'),
      ← EReal.coe_sub, ← EReal.coe_mul]
  rw [Finset.sum_congr rfl hterm, ereal_coe_sum, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring

private lemma ergodic_saddleFun_sub_le_finite
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    (hg : VariationalAnalysis.IsProperPotential g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hh : VariationalAnalysis.IsProperPotential h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    {xStar : H₁} {yStar : H₂}
    (hsp : IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar)
    {x : ℤ → H₁} {y : ℤ → H₂} {t : ℕ → ℝ} {k : ℕ}
    (ht_nonneg : ∀ j, 0 ≤ t j) (ht_sum : 0 < ∑ i ∈ Finset.range (k + 1), t i)
    (hx : ∀ j ≤ k, g (x (j + 1)) ≠ ⊤) (hy : ∀ j ≤ k, h (y (j + 1)) ≠ ⊤) :
    (saddleFun K g h (weightedErgodicAvg t x k) (weightedErgodicAvg t y k) -
        saddleFun K g h xStar yStar ≤
      (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range (k + 1), ((t j : ℝ) : EReal) *
          (saddleFun K g h (x (j + 1)) (weightedErgodicAvg t y k) -
            saddleFun K g h xStar (y (j + 1)))) ∧
    (saddleFun K g h xStar yStar -
        saddleFun K g h (weightedErgodicAvg t x k) (weightedErgodicAvg t y k) ≤
      (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range (k + 1), ((t j : ℝ) : EReal) *
          (saddleFun K g h (x (j + 1)) yStar -
            saddleFun K g h (weightedErgodicAvg t x k) (y (j + 1)))) := by
  set S : ℝ := ∑ i ∈ Finset.range (k + 1), t i
  set xHat : H₁ := weightedErgodicAvg t x k
  set yHat : H₂ := weightedErgodicAvg t y k
  obtain ⟨hxStar, hyStar⟩ := isSaddlePointOn_saddleFun_dom hg hh hsp
  have hxHat := weightedErgodicAvg_mem_dom_of_forall hg_conv (fun i _ ↦ ht_nonneg i) ht_sum hx
  have hyHat := weightedErgodicAvg_mem_dom_of_forall hh_conv (fun i _ ↦ ht_nonneg i) ht_sum hy
  have hg_jensen :
      (g xHat).toReal ≤ S⁻¹ * ∑ j ∈ Finset.range (k + 1), t j * (g (x (j + 1))).toReal := by
    simpa [xHat, S] using weightedErgodicAvg_le_of_isStronglyConvexWith hg.ne_bot
      (VariationalAnalysis.isStronglyConvexWith_zero_iff.mpr hg_conv)
      (fun i _ ↦ ht_nonneg i) ht_sum hx
  have hh_jensen :
      (h yHat).toReal ≤ S⁻¹ * ∑ j ∈ Finset.range (k + 1), t j * (h (y (j + 1))).toReal := by
    simpa [yHat, S] using weightedErgodicAvg_le_of_isStronglyConvexWith hh.ne_bot
      (VariationalAnalysis.isStronglyConvexWith_zero_iff.mpr hh_conv)
      (fun i _ ↦ ht_nonneg i) ht_sum hy
  have hKx_sum : ∀ y' : H₂,
      S⁻¹ * ∑ j ∈ Finset.range (k + 1), t j * ⟪K (x (j + 1)), y'⟫_ℝ = ⟪K xHat, y'⟫_ℝ := fun y' ↦ by
    have h1 : ∑ j ∈ Finset.range (k + 1), t j * ⟪K (x (j + 1)), y'⟫_ℝ =
        ⟪K (∑ j ∈ Finset.range (k + 1), t j • x (j + 1)), y'⟫_ℝ := by
      rw [map_sum, sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, real_inner_smul_left]
    rw [h1, ← real_inner_smul_left, ← map_smul, ← weightedErgodicAvg_apply]
  have hKy_sum : ∀ x' : H₁,
      S⁻¹ * ∑ j ∈ Finset.range (k + 1), t j * ⟪K x', y (j + 1)⟫_ℝ = ⟪K x', yHat⟫_ℝ := fun x' ↦ by
    have h1 : ∑ j ∈ Finset.range (k + 1), t j * ⟪K x', y (j + 1)⟫_ℝ =
        ⟪K x', ∑ j ∈ Finset.range (k + 1), t j • y (j + 1)⟫_ℝ := by
      rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right]
    rw [h1, ← real_inner_smul_right, ← weightedErgodicAvg_apply]
  have hconst_sum : ∀ c : ℝ, S⁻¹ * ∑ j ∈ Finset.range (k + 1), t j * c = c := fun c ↦ by
    rw [← Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ ht_sum.ne', one_mul]
  have hsp_iff := isSaddlePointOn_saddleFun_iff.mp hsp
  refine ⟨?_, ?_⟩
  · rw [inv_sum_mul_saddleFun_sub_eq hg hh t S k (fun j ↦ x (j + 1)) (fun _ ↦ xStar)
        (fun _ ↦ yHat) (fun j ↦ y (j + 1)) hx (fun _ _ ↦ hyHat) (fun _ _ ↦ hxStar) hy,
      saddleFun_eq_coe_of_ne_top (hg.ne_bot _) hxHat (hh.ne_bot _) hyHat,
      saddleFun_eq_coe_of_ne_top (hg.ne_bot _) hxStar (hh.ne_bot _) hyStar,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsp1 := (hsp_iff xHat yHat).1
    rw [saddleFun_eq_coe_of_ne_top (hg.ne_bot _) hxStar (hh.ne_bot _) hyHat,
      saddleFun_eq_coe_of_ne_top (hg.ne_bot _) hxStar (hh.ne_bot _) hyStar,
      EReal.coe_le_coe_iff] at hsp1
    rw [hKx_sum yHat, hKy_sum xStar, hconst_sum (h yHat).toReal, hconst_sum (g xStar).toReal]
    linarith
  · rw [inv_sum_mul_saddleFun_sub_eq hg hh t S k (fun j ↦ x (j + 1)) (fun _ ↦ xHat)
        (fun _ ↦ yStar) (fun j ↦ y (j + 1)) hx (fun _ _ ↦ hyStar) (fun _ _ ↦ hxHat) hy,
      saddleFun_eq_coe_of_ne_top (hg.ne_bot _) hxStar (hh.ne_bot _) hyStar,
      saddleFun_eq_coe_of_ne_top (hg.ne_bot _) hxHat (hh.ne_bot _) hyHat,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsp2 := (hsp_iff xHat yHat).2
    rw [saddleFun_eq_coe_of_ne_top (hg.ne_bot _) hxStar (hh.ne_bot _) hyStar,
      saddleFun_eq_coe_of_ne_top (hg.ne_bot _) hxHat (hh.ne_bot _) hyStar,
      EReal.coe_le_coe_iff] at hsp2
    rw [hKx_sum yStar, hKy_sum xHat, hconst_sum (h yStar).toReal, hconst_sum (g xHat).toReal]
    linarith

private lemma sum_mul_saddleFun_sub_eq_top
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    (hg : VariationalAnalysis.IsProperPotential g) (hh : VariationalAnalysis.IsProperPotential h)
    {t : ℕ → ℝ} (ht_nonneg : ∀ j, 0 ≤ t j) (k : ℕ) (a c : ℕ → H₁) (b d : ℕ → H₂)
    (hb_top : ∀ j ≤ k, h (b j) ≠ ⊤) (hc_top : ∀ j ≤ k, g (c j) ≠ ⊤)
    (j₀ : ℕ) (hj₀ : j₀ ≤ k) (htj₀ : 0 < t j₀) (hinf : g (a j₀) = ⊤ ∨ h (d j₀) = ⊤) :
    ∑ j ∈ Finset.range (k + 1), ((t j : ℝ) : EReal) *
      (saddleFun K g h (a j) (b j) - saddleFun K g h (c j) (d j)) = ⊤ := by
  refine sum_ereal_eq_top_of_mem _ _ (fun j hj ↦ ?_)
    ⟨j₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hj₀), ?_⟩
  · have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _),
      .inr (ereal_sub_ne_bot (saddleFun_ne_bot_of_ne_top (hg.ne_bot _) (hb_top j hj'))
        (saddleFun_ne_top_of_ne_top (hc_top j hj') (hh.ne_bot _))),
      .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 (ht_nonneg j))⟩
  · rcases hinf with ha | hd
    · rw [saddleFun_eq_top_of_fst_eq_top ha (hb_top j₀ hj₀),
        ereal_top_sub_of_ne_top (saddleFun_ne_top_of_ne_top (hc_top j₀ hj₀) (hh.ne_bot _)),
        EReal.coe_mul_top_of_pos htj₀]
    · rw [saddleFun_eq_bot_of_snd_eq_top (hc_top j₀ hj₀) hd, sub_eq_add_neg]
      change ((t j₀ : ℝ) : EReal) * (saddleFun K g h (a j₀) (b j₀) + -⊥) = ⊤
      rw [EReal.neg_bot,
        EReal.add_top_of_ne_bot (saddleFun_ne_bot_of_ne_top (hg.ne_bot _) (hb_top j₀ hj₀)),
        EReal.coe_mul_top_of_pos htj₀]

private lemma inv_sum_mul_saddleFun_sub_eq_top
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    (hg : VariationalAnalysis.IsProperPotential g) (hh : VariationalAnalysis.IsProperPotential h)
    {t : ℕ → ℝ} (ht_nonneg : ∀ j, 0 ≤ t j) {k : ℕ}
    (ht_sum : 0 < ∑ i ∈ Finset.range (k + 1), t i)
    (lhs : EReal) (a c : ℕ → H₁) (b d : ℕ → H₂)
    (hb_top : ∀ j ≤ k, h (b j) ≠ ⊤) (hc_top : ∀ j ≤ k, g (c j) ≠ ⊤)
    (j₀ : ℕ) (hj₀ : j₀ ≤ k) (htj₀ : 0 < t j₀) (hinf : g (a j₀) = ⊤ ∨ h (d j₀) = ⊤) :
    lhs ≤ (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ : ℝ) : EReal) *
      ∑ j ∈ Finset.range (k + 1), ((t j : ℝ) : EReal) *
        (saddleFun K g h (a j) (b j) - saddleFun K g h (c j) (d j)) := by
  rw [sum_mul_saddleFun_sub_eq_top hg hh ht_nonneg k a c b d hb_top hc_top j₀ hj₀ htj₀ hinf,
    EReal.coe_mul_top_of_pos (inv_pos.mpr ht_sum)]
  exact le_top

/-- Weighted ergodic saddle-point gap inequalities for `saddleFun K g h` in `EReal`
when at least one of the averaged iterates lies in the effective domain. -/
theorem ergodic_saddleFun_sub_le
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    (hg : VariationalAnalysis.IsProperPotential g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hh : VariationalAnalysis.IsProperPotential h) (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2})
    {xStar : H₁} {yStar : H₂}
    (hsp : IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar)
    (x : ℤ → H₁) (y : ℤ → H₂) (t : ℕ → ℝ) (ht_nonneg : ∀ j, 0 ≤ t j) (ht_zero : 0 < t 0) (k : ℕ)
    (hdom : g (weightedErgodicAvg t x k) ≠ ⊤ ∨ h (weightedErgodicAvg t y k) ≠ ⊤) :
    (saddleFun K g h (weightedErgodicAvg t x k) (weightedErgodicAvg t y k) -
        saddleFun K g h xStar yStar ≤
      (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range (k + 1), ((t j : ℝ) : EReal) *
          (saddleFun K g h (x (j + 1)) (weightedErgodicAvg t y k) -
            saddleFun K g h xStar (y (j + 1)))) ∧
    (saddleFun K g h xStar yStar -
        saddleFun K g h (weightedErgodicAvg t x k) (weightedErgodicAvg t y k) ≤
      (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range (k + 1), ((t j : ℝ) : EReal) *
          (saddleFun K g h (x (j + 1)) yStar -
            saddleFun K g h (weightedErgodicAvg t x k) (y (j + 1)))) := by
  classical
  set xHat : H₁ := weightedErgodicAvg t x k
  set yHat : H₂ := weightedErgodicAvg t y k
  have ht_sum : 0 < ∑ i ∈ Finset.range (k + 1), t i :=
    Finset.sum_pos' (fun i _ ↦ ht_nonneg i) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k), ht_zero⟩
  obtain ⟨hxStar, hyStar⟩ := isSaddlePointOn_saddleFun_dom hg hh hsp
  by_cases hx_pos : ∀ j ≤ k, 0 < t j → g (x (j + 1)) ≠ ⊤
  · by_cases hy_pos : ∀ j ≤ k, 0 < t j → h (y (j + 1)) ≠ ⊤
    · let x' : ℤ → H₁ := fun i ↦ if 0 < t (i - 1).toNat then x i else xStar
      let y' : ℤ → H₂ := fun i ↦ if 0 < t (i - 1).toNat then y i else yStar
      have hmain := ergodic_saddleFun_sub_le_finite hg hg_conv hh hh_conv hsp (x := x') (y := y')
        ht_nonneg ht_sum
        (fun j hj ↦ by
          have hid : (((j + 1 : ℤ) - 1).toNat) = j := by omega
          dsimp only [x']; rw [hid]; split_ifs with htj <;> [exact hx_pos j hj htj; exact hxStar])
        (fun j hj ↦ by
          have hid : (((j + 1 : ℤ) - 1).toNat) = j := by omega
          dsimp only [y']; rw [hid]; split_ifs with htj <;> [exact hy_pos j hj htj; exact hyStar])
      rw [weightedErgodicAvg_if_pos_eq t ht_nonneg k x xStar,
        weightedErgodicAvg_if_pos_eq t ht_nonneg k y yStar] at hmain
      have hs1 := sum_mul_if_pos_eq t ht_nonneg k
        (fun j ↦ saddleFun K g h (x' (j + 1)) yHat - saddleFun K g h xStar (y' (j + 1)))
        (fun j ↦ saddleFun K g h (x (j + 1)) yHat - saddleFun K g h xStar (y (j + 1)))
        fun j _ htj ↦ by
          have hid : (((j + 1 : ℤ) - 1).toNat) = j := by omega
          dsimp only [x', y']; rw [hid]; split_ifs; rfl
      have hs2 := sum_mul_if_pos_eq t ht_nonneg k
        (fun j ↦ saddleFun K g h (x' (j + 1)) yStar - saddleFun K g h xHat (y' (j + 1)))
        (fun j ↦ saddleFun K g h (x (j + 1)) yStar - saddleFun K g h xHat (y (j + 1)))
        fun j _ htj ↦ by
          have hid : (((j + 1 : ℤ) - 1).toNat) = j := by omega
          dsimp only [x', y']; rw [hid]; split_ifs; rfl
      rwa [hs1, hs2] at hmain
    · push Not at hy_pos
      obtain ⟨j₀, hj₀, htj₀, hyj₀⟩ := hy_pos
      have hxHat := mem_dom_weightedErgodicAvg_of_pos hg_conv ht_nonneg ht_sum hxStar hx_pos
      refine ⟨?_, inv_sum_mul_saddleFun_sub_eq_top hg hh ht_nonneg ht_sum _ _ _ _ _
        (fun _ _ ↦ hyStar) (fun _ _ ↦ hxHat) j₀ hj₀ htj₀ (.inr hyj₀)⟩
      rcases eq_or_ne (h yHat) ⊤ with hyHat | hyHat
      · rw [saddleFun_eq_bot_of_snd_eq_top hxHat hyHat, sub_eq_add_neg, EReal.bot_add]; exact bot_le
      · exact inv_sum_mul_saddleFun_sub_eq_top hg hh ht_nonneg ht_sum _ _ _ _ _
          (fun _ _ ↦ hyHat) (fun _ _ ↦ hxStar) j₀ hj₀ htj₀ (.inr hyj₀)
  · push Not at hx_pos
    obtain ⟨j₀, hj₀, htj₀, hxj₀⟩ := hx_pos
    by_cases hyHat : h yHat = ⊤
    · have hxHat : g xHat ≠ ⊤ := hdom.resolve_right (not_not.mpr hyHat)
      refine ⟨?_, ?_⟩
      · rw [saddleFun_eq_bot_of_snd_eq_top hxHat hyHat, sub_eq_add_neg, EReal.bot_add]; exact bot_le
      have hy_not_pos : ¬ ∀ j ≤ k, 0 < t j → h (y (j + 1)) ≠ ⊤ := fun hy_pos ↦
        absurd (mem_dom_weightedErgodicAvg_of_pos hh_conv ht_nonneg ht_sum hyStar hy_pos)
          (not_not.mpr hyHat)
      push Not at hy_not_pos
      obtain ⟨j₁, hj₁, htj₁, hyj₁⟩ := hy_not_pos
      exact inv_sum_mul_saddleFun_sub_eq_top hg hh ht_nonneg ht_sum _ _ _ _ _
        (fun _ _ ↦ hyStar) (fun _ _ ↦ hxHat) j₁ hj₁ htj₁ (.inr hyj₁)
    · refine ⟨inv_sum_mul_saddleFun_sub_eq_top hg hh ht_nonneg ht_sum _ _ _ _ _
        (fun _ _ ↦ hyHat) (fun _ _ ↦ hxStar) j₀ hj₀ htj₀ (.inl hxj₀), ?_⟩
      rcases eq_or_ne (g xHat) ⊤ with hxHat | hxHat
      · rw [saddleFun_eq_top_of_fst_eq_top hxHat hyHat,
          ereal_sub_top_of_ne_top (saddleFun_ne_top_of_ne_top hxStar (hh.ne_bot _))]; exact bot_le
      · exact inv_sum_mul_saddleFun_sub_eq_top hg hh ht_nonneg ht_sum _ _ _ _ _
          (fun _ _ ↦ hyStar) (fun _ _ ↦ hxHat) j₀ hj₀ htj₀ (.inl hxj₀)

end WeightedErgodicAverages

/-! ### Alternating proximity mapping method iterates -/

section APMMSequence

/-- Auxiliary state tuple $(x^k, y^k, \bar{x}^k, \bar{y}^k)$ for the alternating proximity
mapping method iteration. -/
@[expose] noncomputable def apmmState {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
    (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ) (x₀ : H₁) (y₀ : H₂) :
    ℕ → H₁ × H₂ × H₁ × H₂
  | 0 => (x₀, y₀, x₀, y₀)
  | k + 1 =>
    let s := apmmState K g h τ σ α β x₀ y₀ k
    let yNext := VariationalAnalysis.proximalOp h (σ k) ((σ k : ℝ) • K s.2.2.1 + s.2.1)
    let yBarNext := yNext + β k • (yNext - s.2.1)
    let xNext := VariationalAnalysis.proximalOp g (τ k) (-(τ k : ℝ) • K.adjoint yBarNext + s.1)
    (xNext, yNext, xNext + α k • (xNext - s.1), yBarNext)

/-- Primal iterate sequence $\{x^k\}_{k \ge -1}$ of the alternating proximity mapping method
(with $x^{-1} = x^0 = x_0$). -/
@[expose] noncomputable def apmmX {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
    (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ) (x₀ : H₁) (y₀ : H₂) : ℤ → H₁
  | (n : ℕ) => (apmmState K g h τ σ α β x₀ y₀ n).1
  | Int.negSucc _ => x₀

/-- Dual iterate sequence $\{y^k\}_{k \ge -1}$ of the alternating proximity mapping method
(with $y^{-1} = y^0 = y_0$). -/
@[expose] noncomputable def apmmY {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
    (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ) (x₀ : H₁) (y₀ : H₂) : ℤ → H₂
  | (n : ℕ) => (apmmState K g h τ σ α β x₀ y₀ n).2.1
  | Int.negSucc _ => y₀

/-- Extrapolated primal iterate sequence $\{\bar{x}^k\}_{k \ge 0}$ of the alternating proximity
mapping method. -/
@[expose] noncomputable def apmmXBar {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
    (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ) (x₀ : H₁) (y₀ : H₂) (k : ℕ) : H₁ :=
  (apmmState K g h τ σ α β x₀ y₀ k).2.2.1

/-- Extrapolated dual iterate sequence $\{\bar{y}^k\}_{k \ge 0}$ of the alternating proximity
mapping method. -/
@[expose] noncomputable def apmmYBar {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
    (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ) (x₀ : H₁) (y₀ : H₂) (k : ℕ) : H₂ :=
  (apmmState K g h τ σ α β x₀ y₀ k).2.2.2

section APMMAPI

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
  (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ) (x₀ : H₁) (y₀ : H₂)

@[simp] theorem apmmX_zero : apmmX K g h τ σ α β x₀ y₀ 0 = x₀ := rfl
@[simp] theorem apmmX_neg_one : apmmX K g h τ σ α β x₀ y₀ (-1) = x₀ := rfl
@[simp] theorem apmmX_negSucc (m : ℕ) : apmmX K g h τ σ α β x₀ y₀ (Int.negSucc m) = x₀ := rfl
@[simp] theorem apmmY_zero : apmmY K g h τ σ α β x₀ y₀ 0 = y₀ := rfl
@[simp] theorem apmmY_neg_one : apmmY K g h τ σ α β x₀ y₀ (-1) = y₀ := rfl
@[simp] theorem apmmY_negSucc (m : ℕ) : apmmY K g h τ σ α β x₀ y₀ (Int.negSucc m) = y₀ := rfl
@[simp] theorem apmmXBar_zero : apmmXBar K g h τ σ α β x₀ y₀ 0 = x₀ := rfl
@[simp] theorem apmmYBar_zero : apmmYBar K g h τ σ α β x₀ y₀ 0 = y₀ := rfl

/-- Dual proximal update at step $k \ge 0$. -/
theorem apmmY_succ (k : ℕ) :
    apmmY K g h τ σ α β x₀ y₀ (k + 1) =
      VariationalAnalysis.proximalOp h (σ k)
        ((σ k : ℝ) • K (apmmXBar K g h τ σ α β x₀ y₀ k) + apmmY K g h τ σ α β x₀ y₀ k) := by
  change (apmmState K g h τ σ α β x₀ y₀ (k + 1)).2.1 = _; rfl

/-- Dual extrapolation update at step $k \ge 0$. -/
theorem apmmYBar_succ (k : ℕ) :
    apmmYBar K g h τ σ α β x₀ y₀ (k + 1) =
      apmmY K g h τ σ α β x₀ y₀ (k + 1) +
        β k • (apmmY K g h τ σ α β x₀ y₀ (k + 1) - apmmY K g h τ σ α β x₀ y₀ k) := by
  change (apmmState K g h τ σ α β x₀ y₀ (k + 1)).2.2.2 = _; rfl

/-- Primal proximal update at step $k \ge 0$. -/
theorem apmmX_succ (k : ℕ) :
    apmmX K g h τ σ α β x₀ y₀ (k + 1) =
      VariationalAnalysis.proximalOp g (τ k)
        (-(τ k : ℝ) • K.adjoint (apmmYBar K g h τ σ α β x₀ y₀ (k + 1)) +
          apmmX K g h τ σ α β x₀ y₀ k) := by
  change (apmmState K g h τ σ α β x₀ y₀ (k + 1)).1 = _; rfl

/-- Primal extrapolation update at step $k \ge 0$. -/
theorem apmmXBar_succ (k : ℕ) :
    apmmXBar K g h τ σ α β x₀ y₀ (k + 1) =
      apmmX K g h τ σ α β x₀ y₀ (k + 1) +
        α k • (apmmX K g h τ σ α β x₀ y₀ (k + 1) - apmmX K g h τ σ α β x₀ y₀ k) := by
  change (apmmState K g h τ σ α β x₀ y₀ (k + 1)).2.2.1 = _; rfl

/-- Extrapolation identity $\bar{x}^k = x^k + \alpha_{k-1}(x^k - x^{k-1})$ for all $k \ge 0$. -/
theorem apmmXBar_eq (k : ℕ) :
    apmmXBar K g h τ σ α β x₀ y₀ k =
      apmmX K g h τ σ α β x₀ y₀ k +
        α (k - 1) • (apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k - 1)) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega]; exact apmmXBar_succ K g h τ σ α β x₀ y₀ m

/-- Extrapolation identity $\bar{y}^k = y^k + \beta_{k-1}(y^k - y^{k-1})$ for all $k \ge 0$. -/
theorem apmmYBar_eq (k : ℕ) :
    apmmYBar K g h τ σ α β x₀ y₀ k =
      apmmY K g h τ σ α β x₀ y₀ k +
        β (k - 1) • (apmmY K g h τ σ α β x₀ y₀ k - apmmY K g h τ σ α β x₀ y₀ (k - 1)) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega]; exact apmmYBar_succ K g h τ σ α β x₀ y₀ m

/-- Every updated primal iterate $x^{k+1}$ lies in $\mathrm{dom}\,g$. -/
theorem g_apmmX_succ_ne_top (hg : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
    {k : ℕ} (hτ : 0 < τ k) : g (apmmX K g h τ σ α β x₀ y₀ (k + 1)) ≠ ⊤ :=
  apmmX_succ K g h τ σ α β x₀ y₀ k ▸
    VariationalAnalysis.apply_proximalOp_ne_top hg hg_conv hg_lsc hτ _

/-- Every updated dual iterate $y^{k+1}$ lies in $\mathrm{dom}\,h$. -/
theorem h_apmmY_succ_ne_top (hh : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    {k : ℕ} (hσ : 0 < σ k) : h (apmmY K g h τ σ α β x₀ y₀ (k + 1)) ≠ ⊤ :=
  apmmY_succ K g h τ σ α β x₀ y₀ k ▸
    VariationalAnalysis.apply_proximalOp_ne_top hh hh_conv hh_lsc hσ _

/-- Every updated primal iterate $x^{k+1}$ satisfies $g(x^{k+1}) \neq -\infty$. -/
theorem g_apmmX_succ_ne_bot (hg : VariationalAnalysis.IsProperPotential g) (k : ℕ) :
    g (apmmX K g h τ σ α β x₀ y₀ (k + 1)) ≠ ⊥ := hg.ne_bot _

/-- Every updated dual iterate $y^{k+1}$ satisfies $h(y^{k+1}) \neq -\infty$. -/
theorem h_apmmY_succ_ne_bot (hh : VariationalAnalysis.IsProperPotential h) (k : ℕ) :
    h (apmmY K g h τ σ α β x₀ y₀ (k + 1)) ≠ ⊥ := hh.ne_bot _

/-- Uniqueness of the alternating proximity mapping method sequences: any quadruple of sequences
satisfying the initial conditions and proximal/extrapolation recurrences coincides with
`(apmmX, apmmY, apmmXBar, apmmYBar)`. -/
theorem eq_apmmSeq_of_rec
    {x : ℤ → H₁} {y : ℤ → H₂} {xBar : ℕ → H₁} {yBar : ℕ → H₂}
    (hx0 : x 0 = x₀) (hxneg : ∀ m : ℕ, x (Int.negSucc m) = x₀)
    (hy0 : y 0 = y₀) (hyneg : ∀ m : ℕ, y (Int.negSucc m) = y₀)
    (hxBar0 : xBar 0 = x₀) (hyBar0 : yBar 0 = y₀)
    (hy_rec : ∀ k : ℕ, y (k + 1) =
      VariationalAnalysis.proximalOp h (σ k) ((σ k : ℝ) • K (xBar k) + y k))
    (hyBar_rec : ∀ k : ℕ, yBar (k + 1) = y (k + 1) + β k • (y (k + 1) - y k))
    (hx_rec : ∀ k : ℕ, x (k + 1) =
      VariationalAnalysis.proximalOp g (τ k) (-(τ k : ℝ) • K.adjoint (yBar (k + 1)) + x k))
    (hxBar_rec : ∀ k : ℕ, xBar (k + 1) = x (k + 1) + α k • (x (k + 1) - x k)) :
    x = apmmX K g h τ σ α β x₀ y₀ ∧ y = apmmY K g h τ σ α β x₀ y₀ ∧
      xBar = apmmXBar K g h τ σ α β x₀ y₀ ∧ yBar = apmmYBar K g h τ σ α β x₀ y₀ := by
  have hstate : ∀ k : ℕ, (x k, y k, xBar k, yBar k) = apmmState K g h τ σ α β x₀ y₀ k := by
    intro k
    induction k with
    | zero => simp [apmmState, hx0, hy0, hxBar0, hyBar0]
    | succ k ih =>
      have hk1 : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := rfl
      have hxk : x k = (apmmState K g h τ σ α β x₀ y₀ k).1 := congrArg Prod.fst ih
      have hyk : y k = (apmmState K g h τ σ α β x₀ y₀ k).2.1 := congrArg (fun p ↦ p.2.1) ih
      have hxBark : xBar k = (apmmState K g h τ σ α β x₀ y₀ k).2.2.1 :=
        congrArg (fun p ↦ p.2.2.1) ih
      have hy1 : y ((k + 1 : ℕ) : ℤ) = (apmmState K g h τ σ α β x₀ y₀ (k + 1)).2.1 := by
        rw [hk1, hy_rec k, hxBark, hyk]; rfl
      have hyBar1 : yBar (k + 1) = (apmmState K g h τ σ α β x₀ y₀ (k + 1)).2.2.2 := by
        rw [hyBar_rec k, ← hk1, hy1, hyk]; rfl
      have hx1 : x ((k + 1 : ℕ) : ℤ) = (apmmState K g h τ σ α β x₀ y₀ (k + 1)).1 := by
        rw [hk1, hx_rec k, hyBar1, hxk]; rfl
      have hxBar1 : xBar (k + 1) = (apmmState K g h τ σ α β x₀ y₀ (k + 1)).2.2.1 := by
        rw [hxBar_rec k, ← hk1, hx1, hxk]; rfl
      exact Prod.ext hx1 (Prod.ext hy1 (Prod.ext hxBar1 hyBar1))
  refine ⟨funext fun n ↦ ?_, funext fun n ↦ ?_, funext fun k ↦ ?_, funext fun k ↦ ?_⟩
  · cases n with
    | ofNat m =>
      change x (m : ℤ) = (apmmState K g h τ σ α β x₀ y₀ m).1; exact congrArg Prod.fst (hstate m)
    | negSucc m => exact hxneg m
  · cases n with
    | ofNat m =>
      change y (m : ℤ) = (apmmState K g h τ σ α β x₀ y₀ m).2.1
      exact congrArg (fun p ↦ p.2.1) (hstate m)
    | negSucc m => exact hyneg m
  · change xBar k = (apmmState K g h τ σ α β x₀ y₀ k).2.2.1
    exact congrArg (fun p ↦ p.2.2.1) (hstate k)
  · change yBar k = (apmmState K g h τ σ α β x₀ y₀ k).2.2.2
    exact congrArg (fun p ↦ p.2.2.2) (hstate k)

end APMMAPI
end APMMSequence

/-! ### Step-by-step proximal, Lyapunov, and Cauchy–Schwarz estimates -/

section StepEstimates

private lemma two_mul_inner_sub_eq_norm_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a b c : H) :
    2 * ⟪b - a, c - a⟫_ℝ = ‖b - a‖ ^ 2 + ‖c - a‖ ^ 2 - ‖c - b‖ ^ 2 := by
  rw [show c - b = (c - a) - (b - a) by abel, norm_sub_sq_real (c - a) (b - a), real_inner_comm]
  ring

private lemma ereal_coe_le_sub_of_toReal {r : ℝ} {a b : EReal}
    (ha_bot : a ≠ ⊥) (hb_top : b ≠ ⊤) (hb_bot : b ≠ ⊥)
    (hfin : a ≠ ⊤ → r ≤ a.toReal - b.toReal) : (r : EReal) ≤ a - b := by
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · rw [ereal_top_sub_of_ne_top hb_top]; exact le_top
  · rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]; exact hfin ha_top

private lemma ereal_bot_sub_of_ne_bot {b : EReal} (hb : b ≠ ⊥) : (⊥ : EReal) - b = ⊥ := by
  induction b <;> simp_all

private lemma abs_inner_map_le_of_opNorm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂) {C η : ℝ} (hKu : ‖K u‖ ≤ C * ‖u‖) (hη : 0 < η) :
    |⟪K u, v⟫_ℝ| ≤ (1 / 2 : ℝ) * (η * C ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η) := by
  have hyoung : 2 * (C * ‖u‖) * ‖v‖ ≤ η * C ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η := by
    have hsq : 0 ≤ (η * (C * ‖u‖) - ‖v‖) ^ 2 := sq_nonneg _
    rw [show η * C ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η =
      (η ^ 2 * C ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2) / η by field_simp, le_div_iff₀ hη]; nlinarith
  calc |⟪K u, v⟫_ℝ| ≤ ‖K u‖ * ‖v‖ := abs_real_inner_le_norm (K u) v
    _ ≤ (C * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right hKu (norm_nonneg v)
    _ = (1 / 2 : ℝ) * (2 * (C * ‖u‖) * ‖v‖) := by ring
    _ ≤ (1 / 2 : ℝ) * (η * C ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η) :=
        mul_le_mul_of_nonneg_left hyoung (by norm_num)

private lemma abs_mul_inner_map_le_normSq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂) (c η : ℝ) (hη : 0 < η) :
    |c * ⟪K u, v⟫_ℝ| ≤ (1 / 2 : ℝ) * (η * ‖K‖ ^ 2 * c ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η) := by
  have hb := abs_inner_map_le_of_opNorm K (c • u) v (K.le_opNorm _) hη
  rw [map_smul, real_inner_smul_left] at hb
  exact hb.trans_eq (by rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring)

private lemma abs_mul_inner_map_le_normSq_right {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂) (c η : ℝ) (hη : 0 < η) :
    |c * ⟪K u, v⟫_ℝ| ≤ (1 / 2 : ℝ) * (η * ‖K‖ ^ 2 * c ^ 2 * ‖v‖ ^ 2 + ‖u‖ ^ 2 / η) := by
  have hyoung : 2 * (‖K‖ * |c| * ‖v‖) * ‖u‖ ≤ η * ‖K‖ ^ 2 * c ^ 2 * ‖v‖ ^ 2 + ‖u‖ ^ 2 / η := by
    have hsq : 0 ≤ (η * (‖K‖ * |c| * ‖v‖) - ‖u‖) ^ 2 := sq_nonneg _
    rw [show η * ‖K‖ ^ 2 * c ^ 2 * ‖v‖ ^ 2 + ‖u‖ ^ 2 / η =
      (η ^ 2 * ‖K‖ ^ 2 * c ^ 2 * ‖v‖ ^ 2 + ‖u‖ ^ 2) / η by field_simp, le_div_iff₀ hη, ← sq_abs c]
    nlinarith
  calc |c * ⟪K u, v⟫_ℝ| = |c| * |⟪K u, v⟫_ℝ| := abs_mul c _
    _ ≤ |c| * (‖K‖ * ‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm (K u) v).trans
          (mul_le_mul_of_nonneg_right (K.le_opNorm u) (norm_nonneg v))) (abs_nonneg c)
    _ = (1 / 2 : ℝ) * (2 * (‖K‖ * |c| * ‖v‖) * ‖u‖) := by ring
    _ ≤ (1 / 2 : ℝ) * (η * ‖K‖ ^ 2 * c ^ 2 * ‖v‖ ^ 2 + ‖u‖ ^ 2 / η) :=
        mul_le_mul_of_nonneg_left hyoung (by norm_num)

private lemma abs_mul_inner_map_le_norm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂) (c η : ℝ) (hη : 0 < η) :
    |c * ⟪K u, v⟫_ℝ| ≤ (‖K‖ / 2) * (η * c ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 / η) := by
  rcases eq_or_lt_of_le (norm_nonneg K) with hK0 | hKpos
  · simp [← hK0, norm_le_zero_iff.mp ((K.le_opNorm u).trans_eq (by rw [← hK0, zero_mul]))]
  · exact (abs_mul_inner_map_le_normSq K u v c (η / ‖K‖) (div_pos hη hKpos)).trans_eq
      (by field_simp)

private lemma abs_mul_inner_map_le_norm_right {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (u : H₁) (v : H₂) (c η : ℝ) (hη : 0 < η) :
    |c * ⟪K u, v⟫_ℝ| ≤ (‖K‖ / 2) * (η * c ^ 2 * ‖v‖ ^ 2 + ‖u‖ ^ 2 / η) := by
  rcases eq_or_lt_of_le (norm_nonneg K) with hK0 | hKpos
  · simp [← hK0, norm_le_zero_iff.mp ((K.le_opNorm u).trans_eq (by rw [← hK0, zero_mul]))]
  · exact (abs_mul_inner_map_le_normSq_right K u v c (η / ‖K‖) (div_pos hη hKpos)).trans_eq
      (by field_simp)

private lemma ereal_cross_lhs_eq_bot (r : ℝ) {a b c d : EReal}
    (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥) (hb : b = ⊤) (hd_bot : d ≠ ⊥) :
    (r : EReal) + a - b + c - d = ⊥ := by
  have h1 : (r : EReal) + a - b = ⊥ := by
    rw [hb, ← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_add]
    exact ereal_sub_top_of_ne_top (EReal.coe_ne_top _)
  rw [h1, EReal.bot_add, ereal_bot_sub_of_ne_bot hd_bot]

private lemma ereal_cross_lhs_ne_top (r : ℝ) {a b c : EReal}
    (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥) (hb_top : b ≠ ⊤) (hb_bot : b ≠ ⊥)
    (hc_top : c ≠ ⊤) (hc_bot : c ≠ ⊥) : (r : EReal) + a - b + c ≠ ⊤ := by
  rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot,
    ← EReal.coe_toReal hc_top hc_bot, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add]
  exact EReal.coe_ne_top _

private lemma ereal_cross_lhs_coe (r : ℝ) {a b c d : EReal}
    (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥) (hb_top : b ≠ ⊤) (hb_bot : b ≠ ⊥)
    (hc_top : c ≠ ⊤) (hc_bot : c ≠ ⊥) (hd_top : d ≠ ⊤) (hd_bot : d ≠ ⊥) :
    (r : EReal) + a - b + c - d =
      ((r + a.toReal - b.toReal + c.toReal - d.toReal : ℝ) : EReal) := by
  conv_lhs => rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot,
    ← EReal.coe_toReal hc_top hc_bot, ← EReal.coe_toReal hd_top hd_bot]
  rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub]

/-- Cross-term algebraic identity in `EReal` rewriting the bilinear coupling terms via
`saddleFun K g h x₁ y - saddleFun K g h x y₁`. -/
theorem apmm_cross_term_eq_saddleFun_diff
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    (hg : VariationalAnalysis.IsProperPotential g) (hh : VariationalAnalysis.IsProperPotential h)
    {x1 xBar x : H₁} {y1 yBar y : H₂} (hgx1 : g x1 ≠ ⊤) (hhy1 : h y1 ≠ ⊤) :
    ((⟪K xBar, y - y1⟫_ℝ - ⟪yBar, K (x - x1)⟫_ℝ : ℝ) : EReal) + g x1 - h y + h y1 - g x =
      saddleFun K g h x1 y - saddleFun K g h x y1 +
        ((⟪K (x1 - xBar), y1 - y⟫_ℝ - ⟪K (x1 - x), y1 - yBar⟫_ℝ : ℝ) : EReal) := by
  rcases eq_or_ne (h y) ⊤ with hy | hy
  · rw [ereal_cross_lhs_eq_bot _ hgx1 (hg.ne_bot x1) hy (hg.ne_bot x),
      saddleFun_eq_bot_of_snd_eq_top hgx1 hy,
      ereal_bot_sub_of_ne_bot (saddleFun_ne_bot_of_ne_top (hg.ne_bot x) hhy1), EReal.bot_add]
  rcases eq_or_ne (g x) ⊤ with hx | hx
  · rw [hx, ereal_sub_top_of_ne_top (ereal_cross_lhs_ne_top _ hgx1 (hg.ne_bot x1)
        hy (hh.ne_bot y) hhy1 (hh.ne_bot y1)),
      saddleFun_eq_top_of_fst_eq_top hx hhy1,
      ereal_sub_top_of_ne_top (saddleFun_ne_top_of_ne_top hgx1 (hh.ne_bot y)), EReal.bot_add]
  rw [ereal_cross_lhs_coe _ hgx1 (hg.ne_bot x1) hy (hh.ne_bot y) hhy1 (hh.ne_bot y1)
      hx (hg.ne_bot x),
    saddleFun_eq_coe_of_ne_top (hg.ne_bot x1) hgx1 (hh.ne_bot y) hy,
    saddleFun_eq_coe_of_ne_top (hg.ne_bot x) hx (hh.ne_bot y1) hhy1,
    ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  simp only [map_sub, inner_sub_left, inner_sub_right, real_inner_comm yBar]; ring

/-- Cross-term algebraic identity in `EReal` rewriting the bilinear coupling terms via
extrapolated saddle-function differences. -/
theorem apmm_cross_term_eq_saddleFun_bar_diff
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {K : H₁ →L[ℝ] H₂} {g : H₁ → EReal} {h : H₂ → EReal}
    (hg : VariationalAnalysis.IsProperPotential g) (hh : VariationalAnalysis.IsProperPotential h)
    {x1 xBar x : H₁} {y1 yBar y : H₂}
    (hgx1 : g x1 ≠ ⊤) (hhy1 : h y1 ≠ ⊤) (hgxBar : g xBar ≠ ⊤) (hhyBar : h yBar ≠ ⊤) :
    ((⟪K xBar, y - y1⟫_ℝ - ⟪yBar, K (x - x1)⟫_ℝ : ℝ) : EReal) + g x1 - h y + h y1 - g x =
      saddleFun K g h xBar y - saddleFun K g h xBar y1 +
        saddleFun K g h x1 yBar - saddleFun K g h x yBar := by
  rcases eq_or_ne (h y) ⊤ with hy | hy
  · rw [ereal_cross_lhs_eq_bot _ hgx1 (hg.ne_bot x1) hy (hg.ne_bot x),
      saddleFun_eq_bot_of_snd_eq_top hgxBar hy,
      ereal_bot_sub_of_ne_bot (saddleFun_ne_bot_of_ne_top (hg.ne_bot xBar) hhy1), EReal.bot_add]
    exact (ereal_bot_sub_of_ne_bot (saddleFun_ne_bot_of_ne_top (hg.ne_bot x) hhyBar)).symm
  rcases eq_or_ne (g x) ⊤ with hx | hx
  · have hne_top_sum : saddleFun K g h xBar y - saddleFun K g h xBar y1 +
        saddleFun K g h x1 yBar ≠ ⊤ := by
      rw [saddleFun_eq_coe_of_ne_top (hg.ne_bot xBar) hgxBar (hh.ne_bot y) hy,
        saddleFun_eq_coe_of_ne_top (hg.ne_bot xBar) hgxBar (hh.ne_bot y1) hhy1,
        saddleFun_eq_coe_of_ne_top (hg.ne_bot x1) hgx1 (hh.ne_bot yBar) hhyBar,
        ← EReal.coe_sub, ← EReal.coe_add]
      exact EReal.coe_ne_top _
    rw [hx, ereal_sub_top_of_ne_top (ereal_cross_lhs_ne_top _ hgx1 (hg.ne_bot x1)
        hy (hh.ne_bot y) hhy1 (hh.ne_bot y1)),
      saddleFun_eq_top_of_fst_eq_top hx hhyBar, ereal_sub_top_of_ne_top hne_top_sum]
  rw [ereal_cross_lhs_coe _ hgx1 (hg.ne_bot x1) hy (hh.ne_bot y) hhy1 (hh.ne_bot y1)
      hx (hg.ne_bot x),
    saddleFun_eq_coe_of_ne_top (hg.ne_bot xBar) hgxBar (hh.ne_bot y) hy,
    saddleFun_eq_coe_of_ne_top (hg.ne_bot xBar) hgxBar (hh.ne_bot y1) hhy1,
    saddleFun_eq_coe_of_ne_top (hg.ne_bot x1) hgx1 (hh.ne_bot yBar) hhyBar,
    saddleFun_eq_coe_of_ne_top (hg.ne_bot x) hx (hh.ne_bot yBar) hhyBar,
    ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  simp only [map_sub, inner_sub_right, real_inner_comm yBar]; ring

section APMMInequalities

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  (K : H₁ →L[ℝ] H₂) (g : H₁ → EReal) (h : H₂ → EReal)
  (τ σ : ℤ → ℝ≥0) (α β : ℤ → ℝ) (x₀ : H₁) (y₀ : H₂)

/-- Real-valued primal proximal step inequality for APMM iterates. -/
theorem toReal_apmm_inner_sub_le_left {μ : ℝ}
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_str : VariationalAnalysis.IsStronglyConvexWith μ g) (hμ : 0 ≤ μ)
    (hg_lsc : LowerSemicontinuous g) {k : ℕ} (hτ : 0 < τ k) {x : H₁} (hx : g x ≠ ⊤) :
    (τ k : ℝ)⁻¹ * ⟪apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k + 1),
        x - apmmX K g h τ σ α β x₀ y₀ (k + 1)⟫_ℝ +
      (μ / 2) * ‖x - apmmX K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 -
      ⟪apmmYBar K g h τ σ α β x₀ y₀ (k + 1),
        K (x - apmmX K g h τ σ α β x₀ y₀ (k + 1))⟫_ℝ ≤
      (g x).toReal - (g (apmmX K g h τ σ α β x₀ y₀ (k + 1))).toReal := by
  have hprox := VariationalAnalysis.toReal_add_le_toReal_of_eq_proximalOp hg hg_str hμ hg_lsc hτ
    (apmmX_succ K g h τ σ α β x₀ y₀ k) hx
  rw [show (-(τ k : ℝ) • K.adjoint (apmmYBar K g h τ σ α β x₀ y₀ (k + 1)) +
      apmmX K g h τ σ α β x₀ y₀ k) - apmmX K g h τ σ α β x₀ y₀ (k + 1) =
      (apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k + 1)) -
        (τ k : ℝ) • K.adjoint (apmmYBar K g h τ σ α β x₀ y₀ (k + 1)) by module,
    inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    mul_sub, ← mul_assoc, inv_mul_cancel₀ (NNReal.coe_pos.2 hτ).ne', one_mul] at hprox
  linarith

/-- Extended-real primal proximal step inequality for APMM iterates. -/
theorem apmm_inner_sub_le_left {μ : ℝ}
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_str : VariationalAnalysis.IsStronglyConvexWith μ g) (hμ : 0 ≤ μ)
    (hg_lsc : LowerSemicontinuous g) {k : ℕ} (hτ : 0 < τ k) (x : H₁) :
    (((τ k : ℝ)⁻¹ * ⟪apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k + 1),
        x - apmmX K g h τ σ α β x₀ y₀ (k + 1)⟫_ℝ +
      (μ / 2) * ‖x - apmmX K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 -
      ⟪apmmYBar K g h τ σ α β x₀ y₀ (k + 1),
        K (x - apmmX K g h τ σ α β x₀ y₀ (k + 1))⟫_ℝ : ℝ) : EReal) ≤
      g x - g (apmmX K g h τ σ α β x₀ y₀ (k + 1)) :=
  ereal_coe_le_sub_of_toReal (hg.ne_bot x)
    (g_apmmX_succ_ne_top K g h τ σ α β x₀ y₀ hg (hg_str.convex_epigraph hμ) hg_lsc hτ) (hg.ne_bot _)
    fun hx ↦ toReal_apmm_inner_sub_le_left K g h τ σ α β x₀ y₀ hg hg_str hμ hg_lsc hτ hx

/-- Real-valued dual proximal step inequality for APMM iterates. -/
theorem toReal_apmm_inner_sub_le_right {ν : ℝ}
    (hh : VariationalAnalysis.IsProperPotential h)
    (hh_str : VariationalAnalysis.IsStronglyConvexWith ν h) (hν : 0 ≤ ν)
    (hh_lsc : LowerSemicontinuous h) {k : ℕ} (hσ : 0 < σ k) {y : H₂} (hy : h y ≠ ⊤) :
    (σ k : ℝ)⁻¹ * ⟪apmmY K g h τ σ α β x₀ y₀ k - apmmY K g h τ σ α β x₀ y₀ (k + 1),
        y - apmmY K g h τ σ α β x₀ y₀ (k + 1)⟫_ℝ +
      (ν / 2) * ‖y - apmmY K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
      ⟪K (apmmXBar K g h τ σ α β x₀ y₀ k),
        y - apmmY K g h τ σ α β x₀ y₀ (k + 1)⟫_ℝ ≤
      (h y).toReal - (h (apmmY K g h τ σ α β x₀ y₀ (k + 1))).toReal := by
  have hprox := VariationalAnalysis.toReal_add_le_toReal_of_eq_proximalOp hh hh_str hν hh_lsc hσ
    (apmmY_succ K g h τ σ α β x₀ y₀ k) hy
  rw [show ((σ k : ℝ) • K (apmmXBar K g h τ σ α β x₀ y₀ k) + apmmY K g h τ σ α β x₀ y₀ k) -
      apmmY K g h τ σ α β x₀ y₀ (k + 1) =
      (apmmY K g h τ σ α β x₀ y₀ k - apmmY K g h τ σ α β x₀ y₀ (k + 1)) +
        (σ k : ℝ) • K (apmmXBar K g h τ σ α β x₀ y₀ k) by module,
    inner_add_left, real_inner_smul_left, mul_add, ← mul_assoc,
    inv_mul_cancel₀ (NNReal.coe_pos.2 hσ).ne', one_mul] at hprox
  linarith

/-- Extended-real dual proximal step inequality for APMM iterates. -/
theorem apmm_inner_sub_le_right {ν : ℝ}
    (hh : VariationalAnalysis.IsProperPotential h)
    (hh_str : VariationalAnalysis.IsStronglyConvexWith ν h) (hν : 0 ≤ ν)
    (hh_lsc : LowerSemicontinuous h) {k : ℕ} (hσ : 0 < σ k) (y : H₂) :
    (((σ k : ℝ)⁻¹ * ⟪apmmY K g h τ σ α β x₀ y₀ k - apmmY K g h τ σ α β x₀ y₀ (k + 1),
        y - apmmY K g h τ σ α β x₀ y₀ (k + 1)⟫_ℝ +
      (ν / 2) * ‖y - apmmY K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
      ⟪K (apmmXBar K g h τ σ α β x₀ y₀ k),
        y - apmmY K g h τ σ α β x₀ y₀ (k + 1)⟫_ℝ : ℝ) : EReal) ≤
      h y - h (apmmY K g h τ σ α β x₀ y₀ (k + 1)) :=
  ereal_coe_le_sub_of_toReal (hh.ne_bot y)
    (h_apmmY_succ_ne_top K g h τ σ α β x₀ y₀ hh (hh_str.convex_epigraph hν) hh_lsc hσ) (hh.ne_bot _)
    fun hy ↦ toReal_apmm_inner_sub_le_right K g h τ σ α β x₀ y₀ hh hh_str hν hh_lsc hσ hy

/-- Real-valued squared-norm primal proximal inequality for APMM iterates. -/
theorem toReal_apmm_normSq_sub_le_left {μ : ℝ}
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_str : VariationalAnalysis.IsStronglyConvexWith μ g) (hμ : 0 ≤ μ)
    (hg_lsc : LowerSemicontinuous g) {k : ℕ} (hτ : 0 < τ k) {x : H₁} (hx : g x ≠ ⊤) :
    (2 * (τ k : ℝ))⁻¹ *
        (‖apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
          ‖x - apmmX K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 -
          ‖x - apmmX K g h τ σ α β x₀ y₀ k‖ ^ 2) +
      (μ / 2) * ‖x - apmmX K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 -
      ⟪apmmYBar K g h τ σ α β x₀ y₀ (k + 1),
        K (x - apmmX K g h τ σ α β x₀ y₀ (k + 1))⟫_ℝ ≤
      (g x).toReal - (g (apmmX K g h τ σ α β x₀ y₀ (k + 1))).toReal := by
  have hineq := toReal_apmm_inner_sub_le_left K g h τ σ α β x₀ y₀ hg hg_str hμ hg_lsc hτ hx
  have hpol := two_mul_inner_sub_eq_norm_sq
    (apmmX K g h τ σ α β x₀ y₀ (k + 1)) (apmmX K g h τ σ α β x₀ y₀ k) x
  rw [← hpol]
  have hmul : ∀ u : ℝ, (2 * (τ k : ℝ))⁻¹ * (2 * u) = (τ k : ℝ)⁻¹ * u := fun u ↦ by ring
  rw [hmul]; exact hineq

/-- Extended-real squared-norm primal proximal inequality for APMM iterates. -/
theorem apmm_normSq_sub_le_left {μ : ℝ}
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_str : VariationalAnalysis.IsStronglyConvexWith μ g) (hμ : 0 ≤ μ)
    (hg_lsc : LowerSemicontinuous g) {k : ℕ} (hτ : 0 < τ k) (x : H₁) :
    (((2 * (τ k : ℝ))⁻¹ *
        (‖apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
          ‖x - apmmX K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 -
          ‖x - apmmX K g h τ σ α β x₀ y₀ k‖ ^ 2) +
      (μ / 2) * ‖x - apmmX K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 -
      ⟪apmmYBar K g h τ σ α β x₀ y₀ (k + 1),
        K (x - apmmX K g h τ σ α β x₀ y₀ (k + 1))⟫_ℝ : ℝ) : EReal) ≤
      g x - g (apmmX K g h τ σ α β x₀ y₀ (k + 1)) :=
  ereal_coe_le_sub_of_toReal (hg.ne_bot x)
    (g_apmmX_succ_ne_top K g h τ σ α β x₀ y₀ hg (hg_str.convex_epigraph hμ) hg_lsc hτ) (hg.ne_bot _)
    fun hx ↦ toReal_apmm_normSq_sub_le_left K g h τ σ α β x₀ y₀ hg hg_str hμ hg_lsc hτ hx

/-- Real-valued squared-norm dual proximal inequality for APMM iterates. -/
theorem toReal_apmm_normSq_sub_le_right {ν : ℝ}
    (hh : VariationalAnalysis.IsProperPotential h)
    (hh_str : VariationalAnalysis.IsStronglyConvexWith ν h) (hν : 0 ≤ ν)
    (hh_lsc : LowerSemicontinuous h) {k : ℕ} (hσ : 0 < σ k) {y : H₂} (hy : h y ≠ ⊤) :
    (2 * (σ k : ℝ))⁻¹ *
        (‖apmmY K g h τ σ α β x₀ y₀ k - apmmY K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
          ‖y - apmmY K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 -
          ‖y - apmmY K g h τ σ α β x₀ y₀ k‖ ^ 2) +
      (ν / 2) * ‖y - apmmY K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
      ⟪K (apmmXBar K g h τ σ α β x₀ y₀ k),
        y - apmmY K g h τ σ α β x₀ y₀ (k + 1)⟫_ℝ ≤
      (h y).toReal - (h (apmmY K g h τ σ α β x₀ y₀ (k + 1))).toReal := by
  have hineq := toReal_apmm_inner_sub_le_right K g h τ σ α β x₀ y₀ hh hh_str hν hh_lsc hσ hy
  have hpol := two_mul_inner_sub_eq_norm_sq
    (apmmY K g h τ σ α β x₀ y₀ (k + 1)) (apmmY K g h τ σ α β x₀ y₀ k) y
  rw [← hpol]
  have hmul : ∀ u : ℝ, (2 * (σ k : ℝ))⁻¹ * (2 * u) = (σ k : ℝ)⁻¹ * u := fun u ↦ by ring
  rw [hmul]; exact hineq

/-- Extended-real squared-norm dual proximal inequality for APMM iterates. -/
theorem apmm_normSq_sub_le_right {ν : ℝ}
    (hh : VariationalAnalysis.IsProperPotential h)
    (hh_str : VariationalAnalysis.IsStronglyConvexWith ν h) (hν : 0 ≤ ν)
    (hh_lsc : LowerSemicontinuous h) {k : ℕ} (hσ : 0 < σ k) (y : H₂) :
    (((2 * (σ k : ℝ))⁻¹ *
        (‖apmmY K g h τ σ α β x₀ y₀ k - apmmY K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
          ‖y - apmmY K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 -
          ‖y - apmmY K g h τ σ α β x₀ y₀ k‖ ^ 2) +
      (ν / 2) * ‖y - apmmY K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
      ⟪K (apmmXBar K g h τ σ α β x₀ y₀ k),
        y - apmmY K g h τ σ α β x₀ y₀ (k + 1)⟫_ℝ : ℝ) : EReal) ≤
      h y - h (apmmY K g h τ σ α β x₀ y₀ (k + 1)) :=
  ereal_coe_le_sub_of_toReal (hh.ne_bot y)
    (h_apmmY_succ_ne_top K g h τ σ α β x₀ y₀ hh (hh_str.convex_epigraph hν) hh_lsc hσ) (hh.ne_bot _)
    fun hy ↦ toReal_apmm_normSq_sub_le_right K g h τ σ α β x₀ y₀ hh hh_str hν hh_lsc hσ hy

/-- Combined primal-dual Lyapunov step inequality in `EReal` for APMM iterates. -/
theorem apmm_lyapunov_step_ineq {μ ν : ℝ}
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_str : VariationalAnalysis.IsStronglyConvexWith μ g) (hμ : 0 ≤ μ)
    (hg_lsc : LowerSemicontinuous g)
    (hh : VariationalAnalysis.IsProperPotential h)
    (hh_str : VariationalAnalysis.IsStronglyConvexWith ν h) (hν : 0 ≤ ν)
    (hh_lsc : LowerSemicontinuous h) {k : ℕ} (hτ : 0 < τ k) (hσ : 0 < σ k) (x : H₁) (y : H₂) :
    (((μ / 2 + (2 * (τ k : ℝ))⁻¹) * ‖x - apmmX K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
        (ν / 2 + (2 * (σ k : ℝ))⁻¹) * ‖y - apmmY K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
        (2 * (τ k : ℝ))⁻¹ *
          ‖apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
        (2 * (σ k : ℝ))⁻¹ *
          ‖apmmY K g h τ σ α β x₀ y₀ k - apmmY K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
        ⟪K (apmmXBar K g h τ σ α β x₀ y₀ k), y - apmmY K g h τ σ α β x₀ y₀ (k + 1)⟫_ℝ -
        ⟪apmmYBar K g h τ σ α β x₀ y₀ (k + 1),
          K (x - apmmX K g h τ σ α β x₀ y₀ (k + 1))⟫_ℝ : ℝ) : EReal) +
      g (apmmX K g h τ σ α β x₀ y₀ (k + 1)) - h y +
      h (apmmY K g h τ σ α β x₀ y₀ (k + 1)) - g x ≤
    (((2 * (τ k : ℝ))⁻¹ * ‖x - apmmX K g h τ σ α β x₀ y₀ k‖ ^ 2 +
        (2 * (σ k : ℝ))⁻¹ * ‖y - apmmY K g h τ σ α β x₀ y₀ k‖ ^ 2 : ℝ) : EReal) := by
  set x1 := apmmX K g h τ σ α β x₀ y₀ (k + 1)
  set y1 := apmmY K g h τ σ α β x₀ y₀ (k + 1)
  have hx1_top := g_apmmX_succ_ne_top K g h τ σ α β x₀ y₀ hg (hg_str.convex_epigraph hμ) hg_lsc hτ
  have hy1_top := h_apmmY_succ_ne_top K g h τ σ α β x₀ y₀ hh (hh_str.convex_epigraph hν) hh_lsc hσ
  rcases eq_or_ne (h y) ⊤ with hy | hy
  · rw [ereal_cross_lhs_eq_bot _ hx1_top (hg.ne_bot x1) hy (hg.ne_bot x)]; exact bot_le
  rcases eq_or_ne (g x) ⊤ with hx | hx
  · rw [hx, ereal_sub_top_of_ne_top (ereal_cross_lhs_ne_top _ hx1_top (hg.ne_bot x1)
      hy (hh.ne_bot y) hy1_top (hh.ne_bot y1))]; exact bot_le
  rw [ereal_cross_lhs_coe _ hx1_top (hg.ne_bot x1) hy (hh.ne_bot y) hy1_top (hh.ne_bot y1)
    hx (hg.ne_bot x), EReal.coe_le_coe_iff]
  linarith [toReal_apmm_normSq_sub_le_left K g h τ σ α β x₀ y₀ hg hg_str hμ hg_lsc hτ hx,
    toReal_apmm_normSq_sub_le_right K g h τ σ α β x₀ y₀ hh hh_str hν hh_lsc hσ hy]

/-- Saddle-point Lyapunov step inequality with doubled strong-convexity weights
$\mu + \frac{1}{2\tau_k}$ and $\nu + \frac{1}{2\sigma_k}$. -/
theorem apmm_saddlePoint_step_ineq {μ ν : ℝ}
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_str : VariationalAnalysis.IsStronglyConvexWith μ g) (hμ : 0 ≤ μ)
    (hg_lsc : LowerSemicontinuous g)
    (hh : VariationalAnalysis.IsProperPotential h)
    (hh_str : VariationalAnalysis.IsStronglyConvexWith ν h) (hν : 0 ≤ ν)
    (hh_lsc : LowerSemicontinuous h) {xStar : H₁} {yStar : H₂}
    (hsp : IsSaddlePointOn Set.univ Set.univ (saddleFun K g h) xStar yStar)
    {k : ℕ} (hτ : 0 < τ k) (hσ : 0 < σ k) :
    (μ + (2 * (τ k : ℝ))⁻¹) * ‖xStar - apmmX K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
      (ν + (2 * (σ k : ℝ))⁻¹) * ‖yStar - apmmY K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
      (2 * (τ k : ℝ))⁻¹ *
        ‖apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
      (2 * (σ k : ℝ))⁻¹ *
        ‖apmmY K g h τ σ α β x₀ y₀ k - apmmY K g h τ σ α β x₀ y₀ (k + 1)‖ ^ 2 +
      ⟪K (apmmX K g h τ σ α β x₀ y₀ (k + 1) - apmmXBar K g h τ σ α β x₀ y₀ k),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - yStar⟫_ℝ -
      ⟪K (apmmX K g h τ σ α β x₀ y₀ (k + 1) - xStar),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - apmmYBar K g h τ σ α β x₀ y₀ (k + 1)⟫_ℝ ≤
    (2 * (τ k : ℝ))⁻¹ * ‖xStar - apmmX K g h τ σ α β x₀ y₀ k‖ ^ 2 +
      (2 * (σ k : ℝ))⁻¹ * ‖yStar - apmmY K g h τ σ α β x₀ y₀ k‖ ^ 2 := by
  set x1 := apmmX K g h τ σ α β x₀ y₀ (k + 1)
  set y1 := apmmY K g h τ σ α β x₀ y₀ (k + 1)
  obtain ⟨hxStar, hyStar⟩ := isSaddlePointOn_saddleFun_dom hg hh hsp
  have hx1_top := g_apmmX_succ_ne_top K g h τ σ α β x₀ y₀ hg (hg_str.convex_epigraph hμ) hg_lsc hτ
  have hy1_top := h_apmmY_succ_ne_top K g h τ σ α β x₀ y₀ hh (hh_str.convex_epigraph hν) hh_lsc hσ
  have hgap := toReal_saddleFun_sub_ge_of_isSaddlePoint hg hg_str hh hh_str hsp hx1_top hy1_top
  rw [saddleFun_eq_coe_of_ne_top (hg.ne_bot x1) hx1_top (hh.ne_bot yStar) hyStar,
    saddleFun_eq_coe_of_ne_top (hg.ne_bot xStar) hxStar (hh.ne_bot y1) hy1_top,
    EReal.toReal_coe, EReal.toReal_coe] at hgap
  have hid : ⟪K (apmmXBar K g h τ σ α β x₀ y₀ k), yStar - y1⟫_ℝ -
      ⟪apmmYBar K g h τ σ α β x₀ y₀ (k + 1), K (xStar - x1)⟫_ℝ =
      (⟪K x1, yStar⟫_ℝ - ⟪K xStar, y1⟫_ℝ) +
        ⟪K (x1 - apmmXBar K g h τ σ α β x₀ y₀ k), y1 - yStar⟫_ℝ -
        ⟪K (x1 - xStar), y1 - apmmYBar K g h τ σ α β x₀ y₀ (k + 1)⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right,
      real_inner_comm (apmmYBar K g h τ σ α β x₀ y₀ (k + 1))]; ring
  rw [norm_sub_rev x1 xStar, norm_sub_rev y1 yStar] at hgap
  linarith [toReal_apmm_normSq_sub_le_left K g h τ σ α β x₀ y₀ hg hg_str hμ hg_lsc hτ hxStar,
    toReal_apmm_normSq_sub_le_right K g h τ σ α β x₀ y₀ hh hh_str hν hh_lsc hσ hyStar]

private lemma apmm_cross_inner_decomp (k : ℕ) (x : H₁) (y : H₂) (ξ : ℝ) :
    ⟪K (apmmX K g h τ σ α β x₀ y₀ (k + 1) - apmmXBar K g h τ σ α β x₀ y₀ k),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - y⟫_ℝ -
      ⟪K (apmmX K g h τ σ α β x₀ y₀ (k + 1) - x),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - apmmYBar K g h τ σ α β x₀ y₀ (k + 1)⟫_ℝ =
    ⟪K (apmmX K g h τ σ α β x₀ y₀ (k + 1) - apmmX K g h τ σ α β x₀ y₀ k),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - y⟫_ℝ -
      ξ * ⟪K (apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k - 1)),
        apmmY K g h τ σ α β x₀ y₀ k - y⟫_ℝ -
      ξ * ⟪K (apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k - 1)),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - apmmY K g h τ σ α β x₀ y₀ k⟫_ℝ +
      (ξ - α (k - 1)) * ⟪K (apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k - 1)),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - y⟫_ℝ +
      β k * ⟪K (apmmX K g h τ σ α β x₀ y₀ (k + 1) - x),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - apmmY K g h τ σ α β x₀ y₀ k⟫_ℝ := by
  rw [apmmXBar_eq K g h τ σ α β x₀ y₀ k, apmmYBar_succ K g h τ σ α β x₀ y₀ k]
  simp only [sub_add_cancel_left, map_add, map_sub, map_smul, inner_add_left,
    inner_neg_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Cauchy–Schwarz / Young lower bound on the APMM cross-inner-product difference in the `‖K‖`
regime. -/
theorem apmm_cross_inner_sub_ge_norm (k : ℕ) (x : H₁) (y : H₂) {ξ η₁ η₂ η₃ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) :
    ⟪K (apmmX K g h τ σ α β x₀ y₀ (k + 1) - apmmX K g h τ σ α β x₀ y₀ k),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - y⟫_ℝ -
      ξ * ⟪K (apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k - 1)),
        apmmY K g h τ σ α β x₀ y₀ k - y⟫_ℝ -
      (‖K‖ / 2) * (η₁ * ξ ^ 2 *
          ‖apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k - 1)‖ ^ 2 +
        ‖apmmY K g h τ σ α β x₀ y₀ (k + 1) - apmmY K g h τ σ α β x₀ y₀ k‖ ^ 2 / η₁) -
      (‖K‖ / 2) * (η₂ * (ξ - α (k - 1)) ^ 2 *
          ‖apmmY K g h τ σ α β x₀ y₀ (k + 1) - y‖ ^ 2 +
        ‖apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k - 1)‖ ^ 2 / η₂) -
      (‖K‖ / 2) * (η₃ * (β k) ^ 2 *
          ‖apmmX K g h τ σ α β x₀ y₀ (k + 1) - x‖ ^ 2 +
        ‖apmmY K g h τ σ α β x₀ y₀ (k + 1) - apmmY K g h τ σ α β x₀ y₀ k‖ ^ 2 / η₃) ≤
    ⟪K (apmmX K g h τ σ α β x₀ y₀ (k + 1) - apmmXBar K g h τ σ α β x₀ y₀ k),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - y⟫_ℝ -
      ⟪K (apmmX K g h τ σ α β x₀ y₀ (k + 1) - x),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - apmmYBar K g h τ σ α β x₀ y₀ (k + 1)⟫_ℝ := by
  set dx0 := apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k - 1)
  set dx1 := apmmX K g h τ σ α β x₀ y₀ (k + 1) - x
  set dy0 := apmmY K g h τ σ α β x₀ y₀ (k + 1) - apmmY K g h τ σ α β x₀ y₀ k
  set dy1 := apmmY K g h τ σ α β x₀ y₀ (k + 1) - y
  linarith [apmm_cross_inner_decomp K g h τ σ α β x₀ y₀ k x y ξ,
    (le_abs_self _).trans (abs_mul_inner_map_le_norm K dx0 dy0 ξ η₁ hη₁),
    (neg_le_abs _).trans (abs_mul_inner_map_le_norm_right K dx0 dy1 (ξ - α (k - 1)) η₂ hη₂),
    (neg_le_abs _).trans (abs_mul_inner_map_le_norm K dx1 dy0 (β k) η₃ hη₃)]

/-- Cauchy–Schwarz / Young lower bound on the APMM cross-inner-product difference in the `‖K‖ ^ 2`
regime. -/
theorem apmm_cross_inner_sub_ge_normSq (k : ℕ) (x : H₁) (y : H₂) {ξ η₁ η₂ η₃ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη₃ : 0 < η₃) :
    ⟪K (apmmX K g h τ σ α β x₀ y₀ (k + 1) - apmmX K g h τ σ α β x₀ y₀ k),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - y⟫_ℝ -
      ξ * ⟪K (apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k - 1)),
        apmmY K g h τ σ α β x₀ y₀ k - y⟫_ℝ -
      (1 / 2 : ℝ) * (η₁ * ‖K‖ ^ 2 * ξ ^ 2 *
          ‖apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k - 1)‖ ^ 2 +
        ‖apmmY K g h τ σ α β x₀ y₀ (k + 1) - apmmY K g h τ σ α β x₀ y₀ k‖ ^ 2 / η₁) -
      (1 / 2 : ℝ) * (η₂ * ‖K‖ ^ 2 * (ξ - α (k - 1)) ^ 2 *
          ‖apmmY K g h τ σ α β x₀ y₀ (k + 1) - y‖ ^ 2 +
        ‖apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k - 1)‖ ^ 2 / η₂) -
      (1 / 2 : ℝ) * (η₃ * ‖K‖ ^ 2 * (β k) ^ 2 *
          ‖apmmX K g h τ σ α β x₀ y₀ (k + 1) - x‖ ^ 2 +
        ‖apmmY K g h τ σ α β x₀ y₀ (k + 1) - apmmY K g h τ σ α β x₀ y₀ k‖ ^ 2 / η₃) ≤
    ⟪K (apmmX K g h τ σ α β x₀ y₀ (k + 1) - apmmXBar K g h τ σ α β x₀ y₀ k),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - y⟫_ℝ -
      ⟪K (apmmX K g h τ σ α β x₀ y₀ (k + 1) - x),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - apmmYBar K g h τ σ α β x₀ y₀ (k + 1)⟫_ℝ := by
  set dx0 := apmmX K g h τ σ α β x₀ y₀ k - apmmX K g h τ σ α β x₀ y₀ (k - 1)
  set dx1 := apmmX K g h τ σ α β x₀ y₀ (k + 1) - x
  set dy0 := apmmY K g h τ σ α β x₀ y₀ (k + 1) - apmmY K g h τ σ α β x₀ y₀ k
  set dy1 := apmmY K g h τ σ α β x₀ y₀ (k + 1) - y
  linarith [apmm_cross_inner_decomp K g h τ σ α β x₀ y₀ k x y ξ,
    (le_abs_self _).trans (abs_mul_inner_map_le_normSq K dx0 dy0 ξ η₁ hη₁),
    (neg_le_abs _).trans (abs_mul_inner_map_le_normSq_right K dx0 dy1 (ξ - α (k - 1)) η₂ hη₂),
    (neg_le_abs _).trans (abs_mul_inner_map_le_normSq K dx1 dy0 (β k) η₃ hη₃)]

/-- Cauchy–Schwarz / Young bound on `|⟪K (x^{k+1} - x^k), y^{k+1} - y⟫|` in the `‖K‖ ^ 2` regime. -/
theorem abs_inner_map_sub_le (k : ℕ) (y : H₂) {η₄ : ℝ} (hη₄ : 0 < η₄) :
    |⟪K (apmmX K g h τ σ α β x₀ y₀ (k + 1) - apmmX K g h τ σ α β x₀ y₀ k),
        apmmY K g h τ σ α β x₀ y₀ (k + 1) - y⟫_ℝ| ≤
      (1 / 2 : ℝ) * (η₄ * ‖K‖ ^ 2 * ‖apmmY K g h τ σ α β x₀ y₀ (k + 1) - y‖ ^ 2 +
        (1 / η₄) * ‖apmmX K g h τ σ α β x₀ y₀ (k + 1) - apmmX K g h τ σ α β x₀ y₀ k‖ ^ 2) := by
  have hb := abs_mul_inner_map_le_normSq_right K
    (apmmX K g h τ σ α β x₀ y₀ (k + 1) - apmmX K g h τ σ α β x₀ y₀ k)
    (apmmY K g h τ σ α β x₀ y₀ (k + 1) - y) 1 η₄ hη₄
  rw [one_mul] at hb; exact hb.trans_eq (by field_simp)

end APMMInequalities
end StepEstimates
end Papers.arxiv_2310_20156
