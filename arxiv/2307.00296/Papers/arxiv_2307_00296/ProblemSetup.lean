module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Xiaoming Yuan, Hangrui Yue,
"Accelerated primal-dual methods with enlarged step sizes and operator learning for nonsmooth
optimal control problems", arXiv:2307.00296 (v1), https://arxiv.org/abs/2307.00296v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Nonsmooth Optimal Control Problem Setup and Primal-Dual Saddle Formulation

Foundational problem setup and Fenchel primal-dual saddle theory for nonsmooth PDE-constrained
optimal control on real Hilbert spaces $U$ and $Y$ with bounded linear solution operator
$S : U \to Y$, target state $y_d \in Y$, regularization parameter $\alpha > 0$, and proper,
convex, lower semicontinuous control potential $\theta : U \to \overline{\mathbb{R}}$, proved
under standard Lean axioms:

- **Constrained and reduced problems**: `trackingCost`, `trackingCostEReal`,
  `controlRegFunctional`, `optimalControlConstrainedObj`, `optimalControlReducedObj`,
  constrained–reduced equivalence, affine state-offset reduction, existence and uniqueness of
  optimal controls, and real-valued $\theta_0 : U \to \mathbb{R}$ bridges.
- **Primal-dual saddle problem**: closed form of $f^*$ (`fenchelConjugate_trackingCostEReal`),
  biconjugation (`biconjugate_trackingCostEReal`), `pdSaddleFunctional`, Fenchel duality
  $\sup_p \mathcal{L}_{\mathrm{PD}}(u, p) = f(Su) + g(u)$, `IsPdSaddlePoint`, and unique
  existence (`existsUnique_isPdSaddlePoint`).

## Main declarations

- `Papers.arxiv_2307_00296.trackingCost`, `Papers.arxiv_2307_00296.trackingCostEReal`,
  `Papers.arxiv_2307_00296.controlRegFunctional`,
  `Papers.arxiv_2307_00296.optimalControlConstrainedObj`,
  `Papers.arxiv_2307_00296.optimalControlReducedObj`,
  `Papers.arxiv_2307_00296.existsUnique_isMinOn_optimalControlReducedObj`,
  `Papers.arxiv_2307_00296.existsUnique_isMinOn_optimalControlConstrainedObj`.
- `Papers.arxiv_2307_00296.fenchelConjugate_trackingCostEReal`,
  `Papers.arxiv_2307_00296.biconjugate_trackingCostEReal`,
  `Papers.arxiv_2307_00296.pdSaddleFunctional`,
  `Papers.arxiv_2307_00296.iSup_pdSaddleFunctional_eq`,
  `Papers.arxiv_2307_00296.IsPdSaddlePoint`,
  `Papers.arxiv_2307_00296.isPdSaddlePoint_iff_isMinOn`,
  `Papers.arxiv_2307_00296.isPdSaddlePoint_iff_subdifferential`,
  `Papers.arxiv_2307_00296.existsUnique_isPdSaddlePoint`.

## Source correspondence

Anchored to `PDOL_final_1.tex` (`arXiv:2307.00296v1`, lines
135–204): `\label{Basic_Problem}`, `\label{saddlepoint}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_00296

open Filter Set Topology
open scoped NNReal InnerProductSpace

/-! ### Convex and Variational Helpers -/

private lemma lsc_coe_add {E : Type*} [TopologicalSpace E] {q : E → ℝ} {θ : E → EReal}
    (hq : Continuous q) (hθ : LowerSemicontinuous θ) (hbot : ∀ x, θ x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ (q x : EReal) + θ x) :=
  (continuous_coe_real_ereal.comp hq).lowerSemicontinuous.add' hθ fun x ↦
    EReal.continuousAt_add (.inr (hbot x)) (.inl (EReal.coe_ne_bot (q x)))

private lemma convex_epigraph_coe_add {E : Type*} [AddCommMonoid E] [Module ℝ E] {q : E → ℝ}
    {θ : E → EReal} (hq : ConvexOn ℝ Set.univ q) (hθ : Convex ℝ {p : E × ℝ | θ p.1 ≤ p.2})
    (hbot : ∀ x, θ x ≠ ⊥) : Convex ℝ {p : E × ℝ | (q p.1 : EReal) + θ p.1 ≤ p.2} := by
  intro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  have hfin {x : E} {t : ℝ} (h : (q x : EReal) + θ x ≤ (t : EReal)) :
      θ x ≠ ⊤ ∧ q x + (θ x).toReal ≤ t := by
    have ht : θ x ≠ ⊤ := fun htop ↦ EReal.coe_ne_top t
      (top_le_iff.1 (by rwa [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h))
    exact ⟨ht, by rwa [← EReal.coe_toReal ht (hbot x), ← EReal.coe_add, EReal.coe_le_coe_iff] at h⟩
  obtain ⟨ht₁, hr₁⟩ := hfin h₁; obtain ⟨ht₂, hr₂⟩ := hfin h₂
  have hq_comb : q (a • x₁ + b • x₂) ≤ a * q x₁ + b * q x₂ := by
    simpa only [smul_eq_mul] using hq.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
  refine (add_le_add (EReal.coe_le_coe_iff.2 hq_comb)
    (TauCeti.le_coe_of_convex_epigraph hθ ht₁ ht₂ ha hb hab)).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb]

/-- Directional variational inequality for the minimizer `uStar` of `(Q · : EReal) + θ` whenever
`Q` admits an exact second-order directional expansion along `u - uStar`. -/
lemma vi_of_isMinOn_add_quad {U : Type*} [AddCommGroup U] [Module ℝ U]
    {Q : U → ℝ} {θ : U → EReal} {uStar u : U} {L : ℝ}
    (hconv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hbot : ∀ z, θ z ≠ ⊥) (huStar : θ uStar ≠ ⊤)
    (hu : θ u ≠ ⊤) (hmin : ∀ w : U, (Q uStar : EReal) + θ uStar ≤ (Q w : EReal) + θ w)
    (hquad : ∃ C : ℝ, ∀ t : ℝ, Q (uStar + t • (u - uStar)) - Q uStar = t * L + t ^ 2 * C) :
    0 ≤ (θ u).toReal - (θ uStar).toReal + L := by
  obtain ⟨C, hC⟩ := hquad; by_contra hlt; push Not at hlt
  set δ : ℝ := -((θ u).toReal - (θ uStar).toReal + L); have hδ : 0 < δ := neg_pos.2 hlt
  have hstep {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : 0 ≤ -t * δ + t ^ 2 * C := by
    have hw : (1 - t) • uStar + t • u = uStar + t • (u - uStar) := by module
    have hmin_w := (hmin _).trans (add_le_add (le_refl _) (TauCeti.le_coe_of_convex_epigraph hconv
      huStar hu (sub_nonneg.2 ht1) ht0.le (sub_add_cancel 1 t)))
    rw [← EReal.coe_toReal huStar (hbot uStar), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, hw, EReal.toReal_coe] at hmin_w
    have hQ := hC t; dsimp only [δ] at *; linarith
  set M : ℝ := |C| + 1
  have hM : 0 < M := by positivity
  set t : ℝ := min 1 (δ / (2 * M))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
  have h2M : t * M ≤ δ / 2 := calc
    t * M ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
    _ = δ / 2 := by field_simp [hM.ne']
  have hquad_le : t ^ 2 * C ≤ t * (δ / 2) := calc
    t ^ 2 * C ≤ t ^ 2 * M :=
      mul_le_mul_of_nonneg_left ((le_abs_self C).trans (lt_add_one |C|).le) (sq_nonneg t)
    _ = t * (t * M) := by ring
    _ ≤ t * (δ / 2) := mul_le_mul_of_nonneg_left h2M ht0.le
  nlinarith [hstep ht0 (min_le_left _ _)]

/-- Subdifferential inclusion `-g₀ ∈ ∂θ(uStar)` for a global minimizer `uStar` of
`(Q · : EReal) + θ` when `Q` has Riesz directional derivative `g₀` at `uStar`. -/
lemma mem_subdifferential_of_isMinOn_add_quad {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {Q : U → ℝ} {θ : U → EReal} {uStar g₀ : U}
    (hconv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hbot : ∀ u, θ u ≠ ⊥) (huStar : θ uStar ≠ ⊤)
    (hmin : ∀ w : U, (Q uStar : EReal) + θ uStar ≤ (Q w : EReal) + θ w)
    (hquad : ∀ u : U, ∃ C : ℝ, ∀ t : ℝ,
      Q (uStar + t • (u - uStar)) - Q uStar = t * ⟪u - uStar, g₀⟫_ℝ + t ^ 2 * C) :
    -g₀ ∈ TauCeti.subdifferential (innerₗ U) θ uStar := by
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ U) hbot huStar).2
    fun u hu ↦ ?_
  rw [innerₗ_apply_apply, inner_neg_right]
  linarith [vi_of_isMinOn_add_quad hconv hbot huStar hu hmin (hquad u)]

private lemma convexOn_halfNormSq_comp {U Y : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : U →L[ℝ] Y) (y_d : Y) :
    ConvexOn ℝ Set.univ (fun u : U ↦ (1 / 2 : ℝ) * ‖S u - y_d‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hlin : S (a • x + b • y) - y_d = a • (S x - y_d) + b • (S y - y_d) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub,
      show a • S x - a • y_d + (b • S y - b • y_d) =
        (a • S x + b • S y) - (a + b) • y_d by rw [add_smul]; abel, hab, one_smul]
  have htri : ‖S (a • x + b • y) - y_d‖ ≤ a * ‖S x - y_d‖ + b * ‖S y - y_d‖ := by
    rw [hlin]; exact (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hd : a * ‖S x - y_d‖ ^ 2 + b * ‖S y - y_d‖ ^ 2 -
      (a * ‖S x - y_d‖ + b * ‖S y - y_d‖) ^ 2 = a * b * (‖S x - y_d‖ - ‖S y - y_d‖) ^ 2 := by
    linear_combination (a * ‖S x - y_d‖ ^ 2 + b * ‖S y - y_d‖ ^ 2) * hab.symm
  nlinarith [sq_nonneg (‖S x - y_d‖ - ‖S y - y_d‖), mul_nonneg ha hb]

private lemma convexOn_alpha_halfNormSq {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {α : ℝ} (hα : 0 ≤ α) : ConvexOn ℝ Set.univ (fun u : U ↦ (α / 2) * ‖u‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hd : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by
    linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
  nlinarith

/-! ### Constrained and Reduced Optimal Control Problems -/

section ProblemSetup

section TrackingDefs
variable {Y : Type*} [NormedAddCommGroup Y]

/-- Quadratic state-tracking cost $f(y) = \frac{1}{2}\|y - y_d\|_Y^2$. -/
noncomputable def trackingCost (y_d y : Y) : ℝ := (1 / 2 : ℝ) * ‖y - y_d‖ ^ 2
theorem trackingCost_def (y_d y : Y) : trackingCost y_d y = (1 / 2 : ℝ) * ‖y - y_d‖ ^ 2 := by rfl
@[grind =] theorem trackingCost_apply (y_d y : Y) :
    trackingCost y_d y = (2 : ℝ)⁻¹ * ‖y - y_d‖ ^ 2 := by simp [trackingCost_def]
@[simp] theorem trackingCost_self (y_d : Y) : trackingCost y_d y_d = 0 := by simp [trackingCost_def]
/-- Nonnegativity of `trackingCost`. -/
theorem trackingCost_nonneg (y_d y : Y) : 0 ≤ trackingCost y_d y := by
  rw [trackingCost_def]; positivity

/-- Extended-real quadratic state-tracking cost $f(y) = \frac{1}{2}\|y - y_d\|_Y^2$. -/
noncomputable def trackingCostEReal (y_d y : Y) : EReal := (trackingCost y_d y : EReal)
theorem trackingCostEReal_def (y_d y : Y) :
    trackingCostEReal y_d y = (trackingCost y_d y : EReal) := by rfl
@[grind =] theorem trackingCostEReal_apply (y_d y : Y) :
    trackingCostEReal y_d y = (((1 / 2 : ℝ) * ‖y - y_d‖ ^ 2 : ℝ) : EReal) := by rfl
@[simp] theorem trackingCostEReal_ne_bot (y_d y : Y) : trackingCostEReal y_d y ≠ ⊥ := by
  rw [trackingCostEReal_def]; exact EReal.coe_ne_bot _
@[simp] theorem trackingCostEReal_ne_top (y_d y : Y) : trackingCostEReal y_d y ≠ ⊤ := by
  rw [trackingCostEReal_def]; exact EReal.coe_ne_top _
@[simp] theorem toReal_trackingCostEReal (y_d y : Y) :
    (trackingCostEReal y_d y).toReal = trackingCost y_d y := by
  rw [trackingCostEReal_def, EReal.toReal_coe]

end TrackingDefs

section ControlRegDefs
variable {U : Type*} [NormedAddCommGroup U]

/-- Control regularization functional $g(u) = \frac{\alpha}{2}\|u\|_U^2 + \theta(u)$. -/
noncomputable def controlRegFunctional (α : ℝ) (θ : U → EReal) (u : U) : EReal :=
  (((α / 2) * ‖u‖ ^ 2 : ℝ) : EReal) + θ u
theorem controlRegFunctional_def (α : ℝ) (θ : U → EReal) (u : U) :
    controlRegFunctional α θ u = (((α / 2) * ‖u‖ ^ 2 : ℝ) : EReal) + θ u := by rfl
@[grind =] theorem controlRegFunctional_apply (α : ℝ) (θ : U → EReal) (u : U) :
    controlRegFunctional α θ u = (((α / 2) * ‖u‖ ^ 2 : ℝ) : EReal) + θ u := by rfl
/-- Whenever $\theta(u) \neq -\infty$, `controlRegFunctional α θ u ≠ ⊥`. -/
theorem controlRegFunctional_ne_bot {α : ℝ} {θ : U → EReal} {u : U} (hθ : θ u ≠ ⊥) :
    controlRegFunctional α θ u ≠ ⊥ := by
  rw [controlRegFunctional_def]; exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hθ⟩
theorem controlRegFunctional_ne_top_iff (α : ℝ) {θ : U → EReal} {u : U} :
    controlRegFunctional α θ u ≠ ⊤ ↔ θ u ≠ ⊤ := by
  rw [controlRegFunctional_def]
  exact ⟨fun h ht ↦ h (by rw [ht, EReal.coe_add_top]),
    fun h ↦ EReal.add_ne_top (EReal.coe_ne_top _) h⟩
/-- Real representative of `controlRegFunctional` when $\theta(u)$ is finite. -/
theorem toReal_controlRegFunctional {α : ℝ} {θ : U → EReal} {u : U}
    (hbot : θ u ≠ ⊥) (htop : θ u ≠ ⊤) :
    (controlRegFunctional α θ u).toReal = (α / 2) * ‖u‖ ^ 2 + (θ u).toReal := by
  rw [controlRegFunctional_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_add]
  exact EReal.toReal_coe _
/-- Properness of `controlRegFunctional α θ` whenever $\theta$ is proper. -/
theorem isProperPotential_controlRegFunctional (α : ℝ) {θ : U → EReal}
    (hθ : VariationalAnalysis.IsProperPotential θ) :
    VariationalAnalysis.IsProperPotential (controlRegFunctional α θ) := by
  rw [VariationalAnalysis.isProperPotential_iff]; obtain ⟨u₀, hu₀⟩ := hθ.exists_ne_top
  exact ⟨fun u ↦ controlRegFunctional_ne_bot (hθ.ne_bot u), u₀,
    (controlRegFunctional_ne_top_iff α).2 hu₀⟩
/-- Epigraphical convexity of `controlRegFunctional α θ` for $\alpha \ge 0$ and convex $\theta$. -/
theorem convex_epigraph_controlRegFunctional [InnerProductSpace ℝ U] {α : ℝ} (hα : 0 ≤ α)
    {θ : U → EReal} (hbot : ∀ u, θ u ≠ ⊥) (hconv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) :
    Convex ℝ {p : U × ℝ | controlRegFunctional α θ p.1 ≤ p.2} := by
  simpa only [controlRegFunctional_def] using
    convex_epigraph_coe_add (convexOn_alpha_halfNormSq hα) hconv hbot
/-- Lower semicontinuity of `controlRegFunctional α θ` when $\theta$ is lsc and $> -\infty$. -/
theorem lowerSemicontinuous_controlRegFunctional (α : ℝ) {θ : U → EReal} (hbot : ∀ u, θ u ≠ ⊥)
    (hlsc : LowerSemicontinuous θ) : LowerSemicontinuous (controlRegFunctional α θ) := by
  have hcont : Continuous (fun u : U ↦ (α / 2) * ‖u‖ ^ 2) := by fun_prop
  exact lsc_coe_add hcont hlsc hbot

end ControlRegDefs

section ObjectiveDefs
variable {U Y : Type*} [NormedAddCommGroup U] [NormedAddCommGroup Y]

/-- Constrained optimal control objective $\frac{1}{2}\|y - y_d\|_Y^2 + \frac{\alpha}{2}\|u\|_U^2 +
\theta(u)$. -/
noncomputable def optimalControlConstrainedObj (y_d : Y) (α : ℝ) (θ : U → EReal)
    (u : U) (y : Y) : EReal := trackingCostEReal y_d y + controlRegFunctional α θ u
theorem optimalControlConstrainedObj_def (y_d : Y) (α : ℝ) (θ : U → EReal) (u : U) (y : Y) :
    optimalControlConstrainedObj y_d α θ u y =
      trackingCostEReal y_d y + controlRegFunctional α θ u := by rfl
@[grind =] theorem optimalControlConstrainedObj_apply (y_d : Y) (α : ℝ) (θ : U → EReal)
    (u : U) (y : Y) : optimalControlConstrainedObj y_d α θ u y =
      (((1 / 2 : ℝ) * ‖y - y_d‖ ^ 2 : ℝ) : EReal) + ((((α / 2) * ‖u‖ ^ 2 : ℝ) : EReal) + θ u) := by
  rfl

variable [NormedSpace ℝ U] [NormedSpace ℝ Y] (S : U →L[ℝ] Y) (y_d : Y)

/-- Reduced optimal control objective $f(Su) + g(u) = \frac{1}{2}\|Su - y_d\|_Y^2 +
\frac{\alpha}{2}\|u\|_U^2 + \theta(u)$. -/
noncomputable def optimalControlReducedObj (α : ℝ) (θ : U → EReal) (u : U) : EReal :=
  trackingCostEReal y_d (S u) + controlRegFunctional α θ u
theorem optimalControlReducedObj_def (α : ℝ) (θ : U → EReal) (u : U) :
    optimalControlReducedObj S y_d α θ u =
      trackingCostEReal y_d (S u) + controlRegFunctional α θ u := by rfl
@[grind =] theorem optimalControlReducedObj_apply (α : ℝ) (θ : U → EReal) (u : U) :
    optimalControlReducedObj S y_d α θ u =
      (((1 / 2 : ℝ) * ‖S u - y_d‖ ^ 2 : ℝ) : EReal) +
        ((((α / 2) * ‖u‖ ^ 2 : ℝ) : EReal) + θ u) := by rfl

/-- Equivalence between constrained minimization on $\{(u, y) \mid y = Su\}$ and reduced
minimization on `Set.univ`. -/
theorem isMinOn_optimalControlConstrainedObj_iff (α : ℝ) (θ : U → EReal) (uStar : U)
    (yStar : Y) :
    (yStar = S uStar ∧ IsMinOn (fun p : U × Y ↦ optimalControlConstrainedObj y_d α θ p.1 p.2)
        {p : U × Y | p.2 = S p.1} (uStar, yStar)) ↔
      (yStar = S uStar ∧ IsMinOn (optimalControlReducedObj S y_d α θ) Set.univ uStar) := by
  refine and_congr_right fun hy ↦ ?_; subst hy
  simp only [isMinOn_iff, mem_ofPred_eq, mem_univ, forall_const, Prod.forall,
    optimalControlConstrainedObj_def, optimalControlReducedObj_def]
  exact ⟨fun h u ↦ h u (S u) rfl, fun h u y hy' ↦ hy' ▸ h u⟩

theorem isMinOn_optimalControlConstrainedObj_apply_iff (α : ℝ) (θ : U → EReal) (uStar : U) :
    IsMinOn (fun p : U × Y ↦ optimalControlConstrainedObj y_d α θ p.1 p.2)
        {p : U × Y | p.2 = S p.1} (uStar, S uStar) ↔
      IsMinOn (optimalControlReducedObj S y_d α θ) Set.univ uStar := by
  simpa only [true_and] using isMinOn_optimalControlConstrainedObj_iff S y_d α θ uStar (S uStar)

/-- Reduction of an inhomogeneous affine state equation $y = S u + y_0$ to the homogeneous
reduced objective with shifted target $y_d - y_0$. -/
theorem optimalControlConstrainedObj_affine_eq (y₀ : Y) (α : ℝ) (θ : U → EReal) (u : U) :
    optimalControlConstrainedObj y_d α θ u (S u + y₀) =
      optimalControlReducedObj S (y_d - y₀) α θ u := by
  rw [optimalControlConstrainedObj_def, optimalControlReducedObj_def, trackingCostEReal_def,
    trackingCostEReal_def, trackingCost_def, trackingCost_def,
    show S u + y₀ - y_d = S u - (y_d - y₀) by abel]

end ObjectiveDefs

section ExistenceUniqueness
variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (S : U →L[ℝ] Y) (y_d : Y)

/-- Existence and uniqueness of the optimal control minimizing `optimalControlReducedObj` whenever
$\alpha > 0$ and $\theta$ is proper, convex, and lower semicontinuous. -/
theorem existsUnique_isMinOn_optimalControlReducedObj {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ) :
    ∃! uStar : U, IsMinOn (optimalControlReducedObj S y_d α θ) Set.univ uStar := by
  let φ : U → EReal := fun u ↦ trackingCostEReal y_d (S u) + θ u
  have hφ_prop : VariationalAnalysis.IsProperPotential φ := by
    rw [VariationalAnalysis.isProperPotential_iff]; obtain ⟨u₀, hu₀⟩ := hθ_prop.exists_ne_top
    exact ⟨fun u ↦ EReal.add_ne_bot_iff.2 ⟨trackingCostEReal_ne_bot _ _, hθ_prop.ne_bot u⟩,
      u₀, EReal.add_ne_top (trackingCostEReal_ne_top _ _) hu₀⟩
  have hφ_conv : Convex ℝ {p : U × ℝ | φ p.1 ≤ p.2} := by
    simpa only [φ, trackingCostEReal_def, trackingCost_def] using
      convex_epigraph_coe_add (convexOn_halfNormSq_comp S y_d) hθ_conv hθ_prop.ne_bot
  have hφ_lsc : LowerSemicontinuous φ := by
    have hcont : Continuous (fun u : U ↦ (1 / 2 : ℝ) * ‖S u - y_d‖ ^ 2) := by fun_prop
    simpa only [φ, trackingCostEReal_def, trackingCost_def] using
      lsc_coe_add hcont hθ_lsc hθ_prop.ne_bot
  let τ : ℝ≥0 := Real.toNNReal α⁻¹; have hτ : 0 < τ := Real.toNNReal_pos.2 (inv_pos.2 hα)
  have heq : ∀ u : U, φ u + ((edist (0 : U) u ^ 2 / (2 * (τ : ENNReal)) : ENNReal) : EReal) =
        optimalControlReducedObj S y_d α θ u := fun u ↦ by
    have hcoe := TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ (0 : U) u
    rw [hcoe, dist_zero_left,
      Real.coe_toNNReal _ (inv_nonneg.2 hα.le), optimalControlReducedObj_def,
      controlRegFunctional_def, show ‖u‖ ^ 2 / (2 * α⁻¹) = (α / 2) * ‖u‖ ^ 2 by
        field_simp [hα.ne']]
    dsimp only [φ]; rw [trackingCostEReal_def]
    induction hθu : θ u with
    | bot => exact absurd hθu (hθ_prop.ne_bot u)
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_add_top,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    | coe r => simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  obtain ⟨uStar, huStar, huniq⟩ :=
    VariationalAnalysis.existsUnique_mem_moreauYosidaResolvent hφ_prop hφ_conv hφ_lsc hτ (0 : U)
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn] at huStar
  refine ⟨uStar, by simpa only [heq] using huStar, fun u hu ↦ huniq u ?_⟩
  change u ∈ TauCeti.moreauYosidaResolvent φ τ 0
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]; simpa only [heq] using hu

/-- Existence and uniqueness of the solution $(u^\star, y^\star)$ to the constrained optimal control
problem whenever $\alpha > 0$ and $\theta$ is proper, convex, and lower semicontinuous. -/
theorem existsUnique_isMinOn_optimalControlConstrainedObj {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ) :
    ∃! p : U × Y, p.2 = S p.1 ∧
      IsMinOn (fun q : U × Y ↦ optimalControlConstrainedObj y_d α θ q.1 q.2)
        {q : U × Y | q.2 = S q.1} p := by
  obtain ⟨uStar, huStar, huniq⟩ :=
    existsUnique_isMinOn_optimalControlReducedObj S y_d hα hθ_prop hθ_conv hθ_lsc
  refine ⟨(uStar, S uStar),
    (isMinOn_optimalControlConstrainedObj_iff S y_d α θ uStar (S uStar)).2 ⟨rfl, huStar⟩,
    fun ⟨u, y⟩ ⟨hy, hmin⟩ ↦ ?_⟩
  have heq := huniq u (((isMinOn_optimalControlConstrainedObj_iff S y_d α θ u y).1 ⟨hy, hmin⟩).2)
  exact Prod.ext heq (hy.trans (congrArg S heq))

end ExistenceUniqueness

section RealValuedBridges

/-- Every real-valued functional $\theta_0 : U \to \mathbb{R}$ lifts to a proper potential. -/
theorem isProperPotential_coe {U : Type*} [Nonempty U] (θ₀ : U → ℝ) :
    VariationalAnalysis.IsProperPotential (fun u ↦ (θ₀ u : EReal)) :=
  (VariationalAnalysis.isProperPotential_iff).2
    ⟨fun _ ↦ EReal.coe_ne_bot _, Classical.arbitrary U, EReal.coe_ne_top _⟩

theorem convex_epigraph_coe_iff {U : Type*} [AddCommMonoid U] [SMul ℝ U] {θ₀ : U → ℝ} :
    Convex ℝ {p : U × ℝ | ((θ₀ p.1 : EReal) ≤ p.2)} ↔ ConvexOn ℝ Set.univ θ₀ := by
  classical
  have hset : {p : U × ℝ | ((θ₀ p.1 : EReal) ≤ p.2)} =
      {p : U × ℝ | (if p.1 ∈ (Set.univ : Set U) then (θ₀ p.1 : EReal) else ⊤) ≤ p.2} := by
    ext ⟨u, r⟩; simp
  rw [hset, ← TauCeti.convexOn_iff_convex_epigraph_ite]

theorem lowerSemicontinuous_coe_iff {U : Type*} [TopologicalSpace U] {θ₀ : U → ℝ} :
    LowerSemicontinuous (fun u ↦ (θ₀ u : EReal)) ↔ LowerSemicontinuous θ₀ := by
  rw [lowerSemicontinuous_iff_isClosed_preimage, lowerSemicontinuous_iff_isClosed_preimage]
  refine ⟨fun h r ↦ ?_, fun h a ↦ ?_⟩
  · convert h (r : EReal) using 1; ext u; simp [EReal.coe_le_coe_iff]
  · induction a with
    | bot => convert isClosed_empty using 1; ext u; simp
    | top => convert isClosed_univ using 1; ext u; simp
    | coe r => convert h r using 1; ext u; simp [EReal.coe_le_coe_iff]

/-- Existence and uniqueness of the optimal control for real-valued convex lsc $\theta_0$. -/
theorem existsUnique_isMinOn_optimalControlReducedObj_coe {U Y : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : U →L[ℝ] Y) (y_d : Y) {α : ℝ} (hα : 0 < α) {θ₀ : U → ℝ}
    (hθ_conv : ConvexOn ℝ Set.univ θ₀) (hθ_lsc : LowerSemicontinuous θ₀) :
    ∃! uStar : U,
      IsMinOn (optimalControlReducedObj S y_d α (fun u ↦ (θ₀ u : EReal))) Set.univ uStar :=
  existsUnique_isMinOn_optimalControlReducedObj S y_d hα (isProperPotential_coe θ₀)
    (convex_epigraph_coe_iff.2 hθ_conv) (lowerSemicontinuous_coe_iff.2 hθ_lsc)

end RealValuedBridges

end ProblemSetup

/-! ### Fenchel Conjugate of the Tracking Cost and Primal-Dual Saddle Problem -/

section PrimalDualSaddle

/-- Exact closed form of $f^*(p) = \frac{1}{2}\|p\|_Y^2 + \langle p, y_d \rangle_Y$. -/
theorem fenchelConjugate_trackingCostEReal {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (y_d p : Y) :
    TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d) p =
      (((1 / 2 : ℝ) * ‖p‖ ^ 2 + ⟪p, y_d⟫_ℝ : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ Y) fun y ↦ ?_) ?_
  · rw [innerₗ_apply_apply, trackingCostEReal_def, trackingCost_def, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖(y - y_d) - p‖ ^ 2 := by positivity
    rw [norm_sub_sq_real] at hsq
    have hsplit : ⟪y, p⟫_ℝ = ⟪y - y_d, p⟫_ℝ + ⟪y_d, p⟫_ℝ := by
      rw [← inner_add_left, sub_add_cancel]
    have hcomm1 : ⟪y - y_d, p⟫_ℝ = ⟪p, y - y_d⟫_ℝ := real_inner_comm _ _
    have hcomm2 : ⟪y_d, p⟫_ℝ = ⟪p, y_d⟫_ℝ := real_inner_comm _ _
    linarith
  · refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ Y)
      (trackingCostEReal y_d) (y_d + p) p)
    rw [innerₗ_apply_apply, trackingCostEReal_def, trackingCost_def, ← EReal.coe_sub,
      EReal.coe_le_coe_iff, add_sub_cancel_left, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_comm y_d p]; linarith

/-- Biconjugation identity for the quadratic tracking cost $f^{**} = f$. -/
theorem biconjugate_trackingCostEReal {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (y_d y : Y) :
    TauCeti.fenchelConjugate (innerₗ Y)
        (TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d)) y =
      trackingCostEReal y_d y := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ Y) fun p ↦ ?_) ?_
  · rw [innerₗ_apply_apply, fenchelConjugate_trackingCostEReal, trackingCostEReal_def,
      trackingCost_def, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖p - (y - y_d)‖ ^ 2 := by positivity
    rw [norm_sub_sq_real, inner_sub_right] at hsq
    have hcomm1 : ⟪p, y⟫_ℝ = ⟪y, p⟫_ℝ := real_inner_comm _ _
    have hcomm2 : ⟪p, y_d⟫_ℝ = ⟪y_d, p⟫_ℝ := real_inner_comm _ _
    linarith
  · refine le_trans ?_ (TauCeti.sub_le_fenchelConjugate (innerₗ Y)
      (TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d)) (y - y_d) y)
    rw [innerₗ_apply_apply, fenchelConjugate_trackingCostEReal, trackingCostEReal_def,
      trackingCost_def, ← EReal.coe_sub, EReal.coe_le_coe_iff, inner_sub_left, inner_sub_left,
      real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_self_eq_norm_sq]
    have hcomm : ⟪y_d, y⟫_ℝ = ⟪y, y_d⟫_ℝ := real_inner_comm _ _
    linarith

/-- Properness of the Fenchel conjugate $f^*$ of `trackingCostEReal y_d`. -/
lemma isProperPotential_fenchelConjugate_trackingCostEReal {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (y_d : Y) :
    VariationalAnalysis.IsProperPotential
      (TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d)) := by
  rw [VariationalAnalysis.isProperPotential_iff]
  exact ⟨fun p ↦ by rw [fenchelConjugate_trackingCostEReal]; exact EReal.coe_ne_bot _,
    0, by rw [fenchelConjugate_trackingCostEReal]; exact EReal.coe_ne_top _⟩

section SaddleFunctional

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (S : U →L[ℝ] Y) (y_d : Y)

/-- Primal-dual saddle functional $g(u) + \langle p, S u \rangle_Y - f^*(p)$. -/
noncomputable def pdSaddleFunctional (α : ℝ) (θ : U → EReal) (u : U) (p : Y) : EReal :=
  controlRegFunctional α θ u +
    ((⟪p, S u⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d) p)
theorem pdSaddleFunctional_def (α : ℝ) (θ : U → EReal) (u : U) (p : Y) :
    pdSaddleFunctional S y_d α θ u p = controlRegFunctional α θ u +
      ((⟪p, S u⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d) p) := by rfl
@[grind =] theorem pdSaddleFunctional_eq (α : ℝ) (θ : U → EReal) (u : U) (p : Y) :
    pdSaddleFunctional S y_d α θ u p =
      controlRegFunctional α θ u + ((⟪p, S u - y_d⟫_ℝ - (1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal) := by
  rw [pdSaddleFunctional_def, fenchelConjugate_trackingCostEReal, ← EReal.coe_sub, inner_sub_right]
  congr 2; ring

/-- Fenchel duality identity $\sup_p \mathcal{L}_{\mathrm{PD}}(u, p) = f(Su) + g(u)$. -/
theorem iSup_pdSaddleFunctional_eq (α : ℝ) (θ : U → EReal) (u : U) :
    (⨆ p : Y, pdSaddleFunctional S y_d α θ u p) = optimalControlReducedObj S y_d α θ u := by
  have hsup : (⨆ p : Y, ((⟪p, S u - y_d⟫_ℝ - (1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal)) =
      trackingCostEReal y_d (S u) := by
    refine le_antisymm (iSup_le fun p ↦ ?_) ?_
    · rw [trackingCostEReal_def, trackingCost_def, EReal.coe_le_coe_iff]
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖p - (S u - y_d)‖ ^ 2 := by positivity
      rw [norm_sub_sq_real] at hsq; linarith
    · refine le_trans ?_ (le_iSup
        (fun p : Y ↦ ((⟪p, S u - y_d⟫_ℝ - (1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal)) (S u - y_d))
      rw [trackingCostEReal_def, trackingCost_def, EReal.coe_le_coe_iff, real_inner_self_eq_norm_sq]
      linarith
  simp_rw [pdSaddleFunctional_eq S y_d α θ u]
  induction hg : controlRegFunctional α θ u with
  | bot => rw [optimalControlReducedObj_def, hg, EReal.add_bot]
           simp only [EReal.bot_add, ciSup_const]
  | top =>
    rw [optimalControlReducedObj_def, hg, EReal.add_top_of_ne_bot (trackingCostEReal_ne_bot _ _)]
    have htop : ∀ p : Y, (⊤ : EReal) + ((⟪p, S u - y_d⟫_ℝ - (1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal) =
        ⊤ := fun _ ↦ EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
    simp_rw [htop, ciSup_const]
  | coe r =>
    have hadd : (⨆ p : Y, (r : EReal) +
          ((⟪p, S u - y_d⟫_ℝ - (1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal)) =
        (r : EReal) + ⨆ p : Y, ((⟪p, S u - y_d⟫_ℝ - (1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal) := by
      refine le_antisymm (iSup_le fun p ↦ add_le_add_right (le_iSup
        (fun q : Y ↦ ((⟪q, S u - y_d⟫_ℝ - (1 / 2 : ℝ) * ‖q‖ ^ 2 : ℝ) : EReal)) p) _) ?_
      rw [hsup, trackingCostEReal_def, trackingCost_def]
      refine le_trans ?_ (le_iSup (fun p : Y ↦ (r : EReal) +
        ((⟪p, S u - y_d⟫_ℝ - (1 / 2 : ℝ) * ‖p‖ ^ 2 : ℝ) : EReal)) (S u - y_d))
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_self_eq_norm_sq]
      linarith
    rw [hadd, hsup, optimalControlReducedObj_def, hg, add_comm]

/-- Saddle point predicate for the primal-dual saddle functional. -/
def IsPdSaddlePoint (α : ℝ) (θ : U → EReal) (uStar : U) (pStar : Y) : Prop :=
  (∀ p : Y, pdSaddleFunctional S y_d α θ uStar p ≤ pdSaddleFunctional S y_d α θ uStar pStar) ∧
    (∀ u : U, pdSaddleFunctional S y_d α θ uStar pStar ≤ pdSaddleFunctional S y_d α θ u pStar)
theorem isPdSaddlePoint_def (α : ℝ) (θ : U → EReal) (uStar : U) (pStar : Y) :
    IsPdSaddlePoint S y_d α θ uStar pStar =
      ((∀ p : Y, pdSaddleFunctional S y_d α θ uStar p ≤
          pdSaddleFunctional S y_d α θ uStar pStar) ∧
        (∀ u : U, pdSaddleFunctional S y_d α θ uStar pStar ≤
          pdSaddleFunctional S y_d α θ u pStar)) := by
  rfl
@[simp, grind =] theorem isPdSaddlePoint_iff {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ} {θ : U → EReal}
    {uStar : U} {pStar : Y} : IsPdSaddlePoint S y_d α θ uStar pStar ↔
      (∀ p : Y, pdSaddleFunctional S y_d α θ uStar p ≤
          pdSaddleFunctional S y_d α θ uStar pStar) ∧
        (∀ u : U, pdSaddleFunctional S y_d α θ uStar pStar ≤
          pdSaddleFunctional S y_d α θ u pStar) := by
  rfl

/-- Domain finiteness and dual variable identity $p^\star = S u^\star - y_d$ at any primal-dual
saddle point. -/
lemma pdSaddlePoint_dual_eq {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ} {θ : U → EReal}
    (hθ_bot : ∀ u, θ u ≠ ⊥) (hθ_dom : ∃ u₀, θ u₀ ≠ ⊤) {uStar : U} {pStar : Y}
    (hsad : IsPdSaddlePoint S y_d α θ uStar pStar) : θ uStar ≠ ⊤ ∧ pStar = S uStar - y_d := by
  obtain ⟨u₀, hu₀⟩ := hθ_dom
  have huStar_top : θ uStar ≠ ⊤ := fun htop ↦ by
    have hle := hsad.2 u₀
    rw [pdSaddleFunctional_eq, pdSaddleFunctional_eq, controlRegFunctional_def,
      controlRegFunctional_def, htop, EReal.coe_add_top,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hle
    exact EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) hu₀) (EReal.coe_ne_top _) hle
  refine ⟨huStar_top, ?_⟩; have hmax := hsad.1 (S uStar - y_d)
  rw [pdSaddleFunctional_eq, pdSaddleFunctional_eq,
    ← EReal.coe_toReal ((controlRegFunctional_ne_top_iff α).2 huStar_top)
      (controlRegFunctional_ne_bot (hθ_bot uStar)),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_self_eq_norm_sq] at hmax
  have hsq : ‖pStar - (S uStar - y_d)‖ ^ 2 ≤ 0 := by rw [norm_sub_sq_real]; linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))

/-- Characterization of primal-dual saddle points via global minimization of the reduced objective
and $p^\star = S u^\star - y_d$. -/
theorem isPdSaddlePoint_iff_isMinOn {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ} (hα : 0 ≤ α)
    {θ : U → EReal} (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) {uStar : U} {pStar : Y} :
    IsPdSaddlePoint S y_d α θ uStar pStar ↔
      pStar = S uStar - y_d ∧ IsMinOn (optimalControlReducedObj S y_d α θ) Set.univ uStar := by
  constructor
  · intro hsad
    obtain ⟨_, hpStar⟩ := pdSaddlePoint_dual_eq hθ_prop.ne_bot hθ_prop.exists_ne_top hsad
    refine ⟨hpStar, isMinOn_univ_iff.2 fun u ↦ ?_⟩
    have heq : optimalControlReducedObj S y_d α θ uStar =
        pdSaddleFunctional S y_d α θ uStar pStar := by
      rw [← iSup_pdSaddleFunctional_eq]
      exact le_antisymm (iSup_le hsad.1) (le_iSup (pdSaddleFunctional S y_d α θ uStar) pStar)
    rw [heq]; refine (hsad.2 u).trans ?_; rw [← iSup_pdSaddleFunctional_eq]
    exact le_iSup (pdSaddleFunctional S y_d α θ u) pStar
  · rintro ⟨rfl, hmin⟩
    have huStar_top : θ uStar ≠ ⊤ := by
      obtain ⟨u₀, hu₀⟩ := hθ_prop.exists_ne_top; have hle := isMinOn_univ_iff.1 hmin u₀
      by_contra htop
      rw [optimalControlReducedObj_def, controlRegFunctional_def, htop, EReal.coe_add_top,
        EReal.add_top_of_ne_bot (trackingCostEReal_ne_bot _ _), top_le_iff] at hle
      exact EReal.add_ne_top (trackingCostEReal_ne_top _ _)
        ((controlRegFunctional_ne_top_iff α).2 hu₀) hle
    refine ⟨fun p ↦ ?_, fun u ↦ ?_⟩
    · rw [pdSaddleFunctional_eq, pdSaddleFunctional_eq]
      refine add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖p - (S uStar - y_d)‖ ^ 2 := by positivity
      rw [norm_sub_sq_real] at hsq; rw [real_inner_self_eq_norm_sq]; linarith
    · rcases eq_or_ne (θ u) ⊤ with hu_top | hu_top
      · rw [pdSaddleFunctional_eq S y_d α θ u, controlRegFunctional_def, hu_top,
          EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
      have hvi : 0 ≤ (θ u).toReal - (θ uStar).toReal +
          (α * ⟪u - uStar, uStar⟫_ℝ + ⟪S (u - uStar), S uStar - y_d⟫_ℝ) := by
        refine vi_of_isMinOn_add_quad
          (Q := fun w : U ↦ (1 / 2 : ℝ) * ‖S w - y_d‖ ^ 2 + (α / 2) * ‖w‖ ^ 2)
          hθ_conv hθ_prop.ne_bot huStar_top hu_top (fun w ↦ ?_) ?_
        · simpa only [optimalControlReducedObj_def, trackingCostEReal_def, trackingCost_def,
            controlRegFunctional_def, ← add_assoc, ← EReal.coe_add] using isMinOn_univ_iff.1 hmin w
        · refine ⟨(1 / 2 : ℝ) * ‖S (u - uStar)‖ ^ 2 + (α / 2) * ‖u - uStar‖ ^ 2, fun t ↦ ?_⟩
          have hS : S (uStar + t • (u - uStar)) - y_d =
              (S uStar - y_d) + t • S (u - uStar) := by rw [map_add, map_smul]; abel
          rw [hS, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, real_inner_smul_right, real_inner_smul_right,
            real_inner_comm (S uStar - y_d) (S (u - uStar)), real_inner_comm uStar (u - uStar)]
          ring
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at hvi
      rw [pdSaddleFunctional_eq, pdSaddleFunctional_eq,
        ← EReal.coe_toReal ((controlRegFunctional_ne_top_iff α).2 huStar_top)
          (controlRegFunctional_ne_bot (hθ_prop.ne_bot uStar)),
        ← EReal.coe_toReal ((controlRegFunctional_ne_top_iff α).2 hu_top)
          (controlRegFunctional_ne_bot (hθ_prop.ne_bot u)),
        toReal_controlRegFunctional (hθ_prop.ne_bot uStar) huStar_top,
        toReal_controlRegFunctional (hθ_prop.ne_bot u) hu_top,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hα_sq : 0 ≤ (α / 2) * ‖u - uStar‖ ^ 2 :=
        mul_nonneg (div_nonneg hα zero_le_two) (sq_nonneg _)
      rw [norm_sub_sq_real] at hα_sq
      have hlin_S : ⟪S uStar - y_d, S u - y_d⟫_ℝ - ⟪S uStar - y_d, S uStar - y_d⟫_ℝ =
          ⟪S (u - uStar), S uStar - y_d⟫_ℝ := by
        rw [← inner_sub_right, show S u - y_d - (S uStar - y_d) = S (u - uStar) by
          rw [map_sub]; abel, real_inner_comm]
      linarith

/-- Subdifferential characterization of primal-dual saddle points. -/
theorem isPdSaddlePoint_iff_subdifferential [CompleteSpace U] [CompleteSpace Y]
    {S : U →L[ℝ] Y} {y_d : Y} {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) {uStar : U} {pStar : Y} :
    IsPdSaddlePoint S y_d α θ uStar pStar ↔
      pStar = S uStar - y_d ∧
        -(α • uStar + ContinuousLinearMap.adjoint S pStar) ∈
          TauCeti.subdifferential (innerₗ U) θ uStar := by
  constructor
  · intro hsad
    obtain ⟨huStar_top, rfl⟩ := pdSaddlePoint_dual_eq hθ_prop.ne_bot hθ_prop.exists_ne_top hsad
    refine ⟨rfl, mem_subdifferential_of_isMinOn_add_quad
      (Q := fun u' ↦ (α / 2) * ‖u'‖ ^ 2 + ⟪S uStar - y_d, S u' - y_d⟫_ℝ -
        (1 / 2 : ℝ) * ‖S uStar - y_d‖ ^ 2)
      hθ_conv hθ_prop.ne_bot huStar_top (fun w ↦ ?_) (fun u' ↦ ?_)⟩
    · have hw := hsad.2 w
      rw [pdSaddleFunctional_eq, pdSaddleFunctional_eq, controlRegFunctional_def,
        controlRegFunctional_def] at hw
      induction htw : θ w with
      | bot => exact absurd htw (hθ_prop.ne_bot w)
      | top => rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
      | coe rw' =>
        rw [← EReal.coe_toReal huStar_top (hθ_prop.ne_bot uStar)] at hw ⊢
        simp only [htw, ← EReal.coe_add, EReal.coe_le_coe_iff] at hw ⊢; linarith
    · refine ⟨(α / 2) * ‖u' - uStar‖ ^ 2, fun t ↦ ?_⟩
      have hS : S (uStar + t • (u' - uStar)) - y_d = (S uStar - y_d) + t • S (u' - uStar) := by
        rw [map_add, map_smul]; abel
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
        hS, inner_add_right, real_inner_smul_right, inner_add_right, real_inner_smul_right]
      have hc1 : ⟪uStar, u' - uStar⟫_ℝ = ⟪u' - uStar, uStar⟫_ℝ := real_inner_comm _ _
      have hc2 : ⟪S uStar - y_d, S (u' - uStar)⟫_ℝ =
          ⟪u' - uStar, ContinuousLinearMap.adjoint S (S uStar - y_d)⟫_ℝ := by
        rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right]
      rw [hc1, hc2]; ring
  · rintro ⟨rfl, hsub⟩
    refine (isPdSaddlePoint_iff_isMinOn hα hθ_prop hθ_conv).2 ⟨rfl, isMinOn_univ_iff.2 fun u ↦ ?_⟩
    rcases eq_or_ne (θ u) ⊤ with hu_top | hu_top
    · simp only [optimalControlReducedObj_def, controlRegFunctional_def, hu_top, EReal.coe_add_top,
        EReal.add_top_of_ne_bot (trackingCostEReal_ne_bot _ _), le_top]
    have huStar_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ U) hsub
    have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ U) hsub hu_top
    rw [innerₗ_apply_apply, inner_neg_right, inner_add_right, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, inner_sub_left,
      real_inner_self_eq_norm_sq] at hineq
    rw [optimalControlReducedObj_def, optimalControlReducedObj_def, trackingCostEReal_def,
      trackingCostEReal_def, trackingCost_def, trackingCost_def,
      ← EReal.coe_toReal ((controlRegFunctional_ne_top_iff α).2 huStar_top)
        (controlRegFunctional_ne_bot (hθ_prop.ne_bot uStar)),
      ← EReal.coe_toReal ((controlRegFunctional_ne_top_iff α).2 hu_top)
        (controlRegFunctional_ne_bot (hθ_prop.ne_bot u)),
      toReal_controlRegFunctional (hθ_prop.ne_bot uStar) huStar_top,
      toReal_controlRegFunctional (hθ_prop.ne_bot u) hu_top, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have hα_sq : 0 ≤ (α / 2) * ‖u - uStar‖ ^ 2 :=
      mul_nonneg (div_nonneg hα zero_le_two) (sq_nonneg _)
    have hS_sq : 0 ≤ (1 / 2 : ℝ) * ‖S (u - uStar)‖ ^ 2 := by positivity
    rw [norm_sub_sq_real] at hα_sq
    rw [show S u - y_d = (S uStar - y_d) + S (u - uStar) by rw [map_sub]; abel, norm_add_sq_real,
      real_inner_comm (S (u - uStar)) (S uStar - y_d)]
    linarith

/-- Existence and uniqueness of the primal-dual saddle point $(u^\star, p^\star)$. -/
theorem existsUnique_isPdSaddlePoint [CompleteSpace U] {α : ℝ} (hα : 0 < α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ) :
    ∃! q : U × Y, IsPdSaddlePoint S y_d α θ q.1 q.2 := by
  obtain ⟨uStar, huStar, huniq⟩ :=
    existsUnique_isMinOn_optimalControlReducedObj S y_d hα hθ_prop hθ_conv hθ_lsc
  refine ⟨(uStar, S uStar - y_d), (isPdSaddlePoint_iff_isMinOn hα.le hθ_prop hθ_conv).2
    ⟨rfl, huStar⟩, fun ⟨u, p⟩ hqp ↦ ?_⟩
  obtain ⟨hp, hu⟩ := (isPdSaddlePoint_iff_isMinOn hα.le hθ_prop hθ_conv).1 hqp
  have heq := huniq u hu; exact Prod.ext heq (hp.trans (by rw [heq]))

end SaddleFunctional

end PrimalDualSaddle

end Papers.arxiv_2307_00296
