module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gokberk Yaylali, Dionysios S. Kalogerias,
   "Stochastic Resource Allocation via Dual Tail Waterfilling", arXiv:2312.01251 (v2),
   https://arxiv.org/abs/2312.01251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01251.Interchangeability
public import PaperLib.Optimization.Convex.SlaterDuality

/-!
# Weak Duality, Convexity, and Slater Strong Duality

This module completes the Section II and introductory Section III duality theory of
Gokberk Yaylali and Dionysios S. Kalogerias, *Stochastic Resource Allocation via Dual Tail
Waterfilling* (`arXiv:2312.01251v2`), building directly on `Papers.«arxiv-2312.01251».Formulation`,
`Papers.«arxiv-2312.01251».OptimalPolicy`, `Papers.«arxiv-2312.01251».Interchangeability`,
`PaperLib.Probability.Decision.ShortfallSensitivity`, and
`PaperLib.Optimization.Convex.SlaterDuality`:

1. **Weak Lagrangian Duality and Marginal Bridges**: global primal-dual inequalities
   `weak_duality_primal_le_dual`, `primalOptimalValueExplicit_le_dualOptimalValue`, and
   `primalOptimalValueCVaR_le_dualOptimalValue`, together with measure-pushforward bridges from the
   joint fading law `μH : Measure (Fin n → ℝ)` to coordinate marginals.
2. **Convexity and Slater Strong Duality (`main.tex:111, 138, 157-158`)**: convexity of both the
   implicit CV@R feasible set (`convex_isPrimalFeasibleCVaR` via
   `ProbabilityTheory.convexOn_rvTailCVaR`) and the explicit auxiliary-threshold problem
   (`convex_explicitPrimalDomain`, `convexOn_explicitConstraints`,
   `convex_isPrimalFeasibleExplicit`),
   Slater equivalence (`hasPrimalSlaterCVaR_iff_hasPrimalSlaterExplicit`), dual domain/function
   convexity (`convex_dualDomain`, `convexOn_dualFunction`), dual multiplier attainment
   (`exists_dual_attainment_of_slater`), and zero duality gap
   `primalOptimalValueCVaR_eq_dualOptimalValue_of_slater` ($P^* = D^*$).

## Main declarations

* `Papers.«arxiv-2312.01251».weak_duality_primal_le_dual`,
  `Papers.«arxiv-2312.01251».primalOptimalValueExplicit_le_dualOptimalValue`,
  `Papers.«arxiv-2312.01251».primalOptimalValueCVaR_le_dualOptimalValue`: weak duality.
* `Papers.«arxiv-2312.01251».integral_coord_eq_integral_map`,
  `Papers.«arxiv-2312.01251».cvarRewardAux_coord_eq_map`,
  `Papers.«arxiv-2312.01251».cvarCost_coord_eq_map`,
  `Papers.«arxiv-2312.01251».map_eval_pi_fading`: coordinate marginal pushforward bridges.
* `Papers.«arxiv-2312.01251».convex_isPrimalFeasibleCVaR`,
  `Papers.«arxiv-2312.01251».convex_isPrimalFeasibleExplicit`,
  `Papers.«arxiv-2312.01251».convex_dualDomain`,
  `Papers.«arxiv-2312.01251».convexOn_dualFunction`,
  `Papers.«arxiv-2312.01251».HasPrimalSlaterCVaR`,
  `Papers.«arxiv-2312.01251».HasPrimalSlaterExplicit`,
  `Papers.«arxiv-2312.01251».exists_dual_attainment_of_slater`,
  `Papers.«arxiv-2312.01251».primalOptimalValueCVaR_eq_dualOptimalValue_of_slater`: convexity and
  Slater strong duality.

## Source correspondence

* Weak duality & convexity of `\eqref{eqn:prob_formulation_cvar}` and
  `\eqref{eqn:prob_formulation_cvar_explicit}` (`main.tex:111, 138`):
  `convex_isPrimalFeasibleCVaR`, `convex_explicitPrimalDomain`, `convexOn_explicitConstraints`,
  `convex_isPrimalFeasibleExplicit`, `weak_duality_primal_le_dual`.
* Slater's condition and strong duality $P^* = D^*$ (`main.tex:138, 157-158`):
  `HasPrimalSlaterCVaR`, `HasPrimalSlaterExplicit`,
  `hasPrimalSlaterCVaR_iff_hasPrimalSlaterExplicit`, `exists_dual_attainment_of_slater_explicit`,
  `primalOptimalValueExplicit_eq_dualOptimalValue_of_slater`, `exists_dual_attainment_of_slater`,
  `primalOptimalValueCVaR_eq_dualOptimalValue_of_slater`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_01251

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Weak Lagrangian Duality and Marginal Bridges -/

section WeakDualityAndMarginals

variable {n : ℕ}

/-- Pointwise weak duality with respect to the dual function: for any primal-feasible
$(x, p, t)$ and $(\lambda, \mu) \in \mathrm{dualDomain}$, $f_0(x) \le q(\lambda, \mu)$. -/
theorem weak_duality_primal_le_dual {μH : Measure (Fin n → ℝ)} {X : Set (Fin n → ℝ)}
    {f0 : (Fin n → ℝ) → ℝ} {σ α : Fin n → ℝ} {P0 : ℝ} {x : Fin n → ℝ}
    {p : (Fin n → ℝ) → (Fin n → ℝ)} {t : Fin n → ℝ}
    (hfeas : IsPrimalFeasibleExplicit μH X σ α P0 x p t)
    {lam : Fin n → ℝ} {μ : ℝ} (hdom : (lam, μ) ∈ dualDomain μH X f0 σ α P0) :
    f0 x ≤ dualFunction μH X f0 σ α P0 lam μ := by
  have hlag := primal_le_lagrangian (f0 := f0) hfeas hdom.1 hdom.2.1
  refine hlag.trans ?_
  rw [dualFunction_apply]
  exact le_csSup hdom.2.2 ⟨x, p, t, hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, rfl⟩

/-- **Weak Lagrangian duality ($P^*_{\mathrm{explicit}} \le D^*$)**: whenever the explicit primal
feasible set and `dualDomain` are both nonempty, the explicit primal optimal value is at most
the dual optimal value. -/
theorem primalOptimalValueExplicit_le_dualOptimalValue {μH : Measure (Fin n → ℝ)}
    {X : Set (Fin n → ℝ)} {f0 : (Fin n → ℝ) → ℝ} {σ α : Fin n → ℝ} {P0 : ℝ}
    (hprimal_ne : ∃ x p t, IsPrimalFeasibleExplicit μH X σ α P0 x p t)
    (hdual_ne : (dualDomain μH X f0 σ α P0).Nonempty) :
    primalOptimalValueExplicit μH X f0 σ α P0 ≤ dualOptimalValue μH X f0 σ α P0 := by
  have himg_ne : {v : ℝ | ∃ x p t,
      IsPrimalFeasibleExplicit μH X σ α P0 x p t ∧ v = f0 x}.Nonempty :=
    let ⟨x, p, t, h⟩ := hprimal_ne
    ⟨f0 x, x, p, t, h, rfl⟩
  have hdual_set_ne : {v : ℝ | ∃ Λ ∈ dualDomain μH X f0 σ α P0,
      v = dualFunction μH X f0 σ α P0 Λ.1 Λ.2}.Nonempty :=
    let ⟨Λ, hΛ⟩ := hdual_ne
    ⟨dualFunction μH X f0 σ α P0 Λ.1 Λ.2, Λ, hΛ, rfl⟩
  rw [primalOptimalValueExplicit_apply, dualOptimalValue_apply]
  refine le_csInf hdual_set_ne ?_
  rintro _ ⟨⟨lam, μ⟩, hdom, rfl⟩
  refine csSup_le himg_ne ?_
  rintro _ ⟨x, p, t, hfeas, rfl⟩
  exact weak_duality_primal_le_dual hfeas hdom

/-- **Weak Lagrangian duality ($P^*_{\mathrm{CV@R}} \le D^*$)**: when `μH` is a probability
measure, $\alpha_i \in (0, 1)$, and both the CV@R feasible set and `dualDomain` are nonempty,
$P^* \le D^*$. -/
theorem primalOptimalValueCVaR_le_dualOptimalValue (μH : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μH] {X : Set (Fin n → ℝ)} {f0 : (Fin n → ℝ) → ℝ} {σ α : Fin n → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioo (0 : ℝ) 1) {P0 : ℝ}
    (hprimal_ne : ∃ x p, IsPrimalFeasibleCVaR μH X σ α P0 x p)
    (hdual_ne : (dualDomain μH X f0 σ α P0).Nonempty) :
    primalOptimalValueCVaR μH X f0 σ α P0 ≤ dualOptimalValue μH X f0 σ α P0 := by
  rw [primalOptimalValueCVaR_eq_primalOptimalValueExplicit μH X f0 σ hα P0]
  obtain ⟨x, p, hx⟩ := hprimal_ne
  obtain ⟨t, ht⟩ :=
    (isPrimalFeasibleCVaR_iff_exists_isPrimalFeasibleExplicit μH X σ hα P0 x p).1 hx
  exact primalOptimalValueExplicit_le_dualOptimalValue ⟨x, p, t, ht⟩ hdual_ne

/-- Marginal integral bridge from a joint fading law `μH : Measure (Fin n → ℝ)` to the $i$-th
coordinate pushforward `μH.map (fun h ↦ h i)`. -/
theorem integral_coord_eq_integral_map (μH : Measure (Fin n → ℝ)) (i : Fin n) {φ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ (μH.map (fun h : Fin n → ℝ ↦ h i))) :
    ∫ h, φ (h i) ∂μH = ∫ u, φ u ∂(μH.map (fun h : Fin n → ℝ ↦ h i)) :=
  (integral_map (measurable_pi_apply i).aemeasurable hφ).symm

/-- Marginal CV@R auxiliary bridge for coordinate functions $h \mapsto \varphi(h_i)$. -/
theorem cvarRewardAux_coord_eq_map (μH : Measure (Fin n → ℝ)) (i : Fin n) (α : ℝ) {φ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ (μH.map (fun h : Fin n → ℝ ↦ h i))) (t : ℝ) :
    cvarRewardAux μH α (fun h ↦ φ (h i)) t =
      cvarRewardAux (μH.map (fun h : Fin n → ℝ ↦ h i)) α φ t := by
  rw [cvarRewardAux_apply, cvarRewardAux_apply]
  have hmax : AEStronglyMeasurable (fun u : ℝ ↦ max (t - φ u) 0)
      (μH.map (fun h : Fin n → ℝ ↦ h i)) :=
    (aestronglyMeasurable_const.sub hφ).sup aestronglyMeasurable_const
  rw [integral_coord_eq_integral_map μH i hmax]

/-- Marginal upper-tail CV@R bridge for coordinate functions $h \mapsto \varphi(h_i)$. -/
theorem cvarCost_coord_eq_map (μH : Measure (Fin n → ℝ)) (i : Fin n) (α : ℝ) {φ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ (μH.map (fun h : Fin n → ℝ ↦ h i))) :
    cvarCost μH α (fun h ↦ φ (h i)) =
      cvarCost (μH.map (fun h : Fin n → ℝ ↦ h i)) α φ := by
  have hrange : Set.range (cvarCostAux μH α (fun h ↦ φ (h i))) =
      Set.range (cvarCostAux (μH.map (fun h : Fin n → ℝ ↦ h i)) α φ) := by
    have hmax : ∀ t : ℝ, AEStronglyMeasurable (fun u : ℝ ↦ max (φ u - t) 0)
        (μH.map (fun h : Fin n → ℝ ↦ h i)) := fun t ↦
      (hφ.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
    ext y
    simp only [Set.mem_range, cvarCostAux_apply]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, by rw [integral_coord_eq_integral_map μH i (hmax t)]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, by rw [← integral_coord_eq_integral_map μH i (hmax t)]⟩
  rw [cvarCost_apply, cvarCost_apply, hrange]

/-- Coordinate marginal of the product fading measure `Measure.pi μFading` recovers `μFading i`. -/
theorem map_eval_pi_fading (μFading : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μFading i)] (i : Fin n) :
    (Measure.pi μFading).map (fun h : Fin n → ℝ ↦ h i) = μFading i :=
  (measurePreserving_eval μFading i).map_eq

end WeakDualityAndMarginals

/-! ### 2. Convexity and Slater Strong Duality (`main.tex:111, 138, 157-158`) -/

section ConvexityAndSlater

variable {n : ℕ}

private lemma integrable_instRate_convex_comb {μH : Measure (Fin n → ℝ)} {σ : ℝ}
    {p₁ p₂ : (Fin n → ℝ) → ℝ} (hp₁_nn : ∀ h, 0 ≤ p₁ h) (hp₂_nn : ∀ h, 0 ≤ p₂ h)
    (hp₁_int : Integrable p₁ μH) (hp₂_int : Integrable p₂ μH) (i : Fin n)
    (hr₁_int : Integrable (fun h ↦ instRate σ (h i) (p₁ h)) μH)
    (hr₂_int : Integrable (fun h ↦ instRate σ (h i) (p₂ h)) μH)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Integrable (fun h ↦ instRate σ (h i) (a * p₁ h + b * p₂ h)) μH := by
  have hcomb_int : Integrable (fun h ↦ a * p₁ h + b * p₂ h) μH :=
    (hp₁_int.const_mul a).add (hp₂_int.const_mul b)
  have hphi_meas : Measurable (fun u : ℝ × ℝ ↦ instRate σ u.1 u.2) := by
    simp_rw [instRate_apply]
    fun_prop
  have hpair_meas : AEMeasurable (fun h : Fin n → ℝ ↦ (h i, a * p₁ h + b * p₂ h)) μH :=
    (measurable_pi_apply i).aemeasurable.prodMk hcomb_int.aemeasurable
  have haesm : AEStronglyMeasurable
      (fun h : Fin n → ℝ ↦ instRate σ (h i) (a * p₁ h + b * p₂ h)) μH :=
    (hphi_meas.comp_aemeasurable hpair_meas).aestronglyMeasurable
  refine (hr₁_int.add hr₂_int).mono haesm (ae_of_all _ fun h ↦ ?_)
  have hnn : 0 ≤ instRate σ (h i) (a * p₁ h + b * p₂ h) :=
    instRate_nonneg σ (h i) (add_nonneg (mul_nonneg ha (hp₁_nn h)) (mul_nonneg hb (hp₂_nn h)))
  have hle : instRate σ (h i) (a * p₁ h + b * p₂ h) ≤
      instRate σ (h i) (p₁ h) + instRate σ (h i) (p₂ h) :=
    instRate_convex_comb_le_add σ (h i) (hp₁_nn h) (hp₂_nn h) ha hb hab
  have h1_nn : 0 ≤ instRate σ (h i) (p₁ h) := instRate_nonneg σ (h i) (hp₁_nn h)
  have h2_nn : 0 ≤ instRate σ (h i) (p₂ h) := instRate_nonneg σ (h i) (hp₂_nn h)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn,
    abs_of_nonneg (add_nonneg h1_nn h2_nn)]
  exact hle

/-- Underlying domain of pairs $(x, p)$ with $x \in \mathcal{X}$, $p \succeq 0$, and integrable
$p_i$ and $r_i(p_i, h_i)$. -/
def cvarPrimalDomain (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (σ : Fin n → ℝ) : Set ((Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ))) :=
  {z | z.1 ∈ X ∧ (∀ h i, 0 ≤ z.2 h i) ∧
    (∀ i, Integrable (fun h ↦ z.2 h i) μH) ∧
    (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (z.2 h i)) μH)}

@[simp, grind =]
lemma mem_cvarPrimalDomain_iff {μH : Measure (Fin n → ℝ)} {X : Set (Fin n → ℝ)}
    {σ : Fin n → ℝ} {z : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ))} :
    z ∈ cvarPrimalDomain μH X σ ↔
      z.1 ∈ X ∧ (∀ h i, 0 ≤ z.2 h i) ∧
      (∀ i, Integrable (fun h ↦ z.2 h i) μH) ∧
      (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (z.2 h i)) μH) := Iff.rfl

/-- Convexity of `cvarPrimalDomain` when `X` is convex. -/
theorem convex_cvarPrimalDomain (μH : Measure (Fin n → ℝ)) {X : Set (Fin n → ℝ)}
    (hX : Convex ℝ X) (σ : Fin n → ℝ) :
    Convex ℝ (cvarPrimalDomain μH X σ) := by
  rintro ⟨x₁, p₁⟩ ⟨hx₁, hp₁_nn, hp₁_int, hr₁_int⟩
    ⟨x₂, p₂⟩ ⟨hx₂, hp₂_nn, hp₂_int, hr₂_int⟩ a b ha hb hab
  refine ⟨hX hx₁ hx₂ ha hb hab, fun h i ↦ add_nonneg (mul_nonneg ha (hp₁_nn h i))
    (mul_nonneg hb (hp₂_nn h i)), fun i ↦ ((hp₁_int i).const_mul a).add
      ((hp₂_int i).const_mul b), fun i ↦ ?_⟩
  exact integrable_instRate_convex_comb (fun h ↦ hp₁_nn h i) (fun h ↦ hp₂_nn h i)
    (hp₁_int i) (hp₂_int i) i (hr₁_int i) (hr₂_int i) ha hb hab

/-- **Convexity of upper-tail CV@R cost of negated instantaneous rates (`main.tex:111, 138`)**,
proved directly from `ProbabilityTheory.convexOn_rvTailCVaR` (`ShortfallSensitivity.lean`). -/
theorem convexOn_cvarCost_neg_instRate (μH : Measure (Fin n → ℝ)) [IsProbabilityMeasure μH]
    {X : Set (Fin n → ℝ)} (hX : Convex ℝ X) (σ : Fin n → ℝ) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (i : Fin n) :
    ConvexOn ℝ (cvarPrimalDomain μH X σ)
      (fun z : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) ↦
        cvarCost μH α (fun h ↦ -instRate (σ i) (h i) (z.2 h i))) := by
  let J : ((Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ))) → (Fin n → ℝ) → ℝ :=
    fun z h ↦ -instRate (σ i) (h i) (z.2 h i)
  have hconv_J : ConvexOn ℝ (cvarPrimalDomain μH X σ)
      (fun z ↦ rvTailCVaR μH α (J z)) := by
    refine convexOn_rvTailCVaR (convex_cvarPrimalDomain μH hX σ) hα ?_ ?_
    · rintro ⟨x, p⟩ hz
      exact (hz.2.2.2 i).neg
    · intro h
      refine ⟨convex_cvarPrimalDomain μH hX σ, ?_⟩
      rintro ⟨x₁, p₁⟩ hp₁ ⟨x₂, p₂⟩ hp₂ a b ha hb hab
      have hconc := (concaveOn_instRate (σ i) (h i)).2 (hp₁.2.1 h i) (hp₂.2.1 h i) ha hb hab
      simp only [J, smul_eq_mul, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply]
        at hconc ⊢
      linarith
  have heq : Set.EqOn
      (fun z : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) ↦
        rvTailCVaR μH α (J z))
      (fun z : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) ↦
        cvarCost μH α (fun h ↦ -instRate (σ i) (h i) (z.2 h i)))
      (cvarPrimalDomain μH X σ) := by
    intro z hz
    exact (cvarCost_eq_rvTailCVaR (hz.2.2.2 i).neg hα).symm
  exact hconv_J.congr heq

/-- **Convexity of the implicit CV@R feasible set (`\label{eqn:prob_formulation_cvar}`)**:
when `μH` is a probability measure, `X` is convex, and $\alpha_i \in (0, 1]$, the feasible
set $\{(x, p) \mid \mathrm{IsPrimalFeasibleCVaR}\, \mu_H\, \mathcal{X}\, \sigma\, \alpha\, P_0\,
x\, p\}$ is convex. -/
theorem convex_isPrimalFeasibleCVaR (μH : Measure (Fin n → ℝ)) [IsProbabilityMeasure μH]
    {X : Set (Fin n → ℝ)} (hX : Convex ℝ X) (σ : Fin n → ℝ) {α : Fin n → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioc (0 : ℝ) 1) (P0 : ℝ) :
    Convex ℝ {z : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) |
      IsPrimalFeasibleCVaR μH X σ α P0 z.1 z.2} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have hz₁_dom : z₁ ∈ cvarPrimalDomain μH X σ := ⟨hz₁.1, hz₁.2.1, hz₁.2.2.1, hz₁.2.2.2.1⟩
  have hz₂_dom : z₂ ∈ cvarPrimalDomain μH X σ := ⟨hz₂.1, hz₂.2.1, hz₂.2.2.1, hz₂.2.2.2.1⟩
  have hz_dom := convex_cvarPrimalDomain μH hX σ hz₁_dom hz₂_dom ha hb hab
  refine ⟨hz_dom.1, hz_dom.2.1, hz_dom.2.2.1, hz_dom.2.2.2, fun i ↦ ?_, ?_⟩
  · have hconv := (convexOn_cvarCost_neg_instRate μH hX σ (hα i) i).2
      hz₁_dom hz₂_dom ha hb hab
    simp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, Pi.smul_apply] at hconv ⊢
    have h1 := hz₁.2.2.2.2.1 i
    have h2 := hz₂.2.2.2.2.1 i
    nlinarith
  · rw [l1Norm_expectation_eq_sum_integral_of_nonneg μH hz_dom.2.1]
    have h1 : ∑ i : Fin n, |∫ h, z₁.2 h i ∂μH| ≤ P0 := hz₁.2.2.2.2.2
    have h2 : ∑ i : Fin n, |∫ h, z₂.2 h i ∂μH| ≤ P0 := hz₂.2.2.2.2.2
    rw [l1Norm_expectation_eq_sum_integral_of_nonneg μH hz₁.2.1] at h1
    rw [l1Norm_expectation_eq_sum_integral_of_nonneg μH hz₂.2.1] at h2
    have hsum : ∑ i : Fin n, ∫ h, (a • z₁ + b • z₂).2 h i ∂μH =
        a * (∑ i : Fin n, ∫ h, z₁.2 h i ∂μH) + b * (∑ i : Fin n, ∫ h, z₂.2 h i ∂μH) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add ((hz₁.2.2.1 i).const_mul a) ((hz₂.2.2.1 i).const_mul b),
        integral_const_mul, integral_const_mul]
    rw [hsum]
    have hP : a * P0 + b * P0 = P0 := by rw [← add_mul, hab, one_mul]
    nlinarith

/-- Underlying primal domain of explicit triples $(x, p, t)$ with $x \in \mathcal{X}$,
$p \succeq 0$, and integrable $p_i$ and $r_i(p_i, h_i)$. -/
def explicitPrimalDomain (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (σ : Fin n → ℝ) :
    Set ((Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) × (Fin n → ℝ)) :=
  {z | z.1 ∈ X ∧ (∀ h i, 0 ≤ z.2.1 h i) ∧
    (∀ i, Integrable (fun h ↦ z.2.1 h i) μH) ∧
    (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (z.2.1 h i)) μH)}

@[simp, grind =]
lemma mem_explicitPrimalDomain_iff {μH : Measure (Fin n → ℝ)} {X : Set (Fin n → ℝ)}
    {σ : Fin n → ℝ} {z : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) × (Fin n → ℝ)} :
    z ∈ explicitPrimalDomain μH X σ ↔
      z.1 ∈ X ∧ (∀ h i, 0 ≤ z.2.1 h i) ∧
      (∀ i, Integrable (fun h ↦ z.2.1 h i) μH) ∧
      (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (z.2.1 h i)) μH) := Iff.rfl

/-- Convexity of `explicitPrimalDomain` when `X` is convex. -/
theorem convex_explicitPrimalDomain (μH : Measure (Fin n → ℝ)) {X : Set (Fin n → ℝ)}
    (hX : Convex ℝ X) (σ : Fin n → ℝ) :
    Convex ℝ (explicitPrimalDomain μH X σ) := by
  rintro ⟨x₁, p₁, t₁⟩ ⟨hx₁, hp₁_nn, hp₁_int, hr₁_int⟩
    ⟨x₂, p₂, t₂⟩ ⟨hx₂, hp₂_nn, hp₂_int, hr₂_int⟩ a b ha hb hab
  refine ⟨hX hx₁ hx₂ ha hb hab, fun h i ↦ add_nonneg (mul_nonneg ha (hp₁_nn h i))
    (mul_nonneg hb (hp₂_nn h i)), fun i ↦ ((hp₁_int i).const_mul a).add
      ((hp₂_int i).const_mul b), fun i ↦ ?_⟩
  exact integrable_instRate_convex_comb (fun h ↦ hp₁_nn h i) (fun h ↦ hp₂_nn h i)
    (hp₁_int i) (hp₂_int i) i (hr₁_int i) (hr₂_int i) ha hb hab

/-- Inequality constraint family $g : (\mathrm{Fin}\, n \oplus \mathrm{Unit}) \to E \to \mathbb{R}$
for the explicit problem `\eqref{eqn:prob_formulation_cvar_explicit}`:
`Sum.inl i` encodes $x_i - \mathrm{cvarRewardAux}(\mu_H, \alpha_i, r_i, t_i) \le 0$, and
`Sum.inr u` encodes $\sum_i |\mathbb{E}[p_i]| - P_0 \le 0$. -/
noncomputable def explicitConstraints (μH : Measure (Fin n → ℝ)) (σ α : Fin n → ℝ) (P0 : ℝ) :
    (Fin n ⊕ Unit) → ((Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) × (Fin n → ℝ)) → ℝ
  | Sum.inl i => fun z ↦
      z.1 i - cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (z.2.1 h i)) (z.2.2 i)
  | Sum.inr _ => fun z ↦ (∑ i : Fin n, |∫ h, z.2.1 h i ∂μH|) - P0

@[simp, grind =]
lemma explicitConstraints_inl (μH : Measure (Fin n → ℝ)) (σ α : Fin n → ℝ) (P0 : ℝ)
    (i : Fin n) (z : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) × (Fin n → ℝ)) :
    explicitConstraints μH σ α P0 (Sum.inl i) z =
      z.1 i - cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (z.2.1 h i)) (z.2.2 i) := rfl

@[simp, grind =]
lemma explicitConstraints_inr (μH : Measure (Fin n → ℝ)) (σ α : Fin n → ℝ) (P0 : ℝ)
    (u : Unit) (z : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) × (Fin n → ℝ)) :
    explicitConstraints μH σ α P0 (Sum.inr u) z =
      (∑ i : Fin n, |∫ h, z.2.1 h i ∂μH|) - P0 := rfl

/-- Exact identification of `Optimization.ineqFeasibleSet` of `explicitConstraints` with
`IsPrimalFeasibleExplicit`. -/
theorem ineqFeasibleSet_explicitConstraints_eq (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (σ α : Fin n → ℝ) (P0 : ℝ) :
    TauCeti.ineqFeasibleSet (explicitPrimalDomain μH X σ) (explicitConstraints μH σ α P0) =
      {z : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) × (Fin n → ℝ) |
        IsPrimalFeasibleExplicit μH X σ α P0 z.1 z.2.1 z.2.2} := by
  ext ⟨x, p, t⟩
  simp only [TauCeti.mem_ineqFeasibleSet_iff, mem_explicitPrimalDomain_iff, Set.mem_ofPred_eq,
    isPrimalFeasibleExplicit_iff]
  constructor
  · rintro ⟨⟨hx, hp_nn, hp_int, hr_int⟩, hle⟩
    refine ⟨hx, hp_nn, hp_int, hr_int, fun i ↦ ?_, ?_⟩
    · have hi := hle (Sum.inl i)
      simp only [explicitConstraints_inl] at hi
      linarith
    · have hpow := hle (Sum.inr ())
      simp only [explicitConstraints_inr] at hpow
      linarith
  · rintro ⟨hx, hp_nn, hp_int, hr_int, hrate, hpow⟩
    refine ⟨⟨hx, hp_nn, hp_int, hr_int⟩, fun j ↦ ?_⟩
    rcases j with i | u
    · simp only [explicitConstraints_inl]; linarith [hrate i]
    · simp only [explicitConstraints_inr]; linarith

/-- **Convexity of every explicit inequality constraint** on `explicitPrimalDomain` when `X` is
convex and $\alpha_i > 0$. -/
theorem convexOn_explicitConstraints (μH : Measure (Fin n → ℝ)) [IsFiniteMeasure μH]
    {X : Set (Fin n → ℝ)} (hX : Convex ℝ X) (σ : Fin n → ℝ) {α : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (P0 : ℝ) (j : Fin n ⊕ Unit) :
    ConvexOn ℝ (explicitPrimalDomain μH X σ) (explicitConstraints μH σ α P0 j) := by
  refine ⟨convex_explicitPrimalDomain μH hX σ, ?_⟩
  rintro ⟨x₁, p₁, t₁⟩ hz₁ ⟨x₂, p₂, t₂⟩ hz₂ a b ha hb hab
  rcases j with i | u
  · simp only [explicitConstraints_inl, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, cvarRewardAux_apply]
    have hz_ab := convex_explicitPrimalDomain μH hX σ hz₁ hz₂ ha hb hab
    have hint_ab : Integrable (fun h ↦ max ((a * t₁ i + b * t₂ i) -
        instRate (σ i) (h i) (a * p₁ h i + b * p₂ h i)) 0) μH :=
      ((integrable_const _).sub (hz_ab.2.2.2 i)).sup (integrable_zero _ _ μH)
    have hint₁ : Integrable
        (fun h ↦ max (t₁ i - instRate (σ i) (h i) (p₁ h i)) 0) μH :=
      ((integrable_const _).sub (hz₁.2.2.2 i)).sup (integrable_zero _ _ μH)
    have hint₂ : Integrable
        (fun h ↦ max (t₂ i - instRate (σ i) (h i) (p₂ h i)) 0) μH :=
      ((integrable_const _).sub (hz₂.2.2.2 i)).sup (integrable_zero _ _ μH)
    have hpt : ∀ h : Fin n → ℝ,
        max ((a * t₁ i + b * t₂ i) - instRate (σ i) (h i) (a * p₁ h i + b * p₂ h i)) 0 ≤
          a * max (t₁ i - instRate (σ i) (h i) (p₁ h i)) 0 +
            b * max (t₂ i - instRate (σ i) (h i) (p₂ h i)) 0 := fun h ↦ by
      have hconc := (concaveOn_instRate (σ i) (h i)).2 (hz₁.2.1 h i) (hz₂.2.1 h i) ha hb hab
      simp only [smul_eq_mul] at hconc
      refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
        (mul_nonneg hb (le_max_right _ _)))
      have h1 : a * (t₁ i - instRate (σ i) (h i) (p₁ h i)) ≤
          a * max (t₁ i - instRate (σ i) (h i) (p₁ h i)) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) ha
      have h2 : b * (t₂ i - instRate (σ i) (h i) (p₂ h i)) ≤
          b * max (t₂ i - instRate (σ i) (h i) (p₂ h i)) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hb
      linarith
    have hint_le := integral_mono hint_ab ((hint₁.const_mul a).add (hint₂.const_mul b)) hpt
    have hint_rhs :
        (∫ h, ((fun h ↦ a * max (t₁ i - instRate (σ i) (h i) (p₁ h i)) 0) +
          (fun h ↦ b * max (t₂ i - instRate (σ i) (h i) (p₂ h i)) 0)) h ∂μH) =
          a * (∫ h, max (t₁ i - instRate (σ i) (h i) (p₁ h i)) 0 ∂μH) +
            b * (∫ h, max (t₂ i - instRate (σ i) (h i) (p₂ h i)) 0 ∂μH) := by
      dsimp only [Pi.add_apply]
      rw [integral_add (hint₁.const_mul a) (hint₂.const_mul b), integral_const_mul,
        integral_const_mul]
    have hint_le' := hint_le.trans_eq hint_rhs
    have hscaled := mul_le_mul_of_nonneg_left hint_le' (inv_nonneg.mpr (hα i).le)
    linarith
  · simp only [explicitConstraints_inr, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ i : Fin n, |∫ h, (a * p₁ h i + b * p₂ h i) ∂μH| ≤
        a * (∑ i : Fin n, |∫ h, p₁ h i ∂μH|) + b * (∑ i : Fin n, |∫ h, p₂ h i ∂μH|) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [integral_add ((hz₁.2.2.1 i).const_mul a) ((hz₂.2.2.1 i).const_mul b),
        integral_const_mul, integral_const_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hP : a * P0 + b * P0 = P0 := by rw [← add_mul, hab, one_mul]
    linarith

/-- **Convexity of the explicit auxiliary-threshold feasible set
(`\label{eqn:prob_formulation_cvar_explicit}`)**: when `μH` is a finite measure, `X` is convex,
and $\alpha_i > 0$, $\{(x, p, t) \mid \mathrm{IsPrimalFeasibleExplicit}\, \mu_H\, \mathcal{X}\,
\sigma\, \alpha\, P_0\, x\, p\, t\}$ is convex. -/
theorem convex_isPrimalFeasibleExplicit (μH : Measure (Fin n → ℝ)) [IsFiniteMeasure μH]
    {X : Set (Fin n → ℝ)} (hX : Convex ℝ X) (σ : Fin n → ℝ) {α : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (P0 : ℝ) :
    Convex ℝ {z : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) × (Fin n → ℝ) |
      IsPrimalFeasibleExplicit μH X σ α P0 z.1 z.2.1 z.2.2} := by
  rw [← ineqFeasibleSet_explicitConstraints_eq]
  exact TauCeti.convex_ineqFeasibleSet (convex_explicitPrimalDomain μH hX σ)
    (convexOn_explicitConstraints μH hX σ hα P0)

private def toSumMul (lam : Fin n → ℝ) (μ : ℝ) : (Fin n ⊕ Unit) → ℝ :=
  Sum.elim lam (fun _ ↦ μ)

private def ofSumMul (Λ : (Fin n ⊕ Unit) → ℝ) : (Fin n → ℝ) × ℝ :=
  (fun i ↦ Λ (Sum.inl i), Λ (Sum.inr ()))

private lemma toSumMul_ofSumMul (Λ : (Fin n ⊕ Unit) → ℝ) :
    toSumMul (ofSumMul Λ).1 (ofSumMul Λ).2 = Λ := by
  funext j
  rcases j with i | ⟨⟩ <;> rfl

private lemma concaveIneqLagrangian_explicit_eq (μH : Measure (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ)
    (z : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) × (Fin n → ℝ))
    (lam : Fin n → ℝ) (μ : ℝ) :
    Optimization.concaveIneqLagrangian (fun w ↦ f0 w.1)
        (explicitConstraints μH σ α P0) z (toSumMul lam μ) =
      lagrangian μH f0 σ α P0 z.1 z.2.1 z.2.2 lam μ := by
  rw [Optimization.concaveIneqLagrangian_apply, lagrangian_apply, Fintype.sum_sum_type]
  have hunit : (∑ u : Unit, toSumMul lam μ (Sum.inr u) *
      explicitConstraints μH σ α P0 (Sum.inr u) z) =
      μ * ((∑ i : Fin n, |∫ h, z.2.1 h i ∂μH|) - P0) := by
    simp [toSumMul, explicitConstraints_inr]
  rw [hunit]
  simp only [toSumMul, Sum.elim_inl, explicitConstraints_inl]
  have hneg : -(∑ i : Fin n, lam i *
      (z.1 i - cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (z.2.1 h i)) (z.2.2 i))) =
      ∑ i : Fin n, lam i *
        (cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (z.2.1 h i)) (z.2.2 i) -
          z.1 i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma mem_dualDomain_iff_mem_concaveIneqDualDomain (μH : Measure (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ)
    (lam : Fin n → ℝ) (μ : ℝ) :
    (lam, μ) ∈ dualDomain μH X f0 σ α P0 ↔
      toSumMul lam μ ∈ Optimization.concaveIneqDualDomain (explicitPrimalDomain μH X σ)
        (fun w ↦ f0 w.1) (explicitConstraints μH σ α P0) := by
  rw [mem_dualDomain_iff, Optimization.mem_concaveIneqDualDomain_iff]
  dsimp only
  have hnn : ((∀ i, 0 ≤ lam i) ∧ 0 ≤ μ) ↔ ∀ j : Fin n ⊕ Unit, 0 ≤ toSumMul lam μ j := by
    constructor
    · rintro ⟨h1, h2⟩ (i | ⟨⟩)
      · exact h1 i
      · exact h2
    · intro h
      exact ⟨fun i ↦ h (Sum.inl i), h (Sum.inr ())⟩
  have hset : {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
      x ∈ X ∧ (∀ h i, 0 ≤ p h i) ∧ (∀ i, Integrable (fun h ↦ p h i) μH) ∧
      (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
      v = lagrangian μH f0 σ α P0 x p t lam μ} =
      (fun w ↦ Optimization.concaveIneqLagrangian (fun z ↦ f0 z.1)
        (explicitConstraints μH σ α P0) w (toSumMul lam μ)) ''
        explicitPrimalDomain μH X σ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, mem_explicitPrimalDomain_iff,
      concaveIneqLagrangian_explicit_eq]
    constructor
    · rintro ⟨x, p, t, hx, hp_nn, hp_int, hr_int, rfl⟩
      exact ⟨(x, p, t), ⟨hx, hp_nn, hp_int, hr_int⟩, rfl⟩
    · rintro ⟨⟨x, p, t⟩, ⟨hx, hp_nn, hp_int, hr_int⟩, rfl⟩
      exact ⟨x, p, t, hx, hp_nn, hp_int, hr_int, rfl⟩
  rw [hset, ← and_assoc]
  exact and_congr hnn Iff.rfl

private lemma concaveIneqDualFun_explicit_eq (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) (lam : Fin n → ℝ) (μ : ℝ) :
    Optimization.concaveIneqDualFun (explicitPrimalDomain μH X σ) (fun w ↦ f0 w.1)
        (explicitConstraints μH σ α P0) (toSumMul lam μ) =
      dualFunction μH X f0 σ α P0 lam μ := by
  rw [Optimization.concaveIneqDualFun_apply, dualFunction_apply]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_explicitPrimalDomain_iff,
    concaveIneqLagrangian_explicit_eq]
  constructor
  · rintro ⟨⟨x, p, t⟩, ⟨hx, hp_nn, hp_int, hr_int⟩, rfl⟩
    exact ⟨x, p, t, hx, hp_nn, hp_int, hr_int, rfl⟩
  · rintro ⟨x, p, t, hx, hp_nn, hp_int, hr_int, rfl⟩
    exact ⟨(x, p, t), ⟨hx, hp_nn, hp_int, hr_int⟩, rfl⟩

private lemma concaveIneqPrimalVal_explicit_eq (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) :
    Optimization.concaveIneqPrimalVal (explicitPrimalDomain μH X σ) (fun w ↦ f0 w.1)
        (explicitConstraints μH σ α P0) =
      primalOptimalValueExplicit μH X f0 σ α P0 := by
  rw [Optimization.concaveIneqPrimalVal_apply, primalOptimalValueExplicit_apply,
    ineqFeasibleSet_explicitConstraints_eq]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x, p, t⟩, hfeas, rfl⟩
    exact ⟨x, p, t, hfeas, rfl⟩
  · rintro ⟨x, p, t, hfeas, rfl⟩
    exact ⟨(x, p, t), hfeas, rfl⟩

private lemma concaveIneqDualVal_explicit_eq (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) :
    Optimization.concaveIneqDualVal (explicitPrimalDomain μH X σ) (fun w ↦ f0 w.1)
        (explicitConstraints μH σ α P0) =
      dualOptimalValue μH X f0 σ α P0 := by
  rw [Optimization.concaveIneqDualVal_apply, dualOptimalValue_apply]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Λ, hdom, rfl⟩
    refine ⟨ofSumMul Λ, (mem_dualDomain_iff_mem_concaveIneqDualDomain _ _ _ _ _ _ _ _).mpr ?_,
      ?_⟩
    · rw [show toSumMul (fun i ↦ Λ (Sum.inl i)) (Λ (Sum.inr ())) = Λ from toSumMul_ofSumMul Λ]
      exact hdom
    · rw [← concaveIneqDualFun_explicit_eq, toSumMul_ofSumMul]
  · rintro ⟨⟨lam, μ⟩, hdom, rfl⟩
    exact ⟨toSumMul lam μ,
      (mem_dualDomain_iff_mem_concaveIneqDualDomain _ _ _ _ _ _ _ _).mp hdom,
      concaveIneqDualFun_explicit_eq _ _ _ _ _ _ _ _⟩

/-- Convexity of the effective dual domain `dualDomain` (`main.tex:382`). -/
theorem convex_dualDomain (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) :
    Convex ℝ (dualDomain μH X f0 σ α P0) := by
  intro ⟨lam₁, μ₁⟩ h₁ ⟨lam₂, μ₂⟩ h₂ a b ha hb hab
  have h1 := (mem_dualDomain_iff_mem_concaveIneqDualDomain μH X f0 σ α P0 lam₁ μ₁).mp h₁
  have h2 := (mem_dualDomain_iff_mem_concaveIneqDualDomain μH X f0 σ α P0 lam₂ μ₂).mp h₂
  have hcomb := Optimization.convex_concaveIneqDualDomain (explicitPrimalDomain μH X σ)
    (fun w ↦ f0 w.1) (explicitConstraints μH σ α P0) h1 h2 ha hb hab
  have heq : a • toSumMul lam₁ μ₁ + b • toSumMul lam₂ μ₂ =
      toSumMul (a • lam₁ + b • lam₂) (a * μ₁ + b * μ₂) := by
    funext j
    rcases j with i | ⟨⟩ <;> simp [toSumMul, smul_eq_mul]
  rw [heq] at hcomb
  exact (mem_dualDomain_iff_mem_concaveIneqDualDomain μH X f0 σ α P0 _ _).mpr hcomb

/-- Convexity of the dual function $q(\lambda, \mu)$ on `dualDomain` (`main.tex:382`). -/
theorem convexOn_dualFunction (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (f0 : (Fin n → ℝ) → ℝ) (σ α : Fin n → ℝ) (P0 : ℝ) :
    ConvexOn ℝ (dualDomain μH X f0 σ α P0)
      (fun Λ : (Fin n → ℝ) × ℝ ↦ dualFunction μH X f0 σ α P0 Λ.1 Λ.2) := by
  refine ⟨convex_dualDomain μH X f0 σ α P0, ?_⟩
  rintro ⟨lam₁, μ₁⟩ h₁ ⟨lam₂, μ₂⟩ h₂ a b ha hb hab
  have h1 := (mem_dualDomain_iff_mem_concaveIneqDualDomain μH X f0 σ α P0 lam₁ μ₁).mp h₁
  have h2 := (mem_dualDomain_iff_mem_concaveIneqDualDomain μH X f0 σ α P0 lam₂ μ₂).mp h₂
  have hconv := (Optimization.convexOn_concaveIneqDualFun (explicitPrimalDomain μH X σ)
    (fun w ↦ f0 w.1) (explicitConstraints μH σ α P0)).2 h1 h2 ha hb hab
  have heq : a • toSumMul lam₁ μ₁ + b • toSumMul lam₂ μ₂ =
      toSumMul (a • lam₁ + b • lam₂) (a * μ₁ + b * μ₂) := by
    funext j
    rcases j with i | ⟨⟩ <;> simp [toSumMul, smul_eq_mul]
  rw [heq, concaveIneqDualFun_explicit_eq, concaveIneqDualFun_explicit_eq,
    concaveIneqDualFun_explicit_eq] at hconv
  dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hconv ⊢
  exact hconv

/-- **Slater's strict feasibility condition** for the implicit CV@R resource allocation problem
`\eqref{eqn:prob_formulation_cvar}` (`main.tex:138`). -/
def HasPrimalSlaterCVaR (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (σ α : Fin n → ℝ) (P0 : ℝ) : Prop :=
  ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)),
    x ∈ X ∧ (∀ h i, 0 ≤ p h i) ∧ (∀ i, Integrable (fun h ↦ p h i) μH) ∧
    (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
    (∀ i, x i < -cvarCost μH (α i) (fun h ↦ -instRate (σ i) (h i) (p h i))) ∧
    (∑ i : Fin n, |∫ h, p h i ∂μH|) < P0

/-- **Slater's strict feasibility condition** for the explicit auxiliary-threshold problem
`\eqref{eqn:prob_formulation_cvar_explicit}` (`main.tex:138`). -/
def HasPrimalSlaterExplicit (μH : Measure (Fin n → ℝ)) (X : Set (Fin n → ℝ))
    (σ α : Fin n → ℝ) (P0 : ℝ) : Prop :=
  ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
    x ∈ X ∧ (∀ h i, 0 ≤ p h i) ∧ (∀ i, Integrable (fun h ↦ p h i) μH) ∧
    (∀ i, Integrable (fun h ↦ instRate (σ i) (h i) (p h i)) μH) ∧
    (∀ i, x i < cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (p h i)) (t i)) ∧
    (∑ i : Fin n, |∫ h, p h i ∂μH|) < P0

/-- Equivalence between Slater's condition for the implicit CV@R problem and Slater's condition
for the explicit auxiliary-threshold reformulation when $\alpha_i \in (0, 1)$. -/
theorem hasPrimalSlaterCVaR_iff_hasPrimalSlaterExplicit (μH : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μH] (X : Set (Fin n → ℝ)) (σ : Fin n → ℝ) {α : Fin n → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioo (0 : ℝ) 1) (P0 : ℝ) :
    HasPrimalSlaterCVaR μH X σ α P0 ↔ HasPrimalSlaterExplicit μH X σ α P0 := by
  constructor
  · rintro ⟨x, p, hx, hp_nn, hp_int, hr_int, hrate, hpow⟩
    have hex : ∀ i : Fin n, ∃ ti : ℝ,
        cvarRewardAux μH (α i) (fun h ↦ instRate (σ i) (h i) (p h i)) ti =
          -cvarCost μH (α i) (fun h ↦ -instRate (σ i) (h i) (p h i)) := by
      intro i
      have hgreat := isGreatest_range_cvarRewardAux (hr_int i) (hα i)
      rw [cvarReward_eq_neg_cvarCost] at hgreat
      exact hgreat.1
    choose t ht using hex
    refine ⟨x, p, t, hx, hp_nn, hp_int, hr_int, fun i ↦ ?_, hpow⟩
    rw [ht i]
    exact hrate i
  · rintro ⟨x, p, t, hx, hp_nn, hp_int, hr_int, hrate, hpow⟩
    refine ⟨x, p, hx, hp_nn, hp_int, hr_int, fun i ↦ ?_, hpow⟩
    rw [← cvarReward_eq_neg_cvarCost]
    exact (hrate i).trans_le
      (cvarRewardAux_le_cvarReward (hr_int i) ⟨(hα i).1, (hα i).2.le⟩ (t i))

private lemma hasPrimalSlaterExplicit_iff_hasSlaterCondition (μH : Measure (Fin n → ℝ))
    (X : Set (Fin n → ℝ)) (σ α : Fin n → ℝ) (P0 : ℝ) :
    HasPrimalSlaterExplicit μH X σ α P0 ↔
      TauCeti.HasSlaterCondition (explicitPrimalDomain μH X σ)
        (explicitConstraints μH σ α P0) := by
  rw [TauCeti.hasSlaterCondition_iff]
  constructor
  · rintro ⟨x, p, t, hx, hp_nn, hp_int, hr_int, hrate, hpow⟩
    refine ⟨(x, p, t), ⟨hx, hp_nn, hp_int, hr_int⟩, fun j ↦ ?_⟩
    rcases j with i | u
    · simp only [explicitConstraints_inl]; linarith [hrate i]
    · simp only [explicitConstraints_inr]; linarith
  · rintro ⟨⟨x, p, t⟩, ⟨hx, hp_nn, hp_int, hr_int⟩, hlt⟩
    refine ⟨x, p, t, hx, hp_nn, hp_int, hr_int, fun i ↦ ?_, ?_⟩
    · have hi := hlt (Sum.inl i)
      simp only [explicitConstraints_inl] at hi
      linarith
    · have hpow := hlt (Sum.inr ())
      simp only [explicitConstraints_inr] at hpow
      linarith

/-- **Slater Dual Attainment for the Explicit Problem
(`\label{eqn:prob_formulation_cvar_explicit}`)**:
when `μH` is a finite measure, `X` is convex, `f0` is concave on `X`, $\alpha_i > 0$,
Slater's condition `HasPrimalSlaterExplicit` holds, and the explicit primal problem is bounded
above, there exists a dual multiplier $(\bar{\lambda}, \bar{\mu}) \in \mathrm{dualDomain}$
attaining $q(\bar{\lambda}, \bar{\mu}) = P^*_{\mathrm{explicit}}$. -/
theorem exists_dual_attainment_of_slater_explicit (μH : Measure (Fin n → ℝ)) [IsFiniteMeasure μH]
    {X : Set (Fin n → ℝ)} (hX : Convex ℝ X) {f0 : (Fin n → ℝ) → ℝ} (hf0 : ConcaveOn ℝ X f0)
    (σ : Fin n → ℝ) {α : Fin n → ℝ} (hα : ∀ i, 0 < α i) (P0 : ℝ)
    (hsl : HasPrimalSlaterExplicit μH X σ α P0)
    (hbdd : BddAbove {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
      IsPrimalFeasibleExplicit μH X σ α P0 x p t ∧ v = f0 x}) :
    ∃ (lamBar : Fin n → ℝ) (μBar : ℝ),
      (lamBar, μBar) ∈ dualDomain μH X f0 σ α P0 ∧
      (∀ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
        (x, p, t) ∈ explicitPrimalDomain μH X σ →
          lagrangian μH f0 σ α P0 x p t lamBar μBar ≤
            primalOptimalValueExplicit μH X f0 σ α P0) ∧
      dualFunction μH X f0 σ α P0 lamBar μBar =
        primalOptimalValueExplicit μH X f0 σ α P0 ∧
      IsMinOn (fun Λ : (Fin n → ℝ) × ℝ ↦ dualFunction μH X f0 σ α P0 Λ.1 Λ.2)
        (dualDomain μH X f0 σ α P0) (lamBar, μBar) := by
  have hC : Convex ℝ (explicitPrimalDomain μH X σ) := convex_explicitPrimalDomain μH hX σ
  have hf₀_lift : ConcaveOn ℝ (explicitPrimalDomain μH X σ)
      (fun w : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) × (Fin n → ℝ) ↦ f0 w.1) :=
    ⟨hC, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ hf0.2 hz₁.1 hz₂.1 ha hb hab⟩
  have hg : ∀ j : Fin n ⊕ Unit,
      ConvexOn ℝ (explicitPrimalDomain μH X σ) (explicitConstraints μH σ α P0 j) :=
    convexOn_explicitConstraints μH hX σ hα P0
  have hsl' : TauCeti.HasSlaterCondition (explicitPrimalDomain μH X σ)
      (explicitConstraints μH σ α P0) :=
    (hasPrimalSlaterExplicit_iff_hasSlaterCondition μH X σ α P0).mp hsl
  have hbdd' : BddAbove ((fun w : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) × (Fin n → ℝ) ↦
      f0 w.1) '' TauCeti.ineqFeasibleSet (explicitPrimalDomain μH X σ)
        (explicitConstraints μH σ α P0)) := by
    rw [ineqFeasibleSet_explicitConstraints_eq]
    convert hbdd using 1
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, p, t⟩, hfeas, rfl⟩; exact ⟨x, p, t, hfeas, rfl⟩
    · rintro ⟨x, p, t, hfeas, rfl⟩; exact ⟨(x, p, t), hfeas, rfl⟩
  obtain ⟨ΛBar, hdom, hlag, hdual_eq, hmin⟩ :=
    Optimization.exists_concaveIneqDual_attainment_of_hasSlaterCondition hC hf₀_lift hg hsl' hbdd'
  refine ⟨(ofSumMul ΛBar).1, (ofSumMul ΛBar).2, ?_, ?_, ?_, ?_⟩
  · rw [mem_dualDomain_iff_mem_concaveIneqDualDomain, toSumMul_ofSumMul]
    exact hdom
  · intro x p t hz
    rw [← concaveIneqLagrangian_explicit_eq (z := (x, p, t)), toSumMul_ofSumMul,
      ← concaveIneqPrimalVal_explicit_eq μH X f0 σ α P0]
    exact hlag (x, p, t) hz
  · rw [← concaveIneqDualFun_explicit_eq, toSumMul_ofSumMul,
      ← concaveIneqPrimalVal_explicit_eq μH X f0 σ α P0]
    exact hdual_eq
  · rintro ⟨lam, μ⟩ hlam
    change dualFunction μH X f0 σ α P0 (ofSumMul ΛBar).1 (ofSumMul ΛBar).2 ≤
      dualFunction μH X f0 σ α P0 lam μ
    rw [← concaveIneqDualFun_explicit_eq, toSumMul_ofSumMul, ← concaveIneqDualFun_explicit_eq]
    exact hmin ((mem_dualDomain_iff_mem_concaveIneqDualDomain _ _ _ _ _ _ _ _).mp hlam)

/-- **Slater Strong Duality for the Explicit Problem (`P*_explicit = D*`)**: under convexity,
`HasPrimalSlaterExplicit`, and primal boundedness above, `primalOptimalValueExplicit =
dualOptimalValue`. -/
theorem primalOptimalValueExplicit_eq_dualOptimalValue_of_slater (μH : Measure (Fin n → ℝ))
    [IsFiniteMeasure μH] {X : Set (Fin n → ℝ)} (hX : Convex ℝ X) {f0 : (Fin n → ℝ) → ℝ}
    (hf0 : ConcaveOn ℝ X f0) (σ : Fin n → ℝ) {α : Fin n → ℝ} (hα : ∀ i, 0 < α i) (P0 : ℝ)
    (hsl : HasPrimalSlaterExplicit μH X σ α P0)
    (hbdd : BddAbove {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
      IsPrimalFeasibleExplicit μH X σ α P0 x p t ∧ v = f0 x}) :
    primalOptimalValueExplicit μH X f0 σ α P0 = dualOptimalValue μH X f0 σ α P0 := by
  have hC : Convex ℝ (explicitPrimalDomain μH X σ) := convex_explicitPrimalDomain μH hX σ
  have hf₀_lift : ConcaveOn ℝ (explicitPrimalDomain μH X σ)
      (fun w : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) × (Fin n → ℝ) ↦ f0 w.1) :=
    ⟨hC, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ hf0.2 hz₁.1 hz₂.1 ha hb hab⟩
  have hg : ∀ j : Fin n ⊕ Unit,
      ConvexOn ℝ (explicitPrimalDomain μH X σ) (explicitConstraints μH σ α P0 j) :=
    convexOn_explicitConstraints μH hX σ hα P0
  have hsl' : TauCeti.HasSlaterCondition (explicitPrimalDomain μH X σ)
      (explicitConstraints μH σ α P0) :=
    (hasPrimalSlaterExplicit_iff_hasSlaterCondition μH X σ α P0).mp hsl
  have hbdd' : BddAbove ((fun w : (Fin n → ℝ) × ((Fin n → ℝ) → (Fin n → ℝ)) × (Fin n → ℝ) ↦
      f0 w.1) '' TauCeti.ineqFeasibleSet (explicitPrimalDomain μH X σ)
        (explicitConstraints μH σ α P0)) := by
    rw [ineqFeasibleSet_explicitConstraints_eq]
    convert hbdd using 1
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, p, t⟩, hfeas, rfl⟩; exact ⟨x, p, t, hfeas, rfl⟩
    · rintro ⟨x, p, t, hfeas, rfl⟩; exact ⟨(x, p, t), hfeas, rfl⟩
  rw [← concaveIneqPrimalVal_explicit_eq μH X f0 σ α P0,
    ← concaveIneqDualVal_explicit_eq μH X f0 σ α P0]
  exact (Optimization.concaveIneqDualVal_eq_concaveIneqPrimalVal_of_hasSlaterCondition
    hC hf₀_lift hg hsl' hbdd').symm

/-- **Slater Dual Attainment for the Implicit CV@R Problem (`\label{eqn:prob_formulation_cvar}`,
`main.tex:138, 157-158`)**: when `μH` is a probability measure, `X` is convex, `f0` is concave on
`X`, $\alpha_i \in (0, 1)$, `HasPrimalSlaterCVaR` holds, and the CV@R primal problem is bounded
above, there exists a dual multiplier $(\bar{\lambda}, \bar{\mu}) \in \mathrm{dualDomain}$
attaining $q(\bar{\lambda}, \bar{\mu}) = P^*$. -/
theorem exists_dual_attainment_of_slater (μH : Measure (Fin n → ℝ)) [IsProbabilityMeasure μH]
    {X : Set (Fin n → ℝ)} (hX : Convex ℝ X) {f0 : (Fin n → ℝ) → ℝ} (hf0 : ConcaveOn ℝ X f0)
    (σ : Fin n → ℝ) {α : Fin n → ℝ} (hα : ∀ i, α i ∈ Set.Ioo (0 : ℝ) 1) (P0 : ℝ)
    (hsl : HasPrimalSlaterCVaR μH X σ α P0)
    (hbdd : BddAbove {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)),
      IsPrimalFeasibleCVaR μH X σ α P0 x p ∧ v = f0 x}) :
    ∃ (lamBar : Fin n → ℝ) (μBar : ℝ),
      (lamBar, μBar) ∈ dualDomain μH X f0 σ α P0 ∧
      (∀ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)) (t : Fin n → ℝ),
        (x, p, t) ∈ explicitPrimalDomain μH X σ →
          lagrangian μH f0 σ α P0 x p t lamBar μBar ≤
            primalOptimalValueCVaR μH X f0 σ α P0) ∧
      dualFunction μH X f0 σ α P0 lamBar μBar =
        primalOptimalValueCVaR μH X f0 σ α P0 ∧
      IsMinOn (fun Λ : (Fin n → ℝ) × ℝ ↦ dualFunction μH X f0 σ α P0 Λ.1 Λ.2)
        (dualDomain μH X f0 σ α P0) (lamBar, μBar) := by
  have hsl_exp := (hasPrimalSlaterCVaR_iff_hasPrimalSlaterExplicit μH X σ hα P0).mp hsl
  have hbdd_exp : BddAbove {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ))
      (t : Fin n → ℝ), IsPrimalFeasibleExplicit μH X σ α P0 x p t ∧ v = f0 x} := by
    convert hbdd using 1
    ext v
    simp only [Set.mem_ofPred_eq,
      isPrimalFeasibleCVaR_iff_exists_isPrimalFeasibleExplicit μH X σ hα P0]
    aesop
  rw [primalOptimalValueCVaR_eq_primalOptimalValueExplicit μH X f0 σ hα P0]
  exact exists_dual_attainment_of_slater_explicit μH hX hf0 σ (fun i ↦ (hα i).1) P0
    hsl_exp hbdd_exp

/-- **Slater Strong Duality ($P^* = D^*$, `main.tex:138, 157-158`)**: under convexity of `X`,
concavity of `f0` on `X`, probability fading law `μH`, $\alpha_i \in (0, 1)$, Slater's strict
feasibility `HasPrimalSlaterCVaR`, and primal boundedness above, the implicit CV@R primal optimal
value equals the dual optimal value: `primalOptimalValueCVaR = dualOptimalValue`. -/
theorem primalOptimalValueCVaR_eq_dualOptimalValue_of_slater (μH : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μH] {X : Set (Fin n → ℝ)} (hX : Convex ℝ X) {f0 : (Fin n → ℝ) → ℝ}
    (hf0 : ConcaveOn ℝ X f0) (σ : Fin n → ℝ) {α : Fin n → ℝ}
    (hα : ∀ i, α i ∈ Set.Ioo (0 : ℝ) 1) (P0 : ℝ)
    (hsl : HasPrimalSlaterCVaR μH X σ α P0)
    (hbdd : BddAbove {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ)),
      IsPrimalFeasibleCVaR μH X σ α P0 x p ∧ v = f0 x}) :
    primalOptimalValueCVaR μH X f0 σ α P0 = dualOptimalValue μH X f0 σ α P0 := by
  have hsl_exp := (hasPrimalSlaterCVaR_iff_hasPrimalSlaterExplicit μH X σ hα P0).mp hsl
  have hbdd_exp : BddAbove {v : ℝ | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → (Fin n → ℝ))
      (t : Fin n → ℝ), IsPrimalFeasibleExplicit μH X σ α P0 x p t ∧ v = f0 x} := by
    convert hbdd using 1
    ext v
    simp only [Set.mem_ofPred_eq,
      isPrimalFeasibleCVaR_iff_exists_isPrimalFeasibleExplicit μH X σ hα P0]
    aesop
  rw [primalOptimalValueCVaR_eq_primalOptimalValueExplicit μH X f0 σ hα P0]
  exact primalOptimalValueExplicit_eq_dualOptimalValue_of_slater μH hX hf0 σ
    (fun i ↦ (hα i).1) P0 hsl_exp hbdd_exp

end ConvexityAndSlater

end Papers.arxiv_2312_01251
