module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cominetti, Valerio Dose, Marco
   Scarsini, "Monotonicity of Equilibria in Nonatomic Congestion Games", arXiv:2308.00434 (v2),
   https://arxiv.org/abs/2308.00434, DOI: https://doi.org/10.1016/j.ejor.2024.01.050. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00434.Continuity
public import TauCeti.Analysis.Convex.Subdifferential
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Monoid

/-!
# Optimal Beckmann Gradient, Fukushima Dual Program, and Social Cost Paradox

This module formalizes the differentiability of the optimal Beckmann value function `V(μ)` from the
Appendix A proof of Proposition 1, the Fukushima Fenchel-dual program and its
subdifferential/optimality derivation in Remark 30, and the social-cost non-monotonicity paradox
on Fisk's network from Section 2
of Roberto Cominetti, Valerio Dose, and Marco Scarsini, *"Monotonicity of Equilibria in Nonatomic
Congestion Games"* (`arXiv:2308.00434v2`).

## Main declarations

- `Papers.arxiv_2308_00434.CongestionGame.hasDerivWithinAt_minBeckmannValue`,
  `Papers.arxiv_2308_00434.CongestionGame.hasDerivAt_minBeckmannValue`,
  `Papers.arxiv_2308_00434.CongestionGame.hasDerivAt_minBeckmannValue_line`:
  coordinate partial derivatives within `[0, ∞)` and interior directional derivatives of the
  optimal Beckmann value function `G.minBeckmannValue`, identifying its gradient with `G.eqCost μ`.
- `Papers.arxiv_2308_00434.CongestionGame.IsDualFeasible`,
  `Papers.arxiv_2308_00434.CongestionGame.resourceConjugate`,
  `Papers.arxiv_2308_00434.CongestionGame.minStrategyDualCost`,
  `Papers.arxiv_2308_00434.CongestionGame.fukushimaDual`:
  dual feasibility on `[0, ∞)`, the resource potential conjugate `C_r^*(τ_r)`, the concave
  minimum strategy dual cost `Θ_h(τ)`, and the Fukushima dual objective.
- `Papers.arxiv_2308_00434.CongestionGame.mul_le_resourcePotential_add_resourceConjugate`,
  `Papers.arxiv_2308_00434.CongestionGame.fenchelYoung_eq_iff_of_pos`,
  `Papers.arxiv_2308_00434.CongestionGame.isDualFeasible_eqResourceCost`,
  `Papers.arxiv_2308_00434.CongestionGame.neg_fukushimaDual_le_minBeckmannValue`,
  `Papers.arxiv_2308_00434.CongestionGame.fukushimaDual_eqResourceCost`,
  `Papers.arxiv_2308_00434.CongestionGame.isMinOn_fukushimaDual_eqResourceCost`,
  `Papers.arxiv_2308_00434.CongestionGame.minStrategyDualCost_eq_eqCost_of_isMinOn`,
  `Papers.arxiv_2308_00434.CongestionGame.eq_eqResourceCost_of_fukushimaDual_min_of_pos`:
  Fenchel–Young inequality and equality characterization, weak and strong duality for the
  Fukushima dual program, and uniqueness of optimal dual variables on positive-load resources and
  active commodities.
- `Papers.arxiv_2308_00434.strategyIndicator`,
  `Papers.arxiv_2308_00434.strategyDualPairing`,
  `Papers.arxiv_2308_00434.concaveSuperdifferential`,
  `Papers.arxiv_2308_00434.CongestionGame.strategyNormalizedWeights`,
  `Papers.arxiv_2308_00434.CongestionGame.flowLoad_eq_sum_strategyIndicator`,
  `Papers.arxiv_2308_00434.CongestionGame.flowLoad_eq_sum_demand_smul_strategyNormalizedWeights`,
  `Papers.arxiv_2308_00434.CongestionGame.minStrategyDualCost_sub_le_sum_flowLoad`,
  `Papers.arxiv_2308_00434.CongestionGame.concaveSuperdifferential_minStrategyDualCost`,
  `Papers.arxiv_2308_00434.CongestionGame.flowLoad_mem_sum_smul_concaveSuperdifferential`,
  `Papers.arxiv_2308_00434.CongestionGame.flowLoad_mem_subdifferential_sumResourceConjugate`,
  `Papers.arxiv_2308_00434.CongestionGame.zero_mem_subdifferential_fukushimaDual_iff_isMinOn`,
  `Papers.arxiv_2308_00434.CongestionGame.zero_mem_subdifferential_fukushimaDual`:
  indicator-vector and convex-hull superdifferential representation of Wardrop equilibrium loads,
  Fenchel–Rockafellar/Fukushima dual subdifferential optimality `0 ∈ ∂Ψ(τ̂)` via
  `TauCeti.subdifferential`, and superdifferential inclusion `x̂ ∈ ∑_h μ^h ∂Θ_h(τ̂)`.
- `Papers.arxiv_2308_00434.fiskGame_socialCost_paradox`:
  social cost strictly decreases along an increasing demand direction on Fisk's network.

## Source correspondence

- Appendix A proof of Proposition 1 (lines 1864–1940):
  `hasDerivWithinAt_minBeckmannValue`, `hasDerivAt_minBeckmannValue`,
  `hasDerivAt_minBeckmannValue_line`.
- Section 2, Eq. (2.6) (lines 914–918) and Appendix A, Remark 30 (lines 1942–1981):
  `IsDualFeasible`, `resourceConjugate`, `minStrategyDualCost`, `fukushimaDual`,
  `mul_le_resourcePotential_add_resourceConjugate`, `fenchelYoung_eq_iff_of_pos`,
  `isDualFeasible_eqResourceCost`, `resourceConjugate_eqResourceCost`,
  `neg_fukushimaDual_le_minBeckmannValue`, `fukushimaDual_eqResourceCost`,
  `isMinOn_fukushimaDual_eqResourceCost`, `minStrategyDualCost_eq_eqCost_of_isMinOn`,
  `eq_eqResourceCost_of_fukushimaDual_min_of_pos`, `strategyIndicator`, `strategyDualPairing`,
  `concaveSuperdifferential`, `strategyNormalizedWeights`, `flowLoad_eq_sum_strategyIndicator`,
  `flowLoad_eq_sum_demand_smul_strategyNormalizedWeights`,
  `minStrategyDualCost_sub_le_sum_flowLoad`,
  `concaveSuperdifferential_minStrategyDualCost`,
  `flowLoad_mem_sum_smul_concaveSuperdifferential`,
  `flowLoad_mem_subdifferential_sumResourceConjugate`,
  `zero_mem_subdifferential_fukushimaDual_iff_isMinOn`, `zero_mem_subdifferential_fukushimaDual`.
- Section 2 social-cost paradox (Example 3, lines 956–1006):
  `fiskGame_socialCost_demand1`, `fiskGame_socialCost_demand2`, `fiskGame_socialCost_paradox`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_00434

open scoped BigOperators

/-! ### Strategy Indicator Vectors -/

/-- The indicator vector `η^s : R → ℝ` of a strategy `s ⊆ R`, equal to `1` on `r ∈ s` and `0`
otherwise. -/
def strategyIndicator {R : Type*} [DecidableEq R] (s : Finset R) (r : R) : ℝ :=
  if r ∈ s then 1 else 0

theorem strategyIndicator_def {R : Type*} [DecidableEq R] (s : Finset R) (r : R) :
    strategyIndicator s r = if r ∈ s then 1 else 0 := by
  rfl

@[simp]
theorem strategyIndicator_of_mem {R : Type*} [DecidableEq R] {s : Finset R} {r : R} (hr : r ∈ s) :
    strategyIndicator s r = 1 := by
  rw [strategyIndicator_def]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hr)

@[simp]
theorem strategyIndicator_of_notMem {R : Type*} [DecidableEq R] {s : Finset R} {r : R}
    (hr : r ∉ s) : strategyIndicator s r = 0 := by
  rw [strategyIndicator_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hr h)

theorem sum_strategyIndicator_mul {R : Type*} [Fintype R] [DecidableEq R]
    (s : Finset R) (d : R → ℝ) :
    ∑ r : R, strategyIndicator s r * d r = ∑ r ∈ s, d r := by
  simp only [strategyIndicator_def, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
    Finset.univ_inter]

theorem sum_mul_strategyIndicator {R : Type*} [Fintype R] [DecidableEq R]
    (s : Finset R) (d : R → ℝ) :
    ∑ r : R, d r * strategyIndicator s r = ∑ r ∈ s, d r := by
  simp only [strategyIndicator_def, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
    Finset.univ_inter]

/-- Canonical Euclidean pairing `⟪τ, g⟫ = ∑_{r ∈ R} τ_r g_r` on `R → ℝ` used for dual
subdifferentials. -/
def strategyDualPairing (R : Type*) [Fintype R] : (R → ℝ) →ₗ[ℝ] (R → ℝ) →ₗ[ℝ] ℝ where
  toFun τ :=
    { toFun := fun g ↦ ∑ r : R, τ r * g r
      map_add' := fun g₁ g₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a g ↦ by simp [mul_left_comm, Finset.mul_sum] }
  map_add' τ₁ τ₂ := by ext g; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a τ := by ext g; simp [mul_assoc, Finset.mul_sum]

@[simp]
theorem strategyDualPairing_apply {R : Type*} [Fintype R] (τ g : R → ℝ) :
    strategyDualPairing R τ g = ∑ r : R, τ r * g r := by
  rfl

/-- Concave superdifferential `∂Θ(τ) = {g | ∀ τ', Θ(τ') - Θ(τ) ≤ ∑ r, (τ'_r - τ_r) g_r}` of a
real-valued functional `Θ : (R → ℝ) → ℝ`. -/
def concaveSuperdifferential {R : Type*} [Fintype R] (Θ : (R → ℝ) → ℝ) (τ : R → ℝ) :
    Set (R → ℝ) :=
  {g : R → ℝ | ∀ τ' : R → ℝ, Θ τ' - Θ τ ≤ ∑ r : R, (τ' r - τ r) * g r}

theorem concaveSuperdifferential_def {R : Type*} [Fintype R] (Θ : (R → ℝ) → ℝ) (τ : R → ℝ) :
    concaveSuperdifferential Θ τ =
      {g : R → ℝ | ∀ τ' : R → ℝ, Θ τ' - Θ τ ≤ ∑ r : R, (τ' r - τ r) * g r} := by
  rfl

@[simp]
theorem mem_concaveSuperdifferential_iff {R : Type*} [Fintype R]
    (Θ : (R → ℝ) → ℝ) (τ g : R → ℝ) :
    g ∈ concaveSuperdifferential Θ τ ↔
      ∀ τ' : R → ℝ, Θ τ' - Θ τ ≤ ∑ r : R, (τ' r - τ r) * g r :=
  Iff.rfl

/-- The concave superdifferential `concaveSuperdifferential Θ τ` is convex. -/
theorem convex_concaveSuperdifferential {R : Type*} [Fintype R]
    (Θ : (R → ℝ) → ℝ) (τ : R → ℝ) :
    Convex ℝ (concaveSuperdifferential Θ τ) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab τ'
  have h₁ := (mem_concaveSuperdifferential_iff Θ τ g₁).mp hg₁ τ'
  have h₂ := (mem_concaveSuperdifferential_iff Θ τ g₂).mp hg₂ τ'
  have hlin : (∑ r : R, (τ' r - τ r) * (a • g₁ + b • g₂) r) =
      a * (∑ r : R, (τ' r - τ r) * g₁ r) + b * (∑ r : R, (τ' r - τ r) * g₂ r) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin]
  calc
    Θ τ' - Θ τ = a * (Θ τ' - Θ τ) + b * (Θ τ' - Θ τ) := by
        rw [← add_mul, hab, one_mul]
    _ ≤ a * (∑ r : R, (τ' r - τ r) * g₁ r) + b * (∑ r : R, (τ' r - τ r) * g₂ r) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

/-- Concave supergradients of `Θ` correspond under negation to `TauCeti.subdifferential`
subgradients of `-Θ`. -/
theorem mem_concaveSuperdifferential_iff_mem_subdifferential_neg {R : Type*} [Fintype R]
    (Θ : (R → ℝ) → ℝ) (τ g : R → ℝ) :
    g ∈ concaveSuperdifferential Θ τ ↔
      -g ∈ TauCeti.subdifferential (strategyDualPairing R) (fun τ' ↦ ((-Θ τ' : ℝ) : EReal)) τ := by
  rw [TauCeti.mem_subdifferential_coe_iff, mem_concaveSuperdifferential_iff]
  constructor
  · intro hg τ'
    have hτ' := hg τ'
    simp only [strategyDualPairing_apply, Pi.sub_apply, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib]
    linarith
  · intro hg τ'
    have hτ' := hg τ'
    simp only [strategyDualPairing_apply, Pi.sub_apply, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib] at hτ'
    linarith

namespace CongestionGame

variable {R H : Type*}

/-! ### Gradient and Coordinate Partial Derivatives of `minBeckmannValue` -/

private theorem continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α] {t : Set α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Coordinate partial derivative of the optimal Beckmann value function within `[0, ∞)`: for any
nonnegative demand `μ` and commodity `h`, `t ↦ G.minBeckmannValue (Function.update μ h t)` has
derivative `G.eqCost μ h` within `[0, ∞)` at `μ h`. -/
theorem hasDerivWithinAt_minBeckmannValue [Fintype R] [Fintype H] [DecidableEq R] [DecidableEq H]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) (h : H) :
    HasDerivWithinAt (fun t ↦ G.minBeckmannValue (Function.update μ h t))
      (G.eqCost μ h) (Set.Ici 0) (μ h) := by
  let φ : ℝ → H → ℝ := fun t ↦ Function.update μ h t
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun h' ↦ ?_
    by_cases hh : h' = h
    · subst hh
      dsimp [φ]
      simp_rw [Function.update_self]
      exact continuous_id'
    · dsimp [φ]
      simp_rw [Function.update_of_ne hh]
      exact continuous_const
  have hφ_maps : Set.MapsTo φ (Set.Ici 0) {μ' : H → ℝ | IsDemand μ'} :=
    fun _ ht ↦ hμ.update h ht
  have hφ_self : φ (μ h) = μ := Function.update_eq_self h μ
  have hcost_cont : ContinuousWithinAt (fun t ↦ G.eqCost (φ t) h) (Set.Ici 0) (μ h) := by
    have hc : ContinuousWithinAt (fun μ' ↦ G.eqCost μ' h) {μ' : H → ℝ | IsDemand μ'} (φ (μ h)) :=
      by
        rw [hφ_self]
        exact G.continuousOn_eqCost h μ hμ
    exact hc.comp hφ_cont.continuousWithinAt hφ_maps
  change HasDerivWithinAt (fun t ↦ G.minBeckmannValue (φ t)) (G.eqCost μ h) (Set.Ici 0) (μ h)
  rw [hasDerivWithinAt_iff_tendsto]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  rcases Metric.continuousWithinAt_iff.mp hcost_cont ε hε with ⟨δ, hδ, hball⟩
  refine Filter.eventually_inf_principal.mpr (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, ?_⟩)
  intro t ht ht_nonneg
  change 0 ≤ t at ht_nonneg
  have hμ' : IsDemand (φ t) := hμ.update h ht_nonneg
  have hcost_lt : |G.eqCost (φ t) h - G.eqCost μ h| < ε := by
    simpa [φ, hφ_self, Real.dist_eq] using hball ht_nonneg ht
  have hsub₁ := G.sum_eqCost_mul_sub_le_minBeckmannValue_sub hμ hμ'
  have hsub₂ := G.sum_eqCost_mul_sub_le_minBeckmannValue_sub hμ' hμ
  have hsum₁ : ∑ h' : H, G.eqCost μ h' * (φ t h' - μ h') = G.eqCost μ h * (t - μ h) := by
    rw [Finset.sum_eq_single h]
    · simp [φ]
    · intro h' _ hh'
      simp [φ, Function.update_of_ne hh']
    · intro hh
      exact False.elim (hh (Finset.mem_univ h))
  have hsum₂ : ∑ h' : H, G.eqCost (φ t) h' * (μ h' - φ t h') = G.eqCost (φ t) h * (μ h - t) := by
    rw [Finset.sum_eq_single h]
    · simp [φ]
    · intro h' _ hh'
      simp [φ, Function.update_of_ne hh']
    · intro hh
      exact False.elim (hh (Finset.mem_univ h))
  rw [hsum₁] at hsub₁
  rw [hsum₂] at hsub₂
  have hlow : 0 ≤ G.minBeckmannValue (φ t) - G.minBeckmannValue μ - (t - μ h) * G.eqCost μ h := by
    linarith
  have hhigh :
      G.minBeckmannValue (φ t) - G.minBeckmannValue μ - (t - μ h) * G.eqCost μ h ≤
        (t - μ h) * (G.eqCost (φ t) h - G.eqCost μ h) := by
    linarith
  have habs_diff :
      |G.minBeckmannValue (φ t) - G.minBeckmannValue μ - (t - μ h) * G.eqCost μ h| ≤
        |t - μ h| * |G.eqCost (φ t) h - G.eqCost μ h| := by
    rw [abs_of_nonneg hlow, ← abs_mul]
    exact hhigh.trans (le_abs_self _)
  rw [hφ_self]
  simp only [dist_zero_right, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs]
  by_cases htm : t = μ h
  · subst htm
    simpa [φ, hφ_self] using hε
  · have hpos : 0 < |t - μ h| := abs_pos.mpr (sub_ne_zero.mpr htm)
    calc
      |t - μ h|⁻¹ * |G.minBeckmannValue (φ t) - G.minBeckmannValue μ - (t - μ h) * G.eqCost μ h|
        ≤ |t - μ h|⁻¹ * (|t - μ h| * |G.eqCost (φ t) h - G.eqCost μ h|) :=
          mul_le_mul_of_nonneg_left habs_diff (inv_nonneg.mpr hpos.le)
      _ = |G.eqCost (φ t) h - G.eqCost μ h| := inv_mul_cancel_left₀ hpos.ne' _
      _ < ε := hcost_lt

/-- Two-sided coordinate partial derivative of the optimal Beckmann value function at a positive
commodity demand `0 < μ h`. -/
theorem hasDerivAt_minBeckmannValue [Fintype R] [Fintype H] [DecidableEq R] [DecidableEq H]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) {h : H} (hpos : 0 < μ h) :
    HasDerivAt (fun t ↦ G.minBeckmannValue (Function.update μ h t)) (G.eqCost μ h) (μ h) :=
  (G.hasDerivWithinAt_minBeckmannValue hμ h).hasDerivAt (Ici_mem_nhds hpos)

/-- Directional derivative of the optimal Beckmann value function along any direction `d : H → ℝ`
at a strictly positive demand vector `μ` (`∀ h, 0 < μ h`), equal to the inner product
`∑ h, G.eqCost μ h * d h`. -/
theorem hasDerivAt_minBeckmannValue_line [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hpos : ∀ h, 0 < μ h) (d : H → ℝ) :
    HasDerivAt (fun t : ℝ ↦ G.minBeckmannValue (μ + t • d))
      (∑ h : H, G.eqCost μ h * d h) 0 := by
  have hμ : IsDemand μ := (isDemand_def μ).mpr fun h ↦ (hpos h).le
  let ψ : ℝ → H → ℝ := fun t ↦ μ + t • d
  have hψ0 : ψ 0 = μ := by ext h; simp [ψ]
  have hψ_cont : Continuous ψ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hdem_nhds : ∀ᶠ t : ℝ in nhds 0, IsDemand (ψ t) := by
    have hD_nhds : {μ' : H → ℝ | IsDemand μ'} ∈ nhds μ := by
      have heq : {μ' : H → ℝ | IsDemand μ'} = ⋂ h : H, {μ' : H → ℝ | 0 ≤ μ' h} := by
        ext μ'
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, isDemand_def]
      rw [heq, Filter.iInter_mem]
      exact fun h ↦ (continuous_apply h).tendsto μ (Ici_mem_nhds (hpos h))
    exact (hψ_cont.tendsto' 0 μ hψ0) hD_nhds
  let err : ℝ → ℝ := fun t ↦ ∑ h : H, (G.eqCost (ψ t) h - G.eqCost μ h) * d h
  have herr_tendsto : Filter.Tendsto err (nhds 0) (nhds 0) := by
    have hcont_err : ContinuousOn (fun μ' : H → ℝ ↦ ∑ h : H, (G.eqCost μ' h - G.eqCost μ h) * d h)
        {μ' : H → ℝ | IsDemand μ'} :=
      continuousOn_sum_finset Finset.univ _ fun h _ ↦
        ((G.continuousOn_eqCost h).sub continuousOn_const).mul continuousOn_const
    have hwithin : ContinuousWithinAt
        (fun μ' : H → ℝ ↦ ∑ h : H, (G.eqCost μ' h - G.eqCost μ h) * d h)
        {μ' : H → ℝ | IsDemand μ'} μ := hcont_err μ hμ
    have hnhdsWithin : Filter.Tendsto ψ (nhds 0) (nhdsWithin μ {μ' : H → ℝ | IsDemand μ'}) :=
      tendsto_nhdsWithin_iff.mpr ⟨hψ_cont.tendsto' 0 μ hψ0, hdem_nhds⟩
    have hzero : (∑ h : H, (G.eqCost μ h - G.eqCost μ h) * d h) = 0 := by simp
    have hcomp := hwithin.tendsto.comp hnhdsWithin
    rw [hzero] at hcomp
    exact hcomp.congr fun _ ↦ rfl
  change HasDerivAt (fun t : ℝ ↦ G.minBeckmannValue (ψ t)) (∑ h : H, G.eqCost μ h * d h) 0
  rw [hasDerivAt_iff_tendsto]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have herr_lt : ∀ᶠ t : ℝ in nhds 0, |err t| < ε := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp herr_tendsto ε hε
  refine (hdem_nhds.and herr_lt).mono fun t ⟨hμt, hlt⟩ ↦ ?_
  have hsub₁ := G.sum_eqCost_mul_sub_le_minBeckmannValue_sub hμ hμt
  have hsub₂ := G.sum_eqCost_mul_sub_le_minBeckmannValue_sub hμt hμ
  have hdiff₁ : ∑ h : H, G.eqCost μ h * (ψ t h - μ h) = t * ∑ h : H, G.eqCost μ h * d h := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    dsimp [ψ]
    ring
  have hdiff₂ : ∑ h : H, G.eqCost (ψ t) h * (μ h - ψ t h) =
      -t * ∑ h : H, G.eqCost (ψ t) h * d h := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    dsimp [ψ]
    ring
  rw [hdiff₁] at hsub₁
  rw [hdiff₂] at hsub₂
  have herr_eq :
      t * (∑ h : H, G.eqCost (ψ t) h * d h) - t * (∑ h : H, G.eqCost μ h * d h) = t * err t := by
    dsimp [err]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  have hlow :
      0 ≤ G.minBeckmannValue (ψ t) - G.minBeckmannValue μ -
        (t - 0) * ∑ h : H, G.eqCost μ h * d h := by linarith
  have hhigh :
      G.minBeckmannValue (ψ t) - G.minBeckmannValue μ -
        (t - 0) * ∑ h : H, G.eqCost μ h * d h ≤ t * err t := by linarith
  have habs :
      |G.minBeckmannValue (ψ t) - G.minBeckmannValue μ -
        (t - 0) * ∑ h : H, G.eqCost μ h * d h| ≤ |t| * |err t| := by
    rw [abs_of_nonneg hlow, ← abs_mul]
    exact hhigh.trans (le_abs_self _)
  rw [hψ0]
  simp only [dist_zero_right, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs]
  by_cases ht0 : t = 0
  · subst ht0
    simpa [ψ, hψ0] using hε
  · have hpos_t : 0 < |t| := abs_pos.mpr ht0
    calc
      |t|⁻¹ * |G.minBeckmannValue (ψ t) - G.minBeckmannValue μ -
          t * ∑ h : H, G.eqCost μ h * d h|
        ≤ |t|⁻¹ * (|t| * |err t|) := by
          simpa [sub_zero] using mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hpos_t.le)
      _ = |err t| := inv_mul_cancel_left₀ hpos_t.ne' _
      _ < ε := hlt

/-! ### Fukushima Dual Program, Fenchel Conjugate, and Remark 30 Subdifferential Derivation -/

/-- Dual feasibility of a resource dual vector `τ : R → ℝ`: for every resource `r`, the Fenchel
conjugate objective `x ↦ τ r * x - C_r(x)` is bounded above on `[0, ∞)`. -/
def IsDualFeasible (G : CongestionGame R H) (τ : R → ℝ) : Prop :=
  ∀ r, BddAbove ((fun x ↦ τ r * x - G.resourcePotential r x) '' Set.Ici 0)

theorem isDualFeasible_def (G : CongestionGame R H) (τ : R → ℝ) :
    G.IsDualFeasible τ ↔
      ∀ r, BddAbove ((fun x ↦ τ r * x - G.resourcePotential r x) '' Set.Ici 0) := by rfl

/-- Fenchel conjugate `C_r^*(τ) = sup_{x ≥ 0} (τ x - C_r(x))` of the resource potential `C_r`
restricted to `[0, ∞)`. -/
noncomputable def resourceConjugate (G : CongestionGame R H) (r : R) (τ : ℝ) : ℝ :=
  sSup ((fun x ↦ τ * x - G.resourcePotential r x) '' Set.Ici 0)

theorem resourceConjugate_def (G : CongestionGame R H) (r : R) (τ : ℝ) :
    G.resourceConjugate r τ =
      sSup ((fun x ↦ τ * x - G.resourcePotential r x) '' Set.Ici 0) := by rfl

/-- Minimum dual cost `Θ_h(τ) = min_{s ∈ S^h} ∑_{r ∈ s} τ_r` of commodity `h` under resource dual
variables `τ`. -/
def minStrategyDualCost (G : CongestionGame R H) (τ : R → ℝ) (h : H) : ℝ :=
  (G.strategies h).inf' (G.strategies_nonempty h) (fun s ↦ ∑ r ∈ s, τ r)

theorem minStrategyDualCost_def (G : CongestionGame R H) (τ : R → ℝ) (h : H) :
    G.minStrategyDualCost τ h =
      (G.strategies h).inf' (G.strategies_nonempty h) (fun s ↦ ∑ r ∈ s, τ r) := by rfl

theorem minStrategyDualCost_le_sum (G : CongestionGame R H) (τ : R → ℝ) {h : H} {s : Finset R}
    (hs : s ∈ G.strategies h) :
    G.minStrategyDualCost τ h ≤ ∑ r ∈ s, τ r := by
  rw [G.minStrategyDualCost_def]
  exact Finset.inf'_le _ hs

@[simp]
theorem minStrategyDualCost_eqResourceCost [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (h : H) :
    G.minStrategyDualCost (G.eqResourceCost μ) h = G.eqCost μ h := by
  rw [minStrategyDualCost_def, G.eqCost_def]

/-- Concavity of the minimum strategy dual cost `τ ↦ Θ_h(τ)` on `R → ℝ`. -/
theorem concaveOn_minStrategyDualCost (G : CongestionGame R H) (h : H) :
    ConcaveOn ℝ Set.univ (fun τ : R → ℝ ↦ G.minStrategyDualCost τ h) := by
  refine ⟨convex_univ, fun τ₁ _ τ₂ _ a b ha hb _ ↦ ?_⟩
  dsimp only
  simp_rw [smul_eq_mul]
  rw [G.minStrategyDualCost_def (a • τ₁ + b • τ₂) h, Finset.le_inf'_iff]
  intro s hs
  have h₁ : G.minStrategyDualCost τ₁ h ≤ ∑ r ∈ s, τ₁ r := G.minStrategyDualCost_le_sum τ₁ hs
  have h₂ : G.minStrategyDualCost τ₂ h ≤ ∑ r ∈ s, τ₂ r := G.minStrategyDualCost_le_sum τ₂ hs
  have hlin : (∑ r ∈ s, (a • τ₁ + b • τ₂) r) = a * (∑ r ∈ s, τ₁ r) + b * (∑ r ∈ s, τ₂ r) := by
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

/-- Indicator-vector representation of induced resource loads:
`x_r = ∑_{h ∈ H} ∑_{s ∈ S^h} f_{h,s} η^s_r`. -/
theorem flowLoad_eq_sum_strategyIndicator [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (f : H → Finset R → ℝ) (r : R) :
    G.flowLoad f r = ∑ h : H, ∑ s ∈ G.strategies h, f h s * strategyIndicator s r := by
  rw [G.flowLoad_def]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  simp [strategyIndicator]

/-- Superdifferential inequality for `∑_{h ∈ H} μ^h Θ_h(τ)` at `G.eqResourceCost μ`:
for any Wardrop equilibrium flow `f` at demand `μ` and any dual vector `τ : R → ℝ`,
`∑_h μ^h Θ_h(τ) - ∑_h μ^h Θ_h(τ̂) ≤ ∑_r x̂_r (τ_r - τ̂_r)`. -/
theorem minStrategyDualCost_sub_le_sum_flowLoad [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) (τ : R → ℝ) :
    (∑ h : H, μ h * G.minStrategyDualCost τ h) -
        (∑ h : H, μ h * G.minStrategyDualCost (G.eqResourceCost μ) h) ≤
      ∑ r : R, G.flowLoad f r * (τ r - G.eqResourceCost μ r) := by
  have hwith := G.isWardropEquilibriumWith_eqCost hf
  have hload : ∑ r : R, G.flowLoad f r * (τ r - G.eqResourceCost μ r) =
      (∑ h : H, ∑ s ∈ G.strategies h, f h s * ∑ r ∈ s, τ r) -
        (∑ h : H, ∑ s ∈ G.strategies h, f h s * G.strategyCost f s) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [G.sum_load_mul f τ,
      G.sum_load_mul f (G.eqResourceCost μ)]
    refine congrArg₂ Sub.sub rfl (Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_)
    rw [G.sum_eqResourceCost_eq_strategyCost hf s]
  rw [hload]
  have heq : ∑ h : H, ∑ s ∈ G.strategies h, f h s * G.strategyCost f s =
      ∑ h : H, μ h * G.minStrategyDualCost (G.eqResourceCost μ) h := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [minStrategyDualCost_eqResourceCost]
    exact hwith.sum_mul_strategyCost h
  rw [heq]
  refine sub_le_sub_right (Finset.sum_le_sum fun h _ ↦ ?_) _
  calc
    μ h * G.minStrategyDualCost τ h
      = (∑ s ∈ G.strategies h, f h s) * G.minStrategyDualCost τ h :=
          by rw [hf.isFeasibleFlow.sum_eq h]
    _ = ∑ s ∈ G.strategies h, f h s * G.minStrategyDualCost τ h := Finset.sum_mul _ _ _
    _ ≤ ∑ s ∈ G.strategies h, f h s * ∑ r ∈ s, τ r :=
          Finset.sum_le_sum fun s hs ↦
            mul_le_mul_of_nonneg_left (G.minStrategyDualCost_le_sum τ hs)
              (hf.isFeasibleFlow.nonneg h s)

/-- Fukushima dual objective `Ψ(τ) = ∑_{r ∈ R} C_r^*(τ_r) - ∑_{h ∈ H} μ^h Θ_h(τ)`. -/
noncomputable def fukushimaDual [Fintype R] [Fintype H]
    (G : CongestionGame R H) (μ : H → ℝ) (τ : R → ℝ) : ℝ :=
  (∑ r : R, G.resourceConjugate r (τ r)) - ∑ h : H, μ h * G.minStrategyDualCost τ h

theorem fukushimaDual_def [Fintype R] [Fintype H]
    (G : CongestionGame R H) (μ : H → ℝ) (τ : R → ℝ) :
    G.fukushimaDual μ τ =
      (∑ r : R, G.resourceConjugate r (τ r)) -
        ∑ h : H, μ h * G.minStrategyDualCost τ h := by rfl

/-- Nonnegativity of the resource conjugate `C_r^*(τ_r)` for any dual-feasible `τ`. -/
theorem resourceConjugate_nonneg (G : CongestionGame R H) {τ : R → ℝ} (hτ : G.IsDualFeasible τ)
    (r : R) : 0 ≤ G.resourceConjugate r (τ r) :=
  le_csSup (hτ r) ⟨0, le_rfl, by simp⟩

/-- Fenchel–Young inequality on `[0, ∞)`: for any dual-feasible `τ` and `x ≥ 0`,
`τ_r x ≤ C_r(x) + C_r^*(τ_r)`. -/
theorem mul_le_resourcePotential_add_resourceConjugate (G : CongestionGame R H) {τ : R → ℝ}
    (hτ : G.IsDualFeasible τ) (r : R) {x : ℝ} (hx : 0 ≤ x) :
    τ r * x ≤ G.resourcePotential r x + G.resourceConjugate r (τ r) := by
  have hle : τ r * x - G.resourcePotential r x ≤ G.resourceConjugate r (τ r) :=
    le_csSup (hτ r) ⟨x, hx, rfl⟩
  linarith

/-- For any `x₀ ≥ 0`, the map `x ↦ c_r(x₀) x - C_r(x)` is bounded above on `[0, ∞)` by its value
at `x₀`. -/
theorem bddAbove_cost_mul_sub_resourcePotential (G : CongestionGame R H) (r : R) {x₀ : ℝ}
    (hx₀ : 0 ≤ x₀) :
    BddAbove ((fun x ↦ G.cost r x₀ * x - G.resourcePotential r x) '' Set.Ici 0) := by
  refine ⟨G.cost r x₀ * x₀ - G.resourcePotential r x₀, ?_⟩
  rintro _ ⟨x, hx : 0 ≤ x, rfl⟩
  linarith [G.mul_cost_le_resourcePotential_sub r hx₀ hx]

/-- Exact evaluation of `C_r^*` at `c_r(x₀)` (`x₀ ≥ 0`):
`C_r^*(c_r(x₀)) = c_r(x₀) x₀ - C_r(x₀)`. -/
theorem resourceConjugate_cost (G : CongestionGame R H) (r : R) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    G.resourceConjugate r (G.cost r x₀) = G.cost r x₀ * x₀ - G.resourcePotential r x₀ := by
  rw [resourceConjugate_def]
  apply le_antisymm
  · refine csSup_le ⟨G.cost r x₀ * x₀ - G.resourcePotential r x₀, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx : 0 ≤ x, rfl⟩
    linarith [G.mul_cost_le_resourcePotential_sub r hx₀ hx]
  · exact le_csSup (G.bddAbove_cost_mul_sub_resourcePotential r hx₀) ⟨x₀, hx₀, rfl⟩

/-- If Fenchel–Young holds with equality at `x₀ ≥ 0` for a bounded conjugate at `τ_r`, then
`τ_r ≤ c_r(x₀)`. -/
theorem dual_le_cost_of_fenchelYoung_eq (G : CongestionGame R H) (r : R) {τ_r x₀ : ℝ}
    (hx₀ : 0 ≤ x₀)
    (heq : τ_r * x₀ = G.resourcePotential r x₀ + G.resourceConjugate r τ_r)
    (hbdd : BddAbove ((fun x ↦ τ_r * x - G.resourcePotential r x) '' Set.Ici 0)) :
    τ_r ≤ G.cost r x₀ := by
  by_contra! hlt
  have hε : 0 < τ_r - G.cost r x₀ := sub_pos.mpr hlt
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (G.cost_continuousOn r x₀ hx₀) (τ_r - G.cost r x₀) hε
  let x : ℝ := x₀ + δ / 2
  have hx_nonneg : 0 ≤ x := by dsimp [x]; linarith
  have hx_dist : dist x x₀ < δ := by
    rw [Real.dist_eq]
    have hdiff : x - x₀ = δ / 2 := by dsimp [x]; ring
    rw [hdiff, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hcost_lt : G.cost r x < τ_r := by
    have habs : |G.cost r x - G.cost r x₀| < τ_r - G.cost r x₀ := by
      simpa [Real.dist_eq] using hball hx_nonneg hx_dist
    linarith [(abs_lt.mp habs).2]
  have hmax : τ_r * x - G.resourcePotential r x ≤ τ_r * x₀ - G.resourcePotential r x₀ := by
    have hsup : τ_r * x - G.resourcePotential r x ≤ G.resourceConjugate r τ_r :=
      le_csSup hbdd ⟨x, hx_nonneg, rfl⟩
    linarith
  have hup := G.resourcePotential_sub_le_mul_cost r hx₀ hx_nonneg
  have hstep : (δ / 2) * τ_r ≤ (δ / 2) * G.cost r x := by
    have hdx : x - x₀ = δ / 2 := by dsimp [x]; ring
    nlinarith
  have hle : τ_r ≤ G.cost r x := le_of_mul_le_mul_left hstep (half_pos hδ)
  exact not_lt_of_ge hle hcost_lt

/-- At any strictly positive load `x₀ > 0`, equality in the Fenchel–Young inequality holds if and
only if `τ_r = c_r(x₀)`. -/
theorem fenchelYoung_eq_iff_of_pos (G : CongestionGame R H) (r : R) {τ_r x₀ : ℝ}
    (hx₀ : 0 < x₀)
    (hbdd : BddAbove ((fun x ↦ τ_r * x - G.resourcePotential r x) '' Set.Ici 0)) :
    τ_r * x₀ = G.resourcePotential r x₀ + G.resourceConjugate r τ_r ↔ τ_r = G.cost r x₀ := by
  constructor
  · intro heq
    apply le_antisymm (G.dual_le_cost_of_fenchelYoung_eq r hx₀.le heq hbdd)
    by_contra! hlt
    have hε : 0 < G.cost r x₀ - τ_r := sub_pos.mpr hlt
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousWithinAt_iff.mp (G.cost_continuousOn r x₀ hx₀.le) (G.cost r x₀ - τ_r) hε
    let s : ℝ := min (x₀ / 2) (δ / 2)
    have hs_pos : 0 < s := lt_min (half_pos hx₀) (half_pos hδ)
    let x : ℝ := x₀ - s
    have hx_nonneg : 0 ≤ x := by
      have hs_le : s ≤ x₀ / 2 := min_le_left _ _
      dsimp [x]
      linarith
    have hx_dist : dist x x₀ < δ := by
      rw [Real.dist_eq]
      have hdiff : x - x₀ = -s := by dsimp [x]; ring
      rw [hdiff, abs_neg, abs_of_pos hs_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hcost_gt : τ_r < G.cost r x := by
      have habs : |G.cost r x - G.cost r x₀| < G.cost r x₀ - τ_r := by
        simpa [Real.dist_eq] using hball hx_nonneg hx_dist
      linarith [(abs_lt.mp habs).1]
    have hmax : τ_r * x - G.resourcePotential r x ≤ τ_r * x₀ - G.resourcePotential r x₀ := by
      have hsup : τ_r * x - G.resourcePotential r x ≤ G.resourceConjugate r τ_r :=
        le_csSup hbdd ⟨x, hx_nonneg, rfl⟩
      linarith
    have hup := G.resourcePotential_sub_le_mul_cost r hx₀.le hx_nonneg
    have hstep : s * G.cost r x ≤ s * τ_r := by
      have hdx : x - x₀ = -s := by dsimp [x]; ring
      nlinarith
    exact not_lt_of_ge (le_of_mul_le_mul_left hstep hs_pos) hcost_gt
  · rintro rfl
    linarith [G.resourceConjugate_cost r hx₀.le]

/-- At any load `x₀ ≥ 0` and dual variable `τ_r ≥ c_r(0)`, Fenchel–Young holds with equality if
and only if `τ_r = c_r(x₀)`. -/
theorem fenchelYoung_eq_iff_of_cost_zero_le (G : CongestionGame R H) (r : R) {τ_r x₀ : ℝ}
    (hx₀ : 0 ≤ x₀) (hτ₀ : G.cost r 0 ≤ τ_r)
    (hbdd : BddAbove ((fun x ↦ τ_r * x - G.resourcePotential r x) '' Set.Ici 0)) :
    τ_r * x₀ = G.resourcePotential r x₀ + G.resourceConjugate r τ_r ↔ τ_r = G.cost r x₀ := by
  rcases eq_or_lt_of_le hx₀ with rfl | hpos
  · exact ⟨fun heq ↦ le_antisymm (G.dual_le_cost_of_fenchelYoung_eq r le_rfl heq hbdd) hτ₀,
      fun h ↦ by subst h; linarith [G.resourceConjugate_cost r (le_refl 0)]⟩
  · exact G.fenchelYoung_eq_iff_of_pos r hpos hbdd

/-- The equilibrium resource cost vector `G.eqResourceCost μ` is dual-feasible. -/
theorem isDualFeasible_eqResourceCost [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) :
    G.IsDualFeasible (G.eqResourceCost μ) := fun r ↦ by
  rw [G.eqResourceCost_def]
  exact G.bddAbove_cost_mul_sub_resourcePotential r (G.eqLoad_nonneg μ r)

/-- For any equilibrium load `x` at demand `μ`, the resource conjugate at `G.eqResourceCost μ r`
equals `G.eqResourceCost μ r * x r - C_r(x r)`. -/
theorem resourceConjugate_eqResourceCost [Finite R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {x : R → ℝ} (hx : G.IsEquilibriumLoad μ x) (r : R) :
    G.resourceConjugate r (G.eqResourceCost μ r) =
      G.eqResourceCost μ r * x r - G.resourcePotential r (x r) := by
  rw [G.eqResourceCost_eq_of_isEquilibriumLoad hx r]
  exact G.resourceConjugate_cost r (hx.nonneg r)

/-- Weak duality inequality between any feasible load `x` and any dual-feasible `τ`:
`-G.fukushimaDual μ τ ≤ G.beckmannPotential x`. -/
theorem neg_fukushimaDual_le_beckmannPotential [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {x : R → ℝ} (hx : G.IsFeasibleLoad μ x)
    {τ : R → ℝ} (hτ : G.IsDualFeasible τ) :
    -G.fukushimaDual μ τ ≤ G.beckmannPotential x := by
  rcases (G.isFeasibleLoad_def μ x).mp hx with ⟨f, hf, rfl⟩
  have hfy : ∑ r : R, (τ r * G.flowLoad f r - G.resourcePotential r (G.flowLoad f r)) ≤
      ∑ r : R, G.resourceConjugate r (τ r) := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    linarith [G.mul_le_resourcePotential_add_resourceConjugate hτ r
      (hf.flowLoad_nonneg r)]
  have hload : ∑ r : R, τ r * G.flowLoad f r =
      ∑ h : H, ∑ s ∈ G.strategies h, f h s * ∑ r ∈ s, τ r := by
    simp_rw [mul_comm (τ _)]
    exact G.sum_load_mul f τ
  have hstrat : ∑ h : H, μ h * G.minStrategyDualCost τ h ≤
      ∑ h : H, ∑ s ∈ G.strategies h, f h s * ∑ r ∈ s, τ r := by
    refine Finset.sum_le_sum fun h _ ↦ ?_
    calc
      μ h * G.minStrategyDualCost τ h
        = (∑ s ∈ G.strategies h, f h s) * G.minStrategyDualCost τ h :=
            by rw [hf.sum_eq h]
      _ = ∑ s ∈ G.strategies h, f h s * G.minStrategyDualCost τ h := Finset.sum_mul _ _ _
      _ ≤ ∑ s ∈ G.strategies h, f h s * ∑ r ∈ s, τ r :=
            Finset.sum_le_sum fun s hs ↦
              mul_le_mul_of_nonneg_left (G.minStrategyDualCost_le_sum τ hs) (hf.nonneg h s)
  rw [fukushimaDual_def, beckmannPotential_def]
  rw [Finset.sum_sub_distrib, hload] at hfy
  linarith

/-- Weak duality for the Fukushima dual program: for any nonnegative demand `μ` and dual-feasible
`τ`, `-G.fukushimaDual μ τ ≤ G.minBeckmannValue μ`. -/
theorem neg_fukushimaDual_le_minBeckmannValue [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) {τ : R → ℝ}
    (hτ : G.IsDualFeasible τ) :
    -G.fukushimaDual μ τ ≤ G.minBeckmannValue μ := by
  rw [G.minBeckmannValue_def]
  exact G.neg_fukushimaDual_le_beckmannPotential (G.isEquilibriumLoad_eqLoad hμ).isFeasibleLoad hτ

/-- Strong duality for the Fukushima dual program: at `τ = G.eqResourceCost μ`, the Fukushima dual
objective equals `-G.minBeckmannValue μ`. -/
theorem fukushimaDual_eqResourceCost [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) :
    G.fukushimaDual μ (G.eqResourceCost μ) = -G.minBeckmannValue μ := by
  have hx := G.isEquilibriumLoad_eqLoad hμ
  have hconj : ∑ r : R, G.resourceConjugate r (G.eqResourceCost μ r) =
      G.socialCost μ - G.minBeckmannValue μ := by
    calc
      ∑ r : R, G.resourceConjugate r (G.eqResourceCost μ r)
        = ∑ r : R, (G.eqResourceCost μ r * G.eqLoad μ r -
            G.resourcePotential r (G.eqLoad μ r)) :=
          Finset.sum_congr rfl fun r _ ↦ G.resourceConjugate_eqResourceCost hx r
      _ = (∑ r : R, G.eqLoad μ r * G.cost r (G.eqLoad μ r)) - G.minBeckmannValue μ := by
          rw [Finset.sum_sub_distrib, G.minBeckmannValue_def, G.beckmannPotential_def]
          refine congrArg₂ Sub.sub (Finset.sum_congr rfl fun r _ ↦ ?_) rfl
          rw [G.eqResourceCost_def, mul_comm]
      _ = G.socialCost μ - G.minBeckmannValue μ := by
          rw [G.socialCost_eq_sum_load_mul_cost hx]
  have hdual_cost : ∑ h : H, μ h * G.minStrategyDualCost (G.eqResourceCost μ) h =
      G.socialCost μ := by
    simp_rw [minStrategyDualCost_eqResourceCost, G.socialCost_def]
  rw [fukushimaDual_def, hconj, hdual_cost]
  ring

/-- The equilibrium resource cost vector `G.eqResourceCost μ` minimizes `G.fukushimaDual μ` over
all dual-feasible vectors `{τ | G.IsDualFeasible τ}`. -/
theorem isMinOn_fukushimaDual_eqResourceCost [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) :
    IsMinOn (G.fukushimaDual μ) {τ : R → ℝ | G.IsDualFeasible τ} (G.eqResourceCost μ) := by
  intro τ hτ
  change G.fukushimaDual μ (G.eqResourceCost μ) ≤ G.fukushimaDual μ τ
  rw [G.fukushimaDual_eqResourceCost hμ]
  linarith [G.neg_fukushimaDual_le_minBeckmannValue hμ hτ]

private theorem fukushimaDual_zero_gap_split [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) {τ : R → ℝ} (hτ : G.IsDualFeasible τ)
    (hmin : IsMinOn (G.fukushimaDual μ) {τ' : R → ℝ | G.IsDualFeasible τ'} τ) :
    (∀ r : R, τ r * G.flowLoad f r =
        G.resourcePotential r (G.flowLoad f r) + G.resourceConjugate r (τ r)) ∧
      (∀ h : H, ∀ s ∈ G.strategies h, 0 < f h s →
        (∑ r ∈ s, τ r) = G.minStrategyDualCost τ h) := by
  have hμ : IsDemand μ := hf.isFeasibleFlow.isDemand
  have hx : G.IsEquilibriumLoad μ (G.flowLoad f) := (G.isEquilibriumLoad_def _ _).mpr ⟨f, hf, rfl⟩
  have hval : G.fukushimaDual μ τ = -G.beckmannPotential (G.flowLoad f) := by
    have hle₁ : G.fukushimaDual μ τ ≤ G.fukushimaDual μ (G.eqResourceCost μ) :=
      hmin (G.isDualFeasible_eqResourceCost μ)
    rw [G.fukushimaDual_eqResourceCost hμ, G.minBeckmannValue_eq_of_isEquilibriumLoad hx] at hle₁
    linarith [G.neg_fukushimaDual_le_beckmannPotential hx.isFeasibleLoad hτ]
  let A : R → ℝ := fun r ↦
    G.resourcePotential r (G.flowLoad f r) + G.resourceConjugate r (τ r) - τ r * G.flowLoad f r
  let B : H → ℝ := fun h ↦
    ∑ s ∈ G.strategies h, f h s * ((∑ r ∈ s, τ r) - G.minStrategyDualCost τ h)
  have hA_nn : ∀ r ∈ (Finset.univ : Finset R), 0 ≤ A r := fun r _ ↦ by
    dsimp [A]
    linarith [G.mul_le_resourcePotential_add_resourceConjugate hτ r
      (hf.isFeasibleFlow.flowLoad_nonneg r)]
  have hB_inner_nn : ∀ h : H, ∀ s ∈ G.strategies h,
      0 ≤ f h s * ((∑ r ∈ s, τ r) - G.minStrategyDualCost τ h) :=
    fun h s hs ↦ mul_nonneg (hf.isFeasibleFlow.nonneg h s)
      (sub_nonneg.mpr (G.minStrategyDualCost_le_sum τ hs))
  have hB_nn : ∀ h ∈ (Finset.univ : Finset H), 0 ≤ B h :=
    fun h _ ↦ Finset.sum_nonneg (hB_inner_nn h)
  have hload : ∑ r : R, τ r * G.flowLoad f r =
      ∑ h : H, ∑ s ∈ G.strategies h, f h s * ∑ r ∈ s, τ r := by
    simp_rw [mul_comm (τ _)]
    exact G.sum_load_mul f τ
  have hB_sum : ∑ h : H, B h =
      (∑ r : R, τ r * G.flowLoad f r) - ∑ h : H, μ h * G.minStrategyDualCost τ h := by
    rw [hload, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    dsimp [B]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hf.isFeasibleFlow.sum_eq h]
  have hAB_zero : (∑ r : R, A r) + (∑ h : H, B h) = 0 := by
    have hA_sum : ∑ r : R, A r =
        G.beckmannPotential (G.flowLoad f) + (∑ r : R, G.resourceConjugate r (τ r)) -
          ∑ r : R, τ r * G.flowLoad f r := by
      dsimp [A]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, G.beckmannPotential_def]
    rw [hA_sum, hB_sum]
    have hfuk := G.fukushimaDual_def μ τ
    linarith
  have hsumA_nn : 0 ≤ ∑ r : R, A r := Finset.sum_nonneg hA_nn
  have hsumB_nn : 0 ≤ ∑ h : H, B h := Finset.sum_nonneg hB_nn
  have hA_zero : ∑ r : R, A r = 0 := by linarith
  have hB_zero : ∑ h : H, B h = 0 := by linarith
  refine ⟨fun r ↦ ?_, fun h s hs hpos ↦ ?_⟩
  · have hr := (Finset.sum_eq_zero_iff_of_nonneg hA_nn).mp hA_zero r (Finset.mem_univ r)
    dsimp [A] at hr
    linarith
  · have hh := (Finset.sum_eq_zero_iff_of_nonneg hB_nn).mp hB_zero h (Finset.mem_univ h)
    have hs_zero := (Finset.sum_eq_zero_iff_of_nonneg (hB_inner_nn h)).mp hh s hs
    have hsub : (∑ r ∈ s, τ r) - G.minStrategyDualCost τ h = 0 :=
      (mul_eq_zero.mp hs_zero).resolve_left hpos.ne'
    exact sub_eq_zero.mp hsub

/-- Uniqueness of optimal Fukushima dual variables on positive-load resources: for any dual
minimizer `τ` over `{τ' | G.IsDualFeasible τ'}` and any equilibrium load `x` at demand `μ`, every
resource `r` with `0 < x r` satisfies `τ r = G.eqResourceCost μ r` unconditionally. -/
theorem eq_eqResourceCost_of_fukushimaDual_min_of_pos [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {x : R → ℝ} (hx : G.IsEquilibriumLoad μ x)
    {τ : R → ℝ} (hτ : G.IsDualFeasible τ)
    (hmin : IsMinOn (G.fukushimaDual μ) {τ' : R → ℝ | G.IsDualFeasible τ'} τ)
    {r : R} (hpos : 0 < x r) :
    τ r = G.eqResourceCost μ r := by
  rcases (G.isEquilibriumLoad_def μ x).mp hx with ⟨f, hf, rfl⟩
  have hfy := (G.fukushimaDual_zero_gap_split hf hτ hmin).1 r
  rw [G.eqResourceCost_eq_of_isWardropEquilibrium hf r]
  exact (G.fenchelYoung_eq_iff_of_pos r hpos (hτ r)).mp hfy

/-- At every Fukushima dual minimizer `τ` over `{τ' | G.IsDualFeasible τ'}` and every commodity `h`
with positive demand `0 < μ h`, the minimum strategy dual cost `Θ_h(τ)` equals the equilibrium
commodity cost `G.eqCost μ h`. -/
theorem minStrategyDualCost_eq_eqCost_of_isMinOn [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) {τ : R → ℝ}
    (hτ : G.IsDualFeasible τ)
    (hmin : IsMinOn (G.fukushimaDual μ) {τ' : R → ℝ | G.IsDualFeasible τ'} τ)
    {h : H} (hpos : 0 < μ h) :
    G.minStrategyDualCost τ h = G.eqCost μ h := by
  obtain ⟨f, hf⟩ := G.exists_isWardropEquilibrium hμ
  have hsum := hf.isFeasibleFlow.sum_eq h
  obtain ⟨s, hs, hs_pos⟩ : ∃ s ∈ G.strategies h, 0 < f h s := by
    by_contra! hle
    have hnp : ∑ s ∈ G.strategies h, f h s ≤ 0 := Finset.sum_nonpos hle
    linarith
  have hsplit := G.fukushimaDual_zero_gap_split hf hτ hmin
  have hθ : G.minStrategyDualCost τ h = ∑ r ∈ s, τ r := (hsplit.2 h s hs hs_pos).symm
  have hactive : G.eqCost μ h = ∑ r ∈ s, G.eqResourceCost μ r := by
    rw [G.sum_eqResourceCost_eq_strategyCost hf s]
    exact (G.strategyCost_eq_eqCost_of_pos hf hs hs_pos).symm
  rw [hθ, hactive]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hload_pos : 0 < G.flowLoad f r := by
    rw [G.flowLoad_def]
    have hterm_le : f h s ≤ ∑ s' ∈ G.strategies h, if r ∈ s' then f h s' else 0 := by
      have hsingle := Finset.single_le_sum
        (f := fun s' ↦ if r ∈ s' then f h s' else 0)
        (fun s' _ ↦ by split_ifs <;> [exact hf.isFeasibleFlow.nonneg h s'; exact le_rfl]) hs
      simpa [hr] using hsingle
    have houter_le :
        (∑ s' ∈ G.strategies h, if r ∈ s' then f h s' else 0) ≤
          ∑ h' : H, ∑ s' ∈ G.strategies h', if r ∈ s' then f h' s' else 0 :=
      Finset.single_le_sum
        (f := fun h' ↦ ∑ s' ∈ G.strategies h', if r ∈ s' then f h' s' else 0)
        (fun h' _ ↦ Finset.sum_nonneg fun s' _ ↦ by
          split_ifs <;> [exact hf.isFeasibleFlow.nonneg h' s'; exact le_rfl])
        (Finset.mem_univ h)
    exact hs_pos.trans_le (hterm_le.trans houter_le)
  exact G.eq_eqResourceCost_of_fukushimaDual_min_of_pos
    ((G.isEquilibriumLoad_def _ _).mpr ⟨f, hf, rfl⟩) hτ hmin hload_pos

/-- Normalized strategy weights `α^h_s` for Remark 30: equal to
`f h s / μ h` when `0 < μ h`, and concentrated on an active strategy in `G.activeStrategies μ h`
when `μ h = 0`. -/
noncomputable def strategyNormalizedWeights [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (f : H → Finset R → ℝ)
    (h : H) (s : Finset R) : ℝ :=
  if 0 < μ h then f h s / μ h
  else if s = (G.activeStrategies_nonempty μ h).choose then 1 else 0

theorem strategyNormalizedWeights_def [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) (μ : H → ℝ) (f : H → Finset R → ℝ) (h : H) (s : Finset R) :
    G.strategyNormalizedWeights μ f h s =
      if 0 < μ h then f h s / μ h
      else if s = (G.activeStrategies_nonempty μ h).choose then 1 else 0 := by rfl

theorem strategyNormalizedWeights_of_pos [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ} {h : H}
    (hpos : 0 < μ h) (s : Finset R) :
    G.strategyNormalizedWeights μ f h s = f h s / μ h := by
  rw [G.strategyNormalizedWeights_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hpos)

theorem strategyNormalizedWeights_nonneg [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsFeasibleFlow μ f) (h : H) (s : Finset R) :
    0 ≤ G.strategyNormalizedWeights μ f h s := by
  rw [G.strategyNormalizedWeights_def]
  split_ifs
  · exact div_nonneg (hf.nonneg h s) (hf.isDemand.nonneg h)
  · exact zero_le_one
  · exact le_rfl

theorem sum_strategyNormalizedWeights_eq_one [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsFeasibleFlow μ f) (h : H) :
    ∑ s ∈ G.strategies h, G.strategyNormalizedWeights μ f h s = 1 := by
  simp_rw [strategyNormalizedWeights_def]
  by_cases hpos : 0 < μ h
  · have hite : ∀ s, (if 0 < μ h then f h s / μ h
        else if s = (G.activeStrategies_nonempty μ h).choose then 1 else 0) = f h s / μ h :=
      fun s ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hpos)
    simp_rw [hite, ← Finset.sum_div, hf.sum_eq h]
    exact div_self hpos.ne'
  · have hmem : (G.activeStrategies_nonempty μ h).choose ∈ G.strategies h :=
      G.activeStrategies_subset_strategies μ h (G.activeStrategies_nonempty μ h).choose_spec
    have hite : ∀ s, (if 0 < μ h then f h s / μ h
        else if s = (G.activeStrategies_nonempty μ h).choose then 1 else 0) =
        if s = (G.activeStrategies_nonempty μ h).choose then 1 else 0 :=
      fun s ↦ ite_eq_right_iff.mpr fun hlt ↦ False.elim (hpos hlt)
    simp_rw [hite, Finset.sum_ite_eq', hmem, ite_true]

theorem mem_activeStrategies_of_strategyNormalizedWeights_pos [Finite R] [Fintype H]
    [DecidableEq R] (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) {h : H} {s : Finset R} (hs : s ∈ G.strategies h)
    (hpos : 0 < G.strategyNormalizedWeights μ f h s) :
    s ∈ G.activeStrategies μ h := by
  rw [strategyNormalizedWeights_def] at hpos
  by_cases hμ : 0 < μ h
  · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hμ)] at hpos
    have hfs : 0 < f h s := by
      by_contra hle
      have hdiv : f h s / μ h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hμ.le
      linarith
    exact G.mem_activeStrategies_of_pos hf hs hfs
  · rw [ite_eq_right_iff.mpr fun hlt ↦ False.elim (hμ hlt)] at hpos
    have hch : s = (G.activeStrategies_nonempty μ h).choose := by
      by_contra hne
      rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (hne heq)] at hpos
      exact lt_irrefl (0 : ℝ) hpos
    rw [hch]
    exact (G.activeStrategies_nonempty μ h).choose_spec

/-- Remark 30: convex decomposition of an equilibrium resource load in
terms of commodity demands and normalized strategy indicator vectors. -/
theorem flowLoad_eq_sum_demand_smul_strategyNormalizedWeights [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsFeasibleFlow μ f) :
    G.flowLoad f =
      ∑ h : H, μ h • ∑ s ∈ G.strategies h,
        G.strategyNormalizedWeights μ f h s • strategyIndicator s := by
  ext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [G.flowLoad_eq_sum_strategyIndicator f r]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_assoc]
  refine congrArg₂ Mul.mul ?_ rfl
  by_cases hpos : 0 < μ h
  · rw [G.strategyNormalizedWeights_of_pos hpos, mul_div_cancel₀ _ hpos.ne']
  · have hμ0 : μ h = 0 := le_antisymm (not_lt.mp hpos) (hf.isDemand.nonneg h)
    have hf0 : f h s = 0 := le_antisymm ((hf.le_demand h s).trans hμ0.le) (hf.nonneg h s)
    rw [hμ0, zero_mul, hf0]

/-- Remark 30: the concave superdifferential of `τ ↦ Θ_h(τ)` equals
the convex hull of the indicator vectors `η^s` of strategies `s ∈ S^h` attaining
`∑_{r ∈ s} τ_r = Θ_h(τ)`. -/
theorem concaveSuperdifferential_minStrategyDualCost [Fintype R] [DecidableEq R]
    (G : CongestionGame R H) (h : H) (τ : R → ℝ) :
    concaveSuperdifferential (fun τ' ↦ G.minStrategyDualCost τ' h) τ =
      convexHull ℝ (strategyIndicator ''
        {s ∈ G.strategies h | (∑ r ∈ s, τ r) = G.minStrategyDualCost τ h}) := by
  let S₀ : Finset (Finset R) :=
    {s ∈ G.strategies h | (∑ r ∈ s, τ r) = G.minStrategyDualCost τ h}
  have hS₀_set :
      {s | s ∈ G.strategies h ∧ (∑ r ∈ s, τ r) = G.minStrategyDualCost τ h} =
        (S₀ : Set (Finset R)) := by
    ext s
    simp [S₀]
  rw [hS₀_set]
  apply Set.Subset.antisymm
  · intro g hg
    by_contra hg_not
    have hK_fin : (strategyIndicator '' (S₀ : Set (Finset R))).Finite :=
      S₀.finite_toSet.image strategyIndicator
    have hK_closed : IsClosed (convexHull ℝ (strategyIndicator '' (S₀ : Set (Finset R)))) :=
      (hK_fin.isCompact_convexHull ℝ).isClosed
    have hK_conv : Convex ℝ (convexHull ℝ (strategyIndicator '' (S₀ : Set (Finset R)))) :=
      convex_convexHull ℝ _
    obtain ⟨φ, u, hφg, hφK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hg_not
    let d : R → ℝ := fun r ↦ φ (Pi.single r (1 : ℝ))
    have hφ_eq : ∀ v : R → ℝ, φ v = ∑ r : R, v r * d r := fun v ↦ by
      have hv : v = ∑ r : R, v r • Pi.single r (1 : ℝ) := by
        ext r'
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, smul_eq_mul, d]
    have hφ_ind : ∀ s : Finset R, φ (strategyIndicator s) = ∑ r ∈ s, d r := fun s ↦ by
      rw [hφ_eq, sum_strategyIndicator_mul]
    let S₁ : Finset (Finset R) := (G.strategies h).filter (fun s ↦ s ∉ S₀)
    let M : ℝ := |u| + (∑ r : R, |d r|) + 1
    have hM_pos : 0 < M := by
      have hsum_nn : 0 ≤ ∑ r : R, |d r| := Finset.sum_nonneg fun r _ ↦ abs_nonneg _
      have hu_nn : 0 ≤ |u| := abs_nonneg u
      dsimp [M]
      linarith
    have hex_t : ∃ t : ℝ, 0 < t ∧
        ∀ s ∈ G.strategies h,
          G.minStrategyDualCost τ h + t * u ≤ ∑ r ∈ s, (τ + t • d) r := by
      by_cases hS₁ : S₁.Nonempty
      · have hs_gap : ∀ s ∈ S₁, 0 < (∑ r ∈ s, τ r) - G.minStrategyDualCost τ h := by
          intro s hs
          have hmem : s ∈ G.strategies h := (Finset.mem_filter.mp hs).1
          have hnot : s ∉ S₀ := (Finset.mem_filter.mp hs).2
          have hle : G.minStrategyDualCost τ h ≤ ∑ r ∈ s, τ r :=
            G.minStrategyDualCost_le_sum τ hmem
          have hne : (∑ r ∈ s, τ r) ≠ G.minStrategyDualCost τ h := fun heq ↦
            hnot (Finset.mem_filter.mpr ⟨hmem, heq⟩)
          exact sub_pos.mpr (lt_of_le_of_ne hle hne.symm)
        let Δ : ℝ := S₁.inf' hS₁ (fun s ↦ (∑ r ∈ s, τ r) - G.minStrategyDualCost τ h)
        have hΔ_pos : 0 < Δ := (Finset.lt_inf'_iff hS₁).mpr hs_gap
        refine ⟨Δ / M, div_pos hΔ_pos hM_pos, fun s hs ↦ ?_⟩
        have hsum_lin : ∑ r ∈ s, (τ + (Δ / M) • d) r =
            (∑ r ∈ s, τ r) + (Δ / M) * ∑ r ∈ s, d r := by
          simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        rw [hsum_lin]
        by_cases hs₀ : s ∈ S₀
        · have hτs : (∑ r ∈ s, τ r) = G.minStrategyDualCost τ h := (Finset.mem_filter.mp hs₀).2
          have hu_lt : u < ∑ r ∈ s, d r := by
            rw [← hφ_ind]
            exact hφK _ (subset_convexHull ℝ _ ⟨s, hs₀, rfl⟩)
          rw [hτs]
          nlinarith [div_pos hΔ_pos hM_pos]
        · have hs₁ : s ∈ S₁ := Finset.mem_filter.mpr ⟨hs, hs₀⟩
          have hΔ_le : Δ ≤ (∑ r ∈ s, τ r) - G.minStrategyDualCost τ h := Finset.inf'_le _ hs₁
          have hsub_le_M : u - ∑ r ∈ s, d r ≤ M := by
            have h1 : u ≤ |u| := le_abs_self u
            have h2 : -(∑ r ∈ s, d r) ≤ ∑ r : R, |d r| := by
              calc
                -(∑ r ∈ s, d r) = ∑ r ∈ s, (-d r) := by rw [Finset.sum_neg_distrib]
                _ ≤ ∑ r ∈ s, |d r| := Finset.sum_le_sum fun r _ ↦ neg_le_abs (d r)
                _ ≤ ∑ r : R, |d r| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
                    (fun r _ _ ↦ abs_nonneg (d r))
            dsimp [M]
            linarith
          have htM : (Δ / M) * (u - ∑ r ∈ s, d r) ≤ Δ := by
            calc
              (Δ / M) * (u - ∑ r ∈ s, d r) ≤ (Δ / M) * M :=
                mul_le_mul_of_nonneg_left hsub_le_M (div_nonneg hΔ_pos.le hM_pos.le)
              _ = Δ := div_mul_cancel₀ Δ hM_pos.ne'
          linarith
      · refine ⟨1, zero_lt_one, fun s hs ↦ ?_⟩
        have hs₀ : s ∈ S₀ := by
          by_contra hnot
          exact hS₁ ⟨s, Finset.mem_filter.mpr ⟨hs, hnot⟩⟩
        have hτs : (∑ r ∈ s, τ r) = G.minStrategyDualCost τ h := (Finset.mem_filter.mp hs₀).2
        have hu_lt : u < ∑ r ∈ s, d r := by
          rw [← hφ_ind]
          exact hφK _ (subset_convexHull ℝ _ ⟨s, hs₀, rfl⟩)
        have hsum_lin : ∑ r ∈ s, (τ + (1 : ℝ) • d) r = (∑ r ∈ s, τ r) + ∑ r ∈ s, d r := by
          simp_rw [Pi.add_apply, one_smul, Finset.sum_add_distrib]
        rw [hsum_lin, hτs, one_mul]
        linarith
    obtain ⟨t, ht_pos, hlb⟩ := hex_t
    have hΘ_lb : G.minStrategyDualCost τ h + t * u ≤ G.minStrategyDualCost (τ + t • d) h := by
      rw [G.minStrategyDualCost_def]
      exact (Finset.le_inf'_iff _ _).mpr hlb
    have hsuper := (mem_concaveSuperdifferential_iff _ τ g).mp hg (τ + t • d)
    have hrhs : ∑ r : R, ((τ + t • d) r - τ r) * g r = t * φ g := by
      rw [hφ_eq g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
      ring
    rw [hrhs] at hsuper
    have hle_t : t * u ≤ t * φ g := by linarith
    have hu_le : u ≤ φ g := le_of_mul_le_mul_left hle_t ht_pos
    linarith
  · refine convexHull_min ?_ (convex_concaveSuperdifferential _ τ)
    rintro _ ⟨s, hs₀, rfl⟩ τ'
    have hs : s ∈ G.strategies h := (Finset.mem_filter.mp hs₀).1
    have hτs : (∑ r ∈ s, τ r) = G.minStrategyDualCost τ h := (Finset.mem_filter.mp hs₀).2
    have hle : G.minStrategyDualCost τ' h ≤ ∑ r ∈ s, τ' r := G.minStrategyDualCost_le_sum τ' hs
    have hsum : ∑ r : R, (τ' r - τ r) * strategyIndicator s r =
        (∑ r ∈ s, τ' r) - ∑ r ∈ s, τ r := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, sum_mul_strategyIndicator]
    rw [hsum, hτs]
    linarith

/-- For each commodity `h`, the convex combination `∑_{s ∈ S^h} α^h_s η^s` belongs to the concave
superdifferential `∂Θ_h(τ̂)` at the equilibrium resource costs `τ̂ = G.eqResourceCost μ`. -/
theorem sum_strategyNormalizedWeights_mem_concaveSuperdifferential [Fintype R] [Fintype H]
    [DecidableEq R] (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) (h : H) :
    (∑ s ∈ G.strategies h, G.strategyNormalizedWeights μ f h s • strategyIndicator s) ∈
      concaveSuperdifferential (fun τ' ↦ G.minStrategyDualCost τ' h) (G.eqResourceCost μ) := by
  intro τ'
  have hsum1 := G.sum_strategyNormalizedWeights_eq_one hf.isFeasibleFlow h
  have hΘ_eq : G.minStrategyDualCost (G.eqResourceCost μ) h = G.eqCost μ h :=
    G.minStrategyDualCost_eqResourceCost μ h
  have hterm : ∀ s ∈ G.strategies h,
      G.strategyNormalizedWeights μ f h s * (G.minStrategyDualCost τ' h - G.eqCost μ h) ≤
        G.strategyNormalizedWeights μ f h s *
          ∑ r : R, (τ' r - G.eqResourceCost μ r) * strategyIndicator s r := by
    intro s hs
    have hnn : 0 ≤ G.strategyNormalizedWeights μ f h s :=
      G.strategyNormalizedWeights_nonneg hf.isFeasibleFlow h s
    rcases eq_or_lt_of_le hnn with hzero | hpos
    · rw [← hzero, zero_mul, zero_mul]
    · have hact : s ∈ G.activeStrategies μ h :=
        G.mem_activeStrategies_of_strategyNormalizedWeights_pos hf hs hpos
      have hcost : ∑ r ∈ s, G.eqResourceCost μ r = G.eqCost μ h :=
        ((G.mem_activeStrategies_iff μ h s).mp hact).2
      have hle : G.minStrategyDualCost τ' h ≤ ∑ r ∈ s, τ' r := G.minStrategyDualCost_le_sum τ' hs
      have hind : ∑ r : R, (τ' r - G.eqResourceCost μ r) * strategyIndicator s r =
          (∑ r ∈ s, τ' r) - ∑ r ∈ s, G.eqResourceCost μ r := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, sum_mul_strategyIndicator]
      refine mul_le_mul_of_nonneg_left ?_ hnn
      rw [hind, hcost]
      linarith
  have hsum_le := Finset.sum_le_sum hterm
  have hlhs : ∑ s ∈ G.strategies h,
      G.strategyNormalizedWeights μ f h s * (G.minStrategyDualCost τ' h - G.eqCost μ h) =
      G.minStrategyDualCost τ' h - G.minStrategyDualCost (G.eqResourceCost μ) h := by
    rw [← Finset.sum_mul, hsum1, one_mul, hΘ_eq]
  have hrhs : ∑ s ∈ G.strategies h,
      G.strategyNormalizedWeights μ f h s *
        ∑ r : R, (τ' r - G.eqResourceCost μ r) * strategyIndicator s r =
      ∑ r : R, (τ' r - G.eqResourceCost μ r) *
        (∑ s ∈ G.strategies h, G.strategyNormalizedWeights μ f h s • strategyIndicator s) r := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [← hlhs, ← hrhs]
  exact hsum_le

/-- Remark 30: every Wardrop equilibrium load `x̂ = G.flowLoad f` decomposes
as `∑_{h ∈ H} μ^h g^h` with each `g^h ∈ ∂Θ_h(G.eqResourceCost μ)`. -/
theorem flowLoad_mem_sum_smul_concaveSuperdifferential [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) :
    ∃ g : H → R → ℝ,
      (∀ h, g h ∈ concaveSuperdifferential (fun τ' ↦ G.minStrategyDualCost τ' h)
        (G.eqResourceCost μ)) ∧
      G.flowLoad f = ∑ h : H, μ h • g h :=
  ⟨fun h ↦ ∑ s ∈ G.strategies h, G.strategyNormalizedWeights μ f h s • strategyIndicator s,
    fun h ↦ G.sum_strategyNormalizedWeights_mem_concaveSuperdifferential hf h,
    G.flowLoad_eq_sum_demand_smul_strategyNormalizedWeights hf.isFeasibleFlow⟩

/-- Equivalently, the equilibrium load belongs to the concave superdifferential of
`τ ↦ ∑_{h ∈ H} μ^h Θ_h(τ)` at `τ̂ = G.eqResourceCost μ`. -/
theorem flowLoad_mem_concaveSuperdifferential_sum_minStrategyDualCost [Fintype R] [Fintype H]
    [DecidableEq R] (G : CongestionGame R H) {μ : H → ℝ} {f : H → Finset R → ℝ}
    (hf : G.IsWardropEquilibrium μ f) :
    G.flowLoad f ∈ concaveSuperdifferential
      (fun τ' ↦ ∑ h : H, μ h * G.minStrategyDualCost τ' h) (G.eqResourceCost μ) := fun τ' ↦ by
  have hsub := G.minStrategyDualCost_sub_le_sum_flowLoad hf τ'
  simpa only [mul_comm (G.flowLoad f _)] using hsub

section ClassicalSubdifferential

attribute [local instance] Classical.propDecidable

private theorem mem_subdifferential_if_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    {P : E → Prop} [DecidablePred P] {u : E → ℝ} {x : E} {y : F} (hx : P x) :
    y ∈ TauCeti.subdifferential B (fun z ↦ if P z then (u z : EReal) else ⊤) x ↔
      ∀ x', P x' → u x + B (x' - x) y ≤ u x' :=
  @TauCeti.mem_subdifferential_ite_iff E F _ _ _ _ B x y {z | P z} ‹DecidablePred P› u hx

/-- Subgradient characterization of the Fenchel conjugate sum `Φ^*(τ) = ∑_{r ∈ R} C_r^*(τ_r)` at
`τ_r = c_r(x_r)` for any nonnegative load vector `x ≥ 0`: `x ∈ ∂Φ^*(τ)` via
`TauCeti.subdifferential`. -/
theorem mem_subdifferential_sumResourceConjugate_of_nonneg [Fintype R] (G : CongestionGame R H)
    {x : R → ℝ} (hx : ∀ r, 0 ≤ x r) :
    x ∈ TauCeti.subdifferential (strategyDualPairing R)
      (fun τ ↦ if G.IsDualFeasible τ
        then ((∑ r : R, G.resourceConjugate r (τ r) : ℝ) : EReal) else ⊤)
      (fun r ↦ G.cost r (x r)) := by
  have hmem : G.IsDualFeasible (fun r ↦ G.cost r (x r)) := fun r ↦
    G.bddAbove_cost_mul_sub_resourcePotential r (hx r)
  rw [mem_subdifferential_if_iff (B := strategyDualPairing R) hmem]
  intro τ' hτ'
  rw [strategyDualPairing_apply]
  simp only [Pi.sub_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [G.resourceConjugate_cost r (hx r)]
  linarith [G.mul_le_resourcePotential_add_resourceConjugate hτ' r (hx r)]

/-- Remark 30: any equilibrium load `x` at demand `μ` belongs to the
subdifferential `∂Φ^*(τ̂)` at `τ̂ = G.eqResourceCost μ` via `TauCeti.subdifferential`. -/
theorem flowLoad_mem_subdifferential_sumResourceConjugate [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} {x : R → ℝ} (hx : G.IsEquilibriumLoad μ x) :
    x ∈ TauCeti.subdifferential (strategyDualPairing R)
      (fun τ ↦ if G.IsDualFeasible τ
        then ((∑ r : R, G.resourceConjugate r (τ r) : ℝ) : EReal) else ⊤)
      (G.eqResourceCost μ) := by
  have heq : G.eqResourceCost μ = fun r ↦ G.cost r (x r) := by
    ext r
    exact G.eqResourceCost_eq_of_isEquilibriumLoad hx r
  rw [heq]
  exact G.mem_subdifferential_sumResourceConjugate_of_nonneg hx.nonneg

/-- Remark 30: on the dual-feasible domain `{τ | G.IsDualFeasible τ}`, zero
subgradient optimality `0 ∈ ∂Ψ(τ)` for the Fukushima dual `Ψ` via `TauCeti.subdifferential` is
equivalent to minimizing `G.fukushimaDual μ` over dual-feasible vectors. -/
theorem zero_mem_subdifferential_fukushimaDual_iff_isMinOn [Fintype R] [Fintype H]
    (G : CongestionGame R H) (μ : H → ℝ) {τ : R → ℝ} (hτ : G.IsDualFeasible τ) :
    (0 : R → ℝ) ∈ TauCeti.subdifferential (strategyDualPairing R)
      (fun τ' ↦ if G.IsDualFeasible τ' then ((G.fukushimaDual μ τ' : ℝ) : EReal) else ⊤) τ ↔
      IsMinOn (G.fukushimaDual μ) {τ' : R → ℝ | G.IsDualFeasible τ'} τ := by
  rw [mem_subdifferential_if_iff (B := strategyDualPairing R) hτ]
  change (∀ τ', G.IsDualFeasible τ' →
      G.fukushimaDual μ τ + strategyDualPairing R (τ' - τ) 0 ≤ G.fukushimaDual μ τ') ↔
    IsMinOn (G.fukushimaDual μ) {τ' : R → ℝ | G.IsDualFeasible τ'} τ
  refine forall₂_congr fun τ' _ ↦ ?_
  simp [strategyDualPairing_apply]

/-- Remark 30: combining `x̂ ∈ ∂Φ^*(τ̂)` and `x̂ ∈ ∂(∑_h μ^h Θ_h)(τ̂)` yields
the first-order Fukushima dual optimality condition `0 ∈ ∂Ψ(τ̂)` via `TauCeti.subdifferential`. -/
theorem zero_mem_subdifferential_fukushimaDual [Fintype R] [Fintype H] [DecidableEq R]
    (G : CongestionGame R H) {μ : H → ℝ} (hμ : IsDemand μ) :
    (0 : R → ℝ) ∈ TauCeti.subdifferential (strategyDualPairing R)
      (fun τ' ↦ if G.IsDualFeasible τ' then ((G.fukushimaDual μ τ' : ℝ) : EReal) else ⊤)
      (G.eqResourceCost μ) := by
  obtain ⟨f, hf⟩ := G.exists_isWardropEquilibrium hμ
  have hload : G.IsEquilibriumLoad μ (G.flowLoad f) :=
    (G.isEquilibriumLoad_def μ (G.flowLoad f)).mpr ⟨f, hf, rfl⟩
  have hΦ := G.flowLoad_mem_subdifferential_sumResourceConjugate hload
  have hΘ := (mem_concaveSuperdifferential_iff_mem_subdifferential_neg
    (fun τ' ↦ ∑ h : H, μ h * G.minStrategyDualCost τ' h) (G.eqResourceCost μ)
    (G.flowLoad f)).mp (G.flowLoad_mem_concaveSuperdifferential_sum_minStrategyDualCost hf)
  have hmem : G.IsDualFeasible (G.eqResourceCost μ) := G.isDualFeasible_eqResourceCost μ
  rw [mem_subdifferential_if_iff (B := strategyDualPairing R) hmem] at hΦ
  rw [TauCeti.mem_subdifferential_coe_iff] at hΘ
  rw [mem_subdifferential_if_iff (B := strategyDualPairing R) hmem]
  intro τ' hτ'
  have h1 := hΦ τ' hτ'
  have h2 := hΘ τ'
  simp only [strategyDualPairing_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
    mul_neg, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib] at h1 h2 ⊢
  rw [G.fukushimaDual_def, G.fukushimaDual_def]
  linarith

end ClassicalSubdifferential

end CongestionGame

export CongestionGame (
  hasDerivWithinAt_minBeckmannValue
  hasDerivAt_minBeckmannValue
  hasDerivAt_minBeckmannValue_line
  IsDualFeasible
  isDualFeasible_def
  resourceConjugate
  resourceConjugate_def
  minStrategyDualCost
  minStrategyDualCost_def
  minStrategyDualCost_le_sum
  minStrategyDualCost_eqResourceCost
  concaveOn_minStrategyDualCost
  flowLoad_eq_sum_strategyIndicator
  minStrategyDualCost_sub_le_sum_flowLoad
  fukushimaDual
  fukushimaDual_def
  resourceConjugate_nonneg
  mul_le_resourcePotential_add_resourceConjugate
  bddAbove_cost_mul_sub_resourcePotential
  resourceConjugate_cost
  dual_le_cost_of_fenchelYoung_eq
  fenchelYoung_eq_iff_of_pos
  fenchelYoung_eq_iff_of_cost_zero_le
  isDualFeasible_eqResourceCost
  resourceConjugate_eqResourceCost
  neg_fukushimaDual_le_beckmannPotential
  neg_fukushimaDual_le_minBeckmannValue
  fukushimaDual_eqResourceCost
  isMinOn_fukushimaDual_eqResourceCost
  eq_eqResourceCost_of_fukushimaDual_min_of_pos
  minStrategyDualCost_eq_eqCost_of_isMinOn
  strategyNormalizedWeights
  strategyNormalizedWeights_def
  strategyNormalizedWeights_of_pos
  strategyNormalizedWeights_nonneg
  sum_strategyNormalizedWeights_eq_one
  mem_activeStrategies_of_strategyNormalizedWeights_pos
  flowLoad_eq_sum_demand_smul_strategyNormalizedWeights
  concaveSuperdifferential_minStrategyDualCost
  sum_strategyNormalizedWeights_mem_concaveSuperdifferential
  flowLoad_mem_sum_smul_concaveSuperdifferential
  flowLoad_mem_concaveSuperdifferential_sum_minStrategyDualCost
  mem_subdifferential_sumResourceConjugate_of_nonneg
  flowLoad_mem_subdifferential_sumResourceConjugate
  zero_mem_subdifferential_fukushimaDual_iff_isMinOn
  zero_mem_subdifferential_fukushimaDual
)

/-! ### Social Cost Paradox on Fisk's Network (Section 2, Line 1002) -/

private noncomputable def fiskSocialFlow1 (h : Fin 3) (s : Finset (Fin 3)) : ℝ :=
  match h with
  | 0 => 0
  | 1 => if s = {1} then 100 else 0
  | 2 => if s = {0, 1} then 20 / 3 else if s = {2} then 70 / 3 else 0

private def fiskSocialFlow2 (h : Fin 3) (s : Finset (Fin 3)) : ℝ :=
  match h with
  | 0 => if s = {0} then 20 else 0
  | 1 => if s = {1} then 100 else 0
  | 2 => if s = {2} then 30 else 0

private theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem pair01_ne_two : ({0, 1} : Finset (Fin 3)) ≠ {2} := by decide

private theorem two_ne_pair01 : ({2} : Finset (Fin 3)) ≠ {0, 1} := by decide

private theorem fiskSocialFlow1_flowLoad :
    fiskGame.flowLoad fiskSocialFlow1 = ![20 / 3, 320 / 3, 70 / 3] := by
  ext r
  revert r
  refine fin3_all ?_ ?_ ?_ <;>
    rw [fiskGame.flowLoad_def, Fin.sum_univ_three] <;>
    simp [fiskSocialFlow1, pair01_ne_two, two_ne_pair01]
  norm_num

private theorem fiskSocialFlow2_flowLoad :
    fiskGame.flowLoad fiskSocialFlow2 = ![20, 100, 30] := by
  ext r
  revert r
  refine fin3_all ?_ ?_ ?_ <;>
    rw [fiskGame.flowLoad_def, Fin.sum_univ_three] <;>
    simp [fiskSocialFlow2, pair01_ne_two]

private theorem fiskSocialFlow1_isWardropEquilibrium :
    fiskGame.IsWardropEquilibrium ![0, 100, 30] fiskSocialFlow1 := by
  have hwith : fiskGame.IsWardropEquilibriumWith ![0, 100, 30] fiskSocialFlow1
      ![20 / 3, 320 / 3, 340 / 3] := by
    rw [fiskGame.isWardropEquilibriumWith_def, fiskGame.isFeasibleFlow_def]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · refine fin3_all (fun _ ↦ le_rfl) ?_ ?_ <;>
        intro s <;> dsimp [fiskSocialFlow1] <;> split_ifs <;> norm_num
    · refine fin3_all ?_ ?_ ?_ <;> intro s hs
      · rfl
      · simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
        simp [fiskSocialFlow1, hs]
      · simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
          Finset.mem_singleton] at hs
        push Not at hs
        simp [fiskSocialFlow1, hs.1, hs.2]
    · refine fin3_all ?_ ?_ ?_ <;>
        simp [fiskSocialFlow1, pair01_ne_two, two_ne_pair01]
      norm_num
    · refine fin3_all ?_ ?_ ?_ <;> norm_num
    · refine fin3_all ?_ ?_ ?_ <;> intro s hs _ <;>
        rw [fiskGame.strategyCost_def, fiskSocialFlow1_flowLoad]
      · simp only [fiskGame_strategies, fiskStrategies_zero, Finset.mem_singleton] at hs
        subst hs; simp
      · simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
        subst hs; simp
      · simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
          Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> simp <;> norm_num
    · refine fin3_all ?_ ?_ ?_ <;> intro s hs _ <;>
        rw [fiskGame.strategyCost_def, fiskSocialFlow1_flowLoad]
      · simp only [fiskGame_strategies, fiskStrategies_zero, Finset.mem_singleton] at hs
        subst hs; simp
      · simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
        subst hs; simp
      · simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
          Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> simp <;> norm_num
  exact hwith.isWardropEquilibrium

private theorem fiskSocialFlow2_isWardropEquilibrium :
    fiskGame.IsWardropEquilibrium ![20, 100, 30] fiskSocialFlow2 := by
  have hwith : fiskGame.IsWardropEquilibriumWith ![20, 100, 30] fiskSocialFlow2
      ![20, 100, 120] := by
    rw [fiskGame.isWardropEquilibriumWith_def, fiskGame.isFeasibleFlow_def]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · refine fin3_all ?_ ?_ ?_ <;> intro s <;> dsimp [fiskSocialFlow2] <;> split_ifs <;> norm_num
    · refine fin3_all ?_ ?_ ?_ <;> intro s hs
      · simp only [fiskGame_strategies, fiskStrategies_zero, Finset.mem_singleton] at hs
        simp [fiskSocialFlow2, hs]
      · simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
        simp [fiskSocialFlow2, hs]
      · simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
          Finset.mem_singleton] at hs
        push Not at hs
        simp [fiskSocialFlow2, hs.2]
    · refine fin3_all ?_ ?_ ?_ <;>
        simp [fiskSocialFlow2]
    · refine fin3_all ?_ ?_ ?_ <;> norm_num
    · refine fin3_all ?_ ?_ ?_ <;> intro s hs _ <;>
        rw [fiskGame.strategyCost_def, fiskSocialFlow2_flowLoad]
      · simp only [fiskGame_strategies, fiskStrategies_zero, Finset.mem_singleton] at hs
        subst hs; simp
      · simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
        subst hs; simp
      · simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
          Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> simp <;> norm_num
    · refine fin3_all ?_ ?_ ?_ <;> intro s hs _ <;>
        rw [fiskGame.strategyCost_def, fiskSocialFlow2_flowLoad]
      · simp only [fiskGame_strategies, fiskStrategies_zero, Finset.mem_singleton] at hs
        subst hs; simp
      · simp only [fiskGame_strategies, fiskStrategies_one, Finset.mem_singleton] at hs
        subst hs; simp
      · simp only [fiskGame_strategies, fiskStrategies_two, Finset.mem_insert,
          Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> simp <;> norm_num
  exact hwith.isWardropEquilibrium

/-- At demand `![0, 100, 30]`, the social cost in `fiskGame` is `42200 / 3`. -/
theorem fiskGame_socialCost_demand1 :
    fiskGame.socialCost ![0, 100, 30] = 42200 / 3 := by
  have hx : fiskGame.IsEquilibriumLoad ![0, 100, 30] ![20 / 3, 320 / 3, 70 / 3] :=
    (fiskGame.isEquilibriumLoad_def _ _).mpr
      ⟨fiskSocialFlow1, fiskSocialFlow1_isWardropEquilibrium, fiskSocialFlow1_flowLoad⟩
  rw [fiskGame.socialCost_eq_sum_load_mul_cost hx, Fin.sum_univ_three]
  simp
  norm_num

/-- At demand `![20, 100, 30]`, the social cost in `fiskGame` drops to `14000`. -/
theorem fiskGame_socialCost_demand2 :
    fiskGame.socialCost ![20, 100, 30] = 14000 := by
  have hx : fiskGame.IsEquilibriumLoad ![20, 100, 30] ![20, 100, 30] :=
    (fiskGame.isEquilibriumLoad_def _ _).mpr
      ⟨fiskSocialFlow2, fiskSocialFlow2_isWardropEquilibrium, fiskSocialFlow2_flowLoad⟩
  rw [fiskGame.socialCost_eq_sum_load_mul_cost hx, Fin.sum_univ_three]
  simp
  norm_num

/-- Social-cost paradox on Fisk's network: increasing commodity demands from `μ₁ = ![0, 100, 30]`
to `μ₂ = ![20, 100, 30]` strictly increases total demand from `130` to `150` while strictly
decreasing the equilibrium social cost from `42200 / 3` to `14000`. -/
theorem fiskGame_socialCost_paradox :
    IsDemand (![0, 100, 30] : Fin 3 → ℝ) ∧
      IsDemand (![20, 100, 30] : Fin 3 → ℝ) ∧
      (![0, 100, 30] : Fin 3 → ℝ) ≤ (![20, 100, 30] : Fin 3 → ℝ) ∧
      (∑ h : Fin 3, (![0, 100, 30] : Fin 3 → ℝ) h) <
        (∑ h : Fin 3, (![20, 100, 30] : Fin 3 → ℝ) h) ∧
      fiskGame.socialCost ![20, 100, 30] < fiskGame.socialCost ![0, 100, 30] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isDemand_def]; refine fin3_all ?_ ?_ ?_ <;> norm_num
  · rw [isDemand_def]; refine fin3_all ?_ ?_ ?_ <;> norm_num
  · refine fin3_all ?_ ?_ ?_ <;> norm_num
  · rw [Fin.sum_univ_three, Fin.sum_univ_three]; norm_num
  · rw [fiskGame_socialCost_demand1, fiskGame_socialCost_demand2]; norm_num

attribute [nolint defsWithUnderscore] strategyIndicator strategyDualPairing concaveSuperdifferential
  CongestionGame.IsDualFeasible CongestionGame.resourceConjugate
  CongestionGame.minStrategyDualCost CongestionGame.fukushimaDual
  CongestionGame.strategyNormalizedWeights

end Papers.arxiv_2308_00434
