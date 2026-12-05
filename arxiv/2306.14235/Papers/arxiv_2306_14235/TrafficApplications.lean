module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Andrew Lamperski, "An
   algorithm for bilevel optimization with traffic equilibrium constraints: convergence rate
   analysis", arXiv:2306.14235v1, https://arxiv.org/abs/2306.14235v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_14235.MatrixFactorizations

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Traffic Equilibrium Applications and Illustrative Example for `arXiv:2306.14235`

This module formalizes Section 4 (routing game lower-level potential `routingPotential` with its
gradient, Hessian, positive semidefiniteness, and convexity; transportation network design
`networkDesignObj` and `networkDesignSet`; BPR travel time `bprLinkCost`; and traffic signal
control `trafficControlObj` and `trafficControlSet`) and Example 1 (`toyExampleG`, `toyExampleC`,
exact gradient, Hessian, and cross-Hessian formulas, and spectral and gradient norm bounds).
-/

public section

namespace Papers.arxiv_2306_14235

open scoped InnerProductSpace Matrix Topology Interval

section TrafficEquilibrium

variable {ι : Type*} {β : ι → Type*} {E α : Type*}

/-- Weighted path-link incidence matrix `Δ(ξ)` with entry `ξ_i` if path `(i, j)` uses link
`a` and `0` otherwise. -/
def weightedIncidence (uses : ∀ i, β i → E → Prop) [∀ i j a, Decidable (uses i j a)]
    (ξ : ι → ℝ) : Matrix (Σ i, β i) E ℝ :=
  Matrix.of fun ⟨i, j⟩ a ↦ if uses i j a then ξ i else 0

theorem weightedIncidence_def (uses : ∀ i, β i → E → Prop) [∀ i j a, Decidable (uses i j a)]
    (ξ : ι → ℝ) :
    weightedIncidence uses ξ = Matrix.of fun ⟨i, j⟩ a ↦ if uses i j a then ξ i else 0 := (rfl)

@[simp] theorem weightedIncidence_apply (uses : ∀ i, β i → E → Prop)
    [∀ i j a, Decidable (uses i j a)] (ξ : ι → ℝ) (i : ι) (j : β i) (a : E) :
    weightedIncidence uses ξ ⟨i, j⟩ a = if uses i j a then ξ i else 0 := (rfl)

theorem weightedIncidence_nonneg (uses : ∀ i, β i → E → Prop)
    [∀ i j a, Decidable (uses i j a)] {ξ : ι → ℝ} (hξ : ∀ i, 0 ≤ ξ i)
    (p : Σ i, β i) (a : E) : 0 ≤ weightedIncidence uses ξ p a := by
  rcases p with ⟨i, j⟩
  rw [weightedIncidence_apply]
  split_ifs <;> [exact hξ i; exact le_rfl]

/-- Total link flow vector `x = Δᵀ h` induced by path flow `h`. -/
def totalLinkFlow [Fintype ι] [∀ i, Fintype (β i)]
    (Δ : Matrix (Σ i, β i) E ℝ) (h : LowerSpace ι β) : E → ℝ :=
  Δᵀ *ᵥ h.ofLp

theorem totalLinkFlow_def [Fintype ι] [∀ i, Fintype (β i)]
    (Δ : Matrix (Σ i, β i) E ℝ) (h : LowerSpace ι β) :
    totalLinkFlow Δ h = Δᵀ *ᵥ h.ofLp := (rfl)

@[simp] theorem totalLinkFlow_apply [Fintype ι] [∀ i, Fintype (β i)]
    (Δ : Matrix (Σ i, β i) E ℝ) (h : LowerSpace ι β) (a : E) :
    totalLinkFlow Δ h a = ∑ p : Σ i, β i, Δ p a * h.ofLp p := (rfl)

theorem totalLinkFlow_nonneg [Fintype ι] [∀ i, Fintype (β i)] {Δ : Matrix (Σ i, β i) E ℝ}
    (hΔ : ∀ p a, 0 ≤ Δ p a) {h : LowerSpace ι β} (hh : h ∈ nonnegOrthant ι β) (a : E) :
    0 ≤ totalLinkFlow Δ h a :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (hΔ p a) ((mem_nonnegOrthant_iff.mp hh) p)

private noncomputable def totalLinkFlowLM [Fintype ι] [∀ i, Fintype (β i)]
    (Δ : Matrix (Σ i, β i) E ℝ) (a : E) : LowerSpace ι β →ₗ[ℝ] ℝ where
  toFun h := totalLinkFlow Δ h a
  map_add' h₁ h₂ := by
    simp only [totalLinkFlow_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c h := by
    simp only [totalLinkFlow_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_left_comm, Finset.mul_sum]

private noncomputable def totalLinkFlowCLM [Fintype ι] [∀ i, Fintype (β i)]
    (Δ : Matrix (Σ i, β i) E ℝ) (a : E) : LowerSpace ι β →L[ℝ] ℝ where
  toLinearMap := totalLinkFlowLM Δ a
  cont := LinearMap.continuous_of_finiteDimensional (totalLinkFlowLM Δ a)

private lemma totalLinkFlowCLM_apply [Fintype ι] [∀ i, Fintype (β i)]
    (Δ : Matrix (Σ i, β i) E ℝ) (a : E) (h : LowerSpace ι β) :
    totalLinkFlowCLM Δ a h = totalLinkFlow Δ h a := (rfl)

private lemma hasDerivAt_comp_hasGradientAt {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {f : ℝ → ℝ} {f' : ℝ} {g : F → ℝ} {g' x : F}
    (hf : HasDerivAt f f' (g x)) (hg : HasGradientAt g g' x) :
    HasGradientAt (f ∘ g) (f' • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
  refine (hf.comp_hasFDerivAt x hg).congr_fderiv ?_
  rw [map_smul]

/-- Lower-level routing game potential `g(h, y) = ∑ a, ∫ u in 0..x_a, c_a(u, y)` from Eq. (5). -/
noncomputable def routingPotential [Fintype ι] [∀ i, Fintype (β i)] [Fintype E]
    (Δ : Matrix (Σ i, β i) E ℝ) (c : E → ℝ → UpperSpace α → ℝ)
    (z : JointSpace ι β α) : ℝ :=
  ∑ a : E, ∫ u in (0 : ℝ)..(totalLinkFlow Δ (fstLower z) a), c a u (sndUpper z)

theorem routingPotential_def [Fintype ι] [∀ i, Fintype (β i)] [Fintype E]
    (Δ : Matrix (Σ i, β i) E ℝ) (c : E → ℝ → UpperSpace α → ℝ)
    (z : JointSpace ι β α) :
    routingPotential Δ c z =
      ∑ a : E, ∫ u in (0 : ℝ)..(totalLinkFlow Δ (fstLower z) a), c a u (sndUpper z) := (rfl)

@[simp] theorem routingPotential_joinZY [Fintype ι] [∀ i, Fintype (β i)] [Fintype E]
    (Δ : Matrix (Σ i, β i) E ℝ) (c : E → ℝ → UpperSpace α → ℝ)
    (h : LowerSpace ι β) (y : UpperSpace α) :
    routingPotential Δ c (joinZY h y) =
      ∑ a : E, ∫ u in (0 : ℝ)..(totalLinkFlow Δ h a), c a u y := by
  simp [routingPotential_def]

private lemma prod_mem_nhds_univ_prod {X : Type*} [TopologicalSpace X]
    {x : ℝ} {y : X} {U : Set X} (hU : U ∈ 𝓝 y) :
    (Set.univ ×ˢ U : Set (ℝ × X)) ∈ 𝓝 (x, y) := by
  rw [nhds_prod_eq]; exact Filter.prod_mem_prod Filter.univ_mem hU

private lemma hasFDerivAt_intervalIntegral_param [Fintype α]
    (φ : ℝ → UpperSpace α → ℝ) (x₀ : ℝ) {y₀ : UpperSpace α} {U : Set (UpperSpace α)}
    (hU : U ∈ 𝓝 y₀)
    (hφ : ContDiffOn ℝ 1 (fun p : ℝ × UpperSpace α ↦ φ p.1 p.2) (Set.univ ×ˢ U)) :
    let Ly : UpperSpace α →L[ℝ] ℝ :=
      ∫ u in (0 : ℝ)..x₀, fderiv ℝ (fun y' ↦ φ u y') y₀
    HasFDerivAt (fun p : ℝ × UpperSpace α ↦ ∫ u in (0 : ℝ)..p.1, φ u p.2)
      ((φ x₀ y₀) • ContinuousLinearMap.fst ℝ ℝ (UpperSpace α) +
        Ly.comp (ContinuousLinearMap.snd ℝ ℝ (UpperSpace α))) (x₀, y₀) := by
  intro Ly
  have hLy : HasFDerivAt (fun y' : UpperSpace α ↦ ∫ u in (0 : ℝ)..x₀, φ u y') Ly y₀ :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn hU
      (hφ.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun q hq ↦ ⟨Set.mem_univ _, hq.1⟩)
  have hLy_o : (fun p : ℝ × UpperSpace α ↦
      ((∫ u in (0 : ℝ)..x₀, φ u p.2) - (∫ u in (0 : ℝ)..x₀, φ u y₀)) - Ly (p.2 - y₀))
      =o[𝓝 (x₀, y₀)] fun p ↦ p - (x₀, y₀) := by
    refine (hLy.isLittleO.comp_tendsto (continuousAt_snd (p := (x₀, y₀))).tendsto).trans_isBigO
      (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun p ↦ ?_))
    simpa only [Function.comp_apply, one_mul, Prod.snd_sub] using norm_snd_le (p - (x₀, y₀))
  have hAx_o : (fun p : ℝ × UpperSpace α ↦
      ((∫ u in (0 : ℝ)..p.1, φ u p.2) - (∫ u in (0 : ℝ)..x₀, φ u p.2)) -
        φ x₀ y₀ * (p.1 - x₀)) =o[𝓝 (x₀, y₀)] fun p ↦ p - (x₀, y₀) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp
      (hφ.continuousOn.continuousAt (prod_mem_nhds_univ_prod hU)) ε hε
    filter_upwards [(continuousAt_snd (p := (x₀, y₀))).tendsto (interior_mem_nhds.mpr hU),
      Metric.ball_mem_nhds (x₀, y₀) hδ] with p hpU hpdist
    have hcu : Continuous (fun u : ℝ ↦ φ u p.2) := hφ.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) fun u ↦ ⟨Set.mem_univ u, interior_subset hpU⟩
    have hint1 := hcu.intervalIntegrable (μ := MeasureTheory.volume) 0 x₀
    have hint2 := hcu.intervalIntegrable (μ := MeasureTheory.volume) x₀ p.1
    rw [show (∫ u in (0 : ℝ)..p.1, φ u p.2) - (∫ u in (0 : ℝ)..x₀, φ u p.2) =
        ∫ u in x₀..p.1, φ u p.2 by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; ring,
      show φ x₀ y₀ * (p.1 - x₀) = ∫ _u in x₀..p.1, φ x₀ y₀ by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm],
      ← intervalIntegral.integral_sub hint2 intervalIntegrable_const]
    have hbd : ∀ u ∈ Set.uIoc x₀ p.1, ‖φ u p.2 - φ x₀ y₀‖ ≤ ε := fun u hu ↦ by
      have hu_dist : dist u x₀ ≤ dist p.1 x₀ := by
        rw [Real.dist_eq, Real.dist_eq]
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hu) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
          linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
          linarith
      have hdist_u : dist (u, p.2) (x₀, y₀) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hu_dist.trans_lt ((by rw [Prod.dist_eq]; exact le_max_left _ _ :
            dist p.1 x₀ ≤ dist p (x₀, y₀)).trans_lt hpdist),
          (by rw [Prod.dist_eq]; exact le_max_right _ _ :
            dist p.2 y₀ ≤ dist p (x₀, y₀)).trans_lt hpdist⟩
      simpa only [Real.dist_eq, Real.norm_eq_abs] using (hδ_ball hdist_u).le
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans
      (mul_le_mul_of_nonneg_left
        (by simpa only [Prod.fst_sub, Real.norm_eq_abs] using norm_fst_le (p - (x₀, y₀))) hε.le)
  rw [hasFDerivAt_iff_isLittleO]
  refine (hAx_o.add hLy_o).congr_left fun p ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
  ring

theorem differentiableAt_routingPotential [Fintype ι] [∀ i, Fintype (β i)]
    [Fintype E] [Fintype α] (Δ : Matrix (Σ i, β i) E ℝ) (c : E → ℝ → UpperSpace α → ℝ)
    (h : LowerSpace ι β) {y : UpperSpace α} {U : Set (UpperSpace α)} (hU : U ∈ 𝓝 y)
    (hc : ∀ a, ContDiffOn ℝ 1 (fun p : ℝ × UpperSpace α ↦ c a p.1 p.2) (Set.univ ×ˢ U)) :
    DifferentiableAt ℝ (routingPotential Δ c) (joinZY h y) := by
  have hterm : ∀ a : E, DifferentiableAt ℝ
      (fun z : JointSpace ι β α ↦
        ∫ u in (0 : ℝ)..(totalLinkFlow Δ (fstLower z) a), c a u (sndUpper z))
      (joinZY h y) := fun a ↦ by
    let gmap : JointSpace ι β α →L[ℝ] ℝ × UpperSpace α :=
      ((totalLinkFlowCLM Δ a).comp fstLowerCLM).prod sndUpperCLM
    have hgmap : gmap (joinZY h y) = (totalLinkFlow Δ h a, y) := by
      simp [gmap, totalLinkFlowCLM_apply]
    have hparam := (hasFDerivAt_intervalIntegral_param (c a)
      (totalLinkFlow Δ h a) hU (hc a)).differentiableAt
    rw [← hgmap] at hparam
    have hcomp := hparam.comp (joinZY h y) gmap.differentiableAt
    have hfun_a :
        (fun z ↦ ∫ u in (0 : ℝ)..(totalLinkFlow Δ (fstLower z) a), c a u (sndUpper z)) =
          (fun p : ℝ × UpperSpace α ↦ ∫ u in (0 : ℝ)..p.1, c a u p.2) ∘ gmap := by
      ext z; simp [gmap, totalLinkFlowCLM_apply]
    rw [hfun_a]
    exact hcomp
  exact DifferentiableAt.fun_sum fun a _ ↦ hterm a

/-- Lower-level gradient of the routing potential from Section 4.1 (`output.tex:378`). -/
theorem gradH_routingPotential [Fintype ι] [∀ i, Fintype (β i)] [Fintype E] [Fintype α]
    (Δ : Matrix (Σ i, β i) E ℝ) (c : E → ℝ → UpperSpace α → ℝ)
    (h : LowerSpace ι β) {y : UpperSpace α} {U : Set (UpperSpace α)} (hU : U ∈ 𝓝 y)
    (hc : ∀ a, ContDiffOn ℝ 1 (fun p : ℝ × UpperSpace α ↦ c a p.1 p.2) (Set.univ ×ˢ U)) :
    gradH (routingPotential Δ c) h y =
      WithLp.toLp 2 (Δ *ᵥ (fun a ↦ c a (totalLinkFlow Δ h a) y)) := by
  rw [gradH_eq_gradient (routingPotential Δ c) (differentiableAt_routingPotential Δ c h hU hc)]
  have hterm : ∀ a : E, HasGradientAt
      (fun h' ↦ ∫ u in (0 : ℝ)..(totalLinkFlow Δ h' a), c a u y)
      (c a (totalLinkFlow Δ h a) y • WithLp.toLp 2 (fun p ↦ Δ p a)) h := fun a ↦ by
    have hcont : Continuous (fun u : ℝ ↦ c a u y) := (hc a).continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) fun u ↦ ⟨Set.mem_univ u, mem_of_mem_nhds hU⟩
    have hint : HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, c a u y)
        (c a (totalLinkFlow Δ h a) y) (totalLinkFlow Δ h a) :=
      (hcont.integral_hasStrictDerivAt 0 (totalLinkFlow Δ h a)).hasDerivAt
    have hlin : HasGradientAt (fun h' : LowerSpace ι β ↦ totalLinkFlow Δ h' a)
        (WithLp.toLp 2 (fun p ↦ Δ p a)) h := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (totalLinkFlowCLM Δ a).hasFDerivAt.congr_fderiv ?_
      ext v
      simp only [totalLinkFlowCLM_apply, totalLinkFlow_apply,
        InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    exact hasDerivAt_comp_hasGradientAt (g := fun h' ↦ totalLinkFlow Δ h' a) hint hlin
  have hsum : HasGradientAt
      (fun h' ↦ ∑ a : E, ∫ u in (0 : ℝ)..(totalLinkFlow Δ h' a), c a u y)
      (∑ a : E, c a (totalLinkFlow Δ h a) y • WithLp.toLp 2 (fun p ↦ Δ p a)) h := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf : HasFDerivAt (fun h' ↦ ∑ a : E, ∫ u in (0 : ℝ)..(totalLinkFlow Δ h' a), c a u y)
        (∑ a : E, InnerProductSpace.toDual ℝ (LowerSpace ι β)
          (c a (totalLinkFlow Δ h a) y • WithLp.toLp 2 (fun p ↦ Δ p a))) h := by
      simpa using HasFDerivAt.fun_sum fun a _ ↦ (hasGradientAt_iff_hasFDerivAt.mp (hterm a))
    refine hf.congr_fderiv ?_
    simp only [map_sum]
  have hvec : (∑ a : E, c a (totalLinkFlow Δ h a) y • WithLp.toLp 2 (fun p ↦ Δ p a)) =
      WithLp.toLp 2 (Δ *ᵥ (fun a ↦ c a (totalLinkFlow Δ h a) y)) := by
    ext p
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hpot : (fun h' ↦ routingPotential Δ c (joinZY h' y)) =
      fun h' ↦ ∑ a : E, ∫ u in (0 : ℝ)..(totalLinkFlow Δ h' a), c a u y :=
    funext fun h' ↦ routingPotential_joinZY Δ c h' y
  rw [hpot, ← hvec]
  exact hsum.gradient

/-- Lower-level Hessian of the routing potential from Section 4.1 (`output.tex:378`). -/
theorem hessianH_routingPotential [Fintype ι] [DecidableEq ι] [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (β i)] [Fintype E] [DecidableEq E] [Fintype α]
    (Δ : Matrix (Σ i, β i) E ℝ) (c : E → ℝ → UpperSpace α → ℝ)
    (h : LowerSpace ι β) {y : UpperSpace α} {U : Set (UpperSpace α)} (hU : U ∈ 𝓝 y)
    (hc : ∀ a, ContDiffOn ℝ 1 (fun p : ℝ × UpperSpace α ↦ c a p.1 p.2) (Set.univ ×ˢ U)) :
    hessianH (routingPotential Δ c) h y =
      Δ * Matrix.diagonal (fun a ↦ deriv (fun u ↦ c a u y) (totalLinkFlow Δ h a)) * Δᵀ := by
  have hgrad_eq : (fun h' ↦ gradH (routingPotential Δ c) h' y) =
      fun h' ↦ ∑ a : E, c a (totalLinkFlow Δ h' a) y • WithLp.toLp 2 (fun p ↦ Δ p a) := by
    ext h' p
    rw [gradH_routingPotential Δ c h' hU hc]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hterm : ∀ a : E, HasFDerivAt
      (fun h' ↦ c a (totalLinkFlow Δ h' a) y • WithLp.toLp 2 (fun p ↦ Δ p a))
      ((deriv (fun u ↦ c a u y) (totalLinkFlow Δ h a) • totalLinkFlowCLM Δ a).smulRight
        (WithLp.toLp 2 (fun p ↦ Δ p a))) h := fun a ↦ by
    have hcd : ContDiffAt ℝ 1 (fun p : ℝ × UpperSpace α ↦ c a p.1 p.2)
        (totalLinkFlow Δ h a, y) :=
      (hc a).contDiffAt (prod_mem_nhds_univ_prod hU)
    have hpair : DifferentiableAt ℝ (fun u : ℝ ↦ (u, y)) (totalLinkFlow Δ h a) :=
      (differentiableAt_id (𝕜 := ℝ) (x := totalLinkFlow Δ h a)).prodMk
        (differentiableAt_const y)
    have h1 := hcd.differentiableAt one_ne_zero
    have hca : DifferentiableAt ℝ (fun u ↦ c a u y) (totalLinkFlow Δ h a) := by
      exact h1.comp (totalLinkFlow Δ h a) hpair
    exact (hca.hasDerivAt.comp_hasFDerivAt h (totalLinkFlowCLM Δ a).hasFDerivAt).smul_const
      (WithLp.toLp 2 (fun p ↦ Δ p a))
  have hfd : HasFDerivAt (fun h' ↦ gradH (routingPotential Δ c) h' y)
      (∑ a : E, (deriv (fun u ↦ c a u y) (totalLinkFlow Δ h a) • totalLinkFlowCLM Δ a).smulRight
        (WithLp.toLp 2 (fun p ↦ Δ p a))) h := by
    rw [hgrad_eq]; exact HasFDerivAt.fun_sum fun a _ ↦ hterm a
  ext p q
  rw [hessianH_apply, hfd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, totalLinkFlowCLM_apply, totalLinkFlow_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply]
  have heval : ∀ a : E,
      (∑ r : Σ i, β i, Δ r a * (EuclideanSpace.single q (1 : ℝ)).ofLp r) = Δ q a := fun a ↦ by
    have hi : ∑ r : Σ i, β i, Δ r a * (EuclideanSpace.single q (1 : ℝ)).ofLp r =
        ⟪WithLp.toLp 2 (fun r ↦ Δ r a), EuclideanSpace.single q (1 : ℝ)⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hi, EuclideanSpace.inner_single_right]; simp
  simp only [heval, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]; ring
  · intro b _ hba; simp [hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Positive semidefiniteness of `∇²_h g(h, y)` when every `∂c_a/∂x_a ≥ 0` (`output.tex:380`). -/
theorem hessianH_routingPotential_posSemidef [Fintype ι] [DecidableEq ι] [∀ i, Fintype (β i)]
    [∀ i, DecidableEq (β i)] [Fintype E] [Fintype α]
    (Δ : Matrix (Σ i, β i) E ℝ) (c : E → ℝ → UpperSpace α → ℝ)
    (h : LowerSpace ι β) {y : UpperSpace α} {U : Set (UpperSpace α)} (hU : U ∈ 𝓝 y)
    (hc : ∀ a, ContDiffOn ℝ 1 (fun p : ℝ × UpperSpace α ↦ c a p.1 p.2) (Set.univ ×ˢ U))
    (hmono : ∀ a, 0 ≤ deriv (fun u ↦ c a u y) (totalLinkFlow Δ h a)) :
    (hessianH (routingPotential Δ c) h y).PosSemidef := by
  classical
  rw [hessianH_routingPotential Δ c h hU hc]
  have hdiag : (Matrix.diagonal fun a ↦
      deriv (fun u ↦ c a u y) (totalLinkFlow Δ h a)).PosSemidef :=
    Matrix.PosSemidef.diagonal hmono
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same Δ

private lemma convexOn_finset_sum {F : Type*} {κ : Type*} [AddCommMonoid F] [Module ℝ F]
    {S : Set F} (hS : Convex ℝ S) (s : Finset κ) (f : κ → F → ℝ)
    (hf : ∀ k ∈ s, ConvexOn ℝ S (f k)) : ConvexOn ℝ S (fun x ↦ ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hS
  | @insert k s hks ih =>
      have hfun : (fun x ↦ ∑ j ∈ insert k s, f j x) = fun x ↦ f k x + ∑ j ∈ s, f j x :=
        funext fun x ↦ Finset.sum_insert hks
      rw [hfun]
      exact (hf k (Finset.mem_insert_self k s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Convexity of the routing potential on any convex set `S` whose link flows lie in a convex
domain `D` on which each `c_a(·, y)` is monotone. -/
theorem convexOn_routingPotential [Fintype ι] [∀ i, Fintype (β i)] [Fintype E]
    (Δ : Matrix (Σ i, β i) E ℝ) (c : E → ℝ → UpperSpace α → ℝ) (y : UpperSpace α)
    {S : Set (LowerSpace ι β)} (hS : Convex ℝ S) {D : Set ℝ} (hD : Convex ℝ D)
    (hflow : ∀ h ∈ S, ∀ a, totalLinkFlow Δ h a ∈ D)
    (hcont : ∀ a, Continuous (fun u ↦ c a u y))
    (hmono : ∀ a, MonotoneOn (fun u ↦ c a u y) D) :
    ConvexOn ℝ S (fun h ↦ routingPotential Δ c (joinZY h y)) := by
  have hterm : ∀ a : E,
      ConvexOn ℝ S (fun h ↦ ∫ u in (0 : ℝ)..(totalLinkFlow Δ h a), c a u y) := fun a ↦ by
    let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, c a u y
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (c a x y) x := fun x ↦
      ((hcont a).integral_hasStrictDerivAt 0 x).hasDerivAt
    have hF_diff : Differentiable ℝ F := fun x ↦ (hF_deriv x).differentiableAt
    have hF_conv : ConvexOn ℝ D F := by
      refine MonotoneOn.convexOn_of_deriv hD hF_diff.continuous.continuousOn
        hF_diff.differentiableOn ?_
      have hdeq : deriv F = fun x ↦ c a x y := funext fun x ↦ (hF_deriv x).deriv
      rw [hdeq]
      exact (hmono a).mono interior_subset
    refine ⟨hS, fun h₁ hh₁ h₂ hh₂ a₁ b₁ ha₁ hb₁ hab ↦ ?_⟩
    have hm := hF_conv.2 (hflow h₁ hh₁ a) (hflow h₂ hh₂ a) ha₁ hb₁ hab
    have hlin : totalLinkFlow Δ (a₁ • h₁ + b₁ • h₂) a =
        a₁ * totalLinkFlow Δ h₁ a + b₁ * totalLinkFlow Δ h₂ a := by
      change totalLinkFlowLM Δ a (a₁ • h₁ + b₁ • h₂) =
        a₁ * totalLinkFlowLM Δ a h₁ + b₁ * totalLinkFlowLM Δ a h₂
      simp [map_add, map_smul]
    simpa only [F, hlin, smul_eq_mul] using hm
  have hfun : (fun h ↦ routingPotential Δ c (joinZY h y)) =
      fun h ↦ ∑ a : E, ∫ u in (0 : ℝ)..(totalLinkFlow Δ h a), c a u y :=
    funext fun h ↦ routingPotential_joinZY Δ c h y
  rw [hfun]
  exact convexOn_finset_sum hS Finset.univ _ fun a _ ↦ hterm a

/-- Convexity of the routing potential in `h` on `Set.univ` when `c_a(·, y)` is monotone. -/
theorem convexOn_univ_routingPotential [Fintype ι] [∀ i, Fintype (β i)] [Fintype E]
    (Δ : Matrix (Σ i, β i) E ℝ) (c : E → ℝ → UpperSpace α → ℝ) (y : UpperSpace α)
    (hcont : ∀ a, Continuous (fun u ↦ c a u y))
    (hmono : ∀ a, Monotone (fun u ↦ c a u y)) :
    ConvexOn ℝ Set.univ (fun h ↦ routingPotential Δ c (joinZY h y)) :=
  convexOn_routingPotential Δ c y convex_univ convex_univ (fun _ _ _ ↦ Set.mem_univ _)
    hcont (fun a ↦ (hmono a).monotoneOn _)

/-- Convexity of the routing potential on `nonnegOrthant ι β` when `Δ` has nonnegative entries
and every `c_a(·, y)` is continuous on `ℝ` and monotone on `[0, ∞)`. -/
theorem convexOn_nonnegOrthant_routingPotential [Fintype ι] [∀ i, Fintype (β i)] [Fintype E]
    {Δ : Matrix (Σ i, β i) E ℝ} (hΔ : ∀ p a, 0 ≤ Δ p a)
    (c : E → ℝ → UpperSpace α → ℝ) (y : UpperSpace α)
    (hcont : ∀ a, Continuous (fun u ↦ c a u y))
    (hmono : ∀ a, MonotoneOn (fun u ↦ c a u y) (Set.Ici 0)) :
    ConvexOn ℝ (nonnegOrthant ι β) (fun h ↦ routingPotential Δ c (joinZY h y)) :=
  convexOn_routingPotential Δ c y convex_nonnegOrthant (convex_Ici 0)
    (fun _ hh a ↦ totalLinkFlow_nonneg hΔ hh a) hcont hmono

/-- Convexity of the routing potential on `nonnegOrthant ι β` when `Δ ≥ 0` and every `c_a(·, y)`
is differentiable with `0 ≤ ∂c_a/∂x_a` on `[0, ∞)` (`output.tex:380`). -/
theorem convexOn_nonnegOrthant_routingPotential_of_deriv_nonneg
    [Fintype ι] [∀ i, Fintype (β i)] [Fintype E]
    {Δ : Matrix (Σ i, β i) E ℝ} (hΔ : ∀ p a, 0 ≤ Δ p a)
    (c : E → ℝ → UpperSpace α → ℝ) (y : UpperSpace α)
    (hdiff : ∀ a, Differentiable ℝ (fun u ↦ c a u y))
    (hderiv : ∀ a x, 0 ≤ x → 0 ≤ deriv (fun u ↦ c a u y) x) :
    ConvexOn ℝ (nonnegOrthant ι β) (fun h ↦ routingPotential Δ c (joinZY h y)) :=
  convexOn_nonnegOrthant_routingPotential hΔ c y (fun a ↦ (hdiff a).continuous) fun a ↦
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (hdiff a).continuous.continuousOn
      (hdiff a).differentiableOn fun x hx ↦ hderiv a x (interior_subset hx)

end TrafficEquilibrium

section NetworkDesignAndBPR

/-- Upper-level objective for transportation network design from Eq. (6) (`output.tex:386`). -/
def networkDesignObj {ι : Type*} {β : ι → Type*} {E : Type*}
    [Fintype ι] [∀ i, Fintype (β i)] [Fintype E]
    (Δ : Matrix (Σ i, β i) E ℝ) (cTilde : E → ℝ → ℝ → ℝ) (G : E → ℝ → ℝ)
    (θ : ℝ) (h : LowerSpace ι β) (y : UpperSpace E) : ℝ :=
  ∑ a : E, (cTilde a (totalLinkFlow Δ h a) (y.ofLp a) * totalLinkFlow Δ h a +
    θ * G a (y.ofLp a))

theorem networkDesignObj_def {ι : Type*} {β : ι → Type*} {E : Type*}
    [Fintype ι] [∀ i, Fintype (β i)] [Fintype E]
    (Δ : Matrix (Σ i, β i) E ℝ) (cTilde : E → ℝ → ℝ → ℝ) (G : E → ℝ → ℝ)
    (θ : ℝ) (h : LowerSpace ι β) (y : UpperSpace E) :
    networkDesignObj Δ cTilde G θ h y =
      ∑ a : E, (cTilde a (totalLinkFlow Δ h a) (y.ofLp a) * totalLinkFlow Δ h a +
        θ * G a (y.ofLp a)) := (rfl)

/-- Upper-level box constraint set `𝒞 = {y | ∀ a, 0 ≤ y_a ≤ u_a}` from Eq. (6). -/
def networkDesignSet {E : Type*} (u : E → ℝ) : Set (UpperSpace E) :=
  {y | ∀ a, 0 ≤ y.ofLp a ∧ y.ofLp a ≤ u a}

theorem networkDesignSet_def {E : Type*} (u : E → ℝ) :
    networkDesignSet u = {y | ∀ a, 0 ≤ y.ofLp a ∧ y.ofLp a ≤ u a} := (rfl)

@[simp] theorem mem_networkDesignSet_iff {E : Type*} (u : E → ℝ) (y : UpperSpace E) :
    y ∈ networkDesignSet u ↔ ∀ a, 0 ≤ y.ofLp a ∧ y.ofLp a ≤ u a := Iff.rfl

theorem isClosed_networkDesignSet {E : Type*} (u : E → ℝ) : IsClosed (networkDesignSet u) := by
  have heq : networkDesignSet u =
      ⋂ a : E, ({y : UpperSpace E | 0 ≤ y.ofLp a} ∩ {y : UpperSpace E | y.ofLp a ≤ u a}) := by
    ext y; simp [networkDesignSet_def]
  rw [heq]
  refine isClosed_iInter fun a ↦ ?_
  have hc : Continuous (fun y : UpperSpace E ↦ y.ofLp a) := PiLp.continuous_apply 2 _ a
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem convex_networkDesignSet {E : Type*} (u : E → ℝ) : Convex ℝ (networkDesignSet u) := by
  intro x hx y hy a b ha hb hab e
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha (hx e).1) (mul_nonneg hb (hy e).1), ?_⟩
  calc a * x.ofLp e + b * y.ofLp e ≤ a * u e + b * u e :=
        add_le_add (mul_le_mul_of_nonneg_left (hx e).2 ha) (mul_le_mul_of_nonneg_left (hy e).2 hb)
    _ = u e := by rw [← add_mul, hab, one_mul]

theorem nonempty_networkDesignSet {E : Type*} {u : E → ℝ} (hu : ∀ a, 0 ≤ u a) :
    (networkDesignSet u).Nonempty := ⟨0, fun a ↦ ⟨le_rfl, hu a⟩⟩

/-- BPR link travel time `c_a(x_a, y) = A_a + B_a * (x_a / (K_a + y_a)) ^ 4` (Sec. 4.4). -/
noncomputable def bprLinkCost {E : Type*} (A B K : E → ℝ) (a : E) (x : ℝ) (y : UpperSpace E) :
    ℝ :=
  A a + B a * (x / (K a + y.ofLp a)) ^ 4

theorem bprLinkCost_def {E : Type*} (A B K : E → ℝ) (a : E) (x : ℝ) (y : UpperSpace E) :
    bprLinkCost A B K a x y = A a + B a * (x / (K a + y.ofLp a)) ^ 4 := (rfl)

@[simp] theorem bprLinkCost_apply {E : Type*} (A B K : E → ℝ) (a : E) (x : ℝ) (y : UpperSpace E) :
    bprLinkCost A B K a x y = A a + B a * (x / (K a + y.ofLp a)) ^ 4 := (rfl)

theorem hasDerivAt_bprLinkCost {E : Type*} (A B K : E → ℝ) (a : E) (x : ℝ)
    (y : UpperSpace E) :
    HasDerivAt (fun u ↦ bprLinkCost A B K a u y)
      (4 * B a * x ^ 3 / (K a + y.ofLp a) ^ 4) x := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / (K a + y.ofLp a)) (1 / (K a + y.ofLp a)) x :=
    (hasDerivAt_id x).div_const (K a + y.ofLp a)
  have hpow := ((hdiv.pow 4).const_mul (B a)).const_add (A a)
  refine hpow.congr_deriv ?_
  have h3 : (4 - 1 : ℕ) = 3 := rfl
  simp only [Nat.cast_ofNat, h3, div_eq_mul_inv, mul_pow, one_mul]
  have hinv : (K a + y.ofLp a)⁻¹ ^ 3 * (K a + y.ofLp a)⁻¹ = ((K a + y.ofLp a) ^ 4)⁻¹ := by
    rw [← pow_succ, inv_pow]
  calc B a * (4 * (x ^ 3 * (K a + y.ofLp a)⁻¹ ^ 3) * (K a + y.ofLp a)⁻¹)
      = 4 * B a * x ^ 3 * ((K a + y.ofLp a)⁻¹ ^ 3 * (K a + y.ofLp a)⁻¹) := by ring
    _ = 4 * B a * x ^ 3 * ((K a + y.ofLp a) ^ 4)⁻¹ := by rw [hinv]

theorem deriv_bprLinkCost {E : Type*} (A B K : E → ℝ) (a : E) (x : ℝ) (y : UpperSpace E) :
    deriv (fun u ↦ bprLinkCost A B K a u y) x = 4 * B a * x ^ 3 / (K a + y.ofLp a) ^ 4 :=
  (hasDerivAt_bprLinkCost A B K a x y).deriv

theorem deriv_bprLinkCost_nonneg {E : Type*} (A B K : E → ℝ) {a : E}
    (hB : 0 ≤ B a) (hK : 0 < K a) {y : UpperSpace E} (hy : 0 ≤ y.ofLp a)
    {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ deriv (fun u ↦ bprLinkCost A B K a u y) x := by
  rw [deriv_bprLinkCost]
  have hden : 0 < K a + y.ofLp a := add_pos_of_pos_of_nonneg hK hy
  positivity

theorem monotoneOn_bprLinkCost {E : Type*} (A B K : E → ℝ) {a : E}
    (hB : 0 ≤ B a) (hK : 0 < K a) {y : UpperSpace E} (hy : 0 ≤ y.ofLp a) :
    MonotoneOn (fun x ↦ bprLinkCost A B K a x y) (Set.Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_const.add (continuous_const.mul
      ((continuous_id.div_const (K a + y.ofLp a)).pow 4))).continuousOn
    (fun _ _ ↦ (hasDerivAt_bprLinkCost A B K a _ y).differentiableAt.differentiableWithinAt)
    (fun _ hx ↦ deriv_bprLinkCost_nonneg A B K hB hK hy (interior_subset hx))

theorem contDiffOn_bprLinkCost {E : Type*} [Fintype E] (A B K : E → ℝ) (a : E) :
    ContDiffOn ℝ 1 (fun p : ℝ × UpperSpace E ↦ bprLinkCost A B K a p.1 p.2)
      (Set.univ ×ˢ {y : UpperSpace E | ∀ b, 0 < K b + y.ofLp b}) := by
  let projA : (ℝ × UpperSpace E) →L[ℝ] ℝ :=
    (EuclideanSpace.proj a).comp (ContinuousLinearMap.snd ℝ ℝ (UpperSpace E))
  have hden : ContDiffOn ℝ 1 (fun p : ℝ × UpperSpace E ↦ K a + p.2.ofLp a)
      (Set.univ ×ˢ {y : UpperSpace E | ∀ b, 0 < K b + y.ofLp b}) :=
    contDiffOn_const.add projA.contDiff.contDiffOn
  have hdiv : ContDiffOn ℝ 1 (fun p : ℝ × UpperSpace E ↦ p.1 / (K a + p.2.ofLp a))
      (Set.univ ×ˢ {y : UpperSpace E | ∀ b, 0 < K b + y.ofLp b}) :=
    contDiffOn_fst.div hden fun p hp ↦ (hp.2 a).ne'
  exact contDiffOn_const.add (contDiffOn_const.mul (hdiv.pow 4))

end NetworkDesignAndBPR

section TrafficSignalControl

/-- Index type for traffic signal control decision vector `y = (ς, θ, φ)` (`output.tex:407`). -/
abbrev SignalIndex (M : Type*) (γ : M → Type*) := Unit ⊕ ((Σ m, γ m) ⊕ (Σ m, γ m))

/-- Upper-level objective for traffic signal control from Eq. (7) (`output.tex:410`). -/
def trafficControlObj {ι : Type*} {β : ι → Type*} {E M : Type*} {γ : M → Type*}
    [Fintype ι] [∀ i, Fintype (β i)] [Fintype E]
    (Δ : Matrix (Σ i, β i) E ℝ) (WD WS : E → ℝ)
    (D S : E → EuclideanSpace ℝ E → UpperSpace (SignalIndex M γ) → ℝ)
    (h : LowerSpace ι β) (y : UpperSpace (SignalIndex M γ)) : ℝ :=
  ∑ a : E, (WD a * D a (WithLp.toLp 2 (totalLinkFlow Δ h)) y +
    WS a * S a (WithLp.toLp 2 (totalLinkFlow Δ h)) y)

theorem trafficControlObj_def {ι : Type*} {β : ι → Type*} {E M : Type*} {γ : M → Type*}
    [Fintype ι] [∀ i, Fintype (β i)] [Fintype E]
    (Δ : Matrix (Σ i, β i) E ℝ) (WD WS : E → ℝ)
    (D S : E → EuclideanSpace ℝ E → UpperSpace (SignalIndex M γ) → ℝ)
    (h : LowerSpace ι β) (y : UpperSpace (SignalIndex M γ)) :
    trafficControlObj Δ WD WS D S h y =
      ∑ a : E, (WD a * D a (WithLp.toLp 2 (totalLinkFlow Δ h)) y +
        WS a * S a (WithLp.toLp 2 (totalLinkFlow Δ h)) y) := (rfl)

/-- Polyhedral upper-level constraint set `𝒞` for traffic signal control
(`output.tex:412–415`). -/
def trafficControlSet {M : Type*} {γ : M → Type*}
    (ςMin ςMax lambdaMin : ℝ) (τ Ω : ∀ m, γ m → γ m → ℝ) :
    Set (UpperSpace (SignalIndex M γ)) :=
  {y | ςMin ≤ y.ofLp (.inl ()) ∧ y.ofLp (.inl ()) ≤ ςMax ∧
    (∀ m j, lambdaMin * y.ofLp (.inl ()) ≤ y.ofLp (.inr (.inr ⟨m, j⟩)) ∧
      y.ofLp (.inr (.inr ⟨m, j⟩)) ≤ 1) ∧
    (∀ m j l, j ≠ l →
      y.ofLp (.inr (.inl ⟨m, j⟩)) + y.ofLp (.inr (.inr ⟨m, j⟩)) +
        τ m j l * y.ofLp (.inl ()) ≤ y.ofLp (.inr (.inl ⟨m, l⟩)) + Ω m j l)}

theorem trafficControlSet_def {M : Type*} {γ : M → Type*}
    (ςMin ςMax lambdaMin : ℝ) (τ Ω : ∀ m, γ m → γ m → ℝ) :
    trafficControlSet ςMin ςMax lambdaMin τ Ω =
      {y | ςMin ≤ y.ofLp (.inl ()) ∧ y.ofLp (.inl ()) ≤ ςMax ∧
        (∀ m j, lambdaMin * y.ofLp (.inl ()) ≤ y.ofLp (.inr (.inr ⟨m, j⟩)) ∧
          y.ofLp (.inr (.inr ⟨m, j⟩)) ≤ 1) ∧
        (∀ m j l, j ≠ l →
          y.ofLp (.inr (.inl ⟨m, j⟩)) + y.ofLp (.inr (.inr ⟨m, j⟩)) +
            τ m j l * y.ofLp (.inl ()) ≤ y.ofLp (.inr (.inl ⟨m, l⟩)) + Ω m j l)} := (rfl)

@[simp] theorem mem_trafficControlSet_iff {M : Type*} {γ : M → Type*}
    (ςMin ςMax lambdaMin : ℝ) (τ Ω : ∀ m, γ m → γ m → ℝ)
    (y : UpperSpace (SignalIndex M γ)) :
    y ∈ trafficControlSet ςMin ςMax lambdaMin τ Ω ↔
      ςMin ≤ y.ofLp (.inl ()) ∧ y.ofLp (.inl ()) ≤ ςMax ∧
        (∀ m j, lambdaMin * y.ofLp (.inl ()) ≤ y.ofLp (.inr (.inr ⟨m, j⟩)) ∧
          y.ofLp (.inr (.inr ⟨m, j⟩)) ≤ 1) ∧
        (∀ m j l, j ≠ l →
          y.ofLp (.inr (.inl ⟨m, j⟩)) + y.ofLp (.inr (.inr ⟨m, j⟩)) +
            τ m j l * y.ofLp (.inl ()) ≤ y.ofLp (.inr (.inl ⟨m, l⟩)) + Ω m j l) := Iff.rfl

theorem isClosed_trafficControlSet {M : Type*} {γ : M → Type*}
    (ςMin ςMax lambdaMin : ℝ) (τ Ω : ∀ m, γ m → γ m → ℝ) :
    IsClosed (trafficControlSet ςMin ςMax lambdaMin τ Ω) := by
  have hc (k : SignalIndex M γ) : Continuous (fun y : UpperSpace (SignalIndex M γ) ↦ y.ofLp k) :=
    PiLp.continuous_apply 2 _ k
  have h1 : IsClosed {y : UpperSpace (SignalIndex M γ) | ςMin ≤ y.ofLp (.inl ())} :=
    isClosed_le continuous_const (hc (.inl ()))
  have h2 : IsClosed {y : UpperSpace (SignalIndex M γ) | y.ofLp (.inl ()) ≤ ςMax} :=
    isClosed_le (hc (.inl ())) continuous_const
  have h3 : IsClosed (⋂ m : M, ⋂ j : γ m,
      ({y : UpperSpace (SignalIndex M γ) |
          lambdaMin * y.ofLp (.inl ()) ≤ y.ofLp (.inr (.inr ⟨m, j⟩))} ∩
        {y : UpperSpace (SignalIndex M γ) | y.ofLp (.inr (.inr ⟨m, j⟩)) ≤ 1})) :=
    isClosed_iInter fun m ↦ isClosed_iInter fun j ↦
      (isClosed_le (continuous_const.mul (hc (.inl ()))) (hc (.inr (.inr ⟨m, j⟩)))).inter
        (isClosed_le (hc (.inr (.inr ⟨m, j⟩))) continuous_const)
  have h4 : IsClosed (⋂ m : M, ⋂ j : γ m, ⋂ l : γ m, ⋂ (_ : j ≠ l),
      {y : UpperSpace (SignalIndex M γ) |
        y.ofLp (.inr (.inl ⟨m, j⟩)) + y.ofLp (.inr (.inr ⟨m, j⟩)) +
          τ m j l * y.ofLp (.inl ()) ≤ y.ofLp (.inr (.inl ⟨m, l⟩)) + Ω m j l}) :=
    isClosed_iInter fun m ↦ isClosed_iInter fun j ↦ isClosed_iInter fun l ↦
      isClosed_iInter fun _ ↦ isClosed_le
        (((hc (.inr (.inl ⟨m, j⟩))).add (hc (.inr (.inr ⟨m, j⟩)))).add
          (continuous_const.mul (hc (.inl ()))))
        ((hc (.inr (.inl ⟨m, l⟩))).add continuous_const)
  convert (h1.inter h2).inter (h3.inter h4) using 1
  ext y
  simp only [mem_trafficControlSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  tauto

theorem convex_trafficControlSet {M : Type*} {γ : M → Type*}
    (ςMin ςMax lambdaMin : ℝ) (τ Ω : ∀ m, γ m → γ m → ℝ) :
    Convex ℝ (trafficControlSet ςMin ςMax lambdaMin τ Ω) := by
  intro x hx y hy a b ha hb hab
  rw [mem_trafficControlSet_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, fun m j ↦ ⟨?_, ?_⟩, fun m j l hjl ↦ ?_⟩
  · have hMin : a * ςMin + b * ςMin = ςMin := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
  · have hMax : a * ςMax + b * ςMax = ςMax := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left hx.2.1 ha, mul_le_mul_of_nonneg_left hy.2.1 hb]
  · calc lambdaMin * (a * x.ofLp (.inl ()) + b * y.ofLp (.inl ()))
        = a * (lambdaMin * x.ofLp (.inl ())) + b * (lambdaMin * y.ofLp (.inl ())) := by ring
      _ ≤ a * x.ofLp (.inr (.inr ⟨m, j⟩)) + b * y.ofLp (.inr (.inr ⟨m, j⟩)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2.2.1 m j).1 ha)
            (mul_le_mul_of_nonneg_left (hy.2.2.1 m j).1 hb)
  · linarith [mul_le_mul_of_nonneg_left (hx.2.2.1 m j).2 ha,
      mul_le_mul_of_nonneg_left (hy.2.2.1 m j).2 hb]
  · have h1 := mul_le_mul_of_nonneg_left (hx.2.2.2 m j l hjl) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2.2.2 m j l hjl) hb
    have hΩ : a * Ω m j l + b * Ω m j l = Ω m j l := by rw [← add_mul, hab, one_mul]
    linarith

end TrafficSignalControl

section ToyExample

/-- Upper-level unit ball `𝒞 = {y : ‖y‖ ≤ 1}` from Example 1 (`output.tex:1259`). -/
noncomputable def toyExampleC (ι : Type*) (β : ι → Type*) [Fintype ι] [∀ i, Fintype (β i)] :
    Set (UpperSpace (Σ i, β i)) :=
  Metric.closedBall 0 1

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, Fintype (β i)]

/-- Lower-level objective `g(h, y) = (1 / 2) * (hᵀ y) ^ 2` from Example 1 (`output.tex:1259`). -/
noncomputable def toyExampleG (h : LowerSpace ι β) (y : UpperSpace (Σ i, β i)) : ℝ :=
  (1 / 2 : ℝ) * (∑ p, h.ofLp p * y.ofLp p) ^ 2

theorem toyExampleG_def (h : LowerSpace ι β) (y : UpperSpace (Σ i, β i)) :
    toyExampleG h y = (1 / 2 : ℝ) * (∑ p, h.ofLp p * y.ofLp p) ^ 2 := (rfl)

theorem toyExampleC_def :
    toyExampleC ι β = Metric.closedBall 0 1 := (rfl)

@[simp] theorem mem_toyExampleC_iff (y : UpperSpace (Σ i, β i)) :
    y ∈ toyExampleC ι β ↔ ‖y‖ ≤ 1 := by
  simp [toyExampleC_def]

theorem nonempty_toyExampleC : (toyExampleC ι β).Nonempty := ⟨0, by simp⟩

theorem isClosed_toyExampleC : IsClosed (toyExampleC ι β) := Metric.isClosed_closedBall

theorem convex_toyExampleC : Convex ℝ (toyExampleC ι β) := convex_closedBall 0 1

private lemma sum_mul_eq_inner (h : LowerSpace ι β) (y : UpperSpace (Σ i, β i)) :
    ∑ p, h.ofLp p * y.ofLp p = ⟪(y : LowerSpace ι β), h⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

private lemma differentiableAt_toyExampleG (h : LowerSpace ι β) (y : UpperSpace (Σ i, β i)) :
    DifferentiableAt ℝ (fun z : JointSpace ι β (Σ i, β i) ↦
      toyExampleG (fstLower z) (sndUpper z)) (joinZY h y) := by
  have heq : (fun z : JointSpace ι β (Σ i, β i) ↦ toyExampleG (fstLower z) (sndUpper z)) =
      fun z ↦ (1 / 2 : ℝ) * ⟪(sndUpperCLM z : LowerSpace ι β), fstLowerCLM z⟫_ℝ ^ 2 := by
    ext z; rw [toyExampleG_def, sum_mul_eq_inner, sndUpperCLM_apply, fstLowerCLM_apply]
  rw [heq]
  exact ((DifferentiableAt.inner ℝ
    sndUpperCLM.differentiableAt fstLowerCLM.differentiableAt).pow 2).const_mul (1 / 2 : ℝ)

/-- Lower-level gradient `∇_h g(h, y) = (yᵀ h) y` for Example 1 (`output.tex:1261`). -/
theorem gradH_toyExampleG (h : LowerSpace ι β) (y : UpperSpace (Σ i, β i)) :
    gradH (fun z ↦ toyExampleG (fstLower z) (sndUpper z)) h y =
      (∑ p, h.ofLp p * y.ofLp p) • WithLp.toLp 2 y.ofLp := by
  rw [gradH_eq_gradient _ (differentiableAt_toyExampleG h y)]
  have heq : (fun h' : LowerSpace ι β ↦ toyExampleG (fstLower (joinZY h' y))
      (sndUpper (joinZY h' y))) =
      fun h' ↦ (1 / 2 : ℝ) * (innerSL ℝ (y : LowerSpace ι β) h') ^ 2 := by
    ext h'; simp only [fstLower_joinZY, sndUpper_joinZY, toyExampleG_def, sum_mul_eq_inner]; rfl
  have hpow : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2)
      (innerSL ℝ (y : LowerSpace ι β) h) (innerSL ℝ (y : LowerSpace ι β) h) :=
    ((hasDerivAt_pow 2 (innerSL ℝ (y : LowerSpace ι β) h)).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)
  have hlin : HasGradientAt (fun h' : LowerSpace ι β ↦ innerSL ℝ (y : LowerSpace ι β) h')
      (WithLp.toLp 2 y.ofLp) h := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (innerSL ℝ (y : LowerSpace ι β)).hasFDerivAt.congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hcomp := hasDerivAt_comp_hasGradientAt hpow hlin
  rw [heq]
  have hgrad : HasGradientAt
      (fun h' : LowerSpace ι β ↦ 1 / 2 * (innerSL ℝ (y : LowerSpace ι β) h') ^ 2)
      ((∑ p, h.ofLp p * y.ofLp p) • WithLp.toLp 2 y.ofLp) h := by
    simpa only [Function.comp_def, innerSL_apply_apply, sum_mul_eq_inner] using hcomp
  exact hgrad.gradient

/-- Lower-level Hessian `∇²_h g(h, y) = y yᵀ` for Example 1 (`output.tex:1261`). -/
theorem hessianH_toyExampleG [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (h : LowerSpace ι β) (y : UpperSpace (Σ i, β i)) :
    hessianH (fun z ↦ toyExampleG (fstLower z) (sndUpper z)) h y =
      Matrix.vecMulVec y.ofLp y.ofLp := by
  have hge : (fun h' : LowerSpace ι β ↦
      gradH (fun z ↦ toyExampleG (fstLower z) (sndUpper z)) h' y) =
      fun h' ↦ (innerSL ℝ (y : LowerSpace ι β) h') • WithLp.toLp 2 y.ofLp := by
    ext h' p; rw [gradH_toyExampleG]; simp [sum_mul_eq_inner, innerSL_apply_apply]
  have hfd : HasFDerivAt
      (fun h' ↦ gradH (fun z ↦ toyExampleG (fstLower z) (sndUpper z)) h' y)
      ((innerSL ℝ (y : LowerSpace ι β)).smulRight (WithLp.toLp 2 y.ofLp)) h := by
    rw [hge]; exact (innerSL ℝ (y : LowerSpace ι β)).hasFDerivAt.smul_const _
  ext p q
  rw [hessianH_apply, hfd.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, EuclideanSpace.inner_single_right]
  simp [mul_comm]

/-- Spectral norm bound `‖∇²_h g(h, y)‖ ≤ 1` for `‖y‖ ≤ 1` in Example 1 (`output.tex:1263`). -/
theorem spectralNorm_hessianH_toyExampleG_le [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (h : LowerSpace ι β) {y : UpperSpace (Σ i, β i)} (hy : ‖y‖ ≤ 1) :
    Matrix.spectralNorm (hessianH (fun z ↦ toyExampleG (fstLower z) (sndUpper z)) h y) ≤ 1 := by
  rw [hessianH_toyExampleG]
  calc Matrix.spectralNorm (Matrix.vecMulVec y.ofLp y.ofLp)
      ≤ ‖y‖ * ‖y‖ := spectralNorm_vecMulVec_le (y : LowerSpace ι β) y
    _ ≤ 1 * 1 := mul_le_mul hy hy (norm_nonneg y) zero_le_one
    _ = 1 := one_mul 1

/-- Lower-level gradient Lipschitz bound `L_g = 1` in Example 1 (`output.tex:1263`). -/
theorem norm_gradH_toyExampleG_sub_le (h h' : LowerSpace ι β) {y : UpperSpace (Σ i, β i)}
    (hy : ‖y‖ ≤ 1) :
    ‖gradH (fun z ↦ toyExampleG (fstLower z) (sndUpper z)) h y -
      gradH (fun z ↦ toyExampleG (fstLower z) (sndUpper z)) h' y‖ ≤ ‖h - h'‖ := by
  rw [gradH_toyExampleG, gradH_toyExampleG, ← sub_smul]
  have hsub : (∑ p, h.ofLp p * y.ofLp p) - (∑ p, h'.ofLp p * y.ofLp p) =
      ⟪(y : LowerSpace ι β), h - h'⟫_ℝ := by
    rw [sum_mul_eq_inner, sum_mul_eq_inner, ← inner_sub_right]
  rw [hsub, norm_smul, Real.norm_eq_abs, WithLp.toLp_ofLp]
  calc |⟪(y : LowerSpace ι β), h - h'⟫_ℝ| * ‖y‖
      ≤ (‖y‖ * ‖h - h'‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (y : LowerSpace ι β) (h - h'))
          (norm_nonneg y)
    _ = (‖y‖ * ‖y‖) * ‖h - h'‖ := by ring
    _ ≤ (1 * 1) * ‖h - h'‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hy hy (norm_nonneg y) zero_le_one) (norm_nonneg _)
    _ = ‖h - h'‖ := by ring

/-- Exact cross-Hessian `∇_y ∇_h g(h, y) = (yᵀ h) I + y hᵀ` for Example 1 (note the rank-one
term is `y hᵀ`, correcting the transposed `h yᵀ` written in `output.tex:1261`). -/
theorem crossHessianYH_toyExampleG [DecidableEq ι] [∀ i, DecidableEq (β i)]
    (h : LowerSpace ι β) (y : UpperSpace (Σ i, β i)) :
    crossHessianYH (fun z ↦ toyExampleG (fstLower z) (sndUpper z)) h y =
      (∑ p, h.ofLp p * y.ofLp p) • (1 : Matrix (Σ i, β i) (Σ i, β i) ℝ) +
        Matrix.vecMulVec y.ofLp h.ofLp := by
  have hge : (fun y' : UpperSpace (Σ i, β i) ↦
      gradH (fun z ↦ toyExampleG (fstLower z) (sndUpper z)) h y') =
      fun y' ↦ (innerSL ℝ h y') • y' := by
    ext y' p; rw [gradH_toyExampleG]
    simp only [PiLp.smul_apply, smul_eq_mul, innerSL_apply_apply, sum_mul_eq_inner]
    rw [real_inner_comm]
  have hfd : HasFDerivAt
      (fun y' : UpperSpace (Σ i, β i) ↦
        gradH (fun z ↦ toyExampleG (fstLower z) (sndUpper z)) h y')
      ((innerSL ℝ h y) • ContinuousLinearMap.id ℝ (UpperSpace (Σ i, β i)) +
        (innerSL ℝ h).smulRight y) y := by
    rw [hge]
    refine ((innerSL ℝ h).hasFDerivAt.smul (hasFDerivAt_id y)).congr_fderiv ?_
    ext v p; simp
  ext p q
  rw [crossHessianYH_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    EuclideanSpace.inner_single_right]
  rw [sum_mul_eq_inner, real_inner_comm]
  by_cases hpq : p = q <;> simp [hpq] <;> ring

/-- Sharp gradient norm bound `‖∇_h g(h, y)‖ ≤ √|ι|` on `ℋ × 𝒞` in Example 1. -/
theorem norm_gradH_toyExampleG_le {h : LowerSpace ι β} (hh : h ∈ simplexProd ι β)
    {y : UpperSpace (Σ i, β i)} (hy : y ∈ toyExampleC ι β) :
    ‖gradH (fun z ↦ toyExampleG (fstLower z) (sndUpper z)) h y‖ ≤
      Real.sqrt (Fintype.card ι) := by
  have hy1 : ‖y‖ ≤ 1 := (mem_toyExampleC_iff y).mp hy
  rw [gradH_toyExampleG, norm_smul, Real.norm_eq_abs, WithLp.toLp_ofLp, sum_mul_eq_inner]
  have hh_norm : ‖h‖ ≤ Real.sqrt (Fintype.card ι) :=
    (sq_le_sq₀ (norm_nonneg h) (Real.sqrt_nonneg _)).mp
      ((mem_simplexProd_norm_sq_le h hh).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _)).symm)
  calc |⟪(y : LowerSpace ι β), h⟫_ℝ| * ‖y‖
      ≤ (‖y‖ * ‖h‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (y : LowerSpace ι β) h) (norm_nonneg y)
    _ = (‖y‖ * ‖y‖) * ‖h‖ := by ring
    _ ≤ (1 * 1) * Real.sqrt (Fintype.card ι) :=
        mul_le_mul (mul_le_mul hy1 hy1 (norm_nonneg y) zero_le_one) hh_norm
          (norm_nonneg h) (by norm_num)
    _ = Real.sqrt (Fintype.card ι) := by ring

/-- For a single population (`|ι| = 1`), Example 1 satisfies `‖∇_h g(h, y)‖ ≤ 1` (`Ω_g = 1`). -/
theorem norm_gradH_toyExampleG_le_one_of_card_eq_one (hcard : Fintype.card ι = 1)
    {h : LowerSpace ι β} (hh : h ∈ simplexProd ι β)
    {y : UpperSpace (Σ i, β i)} (hy : y ∈ toyExampleC ι β) :
    ‖gradH (fun z ↦ toyExampleG (fstLower z) (sndUpper z)) h y‖ ≤ 1 :=
  (norm_gradH_toyExampleG_le hh hy).trans_eq (by simp [hcard])

end ToyExample

end Papers.arxiv_2306_14235
