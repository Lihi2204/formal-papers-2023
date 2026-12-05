module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke S. Baker, Sachin Shivakumar, Dieter Armbruster, Rodrigo B. Platte, and Anatoly Zlotnik,
"Linear System Analysis and Optimal Control of Natural Gas Dynamics in Pipeline Networks",
arXiv:2305.06658 (v6), https://arxiv.org/abs/2305.06658. Original paper copyright
(c) 2023-2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_06658/README.md. -/

public import Mathlib.Analysis.Convex.Extrema
public import Papers.arxiv_2305_06658.Discretization

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Compressor Objectives, Implicit Backward-Euler Dynamics, and Model-Predictive Control

This module formalizes Section 8.1 (`sec:MPC`) of Baker, Shivakumar, Armbruster, Platte, and
Zlotnik, *Linear System Analysis and Optimal Control of Natural Gas Dynamics in Pipeline Networks*
(`arXiv:2305.06658v6`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* Compressor energy objectives and exact Fréchet Taylor linearization (`\eqref{J}`,
  `\eqref{Jlin}`): `GasNetwork.compressorFinset`, `GasNetwork.nonlinearStepCost`,
  `GasNetwork.linearStepCost`, `GasNetwork.linearStepCostOffset`,
  `GasNetwork.nonlinearStepCostFDeriv`, `GasNetwork.hasFDerivAt_nonlinearStepCost`,
  `GasNetwork.isMinOn_linearStepCost_iff_taylor`, `GasNetwork.convexOn_linearStepCost`,
  `GasNetwork.continuous_linearStepCost`.
* Operational box constraints, implicit backward-Euler dynamics, and single-step / recursive MPC
  (`\eqref{eq:ineq}`, `\eqref{eq:OCP_dynamics}`, `\eqref{eq:feed_ocp}`):
  `GasNetwork.InOperationalBounds`, `GasNetwork.IsNonlinearEulerStep`,
  `GasNetwork.IsLinearEulerStep`, `GasNetwork.linearStateRhs_affineCombination`,
  `GasNetwork.convex_isLinearEulerStep`, `GasNetwork.continuous_linearStateRhs`,
  `GasNetwork.isClosed_isLinearEulerStep`, `GasNetwork.nonlinearMPCStepFeasibleSet`,
  `GasNetwork.linearMPCStepFeasibleSet`, `GasNetwork.IsNonlinearMPCStepOptimal`,
  `GasNetwork.IsLinearMPCStepOptimal`, `GasNetwork.convex_linearMPCStepFeasibleSet`,
  `GasNetwork.isCompact_linearMPCStepFeasibleSet`, `GasNetwork.exists_isLinearMPCStepOptimal`,
  `GasNetwork.isLinearMPCStepOptimal_of_isLocalMinOn`, `GasNetwork.continuousOn_nonlinearStateRhs`,
  `GasNetwork.isCompact_nonlinearMPCStepFeasibleSet`, `GasNetwork.continuousOn_nonlinearStepCost`,
  `GasNetwork.exists_isNonlinearMPCStepOptimal`, `GasNetwork.IsNonlinearMPCTrajectory`,
  `GasNetwork.IsLinearMPCTrajectory`, `GasNetwork.exists_isNonlinearMPCTrajectory`,
  `GasNetwork.exists_isLinearMPCTrajectory`, `GasNetwork.isNonlinearMPCTrajectory_of_steady`,
  `GasNetwork.isLinearMPCTrajectory_of_steady`.

## Source correspondence

* Section 8.1 (`sec:MPC`), `\eqref{J}`, `\eqref{Jlin}`, `\eqref{eq:ineq}`,
  `\eqref{eq:OCP_dynamics}`, `\eqref{eq:feed_ocp}`: `GasNetwork.nonlinearStepCost`,
  `GasNetwork.linearStepCost`, `GasNetwork.hasFDerivAt_nonlinearStepCost`,
  `GasNetwork.InOperationalBounds`,
  `GasNetwork.IsNonlinearEulerStep`, `GasNetwork.IsLinearEulerStep`,
  `GasNetwork.isCompact_nonlinearMPCStepFeasibleSet`, `GasNetwork.exists_isNonlinearMPCStepOptimal`,
  `GasNetwork.IsLinearMPCStepOptimal`, `GasNetwork.isLinearMPCStepOptimal_of_isLocalMinOn`,
  `GasNetwork.IsNonlinearMPCTrajectory`, `GasNetwork.IsLinearMPCTrajectory`,
  `GasNetwork.exists_isNonlinearMPCTrajectory`, `GasNetwork.exists_isLinearMPCTrajectory`,
  `GasNetwork.isNonlinearMPCTrajectory_of_steady`, `GasNetwork.isLinearMPCTrajectory_of_steady`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2305_06658

namespace GasNetwork

private lemma continuous_finsetSum {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (f : β → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finsetSum {α β : Type*} [TopologicalSpace α] {S : Set α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Part 1: Compressor Objectives and Exact Fréchet Linearization -/

private lemma hasFDerivAt_compressorTerm {E : Type*} [Finite E] (c : E → ℝ) (γExp : ℝ)
    (φBar μBar : E → ℝ) (hγ : γExp ≠ 0) (k : E) (hμ : 0 < μBar k) :
    HasFDerivAt
      (fun z : (E → ℝ) × (E → ℝ) ↦ c k * z.1 k * (z.2 k ^ ((γExp - 1) / γExp) - 1))
      ((c k * (μBar k ^ ((γExp - 1) / γExp) - 1)) •
          ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (E → ℝ) (E → ℝ))) +
        (c k * (((γExp - 1) / γExp) * φBar k * μBar k ^ (-(1 / γExp)))) •
          ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (E → ℝ) (E → ℝ))))
      (φBar, μBar) := by
  cases nonempty_fintype E
  let pφk : ((E → ℝ) × (E → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (E → ℝ) (E → ℝ))
  let pμk : ((E → ℝ) × (E → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (E → ℝ) (E → ℝ))
  have h1 : HasFDerivAt (fun z : (E → ℝ) × (E → ℝ) ↦ c k * pφk z)
      (c k • pφk) (φBar, μBar) :=
    (c k • pφk).hasFDerivAt (x := (φBar, μBar))
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ ((γExp - 1) / γExp))
      (((γExp - 1) / γExp) * μBar k ^ ((γExp - 1) / γExp - 1)) (pμk (φBar, μBar)) :=
    Real.hasDerivAt_rpow_const (Or.inl hμ.ne')
  have h2 : HasFDerivAt (fun z : (E → ℝ) × (E → ℝ) ↦ pμk z ^ ((γExp - 1) / γExp) - 1)
      ((((γExp - 1) / γExp) * μBar k ^ ((γExp - 1) / γExp - 1)) • pμk) (φBar, μBar) :=
    (hpow.comp_hasFDerivAt (φBar, μBar) (pμk.hasFDerivAt (x := (φBar, μBar)))).sub_const 1
  refine (h1.mul h2).congr_fderiv ?_
  have hexp : (γExp - 1) / γExp - 1 = -(1 / γExp) := by field_simp; ring
  ext <;>
    · simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, smul_eq_mul, pφk, pμk, hexp]
      ring

section CompressorObjectives
variable {Vs Vw E : Type*} [Fintype E]

/-- Finite set of pipeline edges equipped with compressor stations ($\mathcal{C}$). -/
noncomputable def compressorFinset (G : GasNetwork Vs Vw E) : Finset E := by
  classical exact Finset.univ.filter fun k ↦ k ∈ G.compressors

@[simp, grind =] lemma mem_compressorFinset_iff {G : GasNetwork Vs Vw E} {k : E} :
    k ∈ G.compressorFinset ↔ k ∈ G.compressors := by
  classical simp [compressorFinset]

lemma card_compressorFinset_le (G : GasNetwork Vs Vw E) :
    G.compressorFinset.card ≤ Fintype.card E :=
  Finset.card_le_univ G.compressorFinset

/-- Single-step nonlinear compressor energy expenditure objective $\mathcal{J}(t_m)$
(`\eqref{J}`), summing $c_k \varphi_k (\mu_k^{(\gamma - 1)/\gamma} - 1)$ over compressor edges. -/
noncomputable def nonlinearStepCost (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (φ μ : E → ℝ) : ℝ :=
  ∑ k ∈ G.compressorFinset, c k * φ k * (μ k ^ ((γExp - 1) / γExp) - 1)

lemma nonlinearStepCost_def (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ) (φ μ : E → ℝ) :
    G.nonlinearStepCost c γExp φ μ =
      ∑ k ∈ G.compressorFinset, c k * φ k * (μ k ^ ((γExp - 1) / γExp) - 1) := by rfl

/-- When $\gamma > 1$, efficiency weights $c_k \ge 0$, compressor fluxes $\varphi_k \ge 0$, and
$\mu$ is admissible ($\mu_k \ge 1$), the nonlinear step compressor energy is nonnegative. -/
theorem nonlinearStepCost_nonneg {G : GasNetwork Vs Vw E} {c : E → ℝ} {γExp : ℝ}
    {φ μ : E → ℝ} (hγ : 1 < γExp) (hc : ∀ k ∈ G.compressors, 0 ≤ c k)
    (hφ : ∀ k ∈ G.compressors, 0 ≤ φ k) (hμ : G.IsAdmissibleCompressor μ) :
    0 ≤ G.nonlinearStepCost c γExp φ μ := by
  rw [nonlinearStepCost_def]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  rw [mem_compressorFinset_iff] at hk
  have hexp : 0 ≤ (γExp - 1) / γExp := div_nonneg (by linarith) (by linarith)
  have hpow : 1 ≤ μ k ^ ((γExp - 1) / γExp) := Real.one_le_rpow (hμ.1 k hk) hexp
  exact mul_nonneg (mul_nonneg (hc k hk) (hφ k hk)) (sub_nonneg.mpr hpow)

/-- Bypassing all compressors ($\mu_k = 1$ on $\mathcal{C}$) yields zero compressor energy. -/
theorem nonlinearStepCost_eq_zero_of_mu_eq_one {G : GasNetwork Vs Vw E} (c : E → ℝ) (γExp : ℝ)
    (φ : E → ℝ) {μ : E → ℝ} (hμ : ∀ k ∈ G.compressors, μ k = 1) :
    G.nonlinearStepCost c γExp φ μ = 0 := by
  rw [nonlinearStepCost_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [mem_compressorFinset_iff] at hk
  rw [hμ k hk, Real.one_rpow, sub_self, mul_zero]

/-- Linearized single-step compressor energy expenditure objective (`\eqref{Jlin}`) about a
nominal flux-compression pair $(\overline{\varphi}, \overline{\mu})$. -/
noncomputable def linearStepCost (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (φBar μBar φ μ : E → ℝ) : ℝ :=
  (∑ k ∈ G.compressorFinset, c k * φ k * (μBar k ^ ((γExp - 1) / γExp) - 1)) +
    ∑ k ∈ G.compressorFinset,
      c k * (((γExp - 1) / γExp) * φBar k * μBar k ^ (-(1 / γExp))) * μ k

lemma linearStepCost_def (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (φBar μBar φ μ : E → ℝ) :
    G.linearStepCost c γExp φBar μBar φ μ =
      (∑ k ∈ G.compressorFinset, c k * φ k * (μBar k ^ ((γExp - 1) / γExp) - 1)) +
        ∑ k ∈ G.compressorFinset,
          c k * (((γExp - 1) / γExp) * φBar k * μBar k ^ (-(1 / γExp))) * μ k := by rfl

/-- Constant nominal offset dropped in `\eqref{Jlin}` relative to the exact first-order Taylor
expansion of `\eqref{J}` at $(\overline{\varphi}, \overline{\mu})$. -/
noncomputable def linearStepCostOffset (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (φBar μBar : E → ℝ) : ℝ :=
  ∑ k ∈ G.compressorFinset,
    c k * (((γExp - 1) / γExp) * φBar k * μBar k ^ ((γExp - 1) / γExp))

lemma linearStepCostOffset_def (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (φBar μBar : E → ℝ) :
    G.linearStepCostOffset c γExp φBar μBar =
      ∑ k ∈ G.compressorFinset,
        c k * (((γExp - 1) / γExp) * φBar k * μBar k ^ ((γExp - 1) / γExp)) := by rfl

/-- Total Fréchet derivative of `nonlinearStepCost` with respect to `(φ, μ)` at
`(φBar, μBar)`. -/
noncomputable def nonlinearStepCostFDeriv (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (φBar μBar : E → ℝ) : ((E → ℝ) × (E → ℝ)) →L[ℝ] ℝ :=
  ∑ k ∈ G.compressorFinset,
    ((c k * (μBar k ^ ((γExp - 1) / γExp) - 1)) •
        ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (E → ℝ) (E → ℝ))) +
      (c k * (((γExp - 1) / γExp) * φBar k * μBar k ^ (-(1 / γExp)))) •
        ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (E → ℝ) (E → ℝ))))

lemma nonlinearStepCostFDeriv_apply (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (φBar μBar dφ dμ : E → ℝ) :
    G.nonlinearStepCostFDeriv c γExp φBar μBar (dφ, dμ) =
      G.linearStepCost c γExp φBar μBar dφ dμ := by
  rw [nonlinearStepCostFDeriv, linearStepCost_def, sum_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
    (Finset.sum_congr rfl fun k _ ↦ by ring)

/-- Exact Fréchet differentiability and first-order Taylor expansion of the nonlinear compressor
energy objective (`\eqref{J}`) about $(\overline{\varphi}, \overline{\mu})$ (`\eqref{Jlin}`). -/
theorem hasFDerivAt_nonlinearStepCost (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (φBar μBar : E → ℝ) (hγ : γExp ≠ 0) (hμ : ∀ k ∈ G.compressors, 0 < μBar k) :
    HasFDerivAt (fun z : (E → ℝ) × (E → ℝ) ↦ G.nonlinearStepCost c γExp z.1 z.2)
        (G.nonlinearStepCostFDeriv c γExp φBar μBar) (φBar, μBar) ∧
      ∀ φ μ : E → ℝ,
        G.nonlinearStepCost c γExp φBar μBar +
            G.nonlinearStepCostFDeriv c γExp φBar μBar ((φ, μ) - (φBar, μBar)) =
          G.linearStepCost c γExp φBar μBar φ μ - G.linearStepCostOffset c γExp φBar μBar := by
  refine ⟨?_, fun φ μ ↦ ?_⟩
  · have hsum := HasFDerivAt.fun_sum (u := G.compressorFinset) fun k hk ↦
      hasFDerivAt_compressorTerm c γExp φBar μBar hγ k
        (hμ k (mem_compressorFinset_iff.mp hk))
    simpa only [nonlinearStepCost, nonlinearStepCostFDeriv] using hsum
  · rw [Prod.mk_sub_mk, G.nonlinearStepCostFDeriv_apply, nonlinearStepCost_def,
      linearStepCost_def, linearStepCostOffset_def]
    have hpow : ∀ k ∈ G.compressorFinset,
        μBar k ^ ((γExp - 1) / γExp) = μBar k * μBar k ^ (-(1 / γExp)) := fun k hk ↦ by
      have hμk : 0 < μBar k := hμ k (mem_compressorFinset_iff.mp hk)
      have hexp : (γExp - 1) / γExp = 1 + (-(1 / γExp)) := by field_simp; ring
      rw [hexp, Real.rpow_add hμk, Real.rpow_one]
    calc
      (∑ k ∈ G.compressorFinset, c k * φBar k * (μBar k ^ ((γExp - 1) / γExp) - 1)) +
          ((∑ k ∈ G.compressorFinset, c k * (φ k - φBar k) * (μBar k ^ ((γExp - 1) / γExp) - 1)) +
            ∑ k ∈ G.compressorFinset,
              c k * (((γExp - 1) / γExp) * φBar k * μBar k ^ (-(1 / γExp))) *
                (μ k - μBar k))
        = ∑ k ∈ G.compressorFinset,
            (c k * φBar k * (μBar k ^ ((γExp - 1) / γExp) - 1) +
              c k * (φ k - φBar k) * (μBar k ^ ((γExp - 1) / γExp) - 1) +
              c k * (((γExp - 1) / γExp) * φBar k * μBar k ^ (-(1 / γExp))) *
                (μ k - μBar k)) := by
          simp only [Finset.sum_add_distrib, add_assoc]
      _ = ∑ k ∈ G.compressorFinset,
            (c k * φ k * (μBar k ^ ((γExp - 1) / γExp) - 1) +
              c k * (((γExp - 1) / γExp) * φBar k * μBar k ^ (-(1 / γExp))) * μ k -
              c k * (((γExp - 1) / γExp) * φBar k * μBar k ^ ((γExp - 1) / γExp))) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hpow k hk]; ring
      _ = (∑ k ∈ G.compressorFinset, c k * φ k * (μBar k ^ ((γExp - 1) / γExp) - 1)) +
            (∑ k ∈ G.compressorFinset,
              c k * (((γExp - 1) / γExp) * φBar k * μBar k ^ (-(1 / γExp))) * μ k) -
            ∑ k ∈ G.compressorFinset,
              c k * (((γExp - 1) / γExp) * φBar k * μBar k ^ ((γExp - 1) / γExp)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Minimizing the linearized compressor cost `\eqref{Jlin}` over any constraint set `S` is
equivalent to minimizing the exact first-order Fréchet Taylor approximation of `\eqref{J}`. -/
theorem isMinOn_linearStepCost_iff_taylor (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (φBar μBar : E → ℝ) (hγ : γExp ≠ 0) (hμ : ∀ k ∈ G.compressors, 0 < μBar k)
    (S : Set ((Vw → ℝ) × (E → ℝ) × (E → ℝ))) (xStar : (Vw → ℝ) × (E → ℝ) × (E → ℝ)) :
    IsMinOn (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
        G.linearStepCost c γExp φBar μBar x.2.1 x.2.2) S xStar ↔
      IsMinOn (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
        G.nonlinearStepCost c γExp φBar μBar +
          G.nonlinearStepCostFDeriv c γExp φBar μBar ((x.2.1, x.2.2) - (φBar, μBar))) S xStar := by
  have htaylor := (G.hasFDerivAt_nonlinearStepCost c γExp φBar μBar hγ hμ).2
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, htaylor]
  exact ⟨fun h x hx ↦ sub_le_sub_right (h x hx) _,
    fun h x hx ↦ by have := h x hx; linarith⟩

/-- `linearStepCost` is affine (hence convex) in the state-control tuple `(ρ, φ, μ)`. -/
theorem convexOn_linearStepCost (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (φBar μBar : E → ℝ) :
    ConvexOn ℝ Set.univ fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
      G.linearStepCost c γExp φBar μBar x.2.1 x.2.2 := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq ?_⟩
  simp only [linearStepCost_def, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `linearStepCost` is continuous in the state-control tuple `(ρ, φ, μ)`. -/
theorem continuous_linearStepCost (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (φBar μBar : E → ℝ) :
    Continuous fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
      G.linearStepCost c γExp φBar μBar x.2.1 x.2.2 := by
  unfold linearStepCost
  refine (continuous_finsetSum _ _ fun k _ ↦ ?_).add (continuous_finsetSum _ _ fun k _ ↦ ?_)
  · exact (continuous_const.mul
      ((continuous_apply k).comp (continuous_fst.comp continuous_snd))).mul continuous_const
  · exact continuous_const.mul
      ((continuous_apply k).comp (continuous_snd.comp continuous_snd))

/-- `nonlinearStepCost` is continuous in `(ρ, φ, μ)` on the locus of strictly positive
compressor ratios ($\mu_k > 0$ for all $k \in \mathcal{C}$). -/
theorem continuousOn_nonlinearStepCost (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ) :
    ContinuousOn
      (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦ G.nonlinearStepCost c γExp x.2.1 x.2.2)
      {x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) | ∀ k ∈ G.compressors, 0 < x.2.2 k} := by
  let pφ : (Vw → ℝ) × (E → ℝ) × (E → ℝ) → E → ℝ := fun x ↦ x.2.1
  let pμ : (Vw → ℝ) × (E → ℝ) × (E → ℝ) → E → ℝ := fun x ↦ x.2.2
  have hpφ : Continuous pφ := continuous_fst.comp continuous_snd
  have hpμ : Continuous pμ := continuous_snd.comp continuous_snd
  simp only [nonlinearStepCost_def]
  refine continuousOn_finsetSum G.compressorFinset _ fun k hk ↦ ?_
  have hkc : k ∈ G.compressors := mem_compressorFinset_iff.mp hk
  have h1 : ContinuousOn (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦ c k * x.2.1 k)
      {x | ∀ k' ∈ G.compressors, 0 < x.2.2 k'} :=
    (continuous_const.mul ((continuous_apply k).comp hpφ)).continuousOn
  have h2 : ContinuousOn
      (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦ x.2.2 k ^ ((γExp - 1) / γExp) - 1)
      {x | ∀ k' ∈ G.compressors, 0 < x.2.2 k'} :=
    (ContinuousOn.rpow_const ((continuous_apply k).comp hpμ).continuousOn
      fun x hx ↦ Or.inl (hx k hkc).ne').sub continuousOn_const
  exact h1.mul h2

end CompressorObjectives

/-! ### Part 2: Operational Box Constraints, Implicit Euler Steps, and MPC -/

section OperationalBoundsSection
variable {Vs Vw E : Type*}

/-- Componentwise density, mass-flux, and compressor-ratio box constraints (`\eqref{eq:ineq}`). -/
def InOperationalBounds (G : GasNetwork Vs Vw E) (ρMin ρMax : Vw → ℝ)
    (φMin φMax μMax : E → ℝ) (ρ : Vw → ℝ) (φ μ : E → ℝ) : Prop :=
  (∀ j : Vw, ρMin j ≤ ρ j ∧ ρ j ≤ ρMax j) ∧
    (∀ k : E, φMin k ≤ φ k ∧ φ k ≤ φMax k) ∧
    G.IsAdmissibleCompressor μ ∧
    ∀ k ∈ G.compressors, μ k ≤ μMax k

lemma inOperationalBounds_def (G : GasNetwork Vs Vw E) (ρMin ρMax : Vw → ℝ)
    (φMin φMax μMax : E → ℝ) (ρ : Vw → ℝ) (φ μ : E → ℝ) :
    G.InOperationalBounds ρMin ρMax φMin φMax μMax ρ φ μ =
      ((∀ j : Vw, ρMin j ≤ ρ j ∧ ρ j ≤ ρMax j) ∧
        (∀ k : E, φMin k ≤ φ k ∧ φ k ≤ φMax k) ∧
        G.IsAdmissibleCompressor μ ∧
        ∀ k ∈ G.compressors, μ k ≤ μMax k) := by rfl

@[simp, grind =] lemma inOperationalBounds_iff (G : GasNetwork Vs Vw E) (ρMin ρMax : Vw → ℝ)
    (φMin φMax μMax : E → ℝ) (ρ : Vw → ℝ) (φ μ : E → ℝ) :
    G.InOperationalBounds ρMin ρMax φMin φMax μMax ρ φ μ ↔
      (∀ j : Vw, ρMin j ≤ ρ j ∧ ρ j ≤ ρMax j) ∧
        (∀ k : E, φMin k ≤ φ k ∧ φ k ≤ φMax k) ∧
        G.IsAdmissibleCompressor μ ∧
        ∀ k ∈ G.compressors, μ k ≤ μMax k := Iff.rfl

/-- Strict positivity of lower density bounds implies strict positivity of feasible densities. -/
theorem inOperationalBounds_rho_pos {G : GasNetwork Vs Vw E} {ρMin ρMax : Vw → ℝ}
    {φMin φMax μMax : E → ℝ} {ρ : Vw → ℝ} {φ μ : E → ℝ}
    (hρMin : ∀ j : Vw, 0 < ρMin j)
    (hb : G.InOperationalBounds ρMin ρMax φMin φMax μMax ρ φ μ) (j : Vw) :
    0 < ρ j :=
  lt_of_lt_of_le (hρMin j) (hb.1 j).1

/-- The operational box constraint set in `(Vw → ℝ) × (E → ℝ) × (E → ℝ)` is convex. -/
theorem convex_inOperationalBounds (G : GasNetwork Vs Vw E) (ρMin ρMax : Vw → ℝ)
    (φMin φMax μMax : E → ℝ) :
    Convex ℝ {x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) |
      G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, inOperationalBounds_iff, isAdmissibleCompressor_iff] at hx hy ⊢
  refine ⟨fun j ↦ ⟨?_, ?_⟩, fun k ↦ ⟨?_, ?_⟩, ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩, fun k hk ↦ ?_⟩
  · calc ρMin j = (a + b) * ρMin j := by rw [hab, one_mul]
      _ = a * ρMin j + b * ρMin j := by ring
      _ ≤ a * x.1 j + b * y.1 j :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.1 j).1 ha)
          (mul_le_mul_of_nonneg_left (hy.1 j).1 hb)
  · calc a * x.1 j + b * y.1 j ≤ a * ρMax j + b * ρMax j :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.1 j).2 ha)
          (mul_le_mul_of_nonneg_left (hy.1 j).2 hb)
      _ = (a + b) * ρMax j := by ring
      _ = ρMax j := by rw [hab, one_mul]
  · calc φMin k = (a + b) * φMin k := by rw [hab, one_mul]
      _ = a * φMin k + b * φMin k := by ring
      _ ≤ a * x.2.1 k + b * y.2.1 k :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 k).1 ha)
          (mul_le_mul_of_nonneg_left (hy.2.1 k).1 hb)
  · calc a * x.2.1 k + b * y.2.1 k ≤ a * φMax k + b * φMax k :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 k).2 ha)
          (mul_le_mul_of_nonneg_left (hy.2.1 k).2 hb)
      _ = (a + b) * φMax k := by ring
      _ = φMax k := by rw [hab, one_mul]
  · calc (1 : ℝ) = (a + b) * 1 := by rw [hab, one_mul]
      _ = a * 1 + b * 1 := by ring
      _ ≤ a * x.2.2 k + b * y.2.2 k :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2.2.1.1 k hk) ha)
          (mul_le_mul_of_nonneg_left (hy.2.2.1.1 k hk) hb)
  · change a * x.2.2 k + b * y.2.2 k = 1
    rw [hx.2.2.1.2 k hk, hy.2.2.1.2 k hk]; linarith
  · calc a * x.2.2 k + b * y.2.2 k ≤ a * μMax k + b * μMax k :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2.2.2 k hk) ha)
          (mul_le_mul_of_nonneg_left (hy.2.2.2 k hk) hb)
      _ = (a + b) * μMax k := by ring
      _ = μMax k := by rw [hab, one_mul]

/-- The operational box constraint set in `(Vw → ℝ) × (E → ℝ) × (E → ℝ)` is compact. -/
theorem isCompact_inOperationalBounds (G : GasNetwork Vs Vw E) (ρMin ρMax : Vw → ℝ)
    (φMin φMax μMax : E → ℝ) :
    IsCompact {x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) |
      G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2} := by
  let B : Set ((Vw → ℝ) × (E → ℝ) × (E → ℝ)) :=
    {ρ : Vw → ℝ | ∀ j, ρ j ∈ Set.Icc (ρMin j) (ρMax j)} ×ˢ
      ({φ : E → ℝ | ∀ k, φ k ∈ Set.Icc (φMin k) (φMax k)} ×ˢ
        {μ : E → ℝ | ∀ k, μ k ∈ Set.Icc (1 : ℝ) (max 1 (μMax k))})
  have hB : IsCompact B :=
    (isCompact_pi_infinite fun _ ↦ isCompact_Icc).prod
      ((isCompact_pi_infinite fun _ ↦ isCompact_Icc).prod
        (isCompact_pi_infinite fun _ ↦ isCompact_Icc))
  have hsub : {x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) |
      G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2} ⊆ B := by
    intro x hx
    simp only [Set.mem_ofPred_eq, inOperationalBounds_iff, isAdmissibleCompressor_iff] at hx
    refine ⟨fun j ↦ hx.1 j, fun k ↦ hx.2.1 k, fun k ↦ ?_⟩
    by_cases hk : k ∈ G.compressors
    · exact ⟨hx.2.2.1.1 k hk, (hx.2.2.2 k hk).trans (le_max_right 1 (μMax k))⟩
    · rw [hx.2.2.1.2 k hk]; exact ⟨le_rfl, le_max_left 1 (μMax k)⟩
  have hclosed : IsClosed {x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) |
      G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2} := by
    have heq : {x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) |
        G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2} =
        (⋂ j : Vw, {x | ρMin j ≤ x.1 j} ∩ {x | x.1 j ≤ ρMax j}) ∩
          (⋂ k : E, {x | φMin k ≤ x.2.1 k} ∩ {x | x.2.1 k ≤ φMax k}) ∩
          (⋂ k : E, ⋂ (_ : k ∈ G.compressors), {x | 1 ≤ x.2.2 k} ∩ {x | x.2.2 k ≤ μMax k}) ∩
          (⋂ k : E, ⋂ (_ : k ∉ G.compressors), {x | x.2.2 k = 1}) := by
      ext x
      simp only [Set.mem_ofPred_eq, inOperationalBounds_iff, isAdmissibleCompressor_iff,
        Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨h1, h2, ⟨h3, h4⟩, h5⟩ ↦ ⟨⟨⟨h1, h2⟩, fun k hk ↦ ⟨h3 k hk, h5 k hk⟩⟩, h4⟩,
        fun ⟨⟨⟨h1, h2⟩, h35⟩, h4⟩ ↦
          ⟨h1, h2, ⟨fun k hk ↦ (h35 k hk).1, h4⟩, fun k hk ↦ (h35 k hk).2⟩⟩
    rw [heq]
    let pφ : (Vw → ℝ) × (E → ℝ) × (E → ℝ) → E → ℝ := fun x ↦ x.2.1
    let pμ : (Vw → ℝ) × (E → ℝ) × (E → ℝ) → E → ℝ := fun x ↦ x.2.2
    have hpφ : Continuous pφ := continuous_fst.comp continuous_snd
    have hpμ : Continuous pμ := continuous_snd.comp continuous_snd
    refine (((isClosed_iInter fun j ↦ (isClosed_le continuous_const
        ((continuous_apply j).comp continuous_fst)).inter
      (isClosed_le ((continuous_apply j).comp continuous_fst) continuous_const)).inter
      (isClosed_iInter fun k ↦ (isClosed_le continuous_const
        ((continuous_apply k).comp hpφ)).inter
      (isClosed_le ((continuous_apply k).comp hpφ) continuous_const))).inter
      (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ (isClosed_le continuous_const
        ((continuous_apply k).comp hpμ)).inter
      (isClosed_le ((continuous_apply k).comp hpμ) continuous_const))).inter
      (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
        isClosed_eq ((continuous_apply k).comp hpμ) continuous_const)
  exact hB.of_isClosed_subset hclosed hsub

end OperationalBoundsSection

section EulerAndMPC
variable {Vs Vw E : Type*} [Fintype Vs] [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E]

/-- Implicit backward-Euler step constraint (`\eqref{eq:OCP_dynamics}`) for the nonlinear network
dynamics `\eqref{eq:ode_system}` over a time interval of duration $\Delta t$. -/
def IsNonlinearEulerStep (G : GasNetwork Vs Vw E) (Δt : ℝ) (ρPrev : Vw → ℝ) (φPrev : E → ℝ)
    (s : Vs → ℝ) (w : Vw → ℝ) (ρ : Vw → ℝ) (φ μ : E → ℝ) : Prop :=
  (∀ j : Vw, 0 < ρ j) ∧
    Sum.elim ρ φ = Sum.elim ρPrev φPrev + Δt • G.nonlinearStateRhs ρ φ μ s w

lemma isNonlinearEulerStep_def (G : GasNetwork Vs Vw E) (Δt : ℝ) (ρPrev : Vw → ℝ) (φPrev : E → ℝ)
    (s : Vs → ℝ) (w : Vw → ℝ) (ρ : Vw → ℝ) (φ μ : E → ℝ) :
    G.IsNonlinearEulerStep Δt ρPrev φPrev s w ρ φ μ =
      ((∀ j : Vw, 0 < ρ j) ∧
        Sum.elim ρ φ = Sum.elim ρPrev φPrev + Δt • G.nonlinearStateRhs ρ φ μ s w) := by rfl

@[simp, grind =] lemma isNonlinearEulerStep_iff (G : GasNetwork Vs Vw E) (Δt : ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) (ρ : Vw → ℝ) (φ μ : E → ℝ) :
    G.IsNonlinearEulerStep Δt ρPrev φPrev s w ρ φ μ ↔
      (∀ j : Vw, 0 < ρ j) ∧
        Sum.elim ρ φ = Sum.elim ρPrev φPrev + Δt • G.nonlinearStateRhs ρ φ μ s w := Iff.rfl

/-- Componentwise density and flux balance form of `IsNonlinearEulerStep`. -/
theorem isNonlinearEulerStep_iff_componentwise (G : GasNetwork Vs Vw E) (Δt : ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) (ρ : Vw → ℝ) (φ μ : E → ℝ) :
    G.IsNonlinearEulerStep Δt ρPrev φPrev s w ρ φ μ ↔
      (∀ j : Vw, 0 < ρ j) ∧
        (∀ j : Vw, ρ j = ρPrev j + Δt * G.nonlinearDensityRhs φ w j) ∧
        (∀ k : E, φ k = φPrev k + Δt * G.nonlinearFluxRhs ρ φ μ s k) := by
  rw [isNonlinearEulerStep_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [funext_iff, Sum.forall]
  simp [smul_eq_mul]

/-- Any positive-density equilibrium of `nonlinearStateRhs` satisfies `IsNonlinearEulerStep` for
every step size $\Delta t$. -/
theorem isNonlinearEulerStep_of_steady {G : GasNetwork Vs Vw E} (Δt : ℝ) {ρ : Vw → ℝ}
    {φ μ : E → ℝ} {s : Vs → ℝ} {w : Vw → ℝ} (hρ : ∀ j : Vw, 0 < ρ j)
    (hsteady : G.nonlinearStateRhs ρ φ μ s w = 0) :
    G.IsNonlinearEulerStep Δt ρ φ s w ρ φ μ := by
  rw [isNonlinearEulerStep_iff, hsteady, smul_zero, add_zero]
  exact ⟨hρ, rfl⟩

/-- Implicit backward-Euler step constraint (`\eqref{eq:OCP_dynamics}`) for the adaptive
linearized network dynamics `\eqref{eq:linsys}` about $(\overline{\bm{\rho}}, \overline{\varphi},
\overline{\mu}, \overline{\bm{s}})$. -/
def IsLinearEulerStep (G : GasNetwork Vs Vw E) (Δt : ℝ) (ρBar : Vw → ℝ) (φBar μBar : E → ℝ)
    (sBar : Vs → ℝ) (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ)
    (ρ : Vw → ℝ) (φ μ : E → ℝ) : Prop :=
  Sum.elim ρ φ = Sum.elim ρPrev φPrev + Δt • G.linearStateRhs ρBar φBar μBar sBar ρ φ μ s w

lemma isLinearEulerStep_def (G : GasNetwork Vs Vw E) (Δt : ℝ) (ρBar : Vw → ℝ) (φBar μBar : E → ℝ)
    (sBar : Vs → ℝ) (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ)
    (ρ : Vw → ℝ) (φ μ : E → ℝ) :
    G.IsLinearEulerStep Δt ρBar φBar μBar sBar ρPrev φPrev s w ρ φ μ =
      (Sum.elim ρ φ =
        Sum.elim ρPrev φPrev + Δt • G.linearStateRhs ρBar φBar μBar sBar ρ φ μ s w) := by rfl

@[simp, grind =] lemma isLinearEulerStep_iff (G : GasNetwork Vs Vw E) (Δt : ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ) (ρPrev : Vw → ℝ) (φPrev : E → ℝ)
    (s : Vs → ℝ) (w : Vw → ℝ) (ρ : Vw → ℝ) (φ μ : E → ℝ) :
    G.IsLinearEulerStep Δt ρBar φBar μBar sBar ρPrev φPrev s w ρ φ μ ↔
      Sum.elim ρ φ =
        Sum.elim ρPrev φPrev + Δt • G.linearStateRhs ρBar φBar μBar sBar ρ φ μ s w := Iff.rfl

/-- Any positive-density equilibrium of `nonlinearStateRhs` is also an exact stationary step of
the adaptive linearized backward-Euler dynamics `IsLinearEulerStep` at that nominal point. -/
theorem isLinearEulerStep_of_nonlinear_steady {G : GasNetwork Vs Vw E} (Δt : ℝ) {ρ : Vw → ℝ}
    {φ μ : E → ℝ} {s : Vs → ℝ} {w : Vw → ℝ} (hρ : ∀ j : Vw, 0 < ρ j)
    (hsteady : G.nonlinearStateRhs ρ φ μ s w = 0) :
    G.IsLinearEulerStep Δt ρ φ μ s ρ φ s w ρ φ μ := by
  have hlin := (G.hasFDerivAt_nonlinearStateRhs hρ φ μ s w).2 ρ φ μ s w
  simp only [sub_self, map_zero, add_zero, hsteady] at hlin
  rw [isLinearEulerStep_iff, ← hlin, smul_zero, add_zero]

omit [Fintype Vs] [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E] in
private lemma supplyIncidence_affineCombination (G : GasNetwork Vs Vw E)
    (μ₁ μ₂ : E → ℝ) (a b : ℝ) (_hab : a + b = 1) :
    G.supplyIncidence (a • μ₁ + b • μ₂) = a • G.supplyIncidence μ₁ + b • G.supplyIncidence μ₂ := by
  classical
  ext k i
  simp only [supplyIncidence_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  split_ifs
  · ring
  · simp

omit [Fintype Vs] [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E] in
private lemma withdrawalIncidence_affineCombination (G : GasNetwork Vs Vw E)
    (μ₁ μ₂ : E → ℝ) (a b : ℝ) (hab : a + b = 1) :
    G.withdrawalIncidence (a • μ₁ + b • μ₂) =
      a • G.withdrawalIncidence μ₁ + b • G.withdrawalIncidence μ₂ := by
  classical
  ext k j
  simp only [withdrawalIncidence_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  split_ifs
  · ring
  · calc (1 : ℝ) = (a + b) * 1 := by rw [hab, one_mul]
      _ = a * 1 + b * 1 := by ring
  · simp

private lemma sumElim_affineCombination {Vw E : Type*} (ρ₁ ρ₂ : Vw → ℝ) (φ₁ φ₂ : E → ℝ)
    (a b : ℝ) :
    Sum.elim (a • ρ₁ + b • ρ₂) (a • φ₁ + b • φ₂) =
      a • Sum.elim ρ₁ φ₁ + b • Sum.elim ρ₂ φ₂ := by
  ext u; rcases u with j | k <;> simp

/-- `linearStateRhs` preserves affine combinations in `(ρ, φ, μ)`. -/
theorem linearStateRhs_affineCombination (G : GasNetwork Vs Vw E)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρ₁ ρ₂ : Vw → ℝ) (φ₁ φ₂ μ₁ μ₂ : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    G.linearStateRhs ρBar φBar μBar sBar
        (a • ρ₁ + b • ρ₂) (a • φ₁ + b • φ₂) (a • μ₁ + b • μ₂) s w =
      a • G.linearStateRhs ρBar φBar μBar sBar ρ₁ φ₁ μ₁ s w +
        b • G.linearStateRhs ρBar φBar μBar sBar ρ₂ φ₂ μ₂ s w := by
  rw [linearStateRhs_def, linearStateRhs_def, linearStateRhs_def, sumElim_affineCombination,
    G.supplyIncidence_affineCombination μ₁ μ₂ a b hab,
    G.withdrawalIncidence_affineCombination μ₁ μ₂ a b hab]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec]
  ext u; rcases u with j | k
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Sum.elim_inl, nominalOffset_inl,
      smul_eq_mul]
    have hw : (G.massMatrix⁻¹ *ᵥ w) j = (a + b) * (G.massMatrix⁻¹ *ᵥ w) j := by
      rw [hab, one_mul]
    linear_combination -hw
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Sum.elim_inr, smul_eq_mul]
    have hconst :
        (G.nominalOffset ρBar φBar μBar sBar (Sum.inr k) -
          G.soundSpeed ^ 2 * ((G.lengthMatrix⁻¹ *ᵥ (G.supplyIncidence μBar *ᵥ s)) k)) =
        (a + b) * (G.nominalOffset ρBar φBar μBar sBar (Sum.inr k) -
          G.soundSpeed ^ 2 * ((G.lengthMatrix⁻¹ *ᵥ (G.supplyIncidence μBar *ᵥ s)) k)) := by
      rw [hab, one_mul]
    linear_combination hconst

/-- `IsLinearEulerStep` is closed under affine combinations of `(ρPrev, φPrev, ρ, φ, μ)`. -/
lemma isLinearEulerStep_affineCombination (G : GasNetwork Vs Vw E) (Δt : ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    {ρPrev₁ ρPrev₂ : Vw → ℝ} {φPrev₁ φPrev₂ : E → ℝ} {s : Vs → ℝ} {w : Vw → ℝ}
    {ρ₁ ρ₂ : Vw → ℝ} {φ₁ φ₂ μ₁ μ₂ : E → ℝ}
    (h1 : G.IsLinearEulerStep Δt ρBar φBar μBar sBar ρPrev₁ φPrev₁ s w ρ₁ φ₁ μ₁)
    (h2 : G.IsLinearEulerStep Δt ρBar φBar μBar sBar ρPrev₂ φPrev₂ s w ρ₂ φ₂ μ₂)
    {a b : ℝ} (hab : a + b = 1) :
    G.IsLinearEulerStep Δt ρBar φBar μBar sBar
      (a • ρPrev₁ + b • ρPrev₂) (a • φPrev₁ + b • φPrev₂) s w
      (a • ρ₁ + b • ρ₂) (a • φ₁ + b • φ₂) (a • μ₁ + b • μ₂) := by
  rw [isLinearEulerStep_iff] at h1 h2 ⊢
  rw [sumElim_affineCombination, sumElim_affineCombination,
    G.linearStateRhs_affineCombination _ _ _ _ _ _ _ _ _ _ _ _ hab, h1, h2]
  ext u; rcases u with j | k <;> simp [smul_eq_mul] <;> ring

/-- The single-step adaptive linearized backward-Euler constraint set is convex. -/
theorem convex_isLinearEulerStep (G : GasNetwork Vs Vw E) (Δt : ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) :
    Convex ℝ {x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) |
      G.IsLinearEulerStep Δt ρBar φBar μBar sBar ρPrev φPrev s w x.1 x.2.1 x.2.2} := by
  intro x hx y hy a b _ _ hab
  have hstep := G.isLinearEulerStep_affineCombination Δt ρBar φBar μBar sBar hx hy hab
  have hp : a • ρPrev + b • ρPrev = ρPrev := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * ρPrev j + b * ρPrev j = (a + b) * ρPrev j := by ring
      _ = 1 * ρPrev j := by rw [hab]
      _ = ρPrev j := one_mul _
  have hq : a • φPrev + b • φPrev = φPrev := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * φPrev k + b * φPrev k = (a + b) * φPrev k := by ring
      _ = 1 * φPrev k := by rw [hab]
      _ = φPrev k := one_mul _
  rwa [hp, hq] at hstep

/-- Continuity of `linearStateRhs` in `(ρ, φ, μ)`. -/
theorem continuous_linearStateRhs (G : GasNetwork Vs Vw E)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) :
    Continuous fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
      G.linearStateRhs ρBar φBar μBar sBar x.1 x.2.1 x.2.2 s w := by
  classical
  let pφ : (Vw → ℝ) × (E → ℝ) × (E → ℝ) → E → ℝ := fun x ↦ x.2.1
  let pμ : (Vw → ℝ) × (E → ℝ) × (E → ℝ) → E → ℝ := fun x ↦ x.2.2
  have hpφ : Continuous pφ := continuous_fst.comp continuous_snd
  have hpμ : Continuous pμ := continuous_snd.comp continuous_snd
  refine continuous_pi fun u ↦ ?_
  rcases u with j | k
  · simp only [linearStateRhs_def, Pi.add_apply, Pi.sub_apply, Sum.elim_inl, nominalOffset_inl,
      Matrix.mulVec, dotProduct]
    refine ((continuous_finsetSum _ _ fun v _ ↦ ?_).sub continuous_const).add continuous_const
    rcases v with j' | k'
    · exact continuous_const.mul ((continuous_apply j').comp continuous_fst)
    · exact continuous_const.mul ((continuous_apply k').comp hpφ)
  · simp only [linearStateRhs_def, Pi.add_apply, Pi.sub_apply, Sum.elim_inr, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, supplyIncidence_apply, withdrawalIncidence_apply]
    refine (((continuous_finsetSum _ _ fun v _ ↦ ?_).sub (continuous_const.mul ?_)).add
      continuous_const)
    · rcases v with j' | k'
      · exact continuous_const.mul ((continuous_apply j').comp continuous_fst)
      · exact continuous_const.mul ((continuous_apply k').comp hpφ)
    · refine continuous_finsetSum _ _ fun k' _ ↦ continuous_const.mul ?_
      refine ((continuous_finsetSum _ _ fun i _ ↦ ?_).add
        (continuous_finsetSum _ _ fun j' _ ↦ ?_)).add continuous_const
      · split_ifs
        · exact ((continuous_apply k').comp hpμ).neg.mul continuous_const
        · exact continuous_const
      · split_ifs
        · exact ((continuous_apply k').comp hpμ).neg.mul continuous_const
        · exact continuous_const
        · exact continuous_const

/-- The single-step adaptive linearized backward-Euler constraint set is closed. -/
theorem isClosed_isLinearEulerStep (G : GasNetwork Vs Vw E) (Δt : ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) :
    IsClosed {x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) |
      G.IsLinearEulerStep Δt ρBar φBar μBar sBar ρPrev φPrev s w x.1 x.2.1 x.2.2} := by
  let pφ : (Vw → ℝ) × (E → ℝ) × (E → ℝ) → E → ℝ := fun x ↦ x.2.1
  have hpφ : Continuous pφ := continuous_fst.comp continuous_snd
  have hcontL : Continuous fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦ Sum.elim x.1 x.2.1 := by
    refine continuous_pi fun u ↦ ?_
    rcases u with j | k
    · exact (continuous_apply j).comp continuous_fst
    · exact (continuous_apply k).comp hpφ
  have hcontR : Continuous fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
      Sum.elim ρPrev φPrev + Δt • G.linearStateRhs ρBar φBar μBar sBar x.1 x.2.1 x.2.2 s w :=
    continuous_const.add
      ((G.continuous_linearStateRhs ρBar φBar μBar sBar s w).const_smul Δt)
  exact isClosed_eq hcontL hcontR

/-- Feasible set for the single-step nonlinear MPC subproblem (`\eqref{eq:feed_ocp}`). -/
def nonlinearMPCStepFeasibleSet (G : GasNetwork Vs Vw E) (Δt : ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) :
    Set ((Vw → ℝ) × (E → ℝ) × (E → ℝ)) :=
  {x | G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2 ∧
    G.IsNonlinearEulerStep Δt ρPrev φPrev s w x.1 x.2.1 x.2.2}

lemma nonlinearMPCStepFeasibleSet_def (G : GasNetwork Vs Vw E) (Δt : ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) :
    G.nonlinearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax ρPrev φPrev s w =
      {x | G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2 ∧
        G.IsNonlinearEulerStep Δt ρPrev φPrev s w x.1 x.2.1 x.2.2} := by rfl

/-- Feasible set for the single-step adaptive linear MPC subproblem (`\eqref{eq:feed_ocp}`). -/
def linearMPCStepFeasibleSet (G : GasNetwork Vs Vw E) (Δt : ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) :
    Set ((Vw → ℝ) × (E → ℝ) × (E → ℝ)) :=
  {x | G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2 ∧
    G.IsLinearEulerStep Δt ρBar φBar μBar sBar ρPrev φPrev s w x.1 x.2.1 x.2.2}

lemma linearMPCStepFeasibleSet_def (G : GasNetwork Vs Vw E) (Δt : ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) :
    G.linearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax
        ρBar φBar μBar sBar ρPrev φPrev s w =
      {x | G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2 ∧
        G.IsLinearEulerStep Δt ρBar φBar μBar sBar ρPrev φPrev s w x.1 x.2.1 x.2.2} := by rfl

/-- Global optimality predicate for the single-step nonlinear MPC subproblem
(`\eqref{eq:feed_ocp}`). -/
def IsNonlinearMPCStepOptimal (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp Δt : ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ)
    (ρStar : Vw → ℝ) (φStar μStar : E → ℝ) : Prop :=
  (ρStar, φStar, μStar) ∈
      G.nonlinearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax ρPrev φPrev s w ∧
    IsMinOn (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦ G.nonlinearStepCost c γExp x.2.1 x.2.2)
      (G.nonlinearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax ρPrev φPrev s w)
      (ρStar, φStar, μStar)

lemma isNonlinearMPCStepOptimal_def (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp Δt : ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ)
    (ρStar : Vw → ℝ) (φStar μStar : E → ℝ) :
    G.IsNonlinearMPCStepOptimal c γExp Δt ρMin ρMax φMin φMax μMax
        ρPrev φPrev s w ρStar φStar μStar =
      ((ρStar, φStar, μStar) ∈
          G.nonlinearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax ρPrev φPrev s w ∧
        IsMinOn (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦ G.nonlinearStepCost c γExp x.2.1 x.2.2)
          (G.nonlinearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax ρPrev φPrev s w)
          (ρStar, φStar, μStar)) := by rfl

/-- Global optimality predicate for the single-step adaptive linear MPC subproblem
(`\eqref{eq:feed_ocp}`). -/
def IsLinearMPCStepOptimal (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp Δt : ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ)
    (ρStar : Vw → ℝ) (φStar μStar : E → ℝ) : Prop :=
  (ρStar, φStar, μStar) ∈
      G.linearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax
        ρBar φBar μBar sBar ρPrev φPrev s w ∧
    IsMinOn (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
        G.linearStepCost c γExp φBar μBar x.2.1 x.2.2)
      (G.linearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax
        ρBar φBar μBar sBar ρPrev φPrev s w)
      (ρStar, φStar, μStar)

lemma isLinearMPCStepOptimal_def (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp Δt : ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ)
    (ρStar : Vw → ℝ) (φStar μStar : E → ℝ) :
    G.IsLinearMPCStepOptimal c γExp Δt ρMin ρMax φMin φMax μMax
        ρBar φBar μBar sBar ρPrev φPrev s w ρStar φStar μStar =
      ((ρStar, φStar, μStar) ∈
          G.linearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax
            ρBar φBar μBar sBar ρPrev φPrev s w ∧
        IsMinOn (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
            G.linearStepCost c γExp φBar μBar x.2.1 x.2.2)
          (G.linearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax
            ρBar φBar μBar sBar ρPrev φPrev s w)
          (ρStar, φStar, μStar)) := by rfl

/-- The feasible set of the single-step linear MPC optimization problem is convex. -/
theorem convex_linearMPCStepFeasibleSet (G : GasNetwork Vs Vw E) (Δt : ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) :
    Convex ℝ (G.linearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax
      ρBar φBar μBar sBar ρPrev φPrev s w) :=
  (G.convex_inOperationalBounds ρMin ρMax φMin φMax μMax).inter
    (G.convex_isLinearEulerStep Δt ρBar φBar μBar sBar ρPrev φPrev s w)

/-- The feasible set of the single-step linear MPC optimization problem is compact. -/
theorem isCompact_linearMPCStepFeasibleSet (G : GasNetwork Vs Vw E) (Δt : ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ) :
    IsCompact (G.linearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax
      ρBar φBar μBar sBar ρPrev φPrev s w) :=
  (G.isCompact_inOperationalBounds ρMin ρMax φMin φMax μMax).inter_right
    (G.isClosed_isLinearEulerStep Δt ρBar φBar μBar sBar ρPrev φPrev s w)

/-- Whenever the single-step linear MPC feasible set is nonempty, a globally optimal solution
exists by compactness and continuity. -/
theorem exists_isLinearMPCStepOptimal (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp Δt : ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ)
    (hne : (G.linearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax
      ρBar φBar μBar sBar ρPrev φPrev s w).Nonempty) :
    ∃ (ρStar : Vw → ℝ) (φStar μStar : E → ℝ),
      G.IsLinearMPCStepOptimal c γExp Δt ρMin ρMax φMin φMax μMax
        ρBar φBar μBar sBar ρPrev φPrev s w ρStar φStar μStar := by
  obtain ⟨⟨ρStar, φStar, μStar⟩, hmem, hmin⟩ :=
    (G.isCompact_linearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax
      ρBar φBar μBar sBar ρPrev φPrev s w).exists_isMinOn hne
      (G.continuous_linearStepCost c γExp φBar μBar).continuousOn
  exact ⟨ρStar, φStar, μStar, hmem, hmin⟩

/-- Convexity of the single-step linear MPC problem ensures that every local optimal solution on
its feasible set is globally optimal (`sec:MPC`). -/
theorem isLinearMPCStepOptimal_of_isLocalMinOn (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp Δt : ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) (sBar : Vs → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ)
    {ρStar : Vw → ℝ} {φStar μStar : E → ℝ}
    (hmem : (ρStar, φStar, μStar) ∈
      G.linearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax
        ρBar φBar μBar sBar ρPrev φPrev s w)
    (hloc : IsLocalMinOn
      (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦ G.linearStepCost c γExp φBar μBar x.2.1 x.2.2)
      (G.linearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax
        ρBar φBar μBar sBar ρPrev φPrev s w)
      (ρStar, φStar, μStar)) :
    G.IsLinearMPCStepOptimal c γExp Δt ρMin ρMax φMin φMax μMax
      ρBar φBar μBar sBar ρPrev φPrev s w ρStar φStar μStar := by
  refine ⟨hmem, IsMinOn.of_isLocalMinOn_of_convexOn hmem hloc ?_⟩
  exact (G.convexOn_linearStepCost c γExp φBar μBar).subset (Set.subset_univ _)
    (G.convex_linearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax
      ρBar φBar μBar sBar ρPrev φPrev s w)

/-- `nonlinearStateRhs` is continuous in `(ρ, φ, μ)` on the positive-density domain
$\{\bm{\rho} > 0\}$. -/
theorem continuousOn_nonlinearStateRhs (G : GasNetwork Vs Vw E) (s : Vs → ℝ) (w : Vw → ℝ) :
    ContinuousOn
      (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦ G.nonlinearStateRhs x.1 x.2.1 x.2.2 s w)
      {x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) | ∀ j : Vw, 0 < x.1 j} := by
  let pφ : (Vw → ℝ) × (E → ℝ) × (E → ℝ) → E → ℝ := fun x ↦ x.2.1
  let pμ : (Vw → ℝ) × (E → ℝ) × (E → ℝ) → E → ℝ := fun x ↦ x.2.2
  have hpφ : Continuous pφ := continuous_fst.comp continuous_snd
  have hpμ : Continuous pμ := continuous_snd.comp continuous_snd
  refine continuousOn_pi.mpr fun u ↦ ?_
  rcases u with j | k
  · simp only [nonlinearStateRhs_inl, nonlinearDensityRhs_def, Matrix.mulVec, dotProduct,
      Pi.sub_apply]
    have hcont : Continuous fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
        ∑ j' : Vw, G.massMatrix⁻¹ j j' *
          ((∑ k' : E, (G.signedIncidenceᵀ * G.areaMatrix) j' k' * x.2.1 k') - w j') := by
      refine continuous_finsetSum _ _ fun j' _ ↦ continuous_const.mul ?_
      exact (continuous_finsetSum _ _ fun k' _ ↦
        continuous_const.mul ((continuous_apply k').comp hpφ)).sub continuous_const
    exact hcont.continuousOn
  · simp only [nonlinearStateRhs_inr, nonlinearFluxRhs_apply]
    have hdst : Continuous fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦ x.1 (G.dstWithdrawal k) :=
      (continuous_apply (G.dstWithdrawal k)).comp continuous_fst
    have hsrc : Continuous fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
        Sum.elim s x.1 (G.src k) := by
      cases G.src k with
      | inl i => exact continuous_const
      | inr j => exact (continuous_apply j).comp continuous_fst
    have hμk : Continuous fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦ x.2.2 k :=
      (continuous_apply k).comp hpμ
    have hφk : Continuous fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦ x.2.1 k :=
      (continuous_apply k).comp hpφ
    have hterm1 : ContinuousOn (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
        -(G.soundSpeed ^ 2) * (x.1 (G.dstWithdrawal k) - x.2.2 k * Sum.elim s x.1 (G.src k)) /
          G.length k)
        {x | ∀ j : Vw, 0 < x.1 j} :=
      ((continuous_const.mul (hdst.sub (hμk.mul hsrc))).div_const (G.length k)).continuousOn
    have hterm2 : ContinuousOn (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
        (G.friction k / (2 * G.diameter k)) * (x.2.1 k * |x.2.1 k| / x.1 (G.dstWithdrawal k)))
        {x | ∀ j : Vw, 0 < x.1 j} :=
      continuousOn_const.mul
        ((hφk.mul hφk.abs).continuousOn.div hdst.continuousOn
          fun x hx ↦ (hx (G.dstWithdrawal k)).ne')
    exact hterm1.sub hterm2

/-- Under strictly positive density lower bounds, the single-step nonlinear MPC feasible set is
compact. -/
theorem isCompact_nonlinearMPCStepFeasibleSet (G : GasNetwork Vs Vw E) (Δt : ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ)
    (hρMin : ∀ j : Vw, 0 < ρMin j) :
    IsCompact (G.nonlinearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax ρPrev φPrev s w) := by
  let B : Set ((Vw → ℝ) × (E → ℝ) × (E → ℝ)) :=
    {x | G.InOperationalBounds ρMin ρMax φMin φMax μMax x.1 x.2.1 x.2.2}
  have hB : IsCompact B := G.isCompact_inOperationalBounds ρMin ρMax φMin φMax μMax
  have hBpos : B ⊆ {x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) | ∀ j : Vw, 0 < x.1 j} :=
    fun _ hx j ↦ inOperationalBounds_rho_pos hρMin hx j
  let pφ : (Vw → ℝ) × (E → ℝ) × (E → ℝ) → E → ℝ := fun x ↦ x.2.1
  have hpφ : Continuous pφ := continuous_fst.comp continuous_snd
  have hcontL : Continuous fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦ Sum.elim x.1 x.2.1 := by
    refine continuous_pi fun u ↦ ?_
    rcases u with j | k
    · exact (continuous_apply j).comp continuous_fst
    · exact (continuous_apply k).comp hpφ
  have hcontR : ContinuousOn (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
      Sum.elim ρPrev φPrev + Δt • G.nonlinearStateRhs x.1 x.2.1 x.2.2 s w) B :=
    continuousOn_const.add
      (((G.continuousOn_nonlinearStateRhs s w).mono hBpos).const_smul Δt)
  have hdiff : ContinuousOn (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
      Sum.elim x.1 x.2.1 - (Sum.elim ρPrev φPrev + Δt • G.nonlinearStateRhs x.1 x.2.1 x.2.2 s w))
      B :=
    hcontL.continuousOn.sub hcontR
  have heq : G.nonlinearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax ρPrev φPrev s w =
      B ∩ (fun x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) ↦
        Sum.elim x.1 x.2.1 -
          (Sum.elim ρPrev φPrev + Δt • G.nonlinearStateRhs x.1 x.2.1 x.2.2 s w)) ⁻¹' {0} := by
    ext x
    simp only [nonlinearMPCStepFeasibleSet_def, isNonlinearEulerStep_iff, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero, B]
    exact ⟨fun ⟨hb, _, hstep⟩ ↦ ⟨hb, hstep⟩,
      fun ⟨hb, hstep⟩ ↦ ⟨hb, fun j ↦ inOperationalBounds_rho_pos hρMin hb j, hstep⟩⟩
  rw [heq]
  exact hB.of_isClosed_subset (hdiff.preimage_isClosed_of_isClosed hB.isClosed isClosed_singleton)
    Set.inter_subset_left

/-- Under strictly positive density lower bounds, whenever the single-step nonlinear MPC feasible
set is nonempty, a globally optimal solution exists by compactness and continuity. -/
theorem exists_isNonlinearMPCStepOptimal (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp Δt : ℝ)
    (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρPrev : Vw → ℝ) (φPrev : E → ℝ) (s : Vs → ℝ) (w : Vw → ℝ)
    (hρMin : ∀ j : Vw, 0 < ρMin j)
    (hne : (G.nonlinearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax ρPrev φPrev s w).Nonempty) :
    ∃ (ρStar : Vw → ℝ) (φStar μStar : E → ℝ),
      G.IsNonlinearMPCStepOptimal c γExp Δt ρMin ρMax φMin φMax μMax
        ρPrev φPrev s w ρStar φStar μStar := by
  have hsub : G.nonlinearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax ρPrev φPrev s w ⊆
      {x : (Vw → ℝ) × (E → ℝ) × (E → ℝ) | ∀ k ∈ G.compressors, 0 < x.2.2 k} := by
    intro x hx k hk
    rw [nonlinearMPCStepFeasibleSet_def] at hx
    exact lt_of_lt_of_le zero_lt_one (hx.1.2.2.1.1 k hk)
  obtain ⟨⟨ρStar, φStar, μStar⟩, hmem, hmin⟩ :=
    (G.isCompact_nonlinearMPCStepFeasibleSet Δt ρMin ρMax φMin φMax μMax
      ρPrev φPrev s w hρMin).exists_isMinOn hne
      ((G.continuousOn_nonlinearStepCost c γExp).mono hsub)
  exact ⟨ρStar, φStar, μStar, hmem, hmin⟩

/-- Recursive $m_T$-step nonlinear MPC trajectory over sampling times $t_0, \dots, t_{m_T}$. -/
def IsNonlinearMPCTrajectory {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    (ρ : Fin (m_T + 1) → Vw → ℝ) (φ : Fin (m_T + 1) → E → ℝ)
    (μ : Fin m_T → E → ℝ) : Prop :=
  ρ 0 = ρInit ∧ φ 0 = φInit ∧
    ∀ m : Fin m_T,
      G.IsNonlinearMPCStepOptimal c γExp (t m.succ - t m.castSucc)
        ρMin ρMax φMin φMax μMax
        (ρ m.castSucc) (φ m.castSucc) (s m) (w m)
        (ρ m.succ) (φ m.succ) (μ m)

lemma isNonlinearMPCTrajectory_def {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    (ρ : Fin (m_T + 1) → Vw → ℝ) (φ : Fin (m_T + 1) → E → ℝ)
    (μ : Fin m_T → E → ℝ) :
    G.IsNonlinearMPCTrajectory c γExp t ρMin ρMax φMin φMax μMax
        ρInit φInit s w ρ φ μ =
      (ρ 0 = ρInit ∧ φ 0 = φInit ∧
        ∀ m : Fin m_T,
          G.IsNonlinearMPCStepOptimal c γExp (t m.succ - t m.castSucc)
            ρMin ρMax φMin φMax μMax
            (ρ m.castSucc) (φ m.castSucc) (s m) (w m)
            (ρ m.succ) (φ m.succ) (μ m)) := by rfl

/-- Recursive $m_T$-step adaptive linear MPC trajectory updating nominal state, control, and
supply boundary conditions at each sampling time (`sec:MPC`). -/
def IsLinearMPCTrajectory {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρInit : Vw → ℝ) (φInit μInit : E → ℝ) (sInit : Vs → ℝ)
    (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    (ρ : Fin (m_T + 1) → Vw → ℝ) (φ : Fin (m_T + 1) → E → ℝ)
    (μ : Fin m_T → E → ℝ) : Prop :=
  ρ 0 = ρInit ∧ φ 0 = φInit ∧
    ∀ m : Fin m_T,
      let μBar := if (m : ℕ) = 0 then μInit else μ ⟨(m : ℕ) - 1, by omega⟩
      let sBar := if (m : ℕ) = 0 then sInit else s ⟨(m : ℕ) - 1, by omega⟩
      G.IsLinearMPCStepOptimal c γExp (t m.succ - t m.castSucc)
        ρMin ρMax φMin φMax μMax
        (ρ m.castSucc) (φ m.castSucc) μBar sBar
        (ρ m.castSucc) (φ m.castSucc) (s m) (w m)
        (ρ m.succ) (φ m.succ) (μ m)

lemma isLinearMPCTrajectory_def {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρInit : Vw → ℝ) (φInit μInit : E → ℝ) (sInit : Vs → ℝ)
    (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    (ρ : Fin (m_T + 1) → Vw → ℝ) (φ : Fin (m_T + 1) → E → ℝ)
    (μ : Fin m_T → E → ℝ) :
    G.IsLinearMPCTrajectory c γExp t ρMin ρMax φMin φMax μMax
        ρInit φInit μInit sInit s w ρ φ μ =
      (ρ 0 = ρInit ∧ φ 0 = φInit ∧
        ∀ m : Fin m_T,
          let μBar := if (m : ℕ) = 0 then μInit else μ ⟨(m : ℕ) - 1, by omega⟩
          let sBar := if (m : ℕ) = 0 then sInit else s ⟨(m : ℕ) - 1, by omega⟩
          G.IsLinearMPCStepOptimal c γExp (t m.succ - t m.castSucc)
            ρMin ρMax φMin φMax μMax
            (ρ m.castSucc) (φ m.castSucc) μBar sBar
            (ρ m.castSucc) (φ m.castSucc) (s m) (w m)
            (ρ m.succ) (φ m.succ) (μ m)) := by rfl

/-- General receding-horizon existence theorem for nonlinear MPC trajectories: under strictly
positive density lower bounds, admissible initial state bounds, and step-wise feasibility from
every operationally bounded previous state, an $m_T$-step nonlinear MPC trajectory exists. -/
theorem exists_isNonlinearMPCTrajectory {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρInit : Vw → ℝ) (φInit : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    (hρMin : ∀ j : Vw, 0 < ρMin j)
    (hρInit : ∀ j : Vw, ρMin j ≤ ρInit j ∧ ρInit j ≤ ρMax j)
    (hφInit : ∀ k : E, φMin k ≤ φInit k ∧ φInit k ≤ φMax k)
    (hfeas : ∀ (m : Fin m_T) (ρPrev : Vw → ℝ) (φPrev : E → ℝ),
      (∀ j : Vw, ρMin j ≤ ρPrev j ∧ ρPrev j ≤ ρMax j) →
      (∀ k : E, φMin k ≤ φPrev k ∧ φPrev k ≤ φMax k) →
      (G.nonlinearMPCStepFeasibleSet (t m.succ - t m.castSucc)
        ρMin ρMax φMin φMax μMax ρPrev φPrev (s m) (w m)).Nonempty) :
    ∃ (ρ : Fin (m_T + 1) → Vw → ℝ) (φ : Fin (m_T + 1) → E → ℝ) (μ : Fin m_T → E → ℝ),
      G.IsNonlinearMPCTrajectory c γExp t ρMin ρMax φMin φMax μMax ρInit φInit s w ρ φ μ := by
  induction m_T with
  | zero =>
    exact ⟨fun _ ↦ ρInit, fun _ ↦ φInit, Fin.elim0, rfl, rfl, fun m ↦ Fin.elim0 m⟩
  | succ n ih =>
    have hfeasPre : ∀ (m : Fin n) (ρPrev : Vw → ℝ) (φPrev : E → ℝ),
        (∀ j : Vw, ρMin j ≤ ρPrev j ∧ ρPrev j ≤ ρMax j) →
        (∀ k : E, φMin k ≤ φPrev k ∧ φPrev k ≤ φMax k) →
        (G.nonlinearMPCStepFeasibleSet
          ((t ∘ Fin.castSucc) m.succ - (t ∘ Fin.castSucc) m.castSucc)
          ρMin ρMax φMin φMax μMax ρPrev φPrev
          ((s ∘ Fin.castSucc) m) ((w ∘ Fin.castSucc) m)).Nonempty := by
      intro m ρPrev φPrev hρP hφP
      have hsucc : m.succ.castSucc = m.castSucc.succ := Fin.ext rfl
      simpa only [Function.comp_apply, hsucc] using hfeas m.castSucc ρPrev φPrev hρP hφP
    obtain ⟨ρPre, φPre, μPre, hρ0, hφ0, hPre⟩ :=
      ih (t ∘ Fin.castSucc) (s ∘ Fin.castSucc) (w ∘ Fin.castSucc) hfeasPre
    have hLastBounds : (∀ j : Vw, ρMin j ≤ ρPre (Fin.last n) j ∧ ρPre (Fin.last n) j ≤ ρMax j) ∧
        (∀ k : E, φMin k ≤ φPre (Fin.last n) k ∧ φPre (Fin.last n) k ≤ φMax k) := by
      cases n with
      | zero =>
        change (∀ j : Vw, ρMin j ≤ ρPre 0 j ∧ ρPre 0 j ≤ ρMax j) ∧
          (∀ k : E, φMin k ≤ φPre 0 k ∧ φPre 0 k ≤ φMax k)
        rw [hρ0, hφ0]
        exact ⟨hρInit, hφInit⟩
      | succ k =>
        have hlast : Fin.last (k + 1) = (Fin.last k).succ := rfl
        have hk := hPre (Fin.last k)
        rw [isNonlinearMPCStepOptimal_def, nonlinearMPCStepFeasibleSet_def] at hk
        rw [hlast]
        exact ⟨hk.1.1.1, hk.1.1.2.1⟩
    have hneLast := hfeas (Fin.last n) (ρPre (Fin.last n)) (φPre (Fin.last n))
      hLastBounds.1 hLastBounds.2
    obtain ⟨ρLast, φLast, μLast, hLastOpt⟩ := G.exists_isNonlinearMPCStepOptimal c γExp
      (t (Fin.last n).succ - t (Fin.last n).castSucc) ρMin ρMax φMin φMax μMax
      (ρPre (Fin.last n)) (φPre (Fin.last n)) (s (Fin.last n)) (w (Fin.last n)) hρMin hneLast
    let ρ : Fin (n + 2) → Vw → ℝ := Fin.snoc ρPre ρLast
    let φ : Fin (n + 2) → E → ℝ := Fin.snoc φPre φLast
    let μ : Fin (n + 1) → E → ℝ := Fin.snoc μPre μLast
    refine ⟨ρ, φ, μ, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [h0]; simp only [ρ, Fin.snoc_castSucc, hρ0]
    · have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [h0]; simp only [φ, Fin.snoc_castSucc, hφ0]
    · intro m
      refine Fin.lastCases ?_ (fun m' ↦ ?_) m
      · have hρL : ρ (Fin.last n).succ = ρLast := by
          change ρ (Fin.last (n + 1)) = ρLast
          exact Fin.snoc_last _ _
        have hφL : φ (Fin.last n).succ = φLast := by
          change φ (Fin.last (n + 1)) = φLast
          exact Fin.snoc_last _ _
        have hμL : μ (Fin.last n) = μLast := Fin.snoc_last _ _
        have hρC : ρ (Fin.last n).castSucc = ρPre (Fin.last n) := Fin.snoc_castSucc _ _ _
        have hφC : φ (Fin.last n).castSucc = φPre (Fin.last n) := Fin.snoc_castSucc _ _ _
        rw [hρC, hφC, hρL, hφL, hμL]
        exact hLastOpt
      · have hsucc : m'.castSucc.succ = m'.succ.castSucc := Fin.ext rfl
        rw [hsucc]
        simp only [ρ, φ, μ, Fin.snoc_castSucc]
        exact hPre m'

/-- General receding-horizon existence theorem for adaptive linear MPC trajectories: under
operationally bounded initial state/control and step-wise feasibility from every operationally
bounded nominal point, an $m_T$-step adaptive linear MPC trajectory exists. -/
theorem exists_isLinearMPCTrajectory {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ) (γExp : ℝ)
    (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρInit : Vw → ℝ) (φInit μInit : E → ℝ) (sInit : Vs → ℝ)
    (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    (hInit : G.InOperationalBounds ρMin ρMax φMin φMax μMax ρInit φInit μInit)
    (hfeas : ∀ (m : Fin m_T) (ρPrev : Vw → ℝ) (φPrev μBar : E → ℝ) (sBar : Vs → ℝ),
      G.InOperationalBounds ρMin ρMax φMin φMax μMax ρPrev φPrev μBar →
      (G.linearMPCStepFeasibleSet (t m.succ - t m.castSucc)
        ρMin ρMax φMin φMax μMax ρPrev φPrev μBar sBar ρPrev φPrev (s m) (w m)).Nonempty) :
    ∃ (ρ : Fin (m_T + 1) → Vw → ℝ) (φ : Fin (m_T + 1) → E → ℝ) (μ : Fin m_T → E → ℝ),
      G.IsLinearMPCTrajectory c γExp t ρMin ρMax φMin φMax μMax
        ρInit φInit μInit sInit s w ρ φ μ := by
  induction m_T with
  | zero =>
    exact ⟨fun _ ↦ ρInit, fun _ ↦ φInit, Fin.elim0, rfl, rfl, fun m ↦ Fin.elim0 m⟩
  | succ n ih =>
    have hfeasPre : ∀ (m : Fin n) (ρPrev : Vw → ℝ) (φPrev μBar : E → ℝ) (sBar : Vs → ℝ),
        G.InOperationalBounds ρMin ρMax φMin φMax μMax ρPrev φPrev μBar →
        (G.linearMPCStepFeasibleSet
          ((t ∘ Fin.castSucc) m.succ - (t ∘ Fin.castSucc) m.castSucc)
          ρMin ρMax φMin φMax μMax ρPrev φPrev μBar sBar
          ρPrev φPrev ((s ∘ Fin.castSucc) m) ((w ∘ Fin.castSucc) m)).Nonempty := by
      intro m ρPrev φPrev μBar sBar hbP
      have hsucc : m.succ.castSucc = m.castSucc.succ := Fin.ext rfl
      simpa only [Function.comp_apply, hsucc] using hfeas m.castSucc ρPrev φPrev μBar sBar hbP
    obtain ⟨ρPre, φPre, μPre, hρ0, hφ0, hPre⟩ :=
      ih (t ∘ Fin.castSucc) (s ∘ Fin.castSucc) (w ∘ Fin.castSucc) hfeasPre
    let μBarLast : E → ℝ := if h : n = 0 then μInit else μPre ⟨n - 1, by omega⟩
    let sBarLast : Vs → ℝ := if h : n = 0 then sInit else s ⟨n - 1, by omega⟩
    have hBoundsLast : G.InOperationalBounds ρMin ρMax φMin φMax μMax
        (ρPre (Fin.last n)) (φPre (Fin.last n)) μBarLast := by
      cases n with
      | zero =>
        change G.InOperationalBounds ρMin ρMax φMin φMax μMax (ρPre 0) (φPre 0) μInit
        rw [hρ0, hφ0]
        exact hInit
      | succ k =>
        have hlast : Fin.last (k + 1) = (Fin.last k).succ := rfl
        have hμBar : μBarLast = μPre (Fin.last k) := by
          simp [μBarLast, Fin.last]
        have hk := hPre (Fin.last k)
        dsimp only at hk
        rw [isLinearMPCStepOptimal_def, linearMPCStepFeasibleSet_def] at hk
        rw [hlast, hμBar]
        exact hk.1.1
    have hneLast := hfeas (Fin.last n) (ρPre (Fin.last n)) (φPre (Fin.last n))
      μBarLast sBarLast hBoundsLast
    obtain ⟨ρLast, φLast, μLast, hLastOpt⟩ := G.exists_isLinearMPCStepOptimal c γExp
      (t (Fin.last n).succ - t (Fin.last n).castSucc) ρMin ρMax φMin φMax μMax
      (ρPre (Fin.last n)) (φPre (Fin.last n)) μBarLast sBarLast
      (ρPre (Fin.last n)) (φPre (Fin.last n)) (s (Fin.last n)) (w (Fin.last n)) hneLast
    let ρ : Fin (n + 2) → Vw → ℝ := Fin.snoc ρPre ρLast
    let φ : Fin (n + 2) → E → ℝ := Fin.snoc φPre φLast
    let μ : Fin (n + 1) → E → ℝ := Fin.snoc μPre μLast
    refine ⟨ρ, φ, μ, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [h0]; simp only [ρ, Fin.snoc_castSucc, hρ0]
    · have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [h0]; simp only [φ, Fin.snoc_castSucc, hφ0]
    · intro m
      refine Fin.lastCases ?_ (fun m' ↦ ?_) m
      · have hρL : ρ (Fin.last n).succ = ρLast := by
          change ρ (Fin.last (n + 1)) = ρLast
          exact Fin.snoc_last _ _
        have hφL : φ (Fin.last n).succ = φLast := by
          change φ (Fin.last (n + 1)) = φLast
          exact Fin.snoc_last _ _
        have hμL : μ (Fin.last n) = μLast := Fin.snoc_last _ _
        have hρC : ρ (Fin.last n).castSucc = ρPre (Fin.last n) := Fin.snoc_castSucc _ _ _
        have hφC : φ (Fin.last n).castSucc = φPre (Fin.last n) := Fin.snoc_castSucc _ _ _
        have hμEq : (if ((Fin.last n : Fin (n + 1)) : ℕ) = 0 then μInit
            else μ ⟨((Fin.last n : Fin (n + 1)) : ℕ) - 1, by rw [Fin.val_last]; omega⟩) =
            μBarLast := by
          simp only [Fin.val_last, μBarLast]
          split_ifs with hn
          · rfl
          · have hidx : (⟨n - 1, by omega⟩ : Fin (n + 1)) =
                (⟨n - 1, by omega⟩ : Fin n).castSucc := rfl
            rw [hidx]; exact Fin.snoc_castSucc _ _ _
        have hsEq : (if ((Fin.last n : Fin (n + 1)) : ℕ) = 0 then sInit
            else s ⟨((Fin.last n : Fin (n + 1)) : ℕ) - 1, by rw [Fin.val_last]; omega⟩) =
            sBarLast := by
          simp only [Fin.val_last, sBarLast]
          split_ifs <;> rfl
        dsimp only
        rw [hμEq, hsEq, hρC, hφC, hρL, hφL, hμL]
        exact hLastOpt
      · have hsucc : m'.castSucc.succ = m'.succ.castSucc := Fin.ext rfl
        have hμEq : (if (m'.castSucc : ℕ) = 0 then μInit
            else μ ⟨(m'.castSucc : ℕ) - 1, by have := m'.isLt; simp; omega⟩) =
            (if (m' : ℕ) = 0 then μInit else μPre ⟨(m' : ℕ) - 1, by omega⟩) := by
          simp only [Fin.val_castSucc]
          split_ifs with hm'
          · rfl
          · have hidx : (⟨(m' : ℕ) - 1, by have := m'.isLt; omega⟩ : Fin (n + 1)) =
                (⟨(m' : ℕ) - 1, by have := m'.isLt; omega⟩ : Fin n).castSucc := rfl
            rw [hidx]; exact Fin.snoc_castSucc _ _ _
        have hsEq : (if (m'.castSucc : ℕ) = 0 then sInit
            else s ⟨(m'.castSucc : ℕ) - 1, by have := m'.isLt; simp; omega⟩) =
            (if (m' : ℕ) = 0 then sInit
              else (s ∘ Fin.castSucc) ⟨(m' : ℕ) - 1, by omega⟩) := by
          simp only [Fin.val_castSucc, Function.comp_apply]
          split_ifs <;> rfl
        dsimp only
        rw [hμEq, hsEq, hsucc]
        simp only [ρ, φ, μ, Fin.snoc_castSucc]
        exact hPre m'

/-- Any operationally bounded positive-density equilibrium with unit compression ($\mu \equiv 1$)
under nonnegative lower flux bounds and $\gamma > 1$ produces an explicit stationary nonlinear MPC
trajectory over any horizon $m_T$. -/
theorem isNonlinearMPCTrajectory_of_steady {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ)
    (γExp : ℝ) (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρ₀ : Vw → ℝ) (φ₀ : E → ℝ) (s : Fin m_T → Vs → ℝ) (w : Fin m_T → Vw → ℝ)
    (hγ : 1 < γExp) (hc : ∀ k ∈ G.compressors, 0 ≤ c k) (hφMin : ∀ k : E, 0 ≤ φMin k)
    (hρ₀ : ∀ j : Vw, 0 < ρ₀ j)
    (hb : G.InOperationalBounds ρMin ρMax φMin φMax μMax ρ₀ φ₀ (fun _ ↦ 1))
    (hsteady : ∀ m : Fin m_T, G.nonlinearStateRhs ρ₀ φ₀ (fun _ ↦ 1) (s m) (w m) = 0) :
    G.IsNonlinearMPCTrajectory c γExp t ρMin ρMax φMin φMax μMax ρ₀ φ₀ s w
      (fun _ ↦ ρ₀) (fun _ ↦ φ₀) (fun _ _ ↦ 1) := by
  refine ⟨rfl, rfl, fun m ↦ ?_⟩
  rw [isNonlinearMPCStepOptimal_def, nonlinearMPCStepFeasibleSet_def]
  refine ⟨⟨hb, isNonlinearEulerStep_of_steady (t m.succ - t m.castSucc) hρ₀ (hsteady m)⟩,
    fun x hx ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, inOperationalBounds_iff] at hx
  dsimp only [Set.mem_ofPred_eq]
  rw [nonlinearStepCost_eq_zero_of_mu_eq_one c γExp φ₀ (fun _ _ ↦ rfl)]
  exact nonlinearStepCost_nonneg hγ hc (fun k _ ↦ (hφMin k).trans (hx.1.2.1 k).1) hx.1.2.2.1

/-- Any operationally bounded positive-density equilibrium with unit compression ($\mu \equiv 1$),
nonnegative compressor fluxes $\varphi_0 \ge 0$, and $\gamma > 1$ produces an explicit stationary
adaptive linear MPC trajectory under constant boundary inputs $(s_0, w_0)$ over any horizon
$m_T$. -/
theorem isLinearMPCTrajectory_of_steady {m_T : ℕ} (G : GasNetwork Vs Vw E) (c : E → ℝ)
    (γExp : ℝ) (t : Fin (m_T + 1) → ℝ) (ρMin ρMax : Vw → ℝ) (φMin φMax μMax : E → ℝ)
    (ρ₀ : Vw → ℝ) (φ₀ : E → ℝ) (s₀ : Vs → ℝ) (w₀ : Vw → ℝ)
    (hγ : 1 < γExp) (hc : ∀ k ∈ G.compressors, 0 ≤ c k)
    (hφ₀ : ∀ k ∈ G.compressors, 0 ≤ φ₀ k) (hρ₀ : ∀ j : Vw, 0 < ρ₀ j)
    (hb : G.InOperationalBounds ρMin ρMax φMin φMax μMax ρ₀ φ₀ (fun _ ↦ 1))
    (hsteady : G.nonlinearStateRhs ρ₀ φ₀ (fun _ ↦ 1) s₀ w₀ = 0) :
    G.IsLinearMPCTrajectory c γExp t ρMin ρMax φMin φMax μMax
      ρ₀ φ₀ (fun _ ↦ 1) s₀ (fun _ ↦ s₀) (fun _ ↦ w₀)
      (fun _ ↦ ρ₀) (fun _ ↦ φ₀) (fun _ _ ↦ 1) := by
  refine ⟨rfl, rfl, fun m ↦ ?_⟩
  dsimp only
  simp only [ite_self]
  rw [isLinearMPCStepOptimal_def, linearMPCStepFeasibleSet_def]
  refine ⟨⟨hb, isLinearEulerStep_of_nonlinear_steady (t m.succ - t m.castSucc) hρ₀ hsteady⟩,
    fun x hx ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, inOperationalBounds_iff] at hx
  dsimp only [Set.mem_ofPred_eq]
  rw [linearStepCost_def, linearStepCost_def]
  have h1 : ∀ φ : E → ℝ,
      ∑ k ∈ G.compressorFinset, c k * φ k * ((1 : ℝ) ^ ((γExp - 1) / γExp) - 1) = 0 := fun φ ↦
    Finset.sum_eq_zero fun k _ ↦ by rw [Real.one_rpow, sub_self, mul_zero]
  rw [h1 φ₀, h1 x.2.1, zero_add, zero_add]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkc : k ∈ G.compressors := mem_compressorFinset_iff.mp hk
  simp only [Real.one_rpow, mul_one]
  have hexp : 0 ≤ (γExp - 1) / γExp := div_nonneg (by linarith) (by linarith)
  have hcoeff : 0 ≤ c k * ((γExp - 1) / γExp * φ₀ k) :=
    mul_nonneg (hc k hkc) (mul_nonneg hexp (hφ₀ k hkc))
  exact le_mul_of_one_le_right hcoeff (hx.1.2.2.1.1 k hkc)

end EulerAndMPC

end GasNetwork

end Papers.arxiv_2305_06658
