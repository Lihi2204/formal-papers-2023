module

/- Source paper attribution (adapted work): Shourya Bose, Kejun Chen, and Yu Zhang,
"On LinDistFlow Model Congestion Pricing: Bounding the Changes in Power Tariffs",
arXiv:2305.00400 (2023-04-30), https://arxiv.org/abs/2305.00400.
Copyright © 2023 Shourya Bose, Kejun Chen, and Yu Zhang.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
AI-generated Lean 4 adaptation with no author endorsement. -/

public import Papers.arxiv_2305_00400.Duality
public import Papers.arxiv_2305_00400.Incidence
public import Papers.arxiv_2305_00400.OpfEquivalence
public import TauCeti.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.Calculus.Gradient.Basic

import TauCeti.Analysis.Convex.Differentiability

/-!
# LinDistFlow OPF: Flow and Load Marginal Pricing and Congestion Price Bounds

This module formalizes the marginal pricing formulas and congestion price upper bounds of
Bose, Chen, and Zhang (`arXiv:2305.00400v1`) for the reduced single-phase radial LinDistFlow
Optimal Power Flow (LDF-OPF) problem:

1. **Marginal cost operators**: defines the branch flow
   marginal cost `LinDistFlowOpf.flowMarginalCost` and the load-demand marginal cost
   `LinDistFlowOpf.loadMarginalCost` as gradients of the real representative of `P.reducedOptVal`.
2. **Slater openness neighborhoods**: proves that `P.ReducedSlater ℓ fBar` persists on open
   neighborhoods of `fBar` and `ℓ`, giving effective-domain finiteness `P.reducedOptVal ≠ ⊤`
   locally around Slater points.
3. **Flow marginal costs and branch-limit monotonicity**: shows that under
   Assumption 1 KKT (`P.IsAssumption1Kkt`), `-μ^*` belongs to the subdifferential of
   `f' ↦ P.reducedOptVal ℓ f'` at `fBar`, identifies `P.flowMarginalCost ℓ fBar` with `-μ^*` at
   points of differentiability, and establishes monotonicity (`reducedOptVal_antitone_branchLimit`
   and `reducedObj_le_of_le_branchLimit`) when branch limits tighten.
4. **Congested load marginal costs and price-variation bounds**: shows that
   `P.congestedLoadCost (N.bindingBranches pg qg ℓ fBar) Γ` lies in the subdifferential of
   `ℓ' ↦ P.reducedOptVal ℓ' fBar` at `ℓ`, identifies `P.loadMarginalCost ℓ fBar` with
   `P.congestedLoadCost` (and `-Gᵀ λ^*` in the uncongested case), proves algebraic difference bounds
   `congestedLoadCost_sub_uncongested_real_abs_le` and `_imag_abs_le`, and deduces the Theorem 1
   gradient-level bounds `loadMarginalCost_sub_abs_le_real`, `loadMarginalCost_sub_abs_le_imag`, and
   `loadMarginalCost_sub_abs_le` (along with Slater variants).
5. **Non-vacuity on `case4baNetwork` (`exists_joint_thm1_witness`)**: constructs a concrete radial
   LDF-OPF instance on `case4baNetwork` satisfying every hypothesis of Theorem 1 simultaneously
   with strictly positive congestion bound multiplier, nonempty binding set in the congested regime,
   empty binding set in the uncongested regime, nonzero flow marginal cost sum, and exact tariff
   jump `3`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2305_00400`:
- `LinDistFlowOpf.flowMarginalCost`, `LinDistFlowOpf.loadMarginalCost`.
- `LinDistFlowOpf.ReducedSlater.eventually_reducedSlater_branchLimit`,
  `LinDistFlowOpf.ReducedSlater.eventually_reducedOptVal_ne_top_branchLimit`,
  `LinDistFlowOpf.ReducedSlater.eventually_reducedSlater_loadDemand`,
  `LinDistFlowOpf.ReducedSlater.eventually_reducedOptVal_ne_top_loadDemand`.
- `LinDistFlowOpf.IsAssumption1Kkt.neg_mu_mem_subdifferential_branchLimit`,
  `LinDistFlowOpf.IsAssumption1Kkt.flowMarginalCost_eq`,
  `LinDistFlowOpf.IsAssumption1Kkt.flowMarginalCost_apply_eq`,
  `LinDistFlowOpf.IsAssumption1Kkt.flowMarginalCost_apply_eq_of_reducedSlater`,
  `LinDistFlowOpf.reducedOptVal_antitone_branchLimit`,
  `LinDistFlowOpf.reducedObj_le_of_le_branchLimit`.
- `LinDistFlowOpf.IsAssumption1Kkt.congestedLoadCost_mem_subdifferential_loadDemand`,
  `LinDistFlowOpf.IsAssumption1Kkt.loadMarginalCost_eq_congestedLoadCost`,
  `LinDistFlowOpf.IsAssumption1Kkt.loadMarginalCost_eq_congestedLoadCost_of_reducedSlater`,
  `LinDistFlowOpf.IsAssumption1Kkt.loadMarginalCost_eq_of_bindingBranches_empty`,
  `LinDistFlowOpf.congestedLoadCost_sub_uncongested_real_abs_le`,
  `LinDistFlowOpf.congestedLoadCost_sub_uncongested_imag_abs_le`,
  `LinDistFlowOpf.loadMarginalCost_sub_abs_le_real`,
  `LinDistFlowOpf.loadMarginalCost_sub_abs_le_imag`,
  `LinDistFlowOpf.loadMarginalCost_sub_abs_le`,
  `LinDistFlowOpf.loadMarginalCost_sub_abs_le_of_reducedSlater`.
- `exists_joint_thm1_witness`.

## Source correspondence

`ISIECameraReady.tex` (`arXiv:2305.00400v1`, compiled text before
`\end{document}`):
- Section III (`\label{lem:fmc}`, lines 356–366): flow marginal costs
  `C^{flow}_{\bar{f}}(j) = -μ^*_j` and monotonicity of the optimal real-power objective under
  `f̄₁ ⪰ f̄₂`.
- Section III (`\label{prop:1}`, lines 368–406): congested load marginal cost
  `C^{load}_{\bar{f}_1}`, uncongested specialization, and real and reactive congestion price
  difference bounds.

## Formalization notes

- In Theorem 1 (`\label{prop:1}`, lines 387–395), the congested vs. uncongested comparison leaves
  implicit that the optimal dual linear-constraint multiplier projection satisfies
  `P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam` (in general, changing `f̄₁` to `f̄₂` can change `λ*` as
  well as `(θ*, φ*, μ*)`); the formal bounds state this hypothesis explicitly.
- Line 394 quantifies `for all i ∈ [n]` for the real and reactive load-demand components
  `C^{load}(i)` and `C^{load}(n_l + i)`, whereas load demand components are indexed by the `n_l`
  load buses (`l : LoadBus N`) rather than all `n` non-slack buses.
- Line 394 writes `K_{\bar{f}_1} > 0`, whereas `K_{\bar{f}_1}` can vanish when the binding set is
  empty or upstream of no load buses (`0 ≤ congestionBoundConst` holds unconditionally).
- Line 401 writes `|-∑_{j ∈ I(f̄₁)} θ_j^* s_j + φ_j^* t_j|` without component indexing on `s_j, t_j`
  and applies Cauchy–Schwarz to the stacked vector `[s_j; t_j]`; the proof here establishes the same
  bound directly on each real and reactive load component via `|(s_j)_l| ≤ ‖s_j‖ ≤ ‖(s_j, t_j)‖`
  (and identically for `t_j`).
-/

@[expose] public section

namespace Papers.arxiv_2305_00400

open Finset Matrix
open scoped BigOperators InnerProductSpace Topology

/-! ### 1. Marginal cost operators -/

section MarginalCostDefs

variable {n : ℕ} {N : RadialNetwork n} (P : LinDistFlowOpf N)

/-- Flow marginal cost vector `C^{flow}_{\bar{f}} := ∇_{\bar{f}} J(ℓ, \bar{f})` in
`BranchLimit n`. -/
noncomputable def LinDistFlowOpf.flowMarginalCost (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    BranchLimit n :=
  gradient (fun f' ↦ (P.reducedOptVal ℓ f').toReal) fBar

theorem LinDistFlowOpf.flowMarginalCost_def (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    P.flowMarginalCost ℓ fBar = gradient (fun f' ↦ (P.reducedOptVal ℓ f').toReal) fBar := rfl

@[simp, grind =]
theorem LinDistFlowOpf.flowMarginalCost_apply (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (j : Fin n) :
    (P.flowMarginalCost ℓ fBar).ofLp j =
      (gradient (fun f' ↦ (P.reducedOptVal ℓ f').toReal) fBar).ofLp j := rfl

/-- Load marginal cost vector `C^{load}_{\bar{f}} := ∇_{ℓ} J(ℓ, \bar{f})` in `LoadDemand N`. -/
noncomputable def LinDistFlowOpf.loadMarginalCost (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    LoadDemand N :=
  gradient (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar).toReal) ℓ

theorem LinDistFlowOpf.loadMarginalCost_def (ℓ : LoadDemand N) (fBar : BranchLimit n) :
    P.loadMarginalCost ℓ fBar = gradient (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar).toReal) ℓ := rfl

@[simp, grind =]
theorem LinDistFlowOpf.loadMarginalCost_apply (ℓ : LoadDemand N) (fBar : BranchLimit n)
    (u : LoadBus N ⊕ LoadBus N) :
    (P.loadMarginalCost ℓ fBar).ofLp u =
      (gradient (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar).toReal) ℓ).ofLp u := rfl

end MarginalCostDefs

/-! ### 2. Slater openness neighborhoods -/

section SlaterNeighborhoods

variable {n : ℕ} {N : RadialNetwork n} {P : LinDistFlowOpf N}

private lemma LinDistFlowOpf.ReducedSlater.reducedOptVal_ne_top {ℓ : LoadDemand N}
    {fBar : BranchLimit n} (hS : P.ReducedSlater ℓ fBar) : P.reducedOptVal ℓ fBar ≠ ⊤ := by
  rw [P.reducedSlater_def] at hS
  obtain ⟨pg, qg, hlin, hbox, hcon⟩ := hS
  have hfeas : P.ReducedFeasible ℓ fBar pg qg := by
    rw [P.reducedFeasible_iff]
    exact ⟨fun r ↦ (hlin r).le,
      fun g ↦ ⟨(hbox g).1.le, (hbox g).2.1.le, (hbox g).2.2.1.le, (hbox g).2.2.2.le⟩,
      fun i ↦ (hcon i).le⟩
  have hle : P.reducedOptVal ℓ fBar ≤ (P.reducedObj pg : EReal) := by
    rw [P.reducedOptVal_def]
    exact sInf_le ⟨(pg, qg), hfeas, rfl⟩
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

/-- Strict feasibility `P.ReducedSlater ℓ fBar` holds on an open neighborhood of `fBar`. -/
theorem LinDistFlowOpf.ReducedSlater.eventually_reducedSlater_branchLimit {ℓ : LoadDemand N}
    {fBar : BranchLimit n} (hS : P.ReducedSlater ℓ fBar) :
    ∀ᶠ f' in 𝓝 fBar, P.ReducedSlater ℓ f' := by
  rw [P.reducedSlater_def] at hS
  obtain ⟨pg, qg, hlin, hbox, hcon⟩ := hS
  have hflow : ∀ᶠ f' in 𝓝 fBar, ∀ i : Fin n, ‖N.branchFlowVec i pg qg ℓ‖ < f'.ofLp i := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    exact (isOpen_lt continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)).mem_nhds (hcon i)
  refine hflow.mono fun f' hf' ↦ ?_
  rw [P.reducedSlater_def]
  exact ⟨pg, qg, hlin, hbox, hf'⟩

/-- Under `P.ReducedSlater ℓ fBar`, `P.reducedOptVal ℓ` stays finite (`≠ ⊤`) on a neighborhood of
`fBar`. -/
theorem LinDistFlowOpf.ReducedSlater.eventually_reducedOptVal_ne_top_branchLimit
    {ℓ : LoadDemand N} {fBar : BranchLimit n} (hS : P.ReducedSlater ℓ fBar) :
    ∀ᶠ f' in 𝓝 fBar, P.reducedOptVal ℓ f' ≠ ⊤ :=
  hS.eventually_reducedSlater_branchLimit.mono fun _ h ↦ h.reducedOptVal_ne_top

/-- Strict feasibility `P.ReducedSlater ℓ fBar` holds on an open neighborhood of `ℓ`. -/
theorem LinDistFlowOpf.ReducedSlater.eventually_reducedSlater_loadDemand {ℓ : LoadDemand N}
    {fBar : BranchLimit n} (hS : P.ReducedSlater ℓ fBar) :
    ∀ᶠ ℓ' in 𝓝 ℓ, P.ReducedSlater ℓ' fBar := by
  rw [P.reducedSlater_def] at hS
  obtain ⟨pg, qg, hlin, hbox, hcon⟩ := hS
  have hlin_ev : ∀ᶠ ℓ' in 𝓝 ℓ, ∀ r : LinConsIdx n,
      (P.linMp *ᵥ pg.ofLp + P.linMq *ᵥ qg.ofLp) r < (P.linG *ᵥ ℓ'.ofLp + P.linH) r := by
    refine Filter.eventually_all.mpr fun r ↦ ?_
    have hcont : Continuous fun ℓ' : LoadDemand N ↦ (P.linG *ᵥ ℓ'.ofLp + P.linH) r := by
      have heq : (fun ℓ' : LoadDemand N ↦ (P.linG *ᵥ ℓ'.ofLp + P.linH) r) =
          fun ℓ' ↦ inner ℝ (WithLp.toLp 2 (P.linG r)) ℓ' + P.linH r := by
        ext ℓ'
        simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
      rw [heq]
      exact (continuous_const.inner continuous_id).add continuous_const
    exact (isOpen_lt continuous_const hcont).mem_nhds (hlin r)
  have hflow_ev : ∀ᶠ ℓ' in 𝓝 ℓ,
      ∀ i : Fin n, ‖N.branchFlowVec i pg qg ℓ'‖ < fBar.ofLp i := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have hcont : Continuous fun ℓ' : LoadDemand N ↦ ‖N.branchFlowVec i pg qg ℓ'‖ := by
      have hre : Continuous fun ℓ' : LoadDemand N ↦ N.branchRealFlow i pg ℓ' := by
        simp_rw [N.branchRealFlow_def]
        exact continuous_const.add (continuous_const.inner continuous_id)
      have him : Continuous fun ℓ' : LoadDemand N ↦ N.branchImagFlow i qg ℓ' := by
        simp_rw [N.branchImagFlow_def]
        exact continuous_const.add (continuous_const.inner continuous_id)
      have heq : (fun ℓ' : LoadDemand N ↦ ‖N.branchFlowVec i pg qg ℓ'‖) =
          fun ℓ' ↦ ‖WithLp.toLp 2 (N.branchRealFlow i pg ℓ', N.branchImagFlow i qg ℓ')‖ := by
        ext ℓ'
        rw [N.branchFlowVec_def]
      rw [heq]
      exact continuous_norm.comp
        ((WithLp.prod_continuous_toLp (p := 2) (α := ℝ) (β := ℝ)).comp (hre.prodMk him))
    exact (isOpen_lt hcont continuous_const).mem_nhds (hcon i)
  refine (hlin_ev.and hflow_ev).mono fun ℓ' h ↦ ?_
  rw [P.reducedSlater_def]
  exact ⟨pg, qg, h.1, hbox, h.2⟩

/-- Under `P.ReducedSlater ℓ fBar`, `P.reducedOptVal · fBar` stays finite (`≠ ⊤`) on a
neighborhood of `ℓ`. -/
theorem LinDistFlowOpf.ReducedSlater.eventually_reducedOptVal_ne_top_loadDemand
    {ℓ : LoadDemand N} {fBar : BranchLimit n} (hS : P.ReducedSlater ℓ fBar) :
    ∀ᶠ ℓ' in 𝓝 ℓ, P.reducedOptVal ℓ' fBar ≠ ⊤ :=
  hS.eventually_reducedSlater_loadDemand.mono fun _ h ↦ h.reducedOptVal_ne_top

end SlaterNeighborhoods

/-! ### 3. Flow marginal costs and branch-limit monotonicity -/

section FlowMarginalCosts

variable {n : ℕ} {N : RadialNetwork n}

private lemma dualObj_sub_branchLimit (P : LinDistFlowOpf N) (ℓ : LoadDemand N)
    (fBar f' : BranchLimit n) (Γ : DualMultipliers N) :
    P.dualObj ℓ fBar Γ +
        innerₗ (BranchLimit n) (f' - fBar) (WithLp.toLp 2 fun j ↦ -Γ.mu j) =
      P.dualObj ℓ f' Γ := by
  rw [innerₗ_apply_apply, PiLp.inner_apply]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, P.dualObj_def]
  have hsum :
      ∑ j : Fin n, (-Γ.mu j) * (f'.ofLp j - fBar.ofLp j) =
        ∑ i : Fin n, (-(Γ.theta i * inner ℝ (N.sVec i) ℓ + Γ.phi i * inner ℝ (N.tVec i) ℓ) -
            Γ.mu i * f'.ofLp i) -
          ∑ i : Fin n, (-(Γ.theta i * inner ℝ (N.sVec i) ℓ + Γ.phi i * inner ℝ (N.tVec i) ℓ) -
            Γ.mu i * fBar.ofLp i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Given a KKT primal-dual triple `P.IsAssumption1Kkt ℓ fBar pg qg Γ`, `-μ^*` belongs to the
subdifferential of `f' ↦ P.reducedOptVal ℓ f'` at `fBar`. -/
theorem LinDistFlowOpf.IsAssumption1Kkt.neg_mu_mem_subdifferential_branchLimit
    {P : LinDistFlowOpf N} {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {pg qg : GenVec N} {Γ : DualMultipliers N}
    (hKkt : P.IsAssumption1Kkt ℓ fBar pg qg Γ) :
    (WithLp.toLp 2 fun j ↦ -Γ.mu j) ∈
      TauCeti.subdifferential (innerₗ (BranchLimit n))
        (fun f' ↦ P.reducedOptVal ℓ f') fBar := by
  rw [TauCeti.mem_subdifferential_iff]
  have hval : P.reducedOptVal ℓ fBar = (P.dualObj ℓ fBar Γ : EReal) :=
    hKkt.reducedOptVal_eq_dualObj
  refine ⟨by rw [hval]; exact EReal.coe_ne_bot _, by rw [hval]; exact EReal.coe_ne_top _, ?_⟩
  intro f'
  have hdual : P.DualFeasible Γ :=
    (P.isDualOptimal_iff.mp (P.isAssumption1Kkt_iff.mp hKkt).2.1).1
  have hweak : (P.dualObj ℓ f' Γ : EReal) ≤ P.reducedOptVal ℓ f' := by
    have hsup : (P.dualObj ℓ f' Γ : EReal) ≤ P.dualOptVal ℓ f' := by
      rw [P.dualOptVal_def]
      exact le_sSup (Set.mem_image_of_mem _ hdual)
    exact hsup.trans (P.dualOptVal_le_reducedOptVal ℓ f')
  rw [hval, ← EReal.coe_add, dualObj_sub_branchLimit]
  exact hweak

/-- Given `P.IsAssumption1Kkt ℓ fBar pg qg Γ`, local effective-domain finiteness around `fBar`,
and differentiability of `f' ↦ (P.reducedOptVal ℓ f').toReal` at `fBar`, the flow marginal cost
equals `-μ^*`. -/
theorem LinDistFlowOpf.IsAssumption1Kkt.flowMarginalCost_eq {P : LinDistFlowOpf N}
    {ℓ : LoadDemand N} {fBar : BranchLimit n} {pg qg : GenVec N} {Γ : DualMultipliers N}
    (hKkt : P.IsAssumption1Kkt ℓ fBar pg qg Γ)
    (hdom : ∀ᶠ f' in 𝓝 fBar, P.reducedOptVal ℓ f' ≠ ⊤)
    (hdiff : DifferentiableAt ℝ (fun f' ↦ (P.reducedOptVal ℓ f').toReal) fBar) :
    P.flowMarginalCost ℓ fBar = WithLp.toLp 2 fun j ↦ -Γ.mu j := by
  rw [P.flowMarginalCost_def]
  exact TauCeti.gradient_toReal_eq_of_mem_subdifferential
    hKkt.neg_mu_mem_subdifferential_branchLimit hdom hdiff

/-- Coordinatewise flow marginal cost identity `(P.flowMarginalCost ℓ fBar).ofLp j = -Γ.mu j`
given `P.IsAssumption1Kkt ℓ fBar pg qg Γ`, local effective-domain finiteness, and differentiability
at `fBar`. -/
theorem LinDistFlowOpf.IsAssumption1Kkt.flowMarginalCost_apply_eq {P : LinDistFlowOpf N}
    {ℓ : LoadDemand N} {fBar : BranchLimit n} {pg qg : GenVec N} {Γ : DualMultipliers N}
    (hKkt : P.IsAssumption1Kkt ℓ fBar pg qg Γ)
    (hdom : ∀ᶠ f' in 𝓝 fBar, P.reducedOptVal ℓ f' ≠ ⊤)
    (hdiff : DifferentiableAt ℝ (fun f' ↦ (P.reducedOptVal ℓ f').toReal) fBar) (j : Fin n) :
    (P.flowMarginalCost ℓ fBar).ofLp j = -Γ.mu j := by
  rw [hKkt.flowMarginalCost_eq hdom hdiff, WithLp.ofLp_toLp]

/-- Coordinatewise flow marginal cost identity `(P.flowMarginalCost ℓ fBar).ofLp j = -Γ.mu j`
given `P.IsAssumption1Kkt ℓ fBar pg qg Γ`, `P.ReducedSlater ℓ fBar`, and differentiability at
`fBar`. -/
theorem LinDistFlowOpf.IsAssumption1Kkt.flowMarginalCost_apply_eq_of_reducedSlater
    {P : LinDistFlowOpf N} {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {pg qg : GenVec N} {Γ : DualMultipliers N}
    (hKkt : P.IsAssumption1Kkt ℓ fBar pg qg Γ) (hS : P.ReducedSlater ℓ fBar)
    (hdiff : DifferentiableAt ℝ (fun f' ↦ (P.reducedOptVal ℓ f').toReal) fBar) (j : Fin n) :
    (P.flowMarginalCost ℓ fBar).ofLp j = -Γ.mu j :=
  hKkt.flowMarginalCost_apply_eq hS.eventually_reducedOptVal_ne_top_branchLimit hdiff j

/-- Tightening branch flow limits (`fBar₂ ≤ fBar₁`) cannot decrease the optimal objective value. -/
theorem LinDistFlowOpf.reducedOptVal_antitone_branchLimit (P : LinDistFlowOpf N)
    {ℓ : LoadDemand N} {fBar₁ fBar₂ : BranchLimit n}
    (hle : ∀ i : Fin n, fBar₂.ofLp i ≤ fBar₁.ofLp i) :
    P.reducedOptVal ℓ fBar₁ ≤ P.reducedOptVal ℓ fBar₂ := by
  rw [P.reducedOptVal_def, P.reducedOptVal_def]
  refine le_sInf ?_
  rintro _ ⟨⟨pg, qg⟩, hfeas₂, rfl⟩
  refine sInf_le ⟨(pg, qg), ?_, rfl⟩
  change P.ReducedFeasible ℓ fBar₂ pg qg at hfeas₂
  change P.ReducedFeasible ℓ fBar₁ pg qg
  rw [P.reducedFeasible_iff] at hfeas₂ ⊢
  exact ⟨hfeas₂.1, hfeas₂.2.1, fun i ↦ (hfeas₂.2.2 i).trans (hle i)⟩

/-- Optimal objective monotonicity (`c̃_gᵀ p_{g1}^* ≤ c̃_gᵀ p_{g2}^*`) when `fBar₂ ≤ fBar₁`. -/
theorem LinDistFlowOpf.reducedObj_le_of_le_branchLimit (P : LinDistFlowOpf N)
    {ℓ : LoadDemand N} {fBar₁ fBar₂ : BranchLimit n} {pg₁ qg₁ pg₂ qg₂ : GenVec N}
    (hle : ∀ i : Fin n, fBar₂.ofLp i ≤ fBar₁.ofLp i)
    (hopt₁ : P.IsReducedOptimal ℓ fBar₁ pg₁ qg₁)
    (hopt₂ : P.IsReducedOptimal ℓ fBar₂ pg₂ qg₂) :
    P.reducedObj pg₁ ≤ P.reducedObj pg₂ := by
  have hfeas₂ := (P.isReducedOptimal_iff.mp hopt₂).1
  rw [P.reducedFeasible_iff] at hfeas₂
  have hfeas₁ : P.ReducedFeasible ℓ fBar₁ pg₂ qg₂ := by
    rw [P.reducedFeasible_iff]
    exact ⟨hfeas₂.1, hfeas₂.2.1, fun i ↦ (hfeas₂.2.2 i).trans (hle i)⟩
  exact (P.isReducedOptimal_iff.mp hopt₁).2 pg₂ qg₂ hfeas₁

end FlowMarginalCosts

/-! ### 4. Congested load marginal costs and congestion price upper bounds -/

section LoadMarginalCosts

variable {n : ℕ} {N : RadialNetwork n}

private lemma dualObj_sub_loadDemand (P : LinDistFlowOpf N) (ℓ ℓ' : LoadDemand N)
    (fBar : BranchLimit n) (pg qg : GenVec N) {Γ : DualMultipliers N}
    (hKkt : P.IsAssumption1Kkt ℓ fBar pg qg Γ) :
    P.dualObj ℓ fBar Γ +
        innerₗ (LoadDemand N) (ℓ' - ℓ)
          (P.congestedLoadCost (N.bindingBranches pg qg ℓ fBar) Γ) =
      P.dualObj ℓ' fBar Γ := by
  rw [innerₗ_apply_apply, P.congestedLoadCost_def, inner_sub_right]
  have hG :
      inner ℝ (ℓ' - ℓ) (WithLp.toLp 2 (-(P.linGᵀ *ᵥ Γ.lam))) =
        -((P.linG *ᵥ ℓ'.ofLp + P.linH) ⬝ᵥ Γ.lam) -
          (-((P.linG *ᵥ ℓ.ofLp + P.linH) ⬝ᵥ Γ.lam)) := by
    rw [PiLp.inner_apply]
    simp only [PiLp.sub_apply, Pi.neg_apply, RCLike.inner_apply, conj_trivial]
    have hdot :
        (∑ u : LoadBus N ⊕ LoadBus N, -(P.linGᵀ *ᵥ Γ.lam) u * (ℓ'.ofLp u - ℓ.ofLp u)) =
          -((P.linGᵀ *ᵥ Γ.lam) ⬝ᵥ (ℓ'.ofLp - ℓ.ofLp)) := by
      simp [dotProduct, Finset.sum_neg_distrib]
    rw [hdot, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm Γ.lam,
      Matrix.mulVec_sub, sub_dotProduct]
    simp only [add_dotProduct]
    ring
  have hcon :
      inner ℝ (ℓ' - ℓ)
          (∑ i ∈ N.bindingBranches pg qg ℓ fBar, (Γ.theta i • N.sVec i + Γ.phi i • N.tVec i)) =
        ∑ i : Fin n, (Γ.theta i * inner ℝ (N.sVec i) ℓ' + Γ.phi i * inner ℝ (N.tVec i) ℓ') -
          ∑ i : Fin n, (Γ.theta i * inner ℝ (N.sVec i) ℓ + Γ.phi i * inner ℝ (N.tVec i) ℓ) := by
    rw [← hKkt.sum_theta_sVec_add_phi_tVec_eq, inner_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomm : ∀ v : LoadDemand N, ⟪ℓ' - ℓ, v⟫_ℝ = ⟪v, ℓ'⟫_ℝ - ⟪v, ℓ⟫_ℝ := fun v ↦ by
      rw [inner_sub_left]
      exact congrArg₂ (· - ·) (real_inner_comm ..) (real_inner_comm ..)
    rw [inner_add_right, inner_smul_right, inner_smul_right, hcomm (N.sVec i), hcomm (N.tVec i)]
    ring
  rw [hG, hcon, P.dualObj_def, P.dualObj_def]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- Given `P.IsAssumption1Kkt ℓ fBar pg qg Γ`,
`P.congestedLoadCost (N.bindingBranches pg qg ℓ fBar) Γ` belongs to the subdifferential of
`ℓ' ↦ P.reducedOptVal ℓ' fBar` at `ℓ`. -/
theorem LinDistFlowOpf.IsAssumption1Kkt.congestedLoadCost_mem_subdifferential_loadDemand
    {P : LinDistFlowOpf N} {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {pg qg : GenVec N} {Γ : DualMultipliers N}
    (hKkt : P.IsAssumption1Kkt ℓ fBar pg qg Γ) :
    P.congestedLoadCost (N.bindingBranches pg qg ℓ fBar) Γ ∈
      TauCeti.subdifferential (innerₗ (LoadDemand N))
        (fun ℓ' ↦ P.reducedOptVal ℓ' fBar) ℓ := by
  rw [TauCeti.mem_subdifferential_iff]
  have hval : P.reducedOptVal ℓ fBar = (P.dualObj ℓ fBar Γ : EReal) :=
    hKkt.reducedOptVal_eq_dualObj
  refine ⟨by rw [hval]; exact EReal.coe_ne_bot _, by rw [hval]; exact EReal.coe_ne_top _, ?_⟩
  intro ℓ'
  have hdual : P.DualFeasible Γ :=
    (P.isDualOptimal_iff.mp (P.isAssumption1Kkt_iff.mp hKkt).2.1).1
  have hweak : (P.dualObj ℓ' fBar Γ : EReal) ≤ P.reducedOptVal ℓ' fBar := by
    have hsup : (P.dualObj ℓ' fBar Γ : EReal) ≤ P.dualOptVal ℓ' fBar := by
      rw [P.dualOptVal_def]
      exact le_sSup (Set.mem_image_of_mem _ hdual)
    exact hsup.trans (P.dualOptVal_le_reducedOptVal ℓ' fBar)
  rw [hval, ← EReal.coe_add, dualObj_sub_loadDemand P ℓ ℓ' fBar pg qg hKkt]
  exact hweak

/-- Given `P.IsAssumption1Kkt ℓ fBar pg qg Γ`, local effective-domain finiteness around `ℓ`, and
differentiability of `ℓ' ↦ (P.reducedOptVal ℓ' fBar).toReal` at `ℓ`, the load marginal cost equals
`P.congestedLoadCost (N.bindingBranches pg qg ℓ fBar) Γ`. -/
theorem LinDistFlowOpf.IsAssumption1Kkt.loadMarginalCost_eq_congestedLoadCost
    {P : LinDistFlowOpf N} {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {pg qg : GenVec N} {Γ : DualMultipliers N}
    (hKkt : P.IsAssumption1Kkt ℓ fBar pg qg Γ)
    (hdom : ∀ᶠ ℓ' in 𝓝 ℓ, P.reducedOptVal ℓ' fBar ≠ ⊤)
    (hdiff : DifferentiableAt ℝ (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar).toReal) ℓ) :
    P.loadMarginalCost ℓ fBar = P.congestedLoadCost (N.bindingBranches pg qg ℓ fBar) Γ := by
  rw [P.loadMarginalCost_def]
  exact TauCeti.gradient_toReal_eq_of_mem_subdifferential
    hKkt.congestedLoadCost_mem_subdifferential_loadDemand hdom hdiff

/-- Given `P.IsAssumption1Kkt ℓ fBar pg qg Γ`, `P.ReducedSlater ℓ fBar`, and differentiability at
`ℓ`, the load marginal cost equals `P.congestedLoadCost (N.bindingBranches pg qg ℓ fBar) Γ`. -/
theorem LinDistFlowOpf.IsAssumption1Kkt.loadMarginalCost_eq_congestedLoadCost_of_reducedSlater
    {P : LinDistFlowOpf N} {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {pg qg : GenVec N} {Γ : DualMultipliers N}
    (hKkt : P.IsAssumption1Kkt ℓ fBar pg qg Γ) (hS : P.ReducedSlater ℓ fBar)
    (hdiff : DifferentiableAt ℝ (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar).toReal) ℓ) :
    P.loadMarginalCost ℓ fBar = P.congestedLoadCost (N.bindingBranches pg qg ℓ fBar) Γ :=
  hKkt.loadMarginalCost_eq_congestedLoadCost hS.eventually_reducedOptVal_ne_top_loadDemand hdiff

/-- Given `P.IsAssumption1Kkt ℓ fBar pg qg Γ`, an empty binding branch set
`N.bindingBranches pg qg ℓ fBar = ∅`, local effective-domain finiteness, and differentiability at
`ℓ`, the load marginal cost reduces to `-Gᵀ λ^*`. -/
theorem LinDistFlowOpf.IsAssumption1Kkt.loadMarginalCost_eq_of_bindingBranches_empty
    {P : LinDistFlowOpf N} {ℓ : LoadDemand N} {fBar : BranchLimit n}
    {pg qg : GenVec N} {Γ : DualMultipliers N}
    (hKkt : P.IsAssumption1Kkt ℓ fBar pg qg Γ)
    (hI : N.bindingBranches pg qg ℓ fBar = ∅)
    (hdom : ∀ᶠ ℓ' in 𝓝 ℓ, P.reducedOptVal ℓ' fBar ≠ ⊤)
    (hdiff : DifferentiableAt ℝ (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar).toReal) ℓ) :
    P.loadMarginalCost ℓ fBar = WithLp.toLp 2 (-(P.linGᵀ *ᵥ Γ.lam)) := by
  rw [hKkt.loadMarginalCost_eq_congestedLoadCost hdom hdiff, P.congestedLoadCost_def, hI,
    Finset.sum_empty, sub_zero]

private lemma norm_sVec_le_norm_prod (j : Fin n) :
    ‖N.sVec j‖ ≤ ‖WithLp.toLp 2 (N.sVec j, N.tVec j)‖ := by
  have hsq : ‖N.sVec j‖ ^ 2 ≤ ‖WithLp.toLp 2 (N.sVec j, N.tVec j)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [norm_nonneg (N.sVec j), norm_nonneg (WithLp.toLp 2 (N.sVec j, N.tVec j))]

private lemma norm_tVec_le_norm_prod (j : Fin n) :
    ‖N.tVec j‖ ≤ ‖WithLp.toLp 2 (N.sVec j, N.tVec j)‖ := by
  have hsq : ‖N.tVec j‖ ^ 2 ≤ ‖WithLp.toLp 2 (N.sVec j, N.tVec j)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg (N.tVec j), norm_nonneg (WithLp.toLp 2 (N.sVec j, N.tVec j))]

private lemma one_le_sqrt_sVecNonzeroCount_of_apply_ne_zero {j : Fin n} {l : LoadBus N}
    (hne : N.flowMatrix j l.1 ≠ 0) : (1 : ℝ) ≤ Real.sqrt (N.sVecNonzeroCount j) := by
  have hmem : (.inl l : LoadBus N ⊕ LoadBus N) ∈
      @Finset.filter (LoadBus N ⊕ LoadBus N) (fun u ↦ (N.sVec j).ofLp u ≠ 0)
        (Classical.decPred _) Finset.univ := by
    rw [@Finset.mem_filter _ (fun u ↦ (N.sVec j).ofLp u ≠ 0) (Classical.decPred _)]
    exact ⟨Finset.mem_univ _, by simpa [N.sVec_apply_inl] using hne⟩
  have hcard : 1 ≤ N.sVecNonzeroCount j := by
    rw [N.sVecNonzeroCount_def]
    exact Finset.card_pos.mpr ⟨.inl l, hmem⟩
  have hcast : (1 : ℝ) ≤ (N.sVecNonzeroCount j : ℝ) := by exact_mod_cast hcard
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hcast

private lemma term_abs_le_congestionBoundConst_mul (P : LinDistFlowOpf N)
    {I : Finset (Fin n)} {Γ : DualMultipliers N}
    (hΓ : P.DualFeasible Γ) {j : Fin n} (hj : j ∈ I) (u : LoadBus N ⊕ LoadBus N) :
    |Γ.theta j * (N.sVec j).ofLp u + Γ.phi j * (N.tVec j).ofLp u| ≤
      congestionBoundConst N I * |-Γ.mu j| := by
  have hsoc := (P.dualFeasible_iff.mp hΓ).2.2.1 j
  have hμ := (P.dualFeasible_iff.mp hΓ).2.2.2.2.2 j
  have hμ_abs : |-Γ.mu j| = Γ.mu j := by rw [abs_neg, abs_of_nonneg hμ]
  rw [hμ_abs]
  have hK : Real.sqrt (N.sVecNonzeroCount j) * ‖WithLp.toLp 2 (N.sVec j, N.tVec j)‖ ≤
      congestionBoundConst N I := by
    rw [congestionBoundConst_def, dite_eq_left ⟨j, hj⟩]
    exact Finset.le_sup'
      (fun i ↦ Real.sqrt (N.sVecNonzeroCount i) * ‖WithLp.toLp 2 (N.sVec i, N.tVec i)‖) hj
  have hpair_le : ∀ (a : ℝ) (v : ℝ), |a| ≤ Γ.mu j →
      (v = 0 ∨ 1 ≤ Real.sqrt (N.sVecNonzeroCount j)) →
      |v| ≤ ‖WithLp.toLp 2 (N.sVec j, N.tVec j)‖ →
      |a * v| ≤ congestionBoundConst N I * Γ.mu j := by
    intro a v ha hv_nz hv_norm
    rw [abs_mul]
    rcases hv_nz with rfl | hsqrt
    · simp only [abs_zero, mul_zero]
      exact mul_nonneg (congestionBoundConst_nonneg N I) hμ
    · have hvK : |v| ≤ congestionBoundConst N I := by
        calc |v| = 1 * |v| := (one_mul _).symm
          _ ≤ Real.sqrt (N.sVecNonzeroCount j) * |v| :=
            mul_le_mul_of_nonneg_right hsqrt (abs_nonneg v)
          _ ≤ Real.sqrt (N.sVecNonzeroCount j) * ‖WithLp.toLp 2 (N.sVec j, N.tVec j)‖ :=
            mul_le_mul_of_nonneg_left hv_norm (Real.sqrt_nonneg _)
          _ ≤ congestionBoundConst N I := hK
      calc |a| * |v| ≤ Γ.mu j * congestionBoundConst N I :=
            mul_le_mul ha hvK (abs_nonneg v) hμ
        _ = congestionBoundConst N I * Γ.mu j := mul_comm _ _
  have hθ : |Γ.theta j| ≤ Γ.mu j := by
    have h1 : |Γ.theta j| ≤ ‖WithLp.toLp 2 (Γ.theta j, Γ.phi j)‖ := by
      have hsq : |Γ.theta j| ^ 2 ≤ ‖WithLp.toLp 2 (Γ.theta j, Γ.phi j)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have hfst : ‖(WithLp.toLp 2 (Γ.theta j, Γ.phi j)).fst‖ = |Γ.theta j| :=
          Real.norm_eq_abs _
        rw [hfst, sq_abs]
        linarith [sq_nonneg ‖(WithLp.toLp 2 (Γ.theta j, Γ.phi j)).snd‖]
      nlinarith [abs_nonneg (Γ.theta j), norm_nonneg (WithLp.toLp 2 (Γ.theta j, Γ.phi j))]
    exact h1.trans hsoc
  have hφ : |Γ.phi j| ≤ Γ.mu j := by
    have h1 : |Γ.phi j| ≤ ‖WithLp.toLp 2 (Γ.theta j, Γ.phi j)‖ := by
      have hsq : |Γ.phi j| ^ 2 ≤ ‖WithLp.toLp 2 (Γ.theta j, Γ.phi j)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have hsnd : ‖(WithLp.toLp 2 (Γ.theta j, Γ.phi j)).snd‖ = |Γ.phi j| :=
          Real.norm_eq_abs _
        rw [hsnd, sq_abs]
        linarith [sq_nonneg ‖(WithLp.toLp 2 (Γ.theta j, Γ.phi j)).fst‖]
      nlinarith [abs_nonneg (Γ.phi j), norm_nonneg (WithLp.toLp 2 (Γ.theta j, Γ.phi j))]
    exact h1.trans hsoc
  rcases u with l | l
  · rw [N.tVec_apply_inl, mul_zero, add_zero]
    refine hpair_le (Γ.theta j) ((N.sVec j).ofLp (.inl l)) hθ ?_ ?_
    · by_cases h0 : N.flowMatrix j l.1 = 0
      · exact Or.inl (by rw [N.sVec_apply_inl, h0])
      · exact Or.inr (one_le_sqrt_sVecNonzeroCount_of_apply_ne_zero h0)
    · simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (N.sVec j) (.inl l)).trans (norm_sVec_le_norm_prod j)
  · rw [N.sVec_apply_inr, mul_zero, zero_add]
    refine hpair_le (Γ.phi j) ((N.tVec j).ofLp (.inr l)) hφ ?_ ?_
    · by_cases h0 : N.flowMatrix j l.1 = 0
      · exact Or.inl (by rw [N.tVec_apply_inr, h0])
      · exact Or.inr (one_le_sqrt_sVecNonzeroCount_of_apply_ne_zero h0)
    · simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (N.tVec j) (.inr l)).trans (norm_tVec_le_norm_prod j)

private lemma congestedLoadCost_sub_uncongested_abs_le (P : LinDistFlowOpf N)
    {ℓ : LoadDemand N} {fBar₁ fBar₂ : BranchLimit n} {pg₁ qg₁ pg₂ qg₂ : GenVec N}
    {Γ₁ Γ₂ : DualMultipliers N} (hΓ₁ : P.DualFeasible Γ₁)
    (hI₂ : N.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅)
    (hG : P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam) (u : LoadBus N ⊕ LoadBus N) :
    |(P.congestedLoadCost (N.bindingBranches pg₁ qg₁ ℓ fBar₁) Γ₁).ofLp u -
        (P.congestedLoadCost (N.bindingBranches pg₂ qg₂ ℓ fBar₂) Γ₂).ofLp u| ≤
      congestionBoundConst N (N.bindingBranches pg₁ qg₁ ℓ fBar₁) *
        ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁, |-Γ₁.mu j| := by
  rw [P.congestedLoadCost_apply, P.congestedLoadCost_apply, hI₂, Finset.sum_empty, sub_zero, hG]
  have hsub :
      (-(P.linGᵀ *ᵥ Γ₂.lam) u -
          ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁,
            (Γ₁.theta j * (N.sVec j).ofLp u + Γ₁.phi j * (N.tVec j).ofLp u)) -
        -(P.linGᵀ *ᵥ Γ₂.lam) u =
      -(∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁,
          (Γ₁.theta j * (N.sVec j).ofLp u + Γ₁.phi j * (N.tVec j).ofLp u)) := by ring
  rw [hsub, abs_neg]
  calc
    |∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁,
        (Γ₁.theta j * (N.sVec j).ofLp u + Γ₁.phi j * (N.tVec j).ofLp u)|
      ≤ ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁,
          |Γ₁.theta j * (N.sVec j).ofLp u + Γ₁.phi j * (N.tVec j).ofLp u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁,
          congestionBoundConst N (N.bindingBranches pg₁ qg₁ ℓ fBar₁) * |-Γ₁.mu j| :=
        Finset.sum_le_sum fun j hj ↦ term_abs_le_congestionBoundConst_mul P hΓ₁ hj u
    _ = congestionBoundConst N (N.bindingBranches pg₁ qg₁ ℓ fBar₁) *
          ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁, |-Γ₁.mu j| :=
        (Finset.mul_sum _ _ _).symm

/-- Algebraic real-power congestion price bound: given dual feasibility `P.DualFeasible Γ₁`,
empty uncongested binding set `N.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅`, and equal dual
linear-constraint projections `P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam`, the difference of real
`congestedLoadCost` components at `l : LoadBus N` is at most
`congestionBoundConst N (N.bindingBranches pg₁ qg₁ ℓ fBar₁) * ∑ j ∈ ..., |-Γ₁.mu j|`. -/
theorem LinDistFlowOpf.congestedLoadCost_sub_uncongested_real_abs_le (P : LinDistFlowOpf N)
    {ℓ : LoadDemand N} {fBar₁ fBar₂ : BranchLimit n} {pg₁ qg₁ pg₂ qg₂ : GenVec N}
    {Γ₁ Γ₂ : DualMultipliers N} (hΓ₁ : P.DualFeasible Γ₁)
    (hI₂ : N.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅)
    (hG : P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam) (l : LoadBus N) :
    |(P.congestedLoadCost (N.bindingBranches pg₁ qg₁ ℓ fBar₁) Γ₁).ofLp (.inl l) -
        (P.congestedLoadCost (N.bindingBranches pg₂ qg₂ ℓ fBar₂) Γ₂).ofLp (.inl l)| ≤
      congestionBoundConst N (N.bindingBranches pg₁ qg₁ ℓ fBar₁) *
        ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁, |-Γ₁.mu j| :=
  congestedLoadCost_sub_uncongested_abs_le P hΓ₁ hI₂ hG (.inl l)

/-- Algebraic reactive-power congestion price bound: given `P.DualFeasible Γ₁`,
`N.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅`, and `P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam`, the
difference of reactive `congestedLoadCost` components at `l : LoadBus N` is at most
`congestionBoundConst N (N.bindingBranches pg₁ qg₁ ℓ fBar₁) * ∑ j ∈ ..., |-Γ₁.mu j|`. -/
theorem LinDistFlowOpf.congestedLoadCost_sub_uncongested_imag_abs_le (P : LinDistFlowOpf N)
    {ℓ : LoadDemand N} {fBar₁ fBar₂ : BranchLimit n} {pg₁ qg₁ pg₂ qg₂ : GenVec N}
    {Γ₁ Γ₂ : DualMultipliers N} (hΓ₁ : P.DualFeasible Γ₁)
    (hI₂ : N.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅)
    (hG : P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam) (l : LoadBus N) :
    |(P.congestedLoadCost (N.bindingBranches pg₁ qg₁ ℓ fBar₁) Γ₁).ofLp (.inr l) -
        (P.congestedLoadCost (N.bindingBranches pg₂ qg₂ ℓ fBar₂) Γ₂).ofLp (.inr l)| ≤
      congestionBoundConst N (N.bindingBranches pg₁ qg₁ ℓ fBar₁) *
        ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁, |-Γ₁.mu j| :=
  congestedLoadCost_sub_uncongested_abs_le P hΓ₁ hI₂ hG (.inr l)

/-- Real-power congestion price bound: given KKT solutions `P.IsAssumption1Kkt ℓ fBar₁ pg₁ qg₁ Γ₁`
and `P.IsAssumption1Kkt ℓ fBar₂ pg₂ qg₂ Γ₂`, empty uncongested binding set
`N.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅`, matching dual projections
`P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam`, local effective-domain finiteness (`hdomf₁`, `hdomℓ₁`,
`hdomℓ₂`), and differentiability of `(P.reducedOptVal ...).toReal` (`hdifff₁`, `hdiffℓ₁`,
`hdiffℓ₂`), the real load marginal cost change at any load bus `l` is bounded by
`congestionBoundConst N I₁ * ∑ j ∈ I₁, |(P.flowMarginalCost ℓ fBar₁).ofLp j|` where
`I₁ = N.bindingBranches pg₁ qg₁ ℓ fBar₁`. -/
theorem LinDistFlowOpf.loadMarginalCost_sub_abs_le_real (P : LinDistFlowOpf N)
    {ℓ : LoadDemand N} {fBar₁ fBar₂ : BranchLimit n} {pg₁ qg₁ pg₂ qg₂ : GenVec N}
    {Γ₁ Γ₂ : DualMultipliers N}
    (hKkt₁ : P.IsAssumption1Kkt ℓ fBar₁ pg₁ qg₁ Γ₁)
    (hKkt₂ : P.IsAssumption1Kkt ℓ fBar₂ pg₂ qg₂ Γ₂)
    (hI₂ : N.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅)
    (hG : P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam)
    (hdomf₁ : ∀ᶠ f' in 𝓝 fBar₁, P.reducedOptVal ℓ f' ≠ ⊤)
    (hdifff₁ : DifferentiableAt ℝ (fun f' ↦ (P.reducedOptVal ℓ f').toReal) fBar₁)
    (hdomℓ₁ : ∀ᶠ ℓ' in 𝓝 ℓ, P.reducedOptVal ℓ' fBar₁ ≠ ⊤)
    (hdiffℓ₁ : DifferentiableAt ℝ (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar₁).toReal) ℓ)
    (hdomℓ₂ : ∀ᶠ ℓ' in 𝓝 ℓ, P.reducedOptVal ℓ' fBar₂ ≠ ⊤)
    (hdiffℓ₂ : DifferentiableAt ℝ (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar₂).toReal) ℓ)
    (l : LoadBus N) :
    |(P.loadMarginalCost ℓ fBar₁).ofLp (.inl l) - (P.loadMarginalCost ℓ fBar₂).ofLp (.inl l)| ≤
      congestionBoundConst N (N.bindingBranches pg₁ qg₁ ℓ fBar₁) *
        ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁, |(P.flowMarginalCost ℓ fBar₁).ofLp j| := by
  have hΓ₁ : P.DualFeasible Γ₁ :=
    (P.isDualOptimal_iff.mp (P.isAssumption1Kkt_iff.mp hKkt₁).2.1).1
  rw [hKkt₁.loadMarginalCost_eq_congestedLoadCost hdomℓ₁ hdiffℓ₁,
    hKkt₂.loadMarginalCost_eq_congestedLoadCost hdomℓ₂ hdiffℓ₂]
  have hflow :
      ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁, |(P.flowMarginalCost ℓ fBar₁).ofLp j| =
        ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁, |-Γ₁.mu j| :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hKkt₁.flowMarginalCost_apply_eq hdomf₁ hdifff₁ j]
  rw [hflow]
  exact P.congestedLoadCost_sub_uncongested_real_abs_le hΓ₁ hI₂ hG l

/-- Reactive-power congestion price bound: given `P.IsAssumption1Kkt ℓ fBar₁ pg₁ qg₁ Γ₁` and
`P.IsAssumption1Kkt ℓ fBar₂ pg₂ qg₂ Γ₂`, `N.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅`,
`P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam`, local effective-domain finiteness (`hdomf₁`, `hdomℓ₁`,
`hdomℓ₂`), and differentiability (`hdifff₁`, `hdiffℓ₁`, `hdiffℓ₂`), the reactive load marginal
cost change at any load bus `l` is bounded by
`congestionBoundConst N I₁ * ∑ j ∈ I₁, |(P.flowMarginalCost ℓ fBar₁).ofLp j|`. -/
theorem LinDistFlowOpf.loadMarginalCost_sub_abs_le_imag (P : LinDistFlowOpf N)
    {ℓ : LoadDemand N} {fBar₁ fBar₂ : BranchLimit n} {pg₁ qg₁ pg₂ qg₂ : GenVec N}
    {Γ₁ Γ₂ : DualMultipliers N}
    (hKkt₁ : P.IsAssumption1Kkt ℓ fBar₁ pg₁ qg₁ Γ₁)
    (hKkt₂ : P.IsAssumption1Kkt ℓ fBar₂ pg₂ qg₂ Γ₂)
    (hI₂ : N.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅)
    (hG : P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam)
    (hdomf₁ : ∀ᶠ f' in 𝓝 fBar₁, P.reducedOptVal ℓ f' ≠ ⊤)
    (hdifff₁ : DifferentiableAt ℝ (fun f' ↦ (P.reducedOptVal ℓ f').toReal) fBar₁)
    (hdomℓ₁ : ∀ᶠ ℓ' in 𝓝 ℓ, P.reducedOptVal ℓ' fBar₁ ≠ ⊤)
    (hdiffℓ₁ : DifferentiableAt ℝ (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar₁).toReal) ℓ)
    (hdomℓ₂ : ∀ᶠ ℓ' in 𝓝 ℓ, P.reducedOptVal ℓ' fBar₂ ≠ ⊤)
    (hdiffℓ₂ : DifferentiableAt ℝ (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar₂).toReal) ℓ)
    (l : LoadBus N) :
    |(P.loadMarginalCost ℓ fBar₁).ofLp (.inr l) - (P.loadMarginalCost ℓ fBar₂).ofLp (.inr l)| ≤
      congestionBoundConst N (N.bindingBranches pg₁ qg₁ ℓ fBar₁) *
        ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁, |(P.flowMarginalCost ℓ fBar₁).ofLp j| := by
  have hΓ₁ : P.DualFeasible Γ₁ :=
    (P.isDualOptimal_iff.mp (P.isAssumption1Kkt_iff.mp hKkt₁).2.1).1
  rw [hKkt₁.loadMarginalCost_eq_congestedLoadCost hdomℓ₁ hdiffℓ₁,
    hKkt₂.loadMarginalCost_eq_congestedLoadCost hdomℓ₂ hdiffℓ₂]
  have hflow :
      ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁, |(P.flowMarginalCost ℓ fBar₁).ofLp j| =
        ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁, |-Γ₁.mu j| :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hKkt₁.flowMarginalCost_apply_eq hdomf₁ hdifff₁ j]
  rw [hflow]
  exact P.congestedLoadCost_sub_uncongested_imag_abs_le hΓ₁ hI₂ hG l

/-- Combined real and reactive congestion price bounds across all load buses `l : LoadBus N`,
given KKT triples at `fBar₁` and `fBar₂`, `N.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅`,
`P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam`, local effective-domain finiteness, and
differentiability of `reducedOptVal.toReal`. -/
theorem LinDistFlowOpf.loadMarginalCost_sub_abs_le (P : LinDistFlowOpf N)
    {ℓ : LoadDemand N} {fBar₁ fBar₂ : BranchLimit n} {pg₁ qg₁ pg₂ qg₂ : GenVec N}
    {Γ₁ Γ₂ : DualMultipliers N}
    (hKkt₁ : P.IsAssumption1Kkt ℓ fBar₁ pg₁ qg₁ Γ₁)
    (hKkt₂ : P.IsAssumption1Kkt ℓ fBar₂ pg₂ qg₂ Γ₂)
    (hI₂ : N.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅)
    (hG : P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam)
    (hdomf₁ : ∀ᶠ f' in 𝓝 fBar₁, P.reducedOptVal ℓ f' ≠ ⊤)
    (hdifff₁ : DifferentiableAt ℝ (fun f' ↦ (P.reducedOptVal ℓ f').toReal) fBar₁)
    (hdomℓ₁ : ∀ᶠ ℓ' in 𝓝 ℓ, P.reducedOptVal ℓ' fBar₁ ≠ ⊤)
    (hdiffℓ₁ : DifferentiableAt ℝ (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar₁).toReal) ℓ)
    (hdomℓ₂ : ∀ᶠ ℓ' in 𝓝 ℓ, P.reducedOptVal ℓ' fBar₂ ≠ ⊤)
    (hdiffℓ₂ : DifferentiableAt ℝ (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar₂).toReal) ℓ) :
    ∀ l : LoadBus N,
      |(P.loadMarginalCost ℓ fBar₁).ofLp (.inl l) - (P.loadMarginalCost ℓ fBar₂).ofLp (.inl l)| ≤
          congestionBoundConst N (N.bindingBranches pg₁ qg₁ ℓ fBar₁) *
            ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁, |(P.flowMarginalCost ℓ fBar₁).ofLp j| ∧
        |(P.loadMarginalCost ℓ fBar₁).ofLp (.inr l) -
            (P.loadMarginalCost ℓ fBar₂).ofLp (.inr l)| ≤
          congestionBoundConst N (N.bindingBranches pg₁ qg₁ ℓ fBar₁) *
            ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁, |(P.flowMarginalCost ℓ fBar₁).ofLp j| :=
  fun l ↦
    ⟨P.loadMarginalCost_sub_abs_le_real hKkt₁ hKkt₂ hI₂ hG hdomf₁ hdifff₁ hdomℓ₁ hdiffℓ₁ hdomℓ₂
      hdiffℓ₂ l,
     P.loadMarginalCost_sub_abs_le_imag hKkt₁ hKkt₂ hI₂ hG hdomf₁ hdifff₁ hdomℓ₁ hdiffℓ₁ hdomℓ₂
      hdiffℓ₂ l⟩

/-- Combined real and reactive congestion price bounds across all load buses `l : LoadBus N`
given Slater conditions `P.ReducedSlater ℓ fBar₁` and `P.ReducedSlater ℓ fBar₂`, KKT triples at
`fBar₁` and `fBar₂`, `N.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅`,
`P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam`, and differentiability of `reducedOptVal.toReal`. -/
theorem LinDistFlowOpf.loadMarginalCost_sub_abs_le_of_reducedSlater (P : LinDistFlowOpf N)
    {ℓ : LoadDemand N} {fBar₁ fBar₂ : BranchLimit n} {pg₁ qg₁ pg₂ qg₂ : GenVec N}
    {Γ₁ Γ₂ : DualMultipliers N}
    (hS₁ : P.ReducedSlater ℓ fBar₁) (hS₂ : P.ReducedSlater ℓ fBar₂)
    (hKkt₁ : P.IsAssumption1Kkt ℓ fBar₁ pg₁ qg₁ Γ₁)
    (hKkt₂ : P.IsAssumption1Kkt ℓ fBar₂ pg₂ qg₂ Γ₂)
    (hI₂ : N.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅)
    (hG : P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam)
    (hdifff₁ : DifferentiableAt ℝ (fun f' ↦ (P.reducedOptVal ℓ f').toReal) fBar₁)
    (hdiffℓ₁ : DifferentiableAt ℝ (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar₁).toReal) ℓ)
    (hdiffℓ₂ : DifferentiableAt ℝ (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar₂).toReal) ℓ) :
    ∀ l : LoadBus N,
      |(P.loadMarginalCost ℓ fBar₁).ofLp (.inl l) - (P.loadMarginalCost ℓ fBar₂).ofLp (.inl l)| ≤
          congestionBoundConst N (N.bindingBranches pg₁ qg₁ ℓ fBar₁) *
            ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁, |(P.flowMarginalCost ℓ fBar₁).ofLp j| ∧
        |(P.loadMarginalCost ℓ fBar₁).ofLp (.inr l) -
            (P.loadMarginalCost ℓ fBar₂).ofLp (.inr l)| ≤
          congestionBoundConst N (N.bindingBranches pg₁ qg₁ ℓ fBar₁) *
            ∑ j ∈ N.bindingBranches pg₁ qg₁ ℓ fBar₁, |(P.flowMarginalCost ℓ fBar₁).ofLp j| :=
  P.loadMarginalCost_sub_abs_le hKkt₁ hKkt₂ hI₂ hG
    hS₁.eventually_reducedOptVal_ne_top_branchLimit hdifff₁
    hS₁.eventually_reducedOptVal_ne_top_loadDemand hdiffℓ₁
    hS₂.eventually_reducedOptVal_ne_top_loadDemand hdiffℓ₂

end LoadMarginalCosts

/-! ### 5. Non-vacuity witness on `case4baNetwork` -/

section Case4baWitness

private noncomputable def witnessOpf : LinDistFlowOpf case4baNetwork :=
  LinDistFlowOpf.ofBranchImpedances case4baNetwork
    1 (fun _ ↦ 0) (fun _ ↦ 10) (fun _ ↦ 0) 3
    (fun _ ↦ -1) (fun _ ↦ 5) (fun _ ↦ -2) (fun _ ↦ 2)
    (-10) 10 (-10) 10

private lemma witnessOpf_R : witnessOpf.R = case4baNetwork.canonicalR := rfl
private lemma witnessOpf_X : witnessOpf.X = case4baNetwork.canonicalX := rfl
private lemma witnessOpf_v0 : witnessOpf.v0 = 1 := rfl
private lemma witnessOpf_vMin : witnessOpf.vMin = fun _ ↦ 0 := rfl
private lemma witnessOpf_vMax : witnessOpf.vMax = fun _ ↦ 10 := rfl
private lemma witnessOpf_cGen : witnessOpf.cGen = fun _ ↦ 0 := rfl
private lemma witnessOpf_cSlack : witnessOpf.cSlack = 3 := rfl
private lemma witnessOpf_pgMin : witnessOpf.pgMin = fun _ ↦ -1 := rfl
private lemma witnessOpf_pgMax : witnessOpf.pgMax = fun _ ↦ 5 := rfl
private lemma witnessOpf_qgMin : witnessOpf.qgMin = fun _ ↦ -2 := rfl
private lemma witnessOpf_qgMax : witnessOpf.qgMax = fun _ ↦ 2 := rfl
private lemma witnessOpf_psMin : witnessOpf.psMin = -10 := rfl
private lemma witnessOpf_psMax : witnessOpf.psMax = 10 := rfl
private lemma witnessOpf_qsMin : witnessOpf.qsMin = -10 := rfl
private lemma witnessOpf_qsMax : witnessOpf.qsMax = 10 := rfl

private def c4g₀ : GenBus case4baNetwork := ⟨0, by rw [case4baNetwork_isGen]; rfl⟩
private def c4l₁ : LoadBus case4baNetwork := ⟨1, by rw [case4baNetwork_isGen]; rfl⟩
private def c4l₂ : LoadBus case4baNetwork := ⟨2, by rw [case4baNetwork_isGen]; rfl⟩

private lemma c4_genBus_eq (g : GenBus case4baNetwork) : g = c4g₀ := by
  ext
  rcases g with ⟨i, hi⟩
  rw [case4baNetwork_isGen] at hi
  fin_cases i
  · rfl
  · simp at hi
  · simp at hi

private lemma c4_loadBus_cases (l : LoadBus case4baNetwork) : l = c4l₁ ∨ l = c4l₂ := by
  rcases l with ⟨i, hi⟩
  rw [case4baNetwork_isGen] at hi
  fin_cases i
  · simp at hi
  · exact Or.inl (Subtype.ext rfl)
  · exact Or.inr (Subtype.ext rfl)

private lemma c4_sum_gen (f : GenBus case4baNetwork → ℝ) :
    ∑ g : GenBus case4baNetwork, f g = f c4g₀ := by
  refine Finset.sum_eq_single c4g₀ ?_ ?_
  · intro g _ hne; exact absurd (c4_genBus_eq g) hne
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma c4_sum_load (f : LoadBus case4baNetwork → ℝ) :
    ∑ l : LoadBus case4baNetwork, f l = f c4l₁ + f c4l₂ := by
  have hne : c4l₁ ≠ c4l₂ := fun h ↦ by
    have hv := congrArg Subtype.val h
    change (1 : Fin 3) = 2 at hv
    norm_num at hv
  rw [← Finset.sum_pair hne]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact c4_loadBus_cases l

private lemma norm_pair_le_sum (a b : ℝ) : ‖WithLp.toLp 2 (a, b)‖ ≤ |a| + |b| := by
  have hsplit : WithLp.toLp 2 (a, b) = WithLp.toLp 2 (a, (0 : ℝ)) + WithLp.toLp 2 ((0 : ℝ), b) := by
    rw [← WithLp.toLp_add]
    simp
  rw [hsplit]
  refine (norm_add_le _ _).trans_eq ?_
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma abs_fst_le_norm_pair (a b : ℝ) : |a| ≤ ‖WithLp.toLp 2 (a, b)‖ := by
  have hsq : |a| ^ 2 ≤ ‖WithLp.toLp 2 (a, b)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hfst : ‖(WithLp.toLp 2 (a, b)).fst‖ = |a| := Real.norm_eq_abs a
    rw [hfst, sq_abs]
    linarith [sq_nonneg ‖(WithLp.toLp 2 (a, b)).snd‖]
  nlinarith [abs_nonneg a, norm_nonneg (WithLp.toLp 2 (a, b))]

private lemma witnessOpf_reducedObj_eq (pg : GenVec case4baNetwork) :
    witnessOpf.reducedObj pg = -3 * pg.ofLp c4g₀ := by
  rw [witnessOpf.reducedObj_def, PiLp.inner_apply, c4_sum_gen]
  simp only [witnessOpf.tildeCg_apply, witnessOpf_cGen, witnessOpf_cSlack,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma witnessOpf_linCons_of_small {pg qg : GenVec case4baNetwork}
    {ℓ : LoadDemand case4baNetwork}
    (hp : |pg.ofLp c4g₀| ≤ 6) (hq : |qg.ofLp c4g₀| ≤ 1)
    (hℓp₁ : |loadRealDemand ℓ c4l₁| ≤ 1 / 2) (hℓp₂ : |loadRealDemand ℓ c4l₂| ≤ 1 / 2)
    (hℓq₁ : |loadImagDemand ℓ c4l₁| ≤ 1 / 2) (hℓq₂ : |loadImagDemand ℓ c4l₂| ≤ 1 / 2) :
    ∀ r : LinConsIdx 3,
      (witnessOpf.linMp *ᵥ pg.ofLp + witnessOpf.linMq *ᵥ qg.ofLp) r ≤
        (witnessOpf.linG *ᵥ ℓ.ofLp + witnessOpf.linH) r := by
  have hpg_bounds := abs_le.mp hp
  have hqg_bounds := abs_le.mp hq
  have hp1 := abs_le.mp hℓp₁
  have hp2 := abs_le.mp hℓp₂
  have hq1 := abs_le.mp hℓq₁
  have hq2 := abs_le.mp hℓq₂
  intro r
  rcases r with k | k | f4
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, c4_sum_gen,
      c4_sum_load, witnessOpf.linMp_inl, witnessOpf.linMq_inl, witnessOpf.linG_inl_inl,
      witnessOpf.linG_inl_inr, witnessOpf.linH_inl, witnessOpf_R, witnessOpf_X,
      witnessOpf_v0, witnessOpf_vMax]
    have hg0 : c4g₀.1 = 0 := rfl
    have hl1 : c4l₁.1 = 1 := rfl
    have hl2 : c4l₂.1 = 2 := rfl
    rw [hg0, hl1, hl2]
    simp only [← loadRealDemand_apply, ← loadImagDemand_apply]
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      simp only [case4baNetwork_canonicalR_apply, case4baNetwork_canonicalX_apply] <;>
      linarith
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, c4_sum_gen,
      c4_sum_load, witnessOpf.linMp_inr_inl, witnessOpf.linMq_inr_inl,
      witnessOpf.linG_inr_inl_inl, witnessOpf.linG_inr_inl_inr, witnessOpf.linH_inr_inl,
      witnessOpf_R, witnessOpf_X, witnessOpf_v0, witnessOpf_vMin]
    have hg0 : c4g₀.1 = 0 := rfl
    have hl1 : c4l₁.1 = 1 := rfl
    have hl2 : c4l₂.1 = 2 := rfl
    rw [hg0, hl1, hl2]
    simp only [← loadRealDemand_apply, ← loadImagDemand_apply]
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      simp only [case4baNetwork_canonicalR_apply, case4baNetwork_canonicalX_apply] <;>
      linarith
  · rcases (by fin_cases f4 <;> simp : f4 = 0 ∨ f4 = 1 ∨ f4 = 2 ∨ f4 = 3) with
      rfl | rfl | rfl | rfl
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, c4_sum_gen,
        c4_sum_load, witnessOpf.linMp_inr_inr_zero, witnessOpf.linMq_inr_inr_zero,
        witnessOpf.linG_inr_inr_zero_inl, witnessOpf.linG_inr_inr_zero_inr,
        witnessOpf.linH_inr_inr_zero, witnessOpf_psMax, ← loadRealDemand_apply]
      linarith
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, c4_sum_gen,
        c4_sum_load, witnessOpf.linMp_inr_inr_one, witnessOpf.linMq_inr_inr_one,
        witnessOpf.linG_inr_inr_one_inl, witnessOpf.linG_inr_inr_one_inr,
        witnessOpf.linH_inr_inr_one, witnessOpf_psMin, ← loadRealDemand_apply]
      linarith
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, c4_sum_gen,
        c4_sum_load, witnessOpf.linMp_inr_inr_two, witnessOpf.linMq_inr_inr_two,
        witnessOpf.linG_inr_inr_two_inl, witnessOpf.linG_inr_inr_two_inr,
        witnessOpf.linH_inr_inr_two, witnessOpf_qsMax, ← loadImagDemand_apply]
      linarith
    · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, c4_sum_gen,
        c4_sum_load, witnessOpf.linMp_inr_inr_three, witnessOpf.linMq_inr_inr_three,
        witnessOpf.linG_inr_inr_three_inl, witnessOpf.linG_inr_inr_three_inr,
        witnessOpf.linH_inr_inr_three, witnessOpf_qsMin, ← loadImagDemand_apply]
      linarith

private lemma witnessOpf_branchFlows_eval (pg qg : GenVec case4baNetwork)
    (ℓ : LoadDemand case4baNetwork) :
    case4baNetwork.branchFlowVec 0 pg qg ℓ = WithLp.toLp 2 (-pg.ofLp c4g₀, -qg.ofLp c4g₀) ∧
      case4baNetwork.branchFlowVec 1 pg qg ℓ =
        WithLp.toLp 2 (-pg.ofLp c4g₀ - loadRealDemand ℓ c4l₁,
          -qg.ofLp c4g₀ - loadImagDemand ℓ c4l₁) ∧
      case4baNetwork.branchFlowVec 2 pg qg ℓ =
        WithLp.toLp 2 (-loadRealDemand ℓ c4l₂, -loadImagDemand ℓ c4l₂) := by
  have hre := case4baNetwork_branchRealFlow pg ℓ
  have him := case4baNetwork_branchImagFlow qg ℓ
  refine ⟨?_, ?_, ?_⟩
  · rw [case4baNetwork.branchFlowVec_def, hre.1, him.1]; rfl
  · rw [case4baNetwork.branchFlowVec_def, hre.2.1, him.2.1]; rfl
  · rw [case4baNetwork.branchFlowVec_def, hre.2.2, him.2.2]; rfl

private lemma witnessOpf_slater_zero (fBar : BranchLimit 3) (hf0 : 0 < fBar.ofLp 0)
    (hf1 : 0 < fBar.ofLp 1) (hf2 : 0 < fBar.ofLp 2) :
    witnessOpf.ReducedSlater 0 fBar := by
  rw [witnessOpf.reducedSlater_def]
  refine ⟨0, 0, fun r ↦ ?_, fun g ↦ ?_, fun i ↦ ?_⟩
  · rcases r with k | k | f4
    · simp [witnessOpf.linH_inl, witnessOpf_v0, witnessOpf_vMax]
    · simp [witnessOpf.linH_inr_inl, witnessOpf_v0, witnessOpf_vMin]
    · rcases (by fin_cases f4 <;> simp : f4 = 0 ∨ f4 = 1 ∨ f4 = 2 ∨ f4 = 3) with
        rfl | rfl | rfl | rfl
      · simp [witnessOpf.linH_inr_inr_zero, witnessOpf_psMax]
      · simp [witnessOpf.linH_inr_inr_one, witnessOpf_psMin]
      · simp [witnessOpf.linH_inr_inr_two, witnessOpf_qsMax]
      · simp [witnessOpf.linH_inr_inr_three, witnessOpf_qsMin]
  · simp [witnessOpf_pgMin, witnessOpf_pgMax, witnessOpf_qgMin, witnessOpf_qgMax]
  · have hev := witnessOpf_branchFlows_eval 0 0 0
    have hzero : ‖WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))‖ = 0 := by
      change ‖(0 : WithLp 2 (ℝ × ℝ))‖ = 0
      exact norm_zero
    fin_cases i
    · change ‖case4baNetwork.branchFlowVec 0 0 0 0‖ < fBar.ofLp 0
      rw [hev.1]; simp [hzero, hf0]
    · change ‖case4baNetwork.branchFlowVec 1 0 0 0‖ < fBar.ofLp 1
      rw [hev.2.1]; simp [loadRealDemand_apply, loadImagDemand_apply, hzero, hf1]
    · change ‖case4baNetwork.branchFlowVec 2 0 0 0‖ < fBar.ofLp 2
      rw [hev.2.2]; simp [loadRealDemand_apply, loadImagDemand_apply, hzero, hf2]

private lemma witnessOpf_reducedFeasible_branch1 (ℓ : LoadDemand case4baNetwork)
    (fBar : BranchLimit 3) (hf0 : 9 ≤ fBar.ofLp 0) (hf1 : 5 / 2 ≤ fBar.ofLp 1)
    (hf1' : fBar.ofLp 1 ≤ 7 / 2) (hf2 : 9 ≤ fBar.ofLp 2)
    (hℓp₁ : |loadRealDemand ℓ c4l₁| ≤ 1 / 2) (hℓp₂ : |loadRealDemand ℓ c4l₂| ≤ 1 / 2)
    (hℓq₁ : |loadImagDemand ℓ c4l₁| ≤ 1 / 2) (hℓq₂ : |loadImagDemand ℓ c4l₂| ≤ 1 / 2) :
    witnessOpf.ReducedFeasible ℓ fBar
      (WithLp.toLp 2 fun _ ↦ fBar.ofLp 1 - loadRealDemand ℓ c4l₁)
      (WithLp.toLp 2 fun _ ↦ -loadImagDemand ℓ c4l₁) := by
  let pg : GenVec case4baNetwork :=
    WithLp.toLp 2 fun _ ↦ fBar.ofLp 1 - loadRealDemand ℓ c4l₁
  let qg : GenVec case4baNetwork := WithLp.toLp 2 fun _ ↦ -loadImagDemand ℓ c4l₁
  have hp1 := abs_le.mp hℓp₁
  have hq1 := abs_le.mp hℓq₁
  have hp2 := abs_le.mp hℓp₂
  have hq2 := abs_le.mp hℓq₂
  rw [witnessOpf.reducedFeasible_iff]
  refine ⟨witnessOpf_linCons_of_small ?_ ?_ hℓp₁ hℓp₂ hℓq₁ hℓq₂, fun g ↦ ?_, fun i ↦ ?_⟩
  · change |fBar.ofLp 1 - loadRealDemand ℓ c4l₁| ≤ 6
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change |-loadImagDemand ℓ c4l₁| ≤ 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [witnessOpf_pgMin, witnessOpf_pgMax, witnessOpf_qgMin, witnessOpf_qgMax]
    change (-1 : ℝ) ≤ fBar.ofLp 1 - loadRealDemand ℓ c4l₁ ∧
        fBar.ofLp 1 - loadRealDemand ℓ c4l₁ ≤ 5 ∧
      (-2 : ℝ) ≤ -loadImagDemand ℓ c4l₁ ∧ -loadImagDemand ℓ c4l₁ ≤ 2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hev := witnessOpf_branchFlows_eval pg qg ℓ
    fin_cases i
    · change ‖case4baNetwork.branchFlowVec 0 pg qg ℓ‖ ≤ fBar.ofLp 0
      rw [hev.1]
      refine (norm_pair_le_sum _ _).trans ?_
      change |-(fBar.ofLp 1 - loadRealDemand ℓ c4l₁)| + |-(-loadImagDemand ℓ c4l₁)| ≤ fBar.ofLp 0
      rw [abs_neg, abs_neg, abs_neg]
      have h1 : |fBar.ofLp 1 - loadRealDemand ℓ c4l₁| ≤ 4 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · change ‖case4baNetwork.branchFlowVec 1 pg qg ℓ‖ ≤ fBar.ofLp 1
      rw [hev.2.1]
      have hfst :
          -(fBar.ofLp 1 - loadRealDemand ℓ c4l₁) - loadRealDemand ℓ c4l₁ = -fBar.ofLp 1 := by
        ring
      have hsnd : -(-loadImagDemand ℓ c4l₁) - loadImagDemand ℓ c4l₁ = 0 := by ring
      change ‖WithLp.toLp 2
          (-(fBar.ofLp 1 - loadRealDemand ℓ c4l₁) - loadRealDemand ℓ c4l₁,
            -(-loadImagDemand ℓ c4l₁) - loadImagDemand ℓ c4l₁)‖ ≤ fBar.ofLp 1
      rw [hfst, hsnd, WithLp.norm_toLp_fst, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by linarith)]
    · change ‖case4baNetwork.branchFlowVec 2 pg qg ℓ‖ ≤ fBar.ofLp 2
      rw [hev.2.2]
      refine (norm_pair_le_sum _ _).trans ?_
      rw [abs_neg, abs_neg]
      linarith

private lemma witnessOpf_reducedOptVal_branch1_eq (ℓ : LoadDemand case4baNetwork)
    (fBar : BranchLimit 3) (hf0 : 9 ≤ fBar.ofLp 0) (hf1 : 5 / 2 ≤ fBar.ofLp 1)
    (hf1' : fBar.ofLp 1 ≤ 7 / 2) (hf2 : 9 ≤ fBar.ofLp 2)
    (hℓp₁ : |loadRealDemand ℓ c4l₁| ≤ 1 / 2) (hℓp₂ : |loadRealDemand ℓ c4l₂| ≤ 1 / 2)
    (hℓq₁ : |loadImagDemand ℓ c4l₁| ≤ 1 / 2) (hℓq₂ : |loadImagDemand ℓ c4l₂| ≤ 1 / 2) :
    witnessOpf.reducedOptVal ℓ fBar =
      ((-3 * (fBar.ofLp 1 - loadRealDemand ℓ c4l₁) : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [witnessOpf.reducedOptVal_def]
    refine le_trans (sInf_le ⟨(_, _),
      witnessOpf_reducedFeasible_branch1 ℓ fBar hf0 hf1 hf1' hf2 hℓp₁ hℓp₂ hℓq₁ hℓq₂, rfl⟩) ?_
    dsimp only
    rw [witnessOpf_reducedObj_eq, WithLp.ofLp_toLp]
  · rw [witnessOpf.reducedOptVal_def]
    refine le_sInf ?_
    rintro _ ⟨⟨pg', qg'⟩, hfeas', rfl⟩
    rw [EReal.coe_le_coe_iff, witnessOpf_reducedObj_eq]
    have hcon := (witnessOpf.reducedFeasible_iff.mp hfeas').2.2 1
    rw [(witnessOpf_branchFlows_eval pg' qg' ℓ).2.1] at hcon
    have habs : |-pg'.ofLp c4g₀ - loadRealDemand ℓ c4l₁| ≤ fBar.ofLp 1 :=
      (abs_fst_le_norm_pair _ _).trans hcon
    have hle : pg'.ofLp c4g₀ ≤ fBar.ofLp 1 - loadRealDemand ℓ c4l₁ := by
      linarith [(abs_le.mp habs).1]
    linarith

private lemma witnessOpf_reducedFeasible_uncongested (ℓ : LoadDemand case4baNetwork)
    (fBar : BranchLimit 3) (hf0 : 9 ≤ fBar.ofLp 0) (hf1 : 9 ≤ fBar.ofLp 1)
    (hf2 : 9 ≤ fBar.ofLp 2)
    (hℓp₁ : |loadRealDemand ℓ c4l₁| ≤ 1 / 2) (hℓp₂ : |loadRealDemand ℓ c4l₂| ≤ 1 / 2)
    (hℓq₁ : |loadImagDemand ℓ c4l₁| ≤ 1 / 2) (hℓq₂ : |loadImagDemand ℓ c4l₂| ≤ 1 / 2) :
    witnessOpf.ReducedFeasible ℓ fBar (WithLp.toLp 2 fun _ ↦ 5) 0 := by
  let pg : GenVec case4baNetwork := WithLp.toLp 2 fun _ ↦ 5
  have hp1 := abs_le.mp hℓp₁
  have hp2 := abs_le.mp hℓp₂
  have hq1 := abs_le.mp hℓq₁
  have hq2 := abs_le.mp hℓq₂
  rw [witnessOpf.reducedFeasible_iff]
  refine ⟨witnessOpf_linCons_of_small ?_ ?_ hℓp₁ hℓp₂ hℓq₁ hℓq₂, fun g ↦ ?_, fun i ↦ ?_⟩
  · change |(5 : ℝ)| ≤ 6; norm_num
  · change |(0 : ℝ)| ≤ 1; norm_num
  · simp only [PiLp.zero_apply, witnessOpf_pgMin, witnessOpf_pgMax,
      witnessOpf_qgMin, witnessOpf_qgMax]
    change (-1 : ℝ) ≤ 5 ∧ (5 : ℝ) ≤ 5 ∧ (-2 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 2
    norm_num
  · have hev := witnessOpf_branchFlows_eval pg 0 ℓ
    fin_cases i
    · change ‖case4baNetwork.branchFlowVec 0 pg 0 ℓ‖ ≤ fBar.ofLp 0
      rw [hev.1]
      change ‖WithLp.toLp 2 (-(5 : ℝ), -(0 : ℝ))‖ ≤ fBar.ofLp 0
      rw [neg_zero, WithLp.norm_toLp_fst, Real.norm_eq_abs, abs_neg]
      norm_num
      linarith
    · change ‖case4baNetwork.branchFlowVec 1 pg 0 ℓ‖ ≤ fBar.ofLp 1
      rw [hev.2.1]
      refine (norm_pair_le_sum _ _).trans ?_
      change |-5 - loadRealDemand ℓ c4l₁| + |-0 - loadImagDemand ℓ c4l₁| ≤ fBar.ofLp 1
      have h1 : |-5 - loadRealDemand ℓ c4l₁| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |-0 - loadImagDemand ℓ c4l₁| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · change ‖case4baNetwork.branchFlowVec 2 pg 0 ℓ‖ ≤ fBar.ofLp 2
      rw [hev.2.2]
      refine (norm_pair_le_sum _ _).trans ?_
      rw [abs_neg, abs_neg]
      linarith

private lemma witnessOpf_reducedOptVal_uncongested_eq (ℓ : LoadDemand case4baNetwork)
    (fBar : BranchLimit 3) (hf0 : 9 ≤ fBar.ofLp 0) (hf1 : 9 ≤ fBar.ofLp 1)
    (hf2 : 9 ≤ fBar.ofLp 2)
    (hℓp₁ : |loadRealDemand ℓ c4l₁| ≤ 1 / 2) (hℓp₂ : |loadRealDemand ℓ c4l₂| ≤ 1 / 2)
    (hℓq₁ : |loadImagDemand ℓ c4l₁| ≤ 1 / 2) (hℓq₂ : |loadImagDemand ℓ c4l₂| ≤ 1 / 2) :
    witnessOpf.reducedOptVal ℓ fBar = ((-15 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [witnessOpf.reducedOptVal_def]
    refine le_trans (sInf_le ⟨(_, _),
      witnessOpf_reducedFeasible_uncongested ℓ fBar hf0 hf1 hf2 hℓp₁ hℓp₂ hℓq₁ hℓq₂, rfl⟩) ?_
    dsimp only
    rw [witnessOpf_reducedObj_eq, WithLp.ofLp_toLp]
    norm_num
  · rw [witnessOpf.reducedOptVal_def]
    refine le_sInf ?_
    rintro _ ⟨⟨pg', qg'⟩, hfeas', rfl⟩
    rw [EReal.coe_le_coe_iff, witnessOpf_reducedObj_eq]
    have hbox := (witnessOpf.reducedFeasible_iff.mp hfeas').2.1 c4g₀
    rw [witnessOpf_pgMax] at hbox
    linarith

private lemma nhds_coord_abs_lt_branchLimit (fBar : BranchLimit 3) (i : Fin 3) {r : ℝ}
    (hr : 0 < r) : ∀ᶠ f' in 𝓝 fBar, |f'.ofLp i - fBar.ofLp i| < r :=
  (isOpen_lt
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).sub continuous_const).abs
    continuous_const).mem_nhds (by simpa using hr)

private lemma nhds_coord_abs_lt_loadDemand (ℓ : LoadDemand case4baNetwork)
    (u : LoadBus case4baNetwork ⊕ LoadBus case4baNetwork) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ℓ' in 𝓝 ℓ, |ℓ'.ofLp u - ℓ.ofLp u| < r :=
  (isOpen_lt
    ((PiLp.continuous_apply 2
      (fun _ : LoadBus case4baNetwork ⊕ LoadBus case4baNetwork ↦ ℝ) u).sub
      continuous_const).abs
    continuous_const).mem_nhds (by simpa using hr)

private lemma nhds_loadDemand_small_zero :
    ∀ᶠ ℓ' : LoadDemand case4baNetwork in 𝓝 0,
      |ℓ'.ofLp (.inl c4l₁)| < 1 / 2 ∧ |ℓ'.ofLp (.inl c4l₂)| < 1 / 2 ∧
        |ℓ'.ofLp (.inr c4l₁)| < 1 / 2 ∧ |ℓ'.ofLp (.inr c4l₂)| < 1 / 2 := by
  have hp1 := nhds_coord_abs_lt_loadDemand 0 (.inl c4l₁) (by norm_num : (0 : ℝ) < 1 / 2)
  have hp2 := nhds_coord_abs_lt_loadDemand 0 (.inl c4l₂) (by norm_num : (0 : ℝ) < 1 / 2)
  have hq1 := nhds_coord_abs_lt_loadDemand 0 (.inr c4l₁) (by norm_num : (0 : ℝ) < 1 / 2)
  have hq2 := nhds_coord_abs_lt_loadDemand 0 (.inr c4l₂) (by norm_num : (0 : ℝ) < 1 / 2)
  refine (hp1.and (hp2.and (hq1.and hq2))).mono fun ℓ' hℓ' ↦ ?_
  simpa using hℓ'

private def witnessFBar1 : BranchLimit 3 :=
  WithLp.toLp 2 fun i ↦ match i with | 0 => 10 | 1 => 3 | 2 => 10
private def witnessFBar2 : BranchLimit 3 := WithLp.toLp 2 fun _ ↦ 10
private def witnessPg1 : GenVec case4baNetwork := WithLp.toLp 2 fun _ ↦ 3
private def witnessQg1 : GenVec case4baNetwork := 0
private def witnessGamma1 : DualMultipliers case4baNetwork := {
  lam := 0, alphaLb := 0, alphaUb := 0, betaLb := 0, betaUb := 0
  theta := fun i ↦ if i = 1 then 3 else 0, phi := 0, mu := fun i ↦ if i = 1 then 3 else 0
}
private def witnessPg2 : GenVec case4baNetwork := WithLp.toLp 2 fun _ ↦ 5
private def witnessQg2 : GenVec case4baNetwork := 0
private def witnessGamma2 : DualMultipliers case4baNetwork := {
  lam := 0, alphaLb := 0, alphaUb := fun _ ↦ 3, betaLb := 0, betaUb := 0
  theta := 0, phi := 0, mu := 0
}

private lemma witness_kkt1 :
    witnessOpf.ReducedSlater 0 witnessFBar1 ∧
      witnessOpf.IsAssumption1Kkt 0 witnessFBar1 witnessPg1 witnessQg1 witnessGamma1 := by
  have hf : witnessFBar1.ofLp 0 = 10 ∧ witnessFBar1.ofLp 1 = 3 ∧
      witnessFBar1.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  have hS : witnessOpf.ReducedSlater 0 witnessFBar1 :=
    witnessOpf_slater_zero witnessFBar1 (by rw [hf.1]; norm_num) (by rw [hf.2.1]; norm_num)
      (by rw [hf.2.2]; norm_num)
  have hfeas : witnessOpf.ReducedFeasible 0 witnessFBar1 witnessPg1 witnessQg1 := by
    have h := witnessOpf_reducedFeasible_branch1 0 witnessFBar1 (by rw [hf.1]; norm_num)
      (by rw [hf.2.1]; norm_num) (by rw [hf.2.1]; norm_num) (by rw [hf.2.2]; norm_num)
      (by simp [loadRealDemand_apply]) (by simp [loadRealDemand_apply])
      (by simp [loadImagDemand_apply]) (by simp [loadImagDemand_apply])
    have hpg : (WithLp.toLp 2 fun _ : GenBus case4baNetwork ↦
        witnessFBar1.ofLp 1 - loadRealDemand 0 c4l₁) = witnessPg1 := by
      ext g; simp [witnessPg1, hf.2.1, loadRealDemand_apply]
    have hqg : (WithLp.toLp 2 fun _ : GenBus case4baNetwork ↦
        -loadImagDemand 0 c4l₁) = witnessQg1 := by
      ext g; simp [witnessQg1, loadImagDemand_apply]
    rwa [hpg, hqg] at h
  have hopt : witnessOpf.IsReducedOptimal 0 witnessFBar1 witnessPg1 witnessQg1 := by
    rw [witnessOpf.isReducedOptimal_iff]
    refine ⟨hfeas, fun pg' qg' hfeas' ↦ ?_⟩
    rw [witnessOpf_reducedObj_eq, witnessOpf_reducedObj_eq]
    have hcon := (witnessOpf.reducedFeasible_iff.mp hfeas').2.2 1
    rw [(witnessOpf_branchFlows_eval pg' qg' 0).2.1] at hcon
    simp only [loadRealDemand_apply, PiLp.zero_apply, sub_zero] at hcon
    have hle : pg'.ofLp c4g₀ ≤ 3 := by
      have habs : |-pg'.ofLp c4g₀| ≤ witnessFBar1.ofLp 1 := (abs_fst_le_norm_pair _ _).trans hcon
      rw [abs_neg, hf.2.1] at habs
      exact (abs_le.mp habs).2
    have hpg1 : witnessPg1.ofLp c4g₀ = 3 := rfl
    linarith
  have hdualFeas : witnessOpf.DualFeasible witnessGamma1 := by
    rw [witnessOpf.dualFeasible_iff]
    refine ⟨?_, ?_, fun i ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩,
      fun i ↦ ?_⟩
    · ext g; rw [c4_genBus_eq g]
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply, witnessOpf.tildeCg_apply,
        witnessOpf_cGen, witnessOpf_cSlack, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      dsimp only [witnessGamma1]
      rw [ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide),
        ite_eq_right_iff.mpr (by decide), case4baNetwork_rVec_one]
      norm_num
    · ext g; simp [witnessGamma1]
    · fin_cases i
      · simp [witnessGamma1]
      · simp [witnessGamma1, WithLp.norm_toLp_fst]
      · simp [witnessGamma1]
    · fin_cases i <;> simp [witnessGamma1]
  have hdObj : witnessOpf.dualObj 0 witnessFBar1 witnessGamma1 = -9 := by
    rw [witnessOpf.dualObj_def]; simp [witnessGamma1, hf.2.1]; norm_num
  have hdualOpt : witnessOpf.IsDualOptimal 0 witnessFBar1 witnessGamma1 := by
    rw [witnessOpf.isDualOptimal_iff]
    refine ⟨hdualFeas, fun Γ' hΓ' ↦ ?_⟩
    have hle := witnessOpf.dualObj_le_reducedObj hfeas hΓ'
    have hrobj : witnessOpf.reducedObj witnessPg1 = -9 := by
      rw [witnessOpf_reducedObj_eq]; norm_num [witnessPg1]
    linarith
  refine ⟨hS, ?_⟩
  rw [witnessOpf.isAssumption1Kkt_iff]
  exact ⟨hopt, hdualOpt, by simp [witnessGamma1], by simp [witnessGamma1],
    by simp [witnessGamma1], by simp [witnessGamma1], by simp [witnessGamma1]⟩

private lemma witness_kkt2 :
    witnessOpf.ReducedSlater 0 witnessFBar2 ∧
      witnessOpf.IsAssumption1Kkt 0 witnessFBar2 witnessPg2 witnessQg2 witnessGamma2 := by
  have hf : witnessFBar2.ofLp 0 = 10 ∧ witnessFBar2.ofLp 1 = 10 ∧
      witnessFBar2.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  have hS : witnessOpf.ReducedSlater 0 witnessFBar2 :=
    witnessOpf_slater_zero witnessFBar2 (by rw [hf.1]; norm_num) (by rw [hf.2.1]; norm_num)
      (by rw [hf.2.2]; norm_num)
  have hfeas : witnessOpf.ReducedFeasible 0 witnessFBar2 witnessPg2 witnessQg2 :=
    witnessOpf_reducedFeasible_uncongested 0 witnessFBar2 (by rw [hf.1]; norm_num)
      (by rw [hf.2.1]; norm_num) (by rw [hf.2.2]; norm_num)
      (by simp [loadRealDemand_apply]) (by simp [loadRealDemand_apply])
      (by simp [loadImagDemand_apply]) (by simp [loadImagDemand_apply])
  have hopt : witnessOpf.IsReducedOptimal 0 witnessFBar2 witnessPg2 witnessQg2 := by
    rw [witnessOpf.isReducedOptimal_iff]
    refine ⟨hfeas, fun pg' qg' hfeas' ↦ ?_⟩
    rw [witnessOpf_reducedObj_eq, witnessOpf_reducedObj_eq]
    have hbox := (witnessOpf.reducedFeasible_iff.mp hfeas').2.1 c4g₀
    rw [witnessOpf_pgMax] at hbox
    have hpg2 : witnessPg2.ofLp c4g₀ = 5 := rfl
    linarith
  have hdualFeas : witnessOpf.DualFeasible witnessGamma2 := by
    rw [witnessOpf.dualFeasible_iff]
    refine ⟨?_, by simp [witnessGamma2], fun _ ↦ by simp [witnessGamma2], fun _ ↦ le_rfl,
      fun _ ↦ ⟨le_rfl, by norm_num [witnessGamma2], le_rfl, le_rfl⟩, fun _ ↦ le_rfl⟩
    ext g; simp [witnessGamma2, witnessOpf_cGen, witnessOpf_cSlack]
  have hdObj : witnessOpf.dualObj 0 witnessFBar2 witnessGamma2 = -15 := by
    rw [witnessOpf.dualObj_def]
    simp only [witnessGamma2, dotProduct, c4_sum_gen, witnessOpf_pgMax]
    norm_num
  have hdualOpt : witnessOpf.IsDualOptimal 0 witnessFBar2 witnessGamma2 := by
    rw [witnessOpf.isDualOptimal_iff]
    refine ⟨hdualFeas, fun Γ' hΓ' ↦ ?_⟩
    have hle := witnessOpf.dualObj_le_reducedObj hfeas hΓ'
    have hrobj : witnessOpf.reducedObj witnessPg2 = -15 := by
      rw [witnessOpf_reducedObj_eq]; norm_num [witnessPg2]
    linarith
  refine ⟨hS, ?_⟩
  rw [witnessOpf.isAssumption1Kkt_iff]
  refine ⟨hopt, hdualOpt, by simp [witnessGamma2], by simp [witnessGamma2], ?_,
    by simp [witnessGamma2], by simp [witnessGamma2]⟩
  rw [dotProduct, c4_sum_gen]; simp [witnessGamma2, witnessOpf_pgMax, witnessPg2]

private lemma witness_diff :
    DifferentiableAt ℝ (fun f' ↦ (witnessOpf.reducedOptVal 0 f').toReal) witnessFBar1 ∧
      DifferentiableAt ℝ (fun ℓ' ↦ (witnessOpf.reducedOptVal ℓ' witnessFBar1).toReal) 0 ∧
      DifferentiableAt ℝ (fun ℓ' ↦ (witnessOpf.reducedOptVal ℓ' witnessFBar2).toReal) 0 := by
  have hf1 : witnessFBar1.ofLp 0 = 10 ∧ witnessFBar1.ofLp 1 = 3 ∧
      witnessFBar1.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  have hf2 : witnessFBar2.ofLp 0 = 10 ∧ witnessFBar2.ofLp 1 = 10 ∧
      witnessFBar2.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have hev : (fun f' : BranchLimit 3 ↦ (witnessOpf.reducedOptVal 0 f').toReal) =ᶠ[𝓝 witnessFBar1]
        fun f' ↦ -3 * EuclideanSpace.proj 1 f' := by
      have hf0 := nhds_coord_abs_lt_branchLimit witnessFBar1 0 (by norm_num : (0 : ℝ) < 1 / 2)
      have hf1' := nhds_coord_abs_lt_branchLimit witnessFBar1 1 (by norm_num : (0 : ℝ) < 1 / 2)
      have hf2' := nhds_coord_abs_lt_branchLimit witnessFBar1 2 (by norm_num : (0 : ℝ) < 1 / 2)
      refine (hf0.and (hf1'.and hf2')).mono fun f' hf' ↦ ?_
      dsimp only
      have h0b := abs_le.mp hf'.1.le; have h1b := abs_le.mp hf'.2.1.le
      have h2b := abs_le.mp hf'.2.2.le
      rw [hf1.1] at h0b; rw [hf1.2.1] at h1b; rw [hf1.2.2] at h2b
      have hval := witnessOpf_reducedOptVal_branch1_eq 0 f' (by linarith) (by linarith)
        (by linarith) (by linarith) (by simp [loadRealDemand_apply])
        (by simp [loadRealDemand_apply]) (by simp [loadImagDemand_apply])
        (by simp [loadImagDemand_apply])
      rw [hval, EReal.toReal_coe]
      simp [loadRealDemand_apply, EuclideanSpace.proj]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).differentiableAt.const_mul
      (-3)).congr_of_eventuallyEq hev
  · have hev : (fun ℓ' : LoadDemand case4baNetwork ↦
          (witnessOpf.reducedOptVal ℓ' witnessFBar1).toReal) =ᶠ[𝓝 0]
        fun ℓ' ↦ -9 + 3 *
          EuclideanSpace.proj (𝕜 := ℝ) (ι := LoadBus case4baNetwork ⊕ LoadBus case4baNetwork)
            (.inl c4l₁) ℓ' := by
      refine nhds_loadDemand_small_zero.mono fun ℓ' hℓ' ↦ ?_
      dsimp only
      have hval := witnessOpf_reducedOptVal_branch1_eq ℓ' witnessFBar1
        (by rw [hf1.1]; norm_num) (by rw [hf1.2.1]; norm_num) (by rw [hf1.2.1]; norm_num)
        (by rw [hf1.2.2]; norm_num)
        (by simpa [loadRealDemand_apply] using hℓ'.1.le)
        (by simpa [loadRealDemand_apply] using hℓ'.2.1.le)
        (by simpa [loadImagDemand_apply] using hℓ'.2.2.1.le)
        (by simpa [loadImagDemand_apply] using hℓ'.2.2.2.le)
      rw [hval, EReal.toReal_coe, hf1.2.1]
      simp only [loadRealDemand_apply, EuclideanSpace.proj, PiLp.proj_apply]
      ring
    exact (((EuclideanSpace.proj (𝕜 := ℝ)
      (ι := LoadBus case4baNetwork ⊕ LoadBus case4baNetwork)
      (.inl c4l₁)).differentiableAt.const_mul 3).const_add (-9)).congr_of_eventuallyEq hev
  · have hev : (fun ℓ' : LoadDemand case4baNetwork ↦
          (witnessOpf.reducedOptVal ℓ' witnessFBar2).toReal) =ᶠ[𝓝 0]
        fun _ ↦ (-15 : ℝ) := by
      refine nhds_loadDemand_small_zero.mono fun ℓ' hℓ' ↦ ?_
      dsimp only
      have hval := witnessOpf_reducedOptVal_uncongested_eq ℓ' witnessFBar2
        (by rw [hf2.1]; norm_num) (by rw [hf2.2.1]; norm_num) (by rw [hf2.2.2]; norm_num)
        (by simpa [loadRealDemand_apply] using hℓ'.1.le)
        (by simpa [loadRealDemand_apply] using hℓ'.2.1.le)
        (by simpa [loadImagDemand_apply] using hℓ'.2.2.1.le)
        (by simpa [loadImagDemand_apply] using hℓ'.2.2.2.le)
      rw [hval, EReal.toReal_coe]
    exact (differentiableAt_const (-15 : ℝ)).congr_of_eventuallyEq hev

/-- Joint non-vacuity witness on `case4baNetwork`: exhibits an OPF `P`, demand `ℓ`, and limits
`fBar₁`, `fBar₂` jointly satisfying `ReducedSlater`, `IsAssumption1Kkt`, differentiability of
`reducedOptVal.toReal`, `P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam`, nonempty binding set
with `0 < congestionBoundConst`, empty uncongested binding set, nonzero flow marginal cost sum,
and load marginal cost jump `3`. -/
theorem exists_joint_thm1_witness :
    ∃ (P : LinDistFlowOpf case4baNetwork) (ℓ : LoadDemand case4baNetwork)
      (fBar₁ fBar₂ : BranchLimit 3) (pg₁ qg₁ pg₂ qg₂ : GenVec case4baNetwork)
      (Γ₁ Γ₂ : DualMultipliers case4baNetwork),
      P.ReducedSlater ℓ fBar₁ ∧
      P.ReducedSlater ℓ fBar₂ ∧
      P.IsAssumption1Kkt ℓ fBar₁ pg₁ qg₁ Γ₁ ∧
      P.IsAssumption1Kkt ℓ fBar₂ pg₂ qg₂ Γ₂ ∧
      DifferentiableAt ℝ (fun f' ↦ (P.reducedOptVal ℓ f').toReal) fBar₁ ∧
      DifferentiableAt ℝ (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar₁).toReal) ℓ ∧
      DifferentiableAt ℝ (fun ℓ' ↦ (P.reducedOptVal ℓ' fBar₂).toReal) ℓ ∧
      P.linGᵀ *ᵥ Γ₁.lam = P.linGᵀ *ᵥ Γ₂.lam ∧
      (case4baNetwork.bindingBranches pg₁ qg₁ ℓ fBar₁).Nonempty ∧
      0 < congestionBoundConst case4baNetwork (case4baNetwork.bindingBranches pg₁ qg₁ ℓ fBar₁) ∧
      case4baNetwork.bindingBranches pg₂ qg₂ ℓ fBar₂ = ∅ ∧
      0 < ∑ j ∈ case4baNetwork.bindingBranches pg₁ qg₁ ℓ fBar₁,
        |(P.flowMarginalCost ℓ fBar₁).ofLp j| ∧
      |(P.loadMarginalCost ℓ fBar₁).ofLp (.inl ⟨1, by rw [case4baNetwork_isGen]; rfl⟩) -
          (P.loadMarginalCost ℓ fBar₂).ofLp
            (.inl ⟨1, by rw [case4baNetwork_isGen]; rfl⟩)| = 3 := by
  obtain ⟨hS₁, hKkt₁⟩ := witness_kkt1
  obtain ⟨hS₂, hKkt₂⟩ := witness_kkt2
  obtain ⟨hdifff₁, hdiffℓ₁, hdiffℓ₂⟩ := witness_diff
  have hf1 : witnessFBar1.ofLp 0 = 10 ∧ witnessFBar1.ofLp 1 = 3 ∧
      witnessFBar1.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  have hf2 : witnessFBar2.ofLp 0 = 10 ∧ witnessFBar2.ofLp 1 = 10 ∧
      witnessFBar2.ofLp 2 = 10 := ⟨rfl, rfl, rfl⟩
  have hI₁ : case4baNetwork.bindingBranches witnessPg1 witnessQg1 0 witnessFBar1 = {1} := by
    ext i
    rw [case4baNetwork.mem_bindingBranches_iff, Finset.mem_singleton]
    have hev := witnessOpf_branchFlows_eval witnessPg1 witnessQg1 0
    fin_cases i
    · change ‖case4baNetwork.branchFlowVec 0 witnessPg1 witnessQg1 0‖ =
        witnessFBar1.ofLp 0 ↔ (0 : Fin 3) = 1
      rw [hev.1]; simp [witnessPg1, witnessQg1, WithLp.norm_toLp_fst, hf1.1]
    · change ‖case4baNetwork.branchFlowVec 1 witnessPg1 witnessQg1 0‖ =
        witnessFBar1.ofLp 1 ↔ (1 : Fin 3) = 1
      rw [hev.2.1]; simp [witnessPg1, witnessQg1, WithLp.norm_toLp_fst, hf1.2.1]
    · change ‖case4baNetwork.branchFlowVec 2 witnessPg1 witnessQg1 0‖ =
        witnessFBar1.ofLp 2 ↔ (2 : Fin 3) = 1
      rw [hev.2.2]; simp [WithLp.norm_toLp_fst, hf1.2.2]
  have hI₂ : case4baNetwork.bindingBranches witnessPg2 witnessQg2 0 witnessFBar2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [case4baNetwork.mem_bindingBranches_iff] at hi
    have hev := witnessOpf_branchFlows_eval witnessPg2 witnessQg2 0
    fin_cases i
    · change ‖case4baNetwork.branchFlowVec 0 witnessPg2 witnessQg2 0‖ = witnessFBar2.ofLp 0 at hi
      rw [hev.1] at hi
      change ‖WithLp.toLp 2 (-(5 : ℝ), -(0 : ℝ))‖ = witnessFBar2.ofLp 0 at hi
      rw [neg_zero, WithLp.norm_toLp_fst, Real.norm_eq_abs, abs_neg, hf2.1] at hi
      norm_num at hi
    · change ‖case4baNetwork.branchFlowVec 1 witnessPg2 witnessQg2 0‖ = witnessFBar2.ofLp 1 at hi
      rw [hev.2.1] at hi
      change ‖WithLp.toLp 2 (-(5 : ℝ) - 0, -(0 : ℝ) - 0)‖ = witnessFBar2.ofLp 1 at hi
      simp [WithLp.norm_toLp_fst, hf2.2.1] at hi
    · change ‖case4baNetwork.branchFlowVec 2 witnessPg2 witnessQg2 0‖ = witnessFBar2.ofLp 2 at hi
      rw [hev.2.2] at hi
      change ‖WithLp.toLp 2 (-(0 : ℝ), -(0 : ℝ))‖ = witnessFBar2.ofLp 2 at hi
      simp [WithLp.norm_toLp_fst, hf2.2.2] at hi
  have hKpos : 0 < congestionBoundConst case4baNetwork
      (case4baNetwork.bindingBranches witnessPg1 witnessQg1 0 witnessFBar1) := by
    rw [hI₁, congestionBoundConst_def, dite_eq_left (Finset.singleton_nonempty 1),
      Finset.sup'_singleton]
    have hnorms := case4baNetwork_norms_branch_one
    have hprod_sq : ‖WithLp.toLp 2 (case4baNetwork.sVec 1, case4baNetwork.tVec 1)‖ ^ 2 = 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖case4baNetwork.sVec 1‖ ^ 2 + ‖case4baNetwork.tVec 1‖ ^ 2 = 2
      rw [← case4baNetwork.norm_sVec_eq_norm_tVec 1, hnorms.2.1]; norm_num
    have hprod_pos : 0 < ‖WithLp.toLp 2 (case4baNetwork.sVec 1, case4baNetwork.tVec 1)‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (case4baNetwork.sVec 1, case4baNetwork.tVec 1))]
    rw [hnorms.2.2, Nat.cast_one, Real.sqrt_one, one_mul]
    exact hprod_pos
  have hflowSumPos :
      0 < ∑ j ∈ case4baNetwork.bindingBranches witnessPg1 witnessQg1 0 witnessFBar1,
        |(witnessOpf.flowMarginalCost 0 witnessFBar1).ofLp j| := by
    rw [hI₁, Finset.sum_singleton,
      hKkt₁.flowMarginalCost_apply_eq_of_reducedSlater hS₁ hdifff₁ 1]
    simp [witnessGamma1]
  have hjump :
      |(witnessOpf.loadMarginalCost 0 witnessFBar1).ofLp (.inl c4l₁) -
          (witnessOpf.loadMarginalCost 0 witnessFBar2).ofLp (.inl c4l₁)| = 3 := by
    rw [hKkt₁.loadMarginalCost_eq_congestedLoadCost_of_reducedSlater hS₁ hdiffℓ₁,
      hKkt₂.loadMarginalCost_eq_of_bindingBranches_empty hI₂
        hS₂.eventually_reducedOptVal_ne_top_loadDemand hdiffℓ₂,
      witnessOpf.congestedLoadCost_apply, hI₁, Finset.sum_singleton]
    simp only [witnessGamma1, witnessGamma2, Matrix.mulVec_zero, Pi.zero_apply, neg_zero,
      ↓reduceIte, case4baNetwork_sVec_one, case4baNetwork_tVec_one, mul_zero, add_zero, zero_sub]
    have hc4l1 : c4l₁.1 = 1 := rfl
    simp [hc4l1]
  exact ⟨witnessOpf, 0, witnessFBar1, witnessFBar2, witnessPg1, witnessQg1,
    witnessPg2, witnessQg2, witnessGamma1, witnessGamma2, hS₁, hS₂, hKkt₁, hKkt₂,
    hdifff₁, hdiffℓ₁, hdiffℓ₂, by simp [witnessGamma1, witnessGamma2],
    by rw [hI₁]; exact Finset.singleton_nonempty 1, hKpos, hI₂, hflowSumPos, hjump⟩

end Case4baWitness

end Papers.arxiv_2305_00400
