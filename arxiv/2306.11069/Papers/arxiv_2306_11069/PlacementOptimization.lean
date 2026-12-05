module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnny Tiu, Shankar Ramharack, Patrick
   Hosein, "On the Optimal Placement of Electric Vehicle Charging Stations", arXiv:2306.11069,
   https://arxiv.org/abs/2306.11069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11069.Defs
public import PaperLib.Optimization.LinearProgramming.StrongDuality

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# Charging Station Placement Optimization: Existence, Duality, and Flow

Feasibility necessary conditions, global MILP optimum attainment, LP-relaxation lower bounds and
$\varepsilon$-near-optimality certificates, inequality-form LP strong duality, and bipartite
network flow equivalence for `arXiv:2306.11069`.

## Main declarations
- `IsMilpFeasible.demand_nonneg`, `IsMilpFeasible.init_le_parking`,
  `IsMilpFeasible.sum_demand_le_supply`, `IsMilpFeasible.sum_demand_le_max_parking`,
  `IsLpRelaxFeasible.demand_nonneg`, `IsLpRelaxFeasible.sum_demand_le_supply`.
- `exists_isMilpOptimal_of_feasible`, `lpLowerBound_le_milp`, `milp_eps_optimal_of_lp_bound`,
  `milp_pointZeroOnePercent_optimal`.
- `placementLpMatrix`, `placementLpRhs`, `placementLpCost`, `placementLpPrimalVec`,
  `placementLpSplitVec`, `isLpRelaxFeasible_iff_isIneqPrimalFeasible`,
  `placementLpCost_dotProduct_eq`, `placementLpDual_le_milp`,
  `exists_isLpRelaxOptimal_and_dual_of_feasible`.
- `IsBipartiteAssignmentFlow`, `isBipartiteAssignmentFlow_iff`,
  `IsBipartiteAssignmentFlow.totalFlow_eq`, `isMilpFeasible_iff_bipartiteFlow`.

## Source correspondence
Anchored to `evdemand.tex` (`arXiv:2306.11069`), Sec. 2.3, 3.2, 4.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2306_11069

/-! ### 1. MILP and LP feasibility necessary conditions -/

section FeasibilityNecessary

variable {I J : Type*} [Fintype I] [Fintype J]
variable {capS capF : ℝ} {p initS initF : J → ℕ} {Dhat : I → ℝ} {x : I → J → ℝ}

section LpNecessary

variable {nS nF : J → ℝ}

/-- Every demand point in an LP-relaxation-feasible placement has nonnegative demand. -/
theorem IsLpRelaxFeasible.demand_nonneg
    (h : IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF) : ∀ i, 0 ≤ Dhat i :=
  fun i ↦ h.demand_eq i ▸ Finset.sum_nonneg fun j _ ↦ h.flow_nonneg i j

/-- Initial charger counts at each site cannot exceed parking capacity when LP-feasible. -/
theorem IsLpRelaxFeasible.init_le_parking
    (h : IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF) :
    ∀ j, (initS j : ℝ) + (initF j : ℝ) ≤ (p j : ℝ) :=
  fun j ↦ (add_le_add (h.initSlow_le j) (h.initFast_le j)).trans (h.parking_le j)

/-- Total demand cannot exceed total installed charging supply in an LP-feasible placement. -/
theorem IsLpRelaxFeasible.sum_demand_le_supply
    (h : IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF) :
    ∑ i : I, Dhat i ≤ ∑ j : J, (capS * nS j + capF * nF j) :=
  calc ∑ i : I, Dhat i
      = ∑ i : I, ∑ j : J, x i j := Finset.sum_congr rfl fun i _ ↦ (h.demand_eq i).symm
    _ = ∑ j : J, ∑ i : I, x i j := Finset.sum_comm
    _ ≤ ∑ j : J, (capS * nS j + capF * nF j) :=
      Finset.sum_le_sum fun j _ ↦ h.supply_le j

/-- Total demand is bounded by peak unit capacity times total parking spots when LP-feasible. -/
theorem IsLpRelaxFeasible.sum_demand_le_max_parking
    (h : IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF)
    (hS : 0 ≤ capS) (hF : 0 ≤ capF) :
    ∑ i : I, Dhat i ≤ max capS capF * ∑ j : J, (p j : ℝ) := by
  have hmax : 0 ≤ max capS capF := by
    rcases le_total capS capF with hle | hle
    · rw [max_eq_right hle]; exact hF
    · rw [max_eq_left hle]; exact hS
  refine h.sum_demand_le_supply.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : capS * nS j + capF * nF j ≤ max capS capF * (nS j + nF j) := by
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left capS capF) (h.slow_nonneg j))
      (mul_le_mul_of_nonneg_right (le_max_right capS capF) (h.fast_nonneg j))
  exact h1.trans (mul_le_mul_of_nonneg_left (h.parking_le j) hmax)

end LpNecessary

section MilpNecessary

variable {nS nF : J → ℕ}

/-- Every demand point in a MILP-feasible placement has nonnegative forecasted demand. -/
theorem IsMilpFeasible.demand_nonneg
    (h : IsMilpFeasible capS capF p initS initF Dhat x nS nF) : ∀ i, 0 ≤ Dhat i :=
  h.toLpRelaxFeasible.demand_nonneg

/-- Baseline slow and fast chargers at each site cannot exceed parking capacity when MILP-feasible.
-/
theorem IsMilpFeasible.init_le_parking
    (h : IsMilpFeasible capS capF p initS initF Dhat x nS nF) :
    ∀ j, initS j + initF j ≤ p j :=
  fun j ↦ (add_le_add (h.initSlow_le j) (h.initFast_le j)).trans (h.parking_le j)

/-- Total forecasted demand cannot exceed total installed charging supply when MILP-feasible. -/
theorem IsMilpFeasible.sum_demand_le_supply
    (h : IsMilpFeasible capS capF p initS initF Dhat x nS nF) :
    ∑ i : I, Dhat i ≤ ∑ j : J, (capS * (nS j : ℝ) + capF * (nF j : ℝ)) :=
  h.toLpRelaxFeasible.sum_demand_le_supply

/-- Total demand is bounded by peak unit capacity times total parking spots when MILP-feasible. -/
theorem IsMilpFeasible.sum_demand_le_max_parking
    (h : IsMilpFeasible capS capF p initS initF Dhat x nS nF)
    (hS : 0 ≤ capS) (hF : 0 ≤ capF) :
    ∑ i : I, Dhat i ≤ max capS capF * ∑ j : J, (p j : ℝ) :=
  h.toLpRelaxFeasible.sum_demand_le_max_parking hS hF

end MilpNecessary

end FeasibilityNecessary

/-! ### 2. Global existence of MILP optimal placement -/

section MilpExistence

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma isCompact_milpFiber {I J : Type*} [Fintype I] [Fintype J]
    (capS capF : ℝ) (p initS initF : J → ℕ) (Dhat : I → ℝ) (nS nF : J → ℕ) :
    IsCompact { x : I → J → ℝ | IsMilpFeasible capS capF p initS initF Dhat x nS nF } := by
  by_cases hStation : (∀ j, nS j + nF j ≤ p j) ∧ (∀ j, initS j ≤ nS j ∧ initF j ≤ nF j)
  · let box : Set (I → J → ℝ) :=
      Set.pi Set.univ fun i ↦ Set.pi Set.univ fun _ ↦ Set.Icc 0 (max (Dhat i) 0)
    have hBox : IsCompact box :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hSub : { x : I → J → ℝ | IsMilpFeasible capS capF p initS initF Dhat x nS nF } ⊆ box := by
      intro x hx i _ j _
      refine ⟨hx.flow_nonneg i j, ?_⟩
      exact ((Finset.single_le_sum (fun j' _ ↦ hx.flow_nonneg i j')
        (Finset.mem_univ j)).trans_eq (hx.demand_eq i)).trans (le_max_left _ _)
    have hEq : { x : I → J → ℝ | IsMilpFeasible capS capF p initS initF Dhat x nS nF } =
        (⋂ (i : I) (j : J), { x : I → J → ℝ | 0 ≤ x i j }) ∩
        (⋂ j : J, { x : I → J → ℝ | ∑ i : I, x i j ≤ capS * (nS j : ℝ) + capF * (nF j : ℝ) }) ∩
        (⋂ i : I, { x : I → J → ℝ | ∑ j : J, x i j = Dhat i }) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, isMilpFeasible_iff]
      exact ⟨fun ⟨hx, _, hsup, _, hdem⟩ ↦ ⟨⟨hx, hsup⟩, hdem⟩,
        fun ⟨⟨hx, hsup⟩, hdem⟩ ↦ ⟨hx, hStation.1, hsup, hStation.2, hdem⟩⟩
    have hClosed :
        IsClosed { x : I → J → ℝ | IsMilpFeasible capS capF p initS initF Dhat x nS nF } := by
      rw [hEq]
      refine ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le continuous_const (continuous_apply_apply i j)).inter
        (isClosed_iInter fun j ↦ isClosed_le
          (continuous_finset_sum' Finset.univ fun i _ ↦ continuous_apply_apply i j)
          continuous_const)).inter (isClosed_iInter fun i ↦ isClosed_eq
          (continuous_finset_sum' Finset.univ fun j _ ↦ continuous_apply_apply i j)
          continuous_const)
    exact IsCompact.of_isClosed_subset hBox hClosed hSub
  · have hEmpty : { x : I → J → ℝ | IsMilpFeasible capS capF p initS initF Dhat x nS nF } = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, isMilpFeasible_iff]
      intro ⟨_, hp, _, hinit, _⟩
      exact hStation ⟨hp, hinit⟩
    rw [hEmpty]
    exact isCompact_empty

private lemma continuous_placementObjective_flow {I J : Type*} [Fintype I] [Fintype J]
    (α γ r : ℝ) (d : I → J → ℝ) (nS nF : J → ℝ) :
    Continuous fun x : I → J → ℝ ↦ placementObjective α γ r d x nS nF := by
  simp_rw [placementObjective_def, customerDissatisfaction_def]
  refine Continuous.add (continuous_const.mul (continuous_finset_sum' Finset.univ fun i _ ↦
    continuous_finset_sum' Finset.univ fun j _ ↦
      (continuous_apply_apply i j).mul continuous_const)) continuous_const

/-- Whenever at least one MILP-feasible placement exists, the charging station placement MILP
attains a global minimum `(xStar, nSStar, nFStar)`. -/
theorem exists_isMilpOptimal_of_feasible {I J : Type*} [Fintype I] [Fintype J]
    {α γ r capS capF : ℝ} {d : I → J → ℝ} {p initS initF : J → ℕ} {Dhat : I → ℝ}
    (hFeas : ∃ (x : I → J → ℝ) (nS nF : J → ℕ),
      IsMilpFeasible capS capF p initS initF Dhat x nS nF) :
    ∃ (xStar : I → J → ℝ) (nSStar nFStar : J → ℕ),
      IsMilpOptimal α γ r capS capF d p initS initF Dhat xStar nSStar nFStar := by
  classical
  let B : Set (J → ℕ) := Set.pi Set.univ fun j ↦ Set.Iic (p j)
  have hB : B.Finite := Set.Finite.pi fun j ↦ Set.finite_Iic (p j)
  let S : Set ((J → ℕ) × (J → ℕ)) :=
    { q | ∃ x : I → J → ℝ, IsMilpFeasible capS capF p initS initF Dhat x q.1 q.2 }
  have hS_sub : S ⊆ B ×ˢ B := by
    rintro ⟨nS, nF⟩ ⟨x, hx⟩
    exact ⟨fun j _ ↦ Nat.le_of_add_right_le (hx.parking_le j),
      fun j _ ↦ Nat.le_of_add_left_le (hx.parking_le j)⟩
  have hS_fin : S.Finite := (hB.prod hB).subset hS_sub
  let F : Finset ((J → ℕ) × (J → ℕ)) := hS_fin.toFinset
  obtain ⟨x₀, nS₀, nF₀, hx₀⟩ := hFeas
  have hq₀ : (nS₀, nF₀) ∈ F := hS_fin.mem_toFinset.mpr ⟨x₀, hx₀⟩
  let obj : (J → ℕ) × (J → ℕ) → (I → J → ℝ) → ℝ := fun q x ↦
    placementObjective α γ r d x (fun j ↦ (q.1 j : ℝ)) (fun j ↦ (q.2 j : ℝ))
  have hFiber : ∀ q : F, ∃ x : I → J → ℝ,
      IsMilpFeasible capS capF p initS initF Dhat x q.1.1 q.1.2 ∧
      ∀ x' : I → J → ℝ, IsMilpFeasible capS capF p initS initF Dhat x' q.1.1 q.1.2 →
        obj q.1 x ≤ obj q.1 x' := fun q ↦
    (isCompact_milpFiber capS capF p initS initF Dhat q.1.1 q.1.2).exists_isMinOn
      (hS_fin.mem_toFinset.mp q.2)
      (continuous_placementObjective_flow α γ r d _ _).continuousOn
  let xFib : F → I → J → ℝ := fun q ↦ (hFiber q).choose
  have hxFib_feas : ∀ q : F, IsMilpFeasible capS capF p initS initF Dhat (xFib q) q.1.1 q.1.2 :=
    fun q ↦ (hFiber q).choose_spec.1
  have hxFib_min : ∀ q : F, ∀ x',
      IsMilpFeasible capS capF p initS initF Dhat x' q.1.1 q.1.2 →
      obj q.1 (xFib q) ≤ obj q.1 x' :=
    fun q x' hx' ↦ (hFiber q).choose_spec.2 x' hx'
  obtain ⟨qStar, _, hqMin⟩ := Finset.univ.exists_min_image (fun q : F ↦ obj q.1 (xFib q))
    ⟨⟨(nS₀, nF₀), hq₀⟩, Finset.mem_univ _⟩
  refine ⟨xFib qStar, qStar.1.1, qStar.1.2, IsMilpOptimal.mk (hxFib_feas qStar) ?_⟩
  intro x' nS' nF' hx'
  let q' : F := ⟨(nS', nF'), hS_fin.mem_toFinset.mpr ⟨x', hx'⟩⟩
  exact (hqMin q' (Finset.mem_univ q')).trans (hxFib_min q' x' hx')

end MilpExistence

/-! ### 3. LP relaxation lower bound and $\varepsilon$-near-optimality certificates -/

section OptimalityCertificates

variable {I J : Type*} [Fintype I] [Fintype J]
variable {α γ r capS capF : ℝ} {d : I → J → ℝ} {p initS initF : J → ℕ} {Dhat : I → ℝ}

/-- Any lower bound `L` on all LP-relaxation-feasible placements bounds every MILP-feasible
objective value from below, as well as `milpOptVal` whenever the MILP is feasible. -/
theorem lpLowerBound_le_milp {L : ℝ}
    (hLower : ∀ (x : I → J → ℝ) (nS nF : J → ℝ),
      IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF →
      L ≤ placementObjective α γ r d x nS nF) :
    (∀ (x : I → J → ℝ) (nS nF : J → ℕ),
      IsMilpFeasible capS capF p initS initF Dhat x nS nF →
      L ≤ placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ))) ∧
    ((∃ (x : I → J → ℝ) (nS nF : J → ℕ),
      IsMilpFeasible capS capF p initS initF Dhat x nS nF) →
      L ≤ milpOptVal α γ r capS capF d p initS initF Dhat) := by
  refine ⟨fun x nS nF hFeas ↦
    hLower x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) hFeas.toLpRelaxFeasible, ?_⟩
  rintro ⟨x, nS, nF, hFeas⟩
  rw [milpOptVal_def]
  refine le_csInf ⟨_, x, nS, nF, hFeas, rfl⟩ ?_
  rintro _ ⟨x', nS', nF', hFeas', rfl⟩
  exact hLower x' (fun j ↦ (nS' j : ℝ)) (fun j ↦ (nF' j : ℝ)) hFeas'.toLpRelaxFeasible

/-- Multiplicative `(1 + ε)`-optimality and additive `ε * L` gap certificate for a MILP-feasible
placement within `(1 + ε) * L` of a nonnegative LP relaxation lower bound `L`. -/
theorem milp_eps_optimal_of_lp_bound {L ε : ℝ} {x : I → J → ℝ} {nS nF : J → ℕ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hLower : ∀ (x' : I → J → ℝ) (nS' nF' : J → ℝ),
      IsLpRelaxFeasible capS capF p initS initF Dhat x' nS' nF' →
      L ≤ placementObjective α γ r d x' nS' nF')
    (hFeas : IsMilpFeasible capS capF p initS initF Dhat x nS nF)
    (hGap : placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) ≤
      (1 + ε) * L) :
    (∀ (x' : I → J → ℝ) (nS' nF' : J → ℕ),
      IsMilpFeasible capS capF p initS initF Dhat x' nS' nF' →
      placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) ≤
        (1 + ε) * placementObjective α γ r d x' (fun j ↦ (nS' j : ℝ)) (fun j ↦ (nF' j : ℝ))) ∧
    placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) -
      milpOptVal α γ r capS capF d p initS initF Dhat ≤ ε * L := by
  have hCert := lpLowerBound_le_milp (α := α) (γ := γ) (r := r) (d := d) hLower
  refine ⟨fun x' nS' nF' hFeas' ↦ ?_, ?_⟩
  · exact hGap.trans (mul_le_mul le_rfl (hCert.1 x' nS' nF' hFeas') hL (by linarith))
  · have hMilp : L ≤ milpOptVal α γ r capS capF d p initS initF Dhat :=
      hCert.2 ⟨x, nS, nF, hFeas⟩
    linarith

/-- Specialization of `milp_eps_optimal_of_lp_bound` to the benchmark relative gap tolerance
`gapToleranceParam` (`0.01% = 1 / 10000`). -/
theorem milp_pointZeroOnePercent_optimal {L : ℝ} {x : I → J → ℝ} {nS nF : J → ℕ}
    (hL : 0 ≤ L)
    (hLower : ∀ (x' : I → J → ℝ) (nS' nF' : J → ℝ),
      IsLpRelaxFeasible capS capF p initS initF Dhat x' nS' nF' →
      L ≤ placementObjective α γ r d x' nS' nF')
    (hFeas : IsMilpFeasible capS capF p initS initF Dhat x nS nF)
    (hGap : placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) ≤
      (1 + gapToleranceParam) * L) :
    (∀ (x' : I → J → ℝ) (nS' nF' : J → ℕ),
      IsMilpFeasible capS capF p initS initF Dhat x' nS' nF' →
      placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) ≤
        (1 + gapToleranceParam) *
          placementObjective α γ r d x' (fun j ↦ (nS' j : ℝ)) (fun j ↦ (nF' j : ℝ))) ∧
    placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) -
      milpOptVal α γ r capS capF d p initS initF Dhat ≤ gapToleranceParam * L :=
  milp_eps_optimal_of_lp_bound hL paperParams_pos.2.2.2.2.2.2.2.1.le hLower hFeas hGap

end OptimalityCertificates

/-! ### 4. Inequality-form LP bridge and strong duality -/

section InequalityLpBridge

section Defs

variable {I J : Type*}

/-- Packs demand-supply flows `x` and relaxed charger vectors `(nS, nF)` into a single column
vector indexed by `(I × J) ⊕ (J ⊕ J)`. -/
def placementLpPrimalVec (x : I → J → ℝ) (nS nF : J → ℝ) :
    (I × J) ⊕ (J ⊕ J) → ℝ
  | .inl (i, j) => x i j
  | .inr (.inl j) => nS j
  | .inr (.inr j) => nF j

/-- Definitional unfolding of `placementLpPrimalVec`. -/
theorem placementLpPrimalVec_def (x : I → J → ℝ) (nS nF : J → ℝ) :
    placementLpPrimalVec x nS nF = fun col ↦ match col with
      | .inl (i, j) => x i j
      | .inr (.inl j) => nS j
      | .inr (.inr j) => nF j := rfl

@[simp, grind =] theorem placementLpPrimalVec_inl (x : I → J → ℝ) (nS nF : J → ℝ) (p : I × J) :
    placementLpPrimalVec x nS nF (.inl p) = x p.1 p.2 := rfl

@[simp, grind =] theorem placementLpPrimalVec_inr_inl
    (x : I → J → ℝ) (nS nF : J → ℝ) (j : J) :
    placementLpPrimalVec x nS nF (.inr (.inl j)) = nS j := rfl

@[simp, grind =] theorem placementLpPrimalVec_inr_inr
    (x : I → J → ℝ) (nS nF : J → ℝ) (j : J) :
    placementLpPrimalVec x nS nF (.inr (.inr j)) = nF j := rfl

/-- Unpacks an inequality-form LP primal vector over `(I × J) ⊕ (J ⊕ J)` into `(x, nS, nF)`. -/
def placementLpSplitVec (z : (I × J) ⊕ (J ⊕ J) → ℝ) :
    (I → J → ℝ) × (J → ℝ) × (J → ℝ) :=
  (fun i j ↦ z (.inl (i, j)), fun j ↦ z (.inr (.inl j)), fun j ↦ z (.inr (.inr j)))

/-- Definitional unfolding of `placementLpSplitVec`. -/
theorem placementLpSplitVec_def (z : (I × J) ⊕ (J ⊕ J) → ℝ) :
    placementLpSplitVec z =
      (fun i j ↦ z (.inl (i, j)), fun j ↦ z (.inr (.inl j)), fun j ↦ z (.inr (.inr j))) := rfl

@[simp, grind =] theorem placementLpSplitVec_placementLpPrimalVec
    (x : I → J → ℝ) (nS nF : J → ℝ) :
    placementLpSplitVec (placementLpPrimalVec x nS nF) = (x, nS, nF) := rfl

@[simp, grind =] theorem placementLpPrimalVec_placementLpSplitVec
    (z : (I × J) ⊕ (J ⊕ J) → ℝ) :
    placementLpPrimalVec (placementLpSplitVec z).1 (placementLpSplitVec z).2.1
      (placementLpSplitVec z).2.2 = z := by
  ext col
  rcases col with ⟨i, j⟩ | j | j <;> rfl

/-- Linear objective cost vector `c` for the inequality-form LP relaxation. -/
def placementLpCost (α γ r : ℝ) (d : I → J → ℝ) : (I × J) ⊕ (J ⊕ J) → ℝ
  | .inl (i, j) => α * d i j
  | .inr (.inl _) => γ
  | .inr (.inr _) => γ * r

/-- Definitional unfolding of `placementLpCost`. -/
theorem placementLpCost_def (α γ r : ℝ) (d : I → J → ℝ) :
    placementLpCost α γ r d = fun col ↦ match col with
      | .inl (i, j) => α * d i j
      | .inr (.inl _) => γ
      | .inr (.inr _) => γ * r := rfl

@[simp, grind =] theorem placementLpCost_inl (α γ r : ℝ) (d : I → J → ℝ) (p : I × J) :
    placementLpCost α γ r d (.inl p) = α * d p.1 p.2 := rfl

@[simp, grind =] theorem placementLpCost_inr_inl (α γ r : ℝ) (d : I → J → ℝ) (j : J) :
    placementLpCost α γ r d (.inr (.inl j)) = γ := rfl

@[simp, grind =] theorem placementLpCost_inr_inr (α γ r : ℝ) (d : I → J → ℝ) (j : J) :
    placementLpCost α γ r d (.inr (.inr j)) = γ * r := rfl

/-- Inequality-form constraint matrix `A` (for `b ≤ A *ᵥ z`) representing demand satisfaction
(`I ⊕ I`), parking capacity (`J`), site supply capacity (`J`), and baseline charger lower bounds
(`J ⊕ J`). -/
noncomputable def placementLpMatrix (capS capF : ℝ) :
    Matrix ((I ⊕ I) ⊕ (J ⊕ (J ⊕ (J ⊕ J)))) ((I × J) ⊕ (J ⊕ J)) ℝ :=
  let _ := Classical.decEq I
  let _ := Classical.decEq J
  Matrix.of fun row col ↦ match row, col with
    | .inl (.inl i), .inl (i', _) => if i' = i then 1 else 0
    | .inl (.inl _), .inr _ => 0
    | .inl (.inr i), .inl (i', _) => if i' = i then -1 else 0
    | .inl (.inr _), .inr _ => 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl j), .inr (.inl j') => if j' = j then -1 else 0
    | .inr (.inl j), .inr (.inr j') => if j' = j then -1 else 0
    | .inr (.inr (.inl j)), .inl (_, j') => if j' = j then -1 else 0
    | .inr (.inr (.inl j)), .inr (.inl j') => if j' = j then capS else 0
    | .inr (.inr (.inl j)), .inr (.inr j') => if j' = j then capF else 0
    | .inr (.inr (.inr (.inl _))), .inl _ => 0
    | .inr (.inr (.inr (.inl j))), .inr (.inl j') => if j' = j then 1 else 0
    | .inr (.inr (.inr (.inl _))), .inr (.inr _) => 0
    | .inr (.inr (.inr (.inr _))), .inl _ => 0
    | .inr (.inr (.inr (.inr _))), .inr (.inl _) => 0
    | .inr (.inr (.inr (.inr j))), .inr (.inr j') => if j' = j then 1 else 0

/-- Definitional unfolding of `placementLpMatrix`. -/
theorem placementLpMatrix_def (capS capF : ℝ) :
    placementLpMatrix (I := I) (J := J) capS capF =
      let _ := Classical.decEq I
      let _ := Classical.decEq J
      Matrix.of fun row col ↦ match row, col with
        | .inl (.inl i), .inl (i', _) => if i' = i then 1 else 0
        | .inl (.inl _), .inr _ => 0
        | .inl (.inr i), .inl (i', _) => if i' = i then -1 else 0
        | .inl (.inr _), .inr _ => 0
        | .inr (.inl _), .inl _ => 0
        | .inr (.inl j), .inr (.inl j') => if j' = j then -1 else 0
        | .inr (.inl j), .inr (.inr j') => if j' = j then -1 else 0
        | .inr (.inr (.inl j)), .inl (_, j') => if j' = j then -1 else 0
        | .inr (.inr (.inl j)), .inr (.inl j') => if j' = j then capS else 0
        | .inr (.inr (.inl j)), .inr (.inr j') => if j' = j then capF else 0
        | .inr (.inr (.inr (.inl _))), .inl _ => 0
        | .inr (.inr (.inr (.inl j))), .inr (.inl j') => if j' = j then 1 else 0
        | .inr (.inr (.inr (.inl _))), .inr (.inr _) => 0
        | .inr (.inr (.inr (.inr _))), .inl _ => 0
        | .inr (.inr (.inr (.inr _))), .inr (.inl _) => 0
        | .inr (.inr (.inr (.inr j))), .inr (.inr j') => if j' = j then 1 else 0 := rfl

/-- Right-hand side vector `b` (for `b ≤ A *ᵥ z`) of the inequality-form LP relaxation. -/
def placementLpRhs (p initS initF : J → ℕ) (Dhat : I → ℝ) :
    ((I ⊕ I) ⊕ (J ⊕ (J ⊕ (J ⊕ J)))) → ℝ
  | .inl (.inl i) => Dhat i
  | .inl (.inr i) => -Dhat i
  | .inr (.inl j) => -(p j : ℝ)
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl j))) => (initS j : ℝ)
  | .inr (.inr (.inr (.inr j))) => (initF j : ℝ)

/-- Definitional unfolding of `placementLpRhs`. -/
theorem placementLpRhs_def (p initS initF : J → ℕ) (Dhat : I → ℝ) :
    placementLpRhs p initS initF Dhat = fun row ↦ match row with
      | .inl (.inl i) => Dhat i
      | .inl (.inr i) => -Dhat i
      | .inr (.inl j) => -(p j : ℝ)
      | .inr (.inr (.inl _)) => 0
      | .inr (.inr (.inr (.inl j))) => (initS j : ℝ)
      | .inr (.inr (.inr (.inr j))) => (initF j : ℝ) := rfl

end Defs

section EquivalenceAndDuality

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Exact objective equivalence between `placementLpCost ⬝ᵥ placementLpPrimalVec x nS nF` and
`placementObjective α γ r d x nS nF`. -/
theorem placementLpCost_dotProduct_eq
    (α γ r : ℝ) (d : I → J → ℝ) (x : I → J → ℝ) (nS nF : J → ℝ) :
    placementLpCost α γ r d ⬝ᵥ placementLpPrimalVec x nS nF =
      placementObjective α γ r d x nS nF := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [placementLpCost_inl, placementLpPrimalVec_inl, placementLpCost_inr_inl,
    placementLpPrimalVec_inr_inl, placementLpCost_inr_inr, placementLpPrimalVec_inr_inr]
  rw [placementObjective_def, customerDissatisfaction_def, infrastructureCost_def]
  have h1 : ∑ i : I, ∑ j : J, (α * d i j) * x i j = α * ∑ i : I, ∑ j : J, x i j * d i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ j : J, γ * nS j) + ∑ j : J, (γ * r) * nF j = γ * ∑ j : J, (nS j + r * nF j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma placementLpMatrix_mulVec_eval (capS capF : ℝ) (x : I → J → ℝ) (nS nF : J → ℝ) :
    let A := placementLpMatrix (I := I) (J := J) capS capF
    let z := placementLpPrimalVec x nS nF
    (∀ i, (A *ᵥ z) (.inl (.inl i)) = ∑ j : J, x i j) ∧
    (∀ i, (A *ᵥ z) (.inl (.inr i)) = - ∑ j : J, x i j) ∧
    (∀ j, (A *ᵥ z) (.inr (.inl j)) = - nS j + - nF j) ∧
    (∀ j, (A *ᵥ z) (.inr (.inr (.inl j))) =
      (- ∑ i : I, x i j) + (capS * nS j + capF * nF j)) ∧
    (∀ j, (A *ᵥ z) (.inr (.inr (.inr (.inl j)))) = nS j) ∧
    (∀ j, (A *ᵥ z) (.inr (.inr (.inr (.inr j)))) = nF j) := by
  classical
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    simp [placementLpMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Finset.sum_ite_eq']

/-- Exact equivalence between continuous LP-relaxation feasibility and `IsIneqPrimalFeasible`
for `(placementLpMatrix capS capF, placementLpRhs p initS initF Dhat)`. -/
theorem isLpRelaxFeasible_iff_isIneqPrimalFeasible
    (capS capF : ℝ) (p initS initF : J → ℕ) (Dhat : I → ℝ)
    (x : I → J → ℝ) (nS nF : J → ℝ) :
    IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF ↔
      LinearProgramming.IsIneqPrimalFeasible (placementLpMatrix capS capF)
        (placementLpRhs p initS initF Dhat) (placementLpPrimalVec x nS nF) := by
  have hMul := placementLpMatrix_mulVec_eval (I := I) (J := J) capS capF x nS nF
  dsimp only at hMul
  obtain ⟨hD1, hD2, hP, hS, hIS, hIF⟩ := hMul
  rw [isLpRelaxFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff]
  have hRow : (∀ r : (I ⊕ I) ⊕ (J ⊕ (J ⊕ (J ⊕ J))),
      placementLpRhs p initS initF Dhat r ≤
        (placementLpMatrix capS capF *ᵥ placementLpPrimalVec x nS nF) r) ↔
      ((∀ i, ∑ j : J, x i j = Dhat i) ∧
       (∀ j, nS j + nF j ≤ (p j : ℝ)) ∧
       (∀ j, ∑ i : I, x i j ≤ capS * nS j + capF * nF j) ∧
       (∀ j, (initS j : ℝ) ≤ nS j ∧ (initF j : ℝ) ≤ nF j)) := by
    simp only [Sum.forall, placementLpRhs, hD1, hD2, hP, hS, hIS, hIF]
    constructor
    · rintro ⟨⟨hd1, hd2⟩, hp, hsup, his, hif⟩
      exact ⟨fun i ↦ le_antisymm (by linarith [hd2 i]) (hd1 i),
        fun j ↦ by linarith [hp j], fun j ↦ by linarith [hsup j], fun j ↦ ⟨his j, hif j⟩⟩
    · rintro ⟨hd, hp, hsup, hinit⟩
      exact ⟨⟨fun i ↦ (hd i).ge, fun i ↦ by linarith [hd i]⟩,
        fun j ↦ by linarith [hp j], fun j ↦ by linarith [hsup j],
        fun j ↦ (hinit j).1, fun j ↦ (hinit j).2⟩
  have hCol : (∀ col : (I × J) ⊕ (J ⊕ J), 0 ≤ placementLpPrimalVec x nS nF col) ↔
      ((∀ i j, 0 ≤ x i j) ∧ (∀ j, 0 ≤ nS j) ∧ (∀ j, 0 ≤ nF j)) := by
    simp only [Sum.forall, Prod.forall, placementLpPrimalVec_inl, placementLpPrimalVec_inr_inl,
      placementLpPrimalVec_inr_inr]
  rw [hRow, hCol]
  tauto

/-- Equivalence between `IsIneqPrimalFeasible` of a column vector `z` and `IsLpRelaxFeasible`
of `placementLpSplitVec z`. -/
theorem isIneqPrimalFeasible_placementLp_iff
    (capS capF : ℝ) (p initS initF : J → ℕ) (Dhat : I → ℝ)
    (z : (I × J) ⊕ (J ⊕ J) → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (placementLpMatrix capS capF)
        (placementLpRhs p initS initF Dhat) z ↔
      IsLpRelaxFeasible capS capF p initS initF Dhat
        (placementLpSplitVec z).1 (placementLpSplitVec z).2.1 (placementLpSplitVec z).2.2 := by
  have h := isLpRelaxFeasible_iff_isIneqPrimalFeasible capS capF p initS initF Dhat
    (placementLpSplitVec z).1 (placementLpSplitVec z).2.1 (placementLpSplitVec z).2.2
  rw [placementLpPrimalVec_placementLpSplitVec] at h
  exact h.symm

/-- Weak duality bound: any inequality-form LP dual-feasible vector yields a lower bound on the
objective value of every MILP-feasible placement. -/
theorem placementLpDual_le_milp
    {α γ r capS capF : ℝ} {d : I → J → ℝ} {p initS initF : J → ℕ} {Dhat : I → ℝ}
    {x : I → J → ℝ} {nS nF : J → ℕ}
    {y : ((I ⊕ I) ⊕ (J ⊕ (J ⊕ (J ⊕ J)))) → ℝ}
    (hx : IsMilpFeasible capS capF p initS initF Dhat x nS nF)
    (hy : LinearProgramming.IsIneqDualFeasible
      (placementLpMatrix capS capF) (placementLpCost α γ r d) y) :
    placementLpRhs p initS initF Dhat ⬝ᵥ y ≤
      placementObjective α γ r d x (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ)) := by
  have hxP := (isLpRelaxFeasible_iff_isIneqPrimalFeasible capS capF p initS initF Dhat x
    (fun j ↦ (nS j : ℝ)) (fun j ↦ (nF j : ℝ))).mp hx.toLpRelaxFeasible
  simpa only [placementLpCost_dotProduct_eq] using LinearProgramming.ineq_weak_duality hxP hy

/-- Strong LP duality for the placement LP relaxation: whenever the LP relaxation is feasible,
both the primal LP relaxation and its inequality-form dual attain optimal solutions with zero
duality gap. -/
theorem exists_isLpRelaxOptimal_and_dual_of_feasible
    {α γ r capS capF : ℝ} {d : I → J → ℝ} {p initS initF : J → ℕ} {Dhat : I → ℝ}
    (hFeas : ∃ (x : I → J → ℝ) (nS nF : J → ℝ),
      IsLpRelaxFeasible capS capF p initS initF Dhat x nS nF) :
    ∃ (xStar : I → J → ℝ) (nSStar nFStar : J → ℝ)
      (yStar : ((I ⊕ I) ⊕ (J ⊕ (J ⊕ (J ⊕ J)))) → ℝ),
      IsLpRelaxOptimal α γ r capS capF d p initS initF Dhat xStar nSStar nFStar ∧
      LinearProgramming.IsIneqDualOptimal (placementLpMatrix capS capF)
        (placementLpRhs p initS initF Dhat) (placementLpCost α γ r d) yStar ∧
      placementObjective α γ r d xStar nSStar nFStar =
        placementLpRhs p initS initF Dhat ⬝ᵥ yStar := by
  let A := placementLpMatrix (I := I) (J := J) capS capF
  let b := placementLpRhs p initS initF Dhat
  let c := placementLpCost α γ r d
  have hP : ∃ z, LinearProgramming.IsIneqPrimalFeasible A b z := by
    obtain ⟨x₀, nS₀, nF₀, hx₀⟩ := hFeas
    exact ⟨placementLpPrimalVec x₀ nS₀ nF₀,
      (isLpRelaxFeasible_iff_isIneqPrimalFeasible capS capF p initS initF Dhat x₀ nS₀ nF₀).mp hx₀⟩
  have hBdd : BddBelow ((c ⬝ᵥ ·) '' {z | LinearProgramming.IsIneqPrimalFeasible A b z}) := by
    obtain ⟨δ, hδ⟩ := lpRelaxObjSet_bddBelow (α := α) (γ := γ) (r := r) (capS := capS)
      (capF := capF) (d := d) (p := p) (initS := initS) (initF := initF) (Dhat := Dhat)
    refine ⟨δ, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzLp := (isIneqPrimalFeasible_placementLp_iff capS capF p initS initF Dhat z).mp hz
    have hObjEq : c ⬝ᵥ z = placementObjective α γ r d (placementLpSplitVec z).1
        (placementLpSplitVec z).2.1 (placementLpSplitVec z).2.2 := by
      simpa only [placementLpPrimalVec_placementLpSplitVec] using
        placementLpCost_dotProduct_eq α γ r d (placementLpSplitVec z).1
          (placementLpSplitVec z).2.1 (placementLpSplitVec z).2.2
    change δ ≤ c ⬝ᵥ z
    rw [hObjEq]
    exact hδ ((mem_lpRelaxObjSet_iff α γ r capS capF d p initS initF Dhat _).mpr
      ⟨_, _, _, hzLp, rfl⟩)
  obtain ⟨zStar, yStar, hzStar, hyStar, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hP hBdd
  let s := placementLpSplitVec zStar
  have hsFeas : IsLpRelaxFeasible capS capF p initS initF Dhat s.1 s.2.1 s.2.2 :=
    (isIneqPrimalFeasible_placementLp_iff capS capF p initS initF Dhat zStar).mp
      hzStar.isIneqPrimalFeasible
  have hStarObj : placementObjective α γ r d s.1 s.2.1 s.2.2 = c ⬝ᵥ zStar := by
    simpa only [s, placementLpPrimalVec_placementLpSplitVec] using
      (placementLpCost_dotProduct_eq α γ r d s.1 s.2.1 s.2.2).symm
  refine ⟨s.1, s.2.1, s.2.2, yStar, IsLpRelaxOptimal.mk hsFeas fun x' nS' nF' hx' ↦ ?_,
    hyStar, hStarObj.trans hEq⟩
  have hx'P := (isLpRelaxFeasible_iff_isIneqPrimalFeasible capS capF p initS initF Dhat
    x' nS' nF').mp hx'
  rw [hStarObj, ← placementLpCost_dotProduct_eq α γ r d x' nS' nF']
  exact hzStar.le_dotProduct hx'P

end EquivalenceAndDuality

end InequalityLpBridge

/-! ### 5. Bipartite network flow formulation and benchmark witness -/

section BipartiteFlow

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Bipartite assignment network flow predicate for demand vector `Dhat`, site supply capacities
`S`, and edge flows `x : I → J → ℝ` (nonnegativity, site supply capacities, demand-to-sink
conservation, and global flow conservation). -/
def IsBipartiteAssignmentFlow (S : J → ℝ) (Dhat : I → ℝ) (x : I → J → ℝ) : Prop :=
  (∀ j, ∑ i : I, x i j ≤ S j) ∧ (∀ i, ∑ j : J, x i j = Dhat i) ∧
  (∀ i j, 0 ≤ x i j) ∧ (∑ j : J, ∑ i : I, x i j = ∑ i : I, Dhat i)

/-- Definitional unfolding of `IsBipartiteAssignmentFlow`. -/
theorem isBipartiteAssignmentFlow_def (S : J → ℝ) (Dhat : I → ℝ) (x : I → J → ℝ) :
    IsBipartiteAssignmentFlow S Dhat x = ((∀ j, ∑ i : I, x i j ≤ S j) ∧
      (∀ i, ∑ j : J, x i j = Dhat i) ∧ (∀ i j, 0 ≤ x i j) ∧
      (∑ j : J, ∑ i : I, x i j = ∑ i : I, Dhat i)) := rfl

/-- Simplification characterization of `IsBipartiteAssignmentFlow`. -/
@[simp, grind =] theorem isBipartiteAssignmentFlow_iff
    (S : J → ℝ) (Dhat : I → ℝ) (x : I → J → ℝ) :
    IsBipartiteAssignmentFlow S Dhat x ↔ (∀ j, ∑ i : I, x i j ≤ S j) ∧
      (∀ i, ∑ j : J, x i j = Dhat i) ∧ (∀ i j, 0 ≤ x i j) ∧
      (∑ j : J, ∑ i : I, x i j = ∑ i : I, Dhat i) := Iff.rfl

section FlowProjections

variable {S : J → ℝ} {Dhat : I → ℝ} {x : I → J → ℝ}

/-- Constructor for `IsBipartiteAssignmentFlow` from supply capacity, demand conservation, and
nonnegativity (automatically deriving global flow conservation). -/
theorem IsBipartiteAssignmentFlow.mk
    (hsup : ∀ j, ∑ i : I, x i j ≤ S j) (hdem : ∀ i, ∑ j : J, x i j = Dhat i)
    (hx : ∀ i j, 0 ≤ x i j) : IsBipartiteAssignmentFlow S Dhat x :=
  ⟨hsup, hdem, hx, Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ hdem i)⟩

/-- Site supply capacity constraint in a bipartite assignment flow. -/
theorem IsBipartiteAssignmentFlow.supply_le
    (h : IsBipartiteAssignmentFlow S Dhat x) : ∀ j, ∑ i : I, x i j ≤ S j := h.1

/-- Demand conservation constraint at each demand point in a bipartite assignment flow. -/
theorem IsBipartiteAssignmentFlow.demand_eq
    (h : IsBipartiteAssignmentFlow S Dhat x) : ∀ i, ∑ j : J, x i j = Dhat i := h.2.1

/-- Nonnegativity of edge flows in a bipartite assignment flow. -/
theorem IsBipartiteAssignmentFlow.flow_nonneg
    (h : IsBipartiteAssignmentFlow S Dhat x) : ∀ i j, 0 ≤ x i j := h.2.2.1

/-- Global flow conservation: total flow leaving demand nodes equals total demand. -/
theorem IsBipartiteAssignmentFlow.totalFlow_eq
    (h : IsBipartiteAssignmentFlow S Dhat x) :
    ∑ j : J, ∑ i : I, x i j = ∑ i : I, Dhat i := h.2.2.2

/-- Total demand is bounded above by total supply capacity in any bipartite assignment flow. -/
theorem IsBipartiteAssignmentFlow.totalFlow_le_totalSupply
    (h : IsBipartiteAssignmentFlow S Dhat x) :
    ∑ i : I, Dhat i ≤ ∑ j : J, S j :=
  h.totalFlow_eq ▸ Finset.sum_le_sum fun j _ ↦ h.supply_le j

end FlowProjections

/-- Exact equivalence between MILP feasibility of `(x, nS, nF)` and station parking / baseline
charger bounds paired with bipartite assignment flow feasibility. -/
theorem isMilpFeasible_iff_bipartiteFlow
    (capS capF : ℝ) (p initS initF : J → ℕ) (Dhat : I → ℝ)
    (x : I → J → ℝ) (nS nF : J → ℕ) :
    IsMilpFeasible capS capF p initS initF Dhat x nS nF ↔
      (∀ j, nS j + nF j ≤ p j) ∧ (∀ j, initS j ≤ nS j ∧ initF j ≤ nF j) ∧
      IsBipartiteAssignmentFlow (fun j ↦ capS * (nS j : ℝ) + capF * (nF j : ℝ)) Dhat x := by
  rw [isMilpFeasible_iff, isBipartiteAssignmentFlow_iff]
  refine ⟨fun ⟨hx, hp, hsup, hinit, hdem⟩ ↦
    ⟨hp, hinit, hsup, hdem, hx,
      Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ hdem i)⟩,
    fun ⟨hp, hinit, hsup, hdem, hx, _⟩ ↦ ⟨hx, hp, hsup, hinit, hdem⟩⟩

/-- Benchmark verification on `sampleNetwork`: existence of a global MILP optimum, LP primal–dual
strong duality attainment, and bipartite flow feasibility on the benchmark placement. -/
theorem sampleNetwork_placement_witness :
    (∃ (xStar : Fin 2 → Fin 2 → ℝ) (nSStar nFStar : Fin 2 → ℕ),
      IsMilpOptimal alphaParam gammaParam ratioParam capSlowParam capFastParam
        sampleNetwork.distMat sampleNetwork.parkingCap sampleNetwork.initSlow
        sampleNetwork.initFast sampleNetwork.predictedDemand xStar nSStar nFStar) ∧
    (∃ (xLp : Fin 2 → Fin 2 → ℝ) (nSLp nFLp : Fin 2 → ℝ)
      (yLp : ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)))) → ℝ),
      IsLpRelaxOptimal alphaParam gammaParam ratioParam capSlowParam capFastParam
        sampleNetwork.distMat sampleNetwork.parkingCap sampleNetwork.initSlow
        sampleNetwork.initFast sampleNetwork.predictedDemand xLp nSLp nFLp ∧
      LinearProgramming.IsIneqDualOptimal
        (placementLpMatrix capSlowParam capFastParam)
        (placementLpRhs sampleNetwork.parkingCap sampleNetwork.initSlow
          sampleNetwork.initFast sampleNetwork.predictedDemand)
        (placementLpCost alphaParam gammaParam ratioParam sampleNetwork.distMat) yLp ∧
      placementObjective alphaParam gammaParam ratioParam sampleNetwork.distMat xLp nSLp nFLp =
        placementLpRhs sampleNetwork.parkingCap sampleNetwork.initSlow
          sampleNetwork.initFast sampleNetwork.predictedDemand ⬝ᵥ yLp) ∧
    IsBipartiteAssignmentFlow
      (fun j ↦ capSlowParam * ((![1, 0] : Fin 2 → ℕ) j : ℝ) +
        capFastParam * ((![0, 1] : Fin 2 → ℕ) j : ℝ))
      sampleNetwork.predictedDemand
      (fun i j ↦ if i = j then sampleNetwork.predictedDemand i else 0) := by
  have hMilpFeas : IsMilpFeasible capSlowParam capFastParam sampleNetwork.parkingCap
      sampleNetwork.initSlow sampleNetwork.initFast sampleNetwork.predictedDemand
      (fun i j ↦ if i = j then sampleNetwork.predictedDemand i else 0) ![1, 0] ![0, 1] :=
    ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j
      · change (0 : ℝ) ≤ 150; norm_num
      · exact le_rfl
      · exact le_rfl
      · change (0 : ℝ) ≤ 350; norm_num,
     fun j ↦ by fin_cases j <;> decide,
     fun j ↦ by
      fin_cases j <;> simp only [Fin.sum_univ_two, Fin.ext_iff] <;> norm_num
      · change (150 : ℝ) ≤ 200; norm_num
      · change (350 : ℝ) ≤ 400; norm_num,
     fun j ↦ by fin_cases j <;> decide,
     fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two]⟩
  exact ⟨exists_isMilpOptimal_of_feasible ⟨_, _, _, hMilpFeas⟩,
    exists_isLpRelaxOptimal_and_dual_of_feasible ⟨_, _, _, hMilpFeas.toLpRelaxFeasible⟩,
    ((isMilpFeasible_iff_bipartiteFlow _ _ _ _ _ _ _ _ _).mp hMilpFeas).2.2⟩

end BipartiteFlow

end Papers.arxiv_2306_11069

end
