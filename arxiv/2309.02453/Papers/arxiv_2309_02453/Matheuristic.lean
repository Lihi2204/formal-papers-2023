module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadan Kulturel-Konak, Abdullah Konak,
   "Designing Facilities to Improve Flexibility: Zone-based Dynamic Facility Layout with
   Embedded Input/Output Points", arXiv:2309.02453, https://arxiv.org/abs/2309.02453. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02453.Model
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MIP-VNS Matheuristic for the Zone-based Dynamic Facility Layout Problem

Formalization of the two-phase Variable Neighborhood Search matheuristic (`MIP-VNS`) for `ZDFLP`,
including the reduced subproblem `ZDFLP(U)`, neighborhood structures `U₁`–`U₄`, the
`GenerateCandidate` optimality interface, bridge to `Optimization.MixedBinaryProgram`
fix-and-optimize trajectories, local optimality, finite-pattern descent bounds, and
computational-section witnesses plus exact-source discrepancy theorems for the Phase II search
pseudocode.

## Main declarations

- **Relaxable variables & `ZDFLP(U)`**: `RelaxableVar`, `AgreesOutside`, `ReducedFeasible`,
  `reducedFeasibleSet`, `IsGenerateCandidate`, `reducedFeasibleSet_nonempty`,
  `reducedFeasibleSet_mono`, `IsGenerateCandidate.cost_le`, `IsGenerateCandidate.mono_opt`,
  `IsGenerateCandidate.global_min_of_univ`.
- **`MixedBinaryProgram` bridge**: `ZDFLPBinaryIdx`, `toZDFLPBinaryVec`, `zdflpProgram`,
  `relaxableBinaryWindow`, `ReducedFeasible.isFixOptimizeSubproblemFeasible`,
  `IsGenerateCandidate.isFixOptimizeStep`, `isFixOptimizeTrajectory_of_generateCandidate`.
- **Neighborhood structures `U₁`–`U₄`**: `neighborhoodU1`, `neighborhoodU2`, `neighborhoodU3`,
  `neighborhoodU4`, `neighborhoodU1_subset_neighborhoodU2`,
  `neighborhoodU1_next_subset_neighborhoodU2`, `neighborhoodU1_union_subset_neighborhoodU3`,
  `prec_mutual_not_mem_neighborhoodU4`.
- **Algorithm 2 `MIP-VNS` & repaired invariants**: `nextNeighborhood`, `literalNextNeighborhood`,
  `VNSState`, `IsValidVNSState`, `innerUpdate`, `outerEndUpdate`, `literalInnerUpdate`,
  `literalOuterEndUpdate`, `IsMVNSStep`, `IsMVNSTrajectory`, `innerUpdate_preserves`,
  `outerEndUpdate_preserves`, `IsMVNSTrajectory.antitone_best_cost`,
  `IsGenerateCandidate.isMinOn_self_of_le`, `locallyOptimal_all_neighborhoods_of_no_improve`,
  `FullBinaryPattern`, `strict_improvement_chain_card_le`.
- **Section 4/5 witnesses & discrepancy counterexamples**: `suboptimalWitnessSol`,
  `suboptimalWitness_isFeasibleExactArea`, `witness_improves_suboptimal_in_U1`,
  `literalNextNeighborhood_orbit_mem`, `literalNextNeighborhood_never_visits_two_or_four`,
  `literalInnerUpdate_best_unchanged`, `exists_literal_best_suboptimal`,
  `zoneRelayoutCost_zone_period_le_four_mul`, `zoneRelayoutCost_le_four_sum`,
  `partialZoneFixing_spine_separation`.

## Source correspondence

Corresponds to Sections 4 (`Solution Methodology`) and 5 (`Computational Experiments`) of
`27_Kulturel-Konak.tex`:
- `GenerateCandidate` and Problem `ZDFLP(U)`: `RelaxableVar`, `AgreesOutside`, `ReducedFeasible`,
  `IsGenerateCandidate`.
- Neighborhood structures `U₁`–`U₄`: `neighborhoodU1`, `neighborhoodU2`, `neighborhoodU3`,
  `neighborhoodU4`.
- Phase II `MIP-VNS` algorithm: `VNSState`, `nextNeighborhood`, `innerUpdate`, `outerEndUpdate`,
  `IsMVNSTrajectory`.
- Benchmark zone-relayout upper bound remark (`B_{kt}` at most `4 * B_{kt}` per zone and
  transition period) and spine-layout partial zone-precedence fixing:
  `zoneRelayoutCost_zone_period_le_four_mul`, `zoneRelayoutCost_le_four_sum`,
  `partialZoneFixing_spine_separation`.

## Formalization Notes

- In Phase II `MIP-VNS` pseudocode, the neighborhood index update `K ← mod(K + 1, 4) + 1` leaves
  `K` trapped in `{1, 3}` when starting from `K = 1` (`literalNextNeighborhood_orbit_mem`,
  `literalNextNeighborhood_never_visits_two_or_four`), never visiting `U₂` or `U₄`; the cyclic
  transition `(K % 4) + 1` (`nextNeighborhood`) visits `1 → 2 → 3 → 4 → 1`.
- In Phase II `MIP-VNS` pseudocode, the best-found branch checks `TC(S_U) < TC(S*)` and assigns
  `S ← S_U` instead of `S* ← S_U`, so `S*` never updates from the initial Phase I solution
  (`literalInnerUpdate_best_unchanged`, `exists_literal_best_suboptimal`).
-/

@[expose] public section

namespace Papers.arxiv_2309_02453

/-! ### 1. Relaxable variables and reduced subproblem ZDFLP(U) -/

section SubproblemZDFLPU

/-- Index type for the relaxable decision variables of `ZDFLP(U)`: department precedences
`z_{ijt}^r`, department-to-zone assignments `b_{ikt}`, and department half-side lengths
`l_{it}^r`. -/
inductive RelaxableVar (T K D : ℕ) : Type
  | prec (i j : Fin D) (t : Fin T) (r : Axis)
  | zone (i : Fin D) (k : Fin K) (t : Fin T)
  | halfLen (i : Fin D) (t : Fin T) (r : Axis)
  deriving DecidableEq

variable {T K D Δ : ℕ}

/-- Agreement outside `U`: `sol` fixes every `z_{ijt}^r`, `b_{ikt}`, and `l_{it}^r` not in `U` to
its value in incumbent `inc`. -/
def AgreesOutside (U : Set (RelaxableVar T K D)) (inc sol : ZDFLPSolution T K D) : Prop :=
  (∀ i j : Fin D, ∀ t : Fin T, ∀ r : Axis,
    RelaxableVar.prec i j t r ∉ U → sol.deptPrec t i j r = inc.deptPrec t i j r) ∧
  (∀ i : Fin D, ∀ k : Fin K, ∀ t : Fin T,
    RelaxableVar.zone i k t ∉ U → sol.deptZone t i k = inc.deptZone t i k) ∧
  (∀ i : Fin D, ∀ t : Fin T, ∀ r : Axis,
    RelaxableVar.halfLen i t r ∉ U → sol.halfLen t i r = inc.halfLen t i r)

lemma agreesOutside_def (U : Set (RelaxableVar T K D)) (inc sol : ZDFLPSolution T K D) :
    AgreesOutside U inc sol =
      ((∀ i j : Fin D, ∀ t : Fin T, ∀ r : Axis,
          RelaxableVar.prec i j t r ∉ U → sol.deptPrec t i j r = inc.deptPrec t i j r) ∧
        (∀ i : Fin D, ∀ k : Fin K, ∀ t : Fin T,
          RelaxableVar.zone i k t ∉ U → sol.deptZone t i k = inc.deptZone t i k) ∧
        (∀ i : Fin D, ∀ t : Fin T, ∀ r : Axis,
          RelaxableVar.halfLen i t r ∉ U → sol.halfLen t i r = inc.halfLen t i r)) := rfl

@[simp, grind =]
lemma agreesOutside_iff {U : Set (RelaxableVar T K D)} {inc sol : ZDFLPSolution T K D} :
    AgreesOutside U inc sol ↔
      (∀ i j : Fin D, ∀ t : Fin T, ∀ r : Axis,
        RelaxableVar.prec i j t r ∉ U → sol.deptPrec t i j r = inc.deptPrec t i j r) ∧
      (∀ i : Fin D, ∀ k : Fin K, ∀ t : Fin T,
        RelaxableVar.zone i k t ∉ U → sol.deptZone t i k = inc.deptZone t i k) ∧
      (∀ i : Fin D, ∀ t : Fin T, ∀ r : Axis,
        RelaxableVar.halfLen i t r ∉ U → sol.halfLen t i r = inc.halfLen t i r) := Iff.rfl

/-- Every incumbent agrees with itself outside any relaxable set `U`. -/
theorem AgreesOutside.self (U : Set (RelaxableVar T K D)) (inc : ZDFLPSolution T K D) :
    AgreesOutside U inc inc :=
  ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- Agreement outside `U` is symmetric in `inc` and `sol`. -/
theorem AgreesOutside.symm {U : Set (RelaxableVar T K D)} {inc sol : ZDFLPSolution T K D}
    (h : AgreesOutside U inc sol) : AgreesOutside U sol inc :=
  ⟨fun i j t r hn ↦ (h.1 i j t r hn).symm,
   fun i k t hn ↦ (h.2.1 i k t hn).symm,
   fun i t r hn ↦ (h.2.2 i t r hn).symm⟩

/-- Agreement outside `U` is transitive. -/
theorem AgreesOutside.trans {U : Set (RelaxableVar T K D)} {s₁ s₂ s₃ : ZDFLPSolution T K D}
    (h₁ : AgreesOutside U s₁ s₂) (h₂ : AgreesOutside U s₂ s₃) : AgreesOutside U s₁ s₃ :=
  ⟨fun i j t r hn ↦ (h₂.1 i j t r hn).trans (h₁.1 i j t r hn),
   fun i k t hn ↦ (h₂.2.1 i k t hn).trans (h₁.2.1 i k t hn),
   fun i t r hn ↦ (h₂.2.2 i t r hn).trans (h₁.2.2 i t r hn)⟩

/-- Enlarging the free set `U₁ ⊆ U₂` relaxes the agreement restriction. -/
theorem AgreesOutside.mono {U₁ U₂ : Set (RelaxableVar T K D)} (hSub : U₁ ⊆ U₂)
    {inc sol : ZDFLPSolution T K D} (h : AgreesOutside U₁ inc sol) :
    AgreesOutside U₂ inc sol :=
  ⟨fun i j t r hn ↦ h.1 i j t r fun hm ↦ hn (hSub hm),
   fun i k t hn ↦ h.2.1 i k t fun hm ↦ hn (hSub hm),
   fun i t r hn ↦ h.2.2 i t r fun hm ↦ hn (hSub hm)⟩

/-- When `U = Set.univ`, `AgreesOutside Set.univ inc sol` holds unconditionally. -/
theorem agreesOutside_univ (inc sol : ZDFLPSolution T K D) :
    AgreesOutside Set.univ inc sol ↔ True := by
  simp [agreesOutside_iff]

/-- Feasibility for the reduced subproblem `ZDFLP(U)` around incumbent `inc`. -/
def ReducedFeasible (inst : ZDFLPInstance T K D Δ) (U : Set (RelaxableVar T K D))
    (inc sol : ZDFLPSolution T K D) : Prop :=
  IsFeasible inst sol ∧ AgreesOutside U inc sol

lemma reducedFeasible_def (inst : ZDFLPInstance T K D Δ) (U : Set (RelaxableVar T K D))
    (inc sol : ZDFLPSolution T K D) :
    ReducedFeasible inst U inc sol = (IsFeasible inst sol ∧ AgreesOutside U inc sol) := rfl

@[simp, grind =]
lemma reducedFeasible_iff {inst : ZDFLPInstance T K D Δ} {U : Set (RelaxableVar T K D)}
    {inc sol : ZDFLPSolution T K D} :
    ReducedFeasible inst U inc sol ↔ IsFeasible inst sol ∧ AgreesOutside U inc sol := Iff.rfl

/-- Feasible set of the reduced subproblem `ZDFLP(U)` around incumbent `inc`. -/
def reducedFeasibleSet (inst : ZDFLPInstance T K D Δ) (U : Set (RelaxableVar T K D))
    (inc : ZDFLPSolution T K D) : Set (ZDFLPSolution T K D) :=
  {sol | ReducedFeasible inst U inc sol}

lemma reducedFeasibleSet_def (inst : ZDFLPInstance T K D Δ) (U : Set (RelaxableVar T K D))
    (inc : ZDFLPSolution T K D) :
    reducedFeasibleSet inst U inc = {sol | ReducedFeasible inst U inc sol} := rfl

@[simp, grind =]
lemma mem_reducedFeasibleSet_iff {inst : ZDFLPInstance T K D Δ} {U : Set (RelaxableVar T K D)}
    {inc sol : ZDFLPSolution T K D} :
    sol ∈ reducedFeasibleSet inst U inc ↔ ReducedFeasible inst U inc sol := Iff.rfl

/-- Specification of `GenerateCandidate(S, U)`: `cand` is feasible for `ZDFLP(U)` around `inc`
and minimizes `totalCost inst` over `reducedFeasibleSet inst U inc`. -/
def IsGenerateCandidate (inst : ZDFLPInstance T K D Δ) (U : Set (RelaxableVar T K D))
    (inc cand : ZDFLPSolution T K D) : Prop :=
  ReducedFeasible inst U inc cand ∧
    IsMinOn (totalCost inst) (reducedFeasibleSet inst U inc) cand

lemma isGenerateCandidate_def (inst : ZDFLPInstance T K D Δ) (U : Set (RelaxableVar T K D))
    (inc cand : ZDFLPSolution T K D) :
    IsGenerateCandidate inst U inc cand =
      (ReducedFeasible inst U inc cand ∧
        IsMinOn (totalCost inst) (reducedFeasibleSet inst U inc) cand) := rfl

@[simp, grind =]
lemma isGenerateCandidate_iff {inst : ZDFLPInstance T K D Δ} {U : Set (RelaxableVar T K D)}
    {inc cand : ZDFLPSolution T K D} :
    IsGenerateCandidate inst U inc cand ↔
      ReducedFeasible inst U inc cand ∧
        IsMinOn (totalCost inst) (reducedFeasibleSet inst U inc) cand := Iff.rfl

/-- Any feasible incumbent belongs to the feasible set of `ZDFLP(U)`. -/
theorem IsFeasible.mem_reducedFeasibleSet_self {inst : ZDFLPInstance T K D Δ}
    {inc : ZDFLPSolution T K D} (h : IsFeasible inst inc) (U : Set (RelaxableVar T K D)) :
    inc ∈ reducedFeasibleSet inst U inc :=
  ⟨h, AgreesOutside.self U inc⟩

/-- Whenever incumbent `inc` is feasible, `reducedFeasibleSet inst U inc` is nonempty. -/
theorem reducedFeasibleSet_nonempty {inst : ZDFLPInstance T K D Δ} (U : Set (RelaxableVar T K D))
    {inc : ZDFLPSolution T K D} (h : IsFeasible inst inc) :
    (reducedFeasibleSet inst U inc).Nonempty :=
  ⟨inc, h.mem_reducedFeasibleSet_self U⟩

/-- Enlarging `U₁ ⊆ U₂` monotonically enlarges `reducedFeasibleSet`. -/
theorem reducedFeasibleSet_mono {inst : ZDFLPInstance T K D Δ}
    {U₁ U₂ : Set (RelaxableVar T K D)} (hSub : U₁ ⊆ U₂) (inc : ZDFLPSolution T K D) :
    reducedFeasibleSet inst U₁ inc ⊆ reducedFeasibleSet inst U₂ inc :=
  fun _ h ↦ ⟨h.1, h.2.mono hSub⟩

/-- Every solution feasible for `ZDFLP(U)` is feasible for the full `ZDFLP` MIP. -/
theorem reducedFeasibleSet_subset_feasible (inst : ZDFLPInstance T K D Δ)
    (U : Set (RelaxableVar T K D)) (inc : ZDFLPSolution T K D) :
    reducedFeasibleSet inst U inc ⊆ {sol | IsFeasible inst sol} :=
  fun _ h ↦ h.1

/-- `GenerateCandidate(inc, U)` never worsens the incumbent's objective value. -/
theorem IsGenerateCandidate.cost_le {inst : ZDFLPInstance T K D Δ}
    {U : Set (RelaxableVar T K D)} {inc cand : ZDFLPSolution T K D}
    (hInc : IsFeasible inst inc) (hCand : IsGenerateCandidate inst U inc cand) :
    totalCost inst cand ≤ totalCost inst inc :=
  isMinOn_iff.mp hCand.2 inc (hInc.mem_reducedFeasibleSet_self U)

/-- Enlarging `U₁ ⊆ U₂` cannot increase the optimal candidate objective value. -/
theorem IsGenerateCandidate.mono_opt {inst : ZDFLPInstance T K D Δ}
    {U₁ U₂ : Set (RelaxableVar T K D)} (hSub : U₁ ⊆ U₂)
    {inc cand₁ cand₂ : ZDFLPSolution T K D}
    (hCand₁ : IsGenerateCandidate inst U₁ inc cand₁)
    (hCand₂ : IsGenerateCandidate inst U₂ inc cand₂) :
    totalCost inst cand₂ ≤ totalCost inst cand₁ :=
  isMinOn_iff.mp hCand₂.2 cand₁ (reducedFeasibleSet_mono hSub inc hCand₁.1)

/-- When `U = Set.univ`, `GenerateCandidate(inc, Set.univ)` yields a global MIP optimum. -/
theorem IsGenerateCandidate.global_min_of_univ {inst : ZDFLPInstance T K D Δ}
    {inc cand : ZDFLPSolution T K D} (hCand : IsGenerateCandidate inst Set.univ inc cand) :
    IsMinOn (totalCost inst) {sol | IsFeasible inst sol} cand :=
  isMinOn_iff.mpr fun sol hFeas ↦
    isMinOn_iff.mp hCand.2 sol ⟨hFeas, (agreesOutside_univ inc sol).mpr trivial⟩

end SubproblemZDFLPU

/-! ### 2. Bridge to `Optimization.MixedBinaryProgram` fix-and-optimize -/

section MixedBinaryBridge

variable {T K D Δ : ℕ}

/-- Index type for the relaxable binary variables `(z_{ijt}^r, b_{ikt})` of `ZDFLP`. -/
abbrev ZDFLPBinaryIdx (T K D : ℕ) : Type :=
  (Fin T × Fin D × Fin D × Axis) ⊕ (Fin T × Fin D × Fin K)

/-- Extracts the relaxable binary vector `(deptPrec, deptZone)` from a `ZDFLPSolution`. -/
def toZDFLPBinaryVec (sol : ZDFLPSolution T K D) : ZDFLPBinaryIdx T K D → ℝ
  | .inl (t, i, j, r) => sol.deptPrec t i j r
  | .inr (t, i, k) => sol.deptZone t i k

lemma toZDFLPBinaryVec_inl (sol : ZDFLPSolution T K D) (t : Fin T) (i j : Fin D) (r : Axis) :
    toZDFLPBinaryVec sol (.inl (t, i, j, r)) = sol.deptPrec t i j r := rfl

lemma toZDFLPBinaryVec_inr (sol : ZDFLPSolution T K D) (t : Fin T) (i : Fin D) (k : Fin K) :
    toZDFLPBinaryVec sol (.inr (t, i, k)) = sol.deptZone t i k := rfl

/-- If `sol` satisfies `IsBinaryVars`, then `toZDFLPBinaryVec sol` is a binary vector. -/
theorem IsBinaryVars.toZDFLPBinaryVec_isBinaryVec {sol : ZDFLPSolution T K D}
    (hbin : IsBinaryVars sol) : Optimization.IsBinaryVec (toZDFLPBinaryVec sol) := by
  intro v
  rcases v with ⟨t, i, j, r⟩ | ⟨t, i, k⟩
  · exact hbin.2.1 t i j r
  · exact hbin.2.2.2.1 t i k

/-- Canonical `Optimization.MixedBinaryProgram` representation of `ZDFLP` with binary block
`(deptPrec, deptZone)` and auxiliary bundle `ZDFLPSolution T K D`. -/
def zdflpProgram (inst : ZDFLPInstance T K D Δ) :
    Optimization.MixedBinaryProgram (ZDFLPBinaryIdx T K D) (ZDFLPSolution T K D) where
  obj _ sol := totalCost inst sol
  constraintSet :=
    {p | IsFeasible inst p.2 ∧
      (∀ t i j r, p.2.deptPrec t i j r = p.1 (.inl (t, i, j, r))) ∧
      (∀ t i k, p.2.deptZone t i k = p.1 (.inr (t, i, k)))}

/-- MIP feasibility in `zdflpProgram inst` at `(toZDFLPBinaryVec sol, sol)` coincides with
`IsFeasible inst sol`. -/
theorem zdflpProgram_isMIPFeasible_iff (inst : ZDFLPInstance T K D Δ)
    (sol : ZDFLPSolution T K D) :
    (zdflpProgram inst).IsMIPFeasible (toZDFLPBinaryVec sol) sol ↔ IsFeasible inst sol := by
  rw [Optimization.MixedBinaryProgram.isMIPFeasible_iff,
    Optimization.MixedBinaryProgram.constraints_iff]
  constructor
  · intro h
    exact h.2.1
  · intro h
    exact ⟨h.1.toZDFLPBinaryVec_isBinaryVec, h, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Binary coordinate window in `ZDFLPBinaryIdx T K D` induced by `U : Set (RelaxableVar T K D)`. -/
def relaxableBinaryWindow (U : Set (RelaxableVar T K D)) : Set (ZDFLPBinaryIdx T K D) :=
  {v | match v with
    | Sum.inl (t, i, j, r) => RelaxableVar.prec i j t r ∈ U
    | Sum.inr (t, i, k) => RelaxableVar.zone i k t ∈ U}

@[simp, grind =]
lemma mem_relaxableBinaryWindow_inl {U : Set (RelaxableVar T K D)}
    {t : Fin T} {i j : Fin D} {r : Axis} :
    Sum.inl (t, i, j, r) ∈ relaxableBinaryWindow U ↔ RelaxableVar.prec i j t r ∈ U := Iff.rfl

@[simp, grind =]
lemma mem_relaxableBinaryWindow_inr {U : Set (RelaxableVar T K D)}
    {t : Fin T} {i : Fin D} {k : Fin K} :
    Sum.inr (t, i, k) ∈ relaxableBinaryWindow U ↔ RelaxableVar.zone i k t ∈ U := Iff.rfl

/-- Exact bridge between `ReducedFeasible` for `ZDFLP(U)` and `IsFixOptimizeSubproblemFeasible`
for `zdflpProgram inst` over `relaxableBinaryWindow U`. -/
theorem reducedFeasible_iff_isFixOptimizeSubproblemFeasible
    (inst : ZDFLPInstance T K D Δ) (U : Set (RelaxableVar T K D))
    (inc sol : ZDFLPSolution T K D) :
    ReducedFeasible inst U inc sol ↔
      (zdflpProgram inst).IsFixOptimizeSubproblemFeasible (relaxableBinaryWindow U)
        (toZDFLPBinaryVec inc) (toZDFLPBinaryVec sol) sol ∧
      (∀ i : Fin D, ∀ t : Fin T, ∀ r : Axis,
        RelaxableVar.halfLen i t r ∉ U → sol.halfLen t i r = inc.halfLen t i r) := by
  rw [reducedFeasible_iff, agreesOutside_iff,
    Optimization.MixedBinaryProgram.isFixOptimizeSubproblemFeasible_iff,
    zdflpProgram_isMIPFeasible_iff]
  constructor
  · rintro ⟨hFeas, hPrec, hZone, hHalf⟩
    refine ⟨⟨hFeas, fun v hv ↦ ?_⟩, hHalf⟩
    rcases v with ⟨t, i, j, r⟩ | ⟨t, i, k⟩
    · exact hPrec i j t r hv
    · exact hZone i k t hv
  · rintro ⟨⟨hFeas, hWin⟩, hHalf⟩
    refine ⟨hFeas, fun i j t r hn ↦ ?_, fun i k t hn ↦ ?_, hHalf⟩
    · exact hWin (.inl (t, i, j, r)) hn
    · exact hWin (.inr (t, i, k)) hn

/-- Every `ZDFLP(U)`-feasible solution induces a fix-and-optimize subproblem feasible point of
`zdflpProgram inst`. -/
theorem ReducedFeasible.isFixOptimizeSubproblemFeasible {inst : ZDFLPInstance T K D Δ}
    {U : Set (RelaxableVar T K D)} {inc sol : ZDFLPSolution T K D}
    (h : ReducedFeasible inst U inc sol) :
    (zdflpProgram inst).IsFixOptimizeSubproblemFeasible (relaxableBinaryWindow U)
      (toZDFLPBinaryVec inc) (toZDFLPBinaryVec sol) sol :=
  ((reducedFeasible_iff_isFixOptimizeSubproblemFeasible inst U inc sol).mp h).1

/-- Any optimal `GenerateCandidate(inc, U)` transition from a feasible `inc` yields a
`MixedBinaryProgram.IsFixOptimizeStep` for `zdflpProgram inst`. -/
theorem IsGenerateCandidate.isFixOptimizeStep {inst : ZDFLPInstance T K D Δ}
    {U : Set (RelaxableVar T K D)} {inc cand : ZDFLPSolution T K D}
    (hInc : IsFeasible inst inc) (hCand : IsGenerateCandidate inst U inc cand) :
    (zdflpProgram inst).IsFixOptimizeStep (relaxableBinaryWindow U)
      (toZDFLPBinaryVec inc) inc (toZDFLPBinaryVec cand) cand :=
  ⟨hCand.1.isFixOptimizeSubproblemFeasible, hCand.cost_le hInc⟩

/-- A sequence of `GenerateCandidate` steps starting from a feasible initial solution forms an
`IsFixOptimizeTrajectory` of `zdflpProgram inst`, yielding monotone non-increasing total cost. -/
theorem isFixOptimizeTrajectory_of_generateCandidate {S : ℕ}
    (inst : ZDFLPInstance T K D Δ) (Us : Fin S → Set (RelaxableVar T K D))
    (sols : Fin (S + 1) → ZDFLPSolution T K D)
    (hInit : IsFeasible inst (sols 0))
    (hSteps : ∀ s : Fin S, IsGenerateCandidate inst (Us s) (sols s.castSucc) (sols s.succ)) :
    (zdflpProgram inst).IsFixOptimizeTrajectory (fun s ↦ relaxableBinaryWindow (Us s))
        (fun s ↦ toZDFLPBinaryVec (sols s)) sols ∧
      Antitone (fun s : Fin (S + 1) ↦ totalCost inst (sols s)) := by
  have hTraj : (zdflpProgram inst).IsFixOptimizeTrajectory (fun s ↦ relaxableBinaryWindow (Us s))
      (fun s ↦ toZDFLPBinaryVec (sols s)) sols := by
    refine ⟨(zdflpProgram_isMIPFeasible_iff inst (sols 0)).mpr hInit, fun s ↦ ?_⟩
    have hFeas : IsFeasible inst (sols s.castSucc) := by
      refine Fin.cases hInit (fun t ↦ (hSteps t).1.1) s.castSucc
    exact (hSteps s).isFixOptimizeStep hFeas
  exact ⟨hTraj, Optimization.MixedBinaryProgram.antitone_obj_of_isFixOptimizeTrajectory hTraj⟩

end MixedBinaryBridge

/-! ### 3. Neighborhood structures `U₁`–`U₄` -/

section Neighborhoods

variable {T K D : ℕ}

/-- Neighborhood `U₁(i', t')`: relaxes precedences `z_{i'jt'}^r`, `z_{ji't'}^r` (`j ≠ i'`),
zone assignments `b_{i'kt'}`, and half-side lengths `l_{i't'}^r` for department `i'` in
period `t'`. -/
def neighborhoodU1 (i' : Fin D) (t' : Fin T) : Set (RelaxableVar T K D) :=
  {v | (∃ j ≠ i', ∃ r, v = .prec i' j t' r ∨ v = .prec j i' t' r) ∨
       (∃ k, v = .zone i' k t') ∨
       (∃ r, v = .halfLen i' t' r)}

/-- Neighborhood `U₂(i', t')`: relaxes `U₁(i', t')` together with the corresponding variables in
the next period `t' + 1` (whenever `t'.val + 1 < T`). -/
def neighborhoodU2 (i' : Fin D) (t' : Fin T) : Set (RelaxableVar T K D) :=
  {v | v ∈ neighborhoodU1 i' t' ∨
    ∃ t'' : Fin T, t''.val = t'.val + 1 ∧ v ∈ neighborhoodU1 i' t''}

/-- Neighborhood `U₃(i', i'', t')`: relaxes `z_{i'jt'}^r`, `z_{ji't'}^r`, `z_{i''jt'}^r`,
`z_{ji''t'}^r` (`j ≠ i'`), zone assignments `b_{i'kt'}`, `b_{i''kt'}`, and half-side lengths
`l_{i't'}^r`, `l_{i''t'}^r` for two departments `i', i''` in period `t'`. -/
def neighborhoodU3 (i' i'' : Fin D) (t' : Fin T) : Set (RelaxableVar T K D) :=
  {v | (∃ j ≠ i', ∃ r,
          v = .prec i' j t' r ∨ v = .prec j i' t' r ∨
          v = .prec i'' j t' r ∨ v = .prec j i'' t' r) ∨
       (∃ k, v = .zone i' k t' ∨ v = .zone i'' k t') ∨
       (∃ r, v = .halfLen i' t' r ∨ v = .halfLen i'' t' r)}

/-- Neighborhood `U₄(i', i'', t', t'')`: relaxes `z`, `b`, and `l` involving departments
`i', i''` in periods `t', t''` across all other departments `j ≠ i'`, `j ≠ i''`. -/
def neighborhoodU4 (i' i'' : Fin D) (t' t'' : Fin T) : Set (RelaxableVar T K D) :=
  {v | (∃ j, j ≠ i' ∧ j ≠ i'' ∧ ∃ r,
          v = .prec i' j t' r ∨ v = .prec j i' t' r ∨
          v = .prec i' j t'' r ∨ v = .prec j i' t'' r ∨
          v = .prec i'' j t' r ∨ v = .prec j i'' t' r ∨
          v = .prec i'' j t'' r ∨ v = .prec j i'' t'' r) ∨
       (∃ k, v = .zone i' k t' ∨ v = .zone i' k t'' ∨
             v = .zone i'' k t' ∨ v = .zone i'' k t'') ∨
       (∃ r, v = .halfLen i' t' r ∨ v = .halfLen i' t'' r ∨
             v = .halfLen i'' t' r ∨ v = .halfLen i'' t'' r)}

/-- `U₁(i', t') ⊆ U₂(i', t')`. -/
theorem neighborhoodU1_subset_neighborhoodU2 (i' : Fin D) (t' : Fin T) :
    neighborhoodU1 (K := K) i' t' ⊆ neighborhoodU2 i' t' :=
  fun _ hv ↦ Or.inl hv

/-- Whenever `t'.val + 1 < T`, `U₁(i', t' + 1) ⊆ U₂(i', t')`. -/
theorem neighborhoodU1_next_subset_neighborhoodU2 (i' : Fin D) {t' : Fin T}
    (ht : t'.val + 1 < T) :
    neighborhoodU1 (K := K) i' ⟨t'.val + 1, ht⟩ ⊆ neighborhoodU2 i' t' :=
  fun _ hv ↦ Or.inr ⟨⟨t'.val + 1, ht⟩, rfl, hv⟩

/-- At the final planning period (`t'.val + 1 = T`), `U₂(i', t')` coincides with `U₁(i', t')`. -/
theorem neighborhoodU2_eq_of_last (i' : Fin D) {t' : Fin T} (hlast : t'.val + 1 = T) :
    neighborhoodU2 (K := K) i' t' = neighborhoodU1 i' t' := by
  ext v
  simp only [neighborhoodU2, Set.mem_ofPred_eq]
  constructor
  · rintro (hv | ⟨t'', ht'', _⟩)
    · exact hv
    · omega
  · exact fun hv ↦ Or.inl hv

/-- `U₁(i', t') ⊆ U₃(i', i'', t')`. -/
theorem neighborhoodU1_left_subset_neighborhoodU3 (i' i'' : Fin D) (t' : Fin T) :
    neighborhoodU1 (K := K) i' t' ⊆ neighborhoodU3 i' i'' t' := by
  rintro v (⟨j, hj, r, h | h⟩ | ⟨k, h⟩ | ⟨r, h⟩)
  · exact Or.inl ⟨j, hj, r, Or.inl h⟩
  · exact Or.inl ⟨j, hj, r, Or.inr (Or.inl h)⟩
  · exact Or.inr (Or.inl ⟨k, Or.inl h⟩)
  · exact Or.inr (Or.inr ⟨r, Or.inl h⟩)

/-- `U₁(i'', t') ⊆ U₃(i', i'', t')`. -/
theorem neighborhoodU1_right_subset_neighborhoodU3 (i' i'' : Fin D) (t' : Fin T) :
    neighborhoodU1 (K := K) i'' t' ⊆ neighborhoodU3 i' i'' t' := by
  by_cases heq : i' = i''
  · subst heq; exact neighborhoodU1_left_subset_neighborhoodU3 i' i' t'
  · rintro v (⟨j, hj, r, h | h⟩ | ⟨k, h⟩ | ⟨r, h⟩)
    · by_cases hj' : j = i'
      · subst hj'
        exact Or.inl ⟨i'', Ne.symm heq, r, Or.inr (Or.inl h)⟩
      · exact Or.inl ⟨j, hj', r, Or.inr (Or.inr (Or.inl h))⟩
    · by_cases hj' : j = i'
      · subst hj'
        exact Or.inl ⟨i'', Ne.symm heq, r, Or.inl h⟩
      · exact Or.inl ⟨j, hj', r, Or.inr (Or.inr (Or.inr h))⟩
    · exact Or.inr (Or.inl ⟨k, Or.inr h⟩)
    · exact Or.inr (Or.inr ⟨r, Or.inr h⟩)

/-- `U₁(i', t') ∪ U₁(i'', t') ⊆ U₃(i', i'', t')` for all `i', i''`. -/
theorem neighborhoodU1_union_subset_neighborhoodU3 (i' i'' : Fin D) (t' : Fin T) :
    neighborhoodU1 (K := K) i' t' ∪ neighborhoodU1 i'' t' ⊆ neighborhoodU3 i' i'' t' :=
  Set.union_subset (neighborhoodU1_left_subset_neighborhoodU3 i' i'' t')
    (neighborhoodU1_right_subset_neighborhoodU3 i' i'' t')

/-- Because `U₄` restricts `j` by `j ≠ i' ∧ j ≠ i''`, the mutual precedence variables
`prec i' i'' t' r` and `prec i'' i' t' r` do not belong to `U₄(i', i'', t', t'')` when
`i' ≠ i''` (even though they belong to `U₁(i', t')` and `U₃(i', i'', t')`). -/
theorem prec_mutual_not_mem_neighborhoodU4 {i' i'' : Fin D} (hne : i' ≠ i'')
    (t' t'' : Fin T) (r : Axis) :
    RelaxableVar.prec i' i'' t' r ∉ neighborhoodU4 (K := K) i' i'' t' t'' ∧
      RelaxableVar.prec i' i'' t' r ∈ neighborhoodU1 (K := K) i' t' ∧
      RelaxableVar.prec i' i'' t' r ∈ neighborhoodU3 (K := K) i' i'' t' := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨j, hj1, hj2, s, h | h | h | h | h | h | h | h⟩ | ⟨k, h | h | h | h⟩ |
      ⟨s, h | h | h | h⟩) <;>
      cases h <;> first | exact hj2 rfl | exact hj1 rfl
  · exact Or.inl ⟨i'', hne.symm, r, Or.inl rfl⟩
  · exact neighborhoodU1_left_subset_neighborhoodU3 i' i'' t'
      (Or.inl ⟨i'', hne.symm, r, Or.inl rfl⟩)

/-- Outside the mutual precedence pair `(i', i'')`, every element of `U₁(i', t')` lies in
`U₄(i', i'', t', t'')`. -/
theorem neighborhoodU1_mem_neighborhoodU4_of_ne {i' i'' : Fin D} (t' t'' : Fin T)
    {v : RelaxableVar T K D} (hv : v ∈ neighborhoodU1 i' t')
    (h1 : ∀ r : Axis, v ≠ .prec i' i'' t' r) (h2 : ∀ r : Axis, v ≠ .prec i'' i' t' r) :
    v ∈ neighborhoodU4 i' i'' t' t'' := by
  rcases hv with ⟨j, hj, r, rfl | rfl⟩ | ⟨k, rfl⟩ | ⟨r, rfl⟩
  · have hji'' : j ≠ i'' := fun heq ↦ h1 r (by subst heq; rfl)
    exact Or.inl ⟨j, hj, hji'', r, Or.inl rfl⟩
  · have hji'' : j ≠ i'' := fun heq ↦ h2 r (by subst heq; rfl)
    exact Or.inl ⟨j, hj, hji'', r, Or.inr (Or.inl rfl)⟩
  · exact Or.inr (Or.inl ⟨k, Or.inl rfl⟩)
  · exact Or.inr (Or.inr ⟨r, Or.inl rfl⟩)

end Neighborhoods

/-! ### 4. Algorithm 2 (`MIP-VNS`): state, repaired trajectory invariants, and termination -/

section MIPVNSAlgorithm

variable {T K D Δ : ℕ}

/-- Intended cyclic neighborhood transition `1 → 2 → 3 → 4 → 1` (`mod(K, 4) + 1`) matching
the Section 4 prose (`U_k` advances to `U_{k+1}`). -/
def nextNeighborhood (k : ℕ) : ℕ := (k % 4) + 1

/-- Literal pseudocode neighborhood transition `mod(K + 1, 4) + 1` from Algorithm 2. -/
def literalNextNeighborhood (k : ℕ) : ℕ := (k + 1) % 4 + 1

lemma nextNeighborhood_def (k : ℕ) : nextNeighborhood k = (k % 4) + 1 := rfl

lemma literalNextNeighborhood_def (k : ℕ) : literalNextNeighborhood k = (k + 1) % 4 + 1 := rfl

/-- `nextNeighborhood k` always lies in `{1, 2, 3, 4}`. -/
theorem nextNeighborhood_range (k : ℕ) :
    1 ≤ nextNeighborhood k ∧ nextNeighborhood k ≤ 4 := by
  dsimp only [nextNeighborhood]
  omega

/-- `nextNeighborhood` cycles through all four neighborhood structures `1 → 2 → 3 → 4 → 1`. -/
theorem nextNeighborhood_cycle :
    nextNeighborhood 1 = 2 ∧ nextNeighborhood 2 = 3 ∧
      nextNeighborhood 3 = 4 ∧ nextNeighborhood 4 = 1 := by
  decide

/-- Starting from `K = 1`, iterating the literal pseudocode update `literalNextNeighborhood`
stays trapped in `{1, 3}` forever (`1 ↦ 3 ↦ 1 ↦ 3 ⋯`). -/
theorem literalNextNeighborhood_orbit_mem :
    ∀ n : ℕ, literalNextNeighborhood^[n] 1 = 1 ∨ literalNextNeighborhood^[n] 1 = 3 := by
  intro n
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> decide

/-- Starting from `K = 1`, the literal pseudocode update `literalNextNeighborhood` never visits
neighborhood `K = 2` (`U₂`) or `K = 4` (`U₄`). -/
theorem literalNextNeighborhood_never_visits_two_or_four (n : ℕ) :
    literalNextNeighborhood^[n] 1 ≠ 2 ∧ literalNextNeighborhood^[n] 1 ≠ 4 := by
  rcases literalNextNeighborhood_orbit_mem n with h | h <;> rw [h] <;> decide

/-- Predicate characterizing valid neighborhoods `U` of order `k ∈ {1, 2, 3, 4}` for `inst`,
matching the sampling rules of Algorithm 2. -/
def IsNeighborhoodOfOrder (inst : ZDFLPInstance T K D Δ) (k : ℕ)
    (U : Set (RelaxableVar T K D)) : Prop :=
  (k = 1 ∧ ∃ t' : Fin T, ∃ i' ∈ inst.activeDepts t', U = neighborhoodU1 i' t') ∨
  (k = 2 ∧ ∃ t' : Fin T, ∃ i' ∈ inst.activeDepts t', U = neighborhoodU2 i' t') ∨
  (k = 3 ∧ ∃ t' : Fin T, ∃ i' ∈ inst.activeDepts t', ∃ i'' : Fin D,
    i'' ≠ i' ∧ U = neighborhoodU3 i' i'' t') ∨
  (k = 4 ∧ ∃ t' t'' : Fin T, ∃ i' ∈ inst.activeDepts t', ∃ i'' : Fin D,
    i'' ≠ i' ∧ t'' ≠ t' ∧ U = neighborhoodU4 i' i'' t' t'')

/-- Search state of Algorithm 2 (`MIP-VNS`), tracking current incumbent `cur` (`S`), best-found
solution `best` (`S^*`), active neighborhood order `nbhd` (`K`), and non-improvement counter
`noUpdate` (`noupdate`). -/
@[ext]
structure VNSState (T K D : ℕ) : Type where
  /-- Current incumbent solution `S`. -/
  cur : ZDFLPSolution T K D
  /-- Best solution found so far `S^*`. -/
  best : ZDFLPSolution T K D
  /-- Active neighborhood index `K ∈ {1, 2, 3, 4}`. -/
  nbhd : ℕ
  /-- Consecutive outer-iteration counter without improving `best`. -/
  noUpdate : ℕ

/-- Invariant satisfied by every valid state along the repaired `MIP-VNS` execution. -/
def IsValidVNSState (inst : ZDFLPInstance T K D Δ) (st : VNSState T K D) : Prop :=
  IsFeasible inst st.cur ∧
  IsFeasible inst st.best ∧
  totalCost inst st.best ≤ totalCost inst st.cur ∧
  1 ≤ st.nbhd ∧ st.nbhd ≤ 4

lemma isValidVNSState_def (inst : ZDFLPInstance T K D Δ) (st : VNSState T K D) :
    IsValidVNSState inst st =
      (IsFeasible inst st.cur ∧ IsFeasible inst st.best ∧
        totalCost inst st.best ≤ totalCost inst st.cur ∧ 1 ≤ st.nbhd ∧ st.nbhd ≤ 4) := rfl

/-- Repaired inner-loop update after solving `GenerateCandidate(S, U)`: updates `best` (`S*`) and
resets `noUpdate` when `TC(S_U) < TC(S*)`, and updates `cur` (`S`) when `TC(S_U) < TC(S)`. -/
noncomputable def innerUpdate (inst : ZDFLPInstance T K D Δ)
    (st : VNSState T K D) (cand : ZDFLPSolution T K D) : VNSState T K D :=
  let st1 := if totalCost inst cand < totalCost inst st.best then
      { st with best := cand, noUpdate := 0 }
    else st
  if totalCost inst cand < totalCost inst st1.cur then
    { st1 with cur := cand }
  else st1

/-- Literal inner-loop update from Algorithm 2 pseudocode (`S ← S_U` instead of `S* ← S_U` in the
`TC(S_U) < TC(S*)` branch). -/
noncomputable def literalInnerUpdate (inst : ZDFLPInstance T K D Δ)
    (st : VNSState T K D) (cand : ZDFLPSolution T K D) : VNSState T K D :=
  let st1 := if totalCost inst cand < totalCost inst st.best then
      { st with cur := cand, noUpdate := 0 }
    else st
  if totalCost inst cand < totalCost inst st1.cur then
    { st1 with cur := cand }
  else st1

/-- Repaired outer-loop end update: when `0 < noUpdate`, advances `nbhd` cyclically via
`nextNeighborhood` and resets `cur` to `best`. -/
def outerEndUpdate (st : VNSState T K D) : VNSState T K D :=
  if 0 < st.noUpdate then
    { st with nbhd := nextNeighborhood st.nbhd, cur := st.best }
  else st

/-- Literal outer-loop end update from Algorithm 2 pseudocode, using `literalNextNeighborhood`. -/
def literalOuterEndUpdate (st : VNSState T K D) : VNSState T K D :=
  if 0 < st.noUpdate then
    { st with nbhd := literalNextNeighborhood st.nbhd, cur := st.best }
  else st

/-- Literal Algorithm 2 inner update never changes `best`. -/
theorem literalInnerUpdate_best_unchanged (inst : ZDFLPInstance T K D Δ)
    (st : VNSState T K D) (cand : ZDFLPSolution T K D) :
    (literalInnerUpdate inst st cand).best = st.best := by
  dsimp only [literalInnerUpdate]
  split_ifs <;> rfl

/-- In `innerUpdate`, `best` takes cost `min (totalCost inst st.best) (totalCost inst cand)`. -/
theorem innerUpdate_best_cost (inst : ZDFLPInstance T K D Δ)
    (st : VNSState T K D) (cand : ZDFLPSolution T K D) :
    totalCost inst (innerUpdate inst st cand).best =
      min (totalCost inst st.best) (totalCost inst cand) := by
  dsimp only [innerUpdate]
  split_ifs with h1 h2 h2 <;> simp_all [min_def]

/-- In `innerUpdate`, `cur` takes cost `min (totalCost inst st.cur) (totalCost inst cand)`. -/
theorem innerUpdate_cur_cost (inst : ZDFLPInstance T K D Δ)
    (st : VNSState T K D) (cand : ZDFLPSolution T K D) :
    totalCost inst (innerUpdate inst st cand).cur =
      min (totalCost inst st.cur) (totalCost inst cand) := by
  dsimp only [innerUpdate]
  split_ifs with h1 h2 h2 <;> simp_all [min_def]

/-- `innerUpdate` preserves `IsValidVNSState` and lowers or preserves both `best` and `cur`
costs whenever `cand` is feasible. -/
theorem innerUpdate_preserves {inst : ZDFLPInstance T K D Δ} {st : VNSState T K D}
    {cand : ZDFLPSolution T K D} (hst : IsValidVNSState inst st) (hcand : IsFeasible inst cand) :
    IsValidVNSState inst (innerUpdate inst st cand) ∧
      totalCost inst (innerUpdate inst st cand).best ≤ totalCost inst st.best ∧
      totalCost inst (innerUpdate inst st cand).cur ≤ totalCost inst st.cur := by
  have hBest : IsFeasible inst (innerUpdate inst st cand).best := by
    dsimp only [innerUpdate]
    split_ifs <;> first | exact hcand | exact hst.2.1
  have hCur : IsFeasible inst (innerUpdate inst st cand).cur := by
    dsimp only [innerUpdate]
    split_ifs <;> first | exact hcand | exact hst.1
  have hNbhd : 1 ≤ (innerUpdate inst st cand).nbhd ∧ (innerUpdate inst st cand).nbhd ≤ 4 := by
    dsimp only [innerUpdate]
    split_ifs <;> exact hst.2.2.2
  have hBestLeCur :
      totalCost inst (innerUpdate inst st cand).best ≤
        totalCost inst (innerUpdate inst st cand).cur := by
    rw [innerUpdate_best_cost, innerUpdate_cur_cost]
    exact le_min ((min_le_left _ _).trans hst.2.2.1) (min_le_right _ _)
  refine ⟨⟨hCur, hBest, hBestLeCur, hNbhd⟩, ?_, ?_⟩
  · rw [innerUpdate_best_cost]; exact min_le_left _ _
  · rw [innerUpdate_cur_cost]; exact min_le_left _ _

/-- `outerEndUpdate` preserves `IsValidVNSState`, keeps `best` unchanged, and never increases
`cur`'s objective value. -/
theorem outerEndUpdate_preserves {inst : ZDFLPInstance T K D Δ} {st : VNSState T K D}
    (hst : IsValidVNSState inst st) :
    IsValidVNSState inst (outerEndUpdate st) ∧
      (outerEndUpdate st).best = st.best ∧
      totalCost inst (outerEndUpdate st).cur ≤ totalCost inst st.cur := by
  dsimp only [outerEndUpdate]
  split_ifs
  · refine ⟨⟨hst.2.1, hst.2.1, le_rfl, nextNeighborhood_range st.nbhd⟩, rfl, hst.2.2.1⟩
  · exact ⟨hst, rfl, le_rfl⟩

/-- Single atomic transition of the repaired `MIP-VNS` algorithm: either a `GenerateCandidate`
inner update, an outer-loop `noUpdate` increment, or an `outerEndUpdate`. -/
def IsMVNSStep (inst : ZDFLPInstance T K D Δ) (st₁ st₂ : VNSState T K D) : Prop :=
  (∃ U cand, IsNeighborhoodOfOrder inst st₁.nbhd U ∧
    IsGenerateCandidate inst U st₁.cur cand ∧ st₂ = innerUpdate inst st₁ cand) ∨
  st₂ = { st₁ with noUpdate := st₁.noUpdate + 1 } ∨
  st₂ = outerEndUpdate st₁

/-- Multi-step execution trajectory of the repaired `MIP-VNS` algorithm. -/
def IsMVNSTrajectory {N : ℕ} (inst : ZDFLPInstance T K D Δ)
    (states : Fin (N + 1) → VNSState T K D) : Prop :=
  IsValidVNSState inst (states 0) ∧
    ∀ n : Fin N, IsMVNSStep inst (states n.castSucc) (states n.succ)

/-- Each single `IsMVNSStep` preserves `IsValidVNSState` and never increases either `best` or
`cur` objective cost. -/
theorem IsMVNSStep.preserves {inst : ZDFLPInstance T K D Δ} {st₁ st₂ : VNSState T K D}
    (h1 : IsValidVNSState inst st₁) (hstep : IsMVNSStep inst st₁ st₂) :
    IsValidVNSState inst st₂ ∧
      totalCost inst st₂.best ≤ totalCost inst st₁.best ∧
      totalCost inst st₂.cur ≤ totalCost inst st₁.cur := by
  rcases hstep with ⟨U, cand, _, hCand, rfl⟩ | rfl | rfl
  · exact innerUpdate_preserves h1 hCand.1.1
  · exact ⟨h1, le_rfl, le_rfl⟩
  · have hOut := outerEndUpdate_preserves h1
    exact ⟨hOut.1, by rw [hOut.2.1], hOut.2.2⟩

/-- Every state along an `IsMVNSTrajectory` satisfies `IsValidVNSState` (hence both `cur` and
`best` are `IsFeasible`). -/
theorem IsMVNSTrajectory.isValid {N : ℕ} {inst : ZDFLPInstance T K D Δ}
    {states : Fin (N + 1) → VNSState T K D} (htraj : IsMVNSTrajectory inst states)
    (n : Fin (N + 1)) : IsValidVNSState inst (states n) := by
  induction n using Fin.induction with
  | zero => exact htraj.1
  | succ n ih => exact (htraj.2 n).preserves ih |>.1

/-- The best-found objective `totalCost inst (states n).best` is antitone along any
`IsMVNSTrajectory`. -/
theorem IsMVNSTrajectory.antitone_best_cost {N : ℕ} {inst : ZDFLPInstance T K D Δ}
    {states : Fin (N + 1) → VNSState T K D} (htraj : IsMVNSTrajectory inst states) :
    Antitone (fun n : Fin (N + 1) ↦ totalCost inst (states n).best) := by
  intro a b hab
  have aux : ∀ d : ℕ, ∀ r : Fin (N + 1), r.val = a.val + d →
      totalCost inst (states r).best ≤ totalCost inst (states a).best := by
    intro d
    induction d with
    | zero =>
      intro r hr
      rw [Fin.ext (by omega : r.val = a.val)]
    | succ d ih =>
      intro r hr
      let m : Fin N := ⟨a.val + d, by omega⟩
      have hrm : r = m.succ := Fin.ext (by simp [m]; omega)
      have hstep := (htraj.2 m).preserves (htraj.isValid m.castSucc)
      rw [hrm]
      exact le_trans hstep.2.1 (ih m.castSucc rfl)
  exact aux (b.val - a.val) b (by have := Fin.le_def.mp hab; omega)

/-- The current-incumbent objective `totalCost inst (states n).cur` is antitone along any
`IsMVNSTrajectory`. -/
theorem IsMVNSTrajectory.antitone_cur_cost {N : ℕ} {inst : ZDFLPInstance T K D Δ}
    {states : Fin (N + 1) → VNSState T K D} (htraj : IsMVNSTrajectory inst states) :
    Antitone (fun n : Fin (N + 1) ↦ totalCost inst (states n).cur) := by
  intro a b hab
  have aux : ∀ d : ℕ, ∀ r : Fin (N + 1), r.val = a.val + d →
      totalCost inst (states r).cur ≤ totalCost inst (states a).cur := by
    intro d
    induction d with
    | zero =>
      intro r hr
      rw [Fin.ext (by omega : r.val = a.val)]
    | succ d ih =>
      intro r hr
      let m : Fin N := ⟨a.val + d, by omega⟩
      have hrm : r = m.succ := Fin.ext (by simp [m]; omega)
      have hstep := (htraj.2 m).preserves (htraj.isValid m.castSucc)
      rw [hrm]
      exact le_trans hstep.2.2 (ih m.castSucc rfl)
  exact aux (b.val - a.val) b (by have := Fin.le_def.mp hab; omega)

/-- If `GenerateCandidate(inc, U)` returns `cand` with `¬ totalCost inst cand < totalCost inst inc`,
then `inc` is already a local minimum over `reducedFeasibleSet inst U inc`. -/
theorem IsGenerateCandidate.isMinOn_self_of_le {inst : ZDFLPInstance T K D Δ}
    {U : Set (RelaxableVar T K D)} {inc cand : ZDFLPSolution T K D}
    (hCand : IsGenerateCandidate inst U inc cand)
    (hNoImp : ¬ totalCost inst cand < totalCost inst inc) :
    IsMinOn (totalCost inst) (reducedFeasibleSet inst U inc) inc := by
  have hLe : totalCost inst inc ≤ totalCost inst cand := le_of_not_gt hNoImp
  exact isMinOn_iff.mpr fun sol hSol ↦ hLe.trans (isMinOn_iff.mp hCand.2 sol hSol)

/-- If a full sweep over all neighborhoods of orders `1, 2, 3, 4` around `inc` yields no
strictly improving `GenerateCandidate`, then `inc` is simultaneously locally optimal for every
neighborhood in `U₁`, `U₂`, `U₃`, and `U₄`. -/
theorem locallyOptimal_all_neighborhoods_of_no_improve {inst : ZDFLPInstance T K D Δ}
    {inc : ZDFLPSolution T K D}
    (hNoImp : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ U : Set (RelaxableVar T K D),
      IsNeighborhoodOfOrder inst k U →
      ∃ cand, IsGenerateCandidate inst U inc cand ∧
        ¬ totalCost inst cand < totalCost inst inc) :
    ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∀ U : Set (RelaxableVar T K D),
      IsNeighborhoodOfOrder inst k U →
      IsMinOn (totalCost inst) (reducedFeasibleSet inst U inc) inc := by
  intro k hk U hU
  obtain ⟨cand, hCand, hNotLt⟩ := hNoImp k hk U hU
  exact hCand.isMinOn_self_of_le hNotLt

/-- Finite type encoding all six binary indicator fields of a `ZDFLPSolution`. -/
abbrev FullBinaryPattern (T K D : ℕ) : Type :=
  (Fin K → Bool) ×
  (Fin T → Fin D → Fin D → Axis → Bool) ×
  (Fin T → Fin K → Fin K → Axis → Bool) ×
  (Fin T → Fin D → Fin K → Bool) ×
  (Fin T → Fin D → Bool) ×
  (Fin T → Fin K → CardinalDir → Bool)

/-- Canonical `Fintype` instance for `FullBinaryPattern T K D`. -/
instance instFintypeFullBinaryPattern (T K D : ℕ) : Fintype (FullBinaryPattern T K D) :=
  @instFintypeProd _ _ (inferInstance : Fintype (Fin K → Bool))
    (@instFintypeProd _ _ (inferInstance : Fintype (Fin T → Fin D → Fin D → Axis → Bool))
      (@instFintypeProd _ _ (inferInstance : Fintype (Fin T → Fin K → Fin K → Axis → Bool))
        (@instFintypeProd _ _ (inferInstance : Fintype (Fin T → Fin D → Fin K → Bool))
          (@instFintypeProd _ _ (inferInstance : Fintype (Fin T → Fin D → Bool))
            (inferInstance : Fintype (Fin T → Fin K → CardinalDir → Bool))))))

/-- Extracts the finite Boolean pattern of all binary indicator fields in a `ZDFLPSolution`. -/
noncomputable def fullBinaryPattern (sol : ZDFLPSolution T K D) : FullBinaryPattern T K D :=
  (fun k ↦ decide (sol.zoneOrient k = 1),
   fun t i j r ↦ decide (sol.deptPrec t i j r = 1),
   fun t k h r ↦ decide (sol.zonePrec t k h r = 1),
   fun t i k ↦ decide (sol.deptZone t i k = 1),
   fun t i ↦ decide (sol.deptReloc t i = 1),
   fun t k r ↦ decide (sol.zoneBoundReloc t k r = 1))

/-- Pattern-optimality: `sol` is feasible and achieves minimal `totalCost` among all feasible
solutions sharing `fullBinaryPattern sol`. -/
def IsPatternOptimal (inst : ZDFLPInstance T K D Δ) (sol : ZDFLPSolution T K D) : Prop :=
  IsFeasible inst sol ∧
    IsMinOn (totalCost inst)
      {s | IsFeasible inst s ∧ fullBinaryPattern s = fullBinaryPattern sol} sol

/-- Finiteness of strict-improvement steps: any strictly cost-decreasing sequence of
`IsPatternOptimal` solutions cannot revisit a `FullBinaryPattern`, so its length is bounded by
`Fintype.card (FullBinaryPattern T K D)`. -/
theorem strict_improvement_chain_card_le {N : ℕ} (inst : ZDFLPInstance T K D Δ)
    (sols : Fin N → ZDFLPSolution T K D)
    (hOpt : ∀ n : Fin N, IsPatternOptimal inst (sols n))
    (hDec : ∀ a b : Fin N, a < b → totalCost inst (sols b) < totalCost inst (sols a)) :
    N ≤ Fintype.card (FullBinaryPattern T K D) := by
  have hInj : Function.Injective (fun n : Fin N ↦ fullBinaryPattern (sols n)) := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hLt := hDec a b hlt
      have hGe := isMinOn_iff.mp (hOpt a).2 (sols b) ⟨(hOpt b).1, hab.symm⟩
      exact absurd hLt (not_lt_of_ge hGe)
    · rfl
    · have hLt := hDec b a hgt
      have hGe := isMinOn_iff.mp (hOpt b).2 (sols a) ⟨(hOpt a).1, hab⟩
      exact absurd hLt (not_lt_of_ge hGe)
  simpa using Fintype.card_le_of_injective _ hInj

end MIPVNSAlgorithm

/-! ### 5. Section 4/5 concrete witnesses, benchmark remarks, and discrepancy theorems -/

section WitnessesAndDiscrepancies

/-- Alternative feasible exact-area solution on `witnessInstance` obtained from `witnessSolution`
by swapping departments `0` and `1` within zone `0` in period `0`, inducing an extra relocation
of department `0` into period `1` and strictly higher total cost. -/
def suboptimalWitnessSol : ZDFLPSolution 2 2 3 where
  zoneOrient := ![0, 1]
  deptPrec
    | 0, 1, 0, .x => 1 | 0, 0, 2, .x => 1 | 0, 1, 2, .x => 1
    | 1, 0, 1, .x => 1 | 1, 0, 2, .x => 1 | 1, 2, 1, .y => 1
    | _, _, _, _ => 0
  zonePrec
    | _, 0, 1, .x => 1
    | _, _, _, _ => 0
  deptZone
    | 0, 0, 0 => 1 | 0, 1, 0 => 1 | 0, 2, 1 => 1
    | 1, 0, 0 => 1 | 1, 1, 1 => 1 | 1, 2, 1 => 1
    | _, _, _ => 0
  halfLen
    | 0, 0, .x => 1 | 0, 0, .y => 3 | 0, 1, .x => 1 | 0, 1, .y => 2
    | 0, 2, .x => 2 | 0, 2, .y => 2 | 1, 0, .x => 1 | 1, 0, .y => 3
    | 1, 1, .x => 2 | 1, 1, .y => 1 | 1, 2, .x => 2 | 1, 2, .y => 1
  center
    | 0, 0, .x => 3 | 0, 0, .y => 3 | 0, 1, .x => 1 | 0, 1, .y => 2
    | 0, 2, .x => 8 | 0, 2, .y => 2 | 1, 0, .x => 1 | 1, 0, .y => 3
    | 1, 1, .x => 6 | 1, 1, .y => 7 | 1, 2, .x => 6 | 1, 2, .y => 1
  centerShift
    | 1, 0, .x => 2
    | 1, 1, .x => 5 | 1, 1, .y => 5
    | 1, 2, .x => 2 | 1, 2, .y => 1
    | _, _, _ => 0
  ioCoord
    | 0, 0, .x => 3 | 0, 0, .y => 4 | 0, 1, .x => 1 | 0, 1, .y => 4
    | 0, 2, .x => 6 | 0, 2, .y => 2 | 1, 0, .x => 1 | 1, 0, .y => 3
    | 1, 1, .x => 4 | 1, 1, .y => 7 | 1, 2, .x => 4 | 1, 2, .y => 1
  ioDist t i j r :=
    let g : Fin 2 → Fin 3 → Axis → ℝ
      | 0, 0, .x => 3 | 0, 0, .y => 4 | 0, 1, .x => 1 | 0, 1, .y => 4
      | 0, 2, .x => 6 | 0, 2, .y => 2 | 1, 0, .x => 1 | 1, 0, .y => 3
      | 1, 1, .x => 4 | 1, 1, .y => 7 | 1, 2, .x => 4 | 1, 2, .y => 1
    |g t i r - g t j r|
  deptReloc
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1
    | _, _ => 0
  zoneBound
    | 0, 0, .west => 0 | 0, 0, .east => 4 | 0, 0, .south => 0 | 0, 0, .north => 6
    | 0, 1, .west => 6 | 0, 1, .east => 10 | 0, 1, .south => 0 | 0, 1, .north => 4
    | 1, 0, .west => 0 | 1, 0, .east => 2 | 1, 0, .south => 0 | 1, 0, .north => 6
    | 1, 1, .west => 4 | 1, 1, .east => 8 | 1, 1, .south => 0 | 1, 1, .north => 8
  zoneBoundReloc
    | 1, 0, .east => 1
    | 1, 1, .west => 1 | 1, 1, .east => 1 | 1, 1, .north => 1
    | _, _, _ => 0

private lemma wInst_facLen_x : witnessInstance.facilityLen .x = 10 := rfl
private lemma wInst_facLen_y : witnessInstance.facilityLen .y = 12 := rfl
private lemma wInst_bigM : witnessInstance.bigM = 12 := rfl
private lemma wPrev_one : prevPeriod ((fun i ↦ i) ⟨1, by decide⟩ : Fin 2) = 0 := rfl

private lemma suboptimalWitness_hbin : IsBinaryVars suboptimalWitnessSol := by
  have hbase := witness_isWellFormed_and_isFeasibleExactArea.2.2.1.1
  refine ⟨hbase.1, ?_, hbase.2.2.1, hbase.2.2.2.1, ?_, hbase.2.2.2.2.2⟩
  · intro t i j r; fin_cases t <;> fin_cases i <;> fin_cases j <;> cases r <;>
      dsimp only [suboptimalWitnessSol] <;> simp [Optimization.isBinary_iff]
  · intro t i; fin_cases t <;> fin_cases i <;>
      dsimp only [suboptimalWitnessSol] <;> simp [Optimization.isBinary_iff]

private lemma suboptimalWitness_hdept :
    DeptZoneAssignAndOrder witnessInstance suboptimalWitnessSol := by
  have hbase := witness_isWellFormed_and_isFeasibleExactArea.2.2.1.2.2.1
  refine ⟨?_, ?_, ?_, ?_, hbase.2.2.2.2.1, ?_⟩
  · intro t k i j _ _ hij; fin_cases t <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp only [suboptimalWitnessSol]; norm_num)
  · intro t k i j _ _ hij; fin_cases t <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp only [suboptimalWitnessSol]; norm_num)
  · intro t r i j _ _ hij; fin_cases t <;> cases r <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp only [suboptimalWitnessSol]; norm_num)
  · intro t i j r _ _ hij; fin_cases t <;> fin_cases i <;> fin_cases j <;> cases r <;>
      first | exact absurd rfl hij |
        (rw [wInst_facLen_x]; dsimp only [suboptimalWitnessSol]; norm_num) |
        (rw [wInst_facLen_y]; dsimp only [suboptimalWitnessSol]; norm_num)
  · intro t k
    change 1 ≤ ∑ i : Fin 3, suboptimalWitnessSol.deptZone t i k
    fin_cases t <;> fin_cases k <;>
      (dsimp only [suboptimalWitnessSol]; rw [Fin.sum_univ_three]; norm_num)

private lemma suboptimalWitness_hdz :
    DeptInZoneBounds witnessInstance suboptimalWitnessSol := by
  intro t k i _; fin_cases t <;> fin_cases k <;> fin_cases i <;>
    (rw [wInst_facLen_x, wInst_facLen_y]; dsimp only [suboptimalWitnessSol]; norm_num)

private lemma suboptimalWitness_hio :
    IORectilinearDistAndPos witnessInstance suboptimalWitnessSol := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t i j r _ _ _; dsimp only [suboptimalWitnessSol]; exact le_rfl
  · intro t i _ r; fin_cases t <;> fin_cases i <;> cases r <;>
      dsimp only [suboptimalWitnessSol] <;> norm_num
  · intro t k i _; fin_cases t <;> fin_cases k <;> fin_cases i <;>
      (rw [wInst_facLen_x]; dsimp only [suboptimalWitnessSol]; norm_num)
  · intro t k i _; fin_cases t <;> fin_cases k <;> fin_cases i <;>
      (rw [wInst_facLen_y]; dsimp only [suboptimalWitnessSol]; norm_num)

private lemma suboptimalWitness_hdr : DeptRelocTrack witnessInstance suboptimalWitnessSol := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht i _ r; fin_cases t
    · exact absurd ht (by decide)
    · fin_cases i <;> cases r <;>
        (rw [wInst_bigM, wPrev_one]; dsimp only [suboptimalWitnessSol]; norm_num)
  · intro t ht i _ r; fin_cases t
    · exact absurd ht (by decide)
    · fin_cases i <;> cases r <;>
        (rw [wInst_bigM, wPrev_one]; dsimp only [suboptimalWitnessSol]; norm_num)
  · intro t ht i _ r; fin_cases t
    · exact absurd ht (by decide)
    · fin_cases i <;> cases r <;>
        (rw [wPrev_one]; dsimp only [suboptimalWitnessSol]; norm_num)

/-- `suboptimalWitnessSol` is feasible for exact hyperbolic area and hence for the MIP. -/
theorem suboptimalWitness_isFeasibleExactArea :
    IsFeasibleExactArea witnessInstance suboptimalWitnessSol ∧
      IsFeasible witnessInstance suboptimalWitnessSol := by
  have hbase := witness_isWellFormed_and_isFeasibleExactArea
  have hexact : IsFeasibleExactArea witnessInstance suboptimalWitnessSol :=
    ⟨suboptimalWitness_hbin, hbase.2.2.1.2.1, suboptimalWitness_hdept, suboptimalWitness_hdz,
      hbase.2.2.1.2.2.2.2.1, hbase.2.2.1.2.2.2.2.2.1, suboptimalWitness_hio,
      suboptimalWitness_hdr, hbase.2.2.1.2.2.2.2.2.2.2.2⟩
  exact ⟨hexact, hexact.isFeasible hbase.1.2.2.2.1⟩

/-- Exact total cost of `witnessSolution` on `witnessInstance`. -/
theorem witness_totalCost_eq : totalCost witnessInstance witnessSolution = 442 := by
  have hmh : materialHandlingCost witnessInstance witnessSolution = 320 := by
    change (∑ t : Fin 2, ∑ p ∈ ({(0, 1), (1, 2), (0, 2)} : Finset (Fin 3 × Fin 3)),
      ∑ r : Axis, witnessInstance.unitMoveCost t p.1 p.2 * witnessInstance.flow t p.1 p.2 *
        witnessSolution.ioDist t p.1 p.2 r) = 320
    rw [Fin.sum_univ_two]
    simp only [Finset.sum_insert (by decide : (0, 1) ∉ ({(1, 2), (0, 2)} : Finset (Fin 3 × Fin 3))),
      Finset.sum_insert (by decide : (1, 2) ∉ ({(0, 2)} : Finset (Fin 3 × Fin 3))),
      Finset.sum_singleton, sum_axis]
    change (2 * 5 * |1 - 3| + 2 * 5 * |4 - 4| +
        (2 * 5 * |3 - 6| + 2 * 5 * |4 - 2| + (2 * 5 * |1 - 6| + 2 * 5 * |4 - 2|))) +
      (2 * 5 * |1 - 4| + 2 * 5 * |3 - 7| +
        (2 * 5 * |4 - 4| + 2 * 5 * |7 - 1| + (2 * 5 * |1 - 4| + 2 * 5 * |3 - 1|))) = 320
    norm_num
  have hfix : fixedDeptRelayoutCost witnessInstance witnessSolution = 20 := by
    change (∑ t ∈ Finset.univ.filter (fun t : Fin 2 ↦ 0 < t.val), ∑ i ∈ Finset.univ,
      witnessInstance.fixedRelayoutCost t i * witnessSolution.deptReloc t i) = 20
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.val_one, Nat.one_pos,
      Fin.sum_univ_three]
    change 0 + (10 * 0 + 10 * 1 + 10 * 1) = 20
    norm_num
  have hvar : varDeptRelayoutCost witnessInstance witnessSolution = 22 := by
    change (∑ t ∈ Finset.univ.filter (fun t : Fin 2 ↦ 0 < t.val), ∑ i ∈ Finset.univ,
      ∑ r : Axis, witnessInstance.varRelayoutCost t i * witnessSolution.centerShift t i r) = 22
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.val_one, Nat.one_pos,
      Fin.sum_univ_three, sum_axis]
    change 0 + ((2 * 0 + 2 * 0) + (2 * 3 + 2 * 5) + (2 * 2 + 2 * 1)) = 22
    norm_num
  have hzone : zoneRelayoutCost witnessInstance witnessSolution = 80 := by
    change (∑ t ∈ Finset.univ.filter (fun t : Fin 2 ↦ 0 < t.val), ∑ k : Fin 2,
      ∑ r : CardinalDir, witnessInstance.zoneMoveCost t k *
        witnessSolution.zoneBoundReloc t k r) = 80
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.val_one, Nat.one_pos,
      Fin.sum_univ_two, sum_cardinalDir]
    change 0 + ((20 * 1 + 20 * 0 + 20 * 0 + 20 * 0) +
      (20 * 1 + 20 * 1 + 20 * 0 + 20 * 1)) = 80
    norm_num
  rw [totalCost_def, hmh, hfix, hvar, hzone]
  norm_num

/-- Exact total cost of `suboptimalWitnessSol` on `witnessInstance`. -/
theorem suboptimalWitness_totalCost_eq :
    totalCost witnessInstance suboptimalWitnessSol = 460 := by
  have hmh : materialHandlingCost witnessInstance suboptimalWitnessSol = 320 := by
    change (∑ t : Fin 2, ∑ p ∈ ({(0, 1), (1, 2), (0, 2)} : Finset (Fin 3 × Fin 3)),
      ∑ r : Axis, witnessInstance.unitMoveCost t p.1 p.2 * witnessInstance.flow t p.1 p.2 *
        suboptimalWitnessSol.ioDist t p.1 p.2 r) = 320
    rw [Fin.sum_univ_two]
    simp only [Finset.sum_insert (by decide : (0, 1) ∉ ({(1, 2), (0, 2)} : Finset (Fin 3 × Fin 3))),
      Finset.sum_insert (by decide : (1, 2) ∉ ({(0, 2)} : Finset (Fin 3 × Fin 3))),
      Finset.sum_singleton, sum_axis]
    change (2 * 5 * |3 - 1| + 2 * 5 * |4 - 4| +
        (2 * 5 * |1 - 6| + 2 * 5 * |4 - 2| + (2 * 5 * |3 - 6| + 2 * 5 * |4 - 2|))) +
      (2 * 5 * |1 - 4| + 2 * 5 * |3 - 7| +
        (2 * 5 * |4 - 4| + 2 * 5 * |7 - 1| + (2 * 5 * |1 - 4| + 2 * 5 * |3 - 1|))) = 320
    norm_num
  have hfix : fixedDeptRelayoutCost witnessInstance suboptimalWitnessSol = 30 := by
    change (∑ t ∈ Finset.univ.filter (fun t : Fin 2 ↦ 0 < t.val), ∑ i ∈ Finset.univ,
      witnessInstance.fixedRelayoutCost t i * suboptimalWitnessSol.deptReloc t i) = 30
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.val_one, Nat.one_pos,
      Fin.sum_univ_three]
    change 0 + (10 * 1 + 10 * 1 + 10 * 1) = 30
    norm_num
  have hvar : varDeptRelayoutCost witnessInstance suboptimalWitnessSol = 30 := by
    change (∑ t ∈ Finset.univ.filter (fun t : Fin 2 ↦ 0 < t.val), ∑ i ∈ Finset.univ,
      ∑ r : Axis, witnessInstance.varRelayoutCost t i *
        suboptimalWitnessSol.centerShift t i r) = 30
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.val_one, Nat.one_pos,
      Fin.sum_univ_three, sum_axis]
    change 0 + ((2 * 2 + 2 * 0) + (2 * 5 + 2 * 5) + (2 * 2 + 2 * 1)) = 30
    norm_num
  have hzone : zoneRelayoutCost witnessInstance suboptimalWitnessSol = 80 := by
    change (∑ t ∈ Finset.univ.filter (fun t : Fin 2 ↦ 0 < t.val), ∑ k : Fin 2,
      ∑ r : CardinalDir, witnessInstance.zoneMoveCost t k *
        suboptimalWitnessSol.zoneBoundReloc t k r) = 80
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, Fin.val_one, Nat.one_pos,
      Fin.sum_univ_two, sum_cardinalDir]
    change 0 + ((20 * 1 + 20 * 0 + 20 * 0 + 20 * 0) +
      (20 * 1 + 20 * 1 + 20 * 0 + 20 * 1)) = 80
    norm_num
  rw [totalCost_def, hmh, hfix, hvar, hzone]
  norm_num

/-- `witnessSolution` belongs to the `ZDFLP(U₁(0, 0))` subproblem around `suboptimalWitnessSol`
and strictly lowers `totalCost` (`442 < 460`). -/
theorem witness_improves_suboptimal_in_U1 :
    ReducedFeasible witnessInstance (neighborhoodU1 0 0) suboptimalWitnessSol witnessSolution ∧
      totalCost witnessInstance witnessSolution <
        totalCost witnessInstance suboptimalWitnessSol := by
  have hbase := witness_isWellFormed_and_isFeasibleExactArea
  refine ⟨⟨hbase.2.2.2.1, ?_⟩, ?_⟩
  · refine ⟨?_, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    intro i j t r hnot
    fin_cases t
    · fin_cases i <;> fin_cases j <;> cases r
      all_goals
        first
        | exact absurd (Or.inl ⟨_, by decide, _, Or.inl rfl⟩) hnot
        | exact absurd (Or.inl ⟨_, by decide, _, Or.inr rfl⟩) hnot
        | rfl
    · fin_cases i <;> fin_cases j <;> cases r <;> rfl
  · rw [witness_totalCost_eq, suboptimalWitness_totalCost_eq]
    norm_num

/-- Concrete discrepancy counterexample on `witnessInstance` comparing the literal Algorithm 2
pseudocode (`S ← S_U` leaving `S*` unchanged, and `K ← mod(K + 1, 4) + 1`) against the repaired
`innerUpdate` and `outerEndUpdate` on the improving `U₁(0, 0)` move from `suboptimalWitnessSol`
to `witnessSolution`. -/
theorem exists_literal_best_suboptimal :
    let st₀ : VNSState 2 2 3 := ⟨suboptimalWitnessSol, suboptimalWitnessSol, 1, 1⟩
    let stLit := literalInnerUpdate witnessInstance st₀ witnessSolution
    let stLitEnd := literalOuterEndUpdate { stLit with noUpdate := 1 }
    let stRep := innerUpdate witnessInstance st₀ witnessSolution
    IsValidVNSState witnessInstance st₀ ∧
      ReducedFeasible witnessInstance (neighborhoodU1 0 0) st₀.cur witnessSolution ∧
      totalCost witnessInstance witnessSolution < totalCost witnessInstance st₀.best ∧
      stLit.best = suboptimalWitnessSol ∧
      totalCost witnessInstance witnessSolution < totalCost witnessInstance stLit.best ∧
      stLitEnd.cur = suboptimalWitnessSol ∧
      stLitEnd.nbhd = 3 ∧
      stRep.best = witnessSolution ∧
      totalCost witnessInstance stRep.best < totalCost witnessInstance st₀.best := by
  intro st₀ stLit stLitEnd stRep
  have hst0 : IsValidVNSState witnessInstance st₀ :=
    ⟨suboptimalWitness_isFeasibleExactArea.2, suboptimalWitness_isFeasibleExactArea.2,
      le_rfl, by decide, by decide⟩
  have himp := witness_improves_suboptimal_in_U1
  have hlt : totalCost witnessInstance witnessSolution < totalCost witnessInstance st₀.best :=
    himp.2
  have hlitBest : stLit.best = suboptimalWitnessSol :=
    literalInnerUpdate_best_unchanged witnessInstance st₀ witnessSolution
  have hlitEndCur : stLitEnd.cur = suboptimalWitnessSol := by
    dsimp only [stLitEnd, literalOuterEndUpdate]
    split_ifs with h
    · exact hlitBest
    · exact absurd (by decide : 0 < 1) h
  have hlitEndNbhd : stLitEnd.nbhd = 3 := by
    have hnb : stLit.nbhd = 1 := by
      dsimp only [stLit, literalInnerUpdate]
      split_ifs <;> rfl
    dsimp only [stLitEnd, literalOuterEndUpdate]
    split_ifs with h
    · dsimp only; rw [hnb]; decide
    · exact absurd (by decide : 0 < 1) h
  have hrepBest : stRep.best = witnessSolution := by
    dsimp only [stRep, innerUpdate]
    split_ifs; rfl
  exact ⟨hst0, himp.1, hlt, hlitBest, by rw [hlitBest]; exact hlt, hlitEndCur, hlitEndNbhd,
    hrepBest, by rw [hrepBest]; exact hlt⟩

/-- Section 5 benchmark remark bound: in any transition period `t > 0` and zone `k`, since each
of the four cardinal boundaries (`east`, `west`, `south`, `north`) has binary relocation indicator
`o_{kt}^r ∈ {0, 1}`, the zone's relayout cost is at most `4 * B_{kt}`. -/
theorem zoneRelayoutCost_zone_period_le_four_mul {T K D Δ : ℕ}
    {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hwf : IsWellFormedInstance inst) (hfeas : IsFeasible inst sol)
    (t : Fin T) (k : Fin K) :
    ∑ r : CardinalDir, inst.zoneMoveCost t k * sol.zoneBoundReloc t k r ≤
      4 * inst.zoneMoveCost t k := by
  have hB : 0 ≤ inst.zoneMoveCost t k := hwf.2.2.2.2.2.2.1 t k
  have hle : ∀ r : CardinalDir,
      inst.zoneMoveCost t k * sol.zoneBoundReloc t k r ≤ inst.zoneMoveCost t k := fun r ↦ by
    have hr := (hfeas.1.2.2.2.2.2 t k r).le_one
    nlinarith
  rw [sum_cardinalDir]
  linarith [hle .east, hle .west, hle .south, hle .north]

/-- Total zone-boundary relayout cost across all transition periods and zones is bounded by
`4 * ∑_{t > 0, k} B_{kt}`. -/
theorem zoneRelayoutCost_le_four_sum {T K D Δ : ℕ}
    {inst : ZDFLPInstance T K D Δ} {sol : ZDFLPSolution T K D}
    (hwf : IsWellFormedInstance inst) (hfeas : IsFeasible inst sol) :
    zoneRelayoutCost inst sol ≤
      4 * ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ 0 < t.val), ∑ k : Fin K,
        inst.zoneMoveCost t k := by
  change (∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ 0 < t.val), ∑ k : Fin K,
    ∑ r : CardinalDir, inst.zoneMoveCost t k * sol.zoneBoundReloc t k r) ≤
    4 * ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ 0 < t.val), ∑ k : Fin K,
      inst.zoneMoveCost t k
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ zoneRelayoutCost_zone_period_le_four_mul hwf hfeas t k

/-- Partial zone-precedence fixing remark: in a 4-zone facility (`Fin 4`), fixing
`γ_{01}^x = 1`, `γ_{32}^x = 1`, `γ_{03}^y = 1`, and `γ_{12}^y = 1` separates the upper
row (`0 <ₓ 1`) from the lower row (`3 <ₓ 2`) along the `y`-axis while allowing all other
zone boundaries and orientations to vary freely. -/
theorem partialZoneFixing_spine_separation {T D Δ : ℕ}
    {inst : ZDFLPInstance T 4 D Δ} {sol : ZDFLPSolution T 4 D}
    (hz : ZoneNonOverlap inst sol) (t : Fin T)
    (h01 : sol.zonePrec t 0 1 .x = 1) (h32 : sol.zonePrec t 3 2 .x = 1)
    (h03 : sol.zonePrec t 0 3 .y = 1) (h12 : sol.zonePrec t 1 2 .y = 1) :
    sol.zoneBound t 0 .east ≤ sol.zoneBound t 1 .west ∧
      sol.zoneBound t 3 .east ≤ sol.zoneBound t 2 .west ∧
      sol.zoneBound t 0 .north ≤ sol.zoneBound t 3 .south ∧
      sol.zoneBound t 1 .north ≤ sol.zoneBound t 2 .south := by
  have hx01 := hz.2.2.1 t 0 1 (by decide)
  have hx32 := hz.2.2.1 t 3 2 (by decide)
  have hy03 := hz.2.2.2.2.1 t 0 3 (by decide)
  have hy12 := hz.2.2.2.2.1 t 1 2 (by decide)
  rw [h01, sub_self, mul_zero, add_zero] at hx01
  rw [h32, sub_self, mul_zero, add_zero] at hx32
  rw [h03, sub_self, mul_zero, add_zero] at hy03
  rw [h12, sub_self, mul_zero, add_zero] at hy12
  exact ⟨hx01, hx32, hy03, hy12⟩

end WitnessesAndDiscrepancies

end Papers.arxiv_2309_02453
