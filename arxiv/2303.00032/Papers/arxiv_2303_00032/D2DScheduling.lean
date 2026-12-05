module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed S. Al-Abiad, Md. Zoheb Hassan, Md.
   Jahangir Hossain, "Decentralized Model Dissemination Empowered Federated Learning in mmWave
   Aerial-Terrestrial Integrated Networks", arXiv:2303.00032 (v1),
   https://arxiv.org/abs/2303.00032v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00032.Scheduling

/-!
# D2D Relay Conflict Graph, Theorem 3, and Idle-Time Counterexamples

Formalization of the D2D relay conflict graph for subproblem `P2`, matching equivalence,
cardinality bound, repaired energy-saving MWIS equivalence for Theorem 3, genuine-carrier
counterexamples to rate-only D2D weighting and the literal idle-time sign in `C6`, and joint
satisfiability of the diagram-consistent relay idle bound from `arXiv:2303.00032v1` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2303_00032.d2dConflictGraph`,
  `Papers.arxiv_2303_00032.d2dConflictGraph_adj_iff_cases`,
  `Papers.arxiv_2303_00032.isIndepSet_d2dConflictGraph_iff`,
  `Papers.arxiv_2303_00032.d2d_indepSet_iff_isFeasibleP2Schedule`,
  `Papers.arxiv_2303_00032.card_le_min_of_isIndepSet_d2dConflictGraph`.
* `Papers.arxiv_2303_00032.d2dSourceRateWeight`,
  `Papers.arxiv_2303_00032.d2dRepairedWeight`,
  `Papers.arxiv_2303_00032.p2_energy_min_iff_repaired_mwis_max`,
  `Papers.arxiv_2303_00032.p2_feasible_energy_min_iff_repaired_mwis_max`,
  `Papers.arxiv_2303_00032.empty_d2d_strict_min_energy_of_pos`.
* `Papers.arxiv_2303_00032.d2d_rate_weight_suboptimal_counterexample`,
  `Papers.arxiv_2303_00032.not_le_sourceIdleTime_of_pos`,
  `Papers.arxiv_2303_00032.eq_empty_of_satisfiesLiteralSourceIdleBound`,
  `Papers.arxiv_2303_00032.relayIdleTime_jointly_satisfiable`,
  `Papers.arxiv_2303_00032.p0_schedule_jointly_satisfiable`.

## Source correspondence

From `UAV_V5_archived.tex` (`arXiv:2303.00032v1`):

* Section V-B (D2D conflict graph and Theorem 3, lines 724--738): `d2dConflictGraph`,
  `d2dConflictGraph_adj_iff_cases`, `d2d_indepSet_iff_isFeasibleP2Schedule`,
  `card_le_min_of_isIndepSet_d2dConflictGraph`, `d2dSourceRateWeight`, `d2dRepairedWeight`,
  `p2_energy_min_iff_repaired_mwis_max`, `p2_feasible_energy_min_iff_repaired_mwis_max`,
  `empty_d2d_strict_min_energy_of_pos`, `d2d_rate_weight_suboptimal_counterexample`.
* Section II-B (line 308, `Timev2.pdf`) and Section IV-B (`C6`, line 650):
  `not_le_sourceIdleTime_of_pos`, `eq_empty_of_satisfiesLiteralSourceIdleBound`,
  `relayIdleTime_jointly_satisfiable`, `p0_schedule_jointly_satisfiable`.

## Formalization notes

* Section II-B (line 308) and Section IV-B (`C6`, line 650): `sourceIdleTime` is non-positive
  whenever `0 < s` and `0 < Rmin ≤ RuBar`, forcing `Δ = ∅` under `SatisfiesLiteralSourceIdleBound`
  (`eq_empty_of_satisfiesLiteralSourceIdleBound`); `relayIdleTime` matches `Timev2.pdf` and admits
  nonempty feasible `P2` and `P0` schedules (`relayIdleTime_jointly_satisfiable`,
  `p0_schedule_jointly_satisfiable`).
* Section V-B (Theorem 3, lines 734--737): unconstrained D2D energy minimization over positive
  incremental user energies selects `Δ = ∅` (`empty_d2d_strict_min_energy_of_pos`), vertex weight
  `d2dSourceRateWeight` (`r`) does not minimize either two-hop or single-hop D2D energy
  (`d2d_rate_weight_suboptimal_counterexample`), and `d2dRepairedWeight` establishes exact
  equivalence with `P2` energy minimization among fixed-size feasible D2D matchings
  (`p2_feasible_energy_min_iff_repaired_mwis_max`).
-/

public section

namespace Papers.arxiv_2303_00032

open scoped BigOperators

variable {U : Type*}

/-! ### Section V-B: D2D Conflict Graph, Theorem 3, and Counterexamples -/

/-- D2D conflict graph on `(relay, nonLosUD)` pairs `U × U`: two distinct pairs are adjacent when
they target the same non-LOS user device or employ the same relay. -/
def d2dConflictGraph (U : Type*) : SimpleGraph (U × U) where
  Adj e e' := e ≠ e' ∧ (e.2 = e'.2 ∨ e.1 = e'.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem d2dConflictGraph_adj (e e' : U × U) :
    (d2dConflictGraph U).Adj e e' ↔ e ≠ e' ∧ (e.2 = e'.2 ∨ e.1 = e'.1) := by rfl

/-- Equivalence between `d2dConflictGraph` adjacency and `(e.1 ≠ e'.1 ∧ e.2 = e'.2) ∨
(e.2 ≠ e'.2 ∧ e.1 = e'.1)`. -/
theorem d2dConflictGraph_adj_iff_cases (e e' : U × U) :
    (d2dConflictGraph U).Adj e e' ↔ (e.1 ≠ e'.1 ∧ e.2 = e'.2) ∨ (e.2 ≠ e'.2 ∧ e.1 = e'.1) := by
  rw [d2dConflictGraph_adj]
  exact ⟨fun ⟨hne, h⟩ ↦ h.imp (fun h2 ↦ ⟨fun h1 ↦ hne (Prod.ext h1 h2), h2⟩)
      (fun h1 ↦ ⟨fun h2 ↦ hne (Prod.ext h1 h2), h1⟩),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨fun heq ↦ h1 (congrArg Prod.fst heq), Or.inl h2⟩)
      (fun ⟨h2, h1⟩ ↦ ⟨fun heq ↦ h2 (congrArg Prod.snd heq), Or.inr h1⟩)⟩

/-- Decidable adjacency relation on `d2dConflictGraph U`. -/
instance instDecidableRelD2DConflictGraphAdj [DecidableEq U] :
    DecidableRel (d2dConflictGraph U).Adj :=
  fun e e' ↦ decidable_of_iff' _ (d2dConflictGraph_adj e e')

/-- Independent sets in `d2dConflictGraph U` are exactly one-to-one relay--user matchings. -/
theorem isIndepSet_d2dConflictGraph_iff {Δ : Finset (U × U)} :
    (d2dConflictGraph U).IsIndepSet (Δ : Set (U × U)) ↔
      (∀ e ∈ Δ, ∀ e' ∈ Δ, e.2 = e'.2 → e = e') ∧ (∀ e ∈ Δ, ∀ e' ∈ Δ, e.1 = e'.1 → e = e') := by
  rw [SimpleGraph.isIndepSet_iff]
  refine ⟨fun hInd ↦ ⟨fun e he e' he' h2 ↦ ?_, fun e he e' he' h1 ↦ ?_⟩,
    fun ⟨h2, h1⟩ e he e' he' hne ⟨_, h⟩ ↦ h.elim (hne ∘ h2 e he e' he') (hne ∘ h1 e he e' he')⟩
  · by_contra hne; exact hInd he he' hne ⟨hne, Or.inl h2⟩
  · by_contra hne; exact hInd he he' hne ⟨hne, Or.inr h1⟩

/-- Exact equivalence between independent sets supported on coverage-zone (`Zcov e.1`) and
idle-time-admissible D2D pairs and feasible D2D schedules satisfying all relay matching and timing
constraints. -/
theorem d2d_indepSet_iff_isFeasibleP2Schedule {Ulos Urelay Unon : Finset U}
    (hRelay : Urelay ⊆ Ulos) (hDisj : Disjoint Ulos Unon) (Zcov : U → Finset U)
    {s : ℝ} {R_d2d : U → U → ℝ} {R_relay : U → ℝ} {Rmin : ℝ}
    (hDur : ∀ uBar ∈ Ulos, 0 ≤ txDuration s (R_relay uBar)) (Δ : Finset (U × U)) :
    ((Δ : Set (U × U)) ⊆
        {e | e.1 ∈ Urelay ∧ e.2 ∈ Unon ∧ e.2 ∈ Zcov e.1 ∧
          relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1) ≤ relayIdleTime s (R_relay e.1) Rmin} ∧
      (d2dConflictGraph U).IsIndepSet (Δ : Set (U × U))) ↔
      (IsFeasibleP2Schedule Ulos Δ s R_d2d R_relay Rmin ∧
        ∀ e ∈ Δ, e.1 ∈ Urelay ∧ e.2 ∈ Unon ∧ e.2 ∈ Zcov e.1) := by
  rw [isFeasibleP2Schedule_def, isConflictFreeD2DSchedule_iff, isIndepSet_d2dConflictGraph_iff,
    satisfiesRelayIdleBound_iff, Set.subset_def]
  simp only [Finset.mem_coe, Set.mem_ofPred]
  constructor
  · rintro ⟨hSub, h2, h1⟩
    have hIdle : SatisfiesRelayIdleBound Δ s R_d2d R_relay Rmin :=
      satisfiesRelayIdleBound_iff.2 fun e he ↦ (hSub e he).2.2.2
    refine ⟨⟨⟨fun e he ↦ hRelay (hSub e he).1,
        fun e he ↦ Finset.disjoint_right.1 hDisj (hSub e he).2.1, h2, h1⟩,
      satisfiesRelaySlotBound_of_satisfiesRelayIdleBound hIdle
        (fun e he ↦ hDur e.1 (hRelay (hSub e he).1)), satisfiesRelayIdleBound_iff.1 hIdle⟩,
      fun e he ↦ ⟨(hSub e he).1, (hSub e he).2.1, (hSub e he).2.2.1⟩⟩
  · rintro ⟨⟨⟨_, _, h2, h1⟩, _, hIdle⟩, hMem⟩
    exact ⟨fun e he ↦ ⟨(hMem e he).1, (hMem e he).2.1, (hMem e he).2.2, hIdle e he⟩, h2, h1⟩

/-- Every independent set `Δ` of `d2dConflictGraph U` drawn from `Urelay × Unon` has cardinality
at most `min Urelay.card Unon.card`. -/
theorem card_le_min_of_isIndepSet_d2dConflictGraph {Urelay Unon : Finset U} {Δ : Finset (U × U)}
    (hMem : ∀ e ∈ Δ, e.1 ∈ Urelay ∧ e.2 ∈ Unon)
    (hInd : (d2dConflictGraph U).IsIndepSet (Δ : Set (U × U))) :
    Δ.card ≤ min Urelay.card Unon.card := by
  obtain ⟨hInj2, hInj1⟩ := isIndepSet_d2dConflictGraph_iff.1 hInd
  exact le_min
    (Finset.card_le_card_of_injOn Prod.fst (fun e he ↦ (hMem e he).1)
      (fun e he e' he' h ↦ hInj1 e he e' he' h))
    (Finset.card_le_card_of_injOn Prod.snd (fun e he ↦ (hMem e he).2)
      (fun e he e' he' h ↦ hInj2 e he e' he' h))

/-- Rate-based D2D vertex weight assigning each `(relay, nonLosUD)` pair its D2D link rate. -/
def d2dSourceRateWeight (R_d2d : U → U → ℝ) (e : U × U) : ℝ := R_d2d e.1 e.2

theorem d2dSourceRateWeight_def (R_d2d : U → U → ℝ) (e : U × U) :
    d2dSourceRateWeight R_d2d e = R_d2d e.1 e.2 := by rfl

/-- Repaired energy-saving MWIS weight `M - udTotalEnergy T (Ecomp e.2) (commEnergy (p e.2)
(relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))` for D2D relay scheduling. -/
noncomputable def d2dRepairedWeight (M T s : ℝ) (Ecomp p : U → ℝ) (R_d2d : U → U → ℝ)
    (R_relay : U → ℝ) (e : U × U) : ℝ :=
  M - udTotalEnergy T (Ecomp e.2)
    (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))

theorem d2dRepairedWeight_def (M T s : ℝ) (Ecomp p : U → ℝ) (R_d2d : U → U → ℝ) (R_relay : U → ℝ)
    (e : U × U) :
    d2dRepairedWeight M T s Ecomp p R_d2d R_relay e =
      M - udTotalEnergy T (Ecomp e.2)
        (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1))) := by rfl

/-- Among `m`-element feasible D2D independent sets, minimizing total network energy is strictly
equivalent to maximizing the sum of repaired energy-saving weights `d2dRepairedWeight`. -/
theorem p2_energy_min_iff_repaired_mwis_max (M Efixed T s : ℝ) (feasD2D : Set (U × U)) (m : ℕ)
    (Ecomp p : U → ℝ) (R_d2d : U → U → ℝ) (R_relay : U → ℝ) (Δ : Finset (U × U)) :
    ((Δ : Set (U × U)) ⊆ feasD2D ∧ (d2dConflictGraph U).IsNIndepSet m Δ ∧
        ∀ Δ' : Finset (U × U), (Δ' : Set (U × U)) ⊆ feasD2D →
          (d2dConflictGraph U).IsNIndepSet m Δ' →
          Efixed + (∑ e ∈ Δ, udTotalEnergy T (Ecomp e.2)
              (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))) ≤
            Efixed + (∑ e ∈ Δ', udTotalEnergy T (Ecomp e.2)
              (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1))))) ↔
      ((Δ : Set (U × U)) ⊆ feasD2D ∧ (d2dConflictGraph U).IsNIndepSet m Δ ∧
        ∀ Δ' : Finset (U × U), (Δ' : Set (U × U)) ⊆ feasD2D →
          (d2dConflictGraph U).IsNIndepSet m Δ' →
          (∑ e ∈ Δ', d2dRepairedWeight M T s Ecomp p R_d2d R_relay e) ≤
            (∑ e ∈ Δ, d2dRepairedWeight M T s Ecomp p R_d2d R_relay e)) := by
  refine and_congr_right fun _ ↦ and_congr_right fun hΔ ↦ forall_congr' fun Δ' ↦ ?_
  refine imp_congr_right fun _ ↦ imp_congr_right fun hΔ' ↦ ?_
  simp only [d2dRepairedWeight_def, Finset.sum_sub_distrib, Finset.sum_const, hΔ.card_eq,
    hΔ'.card_eq, nsmul_eq_mul]
  constructor <;> intro h <;> linarith

/-- Among `m`-element D2D relay schedules drawn from coverage-zone pairs `Urelay × Unon` satisfying
`IsFeasibleP2Schedule`, minimizing D2D energy over fixed `Efixed` is strictly equivalent to
maximizing `∑ e ∈ Δ, d2dRepairedWeight M T s Ecomp p R_d2d R_relay e` over `m`-element independent
sets of `d2dConflictGraph U` on the admissible relay-user subgraph. -/
theorem p2_feasible_energy_min_iff_repaired_mwis_max (M Efixed T s : ℝ)
    {Ulos Urelay Unon : Finset U} (hRelay : Urelay ⊆ Ulos) (hDisj : Disjoint Ulos Unon)
    (Zcov : U → Finset U) (R_d2d : U → U → ℝ) (R_relay : U → ℝ) (Rmin : ℝ)
    (hDur : ∀ uBar ∈ Ulos, 0 ≤ txDuration s (R_relay uBar)) (m : ℕ) (Ecomp p : U → ℝ)
    (Δ : Finset (U × U)) :
    (IsFeasibleP2Schedule Ulos Δ s R_d2d R_relay Rmin ∧
        (∀ e ∈ Δ, e.1 ∈ Urelay ∧ e.2 ∈ Unon ∧ e.2 ∈ Zcov e.1) ∧ Δ.card = m ∧
        ∀ Δ' : Finset (U × U), IsFeasibleP2Schedule Ulos Δ' s R_d2d R_relay Rmin →
          (∀ e ∈ Δ', e.1 ∈ Urelay ∧ e.2 ∈ Unon ∧ e.2 ∈ Zcov e.1) → Δ'.card = m →
          Efixed + (∑ e ∈ Δ, udTotalEnergy T (Ecomp e.2)
              (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))) ≤
            Efixed + (∑ e ∈ Δ', udTotalEnergy T (Ecomp e.2)
              (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1))))) ↔
      ((Δ : Set (U × U)) ⊆
          {e | e.1 ∈ Urelay ∧ e.2 ∈ Unon ∧ e.2 ∈ Zcov e.1 ∧
            relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1) ≤
              relayIdleTime s (R_relay e.1) Rmin} ∧
        (d2dConflictGraph U).IsNIndepSet m Δ ∧
        ∀ Δ' : Finset (U × U),
          (Δ' : Set (U × U)) ⊆
            {e | e.1 ∈ Urelay ∧ e.2 ∈ Unon ∧ e.2 ∈ Zcov e.1 ∧
              relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1) ≤
                relayIdleTime s (R_relay e.1) Rmin} →
          (d2dConflictGraph U).IsNIndepSet m Δ' →
          (∑ e ∈ Δ', d2dRepairedWeight M T s Ecomp p R_d2d R_relay e) ≤
            (∑ e ∈ Δ, d2dRepairedWeight M T s Ecomp p R_d2d R_relay e)) := by
  let feas : Set (U × U) :=
    {e | e.1 ∈ Urelay ∧ e.2 ∈ Unon ∧ e.2 ∈ Zcov e.1 ∧
      relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1) ≤ relayIdleTime s (R_relay e.1) Rmin}
  have hconv : ∀ A : Finset (U × U),
      (IsFeasibleP2Schedule Ulos A s R_d2d R_relay Rmin ∧
          (∀ e ∈ A, e.1 ∈ Urelay ∧ e.2 ∈ Unon ∧ e.2 ∈ Zcov e.1) ∧ A.card = m) ↔
        ((A : Set (U × U)) ⊆ feas ∧ (d2dConflictGraph U).IsNIndepSet m A) := by
    intro A
    rw [← and_assoc, ← d2d_indepSet_iff_isFeasibleP2Schedule hRelay hDisj Zcov hDur A,
      SimpleGraph.isNIndepSet_iff]
    exact ⟨fun ⟨⟨hSub, hInd⟩, hCard⟩ ↦ ⟨hSub, hInd, hCard⟩,
      fun ⟨hSub, hInd, hCard⟩ ↦ ⟨⟨hSub, hInd⟩, hCard⟩⟩
  have hAll :
      (∀ Δ' : Finset (U × U), IsFeasibleP2Schedule Ulos Δ' s R_d2d R_relay Rmin →
          (∀ e ∈ Δ', e.1 ∈ Urelay ∧ e.2 ∈ Unon ∧ e.2 ∈ Zcov e.1) → Δ'.card = m →
          Efixed + (∑ e ∈ Δ, udTotalEnergy T (Ecomp e.2)
              (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))) ≤
            Efixed + (∑ e ∈ Δ', udTotalEnergy T (Ecomp e.2)
              (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1))))) ↔
        (∀ Δ' : Finset (U × U), (Δ' : Set (U × U)) ⊆ feas →
          (d2dConflictGraph U).IsNIndepSet m Δ' →
          Efixed + (∑ e ∈ Δ, udTotalEnergy T (Ecomp e.2)
              (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))) ≤
            Efixed + (∑ e ∈ Δ', udTotalEnergy T (Ecomp e.2)
              (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1))))) := by
    refine forall_congr' fun Δ' ↦ ?_
    simpa only [and_imp] using imp_congr_left (hconv Δ')
  have hsplit :
      (IsFeasibleP2Schedule Ulos Δ s R_d2d R_relay Rmin ∧
          (∀ e ∈ Δ, e.1 ∈ Urelay ∧ e.2 ∈ Unon ∧ e.2 ∈ Zcov e.1) ∧ Δ.card = m ∧
          ∀ Δ' : Finset (U × U), IsFeasibleP2Schedule Ulos Δ' s R_d2d R_relay Rmin →
            (∀ e ∈ Δ', e.1 ∈ Urelay ∧ e.2 ∈ Unon ∧ e.2 ∈ Zcov e.1) → Δ'.card = m →
            Efixed + (∑ e ∈ Δ, udTotalEnergy T (Ecomp e.2)
                (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))) ≤
              Efixed + (∑ e ∈ Δ', udTotalEnergy T (Ecomp e.2)
                (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1))))) ↔
        ((IsFeasibleP2Schedule Ulos Δ s R_d2d R_relay Rmin ∧
            (∀ e ∈ Δ, e.1 ∈ Urelay ∧ e.2 ∈ Unon ∧ e.2 ∈ Zcov e.1) ∧ Δ.card = m) ∧
          ∀ Δ' : Finset (U × U), IsFeasibleP2Schedule Ulos Δ' s R_d2d R_relay Rmin →
            (∀ e ∈ Δ', e.1 ∈ Urelay ∧ e.2 ∈ Unon ∧ e.2 ∈ Zcov e.1) → Δ'.card = m →
            Efixed + (∑ e ∈ Δ, udTotalEnergy T (Ecomp e.2)
                (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))) ≤
              Efixed + (∑ e ∈ Δ', udTotalEnergy T (Ecomp e.2)
                (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1))))) :=
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  calc
    _ ↔ _ := hsplit
    _ ↔ ((Δ : Set (U × U)) ⊆ feas ∧ (d2dConflictGraph U).IsNIndepSet m Δ) ∧
          ∀ Δ' : Finset (U × U), (Δ' : Set (U × U)) ⊆ feas →
            (d2dConflictGraph U).IsNIndepSet m Δ' →
            Efixed + (∑ e ∈ Δ, udTotalEnergy T (Ecomp e.2)
                (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))) ≤
              Efixed + (∑ e ∈ Δ', udTotalEnergy T (Ecomp e.2)
                (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))) :=
        and_congr (hconv Δ) hAll
    _ ↔ ((Δ : Set (U × U)) ⊆ feas ∧ (d2dConflictGraph U).IsNIndepSet m Δ ∧
          ∀ Δ' : Finset (U × U), (Δ' : Set (U × U)) ⊆ feas →
            (d2dConflictGraph U).IsNIndepSet m Δ' →
            Efixed + (∑ e ∈ Δ, udTotalEnergy T (Ecomp e.2)
                (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))) ≤
              Efixed + (∑ e ∈ Δ', udTotalEnergy T (Ecomp e.2)
                (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1))))) :=
        and_assoc
    _ ↔ _ :=
        p2_energy_min_iff_repaired_mwis_max M Efixed T s feas m Ecomp p R_d2d R_relay Δ

private def counterD2DRate (u v : Fin 5) : ℝ :=
  if (u, v) = (0, 2) then 10
  else if (u, v) = (1, 3) then 1
  else if (u, v) = (0, 3) ∨ (u, v) = (1, 2) then 5
  else 1

private lemma maximal_induce_of_dominating_d2d {α : Type*} {G : SimpleGraph α}
    {V M : Finset α} (hSub : M ⊆ V) (hInd : G.IsIndepSet (M : Set α))
    (hDom : ∀ u ∈ V, u ∈ M ∨ ∃ v ∈ M, G.Adj v u) :
    Maximal (G.induce (V : Set α)).IsIndepSet {x : (V : Set α) | (x : α) ∈ M} := by
  rw [SimpleGraph.isMaximalIndepSet_iff]
  refine ⟨fun x hx y hy hxy ↦ hInd hx hy (Subtype.coe_ne_coe.2 hxy), fun T hT hM x hxT ↦ ?_⟩
  rcases hDom x.1 x.2 with hmem | ⟨v, hv, hadj⟩
  · exact hmem
  · have hne : (⟨v, hSub hv⟩ : (V : Set α)) ≠ x :=
      fun heq ↦ G.ne_of_adj hadj (congrArg Subtype.val heq)
    exact (hT (hM hv) hxT hne hadj).elim

/-- Genuine 5-UD D2D counterexample (`Ulos = {0, 1, 4}` with bottleneck user `4` at rate `1 / 2`,
relay set `Urelay = Ulos \ {4} = {0, 1}` at rate `10`, and non-LOS UDs `Unon = {2, 3}`): with
`Rmin = minScheduledRate Ulos hU R_relay = 1 / 2`, all four relay--UD pairs satisfy coverage,
slot, and relay idle-time bounds, `M₁ = {(0, 2), (1, 3)}` and `M₂ = {(0, 3), (1, 2)}` are maximal
independent sets of the feasible D2D conflict graph, `M₁` achieves strictly larger D2D rate-weight
sum (`11 > 10`), yet `M₂` achieves strictly smaller D2D energy consumption (`8 < 15` for two-hop
D2D+relay user energy, and `4 < 11` for single-hop D2D communication energy). -/
theorem d2d_rate_weight_suboptimal_counterexample :
    ∃ (R_d2d : Fin 5 → Fin 5 → ℝ) (R_relay Ecomp p : Fin 5 → ℝ) (M₁ M₂ : Finset (Fin 5 × Fin 5)),
      let Ulos : Finset (Fin 5) := {0, 1, 4}
      let hU : Ulos.Nonempty := ⟨0, by decide⟩
      let Urelay : Finset (Fin 5) := {0, 1}
      let Unon : Finset (Fin 5) := {2, 3}
      let feas : Finset (Fin 5 × Fin 5) := Urelay ×ˢ Unon
      let Rmin := minScheduledRate Ulos hU R_relay
      let G := (d2dConflictGraph (Fin 5)).induce (feas : Set (Fin 5 × Fin 5))
      let Ed2d := fun e : Fin 5 × Fin 5 ↦
        udTotalEnergy 1 (Ecomp e.2)
          (commEnergy (p e.2) (relayTxDuration 10 (R_d2d e.1 e.2) (R_relay e.1)))
      let Ed2dHop := fun e : Fin 5 × Fin 5 ↦
        commEnergy (p e.2) (txDuration 10 (R_d2d e.1 e.2))
      (∀ u, 0 < R_relay u) ∧ (∀ e ∈ feas, 0 < R_d2d e.1 e.2) ∧
        (∀ u, 0 < Ecomp u) ∧ (∀ u, 0 < p u) ∧
        Urelay = Ulos.erase 4 ∧ R_relay 4 = Rmin ∧ (∀ u ∈ Urelay, Rmin < R_relay u) ∧
        IsFeasibleP2Schedule Ulos M₁ 10 R_d2d R_relay Rmin ∧
        IsFeasibleP2Schedule Ulos M₂ 10 R_d2d R_relay Rmin ∧
        Maximal G.IsIndepSet {x : (feas : Set (Fin 5 × Fin 5)) | (x : Fin 5 × Fin 5) ∈ M₁} ∧
        Maximal G.IsIndepSet {x : (feas : Set (Fin 5 × Fin 5)) | (x : Fin 5 × Fin 5) ∈ M₂} ∧
        (∑ e ∈ M₁, d2dSourceRateWeight R_d2d e) = 11 ∧
        (∑ e ∈ M₂, d2dSourceRateWeight R_d2d e) = 10 ∧
        (∑ e ∈ M₂, d2dSourceRateWeight R_d2d e) < (∑ e ∈ M₁, d2dSourceRateWeight R_d2d e) ∧
        (∑ e ∈ M₁, Ed2d e) = 15 ∧ (∑ e ∈ M₂, Ed2d e) = 8 ∧
        (∑ e ∈ M₂, Ed2d e) < (∑ e ∈ M₁, Ed2d e) ∧
        (∑ e ∈ M₁, Ed2dHop e) = 11 ∧ (∑ e ∈ M₂, Ed2dHop e) = 4 ∧
        (∑ e ∈ M₂, Ed2dHop e) < (∑ e ∈ M₁, Ed2dHop e) := by
  let Ulos : Finset (Fin 5) := {0, 1, 4}
  have hU : Ulos.Nonempty := ⟨0, by decide⟩
  let Urelay : Finset (Fin 5) := {0, 1}
  let Unon : Finset (Fin 5) := {2, 3}
  let R_relay : Fin 5 → ℝ := fun u ↦ if u = 4 then 1 / 2 else 10
  let Ecomp : Fin 5 → ℝ := fun _ ↦ 1
  let p : Fin 5 → ℝ := fun _ ↦ 1
  let M₁ : Finset (Fin 5 × Fin 5) := {(0, 2), (1, 3)}
  let M₂ : Finset (Fin 5 × Fin 5) := {(0, 3), (1, 2)}
  refine ⟨counterD2DRate, R_relay, Ecomp, p, M₁, M₂, ?_⟩
  have hMin : minScheduledRate Ulos hU R_relay = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · simpa [R_relay] using minScheduledRate_le hU R_relay (u := 4) (by decide)
    · rw [le_minScheduledRate_iff]
      intro u _
      fin_cases u <;> norm_num [R_relay]
  have hRelPos : ∀ u : Fin 5, 0 < R_relay u := by
    intro u; fin_cases u <;> norm_num [R_relay]
  have hD2DPos : ∀ e ∈ Urelay ×ˢ Unon, 0 < counterD2DRate e.1 e.2 := by
    intro e he
    rcases Finset.mem_product.1 he with ⟨h1, h2⟩
    simp only [Urelay, Unon, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [h1, h2, counterD2DRate]
  have hFast : ∀ u ∈ Urelay, minScheduledRate Ulos hU R_relay < R_relay u := by
    intro u hu
    rw [hMin]
    simp only [Urelay, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> norm_num [R_relay]
  have hFeas1 :
      IsFeasibleP2Schedule Ulos M₁ 10 counterD2DRate R_relay
        (minScheduledRate Ulos hU R_relay) := by
    rw [hMin, isFeasibleP2Schedule_def, isConflictFreeD2DSchedule_iff, satisfiesRelaySlotBound_iff,
      satisfiesRelayIdleBound_iff]
    refine ⟨by simp [Ulos, M₁], fun e he ↦ ?_, fun e he ↦ ?_⟩ <;>
      (simp only [M₁, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;>
        norm_num [relayTxDuration_def, relayIdleTime_def, txDuration_def, counterD2DRate,
          R_relay])
  have hFeas2 :
      IsFeasibleP2Schedule Ulos M₂ 10 counterD2DRate R_relay
        (minScheduledRate Ulos hU R_relay) := by
    rw [hMin, isFeasibleP2Schedule_def, isConflictFreeD2DSchedule_iff, satisfiesRelaySlotBound_iff,
      satisfiesRelayIdleBound_iff]
    refine ⟨by simp [Ulos, M₂], fun e he ↦ ?_, fun e he ↦ ?_⟩ <;>
      (simp only [M₂, Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;>
        norm_num [relayTxDuration_def, relayIdleTime_def, txDuration_def, counterD2DRate,
          R_relay])
  have hne1 : ((0 : Fin 5), (2 : Fin 5)) ≠ (1, 3) := by decide
  have hne2 : ((0 : Fin 5), (3 : Fin 5)) ≠ (1, 2) := by decide
  have hR1 : (∑ e ∈ M₁, d2dSourceRateWeight counterD2DRate e) = 11 := by
    simp only [M₁, Finset.sum_pair hne1]; norm_num [d2dSourceRateWeight_def, counterD2DRate]
  have hR2 : (∑ e ∈ M₂, d2dSourceRateWeight counterD2DRate e) = 10 := by
    simp only [M₂, Finset.sum_pair hne2]; norm_num [d2dSourceRateWeight_def, counterD2DRate]
  have hE1 : (∑ e ∈ M₁, udTotalEnergy 1 (Ecomp e.2)
      (commEnergy (p e.2) (relayTxDuration 10 (counterD2DRate e.1 e.2) (R_relay e.1)))) = 15 := by
    simp only [M₁, Finset.sum_pair hne1]
    norm_num [udTotalEnergy_def, commEnergy_def, relayTxDuration_def, txDuration_def,
      counterD2DRate, R_relay, Ecomp, p]
  have hE2 : (∑ e ∈ M₂, udTotalEnergy 1 (Ecomp e.2)
      (commEnergy (p e.2) (relayTxDuration 10 (counterD2DRate e.1 e.2) (R_relay e.1)))) = 8 := by
    simp only [M₂, Finset.sum_pair hne2]
    norm_num [udTotalEnergy_def, commEnergy_def, relayTxDuration_def, txDuration_def,
      counterD2DRate, R_relay, Ecomp, p]
  have hHop1 : (∑ e ∈ M₁, commEnergy (p e.2) (txDuration 10 (counterD2DRate e.1 e.2))) = 11 := by
    simp only [M₁, Finset.sum_pair hne1]
    norm_num [commEnergy_def, txDuration_def, counterD2DRate, p]
  have hHop2 : (∑ e ∈ M₂, commEnergy (p e.2) (txDuration 10 (counterD2DRate e.1 e.2))) = 4 := by
    simp only [M₂, Finset.sum_pair hne2]
    norm_num [commEnergy_def, txDuration_def, counterD2DRate, p]
  exact ⟨hRelPos, hD2DPos, fun _ ↦ by norm_num [Ecomp], fun _ ↦ by norm_num [p],
    by decide, by rw [hMin]; norm_num [R_relay], hFast, hFeas1, hFeas2,
    maximal_induce_of_dominating_d2d (by decide) (by decide) (by decide),
    maximal_induce_of_dominating_d2d (by decide) (by decide) (by decide),
    hR1, hR2, by linarith, hE1, hE2, by linarith, hHop1, hHop2, by linarith⟩

/-- For positive payload `s`, positive bottleneck rate `Rmin ≤ RuBar`, and positive D2D rate
`Rd2d`, the literal prose formula `sourceIdleTime s RuBar Rmin` is strictly smaller than
`relayTxDuration s Rd2d RuBar`, making the literal idle-time inequality unsatisfiable. -/
theorem not_le_sourceIdleTime_of_pos {s Rmin RuBar Rd2d : ℝ} (hs : 0 < s) (hRmin : 0 < Rmin)
    (hR : Rmin ≤ RuBar) (hRd2d : 0 < Rd2d) :
    sourceIdleTime s RuBar Rmin < relayTxDuration s Rd2d RuBar := by
  have hle : sourceIdleTime s RuBar Rmin ≤ 0 := by
    rw [sourceIdleTime_eq_neg_relayIdleTime]; linarith [relayIdleTime_nonneg hs.le hRmin hR]
  linarith [relayTxDuration_pos hs hRd2d (lt_of_lt_of_le hRmin hR)]

/-- Under positive payload and positive uplink/D2D rates, no nonempty D2D schedule can satisfy
`SatisfiesLiteralSourceIdleBound` against `minScheduledRate Ulos hU R_relay`. -/
theorem eq_empty_of_satisfiesLiteralSourceIdleBound {Ulos : Finset U} (hU : Ulos.Nonempty)
    {Δ : Finset (U × U)} {s : ℝ} (hs : 0 < s) {R_d2d : U → U → ℝ} {R_relay : U → ℝ}
    (hRelPos : ∀ u ∈ Ulos, 0 < R_relay u)
    (hRelayMem : ∀ e ∈ Δ, e.1 ∈ Ulos ∧ 0 < R_d2d e.1 e.2)
    (hLit : SatisfiesLiteralSourceIdleBound Δ s R_d2d R_relay
      (minScheduledRate Ulos hU R_relay)) : Δ = ∅ := by
  by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have hlt := not_le_sourceIdleTime_of_pos hs (minScheduledRate_pos hU hRelPos)
    (minScheduledRate_le hU R_relay (hRelayMem e he).1) (hRelayMem e he).2
  exact not_le_of_gt hlt (satisfiesLiteralSourceIdleBound_iff.1 hLit e he)

/-- Joint satisfiability of the diagram-consistent `relayIdleTime` formulation on a concrete
3-user ATIN witness where `Rmin = minScheduledRate Ulos hU R_relay`. -/
theorem relayIdleTime_jointly_satisfiable :
    ∃ (Ulos : Finset (Fin 3)) (hU : Ulos.Nonempty) (Δ : Finset (Fin 3 × Fin 3))
      (R_d2d : Fin 3 → Fin 3 → ℝ) (R_relay : Fin 3 → ℝ),
      Δ.Nonempty ∧ (∀ u ∈ Ulos, 0 < R_relay u) ∧ (∀ e ∈ Δ, 0 < R_d2d e.1 e.2) ∧
        IsFeasibleP2Schedule Ulos Δ 1 R_d2d R_relay (minScheduledRate Ulos hU R_relay) := by
  let Ulos : Finset (Fin 3) := {0, 1}
  have hU : Ulos.Nonempty := ⟨0, by decide⟩
  let Δ : Finset (Fin 3 × Fin 3) := {(1, 2)}
  let R_d2d : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 2
  let R_relay : Fin 3 → ℝ := fun u ↦ if u = 0 then 1 else 4
  refine ⟨Ulos, hU, Δ, R_d2d, R_relay, Finset.singleton_nonempty _, ?_,
    fun _ _ ↦ by norm_num [R_d2d], ?_⟩
  · intro u _; fin_cases u <;> norm_num [R_relay]
  · have hMin : minScheduledRate Ulos hU R_relay = 1 := by
      refine le_antisymm (minScheduledRate_le hU R_relay (by decide : (0 : Fin 3) ∈ Ulos)) ?_
      rw [le_minScheduledRate_iff]; intro u _; fin_cases u <;> norm_num [R_relay]
    rw [hMin, isFeasibleP2Schedule_def, isConflictFreeD2DSchedule_iff]
    refine ⟨by simp [Ulos, Δ], ?_, ?_⟩
    · norm_num [satisfiesRelaySlotBound_iff, Δ, relayTxDuration_def, txDuration_def, R_d2d,
        R_relay]
    · norm_num [satisfiesRelayIdleBound_iff, Δ, relayTxDuration_def, relayIdleTime_def,
        txDuration_def, R_d2d, R_relay]

/-- Joint satisfiability of the combined ATIN formulation `IsFeasibleP0Schedule` with both
nonempty uplink association schedule `Γ` and nonempty D2D relay schedule `Δ` on a 2-UAV, 1-RRB,
3-user network, with `R_relay` consistent with the scheduled uplink rates `R_ul` and strictly
positive D2D link rates on `Δ`. -/
theorem p0_schedule_jointly_satisfiable :
    ∃ (Γ : Finset (Fin 2 × Fin 1 × Fin 3)) (Δ : Finset (Fin 3 × Fin 3))
      (R_ul : Fin 2 → Fin 1 → Fin 3 → ℝ) (R_d2d : Fin 3 → Fin 3 → ℝ) (R_relay : Fin 3 → ℝ),
      Γ.Nonempty ∧ Δ.Nonempty ∧
        (∀ v ∈ Γ, R_relay v.2.2 = R_ul v.1 v.2.1 v.2.2) ∧
        (∀ e ∈ Δ, 0 < R_d2d e.1 e.2) ∧
        (∃ hU : (scheduledLosUsers Γ).Nonempty,
          IsFeasibleP0Schedule Γ Δ R_ul 1 1 R_d2d R_relay
            (minScheduledRate (scheduledLosUsers Γ) hU R_relay) 2 5) := by
  let Γ : Finset (Fin 2 × Fin 1 × Fin 3) := {(0, 0, 0), (1, 0, 1)}
  let Δ : Finset (Fin 3 × Fin 3) := {(1, 2)}
  let R_ul : Fin 2 → Fin 1 → Fin 3 → ℝ := fun k _ u ↦
    if k = 0 ∧ u = 0 then 1 else if k = 1 ∧ u = 1 then 4 else 2
  let R_d2d : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 2
  let R_relay : Fin 3 → ℝ := fun u ↦ if u = 0 then 1 else 4
  have hLos : scheduledLosUsers Γ = ({0, 1} : Finset (Fin 3)) := by
    simp [scheduledLosUsers_def, Γ]
  have hU : (scheduledLosUsers Γ).Nonempty := ⟨0, by simp [hLos]⟩
  have hMin : minScheduledRate (scheduledLosUsers Γ) hU R_relay = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [R_relay] using minScheduledRate_le hU R_relay (u := 0) (by simp [hLos])
    · rw [le_minScheduledRate_iff]
      intro u hu
      rw [hLos] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> norm_num [R_relay]
  refine ⟨Γ, Δ, R_ul, R_d2d, R_relay, Finset.insert_nonempty _ _, Finset.singleton_nonempty _,
    ?_, fun _ _ ↦ by norm_num [R_d2d], hU, ?_⟩
  · intro v hv
    simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> norm_num [R_relay, R_ul]
  · rw [isFeasibleP0Schedule_def, hMin, hLos]
    refine ⟨?_, ?_⟩
    · rw [isFeasibleP1Schedule_def]
      refine ⟨by simp [isConflictFreeUplinkSchedule_iff, Γ], ?_, by norm_num⟩
      rw [satisfiesUplinkCoverage_iff]
      intro v hv
      simp only [Γ, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> norm_num [R_ul]
    · rw [isFeasibleP2Schedule_def, isConflictFreeD2DSchedule_iff]
      refine ⟨by simp [Δ], ?_, ?_⟩
      · norm_num [satisfiesRelaySlotBound_iff, Δ, relayTxDuration_def, txDuration_def, R_d2d,
          R_relay]
      · norm_num [satisfiesRelayIdleBound_iff, Δ, relayTxDuration_def, relayIdleTime_def,
          txDuration_def, R_d2d, R_relay]

/-- Unconstrained D2D energy-minimization triviality: when every scheduled D2D pair incurs
strictly positive incremental energy `0 < udTotalEnergy T (Ecomp e.2) (commEnergy (p e.2)
(relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))`, the empty D2D schedule `∅` is feasible
for `P2` and strictly achieves smaller total energy than every nonempty D2D schedule `Δ`,
explaining why Theorem 3 (`p2_feasible_energy_min_iff_repaired_mwis_max`) restricts to
fixed-cardinality `m`-matchings. -/
theorem empty_d2d_strict_min_energy_of_pos (Efixed T s : ℝ) (Ulos : Finset U)
    (R_d2d : U → U → ℝ) (R_relay : U → ℝ) (Rmin : ℝ) (Ecomp p : U → ℝ)
    (hpos : ∀ e : U × U,
      0 < udTotalEnergy T (Ecomp e.2)
        (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))) :
    IsFeasibleP2Schedule Ulos ∅ s R_d2d R_relay Rmin ∧
      ∀ Δ : Finset (U × U), Δ.Nonempty →
        Efixed + (∑ e ∈ (∅ : Finset (U × U)), udTotalEnergy T (Ecomp e.2)
          (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))) <
        Efixed + (∑ e ∈ Δ, udTotalEnergy T (Ecomp e.2)
          (commEnergy (p e.2) (relayTxDuration s (R_d2d e.1 e.2) (R_relay e.1)))) :=
  ⟨by simp [isFeasibleP2Schedule_def, isConflictFreeD2DSchedule_iff],
    fun _ hΔ ↦ by simpa using Finset.sum_pos (fun e _ ↦ hpos e) hΔ⟩

end Papers.arxiv_2303_00032
