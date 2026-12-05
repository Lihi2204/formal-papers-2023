module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Chan, Simon C. Benjamin, "Actis: A
   Strictly Local Union-Find Decoder", arXiv:2305.18534, https://arxiv.org/abs/2305.18534, DOI:
   https://doi.org/10.22331/q-2023-11-14-1183. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18534.BurningPeeling

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# End-to-End Almost-Local Union-Find Decoding Correctness

Composes syndrome validation (`SyndromeValidation.lean`), burning, and peeling
(`BurningPeeling.lean`) on the synchronous Almost-Local Union-Find (ALUF) state machine `alufStep`
(`main.tex`, Sections 3.2.1–3.2.4, Algorithms 1–4) and specializes to the 2D and 3D surface codes
together with Lemma 1 (`lem:leftover`).

## Main definitions

* `Papers.arxiv_2305_18534.ALUFValidRound`: loop invariant at the start of each ALUF syndrome
  validation growth round.

## Main results

* `Papers.arxiv_2305_18534.alufValidRound_init` and `Papers.arxiv_2305_18534.alufStep_done`:
  initial round invariant and terminal fixed-point property.
* `Papers.arxiv_2305_18534.aluf_decodes_correctly`: end-to-end ALUF decoding correctness and
  `O(D · N)` worst-case runtime bound on any indexed decoding graph with degree-`≤ 1` boundary
  nodes and boundary distance `≤ D`.
* `Papers.arxiv_2305_18534.aluf_surfaceCode2D_decodes_correctly` and
  `Papers.arxiv_2305_18534.aluf_surfaceCode3D_decodes_correctly`: specializations to 2D and 3D
  distance-`d` surface codes composing with Lemma 1 (`IsLeftoverDecomp`).
-/

public section

namespace Papers.arxiv_2305_18534

open scoped symmDiff

section EndToEndALUF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: a quiescent `stepMerging` step leaves `support`, `cid`, `pointer`, `anyon`, `defect`,
`active`, and `correction` unchanged. -/
private theorem stepMerging_fields_of_quiescent (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] {s : ALUFState V}
    (hquiesc : ∀ v : V, (stepMerging idg s).busy v = false) :
    (stepMerging idg s).support = s.support ∧
    (stepMerging idg s).cid = s.cid ∧
    (stepMerging idg s).pointer = s.pointer ∧
    (stepMerging idg s).anyon = s.anyon ∧
    (stepMerging idg s).defect = s.defect ∧
    (stepMerging idg s).active = s.active ∧
    (stepMerging idg s).correction = s.correction := by
  have hrel0 : ∀ v : V, relaysAnyon idg s v = false := by
    intro v
    have hb := hquiesc v
    rw [stepMerging_busy, Bool.or_eq_false_iff] at hb
    exact hb.1
  have hbest0 : ∀ v : V, bestLowerNeighbor idg s v = none := by
    intro v
    have hb := hquiesc v
    rw [stepMerging_busy, Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at hb
    exact hb.2
  refine ⟨stepMerging_support idg s, ?_, ?_, ?_,
    stepMerging_defect idg s, stepMerging_active idg s, stepMerging_correction idg s⟩
  · ext v; rw [stepMerging_cid, hbest0 v]
  · ext v; rw [stepMerging_pointer, hbest0 v]
  · ext u
    rw [stepMerging_anyon, hrel0 u]
    have hfilt : (Finset.univ.filter fun v ↦
        relaysAnyon idg s v = true ∧ s.pointer v = some u) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ h
      rw [hrel0 v] at h; cases h.1
    rw [hfilt]
    simp

/-- Helper: a quiescent `stepSyncing` step leaves `active` unchanged. -/
private theorem stepSyncing_active_of_quiescent (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] {s : ALUFState V}
    (hquiesc : ∀ v : V, (stepSyncing idg s).busy v = false) :
    (stepSyncing idg s).active = s.active := by
  ext v
  have hb := hquiesc v
  rw [stepSyncing_busy] at hb
  rw [stepSyncing_active]
  cases ha : s.active v with
  | true => simp
  | false =>
    simp only [ha, Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at hb
    simp only [Bool.false_or, decide_eq_false_iff_not]
    exact hb

/-- Helper: a quiescent `stepPeeling` step leaves `correction` unchanged. -/
private theorem stepPeeling_correction_of_quiescent (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] {s : ALUFState V}
    (hquiesc : ∀ v : V, (stepPeeling idg s).busy v = false) :
    (stepPeeling idg s).correction = s.correction := by
  rw [stepPeeling_correction]
  have hfilt : (Finset.univ.filter fun v ↦ peelsLeaf idg s v = true ∧ s.defect v = true) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _ h
    have hb := hquiesc v
    rw [stepPeeling_busy] at hb
    rw [hb] at h; cases h.1
  rw [hfilt]
  simp

/-- Helper: iterating `alufStep` through an arbitrary-duration stage `st` (`st = .merging`,
`.syncing`, or `.peeling`) reaches quiescence at the first quiescent index `t₀ ≤ B` and exits
`st` on step `t₀ + 1`. -/
private theorem aluf_run_until_quiescent (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] {st : Stage} {s : ALUFState V} (hs : s.stage = st)
    {stepFn : ALUFState V → ALUFState V}
    (hstep_stage : ∀ s', s'.stage = st → stepNodeForStage idg s' = stepFn s')
    (hpres_stage : ∀ s', (stepFn s').stage = s'.stage)
    {B : ℕ} (hterm : ∃ t ≤ B, ∀ v : V, (stepFn (stepFn^[t] s)).busy v = false) :
    ∃ t₀ ≤ B,
      (∀ v : V, (stepFn (stepFn^[t₀] s)).busy v = false) ∧
      (alufStep idg)^[t₀ + 1] s =
        { stepFn (stepFn^[t₀] s) with
          stage := advanceAlmostLocalController (stepFn (stepFn^[t₀] s)) } := by
  classical
  have hex : ∃ t : ℕ, ∀ v : V, (stepFn (stepFn^[t] s)).busy v = false := by
    obtain ⟨t, _, ht⟩ := hterm; exact ⟨t, ht⟩
  let t₀ := Nat.find hex
  have ht₀_spec : ∀ v : V, (stepFn (stepFn^[t₀] s)).busy v = false := Nat.find_spec hex
  have ht₀_le : t₀ ≤ B := by
    obtain ⟨t, htB, ht⟩ := hterm
    exact le_trans (Nat.find_min' hex ht) htB
  have hiter_stage : ∀ k : ℕ, (stepFn^[k] s).stage = st := by
    intro k; induction k with
    | zero => exact hs
    | succ k ih => rw [Function.iterate_succ_apply', hpres_stage, ih]
  have hprefix : ∀ k ≤ t₀, (alufStep idg)^[k] s = stepFn^[k] s := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < t₀ := by omega
      have hnotq : ¬ ∀ v : V, (stepFn (stepFn^[k] s)).busy v = false := Nat.find_min hex hk_lt
      rw [Function.iterate_succ_apply', ih (by omega), alufStep_eq, hstep_stage _ (hiter_stage k)]
      dsimp only
      rw [advanceAlmostLocalController_eq]
      simp only [hnotq, ↓reduceIte, Function.iterate_succ_apply']
  refine ⟨t₀, ht₀_le, ht₀_spec, ?_⟩
  rw [Function.iterate_succ_apply', hprefix t₀ le_rfl, alufStep_eq, hstep_stage _ (hiter_stage t₀)]

/-- Round-entry invariant at the start of syndrome validation growth round `r`. -/
structure ALUFValidRound (idg : IndexedDecodingGraph V) (S : Finset V) (r : ℕ)
    (s : ALUFState V) : Prop where
  /-- Controller is in stage `.growing`. -/
  stage_eq : s.stage = .growing
  /-- Edge support equals the `r`-th iterate of abstract `growthRoundSupport`. -/
  support_eq : s.support = (growthRoundSupport idg S)^[r] (fun _ ↦ .zero)
  /-- Active flags match Lemma 2 cluster activity. -/
  active_iff : ∀ v : V, s.active v = true ↔
    ClusterActive idg.toDecodingGraph S (clusterSubgraph idg s.support v)
  /-- Pointer invariant holds. -/
  pointer_valid : PointerValid idg s.support s.cid s.pointer
  /-- Anyon parity invariant holds on boundary-free clusters. -/
  anyon_valid : AnyonParityValid idg S s
  /-- Defect flags equal initial syndrome membership. -/
  defect_eq : ∀ v : V, s.defect v = decide (v ∈ S)
  /-- Correction edge set is still empty. -/
  correction_eq : s.correction = ∅

/-- Helper: `stepMerging` quiescence depends only on `support`, `cid`, and `anyon`. -/
private theorem stepMerging_quiescent_of_eq (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] {s₁ s₂ : ALUFState V}
    (hq : ∀ v : V, (stepMerging idg s₁).busy v = false)
    (hsup : s₂.support = s₁.support) (hcid : s₂.cid = s₁.cid) (hany : s₂.anyon = s₁.anyon) :
    ∀ v : V, (stepMerging idg s₂).busy v = false := by
  intro v
  have h1 := hq v
  rw [stepMerging_busy, Bool.or_eq_false_iff, Bool.eq_false_iff,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
    bestLowerNeighbor_eq_none_iff] at h1 ⊢
  simp only [ne_eq, relaysAnyon_eq_true_iff] at h1 ⊢
  refine ⟨?_, ?_⟩
  · intro ⟨hvb, hne, ha⟩
    exact h1.1 ⟨hvb, by simpa [hcid] using hne, by simpa [hany] using ha⟩
  · intro u hu
    rw [hsup] at hu
    simpa [hcid] using h1.2 u hu

/-- `alufInit idg S` satisfies `ALUFValidRound idg S 0` whenever `S ⊆ idg.bulk`. -/
theorem alufValidRound_init (idg : IndexedDecodingGraph V) {S : Finset V} (hS : S ⊆ idg.bulk) :
    ALUFValidRound idg S 0 (alufInit idg S) := by
  classical
  have hsup0 : (alufInit idg S).support = fun _ ↦ .zero := by
    funext e; exact alufInit_support idg S e
  refine ⟨alufInit_stage idg S, hsup0, ?_,
    pointerValid_alufInit idg S, anyonParityValid_alufInit idg S,
    alufInit_defect idg S, alufInit_correction idg S⟩
  intro v
  rw [alufInit_active, hsup0, decide_eq_true_eq,
    cluster_active_iff_finset idg.toDecodingGraph hS
      (clusterSubgraph_connected idg (fun _ ↦ .zero) v)]
  have hsing : ∀ w, w ∈ (clusterSubgraph idg (fun _ ↦ .zero) v).verts ↔ w = v := by
    intro w
    rw [mem_clusterSubgraph_verts_iff]
    constructor
    · intro h
      obtain ⟨p⟩ := h
      cases p with
      | nil => rfl
      | @cons _ u _ hvu _ => cases hvu.2
    · intro hEq; rw [hEq]
  have hSfilt : S.filter (fun w ↦ w ∈ (clusterSubgraph idg (fun _ ↦ .zero) v).verts) =
      if v ∈ S then {v} else ∅ := by
    split_ifs with hvS
    · ext w
      simp only [Finset.mem_filter, hsing, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hvS, h⟩⟩
    · ext w
      simp only [Finset.mem_filter, hsing, Finset.notMem_empty, iff_false, not_and]
      intro hwS hEq; subst hEq; exact hvS hwS
  have hVfilt : Finset.univ.filter (fun w ↦ w ∈ (clusterSubgraph idg (fun _ ↦ .zero) v).verts) =
      {v} := by
    ext w; simp [hsing]
  rw [hSfilt, hVfilt]
  by_cases hvS : v ∈ S
  · simp only [hvS, ↓reduceIte, Finset.card_singleton, true_iff]
    refine ⟨odd_one, ?_⟩
    rw [Finset.disjoint_singleton_right]
    exact fun h ↦ (idg.mem_boundary_iff.mp h) (hS hvS)
  · simp [hvS]

/-- Helper: one full syndrome-validation round (`Growing` → `Merging` → `Presyncing` → `Syncing`)
takes at most `3 * N + 4` timesteps and either exits to `.growing` at round `r + 1` (preserving
`ALUFValidRound` with at least one active node) or exits to `.burning` with all clusters inactive
and quiescent `Merging`. -/
private theorem aluf_one_round (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    {S : Finset V} (hS : S ⊆ idg.bulk) {r : ℕ} {s : ALUFState V}
    (hround : ALUFValidRound idg S r s) :
    ∃ t ≤ 3 * Fintype.card V + 4,
      let sNext := (alufStep idg)^[t] s
      (ALUFValidRound idg S (r + 1) sNext ∧ ∃ v : V, sNext.active v = true) ∨
      (sNext.stage = .burning ∧
        PointerValid idg sNext.support sNext.cid sNext.pointer ∧
        AnyonParityValid idg S sNext ∧
        (∀ v : V, (stepMerging idg sNext).busy v = false) ∧
        (∀ v : V, ¬ ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sNext.support v)) ∧
        (∀ v : V, sNext.defect v = decide (v ∈ S)) ∧
        sNext.correction = ∅) := by
  classical
  -- Step 1: 1 timestep of `.growing`
  let sG := alufStep idg s
  have hsG_eq : sG = { stepGrowing s with stage := .merging } := by
    dsimp only [sG]
    rw [alufStep_eq, stepNodeForStage_eq, hround.stage_eq]
    dsimp only
    rw [advanceAlmostLocalController_eq]
    simp [stepGrowing_busy, stepGrowing_stage, hround.stage_eq]
    rfl
  have hsG_sup : sG.support = (growthRoundSupport idg S)^[r + 1] (fun _ ↦ .zero) := by
    rw [hsG_eq, Function.iterate_succ_apply', ← hround.support_eq]
    funext e
    induction e using Sym2.ind with
    | _ u v =>
      change (stepGrowing s).support s(u, v) = _
      rw [stepGrowing_support_mk,
        growthRoundSupport_mk idg S s.support u v (hround.active_iff u) (hround.active_iff v)]
      cases s.active u <;> cases s.active v <;> rfl
  have hsG_stage : sG.stage = .merging := by rw [hsG_eq]
  have hsG_ptr : PointerValid idg sG.support sG.cid sG.pointer := by
    rw [hsG_eq]; exact pointerValid_stepGrowing hround.pointer_valid
  have hsG_par : AnyonParityValid idg S sG :=
    (anyonParityValid_stepGrowing hround.anyon_valid).of_support_anyon_eq
      (by rw [hsG_eq]) (by rw [hsG_eq])
  have hsG_def : ∀ v, sG.defect v = decide (v ∈ S) := by
    intro v; rw [hsG_eq]; change (stepGrowing s).defect v = _; rw [stepGrowing_defect]
    exact hround.defect_eq v
  have hsG_corr : sG.correction = ∅ := by
    rw [hsG_eq]; change (stepGrowing s).correction = _; rw [stepGrowing_correction]
    exact hround.correction_eq
  -- Step 2: Merging until quiescence (`t_m + 1 ≤ 2 N + 1` steps)
  have hm_run := aluf_run_until_quiescent idg (st := .merging) hsG_stage
    (stepFn := stepMerging idg) (fun s' h ↦ by rw [stepNodeForStage_eq, h])
    (fun s' ↦ stepMerging_stage idg s') (merging_terminates idg hsG_ptr)
  obtain ⟨t_m, ht_m_le, hq_m, hsM_eq⟩ := hm_run
  let sM0 := (stepMerging idg)^[t_m] sG
  let sM := (alufStep idg)^[t_m + 1] sG
  have hsM_iter_inv : ∀ k,
      PointerValid idg ((stepMerging idg)^[k] sG).support
        ((stepMerging idg)^[k] sG).cid ((stepMerging idg)^[k] sG).pointer ∧
      AnyonParityValid idg S ((stepMerging idg)^[k] sG) ∧
      ((stepMerging idg)^[k] sG).support = sG.support ∧
      (∀ v, ((stepMerging idg)^[k] sG).defect v = decide (v ∈ S)) ∧
      ((stepMerging idg)^[k] sG).correction = ∅ ∧
      ((stepMerging idg)^[k] sG).stage = .merging := by
    intro k
    induction k with
    | zero => exact ⟨hsG_ptr, hsG_par, rfl, hsG_def, hsG_corr, hsG_stage⟩
    | succ k ih =>
      obtain ⟨hp, hpa, hsup, hdef, hcor, hstg⟩ := ih
      rw [Function.iterate_succ_apply']
      exact ⟨pointerValid_stepMerging hp, anyonParityValid_stepMerging hp hpa,
        by rw [stepMerging_support, hsup],
        fun v ↦ by rw [stepMerging_defect]; exact hdef v,
        by rw [stepMerging_correction, hcor],
        by rw [stepMerging_stage, hstg]⟩
  obtain ⟨hsM0_ptr, hsM0_par, hsM0_sup, hsM0_def, hsM0_corr, hsM0_stg⟩ := hsM_iter_inv t_m
  have hsM_stage : sM.stage = .presyncing := by
    change ((alufStep idg)^[t_m + 1] sG).stage = .presyncing
    rw [hsM_eq]
    dsimp only
    rw [advanceAlmostLocalController_eq]
    simp [hq_m, stepMerging_stage, hsM0_stg]
    rfl
  have hsM_fields := stepMerging_fields_of_quiescent idg hq_m
  have hsM_ptr : PointerValid idg sM.support sM.cid sM.pointer := by
    change PointerValid idg ((alufStep idg)^[t_m + 1] sG).support
      ((alufStep idg)^[t_m + 1] sG).cid ((alufStep idg)^[t_m + 1] sG).pointer
    rw [hsM_eq]
    exact pointerValid_stepMerging hsM0_ptr
  have hsM_par : AnyonParityValid idg S sM :=
    (anyonParityValid_stepMerging hsM0_ptr hsM0_par).of_support_anyon_eq
      (by change ((alufStep idg)^[t_m + 1] sG).support = _; rw [hsM_eq])
      (by change ((alufStep idg)^[t_m + 1] sG).anyon = _; rw [hsM_eq])
  have hsM_sup : sM.support = sG.support := by
    change ((alufStep idg)^[t_m + 1] sG).support = sG.support
    rw [hsM_eq]
    dsimp only
    rw [stepMerging_support, hsM0_sup]
  have hsM_def : ∀ v, sM.defect v = decide (v ∈ S) := by
    intro v
    change ((alufStep idg)^[t_m + 1] sG).defect v = _
    rw [hsM_eq]
    dsimp only
    rw [stepMerging_defect]
    exact hsM0_def v
  have hsM_corr : sM.correction = ∅ := by
    change ((alufStep idg)^[t_m + 1] sG).correction = _
    rw [hsM_eq]
    dsimp only
    rw [stepMerging_correction]
    exact hsM0_corr
  have hsM_quiesc : ∀ v, (stepMerging idg sM).busy v = false :=
    stepMerging_quiescent_of_eq idg hq_m
      (by change ((alufStep idg)^[t_m + 1] sG).support = _; rw [hsM_eq]; dsimp only
          exact stepMerging_support idg sM0)
      (by change ((alufStep idg)^[t_m + 1] sG).cid = _; rw [hsM_eq]; exact hsM_fields.2.1)
      (by change ((alufStep idg)^[t_m + 1] sG).anyon = _; rw [hsM_eq]; exact hsM_fields.2.2.2.1)
  -- Step 3: 1 timestep of `.presyncing`
  let sP := alufStep idg sM
  have hsP_eq : sP = { stepPresyncing idg sM with stage := .syncing } := by
    dsimp only [sP]
    rw [alufStep_eq, stepNodeForStage_eq, hsM_stage]
    dsimp only
    rw [advanceAlmostLocalController_eq]
    simp [stepPresyncing_busy, stepPresyncing_stage, hsM_stage]
    rfl
  have hsP_stage : sP.stage = .syncing := by rw [hsP_eq]
  -- Step 4: Syncing until quiescence (`t_s + 1 ≤ N + 1` steps)
  have hs_run := aluf_run_until_quiescent idg (st := .syncing) hsP_stage
    (stepFn := stepSyncing idg) (fun s' h ↦ by rw [stepNodeForStage_eq, h])
    (fun s' ↦ stepSyncing_stage idg s') ⟨Fintype.card V, le_rfl, syncing_terminates idg sP⟩
  obtain ⟨t_s, ht_s_le, hq_s, hsS_eq⟩ := hs_run
  let sS0 := (stepSyncing idg)^[t_s] sP
  let sS := (alufStep idg)^[t_s + 1] sP
  have hsup_pre : ∀ n : ℕ,
      ((stepSyncing idg)^[n] (stepPresyncing idg sM)).support = sM.support := by
    intro n
    induction n with
    | zero => exact stepPresyncing_support idg sM
    | succ j ihj => rw [Function.iterate_succ_apply', stepSyncing_support]; exact ihj
  have hsync_fields : ∀ k,
      ((stepSyncing idg)^[k] sP).support = sM.support ∧
      ((stepSyncing idg)^[k] sP).cid = sM.cid ∧
      ((stepSyncing idg)^[k] sP).pointer = sM.pointer ∧
      ((stepSyncing idg)^[k] sP).anyon = sM.anyon ∧
      ((stepSyncing idg)^[k] sP).defect = sM.defect ∧
      ((stepSyncing idg)^[k] sP).correction = sM.correction ∧
      ((stepSyncing idg)^[k] sP).stage = .syncing ∧
      ((stepSyncing idg)^[k] sP).active =
        ((stepSyncing idg)^[k] (stepPresyncing idg sM)).active := by
    intro k
    induction k with
    | zero =>
      rw [hsP_eq]
      exact ⟨stepPresyncing_support idg sM, stepPresyncing_cid idg sM,
        stepPresyncing_pointer idg sM, stepPresyncing_anyon idg sM,
        stepPresyncing_defect idg sM, stepPresyncing_correction idg sM, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨hsup, hcid, hptr, hany, hdef, hcor, hstg, hact⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨by rw [stepSyncing_support, hsup], by rw [stepSyncing_cid, hcid],
        by rw [stepSyncing_pointer, hptr], by rw [stepSyncing_anyon, hany],
        by rw [stepSyncing_defect, hdef], by rw [stepSyncing_correction, hcor],
        by rw [stepSyncing_stage, hstg], ?_⟩
      ext v
      rw [stepSyncing_active, stepSyncing_active, hact, hsup, hsup_pre k]
  obtain ⟨hS0_sup, hS0_cid, hS0_ptr, hS0_any, hS0_def, hS0_cor, hS0_stg, hS0_act⟩ :=
    hsync_fields t_s
  have hq_s_pre : ∀ v, (stepSyncing idg ((stepSyncing idg)^[t_s] (stepPresyncing idg sM))).busy v =
      false := by
    intro v
    have h1 := hq_s v
    rw [stepSyncing_busy] at h1 ⊢
    change ((!sS0.active v) && _) = false at h1
    rw [hS0_sup, hS0_act] at h1
    rw [hsup_pre t_s]
    exact h1
  have hact_correct := presyncing_syncing_correct idg hS hsM_ptr hsM_par hsM_quiesc hq_s_pre
  have hsS_act_eq : sS.active = ((stepSyncing idg)^[t_s] (stepPresyncing idg sM)).active := by
    change ((alufStep idg)^[t_s + 1] sP).active = _
    rw [hsS_eq]
    exact (stepSyncing_active_of_quiescent idg hq_s).trans hS0_act
  have hsS_sup : sS.support = (growthRoundSupport idg S)^[r + 1] (fun _ ↦ .zero) := by
    change ((alufStep idg)^[t_s + 1] sP).support = _
    rw [hsS_eq]; dsimp only; rw [stepSyncing_support, hS0_sup, hsM_sup, hsG_sup]
  have hsS_cid : sS.cid = sM.cid := by
    change ((alufStep idg)^[t_s + 1] sP).cid = _; rw [hsS_eq]; dsimp only
    rw [stepSyncing_cid, hS0_cid]
  have hsS_ptr_eq : sS.pointer = sM.pointer := by
    change ((alufStep idg)^[t_s + 1] sP).pointer = _; rw [hsS_eq]; dsimp only
    rw [stepSyncing_pointer, hS0_ptr]
  have hsS_any_eq : sS.anyon = sM.anyon := by
    change ((alufStep idg)^[t_s + 1] sP).anyon = _; rw [hsS_eq]; dsimp only
    rw [stepSyncing_anyon, hS0_any]
  have hsS_def_eq : ∀ v, sS.defect v = decide (v ∈ S) := by
    intro v; change ((alufStep idg)^[t_s + 1] sP).defect v = _
    rw [hsS_eq]; dsimp only; rw [stepSyncing_defect, hS0_def]; exact hsM_def v
  have hsS_cor_eq : sS.correction = ∅ := by
    change ((alufStep idg)^[t_s + 1] sP).correction = _
    rw [hsS_eq]; dsimp only; rw [stepSyncing_correction, hS0_cor]; exact hsM_corr
  have hsS_total : sS = (alufStep idg)^[1 + (t_m + 1) + 1 + (t_s + 1)] s := by
    change (alufStep idg)^[t_s + 1] (alufStep idg ((alufStep idg)^[t_m + 1] (alufStep idg s))) = _
    rw [← Function.iterate_succ_apply (alufStep idg) (t_m + 1) s,
      ← Function.iterate_succ_apply' (alufStep idg) (t_m + 1 + 1) s,
      ← Function.iterate_add_apply (alufStep idg) (t_s + 1) (t_m + 1 + 1 + 1) s]
    congr 1; omega
  refine ⟨1 + (t_m + 1) + 1 + (t_s + 1), by omega, ?_⟩
  rw [← hsS_total]
  have hsS_ptr_valid : PointerValid idg sS.support sS.cid sS.pointer := by
    rw [hsS_sup, ← hsG_sup, ← hsM_sup, hsS_cid, hsS_ptr_eq]; exact hsM_ptr
  have hsS_par_valid : AnyonParityValid idg S sS :=
    hsM_par.of_support_anyon_eq (by rw [hsS_sup, ← hsG_sup, ← hsM_sup]) hsS_any_eq
  have hsS_act_iff : ∀ v, sS.active v = true ↔
      ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sS.support v) := by
    intro v
    rw [hsS_act_eq, hsS_sup, ← hsG_sup, ← hsM_sup]
    exact hact_correct v
  by_cases hall_inact : ∀ v : V, sS.active v = false
  · right
    have hsS_stage : sS.stage = .burning := by
      change ((alufStep idg)^[t_s + 1] sP).stage = .burning
      rw [hsS_eq]; dsimp only; rw [advanceAlmostLocalController_eq]
      have hall' : ∀ v, (stepSyncing idg ((stepSyncing idg)^[t_s] sP)).active v = false := by
        intro v
        have hv := hall_inact v
        change ((alufStep idg)^[t_s + 1] sP).active v = false at hv
        rw [hsS_eq] at hv; exact hv
      simp [hq_s, hS0_stg, hall']
    have hsS_quiesc_m : ∀ v, (stepMerging idg sS).busy v = false :=
      stepMerging_quiescent_of_eq idg hsM_quiesc (by rw [hsS_sup, ← hsG_sup, ← hsM_sup])
        hsS_cid hsS_any_eq
    refine ⟨hsS_stage, hsS_ptr_valid, hsS_par_valid, hsS_quiesc_m, ?_, hsS_def_eq, hsS_cor_eq⟩
    intro v hact
    have ht := (hsS_act_iff v).mpr hact
    rw [hall_inact v] at ht; cases ht
  · left
    have hsS_stage : sS.stage = .growing := by
      change ((alufStep idg)^[t_s + 1] sP).stage = .growing
      rw [hsS_eq]; dsimp only; rw [advanceAlmostLocalController_eq]
      have hnotall : ¬ ∀ v, (stepSyncing idg ((stepSyncing idg)^[t_s] sP)).active v = false := by
        intro hall'
        apply hall_inact
        intro v
        change ((alufStep idg)^[t_s + 1] sP).active v = false
        rw [hsS_eq]; exact hall' v
      simp [hq_s, hS0_stg, hnotall]
    have hex_act : ∃ v : V, sS.active v = true := by
      push Not at hall_inact
      obtain ⟨v, hv⟩ := hall_inact
      refine ⟨v, ?_⟩
      cases h : sS.active v with
      | false => exact absurd h hv
      | true => rfl
    exact ⟨⟨hsS_stage, hsS_sup, hsS_act_iff, hsS_ptr_valid, hsS_par_valid, hsS_def_eq,
      hsS_cor_eq⟩, hex_act⟩

/-- Once ALUF reaches `.done`, `alufStep` acts as the identity. -/
theorem alufStep_done (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    {s : ALUFState V} (hdone : s.stage = .done) :
    alufStep idg s = s := by
  rw [alufStep_eq, stepNodeForStage_eq, hdone]
  dsimp only
  rw [advanceAlmostLocalController_eq]
  cases s
  simp only [ALUFState.mk.injEq, and_true] at hdone ⊢
  rw [hdone]
  simp only [reduceCtorEq, ↓reduceIte, ite_eq_right_iff]
  intro _; rfl

/-- **End-to-End ALUF Decoding Correctness and `O(D · N)` Runtime Theorem**
(`main.tex`, Sections 3.2.1–3.2.4, Algorithms 1–4):
on any indexed decoding graph where boundary vertices have degree `≤ 1` and every vertex lies within
graph distance `≤ D` of some boundary vertex, running `alufStep idg` from `alufInit idg S`
(for any `S ⊆ idg.bulk`) terminates in `.done` within at most
`(2 * D + 1) * (3 * N + 4) + (N + 2)` timesteps and outputs a valid correction
`C ⊆ idg.graph.edgeSet` satisfying `idg.syndrome C = S`. -/
theorem aluf_decodes_correctly (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (hbdry : ∀ b ∈ idg.boundary, idg.graph.degree b ≤ 1)
    {S : Finset V} (hS : S ⊆ idg.bulk)
    (D : ℕ) (hD : ∀ v : V, ∃ b ∈ idg.boundary, idg.graph.Reachable v b ∧ idg.graph.dist v b ≤ D) :
    ∃ t ≤ (2 * D + 1) * (3 * Fintype.card V + 4) + (Fintype.card V + 2),
      let sEnd := (alufStep idg)^[t] (alufInit idg S)
      sEnd.stage = .done ∧
      (∀ e ∈ sEnd.correction, e ∈ idg.graph.edgeSet) ∧
      idg.syndrome sEnd.correction = S := by
  have hreach_burn : ∀ k : ℕ, k ≤ 2 * D → ∀ s : ALUFState V,
      ALUFValidRound idg S (2 * D - k) s →
      ∃ t ≤ (k + 1) * (3 * Fintype.card V + 4),
        let sB := (alufStep idg)^[t] s
        sB.stage = .burning ∧
        PointerValid idg sB.support sB.cid sB.pointer ∧
        AnyonParityValid idg S sB ∧
        (∀ v : V, (stepMerging idg sB).busy v = false) ∧
        (∀ v : V, ¬ ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sB.support v)) ∧
        (∀ v : V, sB.defect v = decide (v ∈ S)) ∧
        sB.correction = ∅ := by
    intro k
    induction k with
    | zero =>
      intro _ s hround
      obtain ⟨t, ht, hres⟩ := aluf_one_round idg hS hround
      rcases hres with ⟨hnext, ⟨v₀, hv₀⟩⟩ | hburn
      · exfalso
        have hno_act0 := syndromeValidation_growth_rounds_le idg hS D hD
        have hsup_eq : (growthRoundSupport idg S)^[2 * D + 1] (fun _ ↦ .zero) =
            (growthRoundSupport idg S)^[2 * D] (fun _ ↦ .zero) := by
          rw [Function.iterate_succ_apply']
          funext e
          induction e using Sym2.ind with
          | _ u v =>
            exact growthRoundSupport_mk idg S _ u v (bu := false) (bv := false)
              (by simp [hno_act0 u]) (by simp [hno_act0 v])
        have hact := (hnext.active_iff v₀).mp hv₀
        rw [hnext.support_eq, Nat.sub_zero, hsup_eq] at hact
        exact hno_act0 v₀ hact
      · exact ⟨t, by omega, hburn⟩
    | succ k ih =>
      intro hk s hround
      obtain ⟨t₁, ht₁, hres⟩ := aluf_one_round idg hS hround
      rcases hres with ⟨hnext, _⟩ | hburn
      · have heq : 2 * D - (k + 1) + 1 = 2 * D - k := by omega
        rw [heq] at hnext
        obtain ⟨t₂, ht₂, hburn2⟩ := ih (by omega) ((alufStep idg)^[t₁] s) hnext
        refine ⟨t₁ + t₂, by nlinarith, ?_⟩
        rw [add_comm t₁ t₂, Function.iterate_add_apply]
        exact hburn2
      · exact ⟨t₁, by nlinarith, hburn⟩
  have hinit0 : ALUFValidRound idg S (2 * D - 2 * D) (alufInit idg S) := by
    rw [Nat.sub_self]
    exact alufValidRound_init idg hS
  obtain ⟨t₁, ht₁, hsB_stg, hsB_ptr, hsB_par, hsB_qm, hsB_inact, hsB_def, hsB_corr⟩ :=
    hreach_burn (2 * D) le_rfl (alufInit idg S) hinit0
  let sB := (alufStep idg)^[t₁] (alufInit idg S)
  -- Step 5: 1 timestep of `.burning`
  let sPeel0 := alufStep idg sB
  have hsPeel0_eq : sPeel0 = { stepBurning sB with stage := .peeling } := by
    dsimp only [sPeel0]
    rw [alufStep_eq, stepNodeForStage_eq]
    rw [show sB.stage = .burning from hsB_stg]
    dsimp only
    rw [advanceAlmostLocalController_eq]
    simp [stepBurning_busy, stepBurning_stage, show sB.stage = .burning from hsB_stg]
    rfl
  have hsPeel0_stage : sPeel0.stage = .peeling := by rw [hsPeel0_eq]
  have hsPeel0_inv : PeelingInv idg S sPeel0 := by
    have hinv0 := peelingInv_of_burning idg hS hsB_ptr hsB_par hsB_qm hsB_inact hsB_def hsB_corr
    have hbd_eq : bulkDefects idg { stepBurning sB with stage := .peeling } =
        bulkDefects idg (stepBurning sB) := by
      ext v; simp [mem_bulkDefects_iff]
    rw [hsPeel0_eq]
    exact ⟨hinv0.acyclic, hinv0.nonisolated_reaches_root, hinv0.unique_root,
      hinv0.isolated_nonroot_no_defect, hinv0.nonroot_boundary_no_defect,
      hinv0.bulk_root_even_defects, by rw [hbd_eq]; exact hinv0.syndrome_conserved,
      hinv0.correction_edges, hinv0.correction_not_full⟩
  -- Step 6: Peeling until quiescence (`t_p + 1 ≤ N + 1` timesteps)
  have hp_run := aluf_run_until_quiescent idg (st := .peeling) hsPeel0_stage
    (stepFn := stepPeeling idg) (fun s' h ↦ by rw [stepNodeForStage_eq, h])
    (fun s' ↦ stepPeeling_stage idg s') (peeling_terminates idg sPeel0)
  obtain ⟨t_p, ht_p_le, hq_p, hsEnd_eq⟩ := hp_run
  have hpeel_iter_inv : ∀ k, PeelingInv idg S ((stepPeeling idg)^[k] sPeel0) := by
    intro k
    induction k with
    | zero => exact hsPeel0_inv
    | succ k ih => rw [Function.iterate_succ_apply']; exact peelingInv_stepPeeling idg hbdry ih
  have hpeel_iter_stg : ∀ k, ((stepPeeling idg)^[k] sPeel0).stage = .peeling := by
    intro k
    induction k with
    | zero => exact hsPeel0_stage
    | succ k ih => rw [Function.iterate_succ_apply', stepPeeling_stage]; exact ih
  have hcorr_res := peeling_quiescent_correct idg (hpeel_iter_inv t_p) hq_p
  let sEnd := (alufStep idg)^[t_p + 1] sPeel0
  have hsEnd_total : sEnd = (alufStep idg)^[t₁ + 1 + (t_p + 1)] (alufInit idg S) := by
    change (alufStep idg)^[t_p + 1] (alufStep idg ((alufStep idg)^[t₁] (alufInit idg S))) = _
    rw [← Function.iterate_succ_apply' (alufStep idg) t₁ (alufInit idg S),
      ← Function.iterate_add_apply (alufStep idg) (t_p + 1) (t₁ + 1) (alufInit idg S)]
    congr 1; omega
  refine ⟨t₁ + 1 + (t_p + 1), by omega, ?_⟩
  rw [← hsEnd_total]
  have hsEnd_stage : sEnd.stage = .done := by
    change ((alufStep idg)^[t_p + 1] sPeel0).stage = .done
    rw [hsEnd_eq]; dsimp only; rw [advanceAlmostLocalController_eq]
    have hq_p' : ∀ v, peelsLeaf idg ((stepPeeling idg)^[t_p] sPeel0) v = false := fun v ↦ by
      simpa [stepPeeling_busy] using hq_p v
    simp [hq_p', stepPeeling_stage, hpeel_iter_stg t_p]
    rfl
  have hsEnd_corr : sEnd.correction = ((stepPeeling idg)^[t_p] sPeel0).correction := by
    change ((alufStep idg)^[t_p + 1] sPeel0).correction = _
    rw [hsEnd_eq]
    exact stepPeeling_correction_of_quiescent idg hq_p
  exact ⟨hsEnd_stage, by rw [hsEnd_corr]; exact hcorr_res.2.1,
    by rw [hsEnd_corr]; exact hcorr_res.2.2⟩

/-- **End-to-End 2D Surface Code ALUF Decoding Theorem**: on `surfaceCode2DLocal d` (`d ≥ 2`),
for any error `E ⊆ E(G)`, ALUF terminates in `.done` within
`(2 * (d / 2) + 1) * (3 * N + 4) + (N + 2)` timesteps with a valid correction `C` such that
`σ(C) = σ(E)` and the leftover `E ∆ C` satisfies Lemma 1 (`IsLeftoverDecomp`). -/
theorem aluf_surfaceCode2D_decodes_correctly {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 (SurfaceVert2D d))}
    (hE : ∀ e ∈ E, e ∈ (surfaceCode2D d).graph.edgeSet) :
    let idg := (surfaceCode2DLocal d (by omega)).toIndexedDecodingGraph
    let S := (surfaceCode2D d).syndrome E
    ∃ t ≤ (2 * (d / 2) + 1) * (3 * Fintype.card (SurfaceVert2D d) + 4) +
        (Fintype.card (SurfaceVert2D d) + 2),
      let sEnd := (alufStep idg)^[t] (alufInit idg S)
      sEnd.stage = .done ∧
      (∀ e ∈ sEnd.correction, e ∈ (surfaceCode2D d).graph.edgeSet) ∧
      (surfaceCode2D d).syndrome sEnd.correction = S ∧
      IsLeftoverDecomp (surfaceCode2D d) (E ∆ sEnd.correction) := by
  intro idg S
  have hdg : idg.toDecodingGraph = surfaceCode2D d :=
    surfaceCode2DLocal_toDecodingGraph d (by omega)
  have hS_sub : S ⊆ idg.bulk := by
    rw [show idg.bulk = (surfaceCode2D d).bulk from congrArg DecodingGraph.bulk hdg]
    exact (surfaceCode2D d).syndrome_subset_bulk E
  have hbdry : ∀ b ∈ idg.boundary, idg.graph.degree b ≤ 1 := by
    intro b hb
    have hgraph : idg.graph = (surfaceCode2D d).graph := congrArg DecodingGraph.graph hdg
    have hb' : b ∈ (surfaceCode2D d).boundary := by
      simpa [congrArg DecodingGraph.boundary hdg] using hb
    have hdeg1 := surfaceCode2D_boundary_degree_one (by omega) hb'
    have hnb : idg.graph.neighborFinset b = (surfaceCode2D d).graph.neighborFinset b := by
      ext u; simp [SimpleGraph.mem_neighborFinset, hgraph]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, SimpleGraph.card_neighborFinset_eq_degree]
    exact le_of_eq hdeg1
  have hD : ∀ v : SurfaceVert2D d,
      ∃ b ∈ idg.boundary, idg.graph.Reachable v b ∧ idg.graph.dist v b ≤ d / 2 := by
    intro v
    obtain ⟨b, hb, hdist⟩ := surfaceCode2D_exists_boundary_dist_le v
    have hgraph : idg.graph = (surfaceCode2D d).graph := congrArg DecodingGraph.graph hdg
    have hbdry_eq : idg.boundary = (surfaceCode2D d).boundary :=
      congrArg DecodingGraph.boundary hdg
    rw [hgraph, hbdry_eq]
    exact ⟨b, hb, surfaceCode2D_connected hd v b, hdist⟩
  obtain ⟨t, ht, hdone, hedges, hsyn⟩ := aluf_decodes_correctly idg hbdry hS_sub (d / 2) hD
  refine ⟨t, ht, hdone, ?_, ?_, ?_⟩
  · have hgraph : idg.graph = (surfaceCode2D d).graph := congrArg DecodingGraph.graph hdg
    simpa [hgraph] using hedges
  · have hsyn' : (surfaceCode2D d).syndrome ((alufStep idg)^[t] (alufInit idg S)).correction = S :=
      by simpa [hdg] using hsyn
    exact hsyn'
  · have hgraph : idg.graph = (surfaceCode2D d).graph := congrArg DecodingGraph.graph hdg
    have hedges' : ∀ e ∈ ((alufStep idg)^[t] (alufInit idg S)).correction,
        e ∈ (surfaceCode2D d).graph.edgeSet := by simpa [hgraph] using hedges
    have hsyn' : (surfaceCode2D d).syndrome ((alufStep idg)^[t] (alufInit idg S)).correction = S :=
      by simpa [hdg] using hsyn
    exact surfaceCode2D_leftover_decomposition (by omega) hE hedges' hsyn'

/-- **End-to-End 3D Surface Code ALUF Decoding Theorem**: on `surfaceCode3DLocal d τ`
(`d ≥ 2`, `τ ≥ 1`), for any 3D spacetime error `E ⊆ E(G)`, ALUF terminates in `.done` within
`(2 * (d / 2) + 1) * (3 * N + 4) + (N + 2)` timesteps with a valid correction `C` satisfying
`σ(C) = σ(E)` and Lemma 1 (`IsLeftoverDecomp`). -/
theorem aluf_surfaceCode3D_decodes_correctly {d τ : ℕ} (hd : 2 ≤ d) (hτ : 1 ≤ τ)
    {E : Finset (Sym2 (SurfaceVert3D d τ))}
    (hE : ∀ e ∈ E, e ∈ (surfaceCode3D d τ).graph.edgeSet) :
    let idg := (surfaceCode3DLocal d τ (by omega) hτ).toIndexedDecodingGraph
    let S := (surfaceCode3D d τ).syndrome E
    ∃ t ≤ (2 * (d / 2) + 1) * (3 * Fintype.card (SurfaceVert3D d τ) + 4) +
        (Fintype.card (SurfaceVert3D d τ) + 2),
      let sEnd := (alufStep idg)^[t] (alufInit idg S)
      sEnd.stage = .done ∧
      (∀ e ∈ sEnd.correction, e ∈ (surfaceCode3D d τ).graph.edgeSet) ∧
      (surfaceCode3D d τ).syndrome sEnd.correction = S ∧
      IsLeftoverDecomp (surfaceCode3D d τ) (E ∆ sEnd.correction) := by
  intro idg S
  have hdg : idg.toDecodingGraph = surfaceCode3D d τ :=
    surfaceCode3DLocal_toDecodingGraph d τ (by omega) hτ
  have hS_sub : S ⊆ idg.bulk := by
    rw [show idg.bulk = (surfaceCode3D d τ).bulk from congrArg DecodingGraph.bulk hdg]
    exact (surfaceCode3D d τ).syndrome_subset_bulk E
  have hbdry : ∀ b ∈ idg.boundary, idg.graph.degree b ≤ 1 := by
    intro b hb
    have hgraph : idg.graph = (surfaceCode3D d τ).graph := congrArg DecodingGraph.graph hdg
    have hb' : b ∈ (surfaceCode3D d τ).boundary := by
      simpa [congrArg DecodingGraph.boundary hdg] using hb
    have hdeg1 := surfaceCode3D_boundary_degree_one (by omega) hb'
    have hnb : idg.graph.neighborFinset b = (surfaceCode3D d τ).graph.neighborFinset b := by
      ext u; simp [SimpleGraph.mem_neighborFinset, hgraph]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, SimpleGraph.card_neighborFinset_eq_degree]
    exact le_of_eq hdeg1
  have hD : ∀ v : SurfaceVert3D d τ,
      ∃ b ∈ idg.boundary, idg.graph.Reachable v b ∧ idg.graph.dist v b ≤ d / 2 := by
    intro v
    obtain ⟨b, hb, hdist⟩ := surfaceCode3D_exists_boundary_dist_le v
    have hgraph : idg.graph = (surfaceCode3D d τ).graph := congrArg DecodingGraph.graph hdg
    have hbdry_eq : idg.boundary = (surfaceCode3D d τ).boundary :=
      congrArg DecodingGraph.boundary hdg
    rw [hgraph, hbdry_eq]
    exact ⟨b, hb, surfaceCode3D_connected hd hτ v b, hdist⟩
  obtain ⟨t, ht, hdone, hedges, hsyn⟩ := aluf_decodes_correctly idg hbdry hS_sub (d / 2) hD
  refine ⟨t, ht, hdone, ?_, ?_, ?_⟩
  · have hgraph : idg.graph = (surfaceCode3D d τ).graph := congrArg DecodingGraph.graph hdg
    simpa [hgraph] using hedges
  · have hsyn' :
        (surfaceCode3D d τ).syndrome ((alufStep idg)^[t] (alufInit idg S)).correction = S := by
      simpa [hdg] using hsyn
    exact hsyn'
  · have hgraph : idg.graph = (surfaceCode3D d τ).graph := congrArg DecodingGraph.graph hdg
    have hedges' : ∀ e ∈ ((alufStep idg)^[t] (alufInit idg S)).correction,
        e ∈ (surfaceCode3D d τ).graph.edgeSet := by simpa [hgraph] using hedges
    have hsyn' :
        (surfaceCode3D d τ).syndrome ((alufStep idg)^[t] (alufInit idg S)).correction = S := by
      simpa [hdg] using hsyn
    exact surfaceCode3D_leftover_decomposition (by omega) hE hedges' hsyn'

end EndToEndALUF

end Papers.arxiv_2305_18534
