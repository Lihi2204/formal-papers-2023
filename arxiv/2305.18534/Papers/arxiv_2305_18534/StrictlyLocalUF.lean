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

public import Papers.arxiv_2305_18534.Doppler

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Strictly Local Union-Find: Staging Synchronization, Correctness, and Runtime Scaling

Completes the formalization of Strictly Local Union-Find (SLUF) (**Algorithms 5 and 6**,
`main.tex`, Sections 4.2, 4.3, and 5): proves staging synchronization across fixed-duration stages,
exact arbitrary-stage execution via the Doppler effect and countdown safety (`Doppler.lean`),
end-to-end SLUF decoding correctness on general local decoding graphs and on 2D/3D distance-`d`
surface codes (composing with Lemma 1), the Section 5 countdown-reset peak formula
`max 3 (4 * r - 1)`, and the Section 4.3 `O(d^2) ≤ O(N)` staging/signalling overhead bounds.

## Main definitions

* `Papers.arxiv_2305_18534.signaleeIter`: `m`-step iteration of `L.signalee` along the
  controller-rooted signalling tree.
* `Papers.arxiv_2305_18534.SLUFValidRound`: SLUF loop invariant at the start of syndrome
  validation growth round `r`.
* `Papers.arxiv_2305_18534.svCountdownResets`: exact count of Algorithm 5 controller countdown
  resets to `span` or `span + 1` during `r` growth rounds of syndrome validation (`main.tex`,
  Section 5, L1592–1601).

## Main results

* `Papers.arxiv_2305_18534.signaleeIter_root_iff`: `m`-step signalee relay from `u` hits
  `L.rootNode` iff `m + 1 = L.hop u`.
* `Papers.arxiv_2305_18534.sluf_staging_sync`: **Staging Synchronization Theorem** (`main.tex`,
  Section 4.2, L1357–1368, L1483–1491) — after `L.span` staging timesteps, every node's stage
  and countdown match the controller (`nodeCountdown v = 0`).
* `Papers.arxiv_2305_18534.sluf_decodes_correctly`,
  `Papers.arxiv_2305_18534.sluf_surfaceCode2D_decodes_correctly`, and
  `Papers.arxiv_2305_18534.sluf_surfaceCode3D_decodes_correctly`: end-to-end SLUF decoding
  correctness, `O(D · (N + span))` worst-case runtime bound, and Lemma 1 leftover decomposition.
* `Papers.arxiv_2305_18534.countdown_resets_eq`: exact `max 3 (4 * r - 1)` countdown-reset peak
  formula (`main.tex`, Section 5, L1592–1601).
* `Papers.arxiv_2305_18534.sluf_staging_signalling_overhead_2D` and
  `Papers.arxiv_2305_18534.sluf_staging_signalling_overhead_3D`: explicit `O(d^2) ≤ O(N)`
  staging and signalling overhead bounds on 2D and 3D distance-`d` surface codes (`main.tex`,
  Section 4.3, L1493–1504).
-/

public section

namespace Papers.arxiv_2305_18534

open scoped symmDiff

section SignaleeTreeAndDataEquiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `m`-step iteration of `L.signalee` starting from node `u` (`0 ↦ some u`,
`m + 1 ↦ (signaleeIter L m u).bind L.signalee`). -/
def signaleeIter (L : LocalDecodingGraph V) : ℕ → V → Option V
  | 0, u => some u
  | m + 1, u => (signaleeIter L m u).bind L.signalee

/-- Step recurrence from the source end:
`signaleeIter L (m + 1) u = (L.signalee u).bind (signaleeIter L m)`. -/
theorem signaleeIter_succ_left (L : LocalDecodingGraph V) (m : ℕ) (u : V) :
    signaleeIter L (m + 1) u = (L.signalee u).bind (signaleeIter L m) := by
  induction m with
  | zero =>
    simp [signaleeIter]
  | succ m ih =>
    rw [signaleeIter, ih]
    cases L.signalee u with
    | none => rfl
    | some w => rfl

/-- If `signaleeIter L m u = some v`, then `L.hop u = L.hop v + m`. -/
theorem signaleeIter_hop (L : LocalDecodingGraph V) :
    ∀ (m : ℕ) {u v : V}, signaleeIter L m u = some v → L.hop u = L.hop v + m := by
  intro m
  induction m with
  | zero =>
    intro u v h
    simp only [signaleeIter, Option.some.injEq] at h
    subst h; omega
  | succ m ih =>
    intro u v h
    rw [signaleeIter] at h
    cases hm : signaleeIter L m u with
    | none => rw [hm] at h; cases h
    | some w =>
      rw [hm, Option.bind_some] at h
      have h1 := ih hm
      have h2 := L.hop_signalee h
      omega

/-- Every node `u` reaches `L.rootNode` in exactly `L.hop u - 1` signalee steps, and at no other
step count (`signaleeIter L m u = some L.rootNode ↔ m + 1 = L.hop u`). -/
theorem signaleeIter_root_iff (L : LocalDecodingGraph V) (m : ℕ) (u : V) :
    signaleeIter L m u = some L.rootNode ↔ m + 1 = L.hop u := by
  constructor
  · intro h
    have hh := signaleeIter_hop L m h
    rw [L.hop_root] at hh
    omega
  · intro hm
    induction m generalizing u with
    | zero =>
      have hu : u = L.rootNode := by
        by_contra hne
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (L.signalee_ne_root u hne)
        have h1 := L.hop_signalee hw
        have h2 := L.one_le_hop w
        omega
      subst hu; rfl
    | succ m ih =>
      have hne : u ≠ L.rootNode := by
        intro hEq; rw [hEq, L.hop_root] at hm; omega
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (L.signalee_ne_root u hne)
      rw [signaleeIter_succ_left, hw, Option.bind_some]
      have hhop := L.hop_signalee hw
      exact ih w (by omega)

/-- Characterization of `signaleeIter L (k + 1) u = some v` via an intermediate child `w` with
`L.signalee w = some v`. -/
theorem signaleeIter_succ_iff (L : LocalDecodingGraph V) (k : ℕ) (u v : V) :
    signaleeIter L (k + 1) u = some v ↔
      ∃ w : V, L.signalee w = some v ∧ signaleeIter L k u = some w := by
  rw [signaleeIter]
  cases hm : signaleeIter L k u with
  | none => simp
  | some w =>
    simp only [Option.bind_some, Option.some.injEq]
    constructor
    · intro h; exact ⟨w, h, rfl⟩
    · rintro ⟨w', hw', rfl⟩; exact hw'

/-- Equivalence of the `7` core ALUF data fields (`defect`, `active`, `cid`, `anyon`, `pointer`,
`support`, `correction`), ignoring `stage` and `busy`. -/
private structure DataEq (s₁ s₂ : ALUFState V) : Prop where
  defect : s₁.defect = s₂.defect
  active : s₁.active = s₂.active
  cid : s₁.cid = s₂.cid
  anyon : s₁.anyon = s₂.anyon
  pointer : s₁.pointer = s₂.pointer
  support : s₁.support = s₂.support
  correction : s₁.correction = s₂.correction

private theorem DataEq.refl (s : ALUFState V) : DataEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem DataEq.symm {s₁ s₂ : ALUFState V} (h : DataEq s₁ s₂) : DataEq s₂ s₁ :=
  ⟨h.defect.symm, h.active.symm, h.cid.symm, h.anyon.symm, h.pointer.symm,
    h.support.symm, h.correction.symm⟩

private theorem DataEq.trans {s₁ s₂ s₃ : ALUFState V} (h₁ : DataEq s₁ s₂) (h₂ : DataEq s₂ s₃) :
    DataEq s₁ s₃ :=
  ⟨h₁.defect.trans h₂.defect, h₁.active.trans h₂.active, h₁.cid.trans h₂.cid,
    h₁.anyon.trans h₂.anyon, h₁.pointer.trans h₂.pointer, h₁.support.trans h₂.support,
    h₁.correction.trans h₂.correction⟩

/-- Equivalence of the `4` core peeling fields (`defect`, `cid`, `support`, `correction`). -/
private structure PeelEq (s₁ s₂ : ALUFState V) : Prop where
  defect : s₁.defect = s₂.defect
  cid : s₁.cid = s₂.cid
  support : s₁.support = s₂.support
  correction : s₁.correction = s₂.correction

private theorem PeelEq.refl (s : ALUFState V) : PeelEq s s :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem PeelEq.trans {s₁ s₂ s₃ : ALUFState V} (h₁ : PeelEq s₁ s₂) (h₂ : PeelEq s₂ s₃) :
    PeelEq s₁ s₃ :=
  ⟨h₁.defect.trans h₂.defect, h₁.cid.trans h₂.cid, h₁.support.trans h₂.support,
    h₁.correction.trans h₂.correction⟩

private theorem DataEq.toPeelEq {s₁ s₂ : ALUFState V} (h : DataEq s₁ s₂) : PeelEq s₁ s₂ :=
  ⟨h.defect, h.cid, h.support, h.correction⟩

/-- `Merging` quiescence depends only on `support`, `cid`, and `anyon`. -/
private theorem stepMerging_busy_false_of_fields (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] {s₁ s₂ : ALUFState V}
    (hsup : s₁.support = s₂.support) (hcid : s₁.cid = s₂.cid) (hanyon : s₁.anyon = s₂.anyon)
    (hq : ∀ v, (stepMerging idg s₂).busy v = false) :
    ∀ v, (stepMerging idg s₁).busy v = false := by
  intro v
  have hqv := hq v
  rw [stepMerging_busy, Bool.or_eq_false_iff, Bool.eq_false_iff,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
    bestLowerNeighbor_eq_none_iff] at hqv ⊢
  simp only [ne_eq, relaysAnyon_eq_true_iff] at hqv ⊢
  refine ⟨?_, ?_⟩
  · intro ⟨hvb, hne, ha⟩
    exact hqv.1 ⟨hvb, by simpa [hcid] using hne, by simpa [hanyon] using ha⟩
  · intro u hu
    rw [hsup] at hu
    simpa [hcid] using hqv.2 u hu

private theorem stepSyncing_congr (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    {s₁ s₂ : ALUFState V} (h : DataEq s₁ s₂) :
    DataEq (stepSyncing idg s₁) (stepSyncing idg s₂) ∧
    (stepSyncing idg s₁).busy = (stepSyncing idg s₂).busy := by
  refine ⟨⟨by rw [stepSyncing_defect, stepSyncing_defect, h.defect],
    by ext v; rw [stepSyncing_active, stepSyncing_active, h.active, h.support],
    by rw [stepSyncing_cid, stepSyncing_cid, h.cid],
    by rw [stepSyncing_anyon, stepSyncing_anyon, h.anyon],
    by rw [stepSyncing_pointer, stepSyncing_pointer, h.pointer],
    by rw [stepSyncing_support, stepSyncing_support, h.support],
    by rw [stepSyncing_correction, stepSyncing_correction, h.correction]⟩, ?_⟩
  ext v; rw [stepSyncing_busy, stepSyncing_busy, h.active, h.support]

private theorem stepPeeling_peelEq_congr (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] {s₁ s₂ : ALUFState V} (h : PeelEq s₁ s₂) :
    PeelEq (stepPeeling idg s₁) (stepPeeling idg s₂) ∧
    (stepPeeling idg s₁).busy = (stepPeeling idg s₂).busy := by
  have hpl : ∀ v, peelsLeaf idg s₁ v = peelsLeaf idg s₂ v := by
    intro v
    cases hb : peelsLeaf idg s₁ v with
    | true =>
      symm
      rw [peelsLeaf_eq_true_iff, ← h.cid, ← h.support]
      exact (peelsLeaf_eq_true_iff idg s₁ v).mp hb
    | false =>
      symm
      rw [Bool.eq_false_iff, ne_eq, peelsLeaf_eq_true_iff, ← h.cid, ← h.support,
        ← peelsLeaf_eq_true_iff]
      simp [hb]
  have hpt : ∀ v, peelTarget idg s₁ v = peelTarget idg s₂ v := by
    intro v
    cases hp : peelTarget idg s₁ v with
    | some u =>
      symm
      rw [peelTarget_eq_some_iff, ← h.support]
      exact (peelTarget_eq_some_iff idg s₁).mp hp
    | none =>
      symm
      cases hp2 : peelTarget idg s₂ v with
      | none => rfl
      | some u =>
        have h1 := (peelTarget_eq_some_iff idg s₂).mp hp2
        rw [← h.support] at h1
        have h2 := (peelTarget_eq_some_iff idg s₁).mpr h1
        rw [hp] at h2; cases h2
  refine ⟨⟨?_, by rw [stepPeeling_cid, stepPeeling_cid, h.cid], ?_, ?_⟩, ?_⟩
  · ext u; rw [stepPeeling_defect, stepPeeling_defect, hpl u, h.defect]
    have hfilt : (Finset.univ.filter fun v ↦
        peelsLeaf idg s₁ v = true ∧ s₂.defect v = true ∧ peelTarget idg s₁ v = some u) =
      (Finset.univ.filter fun v ↦
        peelsLeaf idg s₂ v = true ∧ s₂.defect v = true ∧ peelTarget idg s₂ v = some u) := by
      ext v; simp [hpl v, hpt v]
    rw [hfilt]
  · funext e; induction e using Sym2.ind with | _ u w =>
      rw [stepPeeling_support_mk, stepPeeling_support_mk, hpl u, hpl w, hpt u, hpt w, h.support]
  · rw [stepPeeling_correction, stepPeeling_correction, h.correction]
    congr 1
    apply Finset.biUnion_congr
    · ext v; simp [hpl v, h.defect]
    · intro v _; rw [hpt v]
  · ext v; rw [stepPeeling_busy, stepPeeling_busy, hpl v]

/-- Quiescent `stepMerging` preserves all `7` data fields. -/
private theorem stepMerging_dataEq_of_quiescent (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] {s : ALUFState V}
    (hq : ∀ v, (stepMerging idg s).busy v = false) :
    DataEq (stepMerging idg s) s := by
  have hrel0 : ∀ v, relaysAnyon idg s v = false := fun v ↦ by
    have hb := hq v; rw [stepMerging_busy, Bool.or_eq_false_iff] at hb; exact hb.1
  have hbln0 : ∀ v, bestLowerNeighbor idg s v = none := fun v ↦ by
    have hb := hq v
    rw [stepMerging_busy, Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at hb
    exact hb.2
  refine ⟨stepMerging_defect idg s, stepMerging_active idg s,
    by ext v; rw [stepMerging_cid, hbln0 v], ?_,
    by ext v; rw [stepMerging_pointer, hbln0 v],
    stepMerging_support idg s, stepMerging_correction idg s⟩
  ext u
  rw [stepMerging_anyon, hrel0 u]
  have hf : (Finset.univ.filter fun v ↦
      relaysAnyon idg s v = true ∧ s.pointer v = some u) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro v _ h; rw [hrel0 v] at h; cases h.1
  rw [hf]; simp

/-- Quiescent `stepSyncing` preserves all `7` data fields. -/
private theorem stepSyncing_dataEq_of_quiescent (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] {s : ALUFState V}
    (hq : ∀ v, (stepSyncing idg s).busy v = false) :
    DataEq (stepSyncing idg s) s := by
  refine ⟨stepSyncing_defect idg s, ?_, stepSyncing_cid idg s, stepSyncing_anyon idg s,
    stepSyncing_pointer idg s, stepSyncing_support idg s, stepSyncing_correction idg s⟩
  ext v
  have hb := hq v
  rw [stepSyncing_busy] at hb
  rw [stepSyncing_active]
  cases ha : s.active v with
  | true => simp
  | false =>
    simp only [ha, Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at hb
    simp only [Bool.false_or, decide_eq_false_iff_not]; exact hb

/-- Quiescent `stepPeeling` preserves all `4` core peeling fields. -/
private theorem stepPeeling_peelEq_of_quiescent (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] {s : ALUFState V}
    (hq : ∀ v, (stepPeeling idg s).busy v = false) :
    PeelEq (stepPeeling idg s) s := by
  have hpl0 : ∀ v, peelsLeaf idg s v = false := fun v ↦ by simpa [stepPeeling_busy] using hq v
  refine ⟨?_, stepPeeling_cid idg s, ?_, ?_⟩
  · ext u
    rw [stepPeeling_defect, hpl0 u]
    have hf : (Finset.univ.filter fun v ↦
        peelsLeaf idg s v = true ∧ s.defect v = true ∧ peelTarget idg s v = some u) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro v _ h; rw [hpl0 v] at h; cases h.1
    rw [hf]; simp
  · funext e; induction e using Sym2.ind with | _ u w =>
      rw [stepPeeling_support_mk]; simp [hpl0 u, hpl0 w]
  · rw [stepPeeling_correction]
    have hf : (Finset.univ.filter fun v ↦ peelsLeaf idg s v = true ∧ s.defect v = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro v _ h; rw [hpl0 v] at h; cases h.1
    rw [hf]; simp

end SignaleeTreeAndDataEquiv

section StagingAndArbitraryExecution

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Staging Synchronization Theorem** (`main.tex`, Section 4.2, L1357–1368, L1483–1491):
starting right after the controller switches to a fixed-duration stage
`stFixed ∈ {.growing, .presyncing, .burning, .done}` with `ctrlCountdown = L.span` while all nodes
are still in a quiescent arbitrary stage `stArb` with `busySignal = false`:
1. At every intermediate step `k ≤ L.span`, every staged node (`L.hop v ≤ k`) has
   `nodeStage v = stFixed` and `nodeCountdown v = L.span - k = ctrlCountdown`;
2. After exactly `L.span` timesteps, `ctrlStage = stFixed`, `ctrlCountdown = 0`,
   **every** node `v : V` has `nodeStage v = stFixed` and `nodeCountdown v = 0`,
   all `busySignal`s are `false`, and all `7` data fields are preserved intact. -/
theorem sluf_staging_sync (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    {s₀ : SLUFState V} {stArb stFixed : Stage}
    (harb : stArb = .merging ∨ stArb = .syncing ∨ stArb = .peeling)
    (hfix : stFixed = .growing ∨ stFixed = .presyncing ∨ stFixed = .burning ∨ stFixed = .done)
    (hctrl : s₀.ctrlStage = stFixed) (hcd : s₀.ctrlCountdown = L.span)
    (hcbusy : s₀.ctrlBusySignal = false) (hnbusy : ∀ v, s₀.busySignal v = false)
    (hnodes : ∀ v, s₀.nodeStage v = stArb)
    (hquiesc :
      match stArb with
      | .merging => ∀ v : V, (stepMerging L.toIndexedDecodingGraph s₀.data).busy v = false
      | .syncing => ∀ v : V, (stepSyncing L.toIndexedDecodingGraph s₀.data).busy v = false
      | .peeling => ∀ v : V, (stepPeeling L.toIndexedDecodingGraph s₀.data).busy v = false
      | _ => True) :
    let sEnd := (slufStep L)^[L.span] s₀
    sEnd.ctrlStage = stFixed ∧ sEnd.ctrlCountdown = 0 ∧
    sEnd.ctrlBusySignal = false ∧ (∀ v, sEnd.busySignal v = false) ∧
    (∀ v, sEnd.nodeStage v = stFixed ∧ sEnd.nodeCountdown v = 0) ∧
    sEnd.data.defect = s₀.data.defect ∧ sEnd.data.active = s₀.data.active ∧
    sEnd.data.cid = s₀.data.cid ∧ sEnd.data.anyon = s₀.data.anyon ∧
    sEnd.data.pointer = s₀.data.pointer ∧ sEnd.data.support = s₀.data.support ∧
    sEnd.data.correction = s₀.data.correction := by
  have harb_true : stArb.isArbitrary = true := by rcases harb with rfl | rfl | rfl <;> rfl
  have hfix_false : stFixed.isArbitrary = false := by
    rcases hfix with rfl | rfl | rfl | rfl <;> rfl
  have hne_sf : stArb ≠ stFixed := by
    intro hEq; rw [hEq, hfix_false] at harb_true; cases harb_true
  have hinv : ∀ k ≤ L.span,
      let sk := (slufStep L)^[k] s₀
      sk.ctrlStage = stFixed ∧ sk.ctrlCountdown = L.span - k ∧
      sk.ctrlBusySignal = false ∧ (∀ v, sk.busySignal v = false) ∧
      (∀ v, if L.hop v ≤ k then sk.nodeStage v = stFixed ∧ sk.nodeCountdown v = L.span - k
            else sk.nodeStage v = stArb) ∧
      DataEq sk.data s₀.data := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hctrl, by simp [hcd], hcbusy, hnbusy, fun v ↦ ?_, DataEq.refl _⟩
      have h1 := L.one_le_hop v
      simp [show ¬ L.hop v ≤ 0 by omega, hnodes v]
    | succ k ih =>
      intro hk
      obtain ⟨hcs, hccd, hcb, hnb, hns, hdeq⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      set sk := (slufStep L)^[k] s₀
      have hpart : ∀ v : V,
          (sk.nodeStage v = stFixed ∧ 0 < sk.nodeCountdown v) ∨ sk.nodeStage v = stArb := by
        intro v
        have hv := hns v
        by_cases hle : L.hop v ≤ k
        · simp only [hle, ↓reduceIte] at hv
          exact Or.inl ⟨hv.1, by omega⟩
        · simp only [hle, ↓reduceIte] at hv
          exact Or.inr hv
      have hnoop :
          let d' := (slufStep L sk).data
          d'.defect = sk.data.defect ∧ d'.active = sk.data.active ∧ d'.cid = sk.data.cid ∧
          d'.anyon = sk.data.anyon ∧ d'.pointer = sk.data.pointer ∧ d'.support = sk.data.support ∧
          d'.correction = sk.data.correction ∧ (∀ v : V, d'.busy v = false) := by
        rcases harb with rfl | rfl | rfl
        · exact slufStep_data_staging_noop L (Or.inl rfl) hfix hpart
            (stepMerging_busy_false_of_fields L.toIndexedDecodingGraph
              hdeq.support hdeq.cid hdeq.anyon hquiesc)
        · exact slufStep_data_staging_noop L (Or.inr (Or.inl rfl)) hfix hpart
            (fun v ↦ by
              rw [congrFun (stepSyncing_congr L.toIndexedDecodingGraph hdeq).2 v]
              exact hquiesc v)
        · exact slufStep_data_staging_noop L (Or.inr (Or.inr rfl)) hfix hpart
            (fun v ↦ by
              rw [congrFun (stepPeeling_peelEq_congr L.toIndexedDecodingGraph hdeq.toPeelEq).2 v]
              exact hquiesc v)
      have hsig := slufStep_signals_staging_false L hnoop.2.2.2.2.2.2.2 hnb
      have hctrl_step := slufStep_ctrl L sk
      rw [advanceLocalController_eq] at hctrl_step
      have hcd_ne : sk.ctrlCountdown ≠ 0 := by omega
      simp only [hcd_ne, ↓reduceIte, hcb, Bool.false_eq_true, false_and] at hctrl_step
      refine ⟨hctrl_step.1.trans hcs, by rw [hctrl_step.2, hccd]; omega, hsig.1, hsig.2,
        fun v ↦ ?_,
        ⟨hnoop.1.trans hdeq.defect, hnoop.2.1.trans hdeq.active, hnoop.2.2.1.trans hdeq.cid,
         hnoop.2.2.2.1.trans hdeq.anyon, hnoop.2.2.2.2.1.trans hdeq.pointer,
         hnoop.2.2.2.2.2.1.trans hdeq.support, hnoop.2.2.2.2.2.2.1.trans hdeq.correction⟩⟩
      have hst := slufStep_nodeStaging L sk v
      have hv := hns v
      by_cases hle1 : L.hop v ≤ k + 1
      · simp only [hle1, ↓reduceIte]
        by_cases hle0 : L.hop v ≤ k
        · simp only [hle0, ↓reduceIte] at hv
          have hv1 : sk.nodeStage v = stFixed := hv.1
          have hv2 : sk.nodeCountdown v = L.span - k := hv.2
          have hne0 : sk.nodeCountdown v ≠ 0 := by omega
          rw [hst.1, hst.2, hv1, hfix_false]
          simp only [Bool.false_eq_true, ↓reduceIte, hne0, true_and]
          omega
        · simp only [hle0, ↓reduceIte] at hv
          have hhop_eq : L.hop v = k + 1 := by omega
          have hss : signaleeStage L sk v = stFixed := by
            cases hs : L.signalee v with
            | none =>
              rw [signaleeStage_of_none L sk hs]; exact hcs
            | some u =>
              rw [signaleeStage_of_some L sk hs]
              have hu_hop := L.hop_signalee hs
              have hu_le : L.hop u ≤ k := by omega
              have hu := hns u
              simp only [hu_le, ↓reduceIte] at hu
              exact hu.1
          have hns_add := L.nodeSpan_add_hop v
          rw [hst.1, hst.2, hv, harb_true, hss]
          simp only [↓reduceIte, hne_sf, true_and]
          omega
      · simp only [hle1, ↓reduceIte]
        have hle0 : ¬ L.hop v ≤ k := by omega
        simp only [hle0, ↓reduceIte] at hv
        have hne_root : v ≠ L.rootNode := by
          intro hEq; rw [hEq, L.hop_root] at hle1; omega
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (L.signalee_ne_root v hne_root)
        have hu_hop := L.hop_signalee hu
        have hu_nle : ¬ L.hop u ≤ k := by omega
        have hu_st := hns u
        simp only [hu_nle, ↓reduceIte] at hu_st
        have hss : signaleeStage L sk v = stArb := by
          rw [signaleeStage_of_some L sk hu]; exact hu_st
        rw [hst.1, hv, harb_true, hss]
        simp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv L.span le_rfl
  refine ⟨h1, by omega, h3, h4, fun v ↦ ?_, h6.defect, h6.active, h6.cid, h6.anyon, h6.pointer,
    h6.support, h6.correction⟩
  have hv := h5 v
  simp only [L.hop_le_span v, ↓reduceIte, Nat.sub_self] at hv
  exact hv

/-- Helper: once `countdownTrace W sig` hits `0` at `T_exit`, it stays `0` for all `T ≥ T_exit`. -/
private theorem countdownTrace_zero_of_ge (W : ℕ) (sig : ℕ → Bool) {T_exit : ℕ}
    (h0 : countdownTrace W sig T_exit = 0) :
    ∀ m ≥ T_exit, countdownTrace W sig m = 0 := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => exact h0
  | succ d ih =>
    rw [show T_exit + (d + 1) = (T_exit + d) + 1 by omega, countdownTrace_succ, ih (by omega)]
    rfl

/-- Helper: `countdownTrace W sig k ≥ W - k` for all `k`. -/
private theorem countdownTrace_ge_sub (W : ℕ) (sig : ℕ → Bool) (k : ℕ) :
    W - k ≤ countdownTrace W sig k := by
  induction k with
  | zero => simp [countdownTrace_zero]
  | succ k ih =>
    rw [countdownTrace_succ]
    dsimp only
    split_ifs <;> omega

/-- Non-dependent dispatch for the ALUF step function of an arbitrary-duration stage. -/
private noncomputable def arbStep (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj] :
    Stage → ALUFState V → ALUFState V
  | .merging => stepMerging idg
  | .syncing => stepSyncing idg
  | .peeling => stepPeeling idg
  | _ => id

/-- Stage-tailored equivalence predicate returned by `sluf_run_arbitrary_stage`. -/
private def StageExitEq (st : Stage) (s₁ s₂ : ALUFState V) : Prop :=
  match st with
  | .merging => DataEq s₁ s₂
  | .syncing => DataEq s₁ s₂
  | .peeling => PeelEq s₁ s₂
  | _ => True

/-- **Arbitrary-Stage Execution Theorem**: starting from synchronized entry into an
arbitrary-duration stage `stArb ∈ {.merging, .syncing, .peeling}` with `ctrlCountdown = W`,
`ctrlBusySignal = false`, `ctrlActiveSignal = false`, `busySignal = false`, Doppler safety
for `stepFn`, and quiescence bound `B`:
`slufStep L` exits `stArb` at step `T_exit + 1` (with `W ≤ T_exit ≤ B + L.span + max W 2`),
entering the next stage with `ctrlCountdown = L.span`, `ctrlBusySignal = false`,
`busySignal = false`, a quiescent data state matching `stepFn^[T_exit] s₀.data`, and (for
`syncing`) branching on `∃ v, s₀.activeSignal v = true`! -/
private theorem sluf_run_arbitrary_stage (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    {s₀ : SLUFState V} {stArb : Stage} {W B : ℕ}
    (harb : stArb = .merging ∨ stArb = .syncing ∨ stArb = .peeling)
    (hW : 1 ≤ W) (hW_sync : stArb = .syncing → L.span ≤ W)
    (hdstage : stArb = .merging → s₀.data.stage = .merging)
    (hctrl : s₀.ctrlStage = stArb) (hcd : s₀.ctrlCountdown = W)
    (hcbusy : s₀.ctrlBusySignal = false) (hcact : s₀.ctrlActiveSignal = false)
    (hnbusy : ∀ v, s₀.busySignal v = false) (hnodes : ∀ v, s₀.nodeStage v = stArb)
    (hstepFn :
      let stepFn := arbStep L.toIndexedDecodingGraph stArb
      let busyAt : ℕ → V → Bool := fun t v ↦
        match t with | 0 => false | k + 1 => (stepFn (stepFn^[k] s₀.data)).busy v
      (∀ T > W, controllerSeesBusy L busyAt T →
        ∃ T', 1 ≤ T' ∧ T' < T ∧ T - T' ≤ 2 ∧ controllerSeesBusy L busyAt T') ∧
      (∀ t ≥ B, ∀ v, (stepFn (stepFn^[t] s₀.data)).busy v = false)) :
    let stepFn := arbStep L.toIndexedDecodingGraph stArb
    ∃ T_exit ≤ B + L.span + max W 2,
      let sExit := (slufStep L)^[T_exit + 1] s₀
      W ≤ T_exit ∧
      (∀ v, (stepFn (stepFn^[T_exit] s₀.data)).busy v = false) ∧
      StageExitEq stArb sExit.data (stepFn^[T_exit] s₀.data) ∧
      sExit.ctrlStage =
        (if stArb = .syncing then
          if ∃ v, s₀.activeSignal v = true then .growing else .burning
         else stArb.next) ∧
      sExit.ctrlCountdown = L.span ∧
      sExit.ctrlBusySignal = false ∧ sExit.ctrlActiveSignal = false ∧
      (∀ v, sExit.busySignal v = false) ∧ (∀ v, sExit.nodeStage v = stArb) := by
  classical
  let idg := L.toIndexedDecodingGraph
  intro stepFn
  let busyAt : ℕ → V → Bool := fun t v ↦
    match t with | 0 => false | k + 1 => (stepFn (stepFn^[k] s₀.data)).busy v
  let sig : ℕ → Bool := fun T ↦ decide (controllerSeesBusy L busyAt T)
  have hdoppler_sig : ∀ T > W, sig T = true →
      ∃ T', 1 ≤ T' ∧ T' < T ∧ T - T' ≤ 2 ∧ sig T' = true := by
    intro T hTW hsigT
    have hsee : controllerSeesBusy L busyAt T := of_decide_eq_true hsigT
    obtain ⟨T', h1, h2, h3, h4⟩ := hstepFn.1 T hTW hsee
    exact ⟨T', h1, h2, h3, decide_eq_true h4⟩
  have hsafe := controller_countdown_safe W sig hdoppler_sig
  have hquiet_sig : ∀ T > B + L.span, sig T = false := by
    intro T hT
    rw [show sig T = decide (controllerSeesBusy L busyAt T) from rfl, decide_eq_false_iff_not,
      controllerSeesBusy_iff]
    rintro ⟨t, v, ht1, hbt, hTeq⟩
    have hhop := L.hop_le_span v
    cases t with
    | zero => omega
    | succ k =>
      have hk_ge : B ≤ k := by omega
      have hbf := hstepFn.2 k hk_ge v
      dsimp only [busyAt] at hbt
      rw [hbf] at hbt; cases hbt
  obtain ⟨T_exit, hT_le, hT_zero, hT_pos⟩ :=
    controller_countdown_terminates W sig (B + L.span) hquiet_sig
  have hW_le_T : W ≤ T_exit := by
    have h1 := countdownTrace_ge_sub W sig T_exit
    omega
  have hstage_iter_merging : stArb = .merging → ∀ n,
      ((stepMerging idg)^[n] s₀.data).stage = .merging := by
    intro hm n
    induction n with
    | zero => exact hdstage hm
    | succ j ihj => rw [Function.iterate_succ_apply', stepMerging_stage]; exact ihj
  let StepEq : ALUFState V → ALUFState V → Prop := fun s₁ s₂ ↦
    match stArb with
    | .merging => s₁ = s₂
    | .syncing => DataEq s₁ s₂
    | .peeling => PeelEq s₁ s₂
    | _ => True
  have hstepEq_refl : ∀ s : ALUFState V, StepEq s s := by
    intro s; rcases harb with rfl | rfl | rfl
    · exact rfl
    · exact DataEq.refl s
    · exact PeelEq.refl s
  have hinv : ∀ k ≤ T_exit,
      let sk := (slufStep L)^[k] s₀
      sk.ctrlStage = stArb ∧
      sk.ctrlCountdown = countdownTrace W sig k ∧
      (∀ v, sk.nodeStage v = stArb) ∧
      StepEq sk.data (stepFn^[k] s₀.data) ∧
      (∀ v, sk.busySignal v = true ↔
        ∃ t u, 1 ≤ t ∧ t ≤ k ∧ busyAt t u = true ∧ signaleeIter L (k - t) u = some v) ∧
      (k < T_exit → sk.ctrlBusySignal = sig (k + 1)) ∧
      (stArb = .syncing →
        (∀ v, sk.activeSignal v = true ↔
          ∃ u, s₀.activeSignal u = true ∧ signaleeIter L k u = some v) ∧
        (sk.ctrlActiveSignal = true ↔
          ∃ u, s₀.activeSignal u = true ∧ L.hop u ≤ k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Function.iterate_zero, id_eq]
      refine ⟨hctrl, by rw [countdownTrace_zero, hcd], hnodes, hstepEq_refl _, fun v ↦ ?_,
        fun _ ↦ ?_, fun _ ↦ ⟨fun v ↦ ?_, ?_⟩⟩
      · simp only [hnbusy v, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro t u ht1 hle; omega
      · rw [hcbusy]
        symm
        rw [show sig 1 = decide (controllerSeesBusy L busyAt 1) from rfl, decide_eq_false_iff_not,
          controllerSeesBusy_iff]
        rintro ⟨t, v, ht1, _, hTeq⟩
        have := L.one_le_hop v; omega
      · constructor
        · intro hv; exact ⟨v, hv, rfl⟩
        · rintro ⟨u, hu, hEq⟩
          simp only [signaleeIter, Option.some.injEq] at hEq
          exact hEq ▸ hu
      · simp only [hcact, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro u _ hle; have := L.one_le_hop u; omega
    | succ k ih =>
      intro hk
      obtain ⟨hcs, hccd, hns, hdeq, hbusysig, hcb_k, hact_k⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      set sk := (slufStep L)^[k] s₀
      have hk_lt : k < T_exit := by omega
      have hcd_pos : 0 < sk.ctrlCountdown := by rw [hccd]; exact hT_pos k hk_lt
      have hcd_ne : sk.ctrlCountdown ≠ 0 := by omega
      have hcb_eq : sk.ctrlBusySignal = sig (k + 1) := hcb_k hk_lt
      have hlock := slufStep_data_arbitrary_lockstep L harb hcs hns
      have hctrl_step := slufStep_ctrl L sk
      rw [advanceLocalController_eq] at hctrl_step
      have hstep_cd : (slufStep L sk).ctrlCountdown = countdownTrace W sig (k + 1) := by
        rw [hctrl_step.2, hccd, hcb_eq, countdownTrace_succ]
        dsimp only
        have hpos' : countdownTrace W sig k ≠ 0 := by omega
        simp only [hpos', ↓reduceIte]
        split_ifs <;> rfl
      have hstep_cs : (slufStep L sk).ctrlStage = stArb := by
        rw [hctrl_step.1]
        simp only [hcd_ne, ↓reduceIte]
        split_ifs <;> exact hcs
      have hstep_ns : ∀ v, (slufStep L sk).nodeStage v = stArb := by
        intro v
        have hst := slufStep_nodeStaging L sk v
        have harb_t : stArb.isArbitrary = true := by rcases harb with rfl | rfl | rfl <;> rfl
        have hss : signaleeStage L sk v = stArb := by
          cases h : L.signalee v with
          | none => rw [signaleeStage_of_none L sk h]; exact hcs
          | some u => rw [signaleeStage_of_some L sk h]; exact hns u
        rw [hst.1, hns v, harb_t, hss]; simp
      have hdata_busy : StepEq (slufStep L sk).data (stepFn^[k + 1] s₀.data) ∧
          (∀ v, (slufStep L sk).data.busy v = busyAt (k + 1) v) := by
        rcases harb with rfl | rfl | rfl
        · dsimp only [StepEq, stepFn, arbStep] at hdeq ⊢
          have hdst : sk.data.stage = .merging := by
            rw [hdeq]; exact hstage_iter_merging rfl k
          have heq1 : (slufStep L sk).data = stepMerging idg sk.data :=
            slufStep_data_merging_eq L hcs hcd_ne hdst hns
          rw [Function.iterate_succ_apply', heq1, hdeq]
          exact ⟨rfl, fun _ ↦ rfl⟩
        · dsimp only [StepEq, stepFn, arbStep] at hdeq ⊢
          have hstep_eq : DataEq (slufStep L sk).data (stepSyncing idg sk.data) :=
            ⟨hlock.1.1, hlock.1.2.1, hlock.1.2.2.1, hlock.1.2.2.2.1, hlock.1.2.2.2.2.1,
              hlock.1.2.2.2.2.2.2.1, hlock.1.2.2.2.2.2.2.2⟩
          have hcongr := stepSyncing_congr idg hdeq
          refine ⟨?_, fun v ↦ ?_⟩
          · rw [Function.iterate_succ_apply']; exact hstep_eq.trans hcongr.1
          · exact (congrFun hlock.1.2.2.2.2.2.1 v).trans (congrFun hcongr.2 v)
        · dsimp only [StepEq, stepFn, arbStep] at hdeq ⊢
          have hstep_eq : PeelEq (slufStep L sk).data (stepPeeling idg sk.data) :=
            ⟨hlock.1.1, hlock.1.2.2.1, hlock.1.2.2.2.2.2.2.1, hlock.1.2.2.2.2.2.2.2⟩
          have hcongr := stepPeeling_peelEq_congr idg hdeq
          refine ⟨?_, fun v ↦ ?_⟩
          · rw [Function.iterate_succ_apply']; exact hstep_eq.trans hcongr.1
          · exact (congrFun hlock.1.2.2.2.2.2.1 v).trans (congrFun hcongr.2 v)
      have hdata_next := hdata_busy.1
      have hbusy_next_eq := hdata_busy.2
      have hbusysig_next : ∀ v, (slufStep L sk).busySignal v = true ↔
          ∃ t u, 1 ≤ t ∧ t ≤ k + 1 ∧ busyAt t u = true ∧
            signaleeIter L (k + 1 - t) u = some v := by
        intro v
        rw [hlock.2.1 v, Bool.or_eq_true, decide_eq_true_eq, hbusy_next_eq v]
        constructor
        · rintro (hb | ⟨w, hw_sig, hw_bs⟩)
          · exact ⟨k + 1, v, by omega, le_rfl, hb, by simp [signaleeIter]⟩
          · obtain ⟨t, u, ht1, htk, hbu, hiter⟩ := (hbusysig w).mp hw_bs
            refine ⟨t, u, ht1, by omega, hbu, ?_⟩
            rw [show k + 1 - t = (k - t) + 1 by omega, signaleeIter_succ_iff]
            exact ⟨w, hw_sig, hiter⟩
        · rintro ⟨t, u, ht1, htk1, hbu, hiter⟩
          by_cases hteq : t = k + 1
          · subst hteq
            simp only [Nat.sub_self, signaleeIter, Option.some.injEq] at hiter
            exact Or.inl (hiter ▸ hbu)
          · right
            rw [show k + 1 - t = (k - t) + 1 by omega, signaleeIter_succ_iff] at hiter
            obtain ⟨w, hw_sig, hw_iter⟩ := hiter
            exact ⟨w, hw_sig, (hbusysig w).mpr ⟨t, u, ht1, by omega, hbu, hw_iter⟩⟩
      refine ⟨hstep_cs, hstep_cd, hstep_ns, hdata_next, hbusysig_next, fun _ ↦ ?_, fun hsync ↦ ?_⟩
      · rw [hlock.2.2 hcd_ne]
        apply Bool.eq_iff_iff.mpr
        rw [hbusysig_next L.rootNode,
          show sig (k + 2) = decide (controllerSeesBusy L busyAt (k + 2)) from rfl,
          decide_eq_true_eq, controllerSeesBusy_iff]
        constructor
        · rintro ⟨t, u, ht1, htk1, hbu, hiter⟩
          have hhop := (signaleeIter_root_iff L (k + 1 - t) u).mp hiter
          exact ⟨t, u, ht1, hbu, by omega⟩
        · rintro ⟨t, u, ht1, hbu, hTeq⟩
          have h1 := L.one_le_hop u
          refine ⟨t, u, ht1, by omega, hbu, ?_⟩
          exact (signaleeIter_root_iff L (k + 1 - t) u).mpr (by omega)
      · subst hsync
        obtain ⟨hasig_k, hcact_k⟩ := hact_k rfl
        have has := slufStep_activeSignal_syncing L hcs hcd_ne hns
        refine ⟨fun v ↦ ?_, ?_⟩
        · rw [has.2 v, decide_eq_true_eq]
          constructor
          · rintro ⟨w, hw_sig, hw_as⟩
            obtain ⟨u, hu, hiter⟩ := (hasig_k w).mp hw_as
            exact ⟨u, hu, (signaleeIter_succ_iff L k u v).mpr ⟨w, hw_sig, hiter⟩⟩
          · rintro ⟨u, hu, hiter⟩
            obtain ⟨w, hw_sig, hw_iter⟩ := (signaleeIter_succ_iff L k u v).mp hiter
            exact ⟨w, hw_sig, (hasig_k w).mpr ⟨u, hu, hw_iter⟩⟩
        · rw [has.1, Bool.or_eq_true, hcact_k, hasig_k L.rootNode]
          constructor
          · rintro (⟨u, hu, hle⟩ | ⟨u, hu, hiter⟩)
            · exact ⟨u, hu, by omega⟩
            · have hhop := (signaleeIter_root_iff L k u).mp hiter
              exact ⟨u, hu, by omega⟩
          · rintro ⟨u, hu, hle⟩
            by_cases hle0 : L.hop u ≤ k
            · exact Or.inl ⟨u, hu, hle0⟩
            · right
              exact ⟨u, hu, (signaleeIter_root_iff L k u).mpr (by omega)⟩
  obtain ⟨hcs, hccd, hns, hdeq, hbusysig, _, hact_end⟩ := hinv T_exit le_rfl
  set sT := (slufStep L)^[T_exit] s₀
  have hcd_zero : sT.ctrlCountdown = 0 := hccd.trans hT_zero
  -- At `T_exit`, NO future `busy_signal` can arrive (`controller_countdown_safe` + `cd = 0`).
  have hno_future_sig : ∀ T > T_exit, sig T = false := by
    intro T hT
    by_contra hne
    have hst : sig T = true := by
      cases h : sig T with | false => exact absurd h hne | true => rfl
    have hpos := (hsafe T (by omega) hst).1
    have h0 := countdownTrace_zero_of_ge W sig hT_zero (T - 1) (by omega)
    omega
  -- Hence `stepFn^[T_exit] s₀.data` is quiescent!
  have hquiesc_T : ∀ v, (stepFn (stepFn^[T_exit] s₀.data)).busy v = false := by
    intro v
    by_contra hne
    have hbt : busyAt (T_exit + 1) v = true := by
      dsimp only [busyAt]
      cases h : (stepFn (stepFn^[T_exit] s₀.data)).busy v with
      | false => exact absurd h hne | true => rfl
    have h1 := L.one_le_hop v
    have hsee : sig (T_exit + 1 + L.hop v) = true :=
      decide_eq_true ((controllerSeesBusy_iff L busyAt _).mpr ⟨T_exit + 1, v, by omega, hbt, rfl⟩)
    have hf := hno_future_sig (T_exit + 1 + L.hop v) (by omega)
    rw [hf] at hsee; cases hsee
  -- And every `busySignal` in the pipeline at `T_exit` is `false`!
  have hbusysig_zero : ∀ v, sT.busySignal v = false := by
    intro v
    by_contra hne
    have hbt : sT.busySignal v = true := by
      cases h : sT.busySignal v with | false => exact absurd h hne | true => rfl
    obtain ⟨t, u, ht1, htle, hbu, hiter⟩ := (hbusysig v).mp hbt
    have hhop := signaleeIter_hop L (T_exit - t) hiter
    have hv1 := L.one_le_hop v
    have hsee : sig (T_exit + L.hop v) = true :=
      decide_eq_true ((controllerSeesBusy_iff L busyAt _).mpr ⟨t, u, ht1, hbu, by omega⟩)
    have hf := hno_future_sig (T_exit + L.hop v) (by omega)
    rw [hf] at hsee; cases hsee
  have hlock_T := slufStep_data_arbitrary_lockstep L harb hcs hns
  have hbusy_T_zero : ∀ v, (slufStep L sT).data.busy v = false := by
    intro v
    rcases harb with rfl | rfl | rfl
    · dsimp only [StepEq] at hdeq
      rw [congrFun hlock_T.1.2.2.2.2.2.1 v, hdeq]; exact hquiesc_T v
    · rw [congrFun hlock_T.1.2.2.2.2.2.1 v, congrFun (stepSyncing_congr idg hdeq).2 v]
      exact hquiesc_T v
    · rw [congrFun hlock_T.1.2.2.2.2.2.1 v, congrFun (stepPeeling_peelEq_congr idg hdeq).2 v]
      exact hquiesc_T v
  have hsig_exit := slufStep_signals_arbitrary_exit L hcd_zero hbusy_T_zero hbusysig_zero
  -- Now take the exit step `T_exit → T_exit + 1`!
  refine ⟨T_exit, hT_le, hW_le_T, hquiesc_T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.iterate_succ_apply']
    rcases harb with rfl | rfl | rfl
    · dsimp only [StepEq] at hdeq
      dsimp only [StageExitEq]
      have hstep_eq : DataEq (slufStep L sT).data (stepMerging idg sT.data) :=
        ⟨hlock_T.1.1, hlock_T.1.2.1, hlock_T.1.2.2.1, hlock_T.1.2.2.2.1, hlock_T.1.2.2.2.2.1,
          hlock_T.1.2.2.2.2.2.2.1, hlock_T.1.2.2.2.2.2.2.2⟩
      rw [hdeq] at hstep_eq
      exact hstep_eq.trans (stepMerging_dataEq_of_quiescent idg hquiesc_T)
    · dsimp only [StageExitEq]
      have hstep_eq : DataEq (slufStep L sT).data (stepSyncing idg sT.data) :=
        ⟨hlock_T.1.1, hlock_T.1.2.1, hlock_T.1.2.2.1, hlock_T.1.2.2.2.1, hlock_T.1.2.2.2.2.1,
          hlock_T.1.2.2.2.2.2.2.1, hlock_T.1.2.2.2.2.2.2.2⟩
      exact (hstep_eq.trans (stepSyncing_congr idg hdeq).1).trans
        (stepSyncing_dataEq_of_quiescent idg hquiesc_T)
    · dsimp only [StageExitEq]
      have hstep_eq : PeelEq (slufStep L sT).data (stepPeeling idg sT.data) :=
        ⟨hlock_T.1.1, hlock_T.1.2.2.1, hlock_T.1.2.2.2.2.2.2.1, hlock_T.1.2.2.2.2.2.2.2⟩
      exact (hstep_eq.trans (stepPeeling_peelEq_congr idg hdeq).1).trans
        (stepPeeling_peelEq_of_quiescent idg hquiesc_T)
  · rw [Function.iterate_succ_apply']
    have hctrl_step := slufStep_ctrl L sT
    rw [hctrl_step.1, advanceLocalController_eq, hcd_zero, hcs]
    simp only [↓reduceIte]
    rcases harb with rfl | rfl | rfl
    · rfl
    · have hcact_iff := (hact_end rfl).2
      have hspan_le_T : L.span ≤ T_exit := le_trans (hW_sync rfl) hW_le_T
      have hsync_eq : sT.ctrlActiveSignal = true ↔ ∃ u, s₀.activeSignal u = true := by
        rw [hcact_iff]
        exact ⟨fun ⟨u, hu, _⟩ ↦ ⟨u, hu⟩,
          fun ⟨u, hu⟩ ↦ ⟨u, hu, le_trans (L.hop_le_span u) hspan_le_T⟩⟩
      by_cases hex : ∃ u, s₀.activeSignal u = true
      · have htrue : sT.ctrlActiveSignal = true := hsync_eq.mpr hex
        simp [htrue, hex]
      · have hfalse : sT.ctrlActiveSignal = false :=
          Bool.eq_false_iff.mpr fun h ↦ hex (hsync_eq.mp h)
        simp [hfalse, hex]
    · rfl
  · rw [Function.iterate_succ_apply']
    have hctrl_step := slufStep_ctrl L sT
    rw [hctrl_step.2, advanceLocalController_eq, hcd_zero, hcs]
    rcases harb with rfl | rfl | rfl
    · rfl
    · cases sT.ctrlActiveSignal <;> rfl
    · rfl
  · rw [Function.iterate_succ_apply']; exact hsig_exit.1
  · rw [Function.iterate_succ_apply']; exact hsig_exit.2.1
  · rw [Function.iterate_succ_apply']; exact hsig_exit.2.2
  · intro v
    rw [Function.iterate_succ_apply']
    have hst := slufStep_nodeStaging L sT v
    have harb_t : stArb.isArbitrary = true := by rcases harb with rfl | rfl | rfl <;> rfl
    have hss : signaleeStage L sT v = stArb := by
      cases h : L.signalee v with
      | none => rw [signaleeStage_of_none L sT h]; exact hcs
      | some u => rw [signaleeStage_of_some L sT h]; exact hns u
    rw [hst.1, hns v, harb_t, hss]; simp

end StagingAndArbitraryExecution

section EndToEndSLUF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Loop invariant at the synchronized entry to SLUF syndrome-validation growth round `r`. -/
structure SLUFValidRound (L : LocalDecodingGraph V) (S : Finset V) (r : ℕ)
    (s : SLUFState V) : Prop where
  /-- Controller is ready to execute `.growing` (`ctrlCountdown = 0`). -/
  ctrl_stage : s.ctrlStage = .growing
  /-- Controller countdown is `0`. -/
  ctrl_countdown : s.ctrlCountdown = 0
  /-- No pending `busy_signal` at the controller. -/
  ctrl_busy : s.ctrlBusySignal = false
  /-- No pending `busy_signal` at any node. -/
  node_busy : ∀ v : V, s.busySignal v = false
  /-- Every node is synchronized in `.growing` with `nodeCountdown = 0`. -/
  nodes_ready : ∀ v : V, s.nodeStage v = .growing ∧ s.nodeCountdown v = 0
  /-- Underlying ALUF data satisfies `ALUFValidRound` (with `stage` ignored). -/
  data_valid : ALUFValidRound L.toIndexedDecodingGraph S r { s.data with stage := .growing }

/-- `slufInit L S` satisfies `SLUFValidRound L S 0` whenever `S ⊆ L.bulk`. -/
theorem slufValidRound_init (L : LocalDecodingGraph V) {S : Finset V} (hS : S ⊆ L.bulk) :
    SLUFValidRound L S 0 (slufInit L S) := by
  refine ⟨slufInit_ctrlStage L S, slufInit_ctrlCountdown L S, slufInit_ctrlBusySignal L S,
    slufInit_busySignal L S, fun v ↦ ⟨slufInit_nodeStage L S v, slufInit_nodeCountdown L S v⟩, ?_⟩
  have h0 := alufValidRound_init L.toIndexedDecodingGraph hS
  rw [slufInit_data]
  have hEq : ({ alufInit L.toIndexedDecodingGraph S with stage := .growing } : ALUFState V) =
      alufInit L.toIndexedDecodingGraph S := by
    cases h : alufInit L.toIndexedDecodingGraph S
    have hstg := alufInit_stage L.toIndexedDecodingGraph S
    rw [h] at hstg
    dsimp only at hstg
    simp [hstg]
  rw [hEq]; exact h0

/-- Helper: one full SLUF syndrome-validation round (`Growing` → `Merging` → `Presyncing` →
`Syncing` → staging next `.growing` or `.burning`) takes at most
`3 * N + 6 * L.span + 10` timesteps and preserves all ALUF invariants. -/
private theorem sluf_one_round (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    (hfurthest : ∀ v : V, L.hop v = L.span → v ∈ L.boundary)
    {S : Finset V} (hS : S ⊆ L.bulk) {r : ℕ} {s : SLUFState V}
    (hround : SLUFValidRound L S r s) :
    ∃ t ≤ 3 * Fintype.card V + 6 * L.span + 10,
      let sNext := (slufStep L)^[t] s
      (SLUFValidRound L S (r + 1) sNext ∧ ∃ v : V, sNext.data.active v = true) ∨
      (sNext.ctrlStage = .burning ∧ sNext.ctrlCountdown = 0 ∧
        sNext.ctrlBusySignal = false ∧ (∀ v, sNext.busySignal v = false) ∧
        (∀ v, sNext.nodeStage v = .burning ∧ sNext.nodeCountdown v = 0) ∧
        PointerValid L.toIndexedDecodingGraph sNext.data.support
          sNext.data.cid sNext.data.pointer ∧
        AnyonParityValid L.toIndexedDecodingGraph S sNext.data ∧
        (∀ v, (stepMerging L.toIndexedDecodingGraph sNext.data).busy v = false) ∧
        (∀ v, ¬ ClusterActive L.toDecodingGraph S
          (clusterSubgraph L.toIndexedDecodingGraph sNext.data.support v)) ∧
        (∀ v, sNext.data.defect v = decide (v ∈ S)) ∧
        sNext.data.correction = ∅) := by
  classical
  let idg := L.toIndexedDecodingGraph
  have hspan1 := L.one_le_span
  -- 1. Execute `.growing` in 1 lockstep timestep.
  let sG := slufStep L s
  have hG_data := slufStep_data_fixed_lockstep L (st := .growing) (Or.inl rfl) hround.nodes_ready
  have hG_sig := slufStep_signals_fixed_lockstep L (st := .growing) (Or.inl rfl)
    hround.ctrl_countdown hround.nodes_ready
  have hG_ctrl : sG.ctrlStage = .merging ∧ sG.ctrlCountdown = L.span + 1 := by
    have h := slufStep_ctrl L s
    rw [advanceLocalController_eq, hround.ctrl_countdown, hround.ctrl_stage] at h
    exact ⟨h.1, h.2⟩
  have hG_nodes : ∀ v, sG.nodeStage v = .merging := by
    intro v
    have hst := slufStep_nodeStaging L s v
    rw [hst.1, (hround.nodes_ready v).1, (hround.nodes_ready v).2]; rfl
  have hG_sup : sG.data.support = (growthRoundSupport idg S)^[r + 1] (fun _ ↦ .zero) := by
    rw [hG_data.2.2.2.2.2.1, Function.iterate_succ_apply', ← hround.data_valid.support_eq]
    funext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [stepGrowing_support_mk,
        growthRoundSupport_mk idg S s.data.support u v (hround.data_valid.active_iff u)
          (hround.data_valid.active_iff v)]
      cases s.data.active u <;> cases s.data.active v <;> rfl
  have hG_ptr : PointerValid idg sG.data.support sG.data.cid sG.data.pointer := by
    rw [hG_data.2.2.2.2.2.1, hG_data.2.2.1, hG_data.2.2.2.2.1]
    exact pointerValid_stepGrowing hround.data_valid.pointer_valid
  have hs_par : AnyonParityValid idg S s.data :=
    hround.data_valid.anyon_valid.of_support_anyon_eq rfl rfl
  have hG_par : AnyonParityValid idg S sG.data :=
    (anyonParityValid_stepGrowing hs_par).of_support_anyon_eq
      hG_data.2.2.2.2.2.1 hG_data.2.2.2.1
  have hG_def : ∀ v, sG.data.defect v = decide (v ∈ S) := fun v ↦ by
    rw [congrFun hG_data.1 v, stepGrowing_defect]; exact hround.data_valid.defect_eq v
  have hG_cor : sG.data.correction = ∅ := by
    rw [hG_data.2.2.2.2.2.2, stepGrowing_correction]; exact hround.data_valid.correction_eq
  -- 2. Run `.merging` to quiescence via Doppler + Countdown Safety.
  have hm_term : ∀ t ≥ 2 * Fintype.card V, ∀ v,
      (stepMerging idg ((stepMerging idg)^[t] sG.data)).busy v = false := by
    obtain ⟨t₀, ht₀_le, ht₀_q⟩ := merging_terminates idg hG_ptr
    have hstay : ∀ d, DataEq ((stepMerging idg)^[t₀ + d] sG.data)
        ((stepMerging idg)^[t₀] sG.data) := by
      intro d
      induction d with
      | zero => exact DataEq.refl _
      | succ d ih =>
        rw [show t₀ + (d + 1) = (t₀ + d) + 1 by omega, Function.iterate_succ_apply']
        have hqd := stepMerging_busy_false_of_fields idg ih.support ih.cid ih.anyon ht₀_q
        exact (stepMerging_dataEq_of_quiescent idg hqd).trans ih
    intro t ht v
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_trans ht₀_le ht)
    exact stepMerging_busy_false_of_fields idg (hstay d).support (hstay d).cid (hstay d).anyon
      ht₀_q v
  obtain ⟨t_m, ht_m_le, _, hq_m_ref, hsM_deq, hsM_cs, hsM_cd, hsM_cb, hsM_ca, hsM_nb, hsM_ns⟩ :=
    sluf_run_arbitrary_stage L (s₀ := sG) (stArb := .merging) (W := L.span + 1)
      (B := 2 * Fintype.card V) (Or.inl rfl) (by omega) (by intro h; cases h)
      (fun _ ↦ (slufStep_data_stage L s).trans hG_ctrl.1) hG_ctrl.1 hG_ctrl.2
      hG_sig.1 hG_sig.2.1 hG_sig.2.2.1 hG_nodes
      ⟨fun T hT hsee ↦ doppler_effect_merging L hG_ptr hT hsee, hm_term⟩
  dsimp only [StageExitEq, arbStep] at hq_m_ref hsM_deq
  let sM := (slufStep L)^[t_m + 1] sG
  have hsM_iter_inv : ∀ k,
      PointerValid idg ((stepMerging idg)^[k] sG.data).support
        ((stepMerging idg)^[k] sG.data).cid ((stepMerging idg)^[k] sG.data).pointer ∧
      AnyonParityValid idg S ((stepMerging idg)^[k] sG.data) ∧
      ((stepMerging idg)^[k] sG.data).support = sG.data.support ∧
      (∀ v, ((stepMerging idg)^[k] sG.data).defect v = decide (v ∈ S)) ∧
      ((stepMerging idg)^[k] sG.data).correction = ∅ := by
    intro k
    induction k with
    | zero => exact ⟨hG_ptr, hG_par, rfl, hG_def, hG_cor⟩
    | succ k ih =>
      obtain ⟨hp, hpa, hsup, hdef, hcor⟩ := ih
      rw [Function.iterate_succ_apply']
      exact ⟨pointerValid_stepMerging hp, anyonParityValid_stepMerging hp hpa,
        by rw [stepMerging_support, hsup], fun v ↦ by rw [stepMerging_defect]; exact hdef v,
        by rw [stepMerging_correction, hcor]⟩
  obtain ⟨hMref_ptr, hMref_par, hMref_sup, hMref_def, hMref_cor⟩ := hsM_iter_inv t_m
  have hsM_quiesc : ∀ v, (stepMerging idg sM.data).busy v = false :=
    stepMerging_busy_false_of_fields idg hsM_deq.support hsM_deq.cid hsM_deq.anyon hq_m_ref
  -- 3. Stage `.presyncing` (`L.span` timesteps) + execute `.presyncing` (`1` timestep).
  have hP_stage := sluf_staging_sync L (s₀ := sM) (stArb := .merging) (stFixed := .presyncing)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) hsM_cs hsM_cd hsM_cb hsM_nb hsM_ns hsM_quiesc
  let sP0 := (slufStep L)^[L.span] sM
  have hsP0_deq : DataEq sP0.data ((stepMerging idg)^[t_m] sG.data) :=
    ⟨hP_stage.2.2.2.2.2.1.trans hsM_deq.defect, hP_stage.2.2.2.2.2.2.1.trans hsM_deq.active,
     hP_stage.2.2.2.2.2.2.2.1.trans hsM_deq.cid, hP_stage.2.2.2.2.2.2.2.2.1.trans hsM_deq.anyon,
     hP_stage.2.2.2.2.2.2.2.2.2.1.trans hsM_deq.pointer,
     hP_stage.2.2.2.2.2.2.2.2.2.2.1.trans hsM_deq.support,
     hP_stage.2.2.2.2.2.2.2.2.2.2.2.trans hsM_deq.correction⟩
  have hsP0_ptr : PointerValid idg sP0.data.support sP0.data.cid sP0.data.pointer := by
    rw [hsP0_deq.support, hsP0_deq.cid, hsP0_deq.pointer]; exact hMref_ptr
  have hsP0_par : AnyonParityValid idg S sP0.data :=
    hMref_par.of_support_anyon_eq hsP0_deq.support hsP0_deq.anyon
  have hsP0_qm : ∀ v, (stepMerging idg sP0.data).busy v = false :=
    stepMerging_busy_false_of_fields idg hsP0_deq.support hsP0_deq.cid hsP0_deq.anyon hq_m_ref
  let sP := slufStep L sP0
  have hP_data := slufStep_data_fixed_lockstep L (st := .presyncing) (Or.inr (Or.inl rfl))
    hP_stage.2.2.2.2.1
  have hP_sig := slufStep_signals_fixed_lockstep L (st := .presyncing) (Or.inr (Or.inl rfl))
    hP_stage.2.1 hP_stage.2.2.2.2.1
  have hP_ctrl : sP.ctrlStage = .syncing ∧ sP.ctrlCountdown = L.span := by
    have h := slufStep_ctrl L sP0
    rw [advanceLocalController_eq, hP_stage.2.1, hP_stage.1] at h
    exact ⟨h.1, h.2⟩
  have hP_nodes : ∀ v, sP.nodeStage v = .syncing := by
    intro v
    have hst := slufStep_nodeStaging L sP0 v
    rw [hst.1, (hP_stage.2.2.2.2.1 v).1, (hP_stage.2.2.2.2.1 v).2]; rfl
  have hP_deq : DataEq sP.data (stepPresyncing idg sP0.data) :=
    ⟨hP_data.1, hP_data.2.1, hP_data.2.2.1, hP_data.2.2.2.1, hP_data.2.2.2.2.1,
     hP_data.2.2.2.2.2.1, hP_data.2.2.2.2.2.2⟩
  -- 4. Run `.syncing` to quiescence via Doppler + Countdown Safety.
  have hsync_congr_iter : ∀ k,
      DataEq ((stepSyncing idg)^[k] sP.data) ((stepSyncing idg)^[k] (stepPresyncing idg sP0.data)) ∧
      (stepSyncing idg ((stepSyncing idg)^[k] sP.data)).busy =
        (stepSyncing idg ((stepSyncing idg)^[k] (stepPresyncing idg sP0.data))).busy := by
    intro k
    induction k with
    | zero => exact ⟨hP_deq, (stepSyncing_congr idg hP_deq).2⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := (stepSyncing_congr idg ih.1).1
      exact ⟨h1, (stepSyncing_congr idg h1).2⟩
  have hs_term : ∀ t ≥ Fintype.card V, ∀ v,
      (stepSyncing idg ((stepSyncing idg)^[t] sP.data)).busy v = false := by
    have hqN := syncing_terminates idg sP.data
    have hstay : ∀ d, DataEq ((stepSyncing idg)^[Fintype.card V + d] sP.data)
        ((stepSyncing idg)^[Fintype.card V] sP.data) := by
      intro d
      induction d with
      | zero => exact DataEq.refl _
      | succ d ih =>
        rw [show Fintype.card V + (d + 1) = (Fintype.card V + d) + 1 by omega,
          Function.iterate_succ_apply']
        exact (stepSyncing_congr idg ih).1.trans (stepSyncing_dataEq_of_quiescent idg hqN)
    intro t ht v
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [congrFun (stepSyncing_congr idg (hstay d)).2 v]
    exact hqN v
  have hs_doppler : ∀ T > L.span,
      controllerSeesBusy L (fun t v ↦ match t with
        | 0 => false | k + 1 => (stepSyncing idg ((stepSyncing idg)^[k] sP.data)).busy v) T →
      ∃ T', 1 ≤ T' ∧ T' < T ∧ T - T' ≤ 2 ∧
        controllerSeesBusy L (fun t v ↦ match t with
          | 0 => false | k + 1 => (stepSyncing idg ((stepSyncing idg)^[k] sP.data)).busy v) T' := by
    intro T hT hsee
    have hsee' : controllerSeesBusy L (fun t v ↦ match t with
        | 0 => false | k + 1 =>
          (stepSyncing idg ((stepSyncing idg)^[k] (stepPresyncing idg sP0.data))).busy v) T := by
      obtain ⟨t, v, ht1, hbt, hTeq⟩ := (controllerSeesBusy_iff L _ T).mp hsee
      cases t with
      | zero => omega
      | succ k =>
        refine (controllerSeesBusy_iff L _ T).mpr ⟨k + 1, v, ht1, ?_, hTeq⟩
        dsimp only at hbt ⊢
        rwa [← congrFun (hsync_congr_iter k).2 v]
    obtain ⟨T', h1, h2, h3, hsee''⟩ :=
      doppler_effect_syncing L hfurthest hsP0_ptr hsP0_par hsP0_qm hT hsee'
    obtain ⟨t, v, ht1, hbt, hTeq⟩ := (controllerSeesBusy_iff L _ T').mp hsee''
    cases t with
    | zero => omega
    | succ k =>
      refine ⟨T', h1, h2, h3, (controllerSeesBusy_iff L _ T').mpr ⟨k + 1, v, ht1, ?_, hTeq⟩⟩
      dsimp only at hbt ⊢
      rwa [congrFun (hsync_congr_iter k).2 v]
  obtain ⟨t_s, ht_s_le, _, hq_s_ref, hsS_deq, hsS_cs, hsS_cd, hsS_cb, _, hsS_nb, hsS_ns⟩ :=
    sluf_run_arbitrary_stage L (s₀ := sP) (stArb := .syncing) (W := L.span)
      (B := Fintype.card V) (Or.inr (Or.inl rfl)) hspan1 (fun _ ↦ le_rfl) (by intro h; cases h)
      hP_ctrl.1 hP_ctrl.2 hP_sig.1 hP_sig.2.1 hP_sig.2.2.1 hP_nodes ⟨hs_doppler, hs_term⟩
  dsimp only [StageExitEq, arbStep] at hq_s_ref hsS_deq
  let sS := (slufStep L)^[t_s + 1] sP
  have hsync_pres : ∀ k,
      ((stepSyncing idg)^[k] sP.data).support = sP0.data.support ∧
      ((stepSyncing idg)^[k] sP.data).cid = sP0.data.cid ∧
      ((stepSyncing idg)^[k] sP.data).pointer = sP0.data.pointer ∧
      ((stepSyncing idg)^[k] sP.data).anyon = sP0.data.anyon ∧
      ((stepSyncing idg)^[k] sP.data).defect = sP0.data.defect ∧
      ((stepSyncing idg)^[k] sP.data).correction = sP0.data.correction := by
    intro k
    induction k with
    | zero =>
      exact ⟨hP_deq.support.trans (stepPresyncing_support idg sP0.data),
        hP_deq.cid.trans (stepPresyncing_cid idg sP0.data),
        hP_deq.pointer.trans (stepPresyncing_pointer idg sP0.data),
        hP_deq.anyon.trans (stepPresyncing_anyon idg sP0.data),
        hP_deq.defect.trans (stepPresyncing_defect idg sP0.data),
        hP_deq.correction.trans (stepPresyncing_correction idg sP0.data)⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨by rw [stepSyncing_support]; exact ih.1, by rw [stepSyncing_cid]; exact ih.2.1,
        by rw [stepSyncing_pointer]; exact ih.2.2.1, by rw [stepSyncing_anyon]; exact ih.2.2.2.1,
        by rw [stepSyncing_defect]; exact ih.2.2.2.2.1,
        by rw [stepSyncing_correction]; exact ih.2.2.2.2.2⟩
  have hsS_quiesc : ∀ v, (stepSyncing idg sS.data).busy v = false := fun v ↦ by
    rw [congrFun (stepSyncing_congr idg hsS_deq).2 v]; exact hq_s_ref v
  have hq_s_pre : ∀ v,
      (stepSyncing idg ((stepSyncing idg)^[t_s] (stepPresyncing idg sP0.data))).busy v = false :=
    fun v ↦ by rw [← congrFun (hsync_congr_iter t_s).2 v]; exact hq_s_ref v
  have hact_correct := presyncing_syncing_correct idg hS hsP0_ptr hsP0_par hsP0_qm hq_s_pre
  have hsS_act_iff : ∀ v, sS.data.active v = true ↔
      ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sS.data.support v) := by
    intro v
    have ha1 : sS.data.active v =
        ((stepSyncing idg)^[t_s] (stepPresyncing idg sP0.data)).active v := by
      rw [congrFun hsS_deq.active v, congrFun (hsync_congr_iter t_s).1.active v]
    have hsup1 : sS.data.support = sP0.data.support := hsS_deq.support.trans (hsync_pres t_s).1
    rw [ha1, hsup1]
    exact hact_correct v
  -- Notice `∃ v, sP.activeSignal v = true ↔ ∃ v, sS.data.active v = true`!
  have hsig_act_iff : (∃ v, sP.activeSignal v = true) ↔ (∃ v, sS.data.active v = true) := by
    have hsp_as : ∀ v, sP.activeSignal v = (stepPresyncing idg sP0.data).active v := by
      intro v; simpa using hP_sig.2.2.2 v
    constructor
    · rintro ⟨r, hr⟩
      rw [hsp_as r] at hr
      refine ⟨r, ?_⟩
      rw [congrFun hsS_deq.active r, congrFun (hsync_congr_iter t_s).1.active r]
      exact (stepSyncing_active_iff idg (stepPresyncing idg sP0.data) t_s r).mpr
        ⟨r, hr, SimpleGraph.Reachable.refl r, by simp⟩
    · rintro ⟨v, hv⟩
      rw [congrFun hsS_deq.active v, congrFun (hsync_congr_iter t_s).1.active v] at hv
      obtain ⟨r, hr, _, _⟩ := (stepSyncing_active_iff idg (stepPresyncing idg sP0.data) t_s v).mp hv
      exact ⟨r, (hsp_as r).symm ▸ hr⟩
  -- 5. Stage the next fixed-duration stage (`.growing` or `.burning`) for `L.span` timesteps!
  let totalT := 1 + (t_m + 1) + L.span + 1 + (t_s + 1) + L.span
  have htotal_le : totalT ≤ 3 * Fintype.card V + 6 * L.span + 10 := by
    dsimp only [totalT]; omega
  have htotal_eq : (slufStep L)^[L.span] sS = (slufStep L)^[totalT] s := by
    dsimp only [sS, sP, sP0, sM, sG, totalT]
    rw [← Function.iterate_succ_apply (slufStep L) (t_m + 1) s,
      ← Function.iterate_add_apply (slufStep L) L.span (t_m + 1 + 1) s,
      ← Function.iterate_succ_apply' (slufStep L) (L.span + (t_m + 1 + 1)) s,
      ← Function.iterate_add_apply (slufStep L) (t_s + 1) (L.span + (t_m + 1 + 1) + 1) s,
      ← Function.iterate_add_apply (slufStep L) L.span
        (t_s + 1 + (L.span + (t_m + 1 + 1) + 1)) s]
    congr 1; omega
  have hsS_sup : sS.data.support = (growthRoundSupport idg S)^[r + 1] (fun _ ↦ .zero) := by
    rw [hsS_deq.support, (hsync_pres t_s).1, hsP0_deq.support, hMref_sup, hG_sup]
  have hsS_ptr : PointerValid idg sS.data.support sS.data.cid sS.data.pointer := by
    rw [hsS_deq.support, (hsync_pres t_s).1, hsS_deq.cid, (hsync_pres t_s).2.1,
      hsS_deq.pointer, (hsync_pres t_s).2.2.1]
    exact hsP0_ptr
  have hsS_par : AnyonParityValid idg S sS.data :=
    hsP0_par.of_support_anyon_eq (hsS_deq.support.trans (hsync_pres t_s).1)
      (hsS_deq.anyon.trans (hsync_pres t_s).2.2.2.1)
  have hsS_def : ∀ v, sS.data.defect v = decide (v ∈ S) := fun v ↦ by
    rw [congrFun hsS_deq.defect v, congrFun (hsync_pres t_s).2.2.2.2.1 v,
      congrFun hsP0_deq.defect v]
    exact hMref_def v
  have hsS_cor : sS.data.correction = ∅ := by
    rw [hsS_deq.correction, (hsync_pres t_s).2.2.2.2.2, hsP0_deq.correction, hMref_cor]
  refine ⟨totalT, htotal_le, ?_⟩
  rw [← htotal_eq]
  by_cases hex : ∃ v, sP.activeSignal v = true
  · left
    have hcs_g : sS.ctrlStage = .growing := by
      simp only [↓reduceIte, hex] at hsS_cs; exact hsS_cs
    have hG_stage := sluf_staging_sync L (s₀ := sS) (stArb := .syncing) (stFixed := .growing)
      (Or.inr (Or.inl rfl)) (Or.inl rfl) hcs_g hsS_cd hsS_cb hsS_nb hsS_ns hsS_quiesc
    let sN := (slufStep L)^[L.span] sS
    have hN_act : ∀ v, sN.data.active v = true ↔
        ClusterActive idg.toDecodingGraph S (clusterSubgraph idg sN.data.support v) := by
      intro v
      rw [congrFun hG_stage.2.2.2.2.2.2.1 v, hG_stage.2.2.2.2.2.2.2.2.2.2.1]
      exact hsS_act_iff v
    refine ⟨⟨hG_stage.1, hG_stage.2.1, hG_stage.2.2.1, hG_stage.2.2.2.1, hG_stage.2.2.2.2.1,
      ⟨rfl, hG_stage.2.2.2.2.2.2.2.2.2.2.1.trans hsS_sup, hN_act,
       by rw [hG_stage.2.2.2.2.2.2.2.2.2.2.1, hG_stage.2.2.2.2.2.2.2.1,
            hG_stage.2.2.2.2.2.2.2.2.2.1]; exact hsS_ptr,
       hsS_par.of_support_anyon_eq hG_stage.2.2.2.2.2.2.2.2.2.2.1 hG_stage.2.2.2.2.2.2.2.2.1,
       fun v ↦ by rw [congrFun hG_stage.2.2.2.2.2.1 v]; exact hsS_def v,
       hG_stage.2.2.2.2.2.2.2.2.2.2.2.trans hsS_cor⟩⟩, ?_⟩
    obtain ⟨v₀, hv₀⟩ := hsig_act_iff.mp hex
    exact ⟨v₀, by rw [congrFun hG_stage.2.2.2.2.2.2.1 v₀]; exact hv₀⟩
  · right
    have hcs_b : sS.ctrlStage = .burning := by
      simp only [↓reduceIte, hex] at hsS_cs; exact hsS_cs
    have hB_stage := sluf_staging_sync L (s₀ := sS) (stArb := .syncing) (stFixed := .burning)
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
      hcs_b hsS_cd hsS_cb hsS_nb hsS_ns hsS_quiesc
    let sN := (slufStep L)^[L.span] sS
    have hN_sup : sN.data.support = sP0.data.support :=
      hB_stage.2.2.2.2.2.2.2.2.2.2.1.trans (hsS_deq.support.trans (hsync_pres t_s).1)
    have hN_cid : sN.data.cid = sP0.data.cid :=
      hB_stage.2.2.2.2.2.2.2.1.trans (hsS_deq.cid.trans (hsync_pres t_s).2.1)
    have hN_anyon : sN.data.anyon = sP0.data.anyon :=
      hB_stage.2.2.2.2.2.2.2.2.1.trans (hsS_deq.anyon.trans (hsync_pres t_s).2.2.2.1)
    refine ⟨hB_stage.1, hB_stage.2.1, hB_stage.2.2.1, hB_stage.2.2.2.1, hB_stage.2.2.2.2.1,
      by rw [hB_stage.2.2.2.2.2.2.2.2.2.2.1, hB_stage.2.2.2.2.2.2.2.1,
        hB_stage.2.2.2.2.2.2.2.2.2.1]; exact hsS_ptr,
      hsS_par.of_support_anyon_eq hB_stage.2.2.2.2.2.2.2.2.2.2.1 hB_stage.2.2.2.2.2.2.2.2.1,
      stepMerging_busy_false_of_fields idg hN_sup hN_cid hN_anyon hsP0_qm,
      fun v hact ↦ ?_,
      fun v ↦ by rw [congrFun hB_stage.2.2.2.2.2.1 v]; exact hsS_def v,
      hB_stage.2.2.2.2.2.2.2.2.2.2.2.trans hsS_cor⟩
    rw [hB_stage.2.2.2.2.2.2.2.2.2.2.1] at hact
    have ht := (hsS_act_iff v).mpr hact
    exact hex (hsig_act_iff.mpr ⟨v, ht⟩)

/-- **End-to-End Strictly Local Union-Find (SLUF) Decoding Correctness & Runtime Theorem**
(`main.tex`, Sections 4.1–4.3, Algorithms 5–6):
on any local decoding graph `L` whose boundary nodes have degree `≤ 1`, whose furthest nodes
(`hop v = span`) lie in `L.boundary`, and where every node lies within graph distance `≤ D` of
some boundary node, running `slufStep L` from `slufInit L S` (for any `S ⊆ L.bulk`) terminates
with controller and every node in `.done` within at most
`(2 * D + 1) * (3 * N + 6 * span + 10) + (N + 3 * span + 5)` timesteps, outputting a valid
correction `C ⊆ L.graph.edgeSet` satisfying `L.syndrome C = S`. -/
theorem sluf_decodes_correctly (L : LocalDecodingGraph V) [DecidableRel L.graph.Adj]
    (hbdry : ∀ b ∈ L.boundary, L.graph.degree b ≤ 1)
    (hfurthest : ∀ v : V, L.hop v = L.span → v ∈ L.boundary)
    {S : Finset V} (hS : S ⊆ L.bulk)
    (D : ℕ) (hD : ∀ v : V, ∃ b ∈ L.boundary, L.graph.Reachable v b ∧ L.graph.dist v b ≤ D) :
    ∃ t ≤ (2 * D + 1) * (3 * Fintype.card V + 6 * L.span + 10) +
        (Fintype.card V + 3 * L.span + 5),
      let sEnd := (slufStep L)^[t] (slufInit L S)
      sEnd.ctrlStage = .done ∧
      (∀ v : V, sEnd.nodeStage v = .done) ∧
      (∀ e ∈ sEnd.data.correction, e ∈ L.graph.edgeSet) ∧
      L.syndrome sEnd.data.correction = S := by
  let idg := L.toIndexedDecodingGraph
  have hspan1 := L.one_le_span
  have hreach_burn : ∀ k : ℕ, k ≤ 2 * D → ∀ s : SLUFState V,
      SLUFValidRound L S (2 * D - k) s →
      ∃ t ≤ (k + 1) * (3 * Fintype.card V + 6 * L.span + 10),
        let sB := (slufStep L)^[t] s
        sB.ctrlStage = .burning ∧ sB.ctrlCountdown = 0 ∧
        sB.ctrlBusySignal = false ∧ (∀ v, sB.busySignal v = false) ∧
        (∀ v, sB.nodeStage v = .burning ∧ sB.nodeCountdown v = 0) ∧
        PointerValid idg sB.data.support sB.data.cid sB.data.pointer ∧
        AnyonParityValid idg S sB.data ∧
        (∀ v, (stepMerging idg sB.data).busy v = false) ∧
        (∀ v, ¬ ClusterActive L.toDecodingGraph S (clusterSubgraph idg sB.data.support v)) ∧
        (∀ v, sB.data.defect v = decide (v ∈ S)) ∧
        sB.data.correction = ∅ := by
    intro k
    induction k with
    | zero =>
      intro _ s hround
      obtain ⟨t, ht, hres⟩ := sluf_one_round L hfurthest hS hround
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
        have hact := (hnext.data_valid.active_iff v₀).mp hv₀
        rw [hnext.data_valid.support_eq, Nat.sub_zero, hsup_eq] at hact
        exact hno_act0 v₀ hact
      · exact ⟨t, by omega, hburn⟩
    | succ k ih =>
      intro hk s hround
      obtain ⟨t₁, ht₁, hres⟩ := sluf_one_round L hfurthest hS hround
      rcases hres with ⟨hnext, _⟩ | hburn
      · have heq : 2 * D - (k + 1) + 1 = 2 * D - k := by omega
        rw [heq] at hnext
        obtain ⟨t₂, ht₂, hburn2⟩ := ih (by omega) ((slufStep L)^[t₁] s) hnext
        refine ⟨t₁ + t₂, by nlinarith, ?_⟩
        rw [add_comm t₁ t₂, Function.iterate_add_apply]
        exact hburn2
      · exact ⟨t₁, by nlinarith, hburn⟩
  have hinit0 : SLUFValidRound L S (2 * D - 2 * D) (slufInit L S) := by
    rw [Nat.sub_self]; exact slufValidRound_init L hS
  obtain ⟨t₁, ht₁, hB_cs, hB_cd, _, _, hB_nodes, hB_ptr, hB_par, hB_qm, hB_inact, hB_def, hB_cor⟩ :=
    hreach_burn (2 * D) le_rfl (slufInit L S) hinit0
  let sB := (slufStep L)^[t₁] (slufInit L S)
  -- Execute `.burning` in 1 lockstep timestep.
  let sPeel0 := slufStep L sB
  have hB_data := slufStep_data_fixed_lockstep L (st := .burning) (Or.inr (Or.inr rfl)) hB_nodes
  have hB_sig := slufStep_signals_fixed_lockstep L (st := .burning) (Or.inr (Or.inr rfl))
    hB_cd hB_nodes
  have hB_ctrl : sPeel0.ctrlStage = .peeling ∧ sPeel0.ctrlCountdown = L.span + 1 := by
    have h := slufStep_ctrl L sB
    rw [advanceLocalController_eq, hB_cd, hB_cs] at h
    exact ⟨h.1, h.2⟩
  have hB_nodes' : ∀ v, sPeel0.nodeStage v = .peeling := by
    intro v
    have hst := slufStep_nodeStaging L sB v
    rw [hst.1, (hB_nodes v).1, (hB_nodes v).2]; rfl
  have hsPeel0_inv : PeelingInv idg S sPeel0.data := by
    have hinv0 := peelingInv_of_burning idg hS hB_ptr hB_par hB_qm hB_inact hB_def hB_cor
    have hbd_eq : bulkDefects idg sPeel0.data = bulkDefects idg (stepBurning sB.data) := by
      dsimp only [sPeel0, sB]
      ext v; simp only [mem_bulkDefects_iff, congrFun hB_data.1 v]
    exact ⟨by rw [hB_data.2.2.2.2.2.1]; exact hinv0.acyclic,
      by rw [hB_data.2.2.2.2.2.1, hB_data.2.2.1]; exact hinv0.nonisolated_reaches_root,
      by rw [hB_data.2.2.2.2.2.1, hB_data.2.2.1]; exact hinv0.unique_root,
      by rw [hB_data.2.2.2.2.2.1, hB_data.2.2.1, hB_data.1]; exact hinv0.isolated_nonroot_no_defect,
      by rw [hB_data.2.2.1, hB_data.1]; exact hinv0.nonroot_boundary_no_defect,
      by rw [hB_data.2.2.2.2.2.1, hB_data.2.2.1, hB_data.1]; exact hinv0.bulk_root_even_defects,
      by rw [hB_data.2.2.2.2.2.2, hbd_eq]; exact hinv0.syndrome_conserved,
      by rw [hB_data.2.2.2.2.2.2]; exact hinv0.correction_edges,
      by rw [hB_data.2.2.2.2.2.2, hB_data.2.2.2.2.2.1]; exact hinv0.correction_not_full⟩
  -- Run `.peeling` to quiescence via Doppler + Countdown Safety.
  have hp_term : ∀ t ≥ Fintype.card V, ∀ v,
      (stepPeeling idg ((stepPeeling idg)^[t] sPeel0.data)).busy v = false := by
    obtain ⟨t₀, ht₀_le, ht₀_q⟩ := peeling_terminates idg sPeel0.data
    have hstay : ∀ d, PeelEq ((stepPeeling idg)^[t₀ + d] sPeel0.data)
        ((stepPeeling idg)^[t₀] sPeel0.data) := by
      intro d
      induction d with
      | zero => exact PeelEq.refl _
      | succ d ih =>
        rw [show t₀ + (d + 1) = (t₀ + d) + 1 by omega, Function.iterate_succ_apply']
        exact (stepPeeling_peelEq_congr idg ih).1.trans (stepPeeling_peelEq_of_quiescent idg ht₀_q)
    intro t ht v
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_trans ht₀_le ht)
    rw [congrFun (stepPeeling_peelEq_congr idg (hstay d)).2 v]
    exact ht₀_q v
  obtain ⟨t_p, ht_p_le, _, hq_p_ref, hsD0_deq, hsD0_cs, hsD0_cd, hsD0_cb, _, hsD0_nb, hsD0_ns⟩ :=
    sluf_run_arbitrary_stage L (s₀ := sPeel0) (stArb := .peeling) (W := L.span + 1)
      (B := Fintype.card V) (Or.inr (Or.inr rfl)) (by omega) (by intro h; cases h)
      (by intro h; cases h) hB_ctrl.1 hB_ctrl.2 hB_sig.1 hB_sig.2.1 hB_sig.2.2.1 hB_nodes'
      ⟨fun T hT hsee ↦ doppler_effect_peeling L sPeel0.data hT hsee, hp_term⟩
  dsimp only [StageExitEq, arbStep] at hq_p_ref hsD0_deq
  let sD0 := (slufStep L)^[t_p + 1] sPeel0
  have hsD0_quiesc : ∀ v, (stepPeeling idg sD0.data).busy v = false := fun v ↦ by
    rw [congrFun (stepPeeling_peelEq_congr idg hsD0_deq).2 v]; exact hq_p_ref v
  have hpeel_iter_inv : ∀ k, PeelingInv idg S ((stepPeeling idg)^[k] sPeel0.data) := by
    intro k
    induction k with
    | zero => exact hsPeel0_inv
    | succ k ih => rw [Function.iterate_succ_apply']; exact peelingInv_stepPeeling idg hbdry ih
  have hcorr_res := peeling_quiescent_correct idg (hpeel_iter_inv t_p) hq_p_ref
  -- Stage `.done` for `L.span` timesteps so every node reaches `.done` as well.
  have hD_stage := sluf_staging_sync L (s₀ := sD0) (stArb := .peeling) (stFixed := .done)
    (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (Or.inr rfl)))
    hsD0_cs hsD0_cd hsD0_cb hsD0_nb hsD0_ns hsD0_quiesc
  let sEnd := (slufStep L)^[L.span] sD0
  have htotal : sEnd = (slufStep L)^[t₁ + 1 + (t_p + 1) + L.span] (slufInit L S) := by
    dsimp only [sEnd, sD0, sPeel0, sB]
    rw [← Function.iterate_succ_apply' (slufStep L) t₁ (slufInit L S),
      ← Function.iterate_add_apply (slufStep L) (t_p + 1) (t₁ + 1) (slufInit L S),
      ← Function.iterate_add_apply (slufStep L) L.span (t_p + 1 + (t₁ + 1)) (slufInit L S)]
    congr 1; omega
  refine ⟨t₁ + 1 + (t_p + 1) + L.span, by omega, ?_⟩
  rw [← htotal]
  have hcor_eq : sEnd.data.correction = ((stepPeeling idg)^[t_p] sPeel0.data).correction :=
    hD_stage.2.2.2.2.2.2.2.2.2.2.2.trans hsD0_deq.correction
  refine ⟨hD_stage.1, fun v ↦ (hD_stage.2.2.2.2.1 v).1,
    by rw [hcor_eq]; exact hcorr_res.2.1, by rw [hcor_eq]; exact hcorr_res.2.2⟩

/-- **End-to-End 2D Surface Code SLUF Decoding Theorem**: on `surfaceCode2DLocal d` (`d ≥ 2`),
for any error `E ⊆ E(G)`, SLUF terminates with controller and every node in `.done` within
`O(d · N)` timesteps, outputs a valid correction `C` with `σ(C) = σ(E)`, and satisfies Lemma 1
(`IsLeftoverDecomp`). -/
theorem sluf_surfaceCode2D_decodes_correctly {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 (SurfaceVert2D d))}
    (hE : ∀ e ∈ E, e ∈ (surfaceCode2D d).graph.edgeSet) :
    let L := surfaceCode2DLocal d (by omega)
    let S := (surfaceCode2D d).syndrome E
    ∃ t ≤ (2 * (d / 2) + 1) * (3 * Fintype.card (SurfaceVert2D d) + 6 * L.span + 10) +
        (Fintype.card (SurfaceVert2D d) + 3 * L.span + 5),
      let sEnd := (slufStep L)^[t] (slufInit L S)
      sEnd.ctrlStage = .done ∧
      (∀ v : SurfaceVert2D d, sEnd.nodeStage v = .done) ∧
      (∀ e ∈ sEnd.data.correction, e ∈ (surfaceCode2D d).graph.edgeSet) ∧
      (surfaceCode2D d).syndrome sEnd.data.correction = S ∧
      IsLeftoverDecomp (surfaceCode2D d) (E ∆ sEnd.data.correction) := by
  intro L S
  have hdg : L.toDecodingGraph = surfaceCode2D d := surfaceCode2DLocal_toDecodingGraph d (by omega)
  have hgraph : L.graph = (surfaceCode2D d).graph := congrArg DecodingGraph.graph hdg
  have hbdry_eq : L.boundary = (surfaceCode2D d).boundary := congrArg DecodingGraph.boundary hdg
  have hS_sub : S ⊆ L.bulk := by
    rw [show L.bulk = (surfaceCode2D d).bulk from congrArg DecodingGraph.bulk hdg]
    exact (surfaceCode2D d).syndrome_subset_bulk E
  have hbdry : ∀ b ∈ L.boundary, L.graph.degree b ≤ 1 := by
    intro b hb
    have hb' : b ∈ (surfaceCode2D d).boundary := by simpa [hbdry_eq] using hb
    have hdeg1 := surfaceCode2D_boundary_degree_one (by omega) hb'
    have hnb : L.graph.neighborFinset b = (surfaceCode2D d).graph.neighborFinset b := by
      ext u; simp [SimpleGraph.mem_neighborFinset, hgraph]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, SimpleGraph.card_neighborFinset_eq_degree]
    exact le_of_eq hdeg1
  have hfurthest : ∀ v : SurfaceVert2D d, L.hop v = L.span → v ∈ L.boundary := by
    intro v hv
    have heq := (surfaceCode2DLocal_hop_eq_span_iff d (by omega) v).mp hv
    rw [heq, hbdry_eq, mem_surfaceBoundary2D_iff]
    exact Or.inl rfl
  have hD : ∀ v : SurfaceVert2D d,
      ∃ b ∈ L.boundary, L.graph.Reachable v b ∧ L.graph.dist v b ≤ d / 2 := by
    intro v
    obtain ⟨b, hb, hdist⟩ := surfaceCode2D_exists_boundary_dist_le v
    rw [hgraph, hbdry_eq]
    exact ⟨b, hb, surfaceCode2D_connected hd v b, hdist⟩
  obtain ⟨t, ht, hdone, hnodes, hedges, hsyn⟩ :=
    sluf_decodes_correctly L hbdry hfurthest hS_sub (d / 2) hD
  have hedges' : ∀ e ∈ ((slufStep L)^[t] (slufInit L S)).data.correction,
      e ∈ (surfaceCode2D d).graph.edgeSet := by simpa [hgraph] using hedges
  have hsyn' : (surfaceCode2D d).syndrome ((slufStep L)^[t] (slufInit L S)).data.correction = S :=
    by simpa [hdg] using hsyn
  exact ⟨t, ht, hdone, hnodes, hedges', hsyn',
    surfaceCode2D_leftover_decomposition (by omega) hE hedges' hsyn'⟩

/-- **End-to-End 3D Surface Code SLUF Decoding Theorem**: on `surfaceCode3DLocal d τ`
(`d ≥ 2`, `τ ≥ 1`), for any 3D spacetime error `E ⊆ E(G)`, SLUF terminates with controller and
every node in `.done` within `O(d · (N + span))` timesteps, outputs a valid correction `C` with
`σ(C) = σ(E)`, and satisfies Lemma 1 (`IsLeftoverDecomp`). -/
theorem sluf_surfaceCode3D_decodes_correctly {d τ : ℕ} (hd : 2 ≤ d) (hτ : 1 ≤ τ)
    {E : Finset (Sym2 (SurfaceVert3D d τ))}
    (hE : ∀ e ∈ E, e ∈ (surfaceCode3D d τ).graph.edgeSet) :
    let L := surfaceCode3DLocal d τ (by omega) hτ
    let S := (surfaceCode3D d τ).syndrome E
    ∃ t ≤ (2 * (d / 2) + 1) * (3 * Fintype.card (SurfaceVert3D d τ) + 6 * L.span + 10) +
        (Fintype.card (SurfaceVert3D d τ) + 3 * L.span + 5),
      let sEnd := (slufStep L)^[t] (slufInit L S)
      sEnd.ctrlStage = .done ∧
      (∀ v : SurfaceVert3D d τ, sEnd.nodeStage v = .done) ∧
      (∀ e ∈ sEnd.data.correction, e ∈ (surfaceCode3D d τ).graph.edgeSet) ∧
      (surfaceCode3D d τ).syndrome sEnd.data.correction = S ∧
      IsLeftoverDecomp (surfaceCode3D d τ) (E ∆ sEnd.data.correction) := by
  intro L S
  have hdg : L.toDecodingGraph = surfaceCode3D d τ :=
    surfaceCode3DLocal_toDecodingGraph d τ (by omega) hτ
  have hgraph : L.graph = (surfaceCode3D d τ).graph := congrArg DecodingGraph.graph hdg
  have hbdry_eq : L.boundary = (surfaceCode3D d τ).boundary := congrArg DecodingGraph.boundary hdg
  have hS_sub : S ⊆ L.bulk := by
    rw [show L.bulk = (surfaceCode3D d τ).bulk from congrArg DecodingGraph.bulk hdg]
    exact (surfaceCode3D d τ).syndrome_subset_bulk E
  have hbdry : ∀ b ∈ L.boundary, L.graph.degree b ≤ 1 := by
    intro b hb
    have hb' : b ∈ (surfaceCode3D d τ).boundary := by simpa [hbdry_eq] using hb
    have hdeg1 := surfaceCode3D_boundary_degree_one (by omega) hb'
    have hnb : L.graph.neighborFinset b = (surfaceCode3D d τ).graph.neighborFinset b := by
      ext u; simp [SimpleGraph.mem_neighborFinset, hgraph]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, SimpleGraph.card_neighborFinset_eq_degree]
    exact le_of_eq hdeg1
  have hfurthest : ∀ v : SurfaceVert3D d τ, L.hop v = L.span → v ∈ L.boundary := by
    intro v hv
    have heq := (surfaceCode3DLocal_hop_eq_span_iff d τ (by omega) hτ v).mp hv
    rw [heq, hbdry_eq, mem_surfaceBoundary3D_iff]
    exact Or.inl rfl
  have hD : ∀ v : SurfaceVert3D d τ,
      ∃ b ∈ L.boundary, L.graph.Reachable v b ∧ L.graph.dist v b ≤ d / 2 := by
    intro v
    obtain ⟨b, hb, hdist⟩ := surfaceCode3D_exists_boundary_dist_le v
    rw [hgraph, hbdry_eq]
    exact ⟨b, hb, surfaceCode3D_connected hd hτ v b, hdist⟩
  obtain ⟨t, ht, hdone, hnodes, hedges, hsyn⟩ :=
    sluf_decodes_correctly L hbdry hfurthest hS_sub (d / 2) hD
  have hedges' : ∀ e ∈ ((slufStep L)^[t] (slufInit L S)).data.correction,
      e ∈ (surfaceCode3D d τ).graph.edgeSet := by simpa [hgraph] using hedges
  have hsyn' :
      (surfaceCode3D d τ).syndrome ((slufStep L)^[t] (slufInit L S)).data.correction = S := by
    simpa [hdg] using hsyn
  exact ⟨t, ht, hdone, hnodes, hedges', hsyn',
    surfaceCode3D_leftover_decomposition (by omega) hE hedges' hsyn'⟩

end EndToEndSLUF

end Papers.arxiv_2305_18534
