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

public import Papers.arxiv_2305_18534.SyndromeValidation

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Burning and Peeling Correctness for Almost-Local Union-Find

Formalization of Algorithm 3 (`Burning`) and Algorithm 4 (`Peeling`), their structural and
algebraic invariants, and their `1`-timestep and `O(N)` termination guarantees (`main.tex`,
Sections 3.2.2–3.2.4, Algorithms 3–4).

## Main definitions

* `Papers.arxiv_2305_18534.bulkDefects`: finset of bulk vertices currently carrying a defect.
* `Papers.arxiv_2305_18534.PeelingInv`: full invariant maintained throughout `Peeling` (acyclic
  spanning forest, unique root per non-isolated component, boundary and parity invariants,
  syndrome conservation `σ(C) ∆ bulkDefects = S`, and edge validity).

## Main results

* `Papers.arxiv_2305_18534.grownGraph_stepBurning_eq_pointerGraph` and
  `Papers.arxiv_2305_18534.burning_is_spanning_forest`: Algorithm 3 (`Burning`) produces an
  acyclic rooted spanning forest of the clusters in `1` timestep (`main.tex`, Section 3.2.2,
  L1130–1162).
* `Papers.arxiv_2305_18534.peelingInv_of_burning`,
  `Papers.arxiv_2305_18534.peelingInv_stepPeeling`,
  `Papers.arxiv_2305_18534.peeling_quiescent_correct`, and
  `Papers.arxiv_2305_18534.peeling_terminates`: Algorithm 4 (`Peeling`) terminates in `≤ N`
  timesteps with a valid correction `C ⊆ E(G)` satisfying `σ(C) = S` (`main.tex`, Section 3.2.3,
  L1165–1194).
-/

public section

namespace Papers.arxiv_2305_18534

open scoped symmDiff

section BurningCorrectness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Burning Graph Identity** (`main.tex`, Section 3.2.2, Algorithm 3, L1148–1160):
under `PointerValid`, `stepBurning` deletes precisely those fully grown edges unused by either
endpoint's pointer, so the remaining `grownGraph` equals `pointerGraph idg s.pointer`. -/
theorem grownGraph_stepBurning_eq_pointerGraph (idg : IndexedDecodingGraph V) {s : ALUFState V}
    (hptr : PointerValid idg s.support s.cid s.pointer) :
    grownGraph idg (stepBurning s).support = pointerGraph idg s.pointer := by
  ext u v
  change (idg.graph.Adj u v ∧ (stepBurning s).support s(u, v) = .full) ↔
    (idg.graph.Adj u v ∧ (s.pointer u = some v ∨ s.pointer v = some u))
  rw [stepBurning_support_mk]
  constructor
  · rintro ⟨hadj, hfull⟩
    refine ⟨hadj, ?_⟩
    by_cases hcond : s.support s(u, v) = .full ∧ s.pointer u ≠ some v ∧ s.pointer v ≠ some u
    · simp [hcond] at hfull
    · simp only [hcond, ↓reduceIte] at hfull
      by_contra hneither
      push Not at hneither
      exact hcond ⟨hfull, hneither.1, hneither.2⟩
  · rintro ⟨hadj, hp⟩
    refine ⟨hadj, ?_⟩
    have hfull0 : s.support s(u, v) = .full := by
      rcases hp with h1 | h2
      · exact (hptr.pointer_spec h1).2.1
      · simpa [Sym2.eq_swap] using (hptr.pointer_spec h2).2.1
    rcases hp with h1 | h2
    · simp [h1, hfull0]
    · simp [h2, hfull0]

/-- **Burning Spanning-Forest Theorem** (`main.tex`, Section 3.2.2, L1130–1162):
starting from a quiescent `Merging` state under `PointerValid` and `AnyonParityValid`, a single
timestep of `stepBurning` produces an acyclic spanning forest with the exact same connected
components as `grownGraph idg s.support`, a unique minimum-ID root per component (a boundary node
whenever the component touches the boundary), and `busy = false` on all nodes. -/
theorem burning_is_spanning_forest (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    {S : Finset V} {s : ALUFState V}
    (hptr : PointerValid idg s.support s.cid s.pointer)
    (hpar : AnyonParityValid idg S s)
    (hquiesc : ∀ v : V, (stepMerging idg s).busy v = false) :
    let s' := stepBurning s
    (grownGraph idg s'.support).IsAcyclic ∧
    (∀ u v, (grownGraph idg s'.support).Reachable u v ↔ (grownGraph idg s.support).Reachable u v) ∧
    (∀ v, ∃! r, (grownGraph idg s'.support).Reachable v r ∧ s'.cid r = idg.nodeId r) ∧
    (∀ v b, b ∈ idg.boundary → (grownGraph idg s'.support).Reachable v b →
      ∃ r, (grownGraph idg s'.support).Reachable v r ∧ s'.cid r = idg.nodeId r ∧
        r ∈ idg.boundary) ∧
    (∀ v, s'.busy v = false) := by
  intro s'
  have hGeq : grownGraph idg s'.support = pointerGraph idg s.pointer :=
    grownGraph_stepBurning_eq_pointerGraph idg hptr
  have hm := merging_quiescent_correct idg hptr hpar hquiesc
  have hreach_iff : ∀ u v, (grownGraph idg s'.support).Reachable u v ↔
      (grownGraph idg s.support).Reachable u v := by
    intro u v
    rw [hGeq]
    exact ⟨fun h ↦ h.mono hptr.pointerGraph_le_grownGraph, fun h ↦ hm.2.1 u v h⟩
  refine ⟨?_, hreach_iff, ?_, ?_, fun v ↦ stepBurning_busy s v⟩
  · rw [hGeq]
    exact hptr.isAcyclic
  · intro v
    obtain ⟨r, hvr, hrcid, _, _⟩ := hm.2.2 v
    refine ⟨r, ⟨(hreach_iff v r).mpr hvr, by simp [s', hrcid]⟩, ?_⟩
    rintro r' ⟨hvr', hr'cid⟩
    simp only [s', stepBurning_cid] at hr'cid
    have hrr' : (grownGraph idg s.support).Reachable r r' :=
      hvr.symm.trans ((hreach_iff v r').mp hvr')
    apply idg.nodeId_injective
    rw [← hrcid, ← hr'cid]
    exact (hm.1 r r' hrr').symm
  · intro v b hb hvb
    obtain ⟨r, hvr, hrcid, hrmin, _⟩ := hm.2.2 v
    have hrb_le : idg.nodeId r ≤ idg.nodeId b := hrmin b ((hreach_iff v b).mp hvb)
    have hr_bdry : r ∈ idg.boundary := by
      by_contra hr_not
      have hr_bulk : r ∈ idg.bulk := by
        simpa [DecodingGraph.mem_boundary_iff] using hr_not
      have hlt := idg.boundary_lt_bulk (idg.mem_boundary_iff.mp hb) hr_bulk
      omega
    exact ⟨r, (hreach_iff v r).mpr hvr, by simp [s', hrcid], hr_bdry⟩

end BurningCorrectness

section PeelingCorrectness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finset of bulk vertices currently carrying a defect in ALUF state `s`. -/
def bulkDefects (idg : IndexedDecodingGraph V) (s : ALUFState V) : Finset V :=
  idg.bulk.filter (fun v ↦ s.defect v = true)

/-- Membership characterization of `bulkDefects`. -/
@[simp]
theorem mem_bulkDefects_iff (idg : IndexedDecodingGraph V) (s : ALUFState V) {v : V} :
    v ∈ bulkDefects idg s ↔ v ∈ idg.bulk ∧ s.defect v = true := by
  simp [bulkDefects]

/-- Structural and algebraic invariant maintained across every timestep of Algorithm 4 (`Peeling`,
`main.tex`, Section 3.2.3, L1165–1194). -/
structure PeelingInv (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (S : Finset V) (s : ALUFState V) : Prop where
  /-- The remaining fully grown graph is an acyclic forest. -/
  acyclic : (grownGraph idg s.support).IsAcyclic
  /-- Every non-isolated vertex reaches a root (`cid r = nodeId r`). -/
  nonisolated_reaches_root : ∀ v, (accessibles idg s.support v).Nonempty →
    ∃ r, (grownGraph idg s.support).Reachable v r ∧ s.cid r = idg.nodeId r
  /-- Each connected component contains at most one root. -/
  unique_root : ∀ r₁ r₂, (grownGraph idg s.support).Reachable r₁ r₂ →
    s.cid r₁ = idg.nodeId r₁ → s.cid r₂ = idg.nodeId r₂ → r₁ = r₂
  /-- Every isolated non-root vertex has already shed its defect. -/
  isolated_nonroot_no_defect : ∀ v, accessibles idg s.support v = ∅ →
    s.cid v ≠ idg.nodeId v → s.defect v = false
  /-- Non-root boundary nodes never carry a defect. -/
  nonroot_boundary_no_defect : ∀ b ∈ idg.boundary, s.cid b ≠ idg.nodeId b → s.defect b = false
  /-- Every bulk root's component contains an even number of defects. -/
  bulk_root_even_defects : ∀ r, s.cid r = idg.nodeId r → r ∈ idg.bulk →
    Even ((clusterFinset idg s.support r).filter (fun w ↦ s.defect w = true)).card
  /-- Syndrome conservation: `σ(correction) ∆ bulkDefects = S`. -/
  syndrome_conserved : idg.syndrome s.correction ∆ bulkDefects idg s = S
  /-- Every edge in `correction` belongs to `idg.graph.edgeSet`. -/
  correction_edges : ∀ e ∈ s.correction, e ∈ idg.graph.edgeSet
  /-- No edge already committed to `correction` remains fully grown. -/
  correction_not_full : ∀ e ∈ s.correction, s.support e ≠ .full

/-- **Burning → Peeling Handoff**: after `Merging` quiesces and all clusters are inactive,
`stepBurning` establishes `PeelingInv idg S`. -/
theorem peelingInv_of_burning (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    {S : Finset V} (hS : S ⊆ idg.bulk) {s : ALUFState V}
    (hptr : PointerValid idg s.support s.cid s.pointer)
    (hpar : AnyonParityValid idg S s)
    (hquiesc : ∀ v : V, (stepMerging idg s).busy v = false)
    (hinact : ∀ v : V, ¬ ClusterActive idg.toDecodingGraph S (clusterSubgraph idg s.support v))
    (hdef : ∀ v : V, s.defect v = decide (v ∈ S))
    (hcorr : s.correction = ∅) :
    PeelingInv idg S (stepBurning s) := by
  classical
  have hburn := burning_is_spanning_forest idg hptr hpar hquiesc
  have hm := merging_quiescent_correct idg hptr hpar hquiesc
  have hGeq : grownGraph idg (stepBurning s).support = pointerGraph idg s.pointer :=
    grownGraph_stepBurning_eq_pointerGraph idg hptr
  refine ⟨hburn.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v _
    obtain ⟨r, ⟨hvr, hrcid⟩, _⟩ := hburn.2.2.1 v
    exact ⟨r, hvr, hrcid⟩
  · intro r₁ r₂ hreach hr₁ hr₂
    obtain ⟨r, _, huniq⟩ := hburn.2.2.1 r₁
    have h1 := huniq r₁ ⟨SimpleGraph.Reachable.refl r₁, hr₁⟩
    have h2 := huniq r₂ ⟨hreach, hr₂⟩
    exact h1.trans h2.symm
  · intro v hempty hne
    rw [stepBurning_cid] at hne
    have hp_ne : s.pointer v ≠ none := fun hnone ↦ hne ((hptr.pointer_none_iff v).mp hnone)
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hp_ne
    have hadj : (grownGraph idg (stepBurning s).support).Adj v u := by
      rw [hGeq]
      exact ⟨(hptr.pointer_spec hu).1, Or.inl hu⟩
    have hmem : u ∈ accessibles idg (stepBurning s).support v :=
      (grownGraph_adj_iff_mem_accessibles idg _).mp hadj
    rw [hempty] at hmem
    cases hmem
  · intro b hb _
    rw [stepBurning_defect, hdef b]
    have hbnot : b ∉ S := fun h ↦ (idg.mem_boundary_iff.mp hb) (hS h)
    simp [hbnot]
  · intro r hrcid hrbulk
    rw [stepBurning_cid] at hrcid
    have hcomp_eq : clusterFinset idg (stepBurning s).support r =
        clusterFinset idg s.support r := by
      ext w
      simp only [mem_clusterFinset_iff]
      exact hburn.2.1 r w
    rw [hcomp_eq]
    have hfilt_eq :
        (clusterFinset idg s.support r).filter (fun w ↦ (stepBurning s).defect w = true) =
        S.filter (fun w ↦ w ∈ (clusterSubgraph idg s.support r).verts) := by
      ext w
      simp [stepBurning_defect, hdef, and_comm]
    rw [hfilt_eq]
    have hnotact := hinact r
    rw [cluster_active_iff_finset idg.toDecodingGraph hS
      (clusterSubgraph_connected idg s.support r)] at hnotact
    have hdisj : Disjoint idg.toDecodingGraph.boundary
        (Finset.univ.filter (fun w ↦ w ∈ (clusterSubgraph idg s.support r).verts)) := by
      rw [Finset.disjoint_left]
      intro b hb hw
      have hrb : (grownGraph idg s.support).Reachable r b := by
        simpa [mem_clusterSubgraph_verts_iff] using (Finset.mem_filter.mp hw).2
      obtain ⟨r₀, hrr₀, hr₀cid, hr₀min, _⟩ := hm.2.2 r
      have hr_eq : r = r₀ := by
        apply idg.nodeId_injective
        rw [← hrcid, ← hr₀cid]
        exact hm.1 r r₀ hrr₀
      subst hr_eq
      have hle : idg.nodeId r ≤ idg.nodeId b := hr₀min b hrb
      have hlt := idg.boundary_lt_bulk (idg.mem_boundary_iff.mp hb) hrbulk
      omega
    have hnotodd : ¬ Odd (S.filter (fun w ↦ w ∈ (clusterSubgraph idg s.support r).verts)).card :=
      fun hodd ↦ hnotact ⟨hodd, hdisj⟩
    exact Nat.not_odd_iff_even.mp hnotodd
  · rw [stepBurning_correction, hcorr, idg.syndrome_empty, ← Finset.bot_eq_empty, bot_symmDiff]
    ext v
    simp only [mem_bulkDefects_iff, stepBurning_defect, hdef, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
  · intro e he
    rw [stepBurning_correction, hcorr] at he
    cases he
  · intro e he
    rw [stepBurning_correction, hcorr] at he
    cases he

/-- Helper: under `PeelingInv`, no two peeling leaves are adjacent in `grownGraph`. -/
private theorem peeling_no_adjacent_leaves {idg : IndexedDecodingGraph V}
    [DecidableRel idg.graph.Adj] {S : Finset V} {s : ALUFState V}
    (hinv : PeelingInv idg S s) {u w : V}
    (hadj : (grownGraph idg s.support).Adj u w)
    (hu : peelsLeaf idg s u = true) :
    peelsLeaf idg s w = false := by
  by_contra hne
  have hw : peelsLeaf idg s w = true := by
    cases h : peelsLeaf idg s w with
    | false => exact absurd h hne
    | true => rfl
  obtain ⟨hu_nr, hu_card⟩ := (peelsLeaf_eq_true_iff idg s u).mp hu
  obtain ⟨hw_nr, hw_card⟩ := (peelsLeaf_eq_true_iff idg s w).mp hw
  have hu_acc : accessibles idg s.support u = {w} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hu_card
    have hw_mem : w ∈ accessibles idg s.support u :=
      (grownGraph_adj_iff_mem_accessibles idg s.support).mp hadj
    rw [hx, Finset.mem_singleton] at hw_mem
    rw [hx, hw_mem]
  have hw_acc : accessibles idg s.support w = {u} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hw_card
    have hu_mem : u ∈ accessibles idg s.support w :=
      (grownGraph_adj_iff_mem_accessibles idg s.support).mp hadj.symm
    rw [hx, Finset.mem_singleton] at hu_mem
    rw [hx, hu_mem]
  have hstay : ∀ {a b : V} (p : (grownGraph idg s.support).Walk a b),
      (a = u ∨ a = w) → (b = u ∨ b = w) := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      apply ih
      rcases hx with hxu | hxw
      · rw [hxu] at hxy
        have hy : y ∈ accessibles idg s.support u :=
          (grownGraph_adj_iff_mem_accessibles idg s.support).mp hxy
        rw [hu_acc, Finset.mem_singleton] at hy
        exact Or.inr hy
      · rw [hxw] at hxy
        have hy : y ∈ accessibles idg s.support w :=
          (grownGraph_adj_iff_mem_accessibles idg s.support).mp hxy
        rw [hw_acc, Finset.mem_singleton] at hy
        exact Or.inl hy
  obtain ⟨r, hru, hrcid⟩ := hinv.nonisolated_reaches_root u
    ⟨w, (grownGraph_adj_iff_mem_accessibles idg s.support).mp hadj⟩
  obtain ⟨p⟩ := hru
  rcases hstay p (Or.inl rfl) with rfl | rfl
  · exact hu_nr hrcid
  · exact hw_nr hrcid

/-- Helper: `grownGraph` only shrinks under `stepPeeling`. -/
private theorem grownGraph_stepPeeling_le (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] (s : ALUFState V) :
    grownGraph idg (stepPeeling idg s).support ≤ grownGraph idg s.support := by
  intro u w h
  refine ⟨h.1, ?_⟩
  have hfull := h.2
  rw [stepPeeling_support_mk] at hfull
  by_cases hcond : (peelsLeaf idg s u = true ∧ peelTarget idg s u = some w) ∨
      (peelsLeaf idg s w = true ∧ peelTarget idg s w = some u)
  · simp [hcond] at hfull
  · simpa [hcond] using hfull

/-- Helper: an edge `s(x, y)` in `grownGraph idg s.support` survives `stepPeeling` iff neither
endpoint is a peeling leaf. -/
private theorem grownGraph_stepPeeling_adj_iff (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] (s : ALUFState V) {x y : V} :
    (grownGraph idg (stepPeeling idg s).support).Adj x y ↔
      (grownGraph idg s.support).Adj x y ∧
        peelsLeaf idg s x = false ∧ peelsLeaf idg s y = false := by
  constructor
  · intro h
    have h0 : (grownGraph idg s.support).Adj x y := grownGraph_stepPeeling_le idg s h
    have hfull := h.2
    rw [stepPeeling_support_mk] at hfull
    have hnot : ¬ ((peelsLeaf idg s x = true ∧ peelTarget idg s x = some y) ∨
        (peelsLeaf idg s y = true ∧ peelTarget idg s y = some x)) := by
      intro hc
      simp [hc] at hfull
    refine ⟨h0, ?_, ?_⟩
    · by_contra hx
      have hxt : peelsLeaf idg s x = true := by
        cases h' : peelsLeaf idg s x with | false => exact absurd h' hx | true => rfl
      have hcard := ((peelsLeaf_eq_true_iff idg s x).mp hxt).2
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
      have hyz : y = z := by
        have hy : y ∈ accessibles idg s.support x :=
          (grownGraph_adj_iff_mem_accessibles idg s.support).mp h0
        rw [hz, Finset.mem_singleton] at hy; exact hy
      rw [← hyz] at hz
      exact hnot (Or.inl ⟨hxt, (peelTarget_eq_some_iff idg s).mpr hz⟩)
    · by_contra hy
      have hyt : peelsLeaf idg s y = true := by
        cases h' : peelsLeaf idg s y with | false => exact absurd h' hy | true => rfl
      have hcard := ((peelsLeaf_eq_true_iff idg s y).mp hyt).2
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
      have hxz : x = z := by
        have hx : x ∈ accessibles idg s.support y :=
          (grownGraph_adj_iff_mem_accessibles idg s.support).mp h0.symm
        rw [hz, Finset.mem_singleton] at hx; exact hx
      rw [← hxz] at hz
      exact hnot (Or.inr ⟨hyt, (peelTarget_eq_some_iff idg s).mpr hz⟩)
  · rintro ⟨h0, hx, hy⟩
    refine ⟨h0.1, ?_⟩
    rw [stepPeeling_support_mk]
    simp [hx, hy, h0.2]

/-- Helper: any simple path in `grownGraph idg s.support` whose two endpoints are NOT peeling
leaves survives intact in `grownGraph idg (stepPeeling idg s).support`. -/
private theorem path_survives_stepPeeling (idg : IndexedDecodingGraph V)
    [DecidableRel idg.graph.Adj] (s : ALUFState V) {a b : V}
    (p : (grownGraph idg s.support).Walk a b) (hp : p.IsPath)
    (ha : peelsLeaf idg s a = false) (hb : peelsLeaf idg s b = false) :
    (grownGraph idg (stepPeeling idg s).support).Reachable a b := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy q ih =>
    have hq_path : q.IsPath := hp.of_cons
    cases q with
    | nil =>
      have hadj' : (grownGraph idg (stepPeeling idg s).support).Adj x y :=
        (grownGraph_stepPeeling_adj_iff idg s).mpr ⟨hxy, ha, hb⟩
      exact hadj'.reachable
    | @cons _ w _ hyw q' =>
      have hne_xw : x ≠ w := by
        have hnodup := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
        exact fun hEq ↦ hnodup.1.2 (hEq ▸ q'.start_mem_support)
      have hx_acc : x ∈ accessibles idg s.support y :=
        (grownGraph_adj_iff_mem_accessibles idg s.support).mp hxy.symm
      have hw_acc : w ∈ accessibles idg s.support y :=
        (grownGraph_adj_iff_mem_accessibles idg s.support).mp hyw
      have hcard_ge : 2 ≤ (accessibles idg s.support y).card := by
        have hpair : ({x, w} : Finset V) ⊆ accessibles idg s.support y := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hx_acc
          · exact hw_acc
        have h2 : ({x, w} : Finset V).card = 2 := Finset.card_pair hne_xw
        have hle := Finset.card_le_card hpair
        omega
      have hy_false : peelsLeaf idg s y = false := by
        by_contra hy_ne
        have hy_t : peelsLeaf idg s y = true := by
          cases h' : peelsLeaf idg s y with | false => exact absurd h' hy_ne | true => rfl
        have h1 := ((peelsLeaf_eq_true_iff idg s y).mp hy_t).2
        omega
      have hadj' : (grownGraph idg (stepPeeling idg s).support).Adj x y :=
        (grownGraph_stepPeeling_adj_iff idg s).mpr ⟨hxy, ha, hy_false⟩
      exact hadj'.reachable.trans (ih hq_path hy_false hb)

/-- **Peeling Step Preservation Theorem** (`main.tex`, Section 3.2.3, Algorithm 4, L1177–1194):
if every boundary vertex has degree at most `1` in `idg.graph`, then `stepPeeling` preserves
`PeelingInv idg S`. -/
theorem peelingInv_stepPeeling (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (hbdry : ∀ b ∈ idg.boundary, idg.graph.degree b ≤ 1)
    {S : Finset V} {s : ALUFState V} (hinv : PeelingInv idg S s) :
    PeelingInv idg S (stepPeeling idg s) := by
  classical
  have hleG : grownGraph idg (stepPeeling idg s).support ≤ grownGraph idg s.support :=
    grownGraph_stepPeeling_le idg s
  have hno_adj : ∀ {u w}, (grownGraph idg s.support).Adj u w →
      peelsLeaf idg s u = true → peelsLeaf idg s w = false :=
    fun hadj hu ↦ peeling_no_adjacent_leaves hinv hadj hu
  have htarget_spec : ∀ {v : V}, peelsLeaf idg s v = true →
      ∃ u : V, peelTarget idg s v = some u ∧ (grownGraph idg s.support).Adj v u := by
    intro v hv
    have hcard := ((peelsLeaf_eq_true_iff idg s v).mp hv).2
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    have hpt : peelTarget idg s v = some u := (peelTarget_eq_some_iff idg s).mpr hu
    have hadj : (grownGraph idg s.support).Adj v u :=
      (grownGraph_adj_iff_mem_accessibles idg s.support).mpr (by rw [hu]; simp)
    exact ⟨u, hpt, hadj⟩
  refine ⟨hinv.acyclic.anti hleG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 2. Non-isolated reaches root
    intro v hv_ne
    obtain ⟨w, hw_acc⟩ := hv_ne
    have hvw' : (grownGraph idg (stepPeeling idg s).support).Adj v w :=
      (grownGraph_adj_iff_mem_accessibles idg _).mpr hw_acc
    have hv_false : peelsLeaf idg s v = false :=
      ((grownGraph_stepPeeling_adj_iff idg s).mp hvw').2.1
    have hvw : (grownGraph idg s.support).Adj v w := hleG hvw'
    obtain ⟨r, hvr, hrcid⟩ := hinv.nonisolated_reaches_root v
      ⟨w, (grownGraph_adj_iff_mem_accessibles idg _).mp hvw⟩
    obtain ⟨p⟩ := hvr
    have hr_false : peelsLeaf idg s r = false := by
      by_contra hne
      have ht : peelsLeaf idg s r = true := by
        cases h' : peelsLeaf idg s r with | false => exact absurd h' hne | true => rfl
      exact ((peelsLeaf_eq_true_iff idg s r).mp ht).1 hrcid
    exact ⟨r, path_survives_stepPeeling idg s p.toPath.1 p.toPath.2 hv_false hr_false,
      by rw [stepPeeling_cid]; exact hrcid⟩
  · -- 3. Unique root per component
    intro r₁ r₂ hreach hr₁ hr₂
    rw [stepPeeling_cid] at hr₁ hr₂
    exact hinv.unique_root r₁ r₂ (hreach.mono hleG) hr₁ hr₂
  · -- 4. Isolated non-root has no defect
    intro v hempty hne
    rw [stepPeeling_cid] at hne
    rw [stepPeeling_defect]
    by_cases hpl : peelsLeaf idg s v = true
    · simp [hpl]
    · have hpl_f : peelsLeaf idg s v = false := Bool.eq_false_iff.mpr hpl
      simp only [hpl_f, Bool.false_eq_true, ↓reduceIte]
      have hv_iso0 : accessibles idg s.support v = ∅ := by
        by_contra hne0
        have hnonemp : (accessibles idg s.support v).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hne0
        obtain ⟨r, hvr, hrcid⟩ := hinv.nonisolated_reaches_root v hnonemp
        have hr_false : peelsLeaf idg s r = false := by
          by_contra hr_ne
          have ht : peelsLeaf idg s r = true := by
            cases h' : peelsLeaf idg s r with | false => exact absurd h' hr_ne | true => rfl
          exact ((peelsLeaf_eq_true_iff idg s r).mp ht).1 hrcid
        obtain ⟨p⟩ := hvr
        have hreach' := path_survives_stepPeeling idg s p.toPath.1 p.toPath.2 hpl_f hr_false
        have hvr_ne : v ≠ r := fun hEq ↦ hne (hEq ▸ hrcid)
        obtain ⟨q⟩ := hreach'
        cases q with
        | nil => exact hvr_ne rfl
        | @cons _ w _ hvw' _ =>
          have hw_mem : w ∈ accessibles idg (stepPeeling idg s).support v :=
            (grownGraph_adj_iff_mem_accessibles idg _).mp hvw'
          rw [hempty] at hw_mem
          cases hw_mem
      have hflips0 : (Finset.univ.filter fun u ↦
          peelsLeaf idg s u = true ∧ s.defect u = true ∧ peelTarget idg s u = some v).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ ⟨_, _, hpt⟩
        have hacc := (peelTarget_eq_some_iff idg s).mp hpt
        have huv : (grownGraph idg s.support).Adj u v :=
          (grownGraph_adj_iff_mem_accessibles idg s.support).mpr (by rw [hacc]; simp)
        have hu_mem : u ∈ accessibles idg s.support v :=
          (grownGraph_adj_iff_mem_accessibles idg s.support).mp huv.symm
        rw [hv_iso0] at hu_mem
        cases hu_mem
      rw [hflips0]
      simp [hinv.isolated_nonroot_no_defect v hv_iso0 hne]
  · -- 5. Non-root boundary has no defect
    intro b hb hne
    rw [stepPeeling_cid] at hne
    rw [stepPeeling_defect]
    by_cases hpl : peelsLeaf idg s b = true
    · simp [hpl]
    · have hpl_f : peelsLeaf idg s b = false := Bool.eq_false_iff.mpr hpl
      simp only [hpl_f, Bool.false_eq_true, ↓reduceIte]
      have hsub : accessibles idg s.support b ⊆ idg.graph.neighborFinset b := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset]
        exact ((mem_accessibles_iff idg s.support).mp hu).1
      have hcard_le : (accessibles idg s.support b).card ≤ 1 := by
        have h1 := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
        exact le_trans h1 (hbdry b hb)
      have hcard_ne1 : (accessibles idg s.support b).card ≠ 1 := fun h1 ↦
        hpl ((peelsLeaf_eq_true_iff idg s b).mpr ⟨hne, h1⟩)
      have hb_iso : accessibles idg s.support b = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      have hflips0 : (Finset.univ.filter fun u ↦
          peelsLeaf idg s u = true ∧ s.defect u = true ∧ peelTarget idg s u = some b).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ ⟨_, _, hpt⟩
        have hacc := (peelTarget_eq_some_iff idg s).mp hpt
        have hub : (grownGraph idg s.support).Adj u b :=
          (grownGraph_adj_iff_mem_accessibles idg s.support).mpr (by rw [hacc]; simp)
        have hu_mem : u ∈ accessibles idg s.support b :=
          (grownGraph_adj_iff_mem_accessibles idg s.support).mp hub.symm
        rw [hb_iso] at hu_mem
        cases hu_mem
      rw [hflips0]
      simp [hinv.nonroot_boundary_no_defect b hb hne]
  · -- 6. Bulk root component has even defect count
    intro r hrcid hrbulk
    rw [stepPeeling_cid] at hrcid
    let K := clusterFinset idg s.support r
    let K' := clusterFinset idg (stepPeeling idg s).support r
    have hr_false : peelsLeaf idg s r = false := by
      by_contra hr_ne
      have ht : peelsLeaf idg s r = true := by
        cases h' : peelsLeaf idg s r with | false => exact absurd h' hr_ne | true => rfl
      exact ((peelsLeaf_eq_true_iff idg s r).mp ht).1 hrcid
    have hK'_eq : K' = K.filter (fun x ↦ peelsLeaf idg s x = false) := by
      ext x
      simp only [K', K, Finset.mem_filter, mem_clusterFinset_iff]
      constructor
      · intro hrx'
        refine ⟨hrx'.mono hleG, ?_⟩
        by_cases hxr : x = r
        · subst hxr; exact hr_false
        · obtain ⟨q⟩ := hrx'.symm
          cases q with
          | nil => exact absurd rfl hxr
          | @cons _ y _ hxy' _ =>
            exact ((grownGraph_stepPeeling_adj_iff idg s).mp hxy').2.1
      · rintro ⟨hrx, hx_false⟩
        obtain ⟨p⟩ := hrx
        exact path_survives_stepPeeling idg s p.toPath.1 p.toPath.2 hr_false hx_false
    have hfilt_eq : K'.filter (fun x ↦ (stepPeeling idg s).defect x = true) =
        K.filter (fun x ↦ (stepPeeling idg s).defect x = true) := by
      ext x
      rw [hK'_eq]
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hxK, _⟩, hxd⟩; exact ⟨hxK, hxd⟩
      · rintro ⟨hxK, hxd⟩
        refine ⟨⟨hxK, ?_⟩, hxd⟩
        by_contra hne
        have ht : peelsLeaf idg s x = true := by
          cases h' : peelsLeaf idg s x with | false => exact absurd h' hne | true => rfl
        rw [stepPeeling_defect] at hxd
        simp [ht] at hxd
    rw [show clusterFinset idg (stepPeeling idg s).support r = K' from rfl, hfilt_eq]
    have hsum_filter : ∀ (p : V → Bool),
        (K.filter (fun v ↦ p v = true)).card = ∑ v ∈ K, if p v then 1 else 0 := by
      intro p
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Nat.even_iff, hsum_filter]
    have hpt : ∀ u ∈ K,
        (if (stepPeeling idg s).defect u then 1 else 0) % 2 =
          ((if peelsLeaf idg s u then 0 else if s.defect u then 1 else 0) +
            (K.filter fun v ↦
              peelsLeaf idg s v = true ∧ s.defect v = true ∧
                peelTarget idg s v = some u).card) % 2 := by
      intro u hu
      have hfilt_K :
          Finset.univ.filter (fun v ↦
            peelsLeaf idg s v = true ∧ s.defect v = true ∧ peelTarget idg s v = some u) =
          K.filter (fun v ↦
            peelsLeaf idg s v = true ∧ s.defect v = true ∧ peelTarget idg s v = some u) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          refine ⟨?_, h⟩
          have hacc := (peelTarget_eq_some_iff idg s).mp h.2.2
          have hvu : (grownGraph idg s.support).Adj v u :=
            (grownGraph_adj_iff_mem_accessibles idg s.support).mpr (by rw [hacc]; simp)
          exact (mem_clusterFinset_iff idg _).mpr
            (((mem_clusterFinset_iff idg _).mp hu).trans hvu.symm.reachable)
        · exact fun h ↦ h.2
      rw [stepPeeling_defect, hfilt_K]
      by_cases hplu : peelsLeaf idg s u = true
      · have hzero : (K.filter fun v ↦
            peelsLeaf idg s v = true ∧ s.defect v = true ∧
              peelTarget idg s v = some u).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ ⟨hplv, _, hpt⟩
          have hacc := (peelTarget_eq_some_iff idg s).mp hpt
          have hvu : (grownGraph idg s.support).Adj v u :=
            (grownGraph_adj_iff_mem_accessibles idg s.support).mpr (by rw [hacc]; simp)
          have huf := hno_adj hvu hplv
          rw [hplu] at huf; cases huf
        simp [hplu, hzero]
      · have hplu_f : peelsLeaf idg s u = false := Bool.eq_false_iff.mpr hplu
        simp only [hplu_f, Bool.false_eq_true, ↓reduceIte]
        cases s.defect u <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Bool.true_xor,
            decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, zero_add] <;>
          split_ifs <;> omega
    have hsum_mod :
        (∑ u ∈ K, if (stepPeeling idg s).defect u then 1 else 0) % 2 =
        (∑ u ∈ K, ((if peelsLeaf idg s u then 0 else if s.defect u then 1 else 0) +
          (K.filter fun v ↦
            peelsLeaf idg s v = true ∧ s.defect v = true ∧
              peelTarget idg s v = some u).card)) % 2 := by
      conv_lhs => rw [Finset.sum_nat_mod]
      conv_rhs => rw [Finset.sum_nat_mod]
      congr 1
      exact Finset.sum_congr rfl hpt
    rw [hsum_mod, Finset.sum_add_distrib]
    have hdouble :
        ∑ u ∈ K, (K.filter fun v ↦
          peelsLeaf idg s v = true ∧ s.defect v = true ∧ peelTarget idg s v = some u).card =
        ∑ v ∈ K, if peelsLeaf idg s v = true ∧ s.defect v = true then 1 else 0 := by
      have h1 : ∀ u ∈ K,
          (K.filter fun v ↦
            peelsLeaf idg s v = true ∧ s.defect v = true ∧ peelTarget idg s v = some u).card =
          ∑ v ∈ K, if peelsLeaf idg s v = true ∧ s.defect v = true ∧
            peelTarget idg s v = some u then 1 else 0 := by
        intro u _
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hpd : peelsLeaf idg s v = true ∧ s.defect v = true
      · obtain ⟨u₀, hu₀_pt, hvu₀⟩ := htarget_spec hpd.1
        have hu₀K : u₀ ∈ K := (mem_clusterFinset_iff idg _).mpr
          (((mem_clusterFinset_iff idg _).mp hv).trans hvu₀.reachable)
        have hterm : (∑ u ∈ K, if peelsLeaf idg s v = true ∧ s.defect v = true ∧
            peelTarget idg s v = some u then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single u₀]
          · simp [hpd, hu₀_pt]
          · intro u _ hune; simp [hu₀_pt, hune.symm]
          · intro hnot; exact absurd hu₀K hnot
        rw [hterm]
        simp [hpd]
      · rw [show (if peelsLeaf idg s v = true ∧ s.defect v = true then 1 else 0) = 0 by simp [hpd]]
        exact Finset.sum_eq_zero fun u _ ↦ by
          have hn : ¬ (peelsLeaf idg s v = true ∧ s.defect v = true ∧
              peelTarget idg s v = some u) := fun h ↦ hpd ⟨h.1, h.2.1⟩
          simp [hn]
    rw [hdouble, ← Finset.sum_add_distrib]
    have hcomb : ∑ v ∈ K, ((if peelsLeaf idg s v then 0 else if s.defect v then 1 else 0) +
        if peelsLeaf idg s v = true ∧ s.defect v = true then 1 else 0) =
        ∑ v ∈ K, if s.defect v then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      cases peelsLeaf idg s v <;> cases s.defect v <;> simp
    rw [hcomb, ← hsum_filter]
    exact Nat.even_iff.mp (hinv.bulk_root_even_defects r hrcid hrbulk)
  · -- 7. Syndrome conservation: `σ(C') ∆ bulkDefects' = S`
    let P : Finset V := Finset.univ.filter fun v ↦ peelsLeaf idg s v = true ∧ s.defect v = true
    let ΔC : Finset (Sym2 V) := P.biUnion fun v ↦
      match peelTarget idg s v with | some u => {s(v, u)} | none => ∅
    have hcorr_eq : (stepPeeling idg s).correction = s.correction ∪ ΔC :=
      stepPeeling_correction idg s
    have hdisj_C : Disjoint s.correction ΔC := by
      rw [Finset.disjoint_left]
      intro e heC heΔ
      rw [Finset.mem_biUnion] at heΔ
      obtain ⟨v, hvP, hev⟩ := heΔ
      have hv_pl : peelsLeaf idg s v = true := (Finset.mem_filter.mp hvP).2.1
      obtain ⟨u, hpt, hadj⟩ := htarget_spec hv_pl
      rw [hpt, Finset.mem_singleton] at hev
      subst hev
      exact hinv.correction_not_full s(v, u) heC hadj.2
    have hcorr_symm : (stepPeeling idg s).correction = s.correction ∆ ΔC := by
      rw [hcorr_eq, Finset.symmDiff_eq_union hdisj_C]
    let edgeOf : V → Sym2 V := fun v ↦
      match peelTarget idg s v with | some u => s(v, u) | none => s(v, v)
    have hΔC_eq_img : ΔC = P.image edgeOf := by
      ext e
      simp only [ΔC, Finset.mem_biUnion, Finset.mem_image, edgeOf]
      constructor
      · rintro ⟨v, hvP, hev⟩
        obtain ⟨u, hpt, _⟩ := htarget_spec (Finset.mem_filter.mp hvP).2.1
        rw [hpt, Finset.mem_singleton] at hev
        exact ⟨v, hvP, by simp [hpt, hev]⟩
      · rintro ⟨v, hvP, rfl⟩
        obtain ⟨u, hpt, _⟩ := htarget_spec (Finset.mem_filter.mp hvP).2.1
        exact ⟨v, hvP, by simp [hpt]⟩
    have hedge_inj : Set.InjOn edgeOf (P : Set V) := by
      intro v₁ hv₁ v₂ hv₂ hEq
      have hv₁P : peelsLeaf idg s v₁ = true := (Finset.mem_filter.mp hv₁).2.1
      have hv₂P : peelsLeaf idg s v₂ = true := (Finset.mem_filter.mp hv₂).2.1
      obtain ⟨u₁, hpt₁, hadj₁⟩ := htarget_spec hv₁P
      obtain ⟨u₂, hpt₂, _⟩ := htarget_spec hv₂P
      simp only [edgeOf, hpt₁, hpt₂, Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · rfl
      · have hfalse := hno_adj hadj₁ hv₁P
        rw [hv₂P] at hfalse
        cases hfalse
    have hbulk_eq : bulkDefects idg (stepPeeling idg s) = bulkDefects idg s ∆ idg.syndrome ΔC := by
      ext w
      simp only [mem_bulkDefects_iff, Finset.mem_symmDiff, idg.mem_syndrome_iff]
      by_cases hwb : w ∈ idg.bulk
      · simp only [hwb, true_and]
        rw [stepPeeling_defect]
        by_cases hplw : peelsLeaf idg s w = true
        · simp only [hplw, ↓reduceIte, Bool.false_eq_true, false_iff]
          have hinc : ΔC.filter (fun e ↦ w ∈ e) = if s.defect w = true then {edgeOf w} else ∅ := by
            split_ifs with hwd
            · have hwP : w ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hplw, hwd⟩
              ext e
              simp only [Finset.mem_filter, hΔC_eq_img, Finset.mem_image, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨v, hvP, rfl⟩, hwe⟩
                obtain ⟨u, hpt, hadj⟩ := htarget_spec (Finset.mem_filter.mp hvP).2.1
                simp only [edgeOf, hpt, Sym2.mem_iff] at hwe
                rcases hwe with rfl | rfl
                · rfl
                · have hwf := hno_adj hadj (Finset.mem_filter.mp hvP).2.1
                  rw [hplw] at hwf; cases hwf
              · rintro rfl
                obtain ⟨u, hpt, _⟩ := htarget_spec hplw
                exact ⟨⟨w, hwP, rfl⟩, by simp [edgeOf, hpt]⟩
            · ext e
              simp only [Finset.mem_filter, hΔC_eq_img, Finset.mem_image, Finset.notMem_empty,
                iff_false, not_and]
              rintro ⟨v, hvP, rfl⟩ hwe
              obtain ⟨u, hpt, hadj⟩ := htarget_spec (Finset.mem_filter.mp hvP).2.1
              simp only [edgeOf, hpt, Sym2.mem_iff] at hwe
              rcases hwe with rfl | rfl
              · exact hwd (Finset.mem_filter.mp hvP).2.2
              · have hwf := hno_adj hadj (Finset.mem_filter.mp hvP).2.1
                rw [hplw] at hwf; cases hwf
          rw [hinc]
          cases hw_def : s.defect w with
          | false => simp
          | true => simp
        · have hplw_f : peelsLeaf idg s w = false := Bool.eq_false_iff.mpr hplw
          simp only [hplw_f, Bool.false_eq_true, ↓reduceIte]
          set Fw : Finset V := Finset.univ.filter fun v ↦
            peelsLeaf idg s v = true ∧ s.defect v = true ∧ peelTarget idg s v = some w
          have hinc_eq : ΔC.filter (fun e ↦ w ∈ e) = Fw.image edgeOf := by
            ext e
            simp only [Finset.mem_filter, hΔC_eq_img, Finset.mem_image]
            constructor
            · rintro ⟨⟨v, hvP, rfl⟩, hwe⟩
              have hv_pl : peelsLeaf idg s v = true := (Finset.mem_filter.mp hvP).2.1
              have hv_def : s.defect v = true := (Finset.mem_filter.mp hvP).2.2
              obtain ⟨u, hpt, _⟩ := htarget_spec hv_pl
              simp only [edgeOf, hpt, Sym2.mem_iff] at hwe
              rcases hwe with rfl | rfl
              · exact absurd hv_pl hplw
              · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_pl, hv_def, hpt⟩, rfl⟩
            · rintro ⟨v, hvF, rfl⟩
              have hv := (Finset.mem_filter.mp hvF).2
              exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.1, hv.2.1⟩, rfl⟩,
                by simp [edgeOf, hv.2.2]⟩
          have hFw_sub : (Fw : Set V) ⊆ (P : Set V) := by
            intro v hv
            have h := (Finset.mem_filter.mp hv).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h.1, h.2.1⟩
          have hcard_eq : (ΔC.filter (fun e ↦ w ∈ e)).card = Fw.card := by
            rw [hinc_eq, Finset.card_image_of_injOn (hedge_inj.mono hFw_sub)]
          rw [hcard_eq, Nat.odd_iff]
          by_cases hodd : Fw.card % 2 = 1 <;> cases s.defect w <;> simp [hodd]
      · simp [hwb]
    rw [hcorr_symm, idg.syndrome_symmDiff, hbulk_eq]
    have hcancel : (idg.syndrome s.correction ∆ idg.syndrome ΔC) ∆
        (bulkDefects idg s ∆ idg.syndrome ΔC) =
        idg.syndrome s.correction ∆ bulkDefects idg s := by
      ext x
      simp only [Finset.mem_symmDiff]
      tauto
    rw [hcancel]
    exact hinv.syndrome_conserved
  · -- 8. Correction edges belong to `idg.graph.edgeSet`
    intro e he
    rw [stepPeeling_correction, Finset.mem_union] at he
    rcases he with he0 | henew
    · exact hinv.correction_edges e he0
    · rw [Finset.mem_biUnion] at henew
      obtain ⟨v, hv, hev⟩ := henew
      obtain ⟨u, hpt, hadj⟩ := htarget_spec (Finset.mem_filter.mp hv).2.1
      rw [hpt, Finset.mem_singleton] at hev
      subst hev
      exact hadj.1
  · -- 9. No correction edge remains fully grown
    intro e he
    rw [stepPeeling_correction, Finset.mem_union] at he
    rcases he with he0 | henew
    · intro hfull
      have hnot := hinv.correction_not_full e he0
      induction e using Sym2.ind with
      | _ u w =>
        rw [stepPeeling_support_mk] at hfull
        by_cases hcond : (peelsLeaf idg s u = true ∧ peelTarget idg s u = some w) ∨
            (peelsLeaf idg s w = true ∧ peelTarget idg s w = some u)
        · simp [hcond] at hfull
        · simp only [hcond, ↓reduceIte] at hfull
          exact hnot hfull
    · rw [Finset.mem_biUnion] at henew
      obtain ⟨v, hv, hev⟩ := henew
      have hv_pl : peelsLeaf idg s v = true := (Finset.mem_filter.mp hv).2.1
      obtain ⟨u, hpt, _⟩ := htarget_spec hv_pl
      rw [hpt, Finset.mem_singleton] at hev
      subst hev
      rw [stepPeeling_support_mk]
      simp [hv_pl, hpt]

omit [DecidableEq V] in
/-- Helper: any finite acyclic graph containing an edge has two distinct vertices of degree `1`
inside that edge's connected component. -/
private theorem exists_two_leaves_of_acyclic {G : SimpleGraph V} [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) {u₀ v₀ : V} (huv : G.Adj u₀ v₀) :
    ∃ x y : V, x ≠ y ∧ G.Reachable u₀ x ∧ G.Reachable u₀ y ∧
      (G.neighborFinset x).card = 1 ∧ (G.neighborFinset y).card = 1 := by
  classical
  let lengths : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k ↦
    ∃ x y : V, ∃ p : G.Walk x y, p.IsPath ∧ G.Reachable u₀ x ∧ p.length = k
  have h1_mem : 1 ∈ lengths := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, u₀, v₀, SimpleGraph.Walk.cons huv .nil,
      ?_, SimpleGraph.Reachable.refl u₀, rfl⟩
    · have hne : u₀ ≠ v₀ := huv.ne
      have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, hne⟩
      omega
    · simp [SimpleGraph.Walk.isPath_def, huv.ne]
  have hne_len : lengths.Nonempty := ⟨1, h1_mem⟩
  let k := lengths.max' hne_len
  have hk_mem : k ∈ lengths := Finset.max'_mem lengths hne_len
  have hk_ge1 : 1 ≤ k := Finset.le_max' lengths 1 h1_mem
  obtain ⟨x, y, p, hp, hux, hplen⟩ := (Finset.mem_filter.mp hk_mem).2
  have hk_max : ∀ {a b : V} (q : G.Walk a b), q.IsPath → G.Reachable u₀ a → q.length ≤ k := by
    intro a b q hq hua
    have hlt : q.length < Fintype.card V := by
      have := hq.length_lt_natCard
      simpa [Nat.card_eq_fintype_card] using this
    exact Finset.le_max' lengths q.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), a, b, q, hq, hua, rfl⟩)
  have hleaf : ∀ {a b : V} (q : G.Walk a b), q.IsPath → G.Reachable u₀ a → q.length = k →
      (G.neighborFinset a).card = 1 := by
    intro a b q hq hua hqlen
    cases q with
    | nil => simp at hqlen; omega
    | @cons _ z _ haz q' =>
      suffices G.neighborFinset a = {z} by rw [this, Finset.card_singleton]
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro haw
        by_cases hmem : w ∈ (SimpleGraph.Walk.cons haz q').support
        · have hne_aw : a ≠ w := haw.ne
          have hp1 : ((SimpleGraph.Walk.cons haz q').takeUntil w hmem).IsPath :=
            hq.takeUntil hmem
          have hp2 : (SimpleGraph.Walk.cons haw .nil).IsPath := by
            simp [SimpleGraph.Walk.isPath_def, hne_aw]
          have hsub : Subsingleton (G.Path a w) :=
            SimpleGraph.isAcyclic_iff_subsingleton_path.mp hacyc a w
          have hwalk_eq : (SimpleGraph.Walk.cons haz q').takeUntil w hmem =
              SimpleGraph.Walk.cons haw .nil :=
            congrArg Subtype.val (hsub.elim ⟨_, hp1⟩ ⟨_, hp2⟩)
          have hw_in_q' : w ∈ q'.support := by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
            exact hmem.resolve_left hne_aw.symm
          have htake : (SimpleGraph.Walk.cons haz q').takeUntil w hmem =
              SimpleGraph.Walk.cons haz (q'.takeUntil w hw_in_q') := by
            simp [SimpleGraph.Walk.takeUntil, hne_aw]
          rw [htake] at hwalk_eq
          have hsupp_eq := congrArg SimpleGraph.Walk.support hwalk_eq
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hsupp_eq
          have htail := congrArg List.tail hsupp_eq
          simp only [List.tail_cons] at htail
          cases hq : q'.takeUntil w hw_in_q' with
          | nil => rfl
          | cons _ _ =>
            rw [hq] at htail
            simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at htail
            exact htail.1.symm
        · have hpath_ext : (SimpleGraph.Walk.cons haw.symm
              (SimpleGraph.Walk.cons haz q')).IsPath := by
            rw [SimpleGraph.Walk.cons_isPath_iff]
            exact ⟨hq, hmem⟩
          have hlen_ext := hk_max _ hpath_ext (hua.trans haw.reachable)
          simp only [SimpleGraph.Walk.length_cons] at hlen_ext hqlen
          omega
      · rintro rfl; exact haz
  have hxy_ne : x ≠ y := by
    cases p with
    | nil => simp at hplen; omega
    | @cons _ z _ hxz q =>
      have hnodup := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
      intro hEq
      subst hEq
      exact hnodup.1 q.end_mem_support
  have huy : G.Reachable u₀ y := hux.trans ⟨p⟩
  exact ⟨x, y, hxy_ne, hux, huy, hleaf p hp hux hplen,
    hleaf p.reverse hp.reverse huy (by simpa using hplen)⟩

/-- **Peeling Quiescence Correctness Theorem** (`main.tex`, Section 3.2.3, L1185–1194):
when `stepPeeling` reaches quiescence (`∀ v, (stepPeeling idg s).busy v = false`) under
`PeelingInv idg S s`, every edge has been peeled, every bulk defect has been cleared, and
`s.correction` is a valid edge set satisfying `idg.syndrome s.correction = S`. -/
theorem peeling_quiescent_correct (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    {S : Finset V} {s : ALUFState V}
    (hinv : PeelingInv idg S s)
    (hquiesc : ∀ v : V, (stepPeeling idg s).busy v = false) :
    (∀ v : V, accessibles idg s.support v = ∅) ∧
    (∀ e ∈ s.correction, e ∈ idg.graph.edgeSet) ∧
    idg.syndrome s.correction = S := by
  have hno_edges : ∀ v : V, accessibles idg s.support v = ∅ := by
    intro v
    by_contra hne
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hvw : (grownGraph idg s.support).Adj v w :=
      (grownGraph_adj_iff_mem_accessibles idg s.support).mpr hw
    obtain ⟨x, y, hxy_ne, hvx, hvy, hx_deg, hy_deg⟩ :=
      exists_two_leaves_of_acyclic hinv.acyclic hvw
    rw [grownGraph_neighborFinset_eq_accessibles] at hx_deg hy_deg
    have hx_root : s.cid x = idg.nodeId x := by
      by_contra hnr
      have hbusy := hquiesc x
      rw [stepPeeling_busy] at hbusy
      have htrue : peelsLeaf idg s x = true := (peelsLeaf_eq_true_iff idg s x).mpr ⟨hnr, hx_deg⟩
      rw [hbusy] at htrue; cases htrue
    have hy_root : s.cid y = idg.nodeId y := by
      by_contra hnr
      have hbusy := hquiesc y
      rw [stepPeeling_busy] at hbusy
      have htrue : peelsLeaf idg s y = true := (peelsLeaf_eq_true_iff idg s y).mpr ⟨hnr, hy_deg⟩
      rw [hbusy] at htrue; cases htrue
    exact hxy_ne (hinv.unique_root x y (hvx.symm.trans hvy) hx_root hy_root)
  have hdef_empty : bulkDefects idg s = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hvb, hvd⟩ := (mem_bulkDefects_iff idg s).mp hv
    by_cases hroot : s.cid v = idg.nodeId v
    · have hev := hinv.bulk_root_even_defects v hroot hvb
      have hsing : clusterFinset idg s.support v = {v} := by
        ext w
        simp only [mem_clusterFinset_iff, Finset.mem_singleton]
        constructor
        · intro hvw
          obtain ⟨p⟩ := hvw
          cases p with
          | nil => rfl
          | cons hvu _ =>
            have hu := (grownGraph_adj_iff_mem_accessibles idg s.support).mp hvu
            rw [hno_edges v] at hu; cases hu
        · intro hEq; rw [hEq]
      rw [hsing] at hev
      have hcard1 : (({v} : Finset V).filter (fun w ↦ s.defect w = true)).card = 1 := by
        rw [Finset.filter_singleton]
        simp [hvd]
      rw [hcard1] at hev
      exact absurd hev (by decide)
    · have hf := hinv.isolated_nonroot_no_defect v (hno_edges v) hroot
      rw [hf] at hvd; cases hvd
  refine ⟨hno_edges, hinv.correction_edges, ?_⟩
  have hcons := hinv.syndrome_conserved
  rw [hdef_empty, ← Finset.bot_eq_empty, symmDiff_bot] at hcons
  exact hcons

/-- Non-isolated non-root count: strictly decreases at every non-quiescent `stepPeeling` step. -/
private def peelingMeasure (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) : ℕ :=
  (Finset.univ.filter fun v ↦
    s.cid v ≠ idg.nodeId v ∧ (accessibles idg s.support v).Nonempty).card

/-- **Peeling Termination Bound** (`main.tex`, Section 3.2.4, L1200–1205): starting from any state,
`stepPeeling` reaches quiescence within at most `N = Fintype.card V` timesteps. -/
theorem peeling_terminates (idg : IndexedDecodingGraph V) [DecidableRel idg.graph.Adj]
    (s : ALUFState V) :
    ∃ t ≤ Fintype.card V,
      ∀ v : V, (stepPeeling idg ((stepPeeling idg)^[t] s)).busy v = false := by
  suffices ∀ (m : ℕ) (s₀ : ALUFState V), peelingMeasure idg s₀ ≤ m →
      ∃ t ≤ m, ∀ v : V, (stepPeeling idg ((stepPeeling idg)^[t] s₀)).busy v = false by
    exact this (Fintype.card V) s (Finset.card_filter_le _ _)
  intro m
  induction m with
  | zero =>
    intro s₀ hm
    refine ⟨0, le_rfl, fun v ↦ ?_⟩
    rw [Function.iterate_zero_apply, stepPeeling_busy]
    by_contra hne
    have ht : peelsLeaf idg s₀ v = true := by
      cases h : peelsLeaf idg s₀ v with | false => exact absurd h hne | true => rfl
    obtain ⟨hnr, hcard⟩ := (peelsLeaf_eq_true_iff idg s₀ v).mp ht
    have hv_mem : v ∈ Finset.univ.filter (fun x ↦
        s₀.cid x ≠ idg.nodeId x ∧ (accessibles idg s₀.support x).Nonempty) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnr, Finset.card_pos.mp (by omega)⟩
    have hpos : 0 < peelingMeasure idg s₀ := Finset.card_pos.mpr ⟨v, hv_mem⟩
    omega
  | succ m ih =>
    intro s₀ hm
    by_cases hq : ∀ v : V, (stepPeeling idg s₀).busy v = false
    · exact ⟨0, Nat.zero_le _, hq⟩
    · push Not at hq
      obtain ⟨v₀, hv₀⟩ := hq
      rw [stepPeeling_busy] at hv₀
      have hv₀_t : peelsLeaf idg s₀ v₀ = true := by
        cases h : peelsLeaf idg s₀ v₀ with | false => exact absurd h hv₀ | true => rfl
      obtain ⟨hv₀_nr, hv₀_card⟩ := (peelsLeaf_eq_true_iff idg s₀ v₀).mp hv₀_t
      have hssub : (Finset.univ.filter fun x ↦
            (stepPeeling idg s₀).cid x ≠ idg.nodeId x ∧
              (accessibles idg (stepPeeling idg s₀).support x).Nonempty) ⊂
          (Finset.univ.filter fun x ↦
            s₀.cid x ≠ idg.nodeId x ∧ (accessibles idg s₀.support x).Nonempty) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, stepPeeling_cid] at hx ⊢
          obtain ⟨y, hy⟩ := hx.2
          have hxy : (grownGraph idg s₀.support).Adj x y :=
            grownGraph_stepPeeling_le idg s₀ ((grownGraph_adj_iff_mem_accessibles idg _).mpr hy)
          exact ⟨hx.1, y, (grownGraph_adj_iff_mem_accessibles idg _).mp hxy⟩
        · intro hEq
          have hv₀_in : v₀ ∈ Finset.univ.filter fun x ↦
              s₀.cid x ≠ idg.nodeId x ∧ (accessibles idg s₀.support x).Nonempty :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀_nr, Finset.card_pos.mp (by omega)⟩
          rw [← hEq] at hv₀_in
          obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hv₀_in).2.2
          have hvy' := (grownGraph_adj_iff_mem_accessibles idg _).mpr hy
          have hf := ((grownGraph_stepPeeling_adj_iff idg s₀).mp hvy').2.1
          rw [hv₀_t] at hf; cases hf
      have hdrop : peelingMeasure idg (stepPeeling idg s₀) < peelingMeasure idg s₀ :=
        Finset.card_lt_card hssub
      obtain ⟨t, ht, hqt⟩ := ih (stepPeeling idg s₀) (by omega)
      refine ⟨t + 1, by omega, fun v ↦ ?_⟩
      rw [Function.iterate_succ_apply]
      exact hqt v

end PeelingCorrectness

end Papers.arxiv_2305_18534
