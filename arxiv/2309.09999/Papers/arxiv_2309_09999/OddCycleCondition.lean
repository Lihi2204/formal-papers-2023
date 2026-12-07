module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.Tilings
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2309_09999.CycleSeparation
import Papers.arxiv_2309_09999.SecondFundamentalV2
import Papers.arxiv_2309_09999.BlockTree
import Papers.arxiv_2309_09999.EDiamond

/-!
# Independent Cycles, `oc(T_r)`, `ec(T_r)`, and Figure 31 (`RGB2_nolineno.tex:749-784`)

Formalizes independent cycles (`IsIndependentCycle`, `2`-vertex-connectivity, and `1`-connected
tree deletion), the odd-cycle and even-cycle numbers `oddCycleNumber` (`oc(T_r)`) and
`evenCycleNumber` (`ec(T_r)`), and the explicit `9`-edge Figure 31 combination `C_1 ⊕ C_3`
(`fig31_del_shared_isIndependentCycle`, `fig31_del_other_unique_odd_cycle`, `fig31_oddCycleNumber`)
from Subsection 12.2 of `arXiv:2309.09999v1`. (For Corollary `thm:R0_OneOddCycle`, Erratum 2
counterexamples `K_5 - {e}` and `EP + v`, and the right-bank decomposition, see
`OddCycleR0Thm.lean` and `RightBankDecomposition.lean`.)

## Source correspondence

* Independent cycles (`RGB2_nolineno.tex:751`): `IsIndependentCycle`,
  `isIndependentCycle_iff_exists_isCycle`, `IsIndependentCycle.isVertexConnected_two`,
  `IsIndependentCycle.deleteEdge_isTree`.
* Figure 31 `C_1 ⊕ C_3` (`RGB2_nolineno.tex:754-771`): `fig31Edges`, `fig31Graph`,
  `fig31_del_shared_isIndependentCycle`, `fig31_del_other_unique_odd_cycle`,
  `fig31_oddCycleNumber`.
* `oc(T_r)` and `ec(T_r)` (`RGB2_nolineno.tex:777-784`): `oddCycleNumber`, `evenCycleNumber`,
  `oddCycleNumber_eq_zero_iff`, `oddCycleNumber_insert_eq_one`, `mem_edges_of_odd_isCycle_insert`.
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. Independent Cycles, `oc(T_r)`, `ec(T_r)` -/

section IndependentCycles

variable {V : Type*}

/-- An **independent cycle** in `G`: finite `E ⊆ G.edgeSet` whose active vertex set
`{v | ∃ w, (edgeSubgraph G E).Adj v w}` is nonempty, connected, and `2`-regular. -/
def IsIndependentCycle {G : SimpleGraph V} (E : Set (Sym2 V)) : Prop :=
  let H := edgeSubgraph G E; let A := {v : V | ∃ w : V, H.Adj v w}
  E ⊆ G.edgeSet ∧ E.Finite ∧ A.Nonempty ∧ (H.induce A).Connected ∧
    ∀ v ∈ A, (H.neighborSet v).ncard = 2

theorem isIndependentCycle_iff {G : SimpleGraph V} (E : Set (Sym2 V)) :
    IsIndependentCycle (G := G) E ↔
      E ⊆ G.edgeSet ∧ E.Finite ∧ {v : V | ∃ w : V, (edgeSubgraph G E).Adj v w}.Nonempty ∧
        ((edgeSubgraph G E).induce {v : V | ∃ w : V, (edgeSubgraph G E).Adj v w}).Connected ∧
        ∀ v ∈ {v : V | ∃ w : V, (edgeSubgraph G E).Adj v w},
          ((edgeSubgraph G E).neighborSet v).ncard = 2 := Iff.rfl

private lemma walk_cons_of_pos {H : SimpleGraph V} :
    ∀ {u v : V} (p : H.Walk u v), 1 ≤ p.length →
      ∃ (w : V) (h : H.Adj u w) (r : H.Walk w v), p = .cons h r
  | _, _, .nil, h => by simp at h
  | _, _, .cons h r, _ => ⟨_, h, r, rfl⟩

private lemma exists_two_neighbors_of_isCycle {H : SimpleGraph V} {u : V}
    {p : H.Walk u u} (hp : p.IsCycle) {v : V} (hv : v ∈ p.support) :
    ∃ w y : V, w ≠ y ∧ H.Adj v w ∧ H.Adj v y ∧
      ∀ z : V, s(v, z) ∈ p.edges ↔ z = w ∨ z = y := by
  classical
  have hq := hp.rotate hv; have h3 := hq.three_le_length
  obtain ⟨w, hvw, r, hqr⟩ := walk_cons_of_pos (p.rotate v hv) (by omega)
  have hr_p : r.IsPath := ((Walk.cons_isCycle_iff r hvw).mp (hqr ▸ hq)).1
  rw [hqr, Walk.length_cons] at h3
  obtain ⟨y, hvy, t, hrr⟩ := walk_cons_of_pos r.reverse (by rw [Walk.length_reverse]; omega)
  have hrr_p : (Walk.cons hvy t).IsPath := hrr ▸ hr_p.reverse
  have hwy : w ≠ y := by
    rintro rfl; cases t with
    | nil =>
      have := congrArg Walk.length hrr; rw [Walk.length_reverse] at this; simp at this; omega
    | cons _ t' => exact (List.nodup_cons.mp
        (Walk.support_cons _ _ ▸ hrr_p.of_cons.support_nodup)).1 t'.end_mem_support
  refine ⟨w, y, hwy, hvw, hvy, fun z ↦ ?_⟩
  rw [← (p.rotate_edges v hv).mem_iff, hqr, Walk.edges_cons, List.mem_cons]
  have hm : ∀ e, e ∈ r.edges ↔ e = s(v, y) ∨ e ∈ t.edges := fun e ↦ by
    rw [← List.mem_reverse, ← Walk.edges_reverse, hrr, Walk.edges_cons, List.mem_cons]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with heq | hr
    · rcases Sym2.eq_iff.mp heq with ⟨_, hz⟩ | ⟨h', _⟩
      · exact .inl hz
      · exact (hvw.ne h').elim
    · rcases (hm _).mp hr with heq | ht
      · rcases Sym2.eq_iff.mp heq with ⟨_, hz⟩ | ⟨h', _⟩
        · exact .inr hz
        · exact (hvy.ne h').elim
      · exact ((List.nodup_cons.mp (Walk.support_cons _ _ ▸ hrr_p.support_nodup)).1
          (Walk.fst_mem_support_of_mem_edges t ht)).elim
  · exact h.elim (fun h ↦ .inl (h ▸ rfl)) (fun h ↦ .inr ((hm _).mpr (.inl (h ▸ rfl))))

private lemma active_eq_support_of_isCycle {G : SimpleGraph V} {E : Set (Sym2 V)}
    {u : V} {p : (edgeSubgraph G E).Walk u u} (hp : p.IsCycle) (hEeq : E = {e | e ∈ p.edges}) :
    ∀ v, v ∈ {v : V | ∃ w : V, (edgeSubgraph G E).Adj v w} ↔ v ∈ p.support := fun v ↦ ⟨
  fun ⟨_, hw⟩ ↦ Walk.fst_mem_support_of_mem_edges p
    (by simpa [hEeq] using (edgeSubgraph_adj.mp hw).2),
  fun hv ↦ let ⟨w, _, _, hw, _, _⟩ := exists_two_neighbors_of_isCycle hp hv; ⟨w, hw⟩⟩

private lemma cycle_covers_active_and_edges {G : SimpleGraph V} {E : Set (Sym2 V)}
    (hsub : E ⊆ G.edgeSet) (hconn : ((edgeSubgraph G E).induce
      {v : V | ∃ w : V, (edgeSubgraph G E).Adj v w}).Connected)
    (h2reg : ∀ v ∈ {v : V | ∃ w : V, (edgeSubgraph G E).Adj v w},
      ((edgeSubgraph G E).neighborSet v).ncard = 2)
    {u : V} {p : (edgeSubgraph G E).Walk u u} (hp : p.IsCycle) : E = {e | e ∈ p.edges} := by
  let H := edgeSubgraph G E; let A := {v : V | ∃ w : V, H.Adj v w}
  have hstep : ∀ {v}, v ∈ p.support → ∀ w, H.Adj v w → w ∈ p.support ∧ s(v, w) ∈ p.edges := by
    intro v hv w hw
    obtain ⟨w₁, w₂, hne, hw₁, hw₂, hiff⟩ := exists_two_neighbors_of_isCycle hp hv
    have heq : ({w₁, w₂} : Set V) = H.neighborSet v := Set.eq_of_subset_of_ncard_le
      (fun z hz ↦ hz.elim (· ▸ hw₁) (· ▸ hw₂)) (by rw [h2reg v ⟨w₁, hw₁⟩, Set.ncard_pair hne])
      (Set.finite_of_ncard_pos (by rw [h2reg v ⟨w₁, hw₁⟩]; omega))
    have hpe := (hiff w).mpr (by simpa using (heq.symm ▸ hw : w ∈ ({w₁, w₂} : Set V)))
    exact ⟨Walk.fst_mem_support_of_mem_edges p (Sym2.eq_swap ▸ hpe), hpe⟩
  have hcover : ∀ v ∈ A, v ∈ p.support := fun v hvA ↦ by
    let ⟨w₁, _, _, hw₁, _, _⟩ := exists_two_neighbors_of_isCycle hp p.start_mem_support
    obtain ⟨q⟩ := hconn.preconnected ⟨u, ⟨w₁, hw₁⟩⟩ ⟨v, hvA⟩
    suffices hw : ∀ {a b : A} (w : (H.induce A).Walk a b),
        a.1 ∈ p.support → b.1 ∈ p.support from hw q p.start_mem_support
    intro a b w ha; induction w with
    | nil => exact ha | @cons _ y _ _ _ ih => exact ih (hstep ha y.1 ‹_›).1
  ext e; induction e using Sym2.ind with | _ a b =>
  exact ⟨fun he ↦ (hstep (hcover a ⟨b, edgeSubgraph_adj.mpr ⟨hsub he, he⟩⟩) b
      (edgeSubgraph_adj.mpr ⟨hsub he, he⟩)).2,
    fun he ↦ (edgeSubgraph_adj.mp (p.adj_of_mem_edges he)).2⟩

private lemma active_finite_of_finite_edges {G : SimpleGraph V} {E : Set (Sym2 V)}
    (hEfin : E.Finite) : {v : V | ∃ w : V, (edgeSubgraph G E).Adj v w}.Finite :=
  (hEfin.biUnion (t := fun e ↦ {z : V | z ∈ e}) fun e _ ↦ by
    induction e using Sym2.ind with | _ x y =>
    exact ((Set.finite_singleton y).insert x).subset fun z hz ↦ by
      simpa [Sym2.mem_iff] using hz).subset fun v ⟨w, hw⟩ ↦
    Set.mem_iUnion₂.mpr ⟨s(v, w), (edgeSubgraph_adj.mp hw).2, Sym2.mem_mk_left v w⟩

private lemma cycle_filter_card_eq_zero_or_two [DecidableEq V] {H : SimpleGraph V}
    {u : V} {p : H.Walk u u} (hp : p.IsCycle) (v : V) :
    (p.edges.toFinset.filter (v ∈ ·)).card = 0 ∨
      (p.edges.toFinset.filter (v ∈ ·)).card = 2 := by
  by_cases hv : v ∈ p.support
  · obtain ⟨w, y, hwy, _, _, hiff⟩ := exists_two_neighbors_of_isCycle hp hv
    have hflt : p.edges.toFinset.filter (v ∈ ·) = {s(v, w), s(v, y)} := by
      ext x; induction x using Sym2.ind with | _ a b =>
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hm, hva⟩ ↦ ?_, fun h ↦ h.elim
        (fun h ↦ ⟨h ▸ (hiff w).mpr (.inl rfl), h ▸ Sym2.mem_mk_left _ _⟩)
        (fun h ↦ ⟨h ▸ (hiff y).mpr (.inr rfl), h ▸ Sym2.mem_mk_left _ _⟩)⟩
      rcases Sym2.mem_iff.mp hva with rfl | rfl
      · exact ((hiff b).mp hm).imp (by rw [·]) (by rw [·])
      · exact ((hiff a).mp (Sym2.eq_swap ▸ hm)).imp
          (by rw [·, Sym2.eq_swap]) (by rw [·, Sym2.eq_swap])
    have hne_pair : s(v, w) ≠ s(v, y) := fun h ↦ hwy (by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1)
    rw [hflt, Finset.card_pair hne_pair]; exact .inr rfl
  · rw [Finset.filter_eq_empty_iff.mpr fun x hx hxv ↦ hv (by
      induction x using Sym2.ind with | _ a b =>
      rw [List.mem_toFinset] at hx
      rcases Sym2.mem_iff.mp hxv with rfl | rfl
      · exact p.fst_mem_support_of_mem_edges hx
      · exact p.fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ hx))]; exact .inl rfl

/-- **Characterization of Independent Cycles**: `IsIndependentCycle (G := G) E` holds iff
`E` is the exact edge set of a simple cycle `p` in `edgeSubgraph G E`. -/
theorem isIndependentCycle_iff_exists_isCycle {G : SimpleGraph V} (E : Set (Sym2 V)) :
    IsIndependentCycle (G := G) E ↔
      ∃ (u : V) (p : (edgeSubgraph G E).Walk u u), p.IsCycle ∧ E = {e | e ∈ p.edges} := by
  classical
  let H := edgeSubgraph G E; let A := {v : V | ∃ w : V, H.Adj v w}; constructor
  · rintro ⟨hsub, hEfin, ⟨a₀, ha₀⟩, hconn, h2reg⟩
    let _ : Finite A := (active_finite_of_finite_edges hEfin).to_subtype
    let _ : Fintype A := Fintype.ofFinite A
    let S : Set ℕ := {n | ∃ (u v : A) (p : (H.induce A).Walk u v), p.IsPath ∧ p.length = n}
    have hSbdd : BddAbove S := ⟨Fintype.card A, fun _ ⟨_, _, p, hp, _⟩ ↦ by
      have := hp.support_nodup.length_le_card; rw [Walk.length_support] at this; omega⟩
    obtain ⟨u, v, p, hp, hlen⟩ := Nat.sSup_mem
      (⟨0, ⟨a₀, ha₀⟩, ⟨a₀, ha₀⟩, .nil, .nil, rfl⟩ : S.Nonempty) hSbdd
    have hpos : 1 ≤ p.length := by
      by_contra h0; obtain ⟨w, hw⟩ := u.2; let wA : A := ⟨w, ⟨u.1, hw.symm⟩⟩
      have hle := le_csSup hSbdd ⟨u, wA, .cons (show (H.induce A).Adj u wA from hw) .nil,
        (Walk.cons_isPath_iff _ .nil).mpr
          ⟨.nil, by simp [show u ≠ wA from fun e ↦ hw.ne (congrArg Subtype.val e)]⟩, rfl⟩
      simp only [Walk.length_cons, Walk.length_nil, zero_add] at hle; rw [← hlen] at hle; omega
    obtain ⟨y, hvy, q', hpr⟩ :=
      walk_cons_of_pos p.reverse (by rw [Walk.length_reverse]; exact hpos)
    have hq_p : (Walk.cons hvy q').IsPath := hpr ▸ hp.reverse
    have hq_len : (Walk.cons hvy q').length = sSup S := by simpa [← hpr] using hlen
    obtain ⟨z, hz, hzy⟩ : ∃ z ∈ H.neighborSet v.1, z ≠ y.1 := by
      by_contra hall; push Not at hall
      have hle := Set.ncard_le_ncard (fun z hz ↦ hall z hz) (Set.finite_singleton y.1)
      rw [Set.ncard_singleton, h2reg v.1 v.2] at hle; omega
    let zA : A := ⟨z, ⟨v.1, hz.symm⟩⟩; have hvz : (H.induce A).Adj v zA := hz
    have hz_q' : zA ∈ q'.support := (List.mem_cons.mp (Walk.support_cons hvy q' ▸ by
      by_contra hnot; have hle := le_csSup hSbdd ⟨zA, u, .cons hvz.symm (.cons hvy q'),
        (Walk.cons_isPath_iff hvz.symm _).mpr ⟨hq_p, hnot⟩, rfl⟩
      simp only [Walk.length_cons] at hle hq_len; omega)).resolve_left
        fun h ↦ hz.ne (congrArg Subtype.val h).symm
    let r := q'.takeUntil zA hz_q'
    have hv_notin : v ∉ r.support := fun h ↦
      ((Walk.cons_isPath_iff hvy q').mp hq_p).2 (q'.support_takeUntil_subset_support hz_q' h)
    have hcycA : (Walk.cons hvz (Walk.cons hvy r).reverse).IsCycle :=
      (Walk.cons_isCycle_iff _ _).mpr
      ⟨((Walk.cons_isPath_iff hvy r).mpr ⟨hq_p.of_cons.takeUntil hz_q', hv_notin⟩).reverse,
       fun hm ↦ by
        rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_cons, List.mem_cons] at hm
        rcases hm with heq | hr_mem
        · rcases Sym2.eq_iff.mp heq with ⟨_, hyz⟩ | ⟨hvy', _⟩
          · exact hzy (congrArg Subtype.val hyz)
          · exact (show H.Adj v.1 y.1 from hvy).ne (congrArg Subtype.val hvy')
        · exact hv_notin (r.fst_mem_support_of_mem_edges hr_mem)⟩
    let cyc : H.Walk v.1 v.1 := (Walk.cons hvz (Walk.cons hvy r).reverse).map ⟨Subtype.val, (·)⟩
    exact ⟨v.1, cyc, hcycA.map Subtype.val_injective,
      cycle_covers_active_and_edges hsub hconn h2reg (hcycA.map Subtype.val_injective)⟩
  · rintro ⟨u, p, hp, hEeq⟩
    have hA_eq := active_eq_support_of_isCycle hp hEeq
    have huA : u ∈ A := (hA_eq u).mpr p.start_mem_support
    refine ⟨fun e he ↦ by induction e using Sym2.ind with | _ a b =>
        exact (edgeSubgraph_adj.mp (p.adj_of_mem_edges (by simpa [hEeq] using he))).1,
      (show E = ↑p.edges.toFinset by ext e; simp [hEeq]) ▸ Finset.finite_toSet _,
      ⟨u, huA⟩, (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        have hto : ∀ {x : V} (hx : x ∈ A), (H.induce A).Reachable ⟨u, huA⟩ ⟨x, hx⟩ :=
          fun {x} hx ↦ ⟨(p.takeUntil x ((hA_eq x).mp hx)).induce A fun z hz ↦
            (hA_eq z).mpr (p.support_takeUntil_subset_support ((hA_eq x).mp hx) hz)⟩
        exact (hto ha).symm.trans (hto hb), ⟨⟨u, huA⟩⟩⟩, fun v hv ↦ ?_⟩
    obtain ⟨w, y, hwy, hw, hy, hiff⟩ := exists_two_neighbors_of_isCycle hp ((hA_eq v).mp hv)
    rw [show H.neighborSet v = {w, y} by ext z; exact ⟨fun hz ↦ (hiff z).mp
      (by simpa [hEeq] using (edgeSubgraph_adj.mp hz).2), fun h ↦ h.elim (· ▸ hw) (· ▸ hy)⟩,
      Set.ncard_pair hwy]

/-- Every simple cycle inside an independent cycle `E` traverses all edges of `E` and has length
`E.ncard`. -/
theorem IsIndependentCycle.eq_edges_of_isCycle {G : SimpleGraph V} {E : Set (Sym2 V)}
    (hE : IsIndependentCycle (G := G) E) {u : V} (p : (edgeSubgraph G E).Walk u u)
    (hp : p.IsCycle) : {e | e ∈ p.edges} = E ∧ p.length = E.ncard := by
  classical
  obtain ⟨hsub, _, _, hconn, h2reg⟩ := (isIndependentCycle_iff E).mp hE
  have heq := (cycle_covers_active_and_edges hsub hconn h2reg hp).symm
  have hcard : E.ncard = p.edges.toFinset.card := by
    rw [← Set.ncard_coe_finset p.edges.toFinset]; congr 1; ext e; simp [← heq]
  exact ⟨heq, by rw [hcard, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]⟩

private lemma mem_support_induce {H : SimpleGraph V} {A : Set V} :
    ∀ {a b : V} (s : H.Walk a b) (hs : ∀ z ∈ s.support, z ∈ A) {q : A},
      q ∈ (s.induce A hs).support → q.1 ∈ s.support
  | _, _, .nil, _, _, hq => by simp_all
  | _, _, .cons h s₁, _, _, hq => (List.mem_cons.mp hq).elim (· ▸ Walk.start_mem_support _)
      (fun ht ↦ Walk.support_subset_support_cons s₁ h (mem_support_induce s₁ _ ht))

private lemma mem_edges_induce {H : SimpleGraph V} {A : Set V} :
    ∀ {a b : V} (s : H.Walk a b) (hs : ∀ z ∈ s.support, z ∈ A) {e' : Sym2 A},
      e' ∈ (s.induce A hs).edges → e'.map Subtype.val ∈ s.edges
  | _, _, .cons _ s₁, _, _, he' => (List.mem_cons.mp he').elim (· ▸ List.mem_cons_self)
      (fun ht ↦ List.mem_cons_of_mem _ (mem_edges_induce s₁ _ ht))

private lemma end_mem_support_tail_of_ne {H : SimpleGraph V} {a b : V} (hne : a ≠ b)
    (q : H.Walk a b) : b ∈ q.support.tail := by
  cases q with
  | nil => exact (hne rfl).elim
  | cons _ q' => exact q'.end_mem_support

/-- Every independent cycle is `2`-vertex-connected on its active vertices
(`RGB2_nolineno.tex:751`). -/
theorem IsIndependentCycle.isVertexConnected_two {G : SimpleGraph V} {E : Set (Sym2 V)}
    (hE : IsIndependentCycle (G := G) E) :
    ((edgeSubgraph G E).induce
      {v : V | ∃ w : V, (edgeSubgraph G E).Adj v w}).IsVertexConnected 2 := by
  classical
  let H := edgeSubgraph G E; let A := {v : V | ∃ w : V, H.Adj v w}
  obtain ⟨u₀, p, hp, heqE⟩ := (isIndependentCycle_iff_exists_isCycle E).mp hE
  have hA_eq := active_eq_support_of_isCycle hp heqE
  let _ : Finite A :=
    (active_finite_of_finite_edges ((isIndependentCycle_iff E).mp hE).2.1).to_subtype
  let _ : Fintype A := Fintype.ofFinite A
  rw [isVertexConnected_two_iff_card]; refine ⟨?_, fun v ↦ ?_⟩
  · obtain ⟨w, y, hwy, hw, hy, _⟩ := exists_two_neighbors_of_isCycle hp p.start_mem_support
    have hle := Finset.card_le_univ
      ({⟨u₀, ⟨w, hw⟩⟩, ⟨w, ⟨u₀, hw.symm⟩⟩, ⟨y, ⟨u₀, hy.symm⟩⟩} : Finset A)
    rwa [Finset.card_insert_of_notMem, Finset.card_pair] at hle <;>
      simp [Subtype.ext_iff, hw.ne, hy.ne, hwy]
  · have hq := hp.rotate ((hA_eq v.1).mp v.2)
    obtain ⟨w, hvw, r, hqr⟩ := walk_cons_of_pos (p.rotate v.1 ((hA_eq v.1).mp v.2))
      (by have := hq.three_le_length; omega)
    have hr_p : r.IsPath := ((Walk.cons_isCycle_iff r hvw).mp (hqr ▸ hq)).1
    have hw_ne : (⟨w, ⟨v.1, hvw.symm⟩⟩ : A) ≠ v := fun heq ↦ hvw.ne' (congrArg Subtype.val heq)
    let Gv := (H.induce A).induce ({v}ᶜ : Set A)
    have hto_w : ∀ x : ({v}ᶜ : Set A), Gv.Reachable ⟨⟨w, ⟨v.1, hvw.symm⟩⟩, hw_ne⟩ x := fun x ↦ by
      obtain ⟨y, hy⟩ := x.1.2
      have hx_r : x.1.1 ∈ r.support := (List.mem_cons.mp (Walk.support_cons hvw r ▸
        Walk.fst_mem_support_of_mem_edges _ (by
          rw [← hqr, (p.rotate_edges v.1 ((hA_eq v.1).mp v.2)).mem_iff]
          simpa [heqE] using (edgeSubgraph_adj.mp hy).2))).resolve_left
          (fun h ↦ x.2 (Subtype.ext h))
      have hv_notin : v.1 ∉ (r.takeUntil x.1.1 hx_r).support := fun hv_in ↦ by
        have hspec := congrArg Walk.support (r.take_spec hx_r); rw [Walk.support_append] at hspec
        refine (List.disjoint_of_nodup_append (hspec ▸ hr_p.support_nodup)) hv_in ?_
        exact end_mem_support_tail_of_ne (fun h ↦ x.2 (Subtype.ext h)) (r.dropUntil x.1.1 hx_r)
      let hr_sub : ∀ z ∈ (r.takeUntil x.1.1 hx_r).support, z ∈ A := fun z hz ↦ (hA_eq z).mpr
        ((p.mem_support_rotate_iff v.1 _).mp (hqr ▸ Walk.support_subset_support_cons r hvw
          (r.support_takeUntil_subset_support hx_r hz)))
      exact ⟨((r.takeUntil x.1.1 hx_r).induce A hr_sub).induce ({v}ᶜ : Set A) fun q hq hqv ↦
        hv_notin (hqv ▸ mem_support_induce (r.takeUntil x.1.1 hx_r) hr_sub hq)⟩
    rw [connected_iff]
    exact ⟨fun x y ↦ (hto_w x).symm.trans (hto_w y), ⟨⟨⟨w, ⟨v.1, hvw.symm⟩⟩, hw_ne⟩⟩⟩

/-- Deleting any edge `e ∈ E` from an independent cycle `E` yields a tree (`1`-connected and
acyclic) that is no longer `2`-vertex-connected (`RGB2_nolineno.tex:751`). -/
theorem IsIndependentCycle.deleteEdge_isTree {G : SimpleGraph V} {E : Set (Sym2 V)}
    (hE : IsIndependentCycle (G := G) E) {e : Sym2 V} (he : e ∈ E) :
    let H := edgeSubgraph G E; let A := {v : V | ∃ w : V, H.Adj v w}
    let eA : Sym2 A := e.map (fun v ↦
      let _ := Classical.dec (v ∈ A)
      if hv : v ∈ A then ⟨v, hv⟩ else
        ⟨((isIndependentCycle_iff E).mp hE).2.2.1.some,
          ((isIndependentCycle_iff E).mp hE).2.2.1.some_mem⟩)
    (((H.induce A).deleteEdges {eA}).IsTree ∧
      ¬ ((H.induce A).deleteEdges {eA}).IsVertexConnected 2) := by
  classical
  intro H A eA; obtain ⟨_, hEfin, _, _, h2reg⟩ := (isIndependentCycle_iff E).mp hE
  obtain ⟨u₀, p, hp, heqE⟩ := (isIndependentCycle_iff_exists_isCycle E).mp hE
  have he_p : e ∈ p.edges := by simpa [heqE] using he
  induction e using Sym2.ind with | _ v₁ v₂ =>
  have hv₁_s : v₁ ∈ p.support := p.fst_mem_support_of_mem_edges he_p
  obtain ⟨c₂, hc₂, hc₂_snd, _⟩ := Walk.IsCycle.exists_isCycle_snd_verts_eq (hp.rotate hv₁_s)
    (Walk.adj_toSubgraph_iff_mem_edges.mpr ((p.rotate_edges v₁ hv₁_s).mem_iff.mpr he_p))
  obtain ⟨v₂', hv₁₂, r, hc₂_eq⟩ := walk_cons_of_pos c₂ (by have := hc₂.three_le_length; omega)
  have hv₂' : v₂' = v₂ := by simpa [hc₂_eq] using hc₂_snd
  subst v₂'; have hc₂' : (Walk.cons hv₁₂ r).IsCycle := hc₂_eq ▸ hc₂
  have hc₂_edges := (hE.eq_edges_of_isCycle (Walk.cons hv₁₂ r) hc₂').1
  have hno_e : s(v₁, v₂) ∉ r.edges :=
    (List.nodup_cons.mp (Walk.edges_cons _ _ ▸ hc₂'.isTrail.edges_nodup)).1
  have hv₁A : v₁ ∈ A := ⟨v₂, hv₁₂⟩; have hv₂A : v₂ ∈ A := ⟨v₁, hv₁₂.symm⟩
  have heA : eA = s((⟨v₁, hv₁A⟩ : A), (⟨v₂, hv₂A⟩ : A)) := by simp [eA, hv₁A, hv₂A]
  let HA := (H.induce A).deleteEdges {eA}
  have hAs : ∀ z ∈ (Walk.cons hv₁₂ r).support, z ∈ A := fun z hz ↦
    let ⟨w, _, _, hw, _, _⟩ := exists_two_neighbors_of_isCycle hc₂' hz; ⟨w, hw⟩
  have hrx : ∀ x : A, x.1 ∈ r.support := fun x ↦ by
    have hx := (active_eq_support_of_isCycle hc₂' hc₂_edges.symm x.1).mp x.2
    rw [Walk.support_cons hv₁₂ r] at hx
    exact (List.mem_cons.mp hx).elim (· ▸ r.end_mem_support) id
  refine ⟨⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨v₁, hv₁A⟩⟩⟩, fun x c hc ↦ ?_⟩, fun h2 ↦ ?_⟩
  · have hto : ∀ x : A, HA.Reachable ⟨v₂, hv₂A⟩ x := fun x ↦
      ⟨((r.takeUntil x.1 (hrx x)).induce A fun z hz ↦ hAs z
        (Walk.support_subset_support_cons r hv₁₂ (r.support_takeUntil_subset_support _ hz)))
        |>.toDeleteEdges {eA} fun e' he' hmem ↦ hno_e <| by
          have hm : eA.map Subtype.val = s(v₁, v₂) := by rw [heA]; rfl
          have hsp := congrArg Walk.edges (r.take_spec (hrx x)); rw [Walk.edges_append] at hsp
          rw [← hsp]; exact List.mem_append.mpr (.inl (hm ▸ (Set.mem_singleton_iff.mp hmem) ▸
            mem_edges_induce _ _ he'))⟩
    exact (hto a).symm.trans (hto b)
  · let cH : H.Walk x.1 x.1 := c.map ⟨Subtype.val, fun h ↦ (deleteEdges_adj.mp h).1⟩
    have hmem_e : s(v₁, v₂) ∈ cH.edges := by
      simpa using (Set.ext_iff.mp (hE.eq_edges_of_isCycle cH
        (hc.map Subtype.val_injective)).1 s(v₁, v₂)).mpr he
    rw [show cH.edges = _ from Walk.edges_map _ _, List.mem_map] at hmem_e
    obtain ⟨e', he', heq⟩ := hmem_e; induction e' using Sym2.ind with | _ a b =>
    have hadj := c.adj_of_mem_edges he'; rw [deleteEdges_adj, Set.mem_singleton_iff, heA] at hadj
    apply hadj.2; change s(a.1, b.1) = s(v₁, v₂) at heq
    exact (Sym2.eq_iff.mp heq).elim
      (fun ⟨h1, h2⟩ ↦ Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h1, Subtype.ext h2⟩))
      (fun ⟨h1, h2⟩ ↦ Sym2.eq_iff.mpr (.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
  · let _ : Finite A := (active_finite_of_finite_edges hEfin).to_subtype
    let _ : Fintype A := Fintype.ofFinite A
    have hdeg : 2 ≤ (HA.neighborSet ⟨v₁, hv₁A⟩).ncard := by
      rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
      exact h2.two_le_degree_of_two ⟨v₁, hv₁A⟩
    have hsub_n : (Subtype.val '' HA.neighborSet ⟨v₁, hv₁A⟩) ⊆ H.neighborSet v₁ \ {v₂} := by
      rintro z ⟨zA, hzA, rfl⟩
      rw [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, heA] at hzA
      exact ⟨hzA.1, fun hzv₂ ↦ hzA.2 (by rw [show zA = ⟨v₂, hv₂A⟩ from Subtype.ext hzv₂])⟩
    have hle1 := ((Set.ncard_image_of_injective _ Subtype.val_injective) ▸ Set.ncard_le_ncard
        hsub_n (Set.finite_of_ncard_pos (by rw [h2reg v₁ hv₁A]; omega)).sdiff).trans
      (by rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hv₁₂), Set.ncard_singleton,
        h2reg v₁ hv₁A])
    omega

/-- **Odd-cycle number** `oc(T_r)`: minimum edges of `T_r` to delete to leave a `2`-colorable
subgraph. -/
noncomputable def oddCycleNumber (G : SimpleGraph V) (T_r : Set (Sym2 V)) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ T_r ∧
    (edgeSubgraph G (T_r \ (S : Set (Sym2 V)))).Colorable 2 ∧ S.card = n}

theorem oddCycleNumber_def (G : SimpleGraph V) (T_r : Set (Sym2 V)) :
    oddCycleNumber G T_r = sInf {n : ℕ | ∃ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ T_r ∧
      (edgeSubgraph G (T_r \ (S : Set (Sym2 V)))).Colorable 2 ∧ S.card = n} := by rfl

/-- **Even-cycle number** `ec(T_r)`: minimum edges of `T_r` to delete to remove even cycles. -/
noncomputable def evenCycleNumber (G : SimpleGraph V) (T_r : Set (Sym2 V)) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ T_r ∧
    (∀ (u : V) (p : (edgeSubgraph G (T_r \ (S : Set (Sym2 V)))).Walk u u),
      p.IsCycle → Odd p.length) ∧ S.card = n}

theorem evenCycleNumber_def (G : SimpleGraph V) (T_r : Set (Sym2 V)) :
    evenCycleNumber G T_r = sInf {n : ℕ | ∃ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ T_r ∧
      (∀ (u : V) (p : (edgeSubgraph G (T_r \ (S : Set (Sym2 V)))).Walk u u),
        p.IsCycle → Odd p.length) ∧ S.card = n} := by rfl

private lemma oddCycleSet_nonempty [Finite V] (G : SimpleGraph V) (T_r : Set (Sym2 V)) :
    {n : ℕ | ∃ S : Finset (Sym2 V), (S : Set (Sym2 V)) ⊆ T_r ∧
      (edgeSubgraph G (T_r \ (S : Set (Sym2 V)))).Colorable 2 ∧ S.card = n}.Nonempty := by
  classical
  let _ := Fintype.ofFinite V; let S := G.edgeFinset.filter (· ∈ T_r)
  refine ⟨S.card, S, fun e he ↦ (Finset.mem_filter.mp he).2,
    ⟨Coloring.mk (fun _ ↦ 0) fun {u v} huv _ ↦ ?_⟩, rfl⟩
  rw [edgeSubgraph_adj] at huv
  exact huv.2.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr huv.1, huv.2.1⟩))

@[simp]
theorem oddCycleNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) (T_r : Set (Sym2 V)) :
    oddCycleNumber G T_r = 0 ↔ (edgeSubgraph G T_r).Colorable 2 := by
  rw [oddCycleNumber_def]; constructor
  · intro h0; obtain ⟨S, _, hcol, hcard⟩ := Nat.sInf_mem (oddCycleSet_nonempty G T_r) |> (h0 ▸ ·)
    rw [Finset.card_eq_zero] at hcard; subst hcard; simpa using hcol
  · intro hcol; exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, by simp, by simpa using hcol, rfl⟩)

theorem oddCycleNumber_insert_eq_one [Finite V] (G : SimpleGraph V) (T_r : Set (Sym2 V))
    (e : Sym2 V) (_ : (edgeSubgraph G T_r).Colorable 2)
    (hnot : ¬ (edgeSubgraph G (insert e T_r)).Colorable 2) :
    oddCycleNumber G (insert e T_r) = 1 := by
  have he_not : e ∉ T_r := fun h ↦ hnot (by rwa [Set.insert_eq_of_mem h])
  have hle : oddCycleNumber G (insert e T_r) ≤ 1 := by
    rw [oddCycleNumber_def]; exact Nat.sInf_le ⟨{e}, by simp,
      by rwa [show insert e T_r \ ({e} : Finset (Sym2 V)) = T_r by ext x; simp [he_not]], rfl⟩
  have hne : oddCycleNumber G (insert e T_r) ≠ 0 :=
    fun h0 ↦ hnot ((oddCycleNumber_eq_zero_iff G (insert e T_r)).mp h0)
  omega

theorem mem_edges_of_odd_isCycle_insert {G : SimpleGraph V} {T_r : Set (Sym2 V)}
    {e : Sym2 V} (hbip : (edgeSubgraph G T_r).Colorable 2)
    {u : V} {p : (edgeSubgraph G (insert e T_r)).Walk u u} (_ : p.IsCycle)
    (hodd : Odd p.length) : e ∈ p.edges := by
  by_contra hno
  let q : (edgeSubgraph G T_r).Walk u u := p.transfer _ fun e' he' ↦ by
    induction e' using Sym2.ind with | _ a b =>
    have ha := (edgeSubgraph_adj).mp (p.adj_of_mem_edges he')
    exact edgeSubgraph_adj.mpr
      ⟨ha.1, (Set.mem_insert_iff.mp ha.2).resolve_left fun h ↦ hno (h ▸ he')⟩
  have hev := even_length_of_colorable_two hbip q
  rw [Walk.length_transfer] at hev; exact (Nat.not_even_iff_odd.mpr hodd) hev

end IndependentCycles

/-! ### 2. Figure 31 Combination `C_1 ⊕ C_3` (`RGB2_nolineno.tex:754-771`) -/

section Figure31

/-- The `9`-edge `Finset` of Figure 31 (`RGB2_nolineno.tex:761-770`), indexing
`v₀, v₁, v₂, v_c, v₇, v₅, v₆, v_a` as `0, 1, 2, 3, 4, 5, 6, 7 : Fin 8`. -/
def fig31EdgesFinset : Finset (Sym2 (Fin 8)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0), s(5, 6), s(6, 4), s(3, 7), s(7, 5)}

theorem fig31EdgesFinset_def : fig31EdgesFinset =
    {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0), s(5, 6), s(6, 4), s(3, 7), s(7, 5)} := by
  dsimp only [fig31EdgesFinset]

/-- Underlying `Set (Sym2 (Fin 8))` of Figure 31 (`EC`). -/
def fig31Edges : Set (Sym2 (Fin 8)) := (fig31EdgesFinset : Set (Sym2 (Fin 8)))

theorem fig31Edges_def : fig31Edges = (fig31EdgesFinset : Set (Sym2 (Fin 8))) := by
  dsimp only [fig31Edges]

/-- Simple graph on `Fin 8` spanned by `fig31Edges`. -/
def fig31Graph : SimpleGraph (Fin 8) := SimpleGraph.fromEdgeSet fig31Edges

@[simp]
theorem fig31Graph_adj (u v : Fin 8) :
    fig31Graph.Adj u v ↔ u ≠ v ∧ s(u, v) ∈ fig31EdgesFinset := by
  simp only [fig31Graph, fromEdgeSet_adj, fig31Edges, Finset.mem_coe, and_comm]

theorem fig31_ncard : fig31Edges.ncard = 9 := by rw [fig31Edges, Set.ncard_coe_finset]; decide

private def fig31C1 : Finset (Sym2 (Fin 8)) := {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0)}
private def fig31C2 : Finset (Sym2 (Fin 8)) := {s(5, 6), s(6, 4), s(3, 4), s(3, 7), s(7, 5)}
private def fig31C3 : Finset (Sym2 (Fin 8)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 7), s(7, 5), s(5, 6), s(6, 4), s(4, 0)}
private def fig31Sub (bL bR bM : Bool) : Finset (Sym2 (Fin 8)) :=
  (if bL then {s(0, 1), s(1, 2), s(2, 3), s(4, 0)} else ∅) ∪
  (if bR then {s(5, 6), s(6, 4), s(3, 7), s(7, 5)} else ∅) ∪ (if bM then {s(3, 4)} else ∅)

private lemma fig31_cycle_subsets (S : Finset (Sym2 (Fin 8))) (hsub : S ⊆ fig31EdgesFinset)
    (h3 : 3 ≤ S.card)
    (heven : ∀ v : Fin 8, (S.filter (v ∈ ·)).card = 0 ∨ (S.filter (v ∈ ·)).card = 2) :
    S = fig31C1 ∨ S = fig31C2 ∨ S = fig31C3 := by
  have d2 : ∀ v : Fin 8, ∀ {a b : Sym2 (Fin 8)}, v ∈ a → v ∈ b →
      (∀ x ∈ fig31EdgesFinset, v ∈ x → x = a ∨ x = b) → (a ∈ S ↔ b ∈ S) := fun v {a b} ha hb hi ↦
    have hc : ∀ x ∈ S, v ∈ x → (∀ z ∈ S, v ∈ z → z = x) → False := fun x hx hvx ho ↦ by
      have hf : S.filter (v ∈ ·) = {x} := Finset.ext fun z ↦
        ⟨fun h ↦ let m := Finset.mem_filter.mp h; Finset.mem_singleton.mpr (ho z m.1 m.2),
         fun h ↦ Finset.mem_filter.mpr
           ⟨Finset.mem_singleton.mp h ▸ hx, Finset.mem_singleton.mp h ▸ hvx⟩⟩
      have := heven v; rw [hf, Finset.card_singleton] at this; omega
    ⟨fun h ↦ by_contra fun hn ↦ hc _ h ha fun z hz hvz ↦
        (hi z (hsub hz) hvz).resolve_right (hn <| · ▸ hz),
     fun h ↦ by_contra fun hn ↦ hc _ h hb fun z hz hvz ↦
        (hi z (hsub hz) hvz).resolve_left (hn <| · ▸ hz)⟩
  have hL1 := d2 0 (a := s(4, 0)) (b := s(0, 1)) (by decide) (by decide) (by decide)
  have hL2 := d2 1 (a := s(1, 2)) (b := s(0, 1)) (by decide) (by decide) (by decide)
  have hL3 := d2 2 (a := s(2, 3)) (b := s(1, 2)) (by decide) (by decide) (by decide)
  have hR1 := d2 5 (a := s(7, 5)) (b := s(5, 6)) (by decide) (by decide) (by decide)
  have hR2 := d2 6 (a := s(6, 4)) (b := s(5, 6)) (by decide) (by decide) (by decide)
  have hR3 := d2 7 (a := s(3, 7)) (b := s(7, 5)) (by decide) (by decide) (by decide)
  have hmem_sub : ∀ bL bR bM : Bool,
      (s(0, 1) ∈ fig31Sub bL bR bM ↔ bL = true) ∧ (s(1, 2) ∈ fig31Sub bL bR bM ↔ bL = true) ∧
      (s(2, 3) ∈ fig31Sub bL bR bM ↔ bL = true) ∧ (s(4, 0) ∈ fig31Sub bL bR bM ↔ bL = true) ∧
      (s(5, 6) ∈ fig31Sub bL bR bM ↔ bR = true) ∧ (s(6, 4) ∈ fig31Sub bL bR bM ↔ bR = true) ∧
      (s(3, 7) ∈ fig31Sub bL bR bM ↔ bR = true) ∧ (s(7, 5) ∈ fig31Sub bL bR bM ↔ bR = true) ∧
      (s(3, 4) ∈ fig31Sub bL bR bM ↔ bM = true) := by decide
  have hsub_sub : ∀ bL bR bM : Bool, fig31Sub bL bR bM ⊆ fig31EdgesFinset := by decide
  have hcases : ∀ y ∈ fig31EdgesFinset,
      y = s(0, 1) ∨ y = s(1, 2) ∨ y = s(2, 3) ∨ y = s(3, 4) ∨ y = s(4, 0) ∨
      y = s(5, 6) ∨ y = s(6, 4) ∨ y = s(3, 7) ∨ y = s(7, 5) := by decide
  have hS_eq : S = fig31Sub (decide (s(0, 1) ∈ S)) (decide (s(5, 6) ∈ S))
      (decide (s(3, 4) ∈ S)) := Finset.ext fun x ↦ by
    by_cases hxF : x ∈ fig31EdgesFinset
    · rcases hcases x hxF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hmem_sub, hL1, hL2, hL3, hR1, hR2, hR3, decide_eq_true_eq]
    · exact ⟨fun hx ↦ (hxF (hsub hx)).elim, fun hx ↦ (hxF (hsub_sub _ _ _ hx)).elim⟩
  have hchk : ∀ bL bR bM : Bool, 3 ≤ (fig31Sub bL bR bM).card →
      ((fig31Sub bL bR bM).filter ((3 : Fin 8) ∈ ·)).card = 0 ∨
        ((fig31Sub bL bR bM).filter ((3 : Fin 8) ∈ ·)).card = 2 →
      fig31Sub bL bR bM = fig31C1 ∨ fig31Sub bL bR bM = fig31C2 ∨
        fig31Sub bL bR bM = fig31C3 := by decide
  rw [hS_eq] at h3 ⊢; exact hchk _ _ _ h3 (by rw [← hS_eq]; exact heven 3)

private lemma f31 {C : Finset (Sym2 (Fin 8))} (a b : Fin 8)
    (h : a ≠ b ∧ s(a, b) ∈ fig31EdgesFinset ∧ s(a, b) ∈ C := by decide) :
    (edgeSubgraph fig31Graph (C : Set (Sym2 (Fin 8)))).Adj a b :=
  edgeSubgraph_adj.mpr ⟨(fig31Graph_adj a b).mpr ⟨h.1, h.2.1⟩, Finset.mem_coe.mpr h.2.2⟩

private lemma fig31_cycle_info {C : Finset (Sym2 (Fin 8))} {u₀ : Fin 8}
    (q : (edgeSubgraph fig31Graph (C : Set (Sym2 (Fin 8)))).Walk u₀ u₀)
    (hnd_e : q.edges.Nodup) (hne : q ≠ .nil) (hnd_s : q.support.tail.Nodup)
    (hcov : ∀ e : Sym2 (Fin 8), e ∈ C ↔ e ∈ q.edges) (hlen : q.length = C.card) :
    IsIndependentCycle (G := fig31Graph) (C : Set (Sym2 (Fin 8))) ∧
      (C : Set (Sym2 (Fin 8))).ncard = C.card ∧
      ∃ (u : Fin 8) (p : (edgeSubgraph fig31Graph (C : Set (Sym2 (Fin 8)))).Walk u u),
        p.IsCycle ∧ p.length = C.card :=
  have hq : q.IsCycle := by rw [Walk.isCycle_def, Walk.isTrail_def]; exact ⟨hnd_e, hne, hnd_s⟩
  ⟨(isIndependentCycle_iff_exists_isCycle _).mpr
      ⟨u₀, q, hq, by ext e; exact Finset.mem_coe.trans (hcov e)⟩,
    Set.ncard_coe_finset _, u₀, q, hq, hlen⟩

/-- Deleting the shared chord `s(3, 4)` (`v_c v₇`) from Figure 31 leaves an independent even
`8`-cycle `C₃`, so the remaining graph is `2`-colorable (`RGB2_nolineno.tex:769-770`). -/
theorem fig31_del_shared_isIndependentCycle :
    IsIndependentCycle (G := fig31Graph) (fig31Edges \ {s(3, 4)}) ∧
    (edgeSubgraph fig31Graph (fig31Edges \ {s(3, 4)})).Colorable 2 ∧
    ∃ (u : Fin 8) (p : (edgeSubgraph fig31Graph (fig31Edges \ {s(3, 4)})).Walk u u),
      p.IsCycle ∧ p.length = 8 := by
  have heqE : fig31Edges \ {s(3, 4)} = (fig31C3 : Set (Sym2 (Fin 8))) := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_sdiff, fig31Edges, Finset.mem_coe, Set.mem_singleton_iff]; revert a b; decide
  let q3 : (edgeSubgraph fig31Graph (fig31C3 : Set (Sym2 (Fin 8)))).Walk 0 0 :=
    .cons (f31 0 1) (.cons (f31 1 2) (.cons (f31 2 3) (.cons (f31 3 7)
      (.cons (f31 7 5) (.cons (f31 5 6) (.cons (f31 6 4) (.cons (f31 4 0) .nil)))))))
  obtain ⟨hI, _, u, p, hp, hlen⟩ := fig31_cycle_info q3 (by decide) (by simp [q3]) (by decide)
    (fun e ↦ by induction e using Sym2.ind with | _ a b => revert a b; decide) rfl
  have hcol : (edgeSubgraph fig31Graph (fig31Edges \ {s(3, 4)})).Colorable 2 :=
    ⟨Coloring.mk (fun v : Fin 8 ↦ ![0, 1, 0, 1, 1, 1, 0, 0] v) fun {a b} hab ↦ by
      obtain ⟨hG, hm⟩ := edgeSubgraph_adj.mp hab; have hG' := (fig31Graph_adj a b).mp hG
      simp only [Set.mem_sdiff, fig31Edges, Finset.mem_coe, Set.mem_singleton_iff] at hm
      fin_cases a <;> fin_cases b <;> revert hG' hm <;> decide⟩
  rw [heqE]; exact ⟨hI, by rwa [← heqE], u, p, hp, hlen⟩

/-- Deleting any edge `e ≠ s(3, 4)` of Figure 31 leaves a unique simple cycle (either `C₁` or
`C₂`), which is an independent odd `5`-cycle (`RGB2_nolineno.tex:770`). -/
theorem fig31_del_other_unique_odd_cycle {e : Sym2 (Fin 8)} (he : e ∈ fig31EdgesFinset)
    (hne34 : e ≠ s(3, 4)) :
    ∃ C : Set (Sym2 (Fin 8)), IsIndependentCycle (G := fig31Graph) C ∧ C.ncard = 5 ∧
      C ⊆ fig31Edges \ {e} ∧
      ∀ (u : Fin 8) (p : (edgeSubgraph fig31Graph (fig31Edges \ {e})).Walk u u),
        p.IsCycle → {x | x ∈ p.edges} = C ∧ p.length = 5 := by
  let q1 : (edgeSubgraph fig31Graph (fig31C1 : Set (Sym2 (Fin 8)))).Walk 0 0 :=
    .cons (f31 0 1) (.cons (f31 1 2) (.cons (f31 2 3) (.cons (f31 3 4) (.cons (f31 4 0) .nil))))
  let q2 : (edgeSubgraph fig31Graph (fig31C2 : Set (Sym2 (Fin 8)))).Walk 5 5 :=
    .cons (f31 5 6) (.cons (f31 6 4) (.cons (f31 4 3) (.cons (f31 3 7) (.cons (f31 7 5) .nil))))
  obtain ⟨hI1, hC1, _⟩ := fig31_cycle_info q1 (by decide) (by simp [q1]) (by decide)
    (fun x ↦ by induction x using Sym2.ind with | _ a b => revert a b; decide) rfl
  obtain ⟨hI2, hC2, _⟩ := fig31_cycle_info q2 (by decide) (by simp [q2]) (by decide)
    (fun x ↦ by induction x using Sym2.ind with | _ a b => revert a b; decide) rfl
  have hno_p : ∀ {u} (p : (edgeSubgraph fig31Graph (fig31Edges \ {e})).Walk u u)
      (C₀ : Finset (Sym2 (Fin 8))), e ∈ C₀ → p.edges.toFinset ≠ C₀ := fun p C₀ heC hpC ↦ by
    have hm : e ∈ p.edges := List.mem_toFinset.mp (hpC ▸ heC)
    induction e using Sym2.ind with | _ a b =>
    exact (edgeSubgraph_adj.mp (p.adj_of_mem_edges hm)).2.2 rfl
  have h12 : ∀ {u : Fin 8} (p : (edgeSubgraph fig31Graph (fig31Edges \ {e})).Walk u u),
      p.IsCycle → p.edges.toFinset = fig31C1 ∨ p.edges.toFinset = fig31C2 := fun p hp ↦ by
    rcases fig31_cycle_subsets _ (fun x hx ↦ by
        induction x using Sym2.ind with | _ a b =>
        exact (edgeSubgraph_adj.mp (p.adj_of_mem_edges (List.mem_toFinset.mp hx))).2.1)
        (by rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]
            exact hp.three_le_length) (cycle_filter_card_eq_zero_or_two hp) with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd h3 (hno_p p fig31C3 ((by decide : ∀ x ∈ fig31EdgesFinset, x ≠ s(3, 4) →
        x ∈ fig31C3) _ he hne34))
  have hfin : ∀ C₀ : Finset (Sym2 (Fin 8)), IsIndependentCycle (G := fig31Graph) (C₀ : Set _) →
      (C₀ : Set (Sym2 (Fin 8))).ncard = 5 → C₀.card = 5 → C₀ ⊆ fig31EdgesFinset → e ∉ C₀ →
      (∀ {u} (p : (edgeSubgraph fig31Graph (fig31Edges \ {e})).Walk u u),
        p.IsCycle → p.edges.toFinset = C₀) →
      ∃ C : Set (Sym2 (Fin 8)), IsIndependentCycle (G := fig31Graph) C ∧ C.ncard = 5 ∧
        C ⊆ fig31Edges \ {e} ∧ ∀ (u : Fin 8)
          (p : (edgeSubgraph fig31Graph (fig31Edges \ {e})).Walk u u),
          p.IsCycle → {x | x ∈ p.edges} = C ∧ p.length = 5 := fun C₀ hI hnc hc hsub hne hp ↦
    ⟨C₀, hI, hnc, fun x hx ↦ ⟨hsub hx, fun h ↦ hne (h ▸ hx)⟩, fun u p hpc ↦
      ⟨by ext x; rw [Set.mem_ofPred_eq, ← List.mem_toFinset, hp p hpc, Finset.mem_coe],
       by rw [← Walk.length_edges, ← List.toFinset_card_of_nodup hpc.isTrail.edges_nodup,
         hp p hpc, hc]⟩⟩
  by_cases he1 : e ∈ fig31C1
  · exact hfin fig31C2 hI2 hC2 (by decide) (by decide)
      ((by decide : ∀ x ∈ fig31C1, x ≠ s(3, 4) → x ∉ fig31C2) _ he1 hne34)
      fun p hp ↦ (h12 p hp).resolve_left (hno_p p fig31C1 he1)
  · exact hfin fig31C1 hI1 hC1 (by decide) (by decide) he1 fun p hp ↦
      (h12 p hp).resolve_right (hno_p p fig31C2 ((by decide : ∀ x ∈ fig31EdgesFinset,
        x ≠ s(3, 4) → x ∉ fig31C1 → x ∈ fig31C2) _ he hne34 he1))

/-- Figure 31 `fig:indepCyc` has odd-cycle number `oddCycleNumber fig31Graph fig31Edges = 1`
(`RGB2_nolineno.tex:770`). -/
theorem fig31_oddCycleNumber : oddCycleNumber fig31Graph fig31Edges = 1 := by
  have hle : oddCycleNumber fig31Graph fig31Edges ≤ 1 := by
    rw [oddCycleNumber_def]
    exact Nat.sInf_le ⟨{s(3, 4)}, by simp [fig31Edges, fig31EdgesFinset],
      by simpa using fig31_del_shared_isIndependentCycle.2.1, rfl⟩
  have hne0 : oddCycleNumber fig31Graph fig31Edges ≠ 0 := fun h0 ↦ by
    have hbip := (oddCycleNumber_eq_zero_iff fig31Graph fig31Edges).mp h0
    let p1 : (edgeSubgraph fig31Graph fig31Edges).Walk 0 0 :=
      .cons (f31 (C := fig31EdgesFinset) 0 1) (.cons (f31 (C := fig31EdgesFinset) 1 2)
        (.cons (f31 (C := fig31EdgesFinset) 2 3) (.cons (f31 (C := fig31EdgesFinset) 3 4)
        (.cons (f31 (C := fig31EdgesFinset) 4 0) .nil))))
    exact absurd (by simpa [p1] using even_length_of_colorable_two hbip p1) (by decide)
  omega

end Figure31

end Papers.arxiv_2309_09999
