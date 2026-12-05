module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gu, Shuaichao Wang, "The degree and
   codegree threshold for generalized triangle and some trees covering", arXiv:2307.01647,
   https://arxiv.org/abs/2307.01647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01647.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircumference
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph

import PaperLib.Combinatorics.ExtremalGraphTheory.ExtendedCycle
import PaperLib.Combinatorics.SimpleGraph.Matching.TutteBerge
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Star Covering and Erdős–Gallai Theorems for `arXiv:2307.01647`

Formalization of Section 1 (`document.tex:272-325`) and Section 3.1 (`document.tex:615-819`) of
Ran Gu and Shuaichao Wang (2023), *The degree and codegree threshold for generalized triangle and
some trees covering* (`arXiv:2307.01647`, `CC BY 4.0`):

- Constructions 4–6 (`Obs \ref{k4ob}`, `\ref{pp22}`, `\ref{S3center lower bound}`).
- `P_2` / `S_2` covering & thresholds (`Thm \ref{s22}`, `Thm \ref{s21}`, `Thm \ref{pp2}`).
- 3-matching-free structure theorem (`Thm \ref{sgBt}`) and `B_t` / `B_t^-` non-vacuity.
- Repaired `S_3`-covering (`Thm \ref{s32}` & `Cor`, `n ≥ 8`; see
  `README.md#formalization-notes`/`Errata.lean` for
  the `n = 7` counterexample), repaired `Thm \ref{girth}` (`2 ≤ G.minDegree`), and `S_3`-center
  covering (`Thm \ref{S3 center cover}` & `Claim`).
- Erdős–Gallai (`Thm \ref{kkkk}`, via `SimpleGraph.exists_tutteBerge_barrier`) and general `S_k`
  covering bounds (`Prop \ref{sk2}`).
-/

public section

namespace Papers.arxiv_2307_01647

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Shared Graph, Cycle, Matching, and Hypergraph Covering Helpers -/

section Helpers

private lemma nodup_four_iff {V : Type*} {a b c d : V} :
    ([a, b, c, d] : List V).Nodup ↔ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]; tauto

private lemma nodup_five_iff {V : Type*} {a b c d e : V} : ([a, b, c, d, e] : List V).Nodup ↔
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]; tauto

private lemma nodup_six_iff {V : Type*} {a b c d e f : V} : ([a, b, c, d, e, f] : List V).Nodup ↔
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
    c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]; tauto

private lemma card_le_four {V : Type*} [DecidableEq V] (a b c d : V) :
    #({a, b, c, d} : Finset V) ≤ 4 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ card_le_two)))

private lemma card_le_five {V : Type*} [DecidableEq V] (a b c d e : V) :
    #({a, b, c, d, e} : Finset V) ≤ 5 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_four b c d e))

private lemma nodup_six_of_card_eq_six {V : Type*} [DecidableEq V] {a b c d e f : V}
    (hc : #({a, b, c, d, e, f} : Finset V) = 6) : ([a, b, c, d, e, f] : List V).Nodup := by
  have st {x : V} {s : Finset V} {k : ℕ} (hk : #s ≤ k) (h : #(insert x s) = k + 1) :
      x ∉ s ∧ #s = k :=
    ⟨fun m ↦ by rw [insert_eq_of_mem m] at h; omega, by have := card_insert_le x s; omega⟩
  obtain ⟨ha, hc5⟩ := st (card_le_five b c d e f) hc
  obtain ⟨hb, hc4⟩ := st (card_le_four c d e f) hc5
  obtain ⟨hc', hc3⟩ := st ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)) hc4
  obtain ⟨hd, hc2⟩ := st card_le_two hc3; have : e ≠ f := fun h ↦ by subst h; simp at hc2
  simp_all [List.nodup_cons]

private lemma walk_isPath_getVert_nodup {V : Type*} {G : SimpleGraph V} {u v : V}
    {q : G.Walk u v} (hq : q.IsPath) {l : List ℕ} (hl : l.Nodup)
    (hbd : ∀ k ∈ l, k ≤ q.length) : (l.map q.getVert).Nodup :=
  hl.map_on fun i hi j hj heq ↦ hq.getVert_injOn (by simp [hbd i hi]) (by simp [hbd j hj]) heq

private lemma mem_triple_23 {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {a b c : V}
    (h : {a, b, c} ∈ H.edges) : {a, c, b} ∈ H.edges := by convert h using 1; ext w; simp; tauto
private lemma mem_triple_12 {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {a b c : V}
    (h : {a, b, c} ∈ H.edges) : {b, a, c} ∈ H.edges := by convert h using 1; ext w; simp; tauto
private lemma mem_triple_13 {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {a b c : V}
    (h : {a, b, c} ∈ H.edges) : {c, b, a} ∈ H.edges := by convert h using 1; ext w; simp; tauto
private lemma mem_triple_231 {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {a b c : V}
    (h : {a, b, c} ∈ H.edges) : {b, c, a} ∈ H.edges := by convert h using 1; ext w; simp; tauto
private lemma mem_triple_312 {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {a b c : V}
    (h : {a, b, c} ∈ H.edges) : {c, a, b} ∈ H.edges := by convert h using 1; ext w; simp; tauto

private lemma exists_mem_of_sdiff_nonempty {V : Type*} [Fintype V] {S : Finset V}
    (hcard : #S < Fintype.card V) : ∃ x : V, x ∉ S := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [card_compl]; omega : 0 < #Sᶜ)
  exact ⟨x, mem_compl.mp hx⟩

private lemma le_card_neighborFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hδ : d ≤ G.minDegree) (v : V) : d ≤ #(G.neighborFinset v) := by
  rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hδ.trans (G.minDegree_le_degree v)

private lemma degree_le_of_incEdges_erase_subset {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {v : V} {A : Finset V}
    (hsub : (H.incEdges v).image (·.erase v) ⊆ A.powersetCard 2) :
    H.degree v ≤ (#A).choose 2 := by
  rw [degree_def, ← card_image_of_injOn (fun e₁ he₁ e₂ he₂ heq ↦ by
    rw [mem_coe, mem_incEdges_iff] at he₁ he₂; dsimp only at heq
    rw [← insert_erase he₁.2, ← insert_erase he₂.2, heq] :
    Set.InjOn (·.erase v) ((H.incEdges v : Finset (Finset V)) : Set (Finset V)))]
  exact (card_le_card hsub).trans (by rw [card_powersetCard])

private lemma hasCoveringAt_linearPathTwo_of_edges {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u c a b d e : V} (he₁ : {c, a, b} ∈ H.edges)
    (he₂ : {c, d, e} ∈ H.edges) (hu : u ∈ ({a, b, c, d, e} : Finset V))
    (hnd : ([a, b, c, d, e] : List V).Nodup) : HasCoveringAt (linearPath 2) H u := by
  let g : Fin 5 → V := ![a, b, c, d, e]; refine hasCoveringAt_iff.mpr ⟨g, fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [g, List.nodup_cons], fun f hf ↦ ?_, ?_⟩
  · rcases mem_linearPath_edges_iff.mp hf with ⟨j, rfl⟩
    fin_cases j <;> [convert mem_triple_231 he₁ using 1; convert he₂ using 1] <;> (ext w; simp [g])
  · simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩

private lemma hasCoveringAt_starThree_of_edges {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {u c v₁ v₂ v₃ v₄ v₅ v₆ : V}
    (he₁ : {c, v₁, v₂} ∈ H.edges) (he₂ : {c, v₃, v₄} ∈ H.edges) (he₃ : {c, v₅, v₆} ∈ H.edges)
    (hu : u ∈ ({c, v₁, v₂, v₃, v₄, v₅, v₆} : Finset V))
    (hnd : ([c, v₁, v₂, v₃, v₄, v₅, v₆] : List V).Nodup) :
    HasCoveringAt (starHypergraph 3) H u := by
  let g : Fin 7 → V := ![c, v₁, v₂, v₃, v₄, v₅, v₆]
  refine hasCoveringAt_iff.mpr ⟨g, fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [g, List.nodup_cons], fun e he ↦ ?_, ?_⟩
  · rcases mem_starHypergraph_edges.mp he with ⟨i, rfl⟩
    fin_cases i <;> [convert he₁ using 1; convert he₂ using 1; convert he₃ using 1] <;>
      (ext w; simp [g])
  · simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> (first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ |
        exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩)

private lemma sym2_disjoint_ne {V : Type*} {a b c d : V} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    Disjoint (s(a, b) : Set V) (s(c, d) : Set V) ∧ s(a, b) ≠ s(c, d) :=
  ⟨Set.disjoint_left.mpr fun _ hv₁ hv₂ ↦ by
    simp only [SetLike.mem_coe, Sym2.mem_iff] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;> tauto,
   fun heq ↦ by rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto⟩

private lemma hasMatchingOfSize_two_of_edges {V : Type*} {G : SimpleGraph V}
    {a b c d : V} (h₁ : G.Adj a b) (h₂ : G.Adj c d) (hnd : ([a, b, c, d] : List V).Nodup) :
    G.HasMatchingOfSize 2 := by
  classical
  rcases nodup_four_iff.mp hnd with ⟨_, hac, had, hbc, hbd, _⟩
  obtain ⟨hd, hne⟩ := sym2_disjoint_ne ⟨hac, had, hbc, hbd⟩
  refine SimpleGraph.hasMatchingOfSize_iff.mpr ⟨{s(a, b), s(c, d)}, ⟨fun e he ↦ by
    simp only [mem_coe, mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> assumption,
    fun e₁ h₁' e₂ h₂' h ↦ by
      simp only [mem_coe, mem_insert, mem_singleton] at h₁' h₂'
      rcases h₁' with rfl | rfl <;> rcases h₂' with rfl | rfl <;>
        first | exact (h rfl).elim | exact hd | exact hd.symm⟩, card_pair hne⟩

private lemma hasMatchingOfSize_three_of_edges {V : Type*} {G : SimpleGraph V}
    {a b c d e f : V} (h₁ : G.Adj a b) (h₂ : G.Adj c d) (h₃ : G.Adj e f)
    (hnd : ([a, b, c, d, e, f] : List V).Nodup) : G.HasMatchingOfSize 3 := by
  classical
  rcases nodup_six_iff.mp hnd with
    ⟨_, hac, had, hae, haf, hbc, hbd, hbe, hbf, _, hce, hcf, hde, hdf, _⟩
  obtain ⟨d12, h12⟩ := sym2_disjoint_ne ⟨hac, had, hbc, hbd⟩
  obtain ⟨d13, h13⟩ := sym2_disjoint_ne ⟨hae, haf, hbe, hbf⟩
  obtain ⟨d23, h23⟩ := sym2_disjoint_ne ⟨hce, hcf, hde, hdf⟩
  refine SimpleGraph.hasMatchingOfSize_iff.mpr ⟨{s(a, b), s(c, d), s(e, f)}, ⟨fun x hx ↦ by
    simp only [mem_coe, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption, fun x₁ hx₁ x₂ hx₂ hxne ↦ by
    simp only [mem_coe, mem_insert, mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with rfl | rfl | rfl <;>
      first | exact (hxne rfl).elim | exact d12 | exact d13 | exact d23 |
        exact d12.symm | exact d13.symm | exact d23.symm⟩,
    by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]⟩

private lemma hasMatchingOfSize_three_of_five_set {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {v₁ v₂ v₃ v₄ v₅ w : V} (hnd : ([v₁, v₂, v₃, v₄, v₅] : List V).Nodup)
    (hw : w ∉ ({v₁, v₂, v₃, v₄, v₅} : Finset V)) {a b c d e : V} (h₁ : G.Adj a w)
    (h₂ : G.Adj b c) (h₃ : G.Adj d e) (hsub : ({v₁, v₂, v₃, v₄, v₅} : Finset V) ⊆ {a, b, c, d, e} :=
      by simp [insert_subset_iff]) : G.HasMatchingOfSize 3 := by
  rcases nodup_five_iff.mp hnd with ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩
  have hc5 : ({v₁, v₂, v₃, v₄, v₅} : Finset V).card = 5 := by
    simp [d12, d13, d14, d15, d23, d24, d25, d34, d35, d45]
  have hle5 := card_le_five a b c d e
  have heq := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  exact hasMatchingOfSize_three_of_edges h₁.symm h₂ h₃
    (nodup_six_of_card_eq_six (by rw [heq, card_insert_of_notMem hw, hc5]))

private lemma hasCycleOfLength_four_of_verts {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hnd : ([a, b, c, d] : List V).Nodup) : G.HasCycleOfLength 4 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hda .nil))),
    (SimpleGraph.Walk.cons_isCycle_iff _ hab).mpr ⟨?_, ?_⟩, rfl⟩
  · simp_all [SimpleGraph.Walk.isPath_def, eq_comm]
  · simp [SimpleGraph.Walk.edges_cons]; simp_all [List.nodup_cons, eq_comm]

private lemma hasCycleOfLength_five_of_verts {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hnd : ([a, b, c, d, e] : List V).Nodup) : G.HasCycleOfLength 5 := by
  refine ⟨a, .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hea .nil)))),
    (SimpleGraph.Walk.cons_isCycle_iff _ hab).mpr ⟨?_, ?_⟩, rfl⟩
  · simp_all [SimpleGraph.Walk.isPath_def, eq_comm]
  · simp [SimpleGraph.Walk.edges_cons]; simp_all [List.nodup_cons, eq_comm]

private lemma exists_adj_of_connected_of_card_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (S : Finset V) (hS : S.Nonempty)
    (hSc : #S < Fintype.card V) : ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS; obtain ⟨t₀, ht₀⟩ := exists_mem_of_sdiff_nonempty hSc
  obtain ⟨p⟩ := hconn s₀ t₀
  have hex : ∀ {x y : V} (w : G.Walk x y), x ∈ S → y ∉ S → ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
    intro x y w; induction w with
    | nil => exact fun hx hy ↦ absurd hx hy
    | cons hxz w ih => exact fun hx hy ↦ if hz : _ ∈ S then ih hz hy else ⟨_, hx, _, hz, hxz⟩
  exact hex p hs₀ ht₀

private lemma exists_two_disjoint_edges_of_four_le_card_of_two_le_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 4 ≤ Fintype.card V)
    (hδ : 2 ≤ G.minDegree) :
    ∃ a b c d : V, ([a, b, c, d] : List V).Nodup ∧ G.Adj a b ∧ G.Adj c d := by
  classical
  obtain ⟨x⟩ := (SimpleGraph.nontrivial_of_one_le_minDegree (G := G) (by omega)).to_nonempty
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp
    (by have := le_card_neighborFinset hδ x; omega : 1 < #(G.neighborFinset x))
  rw [SimpleGraph.mem_neighborFinset] at hy hz
  obtain ⟨w, hw⟩ := exists_mem_of_sdiff_nonempty (S := {x, y, z})
    (by have := (card_insert_le x {y, z}).trans (by rw [card_pair hyz]); omega)
  simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hw
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < #((G.neighborFinset w).erase x) by
    have := le_card_neighborFinset hδ w
    have := pred_card_le_card_erase (a := x) (s := G.neighborFinset w); omega)
  rw [mem_erase, SimpleGraph.mem_neighborFinset] at ht; by_cases hty : t = y
  · exact ⟨x, z, w, y, nodup_four_iff.mpr
      ⟨hz.ne, hw.1.symm, hy.ne, hw.2.2.symm, hyz.symm, hw.2.1⟩, hz, hty ▸ ht.2⟩
  · exact ⟨x, y, w, t, nodup_four_iff.mpr
      ⟨hy.ne, hw.1.symm, ht.1.symm, hw.2.1.symm, fun h ↦ hty h.symm, ht.2.ne⟩, hy, ht.2⟩

private lemma exists_coNeighbor {V : Type*} [Finite V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {a b : V} (hab : a ≠ b) (hco : 1 ≤ H.codegree {a, b}) :
    ∃ z : V, z ≠ a ∧ z ≠ b ∧ {a, b, z} ∈ H.edges := by
  let _ := Fintype.ofFinite V
  rw [← card_neighborhood_eq_codegree (by omega) (card_pair hab)] at hco
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hco
  rw [mem_neighborhood_iff_insert (by omega) (card_pair hab), mem_insert, mem_singleton,
    not_or] at hz; exact ⟨z, hz.1.1, hz.1.2, mem_triple_231 hz.2⟩

end Helpers

/-! ### 2. Constructions 4–6 and Lower-Bound Observations -/

section Constructions456

private lemma card_filter_lt_four {n : ℕ} (hn : 4 ≤ n) :
    #((Finset.univ : Finset (Fin n)).filter fun w ↦ w.1 < 4) = 4 :=
  card_bij (fun w hw ↦ (⟨w.1, (mem_filter.mp hw).2⟩ : Fin 4)) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨⟨i.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, i.2⟩, rfl⟩)

private lemma constG4_degree_ge_of_subset {n : ℕ} {v : Fin n} (S : Finset (Fin n))
    (hsub : ∀ w ∈ S, (v.1 < 4 ∧ w.1 < 4) ∨ (4 ≤ v.1 ∧ 4 ≤ w.1)) (hvS : v ∉ S) (h3 : 3 ≤ #S) :
    3 ≤ (constG4 n).degree v := by
  have hle : #(S.powersetCard 2) ≤ (constG4 n).degree v := by
    rw [degree_def]; refine (card_le_card (t := ((constG4 n).incEdges v).image (·.erase v))
      fun s hs ↦ ?_).trans card_image_le
    rw [mem_powersetCard] at hs; have hvs : v ∉ s := fun h ↦ hvS (hs.1 h)
    refine mem_image.mpr ⟨insert v s, mem_incEdges_iff.mpr ⟨mem_constG4_edges.mpr
      ⟨by rw [card_insert_of_notMem hvs, hs.2], ?_⟩, mem_insert_self v s⟩, erase_insert hvs⟩
    rcases le_or_gt 4 v.1 with hv4 | hv4 <;>
      [refine Or.inr fun w hw ↦ ?_; refine Or.inl fun w hw ↦ ?_] <;>
      exact (mem_insert.mp hw).elim (fun h ↦ by omega) fun h ↦ by have := hsub w (hs.1 h); omega
  rw [card_powersetCard] at hle
  exact ((by decide : 3 = (3 : ℕ).choose 2) ▸ Nat.choose_le_choose 2 h3).trans hle

/-- For `n ≥ 8`, `constG4 n` (`K_4^3 ∪ K_{n-4}^3`) has minimum degree `3` (`Obs \ref{k4ob}`). -/
theorem constG4_minDegree_eq_three {n : ℕ} (hn : 8 ≤ n) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    (constG4 n).minDegree = 3 := by
  classical
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hdeg0 : (constG4 n).degree ⟨0, by omega⟩ ≤ 3 := by
    refine (degree_le_of_incEdges_erase_subset (A := {⟨1, by omega⟩, ⟨2, by omega⟩,
      ⟨3, by omega⟩}) fun s hs ↦ ?_).trans ((Nat.choose_le_choose 2
        ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two))).trans (by decide))
    rcases mem_image.mp hs with ⟨e, he, rfl⟩; rw [mem_incEdges_iff, mem_constG4_edges] at he
    rw [mem_powersetCard, card_erase_of_mem he.2, he.1.1]; refine ⟨fun v hv ↦ ?_, rfl⟩
    rw [mem_erase] at hv; rcases he.1.2 with hlt | hge
    · have := hlt v hv.2; have : v.1 ≠ 0 := fun h ↦ hv.1 (Fin.ext h); simp [Fin.ext_iff]; omega
    · have := hge ⟨0, by omega⟩ he.2; dsimp at this; omega
  refine le_antisymm ((minDegree_le_degree _ _).trans hdeg0)
    (le_minDegree_of_forall_le_degree fun v ↦ ?_)
  let F := (Finset.univ : Finset (Fin n)).filter fun w ↦ if v.1 < 4 then w.1 < 4 else 4 ≤ w.1
  refine constG4_degree_ge_of_subset (F.erase v) (fun w hw ↦ by
    have := (mem_filter.mp (erase_subset _ _ hw)).2
    split_ifs at this <;> [exact Or.inl ⟨‹_›, this⟩; exact Or.inr ⟨by omega, this⟩])
    (notMem_erase v _) ?_
  rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ v, by split_ifs <;> omega⟩)]
  by_cases hv : v.1 < 4
  · simp [hv, card_filter_lt_four (n := n) (by omega)]
  · rw [show (Finset.univ.filter fun w : Fin n ↦ if v.1 < 4 then w.1 < 4 else 4 ≤ w.1) =
      Finset.univ \ Finset.univ.filter (·.1 < 4) by ext; simp [hv],
      card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin,
      card_filter_lt_four (by omega)]; omega

/-- In `constG4 n`, no vertex `u` with `u.1 < 4` is covered by `linearPath 2` (`Obs \ref{k4ob}`). -/
theorem constG4_not_hasCoveringAt {n : ℕ} (u : Fin n) (hu : u.1 < 4) :
    ¬ HasCoveringAt (linearPath 2) (constG4 n) u := by
  intro hcov; rcases hasCoveringAt_iff.mp hcov with ⟨f, hfinj, hfhom, a, rfl⟩
  have he0 : {f 0, f 1, f 2} ∈ (constG4 n).edges := by
    simpa [image_insert, image_singleton] using
      hfhom {0, 1, 2} (mem_linearPath_edges_iff.mpr ⟨0, by decide⟩)
  have he1 : {f 2, f 3, f 4} ∈ (constG4 n).edges := by
    simpa [image_insert, image_singleton] using
      hfhom {2, 3, 4} (mem_linearPath_edges_iff.mpr ⟨1, by decide⟩)
  rcases (mem_constG4_edges.mp he0).2 with h0lt | h0ge <;>
    rcases (mem_constG4_edges.mp he1).2 with h1lt | h1ge
  · have hall : ∀ i : Fin 5, (f i).1 < 4 := fun i ↦ by
      fin_cases i <;> [apply h0lt; apply h0lt; apply h0lt; apply h1lt; apply h1lt] <;> simp
    simpa using Fintype.card_le_of_injective (fun i : Fin 5 ↦ (⟨(f i).1, hall i⟩ : Fin 4))
      fun i j hij ↦ hfinj (Fin.ext (by simpa [Fin.ext_iff] using hij))
  · have := h0lt (f 2) (by simp); have := h1ge (f 2) (by simp); omega
  · have := h0ge (f 2) (by simp); have := h1lt (f 2) (by simp); omega
  · have : 4 ≤ (f a).1 := by
      fin_cases a <;> [apply h0ge; apply h0ge; apply h0ge; apply h1ge; apply h1ge] <;> simp
    omega

/-- In `constG4 n`, no vertex `u` with `u.1 < 4` is covered by `starHypergraph 2`. -/
theorem constG4_not_hasCoveringAt_starTwo {n : ℕ} (u : Fin n) (hu : u.1 < 4) :
    ¬ HasCoveringAt (starHypergraph 2) (constG4 n) u := by
  rw [hasCoveringAt_starTwo_iff_linearPathTwo]; exact constG4_not_hasCoveringAt u hu

/-- For `n ≥ 4`, `constG5 n u v₀` has minimum codegree `1` (`Obs \ref{pp22}`). -/
theorem constG5_minCodegree_eq_one {n : ℕ} (hn : 4 ≤ n) (u v₀ : Fin n) :
    (constG5 n u v₀).minCodegree = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq (show 2 ≤ #(Finset.univ.erase v₀) by
      rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]; omega)
    have hv₀S : v₀ ∉ S := fun h ↦ notMem_erase v₀ _ (hSsub h)
    have hnb : (constG5 n u v₀).neighborhood S = {v₀} := by
      ext w; rw [mem_neighborhood_iff_insert (by omega) hScard, mem_constG5_edges, mem_singleton]
      exact ⟨fun ⟨_, _, h⟩ ↦ (mem_insert.mp h).elim Eq.symm (fun hm ↦ absurd hm hv₀S),
        fun hw ↦ by subst hw; exact ⟨hv₀S, by rw [card_insert_of_notMem hv₀S, hScard], by simp⟩⟩
    have hle := (constG5 n u v₀).minCodegree_le_codegree hScard
    rwa [← card_neighborhood_eq_codegree (by omega) hScard, hnb, card_singleton] at hle
  · rw [le_minCodegree_iff (by simp; omega)]; intro S hScard
    rw [← card_neighborhood_eq_codegree (by omega) hScard]; refine Finset.card_pos.mpr ?_
    obtain ⟨w, hw, hvw⟩ : ∃ w ∉ S, v₀ ∈ insert w S := if hv₀ : v₀ ∈ S then
      let ⟨w₀, hw₀⟩ := exists_mem_of_sdiff_nonempty (S := S) (by simp; omega)
      ⟨w₀, hw₀, mem_insert_of_mem hv₀⟩ else ⟨v₀, hv₀, mem_insert_self v₀ S⟩
    exact ⟨w, (mem_neighborhood_iff_insert (by omega) hScard).mpr
      ⟨hw, mem_constG5_edges.mpr ⟨by rw [card_insert_of_notMem hw, hScard], hvw⟩⟩⟩

/-- In `constG5 n u v₀`, `u` cannot be the center of an `S_2` (`Obs \ref{pp22}`). -/
theorem constG5_not_hasStarCenterCoveringAt {n : ℕ} {u v₀ : Fin n} (huv : u ≠ v₀) :
    ¬ HasStarCenterCoveringAt 2 (constG5 n u v₀) u := by
  intro h; rcases (hasStarCenterCoveringAt_def 2 (constG5 n u v₀) u).mp h with ⟨f, hf, hf0⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hv (i : Fin 2) : v₀ ∈ ({f 0, f ⟨2 * i.1 + 1, by omega⟩,
      f ⟨2 * i.1 + 2, by omega⟩} : Finset (Fin n)) := by
    have := isHom_iff.mp hfhom (starHypergraphEdge 2 i)
      (mem_starHypergraph_edges.mpr ⟨i, (starHypergraphEdge_def 2 i).symm⟩)
    rw [starHypergraphEdge_def, image_insert, image_insert, image_singleton,
      mem_constG5_edges] at this; exact this.2
  have hv0 := hv 0; have hv1 := hv 1; simp only [mem_insert, mem_singleton, hf0] at hv0 hv1
  rcases hv0 with rfl | h1 | h1 <;> rcases hv1 with h2 | h2 | h2 <;>
    (first | exact huv rfl | exact huv h2.symm |
      exact absurd (congrArg Fin.val (hfinj (h1.symm.trans h2))) (by dsimp; omega))

/-- For `n ≥ 5`, `constG6 n u a b` has minimum codegree `2` (`Obs \ref{S3center lower bound}`). -/
theorem constG6_minCodegree_eq_two {n : ℕ} (hn : 5 ≤ n) {u a b : Fin n}
    (hua : u ≠ a) (hub : u ≠ b) (hab : a ≠ b) : (constG6 n u a b).minCodegree = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · have := (card_insert_le u {a, b}).trans (by rw [card_pair hab])
    obtain ⟨v, hv⟩ := exists_mem_of_sdiff_nonempty (S := {u, a, b}) (by simp; omega)
    simp only [mem_insert, mem_singleton, not_or] at hv; have huv : u ≠ v := Ne.symm hv.1
    have hsub : (constG6 n u a b).neighborhood {u, v} ⊆ ({a, b} : Finset (Fin n)) := fun w hw ↦ by
      rw [mem_neighborhood_iff_insert (by omega) (card_pair huv), mem_constG6_edges] at hw
      simp only [mem_insert, mem_singleton] at hw ⊢; tauto
    have hle := (constG6 n u a b).minCodegree_le_codegree (card_pair huv)
    rw [← card_neighborhood_eq_codegree (by omega) (card_pair huv)] at hle
    exact hle.trans ((card_le_card hsub).trans card_le_two)
  · rw [le_minCodegree_iff (by simp; omega)]; intro S hScard
    rw [← card_neighborhood_eq_codegree (by omega) hScard]
    have hcov : ∀ T : Finset (Fin n), #T ≤ 3 → (∀ w ∉ T, insert w S ∈ (constG6 n u a b).edges) →
        2 ≤ #((constG6 n u a b).neighborhood S) := fun T hTc hT ↦ by
      have hle := card_le_card (show Finset.univ \ T ⊆ (constG6 n u a b).neighborhood S from
        fun w hw ↦ let h := hT w (mem_sdiff.mp hw).2
        (mem_neighborhood_iff_insert (by omega) hScard).mpr ⟨fun hm ↦ by
          rw [mem_constG6_edges, insert_eq_of_mem hm, hScard] at h; omega, h⟩)
      rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin] at hle; omega
    by_cases huS : u ∈ S
    · by_cases habS : a ∈ S ∨ b ∈ S
      · exact hcov S (by omega) fun w hwS ↦ mem_constG6_edges.mpr ⟨by rw [card_insert_of_notMem hwS,
          hScard], Or.inr (habS.imp mem_insert_of_mem mem_insert_of_mem)⟩
      · push Not at habS; refine card_pair hab ▸ card_le_card fun w hw ↦ ?_
        rcases (by simpa using hw : w = a ∨ w = b) with rfl | rfl <;> exact
          (mem_neighborhood_iff_insert (by omega) hScard).mpr ⟨by tauto, mem_constG6_edges.mpr
            ⟨by rw [card_insert_of_notMem (by tauto), hScard], by simp⟩⟩
    · exact hcov (insert u S) (by rw [card_insert_of_notMem huS, hScard]) fun w hw ↦ by
        simp only [mem_insert, not_or] at hw; exact mem_constG6_edges.mpr
          ⟨by rw [card_insert_of_notMem hw.2, hScard], Or.inl fun hm ↦ by
            rcases mem_insert.mp hm with rfl | h <;> tauto⟩

/-- In `constG6 n u a b`, `u` is not an `S_3` center (`Obs \ref{S3center lower bound}`). -/
theorem constG6_not_hasStarCenterCoveringAt {n : ℕ} {u a b : Fin n}
    (hua : u ≠ a) (hub : u ≠ b) : ¬ HasStarCenterCoveringAt 3 (constG6 n u a b) u := by
  intro h; rcases (hasStarCenterCoveringAt_def 3 (constG6 n u a b) u).mp h with ⟨f, hf, hf0⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let P (i : Fin 3) : Finset (Fin n) := {f ⟨2 * i.1 + 1, by omega⟩, f ⟨2 * i.1 + 2, by omega⟩}
  have hmem (i : Fin 3) : a ∈ P i ∨ b ∈ P i := by
    have he := isHom_iff.mp hfhom (starHypergraphEdge 3 i)
      (mem_starHypergraph_edges.mpr ⟨i, (starHypergraphEdge_def 3 i).symm⟩)
    rw [starHypergraphEdge_def, image_insert, image_insert, image_singleton, hf0,
      mem_constG6_edges] at he; rcases he.2 with hno | ha | hb
    · exact absurd (mem_insert_self u _) hno
    · exact (mem_insert.mp ha).elim (fun h ↦ absurd h.symm hua) Or.inl
    · exact (mem_insert.mp hb).elim (fun h ↦ absurd h.symm hub) Or.inr
  have hdisj : ∀ {i j : Fin 3}, i ≠ j → ∀ x ∈ P i, x ∉ P j := fun hij x hxi hxj ↦ by
    simp only [P, mem_insert, mem_singleton] at hxi hxj
    rcases hxi with rfl | rfl <;> rcases hxj with h | h <;>
      · have hval := congrArg Fin.val (hfinj h); dsimp at hval; omega
  rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1 <;> rcases hmem 2 with h2 | h2 <;>
    (first | exact hdisj (by decide) _ h0 h1 | exact hdisj (by decide) _ h0 h2 |
      exact hdisj (by decide) _ h1 h2)

end Constructions456

/-! ### 3. Linear 2-Path and 2-Star Covering (`Thm \ref{s22}`, `Thm \ref{s21}`, `Thm \ref{pp2}`) -/

section P2AndS2

private lemma exists_p2_of_two_edges_sharing_v3 {V : Type*} [Finite V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {u v₁ v₂ v₃ v₅ : V} (hnd : ([u, v₁, v₂, v₃, v₅] : List V).Nodup)
    (he₁ : {u, v₁, v₂} ∈ H.edges) (he₂ : {u, v₃, v₁} ∈ H.edges) (hco : 1 ≤ H.codegree {v₃, v₅}) :
    HasCoveringAt (linearPath 2) H u := by
  rcases nodup_five_iff.mp hnd with ⟨huv1, huv2, huv3, huv5, hv12, hv13, hv15, hv23, hv25, hv35⟩
  obtain ⟨z, hz3, hz5, hez⟩ := exists_coNeighbor hv35 hco; by_cases hzu : z = u
  · exact hasCoveringAt_linearPathTwo_of_edges he₁ (mem_triple_312 (hzu ▸ hez)) (by simp)
      (nodup_five_iff.mpr ⟨hv12, huv1.symm, hv13, hv15, huv2.symm, hv23, hv25, huv3, huv5, hv35⟩)
  by_cases hzv1 : z = v₁
  · exact hasCoveringAt_linearPathTwo_of_edges (mem_triple_12 he₁) (mem_triple_312 (hzv1 ▸ hez))
      (by simp)
      (nodup_five_iff.mpr ⟨huv2, huv1, huv3, huv5, hv12.symm, hv23, hv25, hv13, hv15, hv35⟩)
  by_cases hzv2 : z = v₂
  · exact hasCoveringAt_linearPathTwo_of_edges (mem_triple_12 he₂) (hzv2 ▸ hez) (by simp)
      (nodup_five_iff.mpr ⟨huv1, huv3, huv5, huv2, hv13, hv15, hv12, hv35, hv23.symm, hv25.symm⟩)
  exact hasCoveringAt_linearPathTwo_of_edges (mem_triple_12 he₂) hez (by simp) (nodup_five_iff.mpr
    ⟨huv1, huv3, huv5, Ne.symm hzu, hv13, hv15, Ne.symm hzv1, hv35, Ne.symm hz3, hz5.symm⟩)

/-- Every `3`-graph on `n ≥ 5` vertices with `δ₂(H) ≥ 1` has a `P_2`-covering (`Thm \ref{s22}`). -/
theorem hasCovering_linearPathTwo_of_one_le_minCodegree {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : 5 ≤ Fintype.card V) (hδ : 1 ≤ H.minCodegree) :
    HasCovering (linearPath 2) H := by
  rw [hasCovering_iff]; intro u
  obtain ⟨v₁, hv1u⟩ := exists_mem_of_sdiff_nonempty (S := {u}) (by simp; omega)
  have huv1 : u ≠ v₁ := fun h ↦ hv1u (by simp [h])
  obtain ⟨v₂, hv2u, hv21, he1⟩ :=
    exists_coNeighbor huv1 (hδ.trans (H.minCodegree_le_codegree (card_pair huv1)))
  have hc3 := (card_insert_le u {v₁, v₂}).trans (Nat.succ_le_succ card_le_two)
  obtain ⟨v₃, hv3⟩ := exists_mem_of_sdiff_nonempty (S := {u, v₁, v₂}) (by omega)
  simp only [mem_insert, mem_singleton, not_or] at hv3; have huv3 : u ≠ v₃ := Ne.symm hv3.1
  obtain ⟨x, hxu, hx3, he2⟩ :=
    exists_coNeighbor huv3 (hδ.trans (H.minCodegree_le_codegree (card_pair huv3)))
  let shareCase {p q : V} (hpq : {u, p, q} ∈ H.edges) (hup : {u, v₃, p} ∈ H.edges)
      (hnd4 : ([u, p, q, v₃] : List V).Nodup) : HasCoveringAt (linearPath 2) H u := by
    have hc4 := card_le_four u p q v₃
    obtain ⟨v₅, hv5⟩ := exists_mem_of_sdiff_nonempty (S := {u, p, q, v₃}) (by omega)
    simp only [mem_insert, mem_singleton, not_or] at hv5
    rcases nodup_four_iff.mp hnd4 with ⟨d12, d13, d14, d23, d24, d34⟩
    exact exists_p2_of_two_edges_sharing_v3 (nodup_five_iff.mpr ⟨d12, d13, d14, Ne.symm hv5.1,
      d23, d24, Ne.symm hv5.2.1, d34, Ne.symm hv5.2.2.1, Ne.symm hv5.2.2.2⟩) hpq hup
      (hδ.trans (H.minCodegree_le_codegree (card_pair (Ne.symm hv5.2.2.2))))
  exact if hxv1 : x = v₁ then shareCase he1 (hxv1 ▸ he2) (nodup_four_iff.mpr
      ⟨huv1, Ne.symm hv2u, huv3, Ne.symm hv21, Ne.symm hv3.2.1, Ne.symm hv3.2.2⟩)
    else if hxv2 : x = v₂ then shareCase (mem_triple_23 he1) (hxv2 ▸ he2) (nodup_four_iff.mpr
      ⟨Ne.symm hv2u, huv1, huv3, hv21, Ne.symm hv3.2.2, Ne.symm hv3.2.1⟩)
    else hasCoveringAt_linearPathTwo_of_edges he1 he2 (by simp) (nodup_five_iff.mpr
      ⟨Ne.symm hv21, huv1.symm, Ne.symm hv3.2.1, Ne.symm hxv1, hv2u,
        Ne.symm hv3.2.2, Ne.symm hxv2, huv3, Ne.symm hxu, Ne.symm hx3⟩)

/-- Exact codegree threshold `c_2(n, P_2) = 0` for `n ≥ 5` (`Thm \ref{s22}`). -/
theorem coveringCodegThreshold_linearPathTwo_eq_zero {n : ℕ} (hn : 5 ≤ n) :
    coveringCodegThreshold n (linearPath 2) = 0 :=
  Nat.eq_zero_of_le_zero (coveringCodegThreshold_le_of_forall fun _ hδ ↦
    hasCovering_linearPathTwo_of_one_le_minCodegree (by simpa using hn) hδ)

/-- Exact codegree threshold `c_2(n, S_2) = 0` for `n ≥ 5` (`Thm \ref{s22}`). -/
theorem coveringCodegThreshold_starTwo_eq_zero {n : ℕ} (hn : 5 ≤ n) :
    coveringCodegThreshold n (starHypergraph 2) = 0 :=
  Nat.eq_zero_of_le_zero (coveringCodegThreshold_le_of_forall fun _ hδ ↦ hasCovering_iff.mpr
    fun u ↦ hasCoveringAt_starTwo_iff_linearPathTwo.mpr (hasCovering_iff.mp
      (hasCovering_linearPathTwo_of_one_le_minCodegree (by simpa using hn) hδ) u))

/-- Every `3`-graph with `δ₁(H) ≥ 4` has a `P_2`-covering (`Thm \ref{s21}`). -/
theorem hasCovering_linearPathTwo_of_four_le_minDegree {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {H : UniformHypergraph 3 V} (hδ : 4 ≤ H.minDegree) :
    HasCovering (linearPath 2) H := by
  rw [hasCovering_iff]; intro u; by_contra hno; let Gu := linkGraph H u
  have hedge : 4 ≤ #Gu.edgeFinset :=
    (card_edgeFinset_linkGraph_eq_degree H u).symm ▸ hδ.trans (H.minDegree_le_degree u)
  have hno2 : ¬ Gu.HasMatchingOfSize 2 := fun hm2 ↦ hno (hasCoveringAt_starTwo_iff_linearPathTwo.mp
    (hasStarCenterCoveringAt_of_hasMatchingOfSize_linkGraph hm2).hasCoveringAt)
  have hex_deg2 : ∃ v₂ : {x : V // x ≠ u}, 2 ≤ Gu.degree v₂ := by
    by_contra hle1; push Not at hle1
    obtain ⟨M, hMsub, hMcard⟩ := exists_subset_card_eq (show 2 ≤ #Gu.edgeFinset by omega)
    have hme (e) (he : e ∈ M) := SimpleGraph.mem_edgeFinset.mp (hMsub he)
    refine hno2 (SimpleGraph.hasMatchingOfSize_iff.mpr ⟨M, ⟨hme, fun e₁ he₁ e₂ he₂ hne ↦
      Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩, hMcard⟩)
    have hc2 := card_le_card (insert_subset (SimpleGraph.mem_incidenceFinset.mpr ⟨hme _ he₁, hv₁⟩)
      (singleton_subset_iff.mpr (SimpleGraph.mem_incidenceFinset.mpr ⟨hme _ he₂, hv₂⟩)))
    rw [card_pair hne, SimpleGraph.card_incidenceFinset_eq_degree] at hc2; have := hle1 v; omega
  rcases hex_deg2 with ⟨v₂, hv2⟩; rw [← Gu.card_neighborFinset_eq_degree] at hv2
  obtain ⟨v₁, hv1_mem, v₃, hv3_mem, h13⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < #(Gu.neighborFinset v₂))
  rw [SimpleGraph.mem_neighborFinset, linkGraph_adj_iff] at hv1_mem hv3_mem
  have hv23 : v₂.1 ≠ v₃.1 := fun h ↦ hv3_mem.1 (Subtype.ext h)
  have he12 : {u, v₁.1, v₂.1} ∈ H.edges := mem_triple_23 hv1_mem.2
  have he23 : {u, v₂.1, v₃.1} ∈ H.edges := hv3_mem.2
  have hsub : (H.incEdges v₁.1).image (·.erase v₁.1) ⊆
      ({u, v₂.1, v₃.1} : Finset V).powersetCard 2 := fun s hs ↦ by
    rcases mem_image.mp hs with ⟨e, he, rfl⟩; rw [mem_incEdges_iff] at he
    have hecard : #(e.erase v₁.1) = 2 := by rw [card_erase_of_mem he.2, H.edge_card e he.1]
    rw [mem_powersetCard]; refine ⟨fun x hx ↦ ?_, hecard⟩
    by_contra hxnot; simp only [mem_insert, mem_singleton, not_or] at hxnot
    obtain ⟨y, hy⟩ := card_pos.mp
      (by rw [card_erase_of_mem hx, hecard]; decide : 0 < #((e.erase v₁.1).erase x))
    rw [mem_erase] at hy
    have hexy : {v₁.1, x, y} ∈ H.edges := by
      have hed := he.1; rw [← insert_erase he.2, ← eq_of_subset_of_card_le (insert_subset hx
        (singleton_subset_iff.mpr hy.2)) (by rw [hecard, card_pair hy.1.symm])] at hed; exact hed
    have hv12 : v₁.1 ≠ v₂.1 := fun h ↦ hv1_mem.1.symm (Subtype.ext h)
    have hv13 : v₁.1 ≠ v₃.1 := fun h ↦ h13 (Subtype.ext h)
    have hx1 : x ≠ v₁.1 := (mem_erase.mp hx).1
    exact hno <| if hyu : y = u then hasCoveringAt_linearPathTwo_of_edges
        (mem_triple_13 (hyu ▸ hexy)) he23 (by simp) (nodup_five_iff.mpr ⟨hx1, hxnot.1, hxnot.2.1,
          hxnot.2.2, v₁.2, hv12, hv13, v₂.2.symm, v₃.2.symm, hv23⟩)
      else if hy2 : y = v₂.1 then hasCoveringAt_linearPathTwo_of_edges
        (mem_triple_13 (hy2 ▸ hexy)) (mem_triple_12 he23) (by simp) (nodup_five_iff.mpr
          ⟨hx1, hxnot.2.1, hxnot.1, hxnot.2.2, hv12, v₁.2, hv13, v₂.2, hv23, v₃.2.symm⟩)
      else if hy3 : y = v₃.1 then hasCoveringAt_linearPathTwo_of_edges (hy3 ▸ hexy)
        (mem_triple_12 he12) (by simp) (nodup_five_iff.mpr ⟨hxnot.2.2, hx1, hxnot.1, hxnot.2.1,
          hv13.symm, v₃.2, hv23.symm, v₁.2, hv12, v₂.2.symm⟩)
      else hasCoveringAt_linearPathTwo_of_edges hexy (mem_triple_12 he12) (by simp)
        (nodup_five_iff.mpr ⟨hy.1.symm, hx1, hxnot.1, hxnot.2.1, (mem_erase.mp hy.2).1, hyu, hy2,
          v₁.2, hv12, v₂.2.symm⟩)
  have hle : H.degree v₁.1 ≤ 3 := (degree_le_of_incEdges_erase_subset hsub).trans
    ((Nat.choose_le_choose 2 ((card_insert_le _ _).trans (by rw [card_pair hv23]))).trans
      (by decide))
  have := hδ.trans (H.minDegree_le_degree v₁.1); omega

private lemma coveringDegThreshold_eq_three_of {F : UniformHypergraph 3 (Fin 5)} {n : ℕ}
    (hn : 8 ≤ n) (hub : ∀ {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (H : UniformHypergraph 3 V), 4 ≤ H.minDegree → HasCovering F H)
    (hlb : ¬ HasCoveringAt F (constG4 n) ⟨0, by omega⟩) : coveringDegThreshold n F = 3 := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  refine le_antisymm (coveringDegThreshold_le_of_forall (by omega) hub) ?_
  calc 3 = (constG4 n).minDegree := (constG4_minDegree_eq_three hn).symm
    _ ≤ coveringDegThreshold n F := minDegree_le_coveringDegThreshold
      (Fintype.card_fin n) fun h ↦ hlb ((hasCovering_iff.mp h) ⟨0, by omega⟩)

/-- Exact degree threshold `c_1(n, P_2) = 3` for `n ≥ 8` (`Thm \ref{s21}`). -/
theorem coveringDegThreshold_linearPathTwo_eq_three {n : ℕ} (hn : 8 ≤ n) :
    coveringDegThreshold n (linearPath 2) = 3 :=
  coveringDegThreshold_eq_three_of hn (fun _ ↦ hasCovering_linearPathTwo_of_four_le_minDegree)
    (constG4_not_hasCoveringAt ⟨0, by omega⟩ (by dsimp; omega))

/-- Exact degree threshold `c_1(n, S_2) = 3` for `n ≥ 8` (`Thm \ref{s21}`). -/
theorem coveringDegThreshold_starTwo_eq_three {n : ℕ} (hn : 8 ≤ n) :
    coveringDegThreshold n (starHypergraph 2) = 3 :=
  coveringDegThreshold_eq_three_of hn (fun _ hδ ↦ hasCovering_iff.mpr fun u ↦
    hasCoveringAt_starTwo_iff_linearPathTwo.mpr
      (hasCovering_iff.mp (hasCovering_linearPathTwo_of_four_le_minDegree hδ) u))
    (constG4_not_hasCoveringAt_starTwo ⟨0, by omega⟩ (by dsimp; omega))

/-- Every `3`-graph on `n ≥ 5` vertices with `δ₂(H) ≥ 2` covers every vertex as the center of
an `S_2` (`Thm \ref{pp2}`). -/
theorem hasStarCenterCoveringAt_two_of_minCodegree_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : 5 ≤ Fintype.card V) (hδ : 2 ≤ H.minCodegree) (u : V) :
    HasStarCenterCoveringAt 2 H u := by
  have hcard_u : 4 ≤ Fintype.card {x : V // x ≠ u} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  obtain ⟨a, b, c, d, hnd, hab, hcd⟩ :=
    exists_two_disjoint_edges_of_four_le_card_of_two_le_minDegree hcard_u
      (hδ.trans (minCodegree_le_minDegree_linkGraph H u (by omega)))
  exact hasStarCenterCoveringAt_of_hasMatchingOfSize_linkGraph
    (hasMatchingOfSize_two_of_edges hab hcd hnd)

end P2AndS2

/-! ### 4. Graphs Without a 3-Matching (`Thm \ref{sgBt}`) and `B_t` / `B_t^-` Non-Vacuity -/

section BookGraphAndSgBt

private lemma not_hasMatchingOfSize_three_of_vertexCover_two {V : Type*}
    {G : SimpleGraph V} (u v : V) (hcov : ∀ a b : V, G.Adj a b → a = u ∨ a = v ∨ b = u ∨ b = v) :
    ¬ G.HasMatchingOfSize 3 := fun hm ↦ by
  classical
  rcases SimpleGraph.hasMatchingOfSize_iff.mp hm with ⟨M, hM, hcard⟩
  have hin : ∀ e ∈ M, u ∈ e ∨ v ∈ e := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    rcases hcov a b (hM.1 he) with rfl | rfl | rfl | rfl <;> simp
  have hle := Fintype.card_le_of_injective (fun e : M ↦ decide (u ∈ e.1)) fun e₁ e₂ hp ↦
    Subtype.ext <| if hu₁ : u ∈ e₁.1 then
      hM.eq_of_mem e₁.2 e₂.2 hu₁ (by simpa [hu₁] using hp.symm)
    else hM.eq_of_mem e₁.2 e₂.2 ((hin e₁.1 e₁.2).resolve_left hu₁)
      ((hin e₂.1 e₂.2).resolve_left fun h ↦ hu₁ (by simpa [h] using hp))
  simp [hcard] at hle

private lemma bipartite_minDegree_two {t : ℕ} (ht : 2 ≤ t) (G : SimpleGraph (Fin 2 ⊕ Fin t))
    [DecidableRel G.Adj] (hadj_cross : ∀ i : Fin 2, ∀ j : Fin t, G.Adj (.inl i) (.inr j))
    (hnadj_inr : ∀ j₁ j₂ : Fin t, ¬ G.Adj (.inr j₁) (.inr j₂)) : G.minDegree = 2 := by
  refine le_antisymm ?_ (SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun x ↦ ?_)
  · have hle := G.minDegree_le_degree (.inr ⟨0, by omega⟩)
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact hle.trans ((card_le_card (t := ({.inl 0, .inl 1} : Finset _)) fun y hy ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hy; cases y with
      | inl j => fin_cases j <;> simp | inr j => exact (hnadj_inr _ _ hy).elim).trans card_le_two)
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Fintype.card_coe]; cases x with
    | inl i =>
      simpa using Fintype.card_le_of_injective (fun k : Fin 2 ↦ (⟨.inr ⟨k.1, by omega⟩,
        by simpa using hadj_cross i _⟩ : G.neighborFinset (.inl i)))
        fun _ _ h ↦ Fin.ext (by simpa using h)
    | inr j =>
      simpa using Fintype.card_le_of_injective (fun k : Fin 2 ↦ (⟨.inl k,
        by simpa using (hadj_cross k j).symm⟩ : G.neighborFinset (.inr j)))
        fun _ _ h ↦ by simpa using h

/-- Every `bookGraph t` (`t ≥ 2`) has minimum degree `2` (`Thm \ref{sgBt}` non-vacuity). -/
theorem bookGraph_minDegree_eq {t : ℕ} (ht : 2 ≤ t) : (SimpleGraph.bookGraph t).minDegree = 2 :=
  bipartite_minDegree_two ht (SimpleGraph.bookGraph t)
    SimpleGraph.bookGraph_adj_inl_inr (fun _ _ h ↦ by simp at h)

/-- No `bookGraph t` has a `3`-matching (joint non-vacuity for `Thm \ref{sgBt}`). -/
theorem bookGraph_not_hasMatchingOfSize_three (t : ℕ) :
    ¬ (SimpleGraph.bookGraph t).HasMatchingOfSize 3 := by
  refine not_hasMatchingOfSize_three_of_vertexCover_two (.inl 0) (.inl 1) fun a b hab ↦ ?_
  cases a with | inl i => fin_cases i <;> simp | inr _ =>
    cases b with | inl j => fin_cases j <;> simp | inr _ => exact absurd hab (by simp)

/-- Every `bookGraphMinus t` (`t ≥ 2`) has minimum degree `2`. -/
theorem bookGraphMinus_minDegree_eq {t : ℕ} (ht : 2 ≤ t) : (bookGraphMinus t).minDegree = 2 :=
  bipartite_minDegree_two ht (bookGraphMinus t)
    bookGraphMinus_adj_inl_inr (fun _ _ h ↦ by simp at h)

/-- No `bookGraphMinus t` has a `3`-matching. -/
theorem bookGraphMinus_not_hasMatchingOfSize_three (t : ℕ) :
    ¬ (bookGraphMinus t).HasMatchingOfSize 3 := fun hm ↦
  bookGraph_not_hasMatchingOfSize_three t
    ((bookGraphMinus_def t ▸ hm).mono_graph (SimpleGraph.deleteEdges_le _))

private lemma closed_subset_minDegree_and_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hδ : d ≤ G.minDegree) {A : Finset V}
    (hAne : A.Nonempty) (hclosed : ∀ x ∈ A, ∀ y : V, G.Adj x y → y ∈ A) :
    d ≤ (G.induce (A : Set V)).minDegree ∧ d + 1 ≤ #A ∧ ∃ b₁ ∈ A, ∃ b₂ ∈ A, G.Adj b₁ b₂ := by
  classical
  have hmin : d ≤ (G.induce (A : Set V)).minDegree :=
    let _ : Nonempty (A : Set V) := ⟨⟨hAne.choose, hAne.choose_spec⟩⟩
    SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun x ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Fintype.card_coe]
      have hle := Fintype.card_le_of_injective (fun y : G.neighborFinset x.1 ↦
        let hy := (SimpleGraph.mem_neighborFinset G x.1 y.1).mp y.2
        (⟨⟨y.1, hclosed x.1 x.2 y.1 hy⟩, (SimpleGraph.mem_neighborFinset _ x _).mpr hy⟩ :
          (G.induce (A : Set V)).neighborFinset x))
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val ∘ Subtype.val) h)
      rw [Fintype.card_coe] at hle; have := le_card_neighborFinset hδ x.1; omega
  obtain ⟨x₀, hx₀⟩ := hAne; have hdx₀ := le_card_neighborFinset hδ x₀
  have hc := card_le_card (show insert x₀ (G.neighborFinset x₀) ⊆ A from fun y hy ↦
    (mem_insert.mp hy).elim (· ▸ hx₀) fun h ↦ hclosed x₀ hx₀ y (by simpa using h))
  rw [card_insert_of_notMem (by simp)] at hc
  obtain ⟨y₀, hy₀⟩ := card_pos.mp (by omega : 0 < #(G.neighborFinset x₀))
  exact ⟨hmin, by omega, x₀, hx₀, y₀, hclosed x₀ hx₀ y₀ (by simpa using hy₀), by simpa using hy₀⟩

private lemma connected_of_no_three_matching {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree)
    (hcard_or_δ : 7 ≤ Fintype.card V ∨ 3 ≤ G.minDegree) (hno : ¬ G.HasMatchingOfSize 3) :
    G.Connected := by
  classical
  have : Nonempty V :=
    (SimpleGraph.nontrivial_of_one_le_minDegree (G := G) (by omega)).to_nonempty
  by_contra hnc; obtain ⟨u, v, huv⟩ : ∃ u v : V, ¬ G.Reachable u v := by
    by_contra hall; push Not at hall; exact hnc ⟨hall⟩
  let S := Finset.univ.filter (G.Reachable u); let T := Finset.univ \ S
  have hScl : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := fun _ hx _ hxy ↦
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hxy.reachable⟩
  have hTcl : ∀ x ∈ T, ∀ y, G.Adj x y → y ∈ T := fun _ hx _ hxy ↦ mem_sdiff.mpr ⟨mem_univ _,
    fun hy ↦ (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.trans
      hxy.symm.reachable⟩)⟩
  let lift {A B : Finset V} (hAB : Disjoint A B) (hAc : 4 ≤ #A)
      (hAm : 2 ≤ (G.induce (A : Set V)).minDegree) (hBe : ∃ b₁ ∈ B, ∃ b₂ ∈ B, G.Adj b₁ b₂) :
      G.HasMatchingOfSize 3 := by
    rcases hBe with ⟨b₁, hb₁, b₂, hb₂, hbadj⟩; obtain ⟨x₁, x₂, x₃, x₄, hnd4, hx12, hx34⟩ :=
      exists_two_disjoint_edges_of_four_le_card_of_two_le_minDegree (by simpa using hAc) hAm
    rcases nodup_four_iff.mp (hnd4.map Subtype.val_injective) with ⟨d12, d13, d14, d23, d24, d34⟩
    have hna (a : V) (ha : a ∈ A) : a ≠ b₁ ∧ a ≠ b₂ :=
      ⟨fun h ↦ disjoint_left.mp hAB ha (h ▸ hb₁), fun h ↦ disjoint_left.mp hAB ha (h ▸ hb₂)⟩
    exact hasMatchingOfSize_three_of_edges hx12 hx34 hbadj (nodup_six_iff.mpr ⟨d12, d13, d14,
      (hna _ x₁.2).1, (hna _ x₁.2).2, d23, d24, (hna _ x₂.2).1, (hna _ x₂.2).2, d34,
      (hna _ x₃.2).1, (hna _ x₃.2).2, (hna _ x₄.2).1, (hna _ x₄.2).2, hbadj.ne⟩)
  obtain ⟨hSmin, _, hSedge⟩ := closed_subset_minDegree_and_edge (by omega) hδ
    ⟨u, mem_filter.mpr ⟨mem_univ u, SimpleGraph.Reachable.refl u⟩⟩ hScl
  obtain ⟨hTmin, _, hTedge⟩ := closed_subset_minDegree_and_edge (by omega) hδ
    ⟨v, mem_sdiff.mpr ⟨mem_univ v, fun hvS ↦ huv (mem_filter.mp hvS).2⟩⟩ hTcl
  rcases hcard_or_δ with hcard | hδ3
  · by_cases hS4 : 4 ≤ #S
    · exact hno (lift disjoint_sdiff_self_right hS4 hSmin hTedge)
    · have hTc : #T = Fintype.card V - #S := by rw [card_sdiff_of_subset (subset_univ S), card_univ]
      exact hno (lift disjoint_sdiff_self_right.symm (by change 4 ≤ #T; omega) hTmin hSedge)
  · obtain ⟨_, hS4, _⟩ := closed_subset_minDegree_and_edge (by omega) hδ3
      ⟨u, mem_filter.mpr ⟨mem_univ u, SimpleGraph.Reachable.refl u⟩⟩ hScl
    exact hno (lift disjoint_sdiff_self_right hS4 hSmin hTedge)

private lemma hasCycleOfLength_path {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 3 ≤ m) (hc : G.HasCycleOfLength m) :
    ∃ u v : V, ∃ q : G.Walk v u, q.IsPath ∧ q.length = m - 1 ∧
      G.Adj (q.getVert (m - 1)) (q.getVert 0) := by
  rcases hc with ⟨u, p, hp, hlen⟩; cases p with
  | nil => simp at hlen; omega
  | @cons _ v _ hadj q =>
    have hqlen : q.length = m - 1 := by simp only [SimpleGraph.Walk.length_cons] at hlen; omega
    refine ⟨u, v, q, ((SimpleGraph.Walk.cons_isCycle_iff q hadj).mp hp).1, hqlen, ?_⟩
    rw [show q.getVert (m - 1) = u by simpa [hqlen] using q.getVert_length, q.getVert_zero]
    exact hadj

private lemma not_hasCycleOfLength_ge_five_of_no_three_matching {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 6 ≤ Fintype.card V)
    (hno : ¬ G.HasMatchingOfSize 3) {m : ℕ} (hm : 5 ≤ m) (hc : G.HasCycleOfLength m) : False := by
  classical
  obtain ⟨_, _, q, hq, hql, e_last⟩ := hasCycleOfLength_path (by omega) hc
  by_cases hm6 : 6 ≤ m
  · exact hno (hasMatchingOfSize_three_of_edges (q.adj_getVert_succ (i := 0) (by omega))
      (q.adj_getVert_succ (i := 2) (by omega)) (q.adj_getVert_succ (i := 4) (by omega))
      (walk_isPath_getVert_nodup hq (by decide : ([0, 1, 2, 3, 4, 5] : List ℕ).Nodup)
        fun k hk ↦ by simp at hk; omega))
  · let a₀ := q.getVert 0; let a₁ := q.getVert 1; let a₂ := q.getVert 2; let a₃ := q.getVert 3
    let a₄ := q.getVert 4; have h5le := card_le_five a₀ a₁ a₂ a₃ a₄
    obtain ⟨x, hx, w, hw, hxw⟩ :=
      exists_adj_of_connected_of_card_lt hconn {a₀, a₁, a₂, a₃, a₄} (by simp) (by omega)
    have hnd5 : ([a₀, a₁, a₂, a₃, a₄] : List V).Nodup := walk_isPath_getVert_nodup hq
      (by decide : ([0, 1, 2, 3, 4] : List ℕ).Nodup) fun k hk ↦ by simp at hk; omega
    have e01 : G.Adj a₀ a₁ := q.adj_getVert_succ (i := 0) (by omega)
    have e12 : G.Adj a₁ a₂ := q.adj_getVert_succ (i := 1) (by omega)
    have e23 : G.Adj a₂ a₃ := q.adj_getVert_succ (i := 2) (by omega)
    have e34 : G.Adj a₃ a₄ := q.adj_getVert_succ (i := 3) (by omega)
    have e40 : G.Adj a₄ a₀ := by simpa [a₄, a₀, show m - 1 = 4 by omega] using e_last
    let m {b c d e : V} (h2 : G.Adj b c) (h3 : G.Adj d e) (hs : _ := by simp [insert_subset_iff]) :=
      hno (hasMatchingOfSize_three_of_five_set hnd5 hw hxw h2 h3 hs)
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [m e12 e34, m e23 e40, m e34 e01, m e40 e12, m e01 e23]

private lemma no_three_matching_triangle_ext {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 6 ≤ Fintype.card V)
    (hδ : 2 ≤ G.minDegree) (hno : ¬ G.HasMatchingOfSize 3) (hno4 : ¬ G.HasCycleOfLength 4)
    (hno5 : ¬ G.HasCycleOfLength 5) {v₁ v₂ v₃ v₄ : V} (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h31 : G.Adj v₃ v₁) (h14 : G.Adj v₁ v₄) (hv4 : v₄ ≠ v₁ ∧ v₄ ≠ v₂ ∧ v₄ ≠ v₃)
    (hnd3 : v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃) : False := by
  classical
  rcases hnd3 with ⟨hv12, hv13, hv23⟩
  have hv42 : ¬ G.Adj v₄ v₂ := fun h ↦ hno4 (hasCycleOfLength_four_of_verts h14 h h23 h31
    (nodup_four_iff.mpr ⟨hv4.1.symm, hv12, hv13, hv4.2.1, hv4.2.2, hv23⟩))
  have hv43 : ¬ G.Adj v₄ v₃ := fun h ↦ hno4 (hasCycleOfLength_four_of_verts h14 h h23.symm h12.symm
    (nodup_four_iff.mpr ⟨hv4.1.symm, hv13, hv12, hv4.2.2, hv4.2.1, hv23.symm⟩))
  have hex_ne {x y : V} (hxy : G.Adj x y) : ∃ z, z ≠ y ∧ G.Adj x z := by
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < #((G.neighborFinset x).erase y) by
      rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x y).mpr hxy)]
      have := le_card_neighborFinset hδ x; omega)
    rw [mem_erase, SimpleGraph.mem_neighborFinset] at hz; exact ⟨z, hz⟩
  obtain ⟨v₅, hv51, hv45⟩ := hex_ne h14.symm
  have hnd5 : ([v₁, v₂, v₃, v₄, v₅] : List V).Nodup := nodup_five_iff.mpr ⟨hv12, hv13,
    hv4.1.symm, hv51.symm, hv23, hv4.2.1.symm, fun h ↦ hv42 (h ▸ hv45), hv4.2.2.symm,
    fun h ↦ hv43 (h ▸ hv45), hv45.ne⟩
  obtain ⟨w, hw4, hw5⟩ := hex_ne hv45.symm
  rcases nodup_five_iff.mp hnd5 with ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩
  exact if hw2 : w = v₂ then hno5 (hasCycleOfLength_five_of_verts h14 hv45 (hw2 ▸ hw5) h23 h31
    (nodup_five_iff.mpr ⟨d14, d15, d12, d13, d45, d24.symm, d34.symm, d25.symm, d35.symm, d23⟩))
  else if hw3 : w = v₃ then hno5 (hasCycleOfLength_five_of_verts h14 hv45 (hw3 ▸ hw5) h23.symm
    h12.symm (nodup_five_iff.mpr
      ⟨d14, d15, d13, d12, d45, d34.symm, d24.symm, d35.symm, d25.symm, d23.symm⟩))
  else if hw1 : w = v₁ then by
    have h5 := card_le_five v₁ v₂ v₃ v₄ v₅; obtain ⟨x, hx, v₆, hv6, hxv6⟩ :=
      exists_adj_of_connected_of_card_lt hconn {v₁, v₂, v₃, v₄, v₅} (by simp) (by omega)
    let m {b c d e : V} (h2 : G.Adj b c) (h3 : G.Adj d e) (hs : _ := by simp [insert_subset_iff]) :=
      hno (hasMatchingOfSize_three_of_five_set hnd5 hv6 hxv6 h2 h3 hs)
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [m h23 hv45, m h31 hv45, m h12 hv45, m h23 (hw1 ▸ hw5), m h23 h14]
  else hno (hasMatchingOfSize_three_of_five_set hnd5
    (by simp [hw1, hw2, hw3, hw4, hw5.ne.symm]) hw5 h23 h14)

private lemma exists_c4_with_outside_adj_of_circumference_eq_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 6 ≤ Fintype.card V)
    (hcirc : G.circumference = 4) : ∃ v₁ v₂ v₃ v₄ v₅ : V, ([v₁, v₂, v₃, v₄, v₅] : List V).Nodup ∧
      G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧ G.Adj v₄ v₁ ∧ G.Adj v₁ v₅ := by
  classical
  obtain ⟨_, _, q, hq, hqlen, e30⟩ := hasCycleOfLength_path (by omega)
    (hcirc ▸ SimpleGraph.hasCycleOfLength_circumference (fun ha ↦ by
      have := SimpleGraph.circumference_eq_zero_of_isAcyclic ha; omega))
  let c₀ := q.getVert 0; let c₁ := q.getVert 1; let c₂ := q.getVert 2; let c₃ := q.getVert 3
  have e01 : G.Adj c₀ c₁ := q.adj_getVert_succ (i := 0) (by omega)
  have e12 : G.Adj c₁ c₂ := q.adj_getVert_succ (i := 1) (by omega)
  have e23 : G.Adj c₂ c₃ := q.adj_getVert_succ (i := 2) (by omega)
  have h4le := card_le_four c₀ c₁ c₂ c₃; obtain ⟨x, hx, v₅, hv5, hxv5⟩ :=
    exists_adj_of_connected_of_card_lt hconn {c₀, c₁, c₂, c₃} (by simp) (by omega)
  have hnd4 := walk_isPath_getVert_nodup hq (by decide : ([0, 1, 2, 3] : List ℕ).Nodup)
    fun k hk ↦ by simp at hk; omega
  simp only [mem_insert, mem_singleton, not_or] at hx hv5
  have hrot {a b c d : V} (h : ([a, b, c, d] : List V).Nodup) : ([b, c, d, a] : List V).Nodup :=
    (List.perm_append_singleton _ _).nodup_iff.mpr h
  let rot {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
      (hda : G.Adj d a) (hav : G.Adj a v₅) (hnd : ([a, b, c, d] : List V).Nodup)
      (hna : v₅ ≠ a ∧ v₅ ≠ b ∧ v₅ ≠ c ∧ v₅ ≠ d := by tauto) :
      ∃ v₁ v₂ v₃ v₄ v₅ : V, ([v₁, v₂, v₃, v₄, v₅] : List V).Nodup ∧
        G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧ G.Adj v₄ v₁ ∧ G.Adj v₁ v₅ :=
    ⟨a, b, c, d, v₅, ((List.perm_append_singleton v₅ [a, b, c, d]).nodup_iff).mpr
      (List.nodup_cons.mpr ⟨by simp [hna], hnd⟩), hab, hbc, hcd, hda, hav⟩
  rcases hx with rfl | rfl | rfl | rfl
  exacts [rot e01 e12 e23 e30 hxv5 hnd4, rot e12 e23 e30 e01 hxv5 (hrot hnd4),
    rot e23 e30 e01 e12 hxv5 (hrot (hrot hnd4)), rot e30 e01 e12 e23 hxv5 (hrot (hrot (hrot hnd4)))]

/-- Every `n`-vertex simple graph (`n ≥ 7`) with `δ(G) ≥ 2` and no `3`-matching is isomorphic to
either the book graph `bookGraph (n - 2)` or `bookGraphMinus (n - 2)` (`Thm \ref{sgBt}`). -/
theorem bookGraph_or_bookGraphMinus_of_no_three_matching {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 7 ≤ Fintype.card V)
    (hno : ¬ G.HasMatchingOfSize 3) (hδ : 2 ≤ G.minDegree) :
    Nonempty (G ≃g SimpleGraph.bookGraph (Fintype.card V - 2)) ∨
    Nonempty (G ≃g bookGraphMinus (Fintype.card V - 2)) := by
  classical
  have hconn := connected_of_no_three_matching hδ (Or.inl hcard) hno
  have hcirc_ge3 : 3 ≤ G.circumference :=
    (SimpleGraph.minDegree_add_one_le_circumference G hδ).trans' (by omega)
  have hna : ¬ G.IsAcyclic := fun ha ↦ by
    have := SimpleGraph.circumference_eq_zero_of_isAcyclic ha; omega
  have hno5 := not_hasCycleOfLength_ge_five_of_no_three_matching hconn (by omega) hno (m := 5)
    (by omega)
  have hcirc_le4 : G.circumference ≤ 4 := Classical.byContradiction fun h5 ↦
    not_hasCycleOfLength_ge_five_of_no_three_matching hconn (by omega) hno
      (Nat.lt_of_not_le h5) (SimpleGraph.hasCycleOfLength_circumference hna)
  have hcirc4 : G.circumference = 4 := by
    by_contra hne4
    have hno4 : ¬ G.HasCycleOfLength 4 := fun hc4 ↦ by have := hc4.le_circumference; omega
    obtain ⟨_, _, q, hq, hqlen, e20⟩ := hasCycleOfLength_path (by omega)
      ((show G.circumference = 3 by omega) ▸ SimpleGraph.hasCycleOfLength_circumference hna)
    let a₀ := q.getVert 0; let a₁ := q.getVert 1; let a₂ := q.getVert 2
    have e01 : G.Adj a₀ a₁ := q.adj_getVert_succ (i := 0) (by omega)
    have e12 : G.Adj a₁ a₂ := q.adj_getVert_succ (i := 1) (by omega)
    have h3le := (card_insert_le a₀ {a₁, a₂}).trans (Nat.succ_le_succ card_le_two)
    obtain ⟨x, hx, v₄, hv4, hxv4⟩ :=
      exists_adj_of_connected_of_card_lt hconn {a₀, a₁, a₂} (by simp) (by omega)
    have hnd3 : ([a₀, a₁, a₂] : List V).Nodup := walk_isPath_getVert_nodup hq
      (by decide : ([0, 1, 2] : List ℕ).Nodup) fun k hk ↦ by simp at hk; omega
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd3
    simp only [mem_insert, mem_singleton, not_or] at hv4 hx
    let go {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) (hav : G.Adj a v₄)
        (h4 : v₄ ≠ a ∧ v₄ ≠ b ∧ v₄ ≠ c := by tauto) (h3 : a ≠ b ∧ a ≠ c ∧ b ≠ c := by tauto) :=
      no_three_matching_triangle_ext hconn (by omega) hδ hno hno4 hno5 hab hbc hca hav h4 h3
    rcases hx with rfl | rfl | rfl
    exacts [go e01 e12 e20 hxv4, go e12 e20 e01 hxv4, go e20 e01 e12 hxv4]
  obtain ⟨v₁, v₂, v₃, v₄, v₅, hnd5, h12, h23, h34, h41, h15⟩ :=
    exists_c4_with_outside_adj_of_circumference_eq_four hconn (by omega) hcirc4
  rcases nodup_five_iff.mp hnd5 with ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩
  have hv5_out : ∀ y ∉ ({v₁, v₂, v₃, v₄} : Finset V), ¬ G.Adj v₅ y := fun y hy h5y ↦ hno
    (hasMatchingOfSize_three_of_five_set hnd5 (by simpa [h5y.ne.symm] using hy) h5y h12 h34)
  have hv52 : ¬ G.Adj v₅ v₂ := fun h ↦ hno5 (hasCycleOfLength_five_of_verts h15 h h23 h34 h41
    (nodup_five_iff.mpr ⟨d15, d12, d13, d14, d25.symm, d35.symm, d45.symm, d23, d24, d34⟩))
  have hv54 : ¬ G.Adj v₅ v₄ := fun h ↦
    hno5 (hasCycleOfLength_five_of_verts h12 h23 h34 h.symm h15.symm hnd5)
  have hv5_nb : ∀ y : V, G.Adj v₅ y → y ∈ ({v₁, v₃} : Finset V) := fun y h5y ↦
    Classical.byContradiction fun hy ↦ if hy2 : y = v₂ then hv52 (hy2 ▸ h5y) else
    if hy4 : y = v₄ then hv54 (hy4 ▸ h5y) else hv5_out y (by simpa [hy2, hy4] using hy) h5y
  have hv53 : G.Adj v₅ v₃ := (SimpleGraph.mem_neighborFinset G v₅ v₃).mp <|
    (eq_of_subset_of_card_le (fun y hy ↦ hv5_nb y ((SimpleGraph.mem_neighborFinset ..).mp hy))
      (by rw [card_pair d13]; exact le_card_neighborFinset hδ v₅)) ▸ by simp
  have hv24 : ¬ G.Adj v₂ v₄ := fun h ↦ hno5 (hasCycleOfLength_five_of_verts h12 h h34.symm
    hv53.symm h15.symm (nodup_five_iff.mpr ⟨d12, d14, d13, d15, d24, d23, d25, d34.symm, d45, d35⟩))
  have hsub24 : ∀ z ∈ ({v₂, v₄} : Finset V), ∀ y : V, G.Adj z y → y ∈ ({v₁, v₃} : Finset V) :=
    fun z hz y hzy ↦ Classical.byContradiction fun hy ↦ by
      rcases (by simpa using hz : z = v₂ ∨ z = v₄) with rfl | rfl
      · exact if hy4 : y = v₄ then hv24 (hy4 ▸ hzy)
        else if hy5 : y = v₅ then hv52 (hy5 ▸ hzy.symm)
        else hno (hasMatchingOfSize_three_of_five_set hnd5
          (by simpa [hzy.ne.symm, hy4, hy5] using hy) hzy h41.symm hv53.symm)
      · exact if hy2 : y = v₂ then hv24 (hy2 ▸ hzy.symm)
        else if hy5 : y = v₅ then hv54 (hy5 ▸ hzy.symm)
        else hno (hasMatchingOfSize_three_of_five_set hnd5
          (by simpa [hy2, hzy.ne.symm, hy5] using hy) hzy h12 hv53.symm)
  have hnb_out : ∀ x ∉ ({v₁, v₃} : Finset V), ∀ y : V, G.Adj x y →
      y ∈ ({v₁, v₃} : Finset V) := fun x hx y hxy ↦ Classical.byContradiction fun hy ↦
    if hx24 : x ∈ ({v₂, v₄} : Finset V) then hy (hsub24 x hx24 y hxy)
    else if hx5 : x = v₅ then hy (hv5_nb y (hx5 ▸ hxy))
    else if hy24 : y ∈ ({v₂, v₄} : Finset V) then hx (hsub24 y hy24 x hxy.symm)
    else if hy5 : y = v₅ then hx (hv5_nb x (hy5 ▸ hxy.symm))
    else by
      simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hx hy hx24 hy24
      exact hno (hasMatchingOfSize_three_of_edges hxy h12 h34 (nodup_six_iff.mpr ⟨hxy.ne, hx.1,
        hx24.1, hx.2, hx24.2, hy.1, hy24.1, hy.2, hy24.2, d12, d13, d14, d23, d24, d34⟩))
  have hadj_spine : ∀ x ∉ ({v₁, v₃} : Finset V), G.Adj v₁ x ∧ G.Adj v₃ x := fun x hx ↦ by
    have heq : G.neighborFinset x = ({v₁, v₃} : Finset V) := Finset.eq_of_subset_of_card_le
      (fun y hy ↦ hnb_out x hx y ((SimpleGraph.mem_neighborFinset G x y).mp hy))
      (by rw [card_pair d13]; exact le_card_neighborFinset hδ x)
    exact ⟨((SimpleGraph.mem_neighborFinset G x v₁).mp (heq ▸ by simp)).symm,
      ((SimpleGraph.mem_neighborFinset G x v₃).mp (heq ▸ by simp)).symm⟩
  let σ : ↥((Finset.univ.erase v₁).erase v₃) ≃ Fin (Fintype.card V - 2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_erase_of_mem
      (mem_erase.mpr ⟨d13.symm, mem_univ v₃⟩), card_erase_of_mem (mem_univ v₁), card_univ]; omega)
  let ψ : Fin 2 ⊕ Fin (Fintype.card V - 2) ≃ V :=
    ⟨fun | .inl 0 => v₁ | .inl 1 => v₃ | .inr j => (σ.symm j).1,
     fun x ↦ if h1 : x = v₁ then .inl 0 else if h3 : x = v₃ then .inl 1
       else .inr (σ ⟨x, mem_erase.mpr ⟨h3, mem_erase.mpr ⟨h1, mem_univ x⟩⟩⟩),
     fun | .inl i => by fin_cases i <;> simp [d13.symm]
         | .inr j => by have hj := (σ.symm j).2; simp [(mem_erase.mp (mem_erase.mp hj).2).1,
             (mem_erase.mp hj).1],
     fun x ↦ by dsimp only; split_ifs <;> simp [*]⟩
  have hnot_in (j : Fin (Fintype.card V - 2)) : ψ (.inr j) ∉ ({v₁, v₃} : Finset V) := by
    have hj := (σ.symm j).2; rw [mem_erase, mem_erase] at hj; simp [ψ, hj.1, hj.2.1]
  have h_inl_inr (i : Fin 2) (j : Fin (Fintype.card V - 2)) : G.Adj (ψ (.inl i)) (ψ (.inr j)) := by
    fin_cases i <;> [exact (hadj_spine _ (hnot_in j)).1; exact (hadj_spine _ (hnot_in j)).2]
  let mk {G' : SimpleGraph (Fin 2 ⊕ Fin (Fintype.card V - 2))}
      (h01 : G'.Adj (.inl 0) (.inl 1) ↔ G.Adj v₁ v₃) (hir : ∀ i j, G'.Adj (.inl i) (.inr j))
      (hrr : ∀ i j, ¬ G'.Adj (.inr i) (.inr j)) : Nonempty (G ≃g G') :=
    ⟨RelIso.symm ⟨ψ, fun {a b} ↦ by
      rcases a with i | i <;> rcases b with j | j
      · fin_cases i <;> fin_cases j <;> simp only [ψ, Equiv.coe_fn_mk] <;>
          first | exact ⟨False.elim ∘ (·.ne rfl), False.elim ∘ (·.ne rfl)⟩ |
            simpa using h01.symm | (rw [G'.adj_comm, G.adj_comm]; simpa using h01.symm)
      · simp [hir i j, h_inl_inr i j]
      · rw [G'.adj_comm]; simp [hir j i, (h_inl_inr j i).symm]
      · simp only [hrr i j, iff_false]; exact fun h ↦ hnot_in j (hnb_out _ (hnot_in i) _ h)⟩⟩
  by_cases h13 : G.Adj v₁ v₃
  · exact Or.inl (mk (by simp [h13]) SimpleGraph.bookGraph_adj_inl_inr (fun _ _ h ↦ by simp at h))
  · exact Or.inr (mk (by simp [h13]) bookGraphMinus_adj_inl_inr (fun _ _ h ↦ by simp at h))

end BookGraphAndSgBt

/-! ### 5. `S_3`-Covering (`Thm \ref{s32}`, `Cor`), `Thm \ref{girth}`, and `S_3`-Center Cover -/

section S3CoveringAndCenter

private def restrictSub {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (S : Finset V) : UniformHypergraph 3 S where
  edges := Finset.univ.filter fun e : Finset S ↦ e.image Subtype.val ∈ H.edges
  edge_card e he := by
    rw [mem_filter] at he
    simpa [card_image_of_injective _ Subtype.val_injective] using H.edge_card _ he.2

private lemma one_le_minCodegree_restrictSub {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S : Finset V} (hS : 2 ≤ #S)
    (hclosed : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ z ∈ S, z ≠ x ∧ z ≠ y ∧ {x, y, z} ∈ H.edges) :
    1 ≤ (restrictSub H S).minCodegree := by
  have hSc : 2 ≤ Fintype.card S := by simpa [Fintype.card_coe] using hS
  rw [le_minCodegree_iff (by simp; omega)]; intro T hTc
  rcases card_eq_two.mp hTc with ⟨x, y, hxy, rfl⟩
  obtain ⟨z, hzS, hzx, hzy, he⟩ := hclosed x.1 x.2 y.1 y.2 (fun h ↦ hxy (Subtype.ext h))
  rw [← card_neighborhood_eq_codegree (by omega) hTc]
  refine card_pos.mpr ⟨⟨z, hzS⟩, (mem_neighborhood_iff_insert (by omega) hTc).mpr
    ⟨by simp only [mem_insert, mem_singleton, Subtype.ext_iff, not_or]; exact ⟨hzx, hzy⟩, by
      simpa [restrictSub, image_insert] using mem_triple_312 he⟩⟩

private lemma exists_coNeighbor_ne {V : Type*} [Finite V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {x y w₀ : V} (hxy : x ≠ y) (hco : 2 ≤ H.codegree {x, y}) :
    ∃ z : V, z ≠ w₀ ∧ z ≠ x ∧ z ≠ y ∧ {x, y, z} ∈ H.edges := by
  let _ := Fintype.ofFinite V
  rw [← card_neighborhood_eq_codegree (by omega) (card_pair hxy)] at hco
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < #((H.neighborhood {x, y}).erase w₀) by
    have := pred_card_le_card_erase (a := w₀) (s := H.neighborhood {x, y}); omega)
  rw [mem_erase, mem_neighborhood_iff_insert (by omega) (card_pair hxy), mem_insert,
    mem_singleton, not_or] at hz; exact ⟨z, hz.1, hz.2.1.1, hz.2.1.2, mem_triple_231 hz.2.2⟩

private lemma inj_vec7_of_erase {V : Type*} [DecidableEq V] {A : Finset V}
    {u b c a₀ x₁ x₂ x₃ : V} (hu : u ∉ A) (hb : b ∉ A) (hc : c ∉ A) (hub : u ≠ b) (huc : u ≠ c)
    (hbc : b ≠ c) (ha0 : a₀ ∈ A) (h1 : x₁ ∈ A.erase a₀) (h2 : x₂ ∈ A.erase a₀)
    (h3 : x₃ ∈ A.erase a₀) (d12 : x₁ ≠ x₂) (d13 : x₁ ≠ x₃) (d23 : x₂ ≠ x₃) :
    Function.Injective ![u, b, c, a₀, x₁, x₂, x₃] := by
  have hdisj : ∀ x ∈ ({u, b, c} : Finset V), ∀ y ∈ A, x ≠ y := fun x hx y hy heq ↦ by
    subst heq; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> tauto
  have ha1 := mem_erase.mp h1; have ha2 := mem_erase.mp h2; have ha3 := mem_erase.mp h3
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma extract_book_partition {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : 8 ≤ Fintype.card V) (hδ : 2 ≤ H.minCodegree)
    {u : V} (hno : ¬ HasCoveringAt (starHypergraph 3) H u) :
    ∃ b₁ b₂ : V, ∃ A : Finset V, u ∉ A ∧ b₁ ∉ A ∧ b₂ ∉ A ∧ u ≠ b₁ ∧ u ≠ b₂ ∧ b₁ ≠ b₂ ∧
      #A = Fintype.card V - 3 ∧ (∀ x : V, x = u ∨ x = b₁ ∨ x = b₂ ∨ x ∈ A) ∧
      (∀ a ∈ A, {u, b₁, a} ∈ H.edges) ∧ (∀ a ∈ A, {u, b₂, a} ∈ H.edges) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → {u, x, y} ∉ H.edges) := by
  let Gu := linkGraph H u; have hcu : 7 ≤ Fintype.card {x : V // x ≠ u} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  obtain ⟨G', ⟨e⟩, hcross, hindep⟩ :
      ∃ G' : SimpleGraph (Fin 2 ⊕ Fin (Fintype.card {x : V // x ≠ u} - 2)),
        Nonempty (Gu ≃g G') ∧ (∀ i j, G'.Adj (.inl i) (.inr j)) ∧
        (∀ j₁ j₂, ¬ G'.Adj (.inr j₁) (.inr j₂)) :=
    (bookGraph_or_bookGraphMinus_of_no_three_matching hcu (fun hm3 ↦ hno
      (hasStarCenterCoveringAt_of_hasMatchingOfSize_linkGraph hm3).hasCoveringAt)
      (hδ.trans (minCodegree_le_minDegree_linkGraph H u (by omega)))).elim
      (fun h ↦ ⟨_, h, SimpleGraph.bookGraph_adj_inl_inr, fun _ _ h ↦ by simp at h⟩)
      (fun h ↦ ⟨_, h, bookGraphMinus_adj_inl_inr, fun _ _ h ↦ by simp at h⟩)
  let fA : Fin (Fintype.card {x : V // x ≠ u} - 2) → V := fun j ↦ (e.symm (.inr j)).1
  let A : Finset V := Finset.univ.image fA
  have hnotA (i : Fin 2) : (e.symm (.inl i)).1 ∉ A := fun hm ↦
    let ⟨_, _, hj⟩ := mem_image.mp hm; absurd (e.symm.injective (Subtype.ext hj)) (by simp)
  have h_b (i : Fin 2) : ∀ a ∈ A, {u, (e.symm (.inl i)).1, a} ∈ H.edges := fun _ ha ↦ by
    rcases mem_image.mp ha with ⟨j, _, rfl⟩
    exact (linkGraph_adj_iff.mp (e.symm.map_rel_iff.mpr (hcross i j))).2
  refine ⟨(e.symm (.inl 0)).1, (e.symm (.inl 1)).1, A,
    fun hm ↦ let ⟨j, _, hj⟩ := mem_image.mp hm; (e.symm (.inr j)).2 hj, hnotA 0, hnotA 1,
    (e.symm (.inl 0)).2.symm, (e.symm (.inl 1)).2.symm, fun h ↦ by
      have := congrArg Fin.val (Sum.inl.inj (e.symm.injective (Subtype.ext h))); simp at this,
    by rw [card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (e.symm.injective
      (Subtype.ext h))), card_univ, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]; omega, fun x ↦ ?_, h_b 0, h_b 1,
    fun _ hx _ hy hxy hEdge ↦ by
      rcases mem_image.mp hx with ⟨i, _, rfl⟩; rcases mem_image.mp hy with ⟨j, _, rfl⟩
      exact hindep i j (e.symm.map_rel_iff.mp
        (linkGraph_adj_iff.mpr ⟨fun h ↦ hxy (congrArg Subtype.val h), hEdge⟩))⟩
  by_cases hxu : x = u
  · exact Or.inl hxu
  · right; rcases hmem : e ⟨x, hxu⟩ with i | j
    · have hx_eq := congrArg Subtype.val ((e.symm_apply_apply _).symm.trans (congrArg e.symm hmem))
      fin_cases i <;> [exact Or.inl hx_eq; exact Or.inr (Or.inl hx_eq)]
    · exact Or.inr (Or.inr (mem_image.mpr ⟨j, mem_univ j,
        (congrArg Subtype.val ((e.symm_apply_apply _).symm.trans (congrArg e.symm hmem))).symm⟩))

/-- Repaired `Thm \ref{s32}` (`n ≥ 8`): every `3`-graph on `n ≥ 8` vertices with `δ₂(H) ≥ 2` has
an `S_3`-covering. (The literal `n = 7` claim is refuted by `fin7S3Counterexample`.) -/
theorem hasCovering_starThree_of_minCodegree_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : 8 ≤ Fintype.card V) (hδ : 2 ≤ H.minCodegree) :
    HasCovering (starHypergraph 3) H := by
  rw [hasCovering_iff]; intro u; by_contra hno
  obtain ⟨b₁, b₂, A, huA, hb1A, hb2A, hub1, hub2, hb12, hAcard, hcover, hb1_adj, hb2_adj,
    hA_indep⟩ := extract_book_partition hcard hδ hno
  obtain ⟨a₀, ha0u, ha0b1, ha0b2, hb1b2a0⟩ :=
    exists_coNeighbor_ne hb12 (hδ.trans (H.minCodegree_le_codegree (card_pair hb12)))
  have ha0A : a₀ ∈ A := by
    rcases hcover a₀ with rfl | rfl | rfl | h <;> first | exact absurd rfl ‹_› | exact h
  let A' := A.erase a₀
  have hA'_card : #A' = Fintype.card V - 4 := by rw [card_erase_of_mem ha0A, hAcard]; omega
  let inj7 {x₁ x₂ x₃ : V} (h1 : x₁ ∈ A') (h2 : x₂ ∈ A') (h3 : x₃ ∈ A')
      (d12 : x₁ ≠ x₂) (d13 : x₁ ≠ x₃) (d23 : x₂ ≠ x₃) :=
    inj_vec7_of_erase huA hb1A hb2A hub1 hub2 hb12 ha0A h1 h2 h3 d12 d13 d23
  have h_no_b_one {b c : V} (hbA : b ∉ A) (hcA : c ∉ A) (hub : u ≠ b) (huc : u ≠ c)
      (hbc : b ≠ c) (hb_adj : ∀ a ∈ A, {u, b, a} ∈ H.edges) (hbc0 : {b, c, a₀} ∈ H.edges)
      {x y : V} (hx : x ∈ A') (hy : y ∈ A') (hxy : x ≠ y) (hbx : {b, x, y} ∈ H.edges) : False := by
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < #((A'.erase x).erase y) by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hA'_card]; omega)
    rw [mem_erase, mem_erase] at hz
    exact hno (hasCoveringAt_starThree_of_edges (mem_triple_12 (hb_adj z (erase_subset _ _ hz.2.2)))
      hbc0 hbx (by simp) ((by decide : ([1, 0, 6, 2, 3, 4, 5] : List (Fin 7)).Nodup).map
        (inj_vec7_of_erase huA hbA hcA hub huc hbc ha0A hx hy hz.2.2 hxy hz.2.1.symm hz.1.symm)))
  have h_no_b1 := @h_no_b_one b₁ b₂ hb1A hb2A hub1 hub2 hb12 hb1_adj hb1b2a0
  have h_no_b2 := @h_no_b_one b₂ b₁ hb2A hb1A hub2 hub1 hb12.symm hb2_adj (mem_triple_12 hb1b2a0)
  have hnb_sub_A {x y w : V} (hx : x ∈ A') (hy : y ∈ A') (hxy : x ≠ y)
      (he : {x, y, w} ∈ H.edges) : w ∈ A := by
    rcases hcover w with rfl | rfl | rfl | h
    exacts [absurd (mem_triple_312 he) (hA_indep x (erase_subset _ _ hx) y (erase_subset _ _ hy)
      hxy), absurd (mem_triple_312 he) (h_no_b1 hx hy hxy),
      absurd (mem_triple_312 he) (h_no_b2 hx hy hxy), h]
  have cover_from_p2_in_A {S : Finset V} (hSA : S ⊆ A) (hS5 : 5 ≤ #S)
      (hSδ : 1 ≤ (restrictSub H S).minCodegree) : False := by
    obtain ⟨s₀, hs₀⟩ := card_pos.mp (by omega : 0 < #S)
    rcases hasCoveringAt_iff.mp ((hasCovering_iff.mp
      (hasCovering_linearPathTwo_of_one_le_minCodegree (by simpa [Fintype.card_coe] using hS5)
        hSδ)) ⟨s₀, hs₀⟩) with ⟨f, hfinj, hfhom, _⟩
    have hm {a b c : Fin 5} (h : {a, b, c} ∈ (linearPath 2).edges) :
        {(f a).1, (f b).1, (f c).1} ∈ H.edges := by
      simpa [restrictSub, image_insert] using hfhom {a, b, c} h
    have hnd7 : ([(f 2).1, (f 0).1, (f 1).1, (f 3).1, (f 4).1, b₁, u] : List V).Nodup :=
      List.nodup_append.mpr ⟨((by decide : ([2, 0, 1, 3, 4] : List (Fin 5)).Nodup).map
        fun _ _ h ↦ hfinj (Subtype.ext h)), by simp [hub1.symm], fun x hx y hy heq ↦ by
        subst heq; simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with ⟨i, _, hi⟩; rcases hy with rfl | rfl
        exacts [hb1A (hi ▸ hSA (f i).2), huA (hi ▸ hSA (f i).2)]⟩
    exact hno (hasCoveringAt_starThree_of_edges (mem_triple_12 (mem_triple_23 (hm
      (mem_linearPath_edges_iff.mpr ⟨0, by decide⟩)))) (hm (mem_linearPath_edges_iff.mpr
      ⟨1, by decide⟩)) (mem_triple_13 (hb1_adj (f 2).1 (hSA (f 2).2))) (by simp) hnd7)
  by_cases h9 : 9 ≤ Fintype.card V
  · refine cover_from_p2_in_A (erase_subset _ _) (by change 5 ≤ #A'; omega)
      (one_le_minCodegree_restrictSub (by change 2 ≤ #A'; omega) fun x hx y hy hxy ↦ ?_)
    obtain ⟨z, hza0, hzx, hzy, he⟩ :=
      exists_coNeighbor_ne hxy (hδ.trans (H.minCodegree_le_codegree (card_pair hxy)))
    exact ⟨z, mem_erase.mpr ⟨hza0, hnb_sub_A hx hy hxy he⟩, hzx, hzy, he⟩
  have hA4 : #A' = 4 := by omega
  have one_b {b c : V} (hbA : b ∉ A) (hcov : ∀ x, x = u ∨ x = b ∨ x = c ∨ x ∈ A)
      (hbno : ∀ {x y : V}, x ∈ A' → y ∈ A' → x ≠ y → {b, x, y} ∉ H.edges)
      (a : V) (ha : a ∈ A') : {b, c, a} ∈ H.edges ∨ {b, a₀, a} ∈ H.edges := by
    have hba : b ≠ a := fun h ↦ hbA (h ▸ erase_subset _ _ ha)
    obtain ⟨z, hzu, hzb, hza, he⟩ :=
      exists_coNeighbor_ne (w₀ := u) hba (hδ.trans (H.minCodegree_le_codegree (card_pair hba)))
    rcases hcov z with rfl | rfl | rfl | h
    exacts [(hzu rfl).elim, (hzb rfl).elim, Or.inl (mem_triple_23 he),
      if hza0 : z = a₀ then Or.inr (mem_triple_23 (hza0 ▸ he))
      else absurd he (hbno ha (mem_erase.mpr ⟨hza0, h⟩) hza.symm)]
  have h_pair_b (a : V) (ha : a ∈ A') :
      ({b₁, b₂, a} ∈ H.edges ∨ {b₁, a₀, a} ∈ H.edges) ∧
      ({b₁, b₂, a} ∈ H.edges ∨ {b₂, a₀, a} ∈ H.edges) :=
    ⟨one_b hb1A hcover (fun hx hy h ↦ h_no_b1 hx hy h) a ha,
     (one_b (c := b₁) hb2A (fun z ↦ by rcases hcover z with rfl | rfl | rfl | h <;> tauto)
       (fun hx hy h ↦ h_no_b2 hx hy h) a ha).imp_left mem_triple_12⟩
  by_cases hall : ∀ a ∈ A', {b₁, b₂, a} ∈ H.edges
  · have hno_a0 : ∀ a ∈ A', {b₁, a₀, a} ∉ H.edges ∧ {b₂, a₀, a} ∉ H.edges := fun a ha ↦ by
      obtain ⟨a₁, ha₁, a₂, ha₂, h12⟩ := Finset.one_lt_card.mp
        (by rw [card_erase_of_mem ha, hA4]; omega : 1 < #(A'.erase a))
      rw [mem_erase] at ha₁ ha₂; have hinj := inj7 ha ha₁.2 ha₂.2 ha₁.1.symm ha₂.1.symm h12
      exact ⟨fun h ↦ hno (hasCoveringAt_starThree_of_edges (mem_triple_12 (hb1_adj a₂
          (erase_subset _ _ ha₂.2))) (hall a₁ ha₁.2) (mem_triple_23 h) (by simp)
          ((by decide : ([1, 0, 6, 2, 5, 4, 3] : List (Fin 7)).Nodup).map hinj)),
        fun h ↦ hno (hasCoveringAt_starThree_of_edges (mem_triple_12 (hb2_adj a₂
          (erase_subset _ _ ha₂.2))) (mem_triple_12 (hall a₁ ha₁.2)) (mem_triple_23 h)
          (by simp) ((by decide : ([2, 0, 6, 1, 5, 4, 3] : List (Fin 7)).Nodup).map hinj))⟩
    refine cover_from_p2_in_A subset_rfl (by omega)
      (one_le_minCodegree_restrictSub (by omega) fun x hx y hy hxy ↦ ?_)
    obtain ⟨z, hzx, hzy, he⟩ := exists_coNeighbor hxy
      ((Nat.le_succ 1).trans (hδ.trans (H.minCodegree_le_codegree (card_pair hxy))))
    have hnb_b {b : V} (hba0 : ∀ a ∈ A', {b, a₀, a} ∉ H.edges)
        (hbuv : ∀ {u' v' : V}, u' ∈ A' → v' ∈ A' → u' ≠ v' → {b, u', v'} ∉ H.edges)
        (hxyb : {x, y, b} ∈ H.edges) : False := if hxa : x = a₀ then
      hba0 y (mem_erase.mpr ⟨(hxa ▸ hxy).symm, hy⟩) (mem_triple_312 (hxa ▸ hxyb)) else
      if hya : y = a₀ then hba0 x (mem_erase.mpr ⟨hya ▸ hxy, hx⟩) (mem_triple_13 (hya ▸ hxyb))
      else hbuv (mem_erase.mpr ⟨hxa, hx⟩) (mem_erase.mpr ⟨hya, hy⟩) hxy (mem_triple_312 hxyb)
    rcases hcover z with rfl | rfl | rfl | h
    exacts [absurd (mem_triple_312 he) (hA_indep x hx y hy hxy),
      (hnb_b (fun a ha ↦ (hno_a0 a ha).1) (fun hx' hy' ↦ h_no_b1 hx' hy') he).elim,
      (hnb_b (fun a ha ↦ (hno_a0 a ha).2) (fun hx' hy' ↦ h_no_b2 hx' hy') he).elim,
      ⟨z, h, hzx, hzy, he⟩]
  push Not at hall; rcases hall with ⟨a₄, ha4, hno4⟩
  have hb14 := (h_pair_b a₄ ha4).1.resolve_left hno4
  have hall_a0 : ∀ a ∈ A', {b₁, a₀, a} ∈ H.edges ∧ {b₂, a₀, a} ∈ H.edges := fun a ha ↦ by
    by_cases haa4 : a = a₄
    · exact haa4 ▸ ⟨hb14, (h_pair_b a₄ ha4).2.resolve_left hno4⟩
    have hno_b12 : {b₁, b₂, a} ∉ H.edges := fun h12a ↦ by
      obtain ⟨a', ha'⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr
        ⟨Ne.symm haa4, ha4⟩), card_erase_of_mem ha, hA4]; omega : 0 < #((A'.erase a).erase a₄))
      rw [mem_erase, mem_erase] at ha'
      exact hno (hasCoveringAt_starThree_of_edges (mem_triple_12 (hb1_adj a' (erase_subset _ _
        ha'.2.2))) h12a hb14 (by simp) ((by decide : ([1, 0, 6, 2, 4, 3, 5] :
          List (Fin 7)).Nodup).map (inj7 ha ha4 ha'.2.2 haa4 ha'.2.1.symm ha'.1.symm)))
    exact ⟨(h_pair_b a ha).1.resolve_left hno_b12, (h_pair_b a ha).2.resolve_left hno_b12⟩
  obtain ⟨a₁, ha1, a₂, ha2, h12⟩ := Finset.one_lt_card.mp (show 1 < #A' by omega)
  obtain ⟨a₃, ha30, ha31, ha32, ha3e⟩ :=
    exists_coNeighbor_ne h12 (hδ.trans (H.minCodegree_le_codegree (card_pair h12)))
  have ha3A' := mem_erase.mpr ⟨ha30, hnb_sub_A ha1 ha2 h12 ha3e⟩
  exact hno (hasCoveringAt_starThree_of_edges (mem_triple_12 (mem_triple_23 (hb1_adj a₁
    (erase_subset _ _ ha1)))) (mem_triple_13 (hall_a0 a₁ ha1).2) ha3e (by simp)
    ((by decide : ([4, 0, 1, 3, 2, 5, 6] : List (Fin 7)).Nodup).map
      (inj7 ha1 ha2 ha3A' h12 ha31.symm ha32.symm)))

/-- Repaired corollary (`n ≥ 8`): `c_2(n, S_3) ≤ 1` (`Cor` to `Thm \ref{s32}`). -/
theorem coveringCodegThreshold_starThree_le_one {n : ℕ} (hn : 8 ≤ n) :
    coveringCodegThreshold n (starHypergraph 3) ≤ 1 :=
  coveringCodegThreshold_le_of_forall fun _ hδ ↦
    hasCovering_starThree_of_minCodegree_ge_two (by simpa using hn) hδ

/-- Repaired `Thm \ref{girth}`: every finite simple graph with `δ(G) ≥ 2` has circumference at least
`δ(G) + 1`, and contains a cycle of length at least `δ(G) + 1`. -/
theorem cycle_length_ge_minDegree_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) :
    G.minDegree + 1 ≤ G.circumference ∧ ∃ m ≥ G.minDegree + 1, G.HasCycleOfLength m :=
  have h := SimpleGraph.minDegree_add_one_le_circumference G hδ
  ⟨h, G.circumference, h, SimpleGraph.hasCycleOfLength_circumference fun ha ↦ by
    have := SimpleGraph.circumference_eq_zero_of_isAcyclic ha; omega⟩

private lemma linkGraph_three_setup {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : 7 ≤ Fintype.card V) (hδ : 3 ≤ H.minCodegree)
    {u : V} (hno : ¬ HasStarCenterCoveringAt 3 H u) :
    6 ≤ Fintype.card {x : V // x ≠ u} ∧ 3 ≤ (linkGraph H u).minDegree ∧
      ¬ (linkGraph H u).HasMatchingOfSize 3 ∧ (linkGraph H u).Connected :=
  have hδ_u := hδ.trans (minCodegree_le_minDegree_linkGraph H u (by omega))
  have hno3 := fun hm ↦ hno (hasStarCenterCoveringAt_of_hasMatchingOfSize_linkGraph hm)
  ⟨by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega,
    hδ_u, hno3, connected_of_no_three_matching (by omega) (Or.inr hδ_u) hno3⟩

/-- Claim in `Thm \ref{S3 center cover}`: if `n ≥ 7`, `δ₂(H) ≥ 3`, and `u` is not the center of an
`S_3`, then the longest cycle in the link graph `linkGraph H u` has length `4`. -/
theorem longest_cycle_eq_four_of_minCodegree_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcard : 7 ≤ Fintype.card V) (hδ : 3 ≤ H.minCodegree)
    {u : V} (hno : ¬ HasStarCenterCoveringAt 3 H u) : (linkGraph H u).circumference = 4 := by
  obtain ⟨hcu, hδ_u, hno3, hconn⟩ := linkGraph_three_setup hcard hδ hno
  refine le_antisymm (Classical.byContradiction fun h5 ↦
    not_hasCycleOfLength_ge_five_of_no_three_matching hconn hcu hno3 (by omega)
      (SimpleGraph.hasCycleOfLength_circumference fun ha ↦ by
        have := SimpleGraph.circumference_eq_zero_of_isAcyclic ha; omega))
    ((by omega : 4 ≤ (linkGraph H u).minDegree + 1).trans
      (SimpleGraph.minDegree_add_one_le_circumference _ (by omega)))

/-- Every `3`-graph on `n ≥ 7` vertices with `δ₂(H) ≥ 3` covers every vertex as the center of an
`S_3` (`Thm \ref{S3 center cover}`). -/
theorem hasStarCenterCoveringAt_three_of_minCodegree_ge_three {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph 3 V} (hcard : 7 ≤ Fintype.card V)
    (hδ : 3 ≤ H.minCodegree) (u : V) : HasStarCenterCoveringAt 3 H u := by
  by_contra hno; obtain ⟨hcu, hδ_u, hno3, hconn⟩ := linkGraph_three_setup hcard hδ hno
  obtain ⟨v₁, v₂, v₃, v₄, v₅, hnd5, h12, h23, h34, h41, h15⟩ :=
    exists_c4_with_outside_adj_of_circumference_eq_four hconn hcu
      (longest_cycle_eq_four_of_minCodegree_ge_three hcard hδ hno)
  have hv5_out : ∀ y ∉ ({v₁, v₂, v₃, v₄} : Finset _), ¬ (linkGraph H u).Adj v₅ y := fun y hy h5y ↦
    hno3 (hasMatchingOfSize_three_of_five_set hnd5 (by simpa [h5y.ne.symm] using hy) h5y h12 h34)
  have h524 : (linkGraph H u).Adj v₅ v₂ ∨ (linkGraph H u).Adj v₅ v₄ := by
    by_contra hnone; push Not at hnone
    have hsub : (linkGraph H u).neighborFinset v₅ ⊆ ({v₁, v₃} : Finset _) := fun w hw ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hw; by_contra h13
      exact if hw2 : w = v₂ then hnone.1 (hw2 ▸ hw) else if hw4 : w = v₄ then
        hnone.2 (hw4 ▸ hw) else hv5_out w (by simpa [hw2, hw4] using h13) hw
    have := le_card_neighborFinset hδ_u v₅; have := (card_le_card hsub).trans card_le_two; omega
  let finish {a₁ a₂ a₃ a₄ a₅ : {x : V // x ≠ u}} (hnd : ([a₁, a₂, a₃, a₄, a₅] : List _).Nodup)
      (ha12 : (linkGraph H u).Adj a₁ a₂) (ha23 : (linkGraph H u).Adj a₂ a₃)
      (ha34 : (linkGraph H u).Adj a₃ a₄) (ha41 : (linkGraph H u).Adj a₄ a₁)
      (ha15 : (linkGraph H u).Adj a₁ a₅) (ha25 : (linkGraph H u).Adj a₂ a₅) : False := by
    have h5 := card_le_five a₁ a₂ a₃ a₄ a₅; obtain ⟨x, hx, v₆, hv6, hxv6⟩ :=
      exists_adj_of_connected_of_card_lt hconn {a₁, a₂, a₃, a₄, a₅} (by simp) (by omega)
    let m {b c d e : _} (h1 : (linkGraph H u).Adj b c) (h2 : (linkGraph H u).Adj d e)
        (hs : _ := by simp [insert_subset_iff]) :=
      hno3 (hasMatchingOfSize_three_of_five_set hnd hv6 hxv6 h1 h2 hs)
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [m ha25 ha34, m ha15 ha34, m ha25 ha41, m ha15 ha23, m ha12 ha34]
  rcases h524 with h52 | h54
  · exact finish hnd5 h12 h23 h34 h41 h15 h52.symm
  rcases nodup_five_iff.mp hnd5 with ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩
  exact finish (nodup_five_iff.mpr ⟨d14, d13, d12, d15, d34.symm, d24.symm, d45,
    d23.symm, d35, d25⟩) h41.symm h34.symm h23.symm h12.symm h15 h54.symm

end S3CoveringAndCenter

/-! ### 6. Erdős–Gallai (`Thm \ref{kkkk}`) and General `S_k` Bounds (`Prop \ref{sk2}`) -/

section ErdosGallaiAndSk

private lemma sym2_toFinset_injOn_edgeFinset {W : Type*} [DecidableEq W]
    (F : SimpleGraph W) [Fintype F.edgeSet] :
    Set.InjOn Sym2.toFinset (F.edgeFinset : Set (Sym2 W)) := fun e₁ he₁ e₂ _ hEq ↦ by
  induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
  have hab : a ≠ b := (SimpleGraph.mem_edgeFinset.mp (mem_coe.mp he₁)).ne
  have hm {x : W} (hx : x ∈ (s(a, b) : Sym2 W).toFinset) : x = c ∨ x = d := by
    rw [hEq] at hx; simpa [Sym2.mem_toFinset, Sym2.mem_iff] using hx
  rcases hm (x := a) (by simp) with rfl | rfl <;> rcases hm (x := b) (by simp) with rfl | rfl <;>
    first | exact (hab rfl).elim | rfl | exact Sym2.eq_swap

private lemma card_toFinset_of_mem_edgeFinset {W : Type*} [DecidableEq W]
    {F : SimpleGraph W} [Fintype F.edgeSet] {e : Sym2 W} (he : e ∈ F.edgeFinset) :
    #e.toFinset = 2 := by
  induction e using Sym2.ind with | _ a b =>
  rw [show (s(a, b) : Sym2 W).toFinset = {a, b} by ext z; simp [Sym2.mem_toFinset],
    card_pair (SimpleGraph.mem_edgeFinset.mp he).ne]

private lemma card_edgeFinset_le_choose_two {W : Type*} [Fintype W]
    (F : SimpleGraph W) [Fintype F.edgeSet] : #F.edgeFinset ≤ (Fintype.card W).choose 2 := by
  classical
  rw [← card_image_of_injOn (sym2_toFinset_injOn_edgeFinset F)]
  exact (card_le_card fun _ hs ↦ let ⟨_, he, h⟩ := mem_image.mp hs; h ▸
    mem_powersetCard.mpr ⟨subset_univ _, card_toFinset_of_mem_edgeFinset he⟩).trans
    (by rw [card_powersetCard, card_univ])

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with | zero => rfl | succ k ih => cases k with | zero => rfl | succ n =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]; simp; ring

private lemma two_mul_choose_two_int : ∀ m : ℕ, 2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1)
  | 0 => rfl
  | m + 1 => by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.add_sub_cancel m 1 ▸ two_mul_choose_two (m + 1))
    push_cast at h ⊢; linarith

private lemma two_mul_choose_two_real (m : ℕ) :
    (2 : ℝ) * m.choose 2 = m * (m - 1) := by exact_mod_cast two_mul_choose_two_int m

private lemma two_mul_choose_two_sub_int {a b : ℕ} (hba : b ≤ a) :
    2 * ((a.choose 2 - b.choose 2 : ℕ) : ℤ) =
      (a : ℤ) * ((a : ℤ) - 1) - (b : ℤ) * ((b : ℤ) - 1) := by
  have h1 := two_mul_choose_two_int a; have h2 := two_mul_choose_two_int b
  rw [Nat.cast_sub (Nat.choose_le_choose 2 hba)]; linarith

private lemma sum_add_one_choose_two_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i + 1).choose 2 ≤ ((∑ i ∈ s, f i) + 1).choose 2 := by
  classical
  induction s using Finset.induction_on with | empty => simp | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have h1 := two_mul_choose_two (f a + 1); have h2 := two_mul_choose_two ((∑ i ∈ s, f i) + 1)
    have h3 := two_mul_choose_two (f a + ∑ i ∈ s, f i + 1)
    simp only [Nat.add_sub_cancel] at h1 h2 h3
    have : (f a + ∑ i ∈ s, f i + 1) * (f a + ∑ i ∈ s, f i) = (f a + 1) * f a +
        (∑ i ∈ s, f i + 1) * (∑ i ∈ s, f i) + 2 * (f a * ∑ i ∈ s, f i) := by ring
    omega

private lemma erdosGallai_convex_bound {n m s : ℕ} (hs : s ≤ m) (hmn : 2 * m + 2 ≤ n) :
    n.choose 2 - (n - s).choose 2 + (2 * (m - s) + 1).choose 2 ≤
      max ((2 * m + 1).choose 2) (n.choose 2 - (n - m).choose 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0; · simp [show s = 0 by omega]
  let A := (2 * m + 1).choose 2; let B := n.choose 2 - (n - m).choose 2
  let L := n.choose 2 - (n - s).choose 2 + (2 * (m - s) + 1).choose 2
  have h2A := two_mul_choose_two_int (2 * m + 1)
  have h2B := two_mul_choose_two_sub_int (a := n) (b := n - m) (by omega)
  have hb := two_mul_choose_two_sub_int (a := n) (b := n - s) (by omega)
  have hc := two_mul_choose_two_int (2 * (m - s) + 1)
  zify [show m ≤ n by omega, show s ≤ n by omega, hs] at h2A h2B hb hc
  have hid : (m : ℤ) * (2 * L) + 3 * (m : ℤ) * (s : ℤ) * ((m : ℤ) - (s : ℤ)) =
      ((m : ℤ) - (s : ℤ)) * (2 * A) + (s : ℤ) * (2 * B) := by
    dsimp only [A, B, L]; push_cast at h2A h2B hb hc ⊢; rw [mul_add, hb, hc, h2A, h2B]; ring
  have : (0 : ℤ) ≤ 3 * (m : ℤ) * (s : ℤ) * ((m : ℤ) - (s : ℤ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by omega)) (by omega)) (by omega)
  have hA : (A : ℤ) ≤ (max A B : ℤ) := by exact_mod_cast le_max_left A B
  have hB : (B : ℤ) ≤ (max A B : ℤ) := by exact_mod_cast le_max_right A B
  have : (m : ℤ) * (2 * L) ≤ (m : ℤ) * (2 * (max A B : ℤ)) := by nlinarith
  exact_mod_cast (by nlinarith : (L : ℤ) ≤ (max A B : ℤ))

/-- **Erdős–Gallai theorem** on maximum edges without a `k`-matching (`Thm \ref{kkkk}`), proved
from the Tutte–Berge minimax barrier `SimpleGraph.exists_tutteBerge_barrier`. -/
theorem erdosGallai_noMatching_card_edgeFinset_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hno : ¬ G.HasMatchingOfSize k) :
    #G.edgeFinset ≤ max ((2 * k - 1).choose 2)
      ((Fintype.card V).choose 2 - (Fintype.card V - k + 1).choose 2) := by
  classical
  set n := Fintype.card V
  by_cases hn : n ≤ 2 * k - 1
  · exact ((card_edgeFinset_le_choose_two G).trans (Nat.choose_le_choose 2 hn)).trans
      (le_max_left _ _)
  set ν := G.maxMatchingSize; have h2kn : 2 * k ≤ n := by omega
  have hν_le : ν ≤ k - 1 := by
    by_contra hgt; exact hno (SimpleGraph.hasMatchingOfSize_iff_le_maxMatchingSize.mpr (by omega))
  obtain ⟨S, htb, _⟩ := SimpleGraph.exists_tutteBerge_barrier G; set s := #S
  let V_H := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts
  let H := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
  let Comps : Finset H.ConnectedComponent := (Finset.univ : Finset V_H).image H.connectedComponentMk
  let compV (K : H.ConnectedComponent) := Finset.univ.filter (H.connectedComponentMk · = K)
  let cSize (K : H.ConnectedComponent) : ℕ := #(compV K)
  set c := #(Comps.filter fun K ↦ Odd (cSize K))
  have hc_eq : H.oddComponents.ncard = c := by
    dsimp only [c]; rw [← Set.ncard_coe_finset (Comps.filter fun K ↦ Odd (cSize K))]; congr 1
    ext K; obtain ⟨v, hv⟩ := K.exists_rep; have hv' : H.connectedComponentMk v = K := hv
    have hs : K.supp = (compV K : Set V_H) := by
      ext w; simp [compV, SimpleGraph.ConnectedComponent.mem_supp_iff]; rfl
    change Odd K.supp.ncard ↔ _; dsimp only [Comps]
    rw [mem_coe, mem_filter, hs, Set.ncard_coe_finset,
      and_iff_right (mem_image.mpr ⟨v, mem_univ v, hv'⟩)]
  have hsum_size : ∑ K ∈ Comps, cSize K = n - s := by
    simpa [cSize, compV, V_H, s, n] using (Finset.card_eq_sum_card_fiberwise
      (fun (v : V_H) (_ : v ∈ Finset.univ) ↦ mem_image_of_mem _ (mem_univ v))).symm
  let b (K : H.ConnectedComponent) : ℕ := if Odd (cSize K) then cSize K - 1 else cSize K
  have hsum_b : ∑ K ∈ Comps, b K + c = n - s := by
    have hadd : ∑ K ∈ Comps, (b K + if Odd (cSize K) then 1 else 0) = n - s := by
      rw [← hsum_size]; refine Finset.sum_congr rfl fun K hK ↦ ?_
      rcases mem_image.mp hK with ⟨v, _, rfl⟩
      have : 1 ≤ cSize (H.connectedComponentMk v) := card_pos.mpr ⟨v, by simp [compV]⟩
      dsimp only [b]; split_ifs <;> omega
    rwa [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hadd
  have hs_le_n : s ≤ n := by simpa [s, n] using card_le_univ S
  have htb' : 2 * ν + c = n + s := hc_eq ▸ htb; have hs_le_ν : s ≤ ν := by omega
  have hsum_b_eq : ∑ K ∈ Comps, b K = 2 * (ν - s) := by omega
  let E₁ := G.edgeFinset.filter fun e ↦ ¬ Disjoint e.toFinset S
  let E₂ := G.edgeFinset.filter fun e ↦ Disjoint e.toFinset S
  have hE_part : #G.edgeFinset = #E₁ + #E₂ := by simpa [E₁, E₂, not_not] using
    (card_filter_add_card_filter_not (s := G.edgeFinset) fun e ↦ ¬ Disjoint e.toFinset S).symm
  have hE1_le : #E₁ ≤ n.choose 2 - (n - s).choose 2 := by
    rw [← card_image_of_injOn
      ((sym2_toFinset_injOn_edgeFinset G).mono (coe_subset.mpr (filter_subset _ _)))]
    refine (card_le_card (t := (Finset.univ : Finset V).powersetCard 2 \
        (Finset.univ \ S).powersetCard 2) fun t ht ↦ ?_).trans_eq (by
      rw [card_sdiff_of_subset (powersetCard_mono (subset_univ _)), card_powersetCard,
        card_powersetCard, card_sdiff_of_subset (subset_univ S), card_univ])
    rcases mem_image.mp ht with ⟨e, he, rfl⟩; rw [mem_filter] at he
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_toFinset_of_mem_edgeFinset he.1⟩,
      fun h ↦ he.2 (subset_sdiff.mp (mem_powersetCard.mp h).1).2⟩
  let E_K (K : H.ConnectedComponent) := E₂.filter fun e ↦ ∀ x ∈ e, ∃ v ∈ compV K, v.1 = x
  have hE2_sub : E₂ ⊆ Comps.biUnion E_K := fun e he ↦ by
    induction e using Sym2.ind with | _ x y =>
    have hxS : x ∉ S := disjoint_left.mp (mem_filter.mp he).2 (by simp [Sym2.mem_toFinset])
    have hyS : y ∉ S := disjoint_left.mp (mem_filter.mp he).2 (by simp [Sym2.mem_toFinset])
    let vx : V_H := ⟨x, trivial, hxS⟩; let vy : V_H := ⟨y, trivial, hyS⟩
    have hadjH : H.Adj vx vy := SimpleGraph.Subgraph.Adj.coe <|
      SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨trivial, hxS, trivial, hyS,
        SimpleGraph.Subgraph.top_adj.mpr (SimpleGraph.mem_edgeFinset.mp (mem_filter.mp he).1)⟩
    exact mem_biUnion.mpr ⟨H.connectedComponentMk vx, mem_image.mpr ⟨vx, mem_univ _, rfl⟩,
      mem_filter.mpr ⟨he, fun z hz ↦ (Sym2.mem_iff.mp hz).elim
        (fun h ↦ ⟨vx, mem_filter.mpr ⟨mem_univ _, rfl⟩, h.symm⟩) (fun h ↦ ⟨vy, mem_filter.mpr
          ⟨mem_univ _, (SimpleGraph.ConnectedComponent.sound hadjH.reachable).symm⟩, h.symm⟩)⟩⟩
  have hEK_le : ∀ K ∈ Comps, #(E_K K) ≤ (cSize K).choose 2 := fun K _ ↦ by
    rw [← card_image_of_injOn ((sym2_toFinset_injOn_edgeFinset G).mono
      (coe_subset.mpr ((filter_subset _ _).trans (filter_subset _ _))))]
    refine (card_le_card (t := ((compV K).image Subtype.val).powersetCard 2) fun t ht ↦ ?_).trans
      (by rw [card_powersetCard, card_image_of_injective _ Subtype.val_injective])
    rcases mem_image.mp ht with ⟨e, he, rfl⟩; rw [mem_filter] at he
    exact mem_powersetCard.mpr ⟨fun z hz ↦
      let ⟨v, hv, hvz⟩ := he.2 z (Sym2.mem_toFinset.mp hz); mem_image.mpr ⟨v, hv, hvz⟩,
      card_toFinset_of_mem_edgeFinset (mem_filter.mp he.1).1⟩
  have hE2_le : #E₂ ≤ (2 * (k - 1 - s) + 1).choose 2 := (card_le_card hE2_sub).trans <|
    card_biUnion_le.trans <| (Finset.sum_le_sum hEK_le).trans <| (Finset.sum_le_sum fun K _ ↦
      Nat.choose_le_choose 2 (by dsimp only [b]; split_ifs <;> omega)).trans <|
      (sum_add_one_choose_two_le Comps b).trans (hsum_b_eq ▸ Nat.choose_le_choose 2 (by omega))
  have hconv := erdosGallai_convex_bound (m := k - 1) (n := n) (s := s) (by omega) (by omega)
  rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega, show n - (k - 1) = n - k + 1 by omega] at hconv
  omega

/-- Every `3`-graph on `n ≥ 2k + 1` vertices (`k ≥ 3`) whose minimum codegree strictly exceeds
`max ((4k^2 - 6k + 2) / (n - 1)) (k - 2 - (k^2 - nk) / (n - 1))` covers every vertex as the
center of an `S_k` (`Prop \ref{sk2}(i)`). -/
theorem hasStarCenterCoveringAt_of_minCodegree_gt {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {k : ℕ} (hk : 3 ≤ k) (hcard : 2 * k + 1 ≤ Fintype.card V)
    (hδ : max ((4 * (k : ℝ) ^ 2 - 6 * (k : ℝ) + 2) / ((Fintype.card V : ℝ) - 1))
      ((k : ℝ) - 2 - ((k : ℝ) ^ 2 - (Fintype.card V : ℝ) * (k : ℝ)) /
        ((Fintype.card V : ℝ) - 1)) < (H.minCodegree : ℝ))
    (u : V) : HasStarCenterCoveringAt k H u := by
  classical
  by_contra hno_star; let Gu := linkGraph H u; set n := Fintype.card V
  have hle := erdosGallai_noMatching_card_edgeFinset_le (G := Gu) (by omega : 1 ≤ k) fun hm ↦
    hno_star (hasStarCenterCoveringAt_of_hasMatchingOfSize_linkGraph hm)
  have hcard_u : Fintype.card {x : V // x ≠ u} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [hcard_u, show n - 1 - k + 1 = n - k by omega] at hle
  have hsum : (n - 1) * H.minCodegree ≤ 2 * #Gu.edgeFinset := by
    have hle_deg := Finset.sum_le_sum (s := (Finset.univ : Finset {x : V // x ≠ u})) fun x _ ↦
      (degree_linkGraph_eq_codegree H u x).symm ▸ H.minCodegree_le_codegree (card_pair x.2.symm)
    rwa [Finset.sum_const, Finset.card_univ, hcard_u, smul_eq_mul,
      SimpleGraph.sum_degrees_eq_twice_card_edges] at hle_deg
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  have hsumR : ((n : ℝ) - 1) * (H.minCodegree : ℝ) ≤ 2 * (#Gu.edgeFinset : ℝ) := by
    exact_mod_cast (by zify [show 1 ≤ n by omega] at hsum; exact hsum :
      ((n : ℤ) - 1) * H.minCodegree ≤ 2 * #Gu.edgeFinset)
  rcases le_total ((2 * k - 1).choose 2) ((n - 1).choose 2 - (n - k).choose 2) with hmax | hmax
  · rw [max_eq_right hmax] at hle
    have h1 := two_mul_choose_two_real (n - 1); have h2 := two_mul_choose_two_real (n - k)
    push_cast [show 1 ≤ n by omega, show k ≤ n by omega] at h1 h2
    have hsub : (#Gu.edgeFinset : ℝ) ≤ ((n - 1).choose 2 : ℝ) - ((n - k).choose 2 : ℝ) := by
      rw [← Nat.cast_sub (Nat.choose_le_choose 2 (by omega))]; exact_mod_cast hle
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right _ _) hδ) hn1_pos
    rw [mul_sub, mul_div_cancel₀ _ hn1_pos.ne'] at hlt; ring_nf at h1 h2 hsub hlt hsumR; linarith
  · rw [max_eq_left hmax] at hle
    have h1 := two_mul_choose_two_real (2 * k - 1); push_cast [show 1 ≤ 2 * k by omega] at h1
    have hleR : (#Gu.edgeFinset : ℝ) ≤ ((2 * k - 1).choose 2 : ℝ) := by exact_mod_cast hle
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_left _ _) hδ) hn1_pos
    rw [mul_div_cancel₀ _ hn1_pos.ne'] at hlt; ring_nf at h1 hleR hlt hsumR; linarith

/-- Codegree threshold bound for `S_k`-covering (`Prop \ref{sk2}(i)`). -/
theorem coveringCodegThreshold_star_le {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (coveringCodegThreshold n (starHypergraph k) : ℝ) ≤
      max ((4 * (k : ℝ) ^ 2 - 6 * (k : ℝ) + 2) / ((n : ℝ) - 1))
        ((k : ℝ) - 2 - ((k : ℝ) ^ 2 - (n : ℝ) * (k : ℝ)) / ((n : ℝ) - 1)) := by
  by_cases hex : ∃ H : UniformHypergraph 3 (Fin n), ¬ HasCovering (starHypergraph k) H
  · obtain ⟨H, hno, hmin⟩ := exists_not_hasCovering_minCodegree_eq hex
    rw [← hmin]; by_contra hgt; push Not at hgt; rw [hasCovering_iff] at hno
    exact hno fun u ↦ (hasStarCenterCoveringAt_of_minCodegree_gt hk
      (by simpa using hn) (by simpa using hgt) u).hasCoveringAt
  · push Not at hex
    rw [Nat.eq_zero_of_le_zero (coveringCodegThreshold_le_of_forall fun H _ ↦ hex H), Nat.cast_zero]
    obtain ⟨hkR, hnR⟩ : (3 : ℝ) ≤ k ∧ (7 : ℝ) ≤ n := by constructor <;> exact_mod_cast (by omega)
    exact le_max_of_le_left (div_nonneg (by nlinarith) (by linarith))

/-- Degree threshold bound for `S_k`-covering (`Prop \ref{sk2}(ii)`). -/
theorem coveringDegThreshold_star_le {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k + 1 ≤ n) :
    coveringDegThreshold n (starHypergraph k) ≤
      max ((2 * k - 1).choose 2) ((n - 1).choose 2 - (n - k).choose 2) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  refine coveringDegThreshold_le_of_forall (by omega) fun H hδ ↦ hasCovering_iff.mpr fun u ↦
    (hasStarCenterCoveringAt_of_hasMatchingOfSize_linkGraph <|
      Classical.byContradiction fun hno ↦ ?_).hasCoveringAt
  have hle := erdosGallai_noMatching_card_edgeFinset_le (G := linkGraph H u) (by omega) hno
  have hcard_u : Fintype.card {x : Fin n // x ≠ u} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [hcard_u, show n - 1 - k + 1 = n - k by omega, card_edgeFinset_linkGraph_eq_degree] at hle
  have := H.minDegree_le_degree u; omega

end ErdosGallaiAndSk

end Papers.arxiv_2307_01647
