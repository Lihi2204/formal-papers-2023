module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Brewster, Kieka Mynhardt, Laura
   Teshima, "The Realizability of Theta Graphs as Reconfiguration Graphs of Minimum Independent
   Dominating Sets", arXiv:2305.17814, https://arxiv.org/abs/2305.17814. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LineGraph.Krausz
public import PaperLib.Combinatorics.SimpleGraph.LineGraph.VanRooijWilf
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import Papers.arxiv_2305_17814.Defs
public import Papers.arxiv_2305_17814.PreviousResults
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Line Graphs, Claw-Free Graphs, Complement Observations, and $\Theta\langle 1, 2, \ell\rangle$

This module formalizes Section 4 (Line Graphs and Claw-free Graphs), the opening observations of
Section 5 on complement representations, and the realizability of cycles and the family
$\Theta\langle 1, 2, \ell\rangle$ ($\ell \ge 3$):

- `iGraph_compl_iso_lineGraph_of_triangleFree`: for a finite connected triangle-free graph `F` of
  order at least 2, `Fᶜ` is well-covered with `i(Fᶜ) = α(Fᶜ) = 2` and `iGraph Fᶜ ≃g F.lineGraph`.
- `lem_c_lineK3`: for a finite connected graph `G` of order at least 4, `G.lineGraph` contains
  `diamondGraph` as an induced subgraph iff `G` contains a triangle.
- `thm_c_line`: a finite connected line graph `H` is an $i$-graph iff `H` is `diamondGraph`-free.
- `coro_c_clawfree`: a finite connected claw-free graph `H` is an $i$-graph iff `H` is
  `diamondGraph`-free.
- `obs_i_eq_two_counterexample` and `obs_c_i3`: counterexample (`pathGraph 3`) to the literal
  characterization without the no-universal-vertex condition, and the sharp repaired equivalence
  for finite graphs with no universal vertex.
- `obs_clique_four_no_iset` and `obs_clique_four_not_iset`: no 3-subset of a clique of size at
  least 4 in `Gᶜ` is an independent dominating set (or $i$-set when `i(G) = 3`) of `G`.
- `isIGraph_cycleGraph` and `lem_c_thet12k`: realizability of cycles `cycleGraph n` (`n ≥ 3`) and
  theta graphs `theta3 1 2 l` (`l ≥ 3`).

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2305_17814

open PaperLib PaperLib.SimpleGraph SimpleGraph

public section

variable {V W : Type*}

/-! ## Line Graphs of Triangle-Free Graphs and $i$-Graphs of Complements -/

private lemma exists_neighbor_of_connected_card_ge_two [Fintype W] {F : SimpleGraph W}
    (hconn : F.Connected) (hcard : 2 ≤ Fintype.card W) (v : W) :
    ∃ u : W, F.Adj v u := by
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact (hvw rfl).elim
  | @cons _ u _ hvu _ => exact ⟨u, hvu⟩

private lemma card_eq_two_of_isIndepDominatingSet_compl [Fintype W] {F : SimpleGraph W}
    (hconn : F.Connected) (htri : F.CliqueFree 3) (hcard : 2 ≤ Fintype.card W)
    {S : Finset W} (hS : Fᶜ.IsIndepDominatingSet (S : Set W)) : S.card = 2 := by
  have : Nonempty W := hconn.nonempty
  have hge2 : 2 ≤ S.card := by
    by_contra hlt
    push Not at hlt
    interval_cases hSc : S.card
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp hSc
      rw [hS0, Finset.coe_empty, SimpleGraph.isIndepDominatingSet_empty_iff] at hS
      exact hS.false (Classical.arbitrary W)
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hSc
      rw [Finset.coe_singleton, SimpleGraph.isIndepDominatingSet_singleton_iff] at hS
      obtain ⟨u, hvu⟩ := exists_neighbor_of_connected_card_ge_two hconn hcard v
      have hmem : u ∈ Fᶜ.closedNeighborSet v := by rw [hS]; trivial
      rw [SimpleGraph.mem_closedNeighborSet] at hmem
      rcases hmem with rfl | hadj
      · exact hvu.ne rfl
      · exact hadj.2 hvu
  have hle2 : S.card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
    have hScl : F.IsClique (S : Set W) :=
      (isIndepSet_compl_iff_isClique F _).mp hS.isIndepSet
    exact htri T ⟨hScl.subset (Finset.coe_subset.mpr hTS), hT3⟩
  omega

private lemma isIndepDominatingSet_compl_of_adj [DecidableEq W] {F : SimpleGraph W}
    (htri : F.CliqueFree 3) {a b : W} (hab : F.Adj a b) :
    Fᶜ.IsIndepDominatingSet (({a, b} : Finset W) : Set W) := by
  rw [isIndepDominatingSet_compl_iff_maximal_isClique, maximal_isClique_iff]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hab.symm
    · exact (hxy rfl).elim
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hv
    by_contra hall
    push Not at hall
    have hva : F.Adj v a := hall a (by simp)
    have hvb : F.Adj v b := hall b (by simp)
    refine htri {v, a, b} ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hva
      · exact hvb
      · exact hva.symm
      · exact (hxy rfl).elim
      · exact hab
      · exact hvb.symm
      · exact hab.symm
      · exact (hxy rfl).elim
    · rw [Finset.card_insert_of_notMem (by simp [hv.1, hv.2]), Finset.card_pair hab.ne]

private lemma card_sdiff_eq_one_iff_of_card_two [DecidableEq W] {A B : Finset W}
    (hA : A.card = 2) (hB : B.card = 2) :
    (A \ B).card = 1 ↔ A ≠ B ∧ ∃ v : W, v ∈ A ∧ v ∈ B := by
  have hsum := Finset.card_sdiff_add_card_inter A B
  constructor
  · intro hsdiff
    have hinter : (A ∩ B).card = 1 := by omega
    refine ⟨fun hEq ↦ by subst hEq; simp at hsdiff, ?_⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ B).card)
    exact ⟨v, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
  · rintro ⟨hne, v, hvA, hvB⟩
    have hinter_pos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvA, hvB⟩⟩
    have hinter_lt : (A ∩ B).card < 2 := by
      by_contra hge
      push Not at hge
      have hinter_le : (A ∩ B).card ≤ 2 := hA ▸ Finset.card_le_card Finset.inter_subset_left
      have hAB : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsub : A ⊆ B := hAB ▸ Finset.inter_subset_right
      exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    omega

/-- For a finite connected triangle-free graph `F` of order at least 2, `Fᶜ` is well-covered
with `i(Fᶜ) = α(Fᶜ) = 2` and its $i$-graph is isomorphic to the line graph of `F`. -/
theorem iGraph_compl_iso_lineGraph_of_triangleFree [Fintype W] {F : SimpleGraph W}
    (hconn : F.Connected) (htri : F.CliqueFree 3) (hcard : 2 ≤ Fintype.card W) :
    Nonempty (iGraph Fᶜ ≃g F.lineGraph) ∧
      Fᶜ.indepDominationNumber = 2 ∧ Fᶜ.indepNum = 2 := by
  classical
  have hi : Fᶜ.indepDominationNumber = 2 := by
    obtain ⟨S, hS, hSc⟩ := SimpleGraph.exists_isIndepDominatingSet_card_eq_indepDominationNumber Fᶜ
    exact hSc.symm.trans (card_eq_two_of_isIndepDominatingSet_compl hconn htri hcard hS)
  have halpha : Fᶜ.indepNum = 2 := by
    rw [← SimpleGraph.sSup_card_isIndepDominatingSet_eq_indepNum]
    have hset : {k | ∃ S : Finset W, Fᶜ.IsIndepDominatingSet (S : Set W) ∧ S.card = k} = {2} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨S, hS, rfl⟩
        exact card_eq_two_of_isIndepDominatingSet_compl hconn htri hcard hS
      · rintro rfl
        obtain ⟨S, hS, hSc⟩ :=
          SimpleGraph.exists_isIndepDominatingSet_card_eq_indepDominationNumber Fᶜ
        exact ⟨S, hS, hSc.trans hi⟩
    rw [hset, csSup_singleton]
  have hEdgeCard : ∀ e : F.edgeSet, (e : Sym2 W).toFinset.card = 2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : F.Adj a b := he
      have hEq : (s(a, b) : Sym2 W).toFinset = {a, b} := by
        ext v; simp [Sym2.mem_toFinset]
      rw [hEq, Finset.card_pair hab.ne]
  have hEdgeISet : ∀ e : F.edgeSet, Fᶜ.IsIndepDominatingSet ((e : Sym2 W).toFinset : Set W) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : F.Adj a b := he
      have hEq : (s(a, b) : Sym2 W).toFinset = {a, b} := by
        ext v; simp [Sym2.mem_toFinset]
      rw [hEq]
      exact isIndepDominatingSet_compl_of_adj htri hab
  let fromEdge : F.edgeSet → ISet Fᶜ :=
    fun e ↦ ⟨(e : Sym2 W).toFinset, hEdgeISet e, (hEdgeCard e).trans hi.symm⟩
  have hbij : Function.Bijective fromEdge := by
    refine ⟨fun e₁ e₂ hEq ↦ ?_, fun X ↦ ?_⟩
    · apply Subtype.ext
      apply Sym2.ext
      intro v
      have hv := Finset.ext_iff.mp (congrArg Subtype.val hEq) v
      simpa [fromEdge, Sym2.mem_toFinset] using hv
    · have hX2 : X.1.card = 2 := X.2.2.trans hi
      obtain ⟨a, b, hab, hXeq⟩ := Finset.card_eq_two.mp hX2
      have hadj : F.Adj a b := by
        have hcl : F.IsClique (X.1 : Set W) :=
          (isIndepSet_compl_iff_isClique F _).mp X.2.1.isIndepSet
        exact hcl (hXeq ▸ by simp) (hXeq ▸ by simp) hab
      refine ⟨⟨s(a, b), hadj⟩, Subtype.ext ?_⟩
      ext v
      simp [fromEdge, hXeq, Sym2.mem_toFinset]
  let iso : F.lineGraph ≃g iGraph Fᶜ := {
    toEquiv := Equiv.ofBijective fromEdge hbij
    map_rel_iff' := fun {e₁ e₂} ↦ by
      simp only [Equiv.ofBijective_apply, iGraph_adj]
      rw [slideAdj_iff_card_sdiff_one_of_isIndepDominatingSet (fromEdge e₁).2.1 (fromEdge e₂).2.1
        ((fromEdge e₁).2.2.trans (fromEdge e₂).2.2.symm)]
      rw [card_sdiff_eq_one_iff_of_card_two (hEdgeCard e₁) (hEdgeCard e₂)]
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      have hne_iff : (e₁ : Sym2 W).toFinset ≠ (e₂ : Sym2 W).toFinset ↔ e₁ ≠ e₂ :=
        ⟨fun h hEq ↦ h (congrArg (fun e : F.edgeSet ↦ (e : Sym2 W).toFinset) hEq),
         fun h hEq ↦ h (hbij.1 (Subtype.ext hEq))⟩
      constructor
      · rintro ⟨hne, v, hv1, hv2⟩
        exact ⟨hne_iff.mp hne, v, Sym2.mem_toFinset.mp hv1, Sym2.mem_toFinset.mp hv2⟩
      · rintro ⟨hne, v, hv1, hv2⟩
        exact ⟨hne_iff.mpr hne, v, Sym2.mem_toFinset.mpr hv1, Sym2.mem_toFinset.mpr hv2⟩
  }
  exact ⟨⟨iso.symm⟩, hi, halpha⟩

/-! ## Induced Diamonds in Line Graphs -/

private lemma exists_adj_out_of_finset {G : SimpleGraph V} {T : Finset V}
    {x a : V} (hx : x ∉ T) (ha : a ∈ T) (p : G.Walk x a) :
    ∃ u ∈ T, ∃ d : V, d ∉ T ∧ G.Adj u d := by
  induction p with
  | nil => exact (hx ha).elim
  | @cons v w z hvw q ih =>
    by_cases hw : w ∈ T
    · exact ⟨w, hw, v, hx, hvw.symm⟩
    · exact ih hw ha

private lemma diamond_embeds_lineGraph_of_paw {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (had : G.Adj a d)
    (hdb : d ≠ b) (hdc : d ≠ c) :
    Nonempty (diamondGraph ↪g G.lineGraph) := by
  let e0 : G.edgeSet := ⟨s(b, c), hbc⟩
  let e1 : G.edgeSet := ⟨s(a, b), hab⟩
  let e2 : G.edgeSet := ⟨s(a, c), hac⟩
  let e3 : G.edgeSet := ⟨s(a, d), had⟩
  let f : Fin 4 → G.edgeSet := ![e0, e1, e2, e3]
  have h01 : e0 ≠ e1 := fun h ↦ by
    have hval : (s(b, c) : Sym2 V) = s(a, b) := congrArg Subtype.val h
    have : a ∈ (s(b, c) : Sym2 V) := hval ▸ by simp
    simp only [Sym2.mem_iff] at this
    rcases this with rfl | rfl <;> first | exact hab.ne rfl | exact hac.ne rfl
  have h02 : e0 ≠ e2 := fun h ↦ by
    have hval : (s(b, c) : Sym2 V) = s(a, c) := congrArg Subtype.val h
    have : a ∈ (s(b, c) : Sym2 V) := hval ▸ by simp
    simp only [Sym2.mem_iff] at this
    rcases this with rfl | rfl <;> first | exact hab.ne rfl | exact hac.ne rfl
  have h03 : e0 ≠ e3 := fun h ↦ by
    have hval : (s(b, c) : Sym2 V) = s(a, d) := congrArg Subtype.val h
    have : a ∈ (s(b, c) : Sym2 V) := hval ▸ by simp
    simp only [Sym2.mem_iff] at this
    rcases this with rfl | rfl <;> first | exact hab.ne rfl | exact hac.ne rfl
  have h12 : e1 ≠ e2 := fun h ↦ by
    have hval : (s(a, b) : Sym2 V) = s(a, c) := congrArg Subtype.val h
    have : b ∈ (s(a, c) : Sym2 V) := hval ▸ by simp
    simp only [Sym2.mem_iff] at this
    rcases this with rfl | rfl <;> first | exact hab.ne rfl | exact hbc.ne rfl
  have h13 : e1 ≠ e3 := fun h ↦ by
    have hval : (s(a, b) : Sym2 V) = s(a, d) := congrArg Subtype.val h
    have : d ∈ (s(a, b) : Sym2 V) := hval.symm ▸ by simp
    simp only [Sym2.mem_iff] at this
    rcases this with rfl | rfl <;> first | exact had.ne rfl | exact hdb rfl
  have h23 : e2 ≠ e3 := fun h ↦ by
    have hval : (s(a, c) : Sym2 V) = s(a, d) := congrArg Subtype.val h
    have : d ∈ (s(a, c) : Sym2 V) := hval.symm ▸ by simp
    simp only [Sym2.mem_iff] at this
    rcases this with rfl | rfl <;> first | exact had.ne rfl | exact hdc rfl
  have ha01 : G.lineGraph.Adj e0 e1 :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h01, b, by simp [e0], by simp [e1]⟩
  have ha02 : G.lineGraph.Adj e0 e2 :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h02, c, by simp [e0], by simp [e2]⟩
  have ha12 : G.lineGraph.Adj e1 e2 :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h12, a, by simp [e1], by simp [e2]⟩
  have ha13 : G.lineGraph.Adj e1 e3 :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h13, a, by simp [e1], by simp [e3]⟩
  have ha23 : G.lineGraph.Adj e2 e3 :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h23, a, by simp [e2], by simp [e3]⟩
  have hnot03 : ¬ G.lineGraph.Adj e0 e3 := by
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    rintro ⟨_, v, hv0, hv3⟩
    simp only [e0, e3, Sym2.mem_iff] at hv0 hv3
    rcases hv0 with rfl | rfl <;> rcases hv3 with h | h
    · exact hab.ne h.symm
    · exact hdb h.symm
    · exact hac.ne h.symm
    · exact hdc h.symm
  have hnot30 : ¬ G.lineGraph.Adj e3 e0 := fun h ↦ hnot03 h.symm
  have hinj : Function.Injective f := SimpleGraph.fin4_vec_inj h01 h02 h03 h12 h13 h23
  refine ⟨{
    toFun := f
    inj' := hinj
    map_rel_iff' := fun {i j} ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [f, diamondGraph_adj, ha01, ha01.symm, ha02, ha02.symm, ha12, ha12.symm,
          ha13, ha13.symm, ha23, ha23.symm, hnot03, hnot30]
  }⟩

private lemma sym2_eq_of_mem_of_mem {a b : V} {e : Sym2 V} (hab : a ≠ b)
    (ha : a ∈ e) (hb : b ∈ e) : e = s(a, b) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hab rfl).elim

private lemma exists_other_of_mem_edge {G : SimpleGraph V} {e : G.edgeSet} {a : V}
    (ha : a ∈ (e : Sym2 V)) : ∃ b : V, G.Adj a b ∧ (e : Sym2 V) = s(a, b) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at ha
    rcases ha with rfl | rfl
    · exact ⟨y, he, rfl⟩
    · exact ⟨x, he.symm, Sym2.eq_swap⟩

private lemma not_cliqueFree_three_of_diamond_lineGraph {G : SimpleGraph V}
    (f : diamondGraph ↪g G.lineGraph) : ¬ G.CliqueFree 3 := by
  classical
  let e0 := f 0; let e1 := f 1; let e2 := f 2; let e3 := f 3
  have h12 : G.lineGraph.Adj e1 e2 := f.map_rel_iff.mpr (by decide)
  have h01 : G.lineGraph.Adj e0 e1 := f.map_rel_iff.mpr (by decide)
  have h02 : G.lineGraph.Adj e0 e2 := f.map_rel_iff.mpr (by decide)
  have h31 : G.lineGraph.Adj e3 e1 := f.map_rel_iff.mpr (by decide)
  have h32 : G.lineGraph.Adj e3 e2 := f.map_rel_iff.mpr (by decide)
  have h03_ne : e0 ≠ e3 := fun h ↦ (by decide : (0 : Fin 4) ≠ 3) (f.injective h)
  have hnot03 : ¬ G.lineGraph.Adj e0 e3 := fun h ↦
    (by decide : ¬ diamondGraph.Adj 0 3) (f.map_rel_iff.mp h)
  obtain ⟨hne12, a, ha1, ha2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h12
  obtain ⟨b, hab, he1⟩ := exists_other_of_mem_edge ha1
  obtain ⟨c, hac, he2⟩ := exists_other_of_mem_edge ha2
  have hbc_ne : b ≠ c := fun h ↦ hne12 (Subtype.ext (by rw [he1, he2, h]))
  have hmk : ∀ e : G.edgeSet, a ∉ (e : Sym2 V) →
      G.lineGraph.Adj e e1 → G.lineGraph.Adj e e2 → G.Adj b c := by
    intro e hae he_1 he_2
    obtain ⟨_, v1, hv1e, hv11⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp he_1
    obtain ⟨_, v2, hv2e, hv22⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp he_2
    rw [he1, Sym2.mem_iff] at hv11
    rw [he2, Sym2.mem_iff] at hv22
    have hb : b ∈ (e : Sym2 V) := by
      rcases hv11 with rfl | rfl
      · exact (hae hv1e).elim
      · exact hv1e
    have hc : c ∈ (e : Sym2 V) := by
      rcases hv22 with rfl | rfl
      · exact (hae hv2e).elim
      · exact hv2e
    have he_eq : (e : Sym2 V) = s(b, c) := sym2_eq_of_mem_of_mem hbc_ne hb hc
    have hmem : (e : Sym2 V) ∈ G.edgeSet := e.2
    rw [he_eq] at hmem
    exact hmem
  have hbc : G.Adj b c := by
    by_cases ha0 : a ∈ (e0 : Sym2 V)
    · have ha3 : a ∉ (e3 : Sym2 V) := fun ha3 ↦
        hnot03 (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h03_ne, a, ha0, ha3⟩)
      exact hmk e3 ha3 h31 h32
    · exact hmk e0 ha0 h01 h02
  intro hcf
  refine hcf {a, b, c} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  · rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]), Finset.card_pair hbc_ne]

/-- The line graph of a finite connected graph `G` of order at least 4 contains `diamondGraph`
as an induced subgraph if and only if `G` contains a triangle. -/
theorem lem_c_lineK3 [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 4 ≤ Fintype.card V) :
    ¬ G.lineGraph.IsInducedSubgraphFree diamondGraph ↔ ¬ G.CliqueFree 3 := by
  classical
  rw [SimpleGraph.isInducedSubgraphFree_iff, not_isEmpty_iff]
  constructor
  · rintro ⟨f⟩
    exact not_cliqueFree_three_of_diamond_lineGraph f
  · intro hnotcf
    rw [SimpleGraph.CliqueFree] at hnotcf
    push Not at hnotcf
    obtain ⟨T, hTcl, hT3⟩ := hnotcf
    obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩ := Finset.card_eq_three.mp hT3
    have hab : G.Adj a b := hTcl (by simp) (by simp) hab_ne
    have hac : G.Adj a c := hTcl (by simp) (by simp) hac_ne
    have hbc : G.Adj b c := hTcl (by simp) (by simp) hbc_ne
    have hex : ∃ x : V, x ∉ ({a, b, c} : Finset V) := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {a, b, c} := fun x _ ↦ hall x
      have hle : Fintype.card V ≤ ({a, b, c} : Finset V).card := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc_ne] at hle
      omega
    obtain ⟨x, hx⟩ := hex
    obtain ⟨p⟩ := hconn x a
    obtain ⟨u, huT, d, hdT, hud⟩ := exists_adj_out_of_finset hx (by simp) p
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huT hdT
    rcases huT with rfl | rfl | rfl
    · exact diamond_embeds_lineGraph_of_paw hab hac hbc hud hdT.2.1 hdT.2.2
    · exact diamond_embeds_lineGraph_of_paw hab.symm hbc hac hud hdT.1 hdT.2.2
    · exact diamond_embeds_lineGraph_of_paw hac.symm hbc.symm hab hud hdT.1 hdT.2.1

/-! ## Realizability of Connected Line Graphs and Claw-Free Graphs -/

private lemma isInducedSubgraphFree_diamond_of_isIGraph {H : SimpleGraph V} (hH : IsIGraph H) :
    H.IsInducedSubgraphFree diamondGraph := by
  rw [SimpleGraph.isInducedSubgraphFree_iff]
  exact ⟨fun f ↦ coro_i_notInduced not_isIGraph_diamond ⟨f⟩ hH⟩

private noncomputable def lineGraphIsoInduceNonIsolated (F : SimpleGraph W) :
    (F.induce {w : W | (F.neighborSet w).Nonempty}).lineGraph ≃g F.lineGraph := by
  let S : Set W := {w : W | (F.neighborSet w).Nonempty}
  let F' := F.induce S
  let toF : F'.edgeSet → F.edgeSet := fun e ↦
    ⟨Sym2.map Subtype.val e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v => exact he⟩
  have hmem_map : ∀ (e : F'.edgeSet) (w : W),
      w ∈ (toF e : Sym2 W) ↔ ∃ hw : w ∈ S, (⟨w, hw⟩ : S) ∈ (e : Sym2 S) := by
    intro e w
    simp only [toF, Sym2.mem_map]
    constructor
    · rintro ⟨⟨u, hu⟩, hue, rfl⟩
      exact ⟨hu, hue⟩
    · rintro ⟨hw, hwe⟩
      exact ⟨⟨w, hw⟩, hwe, rfl⟩
  have hbij : Function.Bijective toF := by
    refine ⟨fun e₁ e₂ hEq ↦ ?_, fun e ↦ ?_⟩
    · apply Subtype.ext
      apply Sym2.ext
      intro u
      have hEqVal : u.1 ∈ (toF e₁ : Sym2 W) ↔ u.1 ∈ (toF e₂ : Sym2 W) := by
        rw [congrArg Subtype.val hEq]
      have hv := (hmem_map e₁ u.1).symm.trans (hEqVal.trans (hmem_map e₂ u.1))
      simpa [u.2] using hv
    · rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : F.Adj a b := he
        have ha : a ∈ S := ⟨b, hab⟩
        have hb : b ∈ S := ⟨a, hab.symm⟩
        exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab⟩, Subtype.ext rfl⟩
  exact {
    toEquiv := Equiv.ofBijective toF hbij
    map_rel_iff' := fun {e₁ e₂} ↦ by
      simp only [Equiv.ofBijective_apply, SimpleGraph.lineGraph_adj_iff_exists]
      have hne_iff : toF e₁ ≠ toF e₂ ↔ e₁ ≠ e₂ :=
        ⟨fun h hEq ↦ h (congrArg toF hEq), fun h hEq ↦ h (hbij.1 hEq)⟩
      refine Iff.and hne_iff ⟨?_, ?_⟩
      · rintro ⟨w, hw1, hw2⟩
        obtain ⟨hw, h1⟩ := (hmem_map e₁ w).mp hw1
        obtain ⟨_, h2⟩ := (hmem_map e₂ w).mp hw2
        exact ⟨⟨w, hw⟩, h1, h2⟩
      · rintro ⟨u, hu1, hu2⟩
        exact ⟨u.1, (hmem_map e₁ u.1).mpr ⟨u.2, hu1⟩, (hmem_map e₂ u.1).mpr ⟨u.2, hu2⟩⟩
  }

/-- A finite connected line graph is an $i$-graph if and only if it is `diamondGraph`-free. -/
theorem thm_c_line [Finite V] {H : SimpleGraph V} (hconn : H.Connected)
    (hLine : PaperLib.SimpleGraph.IsLineGraph H) :
    IsIGraph H ↔ H.IsInducedSubgraphFree diamondGraph := by
  classical
  refine ⟨isInducedSubgraphFree_diamond_of_isIGraph, fun hDiaFree ↦ ?_⟩
  by_cases htop : H = ⊤
  · subst htop
    have : Nonempty V := hconn.nonempty
    exact isIGraph_top
  · have hnonadj : ∃ x y : V, x ≠ y ∧ ¬ H.Adj x y := by
      by_contra hall
      push Not at hall
      apply htop
      ext x y
      simp only [SimpleGraph.top_adj]
      exact ⟨fun h ↦ h.ne, fun hxy ↦ hall x y hxy⟩
    obtain ⟨x, y, hxy, hnotadj⟩ := hnonadj
    obtain ⟨W, F, ⟨e⟩⟩ := (SimpleGraph.isLineGraph_iff H).mp hLine
    let S : Set W := {w : W | (F.neighborSet w).Nonempty}
    let F' := F.induce S
    let e' : H ≃g F'.lineGraph := e.trans (lineGraphIsoInduceNonIsolated F).symm
    have hfinEdge : Finite F.edgeSet := Finite.of_equiv V e.toEquiv
    have hSfin : S.Finite := by
      have hsub : S ⊆ ⋃ ed : F.edgeSet, {w : W | w ∈ (ed : Sym2 W)} := by
        intro w ⟨u, hwu⟩
        exact Set.mem_iUnion.mpr ⟨⟨s(w, u), hwu⟩, by simp⟩
      refine (Set.finite_iUnion fun ed : F.edgeSet ↦ ?_).subset hsub
      rcases ed with ⟨ed, _⟩
      induction ed using Sym2.ind with
      | _ a b =>
        have hEq : {w : W | w ∈ (s(a, b) : Sym2 W)} = {a, b} := by
          ext w; simp [Sym2.mem_iff]
        rw [hEq]
        exact Set.toFinite _
    have : Fintype S := hSfin.fintype
    have hnoiso : ∀ u : S, (F'.neighborSet u).Nonempty := by
      rintro ⟨w, ⟨u, hwu⟩⟩
      exact ⟨⟨u, ⟨w, hwu.symm⟩⟩, hwu⟩
    have hLineConn : F'.lineGraph.Connected := by
      have : Nonempty F'.edgeSet := ⟨e' x⟩
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨p⟩ := hconn (e'.symm a) (e'.symm b)
      exact ⟨(p.map e'.toHom).copy (e'.apply_symm_apply a) (e'.apply_symm_apply b)⟩
    have hF'conn : F'.Connected := by
      have : Nonempty S := by
        rcases e' x with ⟨ed, _⟩
        induction ed using Sym2.ind with
        | _ a _ => exact ⟨a⟩
      have heqv := SimpleGraph.ConnectedComponent.lineGraphEquiv F' hnoiso
      refine ⟨fun a b ↦ ?_⟩
      rw [← SimpleGraph.ConnectedComponent.eq]
      apply heqv.injective
      obtain ⟨u, hu⟩ := (heqv (F'.connectedComponentMk a)).exists_rep
      obtain ⟨v, hv⟩ := (heqv (F'.connectedComponentMk b)).exists_rep
      rw [← hu, ← hv]
      exact Quot.sound (hLineConn u v)
    have hcard4 : 4 ≤ Fintype.card S := by
      have hne12 : e' x ≠ e' y := fun h ↦ hxy (e'.injective h)
      have hnotLine : ¬ F'.lineGraph.Adj (e' x) (e' y) := fun h ↦
        hnotadj (e'.map_rel_iff.mp h)
      have hdisj : ∀ w : S, ¬ (w ∈ (e' x : Sym2 S) ∧ w ∈ (e' y : Sym2 S)) := fun w hw ↦
        hnotLine (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne12, w, hw.1, hw.2⟩)
      rcases h1 : e' x with ⟨ed1, hed1⟩
      rcases h2 : e' y with ⟨ed2, hed2⟩
      induction ed1 using Sym2.ind with
      | _ a b =>
        induction ed2 using Sym2.ind with
        | _ c d =>
          have hab : a ≠ b := fun h ↦ hed1.ne (congrArg Subtype.val h)
          have hcd : c ≠ d := fun h ↦ hed2.ne (congrArg Subtype.val h)
          have hac : a ≠ c := fun h ↦ hdisj a ⟨by simp [h1], by simp [h2, h]⟩
          have had : a ≠ d := fun h ↦ hdisj a ⟨by simp [h1], by simp [h2, h]⟩
          have hbc : b ≠ c := fun h ↦ hdisj b ⟨by simp [h1], by simp [h2, h]⟩
          have hbd : b ≠ d := fun h ↦ hdisj b ⟨by simp [h1], by simp [h2, h]⟩
          have h4 : ({a, b, c, d} : Finset S).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
              Finset.card_insert_of_notMem (by simp [hbc, hbd]),
              Finset.card_pair hcd]
          exact h4 ▸ Finset.card_le_univ _
    have hF'DiaFree : F'.lineGraph.IsInducedSubgraphFree diamondGraph :=
      (e'.isInducedSubgraphFree_iff_left diamondGraph).mp hDiaFree
    have hF'tri : F'.CliqueFree 3 := by
      by_contra hnot
      exact (lem_c_lineK3 hF'conn hcard4).mpr hnot hF'DiaFree
    obtain ⟨⟨isoIG⟩, _⟩ :=
      iGraph_compl_iso_lineGraph_of_triangleFree hF'conn hF'tri (by omega)
    exact isIGraph_of_finite_seed F'ᶜ (e'.trans isoIG.symm)

/-- A finite connected claw-free graph is an $i$-graph if and only if it is
`diamondGraph`-free. -/
theorem coro_c_clawfree [Finite V] {H : SimpleGraph V} (hconn : H.Connected)
    (hClaw : H.IsClawFree) :
    IsIGraph H ↔ H.IsInducedSubgraphFree diamondGraph := by
  refine ⟨isInducedSubgraphFree_diamond_of_isIGraph, fun hDiaFree ↦ ?_⟩
  have hVRW : PaperLib.SimpleGraph.IsVanRooijWilf H := by
    rw [SimpleGraph.isVanRooijWilf_iff]
    refine ⟨hClaw, fun a b c d habc habd hcd ↦ ?_⟩
    by_contra hnotcd
    have hnotdc : ¬ H.Adj d c := fun h ↦ hnotcd h.symm
    have h1 := (SimpleGraph.isOddTriangleTriple_iff H a b c).mp habc
    have h2 := (SimpleGraph.isOddTriangleTriple_iff H a b d).mp habd
    have hab : H.Adj a b := h1.1
    have hac : H.Adj a c := h1.2.1
    have hbc : H.Adj b c := h1.2.2.1
    have had : H.Adj a d := h2.2.1
    have hbd : H.Adj b d := h2.2.2.1
    let f : Fin 4 → V := ![c, a, b, d]
    have hinj : Function.Injective f :=
      SimpleGraph.fin4_vec_inj hac.ne.symm hbc.ne.symm hcd hab.ne had.ne hbd.ne
    have hemb : diamondGraph ↪g H := {
      toFun := f
      inj' := hinj
      map_rel_iff' := fun {i j} ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [f, diamondGraph_adj, hab, hab.symm, hac, hac.symm, hbc, hbc.symm,
            had, had.symm, hbd, hbd.symm, hnotcd, hnotdc]
    }
    exact (SimpleGraph.isInducedSubgraphFree_iff H diamondGraph).mp hDiaFree |>.false hemb
  have hLine : PaperLib.SimpleGraph.IsLineGraph H :=
    (SimpleGraph.isLineGraph_iff_isVanRooijWilf H).mpr hVRW
  exact (thm_c_line hconn hLine).mpr hDiaFree

/-! ## Opening Complement Observations -/

/-- Counterexample showing that the literal characterization of `i(G) = 2` without excluding
universal vertices fails: `(pathGraph 3)ᶜ` has an edge `0 ~ 2` lying on no triangle, yet
`i(pathGraph 3) = 1 ≠ 2`. -/
theorem obs_i_eq_two_counterexample :
    (pathGraph 3)ᶜ.Adj 0 2 ∧
    (∀ w : Fin 3, ¬ ((pathGraph 3)ᶜ.Adj 0 w ∧ (pathGraph 3)ᶜ.Adj 2 w)) ∧
    (pathGraph 3).indepDominationNumber = 1 ∧
    (pathGraph 3).indepDominationNumber ≠ 2 := by
  have hi := SimpleGraph.indepDominationNumber_lt_indepNum_pathGraph_three.1
  refine ⟨by decide, by decide, hi, by omega⟩

/-- Sharp characterization of `i(G) = 2` for finite graphs with no universal vertex:
`i(G) = 2` if and only if `Gᶜ` has an edge that does not lie on any triangle. -/
theorem obs_c_i3 [Finite V] {G : SimpleGraph V}
    (hnouniv : ∀ v : V, ∃ u : V, u ≠ v ∧ ¬ G.Adj v u) :
    G.indepDominationNumber = 2 ↔
      ∃ u v : V, Gᶜ.Adj u v ∧ ∀ w : V, ¬ (Gᶜ.Adj u w ∧ Gᶜ.Adj v w) := by
  classical
  constructor
  · intro hi
    obtain ⟨X, hX, hXc⟩ := SimpleGraph.exists_isIndepDominatingSet_card_eq_indepDominationNumber G
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hXc.trans hi)
    have hnotuv : ¬ G.Adj u v := hX.isIndepSet (by simp) (by simp) huv
    refine ⟨u, v, ⟨huv, hnotuv⟩, fun w ⟨huw, hvw⟩ ↦ ?_⟩
    have hwX : w ∉ (({u, v} : Finset V) : Set V) := by
      simp [huw.ne.symm, hvw.ne.symm]
    obtain ⟨x, hx, hwx⟩ := (SimpleGraph.isDominatingSet_iff G _).mp hX.isDominatingSet w hwX
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact huw.2 hwx.symm
    · exact hvw.2 hwx.symm
  · rintro ⟨u, v, huv, hnotri⟩
    have hX : G.IsIndepDominatingSet (({u, v} : Finset V) : Set V) := by
      rw [SimpleGraph.isIndepDominatingSet_iff, SimpleGraph.isDominatingSet_iff]
      refine ⟨?_, fun w hw ↦ ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact huv.2
        · exact fun h ↦ huv.2 h.symm
        · exact (hxy rfl).elim
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at hw
        by_cases hwu : G.Adj w u
        · exact ⟨u, by simp, hwu⟩
        · have huw_c : Gᶜ.Adj u w := ⟨Ne.symm hw.1, fun h ↦ hwu h.symm⟩
          have hnot_vw_c : ¬ Gᶜ.Adj v w := fun h ↦ hnotri w ⟨huw_c, h⟩
          have hwv : G.Adj w v := by
            by_contra hnot
            exact hnot_vw_c ⟨Ne.symm hw.2, fun h ↦ hnot h.symm⟩
          exact ⟨v, by simp, hwv⟩
    apply le_antisymm
    · calc G.indepDominationNumber
          ≤ ({u, v} : Finset V).card :=
            SimpleGraph.indepDominationNumber_le_of_isIndepDominatingSet hX
        _ = 2 := Finset.card_pair huv.ne
    · rw [SimpleGraph.le_indepDominationNumber_iff]
      intro S hS
      by_contra hlt
      push Not at hlt
      interval_cases hSc : S.card
      · have hS0 : S = ∅ := Finset.card_eq_zero.mp hSc
        rw [hS0, Finset.coe_empty, SimpleGraph.isIndepDominatingSet_empty_iff] at hS
        exact hS.false u
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hSc
        rw [Finset.coe_singleton, SimpleGraph.isIndepDominatingSet_singleton_iff] at hS
        obtain ⟨y, hyx, hnotxy⟩ := hnouniv x
        have hmem : y ∈ G.closedNeighborSet x := by rw [hS]; trivial
        rw [SimpleGraph.mem_closedNeighborSet] at hmem
        rcases hmem with rfl | hadj
        · exact hyx rfl
        · exact hnotxy hadj

/-- No 3-subset of a clique of size at least 4 in `Gᶜ` is an independent dominating set of `G`. -/
theorem obs_clique_four_no_iset {G : SimpleGraph V} {S : Finset V}
    (hS4 : 4 ≤ S.card) (hScl : Gᶜ.IsClique (S : Set V))
    {T : Finset V} (hTS : T ⊆ S) (hT3 : T.card = 3) :
    ¬ G.IsIndepDominatingSet (T : Set V) := by
  classical
  intro hT
  have hlt : T.card < S.card := by omega
  obtain ⟨x, hxS, hxT⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨hTS, fun hEq ↦ by subst hEq; omega⟩)
  obtain ⟨y, hyT, hxy⟩ := (SimpleGraph.isDominatingSet_iff G _).mp hT.isDominatingSet x hxT
  have hyS : y ∈ S := hTS hyT
  have hne : x ≠ y := fun h ↦ hxT (h ▸ hyT)
  exact (hScl hxS hyS hne).2 hxy

/-- When `i(G) = 3`, no $i$-set of `G` is contained in a clique of size at least 4 in `Gᶜ`. -/
theorem obs_clique_four_not_iset {G : SimpleGraph V} (hi : G.indepDominationNumber = 3)
    {S : Finset V} (hS4 : 4 ≤ S.card) (hScl : Gᶜ.IsClique (S : Set V))
    (X : ISet G) : ¬ X.1 ⊆ S :=
  fun hsub ↦ obs_clique_four_no_iset hS4 hScl hsub (X.2.2.trans hi) X.2.1

/-! ## Realizability of Cycles and $\Theta\langle 1, 2, \ell\rangle$ -/

private lemma connected_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  exact SimpleGraph.connected_cycleGraph_add_one

private lemma isClawFree_cycleGraph (n : ℕ) : (cycleGraph n).IsClawFree := by
  rw [SimpleGraph.isClawFree_iff]
  intro v t hsub ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have ha : (cycleGraph n).Adj v a := hsub (by simp)
  have hb : (cycleGraph n).Adj v b := hsub (by simp)
  have hc : (cycleGraph n).Adj v c := hsub (by simp)
  rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj ha hb hc with h | h | h
  · exact hab h
  · exact hbc h
  · exact hac h.symm

private lemma isInducedSubgraphFree_diamond_cycleGraph (n : ℕ) :
    (cycleGraph n).IsInducedSubgraphFree diamondGraph := by
  rw [SimpleGraph.isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have h0 : (cycleGraph n).Adj (f 1) (f 0) := f.map_rel_iff.mpr (by decide)
  have h2 : (cycleGraph n).Adj (f 1) (f 2) := f.map_rel_iff.mpr (by decide)
  have h3 : (cycleGraph n).Adj (f 1) (f 3) := f.map_rel_iff.mpr (by decide)
  rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj h0 h2 h3 with h | h | h
  · exact (by decide : (0 : Fin 4) ≠ 2) (f.injective h)
  · exact (by decide : (2 : Fin 4) ≠ 3) (f.injective h)
  · exact (by decide : (3 : Fin 4) ≠ 0) (f.injective h)

/-- Every cycle graph `cycleGraph n` with `n ≥ 3` is an $i$-graph. -/
theorem isIGraph_cycleGraph {n : ℕ} (hn : 3 ≤ n) : IsIGraph (cycleGraph n) :=
  (coro_c_clawfree (connected_cycleGraph hn) (isClawFree_cycleGraph n)).mpr
    (isInducedSubgraphFree_diamond_cycleGraph n)

private lemma cycleGraph_adj_iff_val {n : ℕ} (hn : 4 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
      (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨ (u.1 = 0 ∧ v.1 = n - 1) ∨ (v.1 = 0 ∧ u.1 = n - 1)) := by
  have : NeZero n := ⟨by omega⟩
  have hadd : ∀ a b : Fin n, b = a + 1 ↔ (a.1 + 1 = b.1 ∨ (a.1 = n - 1 ∧ b.1 = 0)) := by
    intro a b
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one']
    have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    by_cases ha : a.1 + 1 < n
    · rw [Nat.mod_eq_of_lt ha]
      omega
    · have ha' : a.1 + 1 = n := by omega
      rw [ha', Nat.mod_self]
      omega
  constructor
  · intro hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
    · rcases (hadd u v).mp h with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · rcases (hadd v u).mp h with h1 | ⟨h1, h2⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
  · rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hv : v = u + 1 := (hadd u v).mpr (Or.inl h)
      rw [hv]
      exact TauCeti.cycleGraph_adj_add_one (by omega) u
    · have hu : u = v + 1 := (hadd v u).mpr (Or.inl h)
      rw [hu]
      exact (TauCeti.cycleGraph_adj_add_one (by omega) v).symm
    · have hu : u = v + 1 := (hadd v u).mpr (Or.inr ⟨h2, h1⟩)
      rw [hu]
      exact (TauCeti.cycleGraph_adj_add_one (by omega) v).symm
    · have hv : v = u + 1 := (hadd u v).mpr (Or.inr ⟨h2, h1⟩)
      rw [hv]
      exact TauCeti.cycleGraph_adj_add_one (by omega) u

private def addVertexCycleToTheta12l {l : ℕ} (hl : 3 ≤ l) :
    Option (Fin (l + 1)) → Fin 2 ⊕ Σ e : Fin 3, Fin ((![1, 2, l] : Fin 3 → ℕ) e - 1)
  | none => Sum.inr ⟨1, ⟨0, show 0 < 2 - 1 by omega⟩⟩
  | some ⟨0, _⟩ => Sum.inl 1
  | some ⟨1, _⟩ => Sum.inl 0
  | some ⟨k + 2, hk⟩ => Sum.inr ⟨2, ⟨k, show k < l - 1 by omega⟩⟩

private def addVertexCycleFromTheta12l {l : ℕ} (hl : 3 ≤ l) :
    (Fin 2 ⊕ Σ e : Fin 3, Fin ((![1, 2, l] : Fin 3 → ℕ) e - 1)) → Option (Fin (l + 1))
  | Sum.inl 0 => some ⟨1, by omega⟩
  | Sum.inl 1 => some ⟨0, by omega⟩
  | Sum.inr ⟨0, i⟩ => Fin.elim0 i
  | Sum.inr ⟨1, _⟩ => none
  | Sum.inr ⟨2, ⟨k, hk⟩⟩ => some ⟨k + 2, by
      have hk' : k < l - 1 := hk
      omega⟩

private def addVertexCycleIsoTheta12l {l : ℕ} (hl : 3 ≤ l) :
    addVertexAdjTo (cycleGraph (l + 1)) ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (l + 1))) ≃g
      theta3 1 2 l where
  toFun := addVertexCycleToTheta12l hl
  invFun := addVertexCycleFromTheta12l hl
  left_inv := by
    rintro (_ | ⟨k, hk⟩)
    · rfl
    · match k with
      | 0 => rfl
      | 1 => rfl
      | k + 2 => rfl
  right_inv := by
    rintro (b | ⟨e, i⟩)
    · fin_cases b <;> rfl
    · fin_cases e
      · exact Fin.elim0 i
      · fin_cases i; rfl
      · rcases i with ⟨k, hk⟩; rfl
  map_rel_iff' := by
    have hn4 : 4 ≤ l + 1 := by omega
    have hex1 : ∃ e : Fin 3, (![1, 2, l] : Fin 3 → ℕ) e = 1 := ⟨0, rfl⟩
    rintro (_ | ⟨j, hj⟩) (_ | ⟨k, hk⟩)
    · simp only [Equiv.coe_fn_mk, addVertexCycleToTheta12l, addVertexAdjTo_adj_none_none,
        thetaGraph_adj_inr_inr]
      decide
    · match k with
      | 0 =>
        simp only [Equiv.coe_fn_mk, addVertexCycleToTheta12l, addVertexAdjTo_adj_none_some,
          thetaGraph_adj_inr_inl, Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
        right
        exact ⟨trivial, rfl⟩
      | 1 =>
        simp only [Equiv.coe_fn_mk, addVertexCycleToTheta12l, addVertexAdjTo_adj_none_some,
          thetaGraph_adj_inr_inl, Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
        left
        exact ⟨trivial, trivial⟩
      | k + 2 =>
        simp only [Equiv.coe_fn_mk, addVertexCycleToTheta12l, addVertexAdjTo_adj_none_some,
          thetaGraph_adj_inr_inr, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨h12, _⟩; exact ((by decide : (1 : Fin 3) ≠ 2) (Fin.ext h12)).elim
        · rintro (h | h) <;> omega
    · match j with
      | 0 =>
        simp only [Equiv.coe_fn_mk, addVertexCycleToTheta12l, addVertexAdjTo_adj_some_none,
          thetaGraph_adj_inl_inr, Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
        right
        exact ⟨trivial, rfl⟩
      | 1 =>
        simp only [Equiv.coe_fn_mk, addVertexCycleToTheta12l, addVertexAdjTo_adj_some_none,
          thetaGraph_adj_inl_inr, Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
        left
        exact ⟨trivial, trivial⟩
      | j + 2 =>
        simp only [Equiv.coe_fn_mk, addVertexCycleToTheta12l, addVertexAdjTo_adj_some_none,
          thetaGraph_adj_inr_inr, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨h21, _⟩; exact ((by decide : (2 : Fin 3) ≠ 1) (Fin.ext h21)).elim
        · rintro (h | h) <;> omega
    · simp only [Equiv.coe_fn_mk, addVertexAdjTo_adj_some_some]
      rw [cycleGraph_adj_iff_val hn4]
      match j, k with
      | 0, 0 =>
        simp only [addVertexCycleToTheta12l, thetaGraph_adj_inl_inl, ne_eq, not_true_eq_false,
          false_and, false_iff]
        omega
      | 0, 1 =>
        simp only [addVertexCycleToTheta12l, thetaGraph_adj_inl_inl]
        exact ⟨fun _ ↦ Or.inl trivial, fun _ ↦ ⟨by decide, hex1⟩⟩
      | 0, k + 2 =>
        simp only [addVertexCycleToTheta12l, thetaGraph_adj_inl_inr]
        have hval : (![1, 2, l] : Fin 3 → ℕ) 2 = l := rfl
        rw [hval]
        constructor
        · rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact ((by decide : (1 : Fin 2) ≠ 0) h).elim
          · exact Or.inr (Or.inr (Or.inl ⟨trivial, by omega⟩))
        · rintro (h | h | ⟨_, h⟩ | ⟨h, _⟩) <;> try omega
          exact Or.inr ⟨trivial, by omega⟩
      | 1, 0 =>
        simp only [addVertexCycleToTheta12l, thetaGraph_adj_inl_inl]
        exact ⟨fun _ ↦ Or.inr (Or.inl trivial), fun _ ↦ ⟨by decide, hex1⟩⟩
      | 1, 1 =>
        simp only [addVertexCycleToTheta12l, thetaGraph_adj_inl_inl, ne_eq, not_true_eq_false,
          false_and, false_iff]
        omega
      | 1, k + 2 =>
        simp only [addVertexCycleToTheta12l, thetaGraph_adj_inl_inr]
        have hval : (![1, 2, l] : Fin 3 → ℕ) 2 = l := rfl
        rw [hval]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact Or.inl (by omega)
          · exact ((by decide : (0 : Fin 2) ≠ 1) h).elim
        · rintro (h | h | ⟨h, _⟩ | ⟨h, _⟩) <;> try omega
          exact Or.inl ⟨trivial, by omega⟩
      | j + 2, 0 =>
        simp only [addVertexCycleToTheta12l, thetaGraph_adj_inr_inl]
        have hval : (![1, 2, l] : Fin 3 → ℕ) 2 = l := rfl
        rw [hval]
        constructor
        · rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact ((by decide : (1 : Fin 2) ≠ 0) h).elim
          · exact Or.inr (Or.inr (Or.inr ⟨trivial, by omega⟩))
        · rintro (h | h | ⟨h, _⟩ | ⟨_, h⟩) <;> try omega
          exact Or.inr ⟨trivial, by omega⟩
      | j + 2, 1 =>
        simp only [addVertexCycleToTheta12l, thetaGraph_adj_inr_inl]
        have hval : (![1, 2, l] : Fin 3 → ℕ) 2 = l := rfl
        rw [hval]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact Or.inr (Or.inl (by omega))
          · exact ((by decide : (0 : Fin 2) ≠ 1) h).elim
        · rintro (h | h | ⟨h, _⟩ | ⟨h, _⟩) <;> try omega
          exact Or.inl ⟨trivial, by omega⟩
      | j + 2, k + 2 =>
        simp only [addVertexCycleToTheta12l, thetaGraph_adj_inr_inr, true_and]
        omega

/-- For every `l ≥ 3`, the theta graph $\Theta\langle 1, 2, \ell\rangle$ is an $i$-graph. -/
theorem lem_c_thet12k {l : ℕ} (hl : 3 ≤ l) : IsIGraph (theta3 1 2 l) := by
  let v0 : Fin (l + 1) := ⟨0, by omega⟩
  let v1 : Fin (l + 1) := ⟨1, by omega⟩
  let K : Finset (Fin (l + 1)) := {v0, v1}
  have hK_ne : K.Nonempty := ⟨v0, by simp [K]⟩
  have h01 : (cycleGraph (l + 1)).Adj v0 v1 :=
    (cycleGraph_adj_iff_val (by omega) v0 v1).mpr (Or.inl rfl)
  have hK_max : Maximal (cycleGraph (l + 1)).IsClique (K : Set (Fin (l + 1))) := by
    rw [maximal_isClique_iff]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · intro x hx y hy hxy
      simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact h01
      · exact h01.symm
      · exact (hxy rfl).elim
    · simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hv
      by_cases h0 : (cycleGraph (l + 1)).Adj v v0
      · refine ⟨v1, by simp [K], fun h1 ↦ ?_⟩
        rw [cycleGraph_adj_iff_val (by omega)] at h0 h1
        dsimp only [v0, v1] at h0 h1
        have hv0 : v.1 ≠ 0 := fun h ↦ hv.1 (Fin.ext h)
        have hv1 : v.1 ≠ 1 := fun h ↦ hv.2 (Fin.ext h)
        omega
      · exact ⟨v0, by simp [K], h0⟩
  have hadd : IsIGraph (addVertexAdjTo (cycleGraph (l + 1)) K) :=
    lem_i_cliqueRep (isIGraph_cycleGraph (by omega)) hK_ne hK_max
  exact isIGraph_of_iso (addVertexCycleIsoTheta12l hl) hadd

end

end Papers.arxiv_2305_17814
