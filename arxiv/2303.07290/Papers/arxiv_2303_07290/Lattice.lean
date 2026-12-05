module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.Defs
import CslibFrontier.Algorithms.Lean.MaxFlow.Menger
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Distributive Lattice of Minimum `s`–`t` Cuts and Left-Right Ordering

Formalization of Section 3.1, Proposition 3.1, Corollary 3.2, Claim A.1, and Algorithm 2 (`LRO`)
of Mark de Berg, Andrés López Martínez, and Frits Spieksma, *"Finding Diverse Minimum s-t Cuts"*
(`arXiv:2303.07290`).

## Main definitions

* `Papers.arxiv_2303_07290.cutPathIdx`: index along a Menger path `P i` crossed by a minimum
  `s`–`t` cut.
* `Papers.arxiv_2303_07290.leftmostMinCut`, `rightmostMinCut`, `boundedOrderMinCut`: extremal
  minimum `s`–`t` cuts `S_min(G) = 0_L` and `S_max(G) = 1_L`.
* `Papers.arxiv_2303_07290.OrderedMinCutTuple`: the lattice `L* = (U_lr^k, ≼)` of left-right
  ordered `k`-tuples of minimum `s`–`t` cuts.
* `Papers.arxiv_2303_07290.lro`: Algorithm 2 (`LRO`) converting any `k`-tuple of minimum
  `s`–`t` cuts into a left-right ordered `k`-tuple with identical edge multiplicities.

## Main results

* `Papers.arxiv_2303_07290.cutLE_iff_reachSet_subset`: path order equals reach-set inclusion.
* `Papers.arxiv_2303_07290.claim_leftmostRightmost`: Claim A.1 (`main.tex:1334-1336`).
* `Papers.arxiv_2303_07290.instDistribLatticeMinCut`: Lemma 3.3 / Escalante (`main.tex:416-422`).
* `Papers.arxiv_2303_07290.instDistribLatticeOrderedMinCutTuple`: Lemma 3.4 (`main.tex:426-432`).
* `Papers.arxiv_2303_07290.proposition_leftRightOrder`: Proposition 3.1 (`main.tex:383-385`).
* `Papers.arxiv_2303_07290.corollary_solutionSpace_dSum`,
  `Papers.arxiv_2303_07290.corollary_solutionSpace_dCov`: Corollary 3.2 (`main.tex:396-398`).
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.Algorithms.Lean.MaxFlow

section ListHelpers

variable {V : Type*}

private theorem pathArcs_eq_zip_tail : ∀ p : List V, pathArcs p = p.zip p.tail
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest => by
    simp only [pathArcs, List.tail_cons, List.zip_cons_cons]
    congr 1
    exact pathArcs_eq_zip_tail (v :: rest)

private theorem getElem_zip_tail {p : List V} {i : ℕ} (hi : i < (p.zip p.tail).length) :
    (p.zip p.tail)[i] =
      (p[i]'(by rw [List.length_zip, List.length_tail] at hi; omega),
       p[i + 1]'(by rw [List.length_zip, List.length_tail] at hi; omega)) := by
  have hlen : i + 1 < p.length := by rw [List.length_zip, List.length_tail] at hi; omega
  rw [List.getElem_zip]
  congr 1
  cases p with
  | nil => simp at hlen
  | cons a l => simp

end ListHelpers

section MinCutBasics

variable {V : Type*} [Fintype V]

/-- If `X` is an `s`–`t` cut, then `t ∉ reachSet G X s`. -/
theorem not_mem_reachSet_of_isSTCut {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {X : Finset (V × V)} (hX : IsSTCut G s t X) : t ∉ reachSet G X s := by
  classical
  intro ht
  rw [mem_reachSet] at ht
  obtain ⟨p, hnd, hhead, hlast, hchain⟩ := exists_nodup_list_of_reflTransGen ht
  have hp : G.IsDipath s t p := by
    refine ⟨hnd, hhead, hlast, ?_⟩
    rw [Digraph.isChain_iff_forall_mem_zip_tail]
    intro e he
    rw [← pathArcs_eq_zip_tail] at he
    exact (hchain e he).1
  obtain ⟨e, he_p, he_X⟩ := hX.isArcCut p hp
  rw [← pathArcs_eq_zip_tail] at he_p
  exact (hchain e he_p).2 he_X

/-- **Menger's theorem** for `minCutSize`: when `s ≠ t`, there exist `minCutSize G s t` pairwise
arc-disjoint simple directed `s`–`t` paths in `G`. -/
theorem exists_menger_paths (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t) :
    ∃ P : Fin (minCutSize G s t) → List V,
      (∀ i, G.IsDipath s t (P i)) ∧ Digraph.ArcDisjoint P := by
  classical
  obtain ⟨S, hs, ht, P, hP, hdisj⟩ := exists_arcDisjoint_eq_outArcs G hst
  have hcard : (G.outArcs S).card = minCutSize G s t := by
    apply le_antisymm
    · obtain ⟨X, hX⟩ := exists_isMinSTCut G hst
      rw [← hX.card_eq_minCutSize]
      exact Digraph.card_le_card_of_arcDisjoint_of_isArcCut hP hdisj hX.isSTCut.isArcCut
    · exact minCutSize_le_card (isSTCut_outArcs G hs ht)
  exact ⟨fun i => P (Fin.cast hcard.symm i), fun i => hP _,
    fun i j hij => hdisj ((Fin.cast_injective _).ne hij)⟩

/-- Every arc of a minimum `s`–`t` cut lies on a unique path of any maximum arc-disjoint
family `P`, and each path `P i` contains a unique arc of the cut. -/
theorem minCut_arc_partition {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    {X : Finset (V × V)} (hX : IsMinSTCut G s t X) :
    (∀ i, ∃! e, e ∈ (P i).zip (P i).tail ∧ e ∈ X) ∧
    (∀ e ∈ X, ∃ i, e ∈ (P i).zip (P i).tail) := by
  classical
  let A : Fin (minCutSize G s t) → Finset (V × V) :=
    fun i => X.filter fun e => e ∈ (P i).zip (P i).tail
  have hAne : ∀ i, (A i).Nonempty := fun i => by
    obtain ⟨e, hep, heX⟩ := hX.isSTCut.isArcCut (P i) (hP i)
    exact ⟨e, Finset.mem_filter.mpr ⟨heX, hep⟩⟩
  have hAdisj : Pairwise fun i j => Disjoint (A i) (A j) := fun i j hij =>
    Finset.disjoint_left.mpr fun e hi hj =>
      hdisj hij e (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hUsub : Finset.univ.biUnion A ⊆ X := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨_, _, hi⟩ := he
    exact (Finset.mem_filter.mp hi).1
  have hUcard : (Finset.univ.biUnion A).card = ∑ i, (A i).card :=
    Finset.card_biUnion fun i _ j _ hij => hAdisj hij
  have hge1 : ∀ i, 1 ≤ (A i).card := fun i => Finset.card_pos.mpr (hAne i)
  have hsum_le : ∑ i : Fin (minCutSize G s t), (A i).card ≤ minCutSize G s t :=
    calc ∑ i : Fin (minCutSize G s t), (A i).card
        = (Finset.univ.biUnion A).card := hUcard.symm
      _ ≤ X.card := Finset.card_le_card hUsub
      _ = minCutSize G s t := hX.card_eq_minCutSize
  have hcard1 : ∀ i, (A i).card = 1 := by
    intro i
    by_contra hne
    have hgt : 2 ≤ (A i).card := by have := hge1 i; omega
    have h1 : ∑ j ∈ Finset.univ.erase i, 1 ≤ ∑ j ∈ Finset.univ.erase i, (A j).card :=
      Finset.sum_le_sum fun j _ => hge1 j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (A j).card) (Finset.mem_univ i)
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun _ : Fin (minCutSize G s t) => 1)
      (Finset.mem_univ i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hsplit1
    have hrest : (Finset.univ.erase i).card = minCutSize G s t - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hones : ∑ _j ∈ Finset.univ.erase i, 1 = (Finset.univ.erase i).card := by simp
    omega
  have hsum_eq : ∑ i : Fin (minCutSize G s t), (A i).card = minCutSize G s t := by
    simp [hcard1]
  have hUeq : Finset.univ.biUnion A = X :=
    Finset.eq_of_subset_of_card_le hUsub (by rw [hUcard, hsum_eq, hX.card_eq_minCutSize])
  refine ⟨fun i => ?_, fun e he => ?_⟩
  · obtain ⟨e, heA⟩ := Finset.card_eq_one.mp (hcard1 i)
    have hmem : e ∈ A i := by rw [heA]; exact Finset.mem_singleton_self e
    refine ⟨e, ⟨(Finset.mem_filter.mp hmem).2, (Finset.mem_filter.mp hmem).1⟩, ?_⟩
    intro f ⟨hfp, hfX⟩
    have hfA : f ∈ A i := Finset.mem_filter.mpr ⟨hfX, hfp⟩
    rw [heA, Finset.mem_singleton] at hfA
    exact hfA
  · rw [← hUeq, Finset.mem_biUnion] at he
    obtain ⟨i, _, hi⟩ := he
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

end MinCutBasics

section MinCutLattice

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every outgoing arc from `reachSet G X s` belongs to `X`. -/
theorem outArcs_reachSet_subset (G : Digraph V) [DecidableRel G.Adj] (s : V)
    (X : Finset (V × V)) : G.outArcs (reachSet G X s) ⊆ X := by
  intro e he
  rw [Digraph.mem_outArcs] at he
  by_contra hne
  exact he.2.1 (mem_reachSet.mpr ((mem_reachSet.mp he.1).tail ⟨he.2.2, hne⟩))

/-- For any minimum `s`–`t` edge cut `X`, `X = G.outArcs (reachSet G X s)`. -/
theorem outArcs_reachSet_eq {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {X : Finset (V × V)} (hX : IsMinSTCut G s t X) :
    G.outArcs (reachSet G X s) = X := by
  have hsub := outArcs_reachSet_subset G s X
  have hcut : IsSTCut G s t (G.outArcs (reachSet G X s)) :=
    isSTCut_outArcs G (self_mem_reachSet G X s) (not_mem_reachSet_of_isSTCut hX.isSTCut)
  exact Finset.eq_of_subset_of_card_le hsub (hX.card_le hcut)

/-- Every vertex cut `S` (`s ∈ S`, `t ∉ S`) has `minCutSize G s t ≤ (G.outArcs S).card`. -/
theorem minCutSize_le_card_outArcs {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    minCutSize G s t ≤ (G.outArcs S).card :=
  minCutSize_le_card (isSTCut_outArcs G hs ht)

/-- `IsMinSTCut G s t (G.outArcs S) ∧ s ∈ S ∧ t ∉ S ↔ (unitNetwork G s t).IsMinCut S`. -/
theorem isMinSTCut_outArcs_iff_isMinCut {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {S : Finset V} :
    IsMinSTCut G s t (G.outArcs S) ∧ s ∈ S ∧ t ∉ S ↔
      (unitNetwork G s t).IsMinCut S := by
  constructor
  · rintro ⟨hmin, hs, ht⟩
    refine ⟨⟨hs, ht⟩, fun T hT => ?_⟩
    rw [cutCapacity_unitNetwork, cutCapacity_unitNetwork]
    exact hmin.card_le (isSTCut_outArcs G hT.1 hT.2)
  · rintro ⟨⟨hs, ht⟩, hle⟩
    refine ⟨isMinSTCut_iff.mpr ⟨isSTCut_outArcs G hs ht, fun Y hY => ?_⟩, hs, ht⟩
    have hsub := outArcs_reachSet_subset G s Y
    have hYcut : (unitNetwork G s t).IsCut (reachSet G Y s) :=
      ⟨self_mem_reachSet G Y s, not_mem_reachSet_of_isSTCut hY⟩
    have h1 := hle (reachSet G Y s) hYcut
    rw [cutCapacity_unitNetwork, cutCapacity_unitNetwork] at h1
    exact h1.trans (Finset.card_le_card hsub)

/-- For any minimum `s`–`t` cut `X`, `reachSet G X s` is a minimum vertex cut of
`unitNetwork G s t`. -/
theorem isMinCut_reachSet {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {X : Finset (V × V)} (hX : IsMinSTCut G s t X) :
    (unitNetwork G s t).IsMinCut (reachSet G X s) := by
  rw [← isMinSTCut_outArcs_iff_isMinCut, outArcs_reachSet_eq hX]
  exact ⟨hX, self_mem_reachSet G X s, not_mem_reachSet_of_isSTCut hX.isSTCut⟩

/-- Submodularity of outgoing arc counts `S ↦ (G.outArcs S).card`. -/
theorem card_outArcs_union_add_inter (G : Digraph V) [DecidableRel G.Adj] (S T : Finset V) :
    (G.outArcs (S ∪ T)).card + (G.outArcs (S ∩ T)).card ≤
      (G.outArcs S).card + (G.outArcs T).card := by
  have hpart : ∀ A : Finset V,
      (G.outArcs A).card = ∑ e ∈ arcSet G, if e.1 ∈ A ∧ e.2 ∉ A then 1 else 0 := by
    intro A
    rw [← Finset.card_filter]
    congr 1; ext e
    simp only [Digraph.mem_outArcs, Finset.mem_filter, mem_arcSet]
    tauto
  rw [hpart (S ∪ T), hpart (S ∩ T), hpart S, hpart T,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases h1S : e.1 ∈ S <;> by_cases h1T : e.1 ∈ T <;>
    by_cases h2S : e.2 ∈ S <;> by_cases h2T : e.2 ∈ T <;>
    simp [h1S, h1T, h2S, h2T]

/-- Union and intersection of two minimum vertex cuts are again minimum vertex cuts. -/
theorem isMinCut_union_and_inter {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {S T : Finset V} (hS : (unitNetwork G s t).IsMinCut S) (hT : (unitNetwork G s t).IsMinCut T) :
    (unitNetwork G s t).IsMinCut (S ∪ T) ∧ (unitNetwork G s t).IsMinCut (S ∩ T) := by
  have hu_cut : (unitNetwork G s t).IsCut (S ∪ T) :=
    ⟨Finset.mem_union_left T hS.1.1, by simp [hS.1.2, hT.1.2]⟩
  have hi_cut : (unitNetwork G s t).IsCut (S ∩ T) :=
    ⟨Finset.mem_inter.mpr ⟨hS.1.1, hT.1.1⟩, by simp [hS.1.2]⟩
  have hsub := card_outArcs_union_add_inter G S T
  have hle_u := hS.2 (S ∪ T) hu_cut
  have hle_i := hT.2 (S ∩ T) hi_cut
  have hST : (unitNetwork G s t).cutCapacity S = (unitNetwork G s t).cutCapacity T :=
    le_antisymm (hS.2 T hT.1) (hT.2 S hS.1)
  rw [cutCapacity_unitNetwork, cutCapacity_unitNetwork] at hle_u hle_i hST
  have hcap_u : (G.outArcs (S ∪ T)).card = (G.outArcs S).card := by omega
  have hcap_i : (G.outArcs (S ∩ T)).card = (G.outArcs S).card := by omega
  refine ⟨⟨hu_cut, fun U hU => ?_⟩, ⟨hi_cut, fun U hU => ?_⟩⟩
  · rw [cutCapacity_unitNetwork, hcap_u, ← cutCapacity_unitNetwork]; exact hS.2 U hU
  · rw [cutCapacity_unitNetwork, hcap_i, ← cutCapacity_unitNetwork]; exact hS.2 U hU

/-- Along any simple `s`–`t` dipath `P i` in a maximum arc-disjoint family and any minimum vertex
cut `S`, the vertices of `P i` in `S` form a prefix `0, …, r`, and the unique arc of `P i` in
`G.outArcs S` sits at index `r`. -/
theorem minVertexCut_path_prefix {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    {S : Finset V} (hS : (unitNetwork G s t).IsMinCut S) (i : Fin (minCutSize G s t)) :
    ∃ r : ℕ, r < ((P i).zip (P i).tail).length ∧
      (∀ k (hk : k < (P i).length), (P i)[k] ∈ S ↔ k ≤ r) ∧
      ∀ k (hk : k < ((P i).zip (P i).tail).length),
        ((P i).zip (P i).tail)[k] ∈ G.outArcs S ↔ k = r := by
  have hmin : IsMinSTCut G s t (G.outArcs S) := (isMinSTCut_outArcs_iff_isMinCut.mpr hS).1
  obtain ⟨huniq, _⟩ := minCut_arc_partition hP hdisj hmin
  obtain ⟨e, ⟨hep, heS⟩, he_uniq⟩ := huniq i
  obtain ⟨r, hr, hre⟩ := List.getElem_of_mem hep
  have hpi := hP i
  have hplen : 0 < (P i).length := by
    cases h : P i with
    | nil => exact absurd (h ▸ hpi.2.1) (by simp)
    | cons _ _ => simp
  have hhead : (P i)[0]'hplen = s := by
    have := hpi.2.1; rw [List.head?_eq_some_iff] at this; obtain ⟨tl, htl⟩ := this; simp [htl]
  have hlast : (P i)[(P i).length - 1]'(by omega) = t := by
    have := hpi.2.2.1; rw [List.getLast?_eq_some_iff] at this
    obtain ⟨init, hinit⟩ := this
    simp [hinit]
  have hzip_len : ((P i).zip (P i).tail).length = (P i).length - 1 := by
    rw [List.length_zip, List.length_tail]; omega
  have hno_other : ∀ k (hk : k < ((P i).zip (P i).tail).length),
      ((P i).zip (P i).tail)[k] ∈ G.outArcs S ↔ k = r := by
    intro k hk
    constructor
    · intro hkS
      have hkeq : ((P i).zip (P i).tail)[k] = e := he_uniq _ ⟨List.getElem_mem hk, hkS⟩
      rw [← hre, getElem_zip_tail hk, getElem_zip_tail hr, Prod.mk.injEq] at hkeq
      exact (List.Nodup.getElem_inj_iff hpi.1).mp hkeq.1
    · rintro rfl; exact hre ▸ heS
  have hstep_adj : ∀ k (hk : k < ((P i).zip (P i).tail).length),
      G.Adj ((P i)[k]'(by omega)) ((P i)[k + 1]'(by omega)) := by
    intro k hk
    have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hpi.2.2.2) _ (List.getElem_mem hk)
    rwa [getElem_zip_tail hk] at hadj
  have hmem_le : ∀ k (hk : k < (P i).length), k ≤ r → (P i)[k] ∈ S := by
    intro k hk hkr
    induction k with
    | zero => rw [hhead]; exact hS.1.1
    | succ k ih =>
      have hkS := ih (by omega) (by omega)
      by_contra hnot
      have hkl : k < ((P i).zip (P i).tail).length := by omega
      have hout : ((P i).zip (P i).tail)[k] ∈ G.outArcs S := by
        rw [getElem_zip_tail hkl, Digraph.mem_outArcs]; exact ⟨hkS, hnot, hstep_adj k hkl⟩
      have := (hno_other k hkl).mp hout
      omega
  have hnot_gt : ∀ k (hk : k < (P i).length), r < k → (P i)[k] ∉ S := by
    intro k hk hkr
    have haux : ∀ d, ∀ k (hk : k < (P i).length), r < k → (P i).length - 1 - k = d →
        (P i)[k] ∉ S := by
      intro d
      induction d with
      | zero =>
        intro k hk _ hd
        have : k = (P i).length - 1 := by omega
        subst this; rw [hlast]; exact hS.1.2
      | succ d ih =>
        intro k hk hkr hd hkS
        have hnext_not : (P i)[k + 1]'(by omega) ∉ S :=
          ih (k + 1) (by omega) (by omega) (by omega)
        have hkl : k < ((P i).zip (P i).tail).length := by omega
        have hout : ((P i).zip (P i).tail)[k] ∈ G.outArcs S := by
          rw [getElem_zip_tail hkl, Digraph.mem_outArcs]; exact ⟨hkS, hnext_not, hstep_adj k hkl⟩
        have := (hno_other k hkl).mp hout
        omega
    exact haux ((P i).length - 1 - k) k hk hkr rfl
  refine ⟨r, hr, fun k hk => ⟨fun hkS => ?_, hmem_le k hk⟩, hno_other⟩
  by_contra hgt
  exact hnot_gt k hk (by omega) hkS

/-- The unique index `r` along path `P i` where minimum `s`–`t` cut `X` crosses `P i`. -/
noncomputable def cutPathIdx {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    (X : MinCut G s t) (i : Fin (minCutSize G s t)) : ℕ :=
  (minVertexCut_path_prefix hP hdisj (isMinCut_reachSet X.isMin) i).choose

/-- Specification of `cutPathIdx`. -/
theorem cutPathIdx_spec {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    (X : MinCut G s t) (i : Fin (minCutSize G s t)) :
    cutPathIdx hP hdisj X i < ((P i).zip (P i).tail).length ∧
      (∀ k (hk : k < (P i).length), (P i)[k] ∈ reachSet G X.edges s ↔ k ≤ cutPathIdx hP hdisj X i) ∧
      ∀ k (hk : k < ((P i).zip (P i).tail).length),
        ((P i).zip (P i).tail)[k] ∈ X.edges ↔ k = cutPathIdx hP hdisj X i := by
  obtain ⟨hr, hpre, harc⟩ :=
    (minVertexCut_path_prefix hP hdisj (isMinCut_reachSet X.isMin) i).choose_spec
  refine ⟨hr, hpre, fun k hk => ?_⟩
  rw [← outArcs_reachSet_eq X.isMin]
  exact harc k hk

/-- `reachSet G (G.outArcs S) s ⊆ S` whenever `s ∈ S`. -/
theorem reachSet_outArcs_subset (G : Digraph V) [DecidableRel G.Adj] {s : V} {S : Finset V}
    (hs : s ∈ S) : reachSet G (G.outArcs S) s ⊆ S := by
  intro v hv
  rw [mem_reachSet] at hv
  induction hv with
  | refl => exact hs
  | @tail a b _ hab ih =>
    by_contra hb
    exact hab.2 (Digraph.mem_outArcs.mpr ⟨ih, hb, hab.1⟩)

omit [DecidableEq V] in
/-- Every arc `e ∈ X` of a minimum `s`–`t` cut has its head `e.2` able to reach `t` in `G \ X`. -/
private theorem head_reaches_t_of_mem_minCut {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {X : Finset (V × V)} (hX : IsMinSTCut G s t X) {e : V × V} (he : e ∈ X) :
    Relation.ReflTransGen (fun a b => G.Adj a b ∧ (a, b) ∉ X) e.2 t := by
  classical
  have hnot : ¬ IsSTCut G s t (X.erase e) := fun hcut => by
    have hle := hX.card_le hcut
    have hlt := Finset.card_erase_lt_of_mem he
    omega
  have hnot_arc : ¬ G.IsArcCut s t (X.erase e) :=
    fun h => hnot (isSTCut_iff.mpr ⟨(Finset.erase_subset e X).trans hX.isSTCut.subset_arcSet, h⟩)
  simp only [Digraph.IsArcCut, not_forall, not_exists, not_and] at hnot_arc
  obtain ⟨p, hp, hno⟩ := hnot_arc
  obtain ⟨f, hfp, hfX⟩ := hX.isSTCut.isArcCut p hp
  have hfe : f = e := by
    by_contra hne; exact hno f hfp (Finset.mem_erase.mpr ⟨hne, hfX⟩)
  rw [hfe] at hfp
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hfp
  have hzip_len : (p.zip p.tail).length = p.length - 1 := by
    rw [List.length_zip, List.length_tail]; omega
  have hidx_len : idx + 1 < p.length := by omega
  have hpt : p[p.length - 1]'(by omega) = t := by
    have := hp.2.2.1; rw [List.getLast?_eq_some_iff] at this
    obtain ⟨init, hinit⟩ := this; simp [hinit]
  have he2 : p[idx + 1]'hidx_len = e.2 := by
    have h := congrArg Prod.snd hget; rwa [getElem_zip_tail hidx] at h
  have hwalk : ∀ d, ∀ j (hj : j < p.length), idx + 1 ≤ j → p.length - 1 - j = d →
      Relation.ReflTransGen (fun a b => G.Adj a b ∧ (a, b) ∉ X) (p[j]'hj) t := by
    intro d
    induction d with
    | zero =>
      intro j hj _ hd
      have hjeq : j = p.length - 1 := by omega
      subst hjeq; rw [hpt]
    | succ d ih =>
      intro j hj hge hd
      have hjl : j < (p.zip p.tail).length := by omega
      have hmem : (p.zip p.tail)[j] ∈ p.zip p.tail := List.getElem_mem hjl
      have hadj : G.Adj (p[j]'hj) (p[j + 1]'(by omega)) := by
        have := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) _ hmem
        rwa [getElem_zip_tail hjl] at this
      have hnotX : (p[j]'hj, p[j + 1]'(by omega)) ∉ X := by
        intro hmemX
        have hne : (p[j]'hj, p[j + 1]'(by omega)) ≠ e := by
          intro heq
          have h1 : p[j]'hj = p[idx]'(by omega) := by
            have := congrArg Prod.fst heq
            have hget1 := congrArg Prod.fst hget
            rw [getElem_zip_tail hidx] at hget1
            exact this.trans hget1.symm
          have := (List.Nodup.getElem_inj_iff hp.1).mp h1
          omega
        have hnot_er := hno _ hmem
        rw [getElem_zip_tail hjl] at hnot_er
        exact hnot_er (Finset.mem_erase.mpr ⟨hne, hmemX⟩)
      exact Relation.ReflTransGen.head ⟨hadj, hnotX⟩
        (ih (j + 1) (by omega) (by omega) (by omega))
  rw [← he2]
  exact hwalk (p.length - 1 - (idx + 1)) (idx + 1) hidx_len le_rfl rfl

omit [DecidableEq V] in
/-- **Equivalence of `CutLE` and `reachSet` inclusion** (Section 2.3): for minimum `s`–`t` cuts
`X` and `Y`, `X ≤ Y` in the path order if and only if `reachSet G X s ⊆ reachSet G Y s`. -/
theorem cutLE_iff_reachSet_subset {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {X Y : Finset (V × V)} (hX : IsMinSTCut G s t X) (hY : IsMinSTCut G s t Y) :
    CutLE G s t X Y ↔ reachSet G X s ⊆ reachSet G Y s := by
  classical
  constructor
  · intro hle v hv
    by_contra hvY
    obtain ⟨p, hpnd, hphead, hplast, hpchain⟩ :=
      exists_nodup_list_of_reflTransGen (mem_reachSet.mp hv)
    have hp_len : 0 < p.length := by
      cases p with | nil => simp at hphead | cons _ _ => simp
    have hs_in : p[0]'hp_len ∈ reachSet G Y s := by
      have : p[0]'hp_len = s := by
        rw [List.head?_eq_some_iff] at hphead; obtain ⟨tl, rfl⟩ := hphead; rfl
      rw [this]; exact self_mem_reachSet G Y s
    have hv_out : p[p.length - 1]'(by omega) ∉ reachSet G Y s := by
      have : p[p.length - 1]'(by omega) = v := by
        rw [List.getLast?_eq_some_iff] at hplast; obtain ⟨init, rfl⟩ := hplast; simp
      rwa [this]
    have hex_out : ∃ k, ∃ hk : k < p.length, p[k]'hk ∉ reachSet G Y s :=
      ⟨p.length - 1, by omega, hv_out⟩
    set k₀ := Nat.find hex_out
    obtain ⟨hk₀_lt, hk₀_out⟩ := Nat.find_spec hex_out
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have h0' : Nat.find hex_out = 0 := by omega
      have : p[0]'hp_len ∉ reachSet G Y s := by simpa [h0'] using hk₀_out
      exact this hs_in
    have hprev_in : ∀ m (hm : m < k₀), p[m]'(by omega) ∈ reachSet G Y s := fun m hm => by
      by_contra hnot; exact Nat.find_min hex_out hm ⟨by omega, hnot⟩
    let a := p[k₀ - 1]'(by omega)
    let b := p[k₀]'hk₀_lt
    have hab_arc : (a, b) ∈ pathArcs p := by
      rw [pathArcs_eq_zip_tail]
      have hkl : k₀ - 1 < (p.zip p.tail).length := by
        rw [List.length_zip, List.length_tail]; omega
      have hget := getElem_zip_tail hkl
      have heq : (k₀ - 1) + 1 = k₀ := by omega
      simp only [heq] at hget
      exact hget ▸ List.getElem_mem hkl
    have hab_prop := hpchain (a, b) hab_arc
    have hab_Y : (a, b) ∈ Y := by
      rw [← outArcs_reachSet_eq hY, Digraph.mem_outArcs]
      exact ⟨hprev_in (k₀ - 1) (by omega), hk₀_out, hab_prop.1⟩
    obtain ⟨q, hqnd, hqhead, hqlast, hqchain⟩ :=
      exists_nodup_list_of_reflTransGen (head_reaches_t_of_mem_minCut hY hab_Y)
    let p₁ := p.take k₀
    have hp₁_mem_Y : ∀ u ∈ p₁, u ∈ reachSet G Y s := by
      intro u hu
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hu
      rw [List.length_take] at hm; rw [List.getElem_take]
      exact hprev_in m (by omega)
    have hq_not_Y : ∀ u ∈ q, u ∉ reachSet G Y s := by
      intro u hu huY
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hu
      have hql : q[q.length - 1]'(by omega) = t := by
        rw [List.getLast?_eq_some_iff] at hqlast; obtain ⟨init, rfl⟩ := hqlast; simp
      have hwalk : ∀ d, ∀ j (hj : j < q.length), q.length - 1 - j = d →
          Relation.ReflTransGen (fun x y => G.Adj x y ∧ (x, y) ∉ Y) (q[j]'hj) t := by
        intro d
        induction d with
        | zero =>
          intro j hj hd
          have : j = q.length - 1 := by omega
          subst this; rw [hql]
        | succ d ih =>
          intro j hj hd
          have hjl : j < (q.zip q.tail).length := by
            rw [List.length_zip, List.length_tail]; omega
          have hstep := hqchain
            (q[j]'hj, q[j + 1]'(by omega))
            (by rw [pathArcs_eq_zip_tail]; exact getElem_zip_tail hjl ▸ List.getElem_mem hjl)
          exact Relation.ReflTransGen.head hstep (ih (j + 1) (by omega) (by omega))
      exact not_mem_reachSet_of_isSTCut hY.isSTCut
        (mem_reachSet.mpr ((mem_reachSet.mp huY).trans (hwalk (q.length - 1 - m) m hm rfl)))
    let r := p₁ ++ q
    have hr_nd : r.Nodup := List.nodup_append.mpr
      ⟨hpnd.sublist (List.take_sublist _ _), hqnd,
        fun u hu1 v hv2 h => hq_not_Y v hv2 (h ▸ hp₁_mem_Y u hu1)⟩
    have hp₁_ne : p₁ ≠ [] := by
      intro h
      have hlen : (p.take k₀).length = 0 := congrArg List.length h
      rw [List.length_take] at hlen
      omega
    have hq_ne : q ≠ [] := by intro h; simp [h] at hqhead
    have hlen1 : p₁.length = k₀ := by simp [p₁]; omega
    have hr_head : r.head? = some s := by
      rw [List.head?_append_of_ne_nil _ hp₁_ne]
      cases hp : p with
      | nil => simp [hp] at hphead
      | cons x xs =>
        cases hk : k₀ with
        | zero => omega
        | succ m =>
          have hp1_eq : p₁ = x :: xs.take m := by simp [p₁, hp, hk]
          rw [hp1_eq, List.head?_cons]
          simpa [hp] using hphead
    have hr_last : r.getLast? = some t := by
      rw [List.getLast?_append_of_ne_nil _ hq_ne]; exact hqlast
    have hr_chain : r.IsChain G.Adj := by
      rw [Digraph.isChain_iff_forall_mem_zip_tail]
      intro e he
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem he
      have hj_len : j + 1 < r.length := by rw [List.length_zip, List.length_tail] at hj; omega
      rw [getElem_zip_tail hj] at hget; rw [← hget]
      by_cases h1 : j + 1 < k₀
      · have hrj : r[j]'(by omega) = p[j]'(by omega) := by
          simp [r, p₁, List.getElem_append_left (by omega : j < p₁.length)]
        have hrj1 : r[j + 1]'(by omega) = p[j + 1]'(by omega) := by
          simp [r, p₁, List.getElem_append_left (by omega : j + 1 < p₁.length)]
        rw [hrj, hrj1]
        have hjl : j < (p.zip p.tail).length := by rw [List.length_zip, List.length_tail]; omega
        exact (hpchain _
          (by rw [pathArcs_eq_zip_tail]; exact getElem_zip_tail hjl ▸ List.getElem_mem hjl)).1
      · by_cases h2 : j + 1 = k₀
        · have hrj : r[j]'(by omega) = a := by
            have hj_eq : j = k₀ - 1 := by omega
            subst hj_eq
            simp [r, p₁, a, List.getElem_append_left (by omega : k₀ - 1 < p₁.length)]
          have hrj1 : r[j + 1]'(by omega) = b := by
            rw [List.getElem_append_right (by omega : p₁.length ≤ j + 1)]
            have h0 : j + 1 - p₁.length = 0 := by omega
            simp only [h0]
            rw [List.head?_eq_some_iff] at hqhead; obtain ⟨tl, hqeq⟩ := hqhead; simp [hqeq, b]
          rw [hrj, hrj1]; exact hab_prop.1
        · have hrj : r[j]'(by omega) = q[j - k₀]'(by
              rw [List.length_append, hlen1] at hj_len; omega) := by
            rw [List.getElem_append_right (by omega : p₁.length ≤ j)]; simp [hlen1]
          have hrj1 : r[j + 1]'(by omega) = q[j - k₀ + 1]'(by
              rw [List.length_append, hlen1] at hj_len; omega) := by
            rw [List.getElem_append_right (by omega : p₁.length ≤ j + 1)]
            have : j + 1 - p₁.length = j - k₀ + 1 := by omega
            simp [this]
          rw [hrj, hrj1]
          have hjl : j - k₀ < (q.zip q.tail).length := by
            rw [List.length_zip, List.length_tail]; rw [List.length_append, hlen1] at hj_len; omega
          exact (hqchain _
            (by rw [pathArcs_eq_zip_tail]; exact getElem_zip_tail hjl ▸ List.getElem_mem hjl)).1
    have hidx_r : k₀ - 1 < (r.zip r.tail).length := by
      rw [List.length_zip, List.length_tail, List.length_append]
      have hqpos : 0 < q.length := List.length_pos_of_ne_nil hq_ne
      omega
    have hget_ab : (r.zip r.tail)[k₀ - 1]'hidx_r = (a, b) := by
      rw [getElem_zip_tail hidx_r]
      have h1 : r[k₀ - 1]'(by rw [List.length_zip, List.length_tail] at hidx_r; omega) = a := by
        simp [r, p₁, a, List.getElem_append_left (by omega : k₀ - 1 < p₁.length)]
      have h2 : r[k₀ - 1 + 1]'(by rw [List.length_zip, List.length_tail] at hidx_r; omega) = b := by
        rw [List.getElem_append_right (by omega : p₁.length ≤ k₀ - 1 + 1)]
        have h0 : k₀ - 1 + 1 - p₁.length = 0 := by omega
        simp only [h0]
        rw [List.head?_eq_some_iff] at hqhead; obtain ⟨tl, hqeq⟩ := hqhead; simp [hqeq, b]
      exact Prod.ext h1 h2
    obtain ⟨j, hjle, hj_lt, hjX⟩ := (cutLE_iff.mp hle) r ⟨hr_nd, hr_head, hr_last, hr_chain⟩
      (k₀ - 1) hidx_r (hget_ab ▸ hab_Y)
    have hj_in_p : (r.zip r.tail)[j]'hj_lt ∈ pathArcs p := by
      rw [getElem_zip_tail hj_lt, pathArcs_eq_zip_tail]
      by_cases hjeq : j = k₀ - 1
      · subst hjeq
        have h1 : (r[k₀ - 1]'(by rw [List.length_zip, List.length_tail] at hj_lt; omega),
            r[k₀ - 1 + 1]'(by rw [List.length_zip, List.length_tail] at hj_lt; omega)) =
            (a, b) := by
          rw [← getElem_zip_tail hidx_r]; exact hget_ab
        rw [h1]; rwa [← pathArcs_eq_zip_tail]
      · have h1 : r[j]'(by rw [List.length_zip, List.length_tail] at hj_lt; omega) =
            p[j]'(by omega) := by
          simp [r, p₁, List.getElem_append_left (by omega : j < p₁.length)]
        have h2 : r[j + 1]'(by rw [List.length_zip, List.length_tail] at hj_lt; omega) =
            p[j + 1]'(by omega) := by
          simp [r, p₁, List.getElem_append_left (by omega : j + 1 < p₁.length)]
        rw [h1, h2]
        have hjl : j < (p.zip p.tail).length := by rw [List.length_zip, List.length_tail]; omega
        exact getElem_zip_tail hjl ▸ List.getElem_mem hjl
    exact (hpchain _ hj_in_p).2 hjX
  · intro hsub
    rw [cutLE_iff]
    intro p hp i hi hiY
    have hp_len : 0 < p.length := by
      cases p with | nil => exact absurd hp.2.1 (by simp) | cons _ _ => simp
    have hhead : p[0]'hp_len = s := by
      have := hp.2.1; rw [List.head?_eq_some_iff] at this; obtain ⟨tl, htl⟩ := this; simp [htl]
    have hsX : p[0]'hp_len ∈ reachSet G X s := by rw [hhead]; exact self_mem_reachSet G X s
    have hzip_len : (p.zip p.tail).length = p.length - 1 := by
      rw [List.length_zip, List.length_tail]; omega
    have hi1_lt : i + 1 < p.length := by omega
    have hi1_notY : p[i + 1]'hi1_lt ∉ reachSet G Y s := by
      rw [← outArcs_reachSet_eq hY, getElem_zip_tail hi, Digraph.mem_outArcs] at hiY
      exact hiY.2.1
    have hi1_notX : p[i + 1]'hi1_lt ∉ reachSet G X s := fun h => hi1_notY (hsub h)
    have hex : ∃ m, ∃ hm : m < p.length, p[m]'hm ∉ reachSet G X s := ⟨i + 1, hi1_lt, hi1_notX⟩
    set m₀ := Nat.find hex
    obtain ⟨hm₀_lt, hm₀_out⟩ := Nat.find_spec hex
    have hm₀_le : m₀ ≤ i + 1 := Nat.find_min' hex ⟨hi1_lt, hi1_notX⟩
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have h0' : Nat.find hex = 0 := by omega
      have : p[0]'hp_len ∉ reachSet G X s := by simpa [h0'] using hm₀_out
      exact this hsX
    have hprev : p[m₀ - 1]'(by omega) ∈ reachSet G X s := by
      by_contra hnot; exact Nat.find_min hex (by omega : m₀ - 1 < m₀) ⟨by omega, hnot⟩
    have hjl : m₀ - 1 < (p.zip p.tail).length := by omega
    refine ⟨m₀ - 1, by omega, hjl, ?_⟩
    rw [← outArcs_reachSet_eq hX, getElem_zip_tail hjl, Digraph.mem_outArcs]
    have heq : m₀ - 1 + 1 = m₀ := by omega
    have hadj := (Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) _ (List.getElem_mem hjl)
    rw [getElem_zip_tail hjl] at hadj
    exact ⟨hprev, by simpa only [heq] using hm₀_out, hadj⟩

/-- **Claim A.1** (Appendix A.1, `main.tex:1334-1336`): for any `X, Y ∈ Γ_G(s, t)`, both
`S_min(X ∪ Y)` (`pairLeftmostCut`) and `S_max(X ∪ Y)` (`pairRightmostCut`) are minimum `s`–`t`
cuts, with exact union/intersection conservation `S_min ∪ S_max = X ∪ Y` and
`S_min ∩ S_max = X ∩ Y` (in particular `|S_min ∩ S_max| = |X ∩ Y|`). -/
theorem claim_leftmostRightmost {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    (X Y : MinCut G s t) :
    IsMinSTCut G s t (pairLeftmostCut G X Y) ∧
      IsMinSTCut G s t (pairRightmostCut G X Y) ∧
      pairLeftmostCut G X Y ∪ pairRightmostCut G X Y = X.edges ∪ Y.edges ∧
      pairLeftmostCut G X Y ∩ pairRightmostCut G X Y = X.edges ∩ Y.edges ∧
      (pairLeftmostCut G X Y ∩ pairRightmostCut G X Y).card = (X.edges ∩ Y.edges).card := by
  have hS := isMinCut_reachSet X.isMin
  have hT := isMinCut_reachSet Y.isMin
  have hst : s ≠ t := fun h => hS.1.2 (h ▸ hS.1.1)
  obtain ⟨hu_min, hi_min⟩ := isMinCut_union_and_inter hS hT
  have hmin_r : IsMinSTCut G s t (pairRightmostCut G X Y) := by
    rw [pairRightmostCut_eq_outArcs]; exact (isMinSTCut_outArcs_iff_isMinCut.mpr hu_min).1
  have hmin_l : IsMinSTCut G s t (pairLeftmostCut G X Y) := by
    rw [pairLeftmostCut_eq_outArcs]; exact (isMinSTCut_outArcs_iff_isMinCut.mpr hi_min).1
  obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G hst
  have hX_eq := outArcs_reachSet_eq X.isMin
  have hY_eq := outArcs_reachSet_eq Y.isMin
  have hmem_iff : ∀ e : V × V,
      (e ∈ pairLeftmostCut G X Y ∨ e ∈ pairRightmostCut G X Y ↔ e ∈ X.edges ∨ e ∈ Y.edges) ∧
      (e ∈ pairLeftmostCut G X Y ∧ e ∈ pairRightmostCut G X Y ↔ e ∈ X.edges ∧ e ∈ Y.edges) := by
    intro e
    have h4 : ∀ i, ∀ k (hk : k < ((P i).zip (P i).tail).length),
        let f := ((P i).zip (P i).tail)[k]
        (f ∈ pairLeftmostCut G X Y ∨ f ∈ pairRightmostCut G X Y ↔ f ∈ X.edges ∨ f ∈ Y.edges) ∧
        (f ∈ pairLeftmostCut G X Y ∧ f ∈ pairRightmostCut G X Y ↔ f ∈ X.edges ∧ f ∈ Y.edges) := by
      intro i k hk
      obtain ⟨rx, hrx, hpx, hex⟩ := minVertexCut_path_prefix hP hdisj hS i
      obtain ⟨ry, hry, hpy, hey⟩ := minVertexCut_path_prefix hP hdisj hT i
      obtain ⟨rl, hrl, hpl, hel⟩ := minVertexCut_path_prefix hP hdisj hi_min i
      obtain ⟨rr, hrr, hpr, her⟩ := minVertexCut_path_prefix hP hdisj hu_min i
      have hrl_eq : rl = min rx ry := by
        have h1 : ∀ m (hm : m < (P i).length), m ≤ rl ↔ m ≤ min rx ry := fun m hm => by
          rw [← hpl m hm, Finset.mem_inter, hpx m hm, hpy m hm, le_min_iff]
        have hrx_lt : rx < (P i).length := by rw [List.length_zip, List.length_tail] at hrx; omega
        have hry_lt : ry < (P i).length := by rw [List.length_zip, List.length_tail] at hry; omega
        have hrl_lt : rl < (P i).length := by rw [List.length_zip, List.length_tail] at hrl; omega
        have ha := (h1 rl hrl_lt).mp le_rfl
        have hb := (h1 (min rx ry) (by omega)).mpr le_rfl
        omega
      have hrr_eq : rr = max rx ry := by
        have h1 : ∀ m (hm : m < (P i).length), m ≤ rr ↔ m ≤ max rx ry := fun m hm => by
          rw [← hpr m hm, Finset.mem_union, hpx m hm, hpy m hm, le_max_iff]
        have hrx_lt : rx < (P i).length := by rw [List.length_zip, List.length_tail] at hrx; omega
        have hry_lt : ry < (P i).length := by rw [List.length_zip, List.length_tail] at hry; omega
        have hrr_lt : rr < (P i).length := by rw [List.length_zip, List.length_tail] at hrr; omega
        have ha := (h1 rr hrr_lt).mp le_rfl
        have hb := (h1 (max rx ry) (by omega)).mpr le_rfl
        omega
      rw [pairLeftmostCut_eq_outArcs, pairRightmostCut_eq_outArcs]
      dsimp only
      rw [hel k hk, her k hk, ← hX_eq, ← hY_eq, hex k hk, hey k hk, hrl_eq, hrr_eq]
      constructor <;> omega
    by_cases hmemP : ∃ i, e ∈ (P i).zip (P i).tail
    · obtain ⟨i, hi⟩ := hmemP
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hi
      rw [← hget]
      exact h4 i k hk
    · have hnL : e ∉ pairLeftmostCut G X Y := fun h =>
        hmemP ((minCut_arc_partition hP hdisj hmin_l).2 e h)
      have hnR : e ∉ pairRightmostCut G X Y := fun h =>
        hmemP ((minCut_arc_partition hP hdisj hmin_r).2 e h)
      have hnX : e ∉ X.edges := fun h =>
        hmemP ((minCut_arc_partition hP hdisj X.isMin).2 e h)
      have hnY : e ∉ Y.edges := fun h =>
        hmemP ((minCut_arc_partition hP hdisj Y.isMin).2 e h)
      simp [hnL, hnR, hnX, hnY]
  have hunion : pairLeftmostCut G X Y ∪ pairRightmostCut G X Y = X.edges ∪ Y.edges := by
    ext e; simpa only [Finset.mem_union] using (hmem_iff e).1
  have hinter : pairLeftmostCut G X Y ∩ pairRightmostCut G X Y = X.edges ∩ Y.edges := by
    ext e; simpa only [Finset.mem_inter] using (hmem_iff e).2
  exact ⟨hmin_l, hmin_r, hunion, hinter, congrArg Finset.card hinter⟩

/-- Path-index formula for `pairLeftmostCut` and `pairRightmostCut`. -/
theorem cutPathIdx_pairLeftmost_rightmost {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    (X Y : MinCut G s t) (i : Fin (minCutSize G s t)) :
    cutPathIdx hP hdisj ⟨pairLeftmostCut G X Y, (claim_leftmostRightmost X Y).1⟩ i =
      min (cutPathIdx hP hdisj X i) (cutPathIdx hP hdisj Y i) ∧
    cutPathIdx hP hdisj ⟨pairRightmostCut G X Y, (claim_leftmostRightmost X Y).2.1⟩ i =
      max (cutPathIdx hP hdisj X i) (cutPathIdx hP hdisj Y i) := by
  have hS := isMinCut_reachSet X.isMin
  have hT := isMinCut_reachSet Y.isMin
  obtain ⟨hu_min, hi_min⟩ := isMinCut_union_and_inter hS hT
  obtain ⟨hrx, hpx, _⟩ := cutPathIdx_spec hP hdisj X i
  obtain ⟨hry, hpy, _⟩ := cutPathIdx_spec hP hdisj Y i
  obtain ⟨_, _, hel⟩ := cutPathIdx_spec hP hdisj
    ⟨pairLeftmostCut G X Y, (claim_leftmostRightmost X Y).1⟩ i
  obtain ⟨_, _, her⟩ := cutPathIdx_spec hP hdisj
    ⟨pairRightmostCut G X Y, (claim_leftmostRightmost X Y).2.1⟩ i
  obtain ⟨rl, hrl', hpl', hel'⟩ := minVertexCut_path_prefix hP hdisj hi_min i
  obtain ⟨rr, hrr', hpr', her'⟩ := minVertexCut_path_prefix hP hdisj hu_min i
  have hrl_eq : cutPathIdx hP hdisj ⟨pairLeftmostCut G X Y, (claim_leftmostRightmost X Y).1⟩ i =
      rl := by
    have h1 := (hel rl hrl').mp (by
      change ((P i).zip (P i).tail)[rl] ∈ pairLeftmostCut G X Y
      rw [pairLeftmostCut_eq_outArcs]
      exact (hel' rl hrl').mpr rfl)
    exact h1.symm
  have hrr_eq : cutPathIdx hP hdisj ⟨pairRightmostCut G X Y, (claim_leftmostRightmost X Y).2.1⟩ i =
      rr := by
    have h1 := (her rr hrr').mp (by
      change ((P i).zip (P i).tail)[rr] ∈ pairRightmostCut G X Y
      rw [pairRightmostCut_eq_outArcs]
      exact (her' rr hrr').mpr rfl)
    exact h1.symm
  have hrl_min : rl = min (cutPathIdx hP hdisj X i) (cutPathIdx hP hdisj Y i) := by
    have h1 : ∀ m (hm : m < (P i).length),
        m ≤ rl ↔ m ≤ min (cutPathIdx hP hdisj X i) (cutPathIdx hP hdisj Y i) := fun m hm => by
      rw [← hpl' m hm, Finset.mem_inter, hpx m hm, hpy m hm, le_min_iff]
    have hrx_lt : cutPathIdx hP hdisj X i < (P i).length := by
      rw [List.length_zip, List.length_tail] at hrx; omega
    have hry_lt : cutPathIdx hP hdisj Y i < (P i).length := by
      rw [List.length_zip, List.length_tail] at hry; omega
    have hrl_lt : rl < (P i).length := by rw [List.length_zip, List.length_tail] at hrl'; omega
    have ha := (h1 rl hrl_lt).mp le_rfl
    have hb := (h1 (min (cutPathIdx hP hdisj X i) (cutPathIdx hP hdisj Y i)) (by omega)).mpr le_rfl
    omega
  have hrr_max : rr = max (cutPathIdx hP hdisj X i) (cutPathIdx hP hdisj Y i) := by
    have h1 : ∀ m (hm : m < (P i).length),
        m ≤ rr ↔ m ≤ max (cutPathIdx hP hdisj X i) (cutPathIdx hP hdisj Y i) := fun m hm => by
      rw [← hpr' m hm, Finset.mem_union, hpx m hm, hpy m hm, le_max_iff]
    have hrx_lt : cutPathIdx hP hdisj X i < (P i).length := by
      rw [List.length_zip, List.length_tail] at hrx; omega
    have hry_lt : cutPathIdx hP hdisj Y i < (P i).length := by
      rw [List.length_zip, List.length_tail] at hry; omega
    have hrr_lt : rr < (P i).length := by rw [List.length_zip, List.length_tail] at hrr'; omega
    have ha := (h1 rr hrr_lt).mp le_rfl
    have hb := (h1 (max (cutPathIdx hP hdisj X i) (cutPathIdx hP hdisj Y i)) (by omega)).mpr le_rfl
    omega
  exact ⟨hrl_eq.trans hrl_min, hrr_eq.trans hrr_max⟩

/-- `CutLE` between two minimum `s`–`t` cuts is equivalent to pointwise inequality of their path
indices along any maximum arc-disjoint family `P`. -/
theorem cutLE_iff_forall_cutPathIdx_le {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    (X Y : MinCut G s t) :
    CutLE G s t X.edges Y.edges ↔
      ∀ i, cutPathIdx hP hdisj X i ≤ cutPathIdx hP hdisj Y i := by
  constructor
  · intro hle i
    obtain ⟨_, _, hex⟩ := cutPathIdx_spec hP hdisj X i
    obtain ⟨hry, _, hey⟩ := cutPathIdx_spec hP hdisj Y i
    obtain ⟨j, hjle, hjlt, hjX⟩ := (cutLE_iff.mp hle) (P i) (hP i) (cutPathIdx hP hdisj Y i) hry
      ((hey _ hry).mpr rfl)
    have hjeq := (hex j hjlt).mp hjX
    omega
  · intro hall
    have hL_eq : pairLeftmostCut G X Y = X.edges := by
      let L : MinCut G s t := ⟨pairLeftmostCut G X Y, (claim_leftmostRightmost X Y).1⟩
      ext e
      by_cases hmemP : ∃ i, e ∈ (P i).zip (P i).tail
      · obtain ⟨i, hi⟩ := hmemP
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hi
        rw [← hget]
        obtain ⟨_, _, heL⟩ := cutPathIdx_spec hP hdisj L i
        obtain ⟨_, _, heX⟩ := cutPathIdx_spec hP hdisj X i
        have hidx := (cutPathIdx_pairLeftmost_rightmost hP hdisj X Y i).1
        have hmin : min (cutPathIdx hP hdisj X i) (cutPathIdx hP hdisj Y i) =
            cutPathIdx hP hdisj X i := Nat.min_eq_left (hall i)
        change ((P i).zip (P i).tail)[k] ∈ L.edges ↔ _
        rw [heL k hk, heX k hk, hidx, hmin]
      · have hnL : e ∉ pairLeftmostCut G X Y := fun h =>
          hmemP ((minCut_arc_partition hP hdisj (claim_leftmostRightmost X Y).1).2 e h)
        have hnX : e ∉ X.edges := fun h =>
          hmemP ((minCut_arc_partition hP hdisj X.isMin).2 e h)
        simp [hnL, hnX]
    rw [cutLE_iff_reachSet_subset X.isMin Y.isMin]
    have hS := isMinCut_reachSet X.isMin
    have hT := isMinCut_reachSet Y.isMin
    have hsub := reachSet_outArcs_subset G (Finset.mem_inter.mpr ⟨hS.1.1, hT.1.1⟩)
    rw [← pairLeftmostCut_eq_outArcs, hL_eq] at hsub
    exact hsub.trans Finset.inter_subset_right

omit [DecidableEq V] in
private theorem ne_of_minCut {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    (X : MinCut G s t) : s ≠ t := by
  classical
  exact fun h => (isMinCut_reachSet X.isMin).1.2 (h ▸ (isMinCut_reachSet X.isMin).1.1)

/-- **Lemma 3.3 / Escalante's Theorem** (Section 3.1, `main.tex:416-422`, citing Escalante 1972):
the set `Γ_G(s, t)` of minimum `s`–`t` cuts ordered by `CutLE` forms a distributive lattice `L`
with join `X ⊔ Y = S_max(X ∪ Y)` and meet `X ⊓ Y = S_min(X ∪ Y)`. -/
noncomputable instance instDistribLatticeMinCut (G : Digraph V) [DecidableRel G.Adj] (s t : V) :
    DistribLattice (MinCut G s t) where
  le X Y := CutLE G s t X.edges Y.edges
  le_refl X := (cutLE_iff_reachSet_subset X.isMin X.isMin).mpr (Finset.Subset.refl _)
  le_trans X Y Z hXY hYZ := by
    rw [cutLE_iff_reachSet_subset X.isMin Z.isMin]
    exact ((cutLE_iff_reachSet_subset X.isMin Y.isMin).mp hXY).trans
      ((cutLE_iff_reachSet_subset Y.isMin Z.isMin).mp hYZ)
  le_antisymm X Y hXY hYX := by
    have hreach : reachSet G X.edges s = reachSet G Y.edges s := Finset.Subset.antisymm
      ((cutLE_iff_reachSet_subset X.isMin Y.isMin).mp hXY)
      ((cutLE_iff_reachSet_subset Y.isMin X.isMin).mp hYX)
    ext e
    rw [← outArcs_reachSet_eq X.isMin, ← outArcs_reachSet_eq Y.isMin, hreach]
  sup X Y := ⟨pairRightmostCut G X Y, (claim_leftmostRightmost X Y).2.1⟩
  le_sup_left X Y := by
    obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G (ne_of_minCut X)
    rw [cutLE_iff_forall_cutPathIdx_le hP hdisj]
    intro i
    rw [(cutPathIdx_pairLeftmost_rightmost hP hdisj X Y i).2]
    exact le_max_left _ _
  le_sup_right X Y := by
    obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G (ne_of_minCut X)
    rw [cutLE_iff_forall_cutPathIdx_le hP hdisj]
    intro i
    rw [(cutPathIdx_pairLeftmost_rightmost hP hdisj X Y i).2]
    exact le_max_right _ _
  sup_le X Y Z hXZ hYZ := by
    obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G (ne_of_minCut X)
    rw [cutLE_iff_forall_cutPathIdx_le hP hdisj] at hXZ hYZ ⊢
    intro i
    rw [(cutPathIdx_pairLeftmost_rightmost hP hdisj X Y i).2]
    exact max_le (hXZ i) (hYZ i)
  inf X Y := ⟨pairLeftmostCut G X Y, (claim_leftmostRightmost X Y).1⟩
  inf_le_left X Y := by
    obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G (ne_of_minCut X)
    rw [cutLE_iff_forall_cutPathIdx_le hP hdisj]
    intro i
    rw [(cutPathIdx_pairLeftmost_rightmost hP hdisj X Y i).1]
    exact min_le_left _ _
  inf_le_right X Y := by
    obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G (ne_of_minCut X)
    rw [cutLE_iff_forall_cutPathIdx_le hP hdisj]
    intro i
    rw [(cutPathIdx_pairLeftmost_rightmost hP hdisj X Y i).1]
    exact min_le_right _ _
  le_inf X Y Z hXY hXZ := by
    obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G (ne_of_minCut X)
    rw [cutLE_iff_forall_cutPathIdx_le hP hdisj] at hXY hXZ ⊢
    intro i
    rw [(cutPathIdx_pairLeftmost_rightmost hP hdisj Y Z i).1]
    exact le_min (hXY i) (hXZ i)
  le_sup_inf X Y Z := by
    obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G (ne_of_minCut X)
    let XY : MinCut G s t := ⟨pairRightmostCut G X Y, (claim_leftmostRightmost X Y).2.1⟩
    let XZ : MinCut G s t := ⟨pairRightmostCut G X Z, (claim_leftmostRightmost X Z).2.1⟩
    let YZ : MinCut G s t := ⟨pairLeftmostCut G Y Z, (claim_leftmostRightmost Y Z).1⟩
    change CutLE G s t
      (⟨pairLeftmostCut G XY XZ, (claim_leftmostRightmost XY XZ).1⟩ : MinCut G s t).edges
      (⟨pairRightmostCut G X YZ, (claim_leftmostRightmost X YZ).2.1⟩ : MinCut G s t).edges
    rw [cutLE_iff_forall_cutPathIdx_le hP hdisj]
    intro i
    rw [(cutPathIdx_pairLeftmost_rightmost hP hdisj XY XZ i).1,
      (cutPathIdx_pairLeftmost_rightmost hP hdisj X Y i).2,
      (cutPathIdx_pairLeftmost_rightmost hP hdisj X Z i).2,
      (cutPathIdx_pairLeftmost_rightmost hP hdisj X YZ i).2,
      (cutPathIdx_pairLeftmost_rightmost hP hdisj Y Z i).1]
    omega

/-- Edge set of `X ⊔ Y` in `MinCut G s t`. -/
theorem minCut_sup_edges {G : Digraph V} [DecidableRel G.Adj] {s t : V} (X Y : MinCut G s t) :
    (X ⊔ Y).edges = pairRightmostCut G X Y := rfl

/-- Edge set of `X ⊓ Y` in `MinCut G s t`. -/
theorem minCut_inf_edges {G : Digraph V} [DecidableRel G.Adj] {s t : V} (X Y : MinCut G s t) :
    (X ⊓ Y).edges = pairLeftmostCut G X Y := rfl

/-- `X ≤ Y` on `MinCut G s t` equals `CutLE G s t X.edges Y.edges`. -/
theorem minCut_le_iff_cutLE {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {X Y : MinCut G s t} :
    X ≤ Y ↔ CutLE G s t X.edges Y.edges := Iff.rfl

/-- Order characterization on `MinCut G s t` via `reachSet` inclusion. -/
theorem minCut_le_iff_reachSet_subset {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {X Y : MinCut G s t} :
    X ≤ Y ↔ reachSet G X.edges s ⊆ reachSet G Y.edges s :=
  cutLE_iff_reachSet_subset X.isMin Y.isMin

/-- Order characterization on `MinCut G s t` via Menger path indices. -/
theorem minCut_le_iff_forall_cutPathIdx_le {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    {X Y : MinCut G s t} :
    X ≤ Y ↔ ∀ i, cutPathIdx hP hdisj X i ≤ cutPathIdx hP hdisj Y i :=
  cutLE_iff_forall_cutPathIdx_le hP hdisj X Y

/-- Path index of `X ⊔ Y`. -/
theorem cutPathIdx_sup {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    (X Y : MinCut G s t) (i : Fin (minCutSize G s t)) :
    cutPathIdx hP hdisj (X ⊔ Y) i =
      max (cutPathIdx hP hdisj X i) (cutPathIdx hP hdisj Y i) :=
  (cutPathIdx_pairLeftmost_rightmost hP hdisj X Y i).2

/-- Path index of `X ⊓ Y`. -/
theorem cutPathIdx_inf {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    (X Y : MinCut G s t) (i : Fin (minCutSize G s t)) :
    cutPathIdx hP hdisj (X ⊓ Y) i =
      min (cutPathIdx hP hdisj X i) (cutPathIdx hP hdisj Y i) :=
  (cutPathIdx_pairLeftmost_rightmost hP hdisj X Y i).1

/-- Union conservation for `X ⊓ Y` and `X ⊔ Y`. -/
theorem minCut_inf_union_sup_edges {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    (X Y : MinCut G s t) :
    (X ⊓ Y).edges ∪ (X ⊔ Y).edges = X.edges ∪ Y.edges :=
  (claim_leftmostRightmost X Y).2.2.1

/-- Intersection conservation for `X ⊓ Y` and `X ⊔ Y`. -/
theorem minCut_inf_inter_sup_edges {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    (X Y : MinCut G s t) :
    (X ⊓ Y).edges ∩ (X ⊔ Y).edges = X.edges ∩ Y.edges :=
  (claim_leftmostRightmost X Y).2.2.2.1

/-- For any edge `e`, indicator sum is preserved by `(X, Y) ↦ (X ⊓ Y, X ⊔ Y)`. -/
theorem minCut_indicator_sup_add_inf {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    (X Y : MinCut G s t) (e : V × V) :
    (if e ∈ (X ⊔ Y).edges then 1 else 0) + (if e ∈ (X ⊓ Y).edges then 1 else 0) =
      (if e ∈ X.edges then 1 else 0) + (if e ∈ Y.edges then 1 else 0) := by
  have hu := Finset.ext_iff.mp (minCut_inf_union_sup_edges X Y) e
  have hi := Finset.ext_iff.mp (minCut_inf_inter_sup_edges X Y) e
  simp only [Finset.mem_union, Finset.mem_inter] at hu hi
  by_cases h1 : e ∈ (X ⊔ Y).edges <;> by_cases h2 : e ∈ (X ⊓ Y).edges <;>
    by_cases h3 : e ∈ X.edges <;> by_cases h4 : e ∈ Y.edges <;>
    simp [h1, h2, h3, h4] at hu hi ⊢

omit [DecidableEq V] in
/-- Nonemptiness of `MinCut G s t` when `s ≠ t`. -/
theorem nonempty_minCut {G : Digraph V} [DecidableRel G.Adj] {s t : V} (hst : s ≠ t) :
    Nonempty (MinCut G s t) :=
  let ⟨X, hX⟩ := exists_isMinSTCut G hst
  ⟨⟨X, hX⟩⟩

/-- Global leftmost minimum `s`–`t` cut `S_min(G)` (`0_L = ⊥`, Section 2.3 & 3.3,
`main.tex:368`). -/
noncomputable def leftmostMinCut (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t) :
    MinCut G s t := by
  classical
  let _ : Fintype (MinCut G s t) := Fintype.ofFinite _
  have hne : (Finset.univ : Finset (MinCut G s t)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (nonempty_minCut hst)
  exact Finset.univ.inf' hne id

/-- Global rightmost minimum `s`–`t` cut `S_max(G)` (`1_L = ⊤`, Section 2.3, `main.tex:368`). -/
noncomputable def rightmostMinCut (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t) :
    MinCut G s t := by
  classical
  let _ : Fintype (MinCut G s t) := Fintype.ofFinite _
  have hne : (Finset.univ : Finset (MinCut G s t)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (nonempty_minCut hst)
  exact Finset.univ.sup' hne id

/-- `leftmostMinCut G hst` is the bottom element of `MinCut G s t`. -/
theorem leftmostMinCut_le {G : Digraph V} [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    (X : MinCut G s t) : leftmostMinCut G hst ≤ X := by
  classical
  let _ : Fintype (MinCut G s t) := Fintype.ofFinite _
  unfold leftmostMinCut
  exact Finset.inf'_le id (Finset.mem_univ X)

/-- `rightmostMinCut G hst` is the top element of `MinCut G s t`. -/
theorem le_rightmostMinCut {G : Digraph V} [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    (X : MinCut G s t) : X ≤ rightmostMinCut G hst := by
  classical
  let _ : Fintype (MinCut G s t) := Fintype.ofFinite _
  unfold rightmostMinCut
  exact Finset.le_sup' id (Finset.mem_univ X)

/-- `BoundedOrder` on `MinCut G s t` whenever `s ≠ t`. -/
@[instance_reducible]
noncomputable def boundedOrderMinCut (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (hst : s ≠ t) : BoundedOrder (MinCut G s t) where
  top := rightmostMinCut G hst
  le_top := le_rightmostMinCut hst
  bot := leftmostMinCut G hst
  bot_le := leftmostMinCut_le hst

/-! ### Section 3: Left-Right Ordered Tuples (`U_lr^k`, Lattice `L*`) and Algorithm `LRO` -/

/-- The lattice `L* = (U_lr^k, ≼)` of left-right ordered `k`-tuples of minimum `s`–`t` cuts
(Section 3, `main.tex:380`, Lemma 3.4 `main.tex:426-432`). -/
@[ext]
structure OrderedMinCutTuple (G : Digraph V) [DecidableRel G.Adj] (s t : V) (k : ℕ) where
  /-- The underlying `k`-tuple of minimum `s`–`t` cuts. -/
  cuts : Fin k → MinCut G s t
  /-- Left-right ordering condition `cuts i ≤ cuts j` for all `i ≤ j`. -/
  mono : Monotone cuts

/-- `OrderedMinCutTuple G s t k` is finite. -/
instance instFiniteOrderedMinCutTuple (G : Digraph V) [DecidableRel G.Adj] (s t : V) (k : ℕ) :
    Finite (OrderedMinCutTuple G s t k) :=
  Finite.of_injective OrderedMinCutTuple.cuts fun _ _ h => OrderedMinCutTuple.ext h

/-- **Lemma 3.4** (Section 3.1, `main.tex:426-432`): the set `U_lr^k` of left-right ordered
`k`-tuples of minimum `s`–`t` cuts, ordered componentwise (`C₁ ≼ C₂`), forms a distributive
lattice `L*` with componentwise join `(C₁ ⊔ C₂)_i = S_max(X_i ∪ Y_i)` and meet
`(C₁ ⊓ C₂)_i = S_min(X_i ∪ Y_i)`. -/
noncomputable instance instDistribLatticeOrderedMinCutTuple (G : Digraph V) [DecidableRel G.Adj]
    (s t : V) (k : ℕ) : DistribLattice (OrderedMinCutTuple G s t k) where
  le C₁ C₂ := ∀ i : Fin k, C₁.cuts i ≤ C₂.cuts i
  le_refl C i := le_rfl
  le_trans _ _ _ h1 h2 i := (h1 i).trans (h2 i)
  le_antisymm _ _ h1 h2 := OrderedMinCutTuple.ext (funext fun i => le_antisymm (h1 i) (h2 i))
  sup C₁ C₂ := ⟨fun i => C₁.cuts i ⊔ C₂.cuts i,
    fun _ _ hij => sup_le_sup (C₁.mono hij) (C₂.mono hij)⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 i := sup_le (h1 i) (h2 i)
  inf C₁ C₂ := ⟨fun i => C₁.cuts i ⊓ C₂.cuts i,
    fun _ _ hij => inf_le_inf (C₁.mono hij) (C₂.mono hij)⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 i := le_inf (h1 i) (h2 i)
  le_sup_inf C₁ C₂ C₃ i := le_sup_inf

/-- Componentwise join formula on `OrderedMinCutTuple`. -/
@[simp]
theorem orderedMinCutTuple_sup_cuts {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (C₁ C₂ : OrderedMinCutTuple G s t k) (i : Fin k) :
    (C₁ ⊔ C₂).cuts i = C₁.cuts i ⊔ C₂.cuts i := rfl

/-- Componentwise meet formula on `OrderedMinCutTuple`. -/
@[simp]
theorem orderedMinCutTuple_inf_cuts {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (C₁ C₂ : OrderedMinCutTuple G s t k) (i : Fin k) :
    (C₁ ⊓ C₂).cuts i = C₁.cuts i ⊓ C₂.cuts i := rfl

/-- Componentwise order characterization on `OrderedMinCutTuple`. -/
theorem orderedMinCutTuple_le_iff {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    {C₁ C₂ : OrderedMinCutTuple G s t k} :
    C₁ ≤ C₂ ↔ ∀ i : Fin k, C₁.cuts i ≤ C₂.cuts i := Iff.rfl

/-- Single pairwise swap step `(X_i, X_j) ↦ (X_i ⊓ X_j, X_i ⊔ X_j)` in Algorithm 2 (`LRO`,
`main.tex:1365-1366`). -/
noncomputable def lroSwap {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (i j : Fin k) (C : Fin k → MinCut G s t) : Fin k → MinCut G s t :=
  fun r =>
    if r = i then C i ⊓ C j
    else if r = j then C i ⊔ C j
    else C r

/-- `lroSwap` preserves all edge multiplicities when `i ≠ j`. -/
theorem edgeMult_lroSwap {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    {i j : Fin k} (hij : i ≠ j) (C : Fin k → MinCut G s t) (e : V × V) :
    edgeMult (fun r => (lroSwap i j C r).edges) e = edgeMult (fun r => (C r).edges) e := by
  simp only [edgeMult_eq_card_filter, Finset.card_filter]
  have hsplit : ∀ f : Fin k → ℕ,
      ∑ r : Fin k, f r = f i + f j + ∑ r ∈ (Finset.univ.erase i).erase j, f r := by
    intro f
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem, add_assoc]
  rw [hsplit, hsplit]
  have hrest : ∑ r ∈ (Finset.univ.erase i).erase j,
      (if e ∈ (lroSwap i j C r).edges then 1 else 0) =
      ∑ r ∈ (Finset.univ.erase i).erase j, (if e ∈ (C r).edges then 1 else 0) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp [lroSwap, hri, hrj]
  rw [hrest]
  simp only [lroSwap, ↓reduceIte, hij.symm]
  have hind := minCut_indicator_sup_add_inf (C i) (C j) e
  omega

/-- Inner loop of Algorithm 2 (`LRO`, `main.tex:1363-1367`). -/
noncomputable def lroInner {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (i : Fin k) : ∀ m : ℕ, m ≤ k → (Fin k → MinCut G s t) → (Fin k → MinCut G s t)
  | 0, _, C => C
  | m + 1, hm, C =>
    let C' := lroInner i m (by omega) C
    if _hlt : i.1 < m then lroSwap i ⟨m, by omega⟩ C' else C'

/-- Outer loop of Algorithm 2 (`LRO`, `main.tex:1361-1369`). -/
noncomputable def lroLoop {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ} :
    ∀ m : ℕ, m ≤ k → (Fin k → MinCut G s t) → (Fin k → MinCut G s t)
  | 0, _, C => C
  | m + 1, hm, C =>
    let C' := lroLoop m (by omega) C
    lroInner ⟨m, by omega⟩ k le_rfl C'

/-- **Algorithm 2 (`LRO`)** (Appendix A.1, `main.tex:1356-1373`): transforms any `k`-tuple
`C ∈ U^k` of minimum `s`–`t` cuts into a left-right ordered `k`-tuple with identical edge
multiplicities. -/
noncomputable def lro {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (C : Fin k → MinCut G s t) : Fin k → MinCut G s t :=
  lroLoop k le_rfl C

private theorem lroInner_spec {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (i : Fin k) : ∀ (m : ℕ) (hm : m ≤ k) (C : Fin k → MinCut G s t),
    (∀ e, edgeMult (fun r => (lroInner i m hm C r).edges) e =
      edgeMult (fun r => (C r).edges) e) ∧
    (∀ r : Fin k, r.1 < i.1 → lroInner i m hm C r = C r) ∧
    (∀ (L : MinCut G s t), (∀ r : Fin k, i.1 ≤ r.1 → L ≤ C r) →
      ∀ r : Fin k, i.1 ≤ r.1 → L ≤ lroInner i m hm C r) ∧
    (∀ j : Fin k, i.1 ≤ j.1 → j.1 < m → lroInner i m hm C i ≤ lroInner i m hm C j) := by
  intro m
  induction m with
  | zero =>
    intro hm C
    exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ h => h, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm C
    obtain ⟨hmult, hlt_eq, hlb, hord⟩ := ih (by omega) C
    simp only [lroInner]
    split_ifs with hlt
    · set C' := lroInner i m (by omega) C
      set jm : Fin k := ⟨m, by omega⟩
      have hne : i ≠ jm := fun h => by have := congrArg Fin.val h; dsimp [jm] at this; omega
      refine ⟨fun e => (edgeMult_lroSwap hne C' e).trans (hmult e), fun r hr => ?_,
        fun L hL r hr => ?_, fun j hij hjm => ?_⟩
      · have hri : r ≠ i := fun h => by subst h; omega
        have hrj : r ≠ jm := fun h => by subst h; dsimp [jm] at hr; omega
        simp only [lroSwap, hri, hrj, ↓reduceIte]
        exact hlt_eq r hr
      · have hC' := hlb L hL
        simp only [lroSwap]
        split_ifs with h1 h2
        · exact le_inf (hC' i le_rfl) (hC' jm (by dsimp [jm]; omega))
        · exact le_sup_of_le_left (hC' i le_rfl)
        · exact hC' r hr
      · simp only [lroSwap, ↓reduceIte]
        by_cases hji : j = i
        · subst hji; simp
        · by_cases hjj : j = jm
          · subst hjj; simp [hne.symm]
          · simp only [hji, hjj, ↓reduceIte]
            have hjlt : j.1 < m := by
              have : j.1 ≠ m := fun h => hjj (Fin.ext h)
              omega
            exact inf_le_of_left_le (hord j hij hjlt)
    · refine ⟨hmult, hlt_eq, hlb, fun j hij hjm => ?_⟩
      by_cases hjeq : j = i
      · subst hjeq; exact le_rfl
      · exfalso; omega

private theorem lroLoop_spec {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ k) (C : Fin k → MinCut G s t),
    (∀ e, edgeMult (fun r => (lroLoop m hm C r).edges) e =
      edgeMult (fun r => (C r).edges) e) ∧
    (∀ i j : Fin k, i.1 < m → i ≤ j → lroLoop m hm C i ≤ lroLoop m hm C j) := by
  intro m
  induction m with
  | zero =>
    intro hm C
    exact ⟨fun _ => rfl, fun _ _ hi _ => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm C
    obtain ⟨hmult, hord⟩ := ih (by omega) C
    let C' := lroLoop m (by omega) C
    let im : Fin k := ⟨m, by omega⟩
    have him_val : im.1 = m := rfl
    obtain ⟨hmult2, hlt_eq, hlb, hord2⟩ := lroInner_spec im k le_rfl C'
    refine ⟨fun e => (hmult2 e).trans (hmult e), fun i j him hij => ?_⟩
    change lroInner im k le_rfl C' i ≤ lroInner im k le_rfl C' j
    by_cases him_lt : i.1 < m
    · rw [hlt_eq i (by omega)]
      by_cases hjm_lt : j.1 < m
      · rw [hlt_eq j (by omega)]; exact hord i j him_lt hij
      · exact hlb (C' i) (fun r hr => hord i r him_lt (Fin.le_def.mpr (by omega))) j (by omega)
    · have hi_eq : i = im := Fin.ext (by omega)
      subst hi_eq
      exact hord2 j hij j.2

/-- **Proposition 3.1** (Section 3, `main.tex:383-385`, proved via Algorithm 2 `LRO`): for every
`k`-tuple `C` of minimum `s`–`t` cuts, there exists a left-right ordered `k`-tuple
`Ĉ ∈ U_lr^k` with the exact same edge multiplicities `μ_e(Ĉ) = μ_e(C)` for all `e`. -/
theorem proposition_leftRightOrder {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (C : Fin k → MinCut G s t) :
    ∃ C' : OrderedMinCutTuple G s t k,
      ∀ e : V × V,
        edgeMult (fun i => (C'.cuts i).edges) e = edgeMult (fun i => (C i).edges) e := by
  obtain ⟨hmult, hord⟩ := lroLoop_spec k le_rfl C
  exact ⟨⟨lro C, fun i j hij => hord i j i.2 hij⟩, hmult⟩

/-- **Corollary 3.2 (Sum diversity)** (Section 3, `main.tex:396-398`): for any `C ∈ U^k`, there
exists a left-right ordered `C' ∈ U_lr^k` achieving the exact same `d_sum` and `d̂_sum`. -/
theorem corollary_solutionSpace_dSum {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (C : Fin k → MinCut G s t) :
    ∃ C' : OrderedMinCutTuple G s t k,
      dSum (fun i => (C'.cuts i).edges) = dSum (fun i => (C i).edges) ∧
      dSumHat (fun i => (C'.cuts i).edges) = dSumHat (fun i => (C i).edges) := by
  obtain ⟨C', hmult⟩ := proposition_leftRightOrder C
  have hhat : dSumHat (fun i => (C'.cuts i).edges) = dSumHat (fun i => (C i).edges) := by
    rw [dSumHat_eq_sum_superset (E := arcSet G) (by
        intro e he; rw [mem_edgeUnion] at he; obtain ⟨i, hi⟩ := he
        exact (C'.cuts i).isMin.isSTCut.subset_arcSet hi),
      dSumHat_eq_sum_superset (E := arcSet G) (by
        intro e he; rw [mem_edgeUnion] at he; obtain ⟨i, hi⟩ := he
        exact (C i).isMin.isSTCut.subset_arcSet hi)]
    exact Finset.sum_congr rfl fun e _ => by rw [hmult e]
  have h1 := dSum_add_two_mul_dSumHat (C := fun i => (C'.cuts i).edges)
    (lam := minCutSize G s t) fun i => (C'.cuts i).isMin.card_eq_minCutSize
  have h2 := dSum_add_two_mul_dSumHat (C := fun i => (C i).edges)
    (lam := minCutSize G s t) fun i => (C i).isMin.card_eq_minCutSize
  exact ⟨C', by omega, hhat⟩

/-- **Corollary 3.2 (Coverage diversity)** (Section 3, `main.tex:396-398`): for any `C ∈ U^k`,
there exists a left-right ordered `C' ∈ U_lr^k` achieving the exact same `d_cov` and `d̂_cov`. -/
theorem corollary_solutionSpace_dCov {G : Digraph V} [DecidableRel G.Adj] {s t : V} {k : ℕ}
    (C : Fin k → MinCut G s t) :
    ∃ C' : OrderedMinCutTuple G s t k,
      dCov (fun i => (C'.cuts i).edges) = dCov (fun i => (C i).edges) ∧
      dCovHat (fun i => (C'.cuts i).edges) = dCovHat (fun i => (C i).edges) := by
  obtain ⟨C', hmult⟩ := proposition_leftRightOrder C
  have hhat : dCovHat (fun i => (C'.cuts i).edges) = dCovHat (fun i => (C i).edges) := by
    rw [dCovHat_eq_sum_superset (E := arcSet G) (by
        intro e he; rw [mem_edgeUnion] at he; obtain ⟨i, hi⟩ := he
        exact (C'.cuts i).isMin.isSTCut.subset_arcSet hi),
      dCovHat_eq_sum_superset (E := arcSet G) (by
        intro e he; rw [mem_edgeUnion] at he; obtain ⟨i, hi⟩ := he
        exact (C i).isMin.isSTCut.subset_arcSet hi)]
    exact Finset.sum_congr rfl fun e _ => by rw [hmult e]
  have h1 := dCov_add_dCovHat (C := fun i => (C'.cuts i).edges)
    (lam := minCutSize G s t) fun i => (C'.cuts i).isMin.card_eq_minCutSize
  have h2 := dCov_add_dCovHat (C := fun i => (C i).edges)
    (lam := minCutSize G s t) fun i => (C i).isMin.card_eq_minCutSize
  exact ⟨C', by omega, hhat⟩

end MinCutLattice

end Papers.arxiv_2303_07290
