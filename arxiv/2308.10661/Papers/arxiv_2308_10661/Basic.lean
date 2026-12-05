module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikio Ichishima, Francesc A.
   Muntaner-Batle, "On the super edge-magicness of graphs with a specific degree sequence",
   arXiv:2308.10661, https://arxiv.org/abs/2308.10661. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Basic
public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Intervals
public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Parity
public import Mathlib.Data.List.Sort

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Super Edge-Magicness of Graphs with Specific Degree Sequence

Formalization of the degree sequence $4, 2, 2, \ldots, 2$, the consecutive edge-sum
characterization of super edge-magic graphs, the even-degree $2 \pmod 4$ parity obstruction,
and the non-super-edge-magicness of graphs of even order $n \geq 6$ with degree sequence
$4, 2, 2, \ldots, 2$, from Rikio Ichishima and Francesc A. Muntaner-Batle, *On the super
edge-magicness of graphs with a specific degree sequence* (`arXiv:2308.10661`), under standard Lean
axioms.

## Main declarations

- **Degree sequence API**:
  `Papers.arxiv_2308_10661.HasDegreeSequence`,
  `Papers.arxiv_2308_10661.hasDegreeSequence_def`,
  `Papers.arxiv_2308_10661.hasDegreeSequence_iff`,
  `Papers.arxiv_2308_10661.HasSpecificDegreeSequence`,
  `Papers.arxiv_2308_10661.hasSpecificDegreeSequence_def`,
  `Papers.arxiv_2308_10661.hasSpecificDegreeSequence_iff`,
  `Papers.arxiv_2308_10661.HasSpecificDegreeSequence.center_unique`,
  `Papers.arxiv_2308_10661.HasSpecificDegreeSequence.pos_card`,
  `Papers.arxiv_2308_10661.HasSpecificDegreeSequence.five_le_card`,
  `Papers.arxiv_2308_10661.HasSpecificDegreeSequence.six_le_card_of_even`,
  `Papers.arxiv_2308_10661.HasSpecificDegreeSequence.even_degree`,
  `Papers.arxiv_2308_10661.HasSpecificDegreeSequence.card_edgeFinset_eq`,
  `Papers.arxiv_2308_10661.HasSpecificDegreeSequence.ncard_edgeSet_eq`,
  `Papers.arxiv_2308_10661.HasSpecificDegreeSequence.edgeSet_nonempty`,
  `Papers.arxiv_2308_10661.hasSpecificDegreeSequence_iff_multiset`,
  `Papers.arxiv_2308_10661.hasSpecificDegreeSequence_iff_hasDegreeSequence`,
  `Papers.arxiv_2308_10661.Iso.hasSpecificDegreeSequence_iff`.
- **Weighted degree sum and candidate valence identities**:
  `Papers.arxiv_2308_10661.sum_degree_mul_of_deg_four`,
  `Papers.arxiv_2308_10661.candidateValence_of_deg_four`.
- **Preliminary characterizations and parity obstruction**:
  `Papers.arxiv_2308_10661.lemma_trivial`,
  `Papers.arxiv_2308_10661.lemma_trivial_extension`,
  `Papers.arxiv_2308_10661.lemma_not_SEM`.
- **Main non-existence theorem for even order**:
  `Papers.arxiv_2308_10661.theorem_main_1`,
  `Papers.arxiv_2308_10661.theorem_main_1_of_hasDegreeSequence`.

## Source correspondence

Corresponds to `main.tex` (Sections 1 and 2):
- Section 1, `\label{trivial}`: `Papers.arxiv_2308_10661.lemma_trivial` and
  `Papers.arxiv_2308_10661.lemma_trivial_extension`.
- Section 1, degree sequence $4, 2, 2, \ldots, 2$:
  `Papers.arxiv_2308_10661.HasDegreeSequence`,
  `Papers.arxiv_2308_10661.HasSpecificDegreeSequence`, and structural properties.
- Section 1, `\label{not_SEM}`: `Papers.arxiv_2308_10661.lemma_not_SEM`.
- Section 2, `\label{main_1}`: `Papers.arxiv_2308_10661.theorem_main_1` and
  `Papers.arxiv_2308_10661.theorem_main_1_of_hasDegreeSequence`, using
  `Papers.arxiv_2308_10661.sum_degree_mul_of_deg_four` and
  `Papers.arxiv_2308_10661.candidateValence_of_deg_four`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2308_10661

/-! ### 1. Degree Sequence API -/

/-- A finite simple graph `G` has *degree sequence* `s : List ℕ` if `s` is sorted in
non-increasing order (`s.SortedGE`) and its underlying multiset equals the multiset of vertex
degrees of `G`. -/
def HasDegreeSequence {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (s : List ℕ) : Prop :=
  s.SortedGE ∧ (s : Multiset ℕ) = (Finset.univ : Finset V).val.map (fun v ↦ G.degree v)

/-- Definitional unfolding lemma for `HasDegreeSequence`. -/
lemma hasDegreeSequence_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (s : List ℕ) :
    HasDegreeSequence G s =
      (s.SortedGE ∧ (s : Multiset ℕ) = (Finset.univ : Finset V).val.map (fun v ↦ G.degree v)) :=
  by rfl

/-- Characterization of `HasDegreeSequence G s`. -/
@[simp, grind =]
lemma hasDegreeSequence_iff {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {s : List ℕ} :
    HasDegreeSequence G s ↔
      s.SortedGE ∧ (s : Multiset ℕ) = (Finset.univ : Finset V).val.map (fun v ↦ G.degree v) :=
  by exact Iff.rfl

/-- A finite simple graph `G` has the *specific degree sequence* $4, 2, 2, \ldots, 2$ if there
exists a vertex `w` of degree `4` such that every vertex `v ≠ w` has degree `2`. -/
def HasSpecificDegreeSequence {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Prop :=
  ∃ w : V, G.degree w = 4 ∧ ∀ v : V, v ≠ w → G.degree v = 2

/-- Definitional unfolding lemma for `HasSpecificDegreeSequence`. -/
lemma hasSpecificDegreeSequence_def {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    HasSpecificDegreeSequence G =
      (∃ w : V, G.degree w = 4 ∧ ∀ v : V, v ≠ w → G.degree v = 2) := by rfl

/-- Characterization of `HasSpecificDegreeSequence G`. -/
@[simp, grind =]
lemma hasSpecificDegreeSequence_iff {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] :
    HasSpecificDegreeSequence G ↔
      ∃ w : V, G.degree w = 4 ∧ ∀ v : V, v ≠ w → G.degree v = 2 := by exact Iff.rfl

/-- Uniqueness of the degree-`4` center vertex in a graph with degree sequence
$4, 2, 2, \ldots, 2$. -/
theorem HasSpecificDegreeSequence.center_unique {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {w₁ w₂ : V} (hw₁ : G.degree w₁ = 4)
    (hrest : ∀ v : V, v ≠ w₁ → G.degree v = 2) (hw₂ : G.degree w₂ = 4) :
    w₂ = w₁ := by
  by_contra hne
  have h2 := hrest w₂ hne
  have heq : G.degree w₂ = G.degree w₁ := hw₂.trans hw₁.symm
  omega

/-- Any graph with degree sequence $4, 2, 2, \ldots, 2$ has positive order. -/
theorem HasSpecificDegreeSequence.pos_card {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hdeg : HasSpecificDegreeSequence G) :
    0 < Fintype.card V := by
  obtain ⟨w, -, -⟩ := hdeg
  exact Fintype.card_pos_iff.mpr ⟨w⟩

/-- Any simple graph with degree sequence $4, 2, 2, \ldots, 2$ has at least `5` vertices. -/
theorem HasSpecificDegreeSequence.five_le_card {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hdeg : HasSpecificDegreeSequence G) :
    5 ≤ Fintype.card V := by
  obtain ⟨w, hw, -⟩ := hdeg
  have hlt := G.degree_lt_card_verts w
  omega

/-- Any simple graph of even order with degree sequence $4, 2, 2, \ldots, 2$ has at least `6`
vertices. -/
theorem HasSpecificDegreeSequence.six_le_card_of_even {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (heven : Even (Fintype.card V)) (hdeg : HasSpecificDegreeSequence G) :
    6 ≤ Fintype.card V := by
  have h5 := hdeg.five_le_card
  obtain ⟨m, hm⟩ := heven
  omega

/-- Every vertex in a graph with degree sequence $4, 2, 2, \ldots, 2$ has even degree. -/
theorem HasSpecificDegreeSequence.even_degree {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hdeg : HasSpecificDegreeSequence G) :
    ∀ v : V, Even (G.degree v) := by
  obtain ⟨w, hw, hrest⟩ := hdeg
  intro v
  by_cases hv : v = w
  · subst hv
    rw [hw]
    exact ⟨2, rfl⟩
  · rw [hrest v hv]
    exact ⟨1, rfl⟩

/-- A graph of order `n` with degree sequence $4, 2, 2, \ldots, 2$ has `n + 1` edges. -/
theorem HasSpecificDegreeSequence.card_edgeFinset_eq {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (hdeg : HasSpecificDegreeSequence G) :
    #G.edgeFinset = Fintype.card V + 1 := by
  classical
  have hpos : 0 < Fintype.card V := hdeg.pos_card
  obtain ⟨w, hw, hrest⟩ := hdeg
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v : V, G.degree v =
      G.degree w + ∑ v ∈ Finset.univ.erase w, G.degree v :=
    (Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v) (Finset.mem_univ w)).symm
  have herase : ∑ v ∈ Finset.univ.erase w, G.degree v = (Fintype.card V - 1) * 2 := by
    have hcongr : ∑ v ∈ Finset.univ.erase w, G.degree v =
        ∑ _v ∈ Finset.univ.erase w, 2 :=
      Finset.sum_congr rfl fun v hv ↦ hrest v (Finset.ne_of_mem_erase hv)
    rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ w),
      Finset.card_univ]
  have hsub : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel hpos
  omega

/-- Edge-set cardinality (`G.edgeSet.ncard`) for a graph with degree sequence
$4, 2, 2, \ldots, 2$. -/
theorem HasSpecificDegreeSequence.ncard_edgeSet_eq {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (hdeg : HasSpecificDegreeSequence G) :
    G.edgeSet.ncard = Fintype.card V + 1 := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact hdeg.card_edgeFinset_eq

/-- Every graph with degree sequence $4, 2, 2, \ldots, 2$ has nonempty edge set. -/
theorem HasSpecificDegreeSequence.edgeSet_nonempty {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (hdeg : HasSpecificDegreeSequence G) :
    G.edgeSet.Nonempty := by
  have hpos : 0 < #G.edgeFinset := by rw [hdeg.card_edgeFinset_eq]; positivity
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  exact ⟨e, G.mem_edgeFinset.mp he⟩

/-- Multiset characterization of `HasSpecificDegreeSequence G`. -/
theorem hasSpecificDegreeSequence_iff_multiset {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    HasSpecificDegreeSequence G ↔
      (Finset.univ : Finset V).val.map (fun v ↦ G.degree v) =
        4 ::ₘ Multiset.replicate (Fintype.card V - 1) 2 := by
  classical
  constructor
  · rintro ⟨w, hw, hrest⟩
    rw [← Finset.insert_erase (Finset.mem_univ w),
      Finset.insert_val_of_notMem (Finset.notMem_erase w _), Multiset.map_cons, hw]
    congr 1
    rw [Multiset.eq_replicate]
    refine ⟨?_, fun d hd ↦ ?_⟩
    · rw [Multiset.card_map, Finset.card_val, Finset.card_erase_of_mem (Finset.mem_univ w),
        Finset.card_univ]
    · obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hd
      exact hrest v (Finset.ne_of_mem_erase hv)
  · intro h
    have h4 : 4 ∈ (Finset.univ : Finset V).val.map (fun v ↦ G.degree v) := by
      rw [h]
      exact Multiset.mem_cons_self 4 _
    obtain ⟨w, -, hw⟩ := Multiset.mem_map.mp h4
    refine ⟨w, hw, fun v hv ↦ ?_⟩
    have huniv : (Finset.univ : Finset V).val.map (fun v ↦ G.degree v) =
        4 ::ₘ (Finset.univ.erase w).val.map (fun v ↦ G.degree v) := by
      nth_rw 1 [← Finset.insert_erase (Finset.mem_univ w)]
      rw [Finset.insert_val_of_notMem (Finset.notMem_erase w _), Multiset.map_cons, hw]
    have herase : (Finset.univ.erase w).val.map (fun v ↦ G.degree v) =
        Multiset.replicate (Fintype.card V - 1) 2 :=
      (Multiset.cons_inj_right 4).mp (huniv.symm.trans h)
    have hmem : G.degree v ∈ Multiset.replicate (Fintype.card V - 1) 2 := by
      rw [← herase]
      exact Multiset.mem_map_of_mem (fun v ↦ G.degree v)
        (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
    exact (Multiset.mem_replicate.mp hmem).2

/-- Equivalence between `HasSpecificDegreeSequence G` and `HasDegreeSequence` with the list
`4 :: List.replicate (Fintype.card V - 1) 2`. -/
theorem hasSpecificDegreeSequence_iff_hasDegreeSequence {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] :
    HasSpecificDegreeSequence G ↔
      HasDegreeSequence G (4 :: List.replicate (Fintype.card V - 1) 2) := by
  rw [hasDegreeSequence_iff, hasSpecificDegreeSequence_iff_multiset]
  have hsort : (4 :: List.replicate (Fintype.card V - 1) 2).SortedGE := by
    rw [List.sortedGE_cons]
    refine ⟨fun b hb ↦ ?_,
      (List.pairwise_replicate (R := (· ≥ ·)).mpr (Or.inr le_rfl)).sortedGE⟩
    rw [(List.mem_replicate.mp hb).2]
    decide
  have hcoe : ((4 :: List.replicate (Fintype.card V - 1) 2 : List ℕ) : Multiset ℕ) =
      4 ::ₘ Multiset.replicate (Fintype.card V - 1) 2 := by
    rw [← Multiset.coe_replicate]
    rfl
  rw [hcoe, eq_comm]
  exact ⟨fun h ↦ ⟨hsort, h⟩, fun h ↦ h.2⟩

/-- Graph isomorphisms preserve and reflect `HasSpecificDegreeSequence`. -/
theorem Iso.hasSpecificDegreeSequence_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    HasSpecificDegreeSequence G ↔ HasSpecificDegreeSequence H := by
  constructor
  · rintro ⟨w, hw, hrest⟩
    refine ⟨φ w, ?_, fun u hu ↦ ?_⟩
    · rw [φ.degree_eq, hw]
    · have hne : φ.symm u ≠ w := fun h ↦ hu (by rw [← h, φ.apply_symm_apply])
      have hdeg := hrest (φ.symm u) hne
      rw [← φ.degree_eq, φ.apply_symm_apply] at hdeg
      exact hdeg
  · rintro ⟨w, hw, hrest⟩
    refine ⟨φ.symm w, ?_, fun v hv ↦ ?_⟩
    · have hdeg := φ.degree_eq (φ.symm w)
      rw [φ.apply_symm_apply] at hdeg
      exact hdeg.symm.trans hw
    · have hne : φ v ≠ w := fun h ↦ hv (by rw [← h, φ.symm_apply_apply])
      rw [← φ.degree_eq]
      exact hrest (φ v) hne

/-! ### 2. Weighted Degree Sum and Candidate Valence Identities -/

private lemma two_mul_sum_Icc_eq (n m : ℕ) :
    2 * ∑ i ∈ Finset.Icc (n + 1) (n + m), i = m * (2 * n + m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc (n + 1) (n + (m + 1)) =
        insert (n + m + 1) (Finset.Icc (n + 1) (n + m)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + m + 1 ∉ Finset.Icc (n + 1) (n + m) := by
      simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    ring

/-- Weighted degree sum identity for a graph with degree sequence $4, 2, 2, \ldots, 2$ and
degree-`4` vertex `w` under a bijective vertex labeling `g : V → {1, ..., |V|}`. -/
theorem sum_degree_mul_of_deg_four {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {w : V} (hw : G.degree w = 4)
    (hrest : ∀ v : V, v ≠ w → G.degree v = 2) {g : V → ℕ}
    (hg : Set.BijOn g Set.univ (Set.Icc 1 (Fintype.card V))) :
    2 * (∑ v : V, G.degree v * g v) = 2 * Fintype.card V * (Fintype.card V + 1) + 4 * g w := by
  classical
  have hsplit : ∑ v : V, G.degree v * g v =
      G.degree w * g w + ∑ v ∈ Finset.univ.erase w, G.degree v * g v :=
    (Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v * g v) (Finset.mem_univ w)).symm
  rw [hw] at hsplit
  have herase : ∑ v ∈ Finset.univ.erase w, G.degree v * g v =
      ∑ v ∈ Finset.univ.erase w, 2 * g v :=
    Finset.sum_congr rfl fun v hv ↦ by rw [hrest v (Finset.ne_of_mem_erase hv)]
  have hsum_v : ∑ v : V, 2 * g v =
      2 * g w + ∑ v ∈ Finset.univ.erase w, 2 * g v :=
    (Finset.add_sum_erase Finset.univ (fun v ↦ 2 * g v) (Finset.mem_univ w)).symm
  rw [← Finset.mul_sum] at hsum_v
  have hdeg_sum : ∑ v : V, G.degree v * g v = 2 * (∑ v : V, g v) + 2 * g w := by
    omega
  have hbij : ∑ v : V, g v = ∑ i ∈ Finset.Icc 1 (Fintype.card V), i := by
    refine Finset.sum_bij (s := (Finset.univ : Finset V))
      (t := Finset.Icc 1 (Fintype.card V)) (fun v _ ↦ g v)
      (fun v _ ↦ Finset.mem_Icc.mpr (hg.mapsTo (Set.mem_univ v)))
      (fun u _ v _ huv ↦ hg.injOn (Set.mem_univ u) (Set.mem_univ v) huv)
      (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨v, -, rfl⟩ := hg.surjOn (Finset.mem_Icc.mp hi)
    exact ⟨v, Finset.mem_univ v, rfl⟩
  have htri : 2 * ∑ i ∈ Finset.Icc 1 (Fintype.card V), i =
      Fintype.card V * (Fintype.card V + 1) := by
    simpa using two_mul_sum_Icc_eq 0 (Fintype.card V)
  rw [hdeg_sum, hbij, mul_add, htri]
  ring

/-- Closed-form expression for the rational candidate valence when `G` has degree sequence
$4, 2, 2, \ldots, 2$ with degree-`4` vertex `w` and `g : V → {1, ..., |V|}` is bijective. -/
theorem candidateValence_of_deg_four {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {w : V} (hw : G.degree w = 4)
    (hrest : ∀ v : V, v ≠ w → G.degree v = 2) {g : V → ℕ}
    (hg : Set.BijOn g Set.univ (Set.Icc 1 (Fintype.card V))) :
    ((∑ u : V, (G.neighborSet u).ncard * g u +
        ∑ i ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard), i : ℕ) : ℚ) /
        (G.edgeSet.ncard : ℚ) =
      (((Fintype.card V + 1) * (5 * Fintype.card V + 2) + 4 * g w : ℕ) : ℚ) /
        ((2 * (Fintype.card V + 1) : ℕ) : ℚ) := by
  have hdeg : HasSpecificDegreeSequence G := ⟨w, hw, hrest⟩
  have hedge : G.edgeSet.ncard = Fintype.card V + 1 := hdeg.ncard_edgeSet_eq
  have hncard_sum : ∑ u : V, (G.neighborSet u).ncard * g u = ∑ u : V, G.degree u * g u :=
    Finset.sum_congr rfl fun u _ ↦ by rw [G.ncard_neighborSet u]
  have hdeg_mul := sum_degree_mul_of_deg_four hw hrest hg
  have hedge_sum :
      2 * ∑ i ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard), i =
        (Fintype.card V + 1) * (3 * Fintype.card V + 2) := by
    rw [hedge, two_mul_sum_Icc_eq]
    ring
  have hnum :
      2 * ((∑ u : V, G.degree u * g u) +
        ∑ i ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard), i) =
        (Fintype.card V + 1) * (5 * Fintype.card V + 2) + 4 * g w := by
    rw [mul_add, hdeg_mul, hedge_sum]
    ring
  rw [hncard_sum, hedge]
  rw [hedge] at hnum
  have hne : ((Fintype.card V + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hnumQ :
      (((∑ u : V, G.degree u * g u +
        ∑ i ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + (Fintype.card V + 1)), i : ℕ) :
          ℚ) * 2) =
        (((Fintype.card V + 1) * (5 * Fintype.card V + 2) + 4 * g w : ℕ) : ℚ) := by
    exact_mod_cast (mul_comm _ 2).trans hnum
  push_cast at hnumQ ⊢
  field_simp
  linarith

/-! ### 3. Preliminary Characterizations and Parity Obstruction -/

/-- Characterization of super edge-magic finite graphs via vertex bijections inducing consecutive
edge sums. -/
theorem lemma_trivial {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.IsSuperEdgeMagic ↔
      ∃ f : V → ℕ, Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) ∧
        ∃ s : ℕ, G.inducedEdgeSums f = Set.Ico s (s + G.edgeSet.ncard) := by
  rw [SimpleGraph.isSuperEdgeMagic_iff_exists_consecutive_Ico]
  exact ⟨fun ⟨f, s, hf, hs⟩ ↦ ⟨f, hf, s, hs⟩, fun ⟨f, hf, s, hs⟩ ↦ ⟨f, s, hf, hs⟩⟩

/-- Explicit extension of a consecutive-edge-sum vertex labeling to a super edge-magic labeling of
`G` with valence `Fintype.card V + G.edgeSet.ncard + s`, together with the minimum and explicit
range of `G.inducedEdgeSums f` when `G` has at least one edge. -/
theorem lemma_trivial_extension {V : Type*} [Fintype V] {G : SimpleGraph V} {f : V → ℕ} {s : ℕ}
    (hf : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)))
    (hs : G.inducedEdgeSums f = Set.Ico s (s + G.edgeSet.ncard)) :
    (∃ fExt : V ⊕ G.edgeSet → ℕ,
      (∀ v, fExt (Sum.inl v) = f v) ∧
        G.IsSuperEdgeMagicLabeling fExt (Fintype.card V + G.edgeSet.ncard + s)) ∧
      (G.edgeSet.Nonempty →
        IsLeast (G.inducedEdgeSums f) s ∧
        G.inducedEdgeSums f =
          {x | ∃ i ∈ Set.Icc 1 G.edgeSet.ncard,
            x = (Fintype.card V + G.edgeSet.ncard + s) - (Fintype.card V + i)}) := by
  by_cases hne : G.edgeSet.Nonempty
  · have hpos : 0 < G.edgeSet.ncard := hne.ncard_pos (Set.toFinite _)
    have hIcc : G.inducedEdgeSums f = Set.Icc s (s + G.edgeSet.ncard - 1) := by
      rw [hs]
      ext x
      simp only [Set.mem_Ico, Set.mem_Icc]
      omega
    obtain ⟨fExt, ⟨hfExt, hF⟩, -⟩ :=
      G.exists_isSuperEdgeMagicLabeling_of_inducedEdgeSums_eq_Icc hne hf hIcc
    refine ⟨⟨fExt, fun v ↦ congrFun hfExt v, hF⟩, fun _ ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [hs]
      exact ⟨le_rfl, Nat.lt_add_of_pos_right hpos⟩
    · intro x hx
      rw [hs] at hx
      exact hx.1
    · rw [hs]
      ext x
      constructor
      · rintro ⟨hx1, hx2⟩
        exact ⟨s + G.edgeSet.ncard - x, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
        exact ⟨by omega, by omega⟩
  · have hemp : G.edgeSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hq : G.edgeSet.ncard = 0 := by rw [hemp, Set.ncard_empty]
    let fExt : V ⊕ G.edgeSet → ℕ :=
      Sum.elim f (fun e ↦ (Set.notMem_empty e.1 (hemp ▸ e.2)).elim)
    refine ⟨⟨fExt, fun _ ↦ rfl, ?_⟩, fun hne' ↦ absurd hne' hne⟩
    rw [SimpleGraph.isSuperEdgeMagicLabeling_iff, SimpleGraph.isEdgeMagicLabeling_iff, hq,
      add_zero]
    refine ⟨⟨⟨?_, ?_, fun y hy ↦ ?_⟩,
        fun u v huv ↦ (Set.notMem_empty s(u, v) (hemp ▸ huv)).elim⟩,
      fun v ↦ (hf.mapsTo trivial).2⟩
    · rintro (v | e) _
      · exact hf.mapsTo trivial
      · exact (Set.notMem_empty e.1 (hemp ▸ e.2)).elim
    · rintro (v₁ | e₁) _ (v₂ | e₂) _ hxy
      · exact congrArg Sum.inl (hf.injOn trivial trivial hxy)
      · exact (Set.notMem_empty e₂.1 (hemp ▸ e₂.2)).elim
      · exact (Set.notMem_empty e₁.1 (hemp ▸ e₁.2)).elim
      · exact (Set.notMem_empty e₁.1 (hemp ▸ e₁.2)).elim
    · obtain ⟨v, _, hv⟩ := hf.2.2 hy
      exact ⟨.inl v, trivial, hv⟩

/-- Parity obstruction: a finite graph whose vertices all have even degree and whose edge count is
congruent to `2` modulo `4` is not super edge-magic. -/
theorem lemma_not_SEM {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v : V, Even (G.degree v)) (hmod : #G.edgeFinset % 4 = 2) :
    ¬ G.IsSuperEdgeMagic :=
  G.not_isSuperEdgeMagic_of_forall_even_degree_of_mod_four heven hmod

/-! ### 4. Main Non-Existence Theorem for Even Order -/

/-- A graph of even order with degree sequence $4, 2, 2, \ldots, 2$ is not super edge-magic
(any such simple graph necessarily has order `n ≥ 6`). -/
theorem theorem_main_1 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V)) (hdeg : HasSpecificDegreeSequence G) :
    ¬ G.IsSuperEdgeMagic := by
  rw [SimpleGraph.isSuperEdgeMagic_iff]
  rintro ⟨f, k, hf⟩
  have hedge : G.edgeSet.ncard = Fintype.card V + 1 := hdeg.ncard_edgeSet_eq
  obtain ⟨w, hw, hrest⟩ := (hasSpecificDegreeSequence_iff).mp hdeg
  let g : V → ℕ := fun v ↦ f (Sum.inl v)
  have hg : Set.BijOn g Set.univ (Set.Icc 1 (Fintype.card V)) := hf.bijOn_vertex
  have hval := hf.ncard_edgeSet_mul_valence_eq
  have hncard_sum : ∑ u : V, (G.neighborSet u).ncard * g u = ∑ u : V, G.degree u * g u :=
    Finset.sum_congr rfl fun u _ ↦ by rw [G.ncard_neighborSet u]
  have hdeg_mul := sum_degree_mul_of_deg_four hw hrest hg
  have hedge_sum :
      2 * ∑ i ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard), i =
        (Fintype.card V + 1) * (3 * Fintype.card V + 2) := by
    rw [hedge, two_mul_sum_Icc_eq]
    ring
  obtain ⟨m, hm⟩ := heven
  have hmul : (Fintype.card V + 1) * k = (Fintype.card V + 1) * (5 * m + 1) + 2 * g w := by
    have h2 : 2 * ((Fintype.card V + 1) * k) =
        2 * ((Fintype.card V + 1) * (5 * m + 1) + 2 * g w) := by
      calc
        2 * ((Fintype.card V + 1) * k) = 2 * (G.edgeSet.ncard * k) := by rw [hedge]
        _ = 2 * (∑ v : V, (G.neighborSet v).ncard * g v) +
              2 * ∑ i ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard), i := by
          rw [hval, mul_add]
        _ = 2 * (∑ v : V, G.degree v * g v) +
              2 * ∑ i ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard), i := by
          rw [hncard_sum]
        _ = (2 * Fintype.card V * (Fintype.card V + 1) + 4 * g w) +
              (Fintype.card V + 1) * (3 * Fintype.card V + 2) := by
          rw [hdeg_mul, hedge_sum]
        _ = 2 * ((Fintype.card V + 1) * (5 * m + 1) + 2 * g w) := by
          rw [hm]
          ring
    omega
  have hgw_lo : 1 ≤ g w := hf.one_le_vertex w
  have hgw_hi : g w ≤ Fintype.card V := hf.vertex_le_card w
  rcases le_or_gt k (5 * m + 1) with hk_le | hk_gt
  · have hle : (Fintype.card V + 1) * k ≤ (Fintype.card V + 1) * (5 * m + 1) :=
      Nat.mul_le_mul_left _ hk_le
    omega
  · rcases le_or_gt (5 * m + 3) k with hk_ge | hk_lt
    · have hge : (Fintype.card V + 1) * (5 * m + 3) ≤ (Fintype.card V + 1) * k :=
        Nat.mul_le_mul_left _ hk_ge
      have hexp : (Fintype.card V + 1) * (5 * m + 3) =
          (Fintype.card V + 1) * (5 * m + 1) + 2 * (Fintype.card V + 1) := by ring
      omega
    · have hk_eq : k = 5 * m + 2 := by omega
      have hexp : (Fintype.card V + 1) * k =
          (Fintype.card V + 1) * (5 * m + 1) + (Fintype.card V + 1) := by
        rw [hk_eq]
        ring
      omega

/-- List-based degree sequence formulation: a graph of even order with degree sequence
`4 :: List.replicate (n - 1) 2` is not super edge-magic. -/
theorem theorem_main_1_of_hasDegreeSequence {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (heven : Even (Fintype.card V))
    (hdeg : HasDegreeSequence G (4 :: List.replicate (Fintype.card V - 1) 2)) :
    ¬ G.IsSuperEdgeMagic :=
  theorem_main_1 G heven ((hasSpecificDegreeSequence_iff_hasDegreeSequence G).mpr hdeg)

end Papers.arxiv_2308_10661

end
