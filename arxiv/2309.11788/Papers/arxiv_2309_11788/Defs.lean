module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Selig, Haoyue Zhu, "New
   combinatorial perspectives on MVP parking functions and their outcome map", arXiv:2309.11788,
   https://arxiv.org/abs/2309.11788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.MvpOutcome
public import PaperLib.Combinatorics.Words.DeletionDistance
public import TauCeti.Data.Finset.Inversions

import Mathlib.Tactic.FinCases

/-!
# Inversion Graphs, 1-Subgraphs, and MVP Parking Subgraph Maps

This module defines the `0`-indexed inversion set, left-inversion sets, inversion-set bridge
lemmas for `SimpleGraph.inversionGraph`, `1`-subgraphs, valid `1`-subgraphs, and the reciprocal
maps `pfToSub` and `subToPF` between parking functions and `1`-subgraphs of a permutation's
inversion graph, together with their basic API and concrete paper examples.

## Source correspondence

* Thomas Selig and Haoyue Zhu, *New combinatorial perspectives on MVP parking functions and their
  outcome map*, `arXiv:2309.11788` (`MVP_article.tex`):
  Section 1.2,
  Section 2.1 (`\label{ex:inversions}`, `1`-subgraphs), and
  Section 2.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11788

/-! ### Inversions, left-inversions, and inversion graphs -/

/-- The set of `0`-indexed inversions `(j, i)` of a permutation `π : Equiv.Perm (Fin n)`,
meaning `j < i` and `π i < π j`. -/
def invSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n)).inversions π

/-- Definitional unfolding of `invSet`. -/
theorem invSet_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    invSet π = (Finset.univ : Finset (Fin n)).inversions π := by
  rfl

/-- Membership characterization for `invSet`. -/
@[simp]
theorem mem_invSet {n : ℕ} {π : Equiv.Perm (Fin n)} {e : Fin n × Fin n} :
    e ∈ invSet π ↔ e.1 < e.2 ∧ π e.2 < π e.1 := by
  simp [invSet, Finset.mem_inversions]

/-- First coordinate is strictly smaller than second coordinate for every inversion pair. -/
theorem lt_of_mem_invSet {n : ℕ} {π : Equiv.Perm (Fin n)} {e : Fin n × Fin n}
    (he : e ∈ invSet π) :
    e.1 < e.2 :=
  (mem_invSet.mp he).1

/-- Image at the second coordinate is strictly smaller than at the first for every inversion. -/
theorem gt_of_mem_invSet {n : ℕ} {π : Equiv.Perm (Fin n)} {e : Fin n × Fin n}
    (he : e ∈ invSet π) :
    π e.2 < π e.1 :=
  (mem_invSet.mp he).2

/-- The identity permutation has no inversions. -/
theorem invSet_one (n : ℕ) : invSet (1 : Equiv.Perm (Fin n)) = ∅ := by
  ext e
  simp only [mem_invSet, Equiv.Perm.coe_one, id_eq, Finset.notMem_empty, iff_false, not_and,
    not_lt]
  exact le_of_lt

/-- The left-inversion set at vertex `i`: indices `j < i` with `π i < π j`. -/
def leftInv {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ (j, i) ∈ invSet π

/-- Definitional unfolding of `leftInv`. -/
theorem leftInv_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    leftInv π i = Finset.univ.filter fun j ↦ (j, i) ∈ invSet π := by
  rfl

/-- Membership characterization for `leftInv`. -/
@[simp]
theorem mem_leftInv {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n} :
    j ∈ leftInv π i ↔ j < i ∧ π i < π j := by
  simp [leftInv]

/-- Equivalence between `j ∈ leftInv π i` and `(j, i) ∈ invSet π`. -/
theorem mem_leftInv_iff_mem_invSet {n : ℕ} {π : Equiv.Perm (Fin n)} {i j : Fin n} :
    j ∈ leftInv π i ↔ (j, i) ∈ invSet π := by
  simp

/-- Adjacency in `SimpleGraph.inversionGraph π` expressed via `invSet π`. -/
theorem inversionGraph_adj_iff_mem_invSet {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    (SimpleGraph.inversionGraph π).Adj u v ↔ (u, v) ∈ invSet π ∨ (v, u) ∈ invSet π := by
  simp [SimpleGraph.inversionGraph_adj]

/-- Ordered adjacency characterization for `SimpleGraph.inversionGraph π`. -/
theorem inversionGraph_adj_iff_of_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {u v : Fin n} (huv : u < v) :
    (SimpleGraph.inversionGraph π).Adj u v ↔ (u, v) ∈ invSet π := by
  rw [inversionGraph_adj_iff_mem_invSet]
  constructor
  · rintro (h | h)
    · exact h
    · rw [mem_invSet] at h
      exact absurd (lt_trans huv h.1) (lt_irrefl u)
  · exact Or.inl

/-! ### 1-subgraphs and valid 1-subgraphs -/

/-- A subset `S` of directed inversion pairs `(j, i)` (`j < i`) is a `1`-subgraph of `G_π`
when `S ⊆ invSet π` and each right endpoint `i` has at most one incident left-arc `(j, i)`. -/
def IsOneSubgraph {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n)) : Prop :=
  S ⊆ invSet π ∧ ∀ i : Fin n, (S.filter fun e ↦ e.2 = i).card ≤ 1

/-- Definitional unfolding of `IsOneSubgraph`. -/
theorem isOneSubgraph_def {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n)) :
    IsOneSubgraph π S =
      (S ⊆ invSet π ∧ ∀ i : Fin n, (S.filter fun e ↦ e.2 = i).card ≤ 1) := by
  rfl

/-- Characterization of `IsOneSubgraph`. -/
@[simp]
theorem isOneSubgraph_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n × Fin n)} :
    IsOneSubgraph π S ↔ S ⊆ invSet π ∧ ∀ i : Fin n, (S.filter fun e ↦ e.2 = i).card ≤ 1 := by
  rfl

/-- Computable edge-wise characterization of `IsOneSubgraph`. -/
theorem isOneSubgraph_iff_forall {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} :
    IsOneSubgraph π S ↔
      (∀ e ∈ S, e.1 < e.2 ∧ π e.2 < π e.1) ∧
        ∀ i : Fin n, (S.filter fun e ↦ e.2 = i).card ≤ 1 := by
  simp [isOneSubgraph_iff, Finset.subset_iff]

instance instDecidableIsOneSubgraph {n : ℕ} (π : Equiv.Perm (Fin n))
    (S : Finset (Fin n × Fin n)) :
    Decidable (IsOneSubgraph π S) :=
  decidable_of_iff
    ((∀ e ∈ S, e.1 < e.2 ∧ π e.2 < π e.1) ∧
      ∀ i : Fin n, (S.filter fun e ↦ e.2 = i).card ≤ 1)
    isOneSubgraph_iff_forall.symm

/-- Every edge of a `1`-subgraph belongs to `invSet π`. -/
theorem IsOneSubgraph.subset_invSet {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} (hS : IsOneSubgraph π S) :
    S ⊆ invSet π :=
  hS.1

/-- Left endpoint is strictly less than right endpoint in any `1`-subgraph edge. -/
theorem IsOneSubgraph.lt_of_mem {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} (hS : IsOneSubgraph π S) {e : Fin n × Fin n} (he : e ∈ S) :
    e.1 < e.2 :=
  lt_of_mem_invSet (hS.1 he)

/-- Inversion image inequality for any edge of a `1`-subgraph. -/
theorem IsOneSubgraph.gt_of_mem {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} (hS : IsOneSubgraph π S) {e : Fin n × Fin n} (he : e ∈ S) :
    π e.2 < π e.1 :=
  gt_of_mem_invSet (hS.1 he)

/-- Uniqueness of the left endpoint for edges sharing right endpoint `i` in a `1`-subgraph. -/
theorem IsOneSubgraph.eq_of_mem {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} (hS : IsOneSubgraph π S) {i j₁ j₂ : Fin n}
    (h₁ : (j₁, i) ∈ S) (h₂ : (j₂, i) ∈ S) :
    j₁ = j₂ := by
  by_contra hne
  have hcard := hS.2 i
  let L := S.filter fun e : Fin n × Fin n ↦ e.2 = i
  have hsub : ({(j₁, i), (j₂, i)} : Finset (Fin n × Fin n)) ⊆ L := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, rfl⟩
  have hpair : ({(j₁, i), (j₂, i)} : Finset (Fin n × Fin n)).card = 2 :=
    Finset.card_pair (by intro h; exact hne (congr_arg Prod.fst h))
  have := (Finset.card_le_card hsub).trans hcard
  omega

/-- Any subset of a `1`-subgraph is again a `1`-subgraph. -/
theorem IsOneSubgraph.mono {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S T : Finset (Fin n × Fin n)} (hS : IsOneSubgraph π S) (hTS : T ⊆ S) :
    IsOneSubgraph π T := by
  refine ⟨hTS.trans hS.1, fun i ↦ ?_⟩
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hTS)).trans (hS.2 i)

/-- The empty edge set is a `1`-subgraph. -/
theorem isOneSubgraph_empty {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsOneSubgraph π ∅ := by
  simp

/-- A singleton edge `(j, i) ∈ invSet π` forms a `1`-subgraph. -/
theorem isOneSubgraph_singleton {n : ℕ} {π : Equiv.Perm (Fin n)} {e : Fin n × Fin n}
    (he : e ∈ invSet π) :
    IsOneSubgraph π {e} := by
  refine ⟨Finset.singleton_subset_iff.mpr he, fun i ↦ ?_⟩
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Inserting an edge into a `1`-subgraph yields a `1`-subgraph iff the edge is an inversion and
does not conflict at its right endpoint with any existing edge in `S`. -/
theorem isOneSubgraph_insert_iff {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} (hS : IsOneSubgraph π S) {e : Fin n × Fin n} :
    IsOneSubgraph π (insert e S) ↔
      e ∈ invSet π ∧ ∀ j : Fin n, (j, e.2) ∈ S → j = e.1 := by
  constructor
  · intro hins
    refine ⟨hins.1 (Finset.mem_insert_self e S), fun j hj ↦ ?_⟩
    exact hins.eq_of_mem (Finset.mem_insert_of_mem hj)
      (Finset.mem_insert_self e S)
  · rintro ⟨he, huniq⟩
    refine ⟨Finset.insert_subset_iff.mpr ⟨he, hS.1⟩, fun i ↦ ?_⟩
    by_cases hi : e.2 = i
    · rw [Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      by_cases heS : e ∈ S.filter fun x ↦ x.2 = i
      · rw [Finset.insert_eq_of_mem heS]
        exact hS.2 i
      · have hemp : S.filter (fun x : Fin n × Fin n ↦ x.2 = i) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxS, hxi⟩
          have hx1 := huniq x.1 (by rwa [hi, ← hxi])
          have hxeq : x = e := Prod.ext hx1 (hxi.trans hi.symm)
          rw [hxeq] at hxS hxi
          exact heS (Finset.mem_filter.mpr ⟨hxS, hxi⟩)
        rw [hemp]
        simp
    · rw [Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact hS.2 i

/-- Erasing an edge preserves `IsOneSubgraph`. -/
theorem isOneSubgraph_erase {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n × Fin n)}
    (hS : IsOneSubgraph π S) (e : Fin n × Fin n) :
    IsOneSubgraph π (S.erase e) :=
  hS.mono (Finset.erase_subset e S)

/-- The finite set of all `1`-subgraphs of `G_π`. -/
def oneSubgraphs {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Finset (Fin n × Fin n)) :=
  (invSet π).powerset.filter (IsOneSubgraph π)

/-- Definitional unfolding of `oneSubgraphs`. -/
theorem oneSubgraphs_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    oneSubgraphs π = (invSet π).powerset.filter (IsOneSubgraph π) := by
  rfl

/-- Membership characterization for `oneSubgraphs`. -/
@[simp]
theorem mem_oneSubgraphs {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n × Fin n)} :
    S ∈ oneSubgraphs π ↔ IsOneSubgraph π S := by
  simp only [oneSubgraphs, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-! ### The reciprocal maps `pfToSub` and `subToPF` -/

/-- Map `Ψ_{PF → Sub}` assigning to a preference vector `p` the inversion arcs `(j, i)` such
that car `π i` initially preferred spot `j`. -/
def pfToSub {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n → Fin n) : Finset (Fin n × Fin n) :=
  (invSet π).filter fun e ↦ p (π e.2) = e.1

/-- Definitional unfolding of `pfToSub`. -/
theorem pfToSub_def {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n → Fin n) :
    pfToSub π p = (invSet π).filter fun e ↦ p (π e.2) = e.1 := by
  rfl

/-- Membership characterization for `pfToSub`. -/
@[simp]
theorem mem_pfToSub {n : ℕ} {π : Equiv.Perm (Fin n)} {p : Fin n → Fin n} {e : Fin n × Fin n} :
    e ∈ pfToSub π p ↔ e ∈ invSet π ∧ p (π e.2) = e.1 := by
  simp [pfToSub]

/-- For every preference vector `p`, `pfToSub π p` is a `1`-subgraph of `G_π`. -/
theorem isOneSubgraph_pfToSub {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n → Fin n) :
    IsOneSubgraph π (pfToSub π p) := by
  refine ⟨Finset.filter_subset _ _, fun i ↦ ?_⟩
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  rw [Finset.mem_filter] at he₁ he₂
  have hp₁ := (mem_pfToSub.mp he₁.1).2
  have hp₂ := (mem_pfToSub.mp he₂.1).2
  exact Prod.ext (by rw [← hp₁, he₁.2, ← he₂.2, hp₂]) (he₁.2.trans he₂.2.symm)

/-- `pfToSub π p` belongs to `oneSubgraphs π`. -/
theorem pfToSub_mem_oneSubgraphs {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n → Fin n) :
    pfToSub π p ∈ oneSubgraphs π :=
  mem_oneSubgraphs.mpr (isOneSubgraph_pfToSub π p)

/-- Map `Ψ_{Sub → PF}` assigning to an edge set `S` the parking preference `p` where car
`π i` prefers `j` if `(j, i) ∈ S` (minimum such `j` when `S` is not a `1`-subgraph), and
`i` otherwise. -/
def subToPF {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n)) :
    Fin n → Fin n :=
  fun c ↦
    let i := π.symm c
    let L := Finset.univ.filter fun j : Fin n ↦ (j, i) ∈ S
    if h : L.Nonempty then L.min' h else i

/-- Definitional unfolding of `subToPF`. -/
theorem subToPF_def {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n)) :
    subToPF π S = fun c ↦
      let i := π.symm c
      let L := Finset.univ.filter fun j : Fin n ↦ (j, i) ∈ S
      if h : L.Nonempty then L.min' h else i := by
  rfl

/-- Evaluation of `subToPF π S` on `π i` when `(j, i) ∈ S` and `S` is a `1`-subgraph. -/
theorem subToPF_apply_of_mem {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n × Fin n)}
    (hS : IsOneSubgraph π S) {j i : Fin n} (hji : (j, i) ∈ S) :
    subToPF π S (π i) = j := by
  rw [subToPF_def]
  dsimp only
  rw [π.symm_apply_apply]
  have hne : (Finset.univ.filter fun x : Fin n ↦ (x, i) ∈ S).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩⟩
  split_ifs
  have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  exact hS.eq_of_mem hmem hji

/-- Evaluation of `subToPF π S` on `π i` when vertex `i` has no incident left-arc in `S`. -/
theorem subToPF_apply_of_not_mem {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n × Fin n)}
    {i : Fin n} (hnone : ∀ j : Fin n, (j, i) ∉ S) :
    subToPF π S (π i) = i := by
  rw [subToPF_def]
  dsimp only
  rw [π.symm_apply_apply]
  have hemp : ¬ (Finset.univ.filter fun j : Fin n ↦ (j, i) ∈ S).Nonempty := by
    rintro ⟨j, hj⟩
    exact hnone j (Finset.mem_filter.mp hj).2
  split_ifs
  rfl

/-- In any `1`-subgraph `S`, `subToPF π S (π i) ≤ i` for every `i`. -/
theorem subToPF_apply_le {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n × Fin n)}
    (hS : IsOneSubgraph π S) (i : Fin n) :
    subToPF π S (π i) ≤ i := by
  by_cases hex : ∃ j : Fin n, (j, i) ∈ S
  · obtain ⟨j, hj⟩ := hex
    rw [subToPF_apply_of_mem hS hj]
    exact le_of_lt (hS.lt_of_mem hj)
  · push Not at hex
    rw [subToPF_apply_of_not_mem hex]

/-- Characterization of `subToPF π S (π i) = j` for `j < i` in a `1`-subgraph `S`. -/
theorem subToPF_apply_eq_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n × Fin n)}
    (hS : IsOneSubgraph π S) {j i : Fin n} (hji : j < i) :
    subToPF π S (π i) = j ↔ (j, i) ∈ S := by
  constructor
  · intro heq
    by_cases hex : ∃ j' : Fin n, (j', i) ∈ S
    · obtain ⟨j', hj'⟩ := hex
      rw [subToPF_apply_of_mem hS hj'] at heq
      rwa [← heq]
    · push Not at hex
      rw [subToPF_apply_of_not_mem hex] at heq
      exact absurd heq.symm (ne_of_lt hji)
  · exact subToPF_apply_of_mem hS

/-- Characterization of `subToPF π S (π i) = i` in a `1`-subgraph `S`. -/
theorem subToPF_apply_eq_self_iff {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} (hS : IsOneSubgraph π S) (i : Fin n) :
    subToPF π S (π i) = i ↔ ∀ j : Fin n, (j, i) ∉ S := by
  constructor
  · intro heq j hj
    rw [subToPF_apply_of_mem hS hj] at heq
    have := hS.lt_of_mem hj
    dsimp only at this
    exact ne_of_lt this heq
  · exact subToPF_apply_of_not_mem

/-- Every `1`-subgraph maps under `subToPF` to a parking function. -/
theorem isParkingFunction_subToPF {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n × Fin n)}
    (hS : IsOneSubgraph π S) :
    Combinatorics.IsParkingFunction (subToPF π S) :=
  (Combinatorics.isParkingFunction_iff_exists_perm_le _).mpr ⟨π, fun i ↦ subToPF_apply_le hS i⟩

/-- Applying `subToPF` to the empty `1`-subgraph gives `⇑π⁻¹`. -/
theorem subToPF_empty {n : ℕ} (π : Equiv.Perm (Fin n)) :
    subToPF π ∅ = ⇑π⁻¹ := by
  funext c
  have hc : c = π (π.symm c) := (π.apply_symm_apply c).symm
  conv_lhs => rw [hc, subToPF_apply_of_not_mem (fun _ ↦ Finset.notMem_empty _)]
  rfl

/-- `pfToSub π` is a left inverse to `subToPF π` on all `1`-subgraphs of `G_π`. -/
theorem pfToSub_subToPF_of_isOneSubgraph {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} (hS : IsOneSubgraph π S) :
    pfToSub π (subToPF π S) = S := by
  ext ⟨j, i⟩
  rw [mem_pfToSub]
  constructor
  · rintro ⟨hji, hp⟩
    exact (subToPF_apply_eq_iff hS (mem_invSet.mp hji).1).mp hp
  · intro hjS
    exact ⟨hS.1 hjS, subToPF_apply_of_mem hS hjS⟩

/-! ### Valid `1`-subgraphs -/

/-- A `1`-subgraph `S` of `G_π` is valid when `subToPF π S` has MVP outcome `π`. -/
def IsValidOneSubgraph {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n)) : Prop :=
  IsOneSubgraph π S ∧ Combinatorics.mvpOutcome? (subToPF π S) = some π

/-- Definitional unfolding of `IsValidOneSubgraph`. -/
theorem isValidOneSubgraph_def {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n × Fin n)) :
    IsValidOneSubgraph π S =
      (IsOneSubgraph π S ∧ Combinatorics.mvpOutcome? (subToPF π S) = some π) := by
  rfl

/-- Characterization of `IsValidOneSubgraph`. -/
@[simp]
theorem isValidOneSubgraph_iff {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} :
    IsValidOneSubgraph π S ↔
      IsOneSubgraph π S ∧ Combinatorics.mvpOutcome? (subToPF π S) = some π := by
  rfl

/-- Characterization of `IsValidOneSubgraph` using total `Combinatorics.mvpOutcome`. -/
theorem isValidOneSubgraph_iff_mvpOutcome {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} (hS : IsOneSubgraph π S) :
    IsValidOneSubgraph π S ↔
      Combinatorics.mvpOutcome (subToPF π S) (isParkingFunction_subToPF hS) = π := by
  rw [isValidOneSubgraph_iff,
    Combinatorics.mvpOutcome?_of_isParkingFunction (isParkingFunction_subToPF hS),
    Option.some.injEq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS, h⟩⟩

instance instDecidableIsValidOneSubgraph {n : ℕ} (π : Equiv.Perm (Fin n))
    (S : Finset (Fin n × Fin n)) :
    Decidable (IsValidOneSubgraph π S) :=
  decidable_of_iff (IsOneSubgraph π S ∧ Combinatorics.mvpOutcome? (subToPF π S) = some π)
    isValidOneSubgraph_iff.symm

/-- Projection from `IsValidOneSubgraph` to `IsOneSubgraph`. -/
theorem IsValidOneSubgraph.isOneSubgraph {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} (hS : IsValidOneSubgraph π S) :
    IsOneSubgraph π S :=
  (isValidOneSubgraph_iff.mp hS).1

/-- Option-valued MVP outcome equation for a valid `1`-subgraph. -/
theorem IsValidOneSubgraph.mvpOutcome? {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} (hS : IsValidOneSubgraph π S) :
    Combinatorics.mvpOutcome? (subToPF π S) = some π :=
  (isValidOneSubgraph_iff.mp hS).2

/-- Total MVP outcome equation for a valid `1`-subgraph. -/
theorem IsValidOneSubgraph.mvpOutcome {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} (hS : IsValidOneSubgraph π S) :
    Combinatorics.mvpOutcome (subToPF π S) (isParkingFunction_subToPF hS.isOneSubgraph) = π :=
  (isValidOneSubgraph_iff_mvpOutcome hS.isOneSubgraph).mp hS

/-- The empty `1`-subgraph is always valid. -/
theorem isValidOneSubgraph_empty {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsValidOneSubgraph π ∅ := by
  refine ⟨isOneSubgraph_empty π, ?_⟩
  rw [subToPF_empty, Combinatorics.mvpOutcome?_symm_coe]

/-- The finite set of all valid `1`-subgraphs of `G_π`. -/
def validOneSubgraphs {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Finset (Fin n × Fin n)) :=
  (oneSubgraphs π).filter (IsValidOneSubgraph π)

/-- Definitional unfolding of `validOneSubgraphs`. -/
theorem validOneSubgraphs_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    validOneSubgraphs π = (oneSubgraphs π).filter (IsValidOneSubgraph π) := by
  rfl

/-- Membership characterization for `validOneSubgraphs`. -/
@[simp]
theorem mem_validOneSubgraphs {n : ℕ} {π : Equiv.Perm (Fin n)}
    {S : Finset (Fin n × Fin n)} :
    S ∈ validOneSubgraphs π ↔ IsValidOneSubgraph π S := by
  simp only [validOneSubgraphs, Finset.mem_filter, mem_oneSubgraphs]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- `validOneSubgraphs π` is a subset of `oneSubgraphs π`. -/
theorem validOneSubgraphs_subset_oneSubgraphs {n : ℕ} (π : Equiv.Perm (Fin n)) :
    validOneSubgraphs π ⊆ oneSubgraphs π :=
  Finset.filter_subset _ _

/-! ### Concrete stepping characterizations for finite traces -/

/-- Exact step characterization of `Combinatorics.classicalParkStep` for concrete trace checks. -/
theorem classicalParkStep_eq_some_iff {n : ℕ} {spots spots' : Fin n → Option (Fin n)}
    {car pref : Fin n} :
    Combinatorics.classicalParkStep spots car pref = some spots' ↔
      ∃ s : Fin n, pref ≤ s ∧ spots s = none ∧
        (∀ t : Fin n, pref ≤ t → t < s → spots t ≠ none) ∧
        spots' = Function.update spots s (some car) := by
  rw [Combinatorics.classicalParkStep_def, Option.map_eq_some_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [Combinatorics.firstFreeSpotFrom_eq_some_iff] at hs
    exact ⟨s, hs.1, hs.2.1, hs.2.2, rfl⟩
  · rintro ⟨s, hs1, hs2, hs3, rfl⟩
    exact ⟨s, Combinatorics.firstFreeSpotFrom_eq_some_iff.mpr ⟨hs1, hs2, hs3⟩, rfl⟩

/-- Exact step characterization of `Combinatorics.mvpParkStep` for concrete trace checks. -/
theorem mvpParkStep_eq_some_iff {n : ℕ} {spots spots' : Fin n → Option (Fin n)}
    {car pref : Fin n} :
    Combinatorics.mvpParkStep spots car pref = some spots' ↔
      (spots pref = none ∧ spots' = Function.update spots pref (some car)) ∨
      (∃ bumped s : Fin n, spots pref = some bumped ∧ pref < s ∧ spots s = none ∧
        (∀ t : Fin n, pref < t → t < s → spots t ≠ none) ∧
        spots' = Function.update (Function.update spots pref (some car)) s (some bumped)) := by
  rw [Combinatorics.mvpParkStep_def]
  cases hsp : spots pref with
  | none =>
    simp only [Option.some.injEq, reduceCtorEq, false_and, exists_false, or_false, true_and,
      eq_comm]
  | some bumped =>
    simp only [Option.map_eq_some_iff, reduceCtorEq, false_and, Option.some.injEq, false_or]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [Combinatorics.firstFreeSpotFrom_eq_some_iff] at hs
      have hne : s ≠ pref := by
        intro h
        subst h
        simp at hs
      have hlt : pref < s := lt_of_le_of_ne hs.1 hne.symm
      have hsnone : spots s = none := by
        simpa [Function.update_of_ne hne] using hs.2.1
      refine ⟨bumped, s, rfl, hlt, hsnone, fun t hpt hts ↦ ?_, rfl⟩
      simpa [Function.update_of_ne (ne_of_gt hpt)] using hs.2.2 t (le_of_lt hpt) hts
    · rintro ⟨bumped', s, hb, hlt, hsnone, hbetween, rfl⟩
      obtain rfl : bumped' = bumped := hb.symm
      refine ⟨s, Combinatorics.firstFreeSpotFrom_eq_some_iff.mpr ?_, rfl⟩
      refine ⟨le_of_lt hlt, ?_, fun t hpt hts ↦ ?_⟩
      · simpa [Function.update_of_ne (ne_of_gt hlt)] using hsnone
      · rcases eq_or_lt_of_le hpt with rfl | hgt
        · simp
        · simpa [Function.update_of_ne (ne_of_gt hgt)] using hbetween t hgt hts

/-- Compute `Combinatorics.classicalOutcomePerm? p` from an explicit street-state trace. -/
theorem classicalOutcome?_eq_some_of_trace {n : ℕ} {p : Fin n → Fin n}
    {π : Equiv.Perm (Fin n)} (g : Fin (n + 1) → Fin n → Option (Fin n))
    (h0 : g 0 = fun _ ↦ none)
    (hstep : ∀ k : Fin n,
      Combinatorics.classicalParkStep (g k.castSucc) k (p k) = some (g k.succ))
    (hend : ∀ s : Fin n, g (Fin.last n) s = some (π s)) :
    Combinatorics.classicalOutcomePerm? p = some π := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ n),
      Combinatorics.classicalParkPrefix p k hk = some (g ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Combinatorics.classicalParkPrefix_zero]
      exact congrArg some h0.symm
    | succ k ih =>
      intro hk
      rw [Combinatorics.classicalParkPrefix_succ, ih (Nat.le_of_succ_le hk), Option.bind_some]
      exact hstep ⟨k, hk⟩
  rw [Combinatorics.classicalOutcomePerm?_eq_some_iff_classicalParkProcess,
    Combinatorics.classicalParkProcess_def, hpref n le_rfl, Option.some.injEq]
  funext s
  exact hend s

/-- Compute `Combinatorics.mvpOutcome? p` from an explicit street-state trace. -/
theorem mvpOutcome?_eq_some_of_trace {n : ℕ} {p : Fin n → Fin n}
    {π : Equiv.Perm (Fin n)} (g : Fin (n + 1) → Fin n → Option (Fin n))
    (h0 : g 0 = fun _ ↦ none)
    (hstep : ∀ k : Fin n,
      Combinatorics.mvpParkStep (g k.castSucc) k (p k) = some (g k.succ))
    (hend : ∀ s : Fin n, g (Fin.last n) s = some (π s)) :
    Combinatorics.mvpOutcome? p = some π := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ n),
      Combinatorics.mvpParkPrefix p k hk = some (g ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Combinatorics.mvpParkPrefix_zero]
      exact congrArg some h0.symm
    | succ k ih =>
      intro hk
      rw [Combinatorics.mvpParkPrefix_succ, ih (Nat.le_of_succ_le hk), Option.bind_some]
      exact hstep ⟨k, hk⟩
  rw [Combinatorics.mvpOutcome?_eq_some_iff_mvpParkProcess,
    Combinatorics.mvpParkProcess_def, hpref n le_rfl, Option.some.injEq]
  funext s
  exact hend s

/-! ### Concrete paper examples -/

/-- Paper Example 1.1: for `p = (3, 1, 1, 2)` (`0`-indexed `![2, 0, 0, 1]`), the classical outcome
is `2314` (`![1, 2, 0, 3]`) whereas the MVP outcome is `3412` (`![2, 3, 0, 1]`). -/
theorem example_different_outcomes :
    ∃ (cl mvp : Equiv.Perm (Fin 4)),
      ⇑cl = (![1, 2, 0, 3] : Fin 4 → Fin 4) ∧
      ⇑mvp = (![2, 3, 0, 1] : Fin 4 → Fin 4) ∧
      Combinatorics.classicalOutcomePerm? (![2, 0, 0, 1] : Fin 4 → Fin 4) = some cl ∧
      Combinatorics.mvpOutcome? (![2, 0, 0, 1] : Fin 4 → Fin 4) = some mvp ∧
      cl ≠ mvp := by
  let cl : Equiv.Perm (Fin 4) :=
    ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩
  let mvp : Equiv.Perm (Fin 4) :=
    ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
  let gcl : Fin 5 → Fin 4 → Option (Fin 4) := ![
    ![none, none, none, none],
    ![none, none, some 0, none],
    ![some 1, none, some 0, none],
    ![some 1, some 2, some 0, none],
    ![some 1, some 2, some 0, some 3]
  ]
  let gmvp : Fin 5 → Fin 4 → Option (Fin 4) := ![
    ![none, none, none, none],
    ![none, none, some 0, none],
    ![some 1, none, some 0, none],
    ![some 2, some 1, some 0, none],
    ![some 2, some 3, some 0, some 1]
  ]
  refine ⟨cl, mvp, rfl, rfl, ?_, ?_, ?_⟩
  · exact classicalOutcome?_eq_some_of_trace gcl (by decide)
      (fun k ↦ by rw [classicalParkStep_eq_some_iff]; fin_cases k <;> decide) (by decide)
  · exact mvpOutcome?_eq_some_of_trace gmvp (by decide)
      (fun k ↦ by rw [mvpParkStep_eq_some_iff]; fin_cases k <;> decide) (by decide)
  · decide

/-- Paper Example 2.1: the permutation `π = 42315` (`0`-indexed `![3, 1, 2, 0, 4]`) has inversion
set `{(0, 1), (0, 2), (0, 3), (1, 3), (2, 3)}`. -/
theorem example_inversions_42315 :
    ∃ π : Equiv.Perm (Fin 5),
      ⇑π = (![3, 1, 2, 0, 4] : Fin 5 → Fin 5) ∧
      invSet π = {(0, 1), (0, 2), (0, 3), (1, 3), (2, 3)} := by
  let π : Equiv.Perm (Fin 5) :=
    ⟨![3, 1, 2, 0, 4], ![3, 1, 2, 0, 4], by decide, by decide⟩
  refine ⟨π, rfl, ?_⟩
  ext ⟨a, b⟩
  rw [mem_invSet]
  fin_cases a <;> fin_cases b <;> decide

/-- Paper Example 2.3: for `π = 34125` (`0`-indexed `![2, 3, 0, 1, 4]`) and `1`-subgraph
`S = {(1, 2), (1, 3)}`, we obtain `subToPF π S = ![1, 1, 0, 1, 4]` (`1`-indexed `(2, 2, 1, 2, 5)`),
which is valid (`mvpOutcome?` equals `some π`). -/
theorem example_subToPF_34125 :
    ∃ π : Equiv.Perm (Fin 5),
      ⇑π = (![2, 3, 0, 1, 4] : Fin 5 → Fin 5) ∧
      IsValidOneSubgraph π {(1, 2), (1, 3)} ∧
      subToPF π {(1, 2), (1, 3)} = ![1, 1, 0, 1, 4] := by
  let π : Equiv.Perm (Fin 5) :=
    ⟨![2, 3, 0, 1, 4], ![2, 3, 0, 1, 4], by decide, by decide⟩
  have hpf : subToPF π {(1, 2), (1, 3)} = ![1, 1, 0, 1, 4] := by
    funext c
    fin_cases c <;> decide
  let gmvp : Fin 6 → Fin 5 → Option (Fin 5) := ![
    ![none, none, none, none, none],
    ![none, some 0, none, none, none],
    ![none, some 1, some 0, none, none],
    ![some 2, some 1, some 0, none, none],
    ![some 2, some 3, some 0, some 1, none],
    ![some 2, some 3, some 0, some 1, some 4]
  ]
  refine ⟨π, rfl, ?_, hpf⟩
  rw [isValidOneSubgraph_iff, hpf]
  refine ⟨by decide, mvpOutcome?_eq_some_of_trace gmvp (by decide)
    (fun k ↦ by rw [mvpParkStep_eq_some_iff]; fin_cases k <;> decide) (by decide)⟩

end Papers.arxiv_2309_11788
