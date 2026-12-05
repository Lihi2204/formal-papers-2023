module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Wetzels, Markus Anders, Christoph
   Garth, "Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive
   Deformation-based Edit Distance", arXiv:2308.08484, https://arxiv.org/abs/2308.08484.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08484.Reduction
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary-Encoded Merge Tree Decision Problem and NP Membership

Defines the concrete binary-encoded decision problem for the unconstrained deformation-based edit
distance (`arXiv:2308.08484`, Section 3, Theorem 1, `main.tex:643-645, 868`), proves that every
finite integer-weighted `EdgeMergeTree` admits an isomorphic `RawMergeTree` representation, and
proves membership in `Cslib.Complexity.NP` via a polynomial-time deformation-mapping subset
verifier (`Cslib.Complexity.mem_NP_of_subsetWitness`).

## Main definitions

* `RawMergeTree`, `encRawMergeTree`: topologically ordered binary-encoded `(parent, weight)` list
  representing an integer-weighted edge-labeled merge tree on vertices `{0, …, L.length}`.
* `RawMergeTree.isValid`, `RawMergeTree.toEdgeMergeTree`: validity predicate and canonical
  conversion to `EdgeMergeTree ℕ`.
* `MergeTreeEditInstance`, `encMergeTreeEditInstance`, `MergeTreeEditDecision`: the decision
  problem `{(T₁, T₂, c) | δ_E(T₁, T₂) ≤ c}` under standard binary encoding.

## Main results

* `exists_rawMergeTree_iso`: every finite `ℕ`-weighted `EdgeMergeTree` is isomorphic to some
  valid `RawMergeTree`.
* `mergeTreeEditDecision_mem_NP`: `MergeTreeEditDecision` lies in
  `Cslib.Complexity.NP encMergeTreeEditInstance` (`main.tex:868`).
-/

public section

namespace Papers.arxiv_2308_08484

open Turing.MultiTapeTM Cslib.Complexity Cslib.Complexity.Graph.RotationCertificate

/-! ### Binary-encoded `RawMergeTree` representation -/

/-- A concrete integer-weighted merge tree represented as a topologically ordered list of
`(parent, weight)` pairs for non-root vertices `1, …, L.length` (with root `0`). -/
abbrev RawMergeTree := List (ℕ × ℕ)

/-- Standard binary encoding of a `RawMergeTree`. -/
abbrev encRawMergeTree : RawMergeTree ↪ List Bool :=
  encList (encPair encNat encNat)

/-- Decision problem instance `((T₁, T₂), c)` for the deformation-based edit distance. -/
abbrev MergeTreeEditInstance := (RawMergeTree × RawMergeTree) × ℕ

/-- Standard binary encoding of a `MergeTreeEditInstance`. -/
abbrev encMergeTreeEditInstance : MergeTreeEditInstance ↪ List Bool :=
  encPair (encPair encRawMergeTree encRawMergeTree) encNat

/-- Parent pointer table of a `RawMergeTree` (`0` at index `0`, `L[i].1` at index `i + 1`). -/
@[expose] def RawMergeTree.parentTable (L : RawMergeTree) : List ℕ :=
  0 :: L.map Prod.fst

/-- Parent function on `ℕ` read from `L.parentTable` (defaulting to `0`). -/
@[expose] def RawMergeTree.parentFn (L : RawMergeTree) (v : ℕ) : ℕ :=
  L.parentTable.getD v 0

/-- Edge weight function on `ℕ` read from `L` (`L[v - 1].2` for `1 ≤ v ≤ L.length`, else `0`). -/
@[expose] def RawMergeTree.weightFn (L : RawMergeTree) (v : ℕ) : ℕ :=
  ((L.zipIdx.filter fun p ↦ p.2 + 1 == v).map fun p ↦ p.1.2).sum

/-- Validity predicate for a `RawMergeTree`: topological ordering `parent(i + 1) < i + 1`,
strictly positive integer edge weights, root degree `1` (unless empty), and no non-root degree-`1`
vertices. -/
@[expose] def RawMergeTree.isValid (L : RawMergeTree) : Bool :=
  (L.zipIdx.all fun p ↦ decide (p.1.1 < p.2 + 1) && decide (0 < p.1.2)) &&
  ((List.range (L.length + 1)).all fun v ↦
    let d := (L.filter fun e ↦ e.1 == v).length
    if v == 0 then L.isEmpty || d == 1 else d != 1)

/-- Constructor lemma for `RawMergeTree.isValid = true`. -/
theorem RawMergeTree.isValid_of_forall {L : RawMergeTree}
    (hpa : ∀ i (hi : i < L.length), (L[i]'hi).1 < i + 1 ∧ 0 < (L[i]'hi).2)
    (hdeg : ∀ v < L.length + 1,
      let d := (L.filter fun e ↦ e.1 == v).length
      if v = 0 then L = [] ∨ d = 1 else d ≠ 1) :
    L.isValid = true := by
  unfold RawMergeTree.isValid
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  refine ⟨fun p hp ↦ ?_, fun v hv ↦ ?_⟩
  · rw [List.mem_zipIdx_iff_getElem?] at hp
    have hi : p.2 < L.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hp
      cases hp
    rw [List.getElem?_eq_getElem hi] at hp
    have hpeq : L[p.2] = p.1 := Option.some.inj hp
    have ⟨h1, h2⟩ := hpa p.2 hi
    rw [hpeq] at h1 h2
    simp [h1, h2]
  · have hv_lt : v < L.length + 1 := List.mem_range.mp hv
    have hd := hdeg v hv_lt
    by_cases hv0 : v = 0
    · subst hv0
      simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, List.isEmpty_iff,
        beq_iff_eq] at hd ⊢
      exact hd
    · simp only [beq_false_of_ne hv0, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq]
      simpa [hv0] using hd

theorem RawMergeTree.parentFn_zero (L : RawMergeTree) : L.parentFn 0 = 0 := rfl

theorem RawMergeTree.parentFn_succ (L : RawMergeTree) {i : ℕ} (hi : i < L.length) :
    L.parentFn (i + 1) = L[i].1 := by
  simp only [parentFn, parentTable, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem zipIdx_filter_idx_eq (L : RawMergeTree) (i : ℕ) :
    ∀ k : ℕ, (L.zipIdx k).filter (fun p ↦ p.2 + 1 == i + 1) =
      if h : k ≤ i ∧ i - k < L.length then [(L[i - k]'(h.2), i)] else [] := by
  induction L with
  | nil =>
    intro k; simp
  | cons a t ih =>
    intro k
    rw [List.zipIdx_cons, List.filter_cons]
    by_cases hki : k = i
    · subst hki
      simp only [beq_self_eq_true, ↓reduceIte, Nat.sub_self, List.getElem_cons_zero]
      rw [ih (k + 1)]
      have hnot : ¬ (k + 1 ≤ k ∧ k - (k + 1) < t.length) := by omega
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      simp
    · have hbeq : (k + 1 == i + 1) = false := beq_false_of_ne (by omega)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [ih (k + 1)]
      by_cases hcond : k ≤ i ∧ i - k < (a :: t).length
      · have hcond' : k + 1 ≤ i ∧ i - (k + 1) < t.length := by
          simp only [List.length_cons] at hcond; omega
        split_ifs
        have hidx : i - k = (i - (k + 1)) + 1 := by omega
        simp [hidx]
      · have hcond' : ¬ (k + 1 ≤ i ∧ i - (k + 1) < t.length) := by
          simp only [List.length_cons] at hcond; omega
        split_ifs
        rfl

theorem RawMergeTree.weightFn_zero (L : RawMergeTree) : L.weightFn 0 = 0 := by
  unfold weightFn
  have hnil : L.zipIdx.filter (fun p ↦ p.2 + 1 == 0) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p _
    simp
  rw [hnil]; rfl

theorem RawMergeTree.weightFn_succ (L : RawMergeTree) {i : ℕ} (hi : i < L.length) :
    L.weightFn (i + 1) = L[i].2 := by
  unfold weightFn
  rw [zipIdx_filter_idx_eq L i 0]
  have hcond : 0 ≤ i ∧ i - 0 < L.length := ⟨Nat.zero_le i, by simpa using hi⟩
  split_ifs
  simp

private theorem zipIdx_all_iff (L : RawMergeTree) :
    (L.zipIdx.all fun p ↦ decide (p.1.1 < p.2 + 1) && decide (0 < p.1.2)) = true ↔
      ∀ (i : ℕ) (hi : i < L.length), L[i].1 < i + 1 ∧ 0 < L[i].2 := by
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h i hi
    have hmem : (L[i], i) ∈ L.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hi]
    exact h (L[i], i) hmem
  · intro h p hp
    rw [List.mem_zipIdx_iff_getElem?] at hp
    have hi : p.2 < L.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hp
      cases hp
    rw [List.getElem?_eq_getElem hi] at hp
    have hpeq : L[p.2] = p.1 := Option.some.inj hp
    rw [← hpeq]
    exact h p.2 hi

private theorem filter_children_card (L : RawMergeTree) (u : ℕ) :
    ((Finset.range (L.length + 1)).filter fun v ↦ v ≠ 0 ∧ L.parentFn v = u).card =
      (L.filter fun e ↦ e.1 == u).length := by
  have hbij : ((Finset.range (L.length + 1)).filter fun v ↦ v ≠ 0 ∧ L.parentFn v = u) =
      ((List.range L.length).filter fun i ↦ L.parentFn (i + 1) == u).toFinset.image (· + 1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, List.mem_toFinset,
      List.mem_filter, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨hv, hne, hp⟩
      exact ⟨v - 1, ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩,
        Nat.sub_add_cancel (by omega)⟩
    · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
      exact ⟨by omega, Nat.succ_ne_zero i, hp⟩
  rw [hbij, Finset.card_image_of_injective _ Nat.succ_injective,
    List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hlen : ((List.range L.length).filter fun i ↦ L.parentFn (i + 1) == u).length =
      (L.zipIdx.filter fun p ↦ p.1.1 == u).length := by
    have hmap : L.zipIdx.filter (fun p ↦ p.1.1 == u) =
        ((List.range L.length).filter fun i ↦ L.parentFn (i + 1) == u).map
          (fun i ↦ (L.getD i (0, 0), i)) := by
      have hz : L.zipIdx = (List.range L.length).map (fun i ↦ (L.getD i (0, 0), i)) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_zipIdx, Nat.zero_add, List.getElem_map, List.getElem_range]
          have hi : i < L.length := by simpa using h1
          simp [List.getElem?_eq_getElem hi]
      rw [hz, List.filter_map]
      congr 1
      apply List.filter_congr
      intro i hi
      have hlt : i < L.length := List.mem_range.mp hi
      simp [RawMergeTree.parentFn_succ L hlt, List.getElem?_eq_getElem hlt]
    rw [hmap, List.length_map]
  rw [hlen]
  have hfst : (L.zipIdx.filter fun p ↦ p.1.1 == u).map Prod.fst = L.filter fun e ↦ e.1 == u := by
    have hmap : L.zipIdx.map Prod.fst = L := by
      apply List.ext_getElem <;> simp
    conv_rhs => rw [← hmap]
    rw [List.filter_map]
    rfl
  rw [← hfst, List.length_map]

/-- Underlying `RootedTree ℕ` of a valid `RawMergeTree`. -/
def RawMergeTree.toRootedTree (L : RawMergeTree) (hL : L.isValid = true) : RootedTree ℕ where
  verts := Finset.range (L.length + 1)
  root := 0
  root_mem := Finset.mem_range.mpr (Nat.succ_pos _)
  parent := L.parentFn
  parent_root := rfl
  parent_mem v hv := by
    have hbounds := (zipIdx_all_iff L).mp (Bool.and_eq_true_iff.mp hL).1
    rw [Finset.mem_range] at hv ⊢
    cases v with
    | zero => exact Nat.succ_pos _
    | succ i =>
      rw [RawMergeTree.parentFn_succ L (by omega)]
      have hlt := (hbounds i (by omega)).1
      omega
  reaches_root v hv := by
    have hbounds := (zipIdx_all_iff L).mp (Bool.and_eq_true_iff.mp hL).1
    rw [Finset.mem_range] at hv
    induction v using Nat.strongRecOn with
    | ind v ih =>
      cases v with
      | zero => exact ⟨0, rfl⟩
      | succ i =>
        have hpi : L.parentFn (i + 1) = L[i].1 := RawMergeTree.parentFn_succ L (by omega)
        have hlt : L[i].1 < i + 1 := (hbounds i (by omega)).1
        obtain ⟨k, hk⟩ := ih L[i].1 hlt (by omega)
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, hpi, hk]⟩

/-- Canonical conversion of a valid `RawMergeTree` to an `EdgeMergeTree ℕ`. -/
def RawMergeTree.toEdgeMergeTree (L : RawMergeTree) (hL : L.isValid = true) : EdgeMergeTree ℕ where
  toRootedTree := L.toRootedTree hL
  root_deg := by
    have hdeg := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hL).2 0
      (List.mem_range.mpr (Nat.succ_pos _))
    simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at hdeg
    rcases hdeg with hemp | hd1
    · left
      change (Finset.range (L.length + 1)).card = 1
      rw [hemp]; simp
    · right
      rw [RootedTree.deg_eq_card_children]
      have hcard : ((L.toRootedTree hL).children 0).card = (L.filter fun e ↦ e.1 == 0).length := by
        have hch : (L.toRootedTree hL).children 0 =
            (Finset.range (L.length + 1)).filter fun v ↦ v ≠ 0 ∧ L.parentFn v = 0 := by
          ext v; rw [RootedTree.mem_children]; simp [RawMergeTree.toRootedTree]
        rw [hch, filter_children_card]
      exact hcard.trans hd1
  inner_deg v hv hvr := by
    have hv_lt : v < L.length + 1 := Finset.mem_range.mp hv
    have hdeg := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hL).2 v (List.mem_range.mpr hv_lt)
    have hv0 : (v == 0) = false := beq_false_of_ne hvr
    simp only [hv0, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hdeg
    rw [RootedTree.deg_eq_card_children]
    have hcard : ((L.toRootedTree hL).children v).card = (L.filter fun e ↦ e.1 == v).length := by
      have hch : (L.toRootedTree hL).children v =
          (Finset.range (L.length + 1)).filter fun w ↦ w ≠ 0 ∧ L.parentFn w = v := by
        ext w; rw [RootedTree.mem_children]; simp [RawMergeTree.toRootedTree]
      rw [hch, filter_children_card]
    rw [hcard]; exact hdeg
  weight v := (L.weightFn v : ℝ)
  weight_pos v hv hvr := by
    have hbounds := (zipIdx_all_iff L).mp (Bool.and_eq_true_iff.mp hL).1
    have hv_lt : v < L.length + 1 := Finset.mem_range.mp hv
    cases v with
    | zero => exact absurd rfl hvr
    | succ i =>
      rw [RawMergeTree.weightFn_succ L (by omega)]
      have hpos : 0 < L[i].2 := (hbounds i (by omega)).2
      exact_mod_cast hpos

@[simp]
theorem RawMergeTree.toEdgeMergeTree_verts (L : RawMergeTree) (hL : L.isValid = true) :
    (L.toEdgeMergeTree hL).verts = Finset.range (L.length + 1) := by rfl

@[simp]
theorem RawMergeTree.toEdgeMergeTree_root (L : RawMergeTree) (hL : L.isValid = true) :
    (L.toEdgeMergeTree hL).root = 0 := by rfl

@[simp]
theorem RawMergeTree.toEdgeMergeTree_parent (L : RawMergeTree) (hL : L.isValid = true) :
    (L.toEdgeMergeTree hL).parent = L.parentFn := by rfl

@[simp]
theorem RawMergeTree.toEdgeMergeTree_weight (L : RawMergeTree) (hL : L.isValid = true) (v : ℕ) :
    (L.toEdgeMergeTree hL).weight v = (L.weightFn v : ℝ) := by rfl

/-- **Representability**: every finite `ℕ`-weighted `EdgeMergeTree` is isomorphic to
`L.toEdgeMergeTree hL` for some valid `RawMergeTree` `L`. -/
theorem exists_rawMergeTree_iso {V : Type*} [DecidableEq V] (T : EdgeMergeTree V) (w : V → ℕ)
    (hw : ∀ v ∈ T.verts, v ≠ T.root → T.weight v = (w v : ℝ)) :
    ∃ (L : RawMergeTree) (hL : L.isValid =
      true), Nonempty (EdgeMergeTree.Iso (L.toEdgeMergeTree hL) T) := by
  let ord : List V := T.verts.toList.mergeSort (fun a b ↦ decide (T.depth a ≤ T.depth b))
  have hperm : ord.Perm T.verts.toList := List.mergeSort_perm _ _
  have hnodup : ord.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hmem_ord : ∀ v, v ∈ ord ↔ v ∈ T.verts := fun v ↦
    hperm.mem_iff.trans Finset.mem_toList
  have hlen : ord.length = T.verts.card := hperm.length_eq.trans (Finset.length_toList _)
  have hsorted : ord.Pairwise (fun a b ↦ T.depth a ≤ T.depth b) := by
    have hp := List.pairwise_mergeSort (le := fun a b ↦ decide (T.depth a ≤ T.depth b))
      (fun a b c h1 h2 ↦ decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun a b ↦ by
        rcases le_total (T.depth a) (T.depth b) with h | h <;> simp [h])
      T.verts.toList
    exact hp.imp fun h ↦ of_decide_eq_true h
  have hpos_len : 0 < ord.length := by
    rw [hlen]; exact Finset.card_pos.mpr ⟨T.root, T.root_mem⟩
  have hord0 : ord[0]'hpos_len = T.root := by
    have hmem0 : ord[0]'hpos_len ∈ T.verts := (hmem_ord _).mp (List.getElem_mem hpos_len)
    have hr_mem : T.root ∈ ord := (hmem_ord _).mpr T.root_mem
    have hle : T.depth (ord[0]'hpos_len) ≤ T.depth T.root := by
      rcases List.getElem_of_mem hr_mem with ⟨j, hj, hjeq⟩
      cases j with
      | zero => rw [hjeq]
      | succ j' =>
        rw [← hjeq]
        exact List.pairwise_iff_getElem.mp hsorted 0 (j' + 1) hpos_len hj (Nat.succ_pos _)
    rw [T.depth_root] at hle
    exact (T.depth_eq_zero_iff hmem0).mp (Nat.eq_zero_of_le_zero hle)
  let L : RawMergeTree :=
    (List.range (ord.length - 1)).map fun i ↦
      let v := ord.getD (i + 1) T.root
      (ord.idxOf (T.parent v), w v)
  have hL_len : L.length = ord.length - 1 := by simp [L]
  have hidx_lt : ∀ (i : ℕ) (hi : i < L.length),
      ord.idxOf (T.parent (ord[i + 1]'(by omega))) < i + 1 := by
    intro i hi
    have hi1 : i + 1 < ord.length := by omega
    have hv_mem : ord[i + 1]'hi1 ∈ T.verts := (hmem_ord _).mp (List.getElem_mem hi1)
    have hv_ne : ord[i + 1]'hi1 ≠ T.root := by
      rw [← hord0]; intro h
      have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
    have hpar_mem : T.parent (ord[i + 1]'hi1) ∈ ord := (hmem_ord _).mpr (T.parent_mem _ hv_mem)
    have hidx_bnd : ord.idxOf (T.parent (ord[i + 1]'hi1)) < ord.length :=
      List.idxOf_lt_length_iff.mpr hpar_mem
    by_contra hge
    push Not at hge
    have hdep_le : T.depth (ord[i + 1]'hi1) ≤ T.depth (T.parent (ord[i + 1]'hi1)) := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · have h1 : ord[ord.idxOf (T.parent (ord[i + 1]'hi1))]'hidx_bnd = T.parent (ord[i + 1]'hi1) :=
          List.getElem_idxOf hidx_bnd
        have h2 : ord[i + 1]'hi1 = T.parent (ord[i + 1]'hi1) :=
          calc ord[i + 1]'hi1 = ord.getD (i + 1) T.root := (list_getD_eq_getElem _ _ hi1).symm
            _ = ord.getD (ord.idxOf (T.parent (ord[i + 1]'hi1))) T.root :=
                congrArg (fun k ↦ ord.getD k T.root) heq
            _ = T.parent (ord[i + 1]'hi1) := by rw [list_getD_eq_getElem _ _ hidx_bnd, h1]
        rw [← h2]
      · have h1 := List.pairwise_iff_getElem.mp hsorted (i + 1)
          (ord.idxOf (T.parent (ord[i + 1]'hi1))) hi1 hidx_bnd hlt
        rwa [List.getElem_idxOf hidx_bnd] at h1
    have hdp := T.depth_eq_succ_parent hv_mem hv_ne
    omega
  have hL_get : ∀ (i : ℕ) (hi : i < L.length),
      L[i]'hi = (ord.idxOf (T.parent (ord[i + 1]'(by omega))), w (ord[i + 1]'(by omega))) := by
    intro i hi
    have hi1 : i + 1 < ord.length := by omega
    simp only [L, List.getElem_map, List.getElem_range, list_getD_eq_getElem _ _ hi1]
  have hdeg_eq : ∀ (j : ℕ) (hj : j < ord.length),
      (L.filter fun e ↦ e.1 == j).length = T.deg (ord[j]'hj) := by
    intro j hj
    rw [RootedTree.deg_eq_card_children, ← filter_children_card]
    have himg : ((Finset.range (L.length + 1)).filter fun v ↦ v ≠ 0 ∧ L.parentFn v = j).image
        (fun v ↦ ord.getD v T.root) = T.children (ord[j]'hj) := by
      ext x
      rw [Finset.mem_image, RootedTree.mem_children]
      constructor
      · rintro ⟨v, hv, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hv
        cases v with
        | zero => exact absurd rfl hv.2.1
        | succ i =>
          have hi : i < L.length := by omega
          have hi1 : i + 1 < ord.length := by omega
          rw [RawMergeTree.parentFn_succ L hi, hL_get i hi] at hv
          simp only [list_getD_eq_getElem _ _ hi1]
          have hxm : ord[i + 1]'hi1 ∈ T.verts := (hmem_ord _).mp (List.getElem_mem hi1)
          have hxr : ord[i + 1]'hi1 ≠ T.root := by
            rw [← hord0]; intro h; have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
          have hpar_eq : T.parent (ord[i + 1]'hi1) = ord[j]'hj := by
            have hpm : T.parent (ord[i + 1]'hi1) ∈ ord := (hmem_ord _).mpr (T.parent_mem _ hxm)
            have hlt_p := List.idxOf_lt_length_iff.mpr hpm
            have h1 := List.getElem_idxOf hlt_p
            have h2 : ord[j]'hj = T.parent (ord[i + 1]'hi1) := by
              rw [← list_getD_eq_getElem ord T.root hj, ← hv.2.2,
                list_getD_eq_getElem ord T.root hlt_p, h1]
            exact h2.symm
          exact ⟨hxm, hxr, hpar_eq⟩
      · rintro ⟨hxV, hxr, hpx⟩
        have hxm : x ∈ ord := (hmem_ord _).mpr hxV
        let v := ord.idxOf x
        have hv_lt : v < ord.length := List.idxOf_lt_length_iff.mpr hxm
        have hv_eq : ord[v]'hv_lt = x := List.getElem_idxOf hv_lt
        have hv_ne0 : v ≠ 0 := by
          intro h0; apply hxr; rw [← hv_eq, ← hord0]; simp [h0]
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv_ne0, ?_⟩, ?_⟩
        · cases hv' : v with
          | zero => exact absurd hv' hv_ne0
          | succ i =>
            have hi : i < L.length := by omega
            rw [RawMergeTree.parentFn_succ L hi, hL_get i hi]
            have hxe : ord[i + 1]'(by omega) = x := by
              rw [← list_getD_eq_getElem ord T.root (by omega), ← hv',
                list_getD_eq_getElem ord T.root hv_lt, hv_eq]
            rw [hxe, hpx, List.Nodup.idxOf_getElem hnodup j hj]
        · rw [list_getD_eq_getElem _ _ hv_lt, hv_eq]
    rw [← himg]
    refine (Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_).symm
    have ha_lt : a < ord.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1; omega
    have hb_lt : b < ord.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1; omega
    simp only [list_getD_eq_getElem _ _ ha_lt, list_getD_eq_getElem _ _ hb_lt] at hab
    exact (List.Nodup.getElem_inj_iff hnodup).mp hab
  have hL_valid : L.isValid = true := by
    unfold RawMergeTree.isValid
    rw [Bool.and_eq_true, zipIdx_all_iff, List.all_eq_true]
    refine ⟨fun i hi ↦ ?_, fun v hv ↦ ?_⟩
    · rw [hL_get i hi]
      refine ⟨hidx_lt i hi, ?_⟩
      have hi1 : i + 1 < ord.length := by omega
      have hxm : ord[i + 1]'hi1 ∈ T.verts := (hmem_ord _).mp (List.getElem_mem hi1)
      have hxr : ord[i + 1]'hi1 ≠ T.root := by
        rw [← hord0]; intro h; have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
      have hpos := T.weight_pos _ hxm hxr
      rw [hw _ hxm hxr] at hpos
      exact_mod_cast hpos
    · have hv_lt : v < ord.length := by have := List.mem_range.mp hv; omega
      rw [hdeg_eq v hv_lt]
      by_cases hv0 : v = 0
      · subst hv0
        simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq,
          hord0]
        rcases T.root_deg with h1 | h1
        · left; apply List.eq_nil_of_length_eq_zero; omega
        · right; exact h1
      · have hvf : (v == 0) = false := beq_false_of_ne hv0
        simp only [hvf, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq]
        have hxm : ord[v]'hv_lt ∈ T.verts := (hmem_ord _).mp (List.getElem_mem hv_lt)
        have hxr : ord[v]'hv_lt ≠ T.root := by
          rw [← hord0]; intro h; have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
        exact T.inner_deg _ hxm hxr
  refine ⟨L, hL_valid, ⟨{
    toFun := fun i ↦ ord.getD i T.root
    invFun := fun x ↦ ord.idxOf x
    map_mem := fun i hi ↦ by
      rw [RawMergeTree.toEdgeMergeTree_verts, Finset.mem_range] at hi
      have hilt : i < ord.length := by omega
      rw [list_getD_eq_getElem _ _ hilt]
      exact (hmem_ord _).mp (List.getElem_mem hilt)
    inv_mem := fun x hx ↦ by
      rw [RawMergeTree.toEdgeMergeTree_verts, Finset.mem_range]
      have := List.idxOf_lt_length_iff.mpr ((hmem_ord _).mpr hx); omega
    left_inv := fun i hi ↦ by
      rw [RawMergeTree.toEdgeMergeTree_verts, Finset.mem_range] at hi
      have hilt : i < ord.length := by omega
      rw [list_getD_eq_getElem _ _ hilt]
      exact List.Nodup.idxOf_getElem hnodup i hilt
    right_inv := fun x hx ↦ by
      have hilt := List.idxOf_lt_length_iff.mpr ((hmem_ord _).mpr hx)
      rw [list_getD_eq_getElem _ _ hilt, List.getElem_idxOf hilt]
    map_root := by
      rw [RawMergeTree.toEdgeMergeTree_root, list_getD_eq_getElem _ _ hpos_len, hord0]
    map_parent := fun i hi ↦ by
      rw [RawMergeTree.toEdgeMergeTree_verts, Finset.mem_range] at hi
      rw [RawMergeTree.toEdgeMergeTree_parent]
      cases i with
      | zero =>
        rw [RawMergeTree.parentFn_zero, list_getD_eq_getElem _ _ hpos_len, hord0, T.parent_root]
      | succ i' =>
        have hi' : i' < L.length := by omega
        have hi1 : i' + 1 < ord.length := by omega
        rw [RawMergeTree.parentFn_succ L hi', hL_get i' hi', list_getD_eq_getElem _ _ hi1]
        have hpm : T.parent (ord[i' + 1]'hi1) ∈ ord :=
          (hmem_ord _).mpr (T.parent_mem _ ((hmem_ord _).mp (List.getElem_mem hi1)))
        have hlt := List.idxOf_lt_length_iff.mpr hpm
        rw [list_getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
    map_weight := fun i hi hne ↦ by
      rw [RawMergeTree.toEdgeMergeTree_verts, Finset.mem_range] at hi
      rw [RawMergeTree.toEdgeMergeTree_root] at hne
      rw [RawMergeTree.toEdgeMergeTree_weight]
      cases i with
      | zero => exact absurd rfl hne
      | succ i' =>
        have hi' : i' < L.length := by omega
        have hi1 : i' + 1 < ord.length := by omega
        rw [RawMergeTree.weightFn_succ L hi', hL_get i' hi', list_getD_eq_getElem _ _ hi1]
        have hxm : ord[i' + 1]'hi1 ∈ T.verts := (hmem_ord _).mp (List.getElem_mem hi1)
        have hxr : ord[i' + 1]'hi1 ≠ T.root := by
          rw [← hord0]; intro h; have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
        exact hw _ hxm hxr }⟩⟩

/-! ### Decision problem and polynomial-time subset verifier (`NP` membership, `main.tex:868`) -/

/-- **Unconstrained Deformation-based Edit Distance Decision Problem (`main.tex:643-645`)**:
given two valid binary-encoded integer-weighted merge trees `(T₁, T₂)` and a threshold `c ∈ ℕ`,
decide whether `δ_E(T₁, T₂) ≤ c`. -/
@[expose] def MergeTreeEditDecision : Set MergeTreeEditInstance :=
  { inst | ∃ (h1 : inst.1.1.isValid = true) (h2 : inst.1.2.isValid = true),
      editDist (inst.1.1.toEdgeMergeTree h1) (inst.1.2.toEdgeMergeTree h2) ≤ (inst.2 : ℝ) }

/-- Membership characterization for `MergeTreeEditDecision`. -/
theorem mem_mergeTreeEditDecision {inst : MergeTreeEditInstance} :
    inst ∈ MergeTreeEditDecision ↔
      ∃ (h1 : inst.1.1.isValid = true) (h2 : inst.1.2.isValid = true),
        editDist (inst.1.1.toEdgeMergeTree h1) (inst.1.2.toEdgeMergeTree h2) ≤ (inst.2 : ℝ) :=
  Iff.rfl

/-- Decidable ancestor check via bounded parent-pointer walk. -/
def isAncBool (L : RawMergeTree) (u v : ℕ) : Bool :=
  (List.range (L.length + 1)).any fun k ↦ walk L.parentTable k v == u

/-- Decidable `parentIn` child check inside a retained vertex list `K`. -/
def isChildInBool (L : RawMergeTree) (K : List ℕ) (u v : ℕ) : Bool :=
  (u != v) && isAncBool L u v &&
  K.all fun w ↦ !(w != u && w != v && isAncBool L u w && isAncBool L w v)

/-- Degree of `u` inside the induced tree `T|_K`. -/
def degInBool (L : RawMergeTree) (K : List ℕ) (u : ℕ) : ℕ :=
  (K.filter fun v ↦ isChildInBool L K u v).length

/-- Decidable `ValidSubset` check for `K ⊆ {0, …, L.length}`. -/
def isValidSubsetBool (L : RawMergeTree) (K : List ℕ) : Bool :=
  decide (0 ∈ K) &&
  (K.length == 1 || degInBool L K 0 == 1) &&
  (K.all fun u ↦ u == 0 || degInBool L K u != 1) &&
  (K.all fun u ↦ u == 0 || degInBool L K u != 0 || (L.filter fun e ↦ e.1 == u).length == 0)

/-- Decidable active-child check (`c` is a child of `u` in `L` with a descendant in `K`). -/
def isActiveChildBool (L : RawMergeTree) (K : List ℕ) (u c : ℕ) : Bool :=
  (c != 0) && (walk L.parentTable 1 c == u) && K.any (fun x ↦ isAncBool L c x)

/-- Decidable pruning check (`u ∉ K` and `activeBranchCount L K u = 1`). -/
def isPrunedBool (L : RawMergeTree) (K : List ℕ) (u : ℕ) : Bool :=
  !(decide (u ∈ K)) &&
  (((List.range (L.length + 1)).filter fun c ↦ isActiveChildBool L K u c).length == 1)

/-- Decidable membership in `canonicalPathSet L K v`. -/
def inCanonicalPathBool (L : RawMergeTree) (K : List ℕ) (v w : ℕ) : Bool :=
  (w != 0) && isAncBool L w v &&
  (List.range (L.length + 1)).all fun z ↦
    !(z != v && isAncBool L w z && isAncBool L z v) || isPrunedBool L K z

/-- Natural-number induced edge weight `inducedWeight L K v`. -/
def inducedWeightNat (L : RawMergeTree) (K : List ℕ) (v : ℕ) : ℕ :=
  (((List.range (L.length + 1)).filter fun w ↦ inCanonicalPathBool L K v w).map L.weightFn).sum

/-- Natural-number deletion cost `delCost L K`. -/
def delCostNat (L : RawMergeTree) (K : List ℕ) : ℕ :=
  (((List.range (L.length + 1)).filter fun w ↦
      w != 0 && !(K.any fun v ↦ v != 0 && inCanonicalPathBool L K v w)).map L.weightFn).sum

/-- Absolute difference `|a - b|` on `ℕ`. -/
@[expose] def absDiffNat (a b : ℕ) : ℕ :=
  (a - b) + (b - a)

/-- Natural-number relabel cost of a matched-pair list `M`. -/
def relabelCostNat (L₁ L₂ : RawMergeTree) (M : List (ℕ × ℕ)) : ℕ :=
  let K₁ := M.map Prod.fst
  let K₂ := M.map Prod.snd
  ((M.filter fun p ↦ p.1 != 0).map fun p ↦
    absDiffNat (inducedWeightNat L₁ K₁ p.1) (inducedWeightNat L₂ K₂ p.2)).sum

/-- Candidate matched pairs `V(T₁) × V(T₂)` for the subset witness verifier. -/
def mappingCandidates (inst : MergeTreeEditInstance) : List (ℕ × ℕ) :=
  (List.range (inst.1.1.length + 1)).flatMap fun u ↦
    (List.range (inst.1.2.length + 1)).map fun v ↦ (u, v)

/-- Polynomial-time certificate check: `M` defines a valid deformation mapping between valid
merge trees `(L₁, L₂)` whose exact integer cost is at most `c`. -/
def verifyMappingBool (x : MergeTreeEditInstance × List (ℕ × ℕ)) : Bool :=
  let L₁ := x.1.1.1
  let L₂ := x.1.1.2
  let c := x.1.2
  let M := x.2
  let K₁ := M.map Prod.fst
  let K₂ := M.map Prod.snd
  L₁.isValid && L₂.isValid &&
  decide ((0, 0) ∈ M) &&
  (K₁.all fun u ↦ (M.filter fun p ↦ p.1 == u).length == 1) &&
  (K₂.all fun v ↦ (M.filter fun p ↦ p.2 == v).length == 1) &&
  (M.all fun p₁ ↦ M.all fun p₂ ↦ isAncBool L₁ p₁.1 p₂.1 == isAncBool L₂ p₁.2 p₂.2) &&
  isValidSubsetBool L₁ K₁ &&
  isValidSubsetBool L₂ K₂ &&
  !(decide (c < delCostNat L₁ K₁ + relabelCostNat L₁ L₂ M + delCostNat L₂ K₂))

/-! ### Polynomial-time certificates for the verifier -/

section PolyTimeVerifier

attribute [local fun_prop] ComputableInPolyTime.binary_sum ComputableInPolyTime.binary_add'
  ComputableInPolyTime.binary_sub' ComputableInPolyTime.binary_lt'
  ComputableInPolyTime.binary_pos

private theorem poly_parentTable :
    ComputableInPolyTime RawMergeTree.parentTable encRawMergeTree (encList encNat) := by
  unfold RawMergeTree.parentTable; fun_prop

attribute [local fun_prop] poly_parentTable

private theorem poly_weightFn :
    ComputableInPolyTime (fun p : RawMergeTree × ℕ ↦ p.1.weightFn p.2)
      (encPair encRawMergeTree encNat) encNat := by
  unfold RawMergeTree.weightFn
  refine ComputableInPolyTime.binary_sum.comp ?_
  refine (ComputableInPolyTime.map (encA := encPair (encPair encNat encNat) encUnary)
    (encB := encNat) (by fun_prop)).comp ?_
  refine ComputableInPolyTime.filterWithInput
    (encA := encPair (encPair encNat encNat) encUnary) ?_ ?_
  · exact (ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp (by fun_prop)
  · refine ComputableInPolyTime.beq (encB := encNat) ?_ (by fun_prop)
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1))

attribute [local fun_prop] poly_weightFn

private theorem poly_isValid :
    ComputableInPolyTime RawMergeTree.isValid encRawMergeTree encBool := by
  unfold RawMergeTree.isValid
  refine ComputableInPolyTime.bool_and' ?_ ?_
  · refine ComputableInPolyTime.allWith (encP := encBool)
      (encA := encPair (encPair encNat encNat) encUnary)
      (test := fun q ↦ decide (q.2.1.1 < q.2.2 + 1) && decide (0 < q.2.1.2))
      (par := fun _ ↦ false) ?_ (by fun_prop)
      (ComputableInPolyTime.zipIdx (encPair encNat encNat))
    refine ComputableInPolyTime.bool_and' ?_ (ComputableInPolyTime.binary_pos.comp (by fun_prop))
    exact ComputableInPolyTime.binary_lt' (by fun_prop)
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1)))
  · refine ComputableInPolyTime.allWithInput (encA := encNat) (by fun_prop) ?_
    refine ComputableInPolyTime.ite' (encC := encBool) (by fun_prop) ?_ ?_
    · refine ComputableInPolyTime.bool_or' (by fun_prop) ?_
      exact ComputableInPolyTime.unary_beq (by fun_prop) (ComputableInPolyTime.const 1)
    · exact ComputableInPolyTime.bne (encB := encUnary) (by fun_prop) (ComputableInPolyTime.const 1)

attribute [local fun_prop] poly_isValid

private theorem poly_isAncBool :
    ComputableInPolyTime (fun p : (RawMergeTree × ℕ) × ℕ ↦ isAncBool p.1.1 p.1.2 p.2)
      (encPair (encPair encRawMergeTree encNat) encNat) encBool := by
  unfold isAncBool
  refine ComputableInPolyTime.anyWithInput (encA := encUnary) ?_ ?_
  · exact ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp (by fun_prop))
        (ComputableInPolyTime.const 1))
  · refine ComputableInPolyTime.beq (encB := encNat) ?_ (by fun_prop)
    exact computableInPolyTime_walk_comp (by fun_prop) (by fun_prop) (by fun_prop)

private theorem poly_isAncBool' {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → RawMergeTree} {u v : γ → ℕ}
    (hL : ComputableInPolyTime L encIn encRawMergeTree)
    (hu : ComputableInPolyTime u encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x ↦ isAncBool (L x) (u x) (v x)) encIn encBool :=
  poly_isAncBool.comp ((hL.prod hu).prod hv)

attribute [local fun_prop] poly_isAncBool'

private theorem poly_isChildInBool' {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → RawMergeTree} {K : γ → List ℕ} {u v : γ → ℕ}
    (hL : ComputableInPolyTime L encIn encRawMergeTree)
    (hK : ComputableInPolyTime K encIn (encList encNat))
    (hu : ComputableInPolyTime u encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x ↦ isChildInBool (L x) (K x) (u x) (v x)) encIn encBool := by
  unfold isChildInBool; fun_prop

attribute [local fun_prop] poly_isChildInBool'

private theorem poly_degInBool' {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → RawMergeTree} {K : γ → List ℕ} {u : γ → ℕ}
    (hL : ComputableInPolyTime L encIn encRawMergeTree)
    (hK : ComputableInPolyTime K encIn (encList encNat))
    (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime (fun x ↦ degInBool (L x) (K x) (u x)) encIn encUnary := by
  unfold degInBool; fun_prop

attribute [local fun_prop] poly_degInBool'

private theorem poly_isValidSubsetBool' {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → RawMergeTree} {K : γ → List ℕ}
    (hL : ComputableInPolyTime L encIn encRawMergeTree)
    (hK : ComputableInPolyTime K encIn (encList encNat)) :
    ComputableInPolyTime (fun x ↦ isValidSubsetBool (L x) (K x)) encIn encBool := by
  unfold isValidSubsetBool; fun_prop

attribute [local fun_prop] poly_isValidSubsetBool'

private theorem poly_isActiveChildBool' {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → RawMergeTree} {K : γ → List ℕ} {u c : γ → ℕ}
    (hL : ComputableInPolyTime L encIn encRawMergeTree)
    (hK : ComputableInPolyTime K encIn (encList encNat))
    (hu : ComputableInPolyTime u encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x ↦ isActiveChildBool (L x) (K x) (u x) (c x)) encIn encBool := by
  unfold isActiveChildBool; fun_prop

attribute [local fun_prop] poly_isActiveChildBool'

private theorem poly_isPrunedBool' {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → RawMergeTree} {K : γ → List ℕ} {u : γ → ℕ}
    (hL : ComputableInPolyTime L encIn encRawMergeTree)
    (hK : ComputableInPolyTime K encIn (encList encNat))
    (hu : ComputableInPolyTime u encIn encNat) :
    ComputableInPolyTime (fun x ↦ isPrunedBool (L x) (K x) (u x)) encIn encBool := by
  unfold isPrunedBool; fun_prop

attribute [local fun_prop] poly_isPrunedBool'

private theorem poly_inCanonicalPathBool' {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → RawMergeTree} {K : γ → List ℕ} {v w : γ → ℕ}
    (hL : ComputableInPolyTime L encIn encRawMergeTree)
    (hK : ComputableInPolyTime K encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x ↦ inCanonicalPathBool (L x) (K x) (v x) (w x)) encIn encBool := by
  unfold inCanonicalPathBool; fun_prop

attribute [local fun_prop] poly_inCanonicalPathBool'

private theorem poly_inducedWeightNat' {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → RawMergeTree} {K : γ → List ℕ} {v : γ → ℕ}
    (hL : ComputableInPolyTime L encIn encRawMergeTree)
    (hK : ComputableInPolyTime K encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x ↦ inducedWeightNat (L x) (K x) (v x)) encIn encNat := by
  unfold inducedWeightNat; fun_prop

attribute [local fun_prop] poly_inducedWeightNat'

private theorem poly_delCostNat' {γ : Type} {encIn : γ ↪ List Bool}
    {L : γ → RawMergeTree} {K : γ → List ℕ}
    (hL : ComputableInPolyTime L encIn encRawMergeTree)
    (hK : ComputableInPolyTime K encIn (encList encNat)) :
    ComputableInPolyTime (fun x ↦ delCostNat (L x) (K x)) encIn encNat := by
  unfold delCostNat; fun_prop

attribute [local fun_prop] poly_delCostNat'

private theorem poly_relabelCostNat' {γ : Type} {encIn : γ ↪ List Bool}
    {L₁ L₂ : γ → RawMergeTree} {M : γ → List (ℕ × ℕ)}
    (hL₁ : ComputableInPolyTime L₁ encIn encRawMergeTree)
    (hL₂ : ComputableInPolyTime L₂ encIn encRawMergeTree)
    (hM : ComputableInPolyTime M encIn (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x ↦ relabelCostNat (L₁ x) (L₂ x) (M x)) encIn encNat := by
  unfold relabelCostNat absDiffNat; fun_prop

attribute [local fun_prop] poly_relabelCostNat'

theorem computableInPolyTime_mappingCandidates :
    ComputableInPolyTime mappingCandidates encMergeTreeEditInstance
      (encList (encPair encNat encNat)) := by
  unfold mappingCandidates encMergeTreeEditInstance encRawMergeTree
  fun_prop

theorem computableInPolyTime_verifyMappingBool :
    ComputableInPolyTime verifyMappingBool
      (encWithEntries encMergeTreeEditInstance (encPair encNat encNat)) encBool := by
  unfold verifyMappingBool encWithEntries encMergeTreeEditInstance encRawMergeTree
  refine ComputableInPolyTime.bool_and' ?_ ((ComputableInPolyTime.of_finite (!·)).comp
    (ComputableInPolyTime.binary_lt' (by fun_prop)
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' (by fun_prop) (by fun_prop)) (by fun_prop))))
  refine ComputableInPolyTime.bool_and' ?_ (by fun_prop)
  refine ComputableInPolyTime.bool_and' ?_ (by fun_prop)
  refine ComputableInPolyTime.bool_and' ?_ (by fun_prop)
  refine ComputableInPolyTime.bool_and' ?_
    (ComputableInPolyTime.allWithInput (encA := encNat) (by fun_prop)
      (ComputableInPolyTime.unary_beq
        ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp
          (ComputableInPolyTime.filterWithInput (encA := encPair encNat encNat)
            (by fun_prop) (ComputableInPolyTime.beq (encB := encNat) (by fun_prop) (by fun_prop))))
        (ComputableInPolyTime.const 1)))
  refine ComputableInPolyTime.bool_and' ?_
    (ComputableInPolyTime.allWithInput (encA := encNat) (by fun_prop)
      (ComputableInPolyTime.unary_beq
        ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp
          (ComputableInPolyTime.filterWithInput (encA := encPair encNat encNat)
            (by fun_prop) (ComputableInPolyTime.beq (encB := encNat) (by fun_prop) (by fun_prop))))
        (ComputableInPolyTime.const 1)))
  refine ComputableInPolyTime.bool_and' ?_ (by fun_prop)
  refine ComputableInPolyTime.bool_and' (by fun_prop) (by fun_prop)

end PolyTimeVerifier

/-! ### Correctness of the subset verifier and `NP` membership -/

section VerifierSoundness

private theorem walk_parentTable_eq_iterate (L : RawMergeTree) (k v : ℕ) :
    walk L.parentTable k v = L.parentFn^[k] v := rfl

private theorem isAncBool_iff (L : RawMergeTree) (hL : L.isValid = true) {u v : ℕ}
    (hu : u < L.length + 1) (hv : v < L.length + 1) :
    isAncBool L u v = true ↔ (L.toEdgeMergeTree hL).IsAncestor u v := by
  let T := L.toEdgeMergeTree hL
  rw [isAncBool, List.any_eq_true, RootedTree.isAncestor_iff]
  have huV : u ∈ T.verts := by
    rw [RawMergeTree.toEdgeMergeTree_verts]; exact Finset.mem_range.mpr hu
  have hvV : v ∈ T.verts := by
    rw [RawMergeTree.toEdgeMergeTree_verts]; exact Finset.mem_range.mpr hv
  constructor
  · rintro ⟨k, _, hk⟩
    rw [beq_iff_eq, walk_parentTable_eq_iterate] at hk
    exact ⟨huV, hvV, k, hk⟩
  · rintro ⟨_, _, k, hk⟩
    have hdep : T.depth v ≤ L.length := by
      have hcard : T.depth v < T.verts.card := T.depth_lt_card hvV
      rw [RawMergeTree.toEdgeMergeTree_verts, Finset.card_range] at hcard; omega
    by_cases hle : k ≤ L.length
    · exact ⟨k, List.mem_range.mpr (by omega), by
        rw [beq_iff_eq, walk_parentTable_eq_iterate]; exact hk⟩
    · refine ⟨L.length, List.mem_range.mpr (by omega), ?_⟩
      rw [beq_iff_eq, walk_parentTable_eq_iterate]
      have h1 : T.parent^[L.length] v = T.root :=
        T.iterate_parent_eq_root_of_le (T.iterate_parent_depth hvV) hdep
      have h2 : T.parent^[k] v = T.root :=
        T.iterate_parent_eq_root_of_le (T.iterate_parent_depth hvV) (by omega)
      have hu0 : u = T.root := hk.symm.trans h2
      rw [hu0]; exact h1

private theorem isChildInBool_iff (L : RawMergeTree) (hL : L.isValid = true) {K : List ℕ}
    (hK_sub : ∀ x ∈ K, x < L.length + 1) (h0 : 0 ∈ K) {u v : ℕ} (hu : u ∈ K) (hv : v ∈ K) :
    isChildInBool L K u v = true ↔
      v ≠ 0 ∧ (L.toEdgeMergeTree hL).parentIn K.toFinset v = u := by
  let T := L.toEdgeMergeTree hL
  have hsub : K.toFinset ⊆ T.verts := fun x hx ↦
    Finset.mem_range.mpr (hK_sub x (List.mem_toFinset.mp hx))
  have hr : T.root ∈ K.toFinset := List.mem_toFinset.mpr h0
  simp only [isChildInBool, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq]
  rw [isAncBool_iff L hL (hK_sub u hu) (hK_sub v hv)]
  constructor
  · rintro ⟨⟨huv_ne, huv_anc⟩, hmid⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      have h1 : T.depth u < T.depth 0 := RootedTree.IsStrictAncestor.depth_lt ⟨huv_anc, huv_ne⟩
      have h2 : T.depth 0 = 0 := by simpa [T] using T.depth_root
      omega
    refine ⟨hv0, T.parentIn_eq_of_spec hr (hsub (List.mem_toFinset.mpr hv)) hv0
      (List.mem_toFinset.mpr hu) ⟨huv_anc, huv_ne⟩ fun w hwK hwv ↦ ?_⟩
    have hwL : w ∈ K := List.mem_toFinset.mp hwK
    rcases T.isAncestor_total_of_descendant hwv.1 huv_anc with hwu | huw
    · exact hwu
    · by_cases hweq : w = u
      · rw [hweq]; exact T.isAncestor_refl (hsub (List.mem_toFinset.mpr hu))
      · exfalso
        have hm := hmid w hwL
        have h1 : isAncBool L u w = true :=
          (isAncBool_iff L hL (hK_sub u hu) (hK_sub w hwL)).mpr huw
        have h2 : isAncBool L w v = true :=
          (isAncBool_iff L hL (hK_sub w hwL) (hK_sub v hv)).mpr hwv.1
        rcases hm with ((h | h) | h) | h
        · exact hweq h
        · exact hwv.2 h
        · rw [h1] at h; exact Bool.noConfusion h
        · rw [h2] at h; exact Bool.noConfusion h
  · rintro ⟨hv0, hpar⟩
    have hsp := T.parentIn_spec hr (hsub (List.mem_toFinset.mpr hv)) hv0
    rw [hpar] at hsp
    refine ⟨⟨hsp.2.1.2, hsp.2.1.1⟩, fun w hwL ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    -- Simplify `hnot`: `w ≠ u`, `w ≠ v`, `u ≤ w`, `w ≤ v` contradicts maximality of `parentIn`.
    by_cases hwu : w = u
    · simp [hwu] at hnot
    · by_cases hwv : w = v
      · simp [hwv] at hnot
      · by_cases huw : isAncBool L u w = true
        · by_cases hwva : isAncBool L w v = true
          · have huw' := (isAncBool_iff L hL (hK_sub u hu) (hK_sub w hwL)).mp huw
            have hwv' := (isAncBool_iff L hL (hK_sub w hwL) (hK_sub v hv)).mp hwva
            have hle := hsp.2.2 w (List.mem_toFinset.mpr hwL) ⟨hwv', hwv⟩
            exact hwu (hle.antisymm huw')
          · simp [hwva] at hnot
        · simp [huw] at hnot

private theorem degInBool_eq (L : RawMergeTree) (hL : L.isValid = true) {K : List ℕ}
    (hK_nodup : K.Nodup) (hK_sub : ∀ x ∈ K, x < L.length + 1) (h0 : 0 ∈ K)
    (hsub : K.toFinset ⊆ (L.toEdgeMergeTree hL).verts)
    (hr : (L.toEdgeMergeTree hL).root ∈ K.toFinset) {u : ℕ} (hu : u ∈ K) :
    degInBool L K u =
      ((L.toEdgeMergeTree hL).restrictRooted K.toFinset hsub hr).deg u := by
  rw [degInBool, RootedTree.deg_eq_card_children,
    ← List.toFinset_card_of_nodup (hK_nodup.filter _)]
  congr 1
  ext v
  rw [List.mem_toFinset, List.mem_filter, RootedTree.mem_children,
    RootedTree.restrictRooted_verts, RootedTree.restrictRooted_root,
    RootedTree.restrictRooted_parent, RawMergeTree.toEdgeMergeTree_root, List.mem_toFinset]
  refine and_congr_right fun hv ↦ isChildInBool_iff L hL hK_sub h0 hu hv

private theorem isValidSubsetBool_iff (L : RawMergeTree) (hL : L.isValid = true) {K : List ℕ}
    (hK_nodup : K.Nodup) (hK_sub : ∀ x ∈ K, x < L.length + 1) :
    isValidSubsetBool L K = true ↔ (L.toEdgeMergeTree hL).ValidSubset K.toFinset := by
  let T := L.toEdgeMergeTree hL
  have hsub : K.toFinset ⊆ T.verts := fun x hx ↦ by
    rw [RawMergeTree.toEdgeMergeTree_verts]
    exact Finset.mem_range.mpr (hK_sub x (List.mem_toFinset.mp hx))
  unfold isValidSubsetBool
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
    List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨h0, hrdeg⟩, hinner⟩, hleaf⟩
    have hr : T.root ∈ K.toFinset := by
      rw [RawMergeTree.toEdgeMergeTree_root]; exact List.mem_toFinset.mpr h0
    refine
      { subset := hsub
        root_mem := hr
        root_deg := by
          rw [List.toFinset_card_of_nodup hK_nodup]
          have hdeg0 : degInBool L K 0 = (T.restrictRooted K.toFinset hsub hr).deg T.root := by
            rw [RawMergeTree.toEdgeMergeTree_root]
            exact degInBool_eq L hL hK_nodup hK_sub h0 hsub hr h0
          rw [← hdeg0]
          exact hrdeg
        inner_deg := fun v hv hvr ↦ by
          have hvL : v ∈ K := List.mem_toFinset.mp hv
          rw [← degInBool_eq L hL hK_nodup hK_sub h0 hsub hr hvL]
          exact (hinner v hvL).resolve_left hvr
        leaf_preserving := fun v hv hl ↦ by
          have hvL : v ∈ K := List.mem_toFinset.mp hv
          have hvr : v ≠ 0 := by simpa [RootedTree.restrictRooted_root] using hl.2.1
          have hdeg0 : degInBool L K v = 0 := by
            rw [degInBool_eq L hL hK_nodup hK_sub h0 hsub hr hvL]; exact hl.2.2
          have hch0 := ((hleaf v hvL).resolve_left (by simp [hvr, hdeg0]))
          refine ⟨hsub hv, hvr, ?_⟩
          rw [RootedTree.deg_eq_card_children]
          have hcard : (T.children v).card = (L.filter fun e ↦ e.1 == v).length := by
            have hch : T.children v =
                (Finset.range (L.length + 1)).filter fun w ↦ w ≠ 0 ∧ L.parentFn w = v := by
              ext w; rw [RootedTree.mem_children]; simp [T]
            rw [hch, filter_children_card]
          exact hcard.trans hch0 }
  · intro hV
    have h0 : 0 ∈ K := List.mem_toFinset.mp (by simpa [T] using hV.root_mem)
    refine ⟨⟨⟨h0, ?_⟩, fun u hu ↦ ?_⟩, fun u hu ↦ ?_⟩
    · rw [← List.toFinset_card_of_nodup hK_nodup,
        degInBool_eq L hL hK_nodup hK_sub h0 hV.subset hV.root_mem h0]
      simpa [T] using hV.root_deg
    · by_cases hu0 : u = 0
      · exact Or.inl hu0
      · right
        rw [degInBool_eq L hL hK_nodup hK_sub h0 hV.subset hV.root_mem hu]
        exact hV.inner_deg u (List.mem_toFinset.mpr hu) (by simpa [T] using hu0)
    · by_cases hu0 : u = 0
      · exact Or.inl (Or.inl hu0)
      · by_cases hd0 : degInBool L K u = 0
        · right
          have hl : (T.restrictRooted K.toFinset hV.subset hV.root_mem).IsLeaf u :=
            ⟨by rw [RootedTree.restrictRooted_verts]; exact List.mem_toFinset.mpr hu,
             by rw [RootedTree.restrictRooted_root, RawMergeTree.toEdgeMergeTree_root]; exact hu0,
             by rw [← degInBool_eq L hL hK_nodup hK_sub h0 hV.subset hV.root_mem hu]; exact hd0⟩
          have hlT := hV.leaf_preserving u (List.mem_toFinset.mpr hu) hl
          have hcard : (T.children u).card = (L.filter fun e ↦ e.1 == u).length := by
            have hch : T.children u =
                (Finset.range (L.length + 1)).filter fun w ↦ w ≠ 0 ∧ L.parentFn w = u := by
              ext w; rw [RootedTree.mem_children]; simp [T]
            rw [hch, filter_children_card]
          rw [← hcard, ← RootedTree.deg_eq_card_children]; exact hlT.2.2
        · exact Or.inl (Or.inr hd0)

private theorem isPrunedBool_iff (L : RawMergeTree) (hL : L.isValid = true) {K : List ℕ}
    (hK_sub : ∀ x ∈ K, x < L.length + 1) {u : ℕ} (hu : u < L.length + 1) :
    isPrunedBool L K u = true ↔ (L.toEdgeMergeTree hL).IsPruned K.toFinset u := by
  let T := L.toEdgeMergeTree hL
  unfold isPrunedBool
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
    RootedTree.isPruned_iff, RawMergeTree.toEdgeMergeTree_verts, Finset.mem_range, hu, true_and,
    List.mem_toFinset, RootedTree.activeBranchCount_eq_card]
  refine and_congr_right fun _ ↦ ?_
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine iff_of_eq (congrArg (· = 1) (congrArg Finset.card ?_))
  ext c
  rw [List.mem_toFinset, List.mem_filter, List.mem_range, RootedTree.mem_activeChildren,
    RootedTree.mem_children]
  simp only [isActiveChildBool, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.any_eq_true,
    RawMergeTree.toEdgeMergeTree_verts, RawMergeTree.toEdgeMergeTree_root,
    RawMergeTree.toEdgeMergeTree_parent, Finset.mem_range, Finset.Nonempty, Finset.mem_inter,
    RootedTree.mem_descendants, List.mem_toFinset]
  constructor
  · rintro ⟨hc, ⟨hc0, hpc⟩, x, hxK, hcx⟩
    exact ⟨⟨hc, hc0, hpc⟩, x, (isAncBool_iff L hL hc (hK_sub x hxK)).mp hcx, hxK⟩
  · rintro ⟨⟨hc, hc0, hpc⟩, x, hcx, hxK⟩
    exact ⟨hc, ⟨hc0, hpc⟩, x, hxK, (isAncBool_iff L hL hc (hK_sub x hxK)).mpr hcx⟩

private theorem inCanonicalPathBool_iff (L : RawMergeTree) (hL : L.isValid = true) {K : List ℕ}
    (hK_sub : ∀ x ∈ K, x < L.length + 1) {v w : ℕ} (hv : v < L.length + 1) (hw : w < L.length + 1) :
    inCanonicalPathBool L K v w = true ↔
      w ∈ (L.toEdgeMergeTree hL).canonicalPathSet K.toFinset v := by
  let T := L.toEdgeMergeTree hL
  unfold inCanonicalPathBool
  rw [RootedTree.mem_canonicalPathSet]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq,
    RawMergeTree.toEdgeMergeTree_verts, RawMergeTree.toEdgeMergeTree_root, Finset.mem_range, hw,
    true_and]
  rw [isAncBool_iff L hL hw hv]
  constructor
  · rintro ⟨⟨hw0, hwv⟩, hall⟩
    refine ⟨hw0, hwv, fun z hz hwz hzv ↦ ?_⟩
    have hz_lt : z < L.length + 1 := Finset.mem_range.mp hz
    have h1 := hall z (List.mem_range.mpr hz_lt)
    have h2 : isAncBool L w z = true := (isAncBool_iff L hL hw hz_lt).mpr hwz
    have h3 : isAncBool L z v = true := (isAncBool_iff L hL hz_lt hv).mpr hzv.1
    rw [← isPrunedBool_iff L hL hK_sub hz_lt]
    rcases h1 with ((h | h) | h) | h
    · exact absurd h hzv.2
    · rw [h2] at h; exact Bool.noConfusion h
    · rw [h3] at h; exact Bool.noConfusion h
    · exact h
  · rintro ⟨hw0, hwv, hall⟩
    refine ⟨⟨hw0, hwv⟩, fun z hz ↦ ?_⟩
    have hz_lt : z < L.length + 1 := List.mem_range.mp hz
    by_cases hzv : z = v
    · exact Or.inl (Or.inl (Or.inl hzv))
    · by_cases hwz : isAncBool L w z = true
      · by_cases hzva : isAncBool L z v = true
        · right
          rw [isPrunedBool_iff L hL hK_sub hz_lt]
          exact hall z (Finset.mem_range.mpr hz_lt)
            ((isAncBool_iff L hL hw hz_lt).mp hwz)
            ⟨(isAncBool_iff L hL hz_lt hv).mp hzva, hzv⟩
        · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hzva))
      · exact Or.inl (Or.inl (Or.inr (Bool.eq_false_iff.mpr hwz)))

private theorem inducedWeightNat_cast (L : RawMergeTree) (hL : L.isValid = true) {K : List ℕ}
    (hK_sub : ∀ x ∈ K, x < L.length + 1) {v : ℕ} (hv : v < L.length + 1) :
    (inducedWeightNat L K v : ℝ) = (L.toEdgeMergeTree hL).inducedWeight K.toFinset v := by
  let T := L.toEdgeMergeTree hL
  rw [inducedWeightNat, EdgeMergeTree.inducedWeight_eq_sum]
  have hnd : ((List.range (L.length + 1)).filter fun w ↦ inCanonicalPathBool L K v w).Nodup :=
    List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnd, Nat.cast_sum]
  have hset : ((List.range (L.length + 1)).filter fun w ↦ inCanonicalPathBool L K v w).toFinset =
      T.canonicalPathSet K.toFinset v := by
    ext w
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hw, hcp⟩; exact (inCanonicalPathBool_iff L hL hK_sub hv hw).mp hcp
    · intro hcp
      have hw : w < L.length + 1 := Finset.mem_range.mp (RootedTree.mem_canonicalPathSet.mp hcp).1
      exact ⟨hw, (inCanonicalPathBool_iff L hL hK_sub hv hw).mpr hcp⟩
  rw [hset]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private theorem delCostNat_cast (L : RawMergeTree) (hL : L.isValid = true) {K : List ℕ}
    (hK_sub : ∀ x ∈ K, x < L.length + 1) :
    (delCostNat L K : ℝ) = (L.toEdgeMergeTree hL).delCost K.toFinset := by
  let T := L.toEdgeMergeTree hL
  rw [delCostNat, EdgeMergeTree.delCost_eq_sum_uncovered]
  have hnd : ((List.range (L.length + 1)).filter fun w ↦
      w != 0 && !(K.any fun v ↦ v != 0 && inCanonicalPathBool L K v w)).Nodup :=
    List.nodup_range.filter _
  rw [← List.sum_toFinset _ hnd, Nat.cast_sum]
  have hset : ((List.range (L.length + 1)).filter fun w ↦
      w != 0 && !(K.any fun v ↦ v != 0 && inCanonicalPathBool L K v w)).toFinset =
      (T.verts.erase T.root) \ T.coveredEdges K.toFinset := by
    ext w
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_sdiff, Finset.mem_erase,
      RawMergeTree.toEdgeMergeTree_verts, RawMergeTree.toEdgeMergeTree_root, Finset.mem_range,
      RootedTree.mem_coveredEdges]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.any_eq_false,
      Finset.mem_erase, List.mem_toFinset, not_exists, not_and]
    constructor
    · rintro ⟨hw, hw0, hnot⟩
      refine ⟨⟨hw0, hw⟩, fun v ⟨hv0, hvK⟩ hcp ↦ ?_⟩
      exact hnot v hvK hv0 ((inCanonicalPathBool_iff L hL hK_sub (hK_sub v hvK) hw).mpr hcp)
    · rintro ⟨⟨hw0, hw⟩, hnot⟩
      exact ⟨hw, hw0, fun v hvK hv0 hcp ↦
        hnot v ⟨hv0, hvK⟩ ((inCanonicalPathBool_iff L hL hK_sub (hK_sub v hvK) hw).mp hcp)⟩
  rw [hset]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private theorem absDiffNat_cast (a b : ℕ) : (absDiffNat a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold absDiffNat
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

/-- Exact equivalence between the polynomial-time verifier and existence of a deformation mapping
of cost at most `c`. -/
private theorem verifyMappingBool_iff (inst : MergeTreeEditInstance) (M : List (ℕ × ℕ))
    (hM_nd : M.Nodup) (hM_sub : ∀ p ∈ M, p ∈ mappingCandidates inst) :
    verifyMappingBool (inst, M) = true ↔
      ∃ (h1 : inst.1.1.isValid = true) (h2 : inst.1.2.isValid = true)
        (DM : DeformationMapping (inst.1.1.toEdgeMergeTree h1) (inst.1.2.toEdgeMergeTree h2)),
        M.toFinset = DM.K₁.image (fun u ↦ (u, DM.iso.toFun u)) ∧ DM.cost ≤ (inst.2 : ℝ) := by
  let L₁ := inst.1.1
  let L₂ := inst.1.2
  let c := inst.2
  let K₁ := M.map Prod.fst
  let K₂ := M.map Prod.snd
  have hM_bnd : ∀ p ∈ M, p.1 < L₁.length + 1 ∧ p.2 < L₂.length + 1 := by
    intro p hp
    have hm := hM_sub p hp
    simp only [mappingCandidates, List.mem_flatMap, List.mem_range, List.mem_map] at hm
    obtain ⟨u, hu, v, hv, hp_eq⟩ := hm
    rw [← hp_eq]; exact ⟨hu, hv⟩
  have hK₁_bnd : ∀ u ∈ K₁, u < L₁.length + 1 := by
    intro u hu; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu; exact (hM_bnd p hp).1
  have hK₂_bnd : ∀ v ∈ K₂, v < L₂.length + 1 := by
    intro v hv; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv; exact (hM_bnd p hp).2
  constructor
  · intro hv
    unfold verifyMappingBool at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h00⟩, hrow⟩, hcol⟩, hanc⟩, hV1⟩, hV2⟩, hcost_le⟩
    -- Prove `K₁` and `K₂` are `Nodup` from `hrow`/`hcol` + `hM_nd`.
    have huniq_r : ∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.1 = p₂.1 → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hlen1 : (M.filter fun p ↦ p.1 == p₁.1).length = 1 :=
        hrow p₁.1 (List.mem_map_of_mem hp₁)
      have h1m : p₁ ∈ M.filter (fun p ↦ p.1 == p₁.1) :=
        List.mem_filter.mpr ⟨hp₁, by simp⟩
      have h2m : p₂ ∈ M.filter (fun p ↦ p.1 == p₁.1) :=
        List.mem_filter.mpr ⟨hp₂, by simp [heq]⟩
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
      rw [ha, List.mem_singleton] at h1m h2m
      exact h1m.trans h2m.symm
    have huniq_l : ∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.2 = p₂.2 → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hlen1 : (M.filter fun p ↦ p.2 == p₁.2).length = 1 :=
        hcol p₁.2 (List.mem_map_of_mem hp₁)
      have h1m : p₁ ∈ M.filter (fun p ↦ p.2 == p₁.2) :=
        List.mem_filter.mpr ⟨hp₁, by simp⟩
      have h2m : p₂ ∈ M.filter (fun p ↦ p.2 == p₁.2) :=
        List.mem_filter.mpr ⟨hp₂, by simp [heq]⟩
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
      rw [ha, List.mem_singleton] at h1m h2m
      exact h1m.trans h2m.symm
    have hK₁_nd : K₁.Nodup :=
      List.Nodup.map_on (fun p₁ hp₁ p₂ hp₂ heq ↦ huniq_r p₁ hp₁ p₂ hp₂ heq) hM_nd
    have hK₂_nd : K₂.Nodup :=
      List.Nodup.map_on (fun p₁ hp₁ p₂ hp₂ heq ↦ huniq_l p₁ hp₁ p₂ hp₂ heq) hM_nd
    have hValid1 : (L₁.toEdgeMergeTree h1).ValidSubset K₁.toFinset :=
      (isValidSubsetBool_iff L₁ h1 hK₁_nd hK₁_bnd).mp hV1
    have hValid2 : (L₂.toEdgeMergeTree h2).ValidSubset K₂.toFinset :=
      (isValidSubsetBool_iff L₂ h2 hK₂_nd hK₂_bnd).mp hV2
    -- Define bijection `f : K₁ → K₂`, `g : K₂ → K₁` from `M`.
    let f : ℕ → ℕ := fun u ↦ ((M.filter fun p ↦ p.1 == u).headD (0, 0)).2
    let g : ℕ → ℕ := fun v ↦ ((M.filter fun p ↦ p.2 == v).headD (0, 0)).1
    have hf_pair : ∀ p ∈ M, f p.1 = p.2 := fun p hp ↦ by
      have hlen1 := hrow p.1 (List.mem_map_of_mem hp)
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
      have hpm : p ∈ M.filter (fun q ↦ q.1 == p.1) := List.mem_filter.mpr ⟨hp, by simp⟩
      rw [ha, List.mem_singleton] at hpm
      dsimp only [f]
      rw [ha, List.headD_cons, hpm]
    have hg_pair : ∀ p ∈ M, g p.2 = p.1 := fun p hp ↦ by
      have hlen1 := hcol p.2 (List.mem_map_of_mem hp)
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
      have hpm : p ∈ M.filter (fun q ↦ q.2 == p.2) := List.mem_filter.mpr ⟨hp, by simp⟩
      rw [ha, List.mem_singleton] at hpm
      dsimp only [g]
      rw [ha, List.headD_cons, hpm]
    let T₁ := L₁.toEdgeMergeTree h1
    let T₂ := L₂.toEdgeMergeTree h2
    let iso : TreeIso (T₁.restrict K₁.toFinset hValid1).toRootedTree
        (T₂.restrict K₂.toFinset hValid2).toRootedTree :=
      TreeIso.of_isAncestor_iff f g
        (fun u hu ↦ by
          rw [EdgeMergeTree.restrict_verts, List.mem_toFinset] at hu ⊢
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
          rw [hf_pair p hp]; exact List.mem_map_of_mem hp)
        (fun v hv ↦ by
          rw [EdgeMergeTree.restrict_verts, List.mem_toFinset] at hv ⊢
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
          rw [hg_pair p hp]; exact List.mem_map_of_mem hp)
        (fun u hu ↦ by
          rw [EdgeMergeTree.restrict_verts, List.mem_toFinset] at hu
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
          rw [hf_pair p hp, hg_pair p hp])
        (fun v hv ↦ by
          rw [EdgeMergeTree.restrict_verts, List.mem_toFinset] at hv
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
          rw [hg_pair p hp, hf_pair p hp])
        (by
          rw [EdgeMergeTree.restrict_root, EdgeMergeTree.restrict_root,
            RawMergeTree.toEdgeMergeTree_root, RawMergeTree.toEdgeMergeTree_root]
          exact hf_pair (0, 0) h00)
        (fun u hu v hv ↦ by
          rw [EdgeMergeTree.restrict_verts] at hu hv
          rw [T₂.restrict_toRootedTree, T₁.restrict_toRootedTree,
            T₂.restrictRooted_isAncestor_iff hValid2.subset hValid2.root_mem
              (by
                rw [List.mem_toFinset] at hu ⊢
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
                rw [hf_pair p hp]; exact List.mem_map_of_mem hp)
              (by
                rw [List.mem_toFinset] at hv ⊢
                obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
                rw [hf_pair q hq]; exact List.mem_map_of_mem hq),
            T₁.restrictRooted_isAncestor_iff hValid1.subset hValid1.root_mem hu hv]
          rw [List.mem_toFinset] at hu hv
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
          rw [hf_pair p hp, hf_pair q hq,
            ← isAncBool_iff L₁ h1 (hM_bnd p hp).1 (hM_bnd q hq).1,
            ← isAncBool_iff L₂ h2 (hM_bnd p hp).2 (hM_bnd q hq).2, hanc p hp q hq])
    let DM : DeformationMapping T₁ T₂ :=
      { K₁ := K₁.toFinset
        K₂ := K₂.toFinset
        hK₁ := hValid1
        hK₂ := hValid2
        iso := iso }
    refine ⟨h1, h2, DM, ?_, ?_⟩
    · ext ⟨u, v⟩
      rw [List.mem_toFinset, Finset.mem_image]
      constructor
      · intro hp
        exact ⟨u, List.mem_toFinset.mpr (List.mem_map_of_mem hp),
          Prod.ext rfl (hf_pair (u, v) hp)⟩
      · rintro ⟨a, ha, hpair⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
        have hf_eq : DM.iso.toFun p.1 = p.2 := hf_pair p hp
        rw [hf_eq] at hpair
        have : p = (u, v) := by cases p; cases hpair; rfl
        rwa [← this]
    · have hrel_cast : (relabelCostNat L₁ L₂ M : ℝ) = DM.relabelCost := by
        rw [relabelCostNat, DeformationMapping.relabelCost_eq_sum]
        rw [← List.sum_toFinset _ (hM_nd.filter _), Nat.cast_sum]
        have himg : ((M.filter fun p ↦ p.1 != 0).toFinset).image Prod.fst =
            DM.K₁.erase T₁.root := by
          ext u
          rw [Finset.mem_image, Finset.mem_erase, RawMergeTree.toEdgeMergeTree_root]
          simp only [DM, K₁, List.mem_toFinset, List.mem_filter, List.mem_map, bne_iff_ne, ne_eq]
          constructor
          · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩; exact ⟨hp0, p, hp, rfl⟩
          · rintro ⟨hu0, p, hp, rfl⟩; exact ⟨p, ⟨hp, hu0⟩, rfl⟩
        rw [← himg, Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq ↦
          huniq_r p₁ (List.mem_filter.mp (List.mem_toFinset.mp hp₁)).1
            p₂ (List.mem_filter.mp (List.mem_toFinset.mp hp₂)).1 heq)]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpM : p ∈ M := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
        rw [absDiffNat_cast, inducedWeightNat_cast L₁ h1 hK₁_bnd (hM_bnd p hpM).1,
          inducedWeightNat_cast L₂ h2 hK₂_bnd (hM_bnd p hpM).2]
        have hf_eq : DM.iso.toFun p.1 = p.2 := hf_pair p hpM
        rw [hf_eq]
      rw [DM.cost_eq, ← delCostNat_cast L₁ h1 hK₁_bnd, ← delCostNat_cast L₂ h2 hK₂_bnd,
        ← hrel_cast]
      have hcast : ((delCostNat L₁ K₁ + relabelCostNat L₁ L₂ M + delCostNat L₂ K₂ : ℕ) : ℝ) ≤
          (c : ℝ) := by exact_mod_cast hcost_le
      push_cast at hcast
      linarith
  · rintro ⟨h1, h2, DM, hM_eq, hcost_le⟩
    let T₁ := L₁.toEdgeMergeTree h1
    let T₂ := L₂.toEdgeMergeTree h2
    have hmem_iff : ∀ p : ℕ × ℕ, p ∈ M ↔ p.1 ∈ DM.K₁ ∧ DM.iso.toFun p.1 = p.2 := fun p ↦ by
      rw [← List.mem_toFinset, hM_eq, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, heq⟩; cases heq; exact ⟨hu, rfl⟩
      · rintro ⟨hu, heq⟩; exact ⟨p.1, hu, Prod.ext rfl heq⟩
    have hK₁_set : K₁.toFinset = DM.K₁ := by
      ext u; simp only [K₁, List.mem_toFinset, List.mem_map, hmem_iff]
      exact ⟨fun ⟨_, ⟨hu, _⟩, h⟩ ↦ h ▸ hu, fun hu ↦ ⟨(u, DM.iso.toFun u), ⟨hu, rfl⟩, rfl⟩⟩
    have hK₂_set : K₂.toFinset = DM.K₂ := by
      ext v; simp only [K₂, List.mem_toFinset, List.mem_map, hmem_iff]
      constructor
      · rintro ⟨p, ⟨hu, heq⟩, rfl⟩
        rw [← heq]
        simpa [EdgeMergeTree.restrict_verts] using
          DM.iso.map_mem p.1 (by rw [EdgeMergeTree.restrict_verts]; exact hu)
      · intro hv
        have hu : DM.iso.invFun v ∈ DM.K₁ := by
          simpa [EdgeMergeTree.restrict_verts] using
            DM.iso.inv_mem v (by rw [EdgeMergeTree.restrict_verts]; exact hv)
        have hrv : DM.iso.toFun (DM.iso.invFun v) = v :=
          DM.iso.right_inv v (by rw [EdgeMergeTree.restrict_verts]; exact hv)
        exact ⟨(DM.iso.invFun v, v), ⟨hu, hrv⟩, rfl⟩
    have hK₁_nd : K₁.Nodup :=
      List.Nodup.map_on (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have h1' := (hmem_iff p₁).mp hp₁
        have h2' := (hmem_iff p₂).mp hp₂
        exact Prod.ext heq (h1'.2.symm.trans (by rw [heq]; exact h2'.2))) hM_nd
    have hK₂_nd : K₂.Nodup :=
      List.Nodup.map_on (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have h1' := (hmem_iff p₁).mp hp₁
        have h2' := (hmem_iff p₂).mp hp₂
        have heq1 : p₁.1 = p₂.1 := DM.iso.injOn
          (by rw [EdgeMergeTree.restrict_verts]; exact h1'.1)
          (by rw [EdgeMergeTree.restrict_verts]; exact h2'.1) (h1'.2.trans (heq.trans h2'.2.symm))
        exact Prod.ext heq1 heq) hM_nd
    unfold verifyMappingBool
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hmem_iff]
      exact ⟨DM.hK₁.root_mem, by simpa [EdgeMergeTree.restrict_root] using DM.iso.map_root⟩
    · intro u hu
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      have hf : M.filter (fun q ↦ q.1 == p.1) = [p] := by
        have hnd := hM_nd.filter (fun q ↦ q.1 == p.1)
        have hset : (M.filter (fun q ↦ q.1 == p.1)).toFinset = {p} := by
          ext q; rw [List.mem_toFinset, List.mem_filter, Finset.mem_singleton, beq_iff_eq]
          constructor
          · rintro ⟨hq, hq1⟩
            have h1' := (hmem_iff q).mp hq
            have h2' := (hmem_iff p).mp hp
            exact Prod.ext hq1 (h1'.2.symm.trans (by rw [hq1]; exact h2'.2))
          · rintro rfl; exact ⟨hp, rfl⟩
        have hlen1 : (M.filter (fun q ↦ q.1 == p.1)).length = 1 := by
          rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_singleton]
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
        have hpm : p ∈ M.filter (fun q ↦ q.1 == p.1) := List.mem_filter.mpr ⟨hp, by simp⟩
        rw [ha, List.mem_singleton] at hpm
        rw [ha, hpm]
      rw [hf]; rfl
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      have hnd := hM_nd.filter (fun q ↦ q.2 == p.2)
      have hset : (M.filter (fun q ↦ q.2 == p.2)).toFinset = {p} := by
        ext q; rw [List.mem_toFinset, List.mem_filter, Finset.mem_singleton, beq_iff_eq]
        constructor
        · rintro ⟨hq, hq2⟩
          have h1' := (hmem_iff q).mp hq
          have h2' := (hmem_iff p).mp hp
          have hq1 : q.1 = p.1 := DM.iso.injOn
            (by rw [EdgeMergeTree.restrict_verts]; exact h1'.1)
            (by rw [EdgeMergeTree.restrict_verts]; exact h2'.1)
            (h1'.2.trans (hq2.trans h2'.2.symm))
          exact Prod.ext hq1 hq2
        · rintro rfl; exact ⟨hp, rfl⟩
      rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_singleton]
    · intro p₁ hp₁ p₂ hp₂
      have h1' := (hmem_iff p₁).mp hp₁
      have h2' := (hmem_iff p₂).mp hp₂
      apply Bool.eq_iff_iff.mpr
      rw [isAncBool_iff L₁ h1 (hM_bnd p₁ hp₁).1 (hM_bnd p₂ hp₂).1,
        isAncBool_iff L₂ h2 (hM_bnd p₁ hp₁).2 (hM_bnd p₂ hp₂).2]
      have h12 := DM.iso.map_isAncestor_iff (by rw [EdgeMergeTree.restrict_verts]; exact h1'.1)
        (by rw [EdgeMergeTree.restrict_verts]; exact h2'.1)
      have hr1 : (T₁.restrict DM.K₁ DM.hK₁).toRootedTree.IsAncestor p₁.1 p₂.1 ↔
          T₁.IsAncestor p₁.1 p₂.1 := by
        rw [T₁.restrict_toRootedTree]
        exact T₁.restrictRooted_isAncestor_iff DM.hK₁.subset DM.hK₁.root_mem h1'.1 h2'.1
      have hr2 : ∀ a b, a ∈ DM.K₂ → b ∈ DM.K₂ →
          ((T₂.restrict DM.K₂ DM.hK₂).toRootedTree.IsAncestor a b ↔ T₂.IsAncestor a b) :=
        fun a b ha hb ↦ by
          rw [T₂.restrict_toRootedTree]
          exact T₂.restrictRooted_isAncestor_iff DM.hK₂.subset DM.hK₂.root_mem ha hb
      have hp1K2 : p₁.2 ∈ DM.K₂ := by
        rw [← h1'.2]; simpa [EdgeMergeTree.restrict_verts] using
          DM.iso.map_mem p₁.1 (by rw [EdgeMergeTree.restrict_verts]; exact h1'.1)
      have hp2K2 : p₂.2 ∈ DM.K₂ := by
        rw [← h2'.2]; simpa [EdgeMergeTree.restrict_verts] using
          DM.iso.map_mem p₂.1 (by rw [EdgeMergeTree.restrict_verts]; exact h2'.1)
      rw [h1'.2, h2'.2] at h12
      exact (hr1.symm.trans h12.symm).trans (hr2 p₁.2 p₂.2 hp1K2 hp2K2)
    · rw [isValidSubsetBool_iff L₁ h1 hK₁_nd hK₁_bnd, hK₁_set]; exact DM.hK₁
    · rw [isValidSubsetBool_iff L₂ h2 hK₂_nd hK₂_bnd, hK₂_set]; exact DM.hK₂
    · have hrel_cast : (relabelCostNat L₁ L₂ M : ℝ) = DM.relabelCost := by
        rw [relabelCostNat, DeformationMapping.relabelCost_eq_sum]
        rw [← List.sum_toFinset _ (hM_nd.filter _), Nat.cast_sum]
        have himg : ((M.filter fun p ↦ p.1 != 0).toFinset).image Prod.fst =
            DM.K₁.erase T₁.root := by
          ext u
          rw [Finset.mem_image, Finset.mem_erase, RawMergeTree.toEdgeMergeTree_root]
          simp only [List.mem_toFinset, List.mem_filter, bne_iff_ne, ne_eq, hmem_iff]
          constructor
          · rintro ⟨p, ⟨⟨hu, _⟩, hp0⟩, rfl⟩; exact ⟨hp0, hu⟩
          · rintro ⟨hu0, hu⟩; exact ⟨(u, DM.iso.toFun u), ⟨⟨hu, rfl⟩, hu0⟩, rfl⟩
        rw [← himg, Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          have h1' := (hmem_iff p₁).mp (List.mem_filter.mp (List.mem_toFinset.mp hp₁)).1
          have h2' := (hmem_iff p₂).mp (List.mem_filter.mp (List.mem_toFinset.mp hp₂)).1
          exact Prod.ext heq (h1'.2.symm.trans (by rw [heq]; exact h2'.2)))]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpM : p ∈ M := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
        have h1' := (hmem_iff p).mp hpM
        rw [absDiffNat_cast, inducedWeightNat_cast L₁ h1 hK₁_bnd (hM_bnd p hpM).1,
          inducedWeightNat_cast L₂ h2 hK₂_bnd (hM_bnd p hpM).2, hK₁_set, hK₂_set, h1'.2]
      have hcost_eq : ((delCostNat L₁ K₁ + relabelCostNat L₁ L₂ M + delCostNat L₂ K₂ : ℕ) : ℝ) =
          DM.cost := by
        push_cast
        rw [DM.cost_eq, delCostNat_cast L₁ h1 hK₁_bnd, delCostNat_cast L₂ h2 hK₂_bnd,
          hK₁_set, hK₂_set, hrel_cast]
      exact_mod_cast (hcost_eq ▸ hcost_le :
        ((delCostNat L₁ K₁ + relabelCostNat L₁ L₂ M + delCostNat L₂ K₂ : ℕ) : ℝ) ≤ (c : ℝ))

/-- **NP Membership (`main.tex:868`)**: the unconstrained deformation-based merge tree edit
distance decision problem belongs to `NP`. -/
theorem mergeTreeEditDecision_mem_NP :
    MergeTreeEditDecision ∈ NP encMergeTreeEditInstance := by
  convert mem_NP_of_subsetWitness (enc := encMergeTreeEditInstance) (encγ := encPair encNat encNat)
    (vs := mappingCandidates) (check := verifyMappingBool)
    (P := fun inst S ↦
      ∃ (h1 : inst.1.1.isValid = true) (h2 : inst.1.2.isValid = true)
        (DM : DeformationMapping (inst.1.1.toEdgeMergeTree h1) (inst.1.2.toEdgeMergeTree h2)),
        S = DM.K₁.image (fun u ↦ (u, DM.iso.toFun u)) ∧ DM.cost ≤ (inst.2 : ℝ))
    computableInPolyTime_mappingCandidates computableInPolyTime_verifyMappingBool
    (fun inst l hl hsub ↦ verifyMappingBool_iff inst l hl hsub) using 1
  ext inst
  simp only [MergeTreeEditDecision, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, hdist⟩
    obtain ⟨DM, hDM⟩ := exists_min_deformationMapping_editDist
      (inst.1.1.toEdgeMergeTree h1) (inst.1.2.toEdgeMergeTree h2)
    refine ⟨DM.K₁.image (fun u ↦ (u, DM.iso.toFun u)), ?_, h1, h2, DM, rfl, hDM.symm ▸ hdist⟩
    intro p hp
    obtain ⟨u, huK, rfl⟩ := Finset.mem_image.mp hp
    have hu_lt : u < inst.1.1.length + 1 := Finset.mem_range.mp (DM.hK₁.subset huK)
    have hfv_lt : DM.iso.toFun u < inst.1.2.length + 1 := by
      have hvK : DM.iso.toFun u ∈ DM.K₂ := by
        simpa [EdgeMergeTree.restrict_verts] using
          DM.iso.map_mem u (by rw [EdgeMergeTree.restrict_verts]; exact huK)
      exact Finset.mem_range.mp (DM.hK₂.subset hvK)
    simp only [mappingCandidates, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨u, hu_lt, DM.iso.toFun u, hfv_lt, rfl⟩
  · rintro ⟨S, _, h1, h2, DM, _, hcost⟩
    exact ⟨h1, h2, (editDist_le_cost DM).trans hcost⟩

end VerifierSoundness

end Papers.arxiv_2308_08484
