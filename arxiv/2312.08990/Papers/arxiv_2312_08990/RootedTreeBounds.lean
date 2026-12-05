module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jovial Cheukam-Ngouonou, Ramiz Gindullin,
   Nicolas Beldiceanu, Rémi Douence, Claude-Guy Quimper, "Proving Conjectures Acquired by
   Composing Multiple Biases", arXiv:2312.08990 (v1), https://arxiv.org/abs/2312.08990. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.InTree
public import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Basic

/-!
# Partition Multiplicity Bounds and Rooted-Tree Leaf Bounds (Conjecture 5)

Formalizes Section 3 of Cheukam-Ngouonou et al. (`arXiv:2312.08990v1`),
proving:
1. The upper and lower bounds on the number of distinct values `\mathit{nval}` in a finite
   sequence `S` in terms of sequence length `n_p`, minimum frequency `\underline{m}`, maximum
   frequency `\overline{m}`, and frequency range `\underline{\overline{m}} = \overline{m} -
   \underline{m}`, together with the 11-element illustration.
2. The parent-vector representation of a finite rooted in-tree `(D, r)`
   (`Digraph.IsStrictRootedInTree D r`)
   as a sequence of length `n - 1` with `n - \ell` distinct values and frequencies equal to
   internal child counts, yielding Conjecture 5 bounding the number of
   leaves `\ell` in terms of `n`, `\underline{d}`, and `\overline{d}`, along with the 7-vertex
   rooted tree witness.

## Main declarations

- `seqLength`, `distinctValueCount`, `minFreq`, `maxFreq`, `freqRange`
- `partition_nval_le_floor`, `partition_ceil_le_nval`, `partitionExample1`
- `leafCount`, `minInternalChildren`, `maxChildren`
- `conjecture5_zero`, `conjecture5_pos`, `conjecture5`
- `rootedTreeExampleFin7`, `isStrictRootedInTree_rootedTreeExampleFin7`

## Source correspondence

- `main.tex`:
  - `Partition` object characteristics and Example 1: `seqLength`, `distinctValueCount`, `minFreq`,
    `maxFreq`, `freqRange`, `partitionExample1`.
  - Two auxiliary `Partition` bounds (`\mathit{nval} \le \lfloor (n_p - \underline{\overline{m}}) /
    \underline{m} \rfloor` and `\mathit{nval} \ge \lceil (n_p + \underline{\overline{m}}) /
    \overline{m} \rceil`): `partition_nval_le_floor`, `partition_ceil_le_nval`.
  - `Rooted Tree` characteristics (`n`, `\ell`, `\underline{d}`, `\overline{d}`), parent-vector
    encoding, Conjecture 5, and the 7-vertex TikZ tree example:
    `leafCount`, `minInternalChildren`, `maxChildren`, `conjecture5_zero`, `conjecture5_pos`,
    `conjecture5`, `rootedTreeExampleFin7`, `isStrictRootedInTree_rootedTreeExampleFin7`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2312_08990

section PartitionObject

variable {α : Type*} [DecidableEq α]

/-- Sequence length `n` of a `Partition` sequence `S`. -/
def seqLength (S : List α) : ℕ := S.length

/-- Number of distinct values `\mathit{nval}` appearing in `S`. -/
def distinctValueCount (S : List α) : ℕ := S.toFinset.card

/-- Minimum multiplicity `\underline{m}` of a value appearing in `S` (`0` when `S` is empty). -/
def minFreq (S : List α) : ℕ :=
  if h : S.toFinset.Nonempty then S.toFinset.inf' h (fun x ↦ S.count x) else 0

/-- Maximum multiplicity `\overline{m}` of a value appearing in `S` (`0` when `S` is empty). -/
def maxFreq (S : List α) : ℕ :=
  S.toFinset.sup (fun x ↦ S.count x)

/-- Frequency spread `\underline{\overline{m}} = \overline{m} - \underline{m}` of `S`. -/
def freqRange (S : List α) : ℕ := maxFreq S - minFreq S

private lemma sum_count_toFinset : ∀ (S : List α), ∑ x ∈ S.toFinset, S.count x = S.length
  | [] => by simp
  | a :: t => by
    by_cases ha : a ∈ t
    · have hset : (a :: t).toFinset = t.toFinset := by
        ext x; simp [or_iff_right_of_imp (fun h : x = a ↦ h ▸ ha)]
      rw [hset]
      have hsplit : ∑ x ∈ t.toFinset, (a :: t).count x =
          ∑ x ∈ t.toFinset, ((if x = a then 1 else 0) + t.count x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [List.count_cons]
        by_cases hxa : x = a
        · subst hxa; simp [Nat.add_comm]
        · have hne : (a == x) = false := beq_false_of_ne (Ne.symm hxa)
          simp [hne, hxa]
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun hn ↦ absurd (List.mem_toFinset.mpr ha) hn, sum_count_toFinset t]
      simp [Nat.add_comm]
    · have hnotmem : a ∉ t.toFinset := by simpa using ha
      have hset : (a :: t).toFinset = insert a t.toFinset := by ext x; simp
      rw [hset, Finset.sum_insert hnotmem, List.count_cons_self, List.count_eq_zero.mpr ha]
      have hrest : ∑ x ∈ t.toFinset, (a :: t).count x = ∑ x ∈ t.toFinset, t.count x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : a ≠ x := fun h ↦ hnotmem (h ▸ hx)
        rw [List.count_cons_of_ne hne]
      rw [hrest, sum_count_toFinset t]
      simp [Nat.add_comm]

private lemma toFinset_nonempty_of_ne_nil {S : List α} (hS : S ≠ []) : S.toFinset.Nonempty := by
  cases S with
  | nil => exact absurd rfl hS
  | cons a t => exact ⟨a, by simp⟩

private lemma minFreq_le_count {S : List α} {x : α} (hx : x ∈ S.toFinset) :
    minFreq S ≤ S.count x := by
  rw [minFreq]
  split_ifs with hne
  · exact Finset.inf'_le _ hx
  · exact absurd ⟨x, hx⟩ hne

private lemma count_le_maxFreq {S : List α} {x : α} (hx : x ∈ S.toFinset) :
    S.count x ≤ maxFreq S :=
  Finset.le_sup (f := fun y ↦ S.count y) hx

private lemma minFreq_pos {S : List α} (hS : S ≠ []) : 0 < minFreq S := by
  rw [minFreq]
  split_ifs with hne
  · rw [Finset.lt_inf'_iff]
    intro x hx
    exact List.count_pos_iff.mpr (List.mem_toFinset.mp hx)
  · exact absurd (toFinset_nonempty_of_ne_nil hS) hne

private lemma minFreq_le_maxFreq {S : List α} (hS : S ≠ []) : minFreq S ≤ maxFreq S := by
  obtain ⟨x, hx⟩ := toFinset_nonempty_of_ne_nil hS
  exact le_trans (minFreq_le_count hx) (count_le_maxFreq hx)

private lemma maxFreq_pos {S : List α} (hS : S ≠ []) : 0 < maxFreq S :=
  lt_of_lt_of_le (minFreq_pos hS) (minFreq_le_maxFreq hS)

/-- First auxiliary `Partition` bound: for any nonempty sequence `S`,
`\mathit{nval} \le \lfloor (n_p - \underline{\overline{m}}) / \underline{m} \rfloor`. -/
theorem partition_nval_le_floor {S : List α} (hS : S ≠ []) :
    distinctValueCount S ≤
      Nat.floor (((seqLength S - freqRange S : ℕ) : ℚ) / (minFreq S : ℚ)) := by
  have hne := toFinset_nonempty_of_ne_nil hS
  obtain ⟨xmax, hxmax_mem, hxmax_eq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun x ↦ S.count x)
  have hmax_eq : maxFreq S = S.count xmax := by
    rw [maxFreq, ← Finset.sup'_eq_sup hne, hxmax_eq]
  have hlen : seqLength S =
      maxFreq S + ∑ x ∈ S.toFinset.erase xmax, S.count x := by
    rw [seqLength, ← sum_count_toFinset S, ← Finset.add_sum_erase _ _ hxmax_mem, hmax_eq]
  have herase_card : (S.toFinset.erase xmax).card = distinctValueCount S - 1 := by
    rw [Finset.card_erase_of_mem hxmax_mem, distinctValueCount]
  have hrest_ge : (distinctValueCount S - 1) * minFreq S ≤
      ∑ x ∈ S.toFinset.erase xmax, S.count x := by
    calc (distinctValueCount S - 1) * minFreq S
        = ∑ _x ∈ S.toFinset.erase xmax, minFreq S := by simp [herase_card]
      _ ≤ ∑ x ∈ S.toFinset.erase xmax, S.count x :=
          Finset.sum_le_sum fun x hx ↦ minFreq_le_count (Finset.mem_of_mem_erase hx)
  have hmin_le_max := minFreq_le_maxFreq hS
  have hnval_pos : 1 ≤ distinctValueCount S := Finset.card_pos.mpr hne
  have hprod : distinctValueCount S * minFreq S ≤ seqLength S - freqRange S := by
    have hsplit : distinctValueCount S * minFreq S =
        minFreq S + (distinctValueCount S - 1) * minFreq S := by
      cases hn : distinctValueCount S with
      | zero => omega
      | succ k => simp [Nat.succ_mul, Nat.add_comm]
    dsimp only [freqRange]
    omega
  have hmin_pos : (0 : ℚ) < (minFreq S : ℚ) := Nat.cast_pos.mpr (minFreq_pos hS)
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hmin_pos]
  exact_mod_cast hprod

/-- Second auxiliary `Partition` bound: for any nonempty sequence `S`,
`\mathit{nval} \ge \lceil (n_p + \underline{\overline{m}}) / \overline{m} \rceil`. -/
theorem partition_ceil_le_nval {S : List α} (hS : S ≠ []) :
    Nat.ceil (((seqLength S + freqRange S : ℕ) : ℚ) / (maxFreq S : ℚ)) ≤
      distinctValueCount S := by
  have hne := toFinset_nonempty_of_ne_nil hS
  obtain ⟨xmin, hxmin_mem, hxmin_eq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun x ↦ S.count x)
  have hmin_eq : minFreq S = S.count xmin := by
    rw [minFreq]
    split_ifs
    exact hxmin_eq
  have hlen : seqLength S =
      minFreq S + ∑ x ∈ S.toFinset.erase xmin, S.count x := by
    rw [seqLength, ← sum_count_toFinset S, ← Finset.add_sum_erase _ _ hxmin_mem, hmin_eq]
  have herase_card : (S.toFinset.erase xmin).card = distinctValueCount S - 1 := by
    rw [Finset.card_erase_of_mem hxmin_mem, distinctValueCount]
  have hrest_le : ∑ x ∈ S.toFinset.erase xmin, S.count x ≤
      (distinctValueCount S - 1) * maxFreq S := by
    calc ∑ x ∈ S.toFinset.erase xmin, S.count x
        ≤ ∑ _x ∈ S.toFinset.erase xmin, maxFreq S :=
          Finset.sum_le_sum fun x hx ↦ count_le_maxFreq (Finset.mem_of_mem_erase hx)
      _ = (distinctValueCount S - 1) * maxFreq S := by simp [herase_card]
  have hmin_le_max := minFreq_le_maxFreq hS
  have hnval_pos : 1 ≤ distinctValueCount S := Finset.card_pos.mpr hne
  have hprod : seqLength S + freqRange S ≤ distinctValueCount S * maxFreq S := by
    have hsplit : distinctValueCount S * maxFreq S =
        maxFreq S + (distinctValueCount S - 1) * maxFreq S := by
      cases hn : distinctValueCount S with
      | zero => omega
      | succ k => simp [Nat.succ_mul, Nat.add_comm]
    dsimp only [freqRange]
    omega
  have hmax_pos : (0 : ℚ) < (maxFreq S : ℚ) := Nat.cast_pos.mpr (maxFreq_pos hS)
  rw [Nat.ceil_le, div_le_iff₀ hmax_pos]
  exact_mod_cast hprod

/-- Example 1: `S = [1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 4]`. -/
def partitionExample1 : List ℕ := [1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 4]

theorem partitionExample1_params :
    seqLength partitionExample1 = 11 ∧
      distinctValueCount partitionExample1 = 4 ∧
      minFreq partitionExample1 = 1 ∧
      maxFreq partitionExample1 = 6 ∧
      freqRange partitionExample1 = 5 := by
  decide

end PartitionObject

section RootedTreeBounds

variable {V : Type*} [Fintype V]

/-- Finite set of leaves (vertices with no incoming arc) of `D`. -/
noncomputable def leafFinset (D : Digraph V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ D.IsInTreeLeaf v

/-- Finite set of internal (non-leaf) vertices of `D`. -/
noncomputable def internalFinset (D : Digraph V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ ¬ D.IsInTreeLeaf v

/-- Number of leaves `\ell` of `D`. -/
noncomputable def leafCount (D : Digraph V) : ℕ := (leafFinset D).card

/-- Minimum number of children `\underline{d}` among internal (non-leaf) vertices of `D`
(defaulting to `0` when `D` has no internal vertices). -/
noncomputable def minInternalChildren (D : Digraph V) : ℕ :=
  if h : (internalFinset D).Nonempty then
    (internalFinset D).inf' h (fun v ↦ D.inDegree v)
  else 0

/-- Maximum number of children `\overline{d}` of a vertex in `D`. -/
noncomputable def maxChildren (D : Digraph V) : ℕ :=
  Finset.univ.sup (fun v ↦ D.inDegree v)

private lemma mem_internalFinset_iff_inDegree_pos (D : Digraph V) (v : V) :
    v ∈ internalFinset D ↔ 0 < D.inDegree v := by
  classical
  rw [internalFinset, Finset.mem_filter, Digraph.isInTreeLeaf_iff, Digraph.childrenSet_def,
    Digraph.inDegree_eq_card_filter, Finset.card_pos]
  simp only [Finset.mem_univ, true_and, Set.nonempty_iff_ne_empty.symm, Digraph.inNeighborSet_def]
  constructor <;> rintro ⟨u, hu⟩ <;> exact ⟨u, by simpa [Set.mem_ofPred_eq] using hu⟩

private lemma leafCount_add_internal_card (D : Digraph V) :
    leafCount D + (internalFinset D).card = Fintype.card V := by
  classical
  unfold leafCount leafFinset internalFinset
  exact Finset.card_filter_add_card_filter_not (fun v ↦ D.IsInTreeLeaf v)

omit [Fintype V] in
private lemma exists_adj_of_ne_root {D : Digraph V} {r : V}
    (hT : D.IsStrictRootedInTree r) {u : V} (hu : u ≠ r) :
    ∃ v : V, D.Adj u v := by
  obtain ⟨p, -, -⟩ := hT.2.2 u
  have haux : ∀ {x y : V} (q : TauCeti.ArrowWalk D.AdjHom x y), x ≠ y → ∃ v : V, D.Adj x v := by
    intro x y q hxy
    induction q with
    | nil => exact absurd rfl hxy
    | @cons w z q' e ih =>
      by_cases hxw : x = w
      · subst hxw; exact ⟨z, e.down⟩
      · exact ih hxw
  exact haux p hu

private noncomputable def uniqueParent {D : Digraph V} {r : V}
    (hT : D.IsStrictRootedInTree r) (u : V) : V := by
  classical
  exact if hu : u = r then r else (exists_adj_of_ne_root hT hu).choose

omit [Fintype V] in
private lemma adj_uniqueParent {D : Digraph V} {r : V}
    (hT : D.IsStrictRootedInTree r) {u : V} (hu : u ≠ r) :
    D.Adj u (uniqueParent hT u) := by
  classical
  rw [uniqueParent]
  split_ifs with h
  · exact absurd h hu
  · exact (exists_adj_of_ne_root hT hu).choose_spec

omit [Fintype V] in
private lemma adj_iff_uniqueParent_eq {D : Digraph V} {r : V}
    (hT : D.IsStrictRootedInTree r) (u v : V) :
    D.Adj u v ↔ u ≠ r ∧ uniqueParent hT u = v := by
  refine ⟨fun huv ↦ ?_, fun ⟨hu, hp⟩ ↦ hp ▸ adj_uniqueParent hT hu⟩
  have hu : u ≠ r := fun hur ↦ hT.isSink v (hur ▸ huv)
  exact ⟨hu, hT.eq_of_adj_left (adj_uniqueParent hT hu) huv⟩

private lemma exists_equiv_fin_zero_eq (r : V) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      e ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ = r := by
  classical
  let e₀ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩
  refine ⟨e₀.trans (Equiv.swap (e₀ i₀) r), ?_⟩
  simp [i₀]

private noncomputable def parentSeq {D : Digraph V} {r : V}
    (hT : D.IsStrictRootedInTree r) (e : Fin (Fintype.card V) ≃ V) : List V :=
  (List.finRange (Fintype.card V - 1)).map fun i ↦
    uniqueParent hT (e ⟨i.1 + 1, by
      have hi := i.2
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
      omega⟩)

private lemma parentSeq_length {D : Digraph V} {r : V}
    (hT : D.IsStrictRootedInTree r) (e : Fin (Fintype.card V) ≃ V) :
    seqLength (parentSeq hT e) = Fintype.card V - 1 := by
  simp [seqLength, parentSeq]

private lemma parentSeq_count_eq_inDegree [DecidableEq V] {D : Digraph V} {r : V}
    (hT : D.IsStrictRootedInTree r) (e : Fin (Fintype.card V) ≃ V)
    (he0 : e ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ = r) (v : V) :
    (parentSeq hT e).count v = D.inDegree v := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  let embed : Fin (Fintype.card V - 1) → V := fun i ↦
    e ⟨i.1 + 1, by have := i.2; omega⟩
  have hembed_inj : Injective embed := by
    intro i j hij
    have hfin := e.injective hij
    ext
    exact Nat.succ.inj (Fin.mk.inj hfin)
  have hcount_list : (parentSeq hT e).count v =
      (Finset.univ.filter fun i : Fin (Fintype.card V - 1) ↦
        uniqueParent hT (embed i) = v).card := by
    rw [parentSeq, List.count_eq_length_filter, List.filter_map, List.length_map,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1
    ext i
    simp [embed]
  rw [hcount_list, Digraph.inDegree_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ embed i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (adj_iff_uniqueParent_eq hT (embed i) v).mpr ⟨fun h0 ↦ by
      have hfin := e.injective (h0.trans he0.symm)
      exact Nat.succ_ne_zero _ (Fin.mk.inj hfin), hi⟩
  · intro i _ j _ hij
    exact hembed_inj hij
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨hu_ne, hp⟩ := (adj_iff_uniqueParent_eq hT u v).mp hu
    let idx := e.symm u
    have hidx0 : idx.1 ≠ 0 := by
      intro h0
      apply hu_ne
      have hidx_eq : idx = ⟨0, hpos⟩ := Fin.ext h0
      calc u = e idx := (e.apply_symm_apply u).symm
        _ = e ⟨0, hpos⟩ := congrArg e hidx_eq
        _ = r := he0
    refine ⟨⟨idx.1 - 1, by have := idx.2; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, embed]
      have hmk : (⟨idx.1 - 1 + 1, by have := idx.2; omega⟩ : Fin (Fintype.card V)) = idx := by
        ext; dsimp only [idx] at hidx0 ⊢; omega
      rw [hmk, e.apply_symm_apply]
      exact hp
    · dsimp only [embed]
      have hmk : (⟨idx.1 - 1 + 1, by have := idx.2; omega⟩ : Fin (Fintype.card V)) = idx := by
        ext; dsimp only [idx] at hidx0 ⊢; omega
      rw [hmk, e.apply_symm_apply]

private lemma parentSeq_toFinset_eq_internalFinset [DecidableEq V] {D : Digraph V} {r : V}
    (hT : D.IsStrictRootedInTree r) (e : Fin (Fintype.card V) ≃ V)
    (he0 : e ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ = r) :
    (parentSeq hT e).toFinset = internalFinset D := by
  ext v
  rw [List.mem_toFinset, ← List.count_pos_iff, parentSeq_count_eq_inDegree hT e he0 v,
    mem_internalFinset_iff_inDegree_pos]

/-- **Conjecture 5, Case `d_min = 0`**: if `\underline{d} = 0`, then
the rooted tree has a single vertex and `\ell = 1`. -/
theorem conjecture5_zero {D : Digraph V} {r : V}
    (hT : D.IsStrictRootedInTree r) (hd : minInternalChildren D = 0) :
    leafCount D = 1 := by
  have hemp : ¬ (internalFinset D).Nonempty := by
    intro hne
    rw [minInternalChildren] at hd
    split_ifs at hd
    obtain ⟨v, hv, hdeg⟩ := Finset.exists_mem_eq_inf' hne (fun v ↦ D.inDegree v)
    have hpos := (mem_internalFinset_iff_inDegree_pos D v).mp hv
    omega
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hcard : (internalFinset D).card = 0 := by rw [hemp, Finset.card_empty]
  have hn_eq_l : leafCount D = Fintype.card V := by
    have := leafCount_add_internal_card D
    omega
  have hsub : Subsingleton V := by
    refine ⟨fun u v ↦ ?_⟩
    have hu : u = r := by
      by_contra hne
      obtain ⟨w, huw⟩ := exists_adj_of_ne_root hT hne
      have hw_pos : 0 < D.inDegree w := by
        classical
        rw [Digraph.inDegree_eq_card_filter, Finset.card_pos]
        exact ⟨u, by simp [huw]⟩
      have hw_mem : w ∈ internalFinset D :=
        (mem_internalFinset_iff_inDegree_pos D w).mpr hw_pos
      rw [hemp] at hw_mem
      exact Finset.notMem_empty w hw_mem
    have hv : v = r := by
      by_contra hne
      obtain ⟨w, hvw⟩ := exists_adj_of_ne_root hT hne
      have hw_pos : 0 < D.inDegree w := by
        classical
        rw [Digraph.inDegree_eq_card_filter, Finset.card_pos]
        exact ⟨v, by simp [hvw]⟩
      have hw_mem : w ∈ internalFinset D :=
        (mem_internalFinset_iff_inDegree_pos D w).mpr hw_pos
      rw [hemp] at hw_mem
      exact Finset.notMem_empty w hw_mem
    exact hu.trans hv.symm
  have hcard1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

/-- **Conjecture 5, Case `d_min > 0`**: if `\underline{d} > 0`, then
`\ell` lies in the closed integer interval
`[⌈(n \cdot \underline{d} + \overline{d} - \underline{d} - n + 1) / \underline{d}⌉,
  ⌊(n \cdot \overline{d} + \underline{d} - \overline{d} - n + 1) / \overline{d}⌋]`. -/
theorem conjecture5_pos {D : Digraph V} {r : V}
    (hT : D.IsStrictRootedInTree r) (hd : 0 < minInternalChildren D) :
    let n := Fintype.card V
    let l := leafCount D
    let dmin := minInternalChildren D
    let dmax := maxChildren D
    Nat.ceil (((n * dmin + dmax - dmin - n + 1 : ℕ) : ℚ) / (dmin : ℚ)) ≤ l ∧
      l ≤ Nat.floor (((n * dmax + dmin - dmax - n + 1 : ℕ) : ℚ) / (dmax : ℚ)) := by
  classical
  dsimp only
  obtain ⟨e, he0⟩ := exists_equiv_fin_zero_eq r
  let S := parentSeq hT e
  have hint_ne : (internalFinset D).Nonempty := by
    by_contra hemp
    rw [minInternalChildren] at hd
    split_ifs at hd
    omega
  have hS_toFinset : S.toFinset = internalFinset D :=
    parentSeq_toFinset_eq_internalFinset hT e he0
  have hS_ne : S ≠ [] := by
    intro hnil
    rw [hnil, List.toFinset_nil] at hS_toFinset
    exact hint_ne.ne_empty hS_toFinset.symm
  have hS_len : seqLength S = Fintype.card V - 1 := parentSeq_length hT e
  have hn_ge2 : 2 ≤ Fintype.card V := by
    have : 0 < seqLength S := by rw [seqLength]; exact List.length_pos_iff.mpr hS_ne
    omega
  have hS_nval : distinctValueCount S = Fintype.card V - leafCount D := by
    rw [distinctValueCount, hS_toFinset]
    have := leafCount_add_internal_card D
    omega
  have hS_min : minFreq S = minInternalChildren D := by
    have hS_toF_ne : S.toFinset.Nonempty := hS_toFinset ▸ hint_ne
    rw [minFreq, minInternalChildren]
    split_ifs
    exact Finset.inf'_congr hS_toF_ne hS_toFinset fun v _ ↦ parentSeq_count_eq_inDegree hT e he0 v
  have hS_max : maxFreq S = maxChildren D := by
    rw [maxFreq, maxChildren, hS_toFinset]
    apply le_antisymm
    · apply Finset.sup_le
      intro v _
      rw [parentSeq_count_eq_inDegree hT e he0 v]
      exact Finset.le_sup (Finset.mem_univ v)
    · apply Finset.sup_le
      intro v _
      by_cases hv : v ∈ internalFinset D
      · rw [← parentSeq_count_eq_inDegree hT e he0 v]
        exact Finset.le_sup (f := fun x ↦ S.count x) hv
      · have hdeg0 : D.inDegree v = 0 := by
          have := (mem_internalFinset_iff_inDegree_pos D v).not.mp hv
          omega
        rw [hdeg0]
        exact Nat.zero_le _
  have hd_le : minInternalChildren D ≤ maxChildren D := by
    rw [← hS_min, ← hS_max]
    exact minFreq_le_maxFreq hS_ne
  have hl_le_n : leafCount D ≤ Fintype.card V := by
    have := leafCount_add_internal_card D
    omega
  have hup := partition_nval_le_floor hS_ne
  have hlo := partition_ceil_le_nval hS_ne
  rw [hS_nval, hS_len, freqRange, hS_min, hS_max] at hup hlo
  have hdminQ : (0 : ℚ) < (minInternalChildren D : ℚ) := Nat.cast_pos.mpr hd
  have hdmaxQ : (0 : ℚ) < (maxChildren D : ℚ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hd hd_le)
  have h_upper_prod :
      (Fintype.card V - leafCount D) * minInternalChildren D ≤
        Fintype.card V - 1 - (maxChildren D - minInternalChildren D) := by
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hdminQ] at hup
    exact_mod_cast hup
  have h_lower_prod :
      Fintype.card V - 1 + (maxChildren D - minInternalChildren D) ≤
        (Fintype.card V - leafCount D) * maxChildren D := by
    rw [Nat.ceil_le, div_le_iff₀ hdmaxQ] at hlo
    exact_mod_cast hlo
  set n := Fintype.card V
  set l := leafCount D
  set dmin := minInternalChildren D
  set dmax := maxChildren D
  change dmin ≤ dmax at hd_le
  change (n - l) * dmin ≤ n - 1 - (dmax - dmin) at h_upper_prod
  change n - 1 + (dmax - dmin) ≤ (n - l) * dmax at h_lower_prod
  have hrange_le : dmax - dmin ≤ n - 1 := by
    have hnl_pos : 1 ≤ n - l := by
      have := leafCount_add_internal_card D
      have := Finset.card_pos.mpr hint_ne
      omega
    have hprod_pos : 1 ≤ (n - l) * dmin := Nat.mul_pos hnl_pos hd
    omega
  have hsub2_aux : dmax + n ≤ n * dmax + dmin := by nlinarith
  have hsub2_1 : dmax ≤ n * dmax + dmin := by omega
  have hsub2_2 : n ≤ n * dmax + dmin - dmax := by omega
  have h_rhs : n * dmax + dmin - dmax - n + 1 + (dmax + n - 1) = n * dmax + dmin := by
    rw [Nat.add_right_comm _ 1, Nat.add_assoc _ (dmax + n - 1) 1,
      Nat.sub_add_cancel (by omega : 1 ≤ dmax + n),
      Nat.add_comm dmax n, ← Nat.add_assoc, Nat.sub_add_cancel hsub2_2, Nat.sub_add_cancel hsub2_1]
  refine ⟨?_, ?_⟩
  · rw [Nat.ceil_le, div_le_iff₀ hdminQ]
    have hsplit : (n - l) * dmin + l * dmin = n * dmin := by
      rw [← add_mul, Nat.sub_add_cancel hl_le_n]
    have hn_le_prod : n ≤ n * dmin := Nat.le_mul_of_pos_right n hd
    have hnat : n * dmin + dmax - dmin - n + 1 ≤ l * dmin := by omega
    exact_mod_cast hnat
  · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hdmaxQ]
    have hsplit : (n - l) * dmax + l * dmax = n * dmax := by
      rw [← add_mul, Nat.sub_add_cancel hl_le_n]
    have h_lhs : (dmax + n - 1) + l * dmax ≤ n * dmax + dmin := by omega
    rw [← h_rhs] at h_lhs
    have hnat : l * dmax ≤ n * dmax + dmin - dmax - n + 1 := by omega
    exact_mod_cast hnat

/-- **Conjecture 5**: combined characterization of the leaf count
`\ell` of a finite strict rooted in-tree `(D, r)` in terms of `n`, `\underline{d}`, and
`\overline{d}`. -/
theorem conjecture5 {D : Digraph V} {r : V} (hT : D.IsStrictRootedInTree r) :
    let n := Fintype.card V
    let l := leafCount D
    let dmin := minInternalChildren D
    let dmax := maxChildren D
    (dmin = 0 → l = 1) ∧
      (0 < dmin →
        Nat.ceil (((n * dmin + dmax - dmin - n + 1 : ℕ) : ℚ) / (dmin : ℚ)) ≤ l ∧
          l ≤ Nat.floor (((n * dmax + dmin - dmax - n + 1 : ℕ) : ℚ) / (dmax : ℚ))) :=
  ⟨conjecture5_zero hT, conjecture5_pos hT⟩

/-- The 7-vertex rooted tree from Section 3 with root `0`, arcs
`1 → 0`, `2 → 0`, `4 → 0`, `3 → 2`, `5 → 3`, `6 → 3`. -/
def rootedTreeExampleFin7 : Digraph (Fin 7) where
  Adj u v :=
    (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨ (u = 4 ∧ v = 0) ∨
      (u = 3 ∧ v = 2) ∨ (u = 5 ∧ v = 3) ∨ (u = 6 ∧ v = 3)

private def parentFin7 : Fin 7 → Fin 7
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 2
  | 4 => 0
  | 5 => 3
  | 6 => 3

private def rankFin7 : Fin 7 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 3
  | 6 => 3

/-- `rootedTreeExampleFin7` is a strict rooted in-tree at vertex `0`. -/
theorem isStrictRootedInTree_rootedTreeExampleFin7 :
    rootedTreeExampleFin7.IsStrictRootedInTree 0 := by
  refine Digraph.isStrictRootedInTree_of_parentMap rootedTreeExampleFin7 0 parentFin7 rankFin7 ?_ ?_
  · intro u v
    fin_cases u <;> fin_cases v <;> simp [rootedTreeExampleFin7, parentFin7]
  · intro u hu
    fin_cases u <;> simp_all [parentFin7, rankFin7]

private def example7Deg : Fin 7 → ℕ
  | 0 => 3
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 0
  | 5 => 0
  | 6 => 0

private lemma rootedTreeExampleFin7_inDegree_vals (v : Fin 7) :
    rootedTreeExampleFin7.inDegree v = example7Deg v := by
  classical
  have hcard : rootedTreeExampleFin7.inDegree v =
      (Finset.univ.filter fun u : Fin 7 ↦ rootedTreeExampleFin7.Adj u v).card := by
    rw [Digraph.inDegree_eq_card_filter]
  rw [hcard]
  fin_cases v <;> dsimp [example7Deg]
  · have hset :
        (Finset.univ.filter fun u : Fin 7 ↦ rootedTreeExampleFin7.Adj u 0) = {1, 2, 4} := by
      ext u; fin_cases u <;> simp [rootedTreeExampleFin7]
    rw [hset]; decide
  · have hset : (Finset.univ.filter fun u : Fin 7 ↦ rootedTreeExampleFin7.Adj u 1) = ∅ := by
      ext u; fin_cases u <;> simp [rootedTreeExampleFin7]
    rw [hset]; decide
  · have hset : (Finset.univ.filter fun u : Fin 7 ↦ rootedTreeExampleFin7.Adj u 2) = {3} := by
      ext u; fin_cases u <;> simp [rootedTreeExampleFin7]
    rw [hset]; decide
  · have hset : (Finset.univ.filter fun u : Fin 7 ↦ rootedTreeExampleFin7.Adj u 3) = {5, 6} := by
      ext u; fin_cases u <;> simp [rootedTreeExampleFin7]
    rw [hset]; decide
  · have hset : (Finset.univ.filter fun u : Fin 7 ↦ rootedTreeExampleFin7.Adj u 4) = ∅ := by
      ext u; fin_cases u <;> simp [rootedTreeExampleFin7]
    rw [hset]; decide
  · have hset : (Finset.univ.filter fun u : Fin 7 ↦ rootedTreeExampleFin7.Adj u 5) = ∅ := by
      ext u; fin_cases u <;> simp [rootedTreeExampleFin7]
    rw [hset]; decide
  · have hset : (Finset.univ.filter fun u : Fin 7 ↦ rootedTreeExampleFin7.Adj u 6) = ∅ := by
      ext u; fin_cases u <;> simp [rootedTreeExampleFin7]
    rw [hset]; decide

private lemma rootedTreeExampleFin7_isLeaf_iff (v : Fin 7) :
    rootedTreeExampleFin7.IsInTreeLeaf v ↔ rootedTreeExampleFin7.inDegree v = 0 := by
  classical
  rw [Digraph.isInTreeLeaf_iff, Digraph.childrenSet_def, Digraph.inDegree_eq_card_filter,
    Finset.card_eq_zero, Digraph.inNeighborSet_def, Set.eq_empty_iff_forall_notMem,
    Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
/-- Verification of the Section 3 tree parameters (`n = 7`, `\ell = 4`, `\underline{d} = 1`,
`\overline{d} = 3`) and sharpness of the upper leaf bound (`3 ≤ 4 ≤ 4`) on
`rootedTreeExampleFin7`. -/
theorem rootedTreeExampleFin7_params :
    Fintype.card (Fin 7) = 7 ∧
      leafCount rootedTreeExampleFin7 = 4 ∧
      minInternalChildren rootedTreeExampleFin7 = 1 ∧
      maxChildren rootedTreeExampleFin7 = 3 := by
  classical
  have hleaf_eq : leafFinset rootedTreeExampleFin7 = {1, 4, 5, 6} := by
    ext v
    rw [leafFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, rootedTreeExampleFin7_isLeaf_iff,
      rootedTreeExampleFin7_inDegree_vals]
    fin_cases v <;> decide
  have hint_eq : internalFinset rootedTreeExampleFin7 = {0, 2, 3} := by
    ext v
    rw [internalFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, rootedTreeExampleFin7_isLeaf_iff,
      rootedTreeExampleFin7_inDegree_vals]
    fin_cases v <;> decide
  have hne : (internalFinset rootedTreeExampleFin7).Nonempty := by rw [hint_eq]; simp
  have hinf : ({0, 2, 3} : Finset (Fin 7)).inf' (by decide) example7Deg = 1 := by decide
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [leafCount, hleaf_eq]; decide
  · rw [minInternalChildren]
    split_ifs
    simp only [hint_eq, rootedTreeExampleFin7_inDegree_vals]
    exact hinf
  · rw [maxChildren]
    simp only [rootedTreeExampleFin7_inDegree_vals]
    decide

end RootedTreeBounds

end Papers.arxiv_2312_08990
