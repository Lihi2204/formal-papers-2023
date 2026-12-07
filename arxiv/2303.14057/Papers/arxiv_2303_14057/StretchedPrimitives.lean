module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Engbers, David Galvin, and Cliff Smyth (Clifford Smyth),
"Reciprocals of thinned exponential series", arXiv:2303.14057v2 (4-arxiv-submission-2.tex,
2023-03-24), https://arxiv.org/abs/2303.14057v2. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_14057.InvolutionR2

/-!
# `(b, r)`-Stretched Multi-Element Split and Multi-Block Merge Primitives

Formalization of the `b`-element block split/merge (`splitFinsetInit`, `splitFinsetTop`,
`splitLastBlock`) and `(r - 1)`-iterated split/merge (`splitLastR`, `dropLastR`,
`replacePrefixR`, `mergeLastR`) primitives on ordered set partitions, together with their mutual
inversion, `sortedUnderlying` invariance, and `(1, 2)` specializations, following Section 4.1
and Section 4.2 of Engbers, Galvin, and Smyth, *"Reciprocals of thinned exponential series"*
([arXiv:2303.14057v2](https://arxiv.org/abs/2303.14057v2), `4-arxiv-submission-2.tex`), proved
under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2303_14057
open Combinatorics

/-! ### Multi-Element Block Split and Multi-Block Merge Primitives -/

section SplitMergePrimitives

/-- Iteratively split the last `b` elements of a list `m` times. -/
def splitListChunks (b : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, l => [l]
  | m + 1, l => splitListChunks b m (l.take (l.length - b)) ++ [l.drop (l.length - b)]
/-- Base case of `splitListChunks`. -/
@[simp] theorem splitListChunks_zero (b : ℕ) (l : List ℕ) :
    splitListChunks b 0 l = [l] := by rw [splitListChunks]
/-- Recursive step of `splitListChunks`. -/
@[simp] theorem splitListChunks_succ (b m : ℕ) (l : List ℕ) :
    splitListChunks b (m + 1) l =
      splitListChunks b m (l.take (l.length - b)) ++ [l.drop (l.length - b)] := by
  rw [splitListChunks]
/-- Flattening `splitListChunks b m l` recovers `l`. -/
theorem flatten_splitListChunks (b : ℕ) :
    ∀ (m : ℕ) (l : List ℕ), (splitListChunks b m l).flatten = l
  | 0, l => by simp [splitListChunks]
  | m + 1, l => by
    rw [splitListChunks, List.flatten_append, flatten_splitListChunks, List.flatten_singleton,
      List.take_append_drop]
private lemma length_splitListChunks (b : ℕ) :
    ∀ (m : ℕ) (l : List ℕ), (splitListChunks b m l).length = m + 1
  | 0, _ => rfl
  | m + 1, _ => by simp [splitListChunks, length_splitListChunks b m]
private lemma head_splitListChunks (b : ℕ) :
    ∀ (m : ℕ) (l : List ℕ) (_ : m * b ≤ l.length),
      (splitListChunks b m l)[0]'(by rw [length_splitListChunks]; omega) =
        l.take (l.length - m * b)
  | 0, l, _ => by simp [splitListChunks]
  | m + 1, l, h => by
    have hmul : (m + 1) * b = m * b + b := Nat.succ_mul m b
    have hle_b : b ≤ l.length := le_trans (by nlinarith) h
    have hm : m * b ≤ (l.take (l.length - b)).length := by
      rw [List.length_take]; simp only [Nat.min_eq_left (Nat.sub_le l.length b)]; omega
    simp only [splitListChunks]
    rw [List.getElem_append_left (by rw [length_splitListChunks]; omega),
      head_splitListChunks b m _ hm, List.take_take]
    congr 1; rw [List.length_take]; simp only [Nat.min_eq_left (Nat.sub_le l.length b)]; omega
private lemma tail_append_of_ne_nil {α : Type*} {l₁ l₂ : List α} (h : l₁ ≠ []) :
    (l₁ ++ l₂).tail = l₁.tail ++ l₂ := by cases l₁ <;> [contradiction; rfl]
private lemma length_mem_tail_splitListChunks {b : ℕ} :
    ∀ (m : ℕ) (l : List ℕ), m * b < l.length → ∀ c ∈ (splitListChunks b m l).tail, c.length = b
  | 0, _, _, _, hc => by simp [splitListChunks] at hc
  | m + 1, l, hlt, c, hc => by
    have hmul : (m + 1) * b = m * b + b := Nat.succ_mul m b
    have hle_b : b ≤ l.length := le_trans (by nlinarith) hlt.le
    have hne : splitListChunks b m (l.take (l.length - b)) ≠ [] := by
      rw [← List.length_pos_iff, length_splitListChunks]; omega
    rw [splitListChunks, tail_append_of_ne_nil hne, List.mem_append, List.mem_singleton] at hc
    exact hc.elim (length_mem_tail_splitListChunks m _
      (by rw [List.length_take]; simp only [Nat.min_eq_left (Nat.sub_le l.length b)]; omega) c)
      fun h ↦ by rw [h, List.length_drop]; omega
private lemma ne_nil_of_mem_splitListChunks {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (l : List ℕ)
    (hlt : m * b < l.length) : ∀ c ∈ splitListChunks b m l, c ≠ [] := by
  have hlen : 0 < (splitListChunks b m l).length := by rw [length_splitListChunks]; omega
  intro c hc
  rw [← List.cons_head_tail (List.ne_nil_of_length_pos hlen), List.head_eq_getElem_zero,
    List.mem_cons] at hc
  rcases hc with rfl | hc
  · rw [head_splitListChunks b m l hlt.le, ← List.length_pos_iff, List.length_take]; omega
  · have hcb := length_mem_tail_splitListChunks m l hlt c hc; rw [← List.length_pos_iff]; omega
private lemma pairwise_lt_sort (L : Finset ℕ) : (L.sort (· ≤ ·)).Pairwise (· < ·) :=
  (Finset.pairwise_sort L (· ≤ ·)).imp₂ (fun _ _ ↦ lt_of_le_of_ne) (Finset.sort_nodup L (· ≤ ·))
private lemma foldr_union_toFinset_eq_flatten :
    ∀ cs : List (List ℕ), (cs.map List.toFinset).foldr (· ∪ ·) (∅ : Finset ℕ) = cs.flatten.toFinset
  | [] => by simp
  | _ :: cs => by simp [foldr_union_toFinset_eq_flatten cs]
/-- Blocks ordered by `BlockLt` are disjoint. -/
theorem disjoint_of_blockLt {C D : Finset ℕ} (h : BlockLt C D) : Disjoint C D :=
  Finset.disjoint_left.mpr fun x hxC hxD ↦ (blockLt_iff.mp h x hxC x hxD).false
private lemma chunks_sort_props {L : Finset ℕ} {chunks : List (List ℕ)}
    (hflat : chunks.flatten = L.sort (· ≤ ·)) (hne : ∀ c ∈ chunks, c ≠ []) :
    (∀ C ∈ chunks.map List.toFinset, C.Nonempty) ∧
      (∀ c ∈ chunks, c.toFinset.card = c.length ∧ c.toFinset.sort (· ≤ ·) = c) ∧
      (chunks.map List.toFinset).Pairwise BlockLt ∧
      (chunks.map List.toFinset).foldr (· ∪ ·) (∅ : Finset ℕ) = L ∧
      ((chunks.map List.toFinset).flatMap fun C ↦ C.sort (· ≤ ·)) = L.sort (· ≤ ·) := by
  have hnodup_flat : chunks.flatten.Nodup := hflat ▸ Finset.sort_nodup L (· ≤ ·)
  have hlt_flat : chunks.flatten.Pairwise (· < ·) := hflat ▸ pairwise_lt_sort L
  have hle_flat : chunks.flatten.Pairwise (· ≤ ·) := hflat ▸ Finset.pairwise_sort L (· ≤ ·)
  have hc_props : ∀ c ∈ chunks, c.toFinset.card = c.length ∧ c.toFinset.sort (· ≤ ·) = c :=
    fun c hc ↦
      have hcn := (List.nodup_flatten.mp hnodup_flat).1 c hc
      ⟨List.toFinset_card_of_nodup hcn,
        (List.toFinset_sort (· ≤ ·) hcn).mpr ((List.pairwise_flatten.mp hle_flat).1 c hc)⟩
  refine ⟨fun C hC ↦ ?_, hc_props, ?_, ?_, ?_⟩
  · rcases List.mem_map.mp hC with ⟨c, hc, rfl⟩
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c (hne c hc); exact ⟨x, List.mem_toFinset.mpr hx⟩
  · rw [List.pairwise_map]; exact ((List.pairwise_flatten.mp hlt_flat).2).imp fun h ↦
      blockLt_iff.mpr fun x hx y hy ↦ h x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
  · rw [foldr_union_toFinset_eq_flatten, hflat, Finset.sort_toFinset]
  · rw [List.flatMap_map, ← hflat, List.flatten_eq_flatMap]
    exact List.flatMap_congr fun c hc ↦ (hc_props c hc).2
private lemma pairwise_blockLt_of_isChain :
    ∀ {M : List (Finset ℕ)}, (∀ C ∈ M, C.Nonempty) → M.IsChain BlockLt → M.Pairwise BlockLt
  | [], _, _ => .nil
  | [_], _, _ => List.pairwise_singleton _ _
  | C :: D :: rest, hne, hch => by
    rcases List.isChain_cons_cons.mp hch with ⟨hCD, hrest⟩
    have hpw := pairwise_blockLt_of_isChain (fun E hE ↦ hne E (List.mem_cons_of_mem C hE)) hrest
    refine List.pairwise_cons.mpr ⟨fun E hE ↦ (List.mem_cons.mp hE).elim (· ▸ hCD) fun hE' ↦ ?_,
      hpw⟩
    obtain ⟨d, hd⟩ := hne D (List.mem_cons_of_mem C List.mem_cons_self)
    exact blockLt_iff.mpr fun x hx z hz ↦ (blockLt_iff.mp hCD x hx d hd).trans
      (blockLt_iff.mp ((List.pairwise_cons.mp hpw).1 E hE') d hd z hz)
/-- Membership in the `foldr` union of a list of finsets. -/
theorem mem_foldr_union_list_iff {L : List (Finset ℕ)} {x : ℕ} :
    x ∈ L.foldr (· ∪ ·) (∅ : Finset ℕ) ↔ ∃ B ∈ L, x ∈ B := by
  induction L <;> simp [*]
private lemma pairwise_le_flatMap_sort :
    ∀ {M : List (Finset ℕ)}, M.Pairwise BlockLt →
      (M.flatMap fun C ↦ C.sort (· ≤ ·)).Pairwise (· ≤ ·)
  | [], _ => .nil
  | C :: cs, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨hC, hcs⟩
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨Finset.pairwise_sort C (· ≤ ·), pairwise_le_flatMap_sort hcs, fun x hx y hy ↦ ?_⟩
    rcases List.mem_flatMap.mp hy with ⟨D, hD, hyD⟩
    exact (blockLt_iff.mp (hC D hD) x ((Finset.mem_sort _).mp hx) y
      ((Finset.mem_sort _).mp hyD)).le
private lemma sort_foldr_union_of_pairwise_blockLt {M : List (Finset ℕ)}
    (hpw : M.Pairwise BlockLt) :
    (M.foldr (· ∪ ·) (∅ : Finset ℕ)).sort (· ≤ ·) = M.flatMap fun C ↦ C.sort (· ≤ ·) := by
  let flat := M.flatMap fun C ↦ C.sort (· ≤ ·)
  have hnodup : flat.Nodup := List.nodup_flatMap.mpr ⟨fun C _ ↦ Finset.sort_nodup C (· ≤ ·),
    hpw.imp fun h x hx₁ hx₂ ↦
      (blockLt_iff.mp h x ((Finset.mem_sort _).mp hx₁) x ((Finset.mem_sort _).mp hx₂)).false⟩
  have htoFin : flat.toFinset = M.foldr (· ∪ ·) (∅ : Finset ℕ) := by
    ext x; simp [flat, mem_foldr_union_list_iff]
  have hsort := (List.toFinset_sort (· ≤ ·) hnodup).mpr (pairwise_le_flatMap_sort hpw)
  rwa [htoFin] at hsort
private lemma card_foldr_union_of_pairwise_blockLt {M : List (Finset ℕ)}
    (hpw : M.Pairwise BlockLt) :
    (M.foldr (· ∪ ·) (∅ : Finset ℕ)).card = (M.map Finset.card).sum := by
  rw [← Finset.length_sort (r := (· ≤ ·)), sort_foldr_union_of_pairwise_blockLt hpw,
    List.length_flatMap]; simp
private lemma map_toFinset_splitListChunks_flatMap {b : ℕ} (D : Finset ℕ) :
    ∀ rest : List (Finset ℕ), (∀ M ∈ rest, M.card = b) →
      (splitListChunks b rest.length
        ((D :: rest).flatMap fun C ↦ C.sort (· ≤ ·))).map List.toFinset = D :: rest
  | rest, hcard => by
    rcases eq_or_ne rest [] with rfl | hne
    · simp
    · have _ : rest.dropLast.length < rest.length := by
        rw [List.length_dropLast]; exact Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos
      have hih := map_toFinset_splitListChunks_flatMap D rest.dropLast
        fun M hM ↦ hcard M (List.dropLast_subset _ hM)
      have hlast_len : ((rest.getLast hne).sort (· ≤ ·)).length = b := by
        rw [Finset.length_sort, hcard _ (List.getLast_mem hne)]
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      conv_rhs => rw [← List.dropLast_append_getLast hne]
      have hflat_eq : ((D :: (rest.dropLast ++ [rest.getLast hne])).flatMap fun C ↦ C.sort (· ≤ ·))
          = ((D :: rest.dropLast).flatMap fun C ↦ C.sort (· ≤ ·)) ++
            (rest.getLast hne).sort (· ≤ ·) := by
        change D.sort (· ≤ ·) ++ ((rest.dropLast ++ [rest.getLast hne]).flatMap _) = _
        rw [List.flatMap_append]; simp [List.append_assoc]
      rw [show (rest.dropLast ++ [rest.getLast hne]).length = rest.dropLast.length + 1 by simp,
        hflat_eq, splitListChunks, List.map_append, List.map_singleton, List.length_append,
        hlast_len, Nat.add_sub_cancel, List.take_left, List.drop_left, hih, Finset.sort_toFinset]
      rfl
termination_by rest => rest.length
private lemma foldr_union_append_eq (l₁ l₂ : List (Finset ℕ)) :
    (l₁ ++ l₂).foldr (· ∪ ·) (∅ : Finset ℕ) =
      l₁.foldr (· ∪ ·) (∅ : Finset ℕ) ∪ l₂.foldr (· ∪ ·) (∅ : Finset ℕ) := by
  induction l₁ <;> simp [*, Finset.union_assoc]
private def replaceLastWithChunks {s : Finset ℕ} (P : OrderedSetPartition s) (hne : P.blocks ≠ [])
    (chunks : List (List ℕ)) (hflat : chunks.flatten = (P.blocks.getLast hne).sort (· ≤ ·))
    (hcne : ∀ c ∈ chunks, c ≠ []) : OrderedSetPartition s :=
  have hp := chunks_sort_props hflat hcne
  have hsplit : P.blocks.dropLast ++ [P.blocks.getLast hne] = P.blocks :=
    List.dropLast_append_getLast hne
  have hpwP := List.pairwise_append.mp (hsplit ▸ P.pairwise_disjoint)
  { blocks := P.blocks.dropLast ++ chunks.map List.toFinset
    nonempty_mem := fun C hC ↦
      (List.mem_append.mp hC).elim (fun h ↦ P.nonempty_mem C (List.dropLast_subset _ h)) (hp.1 C)
    pairwise_disjoint := List.pairwise_append.mpr ⟨hpwP.1, hp.2.2.1.imp disjoint_of_blockLt,
      fun C hC D hD ↦ Disjoint.mono_right (fun x hx ↦ by
        rcases List.mem_map.mp hD with ⟨c, hc, rfl⟩
        rw [← hp.2.2.2.1, foldr_union_toFinset_eq_flatten]
        exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨c, hc, List.mem_toFinset.mp hx⟩))
        (hpwP.2.2 C hC _ (List.mem_singleton_self _))⟩
    foldr_union_eq := by
      have hP := P.foldr_union_eq; rw [← hsplit, foldr_union_append_eq] at hP
      rw [foldr_union_append_eq, hp.2.2.2.1]; simpa using hP }

/-- The initial `(L.card - b)` smallest elements of `L : Finset ℕ`. -/
def splitFinsetInit (b : ℕ) (L : Finset ℕ) : Finset ℕ :=
  ((L.sort (· ≤ ·)).take (L.card - b)).toFinset
/-- Definitional unfolding of `splitFinsetInit`. -/
theorem splitFinsetInit_def (b : ℕ) (L : Finset ℕ) :
    splitFinsetInit b L = ((L.sort (· ≤ ·)).take (L.card - b)).toFinset := by rfl
/-- The largest `b` elements of `L : Finset ℕ`. -/
def splitFinsetTop (b : ℕ) (L : Finset ℕ) : Finset ℕ :=
  ((L.sort (· ≤ ·)).drop (L.card - b)).toFinset
/-- Definitional unfolding of `splitFinsetTop`. -/
theorem splitFinsetTop_def (b : ℕ) (L : Finset ℕ) :
    splitFinsetTop b L = ((L.sort (· ≤ ·)).drop (L.card - b)).toFinset := by rfl
private lemma splitListChunks_one_sort (b : ℕ) (L : Finset ℕ) :
    (splitListChunks b 1 (L.sort (· ≤ ·))).map List.toFinset =
      [splitFinsetInit b L, splitFinsetTop b L] := by
  simp [splitListChunks, splitFinsetInit_def, splitFinsetTop_def]
/-- Cardinality of `splitFinsetInit b L` when `b ≤ L.card`. -/
@[simp, grind =] theorem card_splitFinsetInit {b : ℕ} {L : Finset ℕ} (hle : b ≤ L.card) :
    (splitFinsetInit b L).card = L.card - b := by
  rw [splitFinsetInit_def, List.toFinset_card_of_nodup
    ((Finset.sort_nodup L (· ≤ ·)).sublist (List.take_sublist _ _)), List.length_take,
    Finset.length_sort]; omega
/-- Cardinality of `splitFinsetTop b L` when `b ≤ L.card`. -/
@[simp, grind =] theorem card_splitFinsetTop {b : ℕ} {L : Finset ℕ} (hle : b ≤ L.card) :
    (splitFinsetTop b L).card = b := by
  rw [splitFinsetTop_def, List.toFinset_card_of_nodup
    ((Finset.sort_nodup L (· ≤ ·)).sublist (List.drop_sublist _ _)), List.length_drop,
    Finset.length_sort]; omega
/-- `splitFinsetInit b L` is strictly less than `splitFinsetTop b L` elementwise. -/
theorem blockLt_splitFinsetInit_splitFinsetTop (b : ℕ) (L : Finset ℕ) :
    BlockLt (splitFinsetInit b L) (splitFinsetTop b L) := by
  have hpw := pairwise_lt_sort L
  rw [← List.take_append_drop (L.card - b) (L.sort (· ≤ ·)), List.pairwise_append] at hpw
  rw [blockLt_iff, splitFinsetInit_def, splitFinsetTop_def]
  exact fun x hx y hy ↦ hpw.2.2 x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
/-- `splitFinsetInit b L` and `splitFinsetTop b L` are disjoint. -/
theorem disjoint_splitFinsetInit_splitFinsetTop (b : ℕ) (L : Finset ℕ) :
    Disjoint (splitFinsetInit b L) (splitFinsetTop b L) :=
  disjoint_of_blockLt (blockLt_splitFinsetInit_splitFinsetTop b L)
/-- `splitFinsetInit b L` and `splitFinsetTop b L` partition `L`. -/
@[simp] theorem splitFinsetInit_union_splitFinsetTop (b : ℕ) (L : Finset ℕ) :
    splitFinsetInit b L ∪ splitFinsetTop b L = L := by
  rw [splitFinsetInit_def, splitFinsetTop_def, ← List.toFinset_append, List.take_append_drop,
    Finset.sort_toFinset]
/-- Concatenating the sorted lists of `splitFinsetInit b L` and `splitFinsetTop b L` gives `L`. -/
theorem sort_splitFinsetInit_append_sort_splitFinsetTop (b : ℕ) (L : Finset ℕ) :
    (splitFinsetInit b L).sort (· ≤ ·) ++ (splitFinsetTop b L).sort (· ≤ ·) = L.sort (· ≤ ·) := by
  have hsn := Finset.sort_nodup L (· ≤ ·); have hsp := Finset.pairwise_sort L (· ≤ ·)
  rw [splitFinsetInit_def, splitFinsetTop_def,
    (List.toFinset_sort (· ≤ ·) (hsn.sublist (List.take_sublist _ _))).mpr
      (hsp.sublist (List.take_sublist _ _)),
    (List.toFinset_sort (· ≤ ·) (hsn.sublist (List.drop_sublist _ _))).mpr
      (hsp.sublist (List.drop_sublist _ _)), List.take_append_drop]
/-- Split off the largest `b` elements of the final block `P.blocks.getLast hne`. -/
def splitLastBlock (b : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ b) (hne : P.blocks ≠ []) (hcard : b < (P.blocks.getLast hne).card) :
    OrderedSetPartition s :=
  replaceLastWithChunks P hne (splitListChunks b 1 ((P.blocks.getLast hne).sort (· ≤ ·)))
    (flatten_splitListChunks b 1 _)
    (ne_nil_of_mem_splitListChunks hb 1 _ (by rw [Finset.length_sort]; omega))
/-- Explicit block list of `splitLastBlock b P hb hne hcard`. -/
theorem blocks_splitLastBlock (b : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ b) (hne : P.blocks ≠ []) (hcard : b < (P.blocks.getLast hne).card) :
    (splitLastBlock b P hb hne hcard).blocks = P.blocks.dropLast ++
      [splitFinsetInit b (P.blocks.getLast hne), splitFinsetTop b (P.blocks.getLast hne)] := by
  change P.blocks.dropLast ++ (splitListChunks b 1 _).map List.toFinset = _
  rw [splitListChunks_one_sort]
/-- Split-list-chunks form of `blocks_splitLastBlock`. -/
theorem blocks_splitLastBlock_eq_splitListChunks (b : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ b) (hne : P.blocks ≠ []) (hcard : b < (P.blocks.getLast hne).card) :
    (splitLastBlock b P hb hne hcard).blocks = P.blocks.dropLast ++
      (splitListChunks b 1 ((P.blocks.getLast hne).sort (· ≤ ·))).map List.toFinset := by
  rw [blocks_splitLastBlock, splitListChunks_one_sort]
/-- Block count of `splitLastBlock b P`. -/
@[simp, grind =] theorem length_blocks_splitLastBlock (b : ℕ) {s : Finset ℕ}
    (P : OrderedSetPartition s) (hb : 1 ≤ b) (hne : P.blocks ≠ [])
    (hcard : b < (P.blocks.getLast hne).card) :
    (splitLastBlock b P hb hne hcard).blocks.length = P.blocks.length + 1 := by
  have := List.length_pos_iff.mpr hne
  rw [blocks_splitLastBlock, List.length_append, List.length_dropLast]; simp; omega
/-- `splitLastBlock` produces an ordered set partition with at least `2` blocks. -/
theorem two_le_length_blocks_splitLastBlock (b : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ b) (hne : P.blocks ≠ []) (hcard : b < (P.blocks.getLast hne).card) :
    2 ≤ (splitLastBlock b P hb hne hcard).blocks.length := by
  have := List.length_pos_iff.mpr hne; rw [length_blocks_splitLastBlock]; omega
/-- `splitLastBlock` preserves the sorted underlying word. -/
@[simp, grind =] theorem sortedUnderlying_splitLastBlock (b : ℕ) {s : Finset ℕ}
    (P : OrderedSetPartition s) (hb : 1 ≤ b) (hne : P.blocks ≠ [])
    (hcard : b < (P.blocks.getLast hne).card) :
    (splitLastBlock b P hb hne hcard).sortedUnderlying = P.sortedUnderlying := by
  rw [OrderedSetPartition.sortedUnderlying_def, OrderedSetPartition.sortedUnderlying_def,
    blocks_splitLastBlock, List.flatMap_append]
  conv_rhs => rw [← List.dropLast_append_getLast hne, List.flatMap_append]
  congr 1; simp [sort_splitFinsetInit_append_sort_splitFinsetTop]
/-- At `b = 1`, `splitLastBlock` agrees with `OrderedSetPartition.splitLast`. -/
theorem splitLastBlock_one_eq_splitLast {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ 1) (hne : P.blocks ≠ []) (hcard : 1 < (P.blocks.getLast hne).card) :
    splitLastBlock 1 P hb hne hcard = P.splitLast hne hcard := by
  ext1; rw [blocks_splitLastBlock, P.blocks_splitLast hne hcard]
  set L := P.blocks.getLast hne; have hL : L.Nonempty := P.nonempty_mem L (List.getLast_mem hne)
  set m := L.max' hL
  have hsp : (L.erase m).sort (· ≤ ·) ++ [m] = L.sort (· ≤ ·) := by
    have hsort := P.sortedUnderlying_splitLast hne hcard
    rw [OrderedSetPartition.sortedUnderlying_def, OrderedSetPartition.sortedUnderlying_def,
      P.blocks_splitLast hne hcard, List.flatMap_append] at hsort
    conv_rhs at hsort => rw [← List.dropLast_append_getLast hne, List.flatMap_append]
    simpa using List.append_cancel_left hsort
  have hlen_er : ((L.erase m).sort (· ≤ ·)).length = L.card - 1 := by
    rw [Finset.length_sort, Finset.card_erase_of_mem (Finset.max'_mem L hL)]
  rw [splitFinsetInit_def, splitFinsetTop_def, ← hsp, ← hlen_er, List.take_left, List.drop_left,
    Finset.sort_toFinset]; simp [L, m]
/-- Merging the last two blocks after `splitLastBlock` recovers `P`. -/
@[simp] theorem mergeLast_splitLastBlock (b : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ b) (hne : P.blocks ≠ []) (hcard : b < (P.blocks.getLast hne).card)
    (h₂ : 2 ≤ (splitLastBlock b P hb hne hcard).blocks.length :=
      two_le_length_blocks_splitLastBlock b P hb hne hcard) :
    (splitLastBlock b P hb hne hcard).mergeLast h₂ = P := by
  ext1; rw [OrderedSetPartition.blocks_mergeLast]
  have hsp := blocks_splitLastBlock b P hb hne hcard
  set I := splitFinsetInit b (P.blocks.getLast hne)
  set T := splitFinsetTop b (P.blocks.getLast hne)
  have h1 : (splitLastBlock b P hb hne hcard).blocks.dropLast = P.blocks.dropLast ++ [I] := by
    rw [hsp, show P.blocks.dropLast ++ [I, T] = (P.blocks.dropLast ++ [I]) ++ [T] by simp,
      List.dropLast_concat]
  rw [show (splitLastBlock b P hb hne hcard).blocks.dropLast.dropLast = P.blocks.dropLast by
      rw [h1, List.dropLast_concat],
    show (splitLastBlock b P hb hne hcard).blocks.dropLast.getLast _ = I by simp [h1],
    show (splitLastBlock b P hb hne hcard).blocks.getLast _ = T by simp [hsp],
    splitFinsetInit_union_splitFinsetTop, List.dropLast_append_getLast hne]
/-- `splitLastBlock b` is left-inverse to `mergeLast` when the last block has size `b` above `L₂`.
-/
theorem splitLastBlock_mergeLast {b : ℕ} {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ b) (h₂ : 2 ≤ P.blocks.length)
    (hlast : (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)).card = b)
    (hLt : BlockLt (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
      (P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)))
    (hne_m : (P.mergeLast h₂).blocks ≠ [] := P.blocks_mergeLast_ne_nil h₂)
    (hcard_m : b < ((P.mergeLast h₂).blocks.getLast hne_m).card := by
      rw [P.getLast_blocks_mergeLast h₂ hne_m,
        Finset.card_union_of_disjoint (disjoint_of_blockLt hLt), hlast]
      have := P.card_pos_of_mem_blocks
        (List.dropLast_subset _ (List.getLast_mem (P.dropLast_blocks_ne_nil_of_two_le h₂)))
      omega) :
    splitLastBlock b (P.mergeLast h₂) hb hne_m hcard_m = P := by
  ext1; have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
  set L₂ := P.blocks.dropLast.getLast hQne; set L₁ := P.blocks.getLast hne
  have hpw : [L₂, L₁].Pairwise BlockLt := List.pairwise_cons.mpr
    ⟨fun D hD ↦ List.mem_singleton.mp hD ▸ hLt, List.pairwise_singleton _ _⟩
  have hsort_u : (L₂ ∪ L₁).sort (· ≤ ·) = L₂.sort (· ≤ ·) ++ L₁.sort (· ≤ ·) := by
    simpa using sort_foldr_union_of_pairwise_blockLt hpw
  have hgl : (P.mergeLast h₂).blocks.getLast hne_m = L₂ ∪ L₁ := P.getLast_blocks_mergeLast h₂ hne_m
  have hrec := map_toFinset_splitListChunks_flatMap (b := b) L₂ [L₁]
    fun M hM ↦ List.mem_singleton.mp hM ▸ hlast
  simp only [List.length_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    ← hsort_u, ← hgl, splitListChunks_one_sort] at hrec
  rw [blocks_splitLastBlock, hrec, P.blocks_mergeLast h₂, List.dropLast_concat,
    show P.blocks.dropLast.dropLast ++ [L₂, L₁] = (P.blocks.dropLast.dropLast ++ [L₂]) ++ [L₁]
      by simp, List.dropLast_append_getLast hQne, List.dropLast_append_getLast hne]
/-- Strict inequality `(r - 1) * b < n` from `r * b ≤ n` when `1 ≤ b` and `2 ≤ r`. -/
theorem sub_one_mul_lt_of_le_mul {b r n : ℕ} (hb : 1 ≤ b) (hr : 2 ≤ r) (h : r * b ≤ n) :
    (r - 1) * b < n := by
  have : r * b = (r - 1) * b + b := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  omega
/-- Iterated `(r - 1)`-split of the final block `L` into `[prefix] ++ [chunk_1, ..., chunk_{r-1}]`.
-/
def splitLastR (b r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ b) (hr : 2 ≤ r) (hne : P.blocks ≠ [])
    (hcard : r * b ≤ (P.blocks.getLast hne).card) : OrderedSetPartition s :=
  replaceLastWithChunks P hne (splitListChunks b (r - 1) ((P.blocks.getLast hne).sort (· ≤ ·)))
    (flatten_splitListChunks b (r - 1) _)
    (ne_nil_of_mem_splitListChunks hb (r - 1) _
      (by rw [Finset.length_sort]; exact sub_one_mul_lt_of_le_mul hb hr hcard))
/-- Block-list formula for `splitLastR`. -/
theorem blocks_splitLastR_eq (b r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ b) (hr : 2 ≤ r) (hne : P.blocks ≠ [])
    (hcard : r * b ≤ (P.blocks.getLast hne).card) :
    (splitLastR b r P hb hr hne hcard).blocks = P.blocks.dropLast ++
      (splitListChunks b (r - 1) ((P.blocks.getLast hne).sort (· ≤ ·))).map List.toFinset := by
  unfold splitLastR replaceLastWithChunks; rfl
/-- Block count of `splitLastR b r P`. -/
@[simp, grind =] theorem length_blocks_splitLastR (b r : ℕ) {s : Finset ℕ}
    (P : OrderedSetPartition s) (hb : 1 ≤ b) (hr : 2 ≤ r) (hne : P.blocks ≠ [])
    (hcard : r * b ≤ (P.blocks.getLast hne).card) :
    (splitLastR b r P hb hr hne hcard).blocks.length = P.blocks.length + r - 1 := by
  have := List.length_pos_iff.mpr hne
  rw [blocks_splitLastR_eq, List.length_append, List.length_dropLast, List.length_map,
    length_splitListChunks]; omega
/-- `splitLastR b r` produces an ordered set partition with at least `r` blocks. -/
theorem r_le_length_blocks_splitLastR (b r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ b) (hr : 2 ≤ r) (hne : P.blocks ≠ [])
    (hcard : r * b ≤ (P.blocks.getLast hne).card) :
    r ≤ (splitLastR b r P hb hr hne hcard).blocks.length := by
  have := List.length_pos_iff.mpr hne; rw [length_blocks_splitLastR]; omega
/-- The prefix before the `r` newly split blocks of `splitLastR b r P` is `P.blocks.dropLast`. -/
theorem take_blocks_splitLastR (b r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ b) (hr : 2 ≤ r) (hne : P.blocks ≠ [])
    (hcard : r * b ≤ (P.blocks.getLast hne).card) :
    (splitLastR b r P hb hr hne hcard).blocks.take
        ((splitLastR b r P hb hr hne hcard).blocks.length - r) = P.blocks.dropLast := by
  have hcs_len : ((splitListChunks b (r - 1) ((P.blocks.getLast hne).sort (· ≤ ·))).map
      List.toFinset).length = r := by rw [List.length_map, length_splitListChunks]; omega
  rw [blocks_splitLastR_eq, List.length_append, hcs_len, Nat.add_sub_cancel, List.take_left]
/-- `splitLastR` preserves the sorted underlying word. -/
@[simp, grind =] theorem sortedUnderlying_splitLastR (b r : ℕ) {s : Finset ℕ}
    (P : OrderedSetPartition s) (hb : 1 ≤ b) (hr : 2 ≤ r) (hne : P.blocks ≠ [])
    (hcard : r * b ≤ (P.blocks.getLast hne).card) :
    (splitLastR b r P hb hr hne hcard).sortedUnderlying = P.sortedUnderlying := by
  have hp := chunks_sort_props (L := P.blocks.getLast hne) (flatten_splitListChunks b (r - 1) _)
    (ne_nil_of_mem_splitListChunks hb (r - 1) _
      (by rw [Finset.length_sort]; exact sub_one_mul_lt_of_le_mul hb hr hcard))
  rw [OrderedSetPartition.sortedUnderlying_def, OrderedSetPartition.sortedUnderlying_def,
    blocks_splitLastR_eq, List.flatMap_append, hp.2.2.2.2]
  conv_rhs => rw [← List.dropLast_append_getLast hne, List.flatMap_append]
  simp
/-- At `r = 2`, `splitLastR b 2` agrees with `splitLastBlock b`. -/
theorem splitLastR_two_eq_splitLastBlock (b : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ b) (hne : P.blocks ≠ []) (hcard : 2 * b ≤ (P.blocks.getLast hne).card) :
    splitLastR b 2 P hb (le_refl 2) hne hcard = splitLastBlock b P hb hne (by omega) := by
  ext1; rw [blocks_splitLastR_eq, blocks_splitLastBlock, show (2 : ℕ) - 1 = 1 from rfl,
    splitListChunks_one_sort]
/-- At `b = 1, r = 2`, `splitLastR 1 2` agrees with `OrderedSetPartition.splitLast`. -/
theorem splitLastR_one_two_eq_splitLast {s : Finset ℕ} (P : OrderedSetPartition s)
    (hne : P.blocks ≠ []) (hcard : 2 ≤ (P.blocks.getLast hne).card) :
    splitLastR 1 2 P (le_refl 1) (le_refl 2) hne (by simpa using hcard) =
      P.splitLast hne hcard := by
  rw [splitLastR_two_eq_splitLastBlock, splitLastBlock_one_eq_splitLast]
/-- Structure of the `r` trailing blocks produced by `splitLastR b r P`. -/
theorem tail_blocks_splitLastR_props (b r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ b) (hr : 2 ≤ r) (hne : P.blocks ≠ [])
    (hcard : r * b ≤ (P.blocks.getLast hne).card) :
    let P' := splitLastR b r P hb hr hne hcard
    let tailR := P'.blocks.drop (P'.blocks.length - r)
    (tailR[0]'(by
      have := r_le_length_blocks_splitLastR b r P hb hr hne hcard
      dsimp only [tailR, P']; rw [List.length_drop]; omega)).card =
        (P.blocks.getLast hne).card - (r - 1) * b ∧
      (∀ M ∈ tailR.tail, M.card = b) ∧ tailR.IsChain BlockLt ∧
      tailR.foldr (· ∪ ·) (∅ : Finset ℕ) = P.blocks.getLast hne := by
  intro P' tailR
  set L := P.blocks.getLast hne; set cs := splitListChunks b (r - 1) (L.sort (· ≤ ·))
  have hlt : (r - 1) * b < (L.sort (· ≤ ·)).length := by
    rw [Finset.length_sort]; exact sub_one_mul_lt_of_le_mul hb hr hcard
  have hp := chunks_sort_props (L := L) (flatten_splitListChunks b (r - 1) _)
    (ne_nil_of_mem_splitListChunks hb (r - 1) _ hlt)
  have hcs_len : (cs.map List.toFinset).length = r := by
    rw [List.length_map, length_splitListChunks]; omega
  have htail_eq : tailR = cs.map List.toFinset := by
    dsimp [tailR, P']
    rw [blocks_splitLastR_eq, List.length_append, hcs_len, Nat.add_sub_cancel, List.drop_left]
  refine ⟨?_, ?_, htail_eq ▸ hp.2.2.1.isChain, htail_eq ▸ hp.2.2.2.1⟩
  · have hhead : tailR[0]'(by rw [htail_eq, hcs_len]; omega) =
        (cs[0]'(by rw [length_splitListChunks]; omega)).toFinset := by simp [htail_eq]
    rw [hhead, (hp.2.1 _ (List.getElem_mem _)).1, head_splitListChunks b (r - 1) _ hlt.le,
      List.length_take, Finset.length_sort]; omega
  · intro M hM; rw [htail_eq, ← List.map_tail] at hM
    rcases List.mem_map.mp hM with ⟨c, hc, rfl⟩
    rw [(hp.2.1 c (List.mem_of_mem_tail hc)).1]
    exact length_mem_tail_splitListChunks (r - 1) _ hlt c hc
/-- Drop the last `r` blocks of `P : OrderedSetPartition s`. -/
def dropLastR (r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s) :
    OrderedSetPartition (s \ (P.blocks.drop (P.blocks.length - r)).foldr (· ∪ ·) (∅ : Finset ℕ))
  where
  blocks := P.blocks.take (P.blocks.length - r)
  nonempty_mem B hB := P.nonempty_mem B (List.mem_of_mem_take hB)
  pairwise_disjoint := P.pairwise_disjoint.sublist (List.take_sublist _ _)
  foldr_union_eq := by
    set k := P.blocks.length - r
    have hsplit : P.blocks.take k ++ P.blocks.drop k = P.blocks := List.take_append_drop k _
    have hpw := List.pairwise_append.mp (hsplit ▸ P.pairwise_disjoint)
    have hd : Disjoint ((P.blocks.take k).foldr (· ∪ ·) (∅ : Finset ℕ))
        ((P.blocks.drop k).foldr (· ∪ ·) (∅ : Finset ℕ)) :=
      Finset.disjoint_left.mpr fun x hxl hxr ↦ by
        rcases mem_foldr_union_list_iff.mp hxl with ⟨C, hC, hxC⟩
        rcases mem_foldr_union_list_iff.mp hxr with ⟨D, hD, hxD⟩
        exact Finset.disjoint_left.mp (hpw.2.2 C hC D hD) hxC hxD
    have hfold := P.foldr_union_eq; rw [← hsplit, foldr_union_append_eq] at hfold
    exact Finset.union_sdiff_cancel_right hd ▸
      congrArg (· \ (P.blocks.drop k).foldr (· ∪ ·) (∅ : Finset ℕ)) hfold
/-- Block list of `dropLastR r P`. -/
@[simp, grind =] theorem blocks_dropLastR (r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s) :
    (dropLastR r P).blocks = P.blocks.take (P.blocks.length - r) := by rfl
/-- Replace the prefix before the last `r` blocks of `P` with `R'`, keeping the tail frozen. -/
def replacePrefixR (r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (R' : OrderedSetPartition
      (s \ (P.blocks.drop (P.blocks.length - r)).foldr (· ∪ ·) (∅ : Finset ℕ))) :
    OrderedSetPartition s where
  blocks := R'.blocks ++ P.blocks.drop (P.blocks.length - r)
  nonempty_mem C hC := (List.mem_append.mp hC).elim (R'.nonempty_mem C)
    fun h ↦ P.nonempty_mem C (List.mem_of_mem_drop h)
  pairwise_disjoint := List.pairwise_append.mpr ⟨R'.pairwise_disjoint,
    P.pairwise_disjoint.sublist (List.drop_sublist _ _), fun C hC D hD ↦
      Finset.disjoint_left.mpr fun x hxC hxD ↦ (Finset.mem_sdiff.mp (R'.blocks_subset hC hxC)).2
        (mem_foldr_union_list_iff.mpr ⟨D, hD, hxD⟩)⟩
  foldr_union_eq := by
    have hsub : (P.blocks.drop (P.blocks.length - r)).foldr (· ∪ ·) (∅ : Finset ℕ) ⊆ s :=
      fun x hx ↦ by
        rcases mem_foldr_union_list_iff.mp hx with ⟨D, hD, hxD⟩
        exact P.blocks_subset (List.mem_of_mem_drop hD) hxD
    rw [foldr_union_append_eq, R'.foldr_union_eq, Finset.sdiff_union_of_subset hsub]
/-- Block list of `replacePrefixR r P R'`. -/
@[simp, grind =] theorem blocks_replacePrefixR (r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (R' : OrderedSetPartition
      (s \ (P.blocks.drop (P.blocks.length - r)).foldr (· ∪ ·) (∅ : Finset ℕ))) :
    (replacePrefixR r P R').blocks = R'.blocks ++ P.blocks.drop (P.blocks.length - r) := by rfl
/-- Merge the last `r` blocks of `P : OrderedSetPartition s` (`2 ≤ r`, `r ≤ P.blocks.length`). -/
def mergeLastR (r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hr : 2 ≤ r) (hlen : r ≤ P.blocks.length) : OrderedSetPartition s where
  blocks := P.blocks.take (P.blocks.length - r) ++
    [(P.blocks.drop (P.blocks.length - r)).foldr (· ∪ ·) (∅ : Finset ℕ)]
  nonempty_mem C hC := (List.mem_append.mp hC).elim
    (fun h ↦ P.nonempty_mem C (List.mem_of_mem_take h)) fun h ↦ by
      rw [List.mem_singleton.mp h]
      obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil (P.blocks.drop (P.blocks.length - r))
        (by rw [← List.length_pos_iff, List.length_drop]; omega)
      obtain ⟨x, hx⟩ := P.nonempty_mem B (List.mem_of_mem_drop hB)
      exact ⟨x, mem_foldr_union_list_iff.mpr ⟨B, hB, hx⟩⟩
  pairwise_disjoint := by
    set k := P.blocks.length - r
    have hsplit : P.blocks.take k ++ P.blocks.drop k = P.blocks := List.take_append_drop k _
    have hpw := List.pairwise_append.mp (hsplit ▸ P.pairwise_disjoint)
    refine List.pairwise_append.mpr ⟨hpw.1, List.pairwise_singleton _ _, fun C hC D hD ↦ ?_⟩
    rw [List.mem_singleton.mp hD, Finset.disjoint_left]
    intro x hxC hxU; rcases mem_foldr_union_list_iff.mp hxU with ⟨M, hM, hxM⟩
    exact Finset.disjoint_left.mp (hpw.2.2 C hC M hM) hxC hxM
  foldr_union_eq := by
    rw [foldr_union_append_eq]; simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
    rw [← foldr_union_append_eq, List.take_append_drop, P.foldr_union_eq]
/-- Explicit block list of `mergeLastR r P hr hlen`. -/
theorem blocks_mergeLastR (r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hr : 2 ≤ r) (hlen : r ≤ P.blocks.length) :
    (mergeLastR r P hr hlen).blocks = P.blocks.take (P.blocks.length - r) ++
      [(P.blocks.drop (P.blocks.length - r)).foldr (· ∪ ·) (∅ : Finset ℕ)] := by rfl
/-- Block count of `mergeLastR r P`. -/
@[simp, grind =] theorem length_blocks_mergeLastR (r : ℕ) {s : Finset ℕ}
    (P : OrderedSetPartition s) (hr : 2 ≤ r) (hlen : r ≤ P.blocks.length) :
    (mergeLastR r P hr hlen).blocks.length = P.blocks.length + 1 - r := by
  rw [blocks_mergeLastR, List.length_append, List.length_take, List.length_singleton]; omega
/-- `mergeLastR r P` has nonempty `blocks`. -/
theorem blocks_mergeLastR_ne_nil (r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hr : 2 ≤ r) (hlen : r ≤ P.blocks.length) :
    (mergeLastR r P hr hlen).blocks ≠ [] := by simp [blocks_mergeLastR]
/-- The final block of `mergeLastR r P` is the union of the last `r` blocks of `P`. -/
@[simp] theorem getLast_blocks_mergeLastR (r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hr : 2 ≤ r) (hlen : r ≤ P.blocks.length)
    (hne : (mergeLastR r P hr hlen).blocks ≠ [] := blocks_mergeLastR_ne_nil r P hr hlen) :
    (mergeLastR r P hr hlen).blocks.getLast hne =
      (P.blocks.drop (P.blocks.length - r)).foldr (· ∪ ·) (∅ : Finset ℕ) := by
  simp [blocks_mergeLastR]
/-- At `r = 2`, `mergeLastR 2 P` agrees with `OrderedSetPartition.mergeLast`. -/
theorem mergeLastR_two_eq_mergeLast {s : Finset ℕ} (P : OrderedSetPartition s)
    (h₂ : 2 ≤ P.blocks.length) : mergeLastR 2 P (le_refl 2) h₂ = P.mergeLast h₂ := by
  ext1; have hne := P.blocks_ne_nil_of_two_le h₂; have hQne := P.dropLast_blocks_ne_nil_of_two_le h₂
  set L₁ := P.blocks.getLast hne; set L₂ := P.blocks.dropLast.getLast hQne
  set pref := P.blocks.dropLast.dropLast
  have hblocks : P.blocks = pref ++ [L₂, L₁] := by
    calc P.blocks = P.blocks.dropLast ++ [L₁] := (List.dropLast_append_getLast hne).symm
      _ = (pref ++ [L₂]) ++ [L₁] := by rw [List.dropLast_append_getLast hQne]
      _ = pref ++ [L₂, L₁] := by simp
  have hk : P.blocks.length - 2 = pref.length := by rw [hblocks, List.length_append]; simp
  rw [blocks_mergeLastR, P.blocks_mergeLast h₂, hk]
  conv_lhs => rw [hblocks]
  rw [List.take_left, List.drop_left]; simp [pref, L₁, L₂]
/-- When the last `r` blocks of `P` satisfy `IsChain BlockLt`, `mergeLastR` preserves
`sortedUnderlying`. -/
theorem sortedUnderlying_mergeLastR (r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hr : 2 ≤ r) (hlen : r ≤ P.blocks.length)
    (hch : (P.blocks.drop (P.blocks.length - r)).IsChain BlockLt) :
    (mergeLastR r P hr hlen).sortedUnderlying = P.sortedUnderlying := by
  have hpw := pairwise_blockLt_of_isChain
    (fun C hC ↦ P.nonempty_mem C (List.mem_of_mem_drop hC)) hch
  rw [OrderedSetPartition.sortedUnderlying_def, OrderedSetPartition.sortedUnderlying_def,
    blocks_mergeLastR, List.flatMap_append, List.flatMap_singleton,
    sort_foldr_union_of_pairwise_blockLt hpw, ← List.flatMap_append, List.take_append_drop]
/-- Merging the last `r` blocks after `splitLastR b r` recovers `P`. -/
@[simp] theorem mergeLastR_splitLastR (b r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ b) (hr : 2 ≤ r) (hne : P.blocks ≠ [])
    (hcard : r * b ≤ (P.blocks.getLast hne).card)
    (hlen : r ≤ (splitLastR b r P hb hr hne hcard).blocks.length :=
      r_le_length_blocks_splitLastR b r P hb hr hne hcard) :
    mergeLastR r (splitLastR b r P hb hr hne hcard) hr hlen = P := by
  ext1; have ht := tail_blocks_splitLastR_props b r P hb hr hne hcard; dsimp only at ht
  rw [blocks_mergeLastR, take_blocks_splitLastR, ht.2.2.2, List.dropLast_append_getLast hne]
/-- Cardinality `D.card + (r - 1) * b` of the merged block of `mergeLastR r P`. -/
theorem card_getLast_blocks_mergeLastR (b r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hr : 2 ≤ r) (hlen : r ≤ P.blocks.length)
    (hcard_tail : ∀ M ∈ (P.blocks.drop (P.blocks.length - r)).tail, M.card = b)
    (hch : (P.blocks.drop (P.blocks.length - r)).IsChain BlockLt)
    (hne_m : (mergeLastR r P hr hlen).blocks ≠ [] := blocks_mergeLastR_ne_nil r P hr hlen) :
    ((mergeLastR r P hr hlen).blocks.getLast hne_m).card =
      ((P.blocks.drop (P.blocks.length - r))[0]'(by rw [List.length_drop]; omega)).card +
        (r - 1) * b := by
  let tailR := P.blocks.drop (P.blocks.length - r)
  have hpw := pairwise_blockLt_of_isChain
    (fun C hC ↦ P.nonempty_mem C (List.mem_of_mem_drop hC)) hch
  have hlen_t : tailR.length = r := by dsimp [tailR]; rw [List.length_drop]; omega
  have hne_t : tailR ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hcons : tailR = tailR[0]'(by omega) :: tailR.tail :=
    (List.head_eq_getElem_zero hne_t ▸ List.cons_head_tail hne_t).symm
  have hlen_tail : tailR.tail.length = r - 1 := by rw [List.length_tail, hlen_t]
  have hrep : tailR.tail.map Finset.card = List.replicate tailR.tail.length b :=
    List.eq_replicate_iff.mpr ⟨by simp, fun k hk ↦ by
      rcases List.mem_map.mp hk with ⟨M, hM, rfl⟩; exact hcard_tail M hM⟩
  rw [getLast_blocks_mergeLastR, card_foldr_union_of_pairwise_blockLt hpw]
  change (tailR.map Finset.card).sum = _
  rw [hcons, List.map_cons, List.sum_cons, hrep, List.sum_replicate, smul_eq_mul, hlen_tail]
/-- `splitLastR b r` is left-inverse to `mergeLastR r` on increasing `(D, b, ..., b)` `r`-tuples. -/
theorem splitLastR_mergeLastR (b r : ℕ) {s : Finset ℕ} (P : OrderedSetPartition s)
    (hb : 1 ≤ b) (hr : 2 ≤ r) (hlen : r ≤ P.blocks.length)
    (_hcard_head :
      b ≤ ((P.blocks.drop (P.blocks.length - r))[0]'(by rw [List.length_drop]; omega)).card)
    (hcard_tail : ∀ M ∈ (P.blocks.drop (P.blocks.length - r)).tail, M.card = b)
    (hch : (P.blocks.drop (P.blocks.length - r)).IsChain BlockLt)
    (hne_m : (mergeLastR r P hr hlen).blocks ≠ [] := blocks_mergeLastR_ne_nil r P hr hlen)
    (hcard_m : r * b ≤ ((mergeLastR r P hr hlen).blocks.getLast hne_m).card := by
      rw [card_getLast_blocks_mergeLastR b r P hr hlen hcard_tail hch hne_m]
      calc r * b = (1 + (r - 1)) * b := by rw [Nat.add_sub_of_le (by omega)]
        _ = b + (r - 1) * b := by rw [add_mul, one_mul]
        _ ≤ _ + (r - 1) * b := Nat.add_le_add_right _hcard_head _) :
    splitLastR b r (mergeLastR r P hr hlen) hb hr hne_m hcard_m = P := by
  ext1; let tailR := P.blocks.drop (P.blocks.length - r)
  have hpw := pairwise_blockLt_of_isChain
    (fun C hC ↦ P.nonempty_mem C (List.mem_of_mem_drop hC)) hch
  have hlen_t : tailR.length = r := by dsimp [tailR]; rw [List.length_drop]; omega
  have hne_t : tailR ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hcons : tailR = tailR[0]'(by omega) :: tailR.tail :=
    (List.head_eq_getElem_zero hne_t ▸ List.cons_head_tail hne_t).symm
  have hlen_tail : tailR.tail.length = r - 1 := by rw [List.length_tail, hlen_t]
  have hsort_u : (tailR.foldr (· ∪ ·) (∅ : Finset ℕ)).sort (· ≤ ·) =
      ((tailR[0]'(by omega) :: tailR.tail).flatMap fun C ↦ C.sort (· ≤ ·)) := by
    rw [← hcons]; exact sort_foldr_union_of_pairwise_blockLt hpw
  have hrec := map_toFinset_splitListChunks_flatMap (b := b) (tailR[0]'(by omega))
    tailR.tail hcard_tail
  rw [hlen_tail, ← hsort_u, ← hcons] at hrec
  rw [blocks_splitLastR_eq, getLast_blocks_mergeLastR, hrec, blocks_mergeLastR,
    List.dropLast_concat, List.take_append_drop]

end SplitMergePrimitives

end Papers.arxiv_2303_14057
