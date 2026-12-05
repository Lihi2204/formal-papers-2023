module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Beanland, Hung Viet Chu, "On
   Schreier-type Sets, Partitions, and Compositions", arXiv:2311.01926,
   https://arxiv.org/abs/2311.01926v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01926.Defs

/-!
# Sparse Schreier Sets and Integer Partitions (Section 1)

Formalizes the motivating bijection and enumeration results from Section 1 of Kevin Beanland and
Hùng Việt Chu, *On Schreier-type Sets, Partitions, and Compositions* (`arXiv:2311.01926`):

- **Proposition `mp`** (`schreierSparseMaxMinEquivPartitionsExactParts`,
  `card_schreierSparseMaxMinFinset`): for $1 \le n$ and $m \le n - 1$, the family
  $\mathcal{F}_{n, m+1}$ of sparse Schreier subsets of $\{1, \ldots, n\}$ with maximum $n$ and
  minimum $m + 1$ has cardinality $p(n - 1, m)$, the number of partitions of $n - 1$ into
  exactly $m$ parts.
- **Corollary `c5`** (`card_schreierSparseMaxFinset`): for $1 \le n$, the family $\mathcal{F}_n$
  of sparse Schreier subsets of $\{1, \ldots, n\}$ containing $n$ has cardinality $p(n - 1)$.
-/

public section

namespace Papers.arxiv_2311_01926

/-! ### 1. Sorted-list extremal helpers for `Finset ℕ` -/

/-- A non-empty `Finset ℕ` has non-empty sorted list. -/
theorem sort_ne_nil_of_nonempty {F : Finset ℕ} (hF : F.Nonempty) :
    F.sort (· ≤ ·) ≠ [] := by
  intro h
  have hlen : (F.sort (· ≤ ·)).length = 0 := by rw [h]; rfl
  rw [Finset.length_sort] at hlen
  exact hF.ne_empty (Finset.card_eq_zero.mp hlen)

/-- The head of `F.sort (· ≤ ·)` equals `F.min' hF`. -/
theorem head_sort_eq_min' {F : Finset ℕ} (hF : F.Nonempty) :
    (F.sort (· ≤ ·)).head (sort_ne_nil_of_nonempty hF) = F.min' hF := by
  have hmem : (F.sort (· ≤ ·)).head (sort_ne_nil_of_nonempty hF) ∈ F :=
    (Finset.mem_sort (· ≤ ·)).mp (List.head_mem (sort_ne_nil_of_nonempty hF))
  refine le_antisymm ?_ (Finset.min'_le F _ hmem)
  exact List.Pairwise.rel_head (Finset.pairwise_sort F (· ≤ ·))
    ((Finset.mem_sort (· ≤ ·)).mpr (Finset.min'_mem F hF))

/-- The last element of `F.sort (· ≤ ·)` equals `F.max' hF`. -/
theorem getLast_sort_eq_max' {F : Finset ℕ} (hF : F.Nonempty) :
    (F.sort (· ≤ ·)).getLast (sort_ne_nil_of_nonempty hF) = F.max' hF := by
  have hmem : (F.sort (· ≤ ·)).getLast (sort_ne_nil_of_nonempty hF) ∈ F :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem (sort_ne_nil_of_nonempty hF))
  refine le_antisymm (Finset.le_max' F _ hmem) ?_
  exact List.Pairwise.rel_getLast (Finset.pairwise_sort F (· ≤ ·))
    ((Finset.mem_sort (· ≤ ·)).mpr (Finset.max'_mem F hF))

/-- The sorted list `F.sort (· ≤ ·)` of any `F : Finset ℕ` is strictly increasing. -/
theorem pairwise_lt_sort (F : Finset ℕ) : (F.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort F (· ≤ ·)
  have hnd := Finset.sort_nodup F (· ≤ ·)
  exact (hle.and (hnd.pairwise_of_forall_ne fun _ _ _ _ h ↦ h)).imp
    fun ⟨h₁, h₂⟩ ↦ lt_of_le_of_ne h₁ h₂

/-! ### 2. Decomposition of non-decreasing positive lists into leading `1`s and tail -/

private theorem length_dropWhile_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.dropWhile_cons]
    split
    · simp only [List.length_cons]; omega
    · exact le_rfl

private theorem eq_replicate_one_append_of_pairwise_le {l : List ℕ}
    (hle : l.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ l, 1 ≤ x) :
    l = List.replicate (l.length - (l.dropWhile (· == 1)).length) 1 ++ l.dropWhile (· == 1) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.pairwise_cons] at hle
    by_cases ha : a = 1
    · subst ha
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
      have hlen : (rest.dropWhile (· == 1)).length ≤ rest.length := length_dropWhile_le _ rest
      have hsub : rest.length + 1 - (rest.dropWhile (· == 1)).length =
          (rest.length - (rest.dropWhile (· == 1)).length) + 1 := by omega
      rw [hsub, List.replicate_succ, List.cons_append]
      exact congrArg (1 :: ·) (ih hle.2 fun x hx ↦ hpos x (List.mem_cons_of_mem 1 hx))
    · have ha_ne : (a == 1) = false := beq_eq_false_iff_ne.mpr ha
      simp [ha_ne]

private theorem two_le_of_mem_dropWhile_one {l : List ℕ}
    (hle : l.Pairwise (· ≤ ·)) (hpos : ∀ x ∈ l, 1 ≤ x) {x : ℕ}
    (hx : x ∈ l.dropWhile (· == 1)) : 2 ≤ x := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    rw [List.pairwise_cons] at hle
    by_cases ha : a = 1
    · subst ha
      simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte] at hx
      exact ih hle.2 (fun y hy ↦ hpos y (List.mem_cons_of_mem 1 hy)) hx
    · have ha_ne : (a == 1) = false := beq_eq_false_iff_ne.mpr ha
      simp only [List.dropWhile_cons, ha_ne, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
      have ha1 : 1 ≤ a := hpos a List.mem_cons_self
      rcases hx with rfl | hx'
      · omega
      · have hax : a ≤ x := hle.1 x hx'
        omega

private theorem dropWhile_one_replicate_one_append {k : ℕ} {tail : List ℕ}
    (htail : ∀ x ∈ tail, 2 ≤ x) :
    (List.replicate k 1 ++ tail).dropWhile (· == 1) = tail := by
  induction k with
  | zero =>
    cases tail with
    | nil => rfl
    | cons b bs =>
      have hb : 2 ≤ b := htail b List.mem_cons_self
      have hb_ne : (b == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [hb_ne]
  | succ k ih =>
    simp [List.replicate_succ, ih]

private theorem pairwise_le_replicate_one_append {k : ℕ} {tail : List ℕ}
    (hpos : ∀ x ∈ tail, 1 ≤ x) (htail : tail.Pairwise (· ≤ ·)) :
    (List.replicate k 1 ++ tail).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), htail, fun a ha b hb ↦ ?_⟩
  rw [List.eq_of_mem_replicate ha]
  exact hpos b hb

private theorem sum_eq_length_iff_all_one {l : List ℕ} (hpos : ∀ x ∈ l, 1 ≤ x) :
    l.sum = l.length ↔ l.dropWhile (· == 1) = [] := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha1 : 1 ≤ a := hpos a List.mem_cons_self
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    have hle : rest.length ≤ rest.sum := List.length_le_sum_of_one_le rest hrest
    by_cases ha : a = 1
    · subst ha
      simp only [List.sum_cons, List.length_cons, List.dropWhile_cons, beq_self_eq_true, ↓reduceIte]
      have hih := ih hrest
      constructor
      · intro hsum
        exact hih.mp (by omega)
      · intro hnil
        have := hih.mpr hnil
        omega
    · have ha_ne : (a == 1) = false := beq_eq_false_iff_ne.mpr ha
      simp only [List.sum_cons, List.length_cons, List.dropWhile_cons, ha_ne,
        Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro heq; omega
      · intro hnil; cases hnil

private theorem multiset_card_le_sum_of_one_le (s : Multiset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

/-! ### 3. Proposition `mp`: $|\mathcal{F}_{n, m+1}| = p(n - 1, m)$ -/

private def forwardPart {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 < n)
    (F : schreierSparseMaxMinFinset n (m + 1)) : partitionsExactParts (n - 1) m := by
  rcases F with ⟨F, hF⟩
  simp only [schreierSparseMaxMinFinset_def, Finset.mem_filter, Finset.mem_powerset] at hF
  obtain ⟨hsub, hSch, _, hnF, hex⟩ := hF
  have hne : F.Nonempty := hex.1
  have hmin : F.min' hne = m + 1 := hex.2
  let s := F.sort (· ≤ ·)
  let ds := consecutiveDiffs s
  have hlen_s : s.length = F.card := Finset.length_sort _
  have hmax : F.max' hne = n :=
    le_antisymm (Finset.max'_le F hne n fun x hx ↦ (Finset.mem_Icc.mp (hsub hx)).2)
      (Finset.le_max' F n hnF)
  have hhead : s.head (sort_ne_nil_of_nonempty hne) = m + 1 :=
    (head_sort_eq_min' hne).trans hmin
  have hlast : s.getLast (sort_ne_nil_of_nonempty hne) = n :=
    (getLast_sort_eq_max' hne).trans hmax
  have hsum : ds.sum + (m + 1) = n := by
    simpa [ds, s, hhead, hlast] using
      sum_consecutiveDiffs_of_pairwise_le (Finset.pairwise_sort F (· ≤ ·))
        (sort_ne_nil_of_nonempty hne)
  have hcard_le : F.card ≤ m + 1 := hmin ▸ hSch.card_le_min'
  have hds_len_le : ds.length ≤ m := by
    rw [length_consecutiveDiffs, hlen_s]; omega
  let partsList := List.replicate (m - ds.length) 1 ++ ds.map (· + 1)
  have hparts_pos : ∀ x ∈ partsList, 1 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · rw [List.eq_of_mem_replicate hx₁]
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx₂
      omega
  have hparts_sum : partsList.sum = n - 1 := by
    have hmap_sum : (ds.map (· + 1)).sum = ds.sum + ds.length := by
      induction ds with
      | nil => simp
      | cons d rest ih => simp [ih]; omega
    simp only [partsList, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, hmap_sum]
    omega
  have hparts_card : partsList.length = m := by
    simp only [partsList, List.length_append, List.length_replicate, List.length_map]
    omega
  refine ⟨Nat.Partition.ofSums (n - 1) ↑partsList (by simpa using hparts_sum), ?_⟩
  simp only [partitionsExactParts_def, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.Partition.ofSums_parts]
  have hfilt : (↑partsList : Multiset ℕ).filter (· ≠ 0) = ↑partsList := by
    rw [Multiset.filter_eq_self]
    intro x hx
    have hx1 := hparts_pos x (Multiset.mem_coe.mp hx)
    omega
  rw [hfilt, Multiset.coe_card, hparts_card]

private def backwardSet {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 < n)
    (p : partitionsExactParts (n - 1) m) : schreierSparseMaxMinFinset n (m + 1) := by
  rcases p with ⟨p, hp⟩
  simp only [partitionsExactParts_def, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  let l := p.parts.sort (· ≤ ·)
  have hl_len : l.length = m := by simp [l, hp]
  have hl_le : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hl_pos : ∀ x ∈ l, 1 ≤ x := fun x hx ↦
    p.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)
  have hl_sum : l.sum = n - 1 := by
    have : (↑l : Multiset ℕ) = p.parts := Multiset.sort_eq _ _
    rw [← Multiset.sum_coe, this, p.parts_sum]
  let tail := l.dropWhile (· == 1)
  let ds := tail.map (· - 1)
  have htail_ne : tail ≠ [] := by
    intro hnil
    have heq := (sum_eq_length_iff_all_one hl_pos).mpr hnil
    omega
  have htail_ge2 : ∀ x ∈ tail, 2 ≤ x := fun x hx ↦ two_le_of_mem_dropWhile_one hl_le hl_pos hx
  have hds_pos : ∀ d ∈ ds, 1 ≤ d := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    have hx2 := htail_ge2 x hx
    omega
  have htail_len_le : tail.length ≤ m := hl_len ▸ length_dropWhile_le _ l
  have hl_decomp : l = List.replicate (m - tail.length) 1 ++ tail := by
    simpa [hl_len, tail] using eq_replicate_one_append_of_pairwise_le hl_le hl_pos
  have htail_sum : tail.sum + (m - tail.length) = n - 1 := by
    have hs := congrArg List.sum hl_decomp
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one] at hs
    omega
  have hds_sum : ds.sum + tail.length = tail.sum := by
    have : ∀ xs : List ℕ, (∀ x ∈ xs, 2 ≤ x) → (xs.map (· - 1)).sum + xs.length = xs.sum := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have hx2 := hxs x List.mem_cons_self
        have ih' := ih fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    exact this tail htail_ge2
  let F := (prefixSums (m + 1) ds).toFinset
  have hsort : F.sort (· ≤ ·) = prefixSums (m + 1) ds := sort_toFinset_prefixSums (m + 1) hds_pos
  have hF_ne : F.Nonempty := by
    refine ⟨m + 1, List.mem_toFinset.mpr ?_⟩
    cases ds <;> simp
  have hF_min : F.min' hF_ne = m + 1 := by
    rw [← head_sort_eq_min' hF_ne]
    simp [hsort]
  have hF_max : F.max' hF_ne = n := by
    rw [← getLast_sort_eq_max' hF_ne]
    simp only [hsort, getLast_prefixSums]
    have hds_len : ds.length = tail.length := List.length_map (f := (· - 1))
    omega
  have hF_card : F.card = ds.length + 1 := by
    rw [← Finset.length_sort (· ≤ ·), hsort, length_prefixSums]
  have hF_sub : F ⊆ Finset.Icc 1 n := by
    intro x hx
    refine Finset.mem_Icc.mpr ⟨?_, hF_max ▸ Finset.le_max' F x hx⟩
    have hx' : m + 1 ≤ x := hF_min ▸ Finset.min'_le F x hx
    omega
  have hF_sch : F.IsSchreier :=
    (Finset.isSchreier_iff_card_le_min' hF_ne).mpr (by rw [hF_card, hF_min]; simp [ds]; omega)
  have hF_sp : IsSparse F := by
    rw [isSparse_def, hsort, consecutiveDiffs_prefixSums]
    have htail_le : tail.Pairwise (· ≤ ·) := by
      rw [hl_decomp, List.pairwise_append] at hl_le
      exact hl_le.2.1
    exact htail_le.map (· - 1) fun a b hab ↦ Nat.sub_le_sub_right hab 1
  have hnF : n ∈ F := hF_max ▸ Finset.max'_mem F hF_ne
  refine ⟨F, ?_⟩
  simp only [schreierSparseMaxMinFinset_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hF_sub, hF_sch, hF_sp, hnF, hF_ne, hF_min⟩

/-- Explicit bijection $\mathcal{F}_{n, m+1} \simeq P(n - 1, m)$ for $1 \le m$ and $m + 1 < n$,
mapping $F \in \mathcal{F}_{n, m+1}$ to the partition obtained by padding $\mathcal{D}(F)$ with
$m + 1 - |F|$ zeros and adding $1$ to each entry (Proposition `mp`). -/
def schreierSparseMaxMinEquivPartitionsExactParts {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 < n) :
    schreierSparseMaxMinFinset n (m + 1) ≃ partitionsExactParts (n - 1) m where
  toFun := forwardPart hm hmn
  invFun := backwardSet hm hmn
  left_inv F := by
    rcases F with ⟨F, hF⟩
    ext1
    simp only [schreierSparseMaxMinFinset_def, Finset.mem_filter, Finset.mem_powerset] at hF
    obtain ⟨_, _, hSp, _, hex⟩ := hF
    have hne : F.Nonempty := hex.1
    have hmin : F.min' hne = m + 1 := hex.2
    let s := F.sort (· ≤ ·)
    let ds := consecutiveDiffs s
    have hds_pos : ∀ d ∈ ds, 1 ≤ d := consecutiveDiffs_pos_of_pairwise_lt (pairwise_lt_sort F)
    have hds_ge2 : ∀ x ∈ ds.map (· + 1), 2 ≤ x := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      have := hds_pos d hd; omega
    let partsList := List.replicate (m - ds.length) 1 ++ ds.map (· + 1)
    have hdrop : partsList.dropWhile (· == 1) = ds.map (· + 1) :=
      dropWhile_one_replicate_one_append hds_ge2
    have hmap_back : (ds.map (· + 1)).map (· - 1) = ds := by
      simp [List.map_map, Function.comp_def]
    have hhead : s.head (sort_ne_nil_of_nonempty hne) = m + 1 :=
      (head_sort_eq_min' hne).trans hmin
    have hps : prefixSums (m + 1) ds = s := by
      rw [← hhead]
      exact prefixSums_consecutiveDiffs (sort_ne_nil_of_nonempty hne) (Finset.pairwise_sort F _)
    have hfilt : (↑partsList : Multiset ℕ).filter (· ≠ 0) = ↑partsList := by
      rw [Multiset.filter_eq_self]
      intro x hx
      rcases List.mem_append.mp (Multiset.mem_coe.mp hx) with hx₁ | hx₂
      · rw [List.eq_of_mem_replicate hx₁]; decide
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₂; omega
    have hparts_le : partsList.Pairwise (· ≤ ·) :=
      pairwise_le_replicate_one_append (fun x hx ↦ by have := hds_ge2 x hx; omega)
        ((List.pairwise_map).mpr (hSp.imp fun h ↦ Nat.add_le_add_right h 1))
    have hparts_sort : (↑partsList : Multiset ℕ).sort (· ≤ ·) = partsList := by
      have hperm : ((↑partsList : Multiset ℕ).sort (· ≤ ·)).Perm partsList := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ Nat.le_antisymm h₁ h₂)
        (Multiset.pairwise_sort _ _) hparts_le
    have hf_parts : (forwardPart hm hmn ⟨F, hF⟩).1.parts = ↑partsList := by
      dsimp only [forwardPart, Nat.Partition.ofSums_parts]
      exact hfilt
    have hback_eq : (backwardSet hm hmn (forwardPart hm hmn ⟨F, hF⟩)).1 =
        (prefixSums (m + 1) (((forwardPart hm hmn ⟨F, hF⟩).1.parts.sort (· ≤ ·)).dropWhile
          (· == 1) |>.map (· - 1))).toFinset := rfl
    rw [hback_eq, hf_parts, hparts_sort, hdrop, hmap_back, hps]
    exact Finset.sort_toFinset F (· ≤ ·)
  right_inv p := by
    rcases p with ⟨p, hpMem⟩
    have hp := hpMem
    ext1
    apply Nat.Partition.ext
    simp only [partitionsExactParts_def, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let l := p.parts.sort (· ≤ ·)
    have hl_len : l.length = m := by simp [l, hp]
    have hl_le : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    have hl_pos : ∀ x ∈ l, 1 ≤ x := fun x hx ↦
      p.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hx)
    let tail := l.dropWhile (· == 1)
    let ds := tail.map (· - 1)
    have htail_ge2 : ∀ x ∈ tail, 2 ≤ x := fun x hx ↦ two_le_of_mem_dropWhile_one hl_le hl_pos hx
    have hds_pos : ∀ d ∈ ds, 1 ≤ d := by
      intro d hd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      have := htail_ge2 x hx; omega
    have hsort : (prefixSums (m + 1) ds).toFinset.sort (· ≤ ·) = prefixSums (m + 1) ds :=
      sort_toFinset_prefixSums (m + 1) hds_pos
    have hmap_fwd : ds.map (· + 1) = tail := by
      simp only [ds, List.map_map, Function.comp_def]
      refine map_id_of_forall _ tail fun x hx ↦ ?_
      have := htail_ge2 x hx; omega
    have hds_len : ds.length = tail.length := List.length_map (f := (· - 1))
    have hl_decomp : l = List.replicate (m - ds.length) 1 ++ ds.map (· + 1) := by
      rw [hmap_fwd, hds_len]
      simpa [hl_len, tail] using eq_replicate_one_append_of_pairwise_le hl_le hl_pos
    have hfilt : (↑l : Multiset ℕ).filter (· ≠ 0) = ↑l := by
      rw [Multiset.filter_eq_self]
      intro x hx
      have := hl_pos x (Multiset.mem_coe.mp hx); omega
    have hb_val : (backwardSet hm hmn ⟨p, hpMem⟩).1 = (prefixSums (m + 1) ds).toFinset := rfl
    dsimp only [forwardPart]
    rw [Nat.Partition.ofSums_parts, hb_val, hsort, consecutiveDiffs_prefixSums, ← hl_decomp, hfilt]
    exact Multiset.sort_eq p.parts (· ≤ ·)

/-- Bijective cardinality identity for sparse Schreier sets with fixed minimum and maximum:
for $1 \le n$ and $m \le n - 1$, $|\mathcal{F}_{n, m+1}| = p(n - 1, m)$. -/
theorem card_schreierSparseMaxMinFinset {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1) :
    (schreierSparseMaxMinFinset n (m + 1)).card = (partitionsExactParts (n - 1) m).card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · have h1 : schreierSparseMaxMinFinset 1 1 = {{1}} := by
        ext F
        simp only [schreierSparseMaxMinFinset_def, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, _, _, h1F, _⟩
          ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h1F⟩
          have hmem := Finset.mem_Icc.mp (hsub hx)
          omega
        · rintro rfl
          exact ⟨Finset.Subset.refl _, Finset.isSchreier_singleton_iff.mpr le_rfl,
            isSparse_of_card_le_two (by simp), Finset.mem_singleton_self 1,
            Finset.singleton_nonempty 1, Finset.min'_singleton 1⟩
      have h2 : partitionsExactParts 0 0 = {default} := by
        ext p
        simp [partitionsExactParts_def, Subsingleton.elim p default]
      rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
    · have h1 : schreierSparseMaxMinFinset n 1 = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun F hF ↦ ?_
        simp only [schreierSparseMaxMinFinset_def, Finset.mem_filter, Finset.mem_powerset] at hF
        obtain ⟨_, hSch, _, hnF, hne, hmin⟩ := hF
        have h1F : 1 ∈ F := hmin ▸ Finset.min'_mem F hne
        have h2card : 2 ≤ F.card :=
          Finset.one_lt_card.mpr ⟨1, h1F, n, hnF, by omega⟩
        have hle := hSch.card_le_min'
        omega
      have h2 : partitionsExactParts (n - 1) 0 = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
        simp only [partitionsExactParts_def, Finset.mem_filter, Finset.mem_univ, true_and,
          Multiset.card_eq_zero] at hp
        have hsum := p.parts_sum
        rw [hp, Multiset.sum_zero] at hsum
        omega
      rw [h1, h2, Finset.card_empty, Finset.card_empty]
  · rcases eq_or_lt_of_le hm with rfl | hmn
    · have heq : n - 1 + 1 = n := by omega
      rw [heq]
      have h1 : schreierSparseMaxMinFinset n n = {{n}} := by
        ext F
        simp only [schreierSparseMaxMinFinset_def, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, _, _, hnF, hne, hmin⟩
          ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx ↦ le_antisymm (Finset.mem_Icc.mp (hsub hx)).2 ?_, fun hx ↦ hx ▸ hnF⟩
          exact hmin ▸ Finset.min'_le F x hx
        · rintro rfl
          refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩),
            Finset.isSchreier_singleton_iff.mpr hn, isSparse_of_card_le_two (by simp),
            Finset.mem_singleton_self n, Finset.singleton_nonempty n, Finset.min'_singleton n⟩
      let pOnes : (n - 1).Partition :=
        ⟨Multiset.replicate (n - 1) 1, fun hi ↦ by
          rw [Multiset.eq_of_mem_replicate hi]; exact Nat.one_pos, by simp⟩
      have h2 : partitionsExactParts (n - 1) (n - 1) = {pOnes} := by
        ext p
        simp only [partitionsExactParts_def, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro hcard
          apply Nat.Partition.ext
          rw [Multiset.eq_replicate]
          refine ⟨hcard, fun x hx ↦ ?_⟩
          have hx1 : 1 ≤ x := p.parts_pos hx
          by_contra hx_ne
          have hx2 : 2 ≤ x := by omega
          have hsum_gt : p.parts.card < p.parts.sum := by
            obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hx
            rw [hs, Multiset.card_cons, Multiset.sum_cons]
            have hs_le : s.card ≤ s.sum := multiset_card_le_sum_of_one_le s fun y hy ↦
              p.parts_pos (hs ▸ Multiset.mem_cons_of_mem hy)
            omega
          have hsum := p.parts_sum
          omega
        · rintro rfl
          simp [pOnes]
      rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
    · simp only [← Fintype.card_coe]
      exact Fintype.card_congr
        (schreierSparseMaxMinEquivPartitionsExactParts hm_pos (by omega))

/-! ### 4. Total count of sparse Schreier sets with maximum $n$: $|\mathcal{F}_n| = p(n - 1)$ -/

/-- Bijective cardinality identity for sparse Schreier sets with maximum $n$:
for $1 \le n$, $|\mathcal{F}_n| = p(n - 1)$. -/
theorem card_schreierSparseMaxFinset {n : ℕ} (hn : 1 ≤ n) :
    (schreierSparseMaxFinset n).card = Fintype.card (n - 1).Partition := by
  have h1 : schreierSparseMaxFinset n =
      (Finset.range n).biUnion fun m ↦ schreierSparseMaxMinFinset n (m + 1) := by
    ext F
    simp only [schreierSparseMaxFinset_def, schreierSparseMaxMinFinset_def, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hSch, hSp, hnF⟩
      have hne : F.Nonempty := ⟨n, hnF⟩
      have hmin1 : 1 ≤ F.min' hne := hSch.one_le_of_mem (Finset.min'_mem F hne)
      have hminn : F.min' hne ≤ n := (Finset.mem_Icc.mp (hsub (Finset.min'_mem F hne))).2
      refine ⟨F.min' hne - 1, by omega, hsub, hSch, hSp, hnF, hne, by omega⟩
    · rintro ⟨_, _, hsub, hSch, hSp, hnF, _⟩
      exact ⟨hsub, hSch, hSp, hnF⟩
  have hdisj1 : (Finset.range n : Set ℕ).PairwiseDisjoint
      fun m ↦ schreierSparseMaxMinFinset n (m + 1) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun F hFa hFb ↦ ?_
    simp only [schreierSparseMaxMinFinset_def, Finset.mem_filter] at hFa hFb
    obtain ⟨_, _, _, _, hne₁, hmin₁⟩ := hFa
    obtain ⟨_, _, _, _, hne₂, hmin₂⟩ := hFb
    omega
  have h2 : (Finset.univ : Finset (n - 1).Partition) =
      (Finset.range n).biUnion fun m ↦ partitionsExactParts (n - 1) m := by
    ext p
    simp only [Finset.mem_univ, partitionsExactParts_def, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_filter, true_and, true_iff]
    refine ⟨p.parts.card, ?_, rfl⟩
    have hcard_le : p.parts.card ≤ p.parts.sum :=
      multiset_card_le_sum_of_one_le p.parts fun x hx ↦ p.parts_pos hx
    rw [p.parts_sum] at hcard_le
    omega
  have hdisj2 : (Finset.range n : Set ℕ).PairwiseDisjoint
      fun m ↦ partitionsExactParts (n - 1) m := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun p hpa hpb ↦ ?_
    simp only [partitionsExactParts_def, Finset.mem_filter] at hpa hpb
    omega
  rw [h1, Finset.card_biUnion hdisj1, ← Finset.card_univ, h2, Finset.card_biUnion hdisj2]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  exact card_schreierSparseMaxMinFinset hn (by omega)

end Papers.arxiv_2311_01926
