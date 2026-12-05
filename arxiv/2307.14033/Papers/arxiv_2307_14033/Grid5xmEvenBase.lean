module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jaka Hedžet and Michael A. Henning, "$3$-Neighbor bootstrap percolation on grids",
   arXiv:2307.14033v1 (2023-07-26), https://arxiv.org/abs/2307.14033. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_14033.Prelim
public import Papers.arxiv_2307_14033.Grid5xmConstructions
public import Papers.arxiv_2307_14033.Grid5xmLower

/-!
# $3$-Neighbor Bootstrap Percolation in $5 \times m$ Grids: Even-$m$ Helpers and Subclaim 9.1

Develops column-cardinality helpers, three-part chain arguments, end-column structure, and
Subclaim 9.1 for even $m \ge 5$ (`arXiv:2307.14033v1`, Section 3.2).

## Main declarations

- `Papers.arxiv_2307_14033.grid5_subclaim9_1`: Subclaim 9.1.

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  - `\label{c:claim9.1}`: `Papers.arxiv_2307_14033.grid5_subclaim9_1`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 1. Column & Path Helpers for Even `m` -/

section Grid5xmEvenBase

lemma col_eq_two_mem_iff {m : ℕ} {S : Finset (Fin 5 × Fin m)} {j : ℕ} (hj : j < m)
    (hcard : gridColCard S j = 2) {r₁ r₂ : Fin 5} (hne : r₁ ≠ r₂)
    (hr₁ : (r₁, ⟨j, hj⟩) ∈ S) (hr₂ : (r₂, ⟨j, hj⟩) ∈ S) :
    ∀ r : Fin 5, (r, ⟨j, hj⟩) ∈ S ↔ r = r₁ ∨ r = r₂ := by
  have hsub : ({(r₁, ⟨j, hj⟩), (r₂, ⟨j, hj⟩)} : Finset (Fin 5 × Fin m)) ⊆
      S ∩ gridColFinset ⟨j, hj⟩ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hr₁, hr₂]
  have hcard2 : ({(r₁, ⟨j, hj⟩), (r₂, ⟨j, hj⟩)} : Finset (Fin 5 × Fin m)).card = 2 :=
    Finset.card_pair fun h ↦ hne (congrArg Prod.fst h)
  have hcol : (S ∩ gridColFinset ⟨j, hj⟩).card = 2 := by
    rw [← gridColCard_lt _ hj]; exact hcard
  have heq : ({(r₁, ⟨j, hj⟩), (r₂, ⟨j, hj⟩)} : Finset (Fin 5 × Fin m)) =
      S ∩ gridColFinset ⟨j, hj⟩ :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  intro r
  have hmem := Finset.ext_iff.mp heq (r, ⟨j, hj⟩)
  simpa [Prod.ext_iff] using hmem.symm

lemma not_three_in_col_of_eq_two {m : ℕ} {S : Finset (Fin 5 × Fin m)} {j : ℕ} (hj : j < m)
    (hcard : gridColCard S j = 2) {r₁ r₂ r₃ : Fin 5}
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hr₁ : (r₁, ⟨j, hj⟩) ∈ S) (hr₂ : (r₂, ⟨j, hj⟩) ∈ S) (hr₃ : (r₃, ⟨j, hj⟩) ∈ S) :
    False := by
  have hiff := col_eq_two_mem_iff hj hcard h12 hr₁ hr₂ r₃
  rcases hiff.mp hr₃ with rfl | rfl
  · exact h13 rfl
  · exact h23 rfl

private lemma col_eq_three_mem_iff {m : ℕ} {S : Finset (Fin 5 × Fin m)} {j : ℕ} (hj : j < m)
    (hcard : gridColCard S j = 3)
    (ha : (0, ⟨j, hj⟩) ∈ S) (hc : (2, ⟨j, hj⟩) ∈ S) (he : (4, ⟨j, hj⟩) ∈ S) :
    (1, ⟨j, hj⟩) ∉ S ∧ (3, ⟨j, hj⟩) ∉ S := by
  have hsub : ({(0, ⟨j, hj⟩), (2, ⟨j, hj⟩), (4, ⟨j, hj⟩)} : Finset (Fin 5 × Fin m)) ⊆
      S ∩ gridColFinset ⟨j, hj⟩ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [ha, hc, he]
  have hcard3 : ({(0, ⟨j, hj⟩), (2, ⟨j, hj⟩), (4, ⟨j, hj⟩)} :
      Finset (Fin 5 × Fin m)).card = 3 := by simp [Prod.ext_iff]
  have hcol : (S ∩ gridColFinset ⟨j, hj⟩).card = 3 := by
    rw [← gridColCard_lt _ hj]; exact hcard
  have heq : ({(0, ⟨j, hj⟩), (2, ⟨j, hj⟩), (4, ⟨j, hj⟩)} : Finset (Fin 5 × Fin m)) =
      S ∩ gridColFinset ⟨j, hj⟩ :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨fun h1 ↦ ?_, fun h3 ↦ ?_⟩
  · have hmem := (Finset.ext_iff.mp heq (1, ⟨j, hj⟩)).mpr (by simp [h1])
    simp [Prod.ext_iff] at hmem
  · have hmem := (Finset.ext_iff.mp heq (3, ⟨j, hj⟩)).mpr (by simp [h3])
    simp [Prod.ext_iff] at hmem

private lemma col_even_card_split {m : ℕ} (hm : 5 ≤ m) (heven : Even m)
    (S : Finset (Fin 5 × Fin m)) :
    S.card = gridColCard S 0 +
      (∑ t ∈ Finset.range (m / 2 - 1),
        (gridColCard S (1 + 2 * t) + gridColCard S (1 + 2 * t + 1))) +
      gridColCard S (m - 1) := by
  rcases heven with ⟨k, rfl⟩
  have hk3 : 3 ≤ k := by omega
  have hm_eq : (k + k) / 2 = k := by omega
  rw [card_eq_sum_Ico_gridColCard, hm_eq]
  have hsplit1 : Finset.Ico 0 (k + k) = ({0} ∪ Finset.Ico 1 (k + k - 1)) ∪ {k + k - 1} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
  have hd1 : Disjoint {0} (Finset.Ico 1 (k + k - 1)) := by simp
  have hd2 : Disjoint ({0} ∪ Finset.Ico 1 (k + k - 1)) {k + k - 1} := by
    simp only [Finset.disjoint_singleton_right, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_Ico]
    omega
  rw [hsplit1, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
    Finset.sum_singleton]
  have hm1 : k + k - 1 = 1 + 2 * (k - 1) := by omega
  rw [hm1, sum_Ico_pair_blocks]

private lemma col_even_inner_ge {m : ℕ} (hm : 5 ≤ m) (heven : Even m)
    {S : Finset (Fin 5 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m))) :
    gridColCard S 0 + gridColCard S 1 + 4 * (m / 2 - 2) +
      gridColCard S (m - 2) + gridColCard S (m - 1) ≤ S.card := by
  rcases heven with ⟨k, rfl⟩
  have hk3 : 3 ≤ k := by omega
  have hdv : (k + k) / 2 - 2 = k - 2 := by omega
  rw [card_eq_sum_Ico_gridColCard, hdv]
  have hI : Finset.Ico 0 (k + k) =
      (({0} ∪ {1}) ∪ Finset.Ico 2 (k + k - 2)) ∪ ({k + k - 2} ∪ {k + k - 1}) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
  have hd_01 : Disjoint ({0} : Finset ℕ) {1} := by simp
  have hd_m21 : Disjoint ({k + k - 2} : Finset ℕ) {k + k - 1} := by simp; omega
  have hd_l : Disjoint ({0} ∪ {1}) (Finset.Ico 2 (k + k - 2)) := by
    simp only [Finset.disjoint_union_left, Finset.disjoint_singleton_left, Finset.mem_Ico]
    omega
  have hd_r : Disjoint (({0} ∪ {1}) ∪ Finset.Ico 2 (k + k - 2))
      ({k + k - 2} ∪ {k + k - 1}) := by
    simp only [Finset.disjoint_union_right, Finset.disjoint_singleton_right,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_union hd_r, Finset.sum_union hd_l, Finset.sum_union hd_01,
    Finset.sum_union hd_m21, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton, Finset.sum_singleton]
  have hm2 : k + k - 2 = 2 + 2 * (k - 2) := by omega
  rw [hm2, sum_Ico_pair_blocks]
  have hmid : 4 * (k - 2) ≤ ∑ t ∈ Finset.range (k - 2),
      (gridColCard S (2 + 2 * t) + gridColCard S (2 + 2 * t + 1)) := by
    calc 4 * (k - 2) = ∑ _t ∈ Finset.range (k - 2), 4 := by simp [Nat.mul_comm]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        have hS' : IsPercolatingSet (pathGraph 5 □ pathGraph (k + k)) 3 (S : Set _) := by
          rw [← rectGridGraph_eq_boxProd]; exact hS
        exact grid5_claim6 hS' (by omega)
  omega

private lemma sum_ge_eq_of_eq {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hle : ∀ x ∈ s, g x ≤ f x) (heq : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x) :
    ∀ x ∈ s, f x = g x := by
  classical
  intro x hx
  have hrest : ∑ y ∈ s.erase x, g y ≤ ∑ y ∈ s.erase x, f y :=
    Finset.sum_le_sum fun y hy ↦ hle y (Finset.mem_of_mem_erase hy)
  have hfx := Finset.add_sum_erase s f hx
  have hgx := Finset.add_sum_erase s g hx
  have hle_x := hle x hx
  omega

private def row2Path (m a b : ℕ) (hm : 0 < m) : List (Fin 5 × Fin m) :=
  (List.range (b + 1 - a)).map fun t ↦ (2, ⟨min (a + t) (m - 1), by omega⟩)

lemma exists_mem_chain_three_parts {m : ℕ} {S : Finset (Fin 5 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set _))
    (P Q : List (Fin 5 × Fin m)) (a b : ℕ) (hab : a ≤ b) (hb : b < m)
    (hP_len : 1 ≤ P.length) (hQ_len : 1 ≤ Q.length)
    (hP_nd : P.Nodup) (hQ_nd : Q.Nodup)
    (hP_ch : P.IsChain (rectGridGraph 5 m).Adj) (hQ_ch : Q.IsChain (rectGridGraph 5 m).Adj)
    (hP_r : ∀ p ∈ P, p.1 ≠ 2) (hQ_r : ∀ q ∈ Q, q.1 ≠ 2) (hPQ_disj : List.Disjoint P Q)
    (hPa : (rectGridGraph 5 m).Adj
      (P.getLast (List.ne_nil_of_length_pos (by omega))) (2, ⟨a, by omega⟩))
    (hbQ : (rectGridGraph 5 m).Adj
      (2, ⟨b, hb⟩) (Q.head (List.ne_nil_of_length_pos (by omega))))
    (hhead : isGridBoundary (P.head (List.ne_nil_of_length_pos (by omega))))
    (hlast : isGridBoundary (Q.getLast (List.ne_nil_of_length_pos (by omega)))) :
    (∃ p ∈ P, p ∈ S) ∨
      (∃ t : ℕ, a ≤ t ∧ t ≤ b ∧ ∃ ht : t < m, (2, ⟨t, ht⟩) ∈ S) ∨
      (∃ q ∈ Q, q ∈ S) := by
  have hm : 0 < m := by omega
  let R := row2Path m a b hm
  have hR_len : 1 ≤ R.length := by dsimp [R, row2Path]; simp; omega
  have hR_nd : R.Nodup := by
    dsimp [R, row2Path]
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro x hx y hy hxy
    simp only [List.mem_range] at hx hy
    have hv := congrArg (fun p ↦ p.2.val) hxy
    dsimp at hv
    omega
  have hR_ch : R.IsChain (rectGridGraph 5 m).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [R, row2Path, List.length_map, List.length_range] at hi
    simp only [R, row2Path, List.getElem_map, List.getElem_range]
    exact rectGrid_adj_col 2 (Or.inl (by dsimp; omega))
  have hR_r : ∀ r ∈ R, r.1 = 2 := by
    intro r hr; simp only [R, row2Path, List.mem_map] at hr
    rcases hr with ⟨t, _, rfl⟩; rfl
  have hPR_disj : List.Disjoint P R := fun x hxP hxR ↦ hP_r x hxP (hR_r x hxR)
  have hRQ_disj : List.Disjoint R Q := fun x hxR hxQ ↦ hQ_r x hxQ (hR_r x hxR)
  let L := P ++ R ++ Q
  have hL_len : 2 ≤ L.length := by simp [L]; omega
  have hL_nd : L.Nodup := by
    refine List.Nodup.append (List.Nodup.append hP_nd hR_nd hPR_disj) hQ_nd ?_
    intro x hxPR hxQ
    rcases List.mem_append.mp hxPR with hxP | hxR
    · exact hPQ_disj hxP hxQ
    · exact hRQ_disj hxR hxQ
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  have hR_hd : R.head? = some ((2 : Fin 5), (⟨a, by omega⟩ : Fin m)) := by
    dsimp [R, row2Path]
    rw [hsub, List.range_succ_eq_map, List.map_cons, List.head?_cons]
    congr 2; exact Fin.ext (by dsimp; omega)
  have hR_lt : R.getLast? = some ((2 : Fin 5), (⟨b, hb⟩ : Fin m)) := by
    have hRne : R ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.getLast?_eq_some_getLast hRne, List.getLast_eq_getElem]
    simp only [R, row2Path, List.length_map, List.length_range, List.getElem_map,
      List.getElem_range]
    congr 2; exact Fin.ext (by dsimp; omega)
  have hPR_ch : (P ++ R).IsChain (rectGridGraph 5 m).Adj := by
    refine List.IsChain.append hP_ch hR_ch fun x hx y hy ↦ ?_
    have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.getLast?_eq_some_getLast hPne, Option.mem_some_iff] at hx
    rw [hR_hd, Option.mem_some_iff] at hy
    subst hx hy
    exact hPa
  have hL_ch : L.IsChain (rectGridGraph 5 m).Adj := by
    refine List.IsChain.append hPR_ch hQ_ch fun x hx y hy ↦ ?_
    have hRne : R ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.getLast?_append_of_ne_nil P hRne, hR_lt, Option.mem_some_iff] at hx
    have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.head?_eq_some_head hQne, Option.mem_some_iff] at hy
    subst hx hy
    exact hbQ
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL_hd : L.head (List.ne_nil_of_length_pos (by omega)) = P.head hPne := by
    have hPRne : P ++ R ≠ [] := List.append_ne_nil_of_left_ne_nil hPne R
    dsimp only [L]
    rw [List.head_append_left hPRne, List.head_append_left hPne]
  have hL_lt : L.getLast (List.ne_nil_of_length_pos (by omega)) = Q.getLast hQne :=
    List.getLast_append_right hQne
  obtain ⟨x, hxL, hxS⟩ := exists_mem_of_isPercolatingSet_three_of_chain L hL_len hL_nd hL_ch
    (by rw [hL_hd]; exact hhead) (by rw [hL_lt]; exact hlast) hS
  simp only [L, List.mem_append] at hxL
  rcases hxL with (hxP | hxR) | hxQ
  · exact Or.inl ⟨x, hxP, hxS⟩
  · simp only [R, row2Path, List.mem_map, List.mem_range] at hxR
    rcases hxR with ⟨t, ht, rfl⟩
    refine Or.inr (Or.inl ⟨a + t, by omega, by omega, by omega, ?_⟩)
    convert hxS using 2
    exact Fin.ext (by dsimp; omega)
  · exact Or.inr (Or.inr ⟨x, hxQ, hxS⟩)

lemma sq_next_mem {m : ℕ} {S : Finset (Fin 5 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set _))
    {r₀ r₁ : Fin 5} (hr : r₀.val + 1 = r₁.val) {j : ℕ} (hj : j + 1 < m)
    (h0 : (r₀, ⟨j, by omega⟩) ∉ S) (h1 : (r₁, ⟨j, by omega⟩) ∉ S) :
    (r₀, ⟨j + 1, hj⟩) ∈ S ∨ (r₁, ⟨j + 1, hj⟩) ∈ S := by
  have hrlt : r₀.val + 1 < 5 := hr ▸ r₁.isLt
  rcases exists_mem_square_of_isPercolatingSet r₀.val j hrlt hj hS with h | h | h | h
  · exact (h0 (by convert h using 2)).elim
  · exact (h1 (by convert h using 2; exact Fin.ext hr.symm)).elim
  · exact Or.inl (by convert h using 2)
  · exact Or.inr (by convert h using 2; exact Fin.ext hr.symm)

lemma grid5_claim9_col0_last {m : ℕ} (hm : 5 ≤ m) (heven : Even m)
    {S : Finset (Fin 5 × Fin m)}
    (hS : IsMinPercolatingSet (pathGraph 5 □ pathGraph m) 3 (S : Set (Fin 5 × Fin m)))
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 5 × Fin m)))
    (hcard : S.card = 2 * m + 2) :
    (0, ⟨0, by omega⟩) ∈ S ∧ (2, ⟨0, by omega⟩) ∈ S ∧ (4, ⟨0, by omega⟩) ∈ S ∧
      (1, ⟨0, by omega⟩) ∉ S ∧ (3, ⟨0, by omega⟩) ∉ S ∧
      (0, ⟨m - 1, by omega⟩) ∈ S ∧ (2, ⟨m - 1, by omega⟩) ∈ S ∧ (4, ⟨m - 1, by omega⟩) ∈ S ∧
      (1, ⟨m - 1, by omega⟩) ∉ S ∧ (3, ⟨m - 1, by omega⟩) ∉ S := by
  have hm6 : 6 ≤ m := by rcases heven with ⟨k, rfl⟩; omega
  have hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hS.isPercolatingSet
  have hsplit := col_even_card_split hm heven S
  have ha := grid5_claim5a hm hS hno
  have hb := grid5_claim5b hm hS hno
  have hsum_ge : 4 * (m / 2 - 1) ≤ ∑ t ∈ Finset.range (m / 2 - 1),
      (gridColCard S (1 + 2 * t) + gridColCard S (1 + 2 * t + 1)) := by
    calc 4 * (m / 2 - 1) = ∑ _t ∈ Finset.range (m / 2 - 1), 4 := by simp [Nat.mul_comm]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [Finset.mem_range] at ht
        exact grid5_claim6 hS.isPercolatingSet (by rcases heven with ⟨k, rfl⟩; omega)
  have h2m_eq : 3 + 4 * (m / 2 - 1) + 3 = 2 * m + 2 := by rcases heven with ⟨k, rfl⟩; omega
  have h0_eq : gridColCard S 0 = 3 := by omega
  have hm1_eq : gridColCard S (m - 1) = 3 := by omega
  obtain ⟨ha0, he0, _, hnoc⟩ := col0_five_structure (by omega) hS' hno
  have hc0 : (2, ⟨0, by omega⟩) ∈ S := by
    by_contra hnc0
    obtain ⟨hb0, hd0⟩ := hnoc hnc0
    have hsub0 : ({(0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩), (3, ⟨0, by omega⟩),
        (4, ⟨0, by omega⟩)} : Finset (Fin 5 × Fin m)) ⊆ S ∩ gridColFinset ⟨0, by omega⟩ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [ha0, hb0, hd0, he0]
    have h4 : 4 ≤ gridColCard S 0 := by
      rw [gridColCard_lt _ (by omega)]
      have hcard4 : ({(0, (⟨0, by omega⟩ : Fin m)), (1, ⟨0, by omega⟩), (3, ⟨0, by omega⟩),
          (4, ⟨0, by omega⟩)} : Finset (Fin 5 × Fin m)).card = 4 := by simp [Prod.ext_iff]
      exact hcard4 ▸ Finset.card_le_card hsub0
    omega
  obtain ⟨hb0, hd0⟩ := col_eq_three_mem_iff (by omega) h0_eq ha0 hc0 he0
  let Srev := S.image (rectGridRevColIso 5 m)
  have hSrev_perc : IsPercolatingSet (rectGridGraph 5 m) 3 (Srev : Set _) := by
    rw [Finset.coe_image]
    exact (PaperLib.SimpleGraph.Iso.isPercolatingSet_image_iff
      (rectGridRevColIso 5 m) 3 (S : Set _)).mpr hS'
  have hSrev_no : NoThreeConsecNonCornerBoundary (Srev : Set (Fin 5 × Fin m)) := by
    rw [Finset.coe_image]; exact noThreeConsecNonCornerBoundary_image_revCol hno
  obtain ⟨ha_r, he_r, _, hnoc_r⟩ := col0_five_structure (by omega) hSrev_perc hSrev_no
  have h0_rev : gridColCard Srev 0 = 3 := by
    rw [gridColCard_image_revCol S (by omega)]; exact hm1_eq
  have hc_r : (2, ⟨0, by omega⟩) ∈ Srev := by
    by_contra hnc_r
    obtain ⟨hb_r, hd_r⟩ := hnoc_r hnc_r
    have hsub0 : ({(0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩), (3, ⟨0, by omega⟩),
        (4, ⟨0, by omega⟩)} : Finset (Fin 5 × Fin m)) ⊆
        Srev ∩ gridColFinset ⟨0, by omega⟩ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [ha_r, hb_r, hd_r, he_r]
    have h4 : 4 ≤ gridColCard Srev 0 := by
      rw [gridColCard_lt _ (by omega)]
      have hcard4 : ({(0, (⟨0, by omega⟩ : Fin m)), (1, ⟨0, by omega⟩), (3, ⟨0, by omega⟩),
          (4, ⟨0, by omega⟩)} : Finset (Fin 5 × Fin m)).card = 4 := by simp [Prod.ext_iff]
      exact hcard4 ▸ Finset.card_le_card hsub0
    omega
  have hmem_rev : ∀ r : Fin 5, (r, ⟨0, by omega⟩) ∈ Srev ↔ (r, ⟨m - 1, by omega⟩) ∈ S := by
    intro r
    simp only [Srev, Finset.mem_image, rectGridRevColIso_apply]
    constructor
    · rintro ⟨⟨r', c'⟩, hm', hprod⟩
      obtain ⟨rfl, hc'⟩ := Prod.mk.inj hprod
      have hv := congrArg Fin.val hc'
      rw [Fin.val_rev] at hv
      have hceq : c' = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp at hv ⊢; omega)
      exact hceq ▸ hm'
    · intro hm'
      refine ⟨(r, ⟨m - 1, by omega⟩), hm', Prod.ext rfl (Fin.ext ?_)⟩
      rw [Fin.val_rev]; dsimp; omega
  have ham : (0, ⟨m - 1, by omega⟩) ∈ S := (hmem_rev 0).mp ha_r
  have hcm : (2, ⟨m - 1, by omega⟩) ∈ S := (hmem_rev 2).mp hc_r
  have hem : (4, ⟨m - 1, by omega⟩) ∈ S := (hmem_rev 4).mp he_r
  obtain ⟨hbm, hdm⟩ := col_eq_three_mem_iff (by omega) hm1_eq ham hcm hem
  exact ⟨ha0, hc0, he0, hb0, hd0, ham, hcm, hem, hbm, hdm⟩

end Grid5xmEvenBase

/-! ### 2. Subclaims 9.1 and 9.2 -/

section Grid5xmSubclaims

/-- For even `5 ≤ m`, if `S` is a minimum $3$-percolating finset of `pathGraph 5 □ pathGraph m`
satisfying `NoThreeConsecNonCornerBoundary` and `S.card = 2 * m + 2`, then every interior column
`1 ≤ j` (`j + 1 < m`) has `gridColCard S j = 2`. -/
theorem grid5_subclaim9_1 {m : ℕ} (hm : 5 ≤ m) (heven : Even m) {S : Finset (Fin 5 × Fin m)}
    (hS : IsMinPercolatingSet (pathGraph 5 □ pathGraph m) 3 (S : Set (Fin 5 × Fin m)))
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 5 × Fin m)))
    (hcard : S.card = 2 * m + 2) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < m) :
    gridColCard S j = 2 := by
  have hm6 : 6 ≤ m := by rcases heven with ⟨k, rfl⟩; omega
  have ha := grid5_claim5a hm hS hno
  have hb := grid5_claim5b hm hS hno
  have hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hS.isPercolatingSet
  have hsplit := col_even_card_split hm heven S
  have hpair_ge : ∀ t ∈ Finset.range (m / 2 - 1),
      4 ≤ gridColCard S (1 + 2 * t) + gridColCard S (1 + 2 * t + 1) := by
    intro t ht
    rw [Finset.mem_range] at ht
    exact grid5_claim6 hS.isPercolatingSet (by rcases heven with ⟨k, rfl⟩; omega)
  have hsum_ge : 4 * (m / 2 - 1) ≤ ∑ t ∈ Finset.range (m / 2 - 1),
      (gridColCard S (1 + 2 * t) + gridColCard S (1 + 2 * t + 1)) := by
    calc 4 * (m / 2 - 1) = ∑ _t ∈ Finset.range (m / 2 - 1), 4 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum hpair_ge
  have h2m_eq : 3 + 4 * (m / 2 - 1) + 3 = 2 * m + 2 := by rcases heven with ⟨k, rfl⟩; omega
  have h0_eq : gridColCard S 0 = 3 := by omega
  have hm1_eq : gridColCard S (m - 1) = 3 := by omega
  have hsum_eq : ∑ t ∈ Finset.range (m / 2 - 1),
      (gridColCard S (1 + 2 * t) + gridColCard S (1 + 2 * t + 1)) ≤ 4 * (m / 2 - 1) := by omega
  have hpair_eq : ∀ t : ℕ, 1 + 2 * t + 1 < m - 1 →
      gridColCard S (1 + 2 * t) + gridColCard S (1 + 2 * t + 1) = 4 := by
    intro t ht
    have hmem : t ∈ Finset.range (m / 2 - 1) := Finset.mem_range.mpr (by omega)
    exact sum_ge_eq_of_eq (Finset.range (m / 2 - 1))
      (fun u ↦ gridColCard S (1 + 2 * u) + gridColCard S (1 + 2 * u + 1)) (fun _ ↦ 4)
      hpair_ge (by simpa [Nat.mul_comm] using hsum_eq) t hmem
  have hinner_le := col_even_inner_ge hm heven hS'
  have h2m_in : 3 + 2 + 4 * (m / 2 - 2) + 2 + 3 = 2 * m + 2 := by
    rcases heven with ⟨k, rfl⟩; omega
  have hcol1_eq : gridColCard S 1 = 2 := by omega
  have hcolm2_eq : gridColCard S (m - 2) = 2 := by omega
  by_contra hne
  have hex : ∃ k : ℕ, 1 ≤ k ∧ k + 1 < m ∧ gridColCard S k ≠ 2 := ⟨j, hj1, hj2, hne⟩
  let k₀ := Nat.find hex
  have hk₀_spec : 1 ≤ k₀ ∧ k₀ + 1 < m ∧ gridColCard S k₀ ≠ 2 := Nat.find_spec hex
  have hk₀_min : ∀ t < k₀, ¬ (1 ≤ t ∧ t + 1 < m ∧ gridColCard S t ≠ 2) :=
    fun t ht ↦ Nat.find_min hex ht
  have hk₀_ge2 : 2 ≤ k₀ := by
    by_contra hlt
    have hk1 : k₀ = 1 := by omega
    rw [hk1] at hk₀_spec
    exact hk₀_spec.2.2 hcol1_eq
  have hk₀_prev : gridColCard S (k₀ - 1) = 2 := by
    by_contra hne_p
    exact hk₀_min (k₀ - 1) (by omega) ⟨by omega, by omega, hne_p⟩
  have hk₀_ge3 : 3 ≤ gridColCard S k₀ := by
    have hp := grid5_claim6 hS.isPercolatingSet (j := k₀ - 1) (by omega)
    have hk_eq : k₀ - 1 + 1 = k₀ := by omega
    rw [hk_eq] at hp
    omega
  have hk₀_odd : k₀ % 2 = 1 := by
    by_contra hev0
    have hev_k : k₀ % 2 = 0 := by omega
    have hpeq : gridColCard S (k₀ - 1) + gridColCard S k₀ = 4 := by
      convert hpair_eq ((k₀ - 2) / 2) (by omega) using 2 <;> congr 1 <;> omega
    omega
  have hm_even : m % 2 = 0 := by rcases heven with ⟨k, rfl⟩; omega
  have hstep : ∀ u : ℕ, k₀ + 2 * u + 1 < m - 1 →
      3 ≤ gridColCard S (k₀ + 2 * u) ∧ gridColCard S (k₀ + 2 * u + 1) ≤ 1 := by
    intro u
    induction u with
    | zero =>
      intro hu
      have hp : gridColCard S k₀ + gridColCard S (k₀ + 1) = 4 := by
        convert hpair_eq ((k₀ - 1) / 2) (by omega) using 2 <;> congr 1 <;> omega
      exact ⟨by simpa using hk₀_ge3, by simpa using (by omega : gridColCard S (k₀ + 1) ≤ 1)⟩
    | succ u ih =>
      intro hu
      obtain ⟨_, hprev⟩ := ih (by omega)
      have hp1 := grid5_claim6 hS.isPercolatingSet (j := k₀ + 2 * u + 1) (by omega)
      have h3' : 3 ≤ gridColCard S (k₀ + 2 * (u + 1)) := by
        have hsum_eq' : (k₀ + 2 * u + 1) + 1 = k₀ + 2 * (u + 1) := by omega
        rw [hsum_eq'] at hp1
        omega
      have hp2 : gridColCard S (k₀ + 2 * (u + 1)) + gridColCard S (k₀ + 2 * (u + 1) + 1) = 4 := by
        convert hpair_eq ((k₀ + 2 * (u + 1) - 1) / 2) (by omega) using 2 <;> congr 1 <;> omega
      exact ⟨h3', by omega⟩
  have hm2_le : k₀ ≤ m - 2 := by omega
  by_cases hm2_eq : k₀ = m - 2
  · omega
  · have hu : k₀ + 2 * ((m - 3 - k₀) / 2) + 1 = m - 2 := by omega
    have hcontra := (hstep ((m - 3 - k₀) / 2) (by omega)).2
    rw [hu] at hcontra
    omega

end Grid5xmSubclaims

end Papers.arxiv_2307_14033
