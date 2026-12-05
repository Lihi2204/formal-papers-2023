module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jaka Hedžet and Michael A. Henning, "$3$-Neighbor bootstrap percolation on grids",
   arXiv:2307.14033v1 (2023-07-26), https://arxiv.org/abs/2307.14033. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_14033.Prelim

/-!
# $3$-Neighbor Bootstrap Percolation in $4 \times m$ Grids: Claim 11(a)–(c) and Helpers

Formalizes Claim 11(a)–(c) and the $3$-column case-analysis helpers for
$P_4 \mathbin{\square} P_m$ (`arXiv:2307.14033v1`, Section 3.3 `\label{S:4xm}`).

## Main declarations

- `Papers.arxiv_2307_14033.grid4_claim11a`, `Papers.arxiv_2307_14033.grid4_claim11b_repaired`,
  `Papers.arxiv_2307_14033.grid4_claim11c`: Claim 11(a)–(c).

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  - `\label{c:claim11}`(a)–(c): `Papers.arxiv_2307_14033.grid4_claim11a`,
    `Papers.arxiv_2307_14033.grid4_claim11b_repaired`,
    `Papers.arxiv_2307_14033.grid4_claim11c`

## Formalization Notes

Claim 11(b) is repaired to `1 ≤ gridColCard S j`; the $P_4 \mathbin{\square} P_5$ counterexample
is proved in `Papers.arxiv_2307_14033.grid4_claim11b_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 1. Grid Helpers and Claim 11 -/

section Grid4xmClaim11

lemma mem_closure_col_4 {m : ℕ} {A : Set (Fin 4 × Fin m)}
    (r rn : Fin 4) (hrn : (r : ℕ) + 1 = rn ∨ (rn : ℕ) + 1 = r)
    {c c₁ c₂ : ℕ} (hc : c < m) (hc₁ : c₁ < m) (hc₂ : c₂ < m)
    (h1 : c₁ + 1 = c ∨ c + 1 = c₁) (h2 : c₂ + 1 = c ∨ c + 1 = c₂) (h12 : c₁ ≠ c₂)
    (hm1 : (r, ⟨c₁, hc₁⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 A)
    (hm2 : (r, ⟨c₂, hc₂⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 A)
    (hm3 : (rn, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 A) :
    (r, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 A :=
  mem_percolationClosure_of_three_neighbors
    (by
      intro h; have hv := congrArg (fun x ↦ x.2.val) h; dsimp at hv; exact h12 hv)
    (by
      intro h; have := congrArg (fun x ↦ x.1.val) h; dsimp at this
      rcases hrn with h' | h' <;> omega)
    (by
      intro h; have := congrArg (fun x ↦ x.1.val) h; dsimp at this
      rcases hrn with h' | h' <;> omega)
    (rectGrid_adj_col r (Or.symm h1))
    (rectGrid_adj_col r (Or.symm h2))
    (rectGrid_adj_row ⟨c, hc⟩ hrn)
    hm1 hm2 hm3

lemma mem_closure_row_adj_col_4 {m : ℕ} {A : Set (Fin 4 × Fin m)}
    (r r₁ r₂ : Fin 4) (h12 : r₁ ≠ r₂)
    (hr1 : (r : ℕ) + 1 = r₁ ∨ (r₁ : ℕ) + 1 = r)
    (hr2 : (r : ℕ) + 1 = r₂ ∨ (r₂ : ℕ) + 1 = r)
    {c c' : ℕ} (hc : c < m) (hc' : c' < m) (hcc : c' + 1 = c ∨ c + 1 = c')
    (hm1 : (r₁, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 A)
    (hm2 : (r₂, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 A)
    (hm3 : (r, ⟨c', hc'⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 A) :
    (r, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 A :=
  mem_percolationClosure_of_three_neighbors
    (by intro h; have := congrArg Prod.fst h; exact h12 this)
    (by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this; omega)
    (by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this; omega)
    (rectGrid_adj_row ⟨c, hc⟩ hr1)
    (rectGrid_adj_row ⟨c, hc⟩ hr2)
    (rectGrid_adj_col r (Or.symm hcc))
    hm1 hm2 hm3

private lemma exists_mem_chain_shift_4 {m w : ℕ} {S : Finset (Fin 4 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 4 m) 3 (S : Set _))
    {j : ℕ} (hjw : j + w ≤ m) (L : List (Fin 4 × Fin w))
    (hlen : 2 ≤ L.length) (hnodup : L.Nodup) (hc : L.IsChain (rectGridGraph 4 w).Adj)
    (hhead : isGridBoundary ((L.head (List.ne_nil_of_length_pos (by omega))).1,
      (⟨j + (L.head (List.ne_nil_of_length_pos (by omega))).2.val,
        by have := (L.head (List.ne_nil_of_length_pos (by omega))).2.isLt; omega⟩ : Fin m)))
    (hlast : isGridBoundary ((L.getLast (List.ne_nil_of_length_pos (by omega))).1,
      (⟨j + (L.getLast (List.ne_nil_of_length_pos (by omega))).2.val,
        by have := (L.getLast (List.ne_nil_of_length_pos (by omega))).2.isLt; omega⟩ : Fin m))) :
    ∃ p ∈ L, ∃ hpm : j + p.2.val < m, (p.1, (⟨j + p.2.val, hpm⟩ : Fin m)) ∈ S := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hm_pos : 0 < m := by
    have h0 := (L.head hne).2.isLt
    omega
  let f : Fin 4 × Fin w → Fin 4 × Fin m :=
    fun p ↦ (p.1, ⟨min (j + p.2.val) (m - 1), by omega⟩)
  have hf_snd : ∀ p ∈ L, (f p).2.val = j + p.2.val := by
    intro p _; have := p.2.isLt; dsimp [f]; omega
  let L' : List (Fin 4 × Fin m) := L.map f
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg (fun p ↦ p.2.val) hab
    have ha : a.2.val < w := a.2.isLt
    have hb : b.2.val < w := b.2.isLt
    dsimp [f] at h1 h2
    exact Prod.ext h1 (Fin.ext (by omega))
  have hL'_nd : L'.Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup]
    intro a _ b _ hab
    exact hf_inj hab
  have hL'_ch : L'.IsChain (rectGridGraph 4 m).Adj := by
    have hmap : ∀ xs : List (Fin 4 × Fin w), xs.IsChain (rectGridGraph 4 w).Adj →
        (xs.map f).IsChain (rectGridGraph 4 m).Adj := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons x rest ih =>
        intro hch
        rcases rest with _ | ⟨y, ys⟩
        · simp
        · rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
          rw [List.isChain_cons_cons] at hch
          refine ⟨?_, ih hch.2⟩
          have hadj := rectGridGraph_adj_iff.mp hch.1
          rw [rectGridGraph_adj_iff]
          have hx_le := x.2.isLt
          have hy_le := y.2.isLt
          rcases hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · left; refine ⟨h1, ?_⟩; dsimp [f]; omega
          · right; refine ⟨Fin.ext ?_, h1⟩; dsimp [f]; rw [h2]
    exact hmap L hc
  have hne' : L' ≠ [] := by simp [L', hne]
  have hL'_hd : isGridBoundary (L'.head hne') := by
    have hhd : L'.head hne' = f (L.head hne) := List.head_map (by simp [hne])
    rw [hhd]
    convert hhead using 2
    exact Fin.ext (hf_snd _ (List.head_mem hne))
  have hL'_lt : isGridBoundary (L'.getLast hne') := by
    have hlt : L'.getLast hne' = f (L.getLast hne) := List.getLast_map (by simp [hne])
    rw [hlt]
    convert hlast using 2
    exact Fin.ext (hf_snd _ (List.getLast_mem hne))
  obtain ⟨x, hxL', hxS⟩ :=
    exists_mem_of_isPercolatingSet_three_of_chain L' (by simpa [L']) hL'_nd hL'_ch hL'_hd hL'_lt hS
  rw [List.mem_map] at hxL'
  rcases hxL' with ⟨p, hpL, rfl⟩
  have hpm : j + p.2.val < m := by have := p.2.isLt; omega
  refine ⟨p, hpL, hpm, ?_⟩
  convert hxS using 2
  exact Fin.ext (hf_snd p hpL).symm

private lemma gridColCard_revCol_4 {m : ℕ} (S : Finset (Fin 4 × Fin m)) {j : ℕ} (hj : j < m) :
    gridColCard (S.image (rectGridRevColIso 4 m)) j = gridColCard S (m - 1 - j) := by
  rw [gridColCard_lt _ hj, gridColCard_lt _ (by omega)]
  have himg : S.image (rectGridRevColIso 4 m) ∩ gridColFinset ⟨j, hj⟩ =
      (S ∩ gridColFinset ⟨m - 1 - j, by omega⟩).image (rectGridRevColIso 4 m) := by
    ext ⟨r, c⟩
    simp only [Finset.mem_inter, Finset.mem_image, mem_gridColFinset, rectGridRevColIso_apply]
    constructor
    · rintro ⟨⟨⟨r', c'⟩, hmem, hprod⟩, hcj⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod
      refine ⟨(r', c'), ⟨hmem, Fin.ext ?_⟩, rfl⟩
      have hval := congrArg Fin.val hcj
      rw [Fin.val_rev] at hval
      dsimp at hval ⊢
      omega
    · rintro ⟨⟨r', c'⟩, ⟨hmem, hrev⟩, hprod⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod
      refine ⟨⟨(r', c'), hmem, rfl⟩, Fin.ext ?_⟩
      have := congrArg Fin.val hrev
      dsimp at this
      simp only [Fin.val_rev]
      omega
  rw [himg, Finset.card_image_of_injective _ (rectGridRevColIso 4 m).injective]

private lemma col0_four_three_le {m : ℕ} (hm : 2 ≤ m) {S : Finset (Fin 4 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 4 m) 3 (S : Set (Fin 4 × Fin m))) :
    3 ≤ gridColCard S 0 := by
  have ha0 : (0, ⟨0, by omega⟩) ∈ S :=
    isGridCorner_mem_of_isPercolatingSet
      (by rw [isGridCorner_iff_of_two_le (by decide) hm]; simp) hS
  have hd0 : (3, ⟨0, by omega⟩) ∈ S :=
    isGridCorner_mem_of_isPercolatingSet
      (by rw [isGridCorner_iff_of_two_le (by decide) hm]; simp) hS
  have hbc : (1, ⟨0, by omega⟩) ∈ S ∨ (2, ⟨0, by omega⟩) ∈ S :=
    mem_or_mem_of_adj_boundary_of_isPercolatingSet
      (u := (1, ⟨0, by omega⟩)) (v := (2, ⟨0, by omega⟩))
      (rectGrid_adj_row _ (Or.inl rfl)) (by simp) (by simp) hS
  rw [gridColCard_lt _ (by omega)]
  rcases hbc with hb0 | hc0
  · have hsub : ({(0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩), (3, ⟨0, by omega⟩)} :
        Finset (Fin 4 × Fin m)) ⊆ S ∩ gridColFinset ⟨0, by omega⟩ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [ha0, hb0, hd0]
    have h3 : ({(0, (⟨0, by omega⟩ : Fin m)), (1, ⟨0, by omega⟩),
        (3, ⟨0, by omega⟩)} : Finset (Fin 4 × Fin m)).card = 3 := by simp [Prod.ext_iff]
    exact h3 ▸ Finset.card_le_card hsub
  · have hsub : ({(0, ⟨0, by omega⟩), (2, ⟨0, by omega⟩), (3, ⟨0, by omega⟩)} :
        Finset (Fin 4 × Fin m)) ⊆ S ∩ gridColFinset ⟨0, by omega⟩ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [ha0, hc0, hd0]
    have h3 : ({(0, (⟨0, by omega⟩ : Fin m)), (2, ⟨0, by omega⟩),
        (3, ⟨0, by omega⟩)} : Finset (Fin 4 × Fin m)).card = 3 := by simp [Prod.ext_iff]
    exact h3 ▸ Finset.card_le_card hsub

/-- For `2 ≤ m` and any $3$-percolating finset `S` of `pathGraph 4 □ pathGraph m`, both end
columns contain at least `3` vertices: `3 ≤ gridColCard S 0` and `3 ≤ gridColCard S (m - 1)`. -/
theorem grid4_claim11a {m : ℕ} (hm : 2 ≤ m) {S : Finset (Fin 4 × Fin m)}
    (hS : IsPercolatingSet (pathGraph 4 □ pathGraph m) 3 (S : Set (Fin 4 × Fin m))) :
    3 ≤ gridColCard S 0 ∧ 3 ≤ gridColCard S (m - 1) := by
  have hS' : IsPercolatingSet (rectGridGraph 4 m) 3 (S : Set (Fin 4 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hS
  refine ⟨col0_four_three_le hm hS', ?_⟩
  let S' := S.image (rectGridRevColIso 4 m)
  have hS'p : IsPercolatingSet (rectGridGraph 4 m) 3 (S' : Set (Fin 4 × Fin m)) := by
    rw [Finset.coe_image]
    exact (PaperLib.SimpleGraph.Iso.isPercolatingSet_image_iff
      (rectGridRevColIso 4 m) 3 (S : Set _)).mpr hS'
  have h3 := col0_four_three_le hm hS'p
  rw [gridColCard_revCol_4 S (by omega)] at h3
  simpa using h3

/-- For any $3$-percolating finset `S` of `pathGraph 4 □ pathGraph m` and every column `j < m`,
`1 ≤ gridColCard S j`. -/
theorem grid4_claim11b_repaired {m : ℕ} {S : Finset (Fin 4 × Fin m)}
    (hS : IsPercolatingSet (pathGraph 4 □ pathGraph m) 3 (S : Set (Fin 4 × Fin m)))
    {j : ℕ} (hj : j < m) :
    1 ≤ gridColCard S j := by
  have hS' : IsPercolatingSet (rectGridGraph 4 m) 3 (S : Set (Fin 4 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hS
  rw [gridColCard_lt _ hj]
  exact one_le_card_inter_gridColFinset (by decide) ⟨j, hj⟩ hS'

/-- For any $3$-percolating finset `S` of `pathGraph 4 □ pathGraph m` and every `j` with
`j + 1 < m`, `3 ≤ gridColCard S j + gridColCard S (j + 1)`. -/
theorem grid4_claim11c {m : ℕ} {S : Finset (Fin 4 × Fin m)}
    (hS : IsPercolatingSet (pathGraph 4 □ pathGraph m) 3 (S : Set (Fin 4 × Fin m)))
    {j : ℕ} (hj : j + 1 < m) :
    3 ≤ gridColCard S j + gridColCard S (j + 1) := by
  have hS' : IsPercolatingSet (rectGridGraph 4 m) 3 (S : Set (Fin 4 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hS
  have ha : (0, ⟨j, by omega⟩) ∈ S ∨ (0, ⟨j + 1, hj⟩) ∈ S :=
    mem_or_mem_of_adj_boundary_of_isPercolatingSet
      (u := (0, ⟨j, by omega⟩)) (v := (0, ⟨j + 1, hj⟩))
      (rectGrid_adj_col 0 (Or.inl rfl)) (by simp) (by simp) hS'
  have hd : (3, ⟨j, by omega⟩) ∈ S ∨ (3, ⟨j + 1, hj⟩) ∈ S :=
    mem_or_mem_of_adj_boundary_of_isPercolatingSet
      (u := (3, ⟨j, by omega⟩)) (v := (3, ⟨j + 1, hj⟩))
      (rectGrid_adj_col 3 (Or.inl rfl)) (by simp) (by simp) hS'
  have hsq : (1, ⟨j, by omega⟩) ∈ S ∨ (2, ⟨j, by omega⟩) ∈ S ∨
      (1, ⟨j + 1, hj⟩) ∈ S ∨ (2, ⟨j + 1, hj⟩) ∈ S := by
    rcases exists_mem_square_of_isPercolatingSet 1 j (by decide) hj hS' with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  obtain ⟨va, hvaS, hva1, hva2⟩ :
      ∃ v ∈ S, v.1 = 0 ∧ (v.2 = ⟨j, by omega⟩ ∨ v.2 = ⟨j + 1, hj⟩) := by
    rcases ha with h | h
    · exact ⟨_, h, rfl, Or.inl rfl⟩
    · exact ⟨_, h, rfl, Or.inr rfl⟩
  obtain ⟨vd, hvdS, hvd1, hvd2⟩ :
      ∃ v ∈ S, v.1 = 3 ∧ (v.2 = ⟨j, by omega⟩ ∨ v.2 = ⟨j + 1, hj⟩) := by
    rcases hd with h | h
    · exact ⟨_, h, rfl, Or.inl rfl⟩
    · exact ⟨_, h, rfl, Or.inr rfl⟩
  obtain ⟨vm, hvmS, hvm1, hvm2⟩ :
      ∃ v ∈ S, (v.1 = 1 ∨ v.1 = 2) ∧ (v.2 = ⟨j, by omega⟩ ∨ v.2 = ⟨j + 1, hj⟩) := by
    rcases hsq with h | h | h | h
    · exact ⟨_, h, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨_, h, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨_, h, Or.inr rfl, Or.inr rfl⟩
  have hne_ad : va ≠ vd := fun h ↦ by
    have := congrArg (fun p ↦ p.1.val) h; simp [hva1, hvd1] at this
  have hne_am : va ≠ vm := fun h ↦ by
    have := congrArg (fun p ↦ p.1.val) h
    rcases hvm1 with hm1 | hm1 <;> simp [hva1, hm1] at this
  have hne_dm : vd ≠ vm := fun h ↦ by
    have := congrArg (fun p ↦ p.1.val) h
    rcases hvm1 with hm1 | hm1 <;> simp [hvd1, hm1] at this
  have hne_col : (⟨j, by omega⟩ : Fin m) ≠ ⟨j + 1, hj⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [gridColCard_lt _ (by omega), gridColCard_lt _ hj,
    ← card_inter_union_gridColFinset_two S hne_col]
  have hsub : ({va, vd, vm} : Finset (Fin 4 × Fin m)) ⊆
      S ∩ (gridColFinset ⟨j, by omega⟩ ∪ gridColFinset ⟨j + 1, hj⟩) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp [hvaS, hva2]
    · simp [hvdS, hvd2]
    · simp [hvmS, hvm2]
  have hcard3 : ({va, vd, vm} : Finset (Fin 4 × Fin m)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_ad, hne_am]), Finset.card_pair hne_dm]
  exact hcard3 ▸ Finset.card_le_card hsub

lemma grid4_claim11d_mid3_top {m : ℕ} {S : Finset (Fin 4 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 4 m) 3 (S : Set (Fin 4 × Fin m)))
    {j : ℕ} (hj : j + 2 < m)
    (ha1 : (0, ⟨j + 1, by omega⟩) ∉ S)
    (hd0 : (3, ⟨j, by omega⟩) ∉ S) (hd2 : (3, ⟨j + 2, hj⟩) ∉ S) :
    ∃ x y : Fin 4 × Fin m, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧
      (x.1 = 1 ∨ x.1 = 2) ∧ (y.1 = 1 ∨ y.1 = 2) ∧
      (x.2.val = j ∨ x.2.val = j + 1 ∨ x.2.val = j + 2) ∧
      (y.2.val = j ∨ y.2.val = j + 1 ∨ y.2.val = j + 2) := by
  have hq5 := exists_mem_chain_shift_4 hS (j := j) (by omega)
    ([(3, (0 : Fin 3)), (2, 0), (2, 1), (2, 2), (3, 2)] : List (Fin 4 × Fin 3))
    (by decide) (by decide) (by decide) (by simp) (by simp)
  have hq6 := exists_mem_chain_shift_4 hS (j := j) (by omega)
    ([(3, (0 : Fin 2)), (2, 0), (1, 0), (1, 1), (0, 1)] : List (Fin 4 × Fin 2))
    (by decide) (by decide) (by decide) (by simp) (by simp)
  have hq7 : (1, ⟨j + 1, by omega⟩) ∈ S ∨ (2, ⟨j + 1, by omega⟩) ∈ S ∨
      (1, ⟨j + 2, hj⟩) ∈ S ∨ (2, ⟨j + 2, hj⟩) ∈ S := by
    rcases exists_mem_square_of_isPercolatingSet 1 (j + 1) (by decide) hj hS with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hu_spec :
      (2, ⟨j, by omega⟩) ∈ S ∨ (2, ⟨j + 1, by omega⟩) ∈ S ∨ (2, ⟨j + 2, hj⟩) ∈ S := by
    rcases hq5 with ⟨p, hpL, _, hpS⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
    rcases hpL with rfl | rfl | rfl | rfl | rfl
    · exact (hd0 hpS).elim
    · exact Or.inl hpS
    · exact Or.inr (Or.inl (by convert hpS using 2))
    · exact Or.inr (Or.inr (by convert hpS using 2))
    · exact (hd2 (by convert hpS using 2)).elim
  have hv_spec :
      (2, ⟨j, by omega⟩) ∈ S ∨ (1, ⟨j, by omega⟩) ∈ S ∨ (1, ⟨j + 1, by omega⟩) ∈ S := by
    rcases hq6 with ⟨p, hpL, _, hpS⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
    rcases hpL with rfl | rfl | rfl | rfl | rfl
    · exact (hd0 hpS).elim
    · exact Or.inl hpS
    · exact Or.inr (Or.inl hpS)
    · exact Or.inr (Or.inr (by convert hpS using 2))
    · exact (ha1 (by convert hpS using 2)).elim
  rcases hu_spec with hc0 | hc1 | hc2
  · rcases hq7 with hb1 | hc1 | hb2 | hc2
    · exact ⟨(2, ⟨j, by omega⟩), (1, ⟨j + 1, by omega⟩), hc0, hb1,
        fun h ↦ by have hv := congrArg (fun p ↦ p.1.val) h; simp at hv,
        Or.inr rfl, Or.inl rfl, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨(2, ⟨j, by omega⟩), (2, ⟨j + 1, by omega⟩), hc0, hc1,
        fun h ↦ by have hv := congrArg (fun p ↦ p.2.val) h; simp at hv,
        Or.inr rfl, Or.inr rfl, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨(2, ⟨j, by omega⟩), (1, ⟨j + 2, hj⟩), hc0, hb2,
        fun h ↦ by have hv := congrArg (fun p ↦ p.1.val) h; simp at hv,
        Or.inr rfl, Or.inl rfl, Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨(2, ⟨j, by omega⟩), (2, ⟨j + 2, hj⟩), hc0, hc2,
        fun h ↦ by have hv := congrArg (fun p ↦ p.2.val) h; simp at hv,
        Or.inr rfl, Or.inr rfl, Or.inl rfl, Or.inr (Or.inr rfl)⟩
  · rcases hv_spec with hc0 | hb0 | hb1
    · exact ⟨(2, ⟨j + 1, by omega⟩), (2, ⟨j, by omega⟩), hc1, hc0,
        fun h ↦ by have hv := congrArg (fun p ↦ p.2.val) h; simp at hv,
        Or.inr rfl, Or.inr rfl, Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact ⟨(2, ⟨j + 1, by omega⟩), (1, ⟨j, by omega⟩), hc1, hb0,
        fun h ↦ by have hv := congrArg (fun p ↦ p.1.val) h; simp at hv,
        Or.inr rfl, Or.inl rfl, Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact ⟨(2, ⟨j + 1, by omega⟩), (1, ⟨j + 1, by omega⟩), hc1, hb1,
        fun h ↦ by have hv := congrArg (fun p ↦ p.1.val) h; simp at hv,
        Or.inr rfl, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
  · rcases hv_spec with hc0 | hb0 | hb1
    · exact ⟨(2, ⟨j + 2, hj⟩), (2, ⟨j, by omega⟩), hc2, hc0,
        fun h ↦ by have hv := congrArg (fun p ↦ p.2.val) h; simp at hv,
        Or.inr rfl, Or.inr rfl, Or.inr (Or.inr rfl), Or.inl rfl⟩
    · exact ⟨(2, ⟨j + 2, hj⟩), (1, ⟨j, by omega⟩), hc2, hb0,
        fun h ↦ by have hv := congrArg (fun p ↦ p.1.val) h; simp at hv,
        Or.inr rfl, Or.inl rfl, Or.inr (Or.inr rfl), Or.inl rfl⟩
    · exact ⟨(2, ⟨j + 2, hj⟩), (1, ⟨j + 1, by omega⟩), hc2, hb1,
        fun h ↦ by have hv := congrArg (fun p ↦ p.1.val) h; simp at hv,
        Or.inr rfl, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩

lemma grid4_claim11d_mid2 {m : ℕ} {S : Finset (Fin 4 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 4 m) 3 (S : Set (Fin 4 × Fin m)))
    {j : ℕ} (hj : j + 2 < m)
    (ha0 : (0, ⟨j, by omega⟩) ∉ S) (ha2 : (0, ⟨j + 2, hj⟩) ∉ S)
    (hd0 : (3, ⟨j, by omega⟩) ∉ S) (hd2 : (3, ⟨j + 2, hj⟩) ∉ S) :
    ∃ x y z : Fin 4 × Fin m, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (x.1 = 1 ∨ x.1 = 2) ∧ (y.1 = 1 ∨ y.1 = 2) ∧ (z.1 = 1 ∨ z.1 = 2) ∧
      (x.2.val = j ∨ x.2.val = j + 1 ∨ x.2.val = j + 2) ∧
      (y.2.val = j ∨ y.2.val = j + 1 ∨ y.2.val = j + 2) ∧
      (z.2.val = j ∨ z.2.val = j + 1 ∨ z.2.val = j + 2) := by
  have hcolj : ∃ p ∈ S, (p.1 = 1 ∨ p.1 = 2) ∧ p.2 = ⟨j, by omega⟩ := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp
      (one_le_card_inter_gridColFinset (by decide) ⟨j, by omega⟩ hS)
    rw [Finset.mem_inter, mem_gridColFinset] at hp
    rcases p with ⟨pr, pc⟩
    have hpc : pc = ⟨j, by omega⟩ := hp.2
    rw [hpc] at hp
    fin_cases pr
    · exact (ha0 hp.1).elim
    · exact ⟨_, hp.1, Or.inl rfl, rfl⟩
    · exact ⟨_, hp.1, Or.inr rfl, rfl⟩
    · exact (hd0 hp.1).elim
  have hcolj2 : ∃ q ∈ S, (q.1 = 1 ∨ q.1 = 2) ∧ q.2 = ⟨j + 2, hj⟩ := by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (one_le_card_inter_gridColFinset (by decide) ⟨j + 2, hj⟩ hS)
    rw [Finset.mem_inter, mem_gridColFinset] at hq
    rcases q with ⟨qr, qc⟩
    have hqc : qc = ⟨j + 2, hj⟩ := hq.2
    rw [hqc] at hq
    fin_cases qr
    · exact (ha2 hq.1).elim
    · exact ⟨_, hq.1, Or.inl rfl, rfl⟩
    · exact ⟨_, hq.1, Or.inr rfl, rfl⟩
    · exact (hd2 hq.1).elim
  obtain ⟨p, hpS, hp1, hp2⟩ := hcolj
  obtain ⟨q, hqS, hq1, hq2⟩ := hcolj2
  by_cases hmid : (1, ⟨j + 1, by omega⟩) ∈ S ∨ (2, ⟨j + 1, by omega⟩) ∈ S
  · obtain ⟨r, hrS, hr1, hr2⟩ :
        ∃ r ∈ S, (r.1 = 1 ∨ r.1 = 2) ∧ r.2 = ⟨j + 1, by omega⟩ := by
      rcases hmid with h | h
      · exact ⟨_, h, Or.inl rfl, rfl⟩
      · exact ⟨_, h, Or.inr rfl, rfl⟩
    exact ⟨p, q, r, hpS, hqS, hrS,
      fun h ↦ by have := congrArg (fun v ↦ v.2.val) h; rw [hp2, hq2] at this; dsimp at this; omega,
      fun h ↦ by have := congrArg (fun v ↦ v.2.val) h; rw [hp2, hr2] at this; dsimp at this; omega,
      fun h ↦ by have := congrArg (fun v ↦ v.2.val) h; rw [hq2, hr2] at this; dsimp at this; omega,
      hp1, hq1, hr1,
      Or.inl (by rw [hp2]), Or.inr (Or.inr (by rw [hq2])), Or.inr (Or.inl (by rw [hr2]))⟩
  · rw [not_or] at hmid
    have hc_b := exists_mem_chain_shift_4 hS (j := j) (by omega)
      ([(0, (0 : Fin 3)), (1, 0), (1, 1), (1, 2), (0, 2)] : List (Fin 4 × Fin 3))
      (by decide) (by decide) (by decide) (by simp) (by simp)
    have hc_c := exists_mem_chain_shift_4 hS (j := j) (by omega)
      ([(3, (0 : Fin 3)), (2, 0), (2, 1), (2, 2), (3, 2)] : List (Fin 4 × Fin 3))
      (by decide) (by decide) (by decide) (by simp) (by simp)
    have hc_cb := exists_mem_chain_shift_4 hS (j := j) (by omega)
      ([(3, (0 : Fin 3)), (2, 0), (2, 1), (1, 1), (1, 2), (0, 2)] : List (Fin 4 × Fin 3))
      (by decide) (by decide) (by decide) (by simp) (by simp)
    have hc_bc := exists_mem_chain_shift_4 hS (j := j) (by omega)
      ([(0, (0 : Fin 3)), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2)] : List (Fin 4 × Fin 3))
      (by decide) (by decide) (by decide) (by simp) (by simp)
    have hbb : (1, ⟨j, by omega⟩) ∈ S ∨ (1, ⟨j + 2, hj⟩) ∈ S := by
      rcases hc_b with ⟨x, hxL, _, hxS⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL
      rcases hxL with rfl | rfl | rfl | rfl | rfl
      · exact (ha0 hxS).elim
      · exact Or.inl hxS
      · exact (hmid.1 (by convert hxS using 2)).elim
      · exact Or.inr (by convert hxS using 2)
      · exact (ha2 (by convert hxS using 2)).elim
    have hcc : (2, ⟨j, by omega⟩) ∈ S ∨ (2, ⟨j + 2, hj⟩) ∈ S := by
      rcases hc_c with ⟨x, hxL, _, hxS⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL
      rcases hxL with rfl | rfl | rfl | rfl | rfl
      · exact (hd0 hxS).elim
      · exact Or.inl hxS
      · exact (hmid.2 (by convert hxS using 2)).elim
      · exact Or.inr (by convert hxS using 2)
      · exact (hd2 (by convert hxS using 2)).elim
    have hcb : (2, ⟨j, by omega⟩) ∈ S ∨ (1, ⟨j + 2, hj⟩) ∈ S := by
      rcases hc_cb with ⟨x, hxL, _, hxS⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL
      rcases hxL with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hd0 hxS).elim
      · exact Or.inl hxS
      · exact (hmid.2 (by convert hxS using 2)).elim
      · exact (hmid.1 (by convert hxS using 2)).elim
      · exact Or.inr (by convert hxS using 2)
      · exact (ha2 (by convert hxS using 2)).elim
    have hbc : (1, ⟨j, by omega⟩) ∈ S ∨ (2, ⟨j + 2, hj⟩) ∈ S := by
      rcases hc_bc with ⟨x, hxL, _, hxS⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL
      rcases hxL with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (ha0 hxS).elim
      · exact Or.inl hxS
      · exact (hmid.1 (by convert hxS using 2)).elim
      · exact (hmid.2 (by convert hxS using 2)).elim
      · exact Or.inr (by convert hxS using 2)
      · exact (hd2 (by convert hxS using 2)).elim
    have hpair : ((1, ⟨j, by omega⟩) ∈ S ∧ (2, ⟨j, by omega⟩) ∈ S) ∨
        ((1, ⟨j + 2, hj⟩) ∈ S ∧ (2, ⟨j + 2, hj⟩) ∈ S) := by
      rcases hbb with hb0 | hb2
      · exact hcc.elim (fun hc0 ↦ Or.inl ⟨hb0, hc0⟩)
          fun hc2 ↦ hcb.elim (fun hc0 ↦ Or.inl ⟨hb0, hc0⟩) fun hb2 ↦ Or.inr ⟨hb2, hc2⟩
      · exact hbc.elim (fun hb0 ↦ hcc.elim (fun hc0 ↦ Or.inl ⟨hb0, hc0⟩)
          fun hc2 ↦ Or.inr ⟨hb2, hc2⟩) fun hc2 ↦ Or.inr ⟨hb2, hc2⟩
    rcases hpair with ⟨hb0, hc0⟩ | ⟨hb2, hc2⟩
    · refine ⟨(1, ⟨j, by omega⟩), (2, ⟨j, by omega⟩), q, hb0, hc0, hqS,
        fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (congrArg Prod.fst h),
        fun h ↦ by have hv := congrArg (fun v ↦ v.2.val) h; rw [hq2] at hv; dsimp at hv; omega,
        fun h ↦ by have hv := congrArg (fun v ↦ v.2.val) h; rw [hq2] at hv; dsimp at hv; omega,
        Or.inl rfl, Or.inr rfl, hq1, Or.inl rfl, Or.inl rfl, Or.inr (Or.inr (by rw [hq2]))⟩
    · refine ⟨p, (1, ⟨j + 2, hj⟩), (2, ⟨j + 2, hj⟩), hpS, hb2, hc2,
        fun h ↦ by have hv := congrArg (fun v ↦ v.2.val) h; rw [hp2] at hv; dsimp at hv; omega,
        fun h ↦ by have hv := congrArg (fun v ↦ v.2.val) h; rw [hp2] at hv; dsimp at hv; omega,
        fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (congrArg Prod.fst h),
        hp1, Or.inl rfl, Or.inr rfl, Or.inl (by rw [hp2]), Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩

/-- Vertices of `S` in columns `j`, `j + 1`, `j + 2` (`j + 2 < m`). -/
def grid4TripleU {m : ℕ} (S : Finset (Fin 4 × Fin m)) {j : ℕ} (hj : j + 2 < m) :
    Finset (Fin 4 × Fin m) :=
  S ∩ (gridColFinset ⟨j, by omega⟩ ∪ gridColFinset ⟨j + 1, by omega⟩ ∪ gridColFinset ⟨j + 2, hj⟩)

/-- Boundary vertices (`row ∈ {0, 3}`) of `S` in columns `j`, `j + 1`, `j + 2`. -/
def grid4TripleBdry {m : ℕ} (S : Finset (Fin 4 × Fin m)) {j : ℕ} (hj : j + 2 < m) :
    Finset (Fin 4 × Fin m) :=
  (grid4TripleU S hj).filter fun v ↦ v.1 = 0 ∨ v.1 = 3

/-- Interior vertices (`row ∈ {1, 2}`) of `S` in columns `j`, `j + 1`, `j + 2`. -/
def grid4TripleIntr {m : ℕ} (S : Finset (Fin 4 × Fin m)) {j : ℕ} (hj : j + 2 < m) :
    Finset (Fin 4 × Fin m) :=
  (grid4TripleU S hj).filter fun v ↦ v.1 = 1 ∨ v.1 = 2

lemma grid4_claim11d_mem_bdry {m : ℕ} {S : Finset (Fin 4 × Fin m)} {j : ℕ} (hj : j + 2 < m)
    {r : Fin 4} {c : ℕ} (hc : c < m) (hr : r = 0 ∨ r = 3)
    (hcol : c = j ∨ c = j + 1 ∨ c = j + 2) (hmem : (r, ⟨c, hc⟩) ∈ S) :
    (r, ⟨c, hc⟩) ∈ grid4TripleBdry S hj := by
  simp only [grid4TripleBdry, grid4TripleU, Finset.mem_filter, Finset.mem_inter,
    Finset.mem_union, mem_gridColFinset]
  refine ⟨⟨hmem, ?_⟩, hr⟩
  rcases hcol with rfl | rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr (Fin.ext rfl))
  · exact Or.inr (Fin.ext rfl)

lemma grid4_claim11d_mem_intr {m : ℕ} {S : Finset (Fin 4 × Fin m)} {j : ℕ} (hj : j + 2 < m)
    {x : Fin 4 × Fin m} (hxS : x ∈ S) (hx1 : x.1 = 1 ∨ x.1 = 2)
    (hx2 : x.2.val = j ∨ x.2.val = j + 1 ∨ x.2.val = j + 2) :
    x ∈ grid4TripleIntr S hj := by
  simp only [grid4TripleIntr, grid4TripleU, Finset.mem_filter, Finset.mem_inter,
    Finset.mem_union, mem_gridColFinset]
  refine ⟨⟨hxS, ?_⟩, hx1⟩
  rcases hx2 with hx2 | hx2 | hx2
  · exact Or.inl (Or.inl (Fin.ext hx2))
  · exact Or.inl (Or.inr (Fin.ext hx2))
  · exact Or.inr (Fin.ext hx2)

lemma grid4TripleU_def {m : ℕ} (S : Finset (Fin 4 × Fin m)) {j : ℕ} (hj : j + 2 < m) :
    grid4TripleU S hj = S ∩ (gridColFinset ⟨j, by omega⟩ ∪ gridColFinset ⟨j + 1, by omega⟩ ∪
      gridColFinset ⟨j + 2, hj⟩) := rfl

lemma grid4TripleBdry_def {m : ℕ} (S : Finset (Fin 4 × Fin m)) {j : ℕ} (hj : j + 2 < m) :
    grid4TripleBdry S hj = (grid4TripleU S hj).filter fun v ↦ v.1 = 0 ∨ v.1 = 3 := rfl

lemma grid4TripleIntr_def {m : ℕ} (S : Finset (Fin 4 × Fin m)) {j : ℕ} (hj : j + 2 < m) :
    grid4TripleIntr S hj = (grid4TripleU S hj).filter fun v ↦ v.1 = 1 ∨ v.1 = 2 := rfl

lemma card_grid4TripleU_eq_bdry_add_intr {m : ℕ} (S : Finset (Fin 4 × Fin m)) {j : ℕ}
    (hj : j + 2 < m) :
    (grid4TripleU S hj).card =
      (grid4TripleBdry S hj).card + (grid4TripleIntr S hj).card := by
  classical
  have hdisj : Disjoint (grid4TripleBdry S hj) (grid4TripleIntr S hj) :=
    Finset.disjoint_left.mpr fun x hxB hxI ↦ by
      simp only [grid4TripleBdry, grid4TripleIntr, Finset.mem_filter] at hxB hxI
      rcases hxB.2 with h | h <;> rcases hxI.2 with h' | h' <;> omega
  have hunion : grid4TripleU S hj = grid4TripleBdry S hj ∪ grid4TripleIntr S hj := by
    ext x
    simp only [grid4TripleBdry, grid4TripleIntr, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases x with ⟨xr, xc⟩
      fin_cases xr
      · exact Or.inl ⟨by simpa using hx, Or.inl rfl⟩
      · exact Or.inr ⟨by simpa using hx, Or.inl rfl⟩
      · exact Or.inr ⟨by simpa using hx, Or.inr rfl⟩
      · exact Or.inl ⟨by simpa using hx, Or.inr rfl⟩
    · rintro (h | h) <;> exact h.1
  rw [hunion, Finset.card_union_of_disjoint hdisj]

end Grid4xmClaim11

end Papers.arxiv_2307_14033
