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

/-!
# $3$-Neighbor Bootstrap Percolation in $5 \times m$ Grids: Lower Bounds and Odd $m$

Formalizes Claims 5–8 (`\label{c:claim5}`–`\label{c:claim8}`) of Jaka Hedžet and Michael A.
Henning (`arXiv:2307.14033v1`, 2023-07-26), proving $m(P_5 \mathbin{\square} P_m, 3) \ge 2m + 2$
for all $m \ge 5$ and equality for odd $m \ge 5$.

## Main declarations

- `Papers.arxiv_2307_14033.grid5_claim5a`, `Papers.arxiv_2307_14033.grid5_claim5b`.
- `Papers.arxiv_2307_14033.grid5_claim6`, `Papers.arxiv_2307_14033.grid5_claim7`,
  `Papers.arxiv_2307_14033.grid5_claim8`.

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  - `\label{c:claim5}`: `Papers.arxiv_2307_14033.grid5_claim5a`,
    `Papers.arxiv_2307_14033.grid5_claim5b`
  - `\label{c:claim6}`: `Papers.arxiv_2307_14033.grid5_claim6`
  - `\label{c:claim7}`: `Papers.arxiv_2307_14033.grid5_claim7`
  - `\label{c:claim8}`: `Papers.arxiv_2307_14033.grid5_claim8`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 2. Claims 5–8: Lower Bounds and Exact Value for Odd `m` -/

section Grid5xmLowerAndOdd

/-- Column reversal (`rectGridRevColIso`) maps column `m - 1 - j` cardinality to column `j`. -/
lemma gridColCard_image_revCol {n m : ℕ} (S : Finset (Fin n × Fin m))
    {j : ℕ} (hj : j < m) :
    gridColCard (S.image (rectGridRevColIso n m)) j = gridColCard S (m - 1 - j) := by
  rw [gridColCard_lt _ hj, gridColCard_lt _ (by omega)]
  have himg : S.image (rectGridRevColIso n m) ∩ gridColFinset ⟨j, hj⟩ =
      (S ∩ gridColFinset ⟨m - 1 - j, by omega⟩).image (rectGridRevColIso n m) := by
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
  rw [himg, Finset.card_image_of_injective _ (rectGridRevColIso n m).injective]

/-- Row reversal (`rectGridRevRowIso`) preserves every column cardinality `gridColCard`. -/
lemma gridColCard_image_revRow {n m : ℕ} (S : Finset (Fin n × Fin m)) (j : ℕ) :
    gridColCard (S.image (rectGridRevRowIso n m)) j = gridColCard S j := by
  by_cases hj : j < m
  · rw [gridColCard_lt _ hj, gridColCard_lt _ hj]
    have himg : S.image (rectGridRevRowIso n m) ∩ gridColFinset ⟨j, hj⟩ =
        (S ∩ gridColFinset ⟨j, hj⟩).image (rectGridRevRowIso n m) := by
      ext ⟨r, c⟩
      simp only [Finset.mem_inter, Finset.mem_image, mem_gridColFinset, rectGridRevRowIso_apply]
      constructor
      · rintro ⟨⟨⟨r', c'⟩, hmem, hprod⟩, hcj⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod
        exact ⟨(r', c'), ⟨hmem, hcj⟩, rfl⟩
      · rintro ⟨⟨r', c'⟩, ⟨hmem, hcj⟩, hprod⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod
        exact ⟨⟨(r', c'), hmem, rfl⟩, hcj⟩
    rw [himg, Finset.card_image_of_injective _ (rectGridRevRowIso n m).injective]
  · rw [gridColCard_ge _ (not_lt.mp hj), gridColCard_ge _ (not_lt.mp hj)]

/-- Column-0 structure of a $3$-percolating finset `S` on `rectGridGraph 5 m` satisfying
`NoThreeConsecNonCornerBoundary`. -/
lemma col0_five_structure {m : ℕ} (hm : 3 ≤ m) {S : Finset (Fin 5 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 5 × Fin m))) :
    (0, ⟨0, by omega⟩) ∈ S ∧ (4, ⟨0, by omega⟩) ∈ S ∧
      ((2, ⟨0, by omega⟩) ∈ S →
        (1, ⟨0, by omega⟩) ∉ S ∧ (3, ⟨0, by omega⟩) ∉ S ∧
          ((0, ⟨1, by omega⟩) ∈ S ∨ (1, ⟨1, by omega⟩) ∈ S) ∧
          ((4, ⟨1, by omega⟩) ∈ S ∨ (3, ⟨1, by omega⟩) ∈ S)) ∧
      ((2, ⟨0, by omega⟩) ∉ S →
        (1, ⟨0, by omega⟩) ∈ S ∧ (3, ⟨0, by omega⟩) ∈ S) := by
  have ha0 : (0, ⟨0, by omega⟩) ∈ S :=
    isGridCorner_mem_of_isPercolatingSet
      (by rw [isGridCorner_iff_of_two_le (by decide) (by omega)]; simp) hS
  have he0 : (4, ⟨0, by omega⟩) ∈ S :=
    isGridCorner_mem_of_isPercolatingSet
      (by rw [isGridCorner_iff_of_two_le (by decide) (by omega)]; simp) hS
  refine ⟨ha0, he0, fun hc0 ↦ ?_, fun hnc0 ↦ ?_⟩
  · have hcol' := hno.noThreeConsecCollinearBoundary (by decide) hm
    rw [noThreeConsecCollinearBoundary_def] at hcol'
    have hcol := hcol'.2 ⟨0, by omega⟩
    have hb0 : (1, ⟨0, by omega⟩) ∉ S := fun hb0 ↦
      hcol 0 (by decide) (Or.inl rfl) ⟨ha0, hb0, hc0⟩
    have hd0 : (3, ⟨0, by omega⟩) ∉ S := fun hd0 ↦
      hcol 2 (by decide) (Or.inl rfl) ⟨hc0, hd0, he0⟩
    have h1 : (0, ⟨1, by omega⟩) ∈ S ∨ (1, ⟨1, by omega⟩) ∈ S := by
      have hchain := exists_mem_chain_shift hS (j := 0)
        ([(0, (1 : Fin 2)), (1, 1), (1, 0)] : List (Fin 5 × Fin 2))
        (fun p _ ↦ by omega) (by decide) (by decide) (by decide) (by simp) (by simp)
      rcases hchain with ⟨p, hpL, _, hpS⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
      rcases hpL with rfl | rfl | rfl
      · exact Or.inl hpS
      · exact Or.inr hpS
      · exact (hb0 hpS).elim
    have h2 : (4, ⟨1, by omega⟩) ∈ S ∨ (3, ⟨1, by omega⟩) ∈ S := by
      have hchain := exists_mem_chain_shift hS (j := 0)
        ([(4, (1 : Fin 2)), (3, 1), (3, 0)] : List (Fin 5 × Fin 2))
        (fun p _ ↦ by omega) (by decide) (by decide) (by decide) (by simp) (by simp)
      rcases hchain with ⟨p, hpL, _, hpS⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
      rcases hpL with rfl | rfl | rfl
      · exact Or.inl hpS
      · exact Or.inr hpS
      · exact (hd0 hpS).elim
    exact ⟨hb0, hd0, h1, h2⟩
  · have hb0 : (1, ⟨0, by omega⟩) ∈ S := by
      rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
          (u := (1, ⟨0, by omega⟩)) (v := (2, ⟨0, by omega⟩))
          (rectGrid_adj_row _ (Or.inl rfl)) (by simp) (by simp) hS with h | h
      · exact h
      · exact (hnc0 h).elim
    have hd0 : (3, ⟨0, by omega⟩) ∈ S := by
      rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
          (u := (2, ⟨0, by omega⟩)) (v := (3, ⟨0, by omega⟩))
          (rectGrid_adj_row _ (Or.inl rfl)) (by simp) (by simp) hS with h | h
      · exact (hnc0 h).elim
      · exact h
    exact ⟨hb0, hd0⟩

private lemma card_pair_inter_col {n m : ℕ} {S : Finset (Fin n × Fin m)} {j : ℕ} (hj : j < m)
    {u v : Fin n × Fin m} (hu : u ∈ S) (hv : v ∈ S) (huj : u.2 = ⟨j, hj⟩) (hvj : v.2 = ⟨j, hj⟩)
    (huv : u ≠ v) : 2 ≤ gridColCard S j := by
  rw [gridColCard_lt _ hj]
  have hsub : ({u, v} : Finset (Fin n × Fin m)) ⊆ S ∩ gridColFinset ⟨j, hj⟩ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hu, hv, huj, hvj]
  have hcard : ({u, v} : Finset (Fin n × Fin m)).card = 2 := Finset.card_pair huv
  exact hcard ▸ Finset.card_le_card hsub

/-- For `5 ≤ m` and any minimum $3$-percolating finset `S` of `pathGraph 5 □ pathGraph m`
satisfying `NoThreeConsecNonCornerBoundary`, `3 ≤ gridColCard S 0` and
`5 ≤ gridColCard S 0 + gridColCard S 1`. -/
theorem grid5_claim5a {m : ℕ} (hm : 5 ≤ m) {S : Finset (Fin 5 × Fin m)}
    (hS : IsMinPercolatingSet (pathGraph 5 □ pathGraph m) 3 (S : Set (Fin 5 × Fin m)))
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 5 × Fin m))) :
    3 ≤ gridColCard S 0 ∧ 5 ≤ gridColCard S 0 + gridColCard S 1 := by
  have hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hS.isPercolatingSet
  obtain ⟨ha0, he0, hwithc, hnoc⟩ := col0_five_structure (by omega) hS' hno
  by_cases hc0 : (2, ⟨0, by omega⟩) ∈ S
  · obtain ⟨_, _, h1, h2⟩ := hwithc hc0
    have hsub0 : ({(0, ⟨0, by omega⟩), (2, ⟨0, by omega⟩), (4, ⟨0, by omega⟩)} :
        Finset (Fin 5 × Fin m)) ⊆ S ∩ gridColFinset ⟨0, by omega⟩ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [ha0, hc0, he0]
    have h3 : 3 ≤ gridColCard S 0 := by
      rw [gridColCard_lt _ (by omega)]
      have hcard3 : ({(0, (⟨0, by omega⟩ : Fin m)), (2, ⟨0, by omega⟩),
          (4, ⟨0, by omega⟩)} : Finset (Fin 5 × Fin m)).card = 3 := by simp [Prod.ext_iff]
      exact hcard3 ▸ Finset.card_le_card hsub0
    have h2' : 2 ≤ gridColCard S 1 := by
      rcases h1 with h1a | h1b <;> rcases h2 with h2e | h2d
      · exact card_pair_inter_col (by omega) h1a h2e rfl rfl (fun h ↦ by cases congrArg Prod.fst h)
      · exact card_pair_inter_col (by omega) h1a h2d rfl rfl (fun h ↦ by cases congrArg Prod.fst h)
      · exact card_pair_inter_col (by omega) h1b h2e rfl rfl (fun h ↦ by cases congrArg Prod.fst h)
      · exact card_pair_inter_col (by omega) h1b h2d rfl rfl (fun h ↦ by cases congrArg Prod.fst h)
    omega
  · obtain ⟨hb0, hd0⟩ := hnoc hc0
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
    have h1 : 1 ≤ gridColCard S 1 := by
      rw [gridColCard_lt _ (by omega)]
      exact one_le_card_inter_gridColFinset (by decide) ⟨1, by omega⟩ hS'
    omega

/-- For `5 ≤ m` and any minimum $3$-percolating finset `S` of `pathGraph 5 □ pathGraph m`
satisfying `NoThreeConsecNonCornerBoundary`, `3 ≤ gridColCard S (m - 1)` and
`5 ≤ gridColCard S (m - 2) + gridColCard S (m - 1)`. -/
theorem grid5_claim5b {m : ℕ} (hm : 5 ≤ m) {S : Finset (Fin 5 × Fin m)}
    (hS : IsMinPercolatingSet (pathGraph 5 □ pathGraph m) 3 (S : Set (Fin 5 × Fin m)))
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 5 × Fin m))) :
    3 ≤ gridColCard S (m - 1) ∧ 5 ≤ gridColCard S (m - 2) + gridColCard S (m - 1) := by
  classical
  let S' := S.image (rectGridRevColIso 5 m)
  have hS'min : IsMinPercolatingSet (pathGraph 5 □ pathGraph m) 3 (S' : Set (Fin 5 × Fin m)) := by
    rw [← rectGridGraph_eq_boxProd, Finset.coe_image]
    rw [← rectGridGraph_eq_boxProd] at hS
    exact (PaperLib.SimpleGraph.Iso.isMinPercolatingSet_image_iff
      (rectGridRevColIso 5 m) 3 (S : Set _)).mpr hS
  have hS'no : NoThreeConsecNonCornerBoundary (S' : Set (Fin 5 × Fin m)) := by
    rw [Finset.coe_image]
    exact noThreeConsecNonCornerBoundary_image_revCol hno
  have ha := grid5_claim5a hm hS'min hS'no
  rw [gridColCard_image_revCol S (by omega), gridColCard_image_revCol S (by omega)] at ha
  have hm1 : m - 1 - 0 = m - 1 := by omega
  have hm2 : m - 1 - 1 = m - 2 := by omega
  rw [hm1, hm2] at ha
  exact ⟨ha.1, by omega⟩

private lemma exists_sq_mem_pair_T {m : ℕ} {S T : Finset (Fin 5 × Fin m)} {r j : ℕ}
    (hr : r + 1 < 5) (hj : j + 1 < m) (hS : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set _))
    (hT : ∀ x, x ∈ S → x.2 = ⟨j, by omega⟩ ∨ x.2 = ⟨j + 1, hj⟩ →
      (x.1.val = r ∨ x.1.val = r + 1) → x ∈ T) :
    ∃ y ∈ T, y.1.val = r ∨ y.1.val = r + 1 := by
  rcases exists_mem_square_of_isPercolatingSet r j hr hj hS with h | h | h | h
  · exact ⟨_, hT _ h (Or.inl rfl) (Or.inl rfl), Or.inl rfl⟩
  · exact ⟨_, hT _ h (Or.inl rfl) (Or.inr rfl), Or.inr rfl⟩
  · exact ⟨_, hT _ h (Or.inr rfl) (Or.inl rfl), Or.inl rfl⟩
  · exact ⟨_, hT _ h (Or.inr rfl) (Or.inr rfl), Or.inr rfl⟩

private lemma grid5_pair_case_left {m : ℕ} {S : Finset (Fin 5 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    {j : ℕ} (hj : j + 1 < m) (ha : (0, ⟨j, by omega⟩) ∈ S) (he : (4, ⟨j, by omega⟩) ∈ S) :
    4 ≤ gridColCard S j + gridColCard S (j + 1) := by
  classical
  have hne_col : (⟨j, by omega⟩ : Fin m) ≠ ⟨j + 1, hj⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [gridColCard_lt _ (by omega), gridColCard_lt _ hj,
    ← card_inter_union_gridColFinset_two S hne_col]
  let U := S ∩ (gridColFinset ⟨j, by omega⟩ ∪ gridColFinset ⟨j + 1, hj⟩)
  let T := (U.erase (0, ⟨j, by omega⟩)).erase (4, ⟨j, by omega⟩)
  have haU : (0, ⟨j, by omega⟩) ∈ U := by simp [U, ha]
  have heU : (4, ⟨j, by omega⟩) ∈ U.erase (0, ⟨j, by omega⟩) :=
    Finset.mem_erase.mpr
      ⟨fun h ↦ by have hv := congrArg (fun p ↦ p.1.val) h; dsimp at hv; omega, by simp [U, he]⟩
  have hUeq : U.card = T.card + 2 := by
    have h1 := Finset.card_erase_add_one heU
    have h2 := Finset.card_erase_add_one haU
    dsimp only [T]
    omega
  by_contra! hlt
  change U.card < 4 at hlt
  have hle1 : T.card ≤ 1 := by omega
  have hcard1 := Finset.card_le_one.mp hle1
  have hpos := one_le_card_inter_gridColFinset (by decide) ⟨j + 1, hj⟩ hS
  obtain ⟨x₃, hx₃⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_inter, mem_gridColFinset] at hx₃
  have hx₃T : x₃ ∈ T := by
    simp only [T, U, Finset.mem_erase, Finset.mem_inter, Finset.mem_union, mem_gridColFinset]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, hx₃.1, Or.inr hx₃.2⟩ <;>
      have := congrArg (fun p ↦ p.2.val) h <;> rw [hx₃.2] at this <;> dsimp at this <;> omega
  have hT_sub : ∀ x : Fin 5 × Fin m, x ∈ S → x.2 = ⟨j, by omega⟩ ∨ x.2 = ⟨j + 1, hj⟩ →
      x.1.val ≠ 0 → x.1.val ≠ 4 → x ∈ T := by
    intro x hxS hxc hx0 hx4
    simp only [T, U, Finset.mem_erase, Finset.mem_inter, Finset.mem_union, mem_gridColFinset]
    exact ⟨fun h ↦ hx4 (congrArg (fun p ↦ p.1.val) h),
      fun h ↦ hx0 (congrArg (fun p ↦ p.1.val) h), hxS, hxc⟩
  obtain ⟨y₁, hy₁T, hy₁r⟩ := exists_sq_mem_pair_T (r := 1) (j := j) (by decide) hj hS
    fun x hxS hxc hr ↦ hT_sub x hxS hxc (by omega) (by omega)
  obtain ⟨y₂, hy₂T, hy₂r⟩ := exists_sq_mem_pair_T (r := 2) (j := j) (by decide) hj hS
    fun x hxS hxc hr ↦ hT_sub x hxS hxc (by omega) (by omega)
  have hchain := exists_mem_chain_shift hS (j := j)
    ([(0, (1 : Fin 2)), (1, 1), (1, 0), (2, 0), (3, 0), (3, 1), (4, 1)] : List (Fin 5 × Fin 2))
    (fun p _ ↦ by have := p.2.isLt; omega) (by decide) (by decide) (by decide)
    (by simp) (by simp)
  rcases hchain with ⟨p, hpL, hpm, hpS⟩
  have hpT : (p.1, (⟨j + p.2.val, hpm⟩ : Fin m)) ∈ T := by
    simp only [T, U, Finset.mem_erase, Finset.mem_inter, Finset.mem_union, mem_gridColFinset]
    have hcols : (⟨j + p.2.val, hpm⟩ : Fin m) = ⟨j, by omega⟩ ∨
        (⟨j + p.2.val, hpm⟩ : Fin m) = ⟨j + 1, hj⟩ := by
      rcases p with ⟨pr, pc⟩; fin_cases pc <;> simp [Fin.ext_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, hpS, hcols⟩ <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
        have h1 := congrArg Prod.fst h
        have h2 := congrArg (fun q ↦ q.2.val) h
        rcases hpL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h1 h2
  let y₄ : Fin 5 × Fin m := (p.1, ⟨j + p.2.val, hpm⟩)
  have heq1 : y₁ = x₃ := hcard1 y₁ hy₁T x₃ hx₃T
  have heq2 : y₂ = x₃ := hcard1 y₂ hy₂T x₃ hx₃T
  have heq4 : y₄ = x₃ := hcard1 y₄ hpT x₃ hx₃T
  have hr2 : x₃.1.val = 2 := by
    have hfst : y₁.1.val = y₂.1.val := congrArg (fun q ↦ q.1.val) (heq1.trans heq2.symm)
    have hfst1 : y₁.1.val = x₃.1.val := congrArg (fun q ↦ q.1.val) heq1
    omega
  have hp_fst : p.1 = 2 := by
    have h := congrArg (fun q ↦ q.1.val) heq4
    dsimp [y₄] at h
    exact Fin.ext (h.trans hr2)
  have hp_snd : (⟨j + p.2.val, hpm⟩ : Fin m) = ⟨j + 1, hj⟩ := by
    have h := congrArg Prod.snd heq4
    dsimp [y₄] at h
    exact h.trans hx₃.2
  have hp2 : p.2 = 1 := by
    have hv := congrArg Fin.val hp_snd
    dsimp at hv
    rcases p with ⟨pr, pc⟩
    fin_cases pc <;> simp at hv ⊢
  have hp_eq : p = (2, 1) := Prod.ext hp_fst hp2
  rw [hp_eq] at hpL
  simp at hpL

private lemma grid5_pair_case_right {m : ℕ} {S : Finset (Fin 5 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    {j : ℕ} (hj : j + 1 < m) (ha : (0, ⟨j + 1, hj⟩) ∈ S) (he : (4, ⟨j, by omega⟩) ∈ S) :
    4 ≤ gridColCard S j + gridColCard S (j + 1) := by
  classical
  have hne_col : (⟨j, by omega⟩ : Fin m) ≠ ⟨j + 1, hj⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [gridColCard_lt _ (by omega), gridColCard_lt _ hj,
    ← card_inter_union_gridColFinset_two S hne_col]
  let U := S ∩ (gridColFinset ⟨j, by omega⟩ ∪ gridColFinset ⟨j + 1, hj⟩)
  let T := (U.erase (0, ⟨j + 1, hj⟩)).erase (4, ⟨j, by omega⟩)
  have haU : (0, ⟨j + 1, hj⟩) ∈ U := by simp [U, ha]
  have heU : (4, ⟨j, by omega⟩) ∈ U.erase (0, ⟨j + 1, hj⟩) :=
    Finset.mem_erase.mpr
      ⟨fun h ↦ by have hv := congrArg (fun p ↦ p.1.val) h; dsimp at hv; omega, by simp [U, he]⟩
  have hUeq : U.card = T.card + 2 := by
    have h1 := Finset.card_erase_add_one heU
    have h2 := Finset.card_erase_add_one haU
    dsimp only [T]
    omega
  by_contra! hlt
  change U.card < 4 at hlt
  have hle1 : T.card ≤ 1 := by omega
  have hcard1 := Finset.card_le_one.mp hle1
  have hT_sub : ∀ x : Fin 5 × Fin m, x ∈ S → x.2 = ⟨j, by omega⟩ ∨ x.2 = ⟨j + 1, hj⟩ →
      x.1.val ≠ 0 → x.1.val ≠ 4 → x ∈ T := by
    intro x hxS hxc hx0 hx4
    simp only [T, U, Finset.mem_erase, Finset.mem_inter, Finset.mem_union, mem_gridColFinset]
    exact ⟨fun h ↦ hx4 (congrArg (fun p ↦ p.1.val) h),
      fun h ↦ hx0 (congrArg (fun p ↦ p.1.val) h), hxS, hxc⟩
  obtain ⟨y₄, hy₄T, hy₄r⟩ := exists_sq_mem_pair_T (r := 1) (j := j) (by decide) hj hS
    fun x hxS hxc hr ↦ hT_sub x hxS hxc (by omega) (by omega)
  obtain ⟨y₅, hy₅T, hy₅r⟩ := exists_sq_mem_pair_T (r := 2) (j := j) (by decide) hj hS
    fun x hxS hxc hr ↦ hT_sub x hxS hxc (by omega) (by omega)
  have hchain1 := exists_mem_chain_shift hS (j := j)
    ([(0, (0 : Fin 2)), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1)] : List (Fin 5 × Fin 2))
    (fun p _ ↦ by have := p.2.isLt; omega) (by decide) (by decide) (by decide)
    (by simp) (by simp)
  have hchain3 := exists_mem_chain_shift hS (j := j)
    ([(0, (0 : Fin 2)), (1, 0), (2, 0), (3, 0), (3, 1), (4, 1)] : List (Fin 5 × Fin 2))
    (fun p _ ↦ by have := p.2.isLt; omega) (by decide) (by decide) (by decide)
    (by simp) (by simp)
  rcases hchain1 with ⟨p₁, hp₁L, hpm₁, hp₁S⟩
  rcases hchain3 with ⟨p₃, hp₃L, hpm₃, hp₃S⟩
  have hp₁T : (p₁.1, (⟨j + p₁.2.val, hpm₁⟩ : Fin m)) ∈ T := by
    simp only [T, U, Finset.mem_erase, Finset.mem_inter, Finset.mem_union, mem_gridColFinset]
    have hcols : (⟨j + p₁.2.val, hpm₁⟩ : Fin m) = ⟨j, by omega⟩ ∨
        (⟨j + p₁.2.val, hpm₁⟩ : Fin m) = ⟨j + 1, hj⟩ := by
      rcases p₁ with ⟨pr, pc⟩; fin_cases pc <;> simp [Fin.ext_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, hp₁S, hcols⟩ <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁L
        have h1 := congrArg Prod.fst h
        have h2 := congrArg (fun q ↦ q.2.val) h
        rcases hp₁L with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h1 h2
  have hp₃T : (p₃.1, (⟨j + p₃.2.val, hpm₃⟩ : Fin m)) ∈ T := by
    simp only [T, U, Finset.mem_erase, Finset.mem_inter, Finset.mem_union, mem_gridColFinset]
    have hcols : (⟨j + p₃.2.val, hpm₃⟩ : Fin m) = ⟨j, by omega⟩ ∨
        (⟨j + p₃.2.val, hpm₃⟩ : Fin m) = ⟨j + 1, hj⟩ := by
      rcases p₃ with ⟨pr, pc⟩; fin_cases pc <;> simp [Fin.ext_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, hp₃S, hcols⟩ <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₃L
        have h1 := congrArg Prod.fst h
        have h2 := congrArg (fun q ↦ q.2.val) h
        rcases hp₃L with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h1 h2
  have heq45 : y₄ = y₅ := hcard1 y₄ hy₄T y₅ hy₅T
  have heq14 : (p₁.1, (⟨j + p₁.2.val, hpm₁⟩ : Fin m)) = y₄ := hcard1 _ hp₁T y₄ hy₄T
  have heq34 : (p₃.1, (⟨j + p₃.2.val, hpm₃⟩ : Fin m)) = y₄ := hcard1 _ hp₃T y₄ hy₄T
  have hr2 : y₄.1.val = 2 := by
    have hfst := congrArg (fun q ↦ q.1.val) heq45
    omega
  have hp₁_fst : p₁.1 = 2 := Fin.ext ((congrArg (fun q ↦ q.1.val) heq14).trans hr2)
  have hp₃_fst : p₃.1 = 2 := Fin.ext ((congrArg (fun q ↦ q.1.val) heq34).trans hr2)
  have hp₁_eq : p₁ = (2, 1) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁L
    rcases hp₁L with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hp₁_fst ⊢
  have hp₃_eq : p₃ = (2, 0) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₃L
    rcases hp₃L with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hp₃_fst ⊢
  have hcol_eq : (⟨j + p₁.2.val, hpm₁⟩ : Fin m) = ⟨j + p₃.2.val, hpm₃⟩ :=
    (congrArg Prod.snd heq14).trans (congrArg Prod.snd heq34).symm
  have hval : j + p₁.2.val = j + p₃.2.val := congrArg Fin.val hcol_eq
  rw [hp₁_eq, hp₃_eq] at hval
  simp at hval

private lemma grid5_pair_ge_four {m : ℕ} {S : Finset (Fin 5 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    {j : ℕ} (hj : j + 1 < m) :
    4 ≤ gridColCard S j + gridColCard S (j + 1) := by
  have ha := mem_or_mem_of_adj_boundary_of_isPercolatingSet
    (u := (0, ⟨j, by omega⟩)) (v := (0, ⟨j + 1, hj⟩))
    (rectGrid_adj_col 0 (Or.inl rfl)) (by simp) (by simp) hS
  have he := mem_or_mem_of_adj_boundary_of_isPercolatingSet
    (u := (4, ⟨j, by omega⟩)) (v := (4, ⟨j + 1, hj⟩))
    (rectGrid_adj_col 4 (Or.inl rfl)) (by simp) (by simp) hS
  rcases ha with ha0 | ha1 <;> rcases he with he0 | he1
  · exact grid5_pair_case_left hS hj ha0 he0
  · let S' := S.image (rectGridRevRowIso 5 m)
    have hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S' : Set (Fin 5 × Fin m)) := by
      rw [Finset.coe_image]
      exact (PaperLib.SimpleGraph.Iso.isPercolatingSet_image_iff
        (rectGridRevRowIso 5 m) 3 (S : Set _)).mpr hS
    have h4 := grid5_pair_case_right hS' hj
      (Finset.mem_image.mpr ⟨(4, ⟨j + 1, hj⟩), he1, by simp [Fin.rev]⟩)
      (Finset.mem_image.mpr ⟨(0, ⟨j, by omega⟩), ha0, by simp [Fin.rev]⟩)
    rwa [gridColCard_image_revRow, gridColCard_image_revRow] at h4
  · exact grid5_pair_case_right hS hj ha1 he0
  · let S' := S.image (rectGridRevColIso 5 m)
    have hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S' : Set (Fin 5 × Fin m)) := by
      rw [Finset.coe_image]
      exact (PaperLib.SimpleGraph.Iso.isPercolatingSet_image_iff
        (rectGridRevColIso 5 m) 3 (S : Set _)).mpr hS
    have h4 := grid5_pair_case_left hS' (j := m - 2 - j) (by omega)
      (Finset.mem_image.mpr ⟨(0, ⟨j + 1, hj⟩), ha1, by
        ext <;> simp [Fin.rev]; omega⟩)
      (Finset.mem_image.mpr ⟨(4, ⟨j + 1, hj⟩), he1, by
        ext <;> simp [Fin.rev]; omega⟩)
    rw [gridColCard_image_revCol S (by omega), gridColCard_image_revCol S (by omega)] at h4
    have h1eq : m - 1 - (m - 2 - j) = j + 1 := by omega
    have h2eq : m - 1 - (m - 2 - j + 1) = j := by omega
    rw [h1eq, h2eq] at h4
    omega

/-- For any $3$-percolating finset `S` of `pathGraph 5 □ pathGraph m` and every `j` with
`j + 1 < m`, `4 ≤ gridColCard S j + gridColCard S (j + 1)`. -/
theorem grid5_claim6 {m : ℕ} {S : Finset (Fin 5 × Fin m)}
    (hS : IsPercolatingSet (pathGraph 5 □ pathGraph m) 3 (S : Set (Fin 5 × Fin m)))
    {j : ℕ} (hj : j + 1 < m) :
    4 ≤ gridColCard S j + gridColCard S (j + 1) := by
  have hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hS
  exact grid5_pair_ge_four hS' hj

/-- For `5 ≤ m`, the $3$-percolation number of `pathGraph 5 □ pathGraph m` is at least
`2 * m + 2`. -/
theorem grid5_claim7 {m : ℕ} (hm : 5 ≤ m) :
    2 * m + 2 ≤ percolationNumber (pathGraph 5 □ pathGraph m) 3 := by
  obtain ⟨S, hSmin, hno⟩ :=
    exists_min_three_grid_no_consec_nonCorner (n := 5) (m := m) (by decide) (by omega)
  have hScard : S.card = percolationNumber (pathGraph 5 □ pathGraph m) 3 := by
    simpa using hSmin.ncard_eq
  rw [← hScard, card_eq_sum_Ico_gridColCard]
  have ha := grid5_claim5a hm hSmin hno
  have hb := grid5_claim5b hm hSmin hno
  have hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hSmin.isPercolatingSet
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm_eq : m = 2 * k := by omega
    have hsplit1 : Finset.Ico 0 m = ({0} ∪ Finset.Ico 1 (m - 1)) ∪ {m - 1} := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    have hd1 : Disjoint {0} (Finset.Ico 1 (m - 1)) := by simp
    have hd2 : Disjoint ({0} ∪ Finset.Ico 1 (m - 1)) {m - 1} := by
      simp only [Finset.disjoint_singleton_right, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_Ico]
      omega
    rw [hsplit1, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton,
      Finset.sum_singleton]
    have hmid : 4 * (k - 1) ≤ ∑ j ∈ Finset.Ico 1 (m - 1), gridColCard S j := by
      have hm1 : m - 1 = 1 + 2 * (k - 1) := by omega
      rw [hm1, sum_Ico_pair_blocks (gridColCard S) 1 (k - 1)]
      calc 4 * (k - 1) = ∑ _t ∈ Finset.range (k - 1), 4 := by simp [Nat.mul_comm]
        _ ≤ ∑ t ∈ Finset.range (k - 1),
            (gridColCard S (1 + 2 * t) + gridColCard S (1 + 2 * t + 1)) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [Finset.mem_range] at ht
          exact grid5_pair_ge_four hS' (by omega)
    omega
  · have hm_eq : m = 2 * k + 1 := by omega
    have hsplit1 : Finset.Ico 0 m = (Finset.Ico 0 2 ∪ Finset.Ico 2 (m - 1)) ∪ {m - 1} := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    have hd1 : Disjoint (Finset.Ico 0 2) (Finset.Ico 2 (m - 1)) :=
      Finset.Ico_disjoint_Ico_consecutive 0 2 (m - 1)
    have hd2 : Disjoint (Finset.Ico 0 2 ∪ Finset.Ico 2 (m - 1)) {m - 1} := by
      simp only [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hsplit1, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hfirst2 : ∑ j ∈ Finset.Ico 0 2, gridColCard S j = gridColCard S 0 + gridColCard S 1 := by
      have h2 : (2 : ℕ) = 0 + 2 * 1 := by decide
      rw [h2, sum_Ico_pair_blocks (gridColCard S) 0 1, Finset.sum_range_one]
    have hmid : 4 * (k - 1) ≤ ∑ j ∈ Finset.Ico 2 (m - 1), gridColCard S j := by
      have hm1 : m - 1 = 2 + 2 * (k - 1) := by omega
      rw [hm1, sum_Ico_pair_blocks (gridColCard S) 2 (k - 1)]
      calc 4 * (k - 1) = ∑ _t ∈ Finset.range (k - 1), 4 := by simp [Nat.mul_comm]
        _ ≤ ∑ t ∈ Finset.range (k - 1),
            (gridColCard S (2 + 2 * t) + gridColCard S (2 + 2 * t + 1)) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [Finset.mem_range] at ht
          exact grid5_pair_ge_four hS' (by omega)
    omega

/-- For odd `5 ≤ m`, the $3$-percolation number of `pathGraph 5 □ pathGraph m` equals
`2 * m + 2`. -/
theorem grid5_claim8 {m : ℕ} (hm : 5 ≤ m) (hodd : Odd m) :
    percolationNumber (pathGraph 5 □ pathGraph m) 3 = 2 * m + 2 := by
  refine le_antisymm ?_ (grid5_claim7 hm)
  have hperc : IsPercolatingSet (pathGraph 5 □ pathGraph m) 3
      (targetOdd5 m : Set (Fin 5 × Fin m)) := by
    rw [← rectGridGraph_eq_boxProd]; exact isPercolatingSet_targetOdd5 hm hodd
  exact (percolationNumber_le_of_isPercolatingSet hperc).trans_eq
    (card_targetOdd5 hm)

end Grid5xmLowerAndOdd

end Papers.arxiv_2307_14033
