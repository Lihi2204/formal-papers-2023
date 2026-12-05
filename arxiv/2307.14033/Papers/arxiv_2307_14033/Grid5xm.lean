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
public import Papers.arxiv_2307_14033.Grid5xmEvenBase
public import Papers.arxiv_2307_14033.Grid5xmSubclaims

/-!
# $3$-Neighbor Bootstrap Percolation in $5 \times m$ Grids: Even $m$ and Theorem 2.2

Formalizes Subclaim 9.4, Claims 9–10, and Theorem 2.2 of Jaka Hedžet and Michael A. Henning
(`arXiv:2307.14033v1`, 2023-07-26).

## Main declarations

- `Papers.arxiv_2307_14033.grid5_subclaim9_4`: Subclaim 9.4.
- `Papers.arxiv_2307_14033.grid5_claim9`: Claim 9.
- `Papers.arxiv_2307_14033.grid5_claim10`: Claim 10.
- `Papers.arxiv_2307_14033.percolationNumber_three_pathBox_five`: Theorem 2.2.

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  - `\label{c:claim9.4}`: `Papers.arxiv_2307_14033.grid5_subclaim9_4`
  - `\label{c:claim9}`: `Papers.arxiv_2307_14033.grid5_claim9`
  - `\label{c:claim10}`: `Papers.arxiv_2307_14033.grid5_claim10`
  - `\label{thm:5xm}`: `Papers.arxiv_2307_14033.percolationNumber_three_pathBox_five`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 1. Subclaim 9.4 -/

section Grid5xmSubclaims

private lemma z_chain_contra {m : ℕ} (hm : 5 ≤ m) {S : Finset (Fin 5 × Fin m)}
    (hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    (hm1 : (1, ⟨m - 1, by omega⟩) ∉ S ∧ (3, ⟨m - 1, by omega⟩) ∉ S)
    (hb : (1, ⟨m - 2, by omega⟩) ∉ S) (hc : (2, ⟨m - 2, by omega⟩) ∉ S)
    (hd : (3, ⟨m - 2, by omega⟩) ∉ S) : False := by
  have hch := exists_mem_chain_shift_bd hS' (j := m - 2) (by omega)
    ([(1, (1 : Fin 2)), (1, 0), (2, 0), (3, 0), (3, 1)] : List (Fin 5 × Fin 2))
    (by decide) (by decide) (by decide)
    (by simp [show m - 2 + 1 + 1 = m by omega]) (by simp [show m - 2 + 1 + 1 = m by omega])
  rcases hch with ⟨p, hpL, _, hpS⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
  rcases hpL with rfl | rfl | rfl | rfl | rfl
  · exact hm1.1 (by convert hpS using 2; exact Fin.ext (by dsimp; omega))
  · exact hb (by convert hpS using 2)
  · exact hc (by convert hpS using 2)
  · exact hd (by convert hpS using 2)
  · exact hm1.2 (by convert hpS using 2; exact Fin.ext (by dsimp; omega))

private lemma subclaim9_4_gen {m : ℕ} (hm : 5 ≤ m) (heven : Even m)
    {S : Finset (Fin 5 × Fin m)}
    (hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    (hcol2 : ∀ j : ℕ, 1 ≤ j → j + 1 < m → gridColCard S j = 2)
    (hm1 : (1, ⟨m - 1, by omega⟩) ∉ S ∧ (3, ⟨m - 1, by omega⟩) ∉ S)
    {k₀ : ℕ} (hk₀_odd : k₀ % 2 = 1) (hk₀_ge : 3 ≤ k₀) (hk₀_lt : k₀ + 2 < m)
    (hb : (1, ⟨k₀, by omega⟩) ∈ S) (hc : (2, ⟨k₀, by omega⟩) ∈ S) : False := by
  have hm_even : m % 2 = 0 := by rcases heven with ⟨t, rfl⟩; omega
  have hVk₀ : ∀ r : Fin 5, (r, ⟨k₀, by omega⟩) ∈ S ↔ r = 1 ∨ r = 2 :=
    col_eq_two_mem_iff (by omega) (hcol2 k₀ (by omega) (by omega)) (by decide) hb hc
  have hstep : ∀ k : ℕ, k₀ + 1 ≤ k → (hk : k + 1 < m) →
      if (k - k₀) % 2 = 1 then (0, ⟨k, by omega⟩) ∈ S ∧ (4, ⟨k, by omega⟩) ∈ S ∧
        (1, ⟨k, by omega⟩) ∉ S ∧ (2, ⟨k, by omega⟩) ∉ S ∧ (3, ⟨k, by omega⟩) ∉ S
      else (1, ⟨k, by omega⟩) ∈ S ∧ (3, ⟨k, by omega⟩) ∈ S ∧
        (0, ⟨k, by omega⟩) ∉ S ∧ (2, ⟨k, by omega⟩) ∉ S ∧ (4, ⟨k, by omega⟩) ∉ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk1 hk2
      split_ifs with hdiff
      · rcases Nat.eq_or_lt_of_le hk1 with rfl | hkgt
        · have ha1 : (0, ⟨k₀ + 1, by omega⟩) ∈ S := by
            rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
                (u := (0, ⟨k₀, by omega⟩)) (v := (0, ⟨k₀ + 1, by omega⟩))
                (rectGrid_adj_col 0 (Or.inl rfl)) (by simp) (by simp) hS' with h | h
            · exact ((by simp [hVk₀] : (0, ⟨k₀, by omega⟩) ∉ S) h).elim
            · exact h
          have he1 : (4, ⟨k₀ + 1, by omega⟩) ∈ S := by
            rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
                (u := (4, ⟨k₀, by omega⟩)) (v := (4, ⟨k₀ + 1, by omega⟩))
                (rectGrid_adj_col 4 (Or.inl rfl)) (by simp) (by simp) hS' with h | h
            · exact ((by simp [hVk₀] : (4, ⟨k₀, by omega⟩) ∉ S) h).elim
            · exact h
          have hV1 := col_eq_two_mem_iff (by omega) (hcol2 (k₀ + 1) (by omega) (by omega))
            (by decide) ha1 he1
          exact ⟨ha1, he1, by simp [hV1], by simp [hV1], by simp [hV1]⟩
        · have hk_prev := ih (k - 1) (by omega) (by omega) (by omega)
          have hpev : ¬ (k - 1 - k₀) % 2 = 1 := by omega
          simp only [hpev, ↓reduceIte] at hk_prev
          obtain ⟨_, _, ha_p, hc_p, he_p⟩ := hk_prev
          have ha_k : (0, ⟨k, by omega⟩) ∈ S := by
            rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
                (u := (0, ⟨k - 1, by omega⟩)) (v := (0, ⟨k, by omega⟩))
                (rectGrid_adj_col 0 (Or.inl (by dsimp; omega))) (by simp) (by simp) hS' with
                h | h
            · exact (ha_p h).elim
            · exact h
          have he_k : (4, ⟨k, by omega⟩) ∈ S := by
            rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
                (u := (4, ⟨k - 1, by omega⟩)) (v := (4, ⟨k, by omega⟩))
                (rectGrid_adj_col 4 (Or.inl (by dsimp; omega))) (by simp) (by simp) hS' with
                h | h
            · exact (he_p h).elim
            · exact h
          have hVk_iff := col_eq_two_mem_iff (by omega) (hcol2 k (by omega) (by omega))
            (by decide) ha_k he_k
          exact ⟨ha_k, he_k, by simp [hVk_iff], by simp [hVk_iff], by simp [hVk_iff]⟩
      · have hk2_ge : k₀ + 2 ≤ k := by omega
        have hk_prev := ih (k - 1) (by omega) (by omega) (by omega)
        have hpodd : (k - 1 - k₀) % 2 = 1 := by omega
        simp only [hpodd, ↓reduceIte] at hk_prev
        obtain ⟨_, _, hb_p, hc_p, hd_p⟩ := hk_prev
        have hsq1 : (1, ⟨k, by omega⟩) ∈ S ∨ (2, ⟨k, by omega⟩) ∈ S := by
          have h := sq_next_mem hS' (r₀ := 1) (r₁ := 2) rfl (j := k - 1) (by omega) hb_p hc_p
          convert h using 2 <;> exact Prod.ext rfl (Fin.ext (by dsimp; omega))
        have hsq2 : (2, ⟨k, by omega⟩) ∈ S ∨ (3, ⟨k, by omega⟩) ∈ S := by
          have h := sq_next_mem hS' (r₀ := 2) (r₁ := 3) rfl (j := k - 1) (by omega) hc_p hd_p
          convert h using 2 <;> exact Prod.ext rfl (Fin.ext (by dsimp; omega))
        have hk1_s := ih (k₀ + 1) (by omega) le_rfl (by omega)
        have hk1_odd : (k₀ + 1 - k₀) % 2 = 1 := by omega
        simp only [hk1_odd, ↓reduceIte] at hk1_s
        have hR : ∀ t, k₀ + 1 ≤ t → t ≤ k - 1 → ∀ ht : t < m, (2, ⟨t, ht⟩) ∈ S → False := by
          intro t ht1 htk ht htS
          have ht_s := ih t (by omega) ht1 (by omega)
          by_cases hto : (t - k₀) % 2 = 1
          · simp only [hto, ↓reduceIte] at ht_s; exact ht_s.2.2.2.1 htS
          · simp only [hto, ↓reduceIte] at ht_s; exact ht_s.2.2.2.1 htS
        have hT1 : (3, ⟨k, by omega⟩) ∈ S ∨ (4, ⟨k, by omega⟩) ∈ S := by
          by_cases hk2_eq : k = k₀ + 2
          · subst hk2_eq
            exact chain_433_step2_to_34 hS' (by omega) (by simp [hVk₀]) (by simp [hVk₀]) hd_p
          · exact chain_from_433_to_34 hS' (k₀ := k₀) (k := k) (by omega) (by omega)
              (by simp [hVk₀]) (by simp [hVk₀]) hk1_s.2.2.2.2 hd_p hR
        have hT3 : (1, ⟨k, by omega⟩) ∈ S ∨ (0, ⟨k, by omega⟩) ∈ S := by
          by_cases hk2_eq : k = k₀ + 2
          · subst hk2_eq
            have hch := exists_mem_chain_shift_bd hS' (j := k₀) (by omega)
              ([(4, (0 : Fin 3)), (3, 0), (3, 1), (2, 1), (1, 1), (1, 2), (0, 2)] :
                List (Fin 5 × Fin 3))
              (by decide) (by decide) (by decide) (by simp) (by simp)
            rcases hch with ⟨p, hpL, _, hpS⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
            rcases hpL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ((by simp [hVk₀] : (4, ⟨k₀, by omega⟩) ∉ S) (by convert hpS using 2)).elim
            · exact ((by simp [hVk₀] : (3, ⟨k₀, by omega⟩) ∉ S) (by convert hpS using 2)).elim
            · exact (hd_p (by convert hpS using 2; exact Fin.ext (by simp))).elim
            · exact (hc_p (by convert hpS using 2; exact Fin.ext (by simp))).elim
            · exact (hb_p (by convert hpS using 2; exact Fin.ext (by simp))).elim
            · exact Or.inl (by convert hpS using 2)
            · exact Or.inr (by convert hpS using 2)
          · exact chain_from_433_to_10 hS' (k₀ := k₀) (k := k) (by omega) (by omega)
              (by simp [hVk₀]) (by simp [hVk₀]) hk1_s.2.2.2.2 hb_p hR
        have hb_k : (1, ⟨k, by omega⟩) ∈ S := by
          by_contra hnb
          exact not_three_in_col_of_eq_two (by omega) (hcol2 k (by omega) (by omega))
            (by decide) (by decide) (by decide)
            (hT3.resolve_left hnb) (hsq1.resolve_left hnb)
            (hT1.resolve_left fun hd ↦ not_three_in_col_of_eq_two (by omega)
              (hcol2 k (by omega) (by omega)) (by decide) (by decide) (by decide)
              (hT3.resolve_left hnb) (hsq1.resolve_left hnb) hd)
        have hd_k : (3, ⟨k, by omega⟩) ∈ S := by
          by_contra hnd
          exact not_three_in_col_of_eq_two (by omega) (hcol2 k (by omega) (by omega))
            (by decide) (by decide) (by decide)
            hb_k (hsq2.resolve_right hnd) (hT1.resolve_left hnd)
        have hVk_iff := col_eq_two_mem_iff (by omega) (hcol2 k (by omega) (by omega))
          (by decide) hb_k hd_k
        exact ⟨hb_k, hd_k, by simp [hVk_iff], by simp [hVk_iff], by simp [hVk_iff]⟩
  have hm2_s := hstep (m - 2) (by omega) (by omega)
  have hm2_odd : (m - 2 - k₀) % 2 = 1 := by omega
  simp only [hm2_odd, ↓reduceIte] at hm2_s
  exact z_chain_contra hm hS' hm1 hm2_s.2.2.1 hm2_s.2.2.2.1 hm2_s.2.2.2.2

/-- For even `5 ≤ m`, no minimum $3$-percolating finset `S` of `pathGraph 5 □ pathGraph m`
satisfying `NoThreeConsecNonCornerBoundary` and `S.card = 2 * m + 2` contains `(1, 1)`, `(1, 3)`,
and `(2, 3)`. -/
theorem grid5_subclaim9_4 {m : ℕ} (hm : 5 ≤ m) (heven : Even m) {S : Finset (Fin 5 × Fin m)}
    (hS : IsMinPercolatingSet (pathGraph 5 □ pathGraph m) 3 (S : Set (Fin 5 × Fin m)))
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 5 × Fin m)))
    (hcard : S.card = 2 * m + 2)
    (hb1 : (1, ⟨1, by omega⟩) ∈ S) (hb3 : (1, ⟨3, by omega⟩) ∈ S)
    (hc3 : (2, ⟨3, by omega⟩) ∈ S) : False := by
  have hm6 : 6 ≤ m := by rcases heven with ⟨k, rfl⟩; omega
  have hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hS.isPercolatingSet
  obtain ⟨hcol2, hm1, _⟩ := col12_setup_of_claim9 hm heven hS hno hcard hb1
  exact subclaim9_4_gen hm heven hS' hcol2 hm1 rfl le_rfl (by omega) hb3 hc3

private lemma step_col13_of_even04 {m : ℕ} (hm : 5 ≤ m) (heven : Even m)
    {S : Finset (Fin 5 × Fin m)}
    (hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 5 × Fin m)))
    (hcol2 : ∀ j : ℕ, 1 ≤ j → j + 1 < m → gridColCard S j = 2)
    (hm1 : (1, ⟨m - 1, by omega⟩) ∉ S ∧ (3, ⟨m - 1, by omega⟩) ∉ S)
    {k₀ : ℕ} (hk₀_odd : k₀ % 2 = 1) (hk₀_ge : 3 ≤ k₀) (hk₀_lt : k₀ + 2 < m)
    (hprev : (0, ⟨k₀ - 1, by omega⟩) ∈ S ∧ (4, ⟨k₀ - 1, by omega⟩) ∈ S) :
    (1, ⟨k₀, by omega⟩) ∈ S ∧ (3, ⟨k₀, by omega⟩) ∈ S := by
  have hVp : ∀ r : Fin 5, (r, ⟨k₀ - 1, by omega⟩) ∈ S ↔ r = 0 ∨ r = 4 :=
    col_eq_two_mem_iff (by omega) (hcol2 (k₀ - 1) (by omega) (by omega)) (by decide)
      hprev.1 hprev.2
  have hsq1 : (1, ⟨k₀, by omega⟩) ∈ S ∨ (2, ⟨k₀, by omega⟩) ∈ S := by
    have h := sq_next_mem hS' (r₀ := 1) (r₁ := 2) rfl (j := k₀ - 1) (by omega)
      (by simp [hVp]) (by simp [hVp])
    convert h using 2 <;> exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  have hsq2 : (2, ⟨k₀, by omega⟩) ∈ S ∨ (3, ⟨k₀, by omega⟩) ∈ S := by
    have h := sq_next_mem hS' (r₀ := 2) (r₁ := 3) rfl (j := k₀ - 1) (by omega)
      (by simp [hVp]) (by simp [hVp])
    convert h using 2 <;> exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  by_cases he : (4, ⟨k₀, by omega⟩) ∈ S
  · have hc : (2, ⟨k₀, by omega⟩) ∈ S := by
      by_contra hnc
      exact not_three_in_col_of_eq_two (by omega) (hcol2 k₀ (by omega) (by omega))
        (by decide) (by decide) (by decide)
        (hsq1.resolve_right hnc) (hsq2.resolve_left hnc) he
    let S' := S.image (rectGridRevRowIso 5 m)
    have hS'p : IsPercolatingSet (rectGridGraph 5 m) 3 (S' : Set _) := by
      rw [Finset.coe_image]
      exact (PaperLib.SimpleGraph.Iso.isPercolatingSet_image_iff
        (rectGridRevRowIso 5 m) 3 (S : Set _)).mpr hS'
    have hS'no : NoThreeConsecNonCornerBoundary (S' : Set (Fin 5 × Fin m)) := by
      rw [Finset.coe_image]; exact noThreeConsecNonCornerBoundary_image_revRow hno
    have hcol2' : ∀ j, 1 ≤ j → j + 1 < m → gridColCard S' j = 2 := fun j hj1 hj2 ↦ by
      rw [gridColCard_image_revRow]; exact hcol2 j hj1 hj2
    have hm1' : (1, ⟨m - 1, by omega⟩) ∉ S' ∧ (3, ⟨m - 1, by omega⟩) ∉ S' :=
      ⟨fun h ↦ hm1.2 ((mem_image_revRow (r := 1)).mp h),
       fun h ↦ hm1.1 ((mem_image_revRow (r := 3)).mp h)⟩
    have hprev' : (0, ⟨k₀ - 1, by omega⟩) ∈ S' ∧ (4, ⟨k₀ - 1, by omega⟩) ∈ S' :=
      ⟨(mem_image_revRow (r := 0)).mpr hprev.2, (mem_image_revRow (r := 4)).mpr hprev.1⟩
    exact (subclaim9_3_gen hm heven hS'p hS'no hcol2' hm1' hk₀_odd hk₀_ge hk₀_lt hprev'
      ((mem_image_revRow (r := 0)).mpr he) ((mem_image_revRow (r := 2)).mpr hc)).elim
  · have hb : (1, ⟨k₀, by omega⟩) ∈ S := by
      by_contra hnb
      have hc : (2, ⟨k₀, by omega⟩) ∈ S := hsq1.resolve_left hnb
      by_cases ha : (0, ⟨k₀, by omega⟩) ∈ S
      · exact subclaim9_3_gen hm heven hS' hno hcol2 hm1 hk₀_odd hk₀_ge hk₀_lt hprev ha hc
      · have hpos : 0 < ((S ∩ gridColFinset ⟨k₀, by omega⟩).erase (2, ⟨k₀, by omega⟩)).card := by
          rw [Finset.card_erase_of_mem (by simp [hc]), ← gridColCard_lt _ (by omega),
            hcol2 k₀ (by omega) (by omega)]
          decide
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_erase, Finset.mem_inter, mem_gridColFinset] at hu
        rcases u with ⟨ur, uc⟩
        have huc : uc = ⟨k₀, by omega⟩ := hu.2.2
        rw [huc] at hu
        have hd : (3, ⟨k₀, by omega⟩) ∈ S := by
          fin_cases ur
          · exact (ha hu.2.1).elim
          · exact (hnb hu.2.1).elim
          · exact (hu.1 rfl).elim
          · exact hu.2.1
          · exact (he hu.2.1).elim
        let S' := S.image (rectGridRevRowIso 5 m)
        have hS'p : IsPercolatingSet (rectGridGraph 5 m) 3 (S' : Set _) := by
          rw [Finset.coe_image]
          exact (PaperLib.SimpleGraph.Iso.isPercolatingSet_image_iff
            (rectGridRevRowIso 5 m) 3 (S : Set _)).mpr hS'
        have hcol2' : ∀ j, 1 ≤ j → j + 1 < m → gridColCard S' j = 2 := fun j hj1 hj2 ↦ by
          rw [gridColCard_image_revRow]; exact hcol2 j hj1 hj2
        have hm1' : (1, ⟨m - 1, by omega⟩) ∉ S' ∧ (3, ⟨m - 1, by omega⟩) ∉ S' :=
          ⟨fun h ↦ hm1.2 ((mem_image_revRow (r := 1)).mp h),
           fun h ↦ hm1.1 ((mem_image_revRow (r := 3)).mp h)⟩
        exact subclaim9_4_gen hm heven hS'p hcol2' hm1' hk₀_odd hk₀_ge hk₀_lt
          ((mem_image_revRow (r := 1)).mpr hd) ((mem_image_revRow (r := 2)).mpr hc)
    have hd : (3, ⟨k₀, by omega⟩) ∈ S := by
      by_contra hnd
      exact subclaim9_4_gen hm heven hS' hcol2 hm1 hk₀_odd hk₀_ge hk₀_lt hb
        (hsq2.resolve_right hnd)
    exact ⟨hb, hd⟩

end Grid5xmSubclaims

/-! ### 3. Claim 9, Claim 10, and Theorem 2.2 -/

section Grid5xmMain

private lemma grid5_claim9_of_b1 {m : ℕ} (hm : 5 ≤ m) (heven : Even m)
    {S : Finset (Fin 5 × Fin m)}
    (hS : IsMinPercolatingSet (pathGraph 5 □ pathGraph m) 3 (S : Set (Fin 5 × Fin m)))
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 5 × Fin m)))
    (hcard : S.card = 2 * m + 2) (hb1 : (1, ⟨1, by omega⟩) ∈ S) : False := by
  have hm6 : 6 ≤ m := by rcases heven with ⟨k, rfl⟩; omega
  have hm_even : m % 2 = 0 := by rcases heven with ⟨k, rfl⟩; omega
  have hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hS.isPercolatingSet
  obtain ⟨hcol2, hm1, ha2, he2⟩ := col12_setup_of_claim9 hm heven hS hno hcard hb1
  have hstep : ∀ k : ℕ, 2 ≤ k → (hk : k + 1 < m) →
      if k % 2 = 0 then (0, ⟨k, by omega⟩) ∈ S ∧ (4, ⟨k, by omega⟩) ∈ S ∧
        (1, ⟨k, by omega⟩) ∉ S ∧ (2, ⟨k, by omega⟩) ∉ S ∧ (3, ⟨k, by omega⟩) ∉ S
      else (1, ⟨k, by omega⟩) ∈ S ∧ (3, ⟨k, by omega⟩) ∈ S ∧
        (0, ⟨k, by omega⟩) ∉ S ∧ (2, ⟨k, by omega⟩) ∉ S ∧ (4, ⟨k, by omega⟩) ∉ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk2 hklt
      split_ifs with hevk
      · rcases Nat.eq_or_lt_of_le hk2 with rfl | hkgt
        · have hV2 := col_eq_two_mem_iff (by omega) (hcol2 2 (by decide) (by omega))
            (by decide) ha2 he2
          exact ⟨ha2, he2, by simp [hV2], by simp [hV2], by simp [hV2]⟩
        · have hk_prev := ih (k - 1) (by omega) (by omega) (by omega)
          have hodd_p : ¬ (k - 1) % 2 = 0 := by omega
          simp only [hodd_p, ↓reduceIte] at hk_prev
          obtain ⟨_, _, ha_p, _, he_p⟩ := hk_prev
          have ha_k : (0, ⟨k, by omega⟩) ∈ S := by
            rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
                (u := (0, ⟨k - 1, by omega⟩)) (v := (0, ⟨k, by omega⟩))
                (rectGrid_adj_col 0 (Or.inl (by dsimp; omega))) (by simp) (by simp) hS' with
                h | h
            · exact (ha_p h).elim
            · exact h
          have he_k : (4, ⟨k, by omega⟩) ∈ S := by
            rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
                (u := (4, ⟨k - 1, by omega⟩)) (v := (4, ⟨k, by omega⟩))
                (rectGrid_adj_col 4 (Or.inl (by dsimp; omega))) (by simp) (by simp) hS' with
                h | h
            · exact (he_p h).elim
            · exact h
          have hVk_iff := col_eq_two_mem_iff (by omega) (hcol2 k (by omega) (by omega))
            (by decide) ha_k he_k
          exact ⟨ha_k, he_k, by simp [hVk_iff], by simp [hVk_iff], by simp [hVk_iff]⟩
      · have hk_prev := ih (k - 1) (by omega) (by omega) (by omega)
        have hev_p : (k - 1) % 2 = 0 := by omega
        simp only [hev_p, ↓reduceIte] at hk_prev
        have hk_lt2 : k + 2 < m := by omega
        obtain ⟨hb_k, hd_k⟩ := step_col13_of_even04 hm heven hS' hno hcol2 hm1 (k₀ := k)
          (by omega) (by omega) hk_lt2 ⟨hk_prev.1, hk_prev.2.1⟩
        have hVk_iff := col_eq_two_mem_iff (by omega) (hcol2 k (by omega) (by omega))
          (by decide) hb_k hd_k
        exact ⟨hb_k, hd_k, by simp [hVk_iff], by simp [hVk_iff], by simp [hVk_iff]⟩
  have hm2_s := hstep (m - 2) (by omega) (by omega)
  have hm2_ev : (m - 2) % 2 = 0 := by omega
  simp only [hm2_ev, ↓reduceIte] at hm2_s
  exact z_chain_contra hm hS' hm1 hm2_s.2.2.1 hm2_s.2.2.2.1 hm2_s.2.2.2.2

/-- For even `5 ≤ m`, the $3$-percolation number of `pathGraph 5 □ pathGraph m` is at least
`2 * m + 3`. -/
theorem grid5_claim9 {m : ℕ} (hm : 5 ≤ m) (heven : Even m) :
    2 * m + 3 ≤ percolationNumber (pathGraph 5 □ pathGraph m) 3 := by
  have hm6 : 6 ≤ m := by rcases heven with ⟨k, rfl⟩; omega
  have hge := grid5_claim7 hm
  by_contra! hlt
  have hperc_eq : percolationNumber (pathGraph 5 □ pathGraph m) 3 = 2 * m + 2 := by omega
  obtain ⟨S, hSmin, hno⟩ :=
    exists_min_three_grid_no_consec_nonCorner (n := 5) (m := m) (by decide) (by omega)
  have hcard : S.card = 2 * m + 2 := by
    have hs : S.card = percolationNumber (pathGraph 5 □ pathGraph m) 3 := by
      simpa using hSmin.ncard_eq
    omega
  have hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hSmin.isPercolatingSet
  have hcol2 : gridColCard S 1 = 2 := grid5_subclaim9_1 hm heven hSmin hno hcard le_rfl (by omega)
  obtain ⟨_, hc0, _, hb0, hd0, _, _, _, _, _⟩ := grid5_claim9_col0_last hm heven hSmin hno hcard
  obtain ⟨_, _, hwithc, _⟩ := col0_five_structure (by omega) hS' hno
  have h1 := (hwithc hc0).2.2.1
  have h2 := (hwithc hc0).2.2.2
  have hb_or_d : (1, ⟨1, by omega⟩) ∈ S ∨ (3, ⟨1, by omega⟩) ∈ S := by
    by_contra hneither
    rw [not_or] at hneither
    have ha1 : (0, ⟨1, by omega⟩) ∈ S := h1.resolve_right hneither.1
    have he1 : (4, ⟨1, by omega⟩) ∈ S := h2.resolve_right hneither.2
    have hV1 := col_eq_two_mem_iff (by omega) hcol2 (by decide) ha1 he1
    have hc1 : (2, ⟨1, by omega⟩) ∉ S := by simp [hV1]
    have hch := exists_mem_chain_shift_bd hS' (j := 0) (by omega)
      ([(1, (0 : Fin 2)), (1, 1), (2, 1), (3, 1), (3, 0)] : List (Fin 5 × Fin 2))
      (by decide) (by decide) (by decide) (by simp) (by simp)
    rcases hch with ⟨p, hpL, _, hpS⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
    rcases hpL with rfl | rfl | rfl | rfl | rfl
    · exact hb0 hpS
    · exact hneither.1 hpS
    · exact hc1 hpS
    · exact hneither.2 hpS
    · exact hd0 hpS
  rcases hb_or_d with hb1 | hd1
  · exact grid5_claim9_of_b1 hm heven hSmin hno hcard hb1
  · let S' := S.image (rectGridRevRowIso 5 m)
    have hS'min : IsMinPercolatingSet (pathGraph 5 □ pathGraph m) 3 (S' : Set (Fin 5 × Fin m)) := by
      rw [← rectGridGraph_eq_boxProd, Finset.coe_image]
      rw [← rectGridGraph_eq_boxProd] at hSmin
      exact (PaperLib.SimpleGraph.Iso.isMinPercolatingSet_image_iff
        (rectGridRevRowIso 5 m) 3 (S : Set _)).mpr hSmin
    have hS'no : NoThreeConsecNonCornerBoundary (S' : Set (Fin 5 × Fin m)) := by
      rw [Finset.coe_image]; exact noThreeConsecNonCornerBoundary_image_revRow hno
    have hcard' : S'.card = 2 * m + 2 := by
      rw [Finset.card_image_of_injective _ (rectGridRevRowIso 5 m).injective]; exact hcard
    exact grid5_claim9_of_b1 hm heven hS'min hS'no hcard'
      (Finset.mem_image.mpr ⟨(3, ⟨1, by omega⟩), hd1, by simp [Fin.rev]⟩)

/-- For even `5 ≤ m`, the $3$-percolation number of `pathGraph 5 □ pathGraph m` equals
`2 * m + 3`. -/
theorem grid5_claim10 {m : ℕ} (hm : 5 ≤ m) (heven : Even m) :
    percolationNumber (pathGraph 5 □ pathGraph m) 3 = 2 * m + 3 := by
  refine le_antisymm ?_ (grid5_claim9 hm heven)
  have hperc : IsPercolatingSet (pathGraph 5 □ pathGraph m) 3
      (targetEven5 m : Set (Fin 5 × Fin m)) := by
    rw [← rectGridGraph_eq_boxProd]; exact isPercolatingSet_targetEven5 hm heven
  exact (percolationNumber_le_of_isPercolatingSet hperc).trans_eq
    (card_targetEven5 hm)

/-- For all `5 ≤ m`, the $3$-percolation number of `pathGraph 5 □ pathGraph m` equals `2 * m + 2`
when `m` is odd and `2 * m + 3` when `m` is even. -/
theorem percolationNumber_three_pathBox_five {m : ℕ} (hm : 5 ≤ m) :
    percolationNumber (pathGraph 5 □ pathGraph m) 3 =
      if Odd m then 2 * m + 2 else 2 * m + 3 := by
  split_ifs with hodd
  · exact grid5_claim8 hm hodd
  · rw [Nat.not_odd_iff_even] at hodd
    exact grid5_claim10 hm hodd

end Grid5xmMain

end Papers.arxiv_2307_14033
