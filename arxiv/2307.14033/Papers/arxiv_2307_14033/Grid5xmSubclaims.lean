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

/-!
# $3$-Neighbor Bootstrap Percolation in $5 \times m$ Grids: Subclaims 9.2 and 9.3

Formalizes Subclaims 9.2 and 9.3 and shared
`4`-row chain propagation lemmas for even $m \ge 5$ (`arXiv:2307.14033v1`, Section 3.2).

## Main declarations

- `Papers.arxiv_2307_14033.grid5_subclaim9_2`: Subclaim 9.2.
- `Papers.arxiv_2307_14033.grid5_subclaim9_3`: Subclaim 9.3.

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  - `\label{c:claim9.2}`: `Papers.arxiv_2307_14033.grid5_subclaim9_2`
  - `\label{c:claim9.3}`: `Papers.arxiv_2307_14033.grid5_subclaim9_3`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 1. Subclaims 9.2 and 9.3 -/

section Grid5xmSubclaims

private lemma subclaim9_2_chain_from_30 {m : ℕ} {S : Finset (Fin 5 × Fin m)}
    (hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    {q₀ : ℕ} (hq1 : 1 ≤ q₀) (hqm : q₀ < m)
    (hd0 : (3, ⟨0, by omega⟩) ∉ S) (hd1 : (3, ⟨1, by omega⟩) ∉ S)
    (hR : ∀ t, 1 ≤ t → t ≤ q₀ → ∀ ht : t < m, (2, ⟨t, ht⟩) ∈ S → False)
    (Q : List (Fin 5 × Fin m)) (hQne : Q ≠ []) (hQnd : Q.Nodup)
    (hQch : Q.IsChain (rectGridGraph 5 m).Adj)
    (hQno2 : ∀ q ∈ Q, q.1 ≠ 2)
    (hPQdisj : ∀ x ∈ ([(3, ⟨0, by omega⟩), (3, ⟨1, by omega⟩)] : List (Fin 5 × Fin m)),
      x ∈ Q → False)
    (hRQ : (rectGridGraph 5 m).Adj (2, ⟨q₀, hqm⟩) (Q.head hQne))
    (hQlast : isGridBoundary (Q.getLast hQne)) :
    ∃ q ∈ Q, q ∈ S := by
  have hch := exists_mem_chain_three_parts hS'
    [(3, ⟨0, by omega⟩), (3, ⟨1, by omega⟩)] Q 1 q₀ hq1 hqm (by simp)
    (List.length_pos_iff.mpr hQne)
    (by simp [List.nodup_cons, Prod.ext_iff, Fin.ext_iff]) hQnd
    (by refine List.isChain_cons_cons.mpr ⟨rectGrid_adj_col 3 (Or.inl rfl), by simp⟩) hQch
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact (by decide : (3 : Fin 5) ≠ 2))
    hQno2 hPQdisj (rectGrid_adj_row ⟨1, by omega⟩ (Or.inr rfl)) hRQ (by simp) hQlast
  rcases hch with ⟨p, hp, hpS⟩ | ⟨t, ht1, htk, ht, htS⟩ | ⟨q, hq, hqS⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (hd0 hpS).elim
    · exact (hd1 hpS).elim
  · exact (hR t ht1 htk ht htS).elim
  · exact ⟨q, hq, hqS⟩

private lemma subclaim9_2_cols_induction {m : ℕ} (hm6 : 6 ≤ m) {S : Finset (Fin 5 × Fin m)}
    (hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    (hcol2 : ∀ j : ℕ, 1 ≤ j → j + 1 < m → gridColCard S j = 2)
    (hd0 : (3, ⟨0, by omega⟩) ∉ S)
    (hb1 : (1, ⟨1, by omega⟩) ∈ S) (he1 : (4, ⟨1, by omega⟩) ∈ S) :
    ∀ k : ℕ, 1 ≤ k → (hk : k + 1 < m) →
      if k % 2 = 1 then (1, ⟨k, by omega⟩) ∈ S ∧ (4, ⟨k, by omega⟩) ∈ S ∧
        (0, ⟨k, by omega⟩) ∉ S ∧ (2, ⟨k, by omega⟩) ∉ S ∧ (3, ⟨k, by omega⟩) ∉ S
      else (0, ⟨k, by omega⟩) ∈ S ∧ (3, ⟨k, by omega⟩) ∈ S ∧
        (1, ⟨k, by omega⟩) ∉ S ∧ (2, ⟨k, by omega⟩) ∉ S ∧ (4, ⟨k, by omega⟩) ∉ S := by
  have hV1 : ∀ r : Fin 5, (r, ⟨1, by omega⟩) ∈ S ↔ r = 1 ∨ r = 4 :=
    col_eq_two_mem_iff (by omega) (hcol2 1 (by decide) (by omega)) (by decide) hb1 he1
  have hd1 : (3, ⟨1, by omega⟩) ∉ S := by simp [hV1]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hk2
    have hR : ∀ t, 1 ≤ t → t ≤ k - 1 → ∀ ht : t < m, (2, ⟨t, ht⟩) ∈ S → False := by
      intro t ht1 htk ht htS
      have ht_s := ih t (by omega) ht1 (by omega)
      by_cases hto : t % 2 = 1
      · simp only [hto, ↓reduceIte] at ht_s; exact ht_s.2.2.2.1 htS
      · simp only [hto, ↓reduceIte] at ht_s; exact ht_s.2.2.2.1 htS
    split_ifs with hodd
    · rcases Nat.eq_or_lt_of_le hk1 with rfl | hkgt
      · exact ⟨hb1, he1, by simp [hV1], by simp [hV1], hd1⟩
      · have hk_prev := ih (k - 1) (by omega) (by omega) (by omega)
        have hev_prev : ¬ (k - 1) % 2 = 1 := by omega
        simp only [hev_prev, ↓reduceIte] at hk_prev
        obtain ⟨_, _, hb_p, hc_p, he_p⟩ := hk_prev
        have he_k : (4, ⟨k, by omega⟩) ∈ S := by
          rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
              (u := (4, ⟨k - 1, by omega⟩)) (v := (4, ⟨k, by omega⟩))
              (rectGrid_adj_col 4 (Or.inl (by dsimp; omega))) (by simp) (by simp) hS' with h | h
          · exact (he_p h).elim
          · exact h
        have hsq : (1, ⟨k, by omega⟩) ∈ S ∨ (2, ⟨k, by omega⟩) ∈ S := by
          have h := sq_next_mem hS' (r₀ := 1) (r₁ := 2) rfl (j := k - 1) (by omega) hb_p hc_p
          convert h using 2 <;> exact Prod.ext rfl (Fin.ext (by dsimp; omega))
        have hch := subclaim9_2_chain_from_30 hS' (q₀ := k - 1) (by omega) (by omega) hd0 hd1 hR
          [(1, ⟨k - 1, by omega⟩), (1, ⟨k, by omega⟩), (0, ⟨k, by omega⟩)] (by simp)
          (by simp [List.nodup_cons, Prod.ext_iff, Fin.ext_iff]; omega)
          (by
            refine List.isChain_cons_cons.mpr ⟨rectGrid_adj_col 1 (Or.inl (by dsimp; omega)),
              List.isChain_cons_cons.mpr ⟨rectGrid_adj_row _ (Or.inr rfl), by simp⟩⟩)
          (fun q hq ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> (dsimp; decide))
          (fun x hxP hxQ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hxP hxQ
            rcases hxP with rfl | rfl <;> rcases hxQ with h | h | h <;>
              (have hv := congrArg (fun p ↦ p.1.val) h; simp at hv))
          (rectGrid_adj_row ⟨k - 1, by omega⟩ (Or.inr rfl)) (by simp)
        have hb_or_a : (1, ⟨k, by omega⟩) ∈ S ∨ (0, ⟨k, by omega⟩) ∈ S := by
          rcases hch with ⟨q, hq, hqS⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact (hb_p hqS).elim
          · exact Or.inl hqS
          · exact Or.inr hqS
        have hVk : (1, ⟨k, by omega⟩) ∈ S := by
          by_contra hnb
          exact not_three_in_col_of_eq_two (by omega) (hcol2 k hk1 hk2)
            (by decide) (by decide) (by decide)
            (hb_or_a.resolve_left hnb) (hsq.resolve_left hnb) he_k
        have hVk_iff := col_eq_two_mem_iff (by omega) (hcol2 k hk1 hk2) (by decide) hVk he_k
        exact ⟨hVk, he_k, by simp [hVk_iff], by simp [hVk_iff], by simp [hVk_iff]⟩
    · have hk_prev := ih (k - 1) (by omega) (by omega) (by omega)
      have hodd_prev : (k - 1) % 2 = 1 := by omega
      simp only [hodd_prev, ↓reduceIte] at hk_prev
      obtain ⟨_, _, ha_p, hc_p, hd_p⟩ := hk_prev
      have ha_k : (0, ⟨k, by omega⟩) ∈ S := by
        rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
            (u := (0, ⟨k - 1, by omega⟩)) (v := (0, ⟨k, by omega⟩))
            (rectGrid_adj_col 0 (Or.inl (by dsimp; omega))) (by simp) (by simp) hS' with h | h
        · exact (ha_p h).elim
        · exact h
      have hsq : (2, ⟨k, by omega⟩) ∈ S ∨ (3, ⟨k, by omega⟩) ∈ S := by
        have h := sq_next_mem hS' (r₀ := 2) (r₁ := 3) rfl (j := k - 1) (by omega) hc_p hd_p
        convert h using 2 <;> exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      have hd_or_e : (3, ⟨k, by omega⟩) ∈ S ∨ (4, ⟨k, by omega⟩) ∈ S := by
        by_cases hk2_eq : k = 2
        · subst hk2_eq
          have hch := exists_mem_chain_shift hS' (j := 0)
            ([(3, (0 : Fin 3)), (3, 1), (3, 2), (4, 2)] : List (Fin 5 × Fin 3))
            (fun p _ ↦ by have := p.2.isLt; omega) (by decide) (by decide) (by decide)
            (by simp) (by simp)
          rcases hch with ⟨p, hpL, _, hpS⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
          rcases hpL with rfl | rfl | rfl | rfl
          · exact (hd0 hpS).elim
          · exact (hd1 hpS).elim
          · exact Or.inl hpS
          · exact Or.inr hpS
        · have hch := subclaim9_2_chain_from_30 hS' (q₀ := k - 1) (by omega) (by omega) hd0 hd1 hR
            [(3, ⟨k - 1, by omega⟩), (3, ⟨k, by omega⟩), (4, ⟨k, by omega⟩)] (by simp)
            (by simp [List.nodup_cons, Prod.ext_iff, Fin.ext_iff]; omega)
            (by
              refine List.isChain_cons_cons.mpr ⟨rectGrid_adj_col 3 (Or.inl (by dsimp; omega)),
                List.isChain_cons_cons.mpr ⟨rectGrid_adj_row _ (Or.inl rfl), by simp⟩⟩)
            (fun q hq ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl <;> (dsimp; decide))
            (fun x hxP hxQ ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hxP hxQ
              rcases hxP with rfl | rfl <;> rcases hxQ with h | h | h <;>
                (have hv := congrArg (fun p ↦ p.2.val) h; dsimp at hv; omega))
            (rectGrid_adj_row ⟨k - 1, by omega⟩ (Or.inl rfl)) (by simp)
          rcases hch with ⟨q, hq, hqS⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact (hd_p hqS).elim
          · exact Or.inl hqS
          · exact Or.inr hqS
      have hVk : (3, ⟨k, by omega⟩) ∈ S := by
        by_contra hnd
        exact not_three_in_col_of_eq_two (by omega) (hcol2 k hk1 hk2)
          (by decide) (by decide) (by decide)
          ha_k (hsq.resolve_right hnd) (hd_or_e.resolve_left hnd)
      have hVk_iff := col_eq_two_mem_iff (by omega) (hcol2 k hk1 hk2) (by decide) ha_k hVk
      exact ⟨ha_k, hVk, by simp [hVk_iff], by simp [hVk_iff], by simp [hVk_iff]⟩

/-- For even `5 ≤ m`, no minimum $3$-percolating finset `S` of `pathGraph 5 □ pathGraph m`
satisfying `NoThreeConsecNonCornerBoundary` and `S.card = 2 * m + 2` contains both `(1, 1)` and
`(4, 1)`. -/
theorem grid5_subclaim9_2 {m : ℕ} (hm : 5 ≤ m) (heven : Even m) {S : Finset (Fin 5 × Fin m)}
    (hS : IsMinPercolatingSet (pathGraph 5 □ pathGraph m) 3 (S : Set (Fin 5 × Fin m)))
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 5 × Fin m)))
    (hcard : S.card = 2 * m + 2)
    (hb1 : (1, ⟨1, by omega⟩) ∈ S) (he1 : (4, ⟨1, by omega⟩) ∈ S) : False := by
  have hm6 : 6 ≤ m := by rcases heven with ⟨k, rfl⟩; omega
  have hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hS.isPercolatingSet
  have hcol2 : ∀ j : ℕ, 1 ≤ j → j + 1 < m → gridColCard S j = 2 :=
    fun j hj1 hj2 ↦ grid5_subclaim9_1 hm heven hS hno hcard hj1 hj2
  obtain ⟨_, _, _, _, hd0, _, _, _, hbm, _⟩ := grid5_claim9_col0_last hm heven hS hno hcard
  have hV1 : ∀ r : Fin 5, (r, ⟨1, by omega⟩) ∈ S ↔ r = 1 ∨ r = 4 :=
    col_eq_two_mem_iff (by omega) (hcol2 1 (by decide) (by omega)) (by decide) hb1 he1
  have hstep := subclaim9_2_cols_induction hm6 hS' hcol2 hd0 hb1 he1
  have hm2_s := hstep (m - 2) (by omega) (by omega)
  have hm2_ev : ¬ (m - 2) % 2 = 1 := by rcases heven with ⟨k, rfl⟩; omega
  simp only [hm2_ev, ↓reduceIte] at hm2_s
  have hR : ∀ t, 1 ≤ t → t ≤ m - 2 → ∀ ht : t < m, (2, ⟨t, ht⟩) ∈ S → False := by
    intro t ht1 htm ht htS
    have ht_s := hstep t ht1 (by omega)
    by_cases hto : t % 2 = 1
    · simp only [hto, ↓reduceIte] at ht_s; exact ht_s.2.2.2.1 htS
    · simp only [hto, ↓reduceIte] at ht_s; exact ht_s.2.2.2.1 htS
  have hch := subclaim9_2_chain_from_30 hS' (q₀ := m - 2) (by omega) (by omega) hd0
    (by simp [hV1]) hR [(1, ⟨m - 2, by omega⟩), (1, ⟨m - 1, by omega⟩)] (by simp)
    (by simp [List.nodup_cons, Prod.ext_iff, Fin.ext_iff]; omega)
    (by refine List.isChain_cons_cons.mpr ⟨rectGrid_adj_col 1 (Or.inl (by dsimp; omega)), by simp⟩)
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> (dsimp; decide))
    (fun x hxP hxQ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxP hxQ
      rcases hxP with rfl | rfl <;> rcases hxQ with h | h <;>
        (have hv := congrArg (fun p ↦ p.1.val) h; simp at hv))
    (rectGrid_adj_row ⟨m - 2, by omega⟩ (Or.inr rfl)) (by simp [show m - 1 + 1 = m by omega])
  rcases hch with ⟨q, hq, hqS⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact hm2_s.2.2.1 hqS
  · exact hbm hqS

lemma col12_setup_of_claim9 {m : ℕ} (hm : 5 ≤ m) (heven : Even m)
    {S : Finset (Fin 5 × Fin m)}
    (hS : IsMinPercolatingSet (pathGraph 5 □ pathGraph m) 3 (S : Set (Fin 5 × Fin m)))
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 5 × Fin m)))
    (hcard : S.card = 2 * m + 2) (hb1 : (1, ⟨1, by omega⟩) ∈ S) :
    (∀ j : ℕ, 1 ≤ j → j + 1 < m → gridColCard S j = 2) ∧
      ((1, ⟨m - 1, by omega⟩) ∉ S ∧ (3, ⟨m - 1, by omega⟩) ∉ S) ∧
      ((0, ⟨2, by omega⟩) ∈ S ∧ (4, ⟨2, by omega⟩) ∈ S) := by
  have hm6 : 6 ≤ m := by rcases heven with ⟨k, rfl⟩; omega
  have hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hS.isPercolatingSet
  have hcol2 : ∀ j : ℕ, 1 ≤ j → j + 1 < m → gridColCard S j = 2 :=
    fun j hj1 hj2 ↦ grid5_subclaim9_1 hm heven hS hno hcard hj1 hj2
  obtain ⟨_, hc0, _, _, _, _, _, _, hbm, hdm⟩ := grid5_claim9_col0_last hm heven hS hno hcard
  obtain ⟨_, _, hwithc, _⟩ := col0_five_structure (by omega) hS' hno
  have h12 := (hwithc hc0).2.2.2
  have he1_not : (4, ⟨1, by omega⟩) ∉ S := fun he1 ↦
    grid5_subclaim9_2 hm heven hS hno hcard hb1 he1
  have hd1 : (3, ⟨1, by omega⟩) ∈ S := h12.resolve_left he1_not
  have hV1 : ∀ r : Fin 5, (r, ⟨1, by omega⟩) ∈ S ↔ r = 1 ∨ r = 3 :=
    col_eq_two_mem_iff (by omega) (hcol2 1 (by decide) (by omega)) (by decide) hb1 hd1
  have ha2 : (0, ⟨2, by omega⟩) ∈ S := by
    rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
        (u := (0, ⟨1, by omega⟩)) (v := (0, ⟨2, by omega⟩))
        (rectGrid_adj_col 0 (Or.inl rfl)) (by simp) (by simp) hS' with h | h
    · exact ((by simp [hV1] : (0, ⟨1, by omega⟩) ∉ S) h).elim
    · exact h
  have he2 : (4, ⟨2, by omega⟩) ∈ S := by
    rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
        (u := (4, ⟨1, by omega⟩)) (v := (4, ⟨2, by omega⟩))
        (rectGrid_adj_col 4 (Or.inl rfl)) (by simp) (by simp) hS' with h | h
    · exact (he1_not h).elim
    · exact h
  exact ⟨hcol2, ⟨hbm, hdm⟩, ha2, he2⟩

lemma mem_image_revRow {m : ℕ} {S : Finset (Fin 5 × Fin m)} {r : Fin 5} {c : Fin m} :
    (r, c) ∈ S.image (rectGridRevRowIso 5 m) ↔ (Fin.rev r, c) ∈ S := by
  simp only [Finset.mem_image, rectGridRevRowIso_apply]
  constructor
  · rintro ⟨⟨r', c'⟩, hS, hprod⟩
    obtain ⟨hr, rfl⟩ := Prod.mk.inj hprod
    have hr' : Fin.rev r = r' := by rw [← hr, Fin.rev_rev]
    exact hr' ▸ hS
  · intro hS
    exact ⟨(Fin.rev r, c), hS, Prod.ext (Fin.rev_rev r) rfl⟩

private lemma exists_mem_chain_433 {m : ℕ} {S : Finset (Fin 5 × Fin m)}
    (hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    {k₀ q₀ : ℕ} (hk : k₀ + 2 ≤ q₀) (hq₀m : q₀ < m)
    (he0 : (4, ⟨k₀, by omega⟩) ∉ S) (hd0 : (3, ⟨k₀, by omega⟩) ∉ S)
    (hd1 : (3, ⟨k₀ + 1, by omega⟩) ∉ S)
    (hR : ∀ t, k₀ + 1 ≤ t → t ≤ q₀ → ∀ ht : t < m, (2, ⟨t, ht⟩) ∈ S → False)
    (Q : List (Fin 5 × Fin m)) (hQ_len : 1 ≤ Q.length) (hQnodup : Q.Nodup)
    (hQchain : Q.IsChain (rectGridGraph 5 m).Adj) (hQnot2 : ∀ q ∈ Q, q.1 ≠ 2)
    (hQge : ∀ q ∈ Q, k₀ + 2 ≤ q.2.val)
    (hQadj : (rectGridGraph 5 m).Adj (2, ⟨q₀, hq₀m⟩)
      (Q.head (List.ne_nil_of_length_pos (by omega))))
    (hQlast : isGridBoundary (Q.getLast (List.ne_nil_of_length_pos (by omega)))) :
    ∃ q ∈ Q, q ∈ S := by
  let P : List (Fin 5 × Fin m) :=
    [(4, ⟨k₀, by omega⟩), (3, ⟨k₀, by omega⟩), (3, ⟨k₀ + 1, by omega⟩)]
  have hch := exists_mem_chain_three_parts hS' P Q (k₀ + 1) q₀ (by omega) hq₀m
    (by simp [P]) hQ_len
    (by simp [P, List.nodup_cons, Prod.ext_iff, Fin.ext_iff]) hQnodup
    (by
      refine List.isChain_cons_cons.mpr ⟨rectGrid_adj_row _ (Or.inr rfl),
        List.isChain_cons_cons.mpr ⟨rectGrid_adj_col 3 (Or.inl rfl), by simp⟩⟩)
    hQchain
    (fun p hp ↦ by
      simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp [Fin.ext_iff])
    hQnot2
    (fun x hxP hxQ ↦ by
      have hge := hQge x hxQ
      simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hxP
      rcases hxP with rfl | rfl | rfl <;> (dsimp at hge; omega))
    (rectGrid_adj_row ⟨k₀ + 1, by omega⟩ (Or.inr rfl))
    hQadj (by simp [P]) hQlast
  rcases hch with ⟨p, hp, hpS⟩ | ⟨t, ht1, htk, ht, htS⟩ | ⟨q, hq, hqS⟩
  · simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (he0 hpS).elim
    · exact (hd0 hpS).elim
    · exact (hd1 hpS).elim
  · exact (hR t ht1 htk ht htS).elim
  · exact ⟨q, hq, hqS⟩

lemma chain_from_433_to_10 {m : ℕ} {S : Finset (Fin 5 × Fin m)}
    (hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    {k₀ k : ℕ} (hk : k₀ + 3 ≤ k) (hkm : k < m)
    (he0 : (4, ⟨k₀, by omega⟩) ∉ S) (hd0 : (3, ⟨k₀, by omega⟩) ∉ S)
    (hd1 : (3, ⟨k₀ + 1, by omega⟩) ∉ S) (hb_p : (1, ⟨k - 1, by omega⟩) ∉ S)
    (hR : ∀ t, k₀ + 1 ≤ t → t ≤ k - 1 → ∀ ht : t < m, (2, ⟨t, ht⟩) ∈ S → False) :
    (1, ⟨k, hkm⟩) ∈ S ∨ (0, ⟨k, hkm⟩) ∈ S := by
  have hch := exists_mem_chain_433 hS' (k₀ := k₀) (q₀ := k - 1) (by omega) (by omega)
    he0 hd0 hd1 hR [(1, ⟨k - 1, by omega⟩), (1, ⟨k, hkm⟩), (0, ⟨k, hkm⟩)] (by simp)
    (by simp [List.nodup_cons, Prod.ext_iff, Fin.ext_iff]; omega)
    (by
      refine List.isChain_cons_cons.mpr ⟨rectGrid_adj_col 1 (Or.inl (by dsimp; omega)),
        List.isChain_cons_cons.mpr ⟨rectGrid_adj_row _ (Or.inr rfl), by simp⟩⟩)
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> (dsimp; decide))
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> (dsimp; omega))
    (rectGrid_adj_row ⟨k - 1, by omega⟩ (Or.inr rfl)) (by simp)
  rcases hch with ⟨q, hq, hqS⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (hb_p hqS).elim
  · exact Or.inl hqS
  · exact Or.inr hqS

lemma chain_from_433_to_34 {m : ℕ} {S : Finset (Fin 5 × Fin m)}
    (hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    {k₀ k : ℕ} (hk : k₀ + 4 ≤ k) (hkm : k < m)
    (he0 : (4, ⟨k₀, by omega⟩) ∉ S) (hd0 : (3, ⟨k₀, by omega⟩) ∉ S)
    (hd1 : (3, ⟨k₀ + 1, by omega⟩) ∉ S) (hd_p : (3, ⟨k - 1, by omega⟩) ∉ S)
    (hR : ∀ t, k₀ + 1 ≤ t → t ≤ k - 1 → ∀ ht : t < m, (2, ⟨t, ht⟩) ∈ S → False) :
    (3, ⟨k, hkm⟩) ∈ S ∨ (4, ⟨k, hkm⟩) ∈ S := by
  have hch := exists_mem_chain_433 hS' (k₀ := k₀) (q₀ := k - 1) (by omega) (by omega)
    he0 hd0 hd1 hR [(3, ⟨k - 1, by omega⟩), (3, ⟨k, hkm⟩), (4, ⟨k, hkm⟩)] (by simp)
    (by simp [List.nodup_cons, Prod.ext_iff, Fin.ext_iff]; omega)
    (by
      refine List.isChain_cons_cons.mpr ⟨rectGrid_adj_col 3 (Or.inl (by dsimp; omega)),
        List.isChain_cons_cons.mpr ⟨rectGrid_adj_row _ (Or.inl rfl), by simp⟩⟩)
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> (dsimp; decide))
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> (dsimp; omega))
    (rectGrid_adj_row ⟨k - 1, by omega⟩ (Or.inl rfl)) (by simp)
  rcases hch with ⟨q, hq, hqS⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (hd_p hqS).elim
  · exact Or.inl hqS
  · exact Or.inr hqS

lemma exists_mem_chain_shift_bd {m w : ℕ} {S : Finset (Fin 5 × Fin m)}
    (hS : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set _))
    {j : ℕ} (hjw : j + w ≤ m) (L : List (Fin 5 × Fin w))
    (hlen : 2 ≤ L.length) (hnodup : L.Nodup) (hc : L.IsChain (rectGridGraph 5 w).Adj)
    (hhead : isGridBoundary ((L.head (List.ne_nil_of_length_pos (by omega))).1,
      (⟨j + (L.head (List.ne_nil_of_length_pos (by omega))).2.val,
        by have := (L.head (List.ne_nil_of_length_pos (by omega))).2.isLt; omega⟩ : Fin m)))
    (hlast : isGridBoundary ((L.getLast (List.ne_nil_of_length_pos (by omega))).1,
      (⟨j + (L.getLast (List.ne_nil_of_length_pos (by omega))).2.val,
        by have := (L.getLast (List.ne_nil_of_length_pos (by omega))).2.isLt; omega⟩ : Fin m))) :
    ∃ p ∈ L, ∃ hpm : j + p.2.val < m, (p.1, (⟨j + p.2.val, hpm⟩ : Fin m)) ∈ S :=
  exists_mem_chain_shift hS L (fun p _ ↦ by have := p.2.isLt; omega) hlen hnodup hc hhead hlast

lemma chain_433_step2_to_34 {m : ℕ} {S : Finset (Fin 5 × Fin m)}
    (hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    {k₀ : ℕ} (hk : k₀ + 2 < m)
    (he0 : (4, ⟨k₀, by omega⟩) ∉ S) (hd0 : (3, ⟨k₀, by omega⟩) ∉ S)
    (hd1 : (3, ⟨k₀ + 1, by omega⟩) ∉ S) :
    (3, ⟨k₀ + 2, hk⟩) ∈ S ∨ (4, ⟨k₀ + 2, hk⟩) ∈ S := by
  have hch := exists_mem_chain_shift_bd hS' (j := k₀) (by omega)
    ([(4, (0 : Fin 3)), (3, 0), (3, 1), (3, 2), (4, 2)] : List (Fin 5 × Fin 3))
    (by decide) (by decide) (by decide) (by simp) (by simp)
  rcases hch with ⟨p, hpL, _, hpS⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
  rcases hpL with rfl | rfl | rfl | rfl | rfl
  · exact (he0 (by convert hpS using 2)).elim
  · exact (hd0 (by convert hpS using 2)).elim
  · exact (hd1 (by convert hpS using 2)).elim
  · exact Or.inl (by convert hpS using 2)
  · exact Or.inr (by convert hpS using 2)

private lemma subclaim9_3_cols_induction {m : ℕ} {S : Finset (Fin 5 × Fin m)}
    (hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 5 × Fin m)))
    (hcol2 : ∀ j : ℕ, 1 ≤ j → j + 1 < m → gridColCard S j = 2)
    {k₀ : ℕ} (hk₀_ge : 3 ≤ k₀) (hk₀_lt : k₀ + 2 < m)
    (hprev : (0, ⟨k₀ - 1, by omega⟩) ∈ S ∧ (4, ⟨k₀ - 1, by omega⟩) ∈ S)
    (ha : (0, ⟨k₀, by omega⟩) ∈ S) (hc : (2, ⟨k₀, by omega⟩) ∈ S) :
    ∀ k : ℕ, k₀ + 1 ≤ k → (hk : k + 1 < m) →
      if (k - k₀) % 2 = 1 then (1, ⟨k, by omega⟩) ∈ S ∧ (4, ⟨k, by omega⟩) ∈ S ∧
        (0, ⟨k, by omega⟩) ∉ S ∧ (2, ⟨k, by omega⟩) ∉ S ∧ (3, ⟨k, by omega⟩) ∉ S
      else (0, ⟨k, by omega⟩) ∈ S ∧ (3, ⟨k, by omega⟩) ∈ S ∧
        (1, ⟨k, by omega⟩) ∉ S ∧ (2, ⟨k, by omega⟩) ∉ S ∧ (4, ⟨k, by omega⟩) ∉ S := by
  have hVp : ∀ r : Fin 5, (r, ⟨k₀ - 1, by omega⟩) ∈ S ↔ r = 0 ∨ r = 4 :=
    col_eq_two_mem_iff (by omega) (hcol2 (k₀ - 1) (by omega) (by omega)) (by decide)
      hprev.1 hprev.2
  have hVk₀ : ∀ r : Fin 5, (r, ⟨k₀, by omega⟩) ∈ S ↔ r = 0 ∨ r = 2 :=
    col_eq_two_mem_iff (by omega) (hcol2 k₀ (by omega) (by omega)) (by decide) ha hc
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hk2
    have hR : ∀ t, k₀ + 1 ≤ t → t ≤ k - 1 → ∀ ht : t < m, (2, ⟨t, ht⟩) ∈ S → False := by
      intro t ht1 htk ht htS
      have ht_s := ih t (by omega) ht1 (by omega)
      by_cases hto : (t - k₀) % 2 = 1
      · simp only [hto, ↓reduceIte] at ht_s; exact ht_s.2.2.2.1 htS
      · simp only [hto, ↓reduceIte] at ht_s; exact ht_s.2.2.2.1 htS
    split_ifs with hdiff
    · rcases Nat.eq_or_lt_of_le hk1 with rfl | hkgt
      · have ha1 : (0, ⟨k₀ + 1, by omega⟩) ∉ S := fun ha1 ↦ by
          have hcol := hno.noThreeConsecCollinearBoundary (by decide) (by omega)
          rw [noThreeConsecCollinearBoundary_def] at hcol
          exact hcol.1 0 (k₀ - 1) (by omega)
            (Or.inl rfl)
            ⟨hprev.1, Finset.mem_coe.mpr (by convert ha using 3; omega),
              Finset.mem_coe.mpr (by convert ha1 using 3; omega)⟩
        have he1 : (4, ⟨k₀ + 1, by omega⟩) ∈ S := by
          rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
              (u := (4, ⟨k₀, by omega⟩)) (v := (4, ⟨k₀ + 1, by omega⟩))
              (rectGrid_adj_col 4 (Or.inl rfl)) (by simp) (by simp) hS' with h | h
          · exact ((by simp [hVk₀] : (4, ⟨k₀, by omega⟩) ∉ S) h).elim
          · exact h
        have hch := exists_mem_chain_shift_bd hS' (j := k₀ - 1) (by omega)
          ([(4, (1 : Fin 3)), (3, 1), (3, 0), (2, 0), (1, 0),
            (1, 1), (1, 2), (0, 2)] : List (Fin 5 × Fin 3))
          (by decide) (by decide) (by decide) (by simp) (by simp)
        have hb1 : (1, ⟨k₀ + 1, by omega⟩) ∈ S := by
          rcases hch with ⟨p, hpL, _, hpS⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
          rcases hpL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ((by simp [hVk₀] : (4, ⟨k₀, by omega⟩) ∉ S)
              (by convert hpS using 2; exact Fin.ext (by simp; omega))).elim
          · exact ((by simp [hVk₀] : (3, ⟨k₀, by omega⟩) ∉ S)
              (by convert hpS using 2; exact Fin.ext (by simp; omega))).elim
          · exact ((by simp [hVp] : (3, ⟨k₀ - 1, by omega⟩) ∉ S) hpS).elim
          · exact ((by simp [hVp] : (2, ⟨k₀ - 1, by omega⟩) ∉ S) hpS).elim
          · exact ((by simp [hVp] : (1, ⟨k₀ - 1, by omega⟩) ∉ S) hpS).elim
          · exact ((by simp [hVk₀] : (1, ⟨k₀, by omega⟩) ∉ S)
              (by convert hpS using 2; exact Fin.ext (by simp; omega))).elim
          · convert hpS using 2; exact Fin.ext (by simp; omega)
          · exact (ha1 (by convert hpS using 2; exact Fin.ext (by simp; omega))).elim
        have hV1 := col_eq_two_mem_iff (by omega) (hcol2 (k₀ + 1) (by omega) (by omega))
          (by decide) hb1 he1
        exact ⟨hb1, he1, by simp [hV1], by simp [hV1], by simp [hV1]⟩
      · have hk1_s := ih (k₀ + 1) (by omega) le_rfl (by omega)
        have hk1_odd : (k₀ + 1 - k₀) % 2 = 1 := by omega
        simp only [hk1_odd, ↓reduceIte] at hk1_s
        have hk_prev := ih (k - 1) (by omega) (by omega) (by omega)
        have hpev : ¬ (k - 1 - k₀) % 2 = 1 := by omega
        simp only [hpev, ↓reduceIte] at hk_prev
        obtain ⟨_, _, hb_p, hc_p, he_p⟩ := hk_prev
        have he_k : (4, ⟨k, by omega⟩) ∈ S := by
          rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
              (u := (4, ⟨k - 1, by omega⟩)) (v := (4, ⟨k, by omega⟩))
              (rectGrid_adj_col 4 (Or.inl (by dsimp; omega))) (by simp) (by simp) hS' with h | h
          · exact (he_p h).elim
          · exact h
        have hsq : (1, ⟨k, by omega⟩) ∈ S ∨ (2, ⟨k, by omega⟩) ∈ S := by
          have h := sq_next_mem hS' (r₀ := 1) (r₁ := 2) rfl (j := k - 1) (by omega) hb_p hc_p
          convert h using 2 <;> exact Prod.ext rfl (Fin.ext (by dsimp; omega))
        have hb_or_a := chain_from_433_to_10 hS' (k₀ := k₀) (k := k) (by omega) (by omega)
          (by simp [hVk₀]) (by simp [hVk₀]) hk1_s.2.2.2.2 hb_p hR
        have hVk : (1, ⟨k, by omega⟩) ∈ S := by
          by_contra hnb
          exact not_three_in_col_of_eq_two (by omega) (hcol2 k (by omega) (by omega))
            (by decide) (by decide) (by decide)
            (hb_or_a.resolve_left hnb) (hsq.resolve_left hnb) he_k
        have hVk_iff := col_eq_two_mem_iff (by omega) (hcol2 k (by omega) (by omega))
          (by decide) hVk he_k
        exact ⟨hVk, he_k, by simp [hVk_iff], by simp [hVk_iff], by simp [hVk_iff]⟩
    · have hk_prev := ih (k - 1) (by omega) (by omega) (by omega)
      have hpodd : (k - 1 - k₀) % 2 = 1 := by omega
      simp only [hpodd, ↓reduceIte] at hk_prev
      obtain ⟨_, _, ha_p, hc_p, hd_p⟩ := hk_prev
      have ha_k : (0, ⟨k, by omega⟩) ∈ S := by
        rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
            (u := (0, ⟨k - 1, by omega⟩)) (v := (0, ⟨k, by omega⟩))
            (rectGrid_adj_col 0 (Or.inl (by dsimp; omega))) (by simp) (by simp) hS' with h | h
        · exact (ha_p h).elim
        · exact h
      have hsq : (2, ⟨k, by omega⟩) ∈ S ∨ (3, ⟨k, by omega⟩) ∈ S := by
        have h := sq_next_mem hS' (r₀ := 2) (r₁ := 3) rfl (j := k - 1) (by omega) hc_p hd_p
        convert h using 2 <;> exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      have hd_or_e : (3, ⟨k, by omega⟩) ∈ S ∨ (4, ⟨k, by omega⟩) ∈ S := by
        by_cases hk2_eq : k = k₀ + 2
        · subst hk2_eq
          exact chain_433_step2_to_34 hS' (by omega) (by simp [hVk₀]) (by simp [hVk₀]) hd_p
        · have hk1_s := ih (k₀ + 1) (by omega) le_rfl (by omega)
          have hk1_odd : (k₀ + 1 - k₀) % 2 = 1 := by omega
          simp only [hk1_odd, ↓reduceIte] at hk1_s
          exact chain_from_433_to_34 hS' (k₀ := k₀) (k := k) (by omega) (by omega)
            (by simp [hVk₀]) (by simp [hVk₀]) hk1_s.2.2.2.2 hd_p hR
      have hVk : (3, ⟨k, by omega⟩) ∈ S := by
        by_contra hnd
        exact not_three_in_col_of_eq_two (by omega) (hcol2 k (by omega) (by omega))
          (by decide) (by decide) (by decide)
          ha_k (hsq.resolve_right hnd) (hd_or_e.resolve_left hnd)
      have hVk_iff := col_eq_two_mem_iff (by omega) (hcol2 k (by omega) (by omega))
        (by decide) ha_k hVk
      exact ⟨ha_k, hVk, by simp [hVk_iff], by simp [hVk_iff], by simp [hVk_iff]⟩

lemma subclaim9_3_gen {m : ℕ} (hm : 5 ≤ m) (heven : Even m)
    {S : Finset (Fin 5 × Fin m)}
    (hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)))
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 5 × Fin m)))
    (hcol2 : ∀ j : ℕ, 1 ≤ j → j + 1 < m → gridColCard S j = 2)
    (hm1 : (1, ⟨m - 1, by omega⟩) ∉ S ∧ (3, ⟨m - 1, by omega⟩) ∉ S)
    {k₀ : ℕ} (hk₀_odd : k₀ % 2 = 1) (hk₀_ge : 3 ≤ k₀) (hk₀_lt : k₀ + 2 < m)
    (hprev : (0, ⟨k₀ - 1, by omega⟩) ∈ S ∧ (4, ⟨k₀ - 1, by omega⟩) ∈ S)
    (ha : (0, ⟨k₀, by omega⟩) ∈ S) (hc : (2, ⟨k₀, by omega⟩) ∈ S) : False := by
  have hm_even : m % 2 = 0 := by rcases heven with ⟨t, rfl⟩; omega
  have hVk₀ : ∀ r : Fin 5, (r, ⟨k₀, by omega⟩) ∈ S ↔ r = 0 ∨ r = 2 :=
    col_eq_two_mem_iff (by omega) (hcol2 k₀ (by omega) (by omega)) (by decide) ha hc
  have hstep := subclaim9_3_cols_induction hS' hno hcol2 hk₀_ge hk₀_lt hprev ha hc
  have hk1_s := hstep (k₀ + 1) le_rfl (by omega)
  have hk1_odd : (k₀ + 1 - k₀) % 2 = 1 := by omega
  simp only [hk1_odd, ↓reduceIte] at hk1_s
  by_cases hm_small : m = k₀ + 3
  · subst hm_small
    have hch := exists_mem_chain_shift_bd hS' (j := k₀) (by omega)
      ([(4, (0 : Fin 3)), (3, 0), (3, 1), (3, 2)] : List (Fin 5 × Fin 3))
      (by decide) (by decide) (by decide) (by simp) (by simp)
    rcases hch with ⟨p, hpL, _, hpS⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
    rcases hpL with rfl | rfl | rfl | rfl
    · exact (by simp [hVk₀] : (4, ⟨k₀, by omega⟩) ∉ S) (by convert hpS using 2)
    · exact (by simp [hVk₀] : (3, ⟨k₀, by omega⟩) ∉ S) (by convert hpS using 2)
    · exact hk1_s.2.2.2.2 (by convert hpS using 2)
    · exact hm1.2 (by convert hpS using 2; exact Fin.ext (by simp))
  · have hm_big : k₀ + 5 ≤ m := by omega
    have hm2_s := hstep (m - 2) (by omega) (by omega)
    have hm2_odd : (m - 2 - k₀) % 2 = 1 := by omega
    simp only [hm2_odd, ↓reduceIte] at hm2_s
    have hR : ∀ t, k₀ + 1 ≤ t → t ≤ m - 2 → ∀ ht : t < m, (2, ⟨t, ht⟩) ∈ S → False := by
      intro t ht1 htm ht htS
      have ht_s := hstep t ht1 (by omega)
      by_cases hto : (t - k₀) % 2 = 1
      · simp only [hto, ↓reduceIte] at ht_s; exact ht_s.2.2.2.1 htS
      · simp only [hto, ↓reduceIte] at ht_s; exact ht_s.2.2.2.1 htS
    have hch := exists_mem_chain_433 hS' (k₀ := k₀) (q₀ := m - 2) (by omega) (by omega)
      (by simp [hVk₀]) (by simp [hVk₀]) hk1_s.2.2.2.2 hR
      [(3, ⟨m - 2, by omega⟩), (3, ⟨m - 1, by omega⟩)]
      (by simp)
      (by simp [List.nodup_cons, Prod.ext_iff, Fin.ext_iff]; omega)
      (by
        refine List.isChain_cons_cons.mpr ⟨rectGrid_adj_col 3 (Or.inl (by dsimp; omega)), by simp⟩)
      (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> (dsimp; decide))
      (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> (dsimp; omega))
      (rectGrid_adj_row ⟨m - 2, by omega⟩ (Or.inl rfl)) (by simp [show m - 1 + 1 = m by omega])
    rcases hch with ⟨q, hq, hqS⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hm2_s.2.2.2.2 hqS
    · exact hm1.2 hqS

/-- For even `5 ≤ m`, no minimum $3$-percolating finset `S` of `pathGraph 5 □ pathGraph m`
satisfying `NoThreeConsecNonCornerBoundary` and `S.card = 2 * m + 2` contains `(1, 1)`, `(0, 3)`,
and `(2, 3)`. -/
theorem grid5_subclaim9_3 {m : ℕ} (hm : 5 ≤ m) (heven : Even m) {S : Finset (Fin 5 × Fin m)}
    (hS : IsMinPercolatingSet (pathGraph 5 □ pathGraph m) 3 (S : Set (Fin 5 × Fin m)))
    (hno : NoThreeConsecNonCornerBoundary (S : Set (Fin 5 × Fin m)))
    (hcard : S.card = 2 * m + 2)
    (hb1 : (1, ⟨1, by omega⟩) ∈ S) (ha3 : (0, ⟨3, by omega⟩) ∈ S)
    (hc3 : (2, ⟨3, by omega⟩) ∈ S) : False := by
  have hm6 : 6 ≤ m := by rcases heven with ⟨k, rfl⟩; omega
  have hS' : IsPercolatingSet (rectGridGraph 5 m) 3 (S : Set (Fin 5 × Fin m)) := by
    rw [rectGridGraph_eq_boxProd]; exact hS.isPercolatingSet
  obtain ⟨hcol2, hm1, hprev⟩ := col12_setup_of_claim9 hm heven hS hno hcard hb1
  exact subclaim9_3_gen hm heven hS' hno hcol2 hm1 rfl le_rfl (by omega) hprev ha3 hc3

end Grid5xmSubclaims

end Papers.arxiv_2307_14033
