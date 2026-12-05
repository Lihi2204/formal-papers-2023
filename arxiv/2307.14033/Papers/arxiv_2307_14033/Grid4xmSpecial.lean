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
# $3$-Neighbor Bootstrap Percolation in $4 \times m$ Grids: Special Constructions ($m=7,11$)

Formalizes propagation helpers and the canonical sharp $3$-percolating finsets `targetFour7`
and `targetFour11` on $P_4 \mathbin{\square} P_7$ and $P_4 \mathbin{\square} P_{11}$
(`arXiv:2307.14033v1`, Section 3.3).

## Main declarations

- `Papers.arxiv_2307_14033.targetFour7`, `Papers.arxiv_2307_14033.card_targetFour7`,
  `Papers.arxiv_2307_14033.isPercolatingSet_targetFour7`.
- `Papers.arxiv_2307_14033.targetFour11`, `Papers.arxiv_2307_14033.card_targetFour11`,
  `Papers.arxiv_2307_14033.isPercolatingSet_targetFour11`.

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  Section 3.3 (`\label{S:4xm}`, Figure 12(b)–(c)).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 1. Propagation Helpers and Special Sets for `m = 7, 11` -/

section Grid4xmSpecialSets

lemma mem_closure_col4 {m : ℕ} {A : Set (Fin 4 × Fin m)}
    (r rn : Fin 4) (hrn : (r : ℕ) + 1 = rn ∨ (rn : ℕ) + 1 = r)
    {c c₁ c₂ : ℕ} (hc : c < m) (hc₁ : c₁ < m) (hc₂ : c₂ < m)
    (h1 : c₁ + 1 = c ∨ c + 1 = c₁) (h2 : c₂ + 1 = c ∨ c + 1 = c₂) (h12 : c₁ ≠ c₂)
    (hm1 : (r, ⟨c₁, hc₁⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 A)
    (hm2 : (r, ⟨c₂, hc₂⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 A)
    (hm3 : (rn, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 A) :
    (r, ⟨c, hc⟩) ∈ percolationClosure (rectGridGraph 4 m) 3 A :=
  mem_percolationClosure_of_three_neighbors
    (by intro h; have hv := congrArg (fun x ↦ x.2.val) h; dsimp at hv; exact h12 hv)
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

lemma mem_closure_row4 {m : ℕ} {A : Set (Fin 4 × Fin m)}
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

/-- Explicit size-$14$ $3$-percolating finset on `Fin 4 × Fin 7`. -/
def targetFour7 : Finset (Fin 4 × Fin 7) :=
  {(0, 0), (1, 0), (3, 0), (2, 1), (0, 2), (3, 2), (1, 3), (2, 3),
   (0, 4), (3, 4), (2, 5), (0, 6), (1, 6), (3, 6)}

lemma targetFour7_def :
    targetFour7 =
      {(0, 0), (1, 0), (3, 0), (2, 1), (0, 2), (3, 2), (1, 3), (2, 3),
       (0, 4), (3, 4), (2, 5), (0, 6), (1, 6), (3, 6)} := rfl

/-- Cardinality of `Papers.arxiv_2307_14033.targetFour7` is `14`. -/
theorem card_targetFour7 : targetFour7.card = 14 := by decide

/-- `Papers.arxiv_2307_14033.targetFour7` is a $3$-percolating set of `rectGridGraph 4 7`. -/
theorem isPercolatingSet_targetFour7 :
    IsPercolatingSet (rectGridGraph 4 7) 3 (targetFour7 : Set (Fin 4 × Fin 7)) := by
  rw [isPercolatingSet_iff]
  refine Set.eq_univ_iff_forall.mpr fun ⟨r, c⟩ ↦ ?_
  let cl := percolationClosure (rectGridGraph 4 7) 3 (targetFour7 : Set (Fin 4 × Fin 7))
  have hmem : ∀ r : Fin 4, ∀ c : Fin 7, (r, c) ∈ targetFour7 → (r, c) ∈ cl := fun r c h ↦
    subset_percolationClosure (rectGridGraph 4 7) 3 _ h
  have h20 : (2, (0 : Fin 7)) ∈ cl :=
    mem_closure_row4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide)
      (Or.inr rfl) (hmem 1 0 (by decide)) (hmem 3 0 (by decide)) (hmem 2 1 (by decide))
  have h26 : (2, (6 : Fin 7)) ∈ cl :=
    mem_closure_row4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide)
      (Or.inl rfl) (hmem 1 6 (by decide)) (hmem 3 6 (by decide)) (hmem 2 5 (by decide))
  have h24 : (2, (4 : Fin 7)) ∈ cl :=
    mem_closure_col4 2 3 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 2 3 (by decide)) (hmem 2 5 (by decide)) (hmem 3 4 (by decide))
  have h14 : (1, (4 : Fin 7)) ∈ cl :=
    mem_closure_row4 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide)
      (Or.inl rfl) (hmem 0 4 (by decide)) h24 (hmem 1 3 (by decide))
  have h35 : (3, (5 : Fin 7)) ∈ cl :=
    mem_closure_col4 3 2 (Or.inr rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 3 4 (by decide)) (hmem 3 6 (by decide)) (hmem 2 5 (by decide))
  have h15 : (1, (5 : Fin 7)) ∈ cl :=
    mem_closure_col4 1 2 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide) h14 (hmem 1 6 (by decide)) (hmem 2 5 (by decide))
  have h05 : (0, (5 : Fin 7)) ∈ cl :=
    mem_closure_col4 0 1 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide) (hmem 0 4 (by decide)) (hmem 0 6 (by decide)) h15
  have h03 : (0, (3 : Fin 7)) ∈ cl :=
    mem_closure_col4 0 1 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 0 2 (by decide)) (hmem 0 4 (by decide)) (hmem 1 3 (by decide))
  have h33 : (3, (3 : Fin 7)) ∈ cl :=
    mem_closure_col4 3 2 (Or.inr rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 3 2 (by decide)) (hmem 3 4 (by decide)) (hmem 2 3 (by decide))
  have h22 : (2, (2 : Fin 7)) ∈ cl :=
    mem_closure_col4 2 3 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 2 1 (by decide)) (hmem 2 3 (by decide)) (hmem 3 2 (by decide))
  have h12 : (1, (2 : Fin 7)) ∈ cl :=
    mem_closure_row4 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide)
      (Or.inr rfl) (hmem 0 2 (by decide)) h22 (hmem 1 3 (by decide))
  have h11 : (1, (1 : Fin 7)) ∈ cl :=
    mem_closure_col4 1 2 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide) (hmem 1 0 (by decide)) h12 (hmem 2 1 (by decide))
  have h01 : (0, (1 : Fin 7)) ∈ cl :=
    mem_closure_col4 0 1 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide) (hmem 0 0 (by decide)) (hmem 0 2 (by decide)) h11
  have h31 : (3, (1 : Fin 7)) ∈ cl :=
    mem_closure_col4 3 2 (Or.inr rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 3 0 (by decide)) (hmem 3 2 (by decide)) (hmem 2 1 (by decide))
  fin_cases r <;> fin_cases c
  · exact hmem 0 0 (by decide)
  · exact h01
  · exact hmem 0 2 (by decide)
  · exact h03
  · exact hmem 0 4 (by decide)
  · exact h05
  · exact hmem 0 6 (by decide)
  · exact hmem 1 0 (by decide)
  · exact h11
  · exact h12
  · exact hmem 1 3 (by decide)
  · exact h14
  · exact h15
  · exact hmem 1 6 (by decide)
  · exact h20
  · exact hmem 2 1 (by decide)
  · exact h22
  · exact hmem 2 3 (by decide)
  · exact h24
  · exact hmem 2 5 (by decide)
  · exact h26
  · exact hmem 3 0 (by decide)
  · exact h31
  · exact hmem 3 2 (by decide)
  · exact h33
  · exact hmem 3 4 (by decide)
  · exact h35
  · exact hmem 3 6 (by decide)

/-- Explicit size-$21$ $3$-percolating finset on `Fin 4 × Fin 11`. -/
def targetFour11 : Finset (Fin 4 × Fin 11) :=
  {(0, 0), (1, 0), (3, 0), (2, 1), (0, 2), (3, 2), (1, 3), (2, 3),
   (0, 4), (3, 4), (2, 5), (0, 6), (3, 6), (1, 7), (2, 7), (0, 8),
   (3, 8), (2, 9), (0, 10), (1, 10), (3, 10)}

lemma targetFour11_def :
    targetFour11 =
      {(0, 0), (1, 0), (3, 0), (2, 1), (0, 2), (3, 2), (1, 3), (2, 3),
       (0, 4), (3, 4), (2, 5), (0, 6), (3, 6), (1, 7), (2, 7), (0, 8),
       (3, 8), (2, 9), (0, 10), (1, 10), (3, 10)} := rfl

/-- Cardinality of `Papers.arxiv_2307_14033.targetFour11` is `21`. -/
theorem card_targetFour11 : targetFour11.card = 21 := by decide

/-- `Papers.arxiv_2307_14033.targetFour11` is a $3$-percolating set of `rectGridGraph 4 11`. -/
theorem isPercolatingSet_targetFour11 :
    IsPercolatingSet (rectGridGraph 4 11) 3 (targetFour11 : Set (Fin 4 × Fin 11)) := by
  rw [isPercolatingSet_iff]
  refine Set.eq_univ_iff_forall.mpr fun ⟨r, c⟩ ↦ ?_
  let cl := percolationClosure (rectGridGraph 4 11) 3 (targetFour11 : Set (Fin 4 × Fin 11))
  have hmem : ∀ r : Fin 4, ∀ c : Fin 11, (r, c) ∈ targetFour11 → (r, c) ∈ cl := fun r c h ↦
    subset_percolationClosure (rectGridGraph 4 11) 3 _ h
  have h20 : (2, (0 : Fin 11)) ∈ cl :=
    mem_closure_row4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide)
      (Or.inr rfl) (hmem 1 0 (by decide)) (hmem 3 0 (by decide)) (hmem 2 1 (by decide))
  have h210 : (2, (10 : Fin 11)) ∈ cl :=
    mem_closure_row4 2 1 3 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide)
      (Or.inl rfl) (hmem 1 10 (by decide)) (hmem 3 10 (by decide)) (hmem 2 9 (by decide))
  have h24 : (2, (4 : Fin 11)) ∈ cl :=
    mem_closure_col4 2 3 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 2 3 (by decide)) (hmem 2 5 (by decide)) (hmem 3 4 (by decide))
  have h14 : (1, (4 : Fin 11)) ∈ cl :=
    mem_closure_row4 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide)
      (Or.inl rfl) (hmem 0 4 (by decide)) h24 (hmem 1 3 (by decide))
  have h26 : (2, (6 : Fin 11)) ∈ cl :=
    mem_closure_col4 2 3 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 2 5 (by decide)) (hmem 2 7 (by decide)) (hmem 3 6 (by decide))
  have h16 : (1, (6 : Fin 11)) ∈ cl :=
    mem_closure_row4 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide)
      (Or.inr rfl) (hmem 0 6 (by decide)) h26 (hmem 1 7 (by decide))
  have h35 : (3, (5 : Fin 11)) ∈ cl :=
    mem_closure_col4 3 2 (Or.inr rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 3 4 (by decide)) (hmem 3 6 (by decide)) (hmem 2 5 (by decide))
  have h15 : (1, (5 : Fin 11)) ∈ cl :=
    mem_closure_col4 1 2 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide) h14 h16 (hmem 2 5 (by decide))
  have h05 : (0, (5 : Fin 11)) ∈ cl :=
    mem_closure_col4 0 1 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide) (hmem 0 4 (by decide)) (hmem 0 6 (by decide)) h15
  have h03 : (0, (3 : Fin 11)) ∈ cl :=
    mem_closure_col4 0 1 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 0 2 (by decide)) (hmem 0 4 (by decide)) (hmem 1 3 (by decide))
  have h33 : (3, (3 : Fin 11)) ∈ cl :=
    mem_closure_col4 3 2 (Or.inr rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 3 2 (by decide)) (hmem 3 4 (by decide)) (hmem 2 3 (by decide))
  have h07 : (0, (7 : Fin 11)) ∈ cl :=
    mem_closure_col4 0 1 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 0 6 (by decide)) (hmem 0 8 (by decide)) (hmem 1 7 (by decide))
  have h37 : (3, (7 : Fin 11)) ∈ cl :=
    mem_closure_col4 3 2 (Or.inr rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 3 6 (by decide)) (hmem 3 8 (by decide)) (hmem 2 7 (by decide))
  have h22 : (2, (2 : Fin 11)) ∈ cl :=
    mem_closure_col4 2 3 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 2 1 (by decide)) (hmem 2 3 (by decide)) (hmem 3 2 (by decide))
  have h12 : (1, (2 : Fin 11)) ∈ cl :=
    mem_closure_row4 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide)
      (Or.inr rfl) (hmem 0 2 (by decide)) h22 (hmem 1 3 (by decide))
  have h11 : (1, (1 : Fin 11)) ∈ cl :=
    mem_closure_col4 1 2 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide) (hmem 1 0 (by decide)) h12 (hmem 2 1 (by decide))
  have h01 : (0, (1 : Fin 11)) ∈ cl :=
    mem_closure_col4 0 1 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide) (hmem 0 0 (by decide)) (hmem 0 2 (by decide)) h11
  have h31 : (3, (1 : Fin 11)) ∈ cl :=
    mem_closure_col4 3 2 (Or.inr rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 3 0 (by decide)) (hmem 3 2 (by decide)) (hmem 2 1 (by decide))
  have h28 : (2, (8 : Fin 11)) ∈ cl :=
    mem_closure_col4 2 3 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 2 7 (by decide)) (hmem 2 9 (by decide)) (hmem 3 8 (by decide))
  have h18 : (1, (8 : Fin 11)) ∈ cl :=
    mem_closure_row4 1 0 2 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide)
      (Or.inl rfl) (hmem 0 8 (by decide)) h28 (hmem 1 7 (by decide))
  have h19 : (1, (9 : Fin 11)) ∈ cl :=
    mem_closure_col4 1 2 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide) h18 (hmem 1 10 (by decide)) (hmem 2 9 (by decide))
  have h09 : (0, (9 : Fin 11)) ∈ cl :=
    mem_closure_col4 0 1 (Or.inl rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide) (hmem 0 8 (by decide)) (hmem 0 10 (by decide)) h19
  have h39 : (3, (9 : Fin 11)) ∈ cl :=
    mem_closure_col4 3 2 (Or.inr rfl) (by decide) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (by decide)
      (hmem 3 8 (by decide)) (hmem 3 10 (by decide)) (hmem 2 9 (by decide))
  fin_cases r <;> fin_cases c
  · exact hmem 0 0 (by decide)
  · exact h01
  · exact hmem 0 2 (by decide)
  · exact h03
  · exact hmem 0 4 (by decide)
  · exact h05
  · exact hmem 0 6 (by decide)
  · exact h07
  · exact hmem 0 8 (by decide)
  · exact h09
  · exact hmem 0 10 (by decide)
  · exact hmem 1 0 (by decide)
  · exact h11
  · exact h12
  · exact hmem 1 3 (by decide)
  · exact h14
  · exact h15
  · exact h16
  · exact hmem 1 7 (by decide)
  · exact h18
  · exact h19
  · exact hmem 1 10 (by decide)
  · exact h20
  · exact hmem 2 1 (by decide)
  · exact h22
  · exact hmem 2 3 (by decide)
  · exact h24
  · exact hmem 2 5 (by decide)
  · exact h26
  · exact hmem 2 7 (by decide)
  · exact h28
  · exact hmem 2 9 (by decide)
  · exact h210
  · exact hmem 3 0 (by decide)
  · exact h31
  · exact hmem 3 2 (by decide)
  · exact h33
  · exact hmem 3 4 (by decide)
  · exact h35
  · exact hmem 3 6 (by decide)
  · exact h37
  · exact hmem 3 8 (by decide)
  · exact h39
  · exact hmem 3 10 (by decide)

end Grid4xmSpecialSets

end Papers.arxiv_2307_14033
