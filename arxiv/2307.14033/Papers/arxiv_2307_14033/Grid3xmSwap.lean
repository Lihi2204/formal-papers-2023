module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jaka Hedžet and Michael A. Henning, "$3$-Neighbor bootstrap percolation on grids",
   arXiv:2307.14033v1 (2023-07-26), https://arxiv.org/abs/2307.14033. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_14033.Prelim
public import Papers.arxiv_2307_14033.Grid3xmSetup
public import Papers.arxiv_2307_14033.Grid3xmSymmetry

/-!
# $3$-Neighbor Bootstrap Percolation in $3 \times m$ Grids: Odd-Column Induction

Proves the odd-column middle-row forcing step (`grid3_b_odd_mem_of_prev_even`) for extremal
minimum $3$-percolating sets in $P_3 \mathbin{\square} P_m$.

## Main declarations

- `Papers.arxiv_2307_14033.grid3_b_odd_mem_of_prev_even`: middle-row forcing at odd
  columns.

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  Section 3.1 inductive odd-column step.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 1. Odd-Column Middle-Row Forcing Step -/

section Grid3xmOddStep

private lemma grid3_swap_noThreeConsec_erase {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hSno : NoThreeConsecNonCornerBoundary (S : Set (Fin 3 × Fin m)))
    {t : ℕ} (ht : 2 * t + 3 < m)
    {r1 r2 : Fin 3} (hr1 : r1 = 0 ∨ r1 = 2) (hr2 : r2 = 0 ∨ r2 = 2) (hne : r1 ≠ r2)
    (hnot2 : ∀ hjm : 2 * t + 4 < m,
      ¬ ((r2, ⟨2 * t + 3, by omega⟩) ∈ S ∧ (r2, ⟨2 * t + 4, hjm⟩) ∈ S)) :
    let S0 := ((S.erase (0, ⟨2 * t + 1, by omega⟩)).erase
      (2, ⟨2 * t + 1, by omega⟩)).erase (1, ⟨2 * t + 2, by omega⟩)
    let S' := insert (1, ⟨2 * t + 1, by omega⟩)
      (insert (0, ⟨2 * t + 2, by omega⟩) (insert (2, ⟨2 * t + 2, by omega⟩) S0))
    NoThreeConsecNonCornerBoundary
      ((S'.erase (r1, ⟨2 * t + 3, by omega⟩) : Finset (Fin 3 × Fin m)) :
        Set (Fin 3 × Fin m)) := by
  intro S0 S'
  have hno0 : NoThreeConsecNonCornerBoundary
      ((S0.erase (r1, ⟨2 * t + 3, by omega⟩) : Finset (Fin 3 × Fin m)) :
        Set (Fin 3 × Fin m)) :=
    noThreeConsec_subset (fun x hx ↦ by
      simp only [S0, Finset.mem_erase] at hx; exact hx.2.2.2.2) hSno
  have hno1 : NoThreeConsecNonCornerBoundary
      ((insert (r2, ⟨2 * t + 2, by omega⟩) (S0.erase (r1, ⟨2 * t + 3, by omega⟩)) :
        Finset (Fin 3 × Fin m)) : Set (Fin 3 × Fin m)) := by
    refine noThreeConsec_insert_row0_or_2 hno0 hr2 (by omega) (by omega) ?_ ?_
    · rcases hr2 with rfl | rfl <;> simp [S0]
    · intro hjm ⟨hm1, hm2⟩
      simp only [S0, Finset.mem_erase] at hm1 hm2
      exact hnot2 hjm ⟨hm1.2.2.2.2, hm2.2.2.2.2⟩
  have hno2 : NoThreeConsecNonCornerBoundary
      ((insert (r1, ⟨2 * t + 2, by omega⟩) (insert (r2, ⟨2 * t + 2, by omega⟩)
        (S0.erase (r1, ⟨2 * t + 3, by omega⟩))) : Finset (Fin 3 × Fin m)) :
        Set (Fin 3 × Fin m)) := by
    refine noThreeConsec_insert_row0_or_2 hno1 hr1 (by omega) (by omega) ?_ ?_
    · rcases hr1 with rfl | rfl <;> simp [S0, Prod.ext_iff]
    · intro hjm ⟨hm1, _⟩
      simp only [Finset.mem_insert, S0, Finset.mem_erase] at hm1
      rcases hm1 with h | ⟨hne', _⟩
      · exact hne (congrArg Prod.fst h)
      · exact hne' rfl
  have hno3 : NoThreeConsecNonCornerBoundary
      ((insert (1, ⟨2 * t + 1, by omega⟩) (insert (r1, ⟨2 * t + 2, by omega⟩)
        (insert (r2, ⟨2 * t + 2, by omega⟩) (S0.erase (r1, ⟨2 * t + 3, by omega⟩)))) :
          Finset (Fin 3 × Fin m)) : Set (Fin 3 × Fin m)) :=
    noThreeConsec_insert_mid hno2 (by omega) (by omega)
  have heq_set : S'.erase (r1, ⟨2 * t + 3, by omega⟩) =
      insert (1, ⟨2 * t + 1, by omega⟩) (insert (r1, ⟨2 * t + 2, by omega⟩)
        (insert (r2, ⟨2 * t + 2, by omega⟩) (S0.erase (r1, ⟨2 * t + 3, by omega⟩)))) := by
    ext x
    have hne1 : (1, (⟨2 * t + 1, by omega⟩ : Fin m)) ≠ (r1, ⟨2 * t + 3, by omega⟩) := by
      intro h; have := congrArg (fun p ↦ p.1) h; rcases hr1 with rfl | rfl <;> simp at this
    have hne2 : (r1, (⟨2 * t + 2, by omega⟩ : Fin m)) ≠ (r1, ⟨2 * t + 3, by omega⟩) := by
      intro h; have := congrArg (fun p ↦ p.2.val) h; simp at this
    have hne3 : (r2, (⟨2 * t + 2, by omega⟩ : Fin m)) ≠ (r1, ⟨2 * t + 3, by omega⟩) := by
      intro h; have := congrArg (fun p ↦ p.1) h; exact hne this.symm
    rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl
    · exact (hne rfl).elim
    · simp only [S', Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hneq, rfl | rfl | rfl | hx⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr ⟨hneq, hx⟩))
      · rintro (rfl | rfl | rfl | ⟨hneq, hx⟩)
        · exact ⟨hne1, Or.inl rfl⟩
        · exact ⟨hne2, Or.inr (Or.inl rfl)⟩
        · exact ⟨hne3, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hneq, Or.inr (Or.inr (Or.inr hx))⟩
    · simp only [S', Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hneq, rfl | rfl | rfl | hx⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨hneq, hx⟩))
      · rintro (rfl | rfl | rfl | ⟨hneq, hx⟩)
        · exact ⟨hne1, Or.inl rfl⟩
        · exact ⟨hne2, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hne3, Or.inr (Or.inl rfl)⟩
        · exact ⟨hneq, Or.inr (Or.inr (Or.inr hx))⟩
    · exact (hne rfl).elim
  rw [heq_set]
  exact hno3

private lemma grid3_swap_contra_both_rows {m : ℕ} {S' : Finset (Fin 3 × Fin m)}
    (hS'min : IsMinPercolatingSet (rectGridGraph 3 m) 3 (S' : Set _))
    {t : ℕ} (hjm : 2 * t + 4 < m)
    (ha2' : (0, ⟨2 * t + 2, by omega⟩) ∈ S') (hc2' : (2, ⟨2 * t + 2, by omega⟩) ∈ S')
    (ha3' : (0, ⟨2 * t + 3, by omega⟩) ∈ S') (ha4' : (0, ⟨2 * t + 4, hjm⟩) ∈ S')
    (hc3' : (2, ⟨2 * t + 3, by omega⟩) ∈ S') (hc4' : (2, ⟨2 * t + 4, hjm⟩) ∈ S') : False := by
  classical
  by_cases hb3 : (1, ⟨2 * t + 3, by omega⟩) ∈ S'
  · refine not_percolate_of_card_lt hS'min (Finset.card_erase_lt_of_mem ha3') fun v hv ↦ ?_
    by_cases hveq : v = (0, ⟨2 * t + 3, by omega⟩)
    · subst hveq
      exact mem_closure_row_adj_mid (Or.inl rfl) (by omega) hjm
        (Finset.mem_erase.mpr ⟨by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this,
          ha2'⟩)
        (Finset.mem_erase.mpr ⟨by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this,
          ha4'⟩)
        (Finset.mem_erase.mpr ⟨by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this,
          hb3⟩)
    · exact subset_percolationClosure (rectGridGraph 3 m) 3 _ (Finset.mem_erase.mpr ⟨hveq, hv⟩)
  · let T'' := insert (1, ⟨2 * t + 3, by omega⟩)
      ((S'.erase (0, ⟨2 * t + 3, by omega⟩)).erase (2, ⟨2 * t + 3, by omega⟩))
    have hmem_c3 : (2, ⟨2 * t + 3, by omega⟩) ∈ S'.erase (0, ⟨2 * t + 3, by omega⟩) :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this, hc3'⟩
    have hcard_lt : T''.card < S'.card := by
      have hnotin : (1, ⟨2 * t + 3, by omega⟩) ∉
          (S'.erase (0, ⟨2 * t + 3, by omega⟩)).erase (2, ⟨2 * t + 3, by omega⟩) := by
        simp [hb3]
      rw [Finset.card_insert_of_notMem hnotin]
      have h1 := Finset.card_erase_add_one hmem_c3
      have h2 := Finset.card_erase_add_one ha3'
      omega
    refine not_percolate_of_card_lt hS'min hcard_lt fun v hv ↦ ?_
    have hsub_in : ∀ {x : Fin 3 × Fin m}, x ∈ S' →
        x ≠ (0, ⟨2 * t + 3, by omega⟩) → x ≠ (2, ⟨2 * t + 3, by omega⟩) → x ∈ T'' :=
      fun hx h1 h2 ↦ Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩)
    by_cases hva3 : v = (0, ⟨2 * t + 3, by omega⟩)
    · subst hva3
      exact mem_closure_row_adj_mid (Or.inl rfl) (by omega) hjm
        (hsub_in ha2'
          (by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this)
          (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this))
        (hsub_in ha4'
          (by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this)
          (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this))
        (Finset.mem_insert_self _ _)
    · by_cases hvc3 : v = (2, ⟨2 * t + 3, by omega⟩)
      · subst hvc3
        exact mem_closure_row_adj_mid (Or.inr rfl) (by omega) hjm
          (hsub_in hc2'
            (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
            (by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this))
          (hsub_in hc4'
            (by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this)
            (by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this))
          (Finset.mem_insert_self _ _)
      · exact subset_percolationClosure (rectGridGraph 3 m) 3 _ (hsub_in hv hva3 hvc3)

private lemma grid3_b_odd_case_both {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hS : IsOptimalMinSet3 S) {t : ℕ} (ht : 2 * t + 3 < m)
    (ha : (0, ⟨2 * t, by omega⟩) ∈ S) (hc : (2, ⟨2 * t, by omega⟩) ∈ S)
    (hbnot : (1, ⟨2 * t + 1, by omega⟩) ∉ S)
    (ha1 : (0, ⟨2 * t + 1, by omega⟩) ∈ S) (hc1 : (2, ⟨2 * t + 1, by omega⟩) ∈ S) : False := by
  classical
  have hm3 : 3 ≤ m := by omega
  rcases hS with ⟨hSmin, hSno, hSmaxB, _⟩
  have hSm := isMin_rectGrid hSmin
  have ha2_not : (0, ⟨2 * t + 2, by omega⟩) ∉ S :=
    row_not_three_consec hm3 hSno (Or.inl rfl) (by omega) ha ha1
  have hc2_not : (2, ⟨2 * t + 2, by omega⟩) ∉ S :=
    row_not_three_consec hm3 hSno (Or.inr rfl) (by omega) hc hc1
  have hb2 : (1, ⟨2 * t + 2, by omega⟩) ∈ S := by
    have hcol2 : 1 ≤ (S ∩ gridColFinset ⟨2 * t + 2, by omega⟩).card :=
      one_le_card_inter_gridColFinset (by decide) ⟨2 * t + 2, by omega⟩ hSm.isPercolatingSet
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hcol2
    rw [Finset.mem_inter, mem_gridColFinset] at hu
    rcases u with ⟨ur, uc⟩
    have hueq : uc = ⟨2 * t + 2, by omega⟩ := hu.2
    rw [hueq] at hu
    fin_cases ur
    · exact (ha2_not hu.1).elim
    · exact hu.1
    · exact (hc2_not hu.1).elim
  let S0 := ((S.erase (0, ⟨2 * t + 1, by omega⟩)).erase
    (2, ⟨2 * t + 1, by omega⟩)).erase (1, ⟨2 * t + 2, by omega⟩)
  let S' := insert (1, ⟨2 * t + 1, by omega⟩)
    (insert (0, ⟨2 * t + 2, by omega⟩) (insert (2, ⟨2 * t + 2, by omega⟩) S0))
  have hcardS' : S'.card = S.card := by
    have h1 : (1, ⟨2 * t + 2, by omega⟩) ∈ S := hb2
    have h2 : (2, ⟨2 * t + 1, by omega⟩) ∈ S.erase (1, ⟨2 * t + 2, by omega⟩) :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this, hc1⟩
    have h3 : (0, ⟨2 * t + 1, by omega⟩) ∈
        (S.erase (1, ⟨2 * t + 2, by omega⟩)).erase (2, ⟨2 * t + 1, by omega⟩) :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this,
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this, ha1⟩⟩
    have hne1 : (2, ⟨2 * t + 2, by omega⟩) ∉ S0 := by simp [S0, hc2_not]
    have hne2 : (0, ⟨2 * t + 2, by omega⟩) ∉ insert (2, ⟨2 * t + 2, by omega⟩) S0 := by
      simp [S0, Prod.ext_iff, ha2_not]
    have hne3 : (1, ⟨2 * t + 1, by omega⟩) ∉
        insert (0, ⟨2 * t + 2, by omega⟩) (insert (2, ⟨2 * t + 2, by omega⟩) S0) := by
      simp [S0, Prod.ext_iff, hbnot]
    rw [Finset.card_insert_of_notMem hne3, Finset.card_insert_of_notMem hne2,
      Finset.card_insert_of_notMem hne1]
    have heq_er : S0 = ((S.erase (1, ⟨2 * t + 2, by omega⟩)).erase
        (2, ⟨2 * t + 1, by omega⟩)).erase (0, ⟨2 * t + 1, by omega⟩) := by
      ext x; simp only [S0, Finset.mem_erase]; tauto
    rw [heq_er]
    have hce1 := Finset.card_erase_add_one h1
    have hce2 := Finset.card_erase_add_one h2
    have hce3 := Finset.card_erase_add_one h3
    omega
  have hS'min : IsMinPercolatingSet (rectGridGraph 3 m) 3 (S' : Set _) := by
    refine percolate_by_swap_set hSm hcardS' fun v hv ↦ ?_
    have ha0m : (0, ⟨2 * t, by omega⟩) ∈ S' := by simp [S', S0, Prod.ext_iff, ha]
    have hc0m : (2, ⟨2 * t, by omega⟩) ∈ S' := by simp [S', S0, Prod.ext_iff, hc]
    have hb1m : (1, ⟨2 * t + 1, by omega⟩) ∈ S' := Finset.mem_insert_self _ _
    have ha2m : (0, ⟨2 * t + 2, by omega⟩) ∈ S' :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hc2m : (2, ⟨2 * t + 2, by omega⟩) ∈ S' :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    by_cases hva1 : v = (0, ⟨2 * t + 1, by omega⟩)
    · subst hva1; exact mem_closure_row_adj_mid (Or.inl rfl) (by omega) (by omega) ha0m ha2m hb1m
    · by_cases hvc1 : v = (2, ⟨2 * t + 1, by omega⟩)
      · subst hvc1; exact mem_closure_row_adj_mid (Or.inr rfl) (by omega) (by omega) hc0m hc2m hb1m
      · by_cases hvb2 : v = (1, ⟨2 * t + 2, by omega⟩)
        · subst hvb2
          exact mem_closure_mid_adj (by omega) (by omega) (Or.inr (by dsimp)) ha2m hc2m hb1m
        · exact subset_percolationClosure (rectGridGraph 3 m) 3 _
            (by simp [S', S0, hva1, hvc1, hvb2, hv])
  have hltB : (S ∩ bEven3 m).card < (S' ∩ bEven3 m).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
      ⟨(1, ⟨2 * t + 1, by omega⟩), by simp [S', mem_bEven3], by simp [hbnot]⟩)
    intro x hx
    rw [Finset.mem_inter] at hx ⊢
    have hx1 : x.1 = 1 := (mem_bEven3.mp hx.2).1
    have hx2 : x.2.val % 2 = 1 := (mem_bEven3.mp hx.2).2
    refine ⟨?_, hx.2⟩
    simp only [S', S0, Finset.mem_insert, Finset.mem_erase]
    right; right; right
    refine ⟨?_, ?_, ?_, hx.1⟩ <;> intro heq <;> subst heq <;> simp at hx1 hx2
  have hS'_mem : ∀ {r' : Fin 3}, r' = 0 ∨ r' = 2 → ∀ {k : ℕ} (hk : k < m), 2 * t + 3 ≤ k →
      ((r', ⟨k, hk⟩) ∈ S' ↔ (r', ⟨k, hk⟩) ∈ S) := by
    intro r' hr' k hk hkge
    simp only [S', S0, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (h | h | h | ⟨_, _, _, hS⟩)
      · have hfst := congrArg Prod.fst h; rcases hr' with rfl | rfl <;> simp at hfst
      · have hsnd := congrArg (fun p ↦ p.2.val) h; dsimp at hsnd; omega
      · have hsnd := congrArg (fun p ↦ p.2.val) h; dsimp at hsnd; omega
      · exact hS
    · intro hS
      right; right; right
      refine ⟨fun h ↦ by have hf := congrArg Prod.fst h; rcases hr' with rfl | rfl <;> simp at hf,
        fun h ↦ by have hs := congrArg (fun p ↦ p.2.val) h; dsimp at hs; omega,
        fun h ↦ by have hs := congrArg (fun p ↦ p.2.val) h; dsimp at hs; omega, hS⟩
  by_cases ha34 : ∃ hjm : 2 * t + 4 < m,
      (0, ⟨2 * t + 3, by omega⟩) ∈ S ∧ (0, ⟨2 * t + 4, hjm⟩) ∈ S
  · rcases ha34 with ⟨hjm, ha3, ha4⟩
    have ha3' : (0, ⟨2 * t + 3, by omega⟩) ∈ S' := (hS'_mem (Or.inl rfl) _ (by omega)).mpr ha3
    have ha4' : (0, ⟨2 * t + 4, hjm⟩) ∈ S' := (hS'_mem (Or.inl rfl) _ (by omega)).mpr ha4
    by_cases hc34 : (2, ⟨2 * t + 3, by omega⟩) ∈ S ∧ (2, ⟨2 * t + 4, hjm⟩) ∈ S
    · exact grid3_swap_contra_both_rows hS'min hjm
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        ha3' ha4' ((hS'_mem (Or.inr rfl) _ (by omega)).mpr hc34.1)
        ((hS'_mem (Or.inr rfl) _ (by omega)).mpr hc34.2)
    · exact resolve_row_triple_in_swap hS'min hSmaxB (by omega) hjm (by omega) (Or.inl rfl)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ha3' ha4'
        (grid3_swap_noThreeConsec_erase hSno ht (Or.inl rfl) (Or.inr rfl) (by decide) fun hjm' ↦ by
          have : hjm' = hjm := rfl; exact hc34)
        hltB.le
  · by_cases hc34 : ∃ hjm : 2 * t + 4 < m,
        (2, ⟨2 * t + 3, by omega⟩) ∈ S ∧ (2, ⟨2 * t + 4, hjm⟩) ∈ S
    · rcases hc34 with ⟨hjm, hc3, hc4⟩
      exact resolve_row_triple_in_swap hS'min hSmaxB (by omega) hjm (by omega) (Or.inr rfl)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        ((hS'_mem (Or.inr rfl) _ (by omega)).mpr hc3)
        ((hS'_mem (Or.inr rfl) _ (by omega)).mpr hc4)
        (grid3_swap_noThreeConsec_erase hSno ht (Or.inr rfl) (Or.inl rfl) (by decide)
          fun hjm' ⟨h1, h2⟩ ↦ ha34 ⟨hjm', h1, h2⟩)
        hltB.le
    · have hnoS0 : NoThreeConsecNonCornerBoundary (S0 : Set (Fin 3 × Fin m)) :=
        noThreeConsec_subset (fun x hx ↦ by simp only [S0, Finset.mem_erase] at hx; exact hx.2.2.2)
          hSno
      have hno1 : NoThreeConsecNonCornerBoundary
          ((insert (2, ⟨2 * t + 2, by omega⟩) S0 : Finset (Fin 3 × Fin m)) :
            Set (Fin 3 × Fin m)) :=
        noThreeConsec_insert_row0_or_2 hnoS0 (Or.inr rfl) (by omega) (by omega) (by simp [S0])
          fun hjm ⟨h1, h2⟩ ↦ by
            simp only [S0, Finset.mem_erase] at h1 h2; exact hc34 ⟨hjm, h1.2.2.2, h2.2.2.2⟩
      have hno2 : NoThreeConsecNonCornerBoundary
          ((insert (0, ⟨2 * t + 2, by omega⟩) (insert (2, ⟨2 * t + 2, by omega⟩) S0) :
            Finset (Fin 3 × Fin m)) : Set (Fin 3 × Fin m)) :=
        noThreeConsec_insert_row0_or_2 hno1 (Or.inl rfl) (by omega) (by omega) (by simp [S0])
          fun hjm ⟨h1, h2⟩ ↦ by
            simp only [Finset.mem_insert, S0, Finset.mem_erase, Prod.ext_iff] at h1 h2
            refine ha34 ⟨hjm, ?_, ?_⟩
            · rcases h1 with h | h <;> [simp at h; exact h.2.2.2]
            · rcases h2 with h | h <;> [simp at h; exact h.2.2.2]
      have hS'no : NoThreeConsecNonCornerBoundary (S' : Set (Fin 3 × Fin m)) :=
        noThreeConsec_insert_mid hno2 (by omega) (by omega)
      have hmax := hSmaxB S' (isMin_boxProd hS'min) hS'no
      omega

private lemma grid3_b_odd_case_one {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hS : IsOptimalMinSet3 S) {t : ℕ} (ht : 2 * t + 3 < m)
    (ha : (0, ⟨2 * t, by omega⟩) ∈ S)
    (hbnot : (1, ⟨2 * t + 1, by omega⟩) ∉ S)
    (ha1 : (0, ⟨2 * t + 1, by omega⟩) ∈ S) (hc1 : (2, ⟨2 * t + 1, by omega⟩) ∉ S) : False := by
  classical
  have hm3 : 3 ≤ m := by omega
  rcases hS with ⟨hSmin, hSno, hSmaxB, _⟩
  have hSm := isMin_rectGrid hSmin
  have ha2_not : (0, ⟨2 * t + 2, by omega⟩) ∉ S :=
    row_not_three_consec hm3 hSno (Or.inl rfl) (by omega) ha ha1
  have hc2 : (2, ⟨2 * t + 2, by omega⟩) ∈ S := by
    rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
        (u := (2, ⟨2 * t + 1, by omega⟩)) (v := (2, ⟨2 * t + 2, by omega⟩))
        (rectGrid_adj_col 2 (Or.inl rfl)) (by simp) (by simp) hSm.isPercolatingSet with h | h
    · exact (hc1 h).elim
    · exact h
  have hb2 : (1, ⟨2 * t + 2, by omega⟩) ∈ S := by
    have hchain := exists_mem_of_isPercolatingSet_three_of_chain
      [(2, (⟨2 * t + 1, by omega⟩ : Fin m)), (1, ⟨2 * t + 1, by omega⟩),
        (1, ⟨2 * t + 2, by omega⟩), (0, ⟨2 * t + 2, by omega⟩)]
      (by simp)
      (by
        refine List.nodup_cons.mpr
          ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, by simp⟩⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff]
          rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> revert h <;> decide
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff, Fin.ext_iff]
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · omega
          · revert h; decide
        · simp only [List.mem_singleton, Prod.ext_iff]
          rintro ⟨h, _⟩; revert h; decide)
      (by
        refine List.isChain_cons_cons.mpr ⟨rectGrid_adj_row _ (Or.inr rfl),
          List.isChain_cons_cons.mpr ⟨rectGrid_adj_col _ (Or.inl rfl),
            List.isChain_cons_cons.mpr ⟨rectGrid_adj_row _ (Or.inr rfl), by simp⟩⟩⟩)
      (by simp) (by simp) hSm.isPercolatingSet
    rcases hchain with ⟨x, hxL, hxS⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL
    rcases hxL with rfl | rfl | rfl | rfl
    · exact (hc1 hxS).elim
    · exact (hbnot hxS).elim
    · exact hxS
    · exact (ha2_not hxS).elim
  let S0 := (S.erase (0, ⟨2 * t + 1, by omega⟩)).erase (1, ⟨2 * t + 2, by omega⟩)
  let S' := insert (1, ⟨2 * t + 1, by omega⟩) (insert (0, ⟨2 * t + 2, by omega⟩) S0)
  have hcardS' : S'.card = S.card := by
    have hne1 : (0, ⟨2 * t + 2, by omega⟩) ∉ S0 := by simp [S0, ha2_not]
    have hne2 : (1, ⟨2 * t + 1, by omega⟩) ∉ insert (0, ⟨2 * t + 2, by omega⟩) S0 := by
      simp [S0, Prod.ext_iff, hbnot]
    rw [Finset.card_insert_of_notMem hne2, Finset.card_insert_of_notMem hne1]
    have h1 : (1, ⟨2 * t + 2, by omega⟩) ∈ S.erase (0, ⟨2 * t + 1, by omega⟩) :=
      Finset.mem_erase.mpr ⟨by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this, hb2⟩
    have hce1 := Finset.card_erase_add_one h1
    have hce2 := Finset.card_erase_add_one ha1
    dsimp only [S0]
    omega
  have hS'min : IsMinPercolatingSet (rectGridGraph 3 m) 3 (S' : Set _) := by
    refine percolate_by_swap_set hSm hcardS' fun v hv ↦ ?_
    have ha0m : (0, ⟨2 * t, by omega⟩) ∈ S' := by simp [S', S0, Prod.ext_iff, ha]
    have hc2m : (2, ⟨2 * t + 2, by omega⟩) ∈ S' := by simp [S', S0, Prod.ext_iff, hc2]
    have hb1m : (1, ⟨2 * t + 1, by omega⟩) ∈ S' := Finset.mem_insert_self _ _
    have ha2m : (0, ⟨2 * t + 2, by omega⟩) ∈ S' :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    by_cases hva1 : v = (0, ⟨2 * t + 1, by omega⟩)
    · subst hva1; exact mem_closure_row_adj_mid (Or.inl rfl) (by omega) (by omega) ha0m ha2m hb1m
    · by_cases hvb2 : v = (1, ⟨2 * t + 2, by omega⟩)
      · subst hvb2
        exact mem_closure_mid_adj (by omega) (by omega) (Or.inr (by dsimp)) ha2m hc2m hb1m
      · exact subset_percolationClosure (rectGridGraph 3 m) 3 _ (by simp [S', S0, hva1, hvb2, hv])
  have hltB : (S ∩ bEven3 m).card < (S' ∩ bEven3 m).card := by
    have hss : S ∩ bEven3 m ⊂ S' ∩ bEven3 m := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(1, ⟨2 * t + 1, by omega⟩), ?_, ?_⟩
        · simp [S', mem_bEven3]
        · simp [hbnot]
      · intro x hx
        rw [Finset.mem_inter] at hx ⊢
        have hx1 : x.1 = 1 := (mem_bEven3.mp hx.2).1
        have hx2 : x.2.val % 2 = 1 := (mem_bEven3.mp hx.2).2
        refine ⟨?_, hx.2⟩
        simp only [S', S0, Finset.mem_insert, Finset.mem_erase]
        right; right
        refine ⟨?_, ?_, hx.1⟩ <;> intro heq <;> subst heq <;> simp at hx1 hx2
    exact Finset.card_lt_card hss
  by_cases ha34 : ∃ hjm : 2 * t + 4 < m,
      (0, ⟨2 * t + 3, by omega⟩) ∈ S ∧ (0, ⟨2 * t + 4, hjm⟩) ∈ S
  · rcases ha34 with ⟨hjm, ha3, ha4⟩
    have ha3' : (0, ⟨2 * t + 3, by omega⟩) ∈ S' := by simp [S', S0, ha3]
    have ha4' : (0, ⟨2 * t + 4, hjm⟩) ∈ S' := by simp [S', S0, ha4]
    have hno_er : NoThreeConsecNonCornerBoundary
        ((S'.erase (0, ⟨2 * t + 3, by omega⟩) : Finset (Fin 3 × Fin m)) :
          Set (Fin 3 × Fin m)) := by
      have hno0 : NoThreeConsecNonCornerBoundary
          ((S0.erase (0, ⟨2 * t + 3, by omega⟩) : Finset (Fin 3 × Fin m)) :
            Set (Fin 3 × Fin m)) :=
        noThreeConsec_subset (fun x hx ↦ by
          simp only [S0, Finset.mem_erase] at hx; exact hx.2.2.2) hSno
      have hno1 : NoThreeConsecNonCornerBoundary
          ((insert (0, ⟨2 * t + 2, by omega⟩) (S0.erase (0, ⟨2 * t + 3, by omega⟩)) :
            Finset (Fin 3 × Fin m)) : Set (Fin 3 × Fin m)) :=
        noThreeConsec_insert_row0_or_2 hno0 (Or.inl rfl) (by omega) (by omega)
          (by simp [S0]) fun _ ⟨hm1, _⟩ ↦ by simp at hm1
      have heq_set : S'.erase (0, ⟨2 * t + 3, by omega⟩) =
          insert (1, ⟨2 * t + 1, by omega⟩)
            (insert (0, ⟨2 * t + 2, by omega⟩) (S0.erase (0, ⟨2 * t + 3, by omega⟩))) := by
        ext x
        simp only [S', Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hne, rfl | rfl | hx⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hne, hx⟩)
        · rintro (rfl | rfl | ⟨hne, hx⟩)
          · exact ⟨by simp [Prod.ext_iff], Or.inl rfl⟩
          · exact ⟨by simp [Prod.ext_iff, Fin.ext_iff], Or.inr (Or.inl rfl)⟩
          · exact ⟨hne, Or.inr (Or.inr hx)⟩
      rw [heq_set]
      exact noThreeConsec_insert_mid hno1 (by omega) (by omega)
    exact resolve_row_triple_in_swap hS'min hSmaxB (by omega) hjm (by omega) (Or.inl rfl)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) ha3' ha4' hno_er hltB.le
  · have hnoS0 : NoThreeConsecNonCornerBoundary (S0 : Set (Fin 3 × Fin m)) :=
      noThreeConsec_subset (fun x hx ↦ by simp only [S0, Finset.mem_erase] at hx; exact hx.2.2)
        hSno
    have hno1 : NoThreeConsecNonCornerBoundary
        ((insert (0, ⟨2 * t + 2, by omega⟩) S0 : Finset (Fin 3 × Fin m)) :
          Set (Fin 3 × Fin m)) :=
      noThreeConsec_insert_row0_or_2 hnoS0 (Or.inl rfl) (by omega) (by omega) (by simp [S0])
        fun hjm ⟨h1, h2⟩ ↦ by
          simp only [S0, Finset.mem_erase] at h1 h2
          exact ha34 ⟨hjm, h1.2.2, h2.2.2⟩
    have hS'no : NoThreeConsecNonCornerBoundary (S' : Set (Fin 3 × Fin m)) :=
      noThreeConsec_insert_mid hno1 (by omega) (by omega)
    have hmax := hSmaxB S' (isMin_boxProd hS'min) hS'no
    omega

private lemma grid3_b_odd_mem_of_prev_even_asym {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hS : IsOptimalMinSet3 S) {t : ℕ} (ht : 2 * t + 3 < m)
    (ha : (0, ⟨2 * t, by omega⟩) ∈ S) (hc : (2, ⟨2 * t, by omega⟩) ∈ S)
    (hbnot : (1, ⟨2 * t + 1, by omega⟩) ∉ S) (ha1 : (0, ⟨2 * t + 1, by omega⟩) ∈ S) : False := by
  by_cases hc1 : (2, ⟨2 * t + 1, by omega⟩) ∈ S
  · exact grid3_b_odd_case_both hS ht ha hc hbnot ha1 hc1
  · exact grid3_b_odd_case_one hS ht ha hbnot ha1 hc1

lemma grid3_b_odd_mem_of_prev_even {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hS : IsOptimalMinSet3 S) {t : ℕ} (ht : 2 * t + 3 < m)
    (ha : (0, ⟨2 * t, by omega⟩) ∈ S) (hc : (2, ⟨2 * t, by omega⟩) ∈ S) :
    (1, ⟨2 * t + 1, by omega⟩) ∈ S := by
  classical
  by_contra hb_not
  have hcol : 1 ≤ (S ∩ gridColFinset ⟨2 * t + 1, by omega⟩).card :=
    one_le_card_inter_gridColFinset (by decide) ⟨2 * t + 1, by omega⟩
      (isMin_rectGrid hS.1).isPercolatingSet
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcol
  rw [Finset.mem_inter, mem_gridColFinset] at hw
  rcases w with ⟨wr, wc⟩
  have hwc : wc = ⟨2 * t + 1, by omega⟩ := hw.2
  rw [hwc] at hw
  fin_cases wr
  · exact grid3_b_odd_mem_of_prev_even_asym hS ht ha hc hb_not hw.1
  · exact hb_not hw.1
  · refine grid3_b_odd_mem_of_prev_even_asym (isOptimalMinSet3_image_revRow hS) ht
      (Finset.mem_image.mpr ⟨(2, ⟨2 * t, by omega⟩), hc, by simp [rectGridRevRowIso_apply]⟩)
      (Finset.mem_image.mpr ⟨(0, ⟨2 * t, by omega⟩), ha, by simp [rectGridRevRowIso_apply]⟩) ?_
      (Finset.mem_image.mpr ⟨(2, ⟨2 * t + 1, by omega⟩), hw.1, by simp [rectGridRevRowIso_apply]⟩)
    intro hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨⟨r', c'⟩, hr', hprod⟩
    rw [rectGridRevRowIso_apply] at hprod
    obtain ⟨hr'1, hc'⟩ := Prod.mk.inj hprod
    have hr'eq : r' = 1 := by fin_cases r' <;> simp_all
    subst hr'eq
    rw [Fin.ext_iff] at hc'
    dsimp at hc'
    exact hb_not (by convert hr' using 2; exact Fin.ext hc'.symm)

end Grid3xmOddStep

end Papers.arxiv_2307_14033
