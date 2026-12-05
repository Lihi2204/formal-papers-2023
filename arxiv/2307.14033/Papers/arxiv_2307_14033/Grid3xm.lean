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
public import Papers.arxiv_2307_14033.Grid3xmSwap

/-!
# $3$-Neighbor Bootstrap Percolation in $3 \times m$ Grids: Claims 1–4 and Theorem 2.1

Formalizes Claims 1–4 (`\label{c:claim1}`–`\label{c:claim4}`), uniqueness of extremal sets,
counterexamples to the literal sign reversals in Claims 2 and 4, and Theorem 2.1 of Jaka Hedžet
and Michael A. Henning (`arXiv:2307.14033v1`, 2023-07-26).

## Main declarations

- `Papers.arxiv_2307_14033.grid3_claim1`, `Papers.arxiv_2307_14033.grid3_claim2_repaired`,
  `Papers.arxiv_2307_14033.grid3_claim3`, `Papers.arxiv_2307_14033.grid3_claim4_repaired`.
- `Papers.arxiv_2307_14033.grid3_claim2_counterexample`,
  `Papers.arxiv_2307_14033.grid3_claim4_counterexample`.
- `Papers.arxiv_2307_14033.eq_targetSet3_of_isOptimalMinSet3`,
  `Papers.arxiv_2307_14033.isOptimalMinSet3_targetSet3`,
  `Papers.arxiv_2307_14033.percolationNumber_three_pathBox_three`.

## Source correspondence

- `main.tex` (`arXiv:2307.14033v1`, 2023-07-26):
  - `\label{c:claim1}`: `Papers.arxiv_2307_14033.grid3_claim1`
  - `\label{c:claim2}`: `Papers.arxiv_2307_14033.grid3_claim2_repaired` (counterexample
    in `Papers.arxiv_2307_14033.grid3_claim2_counterexample`)
  - `\label{c:claim3}`: `Papers.arxiv_2307_14033.grid3_claim3`
  - `\label{c:claim4}`: `Papers.arxiv_2307_14033.grid3_claim4_repaired` (counterexample
    in `Papers.arxiv_2307_14033.grid3_claim4_counterexample`)
  - `\label{thm:3xm}`: `Papers.arxiv_2307_14033.percolationNumber_three_pathBox_three`

## Formalization Notes

- Claims 2 and 4 state `≠ ∅` instead of `= ∅`;
  formalized with emptiness and explicit $P_3 \mathbin{\square} P_4$ / $P_3 \mathbin{\square} P_6$
  counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2307_14033

open SimpleGraph Combinatorics.Grid PaperLib.SimpleGraph PaperLib.Combinatorics.Grid

/-! ### 1. Claims 1–4, Uniqueness, and Theorem 2.1 -/

section Grid3xmInduction

private lemma grid3_a_odd_notMem_of_prev_asym {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hS : IsOptimalMinSet3 S) {t : ℕ} (ht : 2 * t + 3 < m)
    (ha : (0, ⟨2 * t, by omega⟩) ∈ S) (hb1 : (1, ⟨2 * t + 1, by omega⟩) ∈ S)
    (ha1 : (0, ⟨2 * t + 1, by omega⟩) ∈ S) : False := by
  classical
  have hm3 : 3 ≤ m := by omega
  rcases hS with ⟨hSmin, hSno, hSmaxB, hSmaxAC⟩
  have hSm := isMin_rectGrid hSmin
  have ha2_not : (0, ⟨2 * t + 2, by omega⟩) ∉ S :=
    row_not_three_consec hm3 hSno (Or.inl rfl) (by omega) ha ha1
  let S0 := S.erase (0, ⟨2 * t + 1, by omega⟩)
  let S' := insert (0, ⟨2 * t + 2, by omega⟩) S0
  have hcardS' : S'.card = S.card := by
    rw [Finset.card_insert_of_notMem (by simp [S0, ha2_not]), Finset.card_erase_add_one ha1]
  have hS'min : IsMinPercolatingSet (rectGridGraph 3 m) 3 (S' : Set _) := by
    refine percolate_by_swap_set hSm hcardS' fun v hv ↦ ?_
    have ha0m : (0, ⟨2 * t, by omega⟩) ∈ S' := by simp [S', S0, Prod.ext_iff, ha]
    have hb1m : (1, ⟨2 * t + 1, by omega⟩) ∈ S' := by simp [S', S0, Prod.ext_iff, hb1]
    have ha2m : (0, ⟨2 * t + 2, by omega⟩) ∈ S' := Finset.mem_insert_self _ _
    by_cases hva1 : v = (0, ⟨2 * t + 1, by omega⟩)
    · subst hva1; exact mem_closure_row_adj_mid (Or.inl rfl) (by omega) (by omega) ha0m ha2m hb1m
    · exact subset_percolationClosure (rectGridGraph 3 m) 3 _ (by simp [S', S0, hva1, hv])
  have heqB : (S' ∩ bEven3 m).card = (S ∩ bEven3 m).card := by
    congr 1
    ext ⟨r, j⟩
    simp only [S', S0, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, mem_bEven3,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩ | ⟨_, hj⟩, hr1, hjodd⟩
      · simp [h1] at hr1
      · exact ⟨hj, hr1, hjodd⟩
    · rintro ⟨hj, hr1, hjodd⟩
      exact ⟨Or.inr ⟨fun h ↦ by have h1 := congrArg Prod.fst h; simp at h1; simp [h1] at hr1, hj⟩,
        hr1, hjodd⟩
  have hltAC : (S ∩ (aOdd3 m ∪ cOdd3 m)).card < (S' ∩ (aOdd3 m ∪ cOdd3 m)).card := by
    have hss : S ∩ (aOdd3 m ∪ cOdd3 m) ⊂ S' ∩ (aOdd3 m ∪ cOdd3 m) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(0, ⟨2 * t + 2, by omega⟩), ?_, ?_⟩
        · simp [S', mem_aOdd3, show (2 * t + 2) % 2 = 0 by omega]
        · simp [ha2_not]
      · intro x hx
        rw [Finset.mem_inter] at hx ⊢
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hx.1⟩), hx.2⟩
        intro heq
        rw [heq] at hx
        simp only [Finset.mem_union, mem_aOdd3, mem_cOdd3] at hx
        rcases hx.2 with ⟨_, h0⟩ | ⟨h2, _⟩
        · omega
        · simp at h2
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
          simp only [S0, Finset.mem_erase] at hx; exact hx.2.2) hSno
      have hno1 : NoThreeConsecNonCornerBoundary
          ((insert (0, ⟨2 * t + 2, by omega⟩) (S0.erase (0, ⟨2 * t + 3, by omega⟩)) :
            Finset (Fin 3 × Fin m)) : Set (Fin 3 × Fin m)) :=
        noThreeConsec_insert_row0_or_2 hno0 (Or.inl rfl) (by omega) (by omega)
          (by simp [S0]) fun _ ⟨hm1, _⟩ ↦ by simp at hm1
      have heq_set : S'.erase (0, ⟨2 * t + 3, by omega⟩) =
          insert (0, ⟨2 * t + 2, by omega⟩) (S0.erase (0, ⟨2 * t + 3, by omega⟩)) := by
        ext x
        simp only [S', Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hne, rfl | hx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, hx⟩
        · rintro (rfl | ⟨hne, hx⟩)
          · exact ⟨by simp [Prod.ext_iff, Fin.ext_iff], Or.inl rfl⟩
          · exact ⟨hne, Or.inr hx⟩
      rw [heq_set]
      exact hno1
    exact resolve_row_triple_in_swap hS'min hSmaxB (by omega) hjm (by omega) (Or.inl rfl)
      (Finset.mem_insert_self _ _) ha3' ha4' hno_er heqB.symm.le
  · have hnoS0 : NoThreeConsecNonCornerBoundary (S0 : Set (Fin 3 × Fin m)) :=
      noThreeConsec_subset (fun x hx ↦ Finset.mem_erase.mp hx |>.2) hSno
    have hS'no : NoThreeConsecNonCornerBoundary (S' : Set (Fin 3 × Fin m)) :=
      noThreeConsec_insert_row0_or_2 hnoS0 (Or.inl rfl) (by omega) (by omega) (by simp [S0])
        fun hjm ⟨h1, h2⟩ ↦ by
          simp only [S0, Finset.mem_erase] at h1 h2
          exact ha34 ⟨hjm, h1.2, h2.2⟩
    have hmax := hSmaxAC S' (isMin_boxProd hS'min) hS'no heqB
    omega

private lemma grid3_a_c_odd_notMem_of_prev {m : ℕ} {S : Finset (Fin 3 × Fin m)}
    (hS : IsOptimalMinSet3 S) {t : ℕ} (ht : 2 * t + 3 < m)
    (ha : (0, ⟨2 * t, by omega⟩) ∈ S) (hc : (2, ⟨2 * t, by omega⟩) ∈ S)
    (hb1 : (1, ⟨2 * t + 1, by omega⟩) ∈ S) :
    (0, ⟨2 * t + 1, by omega⟩) ∉ S ∧ (2, ⟨2 * t + 1, by omega⟩) ∉ S := by
  refine ⟨fun ha1 ↦ grid3_a_odd_notMem_of_prev_asym hS ht ha hb1 ha1, fun hc1 ↦ ?_⟩
  refine grid3_a_odd_notMem_of_prev_asym (isOptimalMinSet3_image_revRow hS) ht
    (Finset.mem_image.mpr ⟨(2, ⟨2 * t, by omega⟩), hc, by simp [rectGridRevRowIso_apply]⟩)
    (Finset.mem_image.mpr ⟨(1, ⟨2 * t + 1, by omega⟩), hb1, by simp [rectGridRevRowIso_apply]⟩)
    (Finset.mem_image.mpr ⟨(2, ⟨2 * t + 1, by omega⟩), hc1, by simp [rectGridRevRowIso_apply]⟩)

/-- For `4 ≤ m`, every extremal minimum $3$-percolating finset `S` of `pathGraph 3 □ pathGraph m`
satisfying `IsOptimalMinSet3 S` contains `(1, 1)`. -/
theorem grid3_claim1 {m : ℕ} (hm : 4 ≤ m) {S : Finset (Fin 3 × Fin m)} (hS : IsOptimalMinSet3 S) :
    (1, ⟨1, by omega⟩) ∈ S := by
  obtain ⟨ha0, hc0, _, _⟩ := corners_mem_of_isMin (by omega) (isMin_rectGrid hS.1).isPercolatingSet
  exact grid3_b_odd_mem_of_prev_even hS (t := 0) (by omega) ha0 hc0

/-- For `4 ≤ m`, in every extremal minimum $3$-percolating finset `S` of
`pathGraph 3 □ pathGraph m` satisfying `IsOptimalMinSet3 S`, neither `(0, 1)` nor `(2, 1)`
belongs to `S`. -/
theorem grid3_claim2_repaired {m : ℕ} (hm : 4 ≤ m) {S : Finset (Fin 3 × Fin m)}
    (hS : IsOptimalMinSet3 S) :
    (0, ⟨1, by omega⟩) ∉ S ∧ (2, ⟨1, by omega⟩) ∉ S := by
  obtain ⟨ha0, hc0, _, _⟩ := corners_mem_of_isMin (by omega) (isMin_rectGrid hS.1).isPercolatingSet
  exact grid3_a_c_odd_notMem_of_prev hS (t := 0) (by omega) ha0 hc0 (grid3_claim1 hm hS)

private lemma grid3_step_col_pair {m : ℕ} (hm : 3 ≤ m) {S : Finset (Fin 3 × Fin m)}
    (hS : IsOptimalMinSet3 S) (t : ℕ) (ht : 2 * t + 3 < m)
    (ha : (0, ⟨2 * t, by omega⟩) ∈ S) (hc : (2, ⟨2 * t, by omega⟩) ∈ S) :
    (1, ⟨2 * t + 1, by omega⟩) ∈ S ∧
      (0, ⟨2 * t + 1, by omega⟩) ∉ S ∧ (2, ⟨2 * t + 1, by omega⟩) ∉ S ∧
      (0, ⟨2 * t + 2, by omega⟩) ∈ S ∧ (2, ⟨2 * t + 2, by omega⟩) ∈ S ∧
      (1, ⟨2 * t + 2, by omega⟩) ∉ S := by
  have hb1 := grid3_b_odd_mem_of_prev_even hS ht ha hc
  obtain ⟨ha1, hc1⟩ := grid3_a_c_odd_notMem_of_prev hS ht ha hc hb1
  have hSm := isMin_rectGrid hS.1
  have ha2 : (0, ⟨2 * t + 2, by omega⟩) ∈ S := by
    rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
        (u := (0, ⟨2 * t + 1, by omega⟩)) (v := (0, ⟨2 * t + 2, by omega⟩))
        (rectGrid_adj_col 0 (Or.inl rfl)) (by simp) (by simp) hSm.isPercolatingSet with h | h
    · exact (ha1 h).elim
    · exact h
  have hc2 : (2, ⟨2 * t + 2, by omega⟩) ∈ S := by
    rcases mem_or_mem_of_adj_boundary_of_isPercolatingSet
        (u := (2, ⟨2 * t + 1, by omega⟩)) (v := (2, ⟨2 * t + 2, by omega⟩))
        (rectGrid_adj_col 2 (Or.inl rfl)) (by simp) (by simp) hSm.isPercolatingSet with h | h
    · exact (hc1 h).elim
    · exact h
  have hb2 : (1, ⟨2 * t + 2, by omega⟩) ∉ S := by
    by_cases hlast : 2 * t + 2 = m - 1
    · have hcm : (⟨2 * t + 2, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hcm]
      exact (b0_blast_notMem hm hSm.isPercolatingSet hS.2.1).2
    · have hlt : 2 * t + 3 < m := by omega
      intro hb2in
      refine not_percolate_of_card_lt hSm (Finset.card_erase_lt_of_mem hb2in) fun v hv ↦ ?_
      by_cases hveq : v = (1, ⟨2 * t + 2, by omega⟩)
      · subst hveq
        exact mem_closure_mid_adj (by omega) (by omega) (Or.inr (by dsimp))
          (Finset.mem_erase.mpr ⟨by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this,
            ha2⟩)
          (Finset.mem_erase.mpr ⟨by intro h; have := congrArg (fun x ↦ x.1.val) h; simp at this,
            hc2⟩)
          (Finset.mem_erase.mpr ⟨by intro h; have := congrArg (fun x ↦ x.2.val) h; simp at this,
            hb1⟩)
      · exact subset_percolationClosure (rectGridGraph 3 m) 3 _ (Finset.mem_erase.mpr ⟨hveq, hv⟩)
  exact ⟨hb1, ha1, hc1, ha2, hc2, hb2⟩

/-- For `6 ≤ m`, every extremal minimum $3$-percolating finset `S` of `pathGraph 3 □ pathGraph m`
satisfying `IsOptimalMinSet3 S` contains `(1, 3)`. -/
theorem grid3_claim3 {m : ℕ} (hm : 6 ≤ m) {S : Finset (Fin 3 × Fin m)} (hS : IsOptimalMinSet3 S) :
    (1, ⟨3, by omega⟩) ∈ S := by
  obtain ⟨ha0, hc0, _, _⟩ := corners_mem_of_isMin (by omega) (isMin_rectGrid hS.1).isPercolatingSet
  have hs0 := grid3_step_col_pair (by omega) hS 0 (by omega) ha0 hc0
  exact grid3_b_odd_mem_of_prev_even hS (t := 1) (by omega) hs0.2.2.2.1 hs0.2.2.2.2.1

/-- For `6 ≤ m`, in every extremal minimum $3$-percolating finset `S` of
`pathGraph 3 □ pathGraph m` satisfying `IsOptimalMinSet3 S`, neither `(0, 3)` nor `(2, 3)`
belongs to `S`. -/
theorem grid3_claim4_repaired {m : ℕ} (hm : 6 ≤ m) {S : Finset (Fin 3 × Fin m)}
    (hS : IsOptimalMinSet3 S) :
    (0, ⟨3, by omega⟩) ∉ S ∧ (2, ⟨3, by omega⟩) ∉ S := by
  obtain ⟨ha0, hc0, _, _⟩ := corners_mem_of_isMin (by omega) (isMin_rectGrid hS.1).isPercolatingSet
  have hs0 := grid3_step_col_pair (by omega) hS 0 (by omega) ha0 hc0
  exact grid3_a_c_odd_notMem_of_prev hS (t := 1) (by omega)
    hs0.2.2.2.1 hs0.2.2.2.2.1 (grid3_claim3 hm hS)

/-- Every extremal minimum $3$-percolating set `S` satisfying `IsOptimalMinSet3 S` (`3 ≤ m`)
coincides with `Papers.arxiv_2307_14033.targetSet3 m`. -/
theorem eq_targetSet3_of_isOptimalMinSet3 {m : ℕ} (hm : 3 ≤ m) {S : Finset (Fin 3 × Fin m)}
    (hS : IsOptimalMinSet3 S) : S = targetSet3 m := by
  have hSm := isMin_rectGrid hS.1
  obtain ⟨ha0, hc0, ham, hcm⟩ := corners_mem_of_isMin hm hSm.isPercolatingSet
  obtain ⟨hb0, hbm⟩ := b0_blast_notMem hm hSm.isPercolatingSet hS.2.1
  have heven : ∀ t : ℕ, (ht : 2 * t < m) →
      (0, ⟨2 * t, ht⟩) ∈ S ∧ (2, ⟨2 * t, ht⟩) ∈ S ∧ (1, ⟨2 * t, ht⟩) ∉ S := by
    intro t
    induction t with
    | zero => intro _; exact ⟨ha0, hc0, hb0⟩
    | succ t ih =>
      intro ht
      by_cases hfull : 2 * t + 3 < m
      · obtain ⟨ha, hc, _⟩ := ih (by omega)
        have hstep := grid3_step_col_pair hm hS t hfull ha hc
        simpa [Nat.mul_add] using
          ⟨hstep.2.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2⟩
      · have hlast : 2 * t + 2 = m - 1 := by omega
        have heqa : (⟨2 * (t + 1), ht⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heqa]
        exact ⟨ham, hcm, hbm⟩
  have hodd : ∀ t : ℕ, (ht : 2 * t + 1 < m) →
      if 2 * t + 2 = m then
        (0, ⟨2 * t + 1, ht⟩) ∈ S ∧ (2, ⟨2 * t + 1, ht⟩) ∈ S ∧ (1, ⟨2 * t + 1, ht⟩) ∉ S
      else
        (1, ⟨2 * t + 1, ht⟩) ∈ S ∧ (0, ⟨2 * t + 1, ht⟩) ∉ S ∧ (2, ⟨2 * t + 1, ht⟩) ∉ S := by
    intro t ht
    split_ifs with hlast
    · have heqa : (⟨2 * t + 1, ht⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heqa]
      exact ⟨ham, hcm, hbm⟩
    · by_cases hpen : 2 * t + 3 < m
      · obtain ⟨ha, hc, _⟩ := heven t (by omega)
        have hstep := grid3_step_col_pair hm hS t hpen ha hc
        exact ⟨hstep.1, hstep.2.1, hstep.2.2.1⟩
      · have hlast2 : 2 * t + 2 = m - 1 := by omega
        obtain ⟨ha_prev, hc_prev, _⟩ := heven t (by omega)
        obtain ⟨ha_next, hc_next, _⟩ := heven (t + 1) (by omega)
        have h2t2 : (⟨2 * t + 2, by omega⟩ : Fin m) = ⟨2 * (t + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hcol := hS.2.1.noThreeConsecCollinearBoundary (by decide) hm
        rw [noThreeConsecCollinearBoundary_def] at hcol
        have hrow := hcol.1
        have ha1_not : (0, ⟨2 * t + 1, ht⟩) ∉ S := fun ha1 ↦
          hrow 0 (2 * t) (by omega) (Or.inl rfl) ⟨ha_prev, ha1, h2t2 ▸ ha_next⟩
        have hc1_not : (2, ⟨2 * t + 1, ht⟩) ∉ S := fun hc1 ↦
          hrow 2 (2 * t) (by omega) (Or.inr rfl) ⟨hc_prev, hc1, h2t2 ▸ hc_next⟩
        have hb1_in : (1, ⟨2 * t + 1, ht⟩) ∈ S := by
          have hcol : 1 ≤ (S ∩ gridColFinset ⟨2 * t + 1, ht⟩).card :=
            one_le_card_inter_gridColFinset (by decide) ⟨2 * t + 1, ht⟩ hSm.isPercolatingSet
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hcol
          rw [Finset.mem_inter, mem_gridColFinset] at hu
          rcases u with ⟨ur, uc⟩
          have huc : uc = ⟨2 * t + 1, ht⟩ := hu.2
          rw [huc] at hu
          fin_cases ur
          · exact (ha1_not hu.1).elim
          · exact hu.1
          · exact (hc1_not hu.1).elim
        exact ⟨hb1_in, ha1_not, hc1_not⟩
  ext ⟨r, j⟩
  rw [mem_targetSet3_iff]
  rcases Nat.even_or_odd j.val with ⟨t, ht⟩ | ⟨t, ht⟩
  · have h2t : 2 * t < m := by omega
    obtain ⟨ha, hc, hb⟩ := heven t h2t
    have hj_eq : j = ⟨2 * t, h2t⟩ := Fin.ext (by dsimp; omega)
    rw [hj_eq]
    have hev : (2 * t) % 2 = 0 := by omega
    by_cases hlast : 2 * t + 1 = m
    · simp only [hlast, ↓reduceIte]
      fin_cases r <;> simp [ha, hc, hb]
    · simp only [hlast, hev, ↓reduceIte]
      fin_cases r <;> simp [ha, hc, hb]
  · have h2t : 2 * t + 1 < m := by omega
    have hstep := hodd t h2t
    have hj_eq : j = ⟨2 * t + 1, h2t⟩ := Fin.ext (by dsimp; omega)
    rw [hj_eq]
    by_cases hlast : 2 * t + 1 + 1 = m
    · have hlast' : 2 * t + 2 = m := by omega
      simp only [hlast', ↓reduceIte] at hstep
      simp only [hlast, ↓reduceIte]
      fin_cases r <;> simp [hstep.1, hstep.2.1, hstep.2.2]
    · have hlast' : ¬ 2 * t + 2 = m := by omega
      simp only [hlast', ↓reduceIte] at hstep
      have hodd_mod : ¬ (2 * t + 1) % 2 = 0 := by omega
      simp only [hlast, hodd_mod, ↓reduceIte]
      fin_cases r <;> simp [hstep.1, hstep.2.1, hstep.2.2]

/-- `Papers.arxiv_2307_14033.targetSet3 m` satisfies `IsOptimalMinSet3` for every `3 ≤ m`. -/
theorem isOptimalMinSet3_targetSet3 {m : ℕ} (hm : 3 ≤ m) :
    IsOptimalMinSet3 (targetSet3 m) := by
  obtain ⟨S, hS⟩ := exists_isOptimalMinSet3 hm
  have heq := eq_targetSet3_of_isOptimalMinSet3 hm hS
  subst heq
  exact hS

/-- On `pathGraph 3 □ pathGraph 4`, there exists an extremal minimum $3$-percolating finset `S`
satisfying `IsOptimalMinSet3 S` with `(0, 1) ∉ S ∧ (2, 1) ∉ S`. -/
theorem grid3_claim2_counterexample :
    ∃ S : Finset (Fin 3 × Fin 4), IsOptimalMinSet3 S ∧
      ((0, (1 : Fin 4)) ∉ S ∧ (2, (1 : Fin 4)) ∉ S) :=
  ⟨targetSet3 4, isOptimalMinSet3_targetSet3 (by decide), by decide, by decide⟩

/-- On `pathGraph 3 □ pathGraph 6`, there exists an extremal minimum $3$-percolating finset `S`
satisfying `IsOptimalMinSet3 S` with `(0, 3) ∉ S ∧ (2, 3) ∉ S`. -/
theorem grid3_claim4_counterexample :
    ∃ S : Finset (Fin 3 × Fin 6), IsOptimalMinSet3 S ∧
      ((0, (3 : Fin 6)) ∉ S ∧ (2, (3 : Fin 6)) ∉ S) :=
  ⟨targetSet3 6, isOptimalMinSet3_targetSet3 (by decide), by decide, by decide⟩

/-- For all `3 ≤ m`, the $3$-percolation number of `pathGraph 3 □ pathGraph m` equals
`3 * ((m + 1) / 2) - 1` when `m` is odd and `3 * (m / 2) + 1` when `m` is even. -/
theorem percolationNumber_three_pathBox_three {m : ℕ} (hm : 3 ≤ m) :
    percolationNumber (pathGraph 3 □ pathGraph m) 3 =
      if Odd m then 3 * ((m + 1) / 2) - 1 else 3 * (m / 2) + 1 := by
  have hopt := isOptimalMinSet3_targetSet3 hm
  have hcard : (targetSet3 m).card = percolationNumber (pathGraph 3 □ pathGraph m) 3 := by
    simpa using hopt.1.ncard_eq
  rw [← hcard, card_targetSet3 hm]

end Grid3xmInduction

end Papers.arxiv_2307_14033
