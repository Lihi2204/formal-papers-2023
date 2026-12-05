module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge,
   "Reconstruction of Sequences Distorted by Two Insertions", arXiv:2302.09798v2,
   https://arxiv.org/abs/2302.09798v2, DOI: https://doi.org/10.1109/tit.2023.3260872. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09798.Confusability

/-!
# Two-Insertion Ball Trichotomy, Code Equivalences, and Redundancy Summary

This module formalizes the end of Section 3 (`\label{sec_first}`) of Ye, Liu, Zhang, and Ge
(`arXiv:2302.09798`): the exact trichotomy `\label{lem_max2}` relating `|I₁(x) ∩ I₁(y)|` and
`|I₂(x) ∩ I₂(y)|`, the single- and two-insertion code equivalences `\label{cor_n5}` and inclusion
hierarchy (`\label{fig_inclusionrelationship}`), and the optimal redundancy summary
`\label{prop_summary1}`, all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2302.09798».lem_max2`: Trichotomy relating `|I₁(x) ∩ I₁(y)|` and
  `|I₂(x) ∩ I₂(y)|` for distinct binary words of length `n ≥ 4`.
* `Papers.«arxiv-2302.09798».isInsertionReconstructionCode_one_two_of_two`,
  `isInsertionReconstructionCode_two_of_one_two`, `isInsertionReconstructionCode_one_one_of_two`,
  `isInsertionReconstructionCode_two_of_one_one`, `cor_n5_one`, `cor_n5_two`, `cor_n5`,
  `maxInsertionReconstructionCard_two_le_one_two`,
  `maxInsertionReconstructionCard_two_le_one_one`,
  `maxInsertionReconstructionCard_two_eq_one_two`,
  `maxInsertionReconstructionCard_two_eq_one_one`, `optimalInsertionRedundancy_one_two_le_two`,
  `optimalInsertionRedundancy_one_one_le_two`, `optimalInsertionRedundancy_two_eq_one_two`,
  `optimalInsertionRedundancy_two_eq_one_one`: Reconstruction code equivalences, inclusion
  hierarchy, extremal cardinality comparisons, and optimal redundancy comparisons.
* `Papers.«arxiv-2302.09798».readCoverage_univ_two`, `prop_summary1_gt_2np4`,
  `prop_summary1_n5_to_2np4`, `prop_summary1_np4_np5`, `prop_summary1_7_to_np3`,
  `prop_summary1_1_to_6`, `prop_summary1`: Full-space read coverage and all five regimes of
  `Set.optimalInsertionRedundancy (ZMod 2) n 2 N`.

## Source correspondence

* `RC_2insertion.tex`: L487 (`\label{lem_max2}`),
  L529 (`\label{cor_n5}`), L537 (`\label{fig_inclusionrelationship}`),
  L557–574 (`\label{prop_summary1}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_09798

/-! ### 1. Exact trichotomy for two-insertion ball intersections (`n ≥ 4`) -/

private lemma card_insertionBall_one_zmod2 (x : List (ZMod 2)) :
    (List.insertionBall x 1).card = x.length + 2 := by
  rw [card_insertionBall_eq_formula, ballCardFormula_def,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp
  omega

private lemma insertionBall_one_subset_inter_two {x y z : List (ZMod 2)}
    (hz : z ∈ List.insertionBall x 1 ∩ List.insertionBall y 1) :
    List.insertionBall z 1 ⊆ List.insertionBall x 2 ∩ List.insertionBall y 2 := by
  intro w hw
  rw [Finset.mem_inter, List.mem_insertionBall_iff, List.mem_insertionBall_iff] at hz ⊢
  rw [List.mem_insertionBall_iff] at hw
  exact ⟨⟨by omega, hz.1.2.trans hw.2⟩, ⟨by omega, hz.2.2.trans hw.2⟩⟩

/-- For `4 ≤ n` and distinct binary words `x ≠ y` of length `n`, the size of `I₂(x) ∩ I₂(y)`
is stratified by `|I₁(x) ∩ I₁(y)| ∈ {0, 1, 2}`: `|I₁(x) ∩ I₁(y)| = 2` iff
`|I₂(x) ∩ I₂(y)| = 2 * n + 4`; `|I₁(x) ∩ I₁(y)| = 1` iff `n + 3 ≤ |I₂(x) ∩ I₂(y)| ≤ n + 5`;
and `|I₁(x) ∩ I₁(y)| = 0` iff `|I₂(x) ∩ I₂(y)| ≤ 6`. -/
theorem lem_max2 {n : ℕ} (hn : 4 ≤ n) {x y : List (ZMod 2)} (hx : x.length = n)
    (hy : y.length = n) (hne : x ≠ y) :
    ((List.insertionBall x 1 ∩ List.insertionBall y 1).card = 2 ↔
        (List.insertionBall x 2 ∩ List.insertionBall y 2).card = 2 * n + 4) ∧
      ((List.insertionBall x 1 ∩ List.insertionBall y 1).card = 1 ↔
        n + 3 ≤ (List.insertionBall x 2 ∩ List.insertionBall y 2).card ∧
          (List.insertionBall x 2 ∩ List.insertionBall y 2).card ≤ n + 5) ∧
      ((List.insertionBall x 1 ∩ List.insertionBall y 1).card = 0 ↔
        (List.insertionBall x 2 ∩ List.insertionBall y 2).card ≤ 6) := by
  have hc1_le : (List.insertionBall x 1 ∩ List.insertionBall y 1).card ≤ 2 :=
    List.card_inter_insertionBall_one_le_two (hx.trans hy.symm) hne
  have h2_imp :
      (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 2 →
        (List.insertionBall x 2 ∩ List.insertionBall y 2).card = 2 * n + 4 := by
    intro hc1
    have hupper : (List.insertionBall x 2 ∩ List.insertionBall y 2).card ≤ 2 * n + 4 := by
      calc
        (List.insertionBall x 2 ∩ List.insertionBall y 2).card
            ≤ List.insertionBallInterMax (ZMod 2) n 2 :=
              List.card_inter_insertionBall_le_insertionBallInterMax hx hy hne 2
        _ = 2 * n + 4 := insertionBallInterMax_two_eq (by omega)
    obtain ⟨z₁, z₂, hne_z, hpair⟩ := Finset.card_eq_two.mp hc1
    have hz₁ : z₁ ∈ List.insertionBall x 1 ∩ List.insertionBall y 1 :=
      hpair ▸ Finset.mem_insert_self z₁ {z₂}
    have hz₂ : z₂ ∈ List.insertionBall x 1 ∩ List.insertionBall y 1 :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂)
    have hz₁_len : z₁.length = n + 1 := by
      have h := (List.mem_insertionBall_iff.mp (Finset.mem_inter.mp hz₁).1).1
      omega
    have hz₂_len : z₂.length = n + 1 := by
      have h := (List.mem_insertionBall_iff.mp (Finset.mem_inter.mp hz₂).1).1
      omega
    have hsub :
        List.insertionBall z₁ 1 ∪ List.insertionBall z₂ 1 ⊆
          List.insertionBall x 2 ∩ List.insertionBall y 2 :=
      Finset.union_subset (insertionBall_one_subset_inter_two hz₁)
        (insertionBall_one_subset_inter_two hz₂)
    have hinter_le : (List.insertionBall z₁ 1 ∩ List.insertionBall z₂ 1).card ≤ 2 :=
      List.card_inter_insertionBall_one_le_two (hz₁_len.trans hz₂_len.symm) hne_z
    have hcard_un :=
      Finset.card_union_add_card_inter (List.insertionBall z₁ 1) (List.insertionBall z₂ 1)
    have hcz₁ : (List.insertionBall z₁ 1).card = n + 3 := by
      rw [card_insertionBall_one_zmod2, hz₁_len]
    have hcz₂ : (List.insertionBall z₂ 1).card = n + 3 := by
      rw [card_insertionBall_one_zmod2, hz₂_len]
    have hle_un := Finset.card_le_card hsub
    omega
  have h1_imp :
      (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 1 →
        n + 3 ≤ (List.insertionBall x 2 ∩ List.insertionBall y 2).card ∧
          (List.insertionBall x 2 ∩ List.insertionBall y 2).card ≤ n + 5 :=
    fun hc1 ↦ lem_basecase2 (by omega) hx hy hc1
  have h0_imp :
      (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 0 →
        (List.insertionBall x 2 ∩ List.insertionBall y 2).card ≤ 6 := by
    intro hc1
    have hdist : 2 ≤ List.levenshteinWordDist x y := by
      by_contra hlt
      obtain ⟨z, hz⟩ :=
        (List.inter_insertionBall_nonempty_iff (hx.trans hy.symm) 1).mpr (by omega)
      have hpos : 0 < (List.insertionBall x 1 ∩ List.insertionBall y 1).card :=
        Finset.card_pos.mpr ⟨z, hz⟩
      omega
    calc
      (List.insertionBall x 2 ∩ List.insertionBall y 2).card
          ≤ List.insertionBallInterDistMax (ZMod 2) n 2 2 :=
            List.card_inter_insertionBall_le_insertionBallInterDistMax hx hy hdist 2
      _ = 6 := insertionBallInterDistMax_two_two_eq (by omega)
  have hcases :
      (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 0 ∨
        (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 1 ∨
        (List.insertionBall x 1 ∩ List.insertionBall y 1).card = 2 := by
    omega
  refine ⟨⟨h2_imp, fun h2 ↦ ?_⟩, ⟨h1_imp, fun h1 ↦ ?_⟩, ⟨h0_imp, fun h0 ↦ ?_⟩⟩
  · rcases hcases with hc | hc | hc
    · have := h0_imp hc; omega
    · have := h1_imp hc; omega
    · exact hc
  · rcases hcases with hc | hc | hc
    · have := h0_imp hc; omega
    · exact hc
    · have := h2_imp hc; omega
  · rcases hcases with hc | hc | hc
    · exact hc
    · have := h1_imp hc; omega
    · have := h2_imp hc; omega

/-! ### 2. Code equivalences, inclusion hierarchy, and extremal comparisons -/

/-- For `4 ≤ n` and `N ≤ 2 * n + 4`, every binary `(n, N; B^{I(2)})`-insertion reconstruction
code is also an `(n, 2; B^{I(1)})`-insertion reconstruction code. -/
theorem isInsertionReconstructionCode_one_two_of_two {n N : ℕ} (hn : 4 ≤ n)
    (hN : N ≤ 2 * n + 4) {C : Set (Fin n → ZMod 2)}
    (hC : Set.IsInsertionReconstructionCode C 2 N) :
    Set.IsInsertionReconstructionCode C 1 2 := by
  rw [Set.isInsertionReconstructionCode_iff_forall] at hC ⊢
  refine ⟨by decide, fun x hx y hy hne ↦ ?_⟩
  have h2 := hC.2 x hx y hy hne
  have hx_len : (List.ofFn x).length = n := List.length_ofFn
  have hy_len : (List.ofFn y).length = n := List.length_ofFn
  have hlne : List.ofFn x ≠ List.ofFn y := fun h ↦ hne (List.ofFn_inj.mp h)
  have hle : (List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1).card ≤ 2 :=
    List.card_inter_insertionBall_one_le_two (hx_len.trans hy_len.symm) hlne
  by_contra! hge
  have hcard1 : (List.insertionBall (List.ofFn x) 1 ∩
      List.insertionBall (List.ofFn y) 1).card = 2 := by
    omega
  have hcard2 := (lem_max2 hn hx_len hy_len hlne).1.mp hcard1
  omega

/-- For `4 ≤ n` and `n + 5 < N`, every binary `(n, 2; B^{I(1)})`-insertion reconstruction code
is also an `(n, N; B^{I(2)})`-insertion reconstruction code. -/
theorem isInsertionReconstructionCode_two_of_one_two {n N : ℕ} (hn : 4 ≤ n)
    (hN : n + 5 < N) {C : Set (Fin n → ZMod 2)}
    (hC : Set.IsInsertionReconstructionCode C 1 2) :
    Set.IsInsertionReconstructionCode C 2 N := by
  rw [Set.isInsertionReconstructionCode_iff_forall] at hC ⊢
  refine ⟨by omega, fun x hx y hy hne ↦ ?_⟩
  have h1 := hC.2 x hx y hy hne
  have hx_len : (List.ofFn x).length = n := List.length_ofFn
  have hy_len : (List.ofFn y).length = n := List.length_ofFn
  have hlne : List.ofFn x ≠ List.ofFn y := fun h ↦ hne (List.ofFn_inj.mp h)
  by_cases hc0 :
      (List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1).card = 0
  · have hle6 := (lem_max2 hn hx_len hy_len hlne).2.2.mp hc0
    omega
  · have hc1 :
        (List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1).card = 1 := by
      omega
    have hbd := (lem_max2 hn hx_len hy_len hlne).2.1.mp hc1
    omega

/-- For `4 ≤ n` and `N ≤ n + 3`, every binary `(n, N; B^{I(2)})`-insertion reconstruction code
is also an `(n, 1; B^{I(1)})`-insertion reconstruction code. -/
theorem isInsertionReconstructionCode_one_one_of_two {n N : ℕ} (hn : 4 ≤ n)
    (hN : N ≤ n + 3) {C : Set (Fin n → ZMod 2)}
    (hC : Set.IsInsertionReconstructionCode C 2 N) :
    Set.IsInsertionReconstructionCode C 1 1 := by
  rw [Set.isInsertionReconstructionCode_iff_forall] at hC ⊢
  refine ⟨by decide, fun x hx y hy hne ↦ ?_⟩
  have h2 := hC.2 x hx y hy hne
  have hx_len : (List.ofFn x).length = n := List.length_ofFn
  have hy_len : (List.ofFn y).length = n := List.length_ofFn
  have hlne : List.ofFn x ≠ List.ofFn y := fun h ↦ hne (List.ofFn_inj.mp h)
  have hle : (List.insertionBall (List.ofFn x) 1 ∩ List.insertionBall (List.ofFn y) 1).card ≤ 2 :=
    List.card_inter_insertionBall_one_le_two (hx_len.trans hy_len.symm) hlne
  rcases (show (List.insertionBall (List.ofFn x) 1 ∩
        List.insertionBall (List.ofFn y) 1).card = 0 ∨
      (List.insertionBall (List.ofFn x) 1 ∩
        List.insertionBall (List.ofFn y) 1).card = 1 ∨
      (List.insertionBall (List.ofFn x) 1 ∩
        List.insertionBall (List.ofFn y) 1).card = 2 by omega) with hc0 | hc1 | hc2
  · omega
  · have := (lem_max2 hn hx_len hy_len hlne).2.1.mp hc1
    omega
  · have := (lem_max2 hn hx_len hy_len hlne).1.mp hc2
    omega

/-- For `4 ≤ n` and `6 < N`, every binary `(n, 1; B^{I(1)})`-insertion reconstruction code
is also an `(n, N; B^{I(2)})`-insertion reconstruction code. -/
theorem isInsertionReconstructionCode_two_of_one_one {n N : ℕ} (hn : 4 ≤ n)
    (hN : 6 < N) {C : Set (Fin n → ZMod 2)}
    (hC : Set.IsInsertionReconstructionCode C 1 1) :
    Set.IsInsertionReconstructionCode C 2 N := by
  rw [Set.isInsertionReconstructionCode_iff_forall] at hC ⊢
  refine ⟨by omega, fun x hx y hy hne ↦ ?_⟩
  have h1 := hC.2 x hx y hy hne
  have hx_len : (List.ofFn x).length = n := List.length_ofFn
  have hy_len : (List.ofFn y).length = n := List.length_ofFn
  have hlne : List.ofFn x ≠ List.ofFn y := fun h ↦ hne (List.ofFn_inj.mp h)
  have hle6 := (lem_max2 hn hx_len hy_len hlne).2.2.mp (by omega)
  omega

/-- For `4 ≤ n` and `n + 5 < N ≤ 2 * n + 4`, a binary code `C ⊆ (Fin n → ZMod 2)` is a
`(2, N)`-insertion reconstruction code iff it is a `(1, 2)`-insertion reconstruction code. -/
theorem cor_n5_one {n N : ℕ} (hn : 4 ≤ n) (hN1 : n + 5 < N) (hN2 : N ≤ 2 * n + 4)
    (C : Set (Fin n → ZMod 2)) :
    Set.IsInsertionReconstructionCode C 2 N ↔ Set.IsInsertionReconstructionCode C 1 2 :=
  ⟨isInsertionReconstructionCode_one_two_of_two hn hN2,
   isInsertionReconstructionCode_two_of_one_two hn hN1⟩

/-- For `4 ≤ n` and `6 < N ≤ n + 3`, a binary code `C ⊆ (Fin n → ZMod 2)` is a
`(2, N)`-insertion reconstruction code iff it is a `(1, 1)`-insertion reconstruction code. -/
theorem cor_n5_two {n N : ℕ} (hn : 4 ≤ n) (hN1 : 6 < N) (hN2 : N ≤ n + 3)
    (C : Set (Fin n → ZMod 2)) :
    Set.IsInsertionReconstructionCode C 2 N ↔ Set.IsInsertionReconstructionCode C 1 1 :=
  ⟨isInsertionReconstructionCode_one_one_of_two hn hN2,
   isInsertionReconstructionCode_two_of_one_one hn hN1⟩

/-- Combined two-regime equivalence for binary `(2, N)`-insertion reconstruction codes of length
`n ≥ 4`: equivalence with `(1, 2)`-codes on `n + 5 < N ≤ 2 * n + 4` and with `(1, 1)`-codes on
`6 < N ≤ n + 3`. -/
theorem cor_n5 {n N : ℕ} (hn : 4 ≤ n) (C : Set (Fin n → ZMod 2)) :
    ((n + 5 < N ∧ N ≤ 2 * n + 4) →
      (Set.IsInsertionReconstructionCode C 2 N ↔ Set.IsInsertionReconstructionCode C 1 2)) ∧
    ((6 < N ∧ N ≤ n + 3) →
      (Set.IsInsertionReconstructionCode C 2 N ↔ Set.IsInsertionReconstructionCode C 1 1)) :=
  ⟨fun ⟨h1, h2⟩ ↦ cor_n5_one hn h1 h2 C, fun ⟨h1, h2⟩ ↦ cor_n5_two hn h1 h2 C⟩

private lemma maxCard_and_redundancy_le_of_imp {n t₁ N₁ t₂ N₂ : ℕ} (hN₂ : 1 ≤ N₂)
    (himp : ∀ C : Finset (Fin n → ZMod 2),
      Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) t₁ N₁ →
        Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) t₂ N₂) :
    Set.maxInsertionReconstructionCard (ZMod 2) n t₁ N₁ ≤
        Set.maxInsertionReconstructionCard (ZMod 2) n t₂ N₂ ∧
      Set.optimalInsertionRedundancy (ZMod 2) n t₂ N₂ ≤
        Set.optimalInsertionRedundancy (ZMod 2) n t₁ N₁ := by
  have hmax :
      Set.maxInsertionReconstructionCard (ZMod 2) n t₁ N₁ ≤
        Set.maxInsertionReconstructionCard (ZMod 2) n t₂ N₂ := by
    rcases Nat.eq_zero_or_pos N₁ with rfl | hN₁
    · have hemp :
          {k : ℕ | ∃ C : Finset (Fin n → ZMod 2),
            Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) t₁ 0 ∧
              C.card = k} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.isInsertionReconstructionCode_iff_forall,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, ⟨h1, _⟩, _⟩
        omega
      rw [Set.maxInsertionReconstructionCard_def, hemp, csSup_empty]
      exact Nat.zero_le _
    · obtain ⟨C, hC, hcard⟩ :=
        Set.exists_finset_card_eq_maxInsertionReconstructionCard (ZMod 2) (n := n) (t := t₁) hN₁
      exact hcard ▸ Set.card_le_maxInsertionReconstructionCard (himp C hC)
  refine ⟨hmax, ?_⟩
  rw [Set.optimalInsertionRedundancy_def, Set.optimalInsertionRedundancy_def, ZMod.card]
  rcases Nat.eq_zero_or_pos (Set.maxInsertionReconstructionCard (ZMod 2) n t₁ N₁) with h0 | hpos
  · have h2_pos : 1 ≤ Set.maxInsertionReconstructionCard (ZMod 2) n t₂ N₂ :=
      Set.one_le_maxInsertionReconstructionCard (ZMod 2) n t₂ hN₂
    have hlog_nonneg :
        0 ≤ Real.logb 2 (Set.maxInsertionReconstructionCard (ZMod 2) n t₂ N₂ : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast h2_pos)
    simp only [h0, Nat.cast_zero, Real.logb_zero, sub_zero, Nat.cast_ofNat]
    linarith
  · have hlog :
        Real.logb 2 (Set.maxInsertionReconstructionCard (ZMod 2) n t₁ N₁ : ℝ) ≤
          Real.logb 2 (Set.maxInsertionReconstructionCard (ZMod 2) n t₂ N₂ : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) (by exact_mod_cast hmax)
    simp only [Nat.cast_ofNat]
    linarith

/-- For `4 ≤ n` and `N ≤ 2 * n + 4`, the maximum size of a binary `(2, N)`-insertion
reconstruction code is at most that of a `(1, 2)`-insertion reconstruction code. -/
theorem maxInsertionReconstructionCard_two_le_one_two {n N : ℕ} (hn : 4 ≤ n)
    (hN : N ≤ 2 * n + 4) :
    Set.maxInsertionReconstructionCard (ZMod 2) n 2 N ≤
      Set.maxInsertionReconstructionCard (ZMod 2) n 1 2 :=
  (maxCard_and_redundancy_le_of_imp (by decide) fun _ hC ↦
    isInsertionReconstructionCode_one_two_of_two hn hN hC).1

/-- For `4 ≤ n` and `N ≤ n + 3`, the maximum size of a binary `(2, N)`-insertion
reconstruction code is at most that of a `(1, 1)`-insertion reconstruction code. -/
theorem maxInsertionReconstructionCard_two_le_one_one {n N : ℕ} (hn : 4 ≤ n)
    (hN : N ≤ n + 3) :
    Set.maxInsertionReconstructionCard (ZMod 2) n 2 N ≤
      Set.maxInsertionReconstructionCard (ZMod 2) n 1 1 :=
  (maxCard_and_redundancy_le_of_imp (by decide) fun _ hC ↦
    isInsertionReconstructionCode_one_one_of_two hn hN hC).1

/-- For `4 ≤ n` and `N ≤ 2 * n + 4`, the optimal binary `(1, 2)`-insertion redundancy bounds
the `(2, N)`-insertion redundancy from below. -/
theorem optimalInsertionRedundancy_one_two_le_two {n N : ℕ} (hn : 4 ≤ n)
    (hN : N ≤ 2 * n + 4) :
    Set.optimalInsertionRedundancy (ZMod 2) n 1 2 ≤
      Set.optimalInsertionRedundancy (ZMod 2) n 2 N :=
  (maxCard_and_redundancy_le_of_imp (by decide) fun _ hC ↦
    isInsertionReconstructionCode_one_two_of_two hn hN hC).2

/-- For `4 ≤ n` and `N ≤ n + 3`, the optimal binary `(1, 1)`-insertion redundancy bounds
the `(2, N)`-insertion redundancy from below. -/
theorem optimalInsertionRedundancy_one_one_le_two {n N : ℕ} (hn : 4 ≤ n)
    (hN : N ≤ n + 3) :
    Set.optimalInsertionRedundancy (ZMod 2) n 1 1 ≤
      Set.optimalInsertionRedundancy (ZMod 2) n 2 N :=
  (maxCard_and_redundancy_le_of_imp (by decide) fun _ hC ↦
    isInsertionReconstructionCode_one_one_of_two hn hN hC).2

/-- For `4 ≤ n` and `n + 5 < N ≤ 2 * n + 4`, the maximum binary `(2, N)`-insertion
reconstruction code size equals the `(1, 2)`-insertion maximum code size. -/
theorem maxInsertionReconstructionCard_two_eq_one_two {n N : ℕ} (hn : 4 ≤ n)
    (hN1 : n + 5 < N) (hN2 : N ≤ 2 * n + 4) :
    Set.maxInsertionReconstructionCard (ZMod 2) n 2 N =
      Set.maxInsertionReconstructionCard (ZMod 2) n 1 2 :=
  le_antisymm (maxInsertionReconstructionCard_two_le_one_two hn hN2)
    (maxCard_and_redundancy_le_of_imp (by omega) fun _ hC ↦
      isInsertionReconstructionCode_two_of_one_two hn hN1 hC).1

/-- For `4 ≤ n` and `6 < N ≤ n + 3`, the maximum binary `(2, N)`-insertion reconstruction code
size equals the `(1, 1)`-insertion maximum code size. -/
theorem maxInsertionReconstructionCard_two_eq_one_one {n N : ℕ} (hn : 4 ≤ n)
    (hN1 : 6 < N) (hN2 : N ≤ n + 3) :
    Set.maxInsertionReconstructionCard (ZMod 2) n 2 N =
      Set.maxInsertionReconstructionCard (ZMod 2) n 1 1 :=
  le_antisymm (maxInsertionReconstructionCard_two_le_one_one hn hN2)
    (maxCard_and_redundancy_le_of_imp (by omega) fun _ hC ↦
      isInsertionReconstructionCode_two_of_one_one hn hN1 hC).1

/-- For `4 ≤ n` and `n + 5 < N ≤ 2 * n + 4`, the optimal binary `(2, N)`-insertion
reconstruction redundancy equals the `(1, 2)`-insertion optimal redundancy. -/
theorem optimalInsertionRedundancy_two_eq_one_two {n N : ℕ} (hn : 4 ≤ n)
    (hN1 : n + 5 < N) (hN2 : N ≤ 2 * n + 4) :
    Set.optimalInsertionRedundancy (ZMod 2) n 2 N =
      Set.optimalInsertionRedundancy (ZMod 2) n 1 2 := by
  rw [Set.optimalInsertionRedundancy_def, Set.optimalInsertionRedundancy_def,
    maxInsertionReconstructionCard_two_eq_one_two hn hN1 hN2]

/-- For `4 ≤ n` and `6 < N ≤ n + 3`, the optimal binary `(2, N)`-insertion reconstruction
redundancy equals the `(1, 1)`-insertion optimal redundancy. -/
theorem optimalInsertionRedundancy_two_eq_one_one {n N : ℕ} (hn : 4 ≤ n)
    (hN1 : 6 < N) (hN2 : N ≤ n + 3) :
    Set.optimalInsertionRedundancy (ZMod 2) n 2 N =
      Set.optimalInsertionRedundancy (ZMod 2) n 1 1 := by
  rw [Set.optimalInsertionRedundancy_def, Set.optimalInsertionRedundancy_def,
    maxInsertionReconstructionCard_two_eq_one_one hn hN1 hN2]

/-! ### 3. Full-space read coverage and optimal redundancy summary -/

/-- For `1 ≤ n`, the two-insertion read coverage of the full binary space `Fin n → ZMod 2` is
`2 * n + 4`. -/
theorem readCoverage_univ_two {n : ℕ} (hn : 1 ≤ n) :
    Set.readCoverage (Set.univ : Set (Fin n → ZMod 2)) 2 = 2 * n + 4 := by
  rw [Set.readCoverage_univ, insertionBallInterMax_two_eq hn]

/-- For `2 * n + 5 ≤ N`, the optimal binary two-insertion reconstruction redundancy vanishes. -/
theorem prop_summary1_gt_2np4 (n : ℕ) {N : ℕ} (hN : 2 * n + 5 ≤ N) :
    Set.optimalInsertionRedundancy (ZMod 2) n 2 N = 0 := by
  refine Set.optimalInsertionRedundancy_eq_zero_of_lt (by simp) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : List.insertionBallInterMax (ZMod 2) 0 2 = 0 := by
      rw [List.insertionBallInterMax_def]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun p hp ↦ ?_)
      obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
      rw [List.mem_wordsOfLength, List.length_eq_zero_iff] at hp1 hp2
      exact absurd (hp1.trans hp2.symm) hne
    omega
  · rw [insertionBallInterMax_two_eq hn]
    omega

/-- For `4 ≤ n` and `n + 5 < N ≤ 2 * n + 4`, the optimal binary two-insertion redundancy equals
`optimalInsertionRedundancy (ZMod 2) n 1 2`, satisfying the `log₂ log₂ n + Θ(1)` bounds. -/
theorem prop_summary1_n5_to_2np4 {n N : ℕ} (hn : 4 ≤ n) (hN1 : n + 5 < N)
    (hN2 : N ≤ 2 * n + 4) :
    Set.optimalInsertionRedundancy (ZMod 2) n 2 N =
        Set.optimalInsertionRedundancy (ZMod 2) n 1 2 ∧
      Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
        Real.logb 2 (Real.logb 2 (max n 2) + 5) + 2 ∧
      (16 ≤ n →
        Real.logb 2 ((max 1 (Nat.log 2 n / 4) : ℕ) : ℝ) - 1 ≤
          Set.optimalInsertionRedundancy (ZMod 2) n 2 N) := by
  have heq := optimalInsertionRedundancy_two_eq_one_two hn hN1 hN2
  refine ⟨heq, heq ▸ thm_1inser_n2_upper n, fun h16 ↦ heq ▸ thm_1inser_n2_lower h16⟩

/-- For `4 ≤ n` and `N = n + 4` or `N = n + 5`, the optimal binary two-insertion redundancy is
at least `optimalInsertionRedundancy (ZMod 2) n 1 2`, hence at least `log₂(⌊log₂ n / 4⌋) - 1`
for `16 ≤ n`. -/
theorem prop_summary1_np4_np5 {n N : ℕ} (hn : 4 ≤ n) (hN : N = n + 4 ∨ N = n + 5) :
    Set.optimalInsertionRedundancy (ZMod 2) n 1 2 ≤
        Set.optimalInsertionRedundancy (ZMod 2) n 2 N ∧
      (16 ≤ n →
        Real.logb 2 ((max 1 (Nat.log 2 n / 4) : ℕ) : ℝ) - 1 ≤
          Set.optimalInsertionRedundancy (ZMod 2) n 2 N) := by
  have hle : Set.optimalInsertionRedundancy (ZMod 2) n 1 2 ≤
      Set.optimalInsertionRedundancy (ZMod 2) n 2 N :=
    optimalInsertionRedundancy_one_two_le_two hn (by omega)
  exact ⟨hle, fun h16 ↦ (thm_1inser_n2_lower h16).trans hle⟩

/-- For `4 ≤ n` and `6 < N ≤ n + 3`, the optimal binary two-insertion redundancy equals
`optimalInsertionRedundancy (ZMod 2) n 1 1`, satisfying `log₂ n - log₂ 6 ≤ ρ ≤ log₂(n + 1)`. -/
theorem prop_summary1_7_to_np3 {n N : ℕ} (hn : 4 ≤ n) (hN1 : 6 < N) (hN2 : N ≤ n + 3) :
    Set.optimalInsertionRedundancy (ZMod 2) n 2 N =
        Set.optimalInsertionRedundancy (ZMod 2) n 1 1 ∧
      Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤
        Set.optimalInsertionRedundancy (ZMod 2) n 2 N ∧
      Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤ Real.logb 2 ((n : ℝ) + 1) := by
  have heq := optimalInsertionRedundancy_two_eq_one_one hn hN1 hN2
  obtain ⟨hlo, hhi⟩ := thm_1inser_n1 (by omega : 1 ≤ n)
  exact ⟨heq, heq ▸ hlo, heq ▸ hhi⟩

/-- For `4 ≤ n` and `1 ≤ N ≤ 6`, the optimal binary two-insertion redundancy satisfies the
`Θ(log₂ n)` bounds `log₂ n - log₂ 6 ≤ ρ(n, 2, N) ≤ 7 * log₂ n + log₂ 12`. -/
theorem prop_summary1_1_to_6 {n N : ℕ} (hn : 4 ≤ n) (hN1 : 1 ≤ N) (hN2 : N ≤ 6) :
    Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤
        Set.optimalInsertionRedundancy (ZMod 2) n 2 N ∧
      Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
        7 * Real.logb 2 (n : ℝ) + Real.logb 2 12 := by
  have hlo :
      Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤
        Set.optimalInsertionRedundancy (ZMod 2) n 2 N :=
    (thm_1inser_n1 (by omega : 1 ≤ n)).1.trans
      (optimalInsertionRedundancy_one_one_le_two hn (by omega))
  refine ⟨hlo, ?_⟩
  obtain ⟨_, _, _, _, _, C, _, hdel, hcard⟩ :=
    InformationTheory.exists_simaRavivBruckCode_card_ge n (by omega)
  have hC1 : Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 1 :=
    (Set.isInsertionReconstructionCode_one_iff_isDeletionCode _ 2).mpr hdel
  have hCN : Set.IsInsertionReconstructionCode (C : Set (Fin n → ZMod 2)) 2 N :=
    isInsertionReconstructionCode_mono hN1 hC1
  have hred := Set.optimalInsertionRedundancy_le_of_code hCN
  rw [ZMod.card, Nat.cast_ofNat] at hred
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hquot_pos : (0 : ℝ) < (2 : ℝ) ^ n / (12 * (n : ℝ) ^ 7) := by positivity
  have hlog :
      Real.logb 2 ((2 : ℝ) ^ n / (12 * (n : ℝ) ^ 7)) ≤ Real.logb 2 (C.card : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hquot_pos hcard
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul (by norm_num) (pow_ne_zero 7 hn_pos.ne'), Real.logb_pow] at hlog
  push_cast at hlog
  linarith

/-- Summary of all five regimes for the optimal binary two-insertion reconstruction redundancy
`Set.optimalInsertionRedundancy (ZMod 2) n 2 N`, together with full-space read coverage
`readCoverage (Set.univ : Set (Fin n → ZMod 2)) 2 = 2 * n + 4`. -/
theorem prop_summary1 (n N : ℕ) :
    (1 ≤ n → Set.readCoverage (Set.univ : Set (Fin n → ZMod 2)) 2 = 2 * n + 4) ∧
    (2 * n + 5 ≤ N → Set.optimalInsertionRedundancy (ZMod 2) n 2 N = 0) ∧
    (4 ≤ n → n + 5 < N → N ≤ 2 * n + 4 →
      Set.optimalInsertionRedundancy (ZMod 2) n 2 N =
          Set.optimalInsertionRedundancy (ZMod 2) n 1 2 ∧
        Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
          Real.logb 2 (Real.logb 2 (max n 2) + 5) + 2 ∧
        (16 ≤ n →
          Real.logb 2 ((max 1 (Nat.log 2 n / 4) : ℕ) : ℝ) - 1 ≤
            Set.optimalInsertionRedundancy (ZMod 2) n 2 N)) ∧
    (4 ≤ n → (N = n + 4 ∨ N = n + 5) →
      Set.optimalInsertionRedundancy (ZMod 2) n 1 2 ≤
          Set.optimalInsertionRedundancy (ZMod 2) n 2 N ∧
        (16 ≤ n →
          Real.logb 2 ((max 1 (Nat.log 2 n / 4) : ℕ) : ℝ) - 1 ≤
            Set.optimalInsertionRedundancy (ZMod 2) n 2 N)) ∧
    (4 ≤ n → 6 < N → N ≤ n + 3 →
      Set.optimalInsertionRedundancy (ZMod 2) n 2 N =
          Set.optimalInsertionRedundancy (ZMod 2) n 1 1 ∧
        Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤
          Set.optimalInsertionRedundancy (ZMod 2) n 2 N ∧
        Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤ Real.logb 2 ((n : ℝ) + 1)) ∧
    (4 ≤ n → 1 ≤ N → N ≤ 6 →
      Real.logb 2 (n : ℝ) - Real.logb 2 6 ≤
          Set.optimalInsertionRedundancy (ZMod 2) n 2 N ∧
        Set.optimalInsertionRedundancy (ZMod 2) n 2 N ≤
          7 * Real.logb 2 (n : ℝ) + Real.logb 2 12) :=
  ⟨fun hn ↦ readCoverage_univ_two hn,
   fun hN ↦ prop_summary1_gt_2np4 n hN,
   fun hn hN1 hN2 ↦ prop_summary1_n5_to_2np4 hn hN1 hN2,
   fun hn hN ↦ prop_summary1_np4_np5 hn hN,
   fun hn hN1 hN2 ↦ prop_summary1_7_to_np3 hn hN1 hN2,
   fun hn hN1 hN2 ↦ prop_summary1_1_to_6 hn hN1 hN2⟩

end Papers.arxiv_2302_09798
