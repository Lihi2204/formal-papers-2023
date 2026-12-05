module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Élisabeth Remy, Paul Ruet, "From
   multivalued to Boolean functions: preservation of soft nested canalization",
   arXiv:2305.13766, https://arxiv.org/abs/2305.13766, DOI:
   https://doi.org/10.1016/j.tcs.2023.114277. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13766.SncCounting

import Mathlib.Tactic

/-!
# Closed-Form Inclusion-Exclusion Formula and Bounds for `upSNC` (`arXiv:2305.13766`)

Establishes the exact inclusion-exclusion closed form `upSNCClosedForm` (`upSNC_eq_ie`) and the
analytic all-rows upper bound `upSNCAllRows` (`upSNC_le_allRows`) for the Section 7 combinatorial
upper bound `upSNC` of Remy–Ruet (`arXiv:2305.13766`), avoiding the exponential `listProduct`
enumeration so that `upPropSNCByNbVars n` can be evaluated and bounded for every arity
`n ∈ {1, ..., 9}` in Table `\label{tab:prop}`.

## Main declarations

- `colWeight`: closed-form column weight `2 * m` (`t = 1`) and `2 * m * m + m` (`t = 2`) counting
  weighted sum-`t` columns supported inside `m` active rows.
- `upSNCClosedForm`, `upSNC_eq_ie`: exact inclusion-exclusion closed form for `(upSNC arities : ℤ)`
  whenever `0 < arities.length` and `∀ a ∈ arities, a = 2 ∨ a = 3`.
- `upSNCAllRows`, `upSNC_le_allRows`: closed-form upper bound dropping the no-zero-row filter,
  enabling fast analytic upper bounds for `n = 6, ..., 9`.

## Source correspondence

`main.tex` (`arXiv:2305.13766`):

- `\label{sec:stats}` / Table `\label{tab:prop}` (lines 711–758) and Sections 6–7
  (`\label{comment}`, lines 1332–1411): algebraic evaluation and upper bounds for
  `upSNC` and `upPropSNCByNbVars`.
-/

@[expose] public section

namespace Papers.arxiv_2305_13766

/-! ### Column Weights and Closed-Form Expressions -/

section ClosedFormDefs

/-- Weighted sum of `∏ i, cellCard (col i)` over all length-`r` columns with support inside a
subset of `m` active rows and column sum `t ∈ {1, 2}`: equals `2 * m` for `t = 1` and
`2 * m * m + m` (`= 3 * m + 4 * m.choose 2`) for `t = 2`. -/
def colWeight (m t : ℕ) : ℕ :=
  if t = 1 then 2 * m else if t = 2 then 2 * m * m + m else 0

/-- Definitional unfolding of `colWeight`. -/
lemma colWeight_def (m t : ℕ) :
    colWeight m t = if t = 1 then 2 * m else if t = 2 then 2 * m * m + m else 0 := rfl

@[simp, grind =] lemma colWeight_zero (m : ℕ) : colWeight m 0 = 0 := rfl
@[simp, grind =] lemma colWeight_one (m : ℕ) : colWeight m 1 = 2 * m := rfl
@[simp, grind =] lemma colWeight_two (m : ℕ) : colWeight m 2 = 2 * m * m + m := rfl

/-- Inclusion-exclusion closed form for `(upSNC arities : ℤ)` on `arities ∈ {2, 3}^n` (`n > 0`). -/
def upSNCClosedForm (arities : List ℕ) : ℤ :=
  let K := (arities.map (· - 1)).sum
  ∑ r ∈ Finset.Icc 1 K, (9 * 2 ^ (r - 1) : ℤ) *
    ∑ m ∈ Finset.Icc 1 r, (-1 : ℤ) ^ (r - m) * (r.choose m : ℤ) *
      ∏ c : Fin arities.length, (colWeight m (arities[c.1] - 1) : ℤ)

/-- Definitional unfolding of `upSNCClosedForm`. -/
lemma upSNCClosedForm_def (arities : List ℕ) :
    upSNCClosedForm arities =
      let K := (arities.map (· - 1)).sum
      ∑ r ∈ Finset.Icc 1 K, (9 * 2 ^ (r - 1) : ℤ) *
        ∑ m ∈ Finset.Icc 1 r, (-1 : ℤ) ^ (r - m) * (r.choose m : ℤ) *
          ∏ c : Fin arities.length, (colWeight m (arities[c.1] - 1) : ℤ) := rfl

/-- All-rows upper bound for `upSNC arities` obtained before removing zero rows (`m = r`). -/
def upSNCAllRows (arities : List ℕ) : ℕ :=
  let K := (arities.map (· - 1)).sum
  ∑ r ∈ Finset.Icc 1 K, 9 * 2 ^ (r - 1) *
    ∏ c : Fin arities.length, colWeight r (arities[c.1] - 1)

/-- Definitional unfolding of `upSNCAllRows`. -/
lemma upSNCAllRows_def (arities : List ℕ) :
    upSNCAllRows arities =
      let K := (arities.map (· - 1)).sum
      ∑ r ∈ Finset.Icc 1 K, 9 * 2 ^ (r - 1) *
        ∏ c : Fin arities.length, colWeight r (arities[c.1] - 1) := rfl

end ClosedFormDefs

/-! ### Inner Column Sum Evaluation -/

section ColumnSums

private abbrev ValidCol (r a : ℕ) : Type :=
  { col : Fin r → Fin a // ∑ i : Fin r, (col i).1 = a - 1 }

private lemma filter_union_neg {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    s.filter p ∪ s.filter (fun x ↦ ¬ p x) = s := by
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hx : p x <;> simp [hx]

private lemma card_univ_sdiff_fin {r : ℕ} (S : Finset (Fin r)) :
    (Finset.univ \ S).card = r - S.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private lemma add_two_le_sum_fin {r : ℕ} (f : Fin r → ℕ) {a b : Fin r} (hab : a ≠ b) :
    f a + f b ≤ ∑ x : Fin r, f x := by
  rw [← Finset.sum_pair (f := f) hab]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma sum_eq_single_one {r : ℕ} {col : Fin r → Fin 2}
    (hsum : ∑ i : Fin r, (col i).1 = 1) :
    ∃! j : Fin r, (col j).1 = 1 := by
  have hex : ∃ j : Fin r, (col j).1 = 1 := by
    by_contra hall
    push Not at hall
    have h0 : ∀ i : Fin r, (col i).1 = 0 := fun i ↦ by
      have hi := (col i).2; have hne := hall i; omega
    have : ∑ i : Fin r, (col i).1 = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
    omega
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne
  have hle := add_two_le_sum_fin (fun x ↦ (col x).1) hne
  dsimp only at hj' hle
  omega

private lemma prod_cellCard_col_two {r : ℕ} (j : Fin r) :
    (∏ i : Fin r, cellCard (if i = j then (1 : ℕ) else 0)) = 2 := by
  have hfn : (fun i : Fin r ↦ cellCard (if i = j then (1 : ℕ) else 0)) =
      fun i : Fin r ↦ if i = j then 2 else 1 := by
    ext i; split_ifs <;> rfl
  rw [hfn, Finset.prod_ite_eq' Finset.univ j (fun _ ↦ 2)]
  simp

private lemma col_sum_arity_two (r : ℕ) (S : Finset (Fin r)) :
    (∑ col : ValidCol r 2,
      if ∀ i ∈ S, (col.1 i).1 = 0 then (∏ i : Fin r, cellCard (col.1 i).1) else 0) =
    colWeight (r - S.card) 1 := by
  let mkCol : (j : Fin r) → ValidCol r 2 := fun j ↦
    ⟨fun i ↦ if i = j then ⟨1, by decide⟩ else ⟨0, by decide⟩, by
      have hfn : (fun i : Fin r ↦ (if i = j then (⟨1, by decide⟩ : Fin 2) else ⟨0, by decide⟩).1) =
          fun i : Fin r ↦ if i = j then 1 else 0 := by
        ext i; split_ifs <;> rfl
      rw [hfn, Finset.sum_ite_eq' Finset.univ j (fun _ ↦ 1)]; simp⟩
  have hbij : ∑ col : ValidCol r 2,
      (if ∀ i ∈ S, (col.1 i).1 = 0 then (∏ i : Fin r, cellCard (col.1 i).1) else 0) =
      ∑ _j ∈ Finset.univ \ S, 2 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun col _ ↦ (sum_eq_single_one col.2).choose) ?_ ?_ ?_ ?_
    · intro col hcol
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcol
      have hj := (sum_eq_single_one col.2).choose_spec.1
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, fun hm ↦ by have := hcol _ hm; omega⟩
    · intro c₁ _ c₂ _ heq
      apply Subtype.ext; funext i; apply Fin.ext
      have h1 := (sum_eq_single_one c₁.2).choose_spec
      have h2 := (sum_eq_single_one c₂.2).choose_spec
      by_cases hi : i = (sum_eq_single_one c₁.2).choose
      · rw [hi, h1.1, heq, h2.1]
      · have hi2 : i ≠ (sum_eq_single_one c₂.2).choose := heq ▸ hi
        have hc10 : (c₁.1 i).1 = 0 := by
          by_contra hnz; have := (c₁.1 i).2; exact hi (h1.2 i (by omega))
        have hc20 : (c₂.1 i).1 = 0 := by
          by_contra hnz; have := (c₂.1 i).2; exact hi2 (h2.2 i (by omega))
        rw [hc10, hc20]
    · intro j hj
      rw [Finset.mem_sdiff] at hj
      refine ⟨mkCol j, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hiS
        have hij : i ≠ j := fun h ↦ hj.2 (h ▸ hiS)
        simp [mkCol, hij]
      · symm
        refine (sum_eq_single_one (mkCol j).2).choose_spec.2 j ?_
        simp [mkCol]
    · intro col _
      let j := (sum_eq_single_one col.2).choose
      have hj1 : (col.1 j).1 = 1 := (sum_eq_single_one col.2).choose_spec.1
      have hj2 := (sum_eq_single_one col.2).choose_spec.2
      have hcol_eq : (fun i : Fin r ↦ (col.1 i).1) = fun i : Fin r ↦ if i = j then 1 else 0 := by
        ext i
        by_cases hi : i = j
        · subst hi; simp [hj1]
        · simp only [hi, ↓reduceIte]
          by_contra hnz; have := (col.1 i).2; exact hi (hj2 i (by omega))
      have hprod : (∏ i : Fin r, cellCard (col.1 i).1) =
          ∏ i : Fin r, cellCard (if i = j then 1 else 0) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [congrFun hcol_eq i]
      rw [hprod, prod_cellCard_col_two j]
  rw [hbij, Finset.sum_const, smul_eq_mul, card_univ_sdiff_fin S, colWeight_one]
  ring

private lemma card_lt_pairs {r : ℕ} (T : Finset (Fin r)) :
    (T.offDiag.filter fun p ↦ p.1 < p.2).card * 2 = T.card * T.card - T.card := by
  let L := T.offDiag.filter fun p ↦ p.1 < p.2
  let R := T.offDiag.filter fun p ↦ ¬ (p.1 < p.2)
  have hdisj : Disjoint L R :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : L ∪ R = T.offDiag := filter_union_neg T.offDiag (fun p ↦ p.1 < p.2)
  have hswap : R.card = L.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [R, L, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩,
        lt_of_le_of_ne (le_of_not_gt hp.2) hp.1.2.2.symm⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · rintro ⟨a, b⟩ hp
      simp only [L, R, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨(b, a), ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, not_lt_of_gt hp.2⟩, rfl⟩
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, hswap, Finset.offDiag_card] at htot
  change L.card * 2 = T.card * T.card - T.card
  omega

private lemma prod_cellCard_col_three_two {r : ℕ} (j : Fin r) :
    (∏ i : Fin r, cellCard (if i = j then (2 : ℕ) else 0)) = 3 := by
  have hfn : (fun i : Fin r ↦ cellCard (if i = j then (2 : ℕ) else 0)) =
      fun i : Fin r ↦ if i = j then 3 else 1 := by
    ext i; split_ifs <;> rfl
  rw [hfn, Finset.prod_ite_eq' Finset.univ j (fun _ ↦ 3)]
  simp

private lemma prod_cellCard_col_three_pair {r : ℕ} {a b : Fin r} (hab : a ≠ b) :
    (∏ i : Fin r, cellCard (if i = a ∨ i = b then (1 : ℕ) else 0)) = 4 := by
  have hfn : (fun i : Fin r ↦ cellCard (if i = a ∨ i = b then (1 : ℕ) else 0)) =
      fun i : Fin r ↦ if i ∈ ({a, b} : Finset (Fin r)) then 2 else 1 := by
    ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; split_ifs <;> rfl
  rw [hfn, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_pair hab]
  rfl

private lemma validCol_three_cases {r : ℕ} (col : ValidCol r 3) :
    (∃ j : Fin r, ∀ i : Fin r, (col.1 i).1 = if i = j then 2 else 0) ∨
    (∃ p : Fin r × Fin r, p.1 < p.2 ∧
      ∀ i : Fin r, (col.1 i).1 = if i = p.1 ∨ i = p.2 then 1 else 0) := by
  by_cases hex2 : ∃ j : Fin r, (col.1 j).1 = 2
  · obtain ⟨j, hj⟩ := hex2
    refine Or.inl ⟨j, fun i ↦ ?_⟩
    by_cases hij : i = j
    · simp [hij, hj]
    · simp only [hij, ↓reduceIte]
      by_contra hnz
      have hle := add_two_le_sum_fin (fun x ↦ (col.1 x).1) hij
      have hsum := col.2
      omega
  · push Not at hex2
    have hle1 : ∀ i : Fin r, (col.1 i).1 ≤ 1 := fun i ↦ by
      have hi := (col.1 i).2; have hne := hex2 i; omega
    let ones := Finset.univ.filter fun i : Fin r ↦ (col.1 i).1 = 1
    have hsum_ones : ∑ i : Fin r, (col.1 i).1 = ones.card := by
      have hfn : (fun i : Fin r ↦ (col.1 i).1) = fun i : Fin r ↦ if i ∈ ones then 1 else 0 := by
        ext i; simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hle1 i; split_ifs <;> omega
      rw [hfn, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, mul_one]
    have hcard2 : ones.card = 2 := by have := col.2; omega
    obtain ⟨x, y, hxy, hones⟩ := Finset.card_eq_two.mp hcard2
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · refine Or.inr ⟨(x, y), hlt, fun i ↦ ?_⟩
      have hmem : (col.1 i).1 = 1 ↔ i = x ∨ i = y := by
        have hm : i ∈ ones ↔ i = x ∨ i = y := by rw [hones]; simp
        simpa [ones] using hm
      have hle := hle1 i
      by_cases h : i = x ∨ i = y
      · simp [h, hmem.mpr h]
      · have hne1 : (col.1 i).1 ≠ 1 := fun h1 ↦ h (hmem.mp h1)
        simp only [h, ↓reduceIte]; omega
    · refine Or.inr ⟨(y, x), hgt, fun i ↦ ?_⟩
      have hmem : (col.1 i).1 = 1 ↔ i = y ∨ i = x := by
        have hm : i ∈ ones ↔ i = y ∨ i = x := by rw [hones]; simp [or_comm]
        simpa [ones] using hm
      have hle := hle1 i
      by_cases h : i = y ∨ i = x
      · simp [h, hmem.mpr h]
      · have hne1 : (col.1 i).1 ≠ 1 := fun h1 ↦ h (hmem.mp h1)
        simp only [h, ↓reduceIte]; omega

private lemma col_sum_arity_three (r : ℕ) (S : Finset (Fin r)) :
    (∑ col : ValidCol r 3,
      if ∀ i ∈ S, (col.1 i).1 = 0 then (∏ i : Fin r, cellCard (col.1 i).1) else 0) =
    colWeight (r - S.card) 2 := by
  let T := Finset.univ \ S
  let P := T.offDiag.filter fun p ↦ p.1 < p.2
  let F := (Finset.univ : Finset (ValidCol r 3)).filter fun col ↦ ∀ i ∈ S, (col.1 i).1 = 0
  let F₂ := F.filter fun col ↦ ∃ j : Fin r, (col.1 j).1 = 2
  let F₁ := F.filter fun col ↦ ¬ ∃ j : Fin r, (col.1 j).1 = 2
  have hdisj : Disjoint F₂ F₁ :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : F₂ ∪ F₁ = F := filter_union_neg F (fun col ↦ ∃ j : Fin r, (col.1 j).1 = 2)
  rw [← Finset.sum_filter]
  change (∑ col ∈ F, ∏ i : Fin r, cellCard (col.1 i).1) = _
  rw [← hunion, Finset.sum_union hdisj]
  have hsum2 : (∑ col ∈ F₂, ∏ i : Fin r, cellCard (col.1 i).1) = ∑ _j ∈ T, 3 := by
    let mk2 : (j : Fin r) → ValidCol r 3 := fun j ↦
      ⟨fun i ↦ if i = j then ⟨2, by decide⟩ else ⟨0, by decide⟩, by
        have hfn :
            (fun i : Fin r ↦ (if i = j then (⟨2, by decide⟩ : Fin 3) else ⟨0, by decide⟩).1) =
            fun i : Fin r ↦ if i = j then 2 else 0 := by ext i; split_ifs <;> rfl
        rw [hfn, Finset.sum_ite_eq' Finset.univ j (fun _ ↦ 2)]; simp⟩
    refine Finset.sum_bij (fun col hcol ↦ ((Finset.mem_filter.mp hcol).2).choose) ?_ ?_ ?_ ?_
    · intro col hcol
      have hj := ((Finset.mem_filter.mp hcol).2).choose_spec
      have hS := (Finset.mem_filter.mp (Finset.mem_filter.mp hcol).1).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ by have := hS _ hm; omega⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      apply Subtype.ext; funext i; apply Fin.ext
      have hj₁ := ((Finset.mem_filter.mp hc₁).2).choose_spec
      have hj₂ := ((Finset.mem_filter.mp hc₂).2).choose_spec
      set j₁ := ((Finset.mem_filter.mp hc₁).2).choose
      set j₂ := ((Finset.mem_filter.mp hc₂).2).choose
      by_cases hi : i = j₁
      · subst hi; rw [hj₁, heq, hj₂]
      · have hi₂ : i ≠ j₂ := heq ▸ hi
        have h10 : (c₁.1 i).1 = 0 := by
          by_contra hnz
          have hle := add_two_le_sum_fin (fun x ↦ (c₁.1 x).1) hi
          have := c₁.2; omega
        have h20 : (c₂.1 i).1 = 0 := by
          by_contra hnz
          have hle := add_two_le_sum_fin (fun x ↦ (c₂.1 x).1) hi₂
          have := c₂.2; omega
        rw [h10, h20]
    · intro j hj
      rw [Finset.mem_sdiff] at hj
      have hmem : mk2 j ∈ F₂ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hiS ↦ ?_⟩,
          ⟨j, by simp [mk2]⟩⟩
        have hij : i ≠ j := fun h ↦ hj.2 (h ▸ hiS)
        simp [mk2, hij]
      refine ⟨mk2 j, hmem, ?_⟩
      have hj' := ((Finset.mem_filter.mp hmem).2).choose_spec
      by_contra hne
      simp [mk2, hne] at hj'
    · intro col hcol
      set j := ((Finset.mem_filter.mp hcol).2).choose
      have hj : (col.1 j).1 = 2 := ((Finset.mem_filter.mp hcol).2).choose_spec
      have hfn : (fun i : Fin r ↦ (col.1 i).1) = fun i : Fin r ↦ if i = j then 2 else 0 := by
        ext i
        by_cases hi : i = j
        · subst hi; simp [hj]
        · simp only [hi, ↓reduceIte]
          by_contra hnz
          have hle := add_two_le_sum_fin (fun x ↦ (col.1 x).1) hi
          have := col.2; omega
      have hprod : (∏ i : Fin r, cellCard (col.1 i).1) =
          ∏ i : Fin r, cellCard (if i = j then 2 else 0) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [congrFun hfn i]
      rw [hprod, prod_cellCard_col_three_two j]
  have hsum1 : (∑ col ∈ F₁, ∏ i : Fin r, cellCard (col.1 i).1) = ∑ _p ∈ P, 4 := by
    let mkPair : (p : Fin r × Fin r) → p.1 ≠ p.2 → ValidCol r 3 := fun p hne ↦
      ⟨fun i ↦ if i = p.1 ∨ i = p.2 then ⟨1, by decide⟩ else ⟨0, by decide⟩, by
        have hfn : (fun i : Fin r ↦
            (if i = p.1 ∨ i = p.2 then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩).1) =
            fun i : Fin r ↦ if i ∈ ({p.1, p.2} : Finset (Fin r)) then 1 else 0 := by
          ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; split_ifs <;> rfl
        rw [hfn, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_pair hne]⟩
    have hex_pair : ∀ col ∈ F₁, ∃ p : Fin r × Fin r, p.1 < p.2 ∧
        ∀ i : Fin r, (col.1 i).1 = if i = p.1 ∨ i = p.2 then 1 else 0 := fun col hcol ↦ by
      rcases validCol_three_cases col with ⟨j, hj⟩ | hp
      · exact absurd ⟨j, by simpa using hj j⟩ (Finset.mem_filter.mp hcol).2
      · exact hp
    refine Finset.sum_bij (fun col hcol ↦ (hex_pair col hcol).choose) ?_ ?_ ?_ ?_
    · intro col hcol
      obtain ⟨hlt, hval⟩ := (hex_pair col hcol).choose_spec
      set p := (hex_pair col hcol).choose
      have hS := (Finset.mem_filter.mp (Finset.mem_filter.mp hcol).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨?_, ?_, ne_of_lt hlt⟩, hlt⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hm ↦ by have := hS p.1 hm; have := hval p.1; simp at this; omega⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hm ↦ by have := hS p.2 hm; have := hval p.2; simp at this; omega⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      apply Subtype.ext; funext i; apply Fin.ext
      have hv₁ := (hex_pair c₁ hc₁).choose_spec.2 i
      have hv₂ := (hex_pair c₂ hc₂).choose_spec.2 i
      rw [hv₁, hv₂, heq]
    · intro p hp
      simp only [P, T, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hp
      let col := mkPair p (ne_of_lt hp.2)
      have hmem : col ∈ F₁ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hiS ↦ ?_⟩,
          ?_⟩
        · have hi1 : i ≠ p.1 := fun h ↦ hp.1.1 (h ▸ hiS)
          have hi2 : i ≠ p.2 := fun h ↦ hp.1.2.1 (h ▸ hiS)
          simp [col, mkPair, hi1, hi2]
        · rintro ⟨j, hj⟩
          by_cases hjp : j = p.1 ∨ j = p.2
          · have : (col.1 j).1 = 1 := by dsimp only [col, mkPair]; rw [ite_eq_left hjp]
            omega
          · have : (col.1 j).1 = 0 := by dsimp only [col, mkPair]; rw [ite_eq_right hjp]
            omega
      refine ⟨col, hmem, ?_⟩
      obtain ⟨hlt, hval⟩ := (hex_pair col hmem).choose_spec
      set q := (hex_pair col hmem).choose
      have hp1 : q.1 = p.1 ∨ q.1 = p.2 := by
        by_contra hnot
        have h := hval q.1
        have h0 : (col.1 q.1).1 = 0 := by dsimp only [col, mkPair]; rw [ite_eq_right hnot]
        simp [h0] at h
      have hp2 : q.2 = p.1 ∨ q.2 = p.2 := by
        by_contra hnot
        have h := hval q.2
        have h0 : (col.1 q.2).1 = 0 := by dsimp only [col, mkPair]; rw [ite_eq_right hnot]
        simp [h0] at h
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · rw [h1, h2] at hlt; exact absurd hlt (lt_irrefl _)
      · exact Prod.ext h1 h2
      · rw [h1, h2] at hlt; exact absurd (lt_trans hp.2 hlt) (lt_irrefl _)
      · rw [h1, h2] at hlt; exact absurd hlt (lt_irrefl _)
    · intro col hcol
      obtain ⟨hlt, hval⟩ := (hex_pair col hcol).choose_spec
      set p := (hex_pair col hcol).choose
      have hprod : (∏ i : Fin r, cellCard (col.1 i).1) =
          ∏ i : Fin r, cellCard (if i = p.1 ∨ i = p.2 then 1 else 0) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [hval i]
      rw [hprod, prod_cellCard_col_three_pair (ne_of_lt hlt)]
  rw [hsum2, hsum1, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hT : T.card = r - S.card := card_univ_sdiff_fin S
  have hP : P.card * 2 = T.card * T.card - T.card := card_lt_pairs T
  have hle_sq : T.card ≤ T.card * T.card := Nat.le_mul_self T.card
  rw [colWeight_two, ← hT, Nat.mul_assoc]
  omega

private lemma col_sum_eq_colWeight (r : ℕ) {a : ℕ} (ha : a = 2 ∨ a = 3) (S : Finset (Fin r)) :
    (∑ col : ValidCol r a,
      if ∀ i ∈ S, (col.1 i).1 = 0 then (∏ i : Fin r, cellCard (col.1 i).1) else 0) =
    colWeight (r - S.card) (a - 1) := by
  rcases ha with rfl | rfl
  · exact col_sum_arity_two r S
  · exact col_sum_arity_three r S

end ColumnSums

/-! ### Row-Count Inclusion-Exclusion Theorem (`upSNC_eq_ie`) and All-Rows Bound -/

section InclusionExclusion

private def matFromCols {r : ℕ} (arities : List ℕ)
    (g : (c : Fin arities.length) → ValidCol r arities[c.1]) : List (List ℕ) :=
  List.ofFn fun i : Fin r ↦ List.ofFn fun c : Fin arities.length ↦ ((g c).1 i).1

private lemma length_matFromCols {r : ℕ} (arities : List ℕ)
    (g : (c : Fin arities.length) → ValidCol r arities[c.1]) :
    (matFromCols arities g).length = r := by
  simp [matFromCols]

private lemma matFromCols_getElem {r : ℕ} (arities : List ℕ)
    (g : (c : Fin arities.length) → ValidCol r arities[c.1])
    (i : Fin r) (c : Fin arities.length) :
    ((matFromCols arities g)[i.1]'(by simp [matFromCols]))[c.1]?.getD 0 = ((g c).1 i).1 := by
  simp only [matFromCols, List.getElem_ofFn]
  rw [List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]

private lemma row_sum_col_eq {r : ℕ} (arities : List ℕ)
    (g : (c : Fin arities.length) → ValidCol r arities[c.1]) (c : Fin arities.length) :
    ((matFromCols arities g).map fun row ↦ row[c.1]?.getD 0).sum =
      arities[c.1] - 1 := by
  simp only [matFromCols, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  have hfn :
      (fun i : Fin r ↦ (List.ofFn fun c' : Fin arities.length ↦ ((g c').1 i).1)[c.1]?.getD 0) =
      fun i : Fin r ↦ ((g c).1 i).1 := by
    ext i
    rw [List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]
  rw [hfn]
  exact (g c).2

private lemma prod_cellCard_row_getD :
    ∀ {n : ℕ} (row : List ℕ), row.length = n → (∀ e ∈ row, e ≤ 2) →
      (∏ c : Fin n, cellCard (row[c.1]?.getD 0)) = 2 ^ row.count 1 * 3 ^ row.count 2
  | 0, [], _, _ => by simp
  | _ + 1, [], hlen, _ => by simp at hlen
  | 0, _ :: _, hlen, _ => by simp at hlen
  | m + 1, e :: es, hlen, hle => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    let fnC : Fin (m + 1) → ℕ := fun c ↦ cellCard ((e :: es)[c.1]?.getD 0)
    change (∏ c : Fin (m + 1), fnC c) = _
    rw [Fin.prod_univ_succ]
    simp only [fnC, Fin.val_zero, Fin.val_succ]
    have he0 : (e :: es)[0]?.getD 0 = e := rfl
    have hes : ∀ c : Fin m, (e :: es)[c.1 + 1]?.getD 0 = es[c.1]?.getD 0 := fun _ ↦ rfl
    rw [he0, Finset.prod_congr rfl fun c _ ↦ by rw [hes c],
      prod_cellCard_row_getD es hlen (fun x hx ↦ hle x (by simp [hx]))]
    have he2 : e ≤ 2 := hle e (by simp)
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
    · simp
    · simp [pow_add]; ring
    · simp [pow_add]; ring

private lemma prod_cellCard_mat_getD {n : ℕ} :
    ∀ (M : List (List ℕ)), (∀ row ∈ M, row.length = n ∧ ∀ e ∈ row, e ≤ 2) →
      (∏ i : Fin M.length, ∏ c : Fin n, cellCard (M[i.1][c.1]?.getD 0)) =
        2 ^ rowCount 1 M * 3 ^ rowCount 2 M
  | [], _ => by simp
  | row :: rs, hrows => by
    have hr := hrows row (by simp)
    have ih := prod_cellCard_mat_getD rs (fun r' hr' ↦ hrows r' (by simp [hr']))
    let fn : Fin (rs.length + 1) → ℕ :=
      fun idx ↦ ∏ c : Fin n, cellCard ((row :: rs)[idx.1][c.1]?.getD 0)
    change (∏ idx : Fin (rs.length + 1), fn idx) = _
    rw [Fin.prod_univ_succ]
    simp only [fn, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [ih, prod_cellCard_row_getD row hr.1 hr.2, rowCount_cons, rowCount_cons, pow_add, pow_add]
    ring

private lemma weight_matFromCols {r : ℕ} (arities : List ℕ)
    (har : ∀ a ∈ arities, a = 2 ∨ a = 3)
    (g : (c : Fin arities.length) → ValidCol r arities[c.1]) :
    2 ^ rowCount 1 (matFromCols arities g) *
      3 ^ rowCount 2 (matFromCols arities g) =
    ∏ c : Fin arities.length, ∏ i : Fin r, cellCard ((g c).1 i).1 := by
  have hrows : ∀ row ∈ matFromCols arities g,
      row.length = arities.length ∧ ∀ e ∈ row, e ≤ 2 := by
    intro row hrow
    simp only [matFromCols, List.mem_ofFn] at hrow
    rcases hrow with ⟨i, rfl⟩
    refine ⟨by simp, fun e he ↦ ?_⟩
    simp only [List.mem_ofFn] at he
    rcases he with ⟨c, rfl⟩
    have ha := har arities[c.1] (List.getElem_mem c.2)
    have hlt := ((g c).1 i).2
    omega
  rw [← prod_cellCard_mat_getD (matFromCols arities g) hrows]
  have hlen : (matFromCols arities g).length = r := length_matFromCols arities g
  have h1 : (∏ i : Fin (matFromCols arities g).length,
      ∏ c : Fin arities.length, cellCard ((matFromCols arities g)[i.1][c.1]?.getD 0)) =
      ∏ i : Fin r, ∏ c : Fin arities.length, cellCard ((g c).1 i).1 := by
    refine Finset.prod_bij (fun i _ ↦ ⟨i.1, by have hi := i.2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, by have hj := j.2; omega⟩, Finset.mem_univ _, rfl⟩)
      fun i _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
    exact congrArg cellCard (matFromCols_getElem arities g ⟨i.1, by have hi := i.2; omega⟩ c)
  rw [h1, Finset.prod_comm]

private lemma exists_pos_of_ne_replicate_zero_col {n : ℕ} {row : List ℕ} (hlen : row.length = n)
    (hne : row ≠ List.replicate n 0) : ∃ c : Fin n, 0 < row[c.1]?.getD 0 := by
  by_contra hall
  push Not at hall
  apply hne
  refine List.ext_getElem (by simp [hlen]) fun i h1 _ ↦ ?_
  have hi : i < n := hlen ▸ h1
  have hle := hall ⟨i, hi⟩
  rw [List.getElem?_eq_getElem h1, Option.getD_some] at hle
  simp only [List.getElem_replicate]
  omega

private lemma row_sum_eq_sum_getD {n : ℕ} (row : List ℕ) (rl : row.length = n) :
    row.sum = ∑ c : Fin n, row[c.1]?.getD 0 := by
  subst rl
  conv_lhs => rw [← List.ofFn_getElem (xs := row)]
  rw [List.sum_ofFn]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [List.getElem?_eq_getElem idx.2, Option.getD_some]

private lemma list_length_le_sum_map_sum :
    ∀ M : List (List ℕ), (∀ row ∈ M, 1 ≤ row.sum) → M.length ≤ (M.map List.sum).sum
  | [], _ => by simp
  | r :: rs, h1 => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hr := h1 r (by simp)
    have ih := list_length_le_sum_map_sum rs (fun row hw ↦ h1 row (by simp [hw]))
    omega

private lemma upSNCSet_length_mem_Icc (arities : List ℕ) (hne : 0 < arities.length)
    (har : ∀ a ∈ arities, a = 2 ∨ a = 3) (hK : 1 ≤ (arities.map (· - 1)).sum) :
    ∀ M ∈ upSNCSet arities, M.length ∈ Finset.Icc 1 (arities.map (· - 1)).sum := by
  intro M hM
  obtain ⟨hrows, hcols⟩ := (mem_upSNCSet_iff arities hK M).mp hM
  rw [Finset.mem_Icc]
  have hpos : 1 ≤ M.length := by
    by_contra h0
    have hnil : M = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hc0 := hcols ⟨0, hne⟩
    have ha0 := har (arities[0]'hne) (List.getElem_mem hne)
    simp [hnil] at hc0; omega
  have h1 : ∀ row ∈ M, 1 ≤ row.sum := fun row hrow ↦ by
    obtain ⟨rl, rnz⟩ := hrows row hrow
    obtain ⟨c, hc⟩ := exists_pos_of_ne_replicate_zero_col rl rnz
    rw [row_sum_eq_sum_getD row rl]
    exact le_trans hc (Finset.single_le_sum (f := fun c' : Fin arities.length ↦ row[c'.1]?.getD 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c))
  have hsum_ge := list_length_le_sum_map_sum M h1
  have hsum_eq : (M.map List.sum).sum = (arities.map (· - 1)).sum := by
    have hrow_eq : M.map List.sum =
        M.map fun row ↦ ∑ c : Fin arities.length, row[c.1]?.getD 0 :=
      List.map_congr_left fun row hrow ↦ row_sum_eq_sum_getD row (hrows row hrow).1
    rw [hrow_eq]
    have hswap : ∀ N : List (List ℕ),
        (N.map fun row ↦ ∑ c : Fin arities.length, row[c.1]?.getD 0).sum =
          ∑ c : Fin arities.length, (N.map fun row ↦ row[c.1]?.getD 0).sum := fun N ↦ by
      induction N with
      | nil => simp
      | cons r rs ih => simp [ih, Finset.sum_add_distrib]
    rw [hswap M]
    conv_rhs => rw [← List.ofFn_getElem (xs := arities)]
    simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn]
    exact Finset.sum_congr rfl fun c _ ↦ hcols c
  exact ⟨hpos, by omega⟩

private lemma fiber_sum_eq_col_sum {r : ℕ} (arities : List ℕ)
    (hK : 1 ≤ (arities.map (· - 1)).sum)
    (har : ∀ a ∈ arities, a = 2 ∨ a = 3) :
    (∑ x ∈ (upSNCSet arities).filter (fun M ↦ M.length = r),
      2 ^ rowCount 1 x * 3 ^ rowCount 2 x) =
    ∑ g ∈ (Finset.univ : Finset ((c : Fin arities.length) → ValidCol r arities[c.1])).filter
        (fun g ↦ ∀ i : Fin r, ∃ c : Fin arities.length, ((g c).1 i).1 ≠ 0),
      ∏ c : Fin arities.length, ∏ i : Fin r, cellCard ((g c).1 i).1 := by
  symm
  refine Finset.sum_bij (fun g _ ↦ matFromCols arities g) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    refine ⟨(mem_upSNCSet_iff arities hK _).mpr ⟨fun row hrow ↦ ?_, fun c ↦ ?_⟩,
      length_matFromCols _ _⟩
    · simp only [matFromCols, List.mem_ofFn] at hrow
      rcases hrow with ⟨i, rfl⟩
      refine ⟨by simp, fun hzero ↦ ?_⟩
      obtain ⟨c, hc⟩ := hg i
      have hlhs := congrArg (fun l : List ℕ ↦ l[c.1]?.getD 0) hzero
      rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
        Option.getD_some, Option.getD_some, List.getElem_ofFn, List.getElem_replicate] at hlhs
      exact hc hlhs
    · exact row_sum_col_eq arities g c
  · intro g₁ _ g₂ _ heq
    funext c; apply Subtype.ext; funext i; apply Fin.ext
    have h1 := matFromCols_getElem arities g₁ i c
    have h2 := matFromCols_getElem arities g₂ i c
    have helem : ((matFromCols arities g₁)[i.1]'(by simp [matFromCols]))[c.1]?.getD 0 =
        ((matFromCols arities g₂)[i.1]'(by simp [matFromCols]))[c.1]?.getD 0 := by
      simp only [heq]
    exact h1.symm.trans (helem.trans h2)
  · intro M hM
    simp only [Finset.mem_filter] at hM
    obtain ⟨hM_mem, hM_len⟩ := hM
    obtain ⟨hrows, hcols⟩ := (mem_upSNCSet_iff arities hK M).mp hM_mem
    have hentry_lt : ∀ (i : Fin r) (c : Fin arities.length),
        (M[i.1]'(hM_len ▸ i.2))[c.1]?.getD 0 < arities[c.1] := fun i c ↦ by
      have hc := hcols c
      have hmem : (M[i.1]'(hM_len ▸ i.2))[c.1]?.getD 0 ∈ M.map fun row ↦ row[c.1]?.getD 0 :=
        List.mem_map.mpr ⟨M[i.1]'(hM_len ▸ i.2), List.getElem_mem _, rfl⟩
      have hle := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hmem
      have ha := har arities[c.1] (List.getElem_mem c.2)
      omega
    let g : (c : Fin arities.length) → ValidCol r arities[c.1] := fun c ↦
      ⟨fun i ↦ ⟨(M[i.1]'(hM_len ▸ i.2))[c.1]?.getD 0, hentry_lt i c⟩, by
        have hcol := hcols c
        conv_lhs at hcol => rw [← List.ofFn_getElem (xs := M)]
        simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn] at hcol
        rw [← hcol]
        exact (Fin.sum_congr' (fun idx ↦ M[idx.1][c.1]?.getD 0) hM_len.symm)⟩
    refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩, ?_⟩
    · have hrspec := hrows (M[i.1]'(hM_len ▸ i.2)) (List.getElem_mem _)
      obtain ⟨c, hc⟩ := exists_pos_of_ne_replicate_zero_col hrspec.1 hrspec.2
      exact ⟨c, by dsimp [g]; omega⟩
    · refine List.ext_getElem (by simp [matFromCols, hM_len]) fun i hi1 hi2 ↦ ?_
      have hrow_len : M[i].length = arities.length := (hrows M[i] (List.getElem_mem hi2)).1
      simp only [matFromCols, List.getElem_ofFn]
      refine List.ext_getElem (by simp [hrow_len]) fun c hc1 hc2 ↦ ?_
      simp only [List.getElem_ofFn, g]
      rw [List.getElem?_eq_getElem hc2, Option.getD_some]
  · intro g _
    exact (weight_matFromCols arities har g).symm

private lemma no_zero_row_indicator {n r : ℕ}
    (g : (c : Fin n) → Fin r → ℕ) :
    (∏ i : Fin r, (1 - if ∀ c : Fin n, g c i = 0 then (1 : ℤ) else 0)) =
      if ∀ i : Fin r, ∃ c : Fin n, g c i ≠ 0 then 1 else 0 := by
  by_cases hall : ∀ i : Fin r, ∃ c : Fin n, g c i ≠ 0
  · rw [ite_eq_left hall]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    obtain ⟨c, hc⟩ := hall i
    have hnot : ¬ ∀ c' : Fin n, g c' i = 0 := fun h ↦ hc (h c)
    rw [ite_eq_right hnot, sub_zero]
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [ite_eq_left hi₀, sub_self]

/-- Exact inclusion-exclusion closed form for `(upSNC arities : ℤ)` for any nonempty arity list
`arities` with entries in `{2, 3}`. -/
theorem upSNC_eq_ie (arities : List ℕ) (hne : 0 < arities.length)
    (har : ∀ a ∈ arities, a = 2 ∨ a = 3) :
    (upSNC arities : ℤ) = upSNCClosedForm arities := by
  have hK : 1 ≤ (arities.map (· - 1)).sum := by
    have ha0 := har (arities[0]'hne) (List.getElem_mem hne)
    have hmem : arities[0] - 1 ∈ arities.map (· - 1) :=
      List.mem_map.mpr ⟨arities[0], List.getElem_mem hne, rfl⟩
    have h1 : 1 ≤ arities[0] - 1 := by omega
    exact h1.trans (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hmem)
  have hmaps := upSNCSet_length_mem_Icc arities hne har hK
  rw [upSNC_def, Nat.cast_sum,
    ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun x ↦ ((2 ^ rowCount 1 x * 3 ^ rowCount 2 x * (9 * 2 ^ (x.length - 1)) : ℕ) : ℤ)),
    upSNCClosedForm_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpull : (∑ x ∈ (upSNCSet arities).filter (fun M ↦ M.length = r),
      ((2 ^ rowCount 1 x * 3 ^ rowCount 2 x * (9 * 2 ^ (x.length - 1)) : ℕ) : ℤ)) =
      (9 * 2 ^ (r - 1) : ℤ) *
        ((∑ x ∈ (upSNCSet arities).filter (fun M ↦ M.length = r),
          2 ^ rowCount 1 x * 3 ^ rowCount 2 x : ℕ) : ℤ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hlen : x.length = r := (Finset.mem_filter.mp hx).2
    rw [hlen]; push_cast; ring
  rw [hpull, fiber_sum_eq_col_sum arities hK har]
  congr 1
  have hind_sum :
      ((∑ g ∈ (Finset.univ : Finset ((c : Fin arities.length) → ValidCol r arities[c.1])).filter
          (fun g ↦ ∀ i : Fin r, ∃ c : Fin arities.length, ((g c).1 i).1 ≠ 0),
        ∏ c : Fin arities.length, ∏ i : Fin r, cellCard ((g c).1 i).1 : ℕ) : ℤ) =
      ∑ g : (c : Fin arities.length) → ValidCol r arities[c.1],
        (∏ i : Fin r, (1 - if ∀ c : Fin arities.length, ((g c).1 i).1 = 0 then (1 : ℤ) else 0)) *
          ∏ c : Fin arities.length, ∏ i : Fin r, (cellCard ((g c).1 i).1 : ℤ) := by
    rw [Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [no_zero_row_indicator (fun c i ↦ ((g c).1 i).1)]
    split_ifs
    · rw [one_mul]; push_cast; rfl
    · rw [zero_mul]
  rw [hind_sum]
  have hexpand : ∀ g : (c : Fin arities.length) → ValidCol r arities[c.1],
      (∏ i : Fin r, (1 - if ∀ c : Fin arities.length, ((g c).1 i).1 = 0 then (1 : ℤ) else 0)) *
        (∏ c : Fin arities.length, ∏ i : Fin r, (cellCard ((g c).1 i).1 : ℤ)) =
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
        (-1 : ℤ) ^ S.card *
          ∏ c : Fin arities.length,
            (if ∀ i ∈ S, ((g c).1 i).1 = 0 then
              (∏ i : Fin r, (cellCard ((g c).1 i).1 : ℤ)) else 0) := fun g ↦ by
    rw [Finset.prod_sub (fun _ ↦ (1 : ℤ))
      (fun i ↦ if ∀ c : Fin arities.length, ((g c).1 i).1 = 0 then (1 : ℤ) else 0) Finset.univ,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have h1 : (∏ _i ∈ Finset.univ \ S, (1 : ℤ)) = 1 := Finset.prod_const_one
    have h2 : (∏ i ∈ S, (if ∀ c : Fin arities.length, ((g c).1 i).1 = 0 then (1 : ℤ) else 0)) =
        if ∀ c : Fin arities.length, ∀ i ∈ S, ((g c).1 i).1 = 0 then 1 else 0 := by
      by_cases hall : ∀ c : Fin arities.length, ∀ i ∈ S, ((g c).1 i).1 = 0
      · rw [ite_eq_left hall]
        exact Finset.prod_eq_one fun i hi ↦ ite_eq_left fun c ↦ hall c i hi
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨c, i, hiS, hnz⟩ := hall
        exact Finset.prod_eq_zero hiS (ite_eq_right fun hall' ↦ hnz (hall' c))
    have h3 : (∏ c : Fin arities.length,
        (if ∀ i ∈ S, ((g c).1 i).1 = 0 then
          (∏ i : Fin r, (cellCard ((g c).1 i).1 : ℤ)) else 0)) =
        (if ∀ c : Fin arities.length, ∀ i ∈ S, ((g c).1 i).1 = 0 then 1 else 0) *
          ∏ c : Fin arities.length, ∏ i : Fin r, (cellCard ((g c).1 i).1 : ℤ) := by
      by_cases hall : ∀ c : Fin arities.length, ∀ i ∈ S, ((g c).1 i).1 = 0
      · rw [ite_eq_left hall, one_mul]
        exact Finset.prod_congr rfl fun c _ ↦ ite_eq_left (hall c)
      · rw [ite_eq_right hall, zero_mul]
        push Not at hall
        obtain ⟨c, i, hiS, hnz⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ c)
          (ite_eq_right fun hc ↦ hnz (hc i hiS))
    rw [h1, mul_one, h2, h3]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hfact : ∀ S ∈ (Finset.univ : Finset (Fin r)).powerset,
      (∑ g : (c : Fin arities.length) → ValidCol r arities[c.1],
        (-1 : ℤ) ^ S.card *
          ∏ c : Fin arities.length,
            (if ∀ i ∈ S, ((g c).1 i).1 = 0 then
              (∏ i : Fin r, (cellCard ((g c).1 i).1 : ℤ)) else 0)) =
      (-1 : ℤ) ^ S.card *
        ∏ c : Fin arities.length, (colWeight (r - S.card) (arities[c.1] - 1) : ℤ) := by
    intro S _
    rw [← Finset.mul_sum]
    congr 1
    rw [← Fintype.prod_sum (fun (c : Fin arities.length) (col : ValidCol r arities[c.1]) ↦
      if ∀ i ∈ S, (col.1 i).1 = 0 then (∏ i : Fin r, (cellCard (col.1 i).1 : ℤ)) else 0)]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    have hc_eq := col_sum_eq_colWeight r (har arities[c.1] (List.getElem_mem c.2)) S
    have hcast : (∑ col : ValidCol r arities[c.1],
        (if ∀ i ∈ S, (col.1 i).1 = 0 then
          (∏ i : Fin r, (cellCard (col.1 i).1 : ℤ)) else 0)) =
        ((∑ col : ValidCol r arities[c.1],
          if ∀ i ∈ S, (col.1 i).1 = 0 then
            (∏ i : Fin r, cellCard (col.1 i).1) else 0 : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      split_ifs <;> simp
    rw [hcast, hc_eq]
  rw [Finset.sum_congr rfl hfact,
    Finset.sum_powerset_apply_card
      (fun k ↦ (-1 : ℤ) ^ k *
        ∏ c : Fin arities.length, (colWeight (r - k) (arities[c.1] - 1) : ℤ)),
    Finset.card_univ, Fintype.card_fin]
  have hdrop_last :
      (∑ k ∈ Finset.range (r + 1),
        r.choose k • ((-1 : ℤ) ^ k *
          ∏ c : Fin arities.length, (colWeight (r - k) (arities[c.1] - 1) : ℤ))) =
      ∑ k ∈ Finset.range r,
        (r.choose k : ℤ) * (-1 : ℤ) ^ k *
          ∏ c : Fin arities.length, (colWeight (r - k) (arities[c.1] - 1) : ℤ) := by
    rw [Finset.sum_range_succ]
    have h0 : colWeight 0 (arities[0] - 1) = 0 := by
      rcases har (arities[0]'hne) (List.getElem_mem hne) with ha | ha <;> simp [ha, colWeight]
    have hprod0 : (∏ c : Fin arities.length, (colWeight (r - r) (arities[c.1] - 1) : ℤ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hne⟩) ?_
      simp [h0]
    rw [hprod0, mul_zero, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [nsmul_eq_mul]; ring
  rw [hdrop_last]
  refine Finset.sum_bij (fun k _ ↦ r - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact ⟨r - m, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have hsub : r - (r - k) = k := by omega
    have hch : r.choose (r - k) = r.choose k := Nat.choose_symm (by omega)
    rw [hsub, hch]
    ring

/-- Closed-form all-rows upper bound `upSNC arities ≤ upSNCAllRows arities` for any nonempty arity
list `arities` with entries in `{2, 3}`, obtained by dropping the no-zero-row condition. -/
theorem upSNC_le_allRows (arities : List ℕ) (hne : 0 < arities.length)
    (har : ∀ a ∈ arities, a = 2 ∨ a = 3) :
    upSNC arities ≤ upSNCAllRows arities := by
  have hK : 1 ≤ (arities.map (· - 1)).sum := by
    have ha0 := har (arities[0]'hne) (List.getElem_mem hne)
    have hmem : arities[0] - 1 ∈ arities.map (· - 1) :=
      List.mem_map.mpr ⟨arities[0], List.getElem_mem hne, rfl⟩
    have h1 : 1 ≤ arities[0] - 1 := by omega
    exact h1.trans (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hmem)
  have hmaps := upSNCSet_length_mem_Icc arities hne har hK
  rw [upSNC_def, ← Finset.sum_fiberwise_of_maps_to hmaps, upSNCAllRows_def]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hpull : (∑ x ∈ (upSNCSet arities).filter (fun M ↦ M.length = r),
      2 ^ rowCount 1 x * 3 ^ rowCount 2 x * (9 * 2 ^ (x.length - 1))) =
      9 * 2 ^ (r - 1) *
        ∑ x ∈ (upSNCSet arities).filter (fun M ↦ M.length = r),
          2 ^ rowCount 1 x * 3 ^ rowCount 2 x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]
    ring
  rw [hpull, fiber_sum_eq_col_sum arities hK har]
  refine Nat.mul_le_mul_left _ ?_
  have hsub :
      (∑ g ∈ (Finset.univ : Finset ((c : Fin arities.length) → ValidCol r arities[c.1])).filter
          (fun g ↦ ∀ i : Fin r, ∃ c : Fin arities.length, ((g c).1 i).1 ≠ 0),
        ∏ c : Fin arities.length, ∏ i : Fin r, cellCard ((g c).1 i).1) ≤
      ∑ g : (c : Fin arities.length) → ValidCol r arities[c.1],
        ∏ c : Fin arities.length, ∏ i : Fin r, cellCard ((g c).1 i).1 :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hprod_eq :
      (∑ g : (c : Fin arities.length) → ValidCol r arities[c.1],
        ∏ c : Fin arities.length, ∏ i : Fin r, cellCard ((g c).1 i).1) =
      ∏ c : Fin arities.length, colWeight r (arities[c.1] - 1) := by
    rw [← Fintype.prod_sum (fun (c : Fin arities.length) (col : ValidCol r arities[c.1]) ↦
      ∏ i : Fin r, cellCard (col.1 i).1)]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    simpa using col_sum_eq_colWeight r (har arities[c.1] (List.getElem_mem c.2)) ∅
  exact hprod_eq ▸ hsub

end InclusionExclusion

end Papers.arxiv_2305_13766
