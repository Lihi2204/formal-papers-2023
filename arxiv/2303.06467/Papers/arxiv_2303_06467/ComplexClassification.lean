module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Mandal, Bibhas Adhikari, "A
   characterization of orthogonal permutative matrices of order 4", arXiv:2303.06467v1,
   https://arxiv.org/abs/2303.06467v1, DOI: https://doi.org/10.1016/j.laa.2022.08.032. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06467.SymbolicReduction

/-!
# Classification of Orthogonal Permutative Matrices of Order 4

Complete algebraic characterization of `4 × 4` orthogonal permutative matrices (OPMs) over any
characteristic-zero field `K` (simultaneously covering `ℂ`, `ℝ`, and `ℚ`), together with explicit
`ℂ` specializations, polynomial determinant formulas on `𝒳_j, 𝒴_j, 𝒵_j`, four-permutation
linear-combination characterizations, `Matrix.permSpan` membership, and continuous Grover-matrix
deformation intersections for Mandal and Adhikari, *A characterization of orthogonal permutative
matrices of order 4* (`arXiv:2303.06467`, Section 2), all proved under standard Lean axioms.

## Main declarations

- Distinct-entry column-injectivity reduction and complete `↔` classification over
  `[Field K] [CharZero K]` and `ℂ`:
  `col_injective_of_row_zero_injective`, `sum_disjoint_of_row_zero_injective`,
  `exists_sum_disjoint_perm_of_isOrthogonalPermutative`,
  `symbolicPermutativeFour_mem_orthogonalGroup_iff`,
  `isOrthogonalPermutative_symbolicPermutativeFour_iff`,
  `isOrthogonalPermutative_fin_four_iff`,
  `isOrthogonalPermutative_symbolicPermutativeFour_complex_iff`,
  `isOrthogonalPermutative_complex_iff`.
- Determinants of `𝒳_j, 𝒴_j, 𝒵_j` over `[CommRing R]` and `ℂ`:
  `det_matPatternX`, `det_opmMatMPlus`, `det_opmMatMMinus`, `det_opmMatNPlus`, `det_opmMatNMinus`,
  `det_eq_one_of_mem_opmFourX₁`–`det_eq_neg_one_of_mem_opmFourZ₄`,
  `det_eq_one_of_mem_opmFourSub_zero_or_one`,
  `det_eq_neg_one_of_mem_opmFourSub_two_or_three`,
  `det_eq_one_of_mem_opmFourSub_complex_zero_or_one`,
  `det_eq_neg_one_of_mem_opmFourSub_complex_two_or_three`.
- Four-permutation linear-combination characterizations and `Matrix.permSpan` membership:
  `exists_permLinearComb_of_mem_opmFourX`, `exists_permLinearComb_of_mem_opmFourY`,
  `exists_permLinearComb_of_mem_opmFourZ`, `mem_opmFourX_iff_exists_permLinearComb`,
  `mem_opmFourY_iff_exists_permLinearComb`, `mem_opmFourZ_iff_exists_permLinearComb`,
  `exists_sum_four_permMatrix_of_isOrthogonalPermutative_fin_four`,
  `mem_permSpan_of_isOrthogonalPermutative_fin_four`,
  `exists_sum_four_permMatrix_of_isOrthogonalPermutative_complex`,
  `mem_permSpan_of_isOrthogonalPermutative_complex`.
- Order-4 Grover diffusion matrix formula and `𝒳_1, 𝒴_1, 𝒵_1` deformation intersections:
  `groverMatrix_four_eq`, `groverMatrix_four_mem_opmFourSub_translates`,
  `groverMatrix_four_mem_opmFour_inter`, `groverMatrix_four_complex_mem_opmFourSub_translates`,
  `groverMatrix_four_real_mem_opmFourSub_translates`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (lines 223–385):
- `\label{thm1}`, `\label{permutative:A}`: `symbolicPermutativeFour_mem_orthogonalGroup_iff`,
  `isOrthogonalPermutative_symbolicPermutativeFour_iff`, `isOrthogonalPermutative_fin_four_iff`,
  `isOrthogonalPermutative_symbolicPermutativeFour_complex_iff`,
  `isOrthogonalPermutative_complex_iff`.
- Unlabelled Corollary following `\label{thm1}` (lines 337–342): `det_opmMatMPlus`–
  `det_opmMatNMinus`, `det_eq_one_of_mem_opmFourX₁`–`det_eq_neg_one_of_mem_opmFourZ₄`,
  `det_eq_one_of_mem_opmFourSub_zero_or_one`, `det_eq_neg_one_of_mem_opmFourSub_two_or_three`,
  `det_eq_one_of_mem_opmFourSub_complex_zero_or_one`,
  `det_eq_neg_one_of_mem_opmFourSub_complex_two_or_three`.
- `\label{remark1}`, `\label{PO}`: `exists_permLinearComb_of_mem_opmFourX`–
  `mem_opmFourZ_iff_exists_permLinearComb`,
  `exists_sum_four_permMatrix_of_isOrthogonalPermutative_fin_four`,
  `mem_permSpan_of_isOrthogonalPermutative_fin_four`,
  `exists_sum_four_permMatrix_of_isOrthogonalPermutative_complex`,
  `mem_permSpan_of_isOrthogonalPermutative_complex`.
- `\label{def:gm}`, `\label{eqn:groverxyz}`: `groverMatrix_four_eq`,
  `groverMatrix_four_mem_opmFourSub_translates`, `groverMatrix_four_mem_opmFour_inter`,
  `groverMatrix_four_complex_mem_opmFourSub_translates`,
  `groverMatrix_four_real_mem_opmFourSub_translates`.
-/

public section

namespace Papers.arxiv_2303_06467

open Matrix

/-! ### 1. Distinct-entry reduction and complete classification over `[Field K] [CharZero K]` -/

section ClassificationFieldCharZero

private lemma isPermutative_symbolicPermutativeFour {R : Type*} [Semiring R]
    (x : Fin 4 → R) {P Q S : Matrix (Fin 4) (Fin 4) R}
    (hP : P ∈ permMatrices (Fin 4) R) (hQ : Q ∈ permMatrices (Fin 4) R)
    (hS : S ∈ permMatrices (Fin 4) R) : (symbolicPermutativeFour x P Q S).IsPermutative :=
  isPermutative_iff_exists_symbolicPermutativeFour.mpr ⟨x, P, Q, S, hP, hQ, hS, rfl⟩

private lemma isOrthogonalPermutative_of_mem_union {R : Type*} [CommRing R]
    {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ opmFourX R ∪ opmFourY R ∪ opmFourZ R) : A.IsOrthogonalPermutative :=
  hA.elim (fun hXY ↦ hXY.elim isOrthogonalPermutative_of_mem_opmFourX
    isOrthogonalPermutative_of_mem_opmFourY) isOrthogonalPermutative_of_mem_opmFourZ

private lemma fin_four_eq_cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

private lemma eq_of_two_mul_eq_add_of_two_mul_sq_eq {K : Type*} [Field K] {x p q : K}
    (hs : 2 * x = p + q) (hsq : 2 * x ^ 2 = p ^ 2 + q ^ 2) : p = q :=
  sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination (2 * x + p + q) * hs - 2 * hsq))

variable {K : Type*} [Field K] [CharZero K]

/-- If the first row of a `4 × 4` orthogonal permutative matrix `A` over a characteristic-zero
field has four distinct entries, then every column of `A` also has four distinct entries. -/
theorem col_injective_of_row_zero_injective {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A.IsOrthogonalPermutative) (hinj : Function.Injective (A 0)) (j₀ : Fin 4) :
    Function.Injective (fun i : Fin 4 ↦ A i j₀) := by
  intro i₁ i₂ heq_col; by_contra hne_i
  obtain ⟨πr, hπr0, hπr1⟩ := exists_perm_map_zero_one hne_i
  let πc : Equiv.Perm (Fin 4) := Equiv.swap 0 j₀
  let B : Matrix (Fin 4) (Fin 4) K := πr.permMatrix K * A * πc.permMatrix K
  have hB : B.IsOrthogonalPermutative := (hA.permMatrix_mul πr).mul_permMatrix πc
  obtain ⟨hBO, hBP⟩ := (isOrthogonalPermutative_iff B).mp hB
  have hBcol_sum := col_sum_eq_row_sum_of_isOrthogonalPermutative hB
  have hB_entry : ∀ i j : Fin 4, B i j = A (πr i) (πc.symm j) := fun i j ↦ by
    dsimp only [B]; rw [mul_permMatrix_apply, permMatrix_mul_apply]
  have hrow_inj : ∀ i : Fin 4, Function.Injective (B i) := fun i c₁ c₂ hc ↦ by
    obtain ⟨σᵢ, hσᵢ⟩ := (isPermutative_iff_row_zero A).mp hA.isPermutative (πr i)
    rw [hB_entry, hB_entry, hσᵢ, hσᵢ] at hc
    exact πc.symm.injective (σᵢ.injective (hinj hc))
  have hB0_inj : Function.Injective (B 0) := hrow_inj 0
  have hB10 : B 1 0 = B 0 0 := by
    rw [hB_entry, hB_entry, hπr0, hπr1]
    have hπc0 : πc.symm 0 = j₀ := by simp [πc]
    rw [hπc0]; exact heq_col.symm
  have hno_swap (m a b : Fin 4) (hab : a ≠ b) (hprod : (B 0 a - B 0 b) * (B m a - B m b) = 0) :
      False := by
    rcases mul_eq_zero.mp hprod with h0ab | hmab
    · exact hab (hB0_inj (sub_eq_zero.mp h0ab))
    · exact hab (hrow_inj m (sub_eq_zero.mp hmab))
  have hrow_cycle : ∀ i : Fin 4, i ≠ 0 → B i 0 = B 0 0 →
      (∀ j, B i j = B 0 (permFour234 j)) ∨ (∀ j, B i j = B 0 (permFour243 j)) := by
    intro i hi0 hBi0
    obtain ⟨σ, hσ⟩ := (isPermutative_iff_row_zero B).mp hBP i
    have hσ0 : σ 0 = 0 := hB0_inj ((hσ 0).symm.trans hBi0)
    have hex_m : ∃ m : Fin 4, m ≠ 0 ∧ m ≠ i := by
      fin_cases i <;> [exact (hi0 rfl).elim; exact ⟨2, by decide, by decide⟩;
        exact ⟨1, by decide, by decide⟩; exact ⟨1, by decide, by decide⟩]
    obtain ⟨m, hm0, hmi⟩ := hex_m
    have hdiff : ∑ j : Fin 4, (B 0 j - B 0 (σ j)) * B m j = 0 := by
      have hd0 := row_dot_row_of_orthogonal hBO 0 m
      have hdi := row_dot_row_of_orthogonal hBO i m
      simp only [hm0.symm, hmi.symm, ↓reduceIte] at hd0 hdi
      simp_rw [← hσ, sub_mul, Finset.sum_sub_distrib, hd0, hdi, sub_self]
    rcases perm_fix_zero_cases σ hσ0 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (row_ne_of_ne_of_orthogonal hBO hi0.symm (funext fun j ↦ (hσ j).symm))
    · rw [Fin.sum_univ_four] at hdiff; simp only [permFour34_apply] at hdiff
      exact False.elim (hno_swap m 2 3 (by decide) (by linear_combination hdiff))
    · rw [Fin.sum_univ_four] at hdiff; simp only [permFour24_apply] at hdiff
      exact False.elim (hno_swap m 1 3 (by decide) (by linear_combination hdiff))
    · rw [Fin.sum_univ_four] at hdiff; simp only [permFour23_apply] at hdiff
      exact False.elim (hno_swap m 1 2 (by decide) (by linear_combination hdiff))
    · exact Or.inl hσ
    · exact Or.inr hσ
  obtain ⟨σ₂, hσ₂⟩ := (isPermutative_iff_row_zero B).mp hBP 2
  obtain ⟨σ₃, hσ₃⟩ := (isPermutative_iff_row_zero B).mp hBP 3
  generalize hk₂_def : σ₂ 0 = k₂; generalize hk₃_def : σ₃ 0 = k₃
  have hB20 : B 2 0 = B 0 k₂ := (hσ₂ 0).trans (congrArg (B 0) hk₂_def)
  have hB30 : B 3 0 = B 0 k₃ := (hσ₃ 0).trans (congrArg (B 0) hk₃_def)
  have hnot_both_zero : ¬ (k₂ = 0 ∧ k₃ = 0) := by
    rintro ⟨hk₂, hk₃⟩
    have hc1 := hrow_cycle 1 (by decide) hB10
    have hc2 := hrow_cycle 2 (by decide) (hB20.trans (congrArg (B 0) hk₂))
    have hc3 := hrow_cycle 3 (by decide) (hB30.trans (congrArg (B 0) hk₃))
    rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> rcases hc3 with h3 | h3
    all_goals first
      | exact row_ne_of_ne_of_orthogonal hBO (i := 1) (k := 2) (by decide)
          (funext fun j ↦ (h1 j).trans (h2 j).symm)
      | exact row_ne_of_ne_of_orthogonal hBO (i := 1) (k := 3) (by decide)
          (funext fun j ↦ (h1 j).trans (h3 j).symm)
      | exact row_ne_of_ne_of_orthogonal hBO (i := 2) (k := 3) (by decide)
          (funext fun j ↦ (h2 j).trans (h3 j).symm)
  have hcol0_sum : B 0 0 + B 0 k₂ + B 0 k₃ = B 0 1 + B 0 2 + B 0 3 := by
    have hs := hBcol_sum 0; rw [Fin.sum_univ_four, Fin.sum_univ_four, hB10, hB20, hB30] at hs
    linear_combination hs
  have hcol0_sq : B 0 0 ^ 2 + B 0 k₂ ^ 2 + B 0 k₃ ^ 2 = B 0 1 ^ 2 + B 0 2 ^ 2 + B 0 3 ^ 2 := by
    have hc := col_dot_col_of_orthogonal hBO 0 0; have hr := row_dot_row_of_orthogonal hBO 0 0
    simp only [↓reduceIte, ← sq, Fin.sum_univ_four, hB10, hB20, hB30] at hc hr
    linear_combination hc - hr
  have hne : ∀ {p q : Fin 4}, p ≠ q → B 0 p ≠ B 0 q := fun hpq heq ↦ hpq (hB0_inj heq)
  have hnot_one_zero (k : Fin 4) (hk : k ≠ 0)
      (hs : 2 * B 0 0 + B 0 k = B 0 1 + B 0 2 + B 0 3)
      (hq : 2 * B 0 0 ^ 2 + B 0 k ^ 2 = B 0 1 ^ 2 + B 0 2 ^ 2 + B 0 3 ^ 2) : False := by
    rcases fin_four_eq_cases k with rfl | rfl | rfl | rfl
    · exact hk rfl
    · exact hne (by decide : (2 : Fin 4) ≠ 3)
        (eq_of_two_mul_eq_add_of_two_mul_sq_eq (x := B 0 0) (by linear_combination hs)
          (by linear_combination hq))
    · exact hne (by decide : (1 : Fin 4) ≠ 3)
        (eq_of_two_mul_eq_add_of_two_mul_sq_eq (x := B 0 0) (by linear_combination hs)
          (by linear_combination hq))
    · exact hne (by decide : (1 : Fin 4) ≠ 2)
        (eq_of_two_mul_eq_add_of_two_mul_sq_eq (x := B 0 0) (by linear_combination hs)
          (by linear_combination hq))
  by_cases hk₂0 : k₂ = 0
  · subst hk₂0
    exact hnot_one_zero k₃ (fun h ↦ hnot_both_zero ⟨rfl, h⟩)
      (by linear_combination hcol0_sum) (by linear_combination hcol0_sq)
  · by_cases hk₃0 : k₃ = 0
    · subst hk₃0
      exact hnot_one_zero k₂ hk₂0 (by linear_combination hcol0_sum) (by linear_combination hcol0_sq)
    · rcases fin_four_eq_cases k₂ with rfl | rfl | rfl | rfl <;>
        rcases fin_four_eq_cases k₃ with rfl | rfl | rfl | rfl <;> try contradiction
      · rcases eq_or_eq_swap_of_add_eq_of_sq_add_sq_eq (u₁ := B 0 0) (u₂ := B 0 1) (v₁ := B 0 2)
            (v₂ := B 0 3) (by linear_combination hcol0_sum) (by linear_combination hcol0_sq) with
          ⟨h0, _⟩ | ⟨h0, _⟩ <;> [exact hne (by decide : (0 : Fin 4) ≠ 2) h0;
            exact hne (by decide : (0 : Fin 4) ≠ 3) h0]
      · exact hne (by decide : (0 : Fin 4) ≠ 3) (by linear_combination hcol0_sum)
      · exact hne (by decide : (0 : Fin 4) ≠ 2) (by linear_combination hcol0_sum)
      · exact hne (by decide : (0 : Fin 4) ≠ 3) (by linear_combination hcol0_sum)
      · rcases eq_or_eq_swap_of_add_eq_of_sq_add_sq_eq (u₁ := B 0 0) (u₂ := B 0 2) (v₁ := B 0 1)
            (v₂ := B 0 3) (by linear_combination hcol0_sum) (by linear_combination hcol0_sq) with
          ⟨h0, _⟩ | ⟨h0, _⟩ <;> [exact hne (by decide : (0 : Fin 4) ≠ 1) h0;
            exact hne (by decide : (0 : Fin 4) ≠ 3) h0]
      · exact hne (by decide : (0 : Fin 4) ≠ 1) (by linear_combination hcol0_sum)
      · exact hne (by decide : (0 : Fin 4) ≠ 2) (by linear_combination hcol0_sum)
      · exact hne (by decide : (0 : Fin 4) ≠ 1) (by linear_combination hcol0_sum)
      · rcases eq_or_eq_swap_of_add_eq_of_sq_add_sq_eq (u₁ := B 0 0) (u₂ := B 0 3) (v₁ := B 0 1)
            (v₂ := B 0 2) (by linear_combination hcol0_sum) (by linear_combination hcol0_sq) with
          ⟨h0, _⟩ | ⟨h0, _⟩ <;> [exact hne (by decide : (0 : Fin 4) ≠ 1) h0;
            exact hne (by decide : (0 : Fin 4) ≠ 2) h0]

/-- Any `4 × 4` orthogonal permutative matrix over a characteristic-zero field whose first row is
injective (`(1, 1, 1, 1)`) decomposes into four pairwise disjoint permutation matrices. -/
theorem sum_disjoint_of_row_zero_injective {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A.IsOrthogonalPermutative) (hinj : Function.Injective (A 0)) :
    ∃ (c : Fin 4 → K) (τ : Fin 4 → Equiv.Perm (Fin 4)),
      (∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, τ p i ≠ τ q i) ∧
      A = ∑ p : Fin 4, c p • (τ p).permMatrix K := by
  classical
  let σrow : Fin 4 → Equiv.Perm (Fin 4) :=
    fun i ↦ Classical.choose ((isPermutative_iff_row_zero A).mp hA.isPermutative i)
  have hσrow : ∀ i j : Fin 4, A i j = A 0 (σrow i j) :=
    fun i ↦ Classical.choose_spec ((isPermutative_iff_row_zero A).mp hA.isPermutative i)
  let f : Fin 4 → Fin 4 → Fin 4 := fun p i ↦ (σrow i).symm p
  have hf_val : ∀ p i : Fin 4, A i (f p i) = A 0 p := fun p i ↦ by
    rw [hσrow, Equiv.apply_symm_apply]
  have hf_inj : ∀ p : Fin 4, Function.Injective (f p) := fun p i₁ i₂ heq ↦ by
    apply col_injective_of_row_zero_injective hA hinj (f p i₁)
    dsimp only; rw [hf_val, heq, hf_val]
  let τ : Fin 4 → Equiv.Perm (Fin 4) :=
    fun p ↦ Equiv.ofBijective (f p) (Finite.injective_iff_bijective.mp (hf_inj p))
  have hdisj : ∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, τ p i ≠ τ q i := fun p q hne i heq ↦ by
    have h' : A i (f p i) = A i (f q i) := congrArg (A i) heq
    rw [hf_val, hf_val] at h'; exact hne (hinj h')
  exact ⟨A 0, τ, hdisj, eq_sum_disjoint_perm_of_apply hdisj hf_val⟩

/-- Over any characteristic-zero field `K`, every `4 × 4` orthogonal permutative matrix can be
written as a linear combination of four permutation matrices with pairwise disjoint graphs. -/
theorem exists_sum_disjoint_perm_of_isOrthogonalPermutative {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A.IsOrthogonalPermutative) :
    ∃ (c : Fin 4 → K) (τ : Fin 4 → Equiv.Perm (Fin 4)),
      (∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, τ p i ≠ τ q i) ∧
      A = ∑ p : Fin 4, c p • (τ p).permMatrix K := by
  by_cases hinj : Function.Injective (A 0)
  · exact sum_disjoint_of_row_zero_injective hA hinj
  · exact exists_sum_disjoint_perm_of_not_injective_row_zero hA hinj

/-- Over any characteristic-zero field `K`, a symbolic `4 × 4` permutative matrix
`symbolicPermutativeFour x P Q S` (`P, Q, S ∈ permMatrices (Fin 4) K`) lies in
`Matrix.orthogonalGroup (Fin 4) K` if and only if it belongs to
`opmFourX K ∪ opmFourY K ∪ opmFourZ K`. -/
theorem symbolicPermutativeFour_mem_orthogonalGroup_iff
    (x : Fin 4 → K) {P Q S : Matrix (Fin 4) (Fin 4) K}
    (hP : P ∈ permMatrices (Fin 4) K) (hQ : Q ∈ permMatrices (Fin 4) K)
    (hS : S ∈ permMatrices (Fin 4) K) :
    symbolicPermutativeFour x P Q S ∈ Matrix.orthogonalGroup (Fin 4) K ↔
      symbolicPermutativeFour x P Q S ∈ opmFourX K ∪ opmFourY K ∪ opmFourZ K := by
  refine ⟨fun hO ↦ ?_, fun hmem ↦ (isOrthogonalPermutative_of_mem_union hmem).mem_orthogonalGroup⟩
  obtain ⟨c, τ, hdisj, hsum⟩ := exists_sum_disjoint_perm_of_isOrthogonalPermutative
    ((isOrthogonalPermutative_iff _).mpr ⟨hO, isPermutative_symbolicPermutativeFour x hP hQ hS⟩)
  exact mem_opmFourXYZ_of_sum_disjoint_perm hO hdisj hsum

/-- Over any characteristic-zero field `K`, the symbolic `4 × 4` matrix
`symbolicPermutativeFour x P Q S` with `P, Q, S ∈ permMatrices (Fin 4) K` is an orthogonal
permutative matrix if and only if it belongs to `opmFourX K ∪ opmFourY K ∪ opmFourZ K`. -/
theorem isOrthogonalPermutative_symbolicPermutativeFour_iff
    (x : Fin 4 → K) {P Q S : Matrix (Fin 4) (Fin 4) K}
    (hP : P ∈ permMatrices (Fin 4) K) (hQ : Q ∈ permMatrices (Fin 4) K)
    (hS : S ∈ permMatrices (Fin 4) K) :
    (symbolicPermutativeFour x P Q S).IsOrthogonalPermutative ↔
      symbolicPermutativeFour x P Q S ∈ opmFourX K ∪ opmFourY K ∪ opmFourZ K := by
  rw [isOrthogonalPermutative_iff,
    and_iff_left (isPermutative_symbolicPermutativeFour x hP hQ hS),
    symbolicPermutativeFour_mem_orthogonalGroup_iff x hP hQ hS]

/-- Complete algebraic classification of `4 × 4` orthogonal permutative matrices over any
characteristic-zero field `K`: `A` is orthogonal permutative if and only if
`A ∈ opmFourX K ∪ opmFourY K ∪ opmFourZ K`. -/
theorem isOrthogonalPermutative_fin_four_iff {A : Matrix (Fin 4) (Fin 4) K} :
    A.IsOrthogonalPermutative ↔ A ∈ opmFourX K ∪ opmFourY K ∪ opmFourZ K := by
  refine ⟨fun hA ↦ ?_, isOrthogonalPermutative_of_mem_union⟩
  obtain ⟨x, P, Q, S, hP, hQ, hS, rfl⟩ :=
    isPermutative_iff_exists_symbolicPermutativeFour.mp hA.isPermutative
  exact (isOrthogonalPermutative_symbolicPermutativeFour_iff x hP hQ hS).mp hA

end ClassificationFieldCharZero

section ComplexSpecializations

/-- Complex specialization of the symbolic `4 × 4` orthogonal permutative classification:
`symbolicPermutativeFour x P Q S` (`x : Fin 4 → ℂ`, `P, Q, S ∈ permMatrices (Fin 4) ℂ`) is an
orthogonal permutative matrix if and only if it belongs to
`opmFourX ℂ ∪ opmFourY ℂ ∪ opmFourZ ℂ`. -/
theorem isOrthogonalPermutative_symbolicPermutativeFour_complex_iff
    (x : Fin 4 → ℂ) {P Q S : Matrix (Fin 4) (Fin 4) ℂ}
    (hP : P ∈ permMatrices (Fin 4) ℂ) (hQ : Q ∈ permMatrices (Fin 4) ℂ)
    (hS : S ∈ permMatrices (Fin 4) ℂ) :
    (symbolicPermutativeFour x P Q S).IsOrthogonalPermutative ↔
      symbolicPermutativeFour x P Q S ∈ opmFourX ℂ ∪ opmFourY ℂ ∪ opmFourZ ℂ :=
  isOrthogonalPermutative_symbolicPermutativeFour_iff x hP hQ hS

/-- Complex specialization of the complete `4 × 4` orthogonal permutative classification: a complex
`4 × 4` matrix `A` is orthogonal permutative if and only if
`A ∈ opmFourX ℂ ∪ opmFourY ℂ ∪ opmFourZ ℂ`. -/
theorem isOrthogonalPermutative_complex_iff {A : Matrix (Fin 4) (Fin 4) ℂ} :
    A.IsOrthogonalPermutative ↔ A ∈ opmFourX ℂ ∪ opmFourY ℂ ∪ opmFourZ ℂ :=
  isOrthogonalPermutative_fin_four_iff

end ComplexSpecializations

/-! ### 2. Determinants of `𝒳_j, 𝒴_j, 𝒵_j` over `[CommRing R]` and `ℂ` -/

section Determinants

variable {R : Type*} [CommRing R]

private lemma succAbove_eval (b : Fin 4) (c : Fin 3) :
    b.succAbove c = match b, c with
      | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
      | 1, 0 => 0 | 1, 1 => 2 | 1, 2 => 3
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 3
      | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 := by
  fin_cases b <;> fin_cases c <;> decide

private lemma finSucc_eval (a : Fin 3) :
    a.succ = match a with | 0 => 1 | 1 => 2 | 2 => 3 := by fin_cases a <;> decide

private lemma finVal_eval (b : Fin 4) :
    (b : ℕ) = match b with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 := by fin_cases b <;> decide

/-- Polynomial determinant formula for `matPatternX x y z w` over any commutative ring. -/
theorem det_matPatternX (x y z w : R) :
    (matPatternX x y z w).det =
      -(x + y + z + w) * (x + y - z - w) * ((x - y) ^ 2 + (z - w) ^ 2) := by
  rw [matPatternX_eq, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, succAbove_eval, finSucc_eval,
    finVal_eval, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Polynomial determinant formula for `opmMatMPlus x z` over any commutative ring. -/
theorem det_opmMatMPlus (x z : R) : (opmMatMPlus x z).det = 4 * (x ^ 2 + z ^ 2 - z) + 1 := by
  rw [opmMatMPlus_eq_matPatternX, det_matPatternX]; ring

/-- Polynomial determinant formula for `opmMatMMinus x z` over any commutative ring. -/
theorem det_opmMatMMinus (x z : R) : (opmMatMMinus x z).det = 4 * (x ^ 2 + z ^ 2 + z) + 1 := by
  rw [opmMatMMinus_eq_matPatternX, det_matPatternX]; ring

/-- Polynomial determinant formula for `opmMatNPlus x z` over any commutative ring. -/
theorem det_opmMatNPlus (x z : R) : (opmMatNPlus x z).det = -4 * (x ^ 2 + z ^ 2 - x) - 1 := by
  rw [opmMatNPlus_eq_matPatternX, det_matPatternX]; ring

/-- Polynomial determinant formula for `opmMatNMinus x z` over any commutative ring. -/
theorem det_opmMatNMinus (x z : R) : (opmMatNMinus x z).det = -4 * (x ^ 2 + z ^ 2 + x) - 1 := by
  rw [opmMatNMinus_eq_matPatternX, det_matPatternX]; ring

private lemma det_conj_permFour23 (B : Matrix (Fin 4) (Fin 4) R) :
    (permFour23.permMatrix R * B * permFour23.permMatrix R).det = B.det := by
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, permFour23_permMatrix_mul_self, det_one,
    one_mul]

private lemma det_conj_permFour24 (B : Matrix (Fin 4) (Fin 4) R) :
    (permFour24.permMatrix R * B * permFour24.permMatrix R).det = B.det := by
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, permFour24_permMatrix_mul_self, det_one,
    one_mul]

/-- Every matrix in `opmFourX₁ R` has determinant `1`. -/
theorem det_eq_one_of_mem_opmFourX₁ {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourX₁ R) :
    A.det = 1 := by
  obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₁_iff R).mp hA
  rw [det_opmMatMPlus, heq, mul_zero, zero_add]

/-- Every matrix in `opmFourX₂ R` has determinant `1`. -/
theorem det_eq_one_of_mem_opmFourX₂ {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourX₂ R) :
    A.det = 1 := by
  obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₂_iff R).mp hA
  rw [det_opmMatMMinus, heq, mul_zero, zero_add]

/-- Every matrix in `opmFourX₃ R` has determinant `-1`. -/
theorem det_eq_neg_one_of_mem_opmFourX₃ {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourX₃ R) :
    A.det = -1 := by
  obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₃_iff R).mp hA
  rw [det_opmMatNPlus, heq, mul_zero, zero_sub]

/-- Every matrix in `opmFourX₄ R` has determinant `-1`. -/
theorem det_eq_neg_one_of_mem_opmFourX₄ {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourX₄ R) :
    A.det = -1 := by
  obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₄_iff R).mp hA
  rw [det_opmMatNMinus, heq, mul_zero, zero_sub]

/-- Every matrix in `opmFourY₁ R` has determinant `1`. -/
theorem det_eq_one_of_mem_opmFourY₁ {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourY₁ R) :
    A.det = 1 := by
  obtain ⟨B, hB, rfl⟩ :=
    (mem_opmFourYSub_iff_conj_opmFourXSub 0).mp ((opmFourYSub_zero R).symm ▸ hA)
  exact (det_conj_permFour23 B).trans (det_eq_one_of_mem_opmFourX₁ (opmFourXSub_zero R ▸ hB))

/-- Every matrix in `opmFourY₂ R` has determinant `1`. -/
theorem det_eq_one_of_mem_opmFourY₂ {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourY₂ R) :
    A.det = 1 := by
  obtain ⟨B, hB, rfl⟩ :=
    (mem_opmFourYSub_iff_conj_opmFourXSub 1).mp ((opmFourYSub_one R).symm ▸ hA)
  exact (det_conj_permFour23 B).trans (det_eq_one_of_mem_opmFourX₂ (opmFourXSub_one R ▸ hB))

/-- Every matrix in `opmFourY₃ R` has determinant `-1`. -/
theorem det_eq_neg_one_of_mem_opmFourY₃ {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourY₃ R) :
    A.det = -1 := by
  obtain ⟨B, hB, rfl⟩ :=
    (mem_opmFourYSub_iff_conj_opmFourXSub 2).mp ((opmFourYSub_two R).symm ▸ hA)
  exact (det_conj_permFour23 B).trans (det_eq_neg_one_of_mem_opmFourX₃ (opmFourXSub_two R ▸ hB))

/-- Every matrix in `opmFourY₄ R` has determinant `-1`. -/
theorem det_eq_neg_one_of_mem_opmFourY₄ {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourY₄ R) :
    A.det = -1 := by
  obtain ⟨B, hB, rfl⟩ :=
    (mem_opmFourYSub_iff_conj_opmFourXSub 3).mp ((opmFourYSub_three R).symm ▸ hA)
  exact (det_conj_permFour23 B).trans (det_eq_neg_one_of_mem_opmFourX₄ (opmFourXSub_three R ▸ hB))

/-- Every matrix in `opmFourZ₁ R` has determinant `1`. -/
theorem det_eq_one_of_mem_opmFourZ₁ {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourZ₁ R) :
    A.det = 1 := by
  obtain ⟨B, hB, rfl⟩ :=
    (mem_opmFourZSub_iff_conj_opmFourXSub 0).mp ((opmFourZSub_zero R).symm ▸ hA)
  exact (det_conj_permFour24 B).trans (det_eq_one_of_mem_opmFourX₁ (opmFourXSub_zero R ▸ hB))

/-- Every matrix in `opmFourZ₂ R` has determinant `1`. -/
theorem det_eq_one_of_mem_opmFourZ₂ {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourZ₂ R) :
    A.det = 1 := by
  obtain ⟨B, hB, rfl⟩ :=
    (mem_opmFourZSub_iff_conj_opmFourXSub 1).mp ((opmFourZSub_one R).symm ▸ hA)
  exact (det_conj_permFour24 B).trans (det_eq_one_of_mem_opmFourX₂ (opmFourXSub_one R ▸ hB))

/-- Every matrix in `opmFourZ₃ R` has determinant `-1`. -/
theorem det_eq_neg_one_of_mem_opmFourZ₃ {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourZ₃ R) :
    A.det = -1 := by
  obtain ⟨B, hB, rfl⟩ :=
    (mem_opmFourZSub_iff_conj_opmFourXSub 2).mp ((opmFourZSub_two R).symm ▸ hA)
  exact (det_conj_permFour24 B).trans (det_eq_neg_one_of_mem_opmFourX₃ (opmFourXSub_two R ▸ hB))

/-- Every matrix in `opmFourZ₄ R` has determinant `-1`. -/
theorem det_eq_neg_one_of_mem_opmFourZ₄ {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourZ₄ R) :
    A.det = -1 := by
  obtain ⟨B, hB, rfl⟩ :=
    (mem_opmFourZSub_iff_conj_opmFourXSub 3).mp ((opmFourZSub_three R).symm ▸ hA)
  exact (det_conj_permFour24 B).trans (det_eq_neg_one_of_mem_opmFourX₄ (opmFourXSub_three R ▸ hB))

/-- Every matrix in `opmFourXSub R j ∪ opmFourYSub R j ∪ opmFourZSub R j` for
`j ∈ ({0, 1} : Set (Fin 4))` (`𝒳_1, 𝒳_2, 𝒴_1, 𝒴_2, 𝒵_1, 𝒵_2`) has determinant `1`. -/
theorem det_eq_one_of_mem_opmFourSub_zero_or_one {j : Fin 4} (hj : j ∈ ({0, 1} : Set (Fin 4)))
    {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ opmFourXSub R j ∪ opmFourYSub R j ∪ opmFourZSub R j) : A.det = 1 := by
  rcases Set.mem_insert_iff.mp hj with rfl | hj1
  · simp only [opmFourXSub_zero, opmFourYSub_zero, opmFourZSub_zero] at hA
    exact hA.elim (fun h ↦ h.elim det_eq_one_of_mem_opmFourX₁ det_eq_one_of_mem_opmFourY₁)
      det_eq_one_of_mem_opmFourZ₁
  · rw [Set.mem_singleton_iff.mp hj1] at hA
    simp only [opmFourXSub_one, opmFourYSub_one, opmFourZSub_one] at hA
    exact hA.elim (fun h ↦ h.elim det_eq_one_of_mem_opmFourX₂ det_eq_one_of_mem_opmFourY₂)
      det_eq_one_of_mem_opmFourZ₂

/-- Every matrix in `opmFourXSub R j ∪ opmFourYSub R j ∪ opmFourZSub R j` for
`j ∈ ({2, 3} : Set (Fin 4))` (`𝒳_3, 𝒳_4, 𝒴_3, 𝒴_4, 𝒵_3, 𝒵_4`) has determinant `-1`. -/
theorem det_eq_neg_one_of_mem_opmFourSub_two_or_three {j : Fin 4} (hj : j ∈ ({2, 3} : Set (Fin 4)))
    {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ opmFourXSub R j ∪ opmFourYSub R j ∪ opmFourZSub R j) : A.det = -1 := by
  rcases Set.mem_insert_iff.mp hj with rfl | hj3
  · simp only [opmFourXSub_two, opmFourYSub_two, opmFourZSub_two] at hA
    exact hA.elim (fun h ↦ h.elim det_eq_neg_one_of_mem_opmFourX₃ det_eq_neg_one_of_mem_opmFourY₃)
      det_eq_neg_one_of_mem_opmFourZ₃
  · rw [Set.mem_singleton_iff.mp hj3] at hA
    simp only [opmFourXSub_three, opmFourYSub_three, opmFourZSub_three] at hA
    exact hA.elim (fun h ↦ h.elim det_eq_neg_one_of_mem_opmFourX₄ det_eq_neg_one_of_mem_opmFourY₄)
      det_eq_neg_one_of_mem_opmFourZ₄

end Determinants

section DeterminantsComplex

/-- Complex specialization: every matrix in `𝒳_1 ∪ 𝒴_1 ∪ 𝒵_1` or `𝒳_2 ∪ 𝒴_2 ∪ 𝒵_2` over `ℂ` has
determinant `1`. -/
theorem det_eq_one_of_mem_opmFourSub_complex_zero_or_one {j : Fin 4}
    (hj : j ∈ ({0, 1} : Set (Fin 4))) {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : A ∈ opmFourXSub ℂ j ∪ opmFourYSub ℂ j ∪ opmFourZSub ℂ j) : A.det = 1 :=
  det_eq_one_of_mem_opmFourSub_zero_or_one hj hA

/-- Complex specialization: every matrix in `𝒳_3 ∪ 𝒴_3 ∪ 𝒵_3` or `𝒳_4 ∪ 𝒴_4 ∪ 𝒵_4` over `ℂ` has
determinant `-1`. -/
theorem det_eq_neg_one_of_mem_opmFourSub_complex_two_or_three {j : Fin 4}
    (hj : j ∈ ({2, 3} : Set (Fin 4))) {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : A ∈ opmFourXSub ℂ j ∪ opmFourYSub ℂ j ∪ opmFourZSub ℂ j) : A.det = -1 :=
  det_eq_neg_one_of_mem_opmFourSub_two_or_three hj hA

end DeterminantsComplex

/-! ### 3. Four-permutation linear-combination characterizations and `Matrix.permSpan` -/

section PermLinearCombCommRing

variable {R : Type*} [CommRing R]

/-- Every matrix `A ∈ opmFourX R` satisfies
`Pᵀ * A = x • P_{(34)} + y • P_{(12)} + z • P_{(13)(24)} + w • P_{(14)(23)}` for some
`P ∈ onePlusPermThree R` and `(x, y, z, w)` solving `x + y + z + w = ± 1`, `x * y + z * w = 0`,
and `x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1`. -/
theorem exists_permLinearComb_of_mem_opmFourX {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourX R) :
    ∃ P ∈ onePlusPermThree R, ∃ x y z w : R,
      ((x + y + z + w = 1 ∨ x + y + z + w = -1) ∧
        x * y + z * w = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1) ∧
      Pᵀ * A = x • permFour34.permMatrix R + y • permFour12.permMatrix R +
        z • permFour13_24.permMatrix R + w • permFour14_23.permMatrix R := by
  obtain ⟨P, hP, _, B, hB, rfl⟩ := opmFourX_eq_onePlusPermThree_mul_opmFourXSub R ▸ hA
  obtain ⟨x, y, z, w, hvar, hBeq⟩ := exists_varietyX_of_mem_opmFourXSub hB
  refine ⟨P, hP, x, y, z, w, hvar, ?_⟩
  rw [← Matrix.mul_assoc, transpose_mul_self_of_mem_onePlusPermThree hP, Matrix.one_mul, hBeq,
    matPatternX_def]

/-- Every matrix `A ∈ opmFourY R` satisfies
`Pᵀ * A = x • P_{(24)} + y • P_{(12)(34)} + z • P_{(13)} + w • P_{(14)(23)}` for some
`P ∈ onePlusPermThree R` and `(x, y, z, w)` solving `x + y + z + w = ± 1`, `x * z + y * w = 0`,
and `x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1`. -/
theorem exists_permLinearComb_of_mem_opmFourY {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourY R) :
    ∃ P ∈ onePlusPermThree R, ∃ x y z w : R,
      ((x + y + z + w = 1 ∨ x + y + z + w = -1) ∧
        x * z + y * w = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1) ∧
      Pᵀ * A = x • permFour24.permMatrix R + y • permFour12_34.permMatrix R +
        z • permFour13.permMatrix R + w • permFour14_23.permMatrix R := by
  obtain ⟨P, hP, j, B, hB, rfl⟩ := opmFourY_eq_onePlusPermThree_mul_opmFourYSub R ▸ hA
  obtain ⟨M, hM, rfl⟩ := (mem_opmFourYSub_iff_conj_opmFourXSub j).mp hB
  obtain ⟨x, z, y, w, ⟨hsum, hxz, hsq⟩, hMeq⟩ := exists_varietyX_of_mem_opmFourXSub hM
  refine ⟨P, hP, x, y, z, w, ⟨hsum.imp (fun h ↦ by linear_combination h)
    (fun h ↦ by linear_combination h), hxz, by linear_combination hsq⟩, ?_⟩
  rw [← Matrix.mul_assoc, transpose_mul_self_of_mem_onePlusPermThree hP, Matrix.one_mul, hMeq,
    ← matPatternY_eq_conj_matPatternX, matPatternY_def]

/-- Every matrix `A ∈ opmFourZ R` satisfies
`Pᵀ * A = x • P_{(23)} + y • P_{(12)(34)} + z • P_{(13)(24)} + w • P_{(14)}` for some
`P ∈ onePlusPermThree R` and `(x, y, z, w)` solving `x + y + z + w = ± 1`, `x * w + y * z = 0`,
and `x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1`. -/
theorem exists_permLinearComb_of_mem_opmFourZ {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ opmFourZ R) :
    ∃ P ∈ onePlusPermThree R, ∃ x y z w : R,
      ((x + y + z + w = 1 ∨ x + y + z + w = -1) ∧
        x * w + y * z = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1) ∧
      Pᵀ * A = x • permFour23.permMatrix R + y • permFour12_34.permMatrix R +
        z • permFour13_24.permMatrix R + w • permFour14.permMatrix R := by
  obtain ⟨P, hP, j, B, hB, rfl⟩ := opmFourZ_eq_onePlusPermThree_mul_opmFourZSub R ▸ hA
  obtain ⟨M, hM, rfl⟩ := (mem_opmFourZSub_iff_conj_opmFourXSub j).mp hB
  obtain ⟨x, w, z, y, ⟨hsum, hxw, hsq⟩, hMeq⟩ := exists_varietyX_of_mem_opmFourXSub hM
  refine ⟨P, hP, x, y, z, w, ⟨hsum.imp (fun h ↦ by linear_combination h)
    (fun h ↦ by linear_combination h), by linear_combination hxw, by linear_combination hsq⟩, ?_⟩
  rw [← Matrix.mul_assoc, transpose_mul_self_of_mem_onePlusPermThree hP, Matrix.one_mul, hMeq,
    ← matPatternZ_eq_conj_matPatternX, matPatternZ_def]

end PermLinearCombCommRing

section PermLinearCombDomain

variable {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]

/-- Over an integral domain with `2 ≠ 0`, membership in `opmFourX R` is equivalent to the
four-permutation linear-combination representation with `P ∈ onePlusPermThree R`. -/
theorem mem_opmFourX_iff_exists_permLinearComb {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourX R ↔
      ∃ P ∈ onePlusPermThree R, ∃ x y z w : R,
        ((x + y + z + w = 1 ∨ x + y + z + w = -1) ∧
          x * y + z * w = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1) ∧
        Pᵀ * A = x • permFour34.permMatrix R + y • permFour12.permMatrix R +
          z • permFour13_24.permMatrix R + w • permFour14_23.permMatrix R := by
  refine ⟨exists_permLinearComb_of_mem_opmFourX, fun ⟨P, hP, x, y, z, w, ⟨hs, hxy, hq⟩, hPA⟩ ↦ ?_⟩
  obtain ⟨j, hj⟩ := matPatternX_mem_opmFourXSub_of_variety hs hxy hq
  rw [opmFourX_eq_onePlusPermThree_mul_opmFourXSub]
  refine ⟨P, hP, j, matPatternX x y z w, hj, ?_⟩
  rw [← matPatternX_def] at hPA
  have hm := congrArg (P * ·) hPA
  rwa [← Matrix.mul_assoc, self_mul_transpose_of_mem_onePlusPermThree hP, Matrix.one_mul] at hm

/-- Over an integral domain with `2 ≠ 0`, membership in `opmFourY R` is equivalent to the
four-permutation linear-combination representation with `P ∈ onePlusPermThree R`. -/
theorem mem_opmFourY_iff_exists_permLinearComb {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourY R ↔
      ∃ P ∈ onePlusPermThree R, ∃ x y z w : R,
        ((x + y + z + w = 1 ∨ x + y + z + w = -1) ∧
          x * z + y * w = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1) ∧
        Pᵀ * A = x • permFour24.permMatrix R + y • permFour12_34.permMatrix R +
          z • permFour13.permMatrix R + w • permFour14_23.permMatrix R := by
  refine ⟨exists_permLinearComb_of_mem_opmFourY, fun ⟨P, hP, x, y, z, w, ⟨hs, hxz, hq⟩, hPA⟩ ↦ ?_⟩
  obtain ⟨j, hj⟩ := matPatternY_mem_opmFourYSub_of_variety hs hxz hq
  rw [opmFourY_eq_onePlusPermThree_mul_opmFourYSub]
  refine ⟨P, hP, j, matPatternY x y z w, hj, ?_⟩
  rw [← matPatternY_def] at hPA
  have hm := congrArg (P * ·) hPA
  rwa [← Matrix.mul_assoc, self_mul_transpose_of_mem_onePlusPermThree hP, Matrix.one_mul] at hm

/-- Over an integral domain with `2 ≠ 0`, membership in `opmFourZ R` is equivalent to the
four-permutation linear-combination representation with `P ∈ onePlusPermThree R`. -/
theorem mem_opmFourZ_iff_exists_permLinearComb {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourZ R ↔
      ∃ P ∈ onePlusPermThree R, ∃ x y z w : R,
        ((x + y + z + w = 1 ∨ x + y + z + w = -1) ∧
          x * w + y * z = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1) ∧
        Pᵀ * A = x • permFour23.permMatrix R + y • permFour12_34.permMatrix R +
          z • permFour13_24.permMatrix R + w • permFour14.permMatrix R := by
  refine ⟨exists_permLinearComb_of_mem_opmFourZ, fun ⟨P, hP, x, y, z, w, ⟨hs, hxw, hq⟩, hPA⟩ ↦ ?_⟩
  obtain ⟨j, hj⟩ := matPatternZ_mem_opmFourZSub_of_variety hs hxw hq
  rw [opmFourZ_eq_onePlusPermThree_mul_opmFourZSub]
  refine ⟨P, hP, j, matPatternZ x y z w, hj, ?_⟩
  rw [← matPatternZ_def] at hPA
  have hm := congrArg (P * ·) hPA
  rwa [← Matrix.mul_assoc, self_mul_transpose_of_mem_onePlusPermThree hP, Matrix.one_mul] at hm

end PermLinearCombDomain

section PermSpanFour

/-- Over any characteristic-zero field `K`, every `4 × 4` orthogonal permutative matrix can be
expressed as a `K`-linear combination of at most four permutation matrices. -/
theorem exists_sum_four_permMatrix_of_isOrthogonalPermutative_fin_four
    {K : Type*} [Field K] [CharZero K] {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A.IsOrthogonalPermutative) :
    ∃ S : Finset (Equiv.Perm (Fin 4)), S.card ≤ 4 ∧
      ∃ c : Equiv.Perm (Fin 4) → K, A = ∑ σ ∈ S, c σ • σ.permMatrix K := by
  classical
  obtain ⟨coeff, τ, hdisj, hsum⟩ := exists_sum_disjoint_perm_of_isOrthogonalPermutative hA
  have hτ_inj : Function.Injective τ := fun p q heq ↦ by
    by_contra hne; exact hdisj p q hne 0 (congrFun (congrArg DFunLike.coe heq) 0)
  let S : Finset (Equiv.Perm (Fin 4)) := Finset.univ.image τ
  have hcard : S.card ≤ 4 := by
    rw [Finset.card_image_of_injective _ hτ_inj, Finset.card_univ, Fintype.card_fin]
  let c : Equiv.Perm (Fin 4) → K := fun σ ↦
    if h : ∃ p : Fin 4, τ p = σ then coeff (Classical.choose h) else 0
  refine ⟨S, hcard, c, ?_⟩
  rw [Finset.sum_image (fun p _ q _ heq ↦ hτ_inj heq), hsum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hex : ∃ q : Fin 4, τ q = τ p := ⟨p, rfl⟩
  have hc : c (τ p) = coeff (Classical.choose hex) := by simp only [c, hex, ↓reduceDIte]
  rw [hc, hτ_inj (Classical.choose_spec hex)]

/-- Over any characteristic-zero field `K`, every `4 × 4` orthogonal permutative matrix lies in
`Matrix.permSpan (Fin 4) K`. -/
theorem mem_permSpan_of_isOrthogonalPermutative_fin_four {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin 4) (Fin 4) K} (hA : A.IsOrthogonalPermutative) :
    A ∈ permSpan (Fin 4) K := by
  obtain ⟨S, _, c, rfl⟩ := exists_sum_four_permMatrix_of_isOrthogonalPermutative_fin_four hA
  exact Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ (c σ) (permMatrix_mem_permSpan σ)

/-- Complex specialization: every `4 × 4` complex orthogonal permutative matrix is a linear
combination of at most four permutation matrices. -/
theorem exists_sum_four_permMatrix_of_isOrthogonalPermutative_complex
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.IsOrthogonalPermutative) :
    ∃ S : Finset (Equiv.Perm (Fin 4)), S.card ≤ 4 ∧
      ∃ c : Equiv.Perm (Fin 4) → ℂ, A = ∑ σ ∈ S, c σ • σ.permMatrix ℂ :=
  exists_sum_four_permMatrix_of_isOrthogonalPermutative_fin_four hA

/-- Complex specialization: every `4 × 4` complex orthogonal permutative matrix belongs to
`Matrix.permSpan (Fin 4) ℂ`. -/
theorem mem_permSpan_of_isOrthogonalPermutative_complex
    {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.IsOrthogonalPermutative) :
    A ∈ permSpan (Fin 4) ℂ :=
  mem_permSpan_of_isOrthogonalPermutative_fin_four hA

end PermSpanFour

/-! ### 4. Order-4 Grover matrix formula and `𝒳_1, 𝒴_1, 𝒵_1` deformation intersections -/

section GroverIntersections

variable {K : Type*} [Field K] [CharZero K]

/-- Explicit `4 × 4` entry representation of `Matrix.groverMatrix 4 K` over any characteristic-zero
field. -/
theorem groverMatrix_four_eq : groverMatrix 4 K = Matrix.of
    ![![-(1 / 2), 1 / 2, 1 / 2, 1 / 2], ![1 / 2, -(1 / 2), 1 / 2, 1 / 2],
      ![1 / 2, 1 / 2, -(1 / 2), 1 / 2], ![1 / 2, 1 / 2, 1 / 2, -(1 / 2)]] := by
  ext i j
  rcases fin_four_eq_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin_four_eq_cases j with rfl | rfl | rfl | rfl <;>
    simp only [groverMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    norm_num

/-- Over any characteristic-zero field `K`, the `4 × 4` Grover diffusion matrix lies in
`P_{(34)} 𝒳_1 ∩ P_{(24)} 𝒴_1 ∩ P_{(23)} 𝒵_1`. -/
theorem groverMatrix_four_mem_opmFourSub_translates :
    (∃ B ∈ opmFourX₁ K, groverMatrix 4 K = permFour34.permMatrix K * B) ∧
    (∃ B ∈ opmFourY₁ K, groverMatrix 4 K = permFour24.permMatrix K * B) ∧
    (∃ B ∈ opmFourZ₁ K, groverMatrix 4 K = permFour23.permMatrix K * B) := by
  have hpar : (-(1 / 2 : K)) ^ 2 + (1 / 2 : K) ^ 2 - (1 / 2 : K) = 0 := by norm_num
  refine ⟨⟨opmMatMPlus (-(1 / 2)) (1 / 2),
      (mem_opmFourX₁_iff K).mpr ⟨-(1 / 2), 1 / 2, hpar, rfl⟩, ?_⟩,
    ⟨permFour23.permMatrix K * opmMatMPlus (-(1 / 2)) (1 / 2) * permFour23.permMatrix K,
      (mem_opmFourY₁_iff K).mpr ⟨-(1 / 2), 1 / 2, hpar, rfl⟩, ?_⟩,
    ⟨permFour24.permMatrix K * opmMatMPlus (-(1 / 2)) (1 / 2) * permFour24.permMatrix K,
      (mem_opmFourZ₁_iff K).mpr ⟨-(1 / 2), 1 / 2, hpar, rfl⟩, ?_⟩⟩
  · ext i j
    rw [groverMatrix_four_eq, permMatrix_mul_apply, opmMatMPlus_eq]
    rcases fin_four_eq_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin_four_eq_cases j with rfl | rfl | rfl | rfl <;>
      simp only [permFour34_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue] <;>
      norm_num
  · ext i j
    rw [groverMatrix_four_eq, permMatrix_mul_apply, mul_permMatrix_apply, permMatrix_mul_apply,
      permFour23_symm, opmMatMPlus_eq]
    rcases fin_four_eq_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin_four_eq_cases j with rfl | rfl | rfl | rfl <;>
      simp only [permFour24_apply, permFour23_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;>
      norm_num
  · ext i j
    rw [groverMatrix_four_eq, permMatrix_mul_apply, mul_permMatrix_apply, permMatrix_mul_apply,
      permFour24_symm, opmMatMPlus_eq]
    rcases fin_four_eq_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin_four_eq_cases j with rfl | rfl | rfl | rfl <;>
      simp only [permFour23_apply, permFour24_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] <;>
      norm_num

/-- Over any characteristic-zero field `K`, the `4 × 4` Grover diffusion matrix lies in the common
intersection `opmFourX K ∩ opmFourY K ∩ opmFourZ K`. -/
theorem groverMatrix_four_mem_opmFour_inter :
    groverMatrix 4 K ∈ opmFourX K ∩ opmFourY K ∩ opmFourZ K := by
  obtain ⟨⟨BX, hBX, heqX⟩, ⟨BY, hBY, heqY⟩, ⟨BZ, hBZ, heqZ⟩⟩ :=
    groverMatrix_four_mem_opmFourSub_translates (K := K)
  refine ⟨⟨opmFourX_eq_onePlusPermThree_mul_opmFourXSub K ▸ ⟨_,
      mem_onePlusPermThree_iff_exists_perm_fix_zero.mpr ⟨permFour34, by simp, rfl⟩, 0, BX,
      (opmFourXSub_zero K).symm ▸ hBX, heqX⟩,
    opmFourY_eq_onePlusPermThree_mul_opmFourYSub K ▸ ⟨_,
      mem_onePlusPermThree_iff_exists_perm_fix_zero.mpr ⟨permFour24, by simp, rfl⟩, 0, BY,
      (opmFourYSub_zero K).symm ▸ hBY, heqY⟩⟩,
    opmFourZ_eq_onePlusPermThree_mul_opmFourZSub K ▸ ⟨_,
      mem_onePlusPermThree_iff_exists_perm_fix_zero.mpr ⟨permFour23, by simp, rfl⟩, 0, BZ,
      (opmFourZSub_zero K).symm ▸ hBZ, heqZ⟩⟩

end GroverIntersections

section GroverSpecializations

/-- Complex specialization: `Matrix.groverMatrix 4 ℂ` lies in
`P_{(34)} 𝒳_1 ∩ P_{(24)} 𝒴_1 ∩ P_{(23)} 𝒵_1`. -/
theorem groverMatrix_four_complex_mem_opmFourSub_translates :
    (∃ B ∈ opmFourX₁ ℂ, groverMatrix 4 ℂ = permFour34.permMatrix ℂ * B) ∧
    (∃ B ∈ opmFourY₁ ℂ, groverMatrix 4 ℂ = permFour24.permMatrix ℂ * B) ∧
    (∃ B ∈ opmFourZ₁ ℂ, groverMatrix 4 ℂ = permFour23.permMatrix ℂ * B) :=
  groverMatrix_four_mem_opmFourSub_translates

/-- Real specialization: `Matrix.groverMatrix 4 ℝ` lies in
`P_{(34)} 𝒳_1 ∩ P_{(24)} 𝒴_1 ∩ P_{(23)} 𝒵_1`. -/
theorem groverMatrix_four_real_mem_opmFourSub_translates :
    (∃ B ∈ opmFourX₁ ℝ, groverMatrix 4 ℝ = permFour34.permMatrix ℝ * B) ∧
    (∃ B ∈ opmFourY₁ ℝ, groverMatrix 4 ℝ = permFour24.permMatrix ℝ * B) ∧
    (∃ B ∈ opmFourZ₁ ℝ, groverMatrix 4 ℝ = permFour23.permMatrix ℝ * B) :=
  groverMatrix_four_mem_opmFourSub_translates

end GroverSpecializations

end Papers.arxiv_2303_06467
