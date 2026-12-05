module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bharat Kumar, Deepmala, and A. K. Das, "More on Projected Type Iteration Method and Linear
Complementarity Problem", arXiv:2305.05341 (arXiv:2305.05341v1),
https://arxiv.org/abs/2305.05341. Original paper copyright (c) 2023 Bharat Kumar, Deepmala,
and A. K. Das, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_05341.Convergence

/-!
# Formalization Notes: Counterexamples and Sharp Repaired Statements

This module provides compiling Lean counterexamples—constructed on genuine canonical matrix and
LCP carriers satisfying every standing and local assumption of the source—together with sharp
repaired statements for five mathematical discrepancies in `arXiv:2305.05341v1`:

1. **Lemma 2.2(3) (`\label{lem1}`, `main.tex` line 123)**: omits entrywise nonnegativity `A ≥ 0`
   in claiming `A ≤ B → ρ(A) ≤ ρ(B)`. `erratum_lemma2_2_3_counterexample` refutes this on
   symmetric nonsingular M-matrices `A = ![![1, -1], ![-1, 2]] ≤ B = ![![1, 0], ![0, 2]]`, where
   `perronRoot B ≤ 2 < (3 + √5) / 2 ≤ perronRoot A`. Repaired in
   `Preliminaries.perronRoot_le_of_isEntrywiseNonneg_of_le`.
2. **Section 3 Item 2 (`main.tex` lines 182–183, printed NPSOR formula)**: omits `α₁` before `U_A`
   and before the final `D_A` in the displayed NPSOR iteration.
   `erratum_npsor_finOne_counterexample` and `erratum_npsor_finTwo_upper_counterexample` show that
   `printedNpsorStep` fails to fix solutions of `LCP(σ, A)` even on `H₊`-matrices where `npsorStep`
   fixes them.
3. **Section 3 Item 3 & line 193 (`main.tex` lines 188–193, printed NPAOR formula & reduction)**:
   writes `(α₁ - β₁) U_A + α₁ I + D_A` in place of `(α₁ - β₁) L_A + α₁ U_A + α₁ I + α₁ D_A`,
   breaking both fixed-point equivalence (`erratum_npaor_finOne_counterexample`) and the
   `(α₁, α₁) ↦ NPSOR` specialization (`erratum_npaor_finTwo_specialization_counterexample`).
4. **Theorem 4.1 proof step (`\label{thm2}`, `main.tex` line 213)**: claims strict coordinatewise
   error decay `|ζ₊^{(η+1)} - ζ₊^*| < |ζ₊^{(η)} - ζ₊^*|` follows from `ρ(T) < 1`.
   `erratum_thm4_1_strict_decay_counterexample` refutes even weak coordinatewise decay at `η = 0` on
   a positive definite `P`-matrix `A = (1/2) • 1` with `perronRoot (iterationGainMatrix M N A) < 1`.
5. **Theorem 4.2 Case 1 proof step (`\label{thm6}`, `main.tex` line 249) & Case 2 `<`
   (`main.tex` line 222)**:
   * `erratum_thm4_2_case1_factor_two_counterexample` refutes the spurious factor `2` in
     `T v ≤ (I - 2 Q⁻¹ (⟨A⟩ + 2I - D_A - |B|)) v` on a genuine Case 1 `H₊`-matrix witness.
   * `erratum_thm4_2_case2_entrywise_lt_vacuous` proves that literal entrywise `<` in `D_A < I`
     under Section 2 (`line 94`) fails off-diagonally for every `n ≥ 2`.

## Main declarations

* `Papers.arxiv_2305_05341.erratum_lemma2_2_3_counterexample`
* `Papers.arxiv_2305_05341.printedNpsorStep`,
  `Papers.arxiv_2305_05341.erratum_npsor_finOne_counterexample`,
  `Papers.arxiv_2305_05341.erratum_npsor_finTwo_upper_counterexample`.
* `Papers.arxiv_2305_05341.printedNpaorStep`,
  `Papers.arxiv_2305_05341.erratum_npaor_finOne_counterexample`,
  `Papers.arxiv_2305_05341.erratum_npaor_finTwo_specialization_counterexample`.
* `Papers.arxiv_2305_05341.erratum_thm4_1_strict_decay_counterexample`.
* `Papers.arxiv_2305_05341.erratum_thm4_2_case1_factor_two_counterexample`,
  `Papers.arxiv_2305_05341.erratum_thm4_2_case2_entrywise_lt_vacuous`.

## Source correspondence

Corresponds to the five compiled-source discrepancies identified in `main.tex`
(`main.tex`, `arXiv:2305.05341v1`): lines 123, 182–183, 188–193,
213, 222, and 249.

## Formalization Notes

Each item above is accompanied by its compiling counterexample and cross-referenced to the sharp
repaired declaration in `Preliminaries.lean`, `Method.lean`, or `Convergence.lean`.
-/

public section

namespace Papers.arxiv_2305_05341

open Matrix Complementarity
open scoped ENNReal

private lemma isNonsingularMMatrix_finTwo_of_diagDom
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hZ : A.IsZMatrix) (hdom : A.IsStrictlyRowDiagDominant)
    (hdiag : ∀ i, 0 < A i i) : A.IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hZ, isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hdom hdiag⟩

/-! ### 1. Lemma 2.2(3) (`\label{lem1}`, line 123): missing entrywise nonnegativity -/

section Lemma223Erratum

/-- Counterexample showing that entrywise domination `A ≤ B` fails to imply
`perronRoot A ≤ perronRoot B` (or `spectralRadius` monotonicity) without entrywise
nonnegativity of `A`, even when both `A` and `B` are `2 × 2` symmetric nonsingular `M`-matrices.
-/
theorem erratum_lemma2_2_3_counterexample :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ A.IsNonsingularMMatrix ∧ B.IsSymm ∧ B.IsNonsingularMMatrix ∧
      (∀ i j, A i j ≤ B i j) ∧
      perronRoot B < perronRoot A ∧
      spectralRadius ℂ (B.map Complex.ofReal) < spectralRadius ℂ (A.map Complex.ofReal) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![-1, 2]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 2]]
  have hAsymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hBsymm : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hAZ : A.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hBZ : B.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [B]
  have hA_posdef : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hAsymm fun x hx ↦ ?_
    have hsum : star x ⬝ᵥ A *ᵥ x = (x 0 - x 1) ^ 2 + x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial, A,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hsum]
    have hnot : x 0 - x 1 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp <;> linarith [h.1, h.2]
    rcases hnot with h01 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr h01) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr h1)
  have hAM : A.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hAZ, isPMatrix_of_posDef hA_posdef⟩
  have hBM : B.IsNonsingularMMatrix :=
    isNonsingularMMatrix_finTwo_of_diagDom hBZ
      (fun i ↦ by fin_cases i <;> simp [B, offDiagRowSum_def, Fin.sum_univ_two])
      fun i ↦ by fin_cases i <;> norm_num [B]
  have hAleB : ∀ i j, A i j ≤ B i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A, B]
  have hB_nn : B.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [B]
  have hB_le : perronRoot B ≤ 2 :=
    perronRoot_le_of_pos_mulVec_le hB_nn (fun _ ↦ zero_lt_one) two_pos fun i ↦ by
      fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let r : ℝ := (3 + Real.sqrt 5) / 2
  let v : Fin 2 → ℝ := ![1, -(1 + Real.sqrt 5) / 2]
  have hv_ne : (fun i ↦ (v i : ℂ)) ≠ 0 := by
    intro h0
    have h0' := congrArg Complex.re (congrFun h0 0)
    simp [v] at h0'
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hAv_real : A *ᵥ v = r • v := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, v, r]
    · ring
    · nlinarith [hsq5]
  have hAv_complex : (A.map Complex.ofReal) *ᵥ (fun i ↦ (v i : ℂ)) =
      (r : ℂ) • (fun i ↦ (v i : ℂ)) := by
    ext i
    have hi := congrArg Complex.ofReal (congrFun hAv_real i)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
  have hmem : (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hv_ne, hAv_complex⟩
  have hrad_ge : (‖(r : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le (r : ℂ) hmem le_rfl
  have hr_pos : 0 < r := by positivity
  have hA_ge : r ≤ perronRoot A := by
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] at hrad_ge
    exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)).mp hrad_ge
  have hr_gt : (2 : ℝ) < r := by
    have hsqrt_gt : (2 : ℝ) < Real.sqrt 5 := by
      have : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [hsq5]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    dsimp only [r]
    linarith
  have hρ_lt : perronRoot B < perronRoot A := lt_of_le_of_lt hB_le (lt_of_lt_of_le hr_gt hA_ge)
  have hspec_lt : spectralRadius ℂ (B.map Complex.ofReal) <
      spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot,
      ← spectralRadius_map_ofReal_eq_ofReal_perronRoot]
    exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (perronRoot_nonneg B) hρ_lt) |>.mpr hρ_lt
  exact ⟨A, B, hAsymm, hAM, hBsymm, hBM, hAleB, hρ_lt, hspec_lt⟩

/-- Sharp spectral-radius monotonicity: adding `A.IsEntrywiseNonneg` to `∀ i j, A i j ≤ B i j`
yields `perronRoot A ≤ perronRoot B`. -/
theorem erratum_lemma2_2_3_repaired {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) (hAB : ∀ i j, A i j ≤ B i j) : perronRoot A ≤ perronRoot B :=
  perronRoot_le_of_isEntrywiseNonneg_of_le hA hAB

end Lemma223Erratum

/-! ### 2. Section 3 Items 2 & 3 (`lines 182–193`): printed NPSOR and NPAOR displays -/

section RelaxationErrata

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Unscaled variant of the projected SOR step omitting `α₁` before `A.strictUpperNegPart` and
before the final `A.diagPart`. -/
noncomputable def printedNpsorStep (A : Matrix ι ι ℝ) (σ : ι → ℝ) (α₁ : ℝ) (x : ι → ℝ) :
    ι → ℝ :=
  (A.diagPart - α₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart))⁻¹ *ᵥ
    (((1 - α₁) • A.diagPart + A.strictUpperNegPart + α₁ • 1 + A.diagPart) *ᵥ x +
      α₁ • |((A - 1) *ᵥ x + σ)| - α₁ • σ)

/-- Definitional expansion of `printedNpsorStep`. -/
theorem printedNpsorStep_def (A : Matrix ι ι ℝ) (σ : ι → ℝ) (α₁ : ℝ) (x : ι → ℝ) :
    printedNpsorStep A σ α₁ x =
      (A.diagPart - α₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart))⁻¹ *ᵥ
        (((1 - α₁) • A.diagPart + A.strictUpperNegPart + α₁ • 1 + A.diagPart) *ᵥ x +
          α₁ • |((A - 1) *ᵥ x + σ)| - α₁ • σ) := by
  rfl

/-- Unscaled variant of the projected AOR step writing `(α₁ - β₁) U_A + α₁ I + D_A` in place of
`(α₁ - β₁) L_A + α₁ U_A + α₁ I + α₁ D_A`. -/
noncomputable def printedNpaorStep (A : Matrix ι ι ℝ) (σ : ι → ℝ) (α₁ β₁ : ℝ) (x : ι → ℝ) :
    ι → ℝ :=
  (A.diagPart - β₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart))⁻¹ *ᵥ
    (((1 - α₁) • A.diagPart + (α₁ - β₁) • A.strictUpperNegPart + α₁ • 1 + A.diagPart) *ᵥ x +
      α₁ • |((A - 1) *ᵥ x + σ)| - α₁ • σ)

/-- Definitional expansion of `printedNpaorStep`. -/
theorem printedNpaorStep_def (A : Matrix ι ι ℝ) (σ : ι → ℝ) (α₁ β₁ : ℝ) (x : ι → ℝ) :
    printedNpaorStep A σ α₁ β₁ x =
      (A.diagPart - β₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart))⁻¹ *ᵥ
        (((1 - α₁) • A.diagPart + (α₁ - β₁) • A.strictUpperNegPart + α₁ • 1 + A.diagPart) *ᵥ
          x + α₁ • |((A - 1) *ᵥ x + σ)| - α₁ • σ) := by
  rfl

/-- Counterexample on `Fin 1`: for `A = 1` (a symmetric nonsingular `M`-, `H₊`-, and `P`-matrix),
`σ = -1`, `α₁ = 2`, the unique LCP solution `lamStar = ![1]` is fixed by `npsorStep` yet not by
`printedNpsorStep` (`6/7 ≠ 1`). -/
theorem erratum_npsor_finOne_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (σ lamStar : Fin 1 → ℝ) (α₁ : ℝ),
      A.IsHPlusMatrix ∧ A.IsNonsingularMMatrix ∧ 0 < α₁ ∧
      IsLCPSolution A σ lamStar ∧
      lamStar = npsorStep A σ α₁ lamStar ∧
      lamStar ≠ printedNpsorStep A σ α₁ lamStar := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let σ : Fin 1 → ℝ := fun _ ↦ -1
  let lamStar : Fin 1 → ℝ := fun _ ↦ 1
  let α₁ : ℝ := 2
  have hAM : A.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨isZMatrix_diagonal _, isPMatrix_one⟩
  have hsol : IsLCPSolution A σ lamStar := by
    rw [isLCPSolution_iff]
    refine ⟨fun _ ↦ zero_le_one, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      simp [A, σ, lamStar]
  have hD : A.diagPart = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp [A]
  have hL : A.strictLowerNegPart = 0 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp
  have hU : A.strictUpperNegPart = 0 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp
  have hQ : (A.diagPart - α₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart)) =
      (7 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hD, hL]
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp [α₁]
    norm_num
  have hQinv : (A.diagPart - α₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart))⁻¹ =
      ((7 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hQ]
    exact Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (by norm_num), one_smul, Matrix.one_mul])
  have hfix : lamStar = npsorStep A σ α₁ lamStar := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [npsorStep_def, hQinv, hD, hU]
    simp [A, σ, lamStar, α₁, Matrix.mulVec, dotProduct]
    norm_num
  have hneq : lamStar ≠ printedNpsorStep A σ α₁ lamStar := by
    intro h
    have h0 := congrFun h 0
    rw [printedNpsorStep_def, hQinv, hD, hU] at h0
    simp [A, σ, lamStar, α₁, Matrix.mulVec, dotProduct] at h0
    norm_num at h0
  exact ⟨A, σ, lamStar, α₁, hAM.isHPlusMatrix, hAM, by norm_num, hsol, hfix, hneq⟩

/-- Upper-triangular `2 × 2` counterexample isolating the missing `α₁` coefficient on `U_A` in
`printedNpsorStep`: for `A = ![![1, -1], ![0, 1]]`, `σ = ![0, -1]`, `α₁ = 2`, `lamStar = ![1, 1]`
solves `LCP(σ, A)` and fixes `npsorStep`, yet `printedNpsorStep` fails at coordinate `0`. -/
theorem erratum_npsor_finTwo_upper_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (σ lamStar : Fin 2 → ℝ) (α₁ : ℝ),
      A.IsHPlusMatrix ∧ A.IsNonsingularMMatrix ∧ 0 < α₁ ∧
      IsLCPSolution A σ lamStar ∧
      lamStar = npsorStep A σ α₁ lamStar ∧
      lamStar ≠ printedNpsorStep A σ α₁ lamStar := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![0, 1]]
  let σ : Fin 2 → ℝ := ![0, -1]
  let lamStar : Fin 2 → ℝ := ![1, 1]
  let α₁ : ℝ := 2
  have hAZ : A.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hAP : A.IsPMatrix := by
    rw [isPMatrix_iff]
    intro s _
    rw [principalMinor_def]
    have htri : (A.submatrix (Subtype.val : s → Fin 2) Subtype.val).IsUpperTriangular := by
      rintro ⟨r, _⟩ ⟨c, _⟩ hrc
      have hlt : c < r := Subtype.coe_lt_coe.mpr hrc
      fin_cases r <;> fin_cases c <;> simp_all [A]
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_pos fun ⟨r, _⟩ _ ↦ by
      fin_cases r <;> simp [A]
  have hAM : A.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hAZ, hAP⟩
  have hsol : IsLCPSolution A σ lamStar := by
    rw [isLCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [lamStar],
      fun i ↦ by fin_cases i <;> simp [A, σ, lamStar],
      fun i ↦ by fin_cases i <;> simp [A, σ, lamStar]⟩
  have hD : A.diagPart = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hL : A.strictLowerNegPart = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hU : A.strictUpperNegPart = Matrix.of ![![(0 : ℝ), 1], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hQ : (A.diagPart - α₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart)) =
      (7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hD, hL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [α₁] <;> norm_num
  have hQinv : (A.diagPart - α₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart))⁻¹ =
      ((7 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hQ]
    exact Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (by norm_num), one_smul, Matrix.one_mul])
  have hAm1 : (A - 1) *ᵥ lamStar + σ = ![-1, -1] := by
    ext i
    fin_cases i <;> simp [A, lamStar, σ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfix : lamStar = npsorStep A σ α₁ lamStar := by
    ext i
    rw [npsorStep_def, hQinv, hD, hU, hAm1]
    fin_cases i <;>
      simp [σ, lamStar, α₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hneq : lamStar ≠ printedNpsorStep A σ α₁ lamStar := by
    intro h
    have h0 := congrFun h 0
    rw [printedNpsorStep_def, hQinv, hD, hU, hAm1] at h0
    simp [σ, lamStar, α₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0
  exact ⟨A, σ, lamStar, α₁, hAM.isHPlusMatrix, hAM, by norm_num, hsol, hfix, hneq⟩

/-- Counterexample on `Fin 1`: for `A = 1`, `σ = -1`, `α₁ = β₁ = 2`, the unique LCP solution
`lamStar = ![1]` fixes `npaorStep` yet fails `printedNpaorStep` (`6/7 ≠ 1`). -/
theorem erratum_npaor_finOne_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (σ lamStar : Fin 1 → ℝ) (α₁ β₁ : ℝ),
      A.IsHPlusMatrix ∧ A.IsNonsingularMMatrix ∧ 0 < α₁ ∧ 0 < β₁ ∧
      IsLCPSolution A σ lamStar ∧
      lamStar = npaorStep A σ α₁ β₁ lamStar ∧
      lamStar ≠ printedNpaorStep A σ α₁ β₁ lamStar := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let σ : Fin 1 → ℝ := fun _ ↦ -1
  let lamStar : Fin 1 → ℝ := fun _ ↦ 1
  let α₁ : ℝ := 2
  let β₁ : ℝ := 2
  have hAM : A.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨isZMatrix_diagonal _, isPMatrix_one⟩
  have hsol : IsLCPSolution A σ lamStar := by
    rw [isLCPSolution_iff]
    refine ⟨fun _ ↦ zero_le_one, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      simp [A, σ, lamStar]
  have hD : A.diagPart = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp [A]
  have hL : A.strictLowerNegPart = 0 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp
  have hU : A.strictUpperNegPart = 0 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp
  have hQ : (A.diagPart - β₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart)) =
      (7 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hD, hL]
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp [α₁]
    norm_num
  have hQinv : (A.diagPart - β₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart))⁻¹ =
      ((7 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hQ]
    exact Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (by norm_num), one_smul, Matrix.one_mul])
  have hfix : lamStar = npaorStep A σ α₁ β₁ lamStar := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [npaorStep_def, hQinv, hD, hL, hU]
    simp [A, σ, lamStar, α₁, β₁, Matrix.mulVec, dotProduct]
    norm_num
  have hneq : lamStar ≠ printedNpaorStep A σ α₁ β₁ lamStar := by
    intro h
    have h0 := congrFun h 0
    rw [printedNpaorStep_def, hQinv, hD, hU] at h0
    simp [A, σ, lamStar, α₁, β₁, Matrix.mulVec, dotProduct] at h0
    norm_num at h0
  exact ⟨A, σ, lamStar, α₁, β₁, hAM.isHPlusMatrix, hAM, by norm_num, by norm_num,
    hsol, hfix, hneq⟩

/-- Counterexample showing `printedNpaorStep` breaks the `(α₁, α₁)` specialization to
`printedNpsorStep`: on `Fin 2`, `A = ![![1, -1], ![0, 1]]`, `σ = ![0, -1]`, `lamStar = ![1, 1]`,
at `α₁ = 2` the repaired `npaorStep A σ 2 2` equals `npsorStep A σ 2`, whereas
`printedNpaorStep A σ 2 2 ≠ printedNpsorStep A σ 2`. -/
theorem erratum_npaor_finTwo_specialization_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (σ lamStar : Fin 2 → ℝ) (α₁ : ℝ),
      A.IsHPlusMatrix ∧ IsLCPSolution A σ lamStar ∧
      npaorStep A σ α₁ α₁ lamStar = npsorStep A σ α₁ lamStar ∧
      printedNpaorStep A σ α₁ α₁ lamStar ≠ printedNpsorStep A σ α₁ lamStar := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![0, 1]]
  let σ : Fin 2 → ℝ := ![0, -1]
  let lamStar : Fin 2 → ℝ := ![1, 1]
  let α₁ : ℝ := 2
  have hAZ : A.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hAP : A.IsPMatrix := by
    rw [isPMatrix_iff]
    intro s _
    rw [principalMinor_def]
    have htri : (A.submatrix (Subtype.val : s → Fin 2) Subtype.val).IsUpperTriangular := by
      rintro ⟨r, _⟩ ⟨c, _⟩ hrc
      have hlt : c < r := Subtype.coe_lt_coe.mpr hrc
      fin_cases r <;> fin_cases c <;> simp_all [A]
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_pos fun ⟨r, _⟩ _ ↦ by
      fin_cases r <;> simp [A]
  have hHp : A.IsHPlusMatrix :=
    (isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hAZ, hAP⟩).isHPlusMatrix
  have hsol : IsLCPSolution A σ lamStar := by
    rw [isLCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [lamStar],
      fun i ↦ by fin_cases i <;> simp [A, σ, lamStar],
      fun i ↦ by fin_cases i <;> simp [A, σ, lamStar]⟩
  have hD : A.diagPart = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hL : A.strictLowerNegPart = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hU : A.strictUpperNegPart = Matrix.of ![![(0 : ℝ), 1], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hQ : (A.diagPart - α₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart)) =
      (7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hD, hL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [α₁] <;> norm_num
  have hQinv : (A.diagPart - α₁ • A.strictLowerNegPart + α₁ • ((2 : ℝ) • 1 + A.diagPart))⁻¹ =
      ((7 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hQ]
    exact Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (by norm_num), one_smul, Matrix.one_mul])
  have hAm1 : (A - 1) *ᵥ lamStar + σ = ![-1, -1] := by
    ext i
    fin_cases i <;> simp [A, lamStar, σ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hneq : printedNpaorStep A σ α₁ α₁ lamStar ≠ printedNpsorStep A σ α₁ lamStar := by
    intro h
    have h0 := congrFun h 0
    rw [printedNpaorStep_def, printedNpsorStep_def, hQinv, hD, hU, hAm1] at h0
    simp [σ, lamStar, α₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  exact ⟨A, σ, lamStar, α₁, hHp, hsol, npaorStep_self_eq_npsorStep A σ α₁ lamStar, hneq⟩

end RelaxationErrata

/-! ### 3. Theorem 4.1 (`\label{thm2}`, line 213) and Theorem 4.2 (`\label{thm6}`,
lines 222, 249) -/

section ConvergenceErrata

/-- Counterexample showing `perronRoot (iterationGainMatrix M N A) < 1` does not imply
one-step strict coordinatewise error decay `|ζ₊^{(η+1)} - ζStar| < |ζ₊^{(η)} - ζStar|`: on
`Fin 2`, with positive definite `P`-matrix `A = (1 / 2) • 1`, `M = ![![1 / 2, 4], ![0, 1 / 2]]`,
`N = ![![0, 4], ![0, 0]]`, `σ = 0`, `ζStar = 0`, and `ζ₀ = ![1, 1]`, coordinate `0` of the error
strictly increases from `1` to `10 / 9` at `η = 1`. -/
theorem erratum_thm4_1_strict_decay_counterexample :
    ∃ (A M N : Matrix (Fin 2) (Fin 2) ℝ) (σ ζStar ζ₀ : Fin 2 → ℝ),
      A.IsPMatrix ∧
      A = (M + 1 + A.diagPart) - (N + 1 + A.diagPart) ∧
      IsUnit (M + (2 : ℝ) • 1 + A.diagPart) ∧
      IsLCPSolution A σ ζStar ∧
      ζStar = projectedStep M N A σ ζStar ∧
      perronRoot (iterationGainMatrix M N A) < 1 ∧
      |methodSeq M N A σ ζ₀ 0 - ζStar| 0 < |methodSeq M N A σ ζ₀ 1 - ζStar| 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 4], ![0, 1 / 2]]
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 4], ![0, 0]]
  let σ : Fin 2 → ℝ := 0
  let ζStar : Fin 2 → ℝ := 0
  let ζ₀ : Fin 2 → ℝ := ![1, 1]
  have hAP : A.IsPMatrix := isPMatrix_one.smul (by norm_num)
  have hsplit : A = (M + 1 + A.diagPart) - (N + 1 + A.diagPart) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, M, N]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := M + (2 : ℝ) • 1 + A.diagPart
  have hQ : Q = Matrix.of ![![(3 : ℝ), 4], ![0, 3]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, A, M] <;> norm_num
  let Qinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 3 : ℝ), -4 / 9], ![0, 1 / 3]]
  have hQ_mul : Q * Qinv = 1 := by
    rw [hQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Qinv, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hunit : IsUnit Q := isUnit_iff_exists_inv.mpr ⟨Qinv, hQ_mul⟩
  have hQinv_eq : Q⁻¹ = Qinv := Matrix.inv_eq_right_inv hQ_mul
  have hsol : IsLCPSolution A σ ζStar := by
    rw [isLCPSolution_iff]
    refine ⟨fun _ ↦ le_rfl, fun i ↦ by simp [σ, ζStar], fun i ↦ by simp [σ, ζStar]⟩
  have hfix : ζStar = projectedStep M N A σ ζStar :=
    (isLCPSolution_iff_eq_projectedStep hsplit hunit σ ζStar).mp hsol
  have hρ : perronRoot (iterationGainMatrix M N A) < 1 := by
    let v : Fin 2 → ℝ := ![1, 1 / 10]
    refine perronRoot_lt_one_of_pos_mulVec_lt (v := v)
      (iterationGainMatrix_isEntrywiseNonneg M N A)
      (fun i ↦ by fin_cases i <;> norm_num [v]) fun i ↦ ?_
    have hT_eq : iterationGainMatrix M N A =
        Matrix.of ![![(2 / 3 : ℝ), 20 / 9], ![0, 2 / 3]] := by
      rw [iterationGainMatrix_def]
      change Q⁻¹.entrywiseAbs * ((N + 1 + A.diagPart).entrywiseAbs + (A - 1).entrywiseAbs) = _
      rw [hQinv_eq]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Qinv, A, N, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hT_eq]
    fin_cases i <;>
      simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have h0_val : |methodSeq M N A σ ζ₀ 0 - ζStar| 0 = 1 := by
    simp [methodSeq_zero, posPart_apply, ζ₀, ζStar]
  have h1_val : |methodSeq M N A σ ζ₀ 1 - ζStar| 0 = 10 / 9 := by
    rw [methodSeq_succ, methodSeq_zero, projectedStep_def]
    change |Q⁻¹ *ᵥ ((N + 1 + A.diagPart) *ᵥ posPart ζ₀ +
      |((A - 1) *ᵥ posPart ζ₀ + σ)| - σ) - ζStar| 0 = 10 / 9
    rw [hQinv_eq]
    simp [Qinv, A, N, σ, ζStar, ζ₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hinc : |methodSeq M N A σ ζ₀ 0 - ζStar| 0 < |methodSeq M N A σ ζ₀ 1 - ζStar| 0 := by
    rw [h0_val, h1_val]
    norm_num
  exact ⟨A, M, N, σ, ζStar, ζ₀, hAP, hsplit, hunit, hsol, hfix, hρ, hinc⟩

/-- Counterexample showing that inserting factor `2` before `(⟨M⟩ + 2I + D_A)⁻¹` in the
`1 ≤ A.diagPart` gain-matrix estimate fails: for `A = 2 • 1`, `M = 2 • 1`, `N = 0` on `Fin 2`,
every `H₊`-splitting hypothesis holds and `v = ![1, 1] > 0` satisfies
`(⟨A⟩ + 2I - D_A - |B|) *ᵥ v > 0`, yet `((1 - 2 (Q⁻¹ * C₁)) *ᵥ v) 0 = 1 / 3 < 2 / 3 = (T *ᵥ v) 0`.
-/
theorem erratum_thm4_2_case1_factor_two_counterexample :
    ∃ (A M N : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      let C₁ := A.comparisonMatrix + (2 : ℝ) • 1 - A.diagPart -
        (A.strictLowerNegPart + A.strictUpperNegPart).entrywiseAbs
      let Q := M.comparisonMatrix + (2 : ℝ) • 1 + A.diagPart
      A.IsHPlusMatrix ∧
      A.IsHCompatibleSplitting M N ∧
      A.IsHCompatibleSplitting (M + 1 + A.diagPart) (N + 1 + A.diagPart) ∧
      (∀ i j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j ≤ A.diagPart i j) ∧
      C₁.IsNonsingularMMatrix ∧
      (∀ i, 0 < v i) ∧
      (∀ i, 0 < (C₁ *ᵥ v) i) ∧
      ((1 - (2 : ℝ) • (Q⁻¹ * C₁)) *ᵥ v) 0 < (iterationGainMatrix M N A *ᵥ v) 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let M : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let N : Matrix (Fin 2) (Fin 2) ℝ := 0
  let v : Fin 2 → ℝ := fun _ ↦ 1
  have hAZ : A.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    simp [A, hij]
  have hAM : A.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hAZ, isPMatrix_one.smul two_pos⟩
  have hHp : A.IsHPlusMatrix := hAM.isHPlusMatrix
  have hcompat₁ : A.IsHCompatibleSplitting M N := by
    refine ⟨by simp [A, M, N], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, M, N]
  have hcompat₂ : A.IsHCompatibleSplitting (M + 1 + A.diagPart) (N + 1 + A.diagPart) := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A, M, N], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, M, N] <;> norm_num
  have hDge : ∀ i j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j ≤ A.diagPart i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  let C₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    A.comparisonMatrix + (2 : ℝ) • 1 - A.diagPart -
      (A.strictLowerNegPart + A.strictUpperNegPart).entrywiseAbs
  have hC₁_eq : C₁ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C₁, A]
  have hC₁M : C₁.IsNonsingularMMatrix := hC₁_eq ▸ hAM
  have hCv : ∀ i, 0 < (C₁ *ᵥ v) i := fun i ↦ by
    rw [hC₁_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [v]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := M.comparisonMatrix + (2 : ℝ) • 1 + A.diagPart
  have hQ_eq : Q = (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, A, M] <;> norm_num
  have hQinv : Q⁻¹ = ((6 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hQ_eq]
    exact Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (by norm_num), one_smul, Matrix.one_mul])
  have hM2_eq : M + (2 : ℝ) • 1 + A.diagPart = (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, M] <;> norm_num
  have hM2_inv : (M + (2 : ℝ) • 1 + A.diagPart)⁻¹ =
      ((6 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hM2_eq]
    exact Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (by norm_num), one_smul, Matrix.one_mul])
  have hT_v : (iterationGainMatrix M N A *ᵥ v) 0 = 2 / 3 := by
    rw [iterationGainMatrix_def, hM2_inv]
    simp [A, N, v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hR_v : ((1 - (2 : ℝ) • (Q⁻¹ * C₁)) *ᵥ v) 0 = 1 / 3 := by
    rw [hQinv, hC₁_eq, smul_mul_smul_comm, Matrix.one_mul]
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  refine ⟨A, M, N, v, hHp, hcompat₁, hcompat₂, hDge, hC₁M, fun _ ↦ zero_lt_one, hCv, ?_⟩
  rw [hT_v, hR_v]
  norm_num

/-- Off-diagonal vacuity of literal entrywise strict inequality `A.diagPart < 1`: for every index
type with at least two distinct elements, `∀ i j, A.diagPart i j < (1 : Matrix ι ι ℝ) i j` is
false off-diagonally (`0 < 0`). -/
theorem erratum_thm4_2_case2_entrywise_lt_vacuous {ι : Type*} [DecidableEq ι] [Nontrivial ι]
    (A : Matrix ι ι ℝ) : ¬ (∀ i j, A.diagPart i j < (1 : Matrix ι ι ℝ) i j) := by
  intro h
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hij' := h i j
  rw [diagPart_apply_ne A hij, Matrix.one_apply_ne hij] at hij'
  exact lt_irrefl 0 hij'

end ConvergenceErrata

end Papers.arxiv_2305_05341
