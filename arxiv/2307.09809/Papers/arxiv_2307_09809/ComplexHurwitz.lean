module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pavel Khrapov and Nikita Volkov, "Comparative analysis of Jacobi and Gauss-Seidel iterative
methods", arXiv:2307.09809, https://arxiv.org/abs/2307.09809. Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.BilharzStability.Basic
public import PaperLib.Analysis.Complex.BilharzStability.HurwitzMatrix
public import Papers.arxiv_2307_09809.ThreeUnknownsJacobi

/-!
# General Complex Bilharz–Hurwitz Convergence Criteria (`arXiv:2307.09809`)

This module formalizes Section 5 (`\label{GenCase}`, Eqs. (48)–(49) and lines 615–742) of Pavel
Khrapov and Nikita Volkov, *Comparative analysis of Jacobi and Gauss-Seidel iterative methods*
(`arXiv:2307.09809`):

1. **General Bilharz criteria for Jacobi and Gauss–Seidel (Eqs. (48)–(49), line 741)**:
   equivalences between `ConvergesJacobi A`, `ConvergesGaussSeidel A`, open unit-disk stability of
   `jacobiDetPoly A` and `gaussSeidelReducedPoly A`, and positivity of all leading even-order
   Bilharz–Hurwitz determinants (`2n × 2n` for Jacobi vs. `2(n - 1) × 2(n - 1)` for reduced
   Gauss–Seidel), together with the even/odd parity splitting formulas `g̃ = (-1)^m g`,
   `h̃ = (-1)^{m-1} h` (`n = 2m`) and `g̃ = (-1)^m h`, `h̃ = (-1)^m g` (`n = 2m + 1`).
2. **Cubic Jacobi Bilharz–Hurwitz verification (lines 686–733)**:
   explicit Cayley–Möbius cubic `k(z) = (1 + p + q) z^3 + (3 - p - 3 q) z^2 + (3 - p + 3 q) z +
   (1 + p - q)`, monic normalization `k̃(z)`, imaginary-axis splitting `g(w)`, `h(w)` and
   `g̃(w) = -h(w)`, `h̃(w) = -g(w)`, and entry-by-entry identification of the `6 × 6`
   Bilharz–Hurwitz matrix with Section 5's matrix (lines 725–732).
3. **Real cubic specialization (line 734)**:
   explicit closed-form evaluations of the `2 × 2`, `4 × 4`, and `6 × 6` Bilharz–Hurwitz minors when
   `p, q ∈ ℝ`, proving equivalence between positivity of all three even-order minors (with
   `1 + p + q ≠ 0`) and the Section 4.1 convergence inequalities (Eq. `(34)`).

## Main declarations

- `Papers.arxiv_2307_09809.jacobiDetPoly_isComplexUnitDiskStable_iff`,
  `Papers.arxiv_2307_09809.convergesJacobi_iff_bilharzHurwitzDet_pos`,
  `Papers.arxiv_2307_09809.gaussSeidelReducedPoly_isComplexUnitDiskStable_iff`,
  `Papers.arxiv_2307_09809.convergesGaussSeidel_iff_bilharzHurwitzDet_pos`,
  `Papers.arxiv_2307_09809.cayley_bilharzPoly_even`,
  `Papers.arxiv_2307_09809.cayley_bilharzPoly_odd`.
- `Papers.arxiv_2307_09809.cayley_cubicDepressed`,
  `Papers.arxiv_2307_09809.monic_cayley_cubicDepressed`,
  `Papers.arxiv_2307_09809.cubicDepressed_bilharzPoly_eq`,
  `Papers.arxiv_2307_09809.bilharzHurwitzMatrix_cubicDepressed_apply`.
- `Papers.arxiv_2307_09809.bilharzHurwitzDet_cubicDepressed_real_minors`,
  `Papers.arxiv_2307_09809.bilharzHurwitzDet_cubicDepressed_real_iff_jacobi_region`.

## Source correspondence

Coverage in `KhrapovVolkovComparativeAnalysis.tex`
(`arXiv:2307.09809`):
- Section 5 (`\label{GenCase}`, lines 615–742):
  - `\label{48}`–`\label{49}` and general Bilharz criterion (lines 617–685):
    `Papers.arxiv_2307_09809.jacobiDetPoly_isComplexUnitDiskStable_iff`,
    `Papers.arxiv_2307_09809.convergesJacobi_iff_bilharzHurwitzDet_pos`,
    `Papers.arxiv_2307_09809.cayley_bilharzPoly_even`,
    `Papers.arxiv_2307_09809.cayley_bilharzPoly_odd`.
  - Cubic `f(λ) = λ³ + p λ + q` Cayley–Möbius expansion, `g̃`, `h̃`, and `6 × 6` Hurwitz matrix
    (lines 686–733): `Papers.arxiv_2307_09809.cayley_cubicDepressed`,
    `Papers.arxiv_2307_09809.monic_cayley_cubicDepressed`,
    `Papers.arxiv_2307_09809.cubicDepressed_bilharzPoly_eq`,
    `Papers.arxiv_2307_09809.bilharzHurwitzMatrix_cubicDepressed_apply`.
  - Real `p, q ∈ ℝ` minor positivity vs. Eq. `(34)` (line 734):
    `Papers.arxiv_2307_09809.bilharzHurwitzDet_cubicDepressed_real_minors`,
    `Papers.arxiv_2307_09809.bilharzHurwitzDet_cubicDepressed_real_iff_jacobi_region`.
  - General Gauss–Seidel Bilharz degree reduction `n - 1` (line 741):
    `Papers.arxiv_2307_09809.gaussSeidelReducedPoly_isComplexUnitDiskStable_iff`,
    `Papers.arxiv_2307_09809.convergesGaussSeidel_iff_bilharzHurwitzDet_pos`.

## Formalization Notes

None.
-/

public section

open Matrix Polynomial

namespace Papers.arxiv_2307_09809

/-! ### 1. General Bilharz–Hurwitz Criteria for Jacobi and Gauss–Seidel (Eqs. (48)–(49)) -/

/-- When every diagonal entry of `A : Matrix (Fin n) (Fin n) ℂ` is nonzero, Jacobi convergence
holds if and only if `jacobiDetPoly A` is complex open unit-disk stable. -/
theorem jacobiDetPoly_isComplexUnitDiskStable_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    ConvergesJacobi A ↔ (jacobiDetPoly A).IsComplexUnitDiskStable := by
  constructor
  · intro hJ
    exact isComplexUnitDiskStable_iff.mpr ⟨jacobiDetPoly_ne_zero hdiag,
      (convergesJacobi_iff_jacobiDetPoly_roots hJ.det_ne_zero hdiag).mp hJ⟩
  · intro hstab
    have hdet : A.det ≠ 0 := by
      rw [← jacobiDetPoly_eval_one A]
      exact hstab.eval_one_ne_zero
    exact (convergesJacobi_iff_jacobiDetPoly_roots hdet hdiag).mpr
      fun _ hz ↦ hstab.norm_lt_one hz

/-- **General Jacobi Bilharz–Hurwitz criterion (Eqs. `(48)`–`(49)`, lines 618–685)**: for
`A : Matrix (Fin n) (Fin n) ℂ` with `∀ i, A i i ≠ 0`, `ConvergesJacobi A` holds iff `A.det ≠ 0`
and all `n` even-order Bilharz–Hurwitz determinants of order `2 * n` attached to the normalized
Cayley–Möbius transform of `jacobiDetPoly A` are strictly positive. -/
theorem convergesJacobi_iff_bilharzHurwitzDet_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    ConvergesJacobi A ↔
      A.det ≠ 0 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n →
          0 < bilharzHurwitzDet
            (bilharzMainPoly n
              (C A.det⁻¹ * cayleyHalfPlaneTransform n (jacobiDetPoly A)))
            (bilharzAuxPoly n
              (C A.det⁻¹ * cayleyHalfPlaneTransform n (jacobiDetPoly A))) n k := by
  rw [jacobiDetPoly_isComplexUnitDiskStable_iff hdiag,
    isComplexUnitDiskStable_iff_bilharzHurwitzDet_pos (jacobiDetPoly_natDegree_eq hdiag),
    jacobiDetPoly_eval_one]

/-- When every diagonal entry of `A : Matrix (Fin n) (Fin n) ℂ` is nonzero, Gauss–Seidel
convergence holds if and only if `gaussSeidelReducedPoly A` is complex open unit-disk stable. -/
theorem gaussSeidelReducedPoly_isComplexUnitDiskStable_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    ConvergesGaussSeidel A ↔ (gaussSeidelReducedPoly A).IsComplexUnitDiskStable := by
  constructor
  · intro hGS
    exact isComplexUnitDiskStable_iff.mpr ⟨gaussSeidelReducedPoly_ne_zero hdiag,
      (convergesGaussSeidel_iff_gaussSeidelReducedPoly_roots hGS.det_ne_zero hdiag).mp hGS⟩
  · intro hstab
    have hdet : A.det ≠ 0 := by
      rw [← gaussSeidelReducedPoly_eval_one A]
      exact hstab.eval_one_ne_zero
    exact (convergesGaussSeidel_iff_gaussSeidelReducedPoly_roots hdet hdiag).mpr
      fun _ hz ↦ hstab.norm_lt_one hz

/-- **General Gauss–Seidel Bilharz–Hurwitz criterion with degree reduction (line 741)**: for
`1 ≤ n` and `A : Matrix (Fin n) (Fin n) ℂ` with `∀ i, A i i ≠ 0`, `ConvergesGaussSeidel A` holds
iff `A.det ≠ 0` and all `n - 1` even-order Bilharz–Hurwitz determinants of order `2 * (n - 1)`
attached to the normalized Cayley–Möbius transform of `gaussSeidelReducedPoly A` are strictly
positive (one degree smaller than Jacobi). -/
theorem convergesGaussSeidel_iff_bilharzHurwitzDet_pos {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    ConvergesGaussSeidel A ↔
      A.det ≠ 0 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
          0 < bilharzHurwitzDet
            (bilharzMainPoly (n - 1)
              (C A.det⁻¹ *
                cayleyHalfPlaneTransform (n - 1) (gaussSeidelReducedPoly A)))
            (bilharzAuxPoly (n - 1)
              (C A.det⁻¹ *
                cayleyHalfPlaneTransform (n - 1) (gaussSeidelReducedPoly A))) (n - 1) k := by
  rw [gaussSeidelReducedPoly_isComplexUnitDiskStable_iff hdiag,
    isComplexUnitDiskStable_iff_bilharzHurwitzDet_pos
      (gaussSeidelReducedPoly_natDegree_eq hn hdiag),
    gaussSeidelReducedPoly_eval_one]

/-- Even-degree parity rule (lines 643–649): for `n = 2 * m` (`1 ≤ m`) and `f : ℂ[X]`, writing
`p̃ = C (f.eval 1)⁻¹ * cayleyHalfPlaneTransform (2 * m) f`, one has
`bilharzMainPoly (2 * m) p̃ = (-1 : ℝ) ^ m • imagAxisRealPoly p̃` and
`bilharzAuxPoly (2 * m) p̃ = (-1 : ℝ) ^ (m - 1) • imagAxisImagPoly p̃`. -/
theorem cayley_bilharzPoly_even {m : ℕ} (hm : 1 ≤ m) (f : ℂ[X]) :
    let pTilde : ℂ[X] := C (f.eval 1)⁻¹ * cayleyHalfPlaneTransform (2 * m) f;
    bilharzMainPoly (2 * m) pTilde = (-1 : ℝ) ^ m • imagAxisRealPoly pTilde ∧
      bilharzAuxPoly (2 * m) pTilde = (-1 : ℝ) ^ (m - 1) • imagAxisImagPoly pTilde := by
  intro pTilde
  have hp : pTilde.natDegree ≤ 2 * m :=
    (natDegree_C_mul_le _ _).trans (natDegree_cayleyHalfPlaneTransform_le _ _)
  obtain ⟨hB, hC⟩ := bilharzPoly_even hp
  refine ⟨hB, ?_⟩
  rw [hC]
  have hneg : -((-1 : ℝ) ^ m) = (-1 : ℝ) ^ (m - 1) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    nth_rw 1 [hm_eq]
    rw [pow_succ]
    ring
  rw [← neg_smul, hneg]

/-- Odd-degree parity rule (lines 650–656): for `n = 2 * m + 1` and `f : ℂ[X]`, writing
`p̃ = C (f.eval 1)⁻¹ * cayleyHalfPlaneTransform (2 * m + 1) f`, one has
`bilharzMainPoly (2 * m + 1) p̃ = (-1 : ℝ) ^ m • imagAxisImagPoly p̃` and
`bilharzAuxPoly (2 * m + 1) p̃ = (-1 : ℝ) ^ m • imagAxisRealPoly p̃`. -/
theorem cayley_bilharzPoly_odd (m : ℕ) (f : ℂ[X]) :
    let pTilde : ℂ[X] := C (f.eval 1)⁻¹ * cayleyHalfPlaneTransform (2 * m + 1) f;
    bilharzMainPoly (2 * m + 1) pTilde = (-1 : ℝ) ^ m • imagAxisImagPoly pTilde ∧
      bilharzAuxPoly (2 * m + 1) pTilde = (-1 : ℝ) ^ m • imagAxisRealPoly pTilde := by
  intro pTilde
  have hp : pTilde.natDegree ≤ 2 * m + 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_cayleyHalfPlaneTransform_le _ _)
  exact bilharzPoly_odd hp

/-! ### 2. Cubic Jacobi Cayley Transform and `6 × 6` Bilharz–Hurwitz Matrix (Lines 686–733) -/

/-- Explicit Cayley–Möbius cubic `k(z)` (lines 691–694) for `f(λ) = λ³ + p λ + q`. -/
theorem cayley_cubicDepressed (p q : ℂ) :
    cayleyHalfPlaneTransform 3 (X ^ 3 + C p * X + C q) =
      C (1 + p + q) * X ^ 3 + C (3 - p - 3 * q) * X ^ 2 +
        C (3 - p + 3 * q) * X + C (1 + p - q) := by
  have hdeg : (X ^ 3 + C p * X + C q : ℂ[X]).natDegree ≤ 3 := by compute_degree!
  apply Polynomial.funext; intro z
  by_cases hz : z = 1
  · subst hz
    rw [eval_cayleyHalfPlaneTransform_one]
    simp
    ring
  · rw [eval_cayleyHalfPlaneTransform hdeg hz]
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    field_simp [hsub]
    ring

/-- Monic normalization `k̃(z) = C (1 + p + q)⁻¹ * k(z)` (line 698) when `1 + p + q ≠ 0`. -/
theorem monic_cayley_cubicDepressed {p q : ℂ} (hs : 1 + p + q ≠ 0) :
    C (1 + p + q)⁻¹ * cayleyHalfPlaneTransform 3 (X ^ 3 + C p * X + C q) =
      X ^ 3 + C ((3 - p - 3 * q) / (1 + p + q)) * X ^ 2 +
        C ((3 - p + 3 * q) / (1 + p + q)) * X + C ((1 + p - q) / (1 + p + q)) := by
  rw [cayley_cubicDepressed]
  apply Polynomial.funext; intro z
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, div_eq_inv_mul]
  have hid : (1 + p + q)⁻¹ * (1 + p + q) = 1 := inv_mul_cancel₀ hs
  calc (1 + p + q)⁻¹ *
        ((1 + p + q) * z ^ 3 + (3 - p - 3 * q) * z ^ 2 + (3 - p + 3 * q) * z + (1 + p - q))
      = ((1 + p + q)⁻¹ * (1 + p + q)) * z ^ 3 + (1 + p + q)⁻¹ * (3 - p - 3 * q) * z ^ 2 +
          (1 + p + q)⁻¹ * (3 - p + 3 * q) * z + (1 + p + q)⁻¹ * (1 + p - q) := by ring
    _ = _ := by rw [hid]; ring

/-- Explicit imaginary-axis polynomials `g(w)`, `h(w)` and Bilharz pair `g̃(w) = -h(w)`,
`h̃(w) = -g(w)` (lines 711–722) for `k̃(z) = z^3 + c₂ z^2 + c₁ z + c₀`. -/
theorem cubicDepressed_bilharzPoly_eq (c₂ c₁ c₀ : ℂ) :
    let kTilde : ℂ[X] := X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀;
    imagAxisRealPoly kTilde = C (-c₂.re) * X ^ 2 + C (-c₁.im) * X + C c₀.re ∧
      imagAxisImagPoly kTilde = -X ^ 3 + C (-c₂.im) * X ^ 2 + C c₁.re * X + C c₀.im ∧
      bilharzMainPoly 3 kTilde = X ^ 3 + C c₂.im * X ^ 2 + C (-c₁.re) * X + C (-c₀.im) ∧
      bilharzAuxPoly 3 kTilde = C c₂.re * X ^ 2 + C c₁.im * X + C (-c₀.re) := by
  intro kTilde
  have hkdeg : kTilde.natDegree ≤ 3 := by dsimp [kTilde]; compute_degree!
  have hc0 : kTilde.coeff 0 = c₀ := by dsimp [kTilde]; simp [coeff_X_pow]
  have hc1 : kTilde.coeff 1 = c₁ := by dsimp [kTilde]; simp [coeff_X_pow]
  have hc2 : kTilde.coeff 2 = c₂ := by dsimp [kTilde]; simp [coeff_X_pow]
  have hc3 : kTilde.coeff 3 = 1 := by dsimp [kTilde]; simp [coeff_X_pow]
  have hg : imagAxisRealPoly kTilde = C (-c₂.re) * X ^ 2 + C (-c₁.im) * X + C c₀.re := by
    ext j
    simp only [coeff_imagAxisRealPoly, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    rcases lt_or_ge j 4 with hj | hj
    · interval_cases j <;> simp [hc0, hc1, hc2, hc3, Complex.I_sq, show (Complex.I : ℂ) ^ 3 =
        -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    · have hj3 : kTilde.natDegree < j := lt_of_le_of_lt hkdeg (by omega)
      rw [coeff_eq_zero_of_natDegree_lt hj3]
      simp [show ¬ j = 2 by omega, show ¬ j = 1 by omega, show ¬ j = 0 by omega]
  have hh : imagAxisImagPoly kTilde = -X ^ 3 + C (-c₂.im) * X ^ 2 + C c₁.re * X + C c₀.im := by
    ext j
    simp only [coeff_imagAxisImagPoly, coeff_add, coeff_neg, coeff_X_pow, coeff_C_mul_X_pow,
      coeff_C_mul_X, coeff_C]
    rcases lt_or_ge j 4 with hj | hj
    · interval_cases j <;> simp [hc0, hc1, hc2, hc3, Complex.I_sq, show (Complex.I : ℂ) ^ 3 =
        -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    · have hj3 : kTilde.natDegree < j := lt_of_le_of_lt hkdeg (by omega)
      rw [coeff_eq_zero_of_natDegree_lt hj3]
      simp [show ¬ j = 3 by omega, show ¬ j = 2 by omega, show ¬ j = 1 by omega,
        show ¬ j = 0 by omega]
  obtain ⟨hB, hC⟩ := bilharzPoly_odd (m := 1) (p := kTilde) hkdeg
  refine ⟨hg, hh, ?_, ?_⟩
  · rw [hB, pow_one, neg_one_smul, hh]
    ext j
    simp [coeff_X_pow]
    ring
  · rw [hC, pow_one, neg_one_smul, hg]
    ext j
    simp [coeff_X_pow]
    ring

/-- Exact entrywise identification (lines 725–732) of the `6 × 6` Bilharz–Hurwitz matrix attached
to `k̃(z) = z^3 + c₂ z^2 + c₁ z + c₀`, matching every coefficient of Section 5's `6 × 6` Hurwitz
matrix. -/
theorem bilharzHurwitzMatrix_cubicDepressed_apply (c₂ c₁ c₀ : ℂ) (i j : Fin 6) :
    let kTilde : ℂ[X] := X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀;
    bilharzHurwitzMatrix (bilharzMainPoly 3 kTilde) (bilharzAuxPoly 3 kTilde) 3 i j =
      match i.val, j.val with
      | 0, 0 => 1    | 0, 1 => c₂.im | 0, 2 => -c₁.re | 0, 3 => -c₀.im
      | 1, 1 => c₂.re | 1, 2 => c₁.im | 1, 3 => -c₀.re
      | 2, 1 => 1    | 2, 2 => c₂.im | 2, 3 => -c₁.re | 2, 4 => -c₀.im
      | 3, 2 => c₂.re | 3, 3 => c₁.im | 3, 4 => -c₀.re
      | 4, 2 => 1    | 4, 3 => c₂.im | 4, 4 => -c₁.re | 4, 5 => -c₀.im
      | 5, 3 => c₂.re | 5, 4 => c₁.im | 5, 5 => -c₀.re
      | _, _ => 0 := by
  intro kTilde
  obtain ⟨_, _, hB, hC⟩ := cubicDepressed_bilharzPoly_eq c₂ c₁ c₀
  rw [bilharzHurwitzMatrix_apply, hB, hC, hurwitzEntry_def]
  fin_cases i <;> fin_cases j <;>
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]

/-! ### 3. Real Specialization of the Cubic `6 × 6` Bilharz–Hurwitz Criterion (Line 734) -/

private lemma det_real_cubic_hurwitz4 (c₂ c₁ c₀ : ℝ) :
    (Matrix.of fun (i j : Fin 4) ↦
      hurwitzEntry (X ^ 3 + Polynomial.C (-c₁) * X) (Polynomial.C c₂ * X ^ 2 + Polynomial.C (-c₀))
        3 i.val j.val).det = c₂ * (c₂ * c₁ - c₀) := by
  set M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    hurwitzEntry (X ^ 3 + Polynomial.C (-c₁) * X) (Polynomial.C c₂ * X ^ 2 + Polynomial.C (-c₀))
      3 i.val j.val
  have hM00 : M 0 0 = 1 := by
    simp [M, hurwitzEntry_def, coeff_X_pow, coeff_X]
  have hcol0 : ∀ i : Fin 4, i ≠ 0 → M i 0 = 0 := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp [M, hurwitzEntry_def]
    · simp [M, hurwitzEntry_def]
    · simp [M, hurwitzEntry_def]
  rw [Matrix.det_succ_column_zero M, Finset.sum_eq_single 0]
  · rw [hM00, Fin.val_zero, pow_zero, one_mul, one_mul, Fin.succAbove_zero, Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have h11 : M 1 1 = c₂ := by simp [M, hurwitzEntry_def, coeff_X_pow]
    have h12 : M 1 2 = 0 := by simp [M, hurwitzEntry_def, coeff_X_pow]
    have h13 : M 1 3 = -c₀ := by simp [M, hurwitzEntry_def, coeff_X_pow]
    have h21 : M 2 1 = 1 := by simp [M, hurwitzEntry_def, coeff_X_pow, coeff_X]
    have h22 : M 2 2 = 0 := by simp [M, hurwitzEntry_def, coeff_X_pow, coeff_X]
    have h23 : M 2 3 = -c₁ := by simp [M, hurwitzEntry_def, coeff_X_pow, coeff_X]
    have h31 : M 3 1 = 0 := by simp [M, hurwitzEntry_def, coeff_X_pow]
    have h32 : M 3 2 = c₂ := by simp [M, hurwitzEntry_def, coeff_X_pow]
    have h33 : M 3 3 = 0 := by simp [M, hurwitzEntry_def, coeff_X_pow]
    have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
    rw [hs2, h11, h12, h13, h21, h22, h23, h31, h32, h33]
    ring
  · intro i _ hi; rw [hcol0 i hi, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ (0 : Fin 4)) h

private lemma det_real_cubic_hurwitz6 (c₂ c₁ c₀ : ℝ) :
    (Matrix.of fun (i j : Fin 6) ↦
      hurwitzEntry (X ^ 3 + Polynomial.C (-c₁) * X) (Polynomial.C c₂ * X ^ 2 + Polynomial.C (-c₀))
        3 i.val j.val).det = c₀ * (c₂ * c₁ - c₀) ^ 2 := by
  set M : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j ↦
    hurwitzEntry (X ^ 3 + Polynomial.C (-c₁) * X) (Polynomial.C c₂ * X ^ 2 + Polynomial.C (-c₀))
      3 i.val j.val
  have hM00 : M 0 0 = 1 := by simp [M, hurwitzEntry_def, coeff_X_pow, coeff_X]
  have hcol0 : ∀ i : Fin 6, i ≠ 0 → M i 0 = 0 := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp [M, hurwitzEntry_def]
    · simp [M, hurwitzEntry_def]
    · simp [M, hurwitzEntry_def]
    · simp [M, hurwitzEntry_def]
    · simp [M, hurwitzEntry_def]
  let N₅ : Matrix (Fin 5) (Fin 5) ℝ := M.submatrix Fin.succ Fin.succ
  have hstep1 : M.det = N₅.det := by
    rw [Matrix.det_succ_column_zero M, Finset.sum_eq_single 0]
    · rw [hM00, Fin.val_zero, pow_zero, one_mul, one_mul, Fin.succAbove_zero]
    · intro i _ hi; rw [hcol0 i hi, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin 6)) h
  let e₅ : Fin 4 ⊕ Fin 1 ≃ Fin 5 :=
    { toFun := Sum.elim (fun a ↦ ⟨a.val, by omega⟩) (fun _ ↦ 4)
      invFun := fun x ↦ if hx : x.val < 4 then Sum.inl ⟨x.val, hx⟩ else Sum.inr 0
      left_inv := fun s ↦ by rcases s with a | b <;> [simp [a.isLt]; simp [Fin.eq_zero b]]
      right_inv := fun x ↦ by
        fin_cases x <;> simp }
  let N₄ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ N₅ i.castSucc j.castSucc
  let C₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -c₀
  let L₁ : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ j ↦ N₅ 4 j.castSucc
  have hN₅_blk : N₅.submatrix e₅ e₅ = Matrix.fromBlocks N₄ 0 L₁ C₁ := by
    ext x y
    rcases x with a | a <;> rcases y with b | b
    · rfl
    · fin_cases a <;> simp [N₅, M, hurwitzEntry_def, e₅, coeff_X_pow]
    · dsimp [N₅, L₁, e₅]; congr 1
    · simp [N₅, M, C₁, hurwitzEntry_def, e₅, coeff_X_pow]
  have hstep2 : N₅.det = N₄.det * (-c₀) := by
    have hre : N₅.det = (N₅.submatrix e₅ e₅).det := (Matrix.det_reindex_self e₅.symm N₅).symm
    rw [hre, hN₅_blk, Matrix.det_fromBlocks_zero₁₂]
    have hC₁ : C₁.det = -c₀ := by simp [C₁]
    rw [hC₁]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) 2
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => c₂ | 0, 1 => -c₀ | 1, 0 => 1 | 1, 1 => -c₁
  let e₄ : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
    { toFun := Sum.elim (fun a ↦ ⟨a.val, by omega⟩) (fun b ↦ ⟨b.val + 2, by omega⟩)
      invFun := fun x ↦ if hx : x.val < 2 then Sum.inl ⟨x.val, hx⟩
        else Sum.inr ⟨x.val - 2, by omega⟩
      left_inv := fun s ↦ by rcases s with a | b <;> [simp [a.isLt]; simp]
      right_inv := fun x ↦ by fin_cases x <;> simp }
  let P₄ : Matrix (Fin 4) (Fin 4) ℝ := N₄.submatrix id σ
  have hP₄_blk : P₄.submatrix e₄ e₄ = Matrix.fromBlocks B₂ 0 0 B₂ := by
    ext x y
    rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [P₄, N₄, N₅, M, B₂, e₄, σ, hurwitzEntry_def, coeff_X_pow, coeff_X,
        Equiv.swap_apply_def]
  have hB₂_det : B₂.det = -(c₂ * c₁ - c₀) := by
    rw [Matrix.det_fin_two]
    simp [B₂]; ring
  have hP₄_det : P₄.det = (c₂ * c₁ - c₀) ^ 2 := by
    have hre : P₄.det = (P₄.submatrix e₄ e₄).det := (Matrix.det_reindex_self e₄.symm P₄).symm
    rw [hre, hP₄_blk, Matrix.det_fromBlocks_zero₁₂, hB₂_det]
    ring
  have hN₄_det : N₄.det = -(c₂ * c₁ - c₀) ^ 2 := by
    have hperm : P₄.det = (Equiv.Perm.sign σ : ℝ) * N₄.det := by
      dsimp [P₄]
      simpa using Matrix.det_permute' σ N₄
    have hsign : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap (by decide)
    rw [hperm, hsign] at hP₄_det
    norm_num at hP₄_det
    linarith
  rw [hstep1, hstep2, hN₄_det]
  ring

/-- Closed-form evaluations of all three even-order Bilharz–Hurwitz determinants (`2 × 2`, `4 × 4`,
`6 × 6`) for `f(λ) = λ³ + p λ + q` with real parameters `p, q : ℝ` and `1 + p + q ≠ 0`
(line 734). -/
theorem bilharzHurwitzDet_cubicDepressed_real_minors {p q : ℝ} (hs : 1 + p + q ≠ 0) :
    let s : ℝ := 1 + p + q;
    let pTilde : ℂ[X] :=
      C (s : ℂ)⁻¹ * cayleyHalfPlaneTransform 3 (X ^ 3 + C (p : ℂ) * X + C (q : ℂ));
    bilharzHurwitzDet (bilharzMainPoly 3 pTilde) (bilharzAuxPoly 3 pTilde) 3 1 =
        (3 - p - 3 * q) / s ∧
      bilharzHurwitzDet (bilharzMainPoly 3 pTilde) (bilharzAuxPoly 3 pTilde) 3 2 =
        8 * (3 - p - 3 * q) * (1 - q ^ 2 - p) / s ^ 3 ∧
      bilharzHurwitzDet (bilharzMainPoly 3 pTilde) (bilharzAuxPoly 3 pTilde) 3 3 =
        64 * (1 + p - q) * (1 - q ^ 2 - p) ^ 2 / s ^ 5 := by
  intro s pTilde
  have hsC : (1 + (p : ℂ) + (q : ℂ)) ≠ 0 := by exact_mod_cast hs
  set c₂ : ℝ := (3 - p - 3 * q) / s
  set c₁ : ℝ := (3 - p + 3 * q) / s
  set c₀ : ℝ := (1 + p - q) / s
  have hpTilde_eq : pTilde = X ^ 3 + C (c₂ : ℂ) * X ^ 2 + C (c₁ : ℂ) * X + C (c₀ : ℂ) := by
    dsimp [pTilde, c₂, c₁, c₀, s]
    simpa [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
      using monic_cayley_cubicDepressed hsC
  obtain ⟨_, _, hB, hC⟩ := cubicDepressed_bilharzPoly_eq (c₂ : ℂ) (c₁ : ℂ) (c₀ : ℂ)
  rw [← hpTilde_eq] at hB hC
  simp only [Complex.ofReal_im, neg_zero, map_zero, zero_mul, add_zero, Complex.ofReal_re]
    at hB hC
  have hB' : bilharzMainPoly 3 pTilde = X ^ 3 + C (-c₁) * X := hB
  have hC' : bilharzAuxPoly 3 pTilde = C c₂ * X ^ 2 + C (-c₀) := hC
  have hc210 : c₂ * c₁ - c₀ = 8 * (1 - q ^ 2 - p) / s ^ 2 := by
    dsimp [c₂, c₁, c₀, s]
    field_simp [hs]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [bilharzHurwitzDet_one (by omega), hB', hC']
    simp [coeff_X_pow]
  · rw [bilharzHurwitzDet_def, hB', hC', det_real_cubic_hurwitz4, hc210]
    dsimp [c₂]
    field_simp [hs]
  · rw [bilharzHurwitzDet_def, hB', hC', det_real_cubic_hurwitz6, hc210]
    dsimp [c₀]
    field_simp [hs]
    ring

/-- **Section 5 real specialization equivalence (line 734)**: for `p, q : ℝ`, `1 + p + q ≠ 0` and
strict positivity of all three even-order Bilharz–Hurwitz minors (`k = 1, 2, 3`) of the normalized
Cayley–Möbius transform of `λ³ + p λ + q` is equivalent to the Section 4.1 convergence inequalities
`-q - 1 < p ∧ q - 1 < p ∧ p < -q ^ 2 + 1` (Eq. `(34)`). -/
theorem bilharzHurwitzDet_cubicDepressed_real_iff_jacobi_region (p q : ℝ) :
    (1 + p + q ≠ 0 ∧
      let pTilde : ℂ[X] :=
        C ((1 + p + q : ℝ) : ℂ)⁻¹ *
          cayleyHalfPlaneTransform 3 (X ^ 3 + C (p : ℂ) * X + C (q : ℂ));
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        0 < bilharzHurwitzDet (bilharzMainPoly 3 pTilde) (bilharzAuxPoly 3 pTilde) 3 k) ↔
      -q - 1 < p ∧ q - 1 < p ∧ p < -q ^ 2 + 1 := by
  have hdeg : (X ^ 3 + C (p : ℂ) * X + C (q : ℂ)).natDegree = 3 := by compute_degree!
  have hev1 : (X ^ 3 + C (p : ℂ) * X + C (q : ℂ)).eval 1 = ((1 + p + q : ℝ) : ℂ) := by simp
  have hdisk := isComplexUnitDiskStable_iff_bilharzHurwitzDet_pos hdeg
  rw [hev1, Complex.ofReal_ne_zero] at hdisk
  rw [isComplexUnitDiskStable_iff] at hdisk
  have hne0 : (X ^ 3 + C (p : ℂ) * X + C (q : ℂ)) ≠ 0 := by
    intro h0
    have hd := congrArg natDegree h0
    rw [hdeg, natDegree_zero] at hd
    omega
  simp only [ne_eq, hne0, not_false_eq_true, true_and, eval_add, eval_pow, eval_X, eval_mul,
    eval_C] at hdisk
  rw [← hdisk]
  exact forall_norm_lt_one_cubic_depressed_iff p q

end Papers.arxiv_2307_09809
end
