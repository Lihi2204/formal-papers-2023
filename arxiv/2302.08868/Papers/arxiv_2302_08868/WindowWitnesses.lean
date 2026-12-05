module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stotsky, "Richardson Approach or
   Direct Methods? What to Apply in the Ill-Conditioned Least Squares Problem",
   arXiv:2302.08868, https://arxiv.org/abs/2302.08868. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08868.MovingWindow

/-!
# Concrete Harmonic Moving-Window Witness

Concrete `2 × 2` symmetric positive definite moving-window information matrix
`harmonicWindowFourMat` (`[[7/4, √3/4], [√3/4, 9/4]]`), realized at `h = 0`, `q = π / 3`,
`w = 4`, `k = 4`, together with its exact eigenvalues (`3 / 2` and `5 / 2`) and `ℓ∞` maximum
row-sum norm (`(9 + √3) / 4`).
-/

public section

open scoped Matrix NNReal

namespace Papers.arxiv_2302_08868

/-- Explicit `2 × 2` symmetric positive definite information matrix `[[7/4, √3/4], [√3/4, 9/4]]`
arising from a 4-point moving window at fundamental frequency `π / 3`. -/
noncomputable def harmonicWindowFourMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![7 / 4, Real.sqrt 3 / 4], ![Real.sqrt 3 / 4, 9 / 4]]

/-- Definitional formula for `harmonicWindowFourMat`. -/
theorem harmonicWindowFourMat_def :
    harmonicWindowFourMat =
      Matrix.of ![![7 / 4, Real.sqrt 3 / 4], ![Real.sqrt 3 / 4, 9 / 4]] := by
  unfold harmonicWindowFourMat; rfl

/-- `(0, 0)` entry of `harmonicWindowFourMat`. -/
@[simp, grind =]
theorem harmonicWindowFourMat_zero_zero : harmonicWindowFourMat 0 0 = 7 / 4 := by
  rw [harmonicWindowFourMat_def]; rfl

/-- `(0, 1)` entry of `harmonicWindowFourMat`. -/
@[simp, grind =]
theorem harmonicWindowFourMat_zero_one : harmonicWindowFourMat 0 1 = Real.sqrt 3 / 4 := by
  rw [harmonicWindowFourMat_def]; rfl

/-- `(1, 0)` entry of `harmonicWindowFourMat`. -/
@[simp, grind =]
theorem harmonicWindowFourMat_one_zero : harmonicWindowFourMat 1 0 = Real.sqrt 3 / 4 := by
  rw [harmonicWindowFourMat_def]; rfl

/-- `(1, 1)` entry of `harmonicWindowFourMat`. -/
@[simp, grind =]
theorem harmonicWindowFourMat_one_one : harmonicWindowFourMat 1 1 = 9 / 4 := by
  rw [harmonicWindowFourMat_def]; rfl

/-- The moving-window information matrix for `h = 0`, `q = π / 3`, `w = 4`, and `k = 4` equals
`harmonicWindowFourMat`. -/
theorem windowInfoMatrix_pi_div_three_four_eq :
    windowInfoMatrix 0 (fun _ ↦ Real.pi / 3) 4 4 = harmonicWindowFourMat := by
  have hIcc : Finset.Icc (4 + 1 - 4) 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hc1 : Real.cos (Real.pi / 3 * ((1 : ℕ) : ℝ)) = 1 / 2 := by
    rw [Nat.cast_one, mul_one, Real.cos_pi_div_three]
  have hs1 : Real.sin (Real.pi / 3 * ((1 : ℕ) : ℝ)) = Real.sqrt 3 / 2 := by
    rw [Nat.cast_one, mul_one, Real.sin_pi_div_three]
  have hc2 : Real.cos (Real.pi / 3 * ((2 : ℕ) : ℝ)) = -(1 / 2) := by
    rw [show Real.pi / 3 * ((2 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs2 : Real.sin (Real.pi / 3 * ((2 : ℕ) : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show Real.pi / 3 * ((2 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc3 : Real.cos (Real.pi / 3 * ((3 : ℕ) : ℝ)) = -1 := by
    rw [show Real.pi / 3 * ((3 : ℕ) : ℝ) = Real.pi by ring, Real.cos_pi]
  have hs3 : Real.sin (Real.pi / 3 * ((3 : ℕ) : ℝ)) = 0 := by
    rw [show Real.pi / 3 * ((3 : ℕ) : ℝ) = Real.pi by ring, Real.sin_pi]
  have hc4 : Real.cos (Real.pi / 3 * ((4 : ℕ) : ℝ)) = -(1 / 2) := by
    rw [show Real.pi / 3 * ((4 : ℕ) : ℝ) = Real.pi + Real.pi / 3 by ring,
      Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring
  have hs4 : Real.sin (Real.pi / 3 * ((4 : ℕ) : ℝ)) = -(Real.sqrt 3 / 2) := by
    rw [show Real.pi / 3 * ((4 : ℕ) : ℝ) = Real.pi + Real.pi / 3 by ring,
      Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_three]
    ring
  have hφ0 (k : ℕ) : harmonicRegressorVec 0 (fun _ ↦ Real.pi / 3) k 0 =
      Real.cos (Real.pi / 3 * (k : ℝ)) :=
    harmonicRegressorVec_two_mul 0 (fun _ ↦ Real.pi / 3) k 0
  have hφ1 (k : ℕ) : harmonicRegressorVec 0 (fun _ ↦ Real.pi / 3) k 1 =
      Real.sin (Real.pi / 3 * (k : ℝ)) :=
    harmonicRegressorVec_two_mul_add_one 0 (fun _ ↦ Real.pi / 3) k 0
  ext i j
  rw [windowInfoMatrix_apply, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, hφ0, hc1, hc2, hc3, hc4, harmonicWindowFourMat_zero_zero]
    ring
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, hφ0, hφ1, hc1, hs1, hc2, hs2, hc3, hs3,
      hc4, hs4, harmonicWindowFourMat_zero_one]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, hφ0, hφ1, hc1, hs1, hc2, hs2, hc3, hs3,
      hc4, hs4, harmonicWindowFourMat_one_zero]
    ring
  · simp only [Fin.mk_one, Fin.isValue, hφ1, hs1, hs2, hs3, hs4, harmonicWindowFourMat_one_one]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) +
          (Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) + (0 * 0 + -(Real.sqrt 3 / 2) * -(Real.sqrt 3 / 2)))
        = 3 * (Real.sqrt 3 ^ 2 / 4) := by ring
      _ = 9 / 4 := by rw [hsq]; norm_num

/-- `harmonicWindowFourMat` is symmetric and positive definite (`Matrix.PosDef`). -/
theorem harmonicWindowFourMat_posDef : harmonicWindowFourMat.PosDef := by
  have hsymm : harmonicWindowFourMat.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ harmonicWindowFourMat *ᵥ x =
      (Real.sqrt 3 / 2 * x 0 + x 1 / 2) ^ 2 + x 0 ^ 2 + 2 * x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, harmonicWindowFourMat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hquad]
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hnot
    push Not at hnot
    exact hx (funext fun i ↦ by fin_cases i <;> simp [hnot.1, hnot.2])
  rcases hx01 with h0 | h1
  · have hpos : 0 < x 0 ^ 2 + 2 * x 1 ^ 2 := by positivity
    linarith [sq_nonneg (Real.sqrt 3 / 2 * x 0 + x 1 / 2)]
  · have hpos : 0 < x 0 ^ 2 + 2 * x 1 ^ 2 := by positivity
    linarith [sq_nonneg (Real.sqrt 3 / 2 * x 0 + x 1 / 2)]

/-- The smallest eigenvalue of `harmonicWindowFourMat` is `3 / 2`. -/
theorem harmonicWindowFourMat_minEigenvalue :
    harmonicWindowFourMat_posDef.isHermitian.isSymm.minEigenvalue = 3 / 2 := by
  set hM := harmonicWindowFourMat_posDef.isHermitian.isSymm
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine le_antisymm ?_ ?_
  · let v : Fin 2 → ℝ := ![-Real.sqrt 3 / 2, 1 / 2]
    have hv1 : dotProduct v v = 1 := by
      simp only [v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      calc (-Real.sqrt 3 / 2) * (-Real.sqrt 3 / 2) + (1 / 2) * (1 / 2)
          = Real.sqrt 3 ^ 2 / 4 + 1 / 4 := by ring
        _ = 1 := by rw [hsq]; norm_num
    have heig : harmonicWindowFourMat *ᵥ v = (3 / 2 : ℝ) • v := by
      rw [funext_iff, Fin.forall_fin_two]
      simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, harmonicWindowFourMat,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · ring
      · calc Real.sqrt 3 / 4 * (-Real.sqrt 3 / 2) + 9 / 4 * (1 / 2)
            = -(Real.sqrt 3 ^ 2) / 8 + 9 / 8 := by ring
          _ = 3 / 2 * (1 / 2) := by rw [hsq]; norm_num
    have hle := hM.minEigenvalue_mul_dotProduct_le v
    rwa [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, mul_one] at hle
  · refine hM.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    have hid : dotProduct c (harmonicWindowFourMat *ᵥ c) - (3 / 2 : ℝ) * dotProduct c c =
        (c 0 / 2 + Real.sqrt 3 / 2 * c 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, harmonicWindowFourMat,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc c 0 * (7 / 4 * c 0 + Real.sqrt 3 / 4 * c 1) +
            c 1 * (Real.sqrt 3 / 4 * c 0 + 9 / 4 * c 1) - 3 / 2 * (c 0 * c 0 + c 1 * c 1)
          = c 0 ^ 2 / 4 + Real.sqrt 3 / 2 * c 0 * c 1 + 3 / 4 * c 1 ^ 2 := by ring
        _ = c 0 ^ 2 / 4 + Real.sqrt 3 / 2 * c 0 * c 1 + Real.sqrt 3 ^ 2 / 4 * c 1 ^ 2 := by
            rw [hsq]
        _ = (c 0 / 2 + Real.sqrt 3 / 2 * c 1) ^ 2 := by ring
    linarith [sq_nonneg (c 0 / 2 + Real.sqrt 3 / 2 * c 1)]

/-- The largest eigenvalue of `harmonicWindowFourMat` is `5 / 2`. -/
theorem harmonicWindowFourMat_maxEigenvalue :
    harmonicWindowFourMat_posDef.isHermitian.isSymm.maxEigenvalue = 5 / 2 := by
  set hM := harmonicWindowFourMat_posDef.isHermitian.isSymm
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine le_antisymm ?_ ?_
  · refine hM.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    have hid : (5 / 2 : ℝ) * dotProduct c c - dotProduct c (harmonicWindowFourMat *ᵥ c) =
        (Real.sqrt 3 / 2 * c 0 - c 1 / 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, harmonicWindowFourMat,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc 5 / 2 * (c 0 * c 0 + c 1 * c 1) -
            (c 0 * (7 / 4 * c 0 + Real.sqrt 3 / 4 * c 1) +
              c 1 * (Real.sqrt 3 / 4 * c 0 + 9 / 4 * c 1))
          = 3 / 4 * c 0 ^ 2 - Real.sqrt 3 / 2 * c 0 * c 1 + c 1 ^ 2 / 4 := by ring
        _ = Real.sqrt 3 ^ 2 / 4 * c 0 ^ 2 - Real.sqrt 3 / 2 * c 0 * c 1 + c 1 ^ 2 / 4 := by
            rw [hsq]
        _ = (Real.sqrt 3 / 2 * c 0 - c 1 / 2) ^ 2 := by ring
    linarith [sq_nonneg (Real.sqrt 3 / 2 * c 0 - c 1 / 2)]
  · let u : Fin 2 → ℝ := ![1 / 2, Real.sqrt 3 / 2]
    have hu1 : dotProduct u u = 1 := by
      simp only [u, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      calc (1 / 2) * (1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2)
          = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
        _ = 1 := by rw [hsq]; norm_num
    have heig : harmonicWindowFourMat *ᵥ u = (5 / 2 : ℝ) • u := by
      rw [funext_iff, Fin.forall_fin_two]
      simp only [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, harmonicWindowFourMat,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · calc 7 / 4 * (1 / 2) + Real.sqrt 3 / 4 * (Real.sqrt 3 / 2)
            = 7 / 8 + Real.sqrt 3 ^ 2 / 8 := by ring
          _ = 5 / 2 * (1 / 2) := by rw [hsq]; norm_num
      · ring
    have hle := hM.dotProduct_mulVec_le_maxEigenvalue_mul u
    rwa [heig, dotProduct_smul, smul_eq_mul, hu1, mul_one, mul_one] at hle

/-- The `ℓ∞` maximum row-sum norm of `harmonicWindowFourMat` is `(9 + √3) / 4`. -/
theorem harmonicWindowFourMat_linftyOpNorm :
    harmonicWindowFourMat.linftyOpNorm = (9 + Real.sqrt 3) / 4 := by
  rw [Matrix.linftyOpNorm_def]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hsup : Finset.univ.sup (fun i : Fin 2 ↦ ∑ j : Fin 2, ‖harmonicWindowFourMat i j‖₊) =
      ⟨(9 + Real.sqrt 3) / 4, by positivity⟩ := by
    rw [huniv]
    simp only [Finset.sup_insert, Finset.sup_singleton, Finset.sum_insert,
      Finset.mem_singleton, Fin.reduceEq, not_false_eq_true, Finset.sum_singleton,
      harmonicWindowFourMat_zero_zero, harmonicWindowFourMat_zero_one,
      harmonicWindowFourMat_one_zero, harmonicWindowFourMat_one_one]
    ext
    simp only [NNReal.coe_max, NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs]
    have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num),
      max_eq_right (by linarith),
      show Real.sqrt 3 / 4 + 9 / 4 = (9 + Real.sqrt 3) / 4 by ring]
    rfl
  rw [hsup]
  rfl

end Papers.arxiv_2302_08868

end
