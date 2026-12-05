module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhoana P. Romero-Leiton, Idriss Sekkak,
   Julien Arino, Bouchra Nasri, "Mathematical modelling of the first HIV/ZIKV co-infection cases
   in Colombia and Brazil", arXiv:2309.12385 (v1), https://arxiv.org/abs/2309.12385v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12385.Defs

/-!
# ZIKV Reproduction Thresholds and Rational Threshold Comparisons

Next-generation matrix inverse, complex operator spectrum and spectral radius `zikvRz`,
sexual-transmission-free reduction, rational threshold comparisons `\label{lemmaR*}`
(Appendix A.3), vacuity of the `R_z* < 1`, `2 R_{z_1} > 1` branch, and formal counterexample to
the printed inequality in `\label{lemmaR*}` item iii.

## Main declarations

* **Next-generation spectrum & sexual-free reduction**: `zikvVMatrix_inv`,
  `spectrum_zikvNextGenMatrix`, `spectralRadius_zikvNextGenMatrix`, `zikvRz1_zero_beta_z`,
  `zikvRz_zero_beta_z`.
* **Threshold comparison & disproof**: `zikvRzStar_eq_sq_add`, `zikvRzStar_sub_one_eq`,
  `one_le_one_sub_zikvRz1_add_zikvRz2`, `zikvRzStar_lt_one_iff_zikvRz_lt_one`,
  `zikvRzStar_eq_one_iff_zikvRz_eq_one`, `one_lt_zikvRzStar_iff_one_lt_zikvRz`,
  `one_lt_zikvRz_of_one_lt_zikvRzStar`, `zikv_lemmaRStar_i`, `zikv_lemmaRStar_ii`,
  `zikv_lemmaRStar_iii`, `zikv_lemmaRStar_iv`, `not_zikvRzStar_lt_one_and_one_lt_two_mul_zikvRz1`,
  `exists_zikv_lemmaRStar_iii_counterexample`.

## Source correspondence

* Paper: `arXiv:2309.12385v1` (`Template3.tex`).
* ZIKV submodel `\label{sec-zikv-only}`: `\label{DFE-zikv}`, `\label{R_{z}}`, `\label{R_{z12}}`,
  and Remark
  (`Template3.tex:447-506, 631-633`).
* Appendix `\label{appendix:A3}` (`Template3.tex:1372-1383`).

## Formalization Notes

* In `\label{lemmaR*}` item iii (`Template3.tex:498`), when `R_z* > 1` and `2 R_{z_1} > 1`, the
  reproduction number satisfies `R_z > 1` rather than `R_z < 1`; proved in `zikv_lemmaRStar_iii`
  and refuted in `exists_zikv_lemmaRStar_iii_counterexample`.
-/

public section

namespace Papers.arxiv_2309_12385

open Filter Matrix Metric Polynomial Set Topology
open scoped NNReal ENNReal

/-! ### 1. Next-Generation Matrices, Spectral Radius & Sexual-Free Reduction -/

/-- Explicit inverse of the ZIKV next-generation transition matrix `zikvVMatrix`. -/
theorem zikvVMatrix_inv {μ μ_z δ_z μ_m : ℝ}
    (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z) (hμ_m : 0 < μ_m) :
    (zikvVMatrix μ μ_z δ_z μ_m)⁻¹ =
      Matrix.of ![![(δ_z + μ + μ_z)⁻¹, 0], ![0, μ_m⁻¹]] := by
  have hκ : δ_z + μ + μ_z ≠ 0 := by linarith
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zikvVMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, hκ, hμ_m.ne']

/-- Complex spectrum `{R_{z_1} + R_{z_2}, R_{z_1} - R_{z_2}}` of the ZIKV next-generation operator
`F V⁻¹` (`\label{R_{z}}`, `\label{R_{z12}}`). -/
theorem spectrum_zikvNextGenMatrix {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m) :
    spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((zikvFMatrix Λ β_m β_z μ Λ_m α_m μ_m *
        (zikvVMatrix μ μ_z δ_z μ_m)⁻¹).map Complex.ofReal)) =
      {((zikvRz1 Λ β_z μ μ_z δ_z + zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) : ℂ),
       ((zikvRz1 Λ β_z μ μ_z δ_z - zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) : ℂ)} := by
  let K := zikvFMatrix Λ β_m β_z μ Λ_m α_m μ_m * (zikvVMatrix μ μ_z δ_z μ_m)⁻¹
  change spectrum ℂ ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv
    (K.map Complex.ofReal)) = _
  rw [AlgEquiv.spectrum_eq]
  have hK : K = zikvFMatrix Λ β_m β_z μ Λ_m α_m μ_m *
      Matrix.of ![![(δ_z + μ + μ_z)⁻¹, 0], ![0, μ_m⁻¹]] := by
    dsimp [K]; rw [zikvVMatrix_inv hμ hμ_z hδ_z hμ_m]
  let r₁ := zikvRz1 Λ β_z μ μ_z δ_z
  let r₂b := zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m
  let r₂ := zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  have hκ : 0 < μ_z + δ_z + μ := by linarith
  have hden : 0 < μ * μ_m ^ 2 * (μ_z + δ_z + μ) := mul_pos (mul_pos hμ (sq_pos_of_pos hμ_m)) hκ
  have hr₂b_nn : 0 ≤ r₂b := by
    dsimp [r₂b]; rw [zikvRz2Bar_def]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hβ_m hα_m) hΛ_m) hΛ) hden.le
  have hr₂_sq : r₂ ^ 2 = r₁ ^ 2 + r₂b := by
    dsimp [r₂, r₁, r₂b]; rw [zikvRz2_def]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) hr₂b_nn)
  have hK00 : K 0 0 = 2 * r₁ := by
    rw [hK]
    simp only [r₁, zikvFMatrix_def, zikvRz1_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    field_simp [hμ.ne', hκ.ne']; ring
  have hK11 : K 1 1 = 0 := by
    rw [hK]; simp [zikvFMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hKprod : K 0 1 * K 1 0 = r₂b := by
    rw [hK]
    simp only [r₂b, zikvFMatrix_def, zikvRz2Bar_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    field_simp [hμ.ne', hμ_m.ne', hκ.ne']; ring
  ext z
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - K.map Complex.ofReal).det =
      (z - ((r₁ + r₂ : ℝ) : ℂ)) * (z - ((r₁ - r₂ : ℝ) : ℂ)) := by
    rw [Matrix.det_fin_two]
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, zero_sub,
      Matrix.map_apply]
    change (z - (K 0 0 : ℂ)) * (z - (K 1 1 : ℂ)) - -(K 0 1 : ℂ) * -(K 1 0 : ℂ) =
      (z - ((r₁ + r₂ : ℝ) : ℂ)) * (z - ((r₁ - r₂ : ℝ) : ℂ))
    rw [hK00, hK11]
    have hprodC : ((K 0 1 : ℂ) * (K 1 0 : ℂ)) = (r₂b : ℂ) := by exact_mod_cast hKprod
    have hsqC : (r₂ : ℂ) ^ 2 = (r₁ : ℂ) ^ 2 + (r₂b : ℂ) := by exact_mod_cast hr₂_sq
    push_cast
    linear_combination -hprodC + hsqC
  rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The spectral radius of the ZIKV next-generation matrix `F V⁻¹` over `ℂ` equals
`ENNReal.ofReal (zikvRz ...)` (`\label{R_{z}}`). -/
theorem spectralRadius_zikvNextGenMatrix {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hδ_z : 0 ≤ δ_z) (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m) :
    spectralRadius ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((zikvFMatrix Λ β_m β_z μ Λ_m α_m μ_m *
        (zikvVMatrix μ μ_z δ_z μ_m)⁻¹).map Complex.ofReal)) =
      ENNReal.ofReal (zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by
  rw [spectralRadius_eq_of_unital,
    spectrum_zikvNextGenMatrix hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m, iSup_insert, iSup_singleton]
  let r₁ := zikvRz1 Λ β_z μ μ_z δ_z
  let r₂ := zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  have hκ : 0 < μ_z + δ_z + μ := by linarith
  have hr₁_nn : 0 ≤ r₁ := by
    dsimp [r₁]; rw [zikvRz1_def]; exact div_nonneg (mul_nonneg hβ_z hΛ) (by positivity)
  have hr₂b_nn : 0 ≤ zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2Bar_def]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hβ_m hα_m) hΛ_m) hΛ) (by positivity)
  have hr₁_le_r₂ : r₁ ≤ r₂ := by
    rw [← Real.sqrt_sq hr₁_nn]; dsimp [r₂]; rw [zikvRz2_def]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hr₂b_nn)
  have hnorm (s : ℝ) : (‖(s : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal |s| := by
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hnorm, abs_of_nonneg (add_nonneg hr₁_nn (hr₁_nn.trans hr₁_le_r₂)),
    abs_of_nonpos (sub_nonpos.mpr hr₁_le_r₂), zikvRz_def]
  exact sup_eq_left.mpr (ENNReal.ofReal_le_ofReal (by linarith))

/-- Without sexual transmission (`β_z = 0`), the sexual component `zikvRz1` vanishes. -/
@[simp] theorem zikvRz1_zero_beta_z (Λ μ μ_z δ_z : ℝ) :
    zikvRz1 Λ 0 μ μ_z δ_z = 0 := by
  simp [zikvRz1_def]

/-- Without sexual transmission (`β_z = 0`), the basic reproduction number `zikvRz` reduces to
`√R̄_{z_2}`. -/
theorem zikvRz_zero_beta_z (Λ β_m μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvRz Λ β_m 0 μ μ_z δ_z Λ_m α_m μ_m =
      Real.sqrt (zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) := by
  simp [zikvRz_def, zikvRz2_def]

/-! ### 2. Threshold Comparison Identities & Disproof (`\label{lemmaR*}`, Appendix A.3) -/

private lemma zikvRz2Bar_nonneg {Λ β_m μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m) :
    0 ≤ zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m := by
  rw [zikvRz2Bar_def]
  have hden : 0 < μ * μ_m ^ 2 * (μ_z + δ_z + μ) :=
    mul_pos (mul_pos hμ (sq_pos_of_pos hμ_m)) (by linarith)
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hβ_m hα_m) hΛ_m) hΛ) hden.le

/-- Rational threshold identity `R_z* = R_z^2 + 2 R_{z_1} (1 - R_z)`. -/
theorem zikvRzStar_eq_sq_add {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m) :
    zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m =
      (zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) ^ 2 +
        2 * zikvRz1 Λ β_z μ μ_z δ_z * (1 - zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by
  have hr₂_sq : (zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) ^ 2 =
      (zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2_def]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _)
      (zikvRz2Bar_nonneg hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m))
  rw [zikvRzStar_def, zikvRz_def]
  linear_combination -hr₂_sq

/-- Exact factorization `R_z* - 1 = (R_z - 1) * (1 - R_{z_1} + R_{z_2})`. -/
theorem zikvRzStar_sub_one_eq {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m) :
    zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m - 1 =
      (zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m - 1) *
        (1 - zikvRz1 Λ β_z μ μ_z δ_z + zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by
  rw [zikvRzStar_eq_sq_add hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m, zikvRz_def]
  ring

/-- Lower bound `1 ≤ 1 - R_{z_1} + R_{z_2}` on the cofactor relating `R_z* - 1` and `R_z - 1`. -/
theorem one_le_one_sub_zikvRz1_add_zikvRz2 {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m) :
    1 ≤ 1 - zikvRz1 Λ β_z μ μ_z δ_z + zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
  have hle : zikvRz1 Λ β_z μ μ_z δ_z ≤ zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
    calc zikvRz1 Λ β_z μ μ_z δ_z ≤ |zikvRz1 Λ β_z μ μ_z δ_z| := le_abs_self _
      _ = Real.sqrt ((zikvRz1 Λ β_z μ μ_z δ_z) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
          rw [zikvRz2_def]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_right
            (zikvRz2Bar_nonneg hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m))
  linarith

/-- Equivalence `R_z* < 1 ↔ R_z < 1` between the rational threshold and the ZIKV basic reproduction
number. -/
theorem zikvRzStar_lt_one_iff_zikvRz_lt_one {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m) :
    zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1 ↔
      zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1 := by
  have hfac := zikvRzStar_sub_one_eq (β_z := β_z) hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m
  have hpos : 0 < 1 - zikvRz1 Λ β_z μ μ_z δ_z + zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m :=
    lt_of_lt_of_le zero_lt_one
      (one_le_one_sub_zikvRz1_add_zikvRz2 hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m)
  rw [← sub_lt_zero, hfac, mul_neg_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith [h1.2]) (fun h2 ↦ by linarith [h2.1]),
    fun h ↦ Or.inr ⟨sub_neg.mpr h, hpos⟩⟩

/-- Equivalence `R_z* = 1 ↔ R_z = 1` between the rational threshold and the ZIKV basic reproduction
number. -/
theorem zikvRzStar_eq_one_iff_zikvRz_eq_one {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m) :
    zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = 1 ↔
      zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = 1 := by
  have hfac := zikvRzStar_sub_one_eq (β_z := β_z) hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m
  have hpos : 0 < 1 - zikvRz1 Λ β_z μ μ_z δ_z + zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m :=
    lt_of_lt_of_le zero_lt_one
      (one_le_one_sub_zikvRz1_add_zikvRz2 hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m)
  rw [← sub_eq_zero, hfac, mul_eq_zero]
  exact ⟨fun h ↦ sub_eq_zero.mp (h.resolve_right hpos.ne'), fun h ↦ Or.inl (sub_eq_zero.mpr h)⟩

/-- Equivalence `1 < R_z* ↔ 1 < R_z` between the rational threshold and the ZIKV basic reproduction
number. -/
theorem one_lt_zikvRzStar_iff_one_lt_zikvRz {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m) :
    1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ↔
      1 < zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
  have hfac := zikvRzStar_sub_one_eq (β_z := β_z) hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m
  have hpos : 0 < 1 - zikvRz1 Λ β_z μ μ_z δ_z + zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m :=
    lt_of_lt_of_le zero_lt_one
      (one_le_one_sub_zikvRz1_add_zikvRz2 hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m)
  rw [← sub_pos, hfac, mul_pos_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith [h1.1]) (fun h2 ↦ by linarith [h2.2]),
    fun h ↦ Or.inl ⟨sub_pos.mpr h, hpos⟩⟩

/-- Unconditional supercritical implication `1 < R_z* → 1 < R_z` valid for all real parameters. -/
theorem one_lt_zikvRz_of_one_lt_zikvRzStar {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hStar : 1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) :
    1 < zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
  rw [zikvRzStar_def] at hStar
  rw [zikvRz_def, zikvRz2_def]
  let r₁ := zikvRz1 Λ β_z μ μ_z δ_z
  let r₂b := zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m
  rcases lt_or_ge 1 r₁ with hr1 | hr1
  · linarith [Real.sqrt_nonneg (r₁ ^ 2 + r₂b)]
  · have hlt : (1 - r₁) ^ 2 < r₁ ^ 2 + r₂b := by nlinarith
    have hsq := Real.sqrt_lt_sqrt (sq_nonneg (1 - r₁)) hlt
    rw [Real.sqrt_sq (by linarith)] at hsq
    linarith

/-- Subcritical threshold implication (`\label{lemmaR*}` item i, Appendix `\label{appendix:A3}`):
`R_z* < 1` implies both `2 R_{z_1} < 1` and `R_z < 1`. -/
theorem zikv_lemmaRStar_i {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hStar : zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1) :
    2 * zikvRz1 Λ β_z μ μ_z δ_z < 1 ∧ zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1 := by
  refine ⟨?_, (zikvRzStar_lt_one_iff_zikvRz_lt_one hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m).mp hStar⟩
  have hnn := zikvRz2Bar_nonneg hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m
  rw [zikvRzStar_def] at hStar
  linarith

/-- First supercritical threshold case (`\label{lemmaR*}` item ii): `1 < R_z*` and
`2 R_{z_1} < 1` imply `1 < R_z`. -/
theorem zikv_lemmaRStar_ii {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hStar : 1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
    (h2r1 : 2 * zikvRz1 Λ β_z μ μ_z δ_z < 1) :
    1 < zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
  rw [zikvRzStar_def] at hStar
  rw [zikvRz_def, zikvRz2_def]
  let r₁ := zikvRz1 Λ β_z μ μ_z δ_z
  have hlt : (1 - r₁) ^ 2 < r₁ ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m := by nlinarith
  have hsq := Real.sqrt_lt_sqrt (sq_nonneg (1 - r₁)) hlt
  rw [Real.sqrt_sq (by dsimp [r₁]; linarith)] at hsq
  linarith

/-- Repaired second supercritical threshold case (`\label{lemmaR*}` item iii): when `1 < R_z*` and
`1 < 2 R_{z_1}`, the basic reproduction number satisfies `1 < R_z` (not `R_z < 1`). -/
theorem zikv_lemmaRStar_iii {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hStar : 1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
    (h2r1 : 1 < 2 * zikvRz1 Λ β_z μ μ_z δ_z) :
    1 < zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by
  rw [zikvRzStar_def] at hStar
  rw [zikvRz_def, zikvRz2_def]
  let r₁ := zikvRz1 Λ β_z μ μ_z δ_z
  let s := Real.sqrt (r₁ ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hr1_pos : 0 < r₁ := by dsimp [r₁]; linarith
  rcases lt_or_ge 1 (r₁ + s) with hgt | hle
  · exact hgt
  · exfalso
    have hs_le : s ≤ 1 - r₁ := by linarith
    have h1r1 : 0 ≤ 1 - r₁ := le_trans hs_nn hs_le
    have hsq : s ^ 2 ≤ (1 - r₁) ^ 2 := sq_le_sq₀ hs_nn h1r1 |>.mpr hs_le
    have hrad : 0 ≤ r₁ ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m := by nlinarith
    rw [Real.sq_sqrt hrad] at hsq
    nlinarith [hr1_pos]

/-- Critical threshold implication (`\label{lemmaR*}` item iv): `R_z* = 1` implies `R_z = 1`. -/
theorem zikv_lemmaRStar_iv {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hStar : zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = 1) :
    zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = 1 :=
  (zikvRzStar_eq_one_iff_zikvRz_eq_one hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m).mp hStar

/-- Strictly positive parameter counterexample refuting the printed inequality `R_z < 1` in
`\label{lemmaR*}` item iii (`Template3.tex:498`). -/
theorem exists_zikv_lemmaRStar_iii_counterexample :
    ∃ Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ,
      0 < Λ ∧ 0 < β_m ∧ 0 < β_z ∧ 0 < μ ∧ 0 < μ_z ∧ 0 < δ_z ∧ 0 < Λ_m ∧ 0 < α_m ∧ 0 < μ_m ∧
      1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ∧
      1 < 2 * zikvRz1 Λ β_z μ μ_z δ_z ∧
      ¬ (zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1) := by
  refine ⟨3, 3, 2, 1, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]; norm_num
  · rw [zikvRz1_def]; norm_num
  · rw [zikvRz_def, zikvRz2_def, zikvRz1_def, zikvRz2Bar_def]
    have hrad : (2 * 3 / (2 * 1 * (1 + 1 + 1)) : ℝ) ^ 2 +
        3 * 1 * 1 * 3 / (1 * 1 ^ 2 * (1 + 1 + 1)) = 2 ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num


/-- Vacuity remark (`Template3.tex:631-633`): the subcase `R_z* < 1` and `2 R_{z_1} > 1` cannot
occur for nonnegative epidemiological parameters because `R_z* < 1` forces `2 R_{z_1} < 1`. -/
theorem not_zikvRzStar_lt_one_and_one_lt_two_mul_zikvRz1 {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m) :
    ¬ (zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1 ∧
        1 < 2 * zikvRz1 Λ β_z μ μ_z δ_z) := fun ⟨hStar, h2r1⟩ ↦
  not_lt_of_gt h2r1 (zikv_lemmaRStar_i hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m hStar).1

end Papers.arxiv_2309_12385
