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

public import Papers.arxiv_2309_12385.ZikvModel

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Stability Analysis of the ZIKV Submodel (`Fin 5`)

Local and global asymptotic stability of the ZIKV disease-free equilibrium `zikvDFE` when
`R_z* < 1`, local asymptotic stability of the endemic equilibrium `zikvEndemic` when `1 < R_z*`,
formal verification of the Appendix A.5 Volterra–Lyapunov orbital derivative identity, and formal
refutation of the printed DFE Jacobian entry typos in `Template3.tex`.

## Main declarations

* **General & DFE Jacobian analysis**: `charpoly_zikvJacobian`, `charpoly_zikvJacobian_dfe`,
  `zikvDFEJ11Printed`, `zikvDFED22Printed`, `hasDerivAt_coord_zikvField`,
  `exists_zikvDFEJacobianPrinted_counterexample`, `isHurwitzStable_zikvJacobian_dfe`,
  `zikv_dfe_las_of_RzStar_lt_one`, `zikv_dfe_las_of_Rz_lt_one`.
* **Appendix A.5 Volterra–Lyapunov & DFE GAS**: `zikvLyapunov`, `zikvLyapunov_def`,
  `zikvLyapunov_zikvDFE`, `zikvLyapunov_sub_zikvDFE_nonneg`, `zikvLyapunov_eq_zikvDFE_iff`,
  `hasDerivWithinAt_zikvLyapunov`, `hasDerivAt_zikvLyapunov`, `zikvLyapunov_deriv_nonpos`,
  `zikv_dfe_gas_of_RzStar_lt_one`, `zikv_dfe_gas_of_Rz_lt_one`.
* **Endemic Jacobian, Routh–Hurwitz & LAS**: `charpoly_zikvJacobian_endemic`,
  `zikvEndemic_routhHurwitz_pos`, `isHurwitzStable_zikvJacobian_endemic`,
  `zikv_endemic_las_of_RzStar_gt_one`, `zikv_endemic_las_of_Rz_gt_one`,
  `zikv_proposition_lemma_zikv`, `zikv_stability_nonvacuous_witnesses`.

## Source correspondence

* Paper: `arXiv:2309.12385v1` (`Template3.tex`).
* Section `\label{sec-zikv-only}`: `\label{jacobian-zikv}`, `\label{lemma_zikv}`
  (`Template3.tex:509-562, 637-695`).
* Appendix `\label{appendix:A5}` (`Template3.tex:1413-1447`).

## Formalization Notes

* In `\label{sec-zikv-only}` (`Template3.tex:527, 529, 542`), the printed DFE Jacobian blocks
  `J₁₁(E_{z_0})` and `D₂₂` replace the `(I_z, I_m)` entry `β_m Λ / μ` by `β_m Λ_m / μ_m` and
  (in `J₁₁`) replace `α_m Λ_m / μ_m` by `α_m Λ_m μ_m`. `charpoly_zikvJacobian_dfe` proves
  `\label{quadratic_Ez0}` from the true Jacobian `zikvJacobian`, while
  `exists_zikvDFEJacobianPrinted_counterexample` refutes the printed entries and `D₂₂` charpoly.
* In `Template3.tex:670-678`, the authors write `b₁ = t₆ + κ (1 - 2 R_{z_1})` and remark that
  `b_i > 0` holds if `R_z* > 1` and `1 - 2 R_{z_1} > 0`; in fact, using `κ - β_z S* =`
  `β_m S* I_m* / I_z* ≥ 0` from the second equilibrium equation, `zikvEndemic_routhHurwitz_pos`
  proves `0 < b₁`, `0 < b₂`, `0 < b₃`, and `b₃ < b₁ * b₂` unconditionally whenever `1 < R_z*`.
-/

public section

namespace Papers.arxiv_2309_12385

open Filter Matrix Metric Polynomial Set Topology

/-! ### 1. General `5 × 5` Block Determinant and ZIKV Jacobian Characteristic Polynomial -/

private lemma det_fin_five_block {R : Type*} [CommRing R] (A : Matrix (Fin 5) (Fin 5) R)
    (h0 : A 2 0 = 0 ∧ A 3 0 = 0 ∧ A 4 0 = 0)
    (h2 : A 0 2 = 0 ∧ A 1 2 = 0 ∧ A 3 2 = 0 ∧ A 4 2 = 0)
    (h3 : A 0 3 = 0 ∧ A 1 3 = 0 ∧ A 2 3 = 0)
    (h4 : A 2 4 = 0 ∧ A 3 4 = 0) :
    A.det = A 2 2 * (
      (A 0 0 * A 1 1 - A 1 0 * A 0 1) * (A 3 3 * A 4 4) +
      (A 1 0 * A 0 4 - A 0 0 * A 1 4) * (A 4 1 * A 3 3 - A 3 1 * A 4 3)) := by
  rw [Matrix.det_succ_column A 2, Fin.sum_univ_five]
  simp only [Fin.isValue, Fin.val_zero, zero_add, Fin.val_one, Fin.val_two, Nat.reduceAdd,
    h2.1, mul_zero, zero_mul, h2.2.1, h2.2.2.1, h2.2.2.2, zero_add, add_zero]
  have hpow4 : (-1 : R) ^ 4 = 1 := by norm_num
  rw [hpow4, one_mul]
  let B : Matrix (Fin 4) (Fin 4) R := A.submatrix (Fin.succAbove 2) (Fin.succAbove 2)
  have hBdet : B.det =
      (A 0 0 * A 1 1 - A 1 0 * A 0 1) * (A 3 3 * A 4 4) +
      (A 1 0 * A 0 4 - A 0 0 * A 1 4) * (A 4 1 * A 3 3 - A 3 1 * A 4 3) := by
    rw [Matrix.det_succ_column_zero B, Fin.sum_univ_four]
    have hB20 : B 2 0 = 0 := h0.2.1
    have hB30 : B 3 0 = 0 := h0.2.2
    rw [hB20, hB30]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
      mul_zero, zero_mul, add_zero]
    have hB00 : B 0 0 = A 0 0 := rfl
    have hB10 : B 1 0 = A 1 0 := rfl
    have hdet0 : (B.submatrix (Fin.succAbove 0) Fin.succ).det =
        A 1 1 * (A 3 3 * A 4 4 - A 3 4 * A 4 3) -
        A 1 3 * (A 3 1 * A 4 4 - A 3 4 * A 4 1) +
        A 1 4 * (A 3 1 * A 4 3 - A 3 3 * A 4 1) := by
      rw [Matrix.det_fin_three]
      change A 1 1 * A 3 3 * A 4 4 - A 1 1 * A 3 4 * A 4 3 - A 1 3 * A 3 1 * A 4 4 +
        A 1 3 * A 3 4 * A 4 1 + A 1 4 * A 3 1 * A 4 3 - A 1 4 * A 3 3 * A 4 1 = _
      ring
    have hdet1 : (B.submatrix (Fin.succAbove 1) Fin.succ).det =
        A 0 1 * (A 3 3 * A 4 4 - A 3 4 * A 4 3) -
        A 0 3 * (A 3 1 * A 4 4 - A 3 4 * A 4 1) +
        A 0 4 * (A 3 1 * A 4 3 - A 3 3 * A 4 1) := by
      rw [Matrix.det_fin_three]
      change A 0 1 * A 3 3 * A 4 4 - A 0 1 * A 3 4 * A 4 3 - A 0 3 * A 3 1 * A 4 4 +
        A 0 3 * A 3 4 * A 4 1 + A 0 4 * A 3 1 * A 4 3 - A 0 4 * A 3 3 * A 4 1 = _
      ring
    rw [hB00, hB10, hdet0, hdet1, h3.1, h3.2.1, h4.2]
    ring
  rw [show A.submatrix (Fin.succAbove 2) (Fin.succAbove 2) = B from rfl, hBdet]

/-- Exact factored characteristic polynomial of the ZIKV Jacobian matrix `zikvJacobian` at an
arbitrary state `x : EuclideanSpace ℝ (Fin 5)`, exposing the linear factors `(X + C μ)` and
`(X + C μ_m)` and the residual cubic polynomial. -/
theorem charpoly_zikvJacobian (β_m β_z μ μ_z δ_z α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    let κ := μ_z + δ_z + μ
    let t₁ := β_m * x 4 + β_z * x 1
    let t₂ := β_z * x 0
    let t₃ := β_m * x 0
    let t₄ := α_m * x 3
    let t₅ := α_m * x 1
    (zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m x).charpoly =
      (X + C μ) * (X + C μ_m) *
        (((X + C (t₁ + μ)) * (X + C (κ - t₂)) + C (t₁ * t₂)) * (X + C (t₅ + μ_m)) -
          (X + C μ) * C (t₃ * t₄)) := by
  intro κ t₁ t₂ t₃ t₄ t₅
  rw [Matrix.charpoly]
  let J := zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m x
  let M := charmatrix J
  have hM : ∀ i j : Fin 5, M i j = (if i = j then X else 0) - C (J i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [M, Matrix.charmatrix_apply_eq]
    · simp [M, hij]
  have hdiag (i : Fin 5) : M i i = X - C (J i i) := by
    rw [hM, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hoff {i j : Fin 5} (hij : i ≠ j) : M i j = -C (J i j) := by
    rw [hM, ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_sub]
  have h0 : M 2 0 = 0 ∧ M 3 0 = 0 ∧ M 4 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hM, J, zikvJacobian_def]
  have h2 : M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 3 2 = 0 ∧ M 4 2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hM, J, zikvJacobian_def]
  have h3 : M 0 3 = 0 ∧ M 1 3 = 0 ∧ M 2 3 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hM, J, zikvJacobian_def]
  have h4 : M 2 4 = 0 ∧ M 3 4 = 0 := by
    refine ⟨?_, ?_⟩ <;> simp [hM, J, zikvJacobian_def]
  have hJdef : J =
      let t₁ := β_m * x 4 + β_z * x 1
      let t₂ := β_z * x 0
      let t₃ := β_m * x 0
      let t₄ := α_m * x 3
      let t₅ := α_m * x 1
      Matrix.of ![
        ![-(t₁ + μ), -t₂, 0, 0, -t₃],
        ![t₁, t₂ - κ, 0, 0, t₃],
        ![0, δ_z, -μ, 0, 0],
        ![0, -t₄, 0, -(t₅ + μ_m), 0],
        ![0, t₄, 0, t₅, -μ_m]] := by
    rw [show J = zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m x from rfl, zikvJacobian_def]
  have hJ22 : J 2 2 = -μ := by rw [hJdef]; rfl
  have hJ00 : J 0 0 = -(t₁ + μ) := by rw [hJdef]; rfl
  have hJ11 : J 1 1 = t₂ - κ := by rw [hJdef]; rfl
  have hJ10 : J 1 0 = t₁ := by rw [hJdef]; rfl
  have hJ01 : J 0 1 = -t₂ := by rw [hJdef]; rfl
  have hJ33 : J 3 3 = -(t₅ + μ_m) := by rw [hJdef]; rfl
  have hJ44 : J 4 4 = -μ_m := by rw [hJdef]; rfl
  have hJ04 : J 0 4 = -t₃ := by rw [hJdef]; rfl
  have hJ14 : J 1 4 = t₃ := by rw [hJdef]; rfl
  have hJ41 : J 4 1 = t₄ := by rw [hJdef]; rfl
  have hJ31 : J 3 1 = -t₄ := by rw [hJdef]; rfl
  have hJ43 : J 4 3 = t₅ := by rw [hJdef]; rfl
  change M.det = _
  rw [det_fin_five_block M h0 h2 h3 h4]
  rw [hdiag 2, hdiag 0, hdiag 1, hoff (by decide), hoff (by decide), hdiag 3, hdiag 4,
    hoff (by decide), hoff (by decide), hoff (by decide), hoff (by decide), hoff (by decide)]
  rw [hJ22, hJ00, hJ11, hJ10, hJ01, hJ33, hJ44, hJ04, hJ14, hJ41, hJ31, hJ43]
  simp only [map_neg, map_add, map_sub, map_mul]
  ring

/-! ### 2. DFE Characteristic Polynomial, Printed-Matrix Errata, and DFE LAS -/

/-- Factored characteristic polynomial of `zikvJacobian` at the disease-free equilibrium
`zikvDFE Λ μ Λ_m μ_m` (`\label{quadratic_Ez0}`, `Template3.tex:550-559`). -/
theorem charpoly_zikvJacobian_dfe {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hμ : μ ≠ 0) (hκ : μ_z + δ_z + μ ≠ 0) (hμ_m : μ_m ≠ 0) :
    let κ := μ_z + δ_z + μ
    let a₁ := μ_m - κ * (2 * zikvRz1 Λ β_z μ μ_z δ_z - 1)
    let a₂ := μ_m * κ * (1 - zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
    (zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m (zikvDFE Λ μ Λ_m μ_m)).charpoly =
      (X + C μ) ^ 2 * (X + C μ_m) * (X ^ 2 + C a₁ * X + C a₂) := by
  intro κ a₁ a₂
  rw [charpoly_zikvJacobian]
  simp only [zikvDFE_apply_zero, zikvDFE_apply_one, zikvDFE_apply_three, zikvDFE_apply_four,
    mul_zero, add_zero, zero_add, zero_mul]
  have ht₂ : β_z * (Λ / μ) = 2 * κ * zikvRz1 Λ β_z μ μ_z δ_z := by
    rw [zikvRz1_def]; dsimp [κ]; field_simp [hμ, hκ]
  have ht₃₄ : β_m * (Λ / μ) * (α_m * (Λ_m / μ_m)) =
      μ_m * κ * zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m := by
    rw [zikvRz2Bar_def]; dsimp [κ]; field_simp [hμ, hμ_m, hκ]
  have ha₁ : a₁ = μ_m + (κ - β_z * (Λ / μ)) := by dsimp [a₁]; rw [ht₂]; ring
  have ha₂ : a₂ = μ_m * (κ - β_z * (Λ / μ)) - β_m * (Λ / μ) * (α_m * (Λ_m / μ_m)) := by
    dsimp [a₂]; rw [zikvRzStar_def, ht₂, ht₃₄]; ring
  rw [ha₁, ha₂]
  dsimp [κ]
  simp only [map_add, map_sub, map_mul, map_zero]
  ring

/-- Printed `4 × 4` block `J₁₁(E_{z_0})` from `Template3.tex:521-530` in coordinate order
`(S, S_m, I_z, I_m)`, containing the printed typos `β_m Λ_m / μ_m` at `(2, 3)` and
`α_m Λ_m μ_m` at `(3, 2)`. -/
noncomputable def zikvDFEJ11Printed (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![-μ, 0, -β_z * Λ / μ, -β_m * Λ / μ],
    ![0, -μ_m, -α_m * Λ_m / μ_m, 0],
    ![0, 0, β_z * Λ / μ - (μ_z + δ_z + μ), β_m * Λ_m / μ_m],
    ![0, 0, α_m * Λ_m * μ_m, -μ_m]]

theorem zikvDFEJ11Printed_def (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvDFEJ11Printed Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = Matrix.of ![
      ![-μ, 0, -β_z * Λ / μ, -β_m * Λ / μ],
      ![0, -μ_m, -α_m * Λ_m / μ_m, 0],
      ![0, 0, β_z * Λ / μ - (μ_z + δ_z + μ), β_m * Λ_m / μ_m],
      ![0, 0, α_m * Λ_m * μ_m, -μ_m]] := by rfl

/-- Printed `2 × 2` lower-right block `D₂₂` from `Template3.tex:541-545`, containing the printed
typo `β_m Λ_m / μ_m` in entry `(0, 1)`. -/
noncomputable def zikvDFED22Printed (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![
    ![β_z * (Λ / μ) - (μ_z + δ_z + μ), β_m * (Λ_m / μ_m)],
    ![α_m * (Λ_m / μ_m), -μ_m]]

theorem zikvDFED22Printed_def (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvDFED22Printed Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m = Matrix.of ![
      ![β_z * (Λ / μ) - (μ_z + δ_z + μ), β_m * (Λ_m / μ_m)],
      ![α_m * (Λ_m / μ_m), -μ_m]] := by rfl

/-- Every entry `zikvJacobian ... x i j` equals the exact `j`-th partial derivative of the `i`-th
coordinate of `zikvField` at `x`. -/
theorem hasDerivAt_coord_zikvField (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (i j : Fin 5) :
    HasDerivAt (fun s : ℝ ↦ zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
        (x + s • EuclideanSpace.single j (1 : ℝ)) i)
      (zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m x i j) 0 := by
  let eⱼ : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single j (1 : ℝ)
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • eⱼ) eⱼ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eⱼ).const_add x
  have hf₀ := (hasFDerivAt_zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
    (x + (0 : ℝ) • eⱼ)).comp_hasDerivAt 0 hline
  rw [zero_smul, add_zero] at hf₀
  have hf : HasDerivAt (fun s : ℝ ↦ zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (x + s • eⱼ))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m x)) eⱼ) 0 :=
    hf₀
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hf
  refine hproj.congr_deriv ?_
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m x)) eⱼ i =
    zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m x i j
  rw [Matrix.toEuclideanCLM_apply_apply]
  have hsum : ∀ k : Fin 5, zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m x i k * eⱼ k =
      if k = j then zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m x i j else 0 := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [eⱼ, EuclideanSpace.single]
    · simp [eⱼ, EuclideanSpace.single, hkj]
  simp [hsum]

/-- Strictly positive parameter counterexample refuting the three printed DFE Jacobian entry typos
in `Template3.tex:527, 529, 542` against the true partial derivatives of `zikvField` at `zikvDFE`
and against the claimed DFE characteristic quadratic `\label{quadratic_Ez0}`
(`Template3.tex:550`). -/
theorem exists_zikvDFEJacobianPrinted_counterexample :
    ∃ Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ,
      0 < Λ ∧ 0 < β_m ∧ 0 < β_z ∧ 0 < μ ∧ 0 < μ_z ∧ 0 < δ_z ∧ 0 < Λ_m ∧ 0 < α_m ∧ 0 < μ_m ∧
      zikvDFEJ11Printed Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 2 3 ≠
        zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m (zikvDFE Λ μ Λ_m μ_m) 1 4 ∧
      zikvDFEJ11Printed Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 3 2 ≠
        zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m (zikvDFE Λ μ Λ_m μ_m) 4 1 ∧
      zikvDFED22Printed Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 0 1 ≠
        zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m (zikvDFE Λ μ Λ_m μ_m) 1 4 ∧
      (zikvDFED22Printed Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m).charpoly ≠
        X ^ 2 + C (μ_m - (μ_z + δ_z + μ) * (2 * zikvRz1 Λ β_z μ μ_z δ_z - 1)) * X +
          C (μ_m * (μ_z + δ_z + μ) * (1 - zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) := by
  refine ⟨1, 1, 1, 1, 1, 1, 4, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp [zikvDFEJ11Printed_def, zikvJacobian_def, zikvDFE_apply_zero]; norm_num
  · simp [zikvDFEJ11Printed_def, zikvJacobian_def, zikvDFE_apply_three]; norm_num
  · simp [zikvDFED22Printed_def, zikvJacobian_def, zikvDFE_apply_zero]; norm_num
  · intro hchar
    have hc0 := congrArg (fun p : ℝ[X] ↦ p.eval 0) hchar
    rw [Matrix.eval_charpoly, Matrix.det_fin_two] at hc0
    simp only [zikvDFED22Printed_def, zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def,
      eval_add, eval_mul, eval_pow, eval_X, eval_C, zero_sub, map_zero] at hc0
    norm_num at hc0

/-- When `R_z* < 1`, the ZIKV Jacobian matrix at `zikvDFE Λ μ Λ_m μ_m` is Hurwitz stable. -/
theorem isHurwitzStable_zikvJacobian_dfe {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hStar : zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1) :
    (zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m (zikvDFE Λ μ Λ_m μ_m)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  have hκ : 0 < μ_z + δ_z + μ := by linarith
  set κ := μ_z + δ_z + μ
  set a₁ := μ_m - κ * (2 * zikvRz1 Λ β_z μ μ_z δ_z - 1)
  set a₂ := μ_m * κ * (1 - zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
  rw [charpoly_zikvJacobian_dfe hμ.ne' hκ.ne' hμ_m.ne'] at hz
  simp only [map_mul, map_pow, aeval_add, aeval_X, aeval_C, mul_eq_zero,
    pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at hz
  rcases hz with (hz1 | hz2) | hz3
  · have hre : z.re + μ = 0 := by simpa using congrArg Complex.re hz1
    linarith
  · have hre : z.re + μ_m = 0 := by simpa using congrArg Complex.re hz2
    linarith
  · have h2r1 := (zikv_lemmaRStar_i hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m hStar).1
    have ha₁ : 0 < a₁ := by
      have hneg : κ * (2 * zikvRz1 Λ β_z μ μ_z δ_z - 1) < 0 :=
        mul_neg_of_pos_of_neg hκ (by linarith)
      dsimp [a₁]; linarith
    have ha₂ : 0 < a₂ := mul_pos (mul_pos hμ_m hκ) (by linarith)
    exact (ODE.forall_re_neg_of_quadratic_iff a₁ a₂).mpr ⟨ha₁, ha₂⟩ z
      (by simpa [Algebra.algebraMap_eq_smul_one, a₁, a₂, κ] using hz3)

/-- Local asymptotic stability of the ZIKV disease-free equilibrium `zikvDFE` when `R_z* < 1`
(`\label{lemma_zikv}` item i). -/
theorem zikv_dfe_las_of_RzStar_lt_one {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hStar : zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1) :
    ODE.IsLocallyAsymptoticallyStable
      (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) (zikvDFE Λ μ Λ_m μ_m) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitzMatrix
    (zikvField_zikvDFE hμ.ne' hμ_m.ne')
    (hasFDerivAt_zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (zikvDFE Λ μ Λ_m μ_m))
    (isHurwitzStable_zikvJacobian_dfe hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m hStar)

/-- Local asymptotic stability of `zikvDFE` stated directly in terms of `R_z < 1`. -/
theorem zikv_dfe_las_of_Rz_lt_one {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hRz : zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1) :
    ODE.IsLocallyAsymptoticallyStable
      (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) (zikvDFE Λ μ Λ_m μ_m) :=
  zikv_dfe_las_of_RzStar_lt_one hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m
    ((zikvRzStar_lt_one_iff_zikvRz_lt_one hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m).mpr hRz)

/-! ### 3. Appendix A.5 Volterra–Lyapunov Function and DFE Global Asymptotic Stability -/

/-- Volterra–Lyapunov function `V*` around the disease-free equilibrium `E_{z_0}` from
Appendix `\label{appendix:A5}` (`Template3.tex:1418`). -/
noncomputable def zikvLyapunov (Λ β_m μ Λ_m μ_m : ℝ) (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (x 0 - (Λ / μ) * Real.log (x 0 * μ / Λ)) + x 1 +
    (β_m * Λ / (μ * μ_m)) * ((x 3 - (Λ_m / μ_m) * Real.log (x 3 * μ_m / Λ_m)) + x 4)

theorem zikvLyapunov_def (Λ β_m μ Λ_m μ_m : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    zikvLyapunov Λ β_m μ Λ_m μ_m x =
      (x 0 - (Λ / μ) * Real.log (x 0 * μ / Λ)) + x 1 +
        (β_m * Λ / (μ * μ_m)) * ((x 3 - (Λ_m / μ_m) * Real.log (x 3 * μ_m / Λ_m)) + x 4) := by
  rfl

/-- Equilibrium value of `zikvLyapunov` at `zikvDFE Λ μ Λ_m μ_m`. -/
@[simp] theorem zikvLyapunov_zikvDFE {Λ β_m μ Λ_m μ_m : ℝ}
    (hΛ : Λ ≠ 0) (hμ : μ ≠ 0) (hΛ_m : Λ_m ≠ 0) (hμ_m : μ_m ≠ 0) :
    zikvLyapunov Λ β_m μ Λ_m μ_m (zikvDFE Λ μ Λ_m μ_m) =
      Λ / μ + (β_m * Λ / (μ * μ_m)) * (Λ_m / μ_m) := by
  rw [zikvLyapunov_def]
  simp only [zikvDFE_apply_zero, zikvDFE_apply_one, zikvDFE_apply_three, zikvDFE_apply_four]
  have h1 : Λ / μ * μ / Λ = 1 := by field_simp [hΛ, hμ]
  have h2 : Λ_m / μ_m * μ_m / Λ_m = 1 := by field_simp [hΛ_m, hμ_m]
  rw [h1, h2, Real.log_one]
  ring

private lemma sub_one_sub_log_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ u - 1 - Real.log u := by
  have h := Real.add_one_le_exp (Real.log u)
  rw [Real.exp_log hu] at h
  linarith

private lemma sub_one_sub_log_eq_zero_iff {u : ℝ} (hu : 0 < u) :
    u - 1 - Real.log u = 0 ↔ u = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hlog : Real.log u ≠ 0 := fun h0 ↦ by
    rcases Real.log_eq_zero.mp h0 with rfl | rfl | rfl <;> first | contradiction | linarith
  have hlt := Real.add_one_lt_exp hlog
  rw [Real.exp_log hu] at hlt
  linarith

/-- Nonnegativity (positive semi-definiteness) of the centered Volterra–Lyapunov function
`zikvLyapunov ... x - zikvLyapunov ... (zikvDFE ...)` on `{x | 0 < x 0 ∧ 0 ≤ x 1 ∧ 0 < x 3 ∧
0 ≤ x 4}`. -/
theorem zikvLyapunov_sub_zikvDFE_nonneg {Λ β_m μ Λ_m μ_m : ℝ}
    {x : EuclideanSpace ℝ (Fin 5)}
    (hΛ : 0 < Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hΛ_m : 0 < Λ_m) (hμ_m : 0 < μ_m)
    (hx0 : 0 < x 0) (hx1 : 0 ≤ x 1) (hx3 : 0 < x 3) (hx4 : 0 ≤ x 4) :
    0 ≤ zikvLyapunov Λ β_m μ Λ_m μ_m x -
      zikvLyapunov Λ β_m μ Λ_m μ_m (zikvDFE Λ μ Λ_m μ_m) := by
  rw [zikvLyapunov_def, zikvLyapunov_zikvDFE hΛ.ne' hμ.ne' hΛ_m.ne' hμ_m.ne']
  have h1 : 0 ≤ x 0 - Λ / μ - (Λ / μ) * Real.log (x 0 * μ / Λ) := by
    have hlog := sub_one_sub_log_nonneg (div_pos (mul_pos hx0 hμ) hΛ)
    have hid : x 0 - Λ / μ - (Λ / μ) * Real.log (x 0 * μ / Λ) =
        (Λ / μ) * (x 0 * μ / Λ - 1 - Real.log (x 0 * μ / Λ)) := by
      field_simp [hΛ.ne', hμ.ne']
    rw [hid]
    exact mul_nonneg (div_pos hΛ hμ).le hlog
  have h2 : 0 ≤ x 3 - Λ_m / μ_m - (Λ_m / μ_m) * Real.log (x 3 * μ_m / Λ_m) := by
    have hlog := sub_one_sub_log_nonneg (div_pos (mul_pos hx3 hμ_m) hΛ_m)
    have hid : x 3 - Λ_m / μ_m - (Λ_m / μ_m) * Real.log (x 3 * μ_m / Λ_m) =
        (Λ_m / μ_m) * (x 3 * μ_m / Λ_m - 1 - Real.log (x 3 * μ_m / Λ_m)) := by
      field_simp [hΛ_m.ne', hμ_m.ne']
    rw [hid]
    exact mul_nonneg (div_pos hΛ_m hμ_m).le hlog
  have hA : 0 ≤ β_m * Λ / (μ * μ_m) := by positivity
  have hdiff :
      (x 0 - Λ / μ * Real.log (x 0 * μ / Λ) + x 1 +
        β_m * Λ / (μ * μ_m) * (x 3 - Λ_m / μ_m * Real.log (x 3 * μ_m / Λ_m) + x 4)) -
        (Λ / μ + β_m * Λ / (μ * μ_m) * (Λ_m / μ_m)) =
      (x 0 - Λ / μ - (Λ / μ) * Real.log (x 0 * μ / Λ)) + x 1 +
        (β_m * Λ / (μ * μ_m)) * ((x 3 - Λ_m / μ_m - (Λ_m / μ_m) * Real.log (x 3 * μ_m / Λ_m)) +
          x 4) := by
    ring
  rw [hdiff]
  nlinarith

/-- Positive-definiteness characterization of the Volterra–Lyapunov minimum: when `0 < β_m`,
`zikvLyapunov ... x = zikvLyapunov ... (zikvDFE ...)` iff `x 0 = Λ / μ`, `x 1 = 0`,
`x 3 = Λ_m / μ_m`, and `x 4 = 0` (Appendix `\label{appendix:A5}`). -/
theorem zikvLyapunov_eq_zikvDFE_iff {Λ β_m μ Λ_m μ_m : ℝ}
    {x : EuclideanSpace ℝ (Fin 5)}
    (hΛ : 0 < Λ) (hβ_m : 0 < β_m) (hμ : 0 < μ) (hΛ_m : 0 < Λ_m) (hμ_m : 0 < μ_m)
    (hx0 : 0 < x 0) (hx1 : 0 ≤ x 1) (hx3 : 0 < x 3) (hx4 : 0 ≤ x 4) :
    zikvLyapunov Λ β_m μ Λ_m μ_m x = zikvLyapunov Λ β_m μ Λ_m μ_m (zikvDFE Λ μ Λ_m μ_m) ↔
      x 0 = Λ / μ ∧ x 1 = 0 ∧ x 3 = Λ_m / μ_m ∧ x 4 = 0 := by
  have hA : 0 < β_m * Λ / (μ * μ_m) := by positivity
  have hlog1 : 0 ≤ x 0 * μ / Λ - 1 - Real.log (x 0 * μ / Λ) :=
    sub_one_sub_log_nonneg (div_pos (mul_pos hx0 hμ) hΛ)
  have hlog2 : 0 ≤ x 3 * μ_m / Λ_m - 1 - Real.log (x 3 * μ_m / Λ_m) :=
    sub_one_sub_log_nonneg (div_pos (mul_pos hx3 hμ_m) hΛ_m)
  have ht1 : 0 ≤ (Λ / μ) * (x 0 * μ / Λ - 1 - Real.log (x 0 * μ / Λ)) :=
    mul_nonneg (div_pos hΛ hμ).le hlog1
  have ht2 : 0 ≤ (β_m * Λ / (μ * μ_m)) *
      ((Λ_m / μ_m) * (x 3 * μ_m / Λ_m - 1 - Real.log (x 3 * μ_m / Λ_m))) :=
    mul_nonneg hA.le (mul_nonneg (div_pos hΛ_m hμ_m).le hlog2)
  have ht4 : 0 ≤ (β_m * Λ / (μ * μ_m)) * x 4 := mul_nonneg hA.le hx4
  have hid :
      zikvLyapunov Λ β_m μ Λ_m μ_m x - zikvLyapunov Λ β_m μ Λ_m μ_m (zikvDFE Λ μ Λ_m μ_m) =
        (Λ / μ) * (x 0 * μ / Λ - 1 - Real.log (x 0 * μ / Λ)) + x 1 +
          (β_m * Λ / (μ * μ_m)) *
            ((Λ_m / μ_m) * (x 3 * μ_m / Λ_m - 1 - Real.log (x 3 * μ_m / Λ_m))) +
          (β_m * Λ / (μ * μ_m)) * x 4 := by
    rw [zikvLyapunov_def, zikvLyapunov_zikvDFE hΛ.ne' hμ.ne' hΛ_m.ne' hμ_m.ne']
    field_simp [hΛ.ne', hμ.ne', hΛ_m.ne', hμ_m.ne']; ring
  constructor
  · intro heq
    have hsum0 : zikvLyapunov Λ β_m μ Λ_m μ_m x -
        zikvLyapunov Λ β_m μ Λ_m μ_m (zikvDFE Λ μ Λ_m μ_m) = 0 := sub_eq_zero.mpr heq
    rw [hid] at hsum0
    have h0a : (Λ / μ) * (x 0 * μ / Λ - 1 - Real.log (x 0 * μ / Λ)) = 0 := by linarith
    have h1a : x 1 = 0 := by linarith
    have h3a : (β_m * Λ / (μ * μ_m)) *
        ((Λ_m / μ_m) * (x 3 * μ_m / Λ_m - 1 - Real.log (x 3 * μ_m / Λ_m))) = 0 := by linarith
    have h4a : (β_m * Λ / (μ * μ_m)) * x 4 = 0 := by linarith
    have hl1 : x 0 * μ / Λ - 1 - Real.log (x 0 * μ / Λ) = 0 :=
      (mul_eq_zero.mp h0a).resolve_left (div_pos hΛ hμ).ne'
    have hl2 : x 3 * μ_m / Λ_m - 1 - Real.log (x 3 * μ_m / Λ_m) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h3a).resolve_left hA.ne')).resolve_left
        (div_pos hΛ_m hμ_m).ne'
    have hx0_eq : x 0 * μ / Λ = 1 :=
      (sub_one_sub_log_eq_zero_iff (div_pos (mul_pos hx0 hμ) hΛ)).mp hl1
    have hx3_eq : x 3 * μ_m / Λ_m = 1 :=
      (sub_one_sub_log_eq_zero_iff (div_pos (mul_pos hx3 hμ_m) hΛ_m)).mp hl2
    refine ⟨?_, h1a, ?_, (mul_eq_zero.mp h4a).resolve_left hA.ne'⟩
    · rw [eq_div_iff hμ.ne']; rw [div_eq_one_iff_eq hΛ.ne'] at hx0_eq; exact hx0_eq
    · rw [eq_div_iff hμ_m.ne']; rw [div_eq_one_iff_eq hΛ_m.ne'] at hx3_eq; exact hx3_eq
  · rintro ⟨h0, h1, h3, h4⟩
    rw [← sub_eq_zero, hid, h0, h1, h3, h4]
    have h1' : Λ / μ * μ / Λ = 1 := by field_simp [hΛ.ne', hμ.ne']
    have h3' : Λ_m / μ_m * μ_m / Λ_m = 1 := by field_simp [hΛ_m.ne', hμ_m.ne']
    rw [h1', h3', Real.log_one]
    ring

/-- Exact orbital derivative identity (within any set `s : Set ℝ`) for `zikvLyapunov` along an
ODE trajectory solving `zikvField` with `0 < x t 0` and `0 < x t 3`
(Appendix `\label{appendix:A5}`, `Template3.tex:1429-1441`). -/
theorem hasDerivWithinAt_zikvLyapunov
    {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m t : ℝ} {s : Set ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hΛ : Λ ≠ 0) (hμ : μ ≠ 0) (hκ : μ_z + δ_z + μ ≠ 0) (hΛ_m : Λ_m ≠ 0) (hμ_m : μ_m ≠ 0)
    (hx0 : 0 < x t 0) (hx3 : 0 < x t 3)
    (hx : HasDerivWithinAt x (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (x t)) s t) :
    HasDerivWithinAt (fun r ↦ zikvLyapunov Λ β_m μ Λ_m μ_m (x r))
      (-(Λ - μ * x t 0) ^ 2 / (μ * x t 0) -
        (β_m * Λ / (μ * μ_m ^ 2)) * (Λ_m - μ_m * x t 3) ^ 2 / x t 3 +
        (μ_z + δ_z + μ) * (zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m - 1) * x t 1) s t := by
  have hd (i : Fin 5) :
      HasDerivWithinAt (fun r ↦ x r i)
        (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (x t) i) s t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hx
  have harg0_ne : x t 0 * μ / Λ ≠ 0 := div_ne_zero (mul_ne_zero hx0.ne' hμ) hΛ
  have harg3_ne : x t 3 * μ_m / Λ_m ≠ 0 := div_ne_zero (mul_ne_zero hx3.ne' hμ_m) hΛ_m
  have hlog0 : HasDerivWithinAt (fun r ↦ Real.log (x r 0 * μ / Λ))
      ((zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (x t) 0 * μ / Λ) *
        (x t 0 * μ / Λ)⁻¹) s t := by
    have h0 := (Real.hasDerivAt_log harg0_ne).comp_hasDerivWithinAt t
      (((hd 0).mul_const μ).div_const Λ)
    exact h0.congr_deriv (mul_comm _ _)
  have hlog3 : HasDerivWithinAt (fun r ↦ Real.log (x r 3 * μ_m / Λ_m))
      ((zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (x t) 3 * μ_m / Λ_m) *
        (x t 3 * μ_m / Λ_m)⁻¹) s t := by
    have h3 := (Real.hasDerivAt_log harg3_ne).comp_hasDerivWithinAt t
      (((hd 3).mul_const μ_m).div_const Λ_m)
    exact h3.congr_deriv (mul_comm _ _)
  have hV : HasDerivWithinAt (fun r ↦ zikvLyapunov Λ β_m μ Λ_m μ_m (x r))
      ((zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (x t) 0 -
        (Λ / μ) * ((zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (x t) 0 * μ / Λ) *
          (x t 0 * μ / Λ)⁻¹)) +
        zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (x t) 1 +
        (β_m * Λ / (μ * μ_m)) * ((zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (x t) 3 -
          (Λ_m / μ_m) * ((zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (x t) 3 * μ_m / Λ_m) *
            (x t 3 * μ_m / Λ_m)⁻¹)) +
          zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (x t) 4)) s t := by
    simpa only [zikvLyapunov_def] using
      (((hd 0).fun_sub (hlog0.const_mul (Λ / μ))).fun_add (hd 1)).fun_add
        ((((hd 3).fun_sub (hlog3.const_mul (Λ_m / μ_m))).fun_add (hd 4)).const_mul
          (β_m * Λ / (μ * μ_m)))
  refine hV.congr_deriv ?_
  simp only [zikvField_apply_zero, zikvField_apply_one, zikvField_apply_three,
    zikvField_apply_four, zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]
  field_simp [hΛ, hμ, hκ, hΛ_m, hμ_m, hx0.ne', hx3.ne']
  ring

/-- Two-sided orbital derivative identity for `zikvLyapunov` along any ODE trajectory solving
`zikvField` with `0 < x t 0` and `0 < x t 3` (Appendix `\label{appendix:A5}`). -/
theorem hasDerivAt_zikvLyapunov
    {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hΛ : Λ ≠ 0) (hμ : μ ≠ 0) (hκ : μ_z + δ_z + μ ≠ 0) (hΛ_m : Λ_m ≠ 0) (hμ_m : μ_m ≠ 0)
    (hx0 : 0 < x t 0) (hx3 : 0 < x t 3)
    (hx : HasDerivAt x (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (x t)) t) :
    HasDerivAt (fun r ↦ zikvLyapunov Λ β_m μ Λ_m μ_m (x r))
      (-(Λ - μ * x t 0) ^ 2 / (μ * x t 0) -
        (β_m * Λ / (μ * μ_m ^ 2)) * (Λ_m - μ_m * x t 3) ^ 2 / x t 3 +
        (μ_z + δ_z + μ) * (zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m - 1) * x t 1) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_zikvLyapunov hΛ hμ hκ hΛ_m hμ_m hx0 hx3 hx.hasDerivWithinAt

/-- Nonpositivity of the Appendix A.5 Volterra–Lyapunov orbital derivative when `R_z* ≤ 1` and
`0 < x t 0`, `0 ≤ x t 1`, `0 < x t 3`. -/
theorem zikvLyapunov_deriv_nonpos {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m s0 s1 s3 : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 ≤ δ_z)
    (hs0 : 0 < s0) (hs1 : 0 ≤ s1) (hs3 : 0 < s3)
    (hStar : zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ≤ 1) :
    -(Λ - μ * s0) ^ 2 / (μ * s0) -
      (β_m * Λ / (μ * μ_m ^ 2)) * (Λ_m - μ_m * s3) ^ 2 / s3 +
      (μ_z + δ_z + μ) * (zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m - 1) * s1 ≤ 0 := by
  have h1 : -(Λ - μ * s0) ^ 2 / (μ * s0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (mul_pos hμ hs0).le
  have h2 : 0 ≤ (β_m * Λ / (μ * μ_m ^ 2)) * (Λ_m - μ_m * s3) ^ 2 / s3 := by positivity
  have hκ : 0 < μ_z + δ_z + μ := by linarith
  have h3 : (μ_z + δ_z + μ) * (zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m - 1) * s1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hκ.le (sub_nonpos.mpr hStar)) hs1
  linarith

private lemma tendsto_zero_of_hasDerivWithinAt_affine_tail {μ : ℝ} {y g : ℝ → ℝ}
    (hμ : 0 < μ) (hy_cont : ContinuousOn y (Ici 0))
    (hy_d : ∀ t ≥ 0, HasDerivWithinAt y (-μ * y t + g t) (Ici t) t)
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg (μ * ε / 2) (by positivity)
  set a : ℝ := max T₀ 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have hg_bd : ∀ s ≥ a, |g s| ≤ μ * ε / 2 := fun s hs ↦ by
    simpa only [Real.dist_eq, sub_zero] using (hT₀ s ((le_max_left _ _).trans hs)).le
  let c : ℝ := μ * ε / 2
  have hc_div : c / μ = ε / 2 := by dsimp [c]; field_simp [hμ.ne']
  have hexp_lim : Tendsto (fun t : ℝ ↦ |y a| * Real.exp (-μ * (t - a))) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -μ * (t - a)) atTop atBot := by
      have h1 : Tendsto (fun t : ℝ ↦ μ * (t - a)) atTop atTop :=
        (tendsto_atTop_add_const_right atTop (-a) tendsto_id).const_mul_atTop hμ
      simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp h1
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp harg)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 2) (half_pos hε)
  refine ⟨max a T₁, fun t ht ↦ ?_⟩
  have hta : a ≤ t := (le_max_left _ _).trans ht
  have htT₁ : T₁ ≤ t := (le_max_right _ _).trans ht
  have hsub : Ici a ⊆ Ici 0 := fun _ hs ↦ ha0.trans hs
  have hy_up := ODE.le_affine_exp_of_hasDerivWithinAt_le (c := c) hμ (hy_cont.mono hsub)
    (fun s hs ↦ hy_d s (ha0.trans hs))
    (fun s hs ↦ by dsimp [c]; linarith [(abs_le.mp (hg_bd s hs)).2]) hta
  have hy_dn := ODE.le_affine_exp_of_hasDerivWithinAt_le (V := fun r ↦ -y r)
    (V' := fun r ↦ -μ * (-y r) + (-g r)) (c := c) hμ (hy_cont.mono hsub).neg
    (fun s hs ↦ (hy_d s (ha0.trans hs)).neg.congr_deriv (by ring))
    (fun s hs ↦ by dsimp [c]; linarith [(abs_le.mp (hg_bd s hs)).1]) hta
  have hexp_le : (c / μ) * (1 - Real.exp (-μ * (t - a))) ≤ ε / 2 := by
    rw [hc_div]
    nlinarith [Real.exp_pos (-μ * (t - a))]
  have hya_exp : |y a| * Real.exp (-μ * (t - a)) < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)] using
      hT₁ t htT₁
  have hup1 : y a * Real.exp (-μ * (t - a)) ≤ |y a| * Real.exp (-μ * (t - a)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have hdn1 : (-y a) * Real.exp (-μ * (t - a)) ≤ |y a| * Real.exp (-μ * (t - a)) :=
    mul_le_mul_of_nonneg_right (neg_le_abs _) (Real.exp_pos _).le
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Global asymptotic stability of `zikvDFE`** in `zikvOmega` when `R_z* < 1`
(`\label{lemma_zikv}` item i, Appendix `\label{appendix:A5}`). -/
theorem zikv_dfe_gas_of_RzStar_lt_one {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hδ_z : 0 ≤ δ_z) (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hStar : zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1) :
    ODE.IsGloballyAsymptoticallyStableIn
      (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
      (zikvOmega Λ μ Λ_m μ_m) (zikvDFE Λ μ Λ_m μ_m) := by
  refine ⟨zikvDFE_mem_zikvOmega hΛ hμ hΛ_m hμ_m,
    (zikv_dfe_las_of_RzStar_lt_one hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m hStar).isLyapunovStable,
    fun x hx hx0 ↦ ?_⟩
  let f := zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  have hx_mem : ∀ t ≥ 0, x t ∈ zikvOmega Λ μ Λ_m μ_m :=
    isPositivelyInvariant_zikvOmega hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m x hx hx0
  have hx_nn : ∀ t ≥ 0, ∀ i : Fin 5, 0 ≤ x t i := fun t ht ↦
    (mem_zikvOmega_iff.mp (hx_mem t ht)).1
  have hx0_le : ∀ t ≥ 0, x t 0 ≤ Λ / μ := fun t ht ↦ by
    have hh := (mem_zikvOmega_iff.mp (hx_mem t ht)).2.1
    linarith [hx_nn t ht 1, hx_nn t ht 2]
  have hx3_le : ∀ t ≥ 0, x t 3 ≤ Λ_m / μ_m := fun t ht ↦ by
    have hm := (mem_zikvOmega_iff.mp (hx_mem t ht)).2.2
    linarith [hx_nn t ht 4]
  have hcoord_c (i : Fin 5) : ContinuousOn (fun t ↦ x t i) (Ici 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx.continuousOn
  have hcoord_d (i : Fin 5) : ∀ t ≥ 0,
      HasDerivWithinAt (fun r ↦ x r i) (f (x t) i) (Ici t) t := fun t ht ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt_Ici ht)
  let κ : ℝ := μ_z + δ_z + μ
  have hκ : 0 < κ := by dsimp [κ]; linarith
  let η : ℝ := κ * (1 - zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
  have hη : 0 < η := mul_pos hκ (by linarith)
  let A₀ : ℝ := β_m * Λ / (μ * μ_m)
  have hA₀ : 0 ≤ A₀ := by positivity
  let M : ℝ := α_m * Λ_m / μ_m + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := η / (2 * M)
  have hδ : 0 < δ := div_pos hη (by positivity)
  let A : ℝ := A₀ + δ
  have hA : 0 < A := by linarith
  let γ : ℝ := min (η / 2) (δ * μ_m / A)
  have hγ : 0 < γ := lt_min (half_pos hη) (div_pos (mul_pos hδ hμ_m) hA)
  let W : ℝ → ℝ := fun t ↦ x t 1 + A * x t 4
  have hW_c : ContinuousOn W (Ici 0) := (hcoord_c 1).add (continuousOn_const.mul (hcoord_c 4))
  have hW_d : ∀ t ≥ 0, HasDerivWithinAt W (f (x t) 1 + A * f (x t) 4) (Ici t) t :=
    fun t ht ↦ (hcoord_d 1 t ht).fun_add ((hcoord_d 4 t ht).const_mul A)
  have hW_le : ∀ t ≥ 0, f (x t) 1 + A * f (x t) 4 ≤ -γ * W t := fun t ht ↦ by
    have hsplit : f (x t) 1 + A * f (x t) 4 =
        (β_z * x t 0 + A * α_m * x t 3 - κ) * x t 1 + (β_m * x t 0 - A * μ_m) * x t 4 := by
      simp only [f, zikvField_apply_one, zikvField_apply_four, κ]; ring
    have hc1 : β_z * x t 0 + A * α_m * x t 3 - κ ≤ -γ := by
      have hbd : β_z * x t 0 + A * α_m * x t 3 - κ ≤
          β_z * (Λ / μ) + A * α_m * (Λ_m / μ_m) - κ := by
        gcongr
        · exact hx0_le t ht
        · exact hx3_le t ht
      have hid : β_z * (Λ / μ) + A * α_m * (Λ_m / μ_m) - κ =
          -η + δ * (α_m * Λ_m / μ_m) := by
        dsimp [η, A, A₀, κ]
        rw [zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]
        field_simp [hμ.ne', hμ_m.ne', hκ.ne']; ring
      have hδM : δ * (α_m * Λ_m / μ_m) ≤ η / 2 := by
        have hleM : α_m * Λ_m / μ_m ≤ M := by dsimp [M]; linarith
        calc δ * (α_m * Λ_m / μ_m) ≤ δ * M := mul_le_mul_of_nonneg_left hleM hδ.le
          _ = η / 2 := by dsimp [δ]; field_simp [hM.ne']
      have hηγ : η / 2 ≥ γ := min_le_left _ _
      linarith
    have hc4 : β_m * x t 0 - A * μ_m ≤ -γ * A := by
      have hbd : β_m * x t 0 - A * μ_m ≤ β_m * (Λ / μ) - A * μ_m := by
        gcongr; exact hx0_le t ht
      have hid : β_m * (Λ / μ) - A * μ_m = -(δ * μ_m) := by
        dsimp [A, A₀]; field_simp [hμ.ne', hμ_m.ne']; ring
      have hγA : γ * A ≤ δ * μ_m := by
        have hle : γ ≤ δ * μ_m / A := min_le_right _ _
        exact (le_div_iff₀ hA).mp hle
      linarith
    have hmul1 : (β_z * x t 0 + A * α_m * x t 3 - κ) * x t 1 ≤ -γ * x t 1 :=
      mul_le_mul_of_nonneg_right hc1 (hx_nn t ht 1)
    have hmul4 : (β_m * x t 0 - A * μ_m) * x t 4 ≤ (-γ * A) * x t 4 :=
      mul_le_mul_of_nonneg_right hc4 (hx_nn t ht 4)
    rw [hsplit]; dsimp [W]; linarith
  have hexp_zero : Tendsto (fun t : ℝ ↦ W 0 * Real.exp (-γ * t)) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ Real.exp (-(γ * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hγ)
    simpa only [mul_zero, neg_mul] using tendsto_const_nhds.mul harg
  have hW_bd : ∀ᶠ t in atTop, W t ≤ W 0 * Real.exp (-γ * t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa only [sub_zero] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_c hW_d hW_le ht
  have hx1_lim : Tendsto (fun t ↦ x t 1) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.mp (eventually_ge_atTop (0 : ℝ))
      (Eventually.of_forall fun t ht ↦ hx_nn t ht 1))
      (by filter_upwards [eventually_ge_atTop (0 : ℝ), hW_bd] with t ht hwt
          dsimp [W] at hwt
          linarith [mul_nonneg hA.le (hx_nn t ht 4)])
      hexp_zero
  have hx4_lim : Tendsto (fun t ↦ x t 4) atTop (𝓝 0) := by
    have hA_exp : Tendsto (fun t : ℝ ↦ (W 0 / A) * Real.exp (-γ * t)) atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ Real.exp (-(γ * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hγ)
      simpa only [mul_zero, neg_mul] using tendsto_const_nhds.mul harg
    refine squeeze_zero' (Eventually.mp (eventually_ge_atTop (0 : ℝ))
      (Eventually.of_forall fun t ht ↦ hx_nn t ht 4)) ?_ hA_exp
    filter_upwards [eventually_ge_atTop (0 : ℝ), hW_bd] with t ht hwt
    have hx4_le_div : x t 4 ≤ W t / A := by
      rw [le_div_iff₀ hA]; dsimp [W]; linarith [hx_nn t ht 1]
    exact hx4_le_div.trans (by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hA]; exact hwt)
  have hx0_lim : Tendsto (fun t ↦ x t 0) atTop (𝓝 (Λ / μ)) := by
    let y₀ : ℝ → ℝ := fun t ↦ x t 0 - Λ / μ
    let g₀ : ℝ → ℝ := fun t ↦ -(β_m * x t 4 + β_z * x t 1) * x t 0
    have hy₀_d : ∀ t ≥ 0, HasDerivWithinAt y₀ (-μ * y₀ t + g₀ t) (Ici t) t := fun t ht ↦ by
      refine ((hcoord_d 0 t ht).sub_const (Λ / μ)).congr_deriv ?_
      simp only [f, zikvField_apply_zero, y₀, g₀]
      field_simp [hμ.ne']; ring
    have hg₀_lim : Tendsto g₀ atTop (𝓝 0) := by
      have hup : Tendsto (fun t ↦ (β_m * x t 4 + β_z * x t 1) * (Λ / μ)) atTop (𝓝 0) := by
        simpa using ((hx4_lim.const_mul β_m).add (hx1_lim.const_mul β_z)).mul_const (Λ / μ)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hup
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      have h1 : 0 ≤ β_m * x t 4 + β_z * x t 1 :=
        add_nonneg (mul_nonneg hβ_m (hx_nn t ht 4)) (mul_nonneg hβ_z (hx_nn t ht 1))
      rw [abs_of_nonneg h1, abs_of_nonneg (hx_nn t ht 0)]
      exact mul_le_mul_of_nonneg_left (hx0_le t ht) h1
    have hy₀_lim := tendsto_zero_of_hasDerivWithinAt_affine_tail hμ
      ((hcoord_c 0).sub continuousOn_const) hy₀_d hg₀_lim
    have hlim := hy₀_lim.add_const (Λ / μ)
    rw [zero_add] at hlim
    exact hlim.congr fun t ↦ sub_add_cancel (x t 0) (Λ / μ)
  have hx2_lim : Tendsto (fun t ↦ x t 2) atTop (𝓝 0) := by
    have hy₂_d : ∀ t ≥ 0, HasDerivWithinAt (fun r ↦ x r 2) (-μ * x t 2 + δ_z * x t 1) (Ici t) t :=
      fun t ht ↦ (hcoord_d 2 t ht).congr_deriv (by simp [f, zikvField_apply_two]; ring)
    exact tendsto_zero_of_hasDerivWithinAt_affine_tail hμ (hcoord_c 2) hy₂_d
      (by simpa using hx1_lim.const_mul δ_z)
  have hx3_lim : Tendsto (fun t ↦ x t 3) atTop (𝓝 (Λ_m / μ_m)) := by
    let y₃ : ℝ → ℝ := fun t ↦ x t 3 - Λ_m / μ_m
    let g₃ : ℝ → ℝ := fun t ↦ -α_m * x t 1 * x t 3
    have hy₃_d : ∀ t ≥ 0, HasDerivWithinAt y₃ (-μ_m * y₃ t + g₃ t) (Ici t) t := fun t ht ↦ by
      refine ((hcoord_d 3 t ht).sub_const (Λ_m / μ_m)).congr_deriv ?_
      simp only [f, zikvField_apply_three, y₃, g₃]
      field_simp [hμ_m.ne']; ring
    have hg₃_lim : Tendsto g₃ atTop (𝓝 0) := by
      have hup : Tendsto (fun t ↦ α_m * x t 1 * (Λ_m / μ_m)) atTop (𝓝 0) := by
        simpa using (hx1_lim.const_mul α_m).mul_const (Λ_m / μ_m)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hup
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hα_m,
        abs_of_nonneg (hx_nn t ht 1), abs_of_nonneg (hx_nn t ht 3)]
      exact mul_le_mul_of_nonneg_left (hx3_le t ht) (mul_nonneg hα_m (hx_nn t ht 1))
    have hy₃_lim := tendsto_zero_of_hasDerivWithinAt_affine_tail hμ_m
      ((hcoord_c 3).sub continuousOn_const) hy₃_d hg₃_lim
    have hlim := hy₃_lim.add_const (Λ_m / μ_m)
    rw [zero_add] at hlim
    exact hlim.congr fun t ↦ sub_add_cancel (x t 3) (Λ_m / μ_m)
  let e : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] (Fin 5 → ℝ) := EuclideanSpace.equiv (Fin 5) ℝ
  have hpi : Tendsto (fun t ↦ e (x t)) atTop (𝓝 (e (zikvDFE Λ μ Λ_m μ_m))) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [e, zikvDFE_apply_zero] using hx0_lim
    · simpa [e, zikvDFE_apply_one] using hx1_lim
    · simpa [e, zikvDFE_apply_two] using hx2_lim
    · simpa [e, zikvDFE_apply_three] using hx3_lim
    · simpa [e, zikvDFE_apply_four] using hx4_lim
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    (e.symm.continuous.tendsto (e (zikvDFE Λ μ Λ_m μ_m))).comp hpi

/-- Global asymptotic stability of `zikvDFE` in `zikvOmega` stated directly in terms of `R_z < 1`.
-/
theorem zikv_dfe_gas_of_Rz_lt_one {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 ≤ Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hδ_z : 0 ≤ δ_z) (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    (hRz : zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1) :
    ODE.IsGloballyAsymptoticallyStableIn
      (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
      (zikvOmega Λ μ Λ_m μ_m) (zikvDFE Λ μ Λ_m μ_m) :=
  zikv_dfe_gas_of_RzStar_lt_one hΛ hβ_m hβ_z hμ hμ_z hδ_z hΛ_m hα_m hμ_m
    ((zikvRzStar_lt_one_iff_zikvRz_lt_one hΛ hβ_m hμ hμ_z hδ_z hΛ_m hα_m hμ_m).mpr hRz)

/-! ### 4. Endemic Characteristic Polynomial, Routh–Hurwitz Stability, and Endemic LAS -/

/-- Exact factored characteristic polynomial of `zikvJacobian` at the endemic equilibrium
`zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m` (`\label{polynimial-quadratic-endemic-zikv}`,
`Template3.tex:666`), using the equilibrium identity `t₃ * t₄ = μ_m * (κ - t₂)`. -/
theorem charpoly_zikvJacobian_endemic {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_z : 0 < β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z) (hδ_z : 0 < δ_z)
    (hα_m : 0 < α_m) (hμ_m : 0 < μ_m)
    (hStar : 1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) :
    let e := zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
    let κ := μ_z + δ_z + μ
    let t₁ := β_m * e 4 + β_z * e 1
    let t₂ := β_z * e 0
    let t₅ := α_m * e 1
    let d₂ := κ - t₂
    let b₁ := t₁ + μ + d₂ + t₅ + μ_m
    let b₂ := t₁ * (κ + t₅ + μ_m) + μ * (d₂ + t₅ + μ_m) + d₂ * t₅
    let b₃ := t₁ * κ * t₅ + μ * d₂ * t₅ + t₁ * μ_m * κ
    (zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m e).charpoly =
      (X + C μ) * (X + C μ_m) * (X ^ 3 + C b₁ * X ^ 2 + C b₂ * X + C b₃) := by
  intro e κ t₁ t₂ t₅ d₂ b₁ b₂ b₃
  obtain ⟨hr_pos, _⟩ := zikvRStar_pos_and_lt_zikvRmax hΛ hβ_z hμ hμ_z hδ_z hα_m hμ_m hStar
  have he1_pos : 0 < e 1 := by
    dsimp [e]; rw [zikvEndemic_apply_one]; positivity
  have heq := zikvField_zikvEndemic (β_m := β_m) (Λ_m := Λ_m)
    hΛ hβ_z hμ hμ_z hδ_z hα_m hμ_m hStar
  have heq1 : (β_m * e 4 + β_z * e 1) * e 0 - (μ_z + δ_z + μ) * e 1 = 0 := by
    simpa [e, zikvField_apply_one] using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 1) heq
  have heq4 : α_m * e 1 * e 3 - μ_m * e 4 = 0 := by
    simpa [e, zikvField_apply_four] using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 4) heq
  have hd₂_eq : d₂ * e 1 = (β_m * e 0) * e 4 := by
    dsimp [d₂, κ, t₂]; linarith
  have ht₃₄ : (β_m * e 0) * (α_m * e 3) = μ_m * d₂ := by
    apply mul_right_cancel₀ he1_pos.ne'
    calc (β_m * e 0) * (α_m * e 3) * e 1
        = (β_m * e 0) * (α_m * e 1 * e 3) := by ring
      _ = (β_m * e 0) * (μ_m * e 4) := by rw [sub_eq_zero.mp heq4]
      _ = μ_m * ((β_m * e 0) * e 4) := by ring
      _ = μ_m * (d₂ * e 1) := by rw [hd₂_eq]
      _ = μ_m * d₂ * e 1 := by ring
  rw [charpoly_zikvJacobian]
  change (X + C μ) * (X + C μ_m) *
      (((X + C (t₁ + μ)) * (X + C d₂) + C (t₁ * t₂)) * (X + C (t₅ + μ_m)) -
        (X + C μ) * C ((β_m * e 0) * (α_m * e 3))) =
    (X + C μ) * (X + C μ_m) * (X ^ 3 + C b₁ * X ^ 2 + C b₂ * X + C b₃)
  rw [ht₃₄]
  have hκ_eq : κ = t₂ + d₂ := by dsimp [d₂]; ring
  dsimp [b₁, b₂, b₃]
  rw [hκ_eq]
  simp only [map_add, map_mul]
  ring

/-- Unconditional positivity of all cubic Routh–Hurwitz invariants `0 < b₁`, `0 < b₂`, `0 < b₃`,
and `b₃ < b₁ * b₂` at `zikvEndemic` whenever `1 < R_z*` (without requiring `2 * R_{z_1} < 1`,
tightening `Template3.tex:670-678`). -/
theorem zikvEndemic_routhHurwitz_pos {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 < β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hδ_z : 0 < δ_z) (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 < α_m) (hμ_m : 0 < μ_m)
    (hStar : 1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) :
    let e := zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
    let κ := μ_z + δ_z + μ
    let t₁ := β_m * e 4 + β_z * e 1
    let t₂ := β_z * e 0
    let t₅ := α_m * e 1
    let d₂ := κ - t₂
    let b₁ := t₁ + μ + d₂ + t₅ + μ_m
    let b₂ := t₁ * (κ + t₅ + μ_m) + μ * (d₂ + t₅ + μ_m) + d₂ * t₅
    let b₃ := t₁ * κ * t₅ + μ * d₂ * t₅ + t₁ * μ_m * κ
    0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ b₃ < b₁ * b₂ := by
  intro e κ t₁ t₂ t₅ d₂ b₁ b₂ b₃
  obtain ⟨hr_pos, hr_lt⟩ := zikvRStar_pos_and_lt_zikvRmax hΛ hβ_z hμ hμ_z hδ_z hα_m hμ_m hStar
  have hrm_pos : 0 < zikvRmax Λ μ μ_z δ_z := by
    rw [zikvRmax_def]; exact mul_pos (div_pos hΛ hμ) (div_pos hδ_z (by linarith))
  have he0_pos : 0 < e 0 := by
    dsimp [e]; rw [zikvEndemic_apply_zero]
    exact mul_pos (div_pos hΛ hμ) (sub_pos.mpr ((div_lt_one hrm_pos).mpr hr_lt))
  have he1_pos : 0 < e 1 := by
    dsimp [e]; rw [zikvEndemic_apply_one]; positivity
  have he4_nn : 0 ≤ e 4 := by
    dsimp [e]; rw [zikvEndemic_apply_four]
    have hD : 0 < μ_m * δ_z + α_m * μ * zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by positivity
    positivity
  have heq := zikvField_zikvEndemic (β_m := β_m) (Λ_m := Λ_m)
    hΛ hβ_z hμ hμ_z hδ_z hα_m hμ_m hStar
  have heq1 : (β_m * e 4 + β_z * e 1) * e 0 - (μ_z + δ_z + μ) * e 1 = 0 := by
    simpa [e, zikvField_apply_one] using congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 1) heq
  have hd₂_nn : 0 ≤ d₂ := by
    have hprod : 0 ≤ d₂ * e 1 := by
      have hid : d₂ * e 1 = β_m * e 4 * e 0 := by dsimp [d₂, κ, t₂]; linarith
      rw [hid]
      exact mul_nonneg (mul_nonneg hβ_m he4_nn) he0_pos.le
    exact nonneg_of_mul_nonneg_left hprod he1_pos
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have ht₁_pos : 0 < t₁ := by
    have h1 : 0 ≤ β_m * e 4 := mul_nonneg hβ_m he4_nn
    have h2 : 0 < β_z * e 1 := mul_pos hβ_z he1_pos
    dsimp [t₁]; linarith
  have ht₅_pos : 0 < t₅ := mul_pos hα_m he1_pos
  have hb₁ : 0 < b₁ := by dsimp [b₁]; linarith
  have hb₂ : 0 < b₂ := by
    have h1 : 0 < t₁ * (κ + t₅ + μ_m) := mul_pos ht₁_pos (by linarith)
    have h2 : 0 < μ * (d₂ + t₅ + μ_m) := mul_pos hμ (by linarith)
    have h3 : 0 ≤ d₂ * t₅ := mul_nonneg hd₂_nn ht₅_pos.le
    dsimp [b₂]; linarith
  have hb₃ : 0 < b₃ := by
    have h1 : 0 < t₁ * κ * t₅ := mul_pos (mul_pos ht₁_pos hκ_pos) ht₅_pos
    have h2 : 0 ≤ μ * d₂ * t₅ := mul_nonneg (mul_nonneg hμ.le hd₂_nn) ht₅_pos.le
    have h3 : 0 < t₁ * μ_m * κ := mul_pos (mul_pos ht₁_pos hμ_m) hκ_pos
    dsimp [b₃]; linarith
  have hrouth : b₁ * b₂ - b₃ =
      (t₁ + μ + d₂) * b₂ + (t₅ + μ_m) ^ 2 * (t₁ + μ) + μ_m * μ * d₂ +
        (t₅ + μ_m) * d₂ * t₅ := by
    dsimp [b₁, b₂, b₃]; ring
  have hrouth_pos : 0 < b₁ * b₂ - b₃ := by
    rw [hrouth]
    have h1 : 0 < (t₁ + μ + d₂) * b₂ := mul_pos (by linarith) hb₂
    have h2 : 0 < (t₅ + μ_m) ^ 2 * (t₁ + μ) := mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
    have h3 : 0 ≤ μ_m * μ * d₂ := mul_nonneg (mul_nonneg hμ_m.le hμ.le) hd₂_nn
    have h4 : 0 ≤ (t₅ + μ_m) * d₂ * t₅ := mul_nonneg (mul_nonneg (by linarith) hd₂_nn) ht₅_pos.le
    linarith
  exact ⟨hb₁, hb₂, hb₃, by linarith⟩

/-- When `1 < R_z*`, the ZIKV Jacobian matrix at `zikvEndemic` is Hurwitz stable (via the cubic
Routh–Hurwitz criterion `Polynomial.forall_re_neg_of_aeval_cubic_iff`). -/
theorem isHurwitzStable_zikvJacobian_endemic {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 < β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hδ_z : 0 < δ_z) (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 < α_m) (hμ_m : 0 < μ_m)
    (hStar : 1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) :
    (zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m
      (zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [charpoly_zikvJacobian_endemic hΛ hβ_z hμ hμ_z hδ_z hα_m hμ_m hStar] at hz
  have hrh := zikvEndemic_routhHurwitz_pos hΛ hβ_m hβ_z hμ hμ_z hδ_z hΛ_m hα_m hμ_m hStar
  simp only [map_mul, mul_eq_zero] at hz
  rcases hz with (hz1 | hz2) | hz3
  · have hre : z.re + μ = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Complex.re hz1
    linarith
  · have hre : z.re + μ_m = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Complex.re hz2
    linarith
  · exact (Polynomial.forall_re_neg_of_aeval_cubic_iff _ _ _).mpr hrh z hz3

/-- **Local asymptotic stability of the ZIKV endemic equilibrium `zikvEndemic`** when `1 < R_z*`
(`\label{lemma_zikv}` item ii, without needing `2 * R_{z_1} < 1`). -/
theorem zikv_endemic_las_of_RzStar_gt_one {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 < β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hδ_z : 0 < δ_z) (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 < α_m) (hμ_m : 0 < μ_m)
    (hStar : 1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) :
    ODE.IsLocallyAsymptoticallyStable
      (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
      (zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitzMatrix
    (zikvField_zikvEndemic hΛ hβ_z hμ hμ_z hδ_z hα_m hμ_m hStar)
    (hasFDerivAt_zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
      (zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m))
    (isHurwitzStable_zikvJacobian_endemic hΛ hβ_m hβ_z hμ hμ_z hδ_z hΛ_m hα_m hμ_m hStar)

/-- Local asymptotic stability of `zikvEndemic` stated directly in terms of `1 < R_z`. -/
theorem zikv_endemic_las_of_Rz_gt_one {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 < β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hδ_z : 0 < δ_z) (hΛ_m : 0 ≤ Λ_m) (hα_m : 0 < α_m) (hμ_m : 0 < μ_m)
    (hRz : 1 < zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) :
    ODE.IsLocallyAsymptoticallyStable
      (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
      (zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) :=
  zikv_endemic_las_of_RzStar_gt_one hΛ hβ_m hβ_z hμ hμ_z hδ_z hΛ_m hα_m hμ_m
    ((one_lt_zikvRzStar_iff_one_lt_zikvRz hΛ.le hβ_m hμ hμ_z hδ_z.le hΛ_m hα_m.le hμ_m).mpr hRz)

/-- Summary of Section `\label{sec-zikv-only}` (`\label{lemma_zikv}`, `Template3.tex:680-691`):
`zikvDFE` is always an equilibrium in `zikvOmega`; when `1 < R_z*`, `zikvEndemic` exists as a
strictly positive equilibrium in `zikvOmega`; when `R_z* < 1`, `zikvDFE` is LAS and GAS in
`zikvOmega`; and when `1 < R_z*`, `zikvEndemic` is LAS. -/
theorem zikv_proposition_lemma_zikv {Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 < β_z) (hμ : 0 < μ) (hμ_z : 0 ≤ μ_z)
    (hδ_z : 0 < δ_z) (hΛ_m : 0 < Λ_m) (hα_m : 0 < α_m) (hμ_m : 0 < μ_m) :
    (zikvDFE Λ μ Λ_m μ_m ∈ zikvOmega Λ μ Λ_m μ_m ∧
      zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m (zikvDFE Λ μ Λ_m μ_m) = 0) ∧
    (zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1 →
      ODE.IsLocallyAsymptoticallyStable
        (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) (zikvDFE Λ μ Λ_m μ_m) ∧
      ODE.IsGloballyAsymptoticallyStableIn
        (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
        (zikvOmega Λ μ Λ_m μ_m) (zikvDFE Λ μ Λ_m μ_m)) ∧
    (1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m →
      zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ∈ zikvOmega Λ μ Λ_m μ_m ∧
      (∀ i : Fin 5, 0 < zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m i) ∧
      zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
        (zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) = 0 ∧
      ODE.IsLocallyAsymptoticallyStable
        (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
        (zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) := by
  refine ⟨⟨zikvDFE_mem_zikvOmega hΛ.le hμ hΛ_m.le hμ_m, zikvField_zikvDFE hμ.ne' hμ_m.ne'⟩,
    fun hlt ↦ ⟨zikv_dfe_las_of_RzStar_lt_one hΛ.le hβ_m hμ hμ_z hδ_z.le hΛ_m.le hα_m.le hμ_m hlt,
      zikv_dfe_gas_of_RzStar_lt_one hΛ.le hβ_m hβ_z.le hμ hμ_z hδ_z.le hΛ_m.le hα_m.le hμ_m hlt⟩,
    fun hgt ↦ ⟨zikvEndemic_mem_zikvOmega hΛ hβ_z hμ hμ_z hδ_z hΛ_m hα_m hμ_m hgt,
      zikvEndemic_pos hΛ hβ_z hμ hμ_z hδ_z hΛ_m hα_m hμ_m hgt,
      zikvField_zikvEndemic hΛ hβ_z hμ hμ_z hδ_z hα_m hμ_m hgt,
      zikv_endemic_las_of_RzStar_gt_one hΛ hβ_m hβ_z hμ hμ_z hδ_z hΛ_m.le hα_m hμ_m hgt⟩⟩

/-- Non-vacuity parameter witnesses verifying joint satisfiability of the subcritical DFE GAS
regime (`R_z* < 1`) and both supercritical endemic LAS regimes (`1 < R_z*` with `2 R_{z_1} < 1`
and with `1 < 2 R_{z_1}`). -/
theorem zikv_stability_nonvacuous_witnesses :
    (∃ Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ,
      0 < Λ ∧ 0 < β_m ∧ 0 < β_z ∧ 0 < μ ∧ 0 < μ_z ∧ 0 < δ_z ∧ 0 < Λ_m ∧ 0 < α_m ∧ 0 < μ_m ∧
      zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m < 1 ∧
      ODE.IsGloballyAsymptoticallyStableIn
        (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
        (zikvOmega Λ μ Λ_m μ_m) (zikvDFE Λ μ Λ_m μ_m)) ∧
    (∃ Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ,
      0 < Λ ∧ 0 < β_m ∧ 0 < β_z ∧ 0 < μ ∧ 0 < μ_z ∧ 0 < δ_z ∧ 0 < Λ_m ∧ 0 < α_m ∧ 0 < μ_m ∧
      1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ∧
      2 * zikvRz1 Λ β_z μ μ_z δ_z < 1 ∧
      ODE.IsLocallyAsymptoticallyStable
        (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
        (zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) ∧
    (∃ Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ,
      0 < Λ ∧ 0 < β_m ∧ 0 < β_z ∧ 0 < μ ∧ 0 < μ_z ∧ 0 < δ_z ∧ 0 < Λ_m ∧ 0 < α_m ∧ 0 < μ_m ∧
      1 < zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m ∧
      1 < 2 * zikvRz1 Λ β_z μ μ_z δ_z ∧
      ODE.IsLocallyAsymptoticallyStable
        (zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)
        (zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) := by
  refine ⟨⟨1, 1, 1, 2, 1, 1, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩,
    ⟨1, 4, 1, 1, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩,
    ⟨3, 3, 2, 1, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩⟩
  · rw [zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]; norm_num
  · exact zikv_dfe_gas_of_RzStar_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]; norm_num)
  · rw [zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]; norm_num
  · rw [zikvRz1_def]; norm_num
  · exact zikv_endemic_las_of_RzStar_gt_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]; norm_num)
  · rw [zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]; norm_num
  · rw [zikvRz1_def]; norm_num
  · exact zikv_endemic_las_of_RzStar_gt_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [zikvRzStar_def, zikvRz1_def, zikvRz2Bar_def]; norm_num)

end Papers.arxiv_2309_12385
