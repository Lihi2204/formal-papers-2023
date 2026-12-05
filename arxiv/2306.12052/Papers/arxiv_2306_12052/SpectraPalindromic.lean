module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cailing Yao, Bingzhe Hou, Xiaoqi Feng,
   "Some invariants of $U(1,1;\mathbb{H})$ and diagonalization", arXiv:2306.12052 (v1),
   https://arxiv.org/abs/2306.12052. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.JordanForm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2306_12052.Invariants

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Palindromic Quartic Characteristic Polynomial and Joukowsky Reductions on $U(1,1;\mathbb{H})$

This module establishes the characteristic-polynomial and Joukowsky-equation infrastructure for the
right spectrum of matrices $T \in U(1,1;\mathbb{H})$ in Section 2.2 of Cailing Yao, Bingzhe Hou,
and Xiaoqi Feng, *Some invariants of $U(1,1;\mathbb{H})$ and diagonalization*
(`arXiv:2306.12052v1`), under standard Lean axioms:

1. **Determinant and palindromic quartic characteristic polynomial of $T^\mathbb{C}$**:
   Proves $\det(T^\mathbb{C}) = 1$ via block Schur-complement factorization and computes all five
   coefficients of $\chi_{T^\mathbb{C}}(X)$ in terms of $a_0 + d_0$ and $\triangle(T)$.
2. **Joukowsky reduction of $\sigma_R(T)$ and trace-discriminant bounds**:
   Reduces $s \in \sigma_R(T)$ to $(z + z^{-1} - (a_0 + d_0))^2 + \triangle(T) = 0$ on
   $z = \mathrm{stdUpperHalfRep}(s)$, and proves the sharp inequalities relating $|a_0 + d_0|$ and
   $\triangle(T)$ across $U(1,1;\mathbb{H})$.
3. **Real and complex Joukowsky quadratic root characterizations**:
   Classifies the solutions of $z + z^{-1} = u$ and $(z + z^{-1} - \alpha)^2 + \Delta = 0$
   ($\Delta > 0$) by norm and real part, including the exact $\mathrm{sgn}(\alpha)$ correlation.

## Main declarations

* `Papers.arxiv_2306_12052.det_quatToComplex_u11h`
* `Papers.arxiv_2306_12052.charpoly_quatToComplex_u11h`
* `Papers.arxiv_2306_12052.mem_rightEigenvalues_iff_root_palindromic_u11h`
* `Papers.arxiv_2306_12052.deltaExt_u11h_real_bounds`
* `Papers.arxiv_2306_12052.complex_inv_add_self_eq_real_iff`
* `Papers.arxiv_2306_12052.complex_inv_add_self_sq_add_pos_iff`

## Source correspondence

* `main.tex`, Section 2.2 (lines 574–627): algebraic foundation for
  the Cao–Parker–Wang right-spectrum classification and the unified right-spectrum formula on
  $U(1,1;\mathbb{H})$.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2306_12052

section Section22Palindromic

private theorem quat_norm_sq_eq' (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

private theorem quat_norm_eq_one_iff (q : ℍ[ℝ]) : ‖q‖ = 1 ↔ ‖q‖ ^ 2 = 1 :=
  ⟨fun h ↦ by rw [h, one_pow],
   fun h ↦ (sq_eq_sq₀ (norm_nonneg q) zero_le_one).mp (by simpa using h)⟩


private theorem det_quatToComplex_fin_two_diag (p q : ℍ[ℝ]) :
    (Matrix.diagonal ![p, q]).quatToComplex.det =
      ((‖p‖ ^ 2 * ‖q‖ ^ 2 : ℝ) : ℂ) := by
  let e : (Fin 2 ⊕ Fin 2) ≃ (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) :=
    { toFun := fun x ↦ match x with
        | Sum.inl 0 => Sum.inl (Sum.inl 0)
        | Sum.inr 0 => Sum.inl (Sum.inr 0)
        | Sum.inl 1 => Sum.inr (Sum.inl 0)
        | Sum.inr 1 => Sum.inr (Sum.inr 0)
      invFun := fun y ↦ match y with
        | Sum.inl (Sum.inl _) => Sum.inl 0
        | Sum.inl (Sum.inr _) => Sum.inr 0
        | Sum.inr (Sum.inl _) => Sum.inl 1
        | Sum.inr (Sum.inr _) => Sum.inr 1
      left_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl
      right_inv := fun y ↦ by rcases y with (i | i) | (i | i) <;> fin_cases i <;> rfl }
  let P1 := Matrix.of fun _ _ : Fin 1 ↦ p
  let P2 := Matrix.of fun _ _ : Fin 1 ↦ q
  have hre : ((Matrix.diagonal ![p, q]).quatToComplex).submatrix e.symm e.symm =
      Matrix.fromBlocks P1.quatToComplex 0 0 P2.quatToComplex := by
    ext (i | i) (j | j)
    · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [e, P1, Matrix.quatToComplex_inl_inl, Matrix.quatToComplex_inl_inr,
          Matrix.quatToComplex_inr_inl, Matrix.quatToComplex_inr_inr]
    · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [e]
    · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [e]
    · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [e, P2, Matrix.quatToComplex_inl_inl, Matrix.quatToComplex_inl_inr,
          Matrix.quatToComplex_inr_inl, Matrix.quatToComplex_inr_inr]
  rw [← Matrix.det_submatrix_equiv_self e.symm, hre, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_quatToComplex_fin_one, Matrix.det_quatToComplex_fin_one]
  rw [Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq, ← sq]
  simp

/-- For every $T \in U(1,1;\mathbb{H})$, the $4 \times 4$ complex adjoint matrix $T^\mathbb{C}$
has determinant $1$. -/
theorem det_quatToComplex_u11h {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) : T.quatToComplex.det = 1 := by
  obtain ⟨had, _, hac, h4, _⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  set a := T 0 0; set b := T 0 1; set c := T 1 0; set d := T 1 1
  have ha_norm : ‖a‖ ^ 2 = 1 + ‖c‖ ^ 2 := by
    have : ‖a‖ ^ 2 - ‖c‖ ^ 2 = 1 := hac; linarith
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at ha_norm
    nlinarith [sq_nonneg ‖c‖]
  have ha_mul_inv : a⁻¹ = (‖a‖ ^ 2)⁻¹ • star a := by
    have h1 : (‖a‖ ^ 2)⁻¹ • star a * a = 1 := by
      have hsa : star a * a = (((‖a‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
      rw [smul_mul_assoc, hsa, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul,
        inv_mul_cancel₀ (by positivity), Quaternion.coe_one]
    exact inv_eq_of_mul_eq_one_left h1
  have hschur : d - c * a⁻¹ * b = (‖a‖ ^ 2)⁻¹ • d := by
    have hca : c * a⁻¹ * b = (‖c‖ ^ 2 / ‖a‖ ^ 2) • d := by
      calc
        c * a⁻¹ * b = c * ((‖a‖ ^ 2)⁻¹ • star a) * b := by rw [ha_mul_inv]
        _ = (‖a‖ ^ 2)⁻¹ • (c * (star a * b)) := by
              rw [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = (‖a‖ ^ 2)⁻¹ • (c * (star c * d)) := by rw [h4]
        _ = (‖a‖ ^ 2)⁻¹ • ((c * star c) * d) := by rw [← mul_assoc]
        _ = (‖a‖ ^ 2)⁻¹ • ((((‖c‖ ^ 2 : ℝ)) : ℍ[ℝ]) * d) := by
              have hc : c * star c = (((‖c‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
                rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
              rw [hc]
        _ = (‖c‖ ^ 2 / ‖a‖ ^ 2) • d := by
              rw [Quaternion.coe_mul_eq_smul, smul_smul, div_eq_inv_mul, mul_comm]
    rw [hca]
    have h1 : (1 - ‖c‖ ^ 2 / ‖a‖ ^ 2 : ℝ) = (‖a‖ ^ 2)⁻¹ := by
      field_simp [show ‖a‖ ^ 2 ≠ 0 by positivity]
      linarith
    calc
      d - (‖c‖ ^ 2 / ‖a‖ ^ 2) • d = (1 : ℝ) • d - (‖c‖ ^ 2 / ‖a‖ ^ 2) • d := by rw [one_smul]
      _ = (1 - ‖c‖ ^ 2 / ‖a‖ ^ 2 : ℝ) • d := (sub_smul _ _ _).symm
      _ = (‖a‖ ^ 2)⁻¹ • d := by rw [h1]
  let L : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![1, 0; c * a⁻¹, 1]
  let D : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![a, (‖a‖ ^ 2)⁻¹ • d]
  let U : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := !![1, a⁻¹ * b; 0, 1]
  have hLDU : T = L * D * U := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, L, D, U, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        mul_one, one_mul, mul_zero, zero_mul, add_zero]
      rfl
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, L, D, U, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        mul_one, one_mul, zero_mul, add_zero]
      rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, L, D, U, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero]
      rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
    · simp only [Fin.mk_one, Fin.isValue, L, D, U, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), mul_one, one_mul, mul_zero,
        add_zero, zero_add]
      rw [mul_assoc (c * a⁻¹) a (a⁻¹ * b), ← mul_assoc a a⁻¹ b, mul_inv_cancel₀ ha0, one_mul]
      change d = c * a⁻¹ * b + (‖a‖ ^ 2)⁻¹ • d
      calc
        d = c * a⁻¹ * b + (d - c * a⁻¹ * b) := by abel
        _ = c * a⁻¹ * b + (‖a‖ ^ 2)⁻¹ • d := by rw [hschur]
  let eb : (Fin 2 ⊕ Fin 2) ≃ (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) :=
    { toFun := fun x ↦ match x with
        | Sum.inl 0 => Sum.inl (Sum.inl 0)
        | Sum.inr 0 => Sum.inl (Sum.inr 0)
        | Sum.inl 1 => Sum.inr (Sum.inl 0)
        | Sum.inr 1 => Sum.inr (Sum.inr 0)
      invFun := fun y ↦ match y with
        | Sum.inl (Sum.inl _) => Sum.inl 0
        | Sum.inl (Sum.inr _) => Sum.inr 0
        | Sum.inr (Sum.inl _) => Sum.inl 1
        | Sum.inr (Sum.inr _) => Sum.inr 1
      left_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl
      right_inv := fun y ↦ by rcases y with (i | i) | (i | i) <;> fin_cases i <;> rfl }
  let I1 : Matrix (Fin 1) (Fin 1) ℍ[ℝ] := 1
  have hL_det : L.quatToComplex.det = 1 := by
    let B21 := Matrix.of fun _ _ : Fin 1 ↦ c * a⁻¹
    have hre : (L.quatToComplex).submatrix eb.symm eb.symm =
        Matrix.fromBlocks I1.quatToComplex 0 B21.quatToComplex I1.quatToComplex := by
      ext (i | i) (j | j)
      · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [eb, L, I1, Matrix.quatToComplex_inl_inl, Matrix.quatToComplex_inl_inr,
            Matrix.quatToComplex_inr_inl, Matrix.quatToComplex_inr_inr]
      · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [eb, L, Matrix.quatToComplex_inl_inl, Matrix.quatToComplex_inl_inr,
            Matrix.quatToComplex_inr_inl, Matrix.quatToComplex_inr_inr]
      · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [eb, L, B21, Matrix.quatToComplex_inl_inl, Matrix.quatToComplex_inl_inr,
            Matrix.quatToComplex_inr_inl, Matrix.quatToComplex_inr_inr]
      · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [eb, L, I1, Matrix.quatToComplex_inl_inl, Matrix.quatToComplex_inl_inr,
            Matrix.quatToComplex_inr_inl, Matrix.quatToComplex_inr_inr]
    rw [← Matrix.det_submatrix_equiv_self eb.symm, hre, Matrix.det_fromBlocks_zero₁₂,
      Matrix.quatToComplex_one, Matrix.det_one, one_mul]
  have hU_det : U.quatToComplex.det = 1 := by
    let B12 := Matrix.of fun _ _ : Fin 1 ↦ a⁻¹ * b
    have hre : (U.quatToComplex).submatrix eb.symm eb.symm =
        Matrix.fromBlocks I1.quatToComplex B12.quatToComplex 0 I1.quatToComplex := by
      ext (i | i) (j | j)
      · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [eb, U, I1, Matrix.quatToComplex_inl_inl, Matrix.quatToComplex_inl_inr,
            Matrix.quatToComplex_inr_inl, Matrix.quatToComplex_inr_inr]
      · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [eb, U, B12, Matrix.quatToComplex_inl_inl, Matrix.quatToComplex_inl_inr,
            Matrix.quatToComplex_inr_inl, Matrix.quatToComplex_inr_inr]
      · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [eb, U, Matrix.quatToComplex_inl_inl, Matrix.quatToComplex_inl_inr,
            Matrix.quatToComplex_inr_inl, Matrix.quatToComplex_inr_inr]
      · rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [eb, U, I1, Matrix.quatToComplex_inl_inl, Matrix.quatToComplex_inl_inr,
            Matrix.quatToComplex_inr_inl, Matrix.quatToComplex_inr_inr]
    rw [← Matrix.det_submatrix_equiv_self eb.symm, hre, Matrix.det_fromBlocks_zero₂₁,
      Matrix.quatToComplex_one, Matrix.det_one, one_mul]
  have hD_det : D.quatToComplex.det = 1 := by
    rw [det_quatToComplex_fin_two_diag]
    have hnd : ‖(‖a‖ ^ 2)⁻¹ • d‖ ^ 2 = (‖a‖ ^ 2)⁻¹ := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have had2 : ‖d‖ ^ 2 = ‖a‖ ^ 2 := by rw [had]
      rw [had2]
      have ha_sq_ne : ‖a‖ ^ 2 ≠ 0 := by positivity
      calc
        ((‖a‖ ^ 2)⁻¹) ^ 2 * ‖a‖ ^ 2
          = (‖a‖ ^ 2)⁻¹ * ((‖a‖ ^ 2)⁻¹ * ‖a‖ ^ 2) := by ring
        _ = (‖a‖ ^ 2)⁻¹ := by rw [inv_mul_cancel₀ ha_sq_ne, mul_one]
    have hmul1 : ‖a‖ ^ 2 * ‖(‖a‖ ^ 2)⁻¹ • d‖ ^ 2 = 1 := by
      rw [hnd, mul_inv_cancel₀ (by positivity)]
    rw [hmul1, Complex.ofReal_one]
  rw [hLDU, Matrix.quatToComplex_mul, Matrix.quatToComplex_mul, Matrix.det_mul, Matrix.det_mul,
    hL_det, hD_det, hU_det, one_mul, mul_one]

private theorem charpoly_coeff_two_fin_four (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.charpoly.coeff 2 = (M.trace ^ 2 - (M ^ 2).trace) / 2 := by
  have h2 := Matrix.charpoly_coeff_eq_sum_minors M 2 (by simp)
  have hcard : Fintype.card (Fin 4) - 2 = 2 := by simp
  rw [hcard] at h2
  have hm1 : (-1 : ℂ) ^ 2 = 1 := by norm_num
  rw [hm1, one_mul] at h2
  have hdet2 : ∀ (i j : Fin 4) (hij : i ≠ j),
      (M.submatrix (Subtype.val : ({i, j} : Finset (Fin 4)) → Fin 4)
        (Subtype.val : ({i, j} : Finset (Fin 4)) → Fin 4)).det =
        M i i * M j j - M i j * M j i := fun i j hij ↦ by
    let e : ({i, j} : Finset (Fin 4)) ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = i then 0 else 1
        invFun := fun k ↦ if k = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · simp [hij.symm]
        right_inv := fun k ↦ by fin_cases k <;> simp [hij.symm] }
    rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fin_two]
    simp [e]
  have hp : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  have hsum : (∑ s ∈ Finset.univ.powersetCard 2,
      (M.submatrix (Subtype.val : s → Fin 4) (Subtype.val : s → Fin 4)).det) =
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 0 0 * M 3 3 - M 0 3 * M 3 0) + (M 1 1 * M 2 2 - M 1 2 * M 2 1) +
        (M 1 1 * M 3 3 - M 1 3 * M 3 1) + (M 2 2 * M 3 3 - M 2 3 * M 3 2) := by
    rw [hp]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hdet2 0 1 (by decide), hdet2 0 2 (by decide), hdet2 0 3 (by decide),
      hdet2 1 2 (by decide), hdet2 1 3 (by decide), hdet2 2 3 (by decide)]
    ring
  rw [h2, hsum]
  simp only [Matrix.trace, Matrix.diag, sq, Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- Palindromic quartic characteristic polynomial of the complex adjoint $T^\mathbb{C}$ for
$T \in U(1,1;\mathbb{H})$:
$\chi_{T^\mathbb{C}}(X) = X^4 - 2(a_0 + d_0) X^3 + ((a_0 + d_0)^2 + \triangle(T) + 2) X^2
- 2(a_0 + d_0) X + 1$. -/
theorem charpoly_quatToComplex_u11h {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) :
    T.quatToComplex.charpoly =
      Polynomial.X ^ 4 -
        Polynomial.C ((2 * ((T 0 0).re + (T 1 1).re) : ℝ) : ℂ) * Polynomial.X ^ 3 +
        Polynomial.C ((((T 0 0).re + (T 1 1).re) ^ 2 + deltaExt T + 2 : ℝ) : ℂ) *
          Polynomial.X ^ 2 -
        Polynomial.C ((2 * ((T 0 0).re + (T 1 1).re) : ℝ) : ℂ) * Polynomial.X + 1 := by
  let e : (Fin 2 ⊕ Fin 2) ≃ Fin 4 :=
    { toFun := fun x ↦ match x with
        | Sum.inl 0 => 0
        | Sum.inl 1 => 1
        | Sum.inr 0 => 2
        | Sum.inr 1 => 3
      invFun := fun k ↦ match k with
        | 0 => Sum.inl 0
        | 1 => Sum.inl 1
        | 2 => Sum.inr 0
        | 3 => Sum.inr 1
      left_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  let M : Matrix (Fin 4) (Fin 4) ℂ := T.quatToComplex.submatrix e.symm e.symm
  have hchar_eq : T.quatToComplex.charpoly = M.charpoly := by
    have hre : M = Matrix.reindex e e T.quatToComplex := rfl
    rw [hre]
    exact (Matrix.charpoly_reindex e T.quatToComplex).symm
  rw [hchar_eq]
  have hdeg : M.charpoly.natDegree = 4 := by
    simp [Matrix.charpoly_natDegree_eq_dim]
  have hc4 : M.charpoly.coeff 4 = 1 := by
    have hmon := M.charpoly_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg] at hmon
  have hc0 : M.charpoly.coeff 0 = 1 := by
    have hdet : M.det = 1 := by
      rw [Matrix.det_submatrix_equiv_self e.symm, det_quatToComplex_u11h hT]
    have h0 := Matrix.det_eq_sign_charpoly_coeff M
    simp only [Fintype.card_fin, show (4 : ℕ) = 2 * 2 from rfl,
      pow_mul, neg_sq, one_pow, one_mul] at h0
    rw [← hdet, h0]
  have htr1 : M.trace = ((2 * ((T 0 0).re + (T 1 1).re) : ℝ) : ℂ) := by
    have htr : M.trace = T.quatToComplex.trace := by
      simp [M, Matrix.trace, Matrix.diag, Fin.sum_univ_four, e, Fintype.sum_sum_type,
        Fin.sum_univ_two]
      ring
    rw [htr, Matrix.trace_quatToComplex, Fin.sum_univ_two]
  have hc3 : M.charpoly.coeff 3 = -((2 * ((T 0 0).re + (T 1 1).re) : ℝ) : ℂ) := by
    have h3 := Matrix.trace_eq_neg_charpoly_coeff M
    simp only [Fintype.card_fin] at h3
    rw [← htr1, h3, neg_neg]
  have htr2 : (M ^ 2).trace = ((quatRealTrace (T ^ 2) : ℝ) : ℂ) := by
    have hm2 : (M ^ 2).trace = (T ^ 2).quatToComplex.trace := by
      have hsq : M ^ 2 = (T ^ 2).quatToComplex.submatrix e.symm e.symm := by
        rw [sq, sq, Matrix.quatToComplex_mul]
        ext i j
        simp only [M, Matrix.mul_apply, Matrix.submatrix_apply]
        rw [← Equiv.sum_comp e.symm]
      rw [hsq]
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, e, Fintype.sum_sum_type,
        Fin.sum_univ_two]
      ring
    rw [hm2, Matrix.trace_quatToComplex, quatRealTrace_fin_two, Fin.sum_univ_two]
  have hc2 : M.charpoly.coeff 2 =
      ((((T 0 0).re + (T 1 1).re) ^ 2 + deltaExt T + 2 : ℝ) : ℂ) := by
    rw [charpoly_coeff_two_fin_four M, htr1, htr2, deltaExt_eq_trace_formula hT,
      quatRealTrace_fin_two]
    have htr_T : quatRealTrace T = 2 * ((T 0 0).re + (T 1 1).re) := quatRealTrace_fin_two T
    rw [htr_T]
    push_cast
    ring
  have hc1 : M.charpoly.coeff 1 = -((2 * ((T 0 0).re + (T 1 1).re) : ℝ) : ℂ) := by
    have hdet1 : M.det = 1 := by
      rw [Matrix.det_submatrix_equiv_self e.symm, det_quatToComplex_u11h hT]
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (by rw [hdet1]; exact isUnit_one)
    have hinv_char := Matrix.charpoly_inv M hunit
    have hrev3 : M.charpoly.reverse.coeff 3 = M.charpoly.coeff 1 := by
      rw [Polynomial.coeff_reverse]
      simp [hdeg]
    have hinv_coeff : M⁻¹.charpoly.coeff 3 = M.charpoly.coeff 1 := by
      rw [hinv_char, hdet1, Ring.inverse_one, map_one, mul_one]
      have hm1 : (-1 : Polynomial ℂ) ^ Fintype.card (Fin 4) = 1 := by
        simp only [Fintype.card_fin]; norm_num
      rw [hm1, one_mul, ← M.reverse_charpoly, hrev3]
    have hinv_tr : M⁻¹.trace = -M⁻¹.charpoly.coeff 3 := by
      simpa [Fintype.card_fin] using Matrix.trace_eq_neg_charpoly_coeff M⁻¹
    have hM_inv_tr : M⁻¹.trace = M.trace := by
      have hre_inv : M⁻¹ = (jUnitaryQuatInv T).quatToComplex.submatrix e.symm e.symm := by
        refine Matrix.inv_eq_right_inv ?_
        ext i j
        simp only [M, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
        have hsum_eq : ∑ x : Fin 4, T.quatToComplex (e.symm i) (e.symm x) *
            (jUnitaryQuatInv T).quatToComplex (e.symm x) (e.symm j) =
            ∑ y : Fin 2 ⊕ Fin 2, T.quatToComplex (e.symm i) y *
              (jUnitaryQuatInv T).quatToComplex y (e.symm j) := by
          simpa using (Equiv.sum_comp e.symm fun y ↦
            T.quatToComplex (e.symm i) y * (jUnitaryQuatInv T).quatToComplex y (e.symm j))
        rw [hsum_eq]
        have hmul_c : T.quatToComplex * (jUnitaryQuatInv T).quatToComplex = 1 := by
          rw [← Matrix.quatToComplex_mul, mul_jUnitaryQuatInv hT, Matrix.quatToComplex_one]
        have hm := congr_fun₂ hmul_c (e.symm i) (e.symm j)
        simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using hm
      rw [hre_inv]
      have htr_inv : ((jUnitaryQuatInv T).quatToComplex.submatrix e.symm e.symm).trace =
          (jUnitaryQuatInv T).quatToComplex.trace := by
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, e, Fintype.sum_sum_type,
          Fin.sum_univ_two]
        ring
      rw [htr_inv, Matrix.trace_quatToComplex, Fin.sum_univ_two, jUnitaryQuatInv_eq_of]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Quaternion.re_star, htr1]
    rw [← hinv_coeff]
    have hneg : M⁻¹.charpoly.coeff 3 = -M⁻¹.trace := neg_eq_iff_eq_neg.mp hinv_tr.symm
    rw [hneg, hM_inv_tr, htr1]
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  rcases Nat.lt_or_ge k 5 with hk | hk
  · interval_cases k <;> simp [hc0, hc1, hc2, hc3, hc4]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hk0 : k ≠ 0 := by omega
    have hk1 : 1 ≠ k := by omega
    have hk2 : k ≠ 2 := by omega
    have hk3 : k ≠ 3 := by omega
    have hk4 : k ≠ 4 := by omega
    simp [hk0, hk1, hk2, hk3, hk4]

/-- Characterization of the right eigenvalue set $\sigma_R(T)$ for $T \in U(1,1;\mathbb{H})$
via the upper-half-plane complex representative $z = \mathrm{stdUpperHalfRep}(s)$ and the
palindromic quadratic equation $(z + z^{-1} - (a_0 + d_0))^2 + \triangle(T) = 0$. -/
theorem mem_rightEigenvalues_iff_root_palindromic_u11h {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (s : ℍ[ℝ]) :
    s ∈ T.rightEigenvalues ↔
      let z : ℂ := Quaternion.stdUpperHalfRep s
      let α : ℂ := (((T 0 0).re + (T 1 1).re : ℝ) : ℂ)
      let Δ : ℂ := ((deltaExt T : ℝ) : ℂ)
      z ≠ 0 ∧ (z + z⁻¹ - α) ^ 2 + Δ = 0 := by
  let z : ℂ := Quaternion.stdUpperHalfRep s
  have hsim : Quaternion.IsQuatSimilar s (z : ℍ[ℝ]) :=
    Quaternion.isQuatSimilar_coeComplex_stdUpperHalfRep s
  rw [Matrix.mem_rightEigenvalues_iff_of_isQuatSimilar T hsim,
    Matrix.mem_rightEigenvalues_coeComplex_iff_isRoot_charpoly, Polynomial.IsRoot,
    charpoly_quatToComplex_u11h hT]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  set α : ℂ := (((T 0 0).re + (T 1 1).re : ℝ) : ℂ)
  set Δ : ℂ := ((deltaExt T : ℝ) : ℂ)
  have h2α : ((2 * ((T 0 0).re + (T 1 1).re) : ℝ) : ℂ) = 2 * α := by
    simp [α]
  have hα2Δ : ((((T 0 0).re + (T 1 1).re) ^ 2 + deltaExt T + 2 : ℝ) : ℂ) = α ^ 2 + Δ + 2 := by
    simp [α, Δ]
  rw [h2α, hα2Δ]
  constructor
  · intro heval
    have hz0 : z ≠ 0 := by
      intro hz; rw [hz] at heval; norm_num at heval
    have hz_inv : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    refine ⟨hz0, ?_⟩
    have hmul : z ^ 2 * ((z + z⁻¹ - α) ^ 2 + Δ) = 0 := by
      calc
        z ^ 2 * ((z + z⁻¹ - α) ^ 2 + Δ)
          = (z ^ 2 + z * z⁻¹ - α * z) ^ 2 + Δ * z ^ 2 := by ring
        _ = (z ^ 2 + 1 - α * z) ^ 2 + Δ * z ^ 2 := by rw [hz_inv]
        _ = z ^ 4 - 2 * α * z ^ 3 + (α ^ 2 + Δ + 2) * z ^ 2 - 2 * α * z + 1 := by ring
        _ = 0 := heval
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hz0)
  · rintro ⟨hz0, hfac⟩
    have hz_inv : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    have h1 : z ^ 4 - 2 * α * z ^ 3 + (α ^ 2 + Δ + 2) * z ^ 2 - 2 * α * z + 1 =
        z ^ 2 * ((z + z⁻¹ - α) ^ 2 + Δ) := by
      calc
        z ^ 4 - 2 * α * z ^ 3 + (α ^ 2 + Δ + 2) * z ^ 2 - 2 * α * z + 1
          = (z ^ 2 + 1 - α * z) ^ 2 + Δ * z ^ 2 := by ring
        _ = (z ^ 2 + z * z⁻¹ - α * z) ^ 2 + Δ * z ^ 2 := by rw [hz_inv]
        _ = z ^ 2 * ((z + z⁻¹ - α) ^ 2 + Δ) := by ring
    rw [h1, hfac, mul_zero]

/-- For a unimodular complex number $\|z\| = 1$, $z + z^{-1} = 2\,\mathrm{Re}(z)$. -/
theorem complex_inv_add_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z + z⁻¹ = ((2 * z.re : ℝ) : ℂ) := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hz_sq : z * star z = 1 := by
    have := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one] at this
    simpa [Complex.star_def] using this
  have hinv : z⁻¹ = star z := inv_eq_of_mul_eq_one_right hz_sq
  rw [hinv]
  apply Complex.ext <;> simp [two_mul]

private theorem quat_eq_one_of_norm_one_re_one {q : ℍ[ℝ]} (hn : ‖q‖ = 1) (hr : q.re = 1) :
    q = 1 := by
  have hsq := quat_norm_sq_eq' q
  rw [hn, one_pow, hr, one_pow] at hsq
  have him0 : q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 0 := by linarith
  have hi : q.imI = 0 := sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg q.imJ, sq_nonneg q.imK, him0]) (sq_nonneg _))
  have hj : q.imJ = 0 := sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg q.imI, sq_nonneg q.imK, him0]) (sq_nonneg _))
  have hk : q.imK = 0 := sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg q.imI, sq_nonneg q.imJ, him0]) (sq_nonneg _))
  ext <;> simp [hr, hi, hj, hk]

/-- Fundamental trace-discriminant inequalities for $T \in U(1,1;\mathbb{H})$:
$(2 \mp (a_0 + d_0))^2 + \triangle(T) \ge 0$, $|a_0 + d_0| + \sqrt{-\triangle(T)} \le 2$
whenever $\triangle(T) < 0$, and $|a_0 + d_0| < 2$ whenever $\triangle(T) = 0$ and
$b \neq \overline{c}$. -/
theorem deltaExt_u11h_real_bounds {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) :
    0 ≤ (2 - ((T 0 0).re + (T 1 1).re)) ^ 2 + deltaExt T ∧
      0 ≤ (2 + ((T 0 0).re + (T 1 1).re)) ^ 2 + deltaExt T ∧
      (deltaExt T < 0 → |((T 0 0).re + (T 1 1).re)| + Real.sqrt (-deltaExt T) ≤ 2) ∧
      (deltaExt T = 0 → T 0 1 ≠ star (T 1 0) → |((T 0 0).re + (T 1 1).re)| < 2) := by
  obtain ⟨had, hbc_norm, hac, _, h5⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  by_cases hc : T 1 0 = 0
  · have hb : T 0 1 = 0 := by
      rw [hc, norm_zero] at hbc_norm; exact norm_eq_zero.mp hbc_norm
    have ha_norm : ‖T 0 0‖ = 1 := by
      have : ‖T 0 0‖ ^ 2 = 1 := by
        have h1 : ‖T 1 0‖ = 0 := by simp [hc]
        rw [h1, zero_pow two_ne_zero, sub_zero] at hac; exact hac
      exact (quat_norm_eq_one_iff (T 0 0)).mpr this
    have hd_norm : ‖T 1 1‖ = 1 := by rw [← had, ha_norm]
    have ha_re : |(T 0 0).re| ≤ 1 := by
      have h := quat_norm_sq_eq' (T 0 0)
      rw [ha_norm, one_pow] at h
      have hsq : (T 0 0).re ^ 2 ≤ 1 ^ 2 := by
        nlinarith [sq_nonneg (T 0 0).imI, sq_nonneg (T 0 0).imJ, sq_nonneg (T 0 0).imK]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)
    have hd_re : |(T 1 1).re| ≤ 1 := by
      have h := quat_norm_sq_eq' (T 1 1)
      rw [hd_norm, one_pow] at h
      have hsq : (T 1 1).re ^ 2 ≤ 1 ^ 2 := by
        nlinarith [sq_nonneg (T 1 1).imI, sq_nonneg (T 1 1).imJ, sq_nonneg (T 1 1).imK]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)
    have hdel : deltaExt T = -((T 0 0).re - (T 1 1).re) ^ 2 := by
      rw [deltaExt_def, hb, hc, star_zero, sub_zero, norm_zero, zero_pow two_ne_zero, zero_sub]
    have ha_b := abs_le.mp ha_re
    have hd_b := abs_le.mp hd_re
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdel]; nlinarith [ha_b.1, ha_b.2, hd_b.1, hd_b.2]
    · rw [hdel]; nlinarith [ha_b.1, ha_b.2, hd_b.1, hd_b.2]
    · intro hneg
      rw [hdel]
      have hsq : Real.sqrt (((T 0 0).re - (T 1 1).re) ^ 2) = |(T 0 0).re - (T 1 1).re| :=
        Real.sqrt_sq_eq_abs _
      rw [neg_neg, hsq]
      rcases le_or_gt 0 ((T 0 0).re + (T 1 1).re) with h1 | h1 <;>
        rcases le_or_gt 0 ((T 0 0).re - (T 1 1).re) with h2 | h2
      · rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith [ha_b.2]
      · rw [abs_of_nonneg h1, abs_of_neg h2]; linarith [hd_b.2]
      · rw [abs_of_neg h1, abs_of_nonneg h2]; linarith [hd_b.1]
      · rw [abs_of_neg h1, abs_of_neg h2]; linarith [ha_b.1]
    · intro _ hne
      exfalso; exact hne (by simp [hb, hc])
  · let t : ℍ[ℝ] := (star (T 1 0))⁻¹ * T 0 1
    have hnorm_t : ‖t‖ = 1 := by
      have hb_norm_eq : ‖T 0 1‖ = ‖T 1 0‖ := hbc_norm
      rw [norm_mul, norm_inv, norm_star, hb_norm_eq, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
    have ha_re_eq : (T 0 0).re = (t * star (T 1 1)).re := by
      have hstar_c : star (T 1 0) ≠ 0 := by simpa using hc
      have ha_id : T 0 0 = T 0 1 * star (T 1 1) * (star (T 1 0))⁻¹ := by
        simpa [mul_assoc, hstar_c] using congrArg (fun q ↦ q * (star (T 1 0))⁻¹) h5
      rw [ha_id]
      simp only [t]
      calc
        (T 0 1 * star (T 1 1) * (star (T 1 0))⁻¹).re
          = ((star (T 1 0))⁻¹ * (T 0 1 * star (T 1 1))).re := by
              simp only [Quaternion.re_mul]; ring
        _ = ((star (T 1 0))⁻¹ * T 0 1 * star (T 1 1)).re := by rw [mul_assoc]
    set d0 : ℝ := (T 1 1).re
    set sd_sq : ℝ := ‖T 1 1‖ ^ 2 - d0 ^ 2
    have hsd_nonneg : 0 ≤ sd_sq := by
      dsimp [sd_sq, d0]; rw [quat_norm_sq_eq']; nlinarith [sq_nonneg (T 1 1).imI,
        sq_nonneg (T 1 1).imJ, sq_nonneg (T 1 1).imK]
    set x : ℝ := 1 + t.re
    set y : ℝ := 1 - t.re
    have hxy_sum : x + y = 2 := by dsimp [x, y]; ring
    have ht_re_sq : t.re ^ 2 ≤ 1 := by
      have h := quat_norm_sq_eq' t
      rw [hnorm_t, one_pow] at h
      nlinarith [sq_nonneg t.imI, sq_nonneg t.imJ, sq_nonneg t.imK]
    have hx_nonneg : 0 ≤ x := by dsimp [x]; nlinarith
    have hy_nonneg : 0 ≤ y := by dsimp [y]; nlinarith
    set p : ℝ := t.imI * (T 1 1).imI + t.imJ * (T 1 1).imJ + t.imK * (T 1 1).imK
    have hp_sq : p ^ 2 ≤ x * y * sd_sq := by
      have htim_sq : t.imI ^ 2 + t.imJ ^ 2 + t.imK ^ 2 = x * y := by
        have h := quat_norm_sq_eq' t
        rw [hnorm_t, one_pow] at h
        dsimp [x, y]; linarith
      have hdim_sq : (T 1 1).imI ^ 2 + (T 1 1).imJ ^ 2 + (T 1 1).imK ^ 2 = sd_sq := by
        dsimp [sd_sq, d0]; rw [quat_norm_sq_eq']; ring
      have hcs : p ^ 2 ≤ (t.imI ^ 2 + t.imJ ^ 2 + t.imK ^ 2) *
          ((T 1 1).imI ^ 2 + (T 1 1).imJ ^ 2 + (T 1 1).imK ^ 2) := by
        dsimp [p]
        nlinarith [sq_nonneg (t.imI * (T 1 1).imJ - t.imJ * (T 1 1).imI),
          sq_nonneg (t.imI * (T 1 1).imK - t.imK * (T 1 1).imI),
          sq_nonneg (t.imJ * (T 1 1).imK - t.imK * (T 1 1).imJ)]
      rwa [htim_sq, hdim_sq] at hcs
    have ha0_expr : (T 0 0).re = t.re * d0 + p := by
      rw [ha_re_eq]
      simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, d0, p]
      ring
    have hα_expr : (T 0 0).re + (T 1 1).re = d0 * x + p := by
      change (T 0 0).re + d0 = d0 * x + p
      rw [ha0_expr]; dsimp [x]; ring
    have hdiff_expr : (T 0 0).re - (T 1 1).re = p - d0 * y := by
      change (T 0 0).re - d0 = p - d0 * y
      rw [ha0_expr]; dsimp [y]; ring
    have hc_norm : ‖T 1 0‖ ^ 2 = d0 ^ 2 + sd_sq - 1 := by
      have h1 : ‖T 0 0‖ ^ 2 = ‖T 1 1‖ ^ 2 := by rw [had]
      have h2 : ‖T 0 0‖ ^ 2 - ‖T 1 0‖ ^ 2 = 1 := hac
      dsimp [sd_sq, d0]; linarith
    have hdelta_expr : deltaExt T = 2 * (d0 ^ 2 + sd_sq - 1) * y - (p - d0 * y) ^ 2 := by
      have hfac : T 0 1 - star (T 1 0) = star (T 1 0) * (t - 1) := by
        simp [t, mul_sub, ← mul_assoc, mul_inv_cancel₀ (by simpa using hc : star (T 1 0) ≠ 0)]
      have hnorm_t_sub : ‖t - 1‖ ^ 2 = 2 * y := by
        have h1 : (t - 1) * star (t - 1) = (((‖t - 1‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
          rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
        have hre := congrArg QuaternionAlgebra.re h1
        rw [Quaternion.re_coe] at hre
        have hst : (t - 1) * star (t - 1) = t * star t - t - star t + 1 := by
          rw [star_sub, star_one]; noncomm_ring
        have htst : (t * star t).re = 1 := by
          have h2 : t * star t = (((‖t‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
            rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
          have h3 := congrArg QuaternionAlgebra.re h2
          simpa [hnorm_t] using h3
        rw [hst, Quaternion.re_add, Quaternion.re_sub, Quaternion.re_sub, htst,
          Quaternion.re_star, Quaternion.re_one] at hre
        dsimp [y]
        linarith
      rw [deltaExt_def, hfac, norm_mul, mul_pow, norm_star, hnorm_t_sub, hc_norm, hdiff_expr]
      ring
    have hpos1 : 0 ≤ (2 - ((T 0 0).re + (T 1 1).re)) ^ 2 + deltaExt T := by
      rw [hα_expr, hdelta_expr]
      have hid : (2 - (d0 * x + p)) ^ 2 + (2 * (d0 ^ 2 + sd_sq - 1) * y - (p - d0 * y) ^ 2) =
          2 * x * (d0 - 1) ^ 2 + 4 * (d0 - 1) * p + 2 * y * sd_sq := by
        have hx_eq : x = 2 - y := by linarith [hxy_sum]
        rw [hx_eq]; ring
      rw [hid]
      rcases eq_or_lt_of_le hx_nonneg with hx0 | hx_pos
      · have hp0 : p = 0 := by
          have : p ^ 2 ≤ 0 := by rw [← hx0, zero_mul, zero_mul] at hp_sq; exact hp_sq
          exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg p))
        rw [← hx0, hp0]
        simp only [mul_zero, zero_mul, zero_add, add_zero]
        exact mul_nonneg (mul_nonneg zero_le_two hy_nonneg) hsd_nonneg
      · have hdisc : 0 ≤ 2 * x * (2 * x * (d0 - 1) ^ 2 + 4 * (d0 - 1) * p + 2 * y * sd_sq) := by
          have hid2 : 2 * x * (2 * x * (d0 - 1) ^ 2 + 4 * (d0 - 1) * p + 2 * y * sd_sq) =
              (2 * x * (d0 - 1) + 2 * p) ^ 2 + 4 * (x * y * sd_sq - p ^ 2) := by ring
          rw [hid2]
          exact add_nonneg (sq_nonneg _) (by linarith [hp_sq])
        exact nonneg_of_mul_nonneg_right hdisc (by positivity)
    have hpos2 : 0 ≤ (2 + ((T 0 0).re + (T 1 1).re)) ^ 2 + deltaExt T := by
      rw [hα_expr, hdelta_expr]
      have hid : (2 + (d0 * x + p)) ^ 2 + (2 * (d0 ^ 2 + sd_sq - 1) * y - (p - d0 * y) ^ 2) =
          2 * x * (d0 + 1) ^ 2 + 4 * (d0 + 1) * p + 2 * y * sd_sq := by
        have hx_eq : x = 2 - y := by linarith [hxy_sum]
        rw [hx_eq]; ring
      rw [hid]
      rcases eq_or_lt_of_le hx_nonneg with hx0 | hx_pos
      · have hp0 : p = 0 := by
          have : p ^ 2 ≤ 0 := by rw [← hx0, zero_mul, zero_mul] at hp_sq; exact hp_sq
          exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg p))
        rw [← hx0, hp0]
        simp only [mul_zero, zero_mul, zero_add, add_zero]
        exact mul_nonneg (mul_nonneg zero_le_two hy_nonneg) hsd_nonneg
      · have hdisc : 0 ≤ 2 * x * (2 * x * (d0 + 1) ^ 2 + 4 * (d0 + 1) * p + 2 * y * sd_sq) := by
          have hid2 : 2 * x * (2 * x * (d0 + 1) ^ 2 + 4 * (d0 + 1) * p + 2 * y * sd_sq) =
              (2 * x * (d0 + 1) + 2 * p) ^ 2 + 4 * (x * y * sd_sq - p ^ 2) := by ring
          rw [hid2]
          exact add_nonneg (sq_nonneg _) (by linarith [hp_sq])
        exact nonneg_of_mul_nonneg_right hdisc (by positivity)
    have hmaster : x * deltaExt T = y * (((T 0 0).re + (T 1 1).re) ^ 2 - 4) +
        2 * y ^ 2 + 2 * (x * y * sd_sq - p ^ 2) := by
      rw [hα_expr, hdelta_expr]
      have hx_eq : x = 2 - y := by linarith [hxy_sum]
      rw [hx_eq]; ring
    refine ⟨hpos1, hpos2, ?_, ?_⟩
    · intro hneg
      have hy_pos : 0 < y := by
        by_contra hy0
        have hy_eq : y = 0 := le_antisymm (not_lt.mp hy0) hy_nonneg
        have hx2 : x = 2 := by linarith [hxy_sum]
        rw [hy_eq, hx2] at hmaster
        have : 2 * deltaExt T = -2 * p ^ 2 := by linarith
        nlinarith [sq_nonneg p, hneg]
      have hα_lt2 : |((T 0 0).re + (T 1 1).re)| < 2 := by
        have h1 : y * (((T 0 0).re + (T 1 1).re) ^ 2 - 4) < 0 := by
          have hxd : x * deltaExt T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx_nonneg hneg.le
          have hy2 : 0 < 2 * y ^ 2 := by positivity
          have hxy0 : 0 ≤ x * y * sd_sq - p ^ 2 := by linarith [hp_sq]
          linarith
        have h2 : ((T 0 0).re + (T 1 1).re) ^ 2 - 4 < 0 := neg_of_mul_neg_right h1 hy_nonneg
        have h2' : ((T 0 0).re + (T 1 1).re) ^ 2 < 2 ^ 2 := by linarith
        simpa using sq_lt_sq.mp h2'
      have hbd : (2 - |((T 0 0).re + (T 1 1).re)|) ^ 2 ≥ -deltaExt T := by
        rcases le_or_gt 0 ((T 0 0).re + (T 1 1).re) with hα | hα
        · rw [abs_of_nonneg hα]; linarith
        · rw [abs_of_neg hα]; linarith
      have hsq_le : Real.sqrt (-deltaExt T) ≤ 2 - |((T 0 0).re + (T 1 1).re)| :=
        Real.sqrt_le_iff.mpr ⟨by linarith [abs_lt.mp hα_lt2], hbd⟩
      linarith
    · intro h0 hne
      have hy_pos : 0 < y := by
        by_contra hy0
        have hy_eq : y = 0 := le_antisymm (not_lt.mp hy0) hy_nonneg
        have ht1 : t.re = 1 := by dsimp [y] at hy_eq; linarith
        have ht_eq1 : t = 1 := quat_eq_one_of_norm_one_re_one hnorm_t ht1
        have hbc_eq : T 0 1 = star (T 1 0) := by
          have hstar_c : star (T 1 0) ≠ 0 := by simpa using hc
          have hmul1 : star (T 1 0) * t = T 0 1 := by
            dsimp [t]; rw [← mul_assoc, mul_inv_cancel₀ hstar_c, one_mul]
          rw [← hmul1, ht_eq1, mul_one]
        exact hne hbc_eq
      rw [h0, mul_zero] at hmaster
      have h1 : y * (((T 0 0).re + (T 1 1).re) ^ 2 - 4) < 0 := by
        have hy2 : 0 < 2 * y ^ 2 := by positivity
        have hxy0 : 0 ≤ x * y * sd_sq - p ^ 2 := by linarith [hp_sq]
        linarith
      have h2 : ((T 0 0).re + (T 1 1).re) ^ 2 - 4 < 0 := neg_of_mul_neg_right h1 hy_nonneg
      have h2' : ((T 0 0).re + (T 1 1).re) ^ 2 < 2 ^ 2 := by linarith
      simpa using sq_lt_sq.mp h2'

/-- Explicit root characterization for the real Joukowsky equation $z + z^{-1} = u$ ($u \in
\mathbb{R}$, $z \in \mathbb{C}^\times$) in terms of $\|z\|$ and $\mathrm{Re}(z)$ according to
whether $u^2 \le 4$ or $u^2 > 4$. -/
theorem complex_inv_add_self_eq_real_iff {z : ℂ} (hz0 : z ≠ 0) (u : ℝ) :
    z + z⁻¹ = (u : ℂ) ↔
      (u ^ 2 ≤ 4 ∧ ‖z‖ = 1 ∧ z.re = u / 2) ∨
        (4 < u ^ 2 ∧ z.im = 0 ∧
          (z.re = (u + Real.sqrt (u ^ 2 - 4)) / 2 ∨
            z.re = (u - Real.sqrt (u ^ 2 - 4)) / 2)) := by
  have hz_eq : z + z⁻¹ = (u : ℂ) ↔ z ^ 2 - (u : ℂ) * z + 1 = 0 := by
    have hz_inv : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    constructor
    · intro h
      have hmul := congrArg (fun w ↦ z * w) h
      calc
        z ^ 2 - (u : ℂ) * z + 1 = z * (z + z⁻¹) - z * (u : ℂ) := by
          calc z ^ 2 - (u : ℂ) * z + 1 = z * z + z * z⁻¹ - z * (u : ℂ) := by rw [hz_inv]; ring
          _ = z * (z + z⁻¹) - z * (u : ℂ) := by ring
        _ = z * (u : ℂ) - z * (u : ℂ) := by rw [hmul]
        _ = 0 := sub_self _
    · intro h
      have hmul : z * (z + z⁻¹ - (u : ℂ)) = 0 := by
        calc
          z * (z + z⁻¹ - (u : ℂ)) = z ^ 2 - (u : ℂ) * z + z * z⁻¹ := by ring
          _ = z ^ 2 - (u : ℂ) * z + 1 := by rw [hz_inv]
          _ = 0 := h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hz0)
  rw [hz_eq]
  rcases le_or_gt (u ^ 2) 4 with hu | hu
  · have hno : ¬ 4 < u ^ 2 := not_lt.mpr hu
    simp only [hu, hno, false_and, or_false, true_and]
    have him_eq : (z ^ 2 - (u : ℂ) * z + 1).im = z.im * (2 * z.re - u) := by
      simp [sq]; ring
    have hre_eq : (z ^ 2 - (u : ℂ) * z + 1).re =
        z.re ^ 2 - z.im ^ 2 - u * z.re + 1 := by
      simp [sq]
    constructor
    · intro hz
      have him0 : z.im * (2 * z.re - u) = 0 := by
        rw [← him_eq, hz, Complex.zero_im]
      have hre0 : z.re ^ 2 - z.im ^ 2 - u * z.re + 1 = 0 := by
        rw [← hre_eq, hz, Complex.zero_re]
      rcases mul_eq_zero.mp him0 with him | hre_half
      · rw [him] at hre0
        have hre0' : z.re ^ 2 - u * z.re + 1 = 0 := by linarith
        have hsq : (2 * z.re - u) ^ 2 = u ^ 2 - 4 := by linarith
        have hge : 4 ≤ u ^ 2 := by
          have : 0 ≤ u ^ 2 - 4 := by rw [← hsq]; exact sq_nonneg _
          linarith
        have hu4 : u ^ 2 = 4 := le_antisymm hu hge
        rw [hu4, sub_self, sq_eq_zero_iff] at hsq
        have hz_re : z.re = u / 2 := by linarith
        have hz_norm2 : ‖z‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him, mul_zero, add_zero, ← sq,
            hz_re, div_pow, hu4]
          norm_num
        exact ⟨(sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by simpa using hz_norm2), hz_re⟩
      · have hz_re : z.re = u / 2 := by linarith
        have hnorm_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
          have h1 : (u / 2) ^ 2 - z.im ^ 2 - u * (u / 2) + 1 = 0 := by rwa [hz_re] at hre0
          have h2 : z.im ^ 2 = 1 - u ^ 2 / 4 := by linarith
          rw [hz_re, h2]; ring
        have hz_norm : ‖z‖ = 1 := by
          apply (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp
          rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
          exact hnorm_sq
        exact ⟨hz_norm, hz_re⟩
    · rintro ⟨hz1, hz_re⟩
      have hnorm_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have hz2 : ‖z‖ ^ 2 = 1 := by rw [hz1, one_pow]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hz2
        exact hz2
      apply Complex.ext
      · rw [hre_eq, Complex.zero_re, hz_re]
        have him2 : z.im ^ 2 = 1 - (u / 2) ^ 2 := by
          have h1 := hnorm_sq; rw [hz_re] at h1; linarith
        rw [him2]; ring
      · rw [him_eq, Complex.zero_im, hz_re]; ring
  · have hno : ¬ u ^ 2 ≤ 4 := not_le.mpr hu
    simp only [hno, hu, false_and, false_or, true_and]
    have hsq_pos : 0 < u ^ 2 - 4 := sub_pos.mpr hu
    set r : ℝ := Real.sqrt (u ^ 2 - 4)
    have hr_sq : r ^ 2 = u ^ 2 - 4 := Real.sq_sqrt hsq_pos.le
    have him_eq : (z ^ 2 - (u : ℂ) * z + 1).im = z.im * (2 * z.re - u) := by
      simp [sq]; ring
    have hre_eq : (z ^ 2 - (u : ℂ) * z + 1).re =
        z.re ^ 2 - z.im ^ 2 - u * z.re + 1 := by
      simp [sq]
    constructor
    · intro hz
      have him0 : z.im * (2 * z.re - u) = 0 := by
        rw [← him_eq, hz, Complex.zero_im]
      have hre0 : z.re ^ 2 - z.im ^ 2 - u * z.re + 1 = 0 := by
        rw [← hre_eq, hz, Complex.zero_re]
      rcases mul_eq_zero.mp him0 with him | hre_half
      · rw [him] at hre0
        have hfac : (2 * z.re - u) ^ 2 = r ^ 2 := by rw [hr_sq]; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hfac with hp | hm
        · exact ⟨him, Or.inl (by linarith)⟩
        · exact ⟨him, Or.inr (by linarith)⟩
      · have hz_re : z.re = u / 2 := by linarith
        rw [hz_re] at hre0
        exfalso
        nlinarith [sq_nonneg z.im, hu]
    · rintro ⟨him, hz_re | hz_re⟩
      · apply Complex.ext
        · rw [hre_eq, Complex.zero_re, hz_re, him]; nlinarith [hr_sq]
        · rw [him_eq, Complex.zero_im, him, zero_mul]
      · apply Complex.ext
        · rw [hre_eq, Complex.zero_re, hz_re, him]; nlinarith [hr_sq]
        · rw [him_eq, Complex.zero_im, him, zero_mul]

private theorem complex_pos_imag_aux (n2 α X Δ : ℝ) (hn2 : n2 ≠ 0) (h1n : 1 + n2 ≠ 0)
    (hquad_n2 : n2 + n2⁻¹ = 2 * X)
    (hX_quad : 2 * X ^ 2 - (α ^ 2 + Δ) * X + (α ^ 2 - Δ - 2) = 0) :
    (n2 - (α * n2 / (1 + n2)) ^ 2) * (1 - n2⁻¹) ^ 2 = Δ := by
  have h2X_n2 : 2 * X * n2 = n2 ^ 2 + 1 := by
    field_simp [hn2] at hquad_n2
    linarith
  have hquad_2X : (2 * X + 2 - α ^ 2) * (2 * X - 2) = Δ * (2 * X + 2) := by
    linear_combination 2 * hX_quad
  have hden_ne : n2 ^ 2 * (1 + n2) ^ 2 ≠ 0 := by positivity
  have hid1 : (n2 - (α * n2 / (1 + n2)) ^ 2) * (1 - n2⁻¹) ^ 2 * (n2 ^ 2 * (1 + n2) ^ 2) =
      (n2 * (1 + n2) ^ 2 - α ^ 2 * n2 ^ 2) * (n2 - 1) ^ 2 := by
    field_simp [hn2, h1n]
  have hid2 : (n2 * (1 + n2) ^ 2 - α ^ 2 * n2 ^ 2) * (n2 - 1) ^ 2 =
      (2 * X + 2 - α ^ 2) * (2 * X - 2) * n2 ^ 3 := by
    have heq : (n2 * (1 + n2) ^ 2 - α ^ 2 * n2 ^ 2) * (n2 - 1) ^ 2 =
        (n2 ^ 2 + 1 + 2 * n2 - α ^ 2 * n2) * (n2 ^ 2 + 1 - 2 * n2) * n2 := by ring
    rw [heq, ← h2X_n2]
    ring
  have hid3 : Δ * (n2 ^ 2 * (1 + n2) ^ 2) = Δ * (2 * X + 2) * n2 ^ 3 := by
    have heq : Δ * (n2 ^ 2 * (1 + n2) ^ 2) = Δ * (n2 ^ 2 + 1 + 2 * n2) * n2 ^ 2 := by ring
    rw [heq, ← h2X_n2]
    ring
  have hnum : (n2 - (α * n2 / (1 + n2)) ^ 2) * (1 - n2⁻¹) ^ 2 * (n2 ^ 2 * (1 + n2) ^ 2) =
      Δ * (n2 ^ 2 * (1 + n2) ^ 2) := by
    rw [hid1, hid2, hquad_2X, hid3]
  exact mul_right_cancel₀ hden_ne hnum

/-- Explicit root characterization for the complex Joukowsky quadratic
$(z + z^{-1} - \alpha)^2 + \Delta = 0$ ($\alpha, \Delta \in \mathbb{R}$, $\Delta > 0$,
$z \in \mathbb{C}^\times$), pairing $\|z\|^2 = X \pm \sqrt{X^2 - 1}$ with
$\mathrm{Re}(z) = \frac{1}{2}(\alpha \pm \mathrm{sgn}(\alpha)\sqrt{2X - 2 - \Delta})$. -/
theorem complex_inv_add_self_sq_add_pos_iff {z : ℂ} (hz0 : z ≠ 0)
    (α Δ : ℝ) (hΔ : 0 < Δ) :
    (z + z⁻¹ - (α : ℂ)) ^ 2 + (Δ : ℂ) = 0 ↔
      let X : ℝ := (α ^ 2 + Δ + Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ)) / 4
      (‖z‖ ^ 2 = X + Real.sqrt (X ^ 2 - 1) ∧
          z.re = (α + (if 0 ≤ α then 1 else -1) * Real.sqrt (2 * X - 2 - Δ)) / 2) ∨
        (‖z‖ ^ 2 = X - Real.sqrt (X ^ 2 - 1) ∧
          z.re = (α - (if 0 ≤ α then 1 else -1) * Real.sqrt (2 * X - 2 - Δ)) / 2) := by
  have h1 : (z + z⁻¹ - (α : ℂ)) ^ 2 + (Δ : ℂ) = 0 ↔
      (z + z⁻¹ = (α : ℂ) + ((Real.sqrt Δ : ℝ) : ℂ) * Complex.I ∨
        z + z⁻¹ = (α : ℂ) - ((Real.sqrt Δ : ℝ) : ℂ) * Complex.I) := by
    have hΔ_sq : ((Real.sqrt Δ : ℝ) : ℂ) ^ 2 = (Δ : ℂ) := by
      exact_mod_cast Real.sq_sqrt hΔ.le
    have hfac : (z + z⁻¹ - (α : ℂ)) ^ 2 + (Δ : ℂ) =
        (z + z⁻¹ - ((α : ℂ) + ((Real.sqrt Δ : ℝ) : ℂ) * Complex.I)) *
          (z + z⁻¹ - ((α : ℂ) - ((Real.sqrt Δ : ℝ) : ℂ) * Complex.I)) := by
      set w : ℂ := z + z⁻¹ - (α : ℂ)
      set t : ℂ := ((Real.sqrt Δ : ℝ) : ℂ)
      have h1_calc : (w - t * Complex.I) * (w + t * Complex.I) = w ^ 2 - t ^ 2 * Complex.I ^ 2 := by
        ring
      rw [show (z + z⁻¹ - ((α : ℂ) + t * Complex.I)) = w - t * Complex.I by ring,
        show (z + z⁻¹ - ((α : ℂ) - t * Complex.I)) = w + t * Complex.I by ring,
        h1_calc, Complex.I_sq, mul_neg_one, sub_neg_eq_add, hΔ_sq]
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  set n2 : ℝ := ‖z‖ ^ 2
  have hn2_pos : 0 < n2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hz0)
  have hinv_re : (z⁻¹).re = z.re / n2 := by
    simp [Complex.inv_re, Complex.normSq_eq_norm_sq, n2]
  have hinv_im : (z⁻¹).im = -z.im / n2 := by
    simp [Complex.inv_im, Complex.normSq_eq_norm_sq, n2]
  have h_sum_re : (z + z⁻¹).re = z.re * (1 + n2⁻¹) := by
    rw [Complex.add_re, hinv_re]; ring
  have h_sum_im : (z + z⁻¹).im = z.im * (1 - n2⁻¹) := by
    rw [Complex.add_im, hinv_im]; ring
  set X : ℝ := (α ^ 2 + Δ + Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ)) / 4
  have hrad_pos : 0 < (α ^ 2 + Δ - 4) ^ 2 + 16 * Δ := by
    nlinarith [sq_nonneg (α ^ 2 + Δ - 4), hΔ]
  have hX_gt1 : 1 < X := by
    have hgt : 4 - (α ^ 2 + Δ) < Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ) := by
      by_cases h4 : 4 - (α ^ 2 + Δ) < 0
      · exact h4.trans (Real.sqrt_pos.mpr hrad_pos)
      · have hle : 0 ≤ 4 - (α ^ 2 + Δ) := not_lt.mp h4
        apply Real.lt_sqrt_of_sq_lt
        nlinarith [hΔ]
    dsimp [X]; linarith
  have hX_quad : 2 * X ^ 2 - (α ^ 2 + Δ) * X + (α ^ 2 - Δ - 2) = 0 := by
    set R := Real.sqrt ((α ^ 2 + Δ - 4) ^ 2 + 16 * Δ)
    have hsqrt_sq : R ^ 2 = (α ^ 2 + Δ - 4) ^ 2 + 16 * Δ := Real.sq_sqrt hrad_pos.le
    change 2 * ((α ^ 2 + Δ + R) / 4) ^ 2 - (α ^ 2 + Δ) * ((α ^ 2 + Δ + R) / 4) +
      (α ^ 2 - Δ - 2) = 0
    linear_combination (1 / 8 : ℝ) * hsqrt_sq
  have h2X_sub : 0 ≤ 2 * X - 2 - Δ := by
    have hfac : (X + 1) * (2 * X - 2 - Δ) = α ^ 2 * (X - 1) := by
      linear_combination hX_quad
    have hpos_num : 0 ≤ α ^ 2 * (X - 1) := mul_nonneg (sq_nonneg α) (by linarith)
    have hpos_den : 0 < X + 1 := by linarith
    exact nonneg_of_mul_nonneg_right (by linarith [hfac, hpos_num]) hpos_den
  have hsqrt_X : 0 < Real.sqrt (X ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith [hX_gt1])
  set U : ℝ := Real.sqrt (X ^ 2 - 1)
  have hU_sq : U ^ 2 = X ^ 2 - 1 := Real.sq_sqrt (by nlinarith [hX_gt1])
  set V : ℝ := Real.sqrt (2 * X - 2 - Δ)
  have hV_sq : V ^ 2 = 2 * X - 2 - Δ := Real.sq_sqrt h2X_sub
  set sgn : ℝ := if 0 ≤ α then 1 else -1
  have hXV_eq : (X + 1) * V = |α| * U := by
    have hsq : ((X + 1) * V) ^ 2 = (|α| * U) ^ 2 := by
      have hfac : (X + 1) * V ^ 2 = α ^ 2 * (X - 1) := by
        rw [hV_sq]; linear_combination hX_quad
      calc
        ((X + 1) * V) ^ 2 = (X + 1) * ((X + 1) * V ^ 2) := by ring
        _ = (X + 1) * (α ^ 2 * (X - 1)) := by rw [hfac]
        _ = α ^ 2 * (X ^ 2 - 1) := by ring
        _ = |α| ^ 2 * U ^ 2 := by rw [sq_abs, hU_sq]
        _ = (|α| * U) ^ 2 := by ring
    have h1 : 0 ≤ (X + 1) * V := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h2 : 0 ≤ |α| * U := mul_nonneg (abs_nonneg _) hsqrt_X.le
    exact (sq_eq_sq₀ h1 h2).mp hsq
  have h_re_plus : α * (X + U) / (X + U + 1) = (α + sgn * V) / 2 := by
    have hden1 : X + U + 1 ≠ 0 := by linarith [hX_gt1, hsqrt_X]
    have h_α_sgn : sgn * |α| = α := by
      dsimp [sgn]; split_ifs with hα
      · rw [one_mul, abs_of_nonneg hα]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hα), neg_neg]
    have hV_mul : (X + 1) * (sgn * V) = α * U := by
      calc
        (X + 1) * (sgn * V) = sgn * ((X + 1) * V) := by ring
        _ = sgn * (|α| * U) := by rw [hXV_eq]
        _ = (sgn * |α|) * U := by ring
        _ = α * U := by rw [h_α_sgn]
    have h_aux : α * (X + U) * 2 = (α + sgn * V) * (X + U + 1) := by
      have hX1 : (X + 1) * (α * (X - 1) - U * (sgn * V)) =
          α * (X ^ 2 - 1) - U * ((X + 1) * (sgn * V)) := by ring
      rw [← hU_sq, hV_mul] at hX1
      have h0 : α * (X - 1) - U * (sgn * V) = 0 := by
        have hzero : (X + 1) * (α * (X - 1) - U * (sgn * V)) = 0 := by
          rw [hX1]; ring
        exact (mul_eq_zero.mp hzero).resolve_left (by linarith)
      calc
        α * (X + U) * 2
          = α * (X + U + 1) + α * U + α * (X - 1) := by ring
        _ = α * (X + U + 1) + (X + 1) * (sgn * V) + U * (sgn * V) := by
              rw [hV_mul, show α * (X - 1) = U * (sgn * V) by linarith]
        _ = (α + sgn * V) * (X + U + 1) := by ring
    field_simp [hden1]
    linarith [h_aux]
  have h_re_minus : α * (X - U) / (X - U + 1) = (α - sgn * V) / 2 := by
    have hXU_pos : 0 < X - U := by
      have h1 : U < X := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ X)]
        exact Real.sqrt_lt_sqrt (by nlinarith [hX_gt1]) (by nlinarith [hX_gt1])
      linarith
    have hden1 : X - U + 1 ≠ 0 := by linarith
    have h_α_sgn : sgn * |α| = α := by
      dsimp [sgn]; split_ifs with hα
      · rw [one_mul, abs_of_nonneg hα]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hα), neg_neg]
    have hV_mul : (X + 1) * (sgn * V) = α * U := by
      calc
        (X + 1) * (sgn * V) = sgn * ((X + 1) * V) := by ring
        _ = sgn * (|α| * U) := by rw [hXV_eq]
        _ = (sgn * |α|) * U := by ring
        _ = α * U := by rw [h_α_sgn]
    have h_aux : α * (X - U) * 2 = (α - sgn * V) * (X - U + 1) := by
      have hX1 : (X + 1) * (α * (X - 1) - U * (sgn * V)) =
          α * (X ^ 2 - 1) - U * ((X + 1) * (sgn * V)) := by ring
      rw [← hU_sq, hV_mul] at hX1
      have h0 : α * (X - 1) - U * (sgn * V) = 0 := by
        have hzero : (X + 1) * (α * (X - 1) - U * (sgn * V)) = 0 := by
          rw [hX1]; ring
        exact (mul_eq_zero.mp hzero).resolve_left (by linarith)
      calc
        α * (X - U) * 2
          = α * (X - U + 1) - α * U + α * (X - 1) := by ring
        _ = α * (X - U + 1) - (X + 1) * (sgn * V) + U * (sgn * V) := by
              rw [hV_mul, show α * (X - 1) = U * (sgn * V) by linarith]
        _ = (α - sgn * V) * (X - U + 1) := by ring
    field_simp [hden1]
    linarith [h_aux]
  have hXU_prod : (X + U) * (X - U) = 1 := by
    calc (X + U) * (X - U) = X ^ 2 - U ^ 2 := by ring
    _ = 1 := by rw [hU_sq]; ring
  have hXU_gt1 : 1 < X + U := by linarith [hX_gt1, hsqrt_X]
  have hXU_pos_lt1 : 0 < X - U ∧ X - U < 1 := by
    have hpos : 0 < X - U := by
      by_contra hle
      have h1 : (X + U) * (X - U) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp hle)
      linarith [hXU_prod]
    exact ⟨hpos, by nlinarith [hXU_prod, hXU_gt1]⟩
  constructor
  · intro hz
    have hre_sum : (z + z⁻¹).re = α := by
      have h1' := h1.mp hz
      rcases h1' with h | h <;>
      · have hre := congrArg Complex.re h
        simpa using hre
    have him_sum : (z + z⁻¹).im ^ 2 = Δ := by
      rcases h1.mp hz with h | h
      · have him := congrArg Complex.im h
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one,
          zero_add] at him
        rw [Complex.add_im, him, Real.sq_sqrt hΔ.le]
      · have him := congrArg Complex.im h
        simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one,
          zero_sub] at him
        rw [Complex.add_im, him, neg_sq, Real.sq_sqrt hΔ.le]
    have h_zre_eq : z.re = α * n2 / (1 + n2) := by
      rw [h_sum_re] at hre_sum
      have h1n : 1 + n2 ≠ 0 := by linarith
      field_simp [hn2_pos.ne', h1n] at hre_sum ⊢
      linarith
    have hn2_sum : z.re ^ 2 + z.im ^ 2 = n2 := by
      change z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    set Y : ℝ := (n2 + n2⁻¹) / 2
    have hY_ge1 : 1 ≤ Y := by
      dsimp [Y]
      have : (n2 - 1) ^ 2 ≥ 0 := sq_nonneg _
      field_simp [hn2_pos.ne'] at this ⊢
      linarith
    have hY_eq_X : Y = X := by
      have him_sq : z.im ^ 2 * (1 - n2⁻¹) ^ 2 = Δ := by
        calc
          z.im ^ 2 * (1 - n2⁻¹) ^ 2 = (z.im * (1 - n2⁻¹)) ^ 2 := by ring
          _ = (z + z⁻¹).im ^ 2 := by rw [← h_sum_im]
          _ = Δ := him_sum
      have hz_im_sq : z.im ^ 2 = n2 - (α * n2 / (1 + n2)) ^ 2 := by
        rw [← h_zre_eq]; linarith [hn2_sum]
      rw [hz_im_sq] at him_sq
      have h1n : 1 + n2 ≠ 0 := by linarith
      have hquad_n2 : (2 * Y + 2 - α ^ 2) * (2 * Y - 2) = Δ * (2 * Y + 2) := by
        have hmul := congrArg (fun t ↦ t * (n2 * (1 + n2) ^ 2)) him_sq
        have hlhs : (n2 - (α * n2 / (1 + n2)) ^ 2) * (1 - n2⁻¹) ^ 2 * (n2 * (1 + n2) ^ 2) =
            ((n2 + 1) ^ 2 - α ^ 2 * n2) * (n2 - 1) ^ 2 := by
          field_simp [hn2_pos.ne', h1n]; ring
        rw [hlhs] at hmul
        have hlhs2 : (2 * Y + 2 - α ^ 2) * (2 * Y - 2) * n2 ^ 2 =
            ((n2 + 1) ^ 2 - α ^ 2 * n2) * (n2 - 1) ^ 2 := by
          dsimp [Y]; field_simp [hn2_pos.ne']; ring
        have hrhs2 : Δ * (2 * Y + 2) * n2 ^ 2 = Δ * (n2 * (1 + n2) ^ 2) := by
          dsimp [Y]; field_simp [hn2_pos.ne']; ring
        have hmul2 : (2 * Y + 2 - α ^ 2) * (2 * Y - 2) * n2 ^ 2 = Δ * (2 * Y + 2) * n2 ^ 2 := by
          rw [hlhs2, hmul, hrhs2]
        exact mul_right_cancel₀ (pow_ne_zero 2 hn2_pos.ne') hmul2
      have hquad_Y : 2 * Y ^ 2 - (α ^ 2 + Δ) * Y + (α ^ 2 - Δ - 2) = 0 := by linarith
      have hdiff_XY : (Y - X) * (2 * (Y + X) - (α ^ 2 + Δ)) = 0 := by
        linear_combination hquad_Y - hX_quad
      rcases mul_eq_zero.mp hdiff_XY with hYX | hother
      · linarith
      · exfalso
        have hY_other : 2 * Y = α ^ 2 + Δ - 2 * X := by linarith
        have hmul_prod : (2 * X - 2) * (2 * Y - 2) = -4 * Δ := by
          have hsq : 2 * X ^ 2 - (α ^ 2 + Δ) * X + (α ^ 2 - Δ - 2) = 0 := hX_quad
          calc
            (2 * X - 2) * (2 * Y - 2)
              = (2 * X - 2) * (α ^ 2 + Δ - 2 * X - 2) := by rw [hY_other]
            _ = -2 * (2 * X ^ 2 - (α ^ 2 + Δ) * X + (α ^ 2 - Δ - 2)) - 4 * Δ := by ring
            _ = -4 * Δ := by rw [hsq]; ring
        have hpos_left : 0 < 2 * X - 2 := by linarith
        have hneg_prod : (2 * X - 2) * (2 * Y - 2) < 0 := by linarith
        have hY_lt1 : Y < 1 := by
          have h1 : 2 * Y - 2 < 0 := neg_of_mul_neg_right hneg_prod hpos_left.le
          linarith
        linarith
    have hn2_quad : n2 ^ 2 - 2 * X * n2 + 1 = 0 := by
      have : n2 + n2⁻¹ = 2 * X := by
        calc n2 + n2⁻¹ = 2 * ((n2 + n2⁻¹) / 2) := by ring
        _ = 2 * X := by rw [← hY_eq_X]
      field_simp [hn2_pos.ne'] at this
      linarith
    have hn2_fac : (n2 - (X + U)) * (n2 - (X - U)) = 0 := by
      linear_combination hn2_quad - (1 : ℝ) * hU_sq
    rcases mul_eq_zero.mp hn2_fac with hp | hm
    · have hn2_eq : n2 = X + U := by linarith
      refine Or.inl ⟨hn2_eq, ?_⟩
      rw [h_zre_eq, hn2_eq, show 1 + (X + U) = X + U + 1 by ring, h_re_plus]
    · have hn2_eq : n2 = X - U := by linarith
      refine Or.inr ⟨hn2_eq, ?_⟩
      rw [h_zre_eq, hn2_eq, show 1 + (X - U) = X - U + 1 by ring, h_re_minus]
  · intro hor
    have h_norm_re : (n2 = X + U ∧ z.re = α * n2 / (1 + n2)) ∨
        (n2 = X - U ∧ z.re = α * n2 / (1 + n2)) := by
      rcases hor with ⟨hn2_eq, hzre⟩ | ⟨hn2_eq, hzre⟩
      · refine Or.inl ⟨hn2_eq, ?_⟩
        change z.re = (α + sgn * V) / 2 at hzre
        change n2 = X + U at hn2_eq
        rw [hzre, hn2_eq, show 1 + (X + U) = X + U + 1 by ring, h_re_plus]
      · refine Or.inr ⟨hn2_eq, ?_⟩
        change z.re = (α - sgn * V) / 2 at hzre
        change n2 = X - U at hn2_eq
        rw [hzre, hn2_eq, show 1 + (X - U) = X - U + 1 by ring, h_re_minus]
    have h_quad_n2 : n2 + n2⁻¹ = 2 * X := by
      rcases h_norm_re with ⟨hn2_eq, _⟩ | ⟨hn2_eq, _⟩
      · rw [hn2_eq]
        field_simp [show X + U ≠ 0 by linarith]
        linear_combination -hXU_prod
      · rw [hn2_eq]
        field_simp [hXU_pos_lt1.1.ne']
        linear_combination -hXU_prod
    have hzre_eq : z.re = α * n2 / (1 + n2) := by
      rcases h_norm_re with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
    have hre_sum : (z + z⁻¹).re = α := by
      rw [h_sum_re, hzre_eq]
      have h1n : 1 + n2 ≠ 0 := by linarith
      field_simp [hn2_pos.ne', h1n]
      ring
    have hn2_sum : z.re ^ 2 + z.im ^ 2 = n2 := by
      change z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
    have him_sq : (z + z⁻¹).im ^ 2 = Δ := by
      rw [h_sum_im, mul_pow]
      have h1 : z.im ^ 2 = n2 - (α * n2 / (1 + n2)) ^ 2 := by rw [← hzre_eq]; linarith
      rw [h1]
      exact complex_pos_imag_aux n2 α X Δ hn2_pos.ne' (by linarith) h_quad_n2 hX_quad
    apply h1.mpr
    have hsqrt_sq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
    have him_abs : (z + z⁻¹).im = Real.sqrt Δ ∨ (z + z⁻¹).im = -Real.sqrt Δ := by
      have hsq : (z + z⁻¹).im ^ 2 = (Real.sqrt Δ) ^ 2 := by rw [him_sq, hsqrt_sq]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases him_abs with hp | hm
    · exact Or.inl (Complex.ext (by simpa using hre_sum) (by simpa using hp))
    · exact Or.inr (Complex.ext (by simpa using hre_sum) (by simpa using hm))

end Section22Palindromic

end Papers.arxiv_2306_12052
