module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.OssConditioning

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Section 5.2 Conditioning Counterexamples and Refining Blowup Witnesses

Formalizes the two concrete counterexamples supporting Section 5.2 (`sn-article.tex`, lines
946–960) of Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky (`arXiv:2312.11253`),
*Quantum Computing Inspired Iterative Refinement for Semidefinite Optimization*, under standard Lean
axioms.

## Main declarations

- `exists_literal_thm5_singular_fin_six`: exact `Fin 6` rational witness inside the Frobenius
  neighborhood $\mathcal{N}_F(\gamma)$ ($\gamma = 9991/10000 < 1$) with
  `LinearIndependent ℝ A`, `X.PosDef`, `S.PosDef`, and $\mu = 1$ where the unguarded AHO (`P = 1`)
  `(OSS)` matrix `ossMatrixM A Q₂ 1 X S` has a nontrivial kernel vector for every nullspace basis
  `Q₂`, refuting literal Theorem 5 (`sn-article.tex`, lines 946–956).
- `exists_oss_ir_refining_cond_omega_sq_fin_two`: exact `Fin 2` Case-2 iterative refinement
  instance with `HasSdoIPC A b C`, optimal `(0, 0, 1)`, and orthonormal nullspace basis `Q₂`
  (constant $\kappa_T = \sqrt{2}$) where the refining central-path `(OSS)` matrix at
  $\eta = 1 / \mathrm{tr}(X_k S_k) \ge 1$ and fixed precision $\epsilon_{\mathrm{ref}} = 1/100$
  attains exact conditioning $\kappa_2(M_{\mathrm{ref}}) = (\sqrt{2} / \epsilon_{\mathrm{ref}})
  \eta^2 = \Omega(\eta^2)$, refuting the constant conditioning claim in `sn-article.tex` lines
  957–960.

## Source correspondence

`sn-article.tex`, Section 5.2:
- Lines 946–956: `exists_literal_thm5_singular_fin_six`.
- Lines 957–960 (iterative refinement OSS conditioning claim):
  `exists_oss_ir_refining_cond_omega_sq_fin_two`.

## Formalization Notes

1. **Literal Theorem 5 (`sn-article.tex`, lines 946–956)**: asserts $\kappa(M^{(k)}) =
   \mathcal{O}((\omega^2 / \mu)\kappa_T)$ for AHO ($P = I$) throughout $\mathcal{N}_F(\gamma)$
   without restricting $\gamma$. At $n = 6$ and $\gamma = 9991/10000 < 1$, `(OSS)` can become
   literally singular (`exists_literal_thm5_singular_fin_six`).
2. **Iterative refinement conditioning (`sn-article.tex`, lines 957–960)**: claims the refining
   `(OSS)` condition number stays bounded by $\mathcal{O}(\omega^2 \kappa_T)$ independent of
   $\eta^{(k)} = 1 / \mathrm{tr}(X^{(k)} S^{(k)})$. On a strictly complementary `Fin 2` instance
   with $b = 0$ and IPC, $\kappa_2(M_{\mathrm{ref}}) = (\sqrt{2}/\epsilon_{\mathrm{ref}}) \eta^2 =
   \Omega(\eta^2)$ (`exists_oss_ir_refining_cond_omega_sq_fin_two`).
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix
open scoped MatrixOrder

/-! ### 1. Exact `Fin 6` Counterexample to Literal Theorem 5 -/

section LiteralThm5FinSix

private def thm5AlphaNum : ℕ := 253094869512258156508694866956

private def thm5AlphaDen : ℕ := 231256508323519808033106841651

private noncomputable def thm5Alpha : ℝ := (thm5AlphaNum : ℝ) / (thm5AlphaDen : ℝ)

private lemma thm5Alpha_bounds :
    0 < thm5Alpha ∧ thm5Alpha < 6 / 5 ∧ (5 / 6 : ℝ) * thm5Alpha ^ 2 ≤ (9991 / 10000 : ℝ) ^ 2 := by
  norm_num [thm5Alpha, thm5AlphaNum, thm5AlphaDen]

private def thm5Sign : Fin 6 → ℝ := ![1, -1, 1, -1, 1, -1]

private def thm5SignQ : Fin 6 → ℚ := ![1, -1, 1, -1, 1, -1]

private def thm5Diag : Fin 6 → ℝ := fun i ↦ (100 : ℝ) ^ (i : ℕ)

private def thm5DiagQ : Fin 6 → ℚ := fun i ↦ (100 : ℚ) ^ (i : ℕ)

private def thm5SqrtDiag : Fin 6 → ℝ := fun i ↦ (10 : ℝ) ^ (i : ℕ)

private lemma thm5Sign_sq (i : Fin 6) : thm5Sign i ^ 2 = 1 := by
  fin_cases i <;> simp [thm5Sign]

private lemma thm5Sign_dot_self : thm5Sign ⬝ᵥ thm5Sign = 6 := by
  simp only [dotProduct, Fin.sum_univ_six, thm5Sign, Fin.isValue, cons_val_zero, cons_val_one,
    cons_val]
  norm_num

private lemma thm5Diag_pos (i : Fin 6) : 0 < thm5Diag i := by
  dsimp [thm5Diag]; positivity

private lemma thm5SqrtDiag_pos (i : Fin 6) : 0 < thm5SqrtDiag i := by
  dsimp [thm5SqrtDiag]; positivity

private lemma thm5SqrtDiag_mul_self (i : Fin 6) :
    thm5SqrtDiag i * thm5SqrtDiag i = thm5Diag i := by
  dsimp [thm5SqrtDiag, thm5Diag]
  rw [← mul_pow]
  norm_num

private lemma thm5Sign_eq_map (i : Fin 6) : thm5Sign i = (thm5SignQ i : ℝ) := by
  fin_cases i <;> simp [thm5Sign, thm5SignQ]

private lemma thm5Diag_eq_map (i : Fin 6) : thm5Diag i = (thm5DiagQ i : ℝ) := by
  simp [thm5Diag, thm5DiagQ]

private def thm5E : Matrix (Fin 6) (Fin 6) ℝ := 1 - vecMulVec thm5Sign thm5Sign

private def thm5EQ : Matrix (Fin 6) (Fin 6) ℚ := 1 - vecMulVec thm5SignQ thm5SignQ

private noncomputable def thm5Mc : Matrix (Fin 6) (Fin 6) ℝ := 1 + (thm5Alpha / 6) • thm5E

private lemma thm5E_eq_map : thm5E = thm5EQ.map ((↑) : ℚ → ℝ) := by
  ext i j
  by_cases hij : i = j <;> simp [thm5E, thm5EQ, vecMulVec_apply, thm5Sign_eq_map, hij]

private lemma thm5E_isSymm : thm5E.IsSymm := by
  refine isSymm_one.sub ?_
  ext i j
  simp [vecMulVec_apply, mul_comm]

private lemma thm5Mc_isSymm : thm5Mc.IsSymm :=
  isSymm_one.add (thm5E_isSymm.smul _)

private lemma thm5Mc_posDef : thm5Mc.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr thm5Mc_isSymm) fun v hv ↦ ?_
  have hv_pos : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := v)).mpr hv
  have hvec_mul : v ⬝ᵥ (vecMulVec thm5Sign thm5Sign *ᵥ v) = (thm5Sign ⬝ᵥ v) ^ 2 := by
    have hmul : vecMulVec thm5Sign thm5Sign *ᵥ v = (thm5Sign ⬝ᵥ v) • thm5Sign := by
      ext i
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm v thm5Sign, sq]
  have hquad : v ⬝ᵥ (thm5Mc *ᵥ v) =
      (1 + thm5Alpha / 6) * (v ⬝ᵥ v) - (thm5Alpha / 6) * (thm5Sign ⬝ᵥ v) ^ 2 := by
    simp only [thm5Mc, thm5E, add_mulVec, smul_mulVec, one_mulVec, sub_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_sub, smul_eq_mul, hvec_mul]
    ring
  have hcs : (thm5Sign ⬝ᵥ v) ^ 2 ≤ 6 * (v ⬝ᵥ v) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ thm5Sign v
    have hL : ∑ i, thm5Sign i * v i = thm5Sign ⬝ᵥ v := rfl
    have hR1 : ∑ i, thm5Sign i ^ 2 = thm5Sign ⬝ᵥ thm5Sign := by simp only [dotProduct, sq]
    have hR2 : ∑ i, v i ^ 2 = v ⬝ᵥ v := by simp only [dotProduct, sq]
    rw [hL, hR1, hR2, thm5Sign_dot_self] at h1
    exact h1
  obtain ⟨ha0, ha_hi, -⟩ := thm5Alpha_bounds
  rw [star_trivial, hquad]
  nlinarith

private lemma thm5E_trace : thm5E.trace = 0 := by
  simp only [thm5E, trace, diag_apply, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte,
    vecMulVec_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsq := thm5Sign_sq i
  linarith [show thm5Sign i * thm5Sign i = thm5Sign i ^ 2 from (sq _).symm]

private lemma thm5Mc_trace : thm5Mc.trace = 6 := by
  rw [thm5Mc, trace_add, trace_smul, thm5E_trace, smul_zero, add_zero, trace_one, Fintype.card_fin]
  norm_num

private lemma thm5E_frobNorm_sq : matrixFrobNorm thm5E ^ 2 = 30 := by
  rw [matrixFrobNorm_sq]
  have hterm : ∀ i j : Fin 6, ‖thm5E i j‖ ^ 2 = if i = j then (0 : ℝ) else 1 := by
    intro i j
    rw [Real.norm_eq_abs, sq_abs]
    simp only [thm5E, Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply]
    by_cases hij : i = j
    · subst hij
      have hsq : thm5Sign i * thm5Sign i = 1 := by simpa [sq] using thm5Sign_sq i
      simp [hsq]
    · simp only [hij, ↓reduceIte, zero_sub, neg_sq]
      calc (thm5Sign i * thm5Sign j) ^ 2
        _ = thm5Sign i ^ 2 * thm5Sign j ^ 2 := by ring
        _ = 1 := by rw [thm5Sign_sq i, thm5Sign_sq j, mul_one]
  simp_rw [hterm]
  norm_num [Fin.sum_univ_six]

private def thm5X : Matrix (Fin 6) (Fin 6) ℝ := diagonal thm5Diag

private noncomputable def thm5S : Matrix (Fin 6) (Fin 6) ℝ :=
  diagonal thm5SqrtDiag⁻¹ * thm5Mc * diagonal thm5SqrtDiag⁻¹

private lemma thm5X_posDef : thm5X.PosDef :=
  posDef_diagonal_iff.mpr thm5Diag_pos

private lemma thm5S_posDef : thm5S.PosDef := by
  have hS_symm : thm5S.IsSymm := by
    rw [thm5S, IsSymm, transpose_mul, transpose_mul, diagonal_transpose, thm5Mc_isSymm.eq,
      Matrix.mul_assoc]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hS_symm) fun v hv ↦ ?_
  let w : Fin 6 → ℝ := diagonal thm5SqrtDiag⁻¹ *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv
    ext i
    have hi := congrFun hw0 i
    simp only [w, mulVec_diagonal, Pi.inv_apply, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero (thm5SqrtDiag_pos i).ne')
  have hq : star v ⬝ᵥ (thm5S *ᵥ v) = w ⬝ᵥ (thm5Mc *ᵥ w) := by
    rw [star_trivial, thm5S, ← mulVec_mulVec, ← mulVec_mulVec]
    change v ⬝ᵥ (diagonal thm5SqrtDiag⁻¹ *ᵥ (thm5Mc *ᵥ w)) = w ⬝ᵥ (thm5Mc *ᵥ w)
    rw [dotProduct_mulVec, ← mulVec_transpose, diagonal_transpose]
  rw [hq]
  simpa only [star_trivial] using thm5Mc_posDef.dotProduct_mulVec_pos hw_ne

private lemma thm5CfcSqrt_X : CFC.sqrt thm5X = diagonal thm5SqrtDiag := by
  have hX_psd : thm5X.PosSemidef := thm5X_posDef.posSemidef
  have hSD_psd : (diagonal thm5SqrtDiag).PosSemidef :=
    (posDef_diagonal_iff.mpr thm5SqrtDiag_pos).posSemidef
  have hsq : diagonal thm5SqrtDiag * diagonal thm5SqrtDiag = thm5X := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext thm5SqrtDiag_mul_self)
  exact (CFC.sqrt_eq_iff thm5X (diagonal thm5SqrtDiag) hX_psd.nonneg hSD_psd.nonneg).mpr hsq

private lemma thm5DiagSqrt_mul_inv :
    diagonal thm5SqrtDiag * diagonal thm5SqrtDiag⁻¹ = (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (thm5SqrtDiag_pos i).ne']
  · simp [hij]

private lemma thm5DiagSqrt_inv_mul :
    diagonal thm5SqrtDiag⁻¹ * diagonal thm5SqrtDiag = (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [inv_mul_cancel₀ (thm5SqrtDiag_pos i).ne']
  · simp [hij]

private lemma thm5Whitened_S : CFC.sqrt thm5X * thm5S * CFC.sqrt thm5X = thm5Mc := by
  rw [thm5CfcSqrt_X, thm5S]
  calc diagonal thm5SqrtDiag * (diagonal thm5SqrtDiag⁻¹ * thm5Mc * diagonal thm5SqrtDiag⁻¹) *
        diagonal thm5SqrtDiag
    _ = (diagonal thm5SqrtDiag * diagonal thm5SqrtDiag⁻¹) * thm5Mc *
          (diagonal thm5SqrtDiag⁻¹ * diagonal thm5SqrtDiag) := by simp only [Matrix.mul_assoc]
    _ = thm5Mc := by rw [thm5DiagSqrt_mul_inv, thm5DiagSqrt_inv_mul, Matrix.one_mul, Matrix.mul_one]

private lemma thm5Trace_XS : (thm5X * thm5S).trace = 6 := by
  have hX_fac : thm5X = diagonal thm5SqrtDiag * diagonal thm5SqrtDiag := by
    rw [diagonal_mul_diagonal]
    exact (congrArg diagonal (funext thm5SqrtDiag_mul_self)).symm
  rw [hX_fac, Matrix.mul_assoc (diagonal thm5SqrtDiag), trace_mul_comm (diagonal thm5SqrtDiag) _,
    ← thm5CfcSqrt_X, thm5Whitened_S, thm5Mc_trace]

private lemma thm5Centrality_le :
    matrixFrobNorm (sdoCentralityMatrix thm5X thm5S 1) ≤ (9991 / 10000 : ℝ) * 1 := by
  have hcent : sdoCentralityMatrix thm5X thm5S 1 = (thm5Alpha / 6) • thm5E := by
    rw [sdoCentralityMatrix_def, thm5Whitened_S, thm5Mc, one_smul, add_sub_cancel_left]
  rw [hcent, mul_one]
  refine (sq_le_sq₀ (matrixFrobNorm_nonneg _) (by norm_num)).mp ?_
  rw [matrixFrobNorm_smul, mul_pow, Real.norm_eq_abs, sq_abs, thm5E_frobNorm_sq]
  have hb : (5 / 6 : ℝ) * thm5Alpha ^ 2 ≤ (9991 / 10000 : ℝ) ^ 2 := thm5Alpha_bounds.2.2
  linarith

private def thm5U0Q : Matrix (Fin 6) (Fin 6) ℚ :=
  !![ 1, -1,  1, -2,  3, -5;
     -1,  1, -2,  2, -3,  5;
      1, -2,  2, -2,  3, -5;
     -2,  2, -2,  2, -3,  5;
      3, -3,  3, -3,  3, -5;
     -5,  5, -5,  5, -5,  7]

private def thm5U0 : Matrix (Fin 6) (Fin 6) ℝ := thm5U0Q.map ((↑) : ℚ → ℝ)

private lemma thm5U0Q_isSymm : thm5U0Q.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma thm5U0_isSymm : thm5U0.IsSymm := by
  ext i j
  simp [thm5U0, thm5U0Q_isSymm.apply i j]

private noncomputable def thm5V : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    (thm5Diag j * (thm5Mc * thm5U0) i j + thm5Diag i * (thm5U0 * thm5Mc) i j) /
      (thm5Diag i + thm5Diag j)

private def thm5V1Q : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of fun i j ↦
    (thm5DiagQ j * (thm5EQ * thm5U0Q) i j + thm5DiagQ i * (thm5U0Q * thm5EQ) i j) /
      (thm5DiagQ i + thm5DiagQ j)

private def thm5V1 : Matrix (Fin 6) (Fin 6) ℝ := thm5V1Q.map ((↑) : ℚ → ℝ)

private lemma thm5V_isSymm : thm5V.IsSymm := by
  ext i j
  have hUM : (thm5U0 * thm5Mc) i j = (thm5Mc * thm5U0) j i := by
    have ht : (thm5U0 * thm5Mc)ᵀ = thm5Mc * thm5U0 := by
      rw [transpose_mul, thm5Mc_isSymm.eq, thm5U0_isSymm.eq]
    simpa only [transpose_apply] using congrFun (congrFun ht j) i
  have hMU : (thm5Mc * thm5U0) i j = (thm5U0 * thm5Mc) j i := by
    have ht : (thm5Mc * thm5U0)ᵀ = thm5U0 * thm5Mc := by
      rw [transpose_mul, thm5Mc_isSymm.eq, thm5U0_isSymm.eq]
    simpa only [transpose_apply] using congrFun (congrFun ht j) i
  simp only [transpose_apply, thm5V, of_apply, hUM, hMU]
  ring

private lemma matrix_map_ratCast_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℚ) (B : Matrix n p ℚ) :
    A.map ((↑) : ℚ → ℝ) * B.map ((↑) : ℚ → ℝ) = (A * B).map ((↑) : ℚ → ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul]

private lemma matrix_trace_map_ratCast {n : Type*} [Fintype n] (A : Matrix n n ℚ) :
    (A.map ((↑) : ℚ → ℝ)).trace = (A.trace : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Rat.cast_sum]

private lemma thm5V_eq_add_smul : thm5V = thm5U0 + (thm5Alpha / 6) • thm5V1 := by
  have hEU : thm5E * thm5U0 = (thm5EQ * thm5U0Q).map ((↑) : ℚ → ℝ) := by
    rw [thm5E_eq_map, thm5U0, matrix_map_ratCast_mul]
  have hUE : thm5U0 * thm5E = (thm5U0Q * thm5EQ).map ((↑) : ℚ → ℝ) := by
    rw [thm5E_eq_map, thm5U0, matrix_map_ratCast_mul]
  ext i j
  have hMcU : (thm5Mc * thm5U0) i j = thm5U0 i j + (thm5Alpha / 6) * (thm5E * thm5U0) i j := by
    simp [thm5Mc, Matrix.add_mul]
  have hUMc : (thm5U0 * thm5Mc) i j = thm5U0 i j + (thm5Alpha / 6) * (thm5U0 * thm5E) i j := by
    simp [thm5Mc, Matrix.mul_add]
  have hden : thm5Diag i + thm5Diag j ≠ 0 :=
    (add_pos (thm5Diag_pos i) (thm5Diag_pos j)).ne'
  simp only [thm5V, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hMcU, hUMc,
    thm5V1, thm5V1Q, Matrix.map_apply, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
    ← thm5Diag_eq_map, hEU, hUE]
  field_simp [hden]
  ring

private def thm5U0sQ : Fin 6 → ℚ := ![13, -14, 15, -16, 20, -32]

private lemma thm5U0Q_mulVec_signQ : thm5U0Q *ᵥ thm5SignQ = thm5U0sQ := by
  ext i
  fin_cases i <;>
    norm_num [mulVec, dotProduct, Fin.sum_univ_six, thm5U0Q, thm5SignQ, thm5U0sQ]

private lemma thm5EQ_mul_U0Q_apply (i j : Fin 6) :
    (thm5EQ * thm5U0Q) i j = thm5U0Q i j - thm5SignQ i * thm5U0sQ j := by
  rw [thm5EQ, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
  congr 1
  rw [← thm5U0Q_mulVec_signQ]
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [thm5U0Q_isSymm.apply j k]
  ring

private lemma thm5U0Q_mul_EQ_apply (i j : Fin 6) :
    (thm5U0Q * thm5EQ) i j = thm5U0Q i j - thm5U0sQ i * thm5SignQ j := by
  rw [thm5EQ, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
  congr 1
  rw [← thm5U0Q_mulVec_signQ]
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma thm5V1Q_apply (i j : Fin 6) :
    thm5V1Q i j =
      (thm5DiagQ j * (thm5U0Q i j - thm5SignQ i * thm5U0sQ j) +
        thm5DiagQ i * (thm5U0Q i j - thm5U0sQ i * thm5SignQ j)) /
        (thm5DiagQ i + thm5DiagQ j) := by
  simp only [thm5V1Q, of_apply, thm5EQ_mul_U0Q_apply, thm5U0Q_mul_EQ_apply]

private lemma thm5U0Q_mul_self_trace : (thm5U0Q * thm5U0Q).trace = 426 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_six]
  norm_num [thm5U0Q]

private lemma thm5V1Q_00 : thm5V1Q 0 0 = -12 := by
  rw [thm5V1Q_apply]
  norm_num [thm5DiagQ, thm5U0Q, thm5SignQ, thm5U0sQ]

private lemma thm5V1Q_mul_U0Q_trace :
    (thm5V1Q * thm5U0Q).trace = -(thm5AlphaDen : ℚ) / 99019902000101000199019901 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_six, thm5V1Q_apply]
  norm_num [thm5DiagQ, thm5U0Q, thm5SignQ, thm5U0sQ, thm5AlphaDen]

private lemma thm5V_mul_U0_trace : (thm5V * thm5U0).trace = 0 := by
  have htr0 : (thm5U0 * thm5U0).trace = (426 : ℝ) := by
    rw [thm5U0, matrix_map_ratCast_mul, matrix_trace_map_ratCast, thm5U0Q_mul_self_trace]
    norm_num
  have htr1 : (thm5V1 * thm5U0).trace = -(thm5AlphaDen : ℝ) / 99019902000101000199019901 := by
    rw [thm5V1, thm5U0, matrix_map_ratCast_mul, matrix_trace_map_ratCast, thm5V1Q_mul_U0Q_trace]
    push_cast
    rfl
  rw [thm5V_eq_add_smul, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul,
    htr0, htr1]
  norm_num [thm5Alpha, thm5AlphaNum, thm5AlphaDen]

private noncomputable def thm5A0 : Matrix (Fin 6) (Fin 6) ℝ :=
  diagonal thm5SqrtDiag⁻¹ * thm5V * diagonal thm5SqrtDiag⁻¹

private def thm5DeltaX : Matrix (Fin 6) (Fin 6) ℝ :=
  diagonal thm5SqrtDiag * thm5U0 * diagonal thm5SqrtDiag

private lemma thm5A0_isSymm : thm5A0.IsSymm := by
  rw [thm5A0, IsSymm, transpose_mul, transpose_mul, diagonal_transpose, thm5V_isSymm.eq,
    Matrix.mul_assoc]

private lemma thm5DeltaX_isSymm : thm5DeltaX.IsSymm := by
  rw [thm5DeltaX, IsSymm, transpose_mul, transpose_mul, diagonal_transpose, thm5U0_isSymm.eq,
    Matrix.mul_assoc]

private lemma thm5A0_00_ne_zero : thm5A0 0 0 ≠ 0 := by
  have hs0 : thm5SqrtDiag 0 = 1 := by simp [thm5SqrtDiag]
  have hV00 : thm5V 0 0 = 1 - 2 * thm5Alpha := by
    have hU00 : thm5U0 0 0 = 1 := by simp [thm5U0, thm5U0Q]
    have hV1_00 : thm5V1 0 0 = -12 := by
      simp [thm5V1, thm5V1Q_00]
    rw [thm5V_eq_add_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU00, hV1_00]
    ring
  have hA00 : thm5A0 0 0 = thm5V 0 0 := by
    simp [thm5A0, hs0]
  rw [hA00, hV00]
  norm_num [thm5Alpha, thm5AlphaNum, thm5AlphaDen]

private lemma thm5A0_mul_deltaX_trace : (thm5A0 * thm5DeltaX).trace = 0 := by
  calc (thm5A0 * thm5DeltaX).trace
    _ = (diagonal thm5SqrtDiag⁻¹ * (thm5V *
          (diagonal thm5SqrtDiag⁻¹ * diagonal thm5SqrtDiag) * thm5U0 *
          diagonal thm5SqrtDiag)).trace := by
        simp only [thm5A0, thm5DeltaX, Matrix.mul_assoc]
    _ = (diagonal thm5SqrtDiag⁻¹ * (thm5V * thm5U0 * diagonal thm5SqrtDiag)).trace := by
        rw [thm5DiagSqrt_inv_mul, Matrix.mul_one]
    _ = ((thm5V * thm5U0) * (diagonal thm5SqrtDiag * diagonal thm5SqrtDiag⁻¹)).trace := by
        rw [trace_mul_comm (diagonal thm5SqrtDiag⁻¹) _, Matrix.mul_assoc]
    _ = (thm5V * thm5U0).trace := by
        rw [thm5DiagSqrt_mul_inv, Matrix.mul_one]
    _ = 0 := thm5V_mul_U0_trace

private lemma thm5_zhangTransform_eq_zero :
    zhangTransform 1 (thm5X * (-thm5A0) + thm5DeltaX * thm5S) = 0 := by
  rw [zhangTransform_def, inv_one, transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]
  suffices hsum : thm5X * (-thm5A0) + thm5DeltaX * thm5S +
      (thm5X * (-thm5A0) + thm5DeltaX * thm5S)ᵀ = 0 by
    rw [hsum, smul_zero]
  have hXA : thm5X * (-thm5A0) = -(diagonal thm5SqrtDiag * thm5V * diagonal thm5SqrtDiag⁻¹) := by
    have hX_fac : thm5X = diagonal thm5SqrtDiag * diagonal thm5SqrtDiag := by
      rw [diagonal_mul_diagonal]
      exact (congrArg diagonal (funext thm5SqrtDiag_mul_self)).symm
    rw [Matrix.mul_neg, hX_fac, thm5A0]
    congr 1
    calc diagonal thm5SqrtDiag * diagonal thm5SqrtDiag *
          (diagonal thm5SqrtDiag⁻¹ * thm5V * diagonal thm5SqrtDiag⁻¹)
      _ = diagonal thm5SqrtDiag * (diagonal thm5SqrtDiag * diagonal thm5SqrtDiag⁻¹) *
            thm5V * diagonal thm5SqrtDiag⁻¹ := by simp only [Matrix.mul_assoc]
      _ = diagonal thm5SqrtDiag * thm5V * diagonal thm5SqrtDiag⁻¹ := by
          rw [thm5DiagSqrt_mul_inv, Matrix.mul_one]
  have hDXS : thm5DeltaX * thm5S =
      diagonal thm5SqrtDiag * (thm5U0 * thm5Mc) * diagonal thm5SqrtDiag⁻¹ := by
    rw [thm5DeltaX, thm5S]
    calc diagonal thm5SqrtDiag * thm5U0 * diagonal thm5SqrtDiag *
          (diagonal thm5SqrtDiag⁻¹ * thm5Mc * diagonal thm5SqrtDiag⁻¹)
      _ = diagonal thm5SqrtDiag * thm5U0 * (diagonal thm5SqrtDiag * diagonal thm5SqrtDiag⁻¹) *
            thm5Mc * diagonal thm5SqrtDiag⁻¹ := by simp only [Matrix.mul_assoc]
      _ = diagonal thm5SqrtDiag * (thm5U0 * thm5Mc) * diagonal thm5SqrtDiag⁻¹ := by
          rw [thm5DiagSqrt_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hM : thm5X * (-thm5A0) + thm5DeltaX * thm5S =
      diagonal thm5SqrtDiag * (-thm5V + thm5U0 * thm5Mc) * diagonal thm5SqrtDiag⁻¹ := by
    rw [hXA, hDXS, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul]
  rw [hM]
  ext i j
  have hUM : (thm5U0 * thm5Mc) j i = (thm5Mc * thm5U0) i j := by
    have ht : (thm5U0 * thm5Mc)ᵀ = thm5Mc * thm5U0 := by
      rw [transpose_mul, thm5Mc_isSymm.eq, thm5U0_isSymm.eq]
    simpa only [transpose_apply] using congrFun (congrFun ht i) j
  have hsi : thm5SqrtDiag i = thm5Diag i * (thm5SqrtDiag i)⁻¹ := by
    rw [← thm5SqrtDiag_mul_self i, mul_assoc, mul_inv_cancel₀ (thm5SqrtDiag_pos i).ne', mul_one]
  have hsj : thm5SqrtDiag j = thm5Diag j * (thm5SqrtDiag j)⁻¹ := by
    rw [← thm5SqrtDiag_mul_self j, mul_assoc, mul_inv_cancel₀ (thm5SqrtDiag_pos j).ne', mul_one]
  have hV_cancel :
      (thm5Diag i + thm5Diag j) * thm5V i j =
        thm5Diag j * (thm5Mc * thm5U0) i j + thm5Diag i * (thm5U0 * thm5Mc) i j := by
    have hden : thm5Diag i + thm5Diag j ≠ 0 :=
      (add_pos (thm5Diag_pos i) (thm5Diag_pos j)).ne'
    simp only [thm5V, of_apply]
    exact mul_div_cancel₀ _ hden
  have hdiag : ∀ (M : Matrix (Fin 6) (Fin 6) ℝ) (a b : Fin 6),
      (diagonal thm5SqrtDiag * M * diagonal thm5SqrtDiag⁻¹) a b =
        thm5SqrtDiag a * M a b * (thm5SqrtDiag b)⁻¹ := fun M a b ↦ by
    simp only [Matrix.mul_apply, diagonal_apply, Pi.inv_apply, mul_ite, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [Matrix.add_apply, transpose_apply, Matrix.zero_apply]
  rw [hdiag _ i j, hdiag _ j i, Matrix.add_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.neg_apply, thm5V_isSymm.apply i j, hUM]
  have h1 : thm5SqrtDiag i * (thm5SqrtDiag j)⁻¹ =
      thm5Diag i * ((thm5SqrtDiag i)⁻¹ * (thm5SqrtDiag j)⁻¹) := by
    rw [congrArg (· * (thm5SqrtDiag j)⁻¹) hsi, mul_assoc]
  have h2 : thm5SqrtDiag j * (thm5SqrtDiag i)⁻¹ =
      thm5Diag j * ((thm5SqrtDiag i)⁻¹ * (thm5SqrtDiag j)⁻¹) := by
    rw [congrArg (· * (thm5SqrtDiag i)⁻¹) hsj]
    ring
  have hzero : -(thm5Diag i + thm5Diag j) * thm5V i j +
      thm5Diag i * (thm5U0 * thm5Mc) i j + thm5Diag j * (thm5Mc * thm5U0) i j = 0 := by
    linarith [hV_cancel]
  calc thm5SqrtDiag i * (-thm5V i j + (thm5U0 * thm5Mc) i j) * (thm5SqrtDiag j)⁻¹ +
        thm5SqrtDiag j * (-thm5V i j + (thm5Mc * thm5U0) i j) * (thm5SqrtDiag i)⁻¹
    _ = (thm5SqrtDiag i * (thm5SqrtDiag j)⁻¹) * (-thm5V i j + (thm5U0 * thm5Mc) i j) +
          (thm5SqrtDiag j * (thm5SqrtDiag i)⁻¹) * (-thm5V i j + (thm5Mc * thm5U0) i j) := by
        ring
    _ = (-(thm5Diag i + thm5Diag j) * thm5V i j + thm5Diag i * (thm5U0 * thm5Mc) i j +
          thm5Diag j * (thm5Mc * thm5U0) i j) * ((thm5SqrtDiag i)⁻¹ * (thm5SqrtDiag j)⁻¹) := by
        rw [h1, h2]
        ring
    _ = 0 := by rw [hzero, zero_mul]

/-- **Exact `Fin 6` counterexample to literal Theorem 5 (`sn-article.tex`, lines 946–956)**:
there exists a symmetric, linearly independent `Fin 6` SDO instance `(A, b, C)` with strictly
feasible `(X, y, S)` inside `IsInFrobeniusNeighborhood A b C (9991 / 10000)` (`γ < 1`, `μ = 1`),
such that for **every** nullspace basis `Q₂` of `A`, the AHO (`P = 1`) `(OSS)` matrix
`ossMatrixM A Q₂ 1 X S` has a nontrivial kernel vector (`∃ z ≠ 0, M *ᵥ z = 0`), is not
injective, and `(Mᵀ * M)` is not positive definite (so its condition number is infinite). -/
theorem exists_literal_thm5_singular_fin_six :
    ∃ (A : Fin 1 → Matrix (Fin 6) (Fin 6) ℝ) (b : Fin 1 → ℝ) (C X S : Matrix (Fin 6) (Fin 6) ℝ)
      (y : Fin 1 → ℝ) (γ : ℝ),
      (∀ i, (A i).IsSymm) ∧ C.IsSymm ∧ LinearIndependent ℝ A ∧
      0 ≤ γ ∧ γ < 1 ∧
      IsInFrobeniusNeighborhood A b C γ X y S ∧
      (X * S).trace / (6 : ℝ) = 1 ∧
      ∀ (k : Type) [Fintype k] (Q₂ : Matrix (UpperTriIdx 6) k ℝ),
        IsSdoNullspaceBasis A Q₂ →
        ∃ z : Fin 1 ⊕ k → ℝ, z ≠ 0 ∧
          ossMatrixM A Q₂ 1 X S *ᵥ z = 0 ∧
          ¬ Function.Injective (ossMatrixM A Q₂ 1 X S).mulVec ∧
          ¬ ((ossMatrixM A Q₂ 1 X S)ᵀ * ossMatrixM A Q₂ 1 X S).PosDef := by
  let A : Fin 1 → Matrix (Fin 6) (Fin 6) ℝ := fun _ ↦ thm5A0
  let b : Fin 1 → ℝ := fun _ ↦ (thm5A0 * thm5X).trace
  let y : Fin 1 → ℝ := 0
  let γ : ℝ := 9991 / 10000
  have hA : ∀ i, (A i).IsSymm := fun _ ↦ thm5A0_isSymm
  have hC : thm5S.IsSymm := isHermitian_iff_isSymm.mp thm5S_posDef.isHermitian
  have hAli : LinearIndependent ℝ A := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    fin_cases i
    have h00 := congrFun (congrFun hc 0) 0
    simp only [A, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply] at h00
    exact (mul_eq_zero.mp h00).resolve_right thm5A0_00_ne_zero
  have hprim : IsSdoPrimalInterior A b thm5X :=
    isSdoPrimalInterior_iff.mpr ⟨thm5X_posDef, fun i ↦ by fin_cases i; rfl⟩
  have hdual : IsSdoDualInterior A thm5S y thm5S :=
    isSdoDualInterior_iff.mpr ⟨(sdoDualSlack_zero A thm5S).symm, thm5S_posDef⟩
  have hNF : IsInFrobeniusNeighborhood A b thm5S γ thm5X y thm5S :=
    isInFrobeniusNeighborhood_iff.mpr ⟨hprim, hdual, 1, zero_lt_one, by
      rw [thm5Trace_XS, Fintype.card_fin]; norm_num, thm5Centrality_le⟩
  have hμ : (thm5X * thm5S).trace / (6 : ℝ) = 1 := by
    rw [thm5Trace_XS]; norm_num
  refine ⟨A, b, thm5S, thm5X, thm5S, y, γ, hA, hC, hAli, by norm_num [γ], by norm_num [γ],
    hNF, hμ, fun k _ Q₂ hQ₂ ↦ ?_⟩
  have hnull : sdoConstraintMatrix A *ᵥ thm5DeltaX.svec = 0 := by
    ext i
    rw [sdoConstraintMatrix_mulVec_svec i (hA i) thm5DeltaX_isSymm, Pi.zero_apply]
    exact thm5A0_mul_deltaX_trace
  obtain ⟨lam, hlam⟩ := (isSdoNullspaceBasis_iff.mp hQ₂).2.2 thm5DeltaX.svec hnull
  let Δy : Fin 1 → ℝ := fun _ ↦ 1
  let z : Fin 1 ⊕ k → ℝ := Sum.elim Δy lam
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 (Sum.inl 0)
    simp [z, Δy] at h
  have hX_symm : thm5X.IsSymm := isHermitian_iff_isSymm.mp thm5X_posDef.isHermitian
  have hΔS_symm : (-thm5A0).IsSymm := thm5A0_isSymm.neg
  have hMz : ossMatrixM A Q₂ 1 thm5X thm5S *ᵥ z = 0 := by
    rw [ossMatrixM_def, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, hlam, transpose_sdoConstraintMatrix_mulVec,
      show (∑ i : Fin 1, Δy i • A i) = -(-thm5A0) from by simp [A, Δy], svec_neg, mulVec_neg,
      neg_neg, add_comm,
      ossMatrixE_mulVec_add_ossMatrixF_mulVec 1 hX_symm hC thm5DeltaX_isSymm hΔS_symm,
      thm5_zhangTransform_eq_zero, svec_zero]
  have hnot_inj : ¬ Function.Injective (ossMatrixM A Q₂ 1 thm5X thm5S).mulVec := by
    intro hinj
    exact hz_ne (hinj (hMz.trans (mulVec_zero _).symm))
  have hnot_pd : ¬ ((ossMatrixM A Q₂ 1 thm5X thm5S)ᵀ * ossMatrixM A Q₂ 1 thm5X thm5S).PosDef := by
    intro hpd
    have hpos := hpd.dotProduct_mulVec_pos hz_ne
    have h0 : star z ⬝ᵥ (((ossMatrixM A Q₂ 1 thm5X thm5S)ᵀ *
        ossMatrixM A Q₂ 1 thm5X thm5S) *ᵥ z) = 0 := by
      rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hMz, dotProduct_zero]
    linarith
  exact ⟨z, hz_ne, hMz, hnot_inj, hnot_pd⟩

end LiteralThm5FinSix

/-! ### 2. Exact `Fin 2` Refining-Step Conditioning Blowup `Ω(η²)` -/

section IrRefiningConditioningFinTwo

private def upperTriTwoEquiv : UpperTriIdx 2 ≃ Fin 3 where
  toFun u := if u.1.1 = 0 then if u.1.2 = 0 then 0 else 1 else 2
  invFun
    | 0 => ⟨(0, 0), le_rfl⟩
    | 1 => ⟨(0, 1), by decide⟩
    | 2 => ⟨(1, 1), le_rfl⟩
  left_inv u := by
    rcases u with ⟨⟨i, j⟩, hij⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rfl
    · rfl
    · exact absurd hij (by decide)
    · rfl
  right_inv k := by fin_cases k <;> rfl

private lemma sum_upperTriIdx_two (f : UpperTriIdx 2 → ℝ) :
    ∑ u : UpperTriIdx 2, f u =
      f ⟨(0, 0), le_rfl⟩ + f ⟨(0, 1), by decide⟩ + f ⟨(1, 1), le_rfl⟩ := by
  have h := Fintype.sum_equiv upperTriTwoEquiv f (fun k ↦ f (upperTriTwoEquiv.symm k))
    fun u ↦ by simp
  rw [h, Fin.sum_univ_three]
  rfl

private def irA : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ diagonal ![1, -1]

private noncomputable def irB0 : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private noncomputable def irB1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1 / Real.sqrt 2; 1 / Real.sqrt 2, 0]

private noncomputable def irQ2 : Matrix (UpperTriIdx 2) (Fin 2) ℝ :=
  Matrix.of fun u j ↦ if j = 0 then irB0.svec u else irB1.svec u

private lemma irA_isSymm : ∀ i, (irA i).IsSymm := fun _ ↦ isSymm_diagonal _

private lemma irA_li : LinearIndependent ℝ irA := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  fin_cases i
  have h00 := congrFun (congrFun hc 0) 0
  simpa [irA] using h00

private lemma irB0_isSymm : irB0.IsSymm := isSymm_one.smul _

private lemma irB1_isSymm : irB1.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma irQ2_transpose_mul_self : irQ2ᵀ * irQ2 = 1 := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
  have hB00 : (irB0 * irB0).trace = 1 := by
    rw [irB0, one_div, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, Matrix.one_mul,
      trace_smul, trace_one, Fintype.card_fin]
    norm_num
  have hB11 : (irB1 * irB1).trace = 1 := by
    simp [irB1, trace, Fin.sum_univ_two, hsq]
    norm_num
  have hB01 : (irB0 * irB1).trace = 0 := by
    simp [irB0, irB1, trace, Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j
  · change irB0.svec ⬝ᵥ irB0.svec = 1
    rw [dotProduct_svec_eq_trace_mul irB0_isSymm irB0_isSymm, hB00]
  · change irB0.svec ⬝ᵥ irB1.svec = 0
    rw [dotProduct_svec_eq_trace_mul irB0_isSymm irB1_isSymm, hB01]
  · change irB1.svec ⬝ᵥ irB0.svec = 0
    rw [dotProduct_svec_eq_trace_mul irB1_isSymm irB0_isSymm, trace_mul_comm, hB01]
  · change irB1.svec ⬝ᵥ irB1.svec = 1
    rw [dotProduct_svec_eq_trace_mul irB1_isSymm irB1_isSymm, hB11]

private lemma irConstraint_mul_irQ2 : sdoConstraintMatrix irA * irQ2 = 0 := by
  have hAB0 : (irA 0 * irB0).trace = 0 := by
    simp [irA, irB0, trace, Fin.sum_univ_two]
  have hAB1 : (irA 0 * irB1).trace = 0 := by
    simp [irA, irB1, trace, Matrix.mul_apply, Fin.sum_univ_two]
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · rw [Matrix.mul_apply, Matrix.zero_apply]
    have h : ∑ u, sdoConstraintMatrix irA 0 u * irQ2 u 0 = (irA 0).svec ⬝ᵥ irB0.svec := by
      simp [dotProduct, sdoConstraintMatrix_apply, irQ2]
    rw [h, dotProduct_svec_eq_trace_mul (irA_isSymm 0) irB0_isSymm, hAB0]
  · rw [Matrix.mul_apply, Matrix.zero_apply]
    have h : ∑ u, sdoConstraintMatrix irA 0 u * irQ2 u 1 = (irA 0).svec ⬝ᵥ irB1.svec := by
      simp [dotProduct, sdoConstraintMatrix_apply, irQ2]
    rw [h, dotProduct_svec_eq_trace_mul (irA_isSymm 0) irB1_isSymm, hAB1]

private lemma irConstraint_mul_transpose :
    sdoConstraintMatrix irA * (sdoConstraintMatrix irA)ᵀ = diagonal ![2] := by
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [Matrix.mul_apply]
  have h : ∑ u, sdoConstraintMatrix irA 0 u * (sdoConstraintMatrix irA)ᵀ u 0 =
      (irA 0).svec ⬝ᵥ (irA 0).svec := by
    simp [dotProduct, sdoConstraintMatrix_apply, transpose_apply]
  rw [h, dotProduct_svec_eq_trace_mul (irA_isSymm 0) (irA_isSymm 0)]
  simp [irA, trace, Fin.sum_univ_two]
  norm_num

private lemma irQ2_isNullspaceBasis : IsSdoNullspaceBasis irA irQ2 := by
  refine isSdoNullspaceBasis_iff.mpr ⟨irConstraint_mul_irQ2, ?_, ?_⟩
  · intro x y hxy
    have h1 := congrArg (irQ2ᵀ *ᵥ ·) hxy
    rwa [mulVec_mulVec, mulVec_mulVec, irQ2_transpose_mul_self, one_mulVec, one_mulVec] at h1
  · intro v hv
    let u00 : UpperTriIdx 2 := ⟨(0, 0), le_rfl⟩
    let u01 : UpperTriIdx 2 := ⟨(0, 1), by decide⟩
    let u11 : UpperTriIdx 2 := ⟨(1, 1), le_rfl⟩
    have hv0 := congrFun hv 0
    have hv_eq : v u00 = v u11 := by
      simp only [mulVec, dotProduct, sdoConstraintMatrix_apply, Pi.zero_apply,
        sum_upperTriIdx_two] at hv0
      simp only [irA, svec_apply, diagonal_apply, ↓reduceIte, Fin.isValue, zero_ne_one,
        mul_zero, zero_mul, add_zero, cons_val_zero, cons_val_one, cons_val_fin_one] at hv0
      linarith
    refine ⟨![Real.sqrt 2 * v u00, v u01], ?_⟩
    ext u
    rcases u with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j
    · simp [mulVec, dotProduct, irQ2, irB0, irB1, u00]
    · simp [mulVec, dotProduct, irQ2, irB0, irB1, Fin.sum_univ_two, u01]
    · exfalso; exact absurd hij (by decide)
    · simp [mulVec, dotProduct, irQ2, irB0, irB1, u00, u11, ← hv_eq]

private lemma ossMatrixE_one_smul_one {n : ℕ} (b : ℝ) :
    ossMatrixE (1 : Matrix (Fin n) (Fin n) ℝ) (b • 1) = b • 1 := by
  apply ext_of_mulVec_single
  intro v
  conv_lhs => rw [← svec_svecInv (Pi.single v 1)]
  rw [ossMatrixE_def, inv_one, transpose_one, Matrix.one_mul,
    symmKronecker_mulVec_svec 1 (b • 1) (isSymm_svecInv _), transpose_smul, transpose_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, ← two_smul ℝ, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, svec_smul, svec_svecInv,
    smul_mulVec, one_mulVec]

private lemma ossMatrixF_one_smul_one {n : ℕ} (a : ℝ) :
    ossMatrixF (1 : Matrix (Fin n) (Fin n) ℝ) (a • 1) = a • 1 := by
  apply ext_of_mulVec_single
  intro v
  conv_lhs => rw [← svec_svecInv (Pi.single v 1)]
  rw [ossMatrixF_def, inv_one, transpose_one, Matrix.one_mul,
    symmKronecker_mulVec_svec (a • 1) 1 (isSymm_svecInv _), transpose_smul, transpose_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, ← two_smul ℝ, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, svec_smul, svec_svecInv,
    smul_mulVec, one_mulVec]

private lemma ir_gram_fromCols_eq (a b : ℝ) :
    (Matrix.fromCols (-(a • (sdoConstraintMatrix irA)ᵀ)) (b • irQ2))ᵀ *
      Matrix.fromCols (-(a • (sdoConstraintMatrix irA)ᵀ)) (b • irQ2) =
      diagonal (Sum.elim ![2 * a ^ 2] ![b ^ 2, b ^ 2]) := by
  ext (i | i) (j | j)
  · fin_cases i; fin_cases j
    have h00 := congrFun (congrFun irConstraint_mul_transpose 0) 0
    simp only [Matrix.mul_apply, transpose_apply, Matrix.fromCols_apply_inl, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, diagonal_apply, ↓reduceIte, Sum.elim_inl, Fin.isValue,
      cons_val_fin_one] at h00 ⊢
    calc ∑ u : UpperTriIdx 2,
          -(a * sdoConstraintMatrix irA 0 u) * -(a * sdoConstraintMatrix irA 0 u)
      _ = a ^ 2 *
            ∑ u : UpperTriIdx 2, sdoConstraintMatrix irA 0 u * sdoConstraintMatrix irA 0 u := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by ring
      _ = 2 * a ^ 2 := by rw [h00]; ring
  · have hij := congrFun (congrFun irConstraint_mul_irQ2 i) j
    simp only [Matrix.mul_apply, transpose_apply, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply,
      Matrix.zero_apply, reduceCtorEq, ↓reduceIte] at hij ⊢
    calc ∑ u : UpperTriIdx 2, -(a * (sdoConstraintMatrix irA)ᵀ u i) * (b * irQ2 u j)
      _ = -(a * b) * ∑ u : UpperTriIdx 2, sdoConstraintMatrix irA i u * irQ2 u j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [transpose_apply]; ring
      _ = 0 := by rw [hij, mul_zero]
  · have hji := congrFun (congrFun irConstraint_mul_irQ2 j) i
    simp only [Matrix.mul_apply, transpose_apply, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply,
      Matrix.zero_apply, reduceCtorEq, ↓reduceIte] at hji ⊢
    calc ∑ u : UpperTriIdx 2, (b * irQ2 u i) * -(a * (sdoConstraintMatrix irA)ᵀ u j)
      _ = -(b * a) * ∑ u : UpperTriIdx 2, sdoConstraintMatrix irA j u * irQ2 u i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [transpose_apply]; ring
      _ = 0 := by rw [hji, mul_zero]
  · have hij := congrFun (congrFun irQ2_transpose_mul_self i) j
    simp only [Matrix.mul_apply, transpose_apply, Matrix.fromCols_apply_inr, Matrix.smul_apply,
      smul_eq_mul, diagonal_apply, Sum.elim_inr, Matrix.one_apply] at hij ⊢
    have hsum : ∑ u : UpperTriIdx 2, (b * irQ2 u i) * (b * irQ2 u j) =
        b ^ 2 * ∑ u : UpperTriIdx 2, irQ2 u i * irQ2 u j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hsum, hij]
    fin_cases i <;> fin_cases j <;> simp

private lemma posDef_spectralCond_congr {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hAB : A = B) (hA : A.PosDef) (hB : B.PosDef) :
    hA.spectralCond = hB.spectralCond := by
  subst hAB; rfl

private lemma spectralCond_diagonal_eq {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {d : I → ℝ} {lo hi : ℝ} (hlo_pos : 0 < lo) (hlo : ∀ i, lo ≤ d i) (hhi : ∀ i, d i ≤ hi)
    (hmin_ex : ∃ i, d i = lo) (hmax_ex : ∃ i, d i = hi) :
    ∃ hpd : (diagonal d).PosDef, hpd.spectralCond = hi / lo := by
  have hpd : (diagonal d).PosDef := posDef_diagonal_iff.mpr fun i ↦ hlo_pos.trans_le (hlo i)
  have hsym : (diagonal d).IsSymm := hpd.isHermitian.isSymm
  have hmin_ge : lo ≤ hsym.minEigenvalue := by
    refine hsym.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right (hlo i) (mul_self_nonneg (c i))
    linarith [h1]
  have hmin_le : hsym.minEigenvalue ≤ lo := by
    obtain ⟨i0, hi0⟩ := hmin_ex
    let v : I → ℝ := Pi.single i0 1
    have hv : v ≠ 0 := fun h0 ↦ one_ne_zero (α := ℝ) (by simpa [v] using congrFun h0 i0)
    have heig : diagonal d *ᵥ v = lo • v := by
      ext i
      by_cases hi : i = i0
      · subst hi; simp [v, hi0]
      · simp [v, hi]
    exact (hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
  have hmax_le : hsym.maxEigenvalue ≤ hi := by
    refine hsym.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_right (hhi i) (mul_self_nonneg (c i))
    linarith [h1]
  have hmax_ge : hi ≤ hsym.maxEigenvalue := by
    obtain ⟨i1, hi1⟩ := hmax_ex
    let v : I → ℝ := Pi.single i1 1
    have hv : v ≠ 0 := fun h0 ↦ one_ne_zero (α := ℝ) (by simpa [v] using congrFun h0 i1)
    have heig : diagonal d *ᵥ v = hi • v := by
      ext i
      by_cases hi : i = i1
      · subst hi; simp [v, hi1]
      · simp [v, hi]
    exact (hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2
  refine ⟨hpd, ?_⟩
  rw [PosDef.spectralCond_def, le_antisymm hmax_le hmax_ge, le_antisymm hmin_le hmin_ge]

private lemma posDef_smul_one_fin_two {r : ℝ} (hr : 0 < r) :
    (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  have heq : r • (1 : Matrix (Fin 2) (Fin 2) ℝ) = diagonal fun _ ↦ r := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [heq, posDef_diagonal_iff]
  exact fun _ ↦ hr

/-- **Exact `Fin 2` Case-2 iterative refinement OSS conditioning blowup (`sn-article.tex`, lines
957–960)**: on a strictly complementary `Fin 2` SDO instance with `b = 0`, `HasSdoIPC`, optimal
primal-dual pair `(0, 0, 1)`, and orthonormal nullspace basis `Q₂` (`κ₂(Tᵀ T) = 2`), at every
refining scale `η = 1 / (Xk η * 1).trace ≥ 1` and fixed tolerance `εRef = 1 / 100`, the
central-path `(OSS)` matrix `M = ossMatrixM A Q₂ 1 (XHat η) (SHat η)` satisfies
`Mᵀ * M = diagonal (Sum.elim ![2 * (εRef / (2 * η)) ^ 2] ![η ^ 2, η ^ 2])` and
`κ₂(M) = √(κ₂(Mᵀ M)) = (√2 / εRef) * η ^ 2`, which is `Ω(η ^ 2)` and not `O(1)`. -/
theorem exists_oss_ir_refining_cond_omega_sq_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (Q₂ : Matrix (UpperTriIdx 2) (Fin 2) ℝ) (εRef : ℝ)
      (Xk XHat SHat : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, (A i).IsSymm) ∧ C.IsSymm ∧ LinearIndependent ℝ A ∧ HasSdoIPC A b C ∧
      IsSdoPrimalOptimal A b C 0 ∧ IsSdoDualOptimal A b C 0 1 ∧
      Q₂ᵀ * Q₂ = 1 ∧ IsSdoNullspaceBasis A Q₂ ∧
      (∃ hT : ((ossBlockT A Q₂)ᵀ * ossBlockT A Q₂).PosDef, hT.spectralCond = 2) ∧
      εRef = 1 / 100 ∧
      (∀ η ∈ Set.Ici (1 : ℝ),
        IsSdoPrimalInterior A b (Xk η) ∧ IsSdoDualInterior A C 0 1 ∧
        1 / (Xk η * 1).trace = η ∧
        IsSdoCentralPath A (η • b) (η • 1) (εRef / 2) (XHat η) 0 (SHat η) ∧
        (XHat η * SHat η).trace = εRef ∧
        (ossMatrixM A Q₂ 1 (XHat η) (SHat η))ᵀ * ossMatrixM A Q₂ 1 (XHat η) (SHat η) =
          diagonal (Sum.elim ![2 * (εRef / (2 * η)) ^ 2] ![η ^ 2, η ^ 2]) ∧
        ∃ hG : ((ossMatrixM A Q₂ 1 (XHat η) (SHat η))ᵀ *
            ossMatrixM A Q₂ 1 (XHat η) (SHat η)).PosDef,
          Real.sqrt hG.spectralCond = (Real.sqrt 2 / εRef) * η ^ 2) ∧
      ∀ κ : ℝ → ℝ,
        (∀ η ∈ Set.Ici (1 : ℝ),
          ∀ hG : ((ossMatrixM A Q₂ 1 (XHat η) (SHat η))ᵀ *
              ossMatrixM A Q₂ 1 (XHat η) (SHat η)).PosDef,
            κ η = Real.sqrt hG.spectralCond) →
        IsBigOmegaCost (Set.Ici (1 : ℝ)) κ (fun η ↦ η ^ 2) ∧
          ¬ IsBigOCost (Set.Ici (1 : ℝ)) κ (fun _ ↦ 1) := by
  let b : Fin 1 → ℝ := 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let εRef : ℝ := 1 / 100
  let Xk : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun η ↦ (1 / (2 * η)) • 1
  let XHat : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun η ↦ (εRef / (2 * η)) • 1
  let SHat : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun η ↦ η • 1
  have htr_irA : (irA 0).trace = 0 := by
    simp [irA, trace, Fin.sum_univ_two]
  have hprim_one : IsSdoPrimalInterior irA b 1 :=
    isSdoPrimalInterior_iff.mpr ⟨PosDef.one, fun i ↦ by fin_cases i; simpa [b] using htr_irA⟩
  have hdual_one : IsSdoDualInterior irA C 0 1 :=
    isSdoDualInterior_iff.mpr ⟨(sdoDualSlack_zero irA C).symm, PosDef.one⟩
  have hipc : HasSdoIPC irA b C :=
    hasSdoIPC_iff.mpr ⟨⟨1, hprim_one⟩, ⟨0, 1, hdual_one⟩⟩
  have h0_feas : IsSdpPrimalFeasible irA b 0 :=
    isSdpPrimalFeasible_iff.mpr ⟨PosSemidef.zero, fun i ↦ by simp [b]⟩
  have h1_feas : IsSdoDualFeasible irA C 0 1 := hdual_one.isSdoDualFeasible
  have hgap0 : sdpPrimalObj C (0 : Matrix (Fin 2) (Fin 2) ℝ) = sdpDualObj b (0 : Fin 1 → ℝ) := by
    simp [sdpPrimalObj_def, sdpDualObj_def]
  obtain ⟨hP_opt, hD_opt⟩ := sdo_optimal_of_zero_gap h0_feas h1_feas hgap0
  have hT_eq : (ossBlockT irA irQ2)ᵀ * ossBlockT irA irQ2 =
      diagonal (Sum.elim (![2] : Fin 1 → ℝ) (![1, 1] : Fin 2 → ℝ)) := by
    simp only [ossBlockT_def, fromBlocks_transpose, transpose_transpose, transpose_zero,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      irConstraint_mul_transpose, irQ2_transpose_mul_self]
    ext (i | i) (j | j)
    · fin_cases i; fin_cases j; simp
    · simp
    · simp
    · fin_cases i <;> fin_cases j <;> simp
  have hT_cond : ∃ hT : ((ossBlockT irA irQ2)ᵀ * ossBlockT irA irQ2).PosDef,
      hT.spectralCond = 2 := by
    have hdiag_cond := spectralCond_diagonal_eq
      (d := Sum.elim (![2] : Fin 1 → ℝ) (![1, 1] : Fin 2 → ℝ)) (lo := 1) (hi := 2)
      zero_lt_one
      (fun x ↦ by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> norm_num)
      (fun x ↦ by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> norm_num)
      ⟨Sum.inr 0, by simp⟩ ⟨Sum.inl 0, by simp⟩
    obtain ⟨hpd, hsc⟩ := hdiag_cond
    have hT : ((ossBlockT irA irQ2)ᵀ * ossBlockT irA irQ2).PosDef := hT_eq ▸ hpd
    exact ⟨hT, (posDef_spectralCond_congr hT_eq hT hpd).trans (by simpa using hsc)⟩
  have hper : ∀ η ∈ Set.Ici (1 : ℝ),
      IsSdoPrimalInterior irA b (Xk η) ∧ IsSdoDualInterior irA C 0 1 ∧
      1 / (Xk η * 1).trace = η ∧
      IsSdoCentralPath irA (η • b) (η • 1) (εRef / 2) (XHat η) 0 (SHat η) ∧
      (XHat η * SHat η).trace = εRef ∧
      (ossMatrixM irA irQ2 1 (XHat η) (SHat η))ᵀ * ossMatrixM irA irQ2 1 (XHat η) (SHat η) =
        diagonal (Sum.elim ![2 * (εRef / (2 * η)) ^ 2] ![η ^ 2, η ^ 2]) ∧
      ∃ hG : ((ossMatrixM irA irQ2 1 (XHat η) (SHat η))ᵀ *
          ossMatrixM irA irQ2 1 (XHat η) (SHat η)).PosDef,
        Real.sqrt hG.spectralCond = (Real.sqrt 2 / εRef) * η ^ 2 := by
    intro η hη
    have hη_ge : 1 ≤ η := hη
    have hη_pos : 0 < η := zero_lt_one.trans_le hη_ge
    have hε_pos : 0 < εRef := by norm_num [εRef]
    have hXk_pd : (Xk η).PosDef := posDef_smul_one_fin_two (by positivity)
    have hXk_prim : IsSdoPrimalInterior irA b (Xk η) :=
      isSdoPrimalInterior_iff.mpr ⟨hXk_pd, fun i ↦ by
        fin_cases i; simp [Xk, trace_smul, htr_irA, b]⟩
    have hXk_tr : 1 / (Xk η * 1).trace = η := by
      rw [Matrix.mul_one]
      dsimp only [Xk]
      rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      field_simp [hη_pos.ne']
      norm_num
    have hXHat_pd : (XHat η).PosDef := posDef_smul_one_fin_two (by positivity)
    have hSHat_pd : (SHat η).PosDef := posDef_smul_one_fin_two hη_pos
    have hXHat_prim : IsSdoPrimalInterior irA (η • b) (XHat η) :=
      isSdoPrimalInterior_iff.mpr ⟨hXHat_pd, fun i ↦ by
        fin_cases i; simp [XHat, trace_smul, htr_irA, b]⟩
    have hSHat_dual : IsSdoDualInterior irA (η • 1) 0 (SHat η) :=
      isSdoDualInterior_iff.mpr ⟨(sdoDualSlack_zero irA (η • 1)).symm, hSHat_pd⟩
    have hXS_eq : XHat η * SHat η = (εRef / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp only [XHat, SHat]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
      congr 1
      field_simp [hη_pos.ne']
    have hcp : IsSdoCentralPath irA (η • b) (η • 1) (εRef / 2) (XHat η) 0 (SHat η) :=
      isSdoCentralPath_iff.mpr ⟨hXHat_prim, hSHat_dual, hXS_eq⟩
    have htr_hat : (XHat η * SHat η).trace = εRef := by
      rw [hXS_eq, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      norm_num [εRef]
    have hM_eq : ossMatrixM irA irQ2 1 (XHat η) (SHat η) =
        Matrix.fromCols (-((εRef / (2 * η)) • (sdoConstraintMatrix irA)ᵀ)) (η • irQ2) := by
      rw [ossMatrixM_def]
      dsimp only [XHat, SHat]
      simp only [ossMatrixF_one_smul_one, ossMatrixE_one_smul_one, Matrix.smul_mul, Matrix.one_mul]
    have hG_eq :
        (ossMatrixM irA irQ2 1 (XHat η) (SHat η))ᵀ * ossMatrixM irA irQ2 1 (XHat η) (SHat η) =
          diagonal (Sum.elim ![2 * (εRef / (2 * η)) ^ 2] ![η ^ 2, η ^ 2]) := by
      rw [hM_eq, ir_gram_fromCols_eq]
    have hlo_pos : 0 < 2 * (εRef / (2 * η)) ^ 2 := by positivity
    have hlo_le : 2 * (εRef / (2 * η)) ^ 2 ≤ η ^ 2 := by
      have h1 : 2 * (εRef / (2 * η)) ^ 2 ≤ 1 := by
        have hsq : 1 ≤ η ^ 2 := by nlinarith
        have hden : 0 < (2 * η) ^ 2 := by positivity
        rw [div_pow, mul_div_assoc', div_le_one hden]
        dsimp [εRef]
        nlinarith
      nlinarith
    have hdiag_cond := spectralCond_diagonal_eq
      (d := Sum.elim ![2 * (εRef / (2 * η)) ^ 2] ![η ^ 2, η ^ 2])
      (lo := 2 * (εRef / (2 * η)) ^ 2) (hi := η ^ 2)
      hlo_pos
      (fun x ↦ by
        rcases x with i | j <;> [fin_cases i; fin_cases j] <;>
          [exact le_rfl; exact hlo_le; exact hlo_le])
      (fun x ↦ by
        rcases x with i | j <;> [fin_cases i; fin_cases j] <;>
          [exact hlo_le; exact le_rfl; exact le_rfl])
      ⟨Sum.inl 0, by simp⟩ ⟨Sum.inr 0, by simp⟩
    obtain ⟨hpd, hsc⟩ := hdiag_cond
    have hG_pd : ((ossMatrixM irA irQ2 1 (XHat η) (SHat η))ᵀ *
        ossMatrixM irA irQ2 1 (XHat η) (SHat η)).PosDef := hG_eq ▸ hpd
    have hG_sc : hG_pd.spectralCond = η ^ 2 / (2 * (εRef / (2 * η)) ^ 2) :=
      (posDef_spectralCond_congr hG_eq hG_pd hpd).trans hsc
    have hsqrt_sc : Real.sqrt hG_pd.spectralCond = (Real.sqrt 2 / εRef) * η ^ 2 := by
      have hsc_id : hG_pd.spectralCond = 2 * (η ^ 2 / εRef) ^ 2 := by
        rw [hG_sc]
        field_simp [hη_pos.ne', hε_pos.ne']
      rw [hsc_id, Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]
      ring
    exact ⟨hXk_prim, hdual_one, hXk_tr, hcp, htr_hat, hG_eq, hG_pd, hsqrt_sc⟩
  refine ⟨irA, b, C, irQ2, εRef, Xk, XHat, SHat, irA_isSymm, isSymm_one, irA_li, hipc,
    hP_opt, hD_opt, irQ2_transpose_mul_self, irQ2_isNullspaceBasis, hT_cond, rfl, hper,
    fun κ hκ ↦ ?_⟩
  have hε_pos : 0 < εRef := by norm_num [εRef]
  refine ⟨isBigOmegaCost_iff.mpr ⟨Real.sqrt 2 / εRef, by positivity, fun η hη ↦ ?_⟩, ?_⟩
  · obtain ⟨-, -, -, -, -, -, hG_pd, hsc⟩ := hper η hη
    rw [hκ η hη hG_pd, hsc, abs_of_nonneg (sq_nonneg η), abs_of_nonneg (by positivity)]
  · intro hO
    rcases isBigOCost_iff.mp hO with ⟨c, hc_pos, hcb⟩
    let η : ℝ := max 1 (c * εRef + 1)
    have hη1 : 1 ≤ η := le_max_left _ _
    have hηc : c * εRef + 1 ≤ η := le_max_right _ _
    obtain ⟨-, -, -, -, -, -, hG_pd, hsc⟩ := hper η hη1
    have hb := hcb η hη1
    rw [hκ η hη1 hG_pd, hsc, abs_of_nonneg (by positivity), abs_one, mul_one] at hb
    have hsqrt2 : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hη_le_sq : η ≤ η ^ 2 := by nlinarith
    have hlo1 : (1 / εRef) * η ≤ (Real.sqrt 2 / εRef) * η ^ 2 := by
      have h1 : 1 / εRef ≤ Real.sqrt 2 / εRef := div_le_div_of_nonneg_right hsqrt2 hε_pos.le
      calc (1 / εRef) * η ≤ (Real.sqrt 2 / εRef) * η :=
            mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hη1)
        _ ≤ (Real.sqrt 2 / εRef) * η ^ 2 := mul_le_mul_of_nonneg_left hη_le_sq (by positivity)
    have hlo2 : c + 1 / εRef ≤ (1 / εRef) * η := by
      have h1 := mul_le_mul_of_nonneg_left hηc (inv_nonneg.mpr hε_pos.le)
      rw [one_div]
      linarith [show εRef⁻¹ * (c * εRef + 1) = c + εRef⁻¹ from by
        field_simp [hε_pos.ne']]
    linarith

end IrRefiningConditioningFinTwo

end Papers.arxiv_2312_11253
