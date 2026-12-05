module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Kumar, Deepmala, A. K. Das, "New
   Relaxation Modulus Based Iterative Method for Large and Sparse Implicit Complementarity
   Problem", arXiv:2306.03563, https://arxiv.org/abs/2306.03563. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03563.Convergence

/-!
# Counterexamples for Source Statement Discrepancies in `arXiv:2306.03563`

This module constructs compiling counterexamples on genuine carriers for the four mathematical
statement discrepancies documented in `README.md#formalization-notes`:

1. **Lemma 2.1(3) (`main.tex:154`)**: `A ≤ B` entrywise does not imply `perronRoot A ≤ perronRoot B`
   without `0 ≤ A` (`lemma2_1_part3_counterexample`).
2. **Lemma 2.5(1) (`main.tex:175`)**: placing `-ζ(z)` outside the `γ / 2` factor in
   `x = (γ / 2)(z - Ω⁻¹ ω) - ζ(z)` fails the Hong–Li modulus representation when `γ ≠ 2` and
   `ζ(z) ≠ 0` (`lemma2_5_hongLi_formula_counterexample`).
3. **Theorem 4.3 (`main.tex:449–450`)**: omitting `0 ≤ β` permits negative `β` for which
   `0 ≤ max α β * ρ(...) < min 1 α` holds on an `H_+`-matrix while the NRMAOR error matrix has
   Perron root `≥ 1` (`theorem4_3_negative_beta_counterexample`).
4. **Theorem 4.3 (`main.tex:446, 450` vs `main.tex:518`)**: omitting parentheses distributing
   `D_{\Omega_1}^{-1}` over `|B_{\Omega_1}| + |A| \Psi |A^{-1}| \Omega_2` produces a distinct
   spectral-radius threshold exceeding `1` on a convergent `1 × 1` `H_+`-matrix instance
   (`theorem4_3_unparenthesized_gain_counterexample`).

## Main declarations

- `lemma2_1_part3_counterexample`
- `lemma2_5_hongLi_formula_counterexample`
- `theorem4_3_negative_beta_counterexample`
- `theorem4_3_unparenthesized_gain_counterexample`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.03563`):
- Lemma 2.1(3), `\label{lem1}` (`main.tex:154`): `lemma2_1_part3_counterexample`.
- Lemma 2.5(1), `\label{eq1'}` (`main.tex:175`): `lemma2_5_hongLi_formula_counterexample`.
- Theorem 4.3, `\label{thm3}` (`main.tex:446, 449–450, 518`):
  `theorem4_3_negative_beta_counterexample`, `theorem4_3_unparenthesized_gain_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2306_03563

open Filter Matrix
open scoped Topology

/-! ### 1. Monotonicity of Perron root requires nonnegativity (Lemma 2.1(3)) -/

/-- **Counterexample to unguarded Lemma 2.1(3) (`main.tex:154`)**: for `A = (-2 : ℝ) • 1` and
`B = 0` in `Matrix (Fin 2) (Fin 2) ℝ`, we have `A i j ≤ B i j` for all `i, j`, yet
`perronRoot B < perronRoot A` (`0 < 2`). -/
theorem lemma2_1_part3_counterexample :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, A i j ≤ B i j) ∧ perronRoot B < perronRoot A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let B : Matrix (Fin 2) (Fin 2) ℝ := 0
  refine ⟨A, B, fun i j ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; simp [A, B]
    · simp [A, B, hij]
  · let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
    have hB0 : perronRoot B = 0 := by
      rw [perronRoot_eq_gelfandRadius]
      simp [B, gelfandRadius_zero]
    have hmap : A.map Complex.ofReal = (-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [A, hij]
    have hA2 : perronRoot A = 2 := by
      rw [perronRoot_eq_gelfandRadius, hmap, gelfandRadius_smul, gelfandRadius_one]
      norm_num
    linarith

/-! ### 2. Hong–Li modulus transformation scaling of `ζ(z)` (Lemma 2.5(1)) -/

/-- **Counterexample to literal Lemma 2.5(1) (`main.tex:175`)**: for `A = 1`, `M = 1`, `N = 0`,
`q = 0`, `ζ(v) = 1`, `ω = 1`, `γ = 4`, and ICP solution `z = 1` on `Fin 1`, the literal vector
`x_lit = (γ / 2) • (z - (diagonal ω)⁻¹ *ᵥ (A *ᵥ z + q)) - ζ z` equals `-1` and violates
`A *ᵥ z + q = γ⁻¹ • (diagonal ω *ᵥ (vecAbs x_lit - x_lit))`. -/
theorem lemma2_5_hongLi_formula_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let q : Fin 1 → ℝ := 0
    let ζ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 1
    let ω : Fin 1 → ℝ := 1
    let γ : ℝ := 4
    let z : Fin 1 → ℝ := 1
    let x_lit : Fin 1 → ℝ := (γ / 2) • (z - (diagonal ω)⁻¹ *ᵥ (A *ᵥ z + q)) - ζ z
    IsICPSolution A q ζ z ∧
      A *ᵥ z + q ≠ γ⁻¹ • (diagonal ω *ᵥ (vecAbs x_lit - x_lit)) := by
  intro A q ζ ω γ z x_lit
  refine ⟨?_, ?_⟩
  · rw [isICPSolution_iff_mul_eq_zero]
    refine ⟨fun i ↦ by fin_cases i; norm_num [A, q, z],
      fun i ↦ by fin_cases i; norm_num [z, ζ],
      fun i ↦ by fin_cases i; norm_num [z, ζ]⟩
  · intro heq
    have h0 := congrFun heq 0
    have hinv : (diagonal ω)⁻¹ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [show diagonal ω = (1 : Matrix (Fin 1) (Fin 1) ℝ) from diagonal_one]
      exact inv_one
    simp only [x_lit, hinv, A, q, ζ, ω, γ, z, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, mulVec_diagonal,
      vecAbs_apply] at h0
    norm_num at h0

/-! ### 3. Parameter restrictions in Theorem 4.3 (`main.tex:446, 449–450`) -/

/-- **Counterexample to Theorem 4.3 (`main.tex:449–450`) without `0 ≤ β`**: on the `H_+`-matrix
`A = Matrix.of ![![2, -1], ![-1, 2]]` with `ω₁ = 1`, `ω₂ = ![2, 2]`, `φ = 0`, `Ψ = 0`, `α = 1`,
and `β = -10`, all hypotheses of Theorem 4.3 except `0 ≤ β` hold, yet the NRMAOR error matrix
`L = Matrix.of ![![0, 1 / 2], ![3, 5 / 4]]` has Perron root `≥ 5 / 4 > 1`. -/
theorem theorem4_3_negative_beta_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
    let ω₁ : Fin 2 → ℝ := 1
    let ω₂ : Fin 2 → ℝ := ![2, 2]
    let φ : Fin 2 → ℝ := 0
    let Ψ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let α : ℝ := 1
    let β : ℝ := -10
    IsHPlusMatrix A ∧
      (∀ i, (A * diagonal ω₁) i i ≤ ω₂ i) ∧
      0 ≤ max α β * perronRoot ((A.diagPart * diagonal ω₁)⁻¹ *
        ((A.strictLowerNegPart * diagonal ω₁ + A.strictUpperNegPart * diagonal ω₁) +
          A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)) ∧
      max α β * perronRoot ((A.diagPart * diagonal ω₁)⁻¹ *
        ((A.strictLowerNegPart * diagonal ω₁ + A.strictUpperNegPart * diagonal ω₁) +
          A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)) < min 1 α ∧
      1 ≤ perronRoot (nrmErrorMatrix A (aorM A α β) (aorN A α β) φ ω₁ ω₂ Ψ) := by
  intro A ω₁ ω₂ φ Ψ α β
  have hA_H : A.IsHMatrix := by
    rw [isHMatrix_finTwo_iff]; norm_num [A]
  have hA_Hplus : IsHPlusMatrix A :=
    ⟨hA_H, fun i ↦ by fin_cases i <;> norm_num [A]⟩
  have hω₂_ge : ∀ i, (A * diagonal ω₁) i i ≤ ω₂ i := fun i ↦ by
    fin_cases i <;> simp [A, ω₁, ω₂]
  have hDinv : (A.diagPart * diagonal ω₁)⁻¹ = Matrix.of ![![(1 : ℝ) / 2, 0], ![0, 1 / 2]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, ω₁, diagPart_def, Matrix.mul_apply, Fin.sum_univ_two]
  set J := (A.diagPart * diagonal ω₁)⁻¹ *
    ((A.strictLowerNegPart * diagonal ω₁ + A.strictUpperNegPart * diagonal ω₁) +
      A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)
  have hJ_sq : J ^ 2 = ((1 : ℝ) / 4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hJ_eq : J = Matrix.of ![![(1 : ℝ) / 2, 0], ![0, 1 / 2]] *
        ((A.strictLowerNegPart * diagonal ω₁ + A.strictUpperNegPart * diagonal ω₁) +
          A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂) := by
      dsimp only [J]; rw [hDinv]
    rw [hJ_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail, A, ω₁, ω₂, Ψ,
        strictLowerNegPart_def, strictUpperNegPart_def] <;> norm_num
  have hρJ : perronRoot J = 1 / 2 := by
    let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
    have hJC2 : (J.map Complex.ofReal) ^ 2 = ((1 : ℂ) / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← show (J ^ 2).map Complex.ofReal = (J.map Complex.ofReal) ^ 2 by
        ext i j; simp [sq, Matrix.mul_apply], hJ_sq]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hg2 : gelfandRadius (J.map Complex.ofReal) ^ 2 = 1 / 4 := by
      rw [← gelfandRadius_pow _ 2, hJC2, gelfandRadius_smul, gelfandRadius_one]
      norm_num
    rw [perronRoot_eq_gelfandRadius]
    have hnn := perronRoot_nonneg J
    rw [perronRoot_eq_gelfandRadius] at hnn
    nlinarith
  refine ⟨hA_Hplus, hω₂_ge, ?_, ?_, ?_⟩
  · rw [hρJ]; norm_num [α, β]
  · rw [hρJ]; norm_num [α, β]
  · set W : Matrix (Fin 2) (Fin 2) ℝ :=
      diagonal ω₂ + aorM A α β * diagonal ω₁ + diagonal φ * diagonal ω₁
    have hW_eq : W = Matrix.of ![![4, 0], ![10, 4]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [W, A, ω₁, ω₂, φ, α, β, aorM_def, diagPart_def, strictLowerNegPart_def,
          Matrix.add_apply, Matrix.sub_apply] <;> norm_num
    have hWinv : W⁻¹ = Matrix.of ![![(1 : ℝ) / 4, 0], ![-5 / 8, 1 / 4]] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hW_eq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    set L : Matrix (Fin 2) (Fin 2) ℝ := nrmErrorMatrix A (aorM A α β) (aorN A α β) φ ω₁ ω₂ Ψ
    have hL_entries : L = Matrix.of ![![0, (1 : ℝ) / 2], ![3, 5 / 4]] := by
      change W⁻¹.entrywiseAbs * _ = _
      rw [hWinv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, ω₁, ω₂, φ, Ψ, α, β, aorN_def, diagPart_def, strictLowerNegPart_def,
          strictUpperNegPart_def, entrywiseAbs_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.add_apply, Matrix.sub_apply] <;> norm_num
    have hL_nn : ∀ (n : ℕ) (i j : Fin 2), 0 ≤ (L ^ n) i j := by
      intro n
      induction n with
      | zero =>
        intro i j; by_cases hij : i = j <;> simp [hij]
      | succ n ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih i k) ?_
        rw [hL_entries]; fin_cases k <;> fin_cases j <;> norm_num
    have hL_11 : ∀ n : ℕ, (5 / 4 : ℝ) ^ n ≤ (L ^ n) 1 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
        have h0 : 0 ≤ (L ^ n) 1 0 * L 0 1 := by
          refine mul_nonneg (hL_nn n 1 0) ?_
          rw [hL_entries]; norm_num
        have h1 : L 1 1 = 5 / 4 := by rw [hL_entries]; norm_num
        rw [h1]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) n]
    let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
    let LC : Matrix (Fin 2) (Fin 2) ℂ := L.map Complex.ofReal
    have hLC_pow : ∀ n : ℕ, LC ^ n = (L ^ n).map Complex.ofReal := by
      intro n
      induction n with
      | zero => ext i j; by_cases hij : i = j <;> simp [LC, hij]
      | succ n ih =>
        rw [pow_succ, pow_succ, ih]
        ext i j
        simp [LC, Matrix.mul_apply, Fin.sum_univ_two]
    have h54_le : 5 / 4 ≤ perronRoot L := by
      rw [perronRoot_eq_gelfandRadius]
      refine ge_of_tendsto (tendsto_gelfandRadius LC) ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hnorm_le : (5 / 4 : ℝ) ^ k ≤ ‖LC ^ k‖ := by
        let e1 : Fin 2 → ℂ := Pi.single 1 1
        have he1_norm : ‖e1‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro i; by_cases hi : i = 1 <;> simp [e1, hi]
        have hmul_e1 : ((LC ^ k) *ᵥ e1) 1 = (LC ^ k) 1 1 := by
          simp [e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        calc
          (5 / 4 : ℝ) ^ k ≤ (L ^ k) 1 1 := hL_11 k
          _ = ‖(LC ^ k) 1 1‖ := by simp [hLC_pow k, abs_of_nonneg (hL_nn k 1 1)]
          _ = ‖((LC ^ k) *ᵥ e1) 1‖ := by rw [hmul_e1]
          _ ≤ ‖(LC ^ k) *ᵥ e1‖ := norm_le_pi_norm _ 1
          _ ≤ ‖LC ^ k‖ * ‖e1‖ := Matrix.linfty_opNorm_mulVec _ _
          _ ≤ ‖LC ^ k‖ * 1 := mul_le_mul_of_nonneg_left he1_norm (norm_nonneg _)
          _ = ‖LC ^ k‖ := mul_one _
      calc
        (5 / 4 : ℝ) = ((5 / 4 : ℝ) ^ k) ^ (k : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by omega)).symm
        _ ≤ ‖LC ^ k‖ ^ (k : ℝ)⁻¹ :=
          Real.rpow_le_rpow (pow_nonneg (by norm_num) k) hnorm_le
            (inv_nonneg.mpr (Nat.cast_nonneg k))
    linarith

/-- **Discrepancy witness for unparenthesized `D_{\Omega_1}^{-1}` in Theorem 4.3
(`main.tex:446, 450` vs `main.tex:518`)**: on `Fin 1` with `A = !![2]`, `ω₁ = 1`, `ω₂ = ![2]`,
`Ψ = !![3 / 5]`, `α = 1`, `β = 1`, and `φ = 0`, the unparenthesized matrix
`D_{\Omega_1}^{-1} |B_{\Omega_1}| + |A| \Psi |A^{-1}| \Omega_2` has Perron root `6 / 5 > 1`,
whereas the parenthesized matrix
`D_{\Omega_1}^{-1} (|B_{\Omega_1}| + |A| \Psi |A^{-1}| \Omega_2)` from `main.tex:518` has Perron
root `3 / 5 < 1`. -/
theorem theorem4_3_unparenthesized_gain_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let ω₁ : Fin 1 → ℝ := 1
    let ω₂ : Fin 1 → ℝ := ![2]
    let Ψ : Matrix (Fin 1) (Fin 1) ℝ := !![3 / 5]
    let Dω₁ : Matrix (Fin 1) (Fin 1) ℝ := A.diagPart * diagonal ω₁
    let Bω₁ : Matrix (Fin 1) (Fin 1) ℝ :=
      A.strictLowerNegPart * diagonal ω₁ + A.strictUpperNegPart * diagonal ω₁
    let G : Matrix (Fin 1) (Fin 1) ℝ := A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂
    1 < perronRoot (Dω₁⁻¹ * Bω₁ + G) ∧ perronRoot (Dω₁⁻¹ * (Bω₁ + G)) < 1 := by
  intro A ω₁ ω₂ Ψ Dω₁ Bω₁ G
  have hAinv : A⁻¹ = !![(1 : ℝ) / 2] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply]
  have hDω₁_inv : Dω₁⁻¹ = !![(1 : ℝ) / 2] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [Dω₁, A, ω₁, diagPart_def, Matrix.mul_apply]
  have h1 : Dω₁⁻¹ * Bω₁ + G = !![(6 : ℝ) / 5] := by
    ext i j; fin_cases i; fin_cases j
    simp [hDω₁_inv, hAinv, Bω₁, G, A, ω₁, ω₂, Ψ, strictLowerNegPart_def,
      strictUpperNegPart_def, entrywiseAbs_apply, Matrix.mul_apply, Matrix.vecHead]
    norm_num
  have h2 : Dω₁⁻¹ * (Bω₁ + G) = !![(3 : ℝ) / 5] := by
    ext i j; fin_cases i; fin_cases j
    simp [hDω₁_inv, hAinv, Bω₁, G, A, ω₁, ω₂, Ψ, strictLowerNegPart_def,
      strictUpperNegPart_def, entrywiseAbs_apply, Matrix.mul_apply]
  rw [h1, h2]
  let _ : NormedRing (Matrix (Fin 1) (Fin 1) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin 1) (Fin 1) ℂ) := Matrix.linftyOpNormedAlgebra
  have hρ1 : perronRoot (!![(6 : ℝ) / 5] : Matrix (Fin 1) (Fin 1) ℝ) = 6 / 5 := by
    have heq : (!![(6 : ℝ) / 5] : Matrix (Fin 1) (Fin 1) ℝ) = ((6 : ℝ) / 5) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    have hmap : (((6 : ℝ) / 5) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal =
        ((6 : ℂ) / 5) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [heq, perronRoot_eq_gelfandRadius, hmap, gelfandRadius_smul, gelfandRadius_one]
    norm_num
  have hρ2 : perronRoot (!![(3 : ℝ) / 5] : Matrix (Fin 1) (Fin 1) ℝ) = 3 / 5 := by
    have heq : (!![(3 : ℝ) / 5] : Matrix (Fin 1) (Fin 1) ℝ) = ((3 : ℝ) / 5) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    have hmap : (((3 : ℝ) / 5) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map Complex.ofReal =
        ((3 : ℂ) / 5) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [heq, perronRoot_eq_gelfandRadius, hmap, gelfandRadius_smul, gelfandRadius_one]
    norm_num
  rw [hρ1, hρ2]
  constructor <;> norm_num

end Papers.arxiv_2306_03563
