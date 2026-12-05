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

public import Papers.arxiv_2306_12052.Invariants

/-!
# Diagonalization of Elliptic Elements in $U(1,1;\mathbb{H})$

This module formalizes Section 3 of Cailing Yao, Bingzhe Hou, and Xiaoqi Feng, *Some invariants of
$U(1,1;\mathbb{H})$ and diagonalization* (`arXiv:2306.12052v1`), under standard Lean axioms.

1. **$U(1,1;\mathbb{H})$-diagonalization of elliptic elements**:
   Proves across all three Cao–Parker–Wang elliptic branches ($b = c = 0$;
   $b = \overline{c} \neq 0$ with $d_0^2 < 1$; and $b \neq \overline{c}$, $c \neq 0$ with
   $\triangle(T) < 0$) that every elliptic matrix $T \in U(1,1;\mathbb{H})$ admits an explicit
   $X \in U(1,1;\mathbb{H})$ conjugating $T$ to a diagonal matrix in $U(1,1;\mathbb{H})$.
   In the compound elliptic off-diagonal branch ($\triangle(T) < 0$), both ordered cases
   $a_0 > d_0$ ($\mathrm{diag}(s, s')$) and $a_0 < d_0$ ($\mathrm{diag}(s', s)$) are established
   explicitly (`exists_u11h_conj_diagonal_case3`).
2. **Concrete compound elliptic diagonalization and right spectrum**:
   Verifies the explicit compound elliptic matrix
   $T = \begin{bmatrix} 2+\mathbf{i} & -\sqrt{2}+\sqrt{2}\mathbf{i} \\
   -\sqrt{2}+\sqrt{2}\mathbf{i} & -1-2\mathbf{i} \end{bmatrix} \in U(1,1;\mathbb{H})$ with
   $\triangle(T) = -1$, diagonalizer
   $X = \begin{bmatrix} \sqrt{2} & \mathbf{i} \\ -1 & -\sqrt{2}\mathbf{i} \end{bmatrix} \in
   U(1,1;\mathbb{H})$ satisfying $X T X^{-1} = \mathrm{diag}(1, -\mathbf{i})$, and right spectrum
   $\sigma_R(T) = \{s \in \mathbb{H} \mid (\mathrm{Re}(s) = 0 \lor \mathrm{Re}(s) = 1) \land
   \|s\| = 1\}$ (`example_3_2_u11h_diagonalization`).
3. **Non-$U(1,1;\mathbb{H})$-similarity of swapped diagonal representatives**:
   Proves that whenever $\mathrm{Re}(s) \neq \mathrm{Re}(s')$, the equation $x s = s' x$ forces
   $x = 0$ (`eq_zero_of_mul_eq_mul_of_re_ne`), so $\mathrm{diag}(s, s')$ and
   $\mathrm{diag}(s', s)$ are never $U(1,1;\mathbb{H})$-similar
   (`not_isU11HSimilar_diagonal_swap_of_re_ne`), even though they are always
   $\mathrm{Sp}_2(\mathbb{H})$-similar (and $\mathrm{GL}_2(\mathbb{H})$-similar) via the
   permutation matrix $\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ (`isSpSimilar_diagonal_swap`,
   `u11h_diagonal_swap_spSimilar_not_u11hSimilar`).

## Main declarations

* `Papers.arxiv_2306_12052.ellipticRePlus`, `Papers.arxiv_2306_12052.ellipticReMinus`,
  `Papers.arxiv_2306_12052.ellipticRepPlus`, `Papers.arxiv_2306_12052.ellipticRepMinus`:
  canonical complex-slice unit-quaternion representatives $s, s'$ of the two right-eigenvalue
  spheres when $\triangle(T) < 0$.
* `Papers.arxiv_2306_12052.exists_u11h_conj_diagonal_case1`,
  `Papers.arxiv_2306_12052.exists_u11h_conj_diagonal_case2`,
  `Papers.arxiv_2306_12052.exists_u11h_conj_diagonal_case3`:
  explicit $U(1,1;\mathbb{H})$ diagonalizations across the three elliptic branches.
* `Papers.arxiv_2306_12052.exists_u11h_conj_diagonal_of_isEllipticCPW`,
  `Papers.arxiv_2306_12052.exists_mem_u11h_conj_diagonal_of_isEllipticCPW`,
  `Papers.arxiv_2306_12052.isU11HSimilar_diagonal_of_isEllipticCPW`:
  every elliptic element of $U(1,1;\mathbb{H})$ is $U(1,1;\mathbb{H})$-similar to a diagonal
  matrix.
* `Papers.arxiv_2306_12052.example_3_2_u11h_diagonalization`:
  explicit compound elliptic diagonalization witness and right-spectrum evaluation.
* `Papers.arxiv_2306_12052.eq_zero_of_mul_eq_mul_of_re_ne`,
  `Papers.arxiv_2306_12052.not_isU11HSimilar_diagonal_swap_of_re_ne`,
  `Papers.arxiv_2306_12052.isSpSimilar_diagonal_swap`,
  `Papers.arxiv_2306_12052.u11h_diagonal_swap_spSimilar_not_u11hSimilar`:
  failure of $U(1,1;\mathbb{H})$-similarity under swapping diagonal entries with distinct real
  parts, contrasted with $\mathrm{Sp}_2(\mathbb{H})$-similarity.

## Source correspondence

* `main.tex`, Section 3 (lines 630–994):
  - Theorem 3.1 (`\label{M1}`, lines 633–947):
    `exists_u11h_conj_diagonal_case1`, `exists_u11h_conj_diagonal_case2`,
    `exists_u11h_conj_diagonal_case3`, `exists_u11h_conj_diagonal_of_isEllipticCPW`,
    `exists_mem_u11h_conj_diagonal_of_isEllipticCPW`, `isU11HSimilar_diagonal_of_isEllipticCPW`.
  - Example 3.2 (`\label{duijiaohua}`, lines 950–964):
    `example_3_2_u11h_diagonalization`.
  - Remark 3.3 (lines 966–993):
    `eq_zero_of_mul_eq_mul_of_re_ne`, `not_isU11HSimilar_diagonal_swap_of_re_ne`,
    `not_isU11HSimilar_ellipticRep_swap_of_deltaExt_neg`, `isSpSimilar_diagonal_swap`,
    `u11h_diagonal_swap_spSimilar_not_u11hSimilar`.

## Formalization Notes

None (see `Papers/arxiv_2306_12052/IndefiniteUnitary.lean` and
`README.md#formalization-notes` for errata elsewhere in the paper).
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2306_12052

/-! ### 1. Quaternion and $U(1,1;\mathbb{H})$ Diagonal Helpers -/

section DiagonalHelpers

private theorem quat_norm_sq_eq (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

private theorem quat_self_mul_star (q : ℍ[ℝ]) :
    q * star q = (((‖q‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]

private theorem quat_star_mul_self (q : ℍ[ℝ]) :
    star q * q = (((‖q‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]

private theorem quat_self_mul_star_smul (q : ℍ[ℝ]) :
    q * star q = (‖q‖ ^ 2) • (1 : ℍ[ℝ]) := by
  rw [quat_self_mul_star, ← Quaternion.coe_mul_eq_smul, mul_one]

private theorem quat_star_mul_self_smul (q : ℍ[ℝ]) :
    star q * q = (‖q‖ ^ 2) • (1 : ℍ[ℝ]) := by
  rw [quat_star_mul_self, ← Quaternion.coe_mul_eq_smul, mul_one]

private theorem mul_self_star_right (x q : ℍ[ℝ]) :
    x * q * star q = (‖q‖ ^ 2) • x := by
  rw [mul_assoc, quat_self_mul_star_smul, mul_smul_comm, mul_one]

private theorem mul_star_self_right (x q : ℍ[ℝ]) :
    x * star q * q = (‖q‖ ^ 2) • x := by
  rw [mul_assoc, quat_star_mul_self_smul, mul_smul_comm, mul_one]

private theorem mul_self_star_mul (x q y : ℍ[ℝ]) :
    x * q * (star q * y) = (‖q‖ ^ 2) • (x * y) := by
  rw [← mul_assoc (x * q), mul_self_star_right, smul_mul_assoc]

private theorem mul_star_self_mul (x q y : ℍ[ℝ]) :
    x * star q * (q * y) = (‖q‖ ^ 2) • (x * y) := by
  rw [← mul_assoc (x * star q), mul_star_self_right, smul_mul_assoc]

private theorem quat_star_smul (r : ℝ) (q : ℍ[ℝ]) :
    star (r • q) = r • star q := by
  ext <;> simp

private theorem quat_add_star_eq (q : ℍ[ℝ]) :
    q + star q = (2 * q.re) • (1 : ℍ[ℝ]) := by
  ext <;> simp [two_mul]

private theorem quat_mul_self_eq (q : ℍ[ℝ]) :
    q * q = (2 * q.re) • q - (‖q‖ ^ 2) • (1 : ℍ[ℝ]) := by
  rw [quat_norm_sq_eq]; ext <;> simp <;> ring

private theorem quat_inv_smul_norm_sq {q : ℍ[ℝ]} (hq : q ≠ 0) :
    (‖q‖ ^ 2) • q⁻¹ = star q :=
  mul_left_cancel₀ hq (by rw [mul_smul_comm, mul_inv_cancel₀ hq, quat_self_mul_star_smul])

private theorem quat_inv_eq (q : ℍ[ℝ]) :
    q⁻¹ = (‖q‖ ^ 2)⁻¹ • star q := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [← quat_inv_smul_norm_sq hq, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)), one_smul]

private theorem quat_re_mul_comm (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]; ring

private theorem quat_re_mul_cycle (p q r : ℍ[ℝ]) : (p * q * r).re = (r * p * q).re := by
  rw [quat_re_mul_comm (p * q) r, mul_assoc]

private theorem quat_im_norm_sq (q : ℍ[ℝ]) :
    ‖q.im‖ ^ 2 = ‖q‖ ^ 2 - q.re ^ 2 := by
  rw [quat_norm_sq_eq, quat_norm_sq_eq]; simp only [Quaternion.re_im]
  change 0 ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 =
    q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 - q.re ^ 2
  ring

private theorem quat_norm_sq_sub (p q : ℍ[ℝ]) :
    ‖p - q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * (p * star q).re := by
  simp only [quat_norm_sq_eq, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

private theorem quat_norm_sq_add (p q : ℍ[ℝ]) :
    ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 + 2 * (p * star q).re := by
  have h := quat_norm_sq_sub p (-q)
  rw [sub_neg_eq_add, norm_neg, star_neg, mul_neg, Quaternion.re_neg] at h
  linarith

private theorem quat_re_mul_im_abs_le (x y : ℍ[ℝ]) (hx : x.re = 0) (hy : y.re = 0) :
    |(x * y).re| ≤ ‖x‖ * ‖y‖ := by
  have hxy : (x * y).re = -(x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK) := by
    simp [hx, hy]; ring
  rw [hxy, abs_neg]
  have hcs : (x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK) ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [quat_norm_sq_eq, quat_norm_sq_eq, hx, hy]
    nlinarith [sq_nonneg (x.imI * y.imJ - x.imJ * y.imI),
      sq_nonneg (x.imI * y.imK - x.imK * y.imI),
      sq_nonneg (x.imJ * y.imK - x.imK * y.imJ)]
  have hsq : |x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK| ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    rw [sq_abs, mul_pow]; exact hcs
  nlinarith [abs_nonneg (x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK),
    mul_nonneg (norm_nonneg x) (norm_nonneg y)]

/-- For $X \in U(1,1;\mathbb{H})$, conjugating $T$ by $X$ via $X T (J X^* J) = D$ is equivalent to
the intertwining identity $X T = D X$. -/
theorem conj_jUnitaryQuatInv_eq_iff {X : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hX : IsJUnitaryQuat X)
    (T D : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    X * T * jUnitaryQuatInv X = D ↔ X * T = D * X := by
  constructor
  · intro h
    calc
      X * T = X * T * (jUnitaryQuatInv X * X) := by rw [jUnitaryQuatInv_mul hX, Matrix.mul_one]
      _ = (X * T * jUnitaryQuatInv X) * X := by simp only [Matrix.mul_assoc]
      _ = D * X := by rw [h]
  · intro h
    calc
      X * T * jUnitaryQuatInv X = (D * X) * jUnitaryQuatInv X := by rw [h]
      _ = D * (X * jUnitaryQuatInv X) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [mul_jUnitaryQuatInv hX, Matrix.mul_one]

/-- A $2 \times 2$ diagonal quaternionic matrix $\mathrm{diag}(d_0, d_1)$ belongs to
$U(1,1;\mathbb{H})$ if and only if both diagonal entries are unimodular ($\|d_0\| = 1$ and
$\|d_1\| = 1$). -/
@[grind =]
theorem isJUnitaryQuat_diagonal_iff (d₀ d₁ : ℍ[ℝ]) :
    IsJUnitaryQuat (Matrix.diagonal ![d₀, d₁]) ↔ ‖d₀‖ = 1 ∧ ‖d₁‖ = 1 := by
  rw [isJUnitaryQuat_iff_entry_conditions]
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
    norm_zero, zero_pow two_ne_zero, sub_zero, mul_zero, star_zero, zero_mul, and_true]
  constructor
  · rintro ⟨h1, _, h2⟩
    have hd0 : ‖d₀‖ = 1 := by nlinarith [norm_nonneg d₀]
    exact ⟨hd0, h1.symm.trans hd0⟩
  · rintro ⟨hd0, hd1⟩
    exact ⟨hd0.trans hd1.symm, trivial, by rw [hd0, one_pow]⟩

/-- The right eigenvalue set of a $2 \times 2$ diagonal quaternionic matrix
$\mathrm{diag}(d_0, d_1)$ is the union of the quaternion similarity spheres of $d_0$ and $d_1$. -/
theorem rightEigenvalues_diagonal_fin_two (d₀ d₁ : ℍ[ℝ]) :
    (Matrix.diagonal ![d₀, d₁]).rightEigenvalues =
      { s : ℍ[ℝ] | (s.re = d₀.re ∧ ‖s‖ = ‖d₀‖) ∨ (s.re = d₁.re ∧ ‖s‖ = ‖d₁‖) } := by
  have hsim_iff : ∀ p q : ℍ[ℝ],
      (∃ u : ℍ[ℝ], u ≠ 0 ∧ q = u⁻¹ * p * u) ↔ q.re = p.re ∧ ‖q‖ = ‖p‖ := by
    intro p q
    rw [← Quaternion.isQuatSimilar_iff, Quaternion.isQuatSimilar_iff_re_eq_and_normSq_eq,
      eq_comm (a := p.re), Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self,
      ← sq, ← sq, sq_eq_sq₀ (norm_nonneg p) (norm_nonneg q), eq_comm (a := ‖p‖)]
  ext s
  simp only [Matrix.mem_rightEigenvalues_iff, Matrix.isRightEigenpair_iff, Set.mem_ofPred_eq,
    ← hsim_iff]
  constructor
  · rintro ⟨v, hv0, hv⟩
    have hv0_eq : d₀ * v 0 = v 0 * s := by
      simpa [Matrix.mulVec_diagonal] using congrFun hv 0
    have hv1_eq : d₁ * v 1 = v 1 * s := by
      simpa [Matrix.mulVec_diagonal] using congrFun hv 1
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 ↦ hv0 <| funext fun i ↦ by
        fin_cases i
        · exact h0
        · exact h1
      refine Or.inr ⟨v 1, h1, ?_⟩
      calc
        s = (v 1)⁻¹ * (v 1 * s) := by rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]
        _ = (v 1)⁻¹ * d₁ * v 1 := by rw [← hv1_eq, mul_assoc]
    · refine Or.inl ⟨v 0, h0, ?_⟩
      calc
        s = (v 0)⁻¹ * (v 0 * s) := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
        _ = (v 0)⁻¹ * d₀ * v 0 := by rw [← hv0_eq, mul_assoc]
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · refine ⟨![u, 0], fun h ↦ hu (by simpa using congrFun h 0), funext fun i ↦ ?_⟩
      fin_cases i <;> simp [Matrix.mulVec_diagonal, ← mul_assoc, mul_inv_cancel₀ hu]
    · refine ⟨![0, u], fun h ↦ hu (by simpa using congrFun h 1), funext fun i ↦ ?_⟩
      fin_cases i <;> simp [Matrix.mulVec_diagonal, ← mul_assoc, mul_inv_cancel₀ hu]

end DiagonalHelpers

/-! ### 2. Case 1 and Case 2 of Elliptic Diagonalization -/

section EllipticCasesOneAndTwo

/-- Diagonalization in the diagonal elliptic branch ($b = c = 0$): $T \in U(1,1;\mathbb{H})$ is
already equal to $\mathrm{diag}(T_{00}, T_{11}) \in U(1,1;\mathbb{H})$, witnessed by $X = I_2$. -/
theorem exists_u11h_conj_diagonal_case1 {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hb : T 0 1 = 0) (hc : T 1 0 = 0) :
    IsJUnitaryQuat (Matrix.diagonal ![T 0 0, T 1 1]) ∧
      IsJUnitaryQuat (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) * T *
        jUnitaryQuatInv (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) =
          Matrix.diagonal ![T 0 0, T 1 1] ∧
      IsU11HSimilar T (Matrix.diagonal ![T 0 0, T 1 1]) := by
  have hTd : T = Matrix.diagonal ![T 0 0, T 1 1] :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hb, hc]
  have hconj : (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) * T *
      jUnitaryQuatInv (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = Matrix.diagonal ![T 0 0, T 1 1] := by
    rw [(conj_jUnitaryQuatInv_eq_iff isJUnitaryQuat_one T _).mpr]
    simp [← hTd]
  exact ⟨hTd ▸ hT, isJUnitaryQuat_one, hconj,
    (isU11HSimilar_iff_exists_conj _ _).mpr ⟨1, isJUnitaryQuat_one, hconj⟩⟩

private theorem case2_step1 {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hbc : T 0 1 = star (T 1 0)) (hc : T 1 0 ≠ 0) :
    ∃ X₁ : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      IsJUnitaryQuat X₁ ∧
      X₁ * T =
        Matrix.of ![![star (T 1 1), ((‖T 1 0‖ : ℝ) : ℍ[ℝ])],
                    ![((‖T 1 0‖ : ℝ) : ℍ[ℝ]), T 1 1]] * X₁ := by
  obtain ⟨_, _, _, _, h5⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  have hc_pos : 0 < ‖T 1 0‖ := norm_pos_iff.mpr hc
  have hc_ne : ‖T 1 0‖ ≠ 0 := ne_of_gt hc_pos
  have hstar_c : star (T 1 0) ≠ 0 := star_ne_zero.mpr hc
  let u₁ : ℍ[ℝ] := (‖T 1 0‖⁻¹ : ℝ) • T 1 0
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos), inv_mul_cancel₀ hc_ne]
  let X₁ : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![u₁, 1]
  have hca : T 1 0 * T 0 0 = star (T 1 1) * T 1 0 := by
    refine mul_right_cancel₀ hstar_c ?_
    calc
      (T 1 0 * T 0 0) * star (T 1 0) = T 1 0 * (T 0 0 * star (T 1 0)) := mul_assoc _ _ _
      _ = T 1 0 * (star (T 1 0) * star (T 1 1)) := by rw [h5, hbc]
      _ = (T 1 0 * star (T 1 0)) * star (T 1 1) := (mul_assoc _ _ _).symm
      _ = (‖T 1 0‖ ^ 2) • star (T 1 1) := by rw [quat_self_mul_star_smul, smul_mul_assoc, one_mul]
      _ = (star (T 1 1) * T 1 0) * star (T 1 0) := (mul_self_star_right _ _).symm
  refine ⟨X₁, (isJUnitaryQuat_diagonal_iff u₁ 1).mpr ⟨hu₁_norm, norm_one⟩,
    Matrix.ext fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · simp [X₁, u₁, Matrix.diagonal_mul, Matrix.mul_diagonal, hca]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, X₁, u₁, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, mul_one,
      hbc]
    rw [smul_mul_assoc, quat_self_mul_star, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
    congr 1; field_simp [hc_ne]
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, X₁, u₁, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, one_mul,
      Quaternion.coe_mul_eq_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  · simp [X₁, Matrix.diagonal_mul, Matrix.mul_diagonal]

private theorem case2_step2 {c d : ℍ[ℝ]} (hd_norm : ‖d‖ ^ 2 = 1 + ‖c‖ ^ 2)
    (hd0 : d.re ^ 2 < 1) :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      IsJUnitaryQuat Y ∧
      Y * Matrix.of ![![star d, ((‖c‖ : ℝ) : ℍ[ℝ])], ![((‖c‖ : ℝ) : ℍ[ℝ]), d]] =
        Matrix.of
          ![![⟨d.re, Real.sqrt (1 - d.re ^ 2 + ‖c‖ ^ 2), 0, 0⟩, ((‖c‖ : ℝ) : ℍ[ℝ])],
            ![((‖c‖ : ℝ) : ℍ[ℝ]), star ⟨d.re, Real.sqrt (1 - d.re ^ 2 + ‖c‖ ^ 2), 0, 0⟩]] * Y := by
  let w : ℍ[ℝ] := ⟨d.re, Real.sqrt (1 - d.re ^ 2 + ‖c‖ ^ 2), 0, 0⟩
  have hw_norm_sq : ‖w‖ ^ 2 = ‖star d‖ ^ 2 := by
    rw [quat_norm_sq_eq w, norm_star, hd_norm]; dsimp [w]
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg ‖c‖])]; ring
  obtain ⟨q, hq_ne, hq_conj⟩ := (exists_ne_zero_conj_eq_iff w (star d)).mpr
    ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hw_norm_sq, by simp [w]⟩
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
  let y₁ : ℍ[ℝ] := (‖q‖⁻¹ : ℝ) • q
  have hy₁_norm : ‖y₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq_pos),
      inv_mul_cancel₀ (ne_of_gt hq_pos)]
  have hqd : q * star d = w * q := by
    rw [hq_conj, mul_assoc, inv_mul_cancel₀ hq_ne, mul_one]
  have hy₁_dbar : y₁ * star d = w * y₁ := by
    simp only [y₁, smul_mul_assoc, mul_smul_comm, hqd]
  have hy₁_d : y₁ * d = star w * y₁ := by
    have hst : d * star y₁ = star y₁ * star w := by simpa using congrArg star hy₁_dbar
    calc
      y₁ * d = y₁ * (d * (star y₁ * y₁)) := by
        rw [quat_star_mul_self_smul, hy₁_norm, one_pow, one_smul, mul_one]
      _ = (y₁ * star y₁) * star w * y₁ := by rw [← mul_assoc d, hst]; simp only [mul_assoc]
      _ = star w * y₁ := by rw [quat_self_mul_star_smul, hy₁_norm, one_pow, one_smul, one_mul]
  let Y : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![y₁, y₁]
  refine ⟨Y, (isJUnitaryQuat_diagonal_iff y₁ y₁).mpr ⟨hy₁_norm, hy₁_norm⟩,
    Matrix.ext fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · simpa [Y, w, Matrix.diagonal_mul, Matrix.mul_diagonal] using hy₁_dbar
  · simp [Y, Matrix.diagonal_mul, Matrix.mul_diagonal, Quaternion.coe_commutes]
  · simp [Y, Matrix.diagonal_mul, Matrix.mul_diagonal, Quaternion.coe_commutes]
  · simpa [Y, w, Matrix.diagonal_mul, Matrix.mul_diagonal] using hy₁_d

private theorem case2_step3 (c : ℍ[ℝ]) {d₀ : ℝ} (hd0 : d₀ ^ 2 < 1) :
    ∃ Z : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      IsJUnitaryQuat Z ∧
      Z * Matrix.of
            ![![⟨d₀, Real.sqrt (1 - d₀ ^ 2 + ‖c‖ ^ 2), 0, 0⟩, ((‖c‖ : ℝ) : ℍ[ℝ])],
              ![((‖c‖ : ℝ) : ℍ[ℝ]), star ⟨d₀, Real.sqrt (1 - d₀ ^ 2 + ‖c‖ ^ 2), 0, 0⟩]] =
        Matrix.diagonal
          ![⟨d₀, Real.sqrt (1 - d₀ ^ 2), 0, 0⟩, star ⟨d₀, Real.sqrt (1 - d₀ ^ 2), 0, 0⟩] * Z := by
  let r₁ : ℝ := Real.sqrt (1 - d₀ ^ 2)
  let r₂ : ℝ := Real.sqrt (1 - d₀ ^ 2 + ‖c‖ ^ 2)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (by linarith)
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ‖c‖])
  have hc2 : ‖c‖ ^ 2 = r₂ ^ 2 - r₁ ^ 2 := by
    have h1 : r₁ ^ 2 = 1 - d₀ ^ 2 := Real.sq_sqrt (by linarith)
    have h2 : r₂ ^ 2 = 1 - d₀ ^ 2 + ‖c‖ ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg ‖c‖])
    linarith
  have hden_pos : 0 < 2 * r₁ * (r₁ + r₂) := by positivity
  let k : ℝ := (Real.sqrt (2 * r₁ * (r₁ + r₂)))⁻¹
  have hk_sq : k ^ 2 * (2 * r₁ * (r₁ + r₂)) = 1 := by
    dsimp [k]; rw [inv_pow, Real.sq_sqrt (le_of_lt hden_pos), inv_mul_cancel₀ (ne_of_gt hden_pos)]
  let z₀ : ℍ[ℝ] := ((k * (r₁ + r₂) : ℝ) : ℍ[ℝ])
  let z₁ : ℍ[ℝ] := ⟨0, k * ‖c‖, 0, 0⟩
  let Z : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![z₀, -z₁], ![z₁, z₀]]
  have hz₀_sq : ‖z₀‖ ^ 2 = k ^ 2 * (r₁ + r₂) ^ 2 := by rw [quat_norm_sq_eq]; simp [z₀]; ring
  have hz₁_sq : ‖z₁‖ ^ 2 = k ^ 2 * ‖c‖ ^ 2 := by rw [quat_norm_sq_eq]; simp [z₁]; ring
  have hZ : IsJUnitaryQuat Z := by
    refine (isJUnitaryQuat_iff_entry_conditions Z).mpr ⟨rfl, norm_neg z₁, ?_, ?_, ?_⟩
    · simp only [Z, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hz₀_sq, hz₁_sq]
      rw [hc2]
      calc
        k ^ 2 * (r₁ + r₂) ^ 2 - k ^ 2 * (r₂ ^ 2 - r₁ ^ 2) = k ^ 2 * (2 * r₁ * (r₁ + r₂)) := by
          ring
        _ = 1 := hk_sq
    · (ext <;> simp [Z, z₀, z₁]); ring
    · (ext <;> simp [Z, z₀, z₁]); ring
  refine ⟨Z, hZ, Matrix.ext fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Z, z₀, z₁, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ext <;> simp [r₁, r₂] <;> nlinarith [hc2]

/-- Diagonalization in the simple off-diagonal elliptic branch ($b = \overline{c} \neq 0$ and
$d_0^2 < 1$): $T \in U(1,1;\mathbb{H})$ is conjugated by an explicit $W \in U(1,1;\mathbb{H})$ to
$\mathrm{diag}(d_0 + \mathbf{i}\sqrt{1 - d_0^2},\; d_0 - \mathbf{i}\sqrt{1 - d_0^2})$. -/
theorem exists_u11h_conj_diagonal_case2 {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hbc : T 0 1 = star (T 1 0)) (hc : T 1 0 ≠ 0)
    (hd0 : (T 1 1).re ^ 2 < 1) :
    let d₀ : ℝ := (T 1 1).re
    let r : ℝ := Real.sqrt (1 - d₀ ^ 2)
    let u : ℍ[ℝ] := ⟨d₀, r, 0, 0⟩
    ∃ W : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      IsJUnitaryQuat W ∧
      W * T * jUnitaryQuatInv W = Matrix.diagonal ![u, star u] ∧
      IsU11HSimilar T (Matrix.diagonal ![u, star u]) := by
  obtain ⟨had, _, hac, _, _⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  have hd_norm : ‖T 1 1‖ ^ 2 = 1 + ‖T 1 0‖ ^ 2 := by rw [← had]; linarith
  obtain ⟨X₁, hX₁, hstep1⟩ := case2_step1 hT hbc hc
  obtain ⟨Y, hY, hstep2⟩ := case2_step2 hd_norm hd0
  obtain ⟨Z, hZ, hstep3⟩ := case2_step3 (T 1 0) hd0
  let W : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Z * Y * X₁
  have hW : IsJUnitaryQuat W := (hZ.mul hY).mul hX₁
  let u : ℍ[ℝ] := ⟨(T 1 1).re, Real.sqrt (1 - (T 1 1).re ^ 2), 0, 0⟩
  have hWT : W * T = Matrix.diagonal ![u, star u] * W := by
    calc
      Z * Y * X₁ * T = Z * Y * (X₁ * T) := by simp only [Matrix.mul_assoc]
      _ = Z * (Y * Matrix.of ![![star (T 1 1), ((‖T 1 0‖ : ℝ) : ℍ[ℝ])],
            ![((‖T 1 0‖ : ℝ) : ℍ[ℝ]), T 1 1]]) * X₁ := by
            rw [hstep1]; simp only [Matrix.mul_assoc]
      _ = (Z * Matrix.of
            ![![⟨(T 1 1).re, Real.sqrt (1 - (T 1 1).re ^ 2 + ‖T 1 0‖ ^ 2), 0, 0⟩,
                ((‖T 1 0‖ : ℝ) : ℍ[ℝ])],
              ![((‖T 1 0‖ : ℝ) : ℍ[ℝ]),
                star ⟨(T 1 1).re, Real.sqrt (1 - (T 1 1).re ^ 2 + ‖T 1 0‖ ^ 2), 0, 0⟩]]) *
            Y * X₁ := by
            rw [hstep2]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ![u, star u] * W := by
            rw [hstep3]; simp only [W, u, Matrix.mul_assoc]
  have hconj : W * T * jUnitaryQuatInv W = Matrix.diagonal ![u, star u] :=
    (conj_jUnitaryQuatInv_eq_iff hW T _).mpr hWT
  exact ⟨W, hW, hconj, (isU11HSimilar_iff_exists_conj _ _).mpr ⟨W, hW, hconj⟩⟩

end EllipticCasesOneAndTwo

/-! ### 3. Case 3 of Elliptic Diagonalization and Main Theorem -/

section EllipticCaseThreeAndMain

/-- Upper real-part root $s_0 = \frac{1}{2}(\mathrm{Re}(T_{00}) + \mathrm{Re}(T_{11}) +
\sqrt{-\triangle(T)})$ of the right-eigenvalue spheres when $\triangle(T) < 0$. -/
noncomputable def ellipticRePlus (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : ℝ :=
  ((T 0 0).re + (T 1 1).re + Real.sqrt (-deltaExt T)) / 2

/-- Definitional expansion of `ellipticRePlus`. -/
theorem ellipticRePlus_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    ellipticRePlus T = ((T 0 0).re + (T 1 1).re + Real.sqrt (-deltaExt T)) / 2 := rfl

/-- Lower real-part root $s'_0 = \frac{1}{2}(\mathrm{Re}(T_{00}) + \mathrm{Re}(T_{11}) -
\sqrt{-\triangle(T)})$ of the right-eigenvalue spheres when $\triangle(T) < 0$. -/
noncomputable def ellipticReMinus (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : ℝ :=
  ((T 0 0).re + (T 1 1).re - Real.sqrt (-deltaExt T)) / 2

/-- Definitional expansion of `ellipticReMinus`. -/
theorem ellipticReMinus_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    ellipticReMinus T = ((T 0 0).re + (T 1 1).re - Real.sqrt (-deltaExt T)) / 2 := rfl

/-- Canonical upper-half-plane unit quaternion representative
$s = s_0 + \mathbf{i}\sqrt{1 - s_0^2}$ associated to `ellipticRePlus T`. -/
noncomputable def ellipticRepPlus (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨ellipticRePlus T, Real.sqrt (1 - ellipticRePlus T ^ 2), 0, 0⟩

/-- Definitional expansion of `ellipticRepPlus`. -/
theorem ellipticRepPlus_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    ellipticRepPlus T = ⟨ellipticRePlus T, Real.sqrt (1 - ellipticRePlus T ^ 2), 0, 0⟩ := rfl

/-- Canonical upper-half-plane unit quaternion representative
$s' = s'_0 + \mathbf{i}\sqrt{1 - (s'_0)^2}$ associated to `ellipticReMinus T`. -/
noncomputable def ellipticRepMinus (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨ellipticReMinus T, Real.sqrt (1 - ellipticReMinus T ^ 2), 0, 0⟩

/-- Definitional expansion of `ellipticRepMinus`. -/
theorem ellipticRepMinus_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    ellipticRepMinus T = ⟨ellipticReMinus T, Real.sqrt (1 - ellipticReMinus T ^ 2), 0, 0⟩ := rfl

@[simp, grind =]
theorem re_ellipticRepPlus (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    (ellipticRepPlus T).re = ellipticRePlus T := rfl

@[simp, grind =]
theorem re_ellipticRepMinus (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    (ellipticRepMinus T).re = ellipticReMinus T := rfl

private theorem real_trace_quad_helper {α M d₀ u Δ : ℝ}
    (hα0 : 0 ≤ α) (h2α : 0 ≤ 2 - α) (hM : 0 ≤ M) (hΔ : Δ < 0)
    (hu : u ^ 2 ≤ α * (2 - α) * M)
    (hΔ_eq : Δ = 2 * (M + d₀ ^ 2 - 1) * α - (u - α * d₀) ^ 2) :
    0 < 2 - ((1 - α) * d₀ + u + d₀) ∧
      0 ≤ (2 - ((1 - α) * d₀ + u + d₀)) ^ 2 + Δ := by
  let Z : ℝ := 2 - ((1 - α) * d₀ + u + d₀)
  have hid1 : (2 - α) * (Z ^ 2 + Δ) =
      2 * (α * (2 - α) * M - u ^ 2) + 2 * (u - (2 - α) * (1 - d₀)) ^ 2 := by
    dsimp [Z]; rw [hΔ_eq]; ring
  have hid2 : α * (Z ^ 2 - 4 * Z + 2 * α) =
      (2 - α) * Δ + 2 * (u ^ 2 - α * (2 - α) * M) := by
    dsimp [Z]; rw [hΔ_eq]; ring
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα0 with rfl | hpos
    · have hu0 : u = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg u])
      rw [hΔ_eq, hu0] at hΔ; norm_num at hΔ
    · exact hpos
  have hZ_pos : 0 < Z := by
    by_contra hZ_le
    push Not at hZ_le
    have h1 : 2 * α ≤ Z ^ 2 - 4 * Z + 2 * α := by linarith [sq_nonneg Z]
    have hlhs : 0 < α * (Z ^ 2 - 4 * Z + 2 * α) :=
      mul_pos hα_pos (lt_of_lt_of_le (by linarith) h1)
    have hrhs : (2 - α) * Δ + 2 * (u ^ 2 - α * (2 - α) * M) ≤ 0 := by
      have : (2 - α) * Δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2α (le_of_lt hΔ)
      linarith
    linarith
  refine ⟨hZ_pos, ?_⟩
  change 0 ≤ Z ^ 2 + Δ
  rcases eq_or_lt_of_le h2α with h2α0 | h2α_pos
  · have hα2 : α = 2 := by linarith
    have hu0 : u = 0 := sq_eq_zero_iff.mp
      (by have : u ^ 2 ≤ 0 := by rw [← h2α0] at hu; linarith
          linarith [sq_nonneg u])
    dsimp [Z]; rw [hΔ_eq, hα2, hu0]
    have h4M : (2 - ((1 - 2) * d₀ + 0 + d₀)) ^ 2 +
        (2 * (M + d₀ ^ 2 - 1) * 2 - (0 - 2 * d₀) ^ 2) = 4 * M := by ring
    rw [h4M]; linarith
  · exact nonneg_of_mul_nonneg_right
      (by rw [hid1]; linarith [sq_nonneg (u - (2 - α) * (1 - d₀))]) h2α_pos

private theorem trace_lt_two_and_quad_nonneg_of_deltaExt_neg {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hΔ : deltaExt T < 0) :
    (T 0 0).re + (T 1 1).re < 2 ∧
      0 ≤ (2 - ((T 0 0).re + (T 1 1).re)) ^ 2 + deltaExt T := by
  obtain ⟨had, hbc_norm, hac, _, h5⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  by_cases hc : T 1 0 = 0
  · have hb : T 0 1 = 0 := by rw [hc, norm_zero] at hbc_norm; exact norm_eq_zero.mp hbc_norm
    have ha_norm : ‖T 0 0‖ ^ 2 = 1 := by
      rw [hc, norm_zero, zero_pow two_ne_zero, sub_zero] at hac; exact hac
    have hd_norm : ‖T 1 1‖ ^ 2 = 1 := by rw [← had, ha_norm]
    have ha1 : (T 0 0).re ≤ 1 := by
      rw [quat_norm_sq_eq] at ha_norm
      nlinarith [sq_nonneg (T 0 0).imI, sq_nonneg (T 0 0).imJ, sq_nonneg (T 0 0).imK]
    have hd1 : (T 1 1).re ≤ 1 := by
      rw [quat_norm_sq_eq] at hd_norm
      nlinarith [sq_nonneg (T 1 1).imI, sq_nonneg (T 1 1).imJ, sq_nonneg (T 1 1).imK]
    have hdel0 : deltaExt T = -((T 0 0).re - (T 1 1).re) ^ 2 := by simp [deltaExt_def, hb, hc]
    have hne : (T 0 0).re ≠ (T 1 1).re := fun heq ↦ by rw [heq] at hdel0; simp at hdel0; linarith
    refine ⟨by by_contra hge; exact hne (by linarith), ?_⟩
    have hfac : (2 - ((T 0 0).re + (T 1 1).re)) ^ 2 + deltaExt T =
        4 * (1 - (T 0 0).re) * (1 - (T 1 1).re) := by rw [hdel0]; ring
    rw [hfac]; exact mul_nonneg (by linarith) (by linarith)
  · let a := T 0 0; let b := T 0 1; let c := T 1 0; let d := T 1 1
    have hstar_c : star c ≠ 0 := star_ne_zero.mpr hc
    let t : ℍ[ℝ] := (star c)⁻¹ * b
    have ht_norm : ‖t‖ = 1 := by
      have hb_eq : ‖b‖ = ‖c‖ := hbc_norm
      rw [norm_mul, norm_inv, norm_star, hb_eq, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
    have ht_re_sq : t.re ^ 2 ≤ 1 := by
      have h := quat_norm_sq_eq t; rw [ht_norm, one_pow] at h
      nlinarith [sq_nonneg t.imI, sq_nonneg t.imJ, sq_nonneg t.imK]
    let α : ℝ := 1 - t.re
    have hα_nonneg : 0 ≤ α := by nlinarith
    have h2α_nonneg : 0 ≤ 2 - α := by dsimp [α]; nlinarith
    let M : ℝ := ‖(star d).im‖ ^ 2
    have hC_eq : ‖c‖ ^ 2 = M + d.re ^ 2 - 1 := by
      have hd_norm : ‖d‖ ^ 2 = 1 + ‖c‖ ^ 2 := by dsimp [d, c]; rw [← had]; linarith
      have him := quat_im_norm_sq (star d)
      rw [norm_star, Quaternion.re_star, hd_norm] at him; linarith
    let u : ℝ := (t.im * (star d).im).re
    have hu_sq : u ^ 2 ≤ α * (2 - α) * M := by
      have hcs := quat_re_mul_im_abs_le t.im (star d).im (by simp) (by simp)
      have h0 : 0 ≤ ‖t.im‖ * ‖(star d).im‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsq : u ^ 2 ≤ ‖t.im‖ ^ 2 * M := by
        rw [← sq_abs u, ← mul_pow]
        exact sq_le_sq' (by linarith [abs_nonneg u]) hcs
      have htim : ‖t.im‖ ^ 2 = α * (2 - α) := by
        rw [quat_im_norm_sq, ht_norm, one_pow]; dsimp [α]; ring
      rwa [htim] at hsq
    have ha₀_eq : a.re = (1 - α) * d.re + u := by
      have ha_id : a = b * star d * (star c)⁻¹ := by
        simpa [a, b, c, d, mul_assoc, hstar_c] using congrArg (fun q ↦ q * (star c)⁻¹) h5
      have ha_re : a.re = (t * star d).re := by
        change a.re = ((star c)⁻¹ * b * star d).re
        rw [ha_id]; exact quat_re_mul_cycle b (star d) (star c)⁻¹
      have hsplit : (t * star d).re = t.re * d.re + (t.im * (star d).im).re := by
        simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star, Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im,
          Quaternion.imK_im]
        ring
      rw [ha_re, hsplit]; dsimp [α, u]; ring
    have hΔ_eq : deltaExt T = 2 * (M + d.re ^ 2 - 1) * α - (u - α * d.re) ^ 2 := by
      have hfac : b - star c = star c * (t - 1) := by
        simp [t, mul_sub, ← mul_assoc, mul_inv_cancel₀ hstar_c]
      have ht_sub : ‖t - 1‖ ^ 2 = 2 * α := by
        rw [quat_norm_sq_sub, ht_norm, norm_one, star_one, mul_one]; dsimp [α]; ring
      rw [deltaExt_def]
      change ‖b - star c‖ ^ 2 - (a.re - d.re) ^ 2 = _
      rw [hfac, norm_mul, mul_pow, norm_star, ht_sub, hC_eq, ha₀_eq]; ring
    obtain ⟨h1, h2⟩ := real_trace_quad_helper hα_nonneg h2α_nonneg (sq_nonneg _) hΔ hu_sq hΔ_eq
    change a.re + d.re < 2 ∧ 0 ≤ (2 - (a.re + d.re)) ^ 2 + deltaExt T
    rw [ha₀_eq]; exact ⟨by linarith, h2⟩

/-- Whenever $T \in U(1,1;\mathbb{H})$ satisfies $\triangle(T) < 0$, both real-part roots satisfy
$-1 \le s'_0 < s_0 \le 1$. -/
theorem ellipticRe_bounds_of_deltaExt_neg {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hΔ : deltaExt T < 0) :
    -1 ≤ ellipticReMinus T ∧ ellipticReMinus T < ellipticRePlus T ∧ ellipticRePlus T ≤ 1 := by
  have hnegT : IsJUnitaryQuat (-T) := by
    have h : -T = (-1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) * T := by simp
    rw [h]; exact isJUnitaryQuat_neg_one.mul hT
  obtain ⟨hlt_pos, hquad_pos⟩ := trace_lt_two_and_quad_nonneg_of_deltaExt_neg hT hΔ
  obtain ⟨hlt_neg, hquad_neg⟩ :=
    trace_lt_two_and_quad_nonneg_of_deltaExt_neg hnegT (by rwa [deltaExt_neg])
  rw [deltaExt_neg] at hquad_neg
  simp only [Matrix.neg_apply, Quaternion.re_neg] at hlt_neg hquad_neg
  have hsqrt_pos : 0 < Real.sqrt (-deltaExt T) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_sq : Real.sqrt (-deltaExt T) ^ 2 = -deltaExt T := Real.sq_sqrt (by linarith)
  have h1 : Real.sqrt (-deltaExt T) ≤ 2 - ((T 0 0).re + (T 1 1).re) := by
    nlinarith [Real.sqrt_nonneg (-deltaExt T)]
  have h2 : Real.sqrt (-deltaExt T) ≤ 2 + ((T 0 0).re + (T 1 1).re) := by
    have heq : (2 - (-(T 0 0).re + -(T 1 1).re)) ^ 2 = (2 + ((T 0 0).re + (T 1 1).re)) ^ 2 := by
      ring
    nlinarith [Real.sqrt_nonneg (-deltaExt T)]
  rw [ellipticReMinus_def, ellipticRePlus_def]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- For $T \in U(1,1;\mathbb{H})$ with $\triangle(T) < 0$, the canonical representative
`ellipticRepPlus T` has unit norm. -/
theorem norm_ellipticRepPlus_eq_one {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hΔ : deltaExt T < 0) :
    ‖ellipticRepPlus T‖ = 1 := by
  obtain ⟨hm1, _, hp1⟩ := ellipticRe_bounds_of_deltaExt_neg hT hΔ
  have hsq_le : ellipticRePlus T ^ 2 ≤ 1 := by nlinarith
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [quat_norm_sq_eq, ellipticRepPlus_def]; dsimp
  rw [Real.sq_sqrt (by linarith)]; ring

/-- For $T \in U(1,1;\mathbb{H})$ with $\triangle(T) < 0$, the canonical representative
`ellipticRepMinus T` has unit norm. -/
theorem norm_ellipticRepMinus_eq_one {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hΔ : deltaExt T < 0) :
    ‖ellipticRepMinus T‖ = 1 := by
  obtain ⟨hm1, _, hp1⟩ := ellipticRe_bounds_of_deltaExt_neg hT hΔ
  have hsq_le : ellipticReMinus T ^ 2 ≤ 1 := by nlinarith
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [quat_norm_sq_eq, ellipticRepMinus_def]; dsimp
  rw [Real.sq_sqrt (by linarith)]; ring

/-- When $\triangle(T) < 0$, the canonical representatives `ellipticRepPlus T` and
`ellipticRepMinus T` have strictly distinct real parts. -/
theorem ellipticRepPlus_re_ne_ellipticRepMinus_re {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hΔ : deltaExt T < 0) :
    (ellipticRepPlus T).re ≠ (ellipticRepMinus T).re := by
  have hpos : 0 < Real.sqrt (-deltaExt T) := Real.sqrt_pos.mpr (by linarith)
  rw [re_ellipticRepPlus, re_ellipticRepMinus, ellipticRePlus_def, ellipticReMinus_def]
  linarith

private theorem quad_ellipticRe {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hΔ : deltaExt T < 0) :
    (4 * ellipticRePlus T ^ 2 - 4 * ((T 0 0).re + (T 1 1).re) * ellipticRePlus T +
        4 * (T 0 0).re * (T 1 1).re + ‖T 0 1 - star (T 1 0)‖ ^ 2 = 0) ∧
    (4 * ellipticReMinus T ^ 2 - 4 * ((T 0 0).re + (T 1 1).re) * ellipticReMinus T +
        4 * (T 0 0).re * (T 1 1).re + ‖T 0 1 - star (T 1 0)‖ ^ 2 = 0) := by
  have hδ : Real.sqrt (-deltaExt T) ^ 2 = -deltaExt T := Real.sq_sqrt (by linarith)
  have hd := deltaExt_def T
  rw [ellipticRePlus_def, ellipticReMinus_def]
  exact ⟨by nlinarith, by nlinarith⟩

private noncomputable def case3AuxP (b c d : ℍ[ℝ]) (σ : ℝ) : ℍ[ℝ] :=
  (2 * σ) • star c - b * star d - star c * d

private theorem star_case3AuxP {a b c d : ℍ[ℝ]} (h5 : a * star c = b * star d) (σ : ℝ) :
    star (case3AuxP b c d σ) = (2 * σ) • c - c * star a - star d * c := by
  rw [case3AuxP, ← h5, star_sub, star_sub, quat_star_smul, star_mul, star_mul, star_star]

private theorem norm_sq_case3AuxP {a b c d : ℍ[ℝ]} {σ : ℝ}
    (had : ‖a‖ = ‖d‖) (hbc_norm : ‖b‖ = ‖c‖) (hac : ‖a‖ ^ 2 - ‖c‖ ^ 2 = 1)
    (h5 : a * star c = b * star d)
    (hquad : 4 * σ ^ 2 - 4 * (a.re + d.re) * σ + 4 * a.re * d.re + ‖b - star c‖ ^ 2 = 0) :
    ‖case3AuxP b c d σ‖ ^ 2 = ‖b - star c‖ ^ 2 := by
  let p := case3AuxP b c d σ
  have hp_alt : p = (2 * σ) • star c - a * star c - star c * d := by
    dsimp [p, case3AuxP]; rw [h5]
  have hp_star : star p = (2 * σ) • c - c * star a - star d * c := star_case3AuxP h5 σ
  have hnorm_a : ‖a‖ ^ 2 = 1 + ‖c‖ ^ 2 := by linarith
  have hnorm_d : ‖d‖ ^ 2 = 1 + ‖c‖ ^ 2 := by rw [← had, hnorm_a]
  have hbc_sub : ‖b - star c‖ ^ 2 = 2 * ‖c‖ ^ 2 - 2 * (b * c).re := by
    rw [quat_norm_sq_sub, norm_star, star_star, hbc_norm]; ring
  rw [show ‖p‖ ^ 2 = (p * star p).re by rw [quat_self_mul_star, Quaternion.re_coe]]
  have h1 : (((2 * σ) • star c) * ((2 * σ) • c)).re = 4 * σ ^ 2 * ‖c‖ ^ 2 := by
    rw [smul_mul_smul_comm, quat_star_mul_self_smul, smul_smul, Quaternion.re_smul,
      Quaternion.re_one, smul_eq_mul]; ring
  have h2 : (a * star c * (c * star a)).re = ‖c‖ ^ 2 * ‖a‖ ^ 2 := by
    rw [mul_star_self_mul, quat_self_mul_star_smul, smul_smul, Quaternion.re_smul,
      Quaternion.re_one, smul_eq_mul]; ring
  have h3 : (star c * d * (star d * c)).re = ‖c‖ ^ 2 * ‖d‖ ^ 2 := by
    rw [mul_self_star_mul, quat_star_mul_self_smul, smul_smul, Quaternion.re_smul,
      Quaternion.re_one, smul_eq_mul]; ring
  have h4a : (((2 * σ) • star c) * (c * star a)).re = 2 * σ * ‖c‖ ^ 2 * a.re := by
    rw [smul_mul_assoc, ← mul_assoc (star c), quat_star_mul_self_smul, smul_mul_assoc, one_mul,
      smul_smul, Quaternion.re_smul, Quaternion.re_star, smul_eq_mul]
  have h4b : (a * star c * ((2 * σ) • c)).re = 2 * σ * ‖c‖ ^ 2 * a.re := by
    rw [mul_smul_comm, mul_star_self_right, smul_smul, Quaternion.re_smul, smul_eq_mul]
  have h5a : (((2 * σ) • star c) * (star d * c)).re = 2 * σ * ‖c‖ ^ 2 * d.re := by
    rw [smul_mul_assoc, Quaternion.re_smul, smul_eq_mul, quat_re_mul_comm (star c), mul_assoc,
      mul_self_star_right, Quaternion.re_smul, Quaternion.re_star, smul_eq_mul]; ring
  have h5b : (star c * d * ((2 * σ) • c)).re = 2 * σ * ‖c‖ ^ 2 * d.re := by
    rw [mul_smul_comm, Quaternion.re_smul, smul_eq_mul, quat_re_mul_cycle, quat_self_mul_star_smul,
      smul_mul_assoc, one_mul, Quaternion.re_smul, smul_eq_mul]; ring
  have h6l : (a * star c * (star d * c)).re =
      2 * a.re * d.re * ‖c‖ ^ 2 - ‖d‖ ^ 2 * (b * c).re := by
    have hd2 : star d * star d = (2 * d.re) • star d - (‖d‖ ^ 2) • (1 : ℍ[ℝ]) := by
      simpa using quat_mul_self_eq (star d)
    have heq : a * star c * (star d * c) = b * (star d * star d) * c := by
      rw [h5]; simp only [mul_assoc]
    have hbd : b * star d * c = (‖c‖ ^ 2) • a := by rw [← h5, mul_star_self_right]
    rw [heq, hd2]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hbd, smul_smul,
      Quaternion.re_sub, Quaternion.re_smul, smul_eq_mul]
    ring
  have h6r : (star c * d * (c * star a)).re = (a * star c * (star d * c)).re := by
    have hs : star (a * star c * (star d * c)) = star c * d * (c * star a) := by simp [mul_assoc]
    rw [← hs, Quaternion.re_star]
  rw [congrArg₂ (· * ·) hp_alt hp_star]
  simp only [sub_mul, mul_sub, Quaternion.re_sub]
  rw [h1, h2, h3, h4a, h4b, h5a, h5b, h6r, h6l]
  have hqc : (4 * σ ^ 2 - 4 * (a.re + d.re) * σ + 4 * a.re * d.re + ‖b - star c‖ ^ 2) *
      ‖c‖ ^ 2 = 0 := by rw [hquad, zero_mul]
  have hbc_c : ‖b - star c‖ ^ 2 * ‖c‖ ^ 2 = (2 * ‖c‖ ^ 2 - 2 * (b * c).re) * ‖c‖ ^ 2 := by
    rw [hbc_sub]
  have hd_bc : ‖d‖ ^ 2 * (b * c).re = (1 + ‖c‖ ^ 2) * (b * c).re := by rw [hnorm_d]
  have ha_c : ‖c‖ ^ 2 * ‖a‖ ^ 2 = ‖c‖ ^ 2 * (1 + ‖c‖ ^ 2) := by rw [hnorm_a]
  have hd_c : ‖c‖ ^ 2 * ‖d‖ ^ 2 = ‖c‖ ^ 2 * (1 + ‖c‖ ^ 2) := by rw [hnorm_d]
  linarith

private theorem re_neg_sub_mul_star_case3AuxP {a b c d : ℍ[ℝ]}
    (hbc_norm : ‖b‖ = ‖c‖) (h5 : a * star c = b * star d) (σ : ℝ) :
    (-(b - star c) * star (case3AuxP b c d σ)).re = σ * ‖b - star c‖ ^ 2 := by
  have hbc_sub : ‖b - star c‖ ^ 2 = 2 * ‖c‖ ^ 2 - 2 * (b * c).re := by
    rw [quat_norm_sq_sub, norm_star, star_star, hbc_norm]; ring
  have hca : c * star a = d * star b := by simpa [mul_assoc] using congrArg star h5
  have hr1 : (star c * c).re = ‖c‖ ^ 2 := by
    rw [quat_star_mul_self_smul, Quaternion.re_smul, Quaternion.re_one, smul_eq_mul, mul_one]
  have hr3 : (star c * (c * star a)).re = ‖c‖ ^ 2 * a.re := by
    rw [← mul_assoc, quat_star_mul_self_smul, smul_mul_assoc, one_mul, Quaternion.re_smul,
      Quaternion.re_star, smul_eq_mul]
  have hr4 : (star c * (star d * c)).re = ‖c‖ ^ 2 * d.re := by
    rw [← mul_assoc, quat_re_mul_cycle, quat_self_mul_star_smul, smul_mul_assoc, one_mul,
      Quaternion.re_smul, Quaternion.re_star, smul_eq_mul]
  have hr5 : (b * (c * star a)).re = ‖c‖ ^ 2 * d.re := by
    rw [hca, ← mul_assoc, quat_re_mul_cycle, quat_star_mul_self_smul, smul_mul_assoc, one_mul,
      Quaternion.re_smul, smul_eq_mul, hbc_norm]
  have hr6 : (b * (star d * c)).re = ‖c‖ ^ 2 * a.re := by
    rw [← mul_assoc, ← h5, mul_star_self_right, Quaternion.re_smul, smul_eq_mul]
  rw [star_case3AuxP h5 σ, neg_sub]
  simp only [sub_mul, mul_sub, mul_smul_comm, Quaternion.re_sub, Quaternion.re_smul, smul_eq_mul,
    hr1, hr3, hr4, hr5, hr6, hbc_sub]
  ring

private theorem case3_row_equations {a b c d : ℍ[ℝ]} {σ : ℝ}
    (had : ‖a‖ = ‖d‖) (hbc_norm : ‖b‖ = ‖c‖) (hac : ‖a‖ ^ 2 - ‖c‖ ^ 2 = 1)
    (h5 : a * star c = b * star d) (hbc : b ≠ star c) (hc : c ≠ 0) (hσ_sq : σ ^ 2 ≤ 1)
    (hquad : 4 * σ ^ 2 - 4 * (a.re + d.re) * σ + 4 * a.re * d.re + ‖b - star c‖ ^ 2 = 0) :
    ∃ x : ℍ[ℝ], x ≠ 0 ∧
      ∀ t : ℝ,
        (t • x) * a + (-((t • x) * (((b - star c) * (case3AuxP b c d σ)⁻¹ + a) * c⁻¹))) * c =
          (⟨σ, Real.sqrt (1 - σ ^ 2), 0, 0⟩ : ℍ[ℝ]) * (t • x) ∧
        (t • x) * b + (-((t • x) * (((b - star c) * (case3AuxP b c d σ)⁻¹ + a) * c⁻¹))) * d =
          (⟨σ, Real.sqrt (1 - σ ^ 2), 0, 0⟩ : ℍ[ℝ]) *
            (-((t • x) * (((b - star c) * (case3AuxP b c d σ)⁻¹ + a) * c⁻¹))) := by
  let q : ℍ[ℝ] := ⟨σ, Real.sqrt (1 - σ ^ 2), 0, 0⟩
  let p : ℍ[ℝ] := case3AuxP b c d σ
  have hp_norm_sq : ‖p‖ ^ 2 = ‖b - star c‖ ^ 2 := norm_sq_case3AuxP had hbc_norm hac h5 hquad
  have hbc_pos : 0 < ‖b - star c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hbc)
  have hp_norm : ‖p‖ = ‖b - star c‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hp_norm_sq
  have hp_ne : p ≠ 0 := norm_ne_zero_iff.mp (hp_norm.symm ▸ ne_of_gt hbc_pos)
  have hq_norm_sq : ‖q‖ ^ 2 = 1 := by
    rw [quat_norm_sq_eq]; dsimp [q]; rw [Real.sq_sqrt (by linarith)]; ring
  have hq_norm : ‖q‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hq_norm_sq, one_pow])
  let ω : ℍ[ℝ] := -(b - star c) * p⁻¹
  have hω_norm : ‖q‖ = ‖ω‖ := by
    rw [hq_norm, show ‖ω‖ = ‖b - star c‖ * ‖p‖⁻¹ by simp [ω], hp_norm,
      mul_inv_cancel₀ (ne_of_gt hbc_pos)]
  have hω_re : q.re = ω.re := by
    have hns : ‖b - star c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hbc_pos)
    change σ = (-(b - star c) * p⁻¹).re
    rw [quat_inv_eq p, mul_smul_comm, Quaternion.re_smul, smul_eq_mul, hp_norm_sq,
      re_neg_sub_mul_star_case3AuxP hbc_norm h5 σ]
    field_simp [hns]
  obtain ⟨x, hx_ne, hx_conj⟩ := (exists_ne_zero_conj_eq_iff q ω).mpr ⟨hω_norm, hω_re⟩
  have hqx : q * x = -(x * (b - star c) * p⁻¹) := by
    rw [hx_conj, mul_assoc, inv_mul_cancel₀ hx_ne, mul_one]; simp [ω, mul_assoc]
  let α : ℍ[ℝ] := ((b - star c) * p⁻¹ + a) * c⁻¹
  refine ⟨x, hx_ne, fun t ↦ ?_⟩
  let xt : ℍ[ℝ] := t • x
  let yt : ℍ[ℝ] := -(xt * α)
  change xt * a + yt * c = q * xt ∧ xt * b + yt * d = q * yt
  have hqxt : q * xt = -(xt * (b - star c) * p⁻¹) := by
    change q * (t • x) = -((t • x) * (b - star c) * p⁻¹)
    rw [mul_smul_comm, hqx, smul_neg, smul_mul_assoc, smul_mul_assoc]
  have hqxt_p : q * xt * p + xt * (b - star c) = 0 := by
    rw [hqxt, neg_mul, mul_assoc _ p⁻¹ p, inv_mul_cancel₀ hp_ne, mul_one, neg_add_cancel]
  have heq1 : xt * a + yt * c = q * xt := by
    have hyc : yt * c = -(xt * (b - star c) * p⁻¹) - xt * a := by
      dsimp [yt, α]
      rw [neg_mul, mul_assoc xt _ c, mul_assoc _ c⁻¹ c, inv_mul_cancel₀ hc, mul_one, mul_add,
        neg_add_rev, add_comm, ← sub_eq_add_neg, mul_assoc xt (b - star c) p⁻¹]
    rw [hyc, hqxt]; abel
  refine ⟨heq1, ?_⟩
  have hyt_alt : yt = (q * xt - xt * a) * c⁻¹ := by
    rw [← eq_sub_of_add_eq' heq1, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  have hyt_c2 : (‖c‖ ^ 2) • yt = (q * xt - xt * a) * star c := by
    rw [hyt_alt, ← mul_smul_comm, quat_inv_smul_norm_sq hc]
  have hdb : ‖d‖ ^ 2 - ‖c‖ ^ 2 = 1 := by rw [← had]; exact hac
  have hq2 : q * q = (2 * σ) • q - 1 := by
    have h := quat_mul_self_eq q; rwa [hq_norm_sq, one_smul] at h
  have hdiff_c2 : (‖c‖ ^ 2) • (q * yt - xt * b - yt * d) = 0 := by
    have hterm1 : (‖c‖ ^ 2) • (q * yt) =
        (2 * σ) • (q * xt * star c) - xt * star c - q * xt * b * star d := by
      calc
        (‖c‖ ^ 2) • (q * yt) = q * ((q * xt - xt * a) * star c) := by
          rw [← mul_smul_comm, hyt_c2]
        _ = (q * q) * xt * star c - q * xt * (a * star c) := by
          simp only [mul_sub, sub_mul, mul_assoc]
        _ = (2 * σ) • (q * xt * star c) - xt * star c - q * xt * b * star d := by
          rw [hq2, h5]; simp only [sub_mul, one_mul, smul_mul_assoc, mul_assoc]
    have hterm3 : (‖c‖ ^ 2) • (yt * d) = q * xt * star c * d - (‖d‖ ^ 2) • (xt * b) := by
      calc
        (‖c‖ ^ 2) • (yt * d) = (q * xt - xt * a) * star c * d := by
          rw [← smul_mul_assoc, hyt_c2]
        _ = q * xt * star c * d - xt * (a * star c) * d := by simp only [sub_mul, mul_assoc]
        _ = q * xt * star c * d - (‖d‖ ^ 2) • (xt * b) := by
          rw [h5, ← mul_assoc xt b, mul_star_self_right]
    have hb_cancel : (‖d‖ ^ 2) • (xt * b) - (‖c‖ ^ 2) • (xt * b) = xt * b := by
      rw [← sub_smul, hdb, one_smul]
    have hp_factor : (2 * σ) • (q * xt * star c) - q * xt * b * star d - q * xt * star c * d =
        q * xt * p := by
      dsimp [p, case3AuxP]
      rw [mul_sub, mul_sub, mul_smul_comm (2 * σ) (q * xt) (star c)]
      simp only [mul_assoc]
    calc
      (‖c‖ ^ 2) • (q * yt - xt * b - yt * d)
        = (‖c‖ ^ 2) • (q * yt) - (‖c‖ ^ 2) • (xt * b) - (‖c‖ ^ 2) • (yt * d) := by
            rw [smul_sub, smul_sub]
      _ = ((2 * σ) • (q * xt * star c) - q * xt * b * star d - q * xt * star c * d) +
          ((‖d‖ ^ 2) • (xt * b) - (‖c‖ ^ 2) • (xt * b) - xt * star c) := by
            rw [hterm1, hterm3]; abel
      _ = q * xt * p + xt * (b - star c) := by rw [hp_factor, hb_cancel, mul_sub]
      _ = 0 := hqxt_p
  have hc_sq_ne : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hdiff0 : q * yt - xt * b - yt * d = 0 :=
    (smul_eq_zero.mp hdiff_c2).resolve_left hc_sq_ne
  exact eq_sub_iff_add_eq'.mp (sub_eq_zero.mp hdiff0).symm

private theorem case3_norm_diff_formula {a b c d : ℍ[ℝ]} {σ : ℝ}
    (had : ‖a‖ = ‖d‖) (hbc_norm : ‖b‖ = ‖c‖) (hac : ‖a‖ ^ 2 - ‖c‖ ^ 2 = 1)
    (h4 : star a * b = star c * d) (h5 : a * star c = b * star d)
    (hquad : 4 * σ ^ 2 - 4 * (a.re + d.re) * σ + 4 * a.re * d.re + ‖b - star c‖ ^ 2 = 0) :
    ‖(b - star c) + a * case3AuxP b c d σ‖ ^ 2 - ‖c * case3AuxP b c d σ‖ ^ 2 =
      2 * ‖b‖ ^ 2 * (2 * (σ - a.re) * (d.re - a.re) - ‖b - star c‖ ^ 2) := by
  let p := case3AuxP b c d σ
  have hp_norm_sq : ‖p‖ ^ 2 = ‖b - star c‖ ^ 2 := norm_sq_case3AuxP had hbc_norm hac h5 hquad
  have hca : c * star a = d * star b := by simpa [mul_assoc] using congrArg star h5
  have hpa : star p * star a =
      (2 * (σ - a.re)) • (d * star b) + (‖d‖ ^ 2) • (c - star b) := by
    have ha2 : star a * star a = (2 * a.re) • star a - (‖a‖ ^ 2) • (1 : ℍ[ℝ]) := by
      simpa using quat_mul_self_eq (star a)
    calc
      star p * star a
        = ((2 * σ) • c - c * star a - star d * c) * star a := by rw [star_case3AuxP h5 σ]
      _ = (2 * σ) • (c * star a) - c * (star a * star a) - star d * (c * star a) := by
            simp only [sub_mul, smul_mul_assoc, mul_assoc]
      _ = (2 * σ) • (d * star b) - (2 * a.re) • (d * star b) + (‖d‖ ^ 2) • c -
            (‖d‖ ^ 2) • star b := by
            rw [hca, ha2, had, mul_sub, mul_smul_comm _ c, hca, mul_smul_comm _ c, mul_one,
              ← mul_assoc (star d) d, quat_star_mul_self_smul, smul_mul_assoc, one_mul]
            abel
      _ = (2 * (σ - a.re)) • (d * star b) + (‖d‖ ^ 2) • (c - star b) := by
            rw [← sub_smul, add_sub_assoc, ← smul_sub]
            congr 2; ring
  have hre_cross : ((b - star c) * star (a * p)).re =
      2 * ‖b‖ ^ 2 * (σ - a.re) * (d.re - a.re) - ‖d‖ ^ 2 * ‖b - star c‖ ^ 2 := by
    have hbb : ((b - star c) * (d * star b)).re = ‖b‖ ^ 2 * (d.re - a.re) := by
      have h1 : (b * (d * star b)).re = ‖b‖ ^ 2 * d.re := by
        rw [← mul_assoc, quat_re_mul_cycle, quat_star_mul_self_smul, smul_mul_assoc, one_mul,
          Quaternion.re_smul, smul_eq_mul]
      have h2 : (star c * (d * star b)).re = ‖b‖ ^ 2 * a.re := by
        rw [← mul_assoc, ← h4, mul_self_star_right, Quaternion.re_smul, Quaternion.re_star,
          smul_eq_mul]
      rw [sub_mul, Quaternion.re_sub, h1, h2]; ring
    have hcc : ((b - star c) * (c - star b)).re = -‖b - star c‖ ^ 2 := by
      have hst2 : c - star b = -star (b - star c) := by simp [sub_eq_add_neg, add_comm]
      rw [hst2, mul_neg, quat_self_mul_star, Quaternion.re_neg, Quaternion.re_coe]
    rw [star_mul, mul_assoc, hpa, mul_add, mul_smul_comm, mul_smul_comm, Quaternion.re_add,
      Quaternion.re_smul, Quaternion.re_smul, smul_eq_mul, smul_eq_mul, hbb, hcc]
    ring
  have hnorm_d_b : ‖d‖ ^ 2 = 1 + ‖b‖ ^ 2 := by rw [← had, hbc_norm]; linarith
  change ‖(b - star c) + a * p‖ ^ 2 - ‖c * p‖ ^ 2 = _
  rw [quat_norm_sq_add, norm_mul, mul_pow, norm_mul, mul_pow, hre_cross, hp_norm_sq]
  have h1 : (‖a‖ ^ 2 - ‖c‖ ^ 2) * ‖b - star c‖ ^ 2 = ‖b - star c‖ ^ 2 := by rw [hac, one_mul]
  have h2 : ‖d‖ ^ 2 * ‖b - star c‖ ^ 2 = (1 + ‖b‖ ^ 2) * ‖b - star c‖ ^ 2 := by rw [hnorm_d_b]
  linarith

private theorem factor_alpha_aux {a c q u : ℍ[ℝ]} {N : ℝ} (hN_ne : N ≠ 0) (hq : ‖q‖ ^ 2 = N) :
    (u * q⁻¹ + a) * c⁻¹ = (N⁻¹ * (‖c‖ ^ 2)⁻¹) • ((u * star q + N • a) * star c) := by
  rw [quat_inv_eq q, quat_inv_eq c, hq, mul_smul_comm N⁻¹ u (star q)]
  calc
    (N⁻¹ • (u * star q) + a) * ((‖c‖ ^ 2)⁻¹ • star c)
      = (N⁻¹ • (u * star q) + N⁻¹ • (N • a)) * ((‖c‖ ^ 2)⁻¹ • star c) := by
          rw [smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
    _ = (N⁻¹ * (‖c‖ ^ 2)⁻¹) • ((u * star q + N • a) * star c) := by
          rw [← smul_add, smul_mul_smul_comm]

private theorem case3_claim_c {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hbc : T 0 1 ≠ star (T 1 0)) (hc : T 1 0 ≠ 0)
    (hΔ : deltaExt T < 0) :
    (((T 0 1 - star (T 1 0)) * (case3AuxP (T 0 1) (T 1 0) (T 1 1) (ellipticRePlus T))⁻¹ +
        T 0 0) * (T 1 0)⁻¹) *
      star (((T 0 1 - star (T 1 0)) *
        (case3AuxP (T 0 1) (T 1 0) (T 1 1) (ellipticReMinus T))⁻¹ + T 0 0) * (T 1 0)⁻¹) = 1 := by
  obtain ⟨had, hbc_norm, hac, h4, h5⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  obtain ⟨hquad, hquad'⟩ := quad_ellipticRe hΔ
  let a := T 0 0; let b := T 0 1; let c := T 1 0; let d := T 1 1
  let s₀ := ellipticRePlus T; let s₀' := ellipticReMinus T
  let δ := Real.sqrt (-deltaExt T)
  have hδ_sq : δ ^ 2 = -deltaExt T := Real.sq_sqrt (by linarith)
  let p := case3AuxP b c d s₀; let p' := case3AuxP b c d s₀'
  let N : ℝ := ‖b - star c‖ ^ 2
  have hN_ne : N ≠ 0 :=
    ne_of_gt (sq_pos_iff.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hbc)))
  have hc_norm_ne : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hp_sq : ‖p‖ ^ 2 = N := norm_sq_case3AuxP had hbc_norm hac h5 hquad
  have hp'_sq : ‖p'‖ ^ 2 = N := norm_sq_case3AuxP had hbc_norm hac h5 hquad'
  let A₁ : ℍ[ℝ] := (b - star c) * star p + N • a
  let A₂ : ℍ[ℝ] := (b - star c) * star p' + N • a
  have hA₁_fac : A₁ = ((b - star c) + a * p) * star p := by
    dsimp [A₁]; rw [add_mul, mul_self_star_right, hp_sq]
  have hs₀_sub : 2 * (s₀ - a.re) = (d.re - a.re) + δ := by
    dsimp [s₀, δ, a, d]; rw [ellipticRePlus_def]; ring
  have hA₁_norm : A₁ * star A₁ =
      (N ^ 2 * ‖c‖ ^ 2 + 2 * N * ‖b‖ ^ 2 * δ * (d.re - a.re + δ)) • (1 : ℍ[ℝ]) := by
    have hnd := case3_norm_diff_formula had hbc_norm hac h4 h5 hquad
    have hdel_eq : ‖b - star c‖ ^ 2 = (d.re - a.re) ^ 2 - δ ^ 2 := by
      have hd := deltaExt_def T; dsimp [a, b, c, d, δ]; linarith [hδ_sq, hd]
    have hnorm_A₁ : ‖A₁‖ ^ 2 = N ^ 2 * ‖c‖ ^ 2 + 2 * N * ‖b‖ ^ 2 * δ * (d.re - a.re + δ) := by
      rw [hA₁_fac, norm_mul, mul_pow, norm_star, hp_sq]
      rw [norm_mul, mul_pow, hp_sq] at hnd
      have hinner : 2 * (s₀ - a.re) * (d.re - a.re) - ‖b - star c‖ ^ 2 =
          δ * (d.re - a.re + δ) := by rw [hs₀_sub, hdel_eq]; ring
      rw [hinner] at hnd
      have h1 : ‖(b - star c) + a * p‖ ^ 2 = N * ‖c‖ ^ 2 + 2 * ‖b‖ ^ 2 * δ * (d.re - a.re + δ) :=
        by linarith
      rw [h1]; ring
    rw [quat_self_mul_star_smul, hnorm_A₁]
  have hA₂_sub : star A₂ = star A₁ - (2 * δ) • (star c * (star b - c)) := by
    have hs_diff : 2 * s₀ - 2 * s₀' = 2 * δ := by
      dsimp [s₀, s₀', δ]; rw [ellipticRePlus_def, ellipticReMinus_def]; ring
    have hp_diff : star p' = star p - (2 * δ) • c := by
      rw [star_case3AuxP h5 s₀, star_case3AuxP h5 s₀', ← hs_diff, sub_smul]; abel
    have hA₂_eq : A₂ = A₁ - (2 * δ) • ((b - star c) * c) := by
      dsimp [A₂, A₁]; rw [hp_diff, mul_sub, mul_smul_comm]; abel
    rw [hA₂_eq, star_sub, quat_star_smul, star_mul, star_sub, star_star]
  have hmid : A₁ * (star c * (star b - c)) =
      (N * ‖b‖ ^ 2 * (d.re - a.re + δ)) • (1 : ℍ[ℝ]) := by
    have hbc_prod : (b - star c) * (star b - c) = N • (1 : ℍ[ℝ]) := by
      have hst : star (b - star c) = star b - c := by simp
      rw [← hst, quat_self_mul_star_smul]
    have hN_fac : N • a = (b - star c) * (star b - c) * a := by
      rw [hbc_prod, smul_mul_assoc, one_mul]
    have hinner : star p * star c + (star b - c) * (a * star c) =
        (2 * (s₀ - a.re) * ‖c‖ ^ 2) • (1 : ℍ[ℝ]) := by
      have hp1 : star p * star c =
          (2 * s₀ * ‖c‖ ^ 2) • (1 : ℍ[ℝ]) - c * star a * star c - (‖c‖ ^ 2) • star d := by
        rw [star_case3AuxP h5 s₀, sub_mul, sub_mul, smul_mul_assoc, quat_self_mul_star_smul,
          smul_smul, mul_self_star_right]
      have hp2 : (star b - c) * (a * star c) = (‖c‖ ^ 2) • star d - c * a * star c := by
        rw [sub_mul, h5, ← mul_assoc (star b) b, quat_star_mul_self_smul, smul_mul_assoc,
          one_mul, hbc_norm, ← h5, ← mul_assoc c a (star c)]
      have ha_sum : c * star a * star c + c * a * star c =
          (2 * a.re * ‖c‖ ^ 2) • (1 : ℍ[ℝ]) := by
        calc
          c * star a * star c + c * a * star c
            = c * (a + star a) * star c := by simp only [mul_add, add_mul]; abel
          _ = (2 * a.re * ‖c‖ ^ 2) • (1 : ℍ[ℝ]) := by
                rw [quat_add_star_eq, mul_smul_comm, mul_one, smul_mul_assoc,
                  quat_self_mul_star_smul, smul_smul]
      calc
        star p * star c + (star b - c) * (a * star c)
          = (2 * s₀ * ‖c‖ ^ 2) • (1 : ℍ[ℝ]) - (c * star a * star c + c * a * star c) := by
              rw [hp1, hp2]; abel
        _ = (2 * (s₀ - a.re) * ‖c‖ ^ 2) • (1 : ℍ[ℝ]) := by
              rw [ha_sum, ← sub_smul]; congr 1; ring
    calc
      A₁ * (star c * (star b - c))
        = (b - star c) * (star p * star c) * (star b - c) +
            (b - star c) * ((star b - c) * (a * star c)) * (star b - c) := by
            dsimp [A₁]; rw [hN_fac]; simp only [add_mul, mul_assoc]
      _ = (b - star c) * (star p * star c + (star b - c) * (a * star c)) * (star b - c) := by
            rw [← add_mul, ← mul_add]
      _ = (2 * (s₀ - a.re) * ‖c‖ ^ 2 * N) • (1 : ℍ[ℝ]) := by
            rw [hinner, mul_smul_comm, mul_one, smul_mul_assoc, hbc_prod, smul_smul]
      _ = (N * ‖b‖ ^ 2 * (d.re - a.re + δ)) • (1 : ℍ[ℝ]) := by
            rw [hs₀_sub, hbc_norm]; congr 1; ring
  have hA₁A₂ : A₁ * star A₂ = (N ^ 2 * ‖c‖ ^ 2) • (1 : ℍ[ℝ]) := by
    rw [hA₂_sub, mul_sub, mul_smul_comm, hmid, hA₁_norm, smul_smul, ← sub_smul]
    congr 1; ring
  have h_goal : ((b - star c) * p⁻¹ + a) * c⁻¹ * star (((b - star c) * (p')⁻¹ + a) * c⁻¹) =
      (1 : ℝ) • (1 : ℍ[ℝ]) := by
    rw [factor_alpha_aux hN_ne hp_sq, factor_alpha_aux hN_ne hp'_sq, quat_star_smul, star_mul,
      star_star, smul_mul_smul_comm, mul_star_self_mul, hA₁A₂, smul_smul, smul_smul]
    have h1 : N⁻¹ * (‖c‖ ^ 2)⁻¹ * (N⁻¹ * (‖c‖ ^ 2)⁻¹) * (‖c‖ ^ 2 * (N ^ 2 * ‖c‖ ^ 2)) = 1 := by
      field_simp [hN_ne, hc_norm_ne]
    rw [mul_assoc (N⁻¹ * (‖c‖ ^ 2)⁻¹ * (N⁻¹ * (‖c‖ ^ 2)⁻¹)), h1, one_smul]
  simpa using h_goal

private theorem norm_scale_sq {x : ℍ[ℝ]} {r : ℝ} (hx : x ≠ 0) (hr : 0 < r) :
    ‖(‖x‖ * Real.sqrt r)⁻¹ • x‖ ^ 2 = r⁻¹ := by
  have hx_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hpos : 0 < ‖x‖ * Real.sqrt r := mul_pos (norm_pos_iff.mpr hx) (Real.sqrt_pos.mpr hr)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), mul_pow, inv_pow, mul_pow,
    Real.sq_sqrt (le_of_lt hr), mul_inv]
  have hrw : (‖x‖ ^ 2)⁻¹ * r⁻¹ * ‖x‖ ^ 2 = r⁻¹ * ((‖x‖ ^ 2)⁻¹ * ‖x‖ ^ 2) := by ring
  rw [hrw, inv_mul_cancel₀ hx_ne, mul_one]

private theorem of_mul_eq_diagonal_mul_of {x₁ x₂ x₃ x₄ s s' : ℍ[ℝ]}
    {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (h00 : x₁ * T 0 0 + x₂ * T 1 0 = s * x₁)
    (h01 : x₁ * T 0 1 + x₂ * T 1 1 = s * x₂)
    (h10 : x₃ * T 0 0 + x₄ * T 1 0 = s' * x₃)
    (h11 : x₃ * T 0 1 + x₄ * T 1 1 = s' * x₄) :
    Matrix.of ![![x₁, x₂], ![x₃, x₄]] * T =
      Matrix.diagonal ![s, s'] * Matrix.of ![![x₁, x₂], ![x₃, x₄]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h10
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h11

private theorem case3_gt_conj_of_rows {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    {α β x₁_raw x₃_raw q q' : ℍ[ℝ]} (hclaimC : α * star β = 1) (hα_lt : ‖α‖ ^ 2 < 1)
    (hrow1 : ∀ t : ℝ,
      (t • x₁_raw) * T 0 0 + (-((t • x₁_raw) * α)) * T 1 0 = q * (t • x₁_raw) ∧
      (t • x₁_raw) * T 0 1 + (-((t • x₁_raw) * α)) * T 1 1 = q * (-((t • x₁_raw) * α)))
    (hrow3 : ∀ t : ℝ,
      (t • x₃_raw) * T 0 0 + (-((t • x₃_raw) * β)) * T 1 0 = q' * (t • x₃_raw) ∧
      (t • x₃_raw) * T 0 1 + (-((t • x₃_raw) * β)) * T 1 1 = q' * (-((t • x₃_raw) * β)))
    (hx₁_ne : x₁_raw ≠ 0) (hx₃_ne : x₃_raw ≠ 0) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      IsJUnitaryQuat X ∧ X * T * jUnitaryQuatInv X = Matrix.diagonal ![q, q'] := by
  have hprod_sq : ‖α‖ ^ 2 * ‖β‖ ^ 2 = 1 := by
    have h := congrArg norm hclaimC
    rw [norm_mul, norm_star, norm_one] at h; rw [← mul_pow, h, one_pow]
  have hβ_gt : 1 < ‖β‖ ^ 2 := by
    have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_iff.mpr fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, zero_mul] at hprod_sq; norm_num at hprod_sq
    nlinarith
  let t₁ : ℝ := (‖x₁_raw‖ * Real.sqrt (1 - ‖α‖ ^ 2))⁻¹
  let t₃ : ℝ := (‖x₃_raw‖ * Real.sqrt (‖β‖ ^ 2 - 1))⁻¹
  let x₁ : ℍ[ℝ] := t₁ • x₁_raw; let x₂ : ℍ[ℝ] := -(x₁ * α)
  let x₃ : ℍ[ℝ] := t₃ • x₃_raw; let x₄ : ℍ[ℝ] := -(x₃ * β)
  have hx₁_sq : ‖x₁‖ ^ 2 = (1 - ‖α‖ ^ 2)⁻¹ := norm_scale_sq hx₁_ne (by linarith)
  have hx₃_sq : ‖x₃‖ ^ 2 = (‖β‖ ^ 2 - 1)⁻¹ := norm_scale_sq hx₃_ne (by linarith)
  have hx₂_sq : ‖x₂‖ ^ 2 = ‖x₁‖ ^ 2 * ‖α‖ ^ 2 := by dsimp [x₂]; rw [norm_neg, norm_mul, mul_pow]
  have hx₄_sq : ‖x₄‖ ^ 2 = ‖x₃‖ ^ 2 * ‖β‖ ^ 2 := by dsimp [x₄]; rw [norm_neg, norm_mul, mul_pow]
  have hrow1_diff : ‖x₁‖ ^ 2 - ‖x₂‖ ^ 2 = 1 := by
    rw [hx₂_sq, hx₁_sq]; have hne : 1 - ‖α‖ ^ 2 ≠ 0 := by linarith
    field_simp [hne]
  have hrow2_diff : ‖x₄‖ ^ 2 - ‖x₃‖ ^ 2 = 1 := by
    rw [hx₄_sq, hx₃_sq]; have hne : ‖β‖ ^ 2 - 1 ≠ 0 := by linarith
    field_simp [hne]
  have hx₁_eq_x₄_sq : ‖x₁‖ ^ 2 = ‖x₄‖ ^ 2 := by
    rw [hx₁_sq, hx₄_sq, hx₃_sq]
    have h1 : 1 - ‖α‖ ^ 2 ≠ 0 := by linarith
    have h2 : ‖β‖ ^ 2 - 1 ≠ 0 := by linarith
    field_simp [h1, h2]; linarith [hprod_sq]
  have hx₂_eq_x₃_sq : ‖x₂‖ ^ 2 = ‖x₃‖ ^ 2 := by linarith [hrow1_diff, hrow2_diff, hx₁_eq_x₄_sq]
  let X : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![x₁, x₂], ![x₃, x₄]]
  have hX : IsJUnitaryQuat X := by
    refine (isJUnitaryQuat_iff_entry_conditions X).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hx₁_eq_x₄_sq
    · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hx₂_eq_x₃_sq
    · dsimp [X]; linarith [hrow1_diff, hx₂_eq_x₃_sq]
    · change star x₁ * (-(x₁ * α)) = star x₃ * (-(x₃ * β))
      rw [mul_neg, mul_neg, ← mul_assoc (star x₁), ← mul_assoc (star x₃),
        quat_star_mul_self_smul, quat_star_mul_self_smul, smul_mul_assoc, smul_mul_assoc,
        one_mul, one_mul]
      have hαβ : (‖β‖ ^ 2) • α = β := by rw [← mul_star_self_right α β, hclaimC, one_mul]
      rw [hx₁_eq_x₄_sq, hx₄_sq, ← smul_smul (‖x₃‖ ^ 2), hαβ]
    · change x₁ * star x₃ = -(x₁ * α) * star (-(x₃ * β))
      rw [star_neg, neg_mul_neg, star_mul, mul_assoc x₁ α, ← mul_assoc α (star β), hclaimC,
        one_mul]
  obtain ⟨heq11, heq12⟩ := hrow1 t₁
  obtain ⟨heq21, heq22⟩ := hrow3 t₃
  exact ⟨X, hX, (conj_jUnitaryQuatInv_eq_iff hX T _).mpr
    (of_mul_eq_diagonal_mul_of heq11 heq12 heq21 heq22)⟩

private theorem case3_alpha_norm_lt {a b c d : ℍ[ℝ]} {s₀ δ : ℝ}
    (had : ‖a‖ = ‖d‖) (hbc_norm : ‖b‖ = ‖c‖) (hac : ‖a‖ ^ 2 - ‖c‖ ^ 2 = 1)
    (h4 : star a * b = star c * d) (h5 : a * star c = b * star d)
    (hbc : b ≠ star c) (hc : c ≠ 0) (hδ_pos : 0 < δ)
    (hdel_eq : ‖b - star c‖ ^ 2 = (d.re - a.re) ^ 2 - δ ^ 2)
    (had_gt : d.re < a.re) (hs₀_eq : s₀ = (a.re + d.re + δ) / 2)
    (hquad : 4 * s₀ ^ 2 - 4 * (a.re + d.re) * s₀ + 4 * a.re * d.re + ‖b - star c‖ ^ 2 = 0) :
    ‖((b - star c) * (case3AuxP b c d s₀)⁻¹ + a) * c⁻¹‖ ^ 2 < 1 := by
  let p := case3AuxP b c d s₀
  have hbc_pos : 0 < ‖b - star c‖ ^ 2 :=
    sq_pos_iff.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hbc))
  have hb_pos : 0 < ‖b‖ ^ 2 := by rw [hbc_norm]; exact sq_pos_iff.mpr (norm_ne_zero_iff.mpr hc)
  have hp_sq : ‖p‖ ^ 2 = ‖b - star c‖ ^ 2 := norm_sq_case3AuxP had hbc_norm hac h5 hquad
  have hp_ne : p ≠ 0 := norm_ne_zero_iff.mp
    (fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hp_sq; linarith)
  have hfac0 : ((b - star c) + a * p) * p⁻¹ = (b - star c) * p⁻¹ + a := by
    rw [add_mul, mul_assoc a p p⁻¹, mul_inv_cancel₀ hp_ne, mul_one]
  have hnd := case3_norm_diff_formula had hbc_norm hac h4 h5 hquad
  have hδ_lt : d.re - a.re + δ < 0 := by nlinarith [hbc_pos, hdel_eq]
  have hinner : 2 * (s₀ - a.re) * (d.re - a.re) - ‖b - star c‖ ^ 2 = δ * (d.re - a.re + δ) := by
    rw [hs₀_eq, hdel_eq]; ring
  have hlt : ‖(b - star c) + a * p‖ ^ 2 < ‖c * p‖ ^ 2 := by
    have hneg : 2 * ‖b‖ ^ 2 * (δ * (d.re - a.re + δ)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hδ_pos hδ_lt)
    rw [hinner] at hnd; linarith
  have hden_pos : 0 < ‖p‖ ^ 2 * ‖c‖ ^ 2 := mul_pos (by linarith) (by rwa [← hbc_norm])
  rw [← hfac0, norm_mul, norm_mul, norm_inv, norm_inv, mul_pow, mul_pow, inv_pow, inv_pow,
    mul_assoc, ← mul_inv]
  rw [norm_mul, mul_pow, mul_comm (‖c‖ ^ 2)] at hlt
  exact (mul_inv_lt_iff₀ hden_pos).mpr (by simpa using hlt)

private theorem exists_u11h_conj_diagonal_case3_gt {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hbc : T 0 1 ≠ star (T 1 0)) (hc : T 1 0 ≠ 0)
    (hΔ : deltaExt T < 0) (had_gt : (T 1 1).re < (T 0 0).re) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      IsJUnitaryQuat X ∧
      X * T * jUnitaryQuatInv X = Matrix.diagonal ![ellipticRepPlus T, ellipticRepMinus T] := by
  obtain ⟨had, hbc_norm, hac, h4, h5⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  obtain ⟨hm1, _, hp1⟩ := ellipticRe_bounds_of_deltaExt_neg hT hΔ
  obtain ⟨hquad, hquad'⟩ := quad_ellipticRe hΔ
  have hδ_pos : 0 < Real.sqrt (-deltaExt T) := Real.sqrt_pos.mpr (by linarith)
  have hδ_sq : Real.sqrt (-deltaExt T) ^ 2 = -deltaExt T := Real.sq_sqrt (by linarith)
  have hs₀_sq : ellipticRePlus T ^ 2 ≤ 1 := by nlinarith
  have hs₀'_sq : ellipticReMinus T ^ 2 ≤ 1 := by nlinarith
  obtain ⟨x₁_raw, hx₁_ne, hrow1⟩ :=
    case3_row_equations had hbc_norm hac h5 hbc hc hs₀_sq hquad
  obtain ⟨x₃_raw, hx₃_ne, hrow3⟩ :=
    case3_row_equations had hbc_norm hac h5 hbc hc hs₀'_sq hquad'
  have hclaimC := case3_claim_c hT hbc hc hΔ
  have hdel_eq : ‖T 0 1 - star (T 1 0)‖ ^ 2 =
      ((T 1 1).re - (T 0 0).re) ^ 2 - Real.sqrt (-deltaExt T) ^ 2 := by
    have hd := deltaExt_def T; linarith [hδ_sq, hd]
  have hα_lt := case3_alpha_norm_lt had hbc_norm hac h4 h5 hbc hc hδ_pos hdel_eq had_gt
    (ellipticRePlus_def T) hquad
  rw [ellipticRepPlus_def, ellipticRepMinus_def]
  exact case3_gt_conj_of_rows hclaimC hα_lt hrow1 hrow3 hx₁_ne hx₃_ne

private theorem exists_u11h_conj_diagonal_case3_lt {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hbc : T 0 1 ≠ star (T 1 0)) (hc : T 1 0 ≠ 0)
    (hΔ : deltaExt T < 0) (had_lt : (T 0 0).re < (T 1 1).re) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      IsJUnitaryQuat X ∧
      X * T * jUnitaryQuatInv X = Matrix.diagonal ![ellipticRepMinus T, ellipticRepPlus T] := by
  have hnegT : IsJUnitaryQuat (-T) := by
    have h : -T = (-1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) * T := by simp
    rw [h]; exact isJUnitaryQuat_neg_one.mul hT
  have hbc_neg : (-T) 0 1 ≠ star ((-T) 1 0) := fun h ↦
    hbc (neg_inj.mp (by simpa using h))
  obtain ⟨X₀, hX₀, hconj₀⟩ := exists_u11h_conj_diagonal_case3_gt hnegT hbc_neg
    (by simpa using hc) (by rwa [deltaExt_neg]) (by simp; linarith)
  have hrep_plus : ellipticRepPlus (-T) = -star (ellipticRepMinus T) := by
    have hre_eq : ellipticRePlus (-T) = -ellipticReMinus T := by
      rw [ellipticRePlus_def, ellipticReMinus_def, deltaExt_neg]
      simp only [Matrix.neg_apply, Quaternion.re_neg]; ring
    ext <;> simp [ellipticRepPlus_def, ellipticRepMinus_def, hre_eq]
  have hrep_minus : ellipticRepMinus (-T) = -star (ellipticRepPlus T) := by
    have hre_eq : ellipticReMinus (-T) = -ellipticRePlus T := by
      rw [ellipticReMinus_def, ellipticRePlus_def, deltaExt_neg]
      simp only [Matrix.neg_apply, Quaternion.re_neg]; ring
    ext <;> simp [ellipticRepMinus_def, ellipticRepPlus_def, hre_eq]
  have hX₀T : X₀ * T = Matrix.diagonal ![star (ellipticRepMinus T), star (ellipticRepPlus T)] *
      X₀ := by
    have h1 := (conj_jUnitaryQuatInv_eq_iff hX₀ (-T) _).mp hconj₀
    rw [hrep_plus, hrep_minus, Matrix.mul_neg] at h1
    have hneg_diag : -Matrix.diagonal ![-star (ellipticRepMinus T), -star (ellipticRepPlus T)] =
        Matrix.diagonal ![star (ellipticRepMinus T), star (ellipticRepPlus T)] :=
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
    have h2 := congrArg Neg.neg h1
    rwa [neg_neg, ← Matrix.neg_mul, hneg_diag] at h2
  let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have hqj_norm : ‖qj‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [quat_norm_sq_eq]; simp [qj])
  let Jj : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.diagonal ![qj, qj]
  have hJj : IsJUnitaryQuat Jj := (isJUnitaryQuat_diagonal_iff qj qj).mpr ⟨hqj_norm, hqj_norm⟩
  have hJj_comm : Jj * Matrix.diagonal ![star (ellipticRepMinus T), star (ellipticRepPlus T)] =
      Matrix.diagonal ![ellipticRepMinus T, ellipticRepPlus T] * Jj := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Jj, Matrix.mul_diagonal, Matrix.cons_val_zero,
        ellipticRepMinus_def]
      ext <;> simp [qj]
    · simp [Jj]
    · simp [Jj]
    · simp only [Fin.mk_one, Fin.isValue, Jj, Matrix.mul_diagonal, Matrix.cons_val_one,
        ellipticRepPlus_def]
      ext <;> simp [qj]
  let X : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Jj * X₀
  have hX : IsJUnitaryQuat X := hJj.mul hX₀
  have hXT : X * T = Matrix.diagonal ![ellipticRepMinus T, ellipticRepPlus T] * X := by
    calc
      Jj * X₀ * T = Jj * (X₀ * T) := by simp only [Matrix.mul_assoc]
      _ = (Jj * Matrix.diagonal ![star (ellipticRepMinus T), star (ellipticRepPlus T)]) * X₀ := by
            rw [hX₀T]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal ![ellipticRepMinus T, ellipticRepPlus T] * X := by
            rw [hJj_comm]; simp only [X, Matrix.mul_assoc]
  exact ⟨X, hX, (conj_jUnitaryQuatInv_eq_iff hX T _).mpr hXT⟩

/-- Diagonalization in the compound off-diagonal elliptic branch ($b \neq \overline{c}$ and
$\triangle(T) < 0$): necessarily $\mathrm{Re}(T_{00}) \neq \mathrm{Re}(T_{11})$; if
$\mathrm{Re}(T_{00}) > \mathrm{Re}(T_{11})$ then $T$ is $U(1,1;\mathbb{H})$-similar to
$\mathrm{diag}(s, s')$, whereas if $\mathrm{Re}(T_{00}) < \mathrm{Re}(T_{11})$ then $T$ is
$U(1,1;\mathbb{H})$-similar to $\mathrm{diag}(s', s)$, where $s = \mathrm{ellipticRepPlus}\,T$ and
$s' = \mathrm{ellipticRepMinus}\,T$. -/
theorem exists_u11h_conj_diagonal_case3 {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hbc : T 0 1 ≠ star (T 1 0)) (hΔ : deltaExt T < 0) :
    ((T 1 1).re < (T 0 0).re ∨ (T 0 0).re < (T 1 1).re) ∧
    ((T 1 1).re < (T 0 0).re →
      (∃ X : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
        IsJUnitaryQuat X ∧
        X * T * jUnitaryQuatInv X =
          Matrix.diagonal ![ellipticRepPlus T, ellipticRepMinus T]) ∧
      IsU11HSimilar T (Matrix.diagonal ![ellipticRepPlus T, ellipticRepMinus T])) ∧
    ((T 0 0).re < (T 1 1).re →
      (∃ X : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
        IsJUnitaryQuat X ∧
        X * T * jUnitaryQuatInv X =
          Matrix.diagonal ![ellipticRepMinus T, ellipticRepPlus T]) ∧
      IsU11HSimilar T (Matrix.diagonal ![ellipticRepMinus T, ellipticRepPlus T])) := by
  obtain ⟨_, hbc_norm, _, _, _⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  have hc : T 1 0 ≠ 0 := fun hc0 ↦ by
    have hb0 : T 0 1 = 0 := by rw [hc0, norm_zero] at hbc_norm; exact norm_eq_zero.mp hbc_norm
    exact hbc (by simp [hb0, hc0])
  have had_ne : (T 0 0).re ≠ (T 1 1).re := fun heq ↦ by
    rw [deltaExt_def, heq, sub_self, zero_pow two_ne_zero, sub_zero] at hΔ
    linarith [sq_nonneg ‖T 0 1 - star (T 1 0)‖]
  refine ⟨(lt_or_gt_of_ne had_ne).symm, ?_, ?_⟩
  · intro hgt
    obtain ⟨X, hX, hconj⟩ := exists_u11h_conj_diagonal_case3_gt hT hbc hc hΔ hgt
    exact ⟨⟨X, hX, hconj⟩, (isU11HSimilar_iff_exists_conj _ _).mpr ⟨X, hX, hconj⟩⟩
  · intro hlt
    obtain ⟨X, hX, hconj⟩ := exists_u11h_conj_diagonal_case3_lt hT hbc hc hΔ hlt
    exact ⟨⟨X, hX, hconj⟩, (isU11HSimilar_iff_exists_conj _ _).mpr ⟨X, hX, hconj⟩⟩

/-- Every matrix $T \in U(1,1;\mathbb{H})$ whose associated quaternionic Möbius transformation is
elliptic admits a matrix $X \in U(1,1;\mathbb{H})$ such that $X T (J X^* J)$ is diagonal. -/
theorem exists_u11h_conj_diagonal_of_isEllipticCPW {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hEll : IsEllipticCPW T) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℍ[ℝ], ∃ d₀ d₁ : ℍ[ℝ],
      IsJUnitaryQuat X ∧ X * T * jUnitaryQuatInv X = Matrix.diagonal ![d₀, d₁] := by
  rcases (isEllipticCPW_iff_three_cases T).mp hEll with ⟨hb, hc⟩ | ⟨hbc, hc, hd0⟩ | ⟨hbc, hc, hcpw⟩
  · obtain ⟨_, hX, hconj, _⟩ := exists_u11h_conj_diagonal_case1 hT hb hc
    exact ⟨1, T 0 0, T 1 1, hX, hconj⟩
  · obtain ⟨W, hW, hconj, _⟩ := exists_u11h_conj_diagonal_case2 hT hbc hc hd0
    exact ⟨W, _, _, hW, hconj⟩
  · have hΔ : deltaExt T < 0 := by rwa [deltaExt_eq_cpwDelta hT hbc hc]
    obtain ⟨htrich, hgt_branch, hlt_branch⟩ := exists_u11h_conj_diagonal_case3 hT hbc hΔ
    rcases htrich with hgt | hlt
    · obtain ⟨⟨X, hX, hconj⟩, _⟩ := hgt_branch hgt
      exact ⟨X, ellipticRepPlus T, ellipticRepMinus T, hX, hconj⟩
    · obtain ⟨⟨X, hX, hconj⟩, _⟩ := hlt_branch hlt
      exact ⟨X, ellipticRepMinus T, ellipticRepPlus T, hX, hconj⟩

/-- Subgroup-unit formulation of elliptic diagonalization: for every elliptic
$T \in U(1,1;\mathbb{H})$, there exists $X \in U(1,1;\mathbb{H})$ such that $X T X^{-1}$ is
diagonal. -/
theorem exists_mem_u11h_conj_diagonal_of_isEllipticCPW {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hEll : IsEllipticCPW T) :
    ∃ X ∈ U11H, ∃ d₀ d₁ : ℍ[ℝ],
      (X : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) * T *
        ((X⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) =
          Matrix.diagonal ![d₀, d₁] := by
  obtain ⟨X, d₀, d₁, hX, hconj⟩ := exists_u11h_conj_diagonal_of_isEllipticCPW hT hEll
  let g : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ := (mkU11H X hX : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ)
  have hg : g ∈ U11H := hX
  refine ⟨g, hg, d₀, d₁, ?_⟩
  rwa [val_inv_of_mem_U11H hg]

/-- Every elliptic matrix $T \in U(1,1;\mathbb{H})$ is $U(1,1;\mathbb{H})$-similar to a diagonal
matrix. -/
theorem isU11HSimilar_diagonal_of_isEllipticCPW {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (hEll : IsEllipticCPW T) :
    ∃ d₀ d₁ : ℍ[ℝ], IsU11HSimilar T (Matrix.diagonal ![d₀, d₁]) := by
  obtain ⟨X, d₀, d₁, hX, hconj⟩ := exists_u11h_conj_diagonal_of_isEllipticCPW hT hEll
  exact ⟨d₀, d₁, (isU11HSimilar_iff_exists_conj _ _).mpr ⟨X, hX, hconj⟩⟩

end EllipticCaseThreeAndMain

/-! ### 4. Concrete Compound Elliptic Diagonalization Witness -/

section ConcreteExample

/-- Concrete compound elliptic matrix
$T = \begin{bmatrix} 2+\mathbf{i} & -\sqrt{2}+\sqrt{2}\mathbf{i} \\
-\sqrt{2}+\sqrt{2}\mathbf{i} & -1-2\mathbf{i} \end{bmatrix} \in U(1,1;\mathbb{H})$ with
$\triangle(T) = -1$, explicit diagonalizer
$X = \begin{bmatrix} \sqrt{2} & \mathbf{i} \\ -1 & -\sqrt{2}\mathbf{i} \end{bmatrix} \in
U(1,1;\mathbb{H})$ satisfying $X T X^{-1} = \mathrm{diag}(1, -\mathbf{i})$, and right spectrum
$\sigma_R(T) = \{s \in \mathbb{H} \mid (\mathrm{Re}(s) = 0 \lor \mathrm{Re}(s) = 1) \land
\|s\| = 1\}$. -/
theorem example_3_2_u11h_diagonalization :
    let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let b : ℍ[ℝ] := -(Real.sqrt 2 : ℍ[ℝ]) + (Real.sqrt 2 : ℍ[ℝ]) * qi
    let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
      Matrix.of ![![2 + qi, b], ![b, -1 - 2 * qi]]
    let X : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
      Matrix.of ![![(Real.sqrt 2 : ℍ[ℝ]), qi], ![-1, -(Real.sqrt 2 : ℍ[ℝ]) * qi]]
    IsJUnitaryQuat T ∧
    IsCompoundEllipticCPW T ∧
    IsEllipticCPW T ∧
    deltaExt T = -1 ∧
    IsJUnitaryQuat X ∧
    X * T * jUnitaryQuatInv X = Matrix.diagonal ![1, -qi] ∧
    IsU11HSimilar T (Matrix.diagonal ![1, -qi]) ∧
    T.rightEigenvalues = { s : ℍ[ℝ] | (s.re = 0 ∨ s.re = 1) ∧ ‖s‖ = 1 } := by
  let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let b : ℍ[ℝ] := -(Real.sqrt 2 : ℍ[ℝ]) + (Real.sqrt 2 : ℍ[ℝ]) * qi
  let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![2 + qi, b], ![b, -1 - 2 * qi]]
  let X : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    Matrix.of ![![(Real.sqrt 2 : ℍ[ℝ]), qi], ![-1, -(Real.sqrt 2 : ℍ[ℝ]) * qi]]
  have h2_eq : (2 : ℍ[ℝ]) = ⟨2, 0, 0, 0⟩ := by rw [← one_add_one_eq_two]; (ext <;> simp); norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb_eq : b = ⟨-Real.sqrt 2, Real.sqrt 2, 0, 0⟩ := by ext <;> simp [b, qi]
  have ha_eq : (2 + qi : ℍ[ℝ]) = ⟨2, 1, 0, 0⟩ := by rw [h2_eq]; ext <;> simp [qi]
  have hd_eq : (-1 - 2 * qi : ℍ[ℝ]) = ⟨-1, -2, 0, 0⟩ := by rw [h2_eq]; ext <;> simp [qi]
  have hx11_eq : (-(Real.sqrt 2 : ℍ[ℝ]) * qi : ℍ[ℝ]) = ⟨0, -Real.sqrt 2, 0, 0⟩ := by
    ext <;> simp [qi]
  have ha_norm : ‖(2 + qi : ℍ[ℝ])‖ ^ 2 = 5 := by rw [ha_eq, quat_norm_sq_eq]; norm_num
  have hd_norm : ‖(-1 - 2 * qi : ℍ[ℝ])‖ ^ 2 = 5 := by rw [hd_eq, quat_norm_sq_eq]; norm_num
  have hb_norm : ‖b‖ ^ 2 = 4 := by rw [hb_eq, quat_norm_sq_eq]; dsimp; linarith [hsq2]
  have hT : IsJUnitaryQuat T := by
    refine (isJUnitaryQuat_iff_entry_conditions T).mpr ⟨?_, rfl, ?_, ?_, ?_⟩
    · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (ha_norm.trans hd_norm.symm)
    · simp only [T, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ha_norm, hb_norm]
      norm_num
    · simp only [T, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ha_eq, hb_eq, hd_eq]
      ext <;> simp <;> ring
    · simp only [T, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ha_eq, hb_eq, hd_eq]
      ext <;> simp <;> ring
  have hdel : deltaExt T = -1 := by
    have hsub : b - star b = ⟨0, 2 * Real.sqrt 2, 0, 0⟩ := by rw [hb_eq]; (ext <;> simp); ring
    have hsub_norm : ‖b - star b‖ ^ 2 = 8 := by rw [hsub, quat_norm_sq_eq]; dsimp; nlinarith [hsq2]
    rw [deltaExt_def]
    simp only [T, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hsub_norm, ha_eq,
      hd_eq]; norm_num
  have hComp : IsCompoundEllipticCPW T :=
    (deltaExt_neg_iff_isCompoundEllipticCPW hT).mp (by linarith)
  have hx00_norm : ‖((Real.sqrt 2 : ℝ) : ℍ[ℝ])‖ ^ 2 = 2 := by rw [quat_norm_sq_eq]; simp [hsq2]
  have hx11_norm : ‖(-(Real.sqrt 2 : ℍ[ℝ]) * qi : ℍ[ℝ])‖ ^ 2 = 2 := by
    rw [hx11_eq, quat_norm_sq_eq]; simp [hsq2]
  have hqi_norm : ‖qi‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [quat_norm_sq_eq]; simp [qi])
  have hX : IsJUnitaryQuat X := by
    refine (isJUnitaryQuat_iff_entry_conditions X).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hx00_norm.trans hx11_norm.symm)
    · simp [X, hqi_norm]
    · simp only [X, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hx00_norm,
        norm_neg, norm_one]; norm_num
    · simp only [X, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hx11_eq]
      ext <;> simp [qi]
    · simp only [X, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hx11_eq]
      ext <;> simp [qi]
  have hXT : X * T = Matrix.diagonal ![1, -qi] * X := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, X, T, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ha_eq, hb_eq, hd_eq, hx11_eq]
      (ext <;> simp [qi]); nlinarith [hsq2]
  have hconj : X * T * jUnitaryQuatInv X = Matrix.diagonal ![1, -qi] :=
    (conj_jUnitaryQuatInv_eq_iff hX T _).mpr hXT
  have hspec : T.rightEigenvalues = { s : ℍ[ℝ] | (s.re = 0 ∨ s.re = 1) ∧ ‖s‖ = 1 } := by
    have hinv := Matrix.rightEigenvalues_conj_of_mul_eq_one T (mul_jUnitaryQuatInv hX)
      (jUnitaryQuatInv_mul hX)
    rw [hconj, rightEigenvalues_diagonal_fin_two] at hinv; rw [← hinv]; ext s
    simp only [Set.mem_ofPred_eq, Quaternion.re_one, norm_one, norm_neg, hqi_norm]
    have hqi_re : (-qi).re = 0 := by simp [qi]
    rw [hqi_re]; tauto
  exact ⟨hT, hComp, Or.inr hComp, hdel, hX, hconj,
    (isU11HSimilar_iff_exists_conj _ _).mpr ⟨X, hX, hconj⟩, hspec⟩

end ConcreteExample

/-! ### 5. Sharpness of $U(1,1;\mathbb{H})$-Similarity on Ordered Diagonal Representatives -/

section DiagonalSwapSharpness

/-- If two quaternions $s, s' \in \mathbb{H}$ have distinct real parts, then the intertwining
equation $x s = s' x$ admits only the trivial solution $x = 0$. -/
theorem eq_zero_of_mul_eq_mul_of_re_ne {s s' x : ℍ[ℝ]}
    (hre : s.re ≠ s'.re) (hmul : x * s = s' * x) : x = 0 := by
  by_contra hx
  have hconj : s' = x * s * x⁻¹ := by
    calc
      s' = (s' * x) * x⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
      _ = x * s * x⁻¹ := by rw [← hmul]
  exact hre ((exists_ne_zero_conj_eq_iff s' s).mp ⟨x, hx, hconj⟩).2.symm

/-- Whenever $\mathrm{Re}(s) \neq \mathrm{Re}(s')$, the diagonal matrices
$\mathrm{diag}(s, s')$ and $\mathrm{diag}(s', s)$ are not $U(1,1;\mathbb{H})$-similar. -/
theorem not_isU11HSimilar_diagonal_swap_of_re_ne {s s' : ℍ[ℝ]}
    (hre : s.re ≠ s'.re) :
    ¬ IsU11HSimilar (Matrix.diagonal ![s, s']) (Matrix.diagonal ![s', s]) := by
  intro hsim
  obtain ⟨X, hX, hconj⟩ := (isU11HSimilar_iff_exists_conj _ _).mp hsim
  have hXT := (conj_jUnitaryQuatInv_eq_iff hX _ _).mp hconj
  have h00 : X 0 0 * s = s' * X 0 0 := by
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using congrFun (congrFun hXT 0) 0
  have hx0 : X 0 0 = 0 := eq_zero_of_mul_eq_mul_of_re_ne hre h00
  obtain ⟨_, _, hac, _, _⟩ := (isJUnitaryQuat_iff_entry_conditions X).mp hX
  rw [hx0, norm_zero, zero_pow two_ne_zero, zero_sub] at hac
  linarith [sq_nonneg ‖X 1 0‖]

/-- When $\triangle(T) < 0$, the two ordered diagonal representatives
$\mathrm{diag}(s, s')$ and $\mathrm{diag}(s', s)$ appearing in the $a_0 > d_0$ and $a_0 < d_0$
subcases of compound elliptic diagonalization are never $U(1,1;\mathbb{H})$-similar. -/
theorem not_isU11HSimilar_ellipticRep_swap_of_deltaExt_neg {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hΔ : deltaExt T < 0) :
    ¬ IsU11HSimilar
        (Matrix.diagonal ![ellipticRepPlus T, ellipticRepMinus T])
        (Matrix.diagonal ![ellipticRepMinus T, ellipticRepPlus T]) :=
  not_isU11HSimilar_diagonal_swap_of_re_ne (ellipticRepPlus_re_ne_ellipticRepMinus_re hΔ)

/-- For arbitrary $s, s' \in \mathbb{H}$, the permutation matrix
$P = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix} \in \mathrm{Sp}_2(\mathbb{H})$ conjugates
$\mathrm{diag}(s, s')$ to $\mathrm{diag}(s', s)$, so $\mathrm{diag}(s, s')$ and
$\mathrm{diag}(s', s)$ are both $\mathrm{Sp}_2(\mathbb{H})$-similar and
$\mathrm{GL}_2(\mathbb{H})$-similar. -/
theorem isSpSimilar_diagonal_swap (s s' : ℍ[ℝ]) :
    let P : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![0, 1], ![1, 0]]
    IsQuatUnitary P ∧
      Pᴴ * Matrix.diagonal ![s, s'] * P = Matrix.diagonal ![s', s] ∧
      IsSpSimilar (Matrix.diagonal ![s, s']) (Matrix.diagonal ![s', s]) ∧
      IsGLSimilar (Matrix.diagonal ![s, s']) (Matrix.diagonal ![s', s]) := by
  let P : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![0, 1], ![1, 0]]
  have hP : IsQuatUnitary P := by
    refine ⟨?_, ?_⟩ <;>
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hconj : Pᴴ * Matrix.diagonal ![s, s'] * P = Matrix.diagonal ![s', s] :=
    Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hSp := (isSpSimilar_iff_exists_isQuatUnitary _ _).mpr ⟨P, hP, hconj⟩
  exact ⟨hP, hconj, hSp, hSp.isGLSimilar⟩

/-- Sharpness of $U(1,1;\mathbb{H})$-similarity vs $\mathrm{Sp}_2(\mathbb{H})$-similarity: when
$\|s\| = \|s'\| = 1$ and $\mathrm{Re}(s) \neq \mathrm{Re}(s')$, both $\mathrm{diag}(s, s')$ and
$\mathrm{diag}(s', s)$ belong to $U(1,1;\mathbb{H})$ and are $\mathrm{Sp}_2(\mathbb{H})$-similar
(hence $\mathrm{GL}_2(\mathbb{H})$-similar), yet fail to be $U(1,1;\mathbb{H})$-similar. -/
theorem u11h_diagonal_swap_spSimilar_not_u11hSimilar {s s' : ℍ[ℝ]}
    (hs : ‖s‖ = 1) (hs' : ‖s'‖ = 1) (hre : s.re ≠ s'.re) :
    IsJUnitaryQuat (Matrix.diagonal ![s, s']) ∧
      IsJUnitaryQuat (Matrix.diagonal ![s', s]) ∧
      IsSpSimilar (Matrix.diagonal ![s, s']) (Matrix.diagonal ![s', s]) ∧
      IsGLSimilar (Matrix.diagonal ![s, s']) (Matrix.diagonal ![s', s]) ∧
      ¬ IsU11HSimilar (Matrix.diagonal ![s, s']) (Matrix.diagonal ![s', s]) := by
  obtain ⟨_, _, hSp, hGL⟩ := isSpSimilar_diagonal_swap s s'
  exact ⟨(isJUnitaryQuat_diagonal_iff s s').mpr ⟨hs, hs'⟩,
    (isJUnitaryQuat_diagonal_iff s' s).mpr ⟨hs', hs⟩,
    hSp, hGL, not_isU11HSimilar_diagonal_swap_of_re_ne hre⟩
end DiagonalSwapSharpness
end Papers.arxiv_2306_12052
