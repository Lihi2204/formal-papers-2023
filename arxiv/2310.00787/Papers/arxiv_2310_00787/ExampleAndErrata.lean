module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Pilla, "Linear Fractional
   Self-Maps of the Unit Ball in $\mathbb{C}^N$", arXiv:2310.00787,
   https://arxiv.org/abs/2310.00787v1, DOI: https://doi.org/10.4153/S0008439523000887. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00787.KreinFixedPoints
public import Papers.arxiv_2310_00787.Ellipsoid

/-!
# Concluding Section 6 Example and Source-Errata Counterexamples

This module formalizes the concluding Section 6 example of Michael R. Pilla, *Linear Fractional
Self-Maps of the Unit Ball in $\mathbb{C}^N$* (`arXiv:2310.00787`), together with compiling
counterexamples on genuine `LinearFractionalMap` / `EuclideanSpace ℂ (Fin n)` carriers for every
item documented in `README.md#formalization-notes`.

## Main declarations

* Section 6 example (`examplePhi`):
  * `examplePhi_ellipsoidCenterNum`, `examplePhi_ellipsoidLinearNum`,
    `examplePhi_row0_expr`, `examplePhi_row1_expr`.
  * `examplePhi_krein_contraction` (explicit Krein contraction witness $t = 1 / 2$).
  * `examplePhi_no_interior_fixedPoint`, `examplePhi_boundary_fixedPoint`.
* Compiling counterexamples for `README.md#formalization-notes`:
  * `errata_poleFree_openBall_eq_norm` (Section 2 open-ball vs. closed-ball pole condition).
  * `errata_coordInversion_im_sign` (Section 4 sign of $\Im(z_i \overline{z_N})$).
  * `errata_omegaMatrix_outer_product_sign` (Section 6 Lemma proof outer-product sign).
  * `errata_mainTheorem_complexD_counterexample` (Section 6 Theorem conjugation of $D$ in $n = 1$).
  * `errata_mainTheorem_sufficiency_counterexample` (Section 6 Theorem sufficiency failure,
    $n = 2$).
  * `errata_mainTheorem_necessity_counterexample` (Section 6 Theorem necessity failure, $n = 2$).
  * `errata_linearCase_sufficiency_fin_one`, `errata_linearCase_sufficiency_fin_two`,
    `errata_linearCase_necessity_fin_two` (Section 6 linear case).
  * `errata_fixedPoint_remark_counterexample` (Section 6 concluding boundary-equality vs. interior
    fixed-point remark).
* Standing-hypothesis non-vacuity and universal refutations of refuted Section 6 claims:
  * `standing_hypotheses_nonvacuous` (joint inhabitation of the paper's standing and local
    hypotheses in dimension $n = 2$).
  * `section6_mainTheorem_printed_false`, `section6_mainTheorem_rowwise_false`,
    `section6_linearCase_printed_false`, `section6_fixedPoint_remark_false`.

## Source correspondence

* `main.tex` (`arXiv:2310.00787`):
  * Section 6 Example (including `README.md#formalization-notes` item 8):
    `examplePhi_ellipsoidCenterNum`,
    `examplePhi_ellipsoidLinearNum`, `examplePhi_row0_expr`, `examplePhi_row1_expr`,
    `examplePhi_krein_contraction`, `examplePhi_no_interior_fixedPoint`,
    `examplePhi_boundary_fixedPoint`.
  * Compiled errata witnesses and universal refutations: `errata_*`,
    `standing_hypotheses_nonvacuous`, and `section6_*_false` declarations cover
    `README.md#formalization-notes`
    items 1, 3–7, and 9 (item 2 is formalized in `Papers/arxiv_2310_00787/Decomposition.lean`).
-/

public section

namespace Papers.arxiv_2310_00787

open Complex
open scoped Matrix

noncomputable section

private lemma matrix_fin2_eq {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private lemma complex_inner_eq (x y : ℂ) : inner ℂ x y = y * starRingEnd ℂ x := rfl

/-! ### Section 6 Example: $\phi(z_1, z_2) = ((z_1 + 1)/(-z_1 + 3), 2 z_2/(-z_1 + 3))$ -/

section Section6Example

private lemma examplePhi_norm_C : ‖examplePhi.C‖ = 1 := by
  rw [examplePhi_def, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp

private lemma examplePhi_norm_D : ‖examplePhi.D‖ = 3 := by
  rw [examplePhi_def]
  simp

private lemma examplePhi_ellipsoidScale :
    examplePhi.ellipsoidScale = 2 * Real.sqrt 2 / 3 := by
  rw [LinearFractionalMap.ellipsoidScale_def, examplePhi_norm_C, examplePhi_norm_D]
  have h8 : Real.sqrt (3 ^ 2 - 1 ^ 2) = 2 * Real.sqrt 2 := by
    have h1 : (3 : ℝ) ^ 2 - 1 ^ 2 = 2 ^ 2 * 2 := by norm_num
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h8]

private lemma examplePhi_ellipsoidStretch :
    examplePhi.ellipsoidStretch =
      Matrix.diagonal ![(1 : ℂ), ((2 * Real.sqrt 2 / 3 : ℝ) : ℂ)] := by
  have hCD : ‖examplePhi.C‖ < ‖examplePhi.D‖ := by
    rw [examplePhi_norm_C, examplePhi_norm_D]; norm_num
  have hC0 : examplePhi.C ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
    rw [examplePhi_def] at this
    simp at this
  rw [examplePhi.ellipsoidStretch_eq_of_C_ne_zero hCD hC0, betaProj_def,
    examplePhi_ellipsoidScale, examplePhi_norm_C]
  have hC_eq : examplePhi.C = WithLp.toLp 2 ![-1, 0] := by rw [examplePhi_def]
  rw [hC_eq]
  refine matrix_fin2_eq ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Matrix.diagonal_apply, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul] <;>
    simp

/-- Exact cleared ellipsoid center numerator of `examplePhi`: $B \overline{D} - A C = (4, 0)$. -/
theorem examplePhi_ellipsoidCenterNum :
    examplePhi.ellipsoidCenterNum = WithLp.toLp 2 ![(4 : ℂ), 0] := by
  rw [LinearFractionalMap.ellipsoidCenterNum_def, examplePhi_def]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat]; norm_num
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Exact cleared ellipsoid linear-map numerator of `examplePhi`:
$K_\phi = B C^* - A D T_\phi = \mathrm{diag}(-4, -4\sqrt{2})$. Note the minus sign on the
$(2, 2)$ entry, correcting the printed $+4\sqrt{2}$ in the paper's example display. -/
theorem examplePhi_ellipsoidLinearNum :
    examplePhi.ellipsoidLinearNum =
      Matrix.diagonal ![(-4 : ℂ), -((4 * Real.sqrt 2 : ℝ) : ℂ)] := by
  rw [LinearFractionalMap.ellipsoidLinearNum_def, examplePhi_ellipsoidStretch]
  have hA : examplePhi.A = Matrix.diagonal ![1, 2] := by rw [examplePhi_def]
  have hB : examplePhi.B = WithLp.toLp 2 ![1, 0] := by rw [examplePhi_def]
  have hC : examplePhi.C = WithLp.toLp 2 ![-1, 0] := by rw [examplePhi_def]
  have hD : examplePhi.D = 3 := by rw [examplePhi_def]
  rw [hA, hB, hC, hD]
  refine matrix_fin2_eq ?_ ?_ ?_ ?_
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply, Pi.star_apply, Matrix.cons_val_zero,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul]
    simp; norm_num
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, zero_ne_one,
      smul_eq_mul]
    simp
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, one_ne_zero,
      smul_eq_mul]
    simp
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply, Pi.star_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul]
    push_cast; ring

/-- First-row law-of-cosines expression for `examplePhi`:
$\|(4, 0)\|^2 + \|(-4, 0)\|^2 - 2\Re\langle (4, 0), (-4, 0)\rangle = 64 = (\|D\|^2 - \|C\|^2)^2$. -/
theorem examplePhi_row0_expr :
    let r0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (examplePhi.ellipsoidLinearNum 0)
    ‖examplePhi.ellipsoidCenterNum‖ ^ 2 + ‖r0‖ ^ 2 -
        2 * (inner ℂ examplePhi.ellipsoidCenterNum r0).re = 64 ∧
      (‖examplePhi.D‖ ^ 2 - ‖examplePhi.C‖ ^ 2) ^ 2 = 64 := by
  constructor
  · dsimp only
    rw [examplePhi_ellipsoidCenterNum, examplePhi_ellipsoidLinearNum]
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Matrix.diagonal]
    norm_num
  · rw [examplePhi_norm_C, examplePhi_norm_D]; norm_num

/-- Second-row law-of-cosines expression for `examplePhi`:
$\|(4, 0)\|^2 + \|(0, -4\sqrt{2})\|^2 - 2\Re\langle (4, 0), (0, -4\sqrt{2})\rangle = 48 < 64$
(and $48 \ne 46$, documenting the arithmetic typo $16 + 32 = 46$ in the paper's example). -/
theorem examplePhi_row1_expr :
    let r1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (examplePhi.ellipsoidLinearNum 1)
    ‖examplePhi.ellipsoidCenterNum‖ ^ 2 + ‖r1‖ ^ 2 -
        2 * (inner ℂ examplePhi.ellipsoidCenterNum r1).re = 48 ∧
      (48 : ℝ) < (‖examplePhi.D‖ ^ 2 - ‖examplePhi.C‖ ^ 2) ^ 2 := by
  constructor
  · dsimp only
    rw [examplePhi_ellipsoidCenterNum, examplePhi_ellipsoidLinearNum]
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.diagonal, Matrix.of_apply, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add, norm_neg,
      Complex.norm_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg 2)),
      inner_zero_left, inner_zero_right, mul_zero, Complex.zero_re, sub_zero,
      Complex.norm_ofNat]
    have hsq : (4 * Real.sqrt 2) ^ 2 = 32 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  · rw [examplePhi_norm_C, examplePhi_norm_D]; norm_num

/-- Explicit Cowen–MacCluer Krein contraction witness $t = 1/2$ for `examplePhi`, via the exact
identity $[v, v]_J - \frac{1}{4}[m_\phi v, m_\phi v]_J = \|v_0 - v_*\|^2 \ge 0$. -/
theorem examplePhi_krein_contraction :
    ∀ v : Fin 2 ⊕ Unit → ℂ,
      ((1 / 2 : ℝ) ^ 2) * kreinForm (examplePhi.matrix *ᵥ v) ≤ kreinForm v := by
  intro v
  let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun i ↦ v (Sum.inl i))
  let w : ℂ := v (Sum.inr ())
  have hv : v = Sum.elim z.ofLp (fun _ : Unit ↦ w) := by ext (i | ⟨⟩) <;> rfl
  have hmv : examplePhi.matrix *ᵥ v =
      Sum.elim (WithLp.toLp 2 ![z 0 + w, 2 * z 1]).ofLp (fun _ : Unit ↦ -z 0 + 3 * w) := by
    rw [LinearFractionalMap.matrix_def, examplePhi_def]
    ext (i | ⟨⟩)
    · fin_cases i <;>
        simp [hv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    · simp [hv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  rw [hmv, kreinForm_sumElim, hv, kreinForm_sumElim]
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul,
    Complex.norm_ofNat, mul_pow]
  have h1 : ‖z 0 + w‖ ^ 2 = ‖z 0‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z 0 * starRingEnd ℂ w).re := by
    have := Complex.normSq_add (z 0) w
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
    linarith
  have h2 : ‖-z 0 + 3 * w‖ ^ 2 = ‖z 0‖ ^ 2 + 9 * ‖w‖ ^ 2 - 6 * (z 0 * starRingEnd ℂ w).re := by
    have := Complex.normSq_add (-z 0) (3 * w)
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      norm_neg, norm_mul, Complex.norm_ofNat, mul_pow] at this
    have hre : (-z 0 * starRingEnd ℂ (3 * w)).re = -3 * (z 0 * starRingEnd ℂ w).re := by
      rw [map_mul, map_ofNat]
      have : -z 0 * (3 * starRingEnd ℂ w) = (-3 : ℂ) * (z 0 * starRingEnd ℂ w) := by ring
      rw [this, Complex.mul_re]
      norm_num
    linarith
  have hdiff : ‖z 0 - w‖ ^ 2 = ‖z 0‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z 0 * starRingEnd ℂ w).re := by
    have := Complex.normSq_sub (z 0) w
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
    linarith
  nlinarith [sq_nonneg ‖z 0 - w‖]

/-- `examplePhi` has no interior fixed point in the open unit ball $\mathbb{B}^2$. -/
theorem examplePhi_no_interior_fixedPoint :
    ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1, examplePhi.apply z ≠ z := by
  intro z hz hfix
  have h0 : (z 0 + 1) / (-z 0 + 3) = z 0 := by
    have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) hfix
    rwa [examplePhi_apply_fst] at this
  have hz_lt : ‖z 0‖ < 1 :=
    lt_of_le_of_lt (PiLp.norm_apply_le z 0) (mem_ball_zero_iff.mp hz)
  have hden : -z 0 + 3 ≠ 0 := by
    intro h0'
    have hz0 : z 0 = 3 := by linear_combination -h0'
    rw [hz0, Complex.norm_ofNat] at hz_lt
    linarith
  have hpoly : (z 0 - 1) ^ 2 = 0 := by
    have hmul := (div_eq_iff hden).mp h0
    linear_combination hmul
  have hz1 : z 0 = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpoly)
  rw [hz1, norm_one] at hz_lt
  exact lt_irrefl 1 hz_lt

/-- `examplePhi` fixes the boundary point $(1, 0) \in \partial\mathbb{B}^2$. -/
theorem examplePhi_boundary_fixedPoint :
    WithLp.toLp 2 ![(1 : ℂ), 0] ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ∧
      examplePhi.apply (WithLp.toLp 2 ![(1 : ℂ), 0]) = WithLp.toLp 2 ![(1 : ℂ), 0] := by
  refine ⟨?_, examplePhi_apply_e0⟩
  rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp

end Section6Example

/-! ### Compiling Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- **Erratum 1 (Section 2, pole condition on $\mathbb{B}^n$ vs. $\overline{\mathbb{B}^n}$)**:
$\phi(z) = \frac{1}{z + 1}$ is invertible and pole-free on the open unit disc $\mathbb{B}^1$ even
though $\|C\| = \|D\| = 1$ (so $\|D\|^2 > \|C\|^2$ fails). -/
theorem errata_poleFree_openBall_eq_norm :
    let φ : LinearFractionalMap 1 := LinearFractionalMap.ofScalar 0 1 1 1
    IsUnit φ.matrix ∧ ¬ (‖φ.C‖ < ‖φ.D‖) ∧
      Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 ⊆ φ.domain := by
  intro φ
  have hC : ‖φ.C‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp [φ, LinearFractionalMap.ofScalar_def]
  have hD : ‖φ.D‖ = 1 := by simp [φ, LinearFractionalMap.ofScalar_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearFractionalMap.isUnit_matrix_ofScalar_iff]; norm_num
  · rw [hC, hD]; exact lt_irrefl 1
  · rw [φ.poleFree_ball_iff]
    exact ⟨by rw [hC, hD], fun _ ↦ by simp [φ, LinearFractionalMap.ofScalar_def]⟩

/-- **Erratum 3 (Section 4, sign of $\Im(z_i \overline{z_N})$)**:
for $z_1 = 1$ and $z_2 = i$, $\Im(z_1 \overline{z_2}) = -1$, whereas the printed expansion
$\Re(z_1)\Im(z_2) - \Im(z_1)\Re(z_2)$ equals $+1$. -/
theorem errata_coordInversion_im_sign :
    let z1 : ℂ := 1
    let z2 : ℂ := Complex.I
    (z1 * starRingEnd ℂ z2).im = -1 ∧
      z1.re * z2.im - z1.im * z2.re = 1 ∧
      (z1 * starRingEnd ℂ z2).im ≠ z1.re * z2.im - z1.im * z2.re := by
  simp
  norm_num

/-- **Erratum 4 (Section 6 Lemma proof, outer-product sign for $0 < s < 1$)**:
with $\alpha = (1/2, 0) \in \mathbb{B}^2 \setminus \{0\}$ and $s = \sqrt{1 - \|\alpha\|^2} =
\sqrt{3}/2$, setting $u = \frac{\sqrt{s - 1}}{\|\alpha\|}\alpha$ (for any complex square root
$r$ of $s - 1$) yields $(u u^*)_{0, 0} = 1 - s > 0$, whereas the $(0, 0)$ entry of
$(s - 1)\beta = \Omega_2(\alpha) + s I$ is $s - 1 < 0$. -/
theorem errata_omegaMatrix_outer_product_sign :
    let α : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℂ), 0]
    let s : ℝ := Real.sqrt (1 - ‖α‖ ^ 2)
    ∀ r : ℂ, r ^ 2 = ((s - 1 : ℝ) : ℂ) →
      let u : EuclideanSpace ℂ (Fin 2) := (r / ((‖α‖ : ℝ) : ℂ)) • α
      (-(s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Matrix.vecMulVec u.ofLp (star u.ofLp)) 0 0 ≠
        omegaMatrix α 0 0 := by
  intro α s r hr u heq
  have hα_norm : ‖α‖ = 1 / 2 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, norm_div, norm_one,
      Complex.norm_ofNat]
    rw [Real.sqrt_sq (by norm_num)]
  have hs_lt : s < 1 := by
    dsimp only [s]
    rw [hα_norm]
    have hlt : (1 : ℝ) - (1 / 2) ^ 2 < 1 ^ 2 := by norm_num
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num) hlt
  have hr_norm_sq : ‖r‖ ^ 2 = 1 - s := by
    have h := congrArg (fun z : ℂ ↦ ‖z‖) hr
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)] at h
    linarith
  have hstar_r : r * starRingEnd ℂ r = ((1 - s : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hr_norm_sq]
  have hLHS :
      (-(s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Matrix.vecMulVec u.ofLp (star u.ofLp)) 0 0 =
        ((1 - 2 * s : ℝ) : ℂ) := by
    have hα0 : α 0 = (1 / 2 : ℂ) := rfl
    have hnormC : ((‖α‖ : ℝ) : ℂ) = (1 / 2 : ℂ) := by rw [hα_norm]; norm_num
    simp only [u, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.vecMulVec_apply, Pi.star_apply, PiLp.smul_apply, smul_eq_mul, mul_one, hα0, hnormC,
      Complex.star_def, map_mul, map_div₀, map_one, map_ofNat]
    have hmul : r / (1 / 2 : ℂ) * (1 / 2 : ℂ) * (starRingEnd ℂ r / (1 / 2 : ℂ) * (1 / 2 : ℂ)) =
        r * starRingEnd ℂ r := by ring
    rw [hmul, hstar_r]
    push_cast; ring
  have hRHS : omegaMatrix α 0 0 = (-1 : ℂ) := by
    rw [omegaMatrix_def, betaProj_def, hα_norm]
    simp only [α, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one,
      Complex.star_def, map_div₀, map_one, map_ofNat]
    push_cast; ring
  rw [hLHS, hRHS] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
  linarith

/-- **Erratum 5 (Section 6 Main Theorem, conjugation of $D$ for complex $D$ in $n = 1$)**:
for $\phi(z) = \frac{z + 1}{z + 2i}$ ($A = 1, B = 1, C = 1, D = 2i$), $\phi$ is invertible with
$C \ne 0$ and $\|C\| = 1 < 2 = \|D\|$. The printed formula with $B D - A C$ and
$B C^* - A \overline{D} T$ evaluates to $4 \le 9 = (\|D\|^2 - \|C\|^2)^2$, yet $\phi$ is not a
self-map of $\mathbb{B}^1$ since $\phi(-4i/5)$ has norm $\sqrt{41}/6 > 1$. -/
theorem errata_mainTheorem_complexD_counterexample :
    let φ : LinearFractionalMap 1 := LinearFractionalMap.ofScalar 1 1 1 (2 * Complex.I)
    let Mprint : EuclideanSpace ℂ (Fin 1) := φ.D • φ.B - WithLp.toLp 2 (φ.A *ᵥ φ.C.ofLp)
    let Kprint : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.vecMulVec φ.B.ofLp (star φ.C.ofLp) - (starRingEnd ℂ φ.D) • (φ.A * φ.ellipsoidStretch)
    IsUnit φ.matrix ∧ φ.C ≠ 0 ∧ ‖φ.C‖ < ‖φ.D‖ ∧
      (∀ i : Fin 1,
        let r : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (Kprint i)
        ‖Mprint‖ ^ 2 + ‖r‖ ^ 2 - 2 * (inner ℂ Mprint r).re ≤ (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2) ∧
      ¬ Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro φ Mprint Kprint
  have hC : ‖φ.C‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp [φ, LinearFractionalMap.ofScalar_def]
  have hD : ‖φ.D‖ = 2 := by
    simp [φ, LinearFractionalMap.ofScalar_def, Complex.norm_I]
  have hCD : ‖φ.C‖ < ‖φ.D‖ := by rw [hC, hD]; norm_num
  have hC0 : φ.C ≠ 0 := by
    intro h; rw [h, norm_zero] at hC; norm_num at hC
  have hT : φ.ellipsoidStretch = 1 := by
    rw [φ.ellipsoidStretch_eq_of_C_ne_zero hCD hC0, betaProj_def, hC]
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul]
    simp [φ, LinearFractionalMap.ofScalar_def]
  refine ⟨?_, hC0, hCD, ?_, ?_⟩
  · rw [LinearFractionalMap.isUnit_matrix_ofScalar_iff]
    intro h
    have := congrArg Complex.re h
    simp at this
  · intro i
    fin_cases i
    dsimp only [Mprint, Kprint]
    rw [hT, Matrix.mul_one, hC, hD]
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one]
    have hM0 : (φ.D • φ.B - WithLp.toLp 2 (φ.A *ᵥ φ.C.ofLp)) 0 = -1 + 2 * Complex.I := by
      simp [φ, LinearFractionalMap.ofScalar_def, Matrix.mulVec, dotProduct]; ring
    have hK0 : (Matrix.vecMulVec φ.B.ofLp (star φ.C.ofLp) - (starRingEnd ℂ φ.D) • φ.A) 0 0 =
        1 + 2 * Complex.I := by
      simp [φ, LinearFractionalMap.ofScalar_def, Matrix.sub_apply, Matrix.vecMulVec_apply,
        map_ofNat]
    change ‖(φ.D • φ.B - WithLp.toLp 2 (φ.A *ᵥ φ.C.ofLp)) 0‖ ^ 2 +
        ‖(Matrix.vecMulVec φ.B.ofLp (star φ.C.ofLp) - (starRingEnd ℂ φ.D) • φ.A) 0 0‖ ^ 2 -
        2 * (inner ℂ ((φ.D • φ.B - WithLp.toLp 2 (φ.A *ᵥ φ.C.ofLp)) 0)
          ((Matrix.vecMulVec φ.B.ofLp (star φ.C.ofLp) - (starRingEnd ℂ φ.D) • φ.A) 0 0)).re ≤
      (2 ^ 2 - 1 ^ 2) ^ 2
    rw [hM0, hK0, complex_inner_eq]
    have hn1 : ‖(-1 : ℂ) + 2 * Complex.I‖ ^ 2 = 5 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    have hn2 : ‖(1 : ℂ) + 2 * Complex.I‖ ^ 2 = 5 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    have hre : ((1 + 2 * Complex.I) * starRingEnd ℂ (-1 + 2 * Complex.I)).re = 3 := by
      simp [Complex.mul_re]; norm_num
    rw [hn1, hn2, hre]
    norm_num
  · intro hmap
    let z : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![(-(4 / 5 : ℂ)) * Complex.I]
    have hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 := by
      rw [mem_ball_zero_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
      simp only [z, Matrix.cons_val_fin_one, norm_mul, norm_neg, norm_div, Complex.norm_ofNat,
        Complex.norm_I, mul_one]
      rw [Real.sqrt_sq (by norm_num)]
      norm_num
    have himg := mem_ball_zero_iff.mp (hmap hz)
    have hval : φ.apply z 0 = ((1 : ℂ) - (4 / 5 : ℂ) * Complex.I) / ((6 / 5 : ℂ) * Complex.I) := by
      rw [LinearFractionalMap.apply_def, PiLp.smul_apply, LinearFractionalMap.denom_apply]
      simp only [φ, z, LinearFractionalMap.ofScalar_def, PiLp.inner_apply,
        LinearFractionalMap.num_apply, PiLp.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Matrix.of_apply, Matrix.cons_val_fin_one, RCLike.inner_apply, map_one, mul_one, one_mul,
        smul_eq_mul]
      have hden_eq : (-(4 / 5 : ℂ)) * Complex.I + 2 * Complex.I = (6 / 5 : ℂ) * Complex.I := by
        ring
      rw [hden_eq, inv_mul_eq_div]
      congr 1
      ring
    have hnorm : ‖φ.apply z‖ ^ 2 = 41 / 36 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, hval, norm_div, div_pow,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg (φ.apply z)]

/-- **Erratum 6a (Section 6 Main Theorem, sufficiency failure in $n = 2$)**:
for $A = \mathrm{diag}(1, 11/5)$, $B = (1, 0)$, $C = (-1, 0)$, $D = 3$, the LFM $\phi$ is real,
invertible, has $C \ne 0$ and $\|C\| = 1 < 3 = \|D\|$, and satisfies both the literal (`-2 Re`)
and sign-corrected (`+2 Re`) row inequalities for $i = 0, 1$, yet maps $(5/7, 69/100) \in
\mathbb{B}^2$ to a point of squared norm $64227969 / 64000000 > 1$. -/
theorem errata_mainTheorem_sufficiency_counterexample :
    let φ : LinearFractionalMap 2 :=
      { A := Matrix.diagonal ![(1 : ℂ), (11 / 5 : ℂ)], B := WithLp.toLp 2 ![1, 0],
        C := WithLp.toLp 2 ![-1, 0], D := 3 }
    IsUnit φ.matrix ∧ φ.C ≠ 0 ∧ ‖φ.C‖ < ‖φ.D‖ ∧
      (∀ i : Fin 2,
        let r : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (φ.ellipsoidLinearNum i)
        ‖φ.ellipsoidCenterNum‖ ^ 2 + ‖r‖ ^ 2 -
            2 * (inner ℂ φ.ellipsoidCenterNum r).re ≤ (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2 ∧
          ‖φ.ellipsoidCenterNum‖ ^ 2 + ‖r‖ ^ 2 +
            2 * (inner ℂ φ.ellipsoidCenterNum r).re ≤ (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2) ∧
      ¬ Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro φ
  have hC : ‖φ.C‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [φ]
  have hD : ‖φ.D‖ = 3 := by simp [φ]
  have hCD : ‖φ.C‖ < ‖φ.D‖ := by rw [hC, hD]; norm_num
  have hC0 : φ.C ≠ 0 := by intro h; rw [h, norm_zero] at hC; norm_num at hC
  have hdet : φ.matrixFin.det = 44 / 5 := by
    rw [Matrix.det_fin_three, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
      show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, show (2 : Fin 3) = Fin.last 2 from rfl]
    simp only [LinearFractionalMap.matrixFin_castSucc_castSucc,
      LinearFractionalMap.matrixFin_castSucc_last, LinearFractionalMap.matrixFin_last_castSucc,
      LinearFractionalMap.matrixFin_last_last]
    simp [φ]; norm_num
  have hunit : IsUnit φ.matrix := by
    rw [← φ.isUnit_matrixFin_iff, Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero]
    norm_num
  have hs : φ.ellipsoidScale = 2 * Real.sqrt 2 / 3 := by
    rw [LinearFractionalMap.ellipsoidScale_def, hC, hD]
    have h8 : Real.sqrt (3 ^ 2 - 1 ^ 2) = 2 * Real.sqrt 2 := by
      have h1 : (3 : ℝ) ^ 2 - 1 ^ 2 = 2 ^ 2 * 2 := by norm_num
      rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h8]
  have hT : φ.ellipsoidStretch =
      Matrix.diagonal ![(1 : ℂ), ((2 * Real.sqrt 2 / 3 : ℝ) : ℂ)] := by
    rw [φ.ellipsoidStretch_eq_of_C_ne_zero hCD hC0, betaProj_def, hs, hC]
    refine matrix_fin2_eq ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        Matrix.diagonal_apply, φ, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        smul_eq_mul] <;>
      simp
  have hM : φ.ellipsoidCenterNum = WithLp.toLp 2 ![(4 : ℂ), 0] := by
    rw [LinearFractionalMap.ellipsoidCenterNum_def]
    ext i
    fin_cases i
    · simp [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat]; norm_num
    · simp [φ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hK : φ.ellipsoidLinearNum =
      Matrix.diagonal ![(-4 : ℂ), -((22 * Real.sqrt 2 / 5 : ℝ) : ℂ)] := by
    rw [LinearFractionalMap.ellipsoidLinearNum_def, hT]
    refine matrix_fin2_eq ?_ ?_ ?_ ?_
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Fin.sum_univ_two, φ, Matrix.diagonal_apply, Pi.star_apply, Matrix.cons_val_zero,
        Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul]
      simp; norm_num
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Fin.sum_univ_two, φ, Matrix.diagonal_apply, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, zero_ne_one,
        smul_eq_mul]
      simp
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Fin.sum_univ_two, φ, Matrix.diagonal_apply, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, one_ne_zero,
        smul_eq_mul]
      simp
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Fin.sum_univ_two, φ, Matrix.diagonal_apply, Pi.star_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul]
      push_cast; ring
  refine ⟨hunit, hC0, hCD, ?_, ?_⟩
  · intro i
    fin_cases i
    · change ‖φ.ellipsoidCenterNum‖ ^ 2 + ‖WithLp.toLp 2 (φ.ellipsoidLinearNum 0)‖ ^ 2 -
            2 * (inner ℂ φ.ellipsoidCenterNum (WithLp.toLp 2 (φ.ellipsoidLinearNum 0))).re ≤
            (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2 ∧
          ‖φ.ellipsoidCenterNum‖ ^ 2 + ‖WithLp.toLp 2 (φ.ellipsoidLinearNum 0)‖ ^ 2 +
            2 * (inner ℂ φ.ellipsoidCenterNum (WithLp.toLp 2 (φ.ellipsoidLinearNum 0))).re ≤
            (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2
      rw [hM, hK, hC, hD, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Matrix.diagonal]
      norm_num
    · change ‖φ.ellipsoidCenterNum‖ ^ 2 + ‖WithLp.toLp 2 (φ.ellipsoidLinearNum 1)‖ ^ 2 -
            2 * (inner ℂ φ.ellipsoidCenterNum (WithLp.toLp 2 (φ.ellipsoidLinearNum 1))).re ≤
            (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2 ∧
          ‖φ.ellipsoidCenterNum‖ ^ 2 + ‖WithLp.toLp 2 (φ.ellipsoidLinearNum 1)‖ ^ 2 +
            2 * (inner ℂ φ.ellipsoidCenterNum (WithLp.toLp 2 (φ.ellipsoidLinearNum 1))).re ≤
            (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2
      rw [hM, hK, hC, hD, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add, norm_neg,
        Complex.norm_of_nonneg (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 22)
          (Real.sqrt_nonneg 2)) (by norm_num : (0 : ℝ) ≤ 5)),
        inner_zero_left, inner_zero_right, mul_zero, Complex.zero_re, sub_zero,
        Complex.norm_ofNat]
      have hsq : (22 * Real.sqrt 2 / 5) ^ 2 = 968 / 25 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      constructor <;> linarith
  · intro hmap
    let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(5 / 7 : ℂ), (69 / 100 : ℂ)]
    have hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
      rw [mem_ball_zero_iff]
      have hsq : ‖z‖ ^ 2 = 483289 / 490000 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          norm_div, Complex.norm_ofNat]
        norm_num
      nlinarith [norm_nonneg z]
    have himg := mem_ball_zero_iff.mp (hmap hz)
    have hden : φ.denom z = (16 / 7 : ℂ) := by
      simp [φ, z, LinearFractionalMap.denom_apply, PiLp.inner_apply, Fin.sum_univ_two]
      norm_num
    have hf0 : φ.apply z 0 = (3 / 4 : ℂ) := by
      rw [LinearFractionalMap.apply_def, PiLp.smul_apply, hden]
      simp [φ, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hf1 : φ.apply z 1 = (5313 / 8000 : ℂ) := by
      rw [LinearFractionalMap.apply_def, PiLp.smul_apply, hden]
      simp [φ, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hnorm : ‖φ.apply z‖ ^ 2 = 64227969 / 64000000 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hf0, hf1]
      simp only [norm_div, Complex.norm_ofNat]
      norm_num
    nlinarith [norm_nonneg (φ.apply z)]

/-- **Erratum 6b (Section 6 Main Theorem, necessity failure in $n = 2$)**:
the invertible real LFM $\phi = (M + L \cdot) \circ \phi_\alpha$ with $\alpha = (1/2, 0)$,
$M = (3/4, 0)$, and $L = \begin{pmatrix} 0 & 1/4 \\ -1/2 & 0 \end{pmatrix}$ has $C = (-1/2, 0)
\ne 0$, $\|C\| = 1/2 < 1 = \|D\|$, and maps $\mathbb{B}^2$ into $\mathbb{B}^2$, yet its second
row violates the printed row inequality ($225 / 256 > 144 / 256$). -/
theorem errata_mainTheorem_necessity_counterexample :
    let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
    let φ : LinearFractionalMap 2 :=
      { A := Matrix.of ![![-(3 / 8 : ℂ), -(s3 / 8)], ![(1 / 2 : ℂ), 0]],
        B := WithLp.toLp 2 ![(3 / 4 : ℂ), -(1 / 4 : ℂ)],
        C := WithLp.toLp 2 ![-(1 / 2 : ℂ), 0],
        D := 1 }
    IsUnit φ.matrix ∧ φ.C ≠ 0 ∧ ‖φ.C‖ < ‖φ.D‖ ∧
      Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) ∧
      ∃ i : Fin 2,
        let r : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (φ.ellipsoidLinearNum i)
        (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2 <
          ‖φ.ellipsoidCenterNum‖ ^ 2 + ‖r‖ ^ 2 - 2 * (inner ℂ φ.ellipsoidCenterNum r).re := by
  intro s3 φ
  have hC : ‖φ.C‖ = 1 / 2 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_neg,
      norm_div, norm_one, Complex.norm_ofNat, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rw [Real.sqrt_sq (by norm_num)]
  have hD : ‖φ.D‖ = 1 := by simp [φ]
  have hCD : ‖φ.C‖ < ‖φ.D‖ := by rw [hC, hD]; norm_num
  have hC0 : φ.C ≠ 0 := by intro h; rw [h, norm_zero] at hC; norm_num at hC
  have hs : φ.ellipsoidScale = Real.sqrt 3 / 2 := by
    rw [LinearFractionalMap.ellipsoidScale_def, hC, hD]
    have h1 : (1 : ℝ) ^ 2 - (1 / 2) ^ 2 = 3 / 2 ^ 2 := by norm_num
    rw [h1, div_one, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hT : φ.ellipsoidStretch = Matrix.diagonal ![(1 : ℂ), s3 / 2] := by
    rw [φ.ellipsoidStretch_eq_of_C_ne_zero hCD hC0, betaProj_def, hs, hC]
    refine matrix_fin2_eq ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        Matrix.diagonal_apply, φ, s3, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        smul_eq_mul, Complex.star_def, map_neg, map_div₀, map_one, map_ofNat, map_zero] <;>
      (push_cast; ring)
  have hM : φ.ellipsoidCenterNum = WithLp.toLp 2 ![(9 / 16 : ℂ), 0] := by
    rw [LinearFractionalMap.ellipsoidCenterNum_def]
    ext i; fin_cases i <;> simp [φ] <;> ring
  have hK : φ.ellipsoidLinearNum =
      Matrix.of ![![(0 : ℂ), (3 / 16 : ℂ)], ![-(3 / 8 : ℂ), 0]] := by
    rw [LinearFractionalMap.ellipsoidLinearNum_def, hT]
    have hs3sq : s3 * s3 = 3 := by
      dsimp only [s3]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    refine matrix_fin2_eq ?_ ?_ ?_ ?_
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Fin.sum_univ_two, φ, Matrix.diagonal_apply, Matrix.of_apply, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
        ↓reduceIte, one_ne_zero, smul_eq_mul, Complex.star_def, map_neg, map_div₀, map_one,
        map_ofNat]
      ring
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Fin.sum_univ_two, φ, Matrix.diagonal_apply, Matrix.of_apply, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
        ↓reduceIte, zero_ne_one, smul_eq_mul, Complex.star_def, map_zero]
      linear_combination (1 / 16 : ℂ) * hs3sq
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Fin.sum_univ_two, φ, Matrix.diagonal_apply, Matrix.of_apply, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
        ↓reduceIte, one_ne_zero, smul_eq_mul, Complex.star_def, map_neg, map_div₀, map_one,
        map_ofNat]
      ring
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Fin.sum_univ_two, φ, Matrix.diagonal_apply, Matrix.of_apply, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
        ↓reduceIte, zero_ne_one, smul_eq_mul, Complex.star_def, map_zero]
      ring
  have hL_unit : IsUnit φ.ellipsoidLinear := by
    rw [LinearFractionalMap.ellipsoidLinear_def, hK, hC, hD]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
    simp [φ, isUnit_iff_ne_zero]; norm_num
  have hunit : IsUnit φ.matrix := (φ.isUnit_ellipsoidLinear_iff hCD).mp hL_unit
  refine ⟨hunit, hC0, hCD, ?_, 1, ?_⟩
  · rw [φ.selfMap_ball_iff_forall_closedBall hunit hCD, hM, hK, hC, hD]
    intro w hw
    have hw_sq : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 ≤ 1 := by
      have h : ‖w‖ ^ 2 = ∑ i : Fin 2, ‖w i‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
      rw [Fin.sum_univ_two] at h
      nlinarith [norm_nonneg w]
    have hnorm : ‖WithLp.toLp 2 ![(9 / 16 : ℂ), 0] +
        WithLp.toLp 2 (Matrix.of ![![(0 : ℂ), (3 / 16 : ℂ)], ![-(3 / 8 : ℂ), 0]] *ᵥ w.ofLp)‖ ^ 2 ≤
        (1 ^ 2 - (1 / 2 : ℝ) ^ 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add,
        add_zero, neg_mul]
      have htri : ‖(9 / 16 : ℂ) + (3 / 16 : ℂ) * w 1‖ ≤ 9 / 16 + 3 / 16 * ‖w 1‖ := by
        calc ‖(9 / 16 : ℂ) + (3 / 16 : ℂ) * w 1‖
            ≤ ‖(9 / 16 : ℂ)‖ + ‖(3 / 16 : ℂ) * w 1‖ := norm_add_le _ _
          _ = 9 / 16 + 3 / 16 * ‖w 1‖ := by
            rw [norm_mul, norm_div, norm_div, Complex.norm_ofNat, Complex.norm_ofNat,
              Complex.norm_ofNat]
      have h0 : ‖-((3 / 8 : ℂ) * w 0)‖ = 3 / 8 * ‖w 0‖ := by
        rw [norm_neg, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
      rw [h0, mul_pow]
      have htri_sq : ‖(9 / 16 : ℂ) + (3 / 16 : ℂ) * w 1‖ ^ 2 ≤
          (9 / 16 + 3 / 16 * ‖w 1‖) ^ 2 := by
        nlinarith [norm_nonneg ((9 / 16 : ℂ) + (3 / 16 : ℂ) * w 1), norm_nonneg (w 1)]
      nlinarith [sq_nonneg (1 - ‖w 1‖)]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(9 / 16 : ℂ), 0] +
      WithLp.toLp 2 (Matrix.of ![![(0 : ℂ), (3 / 16 : ℂ)], ![-(3 / 8 : ℂ), 0]] *ᵥ w.ofLp))]
  · dsimp only
    rw [hM, hK, hC, hD, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, norm_neg,
      norm_div, Complex.norm_ofNat, complex_inner_eq, map_zero, mul_zero, map_div₀, map_ofNat]
    norm_num

/-- **Erratum 7a (Section 6 linear case, sufficiency failure in $n = 1$)**:
$\phi(z) = z + 1$ satisfies $|B|^2 + |A_1|^2 - 2\Re\langle B, A_1\rangle = 0 \le 1$, yet maps
$1/2 \in \mathbb{B}^1$ to $3/2 \notin \mathbb{B}^1$. -/
theorem errata_linearCase_sufficiency_fin_one :
    let φ : LinearFractionalMap 1 := LinearFractionalMap.ofScalar 1 1 0 1
    IsUnit φ.matrix ∧ φ.C = 0 ∧ φ.D = 1 ∧
      (∀ i : Fin 1,
        let r : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (φ.A i)
        ‖φ.B‖ ^ 2 + ‖r‖ ^ 2 - 2 * (inner ℂ φ.B r).re ≤ 1) ∧
      ¬ Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro φ
  have hC0 : φ.C = 0 := by ext i; simp [φ, LinearFractionalMap.ofScalar_def]
  refine ⟨by rw [LinearFractionalMap.isUnit_matrix_ofScalar_iff]; norm_num, hC0, rfl, ?_, ?_⟩
  · intro i; fin_cases i
    dsimp only
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp [φ, LinearFractionalMap.ofScalar_def]
  · intro hmap
    let z : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![(1 / 2 : ℂ)]
    have hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 := by
      rw [mem_ball_zero_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
      simp only [z, Matrix.cons_val_fin_one, norm_div, norm_one, Complex.norm_ofNat]
      rw [Real.sqrt_sq (by norm_num)]; norm_num
    have himg := mem_ball_zero_iff.mp (hmap hz)
    have hval : φ.apply z 0 = (3 / 2 : ℂ) := by
      rw [LinearFractionalMap.apply_def, PiLp.smul_apply, LinearFractionalMap.denom_apply]
      simp [φ, z, LinearFractionalMap.ofScalar_def, PiLp.inner_apply]
      norm_num
    have hnorm : ‖φ.apply z‖ = 3 / 2 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, hval, norm_div, Complex.norm_ofNat,
        Complex.norm_ofNat, Real.sqrt_sq (by norm_num)]
    linarith

/-- **Erratum 7b (Section 6 linear case, sufficiency failure in $n = 2$ with $B = 0$)**:
the invertible symmetric linear map $A = \begin{pmatrix} 2/3 & 1/2 \\ 1/2 & 2/3 \end{pmatrix}$
has row norms $\sqrt{25/36} < 1$, yet maps $(2/3, 2/3) \in \mathbb{B}^2$ to $(7/9, 7/9) \notin
\mathbb{B}^2$. -/
theorem errata_linearCase_sufficiency_fin_two :
    let φ : LinearFractionalMap 2 :=
      { A := Matrix.of ![![(2 / 3 : ℂ), (1 / 2 : ℂ)], ![(1 / 2 : ℂ), (2 / 3 : ℂ)]],
        B := 0, C := 0, D := 1 }
    IsUnit φ.matrix ∧ φ.C = 0 ∧ φ.D = 1 ∧
      (∀ i : Fin 2,
        let r : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (φ.A i)
        ‖φ.B‖ ^ 2 + ‖r‖ ^ 2 - 2 * (inner ℂ φ.B r).re ≤ 1) ∧
      ¬ Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro φ
  have hunit : IsUnit φ.matrix := by
    have hA : IsUnit φ.A := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
      simp [φ, isUnit_iff_ne_zero]; norm_num
    rw [LinearFractionalMap.matrix_def, Matrix.isUnit_iff_isUnit_det]
    have hC0 : Matrix.replicateRow Unit (star φ.C.ofLp) = 0 := by ext i j; simp [φ]
    rw [hC0, Matrix.det_fromBlocks_zero₂₁]
    have hD1 : (Matrix.of (fun (_ : Unit) (_ : Unit) ↦ φ.D)).det = 1 := by
      rw [Matrix.det_unique]; rfl
    rw [hD1, mul_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hA
  refine ⟨hunit, rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · change ‖φ.B‖ ^ 2 + ‖WithLp.toLp 2 (φ.A 0)‖ ^ 2 -
          2 * (inner ℂ φ.B (WithLp.toLp 2 (φ.A 0))).re ≤ 1
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [φ]; norm_num
    · change ‖φ.B‖ ^ 2 + ‖WithLp.toLp 2 (φ.A 1)‖ ^ 2 -
          2 * (inner ℂ φ.B (WithLp.toLp 2 (φ.A 1))).re ≤ 1
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [φ]; norm_num
  · intro hmap
    let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(2 / 3 : ℂ), (2 / 3 : ℂ)]
    have hz : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
      rw [mem_ball_zero_iff]
      have hsq : ‖z‖ ^ 2 = 8 / 9 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          norm_div, Complex.norm_ofNat]
        norm_num
      nlinarith [norm_nonneg z]
    have himg := mem_ball_zero_iff.mp (hmap hz)
    have hf0 : φ.apply z 0 = (7 / 9 : ℂ) := by
      rw [LinearFractionalMap.apply_def, PiLp.smul_apply]
      simp [φ, z, LinearFractionalMap.denom_apply]
      norm_num
    have hf1 : φ.apply z 1 = (7 / 9 : ℂ) := by
      rw [LinearFractionalMap.apply_def, PiLp.smul_apply]
      simp [φ, z, LinearFractionalMap.denom_apply]
      norm_num
    have hnorm : ‖φ.apply z‖ ^ 2 = 98 / 81 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hf0, hf1]
      simp only [norm_div, Complex.norm_ofNat]
      norm_num
    nlinarith [norm_nonneg (φ.apply z)]

/-- **Erratum 7c (Section 6 linear case, necessity failure in $n = 2$)**:
the invertible affine map $\phi(z_1, z_2) = (z_2 / 4 + 3 / 4, -z_1 / 2)$ maps $\mathbb{B}^2$ into
$\mathbb{B}^2$, yet its second row gives $|B|^2 + |A_2|^2 - 2\Re\langle B, A_2\rangle = 25/16 > 1$.
-/
theorem errata_linearCase_necessity_fin_two :
    let φ : LinearFractionalMap 2 :=
      { A := Matrix.of ![![(0 : ℂ), (1 / 4 : ℂ)], ![-(1 / 2 : ℂ), 0]],
        B := WithLp.toLp 2 ![(3 / 4 : ℂ), 0], C := 0, D := 1 }
    IsUnit φ.matrix ∧ φ.C = 0 ∧ φ.D = 1 ∧
      Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) ∧
      ∃ i : Fin 2,
        let r : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (φ.A i)
        1 < ‖φ.B‖ ^ 2 + ‖r‖ ^ 2 - 2 * (inner ℂ φ.B r).re := by
  intro φ
  have hA : IsUnit φ.A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [φ, isUnit_iff_ne_zero]
  have hunit : IsUnit φ.matrix := by
    rw [LinearFractionalMap.matrix_def, Matrix.isUnit_iff_isUnit_det]
    have hC0 : Matrix.replicateRow Unit (star φ.C.ofLp) = 0 := by ext i j; simp [φ]
    rw [hC0, Matrix.det_fromBlocks_zero₂₁]
    have hD1 : (Matrix.of (fun (_ : Unit) (_ : Unit) ↦ φ.D)).det = 1 := by
      rw [Matrix.det_unique]; rfl
    rw [hD1, mul_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hA
  refine ⟨hunit, rfl, rfl, ?_, 1, ?_⟩
  · intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    have hw_sq : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 < 1 := by
      have h : ‖w‖ ^ 2 = ∑ i : Fin 2, ‖w i‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
      rw [Fin.sum_univ_two] at h
      nlinarith [norm_nonneg w]
    have hsq : ‖φ.apply w‖ ^ 2 < 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have h0 : φ.apply w 0 = (1 / 4 : ℂ) * w 1 + 3 / 4 := by
        rw [LinearFractionalMap.apply_def, PiLp.smul_apply]
        simp [φ, LinearFractionalMap.denom_apply, dotProduct, Fin.sum_univ_two]
      have h1 : φ.apply w 1 = -((1 / 2 : ℂ) * w 0) := by
        rw [LinearFractionalMap.apply_def, PiLp.smul_apply]
        simp [φ, LinearFractionalMap.denom_apply, dotProduct, Fin.sum_univ_two]
      rw [h0, h1]
      have htri : ‖(1 / 4 : ℂ) * w 1 + 3 / 4‖ ≤ 1 / 4 * ‖w 1‖ + 3 / 4 := by
        calc ‖(1 / 4 : ℂ) * w 1 + 3 / 4‖
            ≤ ‖(1 / 4 : ℂ) * w 1‖ + ‖(3 / 4 : ℂ)‖ := norm_add_le _ _
          _ = 1 / 4 * ‖w 1‖ + 3 / 4 := by
            rw [norm_mul, norm_div, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_ofNat]
      have hn1 : ‖-((1 / 2 : ℂ) * w 0)‖ = 1 / 2 * ‖w 0‖ := by
        rw [norm_neg, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      rw [hn1, mul_pow]
      have htri_sq : ‖(1 / 4 : ℂ) * w 1 + 3 / 4‖ ^ 2 ≤ (1 / 4 * ‖w 1‖ + 3 / 4) ^ 2 := by
        nlinarith [norm_nonneg ((1 / 4 : ℂ) * w 1 + 3 / 4), norm_nonneg (w 1)]
      nlinarith [sq_nonneg (1 - ‖w 1‖)]
    nlinarith [norm_nonneg (φ.apply w)]
  · dsimp only
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [φ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, norm_neg, norm_div, norm_one, Complex.norm_ofNat, complex_inner_eq, map_zero,
      mul_zero, map_div₀, map_ofNat]
    norm_num

/-- **Erratum 9 (Section 6 concluding remark, equality vs. absence of interior fixed points)**:
$\psi(z_1, z_2) = \bigl(\frac{-z_1 - 1}{-z_1 + 3}, \frac{2 z_2}{-z_1 + 3}\bigr)$ is an invertible
ball self-map with $C \ne 0$ and $\|C\| < \|D\|$ that achieves equality in both the printed row-0
criterion ($64 = 64$) and the repaired boundary-contact criterion ($\psi(1, 0) = (-1, 0) \in
\partial\mathbb{B}^2$), yet has the interior fixed point $(2 - \sqrt{5}, 0) \in \mathbb{B}^2$. -/
theorem errata_fixedPoint_remark_counterexample :
    let ψ : LinearFractionalMap 2 :=
      { A := Matrix.diagonal ![(-1 : ℂ), 2], B := WithLp.toLp 2 ![-1, 0],
        C := WithLp.toLp 2 ![-1, 0], D := 3 }
    IsUnit ψ.matrix ∧ ψ.C ≠ 0 ∧ ‖ψ.C‖ < ‖ψ.D‖ ∧
      Set.MapsTo ψ.apply (Metric.ball 0 1) (Metric.ball 0 1) ∧
      (let r0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (ψ.ellipsoidLinearNum 0)
       ‖ψ.ellipsoidCenterNum‖ ^ 2 + ‖r0‖ ^ 2 - 2 * (inner ℂ ψ.ellipsoidCenterNum r0).re =
         (‖ψ.D‖ ^ 2 - ‖ψ.C‖ ^ 2) ^ 2) ∧
      (∃ w : EuclideanSpace ℂ (Fin 2), ‖w‖ = 1 ∧
        ‖ψ.ellipsoidCenterNum + WithLp.toLp 2 (ψ.ellipsoidLinearNum *ᵥ w.ofLp)‖ =
          ‖ψ.D‖ ^ 2 - ‖ψ.C‖ ^ 2) ∧
      (∃ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1, ψ.apply z = z) := by
  intro ψ
  have hC : ‖ψ.C‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [ψ]
  have hD : ‖ψ.D‖ = 3 := by simp [ψ]
  have hCD : ‖ψ.C‖ < ‖ψ.D‖ := by rw [hC, hD]; norm_num
  have hC0 : ψ.C ≠ 0 := by intro h; rw [h, norm_zero] at hC; norm_num at hC
  have hdet : ψ.matrixFin.det = -8 := by
    rw [Matrix.det_fin_three, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
      show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, show (2 : Fin 3) = Fin.last 2 from rfl]
    simp only [LinearFractionalMap.matrixFin_castSucc_castSucc,
      LinearFractionalMap.matrixFin_castSucc_last, LinearFractionalMap.matrixFin_last_castSucc,
      LinearFractionalMap.matrixFin_last_last]
    simp [ψ]; norm_num
  have hunit : IsUnit ψ.matrix := by
    rw [← ψ.isUnit_matrixFin_iff, Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero]
    norm_num
  have hden : ∀ z : EuclideanSpace ℂ (Fin 2), ψ.denom z = -z 0 + 3 := fun z ↦ by
    simp [ψ, LinearFractionalMap.denom_apply, PiLp.inner_apply, Fin.sum_univ_two]
  have hfst : ∀ z : EuclideanSpace ℂ (Fin 2), ψ.apply z 0 = (-z 0 - 1) / (-z 0 + 3) := fun z ↦ by
    rw [LinearFractionalMap.apply_def, PiLp.smul_apply, hden, LinearFractionalMap.num_apply]
    simp only [ψ, PiLp.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal,
      Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, Matrix.cons_val_zero, smul_eq_mul,
      zero_mul, add_zero, div_eq_inv_mul]
    ring
  have hsnd : ∀ z : EuclideanSpace ℂ (Fin 2), ψ.apply z 1 = (2 * z 1) / (-z 0 + 3) := fun z ↦ by
    rw [LinearFractionalMap.apply_def, PiLp.smul_apply, hden]
    simp [ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]
  have hmap : Set.MapsTo ψ.apply (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    have hnorm_eq : ‖ψ.apply z‖ = ‖examplePhi.apply z‖ := by
      have hsq : ‖ψ.apply z‖ ^ 2 = ‖examplePhi.apply z‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two,
          hfst, hsnd, examplePhi_apply_fst, examplePhi_apply_snd]
        have hneg : (-z 0 - 1) / (-z 0 + 3) = -((z 0 + 1) / (-z 0 + 3)) := by ring
        rw [hneg, norm_neg]
      nlinarith [norm_nonneg (ψ.apply z), norm_nonneg (examplePhi.apply z)]
    rw [mem_ball_zero_iff, hnorm_eq]
    exact mem_ball_zero_iff.mp (examplePhi_mapsTo_ball hz)
  have hs : ψ.ellipsoidScale = 2 * Real.sqrt 2 / 3 := by
    rw [LinearFractionalMap.ellipsoidScale_def, hC, hD]
    have h8 : Real.sqrt (3 ^ 2 - 1 ^ 2) = 2 * Real.sqrt 2 := by
      have h1 : (3 : ℝ) ^ 2 - 1 ^ 2 = 2 ^ 2 * 2 := by norm_num
      rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h8]
  have hT : ψ.ellipsoidStretch =
      Matrix.diagonal ![(1 : ℂ), ((2 * Real.sqrt 2 / 3 : ℝ) : ℂ)] := by
    rw [ψ.ellipsoidStretch_eq_of_C_ne_zero hCD hC0, betaProj_def, hs, hC]
    refine matrix_fin2_eq ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        Matrix.diagonal_apply, ψ, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        smul_eq_mul] <;>
      simp
  have hM : ψ.ellipsoidCenterNum = WithLp.toLp 2 ![(-4 : ℂ), 0] := by
    rw [LinearFractionalMap.ellipsoidCenterNum_def]
    ext i
    fin_cases i
    · simp [ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat]; norm_num
    · simp [ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hK : ψ.ellipsoidLinearNum =
      Matrix.diagonal ![(4 : ℂ), -((4 * Real.sqrt 2 : ℝ) : ℂ)] := by
    rw [LinearFractionalMap.ellipsoidLinearNum_def, hT]
    refine matrix_fin2_eq ?_ ?_ ?_ ?_
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Fin.sum_univ_two, ψ, Matrix.diagonal_apply, Pi.star_apply, Matrix.cons_val_zero,
        Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul]
      simp; norm_num
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Fin.sum_univ_two, ψ, Matrix.diagonal_apply, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, zero_ne_one,
        smul_eq_mul]
      simp
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Fin.sum_univ_two, ψ, Matrix.diagonal_apply, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, one_ne_zero,
        smul_eq_mul]
      simp
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Fin.sum_univ_two, ψ, Matrix.diagonal_apply, Pi.star_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul]
      push_cast; ring
  refine ⟨hunit, hC0, hCD, hmap, ?_, ?_, ?_⟩
  · dsimp only
    rw [hM, hK, hC, hD, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Matrix.diagonal]; norm_num
  · refine ⟨WithLp.toLp 2 ![(-1 : ℂ), 0], ?_, ?_⟩
    · rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp
    · rw [hM, hK, hC, hD, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_ne_one, one_ne_zero, mul_neg, mul_one, mul_zero, add_zero,
        neg_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      have h8 : (-4 : ℂ) + -4 = -8 := by ring
      rw [h8, norm_neg, Complex.norm_ofNat, Real.sqrt_sq (by norm_num)]
      norm_num
  · let r : ℝ := 2 - Real.sqrt 5
    let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(r : ℂ), 0]
    have h5_gt : 2 < Real.sqrt 5 := by
      have : (2 : ℝ) ^ 2 < 5 := by norm_num
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using Real.sqrt_lt_sqrt (by norm_num) this
    have h5_lt : Real.sqrt 5 < 3 := by
      have : (5 : ℝ) < 3 ^ 2 := by norm_num
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using Real.sqrt_lt_sqrt (by norm_num) this
    refine ⟨z, ?_, ?_⟩
    · rw [mem_ball_zero_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Complex.norm_real,
        Real.norm_eq_abs]
      rw [Real.sqrt_sq (abs_nonneg r), abs_of_neg (by dsimp [r]; linarith)]
      dsimp [r]; linarith
    · ext i
      fin_cases i
      · dsimp; rw [hfst]
        have hden_ne : -((r : ℂ)) + 3 ≠ 0 := by
          intro h
          have hre := congrArg Complex.re h
          simp [r] at hre
          linarith
        change (-(r : ℂ) - 1) / (-(r : ℂ) + 3) = (r : ℂ)
        rw [div_eq_iff hden_ne]
        have hr_eq : r * (-r + 3) = -r - 1 := by
          dsimp only [r]
          have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
          nlinarith
        have hC_eq : ((r * (-r + 3) : ℝ) : ℂ) = ((-r - 1 : ℝ) : ℂ) := congrArg _ hr_eq
        simpa [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg]
          using hC_eq.symm
      · dsimp; rw [hsnd]; simp [z]

end ErrataCounterexamples

/-! ### Standing-Hypothesis Non-Vacuity and Universal Refutations of Section 6 Claims -/

section Refutations

/-- **Standing-hypothesis non-vacuity**: all standing and local assumptions of the paper hold
simultaneously on genuine non-degenerate two-dimensional (`1 < 2`) linear fractional maps, both in
the non-linear regime ($C \ne 0$, $\|C\| < \|D\|$, `examplePhi`) and in the linear regime ($C = 0$,
$D = 1$, invertible non-diagonal affine self-map of $\mathbb{B}^2$). -/
theorem standing_hypotheses_nonvacuous :
    (∃ φ : LinearFractionalMap 2,
      IsUnit φ.matrix ∧ φ.C ≠ 0 ∧ ‖φ.C‖ < ‖φ.D‖ ∧
        Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1 ⊆ φ.domain ∧
        Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1)) ∧
    (∃ ψ : LinearFractionalMap 2,
      IsUnit ψ.matrix ∧ ψ.C = 0 ∧ ψ.D = 1 ∧
        Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1 ⊆ ψ.domain ∧
        Set.MapsTo ψ.apply (Metric.ball 0 1) (Metric.ball 0 1)) := by
  refine ⟨⟨examplePhi, isUnit_examplePhi_matrix, ?_, ?_,
      examplePhi_closedBall_subset_domain, examplePhi_mapsTo_ball⟩, ?_⟩
  · intro h0
    have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
    rw [examplePhi_def] at this
    simp at this
  · rw [examplePhi_norm_C, examplePhi_norm_D]; norm_num
  · obtain ⟨hunit, hC0, hD1, hmap, -⟩ := errata_linearCase_necessity_fin_two
    exact ⟨_, hunit, hC0, hD1,
      LinearFractionalMap.closedBall_subset_domain_of_mapsTo_ball hunit hmap, hmap⟩

/-- **Refutation of the printed Section 6 Main Theorem (`main.tex`, lines 360–376)**: under all
standing and local hypotheses (`1 < n`, `IsUnit φ.matrix`, `φ.C ≠ 0`, `‖φ.C‖ < ‖φ.D‖`), the
printed row-wise characterization with $B D - A C$, $B C^* - A \overline{D} T_\phi$, and
$-2\mathrm{Re}\langle \cdot, \cdot \rangle$ is false (here even on real data in dimension $n = 2$,
where all inner products are real). -/
theorem section6_mainTheorem_printed_false :
    ¬ ∀ (n : ℕ), 1 < n → ∀ (φ : LinearFractionalMap n),
      IsUnit φ.matrix → φ.C ≠ 0 → ‖φ.C‖ < ‖φ.D‖ →
        let Mprint : EuclideanSpace ℂ (Fin n) :=
          φ.D • φ.B - WithLp.toLp 2 (φ.A *ᵥ φ.C.ofLp)
        let Kprint : Matrix (Fin n) (Fin n) ℂ :=
          Matrix.vecMulVec φ.B.ofLp (star φ.C.ofLp) -
            (starRingEnd ℂ φ.D) • (φ.A * φ.ellipsoidStretch)
        (Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) ↔
          ∀ i : Fin n,
            let r : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Kprint i)
            ‖Mprint‖ ^ 2 + ‖r‖ ^ 2 - 2 * (inner ℂ Mprint r).re ≤
              (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2) := by
  intro h
  obtain ⟨hunit, hC0, hCD, hrows, hnotmap⟩ := errata_mainTheorem_sufficiency_counterexample
  let φ : LinearFractionalMap 2 :=
    { A := Matrix.diagonal ![(1 : ℂ), (11 / 5 : ℂ)], B := WithLp.toLp 2 ![1, 0],
      C := WithLp.toLp 2 ![-1, 0], D := 3 }
  have hD_conj : starRingEnd ℂ φ.D = φ.D := by simp [φ, map_ofNat]
  have hM_eq : φ.D • φ.B - WithLp.toLp 2 (φ.A *ᵥ φ.C.ofLp) = φ.ellipsoidCenterNum := by
    rw [LinearFractionalMap.ellipsoidCenterNum_def, hD_conj]
  have hK_eq : Matrix.vecMulVec φ.B.ofLp (star φ.C.ofLp) -
      (starRingEnd ℂ φ.D) • (φ.A * φ.ellipsoidStretch) = φ.ellipsoidLinearNum := by
    rw [LinearFractionalMap.ellipsoidLinearNum_def, hD_conj]
  have hspec := h 2 (by norm_num) φ hunit hC0 hCD
  dsimp only at hspec
  rw [hM_eq, hK_eq] at hspec
  exact hnotmap (hspec.mpr fun i ↦ (hrows i).1)

/-- **Refutation of the row-wise Section 6 Main Theorem after conjugation and sign repairs**:
fixing $B \overline{D} - A C$ and $B C^* - A D T_\phi$, the row-wise equivalence with
$+2\mathrm{Re}\langle \cdot, \cdot \rangle$ fails in sufficiency for $n = 2$, and the
$-2\mathrm{Re}$ necessity implication also fails for $n = 2$ (both on real LFMs satisfying all
standing hypotheses). -/
theorem section6_mainTheorem_rowwise_false :
    (¬ ∀ (n : ℕ), 1 < n → ∀ (φ : LinearFractionalMap n),
      IsUnit φ.matrix → φ.C ≠ 0 → ‖φ.C‖ < ‖φ.D‖ →
        (Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) ↔
          ∀ i : Fin n,
            let r : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (φ.ellipsoidLinearNum i)
            ‖φ.ellipsoidCenterNum‖ ^ 2 + ‖r‖ ^ 2 +
              2 * (inner ℂ φ.ellipsoidCenterNum r).re ≤ (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2)) ∧
    (¬ ∀ (n : ℕ), 1 < n → ∀ (φ : LinearFractionalMap n),
      IsUnit φ.matrix → φ.C ≠ 0 → ‖φ.C‖ < ‖φ.D‖ →
        ((∀ i : Fin n,
            let r : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (φ.ellipsoidLinearNum i)
            ‖φ.ellipsoidCenterNum‖ ^ 2 + ‖r‖ ^ 2 +
              2 * (inner ℂ φ.ellipsoidCenterNum r).re ≤ (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2) →
          Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1))) ∧
    (¬ ∀ (n : ℕ), 1 < n → ∀ (φ : LinearFractionalMap n),
      IsUnit φ.matrix → φ.C ≠ 0 → ‖φ.C‖ < ‖φ.D‖ →
        (Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) →
          ∀ i : Fin n,
            let r : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (φ.ellipsoidLinearNum i)
            ‖φ.ellipsoidCenterNum‖ ^ 2 + ‖r‖ ^ 2 -
              2 * (inner ℂ φ.ellipsoidCenterNum r).re ≤ (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨hunit, hC0, hCD, hrows, hnotmap⟩ := errata_mainTheorem_sufficiency_counterexample
    exact hnotmap ((h 2 (by norm_num) _ hunit hC0 hCD).mpr fun i ↦ (hrows i).2)
  · intro h
    obtain ⟨hunit, hC0, hCD, hrows, hnotmap⟩ := errata_mainTheorem_sufficiency_counterexample
    exact hnotmap (h 2 (by norm_num) _ hunit hC0 hCD fun i ↦ (hrows i).2)
  · intro h
    obtain ⟨hunit, hC0, hCD, hmap, i, hi⟩ := errata_mainTheorem_necessity_counterexample
    exact (not_le_of_gt hi) (h 2 (by norm_num) _ hunit hC0 hCD hmap i)

/-- **Refutation of the printed Section 6 Linear Case (`main.tex`, lines 439–443)**: under all
standing assumptions (`1 < n`, `IsUnit φ.matrix`, `φ.C = 0`, `φ.D = 1`), the printed row-wise
criterion $|B|^2 + |A_i|^2 - 2\mathrm{Re}\langle B, A_i\rangle \le 1$ fails (even on real data,
and even for $B = 0$ where $+2\mathrm{Re}$ and $-2\mathrm{Re}$ coincide), and its necessity also
fails in $n = 2$. -/
theorem section6_linearCase_printed_false :
    (¬ ∀ (n : ℕ), 1 < n → ∀ (φ : LinearFractionalMap n),
      IsUnit φ.matrix → φ.C = 0 → φ.D = 1 →
        (Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) ↔
          ∀ i : Fin n,
            let r : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (φ.A i)
            ‖φ.B‖ ^ 2 + ‖r‖ ^ 2 - 2 * (inner ℂ φ.B r).re ≤ 1)) ∧
    (¬ ∀ (n : ℕ), 1 < n → ∀ (φ : LinearFractionalMap n),
      IsUnit φ.matrix → φ.C = 0 → φ.D = 1 →
        ((∀ i : Fin n,
            let r : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (φ.A i)
            ‖φ.B‖ ^ 2 + ‖r‖ ^ 2 + 2 * (inner ℂ φ.B r).re ≤ 1) →
          Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1))) ∧
    (¬ ∀ (n : ℕ), 1 < n → ∀ (φ : LinearFractionalMap n),
      IsUnit φ.matrix → φ.C = 0 → φ.D = 1 →
        (Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) →
          ∀ i : Fin n,
            let r : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (φ.A i)
            ‖φ.B‖ ^ 2 + ‖r‖ ^ 2 - 2 * (inner ℂ φ.B r).re ≤ 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨hunit, hC0, hD1, hrows, hnotmap⟩ := errata_linearCase_sufficiency_fin_two
    exact hnotmap ((h 2 (by norm_num) _ hunit hC0 hD1).mpr hrows)
  · intro h
    obtain ⟨hunit, hC0, hD1, hrows, hnotmap⟩ := errata_linearCase_sufficiency_fin_two
    refine hnotmap (h 2 (by norm_num) _ hunit hC0 hD1 fun i ↦ ?_)
    have hrow := hrows i
    simpa [inner_zero_left] using hrow
  · intro h
    obtain ⟨hunit, hC0, hD1, hmap, i, hi⟩ := errata_linearCase_necessity_fin_two
    exact (not_le_of_gt hi) (h 2 (by norm_num) _ hunit hC0 hD1 hmap i)

/-- **Refutation of the Section 6 Concluding Remark (`main.tex`, line 482)**: under all standing
and local hypotheses (`1 < n`, `IsUnit φ.matrix`, `φ.C ≠ 0`, `‖φ.C‖ < ‖φ.D‖`, and
`Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1)`), attaining equality in either the
printed row-wise criterion or the repaired boundary-contact criterion does not preclude an interior
fixed point in $\mathbb{B}^n$. -/
theorem section6_fixedPoint_remark_false :
    (¬ ∀ (n : ℕ), 1 < n → ∀ (φ : LinearFractionalMap n),
      IsUnit φ.matrix → φ.C ≠ 0 → ‖φ.C‖ < ‖φ.D‖ →
        Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) →
          ((∃ i : Fin n,
              let r : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (φ.ellipsoidLinearNum i)
              ‖φ.ellipsoidCenterNum‖ ^ 2 + ‖r‖ ^ 2 -
                2 * (inner ℂ φ.ellipsoidCenterNum r).re = (‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ^ 2) ↔
            (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, φ.apply z ≠ z))) ∧
    (¬ ∀ (n : ℕ), 1 < n → ∀ (φ : LinearFractionalMap n),
      IsUnit φ.matrix → φ.C ≠ 0 → ‖φ.C‖ < ‖φ.D‖ →
        Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1) →
          ((∃ w : EuclideanSpace ℂ (Fin n), ‖w‖ = 1 ∧
              ‖φ.ellipsoidCenterNum + WithLp.toLp 2 (φ.ellipsoidLinearNum *ᵥ w.ofLp)‖ =
                ‖φ.D‖ ^ 2 - ‖φ.C‖ ^ 2) ↔
            (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, φ.apply z ≠ z))) := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨hunit, hC0, hCD, hmap, hrow, _, z, hz, hfix⟩ :=
      errata_fixedPoint_remark_counterexample
    exact (h 2 (by norm_num) _ hunit hC0 hCD hmap).mp ⟨0, hrow⟩ z hz hfix
  · intro h
    obtain ⟨hunit, hC0, hCD, hmap, _, hbd, z, hz, hfix⟩ :=
      errata_fixedPoint_remark_counterexample
    exact (h 2 (by norm_num) _ hunit hC0 hCD hmap).mp hbd z hz hfix

end Refutations

end

end Papers.arxiv_2310_00787
