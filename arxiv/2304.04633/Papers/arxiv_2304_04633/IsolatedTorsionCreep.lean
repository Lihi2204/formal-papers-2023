module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, C. Rodriguez, "Special
   Cosserat rods with rate-dependent evolving natural configurations", arXiv:2304.04633 (v1),
   https://arxiv.org/abs/2304.04633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04633.IsolatedTorsion

/-!
# Isolated Torsion: Creep Response (Section 5.3)

This module formalizes Section 5.3 (`eq:5.25`–`eq:5.38`) of Rajagopal and Rodriguez
(`arXiv:2304.04633v1`):

* **$2 \times 2$ linear ODE system for $\mu > 0$ (`eq:5.25`–`eq:5.27`)**: system matrix
  $\mathbf{A}$, determinant $\det\mathbf{A} = \frac{\alpha\alpha_d}{\mu\mu_d} > 0$, discriminant
  $\delta(\alpha_d, \mu_d, \alpha, \mu) =
  |\det(\mathbf{A} - \frac{1}{2}(\mathrm{tr}\,\mathbf{A})\mathbf{I})|^{1/2} <
  \frac{\alpha}{2\mu} + \frac{\alpha + \alpha_d}{2\mu_d}$,
  and explicit closed-form matrix exponential $e^{-t\mathbf{A}}$ via traceless hyperbolic
  decomposition.
* **Duhamel and step-torsion creep (`eq:5.28`–`eq:5.31`)**: Duhamel ODE verification, asymptotic
  decay $\lim_{t \to \infty} e^{-t\mathbf{A}}\mathbf{a} = \mathbf{0}$, step-torsion response
  $(u(t), u_d(t))^T = (\mathbf{I} - e^{-t\mathbf{A}})\mathbf{A}^{-1}(m_0/\mu, 0)^T$ as the
  pointwise limit of regularized step histories, and solid-like creep asymptotics
  $u(\infty) = \frac{\alpha + \alpha_d}{\alpha\alpha_d} m_0$ and
  $u_d(\infty) = \frac{1}{\alpha_d} m_0$.
* **Zero-viscosity creep (`eq:5.32`–`eq:5.38`)**: Duhamel solution for $\mu = 0$, step-torsion
  response $u(t) = \frac{1}{\alpha} m_0 + \frac{1}{\alpha_d}(1 - e^{-(\alpha_d/\mu_d)t})m_0$,
  strict monotonicity for $m_0 > 0$, and agreement of asymptotic limits with $\mu > 0$.

## Formalization Notes

* In `eq:5.27`, the hyperbolic sine term of $e^{-t\mathbf{A}}$ omits the normalizing factor
  $1/\delta(\alpha_d, \mu_d, \alpha, \mu)$ needed for $\frac{d}{dt}e^{-t\mathbf{A}}|_{t=0} =
  -\mathbf{A}$; `creepMatrixExpFormula` includes $1/\delta$.
* In `eq:5.35` ($\mu = 0$), the formula for $u(t)$ writes $m(t) + \frac{\alpha}{\mu_d} \int_0^t
  e^{-\alpha_d\mu_d(t-\tau)} m(\tau)\,d\tau$ instead of $\frac{1}{\alpha} m(t) + \frac{1}{\mu_d}
  \int_0^t e^{-\frac{\alpha_d}{\mu_d}(t-\tau)} m(\tau)\,d\tau$ (which yields the paper's own
  step response `eq:5.37`). See `Papers/arxiv_2304_04633/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2304_04633

open Matrix Filter Topology MeasureTheory intervalIntegral

/-! ### Quasi-static motion: creep (Section 5.3) -/

/-- Equation `(5.25)`: the `2 × 2` system matrix `A` governing `(u(t), u_d(t))ᵀ` for `μ > 0`. -/
noncomputable def creepMatrix (α αd μd μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![α / μ, -α / μ],
    ![-α / μd, (α + αd) / μd]]

/-- Determinant `det A = (α α_d) / (μ μ_d) > 0` (line `1299`). -/
theorem det_creepMatrix (α αd μd μ : ℝ) :
    (creepMatrix α αd μd μ).det = (α * αd) / (μ * μd) := by
  rw [Matrix.det_fin_two]
  simp [creepMatrix]
  ring

lemma det_creepMatrix_pos {α αd μd μ : ℝ}
    (hα : 0 < α) (hαd : 0 < αd) (hμd : 0 < μd) (hμ : 0 < μ) :
    0 < (creepMatrix α αd μd μ).det := by
  rw [det_creepMatrix]
  positivity

/-- Steady-state solution `A⁻¹ (m₀/μ, 0)ᵀ = (((α + α_d)/(α α_d)) m₀, (1/α_d) m₀)ᵀ` (`eq:5.31`). -/
theorem creepMatrix_inv_mulVec_steady {α αd μd μ : ℝ}
    (hα : 0 < α) (hαd : 0 < αd) (hμd : 0 < μd) (hμ : 0 < μ) (m₀ : ℝ) :
    (creepMatrix α αd μd μ)⁻¹ *ᵥ ![m₀ / μ, 0] =
      ![((α + αd) / (α * αd)) * m₀, (1 / αd) * m₀] := by
  have hmul : creepMatrix α αd μd μ *ᵥ ![((α + αd) / (α * αd)) * m₀, (1 / αd) * m₀] =
      ![m₀ / μ, 0] := by
    ext i
    fin_cases i <;> simp [creepMatrix, Matrix.mulVec, dotProduct]
    · field_simp [hα.ne', hαd.ne', hμ.ne']
      ring
    · field_simp [hα.ne', hαd.ne', hμd.ne']
      ring
  have hdet : IsUnit (creepMatrix α αd μd μ).det :=
    IsUnit.mk0 _ (det_creepMatrix_pos hα hαd hμd hμ).ne'
  rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Equation `(5.26)`: discriminant parameter `δ(α_d, μ_d, α, μ)`. -/
noncomputable def creepDelta (α αd μd μ : ℝ) : ℝ :=
  Real.sqrt (((α / (2 * μ) - (α + αd) / (2 * μd)) ^ 2) + α ^ 2 / (μ * μd))

lemma creepDelta_sq (α αd μd μ : ℝ) (hμd : 0 < μd) (hμ : 0 < μ) :
    (creepDelta α αd μd μ) ^ 2 =
      (α / (2 * μ) - (α + αd) / (2 * μd)) ^ 2 + α ^ 2 / (μ * μd) :=
  Real.sq_sqrt (by positivity)

/-- Equation `(5.26)` first equality: `δ = |det(A - (1/2)(tr A) I)|^{1/2}`. -/
theorem creepDelta_eq_det_traceless {α αd μd μ : ℝ} (hμd : 0 < μd) (hμ : 0 < μ) :
    creepDelta α αd μd μ =
      Real.sqrt (|(creepMatrix α αd μd μ -
        ((1 / 2 : ℝ) * Matrix.trace (creepMatrix α αd μd μ)) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ)).det|) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    creepMatrix α αd μd μ -
      ((1 / 2 : ℝ) * Matrix.trace (creepMatrix α αd μd μ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)
  change creepDelta α αd μd μ = Real.sqrt (|B.det|)
  unfold creepDelta
  congr 1
  rw [Matrix.det_fin_two]
  have hB00 : B 0 0 = α / μ - (1 / 2) * (α / μ + (α + αd) / μd) := by
    change creepMatrix α αd μd μ 0 0 -
      ((1 / 2 : ℝ) * Matrix.trace (creepMatrix α αd μd μ)) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = _
    rw [Matrix.trace_fin_two]
    simp [creepMatrix]
  have hB01 : B 0 1 = -α / μ := by
    change creepMatrix α αd μd μ 0 1 -
      ((1 / 2 : ℝ) * Matrix.trace (creepMatrix α αd μd μ)) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = _
    simp [creepMatrix]
  have hB10 : B 1 0 = -α / μd := by
    change creepMatrix α αd μd μ 1 0 -
      ((1 / 2 : ℝ) * Matrix.trace (creepMatrix α αd μd μ)) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = _
    simp [creepMatrix]
  have hB11 : B 1 1 = (α + αd) / μd - (1 / 2) * (α / μ + (α + αd) / μd) := by
    change creepMatrix α αd μd μ 1 1 -
      ((1 / 2 : ℝ) * Matrix.trace (creepMatrix α αd μd μ)) *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = _
    rw [Matrix.trace_fin_two]
    simp [creepMatrix]
  rw [hB00, hB01, hB10, hB11]
  have hnonneg : 0 ≤ (α / (2 * μ) - (α + αd) / (2 * μd)) ^ 2 + α ^ 2 / (μ * μd) := by
    positivity
  have hdet_eq :
      (α / μ - 1 / 2 * (α / μ + (α + αd) / μd)) *
        ((α + αd) / μd - 1 / 2 * (α / μ + (α + αd) / μd)) -
      -α / μ * (-α / μd) =
      -((α / (2 * μ) - (α + αd) / (2 * μd)) ^ 2 + α ^ 2 / (μ * μd)) := by
    field_simp [hμ.ne', hμd.ne']
    ring
  rw [hdet_eq, abs_neg, abs_of_nonneg hnonneg]

theorem creepDelta_pos {α αd μd μ : ℝ}
    (hα : 0 < α) (hμd : 0 < μd) (hμ : 0 < μ) :
    0 < creepDelta α αd μd μ := by
  unfold creepDelta
  exact Real.sqrt_pos.mpr (by positivity)

/-- Line `1342`: `α/(2μ) + (α + α_d)/(2μ_d) > δ(α_d, μ_d, α, μ)` for positive parameters. -/
theorem creepTraceHalf_gt_creepDelta {α αd μd μ : ℝ}
    (hα : 0 < α) (hαd : 0 < αd) (hμd : 0 < μd) (hμ : 0 < μ) :
    creepDelta α αd μd μ < α / (2 * μ) + (α + αd) / (2 * μd) := by
  have hsum_pos : 0 < α / (2 * μ) + (α + αd) / (2 * μd) := by positivity
  have hsq_lt : (creepDelta α αd μd μ) ^ 2 < (α / (2 * μ) + (α + αd) / (2 * μd)) ^ 2 := by
    rw [creepDelta_sq α αd μd μ hμd hμ]
    have hdiff :
        (α / (2 * μ) + (α + αd) / (2 * μd)) ^ 2 -
          ((α / (2 * μ) - (α + αd) / (2 * μd)) ^ 2 + α ^ 2 / (μ * μd)) =
        (α * αd) / (μ * μd) := by
      field_simp [hμ.ne', hμd.ne']
      ring
    have hpos : 0 < (α * αd) / (μ * μd) := by positivity
    linarith
  have hdel_pos : 0 < creepDelta α αd μd μ := creepDelta_pos (αd := αd) hα hμd hμ
  nlinarith

/-- The traceless `2 × 2` matrix `B = A - (1/2)(tr A) I` appearing in `eq:5.27`. -/
noncomputable def creepTracelessMat (α αd μd μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![α / (2 * μ) - (α + αd) / (2 * μd), -α / μ],
    ![-α / μd, (α + αd) / (2 * μd) - α / (2 * μ)]]

lemma creepTracelessMat_def (α αd μd μ : ℝ) :
    creepTracelessMat α αd μd μ =
      ![![α / (2 * μ) - (α + αd) / (2 * μd), -α / μ],
        ![-α / μd, (α + αd) / (2 * μd) - α / (2 * μ)]] := rfl

private lemma fin2_matrix_eq (M N : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext ⟨_ | _ | _, hi⟩ ⟨_ | _ | _, hj⟩
  · exact h00
  · exact h01
  · omega
  · exact h10
  · exact h11
  · omega
  · omega
  · omega
  · omega

lemma creepMatrix_eq_trace_add_traceless (α αd μd μ : ℝ) :
    creepMatrix α αd μd μ =
      (α / (2 * μ) + (α + αd) / (2 * μd)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        creepTracelessMat α αd μd μ := by
  refine fin2_matrix_eq _ _ ?_ ?_ ?_ ?_
  · change α / μ = (α / (2 * μ) + (α + αd) / (2 * μd)) * 1 +
      (α / (2 * μ) - (α + αd) / (2 * μd)); ring
  · change -α / μ = (α / (2 * μ) + (α + αd) / (2 * μd)) * 0 + (-α / μ); ring
  · change -α / μd = (α / (2 * μ) + (α + αd) / (2 * μd)) * 0 + (-α / μd); ring
  · change (α + αd) / μd = (α / (2 * μ) + (α + αd) / (2 * μd)) * 1 +
      ((α + αd) / (2 * μd) - α / (2 * μ)); ring

lemma creepTracelessMat_sq {α αd μd μ : ℝ} (hμd : 0 < μd) (hμ : 0 < μ) :
    creepTracelessMat α αd μd μ * creepTracelessMat α αd μd μ =
      ((creepDelta α αd μd μ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [creepDelta_sq α αd μd μ hμd hμ]
  refine fin2_matrix_eq _ _ ?_ ?_ ?_ ?_
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [creepTracelessMat, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one]
    field_simp [hμ.ne', hμd.ne']
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [creepTracelessMat, Matrix.smul_apply, Matrix.one_apply_ne, ne_eq, zero_ne_one,
      not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [creepTracelessMat, Matrix.smul_apply, Matrix.one_apply_ne, ne_eq, one_ne_zero,
      not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero]
    ring
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [creepTracelessMat, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one]
    field_simp [hμ.ne', hμd.ne']
    ring

/-- Equation `(5.27)` (with the normalizing factor `1 / δ` on the hyperbolic sine term):
closed-form expression for `e^{-t A}`. -/
noncomputable def creepMatrixExpFormula (α αd μd μ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let lam := α / (2 * μ) + (α + αd) / (2 * μd)
  let del := creepDelta α αd μd μ
  Real.exp (-lam * t) •
    (Real.cosh (del * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (Real.sinh (del * t) / del) • creepTracelessMat α αd μd μ)

lemma creepMatrixExpFormula_def (α αd μd μ t : ℝ) :
    creepMatrixExpFormula α αd μd μ t =
      Real.exp (-(α / (2 * μ) + (α + αd) / (2 * μd)) * t) •
        (Real.cosh (creepDelta α αd μd μ * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          (Real.sinh (creepDelta α αd μd μ * t) / creepDelta α αd μd μ) •
            creepTracelessMat α αd μd μ) := rfl

/-- Equation `(5.27)`: `NormedSpace.exp (-t • A) = creepMatrixExpFormula α αd μd μ t` for all
`t ∈ ℝ` and `α, α_d, μ_d, μ > 0`. -/
theorem exp_neg_smul_creepMatrix_eq {α αd μd μ : ℝ}
    (hα : 0 < α) (hμd : 0 < μd) (hμ : 0 < μ) (t : ℝ) :
    NormedSpace.exp (-t • creepMatrix α αd μd μ) = creepMatrixExpFormula α αd μd μ t := by
  let A := creepMatrix α αd μd μ
  let lam := α / (2 * μ) + (α + αd) / (2 * μd)
  let del := creepDelta α αd μd μ
  let b := α / (2 * μ) - (α + αd) / (2 * μd)
  let c := -α / μ
  let d := -α / μd
  have hdel0 : del ≠ 0 := (creepDelta_pos hα hμd hμ).ne'
  have hc0 : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hα.ne') hμ.ne'
  have hdel_sq : del ^ 2 = b ^ 2 + c * d := by
    rw [creepDelta_sq α αd μd μ hμd hμ]
    dsimp only [b, c, d]
    field_simp [hμ.ne', hμd.ne']
  let P : Matrix (Fin 2) (Fin 2) ℝ := ![![c, c], ![del - b, -del - b]]
  have hP_det : P.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdet_eq : c * (-del - b) - c * (del - b) = -2 * c * del := by ring
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hc0) hdel0
  have hP_det_unit : IsUnit P.det := IsUnit.mk0 _ hP_det
  have hP_unit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr hP_det_unit
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal ![-(lam + del) * t, -(lam - del) * t]
  have hD00 : D 0 0 = -(lam + del) * t := by simp [D]
  have hD01 : D 0 1 = 0 := by simp [D]
  have hD10 : D 1 0 = 0 := by simp [D]
  have hD11 : D 1 1 = -(lam - del) * t := by simp [D]
  have hAP : (-t • A) * P = P * D := by
    refine fin2_matrix_eq _ _ ?_ ?_ ?_ ?_
    · rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      simp only [A, P, creepMatrix, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, hD00, hD10]
      dsimp only [lam, b, c, d]
      field_simp [hμ.ne', hμd.ne']
      ring
    · rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      simp only [A, P, creepMatrix, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, hD01, hD11]
      dsimp only [lam, b, c, d]
      field_simp [hμ.ne', hμd.ne']
      ring
    · rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      simp only [A, P, creepMatrix, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, hD00, hD10]
      dsimp only [lam, b, c, d] at hdel_sq ⊢
      field_simp [hμ.ne', hμd.ne'] at hdel_sq ⊢
      ring_nf at hdel_sq ⊢
      have ht_sq := congrArg (· * t) hdel_sq
      ring_nf at ht_sq
      linarith [ht_sq]
    · rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      simp only [A, P, creepMatrix, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, hD01, hD11]
      dsimp only [lam, b, c, d] at hdel_sq ⊢
      field_simp [hμ.ne', hμd.ne'] at hdel_sq ⊢
      ring_nf at hdel_sq ⊢
      have ht_sq := congrArg (· * t) hdel_sq
      ring_nf at ht_sq
      linarith [ht_sq]
  have hdiag_conj : -t • creepMatrix α αd μd μ = P * D * P⁻¹ := by
    change -t • A = P * D * P⁻¹
    rw [← hAP, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_det_unit, Matrix.mul_one]
  rw [hdiag_conj, Matrix.exp_conj P D hP_unit]
  have hexpD : NormedSpace.exp D =
      Matrix.diagonal ![Real.exp (-(lam + del) * t), Real.exp (-(lam - del) * t)] := by
    dsimp only [D]
    rw [Matrix.exp_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp [Real.exp_eq_exp_ℝ]
  rw [hexpD]
  let E : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal ![Real.exp (-(lam + del) * t), Real.exp (-(lam - del) * t)]
  change P * E * P⁻¹ = creepMatrixExpFormula α αd μd μ t
  have hE00 : E 0 0 = Real.exp (-lam * t) * Real.exp (-(del * t)) := by
    simp only [E, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    rw [← Real.exp_add]; congr 1; ring
  have hE01 : E 0 1 = 0 := by simp [E]
  have hE10 : E 1 0 = 0 := by simp [E]
  have hE11 : E 1 1 = Real.exp (-lam * t) * Real.exp (del * t) := by
    simp only [E, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← Real.exp_add]; congr 1; ring
  have hI00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := rfl
  have hI01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
  have hI10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
  have hI11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := rfl
  have hB00 : creepTracelessMat α αd μd μ 0 0 = α / (2 * μ) - (α + αd) / (2 * μd) := rfl
  have hB01 : creepTracelessMat α αd μd μ 0 1 = -α / μ := rfl
  have hB10 : creepTracelessMat α αd μd μ 1 0 = -α / μd := rfl
  have hB11 : creepTracelessMat α αd μd μ 1 1 = (α + αd) / (2 * μd) - α / (2 * μ) := rfl
  have hdel0' : creepDelta α αd μd μ ≠ 0 := hdel0
  have hfinal : P * E = creepMatrixExpFormula α αd μd μ t * P := by
    refine fin2_matrix_eq _ _ ?_ ?_ ?_ ?_
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [P, creepMatrixExpFormula, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        hE00, hE10, hI00, hI01, hB00, hB01]
      rw [Real.cosh_eq, Real.sinh_eq]
      generalize Real.exp (-lam * t) = E₀, Real.exp (del * t) = E₁, Real.exp (-(del * t)) = E₂
      dsimp only [del, b, c, d]
      field_simp [hdel0', hμ.ne', hμd.ne']
      ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [P, creepMatrixExpFormula, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        hE01, hE11, hI00, hI01, hB00, hB01]
      rw [Real.cosh_eq, Real.sinh_eq]
      generalize Real.exp (-lam * t) = E₀, Real.exp (del * t) = E₁, Real.exp (-(del * t)) = E₂
      dsimp only [del, b, c, d]
      field_simp [hdel0', hμ.ne', hμd.ne']
      ring
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [P, creepMatrixExpFormula, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        hE00, hE10, hI10, hI11, hB10, hB11]
      rw [Real.cosh_eq, Real.sinh_eq]
      generalize Real.exp (-lam * t) = E₀, Real.exp (del * t) = E₁, Real.exp (-(del * t)) = E₂
      dsimp only [del, b, c, d] at hdel_sq ⊢
      field_simp [hdel0', hμ.ne', hμd.ne'] at hdel_sq ⊢
      ring_nf at hdel_sq ⊢
      have h1 := congrArg (· * (E₀ * E₂)) hdel_sq
      have h2 := congrArg (· * (E₀ * E₁)) hdel_sq
      ring_nf at h1 h2
      linarith [h1, h2]
    · rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [P, creepMatrixExpFormula, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        hE01, hE11, hI10, hI11, hB10, hB11]
      rw [Real.cosh_eq, Real.sinh_eq]
      generalize Real.exp (-lam * t) = E₀, Real.exp (del * t) = E₁, Real.exp (-(del * t)) = E₂
      dsimp only [del, b, c, d] at hdel_sq ⊢
      field_simp [hdel0', hμ.ne', hμd.ne'] at hdel_sq ⊢
      ring_nf at hdel_sq ⊢
      have h1 := congrArg (· * (E₀ * E₂)) hdel_sq
      have h2 := congrArg (· * (E₀ * E₁)) hdel_sq
      ring_nf at h1 h2
      linarith [h1, h2]
  rw [hfinal, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_det_unit, Matrix.mul_one]

section MatrixExpEntryDeriv

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private lemma exp_add_smul_matrix (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    NormedSpace.exp ((a + b) • A) = NormedSpace.exp (a • A) * NormedSpace.exp (b • A) := by
  have hcomm : Commute (a • A) (b • A) := ((Commute.refl A).smul_left a).smul_right b
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute hcomm

private noncomputable def evalEntry2CLM (i j : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma continuous_exp_smul_2_entry (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    Continuous fun s : ℝ ↦ (NormedSpace.exp (s • A)) i j :=
  (evalEntry2CLM i j).continuous.comp
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))

private lemma hasDerivAt_exp_smul_entry_left (A : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A)) i j)
      ((A * NormedSpace.exp (t • A)) i j) t :=
  (evalEntry2CLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)

private lemma hasDerivAt_exp_smul_entry_right (A : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A)) i j)
      ((NormedSpace.exp (t • A) * A) i j) t :=
  (evalEntry2CLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)

end MatrixExpEntryDeriv

private lemma hasDerivAt_exp_smul_mulVec_left (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ v)
      ((A * NormedSpace.exp (t • A)) *ᵥ v) t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ((hasDerivAt_exp_smul_entry_left A i 0 t).mul_const (v 0)).add
    ((hasDerivAt_exp_smul_entry_left A i 1 t).mul_const (v 1))

private lemma hasDerivAt_exp_smul_mulVec_right (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ v)
      ((NormedSpace.exp (t • A) * A) *ᵥ v) t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ((hasDerivAt_exp_smul_entry_right A i 0 t).mul_const (v 0)).add
    ((hasDerivAt_exp_smul_entry_right A i 1 t).mul_const (v 1))

/-- Continuous linear map `v ↦ M *ᵥ v` on `Fin 2 → ℝ`. -/
noncomputable def mulVec2CLM (M : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)

@[simp]
lemma mulVec2CLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    mulVec2CLM M v = M *ᵥ v := rfl

/-- Duhamel solution `(u(t), u_d(t))ᵀ` for `μ > 0` (`eq:5.25_duhamel`). -/
noncomputable def creepDuhamel (α αd μd μ : ℝ) (m : ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ∫ τ in (0 : ℝ)..t,
    NormedSpace.exp (-(t - τ) • creepMatrix α αd μd μ) *ᵥ ![m τ / μ, 0]

/-- Equation `(5.25)`: for continuous `m`, `creepDuhamel` satisfies the linear ODE system
`d/dt (u, u_d)ᵀ = -A (u, u_d)ᵀ + (m(t)/μ, 0)ᵀ`. -/
theorem hasDerivAt_creepDuhamel (α αd μd μ : ℝ) {m : ℝ → ℝ} (hm : Continuous m) (t : ℝ) :
    HasDerivAt (creepDuhamel α αd μd μ m)
      (-creepMatrix α αd μd μ *ᵥ creepDuhamel α αd μd μ m t + ![m t / μ, 0]) t := by
  let A := creepMatrix α αd μd μ
  let f : ℝ → Fin 2 → ℝ := fun τ ↦ NormedSpace.exp (τ • A) *ᵥ ![m τ / μ, 0]
  have hexp_entry_cont : ∀ i j : Fin 2, Continuous (fun τ : ℝ ↦ (NormedSpace.exp (τ • A)) i j) :=
    continuous_exp_smul_2_entry A
  have hrhs_cont : Continuous (fun τ : ℝ ↦ (![m τ / μ, 0] : Fin 2 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · simpa using hm.div_const μ
    · simpa using continuous_const
  have hf_cont : Continuous f := by
    rw [continuous_pi_iff]
    intro i
    simp only [f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((hexp_entry_cont i 0).mul (continuous_apply 0 |>.comp hrhs_cont)).add
      ((hexp_entry_cont i 1).mul (continuous_apply 1 |>.comp hrhs_cont))
  have hint_deriv : HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, f τ) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume (nhds t)) hf_cont.continuousAt
  have hexp_neg_mv : ∀ v : Fin 2 → ℝ,
      HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (-x • A) *ᵥ v)
        ((-A * NormedSpace.exp (-t • A)) *ᵥ v) t := by
    intro v
    have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1 : ℝ) t := (hasDerivAt_id t).neg
    have hcomp := (hasDerivAt_exp_smul_mulVec_left A v (-t)).scomp t hneg
    convert hcomp using 1
    · ext x; simp [neg_smul]
    · simp [neg_smul, Matrix.neg_mulVec]
  have hprod_deriv : HasDerivAt
      (fun x ↦ NormedSpace.exp (-x • A) *ᵥ ∫ τ in (0 : ℝ)..x, f τ)
      ((-A * NormedSpace.exp (-t • A)) *ᵥ (∫ τ in (0 : ℝ)..t, f τ) +
        NormedSpace.exp (-t • A) *ᵥ f t) t := by
    rw [hasDerivAt_pi]
    intro i
    have h0 :=
      (hasDerivAt_pi.mp (hexp_neg_mv (Pi.single 0 1)) i).mul (hasDerivAt_pi.mp hint_deriv 0)
    have h1 :=
      (hasDerivAt_pi.mp (hexp_neg_mv (Pi.single 1 1)) i).mul (hasDerivAt_pi.mp hint_deriv 1)
    convert h0.add h1 using 1
    · ext x
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]
      ring
  have hfun_eq : creepDuhamel α αd μd μ m =
      fun x ↦ NormedSpace.exp (-x • A) *ᵥ ∫ τ in (0 : ℝ)..x, f τ := by
    ext x i
    unfold creepDuhamel
    have hcomm_int :
        NormedSpace.exp (-x • A) *ᵥ (∫ τ in (0 : ℝ)..x, f τ) =
          ∫ τ in (0 : ℝ)..x, NormedSpace.exp (-x • A) *ᵥ f τ :=
      ((mulVec2CLM (NormedSpace.exp (-x • A))).intervalIntegral_comp_comm
        (hf_cont.intervalIntegrable 0 x)).symm
    rw [congrFun hcomm_int i]
    refine congrFun (intervalIntegral.integral_congr fun τ _ ↦ ?_) i
    have hexp_split : NormedSpace.exp (-(x - τ) • A) =
        NormedSpace.exp (-x • A) * NormedSpace.exp (τ • A) := by
      rw [show -(x - τ) = -x + τ by ring, exp_add_smul_matrix A (-x) τ]
    dsimp only [f]
    rw [hexp_split, Matrix.mulVec_mulVec]
  rw [hfun_eq]
  convert hprod_deriv using 1
  have hcancel : NormedSpace.exp (-t • A) *ᵥ f t = ![m t / μ, 0] := by
    dsimp only [f]
    have hmv : NormedSpace.exp (-t • A) *ᵥ (NormedSpace.exp (t • A) *ᵥ ![m t / μ, 0]) =
        (NormedSpace.exp (-t • A) * NormedSpace.exp (t • A)) *ᵥ ![m t / μ, 0] :=
      Matrix.mulVec_mulVec (![m t / μ, 0]) (NormedSpace.exp (-t • A)) (NormedSpace.exp (t • A))
    rw [hmv, ← exp_add_smul_matrix A (-t) t, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, Matrix.one_mulVec]
  rw [hcancel, ← Matrix.mulVec_mulVec]

/-- Equations `(5.24)`–`(5.25)`: for `μ ≠ 0`, `μ_d ≠ 0`, and continuous `m`, the components
`u(t) = creepDuhamel α αd μd μ m t 0` and `u_d(t) = creepDuhamel α αd μd μ m t 1` solve
`μ u̇(t) + α u(t) - α u_d(t) = m(t)` (`eq:twist`), `μ_d u̇_d(t) - α u(t) + (α + α_d) u_d(t) = 0`
(`eq:nattwist`), vanish at `t = 0` (and for `t ≤ 0` when `m(τ) = 0` for `τ < 0`), and are the
unique solution to `y'(t) = -A y(t) + ![m(t)/μ, 0]` with `y(0) = 0`. -/
theorem creepDuhamel_solves_twist_system {α αd μd μ : ℝ} (hμd : μd ≠ 0) (hμ : μ ≠ 0)
    {m : ℝ → ℝ} (hm : Continuous m) :
    let u_sol : ℝ → ℝ := fun t ↦ creepDuhamel α αd μd μ m t 0
    let ud_sol : ℝ → ℝ := fun t ↦ creepDuhamel α αd μd μ m t 1
    (u_sol 0 = 0 ∧ ud_sol 0 = 0) ∧
    ((∀ τ < 0, m τ = 0) → ∀ t ≤ 0, u_sol t = 0 ∧ ud_sol t = 0) ∧
    (∀ t, ∃ du dud : ℝ,
      HasDerivAt u_sol du t ∧ HasDerivAt ud_sol dud t ∧
      μ * du + α * u_sol t - α * ud_sol t = m t ∧
      μd * dud - α * u_sol t + (α + αd) * ud_sol t = 0) ∧
    (∀ (y : ℝ → Fin 2 → ℝ), y 0 = 0 →
      (∀ t, HasDerivAt y (-creepMatrix α αd μd μ *ᵥ y t + ![m t / μ, 0]) t) →
      ∀ t, y t = creepDuhamel α αd μd μ m t) := by
  intro u_sol ud_sol
  let A := creepMatrix α αd μd μ
  have h0 : creepDuhamel α αd μd μ m 0 = 0 := by simp [creepDuhamel]
  refine ⟨⟨congrFun h0 0, congrFun h0 1⟩, ?_, ?_, ?_⟩
  · intro hm0 t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact ⟨congrFun h0 0, congrFun h0 1⟩
    · have hzero : creepDuhamel α αd μd μ m t = 0 := by
        unfold creepDuhamel
        have hint : ∫ τ in t..(0 : ℝ),
            NormedSpace.exp (-(t - τ) • creepMatrix α αd μd μ) *ᵥ ![m τ / μ, 0] = 0 := by
          rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : Fin 2 → ℝ)),
            intervalIntegral.integral_zero]
          have hae : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) := ae_iff.mpr (by simp)
          filter_upwards [hae] with τ hτ0 hτ
          have hτ_neg : τ < 0 := lt_of_le_of_ne (Set.uIoc_of_le hlt.le ▸ hτ).2 hτ0
          have hvec0 : (![m τ / μ, 0] : Fin 2 → ℝ) = 0 := by
            ext k; fin_cases k <;> simp [hm0 τ hτ_neg]
          rw [hvec0, Matrix.mulVec_zero]
        rw [intervalIntegral.integral_symm, hint, neg_zero]
      exact ⟨congrFun hzero 0, congrFun hzero 1⟩
  · intro t
    have hd := hasDerivAt_pi.mp (hasDerivAt_creepDuhamel α αd μd μ hm t)
    have h0' := hd 0
    have h1' := hd 1
    rw [Matrix.neg_mulVec] at h0' h1'
    refine ⟨(-(A *ᵥ creepDuhamel α αd μd μ m t) + ![m t / μ, 0]) 0,
      (-(A *ᵥ creepDuhamel α αd μd μ m t) + ![m t / μ, 0]) 1, h0', h1', ?_, ?_⟩
    · dsimp only [u_sol, ud_sol]
      simp only [A, creepMatrix, Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hμ]
      ring
    · dsimp only [u_sol, ud_sol]
      simp only [A, creepMatrix, Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hμd]
      ring
  · intro y hy0 hy_ode t
    let z : ℝ → Fin 2 → ℝ := fun τ ↦ y τ - creepDuhamel α αd μd μ m τ
    have hz_ode : ∀ τ, HasDerivAt z (-A *ᵥ z τ) τ := fun τ ↦ by
      have h1 := (hy_ode τ).sub (hasDerivAt_creepDuhamel α αd μd μ hm τ)
      convert h1 using 1
      simp only [z, Matrix.neg_mulVec, Matrix.mulVec_sub]
      abel
    let w : ℝ → Fin 2 → ℝ := fun τ ↦ NormedSpace.exp (τ • A) *ᵥ z τ
    have hw_deriv : ∀ τ, HasDerivAt w 0 τ := fun τ ↦ by
      rw [hasDerivAt_pi]
      intro i
      have he0 := hasDerivAt_exp_smul_entry_right A i 0 τ
      have he1 := hasDerivAt_exp_smul_entry_right A i 1 τ
      have hz0 := hasDerivAt_pi.mp (hz_ode τ) 0
      have hz1 := hasDerivAt_pi.mp (hz_ode τ) 1
      have hprod := (he0.mul hz0).add (he1.mul hz1)
      have hw_eq : (fun x ↦ w x i) =
          ((fun s ↦ NormedSpace.exp (s • A) i 0) * fun x ↦ z x 0) +
            (fun s ↦ NormedSpace.exp (s • A) i 1) * fun x ↦ z x 1 := by
        ext x; simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hderiv0 : (NormedSpace.exp (τ • A) * A) i 0 * z τ 0 +
            NormedSpace.exp (τ • A) i 0 * (-A *ᵥ z τ) 0 +
            ((NormedSpace.exp (τ • A) * A) i 1 * z τ 1 +
              NormedSpace.exp (τ • A) i 1 * (-A *ᵥ z τ) 1) = (0 : Fin 2 → ℝ) i := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.neg_apply,
          Pi.zero_apply]
        ring
      rw [hw_eq, ← hderiv0]
      exact hprod
    have hw_const : w t = w 0 := by
      ext i
      exact is_const_of_deriv_eq_zero
        (fun τ ↦ (hasDerivAt_pi.mp (hw_deriv τ) i).differentiableAt)
        (fun τ ↦ (hasDerivAt_pi.mp (hw_deriv τ) i).deriv) t 0
    have hw0 : w 0 = 0 := by
      simp [w, z, hy0, h0]
    have hwt : w t = 0 := hw_const.trans hw0
    have hz_eq : z t = NormedSpace.exp (-t • A) *ᵥ w t := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, ← exp_add_smul_matrix A (-t) t, neg_add_cancel, zero_smul,
        NormedSpace.exp_zero, Matrix.one_mulVec]
    rw [hwt, Matrix.mulVec_zero] at hz_eq
    exact sub_eq_zero.mp hz_eq

/-- Equation `(5.28)` (`eq:vanishingmatexp`): `lim_{t → ∞} e^{-t A} a = 0` for every
`a ∈ ℝ²` when `α, α_d, μ_d, μ > 0`. -/
theorem tendsto_exp_neg_smul_creepMatrix_mulVec {α αd μd μ : ℝ}
    (hα : 0 < α) (hαd : 0 < αd) (hμd : 0 < μd) (hμ : 0 < μ) (a : Fin 2 → ℝ) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (-t • creepMatrix α αd μd μ) *ᵥ a) atTop (nhds 0) := by
  let lam := α / (2 * μ) + (α + αd) / (2 * μd)
  let del := creepDelta α αd μd μ
  have hdel_pos : 0 < del := creepDelta_pos hα hμd hμ
  have hgap : 0 < lam - del := sub_pos.mpr (creepTraceHalf_gt_creepDelta hα hαd hμd hμ)
  have hexp_dec : Tendsto (fun t : ℝ ↦ Real.exp (-(lam - del) * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hgap))
  have hmat_lim : Tendsto (fun t : ℝ ↦ creepMatrixExpFormula α αd μd μ t) atTop (nhds 0) := by
    change Tendsto (fun t (i j : Fin 2) ↦ creepMatrixExpFormula α αd μd μ t i j) atTop
      (nhds fun _ _ ↦ (0 : ℝ))
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B := creepTracelessMat α αd μd μ
    let C : ℝ := 1 + |B i j| / del
    have hbound : ∀ᶠ t : ℝ in atTop,
        ‖creepMatrixExpFormula α αd μd μ t i j‖ ≤ C * Real.exp (-(lam - del) * t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs]
      dsimp only [creepMatrixExpFormula, lam, del, B]
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have hcosh_le : Real.cosh (del * t) ≤ Real.exp (del * t) := by
        rw [Real.cosh_eq]
        have he1 : Real.exp (-(del * t)) ≤ Real.exp (del * t) := by
          rw [Real.exp_le_exp]; nlinarith
        linarith
      have hsinh_le : |Real.sinh (del * t)| ≤ Real.exp (del * t) := by
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hdel_pos.le ht)), Real.sinh_eq]
        linarith [Real.exp_pos (del * t), Real.exp_pos (-(del * t))]
      have h1_le : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
        fin_cases i <;> fin_cases j <;> simp
      have hterm :
          |Real.cosh (del * t) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j -
            Real.sinh (del * t) / del * B i j| ≤ C * Real.exp (del * t) := by
        calc
          |Real.cosh (del * t) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j -
              Real.sinh (del * t) / del * B i j|
              ≤ |Real.cosh (del * t) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| +
                |Real.sinh (del * t) / del * B i j| := abs_sub _ _
          _ = Real.cosh (del * t) * |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| +
                (|Real.sinh (del * t)| / del) * |B i j| := by
              rw [abs_mul, abs_of_pos (Real.cosh_pos _), abs_mul, abs_div, abs_of_pos hdel_pos]
          _ ≤ Real.exp (del * t) * 1 + (Real.exp (del * t) / del) * |B i j| := by
              gcongr
          _ = C * Real.exp (del * t) := by
              dsimp only [C]; ring
      calc
        Real.exp (-lam * t) *
            |Real.cosh (del * t) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j -
              Real.sinh (del * t) / del * B i j|
            ≤ Real.exp (-lam * t) * (C * Real.exp (del * t)) :=
              mul_le_mul_of_nonneg_left hterm (Real.exp_pos _).le
        _ = C * (Real.exp (-lam * t) * Real.exp (del * t)) := by ring
        _ = C * Real.exp (-(lam - del) * t) := by
              rw [← Real.exp_add]; congr 2; ring
    have hlim0 : Tendsto (fun t : ℝ ↦ C * Real.exp (-(lam - del) * t)) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hexp_dec
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim0
  have heq : (fun t : ℝ ↦ NormedSpace.exp (-t • creepMatrix α αd μd μ) *ᵥ a) =
      fun t : ℝ ↦ creepMatrixExpFormula α αd μd μ t *ᵥ a := by
    ext t; rw [exp_neg_smul_creepMatrix_eq hα hμd hμ t]
  rw [heq, tendsto_pi_nhds]
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
  have hmat_ij : ∀ j : Fin 2, Tendsto (fun t : ℝ ↦ creepMatrixExpFormula α αd μd μ t i j)
      atTop (nhds 0) := fun j ↦
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat_lim i) j
  simpa using ((hmat_ij 0).mul_const (a 0)).add ((hmat_ij 1).mul_const (a 1))

/-- Equation `(5.30)`: step-torsion creep response `(u(t), u_d(t))ᵀ = (I - e^{-t A}) A⁻¹ (m₀/μ, 0)ᵀ`
for `t ≥ 0` and `μ > 0`. -/
noncomputable def stepCreepSolution (α αd μd μ m₀ t : ℝ) : Fin 2 → ℝ :=
  ((1 : Matrix (Fin 2) (Fin 2) ℝ) - NormedSpace.exp (-t • creepMatrix α αd μd μ)) *ᵥ
    ((creepMatrix α αd μd μ)⁻¹ *ᵥ ![m₀ / μ, 0])

/-- Equations `(5.30)`–`(5.31)`: for `α, α_d, μ_d, μ > 0`, the step-torsion creep response
starts at `u(0) = 0, u_d(0) = 0` and tends asymptotically as `t → ∞` to
`u(∞) = ((α + α_d)/(α α_d)) m₀` and `u_d(∞) = (1 / α_d) m₀`. -/
theorem tendsto_stepCreepSolution {α αd μd μ : ℝ}
    (hα : 0 < α) (hαd : 0 < αd) (hμd : 0 < μd) (hμ : 0 < μ) (m₀ : ℝ) :
    stepCreepSolution α αd μd μ m₀ 0 = 0 ∧
    Tendsto (fun t : ℝ ↦ stepCreepSolution α αd μd μ m₀ t 0) atTop
      (nhds (((α + αd) / (α * αd)) * m₀)) ∧
    Tendsto (fun t : ℝ ↦ stepCreepSolution α αd μd μ m₀ t 1) atTop
      (nhds ((1 / αd) * m₀)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [stepCreepSolution]
  · let a := (creepMatrix α αd μd μ)⁻¹ *ᵥ ![m₀ / μ, 0]
    have ha0 : a 0 = ((α + αd) / (α * αd)) * m₀ :=
      congrFun (creepMatrix_inv_mulVec_steady hα hαd hμd hμ m₀) 0
    have hsplit : (fun t : ℝ ↦ stepCreepSolution α αd μd μ m₀ t 0) =
        fun t : ℝ ↦ a 0 - (NormedSpace.exp (-t • creepMatrix α αd μd μ) *ᵥ a) 0 := by
      ext t
      dsimp only [stepCreepSolution, a]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rw [hsplit, ← ha0]
    have hlim := ((continuous_apply 0).continuousAt.tendsto).comp
      (tendsto_exp_neg_smul_creepMatrix_mulVec hα hαd hμd hμ a)
    simpa using tendsto_const_nhds.sub hlim
  · let a := (creepMatrix α αd μd μ)⁻¹ *ᵥ ![m₀ / μ, 0]
    have ha1 : a 1 = (1 / αd) * m₀ :=
      congrFun (creepMatrix_inv_mulVec_steady hα hαd hμd hμ m₀) 1
    have hsplit : (fun t : ℝ ↦ stepCreepSolution α αd μd μ m₀ t 1) =
        fun t : ℝ ↦ a 1 - (NormedSpace.exp (-t • creepMatrix α αd μd μ) *ᵥ a) 1 := by
      ext t
      dsimp only [stepCreepSolution, a]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rw [hsplit, ← ha1]
    have hlim := ((continuous_apply 1).continuousAt.tendsto).comp
      (tendsto_exp_neg_smul_creepMatrix_mulVec hα hαd hμd hμ a)
    simpa using tendsto_const_nhds.sub hlim

/-- Equations `(5.29)`–`(5.30)`: for any sequence of continuous step-regularizing torsion
histories `m_n` (`m_n(τ) = 0` for `τ ≤ 0`, `m_n(τ) = m₀` for `τ ≥ 1/(n+1)`, `|m_n(τ)| ≤ |m₀|`),
the Duhamel solution `creepDuhamel α αd μd μ (m n) t` converges pointwise for every `t > 0` to
`stepCreepSolution α αd μd μ m₀ t`. -/
theorem stepCreepSolution_limit_of_approx
    {α αd μd μ m₀ : ℝ} (hα : 0 < α) (hαd : 0 < αd) (hμd : 0 < μd) (hμ : 0 < μ)
    {m : ℕ → ℝ → ℝ}
    (hm_cont : ∀ n, Continuous (m n))
    (hm_pos : ∀ (n : ℕ) (τ : ℝ), (1 : ℝ) / ((n : ℝ) + 1) ≤ τ → m n τ = m₀)
    (hm_bound : ∀ n τ, |m n τ| ≤ |m₀|) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n ↦ creepDuhamel α αd μd μ (m n) t) atTop
      (nhds (stepCreepSolution α αd μd μ m₀ t)) := by
  let A := creepMatrix α αd μd μ
  let rhs₀ : Fin 2 → ℝ := ![m₀ / μ, 0]
  have hdet : IsUnit A.det := IsUnit.mk0 _ (det_creepMatrix_pos hα hαd hμd hμ).ne'
  have hexp_entry : ∀ i j : Fin 2, Continuous (fun τ : ℝ ↦ NormedSpace.exp (-(t - τ) • A) i j) :=
    fun i j ↦ (continuous_exp_smul_2_entry A i j).comp (continuous_const.sub continuous_id).neg
  have hker_cont : Continuous (fun τ ↦ NormedSpace.exp (-(t - τ) • A) *ᵥ rhs₀) := by
    rw [continuous_pi_iff]
    intro j
    simp only [rhs₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero]
    exact (hexp_entry j 0).mul continuous_const
  have hstep_int :
      (∫ τ in (0 : ℝ)..t, NormedSpace.exp (-(t - τ) • A) *ᵥ rhs₀) =
        stepCreepSolution α αd μd μ m₀ t := by
    have hprim : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun τ ↦ NormedSpace.exp (-(t - τ) • A) *ᵥ (A⁻¹ *ᵥ rhs₀))
          (NormedSpace.exp (-(t - x) • A) *ᵥ rhs₀) x := by
      intro x _
      have harg : HasDerivAt (fun τ : ℝ ↦ -(t - τ)) 1 x := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ t + -τ) (-1 : ℝ) x := (hasDerivAt_id x).neg.const_add t
        rw [show (fun τ : ℝ ↦ -(t - τ)) = fun τ : ℝ ↦ -(t + -τ) by ext τ; ring,
          show (1 : ℝ) = -(-1 : ℝ) by ring]
        exact h1.neg
      have hmv : HasDerivAt (fun τ ↦ NormedSpace.exp (-(t - τ) • A) *ᵥ (A⁻¹ *ᵥ rhs₀))
          ((NormedSpace.exp (-(t - x) • A) * A) *ᵥ (A⁻¹ *ᵥ rhs₀)) x := by
        have hcomp := (hasDerivAt_exp_smul_mulVec_right A (A⁻¹ *ᵥ rhs₀) (-(t - x))).scomp x harg
        simpa [Function.comp_def] using hcomp
      convert hmv using 1
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdet, Matrix.mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hker_cont.intervalIntegrable 0 t)]
    dsimp only [stepCreepSolution, A, rhs₀]
    rw [sub_self, neg_zero, zero_smul, NormedSpace.exp_zero, sub_zero, Matrix.sub_mulVec,
      Matrix.one_mulVec]
  rw [← hstep_int]
  rw [tendsto_pi_nhds]
  intro i
  have hpi : ∀ f : ℝ → Fin 2 → ℝ, IntervalIntegrable f volume 0 t →
      (∫ τ in (0 : ℝ)..t, f τ) i = ∫ τ in (0 : ℝ)..t, f τ i := fun f hf ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).intervalIntegral_comp_comm
      hf).symm
  have hint_const : IntervalIntegrable
      (fun τ ↦ NormedSpace.exp (-(t - τ) • A) *ᵥ rhs₀) volume 0 t :=
    hker_cont.intervalIntegrable 0 t
  have hker_entry_cont : ∀ j : Fin 2, Continuous (fun τ ↦ NormedSpace.exp (-(t - τ) • A) i j) :=
    hexp_entry i
  have hint_n_cont : ∀ n,
      Continuous (fun τ : ℝ ↦ NormedSpace.exp (-(t - τ) • A) *ᵥ ![m n τ / μ, 0]) := by
    intro n
    rw [continuous_pi_iff]
    intro j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero]
    exact (hexp_entry j 0).mul ((hm_cont n).div_const μ)
  have hint_n : ∀ n, IntervalIntegrable
      (fun τ ↦ NormedSpace.exp (-(t - τ) • A) *ᵥ ![m n τ / μ, 0]) volume 0 t :=
    fun n ↦ (hint_n_cont n).intervalIntegrable 0 t
  rw [hpi _ hint_const]
  have hdiff : Tendsto (fun n : ℕ ↦
      (creepDuhamel α αd μd μ (m n) t i) -
      (∫ τ in (0 : ℝ)..t, (NormedSpace.exp (-(t - τ) • A) *ᵥ rhs₀) i)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨Mexp, hMexp⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hker_entry_cont 0).continuousOn :
        ContinuousOn (fun τ ↦ NormedSpace.exp (-(t - τ) • A) i 0) (Set.Icc 0 t))
    let Bexp : ℝ := max Mexp 0
    have hbound : ∀ᶠ n : ℕ in atTop,
        ‖creepDuhamel α αd μd μ (m n) t i -
          (∫ τ in (0 : ℝ)..t, (NormedSpace.exp (-(t - τ) • A) *ᵥ rhs₀) i)‖ ≤
        (Bexp * (2 * |m₀| / μ)) * ((1 : ℝ) / ((n : ℝ) + 1)) := by
      filter_upwards [eventually_one_div_add_le ht] with n hn_lt_t
      have hn_pos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      unfold creepDuhamel
      have hint_ni : IntervalIntegrable
          (fun τ ↦ (NormedSpace.exp (-(t - τ) • A) *ᵥ ![m n τ / μ, 0]) i) volume 0 t :=
        ((continuous_apply i).comp (hint_n_cont n)).intervalIntegrable 0 t
      have hint_ci : IntervalIntegrable
          (fun τ ↦ (NormedSpace.exp (-(t - τ) • A) *ᵥ rhs₀) i) volume 0 t :=
        ((continuous_apply i).comp hker_cont).intervalIntegrable 0 t
      rw [hpi _ (hint_n n), ← intervalIntegral.integral_sub hint_ni hint_ci]
      have hsub_eq :
          (fun τ ↦ (NormedSpace.exp (-(t - τ) • A) *ᵥ ![m n τ / μ, 0]) i -
            (NormedSpace.exp (-(t - τ) • A) *ᵥ rhs₀) i) =
          fun τ ↦ NormedSpace.exp (-(t - τ) • A) i 0 * ((m n τ - m₀) / μ) := by
        ext τ
        simp only [rhs₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hdiff_cont : Continuous
          (fun τ ↦ NormedSpace.exp (-(t - τ) • A) i 0 * ((m n τ - m₀) / μ)) :=
        (hker_entry_cont 0).mul (((hm_cont n).sub continuous_const).div_const μ)
      rw [hsub_eq,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hdiff_cont.intervalIntegrable 0 ((1 : ℝ) / ((n : ℝ) + 1)))
          (hdiff_cont.intervalIntegrable ((1 : ℝ) / ((n : ℝ) + 1)) t)]
      have htail : ∫ τ in ((1 : ℝ) / ((n : ℝ) + 1))..t,
          NormedSpace.exp (-(t - τ) • A) i 0 * ((m n τ - m₀) / μ) = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)),
          intervalIntegral.integral_zero]
        filter_upwards with τ hτ
        have hτ_ge : (1 : ℝ) / ((n : ℝ) + 1) ≤ τ := (Set.uIoc_of_le hn_lt_t ▸ hτ).1.le
        rw [hm_pos n τ hτ_ge, sub_self, zero_div, mul_zero]
      rw [htail, add_zero]
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun τ ↦ NormedSpace.exp (-(t - τ) • A) i 0 * ((m n τ - m₀) / μ))
        (C := Bexp * (2 * |m₀| / μ)) (a := 0) (b := (1 : ℝ) / ((n : ℝ) + 1)) fun τ hτ ↦ ?_
      · rw [sub_zero, abs_of_pos hn_pos] at hnorm_le
        exact hnorm_le
      · have hτ_mem : τ ∈ Set.Icc (0 : ℝ) t :=
          ⟨(Set.uIoc_of_le hn_pos.le ▸ hτ).1.le, (Set.uIoc_of_le hn_pos.le ▸ hτ).2.trans hn_lt_t⟩
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hμ]
        have hB : |NormedSpace.exp (-(t - τ) • A) i 0| ≤ Bexp :=
          (hMexp τ hτ_mem).trans (le_max_left _ _)
        have hm_diff : |m n τ - m₀| ≤ 2 * |m₀| := by
          calc
            |m n τ - m₀| ≤ |m n τ| + |m₀| := abs_sub _ _
            _ ≤ |m₀| + |m₀| := add_le_add_left (hm_bound n τ) |m₀|
            _ = 2 * |m₀| := by ring
        exact mul_le_mul hB (div_le_div_of_nonneg_right hm_diff hμ.le)
          (by positivity) (by positivity)
    have hlim0 : Tendsto (fun n : ℕ ↦ (Bexp * (2 * |m₀| / μ)) * ((1 : ℝ) / ((n : ℝ) + 1)))
        atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := Bexp * (2 * |m₀| / μ))).mul
          tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim0
  simpa using hdiff.add_const (∫ τ in (0 : ℝ)..t, (NormedSpace.exp (-(t - τ) • A) *ᵥ rhs₀) i)

/-- Distributional step-torsion creep convergence (Section 5.3, lines `1347-1368`): for any
sequence of continuous step-regularizing torsion histories `m_n` (`m_n(τ) = 0` for `τ ≤ 0`,
`m_n(τ) = m₀` for `τ ≥ 1/(n+1)`, `|m_n(τ)| ≤ |m₀|`), `R > 0`, continuous test function `φ`, and
component `i : Fin 2`,
`∫ t in (-R)..R, creepDuhamel α αd μd μ (m n) t i * φ t →`
`∫ t in 0..R, stepCreepSolution α αd μd μ m₀ t i * φ t`. -/
theorem stepCreepSolution_distributional_limit
    {α αd μd μ m₀ : ℝ} (hα : 0 < α) (hαd : 0 < αd) (hμd : 0 < μd) (hμ : 0 < μ)
    {m : ℕ → ℝ → ℝ}
    (hm_cont : ∀ n, Continuous (m n))
    (hm_neg : ∀ n τ, τ ≤ 0 → m n τ = 0)
    (hm_pos : ∀ (n : ℕ) (τ : ℝ), (1 : ℝ) / ((n : ℝ) + 1) ≤ τ → m n τ = m₀)
    (hm_bound : ∀ n τ, |m n τ| ≤ |m₀|)
    {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ} (hφ : Continuous φ) (i : Fin 2) :
    Tendsto
      (fun n ↦ ∫ t in (-R)..R, creepDuhamel α αd μd μ (m n) t i * φ t)
      atTop
      (nhds (∫ t in (0 : ℝ)..R, stepCreepSolution α αd μd μ m₀ t i * φ t)) := by
  let A := creepMatrix α αd μd μ
  have hvan : ∀ n, ∀ t ≤ 0, creepDuhamel α αd μd μ (m n) t i = 0 := fun n t ht ↦ by
    have hs := (creepDuhamel_solves_twist_system (α := α) (αd := αd)
      hμd.ne' hμ.ne' (hm_cont n)).2.1 (fun τ hτ ↦ hm_neg n τ hτ.le) t ht
    fin_cases i
    · exact hs.1
    · exact hs.2
  have hcont_d : ∀ n, Continuous (fun t ↦ creepDuhamel α αd μd μ (m n) t i) := fun n ↦
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_pi.mp (hasDerivAt_creepDuhamel α αd μd μ (hm_cont n) t) i).continuousAt
  have hrewrite : ∀ n,
      (∫ t in (-R)..R, creepDuhamel α αd μd μ (m n) t i * φ t) =
      ∫ t in (0 : ℝ)..R, creepDuhamel α αd μd μ (m n) t i * φ t := fun n ↦ by
    have hInt : ∀ a b, IntervalIntegrable
        (fun t ↦ creepDuhamel α αd μd μ (m n) t i * φ t) volume a b := fun a b ↦
      ((hcont_d n).mul hφ).intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt (-R) 0) (hInt 0 R)]
    have h0 : ∫ t in (-R)..(0 : ℝ), creepDuhamel α αd μd μ (m n) t i * φ t = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
      filter_upwards with t ht
      rw [hvan n t (Set.uIoc_of_le (neg_nonpos.mpr hR.le) ▸ ht).2, zero_mul]
    rw [h0, zero_add]
  simp_rw [hrewrite]
  obtain ⟨Mexp, hMexp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_exp_smul_2_entry A i 0).comp continuous_id.neg |>.continuousOn :
      ContinuousOn (fun s : ℝ ↦ (NormedSpace.exp (-s • A)) i 0) (Set.Icc 0 R))
  obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuousOn : ContinuousOn φ (Set.Icc 0 R))
  let Bexp := max Mexp 0
  let Bφ := max Cφ 0
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ ↦ (R * (Bexp * (|m₀| / μ))) * Bφ)
    (Eventually.of_forall fun n ↦ ((hcont_d n).mul hφ).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ ?_) intervalIntegrable_const ?_
  · filter_upwards with t ht
    have ht_mem : t ∈ Set.Icc (0 : ℝ) R :=
      ⟨(Set.uIoc_of_le hR.le ▸ ht).1.le, (Set.uIoc_of_le hR.le ▸ ht).2⟩
    have hdu_bd : |creepDuhamel α αd μd μ (m n) t i| ≤ R * (Bexp * (|m₀| / μ)) := by
      unfold creepDuhamel
      have hint_n_cont : Continuous
          (fun τ : ℝ ↦ NormedSpace.exp (-(t - τ) • A) *ᵥ ![m n τ / μ, 0]) := by
        rw [continuous_pi_iff]
        intro j
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, add_zero]
        exact ((continuous_exp_smul_2_entry A j 0).comp
          (continuous_const.sub continuous_id).neg).mul ((hm_cont n).div_const μ)
      have hpi : (∫ τ in (0 : ℝ)..t, NormedSpace.exp (-(t - τ) • A) *ᵥ ![m n τ / μ, 0]) i =
          ∫ τ in (0 : ℝ)..t, (NormedSpace.exp (-(t - τ) • A) *ᵥ ![m n τ / μ, 0]) i :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).intervalIntegral_comp_comm
          (hint_n_cont.intervalIntegrable 0 t)).symm
      rw [hpi]
      have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun τ ↦ (NormedSpace.exp (-(t - τ) • A) *ᵥ ![m n τ / μ, 0]) i)
        (C := Bexp * (|m₀| / μ)) (a := 0) (b := t) fun τ hτ ↦ ?_
      · rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht_mem.1, mul_comm] at hnorm_le
        exact hnorm_le.trans (mul_le_mul_of_nonneg_right ht_mem.2 (by positivity))
      · have hτ_mem : t - τ ∈ Set.Icc (0 : ℝ) R :=
          ⟨sub_nonneg.mpr (Set.uIoc_of_le ht_mem.1 ▸ hτ).2,
           by linarith [ht_mem.2, (Set.uIoc_of_le ht_mem.1 ▸ hτ).1.le]⟩
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, add_zero, Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_pos hμ]
        exact mul_le_mul ((hMexp (t - τ) hτ_mem).trans (le_max_left _ _))
          (div_le_div_of_nonneg_right (hm_bound n τ) hμ.le) (by positivity) (by positivity)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hdu_bd ((hCφ t ht_mem).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  · filter_upwards with t ht
    have ht_pos : 0 < t := (Set.uIoc_of_le hR.le ▸ ht).1
    exact ((tendsto_pi_nhds.mp
      (stepCreepSolution_limit_of_approx hα hαd hμd hμ hm_cont hm_pos hm_bound t ht_pos)) i).mul
      tendsto_const_nhds

/-- Strict monotonicity of the step-torsion creep response `stepCreepSolution α αd μd μ m₀` on
`[0, ∞)` when `α, α_d, μ_d, μ > 0` and `m₀ > 0` (Section 5.3, lines `1369-1375`). -/
theorem strictMonoOn_stepCreepSolution {α αd μd μ m₀ : ℝ}
    (hα : 0 < α) (hαd : 0 < αd) (hμd : 0 < μd) (hμ : 0 < μ) (hm₀ : 0 < m₀) :
    StrictMonoOn (fun t : ℝ ↦ stepCreepSolution α αd μd μ m₀ t 0) (Set.Ici 0) ∧
    StrictMonoOn (fun t : ℝ ↦ stepCreepSolution α αd μd μ m₀ t 1) (Set.Ici 0) := by
  let A := creepMatrix α αd μd μ
  let rhs₀ : Fin 2 → ℝ := ![m₀ / μ, 0]
  have hdet : IsUnit A.det := IsUnit.mk0 _ (det_creepMatrix_pos hα hαd hμd hμ).ne'
  let a : Fin 2 → ℝ := A⁻¹ *ᵥ rhs₀
  have hderiv : ∀ i : Fin 2, ∀ t : ℝ,
      HasDerivAt (fun x ↦ stepCreepSolution α αd μd μ m₀ x i)
        ((NormedSpace.exp (-t • A) *ᵥ rhs₀) i) t := fun i t ↦ by
    have hcomp : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (-x • A) *ᵥ a)
        (-(NormedSpace.exp (-t • A) *ᵥ rhs₀)) t := by
      have hraw := (hasDerivAt_exp_smul_mulVec_right A a (-t)).scomp t (hasDerivAt_id t).neg
      have hderiv_eq : (-1 : ℝ) • ((NormedSpace.exp (-t • A) * A) *ᵥ a) =
          -(NormedSpace.exp (-t • A) *ᵥ rhs₀) := by
        rw [neg_one_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv A hdet, Matrix.mul_one]
      have heq_fn : (fun x : ℝ ↦ NormedSpace.exp (-x • A) *ᵥ a) =
          (fun s ↦ NormedSpace.exp (s • A) *ᵥ a) ∘ Neg.neg := rfl
      rw [heq_fn, ← hderiv_eq]
      exact hraw
    have hsub : HasDerivAt (fun x ↦ stepCreepSolution α αd μd μ m₀ x)
        (NormedSpace.exp (-t • A) *ᵥ rhs₀) t := by
      have h0 := (hasDerivAt_const t a).sub hcomp
      rw [sub_neg_eq_add, zero_add] at h0
      refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [stepCreepSolution, a, A, rhs₀]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    exact (hasDerivAt_pi.mp hsub) i
  have hexp_pos : ∀ t : ℝ, 0 < t →
      0 < (NormedSpace.exp (-t • A) *ᵥ rhs₀) 0 ∧ 0 < (NormedSpace.exp (-t • A) *ᵥ rhs₀) 1 := by
    intro t ht
    rw [exp_neg_smul_creepMatrix_eq hα hμd hμ t]
    simp only [creepMatrixExpFormula_def, rhs₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      one_ne_zero, not_false_eq_true, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, zero_sub]
    let lam := α / (2 * μ) + (α + αd) / (2 * μd)
    let del := creepDelta α αd μd μ
    have hdel_pos : 0 < del := creepDelta_pos hα hμd hμ
    have hexp_p : 0 < Real.exp (-lam * t) := Real.exp_pos _
    have hmμ : 0 < m₀ / μ := div_pos hm₀ hμ
    have hsinh_pos : 0 < Real.sinh (del * t) := Real.sinh_pos_iff.mpr (mul_pos hdel_pos ht)
    refine ⟨mul_pos (mul_pos hexp_p ?_) hmμ, mul_pos (mul_pos hexp_p ?_) hmμ⟩
    · have hgap_lt : |α / (2 * μ) - (α + αd) / (2 * μd)| < del := by
        have hsq : (α / (2 * μ) - (α + αd) / (2 * μd)) ^ 2 < del ^ 2 := by
          dsimp only [del]; rw [creepDelta_sq α αd μd μ hμd hμ]
          linarith [show 0 < α ^ 2 / (μ * μd) by positivity]
        nlinarith [abs_nonneg (α / (2 * μ) - (α + αd) / (2 * μd)),
          sq_abs (α / (2 * μ) - (α + αd) / (2 * μd))]
      have h1 : (α / (2 * μ) - (α + αd) / (2 * μd)) / del < 1 :=
        (div_lt_one hdel_pos).mpr (lt_of_le_of_lt (le_abs_self _) hgap_lt)
      have hsinh_lt_cosh : Real.sinh (del * t) < Real.cosh (del * t) := by
        nlinarith [Real.cosh_sq_sub_sinh_sq (del * t), Real.cosh_pos (del * t)]
      have hterm_lt : (Real.sinh (del * t) / del) * (α / (2 * μ) - (α + αd) / (2 * μd)) <
          Real.cosh (del * t) := by
        calc
          (Real.sinh (del * t) / del) * (α / (2 * μ) - (α + αd) / (2 * μd))
              = Real.sinh (del * t) * ((α / (2 * μ) - (α + αd) / (2 * μd)) / del) := by ring
          _ < Real.sinh (del * t) * 1 := mul_lt_mul_of_pos_left h1 hsinh_pos
          _ < Real.cosh (del * t) := by linarith
      dsimp only [creepTracelessMat]; simp only [Matrix.cons_val_zero]; linarith
    · dsimp only [creepTracelessMat]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      have hpos1 : 0 < (Real.sinh (del * t) / del) * (α / μd) :=
        mul_pos (div_pos hsinh_pos hdel_pos) (div_pos hα hμd)
      dsimp only [del] at hpos1
      rw [show -(Real.sinh (creepDelta α αd μd μ * t) / creepDelta α αd μd μ * (-α / μd)) =
        Real.sinh (creepDelta α αd μd μ * t) / creepDelta α αd μd μ * (α / μd) by ring]
      exact hpos1
  exact ⟨strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t ↦ (hderiv 0 t).continuousAt).continuousOn
      fun t ht ↦ by rw [interior_Ici] at ht; rw [(hderiv 0 t).deriv]; exact (hexp_pos t ht).1,
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t ↦ (hderiv 1 t).continuousAt).continuousOn
      fun t ht ↦ by rw [interior_Ici] at ht; rw [(hderiv 1 t).deriv]; exact (hexp_pos t ht).2⟩

/-- Equation `(5.35)` (second line): natural twist `u_d(t)` in the zero-viscosity limit `μ = 0`. -/
noncomputable def zeroViscCreepNatTwist (αd μd : ℝ) (m : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / μd) * ∫ τ in (0 : ℝ)..t, Real.exp (-(αd / μd) * (t - τ)) * m τ

lemma zeroViscCreepNatTwist_def (αd μd : ℝ) (m : ℝ → ℝ) (t : ℝ) :
    zeroViscCreepNatTwist αd μd m t =
      (1 / μd) * ∫ τ in (0 : ℝ)..t, Real.exp (-(αd / μd) * (t - τ)) * m τ := rfl

/-- Equation `(5.35)` (first line, corrected): twist `u(t) = (1/α) m(t) + u_d(t)` in the
zero-viscosity limit `μ = 0`. -/
noncomputable def zeroViscCreepTwist (α αd μd : ℝ) (m : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / α) * m t + zeroViscCreepNatTwist αd μd m t

/-- Equations `(5.32)`–`(5.35)`: for `μ = 0`, `α ≠ 0`, `μ_d ≠ 0`, and continuous `m`,
`zeroViscCreepTwist` and `zeroViscCreepNatTwist` solve `α (u(t) - u_d(t)) = m(t)` and
`μ_d u̇_d(t) + α_d u_d(t) = m(t)`. -/
theorem hasDerivAt_zeroViscCreep {α αd μd : ℝ} (hα : α ≠ 0) (hμd : μd ≠ 0)
    {m : ℝ → ℝ} (hm : Continuous m) (t : ℝ) :
    α * (zeroViscCreepTwist α αd μd m t - zeroViscCreepNatTwist αd μd m t) = m t ∧
    ∃ dud : ℝ,
      HasDerivAt (zeroViscCreepNatTwist αd μd m) dud t ∧
      μd * dud + αd * zeroViscCreepNatTwist αd μd m t = m t := by
  refine ⟨?_, ?_⟩
  · unfold zeroViscCreepTwist
    ring_nf
    field_simp [hα]
  · let k : ℝ := αd / μd
    let g : ℝ → ℝ := fun τ ↦ Real.exp (k * τ) * m τ
    have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hm
    have hint_deriv : HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, g τ) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
        (hg.stronglyMeasurableAtFilter volume (nhds t)) hg.continuousAt
    have hexp_deriv : HasDerivAt (fun x ↦ Real.exp (-k * x)) (-k * Real.exp (-k * t)) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -k * x) (-k) t := by
        simpa using (hasDerivAt_id t).const_mul (-k)
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-k * t)).comp t h1
    have hprod_deriv : HasDerivAt (fun x ↦ Real.exp (-k * x) * ∫ τ in (0 : ℝ)..x, g τ)
        ((-k * Real.exp (-k * t)) * (∫ τ in (0 : ℝ)..t, g τ) + Real.exp (-k * t) * g t) t :=
      hexp_deriv.mul hint_deriv
    have hfun_eq : zeroViscCreepNatTwist αd μd m =
        fun x ↦ (1 / μd) * (Real.exp (-k * x) * ∫ τ in (0 : ℝ)..x, g τ) := by
      ext x
      unfold zeroViscCreepNatTwist
      have hconst1 :
          (1 / μd) * ∫ τ in (0 : ℝ)..x, Real.exp (-k * (x - τ)) * m τ =
            ∫ τ in (0 : ℝ)..x, (1 / μd) * (Real.exp (-k * (x - τ)) * m τ) :=
        (intervalIntegral.integral_const_mul (1 / μd) _).symm
      have hconst2 :
          (1 / μd) * (Real.exp (-k * x) * ∫ τ in (0 : ℝ)..x, g τ) =
            ∫ τ in (0 : ℝ)..x, ((1 / μd) * Real.exp (-k * x)) * g τ := by
        rw [← mul_assoc]
        exact (intervalIntegral.integral_const_mul ((1 / μd) * Real.exp (-k * x)) g).symm
      rw [hconst1, hconst2]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      dsimp only [g, k]
      have hexp_s : Real.exp (-(αd / μd) * (x - τ)) =
          Real.exp (-(αd / μd) * x) * Real.exp (αd / μd * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_s]
      ring
    rw [hfun_eq]
    refine ⟨(1 / μd) * ((-k * Real.exp (-k * t)) * (∫ τ in (0 : ℝ)..t, g τ) +
        Real.exp (-k * t) * g t), hprod_deriv.const_mul (1 / μd), ?_⟩
    have hexp_cancel : Real.exp (-k * t) * Real.exp (k * t) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    dsimp only [g, k]
    have h1 : μd * ((1 / μd) * ((-((αd / μd)) * Real.exp (-((αd / μd)) * t)) *
          (∫ τ in (0 : ℝ)..t, Real.exp (αd / μd * τ) * m τ) +
          Real.exp (-((αd / μd)) * t) * (Real.exp (αd / μd * t) * m t))) +
        αd * ((1 / μd) * (Real.exp (-((αd / μd)) * t) *
          ∫ τ in (0 : ℝ)..t, Real.exp (αd / μd * τ) * m τ)) = m t := by
      calc
        μd * ((1 / μd) * ((-((αd / μd)) * Real.exp (-((αd / μd)) * t)) *
              (∫ τ in (0 : ℝ)..t, Real.exp (αd / μd * τ) * m τ) +
              Real.exp (-((αd / μd)) * t) * (Real.exp (αd / μd * t) * m t))) +
            αd * ((1 / μd) * (Real.exp (-((αd / μd)) * t) *
              ∫ τ in (0 : ℝ)..t, Real.exp (αd / μd * τ) * m τ))
            = (μd * (1 / μd)) *
                ((-((αd / μd)) * Real.exp (-((αd / μd)) * t)) *
                  (∫ τ in (0 : ℝ)..t, Real.exp (αd / μd * τ) * m τ) +
                  (Real.exp (-((αd / μd)) * t) * Real.exp (αd / μd * t)) * m t) +
              αd * ((1 / μd) * (Real.exp (-((αd / μd)) * t) *
                ∫ τ in (0 : ℝ)..t, Real.exp (αd / μd * τ) * m τ)) := by ring
        _ = 1 * ((-((αd / μd)) * Real.exp (-((αd / μd)) * t)) *
                  (∫ τ in (0 : ℝ)..t, Real.exp (αd / μd * τ) * m τ) + 1 * m t) +
              αd * ((1 / μd) * (Real.exp (-((αd / μd)) * t) *
                ∫ τ in (0 : ℝ)..t, Real.exp (αd / μd * τ) * m τ)) := by
            rw [mul_one_div_cancel hμd, hexp_cancel]
        _ = m t := by ring
    exact h1

/-- Equations `(5.36)`–`(5.38)`: for `μ = 0` and `α, α_d, μ_d > 0`, under a step torsion `m₀`,
* `u(t) = (1/α) m₀ + (1/α_d)(1 - e^{-(α_d/μ_d) t}) m₀`,
* `u_d(t) = (1/α_d)(1 - e^{-(α_d/μ_d) t}) m₀`,
* for `m₀ > 0`, both `u(t)` and `u_d(t)` are strictly increasing in `t` and converge to the same
  asymptotic values `((α + α_d)/(α α_d)) m₀` and `(1/α_d) m₀` as in `(5.31)`. -/
theorem zeroViscStepCreep_eq_and_tendsto {α αd μd m₀ : ℝ}
    (hα : 0 < α) (hαd : 0 < αd) (hμd : 0 < μd) :
    (∀ t : ℝ, zeroViscCreepTwist α αd μd (fun _ ↦ m₀) t =
      (1 / α) * m₀ + (1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀) ∧
    (∀ t : ℝ, zeroViscCreepNatTwist αd μd (fun _ ↦ m₀) t =
      (1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀) ∧
    (0 < m₀ → StrictMono (zeroViscCreepTwist α αd μd (fun _ ↦ m₀)) ∧
      StrictMono (zeroViscCreepNatTwist αd μd (fun _ ↦ m₀))) ∧
    Tendsto (zeroViscCreepTwist α αd μd (fun _ ↦ m₀)) atTop
      (nhds (((α + αd) / (α * αd)) * m₀)) ∧
    Tendsto (zeroViscCreepNatTwist αd μd (fun _ ↦ m₀)) atTop
      (nhds ((1 / αd) * m₀)) := by
  have hud_eq : ∀ t : ℝ, zeroViscCreepNatTwist αd μd (fun _ ↦ m₀) t =
      (1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀ := by
    intro t
    let k : ℝ := αd / μd
    have hk0 : k ≠ 0 := div_ne_zero hαd.ne' hμd.ne'
    have hprim : ∀ x ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun τ ↦ k⁻¹ * Real.exp (-k * (t - τ)) * m₀)
          (Real.exp (-k * (t - x)) * m₀) x := by
      intro x _
      have h1 : HasDerivAt (fun τ ↦ -k * (t - τ)) k x := by
        simpa using ((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul (-k)
      have h2 : HasDerivAt (fun τ ↦ Real.exp (-k * (t - τ))) (Real.exp (-k * (t - x)) * k) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-k * (t - x))).comp x h1
      convert (h2.const_mul k⁻¹).mul_const m₀ using 1
      field_simp [hk0]
    unfold zeroViscCreepNatTwist
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      (((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul
        continuous_const).intervalIntegrable 0 t)]
    dsimp only [k]
    rw [sub_self, mul_zero, Real.exp_zero, sub_zero]
    field_simp [hk0, hαd.ne', hμd.ne']
  have hu_eq : ∀ t : ℝ, zeroViscCreepTwist α αd μd (fun _ ↦ m₀) t =
      (1 / α) * m₀ + (1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀ := by
    intro t
    unfold zeroViscCreepTwist
    rw [hud_eq t]
  have hk_pos : 0 < αd / μd := div_pos hαd hμd
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-(αd / μd) * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk_pos))
  refine ⟨hu_eq, hud_eq, ?_, ?_, ?_⟩
  · intro hm₀
    have hud_mono : StrictMono (zeroViscCreepNatTwist αd μd (fun _ ↦ m₀)) := by
      intro t₁ t₂ hlt
      rw [hud_eq t₁, hud_eq t₂]
      have hc : 0 < (1 / αd) * m₀ := mul_pos (one_div_pos.mpr hαd) hm₀
      have hexp_lt : Real.exp (-(αd / μd) * t₂) < Real.exp (-(αd / μd) * t₁) := by
        rw [Real.exp_lt_exp]; nlinarith
      nlinarith
    refine ⟨fun t₁ t₂ hlt ↦ ?_, hud_mono⟩
    have h1 := hud_mono hlt
    rw [hu_eq t₁, hu_eq t₂]
    rw [hud_eq t₁, hud_eq t₂] at h1
    linarith
  · have h1 : Tendsto
        (fun t : ℝ ↦ (1 / α) * m₀ + (1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀)
        atTop (nhds ((1 / α) * m₀ + (1 / αd) * (1 - 0) * m₀)) :=
      tendsto_const_nhds.add
        ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp_lim)).mul_const m₀)
    have hlim_eq : (1 / α) * m₀ + (1 / αd) * (1 - 0) * m₀ = ((α + αd) / (α * αd)) * m₀ := by
      field_simp [hα.ne', hαd.ne']
      ring
    rw [hlim_eq] at h1
    exact h1.congr fun t ↦ (hu_eq t).symm
  · have h1 : Tendsto (fun t : ℝ ↦ (1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀)
        atTop (nhds ((1 / αd) * (1 - 0) * m₀)) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp_lim)).mul_const m₀
    simpa using h1.congr fun t ↦ (hud_eq t).symm

/-- Equations `(5.36)`–`(5.37)` for the Heaviside step torsion `m(τ) = m₀ * heaviside τ`:
when `μ = 0`, `zeroViscCreepTwist` and `zeroViscCreepNatTwist` vanish for `t < 0` and equal the
closed-form step expressions `(1/α) m₀ + (1/α_d)(1 - e^{-(α_d/μ_d) t}) m₀` and
`(1/α_d)(1 - e^{-(α_d/μ_d) t}) m₀` for `t ≥ 0`. -/
theorem zeroViscStepCreep_heaviside_eq {α αd μd m₀ : ℝ}
    (hα : 0 < α) (hαd : 0 < αd) (hμd : 0 < μd) :
    let m_step : ℝ → ℝ := fun τ ↦ m₀ * heaviside τ
    (∀ t < 0, zeroViscCreepTwist α αd μd m_step t = 0 ∧
      zeroViscCreepNatTwist αd μd m_step t = 0) ∧
    (∀ t ≥ 0,
      zeroViscCreepTwist α αd μd m_step t =
        (1 / α) * m₀ + (1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀ ∧
      zeroViscCreepNatTwist αd μd m_step t =
        (1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀) := by
  intro m_step
  have hstep_base := zeroViscStepCreep_eq_and_tendsto (m₀ := m₀) hα hαd hμd
  have hud_nonneg : ∀ t ≥ 0, zeroViscCreepNatTwist αd μd m_step t =
      zeroViscCreepNatTwist αd μd (fun _ ↦ m₀) t := by
    intro t ht
    unfold zeroViscCreepNatTwist
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hae] with τ hτ0 hτ
    have hτ_pos : 0 < τ := lt_of_le_of_ne (Set.uIoc_of_le ht ▸ hτ).1.le hτ0.symm
    dsimp only [m_step]
    rw [heaviside_def, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hτ_pos.le h).elim, mul_one]
  refine ⟨?_, ?_⟩
  · intro t ht
    have hnat : zeroViscCreepNatTwist αd μd m_step t = 0 := by
      unfold zeroViscCreepNatTwist
      have hint : ∫ τ in t..(0 : ℝ), Real.exp (-(αd / μd) * (t - τ)) * m_step τ = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)),
          intervalIntegral.integral_zero]
        have hae : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) := ae_iff.mpr (by simp)
        filter_upwards [hae] with τ hτ0 hτ
        have hτ_neg : τ < 0 := lt_of_le_of_ne (Set.uIoc_of_le ht.le ▸ hτ).2 hτ0
        dsimp only [m_step]
        rw [heaviside_def, ite_eq_left_iff.mpr fun h ↦ (h hτ_neg).elim, mul_zero, mul_zero]
      rw [intervalIntegral.integral_symm, hint, neg_zero, mul_zero]
    refine ⟨?_, hnat⟩
    dsimp only [zeroViscCreepTwist, m_step]
    rw [heaviside_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim, mul_zero, mul_zero, hnat, add_zero]
  · intro t ht
    have hnat := (hud_nonneg t ht).trans (hstep_base.2.1 t)
    refine ⟨?_, hnat⟩
    dsimp only [zeroViscCreepTwist, m_step]
    rw [heaviside_def, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht h).elim, mul_one, hnat]

/-- Pointwise and distributional step-history limits when `μ = 0` (`EvolvingNatConfigSCRod.tex`
lines `1387-1392`): for any sequence of continuous step-regularizing torsion histories `m_n`
(`m_n(τ) = 0` for `τ ≤ 0`, `m_n(τ) = m₀` for `τ ≥ 1/(n+1)`, `|m_n(τ)| ≤ |m₀|`):
1. `zeroViscCreepTwist α αd μd (m n) t` and `zeroViscCreepNatTwist αd μd (m n) t` converge
   pointwise for every `t > 0` to `(1/α) m₀ + (1/α_d)(1 - e^{-(α_d/μ_d) t}) m₀` and
   `(1/α_d)(1 - e^{-(α_d/μ_d) t}) m₀` (and equal `0` for `t ≤ 0`);
2. both sequences converge in the sense of distributions on `(-R, R)` (for any `R > 0` and
   continuous test function `φ`) to the integrals over `(0, R)` against `(5.36)`–`(5.37)`. -/
theorem zeroViscStepCreep_limit_and_distribution
    {α αd μd m₀ : ℝ} (hα : 0 < α) (hαd : 0 < αd) (hμd : 0 < μd)
    {m : ℕ → ℝ → ℝ}
    (hm_cont : ∀ n, Continuous (m n))
    (hm_neg : ∀ n τ, τ ≤ 0 → m n τ = 0)
    (hm_pos : ∀ (n : ℕ) (τ : ℝ), (1 : ℝ) / ((n : ℝ) + 1) ≤ τ → m n τ = m₀)
    (hm_bound : ∀ n τ, |m n τ| ≤ |m₀|) :
    (∀ t ≤ 0, ∀ n, zeroViscCreepTwist α αd μd (m n) t = 0 ∧
      zeroViscCreepNatTwist αd μd (m n) t = 0) ∧
    (∀ t > 0,
      Tendsto (fun n ↦ zeroViscCreepTwist α αd μd (m n) t) atTop
        (nhds ((1 / α) * m₀ + (1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀)) ∧
      Tendsto (fun n ↦ zeroViscCreepNatTwist αd μd (m n) t) atTop
        (nhds ((1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀))) ∧
    (∀ (R : ℝ), 0 < R → ∀ (φ : ℝ → ℝ), Continuous φ →
      Tendsto (fun n ↦ ∫ t in (-R)..R, zeroViscCreepTwist α αd μd (m n) t * φ t) atTop
        (nhds (∫ t in (0 : ℝ)..R,
          ((1 / α) * m₀ + (1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀) * φ t)) ∧
      Tendsto (fun n ↦ ∫ t in (-R)..R, zeroViscCreepNatTwist αd μd (m n) t * φ t) atTop
        (nhds (∫ t in (0 : ℝ)..R,
          ((1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀) * φ t))) := by
  have hvan_nat : ∀ t ≤ 0, ∀ n, zeroViscCreepNatTwist αd μd (m n) t = 0 := fun t ht n ↦ by
    unfold zeroViscCreepNatTwist
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp
    · have hint : ∫ τ in t..(0 : ℝ), Real.exp (-(αd / μd) * (t - τ)) * m n τ = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)),
          intervalIntegral.integral_zero]
        have hae : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) := ae_iff.mpr (by simp)
        filter_upwards [hae] with τ hτ0 hτ
        simp [hm_neg n τ (lt_of_le_of_ne (Set.uIoc_of_le hlt.le ▸ hτ).2 hτ0).le]
      rw [intervalIntegral.integral_symm, hint, neg_zero, mul_zero]
  have hvan : ∀ t ≤ 0, ∀ n, zeroViscCreepTwist α αd μd (m n) t = 0 ∧
      zeroViscCreepNatTwist αd μd (m n) t = 0 := fun t ht n ↦
    ⟨by simp [zeroViscCreepTwist, hm_neg n t ht, hvan_nat t ht n], hvan_nat t ht n⟩
  have hstep_base := zeroViscStepCreep_eq_and_tendsto (m₀ := m₀) hα hαd hμd
  have hpt_nat : ∀ t > 0, Tendsto (fun n ↦ zeroViscCreepNatTwist αd μd (m n) t) atTop
      (nhds ((1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀)) := by
    intro t ht
    rw [← hstep_base.2.1 t]
    unfold zeroViscCreepNatTwist
    refine Tendsto.const_mul (1 / μd) ?_
    have hdiff : Tendsto (fun n : ℕ ↦
        (∫ τ in (0 : ℝ)..t, Real.exp (-(αd / μd) * (t - τ)) * m n τ) -
        (∫ τ in (0 : ℝ)..t, Real.exp (-(αd / μd) * (t - τ)) * m₀)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ᶠ n : ℕ in atTop,
          ‖(∫ τ in (0 : ℝ)..t, Real.exp (-(αd / μd) * (t - τ)) * m n τ) -
            (∫ τ in (0 : ℝ)..t, Real.exp (-(αd / μd) * (t - τ)) * m₀)‖ ≤
          (2 * |m₀|) * ((1 : ℝ) / ((n : ℝ) + 1)) := by
        filter_upwards [eventually_one_div_add_le ht] with n hn_lt_t
        have hn_pos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hker : Continuous (fun τ ↦ Real.exp (-(αd / μd) * (t - τ))) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
        have hker_m : IntervalIntegrable
            (fun τ ↦ Real.exp (-(αd / μd) * (t - τ)) * m n τ) volume 0 t :=
          (hker.mul (hm_cont n)).intervalIntegrable 0 t
        have hker_c : IntervalIntegrable
            (fun τ ↦ Real.exp (-(αd / μd) * (t - τ)) * m₀) volume 0 t :=
          (hker.mul continuous_const).intervalIntegrable 0 t
        have hsub_int : ∀ a b, IntervalIntegrable
            (fun τ ↦ Real.exp (-(αd / μd) * (t - τ)) * m n τ -
              Real.exp (-(αd / μd) * (t - τ)) * m₀) volume a b := fun a b ↦
          ((hker.mul (hm_cont n)).sub (hker.mul continuous_const)).intervalIntegrable a b
        rw [← intervalIntegral.integral_sub hker_m hker_c,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hsub_int 0 ((1 : ℝ) / ((n : ℝ) + 1)))
            (hsub_int ((1 : ℝ) / ((n : ℝ) + 1)) t)]
        have htail : ∫ τ in ((1 : ℝ) / ((n : ℝ) + 1))..t,
            (Real.exp (-(αd / μd) * (t - τ)) * m n τ -
             Real.exp (-(αd / μd) * (t - τ)) * m₀) = 0 := by
          rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)),
            intervalIntegral.integral_zero]
          filter_upwards with τ hτ
          rw [hm_pos n τ (Set.uIoc_of_le hn_lt_t ▸ hτ).1.le, sub_self]
        rw [htail, add_zero]
        have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun τ ↦ Real.exp (-(αd / μd) * (t - τ)) * m n τ -
            Real.exp (-(αd / μd) * (t - τ)) * m₀)
          (C := 2 * |m₀|) (a := 0) (b := (1 : ℝ) / ((n : ℝ) + 1)) fun τ hτ ↦ ?_
        · have hpos_den : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          simpa [Real.norm_eq_abs, abs_of_pos hpos_den, mul_comm] using hnorm_le
        · have hτ_le : τ ≤ t := (Set.uIoc_of_le hn_pos.le ▸ hτ).2.trans hn_lt_t
          have hexp_le : Real.exp (-(αd / μd) * (t - τ)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [div_pos hαd hμd]
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-(αd / μd) * (t - τ)) * |m n τ - m₀|
              ≤ 1 * (2 * |m₀|) := mul_le_mul hexp_le
                (by linarith [abs_sub (m n τ) m₀, hm_bound n τ]) (abs_nonneg _) zero_le_one
            _ = 2 * |m₀| := one_mul _
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
        (by simpa only [mul_zero] using
          (tendsto_const_nhds (x := 2 * |m₀|)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa using hdiff.add_const (∫ τ in (0 : ℝ)..t, Real.exp (-(αd / μd) * (t - τ)) * m₀)
  have hpt : ∀ t > 0,
      Tendsto (fun n ↦ zeroViscCreepTwist α αd μd (m n) t) atTop
        (nhds ((1 / α) * m₀ + (1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀)) ∧
      Tendsto (fun n ↦ zeroViscCreepNatTwist αd μd (m n) t) atTop
        (nhds ((1 / αd) * (1 - Real.exp (-(αd / μd) * t)) * m₀)) := fun t ht ↦
    ⟨(tendsto_const_nhds.mul (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_one_div_add_le ht] with n hn; exact (hm_pos n t hn).symm))).add
      (hpt_nat t ht), hpt_nat t ht⟩
  refine ⟨hvan, hpt, fun R hR φ hφ ↦ ?_⟩
  have hcont_nat : ∀ n, Continuous (zeroViscCreepNatTwist αd μd (m n)) := fun n ↦
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_zeroViscCreep hα.ne' hμd.ne' (hm_cont n) t).2.choose_spec.1.continuousAt
  have hcont_u : ∀ n, Continuous (zeroViscCreepTwist α αd μd (m n)) := fun n ↦
    (continuous_const.mul (hm_cont n)).add (hcont_nat n)
  obtain ⟨Cφ, hCφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuousOn : ContinuousOn φ (Set.Icc 0 R))
  let Bφ := max Cφ 0
  have hud_bd : ∀ n, ∀ t ∈ Set.Icc (0 : ℝ) R,
      |zeroViscCreepNatTwist αd μd (m n) t| ≤ (1 / μd) * (R * |m₀|) := fun n t ht ↦ by
    unfold zeroViscCreepNatTwist
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hμd)]
    gcongr
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun τ ↦ Real.exp (-(αd / μd) * (t - τ)) * m n τ)
      (C := |m₀|) (a := 0) (b := t) fun τ hτ ↦ by
        have hexp_le : Real.exp (-(αd / μd) * (t - τ)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [div_pos hαd hμd, (Set.uIoc_of_le ht.1 ▸ hτ).2]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-(αd / μd) * (t - τ)) * |m n τ|
            ≤ 1 * |m₀| := mul_le_mul hexp_le (hm_bound n τ) (abs_nonneg _) zero_le_one
          _ = |m₀| := one_mul _
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _))
  have hsplit_int : ∀ (f : ℕ → ℝ → ℝ), (∀ n, Continuous (f n)) →
      (∀ t ≤ 0, ∀ n, f n t = 0) →
      ∀ n, (∫ t in (-R)..R, f n t * φ t) = ∫ t in (0 : ℝ)..R, f n t * φ t :=
    fun f hfc hf0 n ↦ by
      have hInt : ∀ a b, IntervalIntegrable (fun t ↦ f n t * φ t) volume a b := fun a b ↦
        ((hfc n).mul hφ).intervalIntegrable a b
      rw [← intervalIntegral.integral_add_adjacent_intervals (hInt (-R) 0) (hInt 0 R)]
      have h0 : ∫ t in (-R)..(0 : ℝ), f n t * φ t = 0 := by
        rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)),
          intervalIntegral.integral_zero]
        filter_upwards with t ht
        rw [hf0 t (Set.uIoc_of_le (neg_nonpos.mpr hR.le) ▸ ht).2 n, zero_mul]
      rw [h0, zero_add]
  refine ⟨?_, ?_⟩
  · simp_rw [hsplit_int (fun n ↦ zeroViscCreepTwist α αd μd (m n)) hcont_u
      (fun t ht n ↦ (hvan t ht n).1)]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ ((1 / α) * |m₀| + (1 / μd) * (R * |m₀|)) * Bφ)
      (Eventually.of_forall fun n ↦ ((hcont_u n).mul hφ).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ?_) intervalIntegrable_const ?_
    · filter_upwards with t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) R :=
        ⟨(Set.uIoc_of_le hR.le ▸ ht).1.le, (Set.uIoc_of_le hR.le ▸ ht).2⟩
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ ((hCφ t ht_mem).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
      unfold zeroViscCreepTwist
      calc |(1 / α) * m n t + zeroViscCreepNatTwist αd μd (m n) t|
          ≤ |(1 / α) * m n t| + |zeroViscCreepNatTwist αd μd (m n) t| := abs_add_le _ _
        _ = (1 / α) * |m n t| + |zeroViscCreepNatTwist αd μd (m n) t| := by
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hα)]
        _ ≤ (1 / α) * |m₀| + (1 / μd) * (R * |m₀|) :=
            add_le_add (mul_le_mul_of_nonneg_left (hm_bound n t) (by positivity))
              (hud_bd n t ht_mem)
    · filter_upwards with t ht
      exact (hpt t (Set.uIoc_of_le hR.le ▸ ht).1).1.mul tendsto_const_nhds
  · simp_rw [hsplit_int (fun n ↦ zeroViscCreepNatTwist αd μd (m n)) hcont_nat hvan_nat]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ ((1 / μd) * (R * |m₀|)) * Bφ)
      (Eventually.of_forall fun n ↦ ((hcont_nat n).mul hφ).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ?_) intervalIntegrable_const ?_
    · filter_upwards with t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) R :=
        ⟨(Set.uIoc_of_le hR.le ▸ ht).1.le, (Set.uIoc_of_le hR.le ▸ ht).2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hud_bd n t ht_mem) ((hCφ t ht_mem).trans (le_max_left _ _))
        (abs_nonneg _) (by positivity)
    · filter_upwards with t ht
      exact (hpt_nat t (Set.uIoc_of_le hR.le ▸ ht).1).mul tendsto_const_nhds

end Papers.arxiv_2304_04633
