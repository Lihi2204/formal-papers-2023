module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anvar Reyimberganov, "Integration of the
   nonlinear Schrödinger equation with a self-consistent source and nonzero boundary
   conditions", arXiv:2301.04588v1, https://arxiv.org/abs/2301.04588. Original paper copyright (c)
   2023 Anvar Reyimberganov, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04588.EvolutionCaseA
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 4.2: Evolution Equations Under Condition (B) and Theorem 2

## Source correspondence
- Reference: Anvar Reyimberganov, *Integration of the nonlinear Schrödinger equation with a
  self-consistent source and nonzero boundary conditions*, `arXiv:2301.04588v1` (2023), Section 4.2
  (`main.tex`, lines 452–570).
- Symplectic pairing and Eq. `\label{ZEqnNum951420}` (`main.tex:455–469`): `sigma3Pairing_pauli1`,
  `alpha_eq_of_conditionB`, `star_alpha_eq_of_alpha`, `star_alpha_eq_of_conditionB`.
- Asymptotic source cancellation and Eq. `\label{ZEqnNum355034}` (`main.tex:471–498`):
  `sourceAsympPlusMat`, `sourceAsympPlusConjMat`, `sourceAsympMinusMat`, `sourceAsympMinusConjMat`,
  `sourceAsympPlus_add_eq_zero`, `sourceAsympMinus_add_eq_zero`,
  `tendsto_source_pair_add_zero_atTop`, `tendsto_source_pair_add_zero_atBot`,
  `laxEvolutionMat_eq_caseB_atTop`, `laxEvolutionMat_eq_caseB_atBot`.
- Bound-state evolution (`main.tex:525–562`, Eqs. `\label{ZEqnNum112089}`–`\label{ZEqnNum889349}`):
  `vecInvolution_G_caseB`, `eq_star_adot_of_symm`, `caseBGammaPlus`, `caseBGammaMinus`,
  `caseBGammaPlus_mul_star_caseBGammaMinus`, `wronskian_vecInvolution_hm_eq_zero`,
  `term_inl_caseB`, `term_inr_caseB`, `tendsto_source_diff_at_eigenvalue`,
  `curlyHm_eq_left_caseB`, `curlyHm_eq_caseB`, `deriv_c_caseB`, `evolution_c_caseB`.
- **Theorem 2** (`\label{thm2}`, `main.tex:565–570`): sharp repaired `theorem2_evolution_caseB`
  and counterexamples `theorem2_literal_eq_false_at_zero`, `theorem2_literal_eq_counterexample` to
  the literal display on `main.tex:569`. All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2301_04588

open Complex Matrix MeasureTheory Filter Topology

public section
noncomputable section

/-! ### Symplectic pairing, discrete momentum, and source amplitude under Condition (B) -/

/-- Relating the $\sigma_3$-symplectic pairing with $\sigma_1$ to the Wronskian determinant:
$(\sigma_1 v)^T \sigma_3 w = -\det(v, w)$. -/
@[simp]
theorem sigma3Pairing_pauli1 (v w : Fin 2 → ℂ) :
    sigma3Pairing (pauli1 *ᵥ v) w = -wronskian v w := by
  conv_lhs => rw [← eta_vecTwo v, pauli1_mulVec_vecTwo]
  rw [sigma3Pairing_def, wronskian_apply, vecTwo_zero, vecTwo_one]; ring

private theorem s3_add_l (u v w : Fin 2 → ℂ) :
    sigma3Pairing (u + v) w = sigma3Pairing u w + sigma3Pairing v w := by
  simp only [sigma3Pairing_def, Pi.add_apply]; ring
private theorem s3_smul_l (c : ℂ) (u v : Fin 2 → ℂ) :
    sigma3Pairing (c • u) v = c * sigma3Pairing u v := by
  simp only [sigma3Pairing_def, Pi.smul_apply, smul_eq_mul]; ring
private theorem s3_smul_r (c : ℂ) (u v : Fin 2 → ℂ) :
    sigma3Pairing u (c • v) = c * sigma3Pairing u v := by
  simp only [sigma3Pairing_def, Pi.smul_apply, smul_eq_mul]; ring
private theorem wr_smul_l (c : ℂ) (u v : Fin 2 → ℂ) :
    wronskian (c • u) v = c * wronskian u v := by
  simp only [wronskian_apply, Pi.smul_apply, smul_eq_mul]; ring
private theorem wr_self (u : Fin 2 → ℂ) : wronskian u u = 0 := by rw [wronskian_apply]; ring
private theorem wr_swap (u v : Fin 2 → ℂ) : wronskian u v = -wronskian v u := by
  rw [wronskian_apply, wronskian_apply]; ring
private theorem vecInv_pauli1 (v : Fin 2 → ℂ) :
    vecInvolution (pauli1 *ᵥ v) = pauli1 *ᵥ vecInvolution v := by
  conv_lhs => rw [← eta_vecTwo v, pauli1_mulVec_vecTwo, vecInvolution_vecTwo]
  conv_rhs => rw [← eta_vecTwo v, vecInvolution_vecTwo, pauli1_mulVec_vecTwo]
private theorem star_p_eq (ρ ξn : ℝ) : star (discreteP ρ ξn) = -discreteP ρ ξn := by
  simp only [discreteP_def, star_mul, Complex.star_def, conj_I, conj_ofReal]; ring
private theorem sq_sub_pos (P : BoundaryParams) {ξn : ℝ} (hξ : ξn ∈ Set.Ioo (-P.ρ) P.ρ) :
    0 < P.ρ ^ 2 - ξn ^ 2 := by
  have : 0 < (P.ρ - ξn) * (P.ρ + ξn) := mul_pos (sub_pos.mpr hξ.2) (by linarith [hξ.1]); linarith
private theorem p_ne_zero (P : BoundaryParams) {ξn : ℝ} (hξ : ξn ∈ Set.Ioo (-P.ρ) P.ρ) :
    discreteP P.ρ ξn ≠ 0 := by
  rw [discreteP_def]
  exact mul_ne_zero I_ne_zero
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (sq_sub_pos P hξ))))
private theorem xi_prod_eq (P : BoundaryParams) {ξn : ℝ} (hξ : ξn ∈ Set.Ioo (-P.ρ) P.ρ) :
    ((ξn : ℂ) - discreteP P.ρ ξn) * ((ξn : ℂ) + discreteP P.ρ ξn) = (P.ρ : ℂ) ^ 2 := by
  have hsq : discreteP P.ρ ξn ^ 2 = (ξn : ℂ) ^ 2 - (P.ρ : ℂ) ^ 2 := by
    rw [discreteP_def, mul_pow, I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (le_of_lt (sq_sub_pos P hξ))]; push_cast; ring
  linear_combination -hsq
private theorem xi_pm_p_ne (P : BoundaryParams) {ξn : ℝ} (hξ : ξn ∈ Set.Ioo (-P.ρ) P.ρ) :
    (ξn : ℂ) - discreteP P.ρ ξn ≠ 0 ∧ (ξn : ℂ) + discreteP P.ρ ξn ≠ 0 := by
  have hρ2 : (P.ρ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt P.hρ))
  exact ⟨fun h0 ↦ hρ2 (by simpa [h0] using (xi_prod_eq P hξ).symm),
    fun h0 ↦ hρ2 (by simpa [h0] using (xi_prod_eq P hξ).symm)⟩

/-- Source amplitude $\alpha_n = -\frac{\rho^2}{2 p_n (\xi_n - p_n)} B_n$ under Condition (B). -/
theorem alpha_eq_of_conditionB (P : BoundaryParams) {ξn : ℝ} (hξ : ξn ∈ Set.Ioo (-P.ρ) P.ρ)
    {Fn Gn φn ψn hn : Fin 2 → ℂ} {αn βn adot cn : ℂ} {Bn : ℝ} (hc : cn ≠ 0) (hF : Fn = αn • ψn)
    (hG : Gn = (βn / adot) • (pauli1 *ᵥ φn) + pauli1 *ᵥ hn) (hφ : φn = cn • ψn)
    (hwr : wronskian φn hn =
      -(2 * discreteP P.ρ ξn * ((ξn : ℂ) - discreteP P.ρ ξn) / (P.ρ : ℂ) ^ 2) * cn)
    (hB : sigma3Pairing Gn Fn = (Bn : ℂ)) :
    αn = -((P.ρ : ℂ) ^ 2 / (2 * discreteP P.ρ ξn * ((ξn : ℂ) - discreteP P.ρ ξn))) * (Bn : ℂ) := by
  have hwr_ψ : wronskian ψn hn =
      -(2 * discreteP P.ρ ξn * ((ξn : ℂ) - discreteP P.ρ ξn) / (P.ρ : ℂ) ^ 2) :=
    mul_right_cancel₀ hc (by rw [hφ, wr_smul_l] at hwr; linear_combination hwr)
  have hpair : sigma3Pairing Gn Fn = αn * wronskian ψn hn := by
    rw [hG, hF, s3_add_l, s3_smul_l, s3_smul_r, s3_smul_r, sigma3Pairing_pauli1,
      sigma3Pairing_pauli1, hφ, wr_smul_l, wr_self, wr_swap hn ψn]; ring
  rw [hpair, hwr_ψ] at hB; rw [← hB]
  field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt P.hρ), p_ne_zero P hξ, (xi_pm_p_ne P hξ).1]

/-- Conjugate source amplitude $\alpha_n^* = \frac{\rho^2}{2 p_n (\xi_n + p_n)} B_n$. -/
theorem star_alpha_eq_of_alpha (P : BoundaryParams) {ξn : ℝ} {αn : ℂ} {Bn : ℝ}
    (hα : αn =
      -((P.ρ : ℂ) ^ 2 / (2 * discreteP P.ρ ξn * ((ξn : ℂ) - discreteP P.ρ ξn))) * (Bn : ℂ)) :
    star αn =
      ((P.ρ : ℂ) ^ 2 / (2 * discreteP P.ρ ξn * ((ξn : ℂ) + discreteP P.ρ ξn))) * (Bn : ℂ) := by
  rw [hα, star_mul, star_neg, star_div₀, star_pow, star_mul, star_mul, star_sub, star_ofNat,
    star_p_eq, Complex.star_def, conj_ofReal, conj_ofReal, conj_ofReal,
    show ((ξn : ℂ) - -discreteP P.ρ ξn) * (-discreteP P.ρ ξn * 2) =
      -(2 * discreteP P.ρ ξn * ((ξn : ℂ) + discreteP P.ρ ξn)) by ring, div_neg, neg_neg]; ring

/-- Combined Condition (B) formula for the conjugate amplitude $\alpha_n^*$. -/
theorem star_alpha_eq_of_conditionB (P : BoundaryParams) {ξn : ℝ} (hξ : ξn ∈ Set.Ioo (-P.ρ) P.ρ)
    {Fn Gn φn ψn hn : Fin 2 → ℂ} {αn βn adot cn : ℂ} {Bn : ℝ} (hc : cn ≠ 0) (hF : Fn = αn • ψn)
    (hG : Gn = (βn / adot) • (pauli1 *ᵥ φn) + pauli1 *ᵥ hn) (hφ : φn = cn • ψn)
    (hwr : wronskian φn hn =
      -(2 * discreteP P.ρ ξn * ((ξn : ℂ) - discreteP P.ρ ξn) / (P.ρ : ℂ) ^ 2) * cn)
    (hB : sigma3Pairing Gn Fn = (Bn : ℂ)) :
    star αn =
      ((P.ρ : ℂ) ^ 2 / (2 * discreteP P.ρ ξn * ((ξn : ℂ) + discreteP P.ρ ξn))) * (Bn : ℂ) :=
  star_alpha_eq_of_alpha P (alpha_eq_of_conditionB P hξ hc hF hG hφ hwr hB)

/-! ### Asymptotic source cancellation $F_n \phi_n^\pm + F_{N+n} \phi_{N+n}^\pm \to 0$ -/

/-- Right-asymptotic coefficient matrix for $F_n \phi_n^+$. -/
def sourceAsympPlusMat (P : BoundaryParams) (ξn t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let p := discreteP P.ρ ξn
  let e := Complex.exp (I * (P.αPlus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))
  matrixTwo (((ξn : ℂ) - p) ^ 2 / (P.ρ : ℂ) ^ 2) (-I * ((ξn : ℂ) - p) / (P.ρ : ℂ) * star e)
    (I * ((ξn : ℂ) - p) / (P.ρ : ℂ) * e) 1

theorem sourceAsympPlusMat_def (P : BoundaryParams) (ξn t : ℝ) :
    sourceAsympPlusMat P ξn t = matrixTwo (((ξn : ℂ) - discreteP P.ρ ξn) ^ 2 / (P.ρ : ℂ) ^ 2)
      (-I * ((ξn : ℂ) - discreteP P.ρ ξn) / (P.ρ : ℂ) *
        star (Complex.exp (I * (P.αPlus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))))
      (I * ((ξn : ℂ) - discreteP P.ρ ξn) / (P.ρ : ℂ) *
        Complex.exp (I * (P.αPlus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))) 1 := by rfl

/-- Right-asymptotic coefficient matrix for $F_{N+n} \phi_{N+n}^+$. -/
def sourceAsympPlusConjMat (P : BoundaryParams) (ξn t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let p := discreteP P.ρ ξn
  let e := Complex.exp (I * (P.αPlus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))
  matrixTwo 1 (-I * ((ξn : ℂ) + p) / (P.ρ : ℂ) * star e)
    (I * ((ξn : ℂ) + p) / (P.ρ : ℂ) * e) (((ξn : ℂ) + p) ^ 2 / (P.ρ : ℂ) ^ 2)

theorem sourceAsympPlusConjMat_def (P : BoundaryParams) (ξn t : ℝ) :
    sourceAsympPlusConjMat P ξn t = matrixTwo 1
      (-I * ((ξn : ℂ) + discreteP P.ρ ξn) / (P.ρ : ℂ) *
        star (Complex.exp (I * (P.αPlus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))))
      (I * ((ξn : ℂ) + discreteP P.ρ ξn) / (P.ρ : ℂ) *
        Complex.exp (I * (P.αPlus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ)))
      (((ξn : ℂ) + discreteP P.ρ ξn) ^ 2 / (P.ρ : ℂ) ^ 2) := by rfl

/-- Left-asymptotic coefficient matrix for $F_n \phi_n^-$. -/
def sourceAsympMinusMat (P : BoundaryParams) (ξn t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let p := discreteP P.ρ ξn
  let e := Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))
  matrixTwo 1 (-I * ((ξn : ℂ) - p) / (P.ρ : ℂ) * star e)
    (I * ((ξn : ℂ) - p) / (P.ρ : ℂ) * e) (((ξn : ℂ) - p) ^ 2 / (P.ρ : ℂ) ^ 2)

theorem sourceAsympMinusMat_def (P : BoundaryParams) (ξn t : ℝ) :
    sourceAsympMinusMat P ξn t = matrixTwo 1
      (-I * ((ξn : ℂ) - discreteP P.ρ ξn) / (P.ρ : ℂ) *
        star (Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))))
      (I * ((ξn : ℂ) - discreteP P.ρ ξn) / (P.ρ : ℂ) *
        Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ)))
      (((ξn : ℂ) - discreteP P.ρ ξn) ^ 2 / (P.ρ : ℂ) ^ 2) := by rfl

/-- Left-asymptotic coefficient matrix for $F_{N+n} \phi_{N+n}^-$. -/
def sourceAsympMinusConjMat (P : BoundaryParams) (ξn t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let p := discreteP P.ρ ξn
  let e := Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))
  matrixTwo (((ξn : ℂ) + p) ^ 2 / (P.ρ : ℂ) ^ 2) (-I * ((ξn : ℂ) + p) / (P.ρ : ℂ) * star e)
    (I * ((ξn : ℂ) + p) / (P.ρ : ℂ) * e) 1

theorem sourceAsympMinusConjMat_def (P : BoundaryParams) (ξn t : ℝ) :
    sourceAsympMinusConjMat P ξn t = matrixTwo (((ξn : ℂ) + discreteP P.ρ ξn) ^ 2 / (P.ρ : ℂ) ^ 2)
      (-I * ((ξn : ℂ) + discreteP P.ρ ξn) / (P.ρ : ℂ) *
        star (Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))))
      (I * ((ξn : ℂ) + discreteP P.ρ ξn) / (P.ρ : ℂ) *
        Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))) 1 := by rfl

private theorem asymp_entry_cancel (P : BoundaryParams) {ξn : ℝ}
    (hξ : ξn ∈ Set.Ioo (-P.ρ) P.ρ) {αn e : ℂ} {Bn : ℝ}
    (hα : αn =
      -((P.ρ : ℂ) ^ 2 / (2 * discreteP P.ρ ξn * ((ξn : ℂ) - discreteP P.ρ ξn))) * (Bn : ℂ)) :
    (αn * (((ξn : ℂ) - discreteP P.ρ ξn) ^ 2 / (P.ρ : ℂ) ^ 2) + star αn * 1 = 0) ∧
    (αn * 1 + star αn * (((ξn : ℂ) + discreteP P.ρ ξn) ^ 2 / (P.ρ : ℂ) ^ 2) = 0) ∧
    (αn * (-I * ((ξn : ℂ) - discreteP P.ρ ξn) / (P.ρ : ℂ) * star e) +
      star αn * (-I * ((ξn : ℂ) + discreteP P.ρ ξn) / (P.ρ : ℂ) * star e) = 0) ∧
    (αn * (I * ((ξn : ℂ) - discreteP P.ρ ξn) / (P.ρ : ℂ) * e) +
      star αn * (I * ((ξn : ℂ) + discreteP P.ρ ξn) / (P.ρ : ℂ) * e) = 0) := by
  have hρ : (P.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.hρ)
  have hp := p_ne_zero P hξ; obtain ⟨hsub, hadd⟩ := xi_pm_p_ne P hξ
  rw [star_alpha_eq_of_alpha P hα, hα]
  refine ⟨?_, ?_, by field_simp [hρ, hp, hsub, hadd]; ring,
    by field_simp [hρ, hp, hsub, hadd]; ring⟩
  · rw [← xi_prod_eq P hξ]; field_simp [hp, hsub, hadd]; ring
  · rw [← xi_prod_eq P hξ]; field_simp [hp, hsub, hadd]; ring

/-- Exact right-asymptotic cancellation: $\alpha_n M_+ + \alpha_n^* \widetilde{M}_+ = 0$. -/
theorem sourceAsympPlus_add_eq_zero (P : BoundaryParams) {ξn : ℝ}
    (hξ : ξn ∈ Set.Ioo (-P.ρ) P.ρ) {αn : ℂ} {Bn : ℝ} (t : ℝ)
    (hα : αn =
      -((P.ρ : ℂ) ^ 2 / (2 * discreteP P.ρ ξn * ((ξn : ℂ) - discreteP P.ρ ξn))) * (Bn : ℂ)) :
    αn • sourceAsympPlusMat P ξn t + star αn • sourceAsympPlusConjMat P ξn t = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := asymp_entry_cancel P hξ
    (e := Complex.exp (I * (P.αPlus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))) hα
  rw [sourceAsympPlusMat_def, sourceAsympPlusConjMat_def, matrixTwo_smul, matrixTwo_smul,
    matrixTwo_add, ← matrixTwo_zero, matrixTwo_inj]; exact ⟨h1, h3, h4, h2⟩

/-- Exact left-asymptotic cancellation: $\alpha_n M_- + \alpha_n^* \widetilde{M}_- = 0$. -/
theorem sourceAsympMinus_add_eq_zero (P : BoundaryParams) {ξn : ℝ}
    (hξ : ξn ∈ Set.Ioo (-P.ρ) P.ρ) {αn : ℂ} {Bn : ℝ} (t : ℝ)
    (hα : αn =
      -((P.ρ : ℂ) ^ 2 / (2 * discreteP P.ρ ξn * ((ξn : ℂ) - discreteP P.ρ ξn))) * (Bn : ℂ)) :
    αn • sourceAsympMinusMat P ξn t + star αn • sourceAsympMinusConjMat P ξn t = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := asymp_entry_cancel P hξ
    (e := Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))) hα
  rw [sourceAsympMinusMat_def, sourceAsympMinusConjMat_def, matrixTwo_smul, matrixTwo_smul,
    matrixTwo_add, ← matrixTwo_zero, matrixTwo_inj]; exact ⟨h2, h3, h4, h1⟩

private theorem tendsto_pair_zero_aux {c αn : ℂ} {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ}
    {E T₁ T₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {l : Filter ℝ} (hcancel : αn • M₁ + star αn • M₂ = 0)
    (h₁ : ∀ i j : Fin 2, Tendsto (fun x ↦ (T₁ x - ((c * αn) • M₁) * pauli3 * E x) i j) l (𝓝 0))
    (h₂ : ∀ i j : Fin 2, Tendsto (fun x ↦
      (T₂ x - ((c * star αn) • M₂) * pauli3 * E x) i j) l (𝓝 0)) :
    ∀ i j : Fin 2, Tendsto (fun x ↦ (T₁ x + T₂ x) i j) l (𝓝 0) := fun i j ↦ by
  rw [show (fun x ↦ (T₁ x + T₂ x) i j) = fun x ↦ (T₁ x - ((c * αn) • M₁) * pauli3 * E x) i j +
      (T₂ x - ((c * star αn) • M₂) * pauli3 * E x) i j from funext fun x ↦ by
        have h0 : ((c * αn) • M₁) * pauli3 * E x + ((c * star αn) • M₂) * pauli3 * E x = 0 := by
          rw [← Matrix.add_mul, ← Matrix.add_mul, mul_smul, mul_smul, ← smul_add, hcancel,
            smul_zero, Matrix.zero_mul, Matrix.zero_mul]
        have hx := congrFun (congrFun h0 i) j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at hx ⊢
        linear_combination hx]
  simpa using (h₁ i j).add (h₂ i j)

/-- Pairwise $x \to +\infty$ source cancellation $F_n \phi_n^+ + F_{N+n} \phi_{N+n}^+ \to 0$. -/
theorem tendsto_source_pair_add_zero_atTop (P : BoundaryParams) {ξ ξn : ℝ}
    (hξn : ξn ∈ Set.Ioo (-P.ρ) P.ρ) {αn : ℂ} {Bn : ℝ} (t : ℝ)
    (T₁ T₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hα : αn =
      -((P.ρ : ℂ) ^ 2 / (2 * discreteP P.ρ ξn * ((ξn : ℂ) - discreteP P.ρ ξn))) * (Bn : ℂ))
    (h₁ : ∀ i j : Fin 2, Tendsto (fun x ↦ (T₁ x - ((I * αn / ((ξ : ℂ) - (ξn : ℂ))) •
      sourceAsympPlusMat P ξn t) * pauli3 * P.jostModelPlus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j)
      atTop (𝓝 0))
    (h₂ : ∀ i j : Fin 2, Tendsto (fun x ↦ (T₂ x - ((I * star αn / ((ξ : ℂ) - (ξn : ℂ))) •
      sourceAsympPlusConjMat P ξn t) * pauli3 * P.jostModelPlus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t)
      i j) atTop (𝓝 0)) :
    ∀ i j : Fin 2, Tendsto (fun x ↦ (T₁ x + T₂ x) i j) atTop (𝓝 0) :=
  tendsto_pair_zero_aux (c := I / ((ξ : ℂ) - (ξn : ℂ))) (sourceAsympPlus_add_eq_zero P hξn t hα)
    (fun i j ↦ by simpa only [div_mul_eq_mul_div] using h₁ i j)
    (fun i j ↦ by simpa only [div_mul_eq_mul_div] using h₂ i j)

/-- Pairwise $x \to -\infty$ source cancellation $F_n \phi_n^- + F_{N+n} \phi_{N+n}^- \to 0$. -/
theorem tendsto_source_pair_add_zero_atBot (P : BoundaryParams) {ξ ξn : ℝ}
    (hξn : ξn ∈ Set.Ioo (-P.ρ) P.ρ) {αn : ℂ} {Bn : ℝ} (t : ℝ)
    (T₁ T₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hα : αn =
      -((P.ρ : ℂ) ^ 2 / (2 * discreteP P.ρ ξn * ((ξn : ℂ) - discreteP P.ρ ξn))) * (Bn : ℂ))
    (h₁ : ∀ i j : Fin 2, Tendsto (fun x ↦ (T₁ x - ((-I * αn / ((ξ : ℂ) - (ξn : ℂ))) •
      sourceAsympMinusMat P ξn t) * pauli3 * P.jostModelMinus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t)
      i j) atBot (𝓝 0))
    (h₂ : ∀ i j : Fin 2, Tendsto (fun x ↦ (T₂ x - ((-I * star αn / ((ξ : ℂ) - (ξn : ℂ))) •
      sourceAsympMinusConjMat P ξn t) * pauli3 *
      P.jostModelMinus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atBot (𝓝 0)) :
    ∀ i j : Fin 2, Tendsto (fun x ↦ (T₁ x + T₂ x) i j) atBot (𝓝 0) :=
  tendsto_pair_zero_aux (c := -I / ((ξ : ℂ) - (ξn : ℂ))) (sourceAsympMinus_add_eq_zero P hξn t hα)
    (fun i j ↦ by simpa only [div_mul_eq_mul_div] using h₁ i j)
    (fun i j ↦ by simpa only [div_mul_eq_mul_div] using h₂ i j)

private theorem laxEvolutionMat_eq_caseB_aux (P : BoundaryParams) (N : ℕ) (u : ℝ → ℝ → ℂ)
    (αBdry ξ : ℝ) (F : Fin N → ℝ → ℝ → Fin 2 → ℂ) (f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (φ : (Fin N ⊕ Fin N) → ℝ → ℝ → Fin 2 → ℂ) (t : ℝ) (l : Filter ℝ) [l.NeBot]
    (hf : ∀ x, SatisfiesSpectralMatAt u (ξ : ℂ) (fun y ↦ f y t) x t)
    (hH : ∀ x, SatisfiesSpectralMatAt u (ξ : ℂ)
      (fun y ↦ laxEvolutionMat N u (ξ : ℂ) F f φ y t) x t) (hdet : (f 0 t).det ≠ 0)
    (hf_lim : ∀ i j : Fin 2, Tendsto (fun x ↦
      (f x t - jostModelMatrix P.ρ αBdry (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) l (𝓝 0))
    (hdt_lim : ∀ i j : Fin 2, Tendsto (fun x ↦ ((entrywiseDeriv (fun s ↦ f x s) t -
        zsTimeMatrix u (ξ : ℂ) x t * f x t) -
        (-(I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ)) •
          (jostModelMatrix P.ρ αBdry (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t * pauli3))) i j) l (𝓝 0))
    (hpair : ∀ (n : Fin N) (i j : Fin 2), Tendsto (fun x ↦ (outerMatrix (F n x t)
      (φ (Sum.inl n) x t) + outerMatrix (vecInvolution (F n x t)) (φ (Sum.inr n) x t)) i j)
      l (𝓝 0)) :
    ∀ x : ℝ, laxEvolutionMat N u (ξ : ℂ) F f φ x t =
      -(I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ)) • (f x t * pauli3) := by
  have hsum : ∀ (s : Finset (Fin N)) (i j : Fin 2), Tendsto (fun x ↦ ∑ n ∈ s, (outerMatrix (F n x t)
      (φ (Sum.inl n) x t) + outerMatrix (vecInvolution (F n x t)) (φ (Sum.inr n) x t)) i j)
      l (𝓝 0) := fun s i j ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simpa [Finset.sum_insert ha] using (hpair a i j).add ih
  set ω := I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ)
  set E : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun y ↦ jostModelMatrix P.ρ αBdry (ξ : ℂ) (spectralP P.ρ ξ : ℂ) y t
  have hH_lim : ∀ i j : Fin 2, Tendsto (fun x ↦
      (laxEvolutionMat N u (ξ : ℂ) F f φ x t - E x * ((-ω) • pauli3)) i j) l (𝓝 0) := fun i j ↦ by
    rw [show (fun x ↦ (laxEvolutionMat N u (ξ : ℂ) F f φ x t - E x * ((-ω) • pauli3)) i j) =
      fun x ↦ ((entrywiseDeriv (fun s ↦ f x s) t - zsTimeMatrix u (ξ : ℂ) x t * f x t) -
        (-ω • (E x * pauli3))) i j + ∑ n : Fin N, (outerMatrix (F n x t) (φ (Sum.inl n) x t) +
        outerMatrix (vecInvolution (F n x t)) (φ (Sum.inr n) x t)) i j from funext fun x ↦ by
          rw [laxEvolutionMat_def, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
          simp only [Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
            extSourceVec_inl, extSourceVec_inr]; ring]
    simpa using (hdt_lim i j).add (hsum Finset.univ i j)
  intro x
  simpa only [Matrix.mul_smul] using eq_mul_of_satisfiesSpectralMatAt_of_tendsto u (ξ : ℂ)
    (fun y ↦ f y t) (fun y ↦ laxEvolutionMat N u (ξ : ℂ) F f φ y t) E ((-ω) • pauli3) t l hf hH hdet
    ⟨max 1 (|ξ - spectralP P.ρ ξ| / |P.ρ|), Filter.Eventually.of_forall fun y i j ↦
      norm_jostModelMatrix_le_of_real P.ρ αBdry ξ (spectralP P.ρ ξ) y t i j⟩ hf_lim hH_lim x

/-- Asymptotic Lax evolution $H^+ = -(i\rho^2 + 2i\xi p) f^+ \sigma_3$ under Condition (B). -/
theorem laxEvolutionMat_eq_caseB_atTop (P : BoundaryParams) (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : ℝ)
    (ξn : Fin N → ℝ) (F : Fin N → ℝ → ℝ → Fin 2 → ℂ) (fPlus : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (φPlus : (Fin N ⊕ Fin N) → ℝ → ℝ → Fin 2 → ℂ) (α : Fin N → ℂ) (B : Fin N → ℝ) (t : ℝ)
    (hf : ∀ x, SatisfiesSpectralMatAt u (ξ : ℂ) (fun y ↦ fPlus y t) x t)
    (hH : ∀ x, SatisfiesSpectralMatAt u (ξ : ℂ)
      (fun y ↦ laxEvolutionMat N u (ξ : ℂ) F fPlus φPlus y t) x t)
    (hdet : (fPlus 0 t).det ≠ 0) (hξn : ∀ n, ξn n ∈ Set.Ioo (-P.ρ) P.ρ)
    (hα : ∀ n, α n = -((P.ρ : ℂ) ^ 2 /
      (2 * discreteP P.ρ (ξn n) * ((ξn n : ℂ) - discreteP P.ρ (ξn n)))) * (B n : ℂ))
    (hf_lim : ∀ i j : Fin 2, Tendsto (fun x ↦
      (fPlus x t - P.jostModelPlus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atTop (𝓝 0))
    (hdt_lim : ∀ i j : Fin 2, Tendsto (fun x ↦ ((entrywiseDeriv (fun s ↦ fPlus x s) t -
        zsTimeMatrix u (ξ : ℂ) x t * fPlus x t) - (-(I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) *
        (spectralP P.ρ ξ : ℂ)) • (P.jostModelPlus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t * pauli3)))
      i j) atTop (𝓝 0))
    (hsrc : ∀ (n : Fin N) (i j : Fin 2),
      Tendsto (fun x ↦ (outerMatrix (F n x t) (φPlus (Sum.inl n) x t) -
        ((I * α n / ((ξ : ℂ) - (ξn n : ℂ))) • sourceAsympPlusMat P (ξn n) t) * pauli3 *
        P.jostModelPlus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ (outerMatrix (vecInvolution (F n x t)) (φPlus (Sum.inr n) x t) -
        ((I * star (α n) / ((ξ : ℂ) - (ξn n : ℂ))) • sourceAsympPlusConjMat P (ξn n) t) * pauli3 *
        P.jostModelPlus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atTop (𝓝 0)) :
    ∀ x : ℝ, laxEvolutionMat N u (ξ : ℂ) F fPlus φPlus x t =
      -(I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ)) • (fPlus x t * pauli3) :=
  laxEvolutionMat_eq_caseB_aux P N u P.αPlus ξ F fPlus φPlus t atTop hf hH hdet
    (by simpa only [BoundaryParams.jostModelPlus_def] using hf_lim)
    (by simpa only [BoundaryParams.jostModelPlus_def] using hdt_lim)
    fun n ↦ tendsto_source_pair_add_zero_atTop P (hξn n) t _ _ (hα n)
      (fun i j ↦ (hsrc n i j).1) (fun i j ↦ (hsrc n i j).2)

/-- Asymptotic Lax evolution $H^- = -(i\rho^2 + 2i\xi p) f^- \sigma_3$ under Condition (B). -/
theorem laxEvolutionMat_eq_caseB_atBot (P : BoundaryParams) (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : ℝ)
    (ξn : Fin N → ℝ) (F : Fin N → ℝ → ℝ → Fin 2 → ℂ) (fMinus : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (φMinus : (Fin N ⊕ Fin N) → ℝ → ℝ → Fin 2 → ℂ) (α : Fin N → ℂ) (B : Fin N → ℝ) (t : ℝ)
    (hf : ∀ x, SatisfiesSpectralMatAt u (ξ : ℂ) (fun y ↦ fMinus y t) x t)
    (hH : ∀ x, SatisfiesSpectralMatAt u (ξ : ℂ)
      (fun y ↦ laxEvolutionMat N u (ξ : ℂ) F fMinus φMinus y t) x t)
    (hdet : (fMinus 0 t).det ≠ 0) (hξn : ∀ n, ξn n ∈ Set.Ioo (-P.ρ) P.ρ)
    (hα : ∀ n, α n = -((P.ρ : ℂ) ^ 2 /
      (2 * discreteP P.ρ (ξn n) * ((ξn n : ℂ) - discreteP P.ρ (ξn n)))) * (B n : ℂ))
    (hf_lim : ∀ i j : Fin 2, Tendsto (fun x ↦
      (fMinus x t - P.jostModelMinus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atBot (𝓝 0))
    (hdt_lim : ∀ i j : Fin 2, Tendsto (fun x ↦ ((entrywiseDeriv (fun s ↦ fMinus x s) t -
        zsTimeMatrix u (ξ : ℂ) x t * fMinus x t) - (-(I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) *
        (spectralP P.ρ ξ : ℂ)) • (P.jostModelMinus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t * pauli3)))
      i j) atBot (𝓝 0))
    (hsrc : ∀ (n : Fin N) (i j : Fin 2),
      Tendsto (fun x ↦ (outerMatrix (F n x t) (φMinus (Sum.inl n) x t) -
        ((-I * α n / ((ξ : ℂ) - (ξn n : ℂ))) • sourceAsympMinusMat P (ξn n) t) * pauli3 *
        P.jostModelMinus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ (outerMatrix (vecInvolution (F n x t)) (φMinus (Sum.inr n) x t) -
        ((-I * star (α n) / ((ξ : ℂ) - (ξn n : ℂ))) • sourceAsympMinusConjMat P (ξn n) t) *
        pauli3 * P.jostModelMinus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atBot (𝓝 0)) :
    ∀ x : ℝ, laxEvolutionMat N u (ξ : ℂ) F fMinus φMinus x t =
      -(I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ)) • (fMinus x t * pauli3) :=
  laxEvolutionMat_eq_caseB_aux P N u P.αMinus ξ F fMinus φMinus t atBot hf hH hdet
    (by simpa only [BoundaryParams.jostModelMinus_def] using hf_lim)
    (by simpa only [BoundaryParams.jostModelMinus_def] using hdt_lim)
    fun n ↦ tendsto_source_pair_add_zero_atBot P (hξn n) t _ _ (hα n)
      (fun i j ↦ (hsrc n i j).1) (fun i j ↦ (hsrc n i j).2)

/-! ### Bound-state involution symmetries and Condition (B) source terms -/

/-- Involution formula for the companion source vector $G_{N+m} = \bar{G}_m$. -/
theorem vecInvolution_G_caseB {Gm φm hm : Fin 2 → ℂ} {βm adot : ℂ}
    (hG : Gm = (βm / adot) • (pauli1 *ᵥ φm) + pauli1 *ᵥ hm) :
    vecInvolution Gm =
      (star βm / star adot) • (pauli1 *ᵥ vecInvolution φm) + pauli1 *ᵥ vecInvolution hm := by
  have hadd : ∀ u v : Fin 2 → ℂ, vecInvolution (u + v) = vecInvolution u + vecInvolution v :=
    fun u v ↦ by ext i; fin_cases i <;> simp
  rw [hG, hadd, vecInvolution_propor rfl, star_div₀, vecInv_pauli1, vecInv_pauli1]

private theorem hasDerivAt_star_B {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ star (g y)) (star g') x := by
  simpa [Function.comp_def, Complex.star_def] using
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x hg

/-- Differentiating $a(\xi)^* = e^{i\theta} a(\xi)$ gives $\dot{a}(\xi_m)^* = e^{i\theta}
\dot{a}(\xi_m)$. -/
theorem eq_star_adot_of_symm {a : ℝ → ℂ} {adot eθ : ℂ} {ξm : ℝ}
    (hsymm : ∀ ξ : ℝ, star (a ξ) = eθ * a ξ) (ha : HasDerivAt a adot ξm) :
    star adot = eθ * adot := by
  have h1 := hasDerivAt_star_B ha
  rw [show (fun ξ ↦ star (a ξ)) = fun ξ ↦ eθ * a ξ from funext hsymm] at h1
  exact h1.unique (ha.const_mul eθ)

/-- Bound-state right-Jost involution factor $\gamma_+(\xi)$. -/
def caseBGammaPlus (P : BoundaryParams) (t ξ : ℝ) : ℂ :=
  I * ((ξ : ℂ) + discreteP P.ρ ξ) / (P.ρ : ℂ) *
    Complex.exp (I * (P.αPlus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))

theorem caseBGammaPlus_def (P : BoundaryParams) (t ξ : ℝ) :
    caseBGammaPlus P t ξ = I * ((ξ : ℂ) + discreteP P.ρ ξ) / (P.ρ : ℂ) *
      Complex.exp (I * (P.αPlus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ)) := by rfl

/-- Bound-state left-Jost involution factor $\gamma_-(\xi)$. -/
def caseBGammaMinus (P : BoundaryParams) (t ξ : ℝ) : ℂ :=
  I * ((ξ : ℂ) - discreteP P.ρ ξ) / (P.ρ : ℂ) *
    Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))

theorem caseBGammaMinus_def (P : BoundaryParams) (t ξ : ℝ) :
    caseBGammaMinus P t ξ = I * ((ξ : ℂ) - discreteP P.ρ ξ) / (P.ρ : ℂ) *
      Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ)) := by rfl

/-- Product identity $\gamma_+(\xi) \gamma_-(\xi)^* = \frac{(\xi + p(\xi))^2}{\rho^2} e^{i\theta}$.
-/
theorem caseBGammaPlus_mul_star_caseBGammaMinus (P : BoundaryParams) (t ξ : ℝ) :
    caseBGammaPlus P t ξ * star (caseBGammaMinus P t ξ) =
      (((ξ : ℂ) + discreteP P.ρ ξ) ^ 2 / (P.ρ : ℂ) ^ 2) * Complex.exp (I * (P.theta : ℂ)) := by
  have hexp : Complex.exp (I * (P.αPlus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ)) *
      star (Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))) =
      Complex.exp (I * (P.theta : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, BoundaryParams.theta_def]
    congr 1; simp only [map_sub, map_mul, map_pow, conj_I, conj_ofReal, map_ofNat]; push_cast; ring
  rw [caseBGammaPlus_def, caseBGammaMinus_def, star_mul, star_div₀, star_mul, star_sub, star_p_eq,
    Complex.star_def, conj_I, conj_ofReal, conj_ofReal, ← Complex.star_def]
  calc _ = -(I * I) * (((ξ : ℂ) + discreteP P.ρ ξ) ^ 2 / (P.ρ : ℂ) ^ 2) *
          (Complex.exp (I * (P.αPlus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ)) *
            star (Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ)))) := by ring
    _ = _ := by rw [I_mul_I, hexp]; ring

/-- Differentiating $\overline{\varphi(\xi) - c_m \psi(\xi)} = \gamma_-(\xi)^*(\varphi(\xi) -
c_m \psi(\xi))$ at $\xi = \xi_m$ gives $\bar{h}_m = (\gamma_-(\xi_m)^* / e^{i\theta}) h_m$
and $\det(\bar{h}_m, h_m) = 0$. -/
theorem wronskian_vecInvolution_hm_eq_zero {φ ψ : ℝ → Fin 2 → ℂ} {γPlus γMinus : ℝ → ℂ}
    {φ' ψ' hm : Fin 2 → ℂ} {cm adot eθ : ℂ} {ξm : ℝ}
    (hinv_φ : ∀ ξ : ℝ, vecInvolution (φ ξ) = star (γMinus ξ) • φ ξ)
    (hinv_ψ : ∀ ξ : ℝ, vecInvolution (ψ ξ) = γPlus ξ • ψ ξ)
    (hratio : ∀ ξ : ℝ, star cm * γPlus ξ = cm * star (γMinus ξ)) (hprop : φ ξm = cm • ψ ξm)
    (hφ : ∀ i, HasDerivAt (fun ξ ↦ φ ξ i) (φ' i) ξm)
    (hψ : ∀ i, HasDerivAt (fun ξ ↦ ψ ξ i) (ψ' i) ξm)
    (hγM_cont : ContinuousAt γMinus ξm) (hhm : hm = adot⁻¹ • (φ' - cm • ψ'))
    (hsymm_adot : star adot = eθ * adot) (hadot : adot ≠ 0) (heθ : eθ ≠ 0) :
    vecInvolution hm = (star (γMinus ξm) / eθ) • hm ∧ wronskian (vecInvolution hm) hm = 0 := by
  have hd_eq : ∀ ξ, vecInvolution (φ ξ - cm • ψ ξ) = star (γMinus ξ) • (φ ξ - cm • ψ ξ) :=
    fun ξ ↦ by
      have hsub : ∀ u v : Fin 2 → ℂ, vecInvolution (u - v) = vecInvolution u - vecInvolution v :=
        fun u v ↦ by ext i; fin_cases i <;> simp
      rw [hsub, vecInvolution_propor rfl, hinv_φ ξ, hinv_ψ ξ, smul_smul, hratio ξ,
        mul_comm cm, ← smul_smul, ← smul_sub]
  have hd_d : ∀ i, HasDerivAt (fun ξ ↦ (φ ξ - cm • ψ ξ) i) ((adot • hm) i) ξm := fun i ↦ by
    convert (hφ i).sub ((hψ i).const_mul cm) using 1
    rw [hhm, smul_smul, mul_inv_cancel₀ hadot, one_smul]; simp
  have hvec : (eθ * adot) • vecInvolution hm = (star (γMinus ξm) * adot) • hm := by
    ext i
    have hL : HasDerivAt (fun ξ ↦ star (γMinus ξ) * (φ ξ - cm • ψ ξ) i)
        ((vecInvolution (adot • hm)) i) ξm := by
      rw [show (fun ξ ↦ star (γMinus ξ) * (φ ξ - cm • ψ ξ) i) =
        fun ξ ↦ vecInvolution (φ ξ - cm • ψ ξ) i from funext fun ξ ↦ (congrFun (hd_eq ξ) i).symm]
      fin_cases i
      · simpa only [Fin.zero_eta, vecInvolution_zero] using hasDerivAt_star_B (hd_d 1)
      · simpa only [Fin.mk_one, vecInvolution_one] using hasDerivAt_star_B (hd_d 0)
    have hR : HasDerivAt (fun ξ ↦ star (γMinus ξ) * (φ ξ - cm • ψ ξ) i)
        (star (γMinus ξm) * (adot • hm) i) ξm := by
      rw [hasDerivAt_iff_tendsto_slope, show slope (fun ξ ↦ star (γMinus ξ) * (φ ξ - cm • ψ ξ) i)
        ξm = fun ξ ↦ star (γMinus ξ) * slope (fun y ↦ (φ y - cm • ψ y) i) ξm ξ from
          funext fun ξ ↦ by
            simp only [slope_def_module, hprop, sub_self, Pi.zero_apply, mul_zero, sub_zero,
              Complex.real_smul]; ring]
      exact ((Complex.conjCLE.continuous.continuousAt.comp hγM_cont).tendsto.mono_left
        nhdsWithin_le_nhds).mul (hasDerivAt_iff_tendsto_slope.mp (hd_d i))
    have hi := hL.unique hR; rw [vecInvolution_propor rfl, hsymm_adot] at hi
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hi
  have hsmul : vecInvolution hm = (star (γMinus ξm) / eθ) • hm := by
    rw [← one_smul ℂ (vecInvolution hm), ← inv_mul_cancel₀ (mul_ne_zero heθ hadot), mul_smul, hvec,
      smul_smul]; congr 1; field_simp [hadot, heθ]
  exact ⟨hsmul, by rw [hsmul, wr_smul_l, wr_self, mul_zero]⟩

/-- Bound-state source term $n = m$:
$i \dot{a}(\xi_m, t) (G_m^T \sigma_3 h_m) F_m = -i \beta_m B_m \varphi_m$. -/
theorem term_inl_caseB (P : BoundaryParams) {ξm : ℝ} (hξ : ξm ∈ Set.Ioo (-P.ρ) P.ρ)
    {Fm Gm φm ψm hm : Fin 2 → ℂ} {αm βm adot cm : ℂ} {Bm : ℝ} (hadot : adot ≠ 0)
    (hF : Fm = αm • ψm) (hG : Gm = (βm / adot) • (pauli1 *ᵥ φm) + pauli1 *ᵥ hm)
    (hφ : φm = cm • ψm)
    (hwr : wronskian φm hm =
      -(2 * discreteP P.ρ ξm * ((ξm : ℂ) - discreteP P.ρ ξm) / (P.ρ : ℂ) ^ 2) * cm)
    (hα : αm =
      -((P.ρ : ℂ) ^ 2 / (2 * discreteP P.ρ ξm * ((ξm : ℂ) - discreteP P.ρ ξm))) * (Bm : ℂ)) :
    (I * adot * sigma3Pairing Gm hm) • Fm = (-I * βm * (Bm : ℂ)) • φm := by
  have hpair : sigma3Pairing Gm hm = (βm / adot) *
      (2 * discreteP P.ρ ξm * ((ξm : ℂ) - discreteP P.ρ ξm) / (P.ρ : ℂ) ^ 2) * cm := by
    rw [hG, s3_add_l, s3_smul_l, sigma3Pairing_pauli1, sigma3Pairing_pauli1, wr_self, hwr]; ring
  rw [hpair, hF, smul_smul, hφ, smul_smul, hα]; congr 1
  field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt P.hρ), p_ne_zero P hξ,
    (xi_pm_p_ne P hξ).1, hadot]

/-- Bound-state source term $n = N + m$:
$i \dot{a}(\xi_m, t) (G_{N+m}^T \sigma_3 h_m) F_{N+m} = i \beta_m^* B_m \varphi_m$. -/
theorem term_inr_caseB (P : BoundaryParams) {ξm : ℝ} (hξ : ξm ∈ Set.Ioo (-P.ρ) P.ρ) (t : ℝ)
    {Fm Gm φm ψm hm : Fin 2 → ℂ} {αm βm adot cm : ℂ} {Bm : ℝ} (hadot : adot ≠ 0)
    (hF : Fm = αm • ψm) (hG : Gm = (βm / adot) • (pauli1 *ᵥ φm) + pauli1 *ᵥ hm)
    (hφ : φm = cm • ψm)
    (hwr : wronskian φm hm =
      -(2 * discreteP P.ρ ξm * ((ξm : ℂ) - discreteP P.ρ ξm) / (P.ρ : ℂ) ^ 2) * cm)
    (hα : αm =
      -((P.ρ : ℂ) ^ 2 / (2 * discreteP P.ρ ξm * ((ξm : ℂ) - discreteP P.ρ ξm))) * (Bm : ℂ))
    (hinv_ψ : vecInvolution ψm = caseBGammaPlus P t ξm • ψm)
    (hinv_φ : vecInvolution φm = star (caseBGammaMinus P t ξm) • φm)
    (hsymm_adot : star adot = Complex.exp (I * (P.theta : ℂ)) * adot)
    (hwr_inv : wronskian (vecInvolution hm) hm = 0) :
    (I * adot * sigma3Pairing (vecInvolution Gm) hm) • vecInvolution Fm =
      (I * star βm * (Bm : ℂ)) • φm := by
  have hρ : (P.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.hρ)
  have hpair : sigma3Pairing (vecInvolution Gm) hm =
      (star βm / (Complex.exp (I * (P.theta : ℂ)) * adot)) * star (caseBGammaMinus P t ξm) *
        (2 * discreteP P.ρ ξm * ((ξm : ℂ) - discreteP P.ρ ξm) / (P.ρ : ℂ) ^ 2) * cm := by
    rw [vecInvolution_G_caseB hG, s3_add_l, s3_smul_l, sigma3Pairing_pauli1, sigma3Pairing_pauli1,
      hwr_inv, hinv_φ, wr_smul_l, hwr, hsymm_adot]; ring
  rw [hpair, vecInvolution_propor hF, hinv_ψ, smul_smul, smul_smul, hφ, smul_smul]; congr 1
  rw [show I * adot * (star βm / (Complex.exp (I * (P.theta : ℂ)) * adot) *
        star (caseBGammaMinus P t ξm) *
        (2 * discreteP P.ρ ξm * ((ξm : ℂ) - discreteP P.ρ ξm) / (P.ρ : ℂ) ^ 2) * cm) *
        star αm * caseBGammaPlus P t ξm =
      I * star βm * cm * (adot / (Complex.exp (I * (P.theta : ℂ)) * adot)) *
        (caseBGammaPlus P t ξm * star (caseBGammaMinus P t ξm)) *
        (2 * discreteP P.ρ ξm * ((ξm : ℂ) - discreteP P.ρ ξm) / (P.ρ : ℂ) ^ 2) * star αm by ring,
    caseBGammaPlus_mul_star_caseBGammaMinus, star_alpha_eq_of_alpha P hα]
  have he := Complex.exp_ne_zero (I * (P.theta : ℂ))
  have hp := p_ne_zero P hξ; have hadd := (xi_pm_p_ne P hξ).2
  field_simp [hρ, he, hadot, hp, hadd]
  linear_combination star βm * (Bm : ℂ) * cm * xi_prod_eq P hξ

/-- Limit evaluation of the resonant source terms ($n = m, N + m$) at $\xi = \xi_m$. -/
theorem tendsto_source_diff_at_eigenvalue {φ ψ : ℝ → Fin 2 → ℂ} {φ' ψ' hm Gk : Fin 2 → ℂ}
    {cm adot : ℂ} {ξm : ℝ} (hprop : φ ξm = cm • ψ ξm)
    (hφ : ∀ i, HasDerivAt (fun ξ ↦ φ ξ i) (φ' i) ξm)
    (hψ : ∀ i, HasDerivAt (fun ξ ↦ ψ ξ i) (ψ' i) ξm)
    (hhm : hm = adot⁻¹ • (φ' - cm • ψ')) (hadot : adot ≠ 0) :
    Tendsto (fun ξ : ℝ ↦ (I / ((ξ : ℂ) - (ξm : ℂ))) * sigma3Pairing Gk (φ ξ - cm • ψ ξ))
      (𝓝[≠] ξm) (𝓝 (I * adot * sigma3Pairing Gk hm)) := by
  have hpair_d : HasDerivAt (fun ξ : ℝ ↦ sigma3Pairing Gk (φ ξ - cm • ψ ξ))
      (adot * sigma3Pairing Gk hm) ξm := by
    rw [show (fun ξ : ℝ ↦ sigma3Pairing Gk (φ ξ - cm • ψ ξ)) =
      fun ξ ↦ Gk 0 * (φ ξ 0 - cm * ψ ξ 0) - Gk 1 * (φ ξ 1 - cm * ψ ξ 1) from
      funext fun ξ ↦ by simp [sigma3Pairing_def]]
    convert (((hφ 0).sub ((hψ 0).const_mul cm)).const_mul (Gk 0)).sub
      (((hφ 1).sub ((hψ 1).const_mul cm)).const_mul (Gk 1)) using 1
    have h1 : φ' - cm • ψ' = adot • hm := by rw [hhm, smul_smul, mul_inv_cancel₀ hadot, one_smul]
    rw [show φ' 0 - cm * ψ' 0 = adot * hm 0 by simpa using congrFun h1 0,
      show φ' 1 - cm * ψ' 1 = adot * hm 1 by simpa using congrFun h1 1, sigma3Pairing_def]; ring
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hpair_d).const_mul I
  rw [show (fun ξ : ℝ ↦ I * slope (fun y : ℝ ↦ sigma3Pairing Gk (φ y - cm • ψ y)) ξm ξ) =
    fun ξ : ℝ ↦ (I / ((ξ : ℂ) - (ξm : ℂ))) * sigma3Pairing Gk (φ ξ - cm • ψ ξ) from
      funext fun ξ ↦ by
        simp only [slope_def_module, hprop, sub_self, sigma3Pairing_def, Pi.zero_apply, mul_zero,
          sub_zero, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub]; ring] at hlim
  simpa only [mul_assoc] using hlim

/-- Left-hand evaluation $\mathcal{H}_m = (-2i\rho^2 - 4i\xi_m p_m) \varphi_m$. -/
theorem curlyHm_eq_left_caseB (P : BoundaryParams) (ξm : ℝ)
    {H1Minus H2Plus φm ψm : Fin 2 → ℂ} {cm : ℂ} (hφ : φm = cm • ψm)
    (hH1 : H1Minus = (-I * (P.ρ : ℂ) ^ 2 - 2 * I * (ξm : ℂ) * discreteP P.ρ ξm) • φm)
    (hH2 : H2Plus = (I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξm : ℂ) * discreteP P.ρ ξm) • ψm) :
    H1Minus - cm • H2Plus =
      (-2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξm : ℂ) * discreteP P.ρ ξm) • φm := by
  rw [hH1, hH2, smul_smul, mul_comm cm, ← smul_smul, ← hφ, ← sub_smul]; congr 1; ring

/-- Right-hand evaluation of the bound-state Lax difference:
$H_1^- - c_m H_2^+ = \frac{dc_m}{dt} \psi_m - i\beta_m B_m \varphi_m + i\beta_m^* B_m \varphi_m$.
-/
theorem curlyHm_eq_caseB (P : BoundaryParams) (N : ℕ) (u : ℝ → ℝ → ℂ) (m : Fin N)
    (ξn : Fin N → ℝ) (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (φ ψ : ℝ → ℝ → Fin 2 → ℂ)
    (φ1Minus φ2Plus : (Fin N ⊕ Fin N) → ℝ → ℝ → ℂ) (c : Fin N → ℝ → ℂ)
    (αm βm adot : ℂ) (B : Fin N → ℝ → ℝ) (hm : Fin 2 → ℂ) (x t : ℝ)
    (hξm : ξn m ∈ Set.Ioo (-P.ρ) P.ρ) (hξ_inj : Function.Injective ξn) (hadot : adot ≠ 0)
    (hprop : ∀ᶠ s in 𝓝 t, φ x s = c m s • ψ x s)
    (hc_diff : DifferentiableAt ℝ (c m) t) (hψ_diff : ∀ i, DifferentiableAt ℝ (fun s ↦ ψ x s i) t)
    (hF : F m x t = αm • ψ x t)
    (hG : G m x t = (βm / adot) • (pauli1 *ᵥ φ x t) + pauli1 *ᵥ hm)
    (hwr : wronskian (φ x t) hm =
      -(2 * discreteP P.ρ (ξn m) * ((ξn m : ℂ) - discreteP P.ρ (ξn m)) / (P.ρ : ℂ) ^ 2) * c m t)
    (hα : αm = -((P.ρ : ℂ) ^ 2 /
      (2 * discreteP P.ρ (ξn m) * ((ξn m : ℂ) - discreteP P.ρ (ξn m)))) * (B m t : ℂ))
    (hinv_ψ : vecInvolution (ψ x t) = caseBGammaPlus P t (ξn m) • ψ x t)
    (hinv_φ : vecInvolution (φ x t) = star (caseBGammaMinus P t (ξn m)) • φ x t)
    (hsymm_adot : star adot = Complex.exp (I * (P.theta : ℂ)) * adot)
    (hwr_inv : wronskian (vecInvolution hm) hm = 0)
    (hnonres : ∀ k : Fin N ⊕ Fin N, k ≠ Sum.inl m → k ≠ Sum.inr m →
      sigma3Pairing (extSourceVec G k x t) (φ x t) +
          I * ((ξn m : ℂ) - (extEigenvalue (fun n _ ↦ ξn n) k t : ℂ)) * φ1Minus k x t = 0 ∧
        sigma3Pairing (extSourceVec G k x t) (ψ x t) +
          I * ((ξn m : ℂ) - (extEigenvalue (fun n _ ↦ ξn n) k t : ℂ)) * φ2Plus k x t = 0)
    (hres_inl : φ1Minus (Sum.inl m) x t - c m t * φ2Plus (Sum.inl m) x t =
      I * adot * sigma3Pairing (G m x t) hm)
    (hres_inr : φ1Minus (Sum.inr m) x t - c m t * φ2Plus (Sum.inr m) x t =
      I * adot * sigma3Pairing (vecInvolution (G m x t)) hm) :
    laxEvolutionVec N u (ξn m : ℂ) F φ φ1Minus x t -
        c m t • laxEvolutionVec N u (ξn m : ℂ) F ψ φ2Plus x t =
      deriv (c m) t • ψ x t - (I * βm * (B m t : ℂ)) • φ x t +
        (I * star βm * (B m t : ℂ)) • φ x t := by
  have hφ_t : φ x t = c m t • ψ x t := hprop.self_of_nhds
  have hd_diff : vecTwo (deriv (fun s ↦ φ x s 0) t) (deriv (fun s ↦ φ x s 1) t) -
      c m t • vecTwo (deriv (fun s ↦ ψ x s 0) t) (deriv (fun s ↦ ψ x s 1) t) =
      deriv (c m) t • ψ x t := by
    have hd_comp : ∀ i : Fin 2, deriv (fun s ↦ φ x s i) t =
        deriv (c m) t * ψ x t i + c m t * deriv (fun s ↦ ψ x s i) t := fun i ↦ by
      have hev : (fun s ↦ φ x s i) =ᶠ[𝓝 t] fun s ↦ c m s * ψ x s i :=
        hprop.mono fun s hs ↦ by simpa using congrFun hs i
      rw [hev.deriv_eq]; exact (hc_diff.hasDerivAt.mul (hψ_diff i).hasDerivAt).deriv
    ext i; fin_cases i <;> simp [hd_comp]
  have hnonres_zero : ∀ k : Fin N ⊕ Fin N, k ≠ Sum.inl m → k ≠ Sum.inr m →
      (φ1Minus k x t - c m t * φ2Plus k x t) • extSourceVec F k x t = 0 := fun k hk1 hk2 ↦ by
    have hξne : (ξn m : ℂ) - (extEigenvalue (fun n _ ↦ ξn n) k t : ℂ) ≠ 0 := by
      cases k with
      | inl n =>
        rw [extEigenvalue_inl]
        exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (hξ_inj.ne fun h ↦ hk1 (h ▸ rfl)))
      | inr n =>
        rw [extEigenvalue_inr]
        exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (hξ_inj.ne fun h ↦ hk2 (h ▸ rfl)))
    obtain ⟨h1, h2⟩ := hnonres k hk1 hk2; rw [hφ_t, s3_smul_r] at h1
    have hmul : I * ((ξn m : ℂ) - (extEigenvalue (fun n _ ↦ ξn n) k t : ℂ)) *
        (φ1Minus k x t - c m t * φ2Plus k x t) = 0 := by linear_combination h1 - c m t * h2
    rw [(mul_eq_zero.mp hmul).resolve_left (mul_ne_zero I_ne_zero hξne), zero_smul]
  have hsum_eval : (∑ k : Fin N ⊕ Fin N, φ1Minus k x t • extSourceVec F k x t) -
      c m t • (∑ k : Fin N ⊕ Fin N, φ2Plus k x t • extSourceVec F k x t) =
      (-I * βm * (B m t : ℂ)) • φ x t + (I * star βm * (B m t : ℂ)) • φ x t := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun k _ ↦ (by rw [smul_smul, sub_smul] :
        φ1Minus k x t • extSourceVec F k x t - c m t • (φ2Plus k x t • extSourceVec F k x t) =
          (φ1Minus k x t - c m t * φ2Plus k x t) • extSourceVec F k x t), Fintype.sum_sum_type]
    congr 1
    · rw [Finset.sum_eq_single m (fun n _ hnm ↦ hnonres_zero (Sum.inl n)
          (fun h ↦ hnm (Sum.inl.inj h)) (by simp)) (fun h ↦ absurd (Finset.mem_univ m) h),
        extSourceVec_inl, hres_inl]
      exact term_inl_caseB P hξm hadot hF hG hφ_t hwr hα
    · rw [Finset.sum_eq_single m (fun n _ hnm ↦ hnonres_zero (Sum.inr n) (by simp)
          (fun h ↦ hnm (Sum.inr.inj h))) (fun h ↦ absurd (Finset.mem_univ m) h),
        extSourceVec_inr, hres_inr]
      exact term_inr_caseB P hξm t hadot hF hG hφ_t hwr hα hinv_ψ hinv_φ hsymm_adot hwr_inv
  rw [laxEvolutionVec_def, laxEvolutionVec_def, smul_add, smul_sub]
  have hA : zsTimeMatrix u (ξn m : ℂ) x t *ᵥ φ x t -
      c m t • (zsTimeMatrix u (ξn m : ℂ) x t *ᵥ ψ x t) = 0 := by rw [hφ_t, mulVec_smul, sub_self]
  have hneg : (-I * βm * (B m t : ℂ)) • φ x t = -((I * βm * (B m t : ℂ)) • φ x t) := by
    rw [← neg_smul]; congr 1; ring
  calc _ = (vecTwo (deriv (fun s ↦ φ x s 0) t) (deriv (fun s ↦ φ x s 1) t) -
          c m t • vecTwo (deriv (fun s ↦ ψ x s 0) t) (deriv (fun s ↦ ψ x s 1) t)) -
        (zsTimeMatrix u (ξn m : ℂ) x t *ᵥ φ x t -
          c m t • (zsTimeMatrix u (ξn m : ℂ) x t *ᵥ ψ x t)) +
        ((∑ k : Fin N ⊕ Fin N, φ1Minus k x t • extSourceVec F k x t) -
          c m t • ∑ k : Fin N ⊕ Fin N, φ2Plus k x t • extSourceVec F k x t) := by abel
    _ = _ := by rw [hd_diff, hA, sub_zero, hsum_eval, hneg]; abel

/-- Bound-state ODE for $c_m(t)$ under Condition (B). -/
theorem deriv_c_caseB (P : BoundaryParams) (ξm : ℝ) {φm ψm : Fin 2 → ℂ}
    {c : ℝ → ℂ} {βm : ℂ} {Bm : ℝ} {t : ℝ} (hψ_ne : ψm ≠ 0) (hφ : φm = c t • ψm)
    (hcmp : (-2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξm : ℂ) * discreteP P.ρ ξm) • φm =
      deriv c t • ψm - (I * βm * (Bm : ℂ)) • φm + (I * star βm * (Bm : ℂ)) • φm) :
    deriv c t = (-2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξm : ℂ) * discreteP P.ρ ξm +
      I * (βm - star βm) * (Bm : ℂ)) * c t := by
  have ⟨i, hi⟩ : ∃ i : Fin 2, ψm i ≠ 0 := by by_contra h; push Not at h; exact hψ_ne (funext h)
  have heq := congrFun hcmp i; rw [hφ] at heq
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at heq
  exact mul_right_cancel₀ hi (by linear_combination -heq)

private theorem solve_ode_Ioo {y q : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t) (hq : Continuous q)
    (hy_cont : ContinuousOn y (Set.Icc 0 t))
    (hy : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt y (q s * y s) s) :
    y t = y 0 * Complex.exp (∫ τ in (0 : ℝ)..t, q τ) := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let G : ℝ → ℂ := fun s ↦ ∫ τ in (0 : ℝ)..s, q τ
  let w : ℝ → ℂ := fun s ↦ y s * Complex.exp (-G s)
  have hGd : ∀ s : ℝ, HasDerivAt G (q s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 s)
      (hq.stronglyMeasurableAtFilter volume (𝓝 s)) hq.continuousAt
  have hwc : ContinuousOn w (Set.Icc 0 t) := hy_cont.mul ((Complex.continuous_exp.comp
    (continuous_iff_continuousAt.mpr fun s ↦ (hGd s).continuousAt).neg).continuousOn)
  have hwconst : ∀ s ∈ Set.Ioo (0 : ℝ) t, w s = w (t / 2) := fun s hs ↦
    (convex_Ioo 0 t).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ ((hy r hr).mul (hGd r).neg.cexp).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        have hwd : HasDerivAt w 0 r := by convert (hy r hr).mul (hGd r).neg.cexp using 1; ring
        rw [(hwd.hasDerivWithinAt (s := Set.Ioo 0 t)).hasFDerivWithinAt.fderivWithin
          (isOpen_Ioo.uniqueDiffOn r hr)]; ext; simp) hs ⟨half_pos htpos, half_lt_self htpos⟩
  have hbdry : ∀ a ∈ Set.Icc (0 : ℝ) t, [(𝓝[Set.Ioo (0 : ℝ) t] a).NeBot] → w a = w (t / 2) :=
    fun a ha _ ↦ tendsto_nhds_unique
      ((hwc a ha).mono_left (nhdsWithin_mono a Set.Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs; exact (hwconst s hs).symm))
  have _ : (𝓝[Set.Ioo (0 : ℝ) t] 0).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT htpos]; infer_instance
  have _ : (𝓝[Set.Ioo (0 : ℝ) t] t).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT htpos]; infer_instance
  have hweq : w t = y 0 := by
    simpa [w, G, intervalIntegral.integral_same] using
      (hbdry t (Set.right_mem_Icc.mpr ht)).trans (hbdry 0 (Set.left_mem_Icc.mpr ht)).symm
  rw [← hweq]; simp only [w]
  rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

private theorem integral_caseB_exp (P : BoundaryParams) (ξm : ℝ) {β : ℝ → ℂ} {B : ℝ → ℝ}
    (t : ℝ) (hβ : Continuous β) (hB : Continuous B) :
    (∫ τ in (0 : ℝ)..t, (-2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξm : ℂ) * discreteP P.ρ ξm +
        I * (β τ - star (β τ)) * (B τ : ℂ))) =
      -2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ) - 4 * I * (ξm : ℂ) * discreteP P.ρ ξm * (t : ℂ) +
        I * ∫ τ in (0 : ℝ)..t, (β τ - star (β τ)) * (B τ : ℂ) := by
  have hint : Continuous (fun τ ↦ (β τ - star (β τ)) * (B τ : ℂ)) :=
    (hβ.sub (Complex.conjCLE.continuous.comp hβ)).mul (Complex.continuous_ofReal.comp hB)
  rw [show (fun τ ↦ -2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξm : ℂ) * discreteP P.ρ ξm +
      I * (β τ - star (β τ)) * (B τ : ℂ)) = fun τ ↦
      (-2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξm : ℂ) * discreteP P.ρ ξm) +
        I * ((β τ - star (β τ)) * (B τ : ℂ)) from funext fun τ ↦ by ring,
    intervalIntegral.integral_add intervalIntegrable_const
      ((hint.const_mul I).intervalIntegrable 0 t),
    intervalIntegral.integral_const, sub_zero, Complex.real_smul,
    intervalIntegral.integral_const_mul]; ring

/-- Sharp repaired evolution formula for $c_m(t)$ under Condition (B). -/
theorem evolution_c_caseB (P : BoundaryParams) (ξm : ℝ) {c β : ℝ → ℂ} {B : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hβ : Continuous β) (hB : Continuous B)
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt c
      ((-2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξm : ℂ) * discreteP P.ρ ξm +
        I * (β s - star (β s)) * (B s : ℂ)) * c s) s) :
    c t = c 0 * Complex.exp (-2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ) -
      4 * I * (ξm : ℂ) * discreteP P.ρ ξm * (t : ℂ) +
      I * ∫ τ in (0 : ℝ)..t, (β τ - star (β τ)) * (B τ : ℂ)) := by
  have hq : Continuous (fun τ ↦ -2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξm : ℂ) * discreteP P.ρ ξm +
      I * (β τ - star (β τ)) * (B τ : ℂ)) :=
    continuous_const.add ((continuous_const.mul
      (hβ.sub (Complex.conjCLE.continuous.comp hβ))).mul (Complex.continuous_ofReal.comp hB))
  rw [solve_complex_linear_ode ht hq hc, integral_caseB_exp P ξm t hβ hB]

/-! ### Sharp Repaired Headline Theorem 2 (`\label{thm2}`, `main.tex:565–570`) -/

private theorem det_tendsto_of_entry_tendsto_B {ρ α ξ p s : ℝ}
    {f : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {l : Filter ℝ}
    (hlim : ∀ i j : Fin 2, Tendsto (fun x ↦
      (f x - jostModelMatrix ρ α (ξ : ℂ) (p : ℂ) x s) i j) l (𝓝 0)) :
    Tendsto (fun x ↦ (f x).det - (jostModelMatrix ρ α (ξ : ℂ) (p : ℂ) x s).det) l (𝓝 0) := by
  set E := fun x ↦ jostModelMatrix ρ α (ξ : ℂ) (p : ℂ) x s
  have hp0 : ∀ {g₁ g₂ : ℝ → ℂ} {c : ℝ}, (∀ x, ‖g₂ x‖ ≤ c) → Tendsto g₁ l (𝓝 0) →
      Tendsto (fun x ↦ g₁ x * g₂ x) l (𝓝 0) := fun {g₁ g₂ c} hc hg₁ ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hp : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
    filter_upwards [Metric.tendsto_nhds.mp hg₁ (ε / max c 1) (div_pos hε hp)] with x hx
    rw [dist_zero_right] at hx ⊢
    calc ‖g₁ x * g₂ x‖ = ‖g₁ x‖ * ‖g₂ x‖ := norm_mul _ _
      _ ≤ ‖g₁ x‖ * max c 1 := mul_le_mul_of_nonneg_left (le_trans (hc x) (le_max_left _ _))
          (norm_nonneg _)
      _ < (ε / max c 1) * max c 1 := mul_lt_mul_of_pos_right hx hp
      _ = ε := div_mul_cancel₀ ε hp.ne'
  rw [show (fun x ↦ (f x).det - (E x).det) = fun x ↦
      (f x - E x) 0 0 * (f x - E x) 1 1 + (f x - E x) 0 0 * E x 1 1 + (f x - E x) 1 1 * E x 0 0 -
      ((f x - E x) 0 1 * (f x - E x) 1 0 + (f x - E x) 0 1 * E x 1 0 +
        (f x - E x) 1 0 * E x 0 1) from funext fun x ↦ by
    rw [← eta_matrixTwo (f x), ← eta_matrixTwo (E x), det_matrixTwo, det_matrixTwo]
    simp only [Matrix.sub_apply, matrixTwo_zero_zero, matrixTwo_zero_one, matrixTwo_one_zero,
      matrixTwo_one_one]; ring]
  have hb := fun x i j ↦ norm_jostModelMatrix_le_of_real ρ α ξ p x s i j
  simpa using (((hlim 0 0).mul (hlim 1 1)).add (hp0 (fun x ↦ hb x 1 1) (hlim 0 0)) |>.add
    (hp0 (fun x ↦ hb x 0 0) (hlim 1 1))).sub (((hlim 0 1).mul (hlim 1 0)).add
    (hp0 (fun x ↦ hb x 1 0) (hlim 0 1)) |>.add (hp0 (fun x ↦ hb x 0 1) (hlim 1 0)))

private theorem hasDerivAt_of_eq30_forall (u : ℝ → ℝ → ℂ) {ξ ξk : ℂ} (hξ : ξ - ξk ≠ 0)
    (G f : ℝ → Fin 2 → ℂ) (φ : ℝ → ℂ) (x t : ℝ)
    (hG : SatisfiesAdjointSpectralVecAt u ξk G x t)
    (hf : SatisfiesSpectralVecAt u ξ f x t)
    (heq : ∀ y : ℝ, sigma3Pairing (G y) (f y) + I * (ξ - ξk) * φ y = 0) :
    HasDerivAt φ (vecDot (G x) (f x)) x := by
  have hfun : φ = fun y ↦ I / (ξ - ξk) * sigma3Pairing (G y) (f y) := funext fun y ↦ by
    have hmul : I * (ξ - ξk) * φ y = -sigma3Pairing (G y) (f y) := by linear_combination heq y
    apply mul_left_cancel₀ (mul_ne_zero I_ne_zero hξ)
    rw [hmul, show I * (ξ - ξk) * (I / (ξ - ξk) * sigma3Pairing (G y) (f y)) =
      (I * I) * ((ξ - ξk) / (ξ - ξk)) * sigma3Pairing (G y) (f y) by ring,
      I_mul_I, div_self hξ]; ring
  rw [hfun]
  exact (hasDerivAt_phi_of_eq30 u hξ G f x t hG hf).1

private theorem caseB_res_pair_cancel (P : BoundaryParams) {ξm : ℝ}
    (hξ : ξm ∈ Set.Ioo (-P.ρ) P.ρ) (t : ℝ)
    {Fm Gm φm ψm hm : Fin 2 → ℂ} {αm βm adot cm : ℂ} {Bm : ℝ}
    (hc : cm ≠ 0) (hF : Fm = αm • ψm)
    (hG : Gm = (βm / adot) • (pauli1 *ᵥ φm) + pauli1 *ᵥ hm) (hφ : φm = cm • ψm)
    (hwr : wronskian φm hm =
      -(2 * discreteP P.ρ ξm * ((ξm : ℂ) - discreteP P.ρ ξm) / (P.ρ : ℂ) ^ 2) * cm)
    (hα : αm =
      -((P.ρ : ℂ) ^ 2 / (2 * discreteP P.ρ ξm * ((ξm : ℂ) - discreteP P.ρ ξm))) * (Bm : ℂ))
    (hinv_ψ : vecInvolution ψm = caseBGammaPlus P t ξm • ψm)
    (hinv_φ : vecInvolution φm = star (caseBGammaMinus P t ξm) • φm)
    (hinv_h : vecInvolution hm =
      (star (caseBGammaMinus P t ξm) / Complex.exp (I * (P.theta : ℂ))) • hm) :
    sigma3Pairing Gm ψm • Fm +
      sigma3Pairing (vecInvolution Gm) ψm • vecInvolution Fm = 0 := by
  have hρ : (P.ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt P.hρ)
  have hp := p_ne_zero P hξ; obtain ⟨hsub, hadd⟩ := xi_pm_p_ne P hξ
  have he := Complex.exp_ne_zero (I * (P.theta : ℂ))
  have hwr_ψ : wronskian ψm hm =
      -(2 * discreteP P.ρ ξm * ((ξm : ℂ) - discreteP P.ρ ξm) / (P.ρ : ℂ) ^ 2) :=
    mul_right_cancel₀ hc (by rw [hφ, wr_smul_l] at hwr; linear_combination hwr)
  have h1 : sigma3Pairing Gm ψm = wronskian ψm hm := by
    rw [hG, s3_add_l, s3_smul_l, sigma3Pairing_pauli1, sigma3Pairing_pauli1, hφ, wr_smul_l,
      wr_self, wr_swap hm ψm]; ring
  have h2 : sigma3Pairing (vecInvolution Gm) ψm =
      (star (caseBGammaMinus P t ξm) / Complex.exp (I * (P.theta : ℂ))) * wronskian ψm hm := by
    rw [vecInvolution_G_caseB hG, s3_add_l, s3_smul_l, sigma3Pairing_pauli1, sigma3Pairing_pauli1,
      hinv_φ, hφ, wr_smul_l, wr_smul_l, wr_self, hinv_h, wr_smul_l, wr_swap hm ψm]; ring
  rw [h1, h2, hF, vecInvolution_propor rfl, hinv_ψ, smul_smul, smul_smul, smul_smul, ← add_smul]
  have hcoeff : wronskian ψm hm * αm +
      (star (caseBGammaMinus P t ξm) / Complex.exp (I * (P.theta : ℂ))) * wronskian ψm hm *
        star αm * caseBGammaPlus P t ξm = 0 := by
    rw [show (star (caseBGammaMinus P t ξm) / Complex.exp (I * (P.theta : ℂ))) * wronskian ψm hm *
          star αm * caseBGammaPlus P t ξm =
        (caseBGammaPlus P t ξm * star (caseBGammaMinus P t ξm)) /
          Complex.exp (I * (P.theta : ℂ)) * wronskian ψm hm * star αm by ring,
      caseBGammaPlus_mul_star_caseBGammaMinus, star_alpha_eq_of_alpha P hα, hwr_ψ, hα]
    field_simp [hρ, hp, hsub, hadd, he]
    linear_combination -(Bm : ℂ) * xi_prod_eq P hξ
  rw [hcoeff, zero_smul]

private theorem eig_const_of_upperHalfPlane (P : BoundaryParams) {a aU : ℂ → ℝ → ℂ} {ξk : ℝ → ℝ}
    (ha_const : ∀ (ξ t : ℝ), 0 ≤ t → a (ξ : ℂ) t = a (ξ : ℂ) 0)
    (haU_holo0 : DifferentiableOn ℂ (fun z ↦ aU z 0) {z : ℂ | 0 < z.im})
    (haU_ne : ∃ z₀ : ℂ, 0 < z₀.im ∧ aU z₀ 0 ≠ 0)
    (haU_gap0 : ∀ ξ ∈ Set.Ioo (-P.ρ) P.ρ, a (ξ : ℂ) 0 = aU ((ξ : ℂ) + discreteP P.ρ ξ) 0)
    (hξ_mem : ∀ t ≥ 0, ξk t ∈ Set.Ioo (-P.ρ) P.ρ) (hξ_cont : ContinuousOn ξk (Set.Ici 0))
    (hξ_zero : ∀ t ≥ 0, a (ξk t : ℂ) t = 0) : ∀ t ≥ 0, ξk t = ξk 0 := by
  let H : Set ℂ := {z : ℂ | 0 < z.im}
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hH_conn : IsPreconnected H :=
    (convex_iff_forall_pos.mpr fun x hx y hy c₁ c₂ hc₁ hc₂ _ ↦ by
      have h1 := mul_lt_mul_of_pos_left (show 0 < x.im from hx) hc₁
      have h2 := mul_lt_mul_of_pos_left (show 0 < y.im from hy) hc₂
      change 0 < (c₁ • x + c₂ • y).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      linarith).isPreconnected
  have haU_an : AnalyticOnNhd ℂ (fun z ↦ aU z 0) H := haU_holo0.analyticOnNhd hH_open
  have him_pos : ∀ ξ ∈ Set.Ioo (-P.ρ) P.ρ, ((ξ : ℂ) + discreteP P.ρ ξ) ∈ H := fun ξ hξ ↦ by
    change 0 < ((ξ : ℂ) + discreteP P.ρ ξ).im
    rw [discreteP_def]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    exact Real.sqrt_pos.mpr (sq_sub_pos P hξ)
  let aGap : ℂ → ℝ → ℂ := fun z t ↦ if z.re ∈ Set.Ioo (-P.ρ) P.ρ then a z t else 1
  have hmc : Continuous (fun ξ : ℝ ↦ (ξ : ℂ) + discreteP P.ρ ξ) := by
    rw [show (fun ξ : ℝ ↦ (ξ : ℂ) + discreteP P.ρ ξ) =
      fun ξ : ℝ ↦ (ξ : ℂ) + I * (Real.sqrt (P.ρ ^ 2 - ξ ^ 2) : ℂ) from
      funext fun ξ ↦ by rw [discreteP_def]]; fun_prop
  refine discrete_eigenvalue_const_of_isolated_zeros (a := aGap)
    (fun ξ t ht ↦ by
      simp only [aGap, Complex.ofReal_re]; split_ifs with hξ
      · exact ha_const ξ t ht
      · rfl) hξ_cont
    (fun t ht ↦ by
      simp only [aGap, Complex.ofReal_re, ite_eq_left_iff.mpr fun h ↦ absurd (hξ_mem t ht) h]
      exact hξ_zero t ht) fun x hx ↦ by
    by_cases hxm : x ∈ Set.Ioo (-P.ρ) P.ρ
    · have hne_near : ∀ᶠ w in 𝓝[≠] ((x : ℂ) + discreteP P.ρ x), aU w 0 ≠ 0 := by
        by_contra hnot; rw [Filter.not_eventually] at hnot; obtain ⟨z₀, hz₀H, hz₀ne⟩ := haU_ne
        exact hz₀ne (haU_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hH_conn
          (him_pos x hxm) (hnot.mono fun _ hw ↦ not_ne_iff.mp hw) hz₀H)
      have hpull : ∀ᶠ y : ℝ in 𝓝[≠] x, aU ((y : ℂ) + discreteP P.ρ y) 0 ≠ 0 :=
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hmc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by
            filter_upwards [self_mem_nhdsWithin] with (y : ℝ) (hy : y ≠ x) heq
            have hre := congrArg Complex.re heq
            simp only [discreteP_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero,
              add_zero] at hre; exact hy hre)).eventually hne_near
      rw [eventually_nhdsWithin_iff] at hpull
      filter_upwards [isOpen_Ioo.mem_nhds hxm, hpull] with y hym hyi hy0
      by_contra hyne
      simp only [aGap, Complex.ofReal_re, ite_eq_left_iff.mpr fun h ↦ absurd hym h] at hy0
      rw [haU_gap0 y hym] at hy0; exact hyi hyne hy0
    · simp only [aGap, Complex.ofReal_re, ite_eq_right_iff.mpr fun h ↦ absurd h hxm] at hx
      exact absurd hx one_ne_zero

/-- **Theorem 2** (sharp repaired evolution theorem under Condition (B)): for a solution
$(u, F_k, G_k)$ of the defocusing NLS equation with self-consistent source under Condition (B) and
its scattering data $D = \{a(\xi, t), b(\xi, t), \xi_k(t), c_k(t)\}$ with upper-half-plane
uniformization extension $a_U(z, t)$ ($\mathrm{Im}\,z > 0$), for every $t \ge 0$:
1. $a(\xi, t) = a(\xi, 0)$ for all $\xi \in \mathbb{R}$ and $a_U(z, t) = a_U(z, 0)$ on
   $\mathrm{Im}\,z > 0$;
2. $b(\xi, t) = b(\xi, 0)\exp(-2i\rho^2 t - 4i\xi p(\xi) t)$ for $\xi \in \Sigma$;
3. $\xi_k(t) = \xi_k(0)$ for $k = 1, \dots, N$;
4. $c_k(t) = c_k(0)\exp\bigl(-2i\rho^2 t - 4i\xi_k(0) p_k t +
   i\int_0^t (\beta_k(\tau) - \beta_k^*(\tau)) B_k(\tau)\,d\tau\bigr)$. -/
theorem theorem2_evolution_caseB (P : BoundaryParams) (N : ℕ) (u : ℝ → ℝ → ℂ)
    (fMinus fPlus : ℂ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (D : ScatteringData N)
    (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (B : Fin N → ℝ → ℝ)
    (α β adot : Fin N → ℝ → ℂ) (h : Fin N → ℝ → ℝ → Fin 2 → ℂ)
    (φMinus φPlus : ℂ → (Fin N ⊕ Fin N) → ℝ → ℝ → Fin 2 → ℂ)
    (φ1Minus φ2Plus : Fin N → (Fin N ⊕ Fin N) → ℝ → ℝ → ℂ) (aU : ℂ → ℝ → ℂ)
    (hnls : ∀ x t : ℝ, 0 ≤ t → SatisfiesNLSWithSourceAt N u F G x t)
    (hD : IsScatteringDataFor P N u fMinus fPlus D)
    (hCondB : SatisfiesConditionB N u (fun n t ↦ (D.ξ n t : ℂ)) F G B)
    (hβ_cont : ∀ m : Fin N, Continuous (β m))
    (hu_reg : ∀ x t : ℝ, 0 ≤ t → DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧ DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hcont_diff : ∀ ξ ∈ Set.Iio (-P.ρ) ∪ Set.Ioi P.ρ, ∀ t ≥ 0,
      DifferentiableAt ℝ (fun s ↦ D.a (ξ : ℂ) s) t ∧ DifferentiableAt ℝ (fun s ↦ D.b (ξ : ℂ) s) t ∧
      ∀ i j : Fin 2, DifferentiableAt ℝ (fun s ↦ fPlus (ξ : ℂ) 0 s i j) t)
    (hcont_mixed : ∀ ξ ∈ Set.Iio (-P.ρ) ∪ Set.Ioi P.ρ, ∀ x t : ℝ, 0 ≤ t →
      HasZSMixedDerivAt u (ξ : ℂ) (fun y s ↦ col0 (fMinus (ξ : ℂ) y s)) x t ∧
      HasZSMixedDerivAt u (ξ : ℂ) (fun y s ↦ col1 (fMinus (ξ : ℂ) y s)) x t ∧
      HasZSMixedDerivAt u (ξ : ℂ) (fun y s ↦ col0 (fPlus (ξ : ℂ) y s)) x t ∧
      HasZSMixedDerivAt u (ξ : ℂ) (fun y s ↦ col1 (fPlus (ξ : ℂ) y s)) x t)
    (hcont_asymp : ∀ ξ ∈ Set.Iio (-P.ρ) ∪ Set.Ioi P.ρ, ∀ t ≥ 0, ∀ i j : Fin 2,
      Tendsto (fun x ↦ (fMinus (ξ : ℂ) x t -
        P.jostModelMinus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ (fPlus (ξ : ℂ) x t -
        P.jostModelPlus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ ((entrywiseDeriv (fun s ↦ fMinus (ξ : ℂ) x s) t -
        zsTimeMatrix u (ξ : ℂ) x t * fMinus (ξ : ℂ) x t) -
        (-(I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ)) •
        (P.jostModelMinus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t * pauli3))) i j) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ ((entrywiseDeriv (fun s ↦ fPlus (ξ : ℂ) x s) t -
        zsTimeMatrix u (ξ : ℂ) x t * fPlus (ξ : ℂ) x t) -
        (-(I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ)) •
        (P.jostModelPlus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t * pauli3))) i j) atTop (𝓝 0))
    (hsrc_asymp : ∀ ξ ∈ Set.Iio (-P.ρ) ∪ Set.Ioi P.ρ, ∀ t ≥ 0, ∀ (n : Fin N) (i j : Fin 2),
      Tendsto (fun x ↦ (outerMatrix (F n x t) (φMinus (ξ : ℂ) (Sum.inl n) x t) -
        ((-I * α n t / ((ξ : ℂ) - (D.ξ n t : ℂ))) • sourceAsympMinusMat P (D.ξ n t) t) * pauli3 *
        P.jostModelMinus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ (outerMatrix (vecInvolution (F n x t)) (φMinus (ξ : ℂ) (Sum.inr n) x t) -
        ((-I * star (α n t) / ((ξ : ℂ) - (D.ξ n t : ℂ))) •
        sourceAsympMinusConjMat P (D.ξ n t) t) * pauli3 *
        P.jostModelMinus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ (outerMatrix (F n x t) (φPlus (ξ : ℂ) (Sum.inl n) x t) -
        ((I * α n t / ((ξ : ℂ) - (D.ξ n t : ℂ))) • sourceAsympPlusMat P (D.ξ n t) t) * pauli3 *
        P.jostModelPlus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ (outerMatrix (vecInvolution (F n x t)) (φPlus (ξ : ℂ) (Sum.inr n) x t) -
        ((I * star (α n t) / ((ξ : ℂ) - (D.ξ n t : ℂ))) • sourceAsympPlusConjMat P (D.ξ n t) t) *
        pauli3 * P.jostModelPlus (ξ : ℂ) (spectralP P.ρ ξ : ℂ) x t) i j) atTop (𝓝 0))
    (hφ_eq30 : ∀ ξ ∈ Set.Iio (-P.ρ) ∪ Set.Ioi P.ρ, ∀ x t : ℝ, 0 ≤ t → ∀ k : Fin N ⊕ Fin N,
      (sigma3Pairing (extSourceVec G k x t) (col0 (fMinus (ξ : ℂ) x t)) +
          I * ((ξ : ℂ) - (extEigenvalue D.ξ k t : ℂ)) * φMinus (ξ : ℂ) k x t 0 = 0 ∧
        sigma3Pairing (extSourceVec G k x t) (col1 (fMinus (ξ : ℂ) x t)) +
          I * ((ξ : ℂ) - (extEigenvalue D.ξ k t : ℂ)) * φMinus (ξ : ℂ) k x t 1 = 0) ∧
      (sigma3Pairing (extSourceVec G k x t) (col0 (fPlus (ξ : ℂ) x t)) +
          I * ((ξ : ℂ) - (extEigenvalue D.ξ k t : ℂ)) * φPlus (ξ : ℂ) k x t 0 = 0 ∧
        sigma3Pairing (extSourceVec G k x t) (col1 (fPlus (ξ : ℂ) x t)) +
          I * ((ξ : ℂ) - (extEigenvalue D.ξ k t : ℂ)) * φPlus (ξ : ℂ) k x t 1 = 0))
    (hab_cont : ∀ t ≥ 0, ContinuousOn (fun ξ : ℝ ↦ D.a (ξ : ℂ) t) (continuousSpectrum P.ρ) ∧
      ContinuousOn (fun ξ : ℝ ↦ D.b (ξ : ℂ) t) (continuousSpectrum P.ρ))
    (haU_holo : ∀ t : ℝ, 0 ≤ t → DifferentiableOn ℂ (fun z ↦ aU z t) {z : ℂ | 0 < z.im})
    (haU_cont : ∀ t : ℝ, 0 ≤ t →
      ContinuousOn (fun z ↦ aU z t) {z : ℂ | 0 < z.im ∨ (z.im = 0 ∧ P.ρ < |z.re|)})
    (haU_sigma : ∀ (ξ t : ℝ), 0 ≤ t → ξ ∈ continuousSpectrum P.ρ →
      D.a (ξ : ℂ) t = aU ((ξ : ℂ) + (spectralP P.ρ ξ : ℂ)) t)
    (haU_gap : ∀ (ξ t : ℝ), 0 ≤ t → ξ ∈ Set.Ioo (-P.ρ) P.ρ →
      D.a (ξ : ℂ) t = aU ((ξ : ℂ) + discreteP P.ρ ξ) t)
    (hξ_cont : ∀ m : Fin N, ContinuousOn (D.ξ m) (Set.Ici 0))
    (hξ_inj : Function.Injective (fun m : Fin N ↦ D.ξ m 0))
    (hdisc_t : ∀ (m : Fin N) (t : ℝ), 0 ≤ t → D.c m t ≠ 0 ∧ DifferentiableAt ℝ (D.c m) t ∧
      adot m t ≠ 0 ∧ star (adot m t) = Complex.exp (I * (P.theta : ℂ)) * adot m t)
    (hdisc_reg : ∀ (m : Fin N) (x t : ℝ), 0 ≤ t →
      (∀ i : Fin 2, DifferentiableAt ℝ (fun s ↦ col1 (fPlus (D.ξ m 0 : ℂ) x s) i) t) ∧
      SatisfiesSpectralVecAt u (D.ξ m 0 : ℂ) (fun y ↦ col0 (fMinus (D.ξ m 0 : ℂ) y t)) x t ∧
      SatisfiesSpectralVecAt u (D.ξ m 0 : ℂ) (fun y ↦ col1 (fPlus (D.ξ m 0 : ℂ) y t)) x t)
    (hdisc_mixed : ∀ (m : Fin N) (x t : ℝ), 0 < t →
      HasZSMixedDerivAt u (D.ξ m 0 : ℂ) (fun y s ↦ col0 (fMinus (D.ξ m 0 : ℂ) y s)) x t ∧
      HasZSMixedDerivAt u (D.ξ m 0 : ℂ) (fun y s ↦ col1 (fPlus (D.ξ m 0 : ℂ) y s)) x t)
    (hbound : ∀ (m : Fin N) (x t : ℝ), 0 ≤ t →
      F m x t = α m t • col1 (fPlus (D.ξ m t : ℂ) x t) ∧
      G m x t = (β m t / adot m t) • (pauli1 *ᵥ col0 (fMinus (D.ξ m t : ℂ) x t)) +
        pauli1 *ᵥ h m x t ∧
      wronskian (col0 (fMinus (D.ξ m t : ℂ) x t)) (h m x t) = -(2 * discreteP P.ρ (D.ξ m t) *
        ((D.ξ m t : ℂ) - discreteP P.ρ (D.ξ m t)) / (P.ρ : ℂ) ^ 2) * D.c m t ∧
      vecInvolution (col1 (fPlus (D.ξ m t : ℂ) x t)) =
        caseBGammaPlus P t (D.ξ m t) • col1 (fPlus (D.ξ m t : ℂ) x t) ∧
      vecInvolution (col0 (fMinus (D.ξ m t : ℂ) x t)) =
        star (caseBGammaMinus P t (D.ξ m t)) • col0 (fMinus (D.ξ m t : ℂ) x t) ∧
      vecInvolution (h m x t) =
        (star (caseBGammaMinus P t (D.ξ m t)) / Complex.exp (I * (P.theta : ℂ))) • h m x t)
    (hφ12 : ∀ (m : Fin N) (x t : ℝ), 0 ≤ t →
      (∀ k : Fin N ⊕ Fin N, k ≠ Sum.inl m → k ≠ Sum.inr m →
        sigma3Pairing (extSourceVec G k x t) (col0 (fMinus (D.ξ m t : ℂ) x t)) +
            I * ((D.ξ m t : ℂ) - (extEigenvalue D.ξ k t : ℂ)) * φ1Minus m k x t = 0 ∧
          sigma3Pairing (extSourceVec G k x t) (col1 (fPlus (D.ξ m t : ℂ) x t)) +
            I * ((D.ξ m t : ℂ) - (extEigenvalue D.ξ k t : ℂ)) * φ2Plus m k x t = 0) ∧
      (∀ k : Fin N ⊕ Fin N, (k = Sum.inl m ∨ k = Sum.inr m) →
        HasDerivAt (fun y ↦ φ1Minus m k y t)
          (vecDot (extSourceVec G k x t) (col0 (fMinus (D.ξ m t : ℂ) x t))) x ∧
        HasDerivAt (fun y ↦ φ2Plus m k y t)
          (vecDot (extSourceVec G k x t) (col1 (fPlus (D.ξ m t : ℂ) x t))) x) ∧
      φ1Minus m (Sum.inl m) x t - D.c m t * φ2Plus m (Sum.inl m) x t =
        I * adot m t * sigma3Pairing (G m x t) (h m x t) ∧
      φ1Minus m (Sum.inr m) x t - D.c m t * φ2Plus m (Sum.inr m) x t =
        I * adot m t * sigma3Pairing (vecInvolution (G m x t)) (h m x t))
    (hdisc_lim : ∀ (m : Fin N) (t : ℝ), 0 ≤ t → ∀ i : Fin 2,
      Tendsto (fun x : ℝ ↦ Complex.exp (I * discreteP P.ρ (D.ξ m 0) * (x : ℂ)) *
        (col0 (fMinus (D.ξ m 0 : ℂ) x t) i -
          col0 (P.jostModelMinus (D.ξ m 0 : ℂ) (discreteP P.ρ (D.ξ m 0)) x t) i)) atBot (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ Complex.exp (-I * discreteP P.ρ (D.ξ m 0) * (x : ℂ)) *
        (col1 (fPlus (D.ξ m 0 : ℂ) x t) i -
          col1 (P.jostModelPlus (D.ξ m 0 : ℂ) (discreteP P.ρ (D.ξ m 0)) x t) i)) atTop (𝓝 0))
    (hH_disc_lim : ∀ (m : Fin N) (t : ℝ), 0 < t → ∀ i : Fin 2,
      Tendsto (fun x : ℝ ↦ Complex.exp (I * discreteP P.ρ (D.ξ m 0) * (x : ℂ)) *
        (laxEvolutionVec N u (D.ξ m 0 : ℂ) F (fun y s ↦ col0 (fMinus (D.ξ m 0 : ℂ) y s))
          (φ1Minus m) x t i -
          (-I * (P.ρ : ℂ) ^ 2 - 2 * I * (D.ξ m 0 : ℂ) * discreteP P.ρ (D.ξ m 0)) *
            col0 (P.jostModelMinus (D.ξ m 0 : ℂ) (discreteP P.ρ (D.ξ m 0)) x t) i))
        atBot (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ Complex.exp (-I * discreteP P.ρ (D.ξ m 0) * (x : ℂ)) *
        (laxEvolutionVec N u (D.ξ m 0 : ℂ) F (fun y s ↦ col1 (fPlus (D.ξ m 0 : ℂ) y s))
          (φ2Plus m) x t i -
          (I * (P.ρ : ℂ) ^ 2 + 2 * I * (D.ξ m 0 : ℂ) * discreteP P.ρ (D.ξ m 0)) *
            col1 (P.jostModelPlus (D.ξ m 0 : ℂ) (discreteP P.ρ (D.ξ m 0)) x t) i))
        atTop (𝓝 0)) :
    ∀ t : ℝ, 0 ≤ t →
      ((∀ ξ : ℝ, D.a (ξ : ℂ) t = D.a (ξ : ℂ) 0) ∧
        (∀ z : ℂ, 0 < z.im → aU z t = aU z 0)) ∧
      (∀ ξ ∈ continuousSpectrum P.ρ, D.b (ξ : ℂ) t = D.b (ξ : ℂ) 0 *
        Complex.exp (-2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ) -
          4 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ) * (t : ℂ))) ∧
      (∀ k : Fin N, D.ξ k t = D.ξ k 0) ∧
      (∀ k : Fin N, D.c k t = D.c k 0 * Complex.exp (-2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ) -
        4 * I * (D.ξ k 0 : ℂ) * discreteP P.ρ (D.ξ k 0) * (t : ℂ) +
        I * ∫ τ in (0 : ℝ)..t, (β k τ - star (β k τ)) * (B k τ : ℂ))) := by
  rw [isScatteringDataFor_iff] at hD; rw [satisfiesConditionB_iff] at hCondB
  have hα_all : ∀ (n : Fin N) (t : ℝ), 0 ≤ t → α n t = -((P.ρ : ℂ) ^ 2 /
      (2 * discreteP P.ρ (D.ξ n t) * ((D.ξ n t : ℂ) - discreteP P.ρ (D.ξ n t)))) * (B n t : ℂ) :=
    fun n t ht ↦ alpha_eq_of_conditionB P (hD.2 n t).1 (hdisc_t n t ht).1 (hbound n 0 t ht).1
      (hbound n 0 t ht).2.1 ((hD.2 n t).2.2 0) (hbound n 0 t ht).2.2.1 ((hCondB.2 n t ht).2.2.2 0)
  have hmem : Set.Iio (-P.ρ) ∪ Set.Ioi P.ρ ⊆ continuousSpectrum P.ρ := fun _ hξ ↦
    mem_continuousSpectrum_iff.mpr (hξ.imp le_of_lt le_of_lt)
  have hclos : continuousSpectrum P.ρ ⊆ closure (Set.Iio (-P.ρ) ∪ Set.Ioi P.ρ) := by
    rw [show continuousSpectrum P.ρ = Set.Iic (-P.ρ) ∪ Set.Ici P.ρ from
      Set.ext fun _ ↦ mem_continuousSpectrum_iff, closure_union, closure_Iio, closure_Ioi]
  have hab_ode : ∀ ξ ∈ Set.Iio (-P.ρ) ∪ Set.Ioi P.ρ, ∀ t ≥ 0,
      deriv (fun s ↦ D.a (ξ : ℂ) s) t = 0 ∧ deriv (fun s ↦ D.b (ξ : ℂ) s) t =
        (-2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ)) * D.b (ξ : ℂ) t := by
    intro ξ hξ t ht
    obtain ⟨hda, hdb, hfP_t⟩ := hcont_diff ξ hξ t ht
    have hξ_ne : ∀ k : Fin N ⊕ Fin N, (ξ : ℂ) - (extEigenvalue D.ξ k t : ℂ) ≠ 0 := fun k ↦ by
      have hk : extEigenvalue D.ξ k t ∈ Set.Ioo (-P.ρ) P.ρ := by
        cases k with
        | inl n => rw [extEigenvalue_inl]; exact (hD.2 n t).1
        | inr n => rw [extEigenvalue_inr]; exact (hD.2 n t).1
      exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (hξ.elim
        (fun hL ↦ ne_of_lt (lt_trans hL hk.1)) (fun hR ↦ ne_of_gt (lt_trans hk.2 hR))))
    have hG_s := fun k y ↦ satisfiesAdjointSpectralVecAt_extSourceVec u D.ξ G y t
      (fun n ↦ (hCondB.2 n t ht).2.2.1 y) k
    have hHM_s := fun x ↦ lemma1_laxEvolutionMat_satisfiesSpectralMatAt N u (ξ : ℂ) D.ξ F G
      (fMinus (ξ : ℂ)) (φMinus (ξ : ℂ)) x t (hu_reg x t ht).1 (hu_reg x t ht).2.1
      (hu_reg x t ht).2.2 (hnls x t ht) (fun n ↦ (hCondB.2 n t ht).2.1 x)
      (hD.1 ξ (hmem hξ) x t).1
      ((hasZSMixedDerivAt_iff _ _ _ _ _).mp (hcont_mixed ξ hξ x t ht).1)
      ((hasZSMixedDerivAt_iff _ _ _ _ _).mp (hcont_mixed ξ hξ x t ht).2.1)
      (fun k ↦ ⟨hasDerivAt_of_eq30_forall u (hξ_ne k) (fun y ↦ extSourceVec G k y t)
          (fun y ↦ col0 (fMinus (ξ : ℂ) y t)) (fun y ↦ φMinus (ξ : ℂ) k y t 0) x t (hG_s k x)
          ((satisfiesSpectralMatAt_iff_cols _ _ _ _ _).mp (hD.1 ξ (hmem hξ) x t).1).1
          (fun y ↦ (hφ_eq30 ξ hξ y t ht k).1.1), (hφ_eq30 ξ hξ x t ht k).1.1⟩)
      (fun k ↦ ⟨hasDerivAt_of_eq30_forall u (hξ_ne k) (fun y ↦ extSourceVec G k y t)
          (fun y ↦ col1 (fMinus (ξ : ℂ) y t)) (fun y ↦ φMinus (ξ : ℂ) k y t 1) x t (hG_s k x)
          ((satisfiesSpectralMatAt_iff_cols _ _ _ _ _).mp (hD.1 ξ (hmem hξ) x t).1).2
          (fun y ↦ (hφ_eq30 ξ hξ y t ht k).1.2), (hφ_eq30 ξ hξ x t ht k).1.2⟩)
    have hHP_s := fun x ↦ lemma1_laxEvolutionMat_satisfiesSpectralMatAt N u (ξ : ℂ) D.ξ F G
      (fPlus (ξ : ℂ)) (φPlus (ξ : ℂ)) x t (hu_reg x t ht).1 (hu_reg x t ht).2.1
      (hu_reg x t ht).2.2 (hnls x t ht) (fun n ↦ (hCondB.2 n t ht).2.1 x)
      (hD.1 ξ (hmem hξ) x t).2.1
      ((hasZSMixedDerivAt_iff _ _ _ _ _).mp (hcont_mixed ξ hξ x t ht).2.2.1)
      ((hasZSMixedDerivAt_iff _ _ _ _ _).mp (hcont_mixed ξ hξ x t ht).2.2.2)
      (fun k ↦ ⟨hasDerivAt_of_eq30_forall u (hξ_ne k) (fun y ↦ extSourceVec G k y t)
          (fun y ↦ col0 (fPlus (ξ : ℂ) y t)) (fun y ↦ φPlus (ξ : ℂ) k y t 0) x t (hG_s k x)
          ((satisfiesSpectralMatAt_iff_cols _ _ _ _ _).mp (hD.1 ξ (hmem hξ) x t).2.1).1
          (fun y ↦ (hφ_eq30 ξ hξ y t ht k).2.1), (hφ_eq30 ξ hξ x t ht k).2.1⟩)
      (fun k ↦ ⟨hasDerivAt_of_eq30_forall u (hξ_ne k) (fun y ↦ extSourceVec G k y t)
          (fun y ↦ col1 (fPlus (ξ : ℂ) y t)) (fun y ↦ φPlus (ξ : ℂ) k y t 1) x t (hG_s k x)
          ((satisfiesSpectralMatAt_iff_cols _ _ _ _ _).mp (hD.1 ξ (hmem hξ) x t).2.1).2
          (fun y ↦ (hφ_eq30 ξ hξ y t ht k).2.2), (hφ_eq30 ξ hξ x t ht k).2.2⟩)
    have hp_sq := spectralP_sq P.hρ.le (hmem hξ)
    have hpos : 0 < ξ ^ 2 - P.ρ ^ 2 := by
      rcases hξ with hL | hR
      · have hL' : ξ < -P.ρ := Set.mem_Iio.mp hL; nlinarith [P.hρ]
      · have hR' : P.ρ < ξ := Set.mem_Ioi.mp hR; nlinarith [P.hρ]
    have hp_ne : (spectralP P.ρ ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
      simp only [spectralP_def]; split_ifs
      · exact (Real.sqrt_pos.mpr hpos).ne'
      · exact neg_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
    have hdetE_ne : (2 * (spectralP P.ρ ξ : ℂ) * ((ξ : ℂ) - (spectralP P.ρ ξ : ℂ)) /
        (P.ρ : ℂ) ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hp_ne) fun h0 ↦ by
        rw [(sub_eq_zero.mp h0).symm] at hp_sq
        exact (Complex.ofReal_ne_zero.mpr P.hρ.ne') (sq_eq_zero_iff.mp (by
          linear_combination hp_sq))) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr P.hρ.ne'))
    have hdM : (fMinus (ξ : ℂ) 0 t).det ≠ 0 := by
      rw [det_jostSolution_of_tendsto u _ t atBot P.hρ.ne' hp_sq
        (fun x ↦ (hD.1 ξ (hmem hξ) x t).1) (det_tendsto_of_entry_tendsto_B fun i j ↦ by
          simpa only [BoundaryParams.jostModelMinus_def] using (hcont_asymp ξ hξ t ht i j).1) 0]
      exact hdetE_ne
    have hdP : (fPlus (ξ : ℂ) 0 t).det ≠ 0 := by
      rw [det_jostSolution_of_tendsto u _ t atTop P.hρ.ne' hp_sq
        (fun x ↦ (hD.1 ξ (hmem hξ) x t).2.1) (det_tendsto_of_entry_tendsto_B fun i j ↦ by
          simpa only [BoundaryParams.jostModelPlus_def] using (hcont_asymp ξ hξ t ht i j).2.1) 0]
      exact hdetE_ne
    have hHM := laxEvolutionMat_eq_caseB_atBot P N u ξ (fun n ↦ D.ξ n t) F (fMinus (ξ : ℂ))
      (φMinus (ξ : ℂ)) (fun n ↦ α n t) (fun n ↦ B n t) t (fun x ↦ (hD.1 ξ (hmem hξ) x t).1)
      hHM_s hdM (fun n ↦ (hD.2 n t).1) (fun n ↦ hα_all n t ht)
      (fun i j ↦ (hcont_asymp ξ hξ t ht i j).1) (fun i j ↦ (hcont_asymp ξ hξ t ht i j).2.2.1)
      (fun n i j ↦ ⟨(hsrc_asymp ξ hξ t ht n i j).1, (hsrc_asymp ξ hξ t ht n i j).2.1⟩) 0
    have hHP := laxEvolutionMat_eq_caseB_atTop P N u ξ (fun n ↦ D.ξ n t) F (fPlus (ξ : ℂ))
      (φPlus (ξ : ℂ)) (fun n ↦ α n t) (fun n ↦ B n t) t (fun x ↦ (hD.1 ξ (hmem hξ) x t).2.1)
      hHP_s hdP (fun n ↦ (hD.2 n t).1) (fun n ↦ hα_all n t ht)
      (fun i j ↦ (hcont_asymp ξ hξ t ht i j).2.1) (fun i j ↦ (hcont_asymp ξ hξ t ht i j).2.2.2)
      (fun n i j ↦ ⟨(hsrc_asymp ξ hξ t ht n i j).2.2.1, (hsrc_asymp ξ hξ t ht n i j).2.2.2⟩) 0
    have hS_t : ∀ i j : Fin 2, DifferentiableAt ℝ
        (fun s ↦ scatteringMatrix (D.a (ξ : ℂ) s) (D.b (ξ : ℂ) s) i j) t := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
        scatteringMatrix_zero_zero, scatteringMatrix_zero_one, scatteringMatrix_one_zero,
        scatteringMatrix_one_one]
      · exact hda
      · exact (hasDerivAt_star_B hdb.hasDerivAt).differentiableAt
      · exact hdb
      · exact (hasDerivAt_star_B hda.hasDerivAt).differentiableAt
    obtain ⟨ha0, hb0⟩ := scatteringMatrix_ode_of_lax hdP
      ((curlyH_eq_fPlus_mul_deriv_S N u (ξ : ℂ) D.ξ F G (fMinus (ξ : ℂ)) (fPlus (ξ : ℂ))
        (φMinus (ξ : ℂ)) (φPlus (ξ : ℂ)) (fun s ↦ scatteringMatrix (D.a (ξ : ℂ) s) (D.b (ξ : ℂ) s))
        0 t (fun s ↦ (hD.1 ξ (hmem hξ) 0 s).2.2) hfP_t hS_t hξ_ne
        (fun k ↦ (hφ_eq30 ξ hξ 0 t ht k).1) (fun k ↦ (hφ_eq30 ξ hξ 0 t ht k).2)).symm.trans
        (curlyH_eq_commutator (hD.1 ξ (hmem hξ) 0 t).2.2 hHM hHP))
    exact ⟨ha0, by linear_combination hb0⟩
  have ha_spec : ∀ t ≥ 0, ∀ ξ ∈ continuousSpectrum P.ρ, D.a (ξ : ℂ) t = D.a (ξ : ℂ) 0 :=
    fun t ht ↦ Set.EqOn.of_subset_closure
      (fun ξ hξ ↦ scattering_a_const_of_deriv_zero ht fun s hs ↦ by
        have hd := (hcont_diff ξ hξ s hs.1).1.hasDerivAt
        rwa [(hab_ode ξ hξ s hs.1).1] at hd)
      (hab_cont t ht).1 (hab_cont 0 le_rfl).1 hmem hclos
  have ha_both : ∀ t ≥ 0,
      (∀ ξ : ℝ, D.a (ξ : ℂ) t = D.a (ξ : ℂ) 0) ∧ (∀ z : ℂ, 0 < z.im → aU z t = aU z 0) :=
    fun t ht ↦ scattering_a_const_of_upperHalfPlane P D.a aU t (ha_spec t ht)
      (fun s hs ↦ hs.elim (fun h ↦ h ▸ haU_holo t ht) (fun h ↦ h ▸ haU_holo 0 le_rfl))
      (fun s hs ↦ hs.elim (fun h ↦ h ▸ haU_cont t ht) (fun h ↦ h ▸ haU_cont 0 le_rfl))
      (fun η s hs hη ↦ hs.elim (fun h ↦ h ▸ haU_sigma η t ht hη)
        (fun h ↦ h ▸ haU_sigma η 0 le_rfl hη))
      (fun η s hs hη ↦ hs.elim (fun h ↦ h ▸ haU_gap η t ht hη)
        (fun h ↦ h ▸ haU_gap η 0 le_rfl hη))
  have hb_all : ∀ t ≥ 0, ∀ ξ ∈ continuousSpectrum P.ρ, D.b (ξ : ℂ) t = D.b (ξ : ℂ) 0 *
      Complex.exp (-2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ) -
        4 * I * (ξ : ℂ) * (spectralP P.ρ ξ : ℂ) * (t : ℂ)) := fun t ht ↦
    Set.EqOn.of_subset_closure
      (fun ξ hξ ↦ scattering_b_evolution ht fun s hs ↦ by
        have hd := (hcont_diff ξ hξ s hs.1).2.1.hasDerivAt
        rwa [(hab_ode ξ hξ s hs.1).2] at hd)
      (hab_cont t ht).2
      (have hp_c := continuousOn_spectralP P.hρ; (hab_cont 0 le_rfl).2.mul (by fun_prop))
      hmem hclos
  have haU_ne : ∃ z₀ : ℂ, 0 < z₀.im ∧ aU z₀ 0 ≠ 0 := by
    set ξ₀ : ℝ := 2 * P.ρ
    have hξ₀_gt : ξ₀ ∈ Set.Iio (-P.ρ) ∪ Set.Ioi P.ρ :=
      Or.inr (Set.mem_Ioi.mpr (by dsimp [ξ₀]; linarith [P.hρ]))
    have hξ₀_mem : ξ₀ ∈ continuousSpectrum P.ρ := hmem hξ₀_gt
    have hp₀_sq := spectralP_sq P.hρ.le hξ₀_mem
    have hp₀_pos : 0 < spectralP P.ρ ξ₀ := by
      rw [spectralP_def, ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp [ξ₀]; linarith [P.hρ]) h]
      exact Real.sqrt_pos.mpr (by dsimp [ξ₀]; nlinarith [P.hρ])
    have hdetE₀_ne : (2 * (spectralP P.ρ ξ₀ : ℂ) * ((ξ₀ : ℂ) - (spectralP P.ρ ξ₀ : ℂ)) /
        (P.ρ : ℂ) ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hp₀_pos.ne'))
        fun h0 ↦ by
          rw [(sub_eq_zero.mp h0).symm] at hp₀_sq
          exact (Complex.ofReal_ne_zero.mpr P.hρ.ne') (sq_eq_zero_iff.mp (by
            linear_combination hp₀_sq))) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr P.hρ.ne'))
    have hdM₀ : (fMinus (ξ₀ : ℂ) 0 0).det =
        2 * (spectralP P.ρ ξ₀ : ℂ) * ((ξ₀ : ℂ) - (spectralP P.ρ ξ₀ : ℂ)) / (P.ρ : ℂ) ^ 2 :=
      det_jostSolution_of_tendsto u _ 0 atBot P.hρ.ne' hp₀_sq (fun x ↦ (hD.1 ξ₀ hξ₀_mem x 0).1)
        (det_tendsto_of_entry_tendsto_B fun i j ↦ by
          simpa only [BoundaryParams.jostModelMinus_def] using
            (hcont_asymp ξ₀ hξ₀_gt 0 le_rfl i j).1) 0
    have hdP₀ : (fPlus (ξ₀ : ℂ) 0 0).det =
        2 * (spectralP P.ρ ξ₀ : ℂ) * ((ξ₀ : ℂ) - (spectralP P.ρ ξ₀ : ℂ)) / (P.ρ : ℂ) ^ 2 :=
      det_jostSolution_of_tendsto u _ 0 atTop P.hρ.ne' hp₀_sq (fun x ↦ (hD.1 ξ₀ hξ₀_mem x 0).2.1)
        (det_tendsto_of_entry_tendsto_B fun i j ↦ by
          simpa only [BoundaryParams.jostModelPlus_def] using
            (hcont_asymp ξ₀ hξ₀_gt 0 le_rfl i j).2.1) 0
    have hunim := scattering_unimodular (hD.1 ξ₀ hξ₀_mem 0 0).2.2
      (hdM₀.trans hdP₀.symm) (by rw [hdP₀]; exact hdetE₀_ne)
    have ha₀_ne : D.a (ξ₀ : ℂ) 0 ≠ 0 := fun ha0 ↦ by
      rw [ha0, zero_mul, zero_sub] at hunim
      have hre := congrArg Complex.re hunim; simp only [Complex.neg_re, Complex.one_re] at hre
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hre
      linarith [Complex.normSq_nonneg (D.b (ξ₀ : ℂ) 0)]
    set r₀ : ℝ := ξ₀ + spectralP P.ρ ξ₀
    have hr₀_gt : P.ρ < r₀ := by dsimp [r₀, ξ₀]; linarith [P.hρ, hp₀_pos]
    have haU_r₀_ne : aU (r₀ : ℂ) 0 ≠ 0 := by
      have hsig := haU_sigma ξ₀ 0 le_rfl hξ₀_mem
      rw [show (ξ₀ : ℂ) + (spectralP P.ρ ξ₀ : ℂ) = (r₀ : ℂ) by dsimp only [r₀]; push_cast; rfl]
        at hsig
      rwa [← hsig]
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((haU_cont 0 le_rfl (r₀ : ℂ) (Or.inr ⟨rfl, by
        simp only [Complex.ofReal_re, abs_of_pos (lt_trans P.hρ hr₀_gt)]; exact hr₀_gt⟩)).eventually
        (isOpen_ne.mem_nhds haU_r₀_ne))
    have hz₀_im : 0 < ((r₀ : ℂ) + (δ / 2 : ℝ) • I).im := by
      simpa only [Complex.add_im, Complex.ofReal_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
        using half_pos hδ_pos
    refine ⟨(r₀ : ℂ) + (δ / 2 : ℝ) • I, hz₀_im, hδ_ball ⟨?_, Or.inl hz₀_im⟩⟩
    rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.real_smul, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hξ_const : ∀ k : Fin N, ∀ t ≥ 0, D.ξ k t = D.ξ k 0 := fun k ↦
    eig_const_of_upperHalfPlane P (fun ξ t ht ↦ (ha_both t ht).1 ξ) (haU_holo 0 le_rfl) haU_ne
      (fun ξ hξ ↦ haU_gap ξ 0 le_rfl hξ) (fun t _ ↦ (hD.2 k t).1) (hξ_cont k)
      (fun t _ ↦ (hD.2 k t).2.1)
  have hc_all : ∀ t ≥ 0, ∀ k : Fin N, D.c k t = D.c k 0 * Complex.exp
      (-2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ) -
        4 * I * (D.ξ k 0 : ℂ) * discreteP P.ρ (D.ξ k 0) * (t : ℂ) +
        I * ∫ τ in (0 : ℝ)..t, (β k τ - star (β k τ)) * (B k τ : ℂ)) := fun t ht k ↦ by
    set ξk := D.ξ k 0; set pk := discreteP P.ρ ξk; set κ := Real.sqrt (P.ρ ^ 2 - ξk ^ 2)
    have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (sq_sub_pos P (hD.2 k 0).1)
    let φk : ℝ → ℝ → Fin 2 → ℂ := fun y r ↦ col0 (fMinus (ξk : ℂ) y r)
    let ψk : ℝ → ℝ → Fin 2 → ℂ := fun y r ↦ col1 (fPlus (ξk : ℂ) y r)
    have hc_pos : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt (D.c k)
        ((-2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξk : ℂ) * pk +
          I * (β k s - star (β k s)) * (B k s : ℂ)) * D.c k s) s := fun s hs ↦ by
      have hs_pos : 0 < s := hs.1; have hs0 : 0 ≤ s := le_of_lt hs_pos
      have hξks : D.ξ k s = ξk := hξ_const k s hs0
      obtain ⟨hck_ne, hcd, had, hads⟩ := hdisc_t k s hs0
      have hG_s := fun j y ↦ satisfiesAdjointSpectralVecAt_extSourceVec u D.ξ G y s
        (fun n ↦ (hCondB.2 n s hs0).2.2.1 y) j
      have hnonres_all : ∀ y : ℝ, ∀ j : Fin N ⊕ Fin N, j ≠ Sum.inl k → j ≠ Sum.inr k →
          sigma3Pairing (extSourceVec G j y s) (φk y s) +
              I * ((ξk : ℂ) - (extEigenvalue D.ξ j s : ℂ)) * φ1Minus k j y s = 0 ∧
            sigma3Pairing (extSourceVec G j y s) (ψk y s) +
              I * ((ξk : ℂ) - (extEigenvalue D.ξ j s : ℂ)) * φ2Plus k j y s = 0 :=
        fun y j hj1 hj2 ↦ by
          have h := (hφ12 k y s hs0).1 j hj1 hj2; rwa [hξks] at h
      have hξ_ne_j : ∀ j : Fin N ⊕ Fin N, j ≠ Sum.inl k → j ≠ Sum.inr k →
          (ξk : ℂ) - (extEigenvalue D.ξ j s : ℂ) ≠ 0 := fun j hj1 hj2 ↦ by
        cases j with
        | inl n =>
          rw [extEigenvalue_inl, hξ_const n s hs0]
          exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (hξ_inj.ne fun h ↦ hj1 (h ▸ rfl)))
        | inr n =>
          rw [extEigenvalue_inr, hξ_const n s hs0]
          exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (hξ_inj.ne fun h ↦ hj2 (h ▸ rfl)))
      have hsum_ψ : ∀ y : ℝ, (∑ j : Fin N ⊕ Fin N,
          (sigma3Pairing (extSourceVec G j y s) (ψk y s) +
            I * ((ξk : ℂ) - (extEigenvalue D.ξ j s : ℂ)) * φ2Plus k j y s) •
            extSourceVec F j y s) = 0 := fun y ↦ by
        obtain ⟨hF, hG, hwr, hψi, hφi, hhi⟩ := hbound k y s hs0
        have hprop_y : φk y s = D.c k s • ψk y s := by
          simpa only [hξks] using (hD.2 k s).2.2 y
        rw [hξks] at hF hG hwr hψi hφi hhi
        rw [Fintype.sum_sum_type,
          Finset.sum_eq_single k (fun n _ hnk ↦ by
            rw [(hnonres_all y (Sum.inl n) (fun h ↦ hnk (Sum.inl.inj h)) (by simp)).2, zero_smul])
            (fun h ↦ absurd (Finset.mem_univ k) h),
          Finset.sum_eq_single k (fun n _ hnk ↦ by
            rw [(hnonres_all y (Sum.inr n) (by simp) (fun h ↦ hnk (Sum.inr.inj h))).2, zero_smul])
            (fun h ↦ absurd (Finset.mem_univ k) h)]
        simp only [extEigenvalue_inl, extEigenvalue_inr, hξks, sub_self, mul_zero, zero_mul,
          add_zero, extSourceVec_inl, extSourceVec_inr]
        exact caseB_res_pair_cancel P (hD.2 k 0).1 s hck_ne hF hG hprop_y hwr
          (by simpa only [hξks] using hα_all k s hs0) hψi hφi hhi
      have hsum_φ : ∀ y : ℝ, (∑ j : Fin N ⊕ Fin N,
          (sigma3Pairing (extSourceVec G j y s) (φk y s) +
            I * ((ξk : ℂ) - (extEigenvalue D.ξ j s : ℂ)) * φ1Minus k j y s) •
            extSourceVec F j y s) = 0 := fun y ↦ by
        have hprop_y : φk y s = D.c k s • ψk y s := by
          simpa only [hξks] using (hD.2 k s).2.2 y
        rw [Fintype.sum_sum_type,
          Finset.sum_eq_single k (fun n _ hnk ↦ by
            rw [(hnonres_all y (Sum.inl n) (fun h ↦ hnk (Sum.inl.inj h)) (by simp)).1, zero_smul])
            (fun h ↦ absurd (Finset.mem_univ k) h),
          Finset.sum_eq_single k (fun n _ hnk ↦ by
            rw [(hnonres_all y (Sum.inr n) (by simp) (fun h ↦ hnk (Sum.inr.inj h))).1, zero_smul])
            (fun h ↦ absurd (Finset.mem_univ k) h)]
        simp only [extEigenvalue_inl, extEigenvalue_inr, hξks, sub_self, mul_zero, zero_mul,
          add_zero, extSourceVec_inl, extSourceVec_inr, hprop_y, s3_smul_r, mul_smul, ← smul_add]
        have h0 := hsum_ψ y
        rw [Fintype.sum_sum_type,
          Finset.sum_eq_single k (fun n _ hnk ↦ by
            rw [(hnonres_all y (Sum.inl n) (fun h ↦ hnk (Sum.inl.inj h)) (by simp)).2, zero_smul])
            (fun h ↦ absurd (Finset.mem_univ k) h),
          Finset.sum_eq_single k (fun n _ hnk ↦ by
            rw [(hnonres_all y (Sum.inr n) (by simp) (fun h ↦ hnk (Sum.inr.inj h))).2, zero_smul])
            (fun h ↦ absurd (Finset.mem_univ k) h)] at h0
        simp only [extEigenvalue_inl, extEigenvalue_inr, hξks, sub_self, mul_zero, zero_mul,
          add_zero, extSourceVec_inl, extSourceVec_inr] at h0
        rw [h0, smul_zero]
      have hH1_s := fun y ↦ lemma1_laxEvolutionVec_satisfiesSpectralVecAt_of_sum_zero N u (ξk : ℂ)
        D.ξ F G φk (φ1Minus k) y s (hu_reg y s hs0).1 (hu_reg y s hs0).2.1 (hu_reg y s hs0).2.2
        (hnls y s hs0) (fun n ↦ (hCondB.2 n s hs0).2.1 y) (hdisc_reg k y s hs0).2.1
        ((hasZSMixedDerivAt_iff _ _ _ _ _).mp (hdisc_mixed k y s hs_pos).1)
        (fun j ↦ by
          by_cases hj : j = Sum.inl k ∨ j = Sum.inr k
          · simpa only [hξks] using ((hφ12 k y s hs0).2.1 j hj).1
          · push Not at hj
            exact hasDerivAt_of_eq30_forall u (hξ_ne_j j hj.1 hj.2) (fun z ↦ extSourceVec G j z s)
              (fun z ↦ φk z s) (fun z ↦ φ1Minus k j z s) y s (hG_s j y) (hdisc_reg k y s hs0).2.1
              (fun z ↦ (hnonres_all z j hj.1 hj.2).1)) (hsum_φ y)
      have hH2_s := fun y ↦ lemma1_laxEvolutionVec_satisfiesSpectralVecAt_of_sum_zero N u (ξk : ℂ)
        D.ξ F G ψk (φ2Plus k) y s (hu_reg y s hs0).1 (hu_reg y s hs0).2.1 (hu_reg y s hs0).2.2
        (hnls y s hs0) (fun n ↦ (hCondB.2 n s hs0).2.1 y) (hdisc_reg k y s hs0).2.2
        ((hasZSMixedDerivAt_iff _ _ _ _ _).mp (hdisc_mixed k y s hs_pos).2)
        (fun j ↦ by
          by_cases hj : j = Sum.inl k ∨ j = Sum.inr k
          · simpa only [hξks] using ((hφ12 k y s hs0).2.1 j hj).2
          · push Not at hj
            exact hasDerivAt_of_eq30_forall u (hξ_ne_j j hj.1 hj.2) (fun z ↦ extSourceVec G j z s)
              (fun z ↦ ψk z s) (fun z ↦ φ2Plus k j z s) y s (hG_s j y) (hdisc_reg k y s hs0).2.2
              (fun z ↦ (hnonres_all z j hj.1 hj.2).2)) (hsum_ψ y)
      have hu_c : Continuous (fun y : ℝ ↦ u y s) :=
        continuous_iff_continuousAt.mpr fun y ↦ (hu_reg y s hs0).2.1.continuousAt
      have hexpL : ∀ x : ℝ, Complex.exp (I * pk * (x : ℂ)) * Complex.exp (-I * pk * (x : ℂ)) = 1 :=
        fun x ↦ by rw [← Complex.exp_add, show I * pk * (x : ℂ) + -I * pk * (x : ℂ) = 0 by ring,
          Complex.exp_zero]
      have hexpR : ∀ x : ℝ, Complex.exp (-I * pk * (x : ℂ)) * Complex.exp (I * pk * (x : ℂ)) = 1 :=
        fun x ↦ by rw [mul_comm, hexpL x]
      set vL := vecTwo 1 (I * ((ξk : ℂ) - pk) / (P.ρ : ℂ) *
        Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (s : ℂ)))
      set vR := vecTwo (-I * ((ξk : ℂ) - pk) / (P.ρ : ℂ) *
        Complex.exp (-I * (P.αPlus : ℂ) + 2 * I * (P.ρ : ℂ) ^ 2 * (s : ℂ))) 1
      have hEL : ∀ (x : ℝ) (i : Fin 2), Complex.exp (I * pk * (x : ℂ)) *
          col0 (P.jostModelMinus (ξk : ℂ) pk x s) i = vL i := fun x i ↦ by
        rw [BoundaryParams.jostModelMinus_def, jostModelMatrix_def, matrixTwo_mul]; fin_cases i
        · simp only [Fin.zero_eta, col0_zero, matrixTwo_zero_zero, mul_zero, add_zero, one_mul, vL,
            vecTwo_zero, hexpL x]
        · simp only [Fin.mk_one, col0_one, matrixTwo_one_zero, mul_zero, add_zero, vL, vecTwo_one]
          rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, hexpL x, mul_one]
      have hER : ∀ (x : ℝ) (i : Fin 2), Complex.exp (-I * pk * (x : ℂ)) *
          col1 (P.jostModelPlus (ξk : ℂ) pk x s) i = vR i := fun x i ↦ by
        rw [BoundaryParams.jostModelPlus_def, jostModelMatrix_def, matrixTwo_mul]; fin_cases i
        · simp only [Fin.zero_eta, col1_zero, matrixTwo_zero_one, mul_zero, zero_add, vR,
            vecTwo_zero]
          rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, hexpR x, mul_one]
        · simp only [Fin.mk_one, col1_one, matrixTwo_one_one, mul_zero, zero_add, one_mul, vR,
            vecTwo_one, hexpR x]
      have hscL : Tendsto (fun x : ℝ ↦ ‖Complex.exp (I * pk * (x : ℂ))‖) atBot atTop := by
        rw [show (fun x : ℝ ↦ ‖Complex.exp (I * pk * (x : ℂ))‖) = fun x : ℝ ↦ Real.exp (-κ * x) from
          funext fun x ↦ by rw [Complex.norm_exp]; simp [pk, discreteP_def, κ]]
        exact Real.tendsto_exp_atTop.comp
          (Tendsto.const_mul_atBot_of_neg (neg_lt_zero.mpr hκ_pos) tendsto_id)
      have hscR : Tendsto (fun x : ℝ ↦ ‖Complex.exp (-I * pk * (x : ℂ))‖) atTop atTop := by
        rw [show (fun x : ℝ ↦ ‖Complex.exp (-I * pk * (x : ℂ))‖) = fun x : ℝ ↦ Real.exp (κ * x) from
          funext fun x ↦ by rw [Complex.norm_exp]; simp [pk, discreteP_def, κ]]
        exact Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hκ_pos tendsto_id)
      have hψ_vR : ∀ i : Fin 2, Tendsto (fun x : ℝ ↦ Complex.exp (-I * pk * (x : ℂ)) * ψk x s i)
          atTop (𝓝 (vR i)) := fun i ↦ by
        rw [show (fun x : ℝ ↦ Complex.exp (-I * pk * (x : ℂ)) * ψk x s i) = fun x : ℝ ↦
          Complex.exp (-I * pk * (x : ℂ)) * (ψk x s i - col1 (P.jostModelPlus (ξk : ℂ) pk x s) i) +
            vR i from funext fun x ↦ by rw [mul_sub, hER x i, sub_add_cancel]]
        simpa only [zero_add, ψk, ξk, pk] using
          (hdisc_lim k s hs0 i).2.add (tendsto_const_nhds (x := vR i))
      have hcomb : ∀ {l : Filter ℝ} {sc h f e : ℝ → ℂ} {ω : ℂ},
          Tendsto (fun x ↦ sc x * (h x - ω * e x)) l (𝓝 0) →
          Tendsto (fun x ↦ sc x * (f x - e x)) l (𝓝 0) →
          Tendsto (fun x ↦ sc x * (h x - ω * f x)) l (𝓝 0) := fun {l sc h f e ω} h1 h2 ↦ by
        rw [show (fun x ↦ sc x * (h x - ω * f x)) =
          fun x ↦ sc x * (h x - ω * e x) - ω * (sc x * (f x - e x)) from funext fun _ ↦ by ring]
        simpa using h1.sub (h2.const_mul ω)
      have hH1_eq := eq_smul_of_satisfiesSpectralVecAt_of_tendsto u (ξk : ℂ)
        (-I * (P.ρ : ℂ) ^ 2 - 2 * I * (ξk : ℂ) * pk)
        (fun y ↦ laxEvolutionVec N u (ξk : ℂ) F φk (φ1Minus k) y s) (fun y ↦ φk y s)
        (fun x : ℝ ↦ Complex.exp (I * pk * (x : ℂ))) vL 0 s atBot
        (fun W hW ↦ by obtain ⟨a, ha⟩ := mem_atBot_sets.mp hW
                       exact ⟨Set.Iio a, fun x hx ↦ ha x hx.le, isOpen_Iio, convex_Iio a,
                         Iio_mem_atBot a⟩)
        hu_c (fun y ↦ (hdisc_reg k y s hs0).2.1) hH1_s hscL (by simp [vL])
        (fun i ↦ by
          rw [show (fun x : ℝ ↦ Complex.exp (I * pk * (x : ℂ)) * φk x s i) = fun x : ℝ ↦
            Complex.exp (I * pk * (x : ℂ)) *
              (φk x s i - col0 (P.jostModelMinus (ξk : ℂ) pk x s) i) +
              vL i from funext fun x ↦ by rw [mul_sub, hEL x i, sub_add_cancel]]
          simpa only [zero_add, φk, ξk, pk] using
            (hdisc_lim k s hs0 i).1.add (tendsto_const_nhds (x := vL i)))
        (fun i ↦ hcomb (hH_disc_lim k s hs_pos i).1 (hdisc_lim k s hs0 i).1)
      have hH2_eq := eq_smul_of_satisfiesSpectralVecAt_of_tendsto u (ξk : ℂ)
        (I * (P.ρ : ℂ) ^ 2 + 2 * I * (ξk : ℂ) * pk)
        (fun y ↦ laxEvolutionVec N u (ξk : ℂ) F ψk (φ2Plus k) y s) (fun y ↦ ψk y s)
        (fun x : ℝ ↦ Complex.exp (-I * pk * (x : ℂ))) vR 1 s atTop
        (fun W hW ↦ by obtain ⟨a, ha⟩ := mem_atTop_sets.mp hW
                       exact ⟨Set.Ioi a, fun x hx ↦ ha x hx.le, isOpen_Ioi, convex_Ioi a,
                         Ioi_mem_atTop a⟩)
        hu_c (fun y ↦ (hdisc_reg k y s hs0).2.2) hH2_s hscR (by simp [vR]) hψ_vR
        (fun i ↦ hcomb (hH_disc_lim k s hs_pos i).2 (hdisc_lim k s hs0 i).2)
      obtain ⟨x, hx_nz⟩ :=
        ((hψ_vR 1).eventually (isOpen_ne.mem_nhds (show vR 1 ≠ 0 by simp [vR]))).exists
      have hx : ψk x s ≠ 0 := fun h0 ↦ right_ne_zero_of_mul hx_nz (by rw [h0]; rfl)
      obtain ⟨hF, hG, hwr, hψi, hφi, hhi⟩ := hbound k x s hs0
      rw [hξks] at hF hG hwr hψi hφi hhi
      have hwi : wronskian (vecInvolution (h k x s)) (h k x s) = 0 := by
        rw [hhi, wr_smul_l, wr_self, mul_zero]
      have hprop_ev : ∀ᶠ r in 𝓝 s, φk x r = D.c k r • ψk x r := by
        filter_upwards [isOpen_Ioi.mem_nhds hs_pos] with r hr
        simpa only [hξ_const k r (le_of_lt hr)] using (hD.2 k r).2.2 x
      have hnonres' : ∀ j : Fin N ⊕ Fin N, j ≠ Sum.inl k → j ≠ Sum.inr k →
          sigma3Pairing (extSourceVec G j x s) (φk x s) +
              I * ((ξk : ℂ) - (extEigenvalue (fun n _ ↦ D.ξ n 0) j s : ℂ)) *
                φ1Minus k j x s = 0 ∧
            sigma3Pairing (extSourceVec G j x s) (ψk x s) +
              I * ((ξk : ℂ) - (extEigenvalue (fun n _ ↦ D.ξ n 0) j s : ℂ)) *
                φ2Plus k j x s = 0 := fun j hj1 hj2 ↦ by
        have heig : extEigenvalue (fun n _ ↦ D.ξ n 0) j s = extEigenvalue D.ξ j s := by
          cases j with | inl n => simp [hξ_const n s hs0] | inr n => simp [hξ_const n s hs0]
        rw [heig]; exact hnonres_all x j hj1 hj2
      have hleft := curlyHm_eq_left_caseB P ξk hprop_ev.self_of_nhds (hH1_eq x) (hH2_eq x)
      have hright := curlyHm_eq_caseB P N u k (fun n ↦ D.ξ n 0) F G φk ψk
        (φ1Minus k) (φ2Plus k) D.c (α k s) (β k s) (adot k s) B (h k x s) x s
        (hD.2 k 0).1 hξ_inj had hprop_ev hcd (hdisc_reg k x s hs0).1 hF hG hwr
        (by simpa only [hξks] using hα_all k s hs0) hψi hφi hads hwi hnonres'
        (hφ12 k x s hs0).2.2.1 (hφ12 k x s hs0).2.2.2
      have hd := hcd.hasDerivAt
      rwa [deriv_c_caseB P ξk hx hprop_ev.self_of_nhds (hleft.symm.trans hright)] at hd
    have hq : Continuous (fun τ ↦ -2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξk : ℂ) * pk +
        I * (β k τ - star (β k τ)) * (B k τ : ℂ)) :=
      continuous_const.add ((continuous_const.mul
        ((hβ_cont k).sub (Complex.conjCLE.continuous.comp (hβ_cont k)))).mul
        (Complex.continuous_ofReal.comp (hCondB.1 k)))
    rw [solve_ode_Ioo ht hq
      (fun s hs ↦ (hdisc_t k s hs.1).2.1.continuousAt.continuousWithinAt) hc_pos,
      integral_caseB_exp P ξk t (hβ_cont k) (hCondB.1 k)]
  exact fun t ht ↦ ⟨ha_both t ht, hb_all t ht, fun k ↦ hξ_const k t ht, hc_all t ht⟩

/-! ### Disproof of the literal misprinted Theorem 2 display (`main.tex:569`) -/

private theorem exp_neg_two_mul_I_ne_one : Complex.exp (-2 * I) ≠ 1 := by
  intro h; rw [Complex.exp_eq_one_iff] at h; obtain ⟨k, hk⟩ := h
  have him := congrArg Complex.im hk
  simp only [mul_im, neg_re, neg_im, re_ofNat, im_ofNat, I_re, I_im, mul_zero, mul_one,
    intCast_re, intCast_im, ofReal_re, ofReal_im, mul_re, sub_zero, add_zero, zero_mul] at him
  have hpi : 3 < Real.pi := Real.pi_gt_three; have h1 : (k : ℝ) * Real.pi = -1 := by linarith
  rcases lt_trichotomy k 0 with hlt | rfl | hgt
  · nlinarith [show (k : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hlt]
  · simp at h1
  · nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast Int.add_one_le_of_lt hgt]

/-- Direct $t = 0$ witness refuting the literal misprinted display (which omits the factor $t$ on
$-2i\rho^2 - 4i\xi_k p_k$). -/
theorem theorem2_literal_eq_false_at_zero :
    ∃ (P : BoundaryParams) (ξ0 : ℝ), ξ0 ∈ Set.Ioo (-P.ρ) P.ρ ∧
      ∃ (c0 : ℂ), c0 ≠ 0 ∧ c0 ≠ c0 * Complex.exp
        (-2 * I * (P.ρ : ℂ) ^ 2 - 4 * I * (ξ0 : ℂ) * discreteP P.ρ ξ0 +
          I * ∫ _ in (0 : ℝ)..0, ((0 : ℂ) - star (0 : ℂ)) * ((0 : ℝ) : ℂ)) := by
  have hpi : 0 < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  let P : BoundaryParams :=
    { ρ := 1, αMinus := 0, αPlus := Real.pi, hρ := zero_lt_one, hαMinus_nonneg := le_rfl,
      hαMinus_lt := by linarith, hαPlus_nonneg := le_of_lt hpi, hαPlus_lt := by linarith }
  refine ⟨P, 0, ⟨by norm_num [P], by norm_num [P]⟩, 1, one_ne_zero, ?_⟩
  simpa only [P, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_zero, mul_zero, zero_mul,
    sub_zero, intervalIntegral.integral_same, add_zero, one_mul] using exp_neg_two_mul_I_ne_one.symm

/-- Counterexample to the literal misprinted evolution display for $c_k(t)$: omitting the factor
$t$ on $-2i\rho^2 - 4i\xi_k p_k$ fails to agree with the exact evolution formula (and even fails at
$t = 0$). -/
theorem theorem2_literal_eq_counterexample :
    ¬ (∀ (P : BoundaryParams) (ξ0 : ℝ), ξ0 ∈ Set.Ioo (-P.ρ) P.ρ →
        ∀ (c0 : ℂ), c0 ≠ 0 → ∀ (β : ℝ → ℂ) (B : ℝ → ℝ) (t : ℝ), 0 ≤ t →
          c0 * Complex.exp (-2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ) -
              4 * I * (ξ0 : ℂ) * discreteP P.ρ ξ0 * (t : ℂ) +
              I * ∫ τ in (0 : ℝ)..t, (β τ - star (β τ)) * (B τ : ℂ)) =
          c0 * Complex.exp (-2 * I * (P.ρ : ℂ) ^ 2 -
              4 * I * (ξ0 : ℂ) * discreteP P.ρ ξ0 +
              I * ∫ τ in (0 : ℝ)..t, (β τ - star (β τ)) * (B τ : ℂ))) := by
  intro h
  obtain ⟨P, ξ0, hξ0, c0, hc0, hne⟩ := theorem2_literal_eq_false_at_zero
  have hspec := h P ξ0 hξ0 c0 hc0 (fun _ ↦ 0) (fun _ ↦ 0) 0 le_rfl
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, intervalIntegral.integral_same, add_zero,
    Complex.exp_zero, mul_one] at hspec
  exact hne (by simpa only [intervalIntegral.integral_same, mul_zero, add_zero] using hspec)

end
end

end Papers.arxiv_2301_04588
