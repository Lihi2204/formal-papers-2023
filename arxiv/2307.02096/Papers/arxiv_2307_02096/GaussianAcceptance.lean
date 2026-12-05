module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Nagar, Mario Fernández-Pendás,
   Jesús María Sanz-Serna, Elena Akhmatskaya, "Adaptive multi-stage integration schemes for
   Hamiltonian Monte Carlo", arXiv:2307.02096 (v1), https://arxiv.org/abs/2307.02096v1, DOI:
   https://doi.org/10.1016/j.jcp.2024.112800. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_02096/README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.TwoStageSplitting.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.TwoStageSplitting.Expectation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Harmonic Energy Error of 1-Stage Velocity Verlet and Gaussian Acceptance Formulas

Formalization of Appendices B and C and the high-dimensional Gaussian acceptance asymptotics of
Section 4.1 from Nagar, Fernández-Pendás, Sanz-Serna, and Akhmatskaya (`arXiv:2307.02096v1`):

1. **Palindromic $2 \times 2$ symplectic harmonic transfer matrices** (Appendix C):
   `palindromicSymplecticMatrix`, `palindromicRho`, the $L$-step expected energy error identity
   `integral_harmonicEnergyError_palindromic_pow`
   ($\mathbb{E}[\Delta_{M^L}] = \sin^2(L \arccos A)\,\rho(A, B, C)$), and the single-step ($L = 1$)
   specialization `integral_harmonicEnergyError_palindromic_one`
   ($\mathbb{E}[\Delta_M] = \frac{1}{2}(B + C)^2$).
2. **1-stage Velocity Verlet harmonic oscillator analysis** (Appendix C, Section 4.1):
   `vv1OscillatorMatrix`, its exact equivalence with `SeparableSplitting.leapfrogKDKWeights`
   (`vv1OscillatorStep_eq_leapfrogKDK`), the two-step identity
   `vv1OscillatorMatrix_sq_eq_twoStage_quarter` linking 1-stage Velocity Verlet to 2-stage
   Velocity Verlet, and the exact single-step expected energy error
   `integral_harmonicEnergyError_vv1_eq` ($\mathbb{E}^1_{\mathrm{VV}}[\Delta H] = h^6 / 32$).
3. **Arctan acceptance formula and $\alpha_{\mathrm{target}}$** (Appendix B):
   `hmcAcceptanceFactor_eq_one_sub_two_div_pi_mul_arctan`
   ($\mathbb{E}[\alpha] = 1 - \frac{2}{\pi} \arctan\sqrt{\mathbb{E}[\Delta H]/2}$),
   `alphaTargetExact` ($1 - \frac{2}{\pi}\arctan(1/8)$ at $h = 1$, $\mathbb{E}[\Delta H] = 1/32$),
   and the numerical enclosure `alphaTargetExact_mem_Ioo`
   ($0.920 < \alpha_{\mathrm{target}} < 0.921$).
4. **High-dimensional Gaussian acceptance identity and small-$\mu$ asymptotics** (Section 4.1):
   `integral_min_one_exp_neg_gaussianReal`
   ($\mathbb{E}_{X \sim \mathcal{N}(\mu, 2\mu)}[\min(1, e^{-X})] = \mathrm{erfc}(\sqrt{\mu}/2)$),
   `tendsto_one_sub_erfc_half_sqrt_div_sqrt` (small-$\mu$ slope $1 / \sqrt{\pi}$), and the
   discrepancy analysis `erratum_beskos_slope_ne` / `erratum_beskos_concrete_witness` for the
   factor-of-$2$ slope typo in Section 4.1 (`Manuscript.tex:496,500,512`).

## Axioms

Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology ENNReal NNReal

namespace Papers.arxiv_2307_02096

/-! ### Section 1: Palindromic $2 \times 2$ Symplectic Matrix Energy Error (Appendix C) -/

/-- Palindromic $2 \times 2$ harmonic-oscillator transfer matrix
$\begin{pmatrix} A & B \\ C & A \end{pmatrix}$ for a symmetric splitting scheme
(Appendix C). -/
def palindromicSymplecticMatrix (A B C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => A | 0, 1 => B | 1, 0 => C | 1, 1 => A

/-- Definitional unfolding of `palindromicSymplecticMatrix`. -/
lemma palindromicSymplecticMatrix_def (A B C : ℝ) :
    palindromicSymplecticMatrix A B C = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => A | 0, 1 => B | 1, 0 => C | 1, 1 => A := by rfl

/-- `(0, 0)` entry of `palindromicSymplecticMatrix A B C`. -/
@[simp, grind =]
lemma palindromicSymplecticMatrix_00 (A B C : ℝ) :
    palindromicSymplecticMatrix A B C 0 0 = A := by rfl

/-- `(0, 1)` entry of `palindromicSymplecticMatrix A B C`. -/
@[simp, grind =]
lemma palindromicSymplecticMatrix_01 (A B C : ℝ) :
    palindromicSymplecticMatrix A B C 0 1 = B := by rfl

/-- `(1, 0)` entry of `palindromicSymplecticMatrix A B C`. -/
@[simp, grind =]
lemma palindromicSymplecticMatrix_10 (A B C : ℝ) :
    palindromicSymplecticMatrix A B C 1 0 = C := by rfl

/-- `(1, 1)` entry of `palindromicSymplecticMatrix A B C`. -/
@[simp, grind =]
lemma palindromicSymplecticMatrix_11 (A B C : ℝ) :
    palindromicSymplecticMatrix A B C 1 1 = A := by rfl

/-- Determinant formula $\det \begin{pmatrix} A & B \\ C & A \end{pmatrix} = A^2 - B C$. -/
theorem det_palindromicSymplecticMatrix (A B C : ℝ) :
    (palindromicSymplecticMatrix A B C).det = A ^ 2 - B * C := by
  rw [Matrix.det_fin_two]
  simp only [palindromicSymplecticMatrix_00, palindromicSymplecticMatrix_01,
    palindromicSymplecticMatrix_10, palindromicSymplecticMatrix_11]
  ring

/-- Symplecticity ($\det M = 1$) of `palindromicSymplecticMatrix A B C` when $A^2 - B C = 1$. -/
theorem det_palindromicSymplecticMatrix_eq_one {A B C : ℝ} (hdet : A ^ 2 - B * C = 1) :
    (palindromicSymplecticMatrix A B C).det = 1 := by
  rw [det_palindromicSymplecticMatrix, hdet]

/-- Harmonic energy-error amplitude $\rho(A, B, C) = \frac{(B + C)^2}{2(1 - A^2)}$
for a palindromic $2 \times 2$ symplectic map (Appendix A and Appendix C). -/
noncomputable def palindromicRho (A B C : ℝ) : ℝ :=
  (B + C) ^ 2 / (2 * (1 - A ^ 2))

/-- Definitional unfolding of `palindromicRho`. -/
lemma palindromicRho_def (A B C : ℝ) :
    palindromicRho A B C = (B + C) ^ 2 / (2 * (1 - A ^ 2)) := by rfl

/-- Nonnegativity of `palindromicRho A B C` in the linear stability region $|A| < 1$. -/
theorem palindromicRho_nonneg {A B C : ℝ} (hA : |A| < 1) :
    0 ≤ palindromicRho A B C := by
  have hA1 := abs_lt.mp hA
  have hden : 0 < 2 * (1 - A ^ 2) := by nlinarith
  rw [palindromicRho_def]
  exact div_nonneg (sq_nonneg _) hden.le

/-- **Single-step ($L = 1$) expected harmonic energy error** for a palindromic $2 \times 2$
symplectic matrix $M = \begin{pmatrix} A & B \\ C & A \end{pmatrix}$ with $A^2 - B C = 1$
under any unit-covariance probability measure:
$\mathbb{E}[\Delta_M] = \frac{(B + C)^2}{2}$ (Appendix C). -/
theorem integral_harmonicEnergyError_palindromic_one {μ : Measure (ℝ × ℝ)}
    (hx2 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) μ)
    (hy2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) μ)
    (hxy : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ)
    (hx2_eq : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ = 1)
    (hy2_eq : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ = 1)
    (hxy_eq : ∫ z : ℝ × ℝ, z.1 * z.2 ∂μ = 0)
    {A B C : ℝ} (hdet : A ^ 2 - B * C = 1) :
    ∫ z : ℝ × ℝ,
      NumericalAnalysis.harmonicEnergyError (palindromicSymplecticMatrix A B C) z ∂μ =
      (B + C) ^ 2 / 2 := by
  rw [NumericalAnalysis.integral_harmonicEnergyError_eq_trace hx2 hy2 hxy hx2_eq hy2_eq hxy_eq]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.transpose_apply, palindromicSymplecticMatrix_00, palindromicSymplecticMatrix_01,
    palindromicSymplecticMatrix_10, palindromicSymplecticMatrix_11]
  linarith [show A * A + C * C + (B * B + A * A) - 2 = (B + C) ^ 2 by nlinarith]

/-- Explicit $L$-th power of `palindromicSymplecticMatrix A B C` when $A^2 - B C = 1$ and $|A| < 1$,
setting $\Theta = \arccos A$:
$M^L = \begin{pmatrix} \cos(L\Theta) & \frac{B}{\sin\Theta}\sin(L\Theta) \\
\frac{C}{\sin\Theta}\sin(L\Theta) & \cos(L\Theta) \end{pmatrix}$. -/
theorem palindromicSymplecticMatrix_pow_of_abs_lt_one {A B C : ℝ}
    (hdet : A ^ 2 - B * C = 1) (hA : |A| < 1) (L : ℕ) :
    let θ := Real.arccos A
    palindromicSymplecticMatrix A B C ^ L = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => Real.cos ((L : ℝ) * θ)
      | 0, 1 => (B / Real.sin θ) * Real.sin ((L : ℝ) * θ)
      | 1, 0 => (C / Real.sin θ) * Real.sin ((L : ℝ) * θ)
      | 1, 1 => Real.cos ((L : ℝ) * θ) := by
  intro θ
  have hA1 := abs_lt.mp hA
  have hcos : Real.cos θ = A := Real.cos_arccos hA1.1.le hA1.2.le
  have hsin_sq : Real.sin θ ^ 2 = -B * C := by
    have hsc := Real.sin_sq_add_cos_sq θ; nlinarith
  have hsin_ne : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hA1.2) (Real.arccos_lt_pi.mpr hA1.1)).ne'
  induction L with
  | zero => ext i j; revert i j; simp [Fin.forall_fin_two]
  | succ k ih =>
    rw [pow_succ, ih]
    have hB : B = (B / Real.sin θ) * Real.sin θ := (div_mul_cancel₀ _ hsin_ne).symm
    have hC : C = (C / Real.sin θ) * Real.sin θ := (div_mul_cancel₀ _ hsin_ne).symm
    have hBC : (B / Real.sin θ) * (C / Real.sin θ) = -1 := by
      rw [div_mul_div_comm, ← sq, hsin_sq]
      have hC_ne : C ≠ 0 := fun hC0 ↦
        hsin_ne (sq_eq_zero_iff.mp (by rw [hC0, mul_zero] at hsin_sq; exact hsin_sq))
      have hB_ne : B ≠ 0 := fun hB0 ↦
        hsin_ne (sq_eq_zero_iff.mp (by rw [hB0, neg_zero, zero_mul] at hsin_sq; exact hsin_sq))
      field_simp [hB_ne, hC_ne]
    ext i j; revert i j
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      palindromicSymplecticMatrix_00, palindromicSymplecticMatrix_01,
      palindromicSymplecticMatrix_10, palindromicSymplecticMatrix_11]
    rw [← hcos, Nat.cast_succ, add_mul, one_mul, Real.cos_add, Real.sin_add]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · calc Real.cos ((k : ℝ) * θ) * Real.cos θ +
            (B / Real.sin θ * Real.sin ((k : ℝ) * θ)) * C
          = Real.cos ((k : ℝ) * θ) * Real.cos θ +
              ((B / Real.sin θ) * (C / Real.sin θ)) * (Real.sin ((k : ℝ) * θ) * Real.sin θ) := by
            field_simp [hsin_ne]
        _ = Real.cos ((k : ℝ) * θ) * Real.cos θ - Real.sin ((k : ℝ) * θ) * Real.sin θ := by
            rw [hBC]; ring
    · field_simp [hsin_ne]; ring
    · field_simp [hsin_ne]
    · calc (C / Real.sin θ * Real.sin ((k : ℝ) * θ)) * B +
            Real.cos ((k : ℝ) * θ) * Real.cos θ
          = Real.cos ((k : ℝ) * θ) * Real.cos θ +
              ((B / Real.sin θ) * (C / Real.sin θ)) * (Real.sin ((k : ℝ) * θ) * Real.sin θ) := by
            field_simp [hsin_ne]; ring
        _ = Real.cos ((k : ℝ) * θ) * Real.cos θ - Real.sin ((k : ℝ) * θ) * Real.sin θ := by
            rw [hBC]; ring

/-- **$L$-step expected harmonic energy error** for a palindromic $2 \times 2$ symplectic matrix
$M = \begin{pmatrix} A & B \\ C & A \end{pmatrix}$ with $A^2 - B C = 1$ and $|A| < 1$:
$\mathbb{E}[\Delta_{M^L}] = \sin^2(L \arccos A)\,\frac{(B + C)^2}{2(1 - A^2)}$ (Appendix C). -/
theorem integral_harmonicEnergyError_palindromic_pow {μ : Measure (ℝ × ℝ)}
    (hx2 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) μ)
    (hy2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) μ)
    (hxy : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ)
    (hx2_eq : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ = 1)
    (hy2_eq : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ = 1)
    (hxy_eq : ∫ z : ℝ × ℝ, z.1 * z.2 ∂μ = 0)
    {A B C : ℝ} (hdet : A ^ 2 - B * C = 1) (hA : |A| < 1) (L : ℕ) :
    ∫ z : ℝ × ℝ,
      NumericalAnalysis.harmonicEnergyError (palindromicSymplecticMatrix A B C ^ L) z ∂μ =
      Real.sin ((L : ℝ) * Real.arccos A) ^ 2 * palindromicRho A B C := by
  have hA1 := abs_lt.mp hA
  set θ := Real.arccos A
  have hcos : Real.cos θ = A := Real.cos_arccos hA1.1.le hA1.2.le
  have hsin_sq : Real.sin θ ^ 2 = 1 - A ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ; nlinarith
  have hsin_ne : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hA1.2) (Real.arccos_lt_pi.mpr hA1.1)).ne'
  rw [NumericalAnalysis.integral_harmonicEnergyError_eq_trace hx2 hy2 hxy hx2_eq hy2_eq hxy_eq,
    palindromicSymplecticMatrix_pow_of_abs_lt_one hdet hA L]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  have hcos_L : Real.cos ((L : ℝ) * θ) ^ 2 = 1 - Real.sin ((L : ℝ) * θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq ((L : ℝ) * θ)]
  have htr : ((Real.cos ((L : ℝ) * θ) * Real.cos ((L : ℝ) * θ) +
      (C / Real.sin θ * Real.sin ((L : ℝ) * θ)) * (C / Real.sin θ * Real.sin ((L : ℝ) * θ))) +
      ((B / Real.sin θ * Real.sin ((L : ℝ) * θ)) * (B / Real.sin θ * Real.sin ((L : ℝ) * θ)) +
      Real.cos ((L : ℝ) * θ) * Real.cos ((L : ℝ) * θ)) - 2) / 2 =
      Real.sin ((L : ℝ) * θ) ^ 2 * (((B / Real.sin θ) ^ 2 + (C / Real.sin θ) ^ 2 - 2) / 2) := by
    calc _ = (2 * Real.cos ((L : ℝ) * θ) ^ 2 +
          Real.sin ((L : ℝ) * θ) ^ 2 * ((B / Real.sin θ) ^ 2 + (C / Real.sin θ) ^ 2) - 2) / 2 := by
          ring
      _ = (2 * (1 - Real.sin ((L : ℝ) * θ) ^ 2) +
          Real.sin ((L : ℝ) * θ) ^ 2 * ((B / Real.sin θ) ^ 2 + (C / Real.sin θ) ^ 2) - 2) / 2 := by
          rw [hcos_L]
      _ = Real.sin ((L : ℝ) * θ) ^ 2 * (((B / Real.sin θ) ^ 2 + (C / Real.sin θ) ^ 2 - 2) / 2) := by
          ring
  rw [htr, palindromicRho_def]
  congr 1
  have h1A_ne : 1 - A ^ 2 ≠ 0 := by linarith [sq_pos_of_ne_zero hsin_ne]
  rw [div_pow, div_pow, hsin_sq]
  field_simp [h1A_ne]
  linarith [show B ^ 2 + C ^ 2 - (1 - A ^ 2) * 2 = (B + C) ^ 2 by linarith]

/-! ### Section 2: 1-Stage Velocity Verlet Harmonic Oscillator Analysis (Appendix C) -/

/-- $2 \times 2$ harmonic-oscillator transfer matrix of the 1-stage Velocity Verlet integrator
$\Psi_h^{\mathrm{VV}} = \begin{pmatrix} 1 - h^2/2 & h \\ -h + h^3/4 & 1 - h^2/2 \end{pmatrix}$
(Section 2.2 and Appendix C). -/
noncomputable def vv1OscillatorMatrix (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  palindromicSymplecticMatrix (1 - h ^ 2 / 2) h (-h + h ^ 3 / 4)

/-- Definitional unfolding of `vv1OscillatorMatrix`. -/
lemma vv1OscillatorMatrix_def (h : ℝ) :
    vv1OscillatorMatrix h =
      palindromicSymplecticMatrix (1 - h ^ 2 / 2) h (-h + h ^ 3 / 4) := by rfl

/-- `(0, 0)` entry of `vv1OscillatorMatrix h`. -/
@[simp, grind =]
lemma vv1OscillatorMatrix_00 (h : ℝ) : vv1OscillatorMatrix h 0 0 = 1 - h ^ 2 / 2 := by rfl

/-- `(0, 1)` entry of `vv1OscillatorMatrix h`. -/
@[simp, grind =]
lemma vv1OscillatorMatrix_01 (h : ℝ) : vv1OscillatorMatrix h 0 1 = h := by rfl

/-- `(1, 0)` entry of `vv1OscillatorMatrix h`. -/
@[simp, grind =]
lemma vv1OscillatorMatrix_10 (h : ℝ) : vv1OscillatorMatrix h 1 0 = -h + h ^ 3 / 4 := by rfl

/-- `(1, 1)` entry of `vv1OscillatorMatrix h`. -/
@[simp, grind =]
lemma vv1OscillatorMatrix_11 (h : ℝ) : vv1OscillatorMatrix h 1 1 = 1 - h ^ 2 / 2 := by rfl

/-- Identity propagator at step size `h = 0`. -/
@[simp, grind =]
theorem vv1OscillatorMatrix_zero : vv1OscillatorMatrix 0 = 1 := by
  ext i j; revert i j; simp [Fin.forall_fin_two]

/-- Symplecticity ($\det \Psi_h^{\mathrm{VV}} = 1$) of 1-stage Velocity Verlet for all `h : ℝ`. -/
theorem det_vv1OscillatorMatrix (h : ℝ) : (vv1OscillatorMatrix h).det = 1 := by
  rw [vv1OscillatorMatrix_def, det_palindromicSymplecticMatrix]; ring

/-- Bridge between `vv1OscillatorMatrix` and `SeparableSplitting.leapfrogKDKWeights`
($\varphi^B_{h/2} \circ \varphi^A_h \circ \varphi^B_{h/2}$) on the standard harmonic oscillator. -/
theorem vv1OscillatorStep_eq_leapfrogKDK (h : ℝ) (z : ℝ × ℝ) :
    ((vv1OscillatorMatrix h *ᵥ ![z.1, z.2]) 0, (vv1OscillatorMatrix h *ᵥ ![z.1, z.2]) 1) =
      (SeparableSplitting.splittingStep (id : ℝ → ℝ) (fun q : ℝ ↦ -q)
        SeparableSplitting.leapfrogKDKWeights h z.swap).swap := by
  simp only [vv1OscillatorMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    palindromicSymplecticMatrix_00, palindromicSymplecticMatrix_01,
    palindromicSymplecticMatrix_10, palindromicSymplecticMatrix_11,
    SeparableSplitting.splittingStep_leapfrogKDK, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap]
  ext <;> dsimp <;> ring

/-- Two steps of 1-stage Velocity Verlet of length `h` equal one step of 2-stage Velocity Verlet
(`b = 1 / 4`) of length `2 * h` (Section 3.2). -/
theorem vv1OscillatorMatrix_sq_eq_twoStage_quarter (h : ℝ) :
    vv1OscillatorMatrix h ^ 2 = NumericalAnalysis.twoStageOscillatorMatrix (2 * h) (1 / 4) := by
  rw [sq]
  ext i j; revert i j
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, vv1OscillatorMatrix_00,
    vv1OscillatorMatrix_01, vv1OscillatorMatrix_10, vv1OscillatorMatrix_11,
    NumericalAnalysis.twoStageOscillatorMatrix_00, NumericalAnalysis.twoStageOscillatorMatrix_01,
    NumericalAnalysis.twoStageOscillatorMatrix_10, NumericalAnalysis.twoStageOscillatorMatrix_11,
    NumericalAnalysis.twoStageOscA_def, NumericalAnalysis.twoStageOscB_def,
    NumericalAnalysis.twoStageOscC_def]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- Expected single-step univariate harmonic energy error
$\mathbb{E}^1_{\mathrm{VV}}[\Delta H] = h^6 / 32$ for 1-stage Velocity Verlet
(Section 4.1 and Appendix C). -/
noncomputable def vv1EnergyErrorExpectation (h : ℝ) : ℝ := h ^ 6 / 32

/-- Definitional unfolding of `vv1EnergyErrorExpectation`. -/
lemma vv1EnergyErrorExpectation_def (h : ℝ) : vv1EnergyErrorExpectation h = h ^ 6 / 32 := by rfl

/-- Zero step size gives zero expected energy error. -/
@[simp, grind =]
lemma vv1EnergyErrorExpectation_zero : vv1EnergyErrorExpectation 0 = 0 := by
  simp [vv1EnergyErrorExpectation_def]

/-- Nonnegativity of `vv1EnergyErrorExpectation h`. -/
theorem vv1EnergyErrorExpectation_nonneg (h : ℝ) : 0 ≤ vv1EnergyErrorExpectation h := by
  rw [vv1EnergyErrorExpectation_def]; positivity

/-- Evaluation at the midpoint $h = 1$ of the stability interval $(0, 2)$:
$\mathbb{E}^1_{\mathrm{VV}}[\Delta H] = 1 / 32$ (Appendix B). -/
theorem vv1EnergyErrorExpectation_one : vv1EnergyErrorExpectation 1 = 1 / 32 := by
  simp [vv1EnergyErrorExpectation_def]

/-- **Single-step expected energy error of 1-stage Velocity Verlet** under any unit-covariance
probability measure: $\mathbb{E}^1_{\mathrm{VV}}[\Delta H] = h^6 / 32$
(Section 4.1 and Appendix C). -/
theorem integral_harmonicEnergyError_vv1_eq {μ : Measure (ℝ × ℝ)}
    (hx2 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) μ)
    (hy2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) μ)
    (hxy : Integrable (fun z : ℝ × ℝ ↦ z.1 * z.2) μ)
    (hx2_eq : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ = 1)
    (hy2_eq : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ = 1)
    (hxy_eq : ∫ z : ℝ × ℝ, z.1 * z.2 ∂μ = 0)
    (h : ℝ) :
    ∫ z : ℝ × ℝ, NumericalAnalysis.harmonicEnergyError (vv1OscillatorMatrix h) z ∂μ =
      vv1EnergyErrorExpectation h := by
  rw [vv1OscillatorMatrix_def,
    integral_harmonicEnergyError_palindromic_one hx2 hy2 hxy hx2_eq hy2_eq hxy_eq (by ring),
    vv1EnergyErrorExpectation_def]
  ring

/-- Specialization of `integral_harmonicEnergyError_vv1_eq` to the standard bivariate Gaussian
target $\mathcal{N}(0, I_2)$. -/
theorem integral_harmonicEnergyError_vv1_gaussian (h : ℝ) :
    ∫ z : ℝ × ℝ, NumericalAnalysis.harmonicEnergyError (vv1OscillatorMatrix h) z
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      vv1EnergyErrorExpectation h := by
  obtain ⟨hx2, hy2, hxy, hx2_eq, hy2_eq, hxy_eq⟩ :=
    NumericalAnalysis.integrable_prod_gaussianReal_moments
  exact integral_harmonicEnergyError_vv1_eq hx2 hy2 hxy hx2_eq hy2_eq hxy_eq h

/-! ### Section 3: Exact Arctan Acceptance Formula and $\alpha_{\mathrm{target}}$ (Appendix B) -/

/-- **Trigonometric equivalence for HMC Gaussian acceptance** (Appendix B):
for every $s \ge 0$,
$\frac{4}{\pi}\arctan(\sqrt{1 + s/2} - \sqrt{s/2}) = 1 - \frac{2}{\pi}\arctan\sqrt{s/2}$. -/
theorem hmcAcceptanceFactor_eq_one_sub_two_div_pi_mul_arctan {s : ℝ} (hs : 0 ≤ s) :
    NumericalAnalysis.hmcAcceptanceFactor s =
      1 - (2 / Real.pi) * Real.arctan (Real.sqrt (s / 2)) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp [NumericalAnalysis.hmcAcceptanceFactor_zero]
  · rw [NumericalAnalysis.hmcAcceptanceFactor_def]
    set a := Real.sqrt (1 + s / 2)
    set b := Real.sqrt (s / 2)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have ha_sq : a ^ 2 = 1 + s / 2 := Real.sq_sqrt (by linarith)
    have hb_sq : b ^ 2 = s / 2 := Real.sq_sqrt (by linarith)
    have ha_gt_b : b < a := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hv_pos : 0 < a - b := sub_pos.mpr ha_gt_b
    have hv_lt_one : a - b < 1 := by
      have ha_gt_one : 1 < a := by nlinarith [Real.sqrt_nonneg (1 + s / 2)]
      nlinarith
    set φ := Real.arctan (a - b)
    have hφ_pos : 0 < φ := Real.arctan_pos.mpr hv_pos
    have hφ_lt : φ < Real.pi / 4 := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono hv_lt_one
    have htan_two : Real.tan (2 * φ) = b⁻¹ := by
      rw [Real.tan_two_mul, Real.tan_arctan,
        show 1 - (a - b) ^ 2 = 2 * b * (a - b) by nlinarith]
      field_simp [hb_pos.ne', hv_pos.ne']
    have htwo_φ : 2 * φ = Real.pi / 2 - Real.arctan b := by
      have h1 : Real.arctan (Real.tan (2 * φ)) = 2 * φ :=
        Real.arctan_tan (by linarith) (by linarith)
      rw [← h1, htan_two, Real.arctan_inv_of_pos hb_pos]
    calc (4 / Real.pi) * φ = (2 / Real.pi) * (2 * φ) := by ring
      _ = (2 / Real.pi) * (Real.pi / 2 - Real.arctan b) := by rw [htwo_φ]
      _ = 1 - (2 / Real.pi) * Real.arctan b := by field_simp [Real.pi_ne_zero]

/-- **Exact arctan HMC acceptance formula for any $2 \times 2$ symplectic matrix** $M$
($\det M = 1$) on the standard bivariate Gaussian target (Appendix B):
$\mathbb{E}[\min(1, e^{-\Delta_M})] = 1 - \frac{2}{\pi}\arctan\sqrt{\mathbb{E}[\Delta_M]/2}$. -/
theorem integral_hmcAccept_symplectic_eq_arctan {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    ∫ z : ℝ × ℝ, min 1 (Real.exp (-NumericalAnalysis.harmonicEnergyError M z))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      1 - (2 / Real.pi) * Real.arctan (Real.sqrt ((((Mᵀ * M).trace - 2) / 2) / 2)) := by
  rw [NumericalAnalysis.integral_hmcAccept_symplectic_eq hdet]
  refine hmcAcceptanceFactor_eq_one_sub_two_div_pi_mul_arctan ?_
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.transpose_apply]
  have hsq : 0 ≤ (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2 := by positivity
  nlinarith

/-- **Exact Gaussian acceptance formula for 1-stage Velocity Verlet** at step size `h : ℝ`:
$\mathbb{E}[\min(1, e^{-\Delta_{\Psi_h^{\mathrm{VV}}}})] = 1 - \frac{2}{\pi}\arctan(|h|^3 / 8)$. -/
theorem integral_hmcAccept_vv1_eq_arctan (h : ℝ) :
    ∫ z : ℝ × ℝ, min 1 (Real.exp (-NumericalAnalysis.harmonicEnergyError (vv1OscillatorMatrix h) z))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      1 - (2 / Real.pi) * Real.arctan (|h| ^ 3 / 8) := by
  have htr : (((vv1OscillatorMatrix h)ᵀ * vv1OscillatorMatrix h).trace - 2) / 2 =
      vv1EnergyErrorExpectation h := by
    obtain ⟨hx2, hy2, hxy, hx2_eq, hy2_eq, hxy_eq⟩ :=
      NumericalAnalysis.integrable_prod_gaussianReal_moments
    rw [← NumericalAnalysis.integral_harmonicEnergyError_eq_trace hx2 hy2 hxy hx2_eq hy2_eq hxy_eq,
      integral_harmonicEnergyError_vv1_eq hx2 hy2 hxy hx2_eq hy2_eq hxy_eq h]
  rw [NumericalAnalysis.integral_hmcAccept_symplectic_eq (det_vv1OscillatorMatrix h),
    hmcAcceptanceFactor_eq_one_sub_two_div_pi_mul_arctan]
  · rw [htr, vv1EnergyErrorExpectation_def]
    have hsq : Real.sqrt (h ^ 6 / 64) = |h| ^ 3 / 8 := by
      rw [show h ^ 6 / 64 = (|h| ^ 3 / 8) ^ 2 by
        have h2 : |h| ^ 2 = h ^ 2 := sq_abs h
        calc h ^ 6 / 64 = (h ^ 2) ^ 3 / 64 := by ring
          _ = (|h| ^ 2) ^ 3 / 64 := by rw [h2]
          _ = (|h| ^ 3 / 8) ^ 2 := by ring]
      exact Real.sqrt_sq (by positivity)
    rw [show h ^ 6 / 32 / 2 = h ^ 6 / 64 by ring, hsq]
  · rw [htr]; exact vv1EnergyErrorExpectation_nonneg h

/-- Exact target acceptance probability $\alpha_{\mathrm{target}} = 1 - \frac{2}{\pi}\arctan(1/8)$
of 1-stage Velocity Verlet at the midpoint $h = 1$ of $(0, 2)$ (Appendix B). -/
noncomputable def alphaTargetExact : ℝ :=
  1 - (2 / Real.pi) * Real.arctan (1 / 8)

/-- Definitional unfolding of `alphaTargetExact`. -/
lemma alphaTargetExact_def : alphaTargetExact = 1 - (2 / Real.pi) * Real.arctan (1 / 8) := by rfl

/-- Recommended numerical target acceptance rate $\alpha_{\mathrm{target}} = 0.92$
(Section 4.1 and Appendix B). -/
noncomputable def alphaTargetRecommended : ℝ := 0.92

/-- Definitional unfolding of `alphaTargetRecommended`. -/
lemma alphaTargetRecommended_def : alphaTargetRecommended = 0.92 := by rfl

/-- At the stability midpoint $h = 1$, the 1-stage Velocity Verlet univariate Gaussian acceptance
probability equals `alphaTargetExact`. -/
theorem integral_hmcAccept_vv1_one_eq_alphaTargetExact :
    ∫ z : ℝ × ℝ, min 1 (Real.exp (-NumericalAnalysis.harmonicEnergyError (vv1OscillatorMatrix 1) z))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      alphaTargetExact := by
  rw [integral_hmcAccept_vv1_eq_arctan, alphaTargetExact_def]; norm_num

private lemma arctan_bounds_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x ∧ Real.arctan x ≤ x := by
  constructor
  · have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (1 + t ^ 2) - (1 - t ^ 2)) volume 0 x :=
      ((Continuous.div continuous_const (by fun_prop) fun t ↦ by positivity).sub
        (by fun_prop)).intervalIntegrable 0 x
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..x, (1 / (1 + t ^ 2) - (1 - t ^ 2)) := by
      refine intervalIntegral.integral_nonneg hx fun t _ ↦ ?_
      rw [sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ Real.arctan t - (t - t ^ 3 / 3))
      (fun t _ ↦ ((Real.hasDerivAt_arctan t).sub
        ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const (3 : ℝ)))).congr_deriv
        (by dsimp; ring)) hint
    rw [hftc] at hnonneg; simp at hnonneg; linarith
  · have hint : IntervalIntegrable (fun t : ℝ ↦ 1 - 1 / (1 + t ^ 2)) volume 0 x :=
      (continuous_const.sub (Continuous.div continuous_const (by fun_prop)
        fun t ↦ by positivity)).intervalIntegrable 0 x
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..x, (1 - 1 / (1 + t ^ 2)) := by
      refine intervalIntegral.integral_nonneg hx fun t _ ↦ ?_
      rw [sub_nonneg, div_le_one (by positivity)]; nlinarith [sq_nonneg t]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t - Real.arctan t)
      (fun t _ ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)) hint
    rw [hftc] at hnonneg; simp at hnonneg; linarith

/-- **Numerical enclosure of $\alpha_{\mathrm{target}}$** (Appendix B):
$0.920 < 1 - \frac{2}{\pi}\arctan(1/8) < 0.921$, justifying $\alpha_{\mathrm{target}} \approx 0.92$.
-/
theorem alphaTargetExact_mem_Ioo :
    0.920 < alphaTargetExact ∧ alphaTargetExact < 0.921 := by
  obtain ⟨hlo, hhi⟩ := arctan_bounds_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hpi_lo : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have harc_pos : 0 < Real.arctan (1 / 8) := Real.arctan_pos.mpr (by norm_num)
  rw [alphaTargetExact_def]
  constructor
  · have h1 : (2 / Real.pi) * Real.arctan (1 / 8) < 0.080 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hpi_pos]; nlinarith
    linarith
  · have h2 : 0.079 < (2 / Real.pi) * Real.arctan (1 / 8) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hpi_pos]; nlinarith
    linarith

/-- The rounded recommendation $\alpha_{\mathrm{target}} = 0.92$ approximates `alphaTargetExact`
to within $10^{-3}$. -/
theorem abs_alphaTargetExact_sub_recommended_lt :
    |alphaTargetExact - alphaTargetRecommended| < 0.001 := by
  obtain ⟨h1, h2⟩ := alphaTargetExact_mem_Ioo
  rw [alphaTargetRecommended_def, abs_lt]; constructor <;> linarith

/-!
### Section 4: High-Dimensional Gaussian Acceptance Identity & Slope Asymptotics (Section 4.1)
-/

private lemma integral_Ioi_gaussian_shifted {μ : ℝ} (hμ : 0 < μ) :
    ∫ x : ℝ in Ioi 0,
      (Real.sqrt (2 * Real.pi * (2 * μ)))⁻¹ * Real.exp (-(x + μ) ^ 2 / (2 * (2 * μ))) =
      (1 / 2) * TauCeti.Real.erfc (Real.sqrt μ / 2) := by
  have hsqrt_μ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsq_μ : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  let F : ℝ → ℝ := fun x ↦ -(1 / 2) * TauCeti.Real.erfc ((x + μ) / (2 * Real.sqrt μ))
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F
      ((Real.sqrt (2 * Real.pi * (2 * μ)))⁻¹ * Real.exp (-(x + μ) ^ 2 / (2 * (2 * μ)))) x := by
    intro x _
    have hlin :
        HasDerivAt (fun u : ℝ ↦ (u + μ) / (2 * Real.sqrt μ)) (1 / (2 * Real.sqrt μ)) x := by
      simpa using ((hasDerivAt_id x).add_const μ).div_const (2 * Real.sqrt μ)
    refine (((TauCeti.Real.hasDerivAt_erfc ((x + μ) / (2 * Real.sqrt μ))).comp x hlin).const_mul
      (-(1 / 2 : ℝ))).congr_deriv ?_
    have hsq_prod : Real.sqrt (2 * Real.pi * (2 * μ)) = 2 * Real.sqrt Real.pi * Real.sqrt μ := by
      rw [show 2 * Real.pi * (2 * μ) = 4 * Real.pi * μ by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hexp_eq : -((x + μ) / (2 * Real.sqrt μ)) ^ 2 = -(x + μ) ^ 2 / (2 * (2 * μ)) := by
      rw [div_pow, mul_pow, hsq_μ]; ring
    rw [hexp_eq, hsq_prod]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hsqrt_μ.ne']
  have hint : IntegrableOn (fun x : ℝ ↦
      (Real.sqrt (2 * Real.pi * (2 * μ)))⁻¹ * Real.exp (-(x + μ) ^ 2 / (2 * (2 * μ))))
      (Ioi 0) volume := by
    have hglob : Integrable (fun x : ℝ ↦
        (Real.sqrt (2 * Real.pi * (2 * μ)))⁻¹ *
          Real.exp (-(2 * (2 * μ))⁻¹ * (x + μ) ^ 2)) volume :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < (2 * (2 * μ))⁻¹)).comp_add_right
        μ).const_mul _
    refine (hglob.congr (ae_of_all _ fun x ↦ ?_)).integrableOn; ring_nf
  have htend : Filter.Tendsto F Filter.atTop (𝓝 0) := by
    rw [show (0 : ℝ) = -(1 / 2 : ℝ) * 0 by norm_num]
    exact Filter.Tendsto.const_mul _ (TauCeti.Real.tendsto_erfc_atTop.comp
      (Filter.Tendsto.atTop_div_const (by positivity)
        (Filter.tendsto_id.atTop_add tendsto_const_nhds)))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  have harg : (0 + μ) / (2 * Real.sqrt μ) = Real.sqrt μ / 2 := by
    calc (0 + μ) / (2 * Real.sqrt μ) = Real.sqrt μ ^ 2 / (2 * Real.sqrt μ) := by
          rw [zero_add, hsq_μ]
      _ = Real.sqrt μ / 2 := by field_simp [hsqrt_μ.ne']
  dsimp [F]; rw [harg]; ring

/-- **Exact high-dimensional Gaussian acceptance identity** (Section 4.1, Beskos et al. 2013 /
Calvo et al. 2021): for $\Delta H \sim \mathcal{N}(\mu, 2\mu)$ with $\mu > 0$,
$\mathbb{E}[\min(1, e^{-\Delta H})] = \mathrm{erfc}(\sqrt{\mu} / 2)$. -/
theorem integral_min_one_exp_neg_gaussianReal {μ : ℝ} (hμ : 0 < μ) :
    ∫ x : ℝ, min 1 (Real.exp (-x)) ∂(ProbabilityTheory.gaussianReal μ (Real.toNNReal (2 * μ))) =
      TauCeti.Real.erfc (Real.sqrt μ / 2) := by
  let v : ℝ≥0 := Real.toNNReal (2 * μ)
  have hv_coe : (v : ℝ) = 2 * μ := Real.coe_toNNReal (2 * μ) (by positivity)
  have hv : v ≠ 0 := fun hv0 ↦ by
    have : (v : ℝ) = 0 := by rw [hv0]; rfl
    linarith
  rw [integral_gaussianReal_eq_integral_smul hv]; simp_rw [smul_eq_mul]
  have hint_all :
      Integrable (fun x : ℝ ↦ gaussianPDFReal μ v x * min 1 (Real.exp (-x))) volume := by
    refine (integrable_gaussianPDFReal μ v).mono' ((measurable_gaussianPDFReal μ v).mul
      (measurable_const.min (Real.measurable_exp.comp measurable_neg))).aestronglyMeasurable ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg μ v x)
      (le_min zero_le_one (Real.exp_pos _).le))]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg μ v x) (min_le_left _ _)
  have h_split : ∫ x : ℝ, gaussianPDFReal μ v x * min 1 (Real.exp (-x)) =
      (∫ x : ℝ in Iic 0, gaussianPDFReal μ v x * min 1 (Real.exp (-x))) +
        ∫ x : ℝ in Ioi 0, gaussianPDFReal μ v x * min 1 (Real.exp (-x)) := by
    rw [← Set.compl_Iic]; exact (integral_add_compl measurableSet_Iic hint_all).symm
  have h_iic : ∫ x : ℝ in Iic 0, gaussianPDFReal μ v x * min 1 (Real.exp (-x)) =
      (1 / 2) * TauCeti.Real.erfc (Real.sqrt μ / 2) := by
    have hcongr : Set.EqOn
        (fun x : ℝ ↦ gaussianPDFReal μ v x * min 1 (Real.exp (-x)))
        (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * (2 * μ)))⁻¹ *
          Real.exp (-((-x) + μ) ^ 2 / (2 * (2 * μ)))) (Iic 0) := by
      intro x hx; dsimp only
      rw [min_eq_left (Real.one_le_exp (by linarith [show x ≤ 0 from hx])), mul_one]
      dsimp [gaussianPDFReal]; rw [hv_coe]; congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr,
      ← integral_indicator measurableSet_Iic, ← integral_neg_eq_self _ volume,
      ← integral_Ioi_gaussian_shifted hμ, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    have hae_ne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hae_ne] with y hy
    by_cases hy0 : 0 < y
    · rw [Set.indicator_of_mem (show -y ∈ Iic (0 : ℝ) from by simp [hy0.le]),
        Set.indicator_of_mem hy0]; simp [neg_neg]
    · have hy_neg : y < 0 := lt_of_le_of_ne (not_lt.mp hy0) hy
      rw [Set.indicator_of_notMem (show -y ∉ Iic (0 : ℝ) from by simp; linarith),
        Set.indicator_of_notMem hy0]
  have h_ioi : ∫ x : ℝ in Ioi 0, gaussianPDFReal μ v x * min 1 (Real.exp (-x)) =
      (1 / 2) * TauCeti.Real.erfc (Real.sqrt μ / 2) := by
    have hcongr : Set.EqOn
        (fun x : ℝ ↦ gaussianPDFReal μ v x * min 1 (Real.exp (-x)))
        (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * (2 * μ)))⁻¹ *
          Real.exp (-(x + μ) ^ 2 / (2 * (2 * μ)))) (Ioi 0) := by
      intro x hx; dsimp only
      rw [min_eq_right (Real.exp_le_one_iff.mpr (by linarith [show 0 < x from hx]))]
      dsimp [gaussianPDFReal]; rw [hv_coe, mul_assoc, ← Real.exp_add]; congr 2
      field_simp [hμ.ne']; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact integral_Ioi_gaussian_shifted hμ
  rw [h_split, h_iic, h_ioi]; ring

/-- **Exact small-$\mu$ asymptotic slope of $\mathrm{erfc}(\sqrt{\mu}/2)$** (Section 4.1):
$\lim_{\mu \to 0^+} \frac{1 - \mathrm{erfc}(\sqrt{\mu}/2)}{\sqrt{\mu}} = \frac{1}{\sqrt{\pi}}$. -/
theorem tendsto_one_sub_erfc_half_sqrt_div_sqrt :
    Filter.Tendsto
      (fun μ : ℝ ↦ (1 - TauCeti.Real.erfc (Real.sqrt μ / 2)) / Real.sqrt μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.sqrt Real.pi)) := by
  have hd : HasDerivAt (fun t : ℝ ↦ (1 - TauCeti.Real.erfc t) / 2) (1 / Real.sqrt Real.pi) 0 := by
    refine (((TauCeti.Real.hasDerivAt_erfc 0).const_sub (1 : ℝ)).div_const (2 : ℝ)).congr_deriv ?_
    simp only [neg_zero, sq, mul_zero, Real.exp_zero, mul_one]; ring
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hslope' : Filter.Tendsto (fun t : ℝ ↦ (1 - TauCeti.Real.erfc t) / (2 * t))
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / Real.sqrt Real.pi)) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [zero_add, TauCeti.Real.erfc_zero, sub_self, zero_div, sub_zero, smul_eq_mul]
    field_simp [ht]
  have harg : Filter.Tendsto (fun μ : ℝ ↦ Real.sqrt μ / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Filter.Tendsto (fun μ : ℝ ↦ Real.sqrt μ / 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 0 / 2)) :=
        ((Real.continuous_sqrt.div_const 2).tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using hcont
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact (div_pos (Real.sqrt_pos.mpr hμ) two_pos).ne'
  refine (hslope'.comp harg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
  dsimp [Function.comp_def]
  field_simp [(Real.sqrt_pos.mpr hμ).ne']

/-- Exact small-$\mu$ asymptotic slope of the high-dimensional Gaussian HMC rejection rate
$1 - \mathbb{E}_{X \sim \mathcal{N}(\mu, 2\mu)}[\min(1, e^{-X})]$ as $\mu \to 0^+$. -/
theorem tendsto_one_sub_integral_gaussianReal_div_sqrt :
    Filter.Tendsto
      (fun μ : ℝ ↦
        (1 - ∫ x : ℝ, min 1 (Real.exp (-x))
          ∂(ProbabilityTheory.gaussianReal μ (Real.toNNReal (2 * μ)))) / Real.sqrt μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.sqrt Real.pi)) := by
  refine tendsto_one_sub_erfc_half_sqrt_div_sqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
  rw [integral_min_one_exp_neg_gaussianReal hμ]

/-- **Slope discrepancy witness for Section 4.1 (`Manuscript.tex:496,500,512`)**:
the true small-$\mu$ acceptance-rate slope $1 / \sqrt{\pi}$ differs from the printed slope
$1 / (2\sqrt{\pi})$ (which is too small by a factor of $2$). -/
theorem erratum_beskos_slope_ne :
    1 / Real.sqrt Real.pi ≠ 1 / (2 * Real.sqrt Real.pi) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  intro heq
  have h1 := congrArg (fun x ↦ x * (2 * Real.sqrt Real.pi)) heq
  field_simp [hpi.ne'] at h1
  linarith

private lemma sqrt_pi_bounds : 1.772 < Real.sqrt Real.pi ∧ Real.sqrt Real.pi < 1.7725 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.772)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_d2])
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7725)]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_d4])

private lemma erfc_one_tenth_bounds :
    0.88 < TauCeti.Real.erfc (1 / 10) ∧ TauCeti.Real.erfc (1 / 10) < 0.89 := by
  have hint_lo : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2) - (1 - t ^ 2))
      volume 0 (1 / 10) :=
    ((Real.continuous_exp.comp (by fun_prop)).sub (by fun_prop)).intervalIntegrable 0 (1 / 10)
  have hnonneg_lo : 0 ≤ ∫ t in (0 : ℝ)..(1 / 10), (Real.exp (-t ^ 2) - (1 - t ^ 2)) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ ?_
    linarith [Real.add_one_le_exp (-t ^ 2)]
  have hpoly_lo : ∫ t in (0 : ℝ)..(1 / 10), (1 - t ^ 2) = 299 / 3000 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t - t ^ 3 / 3)
      (fun t _ ↦ ((hasDerivAt_id t).sub
        (((hasDerivAt_id t).pow 3).div_const (3 : ℝ))).congr_deriv (by dsimp; ring))
      ((by fun_prop : Continuous (fun t : ℝ ↦ 1 - t ^ 2)).intervalIntegrable 0 (1 / 10))
    rw [h]; norm_num
  have hint_exp : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume 0 (1 / 10) :=
    (Real.continuous_exp.comp (by fun_prop)).intervalIntegrable 0 (1 / 10)
  have h_int_lo : 299 / 3000 ≤ ∫ t in (0 : ℝ)..(1 / 10), Real.exp (-t ^ 2) := by
    rw [intervalIntegral.integral_sub hint_exp
      ((by fun_prop : Continuous (fun t : ℝ ↦ 1 - t ^ 2)).intervalIntegrable 0 (1 / 10)),
      hpoly_lo] at hnonneg_lo
    linarith
  have h_int_hi : (∫ t in (0 : ℝ)..(1 / 10), Real.exp (-t ^ 2)) ≤ 1 / 10 := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 10) hint_exp
      (continuous_const.intervalIntegrable 0 (1 / 10))
      fun t _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    simpa using hmono
  obtain ⟨hsqrt_lo, hsqrt_hi⟩ := sqrt_pi_bounds
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [TauCeti.Real.erfc_def, TauCeti.Real.erf_def]
  constructor
  · have herf_hi :
        (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(1 / 10), Real.exp (-t ^ 2) < 0.12 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hsqrt_pos]; nlinarith
    linarith
  · have herf_lo :
        0.11 < (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(1 / 10), Real.exp (-t ^ 2) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hsqrt_pos]; nlinarith
    linarith

/-- **Concrete quantitative witness at $\mu = 1 / 25$** showing that the exact high-dimensional
Gaussian acceptance probability $\mathrm{erfc}(\sqrt{\mu}/2) = \mathrm{erfc}(1/10) \in (0.88, 0.89)$
is closely approximated by the corrected first-order expansion $1 - \sqrt{\mu/\pi} \approx 0.887$,
whereas the formula $1 - \frac{1}{2}\sqrt{\mu/\pi} > 0.94$ in `Manuscript.tex:496` overestimates it
by more than $0.05$. -/
theorem erratum_beskos_concrete_witness :
    let μ : ℝ := 1 / 25
    let α_exact := ∫ x : ℝ, min 1 (Real.exp (-x))
      ∂(ProbabilityTheory.gaussianReal μ (Real.toNNReal (2 * μ)))
    let α_corrected := 1 - (1 / Real.sqrt Real.pi) * Real.sqrt μ
    let α_printed := 1 - (1 / (2 * Real.sqrt Real.pi)) * Real.sqrt μ
    0.88 < α_exact ∧ α_exact < 0.89 ∧
      0.94 < α_printed ∧
      |α_exact - α_corrected| < |α_exact - α_printed| := by
  intro μ α_exact α_corrected α_printed
  have hsqrt_μ : Real.sqrt μ = 1 / 5 := by
    dsimp [μ]; rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexact_eq : α_exact = TauCeti.Real.erfc (1 / 10) := by
    dsimp [α_exact]; rw [integral_min_one_exp_neg_gaussianReal (by dsimp [μ]; norm_num), hsqrt_μ]
    norm_num
  obtain ⟨herfc_lo, herfc_hi⟩ := erfc_one_tenth_bounds
  obtain ⟨hsqrt_lo, hsqrt_hi⟩ := sqrt_pi_bounds
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hcorr_bounds : 0.887 < α_corrected ∧ α_corrected < 0.888 := by
    dsimp [α_corrected]; rw [hsqrt_μ]
    refine ⟨?_, ?_⟩
    · have h1 : (1 / Real.sqrt Real.pi) * (1 / 5) < 0.113 := by
        rw [one_div_mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    · have h2 : 0.112 < (1 / Real.sqrt Real.pi) * (1 / 5) := by
        rw [one_div_mul_one_div, lt_div_iff₀ (by positivity)]; nlinarith
      linarith
  have hprint_gt : 0.94 < α_printed := by
    dsimp [α_printed]; rw [hsqrt_μ]
    have h1 : (1 / (2 * Real.sqrt Real.pi)) * (1 / 5) < 0.06 := by
      rw [one_div_mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  refine ⟨by rw [hexact_eq]; exact herfc_lo, by rw [hexact_eq]; exact herfc_hi, hprint_gt, ?_⟩
  rw [hexact_eq] at *
  have hd1 : |TauCeti.Real.erfc (1 / 10) - α_corrected| < 0.01 := by
    rw [abs_lt]; constructor <;> linarith [hcorr_bounds.1, hcorr_bounds.2]
  have hd2 : 0.05 < |TauCeti.Real.erfc (1 / 10) - α_printed| := by
    rw [abs_of_neg (by linarith)]; linarith
  linarith

end Papers.arxiv_2307_02096
