module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Fernandez de Cordoba, J. M. Isidro,
   Rudranil Roy, "Thermality of the zero-point length and gravitational selfduality",
   arXiv:2306.02695 (v1), https://arxiv.org/abs/2306.02695v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02695.Operators

/-!
# Complete Oscillator Thermal Density Operators

This module formalizes the thermal, alternating, complex-temperature, and parity-projected
density operators of the complete 1D quantum harmonic oscillator from Section 2.2.1 of
`arXiv:2306.02695v1`.

## Main declarations

- `rhoHoOp`: canonical thermal density operator $\varrho_{\mathrm{ho}}(\beta)$, eigenstate action,
  positivity, self-adjointness, trace-class membership, trace evaluation
  $\mathrm{Tr}(\varrho_{\mathrm{ho}}) = Z_{\mathrm{ho}}$, and density-operator normalization.
- `rhoHoAltOp`, `rhoHoOpℂ`: alternating operator $\varrho_{\mathrm{ho}}^{\mathrm{alt}}(\beta)$,
  self-adjointness, trace-class membership, parity difference
  $\varrho_{\mathrm{ho}}^{\mathrm{even}} - \varrho_{\mathrm{ho}}^{\mathrm{odd}}$, and
  complex-temperature continuation $\varrho_{\mathrm{ho}}(z)$.
- `rhoHoEvenOp`, `rhoHoOddOp`: even- and odd-parity density operators, eigenstate actions,
  positivity, self-adjointness, trace-class membership, trace evaluations, density-operator
  normalizations, and parity-splitting identities.

## Source correspondence

- `main.tex` (`arXiv:2306.02695v1`),
  Section 2.2.1:
  - `\label{matriz}`: `rhoHoOp`, `rhoHoOp_apply_eigenstate`, `isPositive_rhoHoOp`,
    `nonneg_rhoHoOp`, `inner_rhoHoOp_selfAdjoint`, `isSelfAdjoint_rhoHoOp`,
    `mem_traceClass_rhoHoOp`, `operatorTrace_rhoHoOp`, `isDensityOperator_rhoHoOp`.
  - `\label{matrik}`: `rhoHoAltOp`, `rhoHoAltOp_apply_eigenstate`, `inner_rhoHoAltOp_selfAdjoint`,
    `isSelfAdjoint_rhoHoAltOp`, `mem_traceClass_rhoHoAltOp`, `rhoHoAltOp_eq_sub`.
  - `\label{cuatrocientosveintidos}`: `rhoHoOpℂ`, `rhoHoAltOp_eq_I_mul_rhoHoOpℂ`.
  - `\label{450}`, `\label{cuatrocientosveintitres}`: `rhoHoEvenOp`, `rhoHoOddOp`,
    `rhoHoEvenOp_apply_eigenstate`, `rhoHoOddOp_apply_eigenstate`, `isPositive_rhoHoEvenOp`,
    `nonneg_rhoHoEvenOp`, `isSelfAdjoint_rhoHoEvenOp`, `mem_traceClass_rhoHoEvenOp`,
    `operatorTrace_rhoHoEvenOp`, `isDensityOperator_rhoHoEvenOp`, `isPositive_rhoHoOddOp`,
    `nonneg_rhoHoOddOp`, `isSelfAdjoint_rhoHoOddOp`, `mem_traceClass_rhoHoOddOp`,
    `operatorTrace_rhoHoOddOp`, `isDensityOperator_rhoHoOddOp`, `rhoHoEvenOp_eq`,
    `rhoHoOddOp_eq`, `rhoHoEvenOp_eq_rhoHoAltOp`, `rhoHoOddOp_eq_rhoHoAltOp`,
    `rhoHoEvenOp_add_rhoHoOddOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2306_02695

/-! ### 1. Thermal Density Operators -/

lemma boltzmann_ofReal (n : ℕ) (beta hbar omega : ℝ) :
    Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) =
      ((Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) : ℝ) : ℂ) := by
  rw [show -(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ)) =
    ((-((n : ℝ) + 1 / 2) * (beta * hbar * omega) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_exp]

private lemma norm_boltzmann_complex (z : ℂ) (hbar omega : ℝ) (n : ℕ) :
    ‖Complex.exp (-(((n : ℂ) + 1 / 2) * z * (hbar : ℂ) * (omega : ℂ)))‖ =
      Real.exp (-((n : ℝ) + 1 / 2) * (z.re * hbar * omega)) := by
  rw [Complex.norm_exp, show -(((n : ℂ) + 1 / 2) * z * (hbar : ℂ) * (omega : ℂ)) =
    (((-((n : ℝ) + 1 / 2) * (hbar * omega) : ℝ) : ℂ) * z) by push_cast; ring]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma summable_norm_boltzmann_complex {z : ℂ} {hbar omega : ℝ}
    (hpos : 0 < z.re * hbar * omega) :
    Summable fun n : ℕ ↦
      ‖Complex.exp (-(((n : ℂ) + 1 / 2) * z * (hbar : ℂ) * (omega : ℂ)))‖ := by
  simp_rw [norm_boltzmann_complex]
  exact summable_boltzmann_real hpos

lemma summable_norm_boltzmann_ofReal {beta hbar omega : ℝ}
    (hpos : 0 < beta * hbar * omega) :
    Summable fun n : ℕ ↦
      ‖Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ)))‖ :=
  summable_norm_boltzmann_complex (by simpa using hpos)

private lemma summable_norm_alt_boltzmann {beta hbar omega : ℝ}
    (hpos : 0 < beta * hbar * omega) :
    Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ n *
        Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ)))‖ := by
  simpa [norm_mul, norm_pow] using summable_norm_boltzmann_ofReal hpos

private lemma summable_norm_ite_boltzmann {beta hbar omega : ℝ} (hpos : 0 < beta * hbar * omega)
    (p : ℕ → Prop) [DecidablePred p] : Summable fun n : ℕ ↦ ‖if p n then
      Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) else 0‖ := by
  refine (summable_norm_boltzmann_ofReal hpos).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  split_ifs <;> simp

private lemma diagSumCLM_const_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) {μ : ℕ → ℂ} (hμ : Summable fun n ↦ ‖μ n‖)
    (c : ℂ) : c • diagSumCLM b μ = diagSumCLM b (fun n ↦ c * μ n) :=
  (((hasSum_diagSumCLM b hμ).const_smul c).congr_fun fun n ↦ (smul_smul c (μ n) _).symm).unique
    (hasSum_diagSumCLM b (by simpa only [norm_mul] using hμ.mul_left ‖c‖))

private lemma diagSumCLM_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) {μ ν : ℕ → ℂ}
    (hμ : Summable fun n ↦ ‖μ n‖) (hν : Summable fun n ↦ ‖ν n‖) :
    diagSumCLM b μ + diagSumCLM b ν = diagSumCLM b (fun n ↦ μ n + ν n) :=
  (((hasSum_diagSumCLM b hμ).add (hasSum_diagSumCLM b hν)).congr_fun fun _ ↦ add_smul _ _ _).unique
    (hasSum_diagSumCLM b
      ((hμ.add hν).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_add_le _ _))

private lemma diagSumCLM_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) {μ ν : ℕ → ℂ}
    (hμ : Summable fun n ↦ ‖μ n‖) (hν : Summable fun n ↦ ‖ν n‖) :
    diagSumCLM b μ - diagSumCLM b ν = diagSumCLM b (fun n ↦ μ n - ν n) :=
  (((hasSum_diagSumCLM b hμ).sub (hasSum_diagSumCLM b hν)).congr_fun fun _ ↦ sub_smul _ _ _).unique
    (hasSum_diagSumCLM b
      ((hμ.add hν).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le _ _))

private lemma diagSumCLM_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) {μ ν : ℕ → ℂ}
    (hμ : Summable fun n ↦ ‖μ n‖) (h : ∀ n, μ n = ν n) : diagSumCLM b μ = diagSumCLM b ν :=
  ((hasSum_diagSumCLM b hμ).congr_fun fun n ↦ by rw [h n]).unique
    (hasSum_diagSumCLM b (by simpa only [h] using hμ))

private lemma inner_diagSumCLM_selfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) {μ : ℕ → ℂ}
    (hμ : Summable fun n ↦ ‖μ n‖) (hreal : ∀ n, star (μ n) = μ n) (f g : H) :
    ⟪f, diagSumCLM b μ g⟫_ℂ = ⟪diagSumCLM b μ f, g⟫_ℂ := by
  let Lf : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ H g)
  let Lg : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ g).comp (ContinuousLinearMap.apply ℂ H f)
  have h1 : HasSum (fun n ↦ ⟪f, (μ n • InnerProductSpace.rankOne ℂ (b n) (b n)) g⟫_ℂ)
      ⟪f, diagSumCLM b μ g⟫_ℂ := (hasSum_diagSumCLM b hμ).mapL Lf
  have h2 : HasSum (fun n ↦ star ⟪g, (μ n • InnerProductSpace.rankOne ℂ (b n) (b n)) f⟫_ℂ)
      ⟪diagSumCLM b μ f, g⟫_ℂ := by
    have hs := ((hasSum_diagSumCLM b hμ).mapL Lg).mapL (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    change HasSum _ ((starRingEnd ℂ) ⟪g, diagSumCLM b μ f⟫_ℂ) at hs
    rwa [inner_conj_symm] at hs
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  rw [Complex.star_def, inner_conj_symm, smul_apply, smul_apply, inner_smul_right,
    inner_smul_left, ← Complex.star_def, hreal n]
  simp only [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

/-- Thermal density operator $\varrho_{\mathrm{ho}}(\beta) =
\sum_{n=0}^{\infty} |n\rangle e^{-(n+1/2)\beta\hbar\omega} \langle n|$ on
`Lp ℂ 2 (volume : Measure ℝ)`. -/
def rhoHoOp (lam0 : ℝ) (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  diagSumCLM (scaledHermiteHilbertBasis lam0 hlam) fun n : ℕ ↦
    Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ)))

/-- Definitional unfolding of `rhoHoOp`. -/
theorem rhoHoOp_def (lam0 : ℝ) (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    rhoHoOp lam0 hlam beta hbar omega =
      diagSumCLM (scaledHermiteHilbertBasis lam0 hlam) fun n : ℕ ↦
        Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) := by rfl

/-- Eigenvalue action of `rhoHoOp` on the scaled Hermite eigenstate `|n⟩`. -/
theorem rhoHoOp_apply_eigenstate {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (n : ℕ) :
    rhoHoOp lam0 hlam beta hbar omega (scaledHermiteEigenstate lam0 hlam n) =
      Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) •
        scaledHermiteEigenstate lam0 hlam n := by
  rw [rhoHoOp_def, scaledHermiteEigenstate_def]
  exact diagSumCLM_apply_basis _ (summable_norm_boltzmann_ofReal hpos) n

/-- Self-adjointness of `rhoHoOp` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem inner_rhoHoOp_selfAdjoint {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪f, rhoHoOp lam0 hlam beta hbar omega g⟫_ℂ = ⟪rhoHoOp lam0 hlam beta hbar omega f, g⟫_ℂ := by
  rw [rhoHoOp_def]
  refine inner_diagSumCLM_selfAdjoint _ (summable_norm_boltzmann_ofReal hpos) (fun n ↦ ?_) f g
  rw [boltzmann_ofReal, Complex.star_def, Complex.conj_ofReal]

private lemma rhoHoOp_ofReal (lam0 : ℝ) (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    rhoHoOp lam0 hlam beta hbar omega = diagSumCLM (scaledHermiteHilbertBasis lam0 hlam) fun n ↦
      ((Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) : ℝ) : ℂ) := by
  rw [rhoHoOp_def]; simp_rw [boltzmann_ofReal]

/-- Positivity of `rhoHoOp` for `0 < beta * hbar * omega`. -/
theorem isPositive_rhoHoOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : (rhoHoOp lam0 hlam beta hbar omega).IsPositive := by
  rw [rhoHoOp_ofReal]
  exact isPositive_diagSumCLM_ofReal (scaledHermiteHilbertBasis lam0 hlam)
    (fun _ ↦ (Real.exp_pos _).le) (summable_boltzmann_real hpos)

/-- Loewner nonnegativity `0 ≤ rhoHoOp` for `0 < beta * hbar * omega`. -/
theorem nonneg_rhoHoOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : 0 ≤ rhoHoOp lam0 hlam beta hbar omega :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rhoHoOp hlam hpos)

/-- Self-adjointness of `rhoHoOp` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem isSelfAdjoint_rhoHoOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : IsSelfAdjoint (rhoHoOp lam0 hlam beta hbar omega) :=
  (isPositive_rhoHoOp hlam hpos).isSelfAdjoint

/-- Trace-class membership of `rhoHoOp` for `0 < beta * hbar * omega`. -/
theorem mem_traceClass_rhoHoOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    rhoHoOp lam0 hlam beta hbar omega ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 (volume : Measure ℝ)) (Lp ℂ 2 (volume : Measure ℝ))).finiteSubmodule := by
  rw [rhoHoOp_ofReal]
  exact mem_traceClass_diagSumCLM_ofReal (scaledHermiteHilbertBasis lam0 hlam)
    (fun _ ↦ (Real.exp_pos _).le) (summable_boltzmann_real hpos)

/-- Canonical trace $\mathrm{Tr}(\varrho_{\mathrm{ho}}(\beta)) = Z_{\mathrm{ho}}(\beta)$. -/
theorem operatorTrace_rhoHoOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    (rhoHoOp lam0 hlam beta hbar omega).operatorTrace = ((zHo beta hbar omega : ℝ) : ℂ) := by
  rw [rhoHoOp_ofReal, zHo_def]
  exact operatorTrace_diagSumCLM_ofReal (scaledHermiteHilbertBasis lam0 hlam)
    (fun _ ↦ (Real.exp_pos _).le) (summable_boltzmann_real hpos)

/-- Normalized thermal operator $Z_{\mathrm{ho}}(\beta)^{-1} \varrho_{\mathrm{ho}}(\beta)$ is a
density operator. -/
theorem isDensityOperator_rhoHoOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    (((zHo beta hbar omega : ℝ) : ℂ)⁻¹ • rhoHoOp lam0 hlam beta hbar omega).IsDensityOperator := by
  rw [rhoHoOp_ofReal, zHo_def]
  exact isDensityOperator_smul_diagSumCLM_ofReal (scaledHermiteHilbertBasis lam0 hlam)
    (fun _ ↦ (Real.exp_pos _).le) (summable_boltzmann_real hpos)
    (by simpa only [zHo_def] using zHo_pos hpos)

/-- Alternating thermal density operator $\varrho_{\mathrm{ho}}^{\mathrm{alt}}(\beta) =
\sum_{n=0}^{\infty} (-1)^n |n\rangle e^{-(n+1/2)\beta\hbar\omega} \langle n|$. -/
def rhoHoAltOp (lam0 : ℝ) (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  diagSumCLM (scaledHermiteHilbertBasis lam0 hlam) fun n : ℕ ↦
    (-1 : ℂ) ^ n * Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ)))

/-- Definitional unfolding of `rhoHoAltOp`. -/
theorem rhoHoAltOp_def (lam0 : ℝ) (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    rhoHoAltOp lam0 hlam beta hbar omega =
      diagSumCLM (scaledHermiteHilbertBasis lam0 hlam) fun n : ℕ ↦
        (-1 : ℂ) ^ n *
          Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) := by
  rfl

/-- Eigenvalue action of `rhoHoAltOp` on the scaled Hermite eigenstate `|n⟩`. -/
theorem rhoHoAltOp_apply_eigenstate {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (n : ℕ) :
    rhoHoAltOp lam0 hlam beta hbar omega (scaledHermiteEigenstate lam0 hlam n) =
      ((-1 : ℂ) ^ n *
        Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ)))) •
        scaledHermiteEigenstate lam0 hlam n := by
  rw [rhoHoAltOp_def, scaledHermiteEigenstate_def]
  exact diagSumCLM_apply_basis _ (summable_norm_alt_boltzmann hpos) n

/-- Inner-product symmetry of `rhoHoAltOp` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem inner_rhoHoAltOp_selfAdjoint {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪f, rhoHoAltOp lam0 hlam beta hbar omega g⟫_ℂ =
      ⟪rhoHoAltOp lam0 hlam beta hbar omega f, g⟫_ℂ := by
  rw [rhoHoAltOp_def]
  refine inner_diagSumCLM_selfAdjoint _ (summable_norm_alt_boltzmann hpos) (fun n ↦ ?_) f g
  rw [boltzmann_ofReal, star_mul, star_pow, star_neg, star_one, Complex.star_def,
    Complex.conj_ofReal, mul_comm]

/-- Self-adjointness of `rhoHoAltOp` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem isSelfAdjoint_rhoHoAltOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : IsSelfAdjoint (rhoHoAltOp lam0 hlam beta hbar omega) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦
    (inner_rhoHoAltOp_selfAdjoint hlam hpos f g).symm

/-- Complex-temperature extension $\varrho_{\mathrm{ho}}(z)$ of the thermal density operator for
`z : ℂ`. -/
def rhoHoOpℂ (lam0 : ℝ) (hlam : 0 < lam0) (z : ℂ) (hbar omega : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  diagSumCLM (scaledHermiteHilbertBasis lam0 hlam) fun n : ℕ ↦
    Complex.exp (-(((n : ℂ) + 1 / 2) * z * (hbar : ℂ) * (omega : ℂ)))

/-- Definitional unfolding of `rhoHoOpℂ`. -/
theorem rhoHoOpℂ_def (lam0 : ℝ) (hlam : 0 < lam0) (z : ℂ) (hbar omega : ℝ) :
    rhoHoOpℂ lam0 hlam z hbar omega =
      diagSumCLM (scaledHermiteHilbertBasis lam0 hlam) fun n : ℕ ↦
        Complex.exp (-(((n : ℂ) + 1 / 2) * z * (hbar : ℂ) * (omega : ℂ))) := by rfl

/-- Restriction of `rhoHoOpℂ` to a real inverse temperature `beta` recovers `rhoHoOp`. -/
theorem rhoHoOpℂ_ofReal (lam0 : ℝ) (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    rhoHoOpℂ lam0 hlam (beta : ℂ) hbar omega = rhoHoOp lam0 hlam beta hbar omega := by
  rw [rhoHoOpℂ_def, rhoHoOp_def]

private lemma exp_shift_pi_mul_I (beta hbar omega : ℝ) (hho : hbar * omega ≠ 0) (n : ℕ) :
    Complex.I * Complex.exp (-(((n : ℂ) + 1 / 2) *
        ((beta : ℂ) + Complex.I * Real.pi / ((hbar : ℂ) * (omega : ℂ))) *
        (hbar : ℂ) * (omega : ℂ))) =
      (-1 : ℂ) ^ n *
        Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) := by
  have hhoC : (hbar : ℂ) * (omega : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_mul]; exact Complex.ofReal_ne_zero.mpr hho
  have hmul : ((beta : ℂ) + Complex.I * Real.pi / ((hbar : ℂ) * (omega : ℂ))) *
      ((hbar : ℂ) * (omega : ℂ)) =
      (beta : ℂ) * (hbar : ℂ) * (omega : ℂ) + Complex.I * Real.pi := by
    rw [add_mul, div_mul_cancel₀ _ hhoC, mul_assoc]
  have harg : -(((n : ℂ) + 1 / 2) *
      ((beta : ℂ) + Complex.I * Real.pi / ((hbar : ℂ) * (omega : ℂ))) *
      (hbar : ℂ) * (omega : ℂ)) =
      -(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ)) +
        (((n : ℕ) : ℂ) * (-(Real.pi * Complex.I)) + -((Real.pi / 2 : ℂ) * Complex.I)) := by
    rw [mul_assoc _ (hbar : ℂ) (omega : ℂ), mul_assoc ((n : ℂ) + 1 / 2) _ ((hbar : ℂ) * _),
      hmul]; ring
  have hpi : Complex.exp (((n : ℕ) : ℂ) * (-(Real.pi * Complex.I)) +
      -((Real.pi / 2 : ℂ) * Complex.I)) = (-1 : ℂ) ^ n * (-Complex.I) := by
    rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I]; simp
  rw [harg, Complex.exp_add, hpi, show ∀ a b c : ℂ, a * (b * (c * -a)) = -(a * a) * c * b by
    intros; ring, Complex.I_mul_I, neg_neg, one_mul]

private lemma re_shift_pi_mul_I {beta hbar omega : ℝ} :
    ((beta : ℂ) + Complex.I * Real.pi / ((hbar : ℂ) * (omega : ℂ))).re * hbar * omega =
      beta * hbar * omega := by
  have hdiv : Complex.I * Real.pi / ((hbar : ℂ) * (omega : ℂ)) =
      ((Real.pi / (hbar * omega) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_mul, Complex.ofReal_div]; ring
  rw [Complex.add_re, Complex.ofReal_re, hdiv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Analytic continuation identity
$\varrho_{\mathrm{ho}}^{\mathrm{alt}}(\beta) = \mathrm{i}\,\varrho_{\mathrm{ho}}(\beta +
\mathrm{i}\pi / (\hbar\omega))$ for `0 < beta * hbar * omega`. -/
theorem rhoHoAltOp_eq_I_mul_rhoHoOpℂ {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    rhoHoAltOp lam0 hlam beta hbar omega =
      Complex.I • rhoHoOpℂ lam0 hlam
        ((beta : ℂ) + Complex.I * Real.pi / ((hbar : ℂ) * (omega : ℂ))) hbar omega := by
  have hho : hbar * omega ≠ 0 := by
    intro h
    rw [mul_assoc, h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hsum_z : Summable fun n : ℕ ↦ ‖Complex.exp (-(((n : ℂ) + 1 / 2) *
      ((beta : ℂ) + Complex.I * Real.pi / ((hbar : ℂ) * (omega : ℂ))) *
      (hbar : ℂ) * (omega : ℂ)))‖ :=
    summable_norm_boltzmann_complex (by rw [re_shift_pi_mul_I]; exact hpos)
  rw [rhoHoAltOp_def, rhoHoOpℂ_def, diagSumCLM_const_smul _ hsum_z]
  exact diagSumCLM_congr _ (summable_norm_alt_boltzmann hpos) fun n ↦
    (exp_shift_pi_mul_I beta hbar omega hho n).symm

/-- Even-parity thermal density operator $\varrho_{\mathrm{ho}}^{\mathrm{even}}(\beta)$. -/
def rhoHoEvenOp (lam0 : ℝ) (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  diagSumCLM (scaledHermiteHilbertBasis lam0 hlam) fun n : ℕ ↦
    if Even n then Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ)))
    else 0

/-- Definitional unfolding of `rhoHoEvenOp`. -/
theorem rhoHoEvenOp_def (lam0 : ℝ) (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    rhoHoEvenOp lam0 hlam beta hbar omega = diagSumCLM (scaledHermiteHilbertBasis lam0 hlam)
      fun n : ℕ ↦ if Even n then
        Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) else 0 := by
  rfl

/-- Eigenvalue action of `rhoHoEvenOp` on the scaled Hermite eigenstate `|n⟩`. -/
theorem rhoHoEvenOp_apply_eigenstate {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (n : ℕ) :
    rhoHoEvenOp lam0 hlam beta hbar omega (scaledHermiteEigenstate lam0 hlam n) = (if Even n then
      Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) else 0) •
        scaledHermiteEigenstate lam0 hlam n := by
  rw [rhoHoEvenOp_def, scaledHermiteEigenstate_def]
  exact diagSumCLM_apply_basis _ (summable_norm_ite_boltzmann hpos Even) n

/-- Odd-parity thermal density operator $\varrho_{\mathrm{ho}}^{\mathrm{odd}}(\beta)$. -/
def rhoHoOddOp (lam0 : ℝ) (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  diagSumCLM (scaledHermiteHilbertBasis lam0 hlam) fun n : ℕ ↦
    if Odd n then Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ)))
    else 0

/-- Definitional unfolding of `rhoHoOddOp`. -/
theorem rhoHoOddOp_def (lam0 : ℝ) (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    rhoHoOddOp lam0 hlam beta hbar omega = diagSumCLM (scaledHermiteHilbertBasis lam0 hlam)
      fun n : ℕ ↦ if Odd n then
        Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) else 0 := by
  rfl

/-- Eigenvalue action of `rhoHoOddOp` on the scaled Hermite eigenstate `|n⟩`. -/
theorem rhoHoOddOp_apply_eigenstate {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (n : ℕ) :
    rhoHoOddOp lam0 hlam beta hbar omega (scaledHermiteEigenstate lam0 hlam n) = (if Odd n then
      Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) else 0) •
        scaledHermiteEigenstate lam0 hlam n := by
  rw [rhoHoOddOp_def, scaledHermiteEigenstate_def]
  exact diagSumCLM_apply_basis _ (summable_norm_ite_boltzmann hpos Odd) n

private lemma ite_boltzmann_ofReal (p : ℕ → Prop) [DecidablePred p] (beta hbar omega : ℝ)
    (n : ℕ) : (if p n then
      Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) else 0) =
      ((if p n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0 : ℝ) : ℂ) := by
  by_cases hp : p n <;> simp only [hp, ↓reduceIte, boltzmann_ofReal, Complex.ofReal_zero]

private lemma summable_ite_boltzmann_real {beta hbar omega : ℝ} (hpos : 0 < beta * hbar * omega)
    (p : ℕ → Prop) [DecidablePred p] : Summable fun n : ℕ ↦
      if p n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0 :=
  (summable_boltzmann_real hpos).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun _ ↦ by
    split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]

private lemma diagSum_ite_props {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (p : ℕ → Prop) [DecidablePred p] (hsum : 0 < ∑' n : ℕ,
      if p n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0) :
    let b := scaledHermiteHilbertBasis lam0 hlam
    let T := diagSumCLM b fun n ↦ if p n then
      Complex.exp (-(((n : ℂ) + 1 / 2) * (beta : ℂ) * (hbar : ℂ) * (omega : ℂ))) else 0
    let Z := ∑' n : ℕ, if p n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0
    T.IsPositive ∧ T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 (volume : Measure ℝ)) (Lp ℂ 2 (volume : Measure ℝ))).finiteSubmodule ∧
      T.operatorTrace = ((Z : ℝ) : ℂ) ∧ (((Z : ℝ) : ℂ)⁻¹ • T).IsDensityOperator := by
  intro b T Z
  have hT : T = diagSumCLM b fun n ↦
      ((if p n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0 : ℝ) : ℂ) := by
    dsimp [T]; simp_rw [ite_boltzmann_ofReal]
  have hnn : ∀ n : ℕ, 0 ≤
      if p n then Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) else 0 :=
    fun _ ↦ by split_ifs <;> positivity
  have hs := summable_ite_boltzmann_real hpos p
  dsimp only [Z]; rw [hT]
  exact ⟨isPositive_diagSumCLM_ofReal b hnn hs, mem_traceClass_diagSumCLM_ofReal b hnn hs,
    operatorTrace_diagSumCLM_ofReal b hnn hs,
    isDensityOperator_smul_diagSumCLM_ofReal b hnn hs hsum⟩

/-- Positivity of `rhoHoEvenOp` for `0 < beta * hbar * omega`. -/
theorem isPositive_rhoHoEvenOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : (rhoHoEvenOp lam0 hlam beta hbar omega).IsPositive := by
  rw [rhoHoEvenOp_def]
  exact (diagSum_ite_props hlam hpos Even (by simpa only [zHoEven_def] using zHoEven_pos hpos)).1

/-- Loewner nonnegativity `0 ≤ rhoHoEvenOp` for `0 < beta * hbar * omega`. -/
theorem nonneg_rhoHoEvenOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : 0 ≤ rhoHoEvenOp lam0 hlam beta hbar omega :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rhoHoEvenOp hlam hpos)

/-- Self-adjointness of `rhoHoEvenOp` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem isSelfAdjoint_rhoHoEvenOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : IsSelfAdjoint (rhoHoEvenOp lam0 hlam beta hbar omega) :=
  (isPositive_rhoHoEvenOp hlam hpos).isSelfAdjoint

/-- Trace-class membership of `rhoHoEvenOp` for `0 < beta * hbar * omega`. -/
theorem mem_traceClass_rhoHoEvenOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : rhoHoEvenOp lam0 hlam beta hbar omega ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 (volume : Measure ℝ)) (Lp ℂ 2 (volume : Measure ℝ))).finiteSubmodule := by
  rw [rhoHoEvenOp_def]
  exact (diagSum_ite_props hlam hpos Even (by simpa only [zHoEven_def] using zHoEven_pos hpos)).2.1

/-- Canonical trace $\mathrm{Tr}(\varrho_{\mathrm{ho}}^{\mathrm{even}}) =
Z_{\mathrm{ho}}^{\mathrm{even}}$. -/
theorem operatorTrace_rhoHoEvenOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : (rhoHoEvenOp lam0 hlam beta hbar omega).operatorTrace =
      ((zHoEven beta hbar omega : ℝ) : ℂ) := by
  rw [rhoHoEvenOp_def, zHoEven_def]
  exact (diagSum_ite_props hlam hpos Even
    (by simpa only [zHoEven_def] using zHoEven_pos hpos)).2.2.1

/-- Normalized even-parity operator is a density operator for `0 < beta * hbar * omega`. -/
theorem isDensityOperator_rhoHoEvenOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : (((zHoEven beta hbar omega : ℝ) : ℂ)⁻¹ •
      rhoHoEvenOp lam0 hlam beta hbar omega).IsDensityOperator := by
  rw [rhoHoEvenOp_def, zHoEven_def]
  exact (diagSum_ite_props hlam hpos Even
    (by simpa only [zHoEven_def] using zHoEven_pos hpos)).2.2.2

/-- Positivity of `rhoHoOddOp` for `0 < beta * hbar * omega`. -/
theorem isPositive_rhoHoOddOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : (rhoHoOddOp lam0 hlam beta hbar omega).IsPositive := by
  rw [rhoHoOddOp_def]
  exact (diagSum_ite_props hlam hpos Odd (by simpa only [zHoOdd_def] using zHoOdd_pos hpos)).1

/-- Loewner nonnegativity `0 ≤ rhoHoOddOp` for `0 < beta * hbar * omega`. -/
theorem nonneg_rhoHoOddOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : 0 ≤ rhoHoOddOp lam0 hlam beta hbar omega :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rhoHoOddOp hlam hpos)

/-- Self-adjointness of `rhoHoOddOp` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem isSelfAdjoint_rhoHoOddOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : IsSelfAdjoint (rhoHoOddOp lam0 hlam beta hbar omega) :=
  (isPositive_rhoHoOddOp hlam hpos).isSelfAdjoint

/-- Trace-class membership of `rhoHoOddOp` for `0 < beta * hbar * omega`. -/
theorem mem_traceClass_rhoHoOddOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : rhoHoOddOp lam0 hlam beta hbar omega ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 (volume : Measure ℝ)) (Lp ℂ 2 (volume : Measure ℝ))).finiteSubmodule := by
  rw [rhoHoOddOp_def]
  exact (diagSum_ite_props hlam hpos Odd (by simpa only [zHoOdd_def] using zHoOdd_pos hpos)).2.1

/-- Canonical trace $\mathrm{Tr}(\varrho_{\mathrm{ho}}^{\mathrm{odd}}) =
Z_{\mathrm{ho}}^{\mathrm{odd}}$. -/
theorem operatorTrace_rhoHoOddOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : (rhoHoOddOp lam0 hlam beta hbar omega).operatorTrace =
      ((zHoOdd beta hbar omega : ℝ) : ℂ) := by
  rw [rhoHoOddOp_def, zHoOdd_def]
  exact (diagSum_ite_props hlam hpos Odd (by simpa only [zHoOdd_def] using zHoOdd_pos hpos)).2.2.1

/-- Normalized odd-parity operator is a density operator for `0 < beta * hbar * omega`. -/
theorem isDensityOperator_rhoHoOddOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : (((zHoOdd beta hbar omega : ℝ) : ℂ)⁻¹ •
      rhoHoOddOp lam0 hlam beta hbar omega).IsDensityOperator := by
  rw [rhoHoOddOp_def, zHoOdd_def]
  exact (diagSum_ite_props hlam hpos Odd (by simpa only [zHoOdd_def] using zHoOdd_pos hpos)).2.2.2

/-- Parity splitting $\varrho_{\mathrm{ho}}^{\mathrm{even}} +
\varrho_{\mathrm{ho}}^{\mathrm{odd}} = \varrho_{\mathrm{ho}}$. -/
theorem rhoHoEvenOp_add_rhoHoOddOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : rhoHoEvenOp lam0 hlam beta hbar omega +
      rhoHoOddOp lam0 hlam beta hbar omega = rhoHoOp lam0 hlam beta hbar omega := by
  have h1 := summable_norm_ite_boltzmann hpos Even
  have h2 := summable_norm_ite_boltzmann hpos Odd
  rw [rhoHoEvenOp_def, rhoHoOddOp_def, rhoHoOp_def, diagSumCLM_add _ h1 h2]
  refine diagSumCLM_congr (scaledHermiteHilbertBasis lam0 hlam)
    ((h1.add h2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_add_le _ _) fun n ↦ ?_
  rcases Nat.even_or_odd n with hev | hodd
  · simp [hev, Nat.not_odd_iff_even.mpr hev]
  · simp [hodd, Nat.not_even_iff_odd.mpr hodd]

/-- Even-parity decomposition $\varrho_{\mathrm{ho}}^{\mathrm{even}} =
\frac{1}{2}(\varrho_{\mathrm{ho}} + \varrho_{\mathrm{ho}}^{\mathrm{alt}})$. -/
theorem rhoHoEvenOp_eq_rhoHoAltOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : rhoHoEvenOp lam0 hlam beta hbar omega =
      (1 / 2 : ℂ) • (rhoHoOp lam0 hlam beta hbar omega + rhoHoAltOp lam0 hlam beta hbar omega) := by
  have h1 := summable_norm_boltzmann_ofReal hpos
  have h2 := summable_norm_alt_boltzmann hpos
  rw [rhoHoEvenOp_def, rhoHoOp_def, rhoHoAltOp_def, diagSumCLM_add _ h1 h2,
    diagSumCLM_const_smul _
      ((h1.add h2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_add_le _ _)]
  refine diagSumCLM_congr _ (summable_norm_ite_boltzmann hpos Even) fun n ↦ ?_
  rcases Nat.even_or_odd n with hev | hodd
  · simp [hev, hev.neg_one_pow]; ring
  · simp [Nat.not_even_iff_odd.mpr hodd, hodd.neg_one_pow]

/-- Odd-parity decomposition $\varrho_{\mathrm{ho}}^{\mathrm{odd}} =
\frac{1}{2}(\varrho_{\mathrm{ho}} - \varrho_{\mathrm{ho}}^{\mathrm{alt}})$. -/
theorem rhoHoOddOp_eq_rhoHoAltOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : rhoHoOddOp lam0 hlam beta hbar omega =
      (1 / 2 : ℂ) • (rhoHoOp lam0 hlam beta hbar omega - rhoHoAltOp lam0 hlam beta hbar omega) := by
  rw [eq_sub_of_add_eq' (rhoHoEvenOp_add_rhoHoOddOp hlam hpos),
    rhoHoEvenOp_eq_rhoHoAltOp hlam hpos, smul_add, smul_sub]
  module

/-- Analytic continuation for `rhoHoEvenOp`. -/
theorem rhoHoEvenOp_eq {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : rhoHoEvenOp lam0 hlam beta hbar omega =
      (1 / 2 : ℂ) • rhoHoOp lam0 hlam beta hbar omega + (Complex.I / 2 : ℂ) • rhoHoOpℂ lam0 hlam
        ((beta : ℂ) + Complex.I * Real.pi / ((hbar : ℂ) * (omega : ℂ))) hbar omega := by
  rw [rhoHoEvenOp_eq_rhoHoAltOp hlam hpos, rhoHoAltOp_eq_I_mul_rhoHoOpℂ hlam hpos,
    smul_add, smul_smul, show (1 / 2 : ℂ) * Complex.I = Complex.I / 2 by ring]

/-- Analytic continuation for `rhoHoOddOp`. -/
theorem rhoHoOddOp_eq {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : rhoHoOddOp lam0 hlam beta hbar omega =
      (1 / 2 : ℂ) • rhoHoOp lam0 hlam beta hbar omega - (Complex.I / 2 : ℂ) • rhoHoOpℂ lam0 hlam
        ((beta : ℂ) + Complex.I * Real.pi / ((hbar : ℂ) * (omega : ℂ))) hbar omega := by
  rw [rhoHoOddOp_eq_rhoHoAltOp hlam hpos, rhoHoAltOp_eq_I_mul_rhoHoOpℂ hlam hpos,
    smul_sub, smul_smul, show (1 / 2 : ℂ) * Complex.I = Complex.I / 2 by ring]

/-- Parity difference $\varrho_{\mathrm{ho}}^{\mathrm{alt}} =
\varrho_{\mathrm{ho}}^{\mathrm{even}} - \varrho_{\mathrm{ho}}^{\mathrm{odd}}$. -/
theorem rhoHoAltOp_eq_sub {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : rhoHoAltOp lam0 hlam beta hbar omega =
      rhoHoEvenOp lam0 hlam beta hbar omega - rhoHoOddOp lam0 hlam beta hbar omega := by
  rw [rhoHoEvenOp_eq_rhoHoAltOp hlam hpos, rhoHoOddOp_eq_rhoHoAltOp hlam hpos, smul_add, smul_sub]
  module

/-- Trace-class membership of `rhoHoAltOp` for `0 < beta * hbar * omega`. -/
theorem mem_traceClass_rhoHoAltOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : rhoHoAltOp lam0 hlam beta hbar omega ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 (volume : Measure ℝ)) (Lp ℂ 2 (volume : Measure ℝ))).finiteSubmodule := by
  rw [rhoHoAltOp_eq_sub hlam hpos]
  exact Submodule.sub_mem _ (mem_traceClass_rhoHoEvenOp hlam hpos)
    (mem_traceClass_rhoHoOddOp hlam hpos)

end Papers.arxiv_2306_02695

end
