module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "First integrals of
   nonlinear differential equations from nonlocal constants", arXiv:2305.00701 (v1),
   https://arxiv.org/abs/2305.00701v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00701.NonautonomousReduction

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Dependent Exponential Case (`∂_t φ ≠ 0`) and Non-Autonomous Jacobi Application

This module formalizes Subsection 3.2 (the `∂_t φ ≠ 0` case) and the first non-autonomous
Jacobi application of Mattia Scomparin's *"First integrals of nonlinear differential equations
from nonlocal constants"* (`arXiv:2305.00701v1`), all proved under standard Lean axioms:

1. **Algebraic reduction for `∂_t φ ≠ 0`**: introduces the logarithmic factor
   `thetaFactor φ p = (2 ∂_t ∂_t φ + (∂_t φ)²) / ∂_t φ = ∂_t (2 log |∂_t φ| + φ)`, derives the
   quadratic PDE for `k = a e^φ Bbar`, applies Schwarz mixed-partial symmetry and `∂_t k = 0` to
   eliminate `∂_x (k²)`, and solves explicitly for `Bbar` and `b` when `a = exp(-φ / 2)`.
2. **Time-dependent nonlocal constant theorem, counterexample, sharp repair, and local reduction**:
   defines `timeDepNonlocalIntegral` (requiring `ρ₁ ≠ 0` on `Ω` so `ρ₂ / ρ₁` is never evaluated
   at `0`) together with the division-free `ρ₂ = 0` specialization
   `timeDepNonlocalIntegralRho2Zero`, gives an explicit counterexample refuting the verbatim
   compatibility condition, establishes the exact pointwise derivative identities, proves the
   repaired conservation theorems, and derives the local first-integral reductions when the
   integrand equals `ψ'(t)`.
3. **Non-autonomous Jacobi application**: studies the equation
   `x'' + (1 / 2) x'² + x' + ϱ exp(-(t + x) / 2) = 0`, derives the first integral `I` for all
   real `ϱ` directly from `timeDepLocalIntegralRho2Zero_eq_const`, constructs the companion
   integral `J`, verifies the explicit two-parameter logarithmic solution family, and provides
   intended-domain non-vacuity witnesses.

## Main declarations

* `thetaFactor`, `thetaFactor_def`, `thetaFactor_eq_partialFst_log_abs`,
  `thetaFactor_eq_partialFst_log`: the `∂_t (2 log |∂_t φ| + φ)` factor and its logarithmic
  derivative identities.
* `nonautonomous_k_sq_pde_of_compatibility`, `nonautonomous_k_swe_of_compatibility`,
  `nonautonomous_Bbar_eq_of_compatibility`, `nonautonomous_b_eq_ratio_of_compatibility`,
  `partialFst_log_eq_div`: algebraic reduction of the compatibility system for `∂_t φ ≠ 0`.
* `timeDepNonlocalIntegral`, `timeDepNonlocalIntegral_def`,
  `timeDepNonlocalIntegralRho2Zero`, `timeDepNonlocalIntegralRho2Zero_def`,
  `timeDepNonlocalIntegralRho2Zero_eq_of_ne_zero`: nonlocal constant functionals for the
  `∂_t φ ≠ 0` case and its `ρ₂ = 0` specialization.
* `timeDepNonlocalIntegral_verbatim_counterexample`: explicit counterexample refuting the
  verbatim statement under `ρ₁' = (∂_t ∂_t φ / ∂_t φ)(e^{φ/2} + ρ₂ / ρ₁)`.
* `hasDerivAt_timeDepNonlocalIntegral`, `timeDepNonlocalIntegral_eq_const`,
  `hasDerivAt_timeDepNonlocalIntegralRho2Zero`, `timeDepNonlocalIntegralRho2Zero_eq_const`,
  `partialFst_div_thetaFactor_eq_zero_iff`: exact derivative identities and repaired conservation
  theorems.
* `timeDepNonlocalIntegral_eq_local_of_deriv_eq`, `timeDepLocalIntegral_eq_const`,
  `timeDepNonlocalIntegralRho2Zero_eq_local_of_deriv_eq`,
  `timeDepLocalIntegralRho2Zero_eq_const`: reductions to local first integrals when the
  integrand is a pure time derivative `ψ'(t)`.
* `exFdResidual`, `IsExFdSolOn`, `isExFdSolOn_iff_isJacobiSolOn`, `exFdFirstIntegralI`,
  `hasDerivAt_exFdFirstIntegralI`, `exFdFirstIntegralI_eq_const`, `exFdFirstIntegralJ`,
  `hasDerivAt_exFdFirstIntegralJ`, `exFdFirstIntegralJ_eq_const`, `exFdExplicitSol`,
  `isExFdSolOn_exFdExplicitSol`: full analysis and explicit solution of the non-autonomous
  Jacobi application.
* `exFdExplicitSol_witness`, `timeDepNonlocalIntegral_nonvacuity_witness`: concrete non-vacuity
  witnesses on genuine smooth non-autonomous ODEs.

## Source correspondence

* `scomparin_nonlocal_jacobi.tex` (`arXiv:2305.00701v1`,
  Subsection 3.2 `\label{eq:lowe}`, Subsubsection `\label{eq:koprwrt}`, and Subsection 3.2.1):
  * `\eqref{eq:lki}`–`\eqref{eq:lnddb}` (lines 464–488): `thetaFactor`,
    `thetaFactor_eq_partialFst_log_abs`, `thetaFactor_eq_partialFst_log`,
    `nonautonomous_k_sq_pde_of_compatibility`, `nonautonomous_k_swe_of_compatibility`,
    `nonautonomous_Bbar_eq_of_compatibility`, `nonautonomous_b_eq_ratio_of_compatibility`.
  * Theorem `\ref{teo:xxkjkffx}`, `\eqref{eq:rr}`, `\eqref{eq:lkj}` (lines 491–506):
    `timeDepNonlocalIntegral`, `timeDepNonlocalIntegral_verbatim_counterexample`,
    `hasDerivAt_timeDepNonlocalIntegral`, `timeDepNonlocalIntegral_eq_const`,
    `partialFst_div_thetaFactor_eq_zero_iff`.
  * Remark `\ref{rem:df}` (lines 509–511): `timeDepNonlocalIntegral_eq_local_of_deriv_eq`,
    `timeDepLocalIntegral_eq_const`.
  * Subsection 3.2.1 `\eqref{eq:klo}`–`\eqref{eq:loertyu}` (lines 542–580):
    `timeDepNonlocalIntegralRho2Zero`, `hasDerivAt_timeDepNonlocalIntegralRho2Zero`,
    `timeDepNonlocalIntegralRho2Zero_eq_const`,
    `timeDepNonlocalIntegralRho2Zero_eq_local_of_deriv_eq`,
    `timeDepLocalIntegralRho2Zero_eq_const`.
  * Example `\ref{ex:fd}`, `\eqref{eq:jaerctot}`, `\eqref{eq:lpo}`, `\eqref{eq:kloi}`, and
    explicit solution (lines 518–540): `exFdResidual`, `IsExFdSolOn`, `exFdFirstIntegralI`,
    `exFdFirstIntegralI_eq_const`, `exFdFirstIntegralJ`, `exFdFirstIntegralJ_eq_const`,
    `exFdExplicitSol`, `isExFdSolOn_exFdExplicitSol`.

## Formalization notes

* In Theorem `\ref{teo:xxkjkffx}` (`\eqref{eq:rr}`–`\eqref{eq:lkj}`, lines 491–506 of
  `arXiv:2305.00701v1`), the proof writes `k_± = ± ρ₁` instead of `± 2 ρ₁ / Θ`, omits
  `∂_t (2 ρ₁ / Θ) = 0` (equivalently `∂_t Θ = 0` for `ρ₁ ≠ 0`), and states `∂_x k_± = 0` rather
  than `∂_x (2 ρ₁ / Θ) + (∂_t ∂_t φ / ∂_t φ) e^{φ/2} + (Θ / 2)(ρ₂ / ρ₁) = 0`.
  `timeDepNonlocalIntegral_verbatim_counterexample` exhibits a smooth solution where `Θ = -1 / 2`
  and all verbatim hypotheses hold while `timeDepNonlocalIntegral` is non-constant;
  `hasDerivAt_timeDepNonlocalIntegral` and `timeDepNonlocalIntegral_eq_const` restore both
  conditions.
-/

@[expose] public section

namespace Papers.arxiv_2305_00701

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Algebraic Reduction for `∂_t φ ≠ 0` -/

section AlgebraicReduction

/-- Logarithmic-derivative factor `Θ(t, x) = (2 ∂_t ∂_t φ + (∂_t φ)²) / ∂_t φ` appearing in the
time-dependent exponential reduction. Takes the totalized value `0` when `∂_t φ = 0`. -/
noncomputable def thetaFactor (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 * partialFst (partialFst φ) p + partialFst φ p ^ 2) / partialFst φ p

/-- Definitional unfolding of `thetaFactor`. -/
theorem thetaFactor_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    thetaFactor φ p =
      (2 * partialFst (partialFst φ) p + partialFst φ p ^ 2) / partialFst φ p := rfl

/-- First partial derivative of `log ∘ F` equals `∂_t F / F` wherever `F` is `C¹` and nonzero. -/
theorem partialFst_log_eq_div {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (hF0 : F p ≠ 0) :
    partialFst (fun q ↦ Real.log (F q)) p = partialFst F p / F p := by
  have hFd : HasDerivAt (fun t ↦ F (t, p.2)) (partialFst F p) p.1 :=
    (hF.differentiableAt_fst hΩ le_rfl hp).hasDerivAt
  rw [partialFst_def, (hFd.log hF0).deriv]

/-- For a `C²` function `φ` on an open set `Ω` with `∂_t φ(p) ≠ 0`,
`∂_t (2 log (∂_t φ) + φ)(p) = thetaFactor φ p`. -/
theorem thetaFactor_eq_partialFst_log {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (hφt : partialFst φ p ≠ 0) :
    partialFst (fun q ↦ 2 * Real.log (partialFst φ q) + φ q) p = thetaFactor φ p := by
  have hφ1 : ContDiffOn ℝ 1 φ Ω := hφ.of_le one_le_two
  have hφ_fst : ContDiffOn ℝ 1 (partialFst φ) Ω := hφ.partialFst hΩ
  have hdφ : HasDerivAt (fun t ↦ φ (t, p.2)) (partialFst φ p) p.1 :=
    (hφ1.differentiableAt_fst hΩ le_rfl hp).hasDerivAt
  have hdφt : HasDerivAt (fun t ↦ partialFst φ (t, p.2)) (partialFst (partialFst φ) p) p.1 :=
    (hφ_fst.differentiableAt_fst hΩ le_rfl hp).hasDerivAt
  have hd : HasDerivAt (fun t ↦ 2 * Real.log (partialFst φ (t, p.2)) + φ (t, p.2))
      (2 * (partialFst (partialFst φ) p / partialFst φ p) + partialFst φ p) p.1 :=
    ((hdφt.log hφt).const_mul 2).fun_add hdφ
  rw [partialFst_def, hd.deriv, thetaFactor_def]
  field_simp [hφt]

/-- For a `C²` function `φ` on an open set `Ω` with `∂_t φ(p) ≠ 0`,
`∂_t (2 log |∂_t φ| + φ)(p) = thetaFactor φ p`. -/
theorem thetaFactor_eq_partialFst_log_abs {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) (hφt : partialFst φ p ≠ 0) :
    partialFst (fun q ↦ 2 * Real.log |partialFst φ q| + φ q) p = thetaFactor φ p := by
  have heq : (fun q ↦ 2 * Real.log |partialFst φ q| + φ q) =
      fun q ↦ 2 * Real.log (partialFst φ q) + φ q := by
    ext q
    rw [Real.log_abs]
  rw [heq]
  exact thetaFactor_eq_partialFst_log hΩ hφ hp hφt

/-- **Quadratic PDE for `k = a e^φ Bbar` from compatibility**: under `σ² = 1`, `B = b * Bbar`,
and `nonautonomousCompatibilitySystem`, `k` satisfies
`∂_x (k²) + 2 σ ∂_t a e^φ k = -2 B a² e^{2 φ}` at every `p ∈ Ω`. -/
theorem nonautonomous_k_sq_pde_of_compatibility {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a φ b B Bbar : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ 1 a Ω) (hφ : ContDiffOn ℝ 1 φ Ω)
    (hBbar : ContDiffOn ℝ 1 Bbar Ω) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hsys : nonautonomousCompatibilitySystem a φ b Bbar σ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hB : B p = b p * Bbar p) :
    let k : ℝ × ℝ → ℝ := fun q ↦ a q * Real.exp (φ q) * Bbar q
    partialSnd (fun q ↦ k q ^ 2) p + 2 * σ * partialFst a p * Real.exp (φ p) * k p =
      -2 * B p * a p ^ 2 * Real.exp (2 * φ p) := by
  intro k
  have hk_cd : ContDiffOn ℝ 1 k Ω := (ha.mul hφ.exp).mul hBbar
  have hksq : partialSnd (fun q ↦ k q ^ 2) p = 2 * k p * partialSnd k p := by
    rw [partialSnd_pow 2 (hk_cd.differentiableAt_snd hΩ le_rfl hp)]
    norm_num
  have hexp2 : Real.exp (2 * φ p) = Real.exp (φ p) * Real.exp (φ p) := by
    rw [← Real.exp_add, two_mul]
  rw [hksq, (hsys p hp).2, hB, hexp2]
  dsimp only [k]
  linear_combination -(2 * a p ^ 2 * Real.exp (φ p) ^ 2 * b p * Bbar p) * hσ

/-- **Time-differentiated compatibility relation for `k = a e^φ Bbar`**: applying `∂_t` to the
quadratic PDE for `k`, switching mixed partials `∂_t ∂_x (k²) = ∂_x ∂_t (k²)`, and using
`∂_t k = 0` on `Ω` yields `∂_t (∂_t a · e^φ) k = -σ ∂_t (B a² e^{2 φ})`. -/
theorem nonautonomous_k_swe_of_compatibility {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a φ b B Bbar : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ 2 a Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (hBbar : ContDiffOn ℝ 2 Bbar Ω)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (hsys : nonautonomousCompatibilitySystem a φ b Bbar σ Ω)
    (hB_eq : ∀ q ∈ Ω, B q = b q * Bbar q) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (fun q ↦ partialFst a q * Real.exp (φ q)) p *
        (a p * Real.exp (φ p) * Bbar p) =
      -σ * partialFst (fun q ↦ B q * a q ^ 2 * Real.exp (2 * φ q)) p := by
  let k : ℝ × ℝ → ℝ := fun q ↦ a q * Real.exp (φ q) * Bbar q
  have ha1 : ContDiffOn ℝ 1 a Ω := ha.of_le one_le_two
  have hφ1 : ContDiffOn ℝ 1 φ Ω := hφ.of_le one_le_two
  have hBbar1 : ContDiffOn ℝ 1 Bbar Ω := hBbar.of_le one_le_two
  have hk2 : ContDiffOn ℝ 2 k Ω := (ha.mul hφ.exp).mul hBbar
  have hk1 : ContDiffOn ℝ 1 k Ω := hk2.of_le one_le_two
  have hksq2 : ContDiffOn ℝ 2 (fun q ↦ k q ^ 2) Ω := hk2.pow 2
  have hpde : EqOn (fun q ↦ partialSnd (fun r ↦ k r ^ 2) q +
      2 * σ * partialFst a q * Real.exp (φ q) * k q)
      (fun q ↦ -2 * B q * a q ^ 2 * Real.exp (2 * φ q)) Ω := fun q hq ↦
    nonautonomous_k_sq_pde_of_compatibility hΩ ha1 hφ1 hBbar1 hσ hsys hq (hB_eq q hq)
  have hdiff_eq :
      partialFst (fun q ↦ partialSnd (fun r ↦ k r ^ 2) q +
          2 * σ * partialFst a q * Real.exp (φ q) * k q) p =
        partialFst (fun q ↦ -2 * B q * a q ^ 2 * Real.exp (2 * φ q)) p :=
    partialFst_congrOn hΩ hp hpde
  have hksq_snd_cd : ContDiffOn ℝ 1 (partialSnd (fun r ↦ k r ^ 2)) Ω := hksq2.partialSnd hΩ
  have hpa_eφ_cd : ContDiffOn ℝ 1 (fun q ↦ partialFst a q * Real.exp (φ q)) Ω :=
    (ha.partialFst hΩ).mul hφ1.exp
  have hterm2_cd : ContDiffOn ℝ 1 (fun q ↦ 2 * σ * partialFst a q * Real.exp (φ q) * k q) Ω := by
    have hrew : (fun q ↦ 2 * σ * partialFst a q * Real.exp (φ q) * k q) =
        fun q ↦ (2 * σ) * ((partialFst a q * Real.exp (φ q)) * k q) := by
      ext q; ring
    rw [hrew]
    exact contDiffOn_const.mul (hpa_eφ_cd.mul hk1)
  have hschwarz : partialFst (partialSnd (fun r ↦ k r ^ 2)) p = 0 := by
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hksq2 hp]
    have hfst_zero : EqOn (partialFst (fun r ↦ k r ^ 2)) (fun _ ↦ (0 : ℝ)) Ω := fun q hq ↦ by
      rw [partialFst_pow 2 (hk1.differentiableAt_fst hΩ le_rfl hq), (hsys q hq).1, mul_zero]
    rw [partialSnd_congrOn hΩ hp hfst_zero, partialSnd_const]
  have hterm2_pf :
      partialFst (fun q ↦ 2 * σ * partialFst a q * Real.exp (φ q) * k q) p =
        2 * σ * (partialFst (fun q ↦ partialFst a q * Real.exp (φ q)) p * k p) := by
    have hrew : (fun q ↦ 2 * σ * partialFst a q * Real.exp (φ q) * k q) =
        fun q ↦ (2 * σ) • ((partialFst a q * Real.exp (φ q)) * k q) := by
      ext q; simp only [smul_eq_mul]; ring
    rw [hrew, partialFst_const_smul, smul_eq_mul,
      hpa_eφ_cd.partialFst_mul hk1 hΩ hp, (hsys p hp).1, mul_zero, add_zero]
  have hrhs_pf :
      partialFst (fun q ↦ -2 * B q * a q ^ 2 * Real.exp (2 * φ q)) p =
        -2 * partialFst (fun q ↦ B q * a q ^ 2 * Real.exp (2 * φ q)) p := by
    have hrew : (fun q ↦ -2 * B q * a q ^ 2 * Real.exp (2 * φ q)) =
        fun q ↦ (-2 : ℝ) • (B q * a q ^ 2 * Real.exp (2 * φ q)) := by
      ext q; simp only [smul_eq_mul]; ring
    rw [hrew, partialFst_const_smul, smul_eq_mul]
  rw [hksq_snd_cd.partialFst_add hterm2_cd hΩ hp, hschwarz, zero_add, hterm2_pf,
    hrhs_pf] at hdiff_eq
  dsimp only [k] at hdiff_eq ⊢
  have hmul :
      2 * (partialFst (fun q ↦ partialFst a q * Real.exp (φ q)) p *
          (a p * Real.exp (φ p) * Bbar p) +
        σ * partialFst (fun q ↦ B q * a q ^ 2 * Real.exp (2 * φ q)) p) = 0 := by
    linear_combination
      σ * hdiff_eq -
        2 * partialFst (fun q ↦ partialFst a q * Real.exp (φ q)) p *
          (a p * Real.exp (φ p) * Bbar p) * hσ
  linarith

/-- **Explicit formula for `Bbar` when `a = exp(-φ / 2)`**: substituting `a = exp(-φ / 2)` into
the time-differentiated compatibility relation yields
`Bbar p = σ * 4 * (∂_t B + B ∂_t φ) / (2 ∂_t ∂_t φ + (∂_t φ)²)`. -/
theorem nonautonomous_Bbar_eq_of_compatibility {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a φ b B Bbar : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hBbar : ContDiffOn ℝ 2 Bbar Ω)
    (hB : ContDiffOn ℝ 1 B Ω) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hsys : nonautonomousCompatibilitySystem a φ b Bbar σ Ω)
    (hB_eq : ∀ q ∈ Ω, B q = b q * Bbar q)
    (ha_eq : ∀ q ∈ Ω, a q = Real.exp (-φ q / 2))
    {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hdenom : 2 * partialFst (partialFst φ) p + partialFst φ p ^ 2 ≠ 0) :
    Bbar p =
      σ * 4 * (partialFst B p + B p * partialFst φ p) /
        (2 * partialFst (partialFst φ) p + partialFst φ p ^ 2) := by
  have ha : ContDiffOn ℝ 2 a Ω := ((hφ.neg.div_const 2).exp).congr fun q hq ↦ ha_eq q hq
  have hswe := nonautonomous_k_swe_of_compatibility hΩ ha hφ hBbar hσ hsys hB_eq hp
  have hφ1 : ContDiffOn ℝ 1 φ Ω := hφ.of_le one_le_two
  have hpa_eq : EqOn (fun q ↦ partialFst a q * Real.exp (φ q))
      (fun q ↦ -(1 / 2) * partialFst φ q * Real.exp (φ q / 2)) Ω := by
    intro q hq
    dsimp only
    have hdφ : HasDerivAt (fun t ↦ φ (t, q.2)) (partialFst φ q) q.1 :=
      (hφ1.differentiableAt_fst hΩ le_rfl hq).hasDerivAt
    have hda : partialFst a q = -(1 / 2) * partialFst φ q * Real.exp (-φ q / 2) := by
      rw [partialFst_congrOn hΩ hq ha_eq, partialFst_def,
        ((hdφ.fun_neg.div_const 2).exp).deriv]
      ring
    rw [hda, mul_assoc, ← Real.exp_add]
    have hhalf : -φ q / 2 + φ q = φ q / 2 := by ring
    rw [hhalf]
  have hBa_eq : EqOn (fun q ↦ B q * a q ^ 2 * Real.exp (2 * φ q))
      (fun q ↦ B q * Real.exp (φ q)) Ω := by
    intro q hq
    dsimp only
    rw [ha_eq q hq, sq, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h_lhs_pf :
      partialFst (fun q ↦ partialFst a q * Real.exp (φ q)) p =
        -(1 / 4) * (2 * partialFst (partialFst φ) p + partialFst φ p ^ 2) *
          Real.exp (φ p / 2) := by
    rw [partialFst_congrOn hΩ hp hpa_eq, partialFst_def]
    have hdφ : HasDerivAt (fun t ↦ φ (t, p.2)) (partialFst φ p) p.1 :=
      (hφ1.differentiableAt_fst hΩ le_rfl hp).hasDerivAt
    have hdφt : HasDerivAt (fun t ↦ partialFst φ (t, p.2)) (partialFst (partialFst φ) p) p.1 :=
      ((hφ.partialFst hΩ).differentiableAt_fst hΩ le_rfl hp).hasDerivAt
    have hd := (hdφt.const_mul (-(1 / 2))).fun_mul (hdφ.div_const 2).exp
    rw [hd.deriv]
    ring
  have h_rhs_pf :
      partialFst (fun q ↦ B q * a q ^ 2 * Real.exp (2 * φ q)) p =
        (partialFst B p + B p * partialFst φ p) * Real.exp (φ p) := by
    rw [partialFst_congrOn hΩ hp hBa_eq, partialFst_def]
    have hdB : HasDerivAt (fun t ↦ B (t, p.2)) (partialFst B p) p.1 :=
      (hB.differentiableAt_fst hΩ le_rfl hp).hasDerivAt
    have hdφ : HasDerivAt (fun t ↦ φ (t, p.2)) (partialFst φ p) p.1 :=
      (hφ1.differentiableAt_fst hΩ le_rfl hp).hasDerivAt
    rw [(hdB.fun_mul hdφ.exp).deriv]
    ring
  rw [h_lhs_pf, h_rhs_pf, ha_eq p hp] at hswe
  have hexp_half : Real.exp (φ p / 2) * Real.exp (-φ p / 2) = 1 := by
    rw [← Real.exp_add, show φ p / 2 + -φ p / 2 = 0 by ring, Real.exp_zero]
  have heq_mul :
      Real.exp (φ p) *
        ((2 * partialFst (partialFst φ) p + partialFst φ p ^ 2) * Bbar p -
          σ * 4 * (partialFst B p + B p * partialFst φ p)) = 0 := by
    linear_combination -4 * hswe -
      Real.exp (φ p) * (2 * partialFst (partialFst φ) p + partialFst φ p ^ 2) * Bbar p *
        hexp_half
  have hlin : (2 * partialFst (partialFst φ) p + partialFst φ p ^ 2) * Bbar p =
      σ * 4 * (partialFst B p + B p * partialFst φ p) :=
    sub_eq_zero.mp ((mul_eq_zero.mp heq_mul).resolve_left (Real.exp_ne_zero _))
  exact (eq_div_iff hdenom).mpr (by rw [mul_comm, hlin])

/-- **Explicit ratio formula for `b` when `a = exp(-φ / 2)`**: dividing `B = b * Bbar` by the
explicit formula for `Bbar` yields
`b p = σ * (1 / 4) * (2 ∂_t ∂_t φ + (∂_t φ)²) / (∂_t B / B + ∂_t φ)`. -/
theorem nonautonomous_b_eq_ratio_of_compatibility {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a φ b B Bbar : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hBbar : ContDiffOn ℝ 2 Bbar Ω)
    (hB : ContDiffOn ℝ 1 B Ω) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hsys : nonautonomousCompatibilitySystem a φ b Bbar σ Ω)
    (hB_eq : ∀ q ∈ Ω, B q = b q * Bbar q)
    (ha_eq : ∀ q ∈ Ω, a q = Real.exp (-φ q / 2))
    {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hdenom : 2 * partialFst (partialFst φ) p + partialFst φ p ^ 2 ≠ 0)
    (hB0 : B p ≠ 0) (hnum : partialFst B p + B p * partialFst φ p ≠ 0) :
    b p =
      σ * (1 / 4) * (2 * partialFst (partialFst φ) p + partialFst φ p ^ 2) /
        (partialFst B p / B p + partialFst φ p) := by
  have hBbar_eq := nonautonomous_Bbar_eq_of_compatibility hΩ hφ hBbar hB hσ hsys hB_eq ha_eq hp
    hdenom
  have hratio_ne : partialFst B p / B p + partialFst φ p ≠ 0 := by
    intro h0
    apply hnum
    have := congrArg (· * B p) h0
    simp only [zero_mul] at this
    rw [add_mul, div_mul_cancel₀ _ hB0, mul_comm (partialFst φ p)] at this
    exact this
  have hBp := hB_eq p hp
  rw [hBbar_eq] at hBp
  have hmul :
      (σ * 4 * (partialFst B p + B p * partialFst φ p)) * b p =
        B p * (2 * partialFst (partialFst φ) p + partialFst φ p ^ 2) := by
    have := congrArg (· * (2 * partialFst (partialFst φ) p + partialFst φ p ^ 2)) hBp
    rw [mul_div_assoc', div_mul_cancel₀ _ hdenom] at this
    linarith
  have htarget :
      (4 * (partialFst B p + B p * partialFst φ p)) * b p =
        σ * B p * (2 * partialFst (partialFst φ) p + partialFst φ p ^ 2) := by
    linear_combination σ * hmul - 4 * (partialFst B p + B p * partialFst φ p) * b p * hσ
  rw [eq_div_iff hratio_ne]
  field_simp [hB0]
  linear_combination htarget

end AlgebraicReduction

/-! ### 2. Time-Dependent Nonlocal Constant, Counterexample, Sharp Repair, and Local Reduction -/

section TimeDependentIntegral

/-- Nonlocal constant functional for the time-dependent exponential case (`∂_t φ ≠ 0`):
`(x'(t) exp(φ(t, x(t)) / 2) + 2 ρ₁(x(t)) / Θ(t, x(t))) * exp((1 / 2) ∫_{t₀}^t Θ (1 + (ρ₂ / ρ₁)
e^{-φ/2}) dτ)`. -/
noncomputable def timeDepNonlocalIntegral (φ : ℝ × ℝ → ℝ) (ρ₁ ρ₂ : ℝ → ℝ) (x : ℝ → ℝ)
    (t₀ t : ℝ) : ℝ :=
  (deriv x t * Real.exp (φ (t, x t) / 2) + 2 * ρ₁ (x t) / thetaFactor φ (t, x t)) *
    Real.exp ((1 / 2) * ∫ τ in t₀..t,
      thetaFactor φ (τ, x τ) * (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2)))

/-- Definitional unfolding of `timeDepNonlocalIntegral`. -/
theorem timeDepNonlocalIntegral_def (φ : ℝ × ℝ → ℝ) (ρ₁ ρ₂ : ℝ → ℝ) (x : ℝ → ℝ) (t₀ t : ℝ) :
    timeDepNonlocalIntegral φ ρ₁ ρ₂ x t₀ t =
      (deriv x t * Real.exp (φ (t, x t) / 2) + 2 * ρ₁ (x t) / thetaFactor φ (t, x t)) *
        Real.exp ((1 / 2) * ∫ τ in t₀..t,
          thetaFactor φ (τ, x τ) *
            (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2))) := rfl

/-- Division-free `ρ₂ = 0` specialization of `timeDepNonlocalIntegral` in the time-dependent
exponential case (`∂_t φ ≠ 0`), given by multiplying
`x'(t) exp(φ(t, x(t)) / 2) + 2 ρ₁(x(t)) / Θ(t, x(t))` by
`exp((1 / 2) ∫_{t₀}^t Θ(τ, x(τ)) dτ)`. -/
noncomputable def timeDepNonlocalIntegralRho2Zero (φ : ℝ × ℝ → ℝ) (ρ₁ : ℝ → ℝ) (x : ℝ → ℝ)
    (t₀ t : ℝ) : ℝ :=
  (deriv x t * Real.exp (φ (t, x t) / 2) + 2 * ρ₁ (x t) / thetaFactor φ (t, x t)) *
    Real.exp ((1 / 2) * ∫ τ in t₀..t, thetaFactor φ (τ, x τ))

/-- Definitional unfolding of `timeDepNonlocalIntegralRho2Zero`. -/
theorem timeDepNonlocalIntegralRho2Zero_def (φ : ℝ × ℝ → ℝ) (ρ₁ : ℝ → ℝ) (x : ℝ → ℝ)
    (t₀ t : ℝ) :
    timeDepNonlocalIntegralRho2Zero φ ρ₁ x t₀ t =
      (deriv x t * Real.exp (φ (t, x t) / 2) + 2 * ρ₁ (x t) / thetaFactor φ (t, x t)) *
        Real.exp ((1 / 2) * ∫ τ in t₀..t, thetaFactor φ (τ, x τ)) := rfl

/-- Algebraic identification of `timeDepNonlocalIntegralRho2Zero` with `timeDepNonlocalIntegral` at
`ρ₂ = 0`. -/
theorem timeDepNonlocalIntegralRho2Zero_eq_of_ne_zero
    {φ : ℝ × ℝ → ℝ} {ρ₁ : ℝ → ℝ} {x : ℝ → ℝ} {t₀ t : ℝ} :
    timeDepNonlocalIntegralRho2Zero φ ρ₁ x t₀ t =
      timeDepNonlocalIntegral φ ρ₁ (fun _ ↦ 0) x t₀ t := by
  simp [timeDepNonlocalIntegralRho2Zero_def, timeDepNonlocalIntegral_def]

/-- Algebraic identification showing that for `σ ^ 2 = 1`, specializing `nonautonomousFactor`
to `a(t, x) = exp(-φ(t, x) / 2)`, `Bbar(t, x) = σ (2 ρ₁(x) / Θ(t, x)) exp(-φ(t, x) / 2)`, and
`b(t, x) = σ (1 / 2) Θ(t, x) (1 + (ρ₂(x) / ρ₁(x)) exp(-φ(t, x) / 2))` recovers
`timeDepNonlocalIntegral φ ρ₁ ρ₂ x t₀ t`. -/
theorem nonautonomousFactor_timeDep_eq {φ : ℝ × ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    {x : ℝ → ℝ} {t₀ σ t : ℝ} (hσ : σ ^ 2 = 1) :
    nonautonomousFactor (fun q ↦ σ * (2 * ρ₁ q.2 / thetaFactor φ q) * Real.exp (-φ q / 2))
      (fun q ↦ Real.exp (-φ q / 2)) φ (fun q ↦ σ * (1 / 2) * thetaFactor φ q *
        (1 + (ρ₂ q.2 / ρ₁ q.2) * Real.exp (-φ q / 2))) x t₀ σ t =
      timeDepNonlocalIntegral φ ρ₁ ρ₂ x t₀ t := by
  rw [nonautonomousFactor_def, timeDepNonlocalIntegral_def]
  have hint : σ * ∫ τ in t₀..t, σ * (1 / 2) * thetaFactor φ (τ, x τ) *
      (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2)) =
      (1 / 2) * ∫ τ in t₀..t, thetaFactor φ (τ, x τ) *
        (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2)) := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; rw [← mul_assoc, ← sq, hσ, one_mul]
  have h1 : Real.exp (-φ (t, x t) / 2) * Real.exp (φ (t, x t)) = Real.exp (φ (t, x t) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-φ (t, x t) / 2) * Real.exp (φ (t, x t) / 2) = 1 := by
    rw [← Real.exp_add, show -φ (t, x t) / 2 + φ (t, x t) / 2 = 0 by ring, Real.exp_zero]
  rw [hint]; congr 1
  linear_combination (2 * ρ₁ (x t) / thetaFactor φ (t, x t) * Real.exp (-φ (t, x t) / 2) ^ 2 *
      Real.exp (φ (t, x t))) * hσ +
    (deriv x t + 2 * ρ₁ (x t) / thetaFactor φ (t, x t) * Real.exp (-φ (t, x t) / 2)) * h1 +
    (2 * ρ₁ (x t) / thetaFactor φ (t, x t)) * h2

/-- Shared helper functions for the concrete `∂_t ∂_t φ ≠ 0` family with constant
`thetaFactor = -1 / 2`: `u(t) = 1 - 2 exp(-t / 4)` and `φ(t, x) = 2 log(u(t))` on
`Ioi (4 log 2) ×ˢ univ`. -/
private lemma expQuad_pos {t : ℝ} (ht : 4 * Real.log 2 < t) :
    0 < 1 - 2 * Real.exp (-t / 4) := by
  have hlt : -t / 4 < -Real.log 2 := by linarith
  have hexp : Real.exp (-t / 4) < 1 / 2 := by
    calc Real.exp (-t / 4) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr hlt
      _ = (Real.exp (Real.log 2))⁻¹ := Real.exp_neg (Real.log 2)
      _ = 1 / 2 := by rw [Real.exp_log (by norm_num)]; norm_num
  linarith

private lemma hasDerivAt_expQuad (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - 2 * Real.exp (-s / 4)) ((1 / 2) * Real.exp (-t / 4)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -s / 4) (-(1 / 4)) t := by
    convert ((hasDerivAt_id' t).fun_neg.div_const 4) using 1
    ring
  convert (hasDerivAt_const t (1 : ℝ)).fun_sub (hlin.exp.const_mul 2) using 1
  ring

private lemma expQuad_phi_derivs {p : ℝ × ℝ} (hp : 4 * Real.log 2 < p.1) :
    let φ : ℝ × ℝ → ℝ := fun q ↦ 2 * Real.log (1 - 2 * Real.exp (-q.1 / 4))
    let u : ℝ := 1 - 2 * Real.exp (-p.1 / 4)
    partialFst φ p = Real.exp (-p.1 / 4) / u ∧
      partialSnd φ p = 0 ∧
      partialFst (partialFst φ) p = -(1 / 4) * Real.exp (-p.1 / 4) / u ^ 2 ∧
      thetaFactor φ p = -(1 / 2) ∧
      partialFst (thetaFactor φ) p = 0 ∧
      Real.exp (φ p / 2) = u ∧
      Real.exp (φ p) = u ^ 2 := by
  intro φ u
  have hu_pos : 0 < u := expQuad_pos hp
  have hpf : ∀ q : ℝ × ℝ, 4 * Real.log 2 < q.1 →
      partialFst φ q = Real.exp (-q.1 / 4) / (1 - 2 * Real.exp (-q.1 / 4)) := by
    intro q hq
    have hq_ne : 1 - 2 * Real.exp (-q.1 / 4) ≠ 0 := ne_of_gt (expQuad_pos hq)
    rw [partialFst_def]
    exact (by convert ((hasDerivAt_expQuad q.1).log hq_ne).const_mul 2 using 1; ring :
      HasDerivAt (fun t : ℝ ↦ 2 * Real.log (1 - 2 * Real.exp (-t / 4)))
        (Real.exp (-q.1 / 4) / (1 - 2 * Real.exp (-q.1 / 4))) q.1).deriv
  have hpf2 : ∀ q : ℝ × ℝ, 4 * Real.log 2 < q.1 →
      partialFst (partialFst φ) q =
        -(1 / 4) * Real.exp (-q.1 / 4) / (1 - 2 * Real.exp (-q.1 / 4)) ^ 2 := by
    intro q hq
    have hq_ne : 1 - 2 * Real.exp (-q.1 / 4) ≠ 0 := ne_of_gt (expQuad_pos hq)
    have hev : (fun t : ℝ ↦ partialFst φ (t, q.2)) =ᶠ[𝓝 q.1]
        fun t ↦ Real.exp (-t / 4) / (1 - 2 * Real.exp (-t / 4)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hq] with t ht; exact hpf (t, q.2) ht
    have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 4))
        (-(1 / 4) * Real.exp (-q.1 / 4)) q.1 := by
      convert (((hasDerivAt_id' q.1).fun_neg.div_const 4).exp) using 1; ring
    have hdiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 4) / (1 - 2 * Real.exp (-t / 4)))
        (-(1 / 4) * Real.exp (-q.1 / 4) / (1 - 2 * Real.exp (-q.1 / 4)) ^ 2) q.1 := by
      convert hnum.fun_div (hasDerivAt_expQuad q.1) hq_ne using 1; ring
    rw [partialFst_def, hev.deriv_eq, hdiv.deriv]
  have hth : ∀ q : ℝ × ℝ, 4 * Real.log 2 < q.1 → thetaFactor φ q = -(1 / 2) := by
    intro q hq
    set e : ℝ := Real.exp (-q.1 / 4)
    set w : ℝ := 1 - 2 * e
    have hw_ne : w ≠ 0 := ne_of_gt (expQuad_pos hq)
    rw [thetaFactor_def, hpf q hq, hpf2 q hq]
    change (2 * (-(1 / 4) * e / w ^ 2) + (e / w) ^ 2) / (e / w) = -(1 / 2)
    have hnum : 2 * (-(1 / 4) * e / w ^ 2) + (e / w) ^ 2 = -(1 / 2) * (e / w) := by
      field_simp [hw_ne]; dsimp only [w]; ring
    rw [hnum, mul_div_cancel_right₀ _ (div_ne_zero (Real.exp_ne_zero _) hw_ne)]
  have hpf_th : partialFst (thetaFactor φ) p = 0 := by
    have hev : (fun t : ℝ ↦ thetaFactor φ (t, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ (-(1 / 2) : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hp] with t ht; exact hth (t, p.2) ht
    rw [partialFst_def, hev.deriv_eq, deriv_const]
  have hps : partialSnd φ p = 0 := by
    rw [partialSnd_def]
    exact deriv_const p.2 (2 * Real.log (1 - 2 * Real.exp (-p.1 / 4)))
  have hexp_half : Real.exp (φ p / 2) = u := by
    dsimp only [φ]; rw [show 2 * Real.log u / 2 = Real.log u by ring, Real.exp_log hu_pos]
  have hexp_full : Real.exp (φ p) = u ^ 2 := by
    rw [← hexp_half, sq, ← Real.exp_add, show φ p / 2 + φ p / 2 = φ p by ring]
  exact ⟨hpf p hp, hps, hpf2 p hp, hth p hp, hpf_th, hexp_half, hexp_full⟩

private lemma contDiffOn_expQuad_phi :
    ContDiffOn ℝ 3 (fun q : ℝ × ℝ ↦ 2 * Real.log (1 - 2 * Real.exp (-q.1 / 4)))
      (Ioi (4 * Real.log 2) ×ˢ univ) :=
  contDiffOn_const.mul
    ((contDiffOn_const.sub (contDiffOn_const.mul ((contDiffOn_fst.neg.div_const 4).exp))).log
      fun _ hq ↦ ne_of_gt (expQuad_pos hq.1))

/-- **Counterexample refuting the verbatim time-dependent nonlocal constant statement**: on
`J = (4 log 2, ∞)` and `Ω = J × ℝ`, the smooth functions `φ(t, x) = 2 log(1 - 2 exp(-t / 4))`,
`B(t, x) = (-x / 4) / (1 - 2 exp(-t / 4))`, `ρ₁(y) = -y / 4`, `ρ₂(y) = 0`, and
`x(t) = exp(t / 2)` satisfy the Jacobi equation, `∂_t φ ≠ 0`, `Θ = -1 / 2 ≠ 0`, `∂_t Θ = 0`,
`B e^φ = ρ₁ e^{φ/2} + ρ₂`, `ρ₁(x(t)) ≠ 0`, and the verbatim differential condition
`ρ₁'(x) = (∂_t ∂_t φ / ∂_t φ) (e^{φ/2} + ρ₂ / ρ₁)`, yet `timeDepNonlocalIntegral` takes
distinct values at `t₁ = 4 log 2 + 1` and `t₂ = 4 log 2 + 5`. -/
theorem timeDepNonlocalIntegral_verbatim_counterexample :
    let J : Set ℝ := Ioi (4 * Real.log 2)
    let Ω : Set (ℝ × ℝ) := J ×ˢ (univ : Set ℝ)
    let φ : ℝ × ℝ → ℝ := fun q ↦ 2 * Real.log (1 - 2 * Real.exp (-q.1 / 4))
    let B : ℝ × ℝ → ℝ := fun q ↦ (-q.2 / 4) / (1 - 2 * Real.exp (-q.1 / 4))
    let ρ₁ : ℝ → ℝ := fun y ↦ -y / 4
    let ρ₂ : ℝ → ℝ := fun _ ↦ 0
    let x : ℝ → ℝ := fun t ↦ Real.exp (t / 2)
    IsJacobiSolOn φ B x J ∧
      (∀ t ∈ J, ρ₁ (x t) ≠ 0) ∧
      (∀ p ∈ Ω,
        partialFst φ p ≠ 0 ∧
          thetaFactor φ p ≠ 0 ∧
          partialFst (thetaFactor φ) p = 0 ∧
          B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2) + ρ₂ p.2 ∧
          deriv ρ₁ p.2 =
            (partialFst (partialFst φ) p / partialFst φ p) *
              (Real.exp (φ p / 2) + ρ₂ p.2 / ρ₁ p.2)) ∧
      timeDepNonlocalIntegral φ ρ₁ ρ₂ x (4 * Real.log 2 + 1) (4 * Real.log 2 + 1) ≠
        timeDepNonlocalIntegral φ ρ₁ ρ₂ x (4 * Real.log 2 + 1) (4 * Real.log 2 + 5) := by
  intro J Ω φ B ρ₁ ρ₂ x
  have hdx : deriv x = fun t : ℝ ↦ (1 / 2) * Real.exp (t / 2) := funext fun t ↦
    (by convert ((hasDerivAt_id' t).div_const 2).exp using 1; ring :
      HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2)) ((1 / 2) * Real.exp (t / 2)) t).deriv
  have hddx : deriv (deriv x) = fun t : ℝ ↦ (1 / 4) * Real.exp (t / 2) := by
    rw [hdx]; exact funext fun t ↦
      (by convert (((hasDerivAt_id' t).div_const 2).exp.const_mul (1 / 2)) using 1; ring :
        HasDerivAt (fun s : ℝ ↦ (1 / 2) * Real.exp (s / 2)) ((1 / 4) * Real.exp (t / 2)) t).deriv
  have hdρ₁ : ∀ y : ℝ, deriv ρ₁ y = -(1 / 4) := fun y ↦
    (by convert ((hasDerivAt_id' y).fun_neg.div_const 4) using 1; ring :
      HasDerivAt (fun s : ℝ ↦ -s / 4) (-(1 / 4)) y).deriv
  have hjac : IsJacobiSolOn φ B x J := by
    refine ⟨((contDiff_id.div_const 2).exp).contDiffOn, fun t ht ↦ ?_⟩
    have hdt := expQuad_phi_derivs (p := (t, x t)) ht
    set e : ℝ := Real.exp (-t / 4); set u : ℝ := 1 - 2 * e
    have hu_ne : u ≠ 0 := ne_of_gt (expQuad_pos ht)
    rw [jacobiResidual_def, hddx, hdx, hdt.1, hdt.2.1]
    dsimp only [B, x]
    change (1 / 4) * Real.exp (t / 2) + (1 / 2) * 0 * ((1 / 2) * Real.exp (t / 2)) ^ 2 +
      (e / u) * ((1 / 2) * Real.exp (t / 2)) + (-Real.exp (t / 2) / 4) / u = 0
    field_simp [hu_ne]; dsimp only [u]; ring
  have hρ₁_ne : ∀ t ∈ J, ρ₁ (x t) ≠ 0 := fun t _ ↦
    div_ne_zero (neg_ne_zero.mpr (Real.exp_ne_zero _)) (by norm_num)
  have hcond : ∀ p ∈ Ω,
      partialFst φ p ≠ 0 ∧ thetaFactor φ p ≠ 0 ∧ partialFst (thetaFactor φ) p = 0 ∧
        B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2) + ρ₂ p.2 ∧
        deriv ρ₁ p.2 =
          (partialFst (partialFst φ) p / partialFst φ p) *
            (Real.exp (φ p / 2) + ρ₂ p.2 / ρ₁ p.2) := by
    intro p hp
    have hdt := expQuad_phi_derivs hp.1
    set e : ℝ := Real.exp (-p.1 / 4); set u : ℝ := 1 - 2 * e
    have hu_ne : u ≠ 0 := ne_of_gt (expQuad_pos hp.1)
    have he_ne : e ≠ 0 := Real.exp_ne_zero _
    refine ⟨?_, ?_, hdt.2.2.2.2.1, ?_, ?_⟩
    · rw [hdt.1]; exact div_ne_zero he_ne hu_ne
    · rw [hdt.2.2.2.1]; norm_num
    · rw [hdt.2.2.2.2.2.2, hdt.2.2.2.2.2.1]
      dsimp only [B, ρ₁, ρ₂]
      change (-p.2 / 4) / u * u ^ 2 = -p.2 / 4 * u + 0
      field_simp [hu_ne]; ring
    · rw [hdρ₁, hdt.1, hdt.2.2.1, hdt.2.2.2.2.2.1]
      dsimp only [ρ₂]; rw [zero_div, add_zero]; field_simp [hu_ne, he_ne]
  have heval : ∀ t₀ t : ℝ, t₀ ∈ J → t ∈ J →
      timeDepNonlocalIntegral φ ρ₁ ρ₂ x t₀ t =
        Real.exp (t₀ / 4) * ((3 / 2) * Real.exp (t / 4) - 1) := by
    intro t₀ t ht₀ ht
    have hdt := expQuad_phi_derivs (p := (t, x t)) ht
    have hsub : Set.uIcc t₀ t ⊆ J := (convex_Ioi _).ordConnected.uIcc_subset ht₀ ht
    have hint : (∫ τ in t₀..t, thetaFactor φ (τ, x τ) *
        (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2))) = -(1 / 2) * (t - t₀) := by
      have hcongr :
          (∫ τ in t₀..t,
            thetaFactor φ (τ, x τ) *
              (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2))) =
            ∫ _ in t₀..t, (-(1 / 2) : ℝ) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [(expQuad_phi_derivs (p := (τ, x τ)) (hsub hτ)).2.2.2.1]
        dsimp only [ρ₂]; simp
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [timeDepNonlocalIntegral_def, hdx, hdt.2.2.2.1, hdt.2.2.2.2.2.1, hint]
    dsimp only [ρ₁, x]
    have hm1 : Real.exp (t / 2) * Real.exp (-t / 4) = Real.exp (t / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm2 : Real.exp (t / 4) * Real.exp (-t / 4) = 1 := by
      rw [← Real.exp_add, show t / 4 + -t / 4 = 0 by ring, Real.exp_zero]
    have hexp_split : Real.exp ((1 / 2) * (-(1 / 2) * (t - t₀))) =
        Real.exp (t₀ / 4) * Real.exp (-t / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    linear_combination
      (3 / 2) * Real.exp (t₀ / 4) * hm1 - Real.exp (t₀ / 4) * hm2 -
        (Real.exp (t₀ / 4) * Real.exp (-t / 4)) * hm1
  refine ⟨hjac, hρ₁_ne, hcond, ?_⟩
  have ht₁ : 4 * Real.log 2 + 1 ∈ J := Set.mem_Ioi.mpr (by linarith)
  have ht₂ : 4 * Real.log 2 + 5 ∈ J := Set.mem_Ioi.mpr (by linarith)
  rw [heval _ _ ht₁ ht₁, heval _ _ ht₁ ht₂]
  intro heq
  have harg := Real.exp_injective (by linarith [mul_left_cancel₀ (Real.exp_ne_zero _) heq] :
    Real.exp ((4 * Real.log 2 + 1) / 4) = Real.exp ((4 * Real.log 2 + 5) / 4))
  linarith

/-- Equivalence between `∂_t (2 ρ₁ / Θ) = 0` and `∂_t Θ = 0` wherever `ρ₁(p.2) ≠ 0`,
`∂_t φ(p) ≠ 0`, and `Θ(p) ≠ 0`. -/
theorem partialFst_div_thetaFactor_eq_zero_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ Ω) {ρ₁ : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hφt : partialFst φ p ≠ 0) (hΘ : thetaFactor φ p ≠ 0) (hρ₁ : ρ₁ p.2 ≠ 0) :
    partialFst (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) p = 0 ↔
      partialFst (thetaFactor φ) p = 0 := by
  have hφ1 : ContDiffOn ℝ 2 (partialFst φ) Ω := hφ.partialFst hΩ
  have hφ2 : ContDiffOn ℝ 1 (partialFst (partialFst φ)) Ω := hφ1.partialFst hΩ
  have hdφt : DifferentiableAt ℝ (fun t ↦ partialFst φ (t, p.2)) p.1 :=
    (hφ1.of_le one_le_two).differentiableAt_fst hΩ le_rfl hp
  have hdφtt : DifferentiableAt ℝ (fun t ↦ partialFst (partialFst φ) (t, p.2)) p.1 :=
    hφ2.differentiableAt_fst hΩ le_rfl hp
  have hdΘ : DifferentiableAt ℝ (fun t ↦ thetaFactor φ (t, p.2)) p.1 := by
    have hfun : (fun t ↦ thetaFactor φ (t, p.2)) =
        fun t ↦ (2 * partialFst (partialFst φ) (t, p.2) + partialFst φ (t, p.2) ^ 2) /
          partialFst φ (t, p.2) := by
      ext t; exact thetaFactor_def φ (t, p.2)
    rw [hfun]
    exact ((hdφtt.const_mul 2).add (hdφt.pow 2)).div hdφt hφt
  have hdiv : partialFst (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) p =
      -(2 * ρ₁ p.2 * partialFst (thetaFactor φ) p) / thetaFactor φ p ^ 2 := by
    rw [partialFst_div (differentiableAt_const (2 * ρ₁ p.2)) hdΘ hΘ]
    have hzero : partialFst (fun q : ℝ × ℝ ↦ 2 * ρ₁ q.2) p = 0 := by
      rw [partialFst_def]; exact deriv_const p.1 (2 * ρ₁ p.2)
    rw [hzero, zero_mul, zero_sub]
  rw [hdiv, div_eq_zero_iff]
  have hsq : thetaFactor φ p ^ 2 ≠ 0 := pow_ne_zero 2 hΘ
  have h2ρ : 2 * ρ₁ p.2 ≠ 0 := mul_ne_zero two_ne_zero hρ₁
  simp [hsq, h2ρ]

private lemma contDiffOn_thetaFactor {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 φ Ω) (hφt : ∀ p ∈ Ω, partialFst φ p ≠ 0) :
    ContDiffOn ℝ 1 (thetaFactor φ) Ω := by
  have hφ_fst : ContDiffOn ℝ 2 (partialFst φ) Ω := hφ.partialFst hΩ
  have hφ_fst1 : ContDiffOn ℝ 1 (partialFst φ) Ω := hφ_fst.of_le one_le_two
  have hfun : thetaFactor φ =
      fun q ↦ (2 * partialFst (partialFst φ) q + partialFst φ q ^ 2) / partialFst φ q := by
    ext q; exact thetaFactor_def φ q
  rw [hfun]
  exact ((contDiffOn_const.mul (hφ_fst.partialFst hΩ)).add (hφ_fst1.pow 2)).div hφ_fst1 hφt

private lemma intervalIntegral_deriv_eq_sub {ψ : ℝ → ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 1 ψ I) (hJc : Convex ℝ J) (hJI : J ⊆ I)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    (∫ τ in t₀..t, deriv ψ τ) = ψ t - ψ t₀ := by
  have hsubI : Set.uIcc t₀ t ⊆ I := (hJc.ordConnected.uIcc_subset ht₀ ht).trans hJI
  have hψ_deriv : ∀ τ ∈ Set.uIcc t₀ t, HasDerivAt ψ (deriv ψ τ) τ := fun τ hτ ↦
    ((hψ.contDiffAt (hI.mem_nhds (hsubI hτ))).differentiableAt one_ne_zero).hasDerivAt
  have hψ_cont : ContinuousOn (deriv ψ) I := by
    refine ((hψ.continuousOn_fderiv_of_isOpen hI le_rfl).clm_apply
      (continuousOn_const (c := (1 : ℝ)))).congr fun s hs ↦ ?_
    have hfd := ((hψ.contDiffAt (hI.mem_nhds hs)).differentiableAt one_ne_zero).hasFDerivAt
    exact (hfd.comp_hasDerivAt s (hasDerivAt_id s)).deriv.symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv
    (hψ_cont.mono hsubI).intervalIntegrable

/-- **Exact pointwise derivative identity for `timeDepNonlocalIntegral`**: for `C³` `φ`, `C¹` `ρ₁`,
continuous `ρ₂` on open `Ω` with `∂_t φ ≠ 0`, `Θ ≠ 0`, `ρ₁ ≠ 0`, and
`B e^φ = ρ₁ e^{φ/2} + ρ₂` on `Ω`, the derivative of `timeDepNonlocalIntegral φ ρ₁ ρ₂ x t₀` along
any `C²` curve `x` on open convex `J` mapping into `Ω` is the exponential factor times the Jacobi
residual term plus the two exact compatibility residuals. -/
theorem hasDerivAt_timeDepNonlocalIntegral {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ B : ℝ × ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 φ Ω)
    (hρ₁ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ρ₁ q.2) Ω)
    (hρ₂ : ContinuousOn (fun q : ℝ × ℝ ↦ ρ₂ q.2) Ω)
    (hφt : ∀ p ∈ Ω, partialFst φ p ≠ 0)
    (hΘ : ∀ p ∈ Ω, thetaFactor φ p ≠ 0)
    (hρ₁_ne : ∀ p ∈ Ω, ρ₁ p.2 ≠ 0)
    (hB : ∀ p ∈ Ω, B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2) + ρ₂ p.2)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) (hx : ContDiffOn ℝ 2 x J)
    (hmap : ∀ s ∈ J, (s, x s) ∈ Ω) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivAt (timeDepNonlocalIntegral φ ρ₁ ρ₂ x t₀)
      (Real.exp ((1 / 2) * ∫ τ in t₀..t,
          thetaFactor φ (τ, x τ) *
            (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2))) *
        (jacobiResidual φ B x t * Real.exp (φ (t, x t) / 2) +
          partialFst (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) (t, x t) +
          (partialSnd (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) (t, x t) +
            (partialFst (partialFst φ) (t, x t) / partialFst φ (t, x t)) *
              Real.exp (φ (t, x t) / 2) +
            (thetaFactor φ (t, x t) / 2) * (ρ₂ (x t) / ρ₁ (x t))) * deriv x t)) t := by
  have hφ1 : ContDiffOn ℝ 1 φ Ω := hφ.of_le (by norm_num)
  have hΘ_cd : ContDiffOn ℝ 1 (thetaFactor φ) Ω := contDiffOn_thetaFactor hΩ hφ hφt
  have hquot_cd : ContDiffOn ℝ 1 (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) Ω :=
    (contDiffOn_const.mul hρ₁).div hΘ_cd hΘ
  have hratio_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ρ₂ q.2 / ρ₁ q.2) Ω :=
    hρ₂.div hρ₁.continuousOn hρ₁_ne
  have hint_cont_Ω : ContinuousOn
      (fun q : ℝ × ℝ ↦ thetaFactor φ q * (1 + (ρ₂ q.2 / ρ₁ q.2) * Real.exp (-φ q / 2))) Ω :=
    hΘ_cd.continuousOn.mul
      (continuousOn_const.add
        (hratio_cont.mul (Real.continuous_exp.comp_continuousOn
          (hφ1.continuousOn.neg.div_const 2))))
  have hint_cont : ContinuousOn
      (fun τ : ℝ ↦ thetaFactor φ (τ, x τ) *
        (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2))) J :=
    hint_cont_Ω.comp (continuous_id.continuousOn.prodMk hx.continuousOn) hmap
  have hint_d : HasDerivAt
      (fun s : ℝ ↦ ∫ τ in t₀..s,
        thetaFactor φ (τ, x τ) *
          (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2)))
      (thetaFactor φ (t, x t) *
        (1 + (ρ₂ (x t) / ρ₁ (x t)) * Real.exp (-φ (t, x t) / 2))) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hint_cont.mono (hJc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (hint_cont.stronglyMeasurableAtFilter hJ t ht) (hint_cont.continuousAt (hJ.mem_nhds ht))
  have hx_at : ContDiffAt ℝ 2 x t := hx.contDiffAt (hJ.mem_nhds ht)
  have hx1 : HasDerivAt x (deriv x t) t := (hx_at.differentiableAt two_ne_zero).hasDerivAt
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx_at.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have htot :=
    ((hx2.fun_mul ((hasDerivAt_comp_graph_real hΩ hφ1 (hmap t ht) hx1).div_const 2).exp).fun_add
      (hasDerivAt_comp_graph_real hΩ hquot_cd (hmap t ht) hx1)).fun_mul
      ((hint_d.const_mul (1 / 2)).exp)
  have hfun : (fun s ↦
      (deriv x s * Real.exp (φ (s, x s) / 2) + 2 * ρ₁ (x s) / thetaFactor φ (s, x s)) *
        Real.exp ((1 / 2) * ∫ τ in t₀..s,
          thetaFactor φ (τ, x τ) *
            (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2)))) =
      timeDepNonlocalIntegral φ ρ₁ ρ₂ x t₀ :=
    funext fun s ↦ (timeDepNonlocalIntegral_def φ ρ₁ ρ₂ x t₀ s).symm
  rw [hfun] at htot
  refine htot.congr_deriv ?_
  have hpt : (t, x t) ∈ Ω := hmap t ht
  have hρ_cancel : ρ₁ (x t) * (ρ₂ (x t) / ρ₁ (x t)) = ρ₂ (x t) :=
    mul_div_cancel₀ _ (hρ₁_ne (t, x t) hpt)
  have hB_half :
      B (t, x t) * Real.exp (φ (t, x t) / 2) =
        ρ₁ (x t) + ρ₂ (x t) * Real.exp (-φ (t, x t) / 2) := by
    have h1 := congrArg (· * Real.exp (-φ (t, x t) / 2)) (hB (t, x t) hpt)
    rw [mul_assoc, ← Real.exp_add, show φ (t, x t) + -φ (t, x t) / 2 = φ (t, x t) / 2 by ring,
      add_mul, mul_assoc, ← Real.exp_add,
      show φ (t, x t) / 2 + -φ (t, x t) / 2 = 0 by ring, Real.exp_zero, mul_one] at h1
    exact h1
  have hΘ_split :
      (1 / 2) * thetaFactor φ (t, x t) - (1 / 2) * partialFst φ (t, x t) =
        partialFst (partialFst φ) (t, x t) / partialFst φ (t, x t) := by
    rw [thetaFactor_def]; field_simp [hφt (t, x t) hpt]; ring
  have hE_cancel : Real.exp (φ (t, x t) / 2) * Real.exp (-φ (t, x t) / 2) = 1 := by
    rw [← Real.exp_add, show φ (t, x t) / 2 + -φ (t, x t) / 2 = 0 by ring, Real.exp_zero]
  have hΘ_inv : thetaFactor φ (t, x t) * (2 * ρ₁ (x t) / thetaFactor φ (t, x t)) =
      2 * ρ₁ (x t) := mul_div_cancel₀ _ (hΘ (t, x t) hpt)
  set E := Real.exp ((1 / 2) * ∫ τ in t₀..t,
    thetaFactor φ (τ, x τ) * (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2)))
  rw [jacobiResidual_def]
  linear_combination
    -E * hB_half +
      E * (deriv x t * Real.exp (φ (t, x t) / 2)) * hΘ_split +
      E * ((1 / 2) * thetaFactor φ (t, x t) * (ρ₂ (x t) / ρ₁ (x t)) * deriv x t) * hE_cancel +
      E * ((1 / 2) * (1 + (ρ₂ (x t) / ρ₁ (x t)) * Real.exp (-φ (t, x t) / 2))) * hΘ_inv +
      E * Real.exp (-φ (t, x t) / 2) * hρ_cancel

/-- **Repaired conservation theorem for `timeDepNonlocalIntegral`**: under the hypotheses of
`hasDerivAt_timeDepNonlocalIntegral` together with the two exact compatibility PDEs
`∂_t (2 ρ₁ / Θ) = 0` and
`∂_x (2 ρ₁ / Θ) + (∂_t ∂_t φ / ∂_t φ) e^{φ/2} + (Θ / 2)(ρ₂ / ρ₁) = 0` on `Ω`,
`timeDepNonlocalIntegral φ ρ₁ ρ₂ x t₀` is constant along every Jacobi solution `x` on open
convex `J`. -/
theorem timeDepNonlocalIntegral_eq_const {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ B : ℝ × ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 φ Ω)
    (hρ₁ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ρ₁ q.2) Ω)
    (hρ₂ : ContinuousOn (fun q : ℝ × ℝ ↦ ρ₂ q.2) Ω)
    (hφt : ∀ p ∈ Ω, partialFst φ p ≠ 0)
    (hΘ : ∀ p ∈ Ω, thetaFactor φ p ≠ 0)
    (hρ₁_ne : ∀ p ∈ Ω, ρ₁ p.2 ≠ 0)
    (hB : ∀ p ∈ Ω, B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2) + ρ₂ p.2)
    (hcompat_t : ∀ p ∈ Ω, partialFst (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) p = 0)
    (hcompat_x : ∀ p ∈ Ω,
      partialSnd (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) p +
        (partialFst (partialFst φ) p / partialFst φ p) * Real.exp (φ p / 2) +
        (thetaFactor φ p / 2) * (ρ₂ p.2 / ρ₁ p.2) = 0)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hsol : IsJacobiSolOn φ B x J) (hmap : ∀ s ∈ J, (s, x s) ∈ Ω)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    timeDepNonlocalIntegral φ ρ₁ ρ₂ x t₀ t₁ = timeDepNonlocalIntegral φ ρ₁ ρ₂ x t₀ t₂ := by
  have hd : ∀ t ∈ J, HasDerivAt (timeDepNonlocalIntegral φ ρ₁ ρ₂ x t₀) 0 t := by
    intro t ht
    have h := hasDerivAt_timeDepNonlocalIntegral hΩ hφ hρ₁ hρ₂ hφt hΘ hρ₁_ne hB hJ hJc
      hsol.1 hmap ht₀ ht
    refine h.congr_deriv ?_
    rw [hsol.2 t ht, hcompat_t (t, x t) (hmap t ht), hcompat_x (t, x t) (hmap t ht)]
    ring
  exact hJ.is_const_of_deriv_eq_zero hJc.isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-- **Local reduction identity**: when the nonlocal integrand equals a pure time derivative
`deriv ψ p.1` for a `C¹` function `ψ` on an open set `I` containing a convex domain `J`,
`timeDepNonlocalIntegral` reduces to `exp(-ψ(t₀) / 2)` times the local expression
`(x'(t) exp(φ(t, x(t)) / 2) + 2 ρ₁(x(t)) / Θ(t, x(t))) * exp(ψ(t) / 2)`. -/
theorem timeDepNonlocalIntegral_eq_local_of_deriv_eq {Ω : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ} {ψ : ℝ → ℝ}
    {I J : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 1 ψ I)
    (hJc : Convex ℝ J) (hJI : J ⊆ I)
    (hψ_eq : ∀ p ∈ Ω,
      thetaFactor φ p * (1 + (ρ₂ p.2 / ρ₁ p.2) * Real.exp (-φ p / 2)) = deriv ψ p.1)
    {x : ℝ → ℝ} (hmap : ∀ s ∈ J, (s, x s) ∈ Ω) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    timeDepNonlocalIntegral φ ρ₁ ρ₂ x t₀ t =
      Real.exp (-ψ t₀ / 2) *
        ((deriv x t * Real.exp (φ (t, x t) / 2) + 2 * ρ₁ (x t) / thetaFactor φ (t, x t)) *
          Real.exp (ψ t / 2)) := by
  have hsubJ : Set.uIcc t₀ t ⊆ J := hJc.ordConnected.uIcc_subset ht₀ ht
  have hcongr :
      (∫ τ in t₀..t,
        thetaFactor φ (τ, x τ) *
          (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2))) =
        ∫ τ in t₀..t, deriv ψ τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ hψ_eq (τ, x τ) (hmap τ (hsubJ hτ))
  rw [timeDepNonlocalIntegral_def, hcongr, intervalIntegral_deriv_eq_sub hI hψ hJc hJI ht₀ ht]
  have hexp : Real.exp ((1 / 2) * (ψ t - ψ t₀)) = Real.exp (-ψ t₀ / 2) * Real.exp (ψ t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  ring

/-- **Conservation of the local first integral**: under the repaired hypotheses of
`timeDepNonlocalIntegral_eq_const` together with the local-reduction condition
`Θ (1 + (ρ₂ / ρ₁) e^{-φ/2}) = ψ'(t)`, the local function
`t ↦ (x'(t) exp(φ(t, x(t)) / 2) + 2 ρ₁(x(t)) / Θ(t, x(t))) * exp(ψ(t) / 2)` is constant on `J`. -/
theorem timeDepLocalIntegral_eq_const {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ B : ℝ × ℝ → ℝ} {ρ₁ ρ₂ ψ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 φ Ω)
    (hρ₁ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ρ₁ q.2) Ω)
    (hρ₂ : ContinuousOn (fun q : ℝ × ℝ ↦ ρ₂ q.2) Ω)
    (hφt : ∀ p ∈ Ω, partialFst φ p ≠ 0)
    (hΘ : ∀ p ∈ Ω, thetaFactor φ p ≠ 0)
    (hρ₁_ne : ∀ p ∈ Ω, ρ₁ p.2 ≠ 0)
    (hB : ∀ p ∈ Ω, B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2) + ρ₂ p.2)
    (hcompat_t : ∀ p ∈ Ω, partialFst (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) p = 0)
    (hcompat_x : ∀ p ∈ Ω,
      partialSnd (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) p +
        (partialFst (partialFst φ) p / partialFst φ p) * Real.exp (φ p / 2) +
        (thetaFactor φ p / 2) * (ρ₂ p.2 / ρ₁ p.2) = 0)
    {I J : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 1 ψ I)
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hJI : J ⊆ I)
    (hψ_eq : ∀ p ∈ Ω,
      thetaFactor φ p * (1 + (ρ₂ p.2 / ρ₁ p.2) * Real.exp (-φ p / 2)) = deriv ψ p.1)
    {x : ℝ → ℝ} (hsol : IsJacobiSolOn φ B x J) (hmap : ∀ s ∈ J, (s, x s) ∈ Ω)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    (deriv x t₁ * Real.exp (φ (t₁, x t₁) / 2) + 2 * ρ₁ (x t₁) / thetaFactor φ (t₁, x t₁)) *
        Real.exp (ψ t₁ / 2) =
      (deriv x t₂ * Real.exp (φ (t₂, x t₂) / 2) + 2 * ρ₁ (x t₂) / thetaFactor φ (t₂, x t₂)) *
        Real.exp (ψ t₂ / 2) := by
  have heq := timeDepNonlocalIntegral_eq_const hΩ hφ hρ₁ hρ₂ hφt hΘ hρ₁_ne hB hcompat_t hcompat_x
    hJ hJc hsol hmap ht₁ ht₁ ht₂
  rw [timeDepNonlocalIntegral_eq_local_of_deriv_eq hI hψ hJc hJI hψ_eq hmap ht₁ ht₁,
    timeDepNonlocalIntegral_eq_local_of_deriv_eq hI hψ hJc hJI hψ_eq hmap ht₁ ht₂] at heq
  exact mul_left_cancel₀ (Real.exp_ne_zero _) heq

/-- **Exact pointwise derivative identity for `timeDepNonlocalIntegralRho2Zero`**: division-free
`ρ₂ = 0` specialization of `hasDerivAt_timeDepNonlocalIntegral` (allowing `ρ₁ = 0`). -/
theorem hasDerivAt_timeDepNonlocalIntegralRho2Zero {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ B : ℝ × ℝ → ℝ} {ρ₁ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 φ Ω)
    (hρ₁ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ρ₁ q.2) Ω)
    (hφt : ∀ p ∈ Ω, partialFst φ p ≠ 0)
    (hΘ : ∀ p ∈ Ω, thetaFactor φ p ≠ 0)
    (hB : ∀ p ∈ Ω, B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2))
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J) (hx : ContDiffOn ℝ 2 x J)
    (hmap : ∀ s ∈ J, (s, x s) ∈ Ω) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivAt (timeDepNonlocalIntegralRho2Zero φ ρ₁ x t₀)
      (Real.exp ((1 / 2) * ∫ τ in t₀..t, thetaFactor φ (τ, x τ)) *
        (jacobiResidual φ B x t * Real.exp (φ (t, x t) / 2) +
          partialFst (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) (t, x t) +
          (partialSnd (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) (t, x t) +
            (partialFst (partialFst φ) (t, x t) / partialFst φ (t, x t)) *
              Real.exp (φ (t, x t) / 2)) * deriv x t)) t := by
  have hφ1 : ContDiffOn ℝ 1 φ Ω := hφ.of_le (by norm_num)
  have hΘ_cd : ContDiffOn ℝ 1 (thetaFactor φ) Ω := contDiffOn_thetaFactor hΩ hφ hφt
  have hquot_cd : ContDiffOn ℝ 1 (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) Ω :=
    (contDiffOn_const.mul hρ₁).div hΘ_cd hΘ
  have hint_cont : ContinuousOn (fun τ : ℝ ↦ thetaFactor φ (τ, x τ)) J :=
    hΘ_cd.continuousOn.comp (continuous_id.continuousOn.prodMk hx.continuousOn) hmap
  have hint_d : HasDerivAt (fun s : ℝ ↦ ∫ τ in t₀..s, thetaFactor φ (τ, x τ))
      (thetaFactor φ (t, x t)) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hint_cont.mono (hJc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (hint_cont.stronglyMeasurableAtFilter hJ t ht) (hint_cont.continuousAt (hJ.mem_nhds ht))
  have hx_at : ContDiffAt ℝ 2 x t := hx.contDiffAt (hJ.mem_nhds ht)
  have hx1 : HasDerivAt x (deriv x t) t := (hx_at.differentiableAt two_ne_zero).hasDerivAt
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx_at.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have htot :=
    ((hx2.fun_mul ((hasDerivAt_comp_graph_real hΩ hφ1 (hmap t ht) hx1).div_const 2).exp).fun_add
      (hasDerivAt_comp_graph_real hΩ hquot_cd (hmap t ht) hx1)).fun_mul
      ((hint_d.const_mul (1 / 2)).exp)
  have hfun : (fun s ↦
      (deriv x s * Real.exp (φ (s, x s) / 2) + 2 * ρ₁ (x s) / thetaFactor φ (s, x s)) *
        Real.exp ((1 / 2) * ∫ τ in t₀..s, thetaFactor φ (τ, x τ))) =
      timeDepNonlocalIntegralRho2Zero φ ρ₁ x t₀ :=
    funext fun s ↦ (timeDepNonlocalIntegralRho2Zero_def φ ρ₁ x t₀ s).symm
  rw [hfun] at htot
  refine htot.congr_deriv ?_
  have hpt : (t, x t) ∈ Ω := hmap t ht
  have hB_half : B (t, x t) * Real.exp (φ (t, x t) / 2) = ρ₁ (x t) := by
    have h1 := congrArg (· * Real.exp (-φ (t, x t) / 2)) (hB (t, x t) hpt)
    rw [mul_assoc, ← Real.exp_add, show φ (t, x t) + -φ (t, x t) / 2 = φ (t, x t) / 2 by ring,
      mul_assoc, ← Real.exp_add, show φ (t, x t) / 2 + -φ (t, x t) / 2 = 0 by ring,
      Real.exp_zero, mul_one] at h1
    exact h1
  have hΘ_split : (1 / 2) * thetaFactor φ (t, x t) - (1 / 2) * partialFst φ (t, x t) =
      partialFst (partialFst φ) (t, x t) / partialFst φ (t, x t) := by
    rw [thetaFactor_def]; field_simp [hφt (t, x t) hpt]; ring
  have hΘ_inv : thetaFactor φ (t, x t) * (2 * ρ₁ (x t) / thetaFactor φ (t, x t)) =
      2 * ρ₁ (x t) := mul_div_cancel₀ _ (hΘ (t, x t) hpt)
  set E := Real.exp ((1 / 2) * ∫ τ in t₀..t, thetaFactor φ (τ, x τ))
  rw [jacobiResidual_def]
  linear_combination
    -E * hB_half + E * (deriv x t * Real.exp (φ (t, x t) / 2)) * hΘ_split +
      (1 / 2) * E * hΘ_inv

/-- **Conservation theorem for `timeDepNonlocalIntegralRho2Zero`**: when `B e^φ = ρ₁ e^{φ/2}`
and the compatibility conditions `∂_t (2 ρ₁ / Θ) = 0` and
`∂_x (2 ρ₁ / Θ) + (∂_t ∂_t φ / ∂_t φ) e^{φ/2} = 0` hold on `Ω` (allowing `ρ₁ = 0`),
`timeDepNonlocalIntegralRho2Zero φ ρ₁ x t₀` is constant along every Jacobi solution `x` on open
convex `J`. -/
theorem timeDepNonlocalIntegralRho2Zero_eq_const {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ B : ℝ × ℝ → ℝ} {ρ₁ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 φ Ω)
    (hρ₁ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ρ₁ q.2) Ω)
    (hφt : ∀ p ∈ Ω, partialFst φ p ≠ 0)
    (hΘ : ∀ p ∈ Ω, thetaFactor φ p ≠ 0)
    (hB : ∀ p ∈ Ω, B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2))
    (hcompat_t : ∀ p ∈ Ω, partialFst (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) p = 0)
    (hcompat_x : ∀ p ∈ Ω,
      partialSnd (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) p +
        (partialFst (partialFst φ) p / partialFst φ p) * Real.exp (φ p / 2) = 0)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hsol : IsJacobiSolOn φ B x J) (hmap : ∀ s ∈ J, (s, x s) ∈ Ω)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    timeDepNonlocalIntegralRho2Zero φ ρ₁ x t₀ t₁ =
      timeDepNonlocalIntegralRho2Zero φ ρ₁ x t₀ t₂ := by
  have hd : ∀ t ∈ J, HasDerivAt (timeDepNonlocalIntegralRho2Zero φ ρ₁ x t₀) 0 t := by
    intro t ht
    have h := hasDerivAt_timeDepNonlocalIntegralRho2Zero hΩ hφ hρ₁ hφt hΘ hB hJ hJc
      hsol.1 hmap ht₀ ht
    refine h.congr_deriv ?_
    rw [hsol.2 t ht, hcompat_t (t, x t) (hmap t ht), hcompat_x (t, x t) (hmap t ht)]
    ring
  exact hJ.is_const_of_deriv_eq_zero hJc.isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-- **Local reduction identity for `timeDepNonlocalIntegralRho2Zero`**: when `Θ(p) = ψ'(p.1)`
on `Ω`, `timeDepNonlocalIntegralRho2Zero` reduces to `exp(-ψ(t₀) / 2)` times the local
expression. -/
theorem timeDepNonlocalIntegralRho2Zero_eq_local_of_deriv_eq {Ω : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → ℝ} {ρ₁ ψ : ℝ → ℝ}
    {I J : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 1 ψ I)
    (hJc : Convex ℝ J) (hJI : J ⊆ I)
    (hψ_eq : ∀ p ∈ Ω, thetaFactor φ p = deriv ψ p.1)
    {x : ℝ → ℝ} (hmap : ∀ s ∈ J, (s, x s) ∈ Ω) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    timeDepNonlocalIntegralRho2Zero φ ρ₁ x t₀ t =
      Real.exp (-ψ t₀ / 2) *
        ((deriv x t * Real.exp (φ (t, x t) / 2) + 2 * ρ₁ (x t) / thetaFactor φ (t, x t)) *
          Real.exp (ψ t / 2)) := by
  have hsubJ : Set.uIcc t₀ t ⊆ J := hJc.ordConnected.uIcc_subset ht₀ ht
  have hcongr : (∫ τ in t₀..t, thetaFactor φ (τ, x τ)) = ∫ τ in t₀..t, deriv ψ τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ hψ_eq (τ, x τ) (hmap τ (hsubJ hτ))
  rw [timeDepNonlocalIntegralRho2Zero_def, hcongr,
    intervalIntegral_deriv_eq_sub hI hψ hJc hJI ht₀ ht]
  have hexp : Real.exp ((1 / 2) * (ψ t - ψ t₀)) = Real.exp (-ψ t₀ / 2) * Real.exp (ψ t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  ring

/-- **Conservation of the local first integral for `ρ₂ = 0`**: division-free specialization of
`timeDepLocalIntegral_eq_const` without `ρ₂ / ρ₁` division. -/
theorem timeDepLocalIntegralRho2Zero_eq_const {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ B : ℝ × ℝ → ℝ} {ρ₁ ψ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 3 φ Ω)
    (hρ₁ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ρ₁ q.2) Ω)
    (hφt : ∀ p ∈ Ω, partialFst φ p ≠ 0)
    (hΘ : ∀ p ∈ Ω, thetaFactor φ p ≠ 0)
    (hB : ∀ p ∈ Ω, B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2))
    (hcompat_t : ∀ p ∈ Ω, partialFst (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) p = 0)
    (hcompat_x : ∀ p ∈ Ω,
      partialSnd (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) p +
        (partialFst (partialFst φ) p / partialFst φ p) * Real.exp (φ p / 2) = 0)
    {I J : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 1 ψ I)
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hJI : J ⊆ I)
    (hψ_eq : ∀ p ∈ Ω, thetaFactor φ p = deriv ψ p.1)
    {x : ℝ → ℝ} (hsol : IsJacobiSolOn φ B x J) (hmap : ∀ s ∈ J, (s, x s) ∈ Ω)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    (deriv x t₁ * Real.exp (φ (t₁, x t₁) / 2) + 2 * ρ₁ (x t₁) / thetaFactor φ (t₁, x t₁)) *
        Real.exp (ψ t₁ / 2) =
      (deriv x t₂ * Real.exp (φ (t₂, x t₂) / 2) + 2 * ρ₁ (x t₂) / thetaFactor φ (t₂, x t₂)) *
        Real.exp (ψ t₂ / 2) := by
  have heq := timeDepNonlocalIntegralRho2Zero_eq_const hΩ hφ hρ₁ hφt hΘ hB hcompat_t hcompat_x
    hJ hJc hsol hmap ht₁ ht₁ ht₂
  rw [timeDepNonlocalIntegralRho2Zero_eq_local_of_deriv_eq hI hψ hJc hJI hψ_eq hmap ht₁ ht₁,
    timeDepNonlocalIntegralRho2Zero_eq_local_of_deriv_eq hI hψ hJc hJI hψ_eq hmap ht₁ ht₂] at heq
  exact mul_left_cancel₀ (Real.exp_ne_zero _) heq

end TimeDependentIntegral

/-! ### 3. Application: Non-Autonomous Jacobi Equation -/

section NonautonomousJacobiApp

/-- Pointwise residual `x''(t) + (1 / 2) x'(t)² + x'(t) + ϱ exp(-(t + x(t)) / 2)` of the
non-autonomous Jacobi application equation. -/
noncomputable def exFdResidual (ϱ : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t + (1 / 2) * deriv x t ^ 2 + deriv x t + ϱ * Real.exp (-(t + x t) / 2)

/-- Definitional unfolding of `exFdResidual`. -/
theorem exFdResidual_def (ϱ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    exFdResidual ϱ x t =
      deriv (deriv x) t + (1 / 2) * deriv x t ^ 2 + deriv x t +
        ϱ * Real.exp (-(t + x t) / 2) := rfl

/-- Predicate stating that `x : ℝ → ℝ` is a `C²` solution of the non-autonomous Jacobi
application equation with parameter `ϱ` on `J : Set ℝ`. -/
def IsExFdSolOn (ϱ : ℝ) (x : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 x J ∧ ∀ t ∈ J, exFdResidual ϱ x t = 0

/-- Characterizes `IsExFdSolOn` in terms of `C²` regularity and pointwise vanishing of
`exFdResidual`. -/
@[simp, grind =]
theorem isExFdSolOn_iff (ϱ : ℝ) (x : ℝ → ℝ) (J : Set ℝ) :
    IsExFdSolOn ϱ x J ↔ ContDiffOn ℝ 2 x J ∧ ∀ t ∈ J, exFdResidual ϱ x t = 0 :=
  Iff.rfl

private lemma exFd_phi_derivs (p : ℝ × ℝ) :
    partialFst (fun q : ℝ × ℝ ↦ q.1 + q.2) p = 1 ∧
      partialSnd (fun q : ℝ × ℝ ↦ q.1 + q.2) p = 1 ∧
      partialFst (partialFst (fun q : ℝ × ℝ ↦ q.1 + q.2)) p = 0 ∧
      thetaFactor (fun q : ℝ × ℝ ↦ q.1 + q.2) p = 1 := by
  have hpf : ∀ q : ℝ × ℝ, partialFst (fun r : ℝ × ℝ ↦ r.1 + r.2) q = 1 := fun q ↦ by
    rw [partialFst_def]
    exact ((hasDerivAt_id' q.1).add_const q.2).deriv
  have hps : partialSnd (fun q : ℝ × ℝ ↦ q.1 + q.2) p = 1 := by
    rw [partialSnd_def]
    exact ((hasDerivAt_id' p.2).const_add p.1).deriv
  have hpf2 : partialFst (partialFst (fun q : ℝ × ℝ ↦ q.1 + q.2)) p = 0 := by
    rw [show partialFst (fun q : ℝ × ℝ ↦ q.1 + q.2) = fun _ : ℝ × ℝ ↦ (1 : ℝ) from funext hpf,
      partialFst_const]
  have hth : thetaFactor (fun q : ℝ × ℝ ↦ q.1 + q.2) p = 1 := by
    rw [thetaFactor_def, hpf2, hpf p]
    norm_num
  exact ⟨hpf p, hps, hpf2, hth⟩

/-- Equivalence between `IsExFdSolOn ϱ x J` and `IsJacobiSolOn` with `φ(t, x) = t + x` and
`B(t, x) = ϱ exp(-(t + x) / 2)`. -/
theorem isExFdSolOn_iff_isJacobiSolOn (ϱ : ℝ) (x : ℝ → ℝ) (J : Set ℝ) :
    IsExFdSolOn ϱ x J ↔
      IsJacobiSolOn (fun p : ℝ × ℝ ↦ p.1 + p.2)
        (fun p : ℝ × ℝ ↦ ϱ * Real.exp (-(p.1 + p.2) / 2)) x J := by
  rw [isExFdSolOn_iff, isJacobiSolOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  have hd := exFd_phi_derivs (t, x t)
  rw [exFdResidual_def, jacobiResidual_def, hd.1, hd.2.1]
  simp only [one_mul, mul_one]

/-- First local integral `I(t) = exp(t / 2) * (x'(t) exp((t + x(t)) / 2) + 2 ϱ)` for the
non-autonomous Jacobi application equation. -/
noncomputable def exFdFirstIntegralI (ϱ : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (t / 2) * (deriv x t * Real.exp ((t + x t) / 2) + 2 * ϱ)

/-- Definitional unfolding of `exFdFirstIntegralI`. -/
theorem exFdFirstIntegralI_def (ϱ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    exFdFirstIntegralI ϱ x t =
      Real.exp (t / 2) * (deriv x t * Real.exp ((t + x t) / 2) + 2 * ϱ) := rfl

/-- **Exact pointwise derivative of `exFdFirstIntegralI`**: along any `C²` curve `x` on open `J`,
the derivative of `exFdFirstIntegralI ϱ x` at `t ∈ J` is
`exp(t + x(t) / 2) * exFdResidual ϱ x t`. -/
theorem hasDerivAt_exFdFirstIntegralI {ϱ : ℝ} {x : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hx : ContDiffOn ℝ 2 x J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (exFdFirstIntegralI ϱ x)
      (Real.exp (t + x t / 2) * exFdResidual ϱ x t) t := by
  have hx_at : ContDiffAt ℝ 2 x t := hx.contDiffAt (hJ.mem_nhds ht)
  have hx1 : HasDerivAt x (deriv x t) t := (hx_at.differentiableAt two_ne_zero).hasDerivAt
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx_at.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hd_e1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2)) ((1 / 2) * Real.exp (t / 2)) t := by
    convert ((hasDerivAt_id' t).div_const 2).exp using 1
    ring
  have hd_e2 : HasDerivAt (fun s : ℝ ↦ Real.exp ((s + x s) / 2))
      (Real.exp ((t + x t) / 2) * ((1 + deriv x t) / 2)) t :=
    (((hasDerivAt_id' t).fun_add hx1).div_const 2).exp
  have hd_in : HasDerivAt (fun s : ℝ ↦ deriv x s * Real.exp ((s + x s) / 2) + 2 * ϱ)
      (deriv (deriv x) t * Real.exp ((t + x t) / 2) +
        deriv x t * (Real.exp ((t + x t) / 2) * ((1 + deriv x t) / 2))) t :=
    (hx2.fun_mul hd_e2).add_const (2 * ϱ)
  have hfun : (fun s : ℝ ↦ Real.exp (s / 2) * (deriv x s * Real.exp ((s + x s) / 2) + 2 * ϱ)) =
      exFdFirstIntegralI ϱ x :=
    funext fun s ↦ (exFdFirstIntegralI_def ϱ x s).symm
  have hprod := hd_e1.fun_mul hd_in
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  have he_comb : Real.exp (t / 2) * Real.exp ((t + x t) / 2) = Real.exp (t + x t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have he_cancel : Real.exp (t + x t / 2) * Real.exp (-(t + x t) / 2) = Real.exp (t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [exFdResidual_def]
  linear_combination
    (deriv (deriv x) t + (1 / 2) * deriv x t ^ 2 + deriv x t) * he_comb - ϱ * he_cancel

/-- **Conservation of `exFdFirstIntegralI`**: for every real `ϱ` (including `ϱ = 0`), along any
solution `x` of `IsExFdSolOn ϱ x J` on open convex `J`, `exFdFirstIntegralI ϱ x` is constant on
`J`, derived directly from `timeDepLocalIntegralRho2Zero_eq_const` with `φ(t, x) = t + x`,
`ρ₁ = ϱ`, and `ψ(t) = t`. -/
theorem exFdFirstIntegralI_eq_const {ϱ : ℝ} {x : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hsol : IsExFdSolOn ϱ x J)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    exFdFirstIntegralI ϱ x t₁ = exFdFirstIntegralI ϱ x t₂ := by
  let φ : ℝ × ℝ → ℝ := fun q ↦ q.1 + q.2
  let B : ℝ × ℝ → ℝ := fun q ↦ ϱ * Real.exp (-(q.1 + q.2) / 2)
  let ρ₁ : ℝ → ℝ := fun _ ↦ ϱ
  let ψ : ℝ → ℝ := id
  have hjac : IsJacobiSolOn φ B x J := (isExFdSolOn_iff_isJacobiSolOn ϱ x J).mp hsol
  have hφ_cd : ContDiffOn ℝ 3 φ univ := (contDiff_fst.add contDiff_snd).contDiffOn
  have hquot_eq : (fun q : ℝ × ℝ ↦ 2 * ρ₁ q.2 / thetaFactor φ q) = fun _ ↦ 2 * ϱ := by
    ext q; rw [(exFd_phi_derivs q).2.2.2, div_one]
  have hloc := timeDepLocalIntegralRho2Zero_eq_const (Ω := univ) isOpen_univ (φ := φ) (B := B)
    (ρ₁ := ρ₁) (ψ := ψ) hφ_cd contDiffOn_const
    (fun p _ ↦ by rw [(exFd_phi_derivs p).1]; norm_num)
    (fun p _ ↦ by rw [(exFd_phi_derivs p).2.2.2]; norm_num)
    (fun p _ ↦ by
      dsimp only [φ, B, ρ₁]
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    (fun p _ ↦ by rw [hquot_eq, partialFst_const])
    (fun p _ ↦ by
      have hd := exFd_phi_derivs p
      rw [hquot_eq, partialSnd_const, hd.2.2.1, zero_div, zero_mul, add_zero])
    isOpen_univ contDiffOn_id hJ hJc (subset_univ J)
    (fun p _ ↦ by rw [(exFd_phi_derivs p).2.2.2, (hasDerivAt_id p.1).deriv])
    hjac (fun _ _ ↦ mem_univ _) ht₁ ht₂
  rw [exFdFirstIntegralI_def, exFdFirstIntegralI_def]
  rw [(exFd_phi_derivs (t₁, x t₁)).2.2.2, (exFd_phi_derivs (t₂, x t₂)).2.2.2, div_one] at hloc
  dsimp only [φ, ρ₁, ψ, id] at hloc
  linarith

/-- Companion local first integral
`J(t) = 2 exp(x(t) / 2) + I_tilde exp(-t) - 4 ϱ exp(-t / 2)` for the non-autonomous Jacobi
application equation. -/
noncomputable def exFdFirstIntegralJ (ϱ I_tilde : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * Real.exp (x t / 2) + I_tilde * Real.exp (-t) - 4 * ϱ * Real.exp (-t / 2)

/-- Definitional unfolding of `exFdFirstIntegralJ`. -/
theorem exFdFirstIntegralJ_def (ϱ I_tilde : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    exFdFirstIntegralJ ϱ I_tilde x t =
      2 * Real.exp (x t / 2) + I_tilde * Real.exp (-t) - 4 * ϱ * Real.exp (-t / 2) := rfl

/-- **Exact pointwise derivative of `exFdFirstIntegralJ`**: along any `C¹` curve `x` on open `J`,
the derivative of `exFdFirstIntegralJ ϱ I_tilde x` at `t ∈ J` equals
`exp(-t) * (exFdFirstIntegralI ϱ x t - I_tilde)`. -/
theorem hasDerivAt_exFdFirstIntegralJ {ϱ I_tilde : ℝ} {x : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hx : ContDiffOn ℝ 1 x J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (exFdFirstIntegralJ ϱ I_tilde x)
      (Real.exp (-t) * (exFdFirstIntegralI ϱ x t - I_tilde)) t := by
  have hx1 : HasDerivAt x (deriv x t) t :=
    ((hx.contDiffAt (hJ.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (x s / 2))
      (deriv x t * Real.exp (x t / 2)) t := by
    convert ((hx1.div_const 2).exp.const_mul 2) using 1
    ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ I_tilde * Real.exp (-s)) (-I_tilde * Real.exp (-t)) t := by
    convert (((hasDerivAt_id' t).fun_neg).exp.const_mul I_tilde) using 1
    ring
  have hd3 : HasDerivAt (fun s : ℝ ↦ 4 * ϱ * Real.exp (-s / 2))
      (-2 * ϱ * Real.exp (-t / 2)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t := by
      convert ((hasDerivAt_id' t).fun_neg.div_const 2) using 1
      ring
    convert (hlin.exp.const_mul (4 * ϱ)) using 1
    ring
  have hfun : (fun s : ℝ ↦
        2 * Real.exp (x s / 2) + I_tilde * Real.exp (-s) - 4 * ϱ * Real.exp (-s / 2)) =
      exFdFirstIntegralJ ϱ I_tilde x :=
    funext fun s ↦ (exFdFirstIntegralJ_def ϱ I_tilde x s).symm
  have htot := (hd1.fun_add hd2).fun_sub hd3
  rw [hfun] at htot
  refine htot.congr_deriv ?_
  have he1 : Real.exp (-t) * (Real.exp (t / 2) * Real.exp ((t + x t) / 2)) =
      Real.exp (x t / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-t) * Real.exp (t / 2) = Real.exp (-t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [exFdFirstIntegralI_def]
  linear_combination -deriv x t * he1 - 2 * ϱ * he2

/-- **Conservation of `exFdFirstIntegralJ`**: along any solution `x` of `IsExFdSolOn ϱ x J` on
open convex `J` with `I_tilde := exFdFirstIntegralI ϱ x t₀`, `exFdFirstIntegralJ ϱ I_tilde x`
is constant on `J`. -/
theorem exFdFirstIntegralJ_eq_const {ϱ : ℝ} {x : ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) (hJc : Convex ℝ J) (hsol : IsExFdSolOn ϱ x J)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    let I_tilde := exFdFirstIntegralI ϱ x t₀
    exFdFirstIntegralJ ϱ I_tilde x t₁ = exFdFirstIntegralJ ϱ I_tilde x t₂ := by
  intro I_tilde
  have hd : ∀ t ∈ J, HasDerivAt (exFdFirstIntegralJ ϱ I_tilde x) 0 t := by
    intro t ht
    have h := hasDerivAt_exFdFirstIntegralJ (ϱ := ϱ) (I_tilde := I_tilde)
      hJ (hsol.1.of_le one_le_two) ht
    have hIeq : exFdFirstIntegralI ϱ x t = I_tilde :=
      exFdFirstIntegralI_eq_const hJ hJc hsol ht ht₀
    rwa [hIeq, sub_self, mul_zero] at h
  exact hJ.is_const_of_deriv_eq_zero hJc.isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-- Explicit two-parameter solution family
`x(t) = 2 log(2 ϱ exp(-t / 2) - (1 / 2) I_tilde exp(-t) + (1 / 2) J_tilde)` for the
non-autonomous Jacobi application equation. -/
noncomputable def exFdExplicitSol (ϱ I_tilde J_tilde t : ℝ) : ℝ :=
  2 * Real.log (2 * ϱ * Real.exp (-t / 2) - (1 / 2) * I_tilde * Real.exp (-t) + (1 / 2) * J_tilde)

/-- Definitional unfolding of `exFdExplicitSol`. -/
theorem exFdExplicitSol_def (ϱ I_tilde J_tilde t : ℝ) :
    exFdExplicitSol ϱ I_tilde J_tilde t =
      2 * Real.log
        (2 * ϱ * Real.exp (-t / 2) - (1 / 2) * I_tilde * Real.exp (-t) + (1 / 2) * J_tilde) := rfl

/-- **Verification of the explicit two-parameter solution**: on any open domain `J` where the
logarithm argument `g(t) = 2 ϱ exp(-t / 2) - (1 / 2) I_tilde exp(-t) + (1 / 2) J_tilde` is
strictly positive, `exFdExplicitSol ϱ I_tilde J_tilde` satisfies `IsExFdSolOn ϱ _ J` and attains
constant first integrals `exFdFirstIntegralI = I_tilde` and `exFdFirstIntegralJ = J_tilde` on
`J`. -/
theorem isExFdSolOn_exFdExplicitSol {ϱ I_tilde J_tilde : ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hg_pos : ∀ t ∈ J,
      0 < 2 * ϱ * Real.exp (-t / 2) - (1 / 2) * I_tilde * Real.exp (-t) + (1 / 2) * J_tilde) :
    IsExFdSolOn ϱ (exFdExplicitSol ϱ I_tilde J_tilde) J ∧
      (∀ t ∈ J, exFdFirstIntegralI ϱ (exFdExplicitSol ϱ I_tilde J_tilde) t = I_tilde) ∧
      (∀ t ∈ J, exFdFirstIntegralJ ϱ I_tilde (exFdExplicitSol ϱ I_tilde J_tilde) t = J_tilde) := by
  let g : ℝ → ℝ := fun t ↦
    2 * ϱ * Real.exp (-t / 2) - (1 / 2) * I_tilde * Real.exp (-t) + (1 / 2) * J_tilde
  have hg_cd : ContDiffOn ℝ 2 g J :=
    (((contDiff_const.mul ((contDiff_id.neg.div_const 2).exp)).sub
      (contDiff_const.mul contDiff_id.neg.exp)).add contDiff_const).contDiffOn
  have hx_cd : ContDiffOn ℝ 2 (exFdExplicitSol ϱ I_tilde J_tilde) J := by
    have hfun : exFdExplicitSol ϱ I_tilde J_tilde = fun t ↦ 2 * Real.log (g t) := by
      ext t; exact exFdExplicitSol_def ϱ I_tilde J_tilde t
    rw [hfun]
    exact contDiffOn_const.mul (hg_cd.log fun t ht ↦ ne_of_gt (hg_pos t ht))
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (-ϱ * Real.exp (-t / 2) + (1 / 2) * I_tilde * Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * ϱ * Real.exp (-s / 2)) (-ϱ * Real.exp (-t / 2)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t := by
        convert ((hasDerivAt_id' t).fun_neg.div_const 2) using 1
        ring
      convert (hlin.exp.const_mul (2 * ϱ)) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2) * I_tilde * Real.exp (-s))
        (-(1 / 2) * I_tilde * Real.exp (-t)) t := by
      convert (((hasDerivAt_id' t).fun_neg).exp.const_mul ((1 / 2) * I_tilde)) using 1
      ring
    convert (h1.fun_sub h2).add_const ((1 / 2) * J_tilde) using 1
    ring
  have hx_exp : ∀ t ∈ J, Real.exp (exFdExplicitSol ϱ I_tilde J_tilde t / 2) = g t := fun t ht ↦ by
    rw [exFdExplicitSol_def, show 2 * Real.log (g t) / 2 = Real.log (g t) by ring,
      Real.exp_log (hg_pos t ht)]
  have hI_const :
      ∀ t ∈ J, exFdFirstIntegralI ϱ (exFdExplicitSol ϱ I_tilde J_tilde) t = I_tilde := by
    intro t ht
    have hg_ne : g t ≠ 0 := ne_of_gt (hg_pos t ht)
    have hdx : deriv (exFdExplicitSol ϱ I_tilde J_tilde) t =
        2 * (-ϱ * Real.exp (-t / 2) + (1 / 2) * I_tilde * Real.exp (-t)) / g t := by
      have hfun : exFdExplicitSol ϱ I_tilde J_tilde = fun s ↦ 2 * Real.log (g s) := by
        ext s; exact exFdExplicitSol_def ϱ I_tilde J_tilde s
      rw [hfun]
      have hd : HasDerivAt (fun s ↦ 2 * Real.log (g s))
          (2 * (-ϱ * Real.exp (-t / 2) + (1 / 2) * I_tilde * Real.exp (-t)) / g t) t := by
        convert ((hg_deriv t).log hg_ne).const_mul 2 using 1
        ring
      exact hd.deriv
    have hsplit : Real.exp ((t + exFdExplicitSol ϱ I_tilde J_tilde t) / 2) =
        Real.exp (t / 2) * g t := by
      rw [show (t + exFdExplicitSol ϱ I_tilde J_tilde t) / 2 =
        t / 2 + exFdExplicitSol ϱ I_tilde J_tilde t / 2 by ring, Real.exp_add, hx_exp t ht]
    have hcancel_g :
        (2 * (-ϱ * Real.exp (-t / 2) + (1 / 2) * I_tilde * Real.exp (-t)) / g t) *
            (Real.exp (t / 2) * g t) =
          2 * (-ϱ * Real.exp (-t / 2) + (1 / 2) * I_tilde * Real.exp (-t)) *
            Real.exp (t / 2) := by
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hg_ne]
    have he_half : Real.exp (t / 2) * (Real.exp (t / 2) * Real.exp (-t / 2)) =
        Real.exp (t / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he_full : Real.exp (t / 2) * (Real.exp (t / 2) * Real.exp (-t)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show t / 2 + (t / 2 + -t) = 0 by ring, Real.exp_zero]
    rw [exFdFirstIntegralI_def, hdx, hsplit, hcancel_g]
    linear_combination -2 * ϱ * he_half + I_tilde * he_full
  have hJ_const : ∀ t ∈ J,
      exFdFirstIntegralJ ϱ I_tilde (exFdExplicitSol ϱ I_tilde J_tilde) t = J_tilde := by
    intro t ht
    rw [exFdFirstIntegralJ_def, hx_exp t ht]
    dsimp only [g]
    ring
  have hsol : IsExFdSolOn ϱ (exFdExplicitSol ϱ I_tilde J_tilde) J := by
    refine ⟨hx_cd, fun t ht ↦ ?_⟩
    have hd1 := hasDerivAt_exFdFirstIntegralI (ϱ := ϱ) hJ hx_cd ht
    have hev : exFdFirstIntegralI ϱ (exFdExplicitSol ϱ I_tilde J_tilde) =ᶠ[𝓝 t]
        fun _ ↦ I_tilde := by
      filter_upwards [hJ.mem_nhds ht] with s hs
      exact hI_const s hs
    have hd0 : HasDerivAt (exFdFirstIntegralI ϱ (exFdExplicitSol ϱ I_tilde J_tilde)) 0 t :=
      (hasDerivAt_const t I_tilde).congr_of_eventuallyEq hev
    have hzero := hd1.unique hd0
    exact (mul_eq_zero.mp hzero).resolve_left (Real.exp_ne_zero _)
  exact ⟨hsol, hI_const, hJ_const⟩

end NonautonomousJacobiApp

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Global non-vacuity witness for `isExFdSolOn_exFdExplicitSol`: for `ϱ = 1`, `I_tilde = 0`, and
`J_tilde = 2`, the explicit solution `x(t) = 2 log(2 exp(-t / 2) + 1)` is globally defined and
solves the non-autonomous Jacobi application equation on all of `ℝ` with `I = 0` and `J = 2`. -/
theorem exFdExplicitSol_witness :
    IsExFdSolOn 1 (exFdExplicitSol 1 0 2) univ ∧
      (∀ t : ℝ, exFdFirstIntegralI 1 (exFdExplicitSol 1 0 2) t = 0) ∧
      (∀ t : ℝ, exFdFirstIntegralJ 1 0 (exFdExplicitSol 1 0 2) t = 2) := by
  have hpos : ∀ t ∈ (univ : Set ℝ),
      0 < 2 * (1 : ℝ) * Real.exp (-t / 2) - (1 / 2) * (0 : ℝ) * Real.exp (-t) +
        (1 / 2) * (2 : ℝ) := fun t _ ↦ by
    have he := Real.exp_pos (-t / 2)
    linarith
  have h := isExFdSolOn_exFdExplicitSol isOpen_univ hpos
  exact ⟨h.1, fun t ↦ h.2.1 t (mem_univ t), fun t ↦ h.2.2 t (mem_univ t)⟩

/-- **Non-vacuity witnesses for `timeDepNonlocalIntegral_eq_const`**: verifies both (1) the
non-autonomous Jacobi application (`φ(t, x) = t + x`, `ϱ = 1`) on `ℝ` and (2) a genuinely
curved time-dependent example with `∂_t ∂_t φ ≠ 0`, `ρ₁ ≠ 0`, and `ρ₁' ≠ 0`
(`φ(t, x) = 2 log(1 - 2 exp(-t / 4))`, `ρ₁(y) = -y / 16`, `ρ₂ = 0`, `x(t) = exp(t / 4) + 2` on
`Ioi (4 log 2) × Ioi 0`), where every hypothesis of `timeDepNonlocalIntegral_eq_const` holds
simultaneously. -/
theorem timeDepNonlocalIntegral_nonvacuity_witness :
    (let φ₁ : ℝ × ℝ → ℝ := fun q ↦ q.1 + q.2
     let B₁ : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-(q.1 + q.2) / 2)
     let x₁ : ℝ → ℝ := exFdExplicitSol 1 0 2
     IsJacobiSolOn φ₁ B₁ x₁ univ ∧
       timeDepNonlocalIntegral φ₁ (fun _ ↦ 1) (fun _ ↦ 0) x₁ 0 0 =
         timeDepNonlocalIntegral φ₁ (fun _ ↦ 1) (fun _ ↦ 0) x₁ 0 1) ∧
    (let J : Set ℝ := Ioi (4 * Real.log 2)
     let Ω : Set (ℝ × ℝ) := J ×ˢ Ioi (0 : ℝ)
     let φ : ℝ × ℝ → ℝ := fun q ↦ 2 * Real.log (1 - 2 * Real.exp (-q.1 / 4))
     let B : ℝ × ℝ → ℝ := fun q ↦ (-q.2 / 16) / (1 - 2 * Real.exp (-q.1 / 4))
     let ρ₁ : ℝ → ℝ := fun y ↦ -y / 16
     let ρ₂ : ℝ → ℝ := fun _ ↦ 0
     let x : ℝ → ℝ := fun t ↦ Real.exp (t / 4) + 2
     IsJacobiSolOn φ B x J ∧
       (∀ p ∈ Ω, partialFst (partialFst φ) p ≠ 0 ∧ deriv ρ₁ p.2 ≠ 0) ∧
       timeDepNonlocalIntegral φ ρ₁ ρ₂ x (4 * Real.log 2 + 1) (4 * Real.log 2 + 1) =
         timeDepNonlocalIntegral φ ρ₁ ρ₂ x (4 * Real.log 2 + 1) (4 * Real.log 2 + 5)) := by
  refine ⟨?_, ?_⟩
  · intro φ₁ B₁ x₁
    have hjac1 : IsJacobiSolOn φ₁ B₁ x₁ univ := by
      simpa only [one_mul] using
        (isExFdSolOn_iff_isJacobiSolOn 1 x₁ univ).mp exFdExplicitSol_witness.1
    have hquot_eq : (fun q : ℝ × ℝ ↦ 2 * (1 : ℝ) / thetaFactor φ₁ q) = fun _ ↦ (2 : ℝ) := by
      ext q; rw [(exFd_phi_derivs q).2.2.2]; norm_num
    refine ⟨hjac1, timeDepNonlocalIntegral_eq_const isOpen_univ
      (contDiff_fst.add contDiff_snd).contDiffOn contDiffOn_const continuousOn_const
      (fun p _ ↦ by rw [(exFd_phi_derivs p).1]; norm_num)
      (fun p _ ↦ by rw [(exFd_phi_derivs p).2.2.2]; norm_num)
      (fun _ _ ↦ one_ne_zero)
      (fun p _ ↦ by dsimp only [φ₁, B₁]; rw [add_zero, one_mul, ← Real.exp_add]; congr 1; ring)
      (fun p _ ↦ by rw [hquot_eq, partialFst_const])
      (fun p _ ↦ by
        have hd := exFd_phi_derivs p
        rw [hquot_eq, partialSnd_const, hd.2.2.1, hd.1]; simp)
      isOpen_univ convex_univ hjac1 (fun _ _ ↦ mem_univ _) (mem_univ 0) (mem_univ 0)
      (mem_univ 1)⟩
  · intro J Ω φ B ρ₁ ρ₂ x
    have hΩ : IsOpen Ω := isOpen_Ioi.prod isOpen_Ioi
    have hdx : deriv x = fun t : ℝ ↦ (1 / 4) * Real.exp (t / 4) := funext fun t ↦
      (by convert (((hasDerivAt_id' t).div_const 4).exp.add_const 2) using 1; ring :
        HasDerivAt (fun s : ℝ ↦ Real.exp (s / 4) + 2) ((1 / 4) * Real.exp (t / 4)) t).deriv
    have hddx : deriv (deriv x) = fun t : ℝ ↦ (1 / 16) * Real.exp (t / 4) := by
      rw [hdx]; exact funext fun t ↦
        (by convert (((hasDerivAt_id' t).div_const 4).exp.const_mul (1 / 4)) using 1; ring :
          HasDerivAt (fun s : ℝ ↦ (1 / 4) * Real.exp (s / 4))
            ((1 / 16) * Real.exp (t / 4)) t).deriv
    have hjac : IsJacobiSolOn φ B x J := by
      refine ⟨(((contDiff_id.div_const 4).exp).add contDiff_const).contDiffOn, fun t ht ↦ ?_⟩
      have hdt := expQuad_phi_derivs (p := (t, x t)) ht
      set e : ℝ := Real.exp (-t / 4); set u : ℝ := 1 - 2 * e
      have hu_ne : u ≠ 0 := ne_of_gt (expQuad_pos ht)
      have he_cancel : Real.exp (t / 4) * e = 1 := by
        dsimp only [e]; rw [← Real.exp_add, show t / 4 + -t / 4 = 0 by ring, Real.exp_zero]
      rw [jacobiResidual_def, hddx, hdx, hdt.1, hdt.2.1]
      dsimp only [B, x]
      change (1 / 16) * Real.exp (t / 4) + (1 / 2) * 0 * ((1 / 4) * Real.exp (t / 4)) ^ 2 +
        (e / u) * ((1 / 4) * Real.exp (t / 4)) + (-(Real.exp (t / 4) + 2) / 16) / u = 0
      have hnum : (1 / 16) * Real.exp (t / 4) * u + e * ((1 / 4) * Real.exp (t / 4)) +
          -(Real.exp (t / 4) + 2) / 16 = 0 := by
        dsimp only [u]; linear_combination (1 / 8 : ℝ) * he_cancel
      rw [show (1 / 16) * Real.exp (t / 4) + (1 / 2) * 0 * ((1 / 4) * Real.exp (t / 4)) ^ 2 +
          (e / u) * ((1 / 4) * Real.exp (t / 4)) + (-(Real.exp (t / 4) + 2) / 16) / u =
          ((1 / 16) * Real.exp (t / 4) * u + e * ((1 / 4) * Real.exp (t / 4)) +
            -(Real.exp (t / 4) + 2) / 16) / u by field_simp [hu_ne]; ring,
        hnum, zero_div]
    have hquot_eq : EqOn (fun q ↦ 2 * ρ₁ q.2 / thetaFactor φ q) (fun q ↦ q.2 / 4) Ω :=
      fun q hq ↦ by dsimp only [ρ₁]; rw [(expQuad_phi_derivs hq.1).2.2.2.1]; ring
    have hnondeg : ∀ p ∈ Ω, partialFst (partialFst φ) p ≠ 0 ∧ deriv ρ₁ p.2 ≠ 0 := by
      intro p hp
      have hdρ₁ : deriv ρ₁ p.2 = -(1 / 16) :=
        (by convert ((hasDerivAt_id' p.2).fun_neg.div_const 16) using 1; ring :
          HasDerivAt (fun s : ℝ ↦ -s / 16) (-(1 / 16)) p.2).deriv
      refine ⟨?_, by rw [hdρ₁]; norm_num⟩
      rw [(expQuad_phi_derivs hp.1).2.2.1]
      exact div_ne_zero (mul_ne_zero (by norm_num) (Real.exp_ne_zero _))
        (pow_ne_zero 2 (ne_of_gt (expQuad_pos hp.1)))
    have ht₁ : 4 * Real.log 2 + 1 ∈ J := Set.mem_Ioi.mpr (by linarith)
    have ht₂ : 4 * Real.log 2 + 5 ∈ J := Set.mem_Ioi.mpr (by linarith)
    have hconst := timeDepNonlocalIntegral_eq_const hΩ (φ := φ) (B := B) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
      (contDiffOn_expQuad_phi.mono (Set.prod_mono_right (subset_univ _)))
      ((contDiff_snd (E := ℝ) (F := ℝ)).neg.div_const (16 : ℝ)).contDiffOn continuousOn_const
      (fun p hp ↦ by
        rw [(expQuad_phi_derivs hp.1).1]
        exact div_ne_zero (Real.exp_ne_zero _) (ne_of_gt (expQuad_pos hp.1)))
      (fun p hp ↦ by rw [(expQuad_phi_derivs hp.1).2.2.2.1]; norm_num)
      (fun p hp ↦ div_ne_zero (neg_ne_zero.mpr (ne_of_gt hp.2)) (by norm_num))
      (fun p hp ↦ by
        have hdt := expQuad_phi_derivs hp.1
        set u : ℝ := 1 - 2 * Real.exp (-p.1 / 4)
        have hu_ne : u ≠ 0 := ne_of_gt (expQuad_pos hp.1)
        rw [hdt.2.2.2.2.2.2, hdt.2.2.2.2.2.1]
        dsimp only [B, ρ₁, ρ₂]
        change (-p.2 / 16) / u * u ^ 2 = -p.2 / 16 * u + 0
        field_simp [hu_ne]; ring)
      (fun p hp ↦ by
        rw [partialFst_congrOn hΩ hp hquot_eq, partialFst_def]
        exact deriv_const p.1 (p.2 / 4))
      (fun p hp ↦ by
        have hdt := expQuad_phi_derivs hp.1
        set e : ℝ := Real.exp (-p.1 / 4); set u : ℝ := 1 - 2 * e
        have hu_ne : u ≠ 0 := ne_of_gt (expQuad_pos hp.1)
        have he_ne : e ≠ 0 := Real.exp_ne_zero _
        have hps : partialSnd (fun q : ℝ × ℝ ↦ q.2 / 4) p = 1 / 4 := by
          rw [partialSnd_def]; exact ((hasDerivAt_id' p.2).div_const 4).deriv
        rw [partialSnd_congrOn hΩ hp hquot_eq, hps, hdt.1, hdt.2.2.1, hdt.2.2.2.2.2.1]
        dsimp only [ρ₂]; rw [zero_div, mul_zero, add_zero]
        change 1 / 4 + (-(1 / 4) * e / u ^ 2 / (e / u)) * u = 0
        field_simp [hu_ne, he_ne]; ring)
      isOpen_Ioi (convex_Ioi _) hjac
      (fun s hs ↦ ⟨hs, Set.mem_Ioi.mpr (by positivity)⟩) ht₁ ht₁ ht₂
    exact ⟨hjac, hnondeg, hconst⟩

end NonVacuityWitnesses

end Papers.arxiv_2305_00701
