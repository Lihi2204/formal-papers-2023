module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Wilder Lavington, Sharan Vaswani,
   Reza Babanezhad, Mark Schmidt, Nicolas Le Roux, "Target-based Surrogates for Stochastic
   Optimization", arXiv:2302.02607 (v2), https://arxiv.org/abs/2302.02607v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Target-based Surrogates for Stochastic Optimization: Core Definitions

Core definitions, surrogate constructions, algorithmic updates, and Appendix A smoothness lemmas
for `arXiv:2302.02607v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_02607.expect_univ_eq_inv_card_mul`, `expect_univ_le_expect_univ`,
  `expect_univ_nonneg`, `sq_expect_univ_le_expect_univ_sq`: finite uniform expectation identities
  and Cauchy-Schwarz/Jensen bound.
- `Papers.arxiv_2302_02607.compObjective`: composite objective `h(θ) = ℓ(f(θ))`.
- `Papers.arxiv_2302_02607.paramSurrogate`, `paramGDUpdate`: parametric smoothness surrogate and
  parametric gradient descent step.
- `Papers.arxiv_2302_02607.targetSpaceSurrogate`, `targetSurrogate`: deterministic target-space
  and parameter-space smoothness surrogates.
- `Papers.arxiv_2302_02607.innerGDStep`, `innerGDLoop`, `detSurrogateSeq`: inner gradient-descent
  solver and outer trajectory of Algorithm 1.
- `Papers.arxiv_2302_02607.sepCoordLoss`, `sepCoordGrad`, `sepTargetLoss`, `sepTargetGrad`:
  separable finite-sum target losses and gradients on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2302_02607.stochTargetSurrogate`, `stochAuxSurrogate`,
  `finiteSumTargetSurrogate`: stochastic target surrogate `g̃_t^z`, full-norm auxiliary surrogate
  `q̃_t`, and finite-sum deterministic surrogate `g_t^z`.
- `Papers.arxiv_2302_02607.coordProjMatrix`, `coordProjNormSq`: coordinate projection matrix
  `P_t` and induced seminorm squared `‖·‖_{P_t}^2`.
- `Papers.arxiv_2302_02607.projError`, `targetGradNoiseSq`, `funcGapVariance`,
  `surrogateDissimilarity`, `targetOptGapNoise`: projection error `ε_t` and stochastic variance
  quantities `σ^2`, `ζ_t^2`, `σ_z^2`.
- `Papers.arxiv_2302_02607.hasLipschitzGrad_expect`, `norm_grad_sub_sq_le_two_mul_bregman`:
  Appendix A finite-sum smoothness and gradient-norm Bregman inequality.

## Source correspondence

- `Sections/Problem.tex` (`sec:problem`): composite objective and parametric smoothness surrogates.
- `Sections/Deterministic.tex` (`sec:method-deterministic`, `alg:generic`): deterministic target
  smoothness surrogate and Algorithm 1.
- `Sections/Stochastic.tex` (`sec:method-stochastic`): separable finite-sum losses, stochastic
  target surrogate, auxiliary surrogate `q̃_t`, projection error `ε_t`, and variance terms.
- `Appendix/Setup.tex` (`app:definitions`, `eq:individual-smoothness`, `eq:individual-convexity`,
  `eq:strong-convexity`): smoothness, convexity, strong convexity, and gradient-norm bound.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for compiled statement discrepancies
addressed in downstream modules.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_02607

open Filter Set Topology TauCeti
open scoped BigOperators InnerProductSpace

/-! ### Finite uniform expectation bridge lemmas -/

/-- On a finite index type `ι`, real uniform expectation `𝔼 i, φ i` over `Finset.univ` equals
`(Fintype.card ι : ℝ)⁻¹ * ∑ i, φ i`. -/
theorem expect_univ_eq_inv_card_mul {ι : Type*} [Fintype ι] (φ : ι → ℝ) :
    (𝔼 i : ι, φ i) = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, φ i := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← Fintype.card_mul_expect φ, inv_mul_cancel_left₀ hc]

/-- Monotonicity of uniform expectation on a finite type. -/
theorem expect_univ_le_expect_univ {ι : Type*} [Fintype ι] {φ ψ : ι → ℝ} (h : ∀ i, φ i ≤ ψ i) :
    (𝔼 i : ι, φ i) ≤ 𝔼 i : ι, ψ i := by
  rw [expect_univ_eq_inv_card_mul, expect_univ_eq_inv_card_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h i) (by positivity)

/-- Nonnegativity of uniform expectation of a nonnegative function. -/
theorem expect_univ_nonneg {ι : Type*} [Fintype ι] {φ : ι → ℝ} (h : ∀ i, 0 ≤ φ i) :
    0 ≤ 𝔼 i : ι, φ i := by
  rw [expect_univ_eq_inv_card_mul]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ h i)

/-- Cauchy-Schwarz / Jensen inequality `(𝔼 i, φ i) ^ 2 ≤ 𝔼 i, (φ i) ^ 2` on a nonempty finite
sample space. -/
theorem sq_expect_univ_le_expect_univ_sq {ι : Type*} [Fintype ι] [Nonempty ι] (φ : ι → ℝ) :
    (𝔼 i : ι, φ i) ^ 2 ≤ 𝔼 i : ι, (φ i) ^ 2 := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [expect_univ_eq_inv_card_mul, expect_univ_eq_inv_card_mul]
  have hcs : (∑ i : ι, φ i * 1) ^ 2 ≤ (∑ i : ι, (φ i) ^ 2) * ∑ _i : ι, (1 : ℝ) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ φ fun _ ↦ 1
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
  rw [mul_pow, ← mul_le_mul_iff_right₀ (sq_pos_of_pos hcard)]
  have h1 : (Fintype.card ι : ℝ) ^ 2 * (((Fintype.card ι : ℝ)⁻¹) ^ 2 * (∑ i : ι, φ i) ^ 2) =
      (∑ i : ι, φ i) ^ 2 := by
    field_simp [hcard.ne']
  have h2 : (Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (φ i) ^ 2) =
      (∑ i : ι, (φ i) ^ 2) * (Fintype.card ι : ℝ) := by
    field_simp [hcard.ne']
  linarith

/-! ### Section 2: Composite objective and parametric smoothness surrogates -/

/-- The composite objective `h(θ) := ℓ(f(θ))` for target loss `ℓ` and parameterization `f`. -/
def compObjective {Θ Z : Type*} (ℓ : Z → ℝ) (f : Θ → Z) (θ : Θ) : ℝ :=
  ℓ (f θ)

lemma compObjective_def {Θ Z : Type*} (ℓ : Z → ℝ) (f : Θ → Z) :
    compObjective ℓ f = fun θ ↦ ℓ (f θ) := by rfl

@[simp]
theorem compObjective_apply {Θ Z : Type*} (ℓ : Z → ℝ) (f : Θ → Z) (θ : Θ) :
    compObjective ℓ f θ = ℓ (f θ) := by rfl

section ParametricSurrogates
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-- The parametric smoothness surrogate
`g_t(θ) := h(θ_t) + ⟪∇h(θ_t), θ - θ_t⟫ + (1 / (2 η)) ‖θ - θ_t‖^2` (`sec:problem`). -/
def paramSurrogate (h : Θ → ℝ) (gradH : Θ → Θ) (η : ℝ) (θt θ : Θ) : ℝ :=
  h θt + ⟪gradH θt, θ - θt⟫_ℝ + 1 / (2 * η) * ‖θ - θt‖ ^ 2

lemma paramSurrogate_def (h : Θ → ℝ) (gradH : Θ → Θ) (η : ℝ) (θt θ : Θ) :
    paramSurrogate h gradH η θt θ =
      h θt + ⟪gradH θt, θ - θt⟫_ℝ + 1 / (2 * η) * ‖θ - θt‖ ^ 2 := by rfl

@[simp]
theorem paramSurrogate_self (h : Θ → ℝ) (gradH : Θ → Θ) (η : ℝ) (θt : Θ) :
    paramSurrogate h gradH η θt θt = h θt := by
  simp [paramSurrogate]

/-- One step of parametric gradient descent `θ_{t+1} = θ_t - η • ∇h(θ_t)` (`sec:problem`). -/
def paramGDUpdate (gradH : Θ → Θ) (η : ℝ) (θt : Θ) : Θ :=
  θt - η • gradH θt

lemma paramGDUpdate_def (gradH : Θ → Θ) (η : ℝ) (θt : Θ) :
    paramGDUpdate gradH η θt = θt - η • gradH θt := by rfl

@[simp]
theorem paramGDUpdate_apply (gradH : Θ → Θ) (η : ℝ) (θt : Θ) :
    paramGDUpdate gradH η θt = θt - η • gradH θt := by rfl

/-- Exact square-completion identity for `paramSurrogate`: for `η ≠ 0`, `paramSurrogate` equals
its minimum value plus `(1 / (2 η)) ‖θ - paramGDUpdate gradH η θt‖^2`. -/
theorem paramSurrogate_eq_min_add_sq (h : Θ → ℝ) (gradH : Θ → Θ) {η : ℝ} (hη : η ≠ 0)
    (θt θ : Θ) :
    paramSurrogate h gradH η θt θ =
      (h θt - η / 2 * ‖gradH θt‖ ^ 2) +
        1 / (2 * η) * ‖θ - paramGDUpdate gradH η θt‖ ^ 2 := by
  have hsub : θ - paramGDUpdate gradH η θt = (θ - θt) + η • gradH θt := by
    rw [paramGDUpdate]
    abel
  rw [paramSurrogate, hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm]
  field_simp [hη]
  ring

/-- Value of `paramSurrogate` at the parametric GD iterate `paramGDUpdate gradH η θt`. -/
theorem paramSurrogate_paramGDUpdate (h : Θ → ℝ) (gradH : Θ → Θ) {η : ℝ} (hη : η ≠ 0) (θt : Θ) :
    paramSurrogate h gradH η θt (paramGDUpdate gradH η θt) =
      h θt - η / 2 * ‖gradH θt‖ ^ 2 := by
  rw [paramSurrogate_eq_min_add_sq h gradH hη]
  simp

/-- For `0 < η`, `θ` globally minimizes `paramSurrogate h gradH η θt` if and only if
`θ = paramGDUpdate gradH η θt`. -/
theorem isMinOn_paramSurrogate_iff (h : Θ → ℝ) (gradH : Θ → Θ) {η : ℝ} (hη : 0 < η)
    (θt θ : Θ) :
    IsMinOn (paramSurrogate h gradH η θt) univ θ ↔ θ = paramGDUpdate gradH η θt := by
  constructor
  · intro hmin
    have hle : paramSurrogate h gradH η θt θ ≤
        paramSurrogate h gradH η θt (paramGDUpdate gradH η θt) :=
      hmin (mem_univ _)
    rw [paramSurrogate_eq_min_add_sq h gradH hη.ne' θt θ,
      paramSurrogate_paramGDUpdate h gradH hη.ne' θt] at hle
    have hnonpos : 1 / (2 * η) * ‖θ - paramGDUpdate gradH η θt‖ ^ 2 ≤ 0 := by linarith
    have hpos : 0 < 1 / (2 * η) := by positivity
    have hsq : ‖θ - paramGDUpdate gradH η θt‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hnonpos hpos
    have hzero : ‖θ - paramGDUpdate gradH η θt‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · rintro rfl y _
    change paramSurrogate h gradH η θt (paramGDUpdate gradH η θt) ≤ paramSurrogate h gradH η θt y
    rw [paramSurrogate_paramGDUpdate h gradH hη.ne' θt,
      paramSurrogate_eq_min_add_sq h gradH hη.ne' θt y]
    have : 0 ≤ 1 / (2 * η) * ‖y - paramGDUpdate gradH η θt‖ ^ 2 := by positivity
    linarith

/-- If `h` is `L_θ`-smooth (`HasLipschitzGrad Lθ h gradH`) and `0 < η ≤ 1 / L_θ` (with `0 < L_θ`),
then `paramSurrogate` is a global upper bound on `h` (`sec:problem`). -/
theorem le_paramSurrogate_of_hasLipschitzGrad {Lθ η : ℝ} {h : Θ → ℝ} {gradH : Θ → Θ}
    (hsmooth : HasLipschitzGrad Lθ h gradH) (hL : 0 < Lθ) (hη : 0 < η) (hηL : η ≤ 1 / Lθ)
    (θt θ : Θ) :
    h θ ≤ paramSurrogate h gradH η θt θ := by
  have hub := hsmooth.apply_le_add_inner_add_div_norm_sq θt θ
  have hcoef : Lθ / 2 ≤ 1 / (2 * η) := by
    have hmul : η * Lθ ≤ 1 := (le_div_iff₀ hL).mp hηL
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hquad : Lθ / 2 * ‖θ - θt‖ ^ 2 ≤ 1 / (2 * η) * ‖θ - θt‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  rw [paramSurrogate]
  linarith

/-- Minimizing the global upper bound `paramSurrogate` for `0 < η ≤ 1 / L_θ` guarantees monotone
descent `h(θ_{t+1}) ≤ h(θ_t) - (η / 2) ‖∇h(θ_t)‖^2 ≤ h(θ_t)` (`sec:problem`). -/
theorem descent_paramGDUpdate_of_hasLipschitzGrad {Lθ η : ℝ} {h : Θ → ℝ} {gradH : Θ → Θ}
    (hsmooth : HasLipschitzGrad Lθ h gradH) (hL : 0 < Lθ) (hη : 0 < η) (hηL : η ≤ 1 / Lθ)
    (θt : Θ) :
    h (paramGDUpdate gradH η θt) ≤ h θt - η / 2 * ‖gradH θt‖ ^ 2 := by
  calc
    h (paramGDUpdate gradH η θt)
        ≤ paramSurrogate h gradH η θt (paramGDUpdate gradH η θt) :=
      le_paramSurrogate_of_hasLipschitzGrad hsmooth hL hη hηL θt _
    _ = h θt - η / 2 * ‖gradH θt‖ ^ 2 :=
      paramSurrogate_paramGDUpdate h gradH hη.ne' θt

/-- Unbiasedness of the stochastic parametric smoothness surrogate (`sec:problem`). -/
theorem expect_paramSurrogate_eq {n : ℕ} (hSample : Fin n → Θ → ℝ)
    (gradHSample : Fin n → Θ → Θ) (η : ℝ) (θt θ : Θ) [NeZero n] :
    (𝔼 i : Fin n, paramSurrogate (hSample i) (gradHSample i) η θt θ) =
      paramSurrogate (fun x ↦ 𝔼 i : Fin n, hSample i x)
        (fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gradHSample i x) η θt θ := by
  simp only [paramSurrogate, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  congr 1
  congr 1
  rw [expect_univ_eq_inv_card_mul, Fintype.card_fin, real_inner_smul_left, sum_inner]

/-- In the parametric setting, the uniform average of the stochastic surrogate minimizers equals
the minimizer of the expected parametric surrogate (`Sections/Stochastic.tex:6`). -/
theorem avg_paramGDUpdate_eq {n : ℕ} [NeZero n] (gradHSample : Fin n → Θ → Θ) (η : ℝ)
    (θt : Θ) :
    (n : ℝ)⁻¹ • (∑ i : Fin n, paramGDUpdate (gradHSample i) η θt) =
      paramGDUpdate (fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gradHSample i x) η θt := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [paramGDUpdate, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.smul_sum]
  rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ n θt, smul_smul, inv_mul_cancel₀ hn, one_smul,
    smul_comm]

end ParametricSurrogates

/-! ### Section 3: Deterministic target smoothness surrogate and Algorithm 1 -/

section DeterministicTarget
variable {Θ Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Smoothness surrogate in the target space around `z_t`:
`ℓ(z_t) + ⟪∇ℓ(z_t), z - z_t⟫ + (1 / (2 η)) ‖z - z_t‖^2` (`sec:method-deterministic`). -/
def targetSpaceSurrogate (ℓ : Z → ℝ) (gradL : Z → Z) (η : ℝ) (zt z : Z) : ℝ :=
  ℓ zt + ⟪gradL zt, z - zt⟫_ℝ + 1 / (2 * η) * ‖z - zt‖ ^ 2

lemma targetSpaceSurrogate_def (ℓ : Z → ℝ) (gradL : Z → Z) (η : ℝ) (zt z : Z) :
    targetSpaceSurrogate ℓ gradL η zt z =
      ℓ zt + ⟪gradL zt, z - zt⟫_ℝ + 1 / (2 * η) * ‖z - zt‖ ^ 2 := by rfl

@[simp]
theorem targetSpaceSurrogate_self (ℓ : Z → ℝ) (gradL : Z → Z) (η : ℝ) (zt : Z) :
    targetSpaceSurrogate ℓ gradL η zt zt = ℓ zt := by
  simp [targetSpaceSurrogate]

/-- The deterministic target smoothness surrogate pulled back to parameter space:
`g_t^z(θ) := ℓ(f(θ_t)) + ⟪∇ℓ(f(θ_t)), f(θ) - f(θ_t)⟫ + (1 / (2 η)) ‖f(θ) - f(θ_t)‖^2`
(`Sections/Deterministic.tex:3`). -/
def targetSurrogate (ℓ : Z → ℝ) (gradL : Z → Z) (f : Θ → Z) (η : ℝ) (θt θ : Θ) : ℝ :=
  targetSpaceSurrogate ℓ gradL η (f θt) (f θ)

lemma targetSurrogate_def (ℓ : Z → ℝ) (gradL : Z → Z) (f : Θ → Z) (η : ℝ) (θt θ : Θ) :
    targetSurrogate ℓ gradL f η θt θ =
      ℓ (f θt) + ⟪gradL (f θt), f θ - f θt⟫_ℝ + 1 / (2 * η) * ‖f θ - f θt‖ ^ 2 := by rfl

@[simp]
theorem targetSurrogate_self (ℓ : Z → ℝ) (gradL : Z → Z) (f : Θ → Z) (η : ℝ) (θt : Θ) :
    targetSurrogate ℓ gradL f η θt θt = compObjective ℓ f θt := by
  simp [targetSurrogate, compObjective]

/-- Global majorization property of `targetSurrogate`: if `ℓ` is `L`-smooth in the target space and
`0 < η ≤ 1 / L`, then `h(θ) = ℓ(f(θ)) ≤ g_t^z(θ)` for all `θ` (`Sections/Deterministic.tex:9`). -/
theorem compObjective_le_targetSurrogate {L η : ℝ} {ℓ : Z → ℝ} {gradL : Z → Z} (f : Θ → Z)
    (hsmooth : HasLipschitzGrad L ℓ gradL) (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / L)
    (θt θ : Θ) :
    compObjective ℓ f θ ≤ targetSurrogate ℓ gradL f η θt θ := by
  simpa [compObjective, targetSurrogate, targetSpaceSurrogate, paramSurrogate] using
    le_paramSurrogate_of_hasLipschitzGrad hsmooth hL hη hηL (f θt) (f θ)

end DeterministicTarget

section DeterministicTargetCalculus
variable {Θ Z : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- At the expansion point `θ_t`, the Fréchet derivative of `targetSurrogate` agrees identically
with the Fréchet derivative of the composite objective `h = ℓ ∘ f` (`Sections/Deterministic.tex:28`
and `Appendix/Proofs.tex:26`). -/
theorem hasFDerivAt_targetSurrogate_self {ℓ : Z → ℝ} {gradL : Z → Z} {f : Θ → Z}
    {Df : Θ →L[ℝ] Z} {θt : Θ} (hℓ : HasFDerivAt ℓ (innerSL ℝ (gradL (f θt))) (f θt))
    (hf : HasFDerivAt f Df θt) (η : ℝ) :
    HasFDerivAt (targetSurrogate ℓ gradL f η θt) ((innerSL ℝ (gradL (f θt))).comp Df) θt ∧
      HasFDerivAt (compObjective ℓ f) ((innerSL ℝ (gradL (f θt))).comp Df) θt := by
  have hcomp : HasFDerivAt (compObjective ℓ f) ((innerSL ℝ (gradL (f θt))).comp Df) θt :=
    HasFDerivAt.comp θt hℓ hf
  refine ⟨?_, hcomp⟩
  have hsub : HasFDerivAt (fun θ ↦ f θ - f θt) Df θt := hf.sub_const (f θt)
  have hlin : HasFDerivAt (fun θ ↦ ⟪gradL (f θt), f θ - f θt⟫_ℝ)
      ((innerSL ℝ (gradL (f θt))).comp Df) θt :=
    HasFDerivAt.comp θt (innerSL ℝ (gradL (f θt))).hasFDerivAt hsub
  have hnorm0 : HasFDerivAt (fun z : Z ↦ ‖z‖ ^ 2) (0 : Z →L[ℝ] ℝ) 0 := by
    simpa using (hasFDerivAt_id (0 : Z)).norm_sq
  have hquad0 : HasFDerivAt (fun θ ↦ ‖f θ - f θt‖ ^ 2) (0 : Θ →L[ℝ] ℝ) θt := by
    have hnorm_at : HasFDerivAt (fun z : Z ↦ ‖z‖ ^ 2) (0 : Z →L[ℝ] ℝ) (f θt - f θt) := by
      simpa using hnorm0
    simpa [Function.comp_def] using HasFDerivAt.comp θt hnorm_at hsub
  have hquad : HasFDerivAt (fun θ ↦ 1 / (2 * η) * ‖f θ - f θt‖ ^ 2) (0 : Θ →L[ℝ] ℝ) θt := by
    have hq := hquad0.const_mul (1 / (2 * η))
    rwa [smul_zero] at hq
  have hconst_lin : HasFDerivAt (fun θ ↦ ℓ (f θt) + ⟪gradL (f θt), f θ - f θt⟫_ℝ)
      ((innerSL ℝ (gradL (f θt))).comp Df) θt := by
    have hc := (hasFDerivAt_const (ℓ (f θt)) θt).fun_add hlin
    rwa [zero_add] at hc
  have htot := hconst_lin.fun_add hquad
  rw [add_zero] at htot
  exact htot

/-- Gradient matching at `θ_t`: if `g_t^z` has gradient `v` at `θ_t` and `h` has gradient `w` at
`θ_t` via the chain rule, then `v = w` (`∇g_t^z(θ_t) = ∇h(θ_t)`). -/
theorem grad_targetSurrogate_self_eq [CompleteSpace Θ] {ℓ : Z → ℝ} {gradL : Z → Z} {f : Θ → Z}
    {Df : Θ →L[ℝ] Z} {θt v w : Θ} (hℓ : HasFDerivAt ℓ (innerSL ℝ (gradL (f θt))) (f θt))
    (hf : HasFDerivAt f Df θt) (η : ℝ)
    (hg : HasFDerivAt (targetSurrogate ℓ gradL f η θt) (innerSL ℝ v) θt)
    (hh : HasFDerivAt (compObjective ℓ f) (innerSL ℝ w) θt) :
    v = w := by
  obtain ⟨hg', hh'⟩ := hasFDerivAt_targetSurrogate_self hℓ hf η
  have heq : innerSL ℝ v = innerSL ℝ w := (hg.unique hg').trans (hh.unique hh').symm
  exact (InnerProductSpace.toDual ℝ Θ).injective heq

end DeterministicTargetCalculus

section InnerLoop
variable {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]

/-- One inner gradient-descent step `ω ↦ ω - α • ∇g(ω)`. -/
def innerGDStep (gradG : Θ → Θ) (α : ℝ) (ω : Θ) : Θ :=
  ω - α • gradG ω

lemma innerGDStep_def (gradG : Θ → Θ) (α : ℝ) (ω : Θ) :
    innerGDStep gradG α ω = ω - α • gradG ω := by rfl

@[simp]
theorem innerGDStep_apply (gradG : Θ → Θ) (α : ℝ) (ω : Θ) :
    innerGDStep gradG α ω = ω - α • gradG ω := by rfl

/-- `m` inner steps of gradient descent starting from `ω₀`. -/
def innerGDLoop (gradG : Θ → Θ) (α : ℝ) : ℕ → Θ → Θ
  | 0, ω => ω
  | k + 1, ω => innerGDStep gradG α (innerGDLoop gradG α k ω)

@[simp]
theorem innerGDLoop_zero (gradG : Θ → Θ) (α : ℝ) (ω : Θ) :
    innerGDLoop gradG α 0 ω = ω := by rfl

@[simp]
theorem innerGDLoop_succ (gradG : Θ → Θ) (α : ℝ) (k : ℕ) (ω : Θ) :
    innerGDLoop gradG α (k + 1) ω = innerGDStep gradG α (innerGDLoop gradG α k ω) := by rfl

/-- For `m = 1`, the inner gradient-descent loop performs a single step `θ_t - α • gradG θ_t`. -/
theorem innerGDLoop_one (gradG : Θ → Θ) (α : ℝ) (θt : Θ) :
    innerGDLoop gradG α 1 θt = θt - α • gradG θt := by rfl

/-- Outer iterate sequence `θ_t` of deterministic surrogate optimization, running `m t` inner
gradient-descent steps at outer iteration `t`. -/
def detSurrogateSeq (gradSurr : Θ → Θ → Θ) (m : ℕ → ℕ) (α : ℝ) (θ₀ : Θ) : ℕ → Θ
  | 0 => θ₀
  | t + 1 =>
      let θt := detSurrogateSeq gradSurr m α θ₀ t
      innerGDLoop (gradSurr θt) α (m t) θt

@[simp]
theorem detSurrogateSeq_zero (gradSurr : Θ → Θ → Θ) (m : ℕ → ℕ) (α : ℝ) (θ₀ : Θ) :
    detSurrogateSeq gradSurr m α θ₀ 0 = θ₀ := by rfl

@[simp]
theorem detSurrogateSeq_succ (gradSurr : Θ → Θ → Θ) (m : ℕ → ℕ) (α : ℝ) (θ₀ : Θ) (t : ℕ) :
    detSurrogateSeq gradSurr m α θ₀ (t + 1) =
      innerGDLoop (gradSurr (detSurrogateSeq gradSurr m α θ₀ t)) α (m t)
        (detSurrogateSeq gradSurr m α θ₀ t) := by rfl

end InnerLoop

/-! ### Section 4: Separable finite-sum losses and stochastic target surrogates -/

/-- Individual coordinate loss `ℓ_i(z) := ℓCoord i (z i)` on `EuclideanSpace ℝ (Fin n)`
(`Sections/Stochastic.tex:5`). -/
def sepCoordLoss {n : ℕ} (ℓCoord : Fin n → ℝ → ℝ) (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ℓCoord i (z i)

lemma sepCoordLoss_def {n : ℕ} (ℓCoord : Fin n → ℝ → ℝ) (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n)) :
    sepCoordLoss ℓCoord i z = ℓCoord i (z i) := by rfl

@[simp]
theorem sepCoordLoss_apply {n : ℕ} (ℓCoord : Fin n → ℝ → ℝ) (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n)) :
    sepCoordLoss ℓCoord i z = ℓCoord i (z i) := by rfl

/-- Gradient of `sepCoordLoss` in `EuclideanSpace ℝ (Fin n)`, supported solely on coordinate `i`:
`∇_z ℓ_i(z) = dℓCoord i (z i) • e_i` (`Sections/Stochastic.tex:5`). -/
def sepCoordGrad {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (dℓCoord i (z i))

lemma sepCoordGrad_def {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n)) :
    sepCoordGrad dℓCoord i z = EuclideanSpace.single i (dℓCoord i (z i)) := by rfl

@[simp]
theorem sepCoordGrad_apply_same {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n)) :
    sepCoordGrad dℓCoord i z i = dℓCoord i (z i) := by
  simp [sepCoordGrad]

theorem sepCoordGrad_apply_ne {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) {i j : Fin n} (hij : j ≠ i)
    (z : EuclideanSpace ℝ (Fin n)) :
    sepCoordGrad dℓCoord i z j = 0 := by
  simp [sepCoordGrad, hij]

/-- Separable finite-sum target loss `ℓ(z) = (1/n) ∑_{i=1}^n ℓ_i(z^i)`
(`Sections/Stochastic.tex:5`). -/
def sepTargetLoss {n : ℕ} (ℓCoord : Fin n → ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  𝔼 i : Fin n, sepCoordLoss ℓCoord i z

lemma sepTargetLoss_def {n : ℕ} (ℓCoord : Fin n → ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    sepTargetLoss ℓCoord z = 𝔼 i : Fin n, ℓCoord i (z i) := by rfl

/-- Gradient of `sepTargetLoss` on `EuclideanSpace ℝ (Fin n)`. -/
def sepTargetGrad {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, sepCoordGrad dℓCoord i z

lemma sepTargetGrad_def {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    sepTargetGrad dℓCoord z = (n : ℝ)⁻¹ • ∑ i : Fin n, sepCoordGrad dℓCoord i z := by rfl

private lemma inner_single_left {n : ℕ} (i : Fin n) (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single i c, v⟫_ℝ = c * v i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hj
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Coordinatewise differentiability of `ℓCoord i` lifts to the Fréchet derivative of
`sepCoordLoss ℓCoord i` with gradient `sepCoordGrad dℓCoord i z`. -/
theorem hasFDerivAt_sepCoordLoss {n : ℕ} {ℓCoord dℓCoord : Fin n → ℝ → ℝ} {i : Fin n}
    {z : EuclideanSpace ℝ (Fin n)} (hd : HasDerivAt (ℓCoord i) (dℓCoord i (z i)) (z i)) :
    HasFDerivAt (sepCoordLoss ℓCoord i) (innerSL ℝ (sepCoordGrad dℓCoord i z)) z := by
  have hproj : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) z :=
    ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hcomp : HasFDerivAt (sepCoordLoss ℓCoord i)
      (dℓCoord i (z i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) z :=
    hd.comp_hasFDerivAt z hproj
  have hclm : dℓCoord i (z i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
      innerSL ℝ (sepCoordGrad dℓCoord i z) := by
    ext v
    simp [sepCoordGrad, inner_single_left]
  rwa [hclm] at hcomp

/-- Coordinatewise differentiability of all `ℓCoord i` lifts to the Fréchet derivative of
`sepTargetLoss ℓCoord` with gradient `sepTargetGrad dℓCoord z`. -/
theorem hasFDerivAt_sepTargetLoss {n : ℕ} {ℓCoord dℓCoord : Fin n → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n)}
    (hd : ∀ i : Fin n, HasDerivAt (ℓCoord i) (dℓCoord i (z i)) (z i)) :
    HasFDerivAt (sepTargetLoss ℓCoord) (innerSL ℝ (sepTargetGrad dℓCoord z)) z := by
  have hsum : HasFDerivAt (fun w ↦ ∑ i : Fin n, sepCoordLoss ℓCoord i w)
      (∑ i : Fin n, innerSL ℝ (sepCoordGrad dℓCoord i z)) z := by
    simpa using HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hasFDerivAt_sepCoordLoss (hd i)
  have hscale := HasFDerivAt.const_mul hsum (n : ℝ)⁻¹
  have hfn : (fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, sepCoordLoss ℓCoord i w) = sepTargetLoss ℓCoord := by
    ext w
    simp [sepTargetLoss, expect_univ_eq_inv_card_mul]
  rw [hfn] at hscale
  convert hscale using 1
  ext v
  simp [sepTargetGrad, Finset.mul_sum]

/-- The stochastic target smoothness surrogate `g̃_t^z(θ)` at sampled index `i_t`
(`Sections/Stochastic.tex:6` and `Appendix/Proofs.tex:296`). -/
def stochTargetSurrogate {Θ : Type*} {n : ℕ} (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) (η : ℝ) (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (θ : Θ) : ℝ :=
  ℓCoord i (zt i) + dℓCoord i (zt i) * (f θ i - zt i) + 1 / (2 * η) * (f θ i - zt i) ^ 2

lemma stochTargetSurrogate_def {Θ : Type*} {n : ℕ} (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) (η : ℝ) (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (θ : Θ) :
    stochTargetSurrogate ℓCoord dℓCoord f η zt i θ =
      ℓCoord i (zt i) + dℓCoord i (zt i) * (f θ i - zt i) +
        1 / (2 * η) * (f θ i - zt i) ^ 2 := by rfl

@[simp]
theorem stochTargetSurrogate_at_self {Θ : Type*} {n : ℕ} (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) (η : ℝ) (θt : Θ) (i : Fin n) :
    stochTargetSurrogate ℓCoord dℓCoord f η (f θt) i θt = ℓCoord i (f θt i) := by
  simp [stochTargetSurrogate]

/-- The auxiliary full-norm stochastic surrogate `q̃_t(θ)` with step-size `η'_t = n η_t`
(`Sections/Stochastic.tex:34` and `Appendix/Proofs.tex:297`). -/
def stochAuxSurrogate {Θ : Type*} {n : ℕ} (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) (ηPrime : ℝ) (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (θ : Θ) : ℝ :=
  ℓCoord i (zt i) + dℓCoord i (zt i) * (f θ i - zt i) + 1 / (2 * ηPrime) * ‖f θ - zt‖ ^ 2

lemma stochAuxSurrogate_def {Θ : Type*} {n : ℕ} (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) (ηPrime : ℝ) (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (θ : Θ) :
    stochAuxSurrogate ℓCoord dℓCoord f ηPrime zt i θ =
      ℓCoord i (zt i) + dℓCoord i (zt i) * (f θ i - zt i) +
        1 / (2 * ηPrime) * ‖f θ - zt‖ ^ 2 := by rfl

/-- The deterministic finite-sum target surrogate `g_t^z(θ)` around `z_t`. -/
def finiteSumTargetSurrogate {Θ : Type*} {n : ℕ} (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) (η : ℝ) (zt : EuclideanSpace ℝ (Fin n)) (θ : Θ) : ℝ :=
  (n : ℝ)⁻¹ * ((∑ i : Fin n, (ℓCoord i (zt i) + dℓCoord i (zt i) * (f θ i - zt i))) +
    1 / (2 * η) * ‖f θ - zt‖ ^ 2)

lemma finiteSumTargetSurrogate_def {Θ : Type*} {n : ℕ} (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) (η : ℝ) (zt : EuclideanSpace ℝ (Fin n)) (θ : Θ) :
    finiteSumTargetSurrogate ℓCoord dℓCoord f η zt θ =
      (n : ℝ)⁻¹ * ((∑ i : Fin n, (ℓCoord i (zt i) + dℓCoord i (zt i) * (f θ i - zt i))) +
        1 / (2 * η) * ‖f θ - zt‖ ^ 2) := by rfl

/-- Unbiasedness of `stochTargetSurrogate`: `𝔼_{i_t}[g̃_t^z(θ)] = g_t^z(θ)`
(`Sections/Stochastic.tex:6`, observation (ii), and `Appendix/Proofs.tex:321`). -/
theorem expect_stochTargetSurrogate_eq {Θ : Type*} {n : ℕ} (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) (η : ℝ) (zt : EuclideanSpace ℝ (Fin n)) (θ : Θ) :
    (𝔼 i : Fin n, stochTargetSurrogate ℓCoord dℓCoord f η zt i θ) =
      finiteSumTargetSurrogate ℓCoord dℓCoord f η zt θ := by
  rw [expect_univ_eq_inv_card_mul, Fintype.card_fin, finiteSumTargetSurrogate]
  congr 1
  simp only [stochTargetSurrogate, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Unbiasedness of `stochAuxSurrogate` for `η'_t = η_t * n`: `𝔼_{i_t}[q̃_t(θ)] = g_t^z(θ)`
(`Sections/Stochastic.tex:34` and `Appendix/Proofs.tex:321`). -/
theorem expect_stochAuxSurrogate_eq {Θ : Type*} {n : ℕ} [NeZero n] (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) (η : ℝ) (zt : EuclideanSpace ℝ (Fin n)) (θ : Θ) :
    (𝔼 i : Fin n, stochAuxSurrogate ℓCoord dℓCoord f (η * (n : ℝ)) zt i θ) =
      finiteSumTargetSurrogate ℓCoord dℓCoord f η zt θ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [expect_univ_eq_inv_card_mul, Fintype.card_fin, finiteSumTargetSurrogate]
  simp only [stochAuxSurrogate, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn]

/-- `finiteSumTargetSurrogate` agrees with `targetSpaceSurrogate` for `sepTargetLoss` with
effective target step-size `η * n`. -/
theorem finiteSumTargetSurrogate_eq_targetSpaceSurrogate {Θ : Type*} {n : ℕ} [NeZero n]
    (ℓCoord dℓCoord : Fin n → ℝ → ℝ) (f : Θ → EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (zt : EuclideanSpace ℝ (Fin n)) (θ : Θ) :
    finiteSumTargetSurrogate ℓCoord dℓCoord f η zt θ =
      targetSpaceSurrogate (sepTargetLoss ℓCoord) (sepTargetGrad dℓCoord) (η * (n : ℝ))
        zt (f θ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [finiteSumTargetSurrogate, targetSpaceSurrogate, sepTargetLoss, sepTargetGrad,
    expect_univ_eq_inv_card_mul, Fintype.card_fin, real_inner_smul_left, sum_inner]
  have hinner : ∀ i : Fin n, ⟪sepCoordGrad dℓCoord i zt, f θ - zt⟫_ℝ =
      dℓCoord i (zt i) * (f θ i - zt i) := by
    intro i
    simp [sepCoordGrad, inner_single_left]
  simp only [sepCoordLoss, hinner, Finset.sum_add_distrib]
  field_simp [hn]

/-- Diagonal coordinate projection matrix `P_t ∈ ℝ^{n × n}` with `P_t(i, i) = 1` and `0` elsewhere
(`Sections/Stochastic.tex:23`). -/
def coordProjMatrix {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.single i i 1

lemma coordProjMatrix_def {n : ℕ} (i : Fin n) :
    coordProjMatrix i = Matrix.single i i (1 : ℝ) := by rfl

@[simp]
theorem coordProjMatrix_same {n : ℕ} (i : Fin n) :
    coordProjMatrix i i i = 1 := by
  simp [coordProjMatrix]

theorem coordProjMatrix_ne {n : ℕ} {i j k : Fin n} (h : j ≠ i ∨ k ≠ i) :
    coordProjMatrix i j k = 0 := by
  rw [coordProjMatrix, Matrix.single]
  rcases h with hj | hk
  · simp [hj.symm]
  · simp [hk.symm]

/-- Seminorm squared `‖v‖_{P_t}^2 = ∑_{j, k} v_j P_t(j, k) v_k` induced by `coordProjMatrix i`
(`Sections/Stochastic.tex:20-23`). -/
def coordProjNormSq {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n, v j * coordProjMatrix i j k * v k

lemma coordProjNormSq_def {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    coordProjNormSq i v = ∑ j : Fin n, ∑ k : Fin n, v j * coordProjMatrix i j k * v k := by rfl

@[simp]
theorem coordProjNormSq_eq_sq {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    coordProjNormSq i v = (v i) ^ 2 := by
  rw [coordProjNormSq, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp [coordProjMatrix, sq]
    · intro k _ hk
      simp [coordProjMatrix_ne (Or.inr hk)]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · intro j _ hj
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [coordProjMatrix_ne (Or.inl hj)]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Projection error `ε_{t+1} := ‖z_{t+1} - z̄_{t+1}‖` (`Sections/Stochastic.tex:36, 60`). -/
def projError {Z : Type*} [NormedAddCommGroup Z] (zNext zBarNext : Z) : ℝ :=
  ‖zNext - zBarNext‖

lemma projError_def {Z : Type*} [NormedAddCommGroup Z] (zNext zBarNext : Z) :
    projError zNext zBarNext = ‖zNext - zBarNext‖ := by rfl

@[simp]
theorem projError_apply {Z : Type*} [NormedAddCommGroup Z] (zNext zBarNext : Z) :
    projError zNext zBarNext = ‖zNext - zBarNext‖ := by rfl

/-- Two-part triangle decomposition `ε_{t+1} ≤ ‖z̄_{t+1} - z̃_{t+1}‖ + ‖z̃_{t+1} - z_{t+1}‖`
into stochastic-vs-deterministic projection error and inexact surrogate minimization error
(`Sections/Stochastic.tex:60`). -/
theorem projError_le_add_norm {Z : Type*} [NormedAddCommGroup Z] (zNext zTildeNext zBarNext : Z) :
    projError zNext zBarNext ≤ ‖zBarNext - zTildeNext‖ + ‖zTildeNext - zNext‖ := by
  rw [projError, norm_sub_rev]
  calc
    ‖zBarNext - zNext‖ = ‖(zBarNext - zTildeNext) + (zTildeNext - zNext)‖ := by abel_nf
    _ ≤ ‖zBarNext - zTildeNext‖ + ‖zTildeNext - zNext‖ := norm_add_le _ _

/-- Target-space gradient variance `σ^2 := 𝔼_i[‖∇ℓ(z^*) - ∇ℓ_i(z^*)‖^2]` at `z^*`
(`Sections/Stochastic.tex:45` and `Appendix/Proofs.tex:124`). -/
def targetGradNoiseSq {Z : Type*} [NormedAddCommGroup Z] {n : ℕ}
    (gradL : Z → Z) (gradLi : Fin n → Z → Z) (zStar : Z) : ℝ :=
  𝔼 i : Fin n, ‖gradL zStar - gradLi i zStar‖ ^ 2

lemma targetGradNoiseSq_def {Z : Type*} [NormedAddCommGroup Z] {n : ℕ}
    (gradL : Z → Z) (gradLi : Fin n → Z → Z) (zStar : Z) :
    targetGradNoiseSq gradL gradLi zStar =
      𝔼 i : Fin n, ‖gradL zStar - gradLi i zStar‖ ^ 2 := by rfl

/-- Minimax-interchange functional variance `inf_θ 𝔼_i[φ_i(θ)] - 𝔼_i[inf_θ φ_i(θ)]` used to define
`ζ_t^2` (`Sections/Stochastic.tex:63`). -/
def funcGapVariance {α : Type*} {n : ℕ} (φ : Fin n → α → ℝ) : ℝ :=
  sInf (Set.range fun θ ↦ 𝔼 i : Fin n, φ i θ) - 𝔼 i : Fin n, sInf (Set.range (φ i))

lemma funcGapVariance_def {α : Type*} {n : ℕ} (φ : Fin n → α → ℝ) :
    funcGapVariance φ =
      sInf (Set.range fun θ ↦ 𝔼 i : Fin n, φ i θ) - 𝔼 i : Fin n, sInf (Set.range (φ i)) := by rfl

/-- Surrogate dissimilarity variance `ζ_t^2 := (8 / min μ_g μ_q) (funcGapVariance gTilde +
funcGapVariance qTilde)` measuring mismatch between stochastic and auxiliary surrogates. -/
def surrogateDissimilarity {α : Type*} {n : ℕ} (μg μq : ℝ) (gTilde qTilde : Fin n → α → ℝ) : ℝ :=
  8 / min μg μq * funcGapVariance gTilde + 8 / min μg μq * funcGapVariance qTilde

lemma surrogateDissimilarity_def {α : Type*} {n : ℕ} (μg μq : ℝ)
    (gTilde qTilde : Fin n → α → ℝ) :
    surrogateDissimilarity μg μq gTilde qTilde =
      8 / min μg μq * funcGapVariance gTilde + 8 / min μg μq * funcGapVariance qTilde := by rfl

/-- Target-space optimality-gap variance
`σ_z^2 := inf_{z ∈ ZSet} 𝔼_i[ℓ_i(z)] - 𝔼_i[inf_{z ∈ ZSet} ℓ_i(z)]`. -/
def targetOptGapNoise {Z : Type*} {n : ℕ} (ZSet : Set Z) (ℓi : Fin n → Z → ℝ) : ℝ :=
  sInf ((fun z ↦ 𝔼 i : Fin n, ℓi i z) '' ZSet) - 𝔼 i : Fin n, sInf (ℓi i '' ZSet)

lemma targetOptGapNoise_def {Z : Type*} {n : ℕ} (ZSet : Set Z) (ℓi : Fin n → Z → ℝ) :
    targetOptGapNoise ZSet ℓi =
      sInf ((fun z ↦ 𝔼 i : Fin n, ℓi i z) '' ZSet) - 𝔼 i : Fin n, sInf (ℓi i '' ZSet) := by rfl

/-- Least-squares gradient-noise comparison: for linear regression
`h_i(θ) = (1/2)(⟪X_i, θ⟫ - y_i)^2` with feature norms `‖X_i‖^2 ≤ L_X`, the parametric gradient
noise `σ_θ^2 = 𝔼_i ‖∇h_i(θ^*)‖^2` satisfies `σ_θ^2 ≤ L_X * σ^2`, where
`σ^2 = 𝔼_i (⟪X_i, θ^*⟫ - y_i)^2`. -/
theorem leastSquares_paramNoise_le_mul_targetNoise {Θ : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] {n : ℕ} (X : Fin n → Θ) (y : Fin n → ℝ)
    (LX : ℝ) (hX : ∀ i : Fin n, ‖X i‖ ^ 2 ≤ LX) (θStar : Θ) :
    (𝔼 i : Fin n, ‖(⟪X i, θStar⟫_ℝ - y i) • X i‖ ^ 2) ≤
      LX * 𝔼 i : Fin n, (⟪X i, θStar⟫_ℝ - y i) ^ 2 := by
  rw [Finset.mul_expect]
  refine expect_univ_le_expect_univ fun i ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hX i) (sq_nonneg _)

/-! ### Appendix A: Individual smoothness, average smoothness, and Bregman gradient bound -/

section AppendixADefinitions
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If each individual function `f_i` is `L_i`-smooth and `L_i ≤ L` with `0 ≤ L`, then the uniform
average `𝔼 i, f_i` is `L`-smooth with average gradient `(n : ℝ)⁻¹ • ∑ i, g_i`. -/
theorem hasLipschitzGrad_expect {n : ℕ} [NeZero n] {Li : Fin n → ℝ} {L : ℝ}
    {fi : Fin n → E → ℝ} {gi : Fin n → E → E} (hL0 : 0 ≤ L)
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad (Li i) (fi i) (gi i))
    (hle : ∀ i : Fin n, Li i ≤ L) :
    HasLipschitzGrad L (fun z ↦ 𝔼 i : Fin n, fi i z)
      (fun z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gi i z) := by
  refine ⟨hL0, ?_, ?_⟩
  · intro x
    have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin n, fi i z)
        (∑ i : Fin n, innerSL ℝ (gi i x)) x := by
      simpa using HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hsmooth i).hasFDerivAt x
    have hscale := HasFDerivAt.const_mul hsum (n : ℝ)⁻¹
    have hfn : (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, fi i z) = fun z ↦ 𝔼 i : Fin n, fi i z := by
      ext z
      simp [expect_univ_eq_inv_card_mul]
    rw [hfn] at hscale
    convert hscale using 1
    ext v
    simp [Finset.mul_sum]
  · intro x y
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsum : ‖∑ i : Fin n, gi i x - ∑ i : Fin n, gi i y‖ ≤ (n : ℝ) * (L * ‖x - y‖) := by
      rw [← Finset.sum_sub_distrib]
      calc
        ‖∑ i : Fin n, (gi i x - gi i y)‖ ≤ ∑ i : Fin n, ‖gi i x - gi i y‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, L * ‖x - y‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact ((hsmooth i).lipschitz x y).trans
            (mul_le_mul_of_nonneg_right (hle i) (norm_nonneg _))
        _ = (n : ℝ) * (L * ‖x - y‖) := by simp [nsmul_eq_mul]
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    calc
      (n : ℝ)⁻¹ * ‖∑ i : Fin n, gi i x - ∑ i : Fin n, gi i y‖
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (L * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = L * ‖x - y‖ := inv_mul_cancel_left₀ hn.ne' _

/-- Coordinate `L`-smoothness lifts to `HasLipschitzGrad L (sepCoordLoss ℓCoord i) (sepCoordGrad
dℓCoord i)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem hasLipschitzGrad_sepCoordLoss {n : ℕ} {L : ℝ} {ℓCoord dℓCoord : Fin n → ℝ → ℝ}
    {i : Fin n} (hsmooth : HasLipschitzGrad L (ℓCoord i) (dℓCoord i)) :
    HasLipschitzGrad L (sepCoordLoss ℓCoord i) (sepCoordGrad dℓCoord i) := by
  refine ⟨hsmooth.nonneg, fun z ↦ ?_, fun x y ↦ ?_⟩
  · have hd : HasDerivAt (ℓCoord i) (dℓCoord i (z i)) (z i) := by
      have hf := hsmooth.hasFDerivAt (z i)
      have hclm : innerSL ℝ (dℓCoord i (z i)) =
          ContinuousLinearMap.toSpanSingleton ℝ (dℓCoord i (z i)) := by
        ext
        simp
      rw [hasDerivAt_iff_hasFDerivAt, ← hclm]
      exact hf
    exact hasFDerivAt_sepCoordLoss hd
  · have hdiff : sepCoordGrad dℓCoord i x - sepCoordGrad dℓCoord i y =
        EuclideanSpace.single i (dℓCoord i (x i) - dℓCoord i (y i)) := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp [sepCoordGrad]
      · simp [sepCoordGrad, hji]
    have hnsingle : ‖EuclideanSpace.single i (dℓCoord i (x i) - dℓCoord i (y i))‖ =
        |dℓCoord i (x i) - dℓCoord i (y i)| := by
      rw [EuclideanSpace.norm_eq]
      rw [Finset.sum_eq_single i]
      · simp [Real.sqrt_sq_eq_abs]
      · intro j _ hji
        simp [hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hdiff, hnsingle]
    calc
      |dℓCoord i (x i) - dℓCoord i (y i)| = ‖dℓCoord i (x i) - dℓCoord i (y i)‖ := rfl
      _ ≤ L * ‖x i - y i‖ := hsmooth.lipschitz (x i) (y i)
      _ = L * ‖(x - y) i‖ := rfl
      _ ≤ L * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) i) hsmooth.nonneg

/-- Coordinate convexity of `ℓCoord i` lifts to `ConvexOn ℝ Set.univ (sepCoordLoss ℓCoord i)`. -/
theorem convexOn_sepCoordLoss {n : ℕ} {ℓCoord : Fin n → ℝ → ℝ} {i : Fin n}
    (hconv : ConvexOn ℝ univ (ℓCoord i)) :
    ConvexOn ℝ univ (sepCoordLoss ℓCoord i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa [sepCoordLoss, smul_eq_mul] using hconv.2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab

/-- For a convex, `L`-smooth function `f` (`0 < L`),
`‖∇f(w) - ∇f(w^*)‖^2 ≤ 2 L (f(w) - f(w^*) - ⟪∇f(w^*), w - w^*⟫)`. -/
theorem norm_grad_sub_sq_le_two_mul_bregman {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hsmooth : HasLipschitzGrad L f g) (w wStar : E) :
    ‖g w - g wStar‖ ^ 2 ≤ 2 * L * (f w - f wStar - ⟪g wStar, w - wStar⟫_ℝ) := by
  have hb := div_two_mul_norm_grad_sub_sq_le_bregman hL hf hsmooth.hasFDerivAt
    hsmooth.apply_le_add_inner_add_div_norm_sq wStar w
  have hpos : 0 < 2 * L := by positivity
  have hmul := mul_le_mul_of_nonneg_left hb hpos.le
  have hlhs : 2 * L * (1 / (2 * L) * ‖g w - g wStar‖ ^ 2) = ‖g w - g wStar‖ ^ 2 := by
    field_simp [hpos.ne']
  rwa [hlhs] at hmul

end AppendixADefinitions

end Papers.arxiv_2302_02607
