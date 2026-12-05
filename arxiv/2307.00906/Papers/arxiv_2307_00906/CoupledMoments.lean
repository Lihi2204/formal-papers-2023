module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, Giacomo
   Dimarco, "A data-driven kinetic model for opinion dynamics with social network contacts",
   arXiv:2307.00906 (v1), https://arxiv.org/abs/2307.00906, DOI:
   https://doi.org/10.1017/S0956792524000068. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2307_00906.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration

/-!
# Coupled Contact-Opinion Increment Moments and Bivariate Taylor Form

Formalization of the quasi-invariant moment identities and second-order bivariate Taylor
expansion in Section 3.2 of Giacomo Albi, Elisa Calzola, and Giacomo Dimarco, *"A data-driven
kinetic model for opinion dynamics with social network contacts"*, `arXiv:2307.00906v1` (*Eur. J.
Appl. Math.* 36 (2025), 264–290), proved under standard Lean axioms.

## Main results

* `Papers.«arxiv-2307.00906».contactIncrement`, `opinionIncrement`: microscopic contact and opinion
  increments under quasi-invariant scaling $\alpha \mapsto \epsilon \alpha$.
* `Papers.«arxiv-2307.00906».integral_contactIncrement` through
  `integral_contactIncrement_mul_opinionIncrement_sq`: all nine first-, second-, and third-order
  coupled increment moment identities under `ProbabilityTheory.IndepFun`.
* `Papers.«arxiv-2307.00906».bivariateSecondOrderTaylor`, `expectedTaylorMain`,
  `literalTaylorMain`, `taylorRemainder`, `taylorExpansion_mixed_coeff_discrepancy`: repaired vs.
  literal second-order bivariate Taylor expansion and the $\varphi(v, c) = v c$ counterexample.

## Source correspondence

* Section 3.2 (`\label{FPdes}`): `\label{eq:scaling}`, `\label{eq:valuenew}`, `\label{var1}`,
  `\label{var2}`, `\label{var3}`, `\label{eq:Tayex}`, `\label{eq:remind}`.
-/

public section

namespace Papers.arxiv_2307_00906

open MeasureTheory ProbabilityTheory

/-! ### Microscopic contact and opinion increment moments -/

/-- Microscopic social-contact increment $\Delta c = c' - c$ under quasi-invariant scaling. -/
noncomputable def contactIncrement (ε μ δ cBar c η : ℝ) : ℝ :=
  rescaledContactPost ε μ δ cBar c η - c

theorem contactIncrement_def (ε μ δ cBar c η : ℝ) :
    contactIncrement ε μ δ cBar c η = rescaledContactPost ε μ δ cBar c η - c := by rfl

@[simp]
theorem contactIncrement_apply (ε μ δ cBar c η : ℝ) :
    contactIncrement ε μ δ cBar c η = -μ * contactLossFun ε μ δ cBar c + η * c := by
  rw [contactIncrement_def, rescaledContactPost_def]; linarith [mul_contactLossFun ε μ δ cBar c]

/-- Microscopic opinion increment $\Delta v = v' - v$ under $\alpha \mapsto \epsilon \alpha$. -/
def opinionIncrement (ε α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (v vStar c cStar ξ : ℝ) : ℝ :=
  opinionPost (ε * α) P D v vStar c cStar ξ - v

theorem opinionIncrement_def (ε α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (v vStar c cStar ξ : ℝ) :
    opinionIncrement ε α P D v vStar c cStar ξ =
      opinionPost (ε * α) P D v vStar c cStar ξ - v := by rfl

@[simp]
theorem opinionIncrement_apply (ε α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (v vStar c cStar ξ : ℝ) :
    opinionIncrement ε α P D v vStar c cStar ξ =
      ε * α * opinionDriftKernel P v vStar c cStar + ξ * D v c := by
  rw [opinionIncrement_def, opinionPost_apply, opinionDriftKernel_apply]; ring

private lemma measurable_contactIncrement (ε μ δ cBar c : ℝ) :
    Measurable (contactIncrement ε μ δ cBar c) := by
  rw [show contactIncrement ε μ δ cBar c = fun t ↦ -μ * contactLossFun ε μ δ cBar c + t * c from
    funext fun _ ↦ contactIncrement_apply _ _ _ _ _ _]
  fun_prop

private lemma measurable_opinionIncrement (ε α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (v vStar c cStar : ℝ) : Measurable (opinionIncrement ε α P D v vStar c cStar) := by
  rw [show opinionIncrement ε α P D v vStar c cStar =
      fun t ↦ ε * α * opinionDriftKernel P v vStar c cStar + t * D v c from
    funext fun _ ↦ opinionIncrement_apply _ _ _ _ _ _ _ _ _]
  fun_prop

private lemma integrable_of_memLp_three {Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω}
    [IsProbabilityMeasure Pprob] {X : Ω → ℝ} (hX : MemLp X 3 Pprob) : Integrable X Pprob :=
  (hX.mono_exponent (by norm_num)).integrable le_rfl

private lemma integrable_sq_of_memLp_three {Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω}
    [IsProbabilityMeasure Pprob] {X : Ω → ℝ} (hX : MemLp X 3 Pprob) :
    Integrable (fun ω ↦ X ω ^ 2) Pprob :=
  (hX.mono_exponent (by norm_num)).integrable_sq

private lemma integrable_abs_cube_of_memLp_three {Ω : Type*} [MeasurableSpace Ω]
    {Pprob : Measure Ω} {X : Ω → ℝ} (hX : MemLp X 3 Pprob) :
    Integrable (fun ω ↦ |X ω| ^ 3) Pprob :=
  (hX.integrable_norm_rpow (by norm_num) (by norm_num)).congr
    (Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs])

private lemma integrable_cube_of_memLp_three {Ω : Type*} [MeasurableSpace Ω]
    {Pprob : Measure Ω} {X : Ω → ℝ} (hX : MemLp X 3 Pprob) :
    Integrable (fun ω ↦ X ω ^ 3) Pprob :=
  (integrable_abs_cube_of_memLp_three hX).mono' (hX.aestronglyMeasurable.pow 3)
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_pow])

private lemma integral_affine_eq {Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω}
    [IsProbabilityMeasure Pprob] {X : Ω → ℝ} (hX : MemLp X 3 Pprob)
    (hX1 : ∫ ω, X ω ∂Pprob = 0) (a b : ℝ) : ∫ ω, (a + X ω * b) ∂Pprob = a := by
  rw [integral_add (integrable_const a) ((integrable_of_memLp_three hX).mul_const b),
    integral_const, probReal_univ, one_smul, integral_mul_const, hX1, zero_mul, add_zero]

private lemma integral_affine_sq_eq {Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω}
    [IsProbabilityMeasure Pprob] {X : Ω → ℝ} (hX : MemLp X 3 Pprob)
    (hX1 : ∫ ω, X ω ∂Pprob = 0) (a b : ℝ) :
    ∫ ω, (a + X ω * b) ^ 2 ∂Pprob = a ^ 2 + b ^ 2 * ∫ ω, X ω ^ 2 ∂Pprob := by
  have h1 := (integrable_of_memLp_three hX).const_mul (2 * a * b)
  have h2 := (integrable_sq_of_memLp_three hX).const_mul (b ^ 2)
  rw [show (fun ω ↦ (a + X ω * b) ^ 2) = fun ω ↦ (a ^ 2 + 2 * a * b * X ω) + b ^ 2 * X ω ^ 2 from
      funext fun _ ↦ by ring,
    integral_add (f := fun ω ↦ a ^ 2 + 2 * a * b * X ω) (g := fun ω ↦ b ^ 2 * X ω ^ 2)
      ((integrable_const (a ^ 2)).add h1) h2,
    integral_add (f := fun _ : Ω ↦ a ^ 2) (g := fun ω ↦ 2 * a * b * X ω)
      (integrable_const (a ^ 2)) h1,
    integral_const, probReal_univ, one_smul, integral_const_mul, hX1, mul_zero, add_zero,
    integral_const_mul]

private lemma integral_affine_cube_eq {Ω : Type*} [MeasurableSpace Ω] {Pprob : Measure Ω}
    [IsProbabilityMeasure Pprob] {X : Ω → ℝ} (hX : MemLp X 3 Pprob)
    (hX1 : ∫ ω, X ω ∂Pprob = 0) (a b : ℝ) :
    ∫ ω, (a + X ω * b) ^ 3 ∂Pprob =
      a ^ 3 + 3 * a * b ^ 2 * (∫ ω, X ω ^ 2 ∂Pprob) + b ^ 3 * ∫ ω, X ω ^ 3 ∂Pprob := by
  have h1 := (integrable_of_memLp_three hX).const_mul (3 * a ^ 2 * b)
  have h2 := (integrable_sq_of_memLp_three hX).const_mul (3 * a * b ^ 2)
  have h3 := (integrable_cube_of_memLp_three hX).const_mul (b ^ 3)
  rw [show (fun ω ↦ (a + X ω * b) ^ 3) =
      fun ω ↦ ((a ^ 3 + 3 * a ^ 2 * b * X ω) + 3 * a * b ^ 2 * X ω ^ 2) + b ^ 3 * X ω ^ 3 from
      funext fun _ ↦ by ring,
    integral_add (f := fun ω ↦ (a ^ 3 + 3 * a ^ 2 * b * X ω) + 3 * a * b ^ 2 * X ω ^ 2)
      (g := fun ω ↦ b ^ 3 * X ω ^ 3) (((integrable_const (a ^ 3)).add h1).add h2) h3,
    integral_add (f := fun ω ↦ a ^ 3 + 3 * a ^ 2 * b * X ω)
      (g := fun ω ↦ 3 * a * b ^ 2 * X ω ^ 2) ((integrable_const (a ^ 3)).add h1) h2,
    integral_add (f := fun _ : Ω ↦ a ^ 3) (g := fun ω ↦ 3 * a ^ 2 * b * X ω)
      (integrable_const (a ^ 3)) h1,
    integral_const, probReal_univ, one_smul, integral_const_mul, hX1, mul_zero, add_zero,
    integral_const_mul, integral_const_mul]

/-- Exact first moment $\langle c' - c \rangle = -\mu L_\epsilon(c)$. -/
theorem integral_contactIncrement {Ω : Type*} [MeasurableSpace Ω] (Pprob : Measure Ω)
    [IsProbabilityMeasure Pprob] {η : Ω → ℝ} (ε μ δ cBar c : ℝ)
    (hηLp : MemLp η 3 Pprob) (hη1 : ∫ ω, η ω ∂Pprob = 0) :
    ∫ ω, contactIncrement ε μ δ cBar c (η ω) ∂Pprob = -μ * contactLossFun ε μ δ cBar c := by
  simp_rw [contactIncrement_apply]
  exact integral_affine_eq hηLp hη1 (-μ * contactLossFun ε μ δ cBar c) c

/-- Exact first moment $\langle v' - v \rangle = \epsilon \alpha E(v, v_*, c, c_*)$. -/
theorem integral_opinionIncrement {Ω : Type*} [MeasurableSpace Ω] (Pprob : Measure Ω)
    [IsProbabilityMeasure Pprob] {ξ : Ω → ℝ} (ε α : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (v vStar c cStar : ℝ)
    (hξLp : MemLp ξ 3 Pprob) (hξ1 : ∫ ω, ξ ω ∂Pprob = 0) :
    ∫ ω, opinionIncrement ε α P D v vStar c cStar (ξ ω) ∂Pprob =
      ε * α * opinionDriftKernel P v vStar c cStar := by
  simp_rw [opinionIncrement_apply]
  exact integral_affine_eq hξLp hξ1 (ε * α * opinionDriftKernel P v vStar c cStar) (D v c)

/-- Exact second moment $\langle (c' - c)^2 \rangle = \mu^2 L_\epsilon(c)^2 + \epsilon \nu^2 c^2$.
-/
theorem integral_contactIncrement_sq {Ω : Type*} [MeasurableSpace Ω] (Pprob : Measure Ω)
    [IsProbabilityMeasure Pprob] {η : Ω → ℝ} (ε μ δ cBar c ν : ℝ)
    (hηLp : MemLp η 3 Pprob) (hη1 : ∫ ω, η ω ∂Pprob = 0)
    (hη2 : ∫ ω, η ω ^ 2 ∂Pprob = ε * ν ^ 2) :
    ∫ ω, contactIncrement ε μ δ cBar c (η ω) ^ 2 ∂Pprob =
      μ ^ 2 * contactLossFun ε μ δ cBar c ^ 2 + ε * ν ^ 2 * c ^ 2 := by
  simp_rw [contactIncrement_apply]; rw [integral_affine_sq_eq hηLp hη1, hη2]; ring

/-- Exact second moment $\langle (v' - v)^2 \rangle =
\epsilon^2 \alpha^2 E^2 + \epsilon \sigma^2 D^2$. -/
theorem integral_opinionIncrement_sq {Ω : Type*} [MeasurableSpace Ω] (Pprob : Measure Ω)
    [IsProbabilityMeasure Pprob] {ξ : Ω → ℝ} (ε α σ : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (v vStar c cStar : ℝ)
    (hξLp : MemLp ξ 3 Pprob) (hξ1 : ∫ ω, ξ ω ∂Pprob = 0)
    (hξ2 : ∫ ω, ξ ω ^ 2 ∂Pprob = ε * σ ^ 2) :
    ∫ ω, opinionIncrement ε α P D v vStar c cStar (ξ ω) ^ 2 ∂Pprob =
      ε ^ 2 * α ^ 2 * opinionDriftKernel P v vStar c cStar ^ 2 + ε * σ ^ 2 * D v c ^ 2 := by
  simp_rw [opinionIncrement_apply]; rw [integral_affine_sq_eq hξLp hξ1, hξ2]; ring

/-- Exact mixed second moment $\langle (c' - c)(v' - v) \rangle =
-\epsilon \alpha \mu L_\epsilon(c) E(v, v_*, c, c_*)$ under independent noises $\xi \perp \eta$. -/
theorem integral_contactIncrement_mul_opinionIncrement {Ω : Type*} [MeasurableSpace Ω]
    (Pprob : Measure Ω) [IsProbabilityMeasure Pprob] {ξ η : Ω → ℝ} (ε α μ δ cBar : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (v vStar c cStar : ℝ)
    (hIndep : IndepFun ξ η Pprob) (hξLp : MemLp ξ 3 Pprob) (hηLp : MemLp η 3 Pprob)
    (hξ1 : ∫ ω, ξ ω ∂Pprob = 0) (hη1 : ∫ ω, η ω ∂Pprob = 0) :
    ∫ ω, contactIncrement ε μ δ cBar c (η ω) *
        opinionIncrement ε α P D v vStar c cStar (ξ ω) ∂Pprob =
      -ε * α * μ * contactLossFun ε μ δ cBar c * opinionDriftKernel P v vStar c cStar := by
  rw [hIndep.symm.integral_fun_comp_mul_comp hηLp.aestronglyMeasurable.aemeasurable
    hξLp.aestronglyMeasurable.aemeasurable
    (measurable_contactIncrement ε μ δ cBar c).aestronglyMeasurable
    (measurable_opinionIncrement ε α P D v vStar c cStar).aestronglyMeasurable,
    integral_contactIncrement Pprob ε μ δ cBar c hηLp hη1,
    integral_opinionIncrement Pprob ε α P D v vStar c cStar hξLp hξ1]
  ring

/-- Exact third moment $\langle (c' - c)^3 \rangle = -\mu^3 L_\epsilon(c)^3 +
\epsilon^{3/2}\varkappa c^3 - 3\epsilon \mu \nu^2 L_\epsilon(c) c^2$. -/
theorem integral_contactIncrement_cube {Ω : Type*} [MeasurableSpace Ω] (Pprob : Measure Ω)
    [IsProbabilityMeasure Pprob] {η : Ω → ℝ} (ε μ δ cBar c ν varkappa : ℝ)
    (hηLp : MemLp η 3 Pprob) (hη1 : ∫ ω, η ω ∂Pprob = 0)
    (hη2 : ∫ ω, η ω ^ 2 ∂Pprob = ε * ν ^ 2)
    (hη3 : ∫ ω, η ω ^ 3 ∂Pprob = ε ^ (3 / 2 : ℝ) * varkappa) :
    ∫ ω, contactIncrement ε μ δ cBar c (η ω) ^ 3 ∂Pprob =
      -μ ^ 3 * contactLossFun ε μ δ cBar c ^ 3 + ε ^ (3 / 2 : ℝ) * varkappa * c ^ 3 -
        3 * ε * μ * ν ^ 2 * contactLossFun ε μ δ cBar c * c ^ 2 := by
  simp_rw [contactIncrement_apply]; rw [integral_affine_cube_eq hηLp hη1, hη2, hη3]; ring

/-- Exact third moment $\langle (v' - v)^3 \rangle = \epsilon^3 \alpha^3 E^3 +
\epsilon^{3/2}\varrho D^3 + 3\epsilon^2 \alpha \sigma^2 E D^2$. -/
theorem integral_opinionIncrement_cube {Ω : Type*} [MeasurableSpace Ω] (Pprob : Measure Ω)
    [IsProbabilityMeasure Pprob] {ξ : Ω → ℝ} (ε α σ varrho : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (v vStar c cStar : ℝ)
    (hξLp : MemLp ξ 3 Pprob) (hξ1 : ∫ ω, ξ ω ∂Pprob = 0)
    (hξ2 : ∫ ω, ξ ω ^ 2 ∂Pprob = ε * σ ^ 2)
    (hξ3 : ∫ ω, ξ ω ^ 3 ∂Pprob = ε ^ (3 / 2 : ℝ) * varrho) :
    ∫ ω, opinionIncrement ε α P D v vStar c cStar (ξ ω) ^ 3 ∂Pprob =
      ε ^ 3 * α ^ 3 * opinionDriftKernel P v vStar c cStar ^ 3 +
        ε ^ (3 / 2 : ℝ) * varrho * D v c ^ 3 +
        3 * ε ^ 2 * α * σ ^ 2 * opinionDriftKernel P v vStar c cStar * D v c ^ 2 := by
  simp_rw [opinionIncrement_apply]; rw [integral_affine_cube_eq hξLp hξ1, hξ2, hξ3]; ring

/-- Exact mixed third moment $\langle (c' - c)^2 (v' - v) \rangle =
\epsilon \alpha E(v, v_*, c, c_*)(\mu^2 L_\epsilon(c)^2 + \epsilon \nu^2 c^2)$. -/
theorem integral_contactIncrement_sq_mul_opinionIncrement {Ω : Type*} [MeasurableSpace Ω]
    (Pprob : Measure Ω) [IsProbabilityMeasure Pprob] {ξ η : Ω → ℝ} (ε α μ δ cBar ν : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (v vStar c cStar : ℝ)
    (hIndep : IndepFun ξ η Pprob) (hξLp : MemLp ξ 3 Pprob) (hηLp : MemLp η 3 Pprob)
    (hξ1 : ∫ ω, ξ ω ∂Pprob = 0) (hη1 : ∫ ω, η ω ∂Pprob = 0)
    (hη2 : ∫ ω, η ω ^ 2 ∂Pprob = ε * ν ^ 2) :
    ∫ ω, contactIncrement ε μ δ cBar c (η ω) ^ 2 *
        opinionIncrement ε α P D v vStar c cStar (ξ ω) ∂Pprob =
      ε * α * opinionDriftKernel P v vStar c cStar *
        (μ ^ 2 * contactLossFun ε μ δ cBar c ^ 2 + ε * ν ^ 2 * c ^ 2) := by
  rw [hIndep.symm.integral_fun_comp_mul_comp hηLp.aestronglyMeasurable.aemeasurable
    hξLp.aestronglyMeasurable.aemeasurable
    ((measurable_contactIncrement ε μ δ cBar c).pow_const 2).aestronglyMeasurable
    (measurable_opinionIncrement ε α P D v vStar c cStar).aestronglyMeasurable,
    integral_contactIncrement_sq Pprob ε μ δ cBar c ν hηLp hη1 hη2,
    integral_opinionIncrement Pprob ε α P D v vStar c cStar hξLp hξ1]
  ring

/-- Exact mixed third moment $\langle (c' - c)(v' - v)^2 \rangle =
-\mu L_\epsilon(c)(\epsilon^2 \alpha^2 E^2 + \epsilon \sigma^2 D^2)$. -/
theorem integral_contactIncrement_mul_opinionIncrement_sq {Ω : Type*} [MeasurableSpace Ω]
    (Pprob : Measure Ω) [IsProbabilityMeasure Pprob] {ξ η : Ω → ℝ} (ε α μ δ cBar σ : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (v vStar c cStar : ℝ)
    (hIndep : IndepFun ξ η Pprob) (hξLp : MemLp ξ 3 Pprob) (hηLp : MemLp η 3 Pprob)
    (hξ1 : ∫ ω, ξ ω ∂Pprob = 0) (hξ2 : ∫ ω, ξ ω ^ 2 ∂Pprob = ε * σ ^ 2)
    (hη1 : ∫ ω, η ω ∂Pprob = 0) :
    ∫ ω, contactIncrement ε μ δ cBar c (η ω) *
        opinionIncrement ε α P D v vStar c cStar (ξ ω) ^ 2 ∂Pprob =
      -μ * contactLossFun ε μ δ cBar c *
        (ε ^ 2 * α ^ 2 * opinionDriftKernel P v vStar c cStar ^ 2 + ε * σ ^ 2 * D v c ^ 2) := by
  rw [hIndep.symm.integral_fun_comp_mul_comp hηLp.aestronglyMeasurable.aemeasurable
    hξLp.aestronglyMeasurable.aemeasurable
    (measurable_contactIncrement ε μ δ cBar c).aestronglyMeasurable
    ((measurable_opinionIncrement ε α P D v vStar c cStar).pow_const 2).aestronglyMeasurable,
    integral_contactIncrement Pprob ε μ δ cBar c hηLp hη1,
    integral_opinionIncrement_sq Pprob ε α σ P D v vStar c cStar hξLp hξ1 hξ2]

/-! ### Bivariate second-order Taylor polynomial and mixed-derivative counterexample -/

/-- Exact repaired second-order bivariate Taylor polynomial of $\varphi(v', c') - \varphi(v, c)$
around $(v, c)$, including the binomial factor $2$ on $\partial_{vc}\varphi$. -/
noncomputable def bivariateSecondOrderTaylor (φ : ℝ × ℝ → ℝ) (v c Δv Δc : ℝ) : ℝ :=
  deriv (fun w ↦ φ (w, c)) v * Δv + deriv (fun y ↦ φ (v, y)) c * Δc +
    (1 / 2) * iteratedDeriv 2 (fun w ↦ φ (w, c)) v * Δv ^ 2 +
    (1 / 2) * iteratedDeriv 2 (fun y ↦ φ (v, y)) c * Δc ^ 2 +
    deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) c) v * (Δv * Δc)

theorem bivariateSecondOrderTaylor_def (φ : ℝ × ℝ → ℝ) (v c Δv Δc : ℝ) :
    bivariateSecondOrderTaylor φ v c Δv Δc =
      deriv (fun w ↦ φ (w, c)) v * Δv + deriv (fun y ↦ φ (v, y)) c * Δc +
        (1 / 2) * iteratedDeriv 2 (fun w ↦ φ (w, c)) v * Δv ^ 2 +
        (1 / 2) * iteratedDeriv 2 (fun y ↦ φ (v, y)) c * Δc ^ 2 +
        deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) c) v * (Δv * Δc) := by rfl

/-- Repaired expected second-order Taylor increment of $\varphi(v', c') - \varphi(v, c)$ under
quasi-invariant scaling. -/
noncomputable def expectedTaylorMain (ε α μ δ cBar σ ν : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (v vStar c cStar : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  ε * (α * opinionDriftKernel P v vStar c cStar * deriv (fun w ↦ φ (w, c)) v -
        μ * (contactLossFun ε μ δ cBar c / ε) * deriv (fun y ↦ φ (v, y)) c +
        (1 / 2) * σ ^ 2 * D v c ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, c)) v +
        (1 / 2) * ν ^ 2 * c ^ 2 * iteratedDeriv 2 (fun y ↦ φ (v, y)) c) +
    (ε ^ 2 / 2) *
      (α ^ 2 * opinionDriftKernel P v vStar c cStar ^ 2 *
          iteratedDeriv 2 (fun w ↦ φ (w, c)) v +
        μ ^ 2 * (contactLossFun ε μ δ cBar c / ε) ^ 2 *
          iteratedDeriv 2 (fun y ↦ φ (v, y)) c -
        2 * μ * α * (contactLossFun ε μ δ cBar c / ε) *
          opinionDriftKernel P v vStar c cStar *
          deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) c) v)

theorem expectedTaylorMain_def (ε α μ δ cBar σ ν : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (v vStar c cStar : ℝ) (φ : ℝ × ℝ → ℝ) :
    expectedTaylorMain ε α μ δ cBar σ ν P D v vStar c cStar φ =
      ε * (α * opinionDriftKernel P v vStar c cStar * deriv (fun w ↦ φ (w, c)) v -
            μ * (contactLossFun ε μ δ cBar c / ε) * deriv (fun y ↦ φ (v, y)) c +
            (1 / 2) * σ ^ 2 * D v c ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, c)) v +
            (1 / 2) * ν ^ 2 * c ^ 2 * iteratedDeriv 2 (fun y ↦ φ (v, y)) c) +
        (ε ^ 2 / 2) *
          (α ^ 2 * opinionDriftKernel P v vStar c cStar ^ 2 *
              iteratedDeriv 2 (fun w ↦ φ (w, c)) v +
            μ ^ 2 * (contactLossFun ε μ δ cBar c / ε) ^ 2 *
              iteratedDeriv 2 (fun y ↦ φ (v, y)) c -
            2 * μ * α * (contactLossFun ε μ δ cBar c / ε) *
              opinionDriftKernel P v vStar c cStar *
              deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) c) v) := by rfl

/-- Literal second-order Taylor display from the source, omitting the factor $2$ on the mixed
partial derivative inside $\frac{\epsilon^2}{2}(\dots)$. -/
noncomputable def literalTaylorMain (ε α μ δ cBar σ ν : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (v vStar c cStar : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  ε * (α * opinionDriftKernel P v vStar c cStar * deriv (fun w ↦ φ (w, c)) v -
        μ * (contactLossFun ε μ δ cBar c / ε) * deriv (fun y ↦ φ (v, y)) c +
        (1 / 2) * σ ^ 2 * D v c ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, c)) v +
        (1 / 2) * ν ^ 2 * c ^ 2 * iteratedDeriv 2 (fun y ↦ φ (v, y)) c) +
    (ε ^ 2 / 2) *
      (α ^ 2 * opinionDriftKernel P v vStar c cStar ^ 2 *
          iteratedDeriv 2 (fun w ↦ φ (w, c)) v +
        μ ^ 2 * (contactLossFun ε μ δ cBar c / ε) ^ 2 *
          iteratedDeriv 2 (fun y ↦ φ (v, y)) c -
        μ * α * (contactLossFun ε μ δ cBar c / ε) * opinionDriftKernel P v vStar c cStar *
          deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) c) v)

theorem literalTaylorMain_def (ε α μ δ cBar σ ν : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (v vStar c cStar : ℝ) (φ : ℝ × ℝ → ℝ) :
    literalTaylorMain ε α μ δ cBar σ ν P D v vStar c cStar φ =
      ε * (α * opinionDriftKernel P v vStar c cStar * deriv (fun w ↦ φ (w, c)) v -
            μ * (contactLossFun ε μ δ cBar c / ε) * deriv (fun y ↦ φ (v, y)) c +
            (1 / 2) * σ ^ 2 * D v c ^ 2 * iteratedDeriv 2 (fun w ↦ φ (w, c)) v +
            (1 / 2) * ν ^ 2 * c ^ 2 * iteratedDeriv 2 (fun y ↦ φ (v, y)) c) +
        (ε ^ 2 / 2) *
          (α ^ 2 * opinionDriftKernel P v vStar c cStar ^ 2 *
              iteratedDeriv 2 (fun w ↦ φ (w, c)) v +
            μ ^ 2 * (contactLossFun ε μ δ cBar c / ε) ^ 2 *
              iteratedDeriv 2 (fun y ↦ φ (v, y)) c -
            μ * α * (contactLossFun ε μ δ cBar c / ε) * opinionDriftKernel P v vStar c cStar *
              deriv (fun w ↦ deriv (fun y ↦ φ (w, y)) c) v) := by rfl

/-- Exact difference $\mathbb{E}[\varphi(v', c') - \varphi(v, c)] - \text{expectedTaylorMain}$
defining the remainder $R_\epsilon$. -/
noncomputable def taylorRemainder {Ω : Type*} [MeasurableSpace Ω] (Pprob : Measure Ω)
    (ξ η : Ω → ℝ) (ε α μ δ cBar σ ν : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (v vStar c cStar : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  (∫ ω, (φ (opinionPost (ε * α) P D v vStar c cStar (ξ ω),
              rescaledContactPost ε μ δ cBar c (η ω)) - φ (v, c)) ∂Pprob) -
    expectedTaylorMain ε α μ δ cBar σ ν P D v vStar c cStar φ

theorem taylorRemainder_def {Ω : Type*} [MeasurableSpace Ω] (Pprob : Measure Ω)
    (ξ η : Ω → ℝ) (ε α μ δ cBar σ ν : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (v vStar c cStar : ℝ) (φ : ℝ × ℝ → ℝ) :
    taylorRemainder Pprob ξ η ε α μ δ cBar σ ν P D v vStar c cStar φ =
      (∫ ω, (φ (opinionPost (ε * α) P D v vStar c cStar (ξ ω),
                  rescaledContactPost ε μ δ cBar c (η ω)) - φ (v, c)) ∂Pprob) -
        expectedTaylorMain ε α μ δ cBar σ ν P D v vStar c cStar φ := by rfl

/-- Counterexample for the mixed-derivative coefficient in the bivariate second-order Taylor
expansion: on $\varphi(v, c) = v c$ with $\xi = \eta = 0$, $\varphi(v', c') - \varphi(v, c)$ matches
`expectedTaylorMain` identically and differs from `literalTaylorMain` by
$-\frac{1}{2}\epsilon \mu \alpha L_\epsilon(c) E$. -/
theorem taylorExpansion_mixed_coeff_discrepancy :
    let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
    (∀ (ε α μ δ cBar v vStar c cStar : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ),
      ε ≠ 0 →
      φ (opinionPost (ε * α) P D v vStar c cStar 0, rescaledContactPost ε μ δ cBar c 0) -
          φ (v, c) =
        expectedTaylorMain ε α μ δ cBar 0 0 P D v vStar c cStar φ ∧
      expectedTaylorMain ε α μ δ cBar 0 0 P D v vStar c cStar φ -
          literalTaylorMain ε α μ δ cBar 0 0 P D v vStar c cStar φ =
        -(1 / 2) * ε * μ * α * contactLossFun ε μ δ cBar c *
          opinionDriftKernel P v vStar c cStar) ∧
    (let P : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 1
     let D : ℝ → ℝ → ℝ := fun _ _ ↦ 0
     φ (opinionPost (1 * (1 / 2)) P D 0 1 2 1 0, rescaledContactPost 1 (1 / 2) 1 1 2 0) -
         φ (0, 2) =
       expectedTaylorMain 1 (1 / 2) (1 / 2) 1 1 0 0 P D 0 1 2 1 φ ∧
     φ (opinionPost (1 * (1 / 2)) P D 0 1 2 1 0, rescaledContactPost 1 (1 / 2) 1 1 2 0) -
         φ (0, 2) ≠
       literalTaylorMain 1 (1 / 2) (1 / 2) 1 1 0 0 P D 0 1 2 1 φ) := by
  intro φ
  have h1 : ∀ w y : ℝ, deriv (fun u ↦ φ (u, y)) w = y := fun w y ↦ by
    dsimp only [φ]
    exact (((hasDerivAt_id w).mul_const y).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv.trans (one_mul y)
  have h2 : ∀ w y : ℝ, deriv (fun z ↦ φ (w, z)) y = w := fun w y ↦ by
    dsimp only [φ]
    exact (((hasDerivAt_id y).const_mul w).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv.trans (mul_one w)
  have h11 : ∀ w y : ℝ, iteratedDeriv 2 (fun u ↦ φ (u, y)) w = 0 := fun w y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun u ↦ φ (u, y)) = fun _ ↦ y from
      funext (fun u ↦ h1 u y)]; simp
  have h22 : ∀ w y : ℝ, iteratedDeriv 2 (fun z ↦ φ (w, z)) y = 0 := fun w y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun z ↦ φ (w, z)) = fun _ ↦ w from
      funext (fun z ↦ h2 w z)]; simp
  have h12 : ∀ w y : ℝ, deriv (fun u ↦ deriv (fun z ↦ φ (u, z)) y) w = 1 := fun w y ↦ by
    rw [show (fun u ↦ deriv (fun z ↦ φ (u, z)) y) = fun u ↦ u from funext (fun u ↦ h2 u y)]; simp
  have hgen : ∀ (ε α μ δ cBar v vStar c cStar : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ),
      ε ≠ 0 →
      φ (opinionPost (ε * α) P D v vStar c cStar 0, rescaledContactPost ε μ δ cBar c 0) -
          φ (v, c) =
        expectedTaylorMain ε α μ δ cBar 0 0 P D v vStar c cStar φ ∧
      expectedTaylorMain ε α μ δ cBar 0 0 P D v vStar c cStar φ -
          literalTaylorMain ε α μ δ cBar 0 0 P D v vStar c cStar φ =
        -(1 / 2) * ε * μ * α * contactLossFun ε μ δ cBar c *
          opinionDriftKernel P v vStar c cStar := by
    intro ε α μ δ cBar v vStar c cStar P D hε
    dsimp only [φ, expectedTaylorMain, literalTaylorMain]
    rw [h1 v c, h2 v c, h11 v c, h22 v c, h12 v c,
      opinionPost_apply, rescaledContactPost_def, opinionDriftKernel_apply]
    have hL : c * rescaledValueFun ε μ δ (c / cBar) = μ * contactLossFun ε μ δ cBar c :=
      (mul_contactLossFun ε μ δ cBar c).symm
    constructor
    · field_simp [hε]; linarith [show 2 * (c * rescaledValueFun ε μ δ (c / cBar) *
        (v + ε * α * P v vStar c cStar * (vStar - v))) =
        2 * (μ * contactLossFun ε μ δ cBar c *
        (v + ε * α * P v vStar c cStar * (vStar - v))) by rw [hL]]
    · field_simp [hε]; ring
  refine ⟨hgen, ?_⟩
  intro P D
  obtain ⟨heq, hdiff⟩ := hgen 1 (1 / 2) (1 / 2) 1 1 0 1 2 1 P D one_ne_zero
  refine ⟨heq, fun hne ↦ ?_⟩
  have hLpos : 0 < contactLossFun 1 (1 / 2) 1 1 2 := by
    rw [contactLossFun_def]
    have hexp : Real.exp (1 * ((2 / 1 : ℝ) ^ (-(1 : ℝ)) - 1) / 1) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    have hexp0 : 0 < Real.exp (1 * ((2 / 1 : ℝ) ^ (-(1 : ℝ)) - 1) / 1) := Real.exp_pos _
    exact div_pos (by linarith) (by linarith)
  have hE : opinionDriftKernel P 0 1 2 1 = 1 := by simp [opinionDriftKernel_apply, P]
  have hzero : expectedTaylorMain 1 (1 / 2) (1 / 2) 1 1 0 0 P D 0 1 2 1 φ -
      literalTaylorMain 1 (1 / 2) (1 / 2) 1 1 0 0 P D 0 1 2 1 φ = 0 := by
    rw [← heq, hne, sub_self]
  rw [hdiff, hE] at hzero; linarith

end Papers.arxiv_2307_00906
