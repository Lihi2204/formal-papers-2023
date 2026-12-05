module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Benettin, Giuseppe Orsatti,
   Antonio Ponno, "On the role of the Integrable Toda model in one-dimensional molecular
   dynamics", arXiv:2307.00596 (v1), https://arxiv.org/abs/2307.00596v1, DOI:
   https://doi.org/10.1007/s10955-023-03147-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Generic-Minimum Analytic Potentials, Positive-Scale Affine Group, and Normal-Form Definitions

Foundational definitions and algebraic/analytic API for Giancarlo Benettin, Giuseppe Orsatti, and
Antonio Ponno, *On the role of the integrable Toda model in one-dimensional molecular dynamics*
(`arXiv:2307.00596v1`), Section 2.1.

## Main declarations

- **Generic-minimum analytic potentials**: `IsGenericMinimumAt`, `isGenericMinimumAt_iff`,
  `IsGenericMinimumAt.contDiffAt`, `IsGenericMinimumAt.differentiableAt`,
  `IsGenericMinimumAt.iteratedDeriv_two_ne_zero`, `IsStrictLocalMin`, `isStrictLocalMin_iff`,
  `IsGenericMinimumAt.isStrictLocalMin`, `IsGenericMinimumAt.isLocalMin`.
- **Positive-scale affine group action**: `AffinePotentialTransform`,
  `instGroupAffinePotentialTransform`, `instMulActionAffinePotentialTransform`,
  `IsAffinePotentialEquiv`, `equivalence_isAffinePotentialEquiv`, `affinePotentialSetoid`,
  `IsLocalAffinePotentialEquiv`, `isLocalAffinePotentialEquiv_refl`,
  `isLocalAffinePotentialEquiv_symm`, `isLocalAffinePotentialEquiv_trans`,
  `iteratedDeriv_smul_affinePotentialTransform`, `deriv_smul_affinePotentialTransform`,
  `analyticAt_smul_iff`, `isGenericMinimumAt_smul_iff`.
- **Normal-form definitions**: `IsLambdaNormalForm`, `isLambdaNormalForm_iff`,
  `normalizerTransform`, `lambdaNormalForm`, `potentialInvariantCoeff`,
  `potentialInvariantCoeff_eq_pow`.

## Source correspondence (`role_of_toda.tex`, `arXiv:2307.00596v1`)

- Section 2.1: `IsGenericMinimumAt`,
  `AffinePotentialTransform`, `IsAffinePotentialEquiv`, `IsLocalAffinePotentialEquiv`,
  `IsLambdaNormalForm`, `normalizerTransform`, `lambdaNormalForm`, `potentialInvariantCoeff`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff BigOperators

namespace Papers.arxiv_2307_00596

/-! ### 1. Generic-Minimum Analytic Potentials -/

section GenericMinimum

/-- An analytic potential `f : ℝ → ℝ` has a **generic minimum** at `a` if `f` is analytic at `a`,
`f'(a) = 0`, `f''(a) > 0`, and `f'''(a) ≠ 0`. -/
structure IsGenericMinimumAt (f : ℝ → ℝ) (a : ℝ) : Prop where
  /-- `f` is real-analytic at `a`. -/
  analyticAt : AnalyticAt ℝ f a
  /-- First derivative vanishes at `a`. -/
  deriv_eq_zero : deriv f a = 0
  /-- Second derivative is strictly positive at `a`. -/
  iteratedDeriv_two_pos : 0 < iteratedDeriv 2 f a
  /-- Third derivative is nonzero at `a`. -/
  iteratedDeriv_three_ne_zero : iteratedDeriv 3 f a ≠ 0

/-- Characterization of `IsGenericMinimumAt`. -/
theorem isGenericMinimumAt_iff {f : ℝ → ℝ} {a : ℝ} :
    IsGenericMinimumAt f a ↔
      AnalyticAt ℝ f a ∧ deriv f a = 0 ∧
        0 < iteratedDeriv 2 f a ∧ iteratedDeriv 3 f a ≠ 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Every generic-minimum potential is `C^n` at `a` for any `n : ℕ∞ω`. -/
theorem IsGenericMinimumAt.contDiffAt {f : ℝ → ℝ} {a : ℝ} (hf : IsGenericMinimumAt f a)
    (n : ℕ∞ω) : ContDiffAt ℝ n f a :=
  hf.analyticAt.contDiffAt

/-- Every generic-minimum potential is differentiable at `a`. -/
theorem IsGenericMinimumAt.differentiableAt {f : ℝ → ℝ} {a : ℝ} (hf : IsGenericMinimumAt f a) :
    DifferentiableAt ℝ f a :=
  hf.analyticAt.differentiableAt

/-- The second derivative at a generic minimum is nonzero. -/
theorem IsGenericMinimumAt.iteratedDeriv_two_ne_zero {f : ℝ → ℝ} {a : ℝ}
    (hf : IsGenericMinimumAt f a) : iteratedDeriv 2 f a ≠ 0 :=
  hf.iteratedDeriv_two_pos.ne'

/-- `f a < f x` for all `x ≠ a` in a neighborhood of a generic minimum `a`. -/
def IsStrictLocalMin (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ᶠ x in 𝓝[≠] a, f a < f x

theorem isStrictLocalMin_def (f : ℝ → ℝ) (a : ℝ) :
    IsStrictLocalMin f a = (∀ᶠ x in 𝓝[≠] a, f a < f x) := by rfl

@[simp, grind =]
theorem isStrictLocalMin_iff {f : ℝ → ℝ} {a : ℝ} :
    IsStrictLocalMin f a ↔ ∀ᶠ x in 𝓝 a, x ≠ a → f a < f x := by
  simp [isStrictLocalMin_def, eventually_nhdsWithin_iff]

/-- Every strict local minimum is a local minimum (`IsLocalMin`). -/
theorem IsStrictLocalMin.isLocalMin {f : ℝ → ℝ} {a : ℝ} (h : IsStrictLocalMin f a) :
    IsLocalMin f a :=
  (isStrictLocalMin_iff.mp h).mono fun _ hx ↦
    (eq_or_ne _ a).elim (fun h' ↦ h' ▸ le_rfl) fun h' ↦ (hx h').le

/-- Every generic minimum is a strict local minimum. -/
theorem IsGenericMinimumAt.isStrictLocalMin {f : ℝ → ℝ} {a : ℝ}
    (hf : IsGenericMinimumAt f a) : IsStrictLocalMin f a := by
  have h2 : 0 < deriv (deriv f) a := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hf.iteratedDeriv_two_pos
  exact TauCeti.eventually_lt_of_deriv_deriv_pos h2 hf.deriv_eq_zero hf.analyticAt.continuousAt

/-- Every generic minimum is a local minimum (`IsLocalMin`). -/
theorem IsGenericMinimumAt.isLocalMin {f : ℝ → ℝ} {a : ℝ}
    (hf : IsGenericMinimumAt f a) : IsLocalMin f a :=
  hf.isStrictLocalMin.isLocalMin

end GenericMinimum

/-! ### 2. Positive-Scale Affine Potential Transformations -/

section AffineGroup

/-- Positive-scale affine transformation `(g • f) ξ = scale * f (argScale * ξ + argShift) + shift`
with `0 < scale` and `argScale ≠ 0`. -/
@[ext]
structure AffinePotentialTransform where
  /-- Outer positive vertical scale `A > 0`. -/
  scale : ℝ
  /-- Outer additive energy offset `B`. -/
  shift : ℝ
  /-- Inner non-zero horizontal coordinate scale `C ≠ 0`. -/
  argScale : ℝ
  /-- Inner horizontal coordinate translation `D`. -/
  argShift : ℝ
  /-- Positivity of the vertical scale `A`. -/
  scale_pos : 0 < scale
  /-- Non-vanishing of the horizontal scale `C`. -/
  argScale_ne_zero : argScale ≠ 0

/-- Positive scale `g.scale` is nonzero. -/
theorem affinePotentialTransform_scale_ne_zero (g : AffinePotentialTransform) :
    g.scale ≠ 0 :=
  g.scale_pos.ne'

/-- Identity element of `AffinePotentialTransform`. -/
noncomputable instance : One AffinePotentialTransform where
  one := ⟨1, 0, 1, 0, one_pos, one_ne_zero⟩

/-- Composition product on `AffinePotentialTransform`. -/
noncomputable instance : Mul AffinePotentialTransform where
  mul g₂ g₁ := ⟨g₂.scale * g₁.scale, g₂.scale * g₁.shift + g₂.shift,
    g₁.argScale * g₂.argScale, g₁.argScale * g₂.argShift + g₁.argShift,
    mul_pos g₂.scale_pos g₁.scale_pos, mul_ne_zero g₁.argScale_ne_zero g₂.argScale_ne_zero⟩

/-- Inverse element in `AffinePotentialTransform`. -/
noncomputable instance : Inv AffinePotentialTransform where
  inv g := ⟨g.scale⁻¹, -g.scale⁻¹ * g.shift, g.argScale⁻¹, -g.argScale⁻¹ * g.argShift,
    inv_pos.mpr g.scale_pos, inv_ne_zero g.argScale_ne_zero⟩


@[simp]
theorem mk_scale (scale shift argScale argShift : ℝ) (hs : 0 < scale) (hc : argScale ≠ 0) :
    (AffinePotentialTransform.mk scale shift argScale argShift hs hc).scale = scale := by rfl

@[simp]
theorem mk_shift (scale shift argScale argShift : ℝ) (hs : 0 < scale) (hc : argScale ≠ 0) :
    (AffinePotentialTransform.mk scale shift argScale argShift hs hc).shift = shift := by rfl

@[simp]
theorem mk_argScale (scale shift argScale argShift : ℝ) (hs : 0 < scale) (hc : argScale ≠ 0) :
    (AffinePotentialTransform.mk scale shift argScale argShift hs hc).argScale = argScale := by rfl

@[simp]
theorem mk_argShift (scale shift argScale argShift : ℝ) (hs : 0 < scale) (hc : argScale ≠ 0) :
    (AffinePotentialTransform.mk scale shift argScale argShift hs hc).argShift = argShift := by rfl

@[simp] theorem one_scale : (1 : AffinePotentialTransform).scale = 1 := by rfl
@[simp] theorem one_shift : (1 : AffinePotentialTransform).shift = 0 := by rfl
@[simp] theorem one_argScale : (1 : AffinePotentialTransform).argScale = 1 := by rfl
@[simp] theorem one_argShift : (1 : AffinePotentialTransform).argShift = 0 := by rfl
@[simp] theorem mul_scale (g₂ g₁ : AffinePotentialTransform) :
    (g₂ * g₁).scale = g₂.scale * g₁.scale := by rfl
@[simp] theorem mul_shift (g₂ g₁ : AffinePotentialTransform) :
    (g₂ * g₁).shift = g₂.scale * g₁.shift + g₂.shift := by rfl
@[simp] theorem mul_argScale (g₂ g₁ : AffinePotentialTransform) :
    (g₂ * g₁).argScale = g₁.argScale * g₂.argScale := by rfl
@[simp] theorem mul_argShift (g₂ g₁ : AffinePotentialTransform) :
    (g₂ * g₁).argShift = g₁.argScale * g₂.argShift + g₁.argShift := by rfl
@[simp] theorem inv_scale (g : AffinePotentialTransform) : g⁻¹.scale = g.scale⁻¹ := by rfl
@[simp] theorem inv_shift (g : AffinePotentialTransform) : g⁻¹.shift = -g.scale⁻¹ * g.shift :=
  rfl
@[simp] theorem inv_argScale (g : AffinePotentialTransform) : g⁻¹.argScale = g.argScale⁻¹ := by rfl
@[simp] theorem inv_argShift (g : AffinePotentialTransform) :
    g⁻¹.argShift = -g.argScale⁻¹ * g.argShift := by rfl

/-- Group structure on positive-scale affine potential transformations. -/
noncomputable instance instGroupAffinePotentialTransform : Group AffinePotentialTransform where
  mul_assoc g₃ g₂ g₁ := by ext <;> simp <;> ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by
    ext <;> simp [g.scale_pos.ne', g.argScale_ne_zero]

/-- Pointwise scalar action of `AffinePotentialTransform` on potential functions `ℝ → ℝ`. -/
instance instSMulAffinePotentialTransform : SMul AffinePotentialTransform (ℝ → ℝ) where
  smul g f ξ := g.scale * f (g.argScale * ξ + g.argShift) + g.shift

theorem affinePotentialTransform_smul_def (g : AffinePotentialTransform) (f : ℝ → ℝ) :
    g • f = fun ξ ↦ g.scale * f (g.argScale * ξ + g.argShift) + g.shift := by rfl

@[simp, grind =]
theorem affinePotentialTransform_smul_apply (g : AffinePotentialTransform) (f : ℝ → ℝ) (ξ : ℝ) :
    (g • f) ξ = g.scale * f (g.argScale * ξ + g.argShift) + g.shift := by rfl

/-- Left group action of `AffinePotentialTransform` on `ℝ → ℝ`. -/
instance instMulActionAffinePotentialTransform :
    MulAction AffinePotentialTransform (ℝ → ℝ) where
  one_smul f := by ext ξ; simp
  mul_smul g₂ g₁ f := by
    ext ξ
    simp only [affinePotentialTransform_smul_apply, mul_scale, mul_shift, mul_argScale,
      mul_argShift]
    ring_nf

/-- Global positive-scale affine equivalence of potential functions. -/
def IsAffinePotentialEquiv (f₁ f₂ : ℝ → ℝ) : Prop :=
  ∃ g : AffinePotentialTransform, g • f₁ = f₂

theorem isAffinePotentialEquiv_def (f₁ f₂ : ℝ → ℝ) :
    IsAffinePotentialEquiv f₁ f₂ = (∃ g : AffinePotentialTransform, g • f₁ = f₂) := by rfl

@[simp, grind =]
theorem isAffinePotentialEquiv_iff {f₁ f₂ : ℝ → ℝ} :
    IsAffinePotentialEquiv f₁ f₂ ↔ ∃ g : AffinePotentialTransform, g • f₁ = f₂ := by rfl

/-- `IsAffinePotentialEquiv` is an equivalence relation on `ℝ → ℝ`. -/
theorem equivalence_isAffinePotentialEquiv : Equivalence IsAffinePotentialEquiv where
  refl f := ⟨1, one_smul _ f⟩
  symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  trans := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₂ * g₁, by rw [mul_smul, h₁, h₂]⟩

/-- Setoid of global positive-scale affine equivalence of potentials. -/
def affinePotentialSetoid : Setoid (ℝ → ℝ) where
  r := IsAffinePotentialEquiv
  iseqv := equivalence_isAffinePotentialEquiv

/-- Pointed local (germ) positive-scale affine equivalence of `(f₁, a₁)` and `(f₂, a₂)`. -/
def IsLocalAffinePotentialEquiv (f₁ : ℝ → ℝ) (a₁ : ℝ) (f₂ : ℝ → ℝ) (a₂ : ℝ) : Prop :=
  ∃ g : AffinePotentialTransform, g.argScale * a₂ + g.argShift = a₁ ∧ (g • f₁) =ᶠ[𝓝 a₂] f₂

theorem isLocalAffinePotentialEquiv_def (f₁ : ℝ → ℝ) (a₁ : ℝ) (f₂ : ℝ → ℝ) (a₂ : ℝ) :
    IsLocalAffinePotentialEquiv f₁ a₁ f₂ a₂ =
      (∃ g : AffinePotentialTransform,
        g.argScale * a₂ + g.argShift = a₁ ∧ (g • f₁) =ᶠ[𝓝 a₂] f₂) := by rfl

@[simp, grind =]
theorem isLocalAffinePotentialEquiv_iff {f₁ : ℝ → ℝ} {a₁ : ℝ} {f₂ : ℝ → ℝ} {a₂ : ℝ} :
    IsLocalAffinePotentialEquiv f₁ a₁ f₂ a₂ ↔
      ∃ g : AffinePotentialTransform,
        g.argScale * a₂ + g.argShift = a₁ ∧ (g • f₁) =ᶠ[𝓝 a₂] f₂ := by rfl

/-- Reflexivity of local affine potential equivalence. -/
theorem isLocalAffinePotentialEquiv_refl (f : ℝ → ℝ) (a : ℝ) :
    IsLocalAffinePotentialEquiv f a f a :=
  ⟨1, by simp, by simp⟩

/-- Symmetry of local affine potential equivalence. -/
theorem isLocalAffinePotentialEquiv_symm {f₁ f₂ : ℝ → ℝ} {a₁ a₂ : ℝ}
    (h : IsLocalAffinePotentialEquiv f₁ a₁ f₂ a₂) :
    IsLocalAffinePotentialEquiv f₂ a₂ f₁ a₁ := by
  rcases h with ⟨g, ha, hev⟩
  have hval : g⁻¹.argScale * a₁ + g⁻¹.argShift = a₂ := by
    simp only [inv_argScale, inv_argShift]
    rw [← ha]
    field_simp [g.argScale_ne_zero]
    ring
  refine ⟨g⁻¹, hval, ?_⟩
  have hcont : Continuous (fun ξ : ℝ ↦ g⁻¹.argScale * ξ + g⁻¹.argShift) := by fun_prop
  have htend : Tendsto (fun ξ : ℝ ↦ g⁻¹.argScale * ξ + g⁻¹.argShift) (𝓝 a₁) (𝓝 a₂) :=
    hval ▸ hcont.continuousAt.tendsto
  filter_upwards [htend.eventually hev] with ξ hξ
  have hback := congrArg (fun z ↦ g⁻¹.scale * z + g⁻¹.shift) hξ
  simpa [affinePotentialTransform_smul_apply, g.scale_pos.ne', g.argScale_ne_zero] using
    hback.symm.trans (by
      simp [affinePotentialTransform_smul_apply]
      ring_nf
      simp [g.scale_pos.ne', g.argScale_ne_zero])

/-- Transitivity of local affine potential equivalence. -/
theorem isLocalAffinePotentialEquiv_trans {f₁ f₂ f₃ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (h₁₂ : IsLocalAffinePotentialEquiv f₁ a₁ f₂ a₂)
    (h₂₃ : IsLocalAffinePotentialEquiv f₂ a₂ f₃ a₃) :
    IsLocalAffinePotentialEquiv f₁ a₁ f₃ a₃ := by
  rcases h₁₂ with ⟨g₁, ha₁, hev₁⟩
  rcases h₂₃ with ⟨g₂, ha₂, hev₂⟩
  refine ⟨g₂ * g₁, ?_, ?_⟩
  · simp only [mul_argScale, mul_argShift]
    calc
      g₁.argScale * g₂.argScale * a₃ + (g₁.argScale * g₂.argShift + g₁.argShift)
          = g₁.argScale * (g₂.argScale * a₃ + g₂.argShift) + g₁.argShift := by ring
      _ = g₁.argScale * a₂ + g₁.argShift := by rw [ha₂]
      _ = a₁ := ha₁
  · have hcont : Continuous (fun ξ : ℝ ↦ g₂.argScale * ξ + g₂.argShift) := by fun_prop
    have htend : Tendsto (fun ξ : ℝ ↦ g₂.argScale * ξ + g₂.argShift) (𝓝 a₃) (𝓝 a₂) :=
      ha₂ ▸ hcont.continuousAt.tendsto
    filter_upwards [htend.eventually hev₁, hev₂] with ξ hξ₁ hξ₂
    rw [mul_smul, affinePotentialTransform_smul_apply (g := g₂)]
    change g₂.scale * (g₁ • f₁) (g₂.argScale * ξ + g₂.argShift) + g₂.shift = f₃ ξ
    rw [hξ₁, ← affinePotentialTransform_smul_apply (g := g₂)]
    exact hξ₂

/-- Iterated derivative of `(g • f)` for `1 ≤ j`, unconditionally on `f`. -/
theorem iteratedDeriv_smul_affinePotentialTransform {g : AffinePotentialTransform} {f : ℝ → ℝ}
    {j : ℕ} (hj : 1 ≤ j) (ξ : ℝ) :
    iteratedDeriv j (g • f) ξ =
      g.scale * g.argScale ^ j * iteratedDeriv j f (g.argScale * ξ + g.argShift) := by
  have hadd_const : iteratedDeriv j (fun t : ℝ ↦ (g • f) t) ξ =
      iteratedDeriv j (fun t : ℝ ↦ g.scale * f (g.argScale * t + g.argShift)) ξ := by
    rw [affinePotentialTransform_smul_def]
    have hfun : (fun t : ℝ ↦ g.scale * f (g.argScale * t + g.argShift) + g.shift) =
        fun t : ℝ ↦ g.shift + g.scale * f (g.argScale * t + g.argShift) := by
      ext t; ring
    rw [hfun, iteratedDeriv_const_add hj]
  rw [show (g • f) = fun t : ℝ ↦ (g • f) t from rfl, hadd_const,
    iteratedDeriv_const_mul_field g.scale (fun t : ℝ ↦ f (g.argScale * t + g.argShift))]
  have hcomp : iteratedDeriv j (fun t : ℝ ↦ f (g.argScale * t + g.argShift)) ξ =
      g.argScale ^ j * iteratedDeriv j f (g.argScale * ξ + g.argShift) := by
    have h := congrFun (TauCeti.iteratedDeriv_comp_mul_left j g.argScale
      (fun u : ℝ ↦ f (u + g.argShift))) ξ
    simpa [smul_eq_mul, iteratedDeriv_comp_add_const] using h
  rw [hcomp]
  ring

/-- First derivative of `(g • f)`. -/
theorem deriv_smul_affinePotentialTransform (g : AffinePotentialTransform) (f : ℝ → ℝ) (ξ : ℝ) :
    deriv (g • f) ξ = g.scale * g.argScale * deriv f (g.argScale * ξ + g.argShift) := by
  simpa [iteratedDeriv_one] using iteratedDeriv_smul_affinePotentialTransform (g := g) (f := f)
    le_rfl ξ

/-- Analyticity is preserved under `AffinePotentialTransform` when
`g.argScale * a₂ + g.argShift = a₁`. -/
theorem analyticAt_smul_iff {g : AffinePotentialTransform} {f : ℝ → ℝ} {a₁ a₂ : ℝ}
    (ha : g.argScale * a₂ + g.argShift = a₁) :
    AnalyticAt ℝ (g • f) a₂ ↔ AnalyticAt ℝ f a₁ := by
  constructor
  · intro hg
    have hinv : g⁻¹ • (g • f) = f := inv_smul_smul g f
    have harg : g⁻¹.argScale * a₁ + g⁻¹.argShift = a₂ := by
      simp only [inv_argScale, inv_argShift]
      rw [← ha]
      field_simp [g.argScale_ne_zero]
      ring
    have hcomp : AnalyticAt ℝ (fun ξ : ℝ ↦ g⁻¹.argScale * ξ + g⁻¹.argShift) a₁ := by
      fun_prop
    have hf : AnalyticAt ℝ (g⁻¹ • (g • f)) a₁ := by
      rw [affinePotentialTransform_smul_def]
      exact (analyticAt_const.mul (hg.fun_comp_of_eq hcomp harg)).add analyticAt_const
    simpa [hinv] using hf
  · intro hf
    have hcomp : AnalyticAt ℝ (fun ξ : ℝ ↦ g.argScale * ξ + g.argShift) a₂ := by fun_prop
    rw [affinePotentialTransform_smul_def]
    exact (analyticAt_const.mul (hf.fun_comp_of_eq hcomp ha)).add analyticAt_const

/-- `AffinePotentialTransform` preserves `IsGenericMinimumAt`. -/
theorem isGenericMinimumAt_smul_iff {g : AffinePotentialTransform} {f : ℝ → ℝ} {a₁ a₂ : ℝ}
    (ha : g.argScale * a₂ + g.argShift = a₁) :
    IsGenericMinimumAt (g • f) a₂ ↔ IsGenericMinimumAt f a₁ := by
  rw [isGenericMinimumAt_iff, isGenericMinimumAt_iff, analyticAt_smul_iff ha,
    deriv_smul_affinePotentialTransform, iteratedDeriv_smul_affinePotentialTransform (by decide),
    iteratedDeriv_smul_affinePotentialTransform (by decide), ha]
  have h1 : g.scale * g.argScale ≠ 0 := mul_ne_zero g.scale_pos.ne' g.argScale_ne_zero
  have h2 : 0 < g.scale * g.argScale ^ 2 :=
    mul_pos g.scale_pos (sq_pos_of_ne_zero g.argScale_ne_zero)
  have h3 : g.scale * g.argScale ^ 3 ≠ 0 :=
    mul_ne_zero g.scale_pos.ne' (pow_ne_zero 3 g.argScale_ne_zero)
  simp [h1, h2, h3, mul_pos_iff_of_pos_left]

end AffineGroup

/-! ### 3. $\lambda$-Normal Form and Section 2.1 Lemma -/

section NormalForm

/-- A potential `f : ℝ → ℝ` is in **$\lambda$-normal form** at `0` if `f(0) = 0`, `f'(0) = 0`,
`f''(0) = 1`, and `f'''(0) = λ`. -/
structure IsLambdaNormalForm (f : ℝ → ℝ) (lam : ℝ) : Prop where
  /-- Potential vanishes at the origin. -/
  apply_zero : f 0 = 0
  /-- First derivative vanishes at the origin. -/
  deriv_zero : deriv f 0 = 0
  /-- Second derivative equals `1` at the origin. -/
  iteratedDeriv_two_zero : iteratedDeriv 2 f 0 = 1
  /-- Third derivative equals `lam` at the origin. -/
  iteratedDeriv_three_zero : iteratedDeriv 3 f 0 = lam

theorem isLambdaNormalForm_iff {f : ℝ → ℝ} {lam : ℝ} :
    IsLambdaNormalForm f lam ↔
      f 0 = 0 ∧ deriv f 0 = 0 ∧ iteratedDeriv 2 f 0 = 1 ∧ iteratedDeriv 3 f 0 = lam :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Explicit affine normalizer mapping a generic minimum `(f, a)` to its $\lambda$-normal form. -/
noncomputable def normalizerTransform (lam : ℝ) (f : ℝ → ℝ) (a : ℝ) (hlam : lam ≠ 0)
    (hf : IsGenericMinimumAt f a) : AffinePotentialTransform where
  scale := (lam ^ 2 * (iteratedDeriv 2 f a) ^ 3 / (iteratedDeriv 3 f a) ^ 2)⁻¹
  shift := -f a / (lam ^ 2 * (iteratedDeriv 2 f a) ^ 3 / (iteratedDeriv 3 f a) ^ 2)
  argScale := lam * iteratedDeriv 2 f a / iteratedDeriv 3 f a
  argShift := a
  scale_pos := by
    have h2 : 0 < iteratedDeriv 2 f a := hf.iteratedDeriv_two_pos
    have h3 : iteratedDeriv 3 f a ≠ 0 := hf.iteratedDeriv_three_ne_zero
    positivity
  argScale_ne_zero := by
    refine div_ne_zero (mul_ne_zero hlam hf.iteratedDeriv_two_ne_zero)
      hf.iteratedDeriv_three_ne_zero

/-- Explicit $\lambda$-normal form `\tilde f` of `f` centered at `a`. -/
noncomputable def lambdaNormalForm (lam : ℝ) (f : ℝ → ℝ) (a : ℝ) (ξ : ℝ) : ℝ :=
  (f (a + lam * iteratedDeriv 2 f a * ξ / iteratedDeriv 3 f a) - f a) /
    (lam ^ 2 * (iteratedDeriv 2 f a) ^ 3 / (iteratedDeriv 3 f a) ^ 2)

theorem lambdaNormalForm_def (lam : ℝ) (f : ℝ → ℝ) (a ξ : ℝ) :
    lambdaNormalForm lam f a ξ =
      (f (a + lam * iteratedDeriv 2 f a * ξ / iteratedDeriv 3 f a) - f a) /
        (lam ^ 2 * (iteratedDeriv 2 f a) ^ 3 / (iteratedDeriv 3 f a) ^ 2) := by rfl

/-- Scale-invariant Taylor coefficient `k_j` of `(f, a)`. -/
noncomputable def potentialInvariantCoeff (f : ℝ → ℝ) (a : ℝ) (j : ℕ) : ℝ :=
  (iteratedDeriv 2 f a) ^ ((j : ℤ) - 3) / (iteratedDeriv 3 f a) ^ ((j : ℤ) - 2) *
    iteratedDeriv j f a

theorem potentialInvariantCoeff_def (f : ℝ → ℝ) (a : ℝ) (j : ℕ) :
    potentialInvariantCoeff f a j =
      (iteratedDeriv 2 f a) ^ ((j : ℤ) - 3) / (iteratedDeriv 3 f a) ^ ((j : ℤ) - 2) *
        iteratedDeriv j f a := by rfl

/-- Natural-power form of `k_j` for `3 ≤ j`. -/
theorem potentialInvariantCoeff_eq_pow {f : ℝ → ℝ} {a : ℝ} {j : ℕ} (hj : 3 ≤ j) :
    potentialInvariantCoeff f a j =
      (iteratedDeriv 2 f a) ^ (j - 3) / (iteratedDeriv 3 f a) ^ (j - 2) *
        iteratedDeriv j f a := by
  have hj2 : 2 ≤ j := le_trans (by decide) hj
  rw [potentialInvariantCoeff_def, ← zpow_natCast (iteratedDeriv 2 f a),
    ← zpow_natCast (iteratedDeriv 3 f a), Int.ofNat_sub hj, Int.ofNat_sub hj2]
  norm_cast


@[simp]
theorem normalizerTransform_scale (lam : ℝ) (f : ℝ → ℝ) (a : ℝ) (hlam : lam ≠ 0)
    (hf : IsGenericMinimumAt f a) :
    (normalizerTransform lam f a hlam hf).scale =
      (lam ^ 2 * (iteratedDeriv 2 f a) ^ 3 / (iteratedDeriv 3 f a) ^ 2)⁻¹ := by rfl

@[simp]
theorem normalizerTransform_shift (lam : ℝ) (f : ℝ → ℝ) (a : ℝ) (hlam : lam ≠ 0)
    (hf : IsGenericMinimumAt f a) :
    (normalizerTransform lam f a hlam hf).shift =
      -f a / (lam ^ 2 * (iteratedDeriv 2 f a) ^ 3 / (iteratedDeriv 3 f a) ^ 2) := by rfl

@[simp]
theorem normalizerTransform_argScale (lam : ℝ) (f : ℝ → ℝ) (a : ℝ) (hlam : lam ≠ 0)
    (hf : IsGenericMinimumAt f a) :
    (normalizerTransform lam f a hlam hf).argScale =
      lam * iteratedDeriv 2 f a / iteratedDeriv 3 f a := by rfl

@[simp]
theorem normalizerTransform_argShift (lam : ℝ) (f : ℝ → ℝ) (a : ℝ) (hlam : lam ≠ 0)
    (hf : IsGenericMinimumAt f a) :
    (normalizerTransform lam f a hlam hf).argShift = a := by rfl

end NormalForm

end Papers.arxiv_2307_00596
