module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Mémin, Long Li, Noé Lahaye, Gilles
   Tissot, Bertrand Chapron, "Linear wave solutions of a stochastic shallow water model",
   arXiv:2304.10183 (v1), https://arxiv.org/abs/2304.10183. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10183.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stationary Solutions of the Stochastic Rotating Shallow Water Model

Formalization of Section 3 (`rswlu_wave_arxiv.tex`, lines 218–299, equations `eqs:rswlu-sta`–
`eq:rsw-sta-final` and `3.1`–`3.14`) of Mémin, Li, Lahaye, Tissot, and Chapron (2023):

1. Stationary RSW-LU system (`IsStationaryRSWLU`) with single-mode streamfunction noise
   `σ = ∇⊥ φ` and quadratic variation tensor `a = (∇⊥ φ)(∇⊥ φ)ᵀ`.
2. Streamfunction alignment `∇⊥ φ = α ∇⊥ h` (`streamfunction_aligned_of_orth`), divergence-free
   characterization `∇ · (α ∇⊥ h) = 0 ↔ ∇α · ∇⊥ h = 0` (`div2_smul_perpGrad2_eq_zero_iff`),
   and level-set constancy `α = φ₁(h) + C` (`level_set_func_orth`).
3. Aligned variance tensor `a = α² (∇⊥ h)(∇⊥ h)ᵀ`, vanishing anisotropic diffusion
   `a ∇h = 0` and `∇ · (a ∇h) = 0` (`aligned_variance_mulVec_grad2`), and the Itô–Stokes
   drift identity `∇ · a = α² (∇⊥ h · ∇) ∇⊥ h` (`isd_aligned_eq`).
4. Nondimensional Burger-number scaling of the Itô–Stokes drift to the geostrophic pressure
   gradient (`isd_to_pressure_scaling`, `isd_balance_uncertainty_threshold`).
5. Negligible-ISD stationary system (`IsNegligibleISDStationaryRSWLU`), existence and
   uniqueness of geostrophic balance (`geostrophic_balance_is_stationary`,
   `stationary_geostrophic_uniqueness`), and a concrete counterexample documenting the sign
   typo in `-(g / f₀) ∇⊥ h` (`errata_eq310_neg_sign_counterexample`).

## Main declarations

- `Papers.arxiv_2304_10183.IsStationaryRSWLU`: stationary RSW-LU drift and martingale system.
- `Papers.arxiv_2304_10183.streamfunction_aligned_of_orth`: collinearity of `∇⊥ φ` and `∇⊥ h`.
- `Papers.arxiv_2304_10183.div2_smul_perpGrad2_eq_zero_iff`: equivalence between
  incompressibility of `α ∇⊥ h` and level-set orthogonality `∇α · ∇⊥ h = 0`.
- `Papers.arxiv_2304_10183.level_set_func_orth`: orthogonality for `α(x) = φ₁(h(x)) + C`.
- `Papers.arxiv_2304_10183.aligned_variance_mulVec_grad2`: vanishing of `a ∇h` and `∇·(a ∇h)`.
- `Papers.arxiv_2304_10183.isd_aligned_eq`: Itô–Stokes drift reduction for level-set noise.
- `Papers.arxiv_2304_10183.isd_to_pressure_scaling`: Burger-number scaling ratio.
- `Papers.arxiv_2304_10183.IsNegligibleISDStationaryRSWLU`: negligible-ISD stationary equations.
- `Papers.arxiv_2304_10183.geostrophic_balance_is_stationary`: geostrophic balance as an
  exact stationary solution when ISD vanishes.
- `Papers.arxiv_2304_10183.stationary_geostrophic_uniqueness`: uniqueness of geostrophic
  balance under the paper's Helmholtz-mode and eigenvector decomposition.
- `Papers.arxiv_2304_10183.errata_eq310_neg_sign_counterexample`: explicit counterexample
  for the minus sign in `-(g / f₀) ∇⊥ h` (`rswlu_wave_arxiv.tex`, line 278 & eq. `3.10`).

## Source correspondence

- `rswlu_wave_arxiv.tex`, Section 3 (`eqs:rswlu-sta`,
  `eq:moment-sta`, `eq:mass-sta`, `eq:incomp-sta`, `dpt`, `ISD-ADV`, `nab-perp-null-space`,
  `eq:rsw-sta-final`, eqs. `3.1`–`3.14`, lines 218–299).

## Formalization Notes

- `rswlu_wave_arxiv.tex`, line 278 and eq. `3.10` (line 282), write `u = -(g / f₀) ∇⊥ h`
  instead of `+(g / f₀) ∇⊥ h` under the paper's convention `∇⊥ = [-∂_y, ∂_x]ᵀ` and
  `u⊥ = [-v, u]ᵀ` (line 211); see `errata_eq310_neg_sign_counterexample` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_10183

open Matrix

/-! ### 1. Planar Calculus Helpers and Stationary RSW-LU System (`eqs:rswlu-sta`) -/

private lemma pdX_neg (f : Vec2 → ℝ) (x : Vec2) :
    pdX (fun y ↦ -f y) x = -pdX f x := by
  simp [pdX_def]

private lemma pdY_neg (f : Vec2 → ℝ) (x : Vec2) :
    pdY (fun y ↦ -f y) x = -pdY f x := by
  simp [pdY_def]

private lemma pdX_const_mul (c : ℝ) {f : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) :
    pdX (fun y ↦ c * f y) x = c * pdX f x := by
  have h : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c
  rw [pdX_def, h.fderiv]
  simp [pdX_def]

private lemma pdY_const_mul (c : ℝ) {f : Vec2 → ℝ} {x : Vec2}
    (hf : DifferentiableAt ℝ f x) :
    pdY (fun y ↦ c * f y) x = c * pdY f x := by
  have h : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c
  rw [pdY_def, h.fderiv]
  simp [pdY_def]

private lemma pdX_mul {f₁ f₂ : Vec2 → ℝ} {x : Vec2} (hf₁ : DifferentiableAt ℝ f₁ x)
    (hf₂ : DifferentiableAt ℝ f₂ x) :
    pdX (fun y ↦ f₁ y * f₂ y) x = pdX f₁ x * f₂ x + f₁ x * pdX f₂ x := by
  have h : HasFDerivAt (fun y ↦ f₁ y * f₂ y) (f₁ x • fderiv ℝ f₂ x + f₂ x • fderiv ℝ f₁ x) x :=
    hf₁.hasFDerivAt.mul hf₂.hasFDerivAt
  rw [pdX_def, h.fderiv]
  simp [pdX_def, mul_comm, add_comm]

private lemma pdY_mul {f₁ f₂ : Vec2 → ℝ} {x : Vec2} (hf₁ : DifferentiableAt ℝ f₁ x)
    (hf₂ : DifferentiableAt ℝ f₂ x) :
    pdY (fun y ↦ f₁ y * f₂ y) x = pdY f₁ x * f₂ x + f₁ x * pdY f₂ x := by
  have h : HasFDerivAt (fun y ↦ f₁ y * f₂ y) (f₁ x • fderiv ℝ f₂ x + f₂ x • fderiv ℝ f₁ x) x :=
    hf₁.hasFDerivAt.mul hf₂.hasFDerivAt
  rw [pdY_def, h.fderiv]
  simp [pdY_def, mul_comm, add_comm]

private lemma differentiableAt_of_contDiff_two {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f) (x : Vec2) :
    DifferentiableAt ℝ f x :=
  (hf.differentiable (by norm_num)).differentiableAt

private lemma differentiableAt_pdX_of_contDiff_two {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Vec2) : DifferentiableAt ℝ (pdX f) x := by
  have h1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y ![1, 0]) :=
    (hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hpd : pdX f = fun y ↦ fderiv ℝ f y ![1, 0] := funext (pdX_def f)
  rw [hpd]
  exact (h1.differentiable one_ne_zero).differentiableAt

private lemma differentiableAt_pdY_of_contDiff_two {f : Vec2 → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Vec2) : DifferentiableAt ℝ (pdY f) x := by
  have h1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y ![0, 1]) :=
    (hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hpd : pdY f = fun y ↦ fderiv ℝ f y ![0, 1] := funext (pdY_def f)
  rw [hpd]
  exact (h1.differentiable one_ne_zero).differentiableAt

/-- Componentwise expansion of `stoTransportVecDrift u a w` into vector advection by the
effective drift `u - ½ ∇ · a` minus half the anisotropic vector diffusion `∇ · (a ∇w)`. -/
theorem stoTransportVecDrift_eq (u : Vec2 → Vec2) (a : Vec2 → Mat2)
    (w : Vec2 → Vec2) (x : Vec2) :
    stoTransportVecDrift u a w x =
      advectVec2 (fun y ↦ u y - (1 / 2 : ℝ) • matDiv2 a y) w x -
        (1 / 2 : ℝ) • vecDiffOp2 a w x := by
  ext i
  fin_cases i <;> simp [stoTransportDrift_def, advectVec2_def, vecDiffOp2_def, sub_eq_add_neg]

/-- Pointwise stationary RSW-LU system (`rswlu_wave_arxiv.tex`, eqs. `eqs:rswlu-sta`,
eqs. 3.1a–3.1c, lines 221–231) with single-mode streamfunction noise `σ = ∇⊥ φ` and
quadratic variation tensor `a = (∇⊥ φ)(∇⊥ φ)ᵀ`:
- drift momentum equation `(u - ½ ∇·a)·∇u - ½ ∇·(a ∇u) + f₀ u⊥ + g ∇h = 0`,
- martingale momentum condition `(∇⊥ φ · ∇) u = 0`,
- drift mass equation `(u - ½ ∇·a)·∇h - ½ ∇·(a ∇h) + h (∇·u) = 0`,
- martingale mass condition `∇⊥ φ · ∇h = 0`,
- streamfunction incompressibility `∇ · (∇⊥ φ) = 0`. -/
noncomputable def IsStationaryRSWLU (f₀ g : ℝ) (u : Vec2 → Vec2) (h : Vec2 → ℝ)
    (φ : Vec2 → ℝ) (x : Vec2) : Prop :=
  let a : Vec2 → Mat2 := fun y ↦ outer2 (perpGrad2 φ y) (perpGrad2 φ y)
  stoTransportVecDrift u a u x + f₀ • perp2 (u x) + g • grad2 h x = 0 ∧
  advectVec2 (perpGrad2 φ) u x = 0 ∧
  stoTransportDrift u a h x + h x * div2 u x = 0 ∧
  advectScalar2 (perpGrad2 φ) h x = 0 ∧
  div2 (perpGrad2 φ) x = 0

/-- Expanded form of `IsStationaryRSWLU` in terms of advection and diffusion operators. -/
theorem isStationaryRSWLU_iff (f₀ g : ℝ) (u : Vec2 → Vec2) (h : Vec2 → ℝ)
    (φ : Vec2 → ℝ) (x : Vec2) :
    IsStationaryRSWLU f₀ g u h φ x ↔
      let a : Vec2 → Mat2 := fun y ↦ outer2 (perpGrad2 φ y) (perpGrad2 φ y)
      advectVec2 (fun y ↦ u y - (1 / 2 : ℝ) • matDiv2 a y) u x -
        (1 / 2 : ℝ) • vecDiffOp2 a u x + f₀ • perp2 (u x) + g • grad2 h x = 0 ∧
      advectVec2 (perpGrad2 φ) u x = 0 ∧
      advectScalar2 (fun y ↦ u y - (1 / 2 : ℝ) • matDiv2 a y) h x -
        (1 / 2 : ℝ) * diffOp2 a h x + h x * div2 u x = 0 ∧
      dotProduct (perpGrad2 φ x) (grad2 h x) = 0 ∧
      div2 (perpGrad2 φ) x = 0 := by
  unfold IsStationaryRSWLU
  dsimp only
  rw [stoTransportVecDrift_eq, stoTransportDrift_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [advectScalar2_def]

/-! ### 2. Streamfunction Alignment and Level-Set Constancy (`eq:dpt`, eqs. 3.2–3.4) -/

/-- Explicit collinearity formula (`rswlu_wave_arxiv.tex`, eq. `dpt`, line 234): if
`∇⊥ φ(x) · ∇h(x) = 0` and `∇h(x) ≠ 0`, then `∇⊥ φ(x) = α ∇⊥ h(x)` with proportionality
factor `α = (∇φ(x) · ∇h(x)) / |∇h(x)|²`. -/
theorem perpGrad2_eq_smul_perpGrad2_of_orth {φ h : Vec2 → ℝ} {x : Vec2}
    (horth : dotProduct (perpGrad2 φ x) (grad2 h x) = 0) (hgrad : grad2 h x ≠ 0) :
    perpGrad2 φ x =
      (dotProduct (grad2 φ x) (grad2 h x) / normSq2 (grad2 h x)) • perpGrad2 h x := by
  have hnsq : normSq2 (grad2 h x) ≠ 0 := mt normSq2_eq_zero.mp hgrad
  have hdot : -pdY φ x * pdX h x + pdX φ x * pdY h x = 0 := by
    simpa [dotProduct, Fin.sum_univ_two, perpGrad2_zero, perpGrad2_one,
      grad2_zero, grad2_one] using horth
  have hrel : pdX φ x * pdY h x = pdY φ x * pdX h x := by linarith
  have hα : dotProduct (grad2 φ x) (grad2 h x) / normSq2 (grad2 h x) =
      (pdX φ x * pdX h x + pdY φ x * pdY h x) / (pdX h x ^ 2 + pdY h x ^ 2) := by
    simp [dotProduct, Fin.sum_univ_two, normSq2_def, grad2_zero, grad2_one]
  have hden : pdX h x ^ 2 + pdY h x ^ 2 ≠ 0 := by
    simpa [normSq2_def, grad2_zero, grad2_one] using hnsq
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, perpGrad2_zero, Pi.smul_apply, smul_eq_mul, hα]
    field_simp [hden]
    linear_combination pdX h x * hrel
  · simp only [Fin.mk_one, Fin.isValue, perpGrad2_one, Pi.smul_apply, smul_eq_mul, hα]
    field_simp [hden]
    linear_combination pdY h x * hrel

/-- Existential streamfunction alignment (`rswlu_wave_arxiv.tex`, eq. `dpt`, line 234): if
`∇⊥ φ(x) · ∇h(x) = 0` and `∇h(x) ≠ 0`, then `∃ α : ℝ, ∇⊥ φ(x) = α ∇⊥ h(x)`. -/
theorem streamfunction_aligned_of_orth {φ h : Vec2 → ℝ} {x : Vec2}
    (horth : dotProduct (perpGrad2 φ x) (grad2 h x) = 0) (hgrad : grad2 h x ≠ 0) :
    ∃ α : ℝ, perpGrad2 φ x = α • perpGrad2 h x :=
  ⟨dotProduct (grad2 φ x) (grad2 h x) / normSq2 (grad2 h x),
    perpGrad2_eq_smul_perpGrad2_of_orth horth hgrad⟩

/-- Divergence formula `∇ · (α ∇⊥ h) = ∇α · ∇⊥ h` for `C²` scalar fields `α, h`. -/
theorem div2_smul_perpGrad2_eq {α h : Vec2 → ℝ} (hα : ContDiff ℝ 2 α) (hh : ContDiff ℝ 2 h)
    (x : Vec2) :
    div2 (fun y ↦ α y • perpGrad2 h y) x = dotProduct (grad2 α x) (perpGrad2 h x) := by
  have hαd := differentiableAt_of_contDiff_two hα x
  have hpx := differentiableAt_pdX_of_contDiff_two hh x
  have hpy := differentiableAt_pdY_of_contDiff_two hh x
  have h0 : pdX (fun y ↦ α y * -pdY h y) x =
      -(pdX α x * pdY h x + α x * pdX (pdY h) x) := by
    have hfun : (fun y ↦ α y * -pdY h y) = fun y ↦ -(α y * pdY h y) := by
      ext y; ring
    rw [hfun, pdX_neg, pdX_mul hαd hpy]
  have h1 : pdY (fun y ↦ α y * pdX h y) x =
      pdY α x * pdX h x + α x * pdY (pdX h) x :=
    pdY_mul hαd hpx
  simp only [div2_def, Pi.smul_apply, perpGrad2_zero, perpGrad2_one, smul_eq_mul,
    h0, h1, dotProduct, Fin.sum_univ_two, grad2_zero, grad2_one]
  rw [pdX_pdY_comm hh x]
  ring

/-- Incompressibility characterization (`rswlu_wave_arxiv.tex`, eq. 3.3, lines 236–239):
for `C²` scalar fields `α, h`, `∇ · (α ∇⊥ h) = 0 ↔ ∇α · ∇⊥ h = 0`. -/
theorem div2_smul_perpGrad2_eq_zero_iff {α h : Vec2 → ℝ} (hα : ContDiff ℝ 2 α)
    (hh : ContDiff ℝ 2 h) (x : Vec2) :
    div2 (fun y ↦ α y • perpGrad2 h y) x = 0 ↔ dotProduct (grad2 α x) (perpGrad2 h x) = 0 := by
  rw [div2_smul_perpGrad2_eq hα hh x]

/-- Chain-rule gradient formula for level-set functions `α(y) = φ₁(h(y)) + C`. -/
theorem grad2_comp_add_const {φ₁ : ℝ → ℝ} {h : Vec2 → ℝ} (C : ℝ) {x : Vec2}
    (hφ₁ : DifferentiableAt ℝ φ₁ (h x)) (hh : DifferentiableAt ℝ h x) :
    grad2 (fun y ↦ φ₁ (h y) + C) x = deriv φ₁ (h x) • grad2 h x := by
  have hcomp : HasFDerivAt (fun y ↦ φ₁ (h y) + C)
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv φ₁ (h x)) ∘SL fderiv ℝ h x + 0) x :=
    (hφ₁.hasDerivAt.hasFDerivAt.comp x hh.hasFDerivAt).add (hasFDerivAt_const C x)
  ext i
  fin_cases i <;>
    simp [grad2_zero, grad2_one, pdX_def, pdY_def, hcomp.fderiv, mul_comm]

/-- Level-set constancy (`rswlu_wave_arxiv.tex`, eq. 3.4, line 240): if `α(y) = φ₁(h(y)) + C`
with `φ₁` differentiable at `h(x)` and `h` differentiable at `x`, then `∇α(x) · ∇⊥ h(x) = 0`. -/
theorem level_set_func_orth {φ₁ : ℝ → ℝ} {h : Vec2 → ℝ} (C : ℝ) {x : Vec2}
    (hφ₁ : DifferentiableAt ℝ φ₁ (h x)) (hh : DifferentiableAt ℝ h x) :
    dotProduct (grad2 (fun y ↦ φ₁ (h y) + C) x) (perpGrad2 h x) = 0 := by
  rw [grad2_comp_add_const C hφ₁ hh]
  simp [dotProduct, Fin.sum_univ_two, grad2_zero, grad2_one, perpGrad2_zero, perpGrad2_one]
  ring

/-! ### 3. Variance Tensor and Itô-Stokes Drift Identity (`eq. 3.5` & `eq:ISD-ADV`) -/

/-- Orthogonality of the aligned quadratic variation tensor `a = α² (∇⊥ h)(∇⊥ h)ᵀ` to `∇h`
(`rswlu_wave_arxiv.tex`, line 250): `a(x) ∇h(x) = 0`, and hence `∇ · (a ∇h) = 0`. -/
theorem aligned_variance_mulVec_grad2 (α h : Vec2 → ℝ) (x : Vec2) :
    let a : Vec2 → Mat2 := fun y ↦ (α y ^ 2) • outer2 (perpGrad2 h y) (perpGrad2 h y)
    (a x).mulVec (grad2 h x) = 0 ∧ diffOp2 a h x = 0 := by
  dsimp only
  have hmul : ∀ y,
      ((α y ^ 2) • outer2 (perpGrad2 h y) (perpGrad2 h y)).mulVec (grad2 h y) = 0 := by
    intro y
    rw [Matrix.smul_mulVec, outer2_mulVec, perpGrad2_dot_grad2, zero_smul, smul_zero]
  refine ⟨hmul x, ?_⟩
  have hfun : (fun y ↦
      ((α y ^ 2) • outer2 (perpGrad2 h y) (perpGrad2 h y)).mulVec (grad2 h y)) = 0 :=
    funext hmul
  rw [diffOp2_def, hfun, div2_def]
  simp [pdX_def, pdY_def]

/-- Itô–Stokes drift identity (`rswlu_wave_arxiv.tex`, eq. `ISD-ADV`, eq. 3.6, line 248):
for `C²` fields `α, h` satisfying `∇α(x) · ∇⊥ h(x) = 0` and `a = α² (∇⊥ h)(∇⊥ h)ᵀ`,
`∇ · a(x) = α(x)² (∇⊥ h(x) · ∇) ∇⊥ h(x)`. -/
theorem isd_aligned_eq {α h : Vec2 → ℝ} (hα : ContDiff ℝ 2 α) (hh : ContDiff ℝ 2 h) {x : Vec2}
    (horth : dotProduct (grad2 α x) (perpGrad2 h x) = 0) :
    matDiv2 (fun y ↦ (α y ^ 2) • outer2 (perpGrad2 h y) (perpGrad2 h y)) x =
      (α x ^ 2) • advectVec2 (perpGrad2 h) (perpGrad2 h) x := by
  have hαd := differentiableAt_of_contDiff_two hα x
  have hα2d : DifferentiableAt ℝ (fun y ↦ α y ^ 2) x := by
    convert hαd.mul hαd using 1
    ext y
    simp [sq]
  have hp0d : DifferentiableAt ℝ (fun y ↦ perpGrad2 h y 0) x := by
    have hfun : (fun y ↦ perpGrad2 h y 0) = fun y ↦ -pdY h y :=
      funext (perpGrad2_zero h)
    rw [hfun]
    exact (differentiableAt_pdY_of_contDiff_two hh x).neg
  have hp1d : DifferentiableAt ℝ (fun y ↦ perpGrad2 h y 1) x := by
    have hfun : (fun y ↦ perpGrad2 h y 1) = fun y ↦ pdX h y :=
      funext (perpGrad2_one h)
    rw [hfun]
    exact differentiableAt_pdX_of_contDiff_two hh x
  have hpdX_α2 : pdX (fun y ↦ α y ^ 2) x = 2 * α x * pdX α x := by
    have h := pdX_mul hαd hαd
    have hsq : (fun y ↦ α y ^ 2) = fun y ↦ α y * α y := funext fun y ↦ sq (α y)
    rw [hsq, h]
    ring
  have hpdY_α2 : pdY (fun y ↦ α y ^ 2) x = 2 * α x * pdY α x := by
    have h := pdY_mul hαd hαd
    have hsq : (fun y ↦ α y ^ 2) = fun y ↦ α y * α y := funext fun y ↦ sq (α y)
    rw [hsq, h]
    ring
  have horth_c : pdX α x * perpGrad2 h x 0 + pdY α x * perpGrad2 h x 1 = 0 := by
    simpa [dotProduct, Fin.sum_univ_two, grad2_zero, grad2_one] using horth
  have hdiv_c : pdX (fun y ↦ perpGrad2 h y 0) x + pdY (fun y ↦ perpGrad2 h y 1) x = 0 := by
    simpa [div2_def] using div2_perpGrad2 hh x
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, matDiv2_zero, Matrix.smul_apply, outer2_apply,
      smul_eq_mul, Pi.smul_apply, advectVec2_zero, advectScalar2_def,
      dotProduct, Fin.sum_univ_two, grad2_zero, grad2_one]
    have hx0 : pdX (fun y ↦ α y ^ 2 * (perpGrad2 h y 0 * perpGrad2 h y 0)) x =
        pdX (fun y ↦ α y ^ 2) x * (perpGrad2 h x 0 * perpGrad2 h x 0) +
          α x ^ 2 * pdX (fun y ↦ perpGrad2 h y 0 * perpGrad2 h y 0) x :=
      pdX_mul hα2d (hp0d.mul hp0d)
    have hy0 : pdY (fun y ↦ α y ^ 2 * (perpGrad2 h y 0 * perpGrad2 h y 1)) x =
        pdY (fun y ↦ α y ^ 2) x * (perpGrad2 h x 0 * perpGrad2 h x 1) +
          α x ^ 2 * pdY (fun y ↦ perpGrad2 h y 0 * perpGrad2 h y 1) x :=
      pdY_mul hα2d (hp0d.mul hp1d)
    rw [hx0, hy0, hpdX_α2, hpdY_α2, pdX_mul hp0d hp0d, pdY_mul hp0d hp1d]
    linear_combination
      2 * α x * perpGrad2 h x 0 * horth_c + α x ^ 2 * perpGrad2 h x 0 * hdiv_c
  · simp only [Fin.mk_one, Fin.isValue, matDiv2_one, Matrix.smul_apply, outer2_apply,
      smul_eq_mul, Pi.smul_apply, advectVec2_one, advectScalar2_def,
      dotProduct, Fin.sum_univ_two, grad2_zero, grad2_one]
    have hx1 : pdX (fun y ↦ α y ^ 2 * (perpGrad2 h y 1 * perpGrad2 h y 0)) x =
        pdX (fun y ↦ α y ^ 2) x * (perpGrad2 h x 1 * perpGrad2 h x 0) +
          α x ^ 2 * pdX (fun y ↦ perpGrad2 h y 1 * perpGrad2 h y 0) x :=
      pdX_mul hα2d (hp1d.mul hp0d)
    have hy1 : pdY (fun y ↦ α y ^ 2 * (perpGrad2 h y 1 * perpGrad2 h y 1)) x =
        pdY (fun y ↦ α y ^ 2) x * (perpGrad2 h x 1 * perpGrad2 h x 1) +
          α x ^ 2 * pdY (fun y ↦ perpGrad2 h y 1 * perpGrad2 h y 1) x :=
      pdY_mul hα2d (hp1d.mul hp1d)
    rw [hx1, hy1, hpdX_α2, hpdY_α2, pdX_mul hp1d hp0d, pdY_mul hp1d hp1d]
    linear_combination
      2 * α x * perpGrad2 h x 1 * horth_c + α x ^ 2 * perpGrad2 h x 1 * hdiv_c

/-- Reduction of the stationary drift mass equation (`rswlu_wave_arxiv.tex`, eq. 3.6a,
line 255) when `a = α² (∇⊥ h)(∇⊥ h)ᵀ`: since `∇ · (a ∇h) = 0`, the mass equation simplifies
to `(u - ½ ∇ · a) · ∇h + h (∇ · u) = 0`. -/
theorem stationary_mass_reduced_of_aligned {u : Vec2 → Vec2} {h α : Vec2 → ℝ} {x : Vec2}
    (hmass : stoTransportDrift u
      (fun y ↦ (α y ^ 2) • outer2 (perpGrad2 h y) (perpGrad2 h y)) h x +
      h x * div2 u x = 0) :
    advectScalar2 (fun y ↦ u y - (1 / 2 : ℝ) • matDiv2
      (fun z ↦ (α z ^ 2) • outer2 (perpGrad2 h z) (perpGrad2 h z)) y) h x +
      h x * div2 u x = 0 := by
  have hdiff : diffOp2 (fun y ↦ (α y ^ 2) • outer2 (perpGrad2 h y) (perpGrad2 h y)) h x = 0 :=
    (aligned_variance_mulVec_grad2 α h x).2
  rw [stoTransportDrift_def, hdiff, mul_zero, sub_zero] at hmass
  exact hmass

/-! ### 4. Nondimensional Burger Scaling (`eq. 3.8`, lines 267–272) -/

/-- Nondimensional scaling ratio of the Itô–Stokes drift advection `(∇ · a) · ∇u` to the
geostrophic pressure gradient `g ∇h` (`rswlu_wave_arxiv.tex`, eq. 3.8, line 269):
with `a ~ ε T (g H)² / (f₀ L)²`, `∇ · a ~ a / L`, and `∇u ~ (L / T) / L`, the ratio to
`g H / L` equals `ε (g H) / (f₀² L²) = ε Bu`. -/
theorem isd_to_pressure_scaling (ε T g H f₀ L : ℝ)
    (hT : T ≠ 0) (hgH : 0 ≤ g * H) (hf₀ : f₀ ≠ 0) (hL : L ≠ 0) :
    (((ε * T * (g * H) ^ 2 / (f₀ * L) ^ 2) / L) * ((L / T) / L)) / (g * H / L) =
      ε * burgerNumber g H f₀ L := by
  rw [burgerNumber_eq g H f₀ L hgH]
  field_simp [hT, hf₀, hL]

/-- Balance condition between ISD advection and geostrophic pressure gradient
(`rswlu_wave_arxiv.tex`, line 272): when `√ε = L / L_d`, the nondimensional ratio
`ε Bu` equals `1`. -/
theorem isd_balance_uncertainty_threshold (ε g H f₀ L : ℝ)
    (hε : 0 ≤ ε) (hgH_ne : g * H ≠ 0) (hgH : 0 ≤ g * H)
    (hf₀ : f₀ ≠ 0) (hL : L ≠ 0)
    (hsqrt : Real.sqrt ε = L / rossbyRadius g H f₀) :
    ε * burgerNumber g H f₀ L = 1 := by
  have hLd : rossbyRadius g H f₀ ≠ 0 := by
    rw [rossbyRadius_def]
    exact div_ne_zero (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hgH (Ne.symm hgH_ne))) hf₀
  have hε_eq : ε = (L / rossbyRadius g H f₀) ^ 2 := by
    calc
      ε = Real.sqrt ε ^ 2 := (Real.sq_sqrt hε).symm
      _ = (L / rossbyRadius g H f₀) ^ 2 := by rw [hsqrt]
  rw [hε_eq, burgerNumber_def]
  field_simp [hLd, hL]

/-! ### 5. Negligible-ISD Stationary System and Geostrophic Balance (`eq:rsw-sta-final`) -/

/-- Pointwise stationary RSW-LU system in the negligible Itô–Stokes drift regime
(`rswlu_wave_arxiv.tex`, eq. `eq:rsw-sta-final`, eq. 3.9, line 276):
`(u · ∇)u + f₀ u⊥ + g ∇h = 0` and `∇ · (h u) = 0`. -/
noncomputable def IsNegligibleISDStationaryRSWLU (f₀ g : ℝ) (u : Vec2 → Vec2)
    (h : Vec2 → ℝ) (x : Vec2) : Prop :=
  advectVec2 u u x + f₀ • perp2 (u x) + g • grad2 h x = 0 ∧
  div2 (fun y ↦ h y • u y) x = 0

/-- Unfolding equivalence for `IsNegligibleISDStationaryRSWLU`. -/
theorem isNegligibleISDStationaryRSWLU_iff (f₀ g : ℝ) (u : Vec2 → Vec2)
    (h : Vec2 → ℝ) (x : Vec2) :
    IsNegligibleISDStationaryRSWLU f₀ g u h x ↔
      advectVec2 u u x + f₀ • perp2 (u x) + g • grad2 h x = 0 ∧
      div2 (fun y ↦ h y • u y) x = 0 := by
  unfold IsNegligibleISDStationaryRSWLU; rfl

/-- Geostrophic velocity field `u_g = (g / f₀) ∇⊥ h` balancing Coriolis force against
hydrostatic pressure gradient (`rswlu_wave_arxiv.tex`, line 278, corrected sign). -/
noncomputable def geostrophicVelocity (f₀ g : ℝ) (h : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  (g / f₀) • perpGrad2 h x

theorem geostrophicVelocity_def (f₀ g : ℝ) (h : Vec2 → ℝ) (x : Vec2) :
    geostrophicVelocity f₀ g h x = (g / f₀) • perpGrad2 h x := by
  unfold geostrophicVelocity; rfl

@[simp]
theorem geostrophicVelocity_apply (f₀ g : ℝ) (h : Vec2 → ℝ) (x : Vec2) :
    geostrophicVelocity f₀ g h x = (g / f₀) • perpGrad2 h x := by
  unfold geostrophicVelocity; rfl

/-- Exact Coriolis–pressure gradient balance `f₀ u_g⊥ + g ∇h = 0` for `u_g = (g / f₀) ∇⊥ h`. -/
theorem geostrophic_coriolis_pressure_balance (f₀ g : ℝ) (h : Vec2 → ℝ) (x : Vec2)
    (hf₀ : f₀ ≠ 0) :
    f₀ • perp2 (geostrophicVelocity f₀ g h x) + g • grad2 h x = 0 := by
  rw [geostrophicVelocity_apply, perp2_smul, perpGrad2_def, perp2_perp2, smul_neg, smul_neg,
    smul_smul, mul_div_cancel₀ g hf₀, neg_add_cancel]

/-- Geostrophic balance is an exact stationary solution (`rswlu_wave_arxiv.tex`, line 278):
for `C²` surface height `h` and `f₀ ≠ 0`, if the ISD direction vanishes
`(∇⊥ h · ∇) ∇⊥ h = 0`, then `u_g = (g / f₀) ∇⊥ h` satisfies `IsNegligibleISDStationaryRSWLU`
and the martingale momentum condition `(∇⊥ h · ∇) u_g = 0`. -/
theorem geostrophic_balance_is_stationary {h : Vec2 → ℝ} (hh : ContDiff ℝ 2 h)
    {f₀ g : ℝ} (hf₀ : f₀ ≠ 0) {x : Vec2}
    (hisd : advectVec2 (perpGrad2 h) (perpGrad2 h) x = 0) :
    IsNegligibleISDStationaryRSWLU f₀ g (geostrophicVelocity f₀ g h) h x ∧
      advectVec2 (perpGrad2 h) (geostrophicVelocity f₀ g h) x = 0 := by
  have hisd0 : dotProduct (perpGrad2 h x) (grad2 (fun y ↦ perpGrad2 h y 0) x) = 0 := by
    have hc := congrFun hisd 0
    simpa [advectVec2_zero, advectScalar2_def] using hc
  have hisd1 : dotProduct (perpGrad2 h x) (grad2 (fun y ↦ perpGrad2 h y 1) x) = 0 := by
    have hc := congrFun hisd 1
    simpa [advectVec2_one, advectScalar2_def] using hc
  have hmart : advectVec2 (perpGrad2 h) (geostrophicVelocity f₀ g h) x = 0 := by
    ext i
    fin_cases i
    · have h0d : DifferentiableAt ℝ (fun y ↦ perpGrad2 h y 0) x := by
        have hfun : (fun y ↦ perpGrad2 h y 0) = fun y ↦ -pdY h y :=
          funext (perpGrad2_zero h)
        rw [hfun]
        exact (differentiableAt_pdY_of_contDiff_two hh x).neg
      simp only [Fin.zero_eta, Fin.isValue, advectVec2_zero, advectScalar2_def,
        geostrophicVelocity_def, Pi.smul_apply, smul_eq_mul, grad2_zero, grad2_one,
        pdX_const_mul (g / f₀) h0d, pdY_const_mul (g / f₀) h0d,
        dotProduct, Fin.sum_univ_two, Pi.zero_apply]
      simp only [grad2_zero, grad2_one, dotProduct, Fin.sum_univ_two] at hisd0
      linear_combination (g / f₀) * hisd0
    · have h1d : DifferentiableAt ℝ (fun y ↦ perpGrad2 h y 1) x := by
        have hfun : (fun y ↦ perpGrad2 h y 1) = fun y ↦ pdX h y :=
          funext (perpGrad2_one h)
        rw [hfun]
        exact differentiableAt_pdX_of_contDiff_two hh x
      simp only [Fin.mk_one, Fin.isValue, advectVec2_one, advectScalar2_def,
        geostrophicVelocity_def, Pi.smul_apply, smul_eq_mul, grad2_zero, grad2_one,
        pdX_const_mul (g / f₀) h1d, pdY_const_mul (g / f₀) h1d,
        dotProduct, Fin.sum_univ_two, Pi.zero_apply]
      simp only [grad2_zero, grad2_one, dotProduct, Fin.sum_univ_two] at hisd1
      linear_combination (g / f₀) * hisd1
  have hm0 : dotProduct (perpGrad2 h x)
      (grad2 (fun y ↦ geostrophicVelocity f₀ g h y 0) x) = 0 := by
    have hc := congrFun hmart 0
    simpa [advectVec2_zero, advectScalar2_def] using hc
  have hm1 : dotProduct (perpGrad2 h x)
      (grad2 (fun y ↦ geostrophicVelocity f₀ g h y 1) x) = 0 := by
    have hc := congrFun hmart 1
    simpa [advectVec2_one, advectScalar2_def] using hc
  have hadv : advectVec2 (geostrophicVelocity f₀ g h) (geostrophicVelocity f₀ g h) x = 0 := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, advectVec2_zero, advectScalar2_def,
        geostrophicVelocity_def, Pi.smul_apply, smul_eq_mul,
        dotProduct, Fin.sum_univ_two, Pi.zero_apply]
      simp only [geostrophicVelocity_def, Pi.smul_apply, smul_eq_mul,
        dotProduct, Fin.sum_univ_two] at hm0
      linear_combination (g / f₀) * hm0
    · simp only [Fin.mk_one, Fin.isValue, advectVec2_one, advectScalar2_def,
        geostrophicVelocity_def, Pi.smul_apply, smul_eq_mul,
        dotProduct, Fin.sum_univ_two, Pi.zero_apply]
      simp only [geostrophicVelocity_def, Pi.smul_apply, smul_eq_mul,
        dotProduct, Fin.sum_univ_two] at hm1
      linear_combination (g / f₀) * hm1
  have hmom :
      advectVec2 (geostrophicVelocity f₀ g h) (geostrophicVelocity f₀ g h) x +
        f₀ • perp2 (geostrophicVelocity f₀ g h x) + g • grad2 h x = 0 := by
    rw [hadv, zero_add, geostrophic_coriolis_pressure_balance f₀ g h x hf₀]
  have hmass : div2 (fun y ↦ h y • geostrophicVelocity f₀ g h y) x = 0 := by
    have hrew : (fun y ↦ h y • geostrophicVelocity f₀ g h y) =
        fun y ↦ ((g / f₀) * h y) • perpGrad2 h y := by
      ext y i
      simp only [Pi.smul_apply, geostrophicVelocity_def, smul_eq_mul]
      ring
    rw [hrew]
    have hα : ContDiff ℝ 2 (fun y ↦ (g / f₀) * h y) := contDiff_const.mul hh
    rw [div2_smul_perpGrad2_eq_zero_iff hα hh x]
    have hhd := differentiableAt_of_contDiff_two hh x
    have hgrad_α : grad2 (fun y ↦ (g / f₀) * h y) x = (g / f₀) • grad2 h x := by
      ext i
      fin_cases i <;>
        simp [grad2_zero, grad2_one, pdX_const_mul (g / f₀) hhd, pdY_const_mul (g / f₀) hhd]
    rw [hgrad_α]
    simp [dotProduct, Fin.sum_univ_two, grad2_zero, grad2_one,
      perpGrad2_zero, perpGrad2_one]
    ring
  exact ⟨⟨hmom, hmass⟩, hmart⟩

/-- Ageostrophic momentum balance (`rswlu_wave_arxiv.tex`, eq. 3.13, line 292):
under `IsNegligibleISDStationaryRSWLU`, `(∇⊥ h · ∇) u = 0`, and
`u(x) = (g / f₀) ∇⊥ h(x) + v(x)` with `v(x) = ψ' ∇⊥ h(x) + φ' ∇h(x)`,
the ageostrophic component satisfies `φ' (∇h(x) · ∇) u(x) = -f₀ v(x)⊥`. -/
theorem ageostrophic_momentum_balance {f₀ g ψ' φ' : ℝ} {u : Vec2 → Vec2} {h : Vec2 → ℝ}
    {v : Vec2 → Vec2} {x : Vec2}
    (hsta : IsNegligibleISDStationaryRSWLU f₀ g u h x)
    (hmart : advectVec2 (perpGrad2 h) u x = 0)
    (hf₀ : f₀ ≠ 0)
    (hu : u x = geostrophicVelocity f₀ g h x + v x)
    (hv : v x = ψ' • perpGrad2 h x + φ' • grad2 h x) :
    φ' • advectVec2 (grad2 h) u x = -f₀ • perp2 (v x) := by
  have hmom := hsta.1
  have hu_decomp : u x = (g / f₀ + ψ') • perpGrad2 h x + φ' • grad2 h x := by
    rw [hu, hv, geostrophicVelocity_apply, add_smul, add_assoc]
  have hm0 : dotProduct (perpGrad2 h x) (grad2 (fun y ↦ u y 0) x) = 0 := by
    have hc := congrFun hmart 0
    simpa [advectVec2_zero, advectScalar2_def] using hc
  have hm1 : dotProduct (perpGrad2 h x) (grad2 (fun y ↦ u y 1) x) = 0 := by
    have hc := congrFun hmart 1
    simpa [advectVec2_one, advectScalar2_def] using hc
  have hadv_u : advectVec2 u u x = φ' • advectVec2 (grad2 h) u x := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, advectVec2_zero, advectScalar2_def,
        hu_decomp, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        dotProduct, Fin.sum_univ_two]
      simp only [dotProduct, Fin.sum_univ_two] at hm0
      linear_combination (g / f₀ + ψ') * hm0
    · simp only [Fin.mk_one, Fin.isValue, advectVec2_one, advectScalar2_def,
        hu_decomp, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        dotProduct, Fin.sum_univ_two]
      simp only [dotProduct, Fin.sum_univ_two] at hm1
      linear_combination (g / f₀ + ψ') * hm1
  have hcor : f₀ • perp2 (u x) + g • grad2 h x = f₀ • perp2 (v x) := by
    rw [hu, perp2_add, smul_add, add_right_comm,
      geostrophic_coriolis_pressure_balance f₀ g h x hf₀, zero_add]
  rw [hadv_u, add_assoc, hcor] at hmom
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left hmom

/-- Uniqueness of geostrophic balance (`rswlu_wave_arxiv.tex`, eqs. 3.10–3.14, lines 280–298):
if `u` solves the negligible-ISD stationary system with `(∇⊥ h · ∇) u = 0`, `f₀ ≠ 0`,
`∇h(x) ≠ 0`, `u(x) = (g / f₀) ∇⊥ h(x) + v(x)` where `v(x) = ψ' ∇⊥ h(x) + φ' ∇h(x)`, and
`∇h(x)` is an eigenvector of `∇u(x)` with eigenvalue `λ : ℝ` (including `λ = 0` when `∇h(x)`
lies in `ker(∇u(x))`), then `φ' = 0`, `ψ' = 0`, and `u(x) = (g / f₀) ∇⊥ h(x)`. -/
theorem stationary_geostrophic_uniqueness {f₀ g ψ' φ' lam : ℝ} {u : Vec2 → Vec2}
    {h : Vec2 → ℝ} {v : Vec2 → Vec2} {x : Vec2}
    (hsta : IsNegligibleISDStationaryRSWLU f₀ g u h x)
    (hmart : advectVec2 (perpGrad2 h) u x = 0)
    (hf₀ : f₀ ≠ 0)
    (hgrad : grad2 h x ≠ 0)
    (hu : u x = geostrophicVelocity f₀ g h x + v x)
    (hv : v x = ψ' • perpGrad2 h x + φ' • grad2 h x)
    (heig : advectVec2 (grad2 h) u x = lam • grad2 h x) :
    φ' = 0 ∧ ψ' = 0 ∧ u x = geostrophicVelocity f₀ g h x := by
  have hbal := ageostrophic_momentum_balance hsta hmart hf₀ hu hv
  rw [heig, neg_smul] at hbal
  have hv_perp : perp2 (v x) = -ψ' • grad2 h x + φ' • perpGrad2 h x := by
    rw [hv, perp2_add, perp2_smul, perp2_smul, perpGrad2_def, perp2_perp2, smul_neg, neg_smul]
  have hvec : (lam * φ' - f₀ * ψ') • grad2 h x + (f₀ * φ') • perpGrad2 h x = 0 := by
    have h1 : φ' • (lam • grad2 h x) + f₀ • perp2 (v x) = 0 :=
      add_eq_zero_iff_eq_neg.mpr hbal
    rw [hv_perp, smul_add, smul_smul, smul_smul, smul_smul] at h1
    have hc0 := congrFun h1 0
    have hc1 := congrFun h1 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc0 hc1
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
      linear_combination hc0
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
      linear_combination hc1
  have hnsq : normSq2 (grad2 h x) ≠ 0 := mt normSq2_eq_zero.mp hgrad
  have hdot_perp : dotProduct
      ((lam * φ' - f₀ * ψ') • grad2 h x + (f₀ * φ') • perpGrad2 h x)
      (perpGrad2 h x) = 0 := by
    rw [hvec, zero_dotProduct]
  have hφ_prod : f₀ * φ' * normSq2 (grad2 h x) = 0 := by
    have hcalc : dotProduct
        ((lam * φ' - f₀ * ψ') • grad2 h x + (f₀ * φ') • perpGrad2 h x)
        (perpGrad2 h x) = f₀ * φ' * normSq2 (grad2 h x) := by
      simp [dotProduct, Fin.sum_univ_two, normSq2_def, grad2_zero, grad2_one,
        perpGrad2_zero, perpGrad2_one]
      ring
    rwa [hcalc] at hdot_perp
  have hφ : φ' = 0 := by
    have h1 : f₀ * φ' = 0 := (mul_eq_zero.mp hφ_prod).resolve_right hnsq
    exact (mul_eq_zero.mp h1).resolve_left hf₀
  have hdot_grad : dotProduct
      ((lam * φ' - f₀ * ψ') • grad2 h x + (f₀ * φ') • perpGrad2 h x)
      (grad2 h x) = 0 := by
    rw [hvec, zero_dotProduct]
  have hψ_prod : (-f₀ * ψ') * normSq2 (grad2 h x) = 0 := by
    have hcalc : dotProduct
        ((lam * φ' - f₀ * ψ') • grad2 h x + (f₀ * φ') • perpGrad2 h x)
        (grad2 h x) = (-f₀ * ψ') * normSq2 (grad2 h x) := by
      rw [hφ]
      simp [dotProduct, Fin.sum_univ_two, normSq2_def, grad2_zero, grad2_one]
      ring
    rwa [hcalc] at hdot_grad
  have hψ : ψ' = 0 := by
    have h1 : -f₀ * ψ' = 0 := (mul_eq_zero.mp hψ_prod).resolve_right hnsq
    have h2 : f₀ * ψ' = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hf₀
  have hv0 : v x = 0 := by
    rw [hv, hψ, hφ, zero_smul, zero_smul, add_zero]
  refine ⟨hφ, hψ, ?_⟩
  rw [hu, hv0, add_zero]

/-- Explicit counterexample documenting the minus-sign typo in `rswlu_wave_arxiv.tex`
(line 278 & eq. `3.10`, line 282): under the paper's definitions `∇⊥ = [-∂_y, ∂_x]ᵀ` and
`u⊥ = [-v, u]ᵀ` (line 211), the minus-sign velocity `u_err = -(g / f₀) ∇⊥ h` on
`h(x, y) = x` (`g = 9.81`, `f₀ = 10⁻⁴`) gives `f₀ u_err⊥ + g ∇h = [2 g, 0]ᵀ ≠ 0`, whereas
`+(g / f₀) ∇⊥ h` gives exact balance `0`. -/
theorem errata_eq310_neg_sign_counterexample :
    let h : Vec2 → ℝ := fun p ↦ p 0
    let g : ℝ := 9.81
    let f₀ : ℝ := 1e-4
    let u_err : Vec2 → Vec2 := fun p ↦ -(g / f₀) • perpGrad2 h p
    f₀ • perp2 (u_err 0) + g • grad2 h 0 = ![2 * g, 0] ∧
      f₀ • perp2 (u_err 0) + g • grad2 h 0 ≠ 0 ∧
      f₀ • perp2 (geostrophicVelocity f₀ g h 0) + g • grad2 h 0 = 0 := by
  dsimp only
  have hgrad : grad2 (fun p : Vec2 ↦ p 0) 0 = ![1, 0] := by
    have hf : HasFDerivAt (fun p : Vec2 ↦ p 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) 0 :=
      hasFDerivAt_apply 0 0
    ext i
    fin_cases i <;> simp [grad2_zero, grad2_one, pdX_def, pdY_def, hf.fderiv]
  have hperp : perpGrad2 (fun p : Vec2 ↦ p 0) 0 = ![0, 1] := by
    rw [perpGrad2_def, hgrad]
    ext i
    fin_cases i <;> simp [perp2_zero, perp2_one]
  have herr_eq :
      (1e-4 : ℝ) • perp2 (-((9.81 : ℝ) / 1e-4) • perpGrad2 (fun p : Vec2 ↦ p 0) 0) +
        (9.81 : ℝ) • grad2 (fun p : Vec2 ↦ p 0) 0 = ![2 * (9.81 : ℝ), 0] := by
    rw [hperp, hgrad]
    ext i
    fin_cases i <;> norm_num [perp2_zero, perp2_one]
  refine ⟨herr_eq, ?_, geostrophic_coriolis_pressure_balance 1e-4 9.81 (fun p : Vec2 ↦ p 0) 0
    (by norm_num)⟩
  rw [herr_eq]
  intro hzero
  have h0 := congrFun hzero 0
  norm_num at h0

end Papers.arxiv_2304_10183
