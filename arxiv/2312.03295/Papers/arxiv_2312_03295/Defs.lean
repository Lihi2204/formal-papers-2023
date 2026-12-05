module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gung-Min Gie, Youngjoon Hong, Chang-Yeol
   Jung, Dongseok Lee, "Singular Layer Physics-Informed Neural Network Method for
   Convection-Dominated Boundary Layer Problems in Two Dimensions", arXiv:2312.03295,
   https://arxiv.org/abs/2312.03295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions for Singular Layer Boundary Layer Analysis in 2D

Core mathematical definitions shared across the channel, circular, and elliptical convection-
diffusion boundary layer analyses of Gie, Hong, Jung, and Lee (`arXiv:2312.03295`).

## Main declarations

* `E2`, `mkE2`, `prodToE2CLE`: two-dimensional Euclidean space `ℝ²` and coordinate embeddings.
* `partialX`, `partialY`, `iteratedPartialXY`, `partialEta`, `partialTau`,
  `iteratedPartialEtaTau`: Cartesian and boundary-fitted partial derivatives.
* `convectionDiffOp`, `diffMatrix`, `convectionDrift`, `IsWeakConvectionDiffSolution`: the
  singularly perturbed operator `L_ε u = -ε Δu - u_y` and its canonical `H¹₀(Ω)` weak formulation
  via `TauCeti.PDE.IsWeakSolutionDirichlet`.
* `channelOmega`, `ellipseOmega`, `circleOmega`: the open channel, elliptical, and circular domains
  in `ℝ²`, and coordinate rectangles `coordDomain`, `coordDomainLower`, `coordDomainStrip`.
* `upperBoundary`, `limitSol`, `boundaryTrace`: the upper boundary `C_u(x)`, the outer limit
  solution `u⁰(x, y) = ∫_y^{C_u(x)} f(x, s) ds`, and the lower-boundary trace `v⁰(τ)`.
* `SatisfiesCompatibility`, `IsCutoff`: compatibility vanishing conditions at characteristic points
  and smooth boundary-layer cut-off functions.
* `correctorPhi0`, `cutoffCorrectorPhi0`, `IsCorrectorCoeff`: the boundary-layer corrector `φ⁰`,
  cut-off corrector `φ̄⁰`, and the generic coefficient class `a_{0,q}(τ)`.
* `ellipticJacobian`, `ellipticTransformedOp`, `polarTransformedOp`: boundary-fitted coordinate
  metric factor `H` and transformed convection-diffusion operators.

## Source correspondence

Corresponds to equations `\eqref{eq:main}`, `\eqref{e:square}`, `\eqref{e:circle_eq}`,
`\eqref{e:circle_limit}`, `\eqref{e:cor:circle}`, `\eqref{compat:circle}`, `\eqref{e:ellipse}`,
`\eqref{e:ellipse_limit}`, `\eqref{compat:ellpise}`, `\eqref{original pde}`,
`\eqref{delta corrector}`, and `\eqref{e:append_comp_cond}` in
`arXiv:2312.03295`.

-/

@[expose] public section

namespace Papers.arxiv_2312_03295

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Laplacian
open scoped ENNReal Topology

/-- Two-dimensional Euclidean space `ℝ²` equipped with the standard inner product. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y) ∈ E2` from its Cartesian coordinates. -/
noncomputable def mkE2 (x y : ℝ) : E2 :=
  WithLp.toLp 2 ![x, y]

@[simp]
lemma mkE2_apply_zero (x y : ℝ) : mkE2 x y 0 = x := rfl

@[simp]
lemma mkE2_apply_one (x y : ℝ) : mkE2 x y 1 = y := rfl

@[simp]
lemma mkE2_eta (p : E2) : mkE2 (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

lemma mkE2_inj {x₁ y₁ x₂ y₂ : ℝ} : mkE2 x₁ y₁ = mkE2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun p : E2 ↦ p 0) h,
      by simpa using congrArg (fun p : E2 ↦ p 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The continuous linear equivalence `(x, y) ↦ mkE2 x y` between `ℝ × ℝ` and `E2`. -/
noncomputable def prodToE2CLE : (ℝ × ℝ) ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ mkE2 p.1 p.2
      invFun := fun q ↦ (q 0, q 1)
      left_inv := fun p ↦ Prod.ext rfl rfl
      right_inv := fun q ↦ mkE2_eta q
      map_add' := fun p q ↦ by
        ext i
        fin_cases i <;> simp [mkE2]
      map_smul' := fun c p ↦ by
        ext i
        fin_cases i <;> simp [mkE2] }

@[simp]
lemma prodToE2CLE_apply (p : ℝ × ℝ) : prodToE2CLE p = mkE2 p.1 p.2 := rfl

@[simp]
lemma prodToE2CLE_symm_apply (q : E2) : prodToE2CLE.symm q = (q 0, q 1) := rfl

lemma continuous_mkE2 : Continuous (fun p : ℝ × ℝ ↦ mkE2 p.1 p.2) :=
  prodToE2CLE.continuous

lemma contDiff_mkE2 {n : WithTop ℕ∞} : ContDiff ℝ n (fun p : ℝ × ℝ ↦ mkE2 p.1 p.2) :=
  prodToE2CLE.contDiff

lemma mkE2_norm_sq (x y : ℝ) : ‖mkE2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

/-! ### Partial Derivatives -/

/-- First partial derivative `∂_x f(x, y)` in Cartesian coordinates. -/
noncomputable def partialX (f : E2 → ℝ) (p : E2) : ℝ :=
  deriv (fun x ↦ f (mkE2 x (p 1))) (p 0)

lemma partialX_apply (f : E2 → ℝ) (p : E2) :
    partialX f p = deriv (fun x ↦ f (mkE2 x (p 1))) (p 0) := rfl

/-- First partial derivative `∂_y f(x, y)` in Cartesian coordinates. -/
noncomputable def partialY (f : E2 → ℝ) (p : E2) : ℝ :=
  deriv (fun y ↦ f (mkE2 (p 0) y)) (p 1)

lemma partialY_apply (f : E2 → ℝ) (p : E2) :
    partialY f p = deriv (fun y ↦ f (mkE2 (p 0) y)) (p 1) := rfl

/-- Mixed iterated partial derivative `∂_x^α ∂_y^β f(x, y)` in Cartesian coordinates. -/
noncomputable def iteratedPartialXY (f : E2 → ℝ) (α β : ℕ) (p : E2) : ℝ :=
  iteratedDeriv α (fun x ↦ iteratedDeriv β (fun y ↦ f (mkE2 x y)) (p 1)) (p 0)

lemma iteratedPartialXY_apply (f : E2 → ℝ) (α β : ℕ) (p : E2) :
    iteratedPartialXY f α β p =
      iteratedDeriv α (fun x ↦ iteratedDeriv β (fun y ↦ f (mkE2 x y)) (p 1)) (p 0) := rfl

lemma iteratedPartialXY_zero_zero (f : E2 → ℝ) (p : E2) :
    iteratedPartialXY f 0 0 p = f p := by
  simp [iteratedPartialXY]

lemma iteratedPartialXY_one_zero (f : E2 → ℝ) (p : E2) :
    iteratedPartialXY f 1 0 p = partialX f p := by
  simp [iteratedPartialXY, partialX, iteratedDeriv_one]

lemma iteratedPartialXY_zero_one (f : E2 → ℝ) (p : E2) :
    iteratedPartialXY f 0 1 p = partialY f p := by
  simp [iteratedPartialXY, partialY, iteratedDeriv_one]

/-- First partial derivative `∂_η φ(η, τ)` in boundary-fitted coordinates. -/
noncomputable def partialEta (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun η ↦ φ (η, p.2)) p.1

lemma partialEta_apply (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialEta φ p = deriv (fun η ↦ φ (η, p.2)) p.1 := rfl

/-- First partial derivative `∂_τ φ(η, τ)` in boundary-fitted coordinates. -/
noncomputable def partialTau (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun τ ↦ φ (p.1, τ)) p.2

lemma partialTau_apply (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialTau φ p = deriv (fun τ ↦ φ (p.1, τ)) p.2 := rfl

/-- Mixed iterated partial derivative `∂_η^s ∂_τ^m φ(η, τ)` in boundary-fitted coordinates. -/
noncomputable def iteratedPartialEtaTau (φ : ℝ × ℝ → ℝ) (s m : ℕ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv s (fun η ↦ iteratedDeriv m (fun τ ↦ φ (η, τ)) p.2) p.1

lemma iteratedPartialEtaTau_apply (φ : ℝ × ℝ → ℝ) (s m : ℕ) (p : ℝ × ℝ) :
    iteratedPartialEtaTau φ s m p =
      iteratedDeriv s (fun η ↦ iteratedDeriv m (fun τ ↦ φ (η, τ)) p.2) p.1 := rfl

lemma iteratedPartialEtaTau_zero_zero (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    iteratedPartialEtaTau φ 0 0 p = φ p := by
  simp [iteratedPartialEtaTau]

lemma iteratedPartialEtaTau_one_zero (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    iteratedPartialEtaTau φ 1 0 p = partialEta φ p := by
  simp [iteratedPartialEtaTau, partialEta, iteratedDeriv_one]

lemma iteratedPartialEtaTau_zero_one (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    iteratedPartialEtaTau φ 0 1 p = partialTau φ p := by
  simp [iteratedPartialEtaTau, partialTau, iteratedDeriv_one]

/-! ### Convection-Diffusion Operator & Weak Formulation -/

/-- Classical convection-diffusion operator `L_ε u := -ε Δu - u_y` (`\eqref{eq:main}`). -/
noncomputable def convectionDiffOp (ε : ℝ) (u : E2 → ℝ) (p : E2) : ℝ :=
  -ε * Δ u p - partialY u p

lemma convectionDiffOp_apply (ε : ℝ) (u : E2 → ℝ) (p : E2) :
    convectionDiffOp ε u p = -ε * Δ u p - partialY u p := rfl

/-- Diffusion matrix `a(x) = ε I₂` for the operator `L_ε u = -ε Δu - u_y`. -/
def diffMatrix (ε : ℝ) : E2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)

lemma diffMatrix_apply (ε : ℝ) (p : E2) :
    diffMatrix ε p = ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Constant convection drift vector `b(x) = -e_y` for `L_ε u = -ε Δu - u_y`. -/
noncomputable def convectionDrift : E2 → E2 :=
  fun _ ↦ -EuclideanSpace.single 1 (1 : ℝ)

lemma convectionDrift_apply (p : E2) :
    convectionDrift p = -EuclideanSpace.single 1 (1 : ℝ) := rfl

/-- Weak `H¹₀(Ω)` solution of `-ε Δu - u_y = f` in `Ω`, `u = 0` on `∂Ω`, defined directly
via `TauCeti.PDE.IsWeakSolutionDirichlet`. -/
def IsWeakConvectionDiffSolution (Ω : Opens E2) (ε : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E2))) (u : TauCeti.W1p0 volume Ω 2) : Prop :=
  TauCeti.PDE.IsWeakSolutionDirichlet (diffMatrix ε) convectionDrift 0 f u

lemma isWeakConvectionDiffSolution_iff (Ω : Opens E2) (ε : ℝ)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E2))) (u : TauCeti.W1p0 volume Ω 2) :
    IsWeakConvectionDiffSolution Ω ε f u ↔
      ∀ v : TauCeti.W1p0 volume Ω 2,
        TauCeti.PDE.energyFormH1 (diffMatrix ε) convectionDrift 0
          (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) =
          ∫ x in (Ω : Set E2), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x :=
  TauCeti.PDE.isWeakSolutionDirichlet_iff f u

/-! ### Domains -/

/-- Open channel domain `Ω = (0, 1) × (0, 1) ⊂ ℝ²` (`\eqref{e:square}`). -/
def channelOmega : Opens E2 where
  carrier := {p : E2 | 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1}
  is_open' := by
    have h0 : Continuous (fun p : E2 ↦ p 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun p : E2 ↦ p 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isOpen_lt continuous_const h0).inter
      ((isOpen_lt h0 continuous_const).inter
        ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))

lemma mem_channelOmega_iff (p : E2) :
    p ∈ (channelOmega : Set E2) ↔ 0 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 1 := Iff.rfl

/-- Open elliptical domain `Ω = {(x, y) | x²/A² + y²/B² < 1}` (`\eqref{e:ellipse}`). -/
def ellipseOmega (A B : ℝ) : Opens E2 where
  carrier := {p : E2 | (p 0) ^ 2 / A ^ 2 + (p 1) ^ 2 / B ^ 2 < 1}
  is_open' := by
    have h0 : Continuous (fun p : E2 ↦ p 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun p : E2 ↦ p 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact isOpen_lt
      (((h0.pow 2).div_const (A ^ 2)).add ((h1.pow 2).div_const (B ^ 2)))
      continuous_const

lemma mem_ellipseOmega_iff (A B : ℝ) (p : E2) :
    p ∈ (ellipseOmega A B : Set E2) ↔ (p 0) ^ 2 / A ^ 2 + (p 1) ^ 2 / B ^ 2 < 1 := Iff.rfl

/-- Open unit circular domain `Ω = {(x, y) | x² + y² < 1}` (`\eqref{e:circle_eq}`). -/
def circleOmega : Opens E2 := ellipseOmega 1 1

lemma mem_circleOmega_iff (p : E2) :
    p ∈ (circleOmega : Set E2) ↔ (p 0) ^ 2 + (p 1) ^ 2 < 1 := by
  change p ∈ (ellipseOmega 1 1 : Set E2) ↔ _
  rw [mem_ellipseOmega_iff]
  simp

lemma coe_circleOmega_eq_ball : (circleOmega : Set E2) = Metric.ball 0 1 := by
  ext p
  rw [mem_circleOmega_iff, Metric.mem_ball, dist_zero_right]
  have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  constructor
  · intro h
    nlinarith [norm_nonneg p]
  · intro h
    nlinarith [norm_nonneg p]

lemma ellipseOmega_subset_ball {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (ellipseOmega A B : Set E2) ⊆ Metric.ball 0 (max A B + 1) := by
  intro p hp
  rw [mem_ellipseOmega_iff] at hp
  rw [Metric.mem_ball, dist_zero_right]
  have hM : 0 < max A B := lt_max_of_lt_left hA
  have h1 : (p 0) ^ 2 / (max A B) ^ 2 ≤ (p 0) ^ 2 / A ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hA)
      (pow_le_pow_left₀ hA.le (le_max_left A B) 2)
  have h2 : (p 1) ^ 2 / (max A B) ^ 2 ≤ (p 1) ^ 2 / B ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hB)
      (pow_le_pow_left₀ hB.le (le_max_right A B) 2)
  have hsum : ((p 0) ^ 2 + (p 1) ^ 2) / (max A B) ^ 2 < 1 := by
    rw [add_div]
    linarith
  have hnorm_sq : ‖p‖ ^ 2 < (max A B) ^ 2 := by
    have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    rw [hsq]
    rwa [div_lt_one (sq_pos_of_pos hM)] at hsum
  have hlt : ‖p‖ < max A B := by nlinarith [norm_nonneg p]
  linarith

lemma isBounded_ellipseOmega {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Bornology.IsBounded (ellipseOmega A B : Set E2) :=
  Metric.isBounded_ball.subset (ellipseOmega_subset_ball hA hB)

lemma isBounded_circleOmega : Bornology.IsBounded (circleOmega : Set E2) :=
  isBounded_ellipseOmega zero_lt_one zero_lt_one

lemma ellipseOmega_y_mem_Icc {A B : ℝ} (hB : 0 < B) {p : E2}
    (hp : p ∈ (ellipseOmega A B : Set E2)) : p 1 ∈ Icc (-B) B := by
  rw [mem_ellipseOmega_iff] at hp
  have hx : 0 ≤ (p 0) ^ 2 / A ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hy : (p 1) ^ 2 / B ^ 2 < 1 := by linarith
  have hy2 : (p 1) ^ 2 < B ^ 2 := (div_lt_one (sq_pos_of_pos hB)).mp hy
  constructor <;> nlinarith

/-- Open coordinate rectangle `D = (0, R) × (0, 2π)` in boundary-fitted coordinates `(η, τ)`. -/
noncomputable def coordDomain (R : ℝ) : Set (ℝ × ℝ) :=
  Ioo 0 R ×ˢ Ioo 0 (2 * Real.pi)

lemma coordDomain_def (R : ℝ) : coordDomain R = Ioo 0 R ×ˢ Ioo 0 (2 * Real.pi) := rfl

/-- Lower half coordinate rectangle `(0, R) × (π, 2π)` where the boundary layer lives. -/
noncomputable def coordDomainLower (R : ℝ) : Set (ℝ × ℝ) :=
  Ioo 0 R ×ˢ Ioo Real.pi (2 * Real.pi)

lemma coordDomainLower_def (R : ℝ) :
    coordDomainLower R = Ioo 0 R ×ˢ Ioo Real.pi (2 * Real.pi) := rfl

/-- Collar strip `D_{3R/4} = (0, 3R/4) × (0, 2π)` containing the cut-off support. -/
noncomputable def coordDomainStrip (R : ℝ) : Set (ℝ × ℝ) :=
  Ioo 0 (3 * R / 4) ×ˢ Ioo 0 (2 * Real.pi)

lemma coordDomainStrip_def (R : ℝ) :
    coordDomainStrip R = Ioo 0 (3 * R / 4) ×ˢ Ioo 0 (2 * Real.pi) := rfl

/-! ### Limit Solution, Compatibility Conditions & Cut-off Correctors -/

/-- Upper semi-ellipse height `C_u(x) = B √(1 - x²/A²)` (`\eqref{limit solution}`). -/
noncomputable def upperBoundary (A B x : ℝ) : ℝ :=
  B * Real.sqrt (1 - x ^ 2 / A ^ 2)

lemma upperBoundary_apply (A B x : ℝ) :
    upperBoundary A B x = B * Real.sqrt (1 - x ^ 2 / A ^ 2) := rfl

/-- Outer limit solution `u⁰(x, y) = ∫_y^{C_u(x)} f(x, s) ds` of `-u⁰_y = f`, `u⁰|_{Γ_+} = 0`
(`\eqref{limit solution}`). -/
noncomputable def limitSol (A B : ℝ) (f : E2 → ℝ) (p : E2) : ℝ :=
  ∫ s in p 1..upperBoundary A B (p 0), f (mkE2 (p 0) s)

lemma limitSol_apply (A B : ℝ) (f : E2 → ℝ) (p : E2) :
    limitSol A B f p = ∫ s in p 1..upperBoundary A B (p 0), f (mkE2 (p 0) s) := rfl

/-- Negative lower-boundary trace `v⁰(τ) = -u⁰(A cos τ, B sin τ)` (`Appendix.tex:129`). -/
noncomputable def boundaryTrace (A B : ℝ) (f : E2 → ℝ) (τ : ℝ) : ℝ :=
  -limitSol A B f (mkE2 (A * Real.cos τ) (B * Real.sin τ))

lemma boundaryTrace_apply (A B : ℝ) (f : E2 → ℝ) (τ : ℝ) :
    boundaryTrace A B f τ = -limitSol A B f (mkE2 (A * Real.cos τ) (B * Real.sin τ)) := rfl

lemma boundaryTrace_eq_integral {A B : ℝ} (hA : 0 < A) (f : E2 → ℝ) {τ : ℝ}
    (hτ : τ ∈ Icc Real.pi (2 * Real.pi)) :
    boundaryTrace A B f τ =
      ∫ s in (-B * Real.sin τ)..(B * Real.sin τ), f (mkE2 (A * Real.cos τ) s) := by
  have hsin : Real.sin τ ≤ 0 := by
    have h := Real.sin_nonneg_of_mem_Icc (x := τ - Real.pi)
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [Real.sin_sub_pi] at h
    linarith
  have hCu : upperBoundary A B (A * Real.cos τ) = -B * Real.sin τ := by
    unfold upperBoundary
    have hsq : 1 - (A * Real.cos τ) ^ 2 / A ^ 2 = (Real.sin τ) ^ 2 := by
      have hA0 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA.ne'
      rw [mul_pow, mul_div_cancel_left₀ _ hA0]
      linarith [Real.sin_sq_add_cos_sq τ]
    rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonpos hsin]
    ring
  simp only [boundaryTrace, limitSol, mkE2_apply_zero, mkE2_apply_one, hCu]
  rw [intervalIntegral.integral_symm, neg_neg]

/-- Compatibility condition of order `M` at the characteristic points `(±A, 0)`:
`∂_x^α ∂_y^β f(±A, 0) = 0` for all `α, β ∈ ℕ` with `2α + β ≤ M`
(`\eqref{compat:circle}`, `\eqref{compat:ellpise}`, `\eqref{e:append_comp_cond}`). -/
def SatisfiesCompatibility (A : ℝ) (M : ℕ) (f : E2 → ℝ) : Prop :=
  ∀ α β : ℕ, 2 * α + β ≤ M →
    iteratedPartialXY f α β (mkE2 A 0) = 0 ∧ iteratedPartialXY f α β (mkE2 (-A) 0) = 0

lemma satisfiesCompatibility_iff (A : ℝ) (M : ℕ) (f : E2 → ℝ) :
    SatisfiesCompatibility A M f ↔
      ∀ α β : ℕ, 2 * α + β ≤ M →
        iteratedPartialXY f α β (mkE2 A 0) = 0 ∧
          iteratedPartialXY f α β (mkE2 (-A) 0) = 0 := Iff.rfl

/-- Smooth cut-off function `δ(η)` equal to `1` on `[0, R/2]` and `0` on `[3R/4, R]`
(`Circular_Domain.tex:61`, `Appendix.tex:85`). -/
def IsCutoff (R : ℝ) (δ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 δ ∧ (∀ η ∈ Icc 0 (R / 2), δ η = 1) ∧ (∀ η ∈ Icc (3 * R / 4) R, δ η = 0)

lemma isCutoff_iff (R : ℝ) (δ : ℝ → ℝ) :
    IsCutoff R δ ↔
      ContDiff ℝ 2 δ ∧ (∀ η ∈ Icc 0 (R / 2), δ η = 1) ∧
        (∀ η ∈ Icc (3 * R / 4) R, δ η = 0) := Iff.rfl

/-- Boundary-layer corrector `φ⁰(η, τ) = v⁰(τ) exp((A sin τ / ε) η) χ_{[π, 2π]}(τ)` in
boundary-fitted coordinates (`Appendix.tex:78`). -/
noncomputable def correctorPhi0 (A : ℝ) (v0 : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 ∈ Icc Real.pi (2 * Real.pi) then
    v0 p.2 * Real.exp (A * Real.sin p.2 / ε * p.1)
  else 0

lemma correctorPhi0_apply (A : ℝ) (v0 : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    correctorPhi0 A v0 ε p =
      if p.2 ∈ Icc Real.pi (2 * Real.pi) then
        v0 p.2 * Real.exp (A * Real.sin p.2 / ε * p.1)
      else 0 := rfl

/-- Cut-off boundary-layer corrector `φ̄⁰(η, τ) = φ⁰(η, τ) δ(η)` in boundary-fitted coordinates
(`Appendix.tex:83`). -/
noncomputable def cutoffCorrectorPhi0 (A : ℝ) (v0 : ℝ → ℝ) (δ : ℝ → ℝ) (ε : ℝ)
    (p : ℝ × ℝ) : ℝ :=
  correctorPhi0 A v0 ε p * δ p.1

lemma cutoffCorrectorPhi0_apply (A : ℝ) (v0 : ℝ → ℝ) (δ : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) :
    cutoffCorrectorPhi0 A v0 δ ε p = correctorPhi0 A v0 ε p * δ p.1 := rfl

/-- Membership in the generic coefficient class `a_{0,q}(τ)` of Jung--Temam (2011) and
`Appendix.tex:127-131`: finite sums of terms `c(τ) * (sin τ)^(-j) * (v⁰)^(r)(τ)` with
`c ∈ C^∞(ℝ)`, `j ∈ ℤ`, `r ∈ ℕ`, and `j + r ≤ q`. When `q < 0`, every term has `j < 0`, so
`(sin τ)^(-j)` is a positive power of `sin τ` and every `a_{0,q}` is smooth on `ℝ`. -/
inductive IsCorrectorCoeff (v0 : ℝ → ℝ) : ℤ → (ℝ → ℝ) → Prop
  | zero (q : ℤ) : IsCorrectorCoeff v0 q 0
  | term {q : ℤ} {c : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (j : ℤ) (r : ℕ) (hjr : j + r ≤ q) :
      IsCorrectorCoeff v0 q (fun τ ↦ c τ * (Real.sin τ) ^ (-j) * iteratedDeriv r v0 τ)
  | add {q : ℤ} {a b : ℝ → ℝ} (ha : IsCorrectorCoeff v0 q a) (hb : IsCorrectorCoeff v0 q b) :
      IsCorrectorCoeff v0 q (fun τ ↦ a τ + b τ)

/-! ### Boundary-Fitted Coordinate Operators -/

/-- Elliptic coordinate metric factor `H(η, τ) = (a sinh(R - η) cos τ)² + (a cosh(R - η) sin τ)²`
(`Appendix.tex:48`). -/
noncomputable def ellipticJacobian (a R : ℝ) (p : ℝ × ℝ) : ℝ :=
  (a * Real.sinh (R - p.1) * Real.cos p.2) ^ 2 + (a * Real.cosh (R - p.1) * Real.sin p.2) ^ 2

lemma ellipticJacobian_apply (a R : ℝ) (p : ℝ × ℝ) :
    ellipticJacobian a R p =
      (a * Real.sinh (R - p.1) * Real.cos p.2) ^ 2 +
        (a * Real.cosh (R - p.1) * Real.sin p.2) ^ 2 := rfl

/-- Convection-diffusion operator `L_ε` in elliptic coordinates `(η, τ)` (`Appendix.tex:45`). -/
noncomputable def ellipticTransformedOp (a R ε : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / ellipticJacobian a R p) *
    (-ε * (iteratedPartialEtaTau v 2 0 p + iteratedPartialEtaTau v 0 2 p) +
      (a * Real.cosh (R - p.1) * Real.sin p.2) * partialEta v p -
      (a * Real.sinh (R - p.1) * Real.cos p.2) * partialTau v p)

lemma ellipticTransformedOp_apply (a R ε : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ellipticTransformedOp a R ε v p =
      (1 / ellipticJacobian a R p) *
        (-ε * (iteratedPartialEtaTau v 2 0 p + iteratedPartialEtaTau v 0 2 p) +
          (a * Real.cosh (R - p.1) * Real.sin p.2) * partialEta v p -
          (a * Real.sinh (R - p.1) * Real.cos p.2) * partialTau v p) := rfl

/-- Convection-diffusion operator `P_ε` in circular boundary-fitted polar coordinates `(η, τ)`
(`Circular_Domain.tex:33-38`). -/
noncomputable def polarTransformedOp (ε : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / (1 - p.1) ^ 2) *
    (-ε * (iteratedPartialEtaTau v 0 2 p - (1 - p.1) * partialEta v p +
        (1 - p.1) ^ 2 * iteratedPartialEtaTau v 2 0 p) +
      (1 - p.1) ^ 2 * Real.sin p.2 * partialEta v p -
      (1 - p.1) * Real.cos p.2 * partialTau v p)

lemma polarTransformedOp_apply (ε : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    polarTransformedOp ε v p =
      (1 / (1 - p.1) ^ 2) *
        (-ε * (iteratedPartialEtaTau v 0 2 p - (1 - p.1) * partialEta v p +
            (1 - p.1) ^ 2 * iteratedPartialEtaTau v 2 0 p) +
          (1 - p.1) ^ 2 * Real.sin p.2 * partialEta v p -
          (1 - p.1) * Real.cos p.2 * partialTau v p) := rfl

end Papers.arxiv_2312_03295
