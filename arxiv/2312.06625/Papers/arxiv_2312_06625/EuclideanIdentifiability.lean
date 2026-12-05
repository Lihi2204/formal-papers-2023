module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyan Guo, Chenchen Mou, Xianjin Yang,
   Chao Zhou, "Decoding Mean Field Games from Population and Environment Observations By
   Gaussian Processes", arXiv:2312.06625 (v1), https://arxiv.org/abs/2312.06625. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Euclidean MFG Identifiability and Viscosity Gauge Non-Uniqueness

This module formalizes the Euclidean coordinate differential operators, the time-dependent
mean field game (MFG) system, known-viscosity (`ν = 1`) strategy identifiability,
unknown-viscosity gauge invariance `(ν, u) ↦ (ν + C, u - C log m)`, and a non-constant
Gaussian heat-kernel witness from Section 1 of Guo, Mou, Yang, and Zhou,
"Decoding Mean Field Games from Population and Environment Observations By Gaussian Processes"
(`arXiv:2312.06625v1`), under standard Lean axioms.

## Main declarations

* `sqEuclideanNorm`, `coordGrad`, `coordDiv`, `coordLaplacian`: Euclidean squared norm and
  coordinate differential operators on `Fin d → ℝ`.
* `quadHam`, `SolvesIntroFokkerPlanck`, `SolvesIntroMFG`: quadratic Hamiltonian and time-dependent
  forward-backward MFG PDE system on `(0, T) × ℝ^d`.
* `identifiability_euclidean_flux`, `identifiability_euclidean_of_hasCompactSupport`,
  `identifiability_introMFG_euclidean`: known-viscosity (`ν = 1`) strategy identifiability on
  `Fin (n + 1) → ℝ`.
* `fokkerPlanck_viscosity_gauge`, `fokkerPlanck_viscosity_gauge_on_Ioo`,
  `SolvesStationaryFokkerPlanck`, `stationary_fokkerPlanck_viscosity_gauge`: unknown-viscosity
  gauge invariance `(ν, u) ↦ (ν + C, u - C log m)`.
* `gaussHeat`, `witness_gaussHeat_introMFG_and_gauge`: non-constant 1D Gaussian heat-kernel
  witness for `SolvesIntroMFG` and its gauge family.

## Source correspondence

* Section 1 (`arXiv:2312.06625v1`, (1.1) and identifiability discussion):
  time-dependent MFG system, quadratic Hamiltonian, known-viscosity strategy identifiability,
  and unknown-viscosity gauge non-uniqueness.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2312_06625

/-! ### Coordinate differential operators on `Fin d → ℝ` -/

/-- The squared Euclidean norm `∑ i, (v i) ^ 2` on coordinate space `Fin d → ℝ`. -/
def sqEuclideanNorm {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ i : Fin d, (v i) ^ 2

theorem sqEuclideanNorm_def {d : ℕ} (v : Fin d → ℝ) :
    sqEuclideanNorm v = ∑ i : Fin d, (v i) ^ 2 := by rfl

@[simp] theorem sqEuclideanNorm_apply {d : ℕ} (v : Fin d → ℝ) :
    sqEuclideanNorm v = ∑ i : Fin d, (v i) ^ 2 := by rfl

theorem sqEuclideanNorm_zero (d : ℕ) : sqEuclideanNorm (0 : Fin d → ℝ) = 0 := by
  simp

/-- The coordinate gradient `∇u(x)` of a scalar function `u : (Fin d → ℝ) → ℝ`. -/
def coordGrad {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ fderiv ℝ u x (Pi.single i 1)

theorem coordGrad_def {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordGrad u x = fun i ↦ fderiv ℝ u x (Pi.single i 1) := by rfl

@[simp] theorem coordGrad_apply {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    coordGrad u x i = fderiv ℝ u x (Pi.single i 1) := by rfl

theorem coordGrad_const {d : ℕ} (c : ℝ) (x : Fin d → ℝ) : coordGrad (fun _ ↦ c) x = 0 := by
  ext i; simp [coordGrad_apply]

theorem coordGrad_zero {d : ℕ} (x : Fin d → ℝ) :
    coordGrad (0 : (Fin d → ℝ) → ℝ) x = 0 := coordGrad_const 0 x

theorem coordGrad_sub {d : ℕ} {u v : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordGrad (fun y ↦ u y - v y) x = coordGrad u x - coordGrad v x := by
  ext i; simp [coordGrad_apply, fderiv_fun_sub hu hv]

theorem coordGrad_smul {d : ℕ} (c : ℝ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordGrad (fun y ↦ c * u y) x = c • coordGrad u x := by
  by_cases hc : c = 0
  · subst hc; simpa using coordGrad_const (0 : ℝ) x
  · have : Invertible c := invertibleOfNonzero hc
    have hfun : (fun y ↦ c * u y) = c • u := funext fun y ↦ (smul_eq_mul c (u y)).symm
    ext i; rw [coordGrad_apply, hfun, fderiv_const_smul_of_invertible]; simp [coordGrad_apply]

theorem coordGrad_log {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) :
    coordGrad (fun y ↦ Real.log (f y)) x = (f x)⁻¹ • coordGrad f x := by
  ext i; simp [coordGrad_apply, (hf.hasFDerivAt.log hfx).fderiv]

theorem coordGrad_periodic {d : ℕ} {u : (Fin d → ℝ) → ℝ} {p : Fin d → ℝ}
    (hu : Function.Periodic u p) : Function.Periodic (coordGrad u) p := fun x ↦ by
  ext i; simp [coordGrad_apply, hu.fderiv x]

theorem contDiffAt_coordGrad {d : ℕ} {n : WithTop ℕ∞} {u : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hu : ContDiffAt ℝ (n + 1) u x) : ContDiffAt ℝ n (coordGrad u) x :=
  contDiffAt_pi.2 fun _ ↦ (hu.fderiv_right le_rfl).clm_apply contDiffAt_const

theorem contDiff_coordGrad {d : ℕ} {n : WithTop ℕ∞} {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ (n + 1) u) : ContDiff ℝ n (coordGrad u) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_coordGrad hu.contDiffAt

/-- The coordinate divergence `div F(x)` of a vector field `F : (Fin d → ℝ) → (Fin d → ℝ)`. -/
def coordDiv {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (Pi.single i 1)

theorem coordDiv_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    coordDiv F x = ∑ i : Fin d, fderiv ℝ (fun y ↦ F y i) x (Pi.single i 1) := by rfl

theorem coordDiv_eq_sum_fderiv_apply {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)} {x : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F x) :
    coordDiv F x = ∑ i : Fin d, fderiv ℝ F x (Pi.single i 1) i := by
  rw [coordDiv_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : HasFDerivAt ((fun f : Fin d → ℝ ↦ f i) ∘ F)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp (fderiv ℝ F x)) x :=
    (hasFDerivAt_apply i (F x)).comp x hF.hasFDerivAt
  change fderiv ℝ ((fun f : Fin d → ℝ ↦ f i) ∘ F) x (Pi.single i 1) = _; rw [hcomp.fderiv]; rfl

@[simp] theorem coordDiv_zero {d : ℕ} (x : Fin d → ℝ) :
    coordDiv (0 : (Fin d → ℝ) → (Fin d → ℝ)) x = 0 := by simp [coordDiv_def]

@[simp] theorem coordDiv_const {d : ℕ} (c : Fin d → ℝ) (x : Fin d → ℝ) :
    coordDiv (fun _ ↦ c) x = 0 := by simp [coordDiv_def]

theorem coordDiv_congr_nhds {d : ℕ} {F₁ F₂ : (Fin d → ℝ) → (Fin d → ℝ)} {x : Fin d → ℝ}
    (h : F₁ =ᶠ[𝓝 x] F₂) : coordDiv F₁ x = coordDiv F₂ x := by
  rw [coordDiv_def, coordDiv_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ F₁ y i) =ᶠ[𝓝 x] (fun y ↦ F₂ y i) := h.mono fun y hy ↦ congrFun hy i
  rw [hi.fderiv_eq]

theorem coordDiv_neg {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    coordDiv (fun y ↦ -F y) x = -coordDiv F x := by
  simp only [coordDiv_def, Pi.neg_apply, fderiv_fun_neg, neg_apply, Finset.sum_neg_distrib]

theorem coordDiv_sub {d : ℕ} {F G : (Fin d → ℝ) → (Fin d → ℝ)} {x : Fin d → ℝ}
    (hF : ∀ i, DifferentiableAt ℝ (fun y ↦ F y i) x)
    (hG : ∀ i, DifferentiableAt ℝ (fun y ↦ G y i) x) :
    coordDiv (fun y ↦ F y - G y) x = coordDiv F x - coordDiv G x := by
  simp only [coordDiv_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [fderiv_fun_sub (hF i) (hG i)]; rfl

theorem coordDiv_const_smul {d : ℕ} (c : ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    coordDiv (fun y ↦ c • F y) x = c * coordDiv F x := by
  by_cases hc : c = 0
  · subst hc; simp [coordDiv_def]
  · have : Invertible c := invertibleOfNonzero hc
    have hfun : ∀ i, (fun y ↦ (c • F y) i) = c • (fun y ↦ F y i) := fun _ ↦ rfl
    simp only [coordDiv_def, hfun, fderiv_const_smul_of_invertible, smul_apply, smul_eq_mul,
      Finset.mul_sum]

theorem coordDiv_smul {d : ℕ} {f : (Fin d → ℝ) → ℝ} {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {x : Fin d → ℝ} (hf : DifferentiableAt ℝ f x)
    (hF : ∀ i, DifferentiableAt ℝ (fun y ↦ F y i) x) :
    coordDiv (fun y ↦ f y • F y) x = f x * coordDiv F x + ∑ i : Fin d, coordGrad f x i * F x i := by
  simp only [coordDiv_def, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ i : Fin d, fderiv ℝ (fun y ↦ f y * F y i) x (Pi.single i 1) =
      f x * fderiv ℝ (fun y ↦ F y i) x (Pi.single i 1) +
        fderiv ℝ f x (Pi.single i 1) * F x i := fun i ↦ by
    rw [fderiv_fun_mul hf (hF i)]; simp [mul_comm]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl

theorem coordDiv_periodic {d : ℕ} {F : (Fin d → ℝ) → (Fin d → ℝ)} {p : Fin d → ℝ}
    (hF : Function.Periodic F p) : Function.Periodic (coordDiv F) p := fun x ↦ by
  rw [coordDiv_def, coordDiv_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : Function.Periodic (fun y ↦ F y i) p := fun y ↦ congrFun (hF y) i; rw [hi.fderiv x]

/-- The coordinate Laplacian `Δu(x) = div (∇u)(x)` of a scalar function `u : (Fin d → ℝ) → ℝ`. -/
def coordLaplacian {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ := coordDiv (coordGrad u) x

theorem coordLaplacian_def {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordLaplacian u x = coordDiv (coordGrad u) x := by rfl

@[simp] theorem coordLaplacian_const {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    coordLaplacian (fun _ ↦ c) x = 0 := by
  have hg : coordGrad (fun _ : Fin d → ℝ ↦ c) = 0 := funext (coordGrad_const c)
  rw [coordLaplacian_def, hg, coordDiv_zero]

@[simp] theorem coordLaplacian_zero {d : ℕ} (x : Fin d → ℝ) :
    coordLaplacian (0 : (Fin d → ℝ) → ℝ) x = 0 := coordLaplacian_const 0 x

theorem coordLaplacian_periodic {d : ℕ} {u : (Fin d → ℝ) → ℝ} {p : Fin d → ℝ}
    (hu : Function.Periodic u p) : Function.Periodic (coordLaplacian u) p :=
  coordDiv_periodic (coordGrad_periodic hu)

private theorem contDiff_coord {d : ℕ} (i : Fin d) : ContDiff ℝ ⊤ (fun x : Fin d → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff

/-! ### Quadratic Hamiltonian and time-dependent MFG system -/

/-- The quadratic Hamiltonian `H(x, p) = (∑ i, p i ^ 2) / 2 + V x`. -/
def quadHam {d : ℕ} (V : (Fin d → ℝ) → ℝ) (x p : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, (p i) ^ 2) / 2 + V x

theorem quadHam_def {d : ℕ} (V : (Fin d → ℝ) → ℝ) (x p : Fin d → ℝ) :
    quadHam V x p = (∑ i : Fin d, (p i) ^ 2) / 2 + V x := by rfl

@[simp] theorem quadHam_apply {d : ℕ} (V : (Fin d → ℝ) → ℝ) (x p : Fin d → ℝ) :
    quadHam V x p = (∑ i : Fin d, (p i) ^ 2) / 2 + V x := by rfl

/-- The Fréchet derivative of `p ↦ quadHam V x p` is `h ↦ ∑ i, p i * h i`. -/
theorem hasFDerivAt_quadHam {d : ℕ} (V : (Fin d → ℝ) → ℝ) (x p : Fin d → ℝ) :
    HasFDerivAt (quadHam V x)
      (∑ i : Fin d, p i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) p := by
  have hsum : HasFDerivAt (fun q : Fin d → ℝ ↦ ∑ i : Fin d, (q i) ^ 2)
      (∑ i : Fin d, (2 * p i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)
      p := HasFDerivAt.fun_sum fun i _ ↦ by
    simpa [mul_comm] using (hasFDerivAt_apply (𝕜 := ℝ) i p).pow 2
  have hdiv : HasFDerivAt (fun q : Fin d → ℝ ↦ (∑ i : Fin d, (q i) ^ 2) / 2 + V x)
      ((2 : ℝ)⁻¹ • ∑ i : Fin d,
        (2 * p i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i) p := by
    simpa only [div_eq_inv_mul] using (hsum.const_mul (2 : ℝ)⁻¹).add_const (V x)
  rw [show quadHam V x = fun q ↦ (∑ i : Fin d, (q i) ^ 2) / 2 + V x from rfl]
  convert hdiv using 1; rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; ring

theorem coordGrad_quadHam {d : ℕ} (V : (Fin d → ℝ) → ℝ) (x p : Fin d → ℝ) :
    coordGrad (quadHam V x) p = p := by
  ext j; rw [coordGrad_apply, (hasFDerivAt_quadHam V x p).fderiv]; simp [Pi.single_apply]

/-- Pointwise time-dependent Fokker–Planck equation at `(t, x)`. -/
def SolvesIntroFokkerPlanck {d : ℕ} (ν : ℝ) (D_pH : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (u m : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : Prop :=
  deriv (fun s ↦ m s x) t - ν * coordLaplacian (m t) x -
    coordDiv (fun y ↦ m t y • D_pH y (coordGrad (u t) y)) x = 0

theorem SolvesIntroFokkerPlanck_def {d : ℕ} (ν : ℝ)
    (D_pH : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (u m : ℝ → (Fin d → ℝ) → ℝ)
    (t : ℝ) (x : Fin d → ℝ) : SolvesIntroFokkerPlanck ν D_pH u m t x =
    (deriv (fun s ↦ m s x) t - ν * coordLaplacian (m t) x -
      coordDiv (fun y ↦ m t y • D_pH y (coordGrad (u t) y)) x = 0) := by rfl

@[simp] theorem SolvesIntroFokkerPlanck_iff {d : ℕ} (ν : ℝ)
    (D_pH : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (u m : ℝ → (Fin d → ℝ) → ℝ)
    (t : ℝ) (x : Fin d → ℝ) : SolvesIntroFokkerPlanck ν D_pH u m t x ↔
    deriv (fun s ↦ m s x) t - ν * coordLaplacian (m t) x -
      coordDiv (fun y ↦ m t y • D_pH y (coordGrad (u t) y)) x = 0 := Iff.rfl

/-- Time-dependent MFG system on `(0, T) × ℝ^d` with initial density `μ` and terminal cost `g`. -/
def SolvesIntroMFG {d : ℕ} (T ν : ℝ) (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (D_pH : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (F : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ)
    (μ g : (Fin d → ℝ) → ℝ) (u m : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 T, ∀ x : Fin d → ℝ, -deriv (fun s ↦ u s x) t - ν * coordLaplacian (u t) x +
    H x (coordGrad (u t) x) = F (m t) x) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ x : Fin d → ℝ, deriv (fun s ↦ m s x) t - ν * coordLaplacian (m t) x -
    coordDiv (fun y ↦ m t y • D_pH y (coordGrad (u t) y)) x = 0) ∧
  (∀ x : Fin d → ℝ, m 0 x = μ x ∧ u T x = g x) ∧
  (∀ t ∈ Set.Icc 0 T, (∀ x : Fin d → ℝ, 0 ≤ m t x) ∧ (∫ x : Fin d → ℝ, m t x) = 1)

theorem SolvesIntroMFG_def {d : ℕ} (T ν : ℝ) (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (D_pH : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (F : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ)
    (μ g : (Fin d → ℝ) → ℝ) (u m : ℝ → (Fin d → ℝ) → ℝ) : SolvesIntroMFG T ν H D_pH F μ g u m =
    ((∀ t ∈ Set.Ioo 0 T, ∀ x : Fin d → ℝ, -deriv (fun s ↦ u s x) t - ν * coordLaplacian (u t) x +
      H x (coordGrad (u t) x) = F (m t) x) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x : Fin d → ℝ, deriv (fun s ↦ m s x) t - ν * coordLaplacian (m t) x -
      coordDiv (fun y ↦ m t y • D_pH y (coordGrad (u t) y)) x = 0) ∧
    (∀ x : Fin d → ℝ, m 0 x = μ x ∧ u T x = g x) ∧
    (∀ t ∈ Set.Icc 0 T, (∀ x : Fin d → ℝ, 0 ≤ m t x) ∧ (∫ x : Fin d → ℝ, m t x) = 1)) := by rfl

@[simp] theorem SolvesIntroMFG_iff {d : ℕ} (T ν : ℝ) (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (D_pH : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)) (F : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ)
    (μ g : (Fin d → ℝ) → ℝ) (u m : ℝ → (Fin d → ℝ) → ℝ) : SolvesIntroMFG T ν H D_pH F μ g u m ↔
    (∀ t ∈ Set.Ioo 0 T, ∀ x : Fin d → ℝ, -deriv (fun s ↦ u s x) t - ν * coordLaplacian (u t) x +
      H x (coordGrad (u t) x) = F (m t) x) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x : Fin d → ℝ, deriv (fun s ↦ m s x) t - ν * coordLaplacian (m t) x -
      coordDiv (fun y ↦ m t y • D_pH y (coordGrad (u t) y)) x = 0) ∧
    (∀ x : Fin d → ℝ, m 0 x = μ x ∧ u T x = g x) ∧
    (∀ t ∈ Set.Icc 0 T, (∀ x : Fin d → ℝ, 0 ≤ m t x) ∧ (∫ x : Fin d → ℝ, m t x) = 1) := Iff.rfl

theorem SolvesIntroMFG.fokkerPlanck {d : ℕ} {T ν : ℝ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {D_pH : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ)} {F : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ}
    {μ g : (Fin d → ℝ) → ℝ} {u m : ℝ → (Fin d → ℝ) → ℝ} (h : SolvesIntroMFG T ν H D_pH F μ g u m)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (x : Fin d → ℝ) : SolvesIntroFokkerPlanck ν D_pH u m t x :=
  h.2.1 t ht x

/-! ### Known-viscosity strategy identifiability on `ℝ^d` -/

/-- On `Fin (n + 1) → ℝ` with known viscosity `ν = 1`, two value functions `u₁, u₂` solving the
Fokker–Planck equation with the same density `m` have identical spatial gradients wherever `m > 0`
(and almost everywhere with respect to `m dx`), provided the flux
`(u₁ - u₂) • (m • (∇u₁ - ∇u₂))` is compactly supported in space. -/
theorem identifiability_euclidean_flux {n : ℕ} {u₁ u₂ m : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {t : ℝ} (hm_nonneg : ∀ x, 0 ≤ m t x) (hm : ContDiff ℝ 1 (m t))
    (hu₁ : ContDiff ℝ 2 (u₁ t)) (hu₂ : ContDiff ℝ 2 (u₂ t))
    (hfp₁ : ∀ x, SolvesIntroFokkerPlanck 1 (fun _ p ↦ p) u₁ m t x)
    (hfp₂ : ∀ x, SolvesIntroFokkerPlanck 1 (fun _ p ↦ p) u₂ m t x)
    (hc : HasCompactSupport
      (fun x ↦ (u₁ t x - u₂ t x) • (m t x • (coordGrad (u₁ t) x - coordGrad (u₂ t) x)))) :
    (∫ x, m t x * ∑ i : Fin (n + 1), (coordGrad (u₁ t) x i - coordGrad (u₂ t) x i) ^ 2) = 0 ∧
    (∀ x, 0 < m t x → coordGrad (u₁ t) x = coordGrad (u₂ t) x) ∧
    (∀ᵐ x ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (m t y))),
      coordGrad (u₁ t) x = coordGrad (u₂ t) x) := by
  let w : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ u₁ t x - u₂ t x
  let G₁ := coordGrad (u₁ t); let G₂ := coordGrad (u₂ t)
  let X : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x ↦ m t x • (G₁ x - G₂ x)
  let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x ↦ w x • X x
  have hG₁_c1 : ContDiff ℝ 1 G₁ := contDiff_coordGrad hu₁
  have hG₂_c1 : ContDiff ℝ 1 G₂ := contDiff_coordGrad hu₂
  have hw_c1 : ContDiff ℝ 1 w := (hu₁.of_le (by norm_num)).sub (hu₂.of_le (by norm_num))
  have hX_c1 : ContDiff ℝ 1 X := hm.smul (hG₁_c1.sub hG₂_c1)
  have hf_c1 : ContDiff ℝ 1 f := hw_c1.smul hX_c1
  have hdiv_X : ∀ x, coordDiv X x = 0 := fun x ↦ by
    have h₁ : ∀ i, DifferentiableAt ℝ (fun y ↦ (m t y • G₁ y) i) x := fun i ↦ differentiableAt_pi.1
      ((hm.differentiable one_ne_zero x).smul (hG₁_c1.differentiable one_ne_zero x)) i
    have h₂ : ∀ i, DifferentiableAt ℝ (fun y ↦ (m t y • G₂ y) i) x := fun i ↦ differentiableAt_pi.1
      ((hm.differentiable one_ne_zero x).smul (hG₂_c1.differentiable one_ne_zero x)) i
    rw [show X = fun y ↦ m t y • G₁ y - m t y • G₂ y from funext fun y ↦ smul_sub _ _ _,
      coordDiv_sub h₁ h₂]
    have h1 := hfp₁ x; have h2 := hfp₂ x; simp only [SolvesIntroFokkerPlanck_iff] at h1 h2
    change coordDiv (fun y ↦ m t y • G₁ y) x - coordDiv (fun y ↦ m t y • G₂ y) x = 0; linarith
  have hdiv_f : ∀ x, (∑ i : Fin (n + 1), fderiv ℝ f x (Pi.single i 1) i) =
      m t x * ∑ i : Fin (n + 1), (G₁ x i - G₂ x i) ^ 2 := fun x ↦ by
    rw [← coordDiv_eq_sum_fderiv_apply (hf_c1.differentiable one_ne_zero x)]
    have hdX : ∀ i, DifferentiableAt ℝ (fun y ↦ X y i) x := fun i ↦
      differentiableAt_pi.1 (hX_c1.differentiable one_ne_zero x) i
    rw [coordDiv_smul (hw_c1.differentiable one_ne_zero x) hdX, hdiv_X x, mul_zero, zero_add]
    have hgw : ∀ i, coordGrad w x i = G₁ x i - G₂ x i := fun i ↦ by
      have hu₁d := (hu₁.of_le (by norm_num)).differentiable one_ne_zero x
      have hu₂d := (hu₂.of_le (by norm_num)).differentiable one_ne_zero x
      simpa [w, G₁, G₂] using congrFun (coordGrad_sub hu₁d hu₂d) i
    simp_rw [hgw, X, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨hint, hint0⟩ := MeasureTheory.integral_divergence_eq_zero hf_c1 hc
  have hint_sq : Integrable (fun x ↦ m t x * ∑ i : Fin (n + 1), (G₁ x i - G₂ x i) ^ 2) :=
    hint.congr (Filter.Eventually.of_forall hdiv_f)
  have hint0_sq : (∫ x, m t x * ∑ i : Fin (n + 1), (G₁ x i - G₂ x i) ^ 2) = 0 := by
    rw [← integral_congr_ae (Filter.Eventually.of_forall hdiv_f)]; exact hint0
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (hm_nonneg x)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hint_sq).1 hint0_sq
  have hcont : Continuous (fun x ↦ m t x * ∑ i : Fin (n + 1), (G₁ x i - G₂ x i) ^ 2) :=
    hm.continuous.mul (continuous_finsetSum _ fun i _ ↦ (((continuous_apply i).comp
      hG₁_c1.continuous).sub ((continuous_apply i).comp hG₂_c1.continuous)).pow 2)
  have hpt : ∀ x, m t x * ∑ i : Fin (n + 1), (G₁ x i - G₂ x i) ^ 2 = 0 := fun x ↦ by
    by_contra hne
    have hUpos : 0 < volume {y | m t y * ∑ i : Fin (n + 1), (G₁ y i - G₂ y i) ^ 2 ≠ 0} :=
      (isOpen_ne.preimage hcont).measure_pos volume ⟨x, hne⟩
    exact hUpos.ne' (ae_iff.1 hae)
  have hpos_eq : ∀ x, 0 < m t x → G₁ x = G₂ x := fun x hx ↦ by
    have hsum0 := (mul_eq_zero.1 (hpt x)).resolve_left hx.ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum0
    ext i; exact sub_eq_zero.1 (sq_eq_zero_iff.1 (hsum0 i (Finset.mem_univ i)))
  have hmeas : Measurable (fun y ↦ ENNReal.ofReal (m t y)) :=
    ENNReal.measurable_ofReal.comp hm.continuous.measurable
  refine ⟨hint0_sq, hpos_eq, ?_⟩; rw [ae_withDensity_iff hmeas]
  exact Filter.Eventually.of_forall fun x hx ↦
    hpos_eq x (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hx))

/-- Corollary of `identifiability_euclidean_flux` when `m(t, ·)` has compact spatial support. -/
theorem identifiability_euclidean_of_hasCompactSupport {n : ℕ}
    {u₁ u₂ m : ℝ → (Fin (n + 1) → ℝ) → ℝ} {t : ℝ}
    (hm_nonneg : ∀ x, 0 ≤ m t x) (hm : ContDiff ℝ 1 (m t))
    (hu₁ : ContDiff ℝ 2 (u₁ t)) (hu₂ : ContDiff ℝ 2 (u₂ t))
    (hfp₁ : ∀ x, SolvesIntroFokkerPlanck 1 (fun _ p ↦ p) u₁ m t x)
    (hfp₂ : ∀ x, SolvesIntroFokkerPlanck 1 (fun _ p ↦ p) u₂ m t x)
    (hmc : HasCompactSupport (m t)) :
    (∀ x, 0 < m t x → coordGrad (u₁ t) x = coordGrad (u₂ t) x) ∧
    (∀ᵐ x ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (m t y))),
      coordGrad (u₁ t) x = coordGrad (u₂ t) x) :=
  (identifiability_euclidean_flux hm_nonneg hm hu₁ hu₂ hfp₁ hfp₂
    (hmc.mono' fun _ hx ↦ by by_contra h; simp [image_eq_zero_of_notMem_tsupport h] at hx)).2

/-- Known-viscosity (`ν = 1`) strategy identifiability for the quadratic time-dependent MFG
system. -/
theorem identifiability_introMFG_euclidean {n : ℕ} {T : ℝ}
    {V : (Fin (n + 1) → ℝ) → ℝ} {F : ((Fin (n + 1) → ℝ) → ℝ) → (Fin (n + 1) → ℝ) → ℝ}
    {μ g : (Fin (n + 1) → ℝ) → ℝ} {u₁ u₂ m : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    (hmfg : SolvesIntroMFG T 1 (quadHam V) (fun _ p ↦ p) F μ g u₁ m)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (hm : ContDiff ℝ 1 (m t))
    (hu₁ : ContDiff ℝ 2 (u₁ t)) (hu₂ : ContDiff ℝ 2 (u₂ t))
    (hfp₂ : ∀ x, SolvesIntroFokkerPlanck 1 (fun _ p ↦ p) u₂ m t x)
    (hc : HasCompactSupport
      (fun x ↦ (u₁ t x - u₂ t x) • (m t x • (coordGrad (u₁ t) x - coordGrad (u₂ t) x)))) :
    (∀ x, 0 < m t x → coordGrad (u₁ t) x = coordGrad (u₂ t) x) ∧
    (∀ᵐ x ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (m t y))),
      coordGrad (u₁ t) x = coordGrad (u₂ t) x) :=
  (identifiability_euclidean_flux (hmfg.2.2.2 t (Set.Ioo_subset_Icc_self ht)).1 hm hu₁ hu₂
    (fun x ↦ hmfg.fokkerPlanck ht x) hfp₂ hc).2

/-! ### Unknown-viscosity gauge invariance -/

/-- Logarithmic flux cancellation on `Fin d → ℝ`. -/
theorem coordDiv_smul_grad_sub_const_mul_log {d : ℕ} {m u : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (C : ℝ) (hm_pos : 0 < m x) (hm : ContDiffAt ℝ 2 m x) (hu : ContDiffAt ℝ 2 u x) :
    coordDiv (fun y ↦ m y • coordGrad (fun z ↦ u z - C * Real.log (m z)) y) x =
      coordDiv (fun y ↦ m y • coordGrad u y) x - C * coordLaplacian m x := by
  have hm_nhds_pos : ∀ᶠ y in 𝓝 x, 0 < m y := hm.continuousAt.eventually (lt_mem_nhds hm_pos)
  have hm_nhds_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ m y :=
    (hm.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hu_nhds_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hflux_eq : (fun y ↦ m y • coordGrad (fun z ↦ u z - C * Real.log (m z)) y) =ᶠ[𝓝 x]
      (fun y ↦ m y • coordGrad u y - C • coordGrad m y) := by
    filter_upwards [hm_nhds_pos, hm_nhds_diff, hu_nhds_diff] with y hypos hym hyu
    rw [coordGrad_sub hyu ((hym.log hypos.ne').const_mul C),
      coordGrad_smul C (fun z ↦ Real.log (m z)) y,
      coordGrad_log hym hypos.ne', smul_sub, smul_smul, smul_smul]; congr 2; field_simp [hypos.ne']
  have hd_mu : ∀ i, DifferentiableAt ℝ (fun y ↦ (m y • coordGrad u y) i) x := fun i ↦
    differentiableAt_pi.1 ((hm.differentiableAt (by norm_num)).smul
      ((contDiffAt_coordGrad (n := 1) hu).differentiableAt one_ne_zero)) i
  have hd_cm : ∀ i, DifferentiableAt ℝ (fun y ↦ (C • coordGrad m y) i) x := fun i ↦
    differentiableAt_pi.1
      (((contDiffAt_coordGrad (n := 1) hm).differentiableAt one_ne_zero).const_smul C) i
  rw [coordDiv_congr_nhds hflux_eq, coordDiv_sub hd_mu hd_cm, coordDiv_const_smul,
    coordLaplacian_def]

/-- Unknown-viscosity gauge invariance for the time-dependent Fokker–Planck equation at `(t, x)`.
-/
theorem fokkerPlanck_viscosity_gauge {d : ℕ} {ν : ℝ} {u m : ℝ → (Fin d → ℝ) → ℝ}
    {t : ℝ} {x : Fin d → ℝ} (C : ℝ) (hm_pos : 0 < m t x)
    (hm : ContDiffAt ℝ 2 (m t) x) (hu : ContDiffAt ℝ 2 (u t) x)
    (hfp : SolvesIntroFokkerPlanck ν (fun _ p ↦ p) u m t x) :
    SolvesIntroFokkerPlanck (ν + C) (fun _ p ↦ p)
      (fun s y ↦ u s y - C * Real.log (m s y)) m t x := by
  rw [SolvesIntroFokkerPlanck_iff] at hfp ⊢
  rw [coordDiv_smul_grad_sub_const_mul_log C hm_pos hm hu]; linarith

/-- Global `(0, T) × ℝ^d` version of `fokkerPlanck_viscosity_gauge`. -/
theorem fokkerPlanck_viscosity_gauge_on_Ioo {d : ℕ} {T ν : ℝ} {u m : ℝ → (Fin d → ℝ) → ℝ}
    (C : ℝ) (hm_pos : ∀ t ∈ Set.Ioo 0 T, ∀ x, 0 < m t x)
    (hm : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (m t)) (hu : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (u t))
    (hfp : ∀ t ∈ Set.Ioo 0 T, ∀ x, SolvesIntroFokkerPlanck ν (fun _ p ↦ p) u m t x) :
    ∀ t ∈ Set.Ioo 0 T, ∀ x, SolvesIntroFokkerPlanck (ν + C) (fun _ p ↦ p)
      (fun s y ↦ u s y - C * Real.log (m s y)) m t x :=
  fun t ht x ↦ fokkerPlanck_viscosity_gauge C (hm_pos t ht x) (hm t ht).contDiffAt
    (hu t ht).contDiffAt (hfp t ht x)

/-- Pointwise stationary Fokker–Planck equation on `Fin d → ℝ`. -/
def SolvesStationaryFokkerPlanck {d : ℕ} (ν : ℝ) (u m : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : Prop := -ν * coordLaplacian m x - coordDiv (fun y ↦ m y • coordGrad u y) x = 0

theorem SolvesStationaryFokkerPlanck_def {d : ℕ} (ν : ℝ) (u m : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    SolvesStationaryFokkerPlanck ν u m x =
      (-ν * coordLaplacian m x - coordDiv (fun y ↦ m y • coordGrad u y) x = 0) := by rfl

@[simp] theorem SolvesStationaryFokkerPlanck_iff {d : ℕ} (ν : ℝ) (u m : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : SolvesStationaryFokkerPlanck ν u m x ↔
      -ν * coordLaplacian m x - coordDiv (fun y ↦ m y • coordGrad u y) x = 0 := Iff.rfl

/-- Stationary Fokker–Planck viscosity gauge invariance `(ν, u) ↦ (ν + C, u - C log m + c₀)`. -/
theorem stationary_fokkerPlanck_viscosity_gauge {d : ℕ} {ν : ℝ} {u m : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (C c₀ : ℝ) (hm_pos : 0 < m x) (hm : ContDiffAt ℝ 2 m x)
    (hu : ContDiffAt ℝ 2 u x) (hfp : SolvesStationaryFokkerPlanck ν u m x) :
    SolvesStationaryFokkerPlanck (ν + C) (fun y ↦ u y - C * Real.log (m y) + c₀) m x := by
  have hgrad_c0 : coordGrad (fun y ↦ u y - C * Real.log (m y) + c₀) =
      coordGrad (fun y ↦ u y - C * Real.log (m y)) := funext fun y ↦ by
    ext i; simp [coordGrad_apply, fderiv_add_const]
  rw [SolvesStationaryFokkerPlanck_iff] at hfp ⊢
  rw [hgrad_c0, coordDiv_smul_grad_sub_const_mul_log C hm_pos hm hu]; linarith

/-! ### Concrete 1D Gaussian heat-kernel witness -/

/-- Concrete 1D Gaussian heat-kernel density on `Fin 1 → ℝ`. -/
def gaussHeat (t : ℝ) (x : Fin 1 → ℝ) : ℝ :=
  (Real.sqrt (4 * π * (t + 1)))⁻¹ * Real.exp (-(x 0) ^ 2 / (4 * (t + 1)))

theorem gaussHeat_def (t : ℝ) (x : Fin 1 → ℝ) :
    gaussHeat t x =
      (Real.sqrt (4 * π * (t + 1)))⁻¹ * Real.exp (-(x 0) ^ 2 / (4 * (t + 1))) := by rfl

@[simp] theorem gaussHeat_apply (t : ℝ) (x : Fin 1 → ℝ) :
    gaussHeat t x =
      (Real.sqrt (4 * π * (t + 1)))⁻¹ * Real.exp (-(x 0) ^ 2 / (4 * (t + 1))) := by rfl

theorem gaussHeat_pos {t : ℝ} (ht : -1 < t) (x : Fin 1 → ℝ) : 0 < gaussHeat t x := by
  have hs : 0 < t + 1 := by linarith
  exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity [Real.pi_pos]))) (Real.exp_pos _)

theorem integral_gaussHeat {t : ℝ} (ht : -1 < t) : (∫ x : Fin 1 → ℝ, gaussHeat t x) = 1 := by
  have hs : 0 < t + 1 := by linarith
  have h1 : (∫ x : Fin 1 → ℝ, gaussHeat t x) =
      ∫ r : ℝ, (Real.sqrt (4 * π * (t + 1)))⁻¹ * Real.exp (-((4 * (t + 1))⁻¹) * r ^ 2) := by
    calc (∫ x : Fin 1 → ℝ, gaussHeat t x) =
          ∫ r : ℝ, gaussHeat t ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm r) :=
          ((volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp' (gaussHeat t)).symm
      _ = ∫ r : ℝ, (Real.sqrt (4 * π * (t + 1)))⁻¹ * Real.exp (-((4 * (t + 1))⁻¹) * r ^ 2) :=
        integral_congr_ae (Filter.Eventually.of_forall fun r ↦ by
          simp only [gaussHeat_apply]
          rw [show ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm r) 0 = r from rfl]; ring_nf)
  rw [h1, integral_const_mul, integral_gaussian ((4 * (t + 1))⁻¹),
    show π / (4 * (t + 1))⁻¹ = 4 * π * (t + 1) by field_simp]
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 (by positivity [Real.pi_pos])).ne'

private theorem fderiv_finOne_comp {g : ℝ → ℝ} {g' : ℝ} {x : Fin 1 → ℝ}
    (hg : HasDerivAt g g' (x 0)) :
    fderiv ℝ (fun y : Fin 1 → ℝ ↦ g (y 0)) x (Pi.single 0 1) = g' := by
  have h : HasFDerivAt (fun y : Fin 1 → ℝ ↦ g (y 0))
      (g' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x :=
    hg.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x)
  rw [h.fderiv]; simp

private theorem hasDerivAt_neg_sq_div (c r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -s ^ 2 / c) (-r / (c / 2)) r := by
  have h0 := ((hasDerivAt_pow 2 r).neg).div_const c
  have hfn : (fun x : ℝ ↦ (-fun x : ℝ ↦ x ^ 2) x / c) = fun s ↦ -s ^ 2 / c := rfl
  rw [hfn] at h0; convert h0 using 1; simp only [Nat.cast_ofNat]; field_simp; ring

/-- Non-constant time-dependent witness for `SolvesIntroMFG` via `gaussHeat`, together with its
non-constant `(1 + C, -C log m)` Fokker–Planck gauge family. -/
theorem witness_gaussHeat_introMFG_and_gauge :
    SolvesIntroMFG 1 1 (quadHam 0) (fun _ p ↦ p) (fun _ _ ↦ 0) (gaussHeat 0) 0 0 gaussHeat ∧
    (∀ C : ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Fin 1 → ℝ,
      SolvesIntroFokkerPlanck (1 + C) (fun _ p ↦ p)
        (fun s y ↦ -C * Real.log (gaussHeat s y)) gaussHeat t x) ∧
    (∀ C₁ C₂ : ℝ, C₁ ≠ C₂ →
      coordGrad (fun y ↦ -C₁ * Real.log (gaussHeat (1 / 2) y)) ![1] ≠
        coordGrad (fun y ↦ -C₂ * Real.log (gaussHeat (1 / 2) y)) ![1]) := by
  have hcont_t : ∀ t : ℝ, -1 < t → ContDiff ℝ 2 (gaussHeat t) := fun t _ ↦
    (contDiff_const.mul
      ((((contDiff_coord (d := 1) 0).pow 2).neg.div_const (4 * (t + 1))).exp)).of_le le_top
  have hgrad_formula : ∀ t : ℝ, -1 < t → ∀ y : Fin 1 → ℝ, coordGrad (gaussHeat t) y 0 =
      (Real.sqrt (4 * π * (t + 1)))⁻¹ * Real.exp (-(y 0) ^ 2 / (4 * (t + 1))) *
        (-(y 0) / (2 * (t + 1))) := fun t _ y ↦ by
    let A := (Real.sqrt (4 * π * (t + 1)))⁻¹
    have hp : HasDerivAt (fun r ↦ -r ^ 2 / (4 * (t + 1))) (-(y 0) / (2 * (t + 1))) (y 0) := by
      convert hasDerivAt_neg_sq_div (4 * (t + 1)) (y 0) using 1; ring
    have hg : HasDerivAt (fun r ↦ A * Real.exp (-r ^ 2 / (4 * (t + 1))))
        (A * Real.exp (-(y 0) ^ 2 / (4 * (t + 1))) * (-(y 0) / (2 * (t + 1)))) (y 0) := by
      convert (hp.exp).const_mul A using 1; ring
    exact fderiv_finOne_comp hg
  have hfp0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Fin 1 → ℝ,
      SolvesIntroFokkerPlanck 1 (fun _ p ↦ p) 0 gaussHeat t x := fun t ht x ↦ by
    have hs : 0 < t + 1 := by linarith [ht.1]
    have h4pi : 0 < 4 * π * (t + 1) := by positivity [Real.pi_pos]
    let A : ℝ → ℝ := fun τ ↦ (Real.sqrt (4 * π * (τ + 1)))⁻¹
    let E : ℝ → ℝ := fun τ ↦ Real.exp (-(x 0) ^ 2 / (4 * (τ + 1)))
    have hA_deriv : HasDerivAt A (-(1 / (2 * (t + 1))) * A t) t := by
      have h1 : HasDerivAt (fun τ ↦ 4 * π * (τ + 1)) (4 * π) t := by
        simpa using ((hasDerivAt_id' t).add_const 1).const_mul (4 * π)
      have h2 := (h1.sqrt h4pi.ne').inv (Real.sqrt_pos.2 h4pi).ne'
      have hval : -(4 * π / (2 * Real.sqrt (4 * π * (t + 1)))) /
          Real.sqrt (4 * π * (t + 1)) ^ 2 = -(1 / (2 * (t + 1))) * A t := by
        dsimp [A]; rw [Real.sq_sqrt h4pi.le]
        field_simp [(Real.sqrt_pos.2 h4pi).ne', hs.ne', Real.pi_ne_zero]
      rwa [hval] at h2
    have hE_deriv : HasDerivAt E (E t * ((x 0) ^ 2 / (4 * (t + 1) ^ 2))) t := by
      have h2' := (((hasDerivAt_id' t).add_const 1).inv hs.ne').const_mul (-(x 0) ^ 2 / 4)
      have hfn : (fun τ ↦ -(x 0) ^ 2 / 4 * (fun s ↦ s + 1)⁻¹ τ) =
          fun τ ↦ -(x 0) ^ 2 / (4 * (τ + 1)) := funext fun τ ↦ by dsimp; field_simp
      have hval : -(x 0) ^ 2 / 4 * (-1 / (t + 1) ^ 2) = (x 0) ^ 2 / (4 * (t + 1) ^ 2) := by
        field_simp
      rw [hfn, hval] at h2'; exact h2'.exp
    have hm_t : deriv (fun τ ↦ gaussHeat τ x) t =
        A t * E t * ((x 0) ^ 2 / (4 * (t + 1) ^ 2) - 1 / (2 * (t + 1))) := by
      have hm_d : deriv (fun τ ↦ A τ * E τ) t =
          (-(1 / (2 * (t + 1))) * A t) * E t + A t * (E t * ((x 0) ^ 2 / (4 * (t + 1) ^ 2))) :=
        (hA_deriv.mul hE_deriv).deriv
      change deriv (fun τ ↦ A τ * E τ) t = _; rw [hm_d]; ring
    have hlap_m : coordLaplacian (gaussHeat t) x =
        A t * E t * ((x 0) ^ 2 / (4 * (t + 1) ^ 2) - 1 / (2 * (t + 1))) := by
      rw [coordLaplacian_def, coordDiv_def, Fin.sum_univ_one,
        show (fun y ↦ coordGrad (gaussHeat t) y 0) =
          fun y ↦ A t * Real.exp (-(y 0) ^ 2 / (4 * (t + 1))) * (-(y 0) / (2 * (t + 1))) from
          funext (hgrad_formula t (by linarith [ht.1]))]
      have h_exp : HasDerivAt (fun r ↦ A t * Real.exp (-r ^ 2 / (4 * (t + 1))))
          (A t * E t * (-(x 0) / (2 * (t + 1)))) (x 0) := by
        have hp : HasDerivAt (fun r ↦ -r ^ 2 / (4 * (t + 1))) (-(x 0) / (2 * (t + 1))) (x 0) := by
          convert hasDerivAt_neg_sq_div (4 * (t + 1)) (x 0) using 1; ring
        convert (hp.exp).const_mul (A t) using 1; dsimp [E]; ring
      have h_lin : HasDerivAt (fun r ↦ -r / (2 * (t + 1))) (-(1 / (2 * (t + 1)))) (x 0) := by
        convert (hasDerivAt_id' (x 0)).neg.div_const (2 * (t + 1)) using 1; ring
      have hprod := fderiv_finOne_comp (h_exp.mul h_lin)
      change fderiv ℝ (fun y : Fin 1 → ℝ ↦ A t * Real.exp (-(y 0) ^ 2 / (4 * (t + 1))) *
        (-(y 0) / (2 * (t + 1)))) x (Pi.single 0 1) = _ at hprod
      rw [hprod]; dsimp [A, E]; field_simp [hs.ne']; ring
    rw [SolvesIntroFokkerPlanck_iff, hm_t, hlap_m, show (fun y ↦ gaussHeat t y • coordGrad
      ((0 : ℝ → (Fin 1 → ℝ) → ℝ) t) y) = 0 from funext fun y ↦ by simp [coordGrad_zero y],
      coordDiv_zero]; ring
  refine ⟨by rw [SolvesIntroMFG_iff]; exact ⟨fun t _ x ↦ by
      simp [coordLaplacian_zero, coordGrad_zero, quadHam_apply], hfp0, fun _ ↦ ⟨rfl, rfl⟩,
      fun t ht ↦ ⟨fun x ↦ (gaussHeat_pos (by linarith [ht.1]) x).le,
        integral_gaussHeat (by linarith [ht.1])⟩⟩, fun C t ht x ↦ by
    have ht1 : -1 < t := by linarith [ht.1]
    simpa [show (fun s y ↦ (0 : ℝ → (Fin 1 → ℝ) → ℝ) s y - C * Real.log (gaussHeat s y)) =
        fun s y ↦ -C * Real.log (gaussHeat s y) from funext fun s ↦ funext fun y ↦ by simp] using
      fokkerPlanck_viscosity_gauge C (gaussHeat_pos ht1 x)
        (hcont_t t ht1).contDiffAt contDiffAt_const (hfp0 t ht x), ?_⟩
  have hgrad_pt : ∀ C : ℝ, coordGrad (fun y ↦ -C * Real.log (gaussHeat (1 / 2) y)) ![1] 0 =
      C / 3 := fun C ↦ by
    let p₀ : Fin 1 → ℝ := ![1]
    have hm_diff := (hcont_t (1 / 2) (by norm_num)).differentiable (by norm_num) p₀
    have hm_p := gaussHeat_pos (t := 1 / 2) (by norm_num) p₀
    have hg_pt := hgrad_formula (1 / 2) (by norm_num) p₀
    rw [show (Real.sqrt (4 * π * ((1 / 2 : ℝ) + 1)))⁻¹ * Real.exp (-(p₀ 0) ^ 2 /
      (4 * ((1 / 2 : ℝ) + 1))) = gaussHeat (1 / 2) p₀ from rfl] at hg_pt
    rw [coordGrad_smul (-C) (fun y ↦ Real.log (gaussHeat (1 / 2) y)) p₀, Pi.smul_apply,
      coordGrad_log hm_diff hm_p.ne', Pi.smul_apply, smul_eq_mul, smul_eq_mul, hg_pt]
    have hp0 : p₀ 0 = 1 := rfl
    rw [hp0]; field_simp [hm_p.ne']; norm_num
  intro C₁ C₂ hne heq
  have h0 := congrFun heq 0; rw [hgrad_pt C₁, hgrad_pt C₂] at h0; exact hne (by linarith)

end Papers.arxiv_2312_06625

end
