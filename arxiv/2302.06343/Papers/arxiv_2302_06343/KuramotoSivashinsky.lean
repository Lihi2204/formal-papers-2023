module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Jelbart, Christian Kuehn, "A Formal
   Geometric Blow-up Method for Pattern Forming Systems", arXiv:2302.06343 (v1),
   https://arxiv.org/abs/2302.06343. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2302_06343.MultipleScales

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coupled Kuramoto--Sivashinsky Equations, Turing--Hopf Bifurcation, and Order-1 Obstruction

Formalization of Section 3.3 (`\label{sub:case_ii_dynamic_Turing-Hopf_bifurcation}`, model `(M3)`)
and the multi-scale operators, neutral mode ansatz, Fredholm orthogonality, order-`1` transport
obstruction, and dispersion group velocity of Section 5.3 of Samuel Jelbart and Christian Kuehn,
*A Formal Geometric Blow-up Method for Pattern Forming Systems* (`arXiv:2302.06343v1`), under
standard Lean axioms. The order-`1` quadratic correction, exact cubic coefficients `γ₁, γ₂`,
Theorem 5.8 modulation equations, co-moving coordinates, chart specializations, and Remark 5.10
spectral gap are formalized in `Papers.arxiv_2302_06343.KuramotoSivashinskyModulation`.

## Main declarations

- `Papers.arxiv_2302_06343.ksDiffOp`, `kuramotoSivashinskyPDE`, `ksEig1`, `ksEig2`,
  `hasLinearizedEigenvalueProblem_ks`, `isIsotropicOrderedSpectrum_ks`,
  `hasSpectralBifurcationAtZero_ks`, `isStaticBifurcationType_ks`, `isDynamicBifurcationType_ks`:
  coupled Kuramoto--Sivashinsky PDE, plane-wave spectrum, and dynamic Turing--Hopf classification.
- `Papers.arxiv_2302_06343.multiScaleDiffOp_ks_zero`, `multiScaleDiffOp_ks_one`,
  `multiScaleDiffOp_ks_two`, `ksPsi0`, `solvesMatchingEqn_ks_order0`, `ksNonlin1`, `ksNonlin2`,
  `ksFourierCoeff2D`, `ks_order0_adjoint_orthogonality`: multi-scale operators, neutral two-scale
  profile, nonlinear hierarchy terms, and 2D Fredholm orthogonality.
- `Papers.arxiv_2302_06343.not_exists_periodic_ks_order1_of_deriv_ne_zero`, `ksOmega`,
  `ks_dispersion_group_velocity`: order-`1` solvability obstruction and group velocity sign.

## Source correspondence

- `\eqref{eq:dynamic_ks}`--`\eqref{eq:static_ks}` (`arXiv_version.tex` L624--687):
  `ksDiffOp`, `kuramotoSivashinskyPDE`, `ksEig1`, `ksEig2`, `isDynamicBifurcationType_ks`.
- `\eqref{eq:nu1_ks}`, `\eqref{eq:solvability_ks}`, and L1937--1995: `ksPsi0`,
  `solvesMatchingEqn_ks_order0`, `ks_order0_adjoint_orthogonality`,
  `not_exists_periodic_ks_order1_of_deriv_ne_zero`, `ks_dispersion_group_velocity`.

## Formalization Notes

- In `arXiv:2302.06343v1` `\eqref{eq:nu1_ks}` (L1937, L1956), `(∂_t - L^(0)) ψ^(1) = L^(1) ψ^(0)
  + N^(1)` has no smooth doubly `2π`-periodic solution whenever `∂_{x̄} A₁ ≠ 0` because
  `L₁^(1) ψ₁^(0) = -∂_{x̄} A₁ e^{i(x-t)} + c.c.` lies in `ker(∂_t - L₁^(0))`
  (`not_exists_periodic_ks_order1_of_deriv_ne_zero`). Likewise L1993--1995 defines
  `ω(ξ) = i - ξ - 2i ξ^2 + i ξ^4` and prints `∂_ξ ω(1) = 1`, whereas `deriv ksOmega 1 = -1` and
  `deriv (fun ξ ↦ -(ksEig1 ξ 0).im) 1 = 1` (`ks_dispersion_group_velocity`).
-/

@[expose] public section

namespace Papers.arxiv_2302_06343

open Filter Finset Function MeasureTheory Metric Real Set Topology
open scoped ContDiff

/-! ### Coupled Kuramoto--Sivashinsky PDE and Dynamic Turing--Hopf Bifurcation -/

section KuramotoSivashinskyPDE

/-- Embeds a scalar coordinate `x : ℝ` into `TauCeti.CoordinateSpace 1`. -/
noncomputable def ksCoord1 (x : ℝ) : TauCeti.CoordinateSpace 1 :=
  EuclideanSpace.single 0 x

@[simp, grind =] theorem ksCoord1_apply (x : ℝ) : ksCoord1 x 0 = x := by
  simp [ksCoord1]

@[simp] theorem ksCoord1_eta (y : TauCeti.CoordinateSpace 1) : ksCoord1 (y 0) = y := by
  ext i; rw [Fin.eq_zero i]; simp

private lemma contDiff_iteratedDeriv_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d k : ℕ) {g : ℝ → E} (hg : ContDiff ℝ ((k + d : ℕ) : WithTop ℕ∞) g) :
    ContDiff ℝ (k : WithTop ℕ∞) (iteratedDeriv d g) := by
  induction d generalizing k with
  | zero => simpa using hg
  | succ d ih =>
    have hd1 : ContDiff ℝ (((k + 1 + d : ℕ) : WithTop ℕ∞)) g := by
      simpa [Nat.add_right_comm, Nat.add_assoc] using hg
    have ih' := ih (k + 1) hd1
    rw [show iteratedDeriv (d + 1) g = fun x ↦ fderiv ℝ (iteratedDeriv d g) x 1 from
      funext fun x ↦ by
        rw [iteratedDeriv_succ]
        exact ((ih'.differentiable (by simp) x).hasFDerivAt.hasDerivAt).deriv]
    exact (ih'.fderiv_right (m := (k : WithTop ℕ∞)) (by exact_mod_cast le_rfl)).clm_apply
      contDiff_const

private lemma multiIndexDeriv_dim_one_eq_iteratedDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : ℕ) {g : ℝ → E} (hg : ContDiff ℝ d g) (x : ℝ) :
    multiIndexDeriv (fun _ : Fin 1 ↦ d) (fun y : TauCeti.CoordinateSpace 1 ↦ g (y 0))
      (ksCoord1 x) = iteratedDeriv d g x := by
  induction d generalizing x with
  | zero =>
    change multiIndexDeriv (0 : MultiIndex 1) _ (ksCoord1 x) = _
    simp
  | succ d ih =>
    have hcomp : ContDiff ℝ (d + 1 : ℕ) (fun y : TauCeti.CoordinateSpace 1 ↦ g (y 0)) :=
      hg.comp (EuclideanSpace.proj (0 : Fin 1) : TauCeti.CoordinateSpace 1 →L[ℝ] ℝ).contDiff
    have hdeg : MultiIndex.degree (fun _ : Fin 1 ↦ d) = d := by
      rw [MultiIndex.degree_def, Fin.sum_univ_one]
    have hidx : (fun _ : Fin 1 ↦ d + 1) = (fun _ : Fin 1 ↦ d) + Pi.single 0 1 := by
      ext i; rw [Fin.eq_zero i]; simp
    have hd1 : ContDiff ℝ (1 : WithTop ℕ∞) (iteratedDeriv d g) :=
      contDiff_iteratedDeriv_of_le d 1 (by simpa [add_comm] using hg)
    have hfun : multiIndexDeriv (fun _ : Fin 1 ↦ d) (fun y : TauCeti.CoordinateSpace 1 ↦ g (y 0)) =
        fun y ↦ iteratedDeriv d g (y 0) := funext fun y ↦ by
      simpa using ih (hg.of_le (by norm_cast; omega)) (y 0)
    rw [hidx, multiIndexDeriv_add_single _ 0 (hdeg ▸ hcomp), hfun, multiIndexDeriv_single_apply]
    have hp : HasFDerivAt (fun y : TauCeti.CoordinateSpace 1 ↦ y 0)
        (EuclideanSpace.proj (0 : Fin 1) : TauCeti.CoordinateSpace 1 →L[ℝ] ℝ) (ksCoord1 x) :=
      (EuclideanSpace.proj (0 : Fin 1) : TauCeti.CoordinateSpace 1 →L[ℝ] ℝ).hasFDerivAt
    have hd_at : HasDerivAt (iteratedDeriv d g) (deriv (iteratedDeriv d g) x)
        ((fun y : TauCeti.CoordinateSpace 1 ↦ y 0) (ksCoord1 x)) := by
      simpa using (hd1.differentiable one_ne_zero x).hasDerivAt
    have hdf : HasFDerivAt (iteratedDeriv d g ∘ fun y : TauCeti.CoordinateSpace 1 ↦ y 0)
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (deriv (iteratedDeriv d g) x)).comp
          (EuclideanSpace.proj (0 : Fin 1) : TauCeti.CoordinateSpace 1 →L[ℝ] ℝ)) (ksCoord1 x) :=
      hd_at.hasFDerivAt.comp (ksCoord1 x) hp
    rw [show (fun y : TauCeti.CoordinateSpace 1 ↦ iteratedDeriv d g (y 0)) =
        iteratedDeriv d g ∘ fun y : TauCeti.CoordinateSpace 1 ↦ y 0 from rfl, hdf.fderiv]
    simp [iteratedDeriv_succ, EuclideanSpace.single]

/-- Diagonal fourth-order linear differential operator `L = -(1 + ∂_x^2)^2 I₂ + diag(-1, 1) ∂_x`
of the coupled Kuramoto--Sivashinsky system. -/
def ksDiffOp : LinearDiffOp 1 4 2 where
  coeffs j α _ :=
    if α 0 = 0 then -1
    else if α 0 = 1 then (if j = 0 then -1 else 1)
    else if α 0 = 2 then -2
    else if α 0 = 4 then -1
    else 0
  order_le j α hα := by
    have hdeg : α.degree = α 0 := by rw [MultiIndex.degree_def, Fin.sum_univ_one]
    rw [hdeg] at hα
    ext x; simp [show α 0 ≠ 0 by omega, show α 0 ≠ 1 by omega, show α 0 ≠ 2 by omega,
      show α 0 ≠ 4 by omega]
  coeffs_smooth _ _ := contDiff_const

/-- Evaluation of `ksDiffOp.apply` in terms of `deriv` and `iteratedDeriv` on `C^4` components. -/
theorem ksDiffOp_apply_eq {u v : ℝ → ℝ} (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) (x : ℝ) :
    ksDiffOp.apply (fun y ↦ ![u (y 0), v (y 0)]) (ksCoord1 x) =
      ![-u x - deriv u x - 2 * iteratedDeriv 2 u x - iteratedDeriv 4 u x,
        -v x + deriv v x - 2 * iteratedDeriv 2 v x - iteratedDeriv 4 v x] := by
  ext j; rw [apply_dim_one]
  fin_cases j
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, ksDiffOp, ↓reduceIte, Nat.reduceEqDiff, zero_add, zero_mul, add_zero]
    rw [multiIndexDeriv_dim_one_eq_iteratedDeriv 0 (hu.of_le (by norm_num)) x,
      multiIndexDeriv_dim_one_eq_iteratedDeriv 1 (hu.of_le (by norm_num)) x,
      multiIndexDeriv_dim_one_eq_iteratedDeriv 2 (hu.of_le (by norm_num)) x,
      multiIndexDeriv_dim_one_eq_iteratedDeriv 4 hu x, iteratedDeriv_zero, iteratedDeriv_one]
    ring
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, ksDiffOp, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_zero, Nat.reduceEqDiff, zero_add, zero_mul, add_zero]
    rw [multiIndexDeriv_dim_one_eq_iteratedDeriv 0 (hv.of_le (by norm_num)) x,
      multiIndexDeriv_dim_one_eq_iteratedDeriv 1 (hv.of_le (by norm_num)) x,
      multiIndexDeriv_dim_one_eq_iteratedDeriv 2 (hv.of_le (by norm_num)) x,
      multiIndexDeriv_dim_one_eq_iteratedDeriv 4 hv x, iteratedDeriv_zero, iteratedDeriv_one]
    ring

/-- Coupled Kuramoto--Sivashinsky fast-slow PDE on `ℝ`. -/
noncomputable def kuramotoSivashinskyPDE : PatternPDE 1 4 2 where
  unboundedDim := 1
  unboundedDim_pos := le_rfl
  unboundedDim_le := le_rfl
  constMat := 0
  diffOp := ksDiffOp
  nonlin u μ _ x :=
    let qx := deriv (fun y : ℝ ↦
      (u (ksCoord1 y) 0) ^ 2 + u (ksCoord1 y) 0 * u (ksCoord1 y) 1 + (u (ksCoord1 y) 1) ^ 2) (x 0)
    ![μ * u x 0 + qx, μ * u x 1 + qx]
  nonlin_zero μ := by
    ext x j; fin_cases j <;> simp

@[simp] theorem kuramotoSivashinskyPDE_unboundedDim :
    kuramotoSivashinskyPDE.unboundedDim = 1 := rfl
@[simp] theorem kuramotoSivashinskyPDE_constMat : kuramotoSivashinskyPDE.constMat = 0 := rfl
@[simp] theorem kuramotoSivashinskyPDE_diffOp : kuramotoSivashinskyPDE.diffOp = ksDiffOp := rfl
@[simp] theorem kuramotoSivashinskyPDE_nonlin (u : TauCeti.CoordinateSpace 1 → Fin 2 → ℝ)
    (μ ε : ℝ) (x : TauCeti.CoordinateSpace 1) :
    kuramotoSivashinskyPDE.nonlin u μ ε x =
      let qx := deriv (fun y : ℝ ↦
        (u (ksCoord1 y) 0) ^ 2 + u (ksCoord1 y) 0 * u (ksCoord1 y) 1 +
          (u (ksCoord1 y) 1) ^ 2) (x 0)
      ![μ * u x 0 + qx, μ * u x 1 + qx] := rfl

/-- First linearized eigenvalue curve `λ₁(ξ, μ) = -(1 - ξ^2)^2 + μ - i ξ`. -/
def ksEig1 (ξ μ : ℝ) : ℂ :=
  ((-(1 - ξ ^ 2) ^ 2 + μ : ℝ) : ℂ) - Complex.I * (ξ : ℂ)

/-- Second linearized eigenvalue curve `λ₂(ξ, μ) = -(1 - ξ^2)^2 + μ + i ξ`. -/
def ksEig2 (ξ μ : ℝ) : ℂ :=
  ((-(1 - ξ ^ 2) ^ 2 + μ : ℝ) : ℂ) + Complex.I * (ξ : ℂ)

@[simp] theorem ksEig1_re (ξ μ : ℝ) : (ksEig1 ξ μ).re = -(1 - ξ ^ 2) ^ 2 + μ := by
  rw [ksEig1, Complex.sub_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
    sub_zero]

@[simp] theorem ksEig1_im (ξ μ : ℝ) : (ksEig1 ξ μ).im = -ξ := by
  rw [ksEig1, Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_sub]

@[simp] theorem ksEig2_re (ξ μ : ℝ) : (ksEig2 ξ μ).re = -(1 - ξ ^ 2) ^ 2 + μ := by
  rw [ksEig2, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
    add_zero]

@[simp] theorem ksEig2_im (ξ μ : ℝ) : (ksEig2 ξ μ).im = ξ := by
  rw [ksEig2, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]

private def ksConstIdx : ℕ ↪ MultiIndex 1 := ⟨fun d _ ↦ d, fun _ _ h ↦ congrFun h 0⟩
@[simp] private lemma ksConstIdx_apply (d : ℕ) (i : Fin 1) : ksConstIdx d i = d := rfl

/-- The Fourier symbol of `ksDiffOp` at wave vector `ξ` is `diag(λ₁(ξ₀, 0), λ₂(ξ₀, 0))`. -/
theorem ksDiffOp_symbol (x ξ : TauCeti.CoordinateSpace 1) :
    ksDiffOp.symbol x ξ = Matrix.diagonal ![ksEig1 (ξ 0) 0, ksEig2 (ξ 0) 0] := by
  have hmap : multiIndexDegreeLeFinset 1 4 = (Finset.range 5).map ksConstIdx := by
    ext α; simp only [mem_multiIndexDegreeLeFinset, Finset.mem_map, Finset.mem_range,
      MultiIndex.degree_def, Fin.sum_univ_one]
    exact ⟨fun h ↦ ⟨α 0, by omega, funext fun i ↦ by rw [Fin.eq_zero i, ksConstIdx_apply]⟩,
      by rintro ⟨d, hd, rfl⟩; simp; omega⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [LinearDiffOp.symbol_def, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hmap,
      Finset.sum_map]
    fin_cases i <;>
      · simp only [ksConstIdx_apply, Fin.prod_univ_one, Finset.sum_range_succ,
          Finset.sum_range_zero, ksDiffOp, ksEig1, ksEig2, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (-2 * (ξ 0 : ℂ) ^ 2 - (Complex.I ^ 2 - 1) * (ξ 0 : ℂ) ^ 4) * hI2
  · simp [LinearDiffOp.symbol_def, Matrix.diagonal_apply_ne _ hij]

/-- Indexed plane-wave eigenvalue family `(λ₁, λ₂)` of `kuramotoSivashinskyPDE`. -/
def ksSpectrum (j : ℕ) (ξ_ub : TauCeti.CoordinateSpace 1) (_ : Fin 0 → ℤ) (μ : ℝ) : ℂ :=
  if j = 0 then ksEig1 (ξ_ub 0) μ else ksEig2 (ξ_ub 0) μ

/-- Scalar-wave-number eigenvalue family `(λ₁, λ₂)` of `kuramotoSivashinskyPDE`. -/
def ksSpectrumIso (j : ℕ) (ξ μ : ℝ) : ℂ :=
  if j = 0 then ksEig1 ξ μ else ksEig2 ξ μ

private lemma hasLinearizedEigenvalueProblem_ks_of_mem_interior {I : Set ℝ}
    (hI : 0 ∈ interior I) :
    HasLinearizedEigenvalueProblem (staticSubsystem kuramotoSivashinskyPDE) I ksSpectrum := by
  refine ⟨hI, fun μ w x ↦ ![μ * w x 0, μ * w x 1],
    fun μ _ _ ↦ Matrix.diagonal ![(μ : ℂ), (μ : ℂ)],
    fun j _ _ _ _ ↦ if j = 0 then ![1, 0] else ![0, 1], ?_, ?_, ?_, ?_⟩
  · intro μ _ w x
    let Q : ℝ → ℝ := fun y ↦
      (w (ksCoord1 y) 0) ^ 2 + w (ksCoord1 y) 0 * w (ksCoord1 y) 1 + (w (ksCoord1 y) 1) ^ 2
    have hq : ∀ s : ℝ, deriv (fun y : ℝ ↦
        (s * w (ksCoord1 y) 0) ^ 2 + (s * w (ksCoord1 y) 0) * (s * w (ksCoord1 y) 1) +
          (s * w (ksCoord1 y) 1) ^ 2) (x 0) = s ^ 2 * deriv Q (x 0) := fun s ↦ by
      have hfun : (fun y : ℝ ↦ (s * w (ksCoord1 y) 0) ^ 2 +
          (s * w (ksCoord1 y) 0) * (s * w (ksCoord1 y) 1) + (s * w (ksCoord1 y) 1) ^ 2) =
          fun y ↦ s ^ 2 * Q y := funext fun y ↦ by dsimp only [Q]; ring
      rw [hfun, deriv_const_mul_field (s ^ 2)]
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 * deriv Q (x 0)) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (deriv Q (x 0)))
    rw [hasDerivAt_pi]
    intro j
    have hlin : HasDerivAt (fun s : ℝ ↦ μ * (s * w x j)) (μ * w x j) 0 := by
      simpa [mul_assoc, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (w x j)).const_mul μ
    have hnonlin : ∀ s : ℝ, (staticSubsystem kuramotoSivashinskyPDE).nonlin (s • w) μ 0 x j =
        μ * (s * w x j) + s ^ 2 * deriv Q (x 0) := fun s ↦ by
      fin_cases j <;>
        simp [staticSubsystem_nonlin, kuramotoSivashinskyPDE_nonlin, Pi.smul_apply, hq s]
    rw [funext hnonlin]
    fin_cases j <;> simpa [add_zero] using hlin.fun_add hsq
  · intro μ _ x ξ v
    ext j; fin_cases j <;>
      · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.mulVec_diagonal]
        push_cast
        calc (μ : ℂ) * ((planeWave ξ v x _).re : ℂ) +
              Complex.I * ((μ : ℂ) * ((planeWave ξ v x _).im : ℂ))
            = (μ : ℂ) * (((planeWave ξ v x _).re : ℂ) + (planeWave ξ v x _).im * Complex.I) := by
              ring
          _ = (μ : ℂ) * planeWave ξ v x _ := by rw [Complex.re_add_im]
  · intro μ _ j x ξ_ub ξ_b
    have hi : ((0 : Fin 1) : ℕ) < (staticSubsystem kuramotoSivashinskyPDE).unboundedDim := by
      simp [staticSubsystem_unboundedDim]
    have hw : waveVector (staticSubsystem kuramotoSivashinskyPDE).unboundedDim
        (staticSubsystem kuramotoSivashinskyPDE).unboundedDim_le ξ_ub ξ_b 0 =
        ξ_ub (0 : Fin 1) := by
      rw [waveVector_apply, dite_eq_left_of_eq_true (eq_true hi)]; rfl
    by_cases hj : j = 0
    · subst hj
      refine ⟨fun h ↦ by have h0 := congrFun h (0 : Fin 2); simp at h0, ?_⟩
      ext k; fin_cases k
      · simp only [PatternPDE.eigenMatrix_def, staticSubsystem_constMat, staticSubsystem_diffOp,
          kuramotoSivashinskyPDE_constMat, kuramotoSivashinskyPDE_diffOp,
          Matrix.map_zero _ Complex.ofReal_zero, zero_add, Matrix.add_mulVec, ksDiffOp_symbol,
          ksSpectrum, ksEig1, ksEig2, hw, Matrix.mulVec_diagonal, ↓reduceIte, Fin.isValue,
          Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one,
          add_zero]
        push_cast; ring
      · simp [PatternPDE.eigenMatrix_def, staticSubsystem_constMat, staticSubsystem_diffOp,
          kuramotoSivashinskyPDE_constMat, kuramotoSivashinskyPDE_diffOp, ksDiffOp_symbol,
          ksSpectrum, Matrix.mulVec_diagonal]
    · refine ⟨fun h ↦ by have h1 := congrFun h (1 : Fin 2); simp [hj] at h1, ?_⟩
      ext k; fin_cases k
      · simp [PatternPDE.eigenMatrix_def, staticSubsystem_constMat, staticSubsystem_diffOp,
          kuramotoSivashinskyPDE_constMat, kuramotoSivashinskyPDE_diffOp, ksDiffOp_symbol,
          ksSpectrum, hj, Matrix.mulVec_diagonal]
      · simp only [PatternPDE.eigenMatrix_def, staticSubsystem_constMat, staticSubsystem_diffOp,
          kuramotoSivashinskyPDE_constMat, kuramotoSivashinskyPDE_diffOp,
          Matrix.map_zero _ Complex.ofReal_zero, zero_add, Matrix.add_mulVec, ksDiffOp_symbol,
          ksSpectrum, ksEig1, ksEig2, hw, hj, Matrix.mulVec_diagonal, ↓reduceIte, Fin.isValue,
          Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, mul_one, add_zero]
        push_cast; ring
  · dsimp only; intro μ _ x ξ_ub ξ_b z hz
    have hi : ((0 : Fin 1) : ℕ) < (staticSubsystem kuramotoSivashinskyPDE).unboundedDim := by
      simp [staticSubsystem_unboundedDim]
    have hw : waveVector (staticSubsystem kuramotoSivashinskyPDE).unboundedDim
        (staticSubsystem kuramotoSivashinskyPDE).unboundedDim_le ξ_ub ξ_b 0 =
        ξ_ub (0 : Fin 1) := by
      rw [waveVector_apply, dite_eq_left_of_eq_true (eq_true hi)]; rfl
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, PatternPDE.eigenMatrix_def,
      staticSubsystem_constMat, staticSubsystem_diffOp, kuramotoSivashinskyPDE_constMat,
      kuramotoSivashinskyPDE_diffOp, Matrix.map_zero _ Complex.ofReal_zero, zero_add,
      ksDiffOp_symbol, hw, Matrix.det_fin_two] at hz
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.add_apply,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, sub_zero,
      mul_zero] at hz
    have hfac : (z - ksEig1 (ξ_ub (0 : Fin 1)) μ) * (z - ksEig2 (ξ_ub (0 : Fin 1)) μ) = 0 := by
      rw [ksEig1, ksEig2] at hz ⊢; push_cast at hz ⊢; linear_combination hz
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact ⟨0, by simpa [ksSpectrum] using sub_eq_zero.mp h1⟩
    · exact ⟨1, by simpa [ksSpectrum] using sub_eq_zero.mp h2⟩

/-- Linearized plane-wave eigenvalue problem for the static coupled Kuramoto--Sivashinsky system
around `(u*, v*) = (0, 0)` on `Set.univ`. -/
theorem hasLinearizedEigenvalueProblem_ks :
    HasLinearizedEigenvalueProblem (staticSubsystem kuramotoSivashinskyPDE) Set.univ ksSpectrum :=
  hasLinearizedEigenvalueProblem_ks_of_mem_interior (by simp)

/-- Isotropic ordered spectrum property (`Re λ₁ = Re λ₂ = -(1 - ξ^2)^2 + μ`) of
`kuramotoSivashinskyPDE` on any parameter set `I`. -/
theorem isIsotropicOrderedSpectrum_ks (I : Set ℝ) :
    IsIsotropicOrderedSpectrum (staticSubsystem kuramotoSivashinskyPDE) I ksSpectrum
      ksSpectrumIso := by
  refine ⟨fun μ _ j ξ_ub _ ↦ ?_, fun μ _ j ξ ↦ ?_, fun μ _ ξ ↦ ?_, fun μ _ _ ↦ ?_,
    fun _ μ _ ξ_ub _ ↦ ?_⟩
  · let ξ1 : TauCeti.CoordinateSpace 1 := ξ_ub
    have h1 : isotropicWaveNumber 1 ξ1 = ξ1 0 := isotropicWaveNumber_one ξ1
    by_cases hj : j = 0 <;>
      · simp [ksSpectrum, ksSpectrumIso, hj, show isotropicWaveNumber 1 ξ_ub = ξ1 0 from h1]
        rfl
  · by_cases hj : j = 0 <;> simp [ksSpectrumIso, hj]
  · simp [ksSpectrumIso]
  · change ksEig1 0 μ = ksEig1 0 μ; rfl
  · let ξ1 : TauCeti.CoordinateSpace 1 := ξ_ub
    have h1 : isotropicWaveNumber 1 ξ1 = ξ1 0 := isotropicWaveNumber_one ξ1
    change ksEig1 (ξ1 0) μ = ksEig1 (isotropicWaveNumber 1 ξ1) μ
    rw [h1]

/-- Lower neutral wave-number curve `ξ_-(δ) = √(1 - δ)` for `ksEig1`. -/
noncomputable def ksNeutralMinus (δ : ℝ) : ℝ := Real.sqrt (1 - δ)

/-- Upper neutral wave-number curve `ξ_+(δ) = √(1 + δ)` for `ksEig1`. -/
noncomputable def ksNeutralPlus (δ : ℝ) : ℝ := Real.sqrt (1 + δ)

/-- Spectral instability crossing of `ksEig1` at `μ = 0`, `ξc = 1` on `(-1, 1)`. -/
theorem hasSpectralBifurcationAtZero_ks :
    HasSpectralBifurcationAtZero ksEig1 1 (Set.Ioo (-1) 1) := by
  rw [hasSpectralBifurcationAtZero_iff]
  have hm_cont : ContinuousOn ksNeutralMinus (Set.Ici 0) :=
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn
  have hp_cont : ContinuousOn ksNeutralPlus (Set.Ici 0) :=
    (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).continuousOn
  refine ⟨by rw [interior_Ioo]; exact ⟨by norm_num, by norm_num⟩, ?_, ⟨by simp, by simp, ?_⟩,
    1, one_pos, Subset.rfl, ksNeutralMinus, ksNeutralPlus, hm_cont, hp_cont,
    by simp [ksNeutralMinus, ksNeutralPlus], ?_⟩
  · intro μ _ hμ ξ; rw [ksEig1_re]; nlinarith [sq_nonneg (1 - ξ ^ 2)]
  · intro ξ hξ; rw [ksEig1_re]
    have hne : 1 - ξ ^ 2 ≠ 0 := fun h0 ↦ hξ (by
      have hsq : |ξ| ^ 2 = (1 : ℝ) ^ 2 := by rw [sq_abs]; linarith
      have habs : |ξ| = 1 := (sq_eq_sq₀ (abs_nonneg ξ) zero_le_one).mp hsq
      rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1 <;> simp [h1])
    linarith [sq_pos_of_ne_zero hne]
  · intro μ hμ0 hμ1
    set δ := Real.sqrt μ
    have hδ0 : 0 < δ := Real.sqrt_pos.mpr hμ0
    have hδ2 : δ ^ 2 = μ := Real.sq_sqrt hμ0.le
    have hδ1 : δ < 1 := by nlinarith
    have hm_pos : 0 < ksNeutralMinus δ := Real.sqrt_pos.mpr (by linarith)
    have hp_pos : 0 < ksNeutralPlus δ := Real.sqrt_pos.mpr (by linarith)
    have hm2 : (ksNeutralMinus δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
    have hp2 : (ksNeutralPlus δ) ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
    have hfac : ∀ ξ : ℝ, (ksEig1 ξ μ).re =
        (|ξ| - ksNeutralMinus δ) * (|ξ| + ksNeutralMinus δ) *
          (ksNeutralPlus δ - |ξ|) * (ksNeutralPlus δ + |ξ|) := fun ξ ↦ by
      calc (ksEig1 ξ μ).re = -(1 - (|ξ| ^ 2)) ^ 2 + δ ^ 2 := by rw [ksEig1_re, sq_abs, hδ2]
        _ = (|ξ| ^ 2 - (1 - δ)) * ((1 + δ) - |ξ| ^ 2) := by ring
        _ = (|ξ| ^ 2 - (ksNeutralMinus δ) ^ 2) * ((ksNeutralPlus δ) ^ 2 - |ξ| ^ 2) := by
          rw [hm2, hp2]
        _ = _ := by ring
    refine ⟨Real.sqrt_le_sqrt (by linarith), ?_,
      by rw [hfac, abs_of_pos hm_pos, sub_self, zero_mul, zero_mul, zero_mul],
      by rw [hfac, abs_of_pos hp_pos, sub_self, mul_zero, zero_mul], ?_⟩
    · intro ξ hlo hhi; rw [hfac]
      exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith [abs_nonneg ξ])) (by linarith))
        (by linarith [abs_nonneg ξ])
    · intro ξ hnot; rw [hfac]
      rcases lt_or_ge |ξ| (ksNeutralMinus δ) with hlt | hge
      · have hhi : |ξ| < ksNeutralPlus δ := hlt.trans_le (Real.sqrt_le_sqrt (by linarith))
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos
            (mul_neg_of_neg_of_pos (by linarith) (by linarith [abs_nonneg ξ])) (by linarith))
          (by linarith [abs_nonneg ξ])
      · have hgt : ksNeutralPlus δ < |ξ| := lt_of_not_ge fun hle ↦ hnot ⟨hge, hle⟩
        have hlt_mp : ksNeutralMinus δ < ksNeutralPlus δ :=
          Real.sqrt_lt_sqrt (by linarith) (by linarith)
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg
            (mul_pos (by linarith) (by linarith [abs_nonneg ξ])) (by linarith))
          (by linarith [abs_nonneg ξ])

/-- The static coupled Kuramoto--Sivashinsky subsystem undergoes a Turing--Hopf bifurcation with
critical modes `±1` and `ωc = -1 ≠ 0` at `μ = 0`. -/
theorem isStaticBifurcationType_ks :
    IsStaticBifurcationType (staticSubsystem kuramotoSivashinskyPDE) .turingHopf 1
      (Set.Ioo (-1) 1) :=
  ⟨⟨ksCoord1 1, by simp⟩, ⟨ksCoord1 (-1), by simp⟩, ksSpectrum, ksSpectrumIso,
    hasLinearizedEigenvalueProblem_ks_of_mem_interior
      (by rw [interior_Ioo]; exact ⟨by norm_num, by norm_num⟩),
    isIsotropicOrderedSpectrum_ks _, hasSpectralBifurcationAtZero_ks,
    ⟨one_ne_zero, by simp [ksSpectrumIso]⟩⟩

/-- The coupled Kuramoto--Sivashinsky fast-slow PDE undergoes a dynamic Turing--Hopf bifurcation at
`μ = 0` with critical modes `±1`. -/
theorem isDynamicBifurcationType_ks :
    IsDynamicBifurcationType kuramotoSivashinskyPDE .turingHopf 1 (Set.Ioo (-1) 1) :=
  isStaticBifurcationType_ks

end KuramotoSivashinskyPDE

/-! ### Multi-Scale Operators, Two-Scale Harmonics, and Order-1 Obstruction -/

section MultiScaleAndOrder1

private lemma contDiff_iteratedDeriv_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : ℕ) {f : ℝ → ℝ → E} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv l (fun xb ↦ f p.1 xb) p.2) := by
  induction l with
  | zero => exact hf
  | succ l ih =>
    have hfd : ∀ p : ℝ × ℝ, iteratedDeriv (l + 1) (fun xb ↦ f p.1 xb) p.2 =
        fderiv ℝ (fun q : ℝ × ℝ ↦ iteratedDeriv l (fun xb ↦ f q.1 xb) q.2) p (0, 1) := fun p ↦ by
      rw [iteratedDeriv_succ]
      exact (((ih.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv)
    rw [funext hfd]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma multiScale_ks_term (d l : ℕ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x xbar : ℝ) :
    multiIndexDeriv (fun _ : Fin 1 ↦ d - l)
      (fun y : TauCeti.CoordinateSpace 1 ↦ multiIndexDeriv (fun _ : Fin 1 ↦ l)
        (fun yb : TauCeti.CoordinateSpace 1 ↦ f (y 0) (yb 0)) (ksCoord1 xbar)) (ksCoord1 x) =
      iteratedDeriv (d - l) (fun x' ↦ iteratedDeriv l (fun xb ↦ f x' xb) xbar) x := by
  have hin : ∀ y : TauCeti.CoordinateSpace 1,
      multiIndexDeriv (fun _ : Fin 1 ↦ l) (fun yb : TauCeti.CoordinateSpace 1 ↦ f (y 0) (yb 0))
        (ksCoord1 xbar) = iteratedDeriv l (fun xb ↦ f (y 0) xb) xbar := fun y ↦
    multiIndexDeriv_dim_one_eq_iteratedDeriv l
      ((hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)) xbar
  have hout : ContDiff ℝ (d - l : ℕ) (fun x' ↦ iteratedDeriv l (fun xb ↦ f x' xb) xbar) :=
    ((contDiff_iteratedDeriv_snd l hf).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  rw [funext hin]
  exact multiIndexDeriv_dim_one_eq_iteratedDeriv (d - l) hout x

/-- Explicit formula for `L^(0)` of `ksDiffOp` on smooth two-scale profiles. -/
theorem multiScaleDiffOp_ks_zero {u v : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hv : ContDiff ℝ ∞ (Function.uncurry v)) (x xbar : ℝ) :
    multiScaleDiffOp ksDiffOp le_rfl 0 (fun y yb ↦ ![u (y 0) (yb 0), v (y 0) (yb 0)])
      (ksCoord1 x) (ksCoord1 xbar) =
      ![-u x xbar - deriv (fun y ↦ u y xbar) x - 2 * iteratedDeriv 2 (fun y ↦ u y xbar) x -
          iteratedDeriv 4 (fun y ↦ u y xbar) x,
        -v x xbar + deriv (fun y ↦ v y xbar) x - 2 * iteratedDeriv 2 (fun y ↦ v y xbar) x -
          iteratedDeriv 4 (fun y ↦ v y xbar) x] := by
  rw [multiScaleDiffOp_zero]
  exact ksDiffOp_apply_eq
    ((hu.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp))
    ((hv.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)) x

/-- Explicit formula for `L^(1) = diag(-1, 1) ∂_{x̄} - 4 I₂ ∂_x ∂_{x̄} (1 + ∂_x^2)`. -/
theorem multiScaleDiffOp_ks_one {u v : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hv : ContDiff ℝ ∞ (Function.uncurry v)) (x xbar : ℝ) :
    multiScaleDiffOp ksDiffOp le_rfl 1 (fun y yb ↦ ![u (y 0) (yb 0), v (y 0) (yb 0)])
      (ksCoord1 x) (ksCoord1 xbar) =
      ![-deriv (fun xb ↦ u x xb) xbar - 4 * (deriv (fun y ↦ deriv (fun xb ↦ u y xb) xbar) x +
          iteratedDeriv 3 (fun y ↦ deriv (fun xb ↦ u y xb) xbar) x),
        deriv (fun xb ↦ v x xb) xbar - 4 * (deriv (fun y ↦ deriv (fun xb ↦ v y xb) xbar) x +
          iteratedDeriv 3 (fun y ↦ deriv (fun xb ↦ v y xb) xbar) x)] := by
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  ext j; rw [multiScaleDiffOp_dim_one, hIcc]
  fin_cases j
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Finset.sum_insert,
      Finset.mem_insert, Finset.mem_singleton, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_singleton, ksDiffOp, ↓reduceIte, Nat.choose_self, Nat.cast_one,
      show (2 : ℕ).choose 1 = 2 by decide, show (4 : ℕ).choose 1 = 4 by decide, Nat.cast_ofNat,
      zero_mul, zero_add]
    rw [multiScale_ks_term 1 1 hu, multiScale_ks_term 2 1 hu, multiScale_ks_term 4 1 hu]
    simp only [Nat.sub_self, show 2 - 1 = 1 from rfl, show 4 - 1 = 3 from rfl, iteratedDeriv_zero,
      iteratedDeriv_one]
    ring
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, ksDiffOp,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.choose_self, Nat.cast_one,
      show (2 : ℕ).choose 1 = 2 by decide, show (4 : ℕ).choose 1 = 4 by decide, Nat.cast_ofNat,
      zero_mul, zero_add]
    rw [multiScale_ks_term 1 1 hv, multiScale_ks_term 2 1 hv, multiScale_ks_term 4 1 hv]
    simp only [Nat.sub_self, show 2 - 1 = 1 from rfl, show 4 - 1 = 3 from rfl, iteratedDeriv_zero,
      iteratedDeriv_one]
    ring

/-- Explicit formula for `L^(2) = -2 I₂ ∂_{x̄}^2 (1 + 3 ∂_x^2)`. -/
theorem multiScaleDiffOp_ks_two {u v : ℝ → ℝ → ℝ} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hv : ContDiff ℝ ∞ (Function.uncurry v)) (x xbar : ℝ) :
    multiScaleDiffOp ksDiffOp le_rfl 2 (fun y yb ↦ ![u (y 0) (yb 0), v (y 0) (yb 0)])
      (ksCoord1 x) (ksCoord1 xbar) =
      ![-2 * (iteratedDeriv 2 (fun xb ↦ u x xb) xbar +
          3 * iteratedDeriv 2 (fun y ↦ iteratedDeriv 2 (fun xb ↦ u y xb) xbar) x),
        -2 * (iteratedDeriv 2 (fun xb ↦ v x xb) xbar +
          3 * iteratedDeriv 2 (fun y ↦ iteratedDeriv 2 (fun xb ↦ v y xb) xbar) x)] := by
  have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by decide
  ext j; rw [multiScaleDiffOp_dim_one, hIcc]
  fin_cases j
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Finset.sum_insert,
      Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
      Finset.sum_singleton, ksDiffOp, ↓reduceIte, Nat.choose_self, Nat.cast_one,
      show (4 : ℕ).choose 2 = 6 by decide, Nat.cast_ofNat, zero_mul, zero_add]
    rw [multiScale_ks_term 2 2 hu, multiScale_ks_term 4 2 hu]
    simp only [Nat.sub_self, show 4 - 2 = 2 from rfl, iteratedDeriv_zero]; ring
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_singleton, ksDiffOp, ↓reduceIte, Nat.choose_self, Nat.cast_one,
      show (4 : ℕ).choose 2 = 6 by decide, Nat.cast_ofNat, zero_mul, zero_add]
    rw [multiScale_ks_term 2 2 hv, multiScale_ks_term 4 2 hv]
    simp only [Nat.sub_self, show 4 - 2 = 2 from rfl, iteratedDeriv_zero]; ring

/-- Complex exponential `e^{i (k₁ x + k₂ t)}` for 2D doubly `2π`-periodic harmonics. -/
noncomputable def ksExp (k₁ k₂ : ℤ) (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (t : ℂ)))

/-- Real harmonic `Z e^{i (k₁ x + k₂ t)} + c.c. = 2 Re(Z e^{i (k₁ x + k₂ t)})`. -/
noncomputable def ksHarm (k₁ k₂ : ℤ) (Z : ℂ) (x t : ℝ) : ℝ :=
  2 * (Z * ksExp k₁ k₂ x t).re

private noncomputable def ksHarmCLM (k₁ k₂ : ℤ) (x t : ℝ) : ℂ →L[ℝ] ℝ :=
  (2 : ℝ) • Complex.reCLM.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight
    (ksExp k₁ k₂ x t)).restrictScalars ℝ)

private lemma ksHarmCLM_apply (k₁ k₂ : ℤ) (x t : ℝ) (Z : ℂ) :
    ksHarmCLM k₁ k₂ x t Z = ksHarm k₁ k₂ Z x t := by simp [ksHarmCLM, ksHarm]

/-- Zero-amplitude harmonic vanishes. -/
@[simp] theorem ksHarm_zero (k₁ k₂ : ℤ) (x t : ℝ) : ksHarm k₁ k₂ 0 x t = 0 := by
  simp [ksHarm]

/-- Additivity of `ksHarm` in its complex amplitude. -/
theorem ksHarm_add (k₁ k₂ : ℤ) (Z₁ Z₂ : ℂ) (x t : ℝ) :
    ksHarm k₁ k₂ (Z₁ + Z₂) x t = ksHarm k₁ k₂ Z₁ x t + ksHarm k₁ k₂ Z₂ x t := by
  simp [ksHarm, add_mul]; ring

/-- Subtractivity of `ksHarm` in its complex amplitude. -/
theorem ksHarm_sub (k₁ k₂ : ℤ) (Z₁ Z₂ : ℂ) (x t : ℝ) :
    ksHarm k₁ k₂ (Z₁ - Z₂) x t = ksHarm k₁ k₂ Z₁ x t - ksHarm k₁ k₂ Z₂ x t := by
  simp [ksHarm, sub_mul]; ring

/-- Real-scalar homogeneity of `ksHarm`. -/
theorem ksHarm_real_mul (k₁ k₂ : ℤ) (c : ℝ) (Z : ℂ) (x t : ℝ) :
    ksHarm k₁ k₂ ((c : ℂ) * Z) x t = c * ksHarm k₁ k₂ Z x t := by
  simp [ksHarm, mul_assoc]; ring

private lemma ksExp_mul (p₁ p₂ q₁ q₂ : ℤ) (x t : ℝ) :
    ksExp p₁ p₂ x t * ksExp q₁ q₂ x t = ksExp (p₁ + q₁) (p₂ + q₂) x t := by
  rw [ksExp, ksExp, ksExp, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma ksExp_conj (q₁ q₂ : ℤ) (x t : ℝ) :
    starRingEnd ℂ (ksExp q₁ q₂ x t) = ksExp (-q₁) (-q₂) x t := by
  rw [ksExp, ksExp, ← Complex.exp_conj]; congr 1; simp; ring

/-- Product-to-sum identity for two real harmonics `ksHarm`. -/
theorem ksHarm_mul (p₁ p₂ q₁ q₂ : ℤ) (W Z : ℂ) (x t : ℝ) :
    ksHarm p₁ p₂ W x t * ksHarm q₁ q₂ Z x t =
      ksHarm (p₁ + q₁) (p₂ + q₂) (W * Z) x t +
        ksHarm (p₁ - q₁) (p₂ - q₂) (W * starRingEnd ℂ Z) x t := by
  have hre : ∀ w z : ℂ, (2 * w.re) * (2 * z.re) =
      2 * (w * z).re + 2 * (w * starRingEnd ℂ z).re := fun w z ↦ by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [ksHarm, ksHarm, hre]
  have h1 : W * ksExp p₁ p₂ x t * (Z * ksExp q₁ q₂ x t) =
      (W * Z) * ksExp (p₁ + q₁) (p₂ + q₂) x t := by rw [← ksExp_mul]; ring
  have h2 : W * ksExp p₁ p₂ x t * starRingEnd ℂ (Z * ksExp q₁ q₂ x t) =
      (W * starRingEnd ℂ Z) * ksExp (p₁ - q₁) (p₂ - q₂) x t := by
    rw [map_mul, ksExp_conj, show p₁ - q₁ = p₁ + -q₁ by ring, show p₂ - q₂ = p₂ + -q₂ by ring,
      ← ksExp_mul]; ring
  rw [h1, h2]; rfl

/-- Joint smoothness of `ksHarm` in fast `(x, t)` coordinates. -/
theorem contDiff_ksHarm_fast (k₁ k₂ : ℤ) (Z : ℂ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ksHarm k₁ k₂ Z p.1 p.2) := by
  have hphase : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      Complex.I * ((k₁ : ℂ) * (p.1 : ℂ) + (k₂ : ℂ) * (p.2 : ℂ))) :=
    contDiff_const.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)))
  have hexp : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Z * ksExp k₁ k₂ p.1 p.2) :=
    contDiff_const.mul (((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).comp hphase)
  exact (((2 : ℝ) • Complex.reCLM).contDiff).comp hexp

/-- Joint smoothness of `ksHarm` in `(x, x̄)` when the slow amplitude `G` is smooth. -/
theorem contDiff_ksHarm_twoScale (k₁ k₂ : ℤ) {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (t : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry fun x xbar : ℝ ↦ ksHarm k₁ k₂ (G xbar) x t) := by
  have hphase : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      Complex.I * ((k₁ : ℂ) * (p.1 : ℂ) + (k₂ : ℂ) * (t : ℂ))) :=
    contDiff_const.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).add
      contDiff_const)
  have hexp : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ G p.2 * ksExp k₁ k₂ p.1 t) :=
    (hG.comp contDiff_snd).mul
      (((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).comp hphase)
  exact (((2 : ℝ) • Complex.reCLM).contDiff).comp hexp

private lemma hasDerivAt_ksExp_x (k₁ k₂ : ℤ) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ksExp k₁ k₂ y t) (Complex.I * (k₁ : ℂ) * ksExp k₁ k₂ x t) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ Complex.I * ((k₁ : ℂ) * (y : ℂ) + (k₂ : ℂ) * (t : ℂ)))
      (Complex.I * (k₁ : ℂ)) x := by
    have hy : HasDerivAt (fun y : ℝ ↦ (k₁ : ℂ) * (y : ℂ)) (k₁ : ℂ) x := by
      simpa [mul_one] using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)).const_mul (k₁ : ℂ)
    simpa using (hy.add_const ((k₂ : ℂ) * (t : ℂ))).const_mul Complex.I
  exact ((Complex.hasDerivAt_exp _).comp x harg).congr_deriv (by rw [ksExp]; ring)

private lemma hasDerivAt_ksExp_t (k₁ k₂ : ℤ) (x t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ksExp k₁ k₂ x τ) (Complex.I * (k₂ : ℂ) * ksExp k₁ k₂ x t) t := by
  have harg : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (τ : ℂ)))
      (Complex.I * (k₂ : ℂ)) t := by
    have hτ : HasDerivAt (fun τ : ℝ ↦ (k₂ : ℂ) * (τ : ℂ)) (k₂ : ℂ) t := by
      simpa [mul_one] using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).const_mul (k₂ : ℂ)
    simpa using (hτ.const_add ((k₁ : ℂ) * (x : ℂ))).const_mul Complex.I
  exact ((Complex.hasDerivAt_exp _).comp t harg).congr_deriv (by rw [ksExp]; ring)

/-- Fast-space derivative of `ksHarm`. -/
theorem deriv_ksHarm_x (k₁ k₂ : ℤ) (Z : ℂ) (x t : ℝ) :
    deriv (fun y : ℝ ↦ ksHarm k₁ k₂ Z y t) x = ksHarm k₁ k₂ (Complex.I * (k₁ : ℂ) * Z) x t := by
  have hd : HasDerivAt (fun y : ℝ ↦ Z * ksExp k₁ k₂ y t)
      ((Complex.I * (k₁ : ℂ) * Z) * ksExp k₁ k₂ x t) x :=
    ((hasDerivAt_ksExp_x k₁ k₂ x t).const_mul Z).congr_deriv (by ring)
  exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).const_mul 2).congr_deriv
    (by simp [ksHarm])).deriv

/-- Fast-time derivative of `ksHarm`. -/
theorem deriv_ksHarm_t (k₁ k₂ : ℤ) (Z : ℂ) (x t : ℝ) :
    deriv (fun τ : ℝ ↦ ksHarm k₁ k₂ Z x τ) t = ksHarm k₁ k₂ (Complex.I * (k₂ : ℂ) * Z) x t := by
  have hd : HasDerivAt (fun τ : ℝ ↦ Z * ksExp k₁ k₂ x τ)
      ((Complex.I * (k₂ : ℂ) * Z) * ksExp k₁ k₂ x t) t :=
    ((hasDerivAt_ksExp_t k₁ k₂ x t).const_mul Z).congr_deriv (by ring)
  exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).const_mul 2).congr_deriv
    (by simp [ksHarm])).deriv

/-- Iterated fast-space derivative of `ksHarm`. -/
theorem iteratedDeriv_ksHarm_x (d : ℕ) (k₁ k₂ : ℤ) (Z : ℂ) (x t : ℝ) :
    iteratedDeriv d (fun y : ℝ ↦ ksHarm k₁ k₂ Z y t) x =
      ksHarm k₁ k₂ ((Complex.I * (k₁ : ℂ)) ^ d * Z) x t := by
  induction d generalizing Z x with
  | zero => simp
  | succ d ih =>
    rw [iteratedDeriv_succ', funext (fun y ↦ deriv_ksHarm_x k₁ k₂ Z y t), ih]
    congr 1; ring

/-- Iterated parameter derivative through `ksHarm`. -/
theorem iteratedDeriv_ksHarm_param (l : ℕ) (k₁ k₂ : ℤ) (x t : ℝ) {G : ℝ → ℂ}
    (hG : ContDiff ℝ l G) (s : ℝ) :
    iteratedDeriv l (fun s' : ℝ ↦ ksHarm k₁ k₂ (G s') x t) s =
      ksHarm k₁ k₂ (iteratedDeriv l G s) x t := by
  induction l generalizing G s with
  | zero => simp
  | succ l ih =>
    have hdG : Differentiable ℝ G := hG.differentiable (by simp)
    have h1 : deriv (fun s' : ℝ ↦ ksHarm k₁ k₂ (G s') x t) =
        fun s' ↦ ksHarm k₁ k₂ (deriv G s') x t := funext fun s' ↦ by
      simpa [Function.comp_def, ksHarmCLM_apply] using
        ((ksHarmCLM k₁ k₂ x t).hasFDerivAt.comp_hasDerivAt s' (hdG s').hasDerivAt).deriv
    have hd_cd : ContDiff ℝ (l : WithTop ℕ∞) (deriv G) := by
      simpa using contDiff_iteratedDeriv_of_le 1 l (by simpa [add_comm] using hG)
    rw [iteratedDeriv_succ', h1, ih hd_cd s, ← iteratedDeriv_succ']

/-- Leading-order neutral `ν = 0` two-scale profile
`ψ^(0) = (A₁ e^{i(x-t)} + c.c., A₂ e^{i(x+t)} + c.c.)`. -/
noncomputable def ksPsi0 (A₁ A₂ : ℝ → ℝ → ℂ) : TwoScaleField 1 1 2 :=
  fun x t xbar tbar ↦
    ![2 * (A₁ (xbar 0) tbar * Complex.exp (Complex.I * ((x 0 : ℂ) - (t : ℂ)))).re,
      2 * (A₂ (xbar 0) tbar * Complex.exp (Complex.I * ((x 0 : ℂ) + (t : ℂ)))).re]

/-- Representation of `ksPsi0` in terms of `ksHarm`. -/
theorem ksPsi0_eq_ksHarm (A₁ A₂ : ℝ → ℝ → ℂ) (x : TauCeti.CoordinateSpace 1) (t : ℝ)
    (xbar : TauCeti.CoordinateSpace 1) (tbar : ℝ) :
    ksPsi0 A₁ A₂ x t xbar tbar =
      ![ksHarm 1 (-1) (A₁ (xbar 0) tbar) (x 0) t, ksHarm 1 1 (A₂ (xbar 0) tbar) (x 0) t] := by
  ext j; fin_cases j <;>
    · simp only [ksPsi0, ksHarm, ksExp, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 4; push_cast; ring

/-- The neutral counter-propagating wave profile `ksPsi0 A₁ A₂` solves the `ν = 0` matching
equation `(∂_t - L^(0)) ψ^(0) = 0` for all modulation envelopes `A₁, A₂`. -/
theorem solvesMatchingEqn_ks_order0 (inv_r_dr : ℝ → ℝ) (A₁ A₂ : ℝ → ℝ → ℂ)
    (ψ nonlinTerm : ℕ → TwoScaleField 1 1 2) (hψ₀ : ψ 0 = ksPsi0 A₁ A₂) :
    SolvesMatchingEqn 0 ksDiffOp le_rfl 2 inv_r_dr ψ nonlinTerm 0 := by
  intro x t xbar tbar
  rw [hψ₀, matchingRHS_zero, matchingLHS_def, Matrix.zero_mulVec, sub_zero, multiScaleDiffOp_zero]
  have hd : HasDerivAt (fun τ ↦ ksPsi0 A₁ A₂ x τ xbar tbar)
      ![ksHarm 1 (-1) (-Complex.I * A₁ (xbar 0) tbar) (x 0) t,
        ksHarm 1 1 (Complex.I * A₂ (xbar 0) tbar) (x 0) t] t := by
    rw [funext (fun τ ↦ ksPsi0_eq_ksHarm A₁ A₂ x τ xbar tbar), hasDerivAt_pi]
    intro j; fin_cases j
    · refine (((contDiff_ksHarm_fast 1 (-1) (A₁ (xbar 0) tbar)).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt.congr_deriv ?_
      change deriv (fun τ ↦ ksHarm 1 (-1) (A₁ (xbar 0) tbar) (x 0) τ) t =
        ksHarm 1 (-1) (-Complex.I * A₁ (xbar 0) tbar) (x 0) t
      rw [deriv_ksHarm_t]; congr 1; push_cast; ring
    · refine (((contDiff_ksHarm_fast 1 1 (A₂ (xbar 0) tbar)).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt.congr_deriv ?_
      change deriv (fun τ ↦ ksHarm 1 1 (A₂ (xbar 0) tbar) (x 0) τ) t =
        ksHarm 1 1 (Complex.I * A₂ (xbar 0) tbar) (x 0) t
      rw [deriv_ksHarm_t]; congr 1; push_cast; ring
  have hu_cd : ContDiff ℝ 4 (fun y : ℝ ↦ ksHarm 1 (-1) (A₁ (xbar 0) tbar) y t) :=
    ((contDiff_ksHarm_fast 1 (-1) (A₁ (xbar 0) tbar)).comp
      (contDiff_id.prodMk (contDiff_const (c := t)))).of_le (by simp)
  have hv_cd : ContDiff ℝ 4 (fun y : ℝ ↦ ksHarm 1 1 (A₂ (xbar 0) tbar) y t) :=
    ((contDiff_ksHarm_fast 1 1 (A₂ (xbar 0) tbar)).comp
      (contDiff_id.prodMk (contDiff_const (c := t)))).of_le (by simp)
  have happly := ksDiffOp_apply_eq hu_cd hv_cd (x 0)
  rw [ksCoord1_eta x] at happly
  have hfun : (fun y ↦ ksPsi0 A₁ A₂ y t xbar tbar) =
      fun y ↦ ![ksHarm 1 (-1) (A₁ (xbar 0) tbar) (y 0) t,
        ksHarm 1 1 (A₂ (xbar 0) tbar) (y 0) t] :=
    funext fun y ↦ ksPsi0_eq_ksHarm A₁ A₂ y t xbar tbar
  rw [hd.deriv, hfun, happly]
  ext j; fin_cases j
  · simp only [Fin.isValue, Fin.zero_eta, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero,
      deriv_ksHarm_x, iteratedDeriv_ksHarm_x]
    rw [← ksHarm_real_mul _ _ 2,
      show ksHarm 1 (-1) (-Complex.I * A₁ (xbar 0) tbar) (x 0) t -
          (-ksHarm 1 (-1) (A₁ (xbar 0) tbar) (x 0) t -
            ksHarm 1 (-1) (Complex.I * ((1 : ℤ) : ℂ) * A₁ (xbar 0) tbar) (x 0) t -
            ksHarm 1 (-1) ((2 : ℝ) * ((Complex.I * ((1 : ℤ) : ℂ)) ^ 2 * A₁ (xbar 0) tbar))
              (x 0) t -
            ksHarm 1 (-1) ((Complex.I * ((1 : ℤ) : ℂ)) ^ 4 * A₁ (xbar 0) tbar) (x 0) t) =
          ksHarm 1 (-1) (-Complex.I * A₁ (xbar 0) tbar) (x 0) t +
            ksHarm 1 (-1) (A₁ (xbar 0) tbar) (x 0) t +
            ksHarm 1 (-1) (Complex.I * ((1 : ℤ) : ℂ) * A₁ (xbar 0) tbar) (x 0) t +
            ksHarm 1 (-1) ((2 : ℝ) * ((Complex.I * ((1 : ℤ) : ℂ)) ^ 2 * A₁ (xbar 0) tbar))
              (x 0) t +
            ksHarm 1 (-1) ((Complex.I * ((1 : ℤ) : ℂ)) ^ 4 * A₁ (xbar 0) tbar) (x 0) t by ring,
      ← ksHarm_add, ← ksHarm_add, ← ksHarm_add, ← ksHarm_add]
    convert ksHarm_zero 1 (-1) (x 0) t using 2
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; linear_combination (2 + (Complex.I ^ 2 - 1)) * A₁ (xbar 0) tbar * hI2
  · simp only [Fin.isValue, Fin.mk_one, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, deriv_ksHarm_x, iteratedDeriv_ksHarm_x]
    rw [← ksHarm_real_mul _ _ 2,
      show ksHarm 1 1 (Complex.I * A₂ (xbar 0) tbar) (x 0) t -
          (-ksHarm 1 1 (A₂ (xbar 0) tbar) (x 0) t +
            ksHarm 1 1 (Complex.I * ((1 : ℤ) : ℂ) * A₂ (xbar 0) tbar) (x 0) t -
            ksHarm 1 1 ((2 : ℝ) * ((Complex.I * ((1 : ℤ) : ℂ)) ^ 2 * A₂ (xbar 0) tbar)) (x 0) t -
            ksHarm 1 1 ((Complex.I * ((1 : ℤ) : ℂ)) ^ 4 * A₂ (xbar 0) tbar) (x 0) t) =
          ksHarm 1 1 (Complex.I * A₂ (xbar 0) tbar) (x 0) t -
            ksHarm 1 1 (Complex.I * ((1 : ℤ) : ℂ) * A₂ (xbar 0) tbar) (x 0) t +
            ksHarm 1 1 (A₂ (xbar 0) tbar) (x 0) t +
            ksHarm 1 1 ((2 : ℝ) * ((Complex.I * ((1 : ℤ) : ℂ)) ^ 2 * A₂ (xbar 0) tbar)) (x 0) t +
            ksHarm 1 1 ((Complex.I * ((1 : ℤ) : ℂ)) ^ 4 * A₂ (xbar 0) tbar) (x 0) t by ring,
      ← ksHarm_sub, ← ksHarm_add, ← ksHarm_add, ← ksHarm_add]
    convert ksHarm_zero 1 1 (x 0) t using 2
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; linear_combination (2 + (Complex.I ^ 2 - 1)) * A₂ (xbar 0) tbar * hI2

/-- Order-`1` nonlinear hierarchy term
`N^(1) = ∂_x(ψ₁^(0)^2 + ψ₁^(0) ψ₂^(0) + ψ₂^(0)^2) (1, 1)^T`. -/
noncomputable def ksNonlin1 (ψ₀ : TwoScaleField 1 1 2) : TwoScaleField 1 1 2 :=
  fun x t xbar tbar ↦
    let qx := deriv (fun y : ℝ ↦
      (ψ₀ (ksCoord1 y) t xbar tbar 0) ^ 2 +
        ψ₀ (ksCoord1 y) t xbar tbar 0 * ψ₀ (ksCoord1 y) t xbar tbar 1 +
        (ψ₀ (ksCoord1 y) t xbar tbar 1) ^ 2) (x 0)
    ![qx, qx]

/-- Order-`2` nonlinear hierarchy term `N^(2)` with polarized quadratic cross terms
`2 ψ₁^(0) ψ₁^(1) + ψ₁^(0) ψ₂^(1) + ψ₁^(1) ψ₂^(0) + 2 ψ₂^(0) ψ₂^(1)`. -/
noncomputable def ksNonlin2 (μbar : ℝ → ℝ) (ψ₀ ψ₁ : TwoScaleField 1 1 2) : TwoScaleField 1 1 2 :=
  fun x t xbar tbar ↦
    let qbar := deriv (fun yb : ℝ ↦
      (ψ₀ x t (ksCoord1 yb) tbar 0) ^ 2 +
        ψ₀ x t (ksCoord1 yb) tbar 0 * ψ₀ x t (ksCoord1 yb) tbar 1 +
        (ψ₀ x t (ksCoord1 yb) tbar 1) ^ 2) (xbar 0)
    let qcross := deriv (fun y : ℝ ↦
      2 * ψ₀ (ksCoord1 y) t xbar tbar 0 * ψ₁ (ksCoord1 y) t xbar tbar 0 +
        ψ₀ (ksCoord1 y) t xbar tbar 0 * ψ₁ (ksCoord1 y) t xbar tbar 1 +
        ψ₁ (ksCoord1 y) t xbar tbar 0 * ψ₀ (ksCoord1 y) t xbar tbar 1 +
        2 * ψ₀ (ksCoord1 y) t xbar tbar 1 * ψ₁ (ksCoord1 y) t xbar tbar 1) (x 0)
    ![μbar tbar * ψ₀ x t xbar tbar 0 + qbar + qcross,
      μbar tbar * ψ₀ x t xbar tbar 1 + qbar + qcross]

/-- Harmonic expansion of `ksNonlin1 (ksPsi0 A₁ A₂)`. -/
theorem ksNonlin1_ksPsi0 (A₁ A₂ : ℝ → ℝ → ℂ) (x : TauCeti.CoordinateSpace 1) (t : ℝ)
    (xbar : TauCeti.CoordinateSpace 1) (tbar : ℝ) :
    ksNonlin1 (ksPsi0 A₁ A₂) x t xbar tbar =
      let val :=
        ksHarm 2 (-2) (2 * Complex.I * A₁ (xbar 0) tbar ^ 2) (x 0) t +
          ksHarm 2 0 (2 * Complex.I * A₁ (xbar 0) tbar * A₂ (xbar 0) tbar) (x 0) t +
          ksHarm 2 2 (2 * Complex.I * A₂ (xbar 0) tbar ^ 2) (x 0) t
      ![val, val] := by
  set a := A₁ (xbar 0) tbar; set b := A₂ (xbar 0) tbar
  have hQ : ∀ y : ℝ,
      (ksPsi0 A₁ A₂ (ksCoord1 y) t xbar tbar 0) ^ 2 +
        ksPsi0 A₁ A₂ (ksCoord1 y) t xbar tbar 0 * ksPsi0 A₁ A₂ (ksCoord1 y) t xbar tbar 1 +
        (ksPsi0 A₁ A₂ (ksCoord1 y) t xbar tbar 1) ^ 2 =
      ((ksHarm 2 (-2) (a ^ 2) y t + ksHarm 2 0 (a * b) y t) + ksHarm 2 2 (b ^ 2) y t) +
        (ksHarm 0 (-2) (a * starRingEnd ℂ b) y t +
          ksHarm 0 0 (a * starRingEnd ℂ a + b * starRingEnd ℂ b) y t) := fun y ↦ by
    rw [ksPsi0_eq_ksHarm]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      ksCoord1_apply, sq]
    rw [ksHarm_mul, ksHarm_mul, ksHarm_mul]
    simp only [sub_self, show (1 : ℤ) + 1 = 2 from rfl, show (-1 : ℤ) + -1 = -2 from rfl,
      show (-1 : ℤ) + 1 = 0 from rfl, show (-1 : ℤ) - 1 = -2 from rfl, ksHarm_add]
    ring
  have hd_h (p₁ p₂ : ℤ) (Z : ℂ) : HasDerivAt (fun y : ℝ ↦ ksHarm p₁ p₂ Z y t)
      (ksHarm p₁ p₂ (Complex.I * (p₁ : ℂ) * Z) (x 0) t) (x 0) :=
    (((contDiff_ksHarm_fast p₁ p₂ Z).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) (x 0)).hasDerivAt.congr_deriv (deriv_ksHarm_x p₁ p₂ Z (x 0) t)
  have hd := (((hd_h 2 (-2) (a ^ 2)).fun_add (hd_h 2 0 (a * b))).fun_add
      (hd_h 2 2 (b ^ 2))).fun_add
    ((hd_h 0 (-2) (a * starRingEnd ℂ b)).fun_add
      (hd_h 0 0 (a * starRingEnd ℂ a + b * starRingEnd ℂ b)))
  rw [ksNonlin1]; dsimp only
  rw [funext hQ, hd.deriv]
  simp only [Int.cast_zero, mul_zero, zero_mul, ksHarm_zero, add_zero, Int.cast_ofNat]
  have h1 : Complex.I * (2 : ℂ) * a ^ 2 = 2 * Complex.I * a ^ 2 := by ring
  have h2 : Complex.I * (2 : ℂ) * (a * b) = 2 * Complex.I * a * b := by ring
  have h3 : Complex.I * (2 : ℂ) * b ^ 2 = 2 * Complex.I * b ^ 2 := by ring
  rw [h1, h2, h3]

/-- 2D Fourier coefficient `(2π)^{-2} ∫₀^{2π} ∫₀^{2π} F(x, t) e^{-i(k₁ x + k₂ t)} dx dt` on
`[0, 2π]²`. -/
noncomputable def ksFourierCoeff2D (k₁ k₂ : ℤ) (F : ℝ → ℝ → ℝ) : ℂ :=
  (((2 * π : ℝ) ^ 2 : ℂ))⁻¹ * ∫ t in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(2 * π),
    (F x t : ℂ) * Complex.exp (-Complex.I * ((k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (t : ℂ)))

private lemma integral_exp_int_two_pi (m : ℤ) :
    (∫ x in (0 : ℝ)..(2 * π), Complex.exp ((Complex.I * (m : ℂ)) * (x : ℂ))) =
      if m = 0 then (2 * π : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hc : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    simp only [hm, ↓reduceIte]
    rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show Complex.I * (m : ℂ) * ((2 * π : ℝ) : ℂ) = (m : ℂ) * (2 * (π : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

private lemma ks_intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hcont : ∀ (t : Finset ι), (∀ i ∈ t, Continuous (f i)) →
      Continuous (fun x ↦ ∑ i ∈ t, f i x) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using continuous_const
    | insert j u hj ihu =>
      intro hfu
      simp_rw [Finset.sum_insert hj]
      exact (hfu j (Finset.mem_insert_self j u)).add
        (ihu fun i hi ↦ hfu i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hc_s := hcont s fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    rw [intervalIntegral.integral_add ((hf i (Finset.mem_insert_self i s)).intervalIntegrable a b)
      (hc_s.intervalIntegrable a b), ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- Extraction of the `(1, k₂)` 2D Fourier coefficient from a finite sum of non-negative-spatial
harmonics `ksHarm (p₁ i) (p₂ i) (Z i)`. -/
theorem ksFourierCoeff2D_sum_ksHarm {ι : Type*} (s : Finset ι) (p₁ p₂ : ι → ℤ)
    (hp₁ : ∀ i ∈ s, 0 ≤ p₁ i) (k₂ : ℤ) (Z : ι → ℂ) :
    ksFourierCoeff2D 1 k₂ (fun x t ↦ ∑ i ∈ s, ksHarm (p₁ i) (p₂ i) (Z i) x t) =
      ∑ i ∈ s, if p₁ i = 1 ∧ p₂ i = k₂ then Z i else 0 := by
  have h2re (w : ℂ) : ((2 * w.re : ℝ) : ℂ) = w + starRingEnd ℂ w := by
    apply Complex.ext <;> simp; ring
  let E (x t : ℝ) : ℂ := Complex.exp (-Complex.I * (((1 : ℤ) : ℂ) * (x : ℂ) + (k₂ : ℂ) * (t : ℂ)))
  have hint_one {i : ι} (hi : i ∈ s) (t : ℝ) :
      (∫ x in (0 : ℝ)..(2 * π), (ksHarm (p₁ i) (p₂ i) (Z i) x t : ℂ) * E x t) =
        if p₁ i = 1 then (2 * π : ℂ) * Z i *
          Complex.exp ((Complex.I * ((p₂ i - k₂ : ℤ) : ℂ)) * (t : ℂ)) else 0 := by
    let c1 : ℂ := Z i * Complex.exp ((Complex.I * ((p₂ i - k₂ : ℤ) : ℂ)) * (t : ℂ))
    let c2 : ℂ := starRingEnd ℂ (Z i) *
      Complex.exp ((Complex.I * ((-p₂ i - k₂ : ℤ) : ℂ)) * (t : ℂ))
    have hrew (x : ℝ) : (ksHarm (p₁ i) (p₂ i) (Z i) x t : ℂ) * E x t =
        c1 * Complex.exp ((Complex.I * ((p₁ i - 1 : ℤ) : ℂ)) * (x : ℂ)) +
          c2 * Complex.exp ((Complex.I * ((-p₁ i - 1 : ℤ) : ℂ)) * (x : ℂ)) := by
      rw [ksHarm, h2re, map_mul, ksExp_conj, add_mul]
      simp only [ksExp, E, c1, c2, mul_assoc, ← Complex.exp_add]
      congr 1 <;> [congr 1; congr 1] <;> congr 1 <;> push_cast <;> ring
    have hc1 : Continuous (fun x : ℝ ↦
        c1 * Complex.exp ((Complex.I * ((p₁ i - 1 : ℤ) : ℂ)) * (x : ℂ))) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    have hc2 : Continuous (fun x : ℝ ↦
        c2 * Complex.exp ((Complex.I * ((-p₁ i - 1 : ℤ) : ℂ)) * (x : ℂ))) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    simp_rw [hrew]
    have hneg : -p₁ i - 1 ≠ 0 := by have := hp₁ i hi; omega
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_exp_int_two_pi (p₁ i - 1), integral_exp_int_two_pi (-p₁ i - 1)]
    simp only [hneg, ↓reduceIte, mul_zero, add_zero]
    by_cases hp : p₁ i = 1
    · simp [hp, c1, mul_comm (2 * (π : ℂ)), mul_assoc]
    · simp [hp, sub_ne_zero.mpr hp]
  have hint_sum_x (t : ℝ) :
      (∫ x in (0 : ℝ)..(2 * π), ((∑ i ∈ s, ksHarm (p₁ i) (p₂ i) (Z i) x t : ℝ) : ℂ) * E x t) =
        ∑ i ∈ s, if p₁ i = 1 then (2 * π : ℂ) * Z i *
          Complex.exp ((Complex.I * ((p₂ i - k₂ : ℤ) : ℂ)) * (t : ℂ)) else 0 := by
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    have hcont (i : ι) (_ : i ∈ s) :
        Continuous (fun x : ℝ ↦ (ksHarm (p₁ i) (p₂ i) (Z i) x t : ℂ) * E x t) :=
      (Complex.continuous_ofReal.comp ((contDiff_ksHarm_fast (p₁ i) (p₂ i) (Z i)).continuous.comp
        (continuous_id.prodMk continuous_const))).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          ((continuous_const.mul Complex.continuous_ofReal).add continuous_const)))
    rw [ks_intervalIntegral_finset_sum s hcont]
    exact Finset.sum_congr rfl fun i hi ↦ hint_one hi t
  rw [ksFourierCoeff2D]
  change (((2 * π : ℝ) ^ 2 : ℂ))⁻¹ * (∫ t in (0 : ℝ)..(2 * π),
    ∫ x in (0 : ℝ)..(2 * π), ((∑ i ∈ s, ksHarm (p₁ i) (p₂ i) (Z i) x t : ℝ) : ℂ) * E x t) = _
  simp_rw [hint_sum_x]
  rw [ks_intervalIntegral_finset_sum s (fun i _ ↦ by
    by_cases hp : p₁ i = 1 <;> simp only [hp, ↓reduceIte]
    · exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
    · exact continuous_const), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hp : p₁ i = 1
  · simp only [hp, true_and, ↓reduceIte, intervalIntegral.integral_const_mul,
      integral_exp_int_two_pi (p₂ i - k₂)]
    by_cases hp₂ : p₂ i = k₂
    · simp only [hp₂, sub_self, ↓reduceIte]
      have hpi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      push_cast; field_simp [hpi]
    · simp [hp₂, sub_ne_zero.mpr hp₂]
  · simp [hp]

private lemma swap_integral_two_pi {g : ℝ → ℝ → ℂ} (hg : Continuous (Function.uncurry g)) :
    (∫ t in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(2 * π), g x t) =
      ∫ x in (0 : ℝ)..(2 * π), ∫ t in (0 : ℝ)..(2 * π), g x t := by
  have hle : (0 : ℝ) ≤ 2 * π := (mul_pos two_pos Real.pi_pos).le
  simp_rw [intervalIntegral.integral_of_le hle]
  have hint : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc 0 (2 * π))).prod (volume.restrict (Ioc 0 (2 * π)))) := by
    rw [Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact (MeasureTheory.integral_integral_swap hint).symm

/-- Adjoint Fredholm orthogonality at `(1, -1)`: for any doubly `2π`-periodic `φ` that is `C^4` in
`x` and `C^1` in `t`, the `(1, -1)` 2D Fourier integral of `(∂_t - L₀) φ` vanishes identically. -/
theorem ks_order0_adjoint_orthogonality {φ : ℝ → ℝ → ℝ}
    (hx_cd : ∀ t, ContDiff ℝ 4 (fun x ↦ φ x t))
    (ht_diff : ∀ x, Differentiable ℝ (fun t ↦ φ x t))
    (hφ_cont : Continuous (Function.uncurry φ))
    (hφt_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ φ p.1 τ) p.2))
    (hx_per : ∀ t, Function.Periodic (fun x ↦ φ x t) (2 * π))
    (ht_per : ∀ x, Function.Periodic (fun t ↦ φ x t) (2 * π)) :
    (∫ t in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(2 * π),
      (((deriv (fun τ ↦ φ x τ) t - (-(φ x t + deriv (fun y ↦ φ y t) x +
          2 * iteratedDeriv 2 (fun y ↦ φ y t) x +
          iteratedDeriv 4 (fun y ↦ φ y t) x)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((x : ℂ) - (t : ℂ))))) = 0 := by
  let E (x t : ℝ) : ℂ := Complex.exp (-Complex.I * ((x : ℂ) - (t : ℂ)))
  let P₁ (x t : ℝ) : ℂ := (((deriv (fun τ ↦ φ x τ) t : ℝ) : ℂ) + Complex.I * (φ x t : ℂ)) * E x t
  let P₂ (x t : ℝ) : ℂ := (((iteratedDeriv 4 (fun y ↦ φ y t) x : ℝ) : ℂ) +
    2 * ((iteratedDeriv 2 (fun y ↦ φ y t) x : ℝ) : ℂ) + ((deriv (fun y ↦ φ y t) x : ℝ) : ℂ) +
    (1 - Complex.I) * (φ x t : ℂ)) * E x t
  have hsplit (x t : ℝ) :
      (((deriv (fun τ ↦ φ x τ) t - (-(φ x t + deriv (fun y ↦ φ y t) x +
          2 * iteratedDeriv 2 (fun y ↦ φ y t) x +
          iteratedDeriv 4 (fun y ↦ φ y t) x)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((x : ℂ) - (t : ℂ)))) = P₁ x t + P₂ x t := by
    dsimp only [P₁, P₂, E]; push_cast; ring
  have hE_per_x (x t : ℝ) : E (x + 2 * π) t = E x t := by
    dsimp only [E]
    rw [show -Complex.I * (((x + 2 * π : ℝ) : ℂ) - (t : ℂ)) =
        -Complex.I * ((x : ℂ) - (t : ℂ)) + (-1 : ℤ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hE_per_t (x t : ℝ) : E x (t + 2 * π) = E x t := by
    dsimp only [E]
    rw [show -Complex.I * ((x : ℂ) - ((t + 2 * π : ℝ) : ℂ)) =
        -Complex.I * ((x : ℂ) - (t : ℂ)) + (1 : ℤ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hcP₂ (t : ℝ) : Continuous (fun x ↦ P₂ x t) := by
    let f : ℝ → ℝ := fun y ↦ φ y t
    have hc_it (k : ℕ) (hk : k ≤ 4) : Continuous (fun x ↦ ((iteratedDeriv k f x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((contDiff_iteratedDeriv_of_le k 0 ((hx_cd t).of_le (by norm_cast; omega))).continuous)
    have hc1 : Continuous (fun x ↦ ((deriv f x : ℝ) : ℂ)) := by
      simpa [iteratedDeriv_one] using hc_it 1 (by omega)
    have hc0 : Continuous (fun x ↦ (f x : ℂ)) := by simpa using hc_it 0 (by omega)
    have hcE : Continuous (fun x ↦ E x t) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.sub continuous_const))
    exact ((((hc_it 4 le_rfl).add (continuous_const.mul (hc_it 2 (by omega)))).add hc1).add
      (continuous_const.mul hc0)).mul hcE
  have hP₂_zero (t : ℝ) : (∫ x in (0 : ℝ)..(2 * π), P₂ x t) = 0 := by
    let f : ℝ → ℝ := fun y ↦ φ y t
    let G (x : ℝ) : ℂ := (((iteratedDeriv 3 f x : ℝ) : ℂ) +
      Complex.I * ((iteratedDeriv 2 f x : ℝ) : ℂ) +
      ((deriv f x : ℝ) : ℂ) + (1 + Complex.I) * (f x : ℂ)) * E x t
    have hd_it (k : ℕ) (hk : k + 1 ≤ 4) (x : ℝ) :
        HasDerivAt (fun x' ↦ ((iteratedDeriv k f x' : ℝ) : ℂ))
          ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) x := by
      have hc := contDiff_iteratedDeriv_of_le k 1 ((hx_cd t).of_le (by norm_cast; omega))
      rw [iteratedDeriv_succ]
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        (hc.differentiable one_ne_zero x).hasDerivAt
    have hdE (x : ℝ) : HasDerivAt (fun x' ↦ E x' t) (-Complex.I * E x t) x := by
      have harg : HasDerivAt (fun x' : ℝ ↦ -Complex.I * ((x' : ℂ) - (t : ℂ))) (-Complex.I) x := by
        simpa [mul_one] using
          ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)).sub_const (t : ℂ)).const_mul
            (-Complex.I)
      exact ((Complex.hasDerivAt_exp _).comp x harg).congr_deriv (by dsimp [E]; ring)
    have hdG (x : ℝ) : HasDerivAt G (P₂ x t) x := by
      have hd0 : HasDerivAt (fun x' ↦ (f x' : ℂ)) ((deriv f x : ℝ) : ℂ) x := by
        simpa using hd_it 0 (by omega) x
      have hd1 : HasDerivAt (fun x' ↦ ((deriv f x' : ℝ) : ℂ))
          ((iteratedDeriv 2 f x : ℝ) : ℂ) x := by
        simpa [iteratedDeriv_one] using hd_it 1 (by omega) x
      refine ((((hd_it 3 (by omega) x).fun_add ((hd_it 2 (by omega) x).const_mul Complex.I)).fun_add
        hd1).fun_add (hd0.const_mul (1 + Complex.I))).fun_mul (hdE x) |>.congr_deriv ?_
      dsimp only [P₂, f]; ring_nf; simp [Complex.I_sq]; ring
    have hper_it (k : ℕ) : iteratedDeriv k f (2 * π) = iteratedDeriv k f 0 := by
      have h := congrFun (iteratedDeriv_comp_add_const k f (2 * π)) 0
      rw [funext (hx_per t), zero_add] at h; exact h.symm
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hdG x)
      ((hcP₂ t).intervalIntegrable _ _)]
    refine sub_eq_zero.mpr ?_
    dsimp only [G]
    rw [hper_it 3, hper_it 2, show deriv f (2 * π) = deriv f 0 by
      simpa [iteratedDeriv_one] using hper_it 1,
      show f (2 * π) = f 0 by simpa using hx_per t 0,
      show E (2 * π) t = E 0 t by simpa using hE_per_x 0 t]
  have hcP₁_joint : Continuous (Function.uncurry P₁) := by
    have hcE : Continuous (fun p : ℝ × ℝ ↦ E p.1 p.2) :=
      Complex.continuous_exp.comp (continuous_const.mul
        ((Complex.continuous_ofReal.comp continuous_fst).sub
          (Complex.continuous_ofReal.comp continuous_snd)))
    exact ((Complex.continuous_ofReal.comp hφt_cont).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ_cont))).mul hcE
  have hint_step (t : ℝ) :
      (∫ x in (0 : ℝ)..(2 * π), (P₁ x t + P₂ x t)) = ∫ x in (0 : ℝ)..(2 * π), P₁ x t := by
    have hc1 : Continuous (fun x ↦ P₁ x t) :=
      hcP₁_joint.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        ((hcP₂ t).intervalIntegrable _ _),
      hP₂_zero t, add_zero]
  simp_rw [hsplit, hint_step]
  rw [swap_integral_two_pi hcP₁_joint]
  have hP₁_zero (x : ℝ) : (∫ t in (0 : ℝ)..(2 * π), P₁ x t) = 0 := by
    let H (t : ℝ) : ℂ := (φ x t : ℂ) * E x t
    have hdH (t : ℝ) : HasDerivAt H (P₁ x t) t := by
      have hdφ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (ht_diff x t).hasDerivAt
      have hdE : HasDerivAt (fun τ ↦ E x τ) (Complex.I * E x t) t := by
        have harg : HasDerivAt (fun τ : ℝ ↦ -Complex.I * ((x : ℂ) - (τ : ℂ)))
            Complex.I t := by
          simpa using
            ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).const_sub (x : ℂ)).const_mul
              (-Complex.I)
        exact ((Complex.hasDerivAt_exp _).comp t harg).congr_deriv (by dsimp [E]; ring)
      exact (hdφ.fun_mul hdE).congr_deriv (by dsimp [P₁]; ring)
    have hc1t : Continuous (fun t ↦ P₁ x t) :=
      hcP₁_joint.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hdH t)
      (hc1t.intervalIntegrable _ _)]
    refine sub_eq_zero.mpr ?_
    dsimp only [H]
    rw [show φ x (2 * π) = φ x 0 by simpa using ht_per x 0,
      show E x (2 * π) = E x 0 by simpa using hE_per_t x 0]
  simp [hP₁_zero]

/-- Order-`1` periodic solvability obstruction: whenever `deriv (fun y ↦ A₁ y tbar) xbar ≠ 0`, no
smooth doubly `2π`-periodic `ψ₁` solves `(∂_t - L^(0)) ψ^(1) = L^(1) ψ^(0) + N^(1)`. -/
theorem not_exists_periodic_ks_order1_of_deriv_ne_zero {A₁ A₂ : ℝ → ℝ → ℂ} {xbar tbar : ℝ}
    (hA₁ : ContDiff ℝ ∞ (fun y ↦ A₁ y tbar)) (hA₂ : ContDiff ℝ ∞ (fun y ↦ A₂ y tbar))
    (hne : deriv (fun y ↦ A₁ y tbar) xbar ≠ 0) :
    ¬ ∃ φ : ℝ → ℝ → ℝ,
      (∀ t, ContDiff ℝ 4 (fun x ↦ φ x t)) ∧
      (∀ x, Differentiable ℝ (fun t ↦ φ x t)) ∧
      Continuous (Function.uncurry φ) ∧
      Continuous (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ φ p.1 τ) p.2) ∧
      (∀ t, Function.Periodic (fun x ↦ φ x t) (2 * π)) ∧
      (∀ x, Function.Periodic (fun t ↦ φ x t) (2 * π)) ∧
      ∀ x t : ℝ,
        deriv (fun τ ↦ φ x τ) t -
            (-(φ x t + deriv (fun y ↦ φ y t) x + 2 * iteratedDeriv 2 (fun y ↦ φ y t) x +
              iteratedDeriv 4 (fun y ↦ φ y t) x)) =
          multiScaleDiffOp ksDiffOp le_rfl 1
              (fun y yb ↦ ksPsi0 A₁ A₂ y t yb tbar) (ksCoord1 x) (ksCoord1 xbar) 0 +
            ksNonlin1 (ksPsi0 A₁ A₂) (ksCoord1 x) t (ksCoord1 xbar) tbar 0 := by
  rintro ⟨φ, hx_cd, ht_diff, hφ_cont, hφt_cont, hx_per, ht_per, heq⟩
  have hLHS := ks_order0_adjoint_orthogonality hx_cd ht_diff hφ_cont hφt_cont hx_per ht_per
  let p₁ : Fin 4 → ℤ := ![1, 2, 2, 2]
  let p₂ : Fin 4 → ℤ := ![-1, -2, 0, 2]
  let Z : Fin 4 → ℂ := ![-deriv (fun y ↦ A₁ y tbar) xbar, 2 * Complex.I * A₁ xbar tbar ^ 2,
    2 * Complex.I * A₁ xbar tbar * A₂ xbar tbar, 2 * Complex.I * A₂ xbar tbar ^ 2]
  have hrhs_pt (x t : ℝ) :
      deriv (fun τ ↦ φ x τ) t -
        (-(φ x t + deriv (fun y ↦ φ y t) x + 2 * iteratedDeriv 2 (fun y ↦ φ y t) x +
          iteratedDeriv 4 (fun y ↦ φ y t) x)) =
      ∑ i : Fin 4, ksHarm (p₁ i) (p₂ i) (Z i) x t := by
    rw [heq]
    have hfun : (fun y yb : TauCeti.CoordinateSpace 1 ↦ ksPsi0 A₁ A₂ y t yb tbar) =
        fun y yb ↦ ![ksHarm 1 (-1) (A₁ (yb 0) tbar) (y 0) t,
          ksHarm 1 1 (A₂ (yb 0) tbar) (y 0) t] :=
      funext fun y ↦ funext fun yb ↦ ksPsi0_eq_ksHarm A₁ A₂ y t yb tbar
    rw [hfun, multiScaleDiffOp_ks_one (contDiff_ksHarm_twoScale 1 (-1) hA₁ t)
      (contDiff_ksHarm_twoScale 1 1 hA₂ t), ksNonlin1_ksPsi0]
    simp only [Fin.isValue, Matrix.cons_val_zero, ksCoord1_apply]
    have hd_xb (y : ℝ) : deriv (fun xb ↦ ksHarm 1 (-1) (A₁ xb tbar) y t) xbar =
        ksHarm 1 (-1) (deriv (fun xb ↦ A₁ xb tbar) xbar) y t := by
      simpa [iteratedDeriv_one] using
        iteratedDeriv_ksHarm_param 1 1 (-1) y t (hA₁.of_le (by simp)) xbar
    simp_rw [hd_xb]
    rw [deriv_ksHarm_x, iteratedDeriv_ksHarm_x]
    have hkill : ksHarm 1 (-1) (Complex.I * ((1 : ℤ) : ℂ) * deriv (fun xb ↦ A₁ xb tbar) xbar) x t +
        ksHarm 1 (-1) ((Complex.I * ((1 : ℤ) : ℂ)) ^ 3 * deriv (fun xb ↦ A₁ xb tbar) xbar) x t =
          0 := by
      rw [← ksHarm_add]; convert ksHarm_zero 1 (-1) x t using 2
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast; linear_combination Complex.I * deriv (fun xb ↦ A₁ xb tbar) xbar * hI2
    rw [hkill, mul_zero, sub_zero,
      show -ksHarm 1 (-1) (deriv (fun xb ↦ A₁ xb tbar) xbar) x t =
        ksHarm 1 (-1) (-deriv (fun xb ↦ A₁ xb tbar) xbar) x t by
          simpa using (ksHarm_real_mul 1 (-1) (-1) (deriv (fun xb ↦ A₁ xb tbar) xbar) x t).symm,
      Fin.sum_univ_four]
    have hp0 : p₁ 0 = 1 ∧ p₂ 0 = -1 ∧ Z 0 = -deriv (fun y ↦ A₁ y tbar) xbar := ⟨rfl, rfl, rfl⟩
    have hp1 : p₁ 1 = 2 ∧ p₂ 1 = -2 ∧ Z 1 = 2 * Complex.I * A₁ xbar tbar ^ 2 := ⟨rfl, rfl, rfl⟩
    have hp2 : p₁ 2 = 2 ∧ p₂ 2 = 0 ∧ Z 2 = 2 * Complex.I * A₁ xbar tbar * A₂ xbar tbar :=
      ⟨rfl, rfl, rfl⟩
    have hp3 : p₁ 3 = 2 ∧ p₂ 3 = 2 ∧ Z 3 = 2 * Complex.I * A₂ xbar tbar ^ 2 := ⟨rfl, rfl, rfl⟩
    rw [hp0.1, hp0.2.1, hp0.2.2, hp1.1, hp1.2.1, hp1.2.2, hp2.1, hp2.2.1, hp2.2.2,
      hp3.1, hp3.2.1, hp3.2.2]
    ring
  have hf0 : ksFourierCoeff2D 1 (-1) (fun x t ↦ ∑ i : Fin 4, ksHarm (p₁ i) (p₂ i) (Z i) x t) =
      0 := by
    rw [← funext (fun x ↦ funext (fun t ↦ hrhs_pt x t)), ksFourierCoeff2D]
    have hexp (x t : ℝ) :
        Complex.exp (-Complex.I * (((1 : ℤ) : ℂ) * (x : ℂ) + ((-1 : ℤ) : ℂ) * (t : ℂ))) =
          Complex.exp (-Complex.I * ((x : ℂ) - (t : ℂ))) := by congr 1; push_cast; ring
    simp_rw [hexp]; rw [hLHS, mul_zero]
  rw [ksFourierCoeff2D_sum_ksHarm Finset.univ p₁ p₂
    (fun i _ ↦ by fin_cases i <;> decide) (-1) Z, Fin.sum_univ_four] at hf0
  have hterm0 : (if p₁ 0 = 1 ∧ p₂ 0 = -1 then Z 0 else 0) = -deriv (fun y ↦ A₁ y tbar) xbar := rfl
  have hterm1 : (if p₁ 1 = 1 ∧ p₂ 1 = -1 then Z 1 else 0) = 0 := rfl
  have hterm2 : (if p₁ 2 = 1 ∧ p₂ 2 = -1 then Z 2 else 0) = 0 := rfl
  have hterm3 : (if p₁ 3 = 1 ∧ p₂ 3 = -1 then Z 3 else 0) = 0 := rfl
  rw [hterm0, hterm1, hterm2, hterm3, add_zero, add_zero, add_zero, neg_eq_zero] at hf0
  exact hne hf0

/-- Complex dispersion polynomial `ω(ξ) = i - ξ - 2 i ξ^2 + i ξ^4`. -/
def ksOmega (ξ : ℂ) : ℂ :=
  Complex.I - ξ - 2 * Complex.I * ξ ^ 2 + Complex.I * ξ ^ 4

/-- Group velocity calculation at `ξ = 1`: `deriv ksOmega 1 = -1` and
`deriv (fun ξ : ℝ ↦ -(ksEig1 ξ 0).im) 1 = 1`. -/
theorem ks_dispersion_group_velocity :
    deriv ksOmega 1 = -1 ∧ deriv (fun ξ : ℝ ↦ -(ksEig1 ξ 0).im) 1 = 1 := by
  refine ⟨?_, ?_⟩
  · have hd : HasDerivAt ksOmega
        (0 - 1 - 2 * Complex.I * (2 * (1 : ℂ) ^ 1) + Complex.I * (4 * (1 : ℂ) ^ 3)) 1 := by
      unfold ksOmega
      exact ((((hasDerivAt_const (1 : ℂ) Complex.I).fun_sub (hasDerivAt_id (1 : ℂ))).fun_sub
        ((hasDerivAt_pow 2 (1 : ℂ)).const_mul (2 * Complex.I))).fun_add
        ((hasDerivAt_pow 4 (1 : ℂ)).const_mul Complex.I))
    rw [hd.deriv]; ring
  · simp [ksEig1_im]

end MultiScaleAndOrder1

end Papers.arxiv_2302_06343
