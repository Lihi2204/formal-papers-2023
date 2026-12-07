module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianjin Yang, Houman Owhadi, "A Mini-Batch
   Method for Solving Nonlinear PDEs with Gaussian Processes", arXiv:2306.00307v3,
   https://arxiv.org/abs/2306.00307, DOI: https://doi.org/10.1137/23m1576372. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2306_00307.Convergence

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Infinite-Dimensional Gaussian RKHS Witnesses and Statement Discrepancy Counterexamples

This module constructs the canonical infinite-dimensional two-dimensional Gaussian RBF reproducing
kernel Hilbert space `GaussianRKHS2D` over `EuclideanSpace ℝ (Fin 2)` and establishes:

1. **Infinite-dimensional scalar RKHS carrier (`GaussianRKHS2D`)**:
   `gaussianKernel2D`, `posSemidef_gaussianKernel2D`, `GaussianRKHS2D`,
   `isScalarIdKernel_gaussianRKHS2D`, and `not_finiteDimensional_gaussianRKHS2D`.
2. **Counterexample to Corollary 3.9 when `0 < γ ≤ μ`**:
   `counterexample_nlproxmp_gamma_le_mu`, exhibiting a smooth quadratic residual
   `ce1Obs` (`f₀(z) = 2 - z² / 2`) on `X₀ = [-1, 1]` over `GaussianRKHS2D` satisfying all standing
   and local assumptions (`0 ∈ X`, `y = 0 ∈ X`, `BoundedDualOps`, `RegularObservations` with sharp
   `U_f = 2`, `H_f = 1`, `μ = 2`) for which at `γ = 1 ∈ (0, μ]`,
   `relaxedMoreauEnv ... zBar = 15 / 8 + (zBar 0 0)² / 2 - |zBar 0 0|` fails to be differentiable
   at `0`.
3. **Counterexamples to Proposition 3.8 and Theorem 3.10 (`φ_{1/ρ}(zHat^k)` / `Δ_hat`)**:
   `counterexample_pronlmid_hat_rhs`, `counterexample_exists_pronlmid_hat_rhs_fixed_batch`, and
   `counterexample_nlmt_hat_delta`, exhibiting a smooth nonlinear residual `ce2Obs`
   (`f₀(z) = (z + 2)² / 2 + 2`) on `X₀ = [-1, 1]` over `GaussianRKHS2D` satisfying all standing and
   local assumptions (`0 ∈ X`, `y = 0 ∈ X`, `BoundedDualOps`, `RegularObservations` with sharp
   `U_f = 13 / 2 > 0`, `H_f = 1 > 0`, `0 < μ = 13 / 2 < ρ = 7 < γ`) for which writing
   `φ_{1/ρ}(zHat^k)` / `Δ = φ_{1/ρ}(zHat^1) - min_X φ_{1/ρ}` instead of
   `φ_{1/ρ}(z^k)` / `Δ = φ_{1/ρ}(z^1) - min_X φ_{1/ρ}` violates both inequalities.
4. **Multi-sample nonlinear cubic PDE collocation witness (`cubic_collocation_rkhs_witness`)**:
   instantiates `exists_output_stationarity_rate` on `GaussianRKHS2D` with `N = 2` distinct
   interior collocation points in `(0, 1)²`, cubic nonlinearity `fᵢ(z) = z³`,
   and the non-stationary feasible initial iterate `cubicInit2 = (1/2, -1/2)` satisfying a
   strictly positive initial Moreau gap `0 < Δ` and a nonzero initial Moreau gradient.

## Main declarations

- `gaussianKernel2D`, `posSemidef_gaussianKernel2D`, `GaussianRKHS2D`,
  `isScalarIdKernel_gaussianRKHS2D`, `not_finiteDimensional_gaussianRKHS2D`.
- `ce1Obs`, `regularObservations_ce1Obs`, `relaxedMoreauEnv_ce1Obs_eq`,
  `counterexample_nlproxmp_gamma_le_mu`.
- `ce2Obs`, `regularObservations_ce2Obs`, `counterexample_pronlmid_hat_rhs`,
  `counterexample_exists_pronlmid_hat_rhs_fixed_batch`, `counterexample_nlmt_hat_delta`.
- `cubicObs2`, `regularObservations_cubicObs2`, `cubicInit2`, `cubicInit2_mem`,
  `cubic_collocation_rkhs_witness`.

## Source correspondence

- Section 4.1 (`MinibatchGP.tex:1056-1071`, Eq. (4.1)): `GaussianRKHS2D`,
  `cubicInit2`, `cubic_collocation_rkhs_witness`.
- Corollary 3.9 (`MinibatchGP.tex:710-726`): `counterexample_nlproxmp_gamma_le_mu`.
- Proposition 3.8 (`MinibatchGP.tex:686-706`, Eq. (3.14)):
  `counterexample_pronlmid_hat_rhs`, `counterexample_exists_pronlmid_hat_rhs_fixed_batch`.
- Theorem 3.10 (`MinibatchGP.tex:740-748`, Eq. (3.16)):
  `counterexample_nlmt_hat_delta`.

## Formalization notes

Provides the compiling genuine-RKHS disproofs documented in `Papers/arxiv_2306_00307/README.md`
(`## Formalization Notes`) for Corollary 3.9, Proposition 3.8, and Theorem 3.10 (with Lemma 3.6's
disproof in `Papers/arxiv_2306_00307/CounterexampleStability.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00307

open Filter InnerProductSpace MeasureTheory Set
open scoped BigOperators Matrix ProbabilityTheory RealInnerProductSpace Topology

/-! ### Infinite-dimensional Gaussian RBF RKHS over `ℝ²` -/

section GaussianCarrier

/-- Unit-lengthscale Gaussian RBF kernel `k(x, y) = exp(-‖x - y‖² / 2)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def gaussianKernel2D (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / 2)

/-- Definitional unfolding of `gaussianKernel2D`. -/
theorem gaussianKernel2D_def (x y : EuclideanSpace ℝ (Fin 2)) :
    gaussianKernel2D x y = Real.exp (-‖x - y‖ ^ 2 / 2) := by rfl

/-- Unit diagonal identity `gaussianKernel2D x x = 1`. -/
@[simp, grind =]
theorem gaussianKernel2D_self (x : EuclideanSpace ℝ (Fin 2)) : gaussianKernel2D x x = 1 := by
  simp [gaussianKernel2D_def]

/-- Positive semidefiniteness of `gaussianKernel2D` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem posSemidef_gaussianKernel2D : Matrix.PosSemidef gaussianKernel2D := by
  have hinner : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, y⟫_ℝ) :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := id) fun _ _ ↦ rfl
  have hexp : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp ⟪x, y⟫_ℝ) :=
    hinner.real_exp
  obtain ⟨_, hpos⟩ := TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mp hexp
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun x y ↦ ?_, fun v c ↦ ?_⟩
  · simp [gaussianKernel2D_def, norm_sub_rev]
  · have hfac : ∀ x y : EuclideanSpace ℝ (Fin 2),
        gaussianKernel2D x y =
          Real.exp (-‖x‖ ^ 2 / 2) * Real.exp ⟪x, y⟫_ℝ * Real.exp (-‖y‖ ^ 2 / 2) := fun x y ↦ by
      rw [gaussianKernel2D_def, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [norm_sub_sq_real]
      ring
    have h := hpos v (fun i ↦ c i * Real.exp (-‖v i‖ ^ 2 / 2))
    refine le_of_le_of_eq h (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hfac (v i) (v j)]
    simp only [star_trivial]
    ring

/-- Fact instance witnessing positive semidefiniteness of the operator-valued Gaussian kernel. -/
instance instFactPosSemidefGaussianOp2D :
    Fact (TauCeti.positiveDefiniteKernelOperator gaussianKernel2D).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator posSemidef_gaussianKernel2D⟩

/-- The canonical scalar reproducing kernel Hilbert space associated with `gaussianKernel2D` on
`EuclideanSpace ℝ (Fin 2)`. -/
abbrev GaussianRKHS2D : Type :=
  RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator gaussianKernel2D)

/-- `GaussianRKHS2D` has scalar-times-identity reproducing kernel `gaussianKernel2D`. -/
theorem isScalarIdKernel_gaussianRKHS2D :
    RKHS.IsScalarIdKernel GaussianRKHS2D gaussianKernel2D := by
  rw [RKHS.isScalarIdKernel_iff]
  intro x y
  rw [RKHS.OfKernel.kernel_ofKernel]
  ext
  simp [TauCeti.positiveDefiniteKernelOperator_apply]

private def axisGridPt (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(k : ℝ), 0]

private lemma gaussianKernel2D_axisGridPt (t : ℝ) (k : ℕ) :
    Real.exp (t ^ 2 / 2) * gaussianKernel2D !₂[t, 0] (axisGridPt k) =
      Real.exp (-(k : ℝ) ^ 2 / 2) * (Real.exp t) ^ k := by
  have hnorm : ‖!₂[t, 0] - axisGridPt k‖ ^ 2 = (t - (k : ℝ)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [axisGridPt, Real.norm_eq_abs, sq_abs]
  rw [gaussianKernel2D_def, hnorm, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- `GaussianRKHS2D` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_gaussianRKHS2D : ¬ FiniteDimensional ℝ GaussianRKHS2D := by
  have hli : LinearIndependent ℝ (fun k : ℕ ↦ RKHS.kerFun GaussianRKHS2D (axisGridPt k) 1) := by
    rw [linearIndependent_iff']
    intro s c hsum k hk
    let P : Polynomial ℝ :=
      ∑ i ∈ s, Polynomial.C (c i * Real.exp (-(i : ℝ) ^ 2 / 2)) * Polynomial.X ^ i
    have hroot : ∀ m : ℕ, P.IsRoot (Real.exp (m : ℝ)) := fun m ↦ by
      have heval := congrArg (fun u : GaussianRKHS2D ↦ u !₂[(m : ℝ), 0]) hsum
      simp only [← RKHS.eval_apply, map_sum, map_smul, smul_eq_mul, map_zero] at heval
      have hval : ∀ i ∈ s,
          (RKHS.eval GaussianRKHS2D !₂[(m : ℝ), 0])
              (RKHS.kerFun GaussianRKHS2D (axisGridPt i) 1) =
            gaussianKernel2D !₂[(m : ℝ), 0] (axisGridPt i) := fun i _ ↦ by
        rw [RKHS.eval_apply, ← covOp_eval_eq_kerFun]
        exact covOp_eval_apply isScalarIdKernel_gaussianRKHS2D !₂[(m : ℝ), 0] (axisGridPt i)
      have hsum0 :
          ∑ i ∈ s, c i * gaussianKernel2D !₂[(m : ℝ), 0] (axisGridPt i) = 0 := by
        refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) heval
        rw [hval i hi]
      have hmul := congrArg (fun r : ℝ ↦ Real.exp ((m : ℝ) ^ 2 / 2) * r) hsum0
      rw [mul_zero, Finset.mul_sum] at hmul
      change (Polynomial.evalRingHom (Real.exp (m : ℝ))) P = 0
      simp only [P, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [← hmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hg := gaussianKernel2D_axisGridPt (m : ℝ) i
      linarith [congrArg (fun r ↦ c i * r) hg]
    have hinf : (Set.range fun m : ℕ ↦ Real.exp (m : ℝ)).Infinite :=
      Set.infinite_range_of_injective fun m₁ m₂ h ↦
        Nat.cast_injective (Real.exp_injective h)
    have hP0 : P = 0 :=
      P.eq_zero_of_infinite_isRoot (hinf.mono (by rintro _ ⟨m, rfl⟩; exact hroot m))
    have hcoeff : P.coeff k = 0 := by rw [hP0, Polynomial.coeff_zero]
    have hcoeff_eq : P.coeff k = c k * Real.exp (-(k : ℝ) ^ 2 / 2) := by
      rw [← Polynomial.lcoeff_apply (R := ℝ), show P = _ from rfl, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, hk, ↓reduceIte]
    rw [hcoeff_eq] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_right (Real.exp_ne_zero _)
  intro hfin
  exact Infinite.not_finite hli.finite

end GaussianCarrier

/-! ### Shared single-collocation setup on `GaussianRKHS2D` -/

section SingleSampleSetup

/-- Single-block dimension profile `n 0 = 1`. -/
abbrev oneDimBlock : Fin 1 → ℕ := fun _ ↦ 1

/-- Interior collocation point `(1/2, 1/2) ∈ (0, 1)²`. -/
def collocPt0 : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 / 2 : ℝ), 1 / 2]

/-- Definitional unfolding of `collocPt0`. -/
theorem collocPt0_def : collocPt0 = !₂[(1 / 2 : ℝ), 1 / 2] := by rfl

/-- Single point-evaluation operator family `ϕ₀ = δ_{(1/2, 1/2)}` on `GaussianRKHS2D`. -/
def gaussPhi1 : ∀ i : Fin 1, Fin (oneDimBlock i) → StrongDual ℝ GaussianRKHS2D :=
  fun _ _ ↦ RKHS.eval GaussianRKHS2D collocPt0

/-- Definitional unfolding of `gaussPhi1`. -/
theorem gaussPhi1_def (i : Fin 1) (j : Fin (oneDimBlock i)) :
    gaussPhi1 i j = RKHS.eval GaussianRKHS2D collocPt0 := by rfl

/-- Operator-norm bound `‖RKHS.eval GaussianRKHS2D x‖ ≤ 1` for every point `x`. -/
theorem norm_eval_gaussianRKHS2D_le_one (x : EuclideanSpace ℝ (Fin 2)) :
    ‖RKHS.eval GaussianRKHS2D x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  have h := isScalarIdKernel_gaussianRKHS2D.norm_apply_le u x
  simpa [RKHS.eval_apply, gaussianKernel2D_self] using h

/-- `gaussPhi1` satisfies `BoundedDualOps` with `L = 1`. -/
theorem boundedDualOps_gaussPhi1 : BoundedDualOps gaussPhi1 1 := by
  rw [boundedDualOps_iff]
  refine ⟨zero_lt_one, fun i ↦ ?_⟩
  fin_cases i
  rw [dualVecNorm_def, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  exact norm_eval_gaussianRKHS2D_le_one collocPt0

/-- Embed a real scalar into the `1 × 1` latent space `LatentSpace oneDimBlock`. -/
def mkLatent1 (t : ℝ) : LatentSpace oneDimBlock :=
  WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ t

@[simp, grind =]
theorem mkLatent1_apply (t : ℝ) (i : Fin 1) (j : Fin (oneDimBlock i)) :
    mkLatent1 t i j = t := by
  fin_cases i; fin_cases j; rfl

private lemma mkLatent1_smul (t : ℝ) : t • mkLatent1 1 = mkLatent1 t := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma norm_euclid1_sq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma norm_sub_latent1_sq (z w : LatentSpace oneDimBlock) :
    ‖z - w‖ ^ 2 = (z 0 0 - w 0 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply, norm_euclid1_sq, PiLp.sub_apply]

/-- Compact convex interval constraint `X₀ = [-1, 1]` inside `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalBox : ∀ i : Fin 1, Set (EuclideanSpace ℝ (Fin (oneDimBlock i))) :=
  fun _ ↦ {v | v 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `unitIntervalBox`. -/
theorem unitIntervalBox_def (i : Fin 1) :
    unitIntervalBox i =
      {v : EuclideanSpace ℝ (Fin (oneDimBlock i)) | v 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

/-- Membership characterization for `Optimization.productSet unitIntervalBox`. -/
theorem mem_productSet_unitIntervalBox_iff {z : LatentSpace oneDimBlock} :
    z ∈ Optimization.productSet unitIntervalBox ↔ z 0 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Optimization.mem_productSet_iff]
  constructor
  · intro h; exact h 0
  · intro h i; fin_cases i; exact h

/-- Convexity of `unitIntervalBox`. -/
theorem convex_unitIntervalBox : ∀ i : Fin 1, Convex ℝ (unitIntervalBox i) := by
  intro i x hx y hy a b ha hb hab
  fin_cases i
  exact convex_Icc (-1 : ℝ) 1 hx hy ha hb hab

/-- Compactness of `unitIntervalBox`. -/
theorem isCompact_unitIntervalBox : ∀ i : Fin 1, IsCompact (unitIntervalBox i) := by
  intro i
  rw [Subsingleton.elim i 0]
  let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ ↦ t
  have he_cont : Continuous e :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_id)
  have heq : unitIntervalBox 0 = e '' Set.Icc (-1 : ℝ) 1 := by
    ext v
    constructor
    · intro hv
      refine ⟨v 0, hv, ?_⟩
      ext j; fin_cases j; rfl
    · rintro ⟨t, ht, rfl⟩
      exact ht
  rw [heq]
  exact isCompact_Icc.image he_cont

/-- Nonemptiness of `unitIntervalBox`. -/
theorem nonempty_unitIntervalBox : ∀ i : Fin 1, (unitIntervalBox i).Nonempty :=
  fun _ ↦ ⟨0, by simp [unitIntervalBox]⟩

/-- Standing condition `0 ∈ Optimization.productSet unitIntervalBox` (hence also `y = 0 ∈
Optimization.productSet`). -/
theorem zero_mem_productSet_unitIntervalBox :
    (0 : LatentSpace oneDimBlock) ∈ Optimization.productSet unitIntervalBox := by
  rw [mem_productSet_unitIntervalBox_iff]
  norm_num

private instance instUniqueFlatIdxUniv1 : Unique (FlatIdx oneDimBlock Finset.univ) where
  default := ⟨⟨0, Finset.mem_univ 0⟩, 0⟩
  uniq := by
    rintro ⟨⟨i, _⟩, j⟩
    fin_cases i
    fin_cases j
    rfl

/-- Exact scalar formula for `reducedFullObj` on `(GaussianRKHS2D, gaussPhi1)` with `lam = beta = 1`
and `y = 0`. -/
theorem reducedFullObj_gaussPhi1_eq
    (f : ∀ i : Fin 1, EuclideanSpace ℝ (Fin (oneDimBlock i)) → ℝ)
    (z : LatentSpace oneDimBlock) :
    reducedFullObj gaussPhi1 f 0 1 1 z =
      (1 / 4 : ℝ) * (z 0 0) ^ 2 + (1 / 2 : ℝ) * (f 0 (z 0)) ^ 2 := by
  rw [reducedFullObj_def]
  set A : Matrix (FlatIdx oneDimBlock Finset.univ) (FlatIdx oneDimBlock Finset.univ) ℝ :=
    gramMatrix gaussPhi1 Finset.univ + ((1 : ℝ) * ((1 : ℕ) : ℝ) / 1) • 1
  let B : Matrix (FlatIdx oneDimBlock Finset.univ) (FlatIdx oneDimBlock Finset.univ) ℝ :=
    Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  let p₀ : FlatIdx oneDimBlock Finset.univ := default
  have hp₀ : A p₀ p₀ = 2 := by
    simp only [A, p₀, default, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      gramMatrix_apply, gaussPhi1]
    rw [RKHS.eval_apply, covOp_eval_apply isScalarIdKernel_gaussianRKHS2D, gaussianKernel2D_self]
    norm_num
  have hAB : A * B = 1 := by
    ext p q
    rw [Subsingleton.elim p p₀, Subsingleton.elim q p₀, Matrix.mul_apply, Fintype.sum_unique,
      Subsingleton.elim (default : FlatIdx oneDimBlock Finset.univ) p₀, hp₀]
    simp [B]
  have hA_inv : A⁻¹ = B := by
    have hpos : (0 : ℝ) < (1 : ℝ) * ((1 : ℕ) : ℝ) / 1 := by norm_num
    let : Invertible A := (gramMatrix_add_smul_posDef gaussPhi1 Finset.univ hpos).isUnit.invertible
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * B) := by rw [hAB]
      _ = (A⁻¹ * A) * B := (Matrix.mul_assoc _ _ _).symm
      _ = B := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
  rw [hA_inv, Fin.sum_univ_one]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, B, Matrix.of_apply,
    toFlatVec_apply, restrictBox_apply, Pi.zero_apply, sub_zero]
  have hd : (default : FlatIdx oneDimBlock Finset.univ) = ⟨⟨0, Finset.mem_univ 0⟩, 0⟩ := rfl
  rw [hd]
  ring

private def coord0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap

private lemma coord0CLM_apply (v : EuclideanSpace ℝ (Fin 1)) : coord0CLM v = v 0 := rfl

private lemma hasGradientAt_euclid1_of_hasDerivAt {g : ℝ → ℝ} {g' : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hd : HasDerivAt g g' (x 0)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ g (v 0))
      (WithLp.toLp 2 fun _ ↦ g') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt (g ∘ coord0CLM) (g' • coord0CLM) x :=
    HasDerivAt.comp_hasFDerivAt x hd coord0CLM.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, smul_apply,
    coord0CLM_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_one]
  simp [RCLike.inner_apply, mul_comm]

end SingleSampleSetup

/-! ### Counterexample 1: Corollary 3.9 fails when `0 < γ ≤ μ` -/

section CounterexampleNLPROXMP

/-- Smooth quadratic observation `f₀(z) = 2 - z² / 2` on `EuclideanSpace ℝ (Fin 1)`. -/
def ce1Obs : ∀ i : Fin 1, EuclideanSpace ℝ (Fin (oneDimBlock i)) → ℝ :=
  fun _ v ↦ 2 - (v 0) ^ 2 / 2

/-- Definitional unfolding of `ce1Obs`. -/
theorem ce1Obs_def (i : Fin 1) (v : EuclideanSpace ℝ (Fin (oneDimBlock i))) :
    ce1Obs i v = 2 - (v 0) ^ 2 / 2 := by rfl

/-- `ce1Obs` satisfies `RegularObservations` on `unitIntervalBox` with sharp constants
`U_f = 2` and `H_f = 1` (`μ = 2`). -/
theorem regularObservations_ce1Obs : RegularObservations ce1Obs 0 unitIntervalBox 2 1 := by
  rw [regularObservations_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i
    rw [Subsingleton.elim i 0]
    have hfun : ce1Obs 0 = fun v ↦ 2 - (coord0CLM v) ^ 2 / 2 := rfl
    rw [hfun]
    exact contDiff_const.sub ((coord0CLM.contDiff.pow 2).div_const 2)
  · intro i x hx
    fin_cases i
    rcases hx with ⟨hx1, hx2⟩
    simp only [ce1Obs, Pi.zero_apply, sub_zero]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x 0)]
  · intro i x _ w _
    fin_cases i
    have hd : HasDerivAt (fun t : ℝ ↦ 2 - t ^ 2 / 2) (-(x 0)) (x 0) := by
      convert (hasDerivAt_const (x 0) (2 : ℝ)).sub ((hasDerivAt_pow 2 (x 0)).div_const 2) using 1
      ring
    have hgrad := (hasGradientAt_euclid1_of_hasDerivAt (x := x) hd).gradient
    change |ce1Obs 0 w - ce1Obs 0 x -
        ⟪gradient (fun v : EuclideanSpace ℝ (Fin 1) ↦ 2 - (v 0) ^ 2 / 2) x, w - x⟫_ℝ| ≤
      (1 / 2 : ℝ) * ‖w - x‖ ^ 2
    rw [hgrad, PiLp.inner_apply, Fin.sum_univ_one, norm_euclid1_sq]
    simp only [ce1Obs, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have hid :
        2 - w 0 ^ 2 / 2 - (2 - x 0 ^ 2 / 2) - (w 0 - x 0) * -x 0 =
          -((1 / 2 : ℝ) * (w 0 - x 0) ^ 2) := by ring
    rw [hid, abs_neg, abs_of_nonneg (by positivity)]

/-- Global closed-form formula for `relaxedMoreauEnv` of `ce1Obs` at `lam = beta = gamma = 1`:
`φ₁(zBar) = 15 / 8 + (zBar 0 0)² / 2 - |zBar 0 0|`. -/
theorem relaxedMoreauEnv_ce1Obs_eq (zBar : LatentSpace oneDimBlock) :
    relaxedMoreauEnv gaussPhi1 ce1Obs 0 unitIntervalBox 1 1 1 zBar =
      15 / 8 + (1 / 2 : ℝ) * (zBar 0 0) ^ 2 - |zBar 0 0| := by
  have hcont : ∀ i : Fin 1, ContinuousOn (ce1Obs i) (unitIntervalBox i) := fun i ↦
    ((regularObservations_iff.mp regularObservations_ce1Obs).2.2.1 i).continuous.continuousOn
  rw [relaxedMoreauEnv_eq_sInf_reducedFullObj (by decide) gaussPhi1 ce1Obs 0 zero_lt_one
    zero_lt_one 1 isCompact_unitIntervalBox nonempty_unitIntervalBox hcont zBar]
  set b := zBar 0 0
  have hval : ∀ z : LatentSpace oneDimBlock,
      reducedFullObj gaussPhi1 ce1Obs 0 1 1 z + (1 / 2 : ℝ) * ‖z - zBar‖ ^ 2 =
        15 / 8 + (1 / 2 : ℝ) * b ^ 2 + (1 / 8 : ℝ) * ((z 0 0) ^ 2 - 1) ^ 2 - z 0 0 * b := by
    intro z
    rw [reducedFullObj_gaussPhi1_eq, norm_sub_latent1_sq]
    simp only [ce1Obs]
    ring
  have hlb : ∀ z ∈ Optimization.productSet unitIntervalBox,
      15 / 8 + (1 / 2 : ℝ) * b ^ 2 - |b| ≤
        reducedFullObj gaussPhi1 ce1Obs 0 1 1 z + (1 / 2 : ℝ) * ‖z - zBar‖ ^ 2 := by
    intro z hz
    rw [hval z]
    rcases mem_productSet_unitIntervalBox_iff.mp hz with ⟨hz1, hz2⟩
    have hz_abs : |z 0 0| ≤ 1 := abs_le.mpr ⟨hz1, hz2⟩
    have hprod : z 0 0 * b ≤ |b| := by
      calc z 0 0 * b ≤ |z 0 0 * b| := le_abs_self _
        _ = |z 0 0| * |b| := abs_mul _ _
        _ ≤ 1 * |b| := mul_le_mul_of_nonneg_right hz_abs (abs_nonneg b)
        _ = |b| := one_mul _
    nlinarith [sq_nonneg ((z 0 0) ^ 2 - 1)]
  refine le_antisymm ?_ ?_
  · by_cases hb : 0 ≤ b
    · have hmem : mkLatent1 1 ∈ Optimization.productSet unitIntervalBox := by
        rw [mem_productSet_unitIntervalBox_iff]; simp
      refine (csInf_le ⟨15 / 8 + (1 / 2 : ℝ) * b ^ 2 - |b|, ?_⟩
        (Set.mem_image_of_mem _ hmem)).trans ?_
      · rintro _ ⟨z, hz, rfl⟩; exact hlb z hz
      · dsimp only
        rw [hval (mkLatent1 1), mkLatent1_apply, abs_of_nonneg hb]
        linarith
    · push Not at hb
      have hmem : mkLatent1 (-1) ∈ Optimization.productSet unitIntervalBox := by
        rw [mem_productSet_unitIntervalBox_iff]; simp
      refine (csInf_le ⟨15 / 8 + (1 / 2 : ℝ) * b ^ 2 - |b|, ?_⟩
        (Set.mem_image_of_mem _ hmem)).trans ?_
      · rintro _ ⟨z, hz, rfl⟩; exact hlb z hz
      · dsimp only
        rw [hval (mkLatent1 (-1)), mkLatent1_apply, abs_of_neg hb]
        linarith
  · have hne : ((fun z ↦ reducedFullObj gaussPhi1 ce1Obs 0 1 1 z +
        (1 / 2 : ℝ) * ‖z - zBar‖ ^ 2) '' Optimization.productSet unitIntervalBox).Nonempty :=
      ⟨_, ⟨0, zero_mem_productSet_unitIntervalBox, rfl⟩⟩
    refine le_csInf hne ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hlb z hz

private lemma not_differentiableAt_abs_zero_real : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) (0 : ℝ) := by
  intro hd
  have hpos : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Set.Ioi (0 : ℝ)) (0 : ℝ) := by
    refine ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt).congr (fun x hx ↦ ?_) (by simp)
    exact abs_of_pos hx
  have hneg : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Set.Iio (0 : ℝ)) (0 : ℝ) := by
    refine (((hasDerivAt_id (0 : ℝ)).neg).hasDerivWithinAt).congr (fun x hx ↦ ?_) (by simp)
    exact abs_of_neg hx
  have h1 : deriv (abs : ℝ → ℝ) (0 : ℝ) = 1 :=
    (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hpos
  have h2 : deriv (abs : ℝ → ℝ) (0 : ℝ) = -1 :=
    (uniqueDiffWithinAt_Iio (0 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hneg
  linarith

/-- **Counterexample to un-repaired Moreau-envelope differentiability** (`0 < γ ≤ μ`):
on the infinite-dimensional scalar RKHS `GaussianRKHS2D`, all standing and local assumptions hold
with `lam = beta = gamma = 1` and `0 < gamma = 1 ≤ μ = 2`, yet `relaxedMoreauEnv` fails to be
differentiable at `0` (and hence is not globally differentiable). -/
theorem counterexample_nlproxmp_gamma_le_mu :
    ¬ FiniteDimensional ℝ GaussianRKHS2D ∧
      (0 : LatentSpace oneDimBlock) ∈ Optimization.productSet unitIntervalBox ∧
      BoundedDualOps gaussPhi1 1 ∧
      RegularObservations ce1Obs 0 unitIntervalBox 2 1 ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 2 * 1 ∧
      ¬ DifferentiableAt ℝ (relaxedMoreauEnv gaussPhi1 ce1Obs 0 unitIntervalBox 1 1 1) 0 ∧
      ¬ Differentiable ℝ (relaxedMoreauEnv gaussPhi1 ce1Obs 0 unitIntervalBox 1 1 1) := by
  have hnot_at :
      ¬ DifferentiableAt ℝ (relaxedMoreauEnv gaussPhi1 ce1Obs 0 unitIntervalBox 1 1 1) 0 := by
    intro hdiff
    have hlin : DifferentiableAt ℝ (fun t : ℝ ↦ t • mkLatent1 1) (0 : ℝ) :=
      (differentiableAt_id (x := (0 : ℝ))).smul_const (mkLatent1 1)
    have hcomp : DifferentiableAt ℝ
        (fun t : ℝ ↦ relaxedMoreauEnv gaussPhi1 ce1Obs 0 unitIntervalBox 1 1 1
          (t • mkLatent1 1)) (0 : ℝ) := by
      have h0 : (0 : ℝ) • mkLatent1 1 = 0 := zero_smul _ _
      exact (h0.symm ▸ hdiff).comp (0 : ℝ) hlin
    have hquad : DifferentiableAt ℝ (fun t : ℝ ↦ (15 / 8 : ℝ) + (1 / 2 : ℝ) * t ^ 2) (0 : ℝ) :=
      (differentiableAt_const _).add
        ((differentiableAt_const _).mul ((differentiableAt_id (x := (0 : ℝ))).pow 2))
    have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) (0 : ℝ) := by
      have hsub := hquad.sub hcomp
      refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      change |t| = (15 / 8 : ℝ) + (1 / 2 : ℝ) * t ^ 2 -
        relaxedMoreauEnv gaussPhi1 ce1Obs 0 unitIntervalBox 1 1 1 (t • mkLatent1 1)
      rw [mkLatent1_smul, relaxedMoreauEnv_ce1Obs_eq, mkLatent1_apply]
      ring
    exact not_differentiableAt_abs_zero_real habs
  exact ⟨not_finiteDimensional_gaussianRKHS2D, zero_mem_productSet_unitIntervalBox,
    boundedDualOps_gaussPhi1, regularObservations_ce1Obs, zero_lt_one, by norm_num, hnot_at,
    fun hd ↦ hnot_at (hd 0)⟩

end CounterexampleNLPROXMP

/-! ### Counterexample 2: Proposition 3.8 (and Theorem 3.10 Δ_hat origin) -/

section CounterexamplesHatRHS

/-- Smooth strictly convex observation `f₀(z) = (z + 2)² / 2 + 2` on `EuclideanSpace ℝ (Fin 1)`. -/
def ce2Obs : ∀ i : Fin 1, EuclideanSpace ℝ (Fin (oneDimBlock i)) → ℝ :=
  fun _ v ↦ (1 / 2 : ℝ) * (v 0 + 2) ^ 2 + 2

/-- Definitional unfolding of `ce2Obs`. -/
theorem ce2Obs_def (i : Fin 1) (v : EuclideanSpace ℝ (Fin (oneDimBlock i))) :
    ce2Obs i v = (1 / 2 : ℝ) * (v 0 + 2) ^ 2 + 2 := by rfl

/-- `ce2Obs` satisfies `RegularObservations` on `unitIntervalBox` with sharp positive constants
`U_f = 13 / 2` and `H_f = 1` (`μ = 13 / 2 > 0`). -/
theorem regularObservations_ce2Obs :
    RegularObservations ce2Obs 0 unitIntervalBox (13 / 2) 1 := by
  rw [regularObservations_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i
    rw [Subsingleton.elim i 0]
    have hfun : ce2Obs 0 = fun v ↦ (1 / 2 : ℝ) * (coord0CLM v + 2) ^ 2 + 2 := rfl
    rw [hfun]
    exact ((contDiff_const.mul ((coord0CLM.contDiff.add contDiff_const).pow 2)).add contDiff_const)
  · intro i x hx
    fin_cases i
    rcases hx with ⟨hx1, hx2⟩
    simp only [ce2Obs, Pi.zero_apply, sub_zero]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x 0 + 2)]
  · intro i x _ w _
    fin_cases i
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t + 2) ^ 2 + 2) (x 0 + 2) (x 0) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t + 2) 1 (x 0) := (hasDerivAt_id (x 0)).add_const 2
      have h2 := ((h1.pow 2).const_mul (1 / 2 : ℝ)).add_const (2 : ℝ)
      convert h2 using 1
      ring
    have hgrad := (hasGradientAt_euclid1_of_hasDerivAt (x := x) hd).gradient
    change |ce2Obs 0 w - ce2Obs 0 x -
        ⟪gradient (fun v : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (v 0 + 2) ^ 2 + 2) x,
          w - x⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖w - x‖ ^ 2
    rw [hgrad, PiLp.inner_apply, Fin.sum_univ_one, norm_euclid1_sq]
    simp only [ce2Obs, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have hid :
        ((1 / 2 : ℝ) * (w 0 + 2) ^ 2 + 2) - ((1 / 2 : ℝ) * (x 0 + 2) ^ 2 + 2) -
            (w 0 - x 0) * (x 0 + 2) =
          (1 / 2 : ℝ) * (w 0 - x 0) ^ 2 := by ring
    rw [hid, abs_of_nonneg (by positivity)]

/-- Initial iterate `z¹ = -3 / 4 ∈ [-1, 1]` used in the conditional-descent and convergence-rate
counterexamples. -/
def ce2Init : LatentSpace oneDimBlock := mkLatent1 (-3 / 4)

/-- Definitional unfolding of `ce2Init`. -/
theorem ce2Init_def : ce2Init = mkLatent1 (-3 / 4) := by rfl

/-- Feasibility `ce2Init ∈ Optimization.productSet unitIntervalBox`. -/
theorem ce2Init_mem : ce2Init ∈ Optimization.productSet unitIntervalBox := by
  rw [mem_productSet_unitIntervalBox_iff]
  simp [ce2Init]
  constructor <;> norm_num

private lemma reducedFullObj_ce2_lower (z : LatentSpace oneDimBlock)
    (hz : z ∈ Optimization.productSet unitIntervalBox) :
    reducedFullObj gaussPhi1 ce2Obs 0 1 1 (mkLatent1 (-1)) +
        2 * (z 0 0 + 1) ≤
      reducedFullObj gaussPhi1 ce2Obs 0 1 1 z := by
  rcases mem_productSet_unitIntervalBox_iff.mp hz with ⟨hz1, _⟩
  rw [reducedFullObj_gaussPhi1_eq, reducedFullObj_gaussPhi1_eq]
  simp only [ce2Obs, mkLatent1_apply]
  set t := z 0 0 + 1
  have ht : 0 ≤ t := by linarith
  have hrew : z 0 0 = t - 1 := by linarith
  rw [hrew]
  have hdiff :
      (1 / 4 : ℝ) * (t - 1) ^ 2 + (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (t - 1 + 2) ^ 2 + 2) ^ 2 -
          ((1 / 4 : ℝ) * (-1 : ℝ) ^ 2 +
            (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (-1 + 2 : ℝ) ^ 2 + 2) ^ 2 + 2 * t) =
        (1 / 8 : ℝ) * t ^ 4 + (1 / 2 : ℝ) * t ^ 3 + 2 * t ^ 2 := by ring
  nlinarith [sq_nonneg t, pow_nonneg ht 3, pow_nonneg ht 4]

private lemma reducedFullObj_ce2_at_neg_one :
    reducedFullObj gaussPhi1 ce2Obs 0 1 1 (mkLatent1 (-1)) = 27 / 8 := by
  rw [reducedFullObj_gaussPhi1_eq]
  simp only [ce2Obs, mkLatent1_apply]
  norm_num

private lemma relaxedProx_ce2_at_init :
    (relaxedProx gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7 ce2Init).2 = mkLatent1 (-1) := by
  have huniq := existsUnique_isMinOn_relaxedObj (by decide) gaussPhi1 zero_lt_one zero_lt_one
    (by norm_num : (13 / 2 : ℝ) * 1 < 7) convex_unitIntervalBox isCompact_unitIntervalBox
    nonempty_unitIntervalBox regularObservations_ce2Obs ce2Init
  have hm1_mem : mkLatent1 (-1) ∈ Optimization.productSet unitIntervalBox := by
    rw [mem_productSet_unitIntervalBox_iff]; simp
  have hmin_red : IsMinOn
      (fun z ↦ reducedFullObj gaussPhi1 ce2Obs 0 1 1 z + (7 / 2 : ℝ) * ‖z - ce2Init‖ ^ 2)
      (Optimization.productSet unitIntervalBox) (mkLatent1 (-1)) := by
    intro z hz
    change reducedFullObj gaussPhi1 ce2Obs 0 1 1 (mkLatent1 (-1)) +
        (7 / 2 : ℝ) * ‖mkLatent1 (-1) - ce2Init‖ ^ 2 ≤
      reducedFullObj gaussPhi1 ce2Obs 0 1 1 z + (7 / 2 : ℝ) * ‖z - ce2Init‖ ^ 2
    have hpsi := reducedFullObj_ce2_lower z hz
    rcases mem_productSet_unitIntervalBox_iff.mp hz with ⟨hz1, _⟩
    rw [norm_sub_latent1_sq, norm_sub_latent1_sq]
    simp only [ce2Init, mkLatent1_apply]
    set t := z 0 0 + 1
    have hrew : z 0 0 = t - 1 := by linarith
    rw [hrew]
    nlinarith [sq_nonneg t]
  have hmin_full := (isMinOn_relaxedObj_iff_reducedFullObj (by decide) zero_lt_one zero_lt_one 7
    ce2Init hm1_mem).mpr ⟨rfl, hmin_red⟩
  exact congrArg Prod.snd (relaxedProx_eq_of_unique huniq hm1_mem hmin_full)

private lemma relaxedMoreauEnv_ce2_ge (zBar : LatentSpace oneDimBlock) :
    (27 / 8 : ℝ) ≤ relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7 zBar := by
  have hcont : ∀ i : Fin 1, ContinuousOn (ce2Obs i) (unitIntervalBox i) := fun i ↦
    ((regularObservations_iff.mp regularObservations_ce2Obs).2.2.1 i).continuous.continuousOn
  have hred := relaxedMoreauEnv_eq_reducedFullObj (by decide) gaussPhi1 ce2Obs 0 zero_lt_one
    zero_lt_one 7 isCompact_unitIntervalBox nonempty_unitIntervalBox hcont zBar
  obtain ⟨u0, z0, hz0, hmin0⟩ := exists_isMinOn_relaxedObj (by decide) gaussPhi1 ce2Obs 0
    zero_lt_one zero_lt_one 7 zBar isCompact_unitIntervalBox nonempty_unitIntervalBox hcont
  have hzHat_mem : (relaxedProx gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7 zBar).2 ∈
      Optimization.productSet unitIntervalBox :=
    relaxedProx_snd_mem ⟨(u0, z0), ⟨Set.mem_univ _, hz0⟩, hmin0⟩
  have hpsi := reducedFullObj_ce2_lower _ hzHat_mem
  rcases mem_productSet_unitIntervalBox_iff.mp hzHat_mem with ⟨hz1, _⟩
  rw [hred.2]
  rw [reducedFullObj_ce2_at_neg_one] at hpsi
  have hprox_nn : 0 ≤ (7 / 2 : ℝ) *
      ‖(relaxedProx gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7 zBar).2 - zBar‖ ^ 2 := by positivity
  linarith

private lemma relaxedMoreauEnv_ce2_min :
    relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7 (mkLatent1 (-1)) = 27 / 8 ∧
      sInf (relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7 ''
        Optimization.productSet unitIntervalBox) = 27 / 8 := by
  have hcont : ∀ i : Fin 1, ContinuousOn (ce2Obs i) (unitIntervalBox i) := fun i ↦
    ((regularObservations_iff.mp regularObservations_ce2Obs).2.2.1 i).continuous.continuousOn
  have hm1_mem : mkLatent1 (-1) ∈ Optimization.productSet unitIntervalBox := by
    rw [mem_productSet_unitIntervalBox_iff]; simp
  have hm1_val :
      relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7 (mkLatent1 (-1)) = 27 / 8 := by
    refine le_antisymm ?_ (relaxedMoreauEnv_ce2_ge (mkLatent1 (-1)))
    rw [relaxedMoreauEnv_eq_sInf_reducedFullObj (by decide) gaussPhi1 ce2Obs 0 zero_lt_one
      zero_lt_one 7 isCompact_unitIntervalBox nonempty_unitIntervalBox hcont (mkLatent1 (-1))]
    refine (csInf_le ⟨27 / 8, ?_⟩ (Set.mem_image_of_mem _ hm1_mem)).trans ?_
    · rintro _ ⟨z, hz, rfl⟩
      have hpsi := reducedFullObj_ce2_lower z hz
      rcases mem_productSet_unitIntervalBox_iff.mp hz with ⟨hz1, _⟩
      rw [reducedFullObj_ce2_at_neg_one] at hpsi
      have hnn : 0 ≤ (7 / 2 : ℝ) * ‖z - mkLatent1 (-1)‖ ^ 2 := by positivity
      dsimp only
      linarith
    · simp [reducedFullObj_ce2_at_neg_one]
  refine ⟨hm1_val, le_antisymm ?_ ?_⟩
  · refine (csInf_le ⟨27 / 8, ?_⟩ (Set.mem_image_of_mem _ hm1_mem)).trans hm1_val.le
    rintro _ ⟨z, -, rfl⟩
    exact relaxedMoreauEnv_ce2_ge z
  · refine le_csInf ⟨_, ⟨mkLatent1 (-1), hm1_mem, rfl⟩⟩ ?_
    rintro _ ⟨z, -, rfl⟩
    exact relaxedMoreauEnv_ce2_ge z

private lemma isModelProxStable_fin1_any_eps {gamma eps : ℝ} (heps : 0 < eps) :
    IsModelProxStable (by decide : 0 < 1) (sampleObj gaussPhi1 ce2Obs 0 1 1)
      unitIntervalBox gamma 1 (by decide : 0 < 1) eps := by
  rw [isModelProxStable_def]
  intro zBar _
  rw [isModelProxStableAt_def]
  refine ⟨heps, ?_⟩
  have hzero :
      (fun p : ((Fin 1 → Fin 1) × (Fin 1 → Fin 1)) × Fin 1 ↦
        sampleObj gaussPhi1 ce2Obs 0 1 1
            (modelProx (sampleObj gaussPhi1 ce2Obs 0 1 1) unitIntervalBox gamma p.1.1 zBar).1
            (modelProx (sampleObj gaussPhi1 ce2Obs 0 1 1) unitIntervalBox gamma p.1.1 zBar).2
            (p.1.2 p.2) -
          sampleObj gaussPhi1 ce2Obs 0 1 1
            (modelProx (sampleObj gaussPhi1 ce2Obs 0 1 1) unitIntervalBox gamma
              (replaceEntry p.1.1 p.2 (p.1.2 p.2)) zBar).1
            (modelProx (sampleObj gaussPhi1 ce2Obs 0 1 1) unitIntervalBox gamma
              (replaceEntry p.1.1 p.2 (p.1.2 p.2)) zBar).2 (p.1.2 p.2)) =
      fun _ ↦ 0 := by
    ext p
    have hrep : replaceEntry p.1.1 p.2 (p.1.2 p.2) = p.1.1 :=
      funext fun j ↦ Subsingleton.elim _ _
    rw [hrep, sub_self]
  rw [hzero, integral_zero, abs_zero]
  exact heps.le

private lemma condExp_fin1_eq_eval
    (g : (Fin 1 → (Fin 1 → Fin 1)) → ℝ) (ω₀ : Fin 1 → (Fin 1 → Fin 1)) :
    (algBatchMeasure 1 1 1 (by decide))[g | histSigma 1 1 1 0] ω₀ = g ω₀ := by
  have hconst_fn : g = fun _ ↦ g ω₀ := funext fun ω ↦ congrArg g (Subsingleton.elim ω ω₀)
  rw [hconst_fn,
    condExp_const (by intro s _; exact s.toFinite.measurableSet) (g ω₀)]

/-- **Counterexample to un-repaired conditional descent**:
on `GaussianRKHS2D` with `N = M = K = 1`, `μ = 13 / 2 < ρ = 7 < γ₀ = 8`, and `eps₀ = 1 / 1000`,
`modelProx` is `eps₀`-stable (`IsModelProxStable`), yet replacing `φ_{1/ρ}(z^k)` on the right-hand
side of `pronlmid_conditional_descent` by `φ_{1/ρ}(zHat^k)` yields a false inequality. -/
theorem counterexample_pronlmid_hat_rhs :
    let hN : 0 < 1 := by decide
    let hM : 0 < 1 := by decide
    let γ_seq : ℕ → ℝ := fun _ ↦ 8
    let k0 : Fin 1 := ⟨0, by decide⟩
    ¬ FiniteDimensional ℝ GaussianRKHS2D ∧
      BoundedDualOps gaussPhi1 1 ∧
      RegularObservations ce2Obs 0 unitIntervalBox (13 / 2) 1 ∧
      ce2Init ∈ Optimization.productSet unitIntervalBox ∧
      (13 / 2 : ℝ) * 1 < γ_seq k0.1 ∧
      IsModelProxStable hN (sampleObj gaussPhi1 ce2Obs 0 1 1) unitIntervalBox (γ_seq k0.1) 1 hM
        (1 / 1000 : ℝ) ∧
      ¬ (∀ᵐ ω ∂(algBatchMeasure 1 1 1 hN),
          (7 * (7 - (13 / 2 : ℝ) * 1) / (2 * (γ_seq k0.1 - (13 / 2 : ℝ) * 1))) *
              ‖(relaxedProx gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7
                  (algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω k0.1)).2 -
                algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω k0.1‖ ^ 2 +
            (7 * (γ_seq k0.1 - 7) / (2 * (γ_seq k0.1 - (13 / 2 : ℝ) * 1))) *
              ((algBatchMeasure 1 1 1 hN)[fun ω' ↦
                  ‖algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω' (k0.1 + 1) -
                    algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω' k0.1‖ ^ 2 |
                histSigma 1 1 1 k0.1] ω) ≤
          relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7
              (relaxedProx gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7
                (algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω k0.1)).2 -
            ((algBatchMeasure 1 1 1 hN)[fun ω' ↦
                relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7
                  (algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω' (k0.1 + 1)) |
              histSigma 1 1 1 k0.1] ω) +
            7 * (1 / 1000 : ℝ) / (γ_seq k0.1 - (13 / 2 : ℝ) * 1)) := by
  intro hN hM γ_seq k0
  refine ⟨not_finiteDimensional_gaussianRKHS2D, boundedDualOps_gaussPhi1,
    regularObservations_ce2Obs, ce2Init_mem, by norm_num [γ_seq],
    isModelProxStable_fin1_any_eps (by norm_num), fun hae ↦ ?_⟩
  have : NeBot (ae (algBatchMeasure 1 1 1 hN)) :=
    ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  obtain ⟨ω₀, hω₀⟩ := hae.exists
  change _ ≤ _ at hω₀
  simp only [k0, Nat.zero_add, algZ_zero] at hω₀
  rw [condExp_fin1_eq_eval _ ω₀, condExp_fin1_eq_eval _ ω₀, relaxedProx_ce2_at_init,
    relaxedMoreauEnv_ce2_min.1, norm_sub_latent1_sq] at hω₀
  simp only [ce2Init, mkLatent1_apply, γ_seq] at hω₀
  have hge := relaxedMoreauEnv_ce2_ge (algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1
    (mkLatent1 (-3 / 4)) (fun _ ↦ 8) ω₀ 1)
  have hsq : 0 ≤ ‖algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 (mkLatent1 (-3 / 4)) (fun _ ↦ 8)
      ω₀ 1 - mkLatent1 (-3 / 4)‖ ^ 2 := sq_nonneg _
  linarith

/-- **Counterexample to un-repaired `exists_pronlmid_conditional_descent` even for fixed batch size
`1 ≤ M ≤ N`**: on `GaussianRKHS2D` with `N = 1`, `M = 1 ≤ N`, `K = 1`, and `ρ = 7 > μ = 13 / 2 > 0`,
no constant `C > 0` makes the un-repaired conditional descent inequality (with `φ_{1/ρ}(zHat^k)`)
hold for all step sizes `γ > ρ`. -/
theorem counterexample_exists_pronlmid_hat_rhs_fixed_batch :
    let hN : 0 < 1 := by decide
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (γ : ℝ), (13 / 2 : ℝ) * 1 < γ →
        let γ_seq : ℕ → ℝ := fun _ ↦ γ
        let k0 : Fin 1 := ⟨0, by decide⟩
        let eps_k := C / (((1 : ℕ) : ℝ) * min 1 (γ - (13 / 2 : ℝ) * 1))
        ∀ᵐ ω ∂(algBatchMeasure 1 1 1 hN),
          (7 * (7 - (13 / 2 : ℝ) * 1) / (2 * (γ - (13 / 2 : ℝ) * 1))) *
              ‖(relaxedProx gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7
                  (algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω k0.1)).2 -
                algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω k0.1‖ ^ 2 +
            (7 * (γ - 7) / (2 * (γ - (13 / 2 : ℝ) * 1))) *
              ((algBatchMeasure 1 1 1 hN)[fun ω' ↦
                  ‖algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω' (k0.1 + 1) -
                    algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω' k0.1‖ ^ 2 |
                histSigma 1 1 1 k0.1] ω) ≤
          relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7
              (relaxedProx gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7
                (algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω k0.1)).2 -
            ((algBatchMeasure 1 1 1 hN)[fun ω' ↦
                relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7
                  (algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω' (k0.1 + 1)) |
              histSigma 1 1 1 k0.1] ω) +
            7 * eps_k / (γ - (13 / 2 : ℝ) * 1) := by
  intro hN
  have hM : 0 < 1 := by decide
  rintro ⟨C, hC, hforall⟩
  let γ : ℝ := max 128 (13 / 2 + 512 * C + 8)
  have hγ_ge_128 : (128 : ℝ) ≤ γ := le_max_left _ _
  have hγ_ge_C : 13 / 2 + 512 * C + 8 ≤ γ := le_max_right _ _
  have hγ_mu : (13 / 2 : ℝ) * 1 < γ := by linarith
  have hae := hforall γ hγ_mu
  have : NeBot (ae (algBatchMeasure 1 1 1 hN)) :=
    ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  obtain ⟨ω₀, hω₀⟩ := hae.exists
  let γ_seq : ℕ → ℝ := fun _ ↦ γ
  let k0 : Fin 1 := ⟨0, by decide⟩
  let z₂ := algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω₀ 1
  have hcont : ∀ i : Fin 1, ContinuousOn (ce2Obs i) (unitIntervalBox i) := fun i ↦
    ((regularObservations_iff.mp regularObservations_ce2Obs).2.2.1 i).continuous.continuousOn
  have hz₂_mem : z₂ ∈ Optimization.productSet unitIntervalBox :=
    algZ_mem gaussPhi1 ce2Obs 0 zero_lt_one zero_lt_one hM isCompact_unitIntervalBox
      nonempty_unitIntervalBox hcont ce2Init_mem γ_seq ω₀ 1
  have hp_min := algPair_isMinOn gaussPhi1 ce2Obs 0 zero_lt_one zero_lt_one hM
    isCompact_unitIntervalBox nonempty_unitIntervalBox hcont ce2Init γ_seq ω₀ k0
  have htuple_eq_rel : ∀ u z,
      miniBatchTupleObj gaussPhi1 ce2Obs 0 1 1 (ω₀ k0) u z =
        relaxedObj gaussPhi1 ce2Obs 0 1 1 u z := by
    intro u z
    rw [miniBatchTupleObj_eq_avg_sampleObj gaussPhi1 ce2Obs 0 1 1 hM (ω₀ k0) u z,
      relaxedObj_eq_avg_sampleObj hN gaussPhi1 ce2Obs 0 1 1 u z]
    simp [Subsingleton.elim (ω₀ k0 0) 0]
  have hstep_le :
      relaxedObj gaussPhi1 ce2Obs 0 1 1
          (algU gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω₀ k0) z₂ +
        (γ / 2) * ‖z₂ - ce2Init‖ ^ 2 ≤
      relaxedObj gaussPhi1 ce2Obs 0 1 1
          (representerMap gaussPhi1 Finset.univ 1 1 ce2Init) ce2Init +
        (γ / 2) * ‖ce2Init - ce2Init‖ ^ 2 := by
    have hm := hp_min (Set.mk_mem_prod
      (Set.mem_univ (representerMap gaussPhi1 Finset.univ 1 1 ce2Init)) ce2Init_mem)
    change miniBatchTupleObj gaussPhi1 ce2Obs 0 1 1 (ω₀ k0)
          (algU gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω₀ k0)
          (algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω₀ (k0.1 + 1)) +
        (γ_seq k0.1 / 2) *
          ‖algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω₀ (k0.1 + 1) -
            algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω₀ k0.1‖ ^ 2 ≤
      miniBatchTupleObj gaussPhi1 ce2Obs 0 1 1 (ω₀ k0)
          (representerMap gaussPhi1 Finset.univ 1 1 ce2Init) ce2Init +
        (γ_seq k0.1 / 2) *
          ‖ce2Init - algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω₀ k0.1‖ ^ 2 at hm
    rw [htuple_eq_rel, htuple_eq_rel] at hm
    simpa only [k0, Nat.zero_add, algZ_zero] using hm
  rw [relaxedObj_eq_reducedFullObj_add hN gaussPhi1 ce2Obs 0 zero_lt_one zero_lt_one
      (algU gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω₀ k0) z₂,
    relaxedObj_eq_reducedFullObj_add hN gaussPhi1 ce2Obs 0 zero_lt_one zero_lt_one
      (representerMap gaussPhi1 Finset.univ 1 1 ce2Init) ce2Init] at hstep_le
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, map_zero] at hstep_le
  have hexcess1 : 0 ≤ (1 / 2 : ℝ) *
      ‖algU gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω₀ k0 -
        representerMap gaussPhi1 Finset.univ 1 1 z₂‖ ^ 2 := by positivity
  have hexcess2 : 0 ≤ ((1 : ℝ) / (2 * ((1 : ℕ) : ℝ))) *
      ‖samplingOp gaussPhi1 Finset.univ
        (algU gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init γ_seq ω₀ k0 -
          representerMap gaussPhi1 Finset.univ 1 1 z₂)‖ ^ 2 := by positivity
  have hpsi_z2 : (27 / 8 : ℝ) ≤ reducedFullObj gaussPhi1 ce2Obs 0 1 1 z₂ := by
    have h := reducedFullObj_ce2_lower z₂ hz₂_mem
    rcases mem_productSet_unitIntervalBox_iff.mp hz₂_mem with ⟨hz1, _⟩
    rw [reducedFullObj_ce2_at_neg_one] at h
    linarith
  have hpsi_init : reducedFullObj gaussPhi1 ce2Obs 0 1 1 ce2Init ≤ 27 / 8 + 1 := by
    rw [reducedFullObj_gaussPhi1_eq]
    simp only [ce2Init, ce2Obs, mkLatent1_apply]
    norm_num
  have hdist_sq : (z₂ 0 0 - (-3 / 4 : ℝ)) ^ 2 ≤ 1 / 64 := by
    have hnorm_le : (γ / 2) * ‖z₂ - ce2Init‖ ^ 2 ≤ 1 := by linarith
    have h128 : (128 / 2 : ℝ) * ‖z₂ - ce2Init‖ ^ 2 ≤ (γ / 2) * ‖z₂ - ce2Init‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    rw [norm_sub_latent1_sq] at h128 hnorm_le
    simp only [ce2Init, mkLatent1_apply] at h128 hnorm_le
    linarith
  have hz₂_ge : (-7 / 8 : ℝ) ≤ z₂ 0 0 := by
    have habs : |z₂ 0 0 + 3 / 4| ≤ 1 / 8 := by
      rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8), ← sq_le_sq]
      linarith
    linarith [(abs_le.mp habs).1]
  have hmoreau_z₂ :
      (27 / 8 : ℝ) + 7 / 512 ≤
        relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7 z₂ := by
    rw [relaxedMoreauEnv_eq_sInf_reducedFullObj hN gaussPhi1 ce2Obs 0 zero_lt_one zero_lt_one
      7 isCompact_unitIntervalBox nonempty_unitIntervalBox hcont z₂]
    refine le_csInf ⟨_, ⟨0, zero_mem_productSet_unitIntervalBox, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    have hpsi := reducedFullObj_ce2_lower z hz
    rcases mem_productSet_unitIntervalBox_iff.mp hz with ⟨hz1, _⟩
    rw [reducedFullObj_ce2_at_neg_one] at hpsi
    rw [norm_sub_latent1_sq]
    by_cases hcase : z 0 0 ≤ -15 / 16
    · have hsub : z 0 0 - z₂ 0 0 ≤ -1 / 16 := by linarith
      have hsq : (1 / 256 : ℝ) ≤ (z 0 0 - z₂ 0 0) ^ 2 := by nlinarith
      nlinarith
    · push Not at hcase
      have hsq : 0 ≤ (z 0 0 - z₂ 0 0) ^ 2 := sq_nonneg _
      linarith
  change _ ≤ _ at hω₀
  simp only [Nat.zero_add, algZ_zero] at hω₀
  rw [condExp_fin1_eq_eval _ ω₀, condExp_fin1_eq_eval _ ω₀,
    relaxedProx_ce2_at_init, relaxedMoreauEnv_ce2_min.1, norm_sub_latent1_sq] at hω₀
  simp only [ce2Init, mkLatent1_apply] at hω₀
  have hmin1 : min (1 : ℝ) (γ - (13 / 2 : ℝ) * 1) = 1 := min_eq_left (by linarith)
  rw [hmin1] at hω₀
  have hlhs_nn :
      0 ≤ (7 * (7 - (13 / 2 : ℝ) * 1) / (2 * (γ - (13 / 2 : ℝ) * 1))) *
            (-1 - (-3 / 4 : ℝ)) ^ 2 +
          (7 * (γ - 7) / (2 * (γ - (13 / 2 : ℝ) * 1))) *
            ‖z₂ - mkLatent1 (-3 / 4)‖ ^ 2 := by
    have h1 : 0 ≤ γ - (13 / 2 : ℝ) * 1 := by linarith
    have h2 : 0 ≤ γ - 7 := by linarith
    positivity
  have hgm_pos : 0 < γ - 13 / 2 := by linarith
  have hdiv_le :
      7 * (C / (((1 : ℕ) : ℝ) * 1)) / (γ - (13 / 2 : ℝ) * 1) < 7 / 512 := by
    simp only [Nat.cast_one, mul_one]
    rw [div_lt_div_iff₀ hgm_pos (by norm_num : (0 : ℝ) < 512)]
    linarith
  have hz₂_def :
      algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 (mkLatent1 (-3 / 4)) (fun _ ↦ γ) ω₀ 1 = z₂ := rfl
  rw [hz₂_def] at hω₀
  linarith

/-- **Counterexample to un-repaired main convergence theorem**:
on the infinite-dimensional scalar RKHS `GaussianRKHS2D`, all standing and local hypotheses of
`exists_convergence_rate_algZ` hold with positive `μ = (13 / 2) * 1 > 0`, yet replacing `z₁` by
`(relaxedProx ... z₁).2` in `Δ = φ_{1/ρ}(zHat^1) - min_X φ_{1/ρ}` makes the `O(1/K + 1/M)` bound
false. -/
theorem counterexample_nlmt_hat_delta :
    let hN : 0 < 1 := by decide
    ¬ FiniteDimensional ℝ GaussianRKHS2D ∧
      (0 : LatentSpace oneDimBlock) ∈ Optimization.productSet unitIntervalBox ∧
      BoundedDualOps gaussPhi1 1 ∧
      RegularObservations ce2Obs 0 unitIntervalBox (13 / 2) 1 ∧
      0 < (13 / 2 : ℝ) * 1 ∧
      ¬ (∃ C : ℝ, 0 < C ∧
          ∀ {M K : ℕ}, 0 < M → ∀ (hK : 0 < K) {rho gamma : ℝ},
            (13 / 2 : ℝ) * 1 < rho → rho < gamma →
            ∀ {z₁ : LatentSpace oneDimBlock}, z₁ ∈ Optimization.productSet unitIntervalBox →
              let minVal := sInf (relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 rho ''
                Optimization.productSet unitIntervalBox)
              let Δ_hat := relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 rho
                (relaxedProx gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 rho z₁).2 - minVal
              ∫ p : (Fin K → (Fin M → Fin 1)) × Fin K,
                  ‖gradient (relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 rho)
                    (algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 z₁ (fun _ ↦ gamma)
                      p.1 p.2.1)‖ ^ 2
                  ∂(algMeasure 1 M K hN hK) ≤
                2 * rho * (gamma - (13 / 2 : ℝ) * 1) * Δ_hat /
                    ((rho - (13 / 2 : ℝ) * 1) * (K : ℝ)) +
                  C * rho ^ 2 /
                    ((M : ℝ) * (rho - (13 / 2 : ℝ) * 1) * min 1 (gamma - (13 / 2 : ℝ) * 1))) := by
  intro hN
  refine ⟨not_finiteDimensional_gaussianRKHS2D, zero_mem_productSet_unitIntervalBox,
    boundedDualOps_gaussPhi1, regularObservations_ce2Obs, by norm_num, ?_⟩
  rintro ⟨C, hC, hmain⟩
  let M : ℕ := Nat.ceil (1600 * C) + 1
  have hM : 0 < M := Nat.succ_pos _
  have hK : 0 < 1 := by decide
  have hb := hmain (M := M) (K := 1) hM hK (rho := 7) (gamma := 8)
    (by norm_num) (by norm_num) ce2Init_mem
  dsimp only at hb
  have hgrad_norm :
      ‖gradient (relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7) ce2Init‖ ^ 2 =
        49 / 16 := by
    rw [gradient_relaxedMoreauEnv_eq hN gaussPhi1 zero_lt_one zero_lt_one (by norm_num)
      convex_unitIntervalBox isCompact_unitIntervalBox nonempty_unitIntervalBox
      regularObservations_ce2Obs ce2Init, relaxedProx_ce2_at_init, norm_smul,
      Real.norm_of_nonneg (by norm_num), mul_pow, norm_sub_latent1_sq]
    simp only [ce2Init, mkLatent1_apply]
    norm_num
  have hint_lhs :
      ∫ p : (Fin 1 → (Fin M → Fin 1)) × Fin 1,
          ‖gradient (relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7)
            (algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init (fun _ ↦ 8) p.1 p.2.1)‖ ^ 2
          ∂(algMeasure 1 M 1 hN hK) = 49 / 16 := by
    have hcon :
        (fun p : (Fin 1 → (Fin M → Fin 1)) × Fin 1 ↦
          ‖gradient (relaxedMoreauEnv gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 7)
            (algZ gaussPhi1 ce2Obs 0 unitIntervalBox 1 1 ce2Init (fun _ ↦ 8) p.1 p.2.1)‖ ^ 2) =
        fun _ ↦ (49 / 16 : ℝ) := by
      ext p
      have hp2 : p.2.1 = 0 := by omega
      rw [hp2, algZ_zero, hgrad_norm]
    rw [hcon, integral_const, probReal_univ, one_smul]
  rw [hint_lhs, relaxedProx_ce2_at_init, relaxedMoreauEnv_ce2_min.1,
    relaxedMoreauEnv_ce2_min.2] at hb
  have hmin1 : min (1 : ℝ) (8 - (13 / 2 : ℝ) * 1) = 1 := min_eq_left (by norm_num)
  rw [hmin1] at hb
  have hM_ge : 1600 * C + 1 ≤ (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith [Nat.le_ceil (1600 * C)]
  have hM_pos : (0 : ℝ) < M := by positivity
  have hrhs_eq :
      2 * 7 * (8 - (13 / 2 : ℝ) * 1) * ((27 / 8 : ℝ) - 27 / 8) /
          ((7 - (13 / 2 : ℝ) * 1) * ((1 : ℕ) : ℝ)) +
        C * 7 ^ 2 / ((M : ℝ) * (7 - (13 / 2 : ℝ) * 1) * 1) =
      98 * C / (M : ℝ) := by
    field_simp [hM_pos.ne']
    ring
  rw [hrhs_eq] at hb
  have hmul := mul_le_mul_of_nonneg_right hb hM_pos.le
  rw [div_mul_cancel₀ _ hM_pos.ne'] at hmul
  linarith

end CounterexamplesHatRHS

/-! ### Multi-sample nonlinear cubic PDE collocation witness -/

section CubicCollocationWitness

/-- Two-sample scalar dimension profile `n 0 = n 1 = 1`. -/
abbrev twoDimBlocks : Fin 2 → ℕ := fun _ ↦ 1

/-- Two distinct interior collocation points `(1/3, 1/3)` and `(2/3, 2/3)` in `(0, 1)²`. -/
def collocPts2 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[(1 / 3 : ℝ), 1 / 3], !₂[(2 / 3 : ℝ), 2 / 3]]

/-- Definitional unfolding of `collocPts2`. -/
theorem collocPts2_def :
    collocPts2 = ![!₂[(1 / 3 : ℝ), 1 / 3], !₂[(2 / 3 : ℝ), 2 / 3]] := by rfl

/-- Point-evaluation operator family at `collocPts2` on `GaussianRKHS2D`. -/
def gaussPhi2 : ∀ i : Fin 2, Fin (twoDimBlocks i) → StrongDual ℝ GaussianRKHS2D :=
  fun i _ ↦ RKHS.eval GaussianRKHS2D (collocPts2 i)

/-- Definitional unfolding of `gaussPhi2`. -/
theorem gaussPhi2_def (i : Fin 2) (j : Fin (twoDimBlocks i)) :
    gaussPhi2 i j = RKHS.eval GaussianRKHS2D (collocPts2 i) := by rfl

/-- Interval box constraints `[-1, 1]` on each of the two collocation coordinates. -/
def unitBox2 : ∀ i : Fin 2, Set (EuclideanSpace ℝ (Fin (twoDimBlocks i))) :=
  fun _ ↦ {v | v 0 ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `unitBox2`. -/
theorem unitBox2_def (i : Fin 2) :
    unitBox2 i = {v : EuclideanSpace ℝ (Fin (twoDimBlocks i)) | v 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  rfl

/-- Cubic nonlinear PDE reaction map `fᵢ(z) = z³`. -/
def cubicObs2 : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (twoDimBlocks i)) → ℝ :=
  fun _ v ↦ (v 0) ^ 3

/-- Definitional unfolding of `cubicObs2`. -/
theorem cubicObs2_def (i : Fin 2) (v : EuclideanSpace ℝ (Fin (twoDimBlocks i))) :
    cubicObs2 i v = (v 0) ^ 3 := by rfl

/-- `cubicObs2` satisfies `RegularObservations` on `unitBox2` with `U_f = 1` and `H_f = 6`. -/
theorem regularObservations_cubicObs2 : RegularObservations cubicObs2 0 unitBox2 1 6 := by
  rw [regularObservations_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro _
    exact (coord0CLM.contDiff.pow 3)
  · intro _ x hx
    rcases hx with ⟨hx1, hx2⟩
    simp only [cubicObs2, Pi.zero_apply, sub_zero]
    have habs : |x 0| ≤ 1 := abs_le.mpr ⟨hx1, hx2⟩
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) habs
  · intro _ x hx w hw
    rcases hx with ⟨hx1, hx2⟩
    rcases hw with ⟨hw1, hw2⟩
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * (x 0) ^ 2) (x 0) := by
      simpa using hasDerivAt_pow 3 (x 0)
    have hgrad := (hasGradientAt_euclid1_of_hasDerivAt (x := x) hd).gradient
    change |cubicObs2 0 w - cubicObs2 0 x -
        ⟪gradient (fun v : EuclideanSpace ℝ (Fin 1) ↦ (v 0) ^ 3) x, w - x⟫_ℝ| ≤
      (6 / 2 : ℝ) * ‖w - x‖ ^ 2
    rw [hgrad, PiLp.inner_apply, Fin.sum_univ_one, norm_euclid1_sq]
    simp only [cubicObs2, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have hfac :
        w 0 ^ 3 - x 0 ^ 3 - (w 0 - x 0) * (3 * x 0 ^ 2) =
          (w 0 + 2 * x 0) * (w 0 - x 0) ^ 2 := by ring
    rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg (w 0 - x 0))]
    have hbd : |w 0 + 2 * x 0| ≤ 3 := by
      rw [abs_le]
      constructor <;> linarith
    nlinarith [sq_nonneg (w 0 - x 0)]

/-- Non-stationary feasible initial iterate `z¹ = (1/2, -1/2) ∈ [-1, 1]²` for the cubic PDE
collocation witness. -/
def cubicInit2 : LatentSpace twoDimBlocks :=
  WithLp.toLp 2 ![WithLp.toLp 2 ![(1 / 2 : ℝ)], WithLp.toLp 2 ![(-1 / 2 : ℝ)]]

/-- Definitional unfolding of `cubicInit2`. -/
theorem cubicInit2_def :
    cubicInit2 =
      WithLp.toLp 2 ![WithLp.toLp 2 ![(1 / 2 : ℝ)], WithLp.toLp 2 ![(-1 / 2 : ℝ)]] := by rfl

private lemma cubicInit2_zero : cubicInit2 0 0 = 1 / 2 := rfl

private lemma cubicInit2_one : cubicInit2 1 0 = -1 / 2 := rfl

/-- Feasibility `cubicInit2 ∈ Optimization.productSet unitBox2`. -/
theorem cubicInit2_mem : cubicInit2 ∈ Optimization.productSet unitBox2 := by
  rw [Optimization.mem_productSet_iff]
  intro i
  fin_cases i
  · change cubicInit2 0 0 ∈ Set.Icc (-1 : ℝ) 1
    rw [cubicInit2_zero]
    norm_num
  · change cubicInit2 1 0 ∈ Set.Icc (-1 : ℝ) 1
    rw [cubicInit2_one]
    norm_num

private lemma convex_unitBox2 : ∀ i : Fin 2, Convex ℝ (unitBox2 i) :=
  fun _ _ hx _ hy _ _ ha hb hab ↦ convex_Icc (-1 : ℝ) 1 hx hy ha hb hab

private lemma isCompact_unitBox2 : ∀ i : Fin 2, IsCompact (unitBox2 i) :=
  fun _ ↦ isCompact_unitIntervalBox 0

private lemma nonempty_unitBox2 : ∀ i : Fin 2, (unitBox2 i).Nonempty :=
  fun _ ↦ ⟨0, by simp [unitBox2]⟩

private lemma zero_mem_productSet_unitBox2 :
    (0 : LatentSpace twoDimBlocks) ∈ Optimization.productSet unitBox2 :=
  fun _ ↦ by simp [unitBox2]

private lemma continuousOn_cubicObs2 : ∀ i : Fin 2, ContinuousOn (cubicObs2 i) (unitBox2 i) :=
  fun i ↦
    ((regularObservations_iff.mp regularObservations_cubicObs2).2.2.1 i).continuous.continuousOn

private lemma exists_min_cubic2 (zBar : LatentSpace twoDimBlocks) :
    ∃ p ∈ Set.univ ×ˢ Optimization.productSet unitBox2,
      IsMinOn
        (fun q ↦ relaxedObj gaussPhi2 cubicObs2 0 1 1 q.1 q.2 + (7 / 2 : ℝ) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet unitBox2) p := by
  obtain ⟨uHat, zHat, hzHat, hmin⟩ :=
    exists_isMinOn_relaxedObj (by decide) gaussPhi2 cubicObs2 0 zero_lt_one zero_lt_one 7 zBar
      isCompact_unitBox2 nonempty_unitBox2 continuousOn_cubicObs2
  exact ⟨(uHat, zHat), ⟨Set.mem_univ _, hzHat⟩, hmin⟩

private lemma sInf_relaxedMoreauEnv_cubicObs2_eq_zero :
    sInf (relaxedMoreauEnv gaussPhi2 cubicObs2 0 unitBox2 1 1 7 ''
      Optimization.productSet unitBox2) = 0 := by
  have hnonneg : ∀ z : LatentSpace twoDimBlocks,
      0 ≤ relaxedMoreauEnv gaussPhi2 cubicObs2 0 unitBox2 1 1 7 z := fun z ↦
    relaxedMoreauEnv_nonneg zero_le_one zero_le_one (by norm_num) (exists_min_cubic2 z)
  have hzero_le : relaxedMoreauEnv gaussPhi2 cubicObs2 0 unitBox2 1 1 7 0 ≤ 0 := by
    have hle := relaxedMoreauEnv_le (exists_min_cubic2 0) (0 : GaussianRKHS2D)
      zero_mem_productSet_unitBox2
    have hobj : relaxedObj gaussPhi2 cubicObs2 0 1 1 (0 : GaussianRKHS2D) 0 = 0 := by
      rw [relaxedObj_def]
      simp [cubicObs2]
    simpa [hobj] using hle
  refine le_antisymm ?_ ?_
  · refine (csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem _ zero_mem_productSet_unitBox2)).trans hzero_le
    rintro _ ⟨z, -, rfl⟩
    exact hnonneg z
  · refine le_csInf ⟨_, ⟨0, zero_mem_productSet_unitBox2, rfl⟩⟩ ?_
    rintro _ ⟨z, -, rfl⟩
    exact hnonneg z

private lemma relaxedMoreauEnv_cubicObs2_init_pos :
    0 < relaxedMoreauEnv gaussPhi2 cubicObs2 0 unitBox2 1 1 7 cubicInit2 := by
  by_contra hle
  push Not at hle
  have hex := exists_min_cubic2 cubicInit2
  rw [relaxedMoreauEnv_eq_eval hex] at hle
  set p := relaxedProx gaussPhi2 cubicObs2 0 unitBox2 1 1 7 cubicInit2
  have hobj_nn : 0 ≤ relaxedObj gaussPhi2 cubicObs2 0 1 1 p.1 p.2 :=
    relaxedObj_nonneg gaussPhi2 cubicObs2 0 zero_le_one zero_le_one p.1 p.2
  have hprox_nn : 0 ≤ (7 / 2 : ℝ) * ‖p.2 - cubicInit2‖ ^ 2 := by positivity
  have hprox_zero : ‖p.2 - cubicInit2‖ ^ 2 = 0 := by nlinarith
  have hp2 : p.2 = cubicInit2 :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hprox_zero))
  have hobj_le : relaxedObj gaussPhi2 cubicObs2 0 1 1 p.1 cubicInit2 ≤ 0 := by
    rw [← hp2]
    linarith
  rw [relaxedObj_def] at hobj_le
  have ht1 : 0 ≤ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 := by positivity
  have ht2 : 0 ≤ ((1 : ℝ) / (2 * ((2 : ℕ) : ℝ))) *
      ∑ i : Fin 2, ‖evalVec (gaussPhi2 i) p.1 - cubicInit2 i‖ ^ 2 := by positivity
  have hsum_val :
      (2 * ((2 : ℕ) : ℝ))⁻¹ *
          ∑ i : Fin 2, (cubicObs2 i (cubicInit2 i) - (0 : Fin 2 → ℝ) i) ^ 2 =
        1 / 128 := by
    rw [Fin.sum_univ_two]
    simp only [cubicObs2, Pi.zero_apply, sub_zero, cubicInit2_zero, cubicInit2_one]
    norm_num
  linarith

private lemma gradient_relaxedMoreauEnv_cubicObs2_init_ne_zero :
    gradient (relaxedMoreauEnv gaussPhi2 cubicObs2 0 unitBox2 1 1 7) cubicInit2 ≠ 0 := by
  intro hgrad
  have hgeq := gradient_relaxedMoreauEnv_eq (by decide) gaussPhi2 zero_lt_one zero_lt_one
    (by norm_num : (1 : ℝ) * 6 < 7) convex_unitBox2 isCompact_unitBox2 nonempty_unitBox2
    regularObservations_cubicObs2 cubicInit2
  rw [hgrad] at hgeq
  have hsub0 : cubicInit2 - (relaxedProx gaussPhi2 cubicObs2 0 unitBox2 1 1 7 cubicInit2).2 = 0 :=
    (smul_eq_zero.mp hgeq.symm).resolve_left (by norm_num)
  have hzHat : (relaxedProx gaussPhi2 cubicObs2 0 unitBox2 1 1 7 cubicInit2).2 = cubicInit2 :=
    (sub_eq_zero.mp hsub0).symm
  have hmin := (relaxedMoreauEnv_eq_reducedFullObj (by decide) gaussPhi2 cubicObs2 0 zero_lt_one
    zero_lt_one 7 isCompact_unitBox2 nonempty_unitBox2 continuousOn_cubicObs2 cubicInit2).1
  rw [hzHat] at hmin
  let t : ℝ := 999 / 1000
  let zt : LatentSpace twoDimBlocks := t • cubicInit2
  have hzt_mem : zt ∈ Optimization.productSet unitBox2 := by
    rw [Optimization.mem_productSet_iff]
    intro i
    fin_cases i
    · change t * cubicInit2 0 0 ∈ Set.Icc (-1 : ℝ) 1
      rw [cubicInit2_zero]
      dsimp [t]
      norm_num
    · change t * cubicInit2 1 0 ∈ Set.Icc (-1 : ℝ) 1
      rw [cubicInit2_one]
      dsimp [t]
      norm_num
  have hle :
      reducedFullObj gaussPhi2 cubicObs2 0 1 1 cubicInit2 +
          (7 / 2 : ℝ) * ‖cubicInit2 - cubicInit2‖ ^ 2 ≤
        reducedFullObj gaussPhi2 cubicObs2 0 1 1 zt + (7 / 2 : ℝ) * ‖zt - cubicInit2‖ ^ 2 :=
    hmin hzt_mem
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hle
  rw [reducedFullObj_def, reducedFullObj_def] at hle
  set A : Matrix (FlatIdx twoDimBlocks Finset.univ) (FlatIdx twoDimBlocks Finset.univ) ℝ :=
    gramMatrix gaussPhi2 Finset.univ + ((1 : ℝ) * ((2 : ℕ) : ℝ) / 1) • 1
  set v : FlatIdx twoDimBlocks Finset.univ → ℝ :=
    toFlatVec Finset.univ (restrictBox Finset.univ cubicInit2)
  have hvt : toFlatVec Finset.univ (restrictBox Finset.univ zt) = t • v := by
    simp only [zt, v, map_smul]
  have hA_psd : A.PosSemidef :=
    (gramMatrix_posSemidef gaussPhi2 Finset.univ).add (Matrix.PosSemidef.one.smul (by positivity))
  have hquad_nn : 0 ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
    simpa only [star_trivial] using hA_psd.inv.dotProduct_mulVec_nonneg v
  have hquad_le :
      (1 / 2 : ℝ) * ((t • v) ⬝ᵥ (A⁻¹ *ᵥ (t • v))) ≤ (1 / 2 : ℝ) * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have ht_sq : t ^ 2 ≤ 1 := by dsimp [t]; norm_num
    nlinarith [mul_le_mul_of_nonneg_right ht_sq hquad_nn]
  have hloss_init :
      (2 * ((2 : ℕ) : ℝ))⁻¹ *
          ∑ i : Fin 2, (cubicObs2 i (cubicInit2 i) - (0 : Fin 2 → ℝ) i) ^ 2 =
        1 / 128 := by
    rw [Fin.sum_univ_two]
    simp only [cubicObs2, Pi.zero_apply, sub_zero, cubicInit2_zero, cubicInit2_one]
    norm_num
  have hloss_zt :
      (2 * ((2 : ℕ) : ℝ))⁻¹ *
          ∑ i : Fin 2, (cubicObs2 i (zt i) - (0 : Fin 2 → ℝ) i) ^ 2 =
        t ^ 6 / 128 := by
    rw [Fin.sum_univ_two]
    simp only [cubicObs2, zt, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero,
      cubicInit2_zero, cubicInit2_one]
    ring
  have hprox_zt : (7 / 2 : ℝ) * ‖zt - cubicInit2‖ ^ 2 = (7 / 4 : ℝ) * (t - 1) ^ 2 := by
    have hdiff : zt - cubicInit2 = (t - 1) • cubicInit2 := by
      rw [sub_smul, one_smul]
    have hnorm_init : ‖cubicInit2‖ ^ 2 = 1 / 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, norm_euclid1_sq, norm_euclid1_sq,
        cubicInit2_zero, cubicInit2_one]
      norm_num
    rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_init]
    ring
  rw [hvt, hloss_init, hloss_zt, hprox_zt] at hle
  have hnum : t ^ 6 / 128 + (7 / 4 : ℝ) * (t - 1) ^ 2 < 1 / 128 := by
    dsimp [t]
    norm_num
  linarith

/-- **Non-degenerate intended-domain instantiation of `exists_output_stationarity_rate`**:
on the infinite-dimensional Gaussian RBF RKHS `GaussianRKHS2D` over `EuclideanSpace ℝ (Fin 2)` with
two distinct interior collocation points in `(0, 1)²`, cubic PDE nonlinearity `fᵢ(z) = z³`, and the
non-stationary feasible initial iterate `cubicInit2 = (1/2, -1/2)` (with strictly positive initial
Moreau gap `0 < Δ` and nonzero initial Moreau gradient), all hypotheses of the main theorem hold
jointly and yield the `O(1/K + 1/M)` KKT stationarity rate for every batch size `M > 0` and
iteration horizon `K > 0`. -/
theorem cubic_collocation_rkhs_witness :
    let hN : 0 < 2 := by decide
    ¬ FiniteDimensional ℝ GaussianRKHS2D ∧
      collocPts2 0 ≠ collocPts2 1 ∧
      BoundedDualOps gaussPhi2 1 ∧
      RegularObservations cubicObs2 0 unitBox2 1 6 ∧
      (0 : LatentSpace twoDimBlocks) ∈ Optimization.productSet unitBox2 ∧
      cubicInit2 ∈ Optimization.productSet unitBox2 ∧
      0 < relaxedMoreauEnv gaussPhi2 cubicObs2 0 unitBox2 1 1 7 cubicInit2 -
        sInf (relaxedMoreauEnv gaussPhi2 cubicObs2 0 unitBox2 1 1 7 ''
          Optimization.productSet unitBox2) ∧
      gradient (relaxedMoreauEnv gaussPhi2 cubicObs2 0 unitBox2 1 1 7) cubicInit2 ≠ 0 ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ {M K : ℕ}, 0 < M → ∀ (hK : 0 < K),
          let minVal := sInf (relaxedMoreauEnv gaussPhi2 cubicObs2 0 unitBox2 1 1 7 ''
            Optimization.productSet unitBox2)
          let Δ := relaxedMoreauEnv gaussPhi2 cubicObs2 0 unitBox2 1 1 7 cubicInit2 - minVal
          let bound := 2 * 7 * (8 - (1 : ℝ) * 6) * Δ / ((7 - (1 : ℝ) * 6) * (K : ℝ)) +
            C * 7 ^ 2 / ((M : ℝ) * (7 - (1 : ℝ) * 6) * min 1 (8 - (1 : ℝ) * 6))
          ∃ n_cone : ((Fin K → (Fin M → Fin 2)) × Fin K) → LatentSpace twoDimBlocks,
            (∀ p, n_cone p ∈ Optimization.normalCone (Optimization.productSet unitBox2)
              (algOutputZ gaussPhi2 cubicObs2 0 unitBox2 1 1 7 cubicInit2 (fun _ ↦ 8) p.1 p.2)) ∧
            ∫ p, ‖gradient (reducedFullObj gaussPhi2 cubicObs2 0 1 1)
                  (algOutputZ gaussPhi2 cubicObs2 0 unitBox2 1 1 7 cubicInit2 (fun _ ↦ 8)
                    p.1 p.2) +
                n_cone p‖ ^ 2
              ∂(algMeasure 2 M K hN hK) ≤ bound := by
  intro hN
  have hneq : collocPts2 0 ≠ collocPts2 1 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [collocPts2] at h0
    norm_num at h0
  have hbd : BoundedDualOps gaussPhi2 1 := by
    rw [boundedDualOps_iff]
    refine ⟨zero_lt_one, fun i ↦ ?_⟩
    rw [dualVecNorm_def, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
    exact norm_eval_gaussianRKHS2D_le_one (collocPts2 i)
  have hdiam : Metric.diam (Optimization.productSet unitBox2) ≤ 4 := by
    refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
    rw [dist_eq_norm]
    have hx0 := hx 0
    have hx1 := hx 1
    have hy0 := hy 0
    have hy1 := hy 1
    rcases hx0 with ⟨_, _⟩
    rcases hx1 with ⟨_, _⟩
    rcases hy0 with ⟨_, _⟩
    rcases hy1 with ⟨_, _⟩
    have hsq : ‖x - y‖ ^ 2 ≤ (4 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, norm_euclid1_sq, norm_euclid1_sq]
      simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg (x 0 0 - y 0 0), sq_nonneg (x 1 0 - y 1 0)]
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hlip : ∀ (i : Fin 2) {x w : EuclideanSpace ℝ (Fin (twoDimBlocks i))},
      x ∈ unitBox2 i → w ∈ unitBox2 i → |cubicObs2 i x - cubicObs2 i w| ≤ 3 * ‖x - w‖ := by
    intro i x w hx hw
    rcases hx with ⟨hx1, hx2⟩
    rcases hw with ⟨hw1, hw2⟩
    have hnw : ‖x - w‖ = |x 0 - w 0| := by
      have hsq : ‖x - w‖ ^ 2 = |x 0 - w 0| ^ 2 := by
        rw [norm_euclid1_sq, sq_abs]
        simp
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    rw [hnw]
    have hid : cubicObs2 i x - cubicObs2 i w =
        (x 0 - w 0) * ((x 0) ^ 2 + x 0 * w 0 + (w 0) ^ 2) := by
      simp only [cubicObs2]
      ring
    rw [hid, abs_mul]
    have hbd_sq : |(x 0) ^ 2 + x 0 * w 0 + (w 0) ^ 2| ≤ 3 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x 0 + w 0), sq_nonneg (x 0 - w 0)]
    calc |x 0 - w 0| * |(x 0) ^ 2 + x 0 * w 0 + (w 0) ^ 2|
        ≤ |x 0 - w 0| * 3 := mul_le_mul_of_nonneg_left hbd_sq (abs_nonneg _)
      _ = 3 * |x 0 - w 0| := mul_comm _ _
  have hgap :
      0 < relaxedMoreauEnv gaussPhi2 cubicObs2 0 unitBox2 1 1 7 cubicInit2 -
        sInf (relaxedMoreauEnv gaussPhi2 cubicObs2 0 unitBox2 1 1 7 ''
          Optimization.productSet unitBox2) := by
    rw [sInf_relaxedMoreauEnv_cubicObs2_eq_zero, sub_zero]
    exact relaxedMoreauEnv_cubicObs2_init_pos
  obtain ⟨C, hC, hrate⟩ := exists_output_stationarity_rate
    (lam := 1) (beta := 1) (r := 4) (L := 1) (U_f := 1) (G_f := 3)
    zero_lt_one zero_lt_one (by norm_num) (by norm_num)
  refine ⟨not_finiteDimensional_gaussianRKHS2D, hneq, hbd, regularObservations_cubicObs2,
    zero_mem_productSet_unitBox2, cubicInit2_mem, hgap,
    gradient_relaxedMoreauEnv_cubicObs2_init_ne_zero, C, hC, fun {M K} hM hK ↦ ?_⟩
  obtain ⟨_, n_cone, hnc_mem, hnc_bd, _⟩ :=
    hrate hN gaussPhi2 hbd convex_unitBox2 isCompact_unitBox2
      (fun i ↦ zero_mem_productSet_unitBox2 i) hdiam regularObservations_cubicObs2 hlip
      (M := M) (K := K) hM hK (rho := 7) (gamma := 8) (by norm_num) (by norm_num)
      cubicInit2_mem
  exact ⟨n_cone, hnc_mem, hnc_bd⟩

end CubicCollocationWitness

end Papers.arxiv_2306_00307
