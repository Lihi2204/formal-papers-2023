module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "A parametrisation method for high-order phase reduction in coupled oscillator
   networks", arXiv:2306.03320 (v1), https://arxiv.org/abs/2306.03320. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_03320.IterativeExpansion
public import Papers.arxiv_2306_03320.ObliqueProjection

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Homological Equations, Normal Forms, and Inductive Solution Scheme

Formalization of Section 4 of `arXiv:2306.03320v1`, verified under
standard Lean axioms. Covers coordinatewise vector Fourier analysis on `Torus2Pi m`, explicit
homological Fourier solutions `\eqref{fintermsofuandx}` and `\eqref{YintermsofV}`, Theorem
`\ref{solutionlemma}`, weighted Fourier and Sobolev norm bounds, finite-order normal forms and
Corollary `\ref{normalformcorollary}`, quasi-periodic time-averaging, and Theorem `\ref{sloppythm}`
with a non-degenerate limit-cycle witness (`circleOrbit_normalForm_witness`).

## Main declarations

* `comboFreq`, `torusCFourierCoeff`, `torusVecFourierCoeff`, `tangentialHomologicalCoeff`,
  `tangentialHomologicalSol`, `normalHomologicalCoeff`, `normalHomologicalSol`, `solutionlemma`:
  vector Fourier analysis and unique smooth solvability of the homological equations.
* `latticeEuclidNorm`, `weightedFourierNorm`, `sobolevWeight`, `weightedFourierNorm_tangential_le`,
  `exists_weightedFourierNorm_normal_le`: weighted Fourier and Sobolev norm estimates.
* `IsNormalFormToOrder`, `normalFormGauge`, `normalformcorollary`, `tendsto_timeAvg_torusFourier`,
  `tendsto_timeAvg_torusVecFourier`: resonant normal forms and quasi-periodic time-averaging.
* `sloppythm`, `sloppythm_embedded`, `circleOrbit_normalForm_witness`: inductive solvability and
  normal-form reduction to arbitrary order.

## Source correspondence

* Theorem `\ref{solutionlemma}` (`\eqref{fintermsofuandx}`, `\eqref{YintermsofV}`):
  `tangentialHomologicalCoeff`, `tangentialHomologicalSol`, `normalHomologicalCoeff`,
  `normalHomologicalSol`, `solutionlemma`.
* Remark on weighted Fourier and Sobolev norms (L618–634): `weightedFourierNorm`, `sobolevWeight`,
  `weightedFourierNorm_tangential_le`, `exists_weightedFourierNorm_normal_le`.
* Normal-form definition (L640–648), Corollary `\ref{normalformcorollary}` (`\eqref{XintermsofU}`),
  and time-averaging remark (L700–714): `IsNormalFormToOrder`, `normalFormGauge`,
  `normalformcorollary`, `tendsto_timeAvg_torusFourier`, `tendsto_timeAvg_torusVecFourier`.
* Theorem `\ref{sloppythm}`: `sloppythm`, `sloppythm_embedded`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped Real ComplexConjugate

namespace Papers.arxiv_2306_03320

/-! ### 1. Coordinatewise vector Fourier coefficients on `Torus2Pi m` -/

/-- Combination frequency $\langle \omega, k \rangle = \sum_{i=1}^m \omega_i k_i$. -/
@[expose] def comboFreq {m : ℕ} (ω : Vec m) (k : Fin m → ℤ) : ℝ := ∑ i, ω i * (k i : ℝ)
theorem comboFreq_def {m : ℕ} (ω : Vec m) (k : Fin m → ℤ) :
    comboFreq ω k = ∑ i, ω i * (k i : ℝ) := rfl
@[simp] theorem comboFreq_neg {m : ℕ} (ω : Vec m) (k : Fin m → ℤ) :
    comboFreq ω (-k) = -comboFreq ω k := by
  simp only [comboFreq_def, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
@[simp] theorem comboFreq_zero {m : ℕ} (ω : Vec m) : comboFreq ω 0 = 0 := by
  simp only [comboFreq_def, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero]

/-- Coordinatewise $k$-th Fourier coefficient of `f : Torus2Pi m → (Fin p → ℂ)`. -/
@[expose] noncomputable def torusCFourierCoeff {m p : ℕ} (f : Torus2Pi m → (Fin p → ℂ))
    (k : Fin m → ℤ) (j : Fin p) : ℂ := torusFourierCoeff (fun φ ↦ f φ j) k
@[simp, grind =] theorem torusCFourierCoeff_apply {m p : ℕ} (f : Torus2Pi m → (Fin p → ℂ)) (k j) :
    torusCFourierCoeff f k j = torusFourierCoeff (fun φ ↦ f φ j) k := rfl

/-- Coordinatewise $k$-th Fourier coefficient of a real vector field `f : Torus2Pi m → Vec p`. -/
@[expose] noncomputable def torusVecFourierCoeff {m p : ℕ} (f : Torus2Pi m → Vec p)
    (k : Fin m → ℤ) (j : Fin p) : ℂ := torusFourierCoeff (fun φ ↦ (f φ j : ℂ)) k
@[simp, grind =] theorem torusVecFourierCoeff_apply {m p : ℕ} (f : Torus2Pi m → Vec p) (k j) :
    torusVecFourierCoeff f k j = torusFourierCoeff (fun φ ↦ (f φ j : ℂ)) k := rfl

theorem isSmoothOnTorus_pi_iff {m p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2Pi m → (Fin p → E)} : IsSmoothOnTorus f ↔ ∀ j, IsSmoothOnTorus (fun φ ↦ f φ j) :=
  (isSmoothOnTorus_def _).trans contDiff_pi
theorem isSmoothOnTorus_ofReal_comp {m p : ℕ} {f : Torus2Pi m → Vec p} (hf : IsSmoothOnTorus f) :
    IsSmoothOnTorus (fun φ j ↦ (f φ j : ℂ)) := isSmoothOnTorus_pi_iff.2 fun j ↦
  (Complex.ofRealCLM.contDiff.of_le le_top).comp (isSmoothOnTorus_pi_iff.1 hf j)
private theorem ofReal_smooth {m p : ℕ} {f : Torus2Pi m → Vec p} (hf : IsSmoothOnTorus f)
    (j : Fin p) : IsSmoothOnTorus (fun φ ↦ (f φ j : ℂ)) :=
  isSmoothOnTorus_pi_iff.1 (isSmoothOnTorus_ofReal_comp hf) j
private theorem lift_diff {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Torus2Pi m → E} (hf : IsSmoothOnTorus f) : Differentiable ℝ (torusLift f) :=
  ((isSmoothOnTorus_def _).1 hf).differentiable (by simp)
private theorem coeff_zero {m : ℕ} (k : Fin m → ℤ) : torusFourierCoeff (0 : Torus2Pi m → ℂ) k = 0 :=
  by simpa only [zero_smul, zero_mul] using torusFourierCoeff_smul 0 (0 : Torus2Pi m → ℂ) k
private theorem coeff_sum {m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → Torus2Pi m → ℂ)
    (hg : ∀ r ∈ s, IsSmoothOnTorus (g r)) (k : Fin m → ℤ) :
    torusFourierCoeff (∑ r ∈ s, g r) k = ∑ r ∈ s, torusFourierCoeff (g r) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact coeff_zero k
  | @insert a s ha ih =>
    have hgs r (hr : r ∈ s) := hg r (Finset.mem_insert_of_mem hr)
    have hsm : IsSmoothOnTorus (∑ r ∈ s, g r) := (isSmoothOnTorus_def _).2 <| by
      simpa only [show torusLift (∑ r ∈ s, g r) = fun x ↦ ∑ r ∈ s, torusLift (g r) x from
        funext fun _ ↦ by simp only [torusLift_apply, Finset.sum_apply]] using
        ContDiff.sum fun r hr ↦ (isSmoothOnTorus_def _).1 (hgs r hr)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      torusFourierCoeff_add (hg a (Finset.mem_insert_self a s)) hsm k, ih hgs]

@[simp] theorem torusCFourierCoeff_zero {m p : ℕ} (k : Fin m → ℤ) :
    torusCFourierCoeff (0 : Torus2Pi m → (Fin p → ℂ)) k = 0 := funext fun _ ↦ coeff_zero k
theorem torusCFourierCoeff_add {m p : ℕ} {f g : Torus2Pi m → (Fin p → ℂ)} (hf : IsSmoothOnTorus f)
    (hg : IsSmoothOnTorus g) (k : Fin m → ℤ) :
    torusCFourierCoeff (f + g) k = torusCFourierCoeff f k + torusCFourierCoeff g k := funext fun j ↦
  torusFourierCoeff_add (isSmoothOnTorus_pi_iff.1 hf j) (isSmoothOnTorus_pi_iff.1 hg j) k
theorem torusCFourierCoeff_smul {m p : ℕ} (c : ℂ) (f : Torus2Pi m → (Fin p → ℂ)) (k : Fin m → ℤ) :
    torusCFourierCoeff (c • f) k = c • torusCFourierCoeff f k :=
  funext fun j ↦ torusFourierCoeff_smul c (fun φ ↦ f φ j) k
theorem torusCFourierCoeff_sub {m p : ℕ} {f g : Torus2Pi m → (Fin p → ℂ)} (hf : IsSmoothOnTorus f)
    (hg : IsSmoothOnTorus g) (k : Fin m → ℤ) :
    torusCFourierCoeff (f - g) k = torusCFourierCoeff f k - torusCFourierCoeff g k := funext fun j ↦
  torusFourierCoeff_sub (isSmoothOnTorus_pi_iff.1 hf j) (isSmoothOnTorus_pi_iff.1 hg j) k

@[simp] theorem torusVecFourierCoeff_zero {m p : ℕ} (k : Fin m → ℤ) :
    torusVecFourierCoeff (0 : Torus2Pi m → Vec p) k = 0 := funext fun _ ↦ coeff_zero k
theorem torusVecFourierCoeff_add {m p : ℕ} {f g : Torus2Pi m → Vec p} (hf : IsSmoothOnTorus f)
    (hg : IsSmoothOnTorus g) (k : Fin m → ℤ) :
    torusVecFourierCoeff (f + g) k = torusVecFourierCoeff f k + torusVecFourierCoeff g k :=
  funext fun j ↦ (congrArg (torusFourierCoeff · k) (funext fun _ ↦ Complex.ofReal_add _ _)).trans
    (torusFourierCoeff_add (ofReal_smooth hf j) (ofReal_smooth hg j) k)
theorem torusVecFourierCoeff_smul {m p : ℕ} (c : ℝ) (f : Torus2Pi m → Vec p) (k : Fin m → ℤ) :
    torusVecFourierCoeff (c • f) k = (c : ℂ) • torusVecFourierCoeff f k :=
  funext fun j ↦ (congrArg (torusFourierCoeff · k) (funext fun _ ↦ Complex.ofReal_mul _ _)).trans
    (torusFourierCoeff_smul (c : ℂ) (fun φ ↦ (f φ j : ℂ)) k)
theorem torusVecFourierCoeff_sub {m p : ℕ} {f g : Torus2Pi m → Vec p} (hf : IsSmoothOnTorus f)
    (hg : IsSmoothOnTorus g) (k : Fin m → ℤ) :
    torusVecFourierCoeff (f - g) k = torusVecFourierCoeff f k - torusVecFourierCoeff g k :=
  funext fun j ↦ (congrArg (torusFourierCoeff · k) (funext fun _ ↦ Complex.ofReal_sub _ _)).trans
    (torusFourierCoeff_sub (ofReal_smooth hf j) (ofReal_smooth hg j) k)

private theorem sum_eq_combo {m : ℕ} (ω : Vec m) (k : Fin m → ℤ) :
    ∑ i, (k i : ℂ) * (ω i : ℂ) = (comboFreq ω k : ℂ) := by
  simp only [comboFreq_def, Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
theorem torusCFourierCoeff_torusDirDeriv {m p : ℕ} (ω : Vec m) {f : Torus2Pi m → (Fin p → ℂ)}
    (hf : IsSmoothOnTorus f) (k : Fin m → ℤ) :
    torusCFourierCoeff (torusDirDeriv ω f) k =
      (Complex.I * (comboFreq ω k : ℂ)) • torusCFourierCoeff f k := by
  ext j; let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℂ) j
  change torusFourierCoeff (fun φ ↦ P (torusDirDeriv ω f φ)) k = _
  rw [(torusDirDeriv_clm_comp ω P (lift_diff hf)).symm, show (fun φ ↦ P (f φ)) = fun φ ↦ f φ j
    from rfl, torusFourierCoeff_torusDirDeriv ω (isSmoothOnTorus_pi_iff.1 hf j) k, sum_eq_combo]
  rfl
theorem torusVecFourierCoeff_torusDirDeriv {m p : ℕ} (ω : Vec m) {f : Torus2Pi m → Vec p}
    (hf : IsSmoothOnTorus f) (k : Fin m → ℤ) :
    torusVecFourierCoeff (torusDirDeriv ω f) k =
      (Complex.I * (comboFreq ω k : ℂ)) • torusVecFourierCoeff f k := by
  ext j; let Q := Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j)
  change torusFourierCoeff (fun φ ↦ Q (torusDirDeriv ω f φ)) k = _
  rw [(torusDirDeriv_clm_comp ω Q (lift_diff hf)).symm, show (fun φ ↦ Q (f φ)) = fun φ ↦
    (f φ j : ℂ) from rfl, torusFourierCoeff_torusDirDeriv ω (ofReal_smooth hf j) k, sum_eq_combo]
  rfl
theorem torusVecFourierCoeff_clm_comp {m q : ℕ} (L : Vec q →L[ℝ] Vec q) {f : Torus2Pi m → Vec q}
    (hf : IsSmoothOnTorus f) (k : Fin m → ℤ) :
    torusVecFourierCoeff (fun φ ↦ L (f φ)) k = complexifyCLM L (torusVecFourierCoeff f k) := by
  have hfn (i : Fin q) : (fun φ ↦ (L (f φ) i : ℂ)) =
      ∑ r, (L (Pi.single r 1) i : ℂ) • fun φ ↦ (f φ r : ℂ) := funext fun φ ↦ by
    have h1 : f φ = ∑ r, f φ r • Pi.single r (1 : ℝ) := by
      ext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [h1, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hc : torusVecFourierCoeff f k =
      ∑ r, torusVecFourierCoeff f k r • (fun j : Fin q ↦ ((Pi.single r (1 : ℝ) : Vec q) j : ℂ)) :=
    by ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ext i; rw [torusVecFourierCoeff_apply, hfn i,
    coeff_sum _ _ fun r _ ↦ (ofReal_smooth hf r).const_smul _]
  conv_rhs => rw [hc, map_sum]
  simp only [torusFourierCoeff_smul, map_smul, complexifyCLM_ofReal, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, torusVecFourierCoeff_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
theorem torusVecFourierCoeff_conj_neg {m p : ℕ} (f : Torus2Pi m → Vec p) (k : Fin m → ℤ) :
    torusVecFourierCoeff f (-k) = star (torusVecFourierCoeff f k) :=
  funext fun _ ↦ torusFourierCoeff_conj_neg (fun _ ↦ rfl) k

theorem eq_of_torusCFourierCoeff_eq {m p : ℕ} {f g : Torus2Pi m → (Fin p → ℂ)}
    (hf : IsSmoothOnTorus f) (hg : IsSmoothOnTorus g)
    (h : ∀ k, torusCFourierCoeff f k = torusCFourierCoeff g k) : f = g :=
  funext fun φ ↦ funext fun j ↦ congrFun (eq_of_torusFourierCoeff_eq
    (isSmoothOnTorus_pi_iff.1 hf j) (isSmoothOnTorus_pi_iff.1 hg j) fun k ↦ congrFun (h k) j) φ
theorem eq_of_torusVecFourierCoeff_eq {m p : ℕ} {f g : Torus2Pi m → Vec p} (hf : IsSmoothOnTorus f)
    (hg : IsSmoothOnTorus g) (h : ∀ k, torusVecFourierCoeff f k = torusVecFourierCoeff g k) :
    f = g := funext fun φ ↦ funext fun j ↦ Complex.ofReal_injective <| congrFun (congrFun
  (eq_of_torusCFourierCoeff_eq (isSmoothOnTorus_ofReal_comp hf)
    (isSmoothOnTorus_ofReal_comp hg) h) φ) j

theorem exists_pow_mul_norm_torusCFourierCoeff_le {m p : ℕ} {f : Torus2Pi m → (Fin p → ℂ)}
    (hf : IsSmoothOnTorus f) (N : ℕ) :
    ∃ C : ℝ, ∀ k : Fin m → ℤ, ‖k‖ ^ N * ‖torusCFourierCoeff f k‖ ≤ C := by
  choose C hC using fun j ↦ TauCeti.UnitAddTorus.exists_pow_mul_norm_mFourierCoeff_le
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 (comp_toUnitTorus_mem_smoothFunctions
      (isSmoothOnTorus_pi_iff.1 hf j))).of_le (mod_cast le_top) : ContDiff ℝ N _)
  refine ⟨∑ j : Fin p, max (C j) 0, fun k ↦ ?_⟩
  rw [← Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) N), ← norm_smul]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)).2 fun j ↦ ?_
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) N)]
  exact (hC j k).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ j)))
theorem exists_pow_mul_norm_torusVecFourierCoeff_le {m p : ℕ} {f : Torus2Pi m → Vec p}
    (hf : IsSmoothOnTorus f) (N : ℕ) :
    ∃ C : ℝ, ∀ k : Fin m → ℤ, ‖k‖ ^ N * ‖torusVecFourierCoeff f k‖ ≤ C :=
  exists_pow_mul_norm_torusCFourierCoeff_le (isSmoothOnTorus_ofReal_comp hf) N

theorem tsum_torusVecFourier_isSmoothOnTorus_of_bounded {m p : ℕ}
    {c : (Fin m → ℤ) → (Fin p → ℂ)} (hc : ∀ N : ℕ, ∃ C : ℝ, ∀ k : Fin m → ℤ, ‖k‖ ^ N * ‖c k‖ ≤ C)
    (hconj : ∀ k : Fin m → ℤ, c (-k) = star (c k)) :
    IsSmoothOnTorus (fun φ : Torus2Pi m ↦ fun j : Fin p ↦
      (∑' k : Fin m → ℤ, c k j * torusFourierMonomial k φ).re) ∧
      ∀ k, torusVecFourierCoeff (fun φ j ↦
        (∑' r, c r j * torusFourierMonomial r φ).re) k = c k := by
  have hc_c (j) (N : ℕ) : ∃ C, ∀ k, ‖k‖ ^ N * ‖c k j‖ ≤ C :=
    let ⟨C, hC⟩ := hc N; ⟨C, fun k ↦ (mul_le_mul_of_nonneg_left (norm_le_pi_norm (c k) j)
      (pow_nonneg (norm_nonneg k) N)).trans (hC k)⟩
  have hre (j) := re_tsum_torusFourier_isSmoothOnTorus_of_conj (hc_c j) fun k ↦ congrFun (hconj k) j
  refine ⟨isSmoothOnTorus_pi_iff.2 fun j ↦ (hre j).1, fun k ↦ funext fun j ↦ ?_⟩
  rw [torusVecFourierCoeff_apply, show (fun φ ↦ ((∑' r, c r j * torusFourierMonomial r φ).re : ℂ))
    = fun φ ↦ ∑' r, c r j * torusFourierMonomial r φ from funext fun φ ↦ (hre j).2 φ]
  exact (tsum_torusFourier_isSmoothOnTorus_of_bounded (hc_c j)).2 k

/-! ### 2. Explicit homological solutions and Theorem `\ref{solutionlemma}` -/

/-- Explicit tangential Fourier coefficient formula
$f_k = U_k - i \langle \omega, k \rangle g_k$. -/
@[expose] noncomputable def tangentialHomologicalCoeff {m : ℕ} (ω : Vec m)
    (U g : Torus2Pi m → Vec m) (k : Fin m → ℤ) : Fin m → ℂ :=
  torusVecFourierCoeff U k - (Complex.I * (comboFreq ω k : ℂ)) • torusVecFourierCoeff g k
theorem tangentialHomologicalCoeff_def {m : ℕ} (ω : Vec m) (U g : Torus2Pi m → Vec m)
    (k : Fin m → ℤ) : tangentialHomologicalCoeff ω U g k = torusVecFourierCoeff U k -
      (Complex.I * (comboFreq ω k : ℂ)) • torusVecFourierCoeff g k := rfl

/-- Explicit Fourier series solution to $\partial_\omega {\bf g} + {\bf f} = U$. -/
@[expose] noncomputable def tangentialHomologicalSol {m : ℕ} (ω : Vec m)
    (U g : Torus2Pi m → Vec m) (φ : Torus2Pi m) (j : Fin m) : ℝ :=
  (∑' k : Fin m → ℤ, tangentialHomologicalCoeff ω U g k j * torusFourierMonomial k φ).re
theorem tangentialHomologicalSol_def {m : ℕ} (ω : Vec m) (U g : Torus2Pi m → Vec m)
    (φ : Torus2Pi m) (j : Fin m) : tangentialHomologicalSol ω U g φ j =
      (∑' k : Fin m → ℤ, tangentialHomologicalCoeff ω U g k j * torusFourierMonomial k φ).re := rfl
theorem tangentialHomologicalCoeff_conj_neg {m : ℕ} (ω : Vec m) (U g : Torus2Pi m → Vec m)
    (k : Fin m → ℤ) :
    tangentialHomologicalCoeff ω U g (-k) = star (tangentialHomologicalCoeff ω U g k) := by
  simp only [tangentialHomologicalCoeff_def, comboFreq_neg, Complex.ofReal_neg,
    torusVecFourierCoeff_conj_neg]
  ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.star_def,
    map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

private theorem tangSol_aux {m : ℕ} (ω : Vec m) {U g : Torus2Pi m → Vec m}
    (hU : IsSmoothOnTorus U) (hg : IsSmoothOnTorus g) :
    IsSmoothOnTorus (tangentialHomologicalSol ω U g) ∧ ∀ k : Fin m → ℤ,
      torusVecFourierCoeff (tangentialHomologicalSol ω U g) k =
        tangentialHomologicalCoeff ω U g k :=
  tsum_torusVecFourier_isSmoothOnTorus_of_bounded (fun N ↦
    let ⟨C, hC⟩ := exists_pow_mul_norm_torusVecFourierCoeff_le (hU.sub (hg.torusDirDeriv ω)) N;
    ⟨C, fun k ↦ by rw [tangentialHomologicalCoeff_def, ← torusVecFourierCoeff_torusDirDeriv ω hg k,
      ← torusVecFourierCoeff_sub hU (hg.torusDirDeriv ω) k]; exact hC k⟩)
    (tangentialHomologicalCoeff_conj_neg ω U g)
theorem isSmoothOnTorus_tangentialHomologicalSol {m : ℕ} (ω : Vec m) {U g : Torus2Pi m → Vec m}
    (hU : IsSmoothOnTorus U) (hg : IsSmoothOnTorus g) :
    IsSmoothOnTorus (tangentialHomologicalSol ω U g) := (tangSol_aux ω hU hg).1
theorem tangentialHomologicalSol_fourierCoeff {m : ℕ} (ω : Vec m) {U g : Torus2Pi m → Vec m}
    (hU : IsSmoothOnTorus U) (hg : IsSmoothOnTorus g) (k : Fin m → ℤ) :
    torusVecFourierCoeff (tangentialHomologicalSol ω U g) k =
      tangentialHomologicalCoeff ω U g k := (tangSol_aux ω hU hg).2 k
theorem tangentialHomologicalSol_eq_sub {m : ℕ} (ω : Vec m) {U g : Torus2Pi m → Vec m}
    (hU : IsSmoothOnTorus U) (hg : IsSmoothOnTorus g) :
    tangentialHomologicalSol ω U g = U - torusDirDeriv ω g :=
  eq_of_torusVecFourierCoeff_eq (isSmoothOnTorus_tangentialHomologicalSol ω hU hg)
    (hU.sub (hg.torusDirDeriv ω)) fun k ↦ by
      rw [tangentialHomologicalSol_fourierCoeff ω hU hg k, tangentialHomologicalCoeff_def,
        ← torusVecFourierCoeff_torusDirDeriv ω hg k,
        ← torusVecFourierCoeff_sub hU (hg.torusDirDeriv ω) k]
theorem tangentialHomologicalSol_spec {m : ℕ} (ω : Vec m) {U g : Torus2Pi m → Vec m}
    (hU : IsSmoothOnTorus U) (hg : IsSmoothOnTorus g) (φ : Torus2Pi m) :
    torusDirDeriv ω g φ + tangentialHomologicalSol ω U g φ = U φ := by
  rw [tangentialHomologicalSol_eq_sub ω hU hg, Pi.sub_apply, add_sub_cancel]

/-- Explicit normal Fourier coefficient formula
$h_k = (i \langle \omega, k \rangle - L)^{-1} V_k$. -/
@[expose] noncomputable def normalHomologicalCoeff {m q : ℕ} (ω : Vec m)
    (L : Vec q →L[ℝ] Vec q) (V : Torus2Pi m → Vec q) (k : Fin m → ℤ) : Fin q → ℂ :=
  Ring.inverse ((Complex.I * (comboFreq ω k : ℂ)) • ContinuousLinearMap.id ℂ (Fin q → ℂ) -
    complexifyCLM L) (torusVecFourierCoeff V k)
theorem normalHomologicalCoeff_def {m q : ℕ} (ω : Vec m) (L : Vec q →L[ℝ] Vec q)
    (V : Torus2Pi m → Vec q) (k : Fin m → ℤ) : normalHomologicalCoeff ω L V k =
      Ring.inverse ((Complex.I * (comboFreq ω k : ℂ)) • ContinuousLinearMap.id ℂ (Fin q → ℂ) -
        complexifyCLM L) (torusVecFourierCoeff V k) := rfl

/-- Explicit Fourier series solution to $\partial_\omega {\bf h} - L {\bf h} = V$. -/
@[expose] noncomputable def normalHomologicalSol {m q : ℕ} (ω : Vec m) (L : Vec q →L[ℝ] Vec q)
    (V : Torus2Pi m → Vec q) (φ : Torus2Pi m) (j : Fin q) : ℝ :=
  (∑' k : Fin m → ℤ, normalHomologicalCoeff ω L V k j * torusFourierMonomial k φ).re
theorem normalHomologicalSol_def {m q : ℕ} (ω : Vec m) (L : Vec q →L[ℝ] Vec q)
    (V : Torus2Pi m → Vec q) (φ : Torus2Pi m) (j : Fin q) : normalHomologicalSol ω L V φ j =
      (∑' k : Fin m → ℤ, normalHomologicalCoeff ω L V k j * torusFourierMonomial k φ).re := rfl

private theorem star_cCLM {q : ℕ} (L : Vec q →L[ℝ] Vec q) (v : Fin q → ℂ) :
    star (complexifyCLM L v) = complexifyCLM L (star v) := by
  let x : Vec q := fun i ↦ (v i).re; let y : Vec q := fun i ↦ (v i).im
  have hv : v = (fun i ↦ (x i : ℂ)) + Complex.I • fun i ↦ (y i : ℂ) :=
    funext fun i ↦ (Complex.re_add_im (v i)).symm.trans (by rw [mul_comm]; rfl)
  have hstar (a b : Vec q) : star ((fun i ↦ (a i : ℂ)) + Complex.I • fun i ↦ (b i : ℂ)) =
      (fun i ↦ (a i : ℂ)) - Complex.I • fun i ↦ (b i : ℂ) := by
    ext i; simp only [Pi.star_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Complex.star_def, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hv, map_add, map_smul, complexifyCLM_ofReal, complexifyCLM_ofReal, hstar x y, map_sub,
    map_smul, complexifyCLM_ofReal, complexifyCLM_ofReal, hstar _ _]
private theorem res_apply_normal {m q : ℕ} (ω : Vec m) {L : Vec q →L[ℝ] Vec q}
    (hL : IsHyperbolicLinearMap L) (V : Torus2Pi m → Vec q) (k : Fin m → ℤ) :
    ((Complex.I * (comboFreq ω k : ℂ)) • ContinuousLinearMap.id ℂ (Fin q → ℂ) - complexifyCLM L)
        (normalHomologicalCoeff ω L V k) = torusVecFourierCoeff V k :=
  congrArg (· (torusVecFourierCoeff V k))
    (Ring.mul_inverse_cancel _ ((isHyperbolicLinearMap_iff_isUnit_imaginary L).1 hL _))
private theorem coeff_dirDeriv_sub_clm {m q : ℕ} (ω : Vec m) (L : Vec q →L[ℝ] Vec q)
    {h : Torus2Pi m → Vec q} (hh : IsSmoothOnTorus h) (k : Fin m → ℤ) :
    torusVecFourierCoeff (fun φ ↦ torusDirDeriv ω h φ - L (h φ)) k =
      ((Complex.I * (comboFreq ω k : ℂ)) • ContinuousLinearMap.id ℂ (Fin q → ℂ) -
        complexifyCLM L) (torusVecFourierCoeff h k) := by
  have hLh : IsSmoothOnTorus (fun φ ↦ L (h φ)) := hh.comp (L.contDiff.of_le (mod_cast le_top))
  change torusVecFourierCoeff (torusDirDeriv ω h - fun φ ↦ L (h φ)) k = _
  rw [torusVecFourierCoeff_sub (hh.torusDirDeriv ω) hLh k,
    torusVecFourierCoeff_torusDirDeriv ω hh k, torusVecFourierCoeff_clm_comp L hh k]; rfl

theorem normalHomologicalCoeff_conj_neg {m q : ℕ} (ω : Vec m) {L : Vec q →L[ℝ] Vec q}
    (hL : IsHyperbolicLinearMap L) (V : Torus2Pi m → Vec q) (k : Fin m → ℤ) :
    normalHomologicalCoeff ω L V (-k) = star (normalHomologicalCoeff ω L V k) := by
  have hrhs : ((Complex.I * (comboFreq ω (-k) : ℂ)) • ContinuousLinearMap.id ℂ (Fin q → ℂ) -
      complexifyCLM L) (star (normalHomologicalCoeff ω L V k)) = torusVecFourierCoeff V (-k) := by
    rw [torusVecFourierCoeff_conj_neg, ← res_apply_normal ω hL V k, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      star_sub, star_cCLM]
    ext j; simp only [comboFreq_neg, Complex.ofReal_neg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  exact (ContinuousLinearMap.isUnit_iff_bijective.1
    ((isHyperbolicLinearMap_iff_isUnit_imaginary L).1 hL (comboFreq ω (-k)))).injective
    ((res_apply_normal ω hL V (-k)).trans hrhs.symm)

private theorem normalSol_aux {m q : ℕ} (ω : Vec m) {L : Vec q →L[ℝ] Vec q}
    (hL : IsHyperbolicLinearMap L) {V : Torus2Pi m → Vec q} (hV : IsSmoothOnTorus V) :
    IsSmoothOnTorus (normalHomologicalSol ω L V) ∧ ∀ k : Fin m → ℤ,
      torusVecFourierCoeff (normalHomologicalSol ω L V) k = normalHomologicalCoeff ω L V k := by
  refine tsum_torusVecFourier_isSmoothOnTorus_of_bounded (fun N ↦ ?_)
    (normalHomologicalCoeff_conj_neg ω hL V)
  obtain ⟨CL, hCL0, hCL⟩ := exists_bound_norm_resolvent_imaginary_of_isHyperbolic hL
  obtain ⟨CV, hCV⟩ := exists_pow_mul_norm_torusVecFourierCoeff_le hV N
  refine ⟨CL * max CV 0, fun k ↦ ?_⟩
  have hn := (ContinuousLinearMap.le_opNorm _ (torusVecFourierCoeff V k)).trans
    (mul_le_mul_of_nonneg_right (hCL (comboFreq ω k)) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hn (pow_nonneg (norm_nonneg k) N)).trans <| by
    rw [← mul_assoc, mul_comm (‖k‖ ^ N) CL, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hCV k).trans (le_max_left _ _)) hCL0
theorem isSmoothOnTorus_normalHomologicalSol {m q : ℕ} (ω : Vec m) {L : Vec q →L[ℝ] Vec q}
    (hL : IsHyperbolicLinearMap L) {V : Torus2Pi m → Vec q} (hV : IsSmoothOnTorus V) :
    IsSmoothOnTorus (normalHomologicalSol ω L V) := (normalSol_aux ω hL hV).1
theorem normalHomologicalSol_fourierCoeff {m q : ℕ} (ω : Vec m) {L : Vec q →L[ℝ] Vec q}
    (hL : IsHyperbolicLinearMap L) {V : Torus2Pi m → Vec q} (hV : IsSmoothOnTorus V) (k) :
    torusVecFourierCoeff (normalHomologicalSol ω L V) k = normalHomologicalCoeff ω L V k :=
  (normalSol_aux ω hL hV).2 k
theorem normalHomologicalSol_spec {m q : ℕ} (ω : Vec m) {L : Vec q →L[ℝ] Vec q}
    (hL : IsHyperbolicLinearMap L) {V : Torus2Pi m → Vec q} (hV : IsSmoothOnTorus V) :
    (fun φ ↦ torusDirDeriv ω (normalHomologicalSol ω L V) φ -
      L (normalHomologicalSol ω L V φ)) = V := by
  have hh := isSmoothOnTorus_normalHomologicalSol ω hL hV
  refine eq_of_torusVecFourierCoeff_eq
    ((hh.torusDirDeriv ω).sub (hh.comp (L.contDiff.of_le (mod_cast le_top)))) hV fun k ↦ ?_
  rw [coeff_dirDeriv_sub_clm ω L hh k, normalHomologicalSol_fourierCoeff ω hL hV k,
    res_apply_normal ω hL V k]
theorem normalHomologicalSol_unique {m q : ℕ} (ω : Vec m) {L : Vec q →L[ℝ] Vec q}
    (hL : IsHyperbolicLinearMap L) {V h : Torus2Pi m → Vec q} (hh : IsSmoothOnTorus h)
    (hsol : ∀ φ : Torus2Pi m, torusDirDeriv ω h φ - L (h φ) = V φ) :
    h = normalHomologicalSol ω L V := by
  have hV : IsSmoothOnTorus V := (funext hsol : (fun φ ↦ torusDirDeriv ω h φ - L (h φ)) = V) ▸
    (hh.torusDirDeriv ω).sub (hh.comp (L.contDiff.of_le (mod_cast le_top)))
  refine eq_of_torusVecFourierCoeff_eq hh (isSmoothOnTorus_normalHomologicalSol ω hL hV) fun k ↦ ?_
  apply (ContinuousLinearMap.isUnit_iff_bijective.1
    ((isHyperbolicLinearMap_iff_isUnit_imaginary L).1 hL (comboFreq ω k))).injective
  rw [normalHomologicalSol_fourierCoeff ω hL hV k, res_apply_normal ω hL V k,
    ← coeff_dirDeriv_sub_clm ω L hh k, funext hsol]

/-- For any smooth functions ${\bf g}_j, U_j$ and $V_j$ on `Torus2Pi m` and any hyperbolic
Floquet operator $L$, there exist unique smooth solutions ${\bf f}_j$ and ${\bf h}_j$ to
$\partial_\omega {\bf g}_j + {\bf f}_j = U_j$ and $(\partial_\omega - L){\bf h}_j = V_j$. -/
theorem solutionlemma {m q : ℕ} (ω : Vec m) {L : Vec q →L[ℝ] Vec q}
    (hL : IsHyperbolicLinearMap L) {g U : Torus2Pi m → Vec m} {V : Torus2Pi m → Vec q}
    (hg : IsSmoothOnTorus g) (hU : IsSmoothOnTorus U) (hV : IsSmoothOnTorus V) :
    (∃! f : Torus2Pi m → Vec m, IsSmoothOnTorus f ∧ ∀ φ, torusDirDeriv ω g φ + f φ = U φ) ∧
    (∃! h : Torus2Pi m → Vec q, IsSmoothOnTorus h ∧ ∀ φ, torusDirDeriv ω h φ - L (h φ) = V φ) :=
  ⟨⟨_, ⟨isSmoothOnTorus_tangentialHomologicalSol ω hU hg, tangentialHomologicalSol_spec ω hU hg⟩,
      fun _ ⟨_, hf⟩ ↦ (funext fun φ ↦ eq_sub_of_add_eq' (hf φ)).trans
        (tangentialHomologicalSol_eq_sub ω hU hg).symm⟩,
    ⟨_, ⟨isSmoothOnTorus_normalHomologicalSol ω hL hV,
        congrFun (normalHomologicalSol_spec ω hL hV)⟩,
      fun _ ⟨hh, hhsol⟩ ↦ normalHomologicalSol_unique ω hL hh hhsol⟩⟩

/-! ### 3. Euclidean lattice norm, weighted Fourier norms, and Sobolev regularity -/

/-- Squared Euclidean norm $|k|^2 = \sum_{i=1}^m k_i^2$ on $\mathbb{Z}^m$. -/
@[expose] def latticeEuclidNormSq {m : ℕ} (k : Fin m → ℤ) : ℝ := ∑ i, (k i : ℝ) ^ 2
theorem latticeEuclidNormSq_def {m : ℕ} (k : Fin m → ℤ) :
    latticeEuclidNormSq k = ∑ i, (k i : ℝ) ^ 2 := rfl
theorem latticeEuclidNormSq_nonneg {m : ℕ} (k : Fin m → ℤ) : 0 ≤ latticeEuclidNormSq k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean lattice norm $|k| = \sqrt{\sum_{i=1}^m k_i^2}$ on $\mathbb{Z}^m$. -/
@[expose] noncomputable def latticeEuclidNorm {m : ℕ} (k : Fin m → ℤ) : ℝ :=
  Real.sqrt (latticeEuclidNormSq k)
theorem latticeEuclidNorm_def {m : ℕ} (k : Fin m → ℤ) :
    latticeEuclidNorm k = Real.sqrt (latticeEuclidNormSq k) := rfl
theorem latticeEuclidNorm_nonneg {m : ℕ} (k : Fin m → ℤ) : 0 ≤ latticeEuclidNorm k :=
  Real.sqrt_nonneg _
@[simp] theorem latticeEuclidNorm_sq {m : ℕ} (k : Fin m → ℤ) :
    latticeEuclidNorm k ^ 2 = latticeEuclidNormSq k := Real.sq_sqrt (latticeEuclidNormSq_nonneg k)
@[simp] theorem latticeEuclidNorm_neg {m : ℕ} (k : Fin m → ℤ) :
    latticeEuclidNorm (-k) = latticeEuclidNorm k := by
  simp only [latticeEuclidNorm_def, latticeEuclidNormSq_def, Pi.neg_apply, Int.cast_neg, neg_sq]
theorem norm_le_latticeEuclidNorm {m : ℕ} (k : Fin m → ℤ) : ‖k‖ ≤ latticeEuclidNorm k :=
  (pi_norm_le_iff_of_nonneg (latticeEuclidNorm_nonneg k)).2 fun i ↦
    (Real.sqrt_sq (norm_nonneg (k i))).symm.trans_le (Real.sqrt_le_sqrt <| by
      rw [latticeEuclidNormSq_def, Int.norm_eq_abs, sq_abs]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((k j : ℝ))) (Finset.mem_univ i))
theorem latticeEuclidNormSq_le_card_mul_norm_sq {m : ℕ} (k : Fin m → ℤ) :
    latticeEuclidNormSq k ≤ (m : ℝ) * ‖k‖ ^ 2 :=
  (Finset.sum_congr rfl fun _ _ ↦ by rw [Int.norm_eq_abs, sq_abs] :
      latticeEuclidNormSq k = ∑ i : Fin m, ‖k i‖ ^ 2).trans_le <|
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm k i) 2).trans_eq
      (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])

/-- Squared weighted Fourier norm $\|f\|_W^2 = \sum_{k \in \mathbb{Z}^m} \|f_k\|^2 W(|k|)^2$. -/
@[expose] noncomputable def weightedFourierNormSq {m p : ℕ} (W : ℝ → ℝ)
    (f : Torus2Pi m → Vec p) : ℝ :=
  ∑' k : Fin m → ℤ, ‖torusVecFourierCoeff f k‖ ^ 2 * W (latticeEuclidNorm k) ^ 2
theorem weightedFourierNormSq_def {m p : ℕ} (W : ℝ → ℝ) (f : Torus2Pi m → Vec p) :
    weightedFourierNormSq W f =
      ∑' k : Fin m → ℤ, ‖torusVecFourierCoeff f k‖ ^ 2 * W (latticeEuclidNorm k) ^ 2 := rfl

/-- Weighted Fourier norm $\|f\|_W = (\sum_k \|f_k\|^2 W(|k|)^2)^{1/2}$. -/
@[expose] noncomputable def weightedFourierNorm {m p : ℕ} (W : ℝ → ℝ)
    (f : Torus2Pi m → Vec p) : ℝ := Real.sqrt (weightedFourierNormSq W f)
theorem weightedFourierNorm_def {m p : ℕ} (W : ℝ → ℝ) (f : Torus2Pi m → Vec p) :
    weightedFourierNorm W f = Real.sqrt (weightedFourierNormSq W f) := rfl

theorem weightedFourierNorm_eq_zero_iff {m p : ℕ} {W : ℝ → ℝ} (hW : ∀ r, 0 ≤ r → 0 < W r)
    {f : Torus2Pi m → Vec p} (hf : IsSmoothOnTorus f) (hs : Summable fun k : Fin m → ℤ ↦
      ‖torusVecFourierCoeff f k‖ ^ 2 * W (latticeEuclidNorm k) ^ 2) :
    weightedFourierNorm W f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ eq_of_torusVecFourierCoeff_eq hf (isSmoothOnTorus_const 0) fun k ↦ ?_,
    fun h ↦ by simp only [h, weightedFourierNorm_def, weightedFourierNormSq_def,
      torusVecFourierCoeff_zero, norm_zero, sq, zero_mul, tsum_zero, Real.sqrt_zero]⟩
  have hsq : weightedFourierNormSq W f = 0 := by
    rw [weightedFourierNorm_def, Real.sqrt_eq_zero] at h0
    exacts [h0, tsum_nonneg fun _ ↦ by positivity]
  have hle : ‖torusVecFourierCoeff f k‖ ^ 2 * W (latticeEuclidNorm k) ^ 2 ≤
      weightedFourierNormSq W f := by
    rw [weightedFourierNormSq_def, ← Finset.sum_singleton
      (f := fun k ↦ ‖torusVecFourierCoeff f k‖ ^ 2 * W (latticeEuclidNorm k) ^ 2) k]
    exact hs.sum_le_tsum {k} fun _ _ ↦ by positivity
  rcases mul_eq_zero.1 (le_antisymm (hsq ▸ hle) (by positivity)) with h1 | h2
  · rw [norm_eq_zero.1 (sq_eq_zero_iff.1 h1), torusVecFourierCoeff_zero]
  · exact absurd (sq_eq_zero_iff.1 h2) (hW _ (latticeEuclidNorm_nonneg k)).ne'

private theorem weighted_l2_triangle {ι : Type*} {w u v : ι → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hu0 : ∀ k, 0 ≤ u k) (hv0 : ∀ k, 0 ≤ v k) (hwle : ∀ k, w k ≤ u k + v k)
    (hu : Summable fun k ↦ u k ^ 2) (hv : Summable fun k ↦ v k ^ 2) :
    Real.sqrt (∑' k, w k ^ 2) ≤ Real.sqrt (∑' k, u k ^ 2) + Real.sqrt (∑' k, v k ^ 2) := by
  have hU0 : 0 ≤ ∑' k, u k ^ 2 := tsum_nonneg fun k ↦ sq_nonneg (u k)
  have hV0 : 0 ≤ ∑' k, v k ^ 2 := tsum_nonneg fun k ↦ sq_nonneg (v k)
  have hsw : Summable fun k ↦ w k ^ 2 := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun k ↦ by nlinarith [hw0 k, hwle k, sq_nonneg (u k - v k)]) ((hu.add hv).mul_left 2)
  refine (Real.sqrt_le_sqrt (hsw.tsum_le_of_sum_le fun s ↦ ?_)).trans_eq
    (Real.sqrt_sq (by positivity))
  have hsu := hu.sum_le_tsum s fun _ _ ↦ sq_nonneg _
  have hsv := hv.sum_le_tsum s fun _ _ ↦ sq_nonneg _
  have hcs : ∑ k ∈ s, u k * v k ≤ Real.sqrt (∑' k, u k ^ 2) * Real.sqrt (∑' k, v k ^ 2) :=
    (Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hu0 k) (hv0 k))).symm.trans_le <|
      (Real.sqrt_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq s u v).trans (mul_le_mul hsu hsv
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hU0))).trans_eq (Real.sqrt_mul hU0 _)
  have hsum : ∑ k ∈ s, w k ^ 2 ≤ ∑ k ∈ s, u k ^ 2 + 2 * ∑ k ∈ s, u k * v k + ∑ k ∈ s, v k ^ 2 :=
    (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (hw0 k) (hwle k) 2).trans_eq <| by
      simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_sq, Real.sq_sqrt hU0, Real.sq_sqrt hV0]; linarith

theorem weightedFourierNorm_tangential_le {m : ℕ} (ω : Vec m) (W : ℝ → ℝ)
    {U g f : Torus2Pi m → Vec m} (hU : IsSmoothOnTorus U) (hg : IsSmoothOnTorus g)
    (hsol : ∀ φ : Torus2Pi m, torusDirDeriv ω g φ + f φ = U φ)
    (hsU : Summable fun k ↦ ‖torusVecFourierCoeff U k‖ ^ 2 * W (latticeEuclidNorm k) ^ 2)
    (hsg : Summable fun k ↦
      ‖torusVecFourierCoeff (torusDirDeriv ω g) k‖ ^ 2 * W (latticeEuclidNorm k) ^ 2) :
    weightedFourierNorm W f ≤
      weightedFourierNorm W U + weightedFourierNorm W (torusDirDeriv ω g) := by
  have hsq (h : Torus2Pi m → Vec m) : (fun k : Fin m → ℤ ↦ (‖torusVecFourierCoeff h k‖ *
      |W (latticeEuclidNorm k)|) ^ 2) = fun k ↦ ‖torusVecFourierCoeff h k‖ ^ 2 *
      W (latticeEuclidNorm k) ^ 2 := funext fun _ ↦ by rw [mul_pow, sq_abs]
  simp only [weightedFourierNorm_def, weightedFourierNormSq_def, ← hsq]
  refine weighted_l2_triangle (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun _ ↦ by positivity) (fun k ↦ ?_) ((hsq U).symm ▸ hsU) ((hsq _).symm ▸ hsg)
  rw [show f = U - torusDirDeriv ω g from funext fun φ ↦ eq_sub_of_add_eq' (hsol φ),
    torusVecFourierCoeff_sub hU (hg.torusDirDeriv ω) k, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (abs_nonneg _)

theorem weightedFourierNorm_normal_le {m q : ℕ} (ω : Vec m) {L : Vec q →L[ℝ] Vec q}
    (hL : IsHyperbolicLinearMap L) (W : ℝ → ℝ) {V h : Torus2Pi m → Vec q}
    (hV : IsSmoothOnTorus V) (hh : IsSmoothOnTorus h)
    (hsol : ∀ φ : Torus2Pi m, torusDirDeriv ω h φ - L (h φ) = V φ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y : ℝ, ‖Ring.inverse ((Complex.I * (y : ℂ)) •
      ContinuousLinearMap.id ℂ (Fin q → ℂ) - complexifyCLM L)‖ ≤ C)
    (hsV : Summable fun k ↦ ‖torusVecFourierCoeff V k‖ ^ 2 * W (latticeEuclidNorm k) ^ 2) :
    weightedFourierNorm W h ≤ C * weightedFourierNorm W V := by
  have hle (k) : ‖torusVecFourierCoeff h k‖ ^ 2 * W (latticeEuclidNorm k) ^ 2 ≤
      C ^ 2 * (‖torusVecFourierCoeff V k‖ ^ 2 * W (latticeEuclidNorm k) ^ 2) := by
    rw [normalHomologicalSol_unique ω hL hh hsol, normalHomologicalSol_fourierCoeff ω hL hV k,
      normalHomologicalCoeff_def]
    have hn := (ContinuousLinearMap.le_opNorm _ (torusVecFourierCoeff V k)).trans
      (mul_le_mul_of_nonneg_right (hC (comboFreq ω k)) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2)
      (sq_nonneg _)).trans_eq (by ring)
  simp only [weightedFourierNorm_def, weightedFourierNormSq_def]
  exact (Real.sqrt_le_sqrt (((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle
    (hsV.mul_left _)).tsum_le_tsum hle (hsV.mul_left _)).trans_eq tsum_mul_left)).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC0])

/-- Existence of a uniform resolvent constant $C_L \ge 0$ giving $\|{\bf h}\|_W \le C_L \|V\|_W$
for every weight $W$ and smooth solution $(\partial_\omega - L){\bf h} = V$. -/
theorem exists_weightedFourierNorm_normal_le {m q : ℕ} (ω : Vec m) {L : Vec q →L[ℝ] Vec q}
    (hL : IsHyperbolicLinearMap L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℝ) {V h : Torus2Pi m → Vec q},
      IsSmoothOnTorus V → IsSmoothOnTorus h →
      (∀ φ : Torus2Pi m, torusDirDeriv ω h φ - L (h φ) = V φ) →
      (Summable fun k ↦ ‖torusVecFourierCoeff V k‖ ^ 2 * W (latticeEuclidNorm k) ^ 2) →
      weightedFourierNorm W h ≤ C * weightedFourierNorm W V :=
  let ⟨C, hC0, hC⟩ := exists_bound_norm_resolvent_imaginary_of_isHyperbolic hL
  ⟨C, hC0, fun W _ _ hV hh hsol hsV ↦ weightedFourierNorm_normal_le ω hL W hV hh hsol hC0 hC hsV⟩

/-- Sobolev weight $W_s(r) = (1 + r^2)^{s/2}$. -/
@[expose] noncomputable def sobolevWeight (s r : ℝ) : ℝ := (1 + r ^ 2) ^ (s / 2)
theorem sobolevWeight_def (s r : ℝ) : sobolevWeight s r = (1 + r ^ 2) ^ (s / 2) := rfl
theorem sobolevWeight_pos (s r : ℝ) : 0 < sobolevWeight s r :=
  Real.rpow_pos_of_pos (by positivity) _

theorem summable_sobolevWeight_torusVecFourierCoeff {m p : ℕ} {f : Torus2Pi m → Vec p}
    (hf : IsSmoothOnTorus f) (s : ℝ) :
    Summable fun k : Fin m → ℤ ↦
      ‖torusVecFourierCoeff f k‖ ^ 2 * sobolevWeight s (latticeEuclidNorm k) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_nat_ge s
  let K : ℕ := m + 1; let N : ℕ := K + 2 * M
  obtain ⟨C₀, hC₀⟩ := exists_pow_mul_norm_torusVecFourierCoeff_le hf 0
  obtain ⟨CN, hCN⟩ := exists_pow_mul_norm_torusVecFourierCoeff_le hf N
  have hC₀' (k) : ‖torusVecFourierCoeff f k‖ ≤ C₀ := by simpa only [pow_zero, one_mul] using hC₀ k
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) <| by
    simpa only [K, Fintype.card_fin] using (TauCeti.summable_pi_int_inv_one_add_norm_pow
      (d := Fin m)).mul_left (C₀ * ((m : ℝ) + 1) ^ M * (2 ^ N * (C₀ + CN)))
  have hWsq : sobolevWeight s (latticeEuclidNorm k) ^ 2 = (1 + latticeEuclidNormSq k) ^ s := by
    rw [sobolevWeight_def, latticeEuclidNorm_sq, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith [latticeEuclidNormSq_nonneg k]),
      Nat.cast_ofNat, div_mul_cancel₀ s (two_ne_zero (α := ℝ))]
  have hpow : (1 + latticeEuclidNormSq k) ^ s ≤ ((m : ℝ) + 1) ^ M * (1 + ‖k‖) ^ (2 * M) := by
    have hbase : 1 + latticeEuclidNormSq k ≤ ((m : ℝ) + 1) * (1 + ‖k‖) ^ 2 := by
      nlinarith [latticeEuclidNormSq_le_card_mul_norm_sq k, norm_nonneg k, sq_nonneg (‖k‖ - 1),
        show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    exact (((Real.rpow_le_rpow_of_exponent_le (by linarith [latticeEuclidNormSq_nonneg k])
      hM).trans_eq (Real.rpow_natCast _ M)).trans
      (pow_le_pow_left₀ (by linarith [latticeEuclidNormSq_nonneg k]) hbase M)).trans_eq
      (by rw [mul_pow, ← pow_mul, mul_comm 2 M])
  have hp : (1 + ‖k‖) ^ N ≤ 2 ^ N * (1 + ‖k‖ ^ N) := by
    rcases le_total ‖k‖ 1 with hk | hk
    · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖k‖ ≤ 2) N).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖k‖ ≤ 2 * ‖k‖) N).trans <| by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hdecay : (1 + ‖k‖) ^ N * ‖torusVecFourierCoeff f k‖ ≤ 2 ^ N * (C₀ + CN) :=
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans <| by
      rw [show 2 ^ N * (1 + ‖k‖ ^ N) * ‖torusVecFourierCoeff f k‖ = 2 ^ N *
        (‖torusVecFourierCoeff f k‖ + ‖k‖ ^ N * ‖torusVecFourierCoeff f k‖) by ring]
      gcongr; exacts [hC₀' k, hCN k]
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀' 0)
  have hpow_nn : 0 ≤ (1 + latticeEuclidNormSq k) ^ s :=
    Real.rpow_nonneg (by linarith [latticeEuclidNormSq_nonneg k]) s
  rw [le_mul_inv_iff₀ (by positivity)]
  calc ‖torusVecFourierCoeff f k‖ ^ 2 * sobolevWeight s (latticeEuclidNorm k) ^ 2 * (1 + ‖k‖) ^ K
      = (‖torusVecFourierCoeff f k‖ * (1 + latticeEuclidNormSq k) ^ s) *
          (‖torusVecFourierCoeff f k‖ * (1 + ‖k‖) ^ K) := by rw [hWsq]; ring
    _ ≤ (C₀ * (((m : ℝ) + 1) ^ M * (1 + ‖k‖) ^ (2 * M))) *
          (‖torusVecFourierCoeff f k‖ * (1 + ‖k‖) ^ K) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hC₀' k) hpow hpow_nn hC₀_nn) (by positivity)
    _ = C₀ * ((m : ℝ) + 1) ^ M * ((1 + ‖k‖) ^ N * ‖torusVecFourierCoeff f k‖) := by
        rw [show (1 + ‖k‖) ^ N = (1 + ‖k‖) ^ (2 * M) * (1 + ‖k‖) ^ K from
          (pow_add (1 + ‖k‖) K (2 * M)).trans (mul_comm _ _)]; ring
    _ ≤ C₀ * ((m : ℝ) + 1) ^ M * (2 ^ N * (C₀ + CN)) :=
        mul_le_mul_of_nonneg_left hdecay (mul_nonneg hC₀_nn (by positivity))

/-! ### 4. Normal forms, truncated Fourier series, and Corollary `\ref{normalformcorollary}` -/

/-- The finite Euclidean lattice ball $\{k \in \mathbb{Z}^m : |k| \le K\}$. -/
@[expose] def euclidBall (m K : ℕ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)).filter
    fun k ↦ ∑ i, (k i) ^ 2 ≤ (K : ℤ) ^ 2
theorem mem_euclidBall_iff {m K : ℕ} (k : Fin m → ℤ) :
    k ∈ euclidBall m K ↔ latticeEuclidNorm k ≤ K := by
  have hsq : ∑ i, (k i) ^ 2 ≤ (K : ℤ) ^ 2 ↔ latticeEuclidNorm k ≤ K := by
    rw [latticeEuclidNorm_def, Real.sqrt_le_iff]
    exact ⟨fun h ↦ ⟨Nat.cast_nonneg K, by rw [latticeEuclidNormSq_def]; exact_mod_cast h⟩,
      fun ⟨_, h⟩ ↦ by rw [latticeEuclidNormSq_def] at h; exact_mod_cast h⟩
  simp only [euclidBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, hsq]
  refine ⟨fun h ↦ h.2, fun hk ↦ ⟨fun i ↦ ?_, hk⟩⟩
  have hi := (Int.norm_eq_abs _ ▸ norm_le_pi_norm k i).trans
    ((norm_le_latticeEuclidNorm k).trans hk)
  exact ⟨by exact_mod_cast (abs_le.1 hi).1, by exact_mod_cast (abs_le.1 hi).2⟩
theorem neg_mem_euclidBall {m K : ℕ} {k : Fin m → ℤ} :
    -k ∈ euclidBall m K ↔ k ∈ euclidBall m K := by
  simp only [mem_euclidBall_iff, latticeEuclidNorm_neg]

/-- A vector field ${\bf f}$ on `Torus2Pi m` is in normal form to order $K \in \mathbb{N} \cup
\{\infty\}$ when every non-resonant Fourier mode $k$ ($\langle \omega, k \rangle \neq 0$) with
$|k| \le K$ vanishes. -/
@[expose] def IsNormalFormToOrder {m : ℕ} (f : Torus2Pi m → Vec m) (ω : Vec m) (K : ℕ∞) : Prop :=
  ∀ k : Fin m → ℤ, comboFreq ω k ≠ 0 → (∀ n : ℕ, K = (n : ℕ∞) → latticeEuclidNorm k ≤ n) →
    torusVecFourierCoeff f k = 0
theorem isNormalFormToOrder_def {m : ℕ} (f : Torus2Pi m → Vec m) (ω : Vec m) (K : ℕ∞) :
    IsNormalFormToOrder f ω K ↔ ∀ k : Fin m → ℤ, comboFreq ω k ≠ 0 →
      (∀ n : ℕ, K = (n : ℕ∞) → latticeEuclidNorm k ≤ n) → torusVecFourierCoeff f k = 0 := Iff.rfl
@[simp] theorem isNormalFormToOrder_coe {m : ℕ} (f : Torus2Pi m → Vec m) (ω : Vec m) (N : ℕ) :
    IsNormalFormToOrder f ω (N : ℕ∞) ↔ ∀ k : Fin m → ℤ, comboFreq ω k ≠ 0 →
      latticeEuclidNorm k ≤ N → torusVecFourierCoeff f k = 0 :=
  forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    imp_congr ⟨fun h ↦ h N rfl, fun h _ hn ↦ by cases Nat.cast_inj.1 hn; exact h⟩ Iff.rfl
@[simp] theorem isNormalFormToOrder_top {m : ℕ} (f : Torus2Pi m → Vec m) (ω : Vec m) :
    IsNormalFormToOrder f ω (⊤ : ℕ∞) ↔
      ∀ k : Fin m → ℤ, comboFreq ω k ≠ 0 → torusVecFourierCoeff f k = 0 :=
  forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    ⟨fun h ↦ h fun _ hn ↦ absurd hn WithTop.top_ne_coe, fun h _ ↦ h⟩
theorem isNormalFormToOrder_mono {m : ℕ} {f : Torus2Pi m → Vec m} {ω : Vec m} {K₁ K₂ : ℕ∞}
    (hK : K₁ ≤ K₂) (hf : IsNormalFormToOrder f ω K₂) : IsNormalFormToOrder f ω K₁ :=
  fun k hω h1 ↦ hf k hω fun n hn ↦ by
    subst hn; rcases WithTop.le_coe_iff.1 hK with ⟨n₁, rfl, hn₁⟩
    exact (h1 n₁ rfl).trans (Nat.cast_le.2 hn₁)

private theorem finSum_spec {m p : ℕ} (s : Finset (Fin m → ℤ)) (c : (Fin m → ℤ) → (Fin p → ℂ))
    (hc0 : ∀ k ∉ s, c k = 0) (hconj : ∀ k, c (-k) = star (c k)) :
    IsSmoothOnTorus (fun φ j ↦ (∑ k ∈ s, c k j * torusFourierMonomial k φ).re) ∧ ∀ k,
      torusVecFourierCoeff (fun φ j ↦ (∑ r ∈ s, c r j * torusFourierMonomial r φ).re) k = c k := by
  have heq : (fun φ j ↦ (∑ k ∈ s, c k j * torusFourierMonomial k φ).re) = fun φ j ↦
      (∑' k, c k j * torusFourierMonomial k φ).re := funext fun φ ↦ funext fun j ↦ by
    rw [tsum_eq_sum (s := s) fun k hk ↦ by rw [hc0 k hk, Pi.zero_apply, zero_mul]]
  simpa only [← heq] using tsum_torusVecFourier_isSmoothOnTorus_of_bounded (fun N ↦
    ⟨∑ r ∈ s, ‖r‖ ^ N * ‖c r‖, fun k ↦ by
      have hnn r : 0 ≤ ‖r‖ ^ N * ‖c r‖ := by positivity
      exact if hk : k ∈ s then Finset.single_le_sum (fun r _ ↦ hnn r) hk else by
        rw [hc0 k hk, norm_zero, mul_zero]; exact Finset.sum_nonneg fun r _ ↦ hnn r⟩) hconj

/-- Truncated Fourier series ${\bf f}^K(\phi) = \sum_{|k| \le K} f_k e^{i \langle k, \phi \rangle}$
of a real torus vector field. -/
@[expose] noncomputable def truncatedVecFourierSeries {m p : ℕ} (f : Torus2Pi m → Vec p) (K : ℕ)
    (φ : Torus2Pi m) (j : Fin p) : ℝ :=
  (∑ k ∈ euclidBall m K, torusVecFourierCoeff f k j * torusFourierMonomial k φ).re

private theorem trunc_spec {m p : ℕ} (f : Torus2Pi m → Vec p) (K : ℕ) :
    IsSmoothOnTorus (truncatedVecFourierSeries f K) ∧ ∀ k, torusVecFourierCoeff
      (truncatedVecFourierSeries f K) k = if latticeEuclidNorm k ≤ K then
      torusVecFourierCoeff f k else 0 := by
  let c k := if k ∈ euclidBall m K then torusVecFourierCoeff f k else 0
  have h := finSum_spec (euclidBall m K) c (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)
    fun k ↦ by by_cases hk : k ∈ euclidBall m K <;> simp only [c, hk, neg_mem_euclidBall,
      ↓reduceIte, torusVecFourierCoeff_conj_neg, star_zero]
  have hfun : truncatedVecFourierSeries f K =
      fun φ j ↦ (∑ k ∈ euclidBall m K, c k j * torusFourierMonomial k φ).re :=
    funext fun _ ↦ funext fun _ ↦ congrArg Complex.re <| Finset.sum_congr rfl fun k hk ↦ by
      simp only [c, hk, ↓reduceIte]
  rw [← hfun] at h; exact ⟨h.1, fun k ↦ by rw [h.2 k]; simp only [c, mem_euclidBall_iff]⟩
theorem isSmoothOnTorus_truncatedVecFourierSeries {m p : ℕ} (f : Torus2Pi m → Vec p) (K : ℕ) :
    IsSmoothOnTorus (truncatedVecFourierSeries f K) := (trunc_spec f K).1
theorem torusVecFourierCoeff_truncatedVecFourierSeries {m p : ℕ} (f : Torus2Pi m → Vec p) (K k) :
    torusVecFourierCoeff (truncatedVecFourierSeries f K) k =
      if latticeEuclidNorm k ≤ K then torusVecFourierCoeff f k else 0 := (trunc_spec f K).2 k

/-- Remark on resonant combination angles: ${\bf f}$ is in normal form to order $K$ if and only
if its truncated Fourier series ${\bf f}^K$ depends only on resonant combination angles
(equivalently, $\partial_\omega {\bf f}^K = 0$). -/
theorem isNormalFormToOrder_iff_torusDirDeriv_truncated_eq_zero {m : ℕ}
    (f : Torus2Pi m → Vec m) (ω : Vec m) (K : ℕ) :
    IsNormalFormToOrder f ω (K : ℕ∞) ↔ torusDirDeriv ω (truncatedVecFourierSeries f K) = 0 := by
  have hsm := isSmoothOnTorus_truncatedVecFourierSeries f K; rw [isNormalFormToOrder_coe]
  refine ⟨fun hf ↦ eq_of_torusVecFourierCoeff_eq (hsm.torusDirDeriv ω) (isSmoothOnTorus_const 0)
    fun k ↦ ?_, fun h0 k hω hk ↦ ?_⟩
  · rw [torusVecFourierCoeff_torusDirDeriv ω hsm k, torusVecFourierCoeff_truncatedVecFourierSeries,
      torusVecFourierCoeff_zero]
    by_cases hω : comboFreq ω k = 0
    · simp only [hω, Complex.ofReal_zero, mul_zero, zero_smul]
    · by_cases hk : latticeEuclidNorm k ≤ K <;> simp only [hk, ↓reduceIte, smul_zero]
      rw [hf k hω hk, smul_zero]
  · have hc := congrArg (fun g ↦ torusVecFourierCoeff g k) h0
    rw [torusVecFourierCoeff_torusDirDeriv ω hsm k, torusVecFourierCoeff_truncatedVecFourierSeries,
      torusVecFourierCoeff_zero] at hc
    simp only [hk, ↓reduceIte, smul_eq_zero] at hc
    exact hc.resolve_left (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hω))

/-- Fourier coefficients of the finite trigonometric gauge ${\bf g}$ canceling non-resonant
modes of $U$ up to order $K$. -/
@[expose] noncomputable def normalFormGaugeCoeff {m : ℕ} (ω : Vec m) (U : Torus2Pi m → Vec m)
    (K : ℕ) (k : Fin m → ℤ) : Fin m → ℂ :=
  if comboFreq ω k ≠ 0 ∧ latticeEuclidNorm k ≤ K then
    (Complex.I * (comboFreq ω k : ℂ))⁻¹ • torusVecFourierCoeff U k else 0

/-- Finite trigonometric gauge ${\bf g}$ putting ${\bf f} = U - \partial_\omega {\bf g}$ into
normal form to order $K$. -/
@[expose] noncomputable def normalFormGauge {m : ℕ} (ω : Vec m) (U : Torus2Pi m → Vec m) (K : ℕ)
    (φ : Torus2Pi m) (j : Fin m) : ℝ :=
  (∑ k ∈ euclidBall m K, normalFormGaugeCoeff ω U K k j * torusFourierMonomial k φ).re

private theorem gauge_spec {m : ℕ} (ω : Vec m) (U : Torus2Pi m → Vec m) (K : ℕ) :
    IsSmoothOnTorus (normalFormGauge ω U K) ∧ ∀ k : Fin m → ℤ,
      torusVecFourierCoeff (normalFormGauge ω U K) k = normalFormGaugeCoeff ω U K k :=
  finSum_spec (euclidBall m K) (normalFormGaugeCoeff ω U K)
    (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd ((mem_euclidBall_iff k).2 h.2) hk) fun k ↦ by
      by_cases hk : comboFreq ω k ≠ 0 ∧ latticeEuclidNorm k ≤ K <;>
        simp only [normalFormGaugeCoeff, comboFreq_neg, neg_ne_zero,
          latticeEuclidNorm_neg] <;> split_ifs with h <;>
        try first | exact absurd hk h | exact absurd h hk | simp only [star_zero]
      rw [torusVecFourierCoeff_conj_neg]
      ext j; simp only [Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.star_def, map_mul,
        map_inv₀, Complex.conj_I, Complex.ofReal_neg, Complex.conj_ofReal, mul_neg, neg_mul]
theorem isSmoothOnTorus_normalFormGauge {m : ℕ} (ω : Vec m) (U : Torus2Pi m → Vec m) (K : ℕ) :
    IsSmoothOnTorus (normalFormGauge ω U K) := (gauge_spec ω U K).1
theorem torusVecFourierCoeff_normalFormGauge {m : ℕ} (ω : Vec m) (U : Torus2Pi m → Vec m) (K k) :
    torusVecFourierCoeff (normalFormGauge ω U K) k = normalFormGaugeCoeff ω U K k :=
  (gauge_spec ω U K).2 k
theorem tangentialHomologicalSol_normalFormGauge_fourierCoeff {m : ℕ} (ω : Vec m)
    {U : Torus2Pi m → Vec m} (hU : IsSmoothOnTorus U) (K : ℕ) (k : Fin m → ℤ) :
    torusVecFourierCoeff (tangentialHomologicalSol ω U (normalFormGauge ω U K)) k =
      if comboFreq ω k ≠ 0 ∧ latticeEuclidNorm k ≤ K then 0 else torusVecFourierCoeff U k := by
  rw [tangentialHomologicalSol_fourierCoeff ω hU (isSmoothOnTorus_normalFormGauge ω U K) k,
    tangentialHomologicalCoeff_def, torusVecFourierCoeff_normalFormGauge, normalFormGaugeCoeff]
  split_ifs with h
  · rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.2 h.1)), one_smul, sub_self]
  · rw [smul_zero, sub_zero]
theorem tangentialHomologicalSol_normalFormGauge_isNormalFormToOrder {m : ℕ} (ω : Vec m)
    {U : Torus2Pi m → Vec m} (hU : IsSmoothOnTorus U) (K : ℕ) :
    IsNormalFormToOrder (tangentialHomologicalSol ω U (normalFormGauge ω U K)) ω (K : ℕ∞) := by
  rw [isNormalFormToOrder_coe]; intro k hω hk
  simp only [tangentialHomologicalSol_normalFormGauge_fourierCoeff ω hU K k, hω, hk, ne_eq,
    not_false_eq_true, and_self, ↓reduceIte]

/-- For any finite order $K \in \mathbb{N}$, the smooth gauge ${\bf g}_j$ can be chosen so that
the solution ${\bf f}_j$ to $\partial_\omega {\bf g}_j + {\bf f}_j = U_j$ is in normal form to
order $K$. -/
theorem normalformcorollary {m : ℕ} (ω : Vec m) {U : Torus2Pi m → Vec m}
    (hU : IsSmoothOnTorus U) (K : ℕ) :
    ∃ g f : Torus2Pi m → Vec m, IsSmoothOnTorus g ∧ IsSmoothOnTorus f ∧
      (∀ φ : Torus2Pi m, torusDirDeriv ω g φ + f φ = U φ) ∧
      IsNormalFormToOrder f ω (K : ℕ∞) :=
  let g := normalFormGauge ω U K; have hg := isSmoothOnTorus_normalFormGauge ω U K
  ⟨g, tangentialHomologicalSol ω U g, hg, isSmoothOnTorus_tangentialHomologicalSol ω hU hg,
    tangentialHomologicalSol_spec ω hU hg,
    tangentialHomologicalSol_normalFormGauge_isNormalFormToOrder ω hU K⟩

/-! ### 5. Time-averaging along the linear torus flow -/

theorem torusFourierMonomial_add_torusCoe_smul {m : ℕ} (k : Fin m → ℤ)
    (φ : Torus2Pi m) (ω : Vec m) (t : ℝ) :
    torusFourierMonomial k (φ + torusCoe (t • ω)) =
      torusFourierMonomial k φ * Complex.exp (Complex.I * ((comboFreq ω k : ℂ) * t)) := by
  obtain ⟨x, rfl⟩ := surjective_torusCoe φ
  rw [← torusCoe_add, torusFourierMonomial_torusCoe, torusFourierMonomial_torusCoe,
    ← Complex.exp_add, ← mul_add]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
    comboFreq_def, Complex.ofReal_sum, Complex.ofReal_intCast, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem tendsto_timeAvg_torusFourierMonomial {m : ℕ} (c : ℂ) (k : Fin m → ℤ)
    (φ : Torus2Pi m) (ω : Vec m) :
    Filter.Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T,
        c * torusFourierMonomial k (φ + torusCoe (t • ω))) Filter.atTop
      (nhds (if comboFreq ω k = 0 then c * torusFourierMonomial k φ else 0)) := by
  rw [show (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, c * torusFourierMonomial k
      (φ + torusCoe (t • ω))) = fun T : ℝ ↦ (c * torusFourierMonomial k φ) *
      ((T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ((comboFreq ω k : ℂ) * t))) from
    funext fun _ ↦ by simp only [torusFourierMonomial_add_torusCoe_smul, ← mul_assoc,
      intervalIntegral.integral_const_mul]; ring]
  have ht := (tendsto_timeAvg_cexp_mul (comboFreq ω k)).const_mul (c * torusFourierMonomial k φ)
  by_cases hω : comboFreq ω k = 0 <;> simp only [hω, ↓reduceIte, mul_one, mul_zero] at ht ⊢ <;>
    exact ht

theorem tendsto_timeAvg_torusFourier {m : ℕ} {f : Torus2Pi m → ℂ} (hf : IsSmoothOnTorus f)
    (φ : Torus2Pi m) (ω : Vec m) :
    Filter.Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, f (φ + torusCoe (t • ω)))
      Filter.atTop (nhds (∑' k : Fin m → ℤ,
        if comboFreq ω k = 0 then torusFourierCoeff f k * torusFourierMonomial k φ else 0)) := by
  let g (k : Fin m → ℤ) (t : ℝ) :=
    torusFourierCoeff f k * torusFourierMonomial k (φ + torusCoe (t • ω))
  have hs : Summable fun k : Fin m → ℤ ↦ ‖torusFourierCoeff f k‖ := by
    simpa only [torusFourierCoeff_def, pow_zero, mul_one] using
      TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow
        (comp_toUnitTorus_mem_smoothFunctions hf) le_rfl 0
  have hgc (k : Fin m → ℤ) : Continuous (g k) :=
    Continuous.congr (by fun_prop : Continuous fun t : ℝ ↦
      (torusFourierCoeff f k * torusFourierMonomial k φ) *
        Complex.exp (Complex.I * ((comboFreq ω k : ℂ) * t))) fun t ↦ by
      simp only [g, torusFourierMonomial_add_torusCoe_smul, mul_assoc]
  have hswap (T : ℝ) (hT : 0 < T) : (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, f (φ + torusCoe (t • ω)) =
      ∑' k : Fin m → ℤ, (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, g k t := by
    rw [show (fun t : ℝ ↦ f (φ + torusCoe (t • ω))) = fun t ↦ ∑' k, g k t from funext fun t ↦
      (hasSum_torusFourier_of_isSmoothOnTorus hf (φ + torusCoe (t • ω))).tsum_eq.symm,
      intervalIntegral.integral_of_le hT.le, (MeasureTheory.integral_tsum_of_summable_integral_norm
        (fun k ↦ (hgc k).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (by simp only [g, norm_mul, norm_torusFourierMonomial, mul_one,
          MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT.le,
          sub_zero]; exact hs.mul_left T)).symm, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [intervalIntegral.integral_of_le hT.le]
  refine (tendsto_tsum_of_dominated_convergence (bound := fun k ↦ ‖torusFourierCoeff f k‖)
    hs (fun k ↦ tendsto_timeAvg_torusFourierMonomial _ k φ ω) ?_).congr'
      (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT; exact (hswap T hT).symm)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT k
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
    (C := ‖torusFourierCoeff f k‖) (f := g k) fun _ _ ↦ by
      simp only [g, norm_mul, norm_torusFourierMonomial, mul_one, le_rfl]
  rw [sub_zero, abs_of_pos hT] at hle
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hT.le)).trans_eq (by field_simp [hT.ne'])

theorem tendsto_timeAvg_torusVecFourier {m p : ℕ} {f : Torus2Pi m → Vec p}
    (hf : IsSmoothOnTorus f) (φ : Torus2Pi m) (ω : Vec m) :
    Filter.Tendsto (fun T : ℝ ↦ (T : ℝ)⁻¹ • ∫ t in (0 : ℝ)..T, f (φ + torusCoe (t • ω)))
      Filter.atTop (nhds (fun j : Fin p ↦ (∑' k : Fin m → ℤ,
        if comboFreq ω k = 0 then torusVecFourierCoeff f k j * torusFourierMonomial k φ
        else 0).re)) ∧
    ∀ j : Fin p, (∑' k : Fin m → ℤ, if comboFreq ω k = 0 then
      torusVecFourierCoeff f k j * torusFourierMonomial k φ else 0).im = 0 := by
  have hf_cont : Continuous (fun t : ℝ ↦ f (φ + torusCoe (t • ω))) :=
    (continuous_of_isSmoothOnTorus hf).comp (continuous_const.add
      (isOpenQuotientMap_torusCoe.continuous.comp (continuous_id.smul continuous_const)))
  have ht (j : Fin p) := (tendsto_timeAvg_torusFourier (ofReal_smooth hf j) φ ω).congr
    fun T : ℝ ↦ (by
      have hi := Complex.ofRealCLM.intervalIntegral_comp_comm
        ((continuous_pi_iff.1 hf_cont j).intervalIntegrable (μ := MeasureTheory.volume) 0 T)
      change (T : ℂ)⁻¹ * ∫ t in 0..T, Complex.ofRealCLM (f (φ + torusCoe (t • ω)) j) = _
      rw [hi]; simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_inv] :
      (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, (f (φ + torusCoe (t • ω)) j : ℂ) =
        (((T : ℝ)⁻¹ * ∫ t in (0 : ℝ)..T, f (φ + torusCoe (t • ω)) j : ℝ) : ℂ))
  refine ⟨tendsto_pi_nhds.2 fun j ↦ ?_, fun j ↦ by
    simp only [torusVecFourierCoeff_apply]
    exact tendsto_nhds_unique ((Complex.continuous_im.continuousAt.tendsto.comp (ht j)).congr
      fun _ ↦ Complex.ofReal_im _) tendsto_const_nhds⟩
  let P : Vec p →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j
  have hcomp (T : ℝ) : ((T : ℝ)⁻¹ • ∫ t in (0 : ℝ)..T, f (φ + torusCoe (t • ω))) j =
      (T : ℝ)⁻¹ * ∫ t in (0 : ℝ)..T, f (φ + torusCoe (t • ω)) j := by
    change (T : ℝ)⁻¹ * P (∫ t in (0 : ℝ)..T, f (φ + torusCoe (t • ω))) = _
    rw [← P.intervalIntegral_comp_comm (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 T)]
    rfl
  simpa only [hcomp, Function.comp_def, Complex.ofReal_re, torusVecFourierCoeff_apply] using
    Complex.continuous_re.continuousAt.tendsto.comp (ht j)

/-! ### 6. Theorem `\ref{sloppythm}` and non-degenerate limit-cycle witness -/

private theorem iterInhomogeneity_congr_lt {m M : ℕ} (F_coeff : ℕ → Vec M → Vec M)
    {e₁ e₂ : ℕ → Torus2Pi m → Vec M} {f₁ f₂ : ℕ → Torus2Pi m → Vec m} {j : ℕ}
    (he : ∀ r < j, e₁ r = e₂ r) (hf : ∀ r < j, f₁ r = f₂ r) :
    iterInhomogeneity F_coeff e₁ f₁ j = iterInhomogeneity F_coeff e₂ f₂ j := by
  funext φ; simp only [iterInhomogeneity_def]; congr 2; funext ε
  have hs {E : Type} [AddCommMonoid E] [Module ℝ E] {u₁ u₂ : ℕ → Torus2Pi m → E}
      (hu : ∀ r < j, u₁ r = u₂ r) (ψ) :
      ∑ r ∈ Finset.range j, ε ^ r • u₁ r ψ = ∑ r ∈ Finset.range j, ε ^ r • u₂ r ψ :=
    Finset.sum_congr rfl fun r hr ↦ by rw [hu r (Finset.mem_range.1 hr)]
  simp only [hs he φ, hs hf φ, funext (hs he)]

private noncomputable def iterHomologicalStep {m M : ℕ} (F_coeff : ℕ → Vec M → Vec M)
    (e₀ : Torus2Pi m → Vec M) (ω : Vec m) (N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M))
    (L : Vec (M - m) →L[ℝ] Vec (M - m))
    (chooseG : ℕ → (Torus2Pi m → Vec m) → (Torus2Pi m → Vec m)) :
    ℕ → ℕ → (Torus2Pi m → Vec M) × (Torus2Pi m → Vec m)
  | 0, r => if r = 0 then (e₀, fun _ ↦ ω) else (0, 0)
  | n + 1, r => if r = n + 1 then
      let prev := iterHomologicalStep F_coeff e₀ ω N L chooseG n
      let G := iterInhomogeneity F_coeff (fun s ↦ (prev s).1) (fun s ↦ (prev s).2) (n + 1)
      let U := tangentialHomologicalRHS e₀ N G; let g := chooseG (n + 1) U
      (fun φ ↦ torusDeriv e₀ φ (g φ) + N φ (normalHomologicalSol ω L
        (normalHomologicalRHS e₀ N G) φ), tangentialHomologicalSol ω U g)
    else iterHomologicalStep F_coeff e₀ ω N L chooseG n r

private theorem iterHomologicalStep_stabilize {m M : ℕ} (F_coeff : ℕ → Vec M → Vec M)
    (e₀ : Torus2Pi m → Vec M) (ω : Vec m) (N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M))
    (L : Vec (M - m) →L[ℝ] Vec (M - m))
    (chooseG : ℕ → (Torus2Pi m → Vec m) → (Torus2Pi m → Vec m)) {n k : ℕ} (hkn : k ≤ n) :
    iterHomologicalStep F_coeff e₀ ω N L chooseG n k =
      iterHomologicalStep F_coeff e₀ ω N L chooseG k k := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero hkn; rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hk; · rfl
    change (if k = n + 1 then _ else iterHomologicalStep F_coeff e₀ ω N L chooseG n k) = _
    simp only [Nat.ne_of_lt hk, ↓reduceIte]; exact ih (Nat.lt_succ_iff.1 hk)

private theorem iterHomologicalRec_aux {m M : ℕ} {F_coeff : ℕ → Vec M → Vec M}
    {e₀ : Torus2Pi m → Vec M} {ω : Vec m} {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)}
    {L : Vec (M - m) →L[ℝ] Vec (M - m)} (hF : ∀ r : ℕ, ContDiff ℝ (⊤ : ℕ∞) (F_coeff r))
    (hnh : IsNormallyHyperbolicImmersionWith (F_coeff 0) e₀ ω N L)
    (chooseG : ℕ → (Torus2Pi m → Vec m) → (Torus2Pi m → Vec m))
    (hchooseG : ∀ j, 1 ≤ j → ∀ U, IsSmoothOnTorus U → IsSmoothOnTorus (chooseG j U)) :
    let e_coeff := fun j ↦ (iterHomologicalStep F_coeff e₀ ω N L chooseG j j).1
    let f_coeff := fun j ↦ (iterHomologicalStep F_coeff e₀ ω N L chooseG j j).2
    let U_of := fun j ↦ tangentialHomologicalRHS e₀ N (iterInhomogeneity F_coeff e_coeff f_coeff j)
    let h_coeff := fun j ↦ normalHomologicalSol ω L
      (normalHomologicalRHS e₀ N (iterInhomogeneity F_coeff e_coeff f_coeff j))
    ∀ j, (IsSmoothOnTorus (e_coeff j) ∧ IsSmoothOnTorus (f_coeff j)) ∧
      (1 ≤ j → IsSmoothOnTorus (h_coeff j) ∧
        e_coeff j = (fun φ ↦ torusDeriv e₀ φ (chooseG j (U_of j) φ) + N φ (h_coeff j φ)) ∧
        f_coeff j = tangentialHomologicalSol ω (U_of j) (chooseG j (U_of j)) ∧
        linearizedConjugacyOp (F_coeff 0) e₀ ω (e_coeff j) (f_coeff j) =
          iterInhomogeneity F_coeff e_coeff f_coeff j) := by
  intro e_coeff f_coeff U_of h_coeff j
  obtain ⟨⟨hm, hemb, hconj, hN, htrans, hflow⟩, hL⟩ := hnh
  have hpde := (variationalparametrisation hemb.1 hconj hN).1 hflow
  have hsucc (n : ℕ) : iterHomologicalStep F_coeff e₀ ω N L chooseG (n + 1) (n + 1) =
      (fun φ ↦ torusDeriv e₀ φ (chooseG (n + 1) (U_of (n + 1)) φ) + N φ (h_coeff (n + 1) φ),
        tangentialHomologicalSol ω (U_of (n + 1)) (chooseG (n + 1) (U_of (n + 1)))) := by
    dsimp only [iterHomologicalStep]
    have hstab {r} (hr : r < n + 1) :=
      iterHomologicalStep_stabilize F_coeff e₀ ω N L chooseG (Nat.lt_succ_iff.1 hr)
    have hG_eq := iterInhomogeneity_congr_lt F_coeff (j := n + 1)
      (fun _ hr ↦ congrArg Prod.fst (hstab hr)) (fun _ hr ↦ congrArg Prod.snd (hstab hr))
    simp only [↓reduceIte, hG_eq]; rfl
  induction j using Nat.strong_induction_on with | ind j ih =>
  rcases j with _ | n
  · exact ⟨⟨by simpa only [e_coeff, iterHomologicalStep, ↓reduceIte] using hemb.1,
      isSmoothOnTorus_const ω⟩, fun hj ↦ absurd hj (by decide)⟩
  · have hG := isSmoothOnTorus_iterInhomogeneity (fun r _ ↦ hF r)
      (fun r hr ↦ (ih r hr).1.1) (fun r hr ↦ (ih r hr).1.2)
    have hU := isSmoothOnTorus_tangentialHomologicalRHS hm hemb.1 hN htrans hG
    have hV := isSmoothOnTorus_normalHomologicalRHS hm hemb.1 hN htrans hG
    have hg := hchooseG (n + 1) (Nat.succ_pos n) (U_of (n + 1)) hU
    have hh := isSmoothOnTorus_normalHomologicalSol ω hL hV
    have he_eq : e_coeff (n + 1) = _ := congrArg Prod.fst (hsucc n)
    have hf_eq : f_coeff (n + 1) = _ := congrArg Prod.snd (hsucc n)
    refine ⟨⟨he_eq ▸ (hemb.1.torusDeriv.clm_apply hg).add (hN.clm_apply hh),
      hf_eq ▸ isSmoothOnTorus_tangentialHomologicalSol ω hU hg⟩,
      fun _ ↦ ⟨hh, he_eq, hf_eq, funext fun φ ↦ ?_⟩⟩
    rw [he_eq, hf_eq, linearizedConjugacyOp_eq_iff_homological hm (hemb.1.of_le (by simp))
      ((hF 0).differentiable (by simp)) hconj (hN.differentiable (by simp)) htrans hpde
      (lift_diff hg) (lift_diff hh) _ _ φ]
    exact ⟨tangentialHomologicalSol_spec ω hU hg φ,
      congrFun (normalHomologicalSol_spec ω hL hV) φ⟩

/-- Inductive solvability and normal-form reduction for an immersed reducible normally
hyperbolic torus:
(i) inductive smooth solutions $(e_j, {\bf f}_j)$ to $\mathfrak{c}(e_j, {\bf f}_j) = {\bf G}_j$
exist for all $j \ge 1$;
(ii) the tangential component ${\bf g}_j$ of each $e_j$ can be chosen freely as any smooth
torus vector field, while given lower iterates $r < j$, the normal component ${\bf h}_j$ is
uniquely determined; and
(iii) ${\bf g}_j$ can be chosen inductively so that ${\bf f}_j$ is in normal form to arbitrary
finite order $K_j$ for every $j \ge 1$. -/
theorem sloppythm {m M : ℕ} {F_coeff : ℕ → Vec M → Vec M} {e₀ : Torus2Pi m → Vec M}
    {ω : Vec m} {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)} {L : Vec (M - m) →L[ℝ] Vec (M - m)}
    (hF : ∀ r : ℕ, ContDiff ℝ (⊤ : ℕ∞) (F_coeff r))
    (hnh : IsNormallyHyperbolicImmersionWith (F_coeff 0) e₀ ω N L) :
    (∃ e_coeff f_coeff, e_coeff 0 = e₀ ∧ f_coeff 0 = (fun _ ↦ ω) ∧
      (∀ j, IsSmoothOnTorus (e_coeff j) ∧ IsSmoothOnTorus (f_coeff j)) ∧ ∀ j, 1 ≤ j →
        linearizedConjugacyOp (F_coeff 0) e₀ ω (e_coeff j) (f_coeff j) =
          iterInhomogeneity F_coeff e_coeff f_coeff j) ∧
    ((∀ g_coeff : ℕ → Torus2Pi m → Vec m, (∀ j, 1 ≤ j → IsSmoothOnTorus (g_coeff j)) →
        ∃ e_coeff f_coeff, ∃ h_coeff : ℕ → Torus2Pi m → Vec (M - m),
          e_coeff 0 = e₀ ∧ f_coeff 0 = (fun _ ↦ ω) ∧
          (∀ j, IsSmoothOnTorus (e_coeff j) ∧ IsSmoothOnTorus (f_coeff j)) ∧ ∀ j, 1 ≤ j →
            IsSmoothOnTorus (h_coeff j) ∧
            e_coeff j = (fun φ ↦ torusDeriv e₀ φ (g_coeff j φ) + N φ (h_coeff j φ)) ∧
            linearizedConjugacyOp (F_coeff 0) e₀ ω (e_coeff j) (f_coeff j) =
              iterInhomogeneity F_coeff e_coeff f_coeff j) ∧
      (∀ j, 1 ≤ j → ∀ e_coeff f_coeff,
        (∀ r < j, IsSmoothOnTorus (e_coeff r) ∧ IsSmoothOnTorus (f_coeff r)) →
        let h_star := normalHomologicalSol ω L
          (normalHomologicalRHS e₀ N (iterInhomogeneity F_coeff e_coeff f_coeff j))
        IsSmoothOnTorus h_star ∧ (∀ g_j, IsSmoothOnTorus g_j → ∃! f_j,
          IsSmoothOnTorus f_j ∧ linearizedConjugacyOp (F_coeff 0) e₀ ω
            (fun φ ↦ torusDeriv e₀ φ (g_j φ) + N φ (h_star φ)) f_j =
            iterInhomogeneity F_coeff e_coeff f_coeff j) ∧
        ∀ g_j f_j h_j, IsSmoothOnTorus g_j → IsSmoothOnTorus f_j → IsSmoothOnTorus h_j →
          linearizedConjugacyOp (F_coeff 0) e₀ ω (fun φ ↦ torusDeriv e₀ φ (g_j φ) + N φ (h_j φ))
            f_j = iterInhomogeneity F_coeff e_coeff f_coeff j → h_j = h_star)) ∧
    (∀ K : ℕ → ℕ, ∃ e_coeff f_coeff, e_coeff 0 = e₀ ∧ f_coeff 0 = (fun _ ↦ ω) ∧
      (∀ j, IsSmoothOnTorus (e_coeff j) ∧ IsSmoothOnTorus (f_coeff j)) ∧ ∀ j, 1 ≤ j →
        linearizedConjugacyOp (F_coeff 0) e₀ ω (e_coeff j) (f_coeff j) =
          iterInhomogeneity F_coeff e_coeff f_coeff j ∧
          IsNormalFormToOrder (f_coeff j) ω (K j)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · have hs := iterHomologicalRec_aux hF hnh (fun _ _ ↦ 0) fun _ _ _ _ ↦ isSmoothOnTorus_const 0
    exact ⟨_, _, rfl, rfl, fun j ↦ (hs j).1, fun j hj ↦ ((hs j).2 hj).2.2.2⟩
  · intro g hg
    have hs := iterHomologicalRec_aux hF hnh (fun j _ ↦ g j) fun j hj _ _ ↦ hg j hj
    exact ⟨_, _, _, rfl, rfl, fun j ↦ (hs j).1,
      fun j hj ↦ ⟨((hs j).2 hj).1, ((hs j).2 hj).2.1, ((hs j).2 hj).2.2.2⟩⟩
  · intro j _ e_c f_c hlow _
    obtain ⟨⟨hm, hemb, hconj, hN, htrans, hflow⟩, hL⟩ := hnh
    have hG := isSmoothOnTorus_iterInhomogeneity (fun r _ ↦ hF r)
      (fun r hr ↦ (hlow r hr).1) (fun r hr ↦ (hlow r hr).2)
    have hU := isSmoothOnTorus_tangentialHomologicalRHS hm hemb.1 hN htrans hG
    have hV := isSmoothOnTorus_normalHomologicalRHS hm hemb.1 hN htrans hG
    have hh_s := isSmoothOnTorus_normalHomologicalSol ω hL hV
    have hiff {g_j : Torus2Pi m → Vec m} {h_j : Torus2Pi m → Vec (M - m)} (hg : IsSmoothOnTorus g_j)
        (hh : IsSmoothOnTorus h_j) (f_j φ) := linearizedConjugacyOp_eq_iff_homological hm
      (hemb.1.of_le (by simp)) ((hF 0).differentiable (by simp)) hconj (hN.differentiable (by simp))
      htrans ((variationalparametrisation hemb.1 hconj hN).1 hflow) (lift_diff hg) (lift_diff hh)
      f_j (iterInhomogeneity F_coeff e_c f_c j) φ
    refine ⟨hh_s, fun g_j hg ↦ ⟨tangentialHomologicalSol ω _ g_j,
      ⟨isSmoothOnTorus_tangentialHomologicalSol ω hU hg, funext fun φ ↦ (hiff hg hh_s _ φ).2
        ⟨tangentialHomologicalSol_spec ω hU hg φ, congrFun (normalHomologicalSol_spec ω hL hV) φ⟩⟩,
      fun f' ⟨_, hf'⟩ ↦ (funext fun φ ↦ eq_sub_of_add_eq' ((hiff hg hh_s f' φ).1
        (congrFun hf' φ)).1).trans (tangentialHomologicalSol_eq_sub ω hU hg).symm⟩,
      fun g_j f_j h_j hg _ hh hl ↦
        normalHomologicalSol_unique ω hL hh fun φ ↦ ((hiff hg hh f_j φ).1 (congrFun hl φ)).2⟩
  · intro K
    have hs := iterHomologicalRec_aux hF hnh (fun j U ↦ normalFormGauge ω U (K j))
      fun _ _ _ _ ↦ isSmoothOnTorus_normalFormGauge _ _ _
    refine ⟨_, _, rfl, rfl, fun j ↦ (hs j).1, fun j hj ↦ ⟨((hs j).2 hj).2.2.2, ?_⟩⟩
    obtain ⟨hm, hemb, _, hN, htrans, _⟩ := hnh.1
    have hfe := ((hs j).2 hj).2.2.1; dsimp only at hfe; rw [hfe]
    exact tangentialHomologicalSol_normalFormGauge_isNormalFormToOrder ω
      (isSmoothOnTorus_tangentialHomologicalRHS hm hemb.1 hN htrans
        (isSmoothOnTorus_iterInhomogeneity (fun r _ ↦ hF r) (fun r _ ↦ (hs r).1.1)
          (fun r _ ↦ (hs r).1.2))) (K j)

/-- Inductive solvability and normal-form reduction for an embedded reducible normally
hyperbolic torus. -/
theorem sloppythm_embedded {m M : ℕ} {F_coeff : ℕ → Vec M → Vec M} {e₀ : Torus2Pi m → Vec M}
    {ω : Vec m} {N : Torus2Pi m → (Vec (M - m) →L[ℝ] Vec M)} {L : Vec (M - m) →L[ℝ] Vec (M - m)}
    (hF : ∀ r : ℕ, ContDiff ℝ (⊤ : ℕ∞) (F_coeff r))
    (hnh : IsNormallyHyperbolicWith (F_coeff 0) e₀ ω N L) :
    (∃ e_coeff f_coeff, e_coeff 0 = e₀ ∧ f_coeff 0 = (fun _ ↦ ω) ∧
      (∀ j, IsSmoothOnTorus (e_coeff j) ∧ IsSmoothOnTorus (f_coeff j)) ∧ ∀ j, 1 ≤ j →
        linearizedConjugacyOp (F_coeff 0) e₀ ω (e_coeff j) (f_coeff j) =
          iterInhomogeneity F_coeff e_coeff f_coeff j) ∧
    ((∀ g_coeff : ℕ → Torus2Pi m → Vec m, (∀ j, 1 ≤ j → IsSmoothOnTorus (g_coeff j)) →
        ∃ e_coeff f_coeff, ∃ h_coeff : ℕ → Torus2Pi m → Vec (M - m),
          e_coeff 0 = e₀ ∧ f_coeff 0 = (fun _ ↦ ω) ∧
          (∀ j, IsSmoothOnTorus (e_coeff j) ∧ IsSmoothOnTorus (f_coeff j)) ∧ ∀ j, 1 ≤ j →
            IsSmoothOnTorus (h_coeff j) ∧
            e_coeff j = (fun φ ↦ torusDeriv e₀ φ (g_coeff j φ) + N φ (h_coeff j φ)) ∧
            linearizedConjugacyOp (F_coeff 0) e₀ ω (e_coeff j) (f_coeff j) =
              iterInhomogeneity F_coeff e_coeff f_coeff j) ∧
      (∀ j, 1 ≤ j → ∀ e_coeff f_coeff,
        (∀ r < j, IsSmoothOnTorus (e_coeff r) ∧ IsSmoothOnTorus (f_coeff r)) →
        let h_star := normalHomologicalSol ω L
          (normalHomologicalRHS e₀ N (iterInhomogeneity F_coeff e_coeff f_coeff j))
        IsSmoothOnTorus h_star ∧ (∀ g_j, IsSmoothOnTorus g_j → ∃! f_j,
          IsSmoothOnTorus f_j ∧ linearizedConjugacyOp (F_coeff 0) e₀ ω
            (fun φ ↦ torusDeriv e₀ φ (g_j φ) + N φ (h_star φ)) f_j =
            iterInhomogeneity F_coeff e_coeff f_coeff j) ∧
        ∀ g_j f_j h_j, IsSmoothOnTorus g_j → IsSmoothOnTorus f_j → IsSmoothOnTorus h_j →
          linearizedConjugacyOp (F_coeff 0) e₀ ω (fun φ ↦ torusDeriv e₀ φ (g_j φ) + N φ (h_j φ))
            f_j = iterInhomogeneity F_coeff e_coeff f_coeff j → h_j = h_star)) ∧
    (∀ K : ℕ → ℕ, ∃ e_coeff f_coeff, e_coeff 0 = e₀ ∧ f_coeff 0 = (fun _ ↦ ω) ∧
      (∀ j, IsSmoothOnTorus (e_coeff j) ∧ IsSmoothOnTorus (f_coeff j)) ∧ ∀ j, 1 ≤ j →
        linearizedConjugacyOp (F_coeff 0) e₀ ω (e_coeff j) (f_coeff j) =
          iterInhomogeneity F_coeff e_coeff f_coeff j ∧
          IsNormalFormToOrder (f_coeff j) ω (K j)) :=
  sloppythm hF hnh.isNormallyHyperbolicImmersionWith

private theorem contDiff_circleField : ContDiff ℝ (⊤ : ℕ∞) circleField := by
  have p (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec 2 ↦ x i) :=
    (ContinuousLinearMap.proj (R := ℝ) i : Vec 2 →L[ℝ] ℝ).contDiff.of_le le_top
  refine contDiff_pi.2 fun i ↦ ?_
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec 2 ↦ 1 - (x 0 ^ 2 + x 1 ^ 2)) := by
    simpa only [sq] using contDiff_const.sub (((p 0).mul (p 0)).add ((p 1).mul (p 1)))
  fin_cases i <;> [exact (p 1).neg.add ((p 0).mul hr); exact (p 0).add ((p 1).mul hr)]

/-- Concrete non-degenerate instantiation of `sloppythm_embedded` on the planar Hopf limit cycle
(`circleOrbit_isNormallyHyperbolicWith`, $m = 1$, $M = 2$, $\omega = (1)$, $L = -2I$) perturbed by
$F_1(x_0, x_1) = (x_0, 0)$. -/
theorem circleOrbit_normalForm_witness (K : ℕ → ℕ) :
    let e₀ : Torus2Pi 1 → Vec 2 := fun φ ↦
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      AddCircle.liftIco (2 * Real.pi) 0 circleOrbit (φ 0)
    let F_coeff : ℕ → Vec 2 → Vec 2 := fun r ↦
      if r = 0 then circleField else if r = 1 then (fun x ↦ ![x 0, 0]) else 0
    ∃ e_coeff : ℕ → Torus2Pi 1 → Vec 2, ∃ f_coeff : ℕ → Torus2Pi 1 → Vec 1,
      e_coeff 0 = e₀ ∧ f_coeff 0 = (fun _ _ ↦ 1) ∧
      (∀ j : ℕ, IsSmoothOnTorus (e_coeff j) ∧ IsSmoothOnTorus (f_coeff j)) ∧ ∀ j : ℕ, 1 ≤ j →
        linearizedConjugacyOp circleField e₀ (fun _ ↦ 1) (e_coeff j) (f_coeff j) =
          iterInhomogeneity F_coeff e_coeff f_coeff j ∧
        IsNormalFormToOrder (f_coeff j) (fun _ ↦ 1) (K j) := by
  intro e₀ F_coeff
  have hF : ∀ r : ℕ, ContDiff ℝ (⊤ : ℕ∞) (F_coeff r) := fun r ↦ by
    rcases r with _ | _ | r
    · simpa only [F_coeff, ↓reduceIte] using contDiff_circleField
    · exact contDiff_pi.2 fun i ↦ by fin_cases i <;> [exact (ContinuousLinearMap.proj (R := ℝ)
        0 : Vec 2 →L[ℝ] ℝ).contDiff.of_le le_top; exact contDiff_const]
    · simp only [F_coeff, show r + 2 ≠ 0 by omega, show r + 2 ≠ 1 by omega, ↓reduceIte]
      change ContDiff ℝ (⊤ : ℕ∞) (fun _ : Vec 2 ↦ (0 : Vec 2)); exact contDiff_const
  simpa only [F_coeff, ↓reduceIte] using (sloppythm_embedded hF
    (by simpa only [F_coeff, ↓reduceIte] using circleOrbit_isNormallyHyperbolicWith)).2.2 K

end Papers.arxiv_2306_03320

end
