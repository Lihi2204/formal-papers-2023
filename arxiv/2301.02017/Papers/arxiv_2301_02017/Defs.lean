module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Serdyuk, Tetiana Stepaniuk,
   "Uniform approximations by Fourier sums on the sets of convolutions of periodic functions of
   high smoothness", arXiv:2301.02017, https://arxiv.org/abs/2301.02017. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.HaarSubspace
public import PaperLib.Analysis.Approximation.Jackson.Basic
public import PaperLib.Analysis.Fourier.TrigonometricPolynomial
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions and Canonical Carriers for Periodic $(\psi, \beta)$-Convolutions

This module sets up the canonical definitions and basic API for `arXiv:2301.02017`
(Anatoly Serdyuk and Tetiana Stepaniuk, *Uniform approximations by Fourier sums on the sets of
convolutions of periodic functions of high smoothness*) on `AddCircle (2 * Real.pi)`:

* Real Fourier partial sums `fourierPartialSum` via `AddCircle.circlePartialSum`, canonical real
  trigonometric polynomials `AddCircle.realTrigPolySubspace` (bridged to
  `AddCircle.trigPolySubspace` and `Real.TrigPoly`), and best $L_1$ trigonometric approximation
  `bestL1TrigError`.
* Generating $(\psi, \beta)$-kernels `psiBetaKernel` and tail kernels `psiBetaTailKernel`,
  $(\psi, \beta)$-integrals `psiBetaIntegral`, $(\psi, \beta)$-derivatives `IsPsiBetaDeriv`,
  sets $C^\psi_\beta L_1$ (`psiBetaL1Set`), unit-ball classes $C^\psi_{\beta, 1}$
  (`psiBetaUnitBall`), and Kolmogorov–Nikolskii constants `kolmogorovNikolskyFourier`.
* Generalized Poisson kernels `generalizedPoissonSeq`, d'Alembert classes $\mathcal{D}_q$
  (`dAlembertClass`), and smooth convex classes $\mathfrak{M}$ (`smoothClassM`),
  $\mathfrak{M}^\alpha$ (`smoothClassMAlpha`) with characteristics `lambdaChar` and `alphaChar`.

## Source correspondence

* `main.tex` (`arXiv:2301.02017`, Section 1 –
  , Section 3 , Section 4 –
  ).

## Formalization Notes

None in definitions (note that in `main.tex` line 139, the prose naming `f` instead of `φ` as the
$(\psi, \beta)$-derivative is an obvious typographical slip; `IsPsiBetaDeriv` pairs `f` with `φ`).
-/

namespace Papers.arxiv_2301_02017

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal Finset Real

public section

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Trigonometric Polynomials, Fourier Partial Sums, and Best $L_1$ Approximation -/

private lemma fourier_twoPi_coe (k : ℤ) (t : ℝ) :
    fourier (T := 2 * Real.pi) k (t : AddCircle (2 * Real.pi)) =
      Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [hpi]

private lemma cos_phase_fourier_re (k : ℕ) (β t : ℝ) :
    (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        fourier (T := 2 * Real.pi) (k : ℤ) (t : AddCircle (2 * Real.pi))).re =
      Real.cos ((k : ℝ) * t - β * Real.pi / 2) := by
  rw [fourier_twoPi_coe, ← Complex.exp_add]
  have harg : -((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I +
      ((((k : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I =
      (((k : ℝ) * t - β * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-- Pointwise evaluation of `AddCircle.realFourierCos (2 * π) k` at `(t : AddCircle (2 * π))`
is `cos (k * t)`. -/
theorem realFourierCos_twoPi_coe (k : ℕ) (t : ℝ) :
    AddCircle.realFourierCos (2 * Real.pi) k (t : AddCircle (2 * Real.pi)) =
      Real.cos ((k : ℝ) * t) := by
  rw [AddCircle.realFourierCos_apply, fourier_twoPi_coe, Complex.exp_ofReal_mul_I_re]
  push_cast
  rfl

/-- Pointwise evaluation of `AddCircle.realFourierSin (2 * π) k` at `(t : AddCircle (2 * π))`
is `sin (k * t)`. -/
theorem realFourierSin_twoPi_coe (k : ℕ) (t : ℝ) :
    AddCircle.realFourierSin (2 * Real.pi) k (t : AddCircle (2 * Real.pi)) =
      Real.sin ((k : ℝ) * t) := by
  rw [AddCircle.realFourierSin_apply, fourier_twoPi_coe, Complex.exp_ofReal_mul_I_im]
  push_cast
  rfl

/-- Every cosine mode `AddCircle.realFourierCos (2 * π) k` with `k ≤ m` lies in
`AddCircle.realTrigPolySubspace (2 * π) m`. -/
theorem realFourierCos_mem_realTrigPolySubspace {m k : ℕ} (hk : k ≤ m) :
    AddCircle.realFourierCos (2 * Real.pi) k ∈
      AddCircle.realTrigPolySubspace (2 * Real.pi) m :=
  Submodule.subset_span (Or.inl ⟨k, hk, rfl⟩)

/-- Every sine mode `AddCircle.realFourierSin (2 * π) k` with `k ≤ m` lies in
`AddCircle.realTrigPolySubspace (2 * π) m`. -/
theorem realFourierSin_mem_realTrigPolySubspace {m k : ℕ} (hk : k ≤ m) :
    AddCircle.realFourierSin (2 * Real.pi) k ∈
      AddCircle.realTrigPolySubspace (2 * Real.pi) m :=
  Submodule.subset_span (Or.inr ⟨k, hk, rfl⟩)

/-- Constant functions belong to `AddCircle.realTrigPolySubspace (2 * π) m`. -/
theorem const_mem_realTrigPolySubspace (m : ℕ) (c : ℝ) :
    ContinuousMap.const (AddCircle (2 * Real.pi)) c ∈
      AddCircle.realTrigPolySubspace (2 * Real.pi) m := by
  have hc : ContinuousMap.const (AddCircle (2 * Real.pi)) c =
      c • AddCircle.realFourierCos (2 * Real.pi) 0 := by
    ext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    simp
  rw [hc]
  exact Submodule.smul_mem _ c (realFourierCos_mem_realTrigPolySubspace (Nat.zero_le m))

private noncomputable def realToComplexC (P : C(AddCircle (2 * Real.pi), ℝ)) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  ⟨fun x ↦ (P x : ℂ), Complex.continuous_ofReal.comp P.continuous⟩

/-- Complex embedding of a real trigonometric polynomial belongs to `AddCircle.trigPolySubspace`. -/
theorem mem_trigPolySubspace_of_mem_realTrigPolySubspace {m : ℕ}
    {P : C(AddCircle (2 * Real.pi), ℝ)}
    (hP : P ∈ AddCircle.realTrigPolySubspace (2 * Real.pi) m) :
    (⟨fun x ↦ (P x : ℂ), Complex.continuous_ofReal.comp P.continuous⟩ :
        C(AddCircle (2 * Real.pi), ℂ)) ∈
      AddCircle.trigPolySubspace (2 * Real.pi) m := by
  change realToComplexC P ∈ AddCircle.trigPolySubspace (2 * Real.pi) m
  rw [AddCircle.realTrigPolySubspace_def] at hP
  induction hP using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have hk' : k ≤ m := hk
      have heq : realToComplexC (AddCircle.realFourierCos (2 * Real.pi) k) =
          ((1 / 2 : ℝ) : ℂ) •
            (fourier (T := 2 * Real.pi) (k : ℤ) +
              fourier (T := 2 * Real.pi) (-(k : ℤ))) := by
        ext y
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
        have h1 := AddCircle.trigCosine_coe (T := 2 * Real.pi) k t
        rw [AddCircle.trigCosine_def] at h1
        have hcos : Real.cos ((k : ℝ) * t) =
            Real.cos (2 * Real.pi * (k : ℝ) * t / (2 * Real.pi)) := by
          congr 1
          field_simp [Real.two_pi_pos.ne']
        change ((AddCircle.realFourierCos (2 * Real.pi) k
          (t : AddCircle (2 * Real.pi)) : ℝ) : ℂ) = _
        rw [realFourierCos_twoPi_coe, hcos, ← h1]
      rw [heq]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _
        (AddCircle.fourier_mem_trigPolySubspace (by simp [hk']))
        (AddCircle.fourier_mem_trigPolySubspace (by simp [hk'])))
    · have hk' : k ≤ m := hk
      have heq : realToComplexC (AddCircle.realFourierSin (2 * Real.pi) k) =
          (-(Complex.I / 2)) •
            (fourier (T := 2 * Real.pi) (k : ℤ) -
              fourier (T := 2 * Real.pi) (-(k : ℤ))) := by
        ext y
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
        change ((AddCircle.realFourierSin (2 * Real.pi) k
          (t : AddCircle (2 * Real.pi)) : ℝ) : ℂ) = _
        rw [realFourierSin_twoPi_coe]
        simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul]
        rw [fourier_twoPi_coe, fourier_twoPi_coe, Complex.ofReal_sin, Complex.sin]
        push_cast
        simp only [neg_mul]
        ring
      rw [heq]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _
        (AddCircle.fourier_mem_trigPolySubspace (by simp [hk']))
        (AddCircle.fourier_mem_trigPolySubspace (by simp [hk'])))
  | zero =>
    have hz : realToComplexC 0 = 0 := by ext y; simp [realToComplexC]
    rw [hz]
    exact (AddCircle.trigPolySubspace (2 * Real.pi) m).zero_mem
  | add x y _ _ ihx ihy =>
    have ha : realToComplexC (x + y) = realToComplexC x + realToComplexC y := by
      ext z; simp [realToComplexC]
    rw [ha]
    exact (AddCircle.trigPolySubspace (2 * Real.pi) m).add_mem ihx ihy
  | smul c x _ ihx =>
    have hs : realToComplexC (c • x) = (c : ℂ) • realToComplexC x := by
      ext z; simp [realToComplexC, smul_eq_mul]
    rw [hs]
    exact (AddCircle.trigPolySubspace (2 * Real.pi) m).smul_mem (c : ℂ) ihx

/-- Every `T : Real.TrigPoly m` evaluates to an element of
`AddCircle.realTrigPolySubspace (2 * π) m`. -/
theorem eval_trigPoly_mem_realTrigPolySubspace {m : ℕ} (T : Real.TrigPoly m) :
    ∃ P ∈ AddCircle.realTrigPolySubspace (2 * Real.pi) m,
      ∀ t : ℝ, P (t : AddCircle (2 * Real.pi)) = T.eval t := by
  refine ⟨∑ l : Fin (m + 1),
      (T.cosCoeff l • AddCircle.realFourierCos (2 * Real.pi) l.1 +
        T.sinCoeff l • AddCircle.realFourierSin (2 * Real.pi) l.1),
    Submodule.sum_mem _ fun l _ ↦ Submodule.add_mem _
      (Submodule.smul_mem _ _ (realFourierCos_mem_realTrigPolySubspace (Nat.lt_succ_iff.mp l.2)))
      (Submodule.smul_mem _ _ (realFourierSin_mem_realTrigPolySubspace (Nat.lt_succ_iff.mp l.2))),
    fun t ↦ ?_⟩
  rw [Real.TrigPoly.eval_def, ContinuousMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
    smul_eq_mul, realFourierCos_twoPi_coe, realFourierSin_twoPi_coe]

/-- Image of `AddCircle.realTrigPolySubspace (2 * π) m` in
`Lp ℝ 1 (volume : Measure (AddCircle (2 * π)))`. -/
def trigPolyLpSubspace (m : ℕ) :
    Submodule ℝ (Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :=
  (AddCircle.realTrigPolySubspace (2 * Real.pi) m).map
    (ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ).toLinearMap

/-- Definitional formula for `trigPolyLpSubspace`. -/
theorem trigPolyLpSubspace_def (m : ℕ) :
    trigPolyLpSubspace m =
      (AddCircle.realTrigPolySubspace (2 * Real.pi) m).map
        (ContinuousMap.toLp (1 : ℝ≥0∞)
          (volume : Measure (AddCircle (2 * Real.pi))) ℝ).toLinearMap := by
  rfl

/-- Finite-dimensionality of `trigPolyLpSubspace m`. -/
instance instFiniteDimensionalTrigPolyLpSubspace (m : ℕ) :
    FiniteDimensional ℝ (trigPolyLpSubspace m) := by
  have := (AddCircle.isHaarSubspace_realTrigPolySubspace (T := 2 * Real.pi) m).finiteDimensional
  exact Module.Finite.map (AddCircle.realTrigPolySubspace (2 * Real.pi) m) _

/-- Membership in `trigPolyLpSubspace m` in terms of `AddCircle.realTrigPolySubspace (2 * π) m`. -/
@[simp, grind =]
theorem mem_trigPolyLpSubspace_iff {m : ℕ}
    {g : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))} :
    g ∈ trigPolyLpSubspace m ↔
      ∃ P ∈ AddCircle.realTrigPolySubspace (2 * Real.pi) m,
        ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ P = g := by
  exact Submodule.mem_map

/-- Best $L_1$ approximation $E_n(\varphi)_{L_1}$ of `φ` by trigonometric polynomials in
$\mathcal{T}_{2n-1}$ (defined as `‖φ‖` at `n = 0` and
`Metric.infDist φ (trigPolyLpSubspace (n - 1))` for `1 ≤ n`). -/
def bestL1TrigError (n : ℕ) (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) : ℝ :=
  if n = 0 then ‖φ‖ else Metric.infDist φ (trigPolyLpSubspace (n - 1) : Set _)

/-- Definitional equation for `bestL1TrigError` when `1 ≤ n`. -/
theorem bestL1TrigError_of_one_le {n : ℕ} (hn : 1 ≤ n)
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    bestL1TrigError n φ = Metric.infDist φ (trigPolyLpSubspace (n - 1) : Set _) := by
  simp [bestL1TrigError, Nat.ne_of_gt hn]

/-- Nonnegativity of `bestL1TrigError`. -/
theorem bestL1TrigError_nonneg (n : ℕ)
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    0 ≤ bestL1TrigError n φ := by
  by_cases hn : n = 0
  · simp [bestL1TrigError, hn]
  · simp [bestL1TrigError, hn, Metric.infDist_nonneg]

/-- Upper bound `bestL1TrigError n φ ≤ ‖φ - ContinuousMap.toLp 1 volume ℝ P‖` for any
`P ∈ AddCircle.realTrigPolySubspace (2 * π) (n - 1)` when `1 ≤ n`. -/
theorem bestL1TrigError_le_norm_sub {n : ℕ} (hn : 1 ≤ n)
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))))
    {P : C(AddCircle (2 * Real.pi), ℝ)}
    (hP : P ∈ AddCircle.realTrigPolySubspace (2 * Real.pi) (n - 1)) :
    bestL1TrigError n φ ≤
      ‖φ - ContinuousMap.toLp (1 : ℝ≥0∞)
        (volume : Measure (AddCircle (2 * Real.pi))) ℝ P‖ := by
  rw [bestL1TrigError_of_one_le hn, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (mem_trigPolyLpSubspace_iff.mpr ⟨P, hP, rfl⟩)

/-- Upper bound `bestL1TrigError n φ ≤ ‖φ‖`. -/
theorem bestL1TrigError_le_norm (n : ℕ)
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    bestL1TrigError n φ ≤ ‖φ‖ := by
  by_cases hn : n = 0
  · simp [bestL1TrigError, hn]
  · have h := bestL1TrigError_le_norm_sub (Nat.one_le_iff_ne_zero.mpr hn) φ
      (AddCircle.realTrigPolySubspace (2 * Real.pi) (n - 1)).zero_mem
    simpa using h

/-- `bestL1TrigError n (φ - c) = bestL1TrigError n φ` for any constant `c : ℝ` when `1 ≤ n`. -/
theorem bestL1TrigError_sub_const {n : ℕ} (hn : 1 ≤ n)
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (c : ℝ) :
    bestL1TrigError n
        (φ - ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ
          (ContinuousMap.const _ c)) =
      bestL1TrigError n φ := by
  let cLp : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
    ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ
      (ContinuousMap.const _ c)
  have hcLp : cLp ∈ trigPolyLpSubspace (n - 1) :=
    mem_trigPolyLpSubspace_iff.mpr
      ⟨ContinuousMap.const _ c, const_mem_realTrigPolySubspace _ c, rfl⟩
  rw [bestL1TrigError_of_one_le hn, bestL1TrigError_of_one_le hn, Metric.infDist_eq_iInf,
    Metric.infDist_eq_iInf]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun P ↦ ?_
    refine ciInf_le_of_le ⟨0, fun _ ⟨_, hy⟩ ↦ hy ▸ dist_nonneg⟩
      ⟨P.1 - cLp, Submodule.sub_mem _ P.2 hcLp⟩ ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact le_of_eq (congrArg norm (sub_sub_sub_cancel_right φ P.1 cLp))
  · refine le_ciInf fun P ↦ ?_
    refine ciInf_le_of_le ⟨0, fun _ ⟨_, hy⟩ ↦ hy ▸ dist_nonneg⟩
      ⟨P.1 + cLp, Submodule.add_mem _ P.2 hcLp⟩ ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact le_of_eq (congrArg norm (by change φ - (P.1 + cLp) = φ - cLp - P.1; abel))

/-- Symmetric real Fourier partial sum $S_m(f; x)$ of order `m` on `AddCircle (2 * π)`. -/
def fourierPartialSum (m : ℕ) (f : AddCircle (2 * Real.pi) → ℝ) :
    C(AddCircle (2 * Real.pi), ℝ) where
  toFun x := (AddCircle.circlePartialSum (T := 2 * Real.pi) m (fun y ↦ (f y : ℂ)) x).re
  continuous_toFun := by
    rw [show (fun x ↦ (AddCircle.circlePartialSum (T := 2 * Real.pi) m
          (fun y ↦ (f y : ℂ)) x).re) =
        fun x ↦ ∑ k ∈ Finset.Icc (-(m : ℤ)) m,
          (fourier (T := 2 * Real.pi) k x *
            fourierCoeff (T := 2 * Real.pi) (fun y ↦ (f y : ℂ)) k).re by
      ext x
      rw [AddCircle.circlePartialSum_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [smul_eq_mul]]
    fun_prop

/-- Pointwise evaluation of `fourierPartialSum`. -/
@[simp, grind =]
theorem fourierPartialSum_apply (m : ℕ) (f : AddCircle (2 * Real.pi) → ℝ)
    (x : AddCircle (2 * Real.pi)) :
    fourierPartialSum m f x =
      (AddCircle.circlePartialSum (T := 2 * Real.pi) m (fun y ↦ (f y : ℂ)) x).re := by
  rfl

/-- Function-level definitional formula for `fourierPartialSum`. -/
theorem fourierPartialSum_def (m : ℕ) (f : AddCircle (2 * Real.pi) → ℝ) :
    ⇑(fourierPartialSum m f) =
      fun x ↦ (AddCircle.circlePartialSum (T := 2 * Real.pi) m (fun y ↦ (f y : ℂ)) x).re := by
  rfl

/-- `fourierPartialSum` of a constant function is the constant function. -/
@[simp]
theorem fourierPartialSum_const (m : ℕ) (c : ℝ) :
    fourierPartialSum m (fun _ ↦ c) = ContinuousMap.const (AddCircle (2 * Real.pi)) c := by
  ext x
  rw [fourierPartialSum_apply, AddCircle.circlePartialSum_apply]
  have hfc : fourierCoeff (T := 2 * Real.pi) (fun _ : AddCircle (2 * Real.pi) ↦ (c : ℂ)) =
      Pi.single 0 (c : ℂ) := fourierCoeff_const (c : ℂ)
  rw [hfc, Finset.sum_eq_single (0 : ℤ)]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro h0
    exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h0

/-! ### 2. $(\psi, \beta)$-Kernels, Integrals, and Sets $C^\psi_\beta L_1$,
$C^\psi_{\beta, 1}$ -/

/-- Generating $(\psi, \beta)$-kernel
$\Psi_\beta(t) = \sum_{k=1}^\infty \psi(k)\cos(kt - \beta\pi/2)$ on `AddCircle (2 * π)`. -/
def psiBetaKernel (ψ : ℕ → ℝ) (β : ℝ) (t : AddCircle (2 * Real.pi)) : ℝ :=
  ∑' k : ℕ, if k = 0 then 0 else
    ψ k * (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
      fourier (T := 2 * Real.pi) (k : ℤ) t).re

/-- Definitional formula for `psiBetaKernel`. -/
theorem psiBetaKernel_def (ψ : ℕ → ℝ) (β : ℝ) :
    psiBetaKernel ψ β = fun t ↦ ∑' k : ℕ, if k = 0 then 0 else
      ψ k * (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        fourier (T := 2 * Real.pi) (k : ℤ) t).re := by
  rfl

/-- Evaluation of `psiBetaKernel ψ β` at `(t : AddCircle (2 * π))`. -/
@[simp, grind =]
theorem psiBetaKernel_coe (ψ : ℕ → ℝ) (β t : ℝ) :
    psiBetaKernel ψ β (t : AddCircle (2 * Real.pi)) =
      ∑' k : ℕ, if k = 0 then 0 else ψ k * Real.cos ((k : ℝ) * t - β * Real.pi / 2) := by
  rw [psiBetaKernel_def]
  refine tsum_congr fun k ↦ ?_
  split_ifs with hk
  · rfl
  · rw [cos_phase_fourier_re]

/-- Tail kernel $\Psi_{\beta, n}(t) = \sum_{k=n}^\infty \psi(k)\cos(kt - \beta\pi/2)$ on
`AddCircle (2 * π)` (`n ≥ 1`). -/
def psiBetaTailKernel (ψ : ℕ → ℝ) (β : ℝ) (n : ℕ) (t : AddCircle (2 * Real.pi)) : ℝ :=
  ∑' k : ℕ, if max 1 n ≤ k then
    ψ k * (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
      fourier (T := 2 * Real.pi) (k : ℤ) t).re
  else 0

/-- Definitional formula for `psiBetaTailKernel`. -/
theorem psiBetaTailKernel_def (ψ : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    psiBetaTailKernel ψ β n = fun t ↦ ∑' k : ℕ, if max 1 n ≤ k then
      ψ k * (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        fourier (T := 2 * Real.pi) (k : ℤ) t).re
    else 0 := by
  rfl

/-- Evaluation of `psiBetaTailKernel ψ β n` at `(t : AddCircle (2 * π))` for `1 ≤ n`. -/
@[simp, grind =]
theorem psiBetaTailKernel_coe (ψ : ℕ → ℝ) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    psiBetaTailKernel ψ β n (t : AddCircle (2 * Real.pi)) =
      ∑' k : ℕ, if n ≤ k then ψ k * Real.cos ((k : ℝ) * t - β * Real.pi / 2) else 0 := by
  rw [psiBetaTailKernel_def, max_eq_right hn]
  refine tsum_congr fun k ↦ ?_
  split_ifs with hk
  · rw [cos_phase_fourier_re]
  · rfl

/-- When `∑ |ψ k| < ∞`, `psiBetaKernel ψ β` is continuous on `AddCircle (2 * π)`. -/
theorem continuous_psiBetaKernel {ψ : ℕ → ℝ} (hψ : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ) :
    Continuous (psiBetaKernel ψ β) := by
  refine continuous_tsum (fun k ↦ ?_) hψ (fun k t ↦ ?_)
  · by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]; exact continuous_const
    · simp only [hk, ↓reduceIte]
      exact continuous_const.mul (Complex.continuous_re.comp
        (continuous_const.mul (fourier (T := 2 * Real.pi) (k : ℤ)).continuous))
  · by_cases hk : k = 0
    · simp [hk, abs_nonneg]
    · simp only [hk, ↓reduceIte, Real.norm_eq_abs, abs_mul]
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [cos_phase_fourier_re]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- When `∑ |ψ k| < ∞`, `psiBetaTailKernel ψ β n` is continuous on `AddCircle (2 * π)`. -/
theorem continuous_psiBetaTailKernel {ψ : ℕ → ℝ} (hψ : Summable fun k : ℕ ↦ |ψ k|)
    (β : ℝ) (n : ℕ) :
    Continuous (psiBetaTailKernel ψ β n) := by
  refine continuous_tsum (fun k ↦ ?_) hψ (fun k t ↦ ?_)
  · by_cases hk : max 1 n ≤ k
    · simp only [hk, ↓reduceIte]
      exact continuous_const.mul (Complex.continuous_re.comp
        (continuous_const.mul (fourier (T := 2 * Real.pi) (k : ℤ)).continuous))
    · simp only [hk, ↓reduceIte]; exact continuous_const
  · by_cases hk : max 1 n ≤ k
    · simp only [hk, ↓reduceIte, Real.norm_eq_abs, abs_mul]
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [cos_phase_fourier_re]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · simp [hk, abs_nonneg]

/-- Convolution $\frac{1}{\pi} \int_{t} \Psi_\beta(x - t) \varphi(t)\,dt$ representing the
$(\psi, \beta)$-integral $\mathcal{J}^\psi_\beta \varphi$. -/
def psiBetaIntegral (ψ : ℕ → ℝ) (β : ℝ)
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (x : AddCircle (2 * Real.pi)) : ℝ :=
  (1 / Real.pi) * ∫ t : AddCircle (2 * Real.pi), psiBetaKernel ψ β (x - t) * φ t

/-- Pointwise evaluation formula for `psiBetaIntegral`. -/
theorem psiBetaIntegral_def (ψ : ℕ → ℝ) (β : ℝ)
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (x : AddCircle (2 * Real.pi)) :
    psiBetaIntegral ψ β φ x =
      (1 / Real.pi) * ∫ t : AddCircle (2 * Real.pi), psiBetaKernel ψ β (x - t) * φ t := by
  rfl

/-- Predicate that `φ ∈ L₁` (with `φ ⊥ 1`) is a $(\psi, \beta)$-derivative $f^\psi_\beta$ of
`f ∈ C(AddCircle (2 * π), ℝ)`, i.e., `f(x) = a₀/2 + (𝒥^ψ_β φ)(x)` for some `a₀ : ℝ`. -/
def IsPsiBetaDeriv (ψ : ℕ → ℝ) (β : ℝ) (f : C(AddCircle (2 * Real.pi), ℝ))
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) : Prop :=
  (∫ t : AddCircle (2 * Real.pi), φ t = 0) ∧
    ∃ a₀ : ℝ, ∀ x : AddCircle (2 * Real.pi), f x = a₀ / 2 + psiBetaIntegral ψ β φ x

/-- Unfolding characterization of `IsPsiBetaDeriv`. -/
@[simp, grind =]
theorem isPsiBetaDeriv_iff (ψ : ℕ → ℝ) (β : ℝ) (f : C(AddCircle (2 * Real.pi), ℝ))
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    IsPsiBetaDeriv ψ β f φ ↔
      (∫ t : AddCircle (2 * Real.pi), φ t = 0) ∧
        ∃ a₀ : ℝ, ∀ x : AddCircle (2 * Real.pi), f x = a₀ / 2 + psiBetaIntegral ψ β φ x := by
  rfl

/-- The set $C^\psi_\beta L_1$ of continuous $2\pi$-periodic functions representable as
$(\psi, \beta)$-integrals of zero-mean $L_1$ functions. -/
def psiBetaL1Set (ψ : ℕ → ℝ) (β : ℝ) : Set C(AddCircle (2 * Real.pi), ℝ) :=
  { f | ∃ φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))), IsPsiBetaDeriv ψ β f φ }

/-- Membership characterization for `psiBetaL1Set`. -/
@[simp, grind =]
theorem mem_psiBetaL1Set_iff (ψ : ℕ → ℝ) (β : ℝ) (f : C(AddCircle (2 * Real.pi), ℝ)) :
    f ∈ psiBetaL1Set ψ β ↔
      ∃ φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))), IsPsiBetaDeriv ψ β f φ := by
  rfl

/-- The unit-ball class $C^\psi_{\beta, 1}$ of functions $f \in C^\psi_\beta L_1$ with
$\|f^\psi_\beta\|_1 \le 1$. -/
def psiBetaUnitBall (ψ : ℕ → ℝ) (β : ℝ) : Set C(AddCircle (2 * Real.pi), ℝ) :=
  { f | ∃ φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))),
      IsPsiBetaDeriv ψ β f φ ∧ ‖φ‖ ≤ 1 }

/-- Membership characterization for `psiBetaUnitBall`. -/
@[simp, grind =]
theorem mem_psiBetaUnitBall_iff (ψ : ℕ → ℝ) (β : ℝ) (f : C(AddCircle (2 * Real.pi), ℝ)) :
    f ∈ psiBetaUnitBall ψ β ↔
      ∃ φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))),
        IsPsiBetaDeriv ψ β f φ ∧ ‖φ‖ ≤ 1 := by
  rfl

/-- Zero function belongs to `psiBetaUnitBall ψ β` (and hence `psiBetaL1Set ψ β`). -/
theorem zero_mem_psiBetaUnitBall (ψ : ℕ → ℝ) (β : ℝ) :
    (0 : C(AddCircle (2 * Real.pi), ℝ)) ∈ psiBetaUnitBall ψ β := by
  have h0ae :
      (0 : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) =ᵐ[volume] 0 :=
    Lp.coeFn_zero ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))
  refine ⟨0, (isPsiBetaDeriv_iff _ _ _ _).mpr ⟨integral_eq_zero_of_ae h0ae, ⟨0, fun x ↦ ?_⟩⟩,
    by simp⟩
  have hz : ∫ t : AddCircle (2 * Real.pi), psiBetaKernel ψ β (x - t) *
      (0 : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) t = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0ae] with t ht
    rw [ht, Pi.zero_apply, mul_zero]
  rw [psiBetaIntegral_def, hz, mul_zero, add_zero, zero_div, ContinuousMap.zero_apply]

/-- Every element of `psiBetaUnitBall ψ β` belongs to `psiBetaL1Set ψ β`. -/
theorem psiBetaUnitBall_subset_psiBetaL1Set (ψ : ℕ → ℝ) (β : ℝ) :
    psiBetaUnitBall ψ β ⊆ psiBetaL1Set ψ β := by
  intro f ⟨φ, hφ, _⟩
  exact ⟨φ, hφ⟩

/-- Kolmogorov–Nikolskii constant $\mathcal{E}_n(\mathcal{N})_C = \sup_{f \in \mathcal{N}}
\|f - S_{n-1}(f)\|_C$ (`n ≥ 1`). -/
def kolmogorovNikolskyFourier (n : ℕ) (S : Set C(AddCircle (2 * Real.pi), ℝ)) : ℝ :=
  sSup ((fun f : C(AddCircle (2 * Real.pi), ℝ) ↦ ‖f - fourierPartialSum (n - 1) f‖) '' S)

/-- Definitional formula for `kolmogorovNikolskyFourier`. -/
theorem kolmogorovNikolskyFourier_def (n : ℕ) (S : Set C(AddCircle (2 * Real.pi), ℝ)) :
    kolmogorovNikolskyFourier n S =
      sSup ((fun f : C(AddCircle (2 * Real.pi), ℝ) ↦
        ‖f - fourierPartialSum (n - 1) f‖) '' S) := by
  rfl

/-! ### 3. Generalized Poisson Sequences, d'Alembert Class $\mathcal{D}_q$,
and Class $\mathfrak{M}$ -/

/-- Generalized Poisson sequence $\psi(k) = e^{-\alpha k^r}$ (`α > 0`, `r > 0`). -/
def generalizedPoissonSeq (α r : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-α * (k : ℝ) ^ r)

/-- Pointwise evaluation formula for `generalizedPoissonSeq`. -/
@[simp, grind =]
theorem generalizedPoissonSeq_apply (α r : ℝ) (k : ℕ) :
    generalizedPoissonSeq α r k = Real.exp (-α * (k : ℝ) ^ r) := by
  rfl

/-- Function-level definitional formula for `generalizedPoissonSeq`. -/
theorem generalizedPoissonSeq_def (α r : ℝ) :
    generalizedPoissonSeq α r = fun k : ℕ ↦ Real.exp (-α * (k : ℝ) ^ r) := by
  rfl

/-- Generalized Poisson class $C^{\alpha, r}_\beta L_1$. -/
def generalizedPoissonL1Set (α r β : ℝ) : Set C(AddCircle (2 * Real.pi), ℝ) :=
  psiBetaL1Set (generalizedPoissonSeq α r) β

/-- Generalized Poisson unit-ball class $C^{\alpha, r}_{\beta, 1}$. -/
def generalizedPoissonUnitBall (α r β : ℝ) : Set C(AddCircle (2 * Real.pi), ℝ) :=
  psiBetaUnitBall (generalizedPoissonSeq α r) β

/-- Definitional equation for `generalizedPoissonL1Set`. -/
theorem generalizedPoissonL1Set_def (α r β : ℝ) :
    generalizedPoissonL1Set α r β = psiBetaL1Set (generalizedPoissonSeq α r) β := by
  rfl

/-- Definitional equation for `generalizedPoissonUnitBall`. -/
theorem generalizedPoissonUnitBall_def (α r β : ℝ) :
    generalizedPoissonUnitBall α r β = psiBetaUnitBall (generalizedPoissonSeq α r) β := by
  rfl

/-- The d'Alembert class $\mathcal{D}_q$ ($0 \le q < 1$): positive sequences satisfying
$\lim_{k \to \infty} \psi(k + 1) / \psi(k) = q$. -/
def dAlembertClass (q : ℝ) : Set (ℕ → ℝ) :=
  { ψ | (∀ k : ℕ, 1 ≤ k → 0 < ψ k) ∧
      Tendsto (fun k : ℕ ↦ ψ (k + 1) / ψ k) atTop (𝓝 q) }

/-- Membership characterization for `dAlembertClass`. -/
@[simp, grind =]
theorem mem_dAlembertClass_iff (q : ℝ) (ψ : ℕ → ℝ) :
    ψ ∈ dAlembertClass q ↔
      (∀ k : ℕ, 1 ≤ k → 0 < ψ k) ∧
        Tendsto (fun k : ℕ ↦ ψ (k + 1) / ψ k) atTop (𝓝 q) := by
  rfl

/-- Right derivative $\psi'(t+0)$ of a function `ψ : ℝ → ℝ` at `t`. -/
def psiRightDeriv (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin ψ (Set.Ioi t) t

/-- Definitional equation for `psiRightDeriv`. -/
theorem psiRightDeriv_def (ψ : ℝ → ℝ) (t : ℝ) :
    psiRightDeriv ψ t = derivWithin ψ (Set.Ioi t) t := by
  rfl

/-- The Stepanets characteristic $\lambda(\psi; t) = \psi(t) / |\psi'(t+0)|$. -/
def lambdaChar (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ψ t / |psiRightDeriv ψ t|

/-- Definitional equation for `lambdaChar`. -/
theorem lambdaChar_def (ψ : ℝ → ℝ) (t : ℝ) :
    lambdaChar ψ t = ψ t / |psiRightDeriv ψ t| := by
  rfl

/-- The Stepanets characteristic $\alpha(\psi; t) = \psi(t) / (t |\psi'(t+0)|)$. -/
def alphaChar (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ψ t / (t * |psiRightDeriv ψ t|)

/-- Definitional equation for `alphaChar`. -/
theorem alphaChar_def (ψ : ℝ → ℝ) (t : ℝ) :
    alphaChar ψ t = ψ t / (t * |psiRightDeriv ψ t|) := by
  rfl

/-- Relation `alphaChar ψ t = lambdaChar ψ t / t`. -/
theorem alphaChar_eq_lambdaChar_div (ψ : ℝ → ℝ) (t : ℝ) :
    alphaChar ψ t = lambdaChar ψ t / t := by
  rw [alphaChar_def, lambdaChar_def, div_div, mul_comm t]

/-- The Stepanets smooth convex class $\mathfrak{M}$ on $[1, \infty)$: positive continuous convex
functions tending to `0` as `t → ∞`. -/
def smoothClassM : Set (ℝ → ℝ) :=
  { ψ | ContinuousOn ψ (Set.Ici 1) ∧ (∀ t : ℝ, 1 ≤ t → 0 < ψ t) ∧
      ConvexOn ℝ (Set.Ici 1) ψ ∧ Tendsto ψ atTop (𝓝 0) }

/-- Membership characterization for `smoothClassM`. -/
@[simp, grind =]
theorem mem_smoothClassM_iff (ψ : ℝ → ℝ) :
    ψ ∈ smoothClassM ↔
      ContinuousOn ψ (Set.Ici 1) ∧ (∀ t : ℝ, 1 ≤ t → 0 < ψ t) ∧
        ConvexOn ℝ (Set.Ici 1) ψ ∧ Tendsto ψ atTop (𝓝 0) := by
  rfl

/-- The subclass $\mathfrak{M}^\alpha = \{\psi \in \mathfrak{M} : \alpha(\psi; t) \to 0\}$. -/
def smoothClassMAlpha : Set (ℝ → ℝ) :=
  { ψ | ψ ∈ smoothClassM ∧ Tendsto (alphaChar ψ) atTop (𝓝 0) }

/-- Membership characterization for `smoothClassMAlpha`. -/
@[simp, grind =]
theorem mem_smoothClassMAlpha_iff (ψ : ℝ → ℝ) :
    ψ ∈ smoothClassMAlpha ↔ ψ ∈ smoothClassM ∧ Tendsto (alphaChar ψ) atTop (𝓝 0) := by
  rfl

/-- Tail variant of $\mathfrak{M}$ starting at `[a₀, ∞)` (`1 ≤ a₀`). -/
def smoothClassMTail (a₀ : ℝ) : Set (ℝ → ℝ) :=
  { ψ | ContinuousOn ψ (Set.Ici a₀) ∧ (∀ t : ℝ, a₀ ≤ t → 0 < ψ t) ∧
      ConvexOn ℝ (Set.Ici a₀) ψ ∧ Tendsto ψ atTop (𝓝 0) }

/-- Membership characterization for `smoothClassMTail`. -/
@[simp, grind =]
theorem mem_smoothClassMTail_iff (a₀ : ℝ) (ψ : ℝ → ℝ) :
    ψ ∈ smoothClassMTail a₀ ↔
      ContinuousOn ψ (Set.Ici a₀) ∧ (∀ t : ℝ, a₀ ≤ t → 0 < ψ t) ∧
        ConvexOn ℝ (Set.Ici a₀) ψ ∧ Tendsto ψ atTop (𝓝 0) := by
  rfl

/-- Any `ψ ∈ smoothClassM` belongs to `smoothClassMTail a₀` for `1 ≤ a₀`. -/
theorem smoothClassM.mem_smoothClassMTail {ψ : ℝ → ℝ} (hψ : ψ ∈ smoothClassM)
    {a₀ : ℝ} (ha₀ : 1 ≤ a₀) : ψ ∈ smoothClassMTail a₀ := by
  have hsub : Set.Ici a₀ ⊆ Set.Ici (1 : ℝ) := Set.Ici_subset_Ici.mpr ha₀
  exact ⟨hψ.1.mono hsub, fun t ht ↦ hψ.2.1 t (ha₀.trans ht), hψ.2.2.1.subset hsub (convex_Ici a₀),
    hψ.2.2.2⟩

end

end

end Papers.arxiv_2301_02017
