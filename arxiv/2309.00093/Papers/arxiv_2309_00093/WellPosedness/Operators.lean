module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Kirsten Morris, "Boundary
   Control and Observer Design Via Backstepping for a Coupled Parabolic-Elliptic System",
   arXiv:2309.00093, https://arxiv.org/abs/2309.00093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CosineSeries
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Semigroups.Multiplication.Lp.BoundedBelow
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev Spaces, Neumann Cosine Basis, and Coupled Parabolic–Elliptic Operators

This module sets up the functional-analytic spaces and differential operators on $(0, 1)$ for
Alalabi and Morris (2023, `arXiv:2309.00093v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_00093.L2Unit`, `H1Unit`, `H2Unit`, `L2Time`
* `Papers.arxiv_2309_00093.cosineMode`, `cosineBasisFun`, `cosineBasis`, `cosineCoeff`
* `Papers.arxiv_2309_00093.neumannTraceL`, `neumannH2Submodule`, `neumannDomain`,
  `laplacianNeumann`, `ellipticOp`, `ellipticOpInv`, `coupledOp`, `coupledEigenvalue`
* `Papers.arxiv_2309_00093.inner_secondDerivL_valH1`, `evalH1_sq_le`, `evalH1_sq_le_weighted`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  coupled system `\eqref{1}`--`\eqref{4}`, elliptic operator $A^\gamma = \gamma I - \Delta$ and its
  inverse `(A^\gamma)^{-1}`, coupled generator `\eqref{10}`, and Neumann cosine eigenfunctions in
  `\label{th1}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2309_00093

/-! ### 1. State spaces, Sobolev helpers, and the Neumann cosine Hilbert basis on `(0, 1)` -/

/-- The open unit interval `(0, 1)` as an open subset of `ℝ`. -/
abbrev unitIntervalOpen : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- The real state space `L^2(0, 1)`. -/
abbrev L2Unit : Type := MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- The real Sobolev space `H^1(0, 1) = W^{1,2}(0, 1)`. -/
abbrev H1Unit : Type := TauCeti.W1p volume unitIntervalOpen 2

/-- The real Sobolev space `H^2(0, 1) = W^{2,2}(0, 1)`. -/
abbrev H2Unit : Type := TauCeti.Wkp volume unitIntervalOpen 2 2

/-- The real input/output function space `L^2(0, T)`. -/
abbrev L2Time (T : ℝ) : Type := MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) T))

/-- Value embedding `H^1(0, 1) →L[ℝ] L^2(0, 1)`. -/
@[expose] def valH1 (u : H1Unit) : L2Unit := TauCeti.W1p.value u

/-- First weak derivative `H^1(0, 1) →L[ℝ] L^2(0, 1)`. -/
@[expose] def derivH1 (u : H1Unit) : L2Unit := TauCeti.W1p.gradient u

/-- Continuous representative `H^1(0, 1) →L[ℝ] C([0, 1], ℝ)`. -/
@[expose] def repH1 (u : H1Unit) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one u

/-- Pointwise evaluation of `H^1(0, 1)` on `[0, 1]`. -/
@[expose] def evalH1 (u : H1Unit) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : ℝ := repH1 u ⟨x, hx⟩

/-- Inclusion `H^2(0, 1) →L[ℝ] H^1(0, 1)`. -/
@[expose] def toH1 (u : H2Unit) : H1Unit := TauCeti.Wkp.lowerOrder 1 u

/-- Value embedding `H^2(0, 1) → L^2(0, 1)`. -/
@[expose] def valH2 (u : H2Unit) : L2Unit := TauCeti.Wkp.value 2 u

/-- First weak derivative `H^2(0, 1) →L[ℝ] H^1(0, 1)`. -/
@[expose] def derivH2 (u : H2Unit) : H1Unit := TauCeti.Wkp.derivW1pL 0 1 2 u

/-- Pointwise evaluation of the first derivative of `u : H^2(0, 1)` on `[0, 1]`. -/
@[expose] def evalDerivH2 (u : H2Unit) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : ℝ :=
  repH1 (derivH2 u) ⟨x, hx⟩

theorem valH1_def (u : H1Unit) : valH1 u = TauCeti.W1p.value u := rfl

theorem derivH1_def (u : H1Unit) : derivH1 u = TauCeti.W1p.gradient u := rfl

theorem repH1_def (u : H1Unit) :
    repH1 u = TauCeti.W1p.intervalRepresentativeL zero_lt_one u := rfl

theorem evalH1_def (u : H1Unit) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    evalH1 u x hx = repH1 u ⟨x, hx⟩ := rfl

theorem toH1_def (u : H2Unit) : toH1 u = TauCeti.Wkp.lowerOrder 1 u := rfl

theorem valH2_def (u : H2Unit) : valH2 u = TauCeti.Wkp.value 2 u := rfl

theorem valH1_toH1 (u : H2Unit) : valH1 (toH1 u) = TauCeti.Wkp.value 2 u :=
  TauCeti.Wkp.value_lowerOrder_one u

/-- Continuous linear inclusion `H^2(0, 1) →L[ℝ] H^1(0, 1)`. -/
@[expose] def toH1L : H2Unit →L[ℝ] H1Unit := TauCeti.Wkp.lowerOrderL 1

theorem toH1L_apply (u : H2Unit) : toH1L u = toH1 u :=
  TauCeti.Wkp.lowerOrderL_apply 1 u

theorem toH1_map_add (u v : H2Unit) : toH1 (u + v) = toH1 u + toH1 v := by
  rw [← toH1L_apply, map_add, toH1L_apply, toH1L_apply]

theorem toH1_map_smul (c : ℝ) (u : H2Unit) : toH1 (c • u) = c • toH1 u := by
  rw [← toH1L_apply, map_smul, toH1L_apply]

/-- Continuous pointwise boundary/interior evaluation `H^1(0, 1) →L[ℝ] ℝ` at `x ∈ [0, 1]`. -/
@[expose] def evalH1CLM (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : H1Unit →L[ℝ] ℝ where
  toFun u := evalH1 u x hx
  map_add' u v := by
    simp only [evalH1_def, repH1_def, map_add, ContinuousMap.add_apply]
  map_smul' c u := by
    simp only [evalH1_def, repH1_def, map_smul, ContinuousMap.smul_apply, RingHom.id_apply,
      smul_eq_mul]
  cont := (continuous_eval_const (⟨x, hx⟩ : Set.Icc (0 : ℝ) 1)).comp
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one).continuous

theorem evalH1CLM_apply (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (u : H1Unit) :
    evalH1CLM x hx u = evalH1 u x hx := rfl

theorem evalH1_add (u v : H1Unit) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    evalH1 (u + v) x hx = evalH1 u x hx + evalH1 v x hx :=
  (evalH1CLM x hx).map_add u v

theorem evalH1_smul (c : ℝ) (u : H1Unit) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    evalH1 (c • u) x hx = c * evalH1 u x hx :=
  (evalH1CLM x hx).map_smul c u

private lemma isFiniteMeasure_Ioo (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma restrict_Ioo_eq_Ioc (a b : ℝ) :
    (volume.restrict (Set.Ioo a b) : Measure ℝ) = volume.restrict (Set.Ioc a b) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc

private lemma ae_imp_of_ae_restrict_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g) :
    ∀ᵐ x, x ∈ Ι (0 : ℝ) 1 → f x = g x := by
  rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc, ← restrict_Ioo_eq_Ioc]
  exact h

private lemma setIntegral_Ioo_eq_interval {f : ℝ → ℝ} (a b : ℝ) (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, f x = ∫ x in a..b, f x := by
  rw [restrict_Ioo_eq_Ioc, intervalIntegral.integral_of_le hab]

/-- Normalized Neumann cosine eigenfunctions on `[0, 1]`: `1` for `n = 0` and
`√2 * cos (n * π * x)` for `n ≥ 1`. -/
@[expose] def cosineMode (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 1 else Real.sqrt 2 * Real.cos ((n : ℝ) * Real.pi * x)

theorem cosineMode_def (n : ℕ) :
    cosineMode n = fun x =>
      if n = 0 then 1 else Real.sqrt 2 * Real.cos ((n : ℝ) * Real.pi * x) := rfl

@[simp] theorem cosineMode_zero (x : ℝ) : cosineMode 0 x = 1 := by simp [cosineMode]

theorem cosineMode_of_pos {n : ℕ} (hn : 0 < n) (x : ℝ) :
    cosineMode n x = Real.sqrt 2 * Real.cos ((n : ℝ) * Real.pi * x) := by
  simp [cosineMode, hn.ne']

theorem contDiff_cosineMode (n : ℕ) (k : WithTop ℕ∞) : ContDiff ℝ k (cosineMode n) := by
  by_cases hn : n = 0
  · subst hn; rw [show cosineMode 0 = fun _ => (1 : ℝ) from funext cosineMode_zero]
    exact contDiff_const
  · simp only [cosineMode_def, hn, ↓reduceIte]
    exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

theorem continuous_cosineMode (n : ℕ) : Continuous (cosineMode n) :=
  (contDiff_cosineMode n 0).continuous

theorem abs_cosineMode_le (n : ℕ) (x : ℝ) : |cosineMode n x| ≤ Real.sqrt 2 := by
  by_cases hn : n = 0
  · subst hn; rw [cosineMode_zero, abs_one]; exact Real.one_le_sqrt.mpr (by norm_num)
  · simp only [cosineMode, hn, ↓reduceIte, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.sqrt_nonneg _)).trans_eq
      (mul_one _)

@[simp]
theorem cosineMode_apply_zero (n : ℕ) : cosineMode n 0 = if n = 0 then 1 else Real.sqrt 2 := by
  by_cases hn : n = 0 <;> simp [cosineMode, hn]

@[simp]
theorem cosineMode_apply_one (n : ℕ) :
    cosineMode n 1 = if n = 0 then 1 else Real.sqrt 2 * (-1 : ℝ) ^ n := by
  by_cases hn : n = 0 <;> simp [cosineMode, hn, Real.cos_nat_mul_pi]

theorem deriv_cosineMode (n : ℕ) (x : ℝ) :
    deriv (cosineMode n) x =
      if n = 0 then 0 else
        -((n : ℝ) * Real.pi) * Real.sqrt 2 * Real.sin ((n : ℝ) * Real.pi * x) := by
  by_cases hn : n = 0
  · subst hn; simp [show cosineMode 0 = fun _ => (1 : ℝ) from funext cosineMode_zero]
  · have hcos := (Real.hasDerivAt_cos _).comp x
      (by simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi))
    have hd : HasDerivAt (cosineMode n)
        (-((n : ℝ) * Real.pi) * Real.sqrt 2 * Real.sin ((n : ℝ) * Real.pi * x)) x :=
      (hcos.const_mul (Real.sqrt 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [cosineMode, hn]) |>.congr_deriv (by ring)
    simp [hn, hd.deriv]

theorem iteratedDeriv_two_cosineMode (n : ℕ) (x : ℝ) :
    iteratedDeriv 2 (cosineMode n) x = -((n : ℝ) * Real.pi) ^ 2 * cosineMode n x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (cosineMode n) = fun t =>
    if n = 0 then 0 else -((n : ℝ) * Real.pi) * Real.sqrt 2 * Real.sin ((n : ℝ) * Real.pi * t)
    from funext (deriv_cosineMode n)]
  by_cases hn : n = 0
  · subst hn; simp
  · have hsin := (Real.hasDerivAt_sin _).comp x
      (by simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi))
    have hd : HasDerivAt (fun t =>
        -((n : ℝ) * Real.pi) * Real.sqrt 2 * Real.sin ((n : ℝ) * Real.pi * t))
        (-((n : ℝ) * Real.pi) ^ 2 * cosineMode n x) x :=
      (hsin.const_mul (-((n : ℝ) * Real.pi) * Real.sqrt 2)).congr_deriv (by
        rw [cosineMode_of_pos (Nat.pos_of_ne_zero hn)]; ring)
    simp only [hn, ↓reduceIte]; exact hd.deriv

private lemma memLp_Ioo_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact hf.continuousOn
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

theorem cosineMode_memLp (n : ℕ) :
    MemLp (cosineMode n) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  memLp_Ioo_of_continuous (continuous_cosineMode n)

/-- The `n`-th normalized cosine basis vector in `L^2(0, 1)`. -/
def cosineBasisFun (n : ℕ) : L2Unit :=
  (cosineMode_memLp n).toLp (cosineMode n)

theorem cosineBasisFun_coeFn_ae (n : ℕ) :
    (cosineBasisFun n : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] cosineMode n :=
  (cosineMode_memLp n).coeFn_toLp

theorem inner_L2Unit_eq (f g : L2Unit) :
    ⟪f, g⟫_ℝ = ∫ x in (0 : ℝ)..1, f x * g x := by
  rw [L2.inner_def, setIntegral_Ioo_eq_interval 0 1 zero_le_one]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private def cosineNormScale (n : ℕ) : ℝ := if n = 0 then 1 else Real.sqrt 2

private lemma cosineMode_eq_scale_mul_cos (n : ℕ) (x : ℝ) :
    cosineMode n x = cosineNormScale n * Real.cos ((n : ℝ) * Real.pi * (x - 0) / (1 - 0)) := by
  by_cases hn : n = 0 <;> simp [cosineMode, cosineNormScale, hn]

/-- Orthogonality and unit norm of the cosine modes `cosineBasisFun`. -/
theorem orthonormal_cosineBasisFun : Orthonormal ℝ cosineBasisFun := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_L2Unit_eq]
  have hae : (fun x => (cosineBasisFun m : ℝ → ℝ) x * (cosineBasisFun n : ℝ → ℝ) x) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] fun x => cosineMode m x * cosineMode n x := by
    filter_upwards [cosineBasisFun_coeFn_ae m, cosineBasisFun_coeFn_ae n] with x hm hn
    rw [hm, hn]
  rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo hae)]
  have hrew : (fun x => cosineMode m x * cosineMode n x) = fun x =>
      (cosineNormScale m * cosineNormScale n) *
        (Real.cos ((m : ℝ) * Real.pi * (x - 0) / (1 - 0)) *
          Real.cos ((n : ℝ) * Real.pi * (x - 0) / (1 - 0))) := by
    ext x; rw [cosineMode_eq_scale_mul_cos m x, cosineMode_eq_scale_mul_cos n x]; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  by_cases hmn : m = n
  · subst hmn; simp_rw [← sq]; rw [TauCeti.integral_cos_sq (a := 0) (b := 1) m]
    by_cases hm : m = 0 <;> simp [cosineNormScale, hm]
  · rw [TauCeti.integral_cos_mul_cos_eq_zero (a := 0) (b := 1) hmn, mul_zero, ite_eq_right]
    exact fun h => absurd h hmn

/-- Completeness of the cosine family in `L^2(0, 1)`. -/
theorem orthogonal_span_cosineBasisFun_eq_bot :
    (Submodule.span ℝ (Set.range cosineBasisFun))ᗮ = ⊥ := by
  rw [eq_bot_iff]; intro g hg; rw [Submodule.mem_bot]; apply Lp.ext
  have hg0 : (g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 := by
    refine TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero (a := 0) (b := 1)
      (by rw [← restrict_Ioo_eq_Ioc]; exact Lp.memLp g) fun k => ?_
    have hinner : ⟪cosineBasisFun k, g⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hg (cosineBasisFun k) (Submodule.subset_span ⟨k, rfl⟩)
    rw [inner_L2Unit_eq] at hinner
    have hae : (fun x => (cosineBasisFun k : ℝ → ℝ) x * (g : ℝ → ℝ) x) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] fun x => (g : ℝ → ℝ) x * cosineMode k x := by
      filter_upwards [cosineBasisFun_coeFn_ae k] with x hk; rw [hk, mul_comm]
    rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo hae)] at hinner
    have hrew : (fun x => g x * cosineMode k x) = fun x =>
        cosineNormScale k * (g x * Real.cos ((k : ℝ) * Real.pi * (x - 0) / (1 - 0))) := by
      ext x; rw [cosineMode_eq_scale_mul_cos]; ring
    rw [hrew, intervalIntegral.integral_const_mul, mul_eq_zero] at hinner
    refine hinner.resolve_left ?_
    by_cases hk : k = 0 <;> simp [cosineNormScale, hk]
  rw [← restrict_Ioo_eq_Ioc] at hg0
  exact hg0.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo 0 1))).symm

/-- The orthonormal Hilbert basis of `L^2(0, 1)` formed by the Neumann cosine modes. -/
def cosineBasis : HilbertBasis ℕ ℝ L2Unit :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_cosineBasisFun orthogonal_span_cosineBasisFun_eq_bot

@[simp] theorem cosineBasis_apply (n : ℕ) : cosineBasis n = cosineBasisFun n := by
  simp [cosineBasis]

/-- The `n`-th cosine Fourier coefficient of `w ∈ L^2(0, 1)`. -/
@[expose] def cosineCoeff (w : L2Unit) (n : ℕ) : ℝ := ⟪cosineBasisFun n, w⟫_ℝ

theorem cosineCoeff_def (w : L2Unit) (n : ℕ) : cosineCoeff w n = ⟪cosineBasisFun n, w⟫_ℝ := rfl

@[simp]
theorem cosineBasis_repr_apply (w : L2Unit) (n : ℕ) :
    cosineBasis.repr w n = cosineCoeff w n := by
  rw [HilbertBasis.repr_apply_apply, cosineBasis_apply, cosineCoeff_def]

theorem cosineCoeff_eq_integral (w : L2Unit) (n : ℕ) :
    cosineCoeff w n = ∫ x in (0 : ℝ)..1, w x * cosineMode n x := by
  rw [cosineCoeff_def, inner_L2Unit_eq]
  refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo ?_)
  filter_upwards [cosineBasisFun_coeFn_ae n] with x hx; rw [hx, mul_comm]

@[simp] theorem cosineCoeff_zero (n : ℕ) : cosineCoeff 0 n = 0 := by
  simp [cosineCoeff_def]

@[simp] theorem cosineCoeff_add (u v : L2Unit) (n : ℕ) :
    cosineCoeff (u + v) n = cosineCoeff u n + cosineCoeff v n := by
  simp [cosineCoeff_def, inner_add_right]

@[simp] theorem cosineCoeff_sub (u v : L2Unit) (n : ℕ) :
    cosineCoeff (u - v) n = cosineCoeff u n - cosineCoeff v n := by
  simp [cosineCoeff_def, inner_sub_right]

@[simp] theorem cosineCoeff_smul (c : ℝ) (u : L2Unit) (n : ℕ) :
    cosineCoeff (c • u) n = c * cosineCoeff u n := by
  simp [cosineCoeff_def, inner_smul_right]

@[simp] theorem cosineCoeff_cosineBasisFun (m n : ℕ) :
    cosineCoeff (cosineBasisFun m) n = if n = m then 1 else 0 := by
  classical
  rw [← cosineBasis_repr_apply, ← cosineBasis_apply m, cosineBasis.repr_self]
  simp [lp.single_apply, Pi.single_apply]

theorem hasSum_cosineBasis (w : L2Unit) :
    HasSum (fun n => cosineCoeff w n • cosineBasisFun n) w := by
  simpa only [cosineBasis_repr_apply, cosineBasis_apply] using cosineBasis.hasSum_repr w

theorem norm_sq_eq_tsum_cosineCoeff (w : L2Unit) :
    ‖w‖ ^ 2 = ∑' n : ℕ, (cosineCoeff w n) ^ 2 := by
  have h := (cosineBasis.hasSum_inner_mul_inner w w).tsum_eq
  rw [real_inner_self_eq_norm_sq] at h; rw [← h]
  refine tsum_congr fun n => ?_
  rw [cosineBasis_apply, real_inner_comm, ← cosineCoeff_def, sq]

theorem memℓp_two_summable {f : ℕ → ℝ} (hf : Memℓp f 2) : Summable fun n => (f n) ^ 2 := by
  have h := hf.summable (show (0 : ℝ) < (2 : ℝ≥0∞).toReal by norm_num)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

theorem cosineCoeff_memℓp (w : L2Unit) : Memℓp (fun n : ℕ => cosineCoeff w n) 2 := by
  have hcoe : (fun n : ℕ => cosineCoeff w n) = ⇑(cosineBasis.repr w) :=
    funext fun n => (cosineBasis_repr_apply w n).symm
  rw [hcoe]; exact lp.memℓp _

private lemma orthonormal_inner_eq_ite (m n : ℕ) :
    ⟪cosineBasisFun m, cosineBasisFun n⟫_ℝ = if m = n then 1 else 0 :=
  (orthonormal_iff_ite.mp orthonormal_cosineBasisFun) m n

private lemma inner_sum_cosineBasisFun (a b : ℕ → ℝ) (s : Finset ℕ) :
    ⟪∑ i ∈ s, a i • cosineBasisFun i, ∑ j ∈ s, b j • cosineBasisFun j⟫_ℝ =
      ∑ i ∈ s, a i * b i := by
  rw [sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, orthonormal_inner_eq_ite]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro hi'; exact absurd hi hi'

/-! ### 2. Neumann Laplacian, elliptic operator `A^γ`, inverse `(A^γ)⁻¹`, and `coupledOp` -/

/-- Boundary trace of the first weak derivative `(w'(0), w'(1))` on `H^2(0, 1)`. -/
@[expose] def neumannTraceL : H2Unit →L[ℝ] ℝ × ℝ :=
  (TauCeti.W1p.intervalTraceL (p := 2) zero_lt_one).comp (TauCeti.Wkp.derivW1pL 0 1 2)

theorem neumannTraceL_def (u : H2Unit) :
    neumannTraceL u = TauCeti.W1p.intervalTraceL zero_lt_one (TauCeti.Wkp.derivW1pL 0 1 2 u) := rfl

theorem neumannTraceL_apply (u : H2Unit) :
    neumannTraceL u =
      (TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one u ⟨0, left_mem_Icc.2 zero_le_one⟩,
        TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one u
          ⟨1, right_mem_Icc.2 zero_le_one⟩) := by
  rw [neumannTraceL_def, TauCeti.W1p.intervalTraceL_apply,
    TauCeti.Wkp.derivIntervalRepresentativeL_def]

theorem neumannTraceL_eq_evalDerivH2 (u : H2Unit) :
    neumannTraceL u =
      (evalDerivH2 u 0 (left_mem_Icc.2 zero_le_one),
        evalDerivH2 u 1 (right_mem_Icc.2 zero_le_one)) := by
  rw [neumannTraceL_apply, TauCeti.Wkp.derivIntervalRepresentativeL_def]
  rfl

/-- The closed subspace `{v ∈ H^2(0, 1) | v'(0) = 0 ∧ v'(1) = 0}` in `H^2(0, 1)`. -/
@[expose] def neumannH2Submodule : Submodule ℝ H2Unit := LinearMap.ker neumannTraceL.toLinearMap

/-- Alias for `neumannH2Submodule`. -/
abbrev neumannSubmodule : Submodule ℝ H2Unit := neumannH2Submodule

theorem mem_neumannH2Submodule_iff (u : H2Unit) :
    u ∈ neumannH2Submodule ↔ neumannTraceL u = (0, 0) :=
  LinearMap.mem_ker

theorem isClosed_neumannH2Submodule : IsClosed (neumannH2Submodule : Set H2Unit) :=
  isClosed_eq neumannTraceL.continuous continuous_const

/-- The domain `{w ∈ H^2(0, 1) | w'(0) = w'(1) = 0}` embedded as a submodule of `L^2(0, 1)`. -/
@[expose] def neumannDomain : Submodule ℝ L2Unit :=
  LinearMap.range ((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen)
    (p := 2) 2).toLinearMap.comp neumannH2Submodule.subtype)

/-- Alias for `neumannDomain`. -/
abbrev neumannDomainL2 : Submodule ℝ L2Unit := neumannDomain

theorem mem_neumannDomain_iff_exists (w : L2Unit) :
    w ∈ neumannDomain ↔
      ∃ u : H2Unit, neumannTraceL u = (0, 0) ∧ TauCeti.Wkp.value 2 u = w := by
  constructor
  · rintro ⟨⟨u, hu⟩, h⟩
    refine ⟨u, (mem_neumannH2Submodule_iff u).mp hu, ?_⟩
    change TauCeti.Wkp.valueL 2 u = w at h; rwa [TauCeti.Wkp.valueL_apply] at h
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, (mem_neumannH2Submodule_iff u).mpr hu⟩, TauCeti.Wkp.valueL_apply 2 u⟩

private theorem valueL_comp_subtype_injective :
    Function.Injective ((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen)
      (p := 2) 2).toLinearMap.comp neumannH2Submodule.subtype) := fun u v h => by
  apply Subtype.ext; apply TauCeti.Wkp.ext 2
  change TauCeti.Wkp.valueL 2 (u : H2Unit) = TauCeti.Wkp.valueL 2 (v : H2Unit) at h
  rwa [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply] at h

/-- Canonical linear equivalence between `neumannH2Submodule` and `neumannDomain`. -/
def neumannH2Equiv : neumannH2Submodule ≃ₗ[ℝ] neumannDomain :=
  LinearEquiv.ofInjective _ valueL_comp_subtype_injective

theorem coe_neumannH2Equiv_apply (u : neumannH2Submodule) :
    (neumannH2Equiv u : L2Unit) = TauCeti.Wkp.value 2 (u : H2Unit) :=
  TauCeti.Wkp.valueL_apply 2 (u : H2Unit)

theorem value_coe_neumannH2Equiv_symm (w : neumannDomain) :
    TauCeti.Wkp.value 2 ((neumannH2Equiv.symm w : neumannH2Submodule) : H2Unit) = (w : L2Unit) := by
  have h := congrArg Subtype.val (neumannH2Equiv.apply_symm_apply w)
  rwa [coe_neumannH2Equiv_apply] at h

/-- The second weak derivative `u ↦ u''` as a continuous linear map `H^2(0, 1) →L[ℝ] L^2(0, 1)`. -/
@[expose] def secondDerivL : H2Unit →L[ℝ] L2Unit :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))).comp
    (TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := unitIntervalOpen) (p := 2) 1)

/-- Alias for `secondDerivL`. -/
@[expose] def laplacianH2 (u : H2Unit) : L2Unit := secondDerivL u

theorem secondDerivL_coeFn_ae (u : H2Unit) :
    (secondDerivL u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x => TauCeti.Wkp.iteratedGradient 1 u x 1 := by
  rw [secondDerivL, ContinuousLinearMap.comp_apply, TauCeti.Wkp.iteratedGradientL_apply]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
    (TauCeti.Wkp.iteratedGradient 1 u)

theorem secondDerivL_eq_gradient_derivW1pL (u : H2Unit) :
    secondDerivL u = TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 1 2 u) :=
  Lp.ext ((secondDerivL_coeFn_ae u).trans (TauCeti.Wkp.gradient_derivW1pL_ae u).symm)

/-- The one-dimensional Neumann Laplacian `Δ w = w''` on `neumannDomain`. -/
@[expose] def laplacianNeumann : L2Unit →ₗ.[ℝ] L2Unit where
  domain := neumannDomain
  toFun := secondDerivL.toLinearMap.comp
    (neumannH2Submodule.subtype.comp neumannH2Equiv.symm.toLinearMap)

@[simp] theorem laplacianNeumann_domain : laplacianNeumann.domain = neumannDomain := rfl

@[simp]
theorem laplacianNeumann_apply (w : laplacianNeumann.domain) :
    laplacianNeumann w =
      secondDerivL ((neumannH2Equiv.symm ⟨w, w.property⟩ : neumannH2Submodule) : H2Unit) := rfl

theorem laplacianNeumann_neumannH2Equiv (u : neumannH2Submodule) :
    laplacianNeumann ⟨neumannH2Equiv u, (neumannH2Equiv u).property⟩ =
      secondDerivL (u : H2Unit) := by
  rw [laplacianNeumann_apply]; congr 2; exact neumannH2Equiv.symm_apply_apply u

/-- The elliptic operator `A^γ = γ I - Δ` on `D(A^γ) = neumannDomain`. -/
@[expose] def ellipticOp (γ : ℝ) : L2Unit →ₗ.[ℝ] L2Unit where
  domain := neumannDomain
  toFun :=
    let L : neumannDomain →ₗ[ℝ] L2Unit := laplacianNeumann.toFun
    γ • neumannDomain.subtype - L

@[simp] theorem ellipticOp_domain (γ : ℝ) : (ellipticOp γ).domain = neumannDomain := rfl

@[simp]
theorem ellipticOp_apply (γ : ℝ) (v : (ellipticOp γ).domain) :
    ellipticOp γ v = γ • (v : L2Unit) - laplacianNeumann ⟨v, v.property⟩ := rfl

private theorem cosineModeH2_exists (n : ℕ) :
    ∃ u : H2Unit,
      TauCeti.Wkp.value 2 u = cosineBasisFun n ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] deriv (cosineMode n) ∧
      secondDerivL u = -((n : ℝ) * Real.pi) ^ 2 • cosineBasisFun n := by
  have hc : ContDiffOn ℝ 2 (cosineMode n) (Set.Ioo 0 1) := (contDiff_cosineMode n 2).contDiffOn
  have h0 := cosineMode_memLp n
  have h1 := memLp_Ioo_of_continuous ((contDiff_cosineMode n 2).continuous_deriv (by norm_num))
  have h2 : MemLp (iteratedDeriv 2 (cosineMode n)) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [show iteratedDeriv 2 (cosineMode n) = fun x =>
      -((n : ℝ) * Real.pi) ^ 2 * cosineMode n x from funext (iteratedDeriv_two_cosineMode n)]
    exact h0.const_mul _
  obtain ⟨u, hu0, hu1, hu2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hc h0 h1 h2
  refine ⟨u, Lp.ext (hu0.trans (cosineBasisFun_coeFn_ae n).symm), hu1, Lp.ext ?_⟩
  refine (secondDerivL_coeFn_ae u).trans (hu2.trans ?_)
  filter_upwards [Lp.coeFn_smul (-((n : ℝ) * Real.pi) ^ 2) (cosineBasisFun n),
    cosineBasisFun_coeFn_ae n] with x hx1 hx2
  rw [iteratedDeriv_two_cosineMode, hx1, Pi.smul_apply, smul_eq_mul, hx2]

/-- The smooth cosine eigenmode `cosineMode n` lifted into `neumannH2Submodule`. -/
def cosineModeH2 (n : ℕ) : neumannH2Submodule :=
  let h := cosineModeH2_exists n
  ⟨h.choose, by
    rw [mem_neumannH2Submodule_iff, neumannTraceL_apply]
    have hrep : TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one h.choose =
        ⟨fun t : Icc (0 : ℝ) 1 => deriv (cosineMode n) t,
          ((contDiff_cosineMode n 2).continuous_deriv
            (by norm_num)).continuousOn.domRestrict⟩ := by
      rw [TauCeti.Wkp.derivIntervalRepresentativeL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff,
        TauCeti.Wkp.value_derivW1pL]
      filter_upwards [h.choose_spec.2.1, ae_restrict_mem measurableSet_Ioo] with t ht htI
      rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI)]; rfl
    rw [hrep]; ext <;> by_cases hn : n = 0 <;> simp [deriv_cosineMode, hn]⟩

@[simp] theorem value_cosineModeH2 (n : ℕ) :
    TauCeti.Wkp.value 2 (cosineModeH2 n : H2Unit) = cosineBasisFun n :=
  (cosineModeH2_exists n).choose_spec.1

theorem secondDerivL_cosineModeH2 (n : ℕ) :
    secondDerivL (cosineModeH2 n : H2Unit) = -((n : ℝ) * Real.pi) ^ 2 • cosineBasisFun n :=
  (cosineModeH2_exists n).choose_spec.2.2

theorem cosineBasisFun_mem_neumannDomain (n : ℕ) : cosineBasisFun n ∈ neumannDomain :=
  (mem_neumannDomain_iff_exists _).mpr
    ⟨cosineModeH2 n, (mem_neumannH2Submodule_iff _).mp (cosineModeH2 n).property,
      value_cosineModeH2 n⟩

@[simp]
theorem laplacianNeumann_cosineBasisFun (n : ℕ)
    (hmem : cosineBasisFun n ∈ laplacianNeumann.domain := cosineBasisFun_mem_neumannDomain n) :
    laplacianNeumann ⟨cosineBasisFun n, hmem⟩ =
      -((n : ℝ) * Real.pi) ^ 2 • cosineBasisFun n := by
  have heq : (⟨cosineBasisFun n, hmem⟩ : laplacianNeumann.domain) =
      ⟨neumannH2Equiv (cosineModeH2 n), (neumannH2Equiv (cosineModeH2 n)).property⟩ := by
    ext1; rw [coe_neumannH2Equiv_apply, value_cosineModeH2]
  rw [heq, laplacianNeumann_neumannH2Equiv, secondDerivL_cosineModeH2]

/-- Integration by parts twice for an arbitrary `u : H^2(0, 1)` against `cosineBasisFun n`,
retaining the boundary terms `(u'(0), u'(1)) = neumannTraceL u`. -/
theorem inner_secondDerivL_cosineBasisFun (u : H2Unit) (n : ℕ) :
    ⟪secondDerivL u, cosineBasisFun n⟫_ℝ =
      (neumannTraceL u).2 * cosineMode n 1 - (neumannTraceL u).1 * cosineMode n 0 -
        ((n : ℝ) * Real.pi) ^ 2 * ⟪TauCeti.Wkp.value 2 u, cosineBasisFun n⟫_ℝ := by
  let phi : H2Unit := cosineModeH2 n
  let phi1 : H1Unit := TauCeti.Wkp.lowerOrder 1 phi
  let u1 : H1Unit := TauCeti.Wkp.lowerOrder 1 u
  let dphi : H1Unit := TauCeti.Wkp.derivW1pL 0 1 2 phi
  let du : H1Unit := TauCeti.Wkp.derivW1pL 0 1 2 u
  have hphi_val : TauCeti.W1p.value phi1 = cosineBasisFun n :=
    (TauCeti.Wkp.value_lowerOrder_one phi).trans (value_cosineModeH2 n)
  have hphi_rep : TauCeti.W1p.intervalRepresentativeL zero_lt_one phi1 =
      ⟨fun t : Icc (0 : ℝ) 1 => cosineMode n t,
        (continuous_cosineMode n).continuousOn.domRestrict⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, hphi_val]
    filter_upwards [cosineBasisFun_coeFn_ae n, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI)]; rfl
  have hphi_trace : TauCeti.W1p.intervalTraceL zero_lt_one phi1 =
      (cosineMode n 0, cosineMode n 1) := by rw [TauCeti.W1p.intervalTraceL_apply, hphi_rep]; rfl
  have hdphi_trace : TauCeti.W1p.intervalTraceL zero_lt_one dphi = (0, 0) :=
    (mem_neumannH2Submodule_iff _).mp (cosineModeH2 n).property
  have hibp1 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one phi1 du
  have hibp2 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one dphi u1
  have hLHS1 : ∫ t in (0 : ℝ)..1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one phi1 (projIcc 0 1 zero_le_one t) *
        TauCeti.W1p.gradient du t = ⟪secondDerivL u, cosineBasisFun n⟫_ℝ := by
    rw [inner_L2Unit_eq, secondDerivL_eq_gradient_derivW1pL u]
    refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo ?_)
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one phi1] with t hrep
    have hvt := congrArg (fun f : L2Unit => (f : ℝ → ℝ) t) hphi_val
    rw [← hrep, hvt, mul_comm]
  have hRHS1 : ∫ t in (0 : ℝ)..1,
      TauCeti.W1p.gradient phi1 t *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one du (projIcc 0 1 zero_le_one t) =
      ∫ t in (0 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one dphi (projIcc 0 1 zero_le_one t) *
          TauCeti.W1p.gradient u1 t := by
    refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo ?_)
    have hvdphi := (TauCeti.Wkp.value_derivW1pL phi).symm
    have hvdu := TauCeti.Wkp.value_derivW1pL u
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one dphi,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one du] with t hd hdu
    have h1 := congrArg (fun f : L2Unit => (f : ℝ → ℝ) t) hvdphi
    have h2 := congrArg (fun f : L2Unit => (f : ℝ → ℝ) t) hvdu
    rw [h1, hd, ← hdu, h2]
  have hRHS2 : ∫ t in (0 : ℝ)..1,
      TauCeti.W1p.gradient dphi t *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one u1 (projIcc 0 1 zero_le_one t) =
      -((n : ℝ) * Real.pi) ^ 2 * ⟪TauCeti.Wkp.value 2 u, cosineBasisFun n⟫_ℝ := by
    rw [inner_L2Unit_eq]
    have hcongr : (fun t => TauCeti.W1p.gradient dphi t *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one u1 (projIcc 0 1 zero_le_one t)) =ᵐ[
        volume.restrict (Set.Ioo 0 1)]
        fun t => -((n : ℝ) * Real.pi) ^ 2 * (TauCeti.Wkp.value 2 u t * cosineBasisFun n t) := by
      have hgd : TauCeti.W1p.gradient dphi =
          -((n : ℝ) * Real.pi) ^ 2 • cosineBasisFun n :=
        (secondDerivL_eq_gradient_derivW1pL phi).symm.trans (secondDerivL_cosineModeH2 n)
      have hvu := TauCeti.Wkp.value_lowerOrder_one u
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u1,
        Lp.coeFn_smul (-((n : ℝ) * Real.pi) ^ 2) (cosineBasisFun n)] with t hu1 hsmul
      have hgv := (congrArg (fun f : L2Unit => (f : ℝ → ℝ) t) hgd).trans hsmul
      have hvt := congrArg (fun f : L2Unit => (f : ℝ → ℝ) t) hvu
      rw [hgv, Pi.smul_apply, smul_eq_mul, ← hu1, hvt]; ring
    rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo hcongr),
      intervalIntegral.integral_const_mul]
  rw [hphi_trace, ← neumannTraceL_def u, hLHS1] at hibp1
  rw [hdphi_trace] at hibp2
  linarith [hibp1, hibp2, hRHS1, hRHS2]

/-- Spectral formula for `laplacianNeumann` on `laplacianNeumann.domain`. -/
theorem inner_laplacianNeumann_cosineBasisFun (w : laplacianNeumann.domain) (n : ℕ) :
    ⟪laplacianNeumann w, cosineBasisFun n⟫_ℝ =
      -((n : ℝ) * Real.pi) ^ 2 * cosineCoeff (w : L2Unit) n := by
  let u := neumannH2Equiv.symm ⟨w, w.property⟩
  have hu : neumannTraceL (u : H2Unit) = (0, 0) := (mem_neumannH2Submodule_iff _).mp u.property
  have h := inner_secondDerivL_cosineBasisFun (u : H2Unit) n
  rw [hu, value_coe_neumannH2Equiv_symm ⟨w, w.property⟩] at h
  change ⟪secondDerivL (u : H2Unit), cosineBasisFun n⟫_ℝ = _
  rw [h, cosineCoeff_def, real_inner_comm (cosineBasisFun n) _]; ring

private theorem norm_sq_gradient_lowerOrder_of_mem_neumannH2 {u : H2Unit}
    (hu : neumannTraceL u = (0, 0)) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u)‖ ^ 2 =
      -⟪secondDerivL u, TauCeti.Wkp.value 2 u⟫_ℝ := by
  let u1 := TauCeti.Wkp.lowerOrder 1 u
  let du := TauCeti.Wkp.derivW1pL 0 1 2 u
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one u1 du
  have htrace : TauCeti.W1p.intervalTraceL zero_lt_one du = (0, 0) := hu
  rw [htrace] at hibp
  have hL : ∫ t in (0 : ℝ)..1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one u1 (projIcc 0 1 zero_le_one t) *
        TauCeti.W1p.gradient du t = ⟪TauCeti.Wkp.value 2 u, secondDerivL u⟫_ℝ := by
    rw [inner_L2Unit_eq, secondDerivL_eq_gradient_derivW1pL u]
    refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo ?_)
    have hvu := TauCeti.Wkp.value_lowerOrder_one u
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u1] with t ht
    have hvt := congrArg (fun f : L2Unit => (f : ℝ → ℝ) t) hvu
    rw [← ht, ← hvt]
  have hR : ∫ t in (0 : ℝ)..1,
      TauCeti.W1p.gradient u1 t *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one du (projIcc 0 1 zero_le_one t) =
      ‖TauCeti.W1p.gradient u1‖ ^ 2 := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo 0 1
    rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient u1)]
    change _ = ∫ x in Set.Ioo (0 : ℝ) 1, ‖(TauCeti.W1p.gradient u1 : ℝ → ℝ) x‖ ^ 2
    rw [setIntegral_Ioo_eq_interval 0 1 zero_le_one]
    refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo ?_)
    have hvdu := TauCeti.Wkp.value_derivW1pL u
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one du] with t ht
    have hvt := congrArg (fun f : L2Unit => (f : ℝ → ℝ) t) hvdu
    rw [← ht, hvt, Real.norm_eq_abs, sq_abs, sq]
  rw [hL, hR, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  rw [real_inner_comm]; linarith

private lemma cauchySeq_of_norm_sq_bound {E : Type*} [NormedAddCommGroup E]
    (term : ℕ → E) (b : ℕ → ℝ) (hb : Summable b) (hb0 : ∀ n, 0 ≤ b n)
    (hbound : ∀ s : Finset ℕ, ‖∑ n ∈ s, term n‖ ^ 2 ≤ ∑ n ∈ s, b n) :
    CauchySeq (fun N : ℕ => ∑ n ∈ Finset.range N, term n) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hb.hasSum.tendsto_sum_nat.cauchySeq
    (ε ^ 2) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  wlog hmn : m ≤ n
  · rw [dist_comm]; exact this term b hb hb0 hbound ε hε N hN n hn m hm (le_of_not_ge hmn)
  have hdist := hN n (hm.trans hmn) m hm
  rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hmn,
    abs_of_nonneg (Finset.sum_nonneg fun k _ => hb0 k)] at hdist
  have hdiff : ∑ k ∈ Finset.range n, term k - ∑ k ∈ Finset.range m, term k =
      ∑ k ∈ Finset.Ico m n, term k := (Finset.sum_Ico_eq_sub _ hmn).symm
  rw [dist_eq_norm, ← neg_sub, norm_neg, hdiff]
  have hsq : ‖∑ k ∈ Finset.Ico m n, term k‖ ^ 2 < ε ^ 2 :=
    (hbound (Finset.Ico m n)).trans_lt hdist
  nlinarith [norm_nonneg (∑ k ∈ Finset.Ico m n, term k), hε]

/-- Spectral characterization of the Neumann `H^2` domain in `L^2(0, 1)`. -/
theorem mem_neumannDomain_iff (w : L2Unit) :
    w ∈ neumannDomain ↔ Memℓp (fun n : ℕ => ((n : ℝ) * Real.pi) ^ 2 * cosineCoeff w n) 2 := by
  constructor
  · intro hw
    have hfun : (fun n : ℕ => ((n : ℝ) * Real.pi) ^ 2 * cosineCoeff w n) =
        -(fun n : ℕ => cosineCoeff (laplacianNeumann ⟨w, hw⟩) n) := by
      ext n
      have hin := inner_laplacianNeumann_cosineBasisFun ⟨w, hw⟩ n
      have hcomm := real_inner_comm (cosineBasisFun n) (laplacianNeumann ⟨w, hw⟩)
      simp only [Pi.neg_apply, cosineCoeff_def] at hin ⊢
      linarith [hin, hcomm]
    rw [hfun]; exact (cosineCoeff_memℓp _).neg
  · intro hmem
    let c : ℕ → ℝ := fun n => cosineCoeff w n
    let term : ℕ → H2Unit := fun n => c n • (cosineModeH2 n : H2Unit)
    have hterm_norm_sq : ∀ (s : Finset ℕ),
        ‖∑ n ∈ s, term n‖ ^ 2 ≤
          ∑ n ∈ s, (2 * (c n) ^ 2 + 2 * (((n : ℝ) * Real.pi) ^ 2 * c n) ^ 2) := by
      intro s
      let u : H2Unit := ∑ n ∈ s, term n
      have hu_mem : u ∈ neumannH2Submodule := neumannH2Submodule.sum_mem fun n _ =>
        neumannH2Submodule.smul_mem (c n) (cosineModeH2 n).property
      have hu_val : TauCeti.Wkp.value 2 u = ∑ n ∈ s, c n • cosineBasisFun n := by
        simp only [u, term, ← TauCeti.Wkp.valueL_apply 2, map_sum, map_smul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [TauCeti.Wkp.valueL_apply, value_cosineModeH2]
      have hu_dd : secondDerivL u =
          ∑ n ∈ s, (-((n : ℝ) * Real.pi) ^ 2 * c n) • cosineBasisFun n := by
        simp only [u, term, map_sum, map_smul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [secondDerivL_cosineModeH2, smul_smul]; ring_nf
      have hval_sq : ‖TauCeti.Wkp.value 2 u‖ ^ 2 = ∑ n ∈ s, (c n) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hu_val, inner_sum_cosineBasisFun]
        exact Finset.sum_congr rfl fun n _ => (sq (c n)).symm
      have hdd_sq : ‖secondDerivL u‖ ^ 2 = ∑ n ∈ s, (((n : ℝ) * Real.pi) ^ 2 * c n) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hu_dd, inner_sum_cosineBasisFun]
        exact Finset.sum_congr rfl fun n _ => by ring
      have hgrad_sq : ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u)‖ ^ 2 =
          ∑ n ∈ s, ((n : ℝ) * Real.pi) ^ 2 * (c n) ^ 2 := by
        rw [norm_sq_gradient_lowerOrder_of_mem_neumannH2 ((mem_neumannH2Submodule_iff u).mp hu_mem),
          hu_dd, hu_val, inner_sum_cosineBasisFun, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
      have hgrad_bound : ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u)‖ ^ 2 ≤
          ∑ n ∈ s, (c n) ^ 2 + ∑ n ∈ s, (((n : ℝ) * Real.pi) ^ 2 * c n) ^ 2 := by
        rw [hgrad_sq, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ => ?_
        have hsq : 0 ≤ (((n : ℝ) * Real.pi) ^ 2 - 1) ^ 2 * (c n) ^ 2 := by positivity
        nlinarith [sq_nonneg (((n : ℝ) * Real.pi) ^ 2 * c n), sq_nonneg (c n)]
      have hiter_eq : ‖TauCeti.Wkp.iteratedGradient 1 u‖ = ‖secondDerivL u‖ := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo 0 1
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          ← Lp.integral_norm_sq_eq_norm_sq (TauCeti.Wkp.iteratedGradient 1 u),
          ← Lp.integral_norm_sq_eq_norm_sq (secondDerivL u)]
        refine integral_congr_ae ?_
        filter_upwards [secondDerivL_coeFn_ae u] with x hx
        have h1 : ‖TauCeti.Wkp.iteratedGradient 1 u x‖ =
            |TauCeti.Wkp.iteratedGradient 1 u x 1| := by
          refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_) ?_
          · have hv : TauCeti.Wkp.iteratedGradient 1 u x v =
                v * TauCeti.Wkp.iteratedGradient 1 u x 1 := by
              simpa [smul_eq_mul, mul_one] using map_smul (TauCeti.Wkp.iteratedGradient 1 u x) v 1
            rw [hv, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          · simpa using (TauCeti.Wkp.iteratedGradient 1 u x).le_opNorm (1 : ℝ)
        rw [h1, hx, Real.norm_eq_abs, sq_abs]
      have hiter_sq : ‖TauCeti.Wkp.iteratedGradient 1 u‖ ^ 2 = ‖secondDerivL u‖ ^ 2 :=
        congrArg (· ^ 2) hiter_eq
      have hnorm_u := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u
      have hnorm_u1 : ‖TauCeti.Wkp.lowerOrder 1 u‖ ^ 2 =
          ‖TauCeti.Wkp.value 2 u‖ ^ 2 +
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u)‖ ^ 2 := by
        rw [← TauCeti.Wkp.value_lowerOrder_one u]
        exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _
      change ‖u‖ ^ 2 ≤ _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [hnorm_u, hnorm_u1, hiter_sq, hval_sq, hdd_sq, hgrad_bound]
    have hsum12 : Summable fun n : ℕ =>
        2 * (c n) ^ 2 + 2 * (((n : ℝ) * Real.pi) ^ 2 * c n) ^ 2 :=
      ((memℓp_two_summable (cosineCoeff_memℓp w)).mul_left 2).add
        ((memℓp_two_summable hmem).mul_left 2)
    have hcauchy := cauchySeq_of_norm_sq_bound term _ hsum12 (fun _ => by positivity) hterm_norm_sq
    have : CompleteSpace H2Unit := inferInstance
    obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hu_mem : u ∈ neumannH2Submodule :=
      isClosed_neumannH2Submodule.mem_of_tendsto hu_lim (Eventually.of_forall fun N =>
        neumannH2Submodule.sum_mem fun n _ =>
          neumannH2Submodule.smul_mem (c n) (cosineModeH2 n).property)
    have hu_val : TauCeti.Wkp.value 2 u = w := by
      have htend_val : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, c n • cosineBasisFun n)
          atTop (𝓝 (TauCeti.Wkp.value 2 u)) := by
        have hcont := ((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen)
          (p := 2) 2).continuous.tendsto u).comp hu_lim
        rw [TauCeti.Wkp.valueL_apply] at hcont
        refine hcont.congr fun N => ?_
        simp only [Function.comp_apply, term, map_sum, map_smul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [TauCeti.Wkp.valueL_apply, value_cosineModeH2]
      exact tendsto_nhds_unique htend_val (hasSum_cosineBasis w).tendsto_sum_nat
    exact (mem_neumannDomain_iff_exists w).mpr ⟨u, (mem_neumannH2Submodule_iff u).mp hu_mem, hu_val⟩

/-- Norm convergence of the Fourier–cosine expansion of `u : neumannH2Submodule` in `H^2(0, 1)`. -/
theorem tendsto_cosineModeH2_sum (u : neumannH2Submodule) :
    Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, cosineCoeff (TauCeti.Wkp.value 2 (u : H2Unit)) n •
        (cosineModeH2 n : H2Unit))
      atTop (𝓝 (u : H2Unit)) := by
  let w : L2Unit := TauCeti.Wkp.value 2 (u : H2Unit)
  have hw_dom : w ∈ neumannDomain :=
    (mem_neumannDomain_iff_exists w).mpr ⟨u, (mem_neumannH2Submodule_iff _).mp u.property, rfl⟩
  have hmem := (mem_neumannDomain_iff w).mp hw_dom
  let c : ℕ → ℝ := fun n => cosineCoeff w n
  let term : ℕ → H2Unit := fun n => c n • (cosineModeH2 n : H2Unit)
  have hterm_norm_sq : ∀ (s : Finset ℕ),
      ‖∑ n ∈ s, term n‖ ^ 2 ≤
        ∑ n ∈ s, (2 * (c n) ^ 2 + 2 * (((n : ℝ) * Real.pi) ^ 2 * c n) ^ 2) := by
    intro s
    let us : H2Unit := ∑ n ∈ s, term n
    have hus_mem : us ∈ neumannH2Submodule := neumannH2Submodule.sum_mem fun n _ =>
      neumannH2Submodule.smul_mem (c n) (cosineModeH2 n).property
    have hus_val : TauCeti.Wkp.value 2 us = ∑ n ∈ s, c n • cosineBasisFun n := by
      simp only [us, term, ← TauCeti.Wkp.valueL_apply 2, map_sum, map_smul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [TauCeti.Wkp.valueL_apply, value_cosineModeH2]
    have hus_dd : secondDerivL us =
        ∑ n ∈ s, (-((n : ℝ) * Real.pi) ^ 2 * c n) • cosineBasisFun n := by
      simp only [us, term, map_sum, map_smul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [secondDerivL_cosineModeH2, smul_smul]; ring_nf
    have hval_sq : ‖TauCeti.Wkp.value 2 us‖ ^ 2 = ∑ n ∈ s, (c n) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hus_val, inner_sum_cosineBasisFun]
      exact Finset.sum_congr rfl fun n _ => (sq (c n)).symm
    have hdd_sq : ‖secondDerivL us‖ ^ 2 = ∑ n ∈ s, (((n : ℝ) * Real.pi) ^ 2 * c n) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hus_dd, inner_sum_cosineBasisFun]
      exact Finset.sum_congr rfl fun n _ => by ring
    have hgrad_sq : ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 us)‖ ^ 2 =
        ∑ n ∈ s, ((n : ℝ) * Real.pi) ^ 2 * (c n) ^ 2 := by
      rw [norm_sq_gradient_lowerOrder_of_mem_neumannH2 ((mem_neumannH2Submodule_iff us).mp hus_mem),
        hus_dd, hus_val, inner_sum_cosineBasisFun, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    have hgrad_bound : ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 us)‖ ^ 2 ≤
        ∑ n ∈ s, (c n) ^ 2 + ∑ n ∈ s, (((n : ℝ) * Real.pi) ^ 2 * c n) ^ 2 := by
      rw [hgrad_sq, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      have hsq : 0 ≤ (((n : ℝ) * Real.pi) ^ 2 - 1) ^ 2 * (c n) ^ 2 := by positivity
      nlinarith [sq_nonneg (((n : ℝ) * Real.pi) ^ 2 * c n), sq_nonneg (c n)]
    have hiter_eq : ‖TauCeti.Wkp.iteratedGradient 1 us‖ = ‖secondDerivL us‖ := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo 0 1
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← Lp.integral_norm_sq_eq_norm_sq (TauCeti.Wkp.iteratedGradient 1 us),
        ← Lp.integral_norm_sq_eq_norm_sq (secondDerivL us)]
      refine integral_congr_ae ?_
      filter_upwards [secondDerivL_coeFn_ae us] with x hx
      have h1 : ‖TauCeti.Wkp.iteratedGradient 1 us x‖ =
          |TauCeti.Wkp.iteratedGradient 1 us x 1| := by
        refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_) ?_
        · have hv : TauCeti.Wkp.iteratedGradient 1 us x v =
              v * TauCeti.Wkp.iteratedGradient 1 us x 1 := by
            simpa [smul_eq_mul, mul_one] using map_smul (TauCeti.Wkp.iteratedGradient 1 us x) v 1
          rw [hv, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
        · simpa using (TauCeti.Wkp.iteratedGradient 1 us x).le_opNorm (1 : ℝ)
      rw [h1, hx, Real.norm_eq_abs, sq_abs]
    have hiter_sq : ‖TauCeti.Wkp.iteratedGradient 1 us‖ ^ 2 = ‖secondDerivL us‖ ^ 2 :=
      congrArg (· ^ 2) hiter_eq
    have hnorm_u := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 us
    have hnorm_u1 : ‖TauCeti.Wkp.lowerOrder 1 us‖ ^ 2 =
        ‖TauCeti.Wkp.value 2 us‖ ^ 2 +
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 us)‖ ^ 2 := by
      rw [← TauCeti.Wkp.value_lowerOrder_one us]
      exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _
    change ‖us‖ ^ 2 ≤ _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith [hnorm_u, hnorm_u1, hiter_sq, hval_sq, hdd_sq, hgrad_bound]
  have hsum12 : Summable fun n : ℕ =>
      2 * (c n) ^ 2 + 2 * (((n : ℝ) * Real.pi) ^ 2 * c n) ^ 2 :=
    ((memℓp_two_summable (cosineCoeff_memℓp w)).mul_left 2).add
      ((memℓp_two_summable hmem).mul_left 2)
  have hcauchy := cauchySeq_of_norm_sq_bound term _ hsum12 (fun _ => by positivity) hterm_norm_sq
  have : CompleteSpace H2Unit := inferInstance
  obtain ⟨u', hu'_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu'_val : TauCeti.Wkp.value 2 u' = w := by
    have htend_val : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, c n • cosineBasisFun n)
        atTop (𝓝 (TauCeti.Wkp.value 2 u')) := by
      have hcont := ((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen)
        (p := 2) 2).continuous.tendsto u').comp hu'_lim
      rw [TauCeti.Wkp.valueL_apply] at hcont
      refine hcont.congr fun N => ?_
      simp only [Function.comp_apply, term, map_sum, map_smul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [TauCeti.Wkp.valueL_apply, value_cosineModeH2]
    exact tendsto_nhds_unique htend_val (hasSum_cosineBasis w).tendsto_sum_nat
  have hu_eq : u' = (u : H2Unit) := TauCeti.Wkp.ext 2 hu'_val
  simpa only [hu_eq] using hu'_lim

theorem exists_bound_inv_gamma {γ : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, |((γ + ((n : ℝ) * Real.pi) ^ 2)⁻¹)| ≤ C) ∧
      (∀ n : ℕ, ((n : ℝ) * Real.pi) ^ 2 * |((γ + ((n : ℝ) * Real.pi) ^ 2)⁻¹)| ≤ C) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (2 * |γ| + 1) / Real.pi)
  have hN_sq : ∀ n : ℕ, N ≤ n → 2 * |γ| + 1 ≤ ((n : ℝ) * Real.pi) ^ 2 := fun n hn => by
    have h1 : Real.sqrt (2 * |γ| + 1) < (N : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hN
    have h2 : Real.sqrt (2 * |γ| + 1) ≤ (n : ℝ) * Real.pi :=
      h1.le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) Real.pi_pos.le)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let f : ℕ → ℝ := fun n => (1 + ((n : ℝ) * Real.pi) ^ 2) * |(γ + ((n : ℝ) * Real.pi) ^ 2)⁻¹|
  let C_fin : ℝ := ∑ n ∈ Finset.range N, f n
  refine ⟨max 2 C_fin, by norm_num, fun n => ?_, fun n => ?_⟩
  · by_cases hn : N ≤ n
    · have hpos : 1 ≤ γ + ((n : ℝ) * Real.pi) ^ 2 := by
        linarith [hN_sq n hn, abs_nonneg γ, neg_abs_le γ]
      rw [abs_of_pos (inv_pos.mpr (by linarith))]
      exact (inv_le_one_of_one_le₀ hpos).trans (le_trans (by norm_num) (le_max_left 2 C_fin))
    · have h1 : |(γ + ((n : ℝ) * Real.pi) ^ 2)⁻¹| ≤ f n :=
        le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
      have h2 : f n ≤ C_fin := Finset.single_le_sum (fun k _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
      exact h1.trans (h2.trans (le_max_right 2 C_fin))
  · by_cases hn : N ≤ n
    · have hpos : ((n : ℝ) * Real.pi) ^ 2 / 2 ≤ γ + ((n : ℝ) * Real.pi) ^ 2 := by
        linarith [hN_sq n hn, neg_abs_le γ]
      have hpos' : 0 < γ + ((n : ℝ) * Real.pi) ^ 2 := by linarith [hN_sq n hn, abs_nonneg γ]
      rw [abs_of_pos (inv_pos.mpr hpos')]
      have hdiv : ((n : ℝ) * Real.pi) ^ 2 * (γ + ((n : ℝ) * Real.pi) ^ 2)⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hpos']; linarith
      exact hdiv.trans (le_max_left 2 C_fin)
    · have h1 : ((n : ℝ) * Real.pi) ^ 2 * |(γ + ((n : ℝ) * Real.pi) ^ 2)⁻¹| ≤ f n :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
      have h2 : f n ≤ C_fin := Finset.single_le_sum (fun k _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
      exact h1.trans (h2.trans (le_max_right 2 C_fin))

/-- Bounded inverse `(A^γ)⁻¹ = (γ I - Δ)⁻¹ : L^2(0, 1) →L[ℝ] L^2(0, 1)` when `γ ≠ -(nπ)^2`. -/
def ellipticOpInv (γ : ℝ) (_hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    L2Unit →L[ℝ] L2Unit :=
  let C := (exists_bound_inv_gamma (γ := γ)).choose
  let hC0 := (exists_bound_inv_gamma (γ := γ)).choose_spec.1
  let hC1 := (exists_bound_inv_gamma (γ := γ)).choose_spec.2.1
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let diag : lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
    lp.mapCLM 2 (fun n => (γ + ((n : ℝ) * Real.pi) ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ) hC0
      (fun n => by simpa [norm_smul, ContinuousLinearMap.norm_id, Real.norm_eq_abs] using hC1 n)
  cosineBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (diag.comp cosineBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem ellipticOpInv_cosineCoeff (γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (w : L2Unit) (n : ℕ) :
    cosineCoeff (ellipticOpInv γ hγ w) n = (γ + ((n : ℝ) * Real.pi) ^ 2)⁻¹ * cosineCoeff w n := by
  rw [← cosineBasis_repr_apply, ellipticOpInv]; simp [cosineBasis_repr_apply]

theorem ellipticOpInv_mem_neumannDomain (γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (w : L2Unit) : ellipticOpInv γ hγ w ∈ neumannDomain := by
  rw [mem_neumannDomain_iff]
  obtain ⟨C, -, -, hC2⟩ := exists_bound_inv_gamma (γ := γ)
  refine ((cosineCoeff_memℓp w).norm.const_mul C).mono fun n => ?_
  rw [ellipticOpInv_cosineCoeff, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc, abs_mul,
    abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hC2 n) (abs_nonneg _)

@[simp]
theorem ellipticOp_comp_ellipticOpInv (γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (w : L2Unit)
    (hmem : ellipticOpInv γ hγ w ∈ (ellipticOp γ).domain :=
      ellipticOpInv_mem_neumannDomain γ hγ w) :
    ellipticOp γ ⟨ellipticOpInv γ hγ w, hmem⟩ = w := by
  apply cosineBasis.repr.injective; ext n
  rw [cosineBasis_repr_apply, cosineBasis_repr_apply, ellipticOp_apply,
    cosineCoeff_def, inner_sub_right, inner_smul_right, ← cosineCoeff_def, ← cosineCoeff_def,
    cosineCoeff_def (laplacianNeumann _), real_inner_comm,
    inner_laplacianNeumann_cosineBasisFun, ellipticOpInv_cosineCoeff]
  have hne : γ + ((n : ℝ) * Real.pi) ^ 2 ≠ 0 := fun h => hγ n (by linarith)
  rw [mul_pow] at hne ⊢; field_simp [hne]; ring

theorem ellipticOpInv_comp_ellipticOp (γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (v : (ellipticOp γ).domain) :
    ellipticOpInv γ hγ (ellipticOp γ v) = (v : L2Unit) := by
  apply cosineBasis.repr.injective; ext n
  rw [cosineBasis_repr_apply, cosineBasis_repr_apply, ellipticOpInv_cosineCoeff,
    ellipticOp_apply, cosineCoeff_def, inner_sub_right, inner_smul_right,
    ← cosineCoeff_def, ← cosineCoeff_def, cosineCoeff_def (laplacianNeumann _),
    real_inner_comm, inner_laplacianNeumann_cosineBasisFun]
  have hne : γ + ((n : ℝ) * Real.pi) ^ 2 ≠ 0 := fun h => hγ n (by linarith)
  rw [mul_pow] at hne ⊢; field_simp [hne]; ring

theorem ellipticOp_eq_iff (γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (v : (ellipticOp γ).domain) (w : L2Unit) :
    ellipticOp γ v = w ↔ (v : L2Unit) = ellipticOpInv γ hγ w :=
  ⟨fun h => by rw [← h, ellipticOpInv_comp_ellipticOp], fun h => by
    have hv : v = ⟨ellipticOpInv γ hγ w, ellipticOpInv_mem_neumannDomain γ hγ w⟩ := Subtype.ext h
    rw [hv, ellipticOp_comp_ellipticOpInv]⟩

/-- The coupled parabolic–elliptic generator
`A = Δ - ρ I + α β (γ I - Δ)⁻¹` on `D(A) = neumannDomain`. -/
@[expose] def coupledOp (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    L2Unit →ₗ.[ℝ] L2Unit where
  domain := neumannDomain
  toFun :=
    let L : neumannDomain →ₗ[ℝ] L2Unit := laplacianNeumann.toFun
    L - ρ • neumannDomain.subtype +
      (α * β) • (ellipticOpInv γ hγ).toLinearMap.comp neumannDomain.subtype

@[simp] theorem coupledOp_domain (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) :
    (coupledOp ρ α β γ hγ).domain = neumannDomain := rfl

@[simp]
theorem coupledOp_apply (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (w : (coupledOp ρ α β γ hγ).domain) :
    coupledOp ρ α β γ hγ w =
      laplacianNeumann ⟨w, w.property⟩ - ρ • (w : L2Unit) +
        (α * β) • ellipticOpInv γ hγ (w : L2Unit) := rfl

/-- Explicit eigenvalues `λ_n = -ρ + αβ / (γ + (nπ)^2) - (nπ)^2` of `coupledOp`. -/
@[expose] def coupledEigenvalue (ρ α β γ : ℝ) (n : ℕ) : ℝ :=
  -ρ + α * β / (γ + ((n : ℝ) * Real.pi) ^ 2) - ((n : ℝ) * Real.pi) ^ 2

theorem coupledEigenvalue_def (ρ α β γ : ℝ) (n : ℕ) :
    coupledEigenvalue ρ α β γ n =
      -ρ + α * β / (γ + ((n : ℝ) * Real.pi) ^ 2) - ((n : ℝ) * Real.pi) ^ 2 := rfl

theorem inner_coupledOp_cosineBasisFun (ρ α β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (w : (coupledOp ρ α β γ hγ).domain) (n : ℕ) :
    ⟪coupledOp ρ α β γ hγ w, cosineBasisFun n⟫_ℝ =
      coupledEigenvalue ρ α β γ n * cosineCoeff (w : L2Unit) n := by
  have hL := inner_laplacianNeumann_cosineBasisFun ⟨(w : L2Unit), w.property⟩ n
  rw [coupledOp_apply, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left, hL,
    real_inner_comm _ (ellipticOpInv γ hγ (w : L2Unit)), ← cosineCoeff_def,
    ellipticOpInv_cosineCoeff, real_inner_comm _ (w : L2Unit), ← cosineCoeff_def]
  simp only [coupledEigenvalue, div_eq_mul_inv, RCLike.conj_to_real]; ring

theorem coupledOp_cosineBasisFun (ρ α β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (n : ℕ)
    (hmem : cosineBasisFun n ∈ (coupledOp ρ α β γ hγ).domain :=
      cosineBasisFun_mem_neumannDomain n) :
    coupledOp ρ α β γ hγ ⟨cosineBasisFun n, hmem⟩ =
      coupledEigenvalue ρ α β γ n • cosineBasisFun n := by
  apply cosineBasis.repr.injective; ext m
  rw [cosineBasis_repr_apply, cosineCoeff_def, real_inner_comm,
    inner_coupledOp_cosineBasisFun, cosineCoeff_cosineBasisFun, cosineBasis_repr_apply,
    cosineCoeff_smul, cosineCoeff_cosineBasisFun]
  split_ifs with h <;> simp [h]

/-! ### 1b. General `H^2 × H^1` integration by parts and 1D Agmon's inequality -/

/-- Integration by parts for `H^2(0, 1) × H^1(0, 1)`:
`⟪u'', φ⟫ = u'(1) φ(1) - u'(0) φ(0) - ⟪u', φ'⟫`. -/
theorem inner_secondDerivL_valH1 (u : H2Unit) (φ : H1Unit) :
    ⟪secondDerivL u, valH1 φ⟫_ℝ =
      (evalDerivH2 u 1 (right_mem_Icc.2 zero_le_one) *
          evalH1 φ 1 (right_mem_Icc.2 zero_le_one) -
        evalDerivH2 u 0 (left_mem_Icc.2 zero_le_one) *
          evalH1 φ 0 (left_mem_Icc.2 zero_le_one)) -
        ⟪derivH1 (toH1 u), derivH1 φ⟫_ℝ := by
  let du : H1Unit := derivH2 u
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one φ du
  have hLHS : ∫ t in (0 : ℝ)..1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one φ (projIcc 0 1 zero_le_one t) *
        TauCeti.W1p.gradient du t = ⟪secondDerivL u, valH1 φ⟫_ℝ := by
    rw [real_inner_comm, inner_L2Unit_eq]
    refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo ?_)
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one φ] with t hrep
    rw [← hrep]
    have hsd : secondDerivL u = TauCeti.W1p.gradient du := secondDerivL_eq_gradient_derivW1pL u
    rw [hsd]; rfl
  have hRHS : ∫ t in (0 : ℝ)..1,
      TauCeti.W1p.gradient φ t *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one du (projIcc 0 1 zero_le_one t) =
      ⟪derivH1 (toH1 u), derivH1 φ⟫_ℝ := by
    rw [real_inner_comm, inner_L2Unit_eq]
    refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo ?_)
    have hvdu : valH1 du = derivH1 (toH1 u) := TauCeti.Wkp.value_derivW1pL u
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one du] with t hrep
    have hvt := congrArg (fun f : L2Unit => (f : ℝ → ℝ) t) hvdu
    change TauCeti.W1p.gradient φ t * _ = (derivH1 φ : ℝ → ℝ) t * (derivH1 (toH1 u) : ℝ → ℝ) t
    rw [← hrep]
    exact congrArg ((derivH1 φ : ℝ → ℝ) t * ·) hvt
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply] at hibp
  have h1 : (TauCeti.W1p.intervalRepresentativeL zero_lt_one φ ⟨1, right_mem_Icc.2 zero_le_one⟩) *
      (TauCeti.W1p.intervalRepresentativeL zero_lt_one du ⟨1, right_mem_Icc.2 zero_le_one⟩) =
      evalDerivH2 u 1 (right_mem_Icc.2 zero_le_one) *
        evalH1 φ 1 (right_mem_Icc.2 zero_le_one) := by
    rw [mul_comm]; rfl
  have h0 : (TauCeti.W1p.intervalRepresentativeL zero_lt_one φ ⟨0, left_mem_Icc.2 zero_le_one⟩) *
      (TauCeti.W1p.intervalRepresentativeL zero_lt_one du ⟨0, left_mem_Icc.2 zero_le_one⟩) =
      evalDerivH2 u 0 (left_mem_Icc.2 zero_le_one) *
        evalH1 φ 0 (left_mem_Icc.2 zero_le_one) := by
    rw [mul_comm]; rfl
  linarith [hibp, hLHS, hRHS, h1, h0]

/-- Integration by parts for `H^2(0, 1) × H^2(0, 1)`:
`⟪u'', w⟫ = u'(1) w(1) - u'(0) w(0) - ⟪u', w'⟫`. -/
theorem inner_secondDerivL_valH2 (u w : H2Unit) :
    ⟪secondDerivL u, valH2 w⟫_ℝ =
      (evalDerivH2 u 1 (right_mem_Icc.2 zero_le_one) *
          evalH1 (toH1 w) 1 (right_mem_Icc.2 zero_le_one) -
        evalDerivH2 u 0 (left_mem_Icc.2 zero_le_one) *
          evalH1 (toH1 w) 0 (left_mem_Icc.2 zero_le_one)) -
        ⟪derivH1 (toH1 u), derivH1 (toH1 w)⟫_ℝ := by
  have hval : valH1 (toH1 w) = valH2 w := TauCeti.Wkp.value_lowerOrder_one w
  rw [← hval]
  exact inner_secondDerivL_valH1 u (toH1 w)

/-- One-dimensional Agmon's inequality on `H^1(0, 1)`:
`u(x)^2 ≤ ‖u‖_{L^2}^2 + 2 ‖u‖_{L^2} ‖u'‖_{L^2}` for every `x ∈ [0, 1]`. -/
theorem evalH1_sq_le (u : H1Unit) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    evalH1 u x hx ^ 2 ≤ ‖valH1 u‖ ^ 2 + 2 * ‖valH1 u‖ * ‖derivH1 u‖ := by
  let f : ℝ → ℝ := fun t => repH1 u (projIcc 0 1 zero_le_one t)
  have hf_cont : Continuous f := (repH1 u).continuous.comp continuous_projIcc
  have hf_ac : AbsolutelyContinuousOnInterval f 0 1 :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one u
  have hf_deriv : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 → HasDerivAt f (derivH1 u t) t :=
    TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one u
  have hint_d : IntervalIntegrable (derivH1 u : ℝ → ℝ) volume 0 1 :=
    hf_ac.intervalIntegrable_of_ae_hasDerivAt hf_deriv
  have hint_prod : IntervalIntegrable (fun t => f t * derivH1 u t) volume 0 1 :=
    hint_d.continuousOn_mul hf_cont.continuousOn
  have hcs : ∫ t in (0 : ℝ)..1, |f t * derivH1 u t| ≤ ‖valH1 u‖ * ‖derivH1 u‖ := by
    let vAbs : L2Unit := (Lp.memLp (valH1 u)).norm.toLp (fun t => ‖(valH1 u : ℝ → ℝ) t‖)
    let dAbs : L2Unit := (Lp.memLp (derivH1 u)).norm.toLp (fun t => ‖(derivH1 u : ℝ → ℝ) t‖)
    have hv_norm : ‖vAbs‖ = ‖valH1 u‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
    have hd_norm : ‖dAbs‖ = ‖derivH1 u‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
    have heq : ∫ t in (0 : ℝ)..1, |f t * derivH1 u t| = ⟪vAbs, dAbs⟫_ℝ := by
      rw [inner_L2Unit_eq]
      refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo ?_)
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u,
        (Lp.memLp (valH1 u)).norm.coeFn_toLp,
        (Lp.memLp (derivH1 u)).norm.coeFn_toLp] with t hrep hv hd
      have hval_eq : (valH1 u : ℝ → ℝ) t = f t := hrep
      rw [hv, hd, hval_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    rw [heq, ← hv_norm, ← hd_norm]
    exact real_inner_le_norm vAbs dAbs
  have hpt : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      f x ^ 2 ≤ f y ^ 2 + 2 * ‖valH1 u‖ * ‖derivH1 u‖ := by
    intro y hy
    have hsub_cc : Set.uIcc y x ⊆ Set.uIcc (0 : ℝ) 1 :=
      uIcc_subset_uIcc (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hy)
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)
    have hsub_oc : Set.uIoc y x ⊆ Set.uIoc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one]
      exact Ioc_subset_Ioc (le_min hy.1 hx.1) (max_le hy.2 hx.2)
    have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hf_ac.mono hsub_cc) (hf_ac.mono hsub_cc)
      (hf_deriv.mono fun t ht hmem => ht (hsub_oc hmem))
      (hf_deriv.mono fun t ht hmem => ht (hsub_oc hmem))
    have hmul_comm : ∫ t in y..x, derivH1 u t * f t = ∫ t in y..x, f t * derivH1 u t :=
      intervalIntegral.integral_congr fun _ _ => mul_comm _ _
    have hdiff : f x ^ 2 - f y ^ 2 = 2 * ∫ t in y..x, f t * derivH1 u t := by
      rw [hmul_comm] at hibp; linarith [hibp]
    have habs : |∫ t in y..x, f t * derivH1 u t| ≤ ‖valH1 u‖ * ‖derivH1 u‖ := by
      have h1 : |∫ t in y..x, f t * derivH1 u t| ≤ abs (∫ t in y..x, |f t * derivH1 u t|) := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_abs_integral_norm
            (a := y) (b := x) (f := fun t => f t * derivH1 u t)
      have h2 :
          abs (∫ t in y..x, |f t * derivH1 u t|) ≤ ∫ t in (0 : ℝ)..1, |f t * derivH1 u t| := by
        rcases le_total y x with hyx | hxy
        · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hyx fun _ _ => abs_nonneg _)]
          exact intervalIntegral.integral_mono_interval hy.1 hyx hx.2
            (Eventually.of_forall fun _ => abs_nonneg _) hint_prod.abs
        · rw [intervalIntegral.integral_symm x y, abs_neg,
            abs_of_nonneg (intervalIntegral.integral_nonneg hxy fun _ _ => abs_nonneg _)]
          exact intervalIntegral.integral_mono_interval hx.1 hxy hy.2
            (Eventually.of_forall fun _ => abs_nonneg _) hint_prod.abs
      exact h1.trans (h2.trans hcs)
    linarith [hdiff, (abs_le.mp habs).2, mul_assoc 2 ‖valH1 u‖ ‖derivH1 u‖]
  have hint_sq : ∫ y in (0 : ℝ)..1, f y ^ 2 = ‖valH1 u‖ ^ 2 := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo 0 1
    rw [← Lp.integral_norm_sq_eq_norm_sq (valH1 u)]
    change _ = ∫ y in Set.Ioo (0 : ℝ) 1, ‖(valH1 u : ℝ → ℝ) y‖ ^ 2
    rw [setIntegral_Ioo_eq_interval 0 1 zero_le_one]
    refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo ?_)
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u] with y hy
    have hy' : (valH1 u : ℝ → ℝ) y = f y := hy
    rw [hy', Real.norm_eq_abs, sq_abs]
  have hmono : (∫ _ in (0 : ℝ)..1, f x ^ 2) ≤
      ∫ y in (0 : ℝ)..1, (f y ^ 2 + 2 * ‖valH1 u‖ * ‖derivH1 u‖) :=
    intervalIntegral.integral_mono_on zero_le_one
      (continuous_const.intervalIntegrable 0 1)
      (((hf_cont.pow 2).add continuous_const).intervalIntegrable 0 1) hpt
  have hlhs : ∫ _ in (0 : ℝ)..1, f x ^ 2 = f x ^ 2 := by simp
  have hf2_int : IntervalIntegrable (fun y => f y ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun y => f y ^ 2).intervalIntegrable 0 1
  have hrhs : ∫ y in (0 : ℝ)..1, (f y ^ 2 + 2 * ‖valH1 u‖ * ‖derivH1 u‖) =
      ‖valH1 u‖ ^ 2 + 2 * ‖valH1 u‖ * ‖derivH1 u‖ := by
    rw [intervalIntegral.integral_add hf2_int
      (continuous_const.intervalIntegrable 0 1), hint_sq, intervalIntegral.integral_const]
    simp
  have hfx : f x = evalH1 u x hx := by
    dsimp only [f, evalH1]; rw [projIcc_of_mem zero_le_one hx]
  rw [← hfx]
  linarith [hmono, hlhs, hrhs]

/-- Quadratic Young-bounded 1D Agmon's inequality:
`u(x)^2 ≤ 2 (‖u‖_{L^2}^2 + ‖u'‖_{L^2}^2)` for every `x ∈ [0, 1]`. -/
theorem evalH1_sq_le_two_mul (u : H1Unit) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    evalH1 u x hx ^ 2 ≤ 2 * (‖valH1 u‖ ^ 2 + ‖derivH1 u‖ ^ 2) := by
  have hsq : 0 ≤ (‖valH1 u‖ - ‖derivH1 u‖) ^ 2 := sq_nonneg _
  linarith [evalH1_sq_le u hx, sq_nonneg ‖valH1 u‖, sq_nonneg ‖derivH1 u‖]

/-- Weighted Young-bounded 1D Agmon's inequality for any `ε > 0`:
`u(x)^2 ≤ (1 + ε⁻¹) ‖u‖_{L^2}^2 + ε ‖u'‖_{L^2}^2` for every `x ∈ [0, 1]`. -/
theorem evalH1_sq_le_weighted (u : H1Unit) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    evalH1 u x hx ^ 2 ≤ (1 + ε⁻¹) * ‖valH1 u‖ ^ 2 + ε * ‖derivH1 u‖ ^ 2 := by
  have hsq : 0 ≤ (‖valH1 u‖ - ε * ‖derivH1 u‖) ^ 2 := sq_nonneg _
  have hdiv : 2 * ‖valH1 u‖ * ‖derivH1 u‖ ≤ ε⁻¹ * ‖valH1 u‖ ^ 2 + ε * ‖derivH1 u‖ ^ 2 := by
    have hmul : 2 * ε * (‖valH1 u‖ * ‖derivH1 u‖) ≤
        ‖valH1 u‖ ^ 2 + ε ^ 2 * ‖derivH1 u‖ ^ 2 := by linarith
    calc 2 * ‖valH1 u‖ * ‖derivH1 u‖
        = (2 * ε * (‖valH1 u‖ * ‖derivH1 u‖)) / ε := by field_simp [hε.ne']
      _ ≤ (‖valH1 u‖ ^ 2 + ε ^ 2 * ‖derivH1 u‖ ^ 2) / ε :=
          div_le_div_of_nonneg_right hmul hε.le
      _ = ε⁻¹ * ‖valH1 u‖ ^ 2 + ε * ‖derivH1 u‖ ^ 2 := by field_simp [hε.ne']
  linarith [evalH1_sq_le u hx]

/-- Square-root form of 1D Agmon's inequality on `H^1(0, 1)`:
`|u(x)| ≤ √(‖u‖_{L^2}^2 + 2 ‖u‖_{L^2} ‖u'‖_{L^2})` for every `x ∈ [0, 1]`. -/
theorem evalH1_abs_le_agmon (u : H1Unit) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |evalH1 u x hx| ≤ Real.sqrt (‖valH1 u‖ ^ 2 + 2 * ‖valH1 u‖ * ‖derivH1 u‖) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (evalH1_sq_le u hx)

end Papers.arxiv_2309_00093

end
