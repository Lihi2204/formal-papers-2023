/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxia Liang, Jonathan R. Partington,
   "Cyclic nearly invariant subspaces for semigroups of isometries", arXiv:2309.08306v1,
   https://arxiv.org/abs/2309.08306v1, DOI: https://doi.org/10.1007/s00209-024-03534-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2309_08306.HalfLineTruncExp
public import Papers.arxiv_2309_08306.HalfPlaneMinKernels

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Cyclic Nearly Invariant Subspaces for Rational Power Generators on $H^2(\mathbb{C}_+)$

Formalization of Corollary 3.2 (`\label{cor half}`), Corollary 3.3 (`\label{cor phidelta}`),
Theorem 3.4 (`\label{thm n}`), Proposition 3.7 (`\label{model1}`), and Theorem 3.8
(`\label{thm modelway}`) from Section 3 of Y. Liang and J. R. Partington, *Cyclic nearly invariant
subspaces for semigroups of isometries* (`main.tex`,
lines 303–372, arXiv:2309.08306v1), characterizing $[f_{\delta, n}]_s$, $N(1 / (1 + s)^{n+1})$,
and $A((1 + z)^n)$ as model spaces under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2309_08306.halfPlaneModelInner`, `Papers.arxiv_2309_08306.diskOneAddPow`,
  `Papers.arxiv_2309_08306.isOuterHardy_diskOneAddPow`,
  `Papers.arxiv_2309_08306.minToeplitzKernel_diskExpMul_diskOneAddPow`,
  `Papers.arxiv_2309_08306.halfPlaneMinToeplitzKernel_halfPlaneMul_rationalPower`.
- `Papers.arxiv_2309_08306.halfPlaneSpanN_rationalPower_mono`,
  `Papers.arxiv_2309_08306.halfPlaneRationalPower_mem_halfPlaneSpanN`,
  `Papers.arxiv_2309_08306.adjoint_halfPlaneMul_generator_mem_halfPlaneSpanN`,
  `Papers.arxiv_2309_08306.adjoint_halfPlaneMul_mem_halfPlaneSpanN`.
- `Papers.arxiv_2309_08306.halfPlaneSpanN_rationalPower_eq_halfPlaneModelSpace`,
  `Papers.arxiv_2309_08306.cyclicNearlySemigroupInvariant_halfPlaneMul_rationalPower`,
  `Papers.arxiv_2309_08306.map_halfLineLaplace_cyclicShiftSubspace_halfLineShiftedLaguerre`,
  `Papers.arxiv_2309_08306.map_halfLineLaplace_cyclicShiftSubspace_eq_halfPlaneModelSpace`,
  `Papers.arxiv_2309_08306.diskSpanA_diskOneAddPow_eq_modelSpace`,
  `Papers.arxiv_2309_08306.cyclicNearlySemigroupInvariant_diskExpMul_diskOneAddPow_eq_modelSpace`.

## Source correspondence
`main.tex` (arXiv:2309.08306v1), Section 3 (lines 303–372):
Corollary 3.2 (`\label{cor half}`, line 303), Corollary 3.3 (`\label{cor phidelta}`, line 305),
Theorem 3.4 (`\label{thm n}`, lines 313–318), Proposition 3.7 (`\label{model1}`, lines 335–348),
and Theorem 3.8 (`\label{thm modelway}`, lines 350–371).
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set Submodule Topology Hardy OperatorTheory TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real
namespace Papers.arxiv_2309_08306
private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)
private abbrev LinfR := Lp ℂ ∞ (volume : Measure ℝ)
private lemma adjoint_apply_self_of_isometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : Isometry T) (x : H) :
    T.adjoint (T x) = x := by
  simpa [ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun ((ContinuousLinearMap.isometry_iff_adjoint_comp_self T).mp hT) x
/-! ### Model-Space Identification of $N(1 / (1 + s)^{n+1})$ and $A((1 + z)^n)$ -/
section RationalPowerModelSpaces
/-- Half-plane inner multiplier $\theta_{n, \delta}(s) = \left(\frac{1 - s}{1 + s}\right)^{n+1}
e^{-\delta s}$ on $L^\infty(\mathbb{R})$. -/
def halfPlaneModelInner (n : ℕ) (δ : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  halfPlaneCayleyInner ^ (n + 1) * halfPlaneExpInner δ
/-- Definitional formula for `halfPlaneModelInner`. -/
theorem halfPlaneModelInner_def (n : ℕ) (δ : ℝ) :
    halfPlaneModelInner n δ = halfPlaneCayleyInner ^ (n + 1) * halfPlaneExpInner δ := by rfl
/-- At $n = 0$, `halfPlaneModelInner 0 δ` equals `halfPlaneCayleyInner * halfPlaneExpInner δ`. -/
@[simp, grind =] theorem halfPlaneModelInner_zero (δ : ℝ) :
    halfPlaneModelInner 0 δ = halfPlaneCayleyInner * halfPlaneExpInner δ := by
  simp [halfPlaneModelInner_def]
private lemma cayleyLinfEquiv_symm_pow (b : LinfR) (m : ℕ) :
    cayleyLinfEquiv.symm (b ^ m) = cayleyLinfEquiv.symm b ^ m := by
  induction m with
  | zero => simp [cayleyLinfEquiv_symm_one]
  | succ m ih => rw [pow_succ, cayleyLinfEquiv_symm_mul, ih, pow_succ]
private lemma cayleyLinfEquiv_symm_halfPlaneModelInner (n : ℕ) (δ : ℝ) :
    cayleyLinfEquiv.symm (halfPlaneModelInner n δ) =
      fourierLp (T := 1) ∞ 1 ^ (n + 1) * diskExpInner δ := by
  rw [halfPlaneModelInner_def, cayleyLinfEquiv_symm_mul, cayleyLinfEquiv_symm_pow,
    cayleyLinfEquiv_symm_halfPlaneCayleyInner, cayleyLinfEquiv_symm_halfPlaneExpInner]
private lemma isInnerMultiplier_fourierLp_one_pow (m : ℕ) :
    IsInnerMultiplier (fourierLp (T := 1) ∞ 1 ^ m) := by
  induction m with
  | zero => simpa using isInnerMultiplier_one
  | succ m ih => rw [pow_succ]; exact ih.mul (isInnerMultiplier_fourierLp_natCast 1)
/-- For $\delta \ge 0$, `halfPlaneModelInner n δ` is a half-plane inner multiplier. -/
theorem isHalfPlaneInnerMultiplier_halfPlaneModelInner (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsHalfPlaneInnerMultiplier (halfPlaneModelInner n δ) := by
  rw [isHalfPlaneInnerMultiplier_iff, cayleyLinfEquiv_symm_halfPlaneModelInner]
  exact (isInnerMultiplier_fourierLp_one_pow (n + 1)).mul (diskExpInner_spec hδ).1
/-- Polynomial generator $(1 + z)^n \in H^2(\mathbb{D})$, defined via powers of `hardyShift + id`
applied to `hardyBasis 0`. -/
def diskOneAddPow (n : ℕ) : HardySpace :=
  ((hardyShift + ContinuousLinearMap.id ℂ HardySpace) ^ n) (hardyBasis 0)
/-- Definitional formula for `diskOneAddPow`. -/
theorem diskOneAddPow_def (n : ℕ) : diskOneAddPow n =
    ((hardyShift + ContinuousLinearMap.id ℂ HardySpace) ^ n) (hardyBasis 0) := by rfl
/-- At $n = 0$, `diskOneAddPow 0` is `hardyBasis 0`. -/
@[simp, grind =] theorem diskOneAddPow_zero : diskOneAddPow 0 = hardyBasis 0 := by
  simp [diskOneAddPow_def]
/-- Recurrence `diskOneAddPow (n + 1) = hardyShift (diskOneAddPow n) + diskOneAddPow n`. -/
theorem diskOneAddPow_succ (n : ℕ) :
    diskOneAddPow (n + 1) = hardyShift (diskOneAddPow n) + diskOneAddPow n := by
  rw [diskOneAddPow_def, diskOneAddPow_def, pow_succ', ContinuousLinearMap.mul_def]; rfl
/-- Disk-function evaluation `(diskOneAddPow n).diskFunction z = (1 + z) ^ n` on $B(0, 1)$. -/
@[simp, grind =] theorem diskFunction_diskOneAddPow (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (diskOneAddPow n).diskFunction z = (1 + z) ^ n := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  induction n with
  | zero => simp [HardySpace.diskFunction_hardyBasis]
  | succ n ih =>
      rw [diskOneAddPow_succ, HardySpace.diskFunction_add _ _ hz_lt,
        diskFunction_hardyShift _ hz_lt, ih, pow_succ]; ring
/-- Under `Hardy.cayleyHardyEquiv.symm`, `halfPlaneRationalPower n` is a nonzero scalar multiple
of `diskOneAddPow n`. -/
theorem cayleyHardyEquiv_symm_halfPlaneRationalPower (n : ℕ) :
    cayleyHardyEquiv.symm (halfPlaneRationalPower n) =
      ((Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ n) • diskOneAddPow n := by
  rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [HardySpace.diskFunction_sub _ _ hz_lt,
    diskFunction_cayleyHardyEquiv_symm_rationalPower n hz_lt,
    HardySpace.diskFunction_smul, diskFunction_diskOneAddPow n hz, sub_self, Pi.zero_apply]
private lemma ae_diskOneAddPow (n : ℕ) :
    ((diskOneAddPow n : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t : UnitAddCircle ↦ (1 + (fourier (T := 1) 1 t : ℂ)) ^ n := by
  induction n with
  | zero =>
      filter_upwards [coeFn_fourierLp (T := 1) 2 0] with t ht
      rw [diskOneAddPow_zero, coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, ht, fourier_zero,
        pow_zero]
  | succ n ih =>
      have hco : (diskOneAddPow (n + 1) : L2T) =
          (hardyShift (diskOneAddPow n) : L2T) + (diskOneAddPow n : L2T) := by
        rw [diskOneAddPow_succ]; rfl
      rw [hco, hardyShift_def, coe_toeplitz_fourierLp_one_apply]
      filter_upwards [Lp.coeFn_add (fourierLp (T := 1) ∞ 1 • (diskOneAddPow n : L2T))
          (diskOneAddPow n : L2T),
        Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ 1) (diskOneAddPow n : L2T),
        coeFn_fourierLp (T := 1) ∞ 1, ih] with t hadd hsm hf1 hn
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply', hf1, hn, smul_eq_mul, pow_succ]; ring
private lemma isOuterHardy_diskOneAddPow_one : IsOuterHardy (diskOneAddPow 1) := by
  have h1 : diskOneAddPow 1 = hardyBasis 1 + hardyBasis 0 := by
    rw [diskOneAddPow_succ, diskOneAddPow_zero, hardyShift_hardyBasis]
  have hne : diskOneAddPow 1 ≠ 0 := fun h0 ↦ by
    have hz := congrArg (fun f : HardySpace ↦ f.diskFunction 0) h0
    rw [diskFunction_diskOneAddPow 1 (mem_ball_self zero_lt_one),
      show (0 : HardySpace) = (0 : ℂ) • hardyBasis 0 from (zero_smul _ _).symm,
      HardySpace.diskFunction_smul] at hz
    norm_num at hz
  rw [isOuterHardy_iff]; refine ⟨hne, ?_⟩
  let W : Submodule ℂ HardySpace :=
    (Submodule.span ℂ
      (Set.range fun k : ℕ ↦ (hardyShift ^ k) (diskOneAddPow 1))).topologicalClosure
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hW_orth : Wᗮ = ⊥ := by
    ext h; rw [Submodule.mem_bot]; refine ⟨fun hh ↦ ?_, fun h0 ↦ h0 ▸ zero_mem _⟩
    have hstep (k : ℕ) : hardyBasis.repr h (k + 1) = -hardyBasis.repr h k := by
      have hk_mem : (hardyShift ^ k) (diskOneAddPow 1) ∈ W :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
      have horth : ⟪(hardyShift ^ k) (diskOneAddPow 1), h⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal W h).mp hh _ hk_mem
      rw [h1, map_add, hardyShift_pow_hardyBasis, hardyShift_pow_hardyBasis, add_zero,
        inner_add_left, ← hardyBasis.repr_apply_apply h (k + 1),
        ← hardyBasis.repr_apply_apply h k, add_eq_zero_iff_eq_neg] at horth
      exact horth
    have hnorm_const (k : ℕ) : ‖hardyBasis.repr h k‖ = ‖hardyBasis.repr h 0‖ := by
      induction k with
      | zero => rfl
      | succ k ih => rw [hstep k, norm_neg, ih]
    have hsum : Summable fun k : ℕ ↦ ‖hardyBasis.repr h k‖ ^ 2 := by
      simpa using (hardyBasis.repr h).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hlim := hsum.tendsto_atTop_zero
    simp_rw [hnorm_const] at hlim
    have hr0 : hardyBasis.repr h 0 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hlim))
    apply hardyBasis.repr.injective; ext k
    simp only [map_zero, lp.coeFn_zero, Pi.zero_apply]
    exact norm_eq_zero.mp ((hnorm_const k).trans (by simp [hr0]))
  change W = ⊤
  rw [← Submodule.orthogonal_orthogonal W, hW_orth, Submodule.bot_orthogonal_eq_top]
/-- Every polynomial `(1 + z)^n` (`diskOneAddPow n`) is outer in `TauCeti.HardySpace`. -/
theorem isOuterHardy_diskOneAddPow (n : ℕ) : IsOuterHardy (diskOneAddPow n) := by
  let a : LinfT := fourierLp (T := 1) ∞ 1 + 1
  have ha : a ∈ hardyMultiplierAlgebra :=
    add_mem (isInnerMultiplier_fourierLp_natCast 1).mem_hardyMultiplierAlgebra
      (Subalgebra.one_mem _)
  have hta (x : HardySpace) : toeplitz a x = hardyShift x + x := by
    have heq : toeplitz a = hardyShift + ContinuousLinearMap.id ℂ HardySpace := by
      rw [show a = fourierLp (T := 1) ∞ 1 + algebraMap ℂ LinfT 1 from by simp [a],
        map_add, ← hardyShift_def, toeplitz_algebraMap, one_smul]
    exact DFunLike.congr_fun heq x
  have ha_outer : IsOuterHardy (toeplitz a (hardyBasis 0)) := by
    rw [hta, ← diskOneAddPow_zero, ← diskOneAddPow_succ]; exact isOuterHardy_diskOneAddPow_one
  induction n with
  | zero => simp
  | succ n ih => rw [diskOneAddPow_succ, ← hta]; exact IsOuterHardy.toeplitz ha ha_outer ih
/-- Minimal Toeplitz kernel of `diskExpMul ⟨δ, hδ⟩ (diskOneAddPow n)` on $H^2(\mathbb{D})$. -/
theorem minToeplitzKernel_diskExpMul_diskOneAddPow (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    minToeplitzKernel (diskExpMul ⟨δ, hδ⟩ (diskOneAddPow n)) =
      modelSpace (fourierLp (T := 1) ∞ 1 ^ (n + 1) * diskExpInner δ) := by
  let d : ℝ≥0 := ⟨δ, hδ⟩
  change minToeplitzKernel (diskExpMul d (diskOneAddPow n)) = _
  have hfac : diskExpMul d (diskOneAddPow n) =
      toeplitz (diskExpInner δ) (diskOneAddPow n) := by rw [diskExpMul_def]; rfl
  rw [minToeplitzKernel_eq_ker_toeplitz_minToeplitzSymbol (diskExpInner_spec hδ).1
    (isOuterHardy_diskOneAddPow n) hfac]
  have hpow_ae : ∀ (m : ℕ), ((fourierLp (T := 1) ∞ 1 ^ m : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t : UnitAddCircle ↦ (fourier (T := 1) 1 t : ℂ) ^ m := fun m ↦ by
    induction m with
    | zero => filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht using by simp [ht]
    | succ m ih =>
        filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ 1 ^ m) (fourierLp (T := 1) ∞ 1),
          ih, coeFn_fourierLp (T := 1) ∞ 1] with t hmul hm hf1
        rw [pow_succ, hmul, Pi.mul_apply, hm, hf1, pow_succ]
  have hsym : minToeplitzSymbol (diskExpInner δ) (diskOneAddPow n) =
      star (fourierLp (T := 1) ∞ 1 ^ (n + 1) * diskExpInner δ) := by
    apply Lp.ext
    filter_upwards [coeFn_minToeplitzSymbol_ae (diskExpInner δ) (diskOneAddPow n),
      ae_diskOneAddPow n, ae_ne_half_haarAddCircle,
      Lp.coeFn_star (fourierLp (T := 1) ∞ 1 ^ (n + 1) * diskExpInner δ),
      Lp.coeFn_mul (fourierLp (T := 1) ∞ 1 ^ (n + 1)) (diskExpInner δ),
      hpow_ae (n + 1)] with t hmin hpow hneh hst hmul hp1
    rw [hmin, hpow, hst, Pi.star_apply, hmul, Pi.mul_apply, hp1]
    have hpnz : ((1 : ℂ) + (fourier (T := 1) 1 t : ℂ)) ^ n ≠ 0 :=
      pow_ne_zero n (fourier_one (x := t) ▸ one_add_toCircle_ne_zero hneh)
    have hunit : (fourier (T := 1) (-1) t : ℂ) * (fourier (T := 1) 1 t : ℂ) = 1 := by
      rw [← fourier_add, neg_add_cancel, fourier_zero]
    have hst_f1 : star (fourier (T := 1) 1 t : ℂ) = (fourier (T := 1) (-1) t : ℂ) := by
      let w : ℂ := fourier (T := 1) 1 t
      have hw1 : ‖w‖ = 1 := by simp [w]
      have hsw : star w * w = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hw1]; norm_num
      exact mul_right_cancel₀ (norm_ne_zero_iff.mp (hw1.symm ▸ one_ne_zero))
        (hsw.trans hunit.symm)
    have hratio : star (((1 : ℂ) + (fourier (T := 1) 1 t : ℂ)) ^ n) /
        ((1 : ℂ) + (fourier (T := 1) 1 t : ℂ)) ^ n = (fourier (T := 1) (-1) t : ℂ) ^ n := by
      rw [div_eq_iff hpnz, star_pow, star_add, star_one, hst_f1, ← mul_pow]; congr 1
      calc (1 : ℂ) + (fourier (T := 1) (-1) t : ℂ)
          = (fourier (T := 1) (-1) t : ℂ) * (fourier (T := 1) 1 t : ℂ) +
              (fourier (T := 1) (-1) t : ℂ) := by rw [hunit]
        _ = (fourier (T := 1) (-1) t : ℂ) * ((1 : ℂ) + (fourier (T := 1) 1 t : ℂ)) := by ring
    rw [hratio, star_mul, star_pow, hst_f1, pow_succ]; ring
  rw [hsym]; ext f; exact (mem_modelSpace_iff_toeplitz_star_eq_zero _ f).symm
/-- Minimal Toeplitz kernel of `halfPlaneMul ⟨δ, hδ⟩ (halfPlaneRationalPower n)` on
$H^2(\mathbb{C}_+)$. -/
theorem halfPlaneMinToeplitzKernel_halfPlaneMul_rationalPower (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    halfPlaneMinToeplitzKernel (halfPlaneMul ⟨δ, hδ⟩ (halfPlaneRationalPower n)) =
      halfPlaneModelSpace (halfPlaneCayleyInner ^ (n + 1) * halfPlaneExpInner δ) := by
  let d : ℝ≥0 := ⟨δ, hδ⟩
  change halfPlaneMinToeplitzKernel (halfPlaneMul d (halfPlaneRationalPower n)) = _
  let c : ℂ := (Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ n
  have hc : c ≠ 0 := div_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') (pow_ne_zero n two_ne_zero)
  have hsmul_min {x : HardySpace} : minToeplitzKernel (c • x) = minToeplitzKernel x := by
    refine le_antisymm ?_ ?_
    · rw [minToeplitzKernel_def x]
      exact le_iInf₂ fun h hx ↦ minToeplitzKernel_le_ker_toeplitz (Submodule.smul_mem _ c hx)
    · rw [minToeplitzKernel_def (c • x)]
      refine le_iInf₂ fun h hcx ↦ minToeplitzKernel_le_ker_toeplitz ?_
      simpa [inv_smul_smul₀ hc] using Submodule.smul_mem _ c⁻¹ hcx
  rw [halfPlaneMinToeplitzKernel_eq_map, cayleyHardyEquiv_symm_halfPlaneMul,
    cayleyHardyEquiv_symm_halfPlaneRationalPower, map_smul, hsmul_min,
    minToeplitzKernel_diskExpMul_diskOneAddPow n hδ, halfPlaneModelSpace_eq_map,
    ← halfPlaneModelInner_def, cayleyLinfEquiv_symm_halfPlaneModelInner]
private lemma halfPlaneSpanN_le_halfPlaneMinToeplitzKernel {δ : ℝ} (hδ : 0 ≤ δ)
    (g : HalfPlaneHardy) :
    halfPlaneSpanN δ g ≤ halfPlaneMinToeplitzKernel (halfPlaneMul ⟨δ, hδ⟩ g) := by
  let d : ℝ≥0 := ⟨δ, hδ⟩
  change halfPlaneSpanN δ g ≤ halfPlaneMinToeplitzKernel (halfPlaneMul d g)
  rw [halfPlaneSpanN_le_iff (isClosed_halfPlaneMinToeplitzKernel _)]
  intro l hl
  rw [halfPlaneMinToeplitzKernel_def, Submodule.mem_iInf]; intro b; rw [Submodule.mem_iInf]
  intro hgb
  let s : ℝ≥0 := ⟨δ - (l : ℝ), sub_nonneg.mpr hl⟩
  have hsl : s + l = d := by ext; change (δ - (l : ℝ)) + (l : ℝ) = δ; ring
  have hmul : halfPlaneMul s (halfPlaneMul l g) = halfPlaneMul d g := by
    rw [← ContinuousLinearMap.comp_apply, ← halfPlaneMul_add, hsl]
  rw [mem_ker_halfPlaneToeplitz_iff] at hgb ⊢
  rw [← hmul, cayleyHardyEquiv_symm_halfPlaneMul, diskExpMul_def] at hgb
  exact mem_ker_toeplitz_of_toeplitz_inner_mem (diskExpInner_spec s.coe_nonneg).1 hgb
private lemma halfPlaneSpanN_rationalPower_le_succ (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    halfPlaneSpanN δ (halfPlaneRationalPower p) ≤
      halfPlaneSpanN δ (halfPlaneRationalPower (p + 1)) := by
  let h : HalfPlaneHardy := halfPlaneRationalPower p - halfPlaneRationalPower (p + 1)
  have hgh : ∀ s : ℂ, 0 < s.re →
      h.halfPlaneFunction s = s * (halfPlaneRationalPower (p + 1)).halfPlaneFunction s := by
    intro s hs; have h1s := one_add_ne_zero_of_re_pos hs
    rw [HalfPlaneHardy.halfPlaneFunction_sub _ _ hs,
      halfPlaneFunction_halfPlaneRationalPower p hs,
      halfPlaneFunction_halfPlaneRationalPower (p + 1) hs]
    field_simp [h1s]; ring
  have hlt_mem {t : ℝ≥0} (htd : (t : ℝ) < δ) :
      halfPlaneMul t (halfPlaneRationalPower p) ∈
        halfPlaneSpanN δ (halfPlaneRationalPower (p + 1)) := by
    have hth : halfPlaneMul t h ∈ halfPlaneSpanN δ (halfPlaneRationalPower (p + 1)) := by
      rw [halfPlaneSpanN_def]
      refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
        (halfPlaneMul_mem_topologicalClosure_span_of_halfPlaneFunction_eq_mul
          hgh t (sub_pos.mpr htd))
      rintro _ ⟨l, hl, rfl⟩; exact ⟨l, by have := (abs_lt.mp hl).2; linarith, rfl⟩
    have hsum : halfPlaneMul t (halfPlaneRationalPower p) =
        halfPlaneMul t h + halfPlaneMul t (halfPlaneRationalPower (p + 1)) := by
      rw [← map_add, show h + halfPlaneRationalPower (p + 1) = halfPlaneRationalPower p from
        sub_add_cancel _ _]
    exact hsum ▸ add_mem hth (halfPlaneMul_mem_halfPlaneSpanN htd.le)
  rw [halfPlaneSpanN_le_iff (isClosed_halfPlaneSpanN δ _)]
  intro t ht
  rcases lt_or_eq_of_le ht with htd | hteq
  · exact hlt_mem htd
  · let d : ℝ≥0 := ⟨δ, hδ.le⟩
    have htd_nn : t = d := by ext; exact hteq
    rw [htd_nn]
    let η : ℕ → ℝ≥0 := fun j ↦
      ⟨min (δ / 2) (1 / ((j : ℝ) + 1)), le_min (half_pos hδ).le (by positivity)⟩
    have hη_pos (j : ℕ) : 0 < (η j : ℝ) := lt_min (half_pos hδ) (by positivity)
    have hη_le (j : ℕ) : (η j : ℝ) ≤ δ := (min_le_left _ _).trans (by linarith)
    let u : ℕ → ℝ≥0 := fun j ↦ ⟨δ - (η j : ℝ), sub_nonneg.mpr (hη_le j)⟩
    have hu_lt (j : ℕ) : (u j : ℝ) < δ := sub_lt_self δ (hη_pos j)
    have hu_add (j : ℕ) : u j + η j = d := by
      ext; change (δ - (η j : ℝ)) + (η j : ℝ) = δ; ring
    have hη_lim : Tendsto η atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      exact squeeze_zero (fun j ↦ (hη_pos j).le) (fun _ ↦ min_le_right _ _)
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hcont0 : Tendsto (fun s : ℝ≥0 ↦ halfPlaneMul s (halfPlaneRationalPower p))
        (𝓝 0) (𝓝 (halfPlaneRationalPower p)) :=
      (halfPlaneMulSemigroup.toStronglyContinuousSemigroup.continuousAt_zero_tendsto
        (halfPlaneRationalPower p)).congr fun s ↦ by
        rw [← complexLinearOperator_halfPlaneMulSemigroup,
          Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply]
    have hlim0 : Tendsto (fun j ↦
        ‖halfPlaneMul (u j) (halfPlaneRationalPower p) -
          halfPlaneMul d (halfPlaneRationalPower p)‖) atTop (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp (hcont0.comp hη_lim)).congr fun j ↦ by
        dsimp only [Function.comp_apply]
        rw [← hu_add j, halfPlaneMul_add, ContinuousLinearMap.comp_apply, norm_sub_rev,
          ← map_sub, norm_halfPlaneMul_apply]
    exact (isClosed_halfPlaneSpanN δ _).mem_of_tendsto
      (tendsto_iff_norm_sub_tendsto_zero.mpr hlim0)
      (Filter.Eventually.of_forall fun j ↦ hlt_mem (hu_lt j))
/-- Monotonicity of `halfPlaneSpanN δ (halfPlaneRationalPower ·)` in the degree parameter for
$\delta > 0$. -/
theorem halfPlaneSpanN_rationalPower_mono {k n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hkn : k ≤ n) :
    halfPlaneSpanN δ (halfPlaneRationalPower k) ≤
      halfPlaneSpanN δ (halfPlaneRationalPower n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn; clear hkn
  induction m with
  | zero => simp
  | succ m ih => exact ih.trans (halfPlaneSpanN_rationalPower_le_succ (k + m) hδ)
/-- Downward induction on rational power generators: for $\delta > 0$ and $k \le n$,
`halfPlaneRationalPower k` belongs to `halfPlaneSpanN δ (halfPlaneRationalPower n)`. -/
theorem halfPlaneRationalPower_mem_halfPlaneSpanN {k n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hkn : k ≤ n) :
    halfPlaneRationalPower k ∈ halfPlaneSpanN δ (halfPlaneRationalPower n) :=
  halfPlaneSpanN_rationalPower_mono hδ hkn (self_mem_halfPlaneSpanN hδ.le _)
private def derivPolyCoeff (a : ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => a * derivPolyCoeff a n 0
  | n + 1, k + 1 => a * derivPolyCoeff a n (k + 1) - ((k + 1 : ℕ) : ℂ) * derivPolyCoeff a n k
private lemma derivPolyCoeff_eq_zero_of_lt (a : ℂ) :
    ∀ (n k : ℕ), n < k → derivPolyCoeff a n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, hlt => by
      simp [derivPolyCoeff, derivPolyCoeff_eq_zero_of_lt a n (k + 1) (by omega),
        derivPolyCoeff_eq_zero_of_lt a n k (Nat.lt_of_succ_lt_succ hlt)]
private def expInvSeries (a c : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (a * z) *
    ∑ k ∈ Finset.range (n + 1), derivPolyCoeff a n k * (z + c)⁻¹ ^ (k + 1)
private lemma hasDerivAt_expInvSeries (a c : ℂ) (n : ℕ) {z : ℂ} (hzc : z + c ≠ 0) :
    HasDerivAt (expInvSeries a c n) (expInvSeries a c (n + 1) z) z := by
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (a * w)) (Complex.exp (a * z) * a) z := by
    simpa [mul_comm] using (((hasDerivAt_id z).const_mul a).cexp)
  have hterm (k : ℕ) : HasDerivAt (fun w : ℂ ↦ derivPolyCoeff a n k * (w + c)⁻¹ ^ (k + 1))
      (derivPolyCoeff a n k * (-(((k + 1 : ℕ) : ℂ) * (z + c)⁻¹ ^ (k + 2)))) z := by
    have hinv : HasDerivAt (fun w : ℂ ↦ (w + c)⁻¹) (-1 / (z + c) ^ 2) z :=
      ((hasDerivAt_id z).add_const c).inv hzc
    have hp : HasDerivAt (fun w : ℂ ↦ derivPolyCoeff a n k * (w + c)⁻¹ ^ (k + 1))
        (derivPolyCoeff a n k * (((k + 1 : ℕ) : ℂ) * (z + c)⁻¹ ^ (k + 1 - 1) *
          (-1 / (z + c) ^ 2))) z := (hinv.pow (k + 1)).const_mul (derivPolyCoeff a n k)
    refine hp.congr_deriv ?_
    rw [Nat.add_sub_cancel]; simp only [inv_eq_one_div, one_div_pow]; field_simp [hzc]; ring
  have hsum : HasDerivAt
      (fun w : ℂ ↦ ∑ k ∈ Finset.range (n + 1), derivPolyCoeff a n k * (w + c)⁻¹ ^ (k + 1))
      (∑ k ∈ Finset.range (n + 1),
        derivPolyCoeff a n k * (-(((k + 1 : ℕ) : ℂ) * (z + c)⁻¹ ^ (k + 2)))) z :=
    (HasDerivAt.sum fun k _ ↦ hterm k).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  refine (hexp.mul hsum).congr_deriv ?_
  dsimp only [expInvSeries]
  rw [show Complex.exp (a * z) * a *
      (∑ k ∈ Finset.range (n + 1), derivPolyCoeff a n k * (z + c)⁻¹ ^ (k + 1)) +
      Complex.exp (a * z) * ∑ k ∈ Finset.range (n + 1),
        derivPolyCoeff a n k * (-(((k + 1 : ℕ) : ℂ) * (z + c)⁻¹ ^ (k + 2))) =
      Complex.exp (a * z) * (a * (∑ k ∈ Finset.range (n + 1),
        derivPolyCoeff a n k * (z + c)⁻¹ ^ (k + 1)) + ∑ k ∈ Finset.range (n + 1),
          derivPolyCoeff a n k * (-(((k + 1 : ℕ) : ℂ) * (z + c)⁻¹ ^ (k + 2)))) by ring]
  congr 1
  rw [Finset.sum_range_succ' (fun k ↦ derivPolyCoeff a (n + 1) k * (z + c)⁻¹ ^ (k + 1)) (n + 1)]
  simp only [derivPolyCoeff, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.mul_sum,
    Finset.sum_range_succ' (fun k ↦ a * (derivPolyCoeff a n k * (z + c)⁻¹ ^ (k + 1))) n,
    Finset.sum_range_succ (fun k ↦ a * derivPolyCoeff a n (k + 1) * (z + c)⁻¹ ^ (k + 2)) n,
    derivPolyCoeff_eq_zero_of_lt a n (n + 1) (Nat.lt_succ_self n)]
  have hs1 : ∑ k ∈ Finset.range n, a * (derivPolyCoeff a n (k + 1) * (z + c)⁻¹ ^ (k + 1 + 1)) =
      ∑ k ∈ Finset.range n, a * derivPolyCoeff a n (k + 1) * (z + c)⁻¹ ^ (k + 2) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  have hs2 : ∑ k ∈ Finset.range (n + 1),
      derivPolyCoeff a n k * (-(((k + 1 : ℕ) : ℂ) * (z + c)⁻¹ ^ (k + 2))) =
      -∑ k ∈ Finset.range (n + 1),
        ((k + 1 : ℕ) : ℂ) * derivPolyCoeff a n k * (z + c)⁻¹ ^ (k + 2) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs1, hs2]; ring
private lemma iteratedDeriv_expInvSeries_zero (a c : ℂ) (hc : 0 < c.re) :
    ∀ (n : ℕ) {z : ℂ}, z ∈ Complex.openRightHalfPlane →
      iteratedDeriv n (expInvSeries a c 0) z = expInvSeries a c n z
  | 0, _, _ => by simp
  | n + 1, z, hz => by
      have hopen : IsOpen Complex.openRightHalfPlane :=
        Complex.openRightHalfPlane_def ▸ isOpen_lt continuous_const Complex.continuous_re
      have hev : iteratedDeriv n (expInvSeries a c 0) =ᶠ[𝓝 z] expInvSeries a c n :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun _ hw ↦
          iteratedDeriv_expInvSeries_zero a c hc n hw
      have hz_re := Complex.mem_openRightHalfPlane_iff.mp hz
      have hzc : z + c ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0; simp only [Complex.add_re, Complex.zero_re] at hre
        linarith
      rw [iteratedDeriv_succ, hev.deriv_eq, (hasDerivAt_expInvSeries a c n hzc).deriv]
private lemma iteratedDeriv_const_mul_field (n : ℕ) (c₀ : ℂ) (g : ℂ → ℂ) (x : ℂ) :
    iteratedDeriv n (fun z ↦ c₀ * g z) x = c₀ * iteratedDeriv n g x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      have hfn : iteratedDeriv n (fun z ↦ c₀ * g z) = fun y ↦ c₀ * iteratedDeriv n g y :=
        funext ih
      rw [iteratedDeriv_succ, iteratedDeriv_succ, hfn, deriv_const_mul_field]
private lemma adjoint_halfPlaneMul_rationalPower_eq_sum (b : ℝ≥0) (n : ℕ) :
    (halfPlaneMul b).adjoint (halfPlaneRationalPower n) =
      ∑ k ∈ Finset.range (n + 1),
        starRingEnd ℂ (((-1 : ℂ) ^ n / (Nat.factorial n : ℂ)) *
          Complex.exp (-(b : ℂ)) * derivPolyCoeff (-(b : ℂ)) n k) •
          halfPlaneRationalPower k := by
  refine HalfPlaneHardy.eq_of_eqOn_halfPlaneFunction fun w hw ↦ ?_
  have hw_re := Complex.mem_openRightHalfPlane_iff.mp hw
  let F : HalfPlaneHardy := halfPlaneMul b (halfPlaneReproducingKernel w hw_re)
  have hcw : 0 < (starRingEnd ℂ w).re := by simpa using hw_re
  have hopen : IsOpen Complex.openRightHalfPlane :=
    Complex.openRightHalfPlane_def ▸ isOpen_lt continuous_const Complex.continuous_re
  have h1_mem : (1 : ℂ) ∈ Complex.openRightHalfPlane :=
    Complex.mem_openRightHalfPlane_iff.mpr zero_lt_one
  have hF_ev : F.halfPlaneFunction =ᶠ[𝓝 (1 : ℂ)]
      fun z : ℂ ↦ (2 * (Real.pi : ℂ))⁻¹ * expInvSeries (-(b : ℂ)) (starRingEnd ℂ w) 0 z := by
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds h1_mem) fun z hz ↦ ?_
    have hz_re := Complex.mem_openRightHalfPlane_iff.mp hz
    rw [show F = halfPlaneMul b (halfPlaneReproducingKernel w hw_re) from rfl,
      halfPlaneFunction_halfPlaneMul b _ hz_re,
      halfPlaneFunction_halfPlaneReproducingKernel w hw_re hz_re]
    simp [expInvSeries, derivPolyCoeff]; ring
  have hit : iteratedDeriv n F.halfPlaneFunction 1 =
      (2 * (Real.pi : ℂ))⁻¹ * expInvSeries (-(b : ℂ)) (starRingEnd ℂ w) n 1 := by
    rw [hF_ev.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
      iteratedDeriv_expInvSeries_zero (-(b : ℂ)) (starRingEnd ℂ w) hcw n h1_mem]
  have hpi0 : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hlhs : ((halfPlaneMul b).adjoint (halfPlaneRationalPower n)).halfPlaneFunction w =
      starRingEnd ℂ (((-1 : ℂ) ^ n / (Nat.factorial n : ℂ)) *
        expInvSeries (-(b : ℂ)) (starRingEnd ℂ w) n 1) := by
    rw [← inner_halfPlaneReproducingKernel w hw_re, ContinuousLinearMap.adjoint_inner_right,
      ← inner_conj_symm, halfPlaneRationalPower_def, inner_smul_left,
      inner_halfPlaneDerivKernel n 1 zero_lt_one F, hit]
    have hst_pi : starRingEnd ℂ ((2 : ℂ) * (Real.pi : ℂ)) = (2 : ℂ) * (Real.pi : ℂ) := by
      simp [map_ofNat]
    rw [hst_pi]; congr 1; field_simp [hpi0]
  have hsum_eval : ∀ (m : ℕ) (f : ℕ → HalfPlaneHardy),
      (∑ k ∈ Finset.range m, f k).halfPlaneFunction w =
        ∑ k ∈ Finset.range m, (f k).halfPlaneFunction w := fun m f ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          HalfPlaneHardy.halfPlaneFunction_add _ _ hw_re, ih]
  rw [hlhs, hsum_eval]; dsimp only [expInvSeries]
  rw [mul_one, ← mul_assoc, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [HalfPlaneHardy.halfPlaneFunction_smul, halfPlaneFunction_halfPlaneRationalPower k hw_re]
  simp only [map_mul, map_pow, map_inv₀, map_add, map_one, RingHomCompTriple.comp_apply,
    RingHom.id_apply, one_div, inv_pow]; ring
/-- Action of `(halfPlaneMul α).adjoint` on exponential multiples of `halfPlaneRationalPower n`:
for $\delta > 0$ and $(l : \mathbb{R}) \le \delta$,
`(halfPlaneMul α).adjoint (halfPlaneMul l (halfPlaneRationalPower n))`
belongs to `halfPlaneSpanN δ (halfPlaneRationalPower n)`. -/
theorem adjoint_halfPlaneMul_generator_mem_halfPlaneSpanN (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (α l : ℝ≥0) (hl : (l : ℝ) ≤ δ) :
    (halfPlaneMul α).adjoint (halfPlaneMul l (halfPlaneRationalPower n)) ∈
      halfPlaneSpanN δ (halfPlaneRationalPower n) := by
  by_cases hal : α ≤ l
  · let c : ℝ≥0 := ⟨(l : ℝ) - (α : ℝ), sub_nonneg.mpr (NNReal.coe_le_coe.mpr hal)⟩
    have hadd : α + c = l := by ext; change (α : ℝ) + ((l : ℝ) - (α : ℝ)) = (l : ℝ); ring
    have heq : (halfPlaneMul α).adjoint (halfPlaneMul l (halfPlaneRationalPower n)) =
        halfPlaneMul c (halfPlaneRationalPower n) := by
      rw [← hadd, halfPlaneMul_add, ContinuousLinearMap.comp_apply,
        adjoint_apply_self_of_isometry (isometry_halfPlaneMul α)]
    rw [heq]; refine halfPlaneMul_mem_halfPlaneSpanN ?_
    change (l : ℝ) - (α : ℝ) ≤ δ; linarith [α.coe_nonneg]
  · have hlt : l < α := lt_of_not_ge hal
    let b : ℝ≥0 := ⟨(α : ℝ) - (l : ℝ), sub_nonneg.mpr (NNReal.coe_le_coe.mpr hlt.le)⟩
    have hadd : l + b = α := by ext; change (l : ℝ) + ((α : ℝ) - (l : ℝ)) = (α : ℝ); ring
    have heq : (halfPlaneMul α).adjoint (halfPlaneMul l (halfPlaneRationalPower n)) =
        (halfPlaneMul b).adjoint (halfPlaneRationalPower n) := by
      rw [← hadd, halfPlaneMul_add, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.comp_apply,
        adjoint_apply_self_of_isometry (isometry_halfPlaneMul l)]
    rw [heq, adjoint_halfPlaneMul_rationalPower_eq_sum]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    exact halfPlaneRationalPower_mem_halfPlaneSpanN hδ
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
/-- Backward-shift semigroup invariance: for $\delta > 0$,
`halfPlaneSpanN δ (halfPlaneRationalPower n)` is invariant under `(halfPlaneMul α).adjoint` for
every $\alpha \ge 0$. -/
theorem adjoint_halfPlaneMul_mem_halfPlaneSpanN (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (α : ℝ≥0)
    {f : HalfPlaneHardy} (hf : f ∈ halfPlaneSpanN δ (halfPlaneRationalPower n)) :
    (halfPlaneMul α).adjoint f ∈ halfPlaneSpanN δ (halfPlaneRationalPower n) := by
  let M : Submodule ℂ HalfPlaneHardy := halfPlaneSpanN δ (halfPlaneRationalPower n)
  let N : Submodule ℂ HalfPlaneHardy := M.comap ((halfPlaneMul α).adjoint :
    HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)
  have hN_closed : IsClosed (N : Set HalfPlaneHardy) :=
    (isClosed_halfPlaneSpanN δ _).preimage (halfPlaneMul α).adjoint.continuous
  exact ((halfPlaneSpanN_le_iff hN_closed).mpr fun l hl ↦
    adjoint_halfPlaneMul_generator_mem_halfPlaneSpanN n hδ α l hl) hf
/-- Model-space identification of `halfPlaneSpanN δ (halfPlaneRationalPower n)` for $\delta > 0$:
$$N\left(\frac{1}{(1 + s)^{n+1}}\right) =
  K_{\left(\frac{1 - s}{1 + s}\right)^{n+1} e^{-\delta s}}.$$ -/
theorem halfPlaneSpanN_rationalPower_eq_halfPlaneModelSpace (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    halfPlaneSpanN δ (halfPlaneRationalPower n) =
      halfPlaneModelSpace (halfPlaneCayleyInner ^ (n + 1) * halfPlaneExpInner δ) := by
  let d : ℝ≥0 := ⟨δ, hδ.le⟩
  let M : Submodule ℂ HalfPlaneHardy := halfPlaneSpanN δ (halfPlaneRationalPower n)
  have hle_min : M ≤ halfPlaneModelSpace (halfPlaneCayleyInner ^ (n + 1) * halfPlaneExpInner δ) :=
    (halfPlaneSpanN_le_halfPlaneMinToeplitzKernel hδ.le (halfPlaneRationalPower n)).trans_eq
      (halfPlaneMinToeplitzKernel_halfPlaneMul_rationalPower n hδ.le)
  have hmod_ne_top :
      halfPlaneModelSpace (halfPlaneCayleyInner ^ (n + 1) * halfPlaneExpInner δ) ≠ ⊤ := by
    intro htop
    have hin : IsInnerMultiplier
        (cayleyLinfEquiv.symm (halfPlaneCayleyInner ^ (n + 1) * halfPlaneExpInner δ)) :=
      (isHalfPlaneInnerMultiplier_iff _).mp
        (isHalfPlaneInnerMultiplier_halfPlaneModelInner n hδ.le)
    apply modelSpace_ne_top hin; ext h; simp only [Submodule.mem_top, iff_true]
    have hmem : cayleyHardyEquiv h ∈
        halfPlaneModelSpace (halfPlaneCayleyInner ^ (n + 1) * halfPlaneExpInner δ) :=
      htop ▸ Submodule.mem_top
    simpa [mem_halfPlaneModelSpace_iff] using hmem
  have hM_ne_top : M ≠ ⊤ := fun htop ↦ hmod_ne_top (top_unique (htop ▸ hle_min))
  have hinv : ∀ t : ℝ≥0, ∀ f ∈ M, (halfPlaneMul t).adjoint f ∈ M :=
    fun t _ hf ↦ adjoint_halfPlaneMul_mem_halfPlaneSpanN n hδ t hf
  rcases (adjoint_halfPlaneMul_invariant_iff (isClosed_halfPlaneSpanN δ _)).mp hinv with
    htop | ⟨φ, _, hM_eq⟩
  · exact absurd htop hM_ne_top
  · have hker : halfPlaneModelSpace φ =
        LinearMap.ker (halfPlaneToeplitz (star φ) : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) := by
      ext g
      rw [mem_halfPlaneModelSpace_iff, mem_modelSpace_iff_toeplitz_star_eq_zero,
        ← cayleyLinfEquiv_symm_star]
      exact (mem_ker_halfPlaneToeplitz_iff (star φ) g).symm
    have hgen_mem : halfPlaneMul d (halfPlaneRationalPower n) ∈
        LinearMap.ker (halfPlaneToeplitz (star φ) : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) := by
      rw [← hker, ← hM_eq]; exact halfPlaneMul_mem_halfPlaneSpanN le_rfl
    have hmin_le :
        halfPlaneModelSpace (halfPlaneCayleyInner ^ (n + 1) * halfPlaneExpInner δ) ≤ M := by
      rw [← halfPlaneMinToeplitzKernel_halfPlaneMul_rationalPower n hδ.le]
      exact (halfPlaneMinToeplitzKernel_le_ker_halfPlaneToeplitz hgen_mem).trans_eq
        (hM_eq.trans hker).symm
    exact le_antisymm hle_min hmin_le
/-- Model-space identification written directly in terms of `halfPlaneModelInner n δ`. -/
theorem halfPlaneSpanN_rationalPower_eq_halfPlaneModelSpace_halfPlaneModelInner
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    halfPlaneSpanN δ (halfPlaneRationalPower n) =
      halfPlaneModelSpace (halfPlaneModelInner n δ) :=
  halfPlaneSpanN_rationalPower_eq_halfPlaneModelSpace n hδ
/-- Backward-shift semigroup invariance for $n = 0$ (`halfPlaneSpanN δ (1 / (1 + s))`). -/
theorem adjoint_halfPlaneMul_mem_halfPlaneSpanN_zero {δ : ℝ} (hδ : 0 < δ) (α : ℝ≥0)
    {f : HalfPlaneHardy} (hf : f ∈ halfPlaneSpanN δ (halfPlaneRationalPower 0)) :
    (halfPlaneMul α).adjoint f ∈ halfPlaneSpanN δ (halfPlaneRationalPower 0) :=
  adjoint_halfPlaneMul_mem_halfPlaneSpanN 0 hδ α hf
/-- Explicit $n = 0$ model-space identification:
$$N\left(\frac{1}{1 + s}\right) = K_{\frac{1 - s}{1 + s} e^{-\delta s}}.$$ -/
theorem halfPlaneSpanN_rationalPower_zero_eq_halfPlaneModelSpace {δ : ℝ} (hδ : 0 < δ) :
    halfPlaneSpanN δ (halfPlaneRationalPower 0) =
      halfPlaneModelSpace (halfPlaneCayleyInner * halfPlaneExpInner δ) := by
  simpa using halfPlaneSpanN_rationalPower_eq_halfPlaneModelSpace 0 hδ
/-! ### Laplace Cyclic Identity and Disc / Half-Plane Corollaries -/
private lemma cyclicNearlySemigroupInvariant_smul {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (T : ℝ≥0 → H →L[ℂ] H) {c : ℂ} (hc : c ≠ 0) (x : H) :
    cyclicNearlySemigroupInvariant T (c • x) = cyclicNearlySemigroupInvariant T x := by
  refine le_antisymm
    (cyclicNearlySemigroupInvariant_le (isClosed_cyclicNearlySemigroupInvariant T x)
      (isNearlySemigroupInvariant_cyclicNearlySemigroupInvariant T x)
      (Submodule.smul_mem _ c (mem_cyclicNearlySemigroupInvariant_self T x)))
    (cyclicNearlySemigroupInvariant_le (isClosed_cyclicNearlySemigroupInvariant T (c • x))
      (isNearlySemigroupInvariant_cyclicNearlySemigroupInvariant T (c • x)) ?_)
  simpa [inv_smul_smul₀ hc] using
    Submodule.smul_mem _ c⁻¹ (mem_cyclicNearlySemigroupInvariant_self T (c • x))
/-- For $\delta > 0$, the cyclic nearly $\{M(t)^*\}_{t \ge 0}$-invariant subspace generated by
`halfPlaneMul ⟨δ, hδ.le⟩ (halfPlaneRationalPower n)` equals
`halfPlaneSpanN δ (halfPlaneRationalPower n)`. -/
theorem cyclicNearlySemigroupInvariant_halfPlaneMul_rationalPower (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    cyclicNearlySemigroupInvariant halfPlaneMul
      (halfPlaneMul ⟨δ, hδ.le⟩ (halfPlaneRationalPower n)) =
        halfPlaneSpanN δ (halfPlaneRationalPower n) := by
  let d : ℝ≥0 := ⟨δ, hδ.le⟩
  let g₀ : HalfPlaneHardy := halfPlaneMul d (halfPlaneRationalPower n)
  refine le_antisymm ?_ ?_
  · refine cyclicNearlySemigroupInvariant_le (isClosed_halfPlaneSpanN δ _) ?_
      (halfPlaneMul_mem_halfPlaneSpanN le_rfl)
    rw [isNearlySemigroupInvariant_def]; intro f ⟨t, _, htf⟩
    rw [← adjoint_apply_self_of_isometry (isometry_halfPlaneMul t) f]
    exact adjoint_halfPlaneMul_mem_halfPlaneSpanN n hδ t htf
  · rw [halfPlaneSpanN_le_iff (isClosed_cyclicNearlySemigroupInvariant halfPlaneMul g₀)]
    intro l hl
    rcases eq_or_lt_of_le hl with heq | hlt
    · have hld : l = d := by ext; exact heq
      rw [hld]; exact mem_cyclicNearlySemigroupInvariant_self halfPlaneMul g₀
    · let s : ℝ≥0 := ⟨δ - (l : ℝ), sub_nonneg.mpr hl⟩
      have hs_pos : 0 < s := by exact_mod_cast sub_pos.mpr hlt
      have hsl : s + l = d := by ext; change (δ - (l : ℝ)) + (l : ℝ) = δ; ring
      refine (isNearlySemigroupInvariant_def halfPlaneMul _).mp
        (isNearlySemigroupInvariant_cyclicNearlySemigroupInvariant halfPlaneMul g₀)
        _ ⟨s, hs_pos, ?_⟩
      rw [← ContinuousLinearMap.comp_apply, ← halfPlaneMul_add, hsl]
      exact mem_cyclicNearlySemigroupInvariant_self halfPlaneMul g₀
/-- Under the Paley–Wiener Laplace transform, the cyclic shift subspace $[f_{\delta, n}]_s$ maps
onto `halfPlaneSpanN δ (halfPlaneRationalPower n)` for every $n \in \mathbb{N}$
and $\delta > 0$. -/
theorem map_halfLineLaplace_cyclicShiftSubspace_halfLineShiftedLaguerre (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    (cyclicShiftSubspace (halfLineShiftedLaguerre δ n)).map halfLineLaplace.toLinearMap =
      halfPlaneSpanN δ (halfPlaneRationalPower n) := by
  let d : ℝ≥0 := ⟨δ, hδ.le⟩
  let x₀ : HalfPlaneHardy := halfPlaneMul d (halfPlaneRationalPower n)
  have hexp_ne : ((Real.exp (-δ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hsm : Real.exp (-δ) • x₀ = ((Real.exp (-δ) : ℝ) : ℂ) • x₀ :=
    Subtype.ext (Complex.coe_smul (Real.exp (-δ)) (x₀ : L2R)).symm
  rw [map_halfLineLaplace_cyclicShiftSubspace, halfLineLaplace_halfLineShiftedLaguerre hδ.le n]
  change cyclicNearlySemigroupInvariant halfPlaneMul (Real.exp (-δ) • x₀) = _
  rw [hsm, cyclicNearlySemigroupInvariant_smul halfPlaneMul hexp_ne]
  exact cyclicNearlySemigroupInvariant_halfPlaneMul_rationalPower n hδ
/-- Combined half-plane cyclic nearly $\{M(t)^*\}_{t \ge 0}$-invariant characterization:
$\mathcal{L}([f_{\delta, n}]_s) = N(1 / (1 + s)^{n+1}) =
  K_{((1 - s) / (1 + s))^{n+1} e^{-\delta s}}$. -/
theorem map_halfLineLaplace_cyclicShiftSubspace_eq_halfPlaneModelSpace (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    (cyclicShiftSubspace (halfLineShiftedLaguerre δ n)).map halfLineLaplace.toLinearMap =
      halfPlaneModelSpace (halfPlaneCayleyInner ^ (n + 1) * halfPlaneExpInner δ) :=
  (map_halfLineLaplace_cyclicShiftSubspace_halfLineShiftedLaguerre n hδ).trans
    (halfPlaneSpanN_rationalPower_eq_halfPlaneModelSpace n hδ)
/-- On $H^2(\mathbb{D})$, for every $n \in \mathbb{N}$ and $\delta > 0$,
`diskSpanA δ (diskOneAddPow n)` equals `modelSpace (fourierLp ∞ 1 ^ (n + 1) * diskExpInner δ)`. -/
theorem diskSpanA_diskOneAddPow_eq_modelSpace (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    diskSpanA δ (diskOneAddPow n) =
      modelSpace (fourierLp (T := 1) ∞ 1 ^ (n + 1) * diskExpInner δ) := by
  let c : ℂ := (Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ n
  have hc : c ≠ 0 := div_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') (pow_ne_zero n two_ne_zero)
  have hmap_inj {M₁ M₂ : Submodule ℂ HardySpace} :
      M₁.map cayleyHardyEquiv.toLinearMap = M₂.map cayleyHardyEquiv.toLinearMap ↔ M₁ = M₂ :=
    (Submodule.map_injective_of_injective cayleyHardyEquiv.injective).eq_iff
  rw [← diskSpanA_smul hc, ← cayleyHardyEquiv_symm_halfPlaneRationalPower,
    ← map_cayleyHardyEquiv_symm_halfPlaneSpanN,
    halfPlaneSpanN_rationalPower_eq_halfPlaneModelSpace n hδ,
    ← halfPlaneModelInner_def, ← hmap_inj]
  have h1 : ((halfPlaneModelSpace (halfPlaneModelInner n δ)).map
      cayleyHardyEquiv.symm.toLinearMap).map cayleyHardyEquiv.toLinearMap =
      halfPlaneModelSpace (halfPlaneModelInner n δ) := by
    ext x; simp only [Submodule.mem_map]
    exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
      fun hx ↦ ⟨cayleyHardyEquiv.symm x, ⟨x, hx, rfl⟩, cayleyHardyEquiv.apply_symm_apply x⟩⟩
  rw [h1, halfPlaneModelSpace_eq_map, cayleyLinfEquiv_symm_halfPlaneModelInner]
/-- On $H^2(\mathbb{D})$, the cyclic nearly $\{T(t)^*\}_{t \ge 0}$-invariant subspace generated by
`diskExpMul ⟨δ, hδ.le⟩ (diskOneAddPow n)` equals `diskSpanA δ (diskOneAddPow n)`. -/
theorem cyclicNearlySemigroupInvariant_diskExpMul_diskOneAddPow (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    cyclicNearlySemigroupInvariant diskExpMul (diskExpMul ⟨δ, hδ.le⟩ (diskOneAddPow n)) =
      diskSpanA δ (diskOneAddPow n) := by
  let d : ℝ≥0 := ⟨δ, hδ.le⟩
  let c : ℂ := (Real.sqrt Real.pi : ℂ) / (2 : ℂ) ^ n
  have hc : c ≠ 0 := div_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') (pow_ne_zero n two_ne_zero)
  change cyclicNearlySemigroupInvariant diskExpMul (diskExpMul d (diskOneAddPow n)) = _
  rw [← cyclicNearlySemigroupInvariant_smul diskExpMul hc, ← map_smul,
    ← cayleyHardyEquiv_symm_halfPlaneRationalPower, ← cayleyHardyEquiv_symm_halfPlaneMul,
    ← map_cayleyHardyEquiv_symm_cyclicNearlySemigroupInvariant,
    cyclicNearlySemigroupInvariant_halfPlaneMul_rationalPower n hδ,
    map_cayleyHardyEquiv_symm_halfPlaneSpanN, cayleyHardyEquiv_symm_halfPlaneRationalPower,
    diskSpanA_smul hc]
/-- Combined disc cyclic nearly $\{T(t)^*\}_{t \ge 0}$-invariant model-space identification:
`cyclicNearlySemigroupInvariant diskExpMul (diskExpMul ⟨δ, hδ.le⟩ (diskOneAddPow n))` equals
`modelSpace (fourierLp ∞ 1 ^ (n + 1) * diskExpInner δ)`. -/
theorem cyclicNearlySemigroupInvariant_diskExpMul_diskOneAddPow_eq_modelSpace (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    cyclicNearlySemigroupInvariant diskExpMul (diskExpMul ⟨δ, hδ.le⟩ (diskOneAddPow n)) =
      modelSpace (fourierLp (T := 1) ∞ 1 ^ (n + 1) * diskExpInner δ) :=
  (cyclicNearlySemigroupInvariant_diskExpMul_diskOneAddPow n hδ).trans
    (diskSpanA_diskOneAddPow_eq_modelSpace n hδ)
/-- Laplace image of $[e_\delta]_s$ equals $N(1 / (1 + s))$ for $\delta > 0$. -/
theorem map_halfLineLaplace_cyclicShiftSubspace_halfLineTruncExp {δ : ℝ} (hδ : 0 < δ) :
    (cyclicShiftSubspace (halfLineTruncExp δ)).map halfLineLaplace.toLinearMap =
      halfPlaneSpanN δ (halfPlaneRationalPower 0) := by
  simpa using map_halfLineLaplace_cyclicShiftSubspace_halfLineShiftedLaguerre 0 hδ
/-- Laplace image of $[e_\delta]_s$ equals the half-plane model space
$K_{\frac{1 - s}{1 + s} e^{-\delta s}}$ for $\delta > 0$. -/
theorem map_halfLineLaplace_cyclicShiftSubspace_halfLineTruncExp_eq_halfPlaneModelSpace
    {δ : ℝ} (hδ : 0 < δ) :
    (cyclicShiftSubspace (halfLineTruncExp δ)).map halfLineLaplace.toLinearMap =
      halfPlaneModelSpace (halfPlaneCayleyInner * halfPlaneExpInner δ) :=
  (map_halfLineLaplace_cyclicShiftSubspace_halfLineTruncExp hδ).trans
    (halfPlaneSpanN_rationalPower_zero_eq_halfPlaneModelSpace hδ)
/-- On $H^2(\mathbb{D})$, for $\delta > 0$, $A(1) = K_{z \phi^\delta}$. -/
theorem diskSpanA_hardyBasis_zero_eq_modelSpace {δ : ℝ} (hδ : 0 < δ) :
    diskSpanA δ (hardyBasis 0) = modelSpace (fourierLp (T := 1) ∞ 1 * diskExpInner δ) := by
  simpa using diskSpanA_diskOneAddPow_eq_modelSpace 0 hδ
/-- On $H^2(\mathbb{D})$, the cyclic nearly $\{T(t)^*\}_{t \ge 0}$-invariant subspace generated by
`diskExpMul ⟨δ, hδ.le⟩ (hardyBasis 0)` equals `modelSpace (fourierLp ∞ 1 * diskExpInner δ)`. -/
theorem cyclicNearlySemigroupInvariant_diskExpMul_hardyBasis_zero_eq_modelSpace
    {δ : ℝ} (hδ : 0 < δ) :
    cyclicNearlySemigroupInvariant diskExpMul (diskExpMul ⟨δ, hδ.le⟩ (hardyBasis 0)) =
      modelSpace (fourierLp (T := 1) ∞ 1 * diskExpInner δ) := by
  simpa using cyclicNearlySemigroupInvariant_diskExpMul_diskOneAddPow_eq_modelSpace 0 hδ
end RationalPowerModelSpaces
end Papers.arxiv_2309_08306
