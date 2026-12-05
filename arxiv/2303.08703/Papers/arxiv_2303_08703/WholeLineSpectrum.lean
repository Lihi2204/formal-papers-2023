module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. A. Veliev, "On the differential
   operators of odd order with PT-symmetric periodic matrix coefficients", arXiv:2303.08703,
   https://arxiv.org/abs/2303.08703. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08703.WholeLineWeyl
public import PaperLib.Analysis.Matrix.HyperbolicSplitting

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Bloch–Floquet Decomposition and Whole-Line Spectrum of `T`

This module constructs the exponentially decaying whole-line Green's kernel and bounded `L²(ℝ; ℂᵐ)`
resolvent whenever no Floquet multiplier lies on the unit circle, and proves the Bloch–Floquet
spectral decomposition and multiplier/Bloch-wave characterizations of
`(diffOp P hP_cont hP_per).spectrum` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.08703».wholeLineGreenMat`, `Papers.«arxiv-2303.08703».wholeLineResolvent`,
  `Papers.«arxiv-2303.08703».isResolventAt_wholeLineResolvent`,
  `Papers.«arxiv-2303.08703».mem_resolventSet_diffOp_of_forall_norm_ne_one`,
  `Papers.«arxiv-2303.08703».mem_resolventSet_diffOp_of_forall_Ico_notMem_spectrum`: hyperbolic
  whole-line Green's matrix propagator and bounded `L²(ℝ; ℂᵐ)` resolvent.
* `Papers.«arxiv-2303.08703».diffOp_spectrum_eq_iUnion_Ico`,
  `Papers.«arxiv-2303.08703».diffOp_spectrum_eq_iUnion_real`,
  `Papers.«arxiv-2303.08703».mem_diffOp_spectrum_iff_exists_multiplier`,
  `Papers.«arxiv-2303.08703».mem_diffOp_spectrum_iff_exists_norm_eq_one`,
  `Papers.«arxiv-2303.08703».mem_diffOp_spectrum_iff_exists_quasiperiodic_sol`: Bloch–Floquet
  union and multiplier/Bloch-wave characterizations of `(diffOp P hP_cont hP_per).spectrum`.

## Source correspondence

* `main.tex` (`arXiv:2303.08703`, lines 221–240 & 280–287):
  * Bloch–Floquet spectral union `Eq. (7)`:
    `Papers.«arxiv-2303.08703».diffOp_spectrum_eq_iUnion_Ico`,
    `Papers.«arxiv-2303.08703».diffOp_spectrum_eq_iUnion_real`.
  * Multiplier and nontrivial Bloch-solution equivalences `Eq. (12)`:
    `Papers.«arxiv-2303.08703».mem_diffOp_spectrum_iff_exists_multiplier`,
    `Papers.«arxiv-2303.08703».mem_diffOp_spectrum_iff_exists_quasiperiodic_sol`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_08703

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Matrix Matrix.Norms.Operator NNReal Topology

/-! ### 1. Hyperbolic Whole-Line Green's Kernel and Bounded `L²(ℝ)` Resolvent -/

section HyperbolicWholeLineResolvent

private lemma neg_I_pow_mul_I_pow_wl (n : ℕ) : Complex.I ^ n * (-Complex.I) ^ n = 1 := by
  rw [← mul_pow]; simp

private lemma norm_exp_I_mul_ofReal (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_eq_one_iff_exists_Ico_two_pi {μ : ℂ} :
    ‖μ‖ = 1 ↔ ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (t : ℂ)) = μ := by
  refine ⟨fun hμ ↦ ?_, fun ⟨t, _, ht⟩ ↦ ht ▸ norm_exp_I_mul_ofReal t⟩
  have hne : μ ≠ 0 := norm_ne_zero_iff.mp (hμ.symm ▸ one_ne_zero)
  have hexp : Complex.exp (Complex.I * (Complex.arg μ : ℂ)) = μ := by
    rw [mul_comm, Complex.exp_arg_mul_I hne, hμ, Complex.ofReal_one, div_one]
  have harg := Complex.arg_mem_Ioc μ
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases h0 : 0 ≤ Complex.arg μ
  · exact ⟨Complex.arg μ, ⟨h0, by linarith [harg.2]⟩, hexp⟩
  · refine ⟨Complex.arg μ + 2 * Real.pi, ⟨by linarith [harg.1], by linarith⟩, ?_⟩
    have hper : Complex.exp ((↑(Complex.arg μ) + 2 * ↑Real.pi) * Complex.I) =
        Complex.exp (↑(Complex.arg μ) * Complex.I) := Complex.exp_mul_I_periodic ↑(Complex.arg μ)
    rw [mul_comm, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, hper, mul_comm,
      hexp]

private def mulVecRealCLM (N : Type*) [Fintype N] :
    Matrix N N ℂ →L[ℝ] ((N → ℂ) →L[ℝ] (N → ℂ)) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap.restrictScalars ℝ
      map_add' := fun _ _ ↦ by ext v i; simp
      map_smul' := fun _ _ ↦ by ext v i; simp }
    1 fun M ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) (Matrix.linfty_opNorm_mulVec M)

private def mulVecComplexCLM (N : Type*) [Fintype N] :
    Matrix N N ℂ →L[ℂ] ((N → ℂ) →L[ℂ] (N → ℂ)) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext v i; simp
      map_smul' := fun _ _ ↦ by ext v i; simp }
    1 fun M ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) (Matrix.linfty_opNorm_mulVec M)

private def projBlockCLM {n m : ℕ} (k : Fin n) : (Fin n × Fin m → ℂ) →L[ℂ] Vec m :=
  ({ toFun := fun v ↦ WithLp.toLp 2 (fun a ↦ v (k, a))
     map_add' := fun _ _ ↦ by ext a; rfl
     map_smul' := fun _ _ ↦ by ext a; rfl } :
    (Fin n × Fin m → ℂ) →ₗ[ℂ] Vec m).toContinuousLinearMap

@[simp]
private lemma projBlockCLM_apply {n m : ℕ} (k : Fin n) (v : Fin n × Fin m → ℂ) (a : Fin m) :
    projBlockCLM k v a = v (k, a) := rfl

private lemma norm_projBlockCLM_le {n m : ℕ} (k : Fin n) (v : Fin n × Fin m → ℂ) :
    ‖projBlockCLM k v‖ ≤ Real.sqrt m * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  calc
    ∑ a : Fin m, ‖projBlockCLM k v a‖ ^ 2 = ∑ a : Fin m, ‖v (k, a)‖ ^ 2 := rfl
    _ ≤ ∑ _a : Fin m, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v (k, a)) 2
    _ = (m : ℝ) * ‖v‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma continuous_memLp_two_of_isCompact {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) {K : Set ℝ} (hK : IsCompact K) : MemLp f 2 (volume.restrict K) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact hf.continuousOn hK hK.measurableSet Subset.rfl 2

private lemma continuousOn_memLp_two_of_subset {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) {K : Set ℝ} (hK : IsCompact K)
    (hK_sub : K ⊆ Ioo a b) : MemLp f 2 (volume.restrict K) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact (hf.mono (hK_sub.trans Ioo_subset_Icc_self))
    hK hK.measurableSet Subset.rfl 2

private lemma iSup_Ioo_nat_eq_top :
    (⨆ L : ℕ, (⟨Ioo (-((L + 1 : ℕ) : ℝ)) ((L + 1 : ℕ) : ℝ), isOpen_Ioo⟩ : Opens ℝ)) = ⊤ := by
  ext x; simp only [Opens.coe_iSup, mem_iUnion, Opens.coe_top, mem_univ, iff_true]
  obtain ⟨L, hL⟩ := exists_nat_gt |x|
  have hx := abs_lt.mp (hL.trans (lt_add_one _))
  exact ⟨L, by push_cast; linarith, by push_cast; linarith⟩

private lemma restrict_top_volume_eq_wl :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- Whole-line first-order Green's matrix propagator associated to `fundMatrix P lam` and a
matrix projection `P_s` on `Fin n × Fin m`. -/
def wholeLineGreenMat {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (P_s : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) (x s : ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  if s ≤ x then
    fundMatrix P lam x * P_s * TauCeti.dysonSeries (-companionMat P lam) s
  else
    -(fundMatrix P lam x * (1 - P_s) * TauCeti.dysonSeries (-companionMat P lam) s)

/-- Definitional unfolding of `wholeLineGreenMat`. -/
theorem wholeLineGreenMat_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (P_s : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :
    wholeLineGreenMat P lam P_s = fun x s : ℝ ↦
      if s ≤ x then
        fundMatrix P lam x * P_s * TauCeti.dysonSeries (-companionMat P lam) s
      else
        -(fundMatrix P lam x * (1 - P_s) * TauCeti.dysonSeries (-companionMat P lam) s) := by rfl

/-- Pointwise evaluation of `wholeLineGreenMat`. -/
@[simp, grind =]
theorem wholeLineGreenMat_apply {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (P_s : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) (x s : ℝ) :
    wholeLineGreenMat P lam P_s x s =
      if s ≤ x then
        fundMatrix P lam x * P_s * TauCeti.dysonSeries (-companionMat P lam) s
      else
        -(fundMatrix P lam x * (1 - P_s) * TauCeti.dysonSeries (-companionMat P lam) s) := by rfl

private lemma dysonSeries_neg_companionMat_eq_fract {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) (s : ℝ) :
    TauCeti.dysonSeries (-companionMat P lam) s =
      (((isUnit_fundMatrix P lam hP_cont 1).unit ^ (-⌊s⌋)).val) *
        TauCeti.dysonSeries (-companionMat P lam) (Int.fract s) := by
  let uM := (isUnit_fundMatrix P lam hP_cont 1).unit
  let X := fundMatrix P lam
  let Xinv := TauCeti.dysonSeries (-companionMat P lam)
  have hXs : X s = X (Int.fract s) * (uM ^ ⌊s⌋).val := by
    have h := fundMatrix_add_intCast P lam hP_cont hP_per (Int.fract s) ⌊s⌋
    rwa [Int.fract_add_floor] at h
  have hleft : Xinv s * X s = 1 := by
    dsimp only [X, Xinv]; rw [fundMatrix_def]
    exact TauCeti.dysonSeries_neg_mul_dysonSeriesLeft (continuous_companionMat P lam hP_cont) s
  have hright_f : X (Int.fract s) * Xinv (Int.fract s) = 1 := by
    dsimp only [X, Xinv]; rw [fundMatrix_def]
    exact TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (continuous_companionMat P lam hP_cont) _
  have hunit_cancel : (uM ^ ⌊s⌋).val * (uM ^ (-⌊s⌋)).val = 1 := by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  calc
    Xinv s = Xinv s * (X s * ((uM ^ (-⌊s⌋)).val * Xinv (Int.fract s))) := by
        rw [hXs, mul_assoc (X (Int.fract s)), ← mul_assoc (uM ^ ⌊s⌋).val, hunit_cancel, one_mul,
          hright_f, mul_one]
    _ = (Xinv s * X s) * ((uM ^ (-⌊s⌋)).val * Xinv (Int.fract s)) := (mul_assoc _ _ _).symm
    _ = (uM ^ (-⌊s⌋)).val * Xinv (Int.fract s) := by rw [hleft, one_mul]

private lemma exists_wholeLineGreenMat_decay {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k))
    (hP_per : ∀ k, Function.Periodic (P k) 1) (lam : ℂ)
    {P_s Q_u : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} {C ρ : ℝ}
    (hC_pos : 0 < C) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hP_idem : P_s * P_s = P_s)
    (hMP_comm : Commute (fundMatrix P lam 1) P_s)
    (hMQ : fundMatrix P lam 1 * Q_u = 1 - P_s)
    (hMP_bound : ∀ k : ℕ, ‖fundMatrix P lam 1 ^ k * P_s‖ ≤ C * ρ ^ k)
    (hQP_bound : ∀ k : ℕ, ‖Q_u ^ k * (1 - P_s)‖ ≤ C * ρ ^ k) :
    ∃ (B α : ℝ), 0 ≤ B ∧ 0 < α ∧
      ∀ x s : ℝ, ‖wholeLineGreenMat P lam P_s x s‖ ≤ B * Real.exp (-(α * |x - s|)) := by
  let X := fundMatrix P lam
  let Xinv := TauCeti.dysonSeries (-companionMat P lam)
  let uM := (isUnit_fundMatrix P lam hP_cont 1).unit
  have huM_val : uM.val = X 1 := IsUnit.unit_spec _
  have hcomm_inv : Commute uM⁻¹.val P_s := by
    change uM⁻¹.val * P_s = P_s * uM⁻¹.val
    calc
      uM⁻¹.val * P_s = uM⁻¹.val * (P_s * (uM * uM⁻¹).val) := by simp
      _ = uM⁻¹.val * ((P_s * X 1) * uM⁻¹.val) := by rw [Units.val_mul, huM_val, mul_assoc]
      _ = (uM⁻¹ * uM).val * (P_s * uM⁻¹.val) := by
          rw [← hMP_comm.eq, Units.val_mul, huM_val]; simp only [mul_assoc]; rfl
      _ = P_s * uM⁻¹.val := by simp
  have hcomm_zpow : ∀ z : ℤ, Commute (uM ^ z).val P_s := fun z ↦ by
    cases z with
    | ofNat k =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, huM_val]
        exact hMP_comm.pow_left k
    | negSucc k =>
        rw [show uM ^ Int.negSucc k = (uM⁻¹) ^ (k + 1) by rw [zpow_negSucc, inv_pow],
          Units.val_pow_eq_pow_val]
        exact hcomm_inv.pow_left (k + 1)
  have h1P_idem : (1 - P_s) * (1 - P_s) = 1 - P_s := by
    rw [show (1 - P_s) * (1 - P_s) = 1 - P_s - P_s + P_s * P_s by noncomm_ring, hP_idem]; abel
  have hQu_eq : Q_u = uM⁻¹.val * (1 - P_s) := by
    calc
      Q_u = (uM⁻¹ * uM).val * Q_u := by simp
      _ = uM⁻¹.val * (X 1 * Q_u) := by rw [Units.val_mul, huM_val, mul_assoc]
      _ = uM⁻¹.val * (1 - P_s) := by rw [show X 1 * Q_u = 1 - P_s from hMQ]
  have hinv_pow_eq : ∀ k : ℕ, (uM⁻¹.val) ^ k * (1 - P_s) = Q_u ^ k * (1 - P_s) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
        have hcomm_1P : Commute (uM⁻¹.val ^ k) (1 - P_s) :=
          ((Commute.one_right uM⁻¹.val).sub_right hcomm_inv).pow_left k
        calc
          (uM⁻¹.val) ^ (k + 1) * (1 - P_s)
              = uM⁻¹.val * ((uM⁻¹.val) ^ k * ((1 - P_s) * (1 - P_s))) := by
                  rw [h1P_idem, pow_succ', mul_assoc]
          _ = uM⁻¹.val * (((1 - P_s) * (uM⁻¹.val) ^ k) * (1 - P_s)) := by
              rw [← mul_assoc ((uM⁻¹.val) ^ k), hcomm_1P.eq]
          _ = (uM⁻¹.val * (1 - P_s)) * ((uM⁻¹.val) ^ k * (1 - P_s)) := by simp only [mul_assoc]
          _ = Q_u ^ (k + 1) * (1 - P_s) := by rw [← hQu_eq, ih, ← mul_assoc, ← pow_succ']
  obtain ⟨x₁, _, hx₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuous_fundMatrix P lam hP_cont).norm.continuousOn
  obtain ⟨x₂, _, hx₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (TauCeti.continuous_dysonSeries (continuous_companionMat P lam hP_cont).neg).norm.continuousOn
  let CX : ℝ := max ‖X x₁‖ 0
  let Cinv : ℝ := max ‖Xinv x₂‖ 0
  let α : ℝ := -Real.log ρ
  have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hρ.1 hρ.2)
  let B : ℝ := CX * (C * Real.exp α) * Cinv
  refine ⟨B, α, by positivity, hα_pos, fun x s ↦ ?_⟩
  have hpow_exp : ∀ (k : ℕ) (d : ℝ), d - 1 ≤ (k : ℝ) →
      ρ ^ k ≤ Real.exp α * Real.exp (-(α * d)) := fun k d hdk ↦ by
    have hρ_exp : ρ = Real.exp (-α) := by dsimp [α]; rw [neg_neg, Real.exp_log hρ.1]
    rw [hρ_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hXx : X x = X (Int.fract x) * (uM ^ ⌊x⌋).val := by
    have h := fundMatrix_add_intCast P lam hP_cont hP_per (Int.fract x) ⌊x⌋
    rwa [Int.fract_add_floor] at h
  have hXinv_s : Xinv s = (uM ^ (-⌊s⌋)).val * Xinv (Int.fract s) :=
    dysonSeries_neg_companionMat_eq_fract P lam hP_cont hP_per s
  have hCX_x : ‖X (Int.fract x)‖ ≤ CX :=
    (hx₁ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).trans (le_max_left _ _)
  have hCinv_s : ‖Xinv (Int.fract s)‖ ≤ Cinv :=
    (hx₂ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩).trans (le_max_left _ _)
  have hnorm_prod : ∀ M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ,
      ‖M‖ ≤ C * (Real.exp α * Real.exp (-(α * |x - s|))) →
      ‖X (Int.fract x) * M * Xinv (Int.fract s)‖ ≤ B * Real.exp (-(α * |x - s|)) := fun M hM ↦ by
    calc
      ‖X (Int.fract x) * M * Xinv (Int.fract s)‖
          ≤ (‖X (Int.fract x)‖ * ‖M‖) * ‖Xinv (Int.fract s)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (CX * (C * (Real.exp α * Real.exp (-(α * |x - s|))))) * Cinv :=
          mul_le_mul (mul_le_mul hCX_x hM (norm_nonneg _) (by positivity)) hCinv_s
            (norm_nonneg _) (by positivity)
      _ = B * Real.exp (-(α * |x - s|)) := by dsimp [B]; ring
  rw [wholeLineGreenMat_apply]
  split_ifs with hsx
  · let k : ℕ := (⌊x⌋ - ⌊s⌋).toNat
    have hk_int : (k : ℤ) = ⌊x⌋ - ⌊s⌋ := Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono hsx))
    have hmid : (uM ^ ⌊x⌋).val * P_s * (uM ^ (-⌊s⌋)).val = X 1 ^ k * P_s := by
      rw [mul_assoc, ← (hcomm_zpow (-⌊s⌋)).eq, ← mul_assoc, ← Units.val_mul, ← zpow_add,
        ← sub_eq_add_neg, ← hk_int, zpow_natCast, Units.val_pow_eq_pow_val, huM_val]
    have hrew : X x * P_s * Xinv s = X (Int.fract x) * (X 1 ^ k * P_s) * Xinv (Int.fract s) := by
      rw [hXx, hXinv_s]; simp only [← hmid, mul_assoc]
    have hdk : |x - s| - 1 ≤ (k : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hsx)]
      have hk_real : (k : ℝ) = (⌊x⌋ : ℝ) - (⌊s⌋ : ℝ) := by exact_mod_cast hk_int
      linarith [Int.lt_floor_add_one x, Int.floor_le s]
    change ‖X x * P_s * Xinv s‖ ≤ _; rw [hrew]
    exact hnorm_prod _
      ((hMP_bound k).trans (mul_le_mul_of_nonneg_left (hpow_exp k _ hdk) hC_pos.le))
  · have hxs : x < s := not_le.mp hsx
    let k : ℕ := (⌊s⌋ - ⌊x⌋).toNat
    have hk_int : (k : ℤ) = ⌊s⌋ - ⌊x⌋ :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_mono hxs.le))
    have hz_eq : ⌊x⌋ + -⌊s⌋ = -(k : ℤ) := by omega
    have hu_pow : (uM ^ (-(k : ℤ))).val = (uM⁻¹.val) ^ k := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    have hmid : (uM ^ ⌊x⌋).val * (1 - P_s) * (uM ^ (-⌊s⌋)).val = Q_u ^ k * (1 - P_s) := by
      have hc1 := (Commute.one_right (uM ^ (-⌊s⌋)).val).sub_right (hcomm_zpow (-⌊s⌋))
      rw [mul_assoc, ← hc1.eq, ← mul_assoc, ← Units.val_mul, ← zpow_add, hz_eq, hu_pow, hinv_pow_eq]
    have hrew : X x * (1 - P_s) * Xinv s =
        X (Int.fract x) * (Q_u ^ k * (1 - P_s)) * Xinv (Int.fract s) := by
      rw [hXx, hXinv_s]; simp only [← hmid, mul_assoc]
    have hdk : |x - s| - 1 ≤ (k : ℝ) := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hxs)]
      have hk_real : (k : ℝ) = (⌊s⌋ : ℝ) - (⌊x⌋ : ℝ) := by exact_mod_cast hk_int
      linarith [Int.lt_floor_add_one s, Int.floor_le x]
    change ‖-(X x * (1 - P_s) * Xinv s)‖ ≤ _; rw [norm_neg, hrew]
    exact hnorm_prod _
      ((hQP_bound k).trans (mul_le_mul_of_nonneg_left (hpow_exp k _ hdk) hC_pos.le))

private def greenBlockCLM {n m : ℕ} (k : Fin n) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ →L[ℂ] (Vec m →L[ℂ] Vec m) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ (projBlockCLM k).comp
        ((mulVecComplexCLM (Fin n × Fin m) A).comp (quasiperiodicForcingCLM n m))
      map_add' := fun _ _ ↦ by ext v a; simp
      map_smul' := fun _ _ ↦ by ext v a; simp }
    (Real.sqrt m) fun A ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖projBlockCLM k (A *ᵥ quasiperiodicForcingCLM n m v)‖ ≤ Real.sqrt m * ‖A‖ * ‖v‖
      have h1 := norm_projBlockCLM_le k (A *ᵥ quasiperiodicForcingCLM n m v)
      have h2 := Matrix.linfty_opNorm_mulVec A (quasiperiodicForcingCLM n m v)
      have h3 : ‖quasiperiodicForcingCLM n m v‖ ≤ ‖v‖ :=
        ((quasiperiodicForcingCLM n m).le_opNorm v).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_quasiperiodicForcingCLM_le n m))
      exact (h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))) (Real.sqrt_nonneg _))).trans_eq
        (mul_assoc _ _ _).symm

private lemma stronglyMeasurable_uncurry_comp_wholeLineGreenMat {n m : ℕ} {E : Type*}
    [TopologicalSpace E] [PseudoMetrizableSpace E]
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ)
    (P_s : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)
    {L : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ → E} (hL : Continuous L) :
    StronglyMeasurable (Function.uncurry fun x s ↦ L (wholeLineGreenMat P lam P_s x s)) := by
  have hX : Continuous (fundMatrix P lam) := continuous_fundMatrix P lam hP_cont
  have hXinv : Continuous (TauCeti.dysonSeries (-companionMat P lam)) :=
    TauCeti.continuous_dysonSeries (continuous_companionMat P lam hP_cont).neg
  have h1 : Continuous (fun p : ℝ × ℝ ↦
      L (fundMatrix P lam p.1 * P_s * TauCeti.dysonSeries (-companionMat P lam) p.2)) :=
    hL.comp (((hX.comp continuous_fst).mul continuous_const).mul (hXinv.comp continuous_snd))
  have h2 : Continuous (fun p : ℝ × ℝ ↦
      L (-(fundMatrix P lam p.1 * (1 - P_s) * TauCeti.dysonSeries (-companionMat P lam) p.2))) :=
    hL.comp ((((hX.comp continuous_fst).mul continuous_const).mul (hXinv.comp continuous_snd)).neg)
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have heq : (Function.uncurry fun x s ↦ L (wholeLineGreenMat P lam P_s x s)) =
      Set.piecewise {p : ℝ × ℝ | p.2 ≤ p.1}
        (fun p ↦ L (fundMatrix P lam p.1 * P_s * TauCeti.dysonSeries (-companionMat P lam) p.2))
        (fun p ↦ L (-(fundMatrix P lam p.1 * (1 - P_s) *
          TauCeti.dysonSeries (-companionMat P lam) p.2))) := by
    ext ⟨x, s⟩; simp [Set.piecewise, wholeLineGreenMat_apply]; split_ifs <;> rfl
  rw [heq]
  exact StronglyMeasurable.piecewise hset h1.stronglyMeasurable h2.stronglyMeasurable

private lemma lintegral_greenBlock_le {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} {lam : ℂ}
    {P_s : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hdecay : ∀ x s : ℝ, ‖wholeLineGreenMat P lam P_s x s‖ ≤ B * Real.exp (-(α * |x - s|)))
    (k : Fin n) :
    let A_nn : ℝ≥0 := ⟨2 * (Real.sqrt m * B) / α, by positivity⟩
    (∀ᵐ x ∂(volume : Measure ℝ),
      ∫⁻ s, ‖greenBlockCLM k (wholeLineGreenMat P lam P_s x s)‖ₑ ∂volume ≤ A_nn) ∧
    (∀ᵐ s ∂(volume : Measure ℝ),
      ∫⁻ x, ‖greenBlockCLM k (wholeLineGreenMat P lam P_s x s)‖ₑ ∂volume ≤ A_nn) := by
  intro A_nn
  let C₁ : ℝ := Real.sqrt m * B
  have hpt : ∀ x s : ℝ, ‖greenBlockCLM k (wholeLineGreenMat P lam P_s x s)‖ₑ ≤
      ENNReal.ofReal (C₁ * Real.exp (-(α * |x - s|))) := fun x s ↦ by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hop := ((greenBlockCLM k).le_opNorm (wholeLineGreenMat P lam P_s x s)).trans
      (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg m) _)
        (norm_nonneg _))
    exact hop.trans ((mul_le_mul_of_nonneg_left (hdecay x s) (Real.sqrt_nonneg m)).trans_eq
      (mul_assoc _ _ _).symm)
  let f₀ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (C₁ * Real.exp (-(α * |u|)))
  have hf₀_meas : Measurable f₀ := by fun_prop
  have hint₀ : ∫⁻ u, f₀ u ∂volume = A_nn := by
    dsimp only [f₀]
    rw [TauCeti.lintegral_ofReal_mul_exp_neg_mul_abs hα C₁,
      ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    rfl
  refine ⟨Eventually.of_forall fun x ↦ ?_, Eventually.of_forall fun s ↦ ?_⟩
  · calc
      ∫⁻ s, ‖greenBlockCLM k (wholeLineGreenMat P lam P_s x s)‖ₑ ∂volume
          ≤ ∫⁻ s, f₀ (s + -x) ∂volume := lintegral_mono fun s ↦ (hpt x s).trans_eq
            (by dsimp only [f₀]; rw [abs_sub_comm, sub_eq_add_neg])
      _ = A_nn := ((MeasureTheory.measurePreserving_add_right volume (-x)).lintegral_comp
          hf₀_meas).trans hint₀
  · calc
      ∫⁻ x, ‖greenBlockCLM k (wholeLineGreenMat P lam P_s x s)‖ₑ ∂volume
          ≤ ∫⁻ x, f₀ (x + -s) ∂volume := lintegral_mono fun x ↦ (hpt x s).trans_eq
            (by dsimp only [f₀]; rw [sub_eq_add_neg])
      _ = A_nn := ((MeasureTheory.measurePreserving_add_right volume (-s)).lintegral_comp
          hf₀_meas).trans hint₀

private def greenBlockIntegralOp {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ)
    {P_s : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hdecay : ∀ x s : ℝ, ‖wholeLineGreenMat P lam P_s x s‖ ≤ B * Real.exp (-(α * |x - s|)))
    (k : Fin n) :
    Lp (Vec m) 2 (volume : Measure ℝ) →L[ℂ] Lp (Vec m) 2 (volume : Measure ℝ) :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hK : AEStronglyMeasurable
      (Function.uncurry fun x s ↦ greenBlockCLM k (wholeLineGreenMat P lam P_s x s))
      ((volume : Measure ℝ).prod volume) :=
    (stronglyMeasurable_uncurry_comp_wholeLineGreenMat P hP_cont lam P_s
      (greenBlockCLM k).continuous).aestronglyMeasurable
  have hb := lintegral_greenBlock_le hB hα hdecay k
  TauCeti.integralOperatorLp (fun x s ↦ greenBlockCLM k (wholeLineGreenMat P lam P_s x s))
    2 hK hb.1 hb.2

private lemma integrable_wholeLineGreenMat_mulVec {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ)
    {P_s : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hdecay : ∀ x s : ℝ, ‖wholeLineGreenMat P lam P_s x s‖ ≤ B * Real.exp (-(α * |x - s|)))
    (g : Lp (Vec m) 2 (volume : Measure ℝ)) (x : ℝ) :
    Integrable (fun s : ℝ ↦ wholeLineGreenMat P lam P_s x s *ᵥ
      quasiperiodicForcingCLM n m (g s)) volume := by
  have hG_meas : StronglyMeasurable
      (fun s : ℝ ↦ mulVecComplexCLM (Fin n × Fin m) (wholeLineGreenMat P lam P_s x s)) :=
    (stronglyMeasurable_uncurry_comp_wholeLineGreenMat P hP_cont lam P_s
      (mulVecComplexCLM (Fin n × Fin m)).continuous).comp_measurable
      (measurable_const.prodMk measurable_id)
  have hf_meas : AEStronglyMeasurable (fun s : ℝ ↦ quasiperiodicForcingCLM n m (g s)) volume :=
    ((quasiperiodicForcingCLM n m).comp_memLp g).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦
      wholeLineGreenMat P lam P_s x s *ᵥ quasiperiodicForcingCLM n m (g s)) volume :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Fin n × Fin m → ℂ)
      (F := Fin n × Fin m → ℂ)).continuous.comp_aestronglyMeasurable₂
      hG_meas.aestronglyMeasurable hf_meas
  have hexp_int : Integrable (fun s : ℝ ↦ B ^ 2 * Real.exp (-((2 * α) * |s + -x|))) volume :=
    ((TauCeti.integrable_exp_neg_mul_abs (by positivity : 0 < 2 * α)).comp_add_right (-x)
      ).const_mul (B ^ 2)
  have hg_int : Integrable (fun s : ℝ ↦ ‖(g : ℝ → Vec m) s‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  refine (hexp_int.add hg_int).mono' hmeas (Eventually.of_forall fun s ↦ ?_)
  have h1 : ‖wholeLineGreenMat P lam P_s x s *ᵥ quasiperiodicForcingCLM n m (g s)‖ ≤
      (B * Real.exp (-(α * |x - s|))) * ‖(g : ℝ → Vec m) s‖ :=
    (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul (hdecay x s)
      (((quasiperiodicForcingCLM n m).le_opNorm (g s)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_quasiperiodicForcingCLM_le n m)))
      (norm_nonneg _) (by positivity))
  have hexp_sq : (B * Real.exp (-(α * |x - s|))) ^ 2 =
      B ^ 2 * Real.exp (-((2 * α) * |s + -x|)) := by
    rw [mul_pow, ← Real.exp_nat_mul, abs_sub_comm, sub_eq_add_neg]; congr 2; push_cast; ring
  have hyoung : (B * Real.exp (-(α * |x - s|))) * ‖(g : ℝ → Vec m) s‖ ≤
      (B * Real.exp (-(α * |x - s|))) ^ 2 + ‖(g : ℝ → Vec m) s‖ ^ 2 := by
    nlinarith [sq_nonneg (B * Real.exp (-(α * |x - s|)) - ‖(g : ℝ → Vec m) s‖)]
  dsimp only [Pi.add_apply]; linarith

private lemma coeFn_greenBlockIntegralOp_ae {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ)
    {P_s : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hdecay : ∀ x s : ℝ, ‖wholeLineGreenMat P lam P_s x s‖ ≤ B * Real.exp (-(α * |x - s|)))
    (k : Fin n) (g : Lp (Vec m) 2 (volume : Measure ℝ)) :
    (greenBlockIntegralOp P hP_cont lam hB hα hdecay k g : ℝ → Vec m) =ᵐ[volume]
      fun x ↦ projBlockCLM k (∫ s : ℝ,
        wholeLineGreenMat P lam P_s x s *ᵥ quasiperiodicForcingCLM n m (g s)) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hK : AEStronglyMeasurable
      (Function.uncurry fun x s ↦ greenBlockCLM k (wholeLineGreenMat P lam P_s x s))
      ((volume : Measure ℝ).prod volume) :=
    (stronglyMeasurable_uncurry_comp_wholeLineGreenMat P hP_cont lam P_s
      (greenBlockCLM k).continuous).aestronglyMeasurable
  have hb := lintegral_greenBlock_le hB hα hdecay k
  filter_upwards [TauCeti.coeFn_integralOperatorLp (p := 2) (hK := hK) (hA := hb.1) (hB := hb.2) g]
    with x hx
  refine hx.trans ?_
  have hint := integrable_wholeLineGreenMat_mulVec P hP_cont lam hB hα hdecay g x
  change (∫ s : ℝ, projBlockCLM k (wholeLineGreenMat P lam P_s x s *ᵥ
    quasiperiodicForcingCLM n m (g s))) = _
  exact (projBlockCLM k).integral_comp_comm hint

private lemma memLp_inv_mulVec_forcing_Ioo {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ)
    (g : Lp (Vec m) 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) :
    MemLp (fun s ↦ TauCeti.dysonSeries (-companionMat P lam) s *ᵥ
      quasiperiodicForcingCLM n m (g s)) 2 (volume.restrict (Ioo (-a) a)) := by
  let Xinv := TauCeti.dysonSeries (-companionMat P lam)
  have hXinv_cont : Continuous Xinv :=
    TauCeti.continuous_dysonSeries (continuous_companionMat P lam hP_cont).neg
  obtain ⟨s₀, _, hs₀⟩ := (isCompact_Icc (a := -a) (b := a)).exists_isMaxOn
    (nonempty_Icc.mpr (by linarith)) hXinv_cont.norm.continuousOn
  let C_a : ℝ := max ‖Xinv s₀‖ 0
  have hfg_mem : MemLp (fun s ↦ quasiperiodicForcingCLM n m (g s)) 2
      (volume.restrict (Ioo (-a) a)) :=
    ((quasiperiodicForcingCLM n m).comp_memLp g).mono_measure Measure.restrict_le_self
  have hXinv_op : Continuous (fun s ↦ mulVecComplexCLM (Fin n × Fin m) (Xinv s)) :=
    (mulVecComplexCLM (Fin n × Fin m)).continuous.comp hXinv_cont
  have hmeas : AEStronglyMeasurable
      (fun s ↦ Xinv s *ᵥ quasiperiodicForcingCLM n m (g s)) (volume.restrict (Ioo (-a) a)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Fin n × Fin m → ℂ)
      (F := Fin n × Fin m → ℂ)).continuous.comp_aestronglyMeasurable₂
      hXinv_op.aestronglyMeasurable hfg_mem.aestronglyMeasurable
  refine ((Lp.memLp g).mono_measure Measure.restrict_le_self).of_le_mul (c := C_a) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hle : ‖Xinv s‖ ≤ C_a := (hs₀ (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)
  exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul hle
    (((quasiperiodicForcingCLM n m).le_opNorm (g s)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_quasiperiodicForcingCLM_le n m)))
    (norm_nonneg _) (le_max_right _ _))

private lemma wholeLineGreenVec_eq_on_Ioo {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ)
    {P_s : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hdecay : ∀ x s : ℝ, ‖wholeLineGreenMat P lam P_s x s‖ ≤ B * Real.exp (-(α * |x - s|)))
    (g : Lp (Vec m) 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) :
    ∃ c_a : Fin n × Fin m → ℂ, ∀ x ∈ Ioo (-a) a,
      (∫ s : ℝ, wholeLineGreenMat P lam P_s x s *ᵥ quasiperiodicForcingCLM n m (g s)) =
        fundMatrix P lam x *ᵥ
          (c_a + ∫ s in (-a)..x,
            TauCeti.dysonSeries (-companionMat P lam) s *ᵥ quasiperiodicForcingCLM n m (g s)) := by
  let X := fundMatrix P lam
  let Xinv := TauCeti.dysonSeries (-companionMat P lam)
  let fg := fun s : ℝ ↦ quasiperiodicForcingCLM n m (g s)
  let h := fun s : ℝ ↦ Xinv s *ᵥ fg s
  let L1P := mulVecComplexCLM (Fin n × Fin m) (1 - P_s)
  have hint0 := integrable_wholeLineGreenMat_mulVec P hP_cont lam hB hα hdecay g 0
  have : IsFiniteMeasure (volume.restrict (Ioo (-a) a)) := ⟨by simp⟩
  have hh_int : IntegrableOn h (Ioo (-a) a) volume :=
    (memLp_inv_mulVec_forcing_Ioo P hP_cont lam g ha).integrable one_le_two
  let c_a : Fin n × Fin m → ℂ :=
    (∫ s in Iic (-a), wholeLineGreenMat P lam P_s 0 s *ᵥ fg s) +
      (∫ s in Ici a, wholeLineGreenMat P lam P_s 0 s *ᵥ fg s) - L1P (∫ s in Ioo (-a) a, h s)
  refine ⟨c_a, fun x hx ↦ ?_⟩
  have hintx := integrable_wholeLineGreenMat_mulVec P hP_cont lam hB hα hdecay g x
  let Hx := fun s : ℝ ↦ wholeLineGreenMat P lam P_s x s *ᵥ fg s
  have huniv : (univ : Set ℝ) = (Iic (-a) ∪ Ioo (-a) a) ∪ Ici a := by
    ext s; simp only [mem_univ, mem_union, mem_Iic, mem_Ioo, mem_Ici, true_iff]
    rcases le_or_gt s (-a) with h1 | h1
    · exact .inl (.inl h1)
    · rcases lt_or_ge s a with h2 | h2
      · exact .inl (.inr ⟨h1, h2⟩)
      · exact .inr h2
  have hdisj1 : Disjoint (Iic (-a)) (Ioo (-a) a) :=
    Set.disjoint_left.mpr fun _ hs1 hs2 ↦ not_lt_of_ge hs1 hs2.1
  have hdisj2 : Disjoint (Iic (-a) ∪ Ioo (-a) a) (Ici a) :=
    Set.disjoint_left.mpr fun _ hs1 hs2 ↦ by
      simp only [mem_union, mem_Iic, mem_Ioo, mem_Ici] at hs1 hs2
      rcases hs1 with h1 | h1 <;> linarith
  have hsplit_univ : ∫ s : ℝ, Hx s =
      ((∫ s in Iic (-a), Hx s) + ∫ s in Ioo (-a) a, Hx s) + ∫ s in Ici a, Hx s := by
    rw [← setIntegral_univ, huniv,
      setIntegral_union hdisj2 measurableSet_Ici hintx.integrableOn hintx.integrableOn,
      setIntegral_union hdisj1 measurableSet_Ioo hintx.integrableOn hintx.integrableOn]
  let LXx := mulVecComplexCLM (Fin n × Fin m) (X x)
  have htail1 : ∫ s in Iic (-a), Hx s =
      X x *ᵥ ∫ s in Iic (-a), wholeLineGreenMat P lam P_s 0 s *ᵥ fg s := by
    have heq : EqOn Hx (fun s ↦ LXx (wholeLineGreenMat P lam P_s 0 s *ᵥ fg s)) (Iic (-a)) :=
      fun s (hs : s ≤ -a) ↦ by
        have hsx : s ≤ x := hs.trans hx.1.le
        have hs0 : s ≤ 0 := hs.trans (by linarith)
        dsimp only [Hx]; simp only [wholeLineGreenMat_apply, hsx, hs0, ↓reduceIte,
          fundMatrix_zero, one_mul]
        change (X x * P_s * Xinv s) *ᵥ fg s = X x *ᵥ ((P_s * Xinv s) *ᵥ fg s)
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Iic heq]
    exact LXx.integral_comp_comm hint0.integrableOn
  have htail2 : ∫ s in Ici a, Hx s =
      X x *ᵥ ∫ s in Ici a, wholeLineGreenMat P lam P_s 0 s *ᵥ fg s := by
    have heq : EqOn Hx (fun s ↦ LXx (wholeLineGreenMat P lam P_s 0 s *ᵥ fg s)) (Ici a) :=
      fun s (hs : a ≤ s) ↦ by
        have hsx : ¬ s ≤ x := not_le_of_gt (hx.2.trans_le hs)
        have hs0 : ¬ s ≤ 0 := not_le_of_gt (ha.trans_le hs)
        dsimp only [Hx]; simp only [wholeLineGreenMat_apply, hsx, hs0, ↓reduceIte,
          fundMatrix_zero, one_mul]
        change (-(X x * (1 - P_s) * Xinv s)) *ᵥ fg s = X x *ᵥ ((-((1 - P_s) * Xinv s)) *ᵥ fg s)
        rw [Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ici heq]
    exact LXx.integral_comp_comm hint0.integrableOn
  have hmid_union : Ioo (-a) a = Ioc (-a) x ∪ Ioo x a := by
    ext s; simp only [mem_Ioo, mem_union, mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ (le_or_gt s x).imp (⟨h1, ·⟩) (⟨·, h2⟩),
      fun h' ↦ h'.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_lt hx.2⟩) (fun ⟨h1, h2⟩ ↦ ⟨hx.1.trans h1, h2⟩)⟩
  have hsub_left : Ioc (-a) x ⊆ Ioo (-a) a := hmid_union ▸ subset_union_left
  have hsub_right : Ioo x a ⊆ Ioo (-a) a := hmid_union ▸ subset_union_right
  have hdisj_mid : Disjoint (Ioc (-a) x) (Ioo x a) :=
    Set.disjoint_left.mpr fun _ hs1 hs2 ↦ not_lt_of_ge hs1.2 hs2.1
  have h1Ph_int : IntegrableOn (fun s ↦ L1P (h s)) (Ioo (-a) a) volume :=
    L1P.integrable_comp hh_int
  have hmid : ∫ s in Ioo (-a) a, Hx s =
      X x *ᵥ ((∫ s in (-a)..x, h s) - L1P (∫ s in Ioo (-a) a, h s)) := by
    have hsplit_mid : ∫ s in Ioo (-a) a, Hx s =
        (∫ s in Ioc (-a) x, Hx s) + ∫ s in Ioo x a, Hx s := by
      conv_lhs => rw [hmid_union]
      exact setIntegral_union hdisj_mid measurableSet_Ioo
        (hintx.integrableOn.mono_set hsub_left) (hintx.integrableOn.mono_set hsub_right)
    have hleft_eq : EqOn Hx (fun s ↦ LXx (h s - L1P (h s))) (Ioc (-a) x) := fun s hs ↦ by
      have hP_sub : P_s *ᵥ h s = h s - L1P (h s) := by
        change P_s *ᵥ h s = h s - (1 - P_s) *ᵥ h s
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel]
      dsimp only [Hx]; simp only [wholeLineGreenMat_apply, hs.2, ↓reduceIte]
      change (X x * P_s * Xinv s) *ᵥ fg s = X x *ᵥ (h s - L1P (h s))
      rw [← hP_sub]; dsimp only [h]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    have hright_eq : EqOn Hx (fun s ↦ LXx (-(L1P (h s)))) (Ioo x a) := fun s hs ↦ by
      have hsx : ¬ s ≤ x := not_le_of_gt hs.1
      dsimp only [Hx]; simp only [wholeLineGreenMat_apply, hsx, ↓reduceIte]
      change (-(X x * (1 - P_s) * Xinv s)) *ᵥ fg s = X x *ᵥ -((1 - P_s) *ᵥ h s)
      dsimp only [h]; rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hh_Ioc : IntegrableOn h (Ioc (-a) x) volume := hh_int.mono_set hsub_left
    have h1P_Ioc := h1Ph_int.mono_set hsub_left
    have h1P_Ioo := h1Ph_int.mono_set hsub_right
    have hsub_int : IntegrableOn (fun s ↦ h s - L1P (h s)) (Ioc (-a) x) volume :=
      hh_Ioc.sub h1P_Ioc
    have hneg_int : IntegrableOn (fun s ↦ -(L1P (h s))) (Ioo x a) volume := h1P_Ioo.neg
    rw [hsplit_mid, setIntegral_congr_fun measurableSet_Ioc hleft_eq,
      setIntegral_congr_fun measurableSet_Ioo hright_eq,
      LXx.integral_comp_comm hsub_int, LXx.integral_comp_comm hneg_int,
      integral_sub hh_Ioc h1P_Ioc, integral_neg, ← intervalIntegral.integral_of_le hx.1.le]
    have h1P_union : (∫ s in Ioc (-a) x, L1P (h s)) +
        (∫ s in Ioo x a, L1P (h s)) = L1P (∫ s in Ioo (-a) a, h s) := by
      rw [← setIntegral_union hdisj_mid measurableSet_Ioo h1P_Ioc h1P_Ioo, ← hmid_union]
      exact L1P.integral_comp_comm hh_int
    change X x *ᵥ ((∫ s in (-a)..x, h s) - ∫ s in Ioc (-a) x, L1P (h s)) +
        X x *ᵥ -(∫ s in Ioo x a, L1P (h s)) = _
    rw [← Matrix.mulVec_add, ← sub_eq_add_neg, sub_sub, h1P_union]
  rw [hsplit_univ, htail1, htail2, hmid]
  dsimp only [c_a]; simp only [Matrix.mulVec_add, Matrix.mulVec_sub]; abel

private lemma hasWeakLineDerivOn_wholeLineGreenVec {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ)
    {P_s : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hdecay : ∀ x s : ℝ, ‖wholeLineGreenMat P lam P_s x s‖ ≤ B * Real.exp (-(α * |x - s|)))
    (g : Lp (Vec m) 2 (volume : Measure ℝ)) :
    let W : ℝ → Fin n × Fin m → ℂ := fun x ↦
      ∫ s : ℝ, wholeLineGreenMat P lam P_s x s *ᵥ quasiperiodicForcingCLM n m (g s)
    TauCeti.HasWeakLineDerivOn volume ⊤ W
      (fun x ↦ companionMat P lam x *ᵥ W x + quasiperiodicForcingCLM n m (g x)) 1 := by
  intro W
  rw [← iSup_Ioo_nat_eq_top, TauCeti.hasWeakLineDerivOn_iSup_iff]
  intro L
  let a : ℝ := ((L + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  let Ωa : Opens ℝ := ⟨Ioo (-a) a, isOpen_Ioo⟩
  obtain ⟨c_a, hW_eq⟩ := wholeLineGreenVec_eq_on_Ioo P hP_cont lam hB hα hdecay g ha
  let Xinv := TauCeti.dysonSeries (-companionMat P lam)
  let h : ℝ → Fin n × Fin m → ℂ := fun s ↦ Xinv s *ᵥ quasiperiodicForcingCLM n m (g s)
  let V : ℝ → Fin n × Fin m → ℂ := fun x ↦ c_a + ∫ s in (-a)..x, h s
  have hh_mem := memLp_inv_mulVec_forcing_Ioo P hP_cont lam g ha
  have : IsFiniteMeasure (volume.restrict (Ioo (-a) a)) := ⟨by simp⟩
  have hh_int : IntegrableOn h (Ioo (-a) a) volume := hh_mem.integrable one_le_two
  have hV_cont : ContinuousOn V (Icc (-a) a) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        hh_int (left_mem_Icc.mpr (by linarith)))
  have hV_weak : TauCeti.HasWeakLineDerivOn volume Ωa V h 1 :=
    ((TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := Ωa) (v := (1 : ℝ)) c_a).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hh_int)).congr_ae_deriv
      (EventuallyEq.of_eq (zero_add h))
  let LX := fun x ↦ mulVecRealCLM (Fin n × Fin m) (fundMatrix P lam x)
  let LX' := fun x ↦ mulVecRealCLM (Fin n × Fin m) (companionMat P lam x * fundMatrix P lam x)
  have hLX_cont : Continuous LX :=
    (mulVecRealCLM (Fin n × Fin m)).continuous.comp (continuous_fundMatrix P lam hP_cont)
  have hLX'_cont : Continuous LX' := (mulVecRealCLM (Fin n × Fin m)).continuous.comp
    ((continuous_companionMat P lam hP_cont).mul (continuous_fundMatrix P lam hP_cont))
  have hLX_weak : TauCeti.HasWeakLineDerivOn volume Ωa LX LX' 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hLX_cont.locallyIntegrable.locallyIntegrableOn _)
      (hLX'_cont.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
    have hd := ((mulVecRealCLM (Fin n × Fin m)).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_fundMatrix P lam hP_cont x)).hasFDerivAt.hasLineDerivAt (1 : ℝ)
    rwa [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let Bil := ContinuousLinearMap.id ℝ ((Fin n × Fin m → ℂ) →L[ℝ] (Fin n × Fin m → ℂ))
  have hbilin := hLX_weak.bilin_of_memLp Bil (p := 2) (p' := 2) (q := 2) (q' := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ENNReal.inv_two_add_inv_two.le ENNReal.inv_two_add_inv_two.le
    ENNReal.inv_two_add_inv_two.le hV_weak
    (fun K hK _ ↦ continuous_memLp_two_of_isCompact hLX_cont hK)
    (fun K hK _ ↦ continuous_memLp_two_of_isCompact hLX'_cont hK)
    (fun K hK hK_sub ↦ continuousOn_memLp_two_of_subset hV_cont hK hK_sub)
    (fun K _ hK_sub ↦ hh_mem.mono_measure (Measure.restrict_mono hK_sub le_rfl))
  have hfun_ae : (fun x ↦ Bil (LX x) (V x)) =ᵐ[volume.restrict Ωa] W := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using (hW_eq x hx).symm
  have hderiv_ae : (fun x ↦ Bil (LX' x) (V x) + Bil (LX x) (h x)) =ᵐ[volume.restrict Ωa]
      fun x ↦ companionMat P lam x *ᵥ W x + quasiperiodicForcingCLM n m (g x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hinv : fundMatrix P lam x * Xinv x = 1 := by
      rw [fundMatrix_def]
      exact TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (continuous_companionMat P lam hP_cont) x
    change (companionMat P lam x * fundMatrix P lam x) *ᵥ V x + fundMatrix P lam x *ᵥ h x = _
    dsimp only [h]
    rw [← Matrix.mulVec_mulVec, ← hW_eq x hx, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  exact (hbilin.congr_ae hfun_ae).congr_ae_deriv hderiv_ae

private lemma exists_splitting_and_decay {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k))
    (hP_per : ∀ k, Function.Periodic (P k) 1) (lam : ℂ)
    (hmult : ∀ μ ∈ floquetMultipliers P lam, ‖μ‖ ≠ 1) :
    ∃ (P_s : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) (B α : ℝ),
      0 ≤ B ∧ 0 < α ∧
        ∀ x s : ℝ, ‖wholeLineGreenMat P lam P_s x s‖ ≤ B * Real.exp (-(α * |x - s|)) := by
  have hroots : ∀ μ : ℂ, (fundMatrix P lam 1).charpoly.IsRoot μ → ‖μ‖ ≠ 1 := fun μ hμ ↦
    hmult μ (mem_floquetMultipliers_iff_isRoot_charpoly.mpr hμ)
  obtain ⟨P_s, Q_u, C, ρ, hC_pos, hρ, hP_idem, hMP_comm, _, _, _, _, _, hMQ, _, hMP, hQP⟩ :=
    (fundMatrix P lam 1).exists_hyperbolicSplitting hroots
  obtain ⟨B, α, hB, hα, hdecay⟩ :=
    exists_wholeLineGreenMat_decay P hP_cont hP_per lam hC_pos hρ hP_idem hMP_comm hMQ hMP hQP
  exact ⟨P_s, B, α, hB, hα, hdecay⟩

/-- Bounded whole-line `L²(ℝ; ℂᵐ)` resolvent operator `(lam • I - T)⁻¹` constructed from the
hyperbolic Green's propagator when no Floquet multiplier of `lam` has modulus `1`. -/
def wholeLineResolvent {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (lam : ℂ) (hmult : ∀ μ ∈ floquetMultipliers P lam, ‖μ‖ ≠ 1) :
    Lp (Vec m) 2 (volume : Measure ℝ) →L[ℂ] Lp (Vec m) 2 (volume : Measure ℝ) :=
  let hs := exists_splitting_and_decay P hP_cont hP_per lam hmult
  let B := hs.choose_spec.choose
  let α := hs.choose_spec.choose_spec.choose
  let hspec := hs.choose_spec.choose_spec.choose_spec
  greenBlockIntegralOp P hP_cont lam (P_s := hs.choose) (B := B) (α := α)
    hspec.1 hspec.2.1 hspec.2.2 ⟨0, hn⟩

private lemma wholeLineResolvent_mem_domain_and_smul_sub {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (lam : ℂ) (hmult : ∀ μ ∈ floquetMultipliers P lam, ‖μ‖ ≠ 1)
    (g : Lp (Vec m) 2 (volume : Measure ℝ)) :
    ∃ hg : wholeLineResolvent P hn hP_cont hP_per lam hmult g ∈
        (diffOp P hP_cont hP_per).domain,
      lam • wholeLineResolvent P hn hP_cont hP_per lam hmult g -
        diffOp P hP_cont hP_per ⟨wholeLineResolvent P hn hP_cont hP_per lam hmult g, hg⟩ = g := by
  let hs := exists_splitting_and_decay P hP_cont hP_per lam hmult
  let P_s := hs.choose
  let B := hs.choose_spec.choose
  let α := hs.choose_spec.choose_spec.choose
  let hspec := hs.choose_spec.choose_spec.choose_spec
  let Rk : Fin n → Lp (Vec m) 2 (volume : Measure ℝ) :=
    fun k ↦ greenBlockIntegralOp P hP_cont lam (P_s := P_s) (B := B) (α := α)
      hspec.1 hspec.2.1 hspec.2.2 k g
  let W : ℝ → Fin n × Fin m → ℂ := fun x ↦
    ∫ s : ℝ, wholeLineGreenMat P lam P_s x s *ᵥ quasiperiodicForcingCLM n m (g s)
  have hRk_ae : ∀ k : Fin n, (Rk k : ℝ → Vec m) =ᵐ[volume] fun x ↦ projBlockCLM k (W x) :=
    fun k ↦ coeFn_greenBlockIntegralOp_ae P hP_cont lam hspec.1 hspec.2.1 hspec.2.2 k g
  let coeffSum : Lp (Vec m) 2 (volume : Measure ℝ) :=
    ∑ r : Fin n, Complex.I ^ (r : ℕ) •
      mulPeriodicMatLp (P r.rev) (hP_cont r.rev) (hP_per r.rev) volume (Rk r)
  let dn : Lp (Vec m) 2 (volume : Measure ℝ) := (-Complex.I) ^ n • (lam • Rk ⟨0, hn⟩ - coeffSum - g)
  let d : Fin (n + 1) → Lp (Vec m) 2 (volume : Measure ℝ) := fun k ↦
    if hk : k.val < n then Rk ⟨k.val, hk⟩ else dn
  have hd0 : d 0 = wholeLineResolvent P hn hP_cont hP_per lam hmult g := by
    dsimp only [d]; split_ifs with hk
    · rfl
    · exact absurd hn hk
  have hdn_ae : (dn : ℝ → Vec m) =ᵐ[volume] fun x ↦
      projBlockCLM ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        (companionMat P lam x *ᵥ W x + quasiperiodicForcingCLM n m (g x)) := by
    have hsum_ae : (coeffSum : ℝ → Vec m) =ᵐ[volume] fun x ↦
        ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (projBlockCLM r (W x)) := by
      have h1 := Lp.coeFn_fun_finsetSum Finset.univ fun r : Fin n ↦ Complex.I ^ (r : ℕ) •
        mulPeriodicMatLp (P r.rev) (hP_cont r.rev) (hP_per r.rev) volume (Rk r)
      have h2 : ∀ r : Fin n,
          ((Complex.I ^ (r : ℕ) •
              mulPeriodicMatLp (P r.rev) (hP_cont r.rev) (hP_per r.rev) volume (Rk r) :
            Lp (Vec m) 2 (volume : Measure ℝ)) : ℝ → Vec m) =ᵐ[volume]
            fun x ↦ Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (projBlockCLM r (W x)) := fun r ↦ by
        filter_upwards [Lp.coeFn_smul (Complex.I ^ (r : ℕ))
            (mulPeriodicMatLp (P r.rev) (hP_cont r.rev) (hP_per r.rev) volume (Rk r)),
          coeFn_mulPeriodicMatLp_ae (P r.rev) (hP_cont r.rev) (hP_per r.rev) volume (Rk r),
          hRk_ae r] with x hx1 hx2 hx3
        rw [hx1, Pi.smul_apply, hx2, hx3]
      filter_upwards [h1, ae_all_iff.2 h2] with x hx1 hx2
      rw [hx1]; exact Finset.sum_congr rfl fun r _ ↦ hx2 r
    let innerLp := lam • Rk ⟨0, hn⟩ - coeffSum - g
    filter_upwards [Lp.coeFn_smul ((-Complex.I) ^ n) innerLp,
      Lp.coeFn_sub (lam • Rk ⟨0, hn⟩ - coeffSum) g, Lp.coeFn_sub (lam • Rk ⟨0, hn⟩) coeffSum,
      Lp.coeFn_smul lam (Rk ⟨0, hn⟩), hRk_ae ⟨0, hn⟩, hsum_ae] with
      x hsm_top hsub2 hsub1 hsm_lam hR0 hsum_x
    rw [show dn = (-Complex.I) ^ n • innerLp from rfl, hsm_top, Pi.smul_apply,
      show innerLp = _ from rfl, hsub2, Pi.sub_apply, hsub1, Pi.sub_apply, hsm_lam,
      Pi.smul_apply, hR0, hsum_x]
    have hn_eq : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).val + 1 = n := Nat.sub_add_cancel hn
    ext a
    rw [PiLp.smul_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    have hsum_proj :
        (∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (projBlockCLM r (W x))) a =
          ∑ r : Fin n, Complex.I ^ (r : ℕ) * ∑ b : Fin m, P r.rev x a b * W x (r, b) := by
      rw [show (∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (projBlockCLM r (W x))) a =
          ∑ r : Fin n, (Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (projBlockCLM r (W x))) a from
        map_sum (EuclideanSpace.proj (𝕜 := ℂ) a) _ Finset.univ]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, matCLM_apply_coord]; simp
    rw [hsum_proj, projBlockCLM_apply, projBlockCLM_apply, Pi.add_apply,
      companionMat_mulVec_of_eq P lam x (W x) hn_eq a,
      quasiperiodicForcingCLM_apply, quasiperiodicForcing_apply, hn_eq]
    simp only [↓reduceIte]; ring
  have hW_weak := hasWeakLineDerivOn_wholeLineGreenVec P hP_cont lam hspec.1 hspec.2.1 hspec.2.2 g
  have hd_weak : ∀ k : Fin n,
      TauCeti.HasWeakLineDerivOn volume ⊤ (d k.castSucc) (d k.succ) 1 := fun k ↦ by
    have hk_proj := hW_weak.clm_comp ((projBlockCLM k).restrictScalars ℝ)
    have hcast_ae : (d k.castSucc : ℝ → Vec m) =ᵐ[volume.restrict (⊤ : Opens ℝ)]
        fun x ↦ projBlockCLM k (W x) := by
      have heq : d k.castSucc = Rk k := by
        dsimp only [d]; split_ifs with hk
        · rfl
        · exact absurd k.isLt hk
      exact heq ▸ (hRk_ae k).filter_mono (ae_mono restrict_top_volume_eq_wl.le)
    have hsucc_ae : (d k.succ : ℝ → Vec m) =ᵐ[volume.restrict (⊤ : Opens ℝ)]
        fun x ↦ projBlockCLM k
          (companionMat P lam x *ᵥ W x + quasiperiodicForcingCLM n m (g x)) := by
      dsimp only [d]; split_ifs with hk
      · have hk' : k.val + 1 < n := by simpa only [Fin.val_succ] using hk
        have hfun_eq : (fun x ↦ projBlockCLM ⟨k.val + 1, hk'⟩ (W x)) =
            fun x ↦ projBlockCLM k
              (companionMat P lam x *ᵥ W x + quasiperiodicForcingCLM n m (g x)) := by
          ext x a
          rw [projBlockCLM_apply, projBlockCLM_apply, Pi.add_apply,
            companionMat_mulVec_of_lt P lam x (W x) hk' a,
            quasiperiodicForcingCLM_apply, quasiperiodicForcing_apply]
          dsimp only; split_ifs with heq
          · omega
          · rw [add_zero]
        exact (hfun_eq ▸ hRk_ae ⟨k.val + 1, hk'⟩).filter_mono (ae_mono restrict_top_volume_eq_wl.le)
      · have hk_idx : k = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by
          simp only [Fin.val_succ] at hk; dsimp; omega)
        exact hk_idx ▸ hdn_ae.filter_mono (ae_mono restrict_top_volume_eq_wl.le)
    exact (hk_proj.congr_ae hcast_ae.symm).congr_ae_deriv hsucc_ae.symm
  have hdom : wholeLineResolvent P hn hP_cont hP_per lam hmult g ∈
      (diffOp P hP_cont hP_per).domain := by
    rw [diffOp_domain, mem_wholeLineSobolevSubmodule_iff, memWholeLineSobolev_iff]
    exact ⟨d, hd0, hd_weak⟩
  refine ⟨hdom, ?_⟩
  let u : wholeLineSobolevSubmodule n m :=
    ⟨wholeLineResolvent P hn hP_cont hP_per lam hmult g, diffOp_domain P hP_cont hP_per ▸ hdom⟩
  have hwd : ∀ k : Fin (n + 1), wholeLineWeakDeriv n m k u = d k :=
    fun k ↦ wholeLineWeakDeriv_eq u hd0 hd_weak k
  have hdiff_eq : diffOp P hP_cont hP_per ⟨wholeLineResolvent P hn hP_cont hP_per lam hmult g,
      hdom⟩ = Complex.I ^ n • dn + coeffSum := by
    rw [show diffOp P hP_cont hP_per ⟨u.1, hdom⟩ = _ from diffOp_apply P hP_cont hP_per u,
      hwd ⟨n, Nat.lt_succ_self n⟩]
    have hdn_val : d ⟨n, Nat.lt_succ_self n⟩ = dn := by
      dsimp only [d]; split_ifs with hk
      · omega
      · rfl
    rw [hdn_val]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hwd r.castSucc]
    have hr_val : d r.castSucc = Rk r := by
      dsimp only [d]; split_ifs with hk
      · rfl
      · exact absurd r.isLt hk
    rw [hr_val]
  rw [hdiff_eq]
  change lam • Rk ⟨0, hn⟩ - (Complex.I ^ n • dn + coeffSum) = g
  dsimp only [dn]
  rw [smul_smul, neg_I_pow_mul_I_pow_wl n, one_smul]; abel

/-- Two-sided resolvent certificate `IsResolventAt (diffOp P hP_cont hP_per) lam` for
`wholeLineResolvent P hn hP_cont hP_per lam hmult` when no Floquet multiplier has modulus `1`. -/
theorem isResolventAt_wholeLineResolvent {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    (lam : ℂ) (hmult : ∀ μ ∈ floquetMultipliers P lam, ‖μ‖ ≠ 1) :
    LinearPMap.IsResolventAt (diffOp P hP_cont hP_per) lam
      (wholeLineResolvent P hn hP_cont hP_per lam hmult) where
  mem_domain g := (wholeLineResolvent_mem_domain_and_smul_sub P hn hP_cont hP_per lam hmult g).1
  smul_sub_apply g :=
    (wholeLineResolvent_mem_domain_and_smul_sub P hn hP_cont hP_per lam hmult g).2
  apply_smul_sub x := by
    let T := diffOp P hP_cont hP_per
    let R := wholeLineResolvent P hn hP_cont hP_per lam hmult
    let g := lam • (x : Lp (Vec m) 2 (volume : Measure ℝ)) - T x
    obtain ⟨hg_dom, hg_right⟩ :=
      wholeLineResolvent_mem_domain_and_smul_sub P hn hP_cont hP_per lam hmult g
    let z : T.domain := ⟨R g, hg_dom⟩ - x
    have hz_eq : T z = lam • (z : Lp (Vec m) 2 (volume : Measure ℝ)) := by
      have h1 : T ⟨R g, hg_dom⟩ = lam • R g - g :=
        (sub_eq_of_eq_add' (eq_add_of_sub_eq hg_right)).symm
      rw [LinearPMap.map_sub T ⟨R g, hg_dom⟩ x, h1]; dsimp only [g]
      rw [Submodule.coe_sub, smul_sub]; abel
    obtain ⟨y, hy_sol, hy_ae⟩ := exists_isODESolution_of_diffOp_eq_smul P hn hP_cont hP_per z hz_eq
    have hy0 : y = 0 := eq_zero_of_isODESolution_memLp_volume hn hP_cont hP_per hmult
      (mem_solSubmodule_iff.mp hy_sol) ((Lp.memLp z.1).ae_eq hy_ae)
    exact sub_eq_zero.mp (Lp.ext (hy_ae.trans (hy0 ▸ (Lp.coeFn_zero (Vec m) 2 volume).symm)))

/-- If no Floquet multiplier in `floquetMultipliers P lam` has modulus `1` (`0 < n`), then `lam`
belongs to the resolvent set of `diffOp P hP_cont hP_per`. -/
theorem mem_resolventSet_diffOp_of_forall_norm_ne_one {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    {lam : ℂ} (hmult : ∀ μ ∈ floquetMultipliers P lam, ‖μ‖ ≠ 1) :
    lam ∈ (diffOp P hP_cont hP_per).resolventSet :=
  (isResolventAt_wholeLineResolvent P hn hP_cont hP_per lam hmult).mem_resolventSet

/-- If `lam` lies outside `(quasiperiodicDiffOp P hP_cont (t : ℂ)).spectrum` for every
`t ∈ [0, 2π)` (`0 < n`), then `lam` belongs to `(diffOp P hP_cont hP_per).resolventSet`. -/
theorem mem_resolventSet_diffOp_of_forall_Ico_notMem_spectrum {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) {lam : ℂ}
    (hspec : ∀ t ∈ Ico (0 : ℝ) (2 * Real.pi),
      lam ∉ (quasiperiodicDiffOp P hP_cont (t : ℂ)).spectrum) :
    lam ∈ (diffOp P hP_cont hP_per).resolventSet := by
  refine mem_resolventSet_diffOp_of_forall_norm_ne_one P hn hP_cont hP_per fun μ hμ hnorm ↦ ?_
  obtain ⟨t, ht_mem, rfl⟩ := norm_eq_one_iff_exists_Ico_two_pi.mp hnorm
  exact hspec t ht_mem ((mem_spectrum_quasiperiodicDiffOp_iff P hn hP_cont (t : ℂ) lam).mpr
    (mem_floquetMultipliers_iff.mp hμ))

end HyperbolicWholeLineResolvent

/-! ### 2. Bloch–Floquet Spectral Union and Multiplier Characterizations -/

section BlochFloquetSpectrum

/-- Bloch–Floquet decomposition of the whole-line spectrum over `[0, 2π)` (`0 < n`):
`(diffOp P hP_cont hP_per).spectrum = ⋃ t ∈ [0, 2π), (quasiperiodicDiffOp P hP_cont t).spectrum`. -/
theorem diffOp_spectrum_eq_iUnion_Ico {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) :
    (diffOp P hP_cont hP_per).spectrum =
      ⋃ t ∈ Ico (0 : ℝ) (2 * Real.pi), (quasiperiodicDiffOp P hP_cont (t : ℂ)).spectrum := by
  ext lam; simp only [mem_iUnion, exists_prop]
  refine ⟨fun hlam ↦ ?_, fun ⟨t, _, ht_spec⟩ ↦ ?_⟩
  · by_contra! hnot
    exact (LinearPMap.mem_spectrum_iff _ _).mp hlam
      (mem_resolventSet_diffOp_of_forall_Ico_notMem_spectrum P hn hP_cont hP_per hnot)
  · refine mem_diffOp_spectrum_of_exists_multiplier P hn hP_cont hP_per ⟨t, ?_⟩
    exact mem_floquetMultipliers_iff.mpr
      ((mem_spectrum_quasiperiodicDiffOp_iff P hn hP_cont (t : ℂ) lam).mp ht_spec)

/-- Bloch–Floquet decomposition of the whole-line spectrum over all real quasimomenta (`0 < n`):
`(diffOp P hP_cont hP_per).spectrum = ⋃ t : ℝ, (quasiperiodicDiffOp P hP_cont t).spectrum`. -/
theorem diffOp_spectrum_eq_iUnion_real {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) :
    (diffOp P hP_cont hP_per).spectrum =
      ⋃ t : ℝ, (quasiperiodicDiffOp P hP_cont (t : ℂ)).spectrum := by
  rw [diffOp_spectrum_eq_iUnion_Ico P hn hP_cont hP_per]
  ext lam; simp only [mem_iUnion, exists_prop]
  refine ⟨fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩, fun ⟨t, ht⟩ ↦ ?_⟩
  obtain ⟨t₀, ht₀_mem, hexp⟩ := norm_eq_one_iff_exists_Ico_two_pi.mp (norm_exp_I_mul_ofReal t)
  refine ⟨t₀, ht₀_mem, ?_⟩
  rw [mem_spectrum_quasiperiodicDiffOp_iff P hn hP_cont (t₀ : ℂ) lam, hexp]
  exact (mem_spectrum_quasiperiodicDiffOp_iff P hn hP_cont (t : ℂ) lam).mp ht

/-- Floquet-multiplier characterization of the whole-line spectrum (`0 < n`):
`lam ∈ (diffOp P hP_cont hP_per).spectrum` if and only if `exp(i t) ∈ floquetMultipliers P lam`
for some real quasimomentum `t : ℝ`. -/
theorem mem_diffOp_spectrum_iff_exists_multiplier {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) (lam : ℂ) :
    lam ∈ (diffOp P hP_cont hP_per).spectrum ↔
      ∃ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) ∈ floquetMultipliers P lam := by
  rw [diffOp_spectrum_eq_iUnion_real P hn hP_cont hP_per, mem_iUnion]
  exact exists_congr fun t ↦ by
    rw [mem_spectrum_quasiperiodicDiffOp_iff P hn hP_cont (t : ℂ) lam, mem_floquetMultipliers_iff]

/-- Unit-circle Floquet-multiplier characterization of the whole-line spectrum (`0 < n`):
`lam ∈ (diffOp P hP_cont hP_per).spectrum` if and only if some `μ ∈ floquetMultipliers P lam`
satisfies `‖μ‖ = 1`. -/
theorem mem_diffOp_spectrum_iff_exists_norm_eq_one {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) (lam : ℂ) :
    lam ∈ (diffOp P hP_cont hP_per).spectrum ↔
      ∃ μ ∈ floquetMultipliers P lam, ‖μ‖ = 1 := by
  rw [mem_diffOp_spectrum_iff_exists_multiplier P hn hP_cont hP_per lam]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨_, ht, norm_exp_I_mul_ofReal t⟩, fun ⟨μ, hμ, hnorm⟩ ↦ ?_⟩
  obtain ⟨t, _, rfl⟩ := norm_eq_one_iff_exists_Ico_two_pi.mp hnorm
  exact ⟨t, hμ⟩

/-- Nontrivial Bloch-solution characterization of the whole-line spectrum (`0 < n`):
`lam ∈ (diffOp P hP_cont hP_per).spectrum` if and only if there exists a nonzero classical
solution `Ψ ∈ solSubmodule P lam`, a real quasimomentum `t : ℝ`, and a `1`-periodic envelope
`p : ℝ → Vec m` such that `Ψ x = exp(i t x) • p x` for all `x : ℝ`. -/
theorem mem_diffOp_spectrum_iff_exists_quasiperiodic_sol {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) (lam : ℂ) :
    lam ∈ (diffOp P hP_cont hP_per).spectrum ↔
      ∃ Ψ ∈ solSubmodule P lam, Ψ ≠ 0 ∧
        ∃ (t : ℝ) (p : ℝ → Vec m), Function.Periodic p 1 ∧
          ∀ x : ℝ, Ψ x = Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) • p x := by
  rw [mem_diffOp_spectrum_iff_exists_multiplier P hn hP_cont hP_per lam]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨Ψ, hΨ_mem, hΨ_ne, t, p, hp_per, hΨ_eq⟩ ↦
    ⟨t, (mem_floquetMultipliers_exp_iff_exists_periodic_sol hn hP_cont hP_per).mpr
      ⟨Ψ, hΨ_mem, hΨ_ne, p, hp_per, hΨ_eq⟩⟩⟩
  obtain ⟨Ψ, hΨ_mem, hΨ_ne, p, hp_per, hΨ_eq⟩ :=
    (mem_floquetMultipliers_exp_iff_exists_periodic_sol hn hP_cont hP_per).mp ht
  exact ⟨Ψ, hΨ_mem, hΨ_ne, t, p, hp_per, hΨ_eq⟩

end BlochFloquetSpectrum

end Papers.arxiv_2303_08703

end
