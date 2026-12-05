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

public import Papers.arxiv_2309_00093.WellPosedness.Operators
public import Papers.arxiv_2309_00093.WellPosedness.Stability

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Boundary Control Input Map, Mild State, and Dirichlet Observation

This module formalizes the input-to-state and state-to-output operators across all four Neumann
control / Dirichlet observation endpoint configurations (`ctrlAtOne obsAtOne : Bool`) on $(0, 1)$
for Alalabi and Morris (2023, `arXiv:2309.00093v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_00093.bdryVal`, `bdrySign`, `inputMap`, `restrictL2Time`, `shiftL2Time`,
  `mildState`, `outputMap`, `outputMap_eq_trace_of_mem_neumannDomain`, `outputMap_shift`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`): `\label{C0 generator}`
  (input-to-state and boundary observation maps for `\eqref{1}`--`\eqref{4}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2309_00093

/-! ### 4.1 Input-to-state map, restriction, shift, and mild state -/

/-- Endpoint coordinate in `[0, 1]`: `1` when `atOne = true`, `0` when `atOne = false`. -/
@[expose] def bdryVal (atOne : Bool) : ℝ := if atOne then 1 else 0

theorem bdryVal_def (atOne : Bool) : bdryVal atOne = if atOne then 1 else 0 := rfl

theorem bdryVal_mem_Icc (atOne : Bool) : bdryVal atOne ∈ Set.Icc (0 : ℝ) 1 := by
  cases atOne <;> simp [bdryVal]

/-- Boundary integration-by-parts sign: `+1` for Neumann actuation at `x = 1`, `-1` at `x = 0`. -/
@[expose] def bdrySign (ctrlAtOne : Bool) : ℝ := if ctrlAtOne then 1 else -1

theorem bdrySign_def (ctrlAtOne : Bool) : bdrySign ctrlAtOne = if ctrlAtOne then 1 else -1 := rfl

theorem bdrySign_sq (ctrlAtOne : Bool) : bdrySign ctrlAtOne ^ 2 = 1 := by
  cases ctrlAtOne <;> norm_num [bdrySign]

theorem abs_bdrySign (ctrlAtOne : Bool) : |bdrySign ctrlAtOne| = 1 := by
  cases ctrlAtOne <;> norm_num [bdrySign]

private lemma isFiniteMeasure_Ioo_bc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma memLp_Ioo_of_continuous_on (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioo a b)) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact hf.continuousOn
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma setIntegral_Ioo_eq_interval_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, f x = ∫ x in a..b, f x := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hab]

private lemma ae_imp_of_ae_restrict_Ioo_of_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo a b)] g) :
    ∀ᵐ x, x ∈ Ι a b → f x = g x := by
  rw [uIoc_of_le hab, ← ae_restrict_iff' measurableSet_Ioc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h

private lemma integrableOn_Ioc_of_L2Time {T : ℝ} {u : L2Time T} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    IntervalIntegrable (u : ℝ → ℝ) volume a b := by
  have hu : IntegrableOn (u : ℝ → ℝ) (Set.Ioc 0 T) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (Lp.memLp u).integrable one_le_two
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    (hu.mono_set (Set.Ioc_subset_Ioc ha hb))

private lemma inner_L2Time_eq {T : ℝ} (hT : 0 ≤ T) (f g : L2Time T) :
    ⟪f, g⟫_ℝ = ∫ s in (0 : ℝ)..T, f s * g s := by
  rw [L2.inner_def, setIntegral_Ioo_eq_interval_of_le hT]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma continuous_expKernel (lam T : ℝ) (rev : Bool) :
    Continuous fun s => Real.exp (lam * if rev then s else T - s) := by
  cases rev <;> dsimp <;> fun_prop

private def expKernelL2 (lam T : ℝ) (rev : Bool) : L2Time T :=
  (memLp_Ioo_of_continuous_on 0 T (continuous_expKernel lam T rev)).toLp
    (fun s => Real.exp (lam * (if rev then s else T - s)))

private lemma expKernelL2_coeFn_ae (lam T : ℝ) (rev : Bool) :
    (expKernelL2 lam T rev : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun s => Real.exp (lam * (if rev then s else T - s)) := by
  dsimp only [expKernelL2]; exact MemLp.coeFn_toLp _

private lemma inner_expKernelL2 {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) (rev : Bool) (u : L2Time T) :
    ⟪expKernelL2 lam T rev, u⟫_ℝ =
      ∫ s in (0 : ℝ)..T, Real.exp (lam * (if rev then s else T - s)) * u s := by
  rw [inner_L2Time_eq hT]
  refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo_of_le hT ?_)
  filter_upwards [expKernelL2_coeFn_ae lam T rev] with s hs
  rw [hs]

private lemma norm_sq_expKernelL2 {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) (rev : Bool) :
    ‖expKernelL2 lam T rev‖ ^ 2 = ∫ τ in (0 : ℝ)..T, Real.exp (2 * lam * τ) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_Ioo_bc 0 T
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  change ∫ s in Set.Ioo (0 : ℝ) T, ‖(expKernelL2 lam T rev : ℝ → ℝ) s‖ ^ 2 = _
  rw [setIntegral_Ioo_eq_interval_of_le hT]
  have hcongr : ∫ s in (0 : ℝ)..T, ‖(expKernelL2 lam T rev : ℝ → ℝ) s‖ ^ 2 =
      ∫ s in (0 : ℝ)..T, Real.exp (2 * lam * (if rev then s else T - s)) := by
    refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo_of_le hT ?_)
    filter_upwards [expKernelL2_coeFn_ae lam T rev] with s hs
    rw [hs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    congr 1; ring
  rw [hcongr]
  cases rev
  · simpa only [Bool.false_eq_true, ↓reduceIte, sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun τ => Real.exp (2 * lam * τ)) T
        (a := 0) (b := T)
  · simp

private def inputCoeffBound (M T : ℝ) (n : ℕ) : ℝ :=
  2 * Real.exp (2 * M * max T 0) *
    if n = 0 then max T 0 else 1 / (2 * ((n : ℝ) * Real.pi) ^ 2)

private lemma inputCoeffBound_nonneg (M T : ℝ) (n : ℕ) : 0 ≤ inputCoeffBound M T n := by
  dsimp only [inputCoeffBound]; split_ifs <;> positivity

private lemma inputCoeffBound_mono {M t T : ℝ} (hM0 : 0 ≤ M) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (n : ℕ) : inputCoeffBound M t n ≤ inputCoeffBound M T n := by
  dsimp only [inputCoeffBound]
  rw [max_eq_left ht0, max_eq_left (ht0.trans htT)]
  refine mul_le_mul ?_ ?_ (by split_ifs <;> positivity) (by positivity)
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    exact mul_le_mul_of_nonneg_left htT (by positivity)
  · split_ifs
    · exact htT
    · exact le_rfl

private lemma summable_inputCoeffBound (M T : ℝ) : Summable (inputCoeffBound M T) := by
  have hinv : Summable fun n : ℕ => 1 / (2 * ((n : ℝ) * Real.pi) ^ 2) := by
    have hbase : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.2 one_lt_two
    have heq : (fun n : ℕ => 1 / (2 * ((n : ℝ) * Real.pi) ^ 2)) =
        fun n : ℕ => (1 / (2 * Real.pi ^ 2)) * ((1 : ℝ) / (n : ℝ) ^ 2) := by
      ext n; ring
    rw [heq]; exact hbase.mul_left _
  have htail : Summable fun n : ℕ =>
      if n = 0 then max T 0 else 1 / (2 * ((n : ℝ) * Real.pi) ^ 2) := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa [Nat.succ_ne_zero] using (summable_nat_add_iff 1).mpr hinv
  exact htail.mul_left _

private lemma integral_exp_double_eigenvalue_le (ρ α β γ : ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ n : ℕ, coupledEigenvalue ρ α β γ n ≤ M - ((n : ℝ) * Real.pi) ^ 2)
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    2 * ∫ τ in (0 : ℝ)..T, Real.exp (2 * coupledEigenvalue ρ α β γ n * τ) ≤
      inputCoeffBound M T n := by
  have hbound : ∫ τ in (0 : ℝ)..T, Real.exp (2 * coupledEigenvalue ρ α β γ n * τ) ≤
      Real.exp (2 * M * T) * if n = 0 then T else 1 / (2 * ((n : ℝ) * Real.pi) ^ 2) := by
    by_cases hn : n = 0
    · subst hn
      have hle : ∀ τ ∈ Set.Icc (0 : ℝ) T,
          Real.exp (2 * coupledEigenvalue ρ α β γ 0 * τ) ≤ Real.exp (2 * M * T) := fun τ hτ => by
        refine Real.exp_le_exp.mpr ?_
        have hlam := hM 0
        simp only [Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, sub_zero] at hlam
        nlinarith [hτ.1, hτ.2]
      calc ∫ τ in (0 : ℝ)..T, Real.exp (2 * coupledEigenvalue ρ α β γ 0 * τ)
          ≤ ∫ _ in (0 : ℝ)..T, Real.exp (2 * M * T) :=
            intervalIntegral.integral_mono_on hT
              ((by fun_prop : Continuous fun τ =>
                Real.exp (2 * coupledEigenvalue ρ α β γ 0 * τ)).intervalIntegrable 0 T)
              (continuous_const.intervalIntegrable 0 T) hle
        _ = Real.exp (2 * M * T) * T := by simp [mul_comm]
    · set c : ℝ := 2 * ((n : ℝ) * Real.pi) ^ 2
      have hc : 0 < c := by positivity [Nat.pos_of_ne_zero hn, Real.pi_pos]
      have hle : ∀ τ ∈ Set.Icc (0 : ℝ) T,
          Real.exp (2 * coupledEigenvalue ρ α β γ n * τ) ≤
            Real.exp (2 * M * T) * Real.exp (-c * τ) := fun τ hτ => by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hlam := hM n
        have hMT : 2 * M * τ ≤ 2 * M * T := mul_le_mul_of_nonneg_left hτ.2 (by positivity)
        nlinarith [hτ.1]
      have hint_exp : ∫ τ in (0 : ℝ)..T, Real.exp (-c * τ) = (1 - Real.exp (-c * T)) / c := by
        have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T,
            HasDerivAt (fun τ => -(1 / c) * Real.exp (-c * τ)) (Real.exp (-c * x)) x :=
          fun x _ => by
            have hd := ((hasDerivAt_id x).const_mul (-c)).exp.const_mul (-(1 / c))
            refine hd.congr_deriv ?_; simp only [id_eq, mul_one]; field_simp [hc.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun τ => Real.exp (-c * τ)).intervalIntegrable 0 T)]
        simp only [mul_zero, Real.exp_zero]; ring
      have hint_le : ∫ τ in (0 : ℝ)..T, Real.exp (-c * τ) ≤ 1 / c := by
        rw [hint_exp]
        exact div_le_div_of_nonneg_right (sub_le_self 1 (Real.exp_pos _).le) hc.le
      simp only [hn, ↓reduceIte]
      calc ∫ τ in (0 : ℝ)..T, Real.exp (2 * coupledEigenvalue ρ α β γ n * τ)
          ≤ ∫ τ in (0 : ℝ)..T, Real.exp (2 * M * T) * Real.exp (-c * τ) :=
            intervalIntegral.integral_mono_on hT
              ((by fun_prop : Continuous fun τ =>
                Real.exp (2 * coupledEigenvalue ρ α β γ n * τ)).intervalIntegrable 0 T)
              ((by fun_prop : Continuous fun τ =>
                Real.exp (2 * M * T) * Real.exp (-c * τ)).intervalIntegrable 0 T) hle
        _ = Real.exp (2 * M * T) * ∫ τ in (0 : ℝ)..T, Real.exp (-c * τ) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ Real.exp (2 * M * T) * (1 / c) :=
            mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
  have hmax : max T 0 = T := max_eq_left hT
  have h2 := mul_le_mul_of_nonneg_left hbound zero_le_two
  rw [← mul_assoc] at h2
  refine h2.trans_eq ?_
  dsimp only [inputCoeffBound]; rw [hmax]

private lemma memℓp_two_of_le_mul {f : ℕ → ℝ} {b : ℕ → ℝ} (hb : Summable b) (K : ℝ)
    (hle : ∀ n, (f n) ^ 2 ≤ b n * K) : Memℓp f 2 := by
  have hsum : Summable fun n => ‖f n‖ ^ (2 : ℝ≥0∞).toReal := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle (hb.mul_right K)
  exact (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr hsum

private def expFourierCoeff (ρ α β γ : ℝ) (atOne : Bool) (sign : ℝ) (rev : Bool) (T : ℝ)
    (u : L2Time T) (n : ℕ) : ℝ :=
  if 0 ≤ T then sign * cosineMode n (bdryVal atOne) *
    ⟪expKernelL2 (coupledEigenvalue ρ α β γ n) T rev, u⟫_ℝ else 0

private lemma expFourierCoeff_sq_le (ρ α β γ : ℝ) (atOne : Bool) (sign : ℝ) (hsign : sign ^ 2 = 1)
    (rev : Bool) (T : ℝ) (u : L2Time T) (n : ℕ) :
    let M := (exists_upper_bound_coupledEigenvalue ρ α β γ).choose
    (expFourierCoeff ρ α β γ atOne sign rev T u n) ^ 2 ≤ inputCoeffBound M T n * ‖u‖ ^ 2 := by
  set M := (exists_upper_bound_coupledEigenvalue ρ α β γ).choose
  have hM0 := (exists_upper_bound_coupledEigenvalue ρ α β γ).choose_spec.1
  have hM := (exists_upper_bound_coupledEigenvalue ρ α β γ).choose_spec.2
  dsimp only [expFourierCoeff]
  split_ifs with hT
  · have hinner := abs_real_inner_le_norm (expKernelL2 (coupledEigenvalue ρ α β γ n) T rev) u
    have hmode : cosineMode n (bdryVal atOne) ^ 2 ≤ 2 := by
      rw [← sq_abs]
      have hle := pow_le_pow_left₀ (abs_nonneg _) (abs_cosineMode_le n (bdryVal atOne)) 2
      simpa [Real.sq_sqrt zero_le_two] using hle
    have h1 : (sign * cosineMode n (bdryVal atOne) *
        ⟪expKernelL2 (coupledEigenvalue ρ α β γ n) T rev, u⟫_ℝ) ^ 2 ≤
        2 * ‖expKernelL2 (coupledEigenvalue ρ α β γ n) T rev‖ ^ 2 * ‖u‖ ^ 2 := by
      have hsq_in : ⟪expKernelL2 (coupledEigenvalue ρ α β γ n) T rev, u⟫_ℝ ^ 2 ≤
          ‖expKernelL2 (coupledEigenvalue ρ α β γ n) T rev‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [← sq_abs ⟪_, u⟫_ℝ, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hinner 2
      calc (sign * cosineMode n (bdryVal atOne) * ⟪_, u⟫_ℝ) ^ 2
          = sign ^ 2 * cosineMode n (bdryVal atOne) ^ 2 * ⟪_, u⟫_ℝ ^ 2 := by ring
        _ = cosineMode n (bdryVal atOne) ^ 2 * ⟪_, u⟫_ℝ ^ 2 := by rw [hsign, one_mul]
        _ ≤ 2 * (‖expKernelL2 (coupledEigenvalue ρ α β γ n) T rev‖ ^ 2 * ‖u‖ ^ 2) :=
            mul_le_mul hmode hsq_in (sq_nonneg _) zero_le_two
        _ = _ := by ring
    rw [norm_sq_expKernelL2 hT] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (integral_exp_double_eigenvalue_le ρ α β γ hM0 hM hT n) (sq_nonneg _))
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (inputCoeffBound_nonneg M T n) (sq_nonneg _)

private lemma expFourierCoeff_memℓp (ρ α β γ : ℝ) (atOne : Bool) (sign : ℝ) (hsign : sign ^ 2 = 1)
    (rev : Bool) (T : ℝ) (u : L2Time T) :
    Memℓp (expFourierCoeff ρ α β γ atOne sign rev T u) 2 :=
  memℓp_two_of_le_mul (summable_inputCoeffBound _ T) (‖u‖ ^ 2)
    (expFourierCoeff_sq_le ρ α β γ atOne sign hsign rev T u)

private noncomputable def expFourierLinear (ρ α β γ : ℝ) (atOne : Bool) (sign : ℝ)
    (hsign : sign ^ 2 = 1) (rev : Bool) (T : ℝ) : L2Time T →ₗ[ℝ] L2Unit where
  toFun u :=
    cosineBasis.repr.symm ⟨expFourierCoeff ρ α β γ atOne sign rev T u,
      expFourierCoeff_memℓp ρ α β γ atOne sign hsign rev T u⟩
  map_add' u v := by
    apply cosineBasis.repr.injective; ext n
    rw [map_add, lp.coeFn_add, Pi.add_apply, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    change expFourierCoeff ρ α β γ atOne sign rev T (u + v) n =
      expFourierCoeff ρ α β γ atOne sign rev T u n +
      expFourierCoeff ρ α β γ atOne sign rev T v n
    simp only [expFourierCoeff]
    split_ifs <;> simp [inner_add_right, mul_add]
  map_smul' c u := by
    apply cosineBasis.repr.injective; ext n
    rw [RingHom.id_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    change expFourierCoeff ρ α β γ atOne sign rev T (c • u) n =
      c * expFourierCoeff ρ α β γ atOne sign rev T u n
    simp only [expFourierCoeff]
    split_ifs <;> simp [inner_smul_right]; ring

private def expFourierL2Map (ρ α β γ : ℝ) (atOne : Bool) (sign : ℝ) (hsign : sign ^ 2 = 1)
    (rev : Bool) (T : ℝ) : L2Time T →L[ℝ] L2Unit :=
  let M := (exists_upper_bound_coupledEigenvalue ρ α β γ).choose
  let C : ℝ := Real.sqrt (∑' n : ℕ, inputCoeffBound M T n)
  LinearMap.mkContinuous (expFourierLinear ρ α β γ atOne sign hsign rev T) C fun u => by
    have hC0 : 0 ≤ C := Real.sqrt_nonneg _
    have hnorm_sq :
        ‖expFourierLinear ρ α β γ atOne sign hsign rev T u‖ ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2 := by
      rw [norm_sq_eq_tsum_cosineCoeff]
      have hcoeff : ∀ n : ℕ, cosineCoeff (expFourierLinear ρ α β γ atOne sign hsign rev T u) n =
          expFourierCoeff ρ α β γ atOne sign rev T u n := fun n => by
        rw [← cosineBasis_repr_apply]
        simp only [expFourierLinear, LinearMap.coe_mk, AddHom.coe_mk,
          LinearIsometryEquiv.apply_symm_apply]
      simp_rw [hcoeff]
      have hC_sq : C ^ 2 = ∑' n : ℕ, inputCoeffBound M T n :=
        Real.sq_sqrt (tsum_nonneg fun _ => inputCoeffBound_nonneg M T _)
      rw [hC_sq, ← tsum_mul_right]
      exact Summable.tsum_le_tsum (expFourierCoeff_sq_le ρ α β γ atOne sign hsign rev T u)
        (memℓp_two_summable (expFourierCoeff_memℓp ρ α β γ atOne sign hsign rev T u))
        ((summable_inputCoeffBound M T).mul_right _)
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _)), mul_pow]
    exact hnorm_sq

/-- Admissible boundary input-to-state map `Φ_T : L^2(0, T) →L[ℝ] L^2(0, 1)` for Neumann control
at `x = 1` (`ctrlAtOne = true`) or `x = 0` (`ctrlAtOne = false`). -/
def inputMap (ρ α β γ : ℝ) (_hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ctrlAtOne : Bool) (T : ℝ) : L2Time T →L[ℝ] L2Unit :=
  expFourierL2Map ρ α β γ ctrlAtOne (bdrySign ctrlAtOne) (bdrySign_sq ctrlAtOne) false T

@[simp]
theorem cosineCoeff_inputMap (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ctrlAtOne : Bool) {T : ℝ} (hT : 0 ≤ T) (u : L2Time T) (n : ℕ) :
    cosineCoeff (inputMap ρ α β γ hγ ctrlAtOne T u) n =
      bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) *
        ∫ s in (0 : ℝ)..T, Real.exp (coupledEigenvalue ρ α β γ n * (T - s)) * u s := by
  rw [← cosineBasis_repr_apply, inputMap, expFourierL2Map]
  simp only [LinearMap.mkContinuous_apply, expFourierLinear, LinearMap.coe_mk, AddHom.coe_mk,
    LinearIsometryEquiv.apply_symm_apply, expFourierCoeff, hT, ↓reduceIte,
    inner_expKernelL2 hT, Bool.false_eq_true]

theorem norm_inputMap_le (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ctrlAtOne : Bool) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : L2Time T, ‖inputMap ρ α β γ hγ ctrlAtOne T u‖ ≤ C * ‖u‖ :=
  ⟨‖inputMap ρ α β γ hγ ctrlAtOne T‖, norm_nonneg _,
    fun u => (inputMap ρ α β γ hγ ctrlAtOne T).le_opNorm u⟩

private lemma restrictL2Time_memLp {t T : ℝ} (htT : t ≤ T) (u : L2Time T) :
    MemLp (u : ℝ → ℝ) 2 (volume.restrict (Set.Ioo (0 : ℝ) t)) :=
  (Lp.memLp u).mono_measure
    (Measure.restrict_mono (Set.Ioo_subset_Ioo (le_refl (0 : ℝ)) htT) le_rfl)

private noncomputable def restrictL2TimeLinear {t T : ℝ} (htT : t ≤ T) :
    L2Time T →ₗ[ℝ] L2Time t where
  toFun u := (restrictL2Time_memLp htT u).toLp u
  map_add' u v := by
    let fuv := (restrictL2Time_memLp htT (u + v)).toLp ((u + v : L2Time T) : ℝ → ℝ)
    let fu := (restrictL2Time_memLp htT u).toLp (u : ℝ → ℝ)
    let fv := (restrictL2Time_memLp htT v).toLp (v : ℝ → ℝ)
    change fuv = fu + fv
    apply Lp.ext
    have hq : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) T),
        ((u + v : L2Time T) : ℝ → ℝ) s = (u : ℝ → ℝ) s + (v : ℝ → ℝ) s :=
      (Lp.coeFn_add u v).mono fun _ h => h
    have hq_res := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo (le_refl (0 : ℝ)) htT) hq
    have hadd_lp : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) t),
        ((fu + fv : L2Time t) : ℝ → ℝ) s = (fu : ℝ → ℝ) s + (fv : ℝ → ℝ) s :=
      (Lp.coeFn_add fu fv).mono fun _ h => h
    filter_upwards [(restrictL2Time_memLp htT (u + v)).coeFn_toLp,
      (restrictL2Time_memLp htT u).coeFn_toLp,
      (restrictL2Time_memLp htT v).coeFn_toLp, hq_res, hadd_lp] with s huv hu hv hadd hadd2
    rw [hadd2, huv, hu, hv, hadd]
  map_smul' c u := by
    let fcu := (restrictL2Time_memLp htT (c • u)).toLp ((c • u : L2Time T) : ℝ → ℝ)
    let fu := (restrictL2Time_memLp htT u).toLp (u : ℝ → ℝ)
    rw [RingHom.id_apply]
    change fcu = c • fu
    apply Lp.ext
    have hq : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) T),
        ((c • u : L2Time T) : ℝ → ℝ) s = c * (u : ℝ → ℝ) s :=
      (Lp.coeFn_smul c u).mono fun _ h => by simpa only [Pi.smul_apply, smul_eq_mul] using h
    have hq_res := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo (le_refl (0 : ℝ)) htT) hq
    have hsm_lp : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) t),
        ((c • fu : L2Time t) : ℝ → ℝ) s = c * (fu : ℝ → ℝ) s :=
      (Lp.coeFn_smul c fu).mono fun _ h => by simpa only [Pi.smul_apply, smul_eq_mul] using h
    filter_upwards [(restrictL2Time_memLp htT (c • u)).coeFn_toLp,
      (restrictL2Time_memLp htT u).coeFn_toLp, hq_res, hsm_lp] with s hcu hu hsm hsm2
    rw [hsm2, hcu, hu, hsm]

/-- Time restriction `L^2(0, T) →L[ℝ] L^2(0, t)` for `t ≤ T`. -/
def restrictL2Time {t T : ℝ} (htT : t ≤ T) : L2Time T →L[ℝ] L2Time t :=
  LinearMap.mkContinuous (restrictL2TimeLinear htT) 1 fun u => by
    rw [one_mul]
    change ‖(restrictL2Time_memLp htT u).toLp u‖ ≤ ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
      (eLpNorm_mono_measure _ (Measure.restrict_mono
        (Set.Ioo_subset_Ioo (le_refl (0 : ℝ)) htT) le_rfl))

theorem norm_restrictL2Time_le {t T : ℝ} (htT : t ≤ T) (u : L2Time T) :
    ‖restrictL2Time htT u‖ ≤ ‖u‖ := by
  have hle := (restrictL2Time htT).le_opNorm u
  have hop : ‖restrictL2Time htT‖ ≤ 1 := by
    dsimp only [restrictL2Time]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  nlinarith [norm_nonneg u]

theorem restrictL2Time_coeFn_ae {t T : ℝ} (htT : t ≤ T) (u : L2Time T) :
    (restrictL2Time htT u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) t)] u := by
  dsimp only [restrictL2Time]
  rw [LinearMap.mkContinuous_apply]
  dsimp only [restrictL2TimeLinear]
  exact (restrictL2Time_memLp htT u).coeFn_toLp

private lemma shiftL2Time_memLp {t h T : ℝ} (_ht : 0 ≤ t) (hthT : t + h ≤ T) (u : L2Time T) :
    MemLp (fun r => (u : ℝ → ℝ) (t + r)) 2 (volume.restrict (Set.Ioo (0 : ℝ) h)) := by
  have hsub : (fun r => t + r) ⁻¹' Set.Ioo (0 : ℝ) T ⊇ Set.Ioo (0 : ℝ) h := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmp := (measurePreserving_add_left volume t).restrict_preimage
    (s := Set.Ioo (0 : ℝ) T) measurableSet_Ioo
  exact ((Lp.memLp u).comp_measurePreserving hmp).mono_measure
    (Measure.restrict_mono hsub le_rfl)

private lemma shiftL2Time_add_ae {t h T : ℝ} (ht : 0 ≤ t) (hthT : t + h ≤ T)
    (u v : L2Time T) :
    (fun r => ((u + v : L2Time T) : ℝ → ℝ) (t + r)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) h)]
      fun r => (u : ℝ → ℝ) (t + r) + (v : ℝ → ℝ) (t + r) := by
  have hsub : (fun r => t + r) ⁻¹' Set.Ioo (0 : ℝ) T ⊇ Set.Ioo (0 : ℝ) h := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmp := (measurePreserving_add_left volume t).restrict_preimage
    (s := Set.Ioo (0 : ℝ) T) measurableSet_Ioo
  have hq : ∀ᵐ x ∂volume.restrict ((fun r => t + r) ⁻¹' Set.Ioo (0 : ℝ) T),
      ((u + v : L2Time T) : ℝ → ℝ) (t + x) = (u : ℝ → ℝ) (t + x) + (v : ℝ → ℝ) (t + x) :=
    (hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add u v)).mono fun _ hx => hx
  exact ae_restrict_of_ae_restrict_of_subset hsub hq

private lemma shiftL2Time_smul_ae {t h T : ℝ} (ht : 0 ≤ t) (hthT : t + h ≤ T)
    (c : ℝ) (u : L2Time T) :
    (fun r => ((c • u : L2Time T) : ℝ → ℝ) (t + r)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) h)]
      fun r => c * (u : ℝ → ℝ) (t + r) := by
  have hsub : (fun r => t + r) ⁻¹' Set.Ioo (0 : ℝ) T ⊇ Set.Ioo (0 : ℝ) h := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmp := (measurePreserving_add_left volume t).restrict_preimage
    (s := Set.Ioo (0 : ℝ) T) measurableSet_Ioo
  have hq : ∀ᵐ x ∂volume.restrict ((fun r => t + r) ⁻¹' Set.Ioo (0 : ℝ) T),
      ((c • u : L2Time T) : ℝ → ℝ) (t + x) = c * (u : ℝ → ℝ) (t + x) :=
    (hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c u)).mono fun _ hx => by
      simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] using hx
  exact ae_restrict_of_ae_restrict_of_subset hsub hq

private noncomputable def shiftL2TimeLinear {t h T : ℝ} (ht : 0 ≤ t) (hthT : t + h ≤ T) :
    L2Time T →ₗ[ℝ] L2Time h where
  toFun u := (shiftL2Time_memLp ht hthT u).toLp (fun r => (u : ℝ → ℝ) (t + r))
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(shiftL2Time_memLp ht hthT (u + v)).coeFn_toLp,
      (shiftL2Time_memLp ht hthT u).coeFn_toLp, (shiftL2Time_memLp ht hthT v).coeFn_toLp,
      shiftL2Time_add_ae ht hthT u v,
      Lp.coeFn_add ((shiftL2Time_memLp ht hthT u).toLp (fun r => (u : ℝ → ℝ) (t + r)))
        ((shiftL2Time_memLp ht hthT v).toLp (fun r => (v : ℝ → ℝ) (t + r)))]
      with r huv hu hv hadd hadd2
    rw [hadd2, Pi.add_apply, huv, hu, hv, hadd]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(shiftL2Time_memLp ht hthT (c • u)).coeFn_toLp,
      (shiftL2Time_memLp ht hthT u).coeFn_toLp, shiftL2Time_smul_ae ht hthT c u,
      Lp.coeFn_smul c ((shiftL2Time_memLp ht hthT u).toLp (fun r => (u : ℝ → ℝ) (t + r)))]
      with r hcu hu hsm hsm2
    rw [RingHom.id_apply, hsm2, Pi.smul_apply, smul_eq_mul, hcu, hu, hsm]

/-- Left time shift `u ↦ (r ↦ u (t + r))` as a contraction `L^2(0, T) →L[ℝ] L^2(0, h)`. -/
def shiftL2Time {t h T : ℝ} (ht : 0 ≤ t) (_hh : 0 ≤ h) (hthT : t + h ≤ T) :
    L2Time T →L[ℝ] L2Time h :=
  LinearMap.mkContinuous (shiftL2TimeLinear ht hthT) 1 fun u => by
    have hsub : (fun r => t + r) ⁻¹' Set.Ioo (0 : ℝ) T ⊇ Set.Ioo (0 : ℝ) h := fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hmp := (measurePreserving_add_left volume t).restrict_preimage
      (s := Set.Ioo (0 : ℝ) T) measurableSet_Ioo
    rw [one_mul]
    change ‖(shiftL2Time_memLp ht hthT u).toLp (fun r => (u : ℝ → ℝ) (t + r))‖ ≤ ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
    have h1 : eLpNorm (fun r => (u : ℝ → ℝ) (t + r)) 2 (volume.restrict (Set.Ioo (0 : ℝ) h)) ≤
        eLpNorm (fun r => (u : ℝ → ℝ) (t + r)) 2
          (volume.restrict ((fun r => t + r) ⁻¹' Set.Ioo (0 : ℝ) T)) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
    have h2 : eLpNorm ((u : ℝ → ℝ) ∘ fun r => t + r) 2
        (volume.restrict ((fun r => t + r) ⁻¹' Set.Ioo (0 : ℝ) T)) =
        eLpNorm (u : ℝ → ℝ) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u) hmp
    exact h1.trans_eq h2

theorem shiftL2Time_coeFn_ae {t h T : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (hthT : t + h ≤ T)
    (u : L2Time T) :
    (shiftL2Time ht hh hthT u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) h)]
      fun r => (u : ℝ → ℝ) (t + r) := by
  dsimp only [shiftL2Time]
  rw [LinearMap.mkContinuous_apply]
  dsimp only [shiftL2TimeLinear]
  exact (shiftL2Time_memLp ht hthT u).coeFn_toLp

/-- Mild state trajectory `w(t) = S(t) w₀ + Φ_t(u|_{[0,t]})` on `[0, T]`, clamped to `[0, T]`
outside `[0, T]` when `0 ≤ T`. -/
def mildState (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ctrlAtOne : Bool) (w₀ : L2Unit) {T : ℝ} (u : L2Time T) (t : ℝ) : L2Unit :=
  if _ : 0 ≤ T then
    let t' := min (max t 0) T
    (coupledSemigroup ρ α β γ hγ).realOperator t' w₀ +
      inputMap ρ α β γ hγ ctrlAtOne t' (restrictL2Time (min_le_right _ T) u)
  else w₀

private lemma inputMap_restrict_congr (ρ α β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (ctrlAtOne : Bool)
    {t₁ t₂ T : ℝ} (ht : t₁ = t₂) (h1 : t₁ ≤ T) (h2 : t₂ ≤ T) (u : L2Time T) :
    inputMap ρ α β γ hγ ctrlAtOne t₁ (restrictL2Time h1 u) =
      inputMap ρ α β γ hγ ctrlAtOne t₂ (restrictL2Time h2 u) := by
  subst ht; rfl

/-- Unfolding formula for `mildState` at any time `t ∈ [0, T]`. -/
theorem mildState_eq_of_mem_Icc (ρ α β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (ctrlAtOne : Bool) (w₀ : L2Unit)
    {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (u : L2Time T) :
    mildState ρ α β γ hγ ctrlAtOne w₀ u t =
      (coupledSemigroup ρ α β γ hγ).realOperator t w₀ +
        inputMap ρ α β γ hγ ctrlAtOne t (restrictL2Time htT u) := by
  have hT : 0 ≤ T := ht0.trans htT
  have ht' : min (max t 0) T = t := by rw [max_eq_left ht0, min_eq_left htT]
  rw [mildState]; split_ifs
  dsimp only
  congr 1
  · rw [ht']
  · exact inputMap_restrict_congr ρ α β γ hγ ctrlAtOne ht' (min_le_right _ T) htT u

theorem cosineCoeff_mildState (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ctrlAtOne : Bool) (w₀ : L2Unit) {T : ℝ} (u : L2Time T) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : t ≤ T) (n : ℕ) :
    cosineCoeff (mildState ρ α β γ hγ ctrlAtOne w₀ u t) n =
      Real.exp (coupledEigenvalue ρ α β γ n * t) * cosineCoeff w₀ n +
        bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) *
          ∫ s in (0 : ℝ)..t, Real.exp (coupledEigenvalue ρ α β γ n * (t - s)) * u s := by
  rw [mildState_eq_of_mem_Icc ρ α β γ hγ ctrlAtOne w₀ ht0 htT u, cosineCoeff_add,
    coupledSemigroup_realOperator_cosineCoeff ρ α β γ hγ ht0, cosineCoeff_inputMap (hT := ht0)]
  congr 2
  refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo_of_le ht0 ?_)
  filter_upwards [restrictL2Time_coeFn_ae htT u] with s hs
  rw [hs]

@[simp]
theorem mildState_zero (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ctrlAtOne : Bool) (w₀ : L2Unit) {T : ℝ} (hT : 0 ≤ T) (u : L2Time T) :
    mildState ρ α β γ hγ ctrlAtOne w₀ u 0 = w₀ := by
  apply cosineBasis.repr.injective; ext n
  rw [cosineBasis_repr_apply, cosineBasis_repr_apply,
    cosineCoeff_mildState (ρ := ρ) (α := α) (β := β) (γ := γ) (hγ := hγ)
      (ctrlAtOne := ctrlAtOne) (w₀ := w₀) (ht0 := le_rfl) (htT := hT)]
  simp

/-- Semigroup/input transition property (cocycle law) for the controlled mild state. -/
theorem mildState_add (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ctrlAtOne : Bool) (w₀ : L2Unit) {T : ℝ} (u : L2Time T) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (htsT : t + s ≤ T) :
    mildState ρ α β γ hγ ctrlAtOne w₀ u (t + s) =
      (coupledSemigroup ρ α β γ hγ).realOperator s
        (mildState ρ α β γ hγ ctrlAtOne w₀ u t) +
        inputMap ρ α β γ hγ ctrlAtOne s (shiftL2Time ht hs htsT u) := by
  apply cosineBasis.repr.injective; ext n
  rw [cosineBasis_repr_apply, cosineBasis_repr_apply,
    cosineCoeff_mildState (ρ := ρ) (α := α) (β := β) (γ := γ) (hγ := hγ)
      (ctrlAtOne := ctrlAtOne) (w₀ := w₀) (ht0 := add_nonneg ht hs) (htT := htsT),
    cosineCoeff_add, coupledSemigroup_realOperator_cosineCoeff ρ α β γ hγ hs,
    cosineCoeff_mildState (ρ := ρ) (α := α) (β := β) (γ := γ) (hγ := hγ)
      (ctrlAtOne := ctrlAtOne) (w₀ := w₀) (ht0 := ht) (htT := by linarith),
    cosineCoeff_inputMap (ρ := ρ) (α := α) (β := β) (γ := γ) (hγ := hγ)
      (ctrlAtOne := ctrlAtOne) (hT := hs)]
  have hc_cont :
      Continuous (fun r => Real.exp (coupledEigenvalue ρ α β γ n * (t + s - r))) := by
    fun_prop
  have hint_left : IntervalIntegrable
      (fun r => Real.exp (coupledEigenvalue ρ α β γ n * (t + s - r)) * u r) volume 0 t := by
    simpa only [mul_comm] using
      (integrableOn_Ioc_of_L2Time le_rfl ht (by linarith)).mul_continuousOn hc_cont.continuousOn
  have hint_right : IntervalIntegrable
      (fun r => Real.exp (coupledEigenvalue ρ α β γ n * (t + s - r)) * u r) volume t (t + s) := by
    simpa only [mul_comm] using
      (integrableOn_Ioc_of_L2Time ht (by linarith) htsT).mul_continuousOn hc_cont.continuousOn
  have hsplit : ∫ r in (0 : ℝ)..t + s,
      Real.exp (coupledEigenvalue ρ α β γ n * (t + s - r)) * u r =
      Real.exp (coupledEigenvalue ρ α β γ n * s) *
        (∫ r in (0 : ℝ)..t, Real.exp (coupledEigenvalue ρ α β γ n * (t - r)) * u r) +
      ∫ r in (0 : ℝ)..s, Real.exp (coupledEigenvalue ρ α β γ n * (s - r)) *
        (shiftL2Time ht hs htsT u : ℝ → ℝ) r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
    congr 1
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    · have hcomp := intervalIntegral.integral_comp_add_left
        (fun r => Real.exp (coupledEigenvalue ρ α β γ n * (t + s - r)) * u r) t
        (a := 0) (b := s)
      rw [add_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo_of_le hs ?_)
      filter_upwards [shiftL2Time_coeFn_ae ht hs htsT u] with r hr
      rw [hr, show t + s - (t + r) = s - r by ring]
  have hexp_st : Real.exp (coupledEigenvalue ρ α β γ n * s) *
      Real.exp (coupledEigenvalue ρ α β γ n * t) =
      Real.exp (coupledEigenvalue ρ α β γ n * (t + s)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← hexp_st]; ring

private lemma norm_inputMap_restrict_le (ρ α β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (ctrlAtOne : Bool)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ n : ℕ, coupledEigenvalue ρ α β γ n ≤ M - ((n : ℝ) * Real.pi) ^ 2)
    {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (u : L2Time T) :
    ‖inputMap ρ α β γ hγ ctrlAtOne t (restrictL2Time htT u)‖ ≤
      Real.sqrt (∑' n : ℕ, inputCoeffBound M T n) * ‖u‖ := by
  let C₂ := Real.sqrt (∑' n : ℕ, inputCoeffBound M T n)
  have hsq : ‖inputMap ρ α β γ hγ ctrlAtOne t (restrictL2Time htT u)‖ ^ 2 ≤ C₂ ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sq_eq_tsum_cosineCoeff,
      Real.sq_sqrt (tsum_nonneg fun _ => inputCoeffBound_nonneg M T _), ← tsum_mul_right]
    have hterm : ∀ n : ℕ,
        (cosineCoeff (inputMap ρ α β γ hγ ctrlAtOne t (restrictL2Time htT u)) n) ^ 2 ≤
          inputCoeffBound M T n * ‖u‖ ^ 2 := fun n => by
      rw [cosineCoeff_inputMap (hT := ht0)]
      have hres : ‖restrictL2Time htT u‖ ≤ ‖u‖ := norm_restrictL2Time_le htT u
      have hker : ∫ s in (0 : ℝ)..t,
          Real.exp (coupledEigenvalue ρ α β γ n * (t - s)) * (restrictL2Time htT u : ℝ → ℝ) s =
          ⟪expKernelL2 (coupledEigenvalue ρ α β γ n) t false, restrictL2Time htT u⟫_ℝ := by
        rw [inner_expKernelL2 ht0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hker]
      have hinner := abs_real_inner_le_norm
        (expKernelL2 (coupledEigenvalue ρ α β γ n) t false) (restrictL2Time htT u)
      have hmode : cosineMode n (bdryVal ctrlAtOne) ^ 2 ≤ 2 := by
        rw [← sq_abs]
        simpa [Real.sq_sqrt zero_le_two] using
          pow_le_pow_left₀ (abs_nonneg _) (abs_cosineMode_le n (bdryVal ctrlAtOne)) 2
      have h1 : (bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) *
          ⟪expKernelL2 (coupledEigenvalue ρ α β γ n) t false, restrictL2Time htT u⟫_ℝ) ^ 2 ≤
          2 * ‖expKernelL2 (coupledEigenvalue ρ α β γ n) t false‖ ^ 2 * ‖u‖ ^ 2 := by
        have hsq_in : ⟪expKernelL2 (coupledEigenvalue ρ α β γ n) t false,
            restrictL2Time htT u⟫_ℝ ^ 2 ≤
            ‖expKernelL2 (coupledEigenvalue ρ α β γ n) t false‖ ^ 2 * ‖u‖ ^ 2 := by
          rw [← sq_abs ⟪_, _⟫_ℝ, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (hinner.trans (mul_le_mul_of_nonneg_left hres (norm_nonneg _))) 2
        calc (bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) * ⟪_, _⟫_ℝ) ^ 2
            = bdrySign ctrlAtOne ^ 2 * cosineMode n (bdryVal ctrlAtOne) ^ 2 * ⟪_, _⟫_ℝ ^ 2 := by
              ring
          _ = cosineMode n (bdryVal ctrlAtOne) ^ 2 * ⟪_, _⟫_ℝ ^ 2 := by
              rw [bdrySign_sq, one_mul]
          _ ≤ 2 * (‖expKernelL2 (coupledEigenvalue ρ α β γ n) t false‖ ^ 2 * ‖u‖ ^ 2) :=
              mul_le_mul hmode hsq_in (sq_nonneg _) zero_le_two
          _ = _ := by ring
      rw [norm_sq_expKernelL2 ht0] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((integral_exp_double_eigenvalue_le ρ α β γ hM0 hM ht0 n).trans
          (inputCoeffBound_mono hM0 ht0 htT n)) (sq_nonneg _))
    exact Summable.tsum_le_tsum hterm
      (memℓp_two_summable (cosineCoeff_memℓp _)) ((summable_inputCoeffBound M T).mul_right _)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow]
  exact hsq

/-- Quantitative `L^2(0, 1)` bound on the mild trajectory over `[0, T]`. -/
theorem norm_mildState_le (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ctrlAtOne : Bool) {T : ℝ} (_hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w₀ : L2Unit) (u : L2Time T) (t : ℝ), t ∈ Set.Icc 0 T →
      ‖mildState ρ α β γ hγ ctrlAtOne w₀ u t‖ ≤ C * (‖w₀‖ + ‖u‖) := by
  obtain ⟨M, hM0, hM⟩ := exists_upper_bound_coupledEigenvalue ρ α β γ
  let S := coupledSemigroup ρ α β γ hγ
  let C₁ : ℝ := Real.exp (maxCoupledEigenvalue ρ α β γ * T) + 1
  let C₂ : ℝ := Real.sqrt (∑' n : ℕ, inputCoeffBound M T n)
  refine ⟨max C₁ C₂, by positivity, fun w₀ u t ht => ?_⟩
  have hS : ‖S.realOperator t w₀‖ ≤ C₁ * ‖w₀‖ := by
    have hnorm := norm_coupledSemigroup_realOperator ρ α β γ hγ ht.1
    have hexp : Real.exp (maxCoupledEigenvalue ρ α β γ * t) ≤ C₁ := by
      rcases le_or_gt (maxCoupledEigenvalue ρ α β γ) 0 with hm | hm
      · have hle1 : Real.exp (maxCoupledEigenvalue ρ α β γ * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hm ht.1)
        linarith [Real.exp_pos (maxCoupledEigenvalue ρ α β γ * T)]
      · have hle2 : Real.exp (maxCoupledEigenvalue ρ α β γ * t) ≤
            Real.exp (maxCoupledEigenvalue ρ α β γ * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hm.le)
        linarith
    exact (S.realOperator t).le_opNorm w₀ |>.trans
      (mul_le_mul_of_nonneg_right (hnorm ▸ hexp) (norm_nonneg w₀))
  have hPhi : ‖inputMap ρ α β γ hγ ctrlAtOne t (restrictL2Time ht.2 u)‖ ≤ C₂ * ‖u‖ :=
    norm_inputMap_restrict_le ρ α β γ hγ ctrlAtOne hM0 hM ht.1 ht.2 u
  rw [mildState_eq_of_mem_Icc ρ α β γ hγ ctrlAtOne w₀ ht.1 ht.2 u]
  calc ‖S.realOperator t w₀ + inputMap ρ α β γ hγ ctrlAtOne t (restrictL2Time ht.2 u)‖
      ≤ ‖S.realOperator t w₀‖ +
          ‖inputMap ρ α β γ hγ ctrlAtOne t (restrictL2Time ht.2 u)‖ := norm_add_le _ _
    _ ≤ C₁ * ‖w₀‖ + C₂ * ‖u‖ := add_le_add hS hPhi
    _ ≤ max C₁ C₂ * ‖w₀‖ + max C₁ C₂ * ‖u‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = max C₁ C₂ * (‖w₀‖ + ‖u‖) := by ring

/-- Continuity of the controlled mild state trajectory `t ↦ mildState ... t` on `[0, T]`. -/
theorem continuousOn_mildState (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ctrlAtOne : Bool) (w₀ : L2Unit) {T : ℝ} (hT : 0 ≤ T) (u : L2Time T) :
    ContinuousOn (mildState ρ α β γ hγ ctrlAtOne w₀ u) (Set.Icc 0 T) := by
  let S := coupledSemigroup ρ α β γ hγ
  let Φ : ℝ → L2Unit := fun t =>
    inputMap ρ α β γ hγ ctrlAtOne (min (max t 0) T) (restrictL2Time (min_le_right _ T) u)
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T) := by
    intro t₀ ht₀
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM0, hM⟩ := exists_upper_bound_coupledEigenvalue ρ α β γ
    let c (n : ℕ) (t : ℝ) : ℝ :=
      bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) *
        ∫ s in (0 : ℝ)..t, Real.exp (coupledEigenvalue ρ α β γ n * (t - s)) * u s
    have hcoeff_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ n : ℕ, cosineCoeff (Φ t) n = c n t :=
      fun t ht n => by
        have ht' : min (max t 0) T = t := by rw [max_eq_left ht.1, min_eq_left ht.2]
        have heq_in : Φ t = inputMap ρ α β γ hγ ctrlAtOne t (restrictL2Time ht.2 u) :=
          inputMap_restrict_congr ρ α β γ hγ ctrlAtOne ht' (min_le_right _ T) ht.2 u
        rw [heq_in, cosineCoeff_inputMap (hT := ht.1)]
        dsimp only [c]; congr 1
        refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo_of_le ht.1 ?_)
        filter_upwards [restrictL2Time_coeFn_ae ht.2 u] with s hs; rw [hs]
    have hlim : Tendsto (fun t : ℝ => ∑' n : ℕ, (c n t - c n t₀) ^ 2)
        (𝓝[Set.Icc 0 T] t₀) (𝓝 0) := by
      have htend0 : ∑' _n : ℕ, (0 : ℝ) = 0 := tsum_zero
      conv_rhs => rw [← htend0]
      refine tendsto_tsum_of_dominated_convergence
        (f := fun t n => (c n t - c n t₀) ^ 2) (g := fun _ => (0 : ℝ))
        (bound := fun n => 4 * inputCoeffBound M T n * ‖u‖ ^ 2)
        (((summable_inputCoeffBound M T).mul_left 4).mul_right _) ?_ ?_
      · intro n
        have hc_cont : ContinuousOn (c n) (Set.Icc 0 T) := by
          have hint_cont : ContinuousOn (fun t : ℝ =>
              ∫ s in (0 : ℝ)..t, Real.exp (-coupledEigenvalue ρ α β γ n * s) * u s)
              (Set.Icc 0 T) := by
            have hc : Continuous fun s => Real.exp (-coupledEigenvalue ρ α β γ n * s) := by
              fun_prop
            have hiv : IntervalIntegrable
                (fun s => Real.exp (-coupledEigenvalue ρ α β γ n * s) * u s) volume 0 T := by
              simpa only [mul_comm] using
                (integrableOn_Ioc_of_L2Time le_rfl hT le_rfl).mul_continuousOn hc.continuousOn
            have hint_on : IntegrableOn
                (fun s => Real.exp (-coupledEigenvalue ρ α β γ n * s) * u s) (Set.uIcc 0 T) := by
              rw [Set.uIcc_of_le hT, IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
              exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hiv
            have hcp := intervalIntegral.continuousOn_primitive_interval hint_on
            rwa [Set.uIcc_of_le hT] at hcp
          have heq : Set.EqOn (fun t => bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) *
              (Real.exp (coupledEigenvalue ρ α β γ n * t) *
                ∫ s in (0 : ℝ)..t, Real.exp (-coupledEigenvalue ρ α β γ n * s) * u s))
              (c n) (Set.Icc 0 T) := fun t _ => by
            dsimp only [c]
            congr 1
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun s _ => ?_
            rw [← mul_assoc, ← Real.exp_add]
            congr 2; ring
          have hexp_cont : ContinuousOn
              (fun t : ℝ => Real.exp (coupledEigenvalue ρ α β γ n * t)) (Set.Icc 0 T) :=
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
          have hprod : ContinuousOn (fun t =>
              (bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne)) *
                (Real.exp (coupledEigenvalue ρ α β γ n * t) *
                  ∫ s in (0 : ℝ)..t, Real.exp (-coupledEigenvalue ρ α β γ n * s) * u s))
              (Set.Icc 0 T) :=
            continuousOn_const.mul (hexp_cont.mul hint_cont)
          exact hprod.congr fun t ht => (heq ht).symm
        have hzero := (hc_cont t₀ ht₀).sub_const (c n t₀)
        rw [sub_self] at hzero
        simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hzero.pow 2
      · rw [eventually_nhdsWithin_iff]
        refine Eventually.of_forall fun t ht n => ?_
        have hc_bound : ∀ r ∈ Set.Icc (0 : ℝ) T, (c n r) ^ 2 ≤ inputCoeffBound M T n * ‖u‖ ^ 2 :=
          fun r hr => by
            rw [← hcoeff_eq r hr n]
            have hr' : min (max r 0) T = r := by rw [max_eq_left hr.1, min_eq_left hr.2]
            have hΦr : Φ r = inputMap ρ α β γ hγ ctrlAtOne r (restrictL2Time hr.2 u) :=
              inputMap_restrict_congr ρ α β γ hγ ctrlAtOne hr' (min_le_right _ T) hr.2 u
            rw [hΦr, cosineCoeff_inputMap (hT := hr.1)]
            have hres : ‖restrictL2Time hr.2 u‖ ≤ ‖u‖ := norm_restrictL2Time_le hr.2 u
            have hker : ∫ s in (0 : ℝ)..r, Real.exp (coupledEigenvalue ρ α β γ n * (r - s)) *
                (restrictL2Time hr.2 u : ℝ → ℝ) s =
                ⟪expKernelL2 (coupledEigenvalue ρ α β γ n) r false, restrictL2Time hr.2 u⟫_ℝ := by
              rw [inner_expKernelL2 hr.1]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hker]
            have hinner := abs_real_inner_le_norm
              (expKernelL2 (coupledEigenvalue ρ α β γ n) r false) (restrictL2Time hr.2 u)
            have hmode : cosineMode n (bdryVal ctrlAtOne) ^ 2 ≤ 2 := by
              rw [← sq_abs]
              simpa [Real.sq_sqrt zero_le_two] using
                pow_le_pow_left₀ (abs_nonneg _) (abs_cosineMode_le n (bdryVal ctrlAtOne)) 2
            have h1 : (bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) *
                ⟪expKernelL2 (coupledEigenvalue ρ α β γ n) r false,
                  restrictL2Time hr.2 u⟫_ℝ) ^ 2 ≤
                2 * ‖expKernelL2 (coupledEigenvalue ρ α β γ n) r false‖ ^ 2 * ‖u‖ ^ 2 := by
              have hsq_in : ⟪expKernelL2 (coupledEigenvalue ρ α β γ n) r false,
                  restrictL2Time hr.2 u⟫_ℝ ^ 2 ≤
                  ‖expKernelL2 (coupledEigenvalue ρ α β γ n) r false‖ ^ 2 * ‖u‖ ^ 2 := by
                rw [← sq_abs ⟪_, _⟫_ℝ, ← mul_pow]
                exact pow_le_pow_left₀ (abs_nonneg _)
                  (hinner.trans (mul_le_mul_of_nonneg_left hres (norm_nonneg _))) 2
              calc (bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) * ⟪_, _⟫_ℝ) ^ 2
                  = bdrySign ctrlAtOne ^ 2 * cosineMode n (bdryVal ctrlAtOne) ^ 2 *
                      ⟪_, _⟫_ℝ ^ 2 := by ring
                _ = cosineMode n (bdryVal ctrlAtOne) ^ 2 * ⟪_, _⟫_ℝ ^ 2 := by
                    rw [bdrySign_sq, one_mul]
                _ ≤ 2 * (‖expKernelL2 (coupledEigenvalue ρ α β γ n) r false‖ ^ 2 * ‖u‖ ^ 2) :=
                    mul_le_mul hmode hsq_in (sq_nonneg _) zero_le_two
                _ = _ := by ring
            rw [norm_sq_expKernelL2 hr.1] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right
              ((integral_exp_double_eigenvalue_le ρ α β γ hM0 hM hr.1 n).trans
                (inputCoeffBound_mono hM0 hr.1 hr.2 n)) (sq_nonneg _))
        have hsq_le : (c n t - c n t₀) ^ 2 ≤ 2 * (c n t) ^ 2 + 2 * (c n t₀) ^ 2 := by
          nlinarith [sq_nonneg (c n t + c n t₀)]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        linarith [hc_bound t ht, hc_bound t₀ ht₀]
    rw [Metric.tendsto_nhds] at hlim
    refine (hlim (ε ^ 2) (by positivity)).mp (eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun t ht hdist => ?_))
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)]
      at hdist
    rw [dist_eq_norm]
    have hnorm_sq : ‖Φ t - Φ t₀‖ ^ 2 < ε ^ 2 := by
      rw [norm_sq_eq_tsum_cosineCoeff]
      have hts : (∑' n : ℕ, (cosineCoeff (Φ t - Φ t₀) n) ^ 2) =
          ∑' n : ℕ, (c n t - c n t₀) ^ 2 := tsum_congr fun n => by
        rw [cosineCoeff_sub, hcoeff_eq t ht n, hcoeff_eq t₀ ht₀ n]
      rwa [hts]
    nlinarith [norm_nonneg (Φ t - Φ t₀), hε]
  have hS_cont : ContinuousOn (fun t => S.realOperator t w₀) (Set.Icc 0 T) :=
    (S.realOperator_continuousOn_Ici w₀).mono Set.Icc_subset_Ici_self
  refine (hS_cont.add hΦ_cont).congr fun t ht => ?_
  have ht' : min (max t 0) T = t := by rw [max_eq_left ht.1, min_eq_left ht.2]
  simp only [Pi.add_apply, S, Φ]
  rw [mildState_eq_of_mem_Icc ρ α β γ hγ ctrlAtOne w₀ ht.1 ht.2 u,
    inputMap_restrict_congr ρ α β γ hγ ctrlAtOne ht' (min_le_right _ T) ht.2 u]

/-! ### 4.2 Dirichlet boundary observation map -/

private def revInputMap (ρ α β γ : ℝ) (_hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (obsAtOne : Bool) (T : ℝ) : L2Time T →L[ℝ] L2Unit :=
  expFourierL2Map ρ α β γ obsAtOne 1 (one_pow 2) true T

private lemma cosineCoeff_revInputMap (ρ α β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (obsAtOne : Bool) {T : ℝ} (hT : 0 ≤ T)
    (u : L2Time T) (n : ℕ) :
    cosineCoeff (revInputMap ρ α β γ hγ obsAtOne T u) n =
      cosineMode n (bdryVal obsAtOne) *
        ∫ t in (0 : ℝ)..T, Real.exp (coupledEigenvalue ρ α β γ n * t) * u t := by
  rw [← cosineBasis_repr_apply, revInputMap, expFourierL2Map]
  simp only [LinearMap.mkContinuous_apply, expFourierLinear, LinearMap.coe_mk, AddHom.coe_mk,
    LinearIsometryEquiv.apply_symm_apply, expFourierCoeff, hT, ↓reduceIte,
    inner_expKernelL2 hT, one_mul]

private def outputSumFun (ρ α β γ : ℝ) (obsAtOne : Bool) (w₀ : L2Unit) (s : Finset ℕ) (t : ℝ) :
    ℝ :=
  ∑ n ∈ s, cosineCoeff w₀ n * cosineMode n (bdryVal obsAtOne) *
    Real.exp (coupledEigenvalue ρ α β γ n * t)

private lemma outputSumFun_memLp (ρ α β γ : ℝ) (obsAtOne : Bool) (T : ℝ) (w₀ : L2Unit)
    (s : Finset ℕ) :
    MemLp (outputSumFun ρ α β γ obsAtOne w₀ s) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
  memLp_Ioo_of_continuous_on 0 T (by
    change Continuous (fun t => outputSumFun ρ α β γ obsAtOne w₀ s t)
    dsimp only [outputSumFun]
    fun_prop)

private def outputSumLp (ρ α β γ : ℝ) (obsAtOne : Bool) (T : ℝ) (w₀ : L2Unit) (s : Finset ℕ) :
    L2Time T :=
  (outputSumFun_memLp ρ α β γ obsAtOne T w₀ s).toLp (outputSumFun ρ α β γ obsAtOne w₀ s)

private lemma outputSumLp_coeFn_ae (ρ α β γ : ℝ) (obsAtOne : Bool) (T : ℝ) (w₀ : L2Unit)
    (s : Finset ℕ) :
    (outputSumLp ρ α β γ obsAtOne T w₀ s : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      outputSumFun ρ α β γ obsAtOne w₀ s := by
  dsimp only [outputSumLp]; exact MemLp.coeFn_toLp _

private lemma outputSumLp_sub (ρ α β γ : ℝ) (obsAtOne : Bool) (T : ℝ) (w₀ : L2Unit)
    {M N : ℕ} (hMN : M ≤ N) :
    outputSumLp ρ α β γ obsAtOne T w₀ (Finset.range N) -
      outputSumLp ρ α β γ obsAtOne T w₀ (Finset.range M) =
      outputSumLp ρ α β γ obsAtOne T w₀ (Finset.Ico M N) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (outputSumLp ρ α β γ obsAtOne T w₀ (Finset.range N))
      (outputSumLp ρ α β γ obsAtOne T w₀ (Finset.range M)),
    outputSumLp_coeFn_ae ρ α β γ obsAtOne T w₀ (Finset.range N),
    outputSumLp_coeFn_ae ρ α β γ obsAtOne T w₀ (Finset.range M),
    outputSumLp_coeFn_ae ρ α β γ obsAtOne T w₀ (Finset.Ico M N)] with t hsub hN hM hIco
  rw [hsub, Pi.sub_apply, hN, hM, hIco, outputSumFun, outputSumFun, outputSumFun,
    ← Finset.sum_Ico_eq_sub _ hMN]

private lemma outputSumLp_add (ρ α β γ : ℝ) (obsAtOne : Bool) (T : ℝ) (u v : L2Unit)
    (s : Finset ℕ) :
    outputSumLp ρ α β γ obsAtOne T (u + v) s =
      outputSumLp ρ α β γ obsAtOne T u s + outputSumLp ρ α β γ obsAtOne T v s := by
  apply Lp.ext
  filter_upwards [outputSumLp_coeFn_ae ρ α β γ obsAtOne T (u + v) s,
    outputSumLp_coeFn_ae ρ α β γ obsAtOne T u s,
    outputSumLp_coeFn_ae ρ α β γ obsAtOne T v s,
    Lp.coeFn_add (outputSumLp ρ α β γ obsAtOne T u s) (outputSumLp ρ α β γ obsAtOne T v s)]
    with t huv hu hv hadd
  rw [hadd, Pi.add_apply, huv, hu, hv, outputSumFun, outputSumFun, outputSumFun,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [cosineCoeff_add]; ring

private lemma outputSumLp_smul (ρ α β γ : ℝ) (obsAtOne : Bool) (T : ℝ) (c : ℝ) (u : L2Unit)
    (s : Finset ℕ) :
    outputSumLp ρ α β γ obsAtOne T (c • u) s = c • outputSumLp ρ α β γ obsAtOne T u s := by
  apply Lp.ext
  filter_upwards [outputSumLp_coeFn_ae ρ α β γ obsAtOne T (c • u) s,
    outputSumLp_coeFn_ae ρ α β γ obsAtOne T u s,
    Lp.coeFn_smul c (outputSumLp ρ α β γ obsAtOne T u s)] with t hcu hu hsm
  rw [hsm, Pi.smul_apply, smul_eq_mul, hcu, hu, outputSumFun, outputSumFun, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [cosineCoeff_smul]; ring

private lemma integral_outputSumFun_mul (ρ α β γ : ℝ) (obsAtOne : Bool) (w₀ : L2Unit)
    {T : ℝ} (hT : 0 ≤ T) (y : L2Time T) (s : Finset ℕ) :
    ∫ t in (0 : ℝ)..T, outputSumFun ρ α β γ obsAtOne w₀ s t * (y : ℝ → ℝ) t =
      ∑ n ∈ s, cosineCoeff w₀ n * cosineMode n (bdryVal obsAtOne) *
        ∫ t in (0 : ℝ)..T, Real.exp (coupledEigenvalue ρ α β γ n * t) * (y : ℝ → ℝ) t := by
  have hi_term : ∀ n : ℕ, IntervalIntegrable (fun t =>
      cosineCoeff w₀ n * cosineMode n (bdryVal obsAtOne) *
        (Real.exp (coupledEigenvalue ρ α β γ n * t) * (y : ℝ → ℝ) t)) volume 0 T := fun n => by
    have hc : Continuous fun t => Real.exp (coupledEigenvalue ρ α β γ n * t) := by fun_prop
    have hi : IntervalIntegrable
        (fun t => Real.exp (coupledEigenvalue ρ α β γ n * t) * (y : ℝ → ℝ) t) volume 0 T := by
      simpa only [mul_comm] using
        (integrableOn_Ioc_of_L2Time le_rfl hT le_rfl).mul_continuousOn hc.continuousOn
    exact hi.const_mul _
  have hi_sum : ∀ s' : Finset ℕ, IntervalIntegrable
      (fun t => outputSumFun ρ α β γ obsAtOne w₀ s' t * (y : ℝ → ℝ) t) volume 0 T := by
    intro s'
    induction s' using Finset.induction_on with
    | empty => simp [outputSumFun]
    | insert a s' ha ih =>
      have heq : (fun t => outputSumFun ρ α β γ obsAtOne w₀ (insert a s') t * (y : ℝ → ℝ) t) =
          fun t => cosineCoeff w₀ a * cosineMode a (bdryVal obsAtOne) *
              (Real.exp (coupledEigenvalue ρ α β γ a * t) * (y : ℝ → ℝ) t) +
            outputSumFun ρ α β γ obsAtOne w₀ s' t * (y : ℝ → ℝ) t := by
        ext t; simp only [outputSumFun, Finset.sum_insert ha, add_mul]; ring
      rw [heq]
      exact (hi_term a).add ih
  induction s using Finset.induction_on with
  | empty => simp [outputSumFun]
  | insert a s ha ih =>
    have heq : (fun t => outputSumFun ρ α β γ obsAtOne w₀ (insert a s) t * (y : ℝ → ℝ) t) =
        fun t => cosineCoeff w₀ a * cosineMode a (bdryVal obsAtOne) *
            (Real.exp (coupledEigenvalue ρ α β γ a * t) * (y : ℝ → ℝ) t) +
          outputSumFun ρ α β γ obsAtOne w₀ s t * (y : ℝ → ℝ) t := by
      ext t; simp only [outputSumFun, Finset.sum_insert ha, add_mul]; ring
    rw [heq, intervalIntegral.integral_add (hi_term a) (hi_sum s), Finset.sum_insert ha, ih,
      intervalIntegral.integral_const_mul]

private lemma norm_outputSumLp_le (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (obsAtOne : Bool) {T : ℝ} (hT : 0 ≤ T) (w₀ : L2Unit) (s : Finset ℕ) :
    ‖outputSumLp ρ α β γ obsAtOne T w₀ s‖ ≤
      ‖revInputMap ρ α β γ hγ obsAtOne T‖ * ‖∑ n ∈ s, cosineCoeff w₀ n • cosineBasisFun n‖ := by
  let y := outputSumLp ρ α β γ obsAtOne T w₀ s
  let w_s := ∑ n ∈ s, cosineCoeff w₀ n • cosineBasisFun n
  have hy_sq : ‖y‖ ^ 2 = ⟪w_s, revInputMap ρ α β γ hγ obsAtOne T y⟫_ℝ := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_Ioo_bc 0 T
    rw [← Lp.integral_norm_sq_eq_norm_sq y]
    change ∫ t in Set.Ioo (0 : ℝ) T, ‖(y : ℝ → ℝ) t‖ ^ 2 = _
    rw [setIntegral_Ioo_eq_interval_of_le hT]
    have hL : ∫ t in (0 : ℝ)..T, ‖(y : ℝ → ℝ) t‖ ^ 2 =
        ∫ t in (0 : ℝ)..T, outputSumFun ρ α β γ obsAtOne w₀ s t * (y : ℝ → ℝ) t := by
      refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo_of_le hT ?_)
      filter_upwards [outputSumLp_coeFn_ae ρ α β γ obsAtOne T w₀ s] with t ht
      change (y : ℝ → ℝ) t = outputSumFun ρ α β γ obsAtOne w₀ s t at ht
      rw [Real.norm_eq_abs, sq_abs, sq, ← ht]
    have hR : ⟪w_s, revInputMap ρ α β γ hγ obsAtOne T y⟫_ℝ =
        ∑ n ∈ s, cosineCoeff w₀ n * cosineCoeff (revInputMap ρ α β γ hγ obsAtOne T y) n := by
      dsimp only [w_s]; rw [sum_inner]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [inner_smul_left, RCLike.conj_to_real, ← cosineCoeff_def]
    rw [hL, hR]
    simp_rw [cosineCoeff_revInputMap (hT := hT)]
    rw [integral_outputSumFun_mul ρ α β γ obsAtOne w₀ hT y s]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hle : ‖y‖ ^ 2 ≤ ‖w_s‖ * (‖revInputMap ρ α β γ hγ obsAtOne T‖ * ‖y‖) := by
    rw [hy_sq]
    exact (abs_real_inner_le_norm w_s _).trans' (le_abs_self _) |>.trans
      (mul_le_mul_of_nonneg_left ((revInputMap ρ α β γ hγ obsAtOne T).le_opNorm y) (norm_nonneg _))
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0]; positivity
  · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
    nlinarith [mul_comm ‖revInputMap ρ α β γ hγ obsAtOne T‖ ‖w_s‖]

private lemma cauchySeq_outputSumLp (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (obsAtOne : Bool) {T : ℝ} (hT : 0 ≤ T) (w₀ : L2Unit) :
    CauchySeq (fun N : ℕ => outputSumLp ρ α β γ obsAtOne T w₀ (Finset.range N)) := by
  let C := ‖revInputMap ρ α β γ hγ obsAtOne T‖
  have hC0 : 0 ≤ C := norm_nonneg _
  have hcauchy_w :
      CauchySeq (fun N : ℕ => ∑ n ∈ Finset.range N, cosineCoeff w₀ n • cosineBasisFun n) :=
    (hasSum_cosineBasis w₀).tendsto_sum_nat.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy_w ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hcauchy_w (ε / (C + 1)) (div_pos hε (by positivity))
  refine ⟨N₀, fun m hm n hn => ?_⟩
  rcases le_total m n with hmn | hmn
  · have hdist_w := hN₀ n (hm.trans hmn) m hm
    rw [dist_eq_norm, ← Finset.sum_Ico_eq_sub _ hmn] at hdist_w
    rw [dist_eq_norm, ← neg_sub, norm_neg, outputSumLp_sub (hMN := hmn)]
    calc ‖outputSumLp ρ α β γ obsAtOne T w₀ (Finset.Ico m n)‖
        ≤ C * ‖∑ k ∈ Finset.Ico m n, cosineCoeff w₀ k • cosineBasisFun k‖ :=
          norm_outputSumLp_le ρ α β γ hγ obsAtOne hT w₀ _
      _ < (C + 1) * (ε / (C + 1)) := by
          rcases eq_or_lt_of_le
            (norm_nonneg (∑ k ∈ Finset.Ico m n, cosineCoeff w₀ k • cosineBasisFun k))
            with h0 | hpos
          · rw [← h0, mul_zero]; positivity
          · exact mul_lt_mul' (by linarith) hdist_w (norm_nonneg _) (by positivity)
      _ = ε := by field_simp
  · have hdist_w := hN₀ m (hn.trans hmn) n hn
    rw [dist_eq_norm, ← Finset.sum_Ico_eq_sub _ hmn] at hdist_w
    rw [dist_eq_norm, outputSumLp_sub (hMN := hmn)]
    calc ‖outputSumLp ρ α β γ obsAtOne T w₀ (Finset.Ico n m)‖
        ≤ C * ‖∑ k ∈ Finset.Ico n m, cosineCoeff w₀ k • cosineBasisFun k‖ :=
          norm_outputSumLp_le ρ α β γ hγ obsAtOne hT w₀ _
      _ < (C + 1) * (ε / (C + 1)) := by
          rcases eq_or_lt_of_le
            (norm_nonneg (∑ k ∈ Finset.Ico n m, cosineCoeff w₀ k • cosineBasisFun k))
            with h0 | hpos
          · rw [← h0, mul_zero]; positivity
          · exact mul_lt_mul' (by linarith) hdist_w (norm_nonneg _) (by positivity)
      _ = ε := by field_simp

private noncomputable def outputLinear (ρ α β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (obsAtOne : Bool) {T : ℝ} (hT : 0 ≤ T) : L2Unit →ₗ[ℝ] L2Time T where
  toFun w₀ := (cauchySeq_tendsto_of_complete
    (cauchySeq_outputSumLp ρ α β γ hγ obsAtOne hT w₀)).choose
  map_add' u v := by
    have hu := (cauchySeq_tendsto_of_complete
      (cauchySeq_outputSumLp ρ α β γ hγ obsAtOne hT u)).choose_spec
    have hv := (cauchySeq_tendsto_of_complete
      (cauchySeq_outputSumLp ρ α β γ hγ obsAtOne hT v)).choose_spec
    have huv := (cauchySeq_tendsto_of_complete
      (cauchySeq_outputSumLp ρ α β γ hγ obsAtOne hT (u + v))).choose_spec
    have hadd := (hu.add hv).congr fun N => (outputSumLp_add ρ α β γ obsAtOne T u v _).symm
    exact tendsto_nhds_unique huv hadd
  map_smul' c u := by
    have hu := (cauchySeq_tendsto_of_complete
      (cauchySeq_outputSumLp ρ α β γ hγ obsAtOne hT u)).choose_spec
    have hcu := (cauchySeq_tendsto_of_complete
      (cauchySeq_outputSumLp ρ α β γ hγ obsAtOne hT (c • u))).choose_spec
    have hsm := (hu.const_smul c).congr fun N =>
      (outputSumLp_smul ρ α β γ obsAtOne T c u _).symm
    exact tendsto_nhds_unique hcu hsm

/-- Admissible Dirichlet boundary observation map `Ψ_T : L^2(0, 1) →L[ℝ] L^2(0, T)` for
observation at `x = 1` (`obsAtOne = true`) or `x = 0` (`obsAtOne = false`). -/
def outputMap (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (obsAtOne : Bool) (T : ℝ) : L2Unit →L[ℝ] L2Time T :=
  if hT : 0 ≤ T then
    LinearMap.mkContinuous (outputLinear ρ α β γ hγ obsAtOne hT)
      ‖revInputMap ρ α β γ hγ obsAtOne T‖ fun w₀ => by
      have hw := (cauchySeq_tendsto_of_complete
        (cauchySeq_outputSumLp ρ α β γ hγ obsAtOne hT w₀)).choose_spec
      have h1 : Tendsto (fun N : ℕ => ‖outputSumLp ρ α β γ obsAtOne T w₀ (Finset.range N)‖)
          atTop (𝓝 ‖outputLinear ρ α β γ hγ obsAtOne hT w₀‖) := hw.norm
      have h2 : Tendsto (fun N : ℕ => ‖revInputMap ρ α β γ hγ obsAtOne T‖ *
            ‖∑ n ∈ Finset.range N, cosineCoeff w₀ n • cosineBasisFun n‖)
          atTop (𝓝 (‖revInputMap ρ α β γ hγ obsAtOne T‖ * ‖w₀‖)) :=
        tendsto_const_nhds.mul (hasSum_cosineBasis w₀).tendsto_sum_nat.norm
      exact le_of_tendsto_of_tendsto h1 h2
        (Eventually.of_forall fun N => norm_outputSumLp_le ρ α β γ hγ obsAtOne hT w₀ _)
  else 0

private lemma tendsto_outputSumLp_outputMap (ρ α β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (obsAtOne : Bool) {T : ℝ} (hT : 0 ≤ T)
    (w₀ : L2Unit) :
    Tendsto (fun N : ℕ => outputSumLp ρ α β γ obsAtOne T w₀ (Finset.range N))
      atTop (𝓝 (outputMap ρ α β γ hγ obsAtOne T w₀)) := by
  have heq : outputMap ρ α β γ hγ obsAtOne T w₀ =
      (cauchySeq_tendsto_of_complete
        (cauchySeq_outputSumLp ρ α β γ hγ obsAtOne hT w₀)).choose := by
    rw [outputMap]; split_ifs; rfl
  rw [heq]
  exact (cauchySeq_tendsto_of_complete
    (cauchySeq_outputSumLp ρ α β γ hγ obsAtOne hT w₀)).choose_spec

/-- On `(0, T)`, `outputMap ... w` agrees a.e. with the pointwise cosine series
`∑' n, cosineCoeff w n * cosineMode n x₀ * exp (λ_n t)` for every `w : L^2(0, 1)`. -/
theorem outputMap_coeFn_ae (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (obsAtOne : Bool) {T : ℝ} (hT : 0 ≤ T) (w : L2Unit) :
    (outputMap ρ α β γ hγ obsAtOne T w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun t => ∑' n : ℕ, cosineCoeff w n * cosineMode n (bdryVal obsAtOne) *
        Real.exp (coupledEigenvalue ρ α β γ n * t) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨φ, hφ_strict, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_outputSumLp_outputMap ρ α β γ hγ obsAtOne hT w)).exists_seq_tendsto_ae
  have hN_ae : ∀ k : ℕ, (outputSumLp ρ α β γ obsAtOne T w (Finset.range (φ k)) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun t => outputSumFun ρ α β γ obsAtOne w (Finset.range (φ k)) t :=
    fun k => outputSumLp_coeFn_ae ρ α β γ obsAtOne T w (Finset.range (φ k))
  obtain ⟨M, _, hM⟩ := exists_upper_bound_coupledEigenvalue ρ α β γ
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hφ, ae_all_iff.mpr hN_ae]
    with t ht ht_lim htN
  have hsum : Summable fun n : ℕ => cosineCoeff w n * cosineMode n (bdryVal obsAtOne) *
      Real.exp (coupledEigenvalue ρ α β γ n * t) := by
    have hgeom : Summable fun n : ℕ =>
        ‖w‖ * Real.sqrt 2 * Real.exp (M * t) * (Real.exp (-Real.pi ^ 2 * t)) ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by
          rw [neg_mul, neg_lt_zero]
          exact mul_pos (sq_pos_of_pos Real.pi_pos) ht.1))).mul_left _
    refine (summable_nat_add_iff 1).mp
      (Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr hgeom) fun n => ?_)
    have hw_bd : |cosineCoeff w (n + 1)| ≤ ‖w‖ := by
      rw [cosineCoeff_def]
      simpa only [orthonormal_cosineBasisFun.norm_eq_one (n + 1), one_mul] using
        abs_real_inner_le_norm (cosineBasisFun (n + 1)) w
    have hn : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
      nlinarith
    have hexp : Real.exp (coupledEigenvalue ρ α β γ (n + 1) * t) ≤
        Real.exp (M * t) * (Real.exp (-Real.pi ^ 2 * t)) ^ (n + 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hlam := mul_le_mul_of_nonneg_right (hM (n + 1)) ht.1.le
      rw [mul_pow] at hlam
      have h2 := mul_le_mul_of_nonneg_left hn (mul_nonneg (sq_nonneg Real.pi) ht.1.le)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |cosineCoeff w (n + 1)| * |cosineMode (n + 1) (bdryVal obsAtOne)| *
          Real.exp (coupledEigenvalue ρ α β γ (n + 1) * t)
        ≤ ‖w‖ * Real.sqrt 2 * (Real.exp (M * t) * (Real.exp (-Real.pi ^ 2 * t)) ^ (n + 1)) :=
          mul_le_mul (mul_le_mul hw_bd (abs_cosineMode_le _ _) (abs_nonneg _) (norm_nonneg _))
            hexp (Real.exp_pos _).le (by positivity)
      _ = ‖w‖ * Real.sqrt 2 * Real.exp (M * t) * (Real.exp (-Real.pi ^ 2 * t)) ^ (n + 1) := by
          ring
  have ht_lim' : Tendsto (fun k : ℕ => outputSumFun ρ α β γ obsAtOne w (Finset.range (φ k)) t)
      atTop (𝓝 ((outputMap ρ α β γ hγ obsAtOne T w : ℝ → ℝ) t)) :=
    ht_lim.congr fun k => htN k
  dsimp only [outputSumFun] at ht_lim'
  exact tendsto_nhds_unique ht_lim' (hsum.hasSum.tendsto_sum_nat.comp hφ_strict.tendsto_atTop)

theorem norm_outputMap_le (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (obsAtOne : Bool) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w₀ : L2Unit, ‖outputMap ρ α β γ hγ obsAtOne T w₀‖ ≤ C * ‖w₀‖ :=
  ⟨‖outputMap ρ α β γ hγ obsAtOne T‖, norm_nonneg _,
    fun w₀ => (outputMap ρ α β γ hγ obsAtOne T).le_opNorm w₀⟩

/-- Absolute summability of cosine Fourier coefficients for `w₀ ∈ D(A)`. -/
theorem summable_abs_cosineCoeff_of_mem_neumannDomain {w₀ : L2Unit}
    (hw₀ : w₀ ∈ neumannDomain) : Summable fun n : ℕ => |cosineCoeff w₀ n| := by
  have hmem := (mem_neumannDomain_iff w₀).mp hw₀
  have hsq := memℓp_two_summable hmem
  have hinv4 : Summable fun n : ℕ => (1 : ℝ) / ((n : ℝ) * Real.pi) ^ 4 := by
    have heq : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) * Real.pi) ^ 4) =
        fun n : ℕ => (1 / Real.pi ^ 4) * ((1 : ℝ) / (n : ℝ) ^ 4) := by ext n; ring
    rw [heq]; exact (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left _
  have hsum : Summable fun n : ℕ =>
      (((n : ℝ) * Real.pi) ^ 2 * cosineCoeff w₀ n) ^ 2 + 1 / ((n : ℝ) * Real.pi) ^ 4 :=
    hsq.add hinv4
  refine (summable_nat_add_iff 1).mp ?_
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
    ((summable_nat_add_iff 1).mpr (hsum.mul_left (1 / 2)))
  set c := ((n + 1 : ℕ) : ℝ) * Real.pi
  have hc : 0 < c := by positivity [Real.pi_pos]
  have hsq0 : 0 ≤ (c ^ 2 * |cosineCoeff w₀ (n + 1)| - 1 / c ^ 2) ^ 2 := sq_nonneg _
  have hpow : (c ^ 2 * |cosineCoeff w₀ (n + 1)|) ^ 2 =
      ((((n + 1 : ℕ) : ℝ) * Real.pi) ^ 2 * cosineCoeff w₀ (n + 1)) ^ 2 := by
    rw [mul_pow, sq_abs, ← mul_pow]
  have hmul : 2 * (c ^ 2 * |cosineCoeff w₀ (n + 1)|) * (1 / c ^ 2) =
      2 * |cosineCoeff w₀ (n + 1)| := by field_simp [hc.ne']
  have hc4 : (1 / c ^ 2) ^ 2 = 1 / ((((n + 1 : ℕ) : ℝ) * Real.pi) ^ 4) := by
    dsimp only [c]; ring
  nlinarith [hsq0, hpow, hmul, hc4]

private lemma evalH1_toH1_cosineModeH2 (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    evalH1 (toH1 (cosineModeH2 n : H2Unit)) x hx = cosineMode n x := by
  let phi1 : H1Unit := toH1 (cosineModeH2 n : H2Unit)
  have hval : TauCeti.W1p.value phi1 = cosineBasisFun n :=
    (TauCeti.Wkp.value_lowerOrder_one (cosineModeH2 n : H2Unit)).trans (value_cosineModeH2 n)
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t : Set.Icc (0 : ℝ) 1 => cosineMode n (t : ℝ),
      (continuous_cosineMode n).comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one phi1 = f := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, hval]
    filter_upwards [cosineBasisFun_coeFn_ae n, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI)]; rfl
  change (TauCeti.W1p.intervalRepresentativeL zero_lt_one phi1) ⟨x, hx⟩ = cosineMode n x
  rw [hrep]; rfl

private lemma toH1_add (u v : H2Unit) : toH1 (u + v) = toH1 u + toH1 v := by
  let L1 : H2Unit →L[ℝ] H1Unit := TauCeti.Wkp.lowerOrderL 1
  have h1 : ∀ w : H2Unit, toH1 w = L1 w := fun w => (TauCeti.Wkp.lowerOrderL_apply 1 w).symm
  rw [h1 (u + v), h1 u, h1 v, L1.map_add u v]

private lemma toH1_smul (c : ℝ) (u : H2Unit) : toH1 (c • u) = c • toH1 u := by
  let L1 : H2Unit →L[ℝ] H1Unit := TauCeti.Wkp.lowerOrderL 1
  have h1 : ∀ w : H2Unit, toH1 w = L1 w := fun w => (TauCeti.Wkp.lowerOrderL_apply 1 w).symm
  rw [h1 (c • u), h1 u, L1.map_smul c u]

private noncomputable def evalH1AtL (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : H2Unit →L[ℝ] ℝ :=
  let L1 : H2Unit →L[ℝ] H1Unit := TauCeti.Wkp.lowerOrderL 1
  { toFun := fun v => evalH1 (toH1 v) x hx
    map_add' := fun u v => by
      change (TauCeti.W1p.intervalRepresentativeL zero_lt_one (toH1 (u + v))) ⟨x, hx⟩ =
        (TauCeti.W1p.intervalRepresentativeL zero_lt_one (toH1 u)) ⟨x, hx⟩ +
        (TauCeti.W1p.intervalRepresentativeL zero_lt_one (toH1 v)) ⟨x, hx⟩
      rw [toH1_add, ContinuousLinearMap.map_add, ContinuousMap.add_apply]
    map_smul' := fun c u => by
      change (TauCeti.W1p.intervalRepresentativeL zero_lt_one (toH1 (c • u))) ⟨x, hx⟩ =
        c * (TauCeti.W1p.intervalRepresentativeL zero_lt_one (toH1 u)) ⟨x, hx⟩
      rw [toH1_smul, ContinuousLinearMap.map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    cont := by
      have hc1 : Continuous fun u : H1Unit =>
          (TauCeti.W1p.intervalRepresentativeL zero_lt_one u) ⟨x, hx⟩ :=
        (continuous_eval_const (⟨x, hx⟩ : Set.Icc (0 : ℝ) 1)).comp
          (TauCeti.W1p.intervalRepresentativeL zero_lt_one).continuous
      have hto : Continuous (fun v : H2Unit => toH1 v) := by
        have h : (fun v : H2Unit => toH1 v) = fun v => L1 v :=
          funext fun v => (TauCeti.Wkp.lowerOrderL_apply 1 v).symm
        rw [h]; exact L1.continuous
      exact hc1.comp hto }

private lemma evalH1AtL_apply (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (v : H2Unit) :
    evalH1AtL x hx v = evalH1 (toH1 v) x hx := rfl

/-- Additivity of pointwise `H^1` boundary evaluation on `H^2(0, 1)`. -/
theorem evalH1_toH1_add (u v : H2Unit) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    evalH1 (toH1 (u + v)) x hx = evalH1 (toH1 u) x hx + evalH1 (toH1 v) x hx :=
  (evalH1AtL x hx).map_add u v

/-- Scalar homogeneity of pointwise `H^1` boundary evaluation on `H^2(0, 1)`. -/
theorem evalH1_toH1_smul (c : ℝ) (u : H2Unit) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    evalH1 (toH1 (c • u)) x hx = c * evalH1 (toH1 u) x hx :=
  (evalH1AtL x hx).map_smul c u

/-- Uniform pointwise cosine Fourier expansion of `H^2` functions in `D(A)`. -/
theorem evalH1_toH1_neumann_eq_tsum (u : neumannH2Submodule) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    evalH1 (toH1 (u : H2Unit)) x hx =
      ∑' n : ℕ, cosineCoeff (TauCeti.Wkp.value 2 (u : H2Unit)) n * cosineMode n x := by
  let w : L2Unit := TauCeti.Wkp.value 2 (u : H2Unit)
  have hlim1 : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, cosineCoeff w n * cosineMode n x) atTop
      (𝓝 (evalH1 (toH1 (u : H2Unit)) x hx)) := by
    have hcomp : Tendsto (fun N : ℕ =>
        evalH1AtL x hx (∑ n ∈ Finset.range N, cosineCoeff w n • (cosineModeH2 n : H2Unit)))
        atTop (𝓝 (evalH1 (toH1 (u : H2Unit)) x hx)) :=
      ((evalH1AtL x hx).continuous.tendsto (u : H2Unit)).comp (tendsto_cosineModeH2_sum u)
    refine hcomp.congr fun N => ?_
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1; exact evalH1_toH1_cosineModeH2 n x hx
  have hw_dom : w ∈ neumannDomain :=
    (mem_neumannDomain_iff_exists w).mpr ⟨u, (mem_neumannH2Submodule_iff _).mp u.property, rfl⟩
  have hsum : Summable fun n : ℕ => cosineCoeff w n * cosineMode n x := by
    refine Summable.of_norm_bounded
      ((summable_abs_cosineCoeff_of_mem_neumannDomain hw_dom).mul_left (Real.sqrt 2)) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, mul_comm (Real.sqrt 2)]
    exact mul_le_mul_of_nonneg_left (abs_cosineMode_le n x) (abs_nonneg _)
  dsimp only [w] at hlim1 hsum
  exact tendsto_nhds_unique hlim1 hsum.hasSum.tendsto_sum_nat

/-- On `w₀ ∈ D(A)`, the observation map `outputMap` agrees a.e. on `(0, T)` with the genuine
`H^1(0, 1)` boundary trace `t ↦ (S(t) w₀)(x₀)`. -/
theorem outputMap_eq_trace_of_mem_neumannDomain (ρ α β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (obsAtOne : Bool) {T : ℝ} (hT : 0 ≤ T)
    {w₀ : L2Unit} (hw₀ : w₀ ∈ neumannDomain) :
    (outputMap ρ α β γ hγ obsAtOne T w₀ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun t =>
        let S := coupledSemigroup ρ α β γ hγ
        let ht : S.realOperator t w₀ ∈ neumannDomain := by
          rw [← coupledOp_domain ρ α β γ hγ, ← coupledSemigroup_generator ρ α β γ hγ,
            S.generator_domain]
          exact S.realOperator_mem_domain
            (by rw [← S.generator_domain, coupledSemigroup_generator, coupledOp_domain]; exact hw₀)
        evalH1 (toH1 (neumannH2Equiv.symm ⟨S.realOperator t w₀, ht⟩ : H2Unit))
          (bdryVal obsAtOne) (bdryVal_mem_Icc obsAtOne) := by
  let S := coupledSemigroup ρ α β γ hγ
  let x₀ := bdryVal obsAtOne
  have hx₀ := bdryVal_mem_Icc obsAtOne
  let y_exact (t : ℝ) : ℝ := ∑' n : ℕ,
    cosineCoeff w₀ n * cosineMode n x₀ * Real.exp (coupledEigenvalue ρ α β γ n * t)
  obtain ⟨M, hM0, hM⟩ := exists_upper_bound_coupledEigenvalue ρ α β γ
  have hsum_abs := summable_abs_cosineCoeff_of_mem_neumannDomain hw₀
  have hterm_le : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) T → ∀ n : ℕ,
      |cosineCoeff w₀ n * cosineMode n x₀ * Real.exp (coupledEigenvalue ρ α β γ n * t)| ≤
        Real.sqrt 2 * Real.exp (M * T) * |cosineCoeff w₀ n| := fun t ht n => by
    have hexp : Real.exp (coupledEigenvalue ρ α β γ n * t) ≤ Real.exp (M * T) := by
      refine Real.exp_le_exp.mpr ?_
      have hlam : coupledEigenvalue ρ α β γ n ≤ M := by
        linarith [hM n, sq_nonneg ((n : ℝ) * Real.pi)]
      exact (mul_le_mul_of_nonneg_right hlam ht.1).trans (mul_le_mul_of_nonneg_left ht.2 hM0)
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |cosineCoeff w₀ n| * |cosineMode n x₀| * Real.exp (coupledEigenvalue ρ α β γ n * t)
        ≤ |cosineCoeff w₀ n| * Real.sqrt 2 * Real.exp (M * T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_cosineMode_le n x₀) (abs_nonneg _))
            hexp (Real.exp_pos _).le (by positivity)
      _ = Real.sqrt 2 * Real.exp (M * T) * |cosineCoeff w₀ n| := by ring
  have hsummable_y : ∀ t ∈ Set.Icc (0 : ℝ) T, Summable fun n : ℕ =>
      cosineCoeff w₀ n * cosineMode n x₀ * Real.exp (coupledEigenvalue ρ α β γ n * t) :=
    fun t ht => Summable.of_norm_bounded (hsum_abs.mul_left _) fun n => by
      simpa only [Real.norm_eq_abs] using hterm_le t ht n
  have hy_cont : ContinuousOn y_exact (Set.Icc 0 T) := by
    refine continuousOn_tsum (fun n => by fun_prop)
      (hsum_abs.mul_left (Real.sqrt 2 * Real.exp (M * T))) fun n t ht => ?_
    simpa only [Real.norm_eq_abs] using hterm_le t ht n
  have hy_mem : MemLp y_exact 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hy_cont
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hy_tend : Tendsto (fun N : ℕ => outputSumLp ρ α β γ obsAtOne T w₀ (Finset.range N))
      atTop (𝓝 (hy_mem.toLp y_exact)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let K := Real.sqrt 2 * Real.exp (M * T)
    have hK : 0 ≤ K := by positivity
    have h0 : Tendsto (fun N : ℕ => K * ∑' k : ℕ, |cosineCoeff w₀ (N + k)|) atTop (𝓝 0) := by
      have hsub : (fun N : ℕ => K * ∑' k : ℕ, |cosineCoeff w₀ (N + k)|) =
          fun N : ℕ => K * ((∑' n : ℕ, |cosineCoeff w₀ n|) -
            ∑ n ∈ Finset.range N, |cosineCoeff w₀ n|) := by
        ext N; congr 1
        have hs := hsum_abs.sum_add_tsum_nat_add N
        have hcom : (∑' k : ℕ, |cosineCoeff w₀ (k + N)|) = ∑' k : ℕ, |cosineCoeff w₀ (N + k)| :=
          tsum_congr fun k => by rw [add_comm]
        linarith
      rw [hsub, show (0 : ℝ) = K * ((∑' n : ℕ, |cosineCoeff w₀ n|) -
          ∑' n : ℕ, |cosineCoeff w₀ n|) by ring]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hsum_abs.hasSum.tendsto_sum_nat)
    have hN_ex : ∀ᶠ N in atTop, K * ∑' k : ℕ, |cosineCoeff w₀ (N + k)| <
        ε / (Real.sqrt T + 1) := by
      refine (Metric.tendsto_nhds.mp h0) (ε / (Real.sqrt T + 1)) (div_pos hε (by positivity))
        |>.mono fun N hN => ?_
      have hnn : 0 ≤ K * ∑' k : ℕ, |cosineCoeff w₀ (N + k)| :=
        mul_nonneg hK (tsum_nonneg fun _ => abs_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hN; exact hN
    refine hN_ex.mono fun N hN => ?_
    rw [dist_eq_norm]
    let B := K * ∑' k : ℕ, |cosineCoeff w₀ (N + k)|
    have hB0 : 0 ≤ B := mul_nonneg hK (tsum_nonneg fun _ => abs_nonneg _)
    have hnorm_sq : ‖outputSumLp ρ α β γ obsAtOne T w₀ (Finset.range N) - hy_mem.toLp y_exact‖ ^ 2 ≤
        T * B ^ 2 := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) T)) := isFiniteMeasure_Ioo_bc 0 T
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      let g := outputSumLp ρ α β γ obsAtOne T w₀ (Finset.range N) - hy_mem.toLp y_exact
      have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) T,
          |outputSumFun ρ α β γ obsAtOne w₀ (Finset.range N) t - y_exact t| ≤ B := fun t ht => by
        have htIcc := Ioo_subset_Icc_self ht
        have hsum_t := hsummable_y t htIcc
        have hsplit := hsum_t.sum_add_tsum_nat_add N
        have heq_sub : outputSumFun ρ α β γ obsAtOne w₀ (Finset.range N) t - y_exact t =
            -∑' k : ℕ, cosineCoeff w₀ (k + N) * cosineMode (k + N) x₀ *
              Real.exp (coupledEigenvalue ρ α β γ (k + N) * t) := by
          dsimp only [outputSumFun, y_exact]; linarith [hsplit]
        rw [heq_sub, abs_neg]
        have hs_k : Summable fun k : ℕ => cosineCoeff w₀ (k + N) * cosineMode (k + N) x₀ *
            Real.exp (coupledEigenvalue ρ α β γ (k + N) * t) :=
          (summable_nat_add_iff N).mpr hsum_t
        have hs_b : Summable fun k : ℕ => K * |cosineCoeff w₀ (N + k)| := by
          have h1 := ((summable_nat_add_iff N).mpr hsum_abs).mul_left K
          exact h1.congr fun k => by ring_nf
        have htsum_le : |∑' k : ℕ, cosineCoeff w₀ (k + N) * cosineMode (k + N) x₀ *
            Real.exp (coupledEigenvalue ρ α β γ (k + N) * t)| ≤
            ∑' k : ℕ, K * |cosineCoeff w₀ (N + k)| :=
          (norm_tsum_le_tsum_norm hs_k.norm).trans
            (Summable.tsum_le_tsum (fun k => by
              rw [Real.norm_eq_abs, add_comm k N]; exact hterm_le t htIcc (N + k))
              hs_k.norm hs_b)
        rw [tsum_mul_left] at htsum_le; exact htsum_le
      have hae_le : (fun t => ‖(g : ℝ → ℝ) t‖ ^ 2) ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
          fun _ => B ^ 2 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          Lp.coeFn_sub (outputSumLp ρ α β γ obsAtOne T w₀ (Finset.range N)) (hy_mem.toLp y_exact),
          outputSumLp_coeFn_ae ρ α β γ obsAtOne T w₀ (Finset.range N),
          hy_mem.coeFn_toLp] with t ht hsub hN_ae hy_ae
        have hg_eq : (g : ℝ → ℝ) t =
            outputSumFun ρ α β γ obsAtOne w₀ (Finset.range N) t - y_exact t := by
          dsimp only [g]; rw [hsub, Pi.sub_apply, hN_ae, hy_ae]
        rw [hg_eq, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpt t ht) 2
      have hg_int : Integrable (fun t => ‖(g : ℝ → ℝ) t‖ ^ 2)
          (volume.restrict (Set.Ioo (0 : ℝ) T)) := by
        have hm := (Lp.memLp g).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hm
      have hint_le : ∫ t in Set.Ioo (0 : ℝ) T, ‖(g : ℝ → ℝ) t‖ ^ 2 ≤
          ∫ _ in Set.Ioo (0 : ℝ) T, B ^ 2 :=
        integral_mono_ae hg_int (integrable_const _) hae_le
      have hconst : ∫ _ in Set.Ioo (0 : ℝ) T, B ^ 2 = T * B ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hT, sub_zero, smul_eq_mul]
      exact hint_le.trans_eq hconst
    have hnorm_le : ‖outputSumLp ρ α β γ obsAtOne T w₀ (Finset.range N) - hy_mem.toLp y_exact‖ ≤
        Real.sqrt T * B := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hT]
      exact hnorm_sq
    calc ‖outputSumLp ρ α β γ obsAtOne T w₀ (Finset.range N) - hy_mem.toLp y_exact‖
        ≤ Real.sqrt T * B := hnorm_le
      _ < (Real.sqrt T + 1) * (ε / (Real.sqrt T + 1)) := by
          rcases eq_or_lt_of_le (Real.sqrt_nonneg T) with h0 | hpos
          · rw [← h0, zero_mul]; positivity
          · exact mul_lt_mul' (by linarith) hN hB0 (by positivity)
      _ = ε := by field_simp
  have heq_Lp : outputMap ρ α β γ hγ obsAtOne T w₀ = hy_mem.toLp y_exact :=
    tendsto_nhds_unique (tendsto_outputSumLp_outputMap ρ α β γ hγ obsAtOne hT w₀) hy_tend
  rw [heq_Lp]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hy_mem.coeFn_toLp] with t ht hty
  rw [hty]
  have ht0 : 0 ≤ t := ht.1.le
  have hmem_t : S.realOperator t w₀ ∈ neumannDomain := by
    rw [← coupledOp_domain ρ α β γ hγ, ← coupledSemigroup_generator ρ α β γ hγ, S.generator_domain]
    exact S.realOperator_mem_domain
      (by rw [← S.generator_domain, coupledSemigroup_generator, coupledOp_domain]; exact hw₀)
  have heval := evalH1_toH1_neumann_eq_tsum (neumannH2Equiv.symm ⟨S.realOperator t w₀, hmem_t⟩)
    x₀ hx₀
  rw [value_coe_neumannH2Equiv_symm] at heval
  rw [heval]
  refine tsum_congr fun n => ?_
  rw [coupledSemigroup_realOperator_cosineCoeff ρ α β γ hγ ht0]; ring

/-- Semigroup shift compatibility for `outputMap`:
`(Ψ_{T₁+T₂} w₀)(T₁ + r) = (Ψ_{T₂} (S(T₁) w₀))(r)` a.e. on `(0, T₂)`. -/
theorem outputMap_shift (ρ α β γ : ℝ) (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (obsAtOne : Bool) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (w₀ : L2Unit) :
    shiftL2Time hT₁ hT₂ le_rfl (outputMap ρ α β γ hγ obsAtOne (T₁ + T₂) w₀) =
      outputMap ρ α β γ hγ obsAtOne T₂ ((coupledSemigroup ρ α β γ hγ).realOperator T₁ w₀) := by
  have h1 := ((shiftL2Time hT₁ hT₂ le_rfl).continuous.tendsto _).comp
    (tendsto_outputSumLp_outputMap ρ α β γ hγ obsAtOne (add_nonneg hT₁ hT₂) w₀)
  have h2 := tendsto_outputSumLp_outputMap ρ α β γ hγ obsAtOne hT₂
    ((coupledSemigroup ρ α β γ hγ).realOperator T₁ w₀)
  refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
  apply Lp.ext
  have hsub : (fun r => T₁ + r) ⁻¹' Set.Ioo (0 : ℝ) (T₁ + T₂) ⊇ Set.Ioo (0 : ℝ) T₂ := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmp := (measurePreserving_add_left volume T₁).restrict_preimage
    (s := Set.Ioo (0 : ℝ) (T₁ + T₂)) measurableSet_Ioo
  have hcomp : (fun r => (outputSumLp ρ α β γ obsAtOne (T₁ + T₂) w₀ (Finset.range N) : ℝ → ℝ)
      (T₁ + r)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T₂)]
      fun r => outputSumFun ρ α β γ obsAtOne w₀ (Finset.range N) (T₁ + r) :=
    ae_restrict_of_ae_restrict_of_subset hsub
      (hmp.quasiMeasurePreserving.ae_eq_comp
        (outputSumLp_coeFn_ae ρ α β γ obsAtOne (T₁ + T₂) w₀ (Finset.range N)))
  filter_upwards [shiftL2Time_coeFn_ae hT₁ hT₂ le_rfl
      (outputSumLp ρ α β γ obsAtOne (T₁ + T₂) w₀ (Finset.range N)),
    outputSumLp_coeFn_ae ρ α β γ obsAtOne T₂
      ((coupledSemigroup ρ α β γ hγ).realOperator T₁ w₀) (Finset.range N),
    hcomp] with r hsh hR hL
  simp only [Function.comp_apply]
  rw [hsh, hL, hR, outputSumFun, outputSumFun]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coupledSemigroup_realOperator_cosineCoeff ρ α β γ hγ hT₁, mul_add, Real.exp_add]; ring

end Papers.arxiv_2309_00093

end
