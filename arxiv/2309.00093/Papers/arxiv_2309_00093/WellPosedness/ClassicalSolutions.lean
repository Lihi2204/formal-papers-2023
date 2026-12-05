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

public import PaperLib.Analysis.Semigroups.Duhamel
public import Papers.arxiv_2309_00093.WellPosedness.BoundaryControl
public import Papers.arxiv_2309_00093.WellPosedness.CoupledWellPosedness
public import Papers.arxiv_2309_00093.WellPosedness.Operators
public import Papers.arxiv_2309_00093.WellPosedness.Stability

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.Generator.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Classical PDE Solutions and Unified Well-Posedness

This module establishes classical $H^2(0, 1)$ boundary-controlled trajectories and unified
Salamon–Weiss well-posedness across all four endpoint configurations (`ctrlAtOne obsAtOne : Bool`)
for Alalabi and Morris (2023, `arXiv:2309.00093v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_00093.continuous_memLp_Ioo`, `liftProfile`, `liftProfileH2`, `liftProfileL2`
* `Papers.arxiv_2309_00093.classicalCoupledPDESolution`, `coupledSystem_wellPosed`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`): `\label{C0 generator}`
  (well-posedness of `\eqref{1}`--`\eqref{4}` on $L^2(0, 1)$ with control/observation at $x = 0$
  or $x = 1$).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2309_00093

/-! ### 4.4 Boundary lifting, differentiable Duhamel, and classical PDE solutions -/

/-- Any continuous real function is square-integrable on a bounded open interval `(a, b)`. -/
theorem continuous_memLp_Ioo (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioo a b)) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact hf.continuousOn
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma setIntegral_Ioo_eq_interval_cwp {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, f x = ∫ x in a..b, f x := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hab]

private lemma ae_imp_of_ae_restrict_Ioo_cwp {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo a b)] g) :
    ∀ᵐ x, x ∈ Ι a b → f x = g x := by
  rw [uIoc_of_le hab, ← ae_restrict_iff' measurableSet_Ioc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h

/-- Canonical `C^∞` boundary-lifting profile on `[0, 1]`:
`(1/2) x^2` when actuating at `x = 1`, `-(1/2)(1 - x)^2` when actuating at `x = 0`. -/
@[expose] def liftProfile (ctrlAtOne : Bool) (x : ℝ) : ℝ :=
  if ctrlAtOne then (1 / 2) * x ^ 2 else -(1 / 2) * (1 - x) ^ 2

private lemma contDiff_liftProfile (ctrlAtOne : Bool) : ContDiff ℝ 2 (liftProfile ctrlAtOne) := by
  unfold liftProfile
  cases ctrlAtOne <;> simp only [↓reduceIte, Bool.false_eq_true] <;> fun_prop

private lemma hasDerivAt_liftProfile (ctrlAtOne : Bool) (x : ℝ) :
    HasDerivAt (liftProfile ctrlAtOne) (if ctrlAtOne then x else 1 - x) x := by
  unfold liftProfile
  cases ctrlAtOne <;> simp only [↓reduceIte, Bool.false_eq_true]
  · have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    exact ((h1.pow 2).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  · exact ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

private lemma deriv_liftProfile (ctrlAtOne : Bool) (x : ℝ) :
    deriv (liftProfile ctrlAtOne) x = if ctrlAtOne then x else 1 - x :=
  (hasDerivAt_liftProfile ctrlAtOne x).deriv

private lemma iteratedDeriv_two_liftProfile (ctrlAtOne : Bool) (x : ℝ) :
    iteratedDeriv 2 (liftProfile ctrlAtOne) x = bdrySign ctrlAtOne := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (liftProfile ctrlAtOne) = fun y => if ctrlAtOne then y else 1 - y :=
    funext (deriv_liftProfile ctrlAtOne)
  rw [heq, bdrySign_def]
  cases ctrlAtOne <;> simp only [↓reduceIte, Bool.false_eq_true]
  · simp
  · simp

private lemma liftProfileH2_exists (ctrlAtOne : Bool) :
    ∃ u : H2Unit,
      TauCeti.Wkp.value 2 u =
        (continuous_memLp_Ioo 0 1 (contDiff_liftProfile ctrlAtOne).continuous).toLp
          (liftProfile ctrlAtOne) ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] deriv (liftProfile ctrlAtOne) ∧
      secondDerivL u = bdrySign ctrlAtOne • cosineBasisFun 0 := by
  have hc : ContDiffOn ℝ 2 (liftProfile ctrlAtOne) (Set.Ioo 0 1) :=
    (contDiff_liftProfile ctrlAtOne).contDiffOn
  have h0 := continuous_memLp_Ioo 0 1 (contDiff_liftProfile ctrlAtOne).continuous
  have h1 := continuous_memLp_Ioo 0 1
    ((contDiff_liftProfile ctrlAtOne).continuous_deriv (by norm_num))
  have h2 : MemLp (iteratedDeriv 2 (liftProfile ctrlAtOne)) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [show iteratedDeriv 2 (liftProfile ctrlAtOne) = fun _ => bdrySign ctrlAtOne from
      funext (iteratedDeriv_two_liftProfile ctrlAtOne)]
    exact continuous_memLp_Ioo 0 1 continuous_const
  obtain ⟨u, hu0, hu1, hu2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hc h0 h1 h2
  refine ⟨u, Lp.ext (hu0.trans h0.coeFn_toLp.symm), hu1, Lp.ext ?_⟩
  refine (secondDerivL_coeFn_ae u).trans (hu2.trans ?_)
  filter_upwards [Lp.coeFn_smul (bdrySign ctrlAtOne) (cosineBasisFun 0),
    cosineBasisFun_coeFn_ae 0] with x hx1 hx2
  rw [iteratedDeriv_two_liftProfile, hx1, Pi.smul_apply, smul_eq_mul, hx2, cosineMode_zero,
    mul_one]

/-- Boundary-lifting profile in `H^2(0, 1)`. -/
def liftProfileH2 (ctrlAtOne : Bool) : H2Unit := (liftProfileH2_exists ctrlAtOne).choose

/-- Boundary-lifting profile embedded in `L^2(0, 1)`. -/
def liftProfileL2 (ctrlAtOne : Bool) : L2Unit :=
  TauCeti.Wkp.value 2 (liftProfileH2 ctrlAtOne)

theorem liftProfileL2_coeFn_ae (ctrlAtOne : Bool) :
    (liftProfileL2 ctrlAtOne : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      liftProfile ctrlAtOne := by
  rw [liftProfileL2, liftProfileH2, (liftProfileH2_exists ctrlAtOne).choose_spec.1]
  exact (continuous_memLp_Ioo 0 1 (contDiff_liftProfile ctrlAtOne).continuous).coeFn_toLp

theorem neumannTraceL_liftProfileH2 (ctrlAtOne : Bool) :
    neumannTraceL (liftProfileH2 ctrlAtOne) = if ctrlAtOne then (0, 1) else (1, 0) := by
  rw [neumannTraceL_apply]
  have hrep : TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one (liftProfileH2 ctrlAtOne) =
      ⟨fun t : Set.Icc (0 : ℝ) 1 => deriv (liftProfile ctrlAtOne) (t : ℝ),
        ((contDiff_liftProfile ctrlAtOne).continuous_deriv
          (by norm_num)).continuousOn.domRestrict⟩ := by
    rw [TauCeti.Wkp.derivIntervalRepresentativeL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff,
      TauCeti.Wkp.value_derivW1pL, liftProfileH2]
    filter_upwards [(liftProfileH2_exists ctrlAtOne).choose_spec.2.1,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI)]; rfl
  rw [hrep]
  cases ctrlAtOne <;> ext <;> simp [deriv_liftProfile]

theorem evalH1_toH1_liftProfileH2 (ctrlAtOne : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    evalH1 (toH1 (liftProfileH2 ctrlAtOne)) x hx = liftProfile ctrlAtOne x := by
  let b1 : H1Unit := toH1 (liftProfileH2 ctrlAtOne)
  have hval : TauCeti.W1p.value b1 = liftProfileL2 ctrlAtOne :=
    TauCeti.Wkp.value_lowerOrder_one (liftProfileH2 ctrlAtOne)
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t : Set.Icc (0 : ℝ) 1 => liftProfile ctrlAtOne (t : ℝ),
      (contDiff_liftProfile ctrlAtOne).continuous.comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one b1 = f := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, hval]
    filter_upwards [liftProfileL2_coeFn_ae ctrlAtOne,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI)]; rfl
  change (TauCeti.W1p.intervalRepresentativeL zero_lt_one b1) ⟨x, hx⟩ = liftProfile ctrlAtOne x
  rw [hrep]; rfl

theorem secondDerivL_liftProfileH2 (ctrlAtOne : Bool) :
    secondDerivL (liftProfileH2 ctrlAtOne) = bdrySign ctrlAtOne • cosineBasisFun 0 :=
  (liftProfileH2_exists ctrlAtOne).choose_spec.2.2

theorem cosineCoeff_secondDerivL_liftProfileH2 (ctrlAtOne : Bool) (n : ℕ) :
    cosineCoeff (secondDerivL (liftProfileH2 ctrlAtOne)) n =
      bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) -
        ((n : ℝ) * Real.pi) ^ 2 * cosineCoeff (liftProfileL2 ctrlAtOne) n := by
  have hibp := inner_secondDerivL_cosineBasisFun (liftProfileH2 ctrlAtOne) n
  rw [neumannTraceL_liftProfileH2 ctrlAtOne] at hibp
  have hval : ⟪TauCeti.Wkp.value 2 (liftProfileH2 ctrlAtOne), cosineBasisFun n⟫_ℝ =
      cosineCoeff (liftProfileL2 ctrlAtOne) n := by
    rw [cosineCoeff_def]; exact real_inner_comm _ _
  rw [hval] at hibp
  rw [cosineCoeff_def, real_inner_comm (secondDerivL _) (cosineBasisFun n), hibp, bdrySign_def,
    bdryVal_def]
  cases ctrlAtOne <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

private lemma summable_abs_cosineCoeff_liftProfileL2 (ctrlAtOne : Bool) :
    Summable fun n : ℕ => |cosineCoeff (liftProfileL2 ctrlAtOne) n| := by
  let b'' := secondDerivL (liftProfileH2 ctrlAtOne)
  have hbd : ∀ n : ℕ, 1 ≤ n →
      |cosineCoeff (liftProfileL2 ctrlAtOne) n| ≤
        (‖b''‖ + Real.sqrt 2) / Real.pi ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
    intro n _
    have hcoeff := cosineCoeff_secondDerivL_liftProfileH2 ctrlAtOne n
    have htri : ((n : ℝ) * Real.pi) ^ 2 * |cosineCoeff (liftProfileL2 ctrlAtOne) n| ≤
        ‖b''‖ + Real.sqrt 2 := by
      have h1 : ((n : ℝ) * Real.pi) ^ 2 * cosineCoeff (liftProfileL2 ctrlAtOne) n =
          bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) - cosineCoeff b'' n := by linarith
      calc ((n : ℝ) * Real.pi) ^ 2 * |cosineCoeff (liftProfileL2 ctrlAtOne) n|
          = |((n : ℝ) * Real.pi) ^ 2 * cosineCoeff (liftProfileL2 ctrlAtOne) n| := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg ((n : ℝ) * Real.pi))]
        _ = |bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) - cosineCoeff b'' n| := by
              rw [h1]
        _ ≤ |bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne)| + |cosineCoeff b'' n| :=
              abs_sub _ _
        _ ≤ Real.sqrt 2 + ‖b''‖ := by
              have hbs := abs_bdrySign ctrlAtOne
              have hc : |cosineCoeff b'' n| ≤ ‖b''‖ := by
                rw [cosineCoeff_def]
                simpa only [orthonormal_cosineBasisFun.norm_eq_one n, one_mul] using
                  abs_real_inner_le_norm (cosineBasisFun n) b''
              rw [abs_mul, hbs, one_mul]
              exact add_le_add (abs_cosineMode_le _ _) hc
        _ = ‖b''‖ + Real.sqrt 2 := add_comm _ _
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hpi_pos : (0 : ℝ) < Real.pi ^ 2 := by positivity
    rw [mul_pow] at htri
    calc |cosineCoeff (liftProfileL2 ctrlAtOne) n|
        = (((n : ℝ) ^ 2 * Real.pi ^ 2) * |cosineCoeff (liftProfileL2 ctrlAtOne) n|) /
            ((n : ℝ) ^ 2 * Real.pi ^ 2) := by
          field_simp [hn_pos.ne', hpi_pos.ne']
      _ ≤ (‖b''‖ + Real.sqrt 2) / ((n : ℝ) ^ 2 * Real.pi ^ 2) :=
          div_le_div_of_nonneg_right htri (by positivity)
      _ = (‖b''‖ + Real.sqrt 2) / Real.pi ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by ring
  have hsum_inv : Summable fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ := by
    simpa only [one_div] using Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun n => hbd (n + 1) (Nat.le_add_left 1 n))
    (((summable_nat_add_iff 1).2 hsum_inv).mul_left ((‖b''‖ + Real.sqrt 2) / Real.pi ^ 2))

private lemma eqOn_Icc_of_ae_eq_Ioo {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hae : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g) :
    Set.EqOn f g (Set.Icc (0 : ℝ) 1) := by
  have heq_Ioo : Set.EqOn f g (Set.Ioo (0 : ℝ) 1) := fun x hx => by
    by_contra hne
    let U := Set.Ioo (0 : ℝ) 1 ∩ {y : ℝ | f y ≠ g y}
    have hU_open : IsOpen U := isOpen_Ioo.inter (isOpen_ne_fun hf hg)
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hx, hne⟩
    have hae' : ∀ᵐ y, y ∈ Set.Ioo (0 : ℝ) 1 → f y = g y :=
      (ae_restrict_iff' measurableSet_Ioo).mp hae
    have hU_zero : volume U = 0 := by
      refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hae')
      simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq] at hy
      push Not; exact hy
    exact hU_pos.ne' hU_zero
  intro x hx
  have hcl : x ∈ closure (Set.Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hx
  exact (heq_Ioo.closure hf hg) hcl

theorem liftProfile_eq_tsum_cosineMode (ctrlAtOne : Bool) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    liftProfile ctrlAtOne x =
      ∑' n : ℕ, cosineCoeff (liftProfileL2 ctrlAtOne) n * cosineMode n x := by
  let c := cosineCoeff (liftProfileL2 ctrlAtOne)
  let s : ℝ → ℝ := fun y => ∑' n : ℕ, c n * cosineMode n y
  have hs_abs := summable_abs_cosineCoeff_liftProfileL2 ctrlAtOne
  have hs_cont : Continuous s := by
    refine continuous_tsum (fun n => continuous_const.mul (continuous_cosineMode n))
      (hs_abs.mul_left (Real.sqrt 2)) fun n y => ?_
    rw [Real.norm_eq_abs, abs_mul, mul_comm (Real.sqrt 2)]
    exact mul_le_mul_of_nonneg_left (abs_cosineMode_le n y) (abs_nonneg _)
  let sL2 : L2Unit := (continuous_memLp_Ioo 0 1 hs_cont).toLp s
  have hsL2_eq : sL2 = liftProfileL2 ctrlAtOne := by
    apply cosineBasis.repr.injective; ext m
    rw [cosineBasis_repr_apply, cosineBasis_repr_apply]
    change cosineCoeff sL2 m = c m
    rw [cosineCoeff_def, real_inner_comm, inner_L2Unit_eq,
      ← setIntegral_Ioo_eq_interval_cwp zero_le_one]
    have hcongr : (fun y => (sL2 : ℝ → ℝ) y * cosineBasisFun m y) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun y => ∑' n : ℕ, c n * cosineMode n y * cosineMode m y := by
      filter_upwards [(continuous_memLp_Ioo 0 1 hs_cont).coeFn_toLp, cosineBasisFun_coeFn_ae m]
        with y hy hm
      rw [hy, hm]; dsimp only [s]; rw [tsum_mul_right]
    have hF_int : ∀ n : ℕ, IntegrableOn (fun y => c n * cosineMode n y * cosineMode m y)
        (Set.Ioo (0 : ℝ) 1) := fun n =>
      ((continuous_const.mul (continuous_cosineMode n)).mul
        (continuous_cosineMode m)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hF_sum : Summable fun n : ℕ =>
        ∫ y in Set.Ioo (0 : ℝ) 1, ‖c n * cosineMode n y * cosineMode m y‖ := by
      refine Summable.of_nonneg_of_le (fun _ =>
          setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _) (fun n => ?_)
        (hs_abs.mul_left 2)
      have hbd : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ‖c n * cosineMode n y * cosineMode m y‖ ≤ 2 * |c n| :=
        fun y _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |c n| * |cosineMode n y| * |cosineMode m y|
              ≤ |c n| * Real.sqrt 2 * Real.sqrt 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (abs_cosineMode_le _ _) (abs_nonneg _))
                  (abs_cosineMode_le _ _) (abs_nonneg _) (by positivity)
            _ = 2 * |c n| := by rw [mul_assoc, Real.mul_self_sqrt zero_le_two, mul_comm]
      calc ∫ y in Set.Ioo (0 : ℝ) 1, ‖c n * cosineMode n y * cosineMode m y‖
          ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, 2 * |c n| :=
            setIntegral_mono_on (hF_int n).norm (integrableOn_const (hs := measure_Ioo_lt_top.ne))
              measurableSet_Ioo hbd
        _ = 2 * |c n| := by
            rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, smul_eq_mul,
              one_mul]
    rw [setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hcongr),
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    have hterm : ∀ n : ℕ, ∫ y in Set.Ioo (0 : ℝ) 1, c n * cosineMode n y * cosineMode m y =
        if n = m then c m else 0 := fun n => by
      have heq : ∫ y in Set.Ioo (0 : ℝ) 1, c n * cosineMode n y * cosineMode m y =
          c n * ⟪cosineBasisFun n, cosineBasisFun m⟫_ℝ := by
        rw [inner_L2Unit_eq, ← setIntegral_Ioo_eq_interval_cwp zero_le_one, ← integral_const_mul]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (cosineBasisFun_coeFn_ae n),
          (ae_restrict_iff' measurableSet_Ioo).mp (cosineBasisFun_coeFn_ae m)] with y hn hm hy
        rw [hn hy, hm hy]; ring
      rw [heq, orthonormal_iff_ite.mp orthonormal_cosineBasisFun n m]
      split_ifs with hnm <;> simp [hnm]
    simp_rw [hterm]; exact tsum_ite_eq m (fun _ => c m)
  have hae : liftProfile ctrlAtOne =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] s := by
    have h1 := (liftProfileL2_coeFn_ae ctrlAtOne).symm
    have h2 := (continuous_memLp_Ioo 0 1 hs_cont).coeFn_toLp
    rw [← hsL2_eq] at h1; exact h1.trans h2
  exact eqOn_Icc_of_ae_eq_Ioo (contDiff_liftProfile ctrlAtOne).continuous hs_cont hae hx

private theorem duhamel_C1_classical_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {f f' : ℝ → X} (hf0 : f 0 = 0) (hf'_cont : ContinuousOn f' (Set.Ici 0))
    (hf_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Set.Ici 0) t) :
    TauCeti.Semigroups.IsInhomogeneousClassicalSolution S.generator f 0 (S.duhamel f 0) := by
  have hf_cont : ContinuousOn f (Set.Ici 0) := fun t ht => (hf_deriv t ht).continuousWithinAt
  let z := S.duhamel f 0
  let z' := S.duhamel f' 0
  have hz'_cont : ContinuousOn z' (Set.Ici 0) := S.continuousOn_duhamel hf'_cont 0
  have hint_eq : ∀ t : ℝ, 0 ≤ t → z t = ∫ r in (0 : ℝ)..t, z' r := by
    intro t ht
    let g_f' : ℝ → X := fun x => f' (max x 0)
    have hg_cont : Continuous g_f' := hf'_cont.comp_continuous (continuous_id.max continuous_const)
      fun x => le_max_right x 0
    let H : ℝ → ℝ → X := fun r u =>
      if u < r then S.realOperator (max u 0) (g_f' (r - u)) else 0
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) t)
    have hS_cont : Continuous fun p : ℝ × ℝ => S.realOperator (max p.2 0) (g_f' (p.1 - p.2)) := by
      rw [← continuousOn_univ]
      exact S.continuousOn_realOperator_apply (continuous_snd.max continuous_const).continuousOn
        (hg_cont.comp (continuous_fst.sub continuous_snd)).continuousOn
    have hH_meas : AEStronglyMeasurable (Function.uncurry H) (μ.prod μ) := by
      have hH_fun : Function.uncurry H = fun p : ℝ × ℝ =>
          if p.2 < p.1 then S.realOperator (max p.2 0) (g_f' (p.1 - p.2)) else 0 :=
        funext fun ⟨_, _⟩ => rfl
      rw [hH_fun]
      exact (hS_cont.stronglyMeasurable.ite (measurableSet_lt measurable_snd measurable_fst)
        stronglyMeasurable_const).aestronglyMeasurable
    have hH_int : Integrable (Function.uncurry H) (μ.prod μ) := by
      have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
      have : IsFiniteMeasure (μ.prod μ) := inferInstance
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        hS_cont.continuousOn
      have hprod_mem : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p ∈ Set.Ioc 0 t ×ˢ Set.Ioc 0 t := by
        dsimp only [μ]
        rw [Measure.prod_restrict (Set.Ioc (0 : ℝ) t) (Set.Ioc (0 : ℝ) t)]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      have hconst : Integrable (fun _ : ℝ × ℝ => max B 0) (μ.prod μ) :=
        integrable_const (max B 0)
      refine hconst.mono' hH_meas (hprod_mem.mono fun p hp => ?_)
      dsimp only [Function.uncurry, H]
      split_ifs
      · exact (hB p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩).trans (le_max_left _ _)
      · simp [le_max_right B 0]
    have hswap := MeasureTheory.integral_integral_swap hH_int
    have hLHS : ∫ r in Set.Ioc (0 : ℝ) t, ∫ u in Set.Ioc (0 : ℝ) t, H r u =
        ∫ r in (0 : ℝ)..t, z' r := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      have hz'r : z' r = ∫ u in Set.Ioc (0 : ℝ) r, S.realOperator u (f' (r - u)) := by
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun u => S.realOperator u (f' (r - u))) r (a := 0) (b := r)
        simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
        rw [show z' r = S.duhamel f' 0 r from rfl,
          S.duhamel_eq_add_intervalIntegral f' 0 hr.1.le, (S.realOperator r).map_zero, zero_add,
          hsub, intervalIntegral.integral_of_le hr.1.le]
      rw [hz'r, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator (s := Set.Ioc (0 : ℝ) r) measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne_r : ∀ᵐ u : ℝ, u ≠ r := ae_iff.mpr (by simp)
      filter_upwards [hne_r] with u hur
      by_cases hut : u ∈ Set.Ioc (0 : ℝ) t
      · rw [Set.indicator_of_mem hut]
        by_cases hur_lt : u < r
        · have hur_mem : u ∈ Set.Ioc (0 : ℝ) r := ⟨hut.1, hur_lt.le⟩
          rw [Set.indicator_of_mem hur_mem]
          simp only [H, hur_lt, ↓reduceIte, g_f', max_eq_left hut.1.le,
            max_eq_left (sub_nonneg.mpr hur_lt.le)]
        · have hur_nmem : u ∉ Set.Ioc (0 : ℝ) r := fun h => hur_lt (lt_of_le_of_ne h.2 hur)
          rw [Set.indicator_of_notMem hur_nmem]
          simp only [H, hur_lt, ↓reduceIte]
      · have hur_nmem : u ∉ Set.Ioc (0 : ℝ) r := fun h => hut ⟨h.1, h.2.trans hr.2⟩
        rw [Set.indicator_of_notMem hut, Set.indicator_of_notMem hur_nmem]
    have hRHS : ∫ u in Set.Ioc (0 : ℝ) t, ∫ r in Set.Ioc (0 : ℝ) t, H r u = z t := by
      have hz_eq : z t = ∫ u in Set.Ioc (0 : ℝ) t, S.realOperator u (f (t - u)) := by
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun u => S.realOperator u (f (t - u))) t (a := 0) (b := t)
        simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
        rw [show z t = S.duhamel f 0 t from rfl,
          S.duhamel_eq_add_intervalIntegral f 0 ht, (S.realOperator t).map_zero, zero_add, hsub,
          intervalIntegral.integral_of_le ht]
      rw [hz_eq]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have h_ind : ∫ r in Set.Ioc (0 : ℝ) t, H r u =
          ∫ r in Set.Ioc u t, S.realOperator u (f' (r - u)) := by
        rw [← integral_indicator measurableSet_Ioc,
          ← integral_indicator (s := Set.Ioc u t) measurableSet_Ioc]
        refine integral_congr_ae ?_
        have hne_u : ∀ᵐ r : ℝ, r ≠ u := ae_iff.mpr (by simp)
        filter_upwards [hne_u] with r hru
        by_cases hrt : r ∈ Set.Ioc (0 : ℝ) t
        · rw [Set.indicator_of_mem hrt]
          by_cases hur_lt : u < r
          · rw [Set.indicator_of_mem (s := Set.Ioc u t) ⟨hur_lt, hrt.2⟩]
            simp only [H, hur_lt, ↓reduceIte, g_f', max_eq_left hu.1.le,
              max_eq_left (sub_nonneg.mpr hur_lt.le)]
          · have hrn : r ∉ Set.Ioc u t := fun h => hur_lt h.1
            rw [Set.indicator_of_notMem hrn]
            simp only [H, hur_lt, ↓reduceIte]
        · have hrn : r ∉ Set.Ioc u t := fun h => hrt ⟨hu.1.trans h.1, h.2⟩
          rw [Set.indicator_of_notMem hrt, Set.indicator_of_notMem hrn]
      rw [h_ind]
      have hf'_iiv : IntervalIntegrable (fun r => f' (r - u)) volume u t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.2]
        exact (ContinuousOn.integrableOn_Icc (hf'_cont.comp
          (continuous_id.sub continuous_const).continuousOn
          fun r hr => sub_nonneg.mpr hr.1)).mono_set Ioc_subset_Icc_self
      rw [← intervalIntegral.integral_of_le hu.2,
        (S.realOperator u).intervalIntegral_comp_comm hf'_iiv]
      congr 1
      have hsub_eq : (∫ r in u..t, f' (r - u)) = ∫ w in (0 : ℝ)..(t - u), f' w := by
        rw [show (fun r => f' (r - u)) = fun r => f' (r + -u) from by ext r; ring_nf,
          intervalIntegral.integral_comp_add_right f' (-u)]
        simp [sub_eq_add_neg]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (sub_nonneg.mpr hu.2)
        (hf_cont.mono Icc_subset_Ici_self)
        (fun w hw => (hf_deriv w hw.1.le).mono fun y hy => (hw.1.trans hy).le)
        ((hf'_cont.mono (uIcc_of_le (sub_nonneg.mpr hu.2) ▸
          Icc_subset_Ici_self)).intervalIntegrable)
      rw [hsub_eq, hftc, hf0, sub_zero]
    exact hRHS.symm.trans (hswap.symm.trans hLHS)
  rw [TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff]
  refine ⟨S.duhamel_zero_right f 0, z', hz'_cont, fun t ht => ?_⟩
  have hz_deriv : HasDerivWithinAt z (z' t) (Set.Ici 0) t := by
    have hiiv : IntervalIntegrable z' volume 0 t :=
      (hz'_cont.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact (intervalIntegral.integral_hasDerivWithinAt_right hiiv
        ((hz'_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioi 0) ((hz'_cont 0 self_mem_Ici).mono Ioi_subset_Ici_self)).congr
        (fun r hr => hint_eq r hr) (hint_eq 0 le_rfl)
    · exact ((intervalIntegral.integral_hasDerivAt_right hiiv
        ((hz'_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
        ((hz'_cont t ht_pos.le).continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt).congr
        (fun r hr => hint_eq r hr) (hint_eq t ht)
  have hslope : Tendsto (fun h => (1 / h) • (z (t + h) - z t)) (𝓝[>] (0 : ℝ)) (𝓝 (z' t)) := by
    have hadd : HasDerivWithinAt (fun h : ℝ => t + h) 1 (Set.Ioi 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add t).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun h : ℝ => z (t + h)) (z' t) (Set.Ioi 0) 0 := by
      simpa only [Function.comp_def, one_smul] using
        hz_deriv.scomp_of_eq 0 hadd (fun _ hh => add_nonneg ht (mem_Ioi.mp hh).le)
          (add_zero t).symm
    have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi (0 : ℝ))).mp
      hcomp
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp [slope_def_module, one_div]
  have havg : Tendsto (fun h => (1 / h) • ∫ s in Set.Ioc (0 : ℝ) h,
      S.realOperator (h - s) (f (t + s))) (𝓝[>] (0 : ℝ)) (𝓝 (f t)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨M_S, hM0, hM⟩ : ∃ M_S : ℝ, 0 < M_S ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ‖S.realOperator τ‖ ≤ M_S := by
      obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hb.one_le
      refine ⟨max (M * Real.exp (|ω|)) 1, by positivity, fun τ hτ => ?_⟩
      refine (hb.bound τ hτ.1).trans (le_max_of_le_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 ?_) hM_pos.le))
      calc ω * τ ≤ |ω * τ| := le_abs_self _
        _ = |ω| * |τ| := abs_mul ω τ
        _ ≤ |ω| * 1 := mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hτ.1]; exact hτ.2)
            (abs_nonneg ω)
        _ = |ω| := mul_one _
    obtain ⟨δ₁, hδ₁, hf_bd⟩ := Metric.continuousWithinAt_iff.mp (hf_cont t ht)
      (ε / (4 * M_S)) (by positivity)
    obtain ⟨δ₂, hδ₂, hS_bd⟩ := Metric.continuousWithinAt_iff.mp
      (S.realOperator_continuousWithinAt (f t) 0) (ε / 4) (by linarith)
    refine ⟨min (min δ₁ δ₂) 1, by positivity, fun h hh_pos hh_lt => ?_⟩
    have hh0 : 0 < h := mem_Ioi.mp hh_pos
    have hh1 : h < 1 := by
      simpa [Real.dist_eq, abs_of_pos hh0] using hh_lt.trans_le (min_le_right _ _)
    have hhδ₁ : h < δ₁ := by
      simpa [Real.dist_eq, abs_of_pos hh0] using
        hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hhδ₂ : h < δ₂ := by
      simpa [Real.dist_eq, abs_of_pos hh0] using
        hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hsub_eq : (1 / h) • (∫ s in Set.Ioc (0 : ℝ) h, S.realOperator (h - s) (f (t + s))) -
        f t = (1 / h) • ∫ s in Set.Ioc (0 : ℝ) h, (S.realOperator (h - s) (f (t + s)) - f t) := by
      have hint_g : IntegrableOn (fun s => S.realOperator (h - s) (f (t + s)))
          (Set.Ioc (0 : ℝ) h) := by
        refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
        exact S.continuousOn_realOperator_apply ((continuous_const.sub continuous_id).continuousOn)
          (hf_cont.comp (continuous_const.add continuous_id).continuousOn
            fun s hs => add_nonneg ht hs.1)
      have hsub_int := integral_sub hint_g
        ((continuousOn_const (c := f t)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      rw [hsub_int, smul_sub, setIntegral_const,
        Real.volume_real_Ioc_of_le hh0.le, sub_zero, smul_smul, one_div_mul_cancel hh0.ne',
        one_smul]
    rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hh0)]
    have hnorm_int : ‖∫ s in Set.Ioc (0 : ℝ) h, (S.realOperator (h - s) (f (t + s)) - f t)‖ ≤
        ∫ _ in Set.Ioc (0 : ℝ) h, (ε / 2) := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_
        (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
        fun s hs => ?_)
      · have hcont_f : ContinuousOn (fun s => f (t + s)) (Set.Icc 0 h) :=
          hf_cont.comp (continuous_const.add continuous_id).continuousOn
            fun r hr => add_nonneg ht hr.1
        have hcont_sub : ContinuousOn (fun s => S.realOperator (h - s) (f (t + s)) - f t)
            (Set.Icc 0 h) :=
          (S.continuousOn_realOperator_apply ((continuous_const.sub continuous_id).continuousOn)
            hcont_f).sub continuousOn_const
        exact hcont_sub.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · have hs0 : 0 ≤ s := hs.1.le
        have hsh : s ≤ h := hs.2
        have hhs1 : h - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have h1 : ‖S.realOperator (h - s) (f (t + s) - f t)‖ < ε / 4 := by
          have hfd : dist (f (t + s)) (f t) < ε / (4 * M_S) := hf_bd (add_nonneg ht hs0)
            (by simpa [Real.dist_eq, abs_of_nonneg hs0] using hsh.trans_lt hhδ₁)
          calc ‖S.realOperator (h - s) (f (t + s) - f t)‖
              ≤ ‖S.realOperator (h - s)‖ * ‖f (t + s) - f t‖ :=
                (S.realOperator (h - s)).le_opNorm _
            _ ≤ M_S * ‖f (t + s) - f t‖ := mul_le_mul_of_nonneg_right (hM _ hhs1) (norm_nonneg _)
            _ < M_S * (ε / (4 * M_S)) :=
                mul_lt_mul_of_pos_left (dist_eq_norm (f (t + s)) (f t) ▸ hfd) hM0
            _ = ε / 4 := by field_simp [hM0.ne']
        have h2 : ‖S.realOperator (h - s) (f t) - f t‖ < ε / 4 := by
          have hS0 : S.realOperator 0 (f t) = f t := S.realOperator_zero_apply _
          have hSd := hS_bd (sub_nonneg.mpr hsh)
            (by simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsh)] using
              (sub_le_self h hs0).trans_lt hhδ₂)
          rw [hS0] at hSd
          exact dist_eq_norm (S.realOperator (h - s) (f t)) (f t) ▸ hSd
        calc ‖S.realOperator (h - s) (f (t + s)) - f t‖
            = ‖S.realOperator (h - s) (f (t + s) - f t) +
                (S.realOperator (h - s) (f t) - f t)‖ := by
              rw [(S.realOperator (h - s)).map_sub]; abel_nf
          _ ≤ ‖S.realOperator (h - s) (f (t + s) - f t)‖ +
                ‖S.realOperator (h - s) (f t) - f t‖ := norm_add_le _ _
          _ ≤ ε / 4 + ε / 4 := (add_lt_add h1 h2).le
          _ = ε / 2 := by ring
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hh0.le, sub_zero] at hnorm_int
    calc (1 / h) * ‖∫ s in Set.Ioc (0 : ℝ) h, (S.realOperator (h - s) (f (t + s)) - f t)‖
        ≤ (1 / h) * (h * (ε / 2)) := mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = ε / 2 := by field_simp [hh0.ne']
      _ < ε := half_lt_self hε
  have hgen_lim : Tendsto (fun h => (1 / h) • (S.realOperator h (z t) - z t))
      (𝓝[>] (0 : ℝ)) (𝓝 (z' t - f t)) := by
    refine (hslope.sub havg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hcoc := S.duhamel_add_right hf_cont 0 ht hh.le
    have hdiff : z (t + h) - z t = (S.realOperator h (z t) - z t) +
        ∫ s in Set.Ioc (0 : ℝ) h, S.realOperator (h - s) (f (t + s)) := by
      rw [show z (t + h) = S.realOperator h (z t) +
        ∫ s in Set.Ioc (0 : ℝ) h, S.realOperator (h - s) (f (t + s)) from hcoc]; abel
    rw [hdiff, smul_add, add_sub_cancel_right]
  have hmem : z t ∈ S.domain := (S.mem_domain_iff_tendsto (z t)).mpr ⟨z' t - f t, hgen_lim⟩
  have hdom : z t ∈ S.generator.domain := by rw [S.generator_domain]; exact hmem
  refine ⟨hdom, hz_deriv, ?_⟩
  rw [S.generator_eq_of_tendsto hmem hgen_lim]; abel

private theorem duhamel_C1_classical {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {w₀ : X} (hw₀ : w₀ ∈ S.domain) {f f' : ℝ → X} (hf0 : f 0 = 0)
    (hf'_cont : ContinuousOn f' (Set.Ici 0))
    (hf_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Set.Ici 0) t) :
    TauCeti.Semigroups.IsInhomogeneousClassicalSolution S.generator f w₀ (S.duhamel f w₀) := by
  have hhom := (S.isClassicalSolution_realOperator ⟨w₀, hw₀⟩).isInhomogeneousClassicalSolution_zero
  have hinhom := duhamel_C1_classical_zero S hf0 hf'_cont hf_deriv
  have hsum := hhom.add hinhom
  rw [zero_add, add_zero] at hsum
  exact hsum.congr (Set.eqOn_refl f _) fun t _ =>
    (S.duhamel_eq_realOperator_add_duhamel_zero f w₀ t).symm

private lemma linearPMap_congr_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : X →ₗ.[ℝ] X} (h : A = B) (x : X) (hx : x ∈ A.domain) :
    A ⟨x, hx⟩ = B ⟨x, h ▸ hx⟩ := by
  cases h; rfl

/-- Classical `H^2(0, 1)` well-posedness and boundary trace agreement for the coupled
parabolic–elliptic system: for any `w₀ ∈ D(A)` and compatible smooth boundary input `u ∈ C^2`
(`u(0) = u'(0) = 0`), there exist explicit `H^2(0, 1)` trajectories `(w(t), v(t))` solving
the PDE system classically on `[0, ∞)`, coinciding with `mildState` on `[0, T]`, and whose
Dirichlet trace equals `Ψ_T w₀ + 𝔽_T u` a.e. on `(0, T)`. -/
theorem classicalCoupledPDESolution (ρ α β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (ctrlAtOne obsAtOne : Bool)
    {w₀ : L2Unit} (hw₀ : w₀ ∈ neumannDomain) {u : ℝ → ℝ} (hu_cd : ContDiff ℝ 2 u)
    (hu0 : u 0 = 0) (hu'0 : deriv u 0 = 0) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (wH2 vH2 : ℝ → H2Unit),
      let w : ℝ → L2Unit := fun t => TauCeti.Wkp.value 2 (wH2 t)
      let v : ℝ → L2Unit := fun t => TauCeti.Wkp.value 2 (vH2 t)
      let uL2 : L2Time T := (continuous_memLp_Ioo 0 T hu_cd.continuous).toLp u
      w 0 = w₀ ∧
      (∀ t ∈ Set.Icc 0 T, w t = mildState ρ α β γ hγ ctrlAtOne w₀ uL2 t) ∧
      (∃ w' : ℝ → L2Unit, ContinuousOn w' (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt w (w' t) (Set.Ici 0) t ∧
          w' t = secondDerivL (wH2 t) - ρ • w t + α • v t) ∧
      (∀ t : ℝ, 0 ≤ t → secondDerivL (vH2 t) - γ • v t + β • w t = 0) ∧
      (∀ t : ℝ, 0 ≤ t → neumannTraceL (wH2 t) = if ctrlAtOne then (0, u t) else (u t, 0)) ∧
      (∀ t : ℝ, 0 ≤ t → neumannTraceL (vH2 t) = (0, 0)) ∧
      (fun t => evalH1 (toH1 (wH2 t)) (bdryVal obsAtOne) (bdryVal_mem_Icc obsAtOne)) =ᵐ[
          volume.restrict (Set.Ioo (0 : ℝ) T)]
        (outputMap ρ α β γ hγ obsAtOne T w₀ +
          ioMap ρ α β γ ctrlAtOne obsAtOne T uL2 : L2Time T) := by
  let S := coupledSemigroup ρ α β γ hγ
  have hw₀_S : w₀ ∈ S.domain := by
    rw [← S.generator_domain, coupledSemigroup_generator, coupledOp_domain]; exact hw₀
  let bH2 : H2Unit := liftProfileH2 ctrlAtOne
  let bL2 : L2Unit := liftProfileL2 ctrlAtOne
  let b₁ : L2Unit := secondDerivL bH2 - ρ • bL2 + α • ellipticOpInv γ hγ (β • bL2)
  let u' : ℝ → ℝ := deriv u
  let u'' : ℝ → ℝ := deriv u'
  have hu_diff : Differentiable ℝ u := hu_cd.differentiable (by norm_num)
  have hu'_cd : ContDiff ℝ 1 u' := (contDiff_succ_iff_deriv.mp hu_cd).2.2
  have hu'_cont : Continuous u' := hu'_cd.continuous
  have hu'_diff : Differentiable ℝ u' := hu'_cd.differentiable (by norm_num)
  have hu''_cont : Continuous u'' := hu'_cd.continuous_deriv le_rfl
  let f : ℝ → L2Unit := fun t => u t • b₁ - u' t • bL2
  let f' : ℝ → L2Unit := fun t => u' t • b₁ - u'' t • bL2
  have hf0 : f 0 = 0 := by dsimp only [f, u']; simp [hu0, hu'0]
  have hf'_cont : ContinuousOn f' (Set.Ici 0) :=
    ((hu'_cont.smul continuous_const).sub (hu''_cont.smul continuous_const)).continuousOn
  have hf_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Set.Ici 0) t := fun t _ =>
    (((hu_diff t).hasDerivAt.smul_const b₁).sub
      ((hu'_diff t).hasDerivAt.smul_const bL2)).hasDerivWithinAt
  have hcl := duhamel_C1_classical S hw₀_S hf0 hf'_cont hf_deriv
  rw [TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff] at hcl
  obtain ⟨hz0, z', hz'_cont, hz_step⟩ := hcl
  let z := S.duhamel f w₀
  have hz_dom : ∀ t : ℝ, 0 ≤ t → z t ∈ neumannDomain := fun t ht => by
    have hmem := (hz_step t ht).choose
    dsimp only [S] at hmem
    rwa [coupledSemigroup_generator, coupledOp_domain] at hmem
  let zH2 : ℝ → H2Unit := fun t =>
    if ht : 0 ≤ t then (neumannH2Equiv.symm ⟨z t, hz_dom t ht⟩ : H2Unit) else 0
  let wH2 : ℝ → H2Unit := fun t => zH2 t + u t • bH2
  let vH2 : ℝ → H2Unit := fun t =>
    (neumannH2Equiv.symm ⟨ellipticOpInv γ hγ (β • TauCeti.Wkp.value 2 (wH2 t)),
      ellipticOpInv_mem_neumannDomain γ hγ _⟩ : H2Unit)
  have hzt_val : ∀ {t : ℝ}, 0 ≤ t → TauCeti.Wkp.value 2 (zH2 t) = z t := fun {t} ht => by
    dsimp only [zH2]; rw [dite_eq_left ht, value_coe_neumannH2Equiv_symm]
  have hwt_val : ∀ {t : ℝ}, 0 ≤ t → TauCeti.Wkp.value 2 (wH2 t) = z t + u t • bL2 :=
    fun {t} ht => by
      dsimp only [wH2]
      rw [TauCeti.Wkp.value_add, TauCeti.Wkp.value_smul, hzt_val ht]; rfl
  have hcoeff_w : ∀ {t : ℝ}, 0 ≤ t → ∀ n : ℕ,
      cosineCoeff (TauCeti.Wkp.value 2 (wH2 t)) n =
        cosineCoeff w₀ n * Real.exp (coupledEigenvalue ρ α β γ n * t) +
          bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) *
            ∫ s in (0 : ℝ)..t, Real.exp (coupledEigenvalue ρ α β γ n * (t - s)) * u s := by
    intro t ht n
    rw [hwt_val ht, cosineCoeff_add, cosineCoeff_smul]
    let c_n : ℝ → ℝ := fun s => cosineCoeff (z s) n
    have hb₁_coeff : cosineCoeff b₁ n =
        bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) +
          coupledEigenvalue ρ α β γ n * cosineCoeff bL2 n := by
      dsimp only [b₁, bL2]
      rw [cosineCoeff_add, cosineCoeff_sub, cosineCoeff_smul, cosineCoeff_smul,
        cosineCoeff_secondDerivL_liftProfileH2 ctrlAtOne n, ellipticOpInv_cosineCoeff,
        cosineCoeff_smul, coupledEigenvalue_def]
      have hne : γ + ((n : ℝ) * Real.pi) ^ 2 ≠ 0 := fun h => hγ n (by linarith)
      rw [mul_pow] at hne ⊢; field_simp [hne]; ring
    have hf_coeff : ∀ s : ℝ, cosineCoeff (f s) n =
        bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) * u s +
          (coupledEigenvalue ρ α β γ n * u s - u' s) * cosineCoeff bL2 n := fun s => by
      dsimp only [f]
      rw [cosineCoeff_sub, cosineCoeff_smul, cosineCoeff_smul, hb₁_coeff]; ring
    have hc_deriv : ∀ s : ℝ, 0 ≤ s →
        HasDerivWithinAt c_n (coupledEigenvalue ρ α β γ n * c_n s + cosineCoeff (f s) n)
          (Set.Ici 0) s := fun s hs => by
      obtain ⟨hdom_s, hs_deriv, hs_eq⟩ := hz_step s hs
      have hlin : HasDerivWithinAt (fun r => ⟪cosineBasisFun n, z r⟫_ℝ)
          ⟪cosineBasisFun n, z' s⟫_ℝ (Set.Ici 0) s :=
        (innerSL ℝ (cosineBasisFun n)).hasFDerivAt.comp_hasDerivWithinAt s hs_deriv
      have heq_rhs : ⟪cosineBasisFun n, z' s⟫_ℝ =
          coupledEigenvalue ρ α β γ n * c_n s + cosineCoeff (f s) n := by
        rw [hs_eq, inner_add_right,
          linearPMap_congr_apply (coupledSemigroup_generator ρ α β γ hγ) (z s) hdom_s,
          ← cosineCoeff_def (f s) n, real_inner_comm _ (cosineBasisFun n),
          inner_coupledOp_cosineBasisFun ρ α β γ hγ ⟨z s, _⟩ n]
      exact heq_rhs ▸ hlin
    let lam := coupledEigenvalue ρ α β γ n
    let g : ℝ → ℝ := fun s => Real.exp (lam * (t - s)) * c_n s
    have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
      refine ContinuousOn.mul ?_ fun s hs => ((hc_deriv s hs.1).continuousWithinAt).mono
        Icc_subset_Ici_self
      exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn
    have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        HasDerivWithinAt g (Real.exp (lam * (t - s)) * cosineCoeff (f s) n)
          (Set.Ioi s) s := fun s hs => by
      have he_deriv : HasDerivWithinAt (fun r => Real.exp (lam * (t - r)))
          (-lam * Real.exp (lam * (t - s))) (Set.Ioi s) s := by
        have hlin : HasDerivAt (fun r => lam * (t - r)) (-lam) s := by
          simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul lam
        simpa [mul_comm] using (hlin.exp).hasDerivWithinAt
      have hc_s := (hc_deriv s hs.1.le).mono (Set.Ioi_subset_Ici hs.1.le)
      have hmul := he_deriv.mul hc_s
      convert hmul using 1; ring
    have hg_int : IntervalIntegrable
        (fun s => Real.exp (lam * (t - s)) * cosineCoeff (f s) n) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht]
      refine (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn.mul ?_
      intro s _
      simp_rw [hf_coeff]
      exact (((continuous_const.mul hu_cd.continuous).add
        (((continuous_const.mul hu_cd.continuous).sub hu'_cont).mul
          continuous_const)).continuousAt.continuousWithinAt)
    have hftc_z :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hg_cont hg_deriv hg_int
    have hgt : g t = c_n t := by simp [g]
    have hg0 : g 0 = Real.exp (lam * t) * cosineCoeff w₀ n := by
      simp [g, c_n, show z 0 = w₀ from hz0]
    have hc_z : c_n t = cosineCoeff w₀ n * Real.exp (lam * t) +
        ∫ s in (0 : ℝ)..t, Real.exp (lam * (t - s)) * cosineCoeff (f s) n := by
      linarith [hftc_z, hgt, hg0]
    let p : ℝ → ℝ := fun s => -Real.exp (lam * (t - s)) * u s
    have hp_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        HasDerivWithinAt p (Real.exp (lam * (t - s)) * (lam * u s - u' s))
          (Set.Ioi s) s := fun s _ => by
      have he_deriv : HasDerivAt (fun r => -Real.exp (lam * (t - r)))
          (lam * Real.exp (lam * (t - s))) s := by
        have hlin : HasDerivAt (fun r => lam * (t - r)) (-lam) s := by
          simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul lam
        convert (hlin.exp).neg using 1; ring
      have hp_mul := he_deriv.mul (hu_diff s).hasDerivAt
      convert hp_mul.hasDerivWithinAt using 1; ring
    have hp_int : IntervalIntegrable
        (fun s => Real.exp (lam * (t - s)) * (lam * u s - u' s)) volume 0 t :=
      (((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).mul
        ((continuous_const.mul hu_cd.continuous).sub hu'_cont)).continuousOn).intervalIntegrable
    have hp_cont : ContinuousOn p (Set.Icc 0 t) :=
      (((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).neg.mul hu_cd.continuous)).continuousOn
    have hftc_p :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hp_cont hp_deriv hp_int
    have hpt : p t = -u t := by simp [p]
    have hp0 : p 0 = 0 := by simp [p, hu0]
    have hibp : ∫ s in (0 : ℝ)..t, Real.exp (lam * (t - s)) * (lam * u s - u' s) = -u t := by
      linarith [hftc_p, hpt, hp0]
    have hi1 : IntervalIntegrable
        (fun s => bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) *
          (Real.exp (lam * (t - s)) * u s)) volume 0 t :=
      ((continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).mul
        hu_cd.continuous)).continuousOn).intervalIntegrable
    have hi2 : IntervalIntegrable
        (fun s => cosineCoeff bL2 n *
          (Real.exp (lam * (t - s)) * (lam * u s - u' s))) volume 0 t :=
      (hp_int.const_mul (cosineCoeff bL2 n))
    have hsplit_int : ∫ s in (0 : ℝ)..t, Real.exp (lam * (t - s)) * cosineCoeff (f s) n =
        bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) *
            (∫ s in (0 : ℝ)..t, Real.exp (lam * (t - s)) * u s) -
          u t * cosineCoeff bL2 n := by
      have heq_in : (fun s => Real.exp (lam * (t - s)) * cosineCoeff (f s) n) =
          fun s => bdrySign ctrlAtOne * cosineMode n (bdryVal ctrlAtOne) *
            (Real.exp (lam * (t - s)) * u s) +
            cosineCoeff bL2 n * (Real.exp (lam * (t - s)) * (lam * u s - u' s)) := by
        ext s; rw [hf_coeff s]; ring
      rw [heq_in, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hibp]; ring
    dsimp only [c_n] at hc_z
    rw [hc_z, hsplit_int]; ring
  refine ⟨wH2, vH2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [wH2, zH2]
    rw [dite_eq_left le_rfl, hu0, zero_smul, add_zero, value_coe_neumannH2Equiv_symm]; exact hz0
  · intro t ht
    let uL2 : L2Time T := (continuous_memLp_Ioo 0 T hu_cd.continuous).toLp u
    apply cosineBasis.repr.injective; ext n
    rw [cosineBasis_repr_apply, cosineBasis_repr_apply, hcoeff_w ht.1 n,
      mildState_eq_of_mem_Icc ρ α β γ hγ ctrlAtOne w₀ ht.1 ht.2 uL2, cosineCoeff_add,
      coupledSemigroup_realOperator_cosineCoeff ρ α β γ hγ ht.1,
      cosineCoeff_inputMap ρ α β γ hγ ctrlAtOne ht.1, mul_comm (cosineCoeff w₀ n) _]
    congr 2
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) T :=
      Set.Ioo_subset_Ioo (le_refl 0) ht.2
    have hres : (uL2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)] u :=
      (continuous_memLp_Ioo 0 T hu_cd.continuous).coeFn_toLp
    have hres_t := ae_restrict_of_ae_restrict_of_subset hsub hres
    have hrestrict : (restrictL2Time ht.2 uL2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) t)] u :=
      (restrictL2Time_coeFn_ae ht.2 uL2).trans hres_t
    filter_upwards [ae_imp_of_ae_restrict_Ioo_cwp ht.1 hrestrict] with s hs hs_mem
    rw [hs hs_mem]
  · let w' : ℝ → L2Unit := fun t => z' t + u' t • bL2
    refine ⟨w', hz'_cont.add (hu'_cont.continuousOn.smul continuousOn_const), fun t ht => ?_⟩
    have hw_eq : ∀ s : ℝ, 0 ≤ s → TauCeti.Wkp.value 2 (wH2 s) = z s + u s • bL2 := fun s hs =>
      hwt_val hs
    have hderiv_raw : HasDerivWithinAt (fun s => z s + u s • bL2) (w' t) (Set.Ici 0) t :=
      (hz_step t ht).choose_spec.1.add ((hu_diff t).hasDerivAt.smul_const bL2).hasDerivWithinAt
    refine ⟨hderiv_raw.congr (fun s hs => hw_eq s hs) (hw_eq t ht), ?_⟩
    have hz_eq := (hz_step t ht).choose_spec.2
    rw [linearPMap_congr_apply (coupledSemigroup_generator ρ α β γ hγ) (z t)
      (hz_step t ht).choose] at hz_eq
    have hmem_cop : z t ∈ (coupledOp ρ α β γ hγ).domain :=
      (coupledOp_domain ρ α β γ hγ).symm ▸ hz_dom t ht
    have hcop : coupledOp ρ α β γ hγ ⟨z t, hmem_cop⟩ =
        secondDerivL (zH2 t) - ρ • z t + α • ellipticOpInv γ hγ (β • z t) := by
      rw [coupledOp_apply, laplacianNeumann_apply]
      have hlap : (neumannH2Equiv.symm ⟨z t, hmem_cop⟩ : H2Unit) = zH2 t := by
        dsimp only [zH2]; rw [dite_eq_left ht]
      rw [hlap]; dsimp only
      rw [mul_smul α β, ← (ellipticOpInv γ hγ).map_smul]
    have hv_eq : TauCeti.Wkp.value 2 (vH2 t) =
        ellipticOpInv γ hγ (β • TauCeti.Wkp.value 2 (wH2 t)) := by
      dsimp only [vH2]; rw [value_coe_neumannH2Equiv_symm]
    dsimp only [w']
    rw [hw_eq t ht, hv_eq, hw_eq t ht, hz_eq, hcop]
    dsimp only [f, b₁, wH2]
    rw [secondDerivL.map_add, secondDerivL.map_smul,
      smul_add (β : ℝ) (z t) (u t • bL2), (ellipticOpInv γ hγ).map_add,
      smul_comm β (u t) bL2, (ellipticOpInv γ hγ).map_smul (u t) (β • bL2)]
    module
  · intro t _
    have he := ellipticOp_comp_ellipticOpInv γ hγ (β • TauCeti.Wkp.value 2 (wH2 t))
    rw [ellipticOp_apply, laplacianNeumann_apply] at he
    have hv_val : ellipticOpInv γ hγ (β • TauCeti.Wkp.value 2 (wH2 t)) =
        TauCeti.Wkp.value 2 (vH2 t) := by
      dsimp only [vH2]; rw [value_coe_neumannH2Equiv_symm]
    change γ • ellipticOpInv γ hγ (β • TauCeti.Wkp.value 2 (wH2 t)) - secondDerivL (vH2 t) =
        β • TauCeti.Wkp.value 2 (wH2 t) at he
    rw [hv_val] at he
    calc secondDerivL (vH2 t) - γ • TauCeti.Wkp.value 2 (vH2 t) +
          β • TauCeti.Wkp.value 2 (wH2 t)
        = -(γ • TauCeti.Wkp.value 2 (vH2 t) - secondDerivL (vH2 t) -
            β • TauCeti.Wkp.value 2 (wH2 t)) := by abel
      _ = 0 := by rw [sub_eq_zero.mpr he, neg_zero]
  · intro t ht
    have hz_tr : neumannTraceL (zH2 t) = (0, 0) := by
      dsimp only [zH2]; rw [dite_eq_left ht]
      exact (mem_neumannH2Submodule_iff _).mp (neumannH2Equiv.symm _).property
    dsimp only [wH2]
    rw [neumannTraceL.map_add, neumannTraceL.map_smul, hz_tr, neumannTraceL_liftProfileH2 ctrlAtOne]
    cases ctrlAtOne <;> ext <;> simp
  · intro t _
    exact (mem_neumannH2Submodule_iff _).mp (neumannH2Equiv.symm _).property
  · let uL2 : L2Time T := (continuous_memLp_Ioo 0 T hu_cd.continuous).toLp u
    let x₀ := bdryVal obsAtOne
    let x_c := bdryVal ctrlAtOne
    have hx₀ := bdryVal_mem_Icc obsAtOne
    obtain ⟨M, hM0, hM⟩ := exists_upper_bound_coupledEigenvalue ρ α β γ
    obtain ⟨U, hU⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cd.continuous.continuousOn
    let U₀ := max U 0
    have hU₀ : 0 ≤ U₀ := le_max_right _ _
    have hu_bd : ∀ s ∈ Set.Icc (0 : ℝ) T, |u s| ≤ U₀ := fun s hs =>
      (hU s hs).trans (le_max_left _ _)
    have hΨ_ae : (outputMap ρ α β γ hγ obsAtOne T w₀ : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) T)]
        fun t => ∑' n : ℕ, cosineCoeff w₀ n * cosineMode n x₀ *
          Real.exp (coupledEigenvalue ρ α β γ n * t) := by
      refine (outputMap_eq_trace_of_mem_neumannDomain ρ α β γ hγ obsAtOne hT hw₀).trans ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hmem_t : S.realOperator t w₀ ∈ neumannDomain := by
        have h1 := S.realOperator_mem_domain hw₀_S (s := t)
        dsimp only [S] at h1 ⊢
        rwa [← (coupledSemigroup ρ α β γ hγ).generator_domain, coupledSemigroup_generator,
          coupledOp_domain] at h1
      rw [evalH1_toH1_neumann_eq_tsum (neumannH2Equiv.symm ⟨S.realOperator t w₀, hmem_t⟩)
        x₀ hx₀, value_coe_neumannH2Equiv_symm]
      refine tsum_congr fun n => ?_
      rw [coupledSemigroup_realOperator_cosineCoeff ρ α β γ hγ ht.1.le]; ring
    have hadd_ae := Lp.coeFn_add (outputMap ρ α β γ hγ obsAtOne T w₀)
      (ioMap ρ α β γ ctrlAtOne obsAtOne T uL2)
    have hio_ae := ioMap_coeFn_ae ρ α β γ ctrlAtOne obsAtOne T uL2
    have hu_ae : (uL2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)] u :=
      (continuous_memLp_Ioo 0 T hu_cd.continuous).coeFn_toLp
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hadd_ae, hΨ_ae, hio_ae]
      with t ht hadd hΨ hio
    rw [hadd, Pi.add_apply, hΨ, hio]
    have ht0 : 0 ≤ t := ht.1.le
    have hzt_eval : evalH1 (toH1 (zH2 t)) x₀ hx₀ =
        ∑' n : ℕ, cosineCoeff (z t) n * cosineMode n x₀ := by
      have hev := evalH1_toH1_neumann_eq_tsum ⟨zH2 t, by
          dsimp only [zH2]; rw [dite_eq_left ht0]; exact (neumannH2Equiv.symm _).property⟩ x₀ hx₀
      simpa only [hzt_val ht0] using hev
    have hbt_eval : evalH1 (toH1 bH2) x₀ hx₀ =
        ∑' n : ℕ, cosineCoeff bL2 n * cosineMode n x₀ := by
      rw [evalH1_toH1_liftProfileH2 ctrlAtOne hx₀]
      exact liftProfile_eq_tsum_cosineMode ctrlAtOne hx₀
    have hsum_z : Summable fun n : ℕ => cosineCoeff (z t) n * cosineMode n x₀ := by
      refine Summable.of_norm_bounded
        ((summable_abs_cosineCoeff_of_mem_neumannDomain (hz_dom t ht0)).mul_left (Real.sqrt 2))
        fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm (Real.sqrt 2)]
      exact mul_le_mul_of_nonneg_left (abs_cosineMode_le _ _) (abs_nonneg _)
    have hsum_b : Summable fun n : ℕ => u t * (cosineCoeff bL2 n * cosineMode n x₀) := by
      refine (Summable.of_norm_bounded
        ((summable_abs_cosineCoeff_liftProfileL2 ctrlAtOne).mul_left (Real.sqrt 2))
        fun n => ?_).mul_left (u t)
      rw [Real.norm_eq_abs, abs_mul, mul_comm (Real.sqrt 2)]
      exact mul_le_mul_of_nonneg_left (abs_cosineMode_le _ _) (abs_nonneg _)
    have hw_eval : evalH1 (toH1 (wH2 t)) x₀ hx₀ =
        ∑' n : ℕ, cosineCoeff (TauCeti.Wkp.value 2 (wH2 t)) n * cosineMode n x₀ := by
      dsimp only [wH2]
      rw [evalH1_toH1_add _ _ hx₀, evalH1_toH1_smul _ _ hx₀, hzt_eval, hbt_eval, ← tsum_mul_left,
        ← hsum_z.tsum_add hsum_b]
      refine tsum_congr fun n => ?_
      rw [hwt_val ht0, cosineCoeff_add, cosineCoeff_smul]; ring
    let F : ℕ → ℝ → ℝ := fun n s =>
      bdrySign ctrlAtOne * cosineMode n x₀ * cosineMode n x_c *
        (Real.exp (coupledEigenvalue ρ α β γ n * (t - s)) * u s)
    have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioo (0 : ℝ) t) := fun n =>
      ((continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).mul
        hu_cd.continuous)).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hF_sum : Summable fun n : ℕ => ∫ s in Set.Ioo (0 : ℝ) t, ‖F n s‖ := by
      have hinv2 : Summable fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ := by
        simpa only [one_div] using Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)
      let C_sum : ℝ := 2 * U₀ * Real.exp (M * T) / Real.pi ^ 2
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ =>
          setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _) (fun n => ?_)
        (((summable_nat_add_iff 1).mpr hinv2).mul_left C_sum)
      let N : ℕ := n + 1
      have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
      have hbd_pt : ∀ s ∈ Set.Ioo (0 : ℝ) t, ‖F N s‖ ≤
          2 * U₀ * Real.exp (M * T) * Real.exp (-((N : ℝ) * Real.pi) ^ 2 * (t - s)) :=
        fun s hs => by
          have hbs : |bdrySign ctrlAtOne| = 1 := abs_bdrySign ctrlAtOne
          have hmode : |cosineMode N x₀| * |cosineMode N x_c| ≤ 2 := by
            calc |cosineMode N x₀| * |cosineMode N x_c|
                ≤ Real.sqrt 2 * Real.sqrt 2 :=
                  mul_le_mul (abs_cosineMode_le _ _) (abs_cosineMode_le _ _)
                    (abs_nonneg _) (Real.sqrt_nonneg _)
              _ = 2 := Real.mul_self_sqrt zero_le_two
          have hu_s : |u s| ≤ U₀ := hu_bd s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
          have hexp_s : Real.exp (coupledEigenvalue ρ α β γ N * (t - s)) ≤
              Real.exp (M * T) * Real.exp (-((N : ℝ) * Real.pi) ^ 2 * (t - s)) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have hlam := hM N
            have hts0 : 0 ≤ t - s := by linarith [hs.2]
            have htsT : t - s ≤ T := by linarith [hs.1, ht.2]
            have hMT : M * (t - s) ≤ M * T := mul_le_mul_of_nonneg_left htsT hM0
            nlinarith [mul_le_mul_of_nonneg_right hlam hts0]
          simp only [F, Real.norm_eq_abs, abs_mul, hbs, one_mul, abs_of_pos (Real.exp_pos _)]
          calc |cosineMode N x₀| * |cosineMode N x_c| *
                (Real.exp (coupledEigenvalue ρ α β γ N * (t - s)) * |u s|)
              ≤ 2 * (Real.exp (M * T) * Real.exp (-((N : ℝ) * Real.pi) ^ 2 * (t - s)) * U₀) :=
                mul_le_mul hmode (mul_le_mul hexp_s hu_s (abs_nonneg _) (by positivity))
                  (by positivity) zero_le_two
            _ = _ := by ring
      have hint_exp : ∫ s in Set.Ioo (0 : ℝ) t,
          Real.exp (-((N : ℝ) * Real.pi) ^ 2 * (t - s)) ≤ 1 / ((N : ℝ) * Real.pi) ^ 2 := by
        let k := ((N : ℝ) * Real.pi) ^ 2
        have hk : 0 < k := by positivity
        change ∫ s in Set.Ioo (0 : ℝ) t, Real.exp (-k * (t - s)) ≤ 1 / k
        have hcomp := intervalIntegral.integral_comp_sub_left (fun r => Real.exp (-k * r)) t
          (a := 0) (b := t)
        rw [sub_self, sub_zero] at hcomp
        have hint_val : ∫ τ in (0 : ℝ)..t, Real.exp (-k * τ) = (1 - Real.exp (-k * t)) / k := by
          have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
              HasDerivAt (fun τ => -(1 / k) * Real.exp (-k * τ)) (Real.exp (-k * x)) x :=
            fun x _ => by
              have hd := ((hasDerivAt_id x).const_mul (-k)).exp.const_mul (-(1 / k))
              refine hd.congr_deriv ?_; simp only [id_eq, mul_one]; field_simp [hk.ne']
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((by fun_prop : Continuous fun τ => Real.exp (-k * τ)).intervalIntegrable 0 t)]
          simp only [mul_zero, Real.exp_zero]; ring
        rw [setIntegral_Ioo_eq_interval_cwp ht0, hcomp, hint_val]
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-k * t)]) hk.le
      calc ∫ s in Set.Ioo (0 : ℝ) t, ‖F N s‖
          ≤ ∫ s in Set.Ioo (0 : ℝ) t,
              2 * U₀ * Real.exp (M * T) * Real.exp (-((N : ℝ) * Real.pi) ^ 2 * (t - s)) :=
            setIntegral_mono_on (hF_int N).norm
              ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
                (continuous_const.sub continuous_id)))).continuousOn.integrableOn_Icc.mono_set
                Ioo_subset_Icc_self) measurableSet_Ioo hbd_pt
        _ = 2 * U₀ * Real.exp (M * T) *
              ∫ s in Set.Ioo (0 : ℝ) t, Real.exp (-((N : ℝ) * Real.pi) ^ 2 * (t - s)) :=
            integral_const_mul _ _
        _ ≤ 2 * U₀ * Real.exp (M * T) * (1 / ((N : ℝ) * Real.pi) ^ 2) :=
            mul_le_mul_of_nonneg_left hint_exp (by positivity)
        _ = C_sum * ((N : ℝ) ^ 2)⁻¹ := by dsimp only [C_sum]; rw [mul_pow]; ring
    have hK_eq : (fun s => ioKernel ρ α β γ ctrlAtOne obsAtOne (t - s) * (uL2 : ℝ → ℝ) s) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) t)] fun s => ∑' n : ℕ, F n s := by
      have hu_t := ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo (le_refl 0) ht.2.le) hu_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_t] with s hs hs_u
      have hpos : 0 < t - s := sub_pos.mpr hs.2
      simp only [ioKernel_def, hpos, ↓reduceIte, hs_u, F, ← tsum_mul_left, ← tsum_mul_right]
      congr 1; ext n; ring
    have hio_eq : ∫ s in Set.Ioo (0 : ℝ) t,
        ioKernel ρ α β γ ctrlAtOne obsAtOne (t - s) * (uL2 : ℝ → ℝ) s =
        ∑' n : ℕ, bdrySign ctrlAtOne * cosineMode n x₀ * cosineMode n x_c *
          ∫ s in (0 : ℝ)..t, Real.exp (coupledEigenvalue ρ α β γ n * (t - s)) * u s := by
      rw [setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hK_eq),
        ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
      refine tsum_congr fun n => ?_
      rw [← setIntegral_Ioo_eq_interval_cwp ht0, ← integral_const_mul]
    have hsum_a : Summable fun n : ℕ =>
        cosineCoeff w₀ n * cosineMode n x₀ * Real.exp (coupledEigenvalue ρ α β γ n * t) := by
      refine Summable.of_norm_bounded
        ((summable_abs_cosineCoeff_of_mem_neumannDomain hw₀).mul_left
          (Real.sqrt 2 * Real.exp (M * T))) fun n => ?_
      have hexp : Real.exp (coupledEigenvalue ρ α β γ n * t) ≤ Real.exp (M * T) := by
        apply Real.exp_le_exp.mpr
        have hlam : coupledEigenvalue ρ α β γ n ≤ M := by
          linarith [hM n, sq_nonneg ((n : ℝ) * Real.pi)]
        exact (mul_le_mul_of_nonneg_right hlam ht0).trans (mul_le_mul_of_nonneg_left ht.2.le hM0)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |cosineCoeff w₀ n| * |cosineMode n x₀| *
            Real.exp (coupledEigenvalue ρ α β γ n * t)
          ≤ |cosineCoeff w₀ n| * Real.sqrt 2 * Real.exp (M * T) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_cosineMode_le _ _) (abs_nonneg _))
              hexp (Real.exp_pos _).le (by positivity)
        _ = Real.sqrt 2 * Real.exp (M * T) * |cosineCoeff w₀ n| := by ring
    have hsum_b : Summable fun n : ℕ =>
        bdrySign ctrlAtOne * cosineMode n x₀ * cosineMode n x_c *
          ∫ s in (0 : ℝ)..t, Real.exp (coupledEigenvalue ρ α β γ n * (t - s)) * u s := by
      refine Summable.of_norm_bounded hF_sum fun n => ?_
      rw [← setIntegral_Ioo_eq_interval_cwp ht0]
      calc ‖bdrySign ctrlAtOne * cosineMode n x₀ * cosineMode n x_c *
            ∫ s in Set.Ioo (0 : ℝ) t,
              Real.exp (coupledEigenvalue ρ α β γ n * (t - s)) * u s‖
          = ‖∫ s in Set.Ioo (0 : ℝ) t, F n s‖ := by
              dsimp only [F]; rw [integral_const_mul]
        _ ≤ ∫ s in Set.Ioo (0 : ℝ) t, ‖F n s‖ := norm_integral_le_integral_norm _
    rw [hw_eval, hio_eq, ← hsum_a.tsum_add hsum_b]
    refine tsum_congr fun n => ?_
    rw [hcoeff_w ht0 n]; ring

/-! ### 4.5 Unified well-posedness theorem (`Theorem \ref{C0 generator}`) -/

private lemma mildState_cocycle_restrict (ρ α β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (ctrlAtOne : Bool) (w₀ : L2Unit)
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (u : L2Time (T₁ + T₂)) :
    mildState ρ α β γ hγ ctrlAtOne w₀ u (T₁ + T₂) =
      mildState ρ α β γ hγ ctrlAtOne
        (mildState ρ α β γ hγ ctrlAtOne w₀ (restrictL2Time (by linarith : T₁ ≤ T₁ + T₂) u) T₁)
        (shiftL2Time hT₁ hT₂ le_rfl u) T₂ := by
  have h1 := mildState_add ρ α β γ hγ ctrlAtOne w₀ u hT₁ hT₂ le_rfl
  rw [h1, mildState_eq_of_mem_Icc (hγ := hγ) (ht0 := hT₂) (htT := le_rfl)]
  have hw₁ : mildState ρ α β γ hγ ctrlAtOne w₀ u T₁ =
      mildState ρ α β γ hγ ctrlAtOne w₀ (restrictL2Time (by linarith : T₁ ≤ T₁ + T₂) u) T₁ := by
    apply cosineBasis.repr.injective; ext n
    rw [cosineBasis_repr_apply, cosineBasis_repr_apply,
      cosineCoeff_mildState (hγ := hγ) (ht0 := hT₁) (htT := by linarith),
      cosineCoeff_mildState (hγ := hγ) (ht0 := hT₁) (htT := le_rfl)]
    congr 2
    refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict_Ioo_cwp hT₁ ?_)
    filter_upwards [restrictL2Time_coeFn_ae (by linarith : T₁ ≤ T₁ + T₂) u] with s hs1
    rw [hs1]
  have hsh : restrictL2Time (le_refl T₂) (shiftL2Time hT₁ hT₂ le_rfl u) =
      shiftL2Time hT₁ hT₂ le_rfl u := by
    apply Lp.ext
    filter_upwards [restrictL2Time_coeFn_ae (le_refl T₂) (shiftL2Time hT₁ hT₂ le_rfl u)]
      with s hs
    exact hs
  rw [hw₁, hsh]

/-- Well-posedness of the coupled parabolic–elliptic boundary control/observation system
(Alalabi–Morris 2023): for `γ ≠ -(nπ)^2`, the operator `A` generates a unique `C_0`-semigroup on
`L^2(0, 1)`, the maps `(Φ_T, Ψ_T, 𝔽_T)` are bounded with continuous mild states satisfying
the state and output cocycle shift laws, `𝔽_T` is causal, and smooth compatible data yield
classical `H^2(0, 1)` PDE solutions whose traces match `Ψ_T w₀ + 𝔽_T u`. -/
theorem coupledSystem_wellPosed (ρ α β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2) (ctrlAtOne obsAtOne : Bool) :
    (∃! S : TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit,
      S.generator = coupledOp ρ α β γ hγ) ∧
    (∀ T : ℝ, 0 ≤ T →
      (∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ u : L2Time T, ‖inputMap ρ α β γ hγ ctrlAtOne T u‖ ≤ C₁ * ‖u‖) ∧
      (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ w₀ : L2Unit, ‖outputMap ρ α β γ hγ obsAtOne T w₀‖ ≤ C₂ * ‖w₀‖) ∧
      (∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ u : L2Time T, ‖ioMap ρ α β γ ctrlAtOne obsAtOne T u‖ ≤ C₃ * ‖u‖) ∧
      (∀ (w₀ : L2Unit) (u : L2Time T),
        mildState ρ α β γ hγ ctrlAtOne w₀ u 0 = w₀ ∧
        ContinuousOn (mildState ρ α β γ hγ ctrlAtOne w₀ u) (Set.Icc 0 T) ∧
        (∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ t ∈ Set.Icc 0 T,
          ‖mildState ρ α β γ hγ ctrlAtOne w₀ u t‖ ≤ C₄ * (‖w₀‖ + ‖u‖)))) ∧
    (∀ {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (w₀ : L2Unit) (u : L2Time (T₁ + T₂)),
      mildState ρ α β γ hγ ctrlAtOne w₀ u (T₁ + T₂) =
        mildState ρ α β γ hγ ctrlAtOne
          (mildState ρ α β γ hγ ctrlAtOne w₀
            (restrictL2Time (by linarith : T₁ ≤ T₁ + T₂) u) T₁)
          (shiftL2Time hT₁ hT₂ le_rfl u) T₂ ∧
      (fun r => ((outputMap ρ α β γ hγ obsAtOne (T₁ + T₂) w₀ +
          ioMap ρ α β γ ctrlAtOne obsAtOne (T₁ + T₂) u : L2Time (T₁ + T₂)) : ℝ → ℝ)
          (T₁ + r)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T₂)]
        (outputMap ρ α β γ hγ obsAtOne T₂
            (mildState ρ α β γ hγ ctrlAtOne w₀
              (restrictL2Time (by linarith : T₁ ≤ T₁ + T₂) u) T₁) +
          ioMap ρ α β γ ctrlAtOne obsAtOne T₂
            (shiftL2Time hT₁ hT₂ le_rfl u) : L2Time T₂)) ∧
    (∀ {t₀ T : ℝ}, t₀ ≤ T → ∀ {u₁ u₂ : L2Time T},
      (u₁ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) t₀)] u₂ →
      (ioMap ρ α β γ ctrlAtOne obsAtOne T u₁ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) t₀)]
        ioMap ρ α β γ ctrlAtOne obsAtOne T u₂) ∧
    (∀ {w₀ : L2Unit} (_hw₀ : w₀ ∈ neumannDomain) {u : ℝ → ℝ}
      (hu_cd : ContDiff ℝ 2 u), u 0 = 0 → deriv u 0 = 0 → ∀ {T : ℝ}, 0 ≤ T →
        ∃ (wH2 vH2 : ℝ → H2Unit),
          let w : ℝ → L2Unit := fun t => TauCeti.Wkp.value 2 (wH2 t)
          let v : ℝ → L2Unit := fun t => TauCeti.Wkp.value 2 (vH2 t)
          let uL2 : L2Time T := (continuous_memLp_Ioo 0 T hu_cd.continuous).toLp u
          w 0 = w₀ ∧
          (∀ t ∈ Set.Icc 0 T, w t = mildState ρ α β γ hγ ctrlAtOne w₀ uL2 t) ∧
          (∃ w' : ℝ → L2Unit, ContinuousOn w' (Set.Ici 0) ∧
            ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt w (w' t) (Set.Ici 0) t ∧
              w' t = secondDerivL (wH2 t) - ρ • w t + α • v t) ∧
          (∀ t : ℝ, 0 ≤ t → secondDerivL (vH2 t) - γ • v t + β • w t = 0) ∧
          (∀ t : ℝ, 0 ≤ t → neumannTraceL (wH2 t) = if ctrlAtOne then (0, u t) else (u t, 0)) ∧
          (∀ t : ℝ, 0 ≤ t → neumannTraceL (vH2 t) = (0, 0)) ∧
          (fun t => evalH1 (toH1 (wH2 t)) (bdryVal obsAtOne) (bdryVal_mem_Icc obsAtOne)) =ᵐ[
              volume.restrict (Set.Ioo (0 : ℝ) T)]
            (outputMap ρ α β γ hγ obsAtOne T w₀ +
              ioMap ρ α β γ ctrlAtOne obsAtOne T uL2 : L2Time T)) := by
  refine ⟨existsUnique_semigroup_coupledOp ρ α β γ hγ, fun T hT => ?_, fun hT₁ hT₂ w₀ u => ?_,
    fun {_ _} ht₀ _ _ hu => ioMap_causal ρ α β γ ctrlAtOne obsAtOne ht₀ hu,
    fun {_} hw₀ {u} hu_cd hu0 hu'0 {_} hT =>
      classicalCoupledPDESolution ρ α β γ hγ ctrlAtOne obsAtOne hw₀ hu_cd hu0 hu'0 hT⟩
  · obtain ⟨C₄, hC₄0, hC₄⟩ := norm_mildState_le ρ α β γ hγ ctrlAtOne hT
    exact ⟨norm_inputMap_le ρ α β γ hγ ctrlAtOne T,
      norm_outputMap_le ρ α β γ hγ obsAtOne T,
      norm_ioMap_le ρ α β γ ctrlAtOne obsAtOne T, fun w₀ u =>
      ⟨mildState_zero ρ α β γ hγ ctrlAtOne w₀ hT u,
       continuousOn_mildState ρ α β γ hγ ctrlAtOne w₀ hT u,
       ⟨C₄, hC₄0, hC₄ w₀ u⟩⟩⟩
  · exact ⟨mildState_cocycle_restrict ρ α β γ hγ ctrlAtOne w₀ hT₁ hT₂ u,
      output_mildState_shift ρ α β γ hγ ctrlAtOne obsAtOne w₀ hT₁ hT₂ u⟩

end Papers.arxiv_2309_00093

end
