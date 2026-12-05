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

public import Papers.arxiv_2309_00093.WellPosedness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Robin Laplacian and $C_0$-Semigroup Generation

This module constructs the one-dimensional Robin Laplacian $\Delta_\kappa w = w''$ on $(0, 1)$ with
boundary conditions $w'(0) = 0$ and $w'(1) = \kappa w(1)$ for arbitrary $\kappa \in \mathbb{R}$, and
proves via Lumer--Phillips that $\Delta_\kappa$ generates a unique $C_0$-semigroup on $L^2(0, 1)$.
It also provides reusable $H^2(0, 1)$ boundary-bump and $\cosh$ eigenprofile helpers used in
single-measurement observer design and closed-loop output-feedback generation.

## Main declarations

* `Papers.arxiv_2309_00093.robinH2Submodule`, `robinDomain`, `robinH2Equiv`, `robinLaplacian`
* `Papers.arxiv_2309_00093.exists_robinBoundaryBump`, `dense_robinDomain`, `exists_coshProfileH2`
* `Papers.arxiv_2309_00093.robinLaplacianSemigroup`, `robinLaplacianSemigroup_generator`,
  `existsUnique_robinLaplacianSemigroup`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  Robin parabolic part of single-measurement error dynamics `\eqref{2newlabelequation74}`
  ($e^w_x(0, t) = 0$, $e^w_x(1, t) = -\eta_2 e^w(1, t)$).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2309_00093

private lemma ae_imp_Ioo_robin {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g) :
    ∀ᵐ x, x ∈ Ι (0 : ℝ) 1 → f x = g x := by
  rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h

private lemma setIntegral_Ioo_eq_interval_robin {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, f x = ∫ x in a..b, f x := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hab]

private def robinTraceDiffL (κ : ℝ) : H2Unit →L[ℝ] ℝ × ℝ :=
  neumannTraceL -
    (0 : H2Unit →L[ℝ] ℝ).prod
      (κ • ((evalH1CLM 1 (right_mem_Icc.2 zero_le_one)).comp toH1L))

private lemma robinTraceDiffL_apply (κ : ℝ) (u : H2Unit) :
    robinTraceDiffL κ u =
      ((neumannTraceL u).1,
        (neumannTraceL u).2 - κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one)) := by
  dsimp only [robinTraceDiffL]
  rw [sub_apply, ContinuousLinearMap.prod_apply, zero_apply, smul_apply,
    ContinuousLinearMap.comp_apply, toH1L_apply, smul_eq_mul, evalH1CLM_apply,
    Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  dsimp only
  exact ⟨by ring, by ring⟩

/-- The closed subspace `{u ∈ H^2(0, 1) | u'(0) = 0 ∧ u'(1) = κ u(1)}`. -/
def robinH2Submodule (κ : ℝ) : Submodule ℝ H2Unit :=
  LinearMap.ker (robinTraceDiffL κ).toLinearMap

theorem mem_robinH2Submodule_iff (κ : ℝ) (u : H2Unit) :
    u ∈ robinH2Submodule κ ↔
      (neumannTraceL u).1 = 0 ∧
        (neumannTraceL u).2 = κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) := by
  rw [robinH2Submodule, LinearMap.mem_ker]
  change robinTraceDiffL κ u = (0, 0) ↔ _
  rw [robinTraceDiffL_apply, Prod.ext_iff]
  dsimp only
  rw [sub_eq_zero]

theorem isClosed_robinH2Submodule (κ : ℝ) :
    IsClosed (robinH2Submodule κ : Set H2Unit) := by
  change IsClosed {u : H2Unit | robinTraceDiffL κ u = (0, 0)}
  exact isClosed_eq (robinTraceDiffL κ).continuous continuous_const

/-- The Robin Laplacian domain `{w ∈ H^2(0, 1) | w'(0) = 0 ∧ w'(1) = κ w(1)}` in $L^2(0, 1)$. -/
def robinDomain (κ : ℝ) : Submodule ℝ L2Unit :=
  LinearMap.range ((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen)
    (p := 2) 2).toLinearMap.comp (robinH2Submodule κ).subtype)

theorem mem_robinDomain_iff_exists (κ : ℝ) (w : L2Unit) :
    w ∈ robinDomain κ ↔
      ∃ u : H2Unit, (neumannTraceL u).1 = 0 ∧
        (neumannTraceL u).2 = κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) ∧
        TauCeti.Wkp.value 2 u = w := by
  constructor
  · rintro ⟨⟨u, hu⟩, h⟩
    obtain ⟨h0, h1⟩ := (mem_robinH2Submodule_iff κ u).mp hu
    refine ⟨u, h0, h1, ?_⟩
    change TauCeti.Wkp.valueL 2 u = w at h
    rwa [TauCeti.Wkp.valueL_apply] at h
  · rintro ⟨u, h0, h1, rfl⟩
    exact ⟨⟨u, (mem_robinH2Submodule_iff κ u).mpr ⟨h0, h1⟩⟩,
      TauCeti.Wkp.valueL_apply 2 u⟩

private theorem valueL_comp_robinSubtype_injective (κ : ℝ) :
    Function.Injective ((TauCeti.Wkp.valueL (mu := volume) (Omega := unitIntervalOpen)
      (p := 2) 2).toLinearMap.comp (robinH2Submodule κ).subtype) := fun u v h => by
  apply Subtype.ext; apply TauCeti.Wkp.ext 2
  change TauCeti.Wkp.valueL 2 (u : H2Unit) = TauCeti.Wkp.valueL 2 (v : H2Unit) at h
  rwa [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply] at h

/-- Canonical linear equivalence between `robinH2Submodule κ` and `robinDomain κ`. -/
def robinH2Equiv (κ : ℝ) : robinH2Submodule κ ≃ₗ[ℝ] robinDomain κ :=
  LinearEquiv.ofInjective _ (valueL_comp_robinSubtype_injective κ)

theorem coe_robinH2Equiv_apply (κ : ℝ) (u : robinH2Submodule κ) :
    (robinH2Equiv κ u : L2Unit) = TauCeti.Wkp.value 2 (u : H2Unit) :=
  TauCeti.Wkp.valueL_apply 2 (u : H2Unit)

theorem value_coe_robinH2Equiv_symm (κ : ℝ) (w : robinDomain κ) :
    TauCeti.Wkp.value 2 ((robinH2Equiv κ).symm w : H2Unit) = (w : L2Unit) := by
  have h := congrArg Subtype.val ((robinH2Equiv κ).apply_symm_apply w)
  rwa [coe_robinH2Equiv_apply] at h

/-- The one-dimensional Robin Laplacian $\Delta_\kappa w = w''$ on `robinDomain κ`. -/
def robinLaplacian (κ : ℝ) : L2Unit →ₗ.[ℝ] L2Unit where
  domain := robinDomain κ
  toFun := secondDerivL.toLinearMap.comp
    ((robinH2Submodule κ).subtype.comp (robinH2Equiv κ).symm.toLinearMap)

@[simp]
theorem robinLaplacian_domain (κ : ℝ) : (robinLaplacian κ).domain = robinDomain κ := by
  rfl

theorem robinLaplacian_apply (κ : ℝ) (w : (robinLaplacian κ).domain) :
    robinLaplacian κ w =
      secondDerivL ((robinH2Equiv κ).symm
        ⟨(w : L2Unit), by rw [← robinLaplacian_domain]; exact w.property⟩ : H2Unit) := by
  rfl

private def omegaRobin (κ : ℝ) : ℝ := max 0 (κ * (1 + 2 * (|κ| + 1)))

private lemma omegaRobin_nonneg (κ : ℝ) : 0 ≤ omegaRobin κ := le_max_left _ _

private lemma isDissipative_robinLaplacian_subScalar (κ : ℝ) :
    TauCeti.Semigroups.IsDissipative (LinearPMap.subScalar (robinLaplacian κ) (omegaRobin κ)) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  intro w
  rw [LinearPMap.subScalar_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  have hw_dom : (w : L2Unit) ∈ (robinLaplacian κ).domain := by
    rw [← LinearPMap.subScalar_domain (robinLaplacian κ) (omegaRobin κ)]
    exact w.property
  have hw_mem : (w : L2Unit) ∈ robinDomain κ := by
    rwa [← robinLaplacian_domain]
  let u : H2Unit := ((robinH2Equiv κ).symm ⟨(w : L2Unit), hw_mem⟩ : H2Unit)
  have hu_tr :=
    (mem_robinH2Submodule_iff κ u).mp ((robinH2Equiv κ).symm ⟨(w : L2Unit), hw_mem⟩).property
  have hu_val : TauCeti.Wkp.value 2 u = (w : L2Unit) :=
    value_coe_robinH2Equiv_symm κ ⟨(w : L2Unit), hw_mem⟩
  have hval1 : valH1 (toH1 u) = (w : L2Unit) := (valH1_toH1 u).trans hu_val
  have hibp : ⟪secondDerivL u, (w : L2Unit)⟫_ℝ =
      κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) ^ 2 - ‖derivH1 (toH1 u)‖ ^ 2 := by
    rw [← hval1, inner_secondDerivL_valH1 u (toH1 u)]
    have htr0 : evalDerivH2 u 0 (left_mem_Icc.2 zero_le_one) = 0 := by
      have h := hu_tr.1
      rwa [neumannTraceL_eq_evalDerivH2] at h
    have htr1 : evalDerivH2 u 1 (right_mem_Icc.2 zero_le_one) =
        κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) := by
      have h := hu_tr.2
      rwa [neumannTraceL_eq_evalDerivH2] at h
    rw [htr0, htr1, zero_mul, sub_zero, real_inner_self_eq_norm_sq]
    ring
  have hlap_eq : robinLaplacian κ ⟨(w : L2Unit), hw_dom⟩ = secondDerivL u :=
    robinLaplacian_apply κ ⟨(w : L2Unit), hw_dom⟩
  have hw_coe : (⟨(w : L2Unit), hw_dom⟩ : (robinLaplacian κ).domain) =
      ⟨(w : L2Unit), by
        rw [← LinearPMap.subScalar_domain (robinLaplacian κ) (omegaRobin κ)]
        exact w.property⟩ := rfl
  change ⟪robinLaplacian κ ⟨(w : L2Unit), _⟩, (w : L2Unit)⟫_ℝ -
    omegaRobin κ * ‖(w : L2Unit)‖ ^ 2 ≤ 0
  rw [← hw_coe, hlap_eq, hibp]
  rcases le_or_gt κ 0 with hκ | hκ
  · have h1 : κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hκ (sq_nonneg _)
    have h2 : 0 ≤ ‖derivH1 (toH1 u)‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ omegaRobin κ * ‖(w : L2Unit)‖ ^ 2 :=
      mul_nonneg (omegaRobin_nonneg κ) (sq_nonneg _)
    linarith
  · let ε : ℝ := 1 / (2 * (κ + 1))
    have hε : 0 < ε := by positivity
    have hag := evalH1_sq_le_weighted (toH1 u) (right_mem_Icc.2 zero_le_one) hε
    rw [hval1] at hag
    have hε_inv : ε⁻¹ = 2 * (κ + 1) := by dsimp only [ε]; rw [one_div, inv_inv]
    have hκε : κ * ε ≤ 1 := by
      dsimp only [ε]
      rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
      linarith
    have hκ_abs : κ * (1 + 2 * (κ + 1)) ≤ omegaRobin κ := by
      have heq : |κ| = κ := abs_of_pos hκ
      calc κ * (1 + 2 * (κ + 1))
          = κ * (1 + 2 * (|κ| + 1)) := by rw [heq]
        _ ≤ omegaRobin κ := le_max_right _ _
    calc κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) ^ 2 -
          ‖derivH1 (toH1 u)‖ ^ 2 - omegaRobin κ * ‖(w : L2Unit)‖ ^ 2
        ≤ κ * ((1 + ε⁻¹) * ‖(w : L2Unit)‖ ^ 2 + ε * ‖derivH1 (toH1 u)‖ ^ 2) -
            ‖derivH1 (toH1 u)‖ ^ 2 - omegaRobin κ * ‖(w : L2Unit)‖ ^ 2 := by gcongr
      _ = (κ * (1 + 2 * (κ + 1)) - omegaRobin κ) * ‖(w : L2Unit)‖ ^ 2 +
            (κ * ε - 1) * ‖derivH1 (toH1 u)‖ ^ 2 := by rw [hε_inv]; ring
      _ ≤ 0 := add_nonpos
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hκ_abs) (sq_nonneg _))
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hκε) (sq_nonneg _))

private lemma exists_bumpH2 (m : ℕ) (hm : 2 ≤ m) :
    ∃ u : H2Unit,
      evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) = 0 ∧
      neumannTraceL u = (0, 1) ∧
      ‖TauCeti.Wkp.value 2 u‖ ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
  let f : ℝ → ℝ := fun x => x ^ (m + 1) - x ^ m
  have hf_cd : ContDiff ℝ 2 f := by fun_prop
  have h0 : MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    continuous_memLp_Ioo 0 1 hf_cd.continuous
  have h1 : MemLp (deriv f) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    continuous_memLp_Ioo 0 1 (hf_cd.continuous_deriv (by norm_num))
  have h2 : MemLp (iteratedDeriv 2 f) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    continuous_memLp_Ioo 0 1 (hf_cd.continuous_iteratedDeriv 2 (by norm_num))
  obtain ⟨u, hu0, hu1, -⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hf_cd.contDiffOn h0 h1 h2
  have hderiv_f : ∀ x : ℝ, deriv f x = ((m : ℝ) + 1) * x ^ m - (m : ℝ) * x ^ (m - 1) := fun x => by
    dsimp only [f]
    have hd : HasDerivAt (fun x : ℝ => x ^ (m + 1) - x ^ m)
        (((m : ℝ) + 1) * x ^ m - (m : ℝ) * x ^ (m - 1)) x :=
      ((hasDerivAt_pow (m + 1) x).sub (hasDerivAt_pow m x)).congr_deriv (by
        simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right])
    exact hd.deriv
  have hval_rep : repH1 (toH1 u) =
      ⟨fun t : Set.Icc (0 : ℝ) 1 => f t, hf_cd.continuous.continuousOn.domRestrict⟩ := by
    rw [repH1_def, TauCeti.W1p.intervalRepresentativeL_eq_iff, toH1_def,
      TauCeti.Wkp.value_lowerOrder_one]
    filter_upwards [hu0, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI)]; rfl
  have heval1 : evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) = 0 := by
    rw [evalH1_def, hval_rep]
    change f 1 = 0
    simp [f]
  have hrep_d : TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one u =
      ⟨fun t : Set.Icc (0 : ℝ) 1 => deriv f t,
        (hf_cd.continuous_deriv (by norm_num)).continuousOn.domRestrict⟩ := by
    rw [TauCeti.Wkp.derivIntervalRepresentativeL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff,
      TauCeti.Wkp.value_derivW1pL]
    filter_upwards [hu1, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI)]; rfl
  have htr : neumannTraceL u = (0, 1) := by
    rw [neumannTraceL_apply, hrep_d]
    have h_zero : deriv f 0 = 0 := by
      rw [hderiv_f]
      have hm0 : m ≠ 0 := by omega
      have hm1 : m - 1 ≠ 0 := by omega
      simp [hm0, hm1]
    have h_one : deriv f 1 = 1 := by
      rw [hderiv_f]
      norm_num
    exact Prod.ext h_zero h_one
  have hnorm : ‖TauCeti.Wkp.value 2 u‖ ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 (by simp)
    rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.Wkp.value 2 u)]
    change ∫ x in Set.Ioo (0 : ℝ) 1, ‖(TauCeti.Wkp.value 2 u : ℝ → ℝ) x‖ ^ 2 ≤ _
    rw [setIntegral_Ioo_eq_interval_robin zero_le_one]
    have hcongr : ∫ x in (0 : ℝ)..1, ‖(TauCeti.Wkp.value 2 u : ℝ → ℝ) x‖ ^ 2 =
        ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by
      refine intervalIntegral.integral_congr_ae (ae_imp_Ioo_robin ?_)
      filter_upwards [hu0] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    have hmono : ∫ x in (0 : ℝ)..1, (f x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, x ^ (2 * m) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hf_cd.continuous.pow 2).intervalIntegrable 0 1)
        ((continuous_pow (2 * m)).intervalIntegrable 0 1) fun x hx => ?_
      have hfx : |f x| ≤ x ^ m := by
        dsimp only [f]
        have hfac : x ^ (m + 1) - x ^ m = -(1 - x) * x ^ m := by ring
        rw [hfac, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hx.2),
          abs_of_nonneg (pow_nonneg hx.1 m)]
        exact mul_le_of_le_one_left (pow_nonneg hx.1 m) (by linarith [hx.1])
      calc (f x) ^ 2 = |f x| ^ 2 := (sq_abs _).symm
        _ ≤ (x ^ m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfx 2
        _ = x ^ (2 * m) := by rw [← pow_mul, mul_comm]
    have hpow : ∫ x in (0 : ℝ)..1, x ^ (2 * m) = 1 / (2 * (m : ℝ) + 1) := by
      rw [integral_pow]
      norm_num [Nat.cast_mul, Nat.cast_ofNat]
    linarith [hcongr, hmono, hpow]
  exact ⟨u, heval1, htr, hnorm⟩

/-- For any `ε > 0`, there exists `b ∈ H^2(0, 1)` vanishing at `x = 1` with `b'(0) = 0`,
`b'(1) = 1`, and `‖b‖_{L^2} < ε`. -/
theorem exists_robinBoundaryBump {ε : ℝ} (hε : 0 < ε) :
    ∃ b : H2Unit,
      evalH1 (toH1 b) 1 (right_mem_Icc.2 zero_le_one) = 0 ∧
      neumannTraceL b = (0, 1) ∧
      ‖TauCeti.Wkp.value 2 b‖ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
  let m : ℕ := N + 2
  obtain ⟨b, hb_eval, hb_tr, hb_norm⟩ := exists_bumpH2 m (by omega)
  refine ⟨b, hb_eval, hb_tr, ?_⟩
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have h1 : 1 / ε ^ 2 < 2 * (m : ℝ) + 1 := by
    have hNm : (N : ℝ) < 2 * (m : ℝ) + 1 := by
      have : (m : ℝ) = (N : ℝ) + 2 := by push_cast [m]; ring
      linarith
    exact hN.trans hNm
  have hlt : 1 / (2 * (m : ℝ) + 1) < ε ^ 2 := by
    rw [div_lt_iff₀ hm_pos]
    have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h1
    linarith
  have hsq : ‖TauCeti.Wkp.value 2 b‖ ^ 2 < ε ^ 2 := hb_norm.trans_lt hlt
  nlinarith [norm_nonneg (TauCeti.Wkp.value 2 b)]

/-- For every `κ ∈ ℝ`, `robinDomain κ` is dense in $L^2(0, 1)$. -/
theorem dense_robinDomain (κ : ℝ) : Dense (robinDomain κ : Set L2Unit) := by
  rw [Metric.dense_iff]
  intro w ε hε
  let hγ₁ : ∀ n : ℕ, (1 : ℝ) ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
    linarith [sq_nonneg ((n : ℝ) * Real.pi)]
  have hdense_N : Dense (neumannDomain : Set L2Unit) := by
    have h := (coupledSemigroup 0 0 0 1 hγ₁).dense_domain
    rwa [← (coupledSemigroup 0 0 0 1 hγ₁).generator_domain, coupledSemigroup_generator,
      coupledOp_domain] at h
  obtain ⟨w₀, hw₀_ball, hw₀_mem⟩ := Metric.dense_iff.mp hdense_N w (ε / 2) (by linarith)
  let u₀ : H2Unit := (neumannH2Equiv.symm ⟨w₀, hw₀_mem⟩ : H2Unit)
  have hu₀_tr : neumannTraceL u₀ = (0, 0) :=
    (mem_neumannH2Submodule_iff u₀).mp (neumannH2Equiv.symm ⟨w₀, hw₀_mem⟩).property
  have hu₀_val : TauCeti.Wkp.value 2 u₀ = w₀ := value_coe_neumannH2Equiv_symm ⟨w₀, hw₀_mem⟩
  let c : ℝ := κ * evalH1 (toH1 u₀) 1 (right_mem_Icc.2 zero_le_one)
  let δ : ℝ := (ε / 2) / (|c| + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨b, hb_eval, hb_tr, hb_norm⟩ := exists_robinBoundaryBump hδ
  let u : H2Unit := u₀ + c • b
  have hu_tr0 : (neumannTraceL u).1 = 0 := by
    have h : neumannTraceL u = neumannTraceL u₀ + c • neumannTraceL b := by
      dsimp only [u]; rw [map_add, map_smul]
    rw [h, hu₀_tr, hb_tr]
    simp
  have hu_tr1 : (neumannTraceL u).2 = κ * evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) := by
    have h : neumannTraceL u = neumannTraceL u₀ + c • neumannTraceL b := by
      dsimp only [u]; rw [map_add, map_smul]
    have hev : evalH1 (toH1 u) 1 (right_mem_Icc.2 zero_le_one) =
        evalH1 (toH1 u₀) 1 (right_mem_Icc.2 zero_le_one) := by
      dsimp only [u]
      rw [toH1_map_add, toH1_map_smul, evalH1_add, evalH1_smul, hb_eval, mul_zero, add_zero]
    rw [hev, h, hu₀_tr, hb_tr]
    simp [c]
  have hu_mem : TauCeti.Wkp.value 2 u ∈ robinDomain κ :=
    (mem_robinDomain_iff_exists κ _).mpr ⟨u, hu_tr0, hu_tr1, rfl⟩
  have hdist_b : dist (TauCeti.Wkp.value 2 u) w₀ < ε / 2 := by
    rw [dist_eq_norm]
    have hdiff : TauCeti.Wkp.value 2 u - w₀ = c • TauCeti.Wkp.value 2 b := by
      dsimp only [u]
      rw [← TauCeti.Wkp.valueL_apply 2, map_add, map_smul, TauCeti.Wkp.valueL_apply 2,
        TauCeti.Wkp.valueL_apply 2, hu₀_val]
      abel
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    calc |c| * ‖TauCeti.Wkp.value 2 b‖
        ≤ |c| * δ := mul_le_mul_of_nonneg_left hb_norm.le (abs_nonneg c)
      _ < (|c| + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε / 2 := by dsimp only [δ]; field_simp [show |c| + 1 ≠ 0 by positivity]
  refine ⟨TauCeti.Wkp.value 2 u, (dist_triangle _ w₀ w).trans_lt ?_, hu_mem⟩
  have h1 : dist w₀ w < ε / 2 := by simpa [Metric.mem_ball] using hw₀_ball
  linarith

/-- For any `μ > 0`, constructs `ψ ∈ H^2(0, 1)` representing `x ↦ cosh(√μ x)` and satisfying
`ψ'' = μ ψ`, `ψ(1) = cosh(√μ)`, and `(ψ'(0), ψ'(1)) = (0, √μ sinh(√μ))`. -/
theorem exists_coshProfileH2 {μ : ℝ} (hμ : 0 < μ) :
    ∃ ψH2 : H2Unit,
      secondDerivL ψH2 = μ • TauCeti.Wkp.value 2 ψH2 ∧
      evalH1 (toH1 ψH2) 1 (right_mem_Icc.2 zero_le_one) = Real.cosh (Real.sqrt μ) ∧
      neumannTraceL ψH2 = (0, Real.sqrt μ * Real.sinh (Real.sqrt μ)) := by
  let r : ℝ := Real.sqrt μ
  have hr_sq : r ^ 2 = μ := Real.sq_sqrt hμ.le
  let ψFun : ℝ → ℝ := fun x => Real.cosh (r * x)
  have hψ_cd : ContDiff ℝ 2 ψFun := by fun_prop
  have h0 : MemLp ψFun 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    continuous_memLp_Ioo 0 1 hψ_cd.continuous
  have h1 : MemLp (deriv ψFun) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    continuous_memLp_Ioo 0 1 (hψ_cd.continuous_deriv (by norm_num))
  have h2 : MemLp (iteratedDeriv 2 ψFun) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    continuous_memLp_Ioo 0 1 (hψ_cd.continuous_iteratedDeriv 2 (by norm_num))
  obtain ⟨ψH2, hψ0, hψ1, hψ2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hψ_cd.contDiffOn h0 h1 h2
  have hderiv_ψ : ∀ x : ℝ, deriv ψFun x = r * Real.sinh (r * x) := fun x => by
    have hd := (Real.hasDerivAt_cosh _).comp x (by simpa using (hasDerivAt_id x).const_mul r)
    exact (hd.congr_deriv (by ring)).deriv
  have hiter_ψ : ∀ x : ℝ, iteratedDeriv 2 ψFun x = μ * ψFun x := fun x => by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv ψFun = fun t => r * Real.sinh (r * t) from funext hderiv_ψ]
    have hd := ((Real.hasDerivAt_sinh _).comp x
      (by simpa using (hasDerivAt_id x).const_mul r)).const_mul r
    have hd' : HasDerivAt (fun t => r * Real.sinh (r * t)) (μ * ψFun x) x :=
      hd.congr_deriv (by dsimp only [ψFun]; rw [← hr_sq]; ring)
    exact hd'.deriv
  have hψ_pde : secondDerivL ψH2 = μ • TauCeti.Wkp.value 2 ψH2 := by
    refine Lp.ext ?_
    refine (secondDerivL_coeFn_ae ψH2).trans (hψ2.trans ?_)
    filter_upwards [Lp.coeFn_smul μ (TauCeti.Wkp.value 2 ψH2), hψ0] with x hx1 hx2
    rw [hiter_ψ, hx1, Pi.smul_apply, smul_eq_mul, hx2]
  have hψ_val_rep : repH1 (toH1 ψH2) =
      ⟨fun t : Set.Icc (0 : ℝ) 1 => ψFun t, hψ_cd.continuous.continuousOn.domRestrict⟩ := by
    rw [repH1_def, TauCeti.W1p.intervalRepresentativeL_eq_iff, toH1_def,
      TauCeti.Wkp.value_lowerOrder_one]
    filter_upwards [hψ0, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI)]; rfl
  have hψ_eval1 : evalH1 (toH1 ψH2) 1 (right_mem_Icc.2 zero_le_one) = Real.cosh r := by
    rw [evalH1_def, hψ_val_rep]
    change ψFun 1 = Real.cosh r
    simp [ψFun]
  have hψ_rep_d : TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one ψH2 =
      ⟨fun t : Set.Icc (0 : ℝ) 1 => deriv ψFun t,
        (hψ_cd.continuous_deriv (by norm_num)).continuousOn.domRestrict⟩ := by
    rw [TauCeti.Wkp.derivIntervalRepresentativeL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff,
      TauCeti.Wkp.value_derivW1pL]
    filter_upwards [hψ1, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self htI)]; rfl
  have hψ_tr : neumannTraceL ψH2 = (0, r * Real.sinh r) := by
    rw [neumannTraceL_apply, hψ_rep_d]
    exact Prod.ext (by change deriv ψFun 0 = 0; simp [hderiv_ψ])
      (by change deriv ψFun 1 = r * Real.sinh r; simp [hderiv_ψ])
  exact ⟨ψH2, hψ_pde, hψ_eval1, hψ_tr⟩

private lemma isMDissipative_robinLaplacian_subScalar (κ : ℝ) :
    TauCeti.Semigroups.IsMDissipative (LinearPMap.subScalar (robinLaplacian κ) (omegaRobin κ)) := by
  refine TauCeti.Semigroups.isMDissipative_iff.mpr
    ⟨isDissipative_robinLaplacian_subScalar κ, ?_⟩
  let μ : ℝ := max (omegaRobin κ) ((2 * |κ| + 1) ^ 2) + 1
  have hμ_pos : 0 < μ := by positivity [omegaRobin_nonneg κ]
  let lam : ℝ := μ - omegaRobin κ
  have hlam_pos : 0 < lam := by
    dsimp only [lam, μ]
    linarith [le_max_left (omegaRobin κ) ((2 * |κ| + 1) ^ 2)]
  have hμ_ne : ∀ n : ℕ, μ ≠ -((n : ℝ) * Real.pi) ^ 2 := fun n h => by
    linarith [sq_nonneg ((n : ℝ) * Real.pi)]
  let r : ℝ := Real.sqrt μ
  have hr_sq : r ^ 2 = μ := Real.sq_sqrt hμ_pos.le
  have hr_gt : 2 * |κ| + 1 < r := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity), hr_sq]
    have hle : (2 * |κ| + 1) ^ 2 ≤ max (omegaRobin κ) ((2 * |κ| + 1) ^ 2) := le_max_right _ _
    dsimp only [μ]; linarith
  obtain ⟨ψH2, hψ_pde, hψ_eval1, hψ_tr⟩ := exists_coshProfileH2 hμ_pos
  have hdenom_pos : 0 < r * Real.sinh r - κ * Real.cosh r := by
    have hr1 : 1 < r := by linarith [abs_nonneg κ]
    have hsinh_half : (1 / 2 : ℝ) * Real.cosh r < Real.sinh r := by
      rw [Real.cosh_eq, Real.sinh_eq]
      have hexp1 : 2 < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hexp_r : Real.exp 1 < Real.exp r := Real.exp_lt_exp.mpr hr1
      have hexp_neg : Real.exp (-r) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
      have hneg1 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg]
        exact (inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
      linarith
    have hκ_le : κ * Real.cosh r ≤ |κ| * Real.cosh r :=
      mul_le_mul_of_nonneg_right (le_abs_self κ) (Real.cosh_pos r).le
    have hmid : |κ| * Real.cosh r < (r / 2) * Real.cosh r :=
      mul_lt_mul_of_pos_right (by linarith) (Real.cosh_pos r)
    have hsinh_mul : (r / 2) * Real.cosh r < r * Real.sinh r := by
      have : (r / 2) * Real.cosh r = r * ((1 / 2 : ℝ) * Real.cosh r) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_left hsinh_half (by linarith)
    linarith
  refine ⟨lam, hlam_pos, fun f => ?_⟩
  let u₀ : L2Unit := ellipticOpInv μ hμ_ne f
  have hu₀_mem : u₀ ∈ neumannDomain := ellipticOpInv_mem_neumannDomain μ hμ_ne f
  let u₀H2 : H2Unit := (neumannH2Equiv.symm ⟨u₀, hu₀_mem⟩ : H2Unit)
  have hu₀_tr : neumannTraceL u₀H2 = (0, 0) :=
    (mem_neumannH2Submodule_iff u₀H2).mp (neumannH2Equiv.symm ⟨u₀, hu₀_mem⟩).property
  have hu₀_val : TauCeti.Wkp.value 2 u₀H2 = u₀ := value_coe_neumannH2Equiv_symm ⟨u₀, hu₀_mem⟩
  have hu₀_pde : μ • u₀ - secondDerivL u₀H2 = f := by
    have heq := ellipticOp_comp_ellipticOpInv μ hμ_ne f
    rwa [ellipticOp_apply] at heq
  let c : ℝ := (κ * evalH1 (toH1 u₀H2) 1 (right_mem_Icc.2 zero_le_one)) /
    (r * Real.sinh r - κ * Real.cosh r)
  let uH2 : H2Unit := u₀H2 + c • ψH2
  have hu_tr0 : (neumannTraceL uH2).1 = 0 := by
    have h : neumannTraceL uH2 = neumannTraceL u₀H2 + c • neumannTraceL ψH2 := by
      dsimp only [uH2]; rw [map_add, map_smul]
    rw [h, hu₀_tr, hψ_tr]; simp
  have hu_tr1 : (neumannTraceL uH2).2 = κ * evalH1 (toH1 uH2) 1 (right_mem_Icc.2 zero_le_one) := by
    have h : neumannTraceL uH2 = neumannTraceL u₀H2 + c • neumannTraceL ψH2 := by
      dsimp only [uH2]; rw [map_add, map_smul]
    have hev : evalH1 (toH1 uH2) 1 (right_mem_Icc.2 zero_le_one) =
        evalH1 (toH1 u₀H2) 1 (right_mem_Icc.2 zero_le_one) + c * Real.cosh r := by
      dsimp only [uH2]
      rw [toH1_map_add, toH1_map_smul, evalH1_add, evalH1_smul, hψ_eval1]
    rw [hev, h, hu₀_tr, hψ_tr]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_add]
    have hne : r * Real.sinh r - κ * Real.cosh r ≠ 0 := hdenom_pos.ne'
    dsimp only [c]
    field_simp [hne]
    ring
  have hu_mem_dom : TauCeti.Wkp.value 2 uH2 ∈ (LinearPMap.subScalar (robinLaplacian κ)
      (omegaRobin κ)).domain := by
    rw [LinearPMap.subScalar_domain, robinLaplacian_domain]
    exact (mem_robinDomain_iff_exists κ _).mpr ⟨uH2, hu_tr0, hu_tr1, rfl⟩
  refine ⟨⟨TauCeti.Wkp.value 2 uH2, hu_mem_dom⟩, ?_⟩
  dsimp only
  rw [LinearPMap.subScalar_apply]
  have hlap : robinLaplacian κ ⟨TauCeti.Wkp.value 2 uH2, by
      rwa [← LinearPMap.subScalar_domain (robinLaplacian κ) (omegaRobin κ)]⟩ =
      secondDerivL uH2 := by
    rw [robinLaplacian_apply]
    have heq : ((robinH2Equiv κ).symm ⟨TauCeti.Wkp.value 2 uH2,
        (mem_robinDomain_iff_exists κ _).mpr ⟨uH2, hu_tr0, hu_tr1, rfl⟩⟩ : H2Unit) = uH2 := by
      apply TauCeti.Wkp.ext 2
      exact value_coe_robinH2Equiv_symm κ _
    rw [heq]
  change lam • TauCeti.Wkp.value 2 uH2 -
      (robinLaplacian κ ⟨TauCeti.Wkp.value 2 uH2, _⟩ - omegaRobin κ • TauCeti.Wkp.value 2 uH2) = f
  rw [hlap]
  have hu_val : TauCeti.Wkp.value 2 uH2 = u₀ + c • TauCeti.Wkp.value 2 ψH2 := by
    dsimp only [uH2]
    rw [← TauCeti.Wkp.valueL_apply 2, map_add, map_smul, TauCeti.Wkp.valueL_apply 2,
      TauCeti.Wkp.valueL_apply 2, hu₀_val]
  have hu_dd : secondDerivL uH2 = secondDerivL u₀H2 + c • (μ • TauCeti.Wkp.value 2 ψH2) := by
    dsimp only [uH2]
    rw [map_add, map_smul, hψ_pde]
  have hlam_eq :
      lam • TauCeti.Wkp.value 2 uH2 - (secondDerivL uH2 - omegaRobin κ • TauCeti.Wkp.value 2 uH2) =
      μ • TauCeti.Wkp.value 2 uH2 - secondDerivL uH2 := by
    dsimp only [lam]
    rw [sub_smul]; abel
  rw [hlam_eq, hu_val, hu_dd, smul_add, smul_comm μ c (TauCeti.Wkp.value 2 ψH2)]
  calc μ • u₀ + c • (μ • TauCeti.Wkp.value 2 ψH2) -
        (secondDerivL u₀H2 + c • (μ • TauCeti.Wkp.value 2 ψH2))
      = μ • u₀ - secondDerivL u₀H2 := by abel
    _ = f := hu₀_pde

private lemma dense_subScalar_robinLaplacian (κ : ℝ) :
    Dense ((LinearPMap.subScalar (robinLaplacian κ) (omegaRobin κ)).domain : Set L2Unit) := by
  rw [LinearPMap.subScalar_domain, robinLaplacian_domain]
  exact dense_robinDomain κ

/-- The unique $C_0$-semigroup on $L^2(0, 1)$ generated by `robinLaplacian κ`. -/
def robinLaplacianSemigroup (κ : ℝ) :
    TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit :=
  ((isMDissipative_robinLaplacian_subScalar κ).exists_contractionSemigroup_generator_eq
    (dense_subScalar_robinLaplacian κ)).choose
    |>.toStronglyContinuousSemigroup.expShift (-omegaRobin κ)

@[simp]
theorem robinLaplacianSemigroup_generator (κ : ℝ) :
    (robinLaplacianSemigroup κ).generator = robinLaplacian κ := by
  let S₀ := ((isMDissipative_robinLaplacian_subScalar κ).exists_contractionSemigroup_generator_eq
    (dense_subScalar_robinLaplacian κ)).choose.toStronglyContinuousSemigroup
  have hS₀_gen : S₀.generator = LinearPMap.subScalar (robinLaplacian κ) (omegaRobin κ) :=
    ((isMDissipative_robinLaplacian_subScalar κ).exists_contractionSemigroup_generator_eq
      (dense_subScalar_robinLaplacian κ)).choose_spec
  change (S₀.expShift (-omegaRobin κ)).generator = robinLaplacian κ
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_expShift, hS₀_gen]
  refine LinearPMap.ext ?_ fun w hw1 hw2 => ?_
  · rw [LinearPMap.subScalar_domain, LinearPMap.subScalar_domain]
  · rw [LinearPMap.subScalar_apply, LinearPMap.subScalar_apply, neg_smul, sub_neg_eq_add]
    have hw_sub : w ∈ (robinLaplacian κ).domain := hw2
    have heq : (⟨w, hw2⟩ : (robinLaplacian κ).domain) = ⟨w, by
        rw [← LinearPMap.subScalar_domain (robinLaplacian κ) (omegaRobin κ),
          ← LinearPMap.subScalar_domain _ (-omegaRobin κ)]
        exact hw1⟩ := rfl
    rw [← heq]
    abel

/-- Unique $C_0$-semigroup generation for `robinLaplacian κ`. -/
theorem existsUnique_robinLaplacianSemigroup (κ : ℝ) :
    ∃! S : TauCeti.Semigroups.StronglyContinuousSemigroup L2Unit,
      S.generator = robinLaplacian κ :=
  ⟨robinLaplacianSemigroup κ, robinLaplacianSemigroup_generator κ,
    fun _ hS => TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq
      (hS.trans (robinLaplacianSemigroup_generator κ).symm)⟩

end Papers.arxiv_2309_00093

end
