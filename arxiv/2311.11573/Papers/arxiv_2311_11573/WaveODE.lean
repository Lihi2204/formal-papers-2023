module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carina Geldhauser, Michael Herrmann, Dirk
   Janßen, "Traveling phase interfaces in viscous forward-backward diffusion equations",
   arXiv:2311.11573, https://arxiv.org/abs/2311.11573, DOI:
   https://doi.org/10.1007/s10884-024-10382-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2311_11573.Rates

import PaperLib.Analysis.ODE.DistributionalDampedJump
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Distributional Traveling-Wave Derivative ODE, Jump Conditions, and Exponential Classification

Formalizes the 1D distributional derivative ODE for traveling-wave profiles
$V = \mathrm{d}U / \mathrm{d}X$ of viscous forward-backward diffusion, weak-to-continuous
and piecewise $C^2$ regularity, interface jump conditions, the three-interval
exponential ansatz with matching coefficients, and the exact
bidirectional classification of continuous distributional solutions in Carina Geldhauser, Michael
Herrmann, and Dirk Janßen, *Traveling phase interfaces in viscous forward-backward diffusion
equations* (`arXiv:2311.11573v1`, `paper.tex`, lines 584–797).

## Main declarations

* Intervals and coefficient: `intervalMinus`,
  `intervalZero`, `intervalPlus`, `intervalMinus_union_intervalZero_union_intervalPlus`,
  `sgnKappaDerivCoeff`, `sgnKappaDerivCoeff_of_lt_neg`, `sgnKappaDerivCoeff_of_mem_Icc`,
  `sgnKappaDerivCoeff_of_lt`.
* Distributional ODE, regularity, and jump conditions:
  `IsWeakTravelingWaveDerivSol`, `IsTravelingWaveDerivSol`,
  `IsTravelingWaveDerivSol.isWeakTravelingWaveDerivSol`,
  `IsWeakTravelingWaveDerivSol.existsUnique_continuous_ae_eq`, `SatisfiesMatchingJumpConditions`,
  `IsTravelingWaveDerivSol.contDiffOn_Iio`, `IsTravelingWaveDerivSol.ode_Iio`,
  `IsTravelingWaveDerivSol.contDiffOn_Ioo`, `IsTravelingWaveDerivSol.ode_Ioo`,
  `IsTravelingWaveDerivSol.contDiffOn_Ioi`, `IsTravelingWaveDerivSol.ode_Ioi`,
  `IsTravelingWaveDerivSol.satisfiesMatchingJumpConditions`.
* Exponential ansatz, matching, and `iff` classification:
  `waveDerivAnsatz`, `coeffAMinus`, `coeffAPlus`, `coeffCMinus`, `coeffCPlus`,
  `coeffA_eval_neg_Xi`, `coeffC_eval_pos_Xi`, `coeffA_deriv_eval_neg_Xi`,
  `coeffC_deriv_eval_pos_Xi`, `waveDerivProfile`, `waveDerivProfile_of_le_neg`,
  `waveDerivProfile_of_mem_Icc`, `waveDerivProfile_of_le`, `continuous_waveDerivProfile`,
  `waveDerivProfile_smul`, `waveDerivProfile_injective`,
  `isTravelingWaveDerivSol_waveDerivProfile`,
  `isTravelingWaveDerivSol_iff_exists_waveDerivProfile`.

## Source correspondence

* `\label{Intervals}` (lines 588–592), `\label{DCCoeff}` (lines 633–640): `intervalMinus`,
  `intervalZero`, `intervalPlus`, `sgnKappaDerivCoeff`.
* `\label{TWODE2}` (lines 625–628), `\label{JC}` (lines 760–774): `IsWeakTravelingWaveDerivSol`,
  `IsTravelingWaveDerivSol`, `SatisfiesMatchingJumpConditions`.
* `\label{TWSolV}` (lines 749–758), `\label{TWCoeff}` (lines 780–796): `waveDerivAnsatz`,
  `coeffAMinus`, `coeffAPlus`, `coeffCMinus`, `coeffCPlus`, `waveDerivProfile`,
  `isTravelingWaveDerivSol_iff_exists_waveDerivProfile`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2311_11573

/-! ### 1. Phase and Spinodal Intervals and Piecewise Coefficient -/

/-- Left outer phase interval $I_- := (-\infty, -\Xi]$. -/
def intervalMinus (Ξ : ℝ) : Set ℝ := Set.Iic (-Ξ)
/-- Spinodal interface interval $I_0 := [-\Xi, +\Xi]$. -/
def intervalZero (Ξ : ℝ) : Set ℝ := Set.Icc (-Ξ) Ξ
/-- Right outer phase interval $I_+ := [+\Xi, +\infty)$. -/
def intervalPlus (Ξ : ℝ) : Set ℝ := Set.Ici Ξ

theorem intervalMinus_def (Ξ : ℝ) : intervalMinus Ξ = Set.Iic (-Ξ) := rfl
theorem intervalZero_def (Ξ : ℝ) : intervalZero Ξ = Set.Icc (-Ξ) Ξ := rfl
theorem intervalPlus_def (Ξ : ℝ) : intervalPlus Ξ = Set.Ici Ξ := rfl

@[simp, grind =] theorem mem_intervalMinus_iff {Ξ X : ℝ} : X ∈ intervalMinus Ξ ↔ X ≤ -Ξ := Iff.rfl
@[simp, grind =]
theorem mem_intervalZero_iff {Ξ X : ℝ} : X ∈ intervalZero Ξ ↔ -Ξ ≤ X ∧ X ≤ Ξ := Iff.rfl
@[simp, grind =] theorem mem_intervalPlus_iff {Ξ X : ℝ} : X ∈ intervalPlus Ξ ↔ Ξ ≤ X := Iff.rfl

/-- The three intervals $I_-$, $I_0$, and $I_+$ cover $\mathbb{R}$. -/
theorem intervalMinus_union_intervalZero_union_intervalPlus (Ξ : ℝ) :
    intervalMinus Ξ ∪ intervalZero Ξ ∪ intervalPlus Ξ = Set.univ := by
  ext X; simp only [Set.mem_union, mem_intervalMinus_iff, mem_intervalZero_iff,
    mem_intervalPlus_iff, Set.mem_univ, iff_true]
  exact (le_or_gt X (-Ξ)).elim (Or.inl ∘ Or.inl) fun h1 ↦
    (le_or_gt X Ξ).elim (fun h2 ↦ Or.inl (Or.inr ⟨h1.le, h2⟩)) (fun h2 ↦ Or.inr h2.le)

/-- Piecewise-constant compactly supported derivative coefficient $\mathrm{sgn}_\kappa'(U(X))$
equal to $1 / \kappa$ on $[-\Xi, \Xi]$ and $0$ outside. -/
noncomputable def sgnKappaDerivCoeff (κ Ξ X : ℝ) : ℝ := if X ∈ Set.Icc (-Ξ) Ξ then 1 / κ else 0

theorem sgnKappaDerivCoeff_def (κ Ξ X : ℝ) :
    sgnKappaDerivCoeff κ Ξ X = if X ∈ Set.Icc (-Ξ) Ξ then 1 / κ else 0 := rfl

/-- On $(-\infty, -\Xi)$, `sgnKappaDerivCoeff κ Ξ` vanishes. -/
theorem sgnKappaDerivCoeff_of_lt_neg {κ Ξ X : ℝ} (hX : X < -Ξ) : sgnKappaDerivCoeff κ Ξ X = 0 := by
  rw [sgnKappaDerivCoeff_def]; split_ifs with h; · exact absurd h.1 hX.not_ge
  · rfl

/-- On $[-\Xi, \Xi]$, `sgnKappaDerivCoeff κ Ξ` equals $1 / \kappa$. -/
theorem sgnKappaDerivCoeff_of_mem_Icc {κ Ξ X : ℝ} (hX : X ∈ Set.Icc (-Ξ) Ξ) :
    sgnKappaDerivCoeff κ Ξ X = 1 / κ := by rw [sgnKappaDerivCoeff_def]; split_ifs; rfl

/-- On $(\Xi, +\infty)$, `sgnKappaDerivCoeff κ Ξ` vanishes. -/
theorem sgnKappaDerivCoeff_of_lt {κ Ξ X : ℝ} (hX : Ξ < X) : sgnKappaDerivCoeff κ Ξ X = 0 := by
  rw [sgnKappaDerivCoeff_def]; split_ifs with h; · exact absurd h.2 hX.not_ge
  · rfl

/-! ### 2. Distributional Traveling-Wave Derivative ODE, Regularity, and Jump Conditions -/

/-- Genuine 1D distributional weak solution predicate for the traveling-wave derivative ODE
$S V - \nu^2 S V'' = ((1 - \mathrm{sgn}_\kappa'(U)) V)'$ on $\mathbb{R}$. -/
def IsWeakTravelingWaveDerivSol (ν κ S Ξ : ℝ) (V : ℝ → ℝ) : Prop :=
  LocallyIntegrable V volume ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ X, V X * (S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X) ∂volume =
      - ∫ X, (1 - sgnKappaDerivCoeff κ Ξ X) * V X * deriv φ X ∂volume

theorem isWeakTravelingWaveDerivSol_def (ν κ S Ξ : ℝ) (V : ℝ → ℝ) :
    IsWeakTravelingWaveDerivSol ν κ S Ξ V = (LocallyIntegrable V volume ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ X, V X * (S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X) ∂volume =
          - ∫ X, (1 - sgnKappaDerivCoeff κ Ξ X) * V X * deriv φ X ∂volume) := rfl

@[simp, grind =] theorem isWeakTravelingWaveDerivSol_iff (ν κ S Ξ : ℝ) (V : ℝ → ℝ) :
    IsWeakTravelingWaveDerivSol ν κ S Ξ V ↔ LocallyIntegrable V volume ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ X, V X * (S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X) ∂volume =
          - ∫ X, (1 - sgnKappaDerivCoeff κ Ξ X) * V X * deriv φ X ∂volume := Iff.rfl

/-- Continuous distributional solution predicate for the traveling-wave derivative ODE
$S V - \nu^2 S V'' = ((1 - \mathrm{sgn}_\kappa'(U)) V)'$ on $\mathbb{R}$. -/
def IsTravelingWaveDerivSol (ν κ S Ξ : ℝ) (V : ℝ → ℝ) : Prop :=
  Continuous V ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ X, V X * (S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X) ∂volume =
      - ∫ X, (1 - sgnKappaDerivCoeff κ Ξ X) * V X * deriv φ X ∂volume

theorem isTravelingWaveDerivSol_def (ν κ S Ξ : ℝ) (V : ℝ → ℝ) :
    IsTravelingWaveDerivSol ν κ S Ξ V = (Continuous V ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ X, V X * (S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X) ∂volume =
          - ∫ X, (1 - sgnKappaDerivCoeff κ Ξ X) * V X * deriv φ X ∂volume) := rfl

@[simp, grind =] theorem isTravelingWaveDerivSol_iff (ν κ S Ξ : ℝ) (V : ℝ → ℝ) :
    IsTravelingWaveDerivSol ν κ S Ξ V ↔ Continuous V ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ X, V X * (S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X) ∂volume =
          - ∫ X, (1 - sgnKappaDerivCoeff κ Ξ X) * V X * deriv φ X ∂volume := Iff.rfl

/-- Every continuous distributional solution is a weak distributional solution. -/
theorem IsTravelingWaveDerivSol.isWeakTravelingWaveDerivSol {ν κ S Ξ : ℝ} {V : ℝ → ℝ}
    (hV : IsTravelingWaveDerivSol ν κ S Ξ V) : IsWeakTravelingWaveDerivSol ν κ S Ξ V :=
  ⟨hV.1.locallyIntegrable, hV.2⟩

/-- Almost-everywhere invariance of `IsWeakTravelingWaveDerivSol`. -/
theorem IsWeakTravelingWaveDerivSol.congr_ae {ν κ S Ξ : ℝ} {V V' : ℝ → ℝ}
    (hV : IsWeakTravelingWaveDerivSol ν κ S Ξ V) (hae : V =ᵐ[volume] V') :
    IsWeakTravelingWaveDerivSol ν κ S Ξ V' := by
  refine ⟨hV.1.congr hae, fun φ hφ hφ_cs ↦ ?_⟩
  have hl : ∫ X, V' X * (S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X) ∂volume =
      ∫ X, V X * (S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X) ∂volume :=
    integral_congr_ae (hae.symm.mono fun _ hX ↦ congrArg (· * _) hX)
  have hr : ∫ X, (1 - sgnKappaDerivCoeff κ Ξ X) * V' X * deriv φ X ∂volume =
      ∫ X, (1 - sgnKappaDerivCoeff κ Ξ X) * V X * deriv φ X ∂volume :=
    integral_congr_ae (hae.symm.mono fun X hX ↦ by dsimp only; rw [hX])
  rw [hl, hr, hV.2 φ hφ hφ_cs]

section DuBoisReymondHelpers

private lemma ii_of_loc {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

private lemma loc_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun x ↦ c * f x) volume :=
  (hf.smul c).congr (Eventually.of_forall fun _ ↦ smul_eq_mul _ _)

private lemma int_mul_cs {f φ : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hφc : Continuous φ) (hφcs : HasCompactSupport φ) :
    Integrable (fun s ↦ f s * φ s) volume := by
  simpa only [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hφc hφcs

private lemma exists_radius_tsupport_subset {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) (M : ℝ) :
    ∃ R : ℝ, M < R ∧ 0 < R ∧ tsupport φ ⊆ Set.Ioo (-R) R := by
  obtain ⟨r, hr⟩ := hφ.isBounded.subset_closedBall (0 : ℝ)
  have h1 : (1 : ℝ) ≤ max (max r 1) M := (le_max_right r 1).trans (le_max_left _ M)
  have hrm : r ≤ max (max r 1) M := (le_max_left r 1).trans (le_max_left _ M)
  refine ⟨max (max r 1) M + 1, by linarith [le_max_right (max r 1) M], by linarith, fun x hx ↦ ?_⟩
  have hx' := by simpa [Metric.mem_closedBall, Real.dist_eq] using hr hx
  exact ⟨by linarith [(abs_le.mp hx').1], by linarith [(abs_le.mp hx').2]⟩

private lemma eq_zero_of_notMem_Ioo {f : ℝ → ℝ} {R x : ℝ}
    (hs : tsupport f ⊆ Set.Ioo (-R) R) (hx : x ∉ Set.Ioo (-R) R) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx (hs h)

private lemma locallyIntegrable_one_sub_sgnKappa_mul (κ Ξ : ℝ) {V : ℝ → ℝ}
    (hV : LocallyIntegrable V volume) :
    LocallyIntegrable (fun X ↦ (1 - sgnKappaDerivCoeff κ Ξ X) * V X) volume := by
  have heq : (fun X ↦ (1 - sgnKappaDerivCoeff κ Ξ X) * V X) =
      fun X ↦ V X - (Set.Icc (-Ξ) Ξ).indicator (fun Y ↦ (1 / κ) * V Y) X := by
    ext X; by_cases hX : X ∈ Set.Icc (-Ξ) Ξ <;> simp [sgnKappaDerivCoeff_def, hX]; ring
  exact heq ▸ hV.sub ((loc_const_mul (1 / κ) hV).indicator measurableSet_Icc)

private lemma integral_mul_eq_neg_primitive_of_nonneg {q φ : ℝ → ℝ}
    (hq : LocallyIntegrable q volume) (hnn : ∀ s, 0 ≤ q s)
    (hφ : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ) :
    ∫ t, q t * φ t ∂volume = - ∫ x, (∫ r in (0 : ℝ)..x, q r) * deriv φ x ∂volume := by
  have := ODE.isLocallyFiniteMeasure_volume_withDensity_ofReal hq
  have h := ODE.integral_eq_neg_integral_measureStieltjesFun_mul_deriv
    (volume.withDensity fun r ↦ ENNReal.ofReal (q r)) hφ hφ_cs
  rw [ODE.integral_volume_withDensity_ofReal_eq hq hnn] at h
  simpa only [ODE.measureStieltjesFun_volume_withDensity hq hnn] using h

private lemma integral_mul_eq_neg_integral_primitive_mul_deriv {q φ : ℝ → ℝ}
    (hq : LocallyIntegrable q volume) (hφ : ContDiff ℝ 1 φ) (hφ_cs : HasCompactSupport φ) :
    ∫ t, q t * φ t ∂volume = - ∫ x, (∫ r in (0 : ℝ)..x, q r) * deriv φ x ∂volume := by
  let qp : ℝ → ℝ := fun s ↦ (q s + |q s|) / 2
  let qm : ℝ → ℝ := fun s ↦ (-q s + |q s|) / 2
  have hq_abs : LocallyIntegrable (fun s ↦ |q s|) volume := fun x ↦
    let ⟨s, hs, hi⟩ := hq x
    ⟨s, hs, hi.norm.congr (Eventually.of_forall fun a ↦ Real.norm_eq_abs (q a))⟩
  have hqp : LocallyIntegrable qp volume := loc_const_mul (1 / 2) (hq.add hq_abs) |>.congr
    (Eventually.of_forall fun s ↦ by dsimp only [qp, Pi.add_apply]; ring)
  have hqm : LocallyIntegrable qm volume := loc_const_mul (1 / 2) (hq.neg.add hq_abs) |>.congr
    (Eventually.of_forall fun s ↦ by dsimp only [qm, Pi.add_apply, Pi.neg_apply]; ring)
  have hsp : ∀ s, q s = qp s - qm s := fun s ↦ by simp only [qp, qm]; ring
  have hp := integral_mul_eq_neg_primitive_of_nonneg hqp
    (fun s ↦ by simp only [qp]; linarith [neg_abs_le (q s)]) hφ hφ_cs
  have hm := integral_mul_eq_neg_primitive_of_nonneg hqm
    (fun s ↦ by simp only [qm]; linarith [le_abs_self (q s)]) hφ hφ_cs
  have hdφ_c := hφ.continuous_deriv le_rfl
  have hl := (integral_congr_ae (Eventually.of_forall fun t ↦ by
      change q t * φ t = qp t * φ t - qm t * φ t; rw [hsp t, sub_mul])).trans
    (integral_sub (int_mul_cs hqp hφ.continuous hφ_cs) (int_mul_cs hqm hφ.continuous hφ_cs))
  have hr : ∫ x, (∫ r in (0 : ℝ)..x, q r) * deriv φ x ∂volume =
      (∫ x, (∫ r in (0 : ℝ)..x, qp r) * deriv φ x ∂volume) -
        ∫ x, (∫ r in (0 : ℝ)..x, qm r) * deriv φ x ∂volume := by
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans (integral_sub
      (int_mul_cs (intervalIntegral.continuous_primitive (ii_of_loc hqp) 0).locallyIntegrable
        hdφ_c hφ_cs.deriv)
      (int_mul_cs (intervalIntegral.continuous_primitive (ii_of_loc hqm) 0).locallyIntegrable
        hdφ_c hφ_cs.deriv))
    rw [(intervalIntegral.integral_congr fun r _ ↦ hsp r).trans
      (intervalIntegral.integral_sub (ii_of_loc hqp 0 x) (ii_of_loc hqm 0 x)), sub_mul]
  linarith

private lemma integral_deriv_mul_id_eq_neg {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_cs : HasCompactSupport ψ) : ∫ t, deriv ψ t * t ∂volume = - ∫ t, ψ t ∂volume := by
  have h := integral_mul_eq_neg_integral_primitive_mul_deriv (locallyIntegrable_const 1) hψ hψ_cs
  simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
  linarith [integral_congr_ae (μ := volume) (Eventually.of_forall fun x ↦ mul_comm x (deriv ψ x))]

private lemma exists_affine_ae_of_integral_mul_deriv_deriv_eq_zero {h : ℝ → ℝ}
    (hh : LocallyIntegrable h volume)
    (h0 : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, h x * deriv (deriv φ) x ∂volume = 0) :
    ∃ a b : ℝ, ∀ᵐ x ∂volume, h x = a + b * x := by
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set ρ : ℝ → ℝ := β.normed volume with hρ_def
  have hρ : ContDiff ℝ ∞ ρ := β.contDiff_normed
  have hρ_supp : tsupport ρ ⊆ Set.Ioo (-1) 1 := by
    rw [hρ_def, β.tsupport_normed_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by norm_num [β]) (by norm_num [β])
  let b : ℝ := - ∫ x, deriv ρ x * h x ∂volume
  have hdρh_int : Integrable (fun t ↦ deriv ρ t * h t) volume :=
    (int_mul_cs hh (hρ.continuous_deriv (by simp)) β.hasCompactSupport_normed.deriv).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hf_loc : LocallyIntegrable (fun t ↦ h t - b * t) volume :=
    hh.sub (continuous_const.mul continuous_id).locallyIntegrable
  have h_on_R : ∀ n : ℕ, ∃ c : ℝ,
      (fun t ↦ h t - b * t) =ᵐ[volume.restrict (Set.Ioo (-((n : ℝ) + 2)) ((n : ℝ) + 2))]
        fun _ ↦ c := fun n ↦ by
    set R : ℝ := (n : ℝ) + 2
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hρ_sub : tsupport ρ ⊆ Set.Ioo (-R) R :=
      hρ_supp.trans (Ioo_subset_Ioo (by linarith) (by linarith))
    have hcs_of : ∀ {f : ℝ → ℝ}, tsupport f ⊆ Set.Ioo (-R) R → HasCompactSupport f := fun hf ↦
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        ((subset_tsupport _).trans (hf.trans Ioo_subset_Icc_self))
    refine (hf_loc.locallyIntegrableOn
      (Set.Ioo (-R) R)).exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero fun ψ hψ hψ_supp ↦ ?_
    have hψ_cs := hcs_of hψ_supp
    have hdψ_c : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    have hη_int0 : ∫ t, (ψ t - (∫ y, ψ y ∂volume) * ρ t) ∂volume = 0 := by
      rw [integral_sub (hψ.continuous.integrable_of_hasCompactSupport hψ_cs)
        ((hρ.continuous.integrable_of_hasCompactSupport β.hasCompactSupport_normed).const_mul _),
        integral_const_mul, β.integral_normed, mul_one, sub_self]
    obtain ⟨φ, hφ_cd, hφ_supp, hφ_d⟩ :=
      (hψ.sub (contDiff_const.mul hρ)).exists_contDiff_deriv_eq_of_integral_eq_zero
        ((tsupport_sub _ _).trans (union_subset hψ_supp (tsupport_mul_subset_right.trans hρ_sub)))
        hη_int0
    have hpair0 := h0 φ hφ_cd (hcs_of hφ_supp); rw [hφ_d] at hpair0
    have hdψh_int : Integrable (fun t ↦ deriv ψ t * h t) volume :=
      (int_mul_cs hh hdψ_c hψ_cs.deriv).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hsub : ∫ t, h t * deriv (fun x ↦ ψ x - (∫ y, ψ y ∂volume) * ρ x) t ∂volume =
        (∫ t, deriv ψ t * h t ∂volume) - (∫ y, ψ y ∂volume) * ∫ t, deriv ρ t * h t ∂volume := by
      rw [← integral_const_mul, ← integral_sub hdψh_int (hdρh_int.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      have hd := ((hψ.differentiable (by simp) t).hasDerivAt.fun_sub
        ((hρ.differentiable (by simp) t).hasDerivAt.const_mul (∫ y, ψ y ∂volume))).deriv
      dsimp only; rw [hd]; ring
    have hdψt_int : Integrable (fun t ↦ deriv ψ t * t) volume :=
      (int_mul_cs continuous_id.locallyIntegrable hdψ_c hψ_cs.deriv).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hsplit : ∫ t, deriv ψ t • (h t - b * t) ∂volume =
        (∫ t, deriv ψ t * h t ∂volume) - b * ∫ t, deriv ψ t * t ∂volume := by
      rw [← integral_const_mul, ← integral_sub hdψh_int (hdψt_int.const_mul b)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul]; ring)
    rw [hsplit, show ∫ t, deriv ψ t * h t ∂volume =
        (∫ y, ψ y ∂volume) * ∫ t, deriv ρ t * h t ∂volume by linarith,
      integral_deriv_mul_id_eq_neg (hψ.of_le (by simp)) hψ_cs]
    simp only [b]; ring
  choose a_seq ha_seq using h_on_R
  have ha_eq : ∀ n : ℕ, a_seq n = a_seq 0 := fun n ↦ by
    have hsub : Set.Ioo (-(2 : ℝ)) 2 ⊆ Set.Ioo (-((n : ℝ) + 2)) ((n : ℝ) + 2) :=
      Ioo_subset_Ioo (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hae0 : (fun t ↦ h t - b * t) =ᵐ[volume.restrict (Set.Ioo (-2) 2)] fun _ ↦ a_seq 0 := by
      simpa using ha_seq 0
    have haen : (fun t ↦ h t - b * t) =ᵐ[volume.restrict (Set.Ioo (-2) 2)] fun _ ↦ a_seq n :=
      ae_restrict_of_ae_restrict_of_subset hsub (ha_seq n)
    exact Measure.eqOn_open_of_ae_eq (EventuallyEq.trans (EventuallyEq.symm haen) hae0) isOpen_Ioo
      continuousOn_const continuousOn_const (by norm_num : (0 : ℝ) ∈ Set.Ioo (-2) 2)
  refine ⟨a_seq 0, b, ?_⟩
  have hall : ∀ᵐ t ∂volume, ∀ n : ℕ,
      t ∈ Set.Ioo (-((n : ℝ) + 2)) ((n : ℝ) + 2) → h t - b * t = a_seq 0 :=
    ae_all_iff.mpr fun n ↦ by
      simpa only [ha_eq n] using (ae_restrict_iff' measurableSet_Ioo).mp (ha_seq n)
  filter_upwards [hall] with t ht
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  linarith [ht n ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩]

private lemma weakSol_double_primitive_ae {ν κ S Ξ : ℝ} {V : ℝ → ℝ}
    (hV : IsWeakTravelingWaveDerivSol ν κ S Ξ V) :
    ∃ a b : ℝ, ∀ᵐ X ∂volume, ν ^ 2 * S * V X = a + b * X + ∫ Y in (0 : ℝ)..X,
      ((∫ Z in (0 : ℝ)..Y, S * V Z) - (1 - sgnKappaDerivCoeff κ Ξ Y) * V Y) := by
  let F₀ : ℝ → ℝ := fun X ↦ ∫ Z in (0 : ℝ)..X, S * V Z
  have hSV_loc : LocallyIntegrable (fun Z ↦ S * V Z) volume := loc_const_mul S hV.1
  have hF₀_c : Continuous F₀ := intervalIntegral.continuous_primitive (ii_of_loc hSV_loc) 0
  let g : ℝ → ℝ := fun Y ↦ F₀ Y - (1 - sgnKappaDerivCoeff κ Ξ Y) * V Y
  have hg_loc : LocallyIntegrable g volume :=
    hF₀_c.locallyIntegrable.sub (locallyIntegrable_one_sub_sgnKappa_mul κ Ξ hV.1)
  let F₁ : ℝ → ℝ := fun X ↦ ∫ Y in (0 : ℝ)..X, g Y
  have hF₁_c : Continuous F₁ := intervalIntegral.continuous_primitive (ii_of_loc hg_loc) 0
  have horth : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ X, (ν ^ 2 * S * V X - F₁ X) * deriv (deriv φ) X ∂volume = 0 := fun φ hφ hφ_cs ↦ by
    have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
    have hdφ_c := hφ.continuous_deriv (by simp)
    have hddφ_c := hφ'.continuous_deriv (by simp)
    have h_eq := hV.2 φ hφ hφ_cs; rw [iteratedDeriv_succ, iteratedDeriv_one] at h_eq
    have hF₀_ibp := integral_mul_eq_neg_integral_primitive_mul_deriv hSV_loc
      (hφ.of_le (by simp)) hφ_cs
    have hF₁_ibp := integral_mul_eq_neg_integral_primitive_mul_deriv hg_loc
      (hφ'.of_le (by simp)) hφ_cs.deriv
    have hνVφ''_int := int_mul_cs (loc_const_mul (ν ^ 2 * S) hV.1) hddφ_c hφ_cs.deriv.deriv
    have hlhs : ∫ X, V X * (S * φ X - ν ^ 2 * S * deriv (deriv φ) X) ∂volume =
        (∫ X, S * V X * φ X ∂volume) - ∫ X, ν ^ 2 * S * V X * deriv (deriv φ) X ∂volume :=
      (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)).trans
        (integral_sub (int_mul_cs hSV_loc hφ.continuous hφ_cs) hνVφ''_int)
    have hg_split : ∫ X, g X * deriv φ X ∂volume = (∫ X, F₀ X * deriv φ X ∂volume) -
          ∫ X, (1 - sgnKappaDerivCoeff κ Ξ X) * V X * deriv φ X ∂volume :=
      (integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [g]; ring)).trans
        (integral_sub (int_mul_cs hF₀_c.locallyIntegrable hdφ_c hφ_cs.deriv)
          (int_mul_cs (locallyIntegrable_one_sub_sgnKappa_mul κ Ξ hV.1) hdφ_c hφ_cs.deriv))
    have hdiff : ∫ X, (ν ^ 2 * S * V X - F₁ X) * deriv (deriv φ) X ∂volume =
        (∫ X, ν ^ 2 * S * V X * deriv (deriv φ) X ∂volume) -
          ∫ X, F₁ X * deriv (deriv φ) X ∂volume :=
      (integral_congr_ae (Eventually.of_forall fun _ ↦ sub_mul _ _ _)).trans
        (integral_sub hνVφ''_int (int_mul_cs hF₁_c.locallyIntegrable hddφ_c hφ_cs.deriv.deriv))
    change ∫ X, S * V X * φ X ∂volume = - ∫ X, F₀ X * deriv φ X ∂volume at hF₀_ibp
    change ∫ X, g X * deriv φ X ∂volume = - ∫ X, F₁ X * deriv (deriv φ) X ∂volume at hF₁_ibp
    rw [hdiff]; linarith
  have hh_loc : LocallyIntegrable (fun X ↦ ν ^ 2 * S * V X - F₁ X) volume :=
    (loc_const_mul (ν ^ 2 * S) hV.1).sub hF₁_c.locallyIntegrable
  obtain ⟨a, b, hab⟩ := exists_affine_ae_of_integral_mul_deriv_deriv_eq_zero hh_loc horth
  exact ⟨a, b, hab.mono fun X hX ↦ by linarith⟩

end DuBoisReymondHelpers

/-- **Continuity Regularity of Weak Solutions**: for $\nu > 0$ and $S > 0$, every locally
integrable weak solution of `\label{TWODE2}` admits a unique continuous representative, which is a
continuous distributional solution (`IsTravelingWaveDerivSol`). -/
theorem IsWeakTravelingWaveDerivSol.existsUnique_continuous_ae_eq
    {ν κ S Ξ : ℝ} {V : ℝ → ℝ} (hV : IsWeakTravelingWaveDerivSol ν κ S Ξ V)
    (hν : 0 < ν) (hS : 0 < S) :
    ∃! V_cont : ℝ → ℝ, V =ᵐ[volume] V_cont ∧ IsTravelingWaveDerivSol ν κ S Ξ V_cont := by
  obtain ⟨a, b, hab⟩ := weakSol_double_primitive_ae hV
  have hden : 0 < ν ^ 2 * S := by positivity
  let g : ℝ → ℝ := fun Y ↦ (∫ Z in (0 : ℝ)..Y, S * V Z) - (1 - sgnKappaDerivCoeff κ Ξ Y) * V Y
  have hg_loc : LocallyIntegrable g volume :=
    (intervalIntegral.continuous_primitive (ii_of_loc (loc_const_mul S hV.1)) 0
      |>.locallyIntegrable).sub (locallyIntegrable_one_sub_sgnKappa_mul κ Ξ hV.1)
  let V_cont : ℝ → ℝ := fun X ↦ (a + b * X + ∫ Y in (0 : ℝ)..X, g Y) / (ν ^ 2 * S)
  have hVc_cont : Continuous V_cont :=
    ((continuous_const.add (continuous_const.mul continuous_id)).add
      (intervalIntegral.continuous_primitive (ii_of_loc hg_loc) 0)).div_const (ν ^ 2 * S)
  have hae : V =ᵐ[volume] V_cont := hab.mono fun X hX ↦ by
    change V X = (a + b * X + ∫ Y in (0 : ℝ)..X, g Y) / (ν ^ 2 * S)
    rw [← hX, mul_div_cancel_left₀ _ hden.ne']
  exact ⟨V_cont, ⟨hae, hVc_cont, (hV.congr_ae hae).2⟩, fun V' ⟨hae', hV'⟩ ↦
    Measure.eq_of_ae_eq (hae'.symm.trans hae) hV'.1 hVc_cont⟩

/-- Interface matching and derivative-jump conditions (`\label{JC}`, lines 763–772): continuity of
$V$ on $\mathbb{R}$ together with one-sided derivatives at $-\Xi$ and $+\Xi$ satisfying
$V'(-\Xi - 0) = V'(-\Xi + 0) - (\nu^2 S \kappa)^{-1} V(-\Xi)$ and
$V'(+\Xi + 0) = V'(+\Xi - 0) - (\nu^2 S \kappa)^{-1} V(+\Xi)$. -/
def SatisfiesMatchingJumpConditions (ν κ S Ξ : ℝ) (V : ℝ → ℝ) : Prop :=
  Continuous V ∧
    (∃ dML dMR : ℝ, HasDerivWithinAt V dML (Set.Iic (-Ξ)) (-Ξ) ∧
      HasDerivWithinAt V dMR (Set.Ici (-Ξ)) (-Ξ) ∧ dML = dMR - 1 / (ν ^ 2 * S * κ) * V (-Ξ)) ∧
    (∃ dPL dPR : ℝ, HasDerivWithinAt V dPL (Set.Iic Ξ) Ξ ∧
      HasDerivWithinAt V dPR (Set.Ici Ξ) Ξ ∧ dPR = dPL - 1 / (ν ^ 2 * S * κ) * V Ξ)

theorem satisfiesMatchingJumpConditions_def (ν κ S Ξ : ℝ) (V : ℝ → ℝ) :
    SatisfiesMatchingJumpConditions ν κ S Ξ V = (Continuous V ∧
      (∃ dML dMR : ℝ, HasDerivWithinAt V dML (Set.Iic (-Ξ)) (-Ξ) ∧
        HasDerivWithinAt V dMR (Set.Ici (-Ξ)) (-Ξ) ∧ dML = dMR - 1 / (ν ^ 2 * S * κ) * V (-Ξ)) ∧
      (∃ dPL dPR : ℝ, HasDerivWithinAt V dPL (Set.Iic Ξ) Ξ ∧
        HasDerivWithinAt V dPR (Set.Ici Ξ) Ξ ∧ dPR = dPL - 1 / (ν ^ 2 * S * κ) * V Ξ)) := rfl

@[simp, grind =] theorem satisfiesMatchingJumpConditions_iff (ν κ S Ξ : ℝ) (V : ℝ → ℝ) :
    SatisfiesMatchingJumpConditions ν κ S Ξ V ↔ Continuous V ∧
      (∃ dML dMR : ℝ, HasDerivWithinAt V dML (Set.Iic (-Ξ)) (-Ξ) ∧
        HasDerivWithinAt V dMR (Set.Ici (-Ξ)) (-Ξ) ∧ dML = dMR - 1 / (ν ^ 2 * S * κ) * V (-Ξ)) ∧
      (∃ dPL dPR : ℝ, HasDerivWithinAt V dPL (Set.Iic Ξ) Ξ ∧
        HasDerivWithinAt V dPR (Set.Ici Ξ) Ξ ∧ dPR = dPL - 1 / (ν ^ 2 * S * κ) * V Ξ) := Iff.rfl

namespace IsTravelingWaveDerivSol

private noncomputable def driftIntegrand (ν κ S Ξ b : ℝ) (V : ℝ → ℝ) (Y : ℝ) : ℝ :=
  (1 / (ν ^ 2 * S)) * (b + ((∫ Z in (0 : ℝ)..Y, S * V Z) - (1 - sgnKappaDerivCoeff κ Ξ Y) * V Y))

private lemma exists_increment_rep {ν κ S Ξ : ℝ} {V : ℝ → ℝ}
    (hV : IsTravelingWaveDerivSol ν κ S Ξ V) (hν : 0 < ν) (hS : 0 < S) :
    ∃ b : ℝ, Measurable (driftIntegrand ν κ S Ξ b V) ∧
      LocallyIntegrable (driftIntegrand ν κ S Ξ b V) volume ∧
      ∀ x₀ X : ℝ, V X = V x₀ + ∫ Y in x₀..X, driftIntegrand ν κ S Ξ b V Y := by
  obtain ⟨a, b, hab⟩ := weakSol_double_primitive_ae hV.isWeakTravelingWaveDerivSol
  have hden_ne : ν ^ 2 * S ≠ 0 := by positivity
  let F₀ : ℝ → ℝ := fun Y ↦ ∫ Z in (0 : ℝ)..Y, S * V Z
  have hF₀_c : Continuous F₀ :=
    intervalIntegral.continuous_primitive (ii_of_loc (loc_const_mul S hV.1.locallyIntegrable)) 0
  let g : ℝ → ℝ := fun Y ↦ F₀ Y - (1 - sgnKappaDerivCoeff κ Ξ Y) * V Y
  have hg_loc : LocallyIntegrable g volume :=
    hF₀_c.locallyIntegrable.sub (locallyIntegrable_one_sub_sgnKappa_mul κ Ξ hV.1.locallyIntegrable)
  have hrep : ∀ X : ℝ, ν ^ 2 * S * V X = a + b * X + ∫ Y in (0 : ℝ)..X, g Y :=
    congrFun <| Measure.eq_of_ae_eq hab (continuous_const.mul hV.1) <|
      (continuous_const.add (continuous_const.mul continuous_id)).add
        (intervalIntegral.continuous_primitive (ii_of_loc hg_loc) 0)
  refine ⟨b, measurable_const.mul (measurable_const.add (hF₀_c.measurable.sub
      ((measurable_const.sub (Measurable.ite measurableSet_Icc measurable_const
        measurable_const)).mul hV.1.measurable))),
    loc_const_mul (1 / (ν ^ 2 * S)) ((locallyIntegrable_const b).add hg_loc), fun x₀ X ↦ ?_⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (ii_of_loc hg_loc 0 x₀) (ii_of_loc hg_loc x₀ X)
  change V X = V x₀ + ∫ Y in x₀..X, (1 / (ν ^ 2 * S)) * (b + g Y)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (ii_of_loc hg_loc x₀ X),
    intervalIntegral.integral_const, smul_eq_mul,
    ← show ν ^ 2 * S * (V X - V x₀) = (X - x₀) * b + ∫ Y in x₀..X, g Y by
      linarith [hrep X, hrep x₀]]
  field_simp; ring

private lemma hasDerivAt_and_second_on_open {ν κ S Ξ : ℝ} {V : ℝ → ℝ}
    (hV : IsTravelingWaveDerivSol ν κ S Ξ V) (hν : 0 < ν) (hS : 0 < S)
    {U : Set ℝ} (hU : IsOpen U) {c₀ : ℝ} (hc₀ : ∀ Y ∈ U, sgnKappaDerivCoeff κ Ξ Y = c₀) :
    ContDiffOn ℝ 2 V U ∧
      (∀ X ∈ U, HasDerivAt V (deriv V X) X ∧
        HasDerivAt (deriv V) ((S * V X - (1 - c₀) * deriv V X) / (ν ^ 2 * S)) X) ∧
      ∀ X ∈ U, ν ^ 2 * S * iteratedDeriv 2 V X + (1 - c₀) * deriv V X - S * V X = 0 := by
  obtain ⟨b, _, hw_loc, hinc⟩ := hV.exists_increment_rep hν hS
  have hden_ne : ν ^ 2 * S ≠ 0 := by positivity
  let F₀ : ℝ → ℝ := fun Y ↦ ∫ Z in (0 : ℝ)..Y, S * V Z
  have hSV_c : Continuous (fun Z ↦ S * V Z) := continuous_const.mul hV.1
  have hF₀_hd : ∀ Y : ℝ, HasDerivAt F₀ (S * V Y) Y := fun Y ↦
    intervalIntegral.integral_hasDerivAt_right (hSV_c.intervalIntegrable 0 Y)
      (hSV_c.stronglyMeasurableAtFilter volume (𝓝 Y)) hSV_c.continuousAt
  have hF₀_c : Continuous F₀ := continuous_iff_continuousAt.mpr fun Y ↦ (hF₀_hd Y).continuousAt
  let wc : ℝ → ℝ := fun Y ↦ (1 / (ν ^ 2 * S)) * (b + (F₀ Y - (1 - c₀) * V Y))
  have hwc_c : Continuous wc :=
    continuous_const.mul (continuous_const.add (hF₀_c.sub (continuous_const.mul hV.1)))
  have h1 : ∀ X ∈ U, HasDerivAt V ((b + F₀ X - (1 - c₀) * V X) / (ν ^ 2 * S)) X := fun X hX ↦ by
    have hw_contAt : ContinuousAt (driftIntegrand ν κ S Ξ b V) X := hwc_c.continuousAt.congr <| by
      filter_upwards [hU.mem_nhds hX] with Y hY; simp only [driftIntegrand, F₀, wc, hc₀ Y hY]
    have hprim := (intervalIntegral.integral_hasDerivAt_right (ii_of_loc hw_loc 0 X)
      hw_loc.aestronglyMeasurable.stronglyMeasurableAtFilter hw_contAt).const_add (V 0)
    exact (hprim.congr_of_eventuallyEq (Eventually.of_forall (hinc 0))).congr_deriv
      (by simp only [driftIntegrand, F₀, hc₀ X hX]; ring)
  have h2 : ∀ X ∈ U, HasDerivAt (deriv V)
      ((S * V X - (1 - c₀) * deriv V X) / (ν ^ 2 * S)) X := fun X hX ↦
    (((((hF₀_hd X).const_add b).fun_sub (((h1 X hX).deriv ▸ h1 X hX).const_mul (1 - c₀))).div_const
      (ν ^ 2 * S)).congr_deriv rfl).congr_of_eventuallyEq
      (Eventually.mono (hU.mem_nhds hX) fun Y hY ↦ (h1 Y hY).deriv)
  have hdV_c : ContinuousOn (deriv V) U := fun X hX ↦ (h2 X hX).continuousAt.continuousWithinAt
  have hddV_c : ContinuousOn (deriv (deriv V)) U :=
    (((continuousOn_const.mul hV.1.continuousOn).sub
      (continuousOn_const.mul hdV_c)).div_const (ν ^ 2 * S)).congr fun X hX ↦ (h2 X hX).deriv
  have hc1 : ContDiffOn ℝ 1 (deriv V) U :=
    (contDiffOn_succ_iff_deriv_of_isOpen hU (n := (0 : ℕ∞ω))).mpr
      ⟨fun X hX ↦ (h2 X hX).differentiableAt.differentiableWithinAt,
        by simpa using (contDiffOn_zero (𝕜 := ℝ)).mpr hddV_c⟩
  refine ⟨(contDiffOn_succ_iff_deriv_of_isOpen hU (n := (1 : ℕ∞ω))).mpr
    ⟨fun X hX ↦ (h1 X hX).differentiableAt.differentiableWithinAt, by simpa using hc1⟩,
    fun X hX ↦ ⟨(h1 X hX).deriv ▸ h1 X hX, h2 X hX⟩, fun X hX ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, (h2 X hX).deriv]; field_simp; ring

/-- For $\nu > 0$ and $S > 0$, every continuous distributional solution is $C^2$ on
$(-\infty, -\Xi)$. -/
theorem contDiffOn_Iio {ν κ S Ξ : ℝ} {V : ℝ → ℝ}
    (hV : IsTravelingWaveDerivSol ν κ S Ξ V) (hν : 0 < ν) (hS : 0 < S) :
    ContDiffOn ℝ 2 V (Set.Iio (-Ξ)) :=
  (hV.hasDerivAt_and_second_on_open hν hS isOpen_Iio fun _ ↦ sgnKappaDerivCoeff_of_lt_neg).1

/-- On $(-\infty, -\Xi)$, a continuous distributional solution satisfies
$\nu^2 S V''(X) + V'(X) - S V(X) = 0$. -/
theorem ode_Iio {ν κ S Ξ : ℝ} {V : ℝ → ℝ}
    (hV : IsTravelingWaveDerivSol ν κ S Ξ V) (hν : 0 < ν) (hS : 0 < S) {X : ℝ} (hX : X < -Ξ) :
    ν ^ 2 * S * iteratedDeriv 2 V X + deriv V X - S * V X = 0 := by
  linarith [(hV.hasDerivAt_and_second_on_open hν hS isOpen_Iio
    fun _ ↦ sgnKappaDerivCoeff_of_lt_neg).2.2 X hX]

/-- For $\nu > 0$ and $S > 0$, every continuous distributional solution is $C^2$ on
$(-\Xi, \Xi)$. -/
theorem contDiffOn_Ioo {ν κ S Ξ : ℝ} {V : ℝ → ℝ}
    (hV : IsTravelingWaveDerivSol ν κ S Ξ V) (hν : 0 < ν) (hS : 0 < S) :
    ContDiffOn ℝ 2 V (Set.Ioo (-Ξ) Ξ) :=
  (hV.hasDerivAt_and_second_on_open hν hS isOpen_Ioo
    fun _ hY ↦ sgnKappaDerivCoeff_of_mem_Icc (Ioo_subset_Icc_self hY)).1

/-- On $(-\Xi, \Xi)$, for $\nu > 0$, $\kappa \neq 0$, and $S > 0$, a continuous distributional
solution satisfies $\nu^2 S V''(X) - \frac{1 - \kappa}{\kappa} V'(X) - S V(X) = 0$. -/
theorem ode_Ioo {ν κ S Ξ : ℝ} {V : ℝ → ℝ}
    (hV : IsTravelingWaveDerivSol ν κ S Ξ V) (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S)
    {X : ℝ} (hX : X ∈ Set.Ioo (-Ξ) Ξ) :
    ν ^ 2 * S * iteratedDeriv 2 V X - (1 - κ) / κ * deriv V X - S * V X = 0 := by
  have h := (hV.hasDerivAt_and_second_on_open hν hS isOpen_Ioo
    fun _ hY ↦ sgnKappaDerivCoeff_of_mem_Icc (Ioo_subset_Icc_self hY)).2.2 X hX
  rw [show 1 - 1 / κ = -((1 - κ) / κ) by field_simp; ring] at h; linear_combination h

/-- For $\nu > 0$ and $S > 0$, every continuous distributional solution is $C^2$ on
$(\Xi, +\infty)$. -/
theorem contDiffOn_Ioi {ν κ S Ξ : ℝ} {V : ℝ → ℝ}
    (hV : IsTravelingWaveDerivSol ν κ S Ξ V) (hν : 0 < ν) (hS : 0 < S) :
    ContDiffOn ℝ 2 V (Set.Ioi Ξ) :=
  (hV.hasDerivAt_and_second_on_open hν hS isOpen_Ioi fun _ ↦ sgnKappaDerivCoeff_of_lt).1

/-- On $(\Xi, +\infty)$, a continuous distributional solution satisfies
$\nu^2 S V''(X) + V'(X) - S V(X) = 0$. -/
theorem ode_Ioi {ν κ S Ξ : ℝ} {V : ℝ → ℝ}
    (hV : IsTravelingWaveDerivSol ν κ S Ξ V) (hν : 0 < ν) (hS : 0 < S) {X : ℝ} (hX : Ξ < X) :
    ν ^ 2 * S * iteratedDeriv 2 V X + deriv V X - S * V X = 0 := by
  linarith [(hV.hasDerivAt_and_second_on_open hν hS isOpen_Ioi
    fun _ ↦ sgnKappaDerivCoeff_of_lt).2.2 X hX]

/-- For $\nu > 0$, $S > 0$, and $\Xi > 0$, every continuous distributional solution satisfies the
one-sided derivative matching jump conditions `\label{JC}` at $X = -\Xi$ and $X = +\Xi$. -/
theorem satisfiesMatchingJumpConditions {ν κ S Ξ : ℝ} {V : ℝ → ℝ}
    (hV : IsTravelingWaveDerivSol ν κ S Ξ V) (hν : 0 < ν) (hS : 0 < S) (hΞ : 0 < Ξ) :
    SatisfiesMatchingJumpConditions ν κ S Ξ V := by
  obtain ⟨b, hw_meas, hw_loc, hV_inc⟩ := hV.exists_increment_rep hν hS
  have hden_ne : ν ^ 2 * S ≠ 0 := by positivity
  let F₀ : ℝ → ℝ := fun Y ↦ ∫ Z in (0 : ℝ)..Y, S * V Z
  have hF₀_c : Continuous F₀ :=
    intervalIntegral.continuous_primitive (ii_of_loc (loc_const_mul S hV.1.locallyIntegrable)) 0
  have hhd_left : ∀ (x₀ L : ℝ), Tendsto (driftIntegrand ν κ S Ξ b V) (𝓝[<] x₀) (𝓝 L) →
      HasDerivWithinAt V L (Set.Iic x₀) x₀ := fun x₀ L htend ↦ by
    have hinf : 𝓝[Set.Iic x₀] x₀ ⊓ ae volume ≤ 𝓝[<] x₀ :=
      le_inf (inf_le_left.trans nhdsWithin_le_nhds) (Filter.le_principal_iff.mpr <| by
        filter_upwards [Filter.mem_inf_of_left self_mem_nhdsWithin,
          Filter.mem_inf_of_right (Measure.ae_ne volume x₀)] with _ hr hne
        exact lt_of_le_of_ne hr hne)
    exact ((intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
      (a := x₀) (b := x₀) (s := Set.Iic x₀) (t := Set.Iic x₀)
      (ii_of_loc hw_loc x₀ x₀) hw_meas.stronglyMeasurable.stronglyMeasurableAtFilter
      (htend.mono_left hinf)).const_add (V x₀)).congr_of_eventuallyEq
      (Eventually.of_forall (hV_inc x₀)) (hV_inc x₀ x₀)
  have hhd_right : ∀ (x₀ L : ℝ), Tendsto (driftIntegrand ν κ S Ξ b V) (𝓝[>] x₀) (𝓝 L) →
      HasDerivWithinAt V L (Set.Ici x₀) x₀ := fun x₀ L htend ↦
    ((intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
      (a := x₀) (b := x₀) (s := Set.Ici x₀) (t := Set.Ioi x₀)
      (ii_of_loc hw_loc x₀ x₀) hw_meas.stronglyMeasurable.stronglyMeasurableAtFilter
      (htend.mono_left inf_le_left)).const_add (V x₀)).congr_of_eventuallyEq
      (Eventually.of_forall (hV_inc x₀)) (hV_inc x₀ x₀)
  let wc : ℝ → ℝ → ℝ := fun c Y ↦ (1 / (ν ^ 2 * S)) * (b + (F₀ Y - (1 - c) * V Y))
  have hwc : ∀ c, Continuous (wc c) := fun _ ↦
    continuous_const.mul (continuous_const.add (hF₀_c.sub (continuous_const.mul hV.1)))
  refine ⟨hV.1, ⟨wc 0 (-Ξ), wc (1 / κ) (-Ξ), ?_, ?_, by dsimp only [wc]; field_simp; ring⟩,
    ⟨wc (1 / κ) Ξ, wc 0 Ξ, ?_, ?_, by dsimp only [wc]; field_simp; ring⟩⟩
  · exact hhd_left (-Ξ) _ (((hwc 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Eventually.mono self_mem_nhdsWithin fun Y hY ↦ by
        simp [driftIntegrand, F₀, wc, sgnKappaDerivCoeff_of_lt_neg hY]))
  · exact hhd_right (-Ξ) _ (((hwc (1 / κ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Eventually.mono (Ioo_mem_nhdsGT (by linarith : -Ξ < Ξ)) fun Y hY ↦ by
        simp [driftIntegrand, F₀, wc, sgnKappaDerivCoeff_of_mem_Icc (Ioo_subset_Icc_self hY)]))
  · exact hhd_left Ξ _ (((hwc (1 / κ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Eventually.mono (Ioo_mem_nhdsLT (by linarith : -Ξ < Ξ)) fun Y hY ↦ by
        simp [driftIntegrand, F₀, wc, sgnKappaDerivCoeff_of_mem_Icc (Ioo_subset_Icc_self hY)]))
  · exact hhd_right Ξ _ (((hwc 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Eventually.mono self_mem_nhdsWithin fun Y hY ↦ by
        simp [driftIntegrand, F₀, wc, sgnKappaDerivCoeff_of_lt hY]))

end IsTravelingWaveDerivSol

/-! ### 3. Exponential Ansatz, Matching Formulas, and Bidirectional Classification -/

/-- Three-interval exponential ansatz for the traveling-wave derivative profile $V(X)$
(`\label{TWSolV}`, lines 750–758). -/
noncomputable def waveDerivAnsatz (ν κ S AMinus APlus BMinus BPlus CMinus CPlus Ξ X : ℝ) : ℝ :=
  if X < -Ξ then AMinus * Real.exp (lambdaMinus ν S * X) + APlus * Real.exp (lambdaPlus ν S * X)
  else if X ≤ Ξ then BMinus * Real.exp (muMinus ν κ S * X) + BPlus * Real.exp (muPlus ν κ S * X)
  else CMinus * Real.exp (lambdaMinus ν S * X) + CPlus * Real.exp (lambdaPlus ν S * X)

theorem waveDerivAnsatz_def (ν κ S AMinus APlus BMinus BPlus CMinus CPlus Ξ X : ℝ) :
    waveDerivAnsatz ν κ S AMinus APlus BMinus BPlus CMinus CPlus Ξ X =
      if X < -Ξ then AMinus * Real.exp (lambdaMinus ν S * X) + APlus * Real.exp (lambdaPlus ν S * X)
      else if X ≤ Ξ then BMinus * Real.exp (muMinus ν κ S * X) + BPlus * Real.exp (muPlus ν κ S * X)
      else CMinus * Real.exp (lambdaMinus ν S * X) + CPlus * Real.exp (lambdaPlus ν S * X) := rfl

/-- Matching coefficient $A_-$ on $(-\infty, -\Xi]$ (`\label{TWCoeff}`, line 785). -/
noncomputable def coeffAMinus (ν κ S Ξ BMinus BPlus : ℝ) : ℝ :=
  (tauPM ν κ S * BMinus * Real.exp (-muMinus ν κ S * Ξ) +
    tauPP ν κ S * BPlus * Real.exp (-muPlus ν κ S * Ξ)) *
  (Real.exp (lambdaMinus ν S * Ξ) / (lambdaMinus ν S - lambdaPlus ν S))

/-- Matching coefficient $A_+$ on $(-\infty, -\Xi]$ (`\label{TWCoeff}`, line 787). -/
noncomputable def coeffAPlus (ν κ S Ξ BMinus BPlus : ℝ) : ℝ :=
  (tauMM ν κ S * BMinus * Real.exp (-muMinus ν κ S * Ξ) +
    tauMP ν κ S * BPlus * Real.exp (-muPlus ν κ S * Ξ)) *
  (Real.exp (lambdaPlus ν S * Ξ) / (lambdaPlus ν S - lambdaMinus ν S))

/-- Matching coefficient $C_-$ on $[\Xi, +\infty)$ (`\label{TWCoeff}`, line 789). -/
noncomputable def coeffCMinus (ν κ S Ξ BMinus BPlus : ℝ) : ℝ :=
  (tauPM ν κ S * BMinus * Real.exp (muMinus ν κ S * Ξ) +
    tauPP ν κ S * BPlus * Real.exp (muPlus ν κ S * Ξ)) *
  (Real.exp (-lambdaMinus ν S * Ξ) / (lambdaMinus ν S - lambdaPlus ν S))

/-- Matching coefficient $C_+$ on $[\Xi, +\infty)$ (`\label{TWCoeff}`, line 791). -/
noncomputable def coeffCPlus (ν κ S Ξ BMinus BPlus : ℝ) : ℝ :=
  (tauMM ν κ S * BMinus * Real.exp (muMinus ν κ S * Ξ) +
    tauMP ν κ S * BPlus * Real.exp (muPlus ν κ S * Ξ)) *
  (Real.exp (-lambdaPlus ν S * Ξ) / (lambdaPlus ν S - lambdaMinus ν S))

theorem coeffAMinus_def (ν κ S Ξ BMinus BPlus : ℝ) : coeffAMinus ν κ S Ξ BMinus BPlus =
    (tauPM ν κ S * BMinus * Real.exp (-muMinus ν κ S * Ξ) +
      tauPP ν κ S * BPlus * Real.exp (-muPlus ν κ S * Ξ)) *
    (Real.exp (lambdaMinus ν S * Ξ) / (lambdaMinus ν S - lambdaPlus ν S)) := rfl

theorem coeffAPlus_def (ν κ S Ξ BMinus BPlus : ℝ) : coeffAPlus ν κ S Ξ BMinus BPlus =
    (tauMM ν κ S * BMinus * Real.exp (-muMinus ν κ S * Ξ) +
      tauMP ν κ S * BPlus * Real.exp (-muPlus ν κ S * Ξ)) *
    (Real.exp (lambdaPlus ν S * Ξ) / (lambdaPlus ν S - lambdaMinus ν S)) := rfl

theorem coeffCMinus_def (ν κ S Ξ BMinus BPlus : ℝ) : coeffCMinus ν κ S Ξ BMinus BPlus =
    (tauPM ν κ S * BMinus * Real.exp (muMinus ν κ S * Ξ) +
      tauPP ν κ S * BPlus * Real.exp (muPlus ν κ S * Ξ)) *
    (Real.exp (-lambdaMinus ν S * Ξ) / (lambdaMinus ν S - lambdaPlus ν S)) := rfl

theorem coeffCPlus_def (ν κ S Ξ BMinus BPlus : ℝ) : coeffCPlus ν κ S Ξ BMinus BPlus =
    (tauMM ν κ S * BMinus * Real.exp (muMinus ν κ S * Ξ) +
      tauMP ν κ S * BPlus * Real.exp (muPlus ν κ S * Ξ)) *
    (Real.exp (-lambdaPlus ν S * Ξ) / (lambdaPlus ν S - lambdaMinus ν S)) := rfl

private lemma outer_eval_and_deriv_id {ν κ S x₀ D₁ D₂ : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    ((tauPM ν κ S * D₁ + tauPP ν κ S * D₂) *
          (Real.exp (-lambdaMinus ν S * x₀) / (lambdaMinus ν S - lambdaPlus ν S)) *
          Real.exp (lambdaMinus ν S * x₀) +
        (tauMM ν κ S * D₁ + tauMP ν κ S * D₂) *
          (Real.exp (-lambdaPlus ν S * x₀) / (lambdaPlus ν S - lambdaMinus ν S)) *
          Real.exp (lambdaPlus ν S * x₀) = D₁ + D₂) ∧
      (lambdaMinus ν S * ((tauPM ν κ S * D₁ + tauPP ν κ S * D₂) *
          (Real.exp (-lambdaMinus ν S * x₀) / (lambdaMinus ν S - lambdaPlus ν S))) *
          Real.exp (lambdaMinus ν S * x₀) +
        lambdaPlus ν S * ((tauMM ν κ S * D₁ + tauMP ν κ S * D₂) *
          (Real.exp (-lambdaPlus ν S * x₀) / (lambdaPlus ν S - lambdaMinus ν S))) *
          Real.exp (lambdaPlus ν S * x₀) =
        muMinus ν κ S * D₁ + muPlus ν κ S * D₂ - 1 / (ν ^ 2 * S * κ) * (D₁ + D₂)) := by
  have hlt := lambdaMinus_lt_lambdaPlus hν hS
  have hd1 : lambdaMinus ν S - lambdaPlus ν S ≠ 0 := sub_ne_zero.mpr hlt.ne
  have hd2 : lambdaPlus ν S - lambdaMinus ν S ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have he1 : Real.exp (lambdaMinus ν S * x₀) ≠ 0 := Real.exp_ne_zero _
  have he2 : Real.exp (lambdaPlus ν S * x₀) ≠ 0 := Real.exp_ne_zero _
  rw [show -lambdaMinus ν S * x₀ = -(lambdaMinus ν S * x₀) by ring, Real.exp_neg,
    show -lambdaPlus ν S * x₀ = -(lambdaPlus ν S * x₀) by ring, Real.exp_neg,
    tauMM_def, tauMP_def, tauPM_def, tauPP_def]
  constructor <;> { field_simp; ring }

private lemma coeffA_both {ν κ S Ξ BMinus BPlus : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    (coeffAMinus ν κ S Ξ BMinus BPlus * Real.exp (lambdaMinus ν S * (-Ξ)) +
        coeffAPlus ν κ S Ξ BMinus BPlus * Real.exp (lambdaPlus ν S * (-Ξ)) =
      BMinus * Real.exp (muMinus ν κ S * (-Ξ)) + BPlus * Real.exp (muPlus ν κ S * (-Ξ))) ∧
    (lambdaMinus ν S * coeffAMinus ν κ S Ξ BMinus BPlus * Real.exp (lambdaMinus ν S * (-Ξ)) +
        lambdaPlus ν S * coeffAPlus ν κ S Ξ BMinus BPlus * Real.exp (lambdaPlus ν S * (-Ξ)) =
      muMinus ν κ S * BMinus * Real.exp (muMinus ν κ S * (-Ξ)) +
        muPlus ν κ S * BPlus * Real.exp (muPlus ν κ S * (-Ξ)) -
        1 / (ν ^ 2 * S * κ) *
          (BMinus * Real.exp (muMinus ν κ S * (-Ξ)) + BPlus * Real.exp (muPlus ν κ S * (-Ξ)))) := by
  have h := outer_eval_and_deriv_id (κ := κ) (x₀ := -Ξ)
    (D₁ := BMinus * Real.exp (muMinus ν κ S * (-Ξ)))
    (D₂ := BPlus * Real.exp (muPlus ν κ S * (-Ξ))) hν hS
  rw [coeffAMinus_def, coeffAPlus_def, show -muMinus ν κ S * Ξ = muMinus ν κ S * (-Ξ) by ring,
    show -muPlus ν κ S * Ξ = muPlus ν κ S * (-Ξ) by ring,
    show lambdaMinus ν S * Ξ = -lambdaMinus ν S * (-Ξ) by ring,
    show lambdaPlus ν S * Ξ = -lambdaPlus ν S * (-Ξ) by ring]
  exact ⟨by simpa only [mul_assoc] using h.1, by simpa only [mul_assoc] using h.2⟩

/-- Value-matching identity at $X = -\Xi$. -/
theorem coeffA_eval_neg_Xi {ν κ S Ξ BMinus BPlus : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    coeffAMinus ν κ S Ξ BMinus BPlus * Real.exp (lambdaMinus ν S * (-Ξ)) +
        coeffAPlus ν κ S Ξ BMinus BPlus * Real.exp (lambdaPlus ν S * (-Ξ)) =
      BMinus * Real.exp (muMinus ν κ S * (-Ξ)) + BPlus * Real.exp (muPlus ν κ S * (-Ξ)) :=
  (coeffA_both hν hS).1

/-- Value-matching identity at $X = +\Xi$. -/
theorem coeffC_eval_pos_Xi {ν κ S Ξ BMinus BPlus : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    coeffCMinus ν κ S Ξ BMinus BPlus * Real.exp (lambdaMinus ν S * Ξ) +
        coeffCPlus ν κ S Ξ BMinus BPlus * Real.exp (lambdaPlus ν S * Ξ) =
      BMinus * Real.exp (muMinus ν κ S * Ξ) + BPlus * Real.exp (muPlus ν κ S * Ξ) := by
  have h := (outer_eval_and_deriv_id (κ := κ) (x₀ := Ξ)
    (D₁ := BMinus * Real.exp (muMinus ν κ S * Ξ))
    (D₂ := BPlus * Real.exp (muPlus ν κ S * Ξ)) hν hS).1
  rw [coeffCMinus_def, coeffCPlus_def]; simpa only [mul_assoc] using h

/-- Derivative-jump matching identity at $X = -\Xi$. -/
theorem coeffA_deriv_eval_neg_Xi {ν κ S Ξ BMinus BPlus : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    lambdaMinus ν S * coeffAMinus ν κ S Ξ BMinus BPlus * Real.exp (lambdaMinus ν S * (-Ξ)) +
        lambdaPlus ν S * coeffAPlus ν κ S Ξ BMinus BPlus * Real.exp (lambdaPlus ν S * (-Ξ)) =
      muMinus ν κ S * BMinus * Real.exp (muMinus ν κ S * (-Ξ)) +
        muPlus ν κ S * BPlus * Real.exp (muPlus ν κ S * (-Ξ)) -
        1 / (ν ^ 2 * S * κ) *
          (BMinus * Real.exp (muMinus ν κ S * (-Ξ)) + BPlus * Real.exp (muPlus ν κ S * (-Ξ))) :=
  (coeffA_both hν hS).2

/-- Derivative-jump matching identity at $X = +\Xi$. -/
theorem coeffC_deriv_eval_pos_Xi {ν κ S Ξ BMinus BPlus : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    lambdaMinus ν S * coeffCMinus ν κ S Ξ BMinus BPlus * Real.exp (lambdaMinus ν S * Ξ) +
        lambdaPlus ν S * coeffCPlus ν κ S Ξ BMinus BPlus * Real.exp (lambdaPlus ν S * Ξ) =
      muMinus ν κ S * BMinus * Real.exp (muMinus ν κ S * Ξ) +
        muPlus ν κ S * BPlus * Real.exp (muPlus ν κ S * Ξ) -
        1 / (ν ^ 2 * S * κ) *
          (BMinus * Real.exp (muMinus ν κ S * Ξ) + BPlus * Real.exp (muPlus ν κ S * Ξ)) := by
  have h := (outer_eval_and_deriv_id (κ := κ) (x₀ := Ξ)
    (D₁ := BMinus * Real.exp (muMinus ν κ S * Ξ))
    (D₂ := BPlus * Real.exp (muPlus ν κ S * Ξ)) hν hS).2
  rw [coeffCMinus_def, coeffCPlus_def]; simpa only [mul_assoc] using h

/-- Matched traveling-wave derivative profile $V(X)$ parameterized by the spinodal amplitudes
$(B_-, B_+)$ via `\label{TWSolV}` and `\label{TWCoeff}` (lines 750–796). -/
noncomputable def waveDerivProfile (ν κ S Ξ BMinus BPlus X : ℝ) : ℝ :=
  waveDerivAnsatz ν κ S (coeffAMinus ν κ S Ξ BMinus BPlus) (coeffAPlus ν κ S Ξ BMinus BPlus)
    BMinus BPlus (coeffCMinus ν κ S Ξ BMinus BPlus) (coeffCPlus ν κ S Ξ BMinus BPlus) Ξ X

theorem waveDerivProfile_def (ν κ S Ξ BMinus BPlus X : ℝ) :
    waveDerivProfile ν κ S Ξ BMinus BPlus X =
      waveDerivAnsatz ν κ S (coeffAMinus ν κ S Ξ BMinus BPlus) (coeffAPlus ν κ S Ξ BMinus BPlus)
        BMinus BPlus (coeffCMinus ν κ S Ξ BMinus BPlus) (coeffCPlus ν κ S Ξ BMinus BPlus) Ξ X :=
  rfl

private lemma waveDerivProfile_of_lt_neg {ν κ S Ξ BMinus BPlus X : ℝ} (hX : X < -Ξ) :
    waveDerivProfile ν κ S Ξ BMinus BPlus X =
      coeffAMinus ν κ S Ξ BMinus BPlus * Real.exp (lambdaMinus ν S * X) +
        coeffAPlus ν κ S Ξ BMinus BPlus * Real.exp (lambdaPlus ν S * X) := by
  rw [waveDerivProfile_def, waveDerivAnsatz_def]; split_ifs; rfl

/-- Evaluation of `waveDerivProfile` on $I_0 = [-\Xi, \Xi]$. -/
theorem waveDerivProfile_of_mem_Icc {ν κ S Ξ BMinus BPlus X : ℝ} (hX : X ∈ Set.Icc (-Ξ) Ξ) :
    waveDerivProfile ν κ S Ξ BMinus BPlus X =
      BMinus * Real.exp (muMinus ν κ S * X) + BPlus * Real.exp (muPlus ν κ S * X) := by
  rw [waveDerivProfile_def, waveDerivAnsatz_def]
  split_ifs with h1 h2; · exact absurd hX.1 h1.not_ge
  · rfl
  · exact absurd hX.2 h2

private lemma waveDerivProfile_of_lt {ν κ S Ξ BMinus BPlus X : ℝ} (hΞ : 0 ≤ Ξ) (hX : Ξ < X) :
    waveDerivProfile ν κ S Ξ BMinus BPlus X =
      coeffCMinus ν κ S Ξ BMinus BPlus * Real.exp (lambdaMinus ν S * X) +
        coeffCPlus ν κ S Ξ BMinus BPlus * Real.exp (lambdaPlus ν S * X) := by
  rw [waveDerivProfile_def, waveDerivAnsatz_def]; split_ifs with h1 h2 <;> [linarith; linarith; rfl]

/-- Evaluation of `waveDerivProfile` on $I_- = (-\infty, -\Xi]$. -/
theorem waveDerivProfile_of_le_neg {ν κ S Ξ BMinus BPlus X : ℝ}
    (hν : 0 < ν) (hS : 0 < S) (hΞ : 0 ≤ Ξ) (hX : X ≤ -Ξ) :
    waveDerivProfile ν κ S Ξ BMinus BPlus X =
      coeffAMinus ν κ S Ξ BMinus BPlus * Real.exp (lambdaMinus ν S * X) +
        coeffAPlus ν κ S Ξ BMinus BPlus * Real.exp (lambdaPlus ν S * X) :=
  hX.lt_or_eq.elim waveDerivProfile_of_lt_neg fun h ↦ by
    subst h; rw [waveDerivProfile_of_mem_Icc ⟨le_rfl, by linarith⟩, (coeffA_eval_neg_Xi hν hS).symm]

/-- Evaluation of `waveDerivProfile` on $I_+ = [\Xi, +\infty)$. -/
theorem waveDerivProfile_of_le {ν κ S Ξ BMinus BPlus X : ℝ}
    (hν : 0 < ν) (hS : 0 < S) (hΞ : 0 ≤ Ξ) (hX : Ξ ≤ X) :
    waveDerivProfile ν κ S Ξ BMinus BPlus X =
      coeffCMinus ν κ S Ξ BMinus BPlus * Real.exp (lambdaMinus ν S * X) +
        coeffCPlus ν κ S Ξ BMinus BPlus * Real.exp (lambdaPlus ν S * X) :=
  hX.eq_or_lt.elim (fun h ↦ by
    subst h; rw [waveDerivProfile_of_mem_Icc ⟨by linarith, le_rfl⟩,
      (coeffC_eval_pos_Xi hν hS).symm]) (waveDerivProfile_of_lt hΞ)

private lemma cont_exp_comb (c₁ c₂ r₁ r₂ : ℝ) :
    Continuous (fun X : ℝ ↦ c₁ * Real.exp (r₁ * X) + c₂ * Real.exp (r₂ * X)) :=
  (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))

/-- For $\nu > 0$, $S > 0$, and $\Xi \ge 0$, `waveDerivProfile` is globally continuous on
$\mathbb{R}$. -/
theorem continuous_waveDerivProfile {ν κ S Ξ BMinus BPlus : ℝ}
    (hν : 0 < ν) (hS : 0 < S) (hΞ : 0 ≤ Ξ) :
    Continuous (waveDerivProfile ν κ S Ξ BMinus BPlus) := by
  have hcA : ContinuousOn (waveDerivProfile ν κ S Ξ BMinus BPlus) (intervalMinus Ξ) :=
    (cont_exp_comb _ _ _ _).continuousOn.congr fun X hX ↦ waveDerivProfile_of_le_neg hν hS hΞ hX
  have hcB : ContinuousOn (waveDerivProfile ν κ S Ξ BMinus BPlus) (intervalZero Ξ) :=
    (cont_exp_comb _ _ _ _).continuousOn.congr fun X hX ↦ waveDerivProfile_of_mem_Icc hX
  have hcC : ContinuousOn (waveDerivProfile ν κ S Ξ BMinus BPlus) (intervalPlus Ξ) :=
    (cont_exp_comb _ _ _ _).continuousOn.congr fun X hX ↦ waveDerivProfile_of_le hν hS hΞ hX
  have hcABC := (hcA.union_of_isClosed hcB isClosed_Iic isClosed_Icc).union_of_isClosed hcC
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  rw [intervalMinus_union_intervalZero_union_intervalPlus] at hcABC
  exact continuousOn_univ.mp hcABC

/-- Scalar homogeneity of `waveDerivProfile` in $(B_-, B_+)$. -/
theorem waveDerivProfile_smul (c ν κ S Ξ BMinus BPlus X : ℝ) :
    waveDerivProfile ν κ S Ξ (c * BMinus) (c * BPlus) X =
      c * waveDerivProfile ν κ S Ξ BMinus BPlus X := by
  simp only [waveDerivProfile_def, waveDerivAnsatz_def, coeffAMinus_def, coeffAPlus_def,
    coeffCMinus_def, coeffCPlus_def]; split_ifs <;> ring

/-- **Injectivity of `waveDerivProfile` in $(B_-, B_+)$**: for $\nu > 0$, $\kappa \neq 0$,
$S > 0$, and $\Xi > 0$, two matched profiles that agree on $[-\Xi, \Xi]$ have identical spinodal
amplitudes. -/
theorem waveDerivProfile_injective {ν κ S Ξ b₁ b₂ b₁' b₂' : ℝ}
    (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) (hΞ : 0 < Ξ)
    (h : ∀ X ∈ Set.Icc (-Ξ) Ξ,
      waveDerivProfile ν κ S Ξ b₁ b₂ X = waveDerivProfile ν κ S Ξ b₁' b₂' X) :
    b₁ = b₁' ∧ b₂ = b₂' := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-Ξ) Ξ := ⟨by linarith, by linarith⟩
  have hΞ_mem : Ξ ∈ Set.Icc (-Ξ) Ξ := ⟨by linarith, le_rfl⟩
  have h0 := h 0 h0_mem; have hΞ_eq := h Ξ hΞ_mem
  rw [waveDerivProfile_of_mem_Icc h0_mem, waveDerivProfile_of_mem_Icc h0_mem] at h0
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  rw [waveDerivProfile_of_mem_Icc hΞ_mem, waveDerivProfile_of_mem_Icc hΞ_mem] at hΞ_eq
  have hexp_ne : Real.exp (muMinus ν κ S * Ξ) - Real.exp (muPlus ν κ S * Ξ) ≠ 0 :=
    sub_ne_zero.mpr
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (muMinus_lt_muPlus hν hκ hS) hΞ)).ne
  have hfac : (b₁ - b₁') * (Real.exp (muMinus ν κ S * Ξ) - Real.exp (muPlus ν κ S * Ξ)) = 0 := by
    linear_combination hΞ_eq - Real.exp (muPlus ν κ S * Ξ) * h0
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hexp_ne),
    by linarith [sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hexp_ne)]⟩

section DerivativesAndClassificationHelpers

private lemma hasDerivAt_exp_const_mul (r X : ℝ) :
    HasDerivAt (fun Y ↦ Real.exp (r * Y)) (r * Real.exp (r * X)) X :=
  (((hasDerivAt_id' X).const_mul r).exp).congr_deriv (by ring)

private lemma hasDerivAt_exp_comb (c₁ c₂ r₁ r₂ X : ℝ) :
    HasDerivAt (fun Y ↦ c₁ * Real.exp (r₁ * Y) + c₂ * Real.exp (r₂ * Y))
      (r₁ * c₁ * Real.exp (r₁ * X) + r₂ * c₂ * Real.exp (r₂ * X)) X :=
  (((hasDerivAt_exp_const_mul r₁ X).const_mul c₁).fun_add
    ((hasDerivAt_exp_const_mul r₂ X).const_mul c₂)).congr_deriv (by ring)

private noncomputable def ibpBoundary (ν S m c₁ c₂ r₁ r₂ : ℝ) (φ : ℝ → ℝ) (X : ℝ) : ℝ :=
  -ν ^ 2 * S * ((c₁ * Real.exp (r₁ * X) + c₂ * Real.exp (r₂ * X)) * deriv φ X -
      (r₁ * c₁ * Real.exp (r₁ * X) + r₂ * c₂ * Real.exp (r₂ * X)) * φ X) +
    m * (c₁ * Real.exp (r₁ * X) + c₂ * Real.exp (r₂ * X)) * φ X

private lemma interval_ibp_exp_comb (ν S m c₁ c₂ r₁ r₂ : ℝ)
    (hr₁ : ν ^ 2 * S * r₁ ^ 2 + m * r₁ - S = 0) (hr₂ : ν ^ 2 * S * r₂ ^ 2 + m * r₂ - S = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (a b : ℝ) :
    ∫ X in a..b, ((c₁ * Real.exp (r₁ * X) + c₂ * Real.exp (r₂ * X)) *
          (S * φ X - ν ^ 2 * S * deriv (deriv φ) X) +
        m * (c₁ * Real.exp (r₁ * X) + c₂ * Real.exp (r₂ * X)) * deriv φ X) =
      ibpBoundary ν S m c₁ c₂ r₁ r₂ φ b - ibpBoundary ν S m c₁ c₂ r₁ r₂ φ a := by
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hhd : ∀ X ∈ Set.uIcc a b, HasDerivAt (ibpBoundary ν S m c₁ c₂ r₁ r₂ φ)
      ((c₁ * Real.exp (r₁ * X) + c₂ * Real.exp (r₂ * X)) *
          (S * φ X - ν ^ 2 * S * deriv (deriv φ) X) +
        m * (c₁ * Real.exp (r₁ * X) + c₂ * Real.exp (r₂ * X)) * deriv φ X) X := fun X _ ↦ by
    have hW := hasDerivAt_exp_comb c₁ c₂ r₁ r₂ X
    have hW' : HasDerivAt (fun Y ↦ r₁ * c₁ * Real.exp (r₁ * Y) + r₂ * c₂ * Real.exp (r₂ * Y))
        (r₁ ^ 2 * c₁ * Real.exp (r₁ * X) + r₂ ^ 2 * c₂ * Real.exp (r₂ * X)) X :=
      (hasDerivAt_exp_comb (r₁ * c₁) (r₂ * c₂) r₁ r₂ X).congr_deriv (by ring)
    have hφ1 := (hφ.differentiable (by simp) X).hasDerivAt
    have hφ2 := (hφ'.differentiable (by simp) X).hasDerivAt
    exact ((((hW.fun_mul hφ2).fun_sub (hW'.fun_mul hφ1)).const_mul (-ν ^ 2 * S)).fun_add
      ((hW.const_mul m).fun_mul hφ1)).congr_deriv (by
        linear_combination c₁ * Real.exp (r₁ * X) * φ X * hr₁ + c₂ * Real.exp (r₂ * X) * φ X * hr₂)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (Continuous.intervalIntegrable ?_ a b)
  exact ((cont_exp_comb c₁ c₂ r₁ r₂).mul ((continuous_const.mul hφ.continuous).sub
    (continuous_const.mul (hφ'.continuous_deriv (by simp))))).add
    ((continuous_const.mul (cont_exp_comb c₁ c₂ r₁ r₂)).mul (hφ.continuous_deriv (by simp)))

private lemma exists_exp_comb_on_open_of_ode {r₁ r₂ x₀ : ℝ} {s : Set ℝ} {y : ℝ → ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s) (hx₀ : x₀ ∈ s) (hr : r₁ ≠ r₂)
    (hy₁ : ∀ t ∈ s, HasDerivAt y (deriv y t) t)
    (hy₂ : ∀ t ∈ s, HasDerivAt (deriv y) ((r₁ + r₂) * deriv y t - r₁ * r₂ * y t) t) :
    ∃ c₁ c₂ : ℝ, ∀ t ∈ s, y t = c₁ * Real.exp (r₁ * t) + c₂ * Real.exp (r₂ * t) := by
  have is_const_on : ∀ {g : ℝ → ℝ}, (∀ t ∈ s, HasDerivAt g 0 t) → ∀ t ∈ s, g t = g x₀ :=
    fun {g} hg t ht ↦ hs_open.is_const_of_deriv_eq_zero hs_conn
      (fun u hu ↦ (hg u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hg u hu).deriv) ht hx₀
  let z : ℝ → ℝ := fun t ↦ deriv y t - r₁ * y t
  have hz_hd : ∀ t ∈ s, HasDerivAt z (r₂ * z t) t := fun t ht ↦
    ((hy₂ t ht).fun_sub ((hy₁ t ht).const_mul r₁)).congr_deriv (by dsimp only [z]; ring)
  have hzt : ∀ t ∈ s, z t = z x₀ * Real.exp (r₂ * (t - x₀)) := fun t ht ↦ by
    have hz0 := is_const_on (g := fun τ ↦ Real.exp (-r₂ * τ) * z τ) (fun u hu ↦
      ((hasDerivAt_exp_const_mul (-r₂) u).fun_mul (hz_hd u hu)).congr_deriv (by ring)) t ht
    rw [show z t = Real.exp (r₂ * t) * (Real.exp (-r₂ * t) * z t) by
          rw [← mul_assoc, ← Real.exp_add, show r₂ * t + -r₂ * t = 0 by ring, Real.exp_zero,
            one_mul],
      hz0, show Real.exp (r₂ * t) * (Real.exp (-r₂ * x₀) * z x₀) =
        z x₀ * (Real.exp (r₂ * t) * Real.exp (-r₂ * x₀)) by ring,
      ← Real.exp_add, show r₂ * t + -r₂ * x₀ = r₂ * (t - x₀) by ring]
  have hd : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.symm
  let c₂ : ℝ := (z x₀ * Real.exp (-r₂ * x₀)) / (r₂ - r₁)
  let w : ℝ → ℝ := fun t ↦ Real.exp (-r₁ * t) * y t - c₂ * Real.exp ((r₂ - r₁) * t)
  have hw : ∀ t ∈ s, w t = w x₀ := is_const_on fun u hu ↦ by
    have h1 : HasDerivAt (fun τ ↦ Real.exp (-r₁ * τ) * y τ) (Real.exp (-r₁ * u) * z u) u :=
      ((hasDerivAt_exp_const_mul (-r₁) u).fun_mul (hy₁ u hu)).congr_deriv (by dsimp only [z]; ring)
    refine (h1.fun_sub ((hasDerivAt_exp_const_mul (r₂ - r₁) u).const_mul c₂)).congr_deriv ?_
    rw [hzt u hu, mul_left_comm, ← Real.exp_add,
      show -r₁ * u + r₂ * (u - x₀) = -r₂ * x₀ + (r₂ - r₁) * u by ring,
      Real.exp_add, ← mul_assoc]; dsimp only [c₂]; field_simp; ring
  refine ⟨w x₀, c₂, fun t ht ↦ ?_⟩
  have hy_eq : Real.exp (-r₁ * t) * y t = w x₀ + c₂ * Real.exp ((r₂ - r₁) * t) := by
    have hwt := hw t ht; dsimp only [w] at hwt; linarith
  rw [show y t = Real.exp (r₁ * t) * (Real.exp (-r₁ * t) * y t) by
        rw [← mul_assoc, ← Real.exp_add, show r₁ * t + -r₁ * t = 0 by ring, Real.exp_zero, one_mul],
    hy_eq, mul_add, mul_comm (Real.exp (r₁ * t)) (w x₀), mul_left_comm, ← Real.exp_add,
    show r₁ * t + (r₂ - r₁) * t = r₂ * t by ring]

private lemma solve_outer_vandermonde {ν S x₀ a₁ a₂ v₀ d₀ : ℝ} (hν : 0 < ν) (hS : 0 < S)
    (hval : a₁ * Real.exp (lambdaMinus ν S * x₀) + a₂ * Real.exp (lambdaPlus ν S * x₀) = v₀)
    (hder : lambdaMinus ν S * a₁ * Real.exp (lambdaMinus ν S * x₀) +
        lambdaPlus ν S * a₂ * Real.exp (lambdaPlus ν S * x₀) = d₀) :
    a₁ = (d₀ - lambdaPlus ν S * v₀) *
        (Real.exp (-lambdaMinus ν S * x₀) / (lambdaMinus ν S - lambdaPlus ν S)) ∧
      a₂ = (d₀ - lambdaMinus ν S * v₀) *
        (Real.exp (-lambdaPlus ν S * x₀) / (lambdaPlus ν S - lambdaMinus ν S)) := by
  have hlt := lambdaMinus_lt_lambdaPlus hν hS
  have hd1 : lambdaMinus ν S - lambdaPlus ν S ≠ 0 := sub_ne_zero.mpr hlt.ne
  have hd2 : lambdaPlus ν S - lambdaMinus ν S ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have he1 : Real.exp (lambdaMinus ν S * x₀) ≠ 0 := Real.exp_ne_zero _
  have he2 : Real.exp (lambdaPlus ν S * x₀) ≠ 0 := Real.exp_ne_zero _
  rw [show -lambdaMinus ν S * x₀ = -(lambdaMinus ν S * x₀) by ring, Real.exp_neg,
    show -lambdaPlus ν S * x₀ = -(lambdaPlus ν S * x₀) by ring, Real.exp_neg]
  exact ⟨by field_simp; linear_combination hder - lambdaPlus ν S * hval,
    by field_simp; linear_combination hder - lambdaMinus ν S * hval⟩

private lemma derivWithin_eq_exp_comb {V : ℝ → ℝ} {s : Set ℝ} {d c₁ c₂ r₁ r₂ x₀ : ℝ}
    (hd : HasDerivWithinAt V d s x₀) (hs : UniqueDiffWithinAt ℝ s x₀)
    (hev : V =ᶠ[𝓝[s] x₀] fun X ↦ c₁ * Real.exp (r₁ * X) + c₂ * Real.exp (r₂ * X))
    (hx₀ : V x₀ = c₁ * Real.exp (r₁ * x₀) + c₂ * Real.exp (r₂ * x₀)) :
    d = r₁ * c₁ * Real.exp (r₁ * x₀) + r₂ * c₂ * Real.exp (r₂ * x₀) :=
  (hd.derivWithin hs).symm.trans <|
    (((hasDerivAt_exp_comb c₁ c₂ r₁ r₂ x₀).hasDerivWithinAt).congr_of_eventuallyEq hev
      hx₀).derivWithin hs

end DerivativesAndClassificationHelpers

/-- Every matched exponential profile `waveDerivProfile ν κ S Ξ BMinus BPlus` is a continuous
distributional solution of `\label{TWODE2}` for $\nu > 0$, $\kappa \neq 0$, $S > 0$, and
$\Xi > 0$. -/
theorem isTravelingWaveDerivSol_waveDerivProfile {ν κ S Ξ : ℝ}
    (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) (hΞ : 0 < Ξ) (BMinus BPlus : ℝ) :
    IsTravelingWaveDerivSol ν κ S Ξ (waveDerivProfile ν κ S Ξ BMinus BPlus) := by
  set V := waveDerivProfile ν κ S Ξ BMinus BPlus
  have hV_c : Continuous V := continuous_waveDerivProfile hν hS hΞ.le
  refine ⟨hV_c, fun φ hφ hφ_cs ↦ ?_⟩
  obtain ⟨R, hΞR, _, hsupp⟩ := exists_radius_tsupport_subset hφ_cs Ξ
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  let F : ℝ → ℝ := fun X ↦ V X * (S * φ X - ν ^ 2 * S * deriv (deriv φ) X) +
    (1 - sgnKappaDerivCoeff κ Ξ X) * V X * deriv φ X
  have hint1 : Integrable (fun X ↦ V X * (S * φ X - ν ^ 2 * S * deriv (deriv φ) X)) volume :=
    int_mul_cs hV_c.locallyIntegrable
      ((continuous_const.mul hφ.continuous).sub (continuous_const.mul (hφ'.continuous_deriv
        (by simp))))
      ((hφ_cs.mul_left (f := fun _ ↦ S)).sub (hφ_cs.deriv.deriv.mul_left (f := fun _ ↦ ν ^ 2 * S)))
  have hint2 : Integrable (fun X ↦ (1 - sgnKappaDerivCoeff κ Ξ X) * V X * deriv φ X) volume :=
    int_mul_cs (locallyIntegrable_one_sub_sgnKappa_mul κ Ξ hV_c.locallyIntegrable)
      (hφ.continuous_deriv (by simp)) hφ_cs.deriv
  suffices hF_zero : ∫ X, F X ∂volume = 0 by
    have hadd := integral_add hint1 hint2; dsimp only [F] at hadd hF_zero; linarith
  have hF_compl : ∀ X ∉ Set.Ioc (-R) R, F X = 0 := fun X hX ↦ by
    have hX' : X ∉ Set.Ioo (-R) R := fun h ↦ hX (Ioo_subset_Ioc_self h)
    simp [F, eq_zero_of_notMem_Ioo hsupp hX',
      eq_zero_of_notMem_Ioo ((tsupport_deriv_subset (f := φ)).trans hsupp) hX',
      eq_zero_of_notMem_Ioo ((tsupport_deriv_subset (f := deriv φ)).trans
        ((tsupport_deriv_subset (f := φ)).trans hsupp)) hX']
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF_compl,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hF_loc : LocallyIntegrable F volume := hint1.locallyIntegrable.add hint2.locallyIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (ii_of_loc hF_loc (-R) (-Ξ)) (ii_of_loc hF_loc (-Ξ) R),
    ← intervalIntegral.integral_add_adjacent_intervals
      (ii_of_loc hF_loc (-Ξ) Ξ) (ii_of_loc hF_loc Ξ R)]
  have hI_M := (intervalIntegral.integral_congr_ae (f := F) (by
    filter_upwards [Measure.ae_ne volume (-Ξ)] with X hXne hXmem
    rw [Set.uIoc_of_le (by linarith : -R ≤ -Ξ)] at hXmem
    have hlt := lt_of_le_of_ne hXmem.2 hXne
    simp only [F, V, waveDerivProfile_of_lt_neg hlt, sgnKappaDerivCoeff_of_lt_neg hlt]
    ring)).trans (interval_ibp_exp_comb ν S 1 (coeffAMinus ν κ S Ξ BMinus BPlus)
      (coeffAPlus ν κ S Ξ BMinus BPlus) (lambdaMinus ν S) (lambdaPlus ν S)
      (by simpa using lambdaMinus_char_eq hν hS)
      (by simpa using lambdaPlus_char_eq hν hS) hφ (-R) (-Ξ))
  have hI_0 := (intervalIntegral.integral_congr (f := F) (fun X hXmem ↦ by
    rw [Set.uIcc_of_le (by linarith : -Ξ ≤ Ξ)] at hXmem
    simp only [F, V, waveDerivProfile_of_mem_Icc hXmem, sgnKappaDerivCoeff_of_mem_Icc hXmem,
      show 1 - 1 / κ = -((1 - κ) / κ) by field_simp; ring])).trans
      (interval_ibp_exp_comb ν S (-((1 - κ) / κ)) BMinus BPlus (muMinus ν κ S) (muPlus ν κ S)
        (by linear_combination muMinus_char_eq hν hκ hS)
        (by linear_combination muPlus_char_eq hν hκ hS) hφ (-Ξ) Ξ)
  have hI_P := (intervalIntegral.integral_congr_ae (f := F) (by
    filter_upwards [Measure.ae_ne volume Ξ] with X _ hXmem
    rw [Set.uIoc_of_le (by linarith : Ξ ≤ R)] at hXmem
    simp only [F, V, waveDerivProfile_of_lt hΞ.le hXmem.1, sgnKappaDerivCoeff_of_lt hXmem.1]
    ring)).trans (interval_ibp_exp_comb ν S 1 (coeffCMinus ν κ S Ξ BMinus BPlus)
      (coeffCPlus ν κ S Ξ BMinus BPlus) (lambdaMinus ν S) (lambdaPlus ν S)
      (by simpa using lambdaMinus_char_eq hν hS)
      (by simpa using lambdaPlus_char_eq hν hS) hφ Ξ R)
  rw [hI_M, hI_0, hI_P]
  simp only [ibpBoundary, eq_zero_of_notMem_Ioo hsupp (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R),
    eq_zero_of_notMem_Ioo hsupp (by simp : R ∉ Set.Ioo (-R) R),
    eq_zero_of_notMem_Ioo ((tsupport_deriv_subset (f := φ)).trans hsupp)
      (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R),
    eq_zero_of_notMem_Ioo ((tsupport_deriv_subset (f := φ)).trans hsupp)
      (by simp : R ∉ Set.Ioo (-R) R),
    coeffA_eval_neg_Xi hν hS, coeffC_eval_pos_Xi hν hS,
    coeffA_deriv_eval_neg_Xi hν hS, coeffC_deriv_eval_pos_Xi hν hS]
  have hν0 : ν ≠ 0 := hν.ne'; have hS0 : S ≠ 0 := hS.ne'
  field_simp; ring

/-- **Exact Bidirectional Traveling-Wave Derivative ODE Classification**: for $\nu > 0$,
$\kappa \neq 0$, $S > 0$, and $\Xi > 0$, a function $V : \mathbb{R} \to \mathbb{R}$ is a continuous
distributional solution of `\label{TWODE2}` if and only if $V$ equals `waveDerivProfile` for some
spinodal amplitudes $B_-, B_+ \in \mathbb{R}$. -/
theorem isTravelingWaveDerivSol_iff_exists_waveDerivProfile
    {ν κ S Ξ : ℝ} (hν : 0 < ν) (hκ : κ ≠ 0) (hS : 0 < S) (hΞ : 0 < Ξ) (V : ℝ → ℝ) :
    IsTravelingWaveDerivSol ν κ S Ξ V ↔
      ∃ BMinus BPlus : ℝ, V = waveDerivProfile ν κ S Ξ BMinus BPlus := by
  refine ⟨fun hV ↦ ?_, fun ⟨BMinus, BPlus, hV⟩ ↦ hV ▸
    isTravelingWaveDerivSol_waveDerivProfile hν hκ hS hΞ BMinus BPlus⟩
  have hν_ne : ν ≠ 0 := hν.ne'; have hS_ne : S ≠ 0 := hS.ne'
  have h_piece : ∀ {U : Set ℝ} {x₀ c₀ r₁ r₂ : ℝ}, IsOpen U → IsPreconnected U → x₀ ∈ U → r₁ ≠ r₂ →
      r₂ + r₁ = -(1 - c₀) / (ν ^ 2 * S) → r₂ * r₁ = -1 / ν ^ 2 →
      (∀ Y ∈ U, sgnKappaDerivCoeff κ Ξ Y = c₀) →
      ∃ c₁ c₂ : ℝ, Set.EqOn V (fun X ↦ c₁ * Real.exp (r₁ * X) + c₂ * Real.exp (r₂ * X))
        (closure U) := fun {U x₀ c₀ r₁ r₂} hUo hUc hx₀ hr hsum hmul hc0 ↦ by
    have h_op := (hV.hasDerivAt_and_second_on_open hν hS hUo hc0).2.1
    obtain ⟨c₁, c₂, hU_eq⟩ := exists_exp_comb_on_open_of_ode hUo hUc hx₀ hr
      (fun t ht ↦ (h_op t ht).1) fun t ht ↦ (h_op t ht).2.congr_deriv <| by
        rw [add_comm r₁, mul_comm r₁, hsum, hmul]; field_simp; ring
    exact ⟨c₁, c₂, (show Set.EqOn V _ U from hU_eq).closure hV.1 (cont_exp_comb _ _ _ _)⟩
  obtain ⟨BMinus, BPlus, hB_Icc⟩ := h_piece isOpen_Ioo isPreconnected_Ioo (x₀ := 0)
    (⟨by linarith, hΞ⟩ : (0 : ℝ) ∈ Set.Ioo (-Ξ) Ξ) (muMinus_lt_muPlus hν hκ hS).ne
    (by rw [muPlus_add_muMinus hν hκ hS]; field_simp; ring) (muPlus_mul_muMinus hν hκ hS)
    fun _ hY ↦ sgnKappaDerivCoeff_of_mem_Icc (Ioo_subset_Icc_self hY)
  rw [closure_Ioo (by linarith : (-Ξ : ℝ) ≠ Ξ)] at hB_Icc
  let W₀ : ℝ → ℝ := fun X ↦ BMinus * Real.exp (muMinus ν κ S * X) +
    BPlus * Real.exp (muPlus ν κ S * X)
  have hB_Icc' : Set.EqOn V W₀ (Set.Icc (-Ξ) Ξ) := hB_Icc
  obtain ⟨AMinus, APlus, hA_Iic⟩ := h_piece isOpen_Iio isPreconnected_Iio (x₀ := -Ξ - 1)
    (Set.mem_Iio.mpr (by linarith)) (lambdaMinus_lt_lambdaPlus hν hS).ne
    (by rw [lambdaPlus_add_lambdaMinus hν hS]; ring) (lambdaPlus_mul_lambdaMinus hν hS)
    fun _ ↦ sgnKappaDerivCoeff_of_lt_neg
  rw [closure_Iio] at hA_Iic
  obtain ⟨CMinus, CPlus, hC_Ici⟩ := h_piece isOpen_Ioi isPreconnected_Ioi (x₀ := Ξ + 1)
    (Set.mem_Ioi.mpr (by linarith)) (lambdaMinus_lt_lambdaPlus hν hS).ne
    (by rw [lambdaPlus_add_lambdaMinus hν hS]; ring) (lambdaPlus_mul_lambdaMinus hν hS)
    fun _ ↦ sgnKappaDerivCoeff_of_lt
  rw [closure_Ioi] at hC_Ici
  obtain ⟨_, ⟨dML, dMR, hdML, hdMR, hjM⟩, ⟨dPL, dPR, hdPL, hdPR, hjP⟩⟩ :=
    hV.satisfiesMatchingJumpConditions hν hS hΞ
  have hdML_eq := derivWithin_eq_exp_comb hdML (uniqueDiffWithinAt_Iic (-Ξ))
    (Eventually.mono self_mem_nhdsWithin fun _ hX ↦ hA_Iic hX) (hA_Iic le_rfl)
  have hdMR_eq := derivWithin_eq_exp_comb hdMR (uniqueDiffWithinAt_Ici (-Ξ))
    (by filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iic_mem_nhds (by linarith : -Ξ < Ξ))] with _ h1 h2
        exact hB_Icc' ⟨h1, h2⟩) (hB_Icc' ⟨le_rfl, by linarith⟩)
  have hdPL_eq := derivWithin_eq_exp_comb hdPL (uniqueDiffWithinAt_Iic Ξ)
    (by filter_upwards [nhdsWithin_le_nhds (Ici_mem_nhds (by linarith : -Ξ < Ξ)),
          self_mem_nhdsWithin] with _ h1 h2
        exact hB_Icc' ⟨h1, h2⟩) (hB_Icc' ⟨by linarith, le_rfl⟩)
  have hdPR_eq := derivWithin_eq_exp_comb hdPR (uniqueDiffWithinAt_Ici Ξ)
    (Eventually.mono self_mem_nhdsWithin fun _ hX ↦ hC_Ici hX) (hC_Ici le_rfl)
  have hA_sys := solve_outer_vandermonde hν hS
    ((hA_Iic le_rfl).symm.trans (hB_Icc' ⟨le_rfl, by linarith⟩))
    (by rw [← hdML_eq, hjM, hdMR_eq, hB_Icc' ⟨le_rfl, by linarith⟩])
  have hC_sys := solve_outer_vandermonde hν hS
    ((hC_Ici le_rfl).symm.trans (hB_Icc' ⟨by linarith, le_rfl⟩))
    (by rw [← hdPR_eq, hjP, hdPL_eq, hB_Icc' ⟨by linarith, le_rfl⟩])
  have hAM_eq : AMinus = coeffAMinus ν κ S Ξ BMinus BPlus := by
    rw [hA_sys.1, coeffAMinus_def, tauPM_def, tauPP_def]; dsimp only [W₀]
    rw [show -lambdaMinus ν S * (-Ξ) = lambdaMinus ν S * Ξ by ring,
      show muMinus ν κ S * (-Ξ) = -muMinus ν κ S * Ξ by ring,
      show muPlus ν κ S * (-Ξ) = -muPlus ν κ S * Ξ by ring]; ring
  have hAP_eq : APlus = coeffAPlus ν κ S Ξ BMinus BPlus := by
    rw [hA_sys.2, coeffAPlus_def, tauMM_def, tauMP_def]; dsimp only [W₀]
    rw [show -lambdaPlus ν S * (-Ξ) = lambdaPlus ν S * Ξ by ring,
      show muMinus ν κ S * (-Ξ) = -muMinus ν κ S * Ξ by ring,
      show muPlus ν κ S * (-Ξ) = -muPlus ν κ S * Ξ by ring]; ring
  have hCM_eq : CMinus = coeffCMinus ν κ S Ξ BMinus BPlus := by
    rw [hC_sys.1, coeffCMinus_def, tauPM_def, tauPP_def]; dsimp only [W₀]; ring
  have hCP_eq : CPlus = coeffCPlus ν κ S Ξ BMinus BPlus := by
    rw [hC_sys.2, coeffCPlus_def, tauMM_def, tauMP_def]; dsimp only [W₀]; ring
  refine ⟨BMinus, BPlus, funext fun X ↦ ?_⟩
  by_cases h1 : X < -Ξ
  · rw [hA_Iic h1.le, waveDerivProfile_of_lt_neg h1, hAM_eq, hAP_eq]
  · by_cases h2 : X ≤ Ξ
    · rw [hB_Icc' ⟨not_lt.mp h1, h2⟩, waveDerivProfile_of_mem_Icc ⟨not_lt.mp h1, h2⟩]
    · rw [hC_Ici (not_le.mp h2).le, waveDerivProfile_of_lt hΞ.le (not_le.mp h2), hCM_eq, hCP_eq]

end Papers.arxiv_2311_11573
