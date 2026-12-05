module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anani Kwassi, "Analytical approximations in
   short times of exact operational solutions to reaction diffusion problems on bounded
   intervals", arXiv:2305.12911, https://arxiv.org/abs/2305.12911. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12911.UnboundedDomains

import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Luikov Chapter 8.1 Constant-Data Specialization

Formalization under standard Lean axioms of the Luikov Chapter 8.1 constant-data specialization
in Section 6.2 of Kwassi Anani (2023):

* `luikovRemainder`: closed-form Laplace remainder $R(x, p)$ for $b = 0$, $\varphi \equiv t_0$,
  $f \equiv w / (c \gamma)$.
* `realLaplaceTransform_semiInfRemainder_const`: exact evaluation of the unilateral real Laplace
  transform of `semiInfRemainder` into `luikovRemainder`.
* `luikovBoundaryFlux`, `semiInfLaplaceSol_at_zero_iff_flux`: boundary flux relation at $x = 0$.
* `luikovLaplaceSol`, `semiInfLaplaceSol_luikov_eq`, `luikovLaplaceSol_sqrt_diffusivity`:
  reduction of `semiInfLaplaceSol` to Luikov's solution (8.1.11) under $a \mapsto \sqrt{a}$.
* `luikovLaplaceSol_zero_x`, `luikovLaplaceSol_ode`: direct verification of the Dirichlet trace
  $U(0, p) = t_a / p$ and the Laplace ODE $-a^2 U_{xx} + p U = w / (p c \gamma) + t_0$.

## Source correspondence

* Compiled `template.tex`, Section 6 (`\label{sec:6}`,
  Luikov Chapter 8.1 constant-data comparison and eq. 8.1.11), `arXiv:2305.12911`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_12911

open Filter MeasureTheory

/-- Closed-form Laplace remainder $R(x, p)$ for the Luikov Chapter 8.1 constant-data semi-infinite
problem ($b = 0$, $\varphi \equiv t_0$, $f \equiv w / (c \gamma)$):
`R(x, p) = t₀ / p + w / (p² c γ) - (t₀ / (2 p)) exp(-x √p / a)
- (w / (2 p² c γ)) exp(-x √p / a)`. -/
def luikovRemainder (a t₀ w c γ x p : ℝ) : ℝ :=
  t₀ / p + w / (p ^ 2 * c * γ) -
    (t₀ / (2 * p)) * Real.exp (-x * Real.sqrt p / a) -
    (w / (2 * p ^ 2 * c * γ)) * Real.exp (-x * Real.sqrt p / a)

/-- Unfolding lemma for `luikovRemainder`. -/
theorem luikovRemainder_def (a t₀ w c γ x p : ℝ) :
    luikovRemainder a t₀ w c γ x p =
      t₀ / p + w / (p ^ 2 * c * γ) -
        (t₀ / (2 * p)) * Real.exp (-x * Real.sqrt p / a) -
        (w / (2 * p ^ 2 * c * γ)) * Real.exp (-x * Real.sqrt p / a) :=
  rfl

/-- Boundary flux $U_x(0, p) = (2 \sqrt{p} / a) R(0, p) - t_a / (a \sqrt{p})$ for the Luikov
Chapter 8.1 problem. -/
def luikovBoundaryFlux (a t₀ tₐ w c γ p : ℝ) : ℝ :=
  (2 * Real.sqrt p / a) * luikovRemainder a t₀ w c γ 0 p - tₐ / (a * Real.sqrt p)

/-- Unfolding lemma for `luikovBoundaryFlux`. -/
theorem luikovBoundaryFlux_def (a t₀ tₐ w c γ p : ℝ) :
    luikovBoundaryFlux a t₀ tₐ w c γ p =
      (2 * Real.sqrt p / a) * luikovRemainder a t₀ w c γ 0 p - tₐ / (a * Real.sqrt p) :=
  rfl

/-- Closed-form Laplace-domain solution $U(x, p)$ (Luikov eq. 8.1.11 under $a \mapsto \sqrt{a}$):
`U(x, p) = t₀ / p + w / (p² c γ) + ((tₐ - t₀) / p) exp(-x √p / a) -
(w / (p² c γ)) exp(-x √p / a)`. -/
def luikovLaplaceSol (a t₀ tₐ w c γ x p : ℝ) : ℝ :=
  t₀ / p + w / (p ^ 2 * c * γ) +
    ((tₐ - t₀) / p) * Real.exp (-x * Real.sqrt p / a) -
    (w / (p ^ 2 * c * γ)) * Real.exp (-x * Real.sqrt p / a)

/-- Unfolding lemma for `luikovLaplaceSol`. -/
theorem luikovLaplaceSol_def (a t₀ tₐ w c γ x p : ℝ) :
    luikovLaplaceSol a t₀ tₐ w c γ x p =
      t₀ / p + w / (p ^ 2 * c * γ) +
        ((tₐ - t₀) / p) * Real.exp (-x * Real.sqrt p / a) -
        (w / (p ^ 2 * c * γ)) * Real.exp (-x * Real.sqrt p / a) :=
  rfl

private lemma integral_Ioi_gaussian_halfLine {a x s : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hs : 0 < s) :
    (1 / (2 * a * Real.sqrt (Real.pi * s))) *
        ∫ xi in Set.Ioi (0 : ℝ), Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * s)) =
      1 - (1 / 2 : ℝ) * TauCeti.Real.erfc (x / (2 * a * Real.sqrt s)) := by
  let c : ℝ := 2 * a * Real.sqrt s
  have hc : 0 < c := by positivity
  let z : ℝ := x / c
  have hz : 0 ≤ z := div_nonneg hx hc.le
  let ψ : ℝ → ℝ := fun y ↦ c * y + x
  have hψ_deriv : ∀ y ∈ Set.Ioi (-z), HasDerivWithinAt ψ c (Set.Ioi (-z)) y := fun y _ ↦ by
    simpa only [mul_one] using (((hasDerivAt_id' y).const_mul c).add_const x).hasDerivWithinAt
  have hψ_inj : Set.InjOn ψ (Set.Ioi (-z)) := fun y₁ _ y₂ _ h ↦
    mul_left_cancel₀ hc.ne' (add_right_cancel h)
  have hψ_img : ψ '' Set.Ioi (-z) = Set.Ioi 0 := by
    ext xi
    simp only [Set.mem_image, Set.mem_Ioi, ψ]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hmul : -z * c < y * c := mul_lt_mul_of_pos_right hy hc
      dsimp only [z] at hmul
      rw [neg_mul, div_mul_cancel₀ _ hc.ne'] at hmul
      linarith
    · intro hxi
      refine ⟨(xi - x) / c, ?_, ?_⟩
      · dsimp only [z]
        rw [← neg_div, div_lt_div_iff_of_pos_right hc]
        linarith
      · rw [mul_div_cancel₀ _ hc.ne', sub_add_cancel]
  have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_inj
    (fun xi : ℝ ↦ Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * s)))
  rw [hψ_img] at hch
  have hint_gauss : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2)) (Set.Ioi (-z)) := by
    simpa only [neg_one_mul] using (integrable_exp_neg_mul_sq one_pos).integrableOn
  have hch' : (∫ xi in Set.Ioi (0 : ℝ), Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * s))) =
      c * ∫ y in Set.Ioi (-z), Real.exp (-y ^ 2) := by
    rw [hch, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [smul_eq_mul, abs_of_pos hc]
    congr 2
    dsimp only [ψ, c]
    have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    field_simp [ha.ne', hs.ne']
    have hnum : -(2 * a * Real.sqrt s * y + x - x) ^ 2 =
        -(4 * a ^ 2 * Real.sqrt s ^ 2 * y ^ 2) := by
      ring
    rw [hnum, hsq_s]
    ring
  have hsplit : (∫ y in Set.Ioc (-z) 0, Real.exp (-y ^ 2)) +
      (∫ y in Set.Ioi (0 : ℝ), Real.exp (-y ^ 2)) =
      ∫ y in Set.Ioi (-z), Real.exp (-y ^ 2) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_gauss.mono_set Set.Ioc_subset_Ioi_self)
      (hint_gauss.mono_set (Set.Ioi_subset_Ioi (neg_nonpos.mpr hz))),
      Set.Ioc_union_Ioi_eq_Ioi (neg_nonpos.mpr hz)]
  have hioc : (∫ y in Set.Ioc (-z) 0, Real.exp (-y ^ 2)) =
      (Real.sqrt Real.pi / 2) * TauCeti.Real.erf z := by
    rw [← intervalIntegral.integral_of_le (neg_nonpos.mpr hz)]
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun y : ℝ ↦ Real.exp (-y ^ 2)) (a := -z) (b := 0)
    simp only [neg_zero, neg_neg, neg_sq] at hcomp
    rw [hcomp, TauCeti.Real.erf_def]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi]
  have hioi : (∫ y in Set.Ioi (0 : ℝ), Real.exp (-y ^ 2)) = Real.sqrt Real.pi / 2 := by
    simpa only [neg_one_mul, div_one] using integral_gaussian_Ioi 1
  rw [hch', ← hsplit, hioc, hioi, TauCeti.Real.erfc_def]
  dsimp only [c, z]
  rw [Real.sqrt_mul Real.pi_pos.le s]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hss : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  field_simp [ha.ne', hpi, hss]
  ring

/-- Exact unilateral real Laplace transform evaluation of `semiInfRemainder` for the Luikov
Chapter 8.1 constant data ($b = 0$, $\varphi \equiv t_0$, $f \equiv w / (c \gamma)$) on $x \ge 0$
and $p > 0$, yielding `luikovRemainder a t₀ w c γ x p`. -/
theorem realLaplaceTransform_semiInfRemainder_const {a t₀ w c γ x p : ℝ}
    (ha : 0 < a) (hx : 0 ≤ x) (hp : 0 < p) (hc : c ≠ 0) (hγ : γ ≠ 0) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ semiInfRemainder a 0 (fun _ ↦ t₀) (fun _ _ ↦ w / (c * γ)) x t) p =
      luikovRemainder a t₀ w c γ x p := by
  let q : ℝ := w / (c * γ)
  let g : ℝ → ℝ := fun tau ↦ TauCeti.Real.erfc ((x / a) / (2 * Real.sqrt tau))
  have hrem_eq : ∀ t : ℝ, 0 < t →
      semiInfRemainder a 0 (fun _ ↦ t₀) (fun _ _ ↦ q) x t =
        t₀ * (1 - (1 / 2 : ℝ) * g t) +
          q * (t - (1 / 2 : ℝ) * ∫ tau in (0 : ℝ)..t, g tau) := by
    intro t ht
    rw [semiInfRemainder_def]
    simp only [neg_zero, zero_mul, Real.exp_zero]
    have h1 : (1 / (2 * a * Real.sqrt (Real.pi * t))) *
        ∫ xi in Set.Ioi (0 : ℝ), t₀ * Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t)) =
        t₀ * (1 - (1 / 2 : ℝ) * g t) := by
      rw [integral_const_mul]
      have hg0 := integral_Ioi_gaussian_halfLine ha hx ht
      have harg : x / (2 * a * Real.sqrt t) = (x / a) / (2 * Real.sqrt t) := by ring
      rw [harg] at hg0
      calc (1 / (2 * a * Real.sqrt (Real.pi * t))) *
            (t₀ * ∫ xi in Set.Ioi (0 : ℝ), Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t)))
          = t₀ * ((1 / (2 * a * Real.sqrt (Real.pi * t))) *
              ∫ xi in Set.Ioi (0 : ℝ), Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * t))) := by ring
        _ = t₀ * (1 - (1 / 2 : ℝ) * g t) := by rw [hg0]
    have h2 : (1 / (2 * a * Real.sqrt Real.pi)) *
        ∫ theta in (0 : ℝ)..t, ∫ xi in Set.Ioi (0 : ℝ),
          (1 / Real.sqrt (t - theta)) *
            Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta))) * q =
        q * (t - (1 / 2 : ℝ) * ∫ tau in (0 : ℝ)..t, g tau) := by
      have h_sub : (∫ theta in (0 : ℝ)..t,
          (1 / (2 * a * Real.sqrt Real.pi)) *
            ∫ xi in Set.Ioi (0 : ℝ),
              (1 / Real.sqrt (t - theta)) *
                Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta))) * q) =
          ∫ tau in (0 : ℝ)..t, q * (1 - (1 / 2 : ℝ) * g tau) := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun tau : ℝ ↦ q * (1 - (1 / 2 : ℝ) * g tau)) t (a := 0) (b := t)
        rw [sub_self, sub_zero] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr_ae ?_
        have hne_ae : ∀ᵐ theta : ℝ, theta ≠ t :=
          ae_iff.mpr
            (by simpa only [not_not, Set.ofPred_eq_eq_singleton] using measure_singleton t)
        filter_upwards [hne_ae] with theta hne htheta
        rw [Set.uIoc_of_le ht.le] at htheta
        have hτ : 0 < t - theta := sub_pos.mpr (lt_of_le_of_ne htheta.2 hne)
        have hg_τ := integral_Ioi_gaussian_halfLine ha hx hτ
        have harg : x / (2 * a * Real.sqrt (t - theta)) =
            (x / a) / (2 * Real.sqrt (t - theta)) := by ring
        rw [harg] at hg_τ
        have hpull : (∫ xi in Set.Ioi (0 : ℝ),
            (1 / Real.sqrt (t - theta)) *
              Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta))) * q) =
            (q / Real.sqrt (t - theta)) *
              ∫ xi in Set.Ioi (0 : ℝ), Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta))) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun xi _ ↦ ?_
          ring
        rw [Real.sqrt_mul Real.pi_pos.le (t - theta)] at hg_τ
        rw [hpull]
        have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hst : Real.sqrt (t - theta) ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
        calc (1 / (2 * a * Real.sqrt Real.pi)) * ((q / Real.sqrt (t - theta)) *
              ∫ xi in Set.Ioi (0 : ℝ), Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta))))
            = q * ((1 / (2 * a * (Real.sqrt Real.pi * Real.sqrt (t - theta)))) *
                ∫ xi in Set.Ioi (0 : ℝ),
                  Real.exp (-((xi - x) ^ 2) / (4 * a ^ 2 * (t - theta)))) := by
                field_simp [ha.ne', hpi, hst]
          _ = q * (1 - (1 / 2 : ℝ) * g (t - theta)) := by rw [hg_τ]
      rw [← intervalIntegral.integral_const_mul, h_sub, intervalIntegral.integral_const_mul]
      congr 1
      have hg_ii : IntervalIntegrable g volume 0 t := by
        have hg_meas : AEStronglyMeasurable g volume := by
          have hm : Measurable (fun tau : ℝ ↦ (x / a) / (2 * Real.sqrt tau)) :=
            measurable_const.div (measurable_const.mul measurable_id.sqrt)
          exact (TauCeti.Real.continuous_erfc.measurable.comp hm).aestronglyMeasurable
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
          ((integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
            hg_meas.restrict (Eventually.of_forall fun tau ↦ by
              rw [Real.norm_eq_abs, abs_of_pos (TauCeti.Real.erfc_pos _)]
              exact (TauCeti.Real.erfc_lt_two _).le))
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hg_ii.const_mul (1 / 2 : ℝ)),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
        intervalIntegral.integral_const_mul]
    rw [h1, h2]
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) := by
    have hm : Measurable (fun tau : ℝ ↦ (x / a) / (2 * Real.sqrt tau)) :=
      measurable_const.div (measurable_const.mul measurable_id.sqrt)
    exact (TauCeti.Real.continuous_erfc.measurable.comp hm).aestronglyMeasurable
  have hg_ii : ∀ t ≥ (0 : ℝ), IntervalIntegrable g volume 0 t := fun t ht0 ↦ by
    have hm : Measurable (fun tau : ℝ ↦ (x / a) / (2 * Real.sqrt tau)) :=
      measurable_const.div (measurable_const.mul measurable_id.sqrt)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr
      ((integrableOn_const (C := (2 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        (TauCeti.Real.continuous_erfc.measurable.comp hm).aestronglyMeasurable.restrict
        (Eventually.of_forall fun tau ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (TauCeti.Real.erfc_pos _)]
          exact (TauCeti.Real.erfc_lt_two _).le))
  have hg_int : IntegrableOn (fun t ↦ Real.exp (-p * t) * g t) (Set.Ioi 0) :=
    LaplaceTransform.integrableOn_exp_neg_mul_of_bdd_Ioi (C := 2) (σ := 0) hg_meas
      (fun t _ ↦ by
        rw [abs_of_pos (TauCeti.Real.erfc_pos _), zero_mul, Real.exp_zero, mul_one]
        exact (TauCeti.Real.erfc_lt_two _).le) hp
  have hg_lap : LaplaceTransform.realLaplaceTransform g p =
      Real.exp (-x * Real.sqrt p / a) / p := by
    have h0 := LaplaceTransform.realLaplaceTransform_erfc_div_two_sqrt (div_nonneg hx ha.le) hp
    have harg : -(x / a) * Real.sqrt p = -x * Real.sqrt p / a := by ring
    rwa [harg] at h0
  let G : ℝ → ℝ := fun t ↦ ∫ tau in (0 : ℝ)..t, g tau
  obtain ⟨hG_int, hG_lap⟩ := LaplaceTransform.realLaplaceTransform_add_intervalIntegral
    (c₀ := 0) hg_meas hg_ii hg_int hp fun _ _ ↦ (zero_add _).symm
  rw [add_zero, hg_lap, div_div, ← pow_two] at hG_lap
  obtain ⟨hid_int, hid_lap⟩ := LaplaceTransform.realLaplaceTransform_add_intervalIntegral
    (f := fun t : ℝ ↦ t) (g := fun _ : ℝ ↦ (1 : ℝ)) (c₀ := 0)
    aestronglyMeasurable_const (fun _ _ ↦ intervalIntegrable_const)
    ((exp_neg_integrableOn_Ioi 0 hp).congr_fun (fun t _ ↦ (mul_one _).symm) measurableSet_Ioi)
    hp fun t _ ↦ by simp
  rw [add_zero, LaplaceTransform.realLaplaceTransform_one hp, div_eq_mul_inv, ← mul_inv, ← sq,
    ← one_div] at hid_lap
  have h1_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * (1 : ℝ)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hp).congr_fun (fun t _ ↦ (mul_one _).symm) measurableSet_Ioi
  have hhalf_g_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * ((1 / 2 : ℝ) * g t))
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hg_int.const_mul (1 / 2 : ℝ)) (fun t _ ↦ by ring) measurableSet_Ioi
  have hhalf_G_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * ((1 / 2 : ℝ) * G t))
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hG_int.const_mul (1 / 2 : ℝ)) (fun t _ ↦ by ring) measurableSet_Ioi
  have hA_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * (1 - (1 / 2 : ℝ) * g t))
      (Set.Ioi 0) := by
    refine (h1_int.sub hhalf_g_int).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]
    ring
  have hB_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * (t - (1 / 2 : ℝ) * G t))
      (Set.Ioi 0) := by
    refine (hid_int.sub hhalf_G_int).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]
    ring
  have ht0_A_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-p * t) * (t₀ * (1 - (1 / 2 : ℝ) * g t))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hA_int.const_mul t₀) (fun t _ ↦ by ring) measurableSet_Ioi
  have hq_B_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-p * t) * (q * (t - (1 / 2 : ℝ) * G t))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hB_int.const_mul q) (fun t _ ↦ by ring) measurableSet_Ioi
  have hA_lap : LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ 1 - (1 / 2 : ℝ) * g t) p =
      1 / p - (1 / (2 * p)) * Real.exp (-x * Real.sqrt p / a) := by
    rw [show (fun t : ℝ ↦ 1 - (1 / 2 : ℝ) * g t) =
        (fun _ ↦ (1 : ℝ)) - (fun t ↦ (1 / 2 : ℝ) * g t) from rfl,
      LaplaceTransform.realLaplaceTransform_sub h1_int hhalf_g_int,
      LaplaceTransform.realLaplaceTransform_one hp,
      LaplaceTransform.realLaplaceTransform_const_mul, hg_lap]
    ring
  have hB_lap : LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ t - (1 / 2 : ℝ) * G t) p =
      1 / p ^ 2 - (1 / (2 * p ^ 2)) * Real.exp (-x * Real.sqrt p / a) := by
    rw [show (fun t : ℝ ↦ t - (1 / 2 : ℝ) * G t) =
        (fun t : ℝ ↦ t) - (fun t ↦ (1 / 2 : ℝ) * G t) from rfl,
      LaplaceTransform.realLaplaceTransform_sub hid_int hhalf_G_int,
      hid_lap, LaplaceTransform.realLaplaceTransform_const_mul, hG_lap]
    ring
  rw [LaplaceTransform.realLaplaceTransform_congr hrem_eq p,
    show (fun t : ℝ ↦ t₀ * (1 - (1 / 2 : ℝ) * g t) + q * (t - (1 / 2 : ℝ) * G t)) =
      (fun t ↦ t₀ * (1 - (1 / 2 : ℝ) * g t)) + (fun t ↦ q * (t - (1 / 2 : ℝ) * G t)) from rfl,
    LaplaceTransform.realLaplaceTransform_add ht0_A_int hq_B_int,
    LaplaceTransform.realLaplaceTransform_const_mul,
    LaplaceTransform.realLaplaceTransform_const_mul,
    hA_lap, hB_lap, luikovRemainder_def]
  dsimp only [q]
  field_simp [hp.ne', hc, hγ]
  ring

/-- Boundary flux equation at $x = 0$ in Luikov Chapter 8.1:
`semiInfLaplaceSol a 0 (tₐ / p) Ux0 R0 0 p = tₐ / p ↔ Ux0 = (2 √p / a) R0 - tₐ / (a √p)`. -/
theorem semiInfLaplaceSol_at_zero_iff_flux {a tₐ Ux0 R0 p : ℝ}
    (ha : a ≠ 0) (hp : 0 < p) :
    semiInfLaplaceSol a 0 (tₐ / p) Ux0 R0 0 p = tₐ / p ↔
      Ux0 = (2 * Real.sqrt p / a) * R0 - tₐ / (a * Real.sqrt p) := by
  rw [semiInfLaplaceSol_zero_x, zero_add]
  have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsp2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  constructor
  · intro h
    have h1 : a * Ux0 / (2 * Real.sqrt p) = R0 - (1 / 2 : ℝ) * (tₐ / p) := by linarith
    calc Ux0 = (2 * Real.sqrt p / a) * (a * Ux0 / (2 * Real.sqrt p)) := by
          field_simp [ha, hsp]
      _ = (2 * Real.sqrt p / a) * (R0 - (1 / 2 : ℝ) * (tₐ / p)) := by rw [h1]
      _ = (2 * Real.sqrt p / a) * R0 - tₐ / (a * Real.sqrt p) := by
          field_simp [ha, hsp, hp.ne']
          ring_nf
          rw [hsp2]
  · intro h
    rw [h]
    field_simp [ha, hsp]
    ring_nf
    simp only [hsp2]
    ring

/-- Substitution of `luikovBoundaryFlux` and `luikovRemainder` into `semiInfLaplaceSol` yields
`luikovLaplaceSol` (Luikov Chapter 8.1). -/
theorem semiInfLaplaceSol_luikov_eq {a t₀ tₐ w c γ x p : ℝ}
    (ha : a ≠ 0) (hp : 0 < p) :
    semiInfLaplaceSol a 0 (tₐ / p) (luikovBoundaryFlux a t₀ tₐ w c γ p)
        (luikovRemainder a t₀ w c γ x p) x p =
      luikovLaplaceSol a t₀ tₐ w c γ x p := by
  rw [semiInfLaplaceSol_def, luikovBoundaryFlux_def, luikovRemainder_def, luikovRemainder_def,
    luikovLaplaceSol_def]
  simp only [zero_add, neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
  have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsp2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  generalize Real.exp (-x * Real.sqrt p / a) = E
  field_simp [ha, hsp, hp.ne']
  ring_nf
  simp only [hsp2]
  ring

/-- Replacing $a$ by $\sqrt{a}$ in `luikovLaplaceSol` yields Luikov's solution (8.1.11). -/
theorem luikovLaplaceSol_sqrt_diffusivity {a t₀ tₐ w c γ x p : ℝ} (hp : 0 ≤ p) :
    luikovLaplaceSol (Real.sqrt a) t₀ tₐ w c γ x p =
      t₀ / p + w / (p ^ 2 * c * γ) +
        ((tₐ - t₀) / p) * Real.exp (-x * Real.sqrt (p / a)) -
        (w / (p ^ 2 * c * γ)) * Real.exp (-x * Real.sqrt (p / a)) := by
  rw [luikovLaplaceSol_def, Real.sqrt_div hp a]
  simp only [mul_div_assoc]

/-- Dirichlet boundary condition $U(0, p) = t_a / p$ for `luikovLaplaceSol`. -/
@[simp]
theorem luikovLaplaceSol_zero_x {a t₀ tₐ w c γ p : ℝ} (hp : p ≠ 0) :
    luikovLaplaceSol a t₀ tₐ w c γ 0 p = tₐ / p := by
  rw [luikovLaplaceSol_def]
  simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
  field_simp [hp]
  ring

/-- Direct second-derivative and Laplace ODE verification for `luikovLaplaceSol`:
$-a^2 U_{xx}(x, p) + p U(x, p) = w / (p c \gamma) + t_0$ for all $x \in \mathbb{R}$. -/
theorem luikovLaplaceSol_ode {a t₀ tₐ w c γ p : ℝ}
    (ha : a ≠ 0) (hp : 0 < p) (x : ℝ) :
    let U : ℝ → ℝ := fun ξ ↦ luikovLaplaceSol a t₀ tₐ w c γ ξ p
    let Ux : ℝ → ℝ := fun ξ ↦
      -(Real.sqrt p / a) * ((tₐ - t₀) / p - w / (p ^ 2 * c * γ)) *
        Real.exp (-ξ * Real.sqrt p / a)
    let Uxx : ℝ → ℝ := fun ξ ↦
      (p / a ^ 2) * ((tₐ - t₀) / p - w / (p ^ 2 * c * γ)) *
        Real.exp (-ξ * Real.sqrt p / a)
    (∀ ξ : ℝ, HasDerivAt U (Ux ξ) ξ) ∧
      HasDerivAt Ux (Uxx x) x ∧
      -a ^ 2 * Uxx x + p * U x = w / (p * c * γ) + t₀ := by
  intro U Ux Uxx
  let K : ℝ := (tₐ - t₀) / p - w / (p ^ 2 * c * γ)
  let r : ℝ := -(Real.sqrt p / a)
  have hexp_d : ∀ ξ : ℝ, HasDerivAt (fun ζ : ℝ ↦ Real.exp (-ζ * Real.sqrt p / a))
      (r * Real.exp (-ξ * Real.sqrt p / a)) ξ := fun ξ ↦ by
    have hlin : HasDerivAt (fun ζ : ℝ ↦ -ζ * Real.sqrt p / a) r ξ := by
      have hd := ((hasDerivAt_neg ξ).mul_const (Real.sqrt p)).div_const a
      simpa only [r, neg_mul, one_mul, neg_div] using hd
    simpa only [mul_comm (Real.exp _)] using hlin.exp
  have hU : ∀ ξ : ℝ, HasDerivAt U (Ux ξ) ξ := fun ξ ↦ by
    have h0 : HasDerivAt (fun ζ : ℝ ↦ t₀ / p + w / (p ^ 2 * c * γ) +
        K * Real.exp (-ζ * Real.sqrt p / a)) (0 + K * (r * Real.exp (-ξ * Real.sqrt p / a))) ξ :=
      (hasDerivAt_const ξ _).add ((hexp_d ξ).const_mul K)
    refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ ?_)).congr_deriv ?_
    · dsimp only [U, K]
      rw [luikovLaplaceSol_def]
      ring
    · dsimp only [Ux, K, r]
      ring
  have hUx : HasDerivAt Ux (Uxx x) x := by
    have h0 : HasDerivAt (fun ζ : ℝ ↦ (r * K) * Real.exp (-ζ * Real.sqrt p / a))
        ((r * K) * (r * Real.exp (-x * Real.sqrt p / a))) x :=
      (hexp_d x).const_mul (r * K)
    refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ ?_)).congr_deriv ?_
    · dsimp only [Ux, K, r]
    · dsimp only [Uxx, K, r]
      have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp.le
      calc (-(Real.sqrt p / a) * K) * (-(Real.sqrt p / a) * Real.exp (-x * Real.sqrt p / a))
          = ((Real.sqrt p * Real.sqrt p) / a ^ 2) * K * Real.exp (-x * Real.sqrt p / a) := by ring
        _ = (p / a ^ 2) * K * Real.exp (-x * Real.sqrt p / a) := by rw [hsq]
  refine ⟨hU, hUx, ?_⟩
  dsimp only [U, Uxx]
  rw [luikovLaplaceSol_def]
  generalize Real.exp (-x * Real.sqrt p / a) = E
  field_simp [ha, hp.ne']
  ring

end Papers.arxiv_2305_12911
