module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Maria I. Delova, "On
   Multidimensional Axisymmetric Oscillations of a Collisional Cold Plasma", arXiv:2301.00782,
   https://arxiv.org/abs/2301.00782. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00782.Characteristics
public import Papers.arxiv_2301_00782.Defs
public import Papers.arxiv_2301_00782.LargeFrictionGlobal
public import Papers.arxiv_2301_00782.SmallDataGlobal

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gaussian Laser Pulse Initial Data, Augmented ODE System, and Non-Vacuity Witnesses

Formalization of Section 6 (`\label{Example}`, `lines 818–880`) of Olga S. Rozanova and
Maria I. Delova, *On Radially Symmetric Oscillations of a Collisional Cold Plasma*
(`arXiv:2301.00782`).

## Main declarations

* **Gaussian laser pulse initial data (`\eqref{DE}`, `line 826`)**:
  `laserPulseF0`, `laserPulseG0`, `hasDerivAt_laserPulseG0`,
  `euclidDiv_radialField_laserPulseG0`, `one_sub_euclidDiv_laserPulseG0_ge`,
  `one_sub_euclidDiv_laserPulseG0_pos`, `laserPulseU0`, `laserPulseV0`,
  `h0Val_laserPulse`, `h1Val_laserPulse`.
* **6-component augmented characteristic ODE system (`lines 834–841`)**:
  `IsAugmentedLaserODE`, `IsLaserPulseAugmentedSol`, `isAugmentedLaserODE_iff_on_Ici`,
  `isLaserPulseAugmentedSol_iff_on_Ici`, `exists_global_laserPulseAugmentedSol`.
* **Intended-domain joint non-vacuity and physical benchmarks (`lines 850–879`)**:
  `c1RadialDensity_laserPulse_le`, `theorem1_smallData_global_laserPulse`,
  `exists_nondegenerate_laserPulse_theorem1`, `exists_nondegenerate_laserPulse_theorem3`,
  `lyapunovPhi_laserPulse_pos`, `laserPulse_section6_benchmarks`.

## Source correspondence

- `Radial_EP_friction_corr3.tex`, Section 6 (`\label{Example}`,
  `\eqref{DE}`, lines 818–880), connecting to `\eqref{n}`, `\eqref{FG4}`, `\eqref{H}`,
  `\eqref{J}`, `\eqref{QQQ}`, `\eqref{H0}`, `\eqref{Int_d}`, `\eqref{Int_2}`, Theorem 1, and
  Theorem 3.

## Formalization Notes

- None for Section 6.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2301_00782

/-! ### 1. Gaussian Laser Pulse Initial Data (`\eqref{DE}`, `line 826`) -/

section LaserPulseInitialData

/-- Initial radial velocity profile `F₀(r) = 0` for the Gaussian laser pulse (`\eqref{DE}`). -/
def laserPulseF0 (_r : ℝ) : ℝ := 0

theorem laserPulseF0_def (r : ℝ) : laserPulseF0 r = 0 := rfl

/-- Initial radial electric field profile `G₀(r) = a exp(-r^2 / 2)` for the Gaussian laser pulse
(`\eqref{DE}`). -/
noncomputable def laserPulseG0 (a r : ℝ) : ℝ :=
  a * Real.exp (-(r ^ 2 / 2))

theorem laserPulseG0_def (a r : ℝ) : laserPulseG0 a r = a * Real.exp (-(r ^ 2 / 2)) := rfl

/-- The initial velocity field `V₀(x) = radialField laserPulseF0 x` vanishes identically. -/
theorem radialField_laserPulseF0 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialField laserPulseF0 x = 0 := by
  simp [radialField_apply, laserPulseF0]

/-- Exact Euclidean divergence of `V₀(x) = 0` on `EuclideanSpace ℝ (Fin d)`. -/
@[simp]
theorem euclidDiv_radialField_laserPulseF0 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclidDiv (radialField laserPulseF0) x = 0 := by
  rw [euclidDiv_def, show radialField (d := d) laserPulseF0 = fun _ ↦ 0 from
    funext radialField_laserPulseF0, (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin d)) x).fderiv]
  simp

/-- Exact radial derivative `(d/dr)(a exp(-r^2 / 2)) = -a r exp(-r^2 / 2)` for all `r : ℝ`. -/
theorem hasDerivAt_laserPulseG0 (a r : ℝ) :
    HasDerivAt (laserPulseG0 a) (-a * r * Real.exp (-(r ^ 2 / 2))) r := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r :=
    ((hasDerivAt_id r).pow 2).congr_deriv (by simp only [id_eq]; ring)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2)))
      (Real.exp (-(r ^ 2 / 2)) * (-r)) r :=
    ((hsq.div_const 2).neg.congr_deriv (by ring)).exp
  exact (hexp.const_mul a).congr_deriv (by ring)

theorem continuousAt_laserPulseG0 (a r : ℝ) : ContinuousAt (laserPulseG0 a) r :=
  (hasDerivAt_laserPulseG0 a r).continuousAt

/-- Exact Euclidean divergence of the Gaussian laser pulse `E₀(x) = a exp(-‖x‖^2 / 2) • x` on
`EuclideanSpace ℝ (Fin d)` for all `x` (both `x = 0` and `x ≠ 0`):
`div E₀(x) = a (d - ‖x‖^2) exp(-‖x‖^2 / 2)`. -/
theorem euclidDiv_radialField_laserPulseG0 (d : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidDiv (radialField (laserPulseG0 a)) x =
      a * ((d : ℝ) - ‖x‖ ^ 2) * Real.exp (-(‖x‖ ^ 2 / 2)) := by
  by_cases hx : x = 0
  · subst hx
    rw [euclidDiv_radialField_zero (continuousAt_laserPulseG0 a 0)]
    simp only [laserPulseG0, norm_zero]
    ring
  · rw [euclidDiv_radialField_of_ne hx (hasDerivAt_laserPulseG0 a ‖x‖)]
    simp only [laserPulseG0]
    ring

/-- Elementary Gaussian peak bound `((d : ℝ) - r^2) exp(-r^2 / 2) ≤ d` for all `d : ℕ` and
`r : ℝ`. -/
theorem sub_sq_mul_exp_neg_half_sq_le (d : ℕ) (r : ℝ) :
    ((d : ℝ) - r ^ 2) * Real.exp (-(r ^ 2 / 2)) ≤ (d : ℝ) := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rcases le_or_gt ((d : ℝ) - r ^ 2) 0 with hle | hgt
  · exact (mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le).trans hd_nn
  · have hexp_le : Real.exp (-(r ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
    calc ((d : ℝ) - r ^ 2) * Real.exp (-(r ^ 2 / 2))
        ≤ ((d : ℝ) - r ^ 2) * 1 := mul_le_mul_of_nonneg_left hexp_le hgt.le
      _ ≤ (d : ℝ) := by nlinarith [sq_nonneg r]

/-- Uniform lower bound `1 - a d ≤ 1 - div E₀(x)` on the initial electron density
`n₀(x) = 1 - div E₀(x)` (`\eqref{n}`, `line 826`) for `0 ≤ a`. -/
theorem one_sub_euclidDiv_laserPulseG0_ge (d : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (x : EuclideanSpace ℝ (Fin d)) :
    1 - a * (d : ℝ) ≤ 1 - euclidDiv (radialField (laserPulseG0 a)) x := by
  rw [euclidDiv_radialField_laserPulseG0]
  have hmul : a * (((d : ℝ) - ‖x‖ ^ 2) * Real.exp (-(‖x‖ ^ 2 / 2))) ≤ a * (d : ℝ) :=
    mul_le_mul_of_nonneg_left (sub_sq_mul_exp_neg_half_sq_le d ‖x‖) ha
  linarith

/-- Strict initial electron density positivity `n₀(x) = 1 - div E₀(x) > 0` (`line 826`) across all
of `EuclideanSpace ℝ (Fin d)` whenever `1 ≤ d` and `0 < a < 1 / d`. -/
theorem one_sub_euclidDiv_laserPulseG0_pos {d : ℕ} (hd : 1 ≤ d) {a : ℝ}
    (ha₀ : 0 < a) (ha_lt : a < 1 / (d : ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    0 < 1 - euclidDiv (radialField (laserPulseG0 a)) x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have had : a * (d : ℝ) < 1 := (lt_div_iff₀ hd_pos).mp ha_lt
  linarith [one_sub_euclidDiv_laserPulseG0_ge d ha₀.le x]

/-- Initial perturbed velocity divergence `u₀(r) = div V₀ - d F₀(r) = 0`. -/
def laserPulseU0 (_r : ℝ) : ℝ := 0

/-- Initial perturbed electric divergence `v₀(r) = div E₀ - d G₀(r) = -a r^2 exp(-r^2 / 2)`. -/
noncomputable def laserPulseV0 (a r : ℝ) : ℝ :=
  -a * r ^ 2 * Real.exp (-(r ^ 2 / 2))

/-- Exact perturbed velocity divergence `div V₀(x) - d F₀(‖x‖) = 0` for the laser pulse. -/
theorem euclidDiv_radialField_laserPulseF0_sub {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclidDiv (radialField laserPulseF0) x - (d : ℝ) * laserPulseF0 ‖x‖ = laserPulseU0 ‖x‖ := by
  simp [laserPulseF0, laserPulseU0]

/-- Exact perturbed electric divergence `div E₀(x) - d G₀(‖x‖) = -a ‖x‖^2 exp(-‖x‖^2 / 2)`. -/
theorem euclidDiv_radialField_laserPulseG0_sub {d : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidDiv (radialField (laserPulseG0 a)) x - (d : ℝ) * laserPulseG0 a ‖x‖ =
      laserPulseV0 a ‖x‖ := by
  rw [euclidDiv_radialField_laserPulseG0]
  simp only [laserPulseG0, laserPulseV0]
  ring

/-- Exact initial Hill variable `H(0) = h0Val (u₀(r)) = 0` (`line 840`). -/
@[simp]
theorem h0Val_laserPulse (r : ℝ) : h0Val (laserPulseU0 r) = 0 := rfl

private theorem h1Val_eq (d : ℕ) (ν F₀ u₀ v₀ : ℝ) :
    h1Val d ν F₀ u₀ v₀ = (((d : ℝ) - 2) / 2 * F₀ - ν / 2) * u₀ - v₀ := rfl

/-- Exact initial Hill velocity `Z(0) = h1Val d ν (F₀(r)) (u₀(r)) (v₀(r)) = a r^2 exp(-r^2 / 2)`
(`line 840`). -/
@[simp]
theorem h1Val_laserPulse (d : ℕ) (ν a r : ℝ) :
    h1Val d ν (laserPulseF0 r) (laserPulseU0 r) (laserPulseV0 a r) =
      a * r ^ 2 * Real.exp (-(r ^ 2 / 2)) := by
  rw [h1Val_eq]
  simp only [laserPulseF0, laserPulseU0, laserPulseV0]
  ring

end LaserPulseInitialData

/-! ### 2. 6-Component Augmented Characteristic ODE System (`lines 834–841`) -/

section AugmentedCharacteristicODE

/-- 6-component augmented characteristic–Hill–Radon ODE system (`lines 834–836`):
`F' = -F^2 - G - ν F`, `G' = F - d F G`, `intF' = F`, `H' = Z`, `Z' = -J H`,
`Q' = H * exp(-(ν / 2) t - ((d + 2) / 2) intF)` on `J ⊆ ℝ`. -/
def IsAugmentedLaserODE (d : ℕ) (ν : ℝ) (F G intF H Z Q : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J,
    HasDerivWithinAt F (-F t ^ 2 - G t - ν * F t) J t ∧
    HasDerivWithinAt G (F t - (d : ℝ) * F t * G t) J t ∧
    HasDerivWithinAt intF (F t) J t ∧
    HasDerivWithinAt H (Z t) J t ∧
    HasDerivWithinAt Z (-hillPotentialJ d ν F G t * H t) J t ∧
    HasDerivWithinAt Q
      (H t * Real.exp (-(ν / 2) * t - (((d : ℝ) + 2) / 2) * intF t)) J t

theorem isAugmentedLaserODE_def (d : ℕ) (ν : ℝ) (F G intF H Z Q : ℝ → ℝ) (J : Set ℝ) :
    IsAugmentedLaserODE d ν F G intF H Z Q J =
      (∀ t ∈ J,
        HasDerivWithinAt F (-F t ^ 2 - G t - ν * F t) J t ∧
        HasDerivWithinAt G (F t - (d : ℝ) * F t * G t) J t ∧
        HasDerivWithinAt intF (F t) J t ∧
        HasDerivWithinAt H (Z t) J t ∧
        HasDerivWithinAt Z (-hillPotentialJ d ν F G t * H t) J t ∧
        HasDerivWithinAt Q
          (H t * Real.exp (-(ν / 2) * t - (((d : ℝ) + 2) / 2) * intF t)) J t) := rfl

/-- Cauchy problem for the 6-component augmented laser-pulse ODE system (`lines 834–841`) with
initial data `F(0) = 0`, `G(0) = a exp(-r^2 / 2)`, `intF(0) = 0`, `H(0) = 0`,
`Z(0) = a r^2 exp(-r^2 / 2)`, `Q(0) = 1`. -/
def IsLaserPulseAugmentedSol (d : ℕ) (ν a r : ℝ)
    (F G intF H Z Q : ℝ → ℝ) (J : Set ℝ) : Prop :=
  IsAugmentedLaserODE d ν F G intF H Z Q J ∧
    F 0 = 0 ∧
    G 0 = a * Real.exp (-(r ^ 2 / 2)) ∧
    intF 0 = 0 ∧
    H 0 = 0 ∧
    Z 0 = a * r ^ 2 * Real.exp (-(r ^ 2 / 2)) ∧
    Q 0 = 1

private theorem radonWeightS_eq (d : ℕ) (intF : ℝ → ℝ) (t : ℝ) :
    radonWeightS d intF t = Real.exp (-(((d : ℝ) + 2) / 2) * intF t) := rfl

private theorem qIntegrand_eq_exp_sub (d : ℕ) (ν : ℝ) (intF H : ℝ → ℝ) (t : ℝ) :
    H t * Real.exp (-(ν / 2) * t) * radonWeightS d intF t =
      H t * Real.exp (-(ν / 2) * t - (((d : ℝ) + 2) / 2) * intF t) := by
  rw [radonWeightS_eq, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem hasDerivWithinAt_primitive_zero_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..x, f τ) (f t) (Ici 0) t := by
  set b : ℝ := max 1 (t + 1)
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htb : t < b := lt_of_lt_of_le (lt_add_one t) (le_max_right _ _)
  let fExt : ℝ → ℝ := fun s ↦ f (Set.projIcc 0 b hb_pos.le s)
  have hfExt : Continuous fExt :=
    (hf.mono Icc_subset_Ici_self).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.coe_prop _
  have hd_ext : HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..x, fExt τ) (fExt t) (Icc 0 b) t :=
    (intervalIntegral.integral_hasDerivAt_right (hfExt.intervalIntegrable _ _)
      hfExt.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
      hfExt.continuousAt).hasDerivWithinAt
  have heq_on : Set.EqOn (fun x ↦ ∫ τ in (0 : ℝ)..x, f τ)
      (fun x ↦ ∫ τ in (0 : ℝ)..x, fExt τ) (Icc 0 b) := by
    intro x hx
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτab : τ ∈ Icc 0 b := by
      simpa only [min_self, max_self] using
        Icc_subset_Icc (min_le_min le_rfl hx.1) (max_le_max hb_pos.le hx.2) hτ
    simp [fExt, Set.projIcc_of_mem hb_pos.le hτab]
  have hfExt_t : fExt t = f t := by
    simp [fExt, Set.projIcc_of_mem hb_pos.le ⟨(show (0 : ℝ) ≤ t from ht), htb.le⟩]
  have hd_icc : HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..x, f τ) (f t) (Icc 0 b) t := by
    rw [← hfExt_t]
    exact hd_ext.congr heq_on (heq_on ⟨ht, htb.le⟩)
  exact hd_icc.mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, htb, fun z hz ↦ ⟨hz.2, le_of_lt hz.1⟩⟩)

/-- Exact equivalence on `Ici 0` between the 6-component system `IsAugmentedLaserODE` (with
`Q 0 = 1`) and the decoupled characteristic system `IsCharacteristicFG`, primitive `intF' = F`,
Hill system `IsHillSol`, and Radon integral representation `\eqref{QQQ}`. -/
theorem isAugmentedLaserODE_iff_on_Ici {d : ℕ} {ν : ℝ}
    {F G intF H Z Q : ℝ → ℝ} (hQ0 : Q 0 = 1) :
    IsAugmentedLaserODE d ν F G intF H Z Q (Ici 0) ↔
      IsCharacteristicFG d ν F G (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt intF (F t) (Ici 0) t) ∧
      IsHillSol d ν F G H Z (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ),
        Q t = 1 + ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ := by
  let qDeriv : ℝ → ℝ := fun τ ↦ H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ
  have hqDeriv_eq : ∀ τ : ℝ,
      qDeriv τ = H τ * Real.exp (-(ν / 2) * τ - (((d : ℝ) + 2) / 2) * intF τ) :=
    qIntegrand_eq_exp_sub d ν intF H
  refine ⟨fun h ↦ ?_, fun ⟨hFG, hintF, hHZ, hQint⟩ ↦ ?_⟩
  · have hqCont : ContinuousOn qDeriv (Ici 0) := by
      refine ContinuousOn.mul (ContinuousOn.mul
        (fun s hs ↦ (h s hs).2.2.2.1.continuousWithinAt)
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_
      exact Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (fun s hs ↦ (h s hs).2.2.1.continuousWithinAt))
    refine ⟨fun t ht ↦ ⟨(h t ht).1, (h t ht).2.1⟩, fun t ht ↦ (h t ht).2.2.1,
      fun t ht ↦ ⟨(h t ht).2.2.2.1, (h t ht).2.2.2.2.1⟩, fun t ht ↦ ?_⟩
    have hsub : Icc 0 t ⊆ Ici 0 := Icc_subset_Ici_self
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (show (0 : ℝ) ≤ t from ht)
      (fun s hs ↦ ((h s (hsub hs)).2.2.2.2.2.mono hsub).continuousWithinAt)
      (fun s hs ↦ ((h s (hsub (Ioo_subset_Icc_self hs))).2.2.2.2.2.congr_deriv
        (hqDeriv_eq s).symm).hasDerivAt
          (mem_nhds_iff.mpr ⟨Ioo 0 t, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, hs⟩))
      ((hqCont.mono hsub).intervalIntegrable_of_Icc ht)
    linarith [hftc, hQ0]
  · have hqCont : ContinuousOn qDeriv (Ici 0) := by
      refine ContinuousOn.mul (ContinuousOn.mul
        (fun s hs ↦ (hHZ s hs).1.continuousWithinAt)
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_
      exact Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (fun s hs ↦ (hintF s hs).continuousWithinAt))
    intro t ht
    refine ⟨(hFG t ht).1, (hFG t ht).2, hintF t ht, (hHZ t ht).1, (hHZ t ht).2, ?_⟩
    have hd := ((hasDerivWithinAt_primitive_zero_Ici hqCont ht).const_add 1).congr
      (fun s hs ↦ hQint s hs) (hQint t ht)
    rwa [hqDeriv_eq t] at hd

/-- Exact equivalence on `Ici 0` between `IsLaserPulseAugmentedSol` (`lines 834–841`) and the
decoupled characteristic–Hill–Radon system with Gaussian laser pulse initial data (`\eqref{DE}`). -/
theorem isLaserPulseAugmentedSol_iff_on_Ici {d : ℕ} {ν a r : ℝ}
    {F G intF H Z Q : ℝ → ℝ} :
    IsLaserPulseAugmentedSol d ν a r F G intF H Z Q (Ici 0) ↔
      IsCharacteristicFG d ν F G (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt intF (F t) (Ici 0) t) ∧
      IsHillSol d ν F G H Z (Ici 0) ∧
      F 0 = laserPulseF0 r ∧
      G 0 = laserPulseG0 a r ∧
      intF 0 = 0 ∧
      H 0 = h0Val (laserPulseU0 r) ∧
      Z 0 = h1Val d ν (laserPulseF0 r) (laserPulseU0 r) (laserPulseV0 a r) ∧
      ∀ t ∈ Ici (0 : ℝ),
        Q t = 1 + ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ := by
  refine ⟨fun ⟨hODE, hF0, hG0, hint0, hH0, hZ0, hQ0⟩ ↦ ?_,
    fun ⟨hFG, hintF, hHZ, hF0, hG0, hint0, hH0, hZ0, hQint⟩ ↦ ?_⟩
  · obtain ⟨hFG, hintF, hHZ, hQint⟩ := (isAugmentedLaserODE_iff_on_Ici hQ0).mp hODE
    refine ⟨hFG, hintF, hHZ, hF0, hG0, hint0, ?_, ?_, hQint⟩
    · simpa [h0Val_laserPulse] using hH0
    · simpa [h1Val_laserPulse] using hZ0
  · have hQ0 : Q 0 = 1 := by simpa using hQint 0 le_rfl
    have hODE := (isAugmentedLaserODE_iff_on_Ici hQ0).mpr ⟨hFG, hintF, hHZ, hQint⟩
    refine ⟨hODE, hF0, hG0, hint0, ?_, ?_, hQ0⟩
    · simpa [h0Val_laserPulse] using hH0
    · simpa [h1Val_laserPulse] using hZ0

private theorem sq_mul_exp_neg_half_sq_le (r : ℝ) :
    r ^ 2 * Real.exp (-(r ^ 2 / 2)) ≤ 2 := by
  have hadd := Real.add_one_le_exp (r ^ 2 / 2)
  have hmul := mul_le_mul_of_nonneg_right hadd (Real.exp_pos (-(r ^ 2 / 2))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  nlinarith [(Real.exp_pos (-(r ^ 2 / 2))).le]

/-- Global existence and positivity `Q(t) > 0` of a smooth solution to the 6-component augmented
laser pulse ODE system `IsLaserPulseAugmentedSol` on `[0, ∞)` for `1 ≤ d`, `0 < ν < 2`, and
sufficiently small pulse amplitude `|a|`. -/
theorem exists_global_laserPulseAugmentedSol {d : ℕ} (hd : 1 ≤ d) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₂ : ν < 2) :
    ∃ a₀ > 0, ∀ {a r : ℝ}, |a| < a₀ →
      ∃ F G intF H Z Q : ℝ → ℝ,
        IsLaserPulseAugmentedSol d ν a r F G intF H Z Q (Ici 0) ∧
        ∀ t ∈ Ici (0 : ℝ), 0 < Q t := by
  obtain ⟨ε, hε, hex⟩ := exists_global_fourVar_sol hd hν₀ hν₂
  refine ⟨ε / 3, by positivity, fun {a r} ha ↦ ?_⟩
  have hexp_le : Real.exp (-(r ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  have hg₀_abs : |laserPulseG0 a r| ≤ |a| := by
    rw [laserPulseG0_def, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg a) hexp_le
  have hv₀_abs : |laserPulseV0 a r| ≤ 2 * |a| := by
    rw [laserPulseV0, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg r),
      abs_of_pos (Real.exp_pos _)]
    calc |a| * r ^ 2 * Real.exp (-(r ^ 2 / 2))
        = |a| * (r ^ 2 * Real.exp (-(r ^ 2 / 2))) := by ring
      _ ≤ |a| * 2 := mul_le_mul_of_nonneg_left (sq_mul_exp_neg_half_sq_le r) (abs_nonneg a)
      _ = 2 * |a| := by ring
  have hinit : laserPulseF0 r ^ 2 + laserPulseG0 a r ^ 2 +
      laserPulseU0 r ^ 2 + laserPulseV0 a r ^ 2 < ε ^ 2 := by
    have hg2 : laserPulseG0 a r ^ 2 ≤ |a| ^ 2 := by
      nlinarith [sq_abs (laserPulseG0 a r), abs_nonneg (laserPulseG0 a r), abs_nonneg a]
    have hv2 : laserPulseV0 a r ^ 2 ≤ (2 * |a|) ^ 2 := by
      nlinarith [sq_abs (laserPulseV0 a r), abs_nonneg (laserPulseV0 a r), abs_nonneg a]
    have h5a2 : 5 * |a| ^ 2 < ε ^ 2 := by
      have ha3 : 3 * |a| < ε := by linarith
      nlinarith [abs_nonneg a, sq_nonneg |a|]
    simp only [laserPulseF0, laserPulseU0]
    linarith
  obtain ⟨F, G, u, v, hF0, hG0, hu0, hv0, hFG, huv⟩ := hex hinit
  have hRicc := isPerturbedDivODE_iff_isRectRiccatiSolOn.mp huv
  obtain ⟨Qmat, Pmat, hQP, hQmat0, hPmat0, hQu, _⟩ :=
    Matrix.exists_isBlockLinearSolOn_of_isRectRiccatiSolOn ordConnected_Ici
      (le_rfl : (0 : ℝ) ≤ 0) continuousOn_const continuousOn_const hRicc 1 isUnit_one
  have hP0_uv : Pmat 0 = uvMatrix (fun _ ↦ laserPulseU0 r) (fun _ ↦ laserPulseV0 a r) 0 := by
    rw [hPmat0, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hu0, hv0]
  let intF : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, F τ
  have hintF : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt intF (F t) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_primitive_zero_Ici
      (fun s hs ↦ (hFG s hs).1.continuousWithinAt) ht
  have hintF0 : intF 0 = 0 := intervalIntegral.integral_same
  obtain ⟨H, Z, hHZ, hH0, hZ0, _, hQint⟩ :=
    blockLinear_to_isHillSol ordConnected_Ici (le_rfl : (0 : ℝ) ≤ 0) hFG hintF hintF0 hQP
      hQmat0 hP0_uv
  have hZ0' : Z 0 = h1Val d ν (laserPulseF0 r) (laserPulseU0 r) (laserPulseV0 a r) := by
    rwa [hF0] at hZ0
  let Q : ℝ → ℝ := fun t ↦ Qmat t 0 0
  refine ⟨F, G, intF, H, Z, Q,
    isLaserPulseAugmentedSol_iff_on_Ici.mpr
      ⟨hFG, hintF, hHZ, hF0, hG0, hintF0, hH0, hZ0', hQint⟩,
    fun t ht ↦ ?_⟩
  have hQ_ne : ∀ s ∈ Ici (0 : ℝ), Q s ≠ 0 := fun s hs ↦ by
    have hdet : IsUnit (Qmat s).det := (Matrix.isUnit_iff_isUnit_det _).mp (hQu s hs)
    simpa [Q, Matrix.det_unique] using hdet.ne_zero
  have hQ0_pos : 0 < Q 0 := by
    have : Q 0 = 1 := by simp [Q, hQmat0]
    linarith
  have hQ_cont : ContinuousOn Q (Icc 0 t) := by
    intro s hs
    have hQP_s := Matrix.isBlockLinearSolOn_iff.mp hQP s (Icc_subset_Ici_self hs)
    exact ((Matrix.hasDerivWithinAt_iff_entry.mp hQP_s.1 0 0).mono
      Icc_subset_Ici_self).continuousWithinAt
  by_contra hnot
  push Not at hnot
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ t from ht) hQ_cont
    ⟨hnot, hQ0_pos.le⟩
  exact hQ_ne s (Icc_subset_Ici_self hs) hs0

end AugmentedCharacteristicODE

/-! ### 3. Intended-Domain Joint Non-Vacuity & Physical Benchmarks (`lines 850–879`) -/

section NonVacuityAndBenchmarks

/-- Uniform spatial $C^1$ density bound
`c1RadialDensity d laserPulseF0 (laserPulseG0 a) x ≤ 4 * |a|` across all
`x : EuclideanSpace ℝ (Fin d)` (`d : ℕ`, `a : ℝ`). -/
theorem c1RadialDensity_laserPulse_le (d : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    c1RadialDensity d laserPulseF0 (laserPulseG0 a) x ≤ 4 * |a| := by
  rw [c1RadialDensity_def, radialField_laserPulseF0, norm_zero, zero_add]
  have hDF0 : fderiv ℝ (radialField (d := d) laserPulseF0) x = 0 := by
    rw [show radialField (d := d) laserPulseF0 = fun _ ↦ 0 from funext radialField_laserPulseF0,
      (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin d)) x).fderiv]
  rw [hDF0, norm_zero, zero_add]
  set r : ℝ := ‖x‖
  have hr : 0 ≤ r := norm_nonneg x
  have hG_norm : ‖radialField (laserPulseG0 a) x‖ = |a| * (r * Real.exp (-(r ^ 2 / 2))) := by
    rw [radialField_apply, norm_smul, Real.norm_eq_abs, laserPulseG0_def, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    ring
  have hDG_norm : ‖fderiv ℝ (radialField (laserPulseG0 a)) x‖ ≤
      |a| * (Real.exp (-(r ^ 2 / 2)) + r ^ 2 * Real.exp (-(r ^ 2 / 2))) := by
    have h1 := norm_fderiv_radialField_le (d := d) (continuousAt_laserPulseG0 a 0)
      (fun s _ ↦ (hasDerivAt_laserPulseG0 a s).hasDerivWithinAt) x
    have habs_G : |laserPulseG0 a r| = |a| * Real.exp (-(r ^ 2 / 2)) := by
      rw [laserPulseG0_def, abs_mul, abs_of_pos (Real.exp_pos _)]
    have habs_rG : |r * (-a * r * Real.exp (-(r ^ 2 / 2)))| =
        |a| * (r ^ 2 * Real.exp (-(r ^ 2 / 2))) := by
      rw [show r * (-a * r * Real.exp (-(r ^ 2 / 2))) =
        -(a * (r ^ 2 * Real.exp (-(r ^ 2 / 2)))) by ring, abs_neg, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg r), abs_of_pos (Real.exp_pos _)]
    linarith
  have hexp_le1 : Real.exp (-(r ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  have hr_le1 : r * Real.exp (-(r ^ 2 / 2)) ≤ 1 := by
    have hadd := Real.add_one_le_exp (r ^ 2 / 2)
    have hmul := mul_le_mul_of_nonneg_right hadd (Real.exp_pos (-(r ^ 2 / 2))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have hr_quad : r ≤ r ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (r - 1)]
    exact (mul_le_mul_of_nonneg_right hr_quad (Real.exp_pos _).le).trans hmul
  calc ‖radialField (laserPulseG0 a) x‖ + ‖fderiv ℝ (radialField (laserPulseG0 a)) x‖
      ≤ |a| * (r * Real.exp (-(r ^ 2 / 2)) +
          Real.exp (-(r ^ 2 / 2)) + r ^ 2 * Real.exp (-(r ^ 2 / 2))) := by linarith
    _ ≤ |a| * (1 + 1 + 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_mul_exp_neg_half_sq_le r]) (abs_nonneg a)
    _ = 4 * |a| := by ring

theorem bddAbove_c1RadialDensity_laserPulse (d : ℕ) (a : ℝ) :
    BddAbove (Set.range (c1RadialDensity d laserPulseF0 (laserPulseG0 a))) :=
  ⟨4 * |a|, by rintro _ ⟨x, rfl⟩; exact c1RadialDensity_laserPulse_le d a x⟩

theorem sSup_c1RadialDensity_laserPulse_le (d : ℕ) (a : ℝ) :
    sSup (Set.range (c1RadialDensity d laserPulseF0 (laserPulseG0 a))) ≤ 4 * |a| :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact c1RadialDensity_laserPulse_le d a x)

/-- Non-degeneracy of the Gaussian laser pulse field `E₀(x) = radialField (laserPulseG0 a) x`
whenever `1 ≤ d` and `a ≠ 0`. -/
theorem radialField_laserPulseG0_ne_zero {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : a ≠ 0) :
    radialField (d := d) (laserPulseG0 a) ≠ 0 := by
  intro hzero
  let x₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hx₀ : x₀ ≠ 0 := by
    intro h0
    have := congrArg norm h0
    simp [x₀] at this
  have hval := congrFun hzero x₀
  simp only [radialField_apply, laserPulseG0_def, Pi.zero_apply, smul_eq_zero] at hval
  rcases hval with hcoeff | hvec
  · exact mul_ne_zero ha (Real.exp_ne_zero _) hcoeff
  · exact hx₀ hvec

private theorem hasDerivAt_laserPulseG0_deriv (a r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -a * s * Real.exp (-(s ^ 2 / 2)))
      (a * (r ^ 2 - 1) * Real.exp (-(r ^ 2 / 2))) r := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -a * s) (-a) r := by
    simpa using (hasDerivAt_id r).const_mul (-a)
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r :=
    ((hasDerivAt_id r).pow 2).congr_deriv (by simp only [id_eq]; ring)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2)))
      (Real.exp (-(r ^ 2 / 2)) * (-r)) r :=
    ((hsq.div_const 2).neg.congr_deriv (by ring)).exp
  exact (hlin.mul hexp).congr_deriv (by ring)

private theorem continuousOn_laserPulseG0_deriv2 (a : ℝ) :
    ContinuousOn (fun r : ℝ ↦ a * (r ^ 2 - 1) * Real.exp (-(r ^ 2 / 2))) (Ici 0) := by
  fun_prop

private theorem mul_exp_neg_half_sq_le {r : ℝ} (_hr : 0 ≤ r) :
    r * Real.exp (-(r ^ 2 / 2)) ≤ 1 := by
  have hadd := Real.add_one_le_exp (r ^ 2 / 2)
  have hmul := mul_le_mul_of_nonneg_right hadd (Real.exp_pos (-(r ^ 2 / 2))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hr_quad : r ≤ r ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (r - 1)]
  exact (mul_le_mul_of_nonneg_right hr_quad (Real.exp_pos _).le).trans hmul

/-- Direct instantiation of `theorem1_smallData_global` on the Gaussian laser pulse
`laserPulseG0 a` for `1 ≤ d`, `0 < ν < 2`, and `0 < a` satisfying `4 * a < ε` and `a < 1 / d`,
yielding a global `C¹` Eulerian cold-plasma solution with strictly positive electron density and
full spatial `C¹` exponential decay at rate `ν / 2`. -/
theorem theorem1_smallData_global_laserPulse {d : ℕ} (hd : 1 ≤ d) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₂ : ν < 2) :
    ∃ ε > 0, ∃ C > 0, ∀ {a : ℝ}, 0 < a → 4 * a < ε → a < 1 / (d : ℝ) →
      (∀ x : EuclideanSpace ℝ (Fin d),
        0 < 1 - euclidDiv (radialField (laserPulseG0 a)) x) ∧
      ∃ F G F_r G_r : ℝ → ℝ → ℝ,
        let V := fun t ↦ radialField (d := d) (F t)
        let E := fun t ↦ radialField (d := d) (G t)
        ((∀ r ∈ Ici (0 : ℝ), F 0 r = laserPulseF0 r ∧ G 0 r = laserPulseG0 a r) ∧
          V 0 = radialField (d := d) laserPulseF0 ∧ E 0 = radialField (d := d) (laserPulseG0 a)) ∧
        IsRadialColdPlasmaSol d ν F G F_r G_r (Ici 0) (Ioi 0) ∧
        IsColdPlasmaSol ν V E (Ici 0) Set.univ ∧
        (∀ t ∈ Ici (0 : ℝ), ContDiff ℝ 1 (V t) ∧ ContDiff ℝ 1 (E t)) ∧
        ∀ t ∈ Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
          G t ‖x‖ < 1 / (d : ℝ) ∧ 0 < 1 - euclidDiv (E t) x ∧
          c1RadialDensity d (F t) (G t) x ≤ C * Real.exp (-(ν / 2) * t) := by
  obtain ⟨ε, hε, C, hC, hT1⟩ := theorem1_smallData_global hd hν₀ hν₂
  refine ⟨ε, hε, C, hC, fun {a} ha₀ ha_eps ha_d ↦
    ⟨one_sub_euclidDiv_laserPulseG0_pos hd ha₀ ha_d, ?_⟩⟩
  have hsmall : sSup (Set.range (c1RadialDensity d laserPulseF0 (laserPulseG0 a))) < ε := by
    calc sSup (Set.range (c1RadialDensity d laserPulseF0 (laserPulseG0 a)))
        ≤ 4 * |a| := sSup_c1RadialDensity_laserPulse_le d a
      _ = 4 * a := by rw [abs_of_pos ha₀]
      _ < ε := ha_eps
  exact hT1 (F₀ := laserPulseF0) (G₀ := laserPulseG0 a)
    (F₀' := fun _ ↦ 0) (G₀' := fun r ↦ -a * r * Real.exp (-(r ^ 2 / 2)))
    (fun r _ ↦ (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt)
    continuousOn_const
    (fun r _ ↦ (hasDerivAt_laserPulseG0 a r).hasDerivWithinAt)
    (by fun_prop)
    (bddAbove_c1RadialDensity_laserPulse d a) hsmall

/-- Intended-domain joint non-vacuity witness for small-data global smoothness: for every spatial
dimension `1 ≤ d` and friction `0 < ν < 2`, there exists a genuinely non-trivial Gaussian laser
pulse amplitude `a > 0` (`E₀ ≠ 0`, `1 - div E₀ > 0`) satisfying all hypotheses and global `C¹`
Eulerian cold-plasma and Euler–Poisson conclusions of `theorem1_smallData_global` and
`theorem1_smallData_eulerPoisson`. -/
theorem exists_nondegenerate_laserPulse_theorem1 {d : ℕ} (hd : 1 ≤ d) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₂ : ν < 2) :
    ∃ a > 0, ∃ C > 0,
      a < 1 / (d : ℝ) ∧
      radialField (d := d) (laserPulseG0 a) ≠ 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        0 < 1 - euclidDiv (radialField (laserPulseG0 a)) x) ∧
      ∃ F G F_r G_r : ℝ → ℝ → ℝ,
        let V := fun t ↦ radialField (d := d) (F t); let E := fun t ↦ radialField (d := d) (G t)
        ((∀ r ∈ Ici (0 : ℝ), F 0 r = 0 ∧ G 0 r = a * Real.exp (-(r ^ 2 / 2))) ∧
          V 0 = radialField (d := d) laserPulseF0 ∧ E 0 = radialField (d := d) (laserPulseG0 a)) ∧
        IsRadialColdPlasmaSol d ν F G F_r G_r (Ici 0) (Ioi 0) ∧
        IsColdPlasmaSol ν V E (Ici 0) Set.univ ∧
        IsEulerPoissonSol ν (fun t x ↦ 1 - euclidDiv (E t) x) V
          (fun t ↦ radialPotential (d := d) (G t)) (fun t x ↦ -E t x) (Ici 0) Set.univ ∧
        (∀ t ∈ Ici (0 : ℝ), ContDiff ℝ 1 (V t) ∧ ContDiff ℝ 1 (E t)) ∧
        ∀ t ∈ Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
          G t ‖x‖ < 1 / (d : ℝ) ∧ 0 < 1 - euclidDiv (E t) x ∧
          c1RadialDensity d (F t) (G t) x ≤ C * Real.exp (-(ν / 2) * t) := by
  obtain ⟨ε, hε, C, hC, hT1⟩ := theorem1_smallData_eulerPoisson hd hν₀ hν₂
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let a : ℝ := min (ε / 8) (1 / (2 * (d : ℝ)))
  have ha₀ : 0 < a := lt_min (by positivity) (by positivity)
  have ha_eps : 4 * a < ε := by
    have : a ≤ ε / 8 := min_le_left _ _
    linarith
  have ha_d : a < 1 / (d : ℝ) := by
    have h1 : a ≤ 1 / (2 * (d : ℝ)) := min_le_right _ _
    have h2 : 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hd_pos]
      linarith
    linarith
  have hsmall : sSup (Set.range (c1RadialDensity d laserPulseF0 (laserPulseG0 a))) < ε := by
    calc sSup (Set.range (c1RadialDensity d laserPulseF0 (laserPulseG0 a)))
        ≤ 4 * |a| := sSup_c1RadialDensity_laserPulse_le d a
      _ = 4 * a := by rw [abs_of_pos ha₀]
      _ < ε := ha_eps
  refine ⟨a, ha₀, C, hC, ha_d, radialField_laserPulseG0_ne_zero hd ha₀.ne',
    one_sub_euclidDiv_laserPulseG0_pos hd ha₀ ha_d,
    hT1 (F₀ := laserPulseF0) (G₀ := laserPulseG0 a)
      (F₀' := fun _ ↦ 0) (G₀' := fun r ↦ -a * r * Real.exp (-(r ^ 2 / 2)))
      (F₀'' := fun _ ↦ 0) (G₀'' := fun r ↦ a * (r ^ 2 - 1) * Real.exp (-(r ^ 2 / 2)))
      (fun r _ ↦ (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt)
      (fun r _ ↦ (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt)
      continuousOn_const
      (fun r _ ↦ (hasDerivAt_laserPulseG0 a r).hasDerivWithinAt)
      (fun r _ ↦ (hasDerivAt_laserPulseG0_deriv a r).hasDerivWithinAt)
      (continuousOn_laserPulseG0_deriv2 a)
      (bddAbove_c1RadialDensity_laserPulse d a) hsmall⟩

private theorem laserPulseG0_largeFriction_bounds {a : ℝ} (ha₀ : 0 < a) {r : ℝ}
    (hr : r ∈ Ici (0 : ℝ)) :
    |r * laserPulseF0 r| ≤ 2 * a ∧ |r * laserPulseG0 a r| ≤ 2 * a ∧
      |laserPulseF0 r| ≤ 2 * a ∧ |laserPulseG0 a r| ≤ 2 * a ∧
      laserPulseG0 a r ≤ a ∧ |r * (0 : ℝ)| ≤ 2 * a ∧
      |r * (-a * r * Real.exp (-(r ^ 2 / 2)))| ≤ 2 * a := by
  have hexp_le1 : Real.exp (-(r ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  have hr_exp_le1 : r * Real.exp (-(r ^ 2 / 2)) ≤ 1 := mul_exp_neg_half_sq_le hr
  have hr2_exp_le2 : r ^ 2 * Real.exp (-(r ^ 2 / 2)) ≤ 2 := sq_mul_exp_neg_half_sq_le r
  have hG_le : laserPulseG0 a r ≤ a := by
    rw [laserPulseG0_def]
    calc a * Real.exp (-(r ^ 2 / 2)) ≤ a * 1 := mul_le_mul_of_nonneg_left hexp_le1 ha₀.le
      _ = a := mul_one a
  have hG_abs : |laserPulseG0 a r| ≤ 2 * a := by
    rw [abs_of_pos (show 0 < laserPulseG0 a r from mul_pos ha₀ (Real.exp_pos _))]
    linarith
  have hrG_abs : |r * laserPulseG0 a r| ≤ 2 * a := by
    rw [laserPulseG0_def, abs_of_nonneg (mul_nonneg hr (mul_pos ha₀ (Real.exp_pos _)).le)]
    calc r * (a * Real.exp (-(r ^ 2 / 2)))
        = a * (r * Real.exp (-(r ^ 2 / 2))) := by ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hr_exp_le1 ha₀.le
      _ ≤ 2 * a := by linarith
  have hrG'_abs : |r * (-a * r * Real.exp (-(r ^ 2 / 2)))| ≤ 2 * a := by
    rw [show r * (-a * r * Real.exp (-(r ^ 2 / 2))) =
        -(a * (r ^ 2 * Real.exp (-(r ^ 2 / 2)))) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg ha₀.le (mul_nonneg (sq_nonneg r) (Real.exp_pos _).le))]
    calc a * (r ^ 2 * Real.exp (-(r ^ 2 / 2)))
        ≤ a * 2 := mul_le_mul_of_nonneg_left hr2_exp_le2 ha₀.le
      _ = 2 * a := by ring
  refine ⟨by simp [laserPulseF0]; linarith, hrG_abs, by simp [laserPulseF0]; linarith,
    hG_abs, hG_le, by simp; linarith, hrG'_abs⟩

/-- Intended-domain joint non-vacuity witness for large-friction global smoothness: for every
spatial dimension `1 ≤ d`, there exists a genuinely non-trivial subcritical Gaussian laser pulse
amplitude `0 < a < 1 / d` (`E₀ ≠ 0`, `1 - a d ≤ 1 - div E₀`) satisfying all hypotheses and global
`C¹` Eulerian cold-plasma and Euler–Poisson conclusions of `theorem3_largeFriction_global` and
`theorem3_largeFriction_eulerPoisson`. -/
theorem exists_nondegenerate_laserPulse_theorem3 {d : ℕ} (hd : 1 ≤ d) :
    ∃ a > 0,
      a < 1 / (d : ℝ) ∧
      radialField (d := d) (laserPulseG0 a) ≠ 0 ∧
      0 < 1 - a * (d : ℝ) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        1 - a * (d : ℝ) ≤ 1 - euclidDiv (radialField (laserPulseG0 a)) x) ∧
      ∃ ν₀ : ℝ, 2 < ν₀ ∧ ∀ {ν : ℝ}, ν₀ ≤ ν → ∃ C > 0, ∃ F G F_r G_r : ℝ → ℝ → ℝ,
        let V := fun t ↦ radialField (d := d) (F t); let E := fun t ↦ radialField (d := d) (G t)
        ((∀ r ∈ Ici (0 : ℝ), F 0 r = 0 ∧ G 0 r = a * Real.exp (-(r ^ 2 / 2))) ∧
          V 0 = radialField (d := d) laserPulseF0 ∧ E 0 = radialField (d := d) (laserPulseG0 a)) ∧
        IsRadialColdPlasmaSol d ν F G F_r G_r (Ici 0) (Ioi 0) ∧
        IsColdPlasmaSol ν V E (Ici 0) Set.univ ∧
        IsEulerPoissonSol ν (fun t x ↦ 1 - euclidDiv (E t) x) V
          (fun t ↦ radialPotential (d := d) (G t)) (fun t x ↦ -E t x) (Ici 0) Set.univ ∧
        (∀ t ∈ Ici (0 : ℝ), ContDiff ℝ 1 (V t) ∧ ContDiff ℝ 1 (E t)) ∧
        ∀ t ∈ Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
          G t ‖x‖ < 1 / (d : ℝ) ∧ 0 < 1 - euclidDiv (E t) x ∧
          c1RadialDensity d (F t) (G t) x ≤
            C * Real.exp (-((ν - Real.sqrt (ν ^ 2 - 4)) / 2) * t) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let a : ℝ := 1 / (2 * (d : ℝ))
  have ha₀ : 0 < a := by positivity
  have ha_d : a < 1 / (d : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hd_pos]
    linarith
  have hnMin : 0 < 1 - a * (d : ℝ) := sub_pos.mpr ((lt_div_iff₀ hd_pos).mp ha_d)
  have hdens : ∀ x : EuclideanSpace ℝ (Fin d),
      1 - a * (d : ℝ) ≤ 1 - euclidDiv (radialField (laserPulseG0 a)) x :=
    one_sub_euclidDiv_laserPulseG0_ge d ha₀.le
  refine ⟨a, ha₀, ha_d, radialField_laserPulseG0_ne_zero hd ha₀.ne', hnMin, hdens,
    theorem3_largeFriction_eulerPoisson hd (B := 2 * a) (GBar := a)
      (nMin := 1 - a * (d : ℝ)) (by positivity) ha_d hnMin
      (F₀ := laserPulseF0) (G₀ := laserPulseG0 a)
      (F₀' := fun _ ↦ 0) (G₀' := fun r ↦ -a * r * Real.exp (-(r ^ 2 / 2)))
      (F₀'' := fun _ ↦ 0) (G₀'' := fun r ↦ a * (r ^ 2 - 1) * Real.exp (-(r ^ 2 / 2)))
      (fun r _ ↦ (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt)
      (fun r _ ↦ (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt)
      continuousOn_const
      (fun r _ ↦ (hasDerivAt_laserPulseG0 a r).hasDerivWithinAt)
      (fun r _ ↦ (hasDerivAt_laserPulseG0_deriv a r).hasDerivWithinAt)
      (continuousOn_laserPulseG0_deriv2 a)
      (fun r hr ↦ laserPulseG0_largeFriction_bounds ha₀ hr) hdens⟩

private theorem lyapunovPhi_two_eq (G F : ℝ) :
    lyapunovPhi 2 G F =
      (2 * F ^ 2 + Real.log (1 - 2 * G) * (1 - 2 * G) + 1) / (2 * (1 - 2 * G)) := rfl

private theorem lyapunovPhi_ne_two_eq {d : ℕ} (hd : d ≠ 2) (G F : ℝ) :
    lyapunovPhi d G F =
      (((d : ℝ) - 2) * F ^ 2 - 2 * G + 1) /
        (((d : ℝ) - 2) * (1 - (d : ℝ) * G) ^ ((2 : ℝ) / (d : ℝ))) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hd

/-- Strict positivity of the initial Lyapunov energy `lyapunovPhi d G 0 > 0` for any `2 ≤ d` and
`0 < G < 1 / d`. -/
theorem lyapunovPhi_zero_pos_of_mem {d : ℕ} (hd : 2 ≤ d) {G : ℝ}
    (hG₀ : 0 < G) (hGd : G < 1 / (d : ℝ)) :
    0 < lyapunovPhi d G 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (le_trans (by norm_num) hd)
  have hu_pos : 0 < 1 - (d : ℝ) * G := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp hGd)
  by_cases hd2 : d = 2
  · subst hd2
    have hu2_pos : 0 < 1 - 2 * G := by norm_num at hu_pos; linarith
    have hu2_lt1 : 1 - 2 * G < 1 := by linarith
    set u : ℝ := 1 - 2 * G
    have hlog_lt : -Real.log u < u⁻¹ - 1 := by
      rw [← Real.log_inv]
      refine Real.log_lt_sub_one_of_pos (inv_pos.mpr hu2_pos) ?_
      intro hinv1
      have : u = 1 := by simpa using congrArg Inv.inv hinv1
      linarith
    have hmul : -Real.log u * u < 1 - u := by
      have := mul_lt_mul_of_pos_right hlog_lt hu2_pos
      rwa [sub_mul, inv_mul_cancel₀ hu2_pos.ne', one_mul] at this
    rw [lyapunovPhi_two_eq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    exact div_pos (by linarith) (by linarith)
  · have hd_gt2 : 2 < d := Nat.lt_of_le_of_ne hd (Ne.symm hd2)
    have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := sub_pos.mpr (Nat.ofNat_lt_cast.mpr hd_gt2)
    have h2G_lt : 2 * G < 1 := by
      have : (2 : ℝ) * G < (d : ℝ) * G :=
        mul_lt_mul_of_pos_right (Nat.ofNat_lt_cast.mpr hd_gt2) hG₀
      linarith
    rw [lyapunovPhi_ne_two_eq hd2]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub]
    exact div_pos (by linarith) (mul_pos hd2_pos (Real.rpow_pos_of_pos hu_pos _))

/-- Strict positivity of the initial Lyapunov energy `lyapunovPhi d (laserPulseG0 a r) 0 > 0`
along every characteristic `r ≥ 0` for `2 ≤ d` and `0 < a < 1 / d`. -/
theorem lyapunovPhi_laserPulse_pos {d : ℕ} (hd : 2 ≤ d) {a : ℝ}
    (ha₀ : 0 < a) (ha_d : a < 1 / (d : ℝ)) {r : ℝ} (_hr : 0 ≤ r) :
    0 < lyapunovPhi d (laserPulseG0 a r) 0 := by
  have hG₀ : 0 < laserPulseG0 a r := mul_pos ha₀ (Real.exp_pos _)
  have hexp_le : Real.exp (-(r ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  have hGd : laserPulseG0 a r < 1 / (d : ℝ) := by
    calc laserPulseG0 a r = a * Real.exp (-(r ^ 2 / 2)) := rfl
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hexp_le ha₀.le
      _ = a := mul_one a
      _ < 1 / (d : ℝ) := ha_d
  exact lyapunovPhi_zero_pos_of_mem hd hG₀ hGd

/-- Physical admissibility (`0 < ν < 2`, `0 < a < 1 / d`, strict initial electron density positivity
`1 - div E₀ > 0`, and positive initial Lyapunov energy `lyapunovPhi d (G₀ r) 0 > 0`) for the
Section 6 benchmark regimes (`lines 850–879`):
1. `d = 2`, `(a, ν) = (0.499, 0.9315)` (near-critical amplitude),
2. `d = 2`, `(a, ν) = (0.41, 0.018)` and `(0.35, 0.005)` (kinetic collision regime),
3. `d = 3`, `(a, ν) = (0.33, 0.045)` and `(0.293, 0.005)` (three-dimensional wakefield regime). -/
theorem laserPulse_section6_benchmarks :
    let admissible (d : ℕ) (a ν : ℝ) : Prop :=
      0 < ν ∧ ν < 2 ∧ 0 < a ∧ a < 1 / (d : ℝ) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), 0 < 1 - euclidDiv (radialField (laserPulseG0 a)) x) ∧
      (∀ r ≥ 0, 0 < lyapunovPhi d (laserPulseG0 a r) 0)
    admissible 2 (499 / 1000) (9315 / 10000) ∧
    admissible 2 (41 / 100) (18 / 1000) ∧
    admissible 2 (35 / 100) (5 / 1000) ∧
    admissible 3 (33 / 100) (45 / 1000) ∧
    admissible 3 (293 / 1000) (5 / 1000) := by
  intro admissible
  have mk2 : ∀ {a ν : ℝ}, 0 < ν → ν < 2 → 0 < a → a < 1 / (2 : ℝ) → admissible 2 a ν :=
    fun hν₀ hν₂ ha₀ ha_d ↦
      ⟨hν₀, hν₂, ha₀, ha_d, one_sub_euclidDiv_laserPulseG0_pos (by norm_num) ha₀ ha_d,
        fun _ hr ↦ lyapunovPhi_laserPulse_pos (by norm_num) ha₀ ha_d hr⟩
  have mk3 : ∀ {a ν : ℝ}, 0 < ν → ν < 2 → 0 < a → a < 1 / (3 : ℝ) → admissible 3 a ν :=
    fun hν₀ hν₂ ha₀ ha_d ↦
      ⟨hν₀, hν₂, ha₀, ha_d, one_sub_euclidDiv_laserPulseG0_pos (by norm_num) ha₀ ha_d,
        fun _ hr ↦ lyapunovPhi_laserPulse_pos (by norm_num) ha₀ ha_d hr⟩
  refine ⟨mk2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk3 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    mk3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end NonVacuityAndBenchmarks

end Papers.arxiv_2301_00782

end
