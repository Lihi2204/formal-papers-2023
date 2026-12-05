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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_00782.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Invariants, Lyapunov Stability, and Radon–Hill Bridge

Formalization of Section 2 (`lines 283–543`) of Olga S. Rozanova and Maria I. Delova,
*On Radially Symmetric Oscillations of a Collisional Cold Plasma* (`arXiv:2301.00782`).

## Main declarations

* **Radial characteristic invariants (`\eqref{G}`, `\eqref{SG}`)**: `IsRadialCharacteristic`,
  `radialCharacteristic_eq_mul_exp`, `radialCharacteristic_pos`, `radialFirstIntegral_eq`,
  `one_sub_mul_G_eq_mul_exp`, `one_sub_mul_G_pos_iff`, `G_lt_inv_d_iff`, `radonWeightS_eq_mFactor`.
* **Equilibria & origin linearization (`lines 312–338`)**: `IsCharacteristicEquilibrium`,
  `isCharacteristicEquilibrium_iff_of_lt`, `isCharacteristicEquilibrium_iff_of_eq`,
  `isCharacteristicEquilibrium_iff_of_gt`, `isCharacteristicEquilibrium_unique_in_halfPlane`,
  `plasmaOriginJacobian`, `trace_plasmaOriginJacobian`, `det_plasmaOriginJacobian`,
  `charPoly_root_classification`.
* **Local exponential stability (Lemma 1)**:
  `exists_local_exp_stability_origin`.
* **Lyapunov derivative, monotonicity & sublevel bounds (Lemma 2, `\eqref{Lyap}`,
  `\eqref{M1}`)**: `hasDerivWithinAt_lyapunovPhi`, `antitoneOn_lyapunovPhi`,
  `lyapunovPhi_strict_anti_of_ne_zero`, `radonWeightS_bounds_of_G_bounds`,
  `lyapunovPhi_sublevel_bounds`.
* **Absence of limit cycles (Lemma 2.1)**: `periodic_characteristicFG_eq_zero`.
* **Global boundedness and convergence (Lemma 3, & `d = 1` remark)**:
  `characteristicFG_bdd_and_tendsto_zero`, `tendsto_lyapunovPhi_one_zero_atBot`.
* **Radon–Hill linearization bridge (`\eqref{QQQ}`, `\eqref{intH0}`, `\eqref{H0}`)**:
  `blockLinear_to_isHillSol`, `isHillSol_to_blockLinear`,
  `exists_global_isPerturbedDivODE_of_blockLinear_pos`,
  `exists_global_isPerturbedDivODE_of_hillIntegral_gt_neg_one`.

## Source correspondence

- `Radial_EP_friction_corr3.tex`, Section 2 (`\eqref{G}`, `\eqref{Int_d}`, `\eqref{Int_2}`,
  `\eqref{Lyap}`, `\eqref{LinQ4}`, `\eqref{H}`, `\eqref{J}`, `\eqref{QQQ}`, `\eqref{intH0}`,
  `\eqref{H0}`) and `\eqref{SG}`, `\eqref{M1}`.

## Formalization Notes

None for Section 2.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Matrix Topology

namespace Papers.arxiv_2301_00782

/-! ### Private Calculus and Definition Bridge Helpers -/

section PrivateHelpers

private theorem antitoneOn_of_hasDerivWithinAt_nonpos {J : Set ℝ} (hJ : J.OrdConnected)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ J, HasDerivWithinAt f (f' t) J t)
    (hnonpos : ∀ t ∈ J, f' t ≤ 0) : AntitoneOn f J := by
  refine antitoneOn_of_deriv_nonpos hJ.convex (fun t ht ↦ (hf t ht).continuousWithinAt)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · exact ((hf t (interior_subset ht)).hasDerivAt (mem_nhds_iff.mpr
      ⟨interior J, interior_subset, isOpen_interior, ht⟩)).differentiableAt.differentiableWithinAt
  · rw [((hf t (interior_subset ht)).hasDerivAt
      (mem_nhds_iff.mpr ⟨interior J, interior_subset, isOpen_interior, ht⟩)).deriv]
    exact hnonpos t (interior_subset ht)

private theorem eq_of_hasDerivWithinAt_zero {J : Set ℝ} (hJ : J.OrdConnected) (f : ℝ → ℝ)
    (hf : ∀ t ∈ J, HasDerivWithinAt f 0 J t) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    f t = f t₀ := by
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos hJ hf (fun _ _ ↦ le_rfl)
  have hmono := antitoneOn_of_hasDerivWithinAt_nonpos hJ
    (fun s hs ↦ (hf s hs).neg.congr_deriv neg_zero) (fun _ _ ↦ le_rfl)
  rcases le_total t₀ t with hle | hle
  · exact le_antisymm (hanti ht₀ ht hle) (neg_le_neg_iff.mp (hmono ht₀ ht hle))
  · exact le_antisymm (neg_le_neg_iff.mp (hmono ht ht₀ hle)) (hanti ht ht₀ hle)

private theorem integral_eq_sub_of_hasDerivWithinAt_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ J, HasDerivWithinAt f (f' t) J t) (hf' : ContinuousOn f' J)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    ∫ τ in a..b, f' τ = f b - f a := by
  have aux : ∀ {x y : ℝ}, x ∈ J → y ∈ J → x ≤ y → ∫ τ in x..y, f' τ = f y - f x := by
    intro x y hx hy hxy; have hsub : Icc x y ⊆ J := hJ.out hx hy
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
      (fun t ht ↦ ((hf t (hsub ht)).mono hsub).continuousWithinAt)
      (fun t ht ↦ (hf t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
        (mem_nhds_iff.mpr ⟨Ioo x y, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, ht⟩))
      ((hf'.mono hsub).intervalIntegrable_of_Icc hxy)
  rcases le_total a b with hab | hba
  · exact aux ha hb hab
  · rw [intervalIntegral.integral_symm, aux hb ha hba, neg_sub]

private theorem hasDerivWithinAt_primitive_Icc {F : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hF : ContinuousOn F J) {a b t₀ t : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b)
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ τ in t₀..x, F τ) (F t) (Icc a b) t := by
  let Fext : ℝ → ℝ := fun s ↦ F (Set.projIcc a b hab s)
  have hFext : Continuous Fext :=
    (hF.mono (hJ.out ha hb)).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun _ ↦ Subtype.coe_prop _
  have hd : HasDerivWithinAt (fun x ↦ ∫ τ in t₀..x, Fext τ) (Fext t) (Icc a b) t :=
    (intervalIntegral.integral_hasDerivAt_right (hFext.intervalIntegrable _ _)
      hFext.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
      hFext.continuousAt).hasDerivWithinAt
  have heq' : EqOn (fun x ↦ ∫ τ in t₀..x, F τ) (fun x ↦ ∫ τ in t₀..x, Fext τ) (Icc a b) := by
    intro x hx; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτab : τ ∈ Icc a b := by
      simpa only [min_self, max_self] using
        Icc_subset_Icc (min_le_min ht₀.1 hx.1) (max_le_max ht₀.2 hx.2) hτ
    simp [Fext, Set.projIcc_of_mem hab hτab]
  rw [← show Fext t = F t by simp [Fext, Set.projIcc_of_mem hab ht]]
  exact hd.congr heq' (heq' ht)

private theorem exists_primitive_on_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {F : ℝ → ℝ} (hF : ContinuousOn F J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∃ intF : ℝ → ℝ, (∀ t ∈ J, HasDerivWithinAt intF (F t) J t) ∧ intF t₀ = 0 := by
  refine ⟨fun t ↦ ∫ τ in t₀..t, F τ, fun t ht ↦ ?_, intervalIntegral.integral_same⟩
  by_cases hlt : ∃ x ∈ J, x < t
  · obtain ⟨x, hxJ, hxt⟩ := hlt
    by_cases hgt : ∃ y ∈ J, t < y
    · obtain ⟨y, hyJ, hty⟩ := hgt; set a := min t₀ x; set b := max t₀ y
      have ha : a ∈ J := by rcases le_total t₀ x with h | h <;> simp [a, h, ht₀, hxJ]
      have hb : b ∈ J := by rcases le_total t₀ y with h | h <;> simp [b, h, ht₀, hyJ]
      exact (hasDerivWithinAt_primitive_Icc hJ hF ha hb
        ((min_le_left t₀ x).trans (le_max_left t₀ y)) ⟨min_le_left _ _, le_max_left _ _⟩
        ⟨(min_le_right _ _).trans hxt.le, hty.le.trans (le_max_right _ _)⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioo a b, isOpen_Ioo,
          ⟨lt_of_le_of_lt (min_le_right _ _) hxt, lt_of_lt_of_le hty (le_max_right _ _)⟩,
          fun _ hz ↦ Ioo_subset_Icc_self hz.1⟩)
    · have hmax : ∀ z ∈ J, z ≤ t := fun z hz ↦ not_lt.mp fun htz ↦ hgt ⟨z, hz, htz⟩
      set a := min t₀ x
      have ha : a ∈ J := by rcases le_total t₀ x with h | h <;> simp [a, h, ht₀, hxJ]
      have hab : a ≤ t := (min_le_right _ _).trans hxt.le
      exact (hasDerivWithinAt_primitive_Icc hJ hF ha ht hab ⟨min_le_left _ _, hmax t₀ ht₀⟩
        ⟨hab, le_rfl⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi,
          lt_of_le_of_lt (min_le_right _ _) hxt, fun z hz ↦ ⟨le_of_lt hz.1, hmax z hz.2⟩⟩)
  · have hmin : ∀ z ∈ J, t ≤ z := fun z hz ↦ not_lt.mp fun hzt ↦ hlt ⟨z, hz, hzt⟩
    by_cases hgt : ∃ y ∈ J, t < y
    · obtain ⟨y, hyJ, hty⟩ := hgt; set b := max t₀ y
      have hb : b ∈ J := by rcases le_total t₀ y with h | h <;> simp [b, h, ht₀, hyJ]
      have hab : t ≤ b := hty.le.trans (le_max_right _ _)
      exact (hasDerivWithinAt_primitive_Icc hJ hF ht hb hab ⟨hmin t₀ ht₀, le_max_left _ _⟩
        ⟨le_rfl, hab⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio,
          lt_of_lt_of_le hty (le_max_right _ _), fun z hz ↦ ⟨hmin z hz.2, le_of_lt hz.1⟩⟩)
    · have hsing : ∀ z ∈ J, z = t := fun z hz ↦
        le_antisymm (not_lt.mp fun htz ↦ hgt ⟨z, hz, htz⟩) (hmin z hz)
      exact (hasDerivWithinAt_primitive_Icc hJ hF ht ht le_rfl
        ⟨le_of_eq (hsing t₀ ht₀).symm, le_of_eq (hsing t₀ ht₀)⟩
        ⟨le_rfl, le_rfl⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨univ, isOpen_univ, mem_univ _, fun z hz ↦ by simp [hsing z hz.2]⟩)

private theorem lyapunovPhi_two_eq (G F : ℝ) :
    lyapunovPhi 2 G F =
      (2 * F ^ 2 + Real.log (1 - 2 * G) * (1 - 2 * G) + 1) / (2 * (1 - 2 * G)) := rfl

private theorem lyapunovPhi_ne_two_eq {d : ℕ} (hd : d ≠ 2) (G F : ℝ) :
    lyapunovPhi d G F =
      (((d : ℝ) - 2) * F ^ 2 - 2 * G + 1) /
        (((d : ℝ) - 2) * (1 - (d : ℝ) * G) ^ ((2 : ℝ) / (d : ℝ))) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hd

private theorem maxFSqBound_gt_two_eq {d : ℕ} (hd : 2 < d) (G₀ F₀ : ℝ) :
    maxFSqBound d G₀ F₀ =
      ((((d : ℝ) - 2) * lyapunovPhi d G₀ F₀) ^ ((d : ℝ) / ((d : ℝ) - 2)) - 1) / (d : ℝ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hd h

private theorem radonWeightS_eq (d : ℕ) (intF : ℝ → ℝ) (t : ℝ) :
    radonWeightS d intF t = Real.exp (-(((d : ℝ) + 2) / 2) * intF t) := rfl

private theorem mFactor_eq (d : ℕ) (Gb G₀ : ℝ) : mFactor d Gb G₀ =
    ((1 - (d : ℝ) * Gb) / (1 - (d : ℝ) * G₀)) ^ (((d : ℝ) + 2) / (2 * (d : ℝ))) := rfl

private theorem h0Val_eq (u₀ : ℝ) : h0Val u₀ = u₀ := rfl

private theorem h1Val_eq (d : ℕ) (ν F₀ u₀ v₀ : ℝ) :
    h1Val d ν F₀ u₀ v₀ = (((d : ℝ) - 2) / 2 * F₀ - ν / 2) * u₀ - v₀ := rfl

private theorem log_add_inv_ge {u : ℝ} (hu : 0 < u) :
    (1 / Real.sqrt u - 1) ^ 2 + 1 ≤ Real.log u + u⁻¹ := by
  have hlog1 : -Real.log (Real.sqrt u) ≤ (Real.sqrt u)⁻¹ - 1 := by
    rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hu))
  have hlog2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    rw [← Real.sq_sqrt hu.le, Real.log_pow]; norm_num
  have hinv2 : u⁻¹ = (Real.sqrt u)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt hu.le]
  have hsq_id : (1 / Real.sqrt u - 1) ^ 2 + 1 =
      (Real.sqrt u)⁻¹ ^ 2 - 2 * (Real.sqrt u)⁻¹ + 2 := by rw [one_div]; ring
  linarith

private theorem lyapunovPhi_nonneg {d : ℕ} (hd : 2 ≤ d) {G F : ℝ} (hG : G < 1 / (d : ℝ)) :
    0 ≤ lyapunovPhi d G F := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (le_trans (by norm_num) hd)
  have hu : 0 < 1 - (d : ℝ) * G := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp hG)
  by_cases hd2 : d = 2
  · subst hd2; have hu2 : 0 < 1 - 2 * G := by norm_num at hu; linarith
    rw [lyapunovPhi_two_eq]
    have hsum : 1 ≤ Real.log (1 - 2 * G) + (1 - 2 * G)⁻¹ := by
      linarith [log_add_inv_ge hu2, sq_nonneg (1 / Real.sqrt (1 - 2 * G) - 1)]
    have hmul := le_mul_of_one_le_left hu2.le hsum
    rw [add_mul, inv_mul_cancel₀ hu2.ne'] at hmul
    exact div_nonneg (by nlinarith [sq_nonneg F]) (by linarith)
  · rw [lyapunovPhi_ne_two_eq hd2]
    have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 :=
      sub_pos.mpr (Nat.ofNat_lt_cast.mpr (Nat.lt_of_le_of_ne hd (Ne.symm hd2)))
    have h12G : 0 < 1 - 2 * G := by
      rcases le_or_gt 0 G with hGs | hGs
      · have : (2 : ℝ) * G ≤ (d : ℝ) * G := by gcongr; exact Nat.ofNat_le_cast.mpr hd
        linarith
      · linarith
    exact div_nonneg (by nlinarith [sq_nonneg F])
      (mul_nonneg hd2_pos.le (Real.rpow_pos_of_pos hu _).le)

end PrivateHelpers

/-! ### 1. Radial Characteristic Equation and First Integrals (`\eqref{G}`, `\eqref{SG}`) -/

section RadialInvariants

/-- Radial characteristic ODE `r'(t) = F(t) * r(t)` on `J ⊆ ℝ`. -/
def IsRadialCharacteristic (r F : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt r (F t * r t) J t

theorem isRadialCharacteristic_def (r F : ℝ → ℝ) (J : Set ℝ) :
    IsRadialCharacteristic r F J = (∀ t ∈ J, HasDerivWithinAt r (F t * r t) J t) := rfl

@[grind =]
theorem isRadialCharacteristic_iff {r F : ℝ → ℝ} {J : Set ℝ} :
    IsRadialCharacteristic r F J ↔ ∀ t ∈ J, HasDerivWithinAt r (F t * r t) J t := Iff.rfl

/-- Exact exponential solution `r(t) = r(0) * exp(∫₀ᵗ F(τ) dτ)` of the radial characteristic
equation `r' = F * r` on an order-connected interval `J` containing `0`. -/
theorem radialCharacteristic_eq_mul_exp {J : Set ℝ} (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    {r F intF : ℝ → ℝ} (hr : IsRadialCharacteristic r F J)
    (hintF : ∀ t ∈ J, HasDerivWithinAt intF (F t) J t) (hintF0 : intF 0 = 0) :
    ∀ t ∈ J, r t = r 0 * Real.exp (intF t) := fun t ht ↦ by
  have h := eq_of_hasDerivWithinAt_zero hJ (fun s ↦ r s * Real.exp (-intF s))
    (fun s hs ↦ ((hr s hs).fun_mul (hintF s hs).neg.exp).congr_deriv (by ring)) h0 ht
  rw [hintF0, neg_zero, Real.exp_zero, mul_one] at h
  calc r t = (r t * Real.exp (-intF t)) * Real.exp (intF t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = r 0 * Real.exp (intF t) := by rw [h]

/-- Positivity of `r(t)` along a radial characteristic starting from `0 < r(0)`. -/
theorem radialCharacteristic_pos {J : Set ℝ} (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    {r F intF : ℝ → ℝ} (hr : IsRadialCharacteristic r F J)
    (hintF : ∀ t ∈ J, HasDerivWithinAt intF (F t) J t) (hintF0 : intF 0 = 0) (hr0 : 0 < r 0) :
    ∀ t ∈ J, 0 < r t := fun t ht ↦ by
  rw [radialCharacteristic_eq_mul_exp hJ h0 hr hintF hintF0 t ht]
  exact mul_pos hr0 (Real.exp_pos _)

/-- First integral `(1 - d * G(t)) * r(t)^d = (1 - d * G(0)) * r(0)^d` (`\eqref{G}`) along a
radial characteristic of `\eqref{FG4}`. -/
theorem radialFirstIntegral_eq {d : ℕ} {ν : ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (h0 : (0 : ℝ) ∈ J) {r F G : ℝ → ℝ}
    (hr : IsRadialCharacteristic r F J) (hFG : IsCharacteristicFG d ν F G J) :
    ∀ t ∈ J, (1 - (d : ℝ) * G t) * r t ^ d = (1 - (d : ℝ) * G 0) * r 0 ^ d := by
  refine fun t ht ↦ eq_of_hasDerivWithinAt_zero hJ
    (fun s ↦ (1 - (d : ℝ) * G s) * r s ^ d) (fun s hs ↦ ?_) h0 ht
  have h1 := ((hasDerivWithinAt_const s J (1 : ℝ)).sub ((hFG s hs).2.const_mul (d : ℝ))).congr_deriv
    (show 0 - (d : ℝ) * (F s - (d : ℝ) * F s * G s) = -(d : ℝ) * (F s - (d : ℝ) * F s * G s) by
      ring)
  refine (h1.fun_mul ((hr s hs).pow d)).congr_deriv ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hpow : r s ^ (d - 1) * r s = r s ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]
    calc -(d : ℝ) * (F s - (d : ℝ) * F s * G s) * r s ^ d +
            (1 - (d : ℝ) * G s) * ((d : ℝ) * r s ^ (d - 1) * (F s * r s))
        = -(d : ℝ) * (F s - (d : ℝ) * F s * G s) * r s ^ d +
            (1 - (d : ℝ) * G s) * ((d : ℝ) * F s * (r s ^ (d - 1) * r s)) := by ring
      _ = 0 := by rw [hpow]; ring

/-- Exponential identity `1 - d * G(t) = (1 - d * G(0)) * exp(-d * ∫₀ᵗ F(τ) dτ)` along
`\eqref{FG4}`. -/
theorem one_sub_mul_G_eq_mul_exp {d : ℕ} {ν : ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (h0 : (0 : ℝ) ∈ J) {F G intF : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G J)
    (hintF : ∀ t ∈ J, HasDerivWithinAt intF (F t) J t) (hintF0 : intF 0 = 0) :
    ∀ t ∈ J, 1 - (d : ℝ) * G t = (1 - (d : ℝ) * G 0) * Real.exp (-(d : ℝ) * intF t) := by
  intro t ht
  have h := eq_of_hasDerivWithinAt_zero hJ
    (fun s ↦ (1 - (d : ℝ) * G s) * Real.exp ((d : ℝ) * intF s))
    (fun s hs ↦ (((hasDerivWithinAt_const s J (1 : ℝ)).sub
      ((hFG s hs).2.const_mul (d : ℝ))).fun_mul ((hintF s hs).const_mul (d : ℝ)).exp).congr_deriv
      (by simp only [Pi.sub_apply]; ring)) h0 ht
  rw [hintF0, mul_zero, Real.exp_zero, mul_one] at h
  calc 1 - (d : ℝ) * G t
      = ((1 - (d : ℝ) * G t) * Real.exp ((d : ℝ) * intF t)) *
          Real.exp (-(d : ℝ) * intF t) := by
            rw [mul_assoc, ← Real.exp_add,
              show (d : ℝ) * intF t + -(d : ℝ) * intF t = 0 by ring, Real.exp_zero, mul_one]
    _ = (1 - (d : ℝ) * G 0) * Real.exp (-(d : ℝ) * intF t) := by rw [h]

/-- Sign invariance (`> 0`) of `1 - d * G(t)` along `\eqref{FG4}`. -/
theorem one_sub_mul_G_pos_iff {d : ℕ} {ν : ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (h0 : (0 : ℝ) ∈ J) {F G : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G J) {t : ℝ} (ht : t ∈ J) :
    0 < 1 - (d : ℝ) * G t ↔ 0 < 1 - (d : ℝ) * G 0 := by
  obtain ⟨intF, hintF, hintF0⟩ :=
    exists_primitive_on_ordConnected hJ (fun s hs ↦ (hFG s hs).1.continuousWithinAt) h0
  rw [one_sub_mul_G_eq_mul_exp hJ h0 hFG hintF hintF0 t ht]
  exact mul_pos_iff_of_pos_right (Real.exp_pos _)

/-- Sign invariance (`= 0`) of `1 - d * G(t)` along `\eqref{FG4}`. -/
theorem one_sub_mul_G_eq_zero_iff {d : ℕ} {ν : ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (h0 : (0 : ℝ) ∈ J) {F G : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G J) {t : ℝ} (ht : t ∈ J) :
    1 - (d : ℝ) * G t = 0 ↔ 1 - (d : ℝ) * G 0 = 0 := by
  obtain ⟨intF, hintF, hintF0⟩ :=
    exists_primitive_on_ordConnected hJ (fun s hs ↦ (hFG s hs).1.continuousWithinAt) h0
  rw [one_sub_mul_G_eq_mul_exp hJ h0 hFG hintF hintF0 t ht]
  exact mul_eq_zero.trans (or_iff_left (Real.exp_ne_zero _))

/-- Sign invariance (`< 0`) of `1 - d * G(t)` along `\eqref{FG4}`. -/
theorem one_sub_mul_G_neg_iff {d : ℕ} {ν : ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (h0 : (0 : ℝ) ∈ J) {F G : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G J) {t : ℝ} (ht : t ∈ J) :
    1 - (d : ℝ) * G t < 0 ↔ 1 - (d : ℝ) * G 0 < 0 := by
  obtain ⟨intF, hintF, hintF0⟩ :=
    exists_primitive_on_ordConnected hJ (fun s hs ↦ (hFG s hs).1.continuousWithinAt) h0
  rw [one_sub_mul_G_eq_mul_exp hJ h0 hFG hintF hintF0 t ht]
  have hexp := Real.exp_pos (-(d : ℝ) * intF t)
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Positive invariance of the physical half-plane `{G < 1 / d}` (`1 ≤ d`) along `\eqref{FG4}`. -/
theorem G_lt_inv_d_iff {d : ℕ} (hd : 1 ≤ d) {ν : ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (h0 : (0 : ℝ) ∈ J) {F G : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G J) {t : ℝ} (ht : t ∈ J) :
    G t < 1 / (d : ℝ) ↔ G 0 < 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [lt_div_iff₀' hd_pos, lt_div_iff₀' hd_pos]
  exact ⟨fun h ↦ sub_pos.mp ((one_sub_mul_G_pos_iff hJ h0 hFG ht).mp (sub_pos.mpr h)),
    fun h ↦ sub_pos.mp ((one_sub_mul_G_pos_iff hJ h0 hFG ht).mpr (sub_pos.mpr h))⟩

/-- Damping weight identity `S(t) = ((1 - d * G(t)) / (1 - d * G(0)))^{(d + 2) / (2 d)}`
(`\eqref{SG}`) in `{G < 1 / d}` (`1 ≤ d`). -/
theorem radonWeightS_eq_mFactor {d : ℕ} (hd : 1 ≤ d) {ν : ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (h0 : (0 : ℝ) ∈ J) {F G intF : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G J)
    (hintF : ∀ t ∈ J, HasDerivWithinAt intF (F t) J t) (hintF0 : intF 0 = 0)
    (hG0 : G 0 < 1 / (d : ℝ)) {t : ℝ} (ht : t ∈ J) :
    radonWeightS d intF t =
      ((1 - (d : ℝ) * G t) / (1 - (d : ℝ) * G 0)) ^ (((d : ℝ) + 2) / (2 * (d : ℝ))) ∧
      radonWeightS d intF t = mFactor d (G t) (G 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < 1 - (d : ℝ) * G 0 := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp hG0)
  have hdiv : (1 - (d : ℝ) * G t) / (1 - (d : ℝ) * G 0) = Real.exp (-(d : ℝ) * intF t) := by
    rw [one_sub_mul_G_eq_mul_exp hJ h0 hFG hintF hintF0 t ht, mul_div_cancel_left₀ _ hden.ne']
  suffices hpow : ((1 - (d : ℝ) * G t) / (1 - (d : ℝ) * G 0)) ^ (((d : ℝ) + 2) / (2 * (d : ℝ))) =
      radonWeightS d intF t from ⟨hpow.symm, hpow.symm⟩
  rw [hdiv, ← Real.exp_mul, radonWeightS_eq]; congr 1; field_simp [hd_pos.ne']

end RadialInvariants

/-! ### 2. Equilibria and Origin Linearization Classification (`lines 312–338`) -/

section EquilibriaAndLinearization

/-- Equilibrium condition `-F^2 - G - ν F = 0` and `F - d F G = 0` of system `\eqref{FG4}`. -/
def IsCharacteristicEquilibrium (d : ℕ) (ν : ℝ) (p : ℝ × ℝ) : Prop :=
  -p.1 ^ 2 - p.2 - ν * p.1 = 0 ∧ p.1 - (d : ℝ) * p.1 * p.2 = 0

theorem isCharacteristicEquilibrium_def (d : ℕ) (ν : ℝ) (p : ℝ × ℝ) :
    IsCharacteristicEquilibrium d ν p =
      (-p.1 ^ 2 - p.2 - ν * p.1 = 0 ∧ p.1 - (d : ℝ) * p.1 * p.2 = 0) := rfl

@[grind =]
theorem isCharacteristicEquilibrium_iff {d : ℕ} {ν : ℝ} {p : ℝ × ℝ} :
    IsCharacteristicEquilibrium d ν p ↔
      -p.1 ^ 2 - p.2 - ν * p.1 = 0 ∧ p.1 - (d : ℝ) * p.1 * p.2 = 0 := Iff.rfl

/-- Constant functions `(p.1, p.2)` solve `\eqref{FG4}` on `ℝ` iff `p` is an equilibrium. -/
theorem isCharacteristicFG_const_iff {d : ℕ} {ν : ℝ} {p : ℝ × ℝ} :
    IsCharacteristicFG d ν (fun _ ↦ p.1) (fun _ ↦ p.2) univ ↔
      IsCharacteristicEquilibrium d ν p := by
  simp only [isCharacteristicFG_iff, isCharacteristicEquilibrium_iff, mem_univ, forall_true_left,
    hasDerivWithinAt_univ]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ _ ↦ ⟨?_, ?_⟩⟩
  · exact ((hasDerivAt_const (0 : ℝ) p.1).unique (h 0).1).symm
  · exact ((hasDerivAt_const (0 : ℝ) p.2).unique (h 0).2).symm
  · rw [h1]; exact hasDerivAt_const _ _
  · rw [h2]; exact hasDerivAt_const _ _

private theorem eq_zero_or_second_eq_inv_d {d : ℕ} (hd : 1 ≤ d) {ν : ℝ} {p : ℝ × ℝ}
    (hp : IsCharacteristicEquilibrium d ν p) :
    p = (0, 0) ∨ (p.2 = 1 / (d : ℝ) ∧ (p.1 + ν / 2) ^ 2 = (ν ^ 2 - 4 / (d : ℝ)) / 4) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rcases p with ⟨F₀, G₀⟩; obtain ⟨h1, h2⟩ := hp
  have hfac : F₀ * (1 - (d : ℝ) * G₀) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp hfac with rfl | hG
  · left; ext <;> simp_all
  · right
    have hGval : G₀ = 1 / (d : ℝ) := by rw [eq_div_iff hd_pos.ne', mul_comm]; linarith
    refine ⟨hGval, ?_⟩; rw [hGval] at h1; linear_combination -h1

/-- Unique equilibrium `(0, 0)` when `0 ≤ ν < 2 / √d` (`1 ≤ d`). -/
theorem isCharacteristicEquilibrium_iff_of_lt {d : ℕ} (hd : 1 ≤ d) {ν : ℝ}
    (hν0 : 0 ≤ ν) (hν : ν < 2 / Real.sqrt d) (p : ℝ × ℝ) :
    IsCharacteristicEquilibrium d ν p ↔ p = (0, 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨fun hp ↦ ?_, fun hp ↦ by simp [hp, isCharacteristicEquilibrium_iff]⟩
  rcases eq_zero_or_second_eq_inv_d hd hp with h0 | ⟨_, hsq⟩
  · exact h0
  · exfalso; have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hmul : ν * Real.sqrt d < 2 := (lt_div_iff₀ hsqrt_pos).mp hν
    have hmul_nonneg : 0 ≤ ν * Real.sqrt d := mul_nonneg hν0 hsqrt_pos.le
    have hsq' : ν ^ 2 * Real.sqrt d ^ 2 < 4 := by
      calc ν ^ 2 * Real.sqrt d ^ 2 = (ν * Real.sqrt d) ^ 2 := by ring
        _ < 4 := by nlinarith
    rw [Real.sq_sqrt hd_pos.le] at hsq'
    have hν2 : ν ^ 2 < 4 / (d : ℝ) := (lt_div_iff₀ hd_pos).mpr hsq'
    linarith [sq_nonneg (p.1 + ν / 2)]

/-- Two equilibria `(0, 0)` and `(-ν / 2, 1 / d)` when `ν = 2 / √d` (`1 ≤ d`). -/
theorem isCharacteristicEquilibrium_iff_of_eq {d : ℕ} (hd : 1 ≤ d) {ν : ℝ}
    (hν : ν = 2 / Real.sqrt d) (p : ℝ × ℝ) :
    IsCharacteristicEquilibrium d ν p ↔ p = (0, 0) ∨ p = (-ν / 2, 1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hν2 : ν ^ 2 = 4 / (d : ℝ) := by rw [hν, div_pow, Real.sq_sqrt hd_pos.le]; ring
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases eq_zero_or_second_eq_inv_d hd hp with h0 | ⟨hG, hsq⟩
    · exact Or.inl h0
    · right; rw [hν2, sub_self, zero_div, sq_eq_zero_iff] at hsq; ext <;> [linarith; exact hG]
  · rintro (rfl | rfl)
    · simp [isCharacteristicEquilibrium_iff]
    · simp only [isCharacteristicEquilibrium_iff]
      have hmul : ν ^ 2 * (d : ℝ) = 4 := by rw [hν2, div_mul_cancel₀ _ hd_pos.ne']
      exact ⟨by field_simp [hd_pos.ne']; linarith, by field_simp [hd_pos.ne']; ring⟩

/-- Three equilibria `(0, 0)` and `((-ν ± √(ν^2 - 4 / d)) / 2, 1 / d)` when `ν > 2 / √d`
(`1 ≤ d`). -/
theorem isCharacteristicEquilibrium_iff_of_gt {d : ℕ} (hd : 1 ≤ d) {ν : ℝ}
    (hν : 2 / Real.sqrt d < ν) (p : ℝ × ℝ) :
    IsCharacteristicEquilibrium d ν p ↔
      p = (0, 0) ∨
      p = ((-ν + Real.sqrt (ν ^ 2 - 4 / (d : ℝ))) / 2, 1 / (d : ℝ)) ∨
      p = ((-ν - Real.sqrt (ν ^ 2 - 4 / (d : ℝ))) / 2, 1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hdisc : 0 < ν ^ 2 - 4 / (d : ℝ) := by
    have hsq' : 2 ^ 2 < (ν * Real.sqrt d) ^ 2 := by nlinarith [(div_lt_iff₀ hsqrt_pos).mp hν]
    rw [mul_pow, Real.sq_sqrt hd_pos.le] at hsq'; rw [sub_pos, div_lt_iff₀ hd_pos]; linarith
  set Δ := ν ^ 2 - 4 / (d : ℝ)
  have hsq : Real.sqrt Δ ^ 2 = ν ^ 2 - 4 / (d : ℝ) := Real.sq_sqrt hdisc.le
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases eq_zero_or_second_eq_inv_d hd hp with h0 | ⟨hG, hsq_p⟩
    · exact Or.inl h0
    · right
      have hsq' : (p.1 + ν / 2) ^ 2 = (Real.sqrt Δ / 2) ^ 2 := by
        rw [div_pow, hsq]; norm_num at hsq_p ⊢; exact hsq_p
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hp1 | hp1
      · left; ext <;> [linarith; exact hG]
      · right; ext <;> [linarith; exact hG]
  · rintro (rfl | rfl | rfl)
    · simp [isCharacteristicEquilibrium_iff]
    · exact ⟨by linear_combination -(1 / 4 : ℝ) * hsq, by field_simp [hd_pos.ne']; ring⟩
    · exact ⟨by linear_combination -(1 / 4 : ℝ) * hsq, by field_simp [hd_pos.ne']; ring⟩

/-- Unique equilibrium `(0, 0)` of `\eqref{FG4}` inside the physical half-plane `{G < 1 / d}`
(`1 ≤ d`). -/
theorem isCharacteristicEquilibrium_unique_in_halfPlane {d : ℕ} (hd : 1 ≤ d) {ν : ℝ} {p : ℝ × ℝ}
    (hpG : p.2 < 1 / (d : ℝ)) : IsCharacteristicEquilibrium d ν p ↔ p = (0, 0) := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ by simp [hp, isCharacteristicEquilibrium_iff]⟩
  rcases eq_zero_or_second_eq_inv_d hd hp with h0 | ⟨hG, _⟩
  · exact h0
  · linarith

/-- Jacobian matrix `[[-ν, -1], [1, 0]]` of `\eqref{FG4}` linearized at `(0, 0)`. -/
def plasmaOriginJacobian (ν : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.radonOscSubmatrix ν

@[simp, grind =]
theorem trace_plasmaOriginJacobian (ν : ℝ) : Matrix.trace (plasmaOriginJacobian ν) = -ν := by
  simp [plasmaOriginJacobian, Matrix.trace, Fin.sum_univ_two]

@[simp, grind =]
theorem det_plasmaOriginJacobian (ν : ℝ) : (plasmaOriginJacobian ν).det = 1 := by
  simp [plasmaOriginJacobian, Matrix.det_fin_two]

/-- Eigenvalue regime classification (`0 < ν < 2`, `ν = 2`, `ν > 2`) for the characteristic
polynomial `μ^2 + ν μ + 1 = 0` of `plasmaOriginJacobian ν` (`lines 332–338`). -/
theorem charPoly_root_classification {ν : ℝ} (_hν : 0 < ν) :
    (ν < 2 → ∀ μ : ℝ, μ ^ 2 + ν * μ + 1 ≠ 0) ∧
    (ν = 2 → ∀ μ : ℝ, μ ^ 2 + ν * μ + 1 = 0 ↔ μ = -1) ∧
    (2 < ν → ∀ μ : ℝ, μ ^ 2 + ν * μ + 1 = 0 ↔
      μ = (-ν + Real.sqrt (ν ^ 2 - 4)) / 2 ∨ μ = (-ν - Real.sqrt (ν ^ 2 - 4)) / 2) := by
  refine ⟨fun hlt μ hroot ↦ ?_, fun heq μ ↦ ?_, fun hgt μ ↦ ?_⟩
  · have hsq : (μ + ν / 2) ^ 2 + (4 - ν ^ 2) / 4 = 0 := by linear_combination hroot
    nlinarith [sq_nonneg (μ + ν / 2)]
  · rw [heq]; refine ⟨fun hroot ↦ ?_, fun h ↦ by subst h; ring⟩
    linarith [sq_eq_zero_iff.mp (show (μ + 1) ^ 2 = 0 by linear_combination hroot)]
  · have hsq : Real.sqrt (ν ^ 2 - 4) ^ 2 = ν ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    refine ⟨fun hroot ↦ ?_, fun h ↦ ?_⟩
    · have h1 : (μ + ν / 2) ^ 2 = (Real.sqrt (ν ^ 2 - 4) / 2) ^ 2 := by
        rw [div_pow, hsq]; linear_combination hroot
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h2 | h2 <;> [left; right] <;> linarith
    · rcases h with rfl | rfl <;> linear_combination (1 / 4 : ℝ) * hsq

end EquilibriaAndLinearization

/-! ### 3. Local Exponential Stability of `(0, 0)` — Lemma 1 -/

section LocalStability

private theorem local_lyap_ineq {d : ℕ} {ν : ℝ} (hν : 0 < ν) {F G : ℝ → ℝ} {t : ℝ}
    (hball : F t ^ 2 + G t ^ 2 ≤
      (min 1 ((ν / (1 + ν ^ 2)) /
        (4 * (2 + (ν / (1 + ν ^ 2)) + (2 + (ν / (1 + ν ^ 2))) * (d : ℝ))))) ^ 2) :
    let α := ν / (1 + ν ^ 2);
    -(2 * ν - α) * F t ^ 2 - α * G t ^ 2 - α * ν * F t * G t -
      2 * F t ^ 3 - α * (1 + (d : ℝ)) * F t ^ 2 * G t - 2 * (d : ℝ) * F t * G t ^ 2 ≤
      -(α / 6) * (F t ^ 2 + G t ^ 2 + α * F t * G t) := by
  intro α
  have hα_pos : 0 < α := div_pos hν (by positivity)
  have hαν_le_one : α * ν ≤ 1 :=
    (show α * ν = ν ^ 2 / (1 + ν ^ 2) by simp only [α]; ring) ▸
      (div_le_one (by positivity)).mpr (by linarith)
  set K : ℝ := 2 + α + (2 + α) * (d : ℝ)
  have hK_pos : 0 < K := by positivity
  set δ : ℝ := min 1 (α / (4 * K))
  have hKδ : K * δ ≤ α / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
  have hcross : |α * F t * G t| ≤ (1 / 2) * (F t ^ 2 + G t ^ 2) := by
    have h1 : |α * F t * G t| = α * |F t| * |G t| := by rw [abs_mul, abs_mul, abs_of_pos hα_pos]
    have hα_le_half : α ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [sq_nonneg (ν - 1)]
    nlinarith [sq_nonneg (|F t| - |G t|), sq_abs (F t), sq_abs (G t)]
  have hV_upper : F t ^ 2 + G t ^ 2 + α * F t * G t ≤ (3 / 2) * (F t ^ 2 + G t ^ 2) := by
    linarith [(abs_le.mp hcross).2]
  have hδ_nonneg : 0 ≤ δ := le_min zero_le_one (by positivity)
  have hF_abs : |F t| ≤ δ :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (G t)]) hδ_nonneg)
  have hG_abs : |G t| ≤ δ :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (F t)]) hδ_nonneg)
  have hquad : (α / 2) * (F t ^ 2 + G t ^ 2) ≤
      (2 * ν - α) * F t ^ 2 + α * G t ^ 2 + α * ν * F t * G t := by
    have ham : |α * ν * F t * G t| ≤ (α / 2) * G t ^ 2 + (α * ν ^ 2 / 2) * F t ^ 2 := by
      have h1 : |α * ν * F t * G t| = α * (|G t| * (ν * |F t|)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_pos hν]; ring
      have h2 := two_mul_le_add_sq |G t| (ν * |F t|)
      rw [sq_abs, mul_pow, sq_abs] at h2; nlinarith
    have hα_le_ν : α ≤ ν := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg ν])
    have hαν2 : α * ν ^ 2 / 2 * F t ^ 2 ≤ ν / 2 * F t ^ 2 := by
      have : α * ν ^ 2 ≤ ν := by nlinarith
      nlinarith [sq_nonneg (F t)]
    have ham1 := (abs_le.mp ham).1; nlinarith [sq_nonneg (F t)]
  have hcub : |2 * F t ^ 3 + α * (1 + (d : ℝ)) * F t ^ 2 * G t +
      2 * (d : ℝ) * F t * G t ^ 2| ≤ (α / 4) * (F t ^ 2 + G t ^ 2) := by
    have htri := (abs_add_le (2 * F t ^ 3 + α * (1 + (d : ℝ)) * F t ^ 2 * G t)
      (2 * (d : ℝ) * F t * G t ^ 2)).trans
      (add_le_add_left (abs_add_le (2 * F t ^ 3) (α * (1 + (d : ℝ)) * F t ^ 2 * G t)) _)
    have h2 : |2 * F t ^ 3| = 2 * |F t| * F t ^ 2 := by
      rw [show 2 * F t ^ 3 = 2 * F t * F t ^ 2 by ring, abs_mul, abs_mul,
        abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg (F t))]
    have ha : |α * (1 + (d : ℝ)) * F t ^ 2 * G t| = α * (1 + (d : ℝ)) * |G t| * F t ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg (F t))]; ring
    have hd3 : |2 * (d : ℝ) * F t * G t ^ 2| = 2 * (d : ℝ) * |F t| * G t ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg (G t))]
    have hc1 : 0 ≤ α * (1 + (d : ℝ)) := mul_nonneg hα_pos.le (by positivity)
    have hc2 : 0 ≤ 2 * (d : ℝ) := mul_nonneg zero_le_two (Nat.cast_nonneg d)
    have hF3 : |F t| * F t ^ 2 ≤ δ * (F t ^ 2 + G t ^ 2) :=
      (mul_le_mul_of_nonneg_right hF_abs (sq_nonneg (F t))).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg (G t))) hδ_nonneg)
    have hGF2 : |G t| * F t ^ 2 ≤ δ * (F t ^ 2 + G t ^ 2) :=
      (mul_le_mul_of_nonneg_right hG_abs (sq_nonneg (F t))).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg (G t))) hδ_nonneg)
    have hFG2 : |F t| * G t ^ 2 ≤ δ * (F t ^ 2 + G t ^ 2) :=
      (mul_le_mul_of_nonneg_right hF_abs (sq_nonneg (G t))).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg (F t))) hδ_nonneg)
    have ht1 : 2 * |F t| * F t ^ 2 ≤ 2 * δ * (F t ^ 2 + G t ^ 2) := by linarith
    have ht2 : α * (1 + (d : ℝ)) * |G t| * F t ^ 2 ≤
        α * (1 + (d : ℝ)) * δ * (F t ^ 2 + G t ^ 2) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hGF2 hc1
    have ht3 : 2 * (d : ℝ) * |F t| * G t ^ 2 ≤ 2 * (d : ℝ) * δ * (F t ^ 2 + G t ^ 2) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hFG2 hc2
    calc |2 * F t ^ 3 + α * (1 + (d : ℝ)) * F t ^ 2 * G t + 2 * (d : ℝ) * F t * G t ^ 2|
        ≤ 2 * |F t| * F t ^ 2 + α * (1 + (d : ℝ)) * |G t| * F t ^ 2 +
            2 * (d : ℝ) * |F t| * G t ^ 2 := by linarith
      _ ≤ (K * δ) * (F t ^ 2 + G t ^ 2) := by
            have : 2 * δ * (F t ^ 2 + G t ^ 2) + α * (1 + (d : ℝ)) * δ * (F t ^ 2 + G t ^ 2) +
                2 * (d : ℝ) * δ * (F t ^ 2 + G t ^ 2) = (K * δ) * (F t ^ 2 + G t ^ 2) := by
              simp only [K]; ring
            linarith
      _ ≤ (α / 4) * (F t ^ 2 + G t ^ 2) := by gcongr
  have hcub1 := (abs_le.mp hcub).1
  have hV_scale := mul_le_mul_of_nonneg_left hV_upper (by positivity : 0 ≤ α / 6)
  have hV_eq : (α / 6) * (3 / 2 * (F t ^ 2 + G t ^ 2)) = (α / 4) * (F t ^ 2 + G t ^ 2) := by ring
  linarith

/-- **Lemma 1**: local exponential stability of the equilibrium `(0, 0)` for
system `\eqref{FG4}` on `[0, ∞)` for any `d ≥ 1` and `ν > 0`. -/
theorem exists_local_exp_stability_origin {d : ℕ} (_hd : 1 ≤ d) {ν : ℝ} (hν : 0 < ν) :
    ∃ δ > 0, ∃ c > 0, ∃ C > 0, ∀ {F G : ℝ → ℝ},
      IsCharacteristicFG d ν F G (Ici 0) →
      F 0 ^ 2 + G 0 ^ 2 < δ ^ 2 →
      (∀ t ∈ Ici 0, F t ^ 2 + G t ^ 2 ≤ C * (F 0 ^ 2 + G 0 ^ 2) * Real.exp (-c * t)) ∧
      Tendsto (fun t ↦ (F t, G t)) atTop (𝓝 (0, 0)) := by
  set α : ℝ := ν / (1 + ν ^ 2)
  have hα_pos : 0 < α := div_pos hν (by positivity)
  set K : ℝ := 2 + α + (2 + α) * (d : ℝ)
  set δ : ℝ := min 1 (α / (4 * K))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hα_pos (by positivity))
  refine ⟨δ / 2, half_pos hδ_pos, α / 6, by positivity, 3, by norm_num, fun {F G} hFG hinit ↦ ?_⟩
  let V : ℝ → ℝ := fun t ↦ F t ^ 2 + G t ^ 2 + α * F t * G t
  have hcross : ∀ t : ℝ, |α * F t * G t| ≤ (1 / 2) * (F t ^ 2 + G t ^ 2) := fun t ↦ by
    have h1 : |α * F t * G t| = α * |F t| * |G t| := by rw [abs_mul, abs_mul, abs_of_pos hα_pos]
    have hα_le_half : α ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [sq_nonneg (ν - 1)]
    nlinarith [sq_nonneg (|F t| - |G t|), sq_abs (F t), sq_abs (G t)]
  have hV_lower : ∀ t : ℝ, (1 / 2) * (F t ^ 2 + G t ^ 2) ≤ V t :=
    fun t ↦ by linarith [(abs_le.mp (hcross t)).1]
  have hV_upper : ∀ t : ℝ, V t ≤ (3 / 2) * (F t ^ 2 + G t ^ 2) :=
    fun t ↦ by linarith [(abs_le.mp (hcross t)).2]
  have hV_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt V
      (-(2 * ν - α) * F t ^ 2 - α * G t ^ 2 - α * ν * F t * G t -
        2 * F t ^ 3 - α * (1 + (d : ℝ)) * F t ^ 2 * G t - 2 * (d : ℝ) * F t * G t ^ 2)
      (Ici 0) t := fun t ht ↦
    ((((hFG t ht).1.pow 2).add ((hFG t ht).2.pow 2)).add
      (((hFG t ht).1.const_mul α).mul (hFG t ht).2)).congr_deriv (by ring)
  have hstay : ∀ t ∈ Ici 0, F t ^ 2 + G t ^ 2 ≤ δ ^ 2 := by
    by_contra hnot; push Not at hnot; obtain ⟨T, hT0, hTgt⟩ := hnot
    have hcont : ContinuousOn (fun t ↦ F t ^ 2 + G t ^ 2) (Icc 0 T) :=
      ContinuousOn.add
        (ContinuousOn.pow (fun t ht ↦
          ((hFG t (Icc_subset_Ici_self ht)).1.mono Icc_subset_Ici_self).continuousWithinAt) 2)
        (ContinuousOn.pow (fun t ht ↦
          ((hFG t (Icc_subset_Ici_self ht)).2.mono Icc_subset_Ici_self).continuousWithinAt) 2)
    let S₀ : Set ℝ := {t ∈ Icc 0 T | δ ^ 2 ≤ F t ^ 2 + G t ^ 2}
    have hS₀_closed : IsClosed S₀ := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS₀_bdd : BddBelow S₀ := ⟨0, fun _ hx ↦ hx.1.1⟩
    set t_star := sInf S₀
    have ht_star_mem : t_star ∈ S₀ := hS₀_closed.csInf_mem ⟨T, ⟨hT0, le_rfl⟩, hTgt.le⟩ hS₀_bdd
    have hball_star : ∀ s ∈ Icc 0 t_star, F s ^ 2 + G s ^ 2 ≤ δ ^ 2 := by
      intro s hs; rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · by_cases ht0 : t_star = 0
        · rw [ht0]; linarith [sq_nonneg δ]
        · have ht_pos : 0 < t_star := lt_of_le_of_ne hs.1 (Ne.symm ht0)
          have hsub_star : Ico 0 t_star ⊆ Icc 0 T :=
            Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht_star_mem.1.2)
          have hne : NeBot (𝓝[Ico 0 t_star] t_star) := mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ico ht_pos.ne]; exact right_mem_Icc.mpr ht_pos.le)
          refine le_of_tendsto ((hcont t_star ht_star_mem.1).mono_left
            (nhdsWithin_mono t_star hsub_star)) (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
          by_contra hgt; push Not at hgt
          exact absurd (csInf_le hS₀_bdd ⟨hsub_star hx, hgt.le⟩) (not_le_of_gt hx.2)
      · by_contra hgt; push Not at hgt
        exact absurd (csInf_le hS₀_bdd ⟨⟨hs.1, hlt.le.trans ht_star_mem.1.2⟩, hgt.le⟩)
          (not_le_of_gt hlt)
    have hV_anti : AntitoneOn V (Icc 0 t_star) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos ordConnected_Icc
        (fun s hs ↦ (hV_deriv s (Icc_subset_Ici_self
          (⟨hs.1, hs.2.trans ht_star_mem.1.2⟩ : s ∈ Icc 0 T))).mono
          (Icc_subset_Ici_self.trans fun _ hx ↦ hx)) (fun s hs ↦ ?_)
      have hV_nonneg : 0 ≤ V s := le_trans (by positivity) (hV_lower s)
      have h1 := local_lyap_ineq hν (F := F) (G := G) (t := s) (hball_star s hs); nlinarith
    have hV_le0 := hV_anti ⟨le_rfl, ht_star_mem.1.1⟩ ⟨ht_star_mem.1.1, le_rfl⟩ ht_star_mem.1.1
    have h1 := hV_lower t_star; have h2 := hV_upper 0; have h3 := ht_star_mem.2; nlinarith
  have hV_exp : ∀ t ∈ Ici 0, V t ≤ V 0 * Real.exp (-(α / 6) * t) := by
    let W : ℝ → ℝ := fun t ↦ V t * Real.exp ((α / 6) * t)
    let W' : ℝ → ℝ := fun t ↦
      (-(2 * ν - α) * F t ^ 2 - α * G t ^ 2 - α * ν * F t * G t -
        2 * F t ^ 3 - α * (1 + (d : ℝ)) * F t ^ 2 * G t - 2 * (d : ℝ) * F t * G t ^ 2 +
        (α / 6) * V t) * Real.exp ((α / 6) * t)
    have hW_anti : AntitoneOn W (Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (f' := W') ordConnected_Ici
        (fun t ht ↦ ((hV_deriv t ht).mul
          ((hasDerivWithinAt_id t (Ici 0)).const_mul (α / 6)).exp).congr_deriv (by simp [W']; ring))
        (fun t ht ↦ by
          have := local_lyap_ineq hν (F := F) (G := G) (t := t) (hstay t ht); dsimp only [W']
          nlinarith [Real.exp_pos ((α / 6) * t)])
    intro t ht; have hW_le := hW_anti (le_rfl : (0 : ℝ) ≤ 0) ht ht
    simp only [W, mul_zero, Real.exp_zero, mul_one] at hW_le
    calc V t = (V t * Real.exp ((α / 6) * t)) * Real.exp (-(α / 6) * t) := by
          rw [mul_assoc, ← Real.exp_add,
            show (α / 6) * t + -(α / 6) * t = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ V 0 * Real.exp (-(α / 6) * t) := mul_le_mul_of_nonneg_right hW_le (Real.exp_pos _).le
  have hbound : ∀ t ∈ Ici 0,
      F t ^ 2 + G t ^ 2 ≤ 3 * (F 0 ^ 2 + G 0 ^ 2) * Real.exp (-(α / 6) * t) := fun t ht ↦ by
    have hexp_nonneg : 0 ≤ Real.exp (-(α / 6) * t) := (Real.exp_pos _).le
    have h1 := hV_lower t; have h2 := hV_exp t ht; have h3 := hV_upper 0; nlinarith
  have hlim_rhs : Tendsto (fun t ↦ 3 * (F 0 ^ 2 + G 0 ^ 2) * Real.exp (-(α / 6) * t))
      atTop (𝓝 0) := by
    have hlin := Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (by positivity : (0 : ℝ) < α / 6)) (tendsto_id : Tendsto id atTop atTop)
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (3 * (F 0 ^ 2 + G 0 ^ 2))
  have hlim_sq : Tendsto (fun t ↦ F t ^ 2 + G t ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0))
      hlim_rhs (eventually_of_mem (Ici_mem_atTop 0) fun _ _ ↦ by positivity)
      (eventually_of_mem (Ici_mem_atTop 0) fun t ht ↦ hbound t ht)
  have hcomp_lim : ∀ (g : ℝ → ℝ), (∀ t : ℝ, g t ^ 2 ≤ F t ^ 2 + G t ^ 2) →
      Tendsto g atTop (𝓝 0) := fun g hg ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0))
      (by simpa using hlim_sq.sqrt)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hg t)
  exact ⟨hbound, (hcomp_lim F fun t ↦ le_add_of_nonneg_right (sq_nonneg _)).prodMk_nhds
    (hcomp_lim G fun t ↦ le_add_of_nonneg_left (sq_nonneg _))⟩

end LocalStability

/-! ### 4. Lyapunov Derivative, Monotonicity & Sublevel Bounds — Lemma 2 -/

section LyapunovBounds

/-- **Lemma 2 (`\label{L2}`, `\eqref{Lyap}`)**: exact derivative of `lyapunovPhi d (G t) (F t)`
along `\eqref{FG4}` in `{G < 1 / d}` (`1 ≤ d`). -/
theorem hasDerivWithinAt_lyapunovPhi {d : ℕ} (hd : 1 ≤ d) {ν : ℝ} {F G : ℝ → ℝ} {J : Set ℝ}
    (hFG : IsCharacteristicFG d ν F G J) {t : ℝ} (ht : t ∈ J) (hG : G t < 1 / (d : ℝ)) :
    HasDerivWithinAt (fun τ ↦ lyapunovPhi d (G τ) (F τ))
      (-2 * ν * F t ^ 2 / (1 - (d : ℝ) * G t) ^ ((2 : ℝ) / (d : ℝ))) J t := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨hFt, hGt⟩ := hFG t ht
  have hu_pos : 0 < 1 - (d : ℝ) * G t := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp hG)
  have hu_deriv : HasDerivWithinAt (fun τ ↦ 1 - (d : ℝ) * G τ)
      (-(d : ℝ) * F t * (1 - (d : ℝ) * G t)) J t :=
    ((hasDerivWithinAt_const t J (1 : ℝ)).sub (hGt.const_mul (d : ℝ))).congr_deriv (by ring)
  by_cases hd2 : d = 2
  · subst hd2
    rw [show (fun τ ↦ lyapunovPhi 2 (G τ) (F τ)) =
      fun τ ↦ (2 * F τ ^ 2 + Real.log (1 - 2 * G τ) * (1 - 2 * G τ) + 1) /
        (2 * (1 - 2 * G τ)) from funext fun τ ↦ lyapunovPhi_two_eq (G τ) (F τ)]
    have hu2 : 0 < 1 - 2 * G t := by norm_num at hu_pos; linarith
    have hu2_deriv : HasDerivWithinAt (fun τ ↦ 1 - 2 * G τ)
        (-2 * F t * (1 - 2 * G t)) J t := by simpa only [Nat.cast_ofNat] using hu_deriv
    have hF2 := ((hFt.pow 2).const_mul 2).congr_deriv
      (show 2 * (2 * F t ^ 1 * (-F t ^ 2 - G t - ν * F t)) =
        2 * (2 * F t * (-F t ^ 2 - G t - ν * F t)) by ring)
    refine (((hF2.fun_add ((hu2_deriv.log hu2.ne').fun_mul hu2_deriv)).add_const 1).div
      (hu2_deriv.const_mul 2) (by linarith)).congr_deriv ?_
    norm_num; field_simp [hu2.ne']; ring
  · rw [show (fun τ ↦ lyapunovPhi d (G τ) (F τ)) =
      fun τ ↦ (((d : ℝ) - 2) * F τ ^ 2 - 2 * G τ + 1) /
        (((d : ℝ) - 2) * (1 - (d : ℝ) * G τ) ^ ((2 : ℝ) / (d : ℝ))) from
      funext fun τ ↦ lyapunovPhi_ne_two_eq hd2 (G τ) (F τ)]
    have hd2_ne : (d : ℝ) - 2 ≠ 0 := fun h ↦ hd2 (Nat.cast_injective (sub_eq_zero.mp h))
    set p : ℝ := (2 : ℝ) / (d : ℝ)
    have hnum1 := ((hFt.pow 2).const_mul ((d : ℝ) - 2)).congr_deriv
      (show ((d : ℝ) - 2) * (2 * F t ^ 1 * (-F t ^ 2 - G t - ν * F t)) =
        ((d : ℝ) - 2) * (2 * F t * (-F t ^ 2 - G t - ν * F t)) by ring)
    have hpow_ne : (1 - (d : ℝ) * G t) ^ p ≠ 0 := (Real.rpow_pos_of_pos hu_pos p).ne'
    refine (((hnum1.fun_sub (hGt.const_mul 2)).add_const 1).div
      ((hu_deriv.rpow_const (Or.inl hu_pos.ne')).const_mul ((d : ℝ) - 2))
      (mul_ne_zero hd2_ne hpow_ne)).congr_deriv ?_
    have hp_mul : p * (-(d : ℝ)) = -2 := by dsimp only [p]; field_simp [hd_pos.ne']
    rw [Real.rpow_sub_one hu_pos.ne']
    have hden_simp : ((d : ℝ) - 2) * (-(d : ℝ) * F t * (1 - (d : ℝ) * G t) * p *
        ((1 - (d : ℝ) * G t) ^ p / (1 - (d : ℝ) * G t))) =
        -2 * F t * (((d : ℝ) - 2) * (1 - (d : ℝ) * G t) ^ p) := by
      calc ((d : ℝ) - 2) * (-(d : ℝ) * F t * (1 - (d : ℝ) * G t) * p *
              ((1 - (d : ℝ) * G t) ^ p / (1 - (d : ℝ) * G t)))
          = ((d : ℝ) - 2) * ((p * -(d : ℝ)) * F t *
              ((1 - (d : ℝ) * G t) * ((1 - (d : ℝ) * G t) ^ p / (1 - (d : ℝ) * G t)))) := by ring
        _ = -2 * F t * (((d : ℝ) - 2) * (1 - (d : ℝ) * G t) ^ p) := by
              rw [mul_div_cancel₀ _ hu_pos.ne', hp_mul]; ring
    rw [hden_simp]; simp only [Pi.pow_apply]; field_simp [hd2_ne, hpow_ne]; ring

/-- Monotonicity (`AntitoneOn`) of `lyapunovPhi d (G t) (F t)` along `\eqref{FG4}` in `{G < 1 / d}`
for `1 ≤ d` and `0 ≤ ν`. -/
theorem antitoneOn_lyapunovPhi {d : ℕ} (hd : 1 ≤ d) {ν : ℝ} (hν : 0 ≤ ν) {J : Set ℝ}
    (hJ : J.OrdConnected) {F G : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G J)
    (hG : ∀ t ∈ J, G t < 1 / (d : ℝ)) :
    AntitoneOn (fun t ↦ lyapunovPhi d (G t) (F t)) J := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine antitoneOn_of_hasDerivWithinAt_nonpos hJ
    (fun t ht ↦ hasDerivWithinAt_lyapunovPhi hd hFG ht (hG t ht)) (fun t ht ↦ ?_)
  have hu_pos : 0 < 1 - (d : ℝ) * G t := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp (hG t ht))
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (F t)])
    (Real.rpow_pos_of_pos hu_pos _).le

/-- **Lemma 2**: strict decrease of `lyapunovPhi d (G t) (F t)` on `[a, b]`
whenever `0 < ν`, `a < b`, and `(F a, G a) ≠ (0, 0)`. -/
theorem lyapunovPhi_strict_anti_of_ne_zero {d : ℕ} (hd : 1 ≤ d) {ν : ℝ} (hν : 0 < ν) {J : Set ℝ}
    (hJ : J.OrdConnected) {F G : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G J)
    (hG : ∀ t ∈ J, G t < 1 / (d : ℝ)) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a < b)
    (hinit : F a ≠ 0 ∨ G a ≠ 0) :
    lyapunovPhi d (G b) (F b) < lyapunovPhi d (G a) (F a) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hanti := antitoneOn_lyapunovPhi hd hν.le hJ hFG hG
  refine (lt_or_eq_of_le (hanti ha hb hab.le)).resolve_right fun heq ↦ ?_
  have hsub : Icc a b ⊆ J := hJ.out ha hb
  have hF0 : ∀ s ∈ Ioo a b, F s = 0 := fun s hs ↦ by
    have hsJ : s ∈ J := hsub (Ioo_subset_Icc_self hs)
    have hd1 : HasDerivAt (fun t ↦ lyapunovPhi d (G t) (F t)) 0 s :=
      (hasDerivAt_const s _).congr_of_eventuallyEq (eventually_nhds_iff.mpr ⟨Ioo a b, fun x hx ↦ by
        linarith [hanti ha (hsub (Ioo_subset_Icc_self hx)) hx.1.le,
          hanti (hsub (Ioo_subset_Icc_self hx)) hb hx.2.le], isOpen_Ioo, hs⟩)
    have hd2 := (hasDerivWithinAt_lyapunovPhi hd hFG hsJ (hG s hsJ)).hasDerivAt
      (mem_nhds_iff.mpr ⟨Ioo a b, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, hs⟩)
    have hnum : -2 * ν * F s ^ 2 = 0 := (div_eq_zero_iff.mp (hd1.unique hd2).symm).resolve_right
      (Real.rpow_pos_of_pos (sub_pos.mpr ((lt_div_iff₀' hd_pos).mp (hG s hsJ))) _).ne'
    exact sq_eq_zero_iff.mp (by rcases mul_eq_zero.mp hnum with h | h <;> [linarith; exact h])
  have hG0 : ∀ s ∈ Ioo a b, G s = 0 := fun s hs ↦ by
    have h0 := ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (eventually_nhds_iff.mpr ⟨Ioo a b, hF0, isOpen_Ioo, hs⟩)).unique
      ((hFG s (hsub (Ioo_subset_Icc_self hs))).1.hasDerivAt
        (mem_nhds_iff.mpr ⟨Ioo a b, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, hs⟩))
    rw [hF0 s hs] at h0; linarith
  have : NeBot (𝓝[Ioo a b] a) := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo hab.ne]; exact left_mem_Icc.mpr hab.le)
  have hlim : ∀ {f : ℝ → ℝ}, ContinuousWithinAt f J a → (∀ s ∈ Ioo a b, f s = 0) → f a = 0 :=
    fun hf h0 ↦ tendsto_nhds_unique
      ((hf.mono hsub).mono_left (nhdsWithin_mono a Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (h0 s hs).symm))
  exact hinit.elim (fun h ↦ h (hlim (hFG a ha).1.continuousWithinAt hF0))
    (fun h ↦ h (hlim (hFG a ha).2.continuousWithinAt hG0))

/-- Boundary amplification bounds `\eqref{M1}` on `radonWeightS` from `G_- ≤ G(t) ≤ G_+ < 1 / d`. -/
theorem radonWeightS_bounds_of_G_bounds {d : ℕ} (hd : 1 ≤ d) {ν : ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J) {F G intF : ℝ → ℝ}
    (hFG : IsCharacteristicFG d ν F G J)
    (hintF : ∀ t ∈ J, HasDerivWithinAt intF (F t) J t) (hintF0 : intF 0 = 0)
    (hG0 : G 0 < 1 / (d : ℝ)) {GMinus GPlus : ℝ} (hGPlus : GPlus < 1 / (d : ℝ))
    {t : ℝ} (ht : t ∈ J) (hlo : GMinus ≤ G t) (hhi : G t ≤ GPlus) :
    0 < mFactor d GPlus (G 0) ∧
      mFactor d GPlus (G 0) ≤ radonWeightS d intF t ∧
      radonWeightS d intF t ≤ mFactor d GMinus (G 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden0 : 0 < 1 - (d : ℝ) * G 0 := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp hG0)
  have hnumPlus : 0 < 1 - (d : ℝ) * GPlus := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp hGPlus)
  have hq_pos : 0 < (1 - (d : ℝ) * GPlus) / (1 - (d : ℝ) * G 0) := div_pos hnumPlus hden0
  have hq_lo : (1 - (d : ℝ) * GPlus) / (1 - (d : ℝ) * G 0) ≤
      (1 - (d : ℝ) * G t) / (1 - (d : ℝ) * G 0) := by gcongr
  have hq_hi : (1 - (d : ℝ) * G t) / (1 - (d : ℝ) * G 0) ≤
      (1 - (d : ℝ) * GMinus) / (1 - (d : ℝ) * G 0) := by gcongr
  rw [(radonWeightS_eq_mFactor hd hJ h0 hFG hintF hintF0 hG0 ht).2, mFactor_eq]
  exact ⟨Real.rpow_pos_of_pos hq_pos _, Real.rpow_le_rpow hq_pos.le hq_lo (by positivity),
    Real.rpow_le_rpow (hq_pos.le.trans hq_lo) hq_hi (by positivity)⟩

/-- **Lemma 2 sublevel bounds (`\label{L2}`, `\eqref{M1}`)**: for `d ≥ 2`, `ν ≥ 0`, and
`G(0) < 1 / d`, any forward trajectory in `{G < 1 / d}` satisfies uniform lower bounds
`G_- ≤ G(t)`, energy bounds `F(t)^2 ≤ fMaxSq` (and `F(t)^2 ≤ maxFSqBound d (G 0) (F 0)`
for all `G(t) < 1 / d` when `d > 2`), and upper bounds `G(t) ≤ G_+ < 1 / 2` for `d = 2`. -/
theorem lyapunovPhi_sublevel_bounds {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hν : 0 ≤ ν) {J : Set ℝ}
    (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J) {F G : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G J)
    (hG0 : G 0 < 1 / (d : ℝ)) :
    ∃ GMinus fMaxSq : ℝ,
      (∀ t ∈ J, 0 ≤ t →
        GMinus ≤ G t ∧ F t ^ 2 ≤ fMaxSq ∧
        (2 < d → F t ^ 2 ≤ maxFSqBound d (G 0) (F 0))) ∧
      (d = 2 → ∃ GPlus < 1 / (2 : ℝ), ∀ t ∈ J, 0 ≤ t → G t ≤ GPlus) := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hG_inv : ∀ t ∈ J, G t < 1 / (d : ℝ) := fun t ht ↦ (G_lt_inv_d_iff hd1 hJ h0 hFG ht).mpr hG0
  have hanti := antitoneOn_lyapunovPhi hd1 hν hJ hFG hG_inv
  set C₀ := lyapunovPhi d (G 0) (F 0)
  by_cases hd2 : d = 2
  · subst hd2
    have hsplit2 : ∀ Gv Fv : ℝ, 0 < 1 - 2 * Gv →
        lyapunovPhi 2 Gv Fv =
          Fv ^ 2 / (1 - 2 * Gv) + (1 / 2) * (Real.log (1 - 2 * Gv) + (1 - 2 * Gv)⁻¹) :=
      fun Gv Fv hu ↦ by simp only [lyapunovPhi_two_eq]; field_simp [hu.ne']; ring
    have hu0 : 0 < 1 - 2 * G 0 := by have := hG_inv 0 h0; norm_num at this; linarith
    have hC₀_ge : 1 / 2 ≤ C₀ := by
      have h1 := log_add_inv_ge hu0
      have h2 : 0 ≤ (1 / Real.sqrt (1 - 2 * G 0) - 1) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ F 0 ^ 2 / (1 - 2 * G 0) := div_nonneg (sq_nonneg _) hu0.le
      have h4 : C₀ = F 0 ^ 2 / (1 - 2 * G 0) +
          (1 / 2) * (Real.log (1 - 2 * G 0) + (1 - 2 * G 0)⁻¹) := hsplit2 _ _ hu0
      linarith
    set uMax := Real.exp (2 * C₀)
    set rMax := 1 + Real.sqrt (2 * C₀ - 1)
    set uMin := (rMax ^ 2)⁻¹
    refine ⟨(1 - uMax) / 2, C₀ * uMax, fun t ht ht0 ↦ ?_, fun _ ↦ ⟨(1 - uMin) / 2, ?_, ?_⟩⟩
    · have hu : 0 < 1 - 2 * G t := by have := hG_inv t ht; norm_num at this; linarith
      have hphi := hanti h0 ht ht0; dsimp only at hphi; rw [hsplit2 _ _ hu] at hphi
      have hlog_ge : 1 ≤ Real.log (1 - 2 * G t) + (1 - 2 * G t)⁻¹ := by
        linarith [log_add_inv_ge hu, sq_nonneg (1 / Real.sqrt (1 - 2 * G t) - 1)]
      have hF_div : F t ^ 2 / (1 - 2 * G t) ≤ C₀ := by linarith
      have hu_le : 1 - 2 * G t ≤ uMax := by
        have : 0 ≤ F t ^ 2 / (1 - 2 * G t) := div_nonneg (sq_nonneg _) hu.le
        exact (Real.log_le_iff_le_exp hu).mp (by linarith [inv_pos.mpr hu])
      refine ⟨by linarith, ?_, fun hlt ↦ by omega⟩
      calc F t ^ 2 = (F t ^ 2 / (1 - 2 * G t)) * (1 - 2 * G t) := (div_mul_cancel₀ _ hu.ne').symm
        _ ≤ C₀ * uMax := mul_le_mul hF_div hu_le hu.le (by linarith)
    · have : 0 < uMin := inv_pos.mpr (sq_pos_of_pos (by positivity : 0 < rMax)); linarith
    · intro t ht ht0
      have hu : 0 < 1 - 2 * G t := by have := hG_inv t ht; norm_num at this; linarith
      have hphi := hanti h0 ht ht0; dsimp only at hphi; rw [hsplit2 _ _ hu] at hphi
      have h1 : 0 ≤ F t ^ 2 / (1 - 2 * G t) := div_nonneg (sq_nonneg _) hu.le
      have hsq_le : (1 / Real.sqrt (1 - 2 * G t) - 1) ^ 2 ≤ 2 * C₀ - 1 := by
        linarith [log_add_inv_ge hu]
      have habs_le : 1 / Real.sqrt (1 - 2 * G t) - 1 ≤ Real.sqrt (2 * C₀ - 1) :=
        (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hsq_le))
      have hinv_le : (Real.sqrt (1 - 2 * G t))⁻¹ ≤ rMax := by
        rw [one_div] at habs_le; simp only [rMax]; linarith
      have hsq_inv : (1 - 2 * G t)⁻¹ ≤ rMax ^ 2 := by
        have hsq' : (Real.sqrt (1 - 2 * G t))⁻¹ ^ 2 ≤ rMax ^ 2 := by
          nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (1 - 2 * G t))]
        rwa [inv_pow, Real.sq_sqrt hu.le] at hsq'
      have hu_ge : uMin ≤ 1 - 2 * G t := by simpa only [uMin] using inv_le_of_inv_le₀ hu hsq_inv
      linarith
  · have hd_gt2 : 2 < d := Nat.lt_of_le_of_ne hd (Ne.symm hd2)
    have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := sub_pos.mpr (Nat.ofNat_lt_cast.mpr hd_gt2)
    have h12G : ∀ Gv : ℝ, (2 / (d : ℝ)) * (1 - (d : ℝ) * Gv) ≤ 1 - 2 * Gv := fun Gv ↦ by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]; nlinarith
    have hnum_le : ∀ Gv Fv : ℝ, Gv < 1 / (d : ℝ) →
        ((d : ℝ) - 2) * Fv ^ 2 - 2 * Gv + 1 ≤
          ((d : ℝ) - 2) * lyapunovPhi d Gv Fv * (1 - (d : ℝ) * Gv) ^ ((2 : ℝ) / (d : ℝ)) := by
      intro Gv Fv hGv
      have hu : 0 < 1 - (d : ℝ) * Gv := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp hGv)
      have hpow_pos := Real.rpow_pos_of_pos hu ((2 : ℝ) / (d : ℝ))
      rw [lyapunovPhi_ne_two_eq hd2]; field_simp [hd2_pos.ne', hpow_pos.ne']; exact le_rfl
    have hC₀_pos : 0 < C₀ := by
      have hu0 : 0 < 1 - (d : ℝ) * G 0 := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp hG0)
      have hpow0 := Real.rpow_pos_of_pos hu0 ((2 : ℝ) / (d : ℝ))
      have h1 := hnum_le (G 0) (F 0) hG0; have h2 := h12G (G 0)
      have h3 : 0 ≤ ((d : ℝ) - 2) * F 0 ^ 2 := mul_nonneg hd2_pos.le (sq_nonneg _)
      have h4 : 0 < (2 / (d : ℝ)) * (1 - (d : ℝ) * G 0) := mul_pos (by positivity) hu0
      have hprod : 0 < ((d : ℝ) - 2) * C₀ * (1 - (d : ℝ) * G 0) ^ ((2 : ℝ) / (d : ℝ)) := by
        linarith
      exact pos_of_mul_pos_right (pos_of_mul_pos_left hprod hpow0.le) hd2_pos.le
    set C' := ((d : ℝ) - 2) * C₀
    have hC'_pos : 0 < C' := mul_pos hd2_pos hC₀_pos
    set uLo := ((d : ℝ) / 2 * C') ^ ((d : ℝ) / ((d : ℝ) - 2))
    set uMax := C' ^ ((d : ℝ) / ((d : ℝ) - 2))
    refine ⟨(1 - uLo) / (d : ℝ), C₀ * uLo ^ ((2 : ℝ) / (d : ℝ)),
      fun t ht ht0 ↦ ?_, fun h ↦ absurd h hd2⟩
    have hu : 0 < 1 - (d : ℝ) * G t := sub_pos.mpr ((lt_div_iff₀' hd_pos).mp (hG_inv t ht))
    have hpow_pos := Real.rpow_pos_of_pos hu ((2 : ℝ) / (d : ℝ))
    have hphi : lyapunovPhi d (G t) (F t) ≤ C₀ := hanti h0 ht ht0
    have hmain : ((d : ℝ) - 2) * F t ^ 2 - 2 * G t + 1 ≤
        C' * (1 - (d : ℝ) * G t) ^ ((2 : ℝ) / (d : ℝ)) := by
      refine (hnum_le (G t) (F t) (hG_inv t ht)).trans ?_; simp only [C']; gcongr
    have h12t := h12G (G t)
    have hF2_nonneg : 0 ≤ ((d : ℝ) - 2) * F t ^ 2 := mul_nonneg hd2_pos.le (sq_nonneg _)
    have hu_rpow_le : (1 - (d : ℝ) * G t) ^ (((d : ℝ) - 2) / (d : ℝ)) ≤ (d : ℝ) / 2 * C' := by
      have hsplit : (1 - (d : ℝ) * G t) ^ (((d : ℝ) - 2) / (d : ℝ)) *
          (1 - (d : ℝ) * G t) ^ ((2 : ℝ) / (d : ℝ)) = 1 - (d : ℝ) * G t := by
        rw [← Real.rpow_add hu, show ((d : ℝ) - 2) / (d : ℝ) + (2 : ℝ) / (d : ℝ) = 1 by
          field_simp [hd_pos.ne']; ring, Real.rpow_one]
      have h1 : ((2 / (d : ℝ)) * (1 - (d : ℝ) * G t) ^ (((d : ℝ) - 2) / (d : ℝ))) *
          (1 - (d : ℝ) * G t) ^ ((2 : ℝ) / (d : ℝ)) ≤
          C' * (1 - (d : ℝ) * G t) ^ ((2 : ℝ) / (d : ℝ)) := by rw [mul_assoc, hsplit]; linarith
      calc (1 - (d : ℝ) * G t) ^ (((d : ℝ) - 2) / (d : ℝ))
          = (d : ℝ) / 2 * ((2 / (d : ℝ)) * (1 - (d : ℝ) * G t) ^ (((d : ℝ) - 2) / (d : ℝ))) := by
              field_simp [hd_pos.ne']
        _ ≤ (d : ℝ) / 2 * C' :=
              mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right h1 hpow_pos) (by positivity)
    have hu_le : 1 - (d : ℝ) * G t ≤ uLo := by
      have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hu _).le hu_rpow_le
        (div_nonneg hd_pos.le hd2_pos.le)
      rw [← Real.rpow_mul hu.le, show (((d : ℝ) - 2) / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) - 2)) = 1 by
        field_simp [hd_pos.ne', hd2_pos.ne'], Real.rpow_one] at h1
      exact h1
    have hG_lo : (1 - uLo) / (d : ℝ) ≤ G t := by rw [div_le_iff₀' hd_pos]; linarith
    have hF_sq : F t ^ 2 ≤ C₀ * uLo ^ ((2 : ℝ) / (d : ℝ)) := by
      have h1 : ((d : ℝ) - 2) * F t ^ 2 ≤
          ((d : ℝ) - 2) * (C₀ * (1 - (d : ℝ) * G t) ^ ((2 : ℝ) / (d : ℝ))) := by
        have hpos_u : 0 ≤ (2 / (d : ℝ)) * (1 - (d : ℝ) * G t) := mul_nonneg (by positivity) hu.le
        simp only [C', mul_assoc] at hmain; linarith
      exact (le_of_mul_le_mul_left h1 hd2_pos).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu.le hu_le (by positivity)) hC₀_pos.le)
    refine ⟨hG_lo, hF_sq, fun _ ↦ ?_⟩
    rw [maxFSqBound_gt_two_eq hd_gt2]
    have hw : (2 : ℝ) / (d : ℝ) + ((d : ℝ) - 2) / (d : ℝ) = 1 := by field_simp [hd_pos.ne']; ring
    have hyoung : C' * (1 - (d : ℝ) * G t) ^ ((2 : ℝ) / (d : ℝ)) ≤
        (2 : ℝ) / (d : ℝ) * (1 - (d : ℝ) * G t) + ((d : ℝ) - 2) / (d : ℝ) * uMax := by
      have hy : (1 - (d : ℝ) * G t) ^ ((2 : ℝ) / (d : ℝ)) * uMax ^ (((d : ℝ) - 2) / (d : ℝ)) ≤
          (2 : ℝ) / (d : ℝ) * (1 - (d : ℝ) * G t) + ((d : ℝ) - 2) / (d : ℝ) * uMax :=
        Real.geom_mean_le_arith_mean2_weighted
          (by positivity) (by positivity) hu.le (Real.rpow_pos_of_pos hC'_pos _).le hw
      have hb : uMax ^ (((d : ℝ) - 2) / (d : ℝ)) = C' := by
        simp only [uMax]; rw [← Real.rpow_mul hC'_pos.le,
          show ((d : ℝ) / ((d : ℝ) - 2)) * (((d : ℝ) - 2) / (d : ℝ)) = 1 by
            field_simp [hd_pos.ne', hd2_pos.ne'], Real.rpow_one]
      rw [hb, mul_comm] at hy; exact hy
    have hsub_id : (2 : ℝ) / (d : ℝ) * (1 - (d : ℝ) * G t) = (2 : ℝ) / (d : ℝ) - 2 * G t := by
      field_simp [hd_pos.ne']
    have hcomb : ((d : ℝ) - 2) * (F t ^ 2 * (d : ℝ)) ≤ ((d : ℝ) - 2) * (uMax - 1) := by
      have h1 : ((d : ℝ) - 2) * F t ^ 2 ≤ ((d : ℝ) - 2) / (d : ℝ) * (uMax - 1) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hd_pos.le
      have h3 : ((d : ℝ) - 2) / (d : ℝ) * (uMax - 1) * (d : ℝ) =
          ((d : ℝ) - 2) * (uMax - 1) := by field_simp [hd_pos.ne']
      linarith
    rw [le_div_iff₀ hd_pos]; exact le_of_mul_le_mul_left hcomb hd2_pos

end LyapunovBounds

/-! ### 5. Non-Existence of Non-Constant Periodic Solutions — Lemma 2.1 -/

section NonExistencePeriodic

/-- **Lemma 2.1**: for `d ≥ 1` and `ν > 0`, any trajectory of `\eqref{FG4}`
in `{G < 1 / d}` satisfying `(F(t₀ + T), G(t₀ + T)) = (F(t₀), G(t₀))` with `T > 0` vanishes
identically (`F(t) = 0`, `G(t) = 0`) on `[t₀, t₀ + T]`. -/
theorem periodic_characteristicFG_eq_zero_on_Icc {d : ℕ} (hd : 1 ≤ d) {ν : ℝ} (hν : 0 < ν)
    {F G : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G univ)
    (hG : ∀ t : ℝ, G t < 1 / (d : ℝ)) {t₀ T : ℝ} (hT : 0 < T)
    (hperF : F (t₀ + T) = F t₀) (hperG : G (t₀ + T) = G t₀) :
    ∀ t ∈ Icc t₀ (t₀ + T), F t = 0 ∧ G t = 0 := by
  have hanti := antitoneOn_lyapunovPhi hd hν.le ordConnected_univ hFG (fun t _ ↦ hG t)
  intro t ht; by_contra hne; push Not at hne
  have hne' : F t ≠ 0 ∨ G t ≠ 0 := by_cases (fun hF ↦ Or.inr (hne hF)) Or.inl
  rcases eq_or_lt_of_le ht.2 with rfl | hlt_b
  · have hlt := lyapunovPhi_strict_anti_of_ne_zero hd hν ordConnected_univ hFG
      (fun s _ ↦ hG s) (mem_univ t₀) (mem_univ (t₀ + T)) (by linarith) (by rwa [← hperF, ← hperG])
    rw [hperF, hperG] at hlt; exact lt_irrefl _ hlt
  · have hlt := lyapunovPhi_strict_anti_of_ne_zero hd hν ordConnected_univ hFG
      (fun s _ ↦ hG s) (mem_univ t) (mem_univ (t₀ + T)) hlt_b hne'
    have hle := hanti (mem_univ t₀) (mem_univ t) ht.1; rw [hperF, hperG] at hlt; linarith

/-- Global form of **Lemma 2.1**: system `\eqref{FG4}` has no non-constant
`T`-periodic solutions (`T > 0`) in `{G < 1 / d}` when `d ≥ 1` and `ν > 0`. -/
theorem periodic_characteristicFG_eq_zero {d : ℕ} (hd : 1 ≤ d) {ν : ℝ} (hν : 0 < ν)
    {F G : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G univ)
    (hG : ∀ t : ℝ, G t < 1 / (d : ℝ)) {T : ℝ} (hT : 0 < T)
    (hper : ∀ t : ℝ, F (t + T) = F t ∧ G (t + T) = G t) :
    ∀ t : ℝ, F t = 0 ∧ G t = 0 := fun t ↦
  periodic_characteristicFG_eq_zero_on_Icc hd hν hFG hG hT (hper t).1 (hper t).2 t
    ⟨le_rfl, by linarith⟩

end NonExistencePeriodic

/-! ### 6. Global Boundedness and Convergence (`d ≥ 2`) — Lemma 3 & `d = 1` Remark -/

section GlobalConvergence

/-- **Lemma 3**: for `d ≥ 2` and `ν > 0`, every forward solution `(F, G)` of
`\eqref{FG4}` on `[0, ∞)` with `G(0) < 1 / d` is uniformly bounded inside `{G < 1 / d}` and
converges to `(0, 0)` as `t → +∞`. -/
theorem characteristicFG_bdd_and_tendsto_zero {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
    {F G : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G (Ici 0)) (hG0 : G 0 < 1 / (d : ℝ)) :
    ∃ GMinus GPlus FMax : ℝ,
      GPlus < 1 / (d : ℝ) ∧
      (∀ t ∈ Ici 0, GMinus ≤ G t ∧ G t ≤ GPlus ∧ |F t| ≤ FMax) ∧
      Tendsto (fun t ↦ (F t, G t)) atTop (𝓝 (0, 0)) := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hG_inv : ∀ t ∈ Ici 0, G t < 1 / (d : ℝ) :=
    fun t ht ↦ (G_lt_inv_d_iff hd1 ordConnected_Ici (le_rfl : (0 : ℝ) ≤ 0) hFG ht).mpr hG0
  obtain ⟨GMinus, fMaxSq, hsub, _⟩ :=
    lyapunovPhi_sublevel_bounds hd hν.le ordConnected_Ici (le_rfl : (0 : ℝ) ≤ 0) hFG hG0
  set FMax := Real.sqrt (max fMaxSq 0)
  have hF_bdd : ∀ t ∈ Ici 0, |F t| ≤ FMax := fun t ht ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ((hsub t ht ht).2.1.trans (le_max_left _ _))
  have hG_lo : ∀ t ∈ Ici 0, GMinus ≤ G t := fun t ht ↦ (hsub t ht ht).1
  set uBound := max (1 - (d : ℝ) * GMinus) 1
  have huBound_pos : 0 < uBound := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hu_bdd : ∀ t ∈ Ici 0, 0 < 1 - (d : ℝ) * G t ∧ 1 - (d : ℝ) * G t ≤ uBound := fun t ht ↦
    ⟨sub_pos.mpr ((lt_div_iff₀' hd_pos).mp (hG_inv t ht)),
      (show 1 - (d : ℝ) * G t ≤ 1 - (d : ℝ) * GMinus by nlinarith [hG_lo t ht]).trans
        (le_max_left _ _)⟩
  let V : ℝ → ℝ := fun t ↦ lyapunovPhi d (G t) (F t)
  have hV_nonneg : ∀ t ∈ Ici 0, 0 ≤ V t := fun t ht ↦ lyapunovPhi_nonneg hd (hG_inv t ht)
  have hV_anti : AntitoneOn V (Ici 0) :=
    antitoneOn_lyapunovPhi hd1 hν.le ordConnected_Ici hFG hG_inv
  have hV_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt V
      (-2 * ν * F t ^ 2 / (1 - (d : ℝ) * G t) ^ ((2 : ℝ) / (d : ℝ))) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_lyapunovPhi hd1 hFG ht (hG_inv t ht)
  have hF_cont : ContinuousOn F (Ici 0) := fun t ht ↦ (hFG t ht).1.continuousWithinAt
  have hG_cont : ContinuousOn G (Ici 0) := fun t ht ↦ (hFG t ht).2.continuousWithinAt
  have hV'_cont : ContinuousOn
      (fun t ↦ -2 * ν * F t ^ 2 / (1 - (d : ℝ) * G t) ^ ((2 : ℝ) / (d : ℝ))) (Ici 0) :=
    (continuousOn_const.mul (hF_cont.pow 2)).div
      (((continuousOn_const.sub (continuousOn_const.mul hG_cont)).rpow_const
        fun t ht ↦ Or.inl (hu_bdd t ht).1.ne'))
      fun t ht ↦ (Real.rpow_pos_of_pos (hu_bdd t ht).1 _).ne'
  set cDiss := 2 * ν / uBound ^ ((2 : ℝ) / (d : ℝ))
  have hcDiss_pos : 0 < cDiss := div_pos (by positivity) (Real.rpow_pos_of_pos huBound_pos _)
  have hint_Fsq_diff : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      cDiss * ∫ τ in t₁..t₂, F τ ^ 2 ≤ V t₁ - V t₂ := by
    intro t₁ t₂ ht₁ ht₁₂
    have hftc := integral_eq_sub_of_hasDerivWithinAt_ordConnected ordConnected_Ici
      hV_deriv hV'_cont ht₁ (ht₁.trans ht₁₂)
    have hsub_Icc : Icc t₁ t₂ ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₁)
    have hint_le : cDiss * ∫ τ in t₁..t₂, F τ ^ 2 ≤
        ∫ τ in t₁..t₂, -(-2 * ν * F τ ^ 2 / (1 - (d : ℝ) * G τ) ^ ((2 : ℝ) / (d : ℝ))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht₁₂
        (((hF_cont.pow 2).const_mul cDiss).mono hsub_Icc |>.intervalIntegrable_of_Icc ht₁₂)
        ((hV'_cont.neg).mono hsub_Icc |>.intervalIntegrable_of_Icc ht₁₂) fun τ hτ ↦ ?_
      have hu1 := (hu_bdd τ (hsub_Icc hτ)).1
      have hpow_le : (1 - (d : ℝ) * G τ) ^ ((2 : ℝ) / (d : ℝ)) ≤ uBound ^ ((2 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow hu1.le (hu_bdd τ (hsub_Icc hτ)).2 (by positivity)
      have hpow_pos := Real.rpow_pos_of_pos hu1 ((2 : ℝ) / (d : ℝ))
      have h1 : (2 * ν / uBound ^ ((2 : ℝ) / (d : ℝ))) * F τ ^ 2 ≤
          (2 * ν / (1 - (d : ℝ) * G τ) ^ ((2 : ℝ) / (d : ℝ))) * F τ ^ 2 := by gcongr
      calc cDiss * F τ ^ 2 ≤ (2 * ν / (1 - (d : ℝ) * G τ) ^ ((2 : ℝ) / (d : ℝ))) * F τ ^ 2 := h1
        _ = -(-2 * ν * F τ ^ 2 / (1 - (d : ℝ) * G τ) ^ ((2 : ℝ) / (d : ℝ))) := by ring
    rw [intervalIntegral.integral_neg, hftc] at hint_le; linarith
  set GMaxAbs := max |GMinus| (1 / (d : ℝ))
  have hG_abs_bdd : ∀ t ∈ Ici 0, |G t| ≤ GMaxAbs := fun t ht ↦ abs_le.mpr
    ⟨(neg_le.mp ((neg_le_abs GMinus).trans (le_max_left _ _))).trans (hG_lo t ht),
      (hG_inv t ht).le.trans (le_max_right _ _)⟩
  set MF' := FMax ^ 2 + GMaxAbs + ν * FMax
  have hF'_bdd : ∀ t ∈ Ici 0, |-F t ^ 2 - G t - ν * F t| ≤ MF' := fun t ht ↦ by
    have hF1 := hF_bdd t ht; have hG1 := hG_abs_bdd t ht
    calc |-F t ^ 2 - G t - ν * F t| ≤ |-F t ^ 2 - G t| + |ν * F t| := abs_sub _ _
      _ ≤ |-F t ^ 2| + |G t| + |ν * F t| := add_le_add_left (abs_sub _ _) _
      _ = |F t| ^ 2 + |G t| + ν * |F t| := by rw [abs_neg, abs_pow, abs_mul, abs_of_pos hν]
      _ ≤ FMax ^ 2 + GMaxAbs + ν * FMax := by gcongr
  have hF_lip : ∀ a ∈ Ici 0, ∀ b ∈ Ici 0, |F a - F b| ≤ MF' * |a - b| := by
    have aux : ∀ x y : ℝ, x ∈ Ici 0 → y ∈ Ici 0 → x ≤ y → |F y - F x| ≤ MF' * (y - x) := by
      intro x y hx hy hxy; have hsub' : Icc x y ⊆ Ici 0 := ordConnected_Ici.out hx hy
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F)
          (f' := fun s ↦ -F s ^ 2 - G s - ν * F s)
          (fun s hs ↦ (hFG s (hsub' hs)).1.mono hsub')
          (fun s hs ↦ hF'_bdd s (hsub' hs)) (convex_Icc x y) ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩
    intro a ha b hb; rcases le_total a b with hab | hba
    · rw [abs_sub_comm (F a) (F b), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact aux a b ha hb hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]; exact aux b a hb ha hba
  have hV_cauchy : ∀ ε' > 0, ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t ≥ T₀, V t - V (t + 1) < ε' := by
    intro ε' hε'; by_contra hnot; push Not at hnot
    have hseq : ∀ k : ℕ, ∃ tk : ℝ, 0 ≤ tk ∧ V (tk + 1) ≤ V 0 - (k + 1 : ℕ) * ε' := by
      intro k; induction k with
      | zero =>
          obtain ⟨t₀, ht₀, hd₀⟩ := hnot 0 le_rfl
          have h0 : V t₀ ≤ V 0 := hV_anti (le_rfl : (0 : ℝ) ≤ 0) ht₀ ht₀
          refine ⟨t₀, ht₀, ?_⟩; push_cast; linarith
      | succ k ih =>
          obtain ⟨tk, htk0, htk⟩ := ih
          obtain ⟨s, hs_ge, hs_diff⟩ := hnot (tk + 1) (by linarith)
          have hanti_s : V s ≤ V (tk + 1) :=
            hV_anti (show (0 : ℝ) ≤ tk + 1 by linarith) (show (0 : ℝ) ≤ s by linarith) hs_ge
          refine ⟨s, by linarith, ?_⟩
          calc V (s + 1) ≤ V s - ε' := by linarith
            _ ≤ V (tk + 1) - ε' := by linarith
            _ ≤ (V 0 - (k + 1 : ℕ) * ε') - ε' := by linarith
            _ = V 0 - (k + 1 + 1 : ℕ) * ε' := by push_cast; ring
    obtain ⟨n, hn⟩ := exists_nat_gt (V 0 / ε')
    obtain ⟨tn, htn0, htn⟩ := hseq n
    have h2 : V 0 < (n : ℝ) * ε' := (div_lt_iff₀ hε').mp hn
    have h3 : (n : ℝ) * ε' ≤ (n + 1 : ℕ) * ε' := by push_cast; nlinarith
    have hnonneg_n : 0 ≤ V (tn + 1) := hV_nonneg (tn + 1) (show (0 : ℝ) ≤ tn + 1 by linarith)
    linarith
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
    set L := min 1 (δ / (2 * (MF' + 1)))
    have hL_pos : 0 < L := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
    obtain ⟨T₀, hT₀_nonneg, hV_small⟩ := hV_cauchy (cDiss * ((δ / 2) ^ 2 * L)) (by positivity)
    refine ⟨T₀, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]; by_contra hge; push Not at hge
    have ht0 : 0 ≤ t := hT₀_nonneg.trans ht
    have hFt_gt : δ < |F t| := (min_le_left _ _).trans_lt ((half_lt_self hε).trans_le hge)
    have h_on_Icc : ∀ s ∈ Icc t (t + L), δ / 2 ≤ |F s| := fun s hs ↦ by
      have hlip := hF_lip t ht0 s (ht0.trans hs.1)
      have hdist : |t - s| ≤ L := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
      have hstep : MF' * |t - s| ≤ δ / 2 := by
        calc MF' * |t - s| ≤ (MF' + 1) * (δ / (2 * (MF' + 1))) :=
              mul_le_mul (by linarith) (hdist.trans (min_le_right _ _))
                (abs_nonneg _) (by positivity)
          _ = δ / 2 := by field_simp [(by positivity : MF' + 1 ≠ 0)]
      have htri : |F t| ≤ |F t - F s| + |F s| := by simpa using abs_add_le (F t - F s) (F s)
      linarith
    have hint_step : (δ / 2) ^ 2 * L ≤ ∫ τ in t..(t + L), F τ ^ 2 := by
      have h1 : ∫ τ in t..(t + L), (δ / 2) ^ 2 ≤ ∫ τ in t..(t + L), F τ ^ 2 := by
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          ((hF_cont.pow 2).mono (Icc_subset_Ici_self.trans fun _ hx ↦ ht0.trans hx)
            |>.intervalIntegrable_of_Icc (by linarith)) fun τ hτ ↦ ?_
        have := h_on_Icc τ hτ; nlinarith [sq_abs (F τ)]
      simpa [intervalIntegral.integral_const, mul_comm] using h1
    have hdiff1 := hint_Fsq_diff t (t + L) ht0 (by linarith)
    have hdiff2 : V t - V (t + L) ≤ V t - V (t + 1) := by
      have := hV_anti (a := t + L) (b := t + 1)
        (show (0 : ℝ) ≤ t + L by linarith) (show (0 : ℝ) ≤ t + 1 by linarith)
        (show t + L ≤ t + 1 by linarith [min_le_left (1 : ℝ) (δ / (2 * (MF' + 1)))])
      linarith
    have hdiff3 := hV_small t ht; nlinarith
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hF_lim (min (ε / 6) (ε / (6 * (ν + 1))))
      (lt_min (by positivity) (by positivity))
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hF_lim (ε / (6 * (FMax + 1))) (by positivity)
    obtain ⟨T₃, hT₃⟩ := Metric.tendsto_atTop.mp hF_lim (ε / (3 * uBound)) (by positivity)
    refine ⟨max (max T₁ T₂) (max T₃ 0), fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have ht1 : T₁ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
    have ht2 : T₂ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
    have ht3 : T₃ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
    have hsub_t : Icc t (t + 1) ⊆ Ici 0 := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0)
    have hftc := integral_eq_sub_of_hasDerivWithinAt_ordConnected ordConnected_Ici
      (fun s hs ↦ (hFG s hs).1)
      (ContinuousOn.sub (ContinuousOn.sub (hF_cont.pow 2).neg hG_cont)
        (continuousOn_const.mul hF_cont)) ht0 (show (0 : ℝ) ≤ t + 1 by linarith)
    have hG_id : G t = -(F (t + 1) - F t) -
        (∫ s in t..(t + 1), (F s ^ 2 + ν * F s)) + (∫ s in t..(t + 1), (G t - G s)) := by
      have hint1 : IntervalIntegrable (fun s ↦ F s ^ 2 + ν * F s) volume t (t + 1) :=
        (((hF_cont.mono hsub_t).pow 2).add
          (continuousOn_const.mul (hF_cont.mono hsub_t))).intervalIntegrable_of_Icc (by linarith)
      have hint2 : IntervalIntegrable G volume t (t + 1) :=
        (hG_cont.mono hsub_t).intervalIntegrable_of_Icc (by linarith)
      have h1 : (∫ s in t..(t + 1), (-F s ^ 2 - G s - ν * F s)) =
          -(∫ s in t..(t + 1), (F s ^ 2 + ν * F s)) - (∫ s in t..(t + 1), G s) := by
        have hfun : (fun s ↦ -F s ^ 2 - G s - ν * F s) =
            fun s ↦ -(F s ^ 2 + ν * F s) - G s := funext fun s ↦ by ring
        have hsub_i : (∫ s in t..(t + 1), (-(F s ^ 2 + ν * F s) - G s)) =
            (∫ s in t..(t + 1), -(F s ^ 2 + ν * F s)) - (∫ s in t..(t + 1), G s) :=
          intervalIntegral.integral_sub (f := fun s ↦ -(F s ^ 2 + ν * F s)) (g := G)
            hint1.neg hint2
        rw [hfun, hsub_i, intervalIntegral.integral_neg]
      have h2 : (∫ s in t..(t + 1), (G t - G s)) = G t - ∫ s in t..(t + 1), G s := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hint2]; simp
      rw [hftc] at h1
      have hsub_G : ∫ s in t..(t + 1), G s = G t - ∫ s in t..(t + 1), (G t - G s) := by
        linarith [h2]
      linarith [h1, hsub_G]
    have hterm1 : |-(F (t + 1) - F t)| < ε / 3 := by
      have h0 := by simpa [Real.dist_eq] using hT₁ t ht1
      have h1 := by simpa [Real.dist_eq] using hT₁ (t + 1) (by linarith)
      rw [abs_neg]
      exact (abs_sub _ _).trans_lt ((add_lt_add h1.1 h0.1).trans_eq (by ring))
    have hterm2 : |∫ s in t..(t + 1), (F s ^ 2 + ν * F s)| ≤ ε / 3 := by
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
      have hint_n : IntervalIntegrable (fun s ↦ |F s ^ 2 + ν * F s|) volume t (t + 1) :=
        (((hF_cont.mono hsub_t).pow 2).add
          (continuousOn_const.mul (hF_cont.mono hsub_t))).norm.intervalIntegrable_of_Icc
          (by linarith)
      refine (intervalIntegral.integral_mono_on (by linarith) hint_n
        (intervalIntegrable_const (c := ε / 3)) fun s hs ↦ ?_).trans_eq (by simp)
      have hs2 : |F s| < ε / (6 * (FMax + 1)) := by
        simpa [Real.dist_eq] using hT₂ s (ht2.trans hs.1)
      have hs1 := by simpa [Real.dist_eq] using hT₁ s (ht1.trans hs.1)
      have hb1 : F s ^ 2 ≤ ε / 6 := by
        calc F s ^ 2 = |F s| * |F s| := by rw [← sq_abs, sq]
          _ ≤ (FMax + 1) * (ε / (6 * (FMax + 1))) :=
              mul_le_mul ((hF_bdd s (hsub_t hs)).trans (by linarith)) hs2.le
                (abs_nonneg _) (by positivity)
          _ = ε / 6 := by field_simp [(by positivity : FMax + 1 ≠ 0)]
      have hb2 : ν * |F s| ≤ ε / 6 := by
        calc ν * |F s| ≤ (ν + 1) * (ε / (6 * (ν + 1))) :=
              mul_le_mul (by linarith) hs1.2.le (abs_nonneg _) (by positivity)
          _ = ε / 6 := by field_simp [(by positivity : ν + 1 ≠ 0)]
      calc |F s ^ 2 + ν * F s| ≤ |F s ^ 2| + |ν * F s| := abs_add_le _ _
        _ = F s ^ 2 + ν * |F s| := by rw [abs_pow, sq_abs, abs_mul, abs_of_pos hν]
        _ ≤ ε / 6 + ε / 6 := add_le_add hb1 hb2
        _ = ε / 3 := by ring
    have hterm3 : |∫ s in t..(t + 1), (G t - G s)| ≤ ε / 3 := by
      have hG'_bnd : ∀ s ∈ Icc t (t + 1), |F s - (d : ℝ) * F s * G s| ≤ ε / 3 := fun s hs ↦ by
        have hs3 : |F s| < ε / (3 * uBound) := by simpa [Real.dist_eq] using hT₃ s (ht3.trans hs.1)
        have hu1 := (hu_bdd s (hsub_t hs)).1
        calc |F s - (d : ℝ) * F s * G s| = |F s| * |1 - (d : ℝ) * G s| := by
              rw [← abs_mul]; congr 1; ring
          _ ≤ (ε / (3 * uBound)) * uBound :=
              mul_le_mul hs3.le (by rw [abs_of_pos hu1]; exact (hu_bdd s (hsub_t hs)).2)
                (abs_nonneg _) (by positivity)
          _ = ε / 3 := by field_simp [huBound_pos.ne']
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
      have hint_g : IntervalIntegrable (fun s ↦ |G t - G s|) volume t (t + 1) :=
        ((continuousOn_const.sub (hG_cont.mono hsub_t)).norm).intervalIntegrable_of_Icc
          (by linarith)
      refine (intervalIntegral.integral_mono_on (by linarith) hint_g
        (intervalIntegrable_const (c := ε / 3)) fun s hs ↦ ?_).trans_eq (by simp)
      have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := G) (f' := fun r ↦ F r - (d : ℝ) * F r * G r)
        (fun r hr ↦ (hFG r (hsub_t hr)).2.mono hsub_t) hG'_bnd
        (convex_Icc t (t + 1)) ⟨le_rfl, by linarith⟩ hs
      simp only [Real.norm_eq_abs, abs_sub_comm (G s)] at hlip
      calc |G t - G s| ≤ (ε / 3) * |s - t| := hlip
        _ ≤ (ε / 3) * 1 := by
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
            exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
        _ = ε / 3 := mul_one _
    have habs_G : |G t| ≤ |-(F (t + 1) - F t)| +
        |∫ s in t..(t + 1), (F s ^ 2 + ν * F s)| + |∫ s in t..(t + 1), (G t - G s)| :=
      (congrArg abs hG_id).trans_le ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl))
    have hsum3 : ε / 3 + ε / 3 + ε / 3 = ε := by ring
    linarith
  have hhalf_lt : 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hd_pos]; linarith
  obtain ⟨T_fin, hT_fin⟩ := Metric.tendsto_atTop.mp hG_lim (1 / (2 * (d : ℝ))) (by positivity)
  set T_pos := max T_fin 0
  obtain ⟨t_max, ht_max_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr (le_max_right _ _)⟩ : (Icc 0 T_pos).Nonempty)
    (hG_cont.mono Icc_subset_Ici_self)
  set GPlus := max (G t_max) (1 / (2 * (d : ℝ)))
  refine ⟨GMinus, GPlus, FMax, max_lt (hG_inv t_max (Icc_subset_Ici_self ht_max_mem)) hhalf_lt,
    fun t ht ↦ ⟨hG_lo t ht, ?_, hF_bdd t ht⟩, hF_lim.prodMk_nhds hG_lim⟩
  by_cases hle : t ≤ T_pos
  · exact (ht_max ⟨ht, hle⟩).trans (le_max_left _ _)
  · push Not at hle
    have hGt : |G t| < 1 / (2 * (d : ℝ)) := by
      simpa [Real.dist_eq] using hT_fin t ((le_max_left _ _).trans hle.le)
    exact (le_abs_self _).trans (hGt.le.trans (le_max_right _ _))

/-- **Remark (`line 396`)**: for `d = 1`, `lyapunovPhi 1 G 0 → 0` as `G → -∞`, so sublevel sets
in `{G < 1}` are unbounded and Lemma 3 does not hold in one dimension. -/
theorem tendsto_lyapunovPhi_one_zero_atBot :
    Tendsto (fun G : ℝ ↦ lyapunovPhi 1 G 0) atBot (𝓝 0) := by
  have hformula : ∀ᶠ G : ℝ in atBot, lyapunovPhi 1 G 0 = -2 * (1 - G)⁻¹ + (1 - G)⁻¹ ^ 2 := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with G hG
    rw [lyapunovPhi_ne_two_eq (by decide : (1 : ℕ) ≠ 2),
      show ((2 : ℝ) / ((1 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num; field_simp [(by linarith : 1 - G ≠ 0)]; ring
  rw [tendsto_congr' hformula]
  have hinv : Tendsto (fun G : ℝ ↦ (1 - G)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atBot 1 tendsto_neg_atBot_atTop)
  simpa using (hinv.const_mul (-2)).add (hinv.pow 2)

end GlobalConvergence

/-! ### 7. Radon–Hill Linearization Bridge (`\eqref{QQQ}`, `\eqref{intH0}`, `\eqref{H0}`) -/

section RadonHillBridge

private theorem hasDerivWithinAt_radonExpWeight {d : ℕ} {ν : ℝ} {J : Set ℝ}
    {F intF : ℝ → ℝ} (hintF : ∀ t ∈ J, HasDerivWithinAt intF (F t) J t) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ Real.exp (-(ν / 2) * s) * radonWeightS d intF s)
      ((-(ν / 2) - (((d : ℝ) + 2) / 2) * F t) *
        (Real.exp (-(ν / 2) * t) * radonWeightS d intF t)) J t := by
  have h1 : HasDerivWithinAt (fun s ↦ Real.exp (-(ν / 2) * s))
      (-(ν / 2) * Real.exp (-(ν / 2) * t)) J t :=
    ((hasDerivWithinAt_id t J).const_mul (-(ν / 2))).exp.congr_deriv
      (by simp only [id_eq]; ring)
  have h2 : HasDerivWithinAt (radonWeightS d intF)
      (radonWeightS d intF t * (-(((d : ℝ) + 2) / 2) * F t)) J t := by
    change HasDerivWithinAt (fun s ↦ Real.exp (-(((d : ℝ) + 2) / 2) * intF s)) _ J t
    exact ((hintF t ht).const_mul (-(((d : ℝ) + 2) / 2))).exp
  exact (h1.mul h2).congr_deriv (by ring)

/-- **Radon-to-Hill reduction (`\eqref{QQQ}`, `\eqref{H0}`)**: given a block linear solution
`(Q, P)` of `\eqref{LinQ4}` with `Q(0) = 1` and `P(0) = (u₀, v₀)ᵀ`, the rescaled variable
`H(t) = P(t)_{0,0} * exp((ν/2) t) * S(t)⁻¹` and `Z(t) = H'(t)` solve `IsHillSol d ν F G H Z J`
with `H(0) = h0Val u₀`, `Z(0) = h1Val d ν (F 0) u₀ v₀`,
`P(t)_{0,0} = H(t) * exp(-(ν/2) t) * S(t)`, and
`Q(t)_{0,0} = 1 + ∫₀ᵗ H(τ) * exp(-(ν/2) τ) * S(τ) dτ`. -/
theorem blockLinear_to_isHillSol {d : ℕ} {ν : ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (h0 : (0 : ℝ) ∈ J) {F G intF : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G J)
    (hintF : ∀ t ∈ J, HasDerivWithinAt intF (F t) J t) (hintF0 : intF 0 = 0)
    {Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ} {P : ℝ → Matrix (Fin 2) (Fin 1) ℝ} {u₀ v₀ : ℝ}
    (hQP : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) Q P J)
    (hQ0 : Q 0 = 1) (hP0 : P 0 = uvMatrix (fun _ ↦ u₀) (fun _ ↦ v₀) 0) :
    ∃ H Z : ℝ → ℝ,
      IsHillSol d ν F G H Z J ∧ H 0 = h0Val u₀ ∧ Z 0 = h1Val d ν (F 0) u₀ v₀ ∧
      (∀ t : ℝ, P t 0 0 = H t * Real.exp (-(ν / 2) * t) * radonWeightS d intF t) ∧
      (∀ t ∈ J, Q t 0 0 =
        1 + ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ) := by
  let E : ℝ → ℝ := fun t ↦ Real.exp (-(ν / 2) * t) * radonWeightS d intF t
  have hE_pos : ∀ t : ℝ, 0 < E t := fun t ↦
    mul_pos (Real.exp_pos _) (by rw [radonWeightS_eq]; exact Real.exp_pos _)
  let α : ℝ → ℝ := fun t ↦ -(ν / 2) - (((d : ℝ) + 2) / 2) * F t
  let β : ℝ → ℝ := fun t ↦ (((d : ℝ) - 2) / 2) * F t - ν / 2
  have hE_deriv : ∀ t ∈ J, HasDerivWithinAt E (α t * E t) J t :=
    fun t ht ↦ hasDerivWithinAt_radonExpWeight hintF ht
  have hEinv_deriv : ∀ t ∈ J, HasDerivWithinAt (fun s ↦ (E s)⁻¹) (-α t * (E t)⁻¹) J t :=
    fun t ht ↦ ((hE_deriv t ht).inv (hE_pos t).ne').congr_deriv (by field_simp [(hE_pos t).ne'])
  let H : ℝ → ℝ := fun t ↦ P t 0 0 * (E t)⁻¹
  let Z : ℝ → ℝ := fun t ↦ β t * H t - P t 1 0 * (E t)⁻¹
  have hp1_eq : ∀ t : ℝ, P t 0 0 = H t * E t := fun t ↦ by
    simp only [H, mul_assoc, inv_mul_cancel₀ (hE_pos t).ne', mul_one]
  have hp2_eq : ∀ t : ℝ, P t 1 0 = (β t * H t - Z t) * E t := fun t ↦ by
    simp only [Z, sub_sub_cancel, mul_assoc, inv_mul_cancel₀ (hE_pos t).ne', mul_one]
  have hQP_entry := fun t ht ↦ Matrix.isBlockLinearSolOn_iff.mp hQP t ht
  have hQ_entry : ∀ t ∈ J, HasDerivWithinAt (fun s ↦ Q s 0 0) (P t 0 0) J t := fun t ht ↦
    ((Matrix.hasDerivWithinAt_iff_entry.mp (hQP_entry t ht).1) 0 0).congr_deriv
      (by simp [Matrix.mul_apply])
  have hp1_deriv : ∀ t ∈ J, HasDerivWithinAt (fun s ↦ P s 0 0)
      (-(2 * F t + ν) * P t 0 0 - P t 1 0) J t := fun t ht ↦
    ((Matrix.hasDerivWithinAt_iff_entry.mp (hQP_entry t ht).2) 0 0).congr_deriv
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
  have hp2_deriv : ∀ t ∈ J, HasDerivWithinAt (fun s ↦ P s 1 0)
      ((1 - (d : ℝ) * G t) * P t 0 0 - (d : ℝ) * F t * P t 1 0) J t := fun t ht ↦
    ((Matrix.hasDerivWithinAt_iff_entry.mp (hQP_entry t ht).2) 1 0).congr_deriv
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
  have hH_deriv : ∀ t ∈ J, HasDerivWithinAt H (Z t) J t := fun t ht ↦ by
    refine ((hp1_deriv t ht).mul (hEinv_deriv t ht)).congr_deriv ?_
    simp only [Z, H, α, β]; field_simp [(hE_pos t).ne']; ring
  have hZ_deriv : ∀ t ∈ J, HasDerivWithinAt Z (-hillPotentialJ d ν F G t * H t) J t := fun t ht ↦ by
    have hβ_deriv := ((hFG t ht).1.const_mul (((d : ℝ) - 2) / 2)).sub_const (ν / 2)
    refine ((hβ_deriv.mul (hH_deriv t ht)).sub
      ((hp2_deriv t ht).mul (hEinv_deriv t ht))).congr_deriv ?_
    simp only [Z, H, α, β, hillPotentialJ_def]; field_simp [(hE_pos t).ne']; ring
  have hE0 : E 0 = 1 := by simp [E, radonWeightS_eq, hintF0]
  have hp1_0 : P 0 0 0 = u₀ := by have := congrFun (congrFun hP0 0) 0; simpa using this
  have hp2_0 : P 0 1 0 = v₀ := by have := congrFun (congrFun hP0 1) 0; simpa using this
  refine ⟨H, Z, fun t ht ↦ ⟨hH_deriv t ht, hZ_deriv t ht⟩,
    by simp [H, hE0, hp1_0, h0Val_eq], by simp [Z, H, β, hE0, hp1_0, hp2_0, h1Val_eq],
    fun t ↦ (hp1_eq t).trans (mul_assoc _ _ _).symm, fun t ht ↦ ?_⟩
  have hftc := integral_eq_sub_of_hasDerivWithinAt_ordConnected hJ hQ_entry
    (fun s hs ↦ (Matrix.hasDerivWithinAt_iff_entry.mp (hQP_entry s hs).2 0 0).continuousWithinAt)
    h0 ht
  have hQ0_00 : Q 0 0 0 = 1 := by have := congrFun (congrFun hQ0 0) 0; simpa using this
  have heq_int : (∫ τ in (0 : ℝ)..t, P τ 0 0) =
      ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ :=
    intervalIntegral.integral_congr fun τ _ ↦ (hp1_eq τ).trans (mul_assoc _ _ _).symm
  linarith

/-- **Hill-to-Radon synthesis (`\eqref{QQQ}`, `\eqref{H0}`)**: any solution `(H, Z)` of
`IsHillSol d ν F G H Z J` with initial data `H(0) = h0Val u₀`, `Z(0) = h1Val d ν (F 0) u₀ v₀`
constructs a block linear solution `(Q, P)` of `\eqref{LinQ4}` with `Q(0) = 1`,
`P(0) = uvMatrix (fun _ ↦ u₀) (fun _ ↦ v₀) 0`, and `\eqref{QQQ}`. -/
theorem isHillSol_to_blockLinear {d : ℕ} {ν : ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (h0 : (0 : ℝ) ∈ J) {F G intF H Z : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G J)
    (hintF : ∀ t ∈ J, HasDerivWithinAt intF (F t) J t) (hintF0 : intF 0 = 0)
    (hHZ : IsHillSol d ν F G H Z J) {u₀ v₀ : ℝ}
    (hH0 : H 0 = h0Val u₀) (hZ0 : Z 0 = h1Val d ν (F 0) u₀ v₀) :
    ∃ Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ, ∃ P : ℝ → Matrix (Fin 2) (Fin 1) ℝ,
      Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
        (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) Q P J ∧
      Q 0 = 1 ∧ P 0 = uvMatrix (fun _ ↦ u₀) (fun _ ↦ v₀) 0 ∧
      (∀ t : ℝ, P t 0 0 = H t * Real.exp (-(ν / 2) * t) * radonWeightS d intF t) ∧
      (∀ t ∈ J, Q t 0 0 =
        1 + ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ) := by
  let E : ℝ → ℝ := fun t ↦ Real.exp (-(ν / 2) * t) * radonWeightS d intF t
  let α : ℝ → ℝ := fun t ↦ -(ν / 2) - (((d : ℝ) + 2) / 2) * F t
  let β : ℝ → ℝ := fun t ↦ (((d : ℝ) - 2) / 2) * F t - ν / 2
  have hE_deriv : ∀ t ∈ J, HasDerivWithinAt E (α t * E t) J t :=
    fun t ht ↦ hasDerivWithinAt_radonExpWeight hintF ht
  let p₁ : ℝ → ℝ := fun t ↦ H t * E t
  let p₂ : ℝ → ℝ := fun t ↦ (β t * H t - Z t) * E t
  have hp₁_cont : ContinuousOn p₁ J :=
    ContinuousOn.mul (fun t ht ↦ (hHZ t ht).1.continuousWithinAt)
      (fun t ht ↦ (hE_deriv t ht).continuousWithinAt)
  obtain ⟨intP₁, hintP₁, hintP₁0⟩ := exists_primitive_on_ordConnected hJ hp₁_cont h0
  let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.of fun _ _ ↦ 1 + intP₁ t
  let P : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦ Matrix.of fun i _ ↦ if i = 0 then p₁ t else p₂ t
  have hQ_eq : ∀ t ∈ J, Q t 0 0 =
      1 + ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ := fun t ht ↦ by
    have hftc := integral_eq_sub_of_hasDerivWithinAt_ordConnected hJ hintP₁ hp₁_cont h0 ht
    simp only [Q, Matrix.of_apply, p₁, E, mul_assoc] at hftc ⊢; linarith
  have hBL : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) Q P J := by
    rw [Matrix.isBlockLinearSolOn_iff]; intro t ht
    refine ⟨Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦ ?_,
      Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦ ?_⟩
    · fin_cases i; fin_cases j
      refine ((hasDerivWithinAt_const t J (1 : ℝ)).add (hintP₁ t ht)).congr_deriv ?_
      simp [P, p₁, Matrix.mul_apply]
    · fin_cases i <;> fin_cases j
      · refine ((hHZ t ht).1.mul (hE_deriv t ht)).congr_deriv ?_
        simp [P, p₁, p₂, α, β, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · have hβ_deriv : HasDerivWithinAt β
            ((((d : ℝ) - 2) / 2) * (-F t ^ 2 - G t - ν * F t)) J t :=
          (((hFG t ht).1.const_mul (((d : ℝ) - 2) / 2)).sub_const (ν / 2)).congr_deriv (by ring)
        refine (((hβ_deriv.mul (hHZ t ht).1).sub (hHZ t ht).2).mul (hE_deriv t ht)).congr_deriv ?_
        simp [P, p₁, p₂, α, β, hillPotentialJ_def, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hE0 : E 0 = 1 := by simp [E, radonWeightS_eq, hintF0]
  refine ⟨Q, P, hBL, ?_, ?_, fun _ ↦ by simp [P, p₁, E, mul_assoc], hQ_eq⟩
  · ext i j; fin_cases i; fin_cases j; simp [Q, hintP₁0]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P, p₁, p₂, β, hE0, hH0, hZ0, h0Val_eq, h1Val_eq]

/-- **Global Radon existence (`\eqref{intH0}`)**: whenever the upper block `Q(t)_{0,0}` of a
block linear solution `(Q, P)` of `\eqref{LinQ4}` remains strictly positive on `[0, ∞)` with
`Q(0) = 1` and `P(0) = (u₀, v₀)ᵀ`, `(u, v)ᵀ = P * Q⁻¹` is a global smooth solution of
`IsPerturbedDivODE d ν F G u v (Ici 0)` with `u(0) = u₀` and `v(0) = v₀`. -/
theorem exists_global_isPerturbedDivODE_of_blockLinear_pos {d : ℕ} {ν : ℝ} {F G : ℝ → ℝ}
    {Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ} {P : ℝ → Matrix (Fin 2) (Fin 1) ℝ} {u₀ v₀ : ℝ}
    (hQP : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) Q P (Ici 0))
    (hQ0 : Q 0 = 1) (hP0 : P 0 = uvMatrix (fun _ ↦ u₀) (fun _ ↦ v₀) 0)
    (hQpos : ∀ t ∈ Ici 0, 0 < Q t 0 0) :
    ∃ u v : ℝ → ℝ, IsPerturbedDivODE d ν F G u v (Ici 0) ∧ u 0 = u₀ ∧ v 0 = v₀ ∧
      ∀ t ∈ Ici 0, uvMatrix u v t = P t * (Q t)⁻¹ := by
  have hQu : ∀ t ∈ Ici 0, IsUnit (Q t) := fun t ht ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]; exact (hQpos t ht).ne'.isUnit
  let u : ℝ → ℝ := fun t ↦ (P t * (Q t)⁻¹) 0 0
  let v : ℝ → ℝ := fun t ↦ (P t * (Q t)⁻¹) 1 0
  have huv_eq : ∀ t : ℝ, uvMatrix u v t = P t * (Q t)⁻¹ := fun t ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [u, v]
  refine ⟨u, v, isPerturbedDivODE_iff_isRectRiccatiSolOn.mpr ?_,
    by simp [u, hQ0, hP0], by simp [v, hQ0, hP0], fun t _ ↦ huv_eq t⟩
  rw [funext huv_eq]; exact Matrix.isRectRiccatiSolOn_mul_inv hQP hQu

/-- **Hill integral non-blowup criterion (`\eqref{intH0}`)**: if `(H, Z)` solves
`IsHillSol d ν F G H Z (Ici 0)` with `H(0) = h0Val u₀`, `Z(0) = h1Val d ν (F 0) u₀ v₀`, and
`∫₀ᵗ H(τ) exp(-(ν/2) τ) S(τ) dτ > -1` for all `t ≥ 0`, then `IsPerturbedDivODE d ν F G u v (Ici 0)`
admits a global solution with `(u(0), v(0)) = (u₀, v₀)`. -/
theorem exists_global_isPerturbedDivODE_of_hillIntegral_gt_neg_one {d : ℕ} {ν : ℝ}
    {F G intF H Z : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G (Ici 0))
    (hintF : ∀ t ∈ Ici 0, HasDerivWithinAt intF (F t) (Ici 0) t) (hintF0 : intF 0 = 0)
    (hHZ : IsHillSol d ν F G H Z (Ici 0)) {u₀ v₀ : ℝ}
    (hH0 : H 0 = h0Val u₀) (hZ0 : Z 0 = h1Val d ν (F 0) u₀ v₀)
    (hintH : ∀ t ∈ Ici 0,
      -1 < ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ) :
    ∃ u v : ℝ → ℝ, IsPerturbedDivODE d ν F G u v (Ici 0) ∧ u 0 = u₀ ∧ v 0 = v₀ := by
  obtain ⟨Q, P, hQP, hQ0, hP0, _, hQeq⟩ :=
    isHillSol_to_blockLinear ordConnected_Ici (le_rfl : (0 : ℝ) ≤ 0) hFG hintF hintF0 hHZ hH0 hZ0
  obtain ⟨u, v, huv, hu0, hv0, _⟩ := exists_global_isPerturbedDivODE_of_blockLinear_pos hQP hQ0 hP0
    (fun t ht ↦ by rw [hQeq t ht]; linarith [hintH t ht])
  exact ⟨u, v, huv, hu0, hv0⟩

end RadonHillBridge

end Papers.arxiv_2301_00782

end
