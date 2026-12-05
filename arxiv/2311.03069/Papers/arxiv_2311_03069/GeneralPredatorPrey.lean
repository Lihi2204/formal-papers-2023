module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Analytical approximations of Lotka-Volterra integrals", arXiv:2311.03069,
   https://arxiv.org/abs/2311.03069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_03069/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_03069.LotkaVolterraBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General predator-prey intersection bounds

This module formalizes the first part of Section 3 ("Applications to more general predator-prey
systems") of Niklas L. P. Lundström and Gunnar J. Söderbacka, "Analytical approximations of
Lotka-Volterra integrals" (arXiv:2311.03069, CC0 1.0), including the unit-$q$ rescaling, the
generalized Lotka-Volterra Lyapunov integral, two-sided Lambert-$W$ and first-order Padé bounds
for predator return intersections, and a global trajectory counterexample documenting the missing
minus sign in the upper Lambert-$W$ bound of the preprint.

## Main declarations

* `Papers.arxiv_2311_03069.generalPredatorPrey_unitQ_rescale`: rescaling $\tilde X = q X$
  reducing $q > 0$ to $q = 1$.
* `Papers.arxiv_2311_03069.generalizedLVIntegral`,
  `Papers.arxiv_2311_03069.hasDerivAt_generalizedLVIntegral_left`,
  `Papers.arxiv_2311_03069.hasDerivAt_generalizedLVIntegral_right`,
  `Papers.arxiv_2311_03069.hasDerivAt_generalizedLVIntegral_orbit`: generalized Lotka-Volterra
  integral, partial derivatives, and orbital derivative.
* `Papers.arxiv_2311_03069.general_predator_intersection_bounds`,
  `Papers.arxiv_2311_03069.general_predator_intersection_bounds_of_q`: repaired two-sided
  Lambert-$W$, integral-factor, and first-order Padé bounds at a prey-level return $S(t_1) =
  S(t_0)$.
* `Papers.arxiv_2311_03069.general_predator_intersection_upper_W_counterexample`: global positive
  trajectory disproving the unnegated upper Lambert-$W$ expression printed in the preprint.

## Source correspondence

* `LV_2024_05.tex` lines 796–866: `Papers.arxiv_2311_03069.generalPredatorPrey_unitQ_rescale`,
  `Papers.arxiv_2311_03069.generalizedLVIntegral`,
  `Papers.arxiv_2311_03069.hasDerivAt_generalizedLVIntegral_left`,
  `Papers.arxiv_2311_03069.hasDerivAt_generalizedLVIntegral_right`,
  `Papers.arxiv_2311_03069.hasDerivAt_generalizedLVIntegral_orbit`.
* `LV_2024_05.tex` lines 957–973:
  `Papers.arxiv_2311_03069.general_predator_intersection_bounds`,
  `Papers.arxiv_2311_03069.general_predator_intersection_bounds_of_q`,
  `Papers.arxiv_2311_03069.general_predator_intersection_upper_W_counterexample`.

## Formalization Notes

* In `LV_2024_05.tex` (arXiv:2311.03069), lines 952 and 963, the upper
  Lambert-$W$ bound is printed as
  $-\overline{F} W(\frac{X_0}{\overline{F}} e^{-X_0/\overline{F}})$ rather than
  $-\overline{F} W(-\frac{X_0}{\overline{F}} e^{-X_0/\overline{F}})$. Since
  $\frac{X_0}{\overline{F}} e^{-X_0/\overline{F}} > 0$, the printed upper bound is
  strictly negative while $X_1 > 0$; see
  `Papers.arxiv_2311_03069.general_predator_intersection_upper_W_counterexample` and
  `Papers.arxiv_2311_03069.general_predator_intersection_bounds`. Also on lines 969 and 1021, the
  final two terms carry $+X_0 / \overline{F}$ in the exponent rather than the sharper
  $-X_0 / \overline{F}$; both chains are proved here.
-/

public section

namespace Papers.arxiv_2311_03069

open Filter MeasureTheory Set Topology

/-! ### General predator-prey rescaling and generalized Lotka-Volterra integral -/

/-- Rescaling $\tilde X(t) = q X(t)$ for $q > 0$ transforms the general predator-prey system
$S' = H(S) - q \varphi(S) X$, $X' = p \varphi(S) X - d X$ into the unit-$q$ form
$S' = H(S) - \varphi(S) \tilde X$, $\tilde X' = p \varphi(S) \tilde X - d \tilde X$ while
preserving predator positivity. -/
theorem generalPredatorPrey_unitQ_rescale {p q d t : ℝ} {H φ S X : ℝ → ℝ}
    (hq : 0 < q)
    (hS : HasDerivAt S (H (S t) - q * φ (S t) * X t) t)
    (hX : HasDerivAt X (p * φ (S t) * X t - d * X t) t) :
    let X_tilde : ℝ → ℝ := fun u ↦ q * X u
    HasDerivAt S (H (S t) - φ (S t) * X_tilde t) t ∧
    HasDerivAt X_tilde (p * φ (S t) * X_tilde t - d * X_tilde t) t ∧
    (0 < X_tilde t ↔ 0 < X t) := by
  intro X_tilde
  refine ⟨hS.congr_deriv (by dsimp only [X_tilde]; ring),
    (hX.const_mul q).congr_deriv (by dsimp only [X_tilde]; ring),
    mul_pos_iff_of_pos_left hq⟩

/-- Generalized Lotka-Volterra Lyapunov integral
$V_c(X, S) = \int_{S_0}^S (p - d / \varphi(u))\, \mathrm{d}u + X - c \ln X$. -/
noncomputable def generalizedLVIntegral (p d : ℝ) (φ : ℝ → ℝ) (S₀ c X S : ℝ) : ℝ :=
  (∫ u in S₀..S, (p - d / φ u)) + X - c * Real.log X

/-- Definitional unfolding of `generalizedLVIntegral`. -/
theorem generalizedLVIntegral_def :
    generalizedLVIntegral = fun p d φ S₀ c X S ↦
      (∫ u in S₀..S, (p - d / φ u)) + X - c * Real.log X := by rfl

@[simp, grind =]
theorem generalizedLVIntegral_apply (p d : ℝ) (φ : ℝ → ℝ) (S₀ c X S : ℝ) :
    generalizedLVIntegral p d φ S₀ c X S =
      (∫ u in S₀..S, (p - d / φ u)) + X - c * Real.log X := by rfl

/-- At the base prey level $S = S_0$, `generalizedLVIntegral` reduces to $X - c \ln X$. -/
theorem generalizedLVIntegral_same (p d : ℝ) (φ : ℝ → ℝ) (S₀ c X : ℝ) :
    generalizedLVIntegral p d φ S₀ c X S₀ = X - c * Real.log X := by simp

/-- Partial derivative of `generalizedLVIntegral` with respect to $X$ away from zero:
$\frac{\partial V_c}{\partial X}(X, S) = 1 - \frac{c}{X}$. -/
theorem hasDerivAt_generalizedLVIntegral_left {p d S₀ c X S : ℝ} {φ : ℝ → ℝ} (hX : X ≠ 0) :
    HasDerivAt (fun x ↦ generalizedLVIntegral p d φ S₀ c x S) (1 - c / X) X := by
  simp_rw [generalizedLVIntegral_apply]
  refine (((hasDerivAt_id X).const_add _).sub ((Real.hasDerivAt_log hX).const_mul c)).congr_deriv ?_
  ring

private lemma hasDerivAt_integral_sub_div {p d S₀ S : ℝ} {φ : ℝ → ℝ}
    (hS₀ : 0 < S₀) (hS : 0 < S) (hφ_cont : ContinuousOn φ (Set.Ioi 0))
    (hφ_nz : ∀ u ∈ Set.uIcc S₀ S, φ u ≠ 0) :
    HasDerivAt (fun s ↦ ∫ u in S₀..s, (p - d / φ u)) (p - d / φ S) S := by
  have huIcc_sub : Set.uIcc S₀ S ⊆ Set.Ioi 0 := fun u hu ↦
    lt_of_lt_of_le (lt_min hS₀ hS)
      ((Set.mem_uIcc.mp hu).elim (fun h ↦ le_trans (min_le_left _ _) h.1)
        (fun h ↦ le_trans (min_le_right _ _) h.1))
  have hg_uIcc : ContinuousOn (fun u ↦ p - d / φ u) (Set.uIcc S₀ S) :=
    continuousOn_const.sub (continuousOn_const.div (hφ_cont.mono huIcc_sub) hφ_nz)
  have hint : IntervalIntegrable (fun u ↦ p - d / φ u) volume S₀ S :=
    hg_uIcc.intervalIntegrable
  let δ : ℝ := S / 2
  have hδ_pos : 0 < δ := half_pos hS
  have hδ_lt : δ < S := half_lt_self hS
  let φ_ext : ℝ → ℝ := fun u ↦ φ (max δ u)
  have hφ_ext_cont : Continuous φ_ext :=
    hφ_cont.comp_continuous (continuous_const.max continuous_id)
      fun u ↦ lt_of_lt_of_le hδ_pos (le_max_left δ u)
  let g_ext : ℝ → ℝ := fun u ↦ p - d / φ_ext u
  have hg_meas : StronglyMeasurableAtFilter (fun u ↦ p - d / φ u) (𝓝 S) volume := by
    have hsm : StronglyMeasurable g_ext :=
      (measurable_const.sub (measurable_const.div hφ_ext_cont.measurable)).stronglyMeasurable
    exact ⟨Set.Ioi δ, Ioi_mem_nhds hδ_lt, hsm.aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
        simp only [g_ext, φ_ext, max_eq_right (le_of_lt hu)])⟩
  have hφS_nz : φ S ≠ 0 := hφ_nz S Set.right_mem_uIcc
  have hg_at : ContinuousAt (fun u ↦ p - d / φ u) S :=
    continuousAt_const.sub
      (continuousAt_const.div (hφ_cont.continuousAt (Ioi_mem_nhds hS)) hφS_nz)
  exact intervalIntegral.integral_hasDerivAt_right hint hg_meas hg_at

/-- Partial derivative of `generalizedLVIntegral` with respect to $S > 0$: when $S_0 > 0$,
$\varphi$ is continuous on $(0, \infty)$, and $\varphi$ does not vanish between $S_0$ and $S$,
$\frac{\partial V_c}{\partial S}(X, S) = p - \frac{d}{\varphi(S)}$. -/
theorem hasDerivAt_generalizedLVIntegral_right {p d S₀ c X S : ℝ} {φ : ℝ → ℝ}
    (hS₀ : 0 < S₀) (hS : 0 < S) (hφ_cont : ContinuousOn φ (Set.Ioi 0))
    (hφ_nz : ∀ u ∈ Set.uIcc S₀ S, φ u ≠ 0) :
    HasDerivAt (fun s ↦ generalizedLVIntegral p d φ S₀ c X s) (p - d / φ S) S := by
  simp_rw [generalizedLVIntegral_apply, add_sub_assoc]
  exact (hasDerivAt_integral_sub_div hS₀ hS hφ_cont hφ_nz).add_const (X - c * Real.log X)

/-- Orbital derivative of `generalizedLVIntegral` along a positive trajectory of
$S' = H(S) - \varphi(S) X$, $X' = p \varphi(S) X - d X$:
$\frac{\mathrm{d}}{\mathrm{d}t} V_c(X(t), S(t)) =
(p \varphi(S(t)) - d)(H(S(t)) / \varphi(S(t)) - c)$. -/
theorem hasDerivAt_generalizedLVIntegral_orbit {p d S₀ c t : ℝ} {H φ X S : ℝ → ℝ}
    (hS₀ : 0 < S₀) (hSt : 0 < S t) (hXt : 0 < X t)
    (hφ_cont : ContinuousOn φ (Set.Ioi 0))
    (hφ_nz : ∀ u ∈ Set.uIcc S₀ (S t), φ u ≠ 0)
    (hS : HasDerivAt S (H (S t) - φ (S t) * X t) t)
    (hX : HasDerivAt X (p * φ (S t) * X t - d * X t) t) :
    HasDerivAt (fun u ↦ generalizedLVIntegral p d φ S₀ c (X u) (S u))
      ((p * φ (S t) - d) * (H (S t) / φ (S t) - c)) t := by
  simp_rw [generalizedLVIntegral_apply, add_sub_assoc]
  have hint_d : HasDerivAt (fun u ↦ ∫ v in S₀..S u, (p - d / φ v))
      ((p - d / φ (S t)) * (H (S t) - φ (S t) * X t)) t :=
    (hasDerivAt_integral_sub_div hS₀ hSt hφ_cont hφ_nz).comp t hS
  have hx_d : HasDerivAt (fun u ↦ X u - c * Real.log (X u))
      ((p * φ (S t) * X t - d * X t) - c * ((X t)⁻¹ * (p * φ (S t) * X t - d * X t))) t :=
    hX.sub (((Real.hasDerivAt_log hXt.ne').comp t hX).const_mul c)
  have hφSt_nz : φ (S t) ≠ 0 := hφ_nz (S t) Set.right_mem_uIcc
  refine (hint_d.add hx_d).congr_deriv ?_
  field_simp [hφSt_nz, hXt.ne']
  ring

/-! ### Repaired general predator-prey intersection bounds -/

private lemma strictAntiOn_sub_mul_log (c : ℝ) :
    StrictAntiOn (fun x ↦ x - c * Real.log x) (Set.Ioc 0 c) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 c) ?_ fun x hx ↦ ?_
  · exact continuousOn_id.sub (continuousOn_const.mul
      (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Ioc 0 c) ↦ hx.1.ne'))
  · rw [interior_Ioc] at hx
    have hd : HasDerivAt (fun u ↦ u - c * Real.log u) (1 - c * x⁻¹) x :=
      (hasDerivAt_id x).sub ((Real.hasDerivAt_log hx.1.ne').const_mul c)
    rw [hd.deriv]
    have hcx : 1 < c * x⁻¹ := by
      rw [← div_eq_mul_inv, one_lt_div hx.1]; exact hx.2
    linarith

private lemma strictMonoOn_sub_mul_log {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun x ↦ x - c * Real.log x) (Set.Ici c) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici c) ?_ fun x hx ↦ ?_
  · exact continuousOn_id.sub (continuousOn_const.mul
      (Real.continuousOn_log.mono fun x (hx : x ∈ Set.Ici c) ↦ (hc.trans_le hx).ne'))
  · rw [interior_Ici] at hx
    have hx0 : 0 < x := hc.trans hx
    have hd : HasDerivAt (fun u ↦ u - c * Real.log u) (1 - c * x⁻¹) x :=
      (hasDerivAt_id x).sub ((Real.hasDerivAt_log hx0.ne').const_mul c)
    rw [hd.deriv]
    have hcx : c * x⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hx0]; exact hx
    linarith

/-- First-hit time $t > a$ where continuous $f$ reaches $c$ from $f(a) < c$. -/
theorem exists_first_hit_ge {f : ℝ → ℝ} {a c : ℝ} (hf : Continuous f) (hfa : f a < c)
    (hex : ∃ T ≥ a, c ≤ f T) :
    ∃ t > a, f t = c ∧ ∀ r ∈ Set.Ico a t, f r < c := by
  rcases hex with ⟨T, hTa, hcT⟩
  let S : Set ℝ := Set.Ici a ∩ f ⁻¹' Set.Ici c
  have hbdd : BddBelow S := ⟨a, fun _ hr ↦ hr.1⟩
  have hmem : sInf S ∈ S :=
    (isClosed_Ici.inter (isClosed_Ici.preimage hf)).csInf_mem ⟨T, hTa, hcT⟩ hbdd
  set t := sInf S
  have hgt : a < t := lt_of_le_of_ne hmem.1 fun heq ↦ by
    have hge : c ≤ f a := heq ▸ hmem.2; linarith
  have hlt_before : ∀ r ∈ Set.Ico a t, f r < c := fun r hr ↦ by
    by_contra hge; push Not at hge; exact not_le_of_gt hr.2 (csInf_le hbdd ⟨hr.1, hge⟩)
  refine ⟨t, hgt, le_antisymm ?_ hmem.2, hlt_before⟩
  by_contra hgt_t; push Not at hgt_t
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hgt.le hf.continuousOn ⟨hfa.le, hgt_t.le⟩
  exact absurd hw_eq
    (hlt_before w ⟨hw_mem.1, lt_of_le_of_ne hw_mem.2 fun h ↦ by subst h; linarith⟩).ne

/-- First-hit time $t > a$ where continuous $f$ drops to $c$ from $c < f(a)$. -/
theorem exists_first_hit_le {f : ℝ → ℝ} {a c : ℝ} (hf : Continuous f) (hfa : c < f a)
    (hex : ∃ T ≥ a, f T ≤ c) :
    ∃ t > a, f t = c ∧ ∀ r ∈ Set.Ico a t, c < f r := by
  rcases hex with ⟨T, hTa, hTc⟩
  obtain ⟨t, hgt, heq, hlt⟩ := exists_first_hit_ge hf.neg (neg_lt_neg hfa) ⟨T, hTa, neg_le_neg hTc⟩
  exact ⟨t, hgt, neg_inj.mp heq, fun r hr ↦ neg_lt_neg_iff.mp (hlt r hr)⟩

/-- Left-neighborhood strict decrease from positive derivative at $t > a$. -/
theorem exists_Ioo_left_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {a t d : ℝ}
    (hat : a < t) (hd : 0 < d) (hf : HasDerivAt f d t) :
    ∃ w ∈ Set.Ioo a t, f w < f t := by
  have hev : ∀ᶠ h in 𝓝[<] (0 : ℝ), 0 < h⁻¹ • (f (t + h) - f t) :=
    hf.tendsto_slope_zero_left.eventually (Ioi_mem_nhds hd)
  obtain ⟨h, hh_pos, hh_ioo⟩ := (hev.and (Ioo_mem_nhdsLT (sub_neg.mpr hat))).exists
  refine ⟨t + h, ⟨by linarith [hh_ioo.1], by linarith [hh_ioo.2]⟩, ?_⟩
  have hpos_mul : 0 < h⁻¹ * (f (t + h) - f t) := by simpa only [smul_eq_mul] using hh_pos
  nlinarith [inv_lt_zero.mpr hh_ioo.2]

/-- Left-neighborhood strict increase from negative derivative at $t > a$. -/
theorem exists_Ioo_left_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {a t d : ℝ}
    (hat : a < t) (hd : d < 0) (hf : HasDerivAt f d t) :
    ∃ w ∈ Set.Ioo a t, f t < f w := by
  obtain ⟨w, hw, hlt⟩ := exists_Ioo_left_lt_of_hasDerivAt_pos hat (neg_pos.mpr hd) hf.neg
  exact ⟨w, hw, neg_lt_neg_iff.mp hlt⟩

/-- Monotonicity on $[a, b]$ from nonnegative derivative on $(a, b)$. -/
theorem monoOn_Icc_hd {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (h : ∀ t ∈ Set.Ioo a b, 0 ≤ f' t) :
    MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc a b)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ h t (by rwa [interior_Icc] at ht))

/-- Antitonicity on $[a, b]$ from nonpositive derivative on $(a, b)$. -/
theorem antiOn_Icc_hd {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (h : ∀ t ∈ Set.Ioo a b, f' t ≤ 0) :
    AntitoneOn f (Set.Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc a b)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ h t (by rwa [interior_Icc] at ht))

/-- Strict monotonicity on $[a, b]$ from positive derivative on $(a, b)$. -/
theorem strictMonoOn_Icc_hd {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (h : ∀ t ∈ Set.Ioo a b, 0 < f' t) :
    StrictMonoOn f (Set.Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hf t ⟨ht.1.le, ht.2.le⟩).deriv]; exact h t ht

private lemma strictAntiOn_Icc_hd {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (h : ∀ t ∈ Set.Ioo a b, f' t < 0) :
    StrictAntiOn f (Set.Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hf t ⟨ht.1.le, ht.2.le⟩).deriv]; exact h t ht

/-- Monotonicity on $[a, \infty)$ from nonnegative derivative on $(a, \infty)$. -/
theorem monoOn_Ici_hd {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t ≥ a, HasDerivAt f (f' t) t) (h : ∀ t > a, 0 ≤ f' t) :
    MonotoneOn f (Set.Ici a) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici a)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ h t (by rwa [interior_Ici] at ht))

/-- Antitonicity on $[a, \infty)$ from nonpositive derivative on $(a, \infty)$. -/
theorem antiOn_Ici_hd {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t ≥ a, HasDerivAt f (f' t) t) (h : ∀ t > a, f' t ≤ 0) :
    AntitoneOn f (Set.Ici a) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ici a)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ h t (by rwa [interior_Ici] at ht))

private lemma two_sided_pade_chain_of_sol_bounds {X₀ X₁ F_lo F_hi : ℝ}
    (hFlo : 0 < F_lo) (hFlo_hi : F_lo < F_hi) (hFhi : F_hi < X₀)
    (hlow : F_lo * invIntegralSol (X₀ / F_lo) < X₁)
    (hhigh : X₁ < F_hi * invIntegralSol (X₀ / F_hi)) :
    (-F_lo * Real.lambertW (-(X₀ / F_lo) * Real.exp (-X₀ / F_lo)) < X₁ ∧
      X₁ < -F_hi * Real.lambertW (-(X₀ / F_hi) * Real.exp (-X₀ / F_hi))) ∧
    (invIntegralFactor (X₀ / F_lo) * X₀ * Real.exp (-X₀ / F_lo) < X₁ ∧
      X₁ < invIntegralFactor (X₀ / F_hi) * X₀ * Real.exp (-X₀ / F_hi)) ∧
    Real.exp (-X₀ / F_lo) <
      padeLowerBound ((X₀ / F_lo) * Real.exp (-X₀ / F_lo)) * Real.exp (-X₀ / F_lo) ∧
    padeLowerBound ((X₀ / F_lo) * Real.exp (-X₀ / F_lo)) * Real.exp (-X₀ / F_lo) < X₁ / X₀ ∧
    X₁ / X₀ < padeUpperBound ((X₀ / F_hi) * Real.exp (-X₀ / F_hi)) * Real.exp (-X₀ / F_hi) ∧
    padeUpperBound ((X₀ / F_hi) * Real.exp (-X₀ / F_hi)) * Real.exp (-X₀ / F_hi) <
      padeLinearBound ((X₀ / F_hi) * Real.exp (-X₀ / F_hi)) * Real.exp (-X₀ / F_hi) ∧
    padeLinearBound ((X₀ / F_hi) * Real.exp (-X₀ / F_hi)) * Real.exp (-X₀ / F_hi) <
      Real.exp (1 - X₀ / F_hi) ∧
    padeUpperBound ((X₀ / F_hi) * Real.exp (-X₀ / F_hi)) * Real.exp (-X₀ / F_hi) <
      padeLinearBound ((X₀ / F_hi) * Real.exp (-X₀ / F_hi)) * Real.exp (X₀ / F_hi) ∧
    padeLinearBound ((X₀ / F_hi) * Real.exp (-X₀ / F_hi)) * Real.exp (X₀ / F_hi) <
      Real.exp (1 + X₀ / F_hi) := by
  set Y_lo := (X₀ / F_lo) * Real.exp (-X₀ / F_lo)
  set Y_hi := (X₀ / F_hi) * Real.exp (-X₀ / F_hi)
  set z₁ := padeLowerBound Y_lo; set z₂ := padeUpperBound Y_hi; set z₀ := padeLinearBound Y_hi
  have hFhi_pos : 0 < F_hi := hFlo.trans hFlo_hi
  have hX₀_pos : 0 < X₀ := hFhi_pos.trans hFhi
  have hy_lo : 1 < X₀ / F_lo := (one_lt_div hFlo).mpr (hFlo_hi.trans hFhi)
  have hy_hi : 1 < X₀ / F_hi := (one_lt_div hFhi_pos).mpr hFhi
  have hneg_lo : -(X₀ / F_lo) = -X₀ / F_lo := (neg_div F_lo X₀).symm
  have hneg_hi : -(X₀ / F_hi) = -X₀ / F_hi := (neg_div F_hi X₀).symm
  have hW_lo : -F_lo * Real.lambertW (-(X₀ / F_lo) * Real.exp (-X₀ / F_lo)) =
      F_lo * invIntegralSol (X₀ / F_lo) := by rw [invIntegralSol_apply, hneg_lo]; ring
  have hW_hi : -F_hi * Real.lambertW (-(X₀ / F_hi) * Real.exp (-X₀ / F_hi)) =
      F_hi * invIntegralSol (X₀ / F_hi) := by rw [invIntegralSol_apply, hneg_hi]; ring
  have hfac_lo : invIntegralFactor (X₀ / F_lo) * X₀ * Real.exp (-X₀ / F_lo) =
      F_lo * invIntegralSol (X₀ / F_lo) := by
    rw [invIntegralSol_eq_mul hy_lo, hneg_lo]; field_simp [hFlo.ne']
  have hfac_hi : invIntegralFactor (X₀ / F_hi) * X₀ * Real.exp (-X₀ / F_hi) =
      F_hi * invIntegralSol (X₀ / F_hi) := by
    rw [invIntegralSol_eq_mul hy_hi, hneg_hi]; field_simp [hFhi_pos.ne']
  rcases invIntegralFactor_bounds hy_lo with ⟨h1_z1, hz1_zlo, -, -, -⟩
  rcases invIntegralFactor_bounds hy_hi with ⟨-, -, hzhi_z2, hz2_z0, hz0_e⟩
  have hYlo_eq : (X₀ / F_lo) * Real.exp (-(X₀ / F_lo)) = Y_lo := by rw [hneg_lo]
  have hYhi_eq : (X₀ / F_hi) * Real.exp (-(X₀ / F_hi)) = Y_hi := by rw [hneg_hi]
  rw [hYlo_eq] at h1_z1 hz1_zlo
  rw [hYhi_eq] at hzhi_z2 hz2_z0 hz0_e
  have hc1 : Real.exp (-X₀ / F_lo) < z₁ * Real.exp (-X₀ / F_lo) := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right h1_z1 (Real.exp_pos _)
  have hc2 : z₁ * Real.exp (-X₀ / F_lo) < X₁ / X₀ :=
    (mul_lt_mul_of_pos_right hz1_zlo (Real.exp_pos _)).trans <| (lt_div_iff₀ hX₀_pos).mpr <|
      by linarith [hfac_lo ▸ hlow]
  have hc3 : X₁ / X₀ < z₂ * Real.exp (-X₀ / F_hi) :=
    ((div_lt_iff₀ hX₀_pos).mpr (by linarith [hfac_hi ▸ hhigh])).trans
      (mul_lt_mul_of_pos_right hzhi_z2 (Real.exp_pos _))
  have hc4 : z₂ * Real.exp (-X₀ / F_hi) < z₀ * Real.exp (-X₀ / F_hi) :=
    mul_lt_mul_of_pos_right hz2_z0 (Real.exp_pos _)
  have hc5 : z₀ * Real.exp (-X₀ / F_hi) < Real.exp (1 - X₀ / F_hi) :=
    (mul_lt_mul_of_pos_right hz0_e (Real.exp_pos _)).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  have hz0_pos : 0 < z₀ := (zero_lt_one.trans (one_lt_invIntegralFactor hy_hi)).trans
    (hzhi_z2.trans hz2_z0)
  have hc6 : z₂ * Real.exp (-X₀ / F_hi) < z₀ * Real.exp (X₀ / F_hi) :=
    hc4.trans (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (by linarith [zero_lt_one.trans hy_hi])) hz0_pos)
  have hc7 : z₀ * Real.exp (X₀ / F_hi) < Real.exp (1 + X₀ / F_hi) :=
    (mul_lt_mul_of_pos_right hz0_e (Real.exp_pos _)).trans_eq (by rw [← Real.exp_add])
  exact ⟨⟨hW_lo ▸ hlow, hW_hi ▸ hhigh⟩, ⟨hfac_lo ▸ hlow, hfac_hi ▸ hhigh⟩,
    hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩

/-- Two-sided predator biomass bounds at a prey-level return $S(t_1) = S(t_0)$ for a positive
trajectory of $S' = H(S) - \varphi(S) X$, $X' = p \varphi(S) X - d X$: when $t_0 < t_1$,
$p, d, F_{\mathrm{lo}} > 0$, $F_{\mathrm{hi}} < X(t_0)$, $\varphi$ is continuous on $(0, \infty)$
and positive along the trajectory on $[t_0, t_1]$, and $\varphi(S(t)) < d / p$ and
$F_{\mathrm{lo}} < H(S(t)) / \varphi(S(t)) < F_{\mathrm{hi}}$ hold on $(t_0, t_1)$, the return
predator biomass $X(t_1)$ satisfies the repaired Lambert-$W$ bounds, the exact integral-factor
bounds, and both the negative-exponent and positive-exponent first-order Padé inequality chains. -/
theorem general_predator_intersection_bounds {p d F_lo F_hi t₀ t₁ : ℝ} {H φ X S : ℝ → ℝ}
    (ht : t₀ < t₁) (hp : 0 < p) (hd : 0 < d)
    (hFlo : 0 < F_lo) (hFhi : F_hi < X t₀)
    (hφ_cont : ContinuousOn φ (Set.Ioi 0))
    (hpos : ∀ t ∈ Set.Icc t₀ t₁, 0 < S t ∧ 0 < X t ∧ 0 < φ (S t))
    (hS_ode : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S (H (S t) - φ (S t) * X t) t)
    (hX_ode : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt X (p * φ (S t) * X t - d * X t) t)
    (hS_ret : S t₁ = S t₀)
    (hIoo : ∀ t ∈ Set.Ioo t₀ t₁,
      φ (S t) < d / p ∧ F_lo < H (S t) / φ (S t) ∧ H (S t) / φ (S t) < F_hi) :
    let X₀ := X t₀; let X₁ := X t₁
    let Y_lo := (X₀ / F_lo) * Real.exp (-X₀ / F_lo)
    let Y_hi := (X₀ / F_hi) * Real.exp (-X₀ / F_hi)
    let z₁ := padeLowerBound Y_lo
    let z₂ := padeUpperBound Y_hi
    let z₀ := padeLinearBound Y_hi
    (-F_lo * Real.lambertW (-(X₀ / F_lo) * Real.exp (-X₀ / F_lo)) < X₁ ∧
      X₁ < -F_hi * Real.lambertW (-(X₀ / F_hi) * Real.exp (-X₀ / F_hi))) ∧
    (invIntegralFactor (X₀ / F_lo) * X₀ * Real.exp (-X₀ / F_lo) < X₁ ∧
      X₁ < invIntegralFactor (X₀ / F_hi) * X₀ * Real.exp (-X₀ / F_hi)) ∧
    Real.exp (-X₀ / F_lo) < z₁ * Real.exp (-X₀ / F_lo) ∧
    z₁ * Real.exp (-X₀ / F_lo) < X₁ / X₀ ∧
    X₁ / X₀ < z₂ * Real.exp (-X₀ / F_hi) ∧
    z₂ * Real.exp (-X₀ / F_hi) < z₀ * Real.exp (-X₀ / F_hi) ∧
    z₀ * Real.exp (-X₀ / F_hi) < Real.exp (1 - X₀ / F_hi) ∧
    z₂ * Real.exp (-X₀ / F_hi) < z₀ * Real.exp (X₀ / F_hi) ∧
    z₀ * Real.exp (X₀ / F_hi) < Real.exp (1 + X₀ / F_hi) := by
  have hm_mem : (t₀ + t₁) / 2 ∈ Set.Ioo t₀ t₁ := ⟨by linarith, by linarith⟩
  have hFlo_hi : F_lo < F_hi := (hIoo _ hm_mem).2.1.trans (hIoo _ hm_mem).2.2
  have hFhi_pos : 0 < F_hi := hFlo.trans hFlo_hi
  have ht0_mem : t₀ ∈ Set.Icc t₀ t₁ := ⟨le_rfl, ht.le⟩
  have ht1_mem : t₁ ∈ Set.Icc t₀ t₁ := ⟨ht.le, le_rfl⟩
  have hS_cont : ContinuousOn S (Set.Icc t₀ t₁) :=
    fun t hmem ↦ (hS_ode t hmem).continuousAt.continuousWithinAt
  have hφ_nz : ∀ t ∈ Set.Icc t₀ t₁, ∀ u ∈ Set.uIcc (S t₀) (S t), φ u ≠ 0 := by
    intro t hmem u hu
    have hcont_sub : ContinuousOn S (Set.uIcc t₀ t) := by
      rw [Set.uIcc_of_le hmem.1]; exact hS_cont.mono (Set.Icc_subset_Icc_right hmem.2)
    obtain ⟨τ, hτ_mem, rfl⟩ := intermediate_value_uIcc hcont_sub hu
    rw [Set.uIcc_of_le hmem.1] at hτ_mem
    exact (hpos τ ⟨hτ_mem.1, hτ_mem.2.trans hmem.2⟩).2.2.ne'
  have hpφ_lt : ∀ t ∈ Set.Ioo t₀ t₁, p * φ (S t) < d := fun t hmem ↦ by
    have hlt := mul_lt_mul_of_pos_left (hIoo t hmem).1 hp
    rwa [mul_div_cancel₀ _ hp.ne'] at hlt
  have hX1_lt_X0 : X t₁ < X t₀ :=
    (strictAntiOn_Icc_hd hX_ode fun t hmem ↦ by
      have hdiv : p * φ (S t) / d < 1 := (div_lt_one hd).mpr (hpφ_lt t hmem)
      have hfac : p * φ (S t) * X t - d * X t = d * (p * φ (S t) / d - 1) * X t := by
        field_simp [hd.ne']
      rw [hfac]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd (sub_neg.mpr hdiv))
        (hpos t ⟨hmem.1.le, hmem.2.le⟩).2.1) ht0_mem ht1_mem ht
  have hV_deriv : ∀ (c : ℝ), ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun u ↦ generalizedLVIntegral p d φ (S t₀) c (X u) (S u))
        ((p * φ (S t) - d) * (H (S t) / φ (S t) - c)) t := fun c t hmem ↦
    hasDerivAt_generalizedLVIntegral_orbit (hpos t₀ ht0_mem).1 (hpos t hmem).1 (hpos t hmem).2.1
      hφ_cont (hφ_nz t hmem) (hS_ode t hmem) (hX_ode t hmem)
  have hpsi_lo_lt : X t₁ - F_lo * Real.log (X t₁) < X t₀ - F_lo * Real.log (X t₀) := by
    have hlt := (strictAntiOn_Icc_hd (hV_deriv F_lo) fun t hmem ↦
      mul_neg_of_neg_of_pos (sub_neg.mpr (hpφ_lt t hmem)) (sub_pos.mpr (hIoo t hmem).2.1))
      ht0_mem ht1_mem ht
    simpa [hS_ret] using hlt
  have hpsi_hi_gt : X t₀ - F_hi * Real.log (X t₀) < X t₁ - F_hi * Real.log (X t₁) := by
    have hlt := (strictMonoOn_Icc_hd (hV_deriv F_hi) fun t hmem ↦
      mul_pos_of_neg_of_neg (sub_neg.mpr (hpφ_lt t hmem)) (sub_neg.mpr (hIoo t hmem).2.2))
      ht0_mem ht1_mem ht
    simpa [hS_ret] using hlt
  have hy_lo : 1 < X t₀ / F_lo := (one_lt_div hFlo).mpr (hFlo_hi.trans hFhi)
  have hy_hi : 1 < X t₀ / F_hi := (one_lt_div hFhi_pos).mpr hFhi
  set X_lo := F_lo * invIntegralSol (X t₀ / F_lo)
  set X_hi := F_hi * invIntegralSol (X t₀ / F_hi)
  have hXlo_pos : 0 < X_lo := mul_pos hFlo (invIntegralSol_pos hy_lo)
  have hXlo_lt : X_lo < F_lo := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (invIntegralSol_lt_one hy_lo) hFlo
  have hXlo_eq : X_lo - F_lo * Real.log X_lo = X t₀ - F_lo * Real.log (X t₀) :=
    (scaled_log_sub_eq_iff hFlo hXlo_pos hXlo_lt (hFlo_hi.trans hFhi)).mpr rfl
  have hXhi_pos : 0 < X_hi := mul_pos hFhi_pos (invIntegralSol_pos hy_hi)
  have hXhi_lt : X_hi < F_hi := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (invIntegralSol_lt_one hy_hi) hFhi_pos
  have hXhi_eq : X_hi - F_hi * Real.log X_hi = X t₀ - F_hi * Real.log (X t₀) :=
    (scaled_log_sub_eq_iff hFhi_pos hXhi_pos hXhi_lt hFhi).mpr rfl
  have hlow : X_lo < X t₁ := by
    by_contra hle; push Not at hle
    have hge := (strictAntiOn_sub_mul_log F_lo).antitoneOn
      ⟨(hpos t₁ ht1_mem).2.1, hle.trans hXlo_lt.le⟩ ⟨hXlo_pos, hXlo_lt.le⟩ hle
    linarith [hXlo_eq]
  have hhigh : X t₁ < X_hi := by
    by_contra hle; push Not at hle
    rcases le_or_gt (X t₁) F_hi with h1 | h1
    · have hle_psi := (strictAntiOn_sub_mul_log F_hi).antitoneOn
        ⟨hXhi_pos, hXhi_lt.le⟩ ⟨(hpos t₁ ht1_mem).2.1, h1⟩ hle
      linarith [hXhi_eq]
    · have hle_psi := (strictMonoOn_sub_mul_log hFhi_pos).monotoneOn
        h1.le hFhi.le hX1_lt_X0.le
      linarith
  exact two_sided_pade_chain_of_sol_bounds hFlo hFlo_hi hFhi hlow hhigh

/-- General-$q$ version of `general_predator_intersection_bounds` for a positive trajectory of
$S' = H(S) - q \varphi(S) X$, $X' = p \varphi(S) X - d X$ with $q > 0$, where the prey-nullcline
ratio $H(S(t)) / (q \varphi(S(t)))$ lies strictly between $F_{\mathrm{lo}}$ and $F_{\mathrm{hi}}$
on $(t_0, t_1)$ and $F_{\mathrm{hi}} < X(t_0)$. -/
theorem general_predator_intersection_bounds_of_q {p q d F_lo F_hi t₀ t₁ : ℝ} {H φ X S : ℝ → ℝ}
    (ht : t₀ < t₁) (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (hFlo : 0 < F_lo) (hFhi : F_hi < X t₀)
    (hφ_cont : ContinuousOn φ (Set.Ioi 0))
    (hpos : ∀ t ∈ Set.Icc t₀ t₁, 0 < S t ∧ 0 < X t ∧ 0 < φ (S t))
    (hS_ode : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S (H (S t) - q * φ (S t) * X t) t)
    (hX_ode : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt X (p * φ (S t) * X t - d * X t) t)
    (hS_ret : S t₁ = S t₀)
    (hIoo : ∀ t ∈ Set.Ioo t₀ t₁,
      φ (S t) < d / p ∧ F_lo < H (S t) / (q * φ (S t)) ∧ H (S t) / (q * φ (S t)) < F_hi) :
    let X₀ := X t₀; let X₁ := X t₁
    let Y_lo := (X₀ / F_lo) * Real.exp (-X₀ / F_lo)
    let Y_hi := (X₀ / F_hi) * Real.exp (-X₀ / F_hi)
    let z₁ := padeLowerBound Y_lo
    let z₂ := padeUpperBound Y_hi
    let z₀ := padeLinearBound Y_hi
    (-F_lo * Real.lambertW (-(X₀ / F_lo) * Real.exp (-X₀ / F_lo)) < X₁ ∧
      X₁ < -F_hi * Real.lambertW (-(X₀ / F_hi) * Real.exp (-X₀ / F_hi))) ∧
    (invIntegralFactor (X₀ / F_lo) * X₀ * Real.exp (-X₀ / F_lo) < X₁ ∧
      X₁ < invIntegralFactor (X₀ / F_hi) * X₀ * Real.exp (-X₀ / F_hi)) ∧
    Real.exp (-X₀ / F_lo) < z₁ * Real.exp (-X₀ / F_lo) ∧
    z₁ * Real.exp (-X₀ / F_lo) < X₁ / X₀ ∧
    X₁ / X₀ < z₂ * Real.exp (-X₀ / F_hi) ∧
    z₂ * Real.exp (-X₀ / F_hi) < z₀ * Real.exp (-X₀ / F_hi) ∧
    z₀ * Real.exp (-X₀ / F_hi) < Real.exp (1 - X₀ / F_hi) ∧
    z₂ * Real.exp (-X₀ / F_hi) < z₀ * Real.exp (X₀ / F_hi) ∧
    z₀ * Real.exp (X₀ / F_hi) < Real.exp (1 + X₀ / F_hi) := by
  let X_tilde : ℝ → ℝ := fun u ↦ q * X u
  have hresc : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt S (H (S t) - φ (S t) * X_tilde t) t ∧
      HasDerivAt X_tilde (p * φ (S t) * X_tilde t - d * X_tilde t) t ∧
      (0 < X_tilde t ↔ 0 < X t) :=
    fun t hmem ↦ generalPredatorPrey_unitQ_rescale hq (hS_ode t hmem) (hX_ode t hmem)
  have hunit := general_predator_intersection_bounds (H := H) (φ := φ) (X := X_tilde) (S := S)
    ht hp hd (mul_pos hq hFlo) (mul_lt_mul_of_pos_left hFhi hq) hφ_cont
    (fun t hmem ↦ ⟨(hpos t hmem).1, (hresc t hmem).2.2.mpr (hpos t hmem).2.1, (hpos t hmem).2.2⟩)
    (fun t hmem ↦ (hresc t hmem).1) (fun t hmem ↦ (hresc t hmem).2.1) hS_ret
    fun t hmem ↦ by
      rcases hIoo t hmem with ⟨hφ_lt, hlo_lt, hhi_lt⟩
      have hdiv_eq : H (S t) / φ (S t) = q * (H (S t) / (q * φ (S t))) := by
        field_simp [hq.ne']
      exact ⟨hφ_lt, hdiv_eq ▸ mul_lt_mul_of_pos_left hlo_lt hq,
        hdiv_eq ▸ mul_lt_mul_of_pos_left hhi_lt hq⟩
  have hrat_lo : X_tilde t₀ / (q * F_lo) = X t₀ / F_lo := mul_div_mul_left _ _ hq.ne'
  have hrat_hi : X_tilde t₀ / (q * F_hi) = X t₀ / F_hi := mul_div_mul_left _ _ hq.ne'
  have hrat_X : X_tilde t₁ / X_tilde t₀ = X t₁ / X t₀ := mul_div_mul_left _ _ hq.ne'
  have hneg_lo : -X_tilde t₀ / (q * F_lo) = -X t₀ / F_lo := by
    dsimp only [X_tilde]; field_simp [hq.ne']
  have hneg_hi : -X_tilde t₀ / (q * F_hi) = -X t₀ / F_hi := by
    dsimp only [X_tilde]; field_simp [hq.ne']
  dsimp only at hunit ⊢
  rw [hrat_lo, hrat_hi, hrat_X, hneg_lo, hneg_hi] at hunit
  rcases hunit with ⟨⟨hw1, hw2⟩, ⟨hf1, hf2⟩, rest⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, rest⟩
  · exact lt_of_mul_lt_mul_left (by dsimp only [X_tilde] at hw1; linarith) hq.le
  · exact lt_of_mul_lt_mul_left (by dsimp only [X_tilde] at hw2; linarith) hq.le
  · exact lt_of_mul_lt_mul_left (by dsimp only [X_tilde] at hf1; linarith) hq.le
  · exact lt_of_mul_lt_mul_left (by dsimp only [X_tilde] at hf2; linarith) hq.le

/-- Counterexample to the unnegated upper Lambert-$W$ expression printed on lines 952 and 963:
there exists a global positive trajectory $(X, S)$ on $\mathbb{R}$ of the general predator-prey
system with $H(S) = S$, $\varphi(S) = S$, $p = q = d = 1$, $F_{\mathrm{lo}} = 1 / 2$, and
$F_{\mathrm{hi}} = 3 / 2$, starting at $X(0) = 2 > F_{\mathrm{hi}}$ and $0 < S(0) < 1 = d / p$,
together with its first return time $t_1 > 0$ to $S(t_1) = S(0)$ (`∀ t ∈ (0, t_1), S(t) < S(0)`),
satisfying every standing assumption ($p, q, d > 0$, $\varphi$ monotone, $\varphi(0) = H(0) = 0$,
$S > 0$, $X > 0$) and every hypothesis of `general_predator_intersection_bounds`, while
$-F_{\mathrm{hi}} W_0(\frac{X(0)}{F_{\mathrm{hi}}} e^{-X(0) / F_{\mathrm{hi}}}) < 0 < X(t_1)$. -/
theorem general_predator_intersection_upper_W_counterexample :
    let H : ℝ → ℝ := id
    let φ : ℝ → ℝ := id
    let p : ℝ := 1; let q : ℝ := 1; let d : ℝ := 1
    let F_lo : ℝ := 1 / 2; let F_hi : ℝ := 3 / 2
    ∃ (X S : ℝ → ℝ) (t₁ : ℝ),
      0 < p ∧ 0 < q ∧ 0 < d ∧ Monotone φ ∧ φ 0 = 0 ∧ H 0 = 0 ∧
      ContinuousOn φ (Set.Ioi 0) ∧
      0 < t₁ ∧ X 0 = 2 ∧ 0 < S 0 ∧ φ (S 0) < d / p ∧
      0 < F_lo ∧ F_hi < X 0 ∧
      (∀ t, 0 < S t ∧ 0 < X t ∧ 0 < φ (S t)) ∧
      (∀ t, HasDerivAt S (H (S t) - q * φ (S t) * X t) t) ∧
      (∀ t, HasDerivAt X (p * φ (S t) * X t - d * X t) t) ∧
      S t₁ = S 0 ∧
      (∀ t ∈ Set.Ioo 0 t₁, S t < S 0) ∧
      (∀ t ∈ Set.Icc 0 t₁,
        φ (S t) < d / p ∧ F_lo < H (S t) / φ (S t) ∧ H (S t) / φ (S t) < F_hi) ∧
      -F_hi * Real.lambertW ((X 0 / F_hi) * Real.exp (-X 0 / F_hi)) < 0 ∧
      ¬ (X t₁ < -F_hi * Real.lambertW ((X 0 / F_hi) * Real.exp (-X 0 / F_hi))) := by
  intro H φ p q d F_lo F_hi
  obtain ⟨x, s, τ₀, -, -, -, hx_τ₀, hs_τ₀_pos, hs_τ₀_lt, hpos_xs, hs_ode, hx_ode, -⟩ :=
    exists_two_species_intersection_witness
  let X : ℝ → ℝ := fun t ↦ x (τ₀ + t)
  let S : ℝ → ℝ := fun t ↦ s (τ₀ + t)
  have hX0 : X 0 = 2 := by simp [X, hx_τ₀]
  have hS0_pos : 0 < S 0 := by simpa [S] using hs_τ₀_pos
  have hS0_lt : S 0 < 1 := by simpa [S] using hs_τ₀_lt
  have hpos : ∀ t, 0 < S t ∧ 0 < X t := fun t ↦ ⟨(hpos_xs (τ₀ + t)).2, (hpos_xs (τ₀ + t)).1⟩
  have hshift : ∀ t, HasDerivAt (fun u ↦ τ₀ + u) 1 t := fun t ↦ (hasDerivAt_id t).const_add τ₀
  have hS_d : ∀ t, HasDerivAt S ((1 - X t) * S t) t := fun t ↦
    ((hs_ode (τ₀ + t)).comp t (hshift t)).congr_deriv (by dsimp only [X, S]; ring)
  have hX_d : ∀ t, HasDerivAt X (1 * X t * (S t - 1)) t := fun t ↦
    ((hx_ode (τ₀ + t)).comp t (hshift t)).congr_deriv (by dsimp only [X, S]; ring)
  have hS_cont : Continuous S := continuous_iff_continuousAt.mpr fun t ↦ (hS_d t).continuousAt
  have hX_cont : Continuous X := continuous_iff_continuousAt.mpr fun t ↦ (hX_d t).continuousAt
  have hlogX_d : ∀ t, HasDerivAt (fun u ↦ Real.log (X u)) (S t - 1) t := fun t ↦
    ((Real.hasDerivAt_log (hpos t).2.ne').comp t (hX_d t)).congr_deriv
      (by field_simp [(hpos t).2.ne'])
  have hlogX_decay : ∀ {a b : ℝ}, a ≤ b → (∀ t ∈ Set.Icc a b, S t ≤ S 0) →
      Real.log (X b) - Real.log (X a) ≤ -(1 - S 0) * (b - a) := by
    intro a b hab hS_le
    let g : ℝ → ℝ := fun u ↦ Real.log (X u) + (1 - S 0) * u
    have hanti := antiOn_Icc_hd (f := g) (f' := fun u ↦ S u - S 0)
      (fun u _ ↦ ((hlogX_d u).add
        (by simpa using (hasDerivAt_id u).const_mul (1 - S 0))).congr_deriv (by ring))
      fun u hu ↦ by linarith [hS_le u ⟨hu.1.le, hu.2.le⟩]
    have hle := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    dsimp only [g] at hle; linarith
  have hA_ex : ∃ T ≥ 0, X T ≤ 1 := by
    by_contra hall; push Not at hall
    have hS_anti := antiOn_Ici_hd (fun t _ ↦ hS_d t) fun t ht ↦
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hall t ht.le).le) (hpos t).1.le
    let T : ℝ := (Real.log 2 + 1) / (1 - S 0)
    have hT_pos : 0 < T := div_pos (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
      (sub_pos.mpr hS0_lt)
    have hdec := hlogX_decay hT_pos.le fun t ht ↦ hS_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.1 ht.1
    have hmul : -(1 - S 0) * (T - 0) = -(Real.log 2 + 1) := by
      dsimp only [T]; field_simp [(sub_pos.mpr hS0_lt).ne']; ring
    rw [hX0, hmul] at hdec; linarith [Real.log_pos (hall T hT_pos.le)]
  obtain ⟨t_a, hta_pos, -, hX_gt_lt⟩ :=
    exists_first_hit_le hX_cont (by rw [hX0]; norm_num : (1 : ℝ) < X 0) hA_ex
  have hS_strict : StrictAntiOn S (Set.Icc 0 t_a) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 t_a) hS_cont.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hS_d t).deriv]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr (hX_gt_lt t ⟨ht.1.le, ht.2⟩)) (hpos t).1
  have hS_ta_lt : S t_a < S 0 := hS_strict ⟨le_rfl, hta_pos.le⟩ ⟨hta_pos.le, le_rfl⟩ hta_pos
  let V₀ : ℝ := lyapunovInvariant 1 (X 0) (S 0)
  have hlogX_bdd : ∀ t ≥ 0, -V₀ < Real.log (X t) := fun t ht ↦ by
    have hVc := lyapunovInvariant_eq_const_of_sol zero_lt_one ht
      (fun u _ ↦ (hpos u).2) (fun u _ ↦ (hpos u).1)
      (fun u _ ↦ hS_d u) (fun u _ ↦ hX_d u) t ⟨ht, le_rfl⟩
    simp only [lyapunovInvariant_apply, div_one] at hVc
    change -(lyapunovInvariant 1 (X 0) (S 0)) < Real.log (X t)
    simp only [lyapunovInvariant_apply, div_one]
    linarith [Real.log_le_sub_one_of_pos (hpos t).1, (hpos t).2]
  have hB_ex : ∃ T ≥ t_a, S 0 ≤ S T := by
    by_contra hall; push Not at hall
    let Δ : ℝ := (|Real.log (X t_a)| + |V₀| + 1) / (1 - S 0)
    have hΔ_pos : 0 < Δ := div_pos (by positivity) (sub_pos.mpr hS0_lt)
    have hdec := hlogX_decay (a := t_a) (b := t_a + Δ) (by linarith) fun t ht ↦ (hall t ht.1).le
    have hmul : -(1 - S 0) * (t_a + Δ - t_a) = -(|Real.log (X t_a)| + |V₀| + 1) := by
      dsimp only [Δ]; field_simp [(sub_pos.mpr hS0_lt).ne']; ring
    rw [hmul] at hdec
    linarith [hlogX_bdd (t_a + Δ) (by linarith), le_abs_self (Real.log (X t_a)), le_abs_self V₀]
  obtain ⟨t₁, hta_lt_t₁, hS_t₁, hS_lt_after⟩ := exists_first_hit_ge hS_cont hS_ta_lt hB_ex
  have ht₁_pos : 0 < t₁ := hta_pos.trans hta_lt_t₁
  have hS_Ioo : ∀ t ∈ Set.Ioo 0 t₁, S t < S 0 := fun t ht ↦ by
    rcases le_or_gt t t_a with hle | hgt
    · exact hS_strict ⟨le_rfl, hta_pos.le⟩ ⟨ht.1.le, hle⟩ ht.1
    · exact hS_lt_after t ⟨hgt.le, ht.2⟩
  have hS_Icc_lt1 : ∀ t ∈ Set.Icc 0 t₁, S t < 1 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt0
    · exact hS0_lt
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt1
      · exact hS_t₁ ▸ hS0_lt
      · exact (hS_Ioo t ⟨hgt0, hlt1⟩).trans hS0_lt
  have hW_neg : -F_hi * Real.lambertW ((X 0 / F_hi) * Real.exp (-X 0 / F_hi)) < 0 := by
    have harg_pos : 0 < (X 0 / F_hi) * Real.exp (-X 0 / F_hi) :=
      mul_pos (by rw [hX0]; norm_num [F_hi]) (Real.exp_pos _)
    have hW_pos : 0 < Real.lambertW ((X 0 / F_hi) * Real.exp (-X 0 / F_hi)) :=
      Real.lambertW_pos harg_pos
    exact mul_neg_of_neg_of_pos (by norm_num [F_hi]) hW_pos
  refine ⟨X, S, t₁, zero_lt_one, zero_lt_one, zero_lt_one, monotone_id, rfl, rfl,
    continuousOn_id, ht₁_pos, hX0, hS0_pos, by simpa [φ, d, p] using hS0_lt,
    by norm_num [F_lo], by rw [hX0]; norm_num [F_hi],
    fun t ↦ ⟨(hpos t).1, (hpos t).2, (hpos t).1⟩,
    fun t ↦ (hS_d t).congr_deriv (by simp only [H, φ, q, id_eq]; ring),
    fun t ↦ (hX_d t).congr_deriv (by simp only [φ, p, d, id_eq]; ring),
    hS_t₁, hS_Ioo, fun t ht ↦ ?_, hW_neg, not_lt.mpr (hW_neg.le.trans (hpos t₁).2.le)⟩
  have hSt_pos : 0 < S t := (hpos t).1
  simp only [H, φ, d, p, id_eq, div_one, div_self hSt_pos.ne']
  exact ⟨hS_Icc_lt1 t ht, by norm_num [F_lo], by norm_num [F_hi]⟩


end Papers.arxiv_2311_03069

end
