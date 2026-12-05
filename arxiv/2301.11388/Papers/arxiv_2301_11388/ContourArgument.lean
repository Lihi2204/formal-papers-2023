module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2301_11388.ContourPhase

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Connected.Basic
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Contour.Argument.Lift
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Indented Semicircular Contour Argument Principle and Canonical Phase Shift

Proves the indented semicircular contour argument principle on the upper half-plane and constructs
the unique continuous canonical scattering phase shift on `(0, \infty)` with its low-energy limit
under standard Lean axioms.
-/

public section

open Asymptotics Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_2301_11388

/-! ### Section 3: Indented Semicircular Contour Argument Principle -/

private lemma exp_I_pi : Complex.exp (I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm, Complex.exp_pi_mul_I]

private lemma im_mul_exp_I_ofReal (r θ : ℝ) :
    ((r : ℂ) * Complex.exp (I * (θ : ℂ))).im = r * Real.sin θ := by
  rw [mul_comm I, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

private lemma norm_mul_exp_I_ofReal {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (I * (θ : ℂ))‖ = r := by
  rw [norm_mul, Complex.norm_of_nonneg hr, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma add_im_ofReal_mul_I (z : ℂ) (s : ℝ) : (z + (s : ℂ) * I).im = z.im + s := by
  simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]

private lemma exists_small_shift_for_finset {S : Finset ℂ} {ε R : ℝ}
    (hS : ∀ z ∈ S, 0 < z.im ∧ ε < ‖z‖ ∧ ‖z‖ < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, 2 * δ < z.im ∧ ε + 2 * δ < ‖z‖ ∧ ‖z‖ + 2 * δ < R := by
  by_cases hne : S.Nonempty
  · let f : ℂ → ℝ := fun z ↦ min z.im (min (‖z‖ - ε) (R - ‖z‖))
    obtain ⟨z₀, hz₀, hz₀_min⟩ := S.exists_min_image f hne
    have hpos : 0 < f z₀ := by
      obtain ⟨h1, h2, h3⟩ := hS z₀ hz₀; exact lt_min h1 (lt_min (by linarith) (by linarith))
    refine ⟨f z₀ / 3, by linarith, fun z hz ↦ ?_⟩
    have hle := hz₀_min z hz
    exact ⟨by linarith [hle.trans (min_le_left _ _)],
      by linarith [hle.trans ((min_le_right _ _).trans (min_le_left _ _))],
      by linarith [hle.trans ((min_le_right _ _).trans (min_le_right _ _))]⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨1, zero_lt_one, fun _ hz ↦ (Finset.notMem_empty _ hz).elim⟩

private lemma exists_shift_perturbation {D : ℂ → ℂ} {γ : ℝ → ℂ} {a b δ₁ : ℝ}
    (hab : a ≤ b) (hδ₁ : 0 < δ₁)
    (hH : ContinuousOn (fun p : ℝ × ℝ ↦ D (γ p.2 + (p.1 : ℂ) * I))
      (Icc (0 : ℝ) δ₁ ×ˢ Icc a b))
    (hne0 : ∀ t ∈ Icc a b, D (γ t) ≠ 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ δ₁ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ t ∈ Icc a b,
      ‖D (γ t + (δ : ℂ) * I) - D (γ t)‖ < ‖D (γ t)‖ := by
  have h0_cont : ContinuousOn (fun t ↦ D (γ t)) (Icc a b) :=
    (hH.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
      ⟨left_mem_Icc.mpr hδ₁.le, ht⟩).congr fun t _ ↦ by simp
  obtain ⟨t₀, ht₀, ht₀_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) h0_cont.norm
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH
  obtain ⟨ρ, hρ_pos, hρ⟩ :=
    Metric.uniformContinuousOn_iff.mp hunif ‖D (γ t₀)‖ (norm_pos_iff.mpr (hne0 t₀ ht₀))
  refine ⟨min δ₁ (ρ / 2), lt_min hδ₁ (half_pos hρ_pos), min_le_left _ _, fun δ hδ t ht ↦ ?_⟩
  have hp : dist (δ, t) (0, t) < ρ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_of_pos hδ.1]
    exact lt_of_le_of_lt (hδ.2.trans (min_le_right _ _)) (half_lt_self hρ_pos)
  have hd := hρ (δ, t) ⟨⟨hδ.1.le, hδ.2.trans (min_le_left _ _)⟩, ht⟩
    (0, t) ⟨left_mem_Icc.mpr hδ₁.le, ht⟩ hp
  simp only [ofReal_zero, zero_mul, add_zero, dist_eq_norm] at hd
  exact lt_of_lt_of_le hd (ht₀_min ht)

private lemma meromorphicOrderAt_div_simple {N P_den : ℂ → ℂ} {Z_N Z_P : Finset ℂ} {s : ℂ}
    (hs_im : 0 < s.im) (hN_diff : DifferentiableOn ℂ N {ζ : ℂ | 0 < ζ.im})
    (hP_diff : DifferentiableOn ℂ P_den {ζ : ℂ | 0 < ζ.im})
    (hZN : ∀ z ∈ Z_N, 0 < z.im ∧ N z = 0 ∧ deriv N z ≠ 0)
    (hZN_all : ∀ z : ℂ, 0 < z.im → N z = 0 → z ∈ Z_N)
    (hZP : ∀ z ∈ Z_P, 0 < z.im ∧ P_den z = 0 ∧ deriv P_den z ≠ 0)
    (hZP_all : ∀ z : ℂ, 0 < z.im → P_den z = 0 → z ∈ Z_P) :
    MeromorphicAt (fun z ↦ N z / P_den z) s ∧
      meromorphicOrderAt (fun z ↦ N z / P_den z) s =
        (((if s ∈ Z_N then (1 : ℤ) else 0) -
          (if s ∈ Z_P then (1 : ℤ) else 0) : ℤ) : WithTop ℤ) := by
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hN_an := hN_diff.analyticAt (hopen.mem_nhds hs_im)
  have hP_an := hP_diff.analyticAt (hopen.mem_nhds hs_im)
  have hord : ∀ {f : ℂ → ℂ} {Z : Finset ℂ}, AnalyticAt ℂ f s →
      (∀ z ∈ Z, 0 < z.im ∧ f z = 0 ∧ deriv f z ≠ 0) → (∀ z : ℂ, 0 < z.im → f z = 0 → z ∈ Z) →
      meromorphicOrderAt f s = ((if s ∈ Z then (1 : ℤ) else 0 : ℤ) : WithTop ℤ) :=
    fun hf hZ hZ_all ↦ by
      split_ifs with hsZ
      · rw [hf.meromorphicOrderAt_eq,
          hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (hZ s hsZ).2.1 (hZ s hsZ).2.2]; simp
      · rw [hf.meromorphicOrderAt_eq,
          analyticOrderAt_eq_zero.mpr (Or.inr fun h0 ↦ hsZ (hZ_all s hs_im h0))]; simp
  refine ⟨hN_an.meromorphicAt.fun_div hP_an.meromorphicAt, ?_⟩
  rw [fun_meromorphicOrderAt_div hN_an.meromorphicAt hP_an.meromorphicAt,
    hord hN_an hZN hZN_all, hord hP_an hZP hZP_all]; norm_cast

private lemma sum_ord_union (Z_N Z_P : Finset ℂ) :
    (∑ z ∈ Z_N ∪ Z_P,
        (((if z ∈ Z_N then (1 : ℤ) else 0) - (if z ∈ Z_P then (1 : ℤ) else 0) : ℤ) : ℂ)) =
      ((Z_N.card : ℝ) - (Z_P.card : ℝ) : ℂ) := by
  classical
  simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_ite_mem, Finset.union_inter_cancel_right, Finset.sum_const, nsmul_eq_mul, mul_one]
  push_cast; rfl

private lemma rect_upper_edges_props {R δ : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 4) :
    let z₀ : ℂ := (-R : ℝ) + (δ : ℝ) * I
    let w₀ : ℂ := (R : ℝ) + ((R + δ : ℝ) : ℂ) * I
    let u : ℂ := Complex.rectBoundary z₀ w₀ t - (δ : ℝ) * I
    0 ≤ u.im ∧ R ≤ ‖u‖ := by
  intro z₀ w₀ u
  have hz_re : z₀.re = -R := by simp [z₀]
  have hz_im : z₀.im = δ := by simp [z₀]
  have hw_re : w₀.re = R := by simp [w₀]
  have hw_im : w₀.im = R + δ := by simp [w₀]
  by_cases h2 : t ≤ 2
  · have hb := Complex.rectBoundary_of_mem_Icc_one_two (z := z₀) (w := w₀) ⟨ht.1, h2⟩
    have hu_re : u.re = R := by simp [u, hb, hw_re]
    have hu_im : u.im = (t - 1) * R := by
      simp only [u, hb, sub_im, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im, mul_one,
        mul_zero, add_zero, zero_add, hz_im, hw_im]; ring
    exact ⟨hu_im.symm ▸ mul_nonneg (by linarith [ht.1]) hR.le,
      (by rw [hu_re, abs_of_pos hR] : R = |u.re|).trans_le (Complex.abs_re_le_norm u)⟩
  · by_cases h3 : t ≤ 3
    · have hb := Complex.rectBoundary_of_mem_Icc_two_three (z := z₀) (w := w₀) ⟨le_of_not_ge h2, h3⟩
      have hu_im : u.im = R := by
        simp only [u, hb, sub_im, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im, mul_one,
          mul_zero, add_zero, zero_add, hw_im]; ring
      exact ⟨by linarith,
        (by rw [hu_im, abs_of_pos hR] : R = |u.im|).trans_le (Complex.abs_im_le_norm u)⟩
    · have hb := Complex.rectBoundary_of_mem_Icc_three_four (z := z₀) (w := w₀)
        ⟨le_of_not_ge h3, ht.2⟩
      have hu_re : u.re = -R := by simp [u, hb, hz_re]
      have hu_im : u.im = (4 - t) * R := by
        simp only [u, hb, sub_im, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im, mul_one,
          mul_zero, add_zero, zero_add, hz_im, hw_im]; ring
      exact ⟨hu_im.symm ▸ mul_nonneg (by linarith [ht.2]) hR.le,
        (by rw [hu_re, abs_neg, abs_of_pos hR] : R = |u.re|).trans_le (Complex.abs_re_le_norm u)⟩

private lemma rect_boundary_im_and_avoid {S : Finset ℂ} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hδ_S : ∀ z ∈ S, 2 * δ < z.im ∧ ‖z‖ + 2 * δ < R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 4) :
    let z₀ : ℂ := (-R : ℝ) + (δ : ℝ) * I
    let w₀ : ℂ := (R : ℝ) + ((R + δ : ℝ) : ℂ) * I
    δ ≤ (Complex.rectBoundary z₀ w₀ t).im ∧ Complex.rectBoundary z₀ w₀ t ∉ S := by
  intro z₀ w₀
  have hlo : δ ≤ (Complex.rectBoundary z₀ w₀ t).im := by
    have h := (Complex.rectBoundary_mem_rectangle (z := z₀) (w := w₀) t).2.1
    have h1 : z₀.im = δ := by simp [z₀]
    have h2 : w₀.im = R + δ := by simp [w₀]
    rw [h1, h2, min_eq_left (by linarith)] at h; exact h
  refine ⟨hlo, fun hmem ↦ ?_⟩
  obtain ⟨h_im, h_hi⟩ := hδ_S _ hmem
  by_cases h1 : t ≤ 1
  · have hb := Complex.rectBoundary_of_mem_Icc_zero_one (z := z₀) (w := w₀) ⟨ht.1, h1⟩
    have : (Complex.rectBoundary z₀ w₀ t).im = δ := by rw [hb]; simp [z₀]
    linarith
  · have hnorm_ge := (rect_upper_edges_props (δ := δ) hR ⟨le_of_not_ge h1, ht.2⟩).2
    have htri : ‖Complex.rectBoundary z₀ w₀ t - (δ : ℝ) * I‖ ≤
        ‖Complex.rectBoundary z₀ w₀ t‖ + δ :=
      (norm_sub_le _ _).trans (by
        rw [norm_mul, Complex.norm_of_nonneg hδ.le, Complex.norm_I, mul_one])
    linarith

private lemma rect_upper_edges_phase_eq_semicircle {D : ℂ → ℂ} {R δ : ℝ} (hR : 0 < R)
    (hD_cont : ∀ z : ℂ, δ ≤ z.im → R ≤ ‖z - (δ : ℝ) * I‖ → ContinuousAt D z ∧ D z ≠ 0)
    {Φ_rect Φ_semi : ℝ → ℝ}
    (hΦ_rect : HasContinuousPhaseOn
      (fun t ↦ D (Complex.rectBoundary ((-R : ℝ) + (δ : ℝ) * I)
        ((R : ℝ) + ((R + δ : ℝ) : ℂ) * I) t)) Φ_rect 1 4)
    (hΦ_semi : HasContinuousPhaseOn
      (fun θ ↦ D ((R : ℂ) * Complex.exp (I * (θ : ℂ)) + (δ : ℝ) * I)) Φ_semi 0 Real.pi) :
    Φ_rect 4 - Φ_rect 1 = Φ_semi Real.pi - Φ_semi 0 := by
  let z₀ : ℂ := (-R : ℝ) + (δ : ℝ) * I; let w₀ : ℂ := (R : ℝ) + ((R + δ : ℝ) : ℂ) * I
  let u : ℝ → ℂ := fun t ↦ Complex.rectBoundary z₀ w₀ t - (δ : ℝ) * I
  have hu_cont : ContinuousOn u (Icc (1 : ℝ) 4) :=
    ((Complex.isPiecewiseC1On_rectBoundary z₀ w₀).continuousOn.mono (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]; exact Icc_subset_Icc (by norm_num) le_rfl)).sub
      continuousOn_const
  have hu_props : ∀ t ∈ Icc (1 : ℝ) 4, 0 ≤ (u t).im ∧ R ≤ ‖u t‖ :=
    fun t ht ↦ rect_upper_edges_props (δ := δ) hR ht
  have hu1 : u 1 = (R : ℂ) := by dsimp [u]; rw [Complex.rectBoundary_one]; simp [z₀, w₀]
  have hu4 : u 4 = -(R : ℂ) := by dsimp [u]; rw [Complex.rectBoundary_four]; simp [z₀]
  let H_geo : ℝ → ℝ → ℂ := fun s t ↦ (((1 - s) + s * (R / ‖u t‖) : ℝ) : ℂ) * u t + (δ : ℝ) * I
  have hH_prop : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (1 : ℝ) 4,
      δ ≤ (H_geo s t).im ∧ R ≤ ‖H_geo s t - (δ : ℝ) * I‖ := fun s hs t ht ↦ by
    obtain ⟨him, hnorm⟩ := hu_props t ht
    have hcpos : 0 < (1 - s) + s * (R / ‖u t‖) := by
      by_cases hs0 : s = 0
      · subst hs0; norm_num
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs.2)
          (mul_pos (lt_of_le_of_ne hs.1 (Ne.symm hs0)) (div_pos hR (hR.trans_le hnorm)))
    refine ⟨?_, ?_⟩
    · simp only [H_geo, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
        add_zero, zero_mul]
      linarith [mul_nonneg hcpos.le him]
    · rw [show H_geo s t - (δ : ℝ) * I =
          (((1 - s) + s * (R / ‖u t‖) : ℝ) : ℂ) * u t by dsimp [H_geo]; ring,
        norm_mul, Complex.norm_of_nonneg hcpos.le]
      have hne_u : ‖u t‖ ≠ 0 := (hR.trans_le hnorm).ne'
      calc R = (1 - s) * R + s * R := by ring
        _ ≤ (1 - s) * ‖u t‖ + s * R := by nlinarith [hs.2]
        _ = ((1 - s) + s * (R / ‖u t‖)) * ‖u t‖ := by field_simp [hne_u]
  have hH_geo_cont : ContinuousOn (Function.uncurry H_geo) (Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 4) := by
    have hu_snd : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 4) :=
      hu_cont.comp continuousOn_snd fun _ hp ↦ hp.2
    have hcoeff : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - p.1) + p.1 * (R / ‖u p.2‖))
        (Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 4) :=
      (continuousOn_const.sub continuousOn_fst).add
        (continuousOn_fst.mul (continuousOn_const.div hu_snd.norm fun p hp ↦
          (hR.trans_le (hu_props p.2 hp.2).2).ne'))
    exact ((Complex.continuous_ofReal.comp_continuousOn hcoeff).mul hu_snd).add continuousOn_const
  let φ : ℝ → ℝ := fun t ↦ Complex.arg (-I * u t) + Real.pi / 2
  have hv_slit : ∀ t ∈ Icc (1 : ℝ) 4, -I * u t ∈ Complex.slitPlane := fun t ht ↦ by
    obtain ⟨him, hnorm⟩ := hu_props t ht; rw [Complex.mem_slitPlane_iff]
    by_cases him0 : (u t).im = 0
    · right; simp only [neg_mul, neg_im, I_mul_im]; intro hre0
      exact (norm_pos_iff.mp (hR.trans_le hnorm)) (Complex.ext (by rw [zero_re]; linarith) him0)
    · left; simp only [neg_mul, neg_re, I_mul_re, neg_neg]; exact lt_of_le_of_ne him (Ne.symm him0)
  have hφ_maps : MapsTo φ (Icc (1 : ℝ) 4) (Icc (0 : ℝ) Real.pi) := fun t ht ↦ by
    have hre_nn : 0 ≤ (-I * u t).re := by
      rw [neg_mul, neg_re, I_mul_re, neg_neg]; exact (hu_props t ht).1
    have habs := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre_nn)
    exact ⟨by dsimp [φ]; linarith [habs.1], by dsimp [φ]; linarith [habs.2]⟩
  have hφ_cont : ContinuousOn φ (Icc (1 : ℝ) 4) := by
    have hmu : ContinuousOn (fun t ↦ -I * u t) (Icc (1 : ℝ) 4) := continuousOn_const.mul hu_cont
    exact (show ContinuousOn (fun t ↦ Complex.arg (-I * u t)) (Icc (1 : ℝ) 4) from fun t ht ↦
      (Complex.continuousAt_arg (hv_slit t ht)).tendsto.comp (hmu t ht)).add continuousOn_const
  have hφ1 : φ 1 = 0 := by
    dsimp [φ]; rw [hu1, show -I * (R : ℂ) = ((R : ℝ) : ℂ) * (-I) by ring,
      Complex.arg_real_mul _ hR, Complex.arg_neg_I]; ring
  have hφ4 : φ 4 = Real.pi := by
    dsimp [φ]; rw [hu4, show -I * -(R : ℂ) = ((R : ℝ) : ℂ) * I by ring,
      Complex.arg_real_mul _ hR, Complex.arg_I]; ring
  have hH1_eq : ∀ t ∈ Icc (1 : ℝ) 4,
      H_geo 1 t = (R : ℂ) * Complex.exp (I * (φ t : ℂ)) + (δ : ℝ) * I := fun t ht ↦ by
    have hpolar : -I * u t = (‖u t‖ : ℂ) * Complex.exp (I * (Complex.arg (-I * u t) : ℂ)) := by
      rw [show ‖u t‖ = ‖-I * u t‖ by simp, mul_comm I, Complex.norm_mul_exp_arg_mul_I]
    have hne_n : (‖u t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR.trans_le (hu_props t ht).2).ne'
    have hexp_v : Complex.exp (I * (Complex.arg (-I * u t) : ℂ)) = (-I * u t) / (‖u t‖ : ℂ) := by
      rw [eq_div_iff hne_n, mul_comm, ← hpolar]
    have hexp_φ : Complex.exp (I * (φ t : ℂ)) = u t / (‖u t‖ : ℂ) := by
      dsimp [φ]; push_cast
      rw [mul_add, Complex.exp_add, show I * ((Real.pi : ℂ) / 2) = (Real.pi : ℂ) / 2 * I by ring,
        Complex.exp_pi_div_two_mul_I, hexp_v]
      have hII : -I * I = (1 : ℂ) := by simp
      calc -I * u t / (‖u t‖ : ℂ) * I = (-I * I) * u t / (‖u t‖ : ℂ) := by ring
        _ = u t / (‖u t‖ : ℂ) := by rw [hII, one_mul]
    dsimp [H_geo]; rw [hexp_φ]; simp only [sub_self, zero_add, one_mul, ofReal_div]; ring
  have hhom := phase_variation_fixed_endpoint_homotopy (H := fun s t ↦ D (H_geo s t))
    (by norm_num : (1 : ℝ) ≤ 4)
    (fun p hp ↦ (hD_cont (H_geo p.1 p.2) (hH_prop p.1 hp.1 p.2 hp.2).1
      (hH_prop p.1 hp.1 p.2 hp.2).2).1.tendsto.comp (hH_geo_cont p hp))
    (fun s _ ↦ by
      congr 1; dsimp [H_geo]; rw [hu1, Complex.norm_of_nonneg hR.le, div_self hR.ne']
      push_cast; ring)
    (fun s _ ↦ by
      congr 1; dsimp [H_geo]; rw [hu4, norm_neg, Complex.norm_of_nonneg hR.le, div_self hR.ne']
      push_cast; ring)
    (fun s hs t ht ↦ (hD_cont (H_geo s t) (hH_prop s hs t ht).1 (hH_prop s hs t ht).2).2)
    (hΦ_rect.congr_curve fun t _ ↦ by dsimp [H_geo, u]; simp [z₀, w₀])
    ((hΦ_semi.comp hφ_cont hφ_maps).congr_curve
      fun t ht ↦ by dsimp [Function.comp]; rw [hH1_eq t ht])
  dsimp [Function.comp] at hhom; rw [hφ1, hφ4] at hhom; exact hhom.symm

private lemma small_semicircle_phase_eq_segment {D : ℂ → ℂ} {ε δ : ℝ} (hε : 0 < ε)
    (hD_cont : ∀ z : ℂ, δ ≤ z.im → ‖z - (δ : ℝ) * I‖ ≤ ε → ContinuousAt D z ∧ D z ≠ 0)
    {Φ_seg Φ_eps : ℝ → ℝ}
    (hΦ_seg : HasContinuousPhaseOn
      (fun t ↦ D (((-ε + t * (2 * ε) : ℝ) : ℂ) + (δ : ℝ) * I)) Φ_seg 0 1)
    (hΦ_eps : HasContinuousPhaseOn
      (fun θ ↦ D ((ε : ℂ) * Complex.exp (I * ((Real.pi - θ : ℝ) : ℂ)) + (δ : ℝ) * I))
      Φ_eps 0 Real.pi) :
    Φ_eps Real.pi - Φ_eps 0 = Φ_seg 1 - Φ_seg 0 := by
  let H_geo : ℝ → ℝ → ℂ := fun s t ↦
    ((1 - s : ℝ) : ℂ) * ((ε : ℂ) * Complex.exp (I * (((1 - t) * Real.pi : ℝ) : ℂ))) +
      (s : ℂ) * (((-ε + t * (2 * ε) : ℝ) : ℂ)) + (δ : ℝ) * I
  have hH_prop : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      δ ≤ (H_geo s t).im ∧ ‖H_geo s t - (δ : ℝ) * I‖ ≤ ε := fun s hs t ht ↦ by
    have hsin_nn : 0 ≤ Real.sin ((1 - t) * Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (sub_nonneg.mpr ht.2) Real.pi_pos.le)
        (by nlinarith [ht.1, Real.pi_pos])
    refine ⟨?_, ?_⟩
    · have him_exp := im_mul_exp_I_ofReal ε ((1 - t) * Real.pi)
      dsimp [H_geo]
      simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, I_re, I_im, mul_one, mul_zero,
        him_exp]
      nlinarith [sub_nonneg.mpr hs.2, mul_nonneg hε.le hsin_nn]
    · rw [show H_geo s t - (δ : ℝ) * I =
          ((1 - s : ℝ) : ℂ) * ((ε : ℂ) * Complex.exp (I * (((1 - t) * Real.pi : ℝ) : ℂ))) +
            (s : ℂ) * (((-ε + t * (2 * ε) : ℝ) : ℂ)) by dsimp [H_geo]; ring]
      have h1 : ‖((1 - s : ℝ) : ℂ) *
          ((ε : ℂ) * Complex.exp (I * (((1 - t) * Real.pi : ℝ) : ℂ)))‖ = (1 - s) * ε := by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hs.2),
          Complex.norm_of_nonneg hε.le, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h2 : ‖(s : ℂ) * (((-ε + t * (2 * ε) : ℝ) : ℂ))‖ ≤ s * ε := by
        rw [norm_mul, Complex.norm_of_nonneg hs.1, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩) hs.1
      exact (norm_add_le _ _).trans (by linarith)
  have hH_geo_cont : ContinuousOn (Function.uncurry H_geo) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ ((1 - p.1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)
    have h2 : Continuous (fun p : ℝ × ℝ ↦
        (ε : ℂ) * Complex.exp (I * (((1 - p.2) * Real.pi : ℝ) : ℂ))) :=
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          ((continuous_const.sub continuous_snd).mul continuous_const))))
    have h3 : Continuous (fun p : ℝ × ℝ ↦
        (p.1 : ℂ) * (((-ε + p.2 * (2 * ε) : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_snd.mul continuous_const)))
    exact (((h1.mul h2).add h3).add continuous_const).continuousOn
  let φ : ℝ → ℝ := fun t ↦ t * Real.pi
  have hΦ_eps1 : HasContinuousPhaseOn (fun t ↦ D (H_geo 0 t)) (Φ_eps ∘ φ) 0 1 :=
    (hΦ_eps.comp (continuous_id.mul continuous_const).continuousOn
      fun t ht ↦ ⟨mul_nonneg ht.1 Real.pi_pos.le,
        by dsimp [φ]; nlinarith [ht.2, Real.pi_pos]⟩).congr_curve fun t _ ↦ by
      dsimp [Function.comp, H_geo, φ]
      rw [show Real.pi - t * Real.pi = (1 - t) * Real.pi by ring]; simp
  have hhom := phase_variation_fixed_endpoint_homotopy (H := fun s t ↦ D (H_geo s t)) zero_le_one
    (fun p hp ↦ (hD_cont (H_geo p.1 p.2) (hH_prop p.1 hp.1 p.2 hp.2).1
      (hH_prop p.1 hp.1 p.2 hp.2).2).1.tendsto.comp (hH_geo_cont p hp))
    (fun s _ ↦ by
      congr 1; dsimp [H_geo]
      rw [show (((1 - 0) * Real.pi : ℝ) : ℂ) = Real.pi by push_cast; ring, exp_I_pi]
      push_cast; ring)
    (fun s _ ↦ by
      congr 1; dsimp [H_geo]; simp only [sub_self, zero_mul, ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, one_mul]; push_cast; ring)
    (fun s hs t ht ↦ (hD_cont (H_geo s t) (hH_prop s hs t ht).1 (hH_prop s hs t ht).2).2)
    hΦ_eps1 (hΦ_seg.congr_curve fun t _ ↦ by dsimp [H_geo]; simp)
  dsimp [Function.comp, φ] at hhom; simpa using hhom.symm

private lemma rect_argument_principle_phase {D N P_den : ℂ → ℂ} {Z_N Z_P : Finset ℂ}
    {ε R δ : ℝ} {Φ_rect : ℝ → ℝ} (hε : 0 < ε) (hεR : ε < R) (hδ : 0 < δ)
    (hN_diff : DifferentiableOn ℂ N {ζ : ℂ | 0 < ζ.im})
    (hP_diff : DifferentiableOn ℂ P_den {ζ : ℂ | 0 < ζ.im})
    (hD_eq : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ ≠ 0 → D ζ = N ζ / P_den ζ)
    (hZN : ∀ z ∈ Z_N, 0 < z.im ∧ N z = 0 ∧ deriv N z ≠ 0)
    (hZN_all : ∀ z : ℂ, 0 < z.im → N z = 0 → z ∈ Z_N)
    (hZP : ∀ z ∈ Z_P, 0 < z.im ∧ P_den z = 0 ∧ deriv P_den z ≠ 0)
    (hZP_all : ∀ z : ℂ, 0 < z.im → P_den z = 0 → z ∈ Z_P)
    (hδ_S : ∀ z ∈ Z_N ∪ Z_P, 2 * δ < z.im ∧ ‖z‖ + 2 * δ < R)
    (hΦ_rect : HasContinuousPhaseOn
      (fun t ↦ D (Complex.rectBoundary ((-R : ℝ) + (δ : ℝ) * I)
        ((R : ℝ) + ((R + δ : ℝ) : ℂ) * I) t)) Φ_rect 0 4) :
    Φ_rect 4 - Φ_rect 0 = 2 * Real.pi * ((Z_N.card : ℝ) - (Z_P.card : ℝ)) := by
  classical
  have hR : 0 < R := hε.trans hεR
  let S : Finset ℂ := Z_N ∪ Z_P; let Q : ℂ → ℂ := fun z ↦ N z / P_den z
  let z₀ : ℂ := (-R : ℝ) + (δ : ℝ) * I; let w₀ : ℂ := (R : ℝ) + ((R + δ : ℝ) : ℂ) * I
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hQ_an : ∀ z : ℂ, 0 < z.im → z ∉ S → AnalyticAt ℂ Q z ∧ Q z ≠ 0 := fun z hz hzS ↦
    ⟨(hN_diff.analyticAt (hopen.mem_nhds hz)).div (hP_diff.analyticAt (hopen.mem_nhds hz))
        (fun h0 ↦ hzS (Finset.mem_union_right _ (hZP_all z hz h0))),
      div_ne_zero (fun h0 ↦ hzS (Finset.mem_union_left _ (hZN_all z hz h0)))
        (fun h0 ↦ hzS (Finset.mem_union_right _ (hZP_all z hz h0)))⟩
  have hrok : ∀ t ∈ Icc (0 : ℝ) 4,
      δ ≤ (Complex.rectBoundary z₀ w₀ t).im ∧ Complex.rectBoundary z₀ w₀ t ∉ S :=
    fun _ ht ↦ rect_boundary_im_and_avoid hR hδ hδ_S ht
  let ord : ℂ → ℤ := fun z ↦
    (if z ∈ Z_N then (1 : ℤ) else 0) - (if z ∈ Z_P then (1 : ℤ) else 0)
  have harg := TauCeti.Contour.argumentPrinciple_starConvex (f := Q) (S := S) (ord := ord)
    ((convex_halfSpace_im_gt (0 : ℝ)).starConvex (x := (δ : ℂ) * I) (by simp [hδ])) hopen
    (fun z hz hzS ↦ hQ_an z hz hzS)
    (fun s _ hs ↦ (meromorphicOrderAt_div_simple hs hN_diff hP_diff hZN hZN_all hZP hZP_all).1)
    (fun s _ hs ↦ (meromorphicOrderAt_div_simple hs hN_diff hP_diff hZN hZN_all hZP hZP_all).2)
    (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
    (fun t ht ↦ hδ.trans_le (hrok t (by rwa [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)])).1)
    (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four])
    (fun t ht ↦ (hrok t (by rwa [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)])).2)
  have hwind_one : ∀ z ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 z = 1 :=
    fun z hz ↦ by
      obtain ⟨h_im, h_hi⟩ := hδ_S z hz
      have hre_abs := abs_le.mp (Complex.abs_re_le_norm z)
      have him_abs := abs_le.mp (Complex.abs_im_le_norm z)
      apply TauCeti.Contour.windingNumber_rectBoundary_eq_one
      simp only [z₀, w₀, ofReal_neg, add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, ofReal_add, add_im, neg_im, neg_zero,
        mul_im, zero_add]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  rw [Finset.sum_congr rfl fun z hz ↦ by rw [hwind_one z hz, one_mul], sum_ord_union] at harg
  have hftc := integral_deriv_smul_logDeriv_eq_phase_variation (by norm_num : (0 : ℝ) ≤ 4)
    (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
    (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four])
    (fun t ht ↦ (hQ_an _ (hδ.trans_le (hrok t ht).1) (hrok t ht).2).1)
    (fun t ht ↦ (hQ_an _ (hδ.trans_le (hrok t ht).1) (hrok t ht).2).2)
    (hΦ_rect.congr_curve fun t ht ↦ by
      have him : 0 < (Complex.rectBoundary z₀ w₀ t).im := hδ.trans_le (hrok t ht).1
      exact (hD_eq _ him.le fun h0 ↦ by rw [h0, zero_im] at him; exact lt_irrefl 0 him).symm)
  have heq : (((Φ_rect 4 - Φ_rect 0 : ℝ) : ℂ)) * I =
      (((2 * Real.pi * ((Z_N.card : ℝ) - (Z_P.card : ℝ)) : ℝ) : ℂ)) * I := by
    have h := hftc.symm.trans harg
    push_cast at h ⊢; linear_combination h
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero heq)

private lemma shift_piece_phase_eq {D N P_den : ℂ → ℂ} {S : Finset ℂ} {γ : ℝ → ℂ} {a b δ₁ : ℝ}
    (hN_cont : ContinuousOn N {ζ : ℂ | 0 ≤ ζ.im})
    (hP_cont : ContinuousOn P_den {ζ : ℂ | 0 ≤ ζ.im})
    (hD_eq : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ ≠ 0 → D ζ = N ζ / P_den ζ)
    (havoid_pt : ∀ w : ℂ, 0 ≤ w.im → w ≠ 0 → (0 < w.im → w ∉ S) → N w ≠ 0 ∧ P_den w ≠ 0)
    (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_im : ∀ t ∈ Icc a b, 0 ≤ (γ t).im)
    (hγ_ne0 : ∀ t ∈ Icc a b, γ t ≠ 0)
    (hnotS : ∀ s ∈ Icc (0 : ℝ) δ₁, ∀ t ∈ Icc a b, γ t + (s : ℂ) * I ∉ S) :
    ContinuousOn (fun p : ℝ × ℝ ↦ D (γ p.2 + (p.1 : ℂ) * I)) (Icc (0 : ℝ) δ₁ ×ˢ Icc a b) ∧
      ∀ s ∈ Icc (0 : ℝ) δ₁, ∀ t ∈ Icc a b, D (γ t + (s : ℂ) * I) ≠ 0 := by
  have him : ∀ s ∈ Icc (0 : ℝ) δ₁, ∀ t ∈ Icc a b, 0 ≤ (γ t + (s : ℂ) * I).im := fun s hs t ht ↦ by
    rw [add_im_ofReal_mul_I]; linarith [hγ_im t ht, hs.1]
  have hne : ∀ s ∈ Icc (0 : ℝ) δ₁, ∀ t ∈ Icc a b, γ t + (s : ℂ) * I ≠ 0 := fun s hs t ht ↦ by
    by_cases hs0 : s = 0
    · subst hs0; simpa using hγ_ne0 t ht
    · intro h0; have h := congr_arg Complex.im h0
      rw [add_im_ofReal_mul_I, zero_im] at h
      linarith [hγ_im t ht, lt_of_le_of_ne hs.1 (Ne.symm hs0)]
  have havoid : ∀ s ∈ Icc (0 : ℝ) δ₁, ∀ t ∈ Icc a b,
      N (γ t + (s : ℂ) * I) ≠ 0 ∧ P_den (γ t + (s : ℂ) * I) ≠ 0 := fun s hs t ht ↦
    havoid_pt _ (him s hs t ht) (hne s hs t ht) fun _ ↦ hnotS s hs t ht
  have hγ_snd : ContinuousOn (fun p : ℝ × ℝ ↦ γ p.2) (Icc (0 : ℝ) δ₁ ×ˢ Icc a b) :=
    hγ_cont.comp continuousOn_snd fun _ hp ↦ hp.2
  have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ γ p.2 + (p.1 : ℂ) * I) (Icc (0 : ℝ) δ₁ ×ˢ Icc a b) :=
    hγ_snd.add
      ((Complex.continuous_ofReal.comp_continuousOn continuousOn_fst).mul continuousOn_const)
  have hN' : ContinuousOn (fun p : ℝ × ℝ ↦ N (γ p.2 + (p.1 : ℂ) * I))
      (Icc (0 : ℝ) δ₁ ×ˢ Icc a b) := hN_cont.comp hmap fun p hp ↦ him p.1 hp.1 p.2 hp.2
  have hP' : ContinuousOn (fun p : ℝ × ℝ ↦ P_den (γ p.2 + (p.1 : ℂ) * I))
      (Icc (0 : ℝ) δ₁ ×ˢ Icc a b) := hP_cont.comp hmap fun p hp ↦ him p.1 hp.1 p.2 hp.2
  refine ⟨(hN'.div hP' fun p hp ↦ (havoid p.1 hp.1 p.2 hp.2).2).congr fun p hp ↦
    hD_eq _ (him p.1 hp.1 p.2 hp.2) (hne p.1 hp.1 p.2 hp.2), fun s hs t ht ↦ ?_⟩
  rw [hD_eq _ (him s hs t ht) (hne s hs t ht)]
  exact div_ne_zero (havoid s hs t ht).1 (havoid s hs t ht).2

private lemma indented_semicircle_match_rect {D : ℂ → ℂ} {S : Finset ℂ} {ε R δ : ℝ}
    {Ψ₀ Ψ₁ Ψ₂ Ψ₃ Φ_rect : ℝ → ℝ} (hε : 0 < ε) (hεR : ε < R) (hδ : 0 < δ)
    (hδ_S : ∀ z ∈ S, 2 * δ < z.im ∧ ε + 2 * δ < ‖z‖ ∧ ‖z‖ + 2 * δ < R)
    (hD_an : ∀ z : ℂ, 0 < z.im → z ∉ S → ContinuousAt D z ∧ D z ≠ 0)
    (hne₀ : ∀ t ∈ Icc ε R, D ((t : ℂ) + (δ : ℂ) * I) ≠ 0)
    (hne₂ : ∀ t ∈ Icc ε R, D (-((R + ε - t : ℝ) : ℂ) + (δ : ℂ) * I) ≠ 0)
    (hΨ₀ : HasContinuousPhaseOn (fun t ↦ D ((t : ℂ) + (δ : ℂ) * I)) Ψ₀ ε R)
    (hΨ₁ : HasContinuousPhaseOn
      (fun θ ↦ D ((R : ℂ) * Complex.exp (I * (θ : ℂ)) + (δ : ℂ) * I)) Ψ₁ 0 Real.pi)
    (hΨ₂ : HasContinuousPhaseOn (fun t ↦ D (-((R + ε - t : ℝ) : ℂ) + (δ : ℂ) * I)) Ψ₂ ε R)
    (hΨ₃ : HasContinuousPhaseOn
      (fun θ ↦ D ((ε : ℂ) * Complex.exp (I * ((Real.pi - θ : ℝ) : ℂ)) + (δ : ℂ) * I))
      Ψ₃ 0 Real.pi)
    (hΦ_rect : HasContinuousPhaseOn
      (fun t ↦ D (Complex.rectBoundary ((-R : ℝ) + (δ : ℝ) * I)
        ((R : ℝ) + ((R + δ : ℝ) : ℂ) * I) t)) Φ_rect 0 4) :
    Φ_rect 4 - Φ_rect 0 =
      (Ψ₀ R - Ψ₀ ε) + (Ψ₁ Real.pi - Ψ₁ 0) + (Ψ₂ R - Ψ₂ ε) + (Ψ₃ Real.pi - Ψ₃ 0) := by
  have hR : 0 < R := hε.trans hεR
  let z₀ : ℂ := (-R : ℝ) + (δ : ℝ) * I; let w₀ : ℂ := (R : ℝ) + ((R + δ : ℝ) : ℂ) * I
  set s₁ : ℝ := (R - ε) / (2 * R); set s₂ : ℝ := (R + ε) / (2 * R)
  have hs1 : 0 < s₁ := div_pos (by linarith) (by linarith)
  have hs12 : s₁ < s₂ := div_lt_div_of_pos_right (by linarith) (by linarith)
  have hs2 : s₂ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hbot : ∀ t ∈ Icc (0 : ℝ) 1,
      Complex.rectBoundary z₀ w₀ t = (((-R + t * (2 * R) : ℝ) : ℂ) + (δ : ℝ) * I) := fun t ht ↦ by
    rw [Complex.rectBoundary_of_mem_Icc_zero_one ht]
    apply Complex.ext
    · simp only [z₀, w₀, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, add_zero, sub_self]
      ring
    · simp only [z₀, w₀, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, add_zero, zero_add]
  have hm₀ : Φ_rect 1 - Φ_rect s₂ = Ψ₀ R - Ψ₀ ε := by
    let φ : ℝ → ℝ := fun t ↦ (t + R) / (2 * R)
    have hmaps : MapsTo φ (Icc ε R) (Icc s₂ 1) := fun t ht ↦
      ⟨div_le_div_of_nonneg_right (by linarith [ht.1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [ht.2])⟩
    have hc : HasContinuousPhaseOn (fun t ↦ D ((t : ℂ) + (δ : ℂ) * I)) (Φ_rect ∘ φ) ε R :=
      ((hΦ_rect.mono (Icc_subset_Icc (hs1.le.trans hs12.le) (by norm_num))).comp
        ((continuous_id.add continuous_const).div_const (2 * R)).continuousOn hmaps).congr_curve
        fun t ht ↦ by
          dsimp [Function.comp]
          rw [hbot (φ t) ⟨(hs1.le.trans hs12.le).trans (hmaps ht).1, (hmaps ht).2⟩,
            show -R + φ t * (2 * R) = t by dsimp [φ]; field_simp [hR.ne']; ring]
    have h := phase_variation_eq_of_hasContinuousPhaseOn hεR.le hne₀ hΨ₀ hc
    dsimp [Function.comp, φ] at h
    rw [show (R + R) / (2 * R) = 1 by field_simp [hR.ne']; ring,
      show (ε + R) / (2 * R) = s₂ by dsimp [s₂]; ring] at h; exact h.symm
  have hm₂ : Φ_rect s₁ - Φ_rect 0 = Ψ₂ R - Ψ₂ ε := by
    let φ : ℝ → ℝ := fun t ↦ (t - ε) / (2 * R)
    have hmaps : MapsTo φ (Icc ε R) (Icc (0 : ℝ) s₁) := fun t ht ↦
      ⟨div_nonneg (sub_nonneg.mpr ht.1) (by linarith),
        div_le_div_of_nonneg_right (by linarith [ht.2]) (by linarith)⟩
    have hc : HasContinuousPhaseOn (fun t ↦ D (-((R + ε - t : ℝ) : ℂ) + (δ : ℂ) * I))
        (Φ_rect ∘ φ) ε R :=
      ((hΦ_rect.mono (Icc_subset_Icc_right (hs12.le.trans (hs2.le.trans (by norm_num))))).comp
        ((continuous_id.sub continuous_const).div_const (2 * R)).continuousOn hmaps).congr_curve
        fun t ht ↦ by
          dsimp [Function.comp]
          rw [hbot (φ t) ⟨(hmaps ht).1, (hmaps ht).2.trans (hs12.le.trans hs2.le)⟩,
            show -R + φ t * (2 * R) = -(R + ε - t) by dsimp [φ]; field_simp [hR.ne']; ring,
            Complex.ofReal_neg]
    have h := phase_variation_eq_of_hasContinuousPhaseOn hεR.le hne₂ hΨ₂ hc
    dsimp [Function.comp, φ] at h
    rw [show (R - ε) / (2 * R) = s₁ by rfl, show (ε - ε) / (2 * R) = 0 by simp] at h; exact h.symm
  have hm₃ : Φ_rect s₂ - Φ_rect s₁ = Ψ₃ Real.pi - Ψ₃ 0 := by
    let φ : ℝ → ℝ := fun t ↦ s₁ + t * (s₂ - s₁)
    have hmaps : MapsTo φ (Icc (0 : ℝ) 1) (Icc s₁ s₂) := fun t ht ↦
      ⟨by dsimp [φ]; nlinarith [ht.1, hs12], by dsimp [φ]; nlinarith [ht.2, hs12]⟩
    have hΦ_seg : HasContinuousPhaseOn
        (fun t ↦ D (((-ε + t * (2 * ε) : ℝ) : ℂ) + (δ : ℝ) * I)) (Φ_rect ∘ φ) 0 1 :=
      ((hΦ_rect.mono (Icc_subset_Icc hs1.le (hs2.le.trans (by norm_num)))).comp
        (continuous_const.add (continuous_id.mul continuous_const)).continuousOn hmaps).congr_curve
        fun t ht ↦ by
          dsimp [Function.comp]
          rw [hbot (φ t) ⟨hs1.le.trans (hmaps ht).1, (hmaps ht).2.trans hs2.le⟩,
            show -R + φ t * (2 * R) = -ε + t * (2 * ε) by
              dsimp [φ, s₁, s₂]; field_simp [hR.ne']; ring]
    have hmid := small_semicircle_phase_eq_segment hε
      (fun z hz_im hz_le ↦ hD_an z (hδ.trans_le hz_im) fun hmem ↦ by
        obtain ⟨_, h_lo, _⟩ := hδ_S z hmem
        have htri := norm_add_le (z - (δ : ℝ) * I) ((δ : ℝ) * I)
        simp only [sub_add_cancel, norm_mul, Complex.norm_of_nonneg hδ.le, Complex.norm_I,
          mul_one] at htri; linarith) hΦ_seg hΨ₃
    dsimp [Function.comp, φ] at hmid
    rw [show s₁ + 1 * (s₂ - s₁) = s₂ by ring, show s₁ + 0 * (s₂ - s₁) = s₁ by ring] at hmid
    exact hmid.symm
  have hm₁ : Φ_rect 4 - Φ_rect 1 = Ψ₁ Real.pi - Ψ₁ 0 :=
    rect_upper_edges_phase_eq_semicircle hR
      (fun z hz_im hz_ge ↦ hD_an z (hδ.trans_le hz_im) fun hmem ↦ by
        obtain ⟨_, _, h_hi⟩ := hδ_S z hmem
        have htri : ‖z - (δ : ℝ) * I‖ ≤ ‖z‖ + δ := (norm_sub_le _ _).trans (by
          rw [norm_mul, Complex.norm_of_nonneg hδ.le, Complex.norm_I, mul_one])
        linarith) (hΦ_rect.mono (Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1))) hΨ₁
  linarith only [hm₀, hm₁, hm₂, hm₃]

/-- **Indented semicircular contour argument principle (`\eqref{arg_prin}`)**:
for `D = N / P_{\mathrm{den}}` with simple zeros `Z_N` and simple poles `Z_P` in the open
upper half-plane all lying in `\varepsilon < \|z\| < R`, continuous non-vanishing on
`\mathbb{R} \setminus \{0\}` with conjugate symmetry `D(-k) = \overline{D(k)}`,
`2\pi (|Z_N| - |Z_P|) = 2(\eta(R) - \eta(\varepsilon)) + (\Phi_R(\pi) - \Phi_R(0)) +
(\Phi_\varepsilon(0) - \Phi_\varepsilon(\pi))`. -/
theorem indented_semicircle_argument_principle {D N P_den : ℂ → ℂ} {Z_N Z_P : Finset ℂ}
    {ε R : ℝ} {η Φ_R Φ_ε : ℝ → ℝ}
    (hN_diff : DifferentiableOn ℂ N {ζ : ℂ | 0 < ζ.im})
    (hP_diff : DifferentiableOn ℂ P_den {ζ : ℂ | 0 < ζ.im})
    (hN_cont : ContinuousOn N {ζ : ℂ | 0 ≤ ζ.im})
    (hP_cont : ContinuousOn P_den {ζ : ℂ | 0 ≤ ζ.im})
    (hD_eq : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ ≠ 0 → D ζ = N ζ / P_den ζ)
    (hreal_ne : ∀ k : ℝ, k ≠ 0 → N (k : ℂ) ≠ 0 ∧ P_den (k : ℂ) ≠ 0)
    (hZN : ∀ z ∈ Z_N, 0 < z.im ∧ N z = 0 ∧ deriv N z ≠ 0)
    (hZN_all : ∀ z : ℂ, 0 < z.im → N z = 0 → z ∈ Z_N)
    (hZP : ∀ z ∈ Z_P, 0 < z.im ∧ P_den z = 0 ∧ deriv P_den z ≠ 0)
    (hZP_all : ∀ z : ℂ, 0 < z.im → P_den z = 0 → z ∈ Z_P)
    (hconj : ∀ k : ℝ, k ≠ 0 → D (-(k : ℂ)) = starRingEnd ℂ (D (k : ℂ)))
    (hε : 0 < ε) (hεR : ε < R)
    (hZN_ann : ∀ z ∈ Z_N, ε < ‖z‖ ∧ ‖z‖ < R)
    (hZP_ann : ∀ z ∈ Z_P, ε < ‖z‖ ∧ ‖z‖ < R)
    (hη_cont : ContinuousOn η (Ioi (0 : ℝ)))
    (hη_polar : ∀ k : ℝ, 0 < k → D (k : ℂ) = (‖D (k : ℂ)‖ : ℂ) * Complex.exp (I * (η k : ℂ)))
    (hΦR : HasContinuousPhaseOn (fun t ↦ D ((R : ℂ) * Complex.exp (I * (t : ℂ)))) Φ_R 0 Real.pi)
    (hΦε : HasContinuousPhaseOn (fun t ↦ D ((ε : ℂ) * Complex.exp (I * (t : ℂ)))) Φ_ε 0 Real.pi) :
    2 * Real.pi * ((Z_N.card : ℝ) - (Z_P.card : ℝ)) =
      2 * (η R - η ε) + (Φ_R Real.pi - Φ_R 0) + (Φ_ε 0 - Φ_ε Real.pi) := by
  classical
  have hR : 0 < R := hε.trans hεR
  let S : Finset ℂ := Z_N ∪ Z_P
  obtain ⟨δ₁, hδ₁, hδ₁_S⟩ := exists_small_shift_for_finset (S := S) (ε := ε) (R := R) fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hzN | hzP
    · exact ⟨(hZN z hzN).1, (hZN_ann z hzN).1, (hZN_ann z hzN).2⟩
    · exact ⟨(hZP z hzP).1, (hZP_ann z hzP).1, (hZP_ann z hzP).2⟩
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hD_an : ∀ z : ℂ, 0 < z.im → z ∉ S → ContinuousAt D z ∧ D z ≠ 0 := fun z hz hzS ↦ by
    have hN_ne : N z ≠ 0 := fun h0 ↦ hzS (Finset.mem_union_left _ (hZN_all z hz h0))
    have hP_ne : P_den z ≠ 0 := fun h0 ↦ hzS (Finset.mem_union_right _ (hZP_all z hz h0))
    have han := (hN_diff.analyticAt (hopen.mem_nhds hz)).div
      (hP_diff.analyticAt (hopen.mem_nhds hz)) hP_ne
    have hcongr : D =ᶠ[𝓝 z] (fun w ↦ N w / P_den w) := Filter.eventually_of_mem (hopen.mem_nhds hz)
      fun w hw ↦ by
        have hw' : 0 < w.im := hw
        exact hD_eq w hw'.le (fun h0 ↦ by rw [h0, zero_im] at hw'; exact lt_irrefl 0 hw')
    exact ⟨han.continuousAt.congr hcongr.symm, by
      rw [hD_eq z hz.le (fun h0 ↦ by rw [h0, zero_im] at hz; exact lt_irrefl 0 hz)]
      exact div_ne_zero hN_ne hP_ne⟩
  have havoid_pt : ∀ w : ℂ, 0 ≤ w.im → w ≠ 0 → (0 < w.im → w ∉ S) →
      N w ≠ 0 ∧ P_den w ≠ 0 := fun w him hne hnotS ↦ by
    by_cases hp : 0 < w.im
    · exact ⟨fun h0 ↦ hnotS hp (Finset.mem_union_left _ (hZN_all w hp h0)),
        fun h0 ↦ hnotS hp (Finset.mem_union_right _ (hZP_all w hp h0))⟩
    · have him0 : w.im = 0 := le_antisymm (not_lt.mp hp) him
      have hr : w = (w.re : ℂ) := Complex.ext rfl (by simp [him0])
      rw [hr]; exact hreal_ne w.re fun h0 ↦ hne (by rw [hr, h0, ofReal_zero])
  let γ₀ : ℝ → ℂ := fun t ↦ (t : ℂ)
  let γ₁ : ℝ → ℂ := fun θ ↦ (R : ℂ) * Complex.exp (I * (θ : ℂ))
  let γ₂ : ℝ → ℂ := fun t ↦ -((R + ε - t : ℝ) : ℂ)
  let γ₃ : ℝ → ℂ := fun θ ↦ (ε : ℂ) * Complex.exp (I * ((Real.pi - θ : ℝ) : ℂ))
  have hP0 := shift_piece_phase_eq (γ := γ₀) (a := ε) (b := R) (δ₁ := δ₁) hN_cont hP_cont hD_eq
    havoid_pt Complex.continuous_ofReal.continuousOn (fun _ _ ↦ by simp [γ₀])
    (fun t ht ↦ Complex.ofReal_ne_zero.mpr (hε.trans_le ht.1).ne')
    (fun s hs t _ hmem ↦ by have := (hδ₁_S _ hmem).1; simp [γ₀] at this; linarith [hs.2])
  have hP1 := shift_piece_phase_eq (γ := γ₁) (a := 0) (b := Real.pi) (δ₁ := δ₁) hN_cont hP_cont
    hD_eq havoid_pt (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    (fun θ hθ ↦ by rw [show (γ₁ θ).im = R * Real.sin θ from im_mul_exp_I_ofReal R θ]
                   exact mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2))
    (fun _ _ ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _))
    (fun s hs θ _ hmem ↦ by
      have hhi := (hδ₁_S _ hmem).2.2
      have htri := norm_sub_norm_le (γ₁ θ) (-((s : ℂ) * I))
      simp only [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_of_nonneg hs.1,
        Complex.norm_I, mul_one] at htri
      rw [show ‖γ₁ θ‖ = R from norm_mul_exp_I_ofReal hR.le θ] at htri
      linarith [hs.2])
  have hP2 := shift_piece_phase_eq (γ := γ₂) (a := ε) (b := R) (δ₁ := δ₁) hN_cont hP_cont hD_eq
    havoid_pt (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).neg.continuousOn
    (fun _ _ ↦ by simp [γ₂])
    (fun t ht ↦ neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by linarith [ht.2])))
    (fun s hs t _ hmem ↦ by have := (hδ₁_S _ hmem).1; simp [γ₂] at this; linarith [hs.2])
  have hP3 := shift_piece_phase_eq (γ := γ₃) (a := 0) (b := Real.pi) (δ₁ := δ₁) hN_cont hP_cont
    hD_eq havoid_pt (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id))))).continuousOn
    (fun θ hθ ↦ by rw [show (γ₃ θ).im = ε * Real.sin (Real.pi - θ) from im_mul_exp_I_ofReal ε _]
                   exact mul_nonneg hε.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2])
                     (by linarith [hθ.1])))
    (fun _ _ ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne') (Complex.exp_ne_zero _))
    (fun s hs θ _ hmem ↦ by
      have hlo := (hδ₁_S _ hmem).2.1
      have htri : ‖γ₃ θ + (s : ℂ) * I‖ ≤ ε + s := (norm_add_le _ _).trans (by
        rw [norm_mul_exp_I_ofReal hε.le (Real.pi - θ), norm_mul, Complex.norm_of_nonneg hs.1,
          Complex.norm_I, mul_one])
      linarith [hs.2])
  obtain ⟨d₀, hd₀, hd₀_le, hpert₀⟩ := exists_shift_perturbation hεR.le hδ₁ hP0.1
    fun t ht ↦ by simpa using hP0.2 0 (left_mem_Icc.mpr hδ₁.le) t ht
  obtain ⟨d₁, hd₁, _, hpert₁⟩ := exists_shift_perturbation Real.pi_pos.le hδ₁ hP1.1
    fun θ hθ ↦ by simpa using hP1.2 0 (left_mem_Icc.mpr hδ₁.le) θ hθ
  obtain ⟨d₂, hd₂, _, hpert₂⟩ := exists_shift_perturbation hεR.le hδ₁ hP2.1
    fun t ht ↦ by simpa using hP2.2 0 (left_mem_Icc.mpr hδ₁.le) t ht
  obtain ⟨d₃, hd₃, _, hpert₃⟩ := exists_shift_perturbation Real.pi_pos.le hδ₁ hP3.1
    fun θ hθ ↦ by simpa using hP3.2 0 (left_mem_Icc.mpr hδ₁.le) θ hθ
  set δ : ℝ := min (min d₀ d₁) (min d₂ d₃)
  have hδ : 0 < δ := lt_min (lt_min hd₀ hd₁) (lt_min hd₂ hd₃)
  have hδ_mem : δ ∈ Icc (0 : ℝ) δ₁ :=
    ⟨hδ.le, ((min_le_left _ _).trans (min_le_left _ _)).trans hd₀_le⟩
  have hδ_S : ∀ z ∈ S, 2 * δ < z.im ∧ ε + 2 * δ < ‖z‖ ∧ ‖z‖ + 2 * δ < R := fun z hz ↦ by
    obtain ⟨h1, h2, h3⟩ := hδ₁_S z hz; exact ⟨by linarith [hδ_mem.2], by linarith [hδ_mem.2],
      by linarith [hδ_mem.2]⟩
  let z₀ : ℂ := (-R : ℝ) + (δ : ℝ) * I; let w₀ : ℂ := (R : ℝ) + ((R + δ : ℝ) : ℂ) * I
  have hrok : ∀ t ∈ Icc (0 : ℝ) 4,
      0 < (Complex.rectBoundary z₀ w₀ t).im ∧ Complex.rectBoundary z₀ w₀ t ∉ S := fun t ht ↦
    let ⟨h1, h2⟩ :=
      rect_boundary_im_and_avoid hR hδ (fun z hz ↦ ⟨(hδ_S z hz).1, (hδ_S z hz).2.2⟩) ht
    ⟨hδ.trans_le h1, h2⟩
  have hrect_cont : ContinuousOn (Complex.rectBoundary z₀ w₀) (Icc (0 : ℝ) 4) := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)] using
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀).continuousOn
  obtain ⟨Φ_rect, hΦ_rect⟩ :=
    exists_hasContinuousPhaseOn_of_continuousOn (by norm_num : (0 : ℝ) ≤ 4)
    (fun t ht ↦ (hD_an _ (hrok t ht).1 (hrok t ht).2).1.tendsto.comp (hrect_cont t ht))
    (fun t ht ↦ (hD_an _ (hrok t ht).1 (hrok t ht).2).2)
  have mk_slice : ∀ {γ : ℝ → ℂ} {a b : ℝ},
      ContinuousOn (fun p : ℝ × ℝ ↦ D (γ p.2 + (p.1 : ℂ) * I)) (Icc (0 : ℝ) δ₁ ×ˢ Icc a b) →
      ∀ s ∈ Icc (0 : ℝ) δ₁, ContinuousOn (fun t ↦ D (γ t + (s : ℂ) * I)) (Icc a b) :=
    fun hH s hs ↦ hH.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hs, ht⟩
  obtain ⟨Ψ₀, hΨ₀⟩ :=
    exists_hasContinuousPhaseOn_of_continuousOn hεR.le (mk_slice hP0.1 δ hδ_mem) (hP0.2 δ hδ_mem)
  obtain ⟨Ψ₁, hΨ₁⟩ := exists_hasContinuousPhaseOn_of_continuousOn Real.pi_pos.le
    (mk_slice hP1.1 δ hδ_mem) (hP1.2 δ hδ_mem)
  obtain ⟨Ψ₂, hΨ₂⟩ :=
    exists_hasContinuousPhaseOn_of_continuousOn hεR.le (mk_slice hP2.1 δ hδ_mem) (hP2.2 δ hδ_mem)
  obtain ⟨Ψ₃, hΨ₃⟩ := exists_hasContinuousPhaseOn_of_continuousOn Real.pi_pos.le
    (mk_slice hP3.1 δ hδ_mem) (hP3.2 δ hδ_mem)
  have hdiff₀ := phase_variation_sub_eq_arg_sub_arg_of_norm_sub_lt hεR.le
    ((mk_slice hP0.1 0 (left_mem_Icc.mpr hδ₁.le)).congr fun _ _ ↦ by simp) (mk_slice hP0.1 δ hδ_mem)
    (hpert₀ δ ⟨hδ, (min_le_left _ _).trans (min_le_left _ _)⟩)
    (hasContinuousPhaseOn_iff.mpr
      ⟨hη_cont.mono fun _ ht ↦ hε.trans_le ht.1, fun t ht ↦ hη_polar t (hε.trans_le ht.1)⟩) hΨ₀
  have hdiff₁ := phase_variation_sub_eq_arg_sub_arg_of_norm_sub_lt Real.pi_pos.le
    ((mk_slice hP1.1 0 (left_mem_Icc.mpr hδ₁.le)).congr fun _ _ ↦ by simp) (mk_slice hP1.1 δ hδ_mem)
    (hpert₁ δ ⟨hδ, (min_le_left _ _).trans (min_le_right _ _)⟩) hΦR hΨ₁
  have hΦ₂_unsh : HasContinuousPhaseOn (fun t ↦ D (γ₂ t)) (fun t ↦ -η (R + ε - t)) ε R := by
    refine hasContinuousPhaseOn_iff.mpr
      ⟨(hη_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun t ht ↦ show 0 < R + ε - t by linarith [ht.2]).neg, fun t ht ↦ ?_⟩
    dsimp only [γ₂]; have hk : 0 < R + ε - t := by linarith [ht.2]
    rw [hconj _ hk.ne', norm_conj]; conv_lhs => rw [hη_polar _ hk]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]; congr 2; push_cast; ring
  have hdiff₂ := phase_variation_sub_eq_arg_sub_arg_of_norm_sub_lt hεR.le
    ((mk_slice hP2.1 0 (left_mem_Icc.mpr hδ₁.le)).congr fun _ _ ↦ by simp) (mk_slice hP2.1 δ hδ_mem)
    (hpert₂ δ ⟨hδ, (min_le_right _ _).trans (min_le_left _ _)⟩) hΦ₂_unsh hΨ₂
  have hΦ₃_unsh : HasContinuousPhaseOn (fun θ ↦ D (γ₃ θ)) (fun θ ↦ Φ_ε (Real.pi - θ)) 0 Real.pi :=
    hΦε.comp (continuous_const.sub continuous_id).continuousOn
      fun θ hθ ↦ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hdiff₃ := phase_variation_sub_eq_arg_sub_arg_of_norm_sub_lt Real.pi_pos.le
    ((mk_slice hP3.1 0 (left_mem_Icc.mpr hδ₁.le)).congr fun _ _ ↦ by simp) (mk_slice hP3.1 δ hδ_mem)
    (hpert₃ δ ⟨hδ, (min_le_right _ _).trans (min_le_right _ _)⟩) hΦ₃_unsh hΨ₃
  have htele : (Ψ₀ R - Ψ₀ ε) + (Ψ₁ Real.pi - Ψ₁ 0) + (Ψ₂ R - Ψ₂ ε) + (Ψ₃ Real.pi - Ψ₃ 0) =
      2 * (η R - η ε) + (Φ_R Real.pi - Φ_R 0) + (Φ_ε 0 - Φ_ε Real.pi) := by
    rw [show γ₁ 0 = γ₀ R by simp [γ₀, γ₁]] at hdiff₁
    rw [show γ₂ ε = γ₁ Real.pi by dsimp [γ₁, γ₂]; rw [exp_I_pi]; push_cast; ring] at hdiff₂
    rw [show γ₃ 0 = γ₂ R by dsimp [γ₂, γ₃]; rw [sub_zero, exp_I_pi]; push_cast; ring,
      ← show γ₀ ε = γ₃ Real.pi by simp [γ₀, γ₃]] at hdiff₃
    rw [show R + ε - R = ε by ring, show R + ε - ε = R by ring] at hdiff₂
    simp only [sub_self, sub_zero] at hdiff₃; linarith only [hdiff₀, hdiff₁, hdiff₂, hdiff₃]
  have hmatch := indented_semicircle_match_rect hε hεR hδ hδ_S hD_an
    (hP0.2 δ hδ_mem) (hP2.2 δ hδ_mem) hΨ₀ hΨ₁ hΨ₂ hΨ₃ hΦ_rect
  have hD := rect_argument_principle_phase hε hεR hδ hN_diff hP_diff hD_eq hZN hZN_all hZP hZP_all
    (fun z hz ↦ ⟨(hδ_S z hz).1, (hδ_S z hz).2.2⟩) hΦ_rect
  linarith only [htele, hmatch, hD]

/-! ### Section 4: Canonical Continuous Phase Shift on `(0, \infty)` and Low-Energy Limit -/

/-- **Existence of the canonical continuous phase shift on `(0, \infty)`**: for any continuous
non-vanishing `D_{\mathrm{real}} : (0, \infty) \to \mathbb{C}` tending to `1` as `k \to \infty`,
there exists a continuous phase lift `\eta` on `(0, \infty)` normalized by `\eta(k) \to 0`. -/
theorem exists_canonical_phaseShift {D_real : ℝ → ℂ}
    (hcont : ContinuousOn D_real (Ioi (0 : ℝ)))
    (hne : ∀ k : ℝ, 0 < k → D_real k ≠ 0)
    (hlim : Tendsto D_real atTop (𝓝 (1 : ℂ))) :
    ∃ η : ℝ → ℝ, ContinuousOn η (Ioi (0 : ℝ)) ∧
      (∀ k : ℝ, 0 < k → D_real k = (‖D_real k‖ : ℂ) * Complex.exp (I * (η k : ℂ))) ∧
      Tendsto η atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hlim.eventually
    (Complex.isOpen_slitPlane.mem_nhds (Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one))))
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_slit : ∀ k : ℝ, M ≤ k → D_real k ∈ Complex.slitPlane :=
    fun k hk ↦ hM₀ k ((le_max_left M₀ 1).trans hk)
  have harg_polar : ∀ k : ℝ, D_real k =
      (‖D_real k‖ : ℂ) * Complex.exp (I * (Complex.arg (D_real k) : ℂ)) := fun k ↦ by
    rw [mul_comm I, Complex.norm_mul_exp_arg_mul_I]
  have hex : ∀ k : ℝ, 0 < k → k ≤ M →
      ∃ Φ : ℝ → ℝ, HasContinuousPhaseOn D_real Φ k M ∧ Φ M = Complex.arg (D_real M) :=
    fun k hk hkM ↦ exists_hasContinuousPhaseOn_with_val hkM (right_mem_Icc.mpr hkM)
      (hcont.mono fun _ hx ↦ lt_of_lt_of_le hk hx.1)
      (fun _ hx ↦ hne _ (lt_of_lt_of_le hk hx.1)) (harg_polar M)
  classical
  let η : ℝ → ℝ := fun k ↦
    if hkM : M ≤ k then Complex.arg (D_real k)
    else if hk0 : 0 < k then (Classical.choose (hex k hk0 (le_of_not_ge hkM))) k else 0
  have hη_ge : ∀ k : ℝ, M ≤ k → η k = Complex.arg (D_real k) := fun k hk ↦ by
    dsimp [η]; split_ifs; rfl
  have hη_eq_lift : ∀ {a : ℝ} (ha : 0 < a) (haM : a ≤ M) {Ψ : ℝ → ℝ},
      HasContinuousPhaseOn D_real Ψ a M → Ψ M = Complex.arg (D_real M) →
      ∀ k ∈ Icc a M, η k = Ψ k := fun ha haM Ψ hΨ hΨM k hk ↦ by
    by_cases hkM : M ≤ k
    · obtain rfl : k = M := le_antisymm hk.2 hkM; rw [hη_ge M le_rfl, hΨM]
    · have hk0 : 0 < k := lt_of_lt_of_le ha hk.1
      dsimp [η]; split_ifs
      obtain ⟨hΦ, hΦM⟩ := Classical.choose_spec (hex k hk0 (le_of_not_ge hkM))
      have hvar := phase_variation_eq_of_hasContinuousPhaseOn hk.2
        (fun _ hx ↦ hne _ (lt_of_lt_of_le hk0 hx.1)) hΦ (hΨ.mono (Icc_subset_Icc_left hk.1))
      linarith
  have harg_Ici : ContinuousOn (fun k ↦ Complex.arg (D_real k)) (Ici M) := fun k hk ↦
    (Complex.continuousAt_arg (hM_slit k hk)).tendsto.comp
      ((hcont k (lt_of_lt_of_le hM_pos hk)).mono_left
        (nhdsWithin_mono k fun _ hx ↦ lt_of_lt_of_le hM_pos hx))
  refine ⟨η, fun k₀ hk₀ ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · have hk₀_pos : 0 < k₀ := hk₀
    by_cases hgt : M < k₀
    · have hnhds : Ioi M ∈ 𝓝[Ioi (0 : ℝ)] k₀ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)
      exact ((harg_Ici.mono Ioi_subset_Ici_self k₀ hgt).mono_of_mem_nhdsWithin
        hnhds).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun k hk ↦ hη_ge k (le_of_lt hk)) (hη_ge k₀ hgt.le)
    · push Not at hgt; set a : ℝ := k₀ / 2
      have ha : 0 < a := half_pos hk₀_pos
      have haM : a ≤ M := by dsimp [a]; linarith
      obtain ⟨Ψ, hΨ, hΨM⟩ := hex a ha haM
      have hη_uni : ContinuousOn η (Ici a) := (Icc_union_Ici_eq_Ici haM) ▸
        ((hasContinuousPhaseOn_iff.mp hΨ).1.congr fun k hk ↦
          hη_eq_lift ha haM hΨ hΨM k hk).union_of_isClosed
          (harg_Ici.congr fun k hk ↦ hη_ge k hk) isClosed_Icc isClosed_Ici
      exact (hη_uni k₀ (show a ≤ k₀ by dsimp [a]; linarith)).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds (Ici_mem_nhds (by dsimp [a]; linarith)))
  · by_cases hkM : M ≤ k
    · rw [hη_ge k hkM]; exact harg_polar k
    · dsimp [η]; split_ifs
      exact (hasContinuousPhaseOn_iff.mp
        (Classical.choose_spec (hex k hk (le_of_not_ge hkM))).1).2 k
        (left_mem_Icc.mpr (le_of_not_ge hkM))
  · have harg_lim : Tendsto (fun k ↦ Complex.arg (D_real k)) atTop (𝓝 (0 : ℝ)) := by
      have h := (Complex.continuousAt_arg
        (Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one))).tendsto.comp hlim
      rwa [Complex.arg_one] at h
    exact harg_lim.congr' ((eventually_ge_atTop M).mono fun k hk ↦ (hη_ge k hk).symm)

/-- **Uniqueness of the canonical continuous phase shift** on `(0, \infty)`. -/
theorem canonical_phaseShift_unique {D_real : ℝ → ℂ} {η₁ η₂ : ℝ → ℝ}
    (hne : ∀ k : ℝ, 0 < k → D_real k ≠ 0) (h₁_cont : ContinuousOn η₁ (Ioi (0 : ℝ)))
    (h₁_polar : ∀ k : ℝ, 0 < k → D_real k = (‖D_real k‖ : ℂ) * Complex.exp (I * (η₁ k : ℂ)))
    (h₁_lim : Tendsto η₁ atTop (𝓝 (0 : ℝ))) (h₂_cont : ContinuousOn η₂ (Ioi (0 : ℝ)))
    (h₂_polar : ∀ k : ℝ, 0 < k → D_real k = (‖D_real k‖ : ℂ) * Complex.exp (I * (η₂ k : ℂ)))
    (h₂_lim : Tendsto η₂ atTop (𝓝 (0 : ℝ))) : ∀ k : ℝ, 0 < k → η₁ k = η₂ k := by
  let g : ℝ → ℝ := fun k ↦ (η₁ k - η₂ k) / (2 * Real.pi)
  have hg_int : ∀ k ∈ Ioi (0 : ℝ), ∃ n : ℤ, g k = n := fun k hk ↦ by
    obtain ⟨n, hn⟩ := exists_int_sub_eq_mul_two_pi_of_exp_eq
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne k hk)))
        ((h₁_polar k hk).symm.trans (h₂_polar k hk)))
    exact ⟨n, by dsimp [g]; rw [hn, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']⟩
  have hg_lim : Tendsto g atTop (𝓝 (0 : ℝ)) := by
    simpa [g] using (h₁_lim.sub h₂_lim).div_const (2 * Real.pi)
  intro k hk
  have hg_const : Tendsto g atTop (𝓝 (g k)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
      (eq_of_isPreconnected_int_valued isPreconnected_Ioi
        ((h₁_cont.sub h₂_cont).div_const (2 * Real.pi)) hg_int hx hk).symm)
  have hdiff : η₁ k - η₂ k = 0 :=
    (div_eq_zero_iff.mp (tendsto_nhds_unique hg_const hg_lim)).resolve_right Real.two_pi_pos.ne'
  linarith

/-- **Automatic existence of the low-energy phase limit `\eta(0^+)`** from power-law asymptotics
`D_{\mathrm{real}}(k) = C_0 k^m (1 + r(k))` with `C_0 \neq 0`, `m \in \mathbb{Z}`, and
`r(k) \to 0` as `k \to 0^+`. -/
theorem tendsto_phaseShift_nhdsGT_zero_of_mul_remainder {D_real r : ℝ → ℂ} {η : ℝ → ℝ}
    {C₀ : ℂ} {m : ℤ} (hC₀ : C₀ ≠ 0) (hD_cont : ContinuousOn D_real (Ioi (0 : ℝ)))
    (hη_cont : ContinuousOn η (Ioi (0 : ℝ)))
    (hη_polar : ∀ k : ℝ, 0 < k → D_real k = (‖D_real k‖ : ℂ) * Complex.exp (I * (η k : ℂ)))
    (hr : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)))
    (hD_eq : ∀ᶠ k : ℝ in 𝓝[>] (0 : ℝ), D_real k = C₀ * (k : ℂ) ^ m * (1 + r k)) :
    ∃ η_zero : ℝ, Tendsto η (𝓝[>] (0 : ℝ)) (𝓝 η_zero) := by
  have h1r_lim : Tendsto (fun k : ℝ ↦ 1 + r k) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa using tendsto_const_nhds.add hr
  have h1_slit : (1 : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hD_eq.and (h1r_lim.eventually (Complex.isOpen_slitPlane.mem_nhds h1_slit))))
  have hδ' : ∀ {k : ℝ}, 0 < k → k < δ →
      D_real k = C₀ * (k : ℂ) ^ m * (1 + r k) ∧ 1 + r k ∈ Complex.slitPlane := fun hk0 hkδ ↦
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hk0]; exact hkδ) hk0
  let ψ : ℝ → ℝ := fun k ↦ Complex.arg C₀ + Complex.arg (1 + r k)
  have h1r_cont : ContinuousOn (fun k : ℝ ↦ 1 + r k) (Ioo (0 : ℝ) δ) := by
    have hden_cont : ContinuousOn (fun k : ℝ ↦ C₀ * (k : ℂ) ^ m) (Ioo (0 : ℝ) δ) :=
      continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).zpow₀ m
        fun k hk ↦ Or.inl (Complex.ofReal_ne_zero.mpr hk.1.ne'))
    have hD_oo : ContinuousOn D_real (Ioo (0 : ℝ) δ) := hD_cont.mono fun _ hk ↦ hk.1
    exact (hD_oo.div hden_cont fun k hk ↦
        mul_ne_zero hC₀ (zpow_ne_zero m (Complex.ofReal_ne_zero.mpr hk.1.ne'))).congr fun k hk ↦ by
      simp only [Pi.div_apply, (hδ' hk.1 hk.2).1]
      field_simp [hC₀, zpow_ne_zero m (Complex.ofReal_ne_zero.mpr hk.1.ne')]
  have hψ_cont : ContinuousOn ψ (Ioo (0 : ℝ) δ) := continuousOn_const.add fun k hk ↦
    (Complex.continuousAt_arg (hδ' hk.1 hk.2).2).tendsto.comp (h1r_cont k hk)
  have hψ_polar : ∀ k ∈ Ioo (0 : ℝ) δ,
      D_real k = (‖D_real k‖ : ℂ) * Complex.exp (I * (ψ k : ℂ)) := fun k hk ↦ by
    obtain ⟨heq, _⟩ := hδ' hk.1 hk.2
    have hkm_cast : ((k : ℂ) ^ m) = ((k ^ m : ℝ) : ℂ) := by push_cast; rfl
    have hC₀_p : C₀ = (‖C₀‖ : ℂ) * Complex.exp (I * (Complex.arg C₀ : ℂ)) := by
      rw [mul_comm I, Complex.norm_mul_exp_arg_mul_I]
    have h1r_p : 1 + r k = (‖1 + r k‖ : ℂ) * Complex.exp (I * (Complex.arg (1 + r k) : ℂ)) := by
      rw [mul_comm I, Complex.norm_mul_exp_arg_mul_I]
    have hnorm : (‖D_real k‖ : ℂ) = (‖C₀‖ : ℂ) * ((k ^ m : ℝ) : ℂ) * (‖1 + r k‖ : ℂ) := by
      rw [heq, norm_mul, norm_mul, hkm_cast, Complex.norm_of_nonneg (zpow_pos hk.1 m).le]
      push_cast; ring
    dsimp [ψ]; push_cast; rw [mul_add, Complex.exp_add, hnorm]
    conv_lhs => rw [heq, hC₀_p, hkm_cast, h1r_p]
    ring
  let g : ℝ → ℝ := fun k ↦ (η k - ψ k) / (2 * Real.pi)
  have hg_int : ∀ k ∈ Ioo (0 : ℝ) δ, ∃ n : ℤ, g k = n := fun k hk ↦ by
    have hD_ne : D_real k ≠ 0 := by
      rw [(hδ' hk.1 hk.2).1]
      exact mul_ne_zero (mul_ne_zero hC₀ (zpow_ne_zero m (Complex.ofReal_ne_zero.mpr hk.1.ne')))
        (Complex.slitPlane_ne_zero (hδ' hk.1 hk.2).2)
    obtain ⟨n, hn⟩ := exists_int_sub_eq_mul_two_pi_of_exp_eq
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hD_ne))
        ((hη_polar k hk.1).symm.trans (hψ_polar k hk)))
    exact ⟨n, by dsimp [g]; rw [hn, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']⟩
  have hmid : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
  obtain ⟨n, hn⟩ := hg_int (δ / 2) hmid
  refine ⟨Complex.arg C₀ + (n : ℝ) * (2 * Real.pi), ?_⟩
  have harg_lim : Tendsto (fun k : ℝ ↦ Complex.arg (1 + r k)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := (Complex.continuousAt_arg h1_slit).tendsto.comp h1r_lim
    rwa [Complex.arg_one] at h
  have hη_oo : ContinuousOn η (Ioo (0 : ℝ) δ) := hη_cont.mono fun _ h ↦ h.1
  refine (show Tendsto (fun k : ℝ ↦ Complex.arg C₀ + Complex.arg (1 + r k) +
      (n : ℝ) * (2 * Real.pi)) (𝓝[>] (0 : ℝ)) (𝓝 (Complex.arg C₀ + (n : ℝ) * (2 * Real.pi))) by
    simpa using (tendsto_const_nhds.add harg_lim).add tendsto_const_nhds).congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ_pos) fun k hk ↦ ?_)
  have heq := (eq_of_isPreconnected_int_valued isPreconnected_Ioo
    ((hη_oo.sub hψ_cont).div_const (2 * Real.pi)) hg_int hk hmid).trans hn
  have hmul := congr_arg (· * (2 * Real.pi)) heq
  simp only [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hmul
  dsimp [ψ] at hmul; linarith

/-- **Automatic existence of the low-energy phase limit `\eta(0^+)`** from `o(k^m)` asymptotics
`D_{\mathrm{real}}(k) - C_0 k^m = o(k^m)` as `k \to 0^+`. -/
theorem tendsto_phaseShift_nhdsGT_zero_of_isLittleO {D_real : ℝ → ℂ} {η : ℝ → ℝ}
    {C₀ : ℂ} {m : ℤ} (hC₀ : C₀ ≠ 0)
    (hD_cont : ContinuousOn D_real (Ioi (0 : ℝ)))
    (hη_cont : ContinuousOn η (Ioi (0 : ℝ)))
    (hη_polar : ∀ k : ℝ, 0 < k → D_real k = (‖D_real k‖ : ℂ) * Complex.exp (I * (η k : ℂ)))
    (hD_asymp : (fun k : ℝ ↦ D_real k - C₀ * (k : ℂ) ^ m) =o[𝓝[>] (0 : ℝ)]
      (fun k : ℝ ↦ (k : ℂ) ^ m)) :
    ∃ η_zero : ℝ, Tendsto η (𝓝[>] (0 : ℝ)) (𝓝 η_zero) := by
  let r : ℝ → ℂ := fun k ↦ (D_real k - C₀ * (k : ℂ) ^ m) / (C₀ * (k : ℂ) ^ m)
  refine tendsto_phaseShift_nhdsGT_zero_of_mul_remainder (r := r) (m := m) hC₀ hD_cont hη_cont
    hη_polar ?_ ?_
  · exact (by simpa only [zero_div] using hD_asymp.tendsto_div_nhds_zero.div_const C₀ :
      Tendsto (fun k : ℝ ↦ ((D_real k - C₀ * (k : ℂ) ^ m) / (k : ℂ) ^ m) / C₀)
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ))).congr'
      (Filter.Eventually.of_forall fun k ↦ by dsimp [r]; rw [div_div, mul_comm C₀])
  · filter_upwards [self_mem_nhdsWithin] with k hk
    have hden : C₀ * (k : ℂ) ^ m ≠ 0 :=
      mul_ne_zero hC₀ (zpow_ne_zero m (Complex.ofReal_ne_zero.mpr (ne_of_gt hk)))
    dsimp [r]; rw [mul_add, mul_one, mul_div_cancel₀ _ hden, add_sub_cancel]

end Papers.arxiv_2301_11388
