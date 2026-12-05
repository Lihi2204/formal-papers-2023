module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v1),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs
public import Papers.arxiv_2310_13668.Transformations
public import Papers.arxiv_2310_13668.GConvexity
public import Papers.arxiv_2310_13668.GConvexSecondDeriv
import Papers.arxiv_2310_13668.GConvexityCharacterization
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semi-Taylor Lower Bounds for $\mathcal{G}$-Convex Compositions

Formalization of the second-order semi-Taylor inequalities (`lmm:semitaylor` (i)–(ii)) in
Section 4.4 (`sec_distfun.tex`) of Christof Schötz, *Variance Inequalities for Transformed Fréchet
Means in Hadamard Spaces* (`arXiv:2310.13668v1`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Semi-Taylor inequalities (`lmm:semitaylor`) -/

private lemma integral_semitaylor_of_convexOn_lipschitz {I : Set ℝ} (hI : Convex ℝ I)
    {g : ℝ → ℝ} {K : ℝ≥0} {t c : ℝ} (ht_pos : 0 < t)
    (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I) (hg_conv : ConvexOn ℝ I g) (hg_lip : LipschitzOnWith K g I)
    (hc_ae : ∀ᵐ r ∂volume.restrict (Ioo 0 t),
      DifferentiableAt ℝ (rightDeriv g) r → c ≤ deriv (rightDeriv g) r) :
    t * rightDeriv g 0 + (1 / 2 : ℝ) * t ^ 2 * c ≤ g t - g 0 := by
  have hsub_0t : Icc 0 t ⊆ I := hI.ordConnected.out h0 ht
  have hlip_0t : LipschitzOnWith K g (uIcc 0 t) :=
    (uIcc_of_le ht_pos.le).symm ▸ hg_lip.mono hsub_0t
  obtain ⟨hdiff_ae, hint_dg, hint_eq⟩ := absolutelyContinuous_ae_diff_and_integral_deriv_eq
    ht_pos.le hlip_0t.absolutelyContinuousOnInterval
  have hsub_oo : Ioo 0 t ⊆ rightTrim I := fun s hs ↦
    mem_rightTrim_iff.2 ⟨hsub_0t ⟨hs.1.le, hs.2.le⟩, t, ht, hs.2⟩
  have hmono_rg : MonotoneOn (rightDeriv g) (rightTrim I) :=
    rightDeriv_mono_on_rightTrim hI hg_conv hg_lip
  have h0_rt : (0 : ℝ) ∈ rightTrim I := mem_rightTrim_iff.2 ⟨h0, t, ht, ht_pos⟩
  have hdiff_oo : ∀ᵐ s ∂volume.restrict (Ioo 0 t), DifferentiableAt ℝ g s := by
    rw [← restrict_Ioo_eq_restrict_Icc] at hdiff_ae
    exact hdiff_ae
  have hslope_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      rightDeriv g 0 + c * s ≤ deriv g s := by
    filter_upwards [hdiff_oo, ae_restrict_mem measurableSet_Ioo] with s hs_diff hs_mem
    have hs_pos : 0 < s := hs_mem.1
    have hrg_s : rightDeriv g s = deriv g s :=
      (hasRightDerivAt_iff.2 hs_diff.hasDerivAt.hasDerivWithinAt).rightDeriv_eq
    have hε_bound : ∀ ε ∈ Ioo 0 s, c * (s - ε) ≤ deriv g s - rightDeriv g 0 := fun ε hε ↦ by
      have hεs : ε < s := hε.2
      have hsub_εs : Icc ε s ⊆ rightTrim I := fun r hr ↦ hsub_oo ⟨hε.1.trans_le hr.1,
        hr.2.trans_lt hs_mem.2⟩
      obtain ⟨_, hint_rg, hint_le⟩ :=
        monotoneOn_ae_diff_and_integral_deriv_le hεs (hmono_rg.mono hsub_εs)
      have hae_sub : ∀ᵐ r ∂volume.restrict (Icc ε s),
          c ≤ deriv (rightDeriv g) r := by
        rw [← restrict_Ioo_eq_restrict_Icc]
        have hIoo : Ioo ε s ⊆ Ioo 0 t :=
          fun r hr ↦ ⟨hε.1.trans hr.1, hr.2.trans hs_mem.2⟩
        have hc_sub := ae_mono (Measure.restrict_mono hIoo le_rfl) hc_ae
        have hd_sub := ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
          (monotoneOn_ae_diff_and_integral_deriv_le hεs (hmono_rg.mono hsub_εs)).1
        filter_upwards [hc_sub, hd_sub] with r hcr hdr
        exact hcr hdr.1
      have hconst : ∫ _ in ε..s, c = c * (s - ε) := by simp [smul_eq_mul]; ring
      have hm := intervalIntegral.integral_mono_ae_restrict hεs.le
        intervalIntegrable_const hint_rg hae_sub
      rw [hconst] at hm
      have h0ε : rightDeriv g 0 ≤ rightDeriv g ε :=
        hmono_rg h0_rt (hsub_oo ⟨hε.1, hε.2.trans hs_mem.2⟩) hε.1.le
      linarith [hm, hint_le, hrg_s]
    have hlim : Tendsto (fun ε ↦ c * (s - ε)) (𝓝[>] 0) (𝓝 (c * s)) := by
      simpa using ((show Continuous (fun ε : ℝ ↦ c * (s - ε)) by fun_prop).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hle_s : c * s ≤ deriv g s - rightDeriv g 0 :=
      le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hs_pos) hε_bound)
    linarith
  have hlin_int : IntervalIntegrable (fun s ↦ rightDeriv g 0 + c * s) volume 0 t :=
    (by fun_prop : Continuous fun s : ℝ ↦ rightDeriv g 0 + c * s).intervalIntegrable 0 t
  have hlin_val : (∫ s in (0 : ℝ)..t, (rightDeriv g 0 + c * s)) =
      t * rightDeriv g 0 + (1 / 2 : ℝ) * t ^ 2 * c := by
    have hderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ rightDeriv g 0 * u + (1 / 2 : ℝ) * c * u ^ 2)
        (rightDeriv g 0 + c * s) s := fun s ↦ by
      have h1 := (hasDerivAt_id s).const_mul (rightDeriv g 0)
      have h2 := ((hasDerivAt_id s).pow 2).const_mul ((1 / 2 : ℝ) * c)
      exact (h1.add h2).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hlin_int]
    simp; ring
  have hslope_icc : ∀ᵐ s ∂volume.restrict (Icc 0 t), rightDeriv g 0 + c * s ≤ deriv g s := by
    rwa [← restrict_Ioo_eq_restrict_Icc]
  have hm := intervalIntegral.integral_mono_ae_restrict ht_pos.le hlin_int hint_dg hslope_icc
  rw [hlin_val, hint_eq] at hm
  exact hm

private lemma convex_max_le_endpoints {I : Set ℝ} {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ I f) {a b s : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hs : s ∈ Icc a b) :
    f s ≤ max (f a) (f b) := by
  rcases eq_or_lt_of_le (hs.1.trans hs.2) with rfl | hlt
  · obtain rfl : s = a := le_antisymm hs.2 hs.1
    exact le_max_left _ _
  · set θ := (s - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hs.1) (sub_pos.2 hlt).le
    have hθ1 : 0 ≤ 1 - θ :=
      sub_nonneg.2 ((div_le_one (sub_pos.2 hlt)).2 (sub_le_sub_right hs.2 _))
    have hc := hf_conv.2 ha hb hθ1 hθ0 (by ring)
    have heq : (1 - θ) * a + θ * b = s := by
      dsimp [θ]; field_simp [(sub_pos.2 hlt).ne']; ring
    simp only [smul_eq_mul, heq] at hc
    calc f s ≤ (1 - θ) * f a + θ * f b := hc
      _ ≤ (1 - θ) * max (f a) (f b) + θ * max (f a) (f b) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
      _ = max (f a) (f b) := by ring

/-- Lemma `lmm:semitaylor` (i) for $t > 0$ (requires only $0, t \in I$):
$f(t) - f(0) \ge t f^\oplus(0) + \frac{1}{2} t^2 \frac{1 - \max(f^\oplus(0)^2, f^\ominus(t)^2)}
{\max(f(0), f(t))}$. -/
theorem semitaylor_median_of_pos {I : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hI : Convex ℝ I) (hf : IsGConvexOn f I) (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I) (ht_pos : 0 < t) :
    f t - f 0 ≥ t * rightDeriv f 0 +
      (1 / 2 : ℝ) * t ^ 2 * (1 - max (rightDeriv f 0 ^ 2) (leftDeriv f t ^ 2)) /
        max (f 0) (f t) := by
  have hconv := convexOn_of_isGConvexOn hI hf
  have hlip := lipschitzOnWith_one_of_isGConvexOn hf
  have h0_rt : (0 : ℝ) ∈ rightTrim I := mem_rightTrim_iff.2 ⟨h0, t, ht, ht_pos⟩
  have ht_lt : t ∈ leftTrim I := mem_leftTrim_iff.2 ⟨ht, 0, h0, ht_pos⟩
  have hr0_bd := (hasRightDerivAt_of_isGConvexOn hI hf h0_rt).2
  have hlt_bd := (hasLeftDerivAt_of_isGConvexOn hI hf ht_lt).2
  have hnum_nn : 0 ≤ 1 - max (rightDeriv f 0 ^ 2) (leftDeriv f t ^ 2) := by
    have h1 : rightDeriv f 0 ^ 2 ≤ 1 := by nlinarith [(abs_le.1 hr0_bd).1, (abs_le.1 hr0_bd).2]
    have h2 : leftDeriv f t ^ 2 ≤ 1 := by nlinarith [(abs_le.1 hlt_bd).1, (abs_le.1 hlt_bd).2]
    linarith [max_le h1 h2]
  have hmax_pos : 0 < max (f 0) (f t) := by
    rcases (nonneg_of_isGConvexOn hf 0 h0).eq_or_lt with h0_eq | h0_pos
    · have hft : f t = |t - 0| := eq_abs_sub_of_isGConvexOn_eq_zero hf h0 h0_eq.symm t ht
      rw [sub_zero, abs_of_pos ht_pos] at hft
      exact lt_max_of_lt_right (by linarith)
    · exact lt_max_of_lt_left h0_pos
  set c : ℝ := (1 - max (rightDeriv f 0 ^ 2) (leftDeriv f t ^ 2)) / max (f 0) (f t)
  have hsub_0t : Icc 0 t ⊆ I := hI.ordConnected.out h0 ht
  have hmono_rf := rightDeriv_mono_on_rightTrim hI hconv hlip
  have hc_ae : ∀ᵐ r ∂volume.restrict (Ioo 0 t),
      DifferentiableAt ℝ (rightDeriv f) r → c ≤ deriv (rightDeriv f) r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr hr_diff
    have hr_lt : r ∈ leftTrim I := mem_leftTrim_iff.2 ⟨hsub_0t ⟨hr.1.le, hr.2.le⟩, 0, h0, hr.1⟩
    have hr_rt : r ∈ rightTrim I := mem_rightTrim_iff.2 ⟨hsub_0t ⟨hr.1.le, hr.2.le⟩, t, ht, hr.2⟩
    have hr_int : r ∈ interiorInterval I := mem_interiorInterval_iff.2 ⟨hr_lt, hr_rt⟩
    obtain ⟨hfr_pos, hfr_lb⟩ := pos_and_secondDeriv_ge_of_hasDerivAt_rightDeriv hI hf hr_int
      hr_diff.hasDerivAt
    have hr_le_max : f r ≤ max (f 0) (f t) := convex_max_le_endpoints hconv h0 ht ⟨hr.1.le, hr.2.le⟩
    have hrf_between : rightDeriv f 0 ≤ rightDeriv f r ∧ rightDeriv f r ≤ leftDeriv f t :=
      ⟨hmono_rf h0_rt hr_rt hr.1.le, rightDeriv_le_leftDeriv_of_lt hI hconv hlip hr_rt ht_lt hr.2⟩
    have hsq_le : rightDeriv f r ^ 2 ≤ max (rightDeriv f 0 ^ 2) (leftDeriv f t ^ 2) := by
      rcases le_total 0 (rightDeriv f r) with hr_nn | hr_np
      · exact le_max_of_le_right (by nlinarith [hrf_between.2])
      · exact le_max_of_le_left (by nlinarith [hrf_between.1])
    have hnum_le : 1 - max (rightDeriv f 0 ^ 2) (leftDeriv f t ^ 2) ≤ 1 - rightDeriv f r ^ 2 :=
      sub_le_sub_left hsq_le 1
    exact ((div_le_div_of_nonneg_left hnum_nn hfr_pos hr_le_max).trans
      (div_le_div_of_nonneg_right hnum_le hfr_pos.le)).trans hfr_lb
  have hst := integral_semitaylor_of_convexOn_lipschitz hI ht_pos h0 ht hconv hlip hc_ae
  simpa only [c, mul_div_assoc'] using hst

/-- Lemma `lmm:semitaylor` (i), general $t \neq 0$ form when $0 \in I^\oplus$ and $t \in I^\ominus$
(both hold automatically whenever $0, t \in I$ and $0 < t$, or when $0, t \in \mathring{I}$):
$f(t) - f(0) \ge t f^\oplus(0) + \frac{1}{2} t^2 \frac{1 - \max(f^\oplus(0)^2, f^\ominus(t)^2)}
{\max(f(0), f(t))}$. -/
theorem semitaylor_median {I : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hI : Convex ℝ I) (hf : IsGConvexOn f I)
    (h0 : (0 : ℝ) ∈ rightTrim I) (ht : t ∈ leftTrim I) (ht_ne : t ≠ 0) :
    f t - f 0 ≥ t * rightDeriv f 0 +
      (1 / 2 : ℝ) * t ^ 2 * (1 - max (rightDeriv f 0 ^ 2) (leftDeriv f t ^ 2)) /
        max (f 0) (f t) := by
  have h0I : (0 : ℝ) ∈ I := (mem_rightTrim_iff.1 h0).1
  have htI : t ∈ I := (mem_leftTrim_iff.1 ht).1
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · let I' : Set ℝ := Neg.neg ⁻¹' I
    let g : ℝ → ℝ := fun s ↦ f (-s)
    have hI' : Convex ℝ I' := fun x hx y hy a b ha hb hab ↦ by
      simpa only [I', mem_preimage, smul_eq_mul, neg_add, ← mul_neg] using hI hx hy ha hb hab
    have hg : IsGConvexOn g I' := by
      rw [isGConvexOn_iff]
      intro s₀ hs₀
      obtain ⟨g₀, hg₀, hg₀_eq, hg₀_le⟩ := (isGConvexOn_iff.1 hf) (-s₀) hs₀
      rcases isInClassG_iff.1 hg₀ with ⟨a₀, h, hh, rfl⟩
      refine ⟨inClassG (-a₀) h, isInClassG_iff.2 ⟨-a₀, h, hh, rfl⟩, ?_, fun s hs ↦ ?_⟩
      · simpa only [g, inClassG_def, show -s₀ - a₀ = -(s₀ - -a₀) by ring, neg_sq] using hg₀_eq
      · simpa only [g, inClassG_def, show s - -a₀ = -(-s - a₀) by ring, neg_sq] using
          hg₀_le (-s) hs
    have h0' : (0 : ℝ) ∈ I' := by simpa [I'] using h0I
    have ht' : -t ∈ I' := by simpa [I'] using htI
    have hst := semitaylor_median_of_pos hI' hg h0' ht' (neg_pos.2 ht_neg)
    have h0_lt : (0 : ℝ) ∈ leftTrim I := mem_leftTrim_iff.2 ⟨h0I, t, htI, ht_neg⟩
    have ht_rt : t ∈ rightTrim I := mem_rightTrim_iff.2 ⟨htI, 0, h0I, ht_neg⟩
    have h0_int : (0 : ℝ) ∈ interiorInterval I := mem_interiorInterval_iff.2 ⟨h0_lt, h0⟩
    have ht_int : t ∈ interiorInterval I := mem_interiorInterval_iff.2 ⟨ht, ht_rt⟩
    have hconv := convexOn_of_isGConvexOn hI hf
    have hlip := lipschitzOnWith_one_of_isGConvexOn hf
    have hrg0 : rightDeriv g 0 = -leftDeriv f 0 := by
      have hl : HasDerivWithinAt f (leftDeriv f 0) (Iio 0) (-0) := by
        simpa only [neg_zero] using
          hasLeftDerivAt_iff.1 (hasLeftDerivAt_of_isGConvexOn hI hf h0_lt).1
      have hneg : HasDerivWithinAt (fun s : ℝ ↦ -s) (-1) (Ioi 0) 0 :=
        (hasDerivWithinAt_id 0 (Ioi 0)).neg
      have hmaps : MapsTo (fun s : ℝ ↦ -s) (Ioi 0) (Iio 0) :=
        fun s hs ↦ mem_Iio.2 (neg_lt_zero.2 (mem_Ioi.1 hs))
      have hc : HasDerivWithinAt g (-leftDeriv f 0) (Ioi 0) 0 :=
        (hl.comp 0 hneg hmaps).congr_deriv (by ring)
      exact (hasRightDerivAt_iff.2 hc).rightDeriv_eq
    have hlgt : leftDeriv g (-t) = -rightDeriv f t := by
      have hr : HasDerivWithinAt f (rightDeriv f t) (Ioi t) (- -t) := by
        simpa only [neg_neg] using
          hasRightDerivAt_iff.1 (hasRightDerivAt_of_isGConvexOn hI hf ht_rt).1
      have hneg : HasDerivWithinAt (fun s : ℝ ↦ -s) (-1) (Iio (-t)) (-t) :=
        (hasDerivWithinAt_id (-t) (Iio (-t))).neg
      have hmaps : MapsTo (fun s : ℝ ↦ -s) (Iio (-t)) (Ioi t) :=
        fun s hs ↦ mem_Ioi.2 (by linarith [mem_Iio.1 hs])
      have hc : HasDerivWithinAt g (-rightDeriv f t) (Iio (-t)) (-t) :=
        (hr.comp (-t) hneg hmaps).congr_deriv (by ring)
      exact (hasLeftDerivAt_iff.2 hc).leftDeriv_eq
    simp only [g, neg_zero, neg_neg, hrg0, hlgt, neg_sq] at hst
    have h0_lr : leftDeriv f 0 ≤ rightDeriv f 0 :=
      leftDeriv_le_rightDeriv_of_mem_interiorInterval hI hconv h0_int
    have ht_lr : leftDeriv f t ≤ rightDeriv f t :=
      leftDeriv_le_rightDeriv_of_mem_interiorInterval hI hconv ht_int
    have htr_l0 : rightDeriv f t ≤ leftDeriv f 0 :=
      rightDeriv_le_leftDeriv_of_lt hI hconv hlip ht_rt h0_lt ht_neg
    have hmax_le :
        max (leftDeriv f 0 ^ 2) (rightDeriv f t ^ 2) ≤
          max (rightDeriv f 0 ^ 2) (leftDeriv f t ^ 2) := by
      have hl0_sq : leftDeriv f 0 ^ 2 ≤ max (rightDeriv f 0 ^ 2) (leftDeriv f t ^ 2) := by
        rcases le_total 0 (leftDeriv f 0) with h | h
        · exact le_max_of_le_left (by nlinarith)
        · exact le_max_of_le_right (by nlinarith [ht_lr.trans htr_l0])
      have hrt_sq : rightDeriv f t ^ 2 ≤ max (rightDeriv f 0 ^ 2) (leftDeriv f t ^ 2) := by
        rcases le_total 0 (rightDeriv f t) with h | h
        · exact le_max_of_le_left (by nlinarith [htr_l0.trans h0_lr])
        · exact le_max_of_le_right (by nlinarith)
      exact max_le hl0_sq hrt_sq
    have hmax_pos : 0 < max (f 0) (f t) := by
      rcases (nonneg_of_isGConvexOn hf 0 h0I).eq_or_lt with h0_eq | h0_pos
      · have hft : f t = |t - 0| := eq_abs_sub_of_isGConvexOn_eq_zero hf h0I h0_eq.symm t htI
        rw [sub_zero, abs_of_neg ht_neg] at hft
        exact lt_max_of_lt_right (by linarith)
      · exact lt_max_of_lt_left h0_pos
    have hquad_le :
        (1 / 2 : ℝ) * t ^ 2 * (1 - max (rightDeriv f 0 ^ 2) (leftDeriv f t ^ 2)) /
            max (f 0) (f t) ≤
          (1 / 2 : ℝ) * t ^ 2 * (1 - max (leftDeriv f 0 ^ 2) (rightDeriv f t ^ 2)) /
            max (f 0) (f t) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hmax_le 1) (by positivity)) hmax_pos.le
    have hlin_le : t * rightDeriv f 0 ≤ -t * -leftDeriv f 0 := by nlinarith
    linarith
  · exact semitaylor_median_of_pos hI hf h0I htI ht_pos

/-- Lemma `lmm:semitaylor` (ii) for $t > 0$ (requires only $0, t \in I$):
$(\tau \circ f)(t) - (\tau \circ f)(0) \ge t (\tau \circ f)^\oplus(0) +
\frac{1}{2} t^2 \tau'^\oplus(\max(f(0), f(t)))$. -/
theorem semitaylor_tran_of_pos {τ f : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hτ : IsClassS τ) (hI : Convex ℝ I) (hf : IsGConvexOn f I)
    (h0 : (0 : ℝ) ∈ I) (ht : t ∈ I) (ht_pos : 0 < t) :
    (τ ∘ f) t - (τ ∘ f) 0 ≥ t * rightDeriv (τ ∘ f) 0 +
      (1 / 2 : ℝ) * t ^ 2 * tauRightSecondDeriv τ (max (f 0) (f t)) := by
  have hsub_0t : Icc 0 t ⊆ I := hI.ordConnected.out h0 ht
  have hconv_f := convexOn_of_isGConvexOn hI hf
  have hlip_f := lipschitzOnWith_one_of_isGConvexOn hf
  have hconv_comp := convexOn_comp_of_isClassS hτ hI hconv_f (nonneg_of_isGConvexOn hf)
  have hlip_comp := convex_comp_lipschitzOn_Icc hτ hI hf h0 ht ht_pos.le
  have hmono_rf : MonotoneOn (rightDeriv f) (Ioo 0 t) :=
    (rightDeriv_mono_on_rightTrim hI hconv_f hlip_f).mono fun s hs ↦
      mem_rightTrim_iff.2 ⟨hsub_0t ⟨hs.1.le, hs.2.le⟩, t, ht, hs.2⟩
  have hdiff_rf : ∀ᵐ r ∂volume.restrict (Ioo 0 t), DifferentiableAt ℝ (rightDeriv f) r := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hmono_rf.ae_differentiableWithinAt_of_mem] with r hr hmem
    exact (hr hmem).differentiableAt (isOpen_Ioo.mem_nhds hmem)
  set c : ℝ := tauRightSecondDeriv τ (max (f 0) (f t))
  have hc_ae : ∀ᵐ r ∂volume.restrict (Ioo 0 t),
      DifferentiableAt ℝ (rightDeriv (τ ∘ f)) r → c ≤ deriv (rightDeriv (τ ∘ f)) r := by
    filter_upwards [hdiff_rf, ae_restrict_mem measurableSet_Ioo] with r hr_rf hr_mem hr_rc
    have hr_int : r ∈ interiorInterval I := mem_interiorInterval_iff.2
      ⟨mem_leftTrim_iff.2 ⟨hsub_0t ⟨hr_mem.1.le, hr_mem.2.le⟩, 0, h0, hr_mem.1⟩,
        mem_rightTrim_iff.2 ⟨hsub_0t ⟨hr_mem.1.le, hr_mem.2.le⟩, t, ht, hr_mem.2⟩⟩
    have hfr_pos : 0 < f r :=
      (pos_and_secondDeriv_ge_of_hasDerivAt_rightDeriv hI hf hr_int hr_rf.hasDerivAt).1
    have hfr_max : f r ≤ max (f 0) (f t) :=
      convex_max_le_endpoints hconv_f h0 ht ⟨hr_mem.1.le, hr_mem.2.le⟩
    have hanti : c ≤ tauRightSecondDeriv τ (f r) :=
      tauRightSecondDeriv_antitoneOn hτ hfr_pos (hfr_pos.trans_le hfr_max) hfr_max
    have h2d := (tau_comp_secondDeriv_ge_of_hasDerivAt_rightDeriv hτ hI hf hr_int
      hr_rf.hasDerivAt).2.2.2
    have hderiv_eq : rightDeriv (rightDeriv (τ ∘ f)) r = deriv (rightDeriv (τ ∘ f)) r :=
      (hasRightDerivAt_iff.2 hr_rc.hasDerivAt.hasDerivWithinAt).rightDeriv_eq
    linarith
  have hconv_icc := hconv_comp.subset hsub_0t (convex_Icc 0 t)
  exact integral_semitaylor_of_convexOn_lipschitz (convex_Icc 0 t) ht_pos
    (left_mem_Icc.2 ht_pos.le) (right_mem_Icc.2 ht_pos.le) hconv_icc hlip_comp
    (hc_ae.mono fun r hr hd ↦ hr hd)

/-- Lemma `lmm:semitaylor` (ii), general $t \neq 0$ form when $0 \in I^\oplus$ and $t \in I$
(holds automatically whenever $0, t \in I$ and $0 < t$, or when $0 \in \mathring{I}$ and
$t \in I \setminus \{0\}$):
$(\tau \circ f)(t) - (\tau \circ f)(0) \ge t (\tau \circ f)^\oplus(0) +
\frac{1}{2} t^2 \tau'^\oplus(\max(f(0), f(t)))$. -/
theorem semitaylor_tran {τ f : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hτ : IsClassS τ) (hI : Convex ℝ I) (hf : IsGConvexOn f I)
    (h0 : (0 : ℝ) ∈ rightTrim I) (ht : t ∈ I) (ht_ne : t ≠ 0) :
    (τ ∘ f) t - (τ ∘ f) 0 ≥ t * rightDeriv (τ ∘ f) 0 +
      (1 / 2 : ℝ) * t ^ 2 * tauRightSecondDeriv τ (max (f 0) (f t)) := by
  have h0I : (0 : ℝ) ∈ I := (mem_rightTrim_iff.1 h0).1
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · let I' : Set ℝ := Neg.neg ⁻¹' I
    let g : ℝ → ℝ := fun s ↦ f (-s)
    have hI' : Convex ℝ I' := fun x hx y hy a b ha hb hab ↦ by
      simpa only [I', mem_preimage, smul_eq_mul, neg_add, ← mul_neg] using hI hx hy ha hb hab
    have hg : IsGConvexOn g I' := by
      rw [isGConvexOn_iff]
      intro s₀ hs₀
      obtain ⟨g₀, hg₀, hg₀_eq, hg₀_le⟩ := (isGConvexOn_iff.1 hf) (-s₀) hs₀
      rcases isInClassG_iff.1 hg₀ with ⟨a₀, h, hh, rfl⟩
      refine ⟨inClassG (-a₀) h, isInClassG_iff.2 ⟨-a₀, h, hh, rfl⟩, ?_, fun s hs ↦ ?_⟩
      · simpa only [g, inClassG_def, show -s₀ - a₀ = -(s₀ - -a₀) by ring, neg_sq] using hg₀_eq
      · simpa only [g, inClassG_def, show s - -a₀ = -(-s - a₀) by ring, neg_sq] using
          hg₀_le (-s) hs
    have h0' : (0 : ℝ) ∈ I' := by simpa [I'] using h0I
    have ht' : -t ∈ I' := by simpa [I'] using ht
    have hst := semitaylor_tran_of_pos hτ hI' hg h0' ht' (neg_pos.2 ht_neg)
    have h0_lt : (0 : ℝ) ∈ leftTrim I := mem_leftTrim_iff.2 ⟨h0I, t, ht, ht_neg⟩
    have h0_int : (0 : ℝ) ∈ interiorInterval I := mem_interiorInterval_iff.2 ⟨h0_lt, h0⟩
    have hconv_comp := convexOn_comp_of_isClassS hτ hI
      (convexOn_of_isGConvexOn hI hf) (nonneg_of_isGConvexOn hf)
    have hrc0 : rightDeriv (τ ∘ g) 0 = -leftDeriv (τ ∘ f) 0 := by
      have hl : HasDerivWithinAt (τ ∘ f) (leftDeriv (τ ∘ f) 0) (Iio 0) (-0) := by
        simpa only [neg_zero] using
          hasLeftDerivAt_iff.1 (hasLeftDerivAt_comp_tau_of_mem_leftTrim hτ hI hf h0_lt)
      have hneg : HasDerivWithinAt (fun s : ℝ ↦ -s) (-1) (Ioi 0) 0 :=
        (hasDerivWithinAt_id 0 (Ioi 0)).neg
      have hmaps : MapsTo (fun s : ℝ ↦ -s) (Ioi 0) (Iio 0) :=
        fun s hs ↦ mem_Iio.2 (neg_lt_zero.2 (mem_Ioi.1 hs))
      have hc : HasDerivWithinAt (τ ∘ g) (-leftDeriv (τ ∘ f) 0) (Ioi 0) 0 :=
        (hl.comp 0 hneg hmaps).congr_deriv (by ring)
      exact (hasRightDerivAt_iff.2 hc).rightDeriv_eq
    simp only [Function.comp_apply, g, neg_zero, neg_neg] at hst ⊢
    change _ ≥ (-t) * rightDeriv (τ ∘ g) 0 + _ at hst
    rw [hrc0, neg_sq] at hst
    have h0_lr : leftDeriv (τ ∘ f) 0 ≤ rightDeriv (τ ∘ f) 0 :=
      leftDeriv_le_rightDeriv_of_mem_interiorInterval hI hconv_comp h0_int
    have hlin_le : t * rightDeriv (τ ∘ f) 0 ≤ (-t) * -leftDeriv (τ ∘ f) 0 := by nlinarith
    linarith
  · exact semitaylor_tran_of_pos hτ hI hf h0I ht ht_pos

/-- Remark on `lmm:semitaylor` (`sec_distfun.tex:458`): for $f(t) = |t|$ and $t > 0$,
\eqref{eq:semitaylor:median} holds with equality. -/
theorem semitaylor_median_abs_eq {t : ℝ} (ht : 0 < t) :
    |t| - |(0 : ℝ)| = t * rightDeriv abs 0 +
      (1 / 2 : ℝ) * t ^ 2 * (1 - max (rightDeriv abs 0 ^ 2) (leftDeriv abs t ^ 2)) /
        max |(0 : ℝ)| |t| := by
  have hr0 : rightDeriv abs 0 = 1 := by
    rw [rightDeriv_def]
    have hev : abs =ᶠ[𝓝[>] (0 : ℝ)] id :=
      eventually_nhdsWithin_of_forall fun u hu ↦ abs_of_pos (mem_Ioi.1 hu)
    exact ((hasDerivWithinAt_id 0 (Ioi 0)).congr_of_eventuallyEq hev (by simp)).derivWithin
      (uniqueDiffWithinAt_Ioi 0)
  have hlt : leftDeriv abs t = 1 := by
    rw [leftDeriv_def]
    have hev : abs =ᶠ[𝓝[<] t] id :=
      eventually_of_mem (Ioo_mem_nhdsLT ht) fun u hu ↦ abs_of_pos (mem_Ioo.1 hu).1
    exact ((hasDerivWithinAt_id t (Iio t)).congr_of_eventuallyEq hev (abs_of_pos ht)).derivWithin
      (uniqueDiffWithinAt_Iio t)
  rw [hr0, hlt, abs_of_pos ht]
  simp

/-- Remark on `lmm:semitaylor` (`sec_distfun.tex:458-463`): specialization of
\eqref{eq:semitaylor:tran} to $\tau(x) = x^\alpha$ ($\alpha \in [1, 2]$) and $f(t) = t$ on
$[0, \infty)$ gives $t^\alpha \ge \frac{\alpha(\alpha - 1)}{2} t^\alpha$ (with equality at
$\alpha = 2$ and vanishing second-order term at $\alpha = 1$). -/
theorem semitaylor_tran_rpow {α t : ℝ} (hα : α ∈ Icc (1 : ℝ) 2) (ht : 0 < t) :
    (1 / 2 : ℝ) * t ^ 2 * tauRightSecondDeriv (fun x : ℝ ↦ x ^ α) t =
        (α * (α - 1) / 2) * t ^ α ∧
      (α * (α - 1) / 2) * t ^ α ≤ t ^ α ∧
      (α = 2 → (α * (α - 1) / 2) * t ^ α = t ^ α) ∧
      (α = 1 → (α * (α - 1) / 2) * t ^ α = 0) := by
  have hτ_pos : 0 < α := zero_lt_one.trans_le hα.1
  have hderiv_ev : tauDeriv (fun x : ℝ ↦ x ^ α) =ᶠ[𝓝[>] t] fun x : ℝ ↦ α * x ^ (α - 1) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [tauDeriv_of_pos (ht.trans hx), Real.deriv_rpow_const]
  have hderiv_at : tauDeriv (fun x : ℝ ↦ x ^ α) t = α * t ^ (α - 1) := by
    rw [tauDeriv_of_pos ht, Real.deriv_rpow_const]
  have h2d_at : tauRightSecondDeriv (fun x : ℝ ↦ x ^ α) t = α * (α - 1) * t ^ (α - 2) := by
    have hd : HasDerivAt (fun x : ℝ ↦ α * x ^ (α - 1)) (α * ((α - 1) * t ^ (α - 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul α
    rw [tauRightSecondDeriv_def]
    have hwi := hd.hasDerivWithinAt.congr_of_eventuallyEq hderiv_ev hderiv_at
    rw [(hasRightDerivAt_iff.2 hwi).rightDeriv_eq]
    ring_nf
  have hpow : t ^ (2 : ℝ) * t ^ (α - 2) = t ^ α := by
    rw [← Real.rpow_add ht]; ring_nf
  have hLHS : (1 / 2 : ℝ) * t ^ 2 * tauRightSecondDeriv (fun x : ℝ ↦ x ^ α) t =
      (α * (α - 1) / 2) * t ^ α := by
    rw [h2d_at, ← Real.rpow_two t]
    calc (1 / 2 : ℝ) * t ^ (2 : ℝ) * (α * (α - 1) * t ^ (α - 2))
        = (α * (α - 1) / 2) * (t ^ (2 : ℝ) * t ^ (α - 2)) := by ring
      _ = (α * (α - 1) / 2) * t ^ α := by rw [hpow]
  have hcoeff : α * (α - 1) / 2 ≤ 1 := by
    have : α * (α - 1) ≤ 2 := by nlinarith [hα.1, hα.2]
    linarith
  refine ⟨hLHS, ?_, fun h2 ↦ by subst h2; ring, fun h1 ↦ by subst h1; ring⟩
  have htnn : 0 ≤ t ^ α := Real.rpow_nonneg ht.le α
  exact mul_le_of_le_one_left htnn hcoeff

end

end Papers.arxiv_2310_13668
