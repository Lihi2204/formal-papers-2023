module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton P Bueno, Aldo H S Medeiros, "On
   the limiting problems for two eigenvalue systems and variations", arXiv:2304.00315,
   https://arxiv.org/abs/2304.00315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2304_00315.Defs
public import Papers.arxiv_2304_00315.Morrey

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2304_00315.ViscosityOps

/-!
# Gâteaux Derivatives, Truncation Inequalities, and Zero-Gagliardo Vanishing

Variational differentiation and truncation infrastructure for the fractional $p$-Laplacian in
H. Bueno and A. H. S. Medeiros, *On the limiting problems for two eigenvalue systems and
variations* (`arXiv:2304.00315`), proved under standard Lean axioms.

## Main results

- Gâteaux derivatives of $|a + \tau b|^q$, $\int_\Omega |u + \tau \varphi|^q$, and
  $\frac{1}{p}[u + \tau \varphi]_{r,p}^p$ (`hasDerivAt_abs_rpow_at`, `hasDerivAt_abs_rpow`,
  `hasDerivAt_integral_abs_rpow`, `integrable_gagliardoDiffQuotient_pow`,
  `gagliardoReal_pow_eq_integral`, `integrable_fracPLapPairing`,
  `fracPLapPairing_self_eq_gagliardoReal_pow`, `hasDerivAt_gagliardoReal_pow`).
- Positive-part truncation and zero-Gagliardo vanishing (`memW0sp_posPart_sub`,
  `fracPLapPairing_posPart_sub_le`, `eq_zero_of_gagliardo_eq_zero`,
  `eq_zero_of_gagliardoReal_eq_zero`).
-/

namespace Papers.arxiv_2304_00315

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

public section

variable {N : ℕ} {Ω : Set (Rn N)}

/-! ### Section 1: Gâteaux Derivatives and Pairing Integrability -/

/-- Pointwise derivative of $\tau \mapsto |a + \tau b|^q$ at any $t \in \mathbb{R}$ for $q > 1$. -/
theorem hasDerivAt_abs_rpow_at {q : ℝ} (hq : 1 < q) (a b t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ |a + τ * b| ^ q) (q * signedPow q (a + t * b) * b) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ a + τ * b) b t := by
    simpa using (hasDerivAt_id t).mul_const b |>.const_add a
  rcases lt_trichotomy (a + t * b) 0 with hneg | hzero | hpos
  · have hev : (fun τ : ℝ ↦ |a + τ * b| ^ q) =ᶠ[𝓝 t] fun τ ↦ (-(a + τ * b)) ^ q := by
      filter_upwards [hlin.continuousAt.eventually (gt_mem_nhds hneg)] with τ hτ
      rw [abs_of_neg hτ]
    have hd : HasDerivAt (fun τ : ℝ ↦ (-(a + τ * b)) ^ q)
        (q * (-(a + t * b)) ^ (q - 1) * (-b)) t := by
      have h1 := hlin.neg.rpow_const (p := q) (Or.inl (neg_pos.mpr hneg).ne')
      refine h1.congr_deriv ?_; simp only [Pi.neg_apply]; ring
    refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
    have hs : signedPow q (a + t * b) = -(-(a + t * b)) ^ (q - 1) := by
      have h := signedPow_of_pos (p := q) (neg_pos.mpr hneg)
      rw [signedPow_neg] at h; linarith
    rw [hs]; ring
  · rw [hzero, signedPow_zero, mul_zero, zero_mul]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hq1 : 0 < q - 1 := by linarith
    have hnorm : Tendsto (fun s : ℝ ↦ |s| ^ (q - 1) * |b| ^ q) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ ↦ |s| ^ (q - 1)) (𝓝 0) (𝓝 0) := by
        simpa [abs_zero, Real.zero_rpow hq1.ne'] using
          (continuous_abs.rpow_const fun _ ↦ Or.inr hq1.le).tendsto (0 : ℝ)
      simpa using (h0.mono_left nhdsWithin_le_nhds).mul_const (|b| ^ q)
    refine squeeze_zero_norm' ?_ hnorm
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hval : a + (t + s) * b = s * b := by linear_combination hzero
    rw [hval, hzero, abs_zero, Real.zero_rpow (by linarith), sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    have hspos : 0 < |s| := abs_pos.mpr hs
    rw [← mul_assoc, show |s|⁻¹ * |s| ^ q = |s| ^ (q - 1) by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hspos]; congr 1; ring]
  · have hev : (fun τ : ℝ ↦ |a + τ * b| ^ q) =ᶠ[𝓝 t] fun τ ↦ (a + τ * b) ^ q := by
      filter_upwards [hlin.continuousAt.eventually (lt_mem_nhds hpos)] with τ hτ
      rw [abs_of_pos hτ]
    have hd : HasDerivAt (fun τ : ℝ ↦ (a + τ * b) ^ q) (q * (a + t * b) ^ (q - 1) * b) t := by
      have h1 := hlin.rpow_const (p := q) (Or.inl hpos.ne')
      refine h1.congr_deriv ?_; ring
    refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [signedPow_of_pos hpos]

/-- Pointwise Gâteaux derivative of $\tau \mapsto |a + \tau b|^q$ at $\tau = 0$ for $q > 1$. -/
theorem hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (a b : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ |a + τ * b| ^ q) (q * signedPow q a * b) 0 := by
  simpa using hasDerivAt_abs_rpow_at hq a b 0

private theorem abs_signedPow_add_mul_le {q : ℝ} (hq : 1 < q) {t : ℝ} (ht : |t| ≤ 1) (a b : ℝ) :
    |signedPow q (a + t * b) * b| ≤ (2 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  set m := max |a| |b|
  have hm : 0 ≤ m := le_max_of_le_left (abs_nonneg a)
  have h1 : |a + t * b| ≤ 2 * m := by
    calc |a + t * b| ≤ |a| + |t * b| := abs_add_le _ _
      _ = |a| + |t| * |b| := by rw [abs_mul]
      _ ≤ |a| + 1 * |b| := by gcongr
      _ ≤ 2 * m := by linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  have h2 : m ^ (q - 1) * m = m ^ q := by
    rcases eq_or_lt_of_le hm with hm0 | hmpos
    · rw [← hm0, Real.zero_rpow hq1.ne', zero_mul, Real.zero_rpow hq0.ne']
    · rw [← Real.rpow_add_one hmpos.ne', sub_add_cancel]
  have h3 : m ^ q ≤ |a| ^ q + |b| ^ q := by
    rcases le_total |a| |b| with hab | hba
    · rw [show m = |b| from max_eq_right hab]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg a) q)
    · rw [show m = |a| from max_eq_left hba]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg b) q)
  rw [abs_mul, abs_signedPow _ hq]
  calc |a + t * b| ^ (q - 1) * |b|
      ≤ (2 * m) ^ (q - 1) * m :=
        mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) h1 hq1.le) (le_max_right |a| |b|)
          (abs_nonneg b) (Real.rpow_nonneg (by positivity) _)
    _ = (2 : ℝ) ^ (q - 1) * (m ^ (q - 1) * m) := by rw [Real.mul_rpow zero_le_two hm]; ring
    _ = (2 : ℝ) ^ (q - 1) * m ^ q := by rw [h2]
    _ ≤ (2 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg zero_le_two _)

/-- Gâteaux derivative of $\tau \mapsto \int_\Omega |u + \tau \varphi|^q$ at $\tau = 0$ for
$q > 1$ and $u, \varphi \in C_0(\overline{\Omega})$ on bounded $\Omega$. -/
theorem hasDerivAt_integral_abs_rpow (hΩb : Bornology.IsBounded Ω) {q : ℝ} (hq : 1 < q)
    {u φ : Rn N → ℝ} (hu : MemC0 Ω u) (hφ : MemC0 Ω φ) :
    HasDerivAt (fun τ : ℝ ↦ ∫ x in Ω, |u x + τ * φ x| ^ q)
      (q * ∫ x in Ω, signedPow q (u x) * φ x) 0 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have huc : Continuous u := ((memC0_iff Ω u).mp hu).1
  have hφc : Continuous φ := ((memC0_iff Ω φ).mp hφ).1
  have hvol : volume Ω < ⊤ :=
    (measure_mono subset_closure).trans_lt hΩb.isCompact_closure.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvol]⟩
  obtain ⟨Mu, hMu⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn huc.continuousOn
  obtain ⟨Mφ, hMφ⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hφc.continuousOn
  let M : ℝ := max (max Mu Mφ) 0
  let bound : Rn N → ℝ := fun _ ↦ q * (2 : ℝ) ^ (q - 1) * (2 * M ^ q)
  have hF_meas : ∀ᶠ τ in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ |u x + τ * φ x| ^ q) (volume.restrict Ω) :=
    Eventually.of_forall fun τ ↦
      ((huc.add (continuous_const.mul hφc)).abs.rpow_const
        fun _ ↦ Or.inr hq0.le).aestronglyMeasurable
  have hF_int : Integrable (fun x ↦ |u x + (0 : ℝ) * φ x| ^ q) (volume.restrict Ω) := by
    have hcont : Continuous (fun x ↦ |u x + (0 : ℝ) * φ x| ^ q) :=
      (huc.add (continuous_const.mul hφc)).abs.rpow_const fun _ ↦ Or.inr hq0.le
    exact (hcont.continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure
  have hF'_meas : AEStronglyMeasurable (fun x ↦ q * signedPow q (u x + (0 : ℝ) * φ x) * φ x)
      (volume.restrict Ω) :=
    ((continuous_const.mul ((continuous_signedPow hq).comp
      (huc.add (continuous_const.mul hφc)))).mul hφc).aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict Ω) := integrable_const _
  have hae_cl : ∀ᵐ x ∂(volume.restrict Ω), x ∈ closure Ω := by
    rw [ae_iff]
    change (volume.restrict Ω) (closure Ω)ᶜ = 0
    rw [Measure.restrict_apply isClosed_closure.isOpen_compl.measurableSet]
    have hemp : (closure Ω)ᶜ ∩ Ω = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun hns hx ↦ hns (subset_closure hx)
    rw [hemp, measure_empty]
  have hdom : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ ball (0 : ℝ) 1,
      ‖q * signedPow q (u x + t * φ x) * φ x‖ ≤ bound x := by
    filter_upwards [hae_cl] with x hx t ht
    have ht1 : |t| ≤ 1 := by simpa [mem_ball, Real.dist_eq] using (mem_ball.mp ht).le
    have hux : |u x| ≤ M := by
      have h := hMu x hx
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hφx : |φ x| ≤ M := by
      have h := hMφ x hx
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos hq0]
    refine (mul_le_mul_of_nonneg_left (abs_signedPow_add_mul_le hq ht1 (u x) (φ x)) hq0.le).trans ?_
    dsimp [bound]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hq0.le
    have h1 := Real.rpow_le_rpow (abs_nonneg _) hux hq0.le
    have h2 := Real.rpow_le_rpow (abs_nonneg _) hφx hq0.le
    linarith
  have hderiv : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ |u x + τ * φ x| ^ q)
        (q * signedPow q (u x + t * φ x) * φ x) t :=
    Eventually.of_forall fun x t _ ↦ hasDerivAt_abs_rpow_at hq (u x) (φ x) t
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 one_pos)
    hF_meas hF_int hF'_meas hdom hbound_int hderiv).2
  refine hres.congr_deriv ?_
  simp only [zero_mul, add_zero, mul_assoc]
  rw [integral_const_mul]

/-- Integrability of the $p$-th power of the Gagliardo difference quotient for any continuous
function with finite Gagliardo seminorm. -/
theorem integrable_gagliardoDiffQuotient_pow {r p : ℝ} (hp : 0 < p) {w : Rn N → ℝ}
    (hwc : Continuous w) (hwg : gagliardo r p w ≠ ⊤) :
    Integrable (fun z : Rn N × Rn N ↦ |MeasureTheory.gagliardoDiffQuotient N r p w z| ^ p)
      (volume.prod volume) := by
  rw [gagliardo_apply, MeasureTheory.gagliardoSeminorm_apply, Measure.restrict_univ,
    eLpNorm'] at hwg
  have hlt : ∫⁻ z : Rn N × Rn N,
      ‖MeasureTheory.gagliardoDiffQuotient N r p w z‖ₑ ^ p ∂(volume.prod volume) < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    exact hwg (by rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)])
  have hq : Measurable (MeasureTheory.gagliardoDiffQuotient N r p w) := by
    rw [MeasureTheory.gagliardoDiffQuotient_def]
    exact ((hwc.comp continuous_fst).sub (hwc.comp continuous_snd)).measurable.div
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _)
  refine ⟨((continuous_abs.measurable.comp hq).pow_const p).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  exact lt_of_le_of_lt (lintegral_mono fun z ↦ by
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
      Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]) hlt

/-- Real-valued $p$-th power of the Gagliardo seminorm as a Bochner integral over
$\mathbb{R}^N \times \mathbb{R}^N$. -/
theorem gagliardoReal_pow_eq_integral {r p : ℝ} (hp : 0 < p) {w : Rn N → ℝ}
    (hwc : Continuous w) :
    gagliardoReal r p w ^ p =
      ∫ z : Rn N × Rn N,
        |w z.1 - w z.2| ^ p / ‖z.1 - z.2‖ ^ ((N : ℝ) + r * p) ∂(volume.prod volume) := by
  have hpow : gagliardoReal r p w ^ p = (gagliardo r p w ^ p).toReal := by
    rw [gagliardoReal_apply, ENNReal.toReal_rpow]
  rw [hpow, gagliardo_pow_eq_lintegral hp]
  have hmeas : AEStronglyMeasurable
      (fun z : Rn N × Rn N ↦ |w z.1 - w z.2| ^ p / ‖z.1 - z.2‖ ^ ((N : ℝ) + r * p))
      (volume.prod volume) :=
    (((((hwc.comp continuous_fst).sub (hwc.comp continuous_snd)).abs).measurable.pow_const p).div
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun z ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) hmeas]
  congr 1
  refine lintegral_congr fun ⟨x, y⟩ ↦ ?_
  dsimp only
  by_cases hxy : x = y
  · simp [hxy, ENNReal.zero_rpow_of_pos hp, Real.zero_rpow hp.ne']
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos _),
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
      ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]

/-- Integrability of the weak pairing integrand for any $u, \varphi \in W_0^{r,p}(\Omega)$
with $p > 1$. -/
theorem integrable_fracPLapPairing {r p : ℝ} (hp : 1 < p) {u φ : Rn N → ℝ}
    (hu : MemW0sp Ω r p u) (hφ : MemW0sp Ω r p φ) :
    Integrable
      (fun z : Rn N × Rn N ↦
        signedPow p (u z.1 - u z.2) * (φ z.1 - φ z.2) / ‖z.1 - z.2‖ ^ ((N : ℝ) + r * p))
      (volume.prod volume) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have huc : Continuous u := ((memC0_iff Ω u).mp ((memW0sp_iff Ω r p u).mp hu).1).1
  have hφc : Continuous φ := ((memC0_iff Ω φ).mp ((memW0sp_iff Ω r p φ).mp hφ).1).1
  have hmeas : AEStronglyMeasurable
      (fun z : Rn N × Rn N ↦
        signedPow p (u z.1 - u z.2) * (φ z.1 - φ z.2) / ‖z.1 - z.2‖ ^ ((N : ℝ) + r * p))
      (volume.prod volume) :=
    ((((continuous_signedPow hp).comp
      ((huc.comp continuous_fst).sub (huc.comp continuous_snd))).mul
      ((hφc.comp continuous_fst).sub (hφc.comp continuous_snd))).measurable.div
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _)).aestronglyMeasurable
  have hint_u := integrable_gagliardoDiffQuotient_pow hp0 huc ((memW0sp_iff Ω r p u).mp hu).2
  have hint_φ := integrable_gagliardoDiffQuotient_pow hp0 hφc ((memW0sp_iff Ω r p φ).mp hφ).2
  refine ((hint_u.add hint_φ).const_mul ((2 : ℝ) ^ (p - 1))).mono' hmeas
    (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
  dsimp only [Pi.add_apply]
  by_cases hxy : x = y
  · simp [hxy, MeasureTheory.gagliardoDiffQuotient_apply, Real.zero_rpow hp0.ne']
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hden : 0 < ‖x - y‖ ^ ((N : ℝ) + r * p) := Real.rpow_pos_of_pos hpos _
    have hpow_q : ∀ w : Rn N → ℝ,
        |MeasureTheory.gagliardoDiffQuotient N r p w (x, y)| ^ p =
          |w x - w y| ^ p / ‖x - y‖ ^ ((N : ℝ) + r * p) := fun w ↦ by
      rw [MeasureTheory.gagliardoDiffQuotient_apply, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hpos _),
        Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hpos.le _),
        ← Real.rpow_mul hpos.le, div_mul_cancel₀ _ hp0.ne']
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, hpow_q u, hpow_q φ, ← add_div,
      ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hden.le
    simpa using abs_signedPow_add_mul_le hp (by norm_num : |(0 : ℝ)| ≤ 1) (u x - u y) (φ x - φ y)

/-- Self-pairing identity $\langle (-\Delta_p)^r u, u \rangle = [u]_{r,p}^p$ for
$u \in W_0^{r,p}(\Omega)$ and $p > 1$. -/
theorem fracPLapPairing_self_eq_gagliardoReal_pow {r p : ℝ} (hp : 1 < p) {u : Rn N → ℝ}
    (hu : MemW0sp Ω r p u) :
    fracPLapPairing r p u u = gagliardoReal r p u ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have huc : Continuous u := ((memC0_iff Ω u).mp ((memW0sp_iff Ω r p u).mp hu).1).1
  rw [fracPLapPairing_def, gagliardoReal_pow_eq_integral hp0 huc]
  refine integral_congr_ae (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
  dsimp only
  congr 1
  by_cases h : u x - u y = 0
  · simp [h, Real.zero_rpow hp0.ne']
  · rw [signedPow_def, ite_eq_right_iff.mpr (fun heq ↦ (h heq).elim), mul_assoc,
      ← sq, ← sq_abs]
    have hpos : 0 < |u x - u y| := abs_pos.mpr h
    rw [← Real.rpow_natCast |u x - u y| 2, ← Real.rpow_add hpos]
    congr 1; push_cast; ring

/-- Gâteaux derivative of the Gagliardo energy
$\tau \mapsto \frac{1}{p}[u + \tau \varphi]_{r,p}^p$ at $\tau = 0$ for
$u, \varphi \in W_0^{r,p}(\Omega)$ and $p > 1$. -/
theorem hasDerivAt_gagliardoReal_pow {r p : ℝ} (hp : 1 < p) {u φ : Rn N → ℝ}
    (hu : MemW0sp Ω r p u) (hφ : MemW0sp Ω r p φ) :
    HasDerivAt (fun τ : ℝ ↦ (1 / p) * gagliardoReal r p (fun x ↦ u x + τ * φ x) ^ p)
      (fracPLapPairing r p u φ) 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have huc : Continuous u := ((memC0_iff Ω u).mp ((memW0sp_iff Ω r p u).mp hu).1).1
  have hφc : Continuous φ := ((memC0_iff Ω φ).mp ((memW0sp_iff Ω r p φ).mp hφ).1).1
  have hug : gagliardo r p u ≠ ⊤ := ((memW0sp_iff Ω r p u).mp hu).2
  have hφg : gagliardo r p φ ≠ ⊤ := ((memW0sp_iff Ω r p φ).mp hφ).2
  let F : ℝ → Rn N × Rn N → ℝ := fun τ z ↦
    (1 / p) * (|(u z.1 - u z.2) + τ * (φ z.1 - φ z.2)| ^ p / ‖z.1 - z.2‖ ^ ((N : ℝ) + r * p))
  let F' : ℝ → Rn N × Rn N → ℝ := fun τ z ↦
    signedPow p ((u z.1 - u z.2) + τ * (φ z.1 - φ z.2)) * (φ z.1 - φ z.2) /
      ‖z.1 - z.2‖ ^ ((N : ℝ) + r * p)
  have hFeq : (fun τ : ℝ ↦ (1 / p) * gagliardoReal r p (fun x ↦ u x + τ * φ x) ^ p) =
      fun τ ↦ ∫ z : Rn N × Rn N, F τ z ∂(volume.prod volume) := by
    ext τ
    have hlc : Continuous (fun x ↦ u x + τ * φ x) := huc.add (continuous_const.mul hφc)
    rw [gagliardoReal_pow_eq_integral hp0 hlc, ← integral_const_mul]
    congr 1; ext ⟨x, y⟩; dsimp [F]; congr 2; ring_nf
  rw [hFeq]
  have hint_u := integrable_gagliardoDiffQuotient_pow hp0 huc hug
  have hint_φ := integrable_gagliardoDiffQuotient_pow hp0 hφc hφg
  let bound : Rn N × Rn N → ℝ := fun z ↦
    (2 : ℝ) ^ (p - 1) * (|MeasureTheory.gagliardoDiffQuotient N r p u z| ^ p +
      |MeasureTheory.gagliardoDiffQuotient N r p φ z| ^ p)
  have hF_meas : ∀ᶠ τ in 𝓝 (0 : ℝ), AEStronglyMeasurable (F τ) (volume.prod volume) := by
    refine Eventually.of_forall fun τ ↦ ?_
    have hm_num : Measurable (fun z : Rn N × Rn N ↦
        |(u z.1 - u z.2) + τ * (φ z.1 - φ z.2)| ^ p) :=
      ((((huc.comp continuous_fst).sub (huc.comp continuous_snd)).add
        (continuous_const.mul ((hφc.comp continuous_fst).sub (hφc.comp continuous_snd)))
        ).abs.rpow_const fun _ ↦ Or.inr hp0.le).measurable
    have hm_den : Measurable (fun z : Rn N × Rn N ↦ ‖z.1 - z.2‖ ^ ((N : ℝ) + r * p)) :=
      (continuous_fst.sub continuous_snd).norm.measurable.pow_const _
    exact (measurable_const.mul (hm_num.div hm_den)).aestronglyMeasurable
  have hF_int : Integrable (F 0) (volume.prod volume) := by
    refine (hint_u.const_mul (1 / p)).congr ?_
    refine Eventually.of_forall fun ⟨x, y⟩ ↦ ?_
    dsimp [F]
    by_cases hxy : x = y
    · simp [hxy, MeasureTheory.gagliardoDiffQuotient_apply, Real.zero_rpow hp0.ne']
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      rw [zero_mul, add_zero, MeasureTheory.gagliardoDiffQuotient_apply, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hpos _),
        Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hpos.le _),
        ← Real.rpow_mul hpos.le, div_mul_cancel₀ _ hp0.ne']
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.prod volume) :=
    ((((continuous_signedPow hp).comp
      (((huc.comp continuous_fst).sub (huc.comp continuous_snd)).add
        (continuous_const.mul ((hφc.comp continuous_fst).sub (hφc.comp continuous_snd))))).mul
      ((hφc.comp continuous_fst).sub (hφc.comp continuous_snd))).measurable.div
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _)).aestronglyMeasurable
  have hdom : ∀ᵐ z ∂(volume.prod volume), ∀ t ∈ ball (0 : ℝ) 1, ‖F' t z‖ ≤ bound z :=
    Eventually.of_forall fun ⟨x, y⟩ t ht ↦ by
      have ht1 : |t| ≤ 1 := by simpa [mem_ball, Real.dist_eq] using (mem_ball.mp ht).le
      by_cases hxy : x = y
      · simp [F', bound, hxy, MeasureTheory.gagliardoDiffQuotient_apply, Real.zero_rpow hp0.ne']
      · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hden : 0 < ‖x - y‖ ^ ((N : ℝ) + r * p) := Real.rpow_pos_of_pos hpos _
        have hpow_q : ∀ w : Rn N → ℝ,
            |MeasureTheory.gagliardoDiffQuotient N r p w (x, y)| ^ p =
              |w x - w y| ^ p / ‖x - y‖ ^ ((N : ℝ) + r * p) := fun w ↦ by
          rw [MeasureTheory.gagliardoDiffQuotient_apply, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos hpos _),
            Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hpos.le _),
            ← Real.rpow_mul hpos.le, div_mul_cancel₀ _ hp0.ne']
        dsimp [F', bound]
        rw [abs_div, abs_of_pos hden, hpow_q u, hpow_q φ, ← add_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (abs_signedPow_add_mul_le hp ht1 (u x - u y) (φ x - φ y)) hden.le
  have hderiv : ∀ᵐ z ∂(volume.prod volume), ∀ t ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ F τ z) (F' t z) t :=
    Eventually.of_forall fun ⟨x, y⟩ t _ ↦ by
      have h1 := ((hasDerivAt_abs_rpow_at hp (u x - u y) (φ x - φ y) t).div_const
        (‖x - y‖ ^ ((N : ℝ) + r * p))).const_mul (1 / p)
      refine h1.congr_deriv ?_
      dsimp [F']; field_simp [hp0.ne']
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 one_pos)
    hF_meas hF_int hF'_meas hdom ((hint_u.add hint_φ).const_mul _) hderiv).2
  refine hres.congr_deriv ?_
  rw [fracPLapPairing_def]; congr 1; ext z; simp [F']

/-! ### Section 2: Positive-Part Truncation and Zero-Gagliardo Vanishing -/

/-- Positive-part truncation $w_+ = \max(u - c, 0)$ preserves membership in $W_0^{r,p}(\Omega)$
for $c \ge 0$ and $p > 0$. -/
theorem memW0sp_posPart_sub {r p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c) {u : Rn N → ℝ}
    (hu : MemW0sp Ω r p u) :
    MemW0sp Ω r p (fun x ↦ max (u x - c) 0) := by
  rw [memW0sp_iff, memC0_iff] at hu ⊢
  refine ⟨⟨(hu.1.1.sub continuous_const).max continuous_const, fun x hx ↦ ?_⟩, ?_⟩
  · rw [hu.1.2 x hx, zero_sub, max_eq_right (neg_nonpos.mpr hc)]
  · refine ne_top_of_le_ne_top hu.2 ?_
    rw [gagliardo_apply, gagliardo_apply, MeasureTheory.gagliardoSeminorm_apply,
      MeasureTheory.gagliardoSeminorm_apply, Measure.restrict_univ]
    refine eLpNorm'_mono_ae hp.le (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
    simp only [MeasureTheory.gagliardoDiffQuotient_apply, Real.norm_eq_abs, abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    rcases le_total (u x - c) 0 with hx | hx <;> rcases le_total (u y - c) 0 with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
      rw [abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy]; ring_nf; exact le_rfl

/-- Truncation inequality $\langle (-\Delta_p)^r w_+, w_+ \rangle \le
\langle (-\Delta_p)^r u, w_+ \rangle$ for $w_+ = \max(u - c, 0)$, $c \ge 0$, $p > 1$. -/
theorem fracPLapPairing_posPart_sub_le {r p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 ≤ c)
    {u : Rn N → ℝ} (hu : MemW0sp Ω r p u) :
    fracPLapPairing r p (fun x ↦ max (u x - c) 0) (fun x ↦ max (u x - c) 0) ≤
      fracPLapPairing r p u (fun x ↦ max (u x - c) 0) := by
  have hw : MemW0sp Ω r p (fun x ↦ max (u x - c) 0) :=
    memW0sp_posPart_sub (zero_lt_one.trans hp) hc hu
  rw [fracPLapPairing_def, fracPLapPairing_def]
  refine integral_mono (integrable_fracPLapPairing hp hw hw)
    (integrable_fracPLapPairing hp hu hw) fun ⟨x, y⟩ ↦ ?_
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  have hpt : ∀ a b : ℝ,
      signedPow p (max (a - c) 0 - max (b - c) 0) * (max (a - c) 0 - max (b - c) 0) ≤
        signedPow p (a - b) * (max (a - c) 0 - max (b - c) 0) := by
    intro a b
    have hge : ∀ a' b' : ℝ, b' ≤ a' →
        signedPow p (max (a' - c) 0 - max (b' - c) 0) * (max (a' - c) 0 - max (b' - c) 0) ≤
          signedPow p (a' - b') * (max (a' - c) 0 - max (b' - c) 0) := by
      intro a' b' hba
      have hdiff0 : 0 ≤ max (a' - c) 0 - max (b' - c) 0 :=
        sub_nonneg.mpr (max_le_max_right 0 (sub_le_sub_right hba c))
      have hle : max (a' - c) 0 - max (b' - c) 0 ≤ a' - b' := by
        rcases le_total (a' - c) 0 with ha' | ha' <;> rcases le_total (b' - c) 0 with hb' | hb'
        · rw [max_eq_right ha', max_eq_right hb', sub_self]; linarith
        · rw [max_eq_right ha', max_eq_left hb']; linarith
        · rw [max_eq_left ha', max_eq_right hb', sub_zero]; linarith
        · rw [max_eq_left ha', max_eq_left hb']; linarith
      exact mul_le_mul_of_nonneg_right (signedPow_mono hp hle) hdiff0
    rcases le_total b a with hba | hab
    · exact hge a b hba
    · have h := hge b a hab
      have h1 : signedPow p (max (b - c) 0 - max (a - c) 0) =
          -signedPow p (max (a - c) 0 - max (b - c) 0) := by
        rw [← signedPow_neg]; ring_nf
      have h2 : signedPow p (b - a) = -signedPow p (a - b) := by
        rw [← signedPow_neg]; ring_nf
      rw [h1, h2] at h; linarith
  exact hpt (u x) (u y)

/-- A continuous function vanishing outside bounded $\Omega \subset \mathbb{R}^N$ ($N \ge 1$)
with zero Gagliardo seminorm vanishes identically on $\mathbb{R}^N$. -/
theorem eq_zero_of_gagliardo_eq_zero [NeZero N] (hΩb : Bornology.IsBounded Ω) {r p : ℝ}
    (hp : 0 < p) {w : Rn N → ℝ} (hwc : Continuous w) (hw0 : ∀ x, x ∉ Ω → w x = 0)
    (hg : gagliardo r p w = 0) : ∀ x, w x = 0 := by
  intro x₀
  by_contra hne
  have hpos : 0 < |w x₀| := abs_pos.mpr hne
  obtain ⟨δ₀, hδ₀, hcont⟩ :=
    Metric.continuousAt_iff.mp hwc.continuousAt (|w x₀| / 2) (half_pos hpos)
  set δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : Rn N)
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let e : Rn N := EuclideanSpace.single ⟨0, hNpos⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let y₀ : Rn N := (max R ‖x₀‖ + 3) • e
  have hy₀_norm : ‖y₀‖ = max R ‖x₀‖ + 3 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hball_out : ∀ y ∈ ball y₀ 1, y ∉ Ω := fun y hy hyΩ ↦ by
    have h1 : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hyΩ
    have h2 : ‖y - y₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hy
    have h3 : ‖y₀‖ - ‖y‖ ≤ ‖y₀ - y‖ := norm_sub_norm_le y₀ y
    rw [norm_sub_rev, hy₀_norm] at h3; linarith [le_max_left R ‖x₀‖]
  let D : ℝ := ‖x₀ - y₀‖ + δ + 1
  have hD1 : 1 ≤ D := by dsimp [D]; linarith [norm_nonneg (x₀ - y₀)]
  let Mden : ℝ := max 1 (D ^ ((N : ℝ) + r * p))
  have hMden : 0 < Mden := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hpt : ∀ z ∈ ball x₀ δ ×ˢ ball y₀ 1,
      ENNReal.ofReal ((|w x₀| / 2) ^ p / Mden) ≤
        ‖w z.1 - w z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + r * p) := by
    intro ⟨a, b⟩ ⟨ha, hb⟩
    dsimp only
    have hwb : w b = 0 := hw0 b (hball_out b hb)
    have hwa_ge : |w x₀| / 2 ≤ |w a| := by
      have hc := hcont ((mem_ball.mp ha).trans_le (min_le_left _ _))
      rw [Real.dist_eq] at hc
      have htri : |w x₀| - |w a| ≤ |w a - w x₀| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      linarith
    have hab_ge1 : 1 ≤ ‖a - b‖ := by
      rw [mem_ball, dist_eq_norm] at ha hb
      have h1 : ‖y₀‖ - ‖x₀‖ ≤ ‖y₀ - x₀‖ := norm_sub_norm_le y₀ x₀
      have h2 : ‖y₀ - x₀‖ ≤ ‖a - x₀‖ + ‖a - b‖ + ‖b - y₀‖ := by
        calc ‖y₀ - x₀‖ = ‖(a - x₀) - (a - b) - (b - y₀)‖ := by abel_nf
          _ ≤ ‖(a - x₀) - (a - b)‖ + ‖b - y₀‖ := norm_sub_le _ _
          _ ≤ ‖a - x₀‖ + ‖a - b‖ + ‖b - y₀‖ := add_le_add_left (norm_sub_le _ _) _
      have hδ1 : δ ≤ 1 := min_le_right _ _
      rw [hy₀_norm] at h1; linarith [le_max_right R ‖x₀‖]
    have hab_pos : 0 < ‖a - b‖ := lt_of_lt_of_le one_pos hab_ge1
    have hab_le : ‖a - b‖ ≤ D := by
      rw [mem_ball, dist_eq_norm] at ha hb
      calc ‖a - b‖ = ‖(a - x₀) + (x₀ - y₀) - (b - y₀)‖ := by abel_nf
        _ ≤ ‖(a - x₀) + (x₀ - y₀)‖ + ‖b - y₀‖ := norm_sub_le _ _
        _ ≤ ‖a - x₀‖ + ‖x₀ - y₀‖ + ‖b - y₀‖ := add_le_add_left (norm_add_le _ _) _
        _ ≤ D := by dsimp [D]; linarith
    have hden_le : ‖a - b‖ ^ ((N : ℝ) + r * p) ≤ Mden := by
      rcases le_or_gt 0 ((N : ℝ) + r * p) with hexp | hexp
      · exact (Real.rpow_le_rpow hab_pos.le hab_le hexp).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos one_pos hab_ge1 hexp.le).trans
          (by rw [Real.one_rpow]; exact le_max_left _ _)
    rw [hwb, sub_zero, ENNReal.ofReal_div_of_pos hMden, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_pos hab_pos]
    exact ENNReal.div_le_div
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hwa_ge hp.le))
      (ENNReal.ofReal_le_ofReal hden_le)
  have hzero : ∫⁻ z : Rn N × Rn N,
      ‖w z.1 - w z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((N : ℝ) + r * p) ∂(volume.prod volume) = 0 := by
    rw [← gagliardo_pow_eq_lintegral hp, hg, ENNReal.zero_rpow_of_pos hp]
  have hpos_int : 0 < ENNReal.ofReal ((|w x₀| / 2) ^ p / Mden) *
      (volume (ball x₀ δ) * volume (ball y₀ 1)) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.mul_pos (measure_ball_pos volume x₀ hδ).ne'
        (measure_ball_pos volume y₀ one_pos).ne').ne'
  have hle : ENNReal.ofReal ((|w x₀| / 2) ^ p / Mden) *
      (volume (ball x₀ δ) * volume (ball y₀ 1)) ≤ 0 := by
    rw [← hzero, ← Measure.prod_prod, ← setLIntegral_const]
    exact (setLIntegral_mono' (measurableSet_ball.prod measurableSet_ball) hpt).trans
      (setLIntegral_le_lintegral _ _)
  exact not_lt_of_ge hle hpos_int

/-- Real-valued zero-Gagliardo vanishing lemma on $W_0^{r,p}(\Omega)$. -/
theorem eq_zero_of_gagliardoReal_eq_zero [NeZero N] (hΩb : Bornology.IsBounded Ω) {r p : ℝ}
    (hp : 0 < p) {w : Rn N → ℝ} (hw : MemW0sp Ω r p w)
    (hg : gagliardoReal r p w = 0) : ∀ x, w x = 0 := by
  rw [memW0sp_iff, memC0_iff] at hw
  have hg0 : gagliardo r p w = 0 := by
    rw [gagliardoReal_apply] at hg
    exact (ENNReal.toReal_eq_zero_iff _).mp hg |>.resolve_right hw.2
  exact eq_zero_of_gagliardo_eq_zero hΩb hp hw.1.1 hw.1.2 hg0

end

end Papers.arxiv_2304_00315
