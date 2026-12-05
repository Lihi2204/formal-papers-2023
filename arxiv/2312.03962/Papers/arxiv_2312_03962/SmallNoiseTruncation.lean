module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.SmallNoise

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Radial–Angular Cutoff Truncation for the Small-Noise Adjoint Expansion

Constructs the smooth radial and `AddCircle π` angular plateau cutoffs excising `{0, ∞}` and the
hyperbolic unstable angle `hopfUnstablePsi a b`, proves global `IsHopfSmooth 2` regularity and
compact support of the truncated adjoints `χ F₀` and `χ F₂`, and establishes the quantitative
pointwise remainder bounds (`K₁`, `K₂`, `K₃`, `\eqref{K123}`) outside the interior plateau `M₀`
(`arXiv:2312.03962`, Section 9).

## Main declarations
- `Papers.«arxiv-2312.03962».thmRadialBump`, `Papers.«arxiv-2312.03962».thmAngularBump`,
  `Papers.«arxiv-2312.03962».isHopfSmooth_thmCutoff_mul`,
  `Papers.«arxiv-2312.03962».hasCompactSupport_thmCutoff_mul`,
  `Papers.«arxiv-2312.03962».thmCutoff_eq_on_M0`,
  `Papers.«arxiv-2312.03962».hopfGen_K123_bounds`.

## Source correspondence
- `StocHopf_Bax.tex`, Section 9 (`\ref{sec sigma0 proof}`,
  `\eqref{K123}`).

## Formalization notes
None.
-/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2312_03962

/-! ### Part 1: Smooth radial/angular cutoffs and truncated two-order adjoint bounds -/

/-- Smooth radial plateau cutoff equal to `1` on `[s₁, s₂]` and supported in `[r₁, r₂]`. -/
def thmRadialBump (r₁ s₁ s₂ r₂ r : ℝ) : ℝ :=
  let a₁ := (2 * r₁ + s₁) / 3
  let b₁ := (r₁ + 2 * s₁) / 3
  let a₂ := (2 * s₂ + r₂) / 3
  let b₂ := (s₂ + 2 * r₂) / 3
  Real.smoothTransition ((r - a₁) / (b₁ - a₁)) * Real.smoothTransition ((b₂ - r) / (b₂ - a₂))

private lemma contDiff_thmRadialBump (r₁ s₁ s₂ r₂ : ℝ) :
    ContDiff ℝ ∞ (thmRadialBump r₁ s₁ s₂ r₂) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

private lemma thmRadialBump_bounds (r₁ s₁ s₂ r₂ r : ℝ) :
    0 ≤ thmRadialBump r₁ s₁ s₂ r₂ r ∧ thmRadialBump r₁ s₁ s₂ r₂ r ≤ 1 := by
  dsimp only [thmRadialBump]
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    by nlinarith [Real.smoothTransition.nonneg ((r - (2 * r₁ + s₁) / 3) /
        ((r₁ + 2 * s₁) / 3 - (2 * r₁ + s₁) / 3)),
      Real.smoothTransition.le_one ((r - (2 * r₁ + s₁) / 3) /
        ((r₁ + 2 * s₁) / 3 - (2 * r₁ + s₁) / 3)),
      Real.smoothTransition.nonneg (((s₂ + 2 * r₂) / 3 - r) /
        ((s₂ + 2 * r₂) / 3 - (2 * s₂ + r₂) / 3)),
      Real.smoothTransition.le_one (((s₂ + 2 * r₂) / 3 - r) /
        ((s₂ + 2 * r₂) / 3 - (2 * s₂ + r₂) / 3))]⟩

private lemma thmRadialBump_eventuallyEq_one {r₁ s₁ s₂ r₂ r : ℝ}
    (h1 : r₁ < s₁) (h2 : s₂ < r₂) (hr : r ∈ Set.Icc s₁ s₂) :
    thmRadialBump r₁ s₁ s₂ r₂ =ᶠ[𝓝 r] fun _ ↦ 1 := by
  have hd1 : 0 < (r₁ + 2 * s₁) / 3 - (2 * r₁ + s₁) / 3 := by linarith
  have hd2 : 0 < (s₂ + 2 * r₂) / 3 - (2 * s₂ + r₂) / 3 := by linarith
  filter_upwards [Ioi_mem_nhds (show (r₁ + 2 * s₁) / 3 < r by linarith [hr.1]),
    Iio_mem_nhds (show r < (2 * s₂ + r₂) / 3 by linarith [hr.2])]
    with x (hx1 : (r₁ + 2 * s₁) / 3 < x) (hx2 : x < (2 * s₂ + r₂) / 3)
  dsimp only [thmRadialBump]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hd1).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hd2).mpr (by linarith)), mul_one]

private lemma thmRadialBump_eventuallyEq_zero {r₁ s₁ s₂ r₂ r : ℝ}
    (h1 : r₁ < s₁) (h2 : s₂ < r₂) (hr : r ∉ Set.Ioo r₁ r₂) :
    thmRadialBump r₁ s₁ s₂ r₂ =ᶠ[𝓝 r] fun _ ↦ 0 := by
  have hlo_or : r ≤ r₁ ∨ r₂ ≤ r := by
    by_contra hnot; push Not at hnot; exact hr hnot
  have hd1 : 0 < (r₁ + 2 * s₁) / 3 - (2 * r₁ + s₁) / 3 := by linarith
  have hd2 : 0 < (s₂ + 2 * r₂) / 3 - (2 * s₂ + r₂) / 3 := by linarith
  rcases hlo_or with hlo | hhi
  · filter_upwards [Iio_mem_nhds (show r < (2 * r₁ + s₁) / 3 by linarith)]
      with x (hx : x < (2 * r₁ + s₁) / 3)
    dsimp only [thmRadialBump]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd1.le), zero_mul]
  · filter_upwards [Ioi_mem_nhds (show (s₂ + 2 * r₂) / 3 < r by linarith)]
      with x (hx : (s₂ + 2 * r₂) / 3 < x)
    dsimp only [thmRadialBump]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd2.le), mul_zero]

/-- Uniform first- and second-derivative bound for `thmRadialBump r₁ s₁ s₂ r₂`. -/
theorem exists_thmRadialBump_deriv_bound {r₁ s₁ s₂ r₂ : ℝ} (h1 : r₁ < s₁) (h2 : s₂ < r₂) :
    ∃ M ≥ 0, ∀ r : ℝ,
      |deriv (thmRadialBump r₁ s₁ s₂ r₂) r| ≤ M ∧
      |deriv (deriv (thmRadialBump r₁ s₁ s₂ r₂)) r| ≤ M := by
  let h := thmRadialBump r₁ s₁ s₂ r₂
  have hh_cd : ContDiff ℝ 2 h := (contDiff_thmRadialBump r₁ s₁ s₂ r₂).of_le (by simp)
  have hd1_cd : ContDiff ℝ 1 (deriv h) := ((contDiff_succ_iff_deriv (n := 1)).mp hh_cd).2.2
  have hd2_cont : Continuous (deriv (deriv h)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hd1_cd).2.2.continuous
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc r₁ r₂) hd1_cd.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc r₁ r₂) hd2_cont.continuousOn
  refine ⟨max (max M₁ M₂) 0, le_max_right _ _, fun r ↦ ?_⟩
  by_cases hr : r ∈ Set.Icc r₁ r₂
  · have hb1 : |deriv h r| ≤ M₁ := by simpa [Real.norm_eq_abs] using hM₁ r hr
    have hb2 : |deriv (deriv h) r| ≤ M₂ := by simpa [Real.norm_eq_abs] using hM₂ r hr
    exact ⟨hb1.trans ((le_max_left M₁ M₂).trans (le_max_left _ 0)),
      hb2.trans ((le_max_right M₁ M₂).trans (le_max_left _ 0))⟩
  · have hr_not : r ∉ Set.Ioo r₁ r₂ := fun hmem ↦ hr ⟨hmem.1.le, hmem.2.le⟩
    have hev0 := thmRadialBump_eventuallyEq_zero h1 h2 hr_not
    rw [hev0.deriv_eq, hev0.deriv.deriv_eq]
    simp only [deriv_const', deriv_const, abs_zero]
    exact ⟨le_max_right _ _, le_max_right _ _⟩

/-- Periodic real-line angular bump vanishing near `0 mod π` and equal to `1` past `δ₂`. -/
def thmAngularBump₀ (δ₁ δ₂ x : ℝ) : ℝ :=
  let t₁ := Real.sin δ₁ ^ 2
  let t₂ := Real.sin δ₂ ^ 2
  Real.smoothTransition ((Real.sin x ^ 2 - t₁) / (t₂ - t₁))

/-- Smooth angular cutoff on `AddCircle Real.pi` vanishing within `δ₁` of `0`. -/
def thmAngularBump (δ₁ δ₂ : ℝ) (ψ : AddCircle Real.pi) : ℝ :=
  let t₁ := Real.sin δ₁ ^ 2
  let t₂ := Real.sin δ₂ ^ 2
  Real.smoothTransition ((hopfWeightSq 1 0 ψ - t₁) / (t₂ - t₁))

private lemma thmAngularBump_mk (δ₁ δ₂ θ : ℝ) :
    thmAngularBump δ₁ δ₂ (θ : AddCircle Real.pi) = thmAngularBump₀ δ₁ δ₂ θ := by
  dsimp only [thmAngularBump, thmAngularBump₀]
  rw [hopfWeightSq_mk]; ring_nf

private lemma thmAngularBump_bounds (δ₁ δ₂ : ℝ) (ψ : AddCircle Real.pi) :
    0 ≤ thmAngularBump δ₁ δ₂ ψ ∧ thmAngularBump δ₁ δ₂ ψ ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma thmAngularBump₀_contDiff (δ₁ δ₂ : ℝ) :
    ContDiff ℝ ∞ (thmAngularBump₀ δ₁ δ₂) :=
  Real.smoothTransition.contDiff.comp
    (((Real.contDiff_sin.pow 2).sub contDiff_const).div_const _)

private lemma thmAngularBump₀_periodic (δ₁ δ₂ : ℝ) :
    Function.Periodic (thmAngularBump₀ δ₁ δ₂) Real.pi := fun x ↦ by
  dsimp only [thmAngularBump₀]; rw [Real.sin_add_pi, neg_sq]

/-- Uniform first- and second-derivative bound for `thmAngularBump₀ δ₁ δ₂`. -/
theorem exists_thmAngularBump₀_deriv_bound (δ₁ δ₂ : ℝ) :
    ∃ M ≥ 0, ∀ x : ℝ,
      |deriv (thmAngularBump₀ δ₁ δ₂) x| ≤ M ∧
      |deriv (deriv (thmAngularBump₀ δ₁ δ₂)) x| ≤ M := by
  let j₀ := thmAngularBump₀ δ₁ δ₂
  have hj_cd : ContDiff ℝ 2 j₀ := (thmAngularBump₀_contDiff δ₁ δ₂).of_le (by simp)
  have hd1_cd : ContDiff ℝ 1 (deriv j₀) := ((contDiff_succ_iff_deriv (n := 1)).mp hj_cd).2.2
  have hd2_cont : Continuous (deriv (deriv j₀)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hd1_cd).2.2.continuous
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 Real.pi) hd1_cd.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 Real.pi) hd2_cont.continuousOn
  refine ⟨max (max M₁ M₂) 0, le_max_right _ _, fun x ↦ ?_⟩
  let m : ℤ := ⌊x / Real.pi⌋
  let θ : ℝ := x - m * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := by
    have hm1 := mul_le_mul_of_nonneg_right (Int.floor_le (x / Real.pi)) hpi.le
    have hm2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x / Real.pi)) hpi
    rw [div_mul_cancel₀ x hpi.ne'] at hm1 hm2
    exact ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩
  have hx_eq : x = θ + m * Real.pi := by dsimp only [θ]; ring
  have hper_m : (fun y : ℝ ↦ j₀ (y + m * Real.pi)) = j₀ :=
    funext fun y ↦ (thmAngularBump₀_periodic δ₁ δ₂).int_mul m y
  have hd1_per : (fun y : ℝ ↦ deriv j₀ (y + m * Real.pi)) = deriv j₀ := by
    ext y
    have hc := deriv_comp_add_const j₀ (m * Real.pi) y
    simpa only [hper_m] using hc.symm
  have hd1_eq : deriv j₀ x = deriv j₀ θ := by
    rw [hx_eq]; exact congr_fun hd1_per θ
  have hd2_eq : deriv (deriv j₀) x = deriv (deriv j₀) θ := by
    rw [hx_eq]
    have hc := deriv_comp_add_const (deriv j₀) (m * Real.pi) θ
    simpa only [hd1_per] using hc.symm
  have hb1 : |deriv j₀ x| ≤ M₁ := by
    rw [hd1_eq]; simpa [Real.norm_eq_abs] using hM₁ θ hθ_mem
  have hb2 : |deriv (deriv j₀) x| ≤ M₂ := by
    rw [hd2_eq]; simpa [Real.norm_eq_abs] using hM₂ θ hθ_mem
  exact ⟨hb1.trans ((le_max_left M₁ M₂).trans (le_max_left _ 0)),
    hb2.trans ((le_max_right M₁ M₂).trans (le_max_left _ 0))⟩

private lemma hopfWeightSq_one_zero_eq_sin_dist_sq (ψ : AddCircle Real.pi) :
    hopfWeightSq 1 0 ψ = Real.sin (dist ψ 0) ^ 2 := by
  rw [hopfWeightSq_eq_mul_sin_dist_sq zero_lt_one 0 ψ, hopfUnstablePsi_zero_right 1]; ring

private lemma thmAngularBump_eventuallyEq_zero {δ₁ δ₂ : ℝ} (h0 : 0 < δ₁) (h12 : δ₁ < δ₂)
    (hhi : δ₂ < Real.pi / 2) (ψ₀ ψ : AddCircle Real.pi) (hdist : dist ψ ψ₀ < δ₁) :
    (fun α : AddCircle Real.pi ↦ thmAngularBump δ₁ δ₂ (α - ψ₀)) =ᶠ[𝓝 ψ] fun _ ↦ 0 := by
  have hsin_lt : Real.sin δ₁ < Real.sin δ₂ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hhi.le h12
  have hsin_pos : 0 < Real.sin δ₁ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have ht_pos : 0 < Real.sin δ₂ ^ 2 - Real.sin δ₁ ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hsin_lt hsin_pos.le (by norm_num))
  filter_upwards [(isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds hdist]
    with α (hα : dist α ψ₀ < δ₁)
  have hα_sin : Real.sin (dist (α - ψ₀) 0) ≤ Real.sin δ₁ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [dist_nonneg (x := α - ψ₀) (y := 0)])
      (by linarith) (by simpa [dist_eq_norm] using hα.le)
  have hα_nn : 0 ≤ Real.sin (dist (α - ψ₀) 0) :=
    Real.sin_nonneg_of_nonneg_of_le_pi dist_nonneg
      (by simpa [dist_eq_norm] using hα.le.trans (by linarith))
  have hsq_le : hopfWeightSq 1 0 (α - ψ₀) ≤ Real.sin δ₁ ^ 2 := by
    rw [hopfWeightSq_one_zero_eq_sin_dist_sq]
    exact pow_le_pow_left₀ hα_nn hα_sin 2
  dsimp only [thmAngularBump]
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le)

private lemma thmAngularBump_eventuallyEq_one {δ₁ δ₂ δ : ℝ} (h0 : 0 < δ₁) (h12 : δ₁ < δ₂)
    (h2δ : δ₂ < δ) (hhi : δ < Real.pi / 2) (ψ₀ ψ : AddCircle Real.pi) (hdist : δ ≤ dist ψ ψ₀) :
    (fun α : AddCircle Real.pi ↦ thmAngularBump δ₁ δ₂ (α - ψ₀)) =ᶠ[𝓝 ψ] fun _ ↦ 1 := by
  have hsin_lt : Real.sin δ₁ < Real.sin δ₂ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h12
  have hsin_pos : 0 < Real.sin δ₁ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have ht_pos : 0 < Real.sin δ₂ ^ 2 - Real.sin δ₁ ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hsin_lt hsin_pos.le (by norm_num))
  have hsin2_nn : 0 ≤ Real.sin δ₂ := (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
  filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
    (lt_of_lt_of_le h2δ hdist)] with α (hα : δ₂ < dist α ψ₀)
  have hα_pi2 : dist (α - ψ₀) 0 ≤ Real.pi / 2 := by
    rw [dist_zero_right]
    exact (AddCircle.norm_le_half_period Real.pi Real.pi_pos.ne').trans_eq
      (by rw [abs_of_pos Real.pi_pos])
  have hα_sin : Real.sin δ₂ ≤ Real.sin (dist (α - ψ₀) 0) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hα_pi2
      (by simpa [dist_eq_norm] using hα.le)
  have hsq_ge : Real.sin δ₂ ^ 2 ≤ hopfWeightSq 1 0 (α - ψ₀) := by
    rw [hopfWeightSq_one_zero_eq_sin_dist_sq]
    exact pow_le_pow_left₀ hsin2_nn hα_sin 2
  dsimp only [thmAngularBump]
  exact Real.smoothTransition.one_of_one_le ((one_le_div ht_pos).mpr (by linarith))

private lemma partials_zero_of_eventuallyEq_zero
    {G : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} {p : Set.Ioi (0 : ℝ) × AddCircle Real.pi}
    (hG : G =ᶠ[𝓝 p] fun _ ↦ 0) :
    partialR G p = 0 ∧ partialRR G p = 0 ∧ partialPsi G p = 0 ∧ partialPsiPsi G p = 0 := by
  obtain ⟨U, hU_sub, hU_open, hpU⟩ := mem_nhds_iff.mp hG
  have h0 : ∀ q ∈ U, G q = 0 := fun q hq ↦ hU_sub hq
  have hr_slice : ∀ q ∈ U, (fun r : ℝ ↦ if hr : 0 < r then G (⟨r, hr⟩, q.2) else 0) =ᶠ[𝓝 q.1.1]
      fun _ ↦ 0 := fun q hq ↦ by
    have hcont : Continuous (fun r : Set.Ioi (0 : ℝ) ↦ (r, q.2)) :=
      continuous_id.prodMk continuous_const
    have hmem := (hU_open.preimage hcont).mem_nhds hq
    rw [nhds_subtype_eq_comap] at hmem
    obtain ⟨V, hV_nhds, hV_sub⟩ := hmem
    filter_upwards [Filter.inter_mem (isOpen_Ioi.mem_nhds q.1.2) hV_nhds] with r ⟨hr0, hrV⟩
    have hr : 0 < r := hr0
    rw [dite_eq_left_of_eq_true (eq_true hr)]
    exact h0 _ (hV_sub hrV)
  have hr1_all : ∀ q ∈ U, partialR G q = 0 := fun q hq ↦ by
    rw [partialR_def, (hr_slice q hq).deriv_eq, deriv_const]
  have hr2 : partialRR G p = 0 := by
    rw [partialRR_def]
    have hcont : Continuous (fun r : Set.Ioi (0 : ℝ) ↦ (r, p.2)) :=
      continuous_id.prodMk continuous_const
    have hmem := (hU_open.preimage hcont).mem_nhds hpU
    rw [nhds_subtype_eq_comap] at hmem
    obtain ⟨V, hV_nhds, hV_sub⟩ := hmem
    have hev : (fun r : ℝ ↦ if hr : 0 < r then partialR G (⟨r, hr⟩, p.2) else 0) =ᶠ[𝓝 p.1.1]
        fun _ ↦ 0 := by
      filter_upwards [Filter.inter_mem (isOpen_Ioi.mem_nhds p.1.2) hV_nhds] with r ⟨hr0, hrV⟩
      have hr : 0 < r := hr0
      rw [dite_eq_left_of_eq_true (eq_true hr)]
      exact hr1_all _ (hV_sub hrV)
    rw [hev.deriv_eq, deriv_const]
  have hp_slice : ∀ q ∈ U, (fun t : ℝ ↦ G (q.1, q.2 + (t : AddCircle Real.pi))) =ᶠ[𝓝 0]
      fun _ ↦ 0 := fun q hq ↦ by
    have hcont : Continuous (fun t : ℝ ↦ (q.1, q.2 + (t : AddCircle Real.pi))) :=
      continuous_const.prodMk (continuous_const.add QuotientAddGroup.continuous_mk)
    filter_upwards [(hU_open.preimage hcont).mem_nhds (by simpa using hq)] with t ht
    exact h0 _ ht
  have hp1_all : ∀ q ∈ U, partialPsi G q = 0 := fun q hq ↦ by
    rw [partialPsi_def, (hp_slice q hq).deriv_eq, deriv_const]
  have hp2 : partialPsiPsi G p = 0 := by
    rw [partialPsiPsi_def]
    have hcont : Continuous (fun t : ℝ ↦ (p.1, p.2 + (t : AddCircle Real.pi))) :=
      continuous_const.prodMk (continuous_const.add QuotientAddGroup.continuous_mk)
    have hev : (fun t : ℝ ↦ partialPsi G (p.1, p.2 + (t : AddCircle Real.pi))) =ᶠ[𝓝 0]
        fun _ ↦ 0 := by
      filter_upwards [(hU_open.preimage hcont).mem_nhds (by simpa using hpU)] with t ht
      exact hp1_all _ ht
    rw [hev.deriv_eq, deriv_const]
  exact ⟨hr1_all p hpU, hr2, hp1_all p hpU, hp2⟩

private lemma partials_eq_of_eventuallyEq
    {G F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ} {p : Set.Ioi (0 : ℝ) × AddCircle Real.pi}
    (hGF : G =ᶠ[𝓝 p] F) :
    partialR G p = partialR F p ∧ partialRR G p = partialRR F p ∧
    partialPsi G p = partialPsi F p ∧ partialPsiPsi G p = partialPsiPsi F p := by
  obtain ⟨U, hU_sub, hU_open, hpU⟩ := mem_nhds_iff.mp hGF
  have heq : ∀ q ∈ U, G q = F q := fun q hq ↦ hU_sub hq
  have hr_slice : ∀ q ∈ U,
      (fun r : ℝ ↦ if hr : 0 < r then G (⟨r, hr⟩, q.2) else 0) =ᶠ[𝓝 q.1.1]
        fun r : ℝ ↦ if hr : 0 < r then F (⟨r, hr⟩, q.2) else 0 := fun q hq ↦ by
    have hcont : Continuous (fun r : Set.Ioi (0 : ℝ) ↦ (r, q.2)) :=
      continuous_id.prodMk continuous_const
    have hmem := (hU_open.preimage hcont).mem_nhds hq
    rw [nhds_subtype_eq_comap] at hmem
    obtain ⟨V, hV_nhds, hV_sub⟩ := hmem
    filter_upwards [Filter.inter_mem (isOpen_Ioi.mem_nhds q.1.2) hV_nhds] with r ⟨hr0, hrV⟩
    have hr : 0 < r := hr0
    rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hr)]
    exact heq _ (hV_sub hrV)
  have hr1_all : ∀ q ∈ U, partialR G q = partialR F q := fun q hq ↦ by
    rw [partialR_def, partialR_def, (hr_slice q hq).deriv_eq]
  have hr2 : partialRR G p = partialRR F p := by
    rw [partialRR_def, partialRR_def]
    have hcont : Continuous (fun r : Set.Ioi (0 : ℝ) ↦ (r, p.2)) :=
      continuous_id.prodMk continuous_const
    have hmem := (hU_open.preimage hcont).mem_nhds hpU
    rw [nhds_subtype_eq_comap] at hmem
    obtain ⟨V, hV_nhds, hV_sub⟩ := hmem
    have hev : (fun r : ℝ ↦ if hr : 0 < r then partialR G (⟨r, hr⟩, p.2) else 0) =ᶠ[𝓝 p.1.1]
        fun r : ℝ ↦ if hr : 0 < r then partialR F (⟨r, hr⟩, p.2) else 0 := by
      filter_upwards [Filter.inter_mem (isOpen_Ioi.mem_nhds p.1.2) hV_nhds] with r ⟨hr0, hrV⟩
      have hr : 0 < r := hr0
      rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hr)]
      exact hr1_all _ (hV_sub hrV)
    exact hev.deriv_eq
  have hp_slice : ∀ q ∈ U,
      (fun t : ℝ ↦ G (q.1, q.2 + (t : AddCircle Real.pi))) =ᶠ[𝓝 0]
        fun t : ℝ ↦ F (q.1, q.2 + (t : AddCircle Real.pi)) := fun q hq ↦ by
    have hcont : Continuous (fun t : ℝ ↦ (q.1, q.2 + (t : AddCircle Real.pi))) :=
      continuous_const.prodMk (continuous_const.add QuotientAddGroup.continuous_mk)
    filter_upwards [(hU_open.preimage hcont).mem_nhds (by simpa using hq)] with t ht
    exact heq _ ht
  have hp1_all : ∀ q ∈ U, partialPsi G q = partialPsi F q := fun q hq ↦ by
    rw [partialPsi_def, partialPsi_def, (hp_slice q hq).deriv_eq]
  have hp2 : partialPsiPsi G p = partialPsiPsi F p := by
    rw [partialPsiPsi_def, partialPsiPsi_def]
    have hcont : Continuous (fun t : ℝ ↦ (p.1, p.2 + (t : AddCircle Real.pi))) :=
      continuous_const.prodMk (continuous_const.add QuotientAddGroup.continuous_mk)
    have hev : (fun t : ℝ ↦ partialPsi G (p.1, p.2 + (t : AddCircle Real.pi))) =ᶠ[𝓝 0]
        fun t : ℝ ↦ partialPsi F (p.1, p.2 + (t : AddCircle Real.pi)) := by
      filter_upwards [(hU_open.preimage hcont).mem_nhds (by simpa using hpU)] with t ht
      exact hp1_all _ ht
    exact hev.deriv_eq
  exact ⟨hr1_all p hpU, hr2, hp1_all p hpU, hp2⟩

private lemma deriv_mul_bounds_of_contDiffAt {g₁ g₂ : ℝ → ℝ} {x M₁ K : ℝ}
    (hg₁ : ContDiffAt ℝ 2 g₁ x) (hg₂ : ContDiffAt ℝ 2 g₂ x)
    (hb₁ : |g₁ x| ≤ 1 ∧ |deriv g₁ x| ≤ M₁ ∧ |deriv (deriv g₁) x| ≤ M₁)
    (hb₂ : |g₂ x| ≤ K ∧ |deriv g₂ x| ≤ K ∧ |deriv (deriv g₂) x| ≤ K)
    (hM₁ : 0 ≤ M₁) :
    |deriv (fun y ↦ g₁ y * g₂ y) x| ≤ (M₁ + 1) * K ∧
    |deriv (deriv (fun y ↦ g₁ y * g₂ y)) x| ≤ (3 * M₁ + 1) * K := by
  have hd1 : DifferentiableAt ℝ g₁ x := hg₁.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ g₂ x := hg₂.differentiableAt (by norm_num)
  have hdd1 : DifferentiableAt ℝ (deriv g₁) x :=
    (hg₁.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdd2 : DifferentiableAt ℝ (deriv g₂) x :=
    (hg₂.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hprod1 : deriv (fun y ↦ g₁ y * g₂ y) x = deriv g₁ x * g₂ x + g₁ x * deriv g₂ x :=
    deriv_fun_mul hd1 hd2
  have hev : deriv (fun y ↦ g₁ y * g₂ y) =ᶠ[𝓝 x] fun y ↦ deriv g₁ y * g₂ y + g₁ y * deriv g₂ y := by
    filter_upwards [(hg₁.eventually (by decide)).and (hg₂.eventually (by decide))] with y ⟨hy1, hy2⟩
    exact deriv_fun_mul (hy1.differentiableAt (by norm_num)) (hy2.differentiableAt (by norm_num))
  have hprod2 : deriv (deriv (fun y ↦ g₁ y * g₂ y)) x =
      deriv (deriv g₁) x * g₂ x + 2 * deriv g₁ x * deriv g₂ x + g₁ x * deriv (deriv g₂) x := by
    rw [hev.deriv_eq,
      deriv_fun_add (f := fun y ↦ deriv g₁ y * g₂ y) (g := fun y ↦ g₁ y * deriv g₂ y)
        (hdd1.mul hd2) (hd1.mul hdd2),
      deriv_fun_mul hdd1 hd2, deriv_fun_mul hd1 hdd2]
    ring
  refine ⟨?_, ?_⟩
  · rw [hprod1]
    calc |deriv g₁ x * g₂ x + g₁ x * deriv g₂ x|
      _ ≤ |deriv g₁ x * g₂ x| + |g₁ x * deriv g₂ x| := abs_add_le _ _
      _ = |deriv g₁ x| * |g₂ x| + |g₁ x| * |deriv g₂ x| := by rw [abs_mul, abs_mul]
      _ ≤ M₁ * K + 1 * K := add_le_add
          (mul_le_mul hb₁.2.1 hb₂.1 (abs_nonneg _) hM₁)
          (mul_le_mul hb₁.1 hb₂.2.1 (abs_nonneg _) zero_le_one)
      _ = (M₁ + 1) * K := by ring
  · rw [hprod2]
    calc |deriv (deriv g₁) x * g₂ x + 2 * deriv g₁ x * deriv g₂ x + g₁ x * deriv (deriv g₂) x|
      _ ≤ |deriv (deriv g₁) x * g₂ x + 2 * deriv g₁ x * deriv g₂ x| +
          |g₁ x * deriv (deriv g₂) x| := abs_add_le _ _
      _ ≤ (|deriv (deriv g₁) x * g₂ x| + |2 * deriv g₁ x * deriv g₂ x|) +
          |g₁ x * deriv (deriv g₂) x| := add_le_add (abs_add_le _ _) le_rfl
      _ = |deriv (deriv g₁) x| * |g₂ x| + 2 * |deriv g₁ x| * |deriv g₂ x| +
          |g₁ x| * |deriv (deriv g₂) x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ M₁ * K + 2 * M₁ * K + 1 * K :=
          add_le_add (add_le_add (mul_le_mul hb₁.2.2 hb₂.1 (abs_nonneg _) hM₁)
            (mul_le_mul (mul_le_mul_of_nonneg_left hb₁.2.1 zero_le_two) hb₂.2.1
              (abs_nonneg _) (by positivity)))
            (mul_le_mul hb₁.1 hb₂.2.2 (abs_nonneg _) zero_le_one)
      _ = (3 * M₁ + 1) * K := by ring

/-- Continuity and compact support of `hopfGen0 μ a b F` for compactly supported `C²` `F`. -/
theorem continuous_and_hasCompactSupport_hopfGen0 {μ a b : ℝ}
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hF : IsHopfSmooth 2 F) (hsupp : HasCompactSupport F) :
    Continuous (hopfGen0 μ a b F) ∧ HasCompactSupport (hopfGen0 μ a b F) := by
  have hr : Continuous (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hcont : Continuous (hopfGen0 μ a b F) :=
    (((continuous_const.mul hr).sub (continuous_const.mul (hr.pow 3))).mul
      (hF.partialR (m := 1) (by norm_num)).continuous).add
      ((continuous_hopfPsiDrift a b).mul (hF.partialPsi (m := 1) (by norm_num)).continuous)
  refine ⟨hcont, HasCompactSupport.of_support_subset_isCompact hsupp fun p hp ↦ ?_⟩
  by_contra hnot
  apply Function.mem_support.mp hp
  have hev0 : F =ᶠ[𝓝 p] fun _ ↦ 0 := by
    filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hnot] with q hq
    exact image_eq_zero_of_notMem_tsupport hq
  obtain ⟨hr1, _, hp1, _⟩ := partials_zero_of_eventuallyEq_zero hev0
  rw [hopfGen0_apply, hr1, hp1]; ring

/-- Continuity and compact support of `hopfGen2 F` for compactly supported `C²` `F`. -/
theorem continuous_and_hasCompactSupport_hopfGen2
    {F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hF : IsHopfSmooth 2 F) (hsupp : HasCompactSupport F) :
    Continuous (hopfGen2 F) ∧ HasCompactSupport (hopfGen2 F) := by
  have hr : Continuous (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hr_ne : ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi, 2 * p.1.1 ≠ 0 :=
    fun p ↦ mul_ne_zero two_ne_zero p.1.2.ne'
  have hr2_ne : ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi, 2 * p.1.1 ^ 2 ≠ 0 :=
    fun p ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 p.1.2.ne')
  have hcont : Continuous (hopfGen2 F) :=
    (((continuous_const.div (continuous_const.mul hr) hr_ne).mul
      (hF.partialR (m := 1) (by norm_num)).continuous).add
      (continuous_const.mul (hF.partialRR (m := 0) (by norm_num)).continuous)).add
      ((continuous_const.div (continuous_const.mul (hr.pow 2)) hr2_ne).mul
        (hF.partialPsiPsi (m := 0) (by norm_num)).continuous)
  refine ⟨hcont, HasCompactSupport.of_support_subset_isCompact hsupp fun p hp ↦ ?_⟩
  by_contra hnot
  apply Function.mem_support.mp hp
  have hev0 : F =ᶠ[𝓝 p] fun _ ↦ 0 := by
    filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hnot] with q hq
    exact image_eq_zero_of_notMem_tsupport hq
  obtain ⟨hr1, hr2, _, hp2⟩ := partials_zero_of_eventuallyEq_zero hev0
  rw [hopfGen2_apply, hr1, hr2, hp2]; ring

/-- Decomposition of `hopfGenerator μ a b σ (F₀ + σ² F₂)` into `σ⁰`, `σ²`, and `σ⁴` terms. -/
theorem hopfGenerator_add_const_mul {μ a b σ : ℝ}
    {F₀ F₂ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ}
    (hF₀ : IsHopfSmooth 2 F₀) (hF₂ : IsHopfSmooth 2 F₂) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    hopfGenerator μ a b σ (fun q ↦ F₀ q + σ ^ 2 * F₂ q) p =
      hopfGen0 μ a b F₀ p + σ ^ 2 * (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p) +
        σ ^ 4 * hopfGen2 F₂ p := by
  obtain ⟨r, ψ⟩ := p
  induction ψ using Quotient.inductionOn' with | h θ =>
  let p₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (r, (θ : AddCircle Real.pi))
  have hcd₀ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦
      if hr : 0 < q.1 then F₀ (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0) (r.1, θ) :=
    (isHopfSmooth_iff 2 F₀).mp hF₀ |>.contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨r.2, trivial⟩)
  have hcd₂ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦
      if hr : 0 < q.1 then F₂ (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0) (r.1, θ) :=
    (isHopfSmooth_iff 2 F₂).mp hF₂ |>.contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨r.2, trivial⟩)
  let fr₀ : ℝ → ℝ := fun s ↦ if hs : 0 < s then F₀ (⟨s, hs⟩, p₀.2) else 0
  let fr₂ : ℝ → ℝ := fun s ↦ if hs : 0 < s then F₂ (⟨s, hs⟩, p₀.2) else 0
  have hfr₀ : ContDiffAt ℝ 2 fr₀ r.1 :=
    hcd₀.comp r.1 (contDiff_id.prodMk contDiff_const).contDiffAt
  have hfr₂ : ContDiffAt ℝ 2 fr₂ r.1 :=
    hcd₂.comp r.1 (contDiff_id.prodMk contDiff_const).contDiffAt
  have hr_slice :
      (fun s ↦ if hs : 0 < s then F₀ (⟨s, hs⟩, p₀.2) + σ ^ 2 * F₂ (⟨s, hs⟩, p₀.2) else 0) =
      fun s ↦ fr₀ s + σ ^ 2 * fr₂ s := by
    ext s; dsimp only [fr₀, fr₂]; split_ifs <;> ring
  have hR1 : partialR (fun q ↦ F₀ q + σ ^ 2 * F₂ q) p₀ =
      partialR F₀ p₀ + σ ^ 2 * partialR F₂ p₀ := by
    rw [partialR_def, partialR_def, partialR_def, hr_slice,
      deriv_fun_add (hfr₀.differentiableAt (by norm_num))
        ((hfr₂.differentiableAt (by norm_num)).const_mul _),
      deriv_const_mul_field]
  have hR2 : partialRR (fun q ↦ F₀ q + σ ^ 2 * F₂ q) p₀ =
      partialRR F₀ p₀ + σ ^ 2 * partialRR F₂ p₀ := by
    rw [partialRR_eq_deriv_deriv, partialRR_eq_deriv_deriv, partialRR_eq_deriv_deriv, hr_slice]
    have hev : deriv (fun s ↦ fr₀ s + σ ^ 2 * fr₂ s) =ᶠ[𝓝 r.1]
        fun s ↦ deriv fr₀ s + σ ^ 2 * deriv fr₂ s := by
      filter_upwards [(hfr₀.eventually (by decide)).and (hfr₂.eventually (by decide))]
        with s ⟨hs₀, hs₂⟩
      rw [deriv_fun_add (hs₀.differentiableAt (by norm_num))
        ((hs₂.differentiableAt (by norm_num)).const_mul _), deriv_const_mul_field]
    rw [hev.deriv_eq,
      deriv_fun_add ((hfr₀.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
        (((hfr₂.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).const_mul _),
      deriv_const_mul_field]
  let fa₀ : ℝ → ℝ := fun α ↦ F₀ (r, (α : AddCircle Real.pi))
  let fa₂ : ℝ → ℝ := fun α ↦ F₂ (r, (α : AddCircle Real.pi))
  have hfa₀ : ContDiffAt ℝ 2 fa₀ θ := by
    have h := hcd₀.comp θ (contDiff_const.prodMk contDiff_id).contDiffAt
    exact h.congr_of_eventuallyEq (.of_forall fun α ↦ by
      have hr0 : 0 < r.1 := r.2
      change F₀ (r, (α : AddCircle Real.pi)) =
        if hr : 0 < r.1 then F₀ (⟨r.1, hr⟩, (α : AddCircle Real.pi)) else 0
      rw [dite_eq_left_of_eq_true (eq_true hr0)])
  have hfa₂ : ContDiffAt ℝ 2 fa₂ θ := by
    have h := hcd₂.comp θ (contDiff_const.prodMk contDiff_id).contDiffAt
    exact h.congr_of_eventuallyEq (.of_forall fun α ↦ by
      have hr0 : 0 < r.1 := r.2
      change F₂ (r, (α : AddCircle Real.pi)) =
        if hr : 0 < r.1 then F₂ (⟨r.1, hr⟩, (α : AddCircle Real.pi)) else 0
      rw [dite_eq_left_of_eq_true (eq_true hr0)])
  have hP1 : partialPsi (fun q ↦ F₀ q + σ ^ 2 * F₂ q) p₀ =
      partialPsi F₀ p₀ + σ ^ 2 * partialPsi F₂ p₀ := by
    dsimp only [p₀]
    rw [partialPsi_mk, partialPsi_mk, partialPsi_mk]
    change deriv (fun α ↦ fa₀ α + σ ^ 2 * fa₂ α) θ = deriv fa₀ θ + σ ^ 2 * deriv fa₂ θ
    rw [deriv_fun_add (hfa₀.differentiableAt (by norm_num))
      ((hfa₂.differentiableAt (by norm_num)).const_mul _), deriv_const_mul_field]
  have hP2 : partialPsiPsi (fun q ↦ F₀ q + σ ^ 2 * F₂ q) p₀ =
      partialPsiPsi F₀ p₀ + σ ^ 2 * partialPsiPsi F₂ p₀ := by
    dsimp only [p₀]
    rw [partialPsiPsi_mk, partialPsiPsi_mk, partialPsiPsi_mk]
    change deriv (deriv fun α ↦ fa₀ α + σ ^ 2 * fa₂ α) θ =
      deriv (deriv fa₀) θ + σ ^ 2 * deriv (deriv fa₂) θ
    have hev : deriv (fun α ↦ fa₀ α + σ ^ 2 * fa₂ α) =ᶠ[𝓝 θ]
        fun α ↦ deriv fa₀ α + σ ^ 2 * deriv fa₂ α := by
      filter_upwards [(hfa₀.eventually (by decide)).and (hfa₂.eventually (by decide))]
        with α ⟨hα₀, hα₂⟩
      rw [deriv_fun_add (hα₀.differentiableAt (by norm_num))
        ((hα₂.differentiableAt (by norm_num)).const_mul _), deriv_const_mul_field]
    rw [hev.deriv_eq,
      deriv_fun_add ((hfa₀.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
        (((hfa₂.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).const_mul _),
      deriv_const_mul_field]
  rw [hopfGenerator_apply, hopfGenR_apply, hopfGenPsi_apply, hopfRadialDrift_apply,
    hopfGen0_apply, hopfGen0_apply, hopfGen2_apply, hopfGen2_apply, hR1, hR2, hP1, hP2]
  ring

/-- Global `IsHopfSmooth 2` regularity of `F` multiplied by the radial-angular cutoff away from
`hopfUnstablePsi a b`. -/
theorem isHopfSmooth_thmCutoff_mul {a b r₁ s₁ s₂ r₂ δ₁ δ₂ : ℝ}
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt₂ : δ₁ < δ₂) (hδ₂_lt_pi2 : δ₂ < Real.pi / 2)
    (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (hF_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦
      if hr : 0 < q.1 then F (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0)
      {q : ℝ × ℝ | 0 < q.1 ∧ (q.2 : AddCircle Real.pi) ≠ hopfUnstablePsi a b}) :
    IsHopfSmooth 2 (fun p ↦
      (thmRadialBump r₁ s₁ s₂ r₂ p.1.1 *
        thmAngularBump δ₁ δ₂ (p.2 - hopfUnstablePsi a b)) * F p) := by
  let ψ₀ : AddCircle Real.pi := hopfUnstablePsi a b
  let h : ℝ → ℝ := thmRadialBump r₁ s₁ s₂ r₂
  let j : AddCircle Real.pi → ℝ := thmAngularBump δ₁ δ₂
  let j₀ : ℝ → ℝ := thmAngularBump₀ δ₁ δ₂
  let χ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun p ↦ h p.1.1 * j (p.2 - ψ₀)
  change IsHopfSmooth 2 (fun p ↦ χ p * F p)
  rw [isHopfSmooth_iff, (isOpen_Ioi.prod isOpen_univ).contDiffOn_iff]
  intro q (hq : 0 < q.1 ∧ q.2 ∈ Set.univ)
  by_cases hd : dist (q.2 : AddCircle Real.pi) ψ₀ < δ₁
  · have hev0 := thmAngularBump_eventuallyEq_zero hδ₁_pos hδ₁_lt₂ hδ₂_lt_pi2 ψ₀
      (q.2 : AddCircle Real.pi) hd
    have hcont_q : ContinuousAt (fun z : ℝ × ℝ ↦ (z.2 : AddCircle Real.pi)) q :=
      (QuotientAddGroup.continuous_mk.comp continuous_snd).continuousAt
    have hlift0 : (fun z : ℝ × ℝ ↦
        if hz : 0 < z.1 then χ (⟨z.1, hz⟩, (z.2 : AddCircle Real.pi)) *
          F (⟨z.1, hz⟩, (z.2 : AddCircle Real.pi)) else 0) =ᶠ[𝓝 q] fun _ ↦ 0 := by
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hq.1,
        hcont_q.eventually hev0] with z hz_pos hz_j
      split_ifs with hz
      · dsimp only [χ, ψ₀, j]
        rw [hz_j, mul_zero, zero_mul]
      · rfl
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hlift0
  · push Not at hd
    have hne : (q.2 : AddCircle Real.pi) ≠ ψ₀ := by
      intro heq; rw [heq, dist_self] at hd; linarith
    have hU_open : IsOpen {z : ℝ × ℝ | 0 < z.1 ∧ (z.2 : AddCircle Real.pi) ≠ ψ₀} :=
      (isOpen_Ioi.preimage continuous_fst).inter
        (isOpen_ne.preimage (QuotientAddGroup.continuous_mk.comp continuous_snd))
    have hχ_cd : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ h z.1 * j₀ (z.2 - Real.arctan (-b / a))) :=
      ((contDiff_thmRadialBump r₁ s₁ s₂ r₂).comp contDiff_fst).mul
        ((thmAngularBump₀_contDiff δ₁ δ₂).comp (contDiff_snd.sub contDiff_const)) |>.of_le (by simp)
    have hmul_cd : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦
        (h z.1 * j₀ (z.2 - Real.arctan (-b / a))) *
          (if hz : 0 < z.1 then F (⟨z.1, hz⟩, (z.2 : AddCircle Real.pi)) else 0))
        {z : ℝ × ℝ | 0 < z.1 ∧ (z.2 : AddCircle Real.pi) ≠ ψ₀} :=
      hχ_cd.contDiffOn.mul (hF_cd.of_le (by simp))
    refine (hmul_cd.contDiffAt (hU_open.mem_nhds ⟨hq.1, hne⟩)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hq.1] with z (hz' : 0 < z.1)
    split_ifs
    dsimp only [χ, ψ₀, j, j₀]
    rw [hopfUnstablePsi_def, ← QuotientAddGroup.mk_sub, thmAngularBump_mk]

/-- Compact support on `(0, ∞) × AddCircle π` of any function multiplied by the radial-angular
cutoff (`0 < r₁ < s₁`, `s₂ < r₂`). -/
theorem hasCompactSupport_thmCutoff_mul {r₁ s₁ s₂ r₂ δ₁ δ₂ : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < s₁) (hs₂_lt : s₂ < r₂)
    (ψ₀ : AddCircle Real.pi) (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ) :
    HasCompactSupport (fun p ↦
      (thmRadialBump r₁ s₁ s₂ r₂ p.1.1 * thmAngularBump δ₁ δ₂ (p.2 - ψ₀)) * F p) := by
  have hK_rad : IsCompact (Subtype.val ⁻¹' Set.Icc r₁ r₂ : Set (Set.Ioi (0 : ℝ))) := by
    have heq : (Subtype.val ⁻¹' Set.Icc r₁ r₂ : Set (Set.Ioi (0 : ℝ))) =
        (fun x : Set.Icc r₁ r₂ ↦
          (⟨x.1, lt_of_lt_of_le hr₁_pos x.2.1⟩ : Set.Ioi (0 : ℝ))) '' Set.univ := by
      ext r; exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, trivial, rfl⟩, fun ⟨x, _, hx⟩ ↦ hx ▸ x.2⟩
    rw [heq]
    have _ : CompactSpace (Set.Icc r₁ r₂) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_univ.image (Continuous.subtype_mk continuous_subtype_val _)
  refine HasCompactSupport.of_support_subset_isCompact (hK_rad.prod isCompact_univ)
    fun p hp ↦ ?_
  refine ⟨?_, trivial⟩
  by_contra hnot
  apply Function.mem_support.mp hp
  have hr_not : p.1.1 ∉ Set.Ioo r₁ r₂ := fun hmem ↦ hnot ⟨hmem.1.le, hmem.2.le⟩
  have hz : thmRadialBump r₁ s₁ s₂ r₂ p.1.1 = 0 :=
    (thmRadialBump_eventuallyEq_zero hr₁_lt hs₂_lt hr_not).self_of_nhds
  rw [hz, zero_mul, zero_mul]

/-- Exact agreement of `hopfGen0` and `hopfGen2` of a cutoff-multiplied observable with the
untruncated observable on the interior plateau `M₀`. -/
theorem thmCutoff_eq_on_M0 {μ a b r₁ s₁ s₂ r₂ δ₁ δ₂ δ : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hr₁_lt : r₁ < s₁) (hs₂_lt : s₂ < r₂)
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt₂ : δ₁ < δ₂) (hδ₂_lt : δ₂ < δ) (hδ_lt_pi2 : δ < Real.pi / 2)
    {p : Set.Ioi (0 : ℝ) × AddCircle Real.pi}
    (hp : s₁ ≤ p.1.1 ∧ p.1.1 ≤ s₂ ∧ δ ≤ dist p.2 (hopfUnstablePsi a b)) :
    let χ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun q ↦
      thmRadialBump r₁ s₁ s₂ r₂ q.1.1 * thmAngularBump δ₁ δ₂ (q.2 - hopfUnstablePsi a b)
    hopfGen0 μ a b (fun q ↦ χ q * hopfSmallNoiseF1 a b q) p = hopfQ μ a b p ∧
    hopfGen0 μ a b (fun q ↦ χ q * hopfSmallNoiseF2 μ a b q) p +
      hopfGen2 (fun q ↦ χ q * hopfSmallNoiseF1 a b q) p = (a ^ 2 + b ^ 2) / (2 * μ * a) := by
  intro χ
  let ψ₀ : AddCircle Real.pi := hopfUnstablePsi a b
  have h1 : thmRadialBump r₁ s₁ s₂ r₂ =ᶠ[𝓝 p.1.1] fun _ ↦ 1 :=
    thmRadialBump_eventuallyEq_one hr₁_lt hs₂_lt ⟨hp.1, hp.2.1⟩
  have hj1 : (fun α : AddCircle Real.pi ↦ thmAngularBump δ₁ δ₂ (α - ψ₀)) =ᶠ[𝓝 p.2] fun _ ↦ 1 :=
    thmAngularBump_eventuallyEq_one hδ₁_pos hδ₁_lt₂ hδ₂_lt hδ_lt_pi2 ψ₀ p.2 hp.2.2
  have hχ1 : χ =ᶠ[𝓝 p] fun _ ↦ 1 := by
    filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt.eventually h1,
      continuous_snd.continuousAt.eventually hj1] with q hqr hqj
    dsimp only [Function.comp_apply] at hqr
    dsimp only [χ, ψ₀]; rw [hqr, hqj, mul_one]
  have heq₀ : (fun q ↦ χ q * hopfSmallNoiseF1 a b q) =ᶠ[𝓝 p] hopfSmallNoiseF1 a b :=
    hχ1.mono fun q hq ↦ by dsimp only; rw [hq, one_mul]
  have heq₂ : (fun q ↦ χ q * hopfSmallNoiseF2 μ a b q) =ᶠ[𝓝 p] hopfSmallNoiseF2 μ a b :=
    hχ1.mono fun q hq ↦ by dsimp only; rw [hq, one_mul]
  obtain ⟨hr0, hrr0, hp0, hpp0⟩ := partials_eq_of_eventuallyEq heq₀
  obtain ⟨hr2, _, hp2, _⟩ := partials_eq_of_eventuallyEq heq₂
  have hp_ne : p.2 ≠ ψ₀ := by
    intro heq
    have hpd := hp.2.2
    change δ ≤ dist p.2 ψ₀ at hpd
    rw [heq, dist_self] at hpd
    linarith
  constructor
  · rw [hopfGen0_apply, hr0, hp0, ← hopfGen0_apply]
    exact hopfGen0_hopfSmallNoiseF1 μ ha b hp_ne
  · rw [hopfGen0_apply, hopfGen2_apply, hr2, hp2, hr0, hrr0, hpp0,
      ← hopfGen0_apply, ← hopfGen2_apply]
    exact hopfGen0_hopfSmallNoiseF2_add_hopfGen2_hopfSmallNoiseF1 b hμ ha hp_ne

private lemma thmCutoff_mul_partial_bounds {a b r₁ s₁ s₂ r₂ δ₁ δ₂ M_h M_j K_ad : ℝ}
    (hMh_nn : 0 ≤ M_h) (hMj_nn : 0 ≤ M_j) (hK_ad_pos : 0 < K_ad)
    (hMh : ∀ r : ℝ,
      |deriv (thmRadialBump r₁ s₁ s₂ r₂) r| ≤ M_h ∧
      |deriv (deriv (thmRadialBump r₁ s₁ s₂ r₂)) r| ≤ M_h)
    (hMj : ∀ x : ℝ,
      |deriv (thmAngularBump₀ δ₁ δ₂) x| ≤ M_j ∧
      |deriv (deriv (thmAngularBump₀ δ₁ δ₂)) x| ≤ M_j)
    {r : Set.Ioi (0 : ℝ)} {θ : ℝ}
    (F : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ)
    (hF_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦
      if hr : 0 < q.1 then F (⟨q.1, hr⟩, (q.2 : AddCircle Real.pi)) else 0) (r.1, θ))
    (hF_bd : |F (r, (θ : AddCircle Real.pi))| ≤ K_ad ∧
      |partialR F (r, (θ : AddCircle Real.pi))| ≤ K_ad ∧
      |partialRR F (r, (θ : AddCircle Real.pi))| ≤ K_ad ∧
      |partialPsi F (r, (θ : AddCircle Real.pi))| ≤ K_ad ∧
      |partialPsiPsi F (r, (θ : AddCircle Real.pi))| ≤ K_ad) :
    let χ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun q ↦
      thmRadialBump r₁ s₁ s₂ r₂ q.1.1 * thmAngularBump δ₁ δ₂ (q.2 - hopfUnstablePsi a b)
    let B_F : ℝ := (3 * M_h + 1) * (3 * M_j + 1) * K_ad
    |partialR (fun q ↦ χ q * F q) (r, (θ : AddCircle Real.pi))| ≤ B_F ∧
    |partialRR (fun q ↦ χ q * F q) (r, (θ : AddCircle Real.pi))| ≤ B_F ∧
    |partialPsi (fun q ↦ χ q * F q) (r, (θ : AddCircle Real.pi))| ≤ B_F ∧
    |partialPsiPsi (fun q ↦ χ q * F q) (r, (θ : AddCircle Real.pi))| ≤ B_F := by
  intro χ B_F
  let ψ₀ : AddCircle Real.pi := hopfUnstablePsi a b
  let p₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (r, (θ : AddCircle Real.pi))
  let h : ℝ → ℝ := thmRadialBump r₁ s₁ s₂ r₂
  let j : AddCircle Real.pi → ℝ := thmAngularBump δ₁ δ₂
  let j₀ : ℝ → ℝ := thmAngularBump₀ δ₁ δ₂
  let C_h : ℝ := 3 * M_h + 1
  let C_j : ℝ := 3 * M_j + 1
  have hCh_ge : 1 ≤ C_h := by dsimp only [C_h]; linarith
  have hCj_ge : 1 ≤ C_j := by dsimp only [C_j]; linarith
  obtain ⟨h0, hr1, hr2, hp1, hp2⟩ := hF_bd
  let fr : ℝ → ℝ := fun s ↦ if hs : 0 < s then F (⟨s, hs⟩, p₀.2) else 0
  have hfr_cd : ContDiffAt ℝ 2 fr r.1 :=
    hF_cd.comp r.1 (contDiff_id.prodMk contDiff_const).contDiffAt
  have hfr_derivs : deriv fr r.1 = partialR F p₀ ∧ deriv (deriv fr) r.1 = partialRR F p₀ :=
    ⟨(partialR_def F p₀).symm, (partialRR_eq_deriv_deriv F p₀).symm⟩
  have hh_cd : ContDiffAt ℝ 2 h r.1 :=
    ((contDiff_thmRadialBump r₁ s₁ s₂ r₂).of_le (by simp)).contDiffAt
  obtain ⟨hR_bd, hRR_bd⟩ := deriv_mul_bounds_of_contDiffAt hh_cd hfr_cd
    ⟨by rw [abs_of_nonneg (thmRadialBump_bounds r₁ s₁ s₂ r₂ r.1).1]
        exact (thmRadialBump_bounds r₁ s₁ s₂ r₂ r.1).2, hMh r.1⟩
    ⟨by dsimp only [fr]; split_ifs
        · exact h0
        · simp [hK_ad_pos.le],
      hfr_derivs.1 ▸ hr1, hfr_derivs.2 ▸ hr2⟩ hMh_nn
  have hslice_R :
      (fun s : ℝ ↦ if hs : 0 < s then χ (⟨s, hs⟩, p₀.2) * F (⟨s, hs⟩, p₀.2) else 0) =ᶠ[𝓝 r.1]
      fun s : ℝ ↦ j (p₀.2 - ψ₀) * (h s * fr s) := by
    filter_upwards [isOpen_Ioi.mem_nhds r.2] with s (_ : 0 < s)
    dsimp only [χ, fr, h, j, ψ₀]
    split_ifs; ring
  have hj_bd : |j (p₀.2 - ψ₀)| ≤ 1 := by
    rw [abs_of_nonneg (thmAngularBump_bounds δ₁ δ₂ _).1]
    exact (thmAngularBump_bounds δ₁ δ₂ _).2
  have hR1_le : |partialR (fun q ↦ χ q * F q) p₀| ≤ B_F := by
    have hd1 : partialR (fun q ↦ χ q * F q) p₀ =
        j (p₀.2 - ψ₀) * deriv (fun s ↦ h s * fr s) r.1 := by
      rw [partialR_def]
      change deriv (fun s : ℝ ↦ if hs : 0 < s then
        χ (⟨s, hs⟩, p₀.2) * F (⟨s, hs⟩, p₀.2) else 0) r.1 = _
      rw [hslice_R.deriv_eq, deriv_const_mul_field]
    rw [hd1, abs_mul]
    calc |j (p₀.2 - ψ₀)| * |deriv (fun s ↦ h s * fr s) r.1|
      _ ≤ 1 * ((M_h + 1) * K_ad) := mul_le_mul hj_bd hR_bd (abs_nonneg _) zero_le_one
      _ ≤ B_F := by
          have hle1 : M_h + 1 ≤ C_h := by dsimp only [C_h]; linarith
          calc 1 * ((M_h + 1) * K_ad) = (1 * (M_h + 1)) * K_ad := by ring
            _ ≤ (C_j * C_h) * K_ad :=
                mul_le_mul_of_nonneg_right (mul_le_mul hCj_ge hle1 (by positivity) (by positivity))
                  hK_ad_pos.le
            _ = B_F := by dsimp only [B_F, C_h, C_j]; ring
  have hR2_le : |partialRR (fun q ↦ χ q * F q) p₀| ≤ B_F := by
    have hd2 : partialRR (fun q ↦ χ q * F q) p₀ =
        j (p₀.2 - ψ₀) * deriv (deriv (fun s ↦ h s * fr s)) r.1 := by
      rw [partialRR_eq_deriv_deriv]
      change deriv (deriv (fun s : ℝ ↦ if hs : 0 < s then
        χ (⟨s, hs⟩, p₀.2) * F (⟨s, hs⟩, p₀.2) else 0)) r.1 = _
      rw [hslice_R.deriv.deriv_eq,
        show deriv (fun s : ℝ ↦ j (p₀.2 - ψ₀) * (h s * fr s)) =
          fun s ↦ j (p₀.2 - ψ₀) * deriv (fun t ↦ h t * fr t) s from
          funext fun s ↦ deriv_const_mul_field _,
        deriv_const_mul_field]
    rw [hd2, abs_mul]
    calc |j (p₀.2 - ψ₀)| * |deriv (deriv fun s ↦ h s * fr s) r.1|
      _ ≤ 1 * ((3 * M_h + 1) * K_ad) := mul_le_mul hj_bd hRR_bd (abs_nonneg _) zero_le_one
      _ ≤ B_F := by
          have hle : C_h ≤ C_h * C_j := le_mul_of_one_le_right (by positivity) hCj_ge
          calc 1 * ((3 * M_h + 1) * K_ad) = C_h * K_ad := by dsimp only [C_h]; ring
            _ ≤ B_F := mul_le_mul_of_nonneg_right hle hK_ad_pos.le
  let fa : ℝ → ℝ := fun α ↦ F (r, (α : AddCircle Real.pi))
  have hfa_cd : ContDiffAt ℝ 2 fa θ :=
    (hF_cd.comp θ (contDiff_const.prodMk contDiff_id).contDiffAt).congr_of_eventuallyEq
      (.of_forall fun α ↦ by
        have hr0 : 0 < r.1 := r.2
        change F (r, (α : AddCircle Real.pi)) =
          if hr : 0 < r.1 then F (⟨r.1, hr⟩, (α : AddCircle Real.pi)) else 0
        rw [dite_eq_left_of_eq_true (eq_true hr0)])
  have hfa_derivs : deriv fa θ = partialPsi F p₀ ∧ deriv (deriv fa) θ = partialPsiPsi F p₀ :=
    ⟨(partialPsi_mk F r θ).symm, (partialPsiPsi_mk F r θ).symm⟩
  let θ₀ := Real.arctan (-b / a)
  let jb : ℝ → ℝ := fun α ↦ j₀ (α - θ₀)
  have hjb_cd : ContDiffAt ℝ 2 jb θ :=
    (((thmAngularBump₀_contDiff δ₁ δ₂).comp
      (contDiff_id.sub contDiff_const)).of_le (by simp)).contDiffAt
  have hjb_derivs : |jb θ| ≤ 1 ∧ |deriv jb θ| ≤ M_j ∧ |deriv (deriv jb) θ| ≤ M_j := by
    have hj0_eq : (fun α : ℝ ↦ j₀ (α - θ₀)) = fun α : ℝ ↦ j ((α : AddCircle Real.pi) - ψ₀) := by
      ext α; dsimp only [j, j₀, ψ₀]
      rw [hopfUnstablePsi_def, ← QuotientAddGroup.mk_sub, thmAngularBump_mk]
    have h0_bd : |jb θ| ≤ 1 := by
      rw [show jb θ = j ((θ : AddCircle Real.pi) - ψ₀) from congr_fun hj0_eq θ,
        abs_of_nonneg (thmAngularBump_bounds δ₁ δ₂ _).1]
      exact (thmAngularBump_bounds δ₁ δ₂ _).2
    have hd1_jb : deriv jb = fun α ↦ deriv j₀ (α - θ₀) := funext fun α ↦ by
      dsimp only [jb]; rw [deriv_comp_sub_const]
    have hd2_jb : deriv (deriv jb) = fun α ↦ deriv (deriv j₀) (α - θ₀) := funext fun α ↦ by
      rw [hd1_jb, deriv_comp_sub_const]
    exact ⟨h0_bd, hd1_jb ▸ (hMj (θ - θ₀)).1, hd2_jb ▸ (hMj (θ - θ₀)).2⟩
  obtain ⟨hP_bd, hPP_bd⟩ := deriv_mul_bounds_of_contDiffAt hjb_cd hfa_cd hjb_derivs
    ⟨h0, hfa_derivs.1 ▸ hp1, hfa_derivs.2 ▸ hp2⟩ hMj_nn
  have hh_bd : |h r.1| ≤ 1 := by
    rw [abs_of_nonneg (thmRadialBump_bounds r₁ s₁ s₂ r₂ r.1).1]
    exact (thmRadialBump_bounds r₁ s₁ s₂ r₂ r.1).2
  have hslice_P : (fun α : ℝ ↦ χ (r, (α : AddCircle Real.pi)) *
        F (r, (α : AddCircle Real.pi))) =
      fun α : ℝ ↦ h r.1 * (jb α * fa α) := by
    ext α; dsimp only [χ, jb, j, j₀, ψ₀, fa, h]
    rw [hopfUnstablePsi_def, ← QuotientAddGroup.mk_sub, thmAngularBump_mk]; ring
  have hP1_le : |partialPsi (fun q ↦ χ q * F q) p₀| ≤ B_F := by
    dsimp only [p₀]; rw [partialPsi_mk, hslice_P, deriv_const_mul_field, abs_mul]
    calc |h r.1| * |deriv (fun α ↦ jb α * fa α) θ|
      _ ≤ 1 * ((M_j + 1) * K_ad) := mul_le_mul hh_bd hP_bd (abs_nonneg _) zero_le_one
      _ ≤ B_F := by
          have hle1 : M_j + 1 ≤ C_j := by dsimp only [C_j]; linarith
          calc 1 * ((M_j + 1) * K_ad) = (1 * (M_j + 1)) * K_ad := by ring
            _ ≤ B_F :=
                mul_le_mul_of_nonneg_right (mul_le_mul hCh_ge hle1 (by positivity) (by positivity))
                  hK_ad_pos.le
  have hP2_le : |partialPsiPsi (fun q ↦ χ q * F q) p₀| ≤ B_F := by
    dsimp only [p₀]; rw [partialPsiPsi_mk, hslice_P]
    rw [show deriv (fun α : ℝ ↦ h r.1 * (jb α * fa α)) =
        fun α ↦ h r.1 * deriv (fun β ↦ jb β * fa β) α from
        funext fun α ↦ deriv_const_mul_field _,
      deriv_const_mul_field, abs_mul]
    calc |h r.1| * |deriv (deriv fun α ↦ jb α * fa α) θ|
      _ ≤ 1 * ((3 * M_j + 1) * K_ad) := mul_le_mul hh_bd hPP_bd (abs_nonneg _) zero_le_one
      _ ≤ B_F := by
          have hle : C_j ≤ C_h * C_j := le_mul_of_one_le_left (by positivity) hCh_ge
          calc 1 * ((3 * M_j + 1) * K_ad) = C_j * K_ad := by dsimp only [C_j]; ring
            _ ≤ B_F := mul_le_mul_of_nonneg_right hle hK_ad_pos.le
  exact ⟨hR1_le, hR2_le, hP1_le, hP2_le⟩

private lemma hopfQ_abs_bound {μ a b k : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (hb0 : 0 ≤ b) (hbk : b ≤ k) (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    |hopfQ μ a b p| ≤ (μ + Real.sqrt (a ^ 2 + k ^ 2) + 2 * a) * (1 + p.1.1 ^ 2) := by
  have hlo := hopfQ_ge μ a b p
  have hhi := hopfQ_le μ a b p
  have hsq_le : Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (a ^ 2 + k ^ 2) :=
    Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ hb0 hbk 2))
  have hr2 : 0 ≤ p.1.1 ^ 2 := sq_nonneg p.1.1
  have hcoef : Real.sqrt (a ^ 2 + b ^ 2) + 2 * a ≤ μ + Real.sqrt (a ^ 2 + k ^ 2) + 2 * a := by
    linarith only [hμ, hsq_le]
  have hmul : (Real.sqrt (a ^ 2 + b ^ 2) + 2 * a) * p.1.1 ^ 2 ≤
      (μ + Real.sqrt (a ^ 2 + k ^ 2) + 2 * a) * (1 + p.1.1 ^ 2) :=
    mul_le_mul hcoef (by linarith only) hr2 (by positivity)
  have hhi_bd : hopfQ μ a b p ≤ (μ + Real.sqrt (a ^ 2 + k ^ 2) + 2 * a) * (1 + p.1.1 ^ 2) := by
    have hstep1 : Real.sqrt (a ^ 2 + b ^ 2) - 2 * a ≤ Real.sqrt (a ^ 2 + k ^ 2) + 2 * a := by
      linarith only [ha, hsq_le]
    have hstep2 : (Real.sqrt (a ^ 2 + k ^ 2) + 2 * a) * p.1.1 ^ 2 ≤
        (Real.sqrt (a ^ 2 + k ^ 2) + 2 * a) * (1 + p.1.1 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
    have hstep3 : μ ≤ μ * (1 + p.1.1 ^ 2) := le_mul_of_one_le_right hμ.le (by linarith only [hr2])
    calc hopfQ μ a b p
      _ ≤ μ + (Real.sqrt (a ^ 2 + b ^ 2) - 2 * a) * p.1.1 ^ 2 := hhi
      _ ≤ μ + (Real.sqrt (a ^ 2 + k ^ 2) + 2 * a) * p.1.1 ^ 2 := by
          linarith [mul_le_mul_of_nonneg_right hstep1 hr2]
      _ ≤ μ * (1 + p.1.1 ^ 2) + (Real.sqrt (a ^ 2 + k ^ 2) + 2 * a) * (1 + p.1.1 ^ 2) :=
          add_le_add hstep3 hstep2
      _ = (μ + Real.sqrt (a ^ 2 + k ^ 2) + 2 * a) * (1 + p.1.1 ^ 2) := by ring
  rw [abs_le]
  constructor
  · have : -((μ + Real.sqrt (a ^ 2 + k ^ 2) + 2 * a) * (1 + p.1.1 ^ 2)) ≤
        μ - (Real.sqrt (a ^ 2 + b ^ 2) + 2 * a) * p.1.1 ^ 2 := by
      linarith only [hμ, hmul]
    exact this.trans hlo
  · exact hhi_bd

/-- Quantitative three-part pointwise bounds (`K₁`, `K₂`, `K₃`) on the truncated small-noise
adjoint remainders outside `M₀`. -/
theorem hopfGen_K123_bounds {μ a b k r₁ s₁ s₂ r₂ δ₁ δ₂ ε M_h M_j K_ad : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hk : 0 < k) (hb0 : 0 ≤ b) (hbk : b ≤ k)
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < s₁) (hs₂_lt : s₂ < r₂) (hr₂_pos : 0 < r₂)
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt₂ : δ₁ < δ₂) (hδ₂_lt_pi2 : δ₂ < Real.pi / 2)
    (hε_pos : 0 < ε) (hε_lt₁ : ε < δ₁)
    (hMh_nn : 0 ≤ M_h) (hMj_nn : 0 ≤ M_j) (hK_ad_pos : 0 < K_ad)
    (hK_ad : ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi,
      r₁ ≤ p.1.1 → p.1.1 ≤ r₂ → ε ≤ dist p.2 (hopfUnstablePsi a b) →
        |hopfSmallNoiseF1 a b p| ≤ K_ad ∧
        |partialR (hopfSmallNoiseF1 a b) p| ≤ K_ad ∧
        |partialRR (hopfSmallNoiseF1 a b) p| ≤ K_ad ∧
        |partialPsi (hopfSmallNoiseF1 a b) p| ≤ K_ad ∧
        |partialPsiPsi (hopfSmallNoiseF1 a b) p| ≤ K_ad ∧
        |hopfSmallNoiseF2 μ a b p| ≤ K_ad ∧
        |partialR (hopfSmallNoiseF2 μ a b) p| ≤ K_ad ∧
        |partialRR (hopfSmallNoiseF2 μ a b) p| ≤ K_ad ∧
        |partialPsi (hopfSmallNoiseF2 μ a b) p| ≤ K_ad ∧
        |partialPsiPsi (hopfSmallNoiseF2 μ a b) p| ≤ K_ad)
    (hMh : ∀ r : ℝ,
      |deriv (thmRadialBump r₁ s₁ s₂ r₂) r| ≤ M_h ∧
      |deriv (deriv (thmRadialBump r₁ s₁ s₂ r₂)) r| ≤ M_h)
    (hMj : ∀ x : ℝ,
      |deriv (thmAngularBump₀ δ₁ δ₂) x| ≤ M_j ∧
      |deriv (deriv (thmAngularBump₀ δ₁ δ₂)) x| ≤ M_j)
    (p : Set.Ioi (0 : ℝ) × AddCircle Real.pi) :
    let ψ₀ : AddCircle Real.pi := hopfUnstablePsi a b
    let χ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun q ↦
      thmRadialBump r₁ s₁ s₂ r₂ q.1.1 * thmAngularBump δ₁ δ₂ (q.2 - ψ₀)
    let F₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun q ↦ χ q * hopfSmallNoiseF1 a b q
    let F₂ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun q ↦ χ q * hopfSmallNoiseF2 μ a b q
    let B_F : ℝ := (3 * M_h + 1) * (3 * M_j + 1) * K_ad
    let C_L0 : ℝ := (μ * r₂ + a * r₂ ^ 3) * B_F + 2 * r₂ ^ 2 * (a + k) * B_F
    let C_L2 : ℝ := (1 / (2 * r₁)) * B_F + (1 / 2) * B_F + (1 / (2 * r₁ ^ 2)) * B_F
    let C_Q : ℝ := μ + Real.sqrt (a ^ 2 + k ^ 2) + 2 * a
    let K₁ : ℝ := C_L0 + C_Q
    let K₂ : ℝ := C_L0 + C_L2 + (a ^ 2 + k ^ 2) / (2 * μ * a)
    let K₃ : ℝ := C_L2 + 1
    |hopfGen0 μ a b F₀ p - hopfQ μ a b p| ≤ K₁ * (1 + p.1.1 ^ 2) ∧
    |hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)| ≤ K₂ ∧
    |hopfGen2 F₂ p| ≤ K₃ := by
  intro ψ₀ χ F₀ F₂ B_F C_L0 C_L2 C_Q K₁ K₂ K₃
  have hQ_bd := hopfQ_abs_bound hμ ha hb0 hbk p
  have hBF_pos : 0 < B_F := by dsimp only [B_F]; positivity
  have hK₃_pos : 0 < K₃ := by dsimp only [K₃, C_L2]; positivity
  have hlam2_le : (a ^ 2 + b ^ 2) / (2 * μ * a) ≤ (a ^ 2 + k ^ 2) / (2 * μ * a) :=
    div_le_div_of_nonneg_right (add_le_add le_rfl (pow_le_pow_left₀ hb0 hbk 2)) (by positivity)
  by_cases hp_supp : r₁ ≤ p.1.1 ∧ p.1.1 ≤ r₂ ∧ ε ≤ dist p.2 ψ₀
  · obtain ⟨r, ψ⟩ := p
    induction ψ using Quotient.inductionOn' with | h θ =>
    let p₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi := (r, (θ : AddCircle Real.pi))
    have hp_ne : p₀.2 ≠ ψ₀ := by
      intro heq
      have hpd := hp_supp.2.2
      change ε ≤ dist p₀.2 ψ₀ at hpd
      rw [heq, dist_self] at hpd
      linarith
    obtain ⟨hF1, hF1r, hF1rr, hF1p, hF1pp, hF2, hF2r, hF2rr, hF2p, hF2pp⟩ :=
      hK_ad p₀ hp_supp.1 hp_supp.2.1 hp_supp.2.2
    have hU_open : IsOpen {z : ℝ × ℝ | 0 < z.1 ∧ (z.2 : AddCircle Real.pi) ≠ ψ₀} :=
      (isOpen_Ioi.preimage continuous_fst).inter
        (isOpen_ne.preimage (QuotientAddGroup.continuous_mk.comp continuous_snd))
    have hF1_lift :=
      ((contDiffOn_hopfLift_hopfSmallNoiseF1 ha b).of_le (m := 2) (by simp)).contDiffAt
        (hU_open.mem_nhds ⟨show 0 < (r.1, θ).1 from r.2,
          show ((r.1, θ).2 : AddCircle Real.pi) ≠ ψ₀ from hp_ne⟩)
    have hF2_lift :=
      ((contDiffOn_hopfLift_hopfSmallNoiseF2 b hμ ha).of_le (m := 2) (by simp)).contDiffAt
        (hU_open.mem_nhds ⟨show 0 < (r.1, θ).1 from r.2,
          show ((r.1, θ).2 : AddCircle Real.pi) ≠ ψ₀ from hp_ne⟩)
    obtain ⟨h0r, h0rr, h0p, h0pp⟩ := thmCutoff_mul_partial_bounds (a := a) (b := b)
      (r₁ := r₁) (s₁ := s₁) (s₂ := s₂) (r₂ := r₂) (δ₁ := δ₁) (δ₂ := δ₂)
      hMh_nn hMj_nn hK_ad_pos hMh hMj _ hF1_lift ⟨hF1, hF1r, hF1rr, hF1p, hF1pp⟩
    obtain ⟨h2r, h2rr, h2p, h2pp⟩ := thmCutoff_mul_partial_bounds (a := a) (b := b)
      (r₁ := r₁) (s₁ := s₁) (s₂ := s₂) (r₂ := r₂) (δ₁ := δ₁) (δ₂ := δ₂)
      hMh_nn hMj_nn hK_ad_pos hMh hMj _ hF2_lift ⟨hF2, hF2r, hF2rr, hF2p, hF2pp⟩
    have hr_lo : r₁ ≤ r.1 := hp_supp.1
    have hr_hi : r.1 ≤ r₂ := hp_supp.2.1
    have hr_pos : 0 < r.1 := r.2
    have hgen0_bd : ∀ G : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ,
        |partialR G p₀| ≤ B_F → |partialPsi G p₀| ≤ B_F → |hopfGen0 μ a b G p₀| ≤ C_L0 := by
      intro G hGr hGp
      have h1 : |μ * r.1 - a * r.1 ^ 3| ≤ μ * r₂ + a * r₂ ^ 3 :=
        (abs_sub _ _).trans <| by
          rw [abs_of_pos (mul_pos hμ hr_pos), abs_of_pos (mul_pos ha (pow_pos hr_pos 3))]
          exact add_le_add (mul_le_mul_of_nonneg_left hr_hi hμ.le)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_hi 3) ha.le)
      have h2 : |hopfPsiDrift a b p₀| ≤ 2 * r₂ ^ 2 * (a + k) := by
        dsimp only [p₀]; rw [hopfPsiDrift_mk, abs_mul, abs_mul,
          abs_of_pos (mul_pos zero_lt_two (sq_pos_of_pos hr_pos))]
        have hcos := Real.abs_cos_le_one θ
        have hba : |b * Real.cos θ + a * Real.sin θ| ≤ a + k :=
          (abs_add_le _ _).trans <| by
            rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_pos ha]
            linarith [mul_le_mul hbk (Real.abs_cos_le_one θ) (abs_nonneg _) hk.le,
              mul_le_of_le_one_right ha.le (Real.abs_sin_le_one θ)]
        calc 2 * r.1 ^ 2 * |Real.cos θ| * |b * Real.cos θ + a * Real.sin θ|
          _ ≤ 2 * r₂ ^ 2 * 1 * (a + k) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hr_pos.le hr_hi 2) zero_le_two)
                hcos (abs_nonneg _) (by positivity)) hba (abs_nonneg _) (by positivity)
          _ = 2 * r₂ ^ 2 * (a + k) := by ring
      rw [hopfGen0_apply]
      calc |(μ * r.1 - a * r.1 ^ 3) * partialR G p₀ + hopfPsiDrift a b p₀ * partialPsi G p₀|
        _ ≤ |μ * r.1 - a * r.1 ^ 3| * |partialR G p₀| +
            |hopfPsiDrift a b p₀| * |partialPsi G p₀| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ (μ * r₂ + a * r₂ ^ 3) * B_F + 2 * r₂ ^ 2 * (a + k) * B_F :=
            add_le_add (mul_le_mul h1 hGr (abs_nonneg _) (by positivity))
              (mul_le_mul h2 hGp (abs_nonneg _) (by positivity))
    have hgen2_bd : ∀ G : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ,
        |partialR G p₀| ≤ B_F → |partialRR G p₀| ≤ B_F → |partialPsiPsi G p₀| ≤ B_F →
        |hopfGen2 G p₀| ≤ C_L2 := fun G hGr hGrr hGpp ↦ by
      have hr_inv1 : 1 / (2 * r.1) ≤ 1 / (2 * r₁) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos zero_lt_two hr₁_pos) (by linarith)
      have hr_inv2 : 1 / (2 * r.1 ^ 2) ≤ 1 / (2 * r₁ ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos zero_lt_two (sq_pos_of_pos hr₁_pos))
          (by nlinarith only [hr₁_pos, hr_lo])
      rw [hopfGen2_apply]
      calc |1 / (2 * r.1) * partialR G p₀ + 1 / 2 * partialRR G p₀ +
            1 / (2 * r.1 ^ 2) * partialPsiPsi G p₀|
        _ ≤ (|1 / (2 * r.1) * partialR G p₀| + |1 / 2 * partialRR G p₀|) +
            |1 / (2 * r.1 ^ 2) * partialPsiPsi G p₀| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = (1 / (2 * r.1)) * |partialR G p₀| + (1 / 2) * |partialRR G p₀| +
            (1 / (2 * r.1 ^ 2)) * |partialPsiPsi G p₀| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * r.1)),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
              abs_of_pos (by positivity : 0 < 1 / (2 * r.1 ^ 2))]
        _ ≤ (1 / (2 * r₁)) * B_F + (1 / 2) * B_F + (1 / (2 * r₁ ^ 2)) * B_F :=
            add_le_add (add_le_add (mul_le_mul hr_inv1 hGr (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left hGrr (by norm_num)))
              (mul_le_mul hr_inv2 hGpp (abs_nonneg _) (by positivity))
    have hL0_F0 := hgen0_bd F₀ h0r h0p
    have hL0_F2 := hgen0_bd F₂ h2r h2p
    have hL2_F0 := hgen2_bd F₀ h0r h0rr h0pp
    have hL2_F2 := hgen2_bd F₂ h2r h2rr h2pp
    have h1_le : 1 ≤ 1 + p₀.1.1 ^ 2 := by linarith only [sq_nonneg p₀.1.1]
    refine ⟨?_, ?_, hL2_F2.trans (by dsimp only [K₃]; linarith only)⟩
    · calc |hopfGen0 μ a b F₀ p₀ - hopfQ μ a b p₀|
        _ ≤ |hopfGen0 μ a b F₀ p₀| + |hopfQ μ a b p₀| := abs_sub _ _
        _ ≤ C_L0 * (1 + p₀.1.1 ^ 2) + C_Q * (1 + p₀.1.1 ^ 2) :=
            add_le_add (hL0_F0.trans (le_mul_of_one_le_right (by positivity) h1_le)) hQ_bd
        _ = K₁ * (1 + p₀.1.1 ^ 2) := by dsimp only [K₁]; ring
    · calc |hopfGen0 μ a b F₂ p₀ + hopfGen2 F₀ p₀ - (a ^ 2 + b ^ 2) / (2 * μ * a)|
        _ ≤ (|hopfGen0 μ a b F₂ p₀| + |hopfGen2 F₀ p₀|) + |(a ^ 2 + b ^ 2) / (2 * μ * a)| :=
            (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ K₂ := by
            rw [abs_of_nonneg (by positivity : 0 ≤ (a ^ 2 + b ^ 2) / (2 * μ * a))]
            exact add_le_add (add_le_add hL0_F2 hL2_F0) hlam2_le
  · have hev0 : ∀ G : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ,
        (fun q ↦ χ q * G q) =ᶠ[𝓝 p] fun _ ↦ 0 := fun G ↦ by
      rcases not_and_or.mp hp_supp with hr_lt | hrest
      · have hr_not : p.1.1 ∉ Set.Ioo r₁ r₂ := fun hmem ↦ hr_lt hmem.1.le
        have hh0 := thmRadialBump_eventuallyEq_zero hr₁_lt hs₂_lt hr_not
        filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt.eventually hh0]
          with q hqr
        dsimp only [Function.comp_apply] at hqr
        dsimp only [χ]; rw [hqr, zero_mul, zero_mul]
      · rcases not_and_or.mp hrest with hr_gt | hdist_lt
        · have hr_not : p.1.1 ∉ Set.Ioo r₁ r₂ := fun hmem ↦ hr_gt hmem.2.le
          have hh0 := thmRadialBump_eventuallyEq_zero hr₁_lt hs₂_lt hr_not
          filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt.eventually hh0]
            with q hqr
          dsimp only [Function.comp_apply] at hqr
          dsimp only [χ]; rw [hqr, zero_mul, zero_mul]
        · push Not at hdist_lt
          have hj0 := thmAngularBump_eventuallyEq_zero hδ₁_pos hδ₁_lt₂ hδ₂_lt_pi2 ψ₀ p.2
            (hdist_lt.trans hε_lt₁)
          filter_upwards [continuous_snd.continuousAt.eventually hj0] with q hqj
          dsimp only [χ, ψ₀]; rw [hqj, mul_zero, zero_mul]
    obtain ⟨h0r, h0rr, h0p, h0pp⟩ := partials_zero_of_eventuallyEq_zero (hev0 _)
    obtain ⟨h2r, h2rr, h2p, h2pp⟩ := partials_zero_of_eventuallyEq_zero (hev0 _)
    have hL0_F0 : hopfGen0 μ a b F₀ p = 0 := by rw [hopfGen0_apply, h0r, h0p]; ring
    have hL0_F2 : hopfGen0 μ a b F₂ p = 0 := by rw [hopfGen0_apply, h2r, h2p]; ring
    have hL2_F0 : hopfGen2 F₀ p = 0 := by rw [hopfGen2_apply, h0r, h0rr, h0pp]; ring
    have hL2_F2 : hopfGen2 F₂ p = 0 := by rw [hopfGen2_apply, h2r, h2rr, h2pp]; ring
    have hCL0_nn : 0 ≤ C_L0 := by dsimp only [C_L0]; positivity
    have hCL2_nn : 0 ≤ C_L2 := by dsimp only [C_L2]; positivity
    have hC_Q_le : C_Q ≤ K₁ := by dsimp only [K₁]; linarith only [hCL0_nn]
    have hK2_ge : (a ^ 2 + b ^ 2) / (2 * μ * a) ≤ K₂ := by
      dsimp only [K₂]; linarith only [hlam2_le, hCL0_nn, hCL2_nn]
    refine ⟨?_, ?_, ?_⟩
    · rw [hL0_F0, zero_sub, abs_neg]
      exact hQ_bd.trans (mul_le_mul_of_nonneg_right hC_Q_le (by positivity))
    · rw [hL0_F2, hL2_F0, add_zero, zero_sub, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ (a ^ 2 + b ^ 2) / (2 * μ * a))]
      exact hK2_ge
    · rw [hL2_F2, abs_zero]; exact hK₃_pos.le

end Papers.arxiv_2312_03962

end
