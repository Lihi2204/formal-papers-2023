module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, Kaushik
   Srinivasan, and James C. McWilliams, "The High-Frequency and Rare Events Barriers to Neural
   Closures of Atmospheric Dynamics", arXiv:2305.04331 (v3), https://arxiv.org/abs/2305.04331.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Papers.arxiv_2305_04331.Lorenz80

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Attractor Lobe Geometry, Zero-Crossing Transitions, and Sojourn Tail Regimes

This module formalizes the geometric lobe partition of the rotational state space
`EuclideanSpace ℝ (Fin 3)` for the 1980 Lorenz atmospheric primitive-equation truncation, the
grey-zone fast-oscillation filter on significant local extrema, intermediate zero-crossing lobe
transition instants, and the contrast between unbounded exponential sojourn tails in the
high-low-frequency (HLF) regime and bounded-barrier sojourn distributions in the slow chaotic
regime:

1. **Lobe sets, separating plane, and sign-reflection duality**: right lobe `{y | yb < y 2}`,
   left lobe `{y | y 2 < -yb}`, fast-oscillation grey zone `{y | |y 2| < yb}`, separating plane
   `{y | y 2 = 0}`, the HLF lobe threshold `hlfLobeThreshold = 1 / 5`, openness, pairwise
   disjointness, and isometric involution duality under `(y₀, y₁, y₂) ↦ (y₀, -y₁, -y₂)`.
2. **Significant lobe extrema and grey-zone fast-burst immunity**: right-lobe local maxima
   `IsRightLobeMax`, left-lobe local minima `IsLeftLobeMin`, immunity of grey-zone trajectories to
   false transition extrema, and a smooth fast-oscillation witness `greyZoneFastBurst` crossing
   `y 2 = 0` infinitely often inside `greyZone yb` while triggering zero significant lobe extrema.
3. **Intermediate zero-crossing transition instants**: compactness and nonemptiness of the zero set
   between opposite-lobe visits, strict interior placement and pre-crossing sign preservation of the
   first zero crossing `firstTransitionZero`, and a smooth witness `sameLobeDoublePeak` showing that
   consecutive `IsRightLobeMax` instants need not cross zero.
4. **Sojourn durations and exponential vs bounded-barrier tails**: inter-transition sojourn times
   `sojournDuration`, telescoping cumulative duration identities, the exponential sojourn fit
   `expSojournFit` with HLF parameters `hlfExpFitA = 2292` and `hlfExpFitB = -605 / 10000`, strict
   positivity of tail integrals over `(T, ∞)` for arbitrarily large `T`, and vanishing tail mass
   above `slowChaosBarrierDays = 60` for bounded-support sojourn densities.

## Main declarations

- `Papers.arxiv_2305_04331.hlfLobeThreshold`, `Papers.arxiv_2305_04331.lowerLobeThreshold`,
  `Papers.arxiv_2305_04331.rightLobe`, `Papers.arxiv_2305_04331.leftLobe`,
  `Papers.arxiv_2305_04331.greyZone`,
  `Papers.arxiv_2305_04331.separatingPlane`,
  `Papers.arxiv_2305_04331.lobeInvolution_mem_rightLobe_iff`,
  `Papers.arxiv_2305_04331.image_lobeInvolution_rightLobe`,
  `Papers.arxiv_2305_04331.image_lobeInvolution_leftLobe`,
  `Papers.arxiv_2305_04331.image_lobeInvolution_greyZone`,
  `Papers.arxiv_2305_04331.image_lobeInvolution_separatingPlane`.
- `Papers.arxiv_2305_04331.IsRightLobeMax`, `Papers.arxiv_2305_04331.IsLeftLobeMin`,
  `Papers.arxiv_2305_04331.greyZone_burst_immunity`,
  `Papers.arxiv_2305_04331.greyZoneFastBurst`,
  `Papers.arxiv_2305_04331.greyZoneFastBurstTrajectory`.
- `Papers.arxiv_2305_04331.firstTransitionZero`,
  `Papers.arxiv_2305_04331.right_to_left_firstTransitionZero_spec`,
  `Papers.arxiv_2305_04331.left_to_right_firstTransitionZero_spec`,
  `Papers.arxiv_2305_04331.firstTransitionZero_of_isRightLobeMax_to_isLeftLobeMin`,
  `Papers.arxiv_2305_04331.firstTransitionZero_of_isLeftLobeMin_to_isRightLobeMax`,
  `Papers.arxiv_2305_04331.sameLobeDoublePeak`,
  `Papers.arxiv_2305_04331.exists_consecutive_isRightLobeMax_without_zero_crossing`.
- `Papers.arxiv_2305_04331.sojournDuration`,
  `Papers.arxiv_2305_04331.sum_range_sojournDuration`,
  `Papers.arxiv_2305_04331.expSojournFit`, `Papers.arxiv_2305_04331.hlfExpFitA`,
  `Papers.arxiv_2305_04331.hlfExpFitB`,
  `Papers.arxiv_2305_04331.slowChaosBarrierDays`,
  `Papers.arxiv_2305_04331.integral_expSojournFit_Ioi`,
  `Papers.arxiv_2305_04331.integral_expSojournFit_Ioi_pos`,
  `Papers.arxiv_2305_04331.integral_hlfExpSojournFit_Ioi_pos`,
  `Papers.arxiv_2305_04331.integral_Ioi_eq_zero_of_eq_zero_of_gt`,
  `Papers.arxiv_2305_04331.withDensity_Iic_eq_ofReal_integral_of_support_Iic`.

## Source correspondence

Formalizes the lobe-transition protocol and sojourn-time analysis of `arXiv:2305.04331v3`
(`L80_arXiv_v3.tex`):
- **Section III ("Irregular transitions, rare events and learning consequences",
  `\label{Sec_slow_erg}`)**:
  `hlfLobeThreshold`, `lowerLobeThreshold`, `rightLobe`, `leftLobe`, `greyZone`, `separatingPlane`,
  `image_lobeInvolution_rightLobe`, `image_lobeInvolution_leftLobe`,
  `image_lobeInvolution_greyZone`, `image_lobeInvolution_separatingPlane`, `IsRightLobeMax`,
  `IsLeftLobeMin`, `greyZone_burst_immunity`, `greyZoneFastBurst`, `firstTransitionZero`,
  `right_to_left_firstTransitionZero_spec`, `left_to_right_firstTransitionZero_spec`,
  `sameLobeDoublePeak`, `sojournDuration`.
- **Figure 4 caption & sojourn-tail comparison (`\label{Fig_sojourn}`)**:
  `expSojournFit`, `hlfExpFitA`, `hlfExpFitB`, `slowChaosBarrierDays`,
  `strictAnti_expSojournFit`, `tendsto_expSojournFit_atTop`, `integral_expSojournFit_Ioi`,
  `integral_expSojournFit_Ioi_pos`, `integral_hlfExpSojournFit_Ioi_pos`,
  `integral_Ioi_eq_zero_of_eq_zero_of_gt`, `withDensity_Iic_eq_ofReal_integral_of_support_Iic`,
  `slowChaos_vs_hlf_tail_dichotomy`.
-/

@[expose] public section

namespace Papers.arxiv_2305_04331

/-! ### 1. Lobe Sets, Fast-Oscillation Grey Zone, and Sign-Reflection Duality -/

/-- Upper mode-3 lobe threshold `y_b = 1 / 5` (`0.2`) separating right-lobe visits from fast
inertia-gravity wave oscillations near `y_3 = 0` in the high-low-frequency regime. -/
noncomputable def hlfLobeThreshold : ℝ := 1 / 5

lemma hlfLobeThreshold_def : hlfLobeThreshold = 1 / 5 := rfl

/-- The canonical high-low-frequency lobe threshold `1 / 5` is strictly positive. -/
theorem hlfLobeThreshold_pos : 0 < hlfLobeThreshold := by
  norm_num [hlfLobeThreshold]

/-- The canonical high-low-frequency lobe threshold `1 / 5` is nonnegative. -/
theorem hlfLobeThreshold_nonneg : 0 ≤ hlfLobeThreshold :=
  hlfLobeThreshold_pos.le

/-- Symmetric lower mode-3 lobe threshold `y_a = -y_b` associated with an upper threshold `yb`. -/
def lowerLobeThreshold (yb : ℝ) : ℝ := -yb

lemma lowerLobeThreshold_def (yb : ℝ) : lowerLobeThreshold yb = -yb := rfl

@[simp, grind =]
lemma lowerLobeThreshold_apply (yb : ℝ) : lowerLobeThreshold yb = -yb := rfl

/-- For a strictly positive upper threshold `yb`, the symmetric lower threshold `-yb` is strictly
negative and strictly below `yb`. -/
theorem lowerLobeThreshold_lt_self {yb : ℝ} (hyb : 0 < yb) :
    lowerLobeThreshold yb < 0 ∧ lowerLobeThreshold yb < yb := by
  simp only [lowerLobeThreshold_apply]
  exact ⟨neg_lt_zero.mpr hyb, by linarith⟩

/-- Right attractor lobe `{y | yb < y 2}` in rotational mode space `EuclideanSpace ℝ (Fin 3)`,
where coordinate index `2` represents the third rotational mode `y_3`. -/
def rightLobe (yb : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | yb < y 2}

lemma rightLobe_def (yb : ℝ) : rightLobe yb = {y | yb < y 2} := rfl

@[simp, grind =]
lemma mem_rightLobe_iff {yb : ℝ} {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ rightLobe yb ↔ yb < y 2 := Iff.rfl

/-- Left attractor lobe `{y | y 2 < -yb}` in rotational mode space `EuclideanSpace ℝ (Fin 3)`. -/
def leftLobe (yb : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 2 < -yb}

lemma leftLobe_def (yb : ℝ) : leftLobe yb = {y | y 2 < -yb} := rfl

@[simp, grind =]
lemma mem_leftLobe_iff {yb : ℝ} {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ leftLobe yb ↔ y 2 < -yb := Iff.rfl

lemma mem_leftLobe_iff_lowerLobeThreshold {yb : ℝ} {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ leftLobe yb ↔ y 2 < lowerLobeThreshold yb := Iff.rfl

/-- Fast-oscillation grey zone `{y | |y 2| < yb}` bounding high-frequency bursts across `y 2 = 0`
between the left and right attractor lobes. -/
def greyZone (yb : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | |y 2| < yb}

lemma greyZone_def (yb : ℝ) : greyZone yb = {y | |y 2| < yb} := rfl

@[simp, grind =]
lemma mem_greyZone_iff {yb : ℝ} {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ greyZone yb ↔ |y 2| < yb := Iff.rfl

/-- Membership in `greyZone yb` is equivalent to the third rotational coordinate `y 2` lying in the
open interval `Set.Ioo (-yb) yb`. -/
theorem mem_greyZone_iff_Ioo {yb : ℝ} {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ greyZone yb ↔ y 2 ∈ Set.Ioo (-yb) yb := by
  rw [mem_greyZone_iff, abs_lt, Set.mem_Ioo]

/-- Separating plane `{y | y 2 = 0}` dividing positive and negative values of the third rotational
mode in `EuclideanSpace ℝ (Fin 3)`. -/
def separatingPlane : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 2 = 0}

lemma separatingPlane_def : separatingPlane = {y | y 2 = 0} := rfl

@[simp, grind =]
lemma mem_separatingPlane_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ separatingPlane ↔ y 2 = 0 := Iff.rfl

/-- The right lobe `rightLobe yb` is an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_rightLobe (yb : ℝ) : IsOpen (rightLobe yb) :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)

/-- The left lobe `leftLobe yb` is an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_leftLobe (yb : ℝ) : IsOpen (leftLobe yb) :=
  isOpen_lt (PiLp.continuous_apply 2 _ 2) continuous_const

/-- The grey zone `greyZone yb` is an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_greyZone (yb : ℝ) : IsOpen (greyZone yb) :=
  isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 2)) continuous_const

/-- The separating plane `separatingPlane` is a closed subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_separatingPlane : IsClosed separatingPlane :=
  isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const

/-- The right lobe `rightLobe yb` is nonempty for every real threshold `yb`. -/
theorem rightLobe_nonempty (yb : ℝ) : (rightLobe yb).Nonempty :=
  ⟨WithLp.toLp 2 ![0, 0, yb + 1], by simp⟩

/-- The left lobe `leftLobe yb` is nonempty for every real threshold `yb`. -/
theorem leftLobe_nonempty (yb : ℝ) : (leftLobe yb).Nonempty :=
  ⟨WithLp.toLp 2 ![0, 0, -yb - 1], by simp⟩

/-- For a positive threshold `0 < yb`, the grey zone `greyZone yb` is nonempty and contains the
origin. -/
theorem greyZone_nonempty {yb : ℝ} (hyb : 0 < yb) : (greyZone yb).Nonempty :=
  ⟨0, by simpa using hyb⟩

/-- For a nonpositive threshold `yb ≤ 0`, the grey zone `greyZone yb` is empty. -/
theorem greyZone_eq_empty_of_nonpos {yb : ℝ} (hyb : yb ≤ 0) : greyZone yb = ∅ := by
  ext y
  simp only [mem_greyZone_iff, Set.mem_empty_iff_false, iff_false, not_lt]
  exact hyb.trans (abs_nonneg _)

/-- For `0 ≤ yb`, the right lobe `rightLobe yb` and left lobe `leftLobe yb` are disjoint. -/
theorem disjoint_rightLobe_leftLobe {yb : ℝ} (hyb : 0 ≤ yb) :
    Disjoint (rightLobe yb) (leftLobe yb) := by
  rw [Set.disjoint_left]
  intro y hr hl
  rw [mem_rightLobe_iff] at hr
  rw [mem_leftLobe_iff] at hl
  linarith

/-- The right lobe `rightLobe yb` and grey zone `greyZone yb` are disjoint for every `yb : ℝ`. -/
theorem disjoint_rightLobe_greyZone (yb : ℝ) :
    Disjoint (rightLobe yb) (greyZone yb) := by
  rw [Set.disjoint_left]
  intro y hr hg
  rw [mem_rightLobe_iff] at hr
  rw [mem_greyZone_iff] at hg
  linarith [le_abs_self (y 2)]

/-- The left lobe `leftLobe yb` and grey zone `greyZone yb` are disjoint for every `yb : ℝ`. -/
theorem disjoint_leftLobe_greyZone (yb : ℝ) :
    Disjoint (leftLobe yb) (greyZone yb) := by
  rw [Set.disjoint_left]
  intro y hl hg
  rw [mem_leftLobe_iff] at hl
  rw [mem_greyZone_iff] at hg
  linarith [neg_abs_le (y 2)]

/-- For `0 ≤ yb`, `rightLobe yb`, `leftLobe yb`, and `greyZone yb` are mutually disjoint. -/
theorem pairwise_disjoint_lobes_greyZone {yb : ℝ} (hyb : 0 ≤ yb) :
    Disjoint (rightLobe yb) (leftLobe yb) ∧
      Disjoint (rightLobe yb) (greyZone yb) ∧
      Disjoint (leftLobe yb) (greyZone yb) :=
  ⟨disjoint_rightLobe_leftLobe hyb, disjoint_rightLobe_greyZone yb, disjoint_leftLobe_greyZone yb⟩

/-- For `0 < yb`, the separating plane `{y | y 2 = 0}` lies strictly inside `greyZone yb`. -/
theorem separatingPlane_subset_greyZone {yb : ℝ} (hyb : 0 < yb) :
    separatingPlane ⊆ greyZone yb := by
  intro y hy
  rw [mem_separatingPlane_iff] at hy
  simp [hy, hyb]

/-- `lobeInvolution` maps a state into `rightLobe yb` if and only if the original state belongs to
`leftLobe yb`. -/
theorem lobeInvolution_mem_rightLobe_iff {yb : ℝ} {y : EuclideanSpace ℝ (Fin 3)} :
    lobeInvolution y ∈ rightLobe yb ↔ y ∈ leftLobe yb := by
  rw [mem_rightLobe_iff, lobeInvolution_apply_two, mem_leftLobe_iff]
  constructor <;> intro h <;> linarith

/-- `lobeInvolution` maps a state into `leftLobe yb` if and only if the original state belongs to
`rightLobe yb`. -/
theorem lobeInvolution_mem_leftLobe_iff {yb : ℝ} {y : EuclideanSpace ℝ (Fin 3)} :
    lobeInvolution y ∈ leftLobe yb ↔ y ∈ rightLobe yb := by
  rw [mem_leftLobe_iff, lobeInvolution_apply_two, mem_rightLobe_iff]
  constructor <;> intro h <;> linarith

/-- `lobeInvolution` preserves membership in `greyZone yb`. -/
theorem lobeInvolution_mem_greyZone_iff {yb : ℝ} {y : EuclideanSpace ℝ (Fin 3)} :
    lobeInvolution y ∈ greyZone yb ↔ y ∈ greyZone yb := by
  rw [mem_greyZone_iff, lobeInvolution_apply_two, abs_neg, mem_greyZone_iff]

/-- `lobeInvolution` preserves membership in `separatingPlane`. -/
theorem lobeInvolution_mem_separatingPlane_iff {y : EuclideanSpace ℝ (Fin 3)} :
    lobeInvolution y ∈ separatingPlane ↔ y ∈ separatingPlane := by
  rw [mem_separatingPlane_iff, lobeInvolution_apply_two, neg_eq_zero, mem_separatingPlane_iff]

@[simp]
theorem image_lobeInvolution_rightLobe (yb : ℝ) :
    lobeInvolution '' rightLobe yb = leftLobe yb := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact lobeInvolution_mem_leftLobe_iff.mpr hx
  · intro hy
    exact ⟨lobeInvolution y, lobeInvolution_mem_rightLobe_iff.mpr hy,
      lobeInvolution_apply_lobeInvolution y⟩

@[simp]
theorem image_lobeInvolution_leftLobe (yb : ℝ) :
    lobeInvolution '' leftLobe yb = rightLobe yb := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact lobeInvolution_mem_rightLobe_iff.mpr hx
  · intro hy
    exact ⟨lobeInvolution y, lobeInvolution_mem_leftLobe_iff.mpr hy,
      lobeInvolution_apply_lobeInvolution y⟩

@[simp]
theorem image_lobeInvolution_greyZone (yb : ℝ) :
    lobeInvolution '' greyZone yb = greyZone yb := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact lobeInvolution_mem_greyZone_iff.mpr hx
  · intro hy
    exact ⟨lobeInvolution y, lobeInvolution_mem_greyZone_iff.mpr hy,
      lobeInvolution_apply_lobeInvolution y⟩

@[simp]
theorem image_lobeInvolution_separatingPlane :
    lobeInvolution '' separatingPlane = separatingPlane := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact lobeInvolution_mem_separatingPlane_iff.mpr hx
  · intro hy
    exact ⟨lobeInvolution y, lobeInvolution_mem_separatingPlane_iff.mpr hy,
      lobeInvolution_apply_lobeInvolution y⟩

/-! ### 2. Significant Lobe Extrema and Grey-Zone Fast-Burst Immunity -/

/-- A time instant `t` is a significant right-lobe local maximum of `y3 : ℝ → ℝ` above threshold
`yb` when `y3` attains a local maximum at `t` with `yb < y3 t`. -/
def IsRightLobeMax (yb : ℝ) (y3 : ℝ → ℝ) (t : ℝ) : Prop :=
  IsLocalMax y3 t ∧ yb < y3 t

lemma isRightLobeMax_def (yb : ℝ) (y3 : ℝ → ℝ) (t : ℝ) :
    IsRightLobeMax yb y3 t = (IsLocalMax y3 t ∧ yb < y3 t) := rfl

@[simp, grind =]
lemma isRightLobeMax_iff {yb : ℝ} {y3 : ℝ → ℝ} {t : ℝ} :
    IsRightLobeMax yb y3 t ↔ IsLocalMax y3 t ∧ yb < y3 t := Iff.rfl

/-- A time instant `t` is a significant left-lobe local minimum of `y3 : ℝ → ℝ` below threshold
`-yb` when `y3` attains a local minimum at `t` with `y3 t < -yb`. -/
def IsLeftLobeMin (yb : ℝ) (y3 : ℝ → ℝ) (t : ℝ) : Prop :=
  IsLocalMin y3 t ∧ y3 t < -yb

lemma isLeftLobeMin_def (yb : ℝ) (y3 : ℝ → ℝ) (t : ℝ) :
    IsLeftLobeMin yb y3 t = (IsLocalMin y3 t ∧ y3 t < -yb) := rfl

@[simp, grind =]
lemma isLeftLobeMin_iff {yb : ℝ} {y3 : ℝ → ℝ} {t : ℝ} :
    IsLeftLobeMin yb y3 t ↔ IsLocalMin y3 t ∧ y3 t < -yb := Iff.rfl

/-- Negating the scalar trajectory swaps `IsRightLobeMax` and `IsLeftLobeMin`. -/
theorem isRightLobeMax_neg_iff {yb : ℝ} {y3 : ℝ → ℝ} {t : ℝ} :
    IsRightLobeMax yb (fun s ↦ -y3 s) t ↔ IsLeftLobeMin yb y3 t := by
  simp only [isRightLobeMax_iff, isLeftLobeMin_iff]
  exact ⟨fun ⟨hloc, hgt⟩ ↦ ⟨by simpa using hloc.neg, by linarith⟩,
    fun ⟨hloc, hlt⟩ ↦ ⟨hloc.neg, by linarith⟩⟩

/-- Negating the scalar trajectory swaps `IsLeftLobeMin` and `IsRightLobeMax`. -/
theorem isLeftLobeMin_neg_iff {yb : ℝ} {y3 : ℝ → ℝ} {t : ℝ} :
    IsLeftLobeMin yb (fun s ↦ -y3 s) t ↔ IsRightLobeMax yb y3 t := by
  rw [← isRightLobeMax_neg_iff]
  simp

/-- For `0 ≤ yb`, no instant `t` can simultaneously be both a significant right-lobe maximum and a
significant left-lobe minimum. -/
theorem not_isRightLobeMax_and_isLeftLobeMin {yb : ℝ} (hyb : 0 ≤ yb) (y3 : ℝ → ℝ) (t : ℝ) :
    ¬ (IsRightLobeMax yb y3 t ∧ IsLeftLobeMin yb y3 t) := by
  rintro ⟨⟨_, hmax⟩, ⟨_, hmin⟩⟩
  linarith

/-- Any instant satisfying `|y3 t| ≤ yb` cannot be a significant right-lobe local maximum. -/
theorem not_isRightLobeMax_of_abs_le {yb : ℝ} {y3 : ℝ → ℝ} {t : ℝ} (h : |y3 t| ≤ yb) :
    ¬ IsRightLobeMax yb y3 t := by
  rintro ⟨_, hgt⟩
  linarith [le_abs_self (y3 t)]

/-- Any instant satisfying `|y3 t| ≤ yb` cannot be a significant left-lobe local minimum. -/
theorem not_isLeftLobeMin_of_abs_le {yb : ℝ} {y3 : ℝ → ℝ} {t : ℝ} (h : |y3 t| ≤ yb) :
    ¬ IsLeftLobeMin yb y3 t := by
  rintro ⟨_, hlt⟩
  linarith [neg_abs_le (y3 t)]

/-- Grey-zone fast-burst immunity: on any time set `s` throughout which `|y3 t| ≤ yb`, neither a
significant right-lobe maximum nor a significant left-lobe minimum occurs. -/
theorem greyZone_burst_immunity {yb : ℝ} {y3 : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ t ∈ s, |y3 t| ≤ yb) :
    ∀ t ∈ s, ¬ IsRightLobeMax yb y3 t ∧ ¬ IsLeftLobeMin yb y3 t :=
  fun t ht ↦ ⟨not_isRightLobeMax_of_abs_le (h t ht), not_isLeftLobeMin_of_abs_le (h t ht)⟩

/-- Concrete grey-zone oscillatory signal `t ↦ (yb / 2) * sin (ω * t)` modeling a high-frequency
burst of amplitude `yb / 2` and angular frequency `ω`. -/
noncomputable def greyZoneFastBurst (yb ω t : ℝ) : ℝ :=
  (yb / 2) * Real.sin (ω * t)

lemma greyZoneFastBurst_def (yb ω t : ℝ) :
    greyZoneFastBurst yb ω t = (yb / 2) * Real.sin (ω * t) := rfl

@[simp, grind =]
lemma greyZoneFastBurst_apply (yb ω t : ℝ) :
    greyZoneFastBurst yb ω t = (yb / 2) * Real.sin (ω * t) := rfl

/-- Rotational-space embedding `(0, 0, (yb / 2) * sin (ω * t))` of `greyZoneFastBurst`. -/
noncomputable def greyZoneFastBurstTrajectory (yb ω t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, greyZoneFastBurst yb ω t]

lemma greyZoneFastBurstTrajectory_def (yb ω t : ℝ) :
    greyZoneFastBurstTrajectory yb ω t = WithLp.toLp 2 ![0, 0, greyZoneFastBurst yb ω t] := rfl

@[simp, grind =]
lemma greyZoneFastBurstTrajectory_apply_two (yb ω t : ℝ) :
    greyZoneFastBurstTrajectory yb ω t 2 = greyZoneFastBurst yb ω t := rfl

/-- `greyZoneFastBurst yb ω` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_greyZoneFastBurst (yb ω : ℝ) :
    ContDiff ℝ ⊤ (greyZoneFastBurst yb ω) :=
  contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- For `0 < yb`, `greyZoneFastBurst yb ω` stays strictly within `(-yb, yb)` at all times, so its
rotational trajectory stays strictly inside `greyZone yb`. -/
theorem greyZoneFastBurst_mem_greyZone {yb : ℝ} (hyb : 0 < yb) (ω t : ℝ) :
    |greyZoneFastBurst yb ω t| < yb ∧ greyZoneFastBurstTrajectory yb ω t ∈ greyZone yb := by
  have habs : |greyZoneFastBurst yb ω t| < yb := by
    rw [greyZoneFastBurst_apply, abs_mul, abs_of_pos (half_pos hyb)]
    have hsin : |Real.sin (ω * t)| ≤ 1 := Real.abs_sin_le_one (ω * t)
    have hle : yb / 2 * |Real.sin (ω * t)| ≤ yb / 2 * 1 :=
      mul_le_mul_of_nonneg_left hsin (half_pos hyb).le
    linarith
  exact ⟨habs, habs⟩

/-- For `ω ≠ 0`, `greyZoneFastBurst yb ω` crosses zero at every integer half-period instant
`(k : ℝ) * π / ω`. -/
theorem greyZoneFastBurst_zero_at_int_mul_pi_div (yb : ℝ) {ω : ℝ} (hω : ω ≠ 0) (k : ℤ) :
    greyZoneFastBurst yb ω ((k : ℝ) * Real.pi / ω) = 0 := by
  rw [greyZoneFastBurst_apply, mul_div_cancel₀ _ hω, Real.sin_int_mul_pi, mul_zero]

/-- For `0 < yb` and `ω ≠ 0`, `greyZoneFastBurst yb ω` crosses `y_3 = 0` infinitely often while
remaining strictly inside `greyZone yb` and triggering zero significant lobe extrema. -/
theorem greyZoneFastBurst_infinite_zeros_without_lobe_extrema {yb ω : ℝ}
    (hyb : 0 < yb) (hω : ω ≠ 0) :
    (∀ k : ℤ, greyZoneFastBurst yb ω ((k : ℝ) * Real.pi / ω) = 0) ∧
      {t : ℝ | greyZoneFastBurst yb ω t = 0}.Infinite ∧
      (∀ t : ℝ, greyZoneFastBurstTrajectory yb ω t ∈ greyZone yb) ∧
      (∀ t : ℝ, ¬ IsRightLobeMax yb (greyZoneFastBurst yb ω) t ∧
        ¬ IsLeftLobeMin yb (greyZoneFastBurst yb ω) t) := by
  refine ⟨greyZoneFastBurst_zero_at_int_mul_pi_div yb hω, ?_,
    fun t ↦ (greyZoneFastBurst_mem_greyZone hyb ω t).2, ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ ↦ (k : ℝ) * Real.pi / ω) ?_
      (fun k ↦ greyZoneFastBurst_zero_at_int_mul_pi_div yb hω k)
    intro j k hjk
    have hmul : (j : ℝ) * Real.pi = (k : ℝ) * Real.pi :=
      (div_left_inj₀ hω).mp hjk
    exact Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hmul)
  · intro t
    exact greyZone_burst_immunity
      (s := Set.univ) (fun s _ ↦ (greyZoneFastBurst_mem_greyZone hyb ω s).1.le) t trivial

/-! ### 3. Intermediate Zero-Crossing Transition Instants -/

/-- First zero-crossing instant of `y3 : ℝ → ℝ` on `[t₁, t₂]`, defined as the infimum of the closed
subset `{τ ∈ Set.Icc t₁ t₂ | y3 τ = 0}`. -/
noncomputable def firstTransitionZero (y3 : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  sInf {τ ∈ Set.Icc t₁ t₂ | y3 τ = 0}

lemma firstTransitionZero_def (y3 : ℝ → ℝ) (t₁ t₂ : ℝ) :
    firstTransitionZero y3 t₁ t₂ = sInf {τ ∈ Set.Icc t₁ t₂ | y3 τ = 0} := rfl

@[simp]
lemma firstTransitionZero_neg (y3 : ℝ → ℝ) (t₁ t₂ : ℝ) :
    firstTransitionZero (fun s ↦ -y3 s) t₁ t₂ = firstTransitionZero y3 t₁ t₂ := by
  simp [firstTransitionZero_def]

/-- The zero set `{τ ∈ Set.Icc t₁ t₂ | y3 τ = 0}` is bounded below by `t₁`. -/
theorem bddBelow_transitionZeros (y3 : ℝ → ℝ) (t₁ t₂ : ℝ) :
    BddBelow {τ ∈ Set.Icc t₁ t₂ | y3 τ = 0} :=
  ⟨t₁, fun _ hτ ↦ hτ.1.1⟩

/-- If `y3` is continuous on `Set.Icc t₁ t₂`, then `{τ ∈ Set.Icc t₁ t₂ | y3 τ = 0}` is closed and
compact. -/
theorem isCompact_transitionZeros {y3 : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hcont : ContinuousOn y3 (Set.Icc t₁ t₂)) :
    IsCompact {τ ∈ Set.Icc t₁ t₂ | y3 τ = 0} := by
  have heq : {τ ∈ Set.Icc t₁ t₂ | y3 τ = 0} = Set.Icc t₁ t₂ ∩ y3 ⁻¹' {0} := by
    ext τ
    simp
  rw [heq]
  exact isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left

/-- For a continuous signal `y3` on `[t₁, t₂]` starting in the right lobe (`yb < y3 t₁`) and
ending in the left lobe (`y3 t₂ < -yb`) with `0 ≤ yb`, the zero set on `[t₁, t₂]` is nonempty and
compact. -/
theorem nonempty_and_isCompact_transitionZeros_of_right_to_left {yb t₁ t₂ : ℝ} {y3 : ℝ → ℝ}
    (ht : t₁ < t₂) (hyb : 0 ≤ yb) (hcont : ContinuousOn y3 (Set.Icc t₁ t₂))
    (h₁ : yb < y3 t₁) (h₂ : y3 t₂ < -yb) :
    {τ ∈ Set.Icc t₁ t₂ | y3 τ = 0}.Nonempty ∧ IsCompact {τ ∈ Set.Icc t₁ t₂ | y3 τ = 0} := by
  refine ⟨?_, isCompact_transitionZeros hcont⟩
  have hmem : (0 : ℝ) ∈ Set.Icc (y3 t₂) (y3 t₁) := ⟨by linarith, by linarith⟩
  rcases intermediate_value_Icc' ht.le hcont hmem with ⟨τ, hτIcc, hτ0⟩
  exact ⟨τ, hτIcc, hτ0⟩

/-- Right-to-left lobe transition theorem: if `ContinuousOn y3 (Set.Icc t₁ t₂)` with `t₁ < t₂`,
`0 ≤ yb`, `yb < y3 t₁`, and `y3 t₂ < -yb`, then `firstTransitionZero y3 t₁ t₂` lies strictly in
`Set.Ioo t₁ t₂`, is a zero of `y3`, and `y3` remains strictly positive on
`Set.Ico t₁ (firstTransitionZero y3 t₁ t₂)`. -/
theorem right_to_left_firstTransitionZero_spec {yb t₁ t₂ : ℝ} {y3 : ℝ → ℝ}
    (ht : t₁ < t₂) (hyb : 0 ≤ yb) (hcont : ContinuousOn y3 (Set.Icc t₁ t₂))
    (h₁ : yb < y3 t₁) (h₂ : y3 t₂ < -yb) :
    firstTransitionZero y3 t₁ t₂ ∈ Set.Ioo t₁ t₂ ∧
      y3 (firstTransitionZero y3 t₁ t₂) = 0 ∧
      ∀ s ∈ Set.Ico t₁ (firstTransitionZero y3 t₁ t₂), 0 < y3 s := by
  obtain ⟨hne, hcomp⟩ :=
    nonempty_and_isCompact_transitionZeros_of_right_to_left ht hyb hcont h₁ h₂
  have hmem : firstTransitionZero y3 t₁ t₂ ∈ {τ ∈ Set.Icc t₁ t₂ | y3 τ = 0} :=
    hcomp.isClosed.csInf_mem hne (bddBelow_transitionZeros y3 t₁ t₂)
  rcases hmem with ⟨⟨hge, hle⟩, hzero⟩
  have hgt : t₁ < firstTransitionZero y3 t₁ t₂ := by
    refine lt_of_le_of_ne hge ?_
    intro heq
    rw [← heq] at hzero
    linarith
  have hlt : firstTransitionZero y3 t₁ t₂ < t₂ := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    rw [heq] at hzero
    linarith
  refine ⟨⟨hgt, hlt⟩, hzero, ?_⟩
  intro s ⟨hs₁, hs₂⟩
  by_contra hnotpos
  push Not at hnotpos
  have hsub : Set.Icc t₁ s ⊆ Set.Icc t₁ t₂ :=
    Set.Icc_subset_Icc_right (hs₂.le.trans hle)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (y3 s) (y3 t₁) := ⟨hnotpos, by linarith⟩
  rcases intermediate_value_Icc' hs₁ (hcont.mono hsub) hmem0 with ⟨u, huIcc, hu0⟩
  have huS : u ∈ {τ ∈ Set.Icc t₁ t₂ | y3 τ = 0} := ⟨hsub huIcc, hu0⟩
  have hinf_le : firstTransitionZero y3 t₁ t₂ ≤ u :=
    csInf_le (bddBelow_transitionZeros y3 t₁ t₂) huS
  linarith [huIcc.2]

/-- Specialization of `right_to_left_firstTransitionZero_spec` to a significant right-lobe local
maximum at `t₁` followed by a significant left-lobe local minimum at `t₂`. -/
theorem firstTransitionZero_of_isRightLobeMax_to_isLeftLobeMin {yb t₁ t₂ : ℝ} {y3 : ℝ → ℝ}
    (ht : t₁ < t₂) (hyb : 0 ≤ yb) (hcont : ContinuousOn y3 (Set.Icc t₁ t₂))
    (hmax : IsRightLobeMax yb y3 t₁) (hmin : IsLeftLobeMin yb y3 t₂) :
    firstTransitionZero y3 t₁ t₂ ∈ Set.Ioo t₁ t₂ ∧
      y3 (firstTransitionZero y3 t₁ t₂) = 0 ∧
      ∀ s ∈ Set.Ico t₁ (firstTransitionZero y3 t₁ t₂), 0 < y3 s :=
  right_to_left_firstTransitionZero_spec ht hyb hcont hmax.2 hmin.2

/-- For a continuous signal `y3` on `[t₁, t₂]` starting in the left lobe (`y3 t₁ < -yb`) and
ending in the right lobe (`yb < y3 t₂`) with `0 ≤ yb`, the zero set on `[t₁, t₂]` is nonempty and
compact. -/
theorem nonempty_and_isCompact_transitionZeros_of_left_to_right {yb t₁ t₂ : ℝ} {y3 : ℝ → ℝ}
    (ht : t₁ < t₂) (hyb : 0 ≤ yb) (hcont : ContinuousOn y3 (Set.Icc t₁ t₂))
    (h₁ : y3 t₁ < -yb) (h₂ : yb < y3 t₂) :
    {τ ∈ Set.Icc t₁ t₂ | y3 τ = 0}.Nonempty ∧ IsCompact {τ ∈ Set.Icc t₁ t₂ | y3 τ = 0} := by
  refine ⟨?_, isCompact_transitionZeros hcont⟩
  have hmem : (0 : ℝ) ∈ Set.Icc (y3 t₁) (y3 t₂) := ⟨by linarith, by linarith⟩
  rcases intermediate_value_Icc ht.le hcont hmem with ⟨τ, hτIcc, hτ0⟩
  exact ⟨τ, hτIcc, hτ0⟩

/-- Left-to-right lobe transition theorem: if `ContinuousOn y3 (Set.Icc t₁ t₂)` with `t₁ < t₂`,
`0 ≤ yb`, `y3 t₁ < -yb`, and `yb < y3 t₂`, then `firstTransitionZero y3 t₁ t₂` lies strictly in
`Set.Ioo t₁ t₂`, is a zero of `y3`, and `y3` remains strictly negative on
`Set.Ico t₁ (firstTransitionZero y3 t₁ t₂)`. -/
theorem left_to_right_firstTransitionZero_spec {yb t₁ t₂ : ℝ} {y3 : ℝ → ℝ}
    (ht : t₁ < t₂) (hyb : 0 ≤ yb) (hcont : ContinuousOn y3 (Set.Icc t₁ t₂))
    (h₁ : y3 t₁ < -yb) (h₂ : yb < y3 t₂) :
    firstTransitionZero y3 t₁ t₂ ∈ Set.Ioo t₁ t₂ ∧
      y3 (firstTransitionZero y3 t₁ t₂) = 0 ∧
      ∀ s ∈ Set.Ico t₁ (firstTransitionZero y3 t₁ t₂), y3 s < 0 := by
  have hneg := right_to_left_firstTransitionZero_spec (y3 := fun s ↦ -y3 s)
    ht hyb hcont.neg (by linarith) (by linarith)
  rw [firstTransitionZero_neg] at hneg
  exact ⟨hneg.1, neg_eq_zero.mp hneg.2.1, fun s hs ↦ neg_pos.mp (hneg.2.2 s hs)⟩

/-- Specialization of `left_to_right_firstTransitionZero_spec` to a significant left-lobe local
minimum at `t₁` followed by a significant right-lobe local maximum at `t₂`. -/
theorem firstTransitionZero_of_isLeftLobeMin_to_isRightLobeMax {yb t₁ t₂ : ℝ} {y3 : ℝ → ℝ}
    (ht : t₁ < t₂) (hyb : 0 ≤ yb) (hcont : ContinuousOn y3 (Set.Icc t₁ t₂))
    (hmin : IsLeftLobeMin yb y3 t₁) (hmax : IsRightLobeMax yb y3 t₂) :
    firstTransitionZero y3 t₁ t₂ ∈ Set.Ioo t₁ t₂ ∧
      y3 (firstTransitionZero y3 t₁ t₂) = 0 ∧
      ∀ s ∈ Set.Ico t₁ (firstTransitionZero y3 t₁ t₂), y3 s < 0 :=
  left_to_right_firstTransitionZero_spec ht hyb hcont hmin.2 hmax.2

/-- Smooth trajectory `t ↦ yb + 2 + cos t` exhibiting consecutive right-lobe local maxima at
`t₁ = 0` and `t₂ = 2π` while staying strictly above `yb` throughout `[0, 2π]`. -/
noncomputable def sameLobeDoublePeak (yb t : ℝ) : ℝ :=
  yb + 2 + Real.cos t

lemma sameLobeDoublePeak_def (yb t : ℝ) :
    sameLobeDoublePeak yb t = yb + 2 + Real.cos t := rfl

@[simp, grind =]
lemma sameLobeDoublePeak_apply (yb t : ℝ) :
    sameLobeDoublePeak yb t = yb + 2 + Real.cos t := rfl

/-- `sameLobeDoublePeak yb` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_sameLobeDoublePeak (yb : ℝ) :
    ContDiff ℝ ⊤ (sameLobeDoublePeak yb) :=
  contDiff_const.add Real.contDiff_cos

/-- `sameLobeDoublePeak yb` stays strictly above `yb` for all `t : ℝ`. -/
theorem gt_threshold_sameLobeDoublePeak (yb t : ℝ) :
    yb < sameLobeDoublePeak yb t := by
  rw [sameLobeDoublePeak_apply]
  linarith [Real.neg_one_le_cos t]

/-- `sameLobeDoublePeak yb` attains significant right-lobe local maxima at `0` and `2π`, has no
local maxima strictly between `0` and `2π`, and for `0 ≤ yb` never vanishes on `[0, 2π]`. -/
theorem sameLobeDoublePeak_consecutive_maxima_no_zero {yb : ℝ} (hyb : 0 ≤ yb) :
    0 < 2 * Real.pi ∧
      IsRightLobeMax yb (sameLobeDoublePeak yb) 0 ∧
      IsRightLobeMax yb (sameLobeDoublePeak yb) (2 * Real.pi) ∧
      (∀ t ∈ Set.Ioo 0 (2 * Real.pi), ¬ IsRightLobeMax yb (sameLobeDoublePeak yb) t) ∧
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), yb < sameLobeDoublePeak yb t ∧
        sameLobeDoublePeak yb t ≠ 0) := by
  refine ⟨Real.two_pi_pos, ?_, ?_, ?_, ?_⟩
  · refine ⟨Filter.Eventually.of_forall fun t ↦ ?_, gt_threshold_sameLobeDoublePeak yb 0⟩
    simp only [sameLobeDoublePeak_apply, Real.cos_zero]
    linarith [Real.cos_le_one t]
  · refine ⟨Filter.Eventually.of_forall fun t ↦ ?_,
      gt_threshold_sameLobeDoublePeak yb (2 * Real.pi)⟩
    simp only [sameLobeDoublePeak_apply, Real.cos_two_pi]
    linarith [Real.cos_le_one t]
  · intro t ⟨ht0, ht2pi⟩ ⟨hloc, _⟩
    have hderiv : HasDerivAt (sameLobeDoublePeak yb) (-Real.sin t) t :=
      (Real.hasDerivAt_cos t).const_add (yb + 2)
    have hsin0 : Real.sin t = 0 := neg_eq_zero.mp (hloc.hasDerivAt_eq_zero hderiv)
    have htpi : t = Real.pi := by
      rcases lt_trichotomy t Real.pi with hlt | rfl | hgt
      · exact absurd hsin0 (Real.sin_pos_of_pos_of_lt_pi ht0 hlt).ne'
      · rfl
      · have hsub0 : 0 < t - Real.pi := sub_pos.mpr hgt
        have hsubpi : t - Real.pi < Real.pi := by linarith
        have hsin_neg : Real.sin t < 0 := by
          have h1 : Real.sin (t - Real.pi + Real.pi) = -Real.sin (t - Real.pi) :=
            Real.sin_add_pi (t - Real.pi)
          rw [sub_add_cancel] at h1
          rw [h1]
          exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hsub0 hsubpi)
        exact absurd hsin0 hsin_neg.ne
    rw [htpi] at hloc
    rcases Metric.eventually_nhds_iff.mp hloc with ⟨ε, hε, hball⟩
    let δ : ℝ := min (ε / 2) (Real.pi / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos Real.pi_pos)
    have hδ_lt_ε : dist (δ + Real.pi) Real.pi < ε := by
      rw [Real.dist_eq, add_sub_cancel_right, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hle := hball hδ_lt_ε
    simp only [sameLobeDoublePeak_apply, Real.cos_pi, Real.cos_add_pi] at hle
    have hcos_ge : 1 ≤ Real.cos δ := by linarith
    have hδ_le_pi : δ ≤ Real.pi := (min_le_right _ _).trans (half_le_self Real.pi_pos.le)
    have hcos_lt : Real.cos δ < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hδ_pos.le, hδ_le_pi⟩ hδ_pos
    linarith
  · intro t _
    have hgt := gt_threshold_sameLobeDoublePeak yb t
    exact ⟨hgt, by linarith⟩

/-- For any `0 ≤ yb`, there exist a smooth scalar trajectory `y3 : ℝ → ℝ` and consecutive
`IsRightLobeMax yb y3` instants `t₁ < t₂` such that `yb < y3 t` and `y3 t ≠ 0` throughout
`Set.Icc t₁ t₂`. -/
theorem exists_consecutive_isRightLobeMax_without_zero_crossing {yb : ℝ} (hyb : 0 ≤ yb) :
    ∃ (y3 : ℝ → ℝ) (t₁ t₂ : ℝ),
      ContDiff ℝ ⊤ y3 ∧ t₁ < t₂ ∧
      IsRightLobeMax yb y3 t₁ ∧ IsRightLobeMax yb y3 t₂ ∧
      (∀ t ∈ Set.Ioo t₁ t₂, ¬ IsRightLobeMax yb y3 t) ∧
      (∀ t ∈ Set.Icc t₁ t₂, yb < y3 t ∧ y3 t ≠ 0) := by
  obtain ⟨hpos, h0, h2pi, hno, hIcc⟩ := sameLobeDoublePeak_consecutive_maxima_no_zero hyb
  exact ⟨sameLobeDoublePeak yb, 0, 2 * Real.pi, contDiff_sameLobeDoublePeak yb,
    hpos, h0, h2pi, hno, hIcc⟩

/-! ### 4. Sojourn Durations and Exponential vs Bounded-Barrier Tails -/

/-- Duration `τ (k + 1) - τ k` of the `k`-th lobe sojourn between consecutive transition instants
`τ k` and `τ (k + 1)`. -/
def sojournDuration (τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  τ (k + 1) - τ k

lemma sojournDuration_def (τ : ℕ → ℝ) (k : ℕ) :
    sojournDuration τ k = τ (k + 1) - τ k := rfl

@[simp, grind =]
lemma sojournDuration_apply (τ : ℕ → ℝ) (k : ℕ) :
    sojournDuration τ k = τ (k + 1) - τ k := rfl

/-- When the transition sequence `τ` is strictly increasing, every sojourn duration is strictly
positive. -/
theorem sojournDuration_pos {τ : ℕ → ℝ} (hτ : StrictMono τ) (k : ℕ) :
    0 < sojournDuration τ k :=
  sub_pos.mpr (hτ (Nat.lt_succ_self k))

/-- When the transition sequence `τ` is monotone, every sojourn duration is nonnegative. -/
theorem sojournDuration_nonneg {τ : ℕ → ℝ} (hτ : Monotone τ) (k : ℕ) :
    0 ≤ sojournDuration τ k :=
  sub_nonneg.mpr (hτ (Nat.le_succ k))

/-- Exact telescoping identity summing the first `m` sojourn durations to the elapsed time
`τ m - τ 0`. -/
theorem sum_range_sojournDuration (τ : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, sojournDuration τ k = τ m - τ 0 :=
  Finset.sum_range_sub τ m

/-- Telescoping sum of sojourn durations across an index block `[n, m)` with `n ≤ m`. -/
theorem sum_Ico_sojournDuration (τ : ℕ → ℝ) {n m : ℕ} (hnm : n ≤ m) :
    ∑ k ∈ Finset.Ico n m, sojournDuration τ k = τ m - τ n :=
  Finset.sum_Ico_sub τ hnm

/-- Exponential lobe sojourn-time fit `t ↦ a * exp (b * t)`. -/
noncomputable def expSojournFit (a b t : ℝ) : ℝ :=
  a * Real.exp (b * t)

lemma expSojournFit_def (a b t : ℝ) :
    expSojournFit a b t = a * Real.exp (b * t) := rfl

@[simp, grind =]
lemma expSojournFit_apply (a b t : ℝ) :
    expSojournFit a b t = a * Real.exp (b * t) := rfl

/-- Amplitude parameter `a = 2292` of the 500-year HLF lobe sojourn exponential fit. -/
def hlfExpFitA : ℝ := 2292

lemma hlfExpFitA_def : hlfExpFitA = 2292 := rfl

/-- `hlfExpFitA` is strictly positive. -/
theorem hlfExpFitA_pos : 0 < hlfExpFitA := by
  norm_num [hlfExpFitA]

/-- Exponential decay rate `b = -605 / 10000` (`-6.05 × 10⁻²` per day) of the 500-year HLF lobe
sojourn fit. -/
noncomputable def hlfExpFitB : ℝ := -605 / 10000

lemma hlfExpFitB_def : hlfExpFitB = -605 / 10000 := rfl

/-- `hlfExpFitB` is strictly negative. -/
theorem hlfExpFitB_neg : hlfExpFitB < 0 := by
  norm_num [hlfExpFitB]

/-- Empirical 60-day sojourn-duration upper barrier observed in the slow chaotic regime. -/
def slowChaosBarrierDays : ℝ := 60

lemma slowChaosBarrierDays_def : slowChaosBarrierDays = 60 := rfl

/-- `slowChaosBarrierDays` is strictly positive. -/
theorem slowChaosBarrierDays_pos : 0 < slowChaosBarrierDays := by
  norm_num [slowChaosBarrierDays]

/-- For `0 < a`, `expSojournFit a b t` is strictly positive for all `b, t : ℝ`. -/
theorem expSojournFit_pos {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    0 < expSojournFit a b t :=
  mul_pos ha (Real.exp_pos _)

/-- For `0 < a` and `b < 0`, `expSojournFit a b` is strictly decreasing on `ℝ`. -/
theorem strictAnti_expSojournFit {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    StrictAnti (expSojournFit a b) := by
  intro t₁ t₂ ht
  simp only [expSojournFit_apply]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left ht hb)) ha

/-- For `b < 0`, `expSojournFit a b t → 0` as `t → ∞`. -/
theorem tendsto_expSojournFit_atTop (a : ℝ) {b : ℝ} (hb : b < 0) :
    Filter.Tendsto (expSojournFit a b) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (b * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg hb Filter.tendsto_id)
  have hfn : expSojournFit a b = fun t : ℝ ↦ a * Real.exp (b * t) := rfl
  rw [hfn]
  simpa using hexp.const_mul a

/-- For `b < 0`, `expSojournFit a b` is integrable on the open upper ray `Set.Ioi T` for every
threshold `T : ℝ`. -/
theorem integrableOn_expSojournFit_Ioi (a : ℝ) {b : ℝ} (hb : b < 0) (T : ℝ) :
    MeasureTheory.IntegrableOn (expSojournFit a b) (Set.Ioi T) :=
  (integrableOn_exp_mul_Ioi hb T).const_mul a

/-- Exact tail integral of `expSojournFit a b` over `(T, ∞)` for `b < 0`. -/
theorem integral_expSojournFit_Ioi (a : ℝ) {b : ℝ} (hb : b < 0) (T : ℝ) :
    ∫ t in Set.Ioi T, expSojournFit a b t = (-a / b) * Real.exp (b * T) := by
  simp only [expSojournFit_apply, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hb T]
  ring

/-- For `0 < a` and `b < 0`, the tail integral of `expSojournFit a b` over `(T, ∞)` is strictly
positive for every arbitrarily large duration threshold `T : ℝ`. -/
theorem integral_expSojournFit_Ioi_pos {a b : ℝ} (ha : 0 < a) (hb : b < 0) (T : ℝ) :
    0 < ∫ t in Set.Ioi T, expSojournFit a b t := by
  rw [integral_expSojournFit_Ioi a hb T]
  exact mul_pos (div_pos_of_neg_of_neg (neg_neg_of_pos ha) hb) (Real.exp_pos _)

/-- The HLF exponential sojourn fit `expSojournFit hlfExpFitA hlfExpFitB` is strictly decreasing,
decays to `0` at infinity, and has strictly positive tail mass above every threshold `T : ℝ`. -/
theorem integral_hlfExpSojournFit_Ioi_pos (T : ℝ) :
    StrictAnti (expSojournFit hlfExpFitA hlfExpFitB) ∧
      Filter.Tendsto (expSojournFit hlfExpFitA hlfExpFitB) Filter.atTop (nhds 0) ∧
      MeasureTheory.IntegrableOn (expSojournFit hlfExpFitA hlfExpFitB) (Set.Ioi T) ∧
      0 < ∫ t in Set.Ioi T, expSojournFit hlfExpFitA hlfExpFitB t :=
  ⟨strictAnti_expSojournFit hlfExpFitA_pos hlfExpFitB_neg,
    tendsto_expSojournFit_atTop hlfExpFitA hlfExpFitB_neg,
    integrableOn_expSojournFit_Ioi hlfExpFitA hlfExpFitB_neg T,
    integral_expSojournFit_Ioi_pos hlfExpFitA_pos hlfExpFitB_neg T⟩

/-- Any function `ρ : ℝ → ℝ` vanishing strictly above `B` (`∀ t > B, ρ t = 0`) is integrable on
`Set.Ioi T` and has zero tail integral `∫ t in Set.Ioi T, ρ t = 0` for every `T ≥ B`. -/
theorem integral_Ioi_eq_zero_of_eq_zero_of_gt {ρ : ℝ → ℝ} {B T : ℝ}
    (hsupp : ∀ t > B, ρ t = 0) (hBT : B ≤ T) :
    MeasureTheory.IntegrableOn ρ (Set.Ioi T) ∧ ∫ t in Set.Ioi T, ρ t = 0 := by
  have heq : Set.EqOn ρ (fun _ ↦ (0 : ℝ)) (Set.Ioi T) := fun t ht ↦ hsupp t (hBT.trans_lt ht)
  refine ⟨MeasureTheory.integrableOn_zero.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_zero]

/-- For a nonnegative integrable sojourn density `ρ : ℝ → ℝ` supported in `Set.Iic B`
(`∀ t > B, ρ t = 0`), every threshold `T ≥ B` captures the full measure mass on `Set.Iic T` and
leaves zero tail integral on `Set.Ioi T`. -/
theorem withDensity_Iic_eq_ofReal_integral_of_support_Iic {ρ : ℝ → ℝ} {B T : ℝ}
    (hρ_nonneg : ∀ t, 0 ≤ ρ t) (hρ_int : MeasureTheory.Integrable ρ)
    (hsupp : ∀ t > B, ρ t = 0) (hBT : B ≤ T) :
    MeasureTheory.volume.withDensity (fun t ↦ ENNReal.ofReal (ρ t)) (Set.Iic T) =
        ENNReal.ofReal (∫ t, ρ t) ∧
      ∫ t in Set.Ioi T, ρ t = 0 := by
  have htail := (integral_Ioi_eq_zero_of_eq_zero_of_gt hsupp hBT).2
  refine ⟨?_, htail⟩
  rw [MeasureTheory.withDensity_apply _ measurableSet_Iic,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hρ_int.integrableOn
      (Filter.Eventually.of_forall hρ_nonneg)]
  have hsum := MeasureTheory.integral_add_compl (s := Set.Iic T) measurableSet_Iic hρ_int
  rw [Set.compl_Iic, htail, add_zero] at hsum
  rw [hsum]

/-- Tail-regime dichotomy above `slowChaosBarrierDays`: for every threshold
`T ≥ slowChaosBarrierDays` and every density `ρ` supported in `Set.Iic slowChaosBarrierDays`, the
bounded-barrier tail integral vanishes whereas the HLF exponential tail integral remains strictly
positive. -/
theorem slowChaos_vs_hlf_tail_dichotomy {ρ : ℝ → ℝ} {T : ℝ}
    (hsupp : ∀ t > slowChaosBarrierDays, ρ t = 0) (hT : slowChaosBarrierDays ≤ T) :
    ∫ t in Set.Ioi T, ρ t = 0 ∧
      0 < ∫ t in Set.Ioi T, expSojournFit hlfExpFitA hlfExpFitB t :=
  ⟨(integral_Ioi_eq_zero_of_eq_zero_of_gt hsupp hT).2,
    (integral_hlfExpSojournFit_Ioi_pos T).2.2.2⟩

end Papers.arxiv_2305_04331

end
