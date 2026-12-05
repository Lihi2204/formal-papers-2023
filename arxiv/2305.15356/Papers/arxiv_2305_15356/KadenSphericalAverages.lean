module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Tomasz Cieślak, Jakub
   Siemianowski, "Time-zero limits of Kaden's spirals and 2D Euler", arXiv:2305.15356,
   https://arxiv.org/abs/2305.15356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15356.KadenMoments

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Spherical $L^2$ Averages and COPS Moment Series for Kaden's Spirals

Formalization of the circular $L^2$ moment expansion and origin spherical $L^2$ asymptotics in
Section 4 of Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`):

* Summability of weighted squared inner and outer moments (`summable_kaden_innerMoment_sq`,
  `summable_kaden_outerMoment_sq`).
* Circular $L^2$ moment identity `kaden_circular_l2_eq_moment_series` (`\eqref{cops}`) expressing
  $\frac{1}{2\pi}\int_0^{2\pi} |v(r e^{i\theta}, t)|^2\,d\theta$ in terms of the inner and
  outer moments $m_{r,n}(\omega_t)$ and $M_{r,k}(\omega_t)$.
* Origin spherical $L^2$ decay `kaden_spherical_average_tendsto_zero` (`\eqref{srednieZbiezne}`)
  for $\mu \in (2/3, 1)$ and non-decay `kaden_spherical_average_two_thirds_ge` /
  `kaden_spherical_average_two_thirds_not_tendsto_zero` at the critical exponent $\mu = 2/3$.

## Source correspondence

* Section 4, Proposition `\ref{lem:srednieZbiezne}` and `\eqref{cops}`:
  `summable_kaden_innerMoment_sq`, `summable_kaden_outerMoment_sq`,
  `kaden_circular_l2_eq_moment_series`, `kaden_spherical_average_tendsto_zero`,
  `kaden_spherical_average_two_thirds_ge`, `kaden_spherical_average_two_thirds_not_tendsto_zero`.

## Formalization Notes

None in these statements.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped InnerProductSpace Interval Real ENNReal

private def kadenIntegrand (μ t : ℝ) (z : ℂ) (s : ℝ) : ℂ :=
  ((s ^ (1 - 1 / μ) : ℝ) : ℂ) / (star z - star (kadenSpiralRadiusParam μ t s))

private def kadenCirclePt (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (Complex.I * θ)

private def kadenWeightedInner (μ t r : ℝ) (n : ℕ) : ℝ :=
  r ^ (-2 * (n : ℤ) - 2) * ‖innerMoment (kadenVorticityMeasure μ t) r n‖ ^ 2

private def kadenWeightedOuter (μ t r : ℝ) (k : ℕ) : ℝ :=
  r ^ (2 * ((k + 1 : ℕ) : ℤ) - 2) * ‖outerMoment (kadenVorticityMeasure μ t) r (k + 1)‖ ^ 2

private lemma kadenExponent_pos {μ : ℝ} (hμ : 1 / 2 < μ) : 0 < 2 - 1 / μ := by
  have hμ0 : 0 < μ := by linarith
  rw [sub_pos, div_lt_iff₀ hμ0]
  linarith

private lemma kadenExponent_lt_one {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) : 2 - 1 / μ < 1 := by
  have hμ0 : 0 < μ := by linarith
  have h1 : 1 < 1 / μ := by
    rw [lt_div_iff₀ hμ0]
    linarith
  linarith

/-! ### Circular $L^2$ moment identity for Kaden's spirals -/

private lemma kaden_innerMoment_sq_term_le {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    kadenWeightedInner μ t r (n + 1) ≤ r ^ (2 - 2 / μ) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hα_pos : 0 < 2 - 1 / μ := kadenExponent_pos hμ₁
  have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
  have hden_pos : 0 < ((n + 1 : ℕ) : ℝ) + 2 - 1 / μ := by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hn1
    linarith
  have hsq : ‖innerMoment (kadenVorticityMeasure μ t) r (n + 1)‖ ^ 2 ≤
      (1 / (((n + 1 : ℕ) : ℝ) + 2 - 1 / μ)) ^ 2 *
        (r ^ (((n + 1 : ℕ) : ℝ) + 2 - 1 / μ)) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (kaden_innerMoment_bound hμ₁ hμ₂ t hr hn1) 2
  have hr_pow :
      r ^ (-2 * ((n + 1 : ℕ) : ℤ) - 2) * (r ^ (((n + 1 : ℕ) : ℝ) + 2 - 1 / μ)) ^ 2 =
        r ^ (2 - 2 / μ) := by
    rw [← Real.rpow_intCast, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr.le,
      ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  have hinv_le :
      (1 / (((n + 1 : ℕ) : ℝ) + 2 - 1 / μ)) ^ 2 ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [div_pow, one_pow]
    gcongr
    linarith
  dsimp only [kadenWeightedInner]
  refine (mul_le_mul_of_nonneg_left hsq (zpow_nonneg hr.le _)).trans ?_
  rw [← mul_assoc, mul_right_comm, hr_pow]
  exact mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hr.le _)

private lemma kaden_outerMoment_sq_term_le {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    kadenWeightedOuter μ t r (k + 1) ≤ r ^ (2 - 2 / μ) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hα_lt_one : 2 - 1 / μ < 1 := kadenExponent_lt_one hμ₁ hμ₂
  have hk1 : 1 ≤ k + 1 + 1 := by omega
  have hden_pos : 0 < ((k + 1 + 1 : ℕ) : ℝ) - (2 - 1 / μ) := by
    have : (2 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    linarith
  have hsq : ‖outerMoment (kadenVorticityMeasure μ t) r (k + 1 + 1)‖ ^ 2 ≤
      (-(1 / (-((k + 1 + 1 : ℕ) : ℝ) + 2 - 1 / μ))) ^ 2 *
        (r ^ (-((k + 1 + 1 : ℕ) : ℝ) + 2 - 1 / μ)) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (kaden_outerMoment_bound hμ₁ hμ₂ t hr hk1) 2
  have hr_pow :
      r ^ (2 * ((k + 1 + 1 : ℕ) : ℤ) - 2) * (r ^ (-((k + 1 + 1 : ℕ) : ℝ) + 2 - 1 / μ)) ^ 2 =
        r ^ (2 - 2 / μ) := by
    rw [← Real.rpow_intCast, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr.le,
      ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  have hinv_eq : (-(1 / (-((k + 1 + 1 : ℕ) : ℝ) + 2 - 1 / μ))) ^ 2 =
      1 / (((k + 1 + 1 : ℕ) : ℝ) - (2 - 1 / μ)) ^ 2 := by
    have hneg : -((k + 1 + 1 : ℕ) : ℝ) + 2 - 1 / μ =
        -(((k + 1 + 1 : ℕ) : ℝ) - (2 - 1 / μ)) := by
      ring
    rw [hneg, div_neg, neg_neg, div_pow, one_pow]
  have hinv_le : 1 / (((k + 1 + 1 : ℕ) : ℝ) - (2 - 1 / μ)) ^ 2 ≤
      (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    gcongr
    push_cast
    linarith
  dsimp only [kadenWeightedOuter]
  refine (mul_le_mul_of_nonneg_left hsq (zpow_nonneg hr.le _)).trans ?_
  rw [← mul_assoc, mul_right_comm, hr_pow, hinv_eq]
  exact mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hr.le _)

/-- Summability of the weighted squared inner moments
$\sum_{n=0}^\infty r^{-2n-2} \|m_{r,n}(\omega_t)\|^2$. -/
theorem summable_kaden_innerMoment_sq {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    Summable (fun n : ℕ ↦
      r ^ (-2 * (n : ℤ) - 2) * ‖innerMoment (kadenVorticityMeasure μ t) r n‖ ^ 2) := by
  have hbase : Summable (fun n : ℕ ↦ r ^ (2 - 2 / μ) * ((1 : ℝ) / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
  rw [← summable_nat_add_iff 1] at hbase ⊢
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (kaden_innerMoment_sq_term_le hμ₁ hμ₂ t hr) hbase

/-- Summability of the weighted squared outer moments
$\sum_{k=0}^\infty r^{2(k+1)-2} \|M_{r,k+1}(\omega_t)\|^2$. -/
theorem summable_kaden_outerMoment_sq {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    Summable (fun k : ℕ ↦
      r ^ (2 * ((k + 1 : ℕ) : ℤ) - 2) *
        ‖outerMoment (kadenVorticityMeasure μ t) r (k + 1)‖ ^ 2) := by
  have hbase : Summable (fun k : ℕ ↦ r ^ (2 - 2 / μ) * ((1 : ℝ) / (k : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
  rw [← summable_nat_add_iff 1] at hbase ⊢
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (kaden_outerMoment_sq_term_le hμ₁ hμ₂ t hr) hbase

private def kadenCircleCoeff (μ t r : ℝ) (m : ℤ) : ℂ :=
  if 0 < m then
    ((r : ℂ) ^ (-m)) * star (innerMoment (kadenVorticityMeasure μ t) r (m - 1).toNat)
  else
    -((r : ℂ) ^ (-m)) * star (outerMoment (kadenVorticityMeasure μ t) r ((-m).toNat + 1))

private lemma norm_kadenCircleCoeff_pos_sq {r : ℝ} (hr : 0 < r) (μ t : ℝ) (n : ℕ) :
    ‖kadenCircleCoeff μ t r ((n + 1 : ℕ) : ℤ)‖ ^ 2 = kadenWeightedInner μ t r n := by
  have hm : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := Nat.cast_add_one_pos n
  have htoNat : (((n + 1 : ℕ) : ℤ) - 1).toNat = n := by
    push_cast
    simp
  simp only [kadenCircleCoeff, kadenWeightedInner, hm, ↓reduceIte, htoNat, norm_mul, norm_zpow,
    norm_star, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow]
  rw [← zpow_natCast (r ^ _), ← zpow_mul]
  congr 3
  push_cast
  ring

private lemma norm_kadenCircleCoeff_nonpos_sq {r : ℝ} (hr : 0 < r) (μ t : ℝ) (k : ℕ) :
    ‖kadenCircleCoeff μ t r (-(k : ℤ))‖ ^ 2 = kadenWeightedOuter μ t r k := by
  have hm : ¬ ((0 : ℤ) < -(k : ℤ)) := by omega
  simp only [kadenCircleCoeff, kadenWeightedOuter, hm, ↓reduceIte, neg_neg, Int.toNat_natCast,
    norm_mul, norm_neg, norm_zpow, norm_star, Complex.norm_real, Real.norm_of_nonneg hr.le,
    mul_pow]
  rw [← zpow_natCast (r ^ _), ← zpow_mul]
  congr 3
  push_cast
  ring

private lemma summable_norm_kadenCircleCoeff_sq {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    Summable (fun m : ℤ ↦ ‖kadenCircleCoeff μ t r m‖ ^ 2) := by
  have hpos1 : Summable (fun n : ℕ ↦ ‖kadenCircleCoeff μ t r ((n + 1 : ℕ) : ℤ)‖ ^ 2) := by
    simp_rw [norm_kadenCircleCoeff_pos_sq hr μ t]
    exact summable_kaden_innerMoment_sq hμ₁ hμ₂ t hr
  have hnonpos : Summable (fun k : ℕ ↦ ‖kadenCircleCoeff μ t r (-(k : ℤ))‖ ^ 2) := by
    simp_rw [norm_kadenCircleCoeff_nonpos_sq hr μ t]
    exact summable_kaden_outerMoment_sq hμ₁ hμ₂ t hr
  have hneg : Summable (fun n : ℕ ↦ ‖kadenCircleCoeff μ t r (-((n + 1 : ℕ) : ℤ))‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr hnonpos
  exact Summable.of_nat_of_neg_add_one ((summable_nat_add_iff 1).mp hpos1) hneg

private lemma tsum_norm_kadenCircleCoeff_sq {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∑' m : ℤ, ‖kadenCircleCoeff μ t r m‖ ^ 2 =
      (∑' n : ℕ, kadenWeightedInner μ t r n) + (∑' k : ℕ, kadenWeightedOuter μ t r k) := by
  have hpos1 : Summable (fun n : ℕ ↦ ‖kadenCircleCoeff μ t r ((n + 1 : ℕ) : ℤ)‖ ^ 2) := by
    simp_rw [norm_kadenCircleCoeff_pos_sq hr μ t]
    exact summable_kaden_innerMoment_sq hμ₁ hμ₂ t hr
  have hpos : Summable (fun n : ℕ ↦ ‖kadenCircleCoeff μ t r (n : ℤ)‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hpos1
  have hnonpos : Summable (fun k : ℕ ↦ ‖kadenCircleCoeff μ t r (-(k : ℤ))‖ ^ 2) := by
    simp_rw [norm_kadenCircleCoeff_nonpos_sq hr μ t]
    exact summable_kaden_outerMoment_sq hμ₁ hμ₂ t hr
  have hneg : Summable (fun n : ℕ ↦ ‖kadenCircleCoeff μ t r (-((n + 1 : ℕ) : ℤ))‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr hnonpos
  have hnonpos_split : ∑' k : ℕ, ‖kadenCircleCoeff μ t r (-(k : ℤ))‖ ^ 2 =
      ‖kadenCircleCoeff μ t r 0‖ ^ 2 +
        ∑' n : ℕ, ‖kadenCircleCoeff μ t r (-(↑n + 1))‖ ^ 2 := by
    rw [hnonpos.tsum_eq_zero_add]
    simp only [Nat.cast_zero, neg_zero, Nat.cast_add, Nat.cast_one]
  rw [tsum_of_nat_of_neg_add_one hpos hneg, hpos.tsum_eq_zero_add, add_right_comm]
  simp only [Nat.cast_zero]
  rw [← hnonpos_split, add_comm]
  congr 1
  · exact tsum_congr fun n ↦ norm_kadenCircleCoeff_pos_sq hr μ t n
  · exact tsum_congr fun k ↦ norm_kadenCircleCoeff_nonpos_sq hr μ t k

private lemma norm_kadenCirclePt {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖kadenCirclePt r θ‖ = r := by
  rw [kadenCirclePt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma star_kadenCirclePt (r θ : ℝ) :
    star (kadenCirclePt r θ) = (r : ℂ) * Complex.exp (-Complex.I * θ) := by
  simp only [kadenCirclePt, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_I, neg_mul]
  ring

private lemma kaden_circle_lower_bound_inner {μ t r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hne : kadenCirclePt r θ ≠ kadenSpiralRadiusParam μ t r) :
    ∃ c > 0, ∀ s ∈ Ioo (0 : ℝ) r,
      c ≤ ‖star (kadenCirclePt r θ) - star (kadenSpiralRadiusParam μ t s)‖ := by
  let φ : ℝ → ℝ := fun s ↦ ‖star (kadenCirclePt r θ) - star (kadenSpiralRadiusParam μ t s)‖
  have hcont : ContinuousOn φ (Icc (r / 2) r) := by
    refine (continuous_norm.comp_continuousOn
      (continuousOn_const.sub (continuous_star.comp_continuousOn
        (continuousOn_kadenSpiralRadiusParam μ t)))).mono ?_
    intro s (hs : s ∈ Icc (r / 2) r)
    exact lt_of_lt_of_le (half_pos hr) hs.1
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨r, by linarith, le_rfl⟩ hcont
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (half_pos hr) hs₀.1
  have hφ_s₀_pos : 0 < φ s₀ := by
    dsimp only [φ]
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have heq' : kadenCirclePt r θ = kadenSpiralRadiusParam μ t s₀ := star_injective heq
    have hnorm_eq := congrArg norm heq'
    rw [norm_kadenCirclePt hr, norm_kadenSpiralRadiusParam μ t hs₀_pos.le] at hnorm_eq
    rcases lt_or_eq_of_le hs₀.2 with hlt | rfl
    · linarith
    · exact hne heq'
  refine ⟨min (r / 2) (φ s₀), lt_min (half_pos hr) hφ_s₀_pos, fun s hs ↦ ?_⟩
  rcases le_or_gt s (r / 2) with hle | hgt
  · refine (min_le_left _ _).trans ?_
    have hrev := norm_sub_norm_le (star (kadenCirclePt r θ)) (star (kadenSpiralRadiusParam μ t s))
    rw [norm_star, norm_star, norm_kadenCirclePt hr,
      norm_kadenSpiralRadiusParam μ t hs.1.le] at hrev
    linarith
  · exact (min_le_right _ _).trans (hmin ⟨hgt.le, hs.2.le⟩)

private lemma kaden_circle_lower_bound_outer {μ t r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hne : kadenCirclePt r θ ≠ kadenSpiralRadiusParam μ t r) :
    ∃ c > 0, ∀ s ∈ Ioc r (2 * r),
      c ≤ ‖star (kadenCirclePt r θ) - star (kadenSpiralRadiusParam μ t s)‖ := by
  let φ : ℝ → ℝ := fun s ↦ ‖star (kadenCirclePt r θ) - star (kadenSpiralRadiusParam μ t s)‖
  have hcont : ContinuousOn φ (Icc r (2 * r)) := by
    refine (continuous_norm.comp_continuousOn
      (continuousOn_const.sub (continuous_star.comp_continuousOn
        (continuousOn_kadenSpiralRadiusParam μ t)))).mono ?_
    intro s (hs : s ∈ Icc r (2 * r))
    exact lt_of_lt_of_le hr hs.1
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨r, le_rfl, by linarith⟩ hcont
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le hr hs₀.1
  have hφ_s₀_pos : 0 < φ s₀ := by
    dsimp only [φ]
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have heq' : kadenCirclePt r θ = kadenSpiralRadiusParam μ t s₀ := star_injective heq
    have hnorm_eq := congrArg norm heq'
    rw [norm_kadenCirclePt hr, norm_kadenSpiralRadiusParam μ t hs₀_pos.le] at hnorm_eq
    rcases lt_or_eq_of_le hs₀.1 with hlt | rfl
    · linarith
    · exact hne heq'
  exact ⟨φ s₀, hφ_s₀_pos, fun s hs ↦ hmin ⟨hs.1.le, hs.2⟩⟩

private lemma kaden_circle_outer_bound_pointwise {μ t r c₂ : ℝ} (hr : 0 < r) (hc₂ : 0 < c₂)
    {θ s : ℝ} (hs : r < s)
    (hlow : ∀ u ∈ Ioc r (2 * r),
      c₂ ≤ ‖star (kadenCirclePt r θ) - star (kadenSpiralRadiusParam μ t u)‖) :
    s ^ (1 - 1 / μ) / ‖star (kadenCirclePt r θ) - star (kadenSpiralRadiusParam μ t s)‖ ≤
      max (2 * r / c₂) 2 * s ^ (-1 / μ) := by
  have hs_pos : 0 < s := lt_trans hr hs
  have hs_rpow : s ^ (1 - 1 / μ) = s * s ^ (-1 / μ) := by
    rw [sub_eq_add_neg, Real.rpow_add hs_pos, Real.rpow_one, neg_div]
  rw [hs_rpow, div_eq_mul_inv]
  rcases le_or_gt s (2 * r) with hle | hgt
  · have hinv : (‖star (kadenCirclePt r θ) - star (kadenSpiralRadiusParam μ t s)‖)⁻¹ ≤ c₂⁻¹ :=
      inv_anti₀ hc₂ (hlow s ⟨hs, hle⟩)
    calc (s * s ^ (-1 / μ)) *
          (‖star (kadenCirclePt r θ) - star (kadenSpiralRadiusParam μ t s)‖)⁻¹
        ≤ ((2 * r) * s ^ (-1 / μ)) * c₂⁻¹ := by gcongr
      _ = (2 * r / c₂) * s ^ (-1 / μ) := by ring
      _ ≤ max (2 * r / c₂) 2 * s ^ (-1 / μ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs_pos.le _)
  · have hden_ge : s / 2 ≤ ‖star (kadenCirclePt r θ) - star (kadenSpiralRadiusParam μ t s)‖ := by
      have hrev := norm_sub_norm_le (star (kadenSpiralRadiusParam μ t s)) (star (kadenCirclePt r θ))
      rw [norm_sub_rev, norm_star, norm_star, norm_kadenCirclePt hr,
        norm_kadenSpiralRadiusParam μ t hs_pos.le] at hrev
      linarith
    have hinv : (‖star (kadenCirclePt r θ) - star (kadenSpiralRadiusParam μ t s)‖)⁻¹ ≤ 2 * s⁻¹ :=
      (inv_anti₀ (half_pos hs_pos) hden_ge).trans_eq (by field_simp [hs_pos.ne'])
    calc (s * s ^ (-1 / μ)) *
          (‖star (kadenCirclePt r θ) - star (kadenSpiralRadiusParam μ t s)‖)⁻¹
        ≤ (s * s ^ (-1 / μ)) * (2 * s⁻¹) := by gcongr
      _ = 2 * (s * s⁻¹) * s ^ (-1 / μ) := by ring
      _ = 2 * s ^ (-1 / μ) := by rw [mul_inv_cancel₀ hs_pos.ne', mul_one]
      _ ≤ max (2 * r / c₂) 2 * s ^ (-1 / μ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hs_pos.le _)

private lemma integrableOn_kaden_circle_inner {μ : ℝ} (hμ₁ : 1 / 2 < μ) (t : ℝ)
    {r : ℝ} (hr : 0 < r) {θ : ℝ} (hne : kadenCirclePt r θ ≠ kadenSpiralRadiusParam μ t r) :
    IntegrableOn (kadenIntegrand μ t (kadenCirclePt r θ)) (Ioo (0 : ℝ) r) volume := by
  have hμ0 : 0 < μ := by linarith
  have h1 : 1 / μ < 2 := by
    rw [div_lt_iff₀ hμ0]
    linarith
  obtain ⟨c₁, hc₁, hlow⟩ := kaden_circle_lower_bound_inner (μ := μ) (t := t) hr hne
  have hint_rpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (1 - 1 / μ)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le] at hint_rpow
  have hint_oo : IntegrableOn (fun s : ℝ ↦ s ^ (1 - 1 / μ)) (Ioo (0 : ℝ) r) volume :=
    hint_rpow.mono_set Ioo_subset_Ioc_self
  have hmeas : Measurable (kadenIntegrand μ t (kadenCirclePt r θ)) := by
    change Measurable fun s : ℝ ↦
      ((s ^ (1 - 1 / μ) : ℝ) : ℂ) /
        (star (kadenCirclePt r θ) - star (kadenSpiralRadiusParam μ t s))
    fun_prop
  refine (hint_oo.const_mul c₁⁻¹).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [mem_Ioo] at hs
  rw [kadenIntegrand, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), div_eq_mul_inv, mul_comm c₁⁻¹]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hc₁ (hlow s hs)) (Real.rpow_nonneg hs.1.le _)

private lemma integrableOn_kaden_circle_outer {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {r : ℝ} (hr : 0 < r) {θ : ℝ} (hne : kadenCirclePt r θ ≠ kadenSpiralRadiusParam μ t r) :
    IntegrableOn (kadenIntegrand μ t (kadenCirclePt r θ)) (Ioi r) volume := by
  have hμ0 : 0 < μ := by linarith
  have hexp_lt : -1 / μ < -1 := by
    rw [neg_div, neg_lt_neg_iff, one_lt_div hμ0]
    exact hμ₂
  obtain ⟨c₂, hc₂, hlow⟩ := kaden_circle_lower_bound_outer (μ := μ) (t := t) hr hne
  have hmeas : Measurable (kadenIntegrand μ t (kadenCirclePt r θ)) := by
    change Measurable fun s : ℝ ↦
      ((s ^ (1 - 1 / μ) : ℝ) : ℂ) /
        (star (kadenCirclePt r θ) - star (kadenSpiralRadiusParam μ t s))
    fun_prop
  refine ((integrableOn_Ioi_rpow_of_lt hexp_lt hr).const_mul (max (2 * r / c₂) 2)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs_pos : 0 < s := lt_trans hr hs
  rw [kadenIntegrand, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
  exact kaden_circle_outer_bound_pointwise hr hc₂ hs hlow

private lemma tendsto_partial_inner_integral {μ : ℝ} (hμ₁ : 1 / 2 < μ) (t : ℝ)
    {r : ℝ} (hr : 0 < r) {θ : ℝ} (hne : kadenCirclePt r θ ≠ kadenSpiralRadiusParam μ t r) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        kadenCircleCoeff μ t r ((n + 1 : ℕ) : ℤ) *
          Complex.exp (Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * θ))
      atTop
      (𝓝 (((2 - 1 / μ : ℝ) : ℂ) *
        ∫ s in Ioo (0 : ℝ) r, kadenIntegrand μ t (kadenCirclePt r θ) s)) := by
  have hμ0 : 0 < μ := by linarith
  have h1 : 1 / μ < 2 := by
    rw [div_lt_iff₀ hμ0]
    linarith
  let z : ℂ := kadenCirclePt r θ
  have hz_norm : ‖z‖ = r := norm_kadenCirclePt hr θ
  have hz_ne : star z ≠ 0 := by
    rw [← norm_pos_iff, norm_star, hz_norm]
    exact hr
  obtain ⟨c₁, hc₁, hlow⟩ := kaden_circle_lower_bound_inner (μ := μ) (t := t) hr hne
  let F : ℕ → ℝ → ℂ := fun N s ↦ ((s ^ (1 - 1 / μ) : ℝ) : ℂ) *
    ∑ n ∈ Finset.range N, (star z)⁻¹ * (star (kadenSpiralRadiusParam μ t s) / star z) ^ n
  have hsum_eq : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, kadenCircleCoeff μ t r ((n + 1 : ℕ) : ℤ) *
        Complex.exp (Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * θ)) =
      ((2 - 1 / μ : ℝ) : ℂ) * ∫ s in Ioo (0 : ℝ) r, F N s := by
    intro N
    have hterm : ∀ n : ℕ, kadenCircleCoeff μ t r ((n + 1 : ℕ) : ℤ) *
          Complex.exp (Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * θ) =
        ((2 - 1 / μ : ℝ) : ℂ) * ∫ s in Ioo (0 : ℝ) r,
          ((s ^ (1 - 1 / μ) : ℝ) : ℂ) *
            ((star z)⁻¹ * (star (kadenSpiralRadiusParam μ t s) / star z) ^ n) := by
      intro n
      have htoNat : (((n + 1 : ℕ) : ℤ) - 1).toNat = n := by
        push_cast
        simp
      have hm : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := Nat.cast_add_one_pos n
      simp only [kadenCircleCoeff, hm, ↓reduceIte, htoNat,
        innerMoment_kadenVorticityMeasure hμ₁ t r n]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← integral_conj]
      simp_rw [← Complex.star_def]
      set J := ∫ s in Ioo (0 : ℝ) r,
        star (((s ^ (1 - 1 / μ) : ℝ) : ℂ) * (kadenSpiralRadiusParam μ t s) ^ n)
      have hconst_mul : ((r : ℂ) ^ (-((n + 1 : ℕ) : ℤ))) * (J * ((2 - 1 / μ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * θ) =
        ((2 - 1 / μ : ℝ) : ℂ) *
          ((((r : ℂ) ^ (-((n + 1 : ℕ) : ℤ))) *
            Complex.exp (Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * θ)) * J) := by ring
      rw [hconst_mul, ← MeasureTheory.integral_const_mul]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [star_mul, star_pow, Complex.star_def, Complex.conj_ofReal]
      have hr_zpow : (r : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) = ((r : ℂ)⁻¹) ^ (n + 1) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow]
      have hexp_pow : Complex.exp (Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * θ) =
          (Complex.exp (Complex.I * θ)) ^ (n + 1) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hinv_exp : (Complex.exp (-Complex.I * θ))⁻¹ = Complex.exp (Complex.I * θ) := by
        rw [← Complex.exp_neg, neg_mul, neg_neg]
      have hr_cancel : (1 / (r : ℂ)) ^ n * (r : ℂ) ^ n = 1 := by
        rw [← mul_pow, one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hr.ne'), one_pow]
      have hexp_cancel :
          (Complex.exp (Complex.I * θ)) ^ n * (Complex.exp (-(Complex.I * θ))) ^ n = 1 := by
        rw [← mul_pow, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_pow]
      dsimp only [z]
      rw [← Complex.star_def, star_kadenCirclePt, mul_inv, hr_zpow, hexp_pow, hinv_exp,
        div_pow, mul_pow, pow_succ', pow_succ']
      field_simp [Complex.ofReal_ne_zero.mpr hr.ne', Complex.exp_ne_zero]
      calc (1 / (r : ℂ)) ^ n * (Complex.exp (Complex.I * θ)) ^ n *
            star (kadenSpiralRadiusParam μ t s) ^ n * ((s ^ ((μ - 1) / μ) : ℝ) : ℂ) *
            (r : ℂ) ^ n * (Complex.exp (-(Complex.I * θ))) ^ n
          = ((1 / (r : ℂ)) ^ n * (r : ℂ) ^ n) *
              ((Complex.exp (Complex.I * θ)) ^ n * (Complex.exp (-(Complex.I * θ))) ^ n) *
              (star (kadenSpiralRadiusParam μ t s) ^ n * ((s ^ ((μ - 1) / μ) : ℝ) : ℂ)) := by
            ring
        _ = star (kadenSpiralRadiusParam μ t s) ^ n * ((s ^ ((μ - 1) / μ) : ℝ) : ℂ) := by
            rw [hr_cancel, hexp_cancel]
            ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [← MeasureTheory.integral_finsetSum]
    · simp_rw [F, Finset.mul_sum]
    · intro n _
      refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
      have hint_rpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (1 - 1 / μ)) volume 0 r :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le] at hint_rpow
      refine (hint_rpow.const_mul r⁻¹).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rcases hs with ⟨hs_pos, hs_le⟩
      rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_div, norm_star, norm_star,
        norm_kadenSpiralRadiusParam μ t hs_pos.le, hz_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
      have hle1 : (s / r) ^ n ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hr).mpr hs_le)
      calc s ^ (1 - 1 / μ) * (r⁻¹ * (s / r) ^ n) ≤ s ^ (1 - 1 / μ) * (r⁻¹ * 1) := by gcongr
        _ = r⁻¹ * s ^ (1 - 1 / μ) := by ring
  have hF_eq : ∀ N s, s ∈ Ioo (0 : ℝ) r → F N s = ((s ^ (1 - 1 / μ) : ℝ) : ℂ) *
      ((1 - (star (kadenSpiralRadiusParam μ t s) / star z) ^ N) /
        (star z - star (kadenSpiralRadiusParam μ t s))) := by
    intro N s hs
    have hw_norm : ‖star (kadenSpiralRadiusParam μ t s) / star z‖ < 1 := by
      rw [norm_div, norm_star, norm_star, norm_kadenSpiralRadiusParam μ t hs.1.le, hz_norm,
        div_lt_one hr]
      exact hs.2
    have hw_ne : star (kadenSpiralRadiusParam μ t s) / star z ≠ 1 := fun h ↦ by
      rw [h, norm_one] at hw_norm
      exact lt_irrefl 1 hw_norm
    dsimp only [F]
    rw [← Finset.mul_sum, geom_sum_eq hw_ne]
    congr 1
    field_simp [hz_ne]
    rw [← neg_sub (1 : ℂ), ← neg_sub (star z), neg_div_neg_eq]
  have hbound_int :
      IntegrableOn (fun s : ℝ ↦ (2 / c₁) * s ^ (1 - 1 / μ)) (Ioo (0 : ℝ) r) volume := by
    refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
    have hint_rpow : IntervalIntegrable (fun s : ℝ ↦ s ^ (1 - 1 / μ)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le] at hint_rpow
    exact hint_rpow.const_mul (2 / c₁)
  have htend : Tendsto (fun N : ℕ ↦ ∫ s in Ioo (0 : ℝ) r, F N s) atTop
      (𝓝 (∫ s in Ioo (0 : ℝ) r, kadenIntegrand μ t z s)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ (2 / c₁) * s ^ (1 - 1 / μ))
      (Eventually.of_forall fun N ↦
        (by dsimp only [F]; fun_prop : Measurable (F N)).aestronglyMeasurable)
      (Eventually.of_forall fun N ↦ ?_) hbound_int ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [hF_eq N s hs, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      have hw_norm : ‖star (kadenSpiralRadiusParam μ t s) / star z‖ ≤ 1 := by
        rw [norm_div, norm_star, norm_star, norm_kadenSpiralRadiusParam μ t hs.1.le, hz_norm,
          div_le_one hr]
        exact hs.2.le
      have h1_le := pow_le_one₀ (norm_nonneg _) hw_norm (n := N)
      have hnum_le : ‖1 - (star (kadenSpiralRadiusParam μ t s) / star z) ^ N‖ ≤ 2 :=
        (norm_sub_le _ _).trans <| by rw [norm_one, norm_pow]; linarith
      have hdiv_le : ‖1 - (star (kadenSpiralRadiusParam μ t s) / star z) ^ N‖ /
          ‖star z - star (kadenSpiralRadiusParam μ t s)‖ ≤ 2 / c₁ :=
        div_le_div₀ (by norm_num) hnum_le hc₁ (hlow s hs)
      exact (mul_le_mul_of_nonneg_left hdiv_le (Real.rpow_nonneg hs.1.le _)).trans_eq
        (mul_comm _ _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hw_norm : ‖star (kadenSpiralRadiusParam μ t s) / star z‖ < 1 := by
        rw [norm_div, norm_star, norm_star, norm_kadenSpiralRadiusParam μ t hs.1.le, hz_norm,
          div_lt_one hr]
        exact hs.2
      have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hw_norm
      have hlim_s : Tendsto (fun N : ℕ ↦ ((s ^ (1 - 1 / μ) : ℝ) : ℂ) *
          ((1 - (star (kadenSpiralRadiusParam μ t s) / star z) ^ N) /
            (star z - star (kadenSpiralRadiusParam μ t s))))
          atTop (𝓝 (kadenIntegrand μ t z s)) := by
        simpa [kadenIntegrand, div_eq_mul_inv] using
          (((tendsto_const_nhds (x := (1 : ℂ))).sub hp).div_const
            (star z - star (kadenSpiralRadiusParam μ t s))).const_mul ((s ^ (1 - 1 / μ) : ℝ) : ℂ)
      exact hlim_s.congr fun N ↦ (hF_eq N s hs).symm
  simpa only [hsum_eq] using htend.const_mul ((2 - 1 / μ : ℝ) : ℂ)

private lemma tendsto_partial_outer_integral {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {r : ℝ} (hr : 0 < r) {θ : ℝ} (hne : kadenCirclePt r θ ≠ kadenSpiralRadiusParam μ t r) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        kadenCircleCoeff μ t r (-(k : ℤ)) * Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ))
      atTop
      (𝓝 (((2 - 1 / μ : ℝ) : ℂ) *
        ∫ s in Ioi r, kadenIntegrand μ t (kadenCirclePt r θ) s)) := by
  have hμ0 : 0 < μ := by linarith
  have hexp_lt : -1 / μ < -1 := by
    rw [neg_div, neg_lt_neg_iff, one_lt_div hμ0]
    exact hμ₂
  let z : ℂ := kadenCirclePt r θ
  have hz_norm : ‖z‖ = r := norm_kadenCirclePt hr θ
  obtain ⟨c₂, hc₂, hlow⟩ := kaden_circle_lower_bound_outer (μ := μ) (t := t) hr hne
  let G : ℕ → ℝ → ℂ := fun K s ↦ ((s ^ (1 - 1 / μ) : ℝ) : ℂ) *
    ∑ k ∈ Finset.range K, -(star (kadenSpiralRadiusParam μ t s))⁻¹ *
      (star z / star (kadenSpiralRadiusParam μ t s)) ^ k
  have hsum_eq : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, kadenCircleCoeff μ t r (-(k : ℤ)) *
        Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ)) =
      ((2 - 1 / μ : ℝ) : ℂ) * ∫ s in Ioi r, G K s := by
    intro K
    have hterm : ∀ k : ℕ, kadenCircleCoeff μ t r (-(k : ℤ)) *
          Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ) =
        ((2 - 1 / μ : ℝ) : ℂ) * ∫ s in Ioi r,
          ((s ^ (1 - 1 / μ) : ℝ) : ℂ) *
            (-(star (kadenSpiralRadiusParam μ t s))⁻¹ *
              (star z / star (kadenSpiralRadiusParam μ t s)) ^ k) := by
      intro k
      have hm : ¬ ((0 : ℤ) < -(k : ℤ)) := by omega
      simp only [kadenCircleCoeff, hm, ↓reduceIte, neg_neg, Int.toNat_natCast,
        outerMoment_kadenVorticityMeasure hμ₁ t hr (k + 1)]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← integral_conj]
      simp_rw [← Complex.star_def]
      set J := ∫ s in Ioi r,
        star (((s ^ (1 - 1 / μ) : ℝ) : ℂ) * (kadenSpiralRadiusParam μ t s) ^ (-((k + 1 : ℕ) : ℤ)))
      have hconst_mul : -((r : ℂ) ^ (k : ℤ)) * (J * ((2 - 1 / μ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ) =
        ((2 - 1 / μ : ℝ) : ℂ) *
          (((-((r : ℂ) ^ (k : ℤ))) * Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ)) * J) := by ring
      rw [hconst_mul, ← MeasureTheory.integral_const_mul]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hs_pos : 0 < s := lt_trans hr hs
      have hu_ne : star (kadenSpiralRadiusParam μ t s) ≠ 0 := by
        rw [← norm_pos_iff, norm_star, norm_kadenSpiralRadiusParam μ t hs_pos.le]
        exact hs_pos
      rw [star_mul, star_zpow₀, Complex.star_def, Complex.conj_ofReal]
      have hexp_pow : Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ) =
          (Complex.exp (-Complex.I * θ)) ^ k := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hu_zpow : (star (kadenSpiralRadiusParam μ t s)) ^ (-((k + 1 : ℕ) : ℤ)) =
          (star (kadenSpiralRadiusParam μ t s))⁻¹ *
            ((star (kadenSpiralRadiusParam μ t s))⁻¹) ^ k := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, pow_succ']
      dsimp only [z]
      rw [← Complex.star_def, zpow_natCast, hexp_pow, star_kadenCirclePt, hu_zpow,
        div_pow, mul_pow, inv_pow, div_eq_mul_inv]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [← MeasureTheory.integral_finsetSum]
    · simp_rw [G, Finset.mul_sum]
    · intro k _
      have hexp_k : -(k : ℝ) - 1 / μ < -1 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        rw [neg_div] at hexp_lt
        linarith
      refine ((integrableOn_Ioi_rpow_of_lt hexp_k hr).const_mul (r ^ k)).mono'
        (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_pos : 0 < s := lt_trans hr hs
      rw [norm_mul, norm_mul, norm_neg, norm_inv, norm_pow, norm_div, norm_star, norm_star,
        norm_kadenSpiralRadiusParam μ t hs_pos.le, hz_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
      have hpow_eq : s ^ (1 - 1 / μ) * (s⁻¹ * (r / s) ^ k) = r ^ k * s ^ (-(k : ℝ) - 1 / μ) := by
        have h1 : (r / s) ^ k = r ^ k * s ^ (-(k : ℝ)) := by
          rw [div_pow, div_eq_mul_inv, Real.rpow_neg hs_pos.le, Real.rpow_natCast]
        calc s ^ (1 - 1 / μ) * (s⁻¹ * (r / s) ^ k)
            = r ^ k * (s ^ (1 - 1 / μ) * (s ^ (-1 : ℝ) * s ^ (-(k : ℝ)))) := by
                rw [h1, Real.rpow_neg_one]
                ring
          _ = r ^ k * s ^ (1 - 1 / μ + (-1 + -(k : ℝ))) := by
                rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
          _ = r ^ k * s ^ (-(k : ℝ) - 1 / μ) := by
                congr 2
                ring
      exact hpow_eq.le
  have hG_eq : ∀ K s, s ∈ Ioi r → G K s = ((s ^ (1 - 1 / μ) : ℝ) : ℂ) *
      ((1 - (star z / star (kadenSpiralRadiusParam μ t s)) ^ K) /
        (star z - star (kadenSpiralRadiusParam μ t s))) := by
    intro K s hs
    have hs_pos : 0 < s := lt_trans hr hs
    have hu_ne : star (kadenSpiralRadiusParam μ t s) ≠ 0 := by
      rw [← norm_pos_iff, norm_star, norm_kadenSpiralRadiusParam μ t hs_pos.le]
      exact hs_pos
    have hq_norm : ‖star z / star (kadenSpiralRadiusParam μ t s)‖ < 1 := by
      rw [norm_div, norm_star, norm_star, hz_norm,
        norm_kadenSpiralRadiusParam μ t hs_pos.le, div_lt_one hs_pos]
      exact hs
    have hq_ne : star z / star (kadenSpiralRadiusParam μ t s) ≠ 1 := fun h ↦ by
      rw [h, norm_one] at hq_norm
      exact lt_irrefl 1 hq_norm
    dsimp only [G]
    rw [← Finset.mul_sum, geom_sum_eq hq_ne]
    congr 1
    field_simp [hu_ne]
    ring
  let C : ℝ := 2 * max (2 * r / c₂) 2
  have hbound_int : IntegrableOn (fun s : ℝ ↦ C * s ^ (-1 / μ)) (Ioi r) volume :=
    (integrableOn_Ioi_rpow_of_lt hexp_lt hr).const_mul C
  have htend : Tendsto (fun K : ℕ ↦ ∫ s in Ioi r, G K s) atTop
      (𝓝 (∫ s in Ioi r, kadenIntegrand μ t z s)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ C * s ^ (-1 / μ))
      (Eventually.of_forall fun K ↦
        (by dsimp only [G]; fun_prop : Measurable (G K)).aestronglyMeasurable)
      (Eventually.of_forall fun K ↦ ?_) hbound_int ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_pos : 0 < s := lt_trans hr hs
      rw [hG_eq K s hs, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
      have hq_norm : ‖star z / star (kadenSpiralRadiusParam μ t s)‖ ≤ 1 := by
        rw [norm_div, norm_star, norm_star, hz_norm,
          norm_kadenSpiralRadiusParam μ t hs_pos.le, div_le_one hs_pos]
        exact hs.out.le
      have h1_le := pow_le_one₀ (norm_nonneg _) hq_norm (n := K)
      have hnum_le : ‖1 - (star z / star (kadenSpiralRadiusParam μ t s)) ^ K‖ ≤ 2 :=
        (norm_sub_le _ _).trans <| by rw [norm_one, norm_pow]; linarith
      have hpt := kaden_circle_outer_bound_pointwise hr hc₂ hs hlow
      calc s ^ (1 - 1 / μ) *
            (‖1 - (star z / star (kadenSpiralRadiusParam μ t s)) ^ K‖ /
              ‖star z - star (kadenSpiralRadiusParam μ t s)‖)
          ≤ s ^ (1 - 1 / μ) * (2 / ‖star z - star (kadenSpiralRadiusParam μ t s)‖) := by gcongr
        _ = 2 * (s ^ (1 - 1 / μ) / ‖star z - star (kadenSpiralRadiusParam μ t s)‖) := by ring
        _ ≤ 2 * (max (2 * r / c₂) 2 * s ^ (-1 / μ)) := mul_le_mul_of_nonneg_left hpt zero_le_two
        _ = C * s ^ (-1 / μ) := by
            dsimp only [C]
            ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_pos : 0 < s := lt_trans hr hs
      have hq_norm : ‖star z / star (kadenSpiralRadiusParam μ t s)‖ < 1 := by
        rw [norm_div, norm_star, norm_star, hz_norm,
          norm_kadenSpiralRadiusParam μ t hs_pos.le, div_lt_one hs_pos]
        exact hs
      have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq_norm
      have hlim_s : Tendsto (fun K : ℕ ↦ ((s ^ (1 - 1 / μ) : ℝ) : ℂ) *
          ((1 - (star z / star (kadenSpiralRadiusParam μ t s)) ^ K) /
            (star z - star (kadenSpiralRadiusParam μ t s))))
          atTop (𝓝 (kadenIntegrand μ t z s)) := by
        simpa [kadenIntegrand, div_eq_mul_inv] using
          (((tendsto_const_nhds (x := (1 : ℂ))).sub hp).div_const
            (star z - star (kadenSpiralRadiusParam μ t s))).const_mul ((s ^ (1 - 1 / μ) : ℝ) : ℂ)
      exact hlim_s.congr fun K ↦ (hG_eq K s hs).symm
  simpa only [hsum_eq] using htend.const_mul ((2 - 1 / μ : ℝ) : ℂ)

private lemma tendsto_kaden_symm_fourier_sum {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {r : ℝ} (hr : 0 < r) {θ : ℝ} (hne : kadenCirclePt r θ ≠ kadenSpiralRadiusParam μ t r) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((Complex.I / (2 * Real.pi)) * kadenCircleCoeff μ t r m) *
          fourier (T := 2 * Real.pi) m (θ : AddCircle (2 * Real.pi)))
      atTop (𝓝 (kadenVelocity μ t (circleMap 0 r θ))) := by
  have h1 := tendsto_partial_inner_integral hμ₁ t hr hne
  have h2 := (tendsto_partial_outer_integral hμ₁ hμ₂ t hr hne).comp (tendsto_add_atTop_nat 1)
  have hsplit_sum : ∀ N : ℕ,
      (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((Complex.I / (2 * Real.pi)) * kadenCircleCoeff μ t r m) *
          fourier (T := 2 * Real.pi) m (θ : AddCircle (2 * Real.pi))) =
      (Complex.I / (2 * Real.pi)) *
        ((∑ n ∈ Finset.range N, kadenCircleCoeff μ t r ((n + 1 : ℕ) : ℤ) *
            Complex.exp (Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * θ)) +
          (∑ k ∈ Finset.range (N + 1), kadenCircleCoeff μ t r (-(k : ℤ)) *
            Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * θ))) := by
    intro N
    have hfourier_eq : ∀ m : ℤ, ((Complex.I / (2 * Real.pi)) * kadenCircleCoeff μ t r m) *
          fourier (T := 2 * Real.pi) m (θ : AddCircle (2 * Real.pi)) =
        (Complex.I / (2 * Real.pi)) *
          (kadenCircleCoeff μ t r m * Complex.exp (Complex.I * (m : ℂ) * θ)) := fun m ↦ by
      rw [fourier_coe_apply]
      have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (m : ℂ) * (θ : ℂ) := by
        push_cast
        field_simp [Real.pi_ne_zero]
      rw [harg, mul_assoc]
    simp_rw [hfourier_eq, ← Finset.mul_sum]
    congr 1
    have hdisj : Disjoint (Finset.Icc (-(N : ℤ)) 0) (Finset.Icc 1 (N : ℤ)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_Icc] at hm1 hm2
      omega
    have hunion : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        Finset.Icc (-(N : ℤ)) 0 ∪ Finset.Icc 1 (N : ℤ) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have himg_pos : Finset.Icc 1 (N : ℤ) =
        (Finset.range N).image (fun n : ℕ ↦ ((n + 1 : ℕ) : ℤ)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨hm1, hm2⟩ ↦ ⟨(m - 1).toNat, by omega, by omega⟩,
        fun ⟨n, hn, h⟩ ↦ by
          subst h
          omega⟩
    have himg_nonpos : Finset.Icc (-(N : ℤ)) 0 =
        (Finset.range (N + 1)).image (fun k : ℕ ↦ -(k : ℤ)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨hm1, hm2⟩ ↦ ⟨(-m).toNat, by omega, by omega⟩,
        fun ⟨k, hk, h⟩ ↦ by
          subst h
          omega⟩
    rw [hunion, Finset.sum_union hdisj, add_comm, himg_pos, himg_nonpos,
      Finset.sum_image (fun _ _ _ _ h ↦ by omega),
      Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    push_cast
    rfl
  have hadd := (h1.add h2).const_mul (Complex.I / (2 * Real.pi))
  have htarget : (Complex.I / (2 * Real.pi)) *
      ((((2 - 1 / μ : ℝ) : ℂ) * ∫ s in Ioo (0 : ℝ) r, kadenIntegrand μ t (kadenCirclePt r θ) s) +
        ((2 - 1 / μ : ℝ) : ℂ) * ∫ s in Ioi r, kadenIntegrand μ t (kadenCirclePt r θ) s) =
      kadenVelocity μ t (circleMap 0 r θ) := by
    have hcirc : circleMap 0 r θ = kadenCirclePt r θ := by
      simp [circleMap, kadenCirclePt, mul_comm Complex.I]
    rw [hcirc, kadenVelocity_eq_integral hμ₁ t, ← mul_add ((2 - 1 / μ : ℝ) : ℂ), ← mul_assoc]
    congr 1
    · ring
    · have hunion_Ioi : Ioo (0 : ℝ) r ∪ Ioi r = Ioi (0 : ℝ) \ {r} := by
        ext s
        simp only [mem_union, mem_Ioo, mem_Ioi, Set.mem_sdiff, mem_singleton_iff]
        exact ⟨by rintro (⟨h1, h2⟩ | h1); exacts [⟨h1, h2.ne⟩, ⟨lt_trans hr h1, h1.ne'⟩],
          fun ⟨h1, h2⟩ ↦ by
            rcases lt_trichotomy s r with hlt | rfl | hgt
            exacts [Or.inl ⟨h1, hlt⟩, absurd rfl h2, Or.inr hgt]⟩
      have hdisj_Ioi : Disjoint (Ioo (0 : ℝ) r) (Ioi r) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx2.le hx1.2
      have hae_diff : (Ioi (0 : ℝ) \ {r} : Set ℝ) =ᵐ[volume] Ioi (0 : ℝ) := by
        rw [MeasureTheory.ae_eq_set]
        refine ⟨measure_mono_null (fun x hx ↦ ?_) measure_empty,
          measure_mono_null (t := {r}) (fun x hx ↦ ?_) Real.volume_singleton⟩
        · simp only [Set.mem_sdiff, mem_Ioi] at hx
          exact absurd hx.1.1 hx.2
        · simp only [Set.mem_sdiff, mem_Ioi, not_and, Classical.not_not] at hx
          exact hx.2 hx.1
      rw [← MeasureTheory.setIntegral_union hdisj_Ioi measurableSet_Ioi
        (integrableOn_kaden_circle_inner hμ₁ t hr hne)
        (integrableOn_kaden_circle_outer hμ₁ hμ₂ t hr hne),
        hunion_Ioi, MeasureTheory.setIntegral_congr_set hae_diff]
      rfl
  dsimp only [Function.comp_apply] at hadd
  rw [htarget] at hadd
  refine hadd.congr fun N ↦ (hsplit_sum N).symm

private lemma coeFn_sum_fourierLp_ae (c : ℤ → ℂ) (s : Finset ℤ) :
    ((∑ m ∈ s, c m • @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ m :
        Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) :
      AddCircle (2 * Real.pi) → ℂ) =ᵐ[@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩]
      fun y ↦ ∑ m ∈ s, c m * fourier (T := 2 * Real.pi) m y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards
      [Lp.coeFn_zero ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)]
      with y hy
    rw [hy]
    rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ a)
        (∑ m ∈ s, c m • @fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ m),
      Lp.coeFn_smul (c a) (@fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ a),
      @coeFn_fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ a, ih] with y hadd hsmul hfour hih
    simp only [Pi.add_apply, Pi.smul_apply] at hadd hsmul ⊢
    rw [hadd, hsmul, hfour, hih, smul_eq_mul]

private lemma haarAddCircle_singleton_zero (y : AddCircle (2 * Real.pi)) :
    @AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩ {y} = 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hproj :=
    AddCircle.add_projection_respects_measure (2 * Real.pi) 0 (measurableSet_singleton y)
  have hpre : ((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' {y} ∩ Ioc 0 (0 + 2 * Real.pi) =
      {(AddCircle.equivIoc (2 * Real.pi) 0 y).1} := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro ⟨rfl, hx⟩
      exact (congrArg Subtype.val
        ((AddCircle.equivIoc (2 * Real.pi) 0).apply_symm_apply
          ⟨x, ⟨hx.1, by linarith⟩⟩)).symm
    · rintro rfl
      exact ⟨(AddCircle.equivIoc (2 * Real.pi) 0).symm_apply_apply y,
        (AddCircle.equivIoc (2 * Real.pi) 0 y).2⟩
  rw [hpre, Real.volume_singleton, AddCircle.volume_eq_smul_haarAddCircle, smul_apply,
    smul_eq_mul, mul_eq_zero] at hproj
  rcases hproj with hpi | h0
  · exfalso
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' hpi
  · exact h0

/-- Circular $L^2$ moment identity: for $\mu \in (1/2, 1)$, $t \in \mathbb{R}$, and $r > 0$,
$$\frac{1}{2\pi}\int_0^{2\pi} |v(r e^{i\theta}, t)|^2\,d\theta =
\frac{1}{4\pi^2} \left( \sum_{n=0}^\infty r^{-2n-2} |m_{r,n}(\omega_t)|^2 +
\sum_{k=0}^\infty r^{2(k+1)-2} |M_{r,k+1}(\omega_t)|^2 \right).$$ -/
theorem kaden_circular_l2_eq_moment_series {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖kadenVelocity μ t (circleMap 0 r θ)‖ ^ 2 =
      (1 / (4 * Real.pi ^ 2)) *
        ((∑' n : ℕ, r ^ (-2 * (n : ℤ) - 2) * ‖innerMoment (kadenVorticityMeasure μ t) r n‖ ^ 2) +
          (∑' k : ℕ,
            r ^ (2 * ((k + 1 : ℕ) : ℤ) - 2) *
              ‖outerMoment (kadenVorticityMeasure μ t) r (k + 1)‖ ^ 2)) := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let c : ℤ → ℂ := fun m ↦ (Complex.I / (2 * Real.pi)) * kadenCircleCoeff μ t r m
  let f : ℝ → ℂ := fun θ ↦ kadenVelocity μ t (circleMap 0 r θ)
  let g : AddCircle (2 * Real.pi) → ℂ := AddCircle.liftIoc (2 * Real.pi) 0 f
  have hnorm_c_sq : ∀ m : ℤ,
      ‖c m‖ ^ 2 = (1 / (4 * Real.pi ^ 2)) * ‖kadenCircleCoeff μ t r m‖ ^ 2 := by
    intro m
    dsimp only [c]
    have hnorm_pi : ‖(Complex.I / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      have h2piC : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [norm_div, Complex.norm_I, h2piC, Complex.norm_real,
        Real.norm_of_nonneg Real.two_pi_pos.le]
    rw [norm_mul, hnorm_pi, mul_pow]
    congr 1
    ring
  have hc_mem : Memℓp c 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat]
    have hsq : Summable (fun m : ℤ ↦ ‖c m‖ ^ 2) := by
      simp_rw [hnorm_c_sq]
      exact (summable_norm_kadenCircleCoeff_sq hμ₁ hμ₂ t hr).mul_left _
    simpa [pow_two] using hsq
  let F : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) h2pi) :=
    (@fourierBasis (2 * Real.pi) h2pi).repr.symm ⟨c, hc_mem⟩
  have hF_coeff : ∀ m : ℤ, @fourierCoeff (2 * Real.pi) h2pi ℂ _ _ F m = c m := fun m ↦ by
    rw [← fourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]
  let S : ℕ → Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) h2pi) :=
    fun N ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c m • @fourierLp (2 * Real.pi) h2pi 2 _ m
  have hS_tendsto_F : Tendsto S atTop (𝓝 F) := by
    have hsum_F := @hasSum_fourier_series_L2 (2 * Real.pi) h2pi F
    simp_rw [hF_coeff] at hsum_F
    refine hsum_F.comp (Filter.tendsto_atTop.mpr fun s ↦ Filter.eventually_atTop.mpr
      ⟨s.sup (fun m ↦ m.natAbs), fun N hN m hm ↦ ?_⟩)
    have habs : m.natAbs ≤ N := le_trans (Finset.le_sup hm) hN
    rw [Finset.mem_Icc]
    omega
  have heLpNorm_tendsto : Tendsto (fun N : ℕ ↦
      eLpNorm (⇑(S N) - ⇑F) 2 (@AddCircle.haarAddCircle (2 * Real.pi) h2pi)) atTop (𝓝 0) := by
    have h_eLp : ∀ N : ℕ, eLpNorm (⇑(S N) - ⇑F) 2 (@AddCircle.haarAddCircle (2 * Real.pi) h2pi) =
        ENNReal.ofReal ‖S N - F‖ := fun N ↦ by
      rw [eLpNorm_congr_ae (Lp.coeFn_sub (S N) F).symm, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (S N - F))]
    simp_rw [h_eLp]
    simpa using ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp hS_tendsto_F)
  obtain ⟨ns, hns_mono, hF_ae⟩ := (MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num) heLpNorm_tendsto).exists_seq_tendsto_ae
  have hS_ae : ∀ᵐ y ∂(@AddCircle.haarAddCircle (2 * Real.pi) h2pi), ∀ N : ℕ,
      (S N) y = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c m * fourier (T := 2 * Real.pi) m y :=
    ae_all_iff.mpr fun N ↦ coeFn_sum_fourierLp_ae c (Finset.Icc (-(N : ℤ)) (N : ℤ))
  let θ₀ : ℝ := (t / (2 * Real.pi)) * r ^ (-1 / μ)
  have hy₀_ae : ∀ᵐ y ∂(@AddCircle.haarAddCircle (2 * Real.pi) h2pi),
      y ≠ (θ₀ : AddCircle (2 * Real.pi)) :=
    compl_mem_ae_iff.mpr (haarAddCircle_singleton_zero _)
  have hFg :
      (F : AddCircle (2 * Real.pi) → ℂ) =ᵐ[@AddCircle.haarAddCircle (2 * Real.pi) h2pi] g := by
    filter_upwards [hF_ae, hS_ae, hy₀_ae] with y hlim1 hS_eq hy₀
    let θ : ℝ := (AddCircle.equivIoc (2 * Real.pi) 0 y).1
    have hθ_mem : θ ∈ Ioc 0 (0 + 2 * Real.pi) := (AddCircle.equivIoc (2 * Real.pi) 0 y).2
    have hθ_coe : (θ : AddCircle (2 * Real.pi)) = y :=
      (AddCircle.equivIoc (2 * Real.pi) 0).symm_apply_apply y
    have hne : kadenCirclePt r θ ≠ kadenSpiralRadiusParam μ t r := by
      intro heq
      apply hy₀
      rw [← hθ_coe]
      have hexp_eq : Complex.exp (Complex.I * θ) = Complex.exp (Complex.I * θ₀) := by
        apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
        simpa [kadenCirclePt, kadenSpiralRadiusParam_def, θ₀] using heq
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have hreal : θ - θ₀ = k • (2 * Real.pi) := by
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, one_mul, zero_mul, add_zero, sub_zero, Complex.add_im,
          Complex.intCast_re, Complex.intCast_im, mul_zero, zero_add, Complex.re_ofNat,
          Complex.im_ofNat] at him
        rw [zsmul_eq_mul]
        linarith
      rw [QuotientAddGroup.eq_iff_sub_mem]
      exact ⟨k, by rw [hreal]⟩
    have hlim2 : Tendsto (fun i : ℕ ↦ (S (ns i)) y) atTop (𝓝 (g y)) := by
      have hg_eq : g y = f θ := by
        rw [← hθ_coe]
        exact AddCircle.liftIoc_coe_apply hθ_mem
      rw [hg_eq]
      refine ((tendsto_kaden_symm_fourier_sum hμ₁ hμ₂ t hr hne).comp
        hns_mono.tendsto_atTop).congr fun i ↦ ?_
      dsimp only [Function.comp_apply, c]
      rw [hS_eq (ns i), ← hθ_coe]
    exact tendsto_nhds_unique hlim1 hlim2
  have hg_memLp_vol : MemLp g 2 (volume : Measure (AddCircle (2 * Real.pi))) :=
    (@MemLp.of_haarAddCircle (2 * Real.pi) h2pi g 2 ((MeasureTheory.Lp.memLp F).ae_eq hFg))
  have h0_pos : (0 : ℝ) < 0 + 2 * Real.pi := by linarith [Real.two_pi_pos]
  have hf_memLp0 : MemLp f 2 (volume.restrict (Ioc 0 (0 + 2 * Real.pi))) := by
    have hmp := @AddCircle.measurePreserving_mk (2 * Real.pi) h2pi 0
    have hcomp : MemLp (g ∘ ((↑) : ℝ → AddCircle (2 * Real.pi))) 2
        (volume.restrict (Ioc 0 (0 + 2 * Real.pi))) :=
      hg_memLp_vol.comp_measurePreserving hmp
    refine hcomp.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact AddCircle.liftIoc_coe_apply hθ
  have hfourier_eq : ∀ m : ℤ, fourierCoeffOn h0_pos f m = c m := fun m ↦ by
    rw [← @fourierCoeff_liftIoc_eq (2 * Real.pi) h2pi 0 f m,
      fourierCoeff_congr_ae hFg.symm, hF_coeff]
  have hparseval := tsum_sq_fourierCoeffOn h0_pos hf_memLp0
  simp_rw [hfourier_eq, hnorm_c_sq] at hparseval
  rw [tsum_mul_left, tsum_norm_kadenCircleCoeff_sq hμ₁ hμ₂ t hr, zero_add, sub_zero, smul_eq_mul,
    ← one_div] at hparseval
  exact hparseval.symm

/-! ### Origin spherical $L^2$ decay ($\mu \in (2/3, 1)$) and non-decay ($\mu = 2/3$) -/

private lemma kaden_spherical_average_le {μ : ℝ} (hμ₁ : 1 / 2 < μ) (hμ₂ : μ < 1) (t : ℝ)
    {r : ℝ} (hr : 0 < r) :
    r * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖kadenVelocity μ t (circleMap 0 r θ)‖ ^ 2 ≤
      ((1 / (2 * Real.pi)) *
        ((1 + ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) +
          ((1 / (1 / μ - 1)) ^ 2 + ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2))) *
        r ^ (3 - 2 / μ) := by
  have hμ0 : 0 < μ := by linarith
  have h1m_pos : 0 < 1 / μ - 1 := by
    rw [sub_pos, lt_div_iff₀ hμ0]
    linarith
  have hbase_sum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  set B : ℝ := ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2
  have hinner_sum : ∑' n : ℕ, kadenWeightedInner μ t r n ≤ r ^ (2 - 2 / μ) * (1 + B) := by
    dsimp only [kadenWeightedInner]
    rw [(summable_kaden_innerMoment_sq hμ₁ hμ₂ t hr).tsum_eq_zero_add, mul_add, mul_one]
    refine add_le_add ?_ ?_
    · rw [norm_kaden_innerMoment_zero hμ₁ t hr, Int.ofNat_zero, mul_zero, zero_sub,
        ← Real.rpow_intCast, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr.le,
        ← Real.rpow_add hr]
      exact le_of_eq (by congr 1; push_cast; ring)
    · rw [← tsum_mul_left]
      exact ((summable_nat_add_iff 1).mpr (summable_kaden_innerMoment_sq hμ₁ hμ₂ t hr)).tsum_le_tsum
        (kaden_innerMoment_sq_term_le hμ₁ hμ₂ t hr) (hbase_sum.mul_left _)
  have houter_sum : ∑' k : ℕ, kadenWeightedOuter μ t r k ≤
      r ^ (2 - 2 / μ) * ((1 / (1 / μ - 1)) ^ 2 + B) := by
    dsimp only [kadenWeightedOuter]
    rw [(summable_kaden_outerMoment_sq hμ₁ hμ₂ t hr).tsum_eq_zero_add, mul_add]
    refine add_le_add ?_ ?_
    · have hbd1 := kaden_outerMoment_bound hμ₁ hμ₂ t hr le_rfl
      have hbd1' : ‖outerMoment (kadenVorticityMeasure μ t) r 1‖ ≤
          (1 / (1 / μ - 1)) * r ^ (1 - 1 / μ) := by
        refine hbd1.trans_eq ?_
        push_cast
        have hden1 : -(1 : ℝ) + 2 - 1 / μ = -(1 / μ - 1) := by ring
        rw [hden1, div_neg, neg_neg]
        congr 2
        ring
      have hsq1 : ‖outerMoment (kadenVorticityMeasure μ t) r 1‖ ^ 2 ≤
          (1 / (1 / μ - 1)) ^ 2 * (r ^ (1 - 1 / μ)) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hbd1' 2
      have hpow0 : r ^ (2 * ((0 + 1 : ℕ) : ℤ) - 2) = 1 := by norm_num
      rw [zero_add, hpow0, one_mul]
      refine hsq1.trans_eq ?_
      rw [mul_comm, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr.le]
      congr 2
      push_cast
      ring
    · rw [← tsum_mul_left]
      exact ((summable_nat_add_iff 1).mpr (summable_kaden_outerMoment_sq hμ₁ hμ₂ t hr)).tsum_le_tsum
        (kaden_outerMoment_sq_term_le hμ₁ hμ₂ t hr) (hbase_sum.mul_left _)
  have hcops := kaden_circular_l2_eq_moment_series hμ₁ hμ₂ t hr
  have hscaled : r * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖kadenVelocity μ t (circleMap 0 r θ)‖ ^ 2 =
      ((1 / (2 * Real.pi)) * r) *
        ((∑' n : ℕ, kadenWeightedInner μ t r n) + (∑' k : ℕ, kadenWeightedOuter μ t r k)) := by
    have hmul := congrArg (fun x : ℝ ↦ (2 * Real.pi * r) * x) hcops
    have hlhs : (2 * Real.pi * r) *
        ((1 / (2 * Real.pi)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖kadenVelocity μ t (circleMap 0 r θ)‖ ^ 2) =
        r * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖kadenVelocity μ t (circleMap 0 r θ)‖ ^ 2 := by
      field_simp [Real.pi_ne_zero]
    have hrhs : (2 * Real.pi * r) * (1 / (4 * Real.pi ^ 2)) = (1 / (2 * Real.pi)) * r := by
      field_simp [Real.pi_ne_zero]
      ring
    change (2 * Real.pi * r) * ((1 / (2 * Real.pi)) * _) =
      (2 * Real.pi * r) * ((1 / (4 * Real.pi ^ 2)) * _) at hmul
    rw [hlhs, ← mul_assoc, hrhs] at hmul
    exact hmul
  rw [hscaled]
  have hr_comb : r * r ^ (2 - 2 / μ) = r ^ (3 - 2 / μ) := by
    calc r * r ^ (2 - 2 / μ) = r ^ (1 : ℝ) * r ^ (2 - 2 / μ) := by rw [Real.rpow_one]
      _ = r ^ (1 + (2 - 2 / μ)) := (Real.rpow_add hr _ _).symm
      _ = r ^ (3 - 2 / μ) := by
          congr 1
          ring
  calc ((1 / (2 * Real.pi)) * r) *
        ((∑' n : ℕ, kadenWeightedInner μ t r n) + (∑' k : ℕ, kadenWeightedOuter μ t r k))
      ≤ ((1 / (2 * Real.pi)) * r) *
          (r ^ (2 - 2 / μ) * (1 + B) + r ^ (2 - 2 / μ) * ((1 / (1 / μ - 1)) ^ 2 + B)) := by gcongr
    _ = ((1 / (2 * Real.pi)) * ((1 + B) + ((1 / (1 / μ - 1)) ^ 2 + B))) *
          (r * r ^ (2 - 2 / μ)) := by ring
    _ = ((1 / (2 * Real.pi)) * ((1 + B) + ((1 / (1 / μ - 1)) ^ 2 + B))) * r ^ (3 - 2 / μ) := by
        rw [hr_comb]

/-- Origin spherical $L^2$ decay: for $\mu \in (2/3, 1)$, the spherical $L^2$ average
$\int_{\partial B(0,r)} |v(x, t)|^2\,dS(x) = r \int_0^{2\pi} |v(r e^{i\theta}, t)|^2\,d\theta$
converges to $0$ as $r \to 0^+$. -/
theorem kaden_spherical_average_tendsto_zero {μ : ℝ} (hμ₁ : 2 / 3 < μ) (hμ₂ : μ < 1) (t : ℝ) :
    Tendsto
      (fun r : ℝ ↦
        r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖kadenVelocity μ t (circleMap 0 r θ)‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hμ_half : 1 / 2 < μ := by linarith
  have hμ0 : 0 < μ := by linarith
  have hexp_pos : 0 < 3 - 2 / μ := by
    rw [sub_pos, div_lt_iff₀ hμ0]
    linarith
  let C : ℝ := (1 / (2 * Real.pi)) *
    ((1 + ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) +
      ((1 / (1 / μ - 1)) ^ 2 + ∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2))
  have hrpow_tendsto : Tendsto (fun r : ℝ ↦ C * r ^ (3 - 2 / μ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ r ^ (3 - 2 / μ)) (𝓝[>] 0) (𝓝 0) := by
      refine ((tendsto_rpow_neg_atTop hexp_pos).comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      dsimp only [Function.comp_apply]
      rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg]
    simpa using h0.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_tendsto ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mul_nonneg hr.le
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact kaden_spherical_average_le hμ_half hμ₂ t hr

/-- At the critical exponent $\mu = 2/3$, the spherical $L^2$ average over $\partial B(0, r)$
is bounded below by $\frac{1}{2\pi}$ for every $r > 0$. -/
theorem kaden_spherical_average_two_thirds_ge (t : ℝ) {r : ℝ} (hr : 0 < r) :
    1 / (2 * Real.pi) ≤
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖kadenVelocity (2 / 3) t (circleMap 0 r θ)‖ ^ 2 := by
  have h12 : (1 : ℝ) / 2 < 2 / 3 := by norm_num
  have h23 : (2 : ℝ) / 3 < 1 := by norm_num
  have hcops := kaden_circular_l2_eq_moment_series h12 h23 t hr
  have hsum_in := summable_kaden_innerMoment_sq h12 h23 t hr
  have hterm0 : kadenWeightedInner (2 / 3) t r 0 ≤
      (∑' n : ℕ, kadenWeightedInner (2 / 3) t r n) +
        (∑' k : ℕ, kadenWeightedOuter (2 / 3) t r k) := by
    have h0 : kadenWeightedInner (2 / 3) t r 0 ≤
        ∑' n : ℕ, kadenWeightedInner (2 / 3) t r n :=
      hsum_in.le_tsum 0 fun _ _ ↦ by positivity
    have hout0 : 0 ≤ ∑' k : ℕ, kadenWeightedOuter (2 / 3) t r k :=
      tsum_nonneg fun _ ↦ by
        dsimp only [kadenWeightedOuter]
        positivity
    linarith
  have h0_val : kadenWeightedInner (2 / 3) t r 0 = r⁻¹ := by
    dsimp only [kadenWeightedInner]
    rw [norm_kaden_innerMoment_zero h12 t hr, Int.ofNat_zero, mul_zero, zero_sub,
      ← Real.rpow_intCast, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr.le,
      ← Real.rpow_add hr, ← Real.rpow_neg_one]
    congr 1
    push_cast
    norm_num
  have hlow_circle : (1 / (4 * Real.pi ^ 2)) * r⁻¹ ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖kadenVelocity (2 / 3) t (circleMap 0 r θ)‖ ^ 2 := by
    rw [hcops, ← h0_val]
    exact mul_le_mul_of_nonneg_left hterm0 (by positivity)
  calc 1 / (2 * Real.pi) = (2 * Real.pi * r) * ((1 / (4 * Real.pi ^ 2)) * r⁻¹) := by
        field_simp [Real.pi_ne_zero, hr.ne']
        norm_num
    _ ≤ (2 * Real.pi * r) *
          ((1 / (2 * Real.pi)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖kadenVelocity (2 / 3) t (circleMap 0 r θ)‖ ^ 2) := by
        gcongr
    _ = r * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖kadenVelocity (2 / 3) t (circleMap 0 r θ)‖ ^ 2 := by
        field_simp [Real.pi_ne_zero]

/-- At the critical exponent $\mu = 2/3$, the spherical $L^2$ average over $\partial B(0, r)$
does not converge to $0$ as $r \to 0^+$. -/
theorem kaden_spherical_average_two_thirds_not_tendsto_zero (t : ℝ) :
    ¬Tendsto
      (fun r : ℝ ↦
        r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖kadenVelocity (2 / 3) t (circleMap 0 r θ)‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  intro htend
  have hle : 1 / (2 * Real.pi) ≤ (0 : ℝ) := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact kaden_spherical_average_two_thirds_ge t hr
  linarith [one_div_pos.mpr Real.two_pi_pos]

end Papers.arxiv_2305_15356
