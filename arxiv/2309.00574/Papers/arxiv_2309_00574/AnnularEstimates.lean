module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On blow-up
   conditions for nonlinear higher order evolution inequalities", arXiv:2309.00574,
   https://arxiv.org/abs/2309.00574, DOI: https://doi.org/10.1007/s00028-024-01027-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00574.Cutoff

import PaperLib.MeasureTheory.Integral.HolderEquality
import Mathlib.Analysis.Convex.Integral

/-!
# Annular Cylinder Energy Estimates on Dyadic Spacetime Shells

Annular $L^p$ and $L^1$ cylinder energy bounds and alternative lower-bound / energy-increment
dichotomies across the dyadic spacetime shell
$Q_R^\varkappa \setminus Q_{R/2}^\varkappa$ for weak solutions of higher-order evolution
inequalities in A. A. Kon'kov and A. E. Shishkov, *On blow-up conditions for nonlinear higher order
evolution inequalities* (`sn-konkov-shishkov.tex`, arXiv:2309.00574).

## Main declarations

- **Slow-diffusion ($p \ge 1$) annular cylinder energy estimates**:
  `cylinderEnergy_half_le_annular_slow_of_ballIntegral_nonneg`,
  `cylinderEnergy_half_le_annular_slow`.
- **Fast-diffusion ($0 < p < 1$) annular cylinder energy estimates**:
  `cylinderEnergy_half_le_annular_fast_of_ballIntegral_nonneg`,
  `cylinderEnergy_half_le_annular_fast`.
- **Slow-diffusion ($p \ge 1$) annular energy-step dichotomies**:
  `annular_energy_step_slow_of_ballIntegral_nonneg`,
  `annular_energy_step_slow`.
- **Fast-diffusion ($0 < p < 1$) annular energy-step dichotomies**:
  `annular_energy_step_fast_of_ballIntegral_nonneg`,
  `annular_energy_step_fast`.

## Source correspondence

- `sn-konkov-shishkov.tex`:
  - Section 3 (`\label{L3.6}`, lines 2053–2171):
    `cylinderEnergy_half_le_annular_slow`,
    `cylinderEnergy_half_le_annular_slow_of_ballIntegral_nonneg`.
  - Section 3 (`\label{L3.7}`, lines 2173–2248):
    `cylinderEnergy_half_le_annular_fast`,
    `cylinderEnergy_half_le_annular_fast_of_ballIntegral_nonneg`.
  - Section 3 (`\label{L3.8}`, lines 2250–2575):
    `annular_energy_step_slow`,
    `annular_energy_step_slow_of_ballIntegral_nonneg`.
  - Section 3 (`\label{L3.9}`, lines 2577–2678):
    `annular_energy_step_fast`,
    `annular_energy_step_fast_of_ballIntegral_nonneg`.
  - Remark (`\label{R3.1}`, lines 4012–4035): concentric ball-integral initial-trace variants
    `*_of_ballIntegral_nonneg`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace Papers.arxiv_2309_00574

section AnnularHelpers

private noncomputable def annularVolConst (n : ℕ) (κ : ℝ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
    (1 - (2 : ℝ) ^ (-((n : ℝ) + κ)))

private lemma annularVolConst_pos (n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    0 < annularVolConst n κ := by
  have hexp_neg : -((n : ℝ) + κ) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have htwo_lt : (2 : ℝ) ^ (-((n : ℝ) + κ)) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_neg
  exact mul_pos
    (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)
    (sub_pos.mpr htwo_lt)

private lemma annular_volume_ne_zero_and_ne_top {n : ℕ} {R κ : ℝ} (hR : 0 < R) (hκ : 0 < κ) :
    volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ) ≠ 0 ∧
      volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ) ≠ ⊤ := by
  have hpos := ENNReal.toReal_pos_iff.mp
    (toReal_volume_scaledCylinder_sdiff_half_pos (n := n) hR hκ)
  exact ⟨hpos.1.ne', hpos.2.ne⟩

private lemma cylinderEnergy_half_le_sdiff_powers_of_ballIntegral_nonneg {n k m : ℕ}
    {A p κ : ℝ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → (∀ ρ ∈ Set.Ioo (R / 2) R,
        0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      C * cylinderEnergy n κ f u (R / 2) ≤
        (1 / R ^ ((k : ℝ) * κ)) *
          (∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|) +
        (1 / R ^ (m : ℝ)) *
          (∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    cylinderEnergy_le_sdiff_sum_of_ballIntegral_nonneg hn hk hm hA hp hκ
  have htwo_lt : (2 : ℝ) ^ (-κ) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hκ)
  let c_t : ℝ := (1 - (2 : ℝ) ^ (-κ)) ^ k
  have hct_pos : 0 < c_t := pow_pos (sub_pos.mpr htwo_lt) k
  let M : ℝ := max (c_t⁻¹) ((2 : ℝ) ^ m)
  have hM_pos : 0 < M := lt_of_lt_of_le (inv_pos.mpr hct_pos) (le_max_left _ _)
  refine ⟨C₀ / M, div_pos hC₀_pos hM_pos,
    fun {a uInit f u R} ha huInit hf hu hR hball ↦ ?_⟩
  let S := scaledCylinder n R κ \ scaledCylinder n (R / 2) κ
  have hbound := hC₀ ha huInit hf hu (half_pos hR) le_rfl (half_lt_self hR)
    (by linarith) hball
  have htime_den : (R ^ κ - (R / 2) ^ κ) ^ k = c_t * R ^ ((k : ℝ) * κ) := by
    have hhalf_rpow : (R / 2) ^ κ = (2 : ℝ) ^ (-κ) * R ^ κ := by
      rw [div_eq_mul_inv, Real.mul_rpow hR.le (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), mul_comm]
    rw [hhalf_rpow, show R ^ κ - (2 : ℝ) ^ (-κ) * R ^ κ = (1 - (2 : ℝ) ^ (-κ)) * R ^ κ by ring,
      mul_pow, ← Real.rpow_natCast (R ^ κ) k, ← Real.rpow_mul hR.le, mul_comm κ (k : ℝ)]
  have htime_coeff : 1 / (R ^ κ - (R / 2) ^ κ) ^ k = c_t⁻¹ * (1 / R ^ ((k : ℝ) * κ)) := by
    rw [htime_den]; ring
  have hspace_coeff : 1 / (R - R / 2) ^ m = (2 : ℝ) ^ m * (1 / R ^ (m : ℝ)) := by
    rw [show R - R / 2 = R / 2 by ring, div_pow, one_div_div, ← Real.rpow_natCast R m,
      div_eq_mul_inv, one_div]
  have hI1_nn : 0 ≤ (1 / R ^ ((k : ℝ) * κ)) * ∫ z in S, |u z| :=
    mul_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg hR.le _))
      (setIntegral_nonneg ((measurableSet_scaledCylinder n R κ).diff
        (measurableSet_scaledCylinder n (R / 2) κ)) fun _ _ ↦ abs_nonneg _)
  have hIp_nn : 0 ≤ (1 / R ^ (m : ℝ)) * ∫ z in S, |u z| ^ p :=
    mul_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg hR.le _))
      (setIntegral_nonneg ((measurableSet_scaledCylinder n R κ).diff
        (measurableSet_scaledCylinder n (R / 2) κ)) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have htotal : C₀ * cylinderEnergy n κ f u (R / 2) ≤
      M * ((1 / R ^ ((k : ℝ) * κ)) * (∫ z in S, |u z|) +
        (1 / R ^ (m : ℝ)) * (∫ z in S, |u z| ^ p)) := by
    refine hbound.trans ?_
    rw [htime_coeff, hspace_coeff, mul_assoc, mul_assoc, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hI1_nn)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hIp_nn)
  rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
  exact htotal.trans_eq (mul_comm _ _)

private lemma annular_abs_integral_le {n k m : ℕ} {p κ : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ}
    (hp : 1 ≤ p) (hR : 0 < R) (hκ : 0 < κ) (hu : IsGlobalWeakSolution n k m p a uInit f u) :
    ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ≤
      (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal *
        ((1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
          ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p) ^ (1 / p) := by
  let S := scaledCylinder n R κ \ scaledCylinder n (R / 2) κ
  let V := (volume S).toReal
  have hV_pos : 0 < V := toReal_volume_scaledCylinder_sdiff_half_pos hR hκ
  have hS_lt_top : volume S < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt (volume_scaledCylinder_lt_top n R κ)
  have hw_int : Integrable (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ (1 : ℝ))
      (volume.restrict S) := integrableOn_const hS_lt_top.ne
  rcases isGlobalWeakSolution_iff.mp hu with ⟨hu1, hup, _, _⟩
  have hu1_S := hu1.integrableOn_of_subset_scaledCylinder
    (Set.sdiff_subset : S ⊆ scaledCylinder n R κ)
  have hup_S : Integrable (fun z ↦ (1 : ℝ) * |u z| ^ p) (volume.restrict S) := by
    simpa only [one_mul] using (hup.integrableOn_abs_rpow_of_subset_scaledCylinder
      (zero_lt_one.trans_le hp) (Set.sdiff_subset : S ⊆ scaledCylinder n R κ)).integrable
  have hhold := integral_mul_abs_le_weighted_power_mean hp
    (Eventually.of_forall fun _ ↦ zero_le_one) hw_int hu1_S.aestronglyMeasurable hup_S
  simp only [one_mul] at hhold
  have hone_int : ∫ _ in S, (1 : ℝ) = V := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  rw [hone_int] at hhold
  have hIp_nn : 0 ≤ ∫ z in S, |u z| ^ p :=
    setIntegral_nonneg ((measurableSet_scaledCylinder n R κ).diff
      (measurableSet_scaledCylinder n (R / 2) κ)) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  change _ ≤ V * ((1 / V) * ∫ z in S, |u z| ^ p) ^ (1 / p)
  refine hhold.trans_eq ?_
  rw [Real.mul_rpow (one_div_nonneg.mpr hV_pos.le) hIp_nn, one_div V, Real.inv_rpow hV_pos.le,
    ← Real.rpow_neg hV_pos.le, ← mul_assoc,
    show V * V ^ (-(1 / p)) = V ^ (1 : ℝ) * V ^ (-(1 / p)) by rw [Real.rpow_one],
    ← Real.rpow_add hV_pos, ← sub_eq_add_neg]

private lemma annular_rpow_integral_le {n k m : ℕ} {p κ : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R) (hκ : 0 < κ)
    (hu : IsGlobalWeakSolution n k m p a uInit f u) :
    ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p ≤
      (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal *
        ((1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
          ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|) ^ p := by
  let S := scaledCylinder n R κ \ scaledCylinder n (R / 2) κ
  let V := (volume S).toReal
  have hV_pos : 0 < V := toReal_volume_scaledCylinder_sdiff_half_pos hR hκ
  have hS_lt_top : volume S < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt (volume_scaledCylinder_lt_top n R κ)
  have hw_int : Integrable (fun _ : EuclideanSpace ℝ (Fin n) × ℝ ↦ (1 : ℝ))
      (volume.restrict S) := integrableOn_const hS_lt_top.ne
  rcases isGlobalWeakSolution_iff.mp hu with ⟨hu1, hup, _, _⟩
  have hu1_S := hu1.integrableOn_of_subset_scaledCylinder
    (Set.sdiff_subset : S ⊆ scaledCylinder n R κ)
  have hup_S := hup.integrableOn_abs_rpow_of_subset_scaledCylinder hp0
    (Set.sdiff_subset : S ⊆ scaledCylinder n R κ)
  have hpow_abs : (fun z ↦ |(|u z| ^ p)|) = fun z ↦ |u z| ^ p := by
    ext z; exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
  have hpow_eq : (fun z ↦ |(|u z| ^ p)| ^ (1 / p)) = fun z ↦ |u z| := by
    ext z
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hwh_int : Integrable (fun z ↦ (1 : ℝ) * |(|u z| ^ p)| ^ (1 / p)) (volume.restrict S) := by
    simpa only [one_mul, hpow_eq] using hu1_S.abs
  have hhold := integral_mul_abs_le_weighted_power_mean (q := 1 / p)
    ((one_le_div hp0).mpr hp1.le) (Eventually.of_forall fun _ ↦ zero_le_one) hw_int
    hup_S.aestronglyMeasurable hwh_int
  simp_rw [one_mul, hpow_abs, hpow_eq, one_div_one_div, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def] at hhold
  have hI1_nn : 0 ≤ ∫ z in S, |u z| :=
    setIntegral_nonneg ((measurableSet_scaledCylinder n R κ).diff
      (measurableSet_scaledCylinder n (R / 2) κ)) fun _ _ ↦ abs_nonneg _
  change _ ≤ V * ((1 / V) * ∫ z in S, |u z|) ^ p
  refine hhold.trans_eq ?_
  rw [Real.mul_rpow (one_div_nonneg.mpr hV_pos.le) hI1_nn, one_div V, Real.inv_rpow hV_pos.le,
    ← Real.rpow_neg hV_pos.le, ← mul_assoc,
    show V * V ^ (-p) = V ^ (1 : ℝ) * V ^ (-p) by rw [Real.rpow_one],
    ← Real.rpow_add hV_pos, ← sub_eq_add_neg]

private lemma annular_jensen_slow {n k m : ℕ} {p κ : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ}
    (hp : 0 < p) (hR : 0 < R) (hκ : 0 < κ)
    (hf : IsAdmissibleNonlinearity p f) (hu : IsGlobalWeakSolution n k m p a uInit f u) :
    annularVolConst n κ * R ^ ((n : ℝ) + κ) *
        f (((1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
          ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p) ^ (1 / p)) ≤
      cylinderEnergy n κ f u R - cylinderEnergy n κ f u (R / 2) := by
  let S := scaledCylinder n R κ \ scaledCylinder n (R / 2) κ
  obtain ⟨hS_ne0, hS_netop⟩ := annular_volume_ne_zero_and_ne_top (n := n) hR hκ
  have hV_pos : 0 < (volume S).toReal := toReal_volume_scaledCylinder_sdiff_half_pos hR hκ
  have hV_eq : (volume S).toReal = annularVolConst n κ * R ^ ((n : ℝ) + κ) :=
    toReal_volume_scaledCylinder_sdiff_half hR hκ
  rcases isGlobalWeakSolution_iff.mp hu with ⟨_, hup, huf, _⟩
  have hup_S := hup.integrableOn_abs_rpow_of_subset_scaledCylinder hp
    (Set.sdiff_subset : S ⊆ scaledCylinder n R κ)
  have huf_S := huf.integrableOn_of_subset_scaledCylinder
    (Set.sdiff_subset : S ⊆ scaledCylinder n R κ)
  have hcomp_eq : ((fun ζ : ℝ ↦ f (ζ ^ (1 / p))) ∘ fun z ↦ |u z| ^ p) = fun z ↦ f |u z| := by
    ext z; dsimp
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
  have hjens := hf.convexOn_rpow.map_set_average_le (hf.continuousOn_rpow hp) isClosed_Ici
    hS_ne0 hS_netop (Eventually.of_forall fun z ↦ Real.rpow_nonneg (abs_nonneg (u z)) p)
    hup_S (hcomp_eq ▸ huf_S)
  have havg_up : (1 / (volume S).toReal) * ∫ z in S, |u z| ^ p = ⨍ z in S, |u z| ^ p ∂volume := by
    rw [setAverage_eq, measureReal_def, smul_eq_mul, one_div]
  have havg_f : ⨍ z in S, f ((|u z| ^ p) ^ (1 / p)) ∂volume =
      (1 / (volume S).toReal) * ∫ z in S, f |u z| := by
    rw [show (fun z ↦ f ((|u z| ^ p) ^ (1 / p))) = fun z ↦ f |u z| from hcomp_eq,
      setAverage_eq, measureReal_def, smul_eq_mul, one_div]
  have hmul := mul_le_mul_of_nonneg_left (hjens.trans_eq havg_f) hV_pos.le
  rw [← havg_up, ← mul_assoc, mul_one_div_cancel hV_pos.ne', one_mul,
    ← cylinderEnergy_sub_eq_setIntegral_sdiff huf (half_pos hR) (half_le_self hR.le) hκ]
    at hmul
  rw [← hV_eq]
  exact hmul

private lemma annular_jensen_fast {n k m : ℕ} {p κ : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hκ : 0 < κ)
    (hf : IsAdmissibleNonlinearity p f) (hu : IsGlobalWeakSolution n k m p a uInit f u) :
    annularVolConst n κ * R ^ ((n : ℝ) + κ) *
        f ((1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
          ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|) ≤
      cylinderEnergy n κ f u R - cylinderEnergy n κ f u (R / 2) := by
  let S := scaledCylinder n R κ \ scaledCylinder n (R / 2) κ
  obtain ⟨hS_ne0, hS_netop⟩ := annular_volume_ne_zero_and_ne_top (n := n) hR hκ
  have hV_pos : 0 < (volume S).toReal := toReal_volume_scaledCylinder_sdiff_half_pos hR hκ
  have hV_eq : (volume S).toReal = annularVolConst n κ * R ^ ((n : ℝ) + κ) :=
    toReal_volume_scaledCylinder_sdiff_half hR hκ
  rcases isGlobalWeakSolution_iff.mp hu with ⟨hu1, _, huf, _⟩
  have hu1_S := (hu1.integrableOn_of_subset_scaledCylinder
    (Set.sdiff_subset : S ⊆ scaledCylinder n R κ)).abs
  have huf_S := huf.integrableOn_of_subset_scaledCylinder
    (Set.sdiff_subset : S ⊆ scaledCylinder n R κ)
  have hjens := hf.convexOn.map_set_average_le hf.continuousOn isClosed_Ici hS_ne0 hS_netop
    (Eventually.of_forall fun z ↦ abs_nonneg (u z)) hu1_S huf_S
  have havg_u : (1 / (volume S).toReal) * ∫ z in S, |u z| = ⨍ z in S, |u z| ∂volume := by
    rw [setAverage_eq, measureReal_def, smul_eq_mul, one_div]
  have havg_f : ⨍ z in S, f |u z| ∂volume = (1 / (volume S).toReal) * ∫ z in S, f |u z| := by
    rw [setAverage_eq, measureReal_def, smul_eq_mul, one_div]
  have hmul := mul_le_mul_of_nonneg_left (hjens.trans_eq havg_f) hV_pos.le
  rw [← havg_u, ← mul_assoc, mul_one_div_cancel hV_pos.ne', one_mul,
    ← cylinderEnergy_sub_eq_setIntegral_sdiff huf (half_pos hR) (half_le_self hR.le) hκ]
    at hmul
  rw [← hV_eq]
  exact hmul

end AnnularHelpers

/-! ### 1. Slow-Diffusion ($p \ge 1$) Annular Cylinder Energy Estimate -/

section SlowAnnular

/-- Annular $L^p$ cylinder energy bound in the slow-diffusion regime $p \ge 1$ under nonnegativity
of concentric ball integrals of the highest initial trace $u_{k - 1}$ on $(R / 2, R)$. -/
theorem cylinderEnergy_half_le_annular_slow_of_ballIntegral_nonneg {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 1 ≤ p) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → (∀ ρ ∈ Set.Ioo (R / 2) R,
        0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      (C / R ^ ((n : ℝ) + κ - m)) * cylinderEnergy n κ f u (R / 2) ≤
        (1 / R ^ ((k : ℝ) * κ - m)) *
          ((1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
            ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p) ^ (1 / p) +
        (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
          ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := cylinderEnergy_half_le_sdiff_powers_of_ballIntegral_nonneg
    hn hk hm hA (zero_lt_one.trans_le hp) hκ
  let cV := annularVolConst n κ
  have hcV_pos : 0 < cV := annularVolConst_pos n hκ
  refine ⟨C₀ / cV, div_pos hC₀_pos hcV_pos,
    fun {a uInit f u R} ha huInit hf hu hR hball ↦ ?_⟩
  let S := scaledCylinder n R κ \ scaledCylinder n (R / 2) κ
  let V := (volume S).toReal
  have hV_eq : V = cV * R ^ ((n : ℝ) + κ) := toReal_volume_scaledCylinder_sdiff_half hR hκ
  have hhold := annular_abs_integral_le hp hR hκ hu
  have hbase := hC₀ ha huInit hf hu hR hball
  have hE_le : C₀ * cylinderEnergy n κ f u (R / 2) ≤
      (1 / R ^ ((k : ℝ) * κ)) * (V * ((1 / V) * ∫ z in S, |u z| ^ p) ^ (1 / p)) +
      (1 / R ^ (m : ℝ)) * (V * ((1 / V) * ∫ z in S, |u z| ^ p)) := by
    have hV_ne : (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal ≠ 0 :=
      (toReal_volume_scaledCylinder_sdiff_half_pos hR hκ).ne'
    refine hbase.trans (add_le_add
      (mul_le_mul_of_nonneg_left hhold (one_div_nonneg.mpr (Real.rpow_nonneg hR.le _)))
      (le_of_eq ?_))
    dsimp only [V, S]; field_simp [hV_ne]
  have hRm_ne : R ^ (m : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hRk_ne : R ^ ((k : ℝ) * κ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hrpow1 : (1 / R ^ ((k : ℝ) * κ)) * (cV * R ^ ((n : ℝ) + κ)) =
      cV * R ^ ((n : ℝ) + κ - m) * (1 / R ^ ((k : ℝ) * κ - m)) := by
    rw [one_div, one_div, Real.rpow_sub hR, Real.rpow_sub hR]
    field_simp [hRm_ne, hRk_ne]
  have hrpow2 : (1 / R ^ (m : ℝ)) * (cV * R ^ ((n : ℝ) + κ)) = cV * R ^ ((n : ℝ) + κ - m) := by
    rw [one_div, Real.rpow_sub hR, div_eq_mul_inv]
    ring
  have hcomb : C₀ * cylinderEnergy n κ f u (R / 2) ≤ cV * R ^ ((n : ℝ) + κ - m) *
      ((1 / R ^ ((k : ℝ) * κ - m)) * ((1 / V) * ∫ z in S, |u z| ^ p) ^ (1 / p) +
        (1 / V) * ∫ z in S, |u z| ^ p) := by
    have ht1 : (1 / R ^ ((k : ℝ) * κ)) * (V * ((1 / V) * ∫ z in S, |u z| ^ p) ^ (1 / p)) =
        cV * R ^ ((n : ℝ) + κ - m) *
          ((1 / R ^ ((k : ℝ) * κ - m)) * ((1 / V) * ∫ z in S, |u z| ^ p) ^ (1 / p)) := by
      rw [← mul_assoc, hV_eq, hrpow1, mul_assoc]
    have ht2 : (1 / R ^ (m : ℝ)) * (V * ((1 / V) * ∫ z in S, |u z| ^ p)) =
        cV * R ^ ((n : ℝ) + κ - m) * ((1 / V) * ∫ z in S, |u z| ^ p) := by
      rw [← mul_assoc, hV_eq, hrpow2]
    exact hE_le.trans_eq (by rw [ht1, ht2, ← mul_add])
  have hden_pos : 0 < cV * R ^ ((n : ℝ) + κ - m) :=
    mul_pos hcV_pos (Real.rpow_pos_of_pos hR _)
  rw [div_div, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  exact hcomb.trans_eq (mul_comm _ _)

/-- Annular $L^p$ cylinder energy bound in the slow-diffusion regime $p \ge 1$ for any global
weak solution with a.e. nonnegative initial trace $u_{k - 1} \ge 0$. -/
theorem cylinderEnergy_half_le_annular_slow {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 1 ≤ p) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → (∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      (C / R ^ ((n : ℝ) + κ - m)) * cylinderEnergy n κ f u (R / 2) ≤
        (1 / R ^ ((k : ℝ) * κ - m)) *
          ((1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
            ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p) ^ (1 / p) +
        (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
          ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p := by
  obtain ⟨C, hC_pos, hC⟩ :=
    cylinderEnergy_half_le_annular_slow_of_ballIntegral_nonneg hn hk hm hA hp hκ
  exact ⟨C, hC_pos, fun ha huInit hf hu hR huInit_nn ↦
    hC ha huInit hf hu hR fun _ _ ↦ setIntegral_nonneg_of_ae huInit_nn⟩

end SlowAnnular

/-! ### 2. Fast-Diffusion ($0 < p < 1$) Annular Cylinder Energy Estimate -/

section FastAnnular

/-- Annular $L^1$ cylinder energy bound in the fast-diffusion regime $0 < p < 1$ under
nonnegativity of concentric ball integrals of the highest initial trace $u_{k - 1}$ on
$(R / 2, R)$. -/
theorem cylinderEnergy_half_le_annular_fast_of_ballIntegral_nonneg {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → (∀ ρ ∈ Set.Ioo (R / 2) R,
        0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      (C / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) * cylinderEnergy n κ f u (R / 2) ≤
        (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
          (∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|) +
        (1 / R ^ ((m : ℝ) - k * κ)) *
          ((1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
            ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|) ^ p := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    cylinderEnergy_half_le_sdiff_powers_of_ballIntegral_nonneg hn hk hm hA hp0 hκ
  let cV := annularVolConst n κ
  have hcV_pos : 0 < cV := annularVolConst_pos n hκ
  refine ⟨C₀ / cV, div_pos hC₀_pos hcV_pos,
    fun {a uInit f u R} ha huInit hf hu hR hball ↦ ?_⟩
  let S := scaledCylinder n R κ \ scaledCylinder n (R / 2) κ
  let V := (volume S).toReal
  have hV_eq : V = cV * R ^ ((n : ℝ) + κ) := toReal_volume_scaledCylinder_sdiff_half hR hκ
  have hhold := annular_rpow_integral_le hp0 hp1 hR hκ hu
  have hbase := hC₀ ha huInit hf hu hR hball
  have hE_le : C₀ * cylinderEnergy n κ f u (R / 2) ≤
      (1 / R ^ ((k : ℝ) * κ)) * (V * ((1 / V) * ∫ z in S, |u z|)) +
      (1 / R ^ (m : ℝ)) * (V * ((1 / V) * ∫ z in S, |u z|) ^ p) := by
    have hV_ne : (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal ≠ 0 :=
      (toReal_volume_scaledCylinder_sdiff_half_pos hR hκ).ne'
    refine hbase.trans (add_le_add (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left hhold (one_div_nonneg.mpr (Real.rpow_nonneg hR.le _))))
    dsimp only [V, S]; field_simp [hV_ne]
  have hrpow1 : (1 / R ^ ((k : ℝ) * κ)) * (cV * R ^ ((n : ℝ) + κ)) =
      cV * R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ) := by
    rw [one_div, ← Real.rpow_neg hR.le]
    calc
      R ^ (-((k : ℝ) * κ)) * (cV * R ^ ((n : ℝ) + κ))
          = cV * (R ^ ((n : ℝ) + κ) * R ^ (-((k : ℝ) * κ))) := by ring
      _ = cV * R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ) := by
        rw [← Real.rpow_add hR]; congr 2; ring
  have hrpow2 : (1 / R ^ (m : ℝ)) * (cV * R ^ ((n : ℝ) + κ)) =
      cV * R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ) * (1 / R ^ ((m : ℝ) - k * κ)) := by
    have hRm_ne : R ^ (m : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    have hRk_ne : R ^ ((k : ℝ) * κ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    rw [one_div, one_div, Real.rpow_sub hR, Real.rpow_add hR,
      show ((k : ℝ) - 1) * κ = (k : ℝ) * κ - κ by ring, Real.rpow_sub hR,
      Real.rpow_sub hR]
    field_simp [hRm_ne, hRk_ne]
  have hcomb : C₀ * cylinderEnergy n κ f u (R / 2) ≤ cV * R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ) *
      ((1 / V) * (∫ z in S, |u z|) +
        (1 / R ^ ((m : ℝ) - k * κ)) * ((1 / V) * ∫ z in S, |u z|) ^ p) := by
    have ht1 : (1 / R ^ ((k : ℝ) * κ)) * (V * ((1 / V) * ∫ z in S, |u z|)) =
        cV * R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ) * ((1 / V) * ∫ z in S, |u z|) := by
      rw [← mul_assoc, hV_eq, hrpow1]
    have ht2 : (1 / R ^ (m : ℝ)) * (V * ((1 / V) * ∫ z in S, |u z|) ^ p) =
        cV * R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ) *
          ((1 / R ^ ((m : ℝ) - k * κ)) * ((1 / V) * ∫ z in S, |u z|) ^ p) := by
      rw [← mul_assoc, hV_eq, hrpow2, mul_assoc]
    exact hE_le.trans_eq (by rw [ht1, ht2, ← mul_add])
  have hden_pos : 0 < cV * R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ) :=
    mul_pos hcV_pos (Real.rpow_pos_of_pos hR _)
  rw [div_div, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  exact hcomb.trans_eq (mul_comm _ _)

/-- Annular $L^1$ cylinder energy bound in the fast-diffusion regime $0 < p < 1$ for any global
weak solution with a.e. nonnegative initial trace $u_{k - 1} \ge 0$. -/
theorem cylinderEnergy_half_le_annular_fast {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → (∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      (C / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) * cylinderEnergy n κ f u (R / 2) ≤
        (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
          (∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|) +
        (1 / R ^ ((m : ℝ) - k * κ)) *
          ((1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
            ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|) ^ p := by
  obtain ⟨C, hC_pos, hC⟩ :=
    cylinderEnergy_half_le_annular_fast_of_ballIntegral_nonneg hn hk hm hA hp0 hp1 hκ
  exact ⟨C, hC_pos, fun ha huInit hf hu hR huInit_nn ↦
    hC ha huInit hf hu hR fun _ _ ↦ setIntegral_nonneg_of_ae huInit_nn⟩

end FastAnnular

/-! ### 3. Slow-Diffusion ($p \ge 1$) Annular Energy-Step Dichotomy -/

section SlowStep

/-- Annular energy-step dichotomy in the slow-diffusion regime $p \ge 1$ under nonnegativity of
concentric ball integrals of the highest initial trace $u_{k - 1}$ on $(R / 2, R)$. -/
theorem annular_energy_step_slow_of_ballIntegral_nonneg {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 1 ≤ p) (hκ : 0 < κ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → (∀ ρ ∈ Set.Ioo (R / 2) R,
        0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      (((σ / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) * cylinderEnergy n κ f u (R / 2) ≤
          ((1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
            ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p) ^ (1 / p) ∧
        C * R ^ ((n : ℝ) + κ) *
            f ((σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) ≤
          cylinderEnergy n κ f u R - cylinderEnergy n κ f u (R / 2)) ∨
       ((σ / R ^ ((n : ℝ) + κ - m)) * cylinderEnergy n κ f u (R / 2) ≤
          (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
            ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p ∧
        C * R ^ ((n : ℝ) + κ) *
            f (((σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) + κ - m)) ^ (1 / p)) ≤
          cylinderEnergy n κ f u R - cylinderEnergy n κ f u (R / 2))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    cylinderEnergy_half_le_annular_slow_of_ballIntegral_nonneg hn hk hm hA hp hκ
  let C := annularVolConst n κ
  have hC_pos : 0 < C := annularVolConst_pos n hκ
  let σ := C₀ / 2
  have hσ_pos : 0 < σ := half_pos hC₀_pos
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine ⟨C, σ, hC_pos, hσ_pos, fun {a uInit f u R} ha huInit hf hu hR hball ↦ ?_⟩
  let S := scaledCylinder n R κ \ scaledCylinder n (R / 2) κ
  let Ap := (1 / (volume S).toReal) * ∫ z in S, |u z| ^ p
  have hAp_nn : 0 ≤ Ap := mul_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
    (setIntegral_nonneg ((measurableSet_scaledCylinder n R κ).diff
      (measurableSet_scaledCylinder n (R / 2) κ)) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hE_nn : 0 ≤ cylinderEnergy n κ f u (R / 2) := cylinderEnergy_nonneg hf (R / 2)
  have hle := hC₀ ha huInit hf hu hR hball
  have hjens := annular_jensen_slow hp_pos hR hκ hf hu
  rcases le_or_gt Ap ((1 / R ^ ((k : ℝ) * κ - m)) * Ap ^ (1 / p)) with hcase | hcase
  · left
    have h1 : (C₀ / R ^ ((n : ℝ) + κ - m)) * cylinderEnergy n κ f u (R / 2) ≤
        2 * ((1 / R ^ ((k : ℝ) * κ - m)) * Ap ^ (1 / p)) := by linarith
    have hRk_pos : 0 < R ^ ((k : ℝ) * κ - m) := Real.rpow_pos_of_pos hR _
    have hstep1 : (σ / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) * cylinderEnergy n κ f u (R / 2) ≤
        Ap ^ (1 / p) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        hRk_pos.le)
      have hcoeff : (1 / 2) * R ^ ((k : ℝ) * κ - m) * (C₀ / R ^ ((n : ℝ) + κ - m)) =
          σ / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ) := by
        dsimp [σ]
        rw [div_eq_mul_inv (C₀ / 2), div_eq_mul_inv C₀, ← Real.rpow_neg hR.le,
          ← Real.rpow_neg hR.le]
        calc
          (1 / 2 : ℝ) * R ^ ((k : ℝ) * κ - m) * (C₀ * R ^ (-((n : ℝ) + κ - m)))
              = (C₀ / 2) * (R ^ ((k : ℝ) * κ - m) * R ^ (-((n : ℝ) + κ - m))) := by ring
          _ = (C₀ / 2) * R ^ (-((n : ℝ) - ((k : ℝ) - 1) * κ)) := by
            rw [← Real.rpow_add hR]; congr 2; ring
      rw [← mul_assoc, hcoeff] at hmul
      refine hmul.trans_eq ?_
      have hRk_ne : R ^ ((k : ℝ) * κ - m) ≠ 0 := hRk_pos.ne'
      field_simp [hRk_ne]
    have harg_nn : 0 ≤ (σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ) :=
      div_nonneg (mul_nonneg hσ_pos.le hE_nn) (Real.rpow_nonneg hR.le _)
    have hstep1' : (σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ) ≤
        Ap ^ (1 / p) := by rwa [← div_mul_eq_mul_div]
    have hf_le := hf.monotoneOn harg_nn (Real.rpow_nonneg hAp_nn _) hstep1'
    have hstep2 : C * R ^ ((n : ℝ) + κ) *
        f ((σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) ≤
        cylinderEnergy n κ f u R - cylinderEnergy n κ f u (R / 2) :=
      (mul_le_mul_of_nonneg_left hf_le
        (mul_nonneg hC_pos.le (Real.rpow_nonneg hR.le _))).trans hjens
    exact ⟨hstep1, hstep2⟩
  · right
    have h1 : (C₀ / R ^ ((n : ℝ) + κ - m)) * cylinderEnergy n κ f u (R / 2) ≤ 2 * Ap := by
      linarith [hcase.le]
    have hstep1 : (σ / R ^ ((n : ℝ) + κ - m)) * cylinderEnergy n κ f u (R / 2) ≤ Ap := by
      have heq : (σ / R ^ ((n : ℝ) + κ - m)) * cylinderEnergy n κ f u (R / 2) =
          ((C₀ / R ^ ((n : ℝ) + κ - m)) * cylinderEnergy n κ f u (R / 2)) / 2 := by
        dsimp [σ]; ring
      linarith [heq, h1]
    have harg_nn : 0 ≤ (σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) + κ - m) :=
      div_nonneg (mul_nonneg hσ_pos.le hE_nn) (Real.rpow_nonneg hR.le _)
    have hstep1' : (σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) + κ - m) ≤ Ap := by
      rwa [← div_mul_eq_mul_div]
    have hrpow_le := Real.rpow_le_rpow harg_nn hstep1' (one_div_pos.mpr hp_pos).le
    have hf_le := hf.monotoneOn (Real.rpow_nonneg harg_nn _) (Real.rpow_nonneg hAp_nn _) hrpow_le
    have hstep2 : C * R ^ ((n : ℝ) + κ) *
        f (((σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) + κ - m)) ^ (1 / p)) ≤
        cylinderEnergy n κ f u R - cylinderEnergy n κ f u (R / 2) :=
      (mul_le_mul_of_nonneg_left hf_le
        (mul_nonneg hC_pos.le (Real.rpow_nonneg hR.le _))).trans hjens
    exact ⟨hstep1, hstep2⟩

/-- Annular energy-step dichotomy in the slow-diffusion regime $p \ge 1$ for any global weak
solution with a.e. nonnegative initial trace $u_{k - 1} \ge 0$. -/
theorem annular_energy_step_slow {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 1 ≤ p) (hκ : 0 < κ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → (∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      (((σ / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) * cylinderEnergy n κ f u (R / 2) ≤
          ((1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
            ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p) ^ (1 / p) ∧
        C * R ^ ((n : ℝ) + κ) *
            f ((σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) ≤
          cylinderEnergy n κ f u R - cylinderEnergy n κ f u (R / 2)) ∨
       ((σ / R ^ ((n : ℝ) + κ - m)) * cylinderEnergy n κ f u (R / 2) ≤
          (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
            ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ p ∧
        C * R ^ ((n : ℝ) + κ) *
            f (((σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) + κ - m)) ^ (1 / p)) ≤
          cylinderEnergy n κ f u R - cylinderEnergy n κ f u (R / 2))) := by
  obtain ⟨C, σ, hC_pos, hσ_pos, h⟩ :=
    annular_energy_step_slow_of_ballIntegral_nonneg hn hk hm hA hp hκ
  exact ⟨C, σ, hC_pos, hσ_pos, fun ha huInit hf hu hR huInit_nn ↦
    h ha huInit hf hu hR fun _ _ ↦ setIntegral_nonneg_of_ae huInit_nn⟩

end SlowStep

/-! ### 4. Fast-Diffusion ($0 < p < 1$) Annular Energy-Step Dichotomy -/

section FastStep

/-- Annular energy-step dichotomy in the fast-diffusion regime $0 < p < 1$ under nonnegativity of
concentric ball integrals of the highest initial trace $u_{k - 1}$ on $(R / 2, R)$. -/
theorem annular_energy_step_fast_of_ballIntegral_nonneg {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    (hκ : 0 < κ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → (∀ ρ ∈ Set.Ioo (R / 2) R,
        0 ≤ ∫ x in Metric.ball 0 ρ, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      (((σ / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) * cylinderEnergy n κ f u (R / 2) ≤
          (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
            ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ∧
        C * R ^ ((n : ℝ) + κ) *
            f ((σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) ≤
          cylinderEnergy n κ f u R - cylinderEnergy n κ f u (R / 2)) ∨
       ((σ / R ^ ((n : ℝ) + κ - m)) * cylinderEnergy n κ f u (R / 2) ≤
          ((1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
            ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|) ^ p ∧
        C * R ^ ((n : ℝ) + κ) *
            f (((σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) + κ - m)) ^ (1 / p)) ≤
          cylinderEnergy n κ f u R - cylinderEnergy n κ f u (R / 2))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    cylinderEnergy_half_le_annular_fast_of_ballIntegral_nonneg hn hk hm hA hp0 hp1 hκ
  let C := annularVolConst n κ
  have hC_pos : 0 < C := annularVolConst_pos n hκ
  let σ := C₀ / 2
  have hσ_pos : 0 < σ := half_pos hC₀_pos
  refine ⟨C, σ, hC_pos, hσ_pos, fun {a uInit f u R} ha huInit hf hu hR hball ↦ ?_⟩
  let S := scaledCylinder n R κ \ scaledCylinder n (R / 2) κ
  let A₁ := (1 / (volume S).toReal) * ∫ z in S, |u z|
  have hA₁_nn : 0 ≤ A₁ := mul_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
    (setIntegral_nonneg ((measurableSet_scaledCylinder n R κ).diff
      (measurableSet_scaledCylinder n (R / 2) κ)) fun _ _ ↦ abs_nonneg _)
  have hE_nn : 0 ≤ cylinderEnergy n κ f u (R / 2) := cylinderEnergy_nonneg hf (R / 2)
  have hle := hC₀ ha huInit hf hu hR hball
  have hjens := annular_jensen_fast hR hκ hf hu
  rcases le_or_gt ((1 / R ^ ((m : ℝ) - k * κ)) * A₁ ^ p) A₁ with hcase | hcase
  · left
    have h1 : (C₀ / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) * cylinderEnergy n κ f u (R / 2) ≤
        2 * A₁ := by linarith
    have hstep1 : (σ / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) * cylinderEnergy n κ f u (R / 2) ≤
        A₁ := by
      have heq : (σ / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) * cylinderEnergy n κ f u (R / 2) =
          ((C₀ / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) * cylinderEnergy n κ f u (R / 2)) / 2 := by
        dsimp [σ]; ring
      linarith [heq, h1]
    have harg_nn : 0 ≤ (σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ) :=
      div_nonneg (mul_nonneg hσ_pos.le hE_nn) (Real.rpow_nonneg hR.le _)
    have hstep1' : (σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ) ≤
        A₁ := by rwa [← div_mul_eq_mul_div]
    have hf_le := hf.monotoneOn harg_nn hA₁_nn hstep1'
    have hstep2 : C * R ^ ((n : ℝ) + κ) *
        f ((σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) ≤
        cylinderEnergy n κ f u R - cylinderEnergy n κ f u (R / 2) :=
      (mul_le_mul_of_nonneg_left hf_le
        (mul_nonneg hC_pos.le (Real.rpow_nonneg hR.le _))).trans hjens
    exact ⟨hstep1, hstep2⟩
  · right
    have h1 : (C₀ / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) * cylinderEnergy n κ f u (R / 2) ≤
        2 * ((1 / R ^ ((m : ℝ) - k * κ)) * A₁ ^ p) := by linarith [hcase.le]
    have hRm_pos : 0 < R ^ ((m : ℝ) - k * κ) := Real.rpow_pos_of_pos hR _
    have hstep1 : (σ / R ^ ((n : ℝ) + κ - m)) * cylinderEnergy n κ f u (R / 2) ≤ A₁ ^ p := by
      have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        hRm_pos.le)
      have hcoeff : (1 / 2) * R ^ ((m : ℝ) - k * κ) * (C₀ / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) =
          σ / R ^ ((n : ℝ) + κ - m) := by
        dsimp [σ]
        rw [div_eq_mul_inv (C₀ / 2), div_eq_mul_inv C₀, ← Real.rpow_neg hR.le,
          ← Real.rpow_neg hR.le]
        calc
          (1 / 2 : ℝ) * R ^ ((m : ℝ) - k * κ) * (C₀ * R ^ (-((n : ℝ) - ((k : ℝ) - 1) * κ)))
              = (C₀ / 2) * (R ^ ((m : ℝ) - k * κ) * R ^ (-((n : ℝ) - ((k : ℝ) - 1) * κ))) := by
                ring
          _ = (C₀ / 2) * R ^ (-((n : ℝ) + κ - m)) := by
            rw [← Real.rpow_add hR]; congr 2; ring
      rw [← mul_assoc, hcoeff] at hmul
      refine hmul.trans_eq ?_
      have hRm_ne : R ^ ((m : ℝ) - k * κ) ≠ 0 := hRm_pos.ne'
      field_simp [hRm_ne]
    have harg_nn : 0 ≤ (σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) + κ - m) :=
      div_nonneg (mul_nonneg hσ_pos.le hE_nn) (Real.rpow_nonneg hR.le _)
    have hstep1' : (σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) + κ - m) ≤ A₁ ^ p := by
      rwa [← div_mul_eq_mul_div]
    have hrpow_le : ((σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) + κ - m)) ^ (1 / p) ≤
        A₁ := by
      calc
        ((σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) + κ - m)) ^ (1 / p)
            ≤ (A₁ ^ p) ^ (1 / p) := Real.rpow_le_rpow harg_nn hstep1' (one_div_pos.mpr hp0).le
        _ = A₁ := by rw [← Real.rpow_mul hA₁_nn, mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hf_le := hf.monotoneOn (Real.rpow_nonneg harg_nn _) hA₁_nn hrpow_le
    have hstep2 : C * R ^ ((n : ℝ) + κ) *
        f (((σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) + κ - m)) ^ (1 / p)) ≤
        cylinderEnergy n κ f u R - cylinderEnergy n κ f u (R / 2) :=
      (mul_le_mul_of_nonneg_left hf_le
        (mul_nonneg hC_pos.le (Real.rpow_nonneg hR.le _))).trans hjens
    exact ⟨hstep1, hstep2⟩

/-- Annular energy-step dichotomy in the fast-diffusion regime $0 < p < 1$ for any global weak
solution with a.e. nonnegative initial trace $u_{k - 1} \ge 0$. -/
theorem annular_energy_step_fast {n k m : ℕ} {A p κ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp0 : 0 < p) (hp1 : p < 1)
    (hκ : 0 < κ) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
      {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
      {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      IsAdmissibleOperator n m A p a → (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) →
      IsAdmissibleNonlinearity p f → IsGlobalWeakSolution n k m p a uInit f u →
      0 < R → (∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) →
      (((σ / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) * cylinderEnergy n κ f u (R / 2) ≤
          (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
            ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ∧
        C * R ^ ((n : ℝ) + κ) *
            f ((σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) - ((k : ℝ) - 1) * κ)) ≤
          cylinderEnergy n κ f u R - cylinderEnergy n κ f u (R / 2)) ∨
       ((σ / R ^ ((n : ℝ) + κ - m)) * cylinderEnergy n κ f u (R / 2) ≤
          ((1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
            ∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|) ^ p ∧
        C * R ^ ((n : ℝ) + κ) *
            f (((σ * cylinderEnergy n κ f u (R / 2)) / R ^ ((n : ℝ) + κ - m)) ^ (1 / p)) ≤
          cylinderEnergy n κ f u R - cylinderEnergy n κ f u (R / 2))) := by
  obtain ⟨C, σ, hC_pos, hσ_pos, h⟩ :=
    annular_energy_step_fast_of_ballIntegral_nonneg hn hk hm hA hp0 hp1 hκ
  exact ⟨C, σ, hC_pos, hσ_pos, fun ha huInit hf hu hR huInit_nn ↦
    h ha huInit hf hu hR fun _ _ ↦ setIntegral_nonneg_of_ae huInit_nn⟩

end FastStep

end Papers.arxiv_2309_00574
