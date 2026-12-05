module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, "Some attempts on $L^{2}$
   boundedness for 1-D wave equations with time variable coeffecients", arXiv:2309.05986v1,
   https://arxiv.org/abs/2309.05986v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05986.MainResults

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Examples 1–3 and Remark 1.1 Instantiations

Formalizes the concrete wave-speed examples and odd-velocity instantiation from Section 1 of Ryo
Ikehata (`arXiv:2309.05986v1`):

* **Remark 1.1**: Odd compactly supported initial velocities `u₁ ∈ C₀^∞(ℝ)` automatically satisfy
  `v₁ ∈ L²(ℝ)`, yielding unconditional `L²` bounds in Theorem 1.1 and Corollaries 1.1–1.2.
* **Example 1**: `a(t) = 1 + e^{-1/t}` (`t > 0`), `a(0) = 1`, satisfying **(A.1)** and **(A.2)**
  with `a(0) = 1`, yielding `‖u(t, ·)‖² ≤ I₀²`.
* **Example 2**: `a(t) = 1 + e^{-t}` and `a(t) = (2 + t) / (1 + t)`, satisfying **(A.1)** and
  **(A.3)** with `A₀ = inf_{t ≥ 0} a(t) = 1`, yielding `‖u(t, ·)‖² ≤ I₀²`.
* **Example 3**: `a(t) = 2 + sin t / (1 + t)²`, satisfying **(A.1)** and **(A.4)** (`A₀ > 0`
  and `a' ∈ L¹(0, ∞)`), yielding the exponential `L²` bound of Corollary 1.2.

## Main declarations

* `Papers.arxiv_2309_05986.remark_1_1_odd_velocity_theorem_1_1`
* `Papers.arxiv_2309_05986.example1WaveSpeed`, `Papers.arxiv_2309_05986.example1_l2_bound`
* `Papers.arxiv_2309_05986.example2aWaveSpeed`, `Papers.arxiv_2309_05986.example2a_l2_bound`
* `Papers.arxiv_2309_05986.example2bWaveSpeed`, `Papers.arxiv_2309_05986.example2b_l2_bound`
* `Papers.arxiv_2309_05986.example3WaveSpeed`, `Papers.arxiv_2309_05986.example3_l2_bound`

## Source correspondence

* `main.tex`: Section 1, Remark 1.1 (lines 144–145), Example 1
  (lines 147–154), Example 2 (lines 175–176), and Example 3 (lines 189–190).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_05986

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Interval

/-! ### 1. Remark 1.1: Odd Initial Velocity Instantiations -/

/-- **Remark 1.1** (Theorem 1.1 specialization): for an odd test-function initial velocity
`u₁ ∈ C₀^∞(ℝ)` (`u₁(-x) = -u₁(x)`), `v₁ ∈ L²(ℝ)` holds automatically, so Theorem 1.1 applies
without a separate `v₁ ∈ L²(ℝ)` assumption. -/
theorem remark_1_1_odd_velocity_theorem_1_1 {a : ℝ → ℝ} (ha : WaveSpeedA1 a)
    (ha2 : WaveSpeedA2 a) {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁)
    (hodd : ∀ x : ℝ, u₁ (-x) = -u₁ x) {t : ℝ} (ht : 0 ≤ t) :
    l2NormSq (waveSol a u₀ u₁ t) ≤ initialEnergyConst a u₀ u₁ ^ 2 * a 0 ^ (-2 : ℤ) :=
  theorem_1_1 ha ha2 hu₀ hu₁ (memLp_spatialAntideriv_of_odd hu₁ hodd).2.2 ht

/-- **Remark 1.1** (Corollary 1.1 specialization): for an odd test-function initial velocity
`u₁ ∈ C₀^∞(ℝ)`, `v₁ ∈ L²(ℝ)` holds automatically, so `corollary_1_1_repaired` applies directly. -/
theorem remark_1_1_odd_velocity_corollary_1_1 {a : ℝ → ℝ} (ha : WaveSpeedA1 a)
    (ha3 : WaveSpeedA3 a) {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁)
    (hodd : ∀ x : ℝ, u₁ (-x) = -u₁ x) {t : ℝ} (ht : 0 ≤ t) :
    l2NormSq (waveSol a u₀ u₁ t) ≤ initialEnergyConst a u₀ u₁ ^ 2 * waveSpeedInf a ^ (-2 : ℤ) :=
  corollary_1_1_repaired ha ha3 hu₀ hu₁ (memLp_spatialAntideriv_of_odd hu₁ hodd).2.2 ht

/-- **Remark 1.1** (Corollary 1.2 specialization): for an odd test-function initial velocity
`u₁ ∈ C₀^∞(ℝ)`, `v₁ ∈ L²(ℝ)` holds automatically, so `corollary_1_2` applies directly. -/
theorem remark_1_1_odd_velocity_corollary_1_2 {a : ℝ → ℝ} (ha : WaveSpeedA1 a)
    (ha4 : WaveSpeedA4 a) {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁)
    (hodd : ∀ x : ℝ, u₁ (-x) = -u₁ x) {t : ℝ} (ht : 0 ≤ t) :
    l2NormSq (waveSol a u₀ u₁ t) ≤
      (waveSpeedInf a ^ 2)⁻¹ * initialEnergyConst a u₀ u₁ ^ 2 *
        Real.exp ((2 / waveSpeedInf a) * ∫ s in Ioi (0 : ℝ), |derivWithin a (Ici 0) s|) :=
  corollary_1_2 ha ha4 hu₀ hu₁ (memLp_spatialAntideriv_of_odd hu₁ hodd).2.2 ht

/-! ### 2. Example 1: `a(t) = 1 + e^{-1/t}` (`t > 0`), `a(0) = 1` -/

/-- Wave speed from **Example 1**: `a(t) = 1 + e^{-1/t}` for `t > 0` and `a(0) = 1`. -/
def example1WaveSpeed (t : ℝ) : ℝ :=
  if 0 < t then 1 + Real.exp (-1 / t) else 1

/-- Value at `t = 0` of `example1WaveSpeed`. -/
theorem example1WaveSpeed_zero : example1WaveSpeed 0 = 1 := by
  simp [example1WaveSpeed]

private lemma example1_hasDerivAt_of_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt example1WaveSpeed (t ^ (-2 : ℤ) * Real.exp (-1 / t)) t := by
  have hev : (fun s : ℝ ↦ 1 + Real.exp (-1 / s)) =ᶠ[𝓝 t] example1WaveSpeed :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
      simp [example1WaveSpeed, show 0 < s from hs]
  have hd_inv : HasDerivAt (fun s : ℝ ↦ -1 / s) (t ^ (-2 : ℤ)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -1 * s⁻¹) (-1 * (-1 / t ^ 2)) t :=
      ((hasDerivAt_id t).inv ht.ne').const_mul (-1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ -1 / s) (-1 * (-1 / t ^ 2)) t :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ div_eq_mul_inv (-1) s)
    exact h2.congr_deriv (by rw [zpow_neg]; norm_num; field_simp)
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-1 / s))
      (t ^ (-2 : ℤ) * Real.exp (-1 / t)) t := by
    convert (hd_inv.exp.const_add (1 : ℝ)) using 1
    ring
  exact hd.congr_of_eventuallyEq hev.symm

private lemma example1_hasDerivWithinAt_zero :
    HasDerivWithinAt example1WaveSpeed 0 (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h1 : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun y : ℝ ↦ y ^ 1 * Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hcomp : Tendsto (fun t : ℝ ↦ t⁻¹ ^ 1 * Real.exp (-t⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    h2.comp h1
  have hev : (fun t : ℝ ↦ t⁻¹ ^ 1 * Real.exp (-t⁻¹)) =ᶠ[𝓝[Ioi 0] 0]
      slope example1WaveSpeed 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    rw [slope_def_field, example1WaveSpeed_zero]
    simp only [example1WaveSpeed, ht0, ↓reduceIte, sub_zero, add_sub_cancel_left, pow_one,
      div_eq_mul_inv, mul_comm]
    congr 2; ring
  have hnhds : 𝓝[Ici (0 : ℝ) \ {0}] 0 = 𝓝[Ioi 0] 0 := by
    congr 1; ext x; simp [lt_iff_le_and_ne, ne_comm]
  rw [hnhds]
  exact hcomp.congr' hev

/-- `example1WaveSpeed` satisfies **(A.1)**. -/
theorem example1WaveSpeed_A1 : WaveSpeedA1 example1WaveSpeed := by
  let d : ℝ → ℝ := fun t ↦ if 0 < t then t ^ (-2 : ℤ) * Real.exp (-1 / t) else 0
  have hd_within : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt example1WaveSpeed (d t) (Ici 0) t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa [d] using example1_hasDerivWithinAt_zero
    · simpa [d, ht_pos] using (example1_hasDerivAt_of_pos ht_pos).hasDerivWithinAt
  have hd_cont : ContinuousOn d (Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have h1 : Tendsto (fun s : ℝ ↦ s⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
      have h2 : Tendsto (fun y : ℝ ↦ y ^ 2 * Real.exp (-y)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have hcomp : Tendsto (fun s : ℝ ↦ s⁻¹ ^ 2 * Real.exp (-s⁻¹)) (𝓝[>] 0) (𝓝 0) :=
        h2.comp h1
      have hev : (fun s : ℝ ↦ s⁻¹ ^ 2 * Real.exp (-s⁻¹)) =ᶠ[𝓝[Ioi 0] 0] d := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs0 : 0 < s := hs
        simp only [d, hs0, ↓reduceIte, zpow_neg, inv_pow, div_eq_mul_inv]
        congr 2; ring
      have h_ioi : Tendsto d (𝓝[Ioi 0] 0) (𝓝 (d 0)) := by
        simpa [d] using hcomp.congr' hev
      have h_ici : 𝓝[Ici (0 : ℝ)] 0 = pure 0 ⊔ 𝓝[>] 0 := by
        rw [← insert_Ioi, nhdsWithin_insert]
      rw [ContinuousWithinAt, h_ici]
      exact tendsto_sup.mpr ⟨tendsto_pure_nhds d 0, h_ioi⟩
    · have hev : (fun s : ℝ ↦ s ^ (-2 : ℤ) * Real.exp (-1 / s)) =ᶠ[𝓝 t] d :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht_pos) fun s hs ↦ by
          simp only [d, show 0 < s from hs, ↓reduceIte]
      have hc : ContinuousAt (fun s : ℝ ↦ s ^ (-2 : ℤ) * Real.exp (-1 / s)) t :=
        ((continuousAt_id.zpow₀ (-2 : ℤ) (Or.inl ht_pos.ne')).mul
          (Real.continuous_exp.continuousAt.comp
            (continuousAt_const.div continuousAt_id ht_pos.ne')))
      exact (hc.congr_of_eventuallyEq hev.symm).continuousWithinAt
  have hc1 : ContDiffOn ℝ 1 example1WaveSpeed (Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht ↦ (hd_within t ht).differentiableWithinAt, hd_cont.congr fun t ht ↦ ?_⟩
    exact (hd_within t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  refine ⟨hc1, fun t _ ↦ ?_, ⟨2, ?_⟩⟩
  · dsimp only [example1WaveSpeed]
    split_ifs <;> linarith [Real.exp_pos (-1 / t)]
  · rintro _ ⟨t, ht, rfl⟩
    dsimp only [example1WaveSpeed]
    split_ifs with hpos
    · have hexp : Real.exp (-1 / t) ≤ 1 := Real.exp_le_one_iff.mpr (by
        rw [div_le_iff₀ hpos]; linarith)
      linarith
    · norm_num

/-- `example1WaveSpeed` satisfies **(A.2)**. -/
theorem example1WaveSpeed_A2 : WaveSpeedA2 example1WaveSpeed := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [example1_hasDerivWithinAt_zero.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]
  · rw [(example1_hasDerivAt_of_pos ht_pos).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 t ht_pos.le)]
    exact mul_nonneg (zpow_nonneg ht_pos.le _) (Real.exp_pos _).le

/-- **Example 1 `L²` bound**: for `a(t) = 1 + e^{-1/t}` (`t > 0`), `a(0) = 1`, Theorem 1.1 yields
`‖u(t, ·)‖² ≤ I₀²` for all `t ≥ 0`. -/
theorem example1_l2_bound {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁)
    (hv₁ : MemLp (spatialAntideriv u₁) 2 volume) {t : ℝ} (ht : 0 ≤ t) :
    l2NormSq (waveSol example1WaveSpeed u₀ u₁ t) ≤
      initialEnergyConst example1WaveSpeed u₀ u₁ ^ 2 := by
  have h := theorem_1_1 example1WaveSpeed_A1 example1WaveSpeed_A2 hu₀ hu₁ hv₁ ht
  rwa [example1WaveSpeed_zero, one_zpow, mul_one] at h

/-! ### 3. Example 2: `a(t) = 1 + e^{-t}` and `a(t) = (2 + t) / (1 + t)` -/

/-- First wave speed from **Example 2**: `a(t) = 1 + e^{-t}`. -/
def example2aWaveSpeed (t : ℝ) : ℝ :=
  1 + Real.exp (-t)

private lemma example2a_hasDerivAt (t : ℝ) :
    HasDerivAt example2aWaveSpeed (-Real.exp (-t)) t := by
  have h : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x)) (Real.exp (-t) * -1) t :=
    (hasDerivAt_id t).neg.exp.const_add (1 : ℝ)
  exact h.congr_deriv (by ring)

/-- `example2aWaveSpeed` satisfies **(A.1)**. -/
theorem example2aWaveSpeed_A1 : WaveSpeedA1 example2aWaveSpeed := by
  refine ⟨(contDiff_const.add contDiff_id.neg.exp).contDiffOn,
    fun t _ ↦ by dsimp only [example2aWaveSpeed]; linarith [Real.exp_pos (-t)], ⟨2, ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht0 : 0 ≤ t := ht
  dsimp only [example2aWaveSpeed]
  have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

/-- Infimum `A₀ = inf_{t ≥ 0} (1 + e^{-t}) = 1`. -/
theorem example2aWaveSpeed_inf : waveSpeedInf example2aWaveSpeed = 1 := by
  rw [waveSpeedInf_def]
  refine le_antisymm ?_ (le_csInf ⟨2, ⟨0, le_rfl, by norm_num [example2aWaveSpeed]⟩⟩ ?_)
  · by_contra hgt
    push Not at hgt
    set ε := sInf (example2aWaveSpeed '' Ici 0) - 1
    have hε : 0 < ε := sub_pos.mpr hgt
    let t := max 0 (-Real.log ε + 1)
    have ht0 : 0 ≤ t := le_max_left _ _
    have hlog : -Real.log ε < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hexp : Real.exp (-t) < ε := by
      rw [← Real.exp_log hε, Real.exp_lt_exp]
      linarith
    have hmem : example2aWaveSpeed t ∈ example2aWaveSpeed '' Ici 0 :=
      mem_image_of_mem _ ht0
    have hle := csInf_le ⟨0, by rintro _ ⟨s, _, rfl⟩; dsimp [example2aWaveSpeed]; positivity⟩ hmem
    dsimp only [example2aWaveSpeed, ε] at hle
    linarith
  · rintro _ ⟨t, _, rfl⟩
    dsimp only [example2aWaveSpeed]
    linarith [Real.exp_pos (-t)]

/-- `example2aWaveSpeed` satisfies **(A.3)**. -/
theorem example2aWaveSpeed_A3 : WaveSpeedA3 example2aWaveSpeed := by
  refine ⟨fun t ht ↦ ?_, by rw [example2aWaveSpeed_inf]; exact zero_lt_one⟩
  rw [(example2a_hasDerivAt t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  linarith [Real.exp_pos (-t)]

/-- **Example 2(a) `L²` bound**: for `a(t) = 1 + e^{-t}`, Corollary 1.1 yields
`‖u(t, ·)‖² ≤ I₀²` for all `t ≥ 0`. -/
theorem example2a_l2_bound {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁)
    (hv₁ : MemLp (spatialAntideriv u₁) 2 volume) {t : ℝ} (ht : 0 ≤ t) :
    l2NormSq (waveSol example2aWaveSpeed u₀ u₁ t) ≤
      initialEnergyConst example2aWaveSpeed u₀ u₁ ^ 2 :=
  corollary_1_1_unit_inf example2aWaveSpeed_A1 example2aWaveSpeed_A3 example2aWaveSpeed_inf
    hu₀ hu₁ hv₁ ht

/-- Second wave speed from **Example 2**: `a(t) = (2 + t) / (1 + t)`. -/
def example2bWaveSpeed (t : ℝ) : ℝ :=
  (2 + t) / (1 + t)

private lemma example2b_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt example2bWaveSpeed (-(1 + t) ^ (-2 : ℤ)) t := by
  have h1 : 1 + t ≠ 0 := by linarith
  have hd := (((hasDerivAt_id t).const_add (2 : ℝ)).div
    ((hasDerivAt_id t).const_add (1 : ℝ)) h1)
  refine hd.congr_deriv ?_
  simp only [id_eq, zpow_neg]
  norm_num
  field_simp

/-- `example2bWaveSpeed` satisfies **(A.1)**. -/
theorem example2bWaveSpeed_A1 : WaveSpeedA1 example2bWaveSpeed := by
  have hc1 : ContDiffOn ℝ 1 example2bWaveSpeed (Ici 0) :=
    (contDiff_const.add contDiff_id).contDiffOn.div
      (contDiff_const.add contDiff_id).contDiffOn fun t ht ↦ by
        have : 0 ≤ t := ht; linarith
  refine ⟨hc1, fun t ht ↦ by dsimp only [example2bWaveSpeed]; positivity, ⟨2, ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht0 : 0 ≤ t := ht
  dsimp only [example2bWaveSpeed]
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Infimum `A₀ = inf_{t ≥ 0} ((2 + t) / (1 + t)) = 1`. -/
theorem example2bWaveSpeed_inf : waveSpeedInf example2bWaveSpeed = 1 := by
  rw [waveSpeedInf_def]
  refine le_antisymm ?_ (le_csInf ⟨2, ⟨0, le_rfl, by norm_num [example2bWaveSpeed]⟩⟩ ?_)
  · by_contra hgt
    push Not at hgt
    set ε := sInf (example2bWaveSpeed '' Ici 0) - 1
    have hε : 0 < ε := sub_pos.mpr hgt
    let t := 1 / ε + 1
    have ht0 : 0 ≤ t := by positivity
    have hmem : example2bWaveSpeed t ∈ example2bWaveSpeed '' Ici 0 :=
      mem_image_of_mem _ ht0
    have hle := csInf_le ⟨0, by
      rintro _ ⟨s, hs, rfl⟩
      have hs0 : 0 ≤ s := hs
      dsimp [example2bWaveSpeed]; positivity⟩ hmem
    have hval : example2bWaveSpeed t = 1 + (1 + t)⁻¹ := by
      dsimp only [example2bWaveSpeed]; field_simp; ring
    have hinv : (1 + t)⁻¹ < ε := by
      rw [inv_lt_comm₀ (by positivity) hε]
      dsimp only [t]
      rw [one_div]
      linarith
    linarith
  · rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ht
    dsimp only [example2bWaveSpeed]
    rw [le_div_iff₀ (by linarith)]
    linarith

/-- `example2bWaveSpeed` satisfies **(A.3)**. -/
theorem example2bWaveSpeed_A3 : WaveSpeedA3 example2bWaveSpeed := by
  refine ⟨fun t ht ↦ ?_, by rw [example2bWaveSpeed_inf]; exact zero_lt_one⟩
  rw [(example2b_hasDerivAt ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  exact neg_nonpos.mpr (zpow_nonneg (by linarith) _)

/-- **Example 2(b) `L²` bound**: for `a(t) = (2 + t) / (1 + t)`, Corollary 1.1 yields
`‖u(t, ·)‖² ≤ I₀²` for all `t ≥ 0`. -/
theorem example2b_l2_bound {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁)
    (hv₁ : MemLp (spatialAntideriv u₁) 2 volume) {t : ℝ} (ht : 0 ≤ t) :
    l2NormSq (waveSol example2bWaveSpeed u₀ u₁ t) ≤
      initialEnergyConst example2bWaveSpeed u₀ u₁ ^ 2 :=
  corollary_1_1_unit_inf example2bWaveSpeed_A1 example2bWaveSpeed_A3 example2bWaveSpeed_inf
    hu₀ hu₁ hv₁ ht

/-! ### 4. Example 3: `a(t) = 2 + sin t / (1 + t)²` -/

/-- Oscillating wave speed from **Example 3**: `a(t) = 2 + sin t / (1 + t)²`. -/
def example3WaveSpeed (t : ℝ) : ℝ :=
  2 + Real.sin t / (1 + t) ^ 2

private lemma example3_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt example3WaveSpeed
      ((Real.cos t * (1 + t) ^ 2 - Real.sin t * (2 * (1 + t))) / ((1 + t) ^ 2) ^ 2) t := by
  have h1 : (1 + t) ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + t)) t := by
    have h1' : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have hsq : (fun s : ℝ ↦ (1 + s) ^ 2) = (fun s : ℝ ↦ 1 + s) * (fun s : ℝ ↦ 1 + s) :=
      funext fun s ↦ sq (1 + s)
    rw [hsq]
    exact (h1'.mul h1').congr_deriv (by ring)
  have hd0 := ((Real.hasDerivAt_sin t).div hden h1).const_add (2 : ℝ)
  exact hd0.congr_deriv (by ring)

private lemma example3_abs_deriv_le {t : ℝ} (ht : 0 ≤ t) :
    |derivWithin example3WaveSpeed (Ici 0) t| ≤ 3 * (1 + t) ^ (-2 : ℤ) := by
  rw [(example3_hasDerivAt ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have h1p : 0 < 1 + t := by linarith
  have h1_le : 1 ≤ 1 + t := by linarith
  have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
  have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
  have hnum : |Real.cos t * (1 + t) ^ 2 - Real.sin t * (2 * (1 + t))| ≤ 3 * (1 + t) ^ 2 := by
    calc |Real.cos t * (1 + t) ^ 2 - Real.sin t * (2 * (1 + t))|
        ≤ |Real.cos t * (1 + t) ^ 2| + |Real.sin t * (2 * (1 + t))| := abs_sub _ _
      _ = |Real.cos t| * (1 + t) ^ 2 + |Real.sin t| * (2 * (1 + t)) := by
          rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos h1p),
            abs_of_pos (show 0 < 2 * (1 + t) by linarith)]
      _ ≤ 1 * (1 + t) ^ 2 + 1 * (2 * (1 + t)) := by
          gcongr
      _ ≤ 3 * (1 + t) ^ 2 := by nlinarith
  have hden_pos : 0 < ((1 + t) ^ 2) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden_pos]
  calc |Real.cos t * (1 + t) ^ 2 - Real.sin t * (2 * (1 + t))| / ((1 + t) ^ 2) ^ 2
      ≤ (3 * (1 + t) ^ 2) / ((1 + t) ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ = 3 * (1 + t) ^ (-2 : ℤ) := by
        rw [zpow_neg]; norm_num; field_simp

/-- `example3WaveSpeed` satisfies **(A.1)**. -/
theorem example3WaveSpeed_A1 : WaveSpeedA1 example3WaveSpeed := by
  have hc1 : ContDiffOn ℝ 1 example3WaveSpeed (Ici 0) :=
    contDiff_const.contDiffOn.add (Real.contDiff_sin.contDiffOn.div
      ((contDiff_const.add contDiff_id).pow 2).contDiffOn fun t ht ↦ by
        have : 0 ≤ t := ht; positivity)
  have hbounds (t : ℝ) (ht : 0 ≤ t) : 1 ≤ example3WaveSpeed t ∧ example3WaveSpeed t ≤ 3 := by
    have h1 : 1 ≤ (1 + t) ^ 2 := by nlinarith
    have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    have hden_pos : 0 < (1 + t) ^ 2 := by positivity
    have hdiv : |Real.sin t / (1 + t) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos hden_pos]
      exact (div_le_one hden_pos).mpr (hsin.trans h1)
    rw [abs_le] at hdiv
    dsimp only [example3WaveSpeed]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hc1, fun t ht ↦ by linarith [(hbounds t ht).1], ⟨3, ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (hbounds t ht).2

/-- `example3WaveSpeed` satisfies **(A.4)** (`A₀ ≥ 1 > 0` and `a' ∈ L¹(0, ∞)`). -/
theorem example3WaveSpeed_A4 : WaveSpeedA4 example3WaveSpeed := by
  have hA0 : 1 ≤ waveSpeedInf example3WaveSpeed := by
    rw [waveSpeedInf_def]
    refine le_csInf ⟨2, ⟨0, le_rfl, by norm_num [example3WaveSpeed]⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ht
    have h1 : 1 ≤ (1 + t) ^ 2 := by nlinarith
    have hden_pos : 0 < (1 + t) ^ 2 := by positivity
    have hdiv : |Real.sin t / (1 + t) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos hden_pos]
      exact (div_le_one hden_pos).mpr ((Real.abs_sin_le_one t).trans h1)
    rw [abs_le] at hdiv
    dsimp only [example3WaveSpeed]
    linarith
  have had_cont : ContinuousOn (derivWithin example3WaveSpeed (Ici 0)) (Ici 0) :=
    example3WaveSpeed_A1.1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hdom : IntegrableOn (fun t : ℝ ↦ 3 * (1 + t) ^ (-2 : ℤ)) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (I := 3) (a := 0)
      (b := fun R : ℝ ↦ R) (l := atTop) (fun R ↦ ?_) tendsto_id ?_
    · rcases le_or_gt 0 R with hR | hR
      · have hcont : ContinuousOn (fun t : ℝ ↦ 3 * (1 + t) ^ (-2 : ℤ)) (Icc 0 R) :=
          continuousOn_const.mul ((continuousOn_const.add continuousOn_id).zpow₀ (-2 : ℤ)
            fun t ht ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one ht.1).ne')
        exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · rw [Ioc_eq_empty_of_le hR.le]
        exact integrableOn_empty
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
      have hcongr : ∫ t in (0 : ℝ)..R, ‖3 * (1 + t) ^ (-2 : ℤ)‖ =
          ∫ t in (0 : ℝ)..R, 3 * (1 + t) ^ (-2 : ℤ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hR] at ht
        exact Real.norm_of_nonneg (by have := ht.1; positivity)
      rw [hcongr]
      have hftc : ∫ t in (0 : ℝ)..R, 3 * (1 + t) ^ (-2 : ℤ) =
          (-3 * (1 + R)⁻¹) - (-3 * (1 + (0 : ℝ))⁻¹) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ ↦ -3 * (1 + t)⁻¹) (fun t ht ↦ ?_) ?_
        · rw [uIcc_of_le hR] at ht
          have h1p : 1 + t ≠ 0 := by have := ht.1; linarith
          have hd : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
          convert (hd.inv h1p).const_mul (-3 : ℝ) using 1
          rw [zpow_neg]; norm_num; field_simp
        · have hcont : ContinuousOn (fun t : ℝ ↦ 3 * (1 + t) ^ (-2 : ℤ)) (uIcc 0 R) := by
            rw [uIcc_of_le hR]
            exact continuousOn_const.mul ((continuousOn_const.add continuousOn_id).zpow₀ (-2 : ℤ)
              fun t ht ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one ht.1).ne')
          exact hcont.intervalIntegrable
      rw [hftc]
      have hnonneg : 0 ≤ 3 * (1 + R)⁻¹ := by positivity
      norm_num
      linarith
  have hint : IntegrableOn (derivWithin example3WaveSpeed (Ici 0)) (Ioi 0) volume :=
    hdom.mono' ((had_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ example3_abs_deriv_le ht.le)
  exact ⟨by linarith, hint⟩

/-- **Example 3 `L²` bound**: for the oscillating wave speed `a(t) = 2 + sin t / (1 + t)²`,
Corollary 1.2 yields uniform `L²` boundedness for all `t ≥ 0`. -/
theorem example3_l2_bound {u₀ u₁ : ℝ → ℝ} (hu₀ : IsTestFunction u₀) (hu₁ : IsTestFunction u₁)
    (hv₁ : MemLp (spatialAntideriv u₁) 2 volume) {t : ℝ} (ht : 0 ≤ t) :
    l2NormSq (waveSol example3WaveSpeed u₀ u₁ t) ≤
      (waveSpeedInf example3WaveSpeed ^ 2)⁻¹ *
        initialEnergyConst example3WaveSpeed u₀ u₁ ^ 2 *
        Real.exp ((2 / waveSpeedInf example3WaveSpeed) *
          ∫ s in Ioi (0 : ℝ), |derivWithin example3WaveSpeed (Ici 0) s|) :=
  corollary_1_2 example3WaveSpeed_A1 example3WaveSpeed_A4 hu₀ hu₁ hv₁ ht

end Papers.arxiv_2309_05986
