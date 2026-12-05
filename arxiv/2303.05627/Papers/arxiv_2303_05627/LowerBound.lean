module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2303_05627.Estimators
public import Papers.arxiv_2303_05627.Hypotheses

import PaperLib.Probability.EmpiricalProcess.DisjointMaxLower
import Papers.arxiv_2303_05627.LowerBoundAux

/-!
# Asymptotic Lower Bound for the Centered Empirical Wavelet Deviation

This module establishes the paper-level export of the repaired Einmahl–Mason empirical-process
lower bound (`appendixA_prop2_repaired`) and proves the asymptotic almost-sure lower bound for the
normalized supremum of the centered wavelet deviation `estDn` on `(0, 1)ᵈ`
(`ae_eventually_exists_rateSeq_abs_estDn_div_sqrt_ge` and
`ae_le_liminf_rateSeq_sup_estDn_div_sqrt`), using a genuine `d`-dimensional disjointly supported
grid construction inside a high-density subcube.

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2303_05627

/-! ### 1. Repaired Einmahl–Mason Empirical-Process Lower Bound -/

/-- **Disjoint empirical-process lower bound** (repaired Einmahl–Mason proposition):
for an i.i.d. sequence `X` with law `P` and families `g n : Fin (k n) → S → ℝ` of
measurable bounded functions with `P`-almost-disjoint supports, lower-bounded variances
`Var[g n i; P] ≥ a n * σ₁ ^ 2`, `a n * k n → r > 0`, and rate conditions
`n * a n / |log (a n)| → ∞` and `|log (a n)| / log (log n) → ∞`, almost surely for every
`ε ∈ (0, 1)` the normalized maximum empirical deviation eventually exceeds `1 - ε`. -/
theorem appendixA_prop2_repaired
    {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → S} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ) (hX_law : ∀ i, μ.map (X i) = P)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_lim : Tendsto a atTop (𝓝 0))
    {k : ℕ → ℕ} {g : ∀ n, Fin (k n) → S → ℝ} (hg_meas : ∀ n i, Measurable (g n i))
    (hdisj : ∀ n (i j : Fin (k n)), i ≠ j → P {s | g n i s ≠ 0 ∧ g n j s ≠ 0} = 0)
    (hr : ∃ r > 0, Tendsto (fun n ↦ a n * (k n : ℝ)) atTop (𝓝 r))
    (hvar : ∃ σ₁ > 0, ∀ᶠ n in atTop, ∀ i : Fin (k n), a n * σ₁ ^ 2 ≤ Var[g n i; P])
    (hbdd : ∃ B > 0, ∀ᶠ n in atTop, ∀ i : Fin (k n), ∀ s, |g n i s| ≤ B)
    (h_rate1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * a n / |Real.log (a n)|) atTop atTop)
    (h_rate2 : Tendsto (fun n : ℕ ↦ |Real.log (a n)| / Real.log (Real.log (n : ℝ)))
      atTop atTop) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n in atTop, ∃ i : Fin (k n),
      1 - ε ≤ (∑ l : Fin n, g n i (X l ω) - (n : ℝ) * ∫ s, g n i s ∂P) /
        Real.sqrt ((n : ℝ) * Var[g n i; P] * (2 * |Real.log (a n)|)) :=
  ProbabilityTheory.ae_eventually_max_empirical_sub_mean_ge_of_disjoint
    hX_meas hX_indep hX_law ha_pos ha_lim hg_meas hdisj hr hvar hbdd h_rate1 h_rate2

/-! ### 2. High-Density Subcube and Rate Consequences of `ResolutionH4` -/

private theorem exists_high_density_cube {d : ℕ} [NeZero d]
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_cont : ContinuousOn c (unitOpenCube d))
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ (s₀ : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ ∧
      (Set.pi Set.univ (fun m ↦ Set.Icc (s₀ m - ℓ) (s₀ m + ℓ)) ⊆ unitOpenCube d) ∧
      (∀ s ∈ Set.pi Set.univ (fun m ↦ Set.Icc (s₀ m - ℓ) (s₀ m + ℓ)),
        (1 - τ) * copulaSupNorm d c ≤ c s) ∧
      C.measure.real (Set.pi Set.univ (fun m ↦ Set.Icc (s₀ m - ℓ) (s₀ m + ℓ))) ≤ 1 / 2 := by
  have hc_one : 1 ≤ copulaSupNorm d c := one_le_copulaSupNorm hc_dens hc_bdd
  have hc_pos : 0 < copulaSupNorm d c := lt_of_lt_of_le zero_lt_one hc_one
  have hlt_sup : (1 - τ / 2) * copulaSupNorm d c < copulaSupNorm d c := by nlinarith
  have hne : ((fun u ↦ |c u|) '' unitOpenCube d).Nonempty :=
    ⟨|c (fun _ ↦ (1 / 2 : ℝ))|, fun _ ↦ (1 / 2 : ℝ),
      mem_unitOpenCube.mpr fun _ ↦ by norm_num, rfl⟩
  rw [copulaSupNorm_apply] at hlt_sup
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hs₀_gt⟩ := exists_lt_of_lt_csSup hne hlt_sup
  dsimp only at hs₀_gt
  rw [← copulaSupNorm_apply, abs_of_nonneg (hc_dens.nonneg s₀)] at hs₀_gt
  have hopen : IsOpen (unitOpenCube d) :=
    unitOpenCube_def d ▸ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hcont_at : ContinuousAt c s₀ := hc_cont.continuousAt (hopen.mem_nhds hs₀)
  have hpre : c ⁻¹' Set.Ioi ((1 - τ) * copulaSupNorm d c) ∈ 𝓝 s₀ :=
    hcont_at.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds ((mul_lt_mul_of_pos_right (by linarith) hc_pos).trans hs₀_gt))
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let r₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun m ↦ min (s₀ m) (1 - s₀ m))
  have hr₁ : 0 < r₁ := by
    rw [Finset.lt_inf'_iff]
    intro m _
    have hm := mem_unitOpenCube.mp hs₀ m
    exact lt_min hm.1 (sub_pos.mpr hm.2)
  let ℓ : ℝ := min (r₁ / 2) (min (δ₁ / 2) ((4 * copulaSupNorm d c)⁻¹))
  have hℓ : 0 < ℓ := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  let D₀ : Set (Fin d → ℝ) := Set.pi Set.univ fun m ↦ Set.Icc (s₀ m - ℓ) (s₀ m + ℓ)
  have hD₀_sub : D₀ ⊆ unitOpenCube d := fun s hs ↦ mem_unitOpenCube.mpr fun m ↦ by
    have hm := hs m (Set.mem_univ m)
    have hr_le : r₁ ≤ min (s₀ m) (1 - s₀ m) := Finset.inf'_le _ (Finset.mem_univ m)
    have hℓr : ℓ < r₁ := (min_le_left _ _).trans_lt (by linarith)
    exact ⟨by linarith [hm.1, le_trans hr_le (min_le_left _ _)],
      by linarith [hm.2, le_trans hr_le (min_le_right _ _)]⟩
  have hD₀_low : ∀ s ∈ D₀, (1 - τ) * copulaSupNorm d c ≤ c s := fun s hs ↦ by
    have hdist : dist s s₀ < δ₁ := (dist_pi_lt_iff hδ₁).mpr fun m ↦ by
      have hm := hs m (Set.mem_univ m)
      rw [Real.dist_eq, abs_sub_lt_iff]
      have hℓδ : ℓ < δ₁ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
      exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
    exact (hball hdist).le
  have hD₀_meas : MeasurableSet D₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hD₀_vol : (volume D₀).toReal = (2 * ℓ) ^ d := by
    dsimp [D₀]
    rw [volume_pi_pi, ENNReal.toReal_prod]
    simp only [Real.volume_Icc,
      show ∀ m : Fin d, s₀ m + ℓ - (s₀ m - ℓ) = 2 * ℓ from fun _ ↦ by ring,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ℓ), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hD₀_prob : C.measure.real D₀ ≤ 1 / 2 := by
    have hC_real : C.measure.real D₀ = ∫ u in D₀, c u := by
      rw [← integral_indicator_one hD₀_meas, hc_dens.integral_eq]
      have heq_on : Set.EqOn (fun u ↦ D₀.indicator (1 : (Fin d → ℝ) → ℝ) u * c u)
          (D₀.indicator c) (unitOpenCube d) := fun u _ ↦ by
        by_cases hu : u ∈ D₀ <;> simp [hu]
      rw [setIntegral_congr_fun (measurableSet_unitOpenCube d) heq_on,
        setIntegral_indicator hD₀_meas, Set.inter_eq_right.mpr hD₀_sub]
    have hcon_int : IntegrableOn c D₀ := (hc_dens.integrableOn).mono_set hD₀_sub
    have hbd_on : ∀ u ∈ D₀, c u ≤ copulaSupNorm d c := fun u hu ↦
      (abs_of_nonneg (hc_dens.nonneg u)).symm.trans_le (le_copulaSupNorm hc_bdd (hD₀_sub hu))
    have hvol_lt : volume D₀ < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
    have hpow_le : (2 * ℓ) ^ d ≤ (2 * copulaSupNorm d c)⁻¹ := by
      have h2ℓ : 2 * ℓ ≤ (2 * copulaSupNorm d c)⁻¹ := by
        have h1 : ℓ ≤ (4 * copulaSupNorm d c)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
        calc 2 * ℓ ≤ 2 * (4 * copulaSupNorm d c)⁻¹ := by linarith
          _ = (2 * copulaSupNorm d c)⁻¹ := by field_simp [hc_pos.ne']; ring
      have hle1 : (2 * copulaSupNorm d c)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]; linarith
      calc (2 * ℓ) ^ d ≤ ((2 * copulaSupNorm d c)⁻¹) ^ d :=
            pow_le_pow_left₀ (by positivity) h2ℓ d
        _ ≤ ((2 * copulaSupNorm d c)⁻¹) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) hle1 (NeZero.pos d)
        _ = (2 * copulaSupNorm d c)⁻¹ := pow_one _
    calc C.measure.real D₀ = ∫ u in D₀, c u := hC_real
      _ ≤ ∫ _u in D₀, copulaSupNorm d c :=
          setIntegral_mono_on hcon_int (integrableOn_const (hs := hvol_lt.ne)) hD₀_meas hbd_on
      _ = copulaSupNorm d c * (2 * ℓ) ^ d := by simp [Measure.real, hD₀_vol, mul_comm]
      _ ≤ copulaSupNorm d c * (2 * copulaSupNorm d c)⁻¹ :=
          mul_le_mul_of_nonneg_left hpow_le hc_pos.le
      _ = 1 / 2 := by field_simp [hc_pos.ne']
  exact ⟨s₀, ℓ, hℓ, hD₀_sub, hD₀_low, hD₀_prob⟩

private theorem rate1_of_resolutionH4 {d : ℕ} [NeZero d] {j : ℕ → ℕ}
    (hj : ResolutionH4 d j) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 : ℝ) ^ (-(d * j n : ℤ)) /
      |Real.log ((2 : ℝ) ^ (-(d * j n : ℤ)))|) atTop atTop := by
  have hj_lim : Tendsto j atTop atTop := (ResolutionH4_iff d j).mp hj |>.2.1
  have hr1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((j n : ℝ) * (2 : ℝ) ^ ((d + 1) * j n)))
      atTop atTop := (ResolutionH4_iff d j).mp hj |>.2.2.1
  have hc_pos : 0 < ((d : ℝ) * Real.log 2)⁻¹ :=
    inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) (Real.log_pos one_lt_two))
  refine tendsto_atTop_mono' atTop ?_ (hr1.const_mul_atTop hc_pos)
  filter_upwards [hj_lim.eventually (Filter.eventually_ge_atTop 1)] with n hjn
  have hj_pos : (0 : ℝ) < j n := Nat.cast_pos.mpr hjn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have habs_log : |Real.log ((2 : ℝ) ^ (-(d * j n : ℤ)))| =
      (d : ℝ) * (j n : ℝ) * Real.log 2 := by
    rw [zpow_neg, ← Nat.cast_mul, zpow_natCast, Real.log_inv, abs_neg, Real.log_pow,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog2_pos.le)]
    push_cast; ring
  rw [habs_log, zpow_neg, ← Nat.cast_mul, zpow_natCast]
  have hpow : (2 : ℝ) ^ (d * j n) ≤ (2 : ℝ) ^ ((d + 1) * j n) :=
    pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right (j n) (Nat.le_succ d))
  have hstep : (n : ℝ) / ((j n : ℝ) * (2 : ℝ) ^ ((d + 1) * j n)) ≤
      (n : ℝ) / ((j n : ℝ) * (2 : ℝ) ^ (d * j n)) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
      (mul_le_mul_of_nonneg_left hpow hj_pos.le)
  calc ((d : ℝ) * Real.log 2)⁻¹ * ((n : ℝ) / ((j n : ℝ) * (2 : ℝ) ^ ((d + 1) * j n)))
      ≤ ((d : ℝ) * Real.log 2)⁻¹ * ((n : ℝ) / ((j n : ℝ) * (2 : ℝ) ^ (d * j n))) :=
        mul_le_mul_of_nonneg_left hstep hc_pos.le
    _ = (n : ℝ) * ((2 : ℝ) ^ (d * j n))⁻¹ / ((d : ℝ) * (j n : ℝ) * Real.log 2) := by
        field_simp [hd_pos.ne', hj_pos.ne', hlog2_pos.ne']

private theorem rate2_of_resolutionH4 {d : ℕ} [NeZero d] {j : ℕ → ℕ}
    (hj : ResolutionH4 d j) :
    Tendsto (fun n : ℕ ↦ |Real.log ((2 : ℝ) ^ (-(d * j n : ℤ)))| /
      Real.log (Real.log (n : ℝ))) atTop atTop := by
  have hr2 : Tendsto (fun n : ℕ ↦ (j n : ℝ) / Real.log (Real.log (n : ℝ))) atTop atTop :=
    (ResolutionH4_iff d j).mp hj |>.2.2.2
  have hc_pos : 0 < (d : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) (Real.log_pos one_lt_two)
  have heq : (fun n : ℕ ↦ |Real.log ((2 : ℝ) ^ (-(d * j n : ℤ)))| /
      Real.log (Real.log (n : ℝ))) =
      fun n : ℕ ↦ ((d : ℝ) * Real.log 2) * ((j n : ℝ) / Real.log (Real.log (n : ℝ))) := by
    ext n
    rw [zpow_neg, ← Nat.cast_mul, zpow_natCast, Real.log_inv, abs_neg, Real.log_pow,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two))]
    push_cast; ring
  rw [heq]
  exact hr2.const_mul_atTop hc_pos

/-! ### 3. Fixed-Level Disjoint Multidimensional Grid Lower Bound (Lemma 2) -/

private theorem lemma2_fixed_tau {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ}
    (h1 : WaveletH1 φ B) (h3 : WaveletH3 φ) {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_cont : ContinuousOn c (unitOpenCube d))
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∃ u ∈ unitOpenCube d,
      (1 - τ) * Real.sqrt ((1 - 2 * τ) * copulaSupNorm d c) ≤
        rateSeq d j n *
          (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u)) := by
  obtain ⟨s₀, ℓ, hℓ, hD₀_sub, hD₀_low, _⟩ :=
    exists_high_density_cube hc_dens hc_cont hc_bdd hτ0 (by linarith)
  let D₀ : Set (Fin d → ℝ) := Set.pi Set.univ fun m ↦ Set.Icc (s₀ m - ℓ) (s₀ m + ℓ)
  have hD₀_meas : MeasurableSet D₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2
  obtain ⟨D₁, _, hD₁_pos, _, hK_bd⟩ := kernelSqIntegral_bounds (d := d) h2 h3
  obtain ⟨M_K, hM_K_pos, hbd⟩ := exists_waveletKernelZ_bound h1
  have hc_one : 1 ≤ copulaSupNorm d c := one_le_copulaSupNorm hc_dens hc_bdd
  have hc_pos : 0 < copulaSupNorm d c := lt_of_lt_of_le zero_lt_one hc_one
  have hj_lim : Tendsto j atTop atTop := (ResolutionH4_iff d j).mp hj |>.2.1
  let mn : ℕ → ℕ := fun n ↦ Nat.floor (2 * ℓ * (2 : ℝ) ^ (j n) / (3 * (B : ℝ)))
  let k : ℕ → ℕ := fun n ↦ mn n ^ d
  let a : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(d * j n : ℤ))
  let e (n : ℕ) : Fin (k n) ≃ (Fin d → Fin (mn n)) :=
    (Fintype.equivFinOfCardEq (by simp [k])).symm
  let z (n : ℕ) (p : Fin d → Fin (mn n)) (coord : Fin d) : ℝ :=
    (s₀ coord - ℓ) + ((p coord : ℝ) + 1 / 2) * (3 * (B : ℝ)) * (2 : ℝ) ^ (-(j n : ℤ))
  let g (n : ℕ) (idx : Fin (k n)) (s : Fin d → ℝ) : ℝ :=
    tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ (j n) * s m)
      (fun m ↦ (2 : ℝ) ^ (j n) * z n (e n idx) m)
  have hz_box (n : ℕ) (p : Fin d → Fin (mn n)) (coord : Fin d) :
      s₀ coord - ℓ ≤ z n p coord - (B : ℝ) * (2 : ℝ) ^ (-(j n : ℤ)) ∧
        z n p coord + (B : ℝ) * (2 : ℝ) ^ (-(j n : ℤ)) ≤ s₀ coord + ℓ := by
    have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr h1.pos_B
    have hh_pos : (0 : ℝ) < (2 : ℝ) ^ (-(j n : ℤ)) := by positivity
    have hp_nn : (0 : ℝ) ≤ p coord := Nat.cast_nonneg _
    have hp1 : (p coord : ℝ) + 1 ≤ mn n := by exact_mod_cast Nat.succ_le_of_lt (p coord).isLt
    have hmn : (mn n : ℝ) ≤ 2 * ℓ * (2 : ℝ) ^ (j n) / (3 * (B : ℝ)) :=
      Nat.floor_le (by positivity)
    have hmn_mul : (mn n : ℝ) * (3 * (B : ℝ)) * (2 : ℝ) ^ (-(j n : ℤ)) ≤ 2 * ℓ := by
      have hmul := mul_le_mul_of_nonneg_right hmn
        (mul_nonneg (by positivity : 0 ≤ 3 * (B : ℝ)) hh_pos.le)
      have hh2 : (2 : ℝ) ^ (j n) * (2 : ℝ) ^ (-(j n : ℤ)) = 1 := by
        simp [zpow_neg, zpow_natCast]
      calc (mn n : ℝ) * (3 * (B : ℝ)) * (2 : ℝ) ^ (-(j n : ℤ))
          = (mn n : ℝ) * ((3 * (B : ℝ)) * (2 : ℝ) ^ (-(j n : ℤ))) := by ring
        _ ≤ (2 * ℓ * (2 : ℝ) ^ (j n) / (3 * (B : ℝ))) *
              ((3 * (B : ℝ)) * (2 : ℝ) ^ (-(j n : ℤ))) := hmul
        _ = 2 * ℓ * ((2 : ℝ) ^ (j n) * (2 : ℝ) ^ (-(j n : ℤ))) := by
            field_simp [hB_pos.ne']
        _ = 2 * ℓ := by rw [hh2, mul_one]
    refine ⟨?_, ?_⟩
    · dsimp [z]
      have h0 : 0 ≤ (3 * (p coord : ℝ) + 1 / 2) * (B : ℝ) * (2 : ℝ) ^ (-(j n : ℤ)) := by
        positivity
      linarith
    · dsimp [z]
      have h1_le : (3 * (p coord : ℝ) + 5 / 2) * (B : ℝ) * (2 : ℝ) ^ (-(j n : ℤ)) ≤
          ((p coord : ℝ) + 1) * (3 * (B : ℝ)) * (2 : ℝ) ^ (-(j n : ℤ)) := by
        have : (3 * (p coord : ℝ) + 5 / 2) ≤ 3 * ((p coord : ℝ) + 1) := by linarith
        nlinarith [mul_pos hB_pos hh_pos]
      have h2_le : ((p coord : ℝ) + 1) * (3 * (B : ℝ)) * (2 : ℝ) ^ (-(j n : ℤ)) ≤
          (mn n : ℝ) * (3 * (B : ℝ)) * (2 : ℝ) ^ (-(j n : ℤ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp1 (by positivity)) hh_pos.le
      linarith
  have hz_mem (n : ℕ) (p : Fin d → Fin (mn n)) : z n p ∈ D₀ := fun coord _ ↦ by
    have hbh : 0 < (B : ℝ) * (2 : ℝ) ^ (-(j n : ℤ)) :=
      mul_pos (Nat.cast_pos.mpr h1.pos_B) (by positivity)
    exact ⟨by linarith [(hz_box n p coord).1], by linarith [(hz_box n p coord).2]⟩
  have hsupp_coord (n : ℕ) (idx : Fin (k n)) (s : Fin d → ℝ) (hs : g n idx s ≠ 0)
      (coord : Fin d) : |s coord - z n (e n idx) coord| ≤ (B : ℝ) * (2 : ℝ) ^ (-(j n : ℤ)) := by
    have hcoord_ne : waveletKernelZ φ ((2 : ℝ) ^ (j n) * s coord)
        ((2 : ℝ) ^ (j n) * z n (e n idx) coord) ≠ 0 := fun hz0 ↦ by
      apply hs
      dsimp [g]
      rw [tensorKernelZ_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ coord) hz0
    have hle_B : |(2 : ℝ) ^ (j n) * s coord - (2 : ℝ) ^ (j n) * z n (e n idx) coord| ≤
        (B : ℝ) := by
      by_contra hlt
      exact hcoord_ne (waveletKernelZ_eq_zero_of_abs_sub_gt h1.support (lt_of_not_ge hlt))
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)] at hle_B
    calc |s coord - z n (e n idx) coord|
        = ((2 : ℝ) ^ (j n))⁻¹ * ((2 : ℝ) ^ (j n) * |s coord - z n (e n idx) coord|) := by
          field_simp
      _ ≤ ((2 : ℝ) ^ (j n))⁻¹ * (B : ℝ) := mul_le_mul_of_nonneg_left hle_B (by positivity)
      _ = (B : ℝ) * (2 : ℝ) ^ (-(j n : ℤ)) := by rw [zpow_neg, zpow_natCast]; ring
  have hg_supp (n : ℕ) (idx : Fin (k n)) (s : Fin d → ℝ) (hs : g n idx s ≠ 0) : s ∈ D₀ := by
    intro coord _
    have hab := abs_sub_le_iff.mp (hsupp_coord n idx s hs coord)
    exact ⟨by linarith [(hz_box n (e n idx) coord).1, hab.2],
      by linarith [(hz_box n (e n idx) coord).2, hab.1]⟩
  have hg_disj (n : ℕ) (i₁ i₂ : Fin (k n)) (hne : i₁ ≠ i₂) :
      C.measure {s | g n i₁ s ≠ 0 ∧ g n i₂ s ≠ 0} = 0 := by
    obtain ⟨coord, hcoord⟩ := Function.ne_iff.mp ((e n).injective.ne hne)
    have hdiff_ge : 1 ≤ |((e n i₁ coord : ℕ) : ℝ) - ((e n i₂ coord : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hcoord) with hlt | hlt
      · have h1' : ((e n i₁ coord : ℕ) : ℝ) + 1 ≤ ((e n i₂ coord : ℕ) : ℝ) := by
          exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1' : ((e n i₂ coord : ℕ) : ℝ) + 1 ≤ ((e n i₁ coord : ℕ) : ℝ) := by
          exact_mod_cast hlt
        rw [abs_of_pos (by linarith)]; linarith
    have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr h1.pos_B
    have hh_pos : (0 : ℝ) < (2 : ℝ) ^ (-(j n : ℤ)) := by positivity
    have hz_sep : 3 * (B : ℝ) * (2 : ℝ) ^ (-(j n : ℤ)) ≤
        |z n (e n i₁) coord - z n (e n i₂) coord| := by
      have hsub : z n (e n i₁) coord - z n (e n i₂) coord =
          (((e n i₁ coord : ℕ) : ℝ) - ((e n i₂ coord : ℕ) : ℝ)) *
            (3 * (B : ℝ) * (2 : ℝ) ^ (-(j n : ℤ))) := by dsimp [z]; ring
      rw [hsub, abs_mul, abs_of_pos (mul_pos (mul_pos (by norm_num) hB_pos) hh_pos)]
      simpa using mul_le_mul_of_nonneg_right hdiff_ge
        (mul_nonneg (mul_nonneg (by norm_num) hB_pos.le) hh_pos.le)
    have hemp : {s | g n i₁ s ≠ 0 ∧ g n i₂ s ≠ 0} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun s ⟨hs₁, hs₂⟩ ↦ ?_
      have htri : |z n (e n i₁) coord - z n (e n i₂) coord| ≤
          2 * (B : ℝ) * (2 : ℝ) ^ (-(j n : ℤ)) :=
        calc |z n (e n i₁) coord - z n (e n i₂) coord|
            ≤ |z n (e n i₁) coord - s coord| + |s coord - z n (e n i₂) coord| :=
              abs_sub_le _ _ _
          _ = |s coord - z n (e n i₁) coord| + |s coord - z n (e n i₂) coord| := by
              rw [abs_sub_comm]
          _ ≤ 2 * (B : ℝ) * (2 : ℝ) ^ (-(j n : ℤ)) := by
              linarith [hsupp_coord n i₁ s hs₁ coord, hsupp_coord n i₂ s hs₂ coord]
      linarith [mul_pos hB_pos hh_pos]
    rw [hemp, measure_empty]
  let U : ℕ → Ω → Fin d → ℝ := fun i ω m ↦ F m (X i ω m)
  have hU_meas : ∀ i, Measurable (U i) := fun i ↦
    measurable_pi_iff.mpr fun m ↦ (hF_meas m).comp ((measurable_pi_apply m).comp (hX_meas i))
  have hU_indep : iIndepFun U μ :=
    hX_indep.comp (fun _ x m ↦ F m (x m)) fun _ ↦
      measurable_pi_iff.mpr fun m ↦ (hF_meas m).comp (measurable_pi_apply m)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun n ↦ (2 : ℝ) ^ (d * j n)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
        (tendsto_atTop_atTop.mpr fun b ↦ by
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hj_lim.eventually (Filter.eventually_ge_atTop b))
          refine ⟨N, fun n hn ↦ ?_⟩
          calc b ≤ j n := hN n hn
            _ = 1 * j n := (one_mul _).symm
            _ ≤ d * j n := Nat.mul_le_mul_right (j n) (NeZero.pos d))
    have ha_eq : a = fun n ↦ ((2 : ℝ) ^ (d * j n))⁻¹ := by
      ext n; dsimp [a]; rw [zpow_neg, ← Nat.cast_mul, zpow_natCast]
    rw [ha_eq]; exact tendsto_inv_atTop_zero.comp hpow_lim
  have hg_meas : ∀ n i, Measurable (g n i) := fun n i ↦
    (continuous_rescaled_tensorKernelZ h1 (j n) (z n (e n i))).measurable
  have hr : ∃ r > 0, Tendsto (fun n ↦ a n * (k n : ℝ)) atTop (𝓝 r) := by
    have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr h1.pos_B
    let q : ℝ := 2 * ℓ / (3 * (B : ℝ))
    have hq_pos : 0 < q := div_pos (by positivity) (by positivity)
    have hinv_lim : Tendsto (fun n ↦ ((2 : ℝ) ^ (j n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hj_lim)
    have hm_lim : Tendsto (fun n ↦ (mn n : ℝ) / (2 : ℝ) ^ (j n)) atTop (𝓝 q) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_const_nhds (x := q)).sub hinv_lim)
        (tendsto_const_nhds (x := q)) (fun n ↦ ?_) (fun n ↦ ?_)
      · rw [le_div_iff₀ (by positivity), sub_mul, inv_mul_cancel₀ (by positivity)]
        have hlt : q * (2 : ℝ) ^ (j n) < (mn n : ℝ) + 1 := by
          simpa [mn, q, mul_div_right_comm] using Nat.lt_floor_add_one
            (2 * ℓ * (2 : ℝ) ^ (j n) / (3 * (B : ℝ)))
        linarith
      · rw [div_le_iff₀ (by positivity)]
        simpa [mn, q, mul_div_right_comm] using Nat.floor_le (by positivity :
          0 ≤ 2 * ℓ * (2 : ℝ) ^ (j n) / (3 * (B : ℝ)))
    refine ⟨q ^ d, pow_pos hq_pos d, (hm_lim.pow d).congr fun n ↦ ?_⟩
    dsimp [a, k]
    rw [div_pow, ← pow_mul, mul_comm (j n) d, zpow_neg, ← Nat.cast_mul, zpow_natCast,
      Nat.cast_pow, inv_mul_eq_div]
  let μ₀ : ℝ := copulaSupNorm d c * (2 * (B : ℝ) * M_K) ^ d
  have hvar_main : ∀ᶠ n in atTop, ∀ i : Fin (k n),
      (1 - 2 * τ) * copulaSupNorm d c * a n * kernelSqIntegral d φ (j n) (z n (e n i)) ≤
        Var[g n i; C.measure] := by
    have ha_ev : ∀ᶠ n in atTop, μ₀ ^ 2 * a n ≤ τ * copulaSupNorm d c * D₁ :=
      (ha_lim.const_mul (μ₀ ^ 2)).eventually
        (ge_mem_nhds (by simpa using mul_pos (mul_pos hτ0 hc_pos) hD₁_pos))
    filter_upwards [ha_ev] with n hn i
    have hmem2 : MemLp (g n i) 2 C.measure :=
      memLp_of_bounded (Eventually.of_forall fun s ↦ mem_Icc.mpr (abs_le.mp (by
        simpa [g] using tensorKernelZ_abs_le hbd _ _)))
        (hg_meas n i).aestronglyMeasurable 2
    have hm1_bd : |∫ s, g n i s ∂C.measure| ≤ μ₀ * a n := by
      rw [hc_dens.integral_eq]
      have hg_int_C : Integrable (g n i) C.measure := hmem2.integrable one_le_two
      have hmul_int : IntegrableOn (fun s ↦ g n i s * c s) (unitOpenCube d) :=
        hc_dens.integrable_mul hg_int_C
      have hint_abs : Integrable (fun s ↦ |g n i s|) :=
        integrable_abs_rescaled_tensorKernelZ h1 hbd (j n) (z n (e n i))
      calc |∫ s in unitOpenCube d, g n i s * c s|
          ≤ ∫ s in unitOpenCube d, |g n i s * c s| := abs_integral_le_integral_abs
        _ ≤ ∫ s in unitOpenCube d, copulaSupNorm d c * |g n i s| :=
            setIntegral_mono_on hmul_int.abs (hint_abs.const_mul _).integrableOn
              (measurableSet_unitOpenCube d) fun s hs ↦ by
                rw [abs_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (le_copulaSupNorm hc_bdd hs) (abs_nonneg _)
        _ ≤ ∫ s, copulaSupNorm d c * |g n i s| :=
            setIntegral_le_integral (hint_abs.const_mul _)
              (Eventually.of_forall fun _ ↦ mul_nonneg hc_pos.le (abs_nonneg _))
        _ = copulaSupNorm d c * ∫ s, |g n i s| := integral_const_mul _ _
        _ ≤ μ₀ * a n := by
            dsimp [μ₀, a]; rw [mul_assoc, mul_comm ((2 * (B : ℝ) * M_K) ^ d) _]
            exact mul_le_mul_of_nonneg_left
              (integral_abs_rescaled_tensorKernelZ_le h1 hbd (j n) (z n (e n i))) hc_pos.le
    have hm2_ge : (1 - τ) * copulaSupNorm d c * a n *
        kernelSqIntegral d φ (j n) (z n (e n i)) ≤ ∫ s, (g n i s) ^ 2 ∂C.measure := by
      rw [hc_dens.integral_eq]
      have hsq_int_C : Integrable (fun s ↦ (g n i s) ^ 2) C.measure :=
        Integrable.of_bound ((hg_meas n i).pow_const 2).aestronglyMeasurable ((M_K ^ d) ^ 2)
          (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by
              simpa [g] using tensorKernelZ_abs_le hbd _ _) 2)
      have hmul_int : IntegrableOn (fun s ↦ (g n i s) ^ 2 * c s) (unitOpenCube d) :=
        hc_dens.integrable_mul hsq_int_C
      have hsq_on : IntegrableOn (fun s ↦ (g n i s) ^ 2) D₀ :=
        (integrableOn_const (C := (M_K ^ d) ^ 2) (hs :=
          (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne)).mono'
          ((hg_meas n i).pow_const 2).aestronglyMeasurable.restrict
          (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by
              simpa [g] using tensorKernelZ_abs_le hbd _ _) 2)
      have hsq_eq :
          ∫ s in D₀, (g n i s) ^ 2 = a n * kernelSqIntegral d φ (j n) (z n (e n i)) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_]
        · exact integral_sq_rescaled_tensorKernelZ φ (j n) (z n (e n i))
        · have hg0 : g n i s = 0 := by by_contra hne; exact hs (hg_supp n i s hne)
          simp [hg0]
      calc (1 - τ) * copulaSupNorm d c * a n * kernelSqIntegral d φ (j n) (z n (e n i))
          = ((1 - τ) * copulaSupNorm d c) * ∫ s in D₀, (g n i s) ^ 2 := by rw [hsq_eq]; ring
        _ = ∫ s in D₀, ((1 - τ) * copulaSupNorm d c) * (g n i s) ^ 2 :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ s in D₀, (g n i s) ^ 2 * c s :=
            setIntegral_mono_on (hsq_on.const_mul _) (hmul_int.mono_set hD₀_sub) hD₀_meas
              fun s hs ↦ by
                rw [mul_comm ((g n i s) ^ 2) (c s)]
                exact mul_le_mul_of_nonneg_right (hD₀_low s hs) (sq_nonneg _)
        _ ≤ ∫ s in unitOpenCube d, (g n i s) ^ 2 * c s :=
            setIntegral_mono_set hmul_int (Eventually.of_forall fun s ↦
              mul_nonneg (sq_nonneg _) (hc_dens.nonneg s))
              (Eventually.of_forall fun _ h ↦ hD₀_sub h)
    have hm1_sq : (∫ s, g n i s ∂C.measure) ^ 2 ≤ μ₀ ^ 2 * a n * a n := by
      calc (∫ s, g n i s ∂C.measure) ^ 2
          = |∫ s, g n i s ∂C.measure| ^ 2 := (sq_abs _).symm
        _ ≤ (μ₀ * a n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hm1_bd 2
        _ = μ₀ ^ 2 * a n * a n := by ring
    have htail : (∫ s, g n i s ∂C.measure) ^ 2 ≤
        τ * copulaSupNorm d c * a n * kernelSqIntegral d φ (j n) (z n (e n i)) := by
      calc (∫ s, g n i s ∂C.measure) ^ 2
          ≤ (μ₀ ^ 2 * a n) * a n := hm1_sq
        _ ≤ (τ * copulaSupNorm d c * D₁) * a n := mul_le_mul_of_nonneg_right hn (ha_pos n).le
        _ ≤ (τ * copulaSupNorm d c * kernelSqIntegral d φ (j n) (z n (e n i))) * a n := by
            gcongr; exact (hK_bd (j n) _).1
        _ = τ * copulaSupNorm d c * a n * kernelSqIntegral d φ (j n) (z n (e n i)) := by ring
    rw [variance_eq_sub hmem2]
    simp only [Pi.pow_apply]
    linarith
  let σ₁ : ℝ := Real.sqrt ((1 - 2 * τ) * copulaSupNorm d c * D₁)
  have hσ₁_pos : 0 < σ₁ := Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith) hc_pos) hD₁_pos)
  have hvar : ∃ σ₁ > 0, ∀ᶠ n in atTop, ∀ i : Fin (k n), a n * σ₁ ^ 2 ≤ Var[g n i; C.measure] :=
    ⟨σ₁, hσ₁_pos, hvar_main.mono fun n hn i ↦ by
      have hsq : σ₁ ^ 2 = (1 - 2 * τ) * copulaSupNorm d c * D₁ :=
        Real.sq_sqrt (mul_pos (mul_pos (by linarith) hc_pos) hD₁_pos).le
      calc a n * σ₁ ^ 2 = (1 - 2 * τ) * copulaSupNorm d c * a n * D₁ := by rw [hsq]; ring
        _ ≤ (1 - 2 * τ) * copulaSupNorm d c * a n * kernelSqIntegral d φ (j n) (z n (e n i)) :=
            mul_le_mul_of_nonneg_left (hK_bd (j n) _).1
              (mul_nonneg (mul_nonneg (by linarith) hc_pos.le) (ha_pos n).le)
        _ ≤ Var[g n i; C.measure] := hn i⟩
  have hbdd : ∃ M_bd > 0, ∀ᶠ n in atTop, ∀ i : Fin (k n), ∀ s, |g n i s| ≤ M_bd :=
    ⟨M_K ^ d, pow_pos hM_K_pos d, Eventually.of_forall fun n i s ↦ by
      simpa [g] using tensorKernelZ_abs_le hbd _ _⟩
  have hmain := appendixA_prop2_repaired hU_meas hU_indep hU_law ha_pos ha_lim hg_meas hg_disj
    hr hvar hbdd (rate1_of_resolutionH4 hj) (rate2_of_resolutionH4 hj)
  filter_upwards [hmain] with ω hω
  filter_upwards [hω τ hτ0 (by linarith), Filter.eventually_ge_atTop 1,
    hj_lim.eventually (Filter.eventually_ge_atTop 1), hvar_main] with
    n ⟨idx, hidx⟩ hn1 hjn1 hvar_n
  refine ⟨z n (e n idx), hD₀_sub (hz_mem n (e n idx)), ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hjn_pos : (0 : ℝ) < j n := Nat.cast_pos.mpr hjn1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK_pos : 0 < kernelSqIntegral d φ (j n) (z n (e n idx)) :=
    lt_of_lt_of_le hD₁_pos (hK_bd (j n) _).1
  have hV_pos : 0 < Var[g n idx; C.measure] := lt_of_lt_of_le
    (mul_pos (mul_pos (mul_pos (by linarith : 0 < 1 - 2 * τ) hc_pos) (ha_pos n)) hK_pos)
    (hvar_n idx)
  have habs_log : |Real.log (a n)| = (d : ℝ) * (j n : ℝ) * Real.log 2 := by
    dsimp [a]
    rw [zpow_neg, ← Nat.cast_mul, zpow_natCast, Real.log_inv, abs_neg, Real.log_pow,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog2_pos.le)]
    push_cast; ring
  let S_ω : ℝ := ∑ l : Fin n, g n idx (U l ω) - (n : ℝ) * ∫ s, g n idx s ∂C.measure
  have hS_pos : 0 < S_ω := by
    have hden : 0 < Real.sqrt ((n : ℝ) * Var[g n idx; C.measure] * (2 * |Real.log (a n)|)) := by
      rw [Real.sqrt_pos, habs_log]; positivity
    have hprod : (1 - τ) * Real.sqrt ((n : ℝ) * Var[g n idx; C.measure] *
        (2 * |Real.log (a n)|)) ≤ S_ω := (le_div_iff₀ hden).mp hidx
    exact lt_of_lt_of_le (mul_pos (by linarith) hden) hprod
  have hest_eq : |estDn μ d φ (j n) n F X ω (z n (e n idx))| =
      ((n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j n)) * S_ω := by
    rw [estDn_eq_scaled_sum_sub h1 hX_meas hF_meas hU_law (j n) n ω (z n (e n idx))]
    exact abs_of_nonneg (mul_nonneg (by positivity) hS_pos.le)
  have hden_le : (1 - 2 * τ) * copulaSupNorm d c *
      ((n : ℝ) * a n * kernelSqIntegral d φ (j n) (z n (e n idx)) * (2 * |Real.log (a n)|)) ≤
      (n : ℝ) * Var[g n idx; C.measure] * (2 * |Real.log (a n)|) := by
    have hv := hvar_n idx
    calc (1 - 2 * τ) * copulaSupNorm d c *
          ((n : ℝ) * a n * kernelSqIntegral d φ (j n) (z n (e n idx)) * (2 * |Real.log (a n)|))
        = (n : ℝ) * ((1 - 2 * τ) * copulaSupNorm d c * a n *
            kernelSqIntegral d φ (j n) (z n (e n idx))) * (2 * |Real.log (a n)|) := by ring
      _ ≤ (n : ℝ) * Var[g n idx; C.measure] * (2 * |Real.log (a n)|) := by gcongr
  have hsqrt_inv :
      Real.sqrt ((1 - 2 * τ) * copulaSupNorm d c) /
        Real.sqrt ((n : ℝ) * Var[g n idx; C.measure] * (2 * |Real.log (a n)|)) ≤
      1 / Real.sqrt ((n : ℝ) * a n * kernelSqIntegral d φ (j n) (z n (e n idx)) *
        (2 * |Real.log (a n)|)) := by
    have hV_den_pos :
        0 < Real.sqrt ((n : ℝ) * Var[g n idx; C.measure] * (2 * |Real.log (a n)|)) := by
      rw [Real.sqrt_pos, habs_log]; positivity
    have ha_den_pos :
        0 < Real.sqrt ((n : ℝ) * a n * kernelSqIntegral d φ (j n) (z n (e n idx)) *
          (2 * |Real.log (a n)|)) := by
      rw [Real.sqrt_pos, habs_log]; positivity
    rw [div_le_div_iff₀ hV_den_pos ha_den_pos, one_mul,
      ← Real.sqrt_mul (mul_pos (by linarith) hc_pos).le]
    exact Real.sqrt_le_sqrt hden_le
  have hrate_eq : rateSeq d j n * (((n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j n)) /
      Real.sqrt (kernelSqIntegral d φ (j n) (z n (e n idx)))) =
      1 / Real.sqrt ((n : ℝ) * a n * kernelSqIntegral d φ (j n) (z n (e n idx)) *
        (2 * |Real.log (a n)|)) := by
    rw [rateSeq_apply, habs_log]
    have h_scale : (n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j n) =
        Real.sqrt (((n : ℝ)⁻¹ * (2 : ℝ) ^ (d * j n)) ^ 2) :=
      (Real.sqrt_sq (by positivity)).symm
    rw [h_scale, ← mul_div_assoc, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_div (by positivity), one_div, ← Real.sqrt_inv]
    congr 1
    dsimp [a]
    rw [zpow_neg, ← Nat.cast_mul, zpow_natCast]
    field_simp [hn_pos.ne', hjn_pos.ne', hd_pos.ne', hlog2_pos.ne', hK_pos.ne']
  calc (1 - τ) * Real.sqrt ((1 - 2 * τ) * copulaSupNorm d c)
      ≤ (S_ω / Real.sqrt ((n : ℝ) * Var[g n idx; C.measure] * (2 * |Real.log (a n)|))) *
          Real.sqrt ((1 - 2 * τ) * copulaSupNorm d c) :=
        mul_le_mul_of_nonneg_right hidx (Real.sqrt_nonneg _)
    _ = S_ω * (Real.sqrt ((1 - 2 * τ) * copulaSupNorm d c) /
          Real.sqrt ((n : ℝ) * Var[g n idx; C.measure] * (2 * |Real.log (a n)|))) := by ring
    _ ≤ S_ω * (1 / Real.sqrt ((n : ℝ) * a n * kernelSqIntegral d φ (j n) (z n (e n idx)) *
          (2 * |Real.log (a n)|))) :=
        mul_le_mul_of_nonneg_left hsqrt_inv hS_pos.le
    _ = rateSeq d j n * (|estDn μ d φ (j n) n F X ω (z n (e n idx))| /
          Real.sqrt (kernelSqIntegral d φ (j n) (z n (e n idx)))) := by
        rw [hest_eq, ← hrate_eq]; ring

/-! ### 4. Main Asymptotic Lower Bound Theorems -/

/-- **Almost-sure existential lower bound** for the normalized centered wavelet deviation on
`(0, 1)ᵈ`: almost surely, for every `ε > 0`, for all sufficiently large `n`, there exists
`u ∈ (0, 1)ᵈ` at which the normalized deviation exceeds `√‖c‖_∞ - ε`. -/
theorem ae_eventually_exists_rateSeq_abs_estDn_div_sqrt_ge
    {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B) (h3 : WaveletH3 φ)
    {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_cont : ContinuousOn c (unitOpenCube d))
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ u ∈ unitOpenCube d,
      Real.sqrt (copulaSupNorm d c) - ε ≤
        rateSeq d j n *
          (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u)) := by
  let L (r : ℕ) : ℝ :=
    (1 - ((r : ℝ) + 3)⁻¹) * Real.sqrt ((1 - 2 * ((r : ℝ) + 3)⁻¹) * copulaSupNorm d c)
  have hL_all : ∀ r : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∃ u ∈ unitOpenCube d,
      L r ≤ rateSeq d j n *
        (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u)) := fun r ↦
    lemma2_fixed_tau h1 h3 hj hc_dens hc_cont hc_bdd hX_meas hX_indep hF_meas hU_law
      (by positivity) (by rw [one_div, inv_lt_inv₀ (by positivity) (by norm_num)]; linarith)
  have h_all : ∀ᵐ ω ∂μ, ∀ r : ℕ, ∀ᶠ n in atTop, ∃ u ∈ unitOpenCube d,
      L r ≤ rateSeq d j n *
        (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u)) :=
    ae_all_iff.mpr hL_all
  have hL_lim : Tendsto L atTop (𝓝 (Real.sqrt (copulaSupNorm d c))) := by
    have hinv : Tendsto (fun r : ℕ ↦ ((r : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1_lim : Tendsto (fun r : ℕ ↦ 1 - ((r : ℝ) + 3)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have h2_lim : Tendsto (fun r : ℕ ↦
        Real.sqrt ((1 - 2 * ((r : ℝ) + 3)⁻¹) * copulaSupNorm d c)) atTop
        (𝓝 (Real.sqrt (copulaSupNorm d c))) := by
      have hin : Tendsto (fun r : ℕ ↦ (1 - 2 * ((r : ℝ) + 3)⁻¹) * copulaSupNorm d c) atTop
          (𝓝 (copulaSupNorm d c)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul 2)).mul_const
          (copulaSupNorm d c)
      exact continuous_sqrt.continuousAt.tendsto.comp hin
    simpa [L] using h1_lim.mul h2_lim
  filter_upwards [h_all] with ω hω ε hε
  obtain ⟨r, hr⟩ := (hL_lim.eventually (isOpen_Ioi.mem_nhds (by
    linarith : Real.sqrt (copulaSupNorm d c) - ε < Real.sqrt (copulaSupNorm d c)))).exists
  exact (hω r).mono fun n ⟨u, hu, hle⟩ ↦ ⟨u, hu, hr.le.trans hle⟩

/-- **Asymptotic lower bound (Lemma 2)**: under `(H.1)`, `(H.3)`, `(H.4)`, and continuous
bounded copula density `c` on `(0, 1)ᵈ`, almost surely
`√‖c‖_∞ ≤ liminf_{n → ∞} r_n * sup_{u ∈ (0, 1)ᵈ} (|D_n(u)| / √∫ K²(x, 2^{j_n} u) dx)`. -/
theorem ae_le_liminf_rateSeq_sup_estDn_div_sqrt
    {d : ℕ} [NeZero d] {φ : ℝ → ℝ} {B : ℕ} (h1 : WaveletH1 φ B) (h3 : WaveletH3 φ)
    {j : ℕ → ℕ} (hj : ResolutionH4 d j)
    {C : ProbabilityTheory.MultivariateCopula d} {c : (Fin d → ℝ) → ℝ}
    (hc_dens : IsCopulaDensity d C c) (hc_cont : ContinuousOn c (unitOpenCube d))
    (hc_bdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure) :
    ∀ᵐ ω ∂μ, Real.sqrt (copulaSupNorm d c) ≤ Filter.liminf (fun n : ℕ ↦
      sSup ((fun u ↦ rateSeq d j n *
        (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) ''
          unitOpenCube d)) atTop := by
  obtain ⟨C_bd, hfreq⟩ := ae_frequently_rateSeq_sup_estDn_div_sqrt_le h1 h3 hj hc_dens hc_bdd
    hX_meas hX_indep hF_meas hU_law
  have hev := ae_eventually_exists_rateSeq_abs_estDn_div_sqrt_ge h1 h3 hj hc_dens hc_cont hc_bdd
    hX_meas hX_indep hF_meas hU_law
  filter_upwards [hev, hfreq] with ω hω_ev hω_freq
  let S : ℕ → ℝ := fun n ↦ sSup ((fun u ↦ rateSeq d j n *
    (|estDn μ d φ (j n) n F X ω u| / Real.sqrt (kernelSqIntegral d φ (j n) u))) ''
      unitOpenCube d)
  have hcob : Filter.IsCoboundedUnder (fun x1 x2 ↦ x2 ≤ x1) atTop S :=
    ⟨C_bd, fun a ha ↦ by
      obtain ⟨n, hle, ha_le⟩ := (hω_freq.and_eventually ha).exists
      exact ha_le.trans hle⟩
  have h_eps : ∀ ε : ℝ, 0 < ε → Real.sqrt (copulaSupNorm d c) - ε ≤ Filter.liminf S atTop :=
    fun ε hε ↦ Filter.le_liminf_of_le hcob ((hω_ev ε hε).mono fun n ⟨u, hu, hle⟩ ↦
      hle.trans (le_csSup (bddAbove_rateSeq_abs_estDn_div_sqrt h1 h3 j hX_meas hF_meas hU_law n ω)
        ⟨u, hu, rfl⟩))
  by_contra hlt
  have hgap : 0 < Real.sqrt (copulaSupNorm d c) - Filter.liminf S atTop :=
    sub_pos.mpr (lt_of_not_ge hlt)
  linarith [h_eps ((Real.sqrt (copulaSupNorm d c) - Filter.liminf S atTop) / 2) (by linarith)]

end Papers.arxiv_2303_05627
