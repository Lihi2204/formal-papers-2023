module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahad Al Basir, Jahangir Chowdhury, Delfim
   F. M. Torres, "Dynamics of a Double-Impulsive Control Model of Integrated Pest Management
   Using Perturbation Methods and Floquet Theory", arXiv:2304.13548 (v1),
   https://arxiv.org/abs/2304.13548, DOI: https://doi.org/10.3390/axioms12040391. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13548.Boundedness
public import Papers.arxiv_2304_13548.Subsystems

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero-Mean Gauge Primitives and Global Pest-Free Attraction

This module constructs under standard Lean axioms the bounded zero-mean gauge primitives
`IPMParams.vGauge` and `IPMParams.sGauge`, slicewise monotonicity lemmas along impulsive
trajectories, and the unified time-averaged global attraction theorem
`IPMParams.tendsto_sub_pestFreeOrbit_of_avg` for arbitrary impulse periods `τ₁, τ₂ > 0`.

## Main declarations

- `IPMParams.vGauge`, `IPMParams.sGauge`, `IPMParams.abs_vGauge_le`, `IPMParams.abs_sGauge_le`,
  `IPMParams.hasDerivAt_vGauge`, `IPMParams.hasDerivAt_sGauge`: bounded continuous zero-mean gauge
  primitives of `vStar` and `sStar` on `ℝ` and their classical derivatives away from impulses.
- `IPMParams.antitoneOn_of_slice_nonpos`, `IPMParams.antitoneOn_Ico_of_slice_nonpos`: slicewise
  monotonicity criteria across impulse discontinuities.
- `IPMParams.tendsto_sub_pestFreeOrbit_of_avg`: unified time-averaged global attraction theorem for
  every trajectory starting in `ODE.nonnegOrthant (Fin 5)` with `0 < crop X₀`.

## Source correspondence

- `\label{cond1}`, `\label{mod15}`–`\label{mod24}`:
  `IPMParams.vGauge`, `IPMParams.sGauge`, `IPMParams.abs_vGauge_le`, `IPMParams.abs_sGauge_le`,
  `IPMParams.hasDerivAt_vGauge`, `IPMParams.hasDerivAt_sGauge`,
  `IPMParams.antitoneOn_of_slice_nonpos`, `IPMParams.antitoneOn_Ico_of_slice_nonpos`,
  `IPMParams.tendsto_sub_pestFreeOrbit_of_avg`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2304_13548

namespace IPMParams

/-! ## 1. Bounded Zero-Mean Gauge Primitives -/

/-- Zero-mean primitive `∫₀ᵗ (v^*(u) - vᵢ / (γ τ₁)) du` absorbing periodic biopesticide swings. -/
noncomputable def vGauge (p : IPMParams) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (p.vStar u - p.vᵢ / (p.γ * p.τ₁))

/-- Zero-mean primitive `∫₀ᵗ (s^*(u) - sᵢ / (μ τ₂)) du` absorbing periodic chemical swings. -/
noncomputable def sGauge (p : IPMParams) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, (p.sStar u - p.sᵢ / (p.μ * p.τ₂))

theorem vGauge_def (p : IPMParams) (t : ℝ) :
    p.vGauge t = ∫ u in (0 : ℝ)..t, (p.vStar u - p.vᵢ / (p.γ * p.τ₁)) := rfl

theorem sGauge_def (p : IPMParams) (t : ℝ) :
    p.sGauge t = ∫ u in (0 : ℝ)..t, (p.sStar u - p.sᵢ / (p.μ * p.τ₂)) := rfl

@[simp, grind =] theorem vGauge_zero (p : IPMParams) : p.vGauge 0 = 0 := by
  simp [vGauge_def]

@[simp, grind =] theorem sGauge_zero (p : IPMParams) : p.sGauge 0 = 0 := by
  simp [sGauge_def]

theorem continuous_vGauge {p : IPMParams} (hp : p.HasStandingAssumptions) :
    Continuous p.vGauge := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ p.vStar u - p.vᵢ / (p.γ * p.τ₁)) volume a b :=
    fun a b ↦ (p.intervalIntegrable_vStar hp a b).sub intervalIntegrable_const
  exact (intervalIntegral.continuous_primitive hint 0).congr fun t ↦ (p.vGauge_def t).symm

theorem continuous_sGauge {p : IPMParams} (hp : p.HasStandingAssumptions) :
    Continuous p.sGauge := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ p.sStar u - p.sᵢ / (p.μ * p.τ₂)) volume a b :=
    fun a b ↦ (p.intervalIntegrable_sStar hp a b).sub intervalIntegrable_const
  exact (intervalIntegral.continuous_primitive hint 0).congr fun t ↦ (p.sGauge_def t).symm

theorem vGauge_eq_integral_sub {p : IPMParams} (hp : p.HasStandingAssumptions) (t : ℝ) :
    p.vGauge t = (∫ u in (0 : ℝ)..t, p.vStar u) - t * (p.vᵢ / (p.γ * p.τ₁)) := by
  rw [vGauge_def, intervalIntegral.integral_sub (p.intervalIntegrable_vStar hp 0 t)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero]

theorem sGauge_eq_integral_sub {p : IPMParams} (hp : p.HasStandingAssumptions) (t : ℝ) :
    p.sGauge t = (∫ u in (0 : ℝ)..t, p.sStar u) - t * (p.sᵢ / (p.μ * p.τ₂)) := by
  rw [sGauge_def, intervalIntegral.integral_sub (p.intervalIntegrable_sStar hp 0 t)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- Uniform bound `|vGauge p t| ≤ vᵢ / γ` for all `t ≥ 0`. -/
theorem abs_vGauge_le {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ} (ht : 0 ≤ t) :
    |p.vGauge t| ≤ p.vᵢ / p.γ := by
  rw [p.vGauge_eq_integral_sub hp t]
  have hge := p.integral_vStar_ge hp ht
  have hle := p.integral_vStar_le hp ht
  rw [sub_zero] at hge hle
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform bound `|sGauge p t| ≤ sᵢ / μ` for all `t ≥ 0`. -/
theorem abs_sGauge_le {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ} (ht : 0 ≤ t) :
    |p.sGauge t| ≤ p.sᵢ / p.μ := by
  rw [p.sGauge_eq_integral_sub hp t]
  have hge := p.integral_sStar_ge hp ht
  have hle := p.integral_sStar_le hp ht
  rw [sub_zero] at hge hle
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem continuousAt_vStar_of_not_mem {p : IPMParams} (hp : p.HasStandingAssumptions)
    {t : ℝ} (ht : 0 < t) (hnot : t ∉ p.bioImpulseSet) : ContinuousAt p.vStar t :=
  (p.hasDerivAt_vStar hp ht hnot).continuousAt

private theorem continuousAt_sStar_of_not_mem {p : IPMParams} (hp : p.HasStandingAssumptions)
    {t : ℝ} (ht : 0 < t) (hnot : t ∉ p.chemImpulseSet) : ContinuousAt p.sStar t :=
  (p.hasDerivAt_sStar hp ht hnot).continuousAt

private theorem stronglyMeasurableAtFilter_periodic_of_not_mem {f : ℝ → ℝ} {τ : ℝ}
    (hτ : 0 < τ) {t : ℝ} (ht : 0 < t) (hnot : ¬∃ n : ℕ, 1 ≤ n ∧ t = (n : ℝ) * τ)
    (hcont : ∀ s > 0, (¬∃ n : ℕ, 1 ≤ n ∧ s = (n : ℝ) * τ) → ContinuousAt f s) :
    StronglyMeasurableAtFilter f (𝓝 t) volume := by
  have hnear : ContinuousOn f (Ioo ((⌊t / τ⌋₊ : ℝ) * τ) (((⌊t / τ⌋₊ + 1 : ℕ) : ℝ) * τ)) := by
    intro s hs
    have hs_pos : 0 < s := (mul_nonneg (Nat.cast_nonneg _) hτ.le).trans_lt hs.1
    have hs_nmem : ¬∃ n : ℕ, 1 ≤ n ∧ s = (n : ℝ) * τ := by
      rintro ⟨n, _, rfl⟩
      have h1 : ⌊t / τ⌋₊ < n := by
        exact_mod_cast (mul_lt_mul_iff_left₀ hτ).mp hs.1
      have h2 : n < ⌊t / τ⌋₊ + 1 := by
        exact_mod_cast (mul_lt_mul_iff_left₀ hτ).mp hs.2
      omega
    exact (hcont s hs_pos hs_nmem).continuousWithinAt
  have ht_mem : t ∈ Ioo ((⌊t / τ⌋₊ : ℝ) * τ) (((⌊t / τ⌋₊ + 1 : ℕ) : ℝ) * τ) := by
    have hle : (⌊t / τ⌋₊ : ℝ) * τ ≤ t :=
      (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg ht.le hτ.le))
    have hne : t ≠ (⌊t / τ⌋₊ : ℝ) * τ := fun heq ↦ by
      rcases eq_or_ne ⌊t / τ⌋₊ 0 with h0 | h0
      · rw [h0, Nat.cast_zero, zero_mul] at heq; exact ht.ne' heq
      · exact hnot ⟨⌊t / τ⌋₊, Nat.one_le_iff_ne_zero.mpr h0, heq⟩
    have hlt2 : t < ((⌊t / τ⌋₊ + 1 : ℕ) : ℝ) * τ := by
      push_cast; exact (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (t / τ))
    exact ⟨lt_of_le_of_ne hle hne.symm, hlt2⟩
  exact hnear.stronglyMeasurableAtFilter isOpen_Ioo t ht_mem

/-- Under standing assumptions, `vGauge` has classical derivative `vStar t - vᵢ / (γ τ₁)` at
every `t > 0` outside `bioImpulseSet`. -/
theorem hasDerivAt_vGauge {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ} (ht : 0 < t)
    (hnot : t ∉ p.bioImpulseSet) :
    HasDerivAt p.vGauge (p.vStar t - p.vᵢ / (p.γ * p.τ₁)) t := by
  let f : ℝ → ℝ := fun u ↦ p.vStar u - p.vᵢ / (p.γ * p.τ₁)
  have hf_int : IntervalIntegrable f volume 0 t :=
    (p.intervalIntegrable_vStar hp 0 t).sub intervalIntegrable_const
  have hf_cont : ContinuousAt f t :=
    (p.continuousAt_vStar_of_not_mem hp ht hnot).sub continuousAt_const
  have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume :=
    stronglyMeasurableAtFilter_periodic_of_not_mem hp.τ₁_pos ht hnot fun s hs hsn ↦
      (p.continuousAt_vStar_of_not_mem hp hs hsn).sub continuousAt_const
  exact intervalIntegral.integral_hasDerivAt_right hf_int hmeas hf_cont

/-- Under standing assumptions, `sGauge` has classical derivative `sStar t - sᵢ / (μ τ₂)` at
every `t > 0` outside `chemImpulseSet`. -/
theorem hasDerivAt_sGauge {p : IPMParams} (hp : p.HasStandingAssumptions) {t : ℝ} (ht : 0 < t)
    (hnot : t ∉ p.chemImpulseSet) :
    HasDerivAt p.sGauge (p.sStar t - p.sᵢ / (p.μ * p.τ₂)) t := by
  let f : ℝ → ℝ := fun u ↦ p.sStar u - p.sᵢ / (p.μ * p.τ₂)
  have hf_int : IntervalIntegrable f volume 0 t :=
    (p.intervalIntegrable_sStar hp 0 t).sub intervalIntegrable_const
  have hf_cont : ContinuousAt f t :=
    (p.continuousAt_sStar_of_not_mem hp ht hnot).sub continuousAt_const
  have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume :=
    stronglyMeasurableAtFilter_periodic_of_not_mem hp.τ₂_pos ht hnot fun s hs hsn ↦
      (p.continuousAt_sStar_of_not_mem hp hs hsn).sub continuousAt_const
  exact intervalIntegral.integral_hasDerivAt_right hf_int hmeas hf_cont

/-! ## 2. Slicewise Differential Inequality and Global Attraction Engine -/

/-- Under standing assumptions, any function `f` continuous on `[T, ∞)` (`T ≥ 0`) with nonpositive
classical derivative on `(T, ∞) \ impulseSet` is antitone on `[T, ∞)`. -/
theorem antitoneOn_of_slice_nonpos {p : IPMParams} (hp : p.HasStandingAssumptions)
    {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hf_cont : ContinuousOn f (Ici T))
    (hderiv : ∀ t > T, t ∉ p.impulseSet → ∃ f', HasDerivAt f f' t ∧ f' ≤ 0) :
    AntitoneOn f (Ici T) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact le_rfl
  suffices h : ∀ n : ℕ, ∀ s ∈ Icc a b, s ≤ p.impulseTime n → f s ≤ f a by
    obtain ⟨N, hN⟩ := ((tendsto_atTop.mp (p.tendsto_impulseTime_atTop hp)) b).exists
    exact h N b ⟨hab_lt.le, le_rfl⟩ hN
  intro n
  induction n with
  | zero =>
    intro s hs hs0
    rw [impulseTime_zero] at hs0
    have ha0 : a = 0 := le_antisymm (hs.1.trans hs0) (hT.trans ha)
    have hs_eq : s = a := le_antisymm (hs0.trans (ha0 ▸ le_rfl)) hs.1
    rw [hs_eq]
  | succ n ih =>
    intro s hs hs_le
    let t_n := p.impulseTime n
    by_cases hsn : s ≤ t_n
    · exact ih s hs hsn
    push Not at hsn
    let u := max a t_n
    have hu_mem : u ∈ Icc a b := ⟨le_max_left _ _, max_le hab_lt.le (hsn.le.trans hs.2)⟩
    have hu_le_s : u ≤ s := max_le hs.1 hsn.le
    have hf_sub : ContinuousOn f (Icc u s) :=
      hf_cont.mono fun r hr ↦ ha.trans (hu_mem.1.trans hr.1)
    have hanti_slice : AntitoneOn f (Icc u s) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u s) hf_sub ?_ ?_
      · intro r hr
        rw [interior_Icc] at hr
        have hr_gt : T < r := ha.trans_lt (hu_mem.1.trans_lt hr.1)
        have hr_mem : r ∈ Ioo (p.impulseTime n) (p.impulseTime (n + 1)) :=
          ⟨(le_max_right a t_n).trans_lt hr.1, hr.2.trans_le hs_le⟩
        obtain ⟨_, hfd, _⟩ := hderiv r hr_gt (p.disjoint_Ioo_impulseTime_impulseSet hp n hr_mem)
        exact hfd.differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        have hr_gt : T < r := ha.trans_lt (hu_mem.1.trans_lt hr.1)
        have hr_mem : r ∈ Ioo (p.impulseTime n) (p.impulseTime (n + 1)) :=
          ⟨(le_max_right a t_n).trans_lt hr.1, hr.2.trans_le hs_le⟩
        obtain ⟨f', hfd, hf'_le⟩ := hderiv r hr_gt
          (p.disjoint_Ioo_impulseTime_impulseSet hp n hr_mem)
        rwa [hfd.deriv]
    have hfs_le_fu : f s ≤ f u := hanti_slice ⟨le_rfl, hu_le_s⟩ ⟨hu_le_s, le_rfl⟩ hu_le_s
    rcases max_cases a t_n with ⟨hu_eq, _⟩ | ⟨hu_eq, h_atn⟩
    · simpa only [u, hu_eq] using hfs_le_fu
    · have htn_mem : t_n ∈ Icc a b := ⟨h_atn.le, hsn.le.trans hs.2⟩
      have hftn_le : f t_n ≤ f a := ih t_n htn_mem le_rfl
      have hfs_le_tn : f s ≤ f t_n := by simpa only [u, hu_eq] using hfs_le_fu
      exact hfs_le_tn.trans hftn_le

/-- Under standing assumptions, any function `f` continuous on `[a, b)` (`a ≥ 0`) with nonpositive
classical derivative on `(a, b) \ impulseSet` is antitone on `[a, b)`. -/
theorem antitoneOn_Ico_of_slice_nonpos {p : IPMParams} (hp : p.HasStandingAssumptions)
    {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hf_cont : ContinuousOn f (Ico a b))
    (hderiv : ∀ t ∈ Ioo a b, t ∉ p.impulseSet → ∃ f', HasDerivAt f f' t ∧ f' ≤ 0) :
    AntitoneOn f (Ico a b) := by
  intro u hu v hv huv
  rcases huv.eq_or_lt with rfl | huv_lt
  · exact le_rfl
  suffices h : ∀ n : ℕ, ∀ s ∈ Icc u v, s ≤ p.impulseTime n → f s ≤ f u by
    obtain ⟨N, hN⟩ := ((tendsto_atTop.mp (p.tendsto_impulseTime_atTop hp)) v).exists
    exact h N v ⟨huv_lt.le, le_rfl⟩ hN
  intro n
  induction n with
  | zero =>
    intro s hs hs0
    rw [impulseTime_zero] at hs0
    have hu0 : u = 0 := le_antisymm (hs.1.trans hs0) (ha.trans hu.1)
    have hs_eq : s = u := le_antisymm (hs0.trans (hu0 ▸ le_rfl)) hs.1
    rw [hs_eq]
  | succ n ih =>
    intro s hs hs_le
    let t_n := p.impulseTime n
    by_cases hsn : s ≤ t_n
    · exact ih s hs hsn
    push Not at hsn
    let w := max u t_n
    have hw_mem : w ∈ Icc u v := ⟨le_max_left _ _, max_le huv_lt.le (hsn.le.trans hs.2)⟩
    have hw_le_s : w ≤ s := max_le hs.1 hsn.le
    have hf_sub : ContinuousOn f (Icc w s) :=
      hf_cont.mono fun r hr ↦ ⟨hu.1.trans (hw_mem.1.trans hr.1),
        (hr.2.trans hs.2).trans_lt hv.2⟩
    have hanti_slice : AntitoneOn f (Icc w s) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc w s) hf_sub ?_ ?_
      · intro r hr
        rw [interior_Icc] at hr
        have hr_mem_ab : r ∈ Ioo a b :=
          ⟨hu.1.trans_lt (hw_mem.1.trans_lt hr.1),
            lt_trans (lt_of_lt_of_le hr.2 hs.2) hv.2⟩
        have hr_mem : r ∈ Ioo (p.impulseTime n) (p.impulseTime (n + 1)) :=
          ⟨(le_max_right u t_n).trans_lt hr.1, hr.2.trans_le hs_le⟩
        obtain ⟨_, hfd, _⟩ := hderiv r hr_mem_ab
          (p.disjoint_Ioo_impulseTime_impulseSet hp n hr_mem)
        exact hfd.differentiableAt.differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        have hr_mem_ab : r ∈ Ioo a b :=
          ⟨hu.1.trans_lt (hw_mem.1.trans_lt hr.1),
            lt_trans (lt_of_lt_of_le hr.2 hs.2) hv.2⟩
        have hr_mem : r ∈ Ioo (p.impulseTime n) (p.impulseTime (n + 1)) :=
          ⟨(le_max_right u t_n).trans_lt hr.1, hr.2.trans_le hs_le⟩
        obtain ⟨f', hfd, hf'_le⟩ := hderiv r hr_mem_ab
          (p.disjoint_Ioo_impulseTime_impulseSet hp n hr_mem)
        rwa [hfd.deriv]
    have hfs_le_fw : f s ≤ f w := hanti_slice ⟨le_rfl, hw_le_s⟩ ⟨hw_le_s, le_rfl⟩ hw_le_s
    rcases max_cases u t_n with ⟨hw_eq, _⟩ | ⟨hw_eq, h_utn⟩
    · simpa only [w, hw_eq] using hfs_le_fw
    · have htn_mem : t_n ∈ Icc u v := ⟨h_utn.le, hsn.le.trans hs.2⟩
      have hftn_le : f t_n ≤ f u := ih t_n htn_mem le_rfl
      have hfs_le_tn : f s ≤ f t_n := by simpa only [w, hw_eq] using hfs_le_fw
      exact hfs_le_tn.trans hftn_le

theorem le_of_tendsto_zero_right_and_antitoneOn_Ioo {f : ℝ → ℝ} {f₀ b : ℝ}
    (hf₀ : Tendsto f (𝓝[>] 0) (𝓝 f₀)) (hanti : AntitoneOn f (Ioo 0 b))
    {t : ℝ} (ht : t ∈ Ioo 0 b) : f t ≤ f₀ := by
  refine ge_of_tendsto hf₀ ?_
  filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
  exact hanti ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le

private theorem tendsto_susceptiblePest_atTop_of_avg {p : IPMParams}
    (hp : p.HasStandingAssumptions) {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    (h₂ : p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂)) :
    Tendsto (susceptiblePest ∘ X) atTop (𝓝 0) := by
  let σ₂ : ℝ :=
    p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂) - (p.c₁ * p.α * p.k - p.d)
  have hσ₂ : 0 < σ₂ := sub_pos.mpr h₂
  let δ : ℝ := σ₂ / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨Tx, hTx_pos, hTx⟩ := hX.eventually_crop_le_add_pos hp hX₀
    (show 0 < δ / (p.c₁ * p.α + 1) by have := hp.c₁_nonneg; have := hp.α_nonneg; positivity)
  obtain ⟨Tv, hTv_pos, hTv⟩ := hX.eventually_vStar_sub_le_biopesticide hp
    (fun r hr ↦ hX.infectedPest_nonneg hp hX₀ hr)
    (show 0 < δ / (p.lmb + 1) by have := hp.lmb_nonneg; positivity)
  obtain ⟨Ts, hTs_pos, hTs⟩ := hX.eventually_sStar_sub_le_chemPesticide hp
    (show 0 < δ / (p.m₁ + 1) by have := hp.m₁_nonneg; positivity)
  let T : ℝ := max Tx (max Tv Ts)
  have hT_pos : 0 < T := hTx_pos.trans_le (le_max_left _ _)
  let C₂ : ℝ := p.lmb * (p.vᵢ / p.γ) + p.m₁ * (p.sᵢ / p.μ)
  have hbound : ∀ t ≥ T, susceptiblePest (X t) ≤
      susceptiblePest (X T) * Real.exp C₂ * Real.exp (-(σ₂ / 4) * (t - T)) := by
    intro t ht
    rw [hX.susceptiblePest_eq_mul_exp_on_Icc hp hT_pos ht]
    have hpt : ∀ s ∈ Icc T t,
        p.c₁ * p.α * crop (X s) - p.lmb * biopesticide (X s) - p.d - p.m₁ * chemPesticide (X s) ≤
          (p.c₁ * p.α * p.k - p.d) - p.lmb * p.vStar s - p.m₁ * p.sStar s + 3 * δ := by
      intro s hs
      have hx_s := hTx s (hs.1.trans' (le_max_left _ _))
      have hv_s := hTv s (hs.1.trans' ((le_max_left _ _).trans (le_max_right _ _)))
      have hs_s := hTs s (hs.1.trans' ((le_max_right _ _).trans (le_max_right _ _)))
      have hc₁α_le : p.c₁ * p.α * (δ / (p.c₁ * p.α + 1)) ≤ δ := by
        have hpos : 0 < p.c₁ * p.α + 1 := by
          have := hp.c₁_nonneg; have := hp.α_nonneg; positivity
        rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith [hp.c₁_nonneg, hp.α_nonneg]
      have hx_term : p.c₁ * p.α * crop (X s) ≤ p.c₁ * p.α * p.k + δ := by
        have h1 : p.c₁ * p.α * crop (X s) ≤ p.c₁ * p.α * (p.k + δ / (p.c₁ * p.α + 1)) :=
          mul_le_mul_of_nonneg_left hx_s (mul_nonneg hp.c₁_nonneg hp.α_nonneg)
        linarith
      have hlmb_le : p.lmb * (δ / (p.lmb + 1)) ≤ δ := by
        have hpos : 0 < p.lmb + 1 := by have := hp.lmb_nonneg; positivity
        rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith [hp.lmb_nonneg]
      have hv_term : p.lmb * p.vStar s - δ ≤ p.lmb * biopesticide (X s) := by
        have h1 : p.lmb * (p.vStar s - δ / (p.lmb + 1)) ≤ p.lmb * biopesticide (X s) :=
          mul_le_mul_of_nonneg_left hv_s hp.lmb_nonneg
        linarith
      have hm₁_le : p.m₁ * (δ / (p.m₁ + 1)) ≤ δ := by
        have hpos : 0 < p.m₁ + 1 := by have := hp.m₁_nonneg; positivity
        rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith [hp.m₁_nonneg]
      have hs_term : p.m₁ * p.sStar s - δ ≤ p.m₁ * chemPesticide (X s) := by
        have h1 : p.m₁ * (p.sStar s - δ / (p.m₁ + 1)) ≤ p.m₁ * chemPesticide (X s) :=
          mul_le_mul_of_nonneg_left hs_s hp.m₁_nonneg
        linarith
      linarith
    have hint_rhs : IntervalIntegrable (fun s ↦
        (p.c₁ * p.α * p.k - p.d) - p.lmb * p.vStar s - p.m₁ * p.sStar s + 3 * δ) volume T t :=
      (((intervalIntegrable_const.sub ((p.intervalIntegrable_vStar hp T t).const_mul p.lmb)).sub
        ((p.intervalIntegrable_sStar hp T t).const_mul p.m₁))).add intervalIntegrable_const
    have hint_lhs : IntervalIntegrable (fun s ↦
        p.c₁ * p.α * crop (X s) - p.lmb * biopesticide (X s) - p.d - p.m₁ * chemPesticide (X s))
        volume T t := by
      have hc0 : ContinuousOn (fun s ↦ crop (X s)) (Icc T t) := fun s hs ↦
        (hX.continuousAt_crop (hT_pos.trans_le hs.1)).continuousWithinAt
      have hbio : ContinuousOn (p.bioResidual X) (Icc T t) := fun s hs ↦
        (hX.continuousAt_bioResidual hp (hT_pos.trans_le hs.1)).continuousWithinAt
      have hchem : ContinuousOn (p.chemResidual X) (Icc T t) := fun s hs ↦
        (hX.continuousAt_chemResidual hp (hT_pos.trans_le hs.1)).continuousWithinAt
      have hv_int : IntervalIntegrable (fun s ↦ biopesticide (X s)) volume T t := by
        have hv_eq : (fun s ↦ biopesticide (X s)) = fun s ↦ p.bioResidual X s + p.vStar s :=
          funext (p.biopesticide_eq_bioResidual_add X)
        rw [hv_eq]
        exact (uIcc_of_le ht ▸ hbio).intervalIntegrable.add (p.intervalIntegrable_vStar hp T t)
      have hs_int : IntervalIntegrable (fun s ↦ chemPesticide (X s)) volume T t := by
        have hs_eq : (fun s ↦ chemPesticide (X s)) = fun s ↦ p.chemResidual X s + p.sStar s :=
          funext (p.chemPesticide_eq_chemResidual_add X)
        rw [hs_eq]
        exact (uIcc_of_le ht ▸ hchem).intervalIntegrable.add (p.intervalIntegrable_sStar hp T t)
      exact ((((uIcc_of_le ht ▸ (continuousOn_const.mul hc0)).intervalIntegrable.sub
        (hv_int.const_mul p.lmb)).sub intervalIntegrable_const)).sub (hs_int.const_mul p.m₁)
    have hint_mono : ∫ s in T..t,
        (p.c₁ * p.α * crop (X s) - p.lmb * biopesticide (X s) - p.d -
          p.m₁ * chemPesticide (X s)) ≤
        ∫ s in T..t,
          ((p.c₁ * p.α * p.k - p.d) - p.lmb * p.vStar s - p.m₁ * p.sStar s + 3 * δ) :=
      intervalIntegral.integral_mono_on ht hint_lhs hint_rhs hpt
    have hsplit : ∫ s in T..t,
        ((p.c₁ * p.α * p.k - p.d) - p.lmb * p.vStar s - p.m₁ * p.sStar s + 3 * δ) =
        (p.c₁ * p.α * p.k - p.d + 3 * δ) * (t - T) - p.lmb * (∫ s in T..t, p.vStar s) -
          p.m₁ * (∫ s in T..t, p.sStar s) := by
      have hfun : (fun s ↦
          (p.c₁ * p.α * p.k - p.d) - p.lmb * p.vStar s - p.m₁ * p.sStar s + 3 * δ) =
          fun s ↦ (p.c₁ * p.α * p.k - p.d + 3 * δ) -
            (p.lmb * p.vStar s + p.m₁ * p.sStar s) := by
        ext s; ring
      rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const
        (((p.intervalIntegrable_vStar hp T t).const_mul p.lmb).add
          ((p.intervalIntegrable_sStar hp T t).const_mul p.m₁)),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - T),
        intervalIntegral.integral_add ((p.intervalIntegrable_vStar hp T t).const_mul p.lmb)
          ((p.intervalIntegrable_sStar hp T t).const_mul p.m₁),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    have hv_ge := mul_le_mul_of_nonneg_left (p.integral_vStar_ge hp ht) hp.lmb_nonneg
    have hs_ge := mul_le_mul_of_nonneg_left (p.integral_sStar_ge hp ht) hp.m₁_nonneg
    have hint_upper : ∫ s in T..t,
        (p.c₁ * p.α * crop (X s) - p.lmb * biopesticide (X s) - p.d -
          p.m₁ * chemPesticide (X s)) ≤ C₂ - (σ₂ / 4) * (t - T) := by
      have hlin : (p.c₁ * p.α * p.k - p.d + 3 * δ) * (t - T) -
          p.lmb * ((t - T) * (p.vᵢ / (p.γ * p.τ₁)) - p.vᵢ / p.γ) -
          p.m₁ * ((t - T) * (p.sᵢ / (p.μ * p.τ₂)) - p.sᵢ / p.μ) =
          C₂ - (σ₂ / 4) * (t - T) := by
        dsimp [C₂, δ, σ₂]; ring
      linarith
    have hyT : 0 ≤ susceptiblePest (X T) := hX.susceptiblePest_nonneg hp hX₀ hT_pos
    calc susceptiblePest (X T) * Real.exp (∫ s in T..t,
          (p.c₁ * p.α * crop (X s) - p.lmb * biopesticide (X s) - p.d -
            p.m₁ * chemPesticide (X s)))
      _ ≤ susceptiblePest (X T) * Real.exp (C₂ - (σ₂ / 4) * (t - T)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_upper) hyT
      _ = susceptiblePest (X T) * Real.exp C₂ * Real.exp (-(σ₂ / 4) * (t - T)) := by
          rw [sub_eq_add_neg, Real.exp_add, mul_assoc, neg_mul]
  have hexp_lim : Tendsto
      (fun t : ℝ ↦ susceptiblePest (X T) * Real.exp C₂ * Real.exp (-(σ₂ / 4) * (t - T)))
      atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(σ₂ / 4) * (t - T))) atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ -(σ₂ / 4) * (t - T)) atTop atBot :=
        (tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop_of_neg
          (by linarith)
      exact Real.tendsto_exp_atBot.comp harg
    simpa [mul_zero] using tendsto_const_nhds.mul hexp0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop T] with t ht
    exact hX.susceptiblePest_nonneg hp hX₀ (hT_pos.trans_le ht)
  · filter_upwards [eventually_ge_atTop T] with t ht
    exact hbound t ht

private theorem tendsto_infectedPest_atTop_of_avg {p : IPMParams}
    (hp : p.HasStandingAssumptions) {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    (hy_lim : Tendsto (susceptiblePest ∘ X) atTop (𝓝 0))
    (h₃ : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sᵢ / (p.μ * p.τ₂)) :
    Tendsto (infectedPest ∘ X) atTop (𝓝 0) := by
  let σ₃ : ℝ := p.m₂ * p.sᵢ / (p.μ * p.τ₂) - (p.c₂ * p.φ * p.k * p.α - (p.d + p.δ))
  have hσ₃ : 0 < σ₃ := sub_pos.mpr h₃
  let zTilde : ℝ → ℝ := fun t ↦ Real.exp (p.m₂ * p.sGauge t) * infectedPest (X t)
  have hzTilde_cont : ContinuousOn zTilde (Ioi 0) := by
    intro t ht
    have hs : ContinuousAt (fun u ↦ Real.exp (p.m₂ * p.sGauge u)) t :=
      (Real.continuous_exp.comp (continuous_const.mul (p.continuous_sGauge hp))).continuousAt
    exact (hs.mul (hX.continuousAt_infectedPest ht)).continuousWithinAt
  have hzTilde_deriv : ∀ t > 0, t ∉ p.impulseSet → HasDerivAt zTilde
      ((p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * (p.sᵢ / (p.μ * p.τ₂)) +
          p.c₂ * p.φ * p.α * (crop (X t) - p.k) - p.m₂ * p.chemResidual X t) * zTilde t +
        Real.exp (p.m₂ * p.sGauge t) * p.lmb * susceptiblePest (X t) * biopesticide (X t)) t := by
    intro t ht himp
    have himp' : t ∉ p.bioImpulseSet ∧ t ∉ p.chemImpulseSet := by
      rwa [mem_impulseSet_iff, not_or] at himp
    have hexp_d : HasDerivAt (fun u ↦ Real.exp (p.m₂ * p.sGauge u))
        (p.m₂ * (p.sStar t - p.sᵢ / (p.μ * p.τ₂)) * Real.exp (p.m₂ * p.sGauge t)) t := by
      have hd := (p.hasDerivAt_sGauge hp ht himp'.2).const_mul p.m₂
      simpa [mul_comm] using hd.exp
    have hz_d := (hasDerivAt_state_iff.mp (hX.hasDerivAt ht himp)).2.2.1
    rw [infectedPest_ipmDrift] at hz_d
    refine (hexp_d.mul hz_d).congr_deriv ?_
    dsimp only [zTilde]
    rw [p.chemResidual_def X t]
    ring
  obtain ⟨M, _, hM⟩ := p.exists_pos_bound_of_isSolutionFrom hp hX₀ hX
  have hsrc_lim : Tendsto (fun t ↦
      Real.exp (p.m₂ * p.sGauge t) * p.lmb * susceptiblePest (X t) * biopesticide (X t))
      atTop (𝓝 0) := by
    let Bsrc : ℝ := Real.exp (p.m₂ * (p.sᵢ / p.μ)) * p.lmb * M
    have hupper : Tendsto (fun t ↦ Bsrc * susceptiblePest (X t)) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul hy_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hp.lmb_nonneg)
        (hX.susceptiblePest_nonneg hp hX₀ ht)) (hX.biopesticide_nonneg hp hX₀ ht)
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have hsg := (abs_le.mp (p.abs_sGauge_le hp ht.le)).2
      have hexp_le : Real.exp (p.m₂ * p.sGauge t) ≤ Real.exp (p.m₂ * (p.sᵢ / p.μ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsg hp.m₂_nonneg)
      have hv_le : biopesticide (X t) ≤ M := (hM t ht).2.2.2.1
      have hy_nn : 0 ≤ susceptiblePest (X t) := hX.susceptiblePest_nonneg hp hX₀ ht
      have hv_nn : 0 ≤ biopesticide (X t) := hX.biopesticide_nonneg hp hX₀ ht
      have h1 : Real.exp (p.m₂ * p.sGauge t) * p.lmb * biopesticide (X t) ≤ Bsrc := by
        dsimp only [Bsrc]
        calc Real.exp (p.m₂ * p.sGauge t) * p.lmb * biopesticide (X t)
          _ ≤ Real.exp (p.m₂ * (p.sᵢ / p.μ)) * p.lmb * biopesticide (X t) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hexp_le hp.lmb_nonneg) hv_nn
          _ ≤ Real.exp (p.m₂ * (p.sᵢ / p.μ)) * p.lmb * M :=
              mul_le_mul_of_nonneg_left hv_le (mul_nonneg (Real.exp_pos _).le hp.lmb_nonneg)
      have hprod := mul_le_mul_of_nonneg_right h1 hy_nn
      linarith [show Real.exp (p.m₂ * p.sGauge t) * p.lmb * susceptiblePest (X t) *
          biopesticide (X t) =
          Real.exp (p.m₂ * p.sGauge t) * p.lmb * biopesticide (X t) * susceptiblePest (X t) by
        ring, show Bsrc * susceptiblePest (X t) = susceptiblePest (X t) * Bsrc by ring]
  have hzTilde_lim : Tendsto zTilde atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := ε / 2
    have hη : 0 < η := half_pos hε
    let δx : ℝ := (σ₃ / 4) / (p.c₂ * p.φ * p.α + 1)
    have hδx : 0 < δx := by
      have := hp.c₂_nonneg; have := hp.φ_nonneg; have := hp.α_nonneg; positivity
    obtain ⟨Tx, hTx_pos, hTx⟩ := hX.eventually_crop_le_add_pos hp hX₀ hδx
    obtain ⟨Ts, hTs⟩ := Metric.tendsto_atTop.mp (hX.tendsto_chemResidual_atTop hp)
      ((σ₃ / 4) / (p.m₂ + 1)) (by have := hp.m₂_nonneg; positivity)
    obtain ⟨Tsrc, hTsrc⟩ := Metric.tendsto_atTop.mp hsrc_lim ((σ₃ / 2) * (η / 2)) (by positivity)
    let T : ℝ := max Tx (max Ts Tsrc)
    have hT_pos : 0 < T := hTx_pos.trans_le (le_max_left _ _)
    let f : ℝ → ℝ := fun r ↦ Real.exp ((σ₃ / 2) * r) * (zTilde r - η / 2)
    have hf_cont : ContinuousOn f (Ici T) := by
      refine (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn.mul ?_
      exact (hzTilde_cont.mono fun r hr ↦ hT_pos.trans_le hr).sub continuousOn_const
    have hf_anti : AntitoneOn f (Ici T) := by
      refine p.antitoneOn_of_slice_nonpos hp hT_pos.le hf_cont ?_
      intro t ht himp
      have ht_pos : 0 < t := hT_pos.trans ht
      have hz_d := hzTilde_deriv t ht_pos himp
      have he_d : HasDerivAt (fun r : ℝ ↦ Real.exp ((σ₃ / 2) * r))
          ((σ₃ / 2) * Real.exp ((σ₃ / 2) * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (σ₃ / 2)).exp
      refine ⟨_, (he_d.mul (hz_d.sub_const (η / 2))), ?_⟩
      have hx_t : crop (X t) - p.k ≤ δx := by linarith [hTx t (ht.le.trans' (le_max_left _ _))]
      have hcx_le : p.c₂ * p.φ * p.α * (crop (X t) - p.k) ≤ σ₃ / 4 := by
        have hpos : 0 < p.c₂ * p.φ * p.α + 1 := by
          have := hp.c₂_nonneg; have := hp.φ_nonneg; have := hp.α_nonneg; positivity
        have h1 : p.c₂ * p.φ * p.α * (crop (X t) - p.k) ≤ p.c₂ * p.φ * p.α * δx :=
          mul_le_mul_of_nonneg_left hx_t
            (mul_nonneg (mul_nonneg hp.c₂_nonneg hp.φ_nonneg) hp.α_nonneg)
        have h2 : p.c₂ * p.φ * p.α * δx ≤ σ₃ / 4 := by
          dsimp only [δx]
          rw [mul_div_assoc', div_le_iff₀ hpos]
          have hnn : 0 ≤ p.c₂ * p.φ * p.α :=
            mul_nonneg (mul_nonneg hp.c₂_nonneg hp.φ_nonneg) hp.α_nonneg
          nlinarith
        exact h1.trans h2
      have hs_abs : |p.chemResidual X t| ≤ (σ₃ / 4) / (p.m₂ + 1) := by
        have hdist := hTs t (ht.le.trans' ((le_max_left _ _).trans (le_max_right _ _)))
        rw [Real.dist_eq, sub_zero] at hdist
        exact hdist.le
      have hms_le : -p.m₂ * p.chemResidual X t ≤ σ₃ / 4 := by
        have h1 : -p.m₂ * p.chemResidual X t ≤ p.m₂ * |p.chemResidual X t| := by
          nlinarith [(abs_le.mp (le_rfl : |p.chemResidual X t| ≤ |p.chemResidual X t|)).1,
            hp.m₂_nonneg]
        have h2 : p.m₂ * |p.chemResidual X t| ≤ p.m₂ * ((σ₃ / 4) / (p.m₂ + 1)) :=
          mul_le_mul_of_nonneg_left hs_abs hp.m₂_nonneg
        have hpos : 0 < p.m₂ + 1 := by have := hp.m₂_nonneg; positivity
        have h3 : p.m₂ * ((σ₃ / 4) / (p.m₂ + 1)) ≤ σ₃ / 4 := by
          rw [mul_div_assoc', div_le_iff₀ hpos]
          nlinarith [hp.m₂_nonneg]
        linarith
      have hsrc_le :
          Real.exp (p.m₂ * p.sGauge t) * p.lmb * susceptiblePest (X t) * biopesticide (X t) ≤
            (σ₃ / 2) * (η / 2) := by
        have hdist := hTsrc t (ht.le.trans' ((le_max_right _ _).trans (le_max_right _ _)))
        rw [Real.dist_eq, sub_zero] at hdist
        exact (le_abs_self _).trans hdist.le
      have hz_nn : 0 ≤ zTilde t :=
        mul_nonneg (Real.exp_pos _).le (hX.infectedPest_nonneg hp hX₀ ht_pos)
      have hrate : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * (p.sᵢ / (p.μ * p.τ₂)) +
          p.c₂ * p.φ * p.α * (crop (X t) - p.k) - p.m₂ * p.chemResidual X t ≤ -(σ₃ / 2) := by
        have hmul : p.m₂ * (p.sᵢ / (p.μ * p.τ₂)) = p.m₂ * p.sᵢ / (p.μ * p.τ₂) := by ring
        rw [hmul]; dsimp only [σ₃]; linarith
      have hprod : (p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * (p.sᵢ / (p.μ * p.τ₂)) +
          p.c₂ * p.φ * p.α * (crop (X t) - p.k) - p.m₂ * p.chemResidual X t) * zTilde t ≤
          -(σ₃ / 2) * zTilde t :=
        mul_le_mul_of_nonneg_right hrate hz_nn
      have hrew : (σ₃ / 2) * Real.exp ((σ₃ / 2) * t) * (zTilde t - η / 2) +
          Real.exp ((σ₃ / 2) * t) *
            ((p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * (p.sᵢ / (p.μ * p.τ₂)) +
                p.c₂ * p.φ * p.α * (crop (X t) - p.k) - p.m₂ * p.chemResidual X t) * zTilde t +
              Real.exp (p.m₂ * p.sGauge t) * p.lmb * susceptiblePest (X t) *
                biopesticide (X t)) =
          Real.exp ((σ₃ / 2) * t) *
            (((p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) - p.m₂ * (p.sᵢ / (p.μ * p.τ₂)) +
                  p.c₂ * p.φ * p.α * (crop (X t) - p.k) - p.m₂ * p.chemResidual X t) * zTilde t +
                (σ₃ / 2) * zTilde t) +
              (Real.exp (p.m₂ * p.sGauge t) * p.lmb * susceptiblePest (X t) *
                  biopesticide (X t) - (σ₃ / 2) * (η / 2))) := by
        ring
      rw [hrew]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hdec : Tendsto (fun t : ℝ ↦ max 0 (zTilde T - η / 2) * Real.exp (-(σ₃ / 2) * (t - T)))
        atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(σ₃ / 2) * (t - T))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop_of_neg
            (by linarith))
      simpa [mul_zero] using tendsto_const_nhds.mul hexp0
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((tendsto_order.mp hdec).2 (η / 2) (half_pos hη))
    refine ⟨max T T₁, fun t ht ↦ ?_⟩
    have htT : T ≤ t := (le_max_left _ _).trans ht
    have htT₁ : T₁ ≤ t := (le_max_right _ _).trans ht
    have hstep := mul_le_mul_of_nonneg_right (hf_anti le_rfl htT htT)
      (Real.exp_pos (-(σ₃ / 2) * t)).le
    have hstep' : zTilde t - η / 2 ≤ (zTilde T - η / 2) * Real.exp (-(σ₃ / 2) * (t - T)) := by
      calc zTilde t - η / 2
        _ = (Real.exp ((σ₃ / 2) * t) * (zTilde t - η / 2)) * Real.exp (-(σ₃ / 2) * t) := by
            rw [mul_comm (Real.exp ((σ₃ / 2) * t)) _, mul_assoc, ← Real.exp_add,
              show (σ₃ / 2) * t + -(σ₃ / 2) * t = 0 by ring, Real.exp_zero, mul_one]
        _ ≤ (Real.exp ((σ₃ / 2) * T) * (zTilde T - η / 2)) * Real.exp (-(σ₃ / 2) * t) := hstep
        _ = (zTilde T - η / 2) * Real.exp (-(σ₃ / 2) * (t - T)) := by
            rw [mul_comm (Real.exp ((σ₃ / 2) * T)) _, mul_assoc, ← Real.exp_add]
            congr 2; ring
    have hmax : (zTilde T - η / 2) * Real.exp (-(σ₃ / 2) * (t - T)) ≤
        max 0 (zTilde T - η / 2) * Real.exp (-(σ₃ / 2) * (t - T)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    have hz_nn : 0 ≤ zTilde t :=
      mul_nonneg (Real.exp_pos _).le (hX.infectedPest_nonneg hp hX₀ (hT_pos.trans_le htT))
    have hsmall : max 0 (zTilde T - η / 2) * Real.exp (-(σ₃ / 2) * (t - T)) < η / 2 := hT₁ t htT₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hz_nn]
    have hz_lt_η : zTilde t < η := by linarith
    exact hz_lt_η.trans (by dsimp only [η]; linarith)
  have hbound_inv : ∀ t > 0,
      infectedPest (X t) ≤ Real.exp (p.m₂ * (p.sᵢ / p.μ)) * zTilde t := by
    intro t ht
    have hsg := (abs_le.mp (p.abs_sGauge_le hp ht.le)).1
    have hexp_le : Real.exp (-p.m₂ * p.sGauge t) ≤ Real.exp (p.m₂ * (p.sᵢ / p.μ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hp.m₂_nonneg]
    have hexp_eq : Real.exp (-p.m₂ * p.sGauge t) * zTilde t = infectedPest (X t) := by
      dsimp only [zTilde]
      rw [← mul_assoc, ← Real.exp_add, show -p.m₂ * p.sGauge t + p.m₂ * p.sGauge t = 0 by ring,
        Real.exp_zero, one_mul]
    rw [← hexp_eq]
    exact mul_le_mul_of_nonneg_right hexp_le
      (mul_nonneg (Real.exp_pos _).le (hX.infectedPest_nonneg hp hX₀ ht))
  have hupper : Tendsto (fun t ↦ Real.exp (p.m₂ * (p.sᵢ / p.μ)) * zTilde t) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul hzTilde_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht using hX.infectedPest_nonneg hp hX₀ ht
  · filter_upwards [eventually_gt_atTop 0] with t ht using hbound_inv t ht

private theorem tendsto_crop_atTop_of_pests_zero {p : IPMParams}
    (hp : p.HasStandingAssumptions) {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    (hx₀ : 0 < crop X₀) {X : ℝ → State} (hX : p.IsSolutionFrom X₀ X)
    (hy_lim : Tendsto (susceptiblePest ∘ X) atTop (𝓝 0))
    (hz_lim : Tendsto (infectedPest ∘ X) atTop (𝓝 0)) :
    Tendsto (crop ∘ X) atTop (𝓝 p.k) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T_hi, hT_hi_pos, hT_hi⟩ := hX.eventually_crop_le_add_pos hp hX₀ (half_pos hε)
  let δ_star : ℝ := min (p.k / 2) (ε / 2)
  have hδ_star : 0 < δ_star := lt_min (half_pos hp.k_pos) (half_pos hε)
  have hkq : p.k - δ_star < p.k := sub_lt_self p.k hδ_star
  have hkq_pos : 0 < p.k - δ_star := by
    have : δ_star ≤ p.k / 2 := min_le_left _ _
    linarith [hp.k_pos]
  let η : ℝ := p.r * δ_star / (2 * p.k)
  have hη_pos : 0 < η := div_pos (mul_pos hp.r_pos hδ_star) (mul_pos two_pos hp.k_pos)
  have hη_lt_r : η < p.r := by
    have h1 : δ_star ≤ p.k / 2 := min_le_left _ _
    dsimp only [η]
    calc p.r * δ_star / (2 * p.k)
      _ ≤ p.r * (p.k / 2) / (2 * p.k) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hp.r_nonneg)
            (mul_pos two_pos hp.k_pos).le
      _ = p.r / 4 := by field_simp [hp.k_ne_zero]; ring
      _ < p.r := by linarith [hp.r_pos]
  have hpert_lim : Tendsto (fun t ↦ p.α * susceptiblePest (X t) + p.φ * p.α * infectedPest (X t))
      atTop (𝓝 0) := by
    simpa [mul_zero, add_zero] using (tendsto_const_nhds.mul hy_lim).add
      (tendsto_const_nhds.mul hz_lim)
  obtain ⟨Tp, hTp⟩ := Metric.tendsto_atTop.mp hpert_lim η hη_pos
  let T : ℝ := max T_hi Tp
  have hT_pos : 0 < T := hT_hi_pos.trans_le (le_max_left _ _)
  let q : ℝ → ℝ := fun t ↦ (crop (X t))⁻¹
  have hq_cont : ContinuousOn q (Ici T) := by
    intro t ht
    have ht_pos : 0 < t := hT_pos.trans_le ht
    exact ((hX.continuousAt_crop ht_pos).inv₀
      (hX.crop_pos_of_pos hx₀ ht_pos).ne').continuousWithinAt
  let rate : ℝ := p.r - η
  have hrate_pos : 0 < rate := sub_pos.mpr hη_lt_r
  let qLim : ℝ := (p.r / p.k) / rate
  have hqLim_lt : qLim < 1 / (p.k - δ_star) := by
    dsimp only [qLim, rate, η]
    rw [div_div, div_lt_div_iff₀ (mul_pos hp.k_pos hrate_pos) hkq_pos]
    have h1 : p.k * (p.r - p.r * δ_star / (2 * p.k)) - p.r * (p.k - δ_star) =
        p.r * δ_star / 2 := by field_simp [hp.k_ne_zero]; ring
    have h2 : 0 < p.r * δ_star / 2 := by have := hp.r_pos; positivity
    linarith
  let f : ℝ → ℝ := fun r ↦ Real.exp (rate * r) * (q r - qLim)
  have hf_cont : ContinuousOn f (Ici T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hq_cont.sub continuousOn_const)
  have hf_anti : AntitoneOn f (Ici T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici T) hf_cont ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := hT_pos.trans ht
      have hx_d := hX.hasDerivAt_crop ht_pos
      have hq_d : HasDerivAt q
          (-(crop (p.ipmDrift (X t))) / crop (X t) ^ 2) t :=
        hx_d.inv (hX.crop_pos_of_pos hx₀ ht_pos).ne'
      have he_d : HasDerivAt (fun r : ℝ ↦ Real.exp (rate * r))
          (rate * Real.exp (rate * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul rate).exp
      exact (he_d.mul (hq_d.sub_const qLim)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := hT_pos.trans ht
      have hx_pos := hX.crop_pos_of_pos hx₀ ht_pos
      have hx_d := hX.hasDerivAt_crop ht_pos
      have hq_d : HasDerivAt q
          (-(crop (p.ipmDrift (X t))) / crop (X t) ^ 2) t :=
        hx_d.inv hx_pos.ne'
      have he_d : HasDerivAt (fun r : ℝ ↦ Real.exp (rate * r))
          (rate * Real.exp (rate * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul rate).exp
      have hf_d : HasDerivAt f
          (rate * Real.exp (rate * t) * (q t - qLim) +
            Real.exp (rate * t) * (-(crop (p.ipmDrift (X t))) / crop (X t) ^ 2)) t :=
        he_d.mul (hq_d.sub_const qLim)
      rw [hf_d.deriv]
      have hq_rew : -(crop (p.ipmDrift (X t))) / crop (X t) ^ 2 =
          -(p.r - (p.α * susceptiblePest (X t) + p.φ * p.α * infectedPest (X t))) * q t +
            p.r / p.k := by
        rw [crop_ipmDrift]; dsimp only [q]; field_simp [hx_pos.ne', hp.k_ne_zero]; ring
      have hpert_le : p.α * susceptiblePest (X t) + p.φ * p.α * infectedPest (X t) ≤ η := by
        have htTp : Tp ≤ t := (le_max_right _ _).trans ht.le
        have hdist := hTp t htTp
        rw [Real.dist_eq, sub_zero] at hdist
        exact (le_abs_self _).trans hdist.le
      have hq_nn : 0 ≤ q t := inv_nonneg.mpr hx_pos.le
      have hq_deriv_le : -(crop (p.ipmDrift (X t))) / crop (X t) ^ 2 ≤
          -rate * q t + p.r / p.k := by
        rw [hq_rew]; dsimp only [rate]; nlinarith
      have hrhs_eq : rate * Real.exp (rate * t) * (q t - qLim) +
          Real.exp (rate * t) * (-(crop (p.ipmDrift (X t))) / crop (X t) ^ 2) =
          Real.exp (rate * t) *
            (-(crop (p.ipmDrift (X t))) / crop (X t) ^ 2 - (-rate * q t + p.r / p.k)) := by
        dsimp only [qLim]; field_simp [hrate_pos.ne']; ring
      rw [hrhs_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hdec : Tendsto (fun t : ℝ ↦ (q T - qLim) * Real.exp (-rate * (t - T))) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-rate * (t - T))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop_of_neg
          (neg_neg_of_pos hrate_pos))
    simpa [mul_zero] using tendsto_const_nhds.mul hexp0
  obtain ⟨T_lo, hT_lo⟩ := eventually_atTop.mp
    ((tendsto_order.mp hdec).2 (1 / (p.k - δ_star) - qLim) (sub_pos.mpr hqLim_lt))
  refine ⟨max T T_lo, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have htT_hi : T_hi ≤ t := (le_max_left _ _).trans htT
  have htT_lo : T_lo ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := hT_pos.trans_le htT
  have hhi : crop (X t) ≤ p.k + ε / 2 := hT_hi t htT_hi
  have hstep := mul_le_mul_of_nonneg_right (hf_anti le_rfl htT htT) (Real.exp_pos (-rate * t)).le
  have hstep' : q t - qLim ≤ (q T - qLim) * Real.exp (-rate * (t - T)) := by
    calc q t - qLim
      _ = (Real.exp (rate * t) * (q t - qLim)) * Real.exp (-rate * t) := by
          rw [mul_comm (Real.exp (rate * t)) _, mul_assoc, ← Real.exp_add,
            show rate * t + -rate * t = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ (Real.exp (rate * T) * (q T - qLim)) * Real.exp (-rate * t) := hstep
      _ = (q T - qLim) * Real.exp (-rate * (t - T)) := by
          rw [mul_comm (Real.exp (rate * T)) _, mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hq_lt : q t < 1 / (p.k - δ_star) := by linarith [hT_lo t htT_lo]
  have hcrop_gt : p.k - δ_star < crop (X t) := by
    dsimp only [q] at hq_lt
    rw [← one_div] at hq_lt
    exact (one_div_lt_one_div (hX.crop_pos_of_pos hx₀ ht_pos) hkq_pos).mp hq_lt
  have hδ_le : δ_star ≤ ε / 2 := min_le_right _ _
  rw [Real.dist_eq, abs_lt]
  exact ⟨by dsimp only [Function.comp_apply]; linarith,
    by dsimp only [Function.comp_apply]; linarith⟩

/-- Unified time-averaged global attraction theorem valid for arbitrary impulse periods
`τ₁, τ₂ > 0`: every trajectory starting in `ODE.nonnegOrthant (Fin 5)` with `0 < crop X₀`
converges to `pestFreeOrbit` as `t → ∞`. -/
theorem tendsto_sub_pestFreeOrbit_of_avg {p : IPMParams} (hp : p.HasStandingAssumptions)
    (h₂ : p.c₁ * p.α * p.k - p.d < p.lmb * p.vᵢ / (p.γ * p.τ₁) + p.m₁ * p.sᵢ / (p.μ * p.τ₂))
    (h₃ : p.c₂ * p.φ * p.k * p.α - (p.d + p.δ) < p.m₂ * p.sᵢ / (p.μ * p.τ₂))
    {X₀ : State} (hX₀ : X₀ ∈ ODE.nonnegOrthant (Fin 5)) (hx₀ : 0 < crop X₀) {X : ℝ → State}
    (hX : p.IsSolutionFrom X₀ X) :
    Tendsto (fun t ↦ X t - p.pestFreeOrbit t) atTop (𝓝 0) := by
  have hy_lim := tendsto_susceptiblePest_atTop_of_avg hp hX₀ hX h₂
  have hz_lim := tendsto_infectedPest_atTop_of_avg hp hX₀ hX hy_lim h₃
  have hv_lim := hX.tendsto_bioResidual_atTop_of_tendsto_infectedPest_zero hp hz_lim
  have hs_lim := hX.tendsto_chemResidual_atTop hp
  have hx_lim := tendsto_crop_atTop_of_pests_zero hp hX₀ hx₀ hX hy_lim hz_lim
  exact p.tendsto_sub_pestFreeOrbit_iff.mpr ⟨hx_lim, hy_lim, hz_lim, hv_lim, hs_lim⟩

end IPMParams

end Papers.arxiv_2304_13548
