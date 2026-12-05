module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Erb, "Bounds on Mixing Time for
   Time-Inhomogeneous Markov Chains", arXiv:2309.14790, https://arxiv.org/abs/2309.14790v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14790.EvolvingSetsGrowth

import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Evolving Sets: Mixing Time Upper Bounds and Non-Vacuity Witness

This module formalizes the evolving-set mixing-time upper bounds from Section 3.1–3.2 of Raphael
Erb, *"Bounds on Mixing Time for Time-Inhomogeneous Markov Chains"* (`arXiv:2309.14790v1`,
`markovMixingBounds.tex`, lines 282–295 and 407–538) under standard
Lean axioms:

1. **Complementary cut process and contraction recursion**: `hashSet` ($S_t^\#$),
   `step_factor_nonneg`, and the recursive expectation bound for $\sqrt{\pi_t(S_t^\#)}$ combined
   with optional stopping at the absorption time into $\{\emptyset, V\}$.
2. **Product mixing bound**: `upperBoundMixingTheorem`, showing that if
   $\frac{1}{\sqrt{\pi_t^{\mathrm{min}} \pi_0^{\mathrm{min}}}} \prod_{s=1}^t
   \left(1 - \frac{1}{2}\left(\frac{1}{2}\frac{g_s}{1 - g_s/2}\Phi_s^*\right)^2\right) \le
   2\varepsilon$, then $d(0, t) \le \varepsilon$.
3. **Logarithmic mixing bound**: `MainThCor`, proving that
   $t \ge \frac{2}{\Theta_t}\left(\log\left(\frac{1}{2\sqrt{\pi_0^{\mathrm{min}}
   \pi_t^{\mathrm{min}}}}\right) + \log(\varepsilon^{-1})\right)$ implies $d(0, t) \le \varepsilon$.
4. **Non-vacuity witness**: `exists_inhomogEvolvingSets_witness`, constructing a genuinely
   time-inhomogeneous lazy two-state chain satisfying all hypotheses and conclusions of both
   `upperBoundMixingTheorem` and `MainThCor`.

## Source correspondence

* `markovMixingBounds.tex`:
  * Section 3.2, Eq. (3.24): `hashSet`.
  * Section 3.1–3.2, Theorem 3.2: `step_factor_nonneg`, `upperBoundMixingTheorem`.
  * Section 3.2, Corollary 3.6: `MainThCor`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_14790

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Topology

/-! ### 1. Complementary Cut Process and Recursive Contraction -/

section MixingBounds

variable {V : Type*}

/-- Complementary cut set $S^\#$ used in the evolving-set coupling:
$S^\# = S$ if $\pi_t(S) \le 1/2$, and $S^\# = S^c$ if $\pi_t(S) > 1/2$. -/
noncomputable def hashSet [Fintype V] [DecidableEq V] (π : ℤ → V → ℝ)
    (t : ℤ) (S : Finset V) : Finset V :=
  if ∑ z ∈ S, π t z ≤ (1 / 2 : ℝ) then S else Sᶜ

/-- Definitional unfolding of `hashSet`. -/
theorem hashSet_def [Fintype V] [DecidableEq V] (π : ℤ → V → ℝ)
    (t : ℤ) (S : Finset V) :
    hashSet π t S = if ∑ z ∈ S, π t z ≤ (1 / 2 : ℝ) then S else Sᶜ := by rfl

private lemma sum_hashSet_le [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} (π : ℤ → V → ℝ) (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (t : ℤ) (S : Finset V) :
    ∑ z ∈ hashSet π t S, π t z ≤ ∑ z ∈ S, π t z ∧
      ∑ z ∈ hashSet π t S, π t z ≤ ∑ z ∈ Sᶜ, π t z := by
  have hcomp : ∑ z ∈ S, π t z + ∑ z ∈ Sᶜ, π t z = 1 := by
    rw [Finset.sum_add_sum_compl S (π t), (hπ t).1.sum_eq_one]
  rw [hashSet_def]; split_ifs <;> exact ⟨by linarith, by linarith⟩

private lemma integral_sqrt_compl_step [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    {t : ℤ} (ht : 1 ≤ t) (T : Finset V) :
    ∫ u : ℝ, Real.sqrt (∑ z ∈ (evolvingSetStep P π (t - 1) T u)ᶜ, π t z) ∂unitUniform =
      ∫ u : ℝ, Real.sqrt (∑ z ∈ evolvingSetStep P π (t - 1) Tᶜ u, π t z) ∂unitUniform := by
  have ht_eq : (t - 1) + 1 = t := by omega
  let f : ℝ → ℝ := fun u ↦ Real.sqrt (∑ z ∈ evolvingSetStep P π (t - 1) Tᶜ u, π t z)
  have hf_meas : Measurable f :=
    (show f = fun u ↦ Real.sqrt (stepMass P π (t - 1) Tᶜ u) by
      ext u; simp [f, stepMass_def, ht_eq]) ▸ (measurable_stepMass P π (t - 1) Tᶜ).sqrt
  change ∫ u : ℝ, Real.sqrt (∑ z ∈ (evolvingSetStep P π (t - 1) T u)ᶜ, π t z) ∂unitUniform =
    ∫ u : ℝ, f u ∂unitUniform
  have hmap := integral_map (μ := unitUniform)
    measurePreserving_one_sub_unitUniform.measurable.aemeasurable hf_meas.aestronglyMeasurable
  rw [measurePreserving_one_sub_unitUniform.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae ?_
  have hfinite :
      {u : ℝ | ∃ y : V, 1 - u = stationaryFlowPt P π (t - 1) Tᶜ y / π t y}.Finite :=
    (Finset.univ.finite_toSet.image
      (fun y : V ↦ 1 - stationaryFlowPt P π (t - 1) Tᶜ y / π t y)).subset
      fun u ⟨y, hy⟩ ↦ ⟨y, Finset.mem_univ y, by linarith⟩
  have hset :
      {a : ℝ | ¬∀ y : V, 1 - a ≠ stationaryFlowPt P π (t - 1) Tᶜ y / π t y} =
        {u : ℝ | ∃ y : V, 1 - u = stationaryFlowPt P π (t - 1) Tᶜ y / π t y} := by
    ext u; push Not; rfl
  have hae_ne : ∀ᵐ u ∂unitUniform,
      ∀ y : V, 1 - u ≠ stationaryFlowPt P π (t - 1) Tᶜ y / π t y := by
    rw [ae_iff, hset, unitUniform_def]
    exact le_antisymm
      ((Measure.restrict_apply_le _ _).trans_eq (hfinite.measure_zero volume)) bot_le
  filter_upwards [hae_ne] with u hu
  dsimp only [f]; congr 1
  refine Finset.sum_congr (by
    ext y
    have hpy : 0 < π t y := pi_pos_of_pi_zero_pos hP hlazy hπ hpi0 (by omega : 0 ≤ t) y
    have hsum_pi :
        stationaryFlowPt P π (t - 1) T y + stationaryFlowPt P π (t - 1) Tᶜ y = π t y := by
      have h1 := stationaryFlowPt_add_compl P π (t - 1) T y
      have h2 : stationaryFlowPt P π (t - 1) Finset.univ y = π t y := by
        simpa [ht_eq] using stationaryFlowPt_univ_left hπ (t - 1) y
      linarith
    have hdiv :
        stationaryFlowPt P π (t - 1) T y / π t y +
          stationaryFlowPt P π (t - 1) Tᶜ y / π t y = 1 := by
      rw [← add_div, hsum_pi, div_self hpy.ne']
    rw [Finset.mem_compl, mem_evolvingSetStep_iff, mem_evolvingSetStep_iff, ht_eq, not_le]
    exact ⟨fun h ↦ by linarith,
      fun h ↦ lt_of_le_of_ne (by linarith) fun heq ↦ hu y (by linarith)⟩) fun _ _ ↦ rfl

private noncomputable def hashStepMass [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t : ℤ) (T : Finset V) (u : ℝ) : ℝ :=
  ∑ z ∈ hashSet π t (evolvingSetStep P π (t - 1) T u), π t z

private lemma measurable_hashStepMass [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t : ℤ) (T : Finset V) :
    Measurable (hashStepMass P π t T) := by
  have ht_eq : (t - 1) + 1 = t := sub_add_cancel t 1
  have heq : hashStepMass P π t T =
      fun u ↦ if stepMass P π (t - 1) T u ≤ (1 / 2 : ℝ) then
        stepMass P π (t - 1) T u else (∑ z : V, π t z) - stepMass P π (t - 1) T u := by
    ext u
    simp only [hashStepMass, hashSet_def, stepMass_def, ht_eq]
    split_ifs
    · rfl
    · linarith [Finset.sum_add_sum_compl (evolvingSetStep P π (t - 1) T u) (π t)]
  rw [heq]
  exact Measurable.ite ((measurable_stepMass P π (t - 1) T) measurableSet_Iic)
    (measurable_stepMass P π (t - 1) T) (measurable_const.sub (measurable_stepMass P π (t - 1) T))

private lemma integrable_sqrt_hashStepMass [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} {π : ℤ → V → ℝ}
    (hπ : ∀ u, HasRankOneLimitAt P u (π u)) (t : ℤ) (T : Finset V) :
    Integrable (fun u : ℝ ↦ Real.sqrt (hashStepMass P π t T u)) unitUniform :=
  integrable_sqrt_sum_le (μ := unitUniform) (measurable_hashStepMass P π t T) 1
    fun _ ↦ (Finset.sum_le_univ_sum_of_nonneg fun z ↦ (hπ t).1.nonneg z).trans_eq
      (hπ t).1.sum_eq_one

private lemma integral_sqrt_step_le_of_sum_le_half [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    {t : ℤ} (ht : 1 ≤ t) {S : Finset V} (hS : S.Nonempty)
    (hpi : ∑ z ∈ S, π (t - 1) z ≤ (1 / 2 : ℝ)) :
    ∫ u : ℝ, Real.sqrt (∑ z ∈ evolvingSetStep P π (t - 1) S u, π t z) ∂unitUniform ≤
      (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π t /
        (1 - (1 / 2 : ℝ) * rateOfChange P π t)) * bottleneckRatio P π t) ^ 2) *
        Real.sqrt (∑ z ∈ S, π (t - 1) z) := by
  set m : ℝ := ∑ z ∈ S, π (t - 1) z
  have hm_pos : 0 < m :=
    lt_of_lt_of_le (piMin_pos hP hlazy hπ hpi0 (by omega : 0 ≤ t - 1))
      (piMin_le_sum hπ (t - 1) hS)
  have ht_eq : (t - 1) + 1 = t := by omega
  have hpsi_eq :
      1 - evoPsi P π t S =
        (∫ u : ℝ, Real.sqrt (∑ z ∈ evolvingSetStep P π (t - 1) S u, π t z) ∂unitUniform) /
          Real.sqrt m := by
    rw [evoPsi_def, sub_sub_cancel]
    let g : ℝ → ℝ := fun u ↦ Real.sqrt (stepMass P π (t - 1) S u / m)
    have hg_meas : Measurable g := ((measurable_stepMass P π (t - 1) S).div_const m).sqrt
    have hcomp :
        (fun ω : ℕ → ℝ ↦ Real.sqrt ((∑ z ∈ evolvingSetProcess P π (t - 1) S ω 1, π t z) / m)) =
          fun ω ↦ g (ω 1) := by ext ω; simp [g, stepMass_def, evolvingSetProcess_succ, ht_eq]
    rw [hcomp, integral_comp_eval_evoMeasure 1 hg_meas]
    have hg_eq : g = fun u ↦ Real.sqrt (∑ z ∈ evolvingSetStep P π (t - 1) S u, π t z) /
        Real.sqrt m := by
      ext u; simp only [g, stepMass_def, ht_eq]
      exact Real.sqrt_div (Finset.sum_nonneg fun z _ ↦ (hπ t).1.nonneg z) m
    rw [hg_eq, integral_div]
  have hlem34 := psiestimate hP hlazy hπ hpi0 ht hS
  have hg_le := rateOfChange_le_one P hπ t
  have hdenom_pos : 0 < 1 - (1 / 2 : ℝ) * rateOfChange P π t := by linarith
  set coeff : ℝ := (1 / 2 : ℝ) * (rateOfChange P π t / (1 - (1 / 2 : ℝ) * rateOfChange P π t))
  have hcoeff_nonneg : 0 ≤ coeff := (stepCoeff_bounds hP hlazy hπ hpi0 ht).1
  have hbot_sq := pow_le_pow_left₀
    (mul_nonneg hcoeff_nonneg (bottleneckRatio_nonneg hP hπ t))
    (mul_le_mul_of_nonneg_left (bottleneckRatio_le_of_mem P π t hS hpi) hcoeff_nonneg) 2
  have halg :
      (1 / 8 : ℝ) * (rateOfChange P π t ^ 2 / (1 - (1 / 2 : ℝ) * rateOfChange P π t) ^ 2) *
        (evoPhi P π t S) ^ 2 = (coeff * evoPhi P π t S) ^ 2 / 2 := by
    dsimp [coeff]; field_simp [hdenom_pos.ne']; ring
  have h1mpsi :
      1 - evoPsi P π t S ≤
        1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π t /
          (1 - (1 / 2 : ℝ) * rateOfChange P π t)) * bottleneckRatio P π t) ^ 2 := by
    dsimp [coeff] at hbot_sq halg ⊢; linarith
  rwa [hpsi_eq, div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)] at h1mpsi

private lemma integral_sqrt_hashSet_step_le [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    {t : ℤ} (ht : 1 ≤ t) (T : Finset V) :
    ∫ u : ℝ, Real.sqrt (hashStepMass P π t T u) ∂unitUniform ≤
      (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π t /
        (1 - (1 / 2 : ℝ) * rateOfChange P π t)) * bottleneckRatio P π t) ^ 2) *
        Real.sqrt (∑ z ∈ hashSet π (t - 1) T, π (t - 1) z) := by
  have ht_eq : (t - 1) + 1 = t := by omega
  by_cases hT_empty : T = ∅
  · subst hT_empty
    have hae_zero :
        (fun u : ℝ ↦ Real.sqrt (hashStepMass P π t ∅ u)) =ᵐ[unitUniform] fun _ ↦ 0 := by
      filter_upwards [ae_mem_Ioc_unitUniform] with u hu
      have hstep_empty : evolvingSetStep P π (t - 1) ∅ u = ∅ := by
        ext y; simp only [mem_evolvingSetStep_iff, stationaryFlowPt_apply, Finset.sum_empty,
          zero_div, Finset.notMem_empty, iff_false, not_le]; exact hu.1
      rw [hashStepMass, hstep_empty, hashSet_def, ite_eq_left (by norm_num),
        Finset.sum_empty, Real.sqrt_zero]
    rw [integral_congr_ae hae_zero, integral_zero,
      show hashSet π (t - 1) ∅ = ∅ by rw [hashSet_def, ite_eq_left (by norm_num)],
      Finset.sum_empty, Real.sqrt_zero, mul_zero]
  · by_cases hT_univ : T = Finset.univ
    · subst hT_univ
      have hae_zero :
          (fun u : ℝ ↦ Real.sqrt (hashStepMass P π t Finset.univ u)) =ᵐ[unitUniform]
            fun _ ↦ 0 := by
        filter_upwards [ae_mem_Ioc_unitUniform] with u hu
        have hstep_univ : evolvingSetStep P π (t - 1) Finset.univ u = Finset.univ := by
          ext y
          have hpy : 0 < π t y := pi_pos_of_pi_zero_pos hP hlazy hπ hpi0 (by omega : 0 ≤ t) y
          simp only [mem_evolvingSetStep_iff, Finset.mem_univ, iff_true]
          rw [ht_eq, stationaryFlowPt_univ_left hπ (t - 1) y, ht_eq, div_self hpy.ne']
          exact hu.2
        rw [hashStepMass, hstep_univ, hashSet_def,
          ite_eq_right (by rw [(hπ t).1.sum_eq_one]; norm_num),
          Finset.compl_univ, Finset.sum_empty, Real.sqrt_zero]
      rw [integral_congr_ae hae_zero, integral_zero,
        show hashSet π (t - 1) Finset.univ = ∅ by
          rw [hashSet_def, ite_eq_right (by rw [(hπ (t - 1)).1.sum_eq_one]; norm_num),
            Finset.compl_univ],
        Finset.sum_empty, Real.sqrt_zero, mul_zero]
    · have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT_empty
      have hTc_ne : Tᶜ.Nonempty := by
        refine Finset.nonempty_iff_ne_empty.mpr fun h ↦ hT_univ ?_
        ext v; simp only [Finset.mem_univ, iff_true]
        by_contra hv; have hvc : v ∈ Tᶜ := Finset.mem_compl.mpr hv; rw [h] at hvc
        exact Finset.notMem_empty v hvc
      by_cases hT_le : ∑ z ∈ T, π (t - 1) z ≤ (1 / 2 : ℝ)
      · rw [hashSet_def, ite_eq_left hT_le]
        have hint2 := integrable_sqrt_sum_le (μ := unitUniform)
          (measurable_stepMass P π (t - 1) T) 1 fun u ↦ by
            rw [stepMass_def, ht_eq]
            exact (Finset.sum_le_univ_sum_of_nonneg fun z ↦ (hπ t).1.nonneg z).trans_eq
              (hπ t).1.sum_eq_one
        calc ∫ u : ℝ, Real.sqrt (hashStepMass P π t T u) ∂unitUniform
            ≤ ∫ u : ℝ, Real.sqrt (stepMass P π (t - 1) T u) ∂unitUniform :=
              integral_mono (integrable_sqrt_hashStepMass hπ t T) hint2 fun u ↦ by
                rw [hashStepMass, stepMass_def, ht_eq]
                exact Real.sqrt_le_sqrt
                  (sum_hashSet_le (P := P) π hπ t (evolvingSetStep P π (t - 1) T u)).1
          _ ≤ _ := by
              simpa [stepMass_def, ht_eq] using
                integral_sqrt_step_le_of_sum_le_half hP hlazy hπ hpi0 ht hT_ne hT_le
      · have hTc_le : ∑ z ∈ Tᶜ, π (t - 1) z ≤ (1 / 2 : ℝ) := by
          have hcomp : ∑ z ∈ T, π (t - 1) z + ∑ z ∈ Tᶜ, π (t - 1) z = 1 := by
            rw [Finset.sum_add_sum_compl T (π (t - 1)), (hπ (t - 1)).1.sum_eq_one]
          linarith
        rw [hashSet_def, ite_eq_right hT_le]
        let complMass : ℝ → ℝ := fun u ↦ (∑ z : V, π t z) - stepMass P π (t - 1) T u
        have hcompl_eq : ∀ u : ℝ,
            complMass u = ∑ z ∈ (evolvingSetStep P π (t - 1) T u)ᶜ, π t z := fun u ↦ by
          dsimp [complMass]; rw [stepMass_def, ht_eq]
          linarith [Finset.sum_add_sum_compl (evolvingSetStep P π (t - 1) T u) (π t)]
        have hm_compl : Measurable complMass :=
          measurable_const.sub (measurable_stepMass P π (t - 1) T)
        have hint2 := integrable_sqrt_sum_le (μ := unitUniform) hm_compl 1 fun u ↦ by
          rw [hcompl_eq u]
          exact (Finset.sum_le_univ_sum_of_nonneg fun z ↦ (hπ t).1.nonneg z).trans_eq
            (hπ t).1.sum_eq_one
        calc ∫ u : ℝ, Real.sqrt (hashStepMass P π t T u) ∂unitUniform
            ≤ ∫ u : ℝ, Real.sqrt (complMass u) ∂unitUniform :=
              integral_mono (integrable_sqrt_hashStepMass hπ t T) hint2 fun u ↦ by
                rw [hashStepMass, hcompl_eq u]
                exact Real.sqrt_le_sqrt
                  (sum_hashSet_le (P := P) π hπ t (evolvingSetStep P π (t - 1) T u)).2
          _ = ∫ u : ℝ, Real.sqrt (∑ z ∈ (evolvingSetStep P π (t - 1) T u)ᶜ, π t z)
                ∂unitUniform := by simp_rw [hcompl_eq]
          _ = ∫ u : ℝ, Real.sqrt (∑ z ∈ evolvingSetStep P π (t - 1) Tᶜ u, π t z)
                ∂unitUniform := integral_sqrt_compl_step hP hlazy hπ hpi0 ht T
          _ ≤ _ := integral_sqrt_step_le_of_sum_le_half hP hlazy hπ hpi0 ht hTc_ne hTc_le

/-- Nonnegativity of each per-step contraction factor
$1 - \frac{1}{2}\left(\frac{1}{2}\frac{g_s}{1 - \frac{1}{2}g_s}\Phi_s^*\right)^2 \ge 0$
for $s \ge 1$. -/
lemma step_factor_nonneg [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    {s : ℤ} (hs : 1 ≤ s) :
    0 ≤ 1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
      (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2 := by
  obtain ⟨hcoeff_nonneg, hcoeff_le_one⟩ := stepCoeff_bounds hP hlazy hπ hpi0 hs
  set coeff : ℝ := (1 / 2 : ℝ) * (rateOfChange P π s / (1 - (1 / 2 : ℝ) * rateOfChange P π s))
  by_cases hcard : 2 ≤ Fintype.card V
  · obtain ⟨S₀, hS₀, hpi₀⟩ := exists_nonempty_sum_le_half_of_two_le_card hπ hcard s
    have h1 : coeff * bottleneckRatio P π s ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (bottleneckRatio_le_of_mem P π s hS₀ hpi₀) hcoeff_nonneg).trans
        ((evoPhi_le_evoVarphi hP hlazy hπ hpi0 hs hS₀).trans
          (evoVarphi_le_half hP hlazy hπ hpi0 hs hS₀))
    have hsq := pow_le_pow_left₀
      (mul_nonneg hcoeff_nonneg (bottleneckRatio_nonneg hP hπ s)) h1 2
    change 0 ≤ 1 - (1 / 2 : ℝ) * (coeff * bottleneckRatio P π s) ^ 2
    linarith
  · have hcard1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hunique : ∀ v : V, v = v₀ := fun v ↦
      (Fintype.card_le_one_iff_subsingleton.mp (by omega)).elim v v₀
    have hvalid_empty :
        (Finset.univ.filter fun S : Finset V ↦
          S.Nonempty ∧ ∑ z ∈ S, π (s - 1) z ≤ (1 / 2 : ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S _ ⟨hS, hpi⟩
      have hS_univ : S = Finset.univ := by
        ext v; simp only [Finset.mem_univ, iff_true]
        obtain ⟨w, hw⟩ := hS; rwa [hunique v, ← hunique w]
      rw [hS_univ, (hπ (s - 1)).1.sum_eq_one] at hpi; linarith
    have hbot1 : bottleneckRatio P π s = 1 := by
      rw [bottleneckRatio_def]; dsimp only; rw [hvalid_empty]; simp
    have hsq := pow_le_pow_left₀ hcoeff_nonneg hcoeff_le_one 2
    change 0 ≤ 1 - (1 / 2 : ℝ) * (coeff * bottleneckRatio P π s) ^ 2
    rw [hbot1, mul_one]; linarith

private lemma integral_sqrt_hashSet_le_prod [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    (t : ℕ) (x : V) :
    ∫ ω, Real.sqrt (∑ z ∈ hashSet π t (evolvingSetProcess P π 0 {x} ω t), π t z) ∂evoMeasure ≤
      Real.sqrt (π 0 x) * ∏ s ∈ Finset.Icc 1 t,
        (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
          (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2) := by
  induction t with
  | zero =>
    simp only [CharP.cast_eq_zero, evolvingSetProcess_zero, Finset.Icc_eq_empty_of_lt
      (by decide : 0 < 1), Finset.prod_empty, mul_one]
    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    exact Real.sqrt_le_sqrt (by simpa using (sum_hashSet_le (P := P) π hπ 0 {x}).1)
  | succ k ih =>
    set s_int : ℤ := ((k + 1 : ℕ) : ℤ)
    have hs_ge : (1 : ℤ) ≤ s_int := by omega
    have hs_pred : s_int - 1 = (k : ℤ) := by omega
    set α : ℝ := 1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s_int /
      (1 - (1 / 2 : ℝ) * rateOfChange P π s_int)) * bottleneckRatio P π s_int) ^ 2
    let S : (ℕ → ℝ) → Finset V := fun ω ↦ evolvingSetProcess P π 0 {x} ω k
    let F : Finset V → ℝ → ℝ := fun T u ↦ Real.sqrt (hashStepMass P π s_int T u)
    have hstep_sum :
        ∫ ω, Real.sqrt (∑ z ∈ hashSet π s_int (evolvingSetProcess P π 0 {x} ω (k + 1)), π s_int z)
            ∂evoMeasure =
          ∑ T : Finset V, evoMeasure.real {ω | S ω = T} * ∫ u, F T u ∂unitUniform := by
      have heq :
          (fun ω : ℕ → ℝ ↦
            Real.sqrt (∑ z ∈ hashSet π s_int (evolvingSetProcess P π 0 {x} ω (k + 1)),
              π s_int z)) =
            (Set.univ : Set (ℕ → ℝ)).indicator (fun ω' ↦ F (S ω') (ω' (k + 1))) := by
        ext ω
        simp only [evolvingSetProcess_succ, Set.indicator_univ, S, F, hashStepMass, hs_pred,
          zero_add]
      rw [heq, integral_indicator_comp_evolvingSet P π {x} k MeasurableSet.univ F
        (fun T ↦ (measurable_hashStepMass P π s_int T).sqrt)
        (fun T ↦ integrable_sqrt_hashStepMass hπ s_int T)]
      simp only [Set.univ_inter, S]
    have hstep_le :
        (∑ T : Finset V, evoMeasure.real {ω | S ω = T} * ∫ u, F T u ∂unitUniform) ≤
          α * ∑ T : Finset V, evoMeasure.real {ω | S ω = T} *
            Real.sqrt (∑ z ∈ hashSet π k T, π k z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun T _ ↦ ?_
      have h1 : ∫ u, F T u ∂unitUniform ≤ α * Real.sqrt (∑ z ∈ hashSet π k T, π k z) := by
        rw [← hs_pred]; exact integral_sqrt_hashSet_step_le hP hlazy hπ hpi0 hs_ge T
      calc evoMeasure.real {ω | S ω = T} * ∫ u, F T u ∂unitUniform
          ≤ evoMeasure.real {ω | S ω = T} * (α * Real.sqrt (∑ z ∈ hashSet π k T, π k z)) :=
            mul_le_mul_of_nonneg_left h1 measureReal_nonneg
        _ = α * (evoMeasure.real {ω | S ω = T} * Real.sqrt (∑ z ∈ hashSet π k T, π k z)) := by
            ring
    have hprev_eq :
        (∑ T : Finset V, evoMeasure.real {ω | S ω = T} *
            Real.sqrt (∑ z ∈ hashSet π k T, π k z)) =
          ∫ ω, Real.sqrt (∑ z ∈ hashSet π k (S ω), π k z) ∂evoMeasure := by
      have heq :
          (fun ω : ℕ → ℝ ↦ Real.sqrt (∑ z ∈ hashSet π k (S ω), π k z)) =
            (Set.univ : Set (ℕ → ℝ)).indicator (fun ω' ↦
              (fun T (_ : ℝ) ↦ Real.sqrt (∑ z ∈ hashSet π k T, π k z))
                (S ω') (ω' (k + 1))) := by
        ext ω; simp only [Set.indicator_univ]
      rw [heq, integral_indicator_comp_evolvingSet P π {x} k MeasurableSet.univ
        (fun T (_ : ℝ) ↦ Real.sqrt (∑ z ∈ hashSet π k T, π k z))
        (fun _ ↦ measurable_const) (fun _ ↦ integrable_const _)]
      simp only [Set.univ_inter, S, integral_const, measureReal_def,
        measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hprod_icc :
        (∏ s ∈ Finset.Icc 1 (k + 1),
          (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
            (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2)) =
          α * ∏ s ∈ Finset.Icc 1 k,
            (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
              (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2) := by
      have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.prod_insert (by simp)]
    calc ∫ ω, Real.sqrt (∑ z ∈ hashSet π s_int (evolvingSetProcess P π 0 {x} ω (k + 1)), π s_int z)
          ∂evoMeasure
        = ∑ T : Finset V, evoMeasure.real {ω | S ω = T} * ∫ u, F T u ∂unitUniform := hstep_sum
      _ ≤ α * ∑ T : Finset V, evoMeasure.real {ω | S ω = T} *
            Real.sqrt (∑ z ∈ hashSet π k T, π k z) := hstep_le
      _ = α * ∫ ω, Real.sqrt (∑ z ∈ hashSet π k (S ω), π k z) ∂evoMeasure := by rw [hprev_eq]
      _ ≤ α * (Real.sqrt (π 0 x) * ∏ s ∈ Finset.Icc 1 k,
            (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
              (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2)) :=
          mul_le_mul_of_nonneg_left ih (step_factor_nonneg hP hlazy hπ hpi0 hs_ge)
      _ = Real.sqrt (π 0 x) * ∏ s ∈ Finset.Icc 1 (k + 1),
            (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
              (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2) := by
          rw [hprod_icc]; ring

private lemma evolvingSetProcess_absorb_empty [Fintype V] {P : ℤ → Matrix V V ℝ}
    {π : ℤ → V → ℝ} {t₀ : ℤ} {S₀ : Finset V} {ω : ℕ → ℝ}
    (hω : ∀ m, 1 ≤ m → ω m ∈ Set.Ioc (0 : ℝ) 1) {j k : ℕ} (hjk : j ≤ k)
    (hj : evolvingSetProcess P π t₀ S₀ ω j = ∅) :
    evolvingSetProcess P π t₀ S₀ ω k = ∅ := by
  induction k, hjk using Nat.le_induction with
  | base => exact hj
  | succ m _ ih =>
    rw [evolvingSetProcess_succ, ih]
    ext y; simp only [mem_evolvingSetStep_iff, stationaryFlowPt_apply, Finset.sum_empty, zero_div,
      Finset.notMem_empty, iff_false, not_le]
    exact (hω (m + 1) (by omega)).1

private lemma evolvingSetProcess_absorb_univ [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    {t₀ : ℤ} (ht₀ : 0 ≤ t₀) {S₀ : Finset V} {ω : ℕ → ℝ}
    (hω : ∀ m, 1 ≤ m → ω m ∈ Set.Ioc (0 : ℝ) 1) {j k : ℕ} (hjk : j ≤ k)
    (hj : evolvingSetProcess P π t₀ S₀ ω j = Finset.univ) :
    evolvingSetProcess P π t₀ S₀ ω k = Finset.univ := by
  induction k, hjk using Nat.le_induction with
  | base => exact hj
  | succ m _ ih =>
    rw [evolvingSetProcess_succ, ih]
    ext y
    have hpy : 0 < π ((t₀ + m) + 1) y :=
      pi_pos_of_pi_zero_pos hP hlazy hπ hpi0 (by omega : 0 ≤ (t₀ + m) + 1) y
    simp only [mem_evolvingSetStep_iff, Finset.mem_univ, iff_true]
    rw [stationaryFlowPt_univ_left hπ (t₀ + m) y, div_self hpy.ne']
    exact (hω (m + 1) (by omega)).2

private lemma abs_inhomogTransition_sub_pi_le [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    (t : ℕ) (x y : V) :
    |inhomogTransition P 0 t x y - π t y| ≤
      (π t y / π 0 x) *
        evoMeasure.real {ω | hashSet π t (evolvingSetProcess P π 0 {x} ω t) ≠ ∅} := by
  have hpx : 0 < π 0 x := hpi0 x
  have hpy : 0 ≤ π t y := (hπ t).1.nonneg y
  rw [Prop2 hP hlazy hπ hpi0 t x y,
    show (π t y / π 0 x) * evoMeasure.real {ω | y ∈ evolvingSetProcess P π 0 {x} ω t} - π t y =
      (π t y / π 0 x) * (evoMeasure.real {ω | y ∈ evolvingSetProcess P π 0 {x} ω t} - π 0 x) by
      field_simp [hpx.ne'],
    abs_mul, abs_of_nonneg (div_nonneg hpy hpx.le)]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hpy hpx.le)
  let u : ℕ → (ℕ → ℝ) → Finset V := fun k ω ↦ evolvingSetProcess P π 0 {x} ω k
  have hu_adp : Adapted evoFiltration u := fun k s _ ↦
    measurableSet_evolvingSetProcess_pred P π 0 {x} k s
  let target : Set (Finset V) := {∅, Finset.univ}
  let τ : (ℕ → ℝ) → ℕ := hittingBtwn u target 0 t
  have hτ_stop : IsStoppingTime evoFiltration (fun ω ↦ (τ ω : WithTop ℕ)) :=
    hu_adp.isStoppingTime_hittingBtwn .of_discrete
  have hτ_bdd : ∀ ω, (τ ω : WithTop ℕ) ≤ t := fun ω ↦
    WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  let M : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ∑ z ∈ u k ω, π k z
  have hM_mart : Martingale M evoFiltration evoMeasure := MartProp hP hπ {x}
  have hM_le : ∫ ω, M 0 ω ∂evoMeasure ≤ ∫ ω, M (τ ω) ω ∂evoMeasure :=
    hM_mart.submartingale.expected_stoppedValue_mono
      (isStoppingTime_const evoFiltration 0) hτ_stop
      (fun ω ↦ WithTop.coe_le_coe.mpr (Nat.zero_le (τ ω))) hτ_bdd
  have hM_ge : -∫ ω, M 0 ω ∂evoMeasure ≤ -∫ ω, M (τ ω) ω ∂evoMeasure := by
    have h := hM_mart.neg.submartingale.expected_stoppedValue_mono
      (isStoppingTime_const evoFiltration 0) hτ_stop
      (fun ω ↦ WithTop.coe_le_coe.mpr (Nat.zero_le (τ ω))) hτ_bdd
    change ∫ ω, -M 0 ω ∂evoMeasure ≤ ∫ ω, -M (τ ω) ω ∂evoMeasure at h
    rwa [integral_neg, integral_neg] at h
  have hM_eq : ∫ ω, M (τ ω) ω ∂evoMeasure = π 0 x := by
    have h0 : ∫ ω, M 0 ω ∂evoMeasure = π 0 x := by
      simp [M, u, measureReal_def, measure_univ]
    linarith
  have hae_good : ∀ᵐ ω ∂evoMeasure, ∀ m : ℕ, 1 ≤ m → ω m ∈ Set.Ioc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun m ↦
      ((measurePreserving_eval_evoMeasure m).quasiMeasurePreserving.ae
        ae_mem_Ioc_unitUniform).mono fun _ h _ ↦ h
  have hmeas_y : MeasurableSet {ω : ℕ → ℝ | y ∈ u t ω} :=
    evoFiltration.le t _ (measurableSet_evolvingSetProcess_pred P π 0 {x} t {S : Finset V | y ∈ S})
  have hmeas_hash : MeasurableSet {ω : ℕ → ℝ | hashSet π t (u t ω) ≠ ∅} :=
    evoFiltration.le t _
      (measurableSet_evolvingSetProcess_pred P π 0 {x} t {S : Finset V | hashSet π t S ≠ ∅})
  have hint_ind : Integrable ({ω' : ℕ → ℝ | y ∈ u t ω'}.indicator (1 : (ℕ → ℝ) → ℝ)) evoMeasure :=
    (integrable_const 1).indicator hmeas_y
  have hint_stop : Integrable (fun ω ↦ M (τ ω) ω) evoMeasure :=
    hM_mart.submartingale.integrable_stoppedValue hτ_stop hτ_bdd
  rw [← integral_indicator_one hmeas_y, ← hM_eq, ← integral_sub hint_ind hint_stop,
    ← integral_indicator_one hmeas_hash]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono_ae (hint_ind.sub hint_stop).abs ((integrable_const 1).indicator hmeas_hash) ?_)
  filter_upwards [hae_good] with ω hω
  have hM_nonneg : 0 ≤ M (τ ω) ω := Finset.sum_nonneg fun z _ ↦ (hπ (τ ω)).1.nonneg z
  have hM_le_one : M (τ ω) ω ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun z ↦ (hπ (τ ω)).1.nonneg z).trans_eq
      (hπ (τ ω)).1.sum_eq_one
  by_cases hhash : hashSet π t (u t ω) = ∅
  · have hnot_mem : ω ∉ {ω' : ℕ → ℝ | hashSet π t (u t ω') ≠ ∅} := by simp [hhash]
    rw [Set.indicator_of_notMem hnot_mem]
    have hut_mem : u t ω ∈ target := by
      simp only [target, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [hashSet_def] at hhash
      split_ifs at hhash
      · exact Or.inl hhash
      · refine Or.inr ?_
        ext v; simp only [Finset.mem_univ, iff_true]
        by_contra hv; have hvc : v ∈ (u t ω)ᶜ := Finset.mem_compl.mpr hv; rw [hhash] at hvc
        exact Finset.notMem_empty v hvc
    have hstop_mem := stoppedValue_hittingBtwn_mem ⟨t, ⟨Nat.zero_le t, le_rfl⟩, hut_mem⟩
    simp only [target, Set.mem_insert_iff, Set.mem_singleton_iff] at hstop_mem
    rcases hstop_mem with h_emp | h_univ
    · change u (τ ω) ω = ∅ at h_emp
      have hut_emp : u t ω = ∅ := evolvingSetProcess_absorb_empty hω (hittingBtwn_le ω) h_emp
      have hy_not : ω ∉ {ω' : ℕ → ℝ | y ∈ u t ω'} := by simp [hut_emp]
      rw [Set.indicator_of_notMem hy_not, show M (τ ω) ω = 0 by simp [M, h_emp],
        sub_zero, abs_zero]
    · change u (τ ω) ω = Finset.univ at h_univ
      have hut_univ : u t ω = Finset.univ :=
        evolvingSetProcess_absorb_univ hP hlazy hπ hpi0 le_rfl hω (hittingBtwn_le ω) h_univ
      have hy_mem : ω ∈ {ω' : ℕ → ℝ | y ∈ u t ω'} := by simp [hut_univ]
      rw [Set.indicator_of_mem hy_mem, Pi.one_apply,
        show M (τ ω) ω = 1 by simp [M, h_univ, (hπ (τ ω)).1.sum_eq_one], sub_self, abs_zero]
  · have hmem : ω ∈ {ω' : ℕ → ℝ | hashSet π t (u t ω') ≠ ∅} := hhash
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
    by_cases hy : ω ∈ {ω' : ℕ → ℝ | y ∈ u t ω'}
    · rw [Set.indicator_of_mem hy, Pi.one_apply, abs_of_nonneg (sub_nonneg.mpr hM_le_one)]; linarith
    · rw [Set.indicator_of_notMem hy, zero_sub, abs_neg, abs_of_nonneg hM_nonneg]; exact hM_le_one

/-! ### 2. Mixing Time Upper Bounds -/

/-- Evolving-set upper bound on the time-inhomogeneous mixing distance $d(0, t)$: if
$\varepsilon > 0$ and $t \in \mathbb{N}$ satisfy
$\frac{1}{\sqrt{\pi_t^{\mathrm{min}} \pi_0^{\mathrm{min}}}} \prod_{s=1}^t
\left(1 - \frac{1}{2}\left(\frac{1}{2} \frac{g_s}{1 - \frac{1}{2}g_s} \Phi_s^*\right)^2\right)
\le 2\varepsilon$, then $d(0, t) \le \varepsilon$. -/
theorem upperBoundMixingTheorem [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    {ε : ℝ} (hε0 : 0 < ε) {t : ℕ}
    (hbound : (1 / Real.sqrt (piMin π t * piMin π 0)) *
      ∏ s ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
        (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2) ≤ 2 * ε) :
    inhomogMixingDist P π 0 t ≤ ε := by
  rw [inhomogMixingDist_le_iff P π 0 t hε0.le]
  intro x
  have hpi0_pos : 0 < piMin π 0 := piMin_pos hP hlazy hπ hpi0 le_rfl
  have hpit_pos : 0 < piMin π t := piMin_pos hP hlazy hπ hpi0 (Int.natCast_nonneg t)
  have hprob_hash :
      evoMeasure.real {ω | hashSet π t (evolvingSetProcess P π 0 {x} ω t) ≠ ∅} ≤
        (Real.sqrt (π 0 x) / Real.sqrt (piMin π t)) *
          ∏ s ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
            (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2) := by
    have hmeas_hash :
        MeasurableSet {ω : ℕ → ℝ | hashSet π t (evolvingSetProcess P π 0 {x} ω t) ≠ ∅} :=
      evoFiltration.le t _
        (measurableSet_evolvingSetProcess_pred P π 0 {x} t {S : Finset V | hashSet π t S ≠ ∅})
    have hint_sqrt :
        Integrable (fun ω : ℕ → ℝ ↦
          Real.sqrt (∑ z ∈ hashSet π t (evolvingSetProcess P π 0 {x} ω t), π t z)) evoMeasure :=
      integrable_sqrt_sum_le (μ := evoMeasure)
        ((stronglyMeasurable_comp_evolvingSetProcess P π 0 {x} t
          fun S : Finset V ↦ ∑ z ∈ hashSet π t S, π t z).measurable.mono
          (evoFiltration.le t) le_rfl) 1
        fun ω ↦ (Finset.sum_le_univ_sum_of_nonneg fun z ↦ (hπ t).1.nonneg z).trans_eq
          (hπ t).1.sum_eq_one
    have hpt : ∀ ω : ℕ → ℝ,
        {ω' : ℕ → ℝ | hashSet π t (evolvingSetProcess P π 0 {x} ω' t) ≠ ∅}.indicator
          (fun _ ↦ Real.sqrt (piMin π t)) ω ≤
        Real.sqrt (∑ z ∈ hashSet π t (evolvingSetProcess P π 0 {x} ω t), π t z) := by
      intro ω
      by_cases hω : ω ∈ {ω' : ℕ → ℝ | hashSet π t (evolvingSetProcess P π 0 {x} ω' t) ≠ ∅}
      · rw [Set.indicator_of_mem hω]
        exact Real.sqrt_le_sqrt (piMin_le_sum hπ t (Finset.nonempty_iff_ne_empty.mpr hω))
      · rw [Set.indicator_of_notMem hω]; exact Real.sqrt_nonneg _
    have h1 := (integral_mono ((integrable_const _).indicator hmeas_hash) hint_sqrt hpt).trans
      (integral_sqrt_hashSet_le_prod hP hlazy hπ hpi0 t x)
    rw [integral_indicator_const _ hmeas_hash, smul_eq_mul] at h1
    rwa [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hpit_pos)]
  have htv : tvDistVec (inhomogTransition P 0 t x) (π t) ≤
      (1 / 2 : ℝ) * ∑ y : V, π t y * (2 * ε) := by
    rw [tvDistVec_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by norm_num)
    have hpy : 0 ≤ π t y := (hπ t).1.nonneg y
    have hpx : 0 < π 0 x := hpi0 x
    have hsqrt_le :
        Real.sqrt (piMin π t * piMin π 0) ≤ Real.sqrt (π 0 x) * Real.sqrt (piMin π t) := by
      rw [← Real.sqrt_mul hpx.le, mul_comm (π 0 x)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (piMin_le π 0 x) hpit_pos.le)
    have hprod_nonneg :
        0 ≤ ∏ s ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
          (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2) :=
      Finset.prod_nonneg fun s hs ↦
        step_factor_nonneg hP hlazy hπ hpi0 (by exact_mod_cast (Finset.mem_Icc.mp hs).1)
    have hsx_ne : Real.sqrt (π 0 x) ≠ 0 := (Real.sqrt_pos.mpr hpx).ne'
    have hst_ne : Real.sqrt (piMin π t) ≠ 0 := (Real.sqrt_pos.mpr hpit_pos).ne'
    have halg_prod :
        (π t y / π 0 x) * ((Real.sqrt (π 0 x) / Real.sqrt (piMin π t)) *
          ∏ s ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
            (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2)) =
        π t y * ((1 / (Real.sqrt (π 0 x) * Real.sqrt (piMin π t))) *
          ∏ s ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
            (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2)) := by
      calc (π t y / π 0 x) * ((Real.sqrt (π 0 x) / Real.sqrt (piMin π t)) * _)
          = (π t y / (Real.sqrt (π 0 x) * Real.sqrt (π 0 x))) *
              ((Real.sqrt (π 0 x) / Real.sqrt (piMin π t)) * _) := by
              rw [Real.mul_self_sqrt hpx.le]
        _ = π t y * ((1 / (Real.sqrt (π 0 x) * Real.sqrt (piMin π t))) * _) := by
            field_simp [hsx_ne, hst_ne]
    calc |inhomogTransition P 0 t x y - π t y|
        ≤ (π t y / π 0 x) *
            evoMeasure.real {ω | hashSet π t (evolvingSetProcess P π 0 {x} ω t) ≠ ∅} :=
          abs_inhomogTransition_sub_pi_le hP hlazy hπ hpi0 t x y
      _ ≤ (π t y / π 0 x) * ((Real.sqrt (π 0 x) / Real.sqrt (piMin π t)) *
            ∏ s ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
              (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2)) :=
          mul_le_mul_of_nonneg_left hprob_hash (div_nonneg hpy hpx.le)
      _ = π t y * ((1 / (Real.sqrt (π 0 x) * Real.sqrt (piMin π t))) *
            ∏ s ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
              (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2)) :=
          halg_prod
      _ ≤ π t y * ((1 / Real.sqrt (piMin π t * piMin π 0)) *
            ∏ s ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
              (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hpit_pos hpi0_pos)) hsqrt_le)
            hprod_nonneg) hpy
      _ ≤ π t y * (2 * ε) := mul_le_mul_of_nonneg_left hbound hpy
  rw [← Finset.sum_mul, (hπ t).1.sum_eq_one, one_mul] at htv
  linarith

/-- Simplified logarithmic mixing-time upper bound in terms of $\Theta_t$: if $\varepsilon > 0$
and $t > 0$ satisfy $\Theta_t > 0$ and
$t \ge \frac{2}{\Theta_t}
\left(\log\left(\frac{1}{2\sqrt{\pi_0^{\mathrm{min}}\pi_t^{\mathrm{min}}}}\right) +
\log(\varepsilon^{-1})\right)$, then $d(0, t) \le \varepsilon$. -/
theorem MainThCor [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    {ε : ℝ} (hε0 : 0 < ε) {t : ℕ} (ht : 0 < t)
    (hθ : 0 < thetaSeq P π t)
    (ht_bound : (t : ℝ) ≥ (2 / thetaSeq P π t) *
      (Real.log (1 / (2 * Real.sqrt (piMin π 0 * piMin π t))) + Real.log (ε⁻¹))) :
    inhomogMixingDist P π 0 t ≤ ε := by
  have hpi0_pos : 0 < piMin π 0 := piMin_pos hP hlazy hπ hpi0 le_rfl
  have hpit_pos : 0 < piMin π t := piMin_pos hP hlazy hπ hpi0 (Int.natCast_nonneg t)
  have h1mθ_nonneg : 0 ≤ 1 - (1 / 2 : ℝ) * thetaSeq P π t := by
    have h1 := step_factor_nonneg hP hlazy hπ hpi0 (s := 1) le_rfl
    have h2 := thetaSeq_le_of_mem P π (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩)
    linarith
  have hprod_le :
      (∏ s ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
        (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2)) ≤
        Real.exp (-(t : ℝ) * thetaSeq P π t / 2) := by
    have h1 :
        (∏ s ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
          (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2)) ≤
          ∏ _s ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) * thetaSeq P π t) := by
      refine Finset.prod_le_prod₀
        (fun s hs ↦ step_factor_nonneg hP hlazy hπ hpi0
          (by exact_mod_cast (Finset.mem_Icc.mp hs).1))
        (fun s hs ↦ by linarith [thetaSeq_le_of_mem P π hs])
    rw [Finset.prod_const, Nat.card_Icc, show t + 1 - 1 = t by omega] at h1
    have h2 := pow_le_pow_left₀ h1mθ_nonneg
      (by linarith [Real.add_one_le_exp (-thetaSeq P π t / 2)] :
        1 - (1 / 2 : ℝ) * thetaSeq P π t ≤ Real.exp (-thetaSeq P π t / 2)) t
    rw [← Real.exp_nat_mul, show (t : ℝ) * (-thetaSeq P π t / 2) = -(t : ℝ) * thetaSeq P π t / 2
      by ring] at h2
    exact h1.trans h2
  set a : ℝ := 2 * Real.sqrt (piMin π 0 * piMin π t)
  have ha_pos : 0 < a := mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hpi0_pos hpit_pos))
  have hexp_le : Real.exp (-(t : ℝ) * thetaSeq P π t / 2) ≤ a * ε := by
    have hlog_eq : Real.log (1 / a) + Real.log (ε⁻¹) = Real.log (1 / (a * ε)) := by
      rw [← Real.log_mul (one_div_pos.mpr ha_pos).ne' (inv_pos.mpr hε0).ne']; congr 1; ring
    have hmul : Real.log (1 / (a * ε)) ≤ (t : ℝ) * thetaSeq P π t / 2 := by
      rw [← hlog_eq]
      have hmul' := mul_le_mul_of_nonneg_left ht_bound (by positivity : 0 ≤ thetaSeq P π t / 2)
      have hcancel :
          thetaSeq P π t / 2 *
            (2 / thetaSeq P π t * (Real.log (1 / a) + Real.log ε⁻¹)) =
          Real.log (1 / a) + Real.log ε⁻¹ := by field_simp [hθ.ne']
      linarith
    have hneg : -(t : ℝ) * thetaSeq P π t / 2 ≤ Real.log (a * ε) := by
      rw [one_div, Real.log_inv] at hmul; linarith
    exact (Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log (mul_pos ha_pos hε0))
  have hsqrt_pos : 0 < Real.sqrt (piMin π t * piMin π 0) :=
    Real.sqrt_pos.mpr (mul_pos hpit_pos hpi0_pos)
  have hfinal :
      (1 / Real.sqrt (piMin π t * piMin π 0)) *
        ∏ s ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
          (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2) ≤ 2 * ε := by
    calc (1 / Real.sqrt (piMin π t * piMin π 0)) *
          ∏ s ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
            (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2)
        ≤ (1 / Real.sqrt (piMin π t * piMin π 0)) * (a * ε) :=
          mul_le_mul_of_nonneg_left (hprod_le.trans hexp_le) (one_div_nonneg.mpr hsqrt_pos.le)
      _ = 2 * ε := by
          dsimp [a]; rw [mul_comm (piMin π t) (piMin π 0)]
          field_simp [Real.sqrt_pos.mpr (mul_pos hpi0_pos hpit_pos) |>.ne']
  exact upperBoundMixingTheorem hP hlazy hπ hpi0 hε0 hfinal

end MixingBounds

/-! ### 3. Concrete Two-State Non-Vacuity Witness -/

section Witness

private noncomputable def twoStateUniform : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ (1 / 2 : ℝ)

private noncomputable def twoStateLazyQuarter : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (3 / 4 : ℝ) else (1 / 4 : ℝ)

private noncomputable def witnessChain (s : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if Even s then twoStateUniform else twoStateLazyQuarter

private lemma isStochasticMatrix_witnessChain (s : ℤ) :
    IsStochasticMatrix (witnessChain s) := by
  unfold witnessChain
  split_ifs
  · exact ⟨fun _ _ ↦ by norm_num [twoStateUniform],
      fun i ↦ by fin_cases i <;> norm_num [twoStateUniform, Fin.sum_univ_two]⟩
  · exact ⟨fun i j ↦ by simp only [twoStateLazyQuarter, Matrix.of_apply]; split_ifs <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [twoStateLazyQuarter, Fin.sum_univ_two]⟩

private lemma witnessChain_mul_twoStateUniform (s : ℤ) :
    witnessChain s * twoStateUniform = twoStateUniform := by
  ext i j; unfold witnessChain
  split_ifs <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, twoStateUniform, twoStateLazyQuarter]

private lemma twoStateUniform_mul_witnessChain (s : ℤ) :
    twoStateUniform * witnessChain s = twoStateUniform := by
  ext i j; unfold witnessChain
  split_ifs <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, twoStateUniform, twoStateLazyQuarter]

private lemma inhomogTransition_witnessChain_eq (t : ℤ) {k : ℕ} (hk : 2 ≤ k) :
    inhomogTransition witnessChain (t - k) t = twoStateUniform := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  induction m generalizing t with
  | zero =>
    have hL := inhomogTransition_add_one witnessChain (t - 2)
    have hR := inhomogTransition_add_one witnessChain (t - 1)
    rw [show t - 2 + 1 = t - 1 by omega] at hL
    rw [show t - 1 + 1 = t by omega] at hR
    have h2 : inhomogTransition witnessChain (t - 2) t =
        witnessChain (t - 1) * witnessChain t := by
      rw [← inhomogTransition_mul witnessChain (by omega : t - 2 ≤ t - 1)
        (by omega : t - 1 ≤ t), hL, hR]
    rw [show t - ((0 + 2 : ℕ) : ℤ) = t - 2 by omega, h2]
    rcases Int.even_or_odd t with ht | ht
    · rw [show witnessChain t = twoStateUniform by simp [witnessChain, ht],
        witnessChain_mul_twoStateUniform]
    · obtain ⟨r, hr⟩ := ht
      have h_pred_even : Even (t - 1) := ⟨r, by omega⟩
      rw [show witnessChain (t - 1) = twoStateUniform by simp [witnessChain, h_pred_even],
        twoStateUniform_mul_witnessChain]
  | succ m ih =>
    have hstep := inhomogTransition_succ_left witnessChain
      (by omega : t - ((m + 2 : ℕ) : ℤ) ≤ t)
    rw [show (t - ((m + 2 : ℕ) : ℤ)) - 1 = t - ((m + 1 + 2 : ℕ) : ℤ) by omega] at hstep
    rw [hstep, ih t (by omega), witnessChain_mul_twoStateUniform]

/-- Concrete non-vacuity witness on `Fin 2`: a genuinely time-inhomogeneous lazy Markov chain
with uniform target distributions $\pi_t \equiv (1/2, 1/2)$, positive conductance $\Theta_{64} \ge
1/16$, satisfying the hypotheses of both `upperBoundMixingTheorem` and `MainThCor` and yielding
$d(0, 64) \le 1/4$. -/
theorem exists_inhomogEvolvingSets_witness :
    ∃ (P : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (π : ℤ → Fin 2 → ℝ),
      (∀ s, IsStochasticMatrix (P s)) ∧
      (∀ s x, (1 / 2 : ℝ) ≤ P s x x) ∧
      (∀ t, HasRankOneLimitAt P t (π t)) ∧
      (∀ x : Fin 2, ∃ s < (0 : ℤ), 0 < π s x) ∧
      P 0 ≠ P 1 ∧
      0 < thetaSeq P π 64 ∧
      (1 / Real.sqrt (piMin π 64 * piMin π 0)) *
        ∏ s ∈ Finset.Icc (1 : ℕ) 64,
          (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
            (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2) ≤
        2 * (1 / 4 : ℝ) ∧
      ((64 : ℕ) : ℝ) ≥ (2 / thetaSeq P π 64) *
        (Real.log (1 / (2 * Real.sqrt (piMin π 0 * piMin π 64))) +
          Real.log ((1 / 4 : ℝ)⁻¹)) ∧
      inhomogMixingDist P π 0 (64 : ℕ) ≤ (1 / 4 : ℝ) := by
  let P := witnessChain
  let π : ℤ → Fin 2 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
  have hP := isStochasticMatrix_witnessChain
  have hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x := fun s x ↦ by
    unfold P witnessChain; split_ifs <;> fin_cases x <;>
      norm_num [twoStateUniform, twoStateLazyQuarter]
  have hπ : ∀ t, HasRankOneLimitAt P t (π t) := fun t ↦
    ⟨⟨fun _ ↦ by norm_num, by norm_num [π, Fin.sum_univ_two]⟩, fun x y ↦ by
      rw [Metric.tendsto_atTop]; intro δ hδ
      exact ⟨2, fun k hk ↦ by
        rw [inhomogTransition_witnessChain_eq t hk]; simp [twoStateUniform, π, hδ]⟩⟩
  have hsupp : ∀ x : Fin 2, ∃ s < (0 : ℤ), 0 < π s x := fun _ ↦ ⟨-1, by norm_num, by norm_num [π]⟩
  have hpi0 : ∀ x : Fin 2, 0 < π 0 x := pi_zero_pos_of_exists_neg hP hlazy hπ hsupp
  have hne : P 0 ≠ P 1 := fun heq ↦ by
    have h00 := congrFun (congrFun heq 0) 0
    norm_num [P, witnessChain, twoStateUniform, twoStateLazyQuarter] at h00
  have hpiMin : ∀ t : ℤ, piMin π t = 1 / 2 := fun t ↦ by
    rw [piMin_def]
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) ?_
    rw [Finset.le_inf'_iff]; intro z _; norm_num [π]
  have hrate : ∀ s : ℤ, rateOfChange P π s = 1 := fun s ↦ by
    rw [rateOfChange_def]
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (by norm_num [π])) ?_
    rw [Finset.le_inf'_iff]; intro z _; norm_num [π]
  have hbot_ge : ∀ s : ℤ, (1 / 4 : ℝ) ≤ bottleneckRatio P π s := fun s ↦ by
    rw [bottleneckRatio_def]; dsimp only
    split_ifs with hvalid
    · rw [Finset.le_inf'_iff]
      intro S hS
      rw [Finset.mem_filter] at hS
      rcases hS with ⟨_, hSne, hpiS⟩
      have hS_card1 : S.card = 1 := by
        have hle2 : S.card ≤ 2 := Finset.card_le_univ S
        have hpos : 0 < S.card := Finset.card_pos.mpr hSne
        by_cases h2 : S.card = 2
        · have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h2)
          rw [hSu, (hπ (s - 1)).1.sum_eq_one] at hpiS; linarith
        · omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS_card1
      have hxc : ({x} : Finset (Fin 2))ᶜ = {1 - x} := by
        fin_cases x <;> ext y <;> fin_cases y <;> decide
      rw [evoPhi_def, hxc, show (2 * ∑ z ∈ ({x} : Finset (Fin 2)), π (s - 1) z) = 1 by
        norm_num [π], div_one]
      have hP_ge : (1 / 4 : ℝ) ≤ P s x (1 - x) ∧ (1 / 4 : ℝ) ≤ P s (1 - x) x := by
        unfold P witnessChain; split_ifs <;> fin_cases x <;>
          norm_num [twoStateUniform, twoStateLazyQuarter]
      simp only [stationaryFlowSet_apply, stationaryFlowPt_apply, Finset.sum_singleton,
        sub_add_cancel]
      have hq1 : (1 / 8 : ℝ) ≤ π (s - 1) x * P s x (1 - x) := by
        have : π (s - 1) x = 1 / 2 := rfl; linarith [hP_ge.1]
      have hq2 : (1 / 8 : ℝ) ≤ π (s - 1) (1 - x) * P s (1 - x) x := by
        have : π (s - 1) (1 - x) = 1 / 2 := rfl; linarith [hP_ge.2]
      linarith
    · norm_num
  have hθ_ge : (1 / 16 : ℝ) ≤ thetaSeq P π 64 := by
    rw [thetaSeq_def, Finset.le_inf'_iff]
    intro s _
    rw [hrate s]
    have h1 : (1 / 4 : ℝ) ≤
        (1 / 2 : ℝ) * ((1 : ℝ) / (1 - (1 / 2 : ℝ) * 1)) * bottleneckRatio P π s := by
      have hb := hbot_ge s; linarith
    have hsq := pow_le_pow_left₀ (by norm_num) h1 2
    linarith
  have hθ_pos : 0 < thetaSeq P π 64 := lt_of_lt_of_le (by norm_num) hθ_ge
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul he he (by norm_num) (by positivity)
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have ht_bound :
      ((64 : ℕ) : ℝ) ≥ (2 / thetaSeq P π 64) *
        (Real.log (1 / (2 * Real.sqrt (piMin π 0 * piMin π 64))) +
          Real.log ((1 / 4 : ℝ)⁻¹)) := by
    rw [hpiMin 0, hpiMin 64, show 2 * Real.sqrt ((1 / 2 : ℝ) * (1 / 2 : ℝ)) = 1 by
      rw [Real.sqrt_mul_self (by norm_num)]; norm_num, div_one, Real.log_one, zero_add]
    have hlog4 : Real.log ((1 / 4 : ℝ)⁻¹) ≤ 2 := by
      rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, Real.log_le_iff_le_exp (by norm_num)]
      exact he2
    have h2div : 2 / thetaSeq P π 64 ≤ 32 := by rw [div_le_iff₀ hθ_pos]; linarith
    have hprod_le := mul_le_mul h2div hlog4 (Real.log_nonneg (by norm_num)) (by norm_num)
    linarith
  have h_prod_bound :
      (1 / Real.sqrt (piMin π 64 * piMin π 0)) *
        ∏ s ∈ Finset.Icc (1 : ℕ) 64, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
          (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2) ≤
        2 * (1 / 4 : ℝ) := by
    rw [hpiMin 64, hpiMin 0, Real.sqrt_mul_self (by norm_num), one_div_one_div]
    have hprod_le :
        (∏ s ∈ Finset.Icc (1 : ℕ) 64, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
          (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2)) ≤
          (31 / 32 : ℝ) ^ 64 := by
      have h1 :
          (∏ s ∈ Finset.Icc (1 : ℕ) 64, (1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
            (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2)) ≤
            ∏ _s ∈ Finset.Icc (1 : ℕ) 64, (31 / 32 : ℝ) := by
        refine Finset.prod_le_prod₀
          (fun s hs ↦ step_factor_nonneg hP hlazy hπ hpi0
            (by exact_mod_cast (Finset.mem_Icc.mp hs).1))
          (fun s _ ↦ ?_)
        change 1 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (rateOfChange P π s /
          (1 - (1 / 2 : ℝ) * rateOfChange P π s)) * bottleneckRatio P π s) ^ 2 ≤ 31 / 32
        rw [hrate s]
        have h1 : (1 / 4 : ℝ) ≤
            (1 / 2 : ℝ) * ((1 : ℝ) / (1 - (1 / 2 : ℝ) * 1)) * bottleneckRatio P π s := by
          have hb := hbot_ge s; linarith
        have hsq := pow_le_pow_left₀ (by norm_num) h1 2
        linarith
      rw [Finset.prod_const, Nat.card_Icc] at h1
      exact h1
    have hpow64 : (31 / 32 : ℝ) ^ 64 ≤ 1 / 4 := by
      have hstep : (31 / 32 : ℝ) ≤ Real.exp (-1 / 32 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 32 : ℝ)]
      have hexp64 : (31 / 32 : ℝ) ^ 64 ≤ Real.exp (-2 : ℝ) := by
        calc (31 / 32 : ℝ) ^ 64
            ≤ (Real.exp (-1 / 32 : ℝ)) ^ 64 := pow_le_pow_left₀ (by norm_num) hstep 64
          _ = Real.exp ((64 : ℕ) * (-1 / 32 : ℝ)) := (Real.exp_nat_mul (-1 / 32 : ℝ) 64).symm
          _ = Real.exp (-2 : ℝ) := by norm_num
      have hexp_neg2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) he2
      exact hexp64.trans hexp_neg2
    linarith
  exact ⟨P, π, hP, hlazy, hπ, hsupp, hne, hθ_pos, h_prod_bound, ht_bound,
    MainThCor hP hlazy hπ hpi0 (by norm_num) (by norm_num) hθ_pos ht_bound⟩

end Witness

end

end Papers.arxiv_2309_14790
