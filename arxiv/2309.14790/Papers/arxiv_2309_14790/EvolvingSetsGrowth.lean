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

public import Papers.arxiv_2309_14790.EvolvingSetsBasic

/-!
# Evolving Sets: Growth Estimates and Transition Probability Representation

This module formalizes the evolving-set growth estimates and transition representation from
Section 3.2 of Raphael Erb, *"Bounds on Mixing Time for Time-Inhomogeneous Markov Chains"*
(`arXiv:2309.14790v1`, `markovMixingBounds.tex`, lines 296–406)
under standard Lean axioms:

1. **Overlap functional and square-root contraction bounds**: `evoVarphi` ($\varphi_t$),
   `evoVarphi_nonneg`, `evoVarphi_le_half`, `lem33_right`, `lem33_left`, and `lem33`, showing
   $1 - \psi_t(S) \le \frac{1}{2}(\sqrt{1 + 2\varphi_t(S)} + \sqrt{1 - 2\varphi_t(S)}) \le
   1 - \varphi_t(S)^2 / 2$.
2. **Conductance-to-contraction estimate**: `stepCoeff_bounds`, `evoPhi_le_evoVarphi`, and
   `psiestimate`, proving $\psi_t(S) \ge \frac{1}{8}\frac{g_t^2}{(1 - g_t/2)^2}\Phi_t(S)^2$.
3. **Transition probability representation**: `Prop2`, establishing
   $P^{0, t}(x, y) = \frac{\pi_t(y)}{\pi_0(x)} \mathbb{P}_{\{x\}, 0}(y \in S_t)$ by induction
   on $t$.

## Source correspondence

* `markovMixingBounds.tex`:
  * Section 3.2, Lemma 3.3: `evoVarphi`, `evoVarphi_nonneg`, `evoVarphi_le_half`, `lem33_right`,
    `lem33_left`, `lem33`.
  * Section 3.2, Lemma 3.4: `stepCoeff_bounds`, `evoPhi_le_evoVarphi`, `psiestimate`.
  * Section 3.2, Proposition 3.5: `Prop2`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_14790

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Topology

/-! ### 1. Overlap Functional and Square-Root Contraction Bounds -/

section GrowthEstimates

variable {V : Type*}

/-- Auxiliary overlap functional $\varphi_t(S)$:
$\varphi_t(S) = \frac{1}{2\,\pi_{t-1}(S)} \sum_{y \in V} \min(Q_t(S, y), Q_t(S^c, y))$. -/
noncomputable def evoVarphi [Fintype V] [DecidableEq V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (S : Finset V) : ℝ :=
  (∑ y : V, min (stationaryFlowPt P π (t - 1) S y) (stationaryFlowPt P π (t - 1) Sᶜ y)) /
    (2 * ∑ z ∈ S, π (t - 1) z)

/-- Definitional unfolding of `evoVarphi`. -/
theorem evoVarphi_def [Fintype V] [DecidableEq V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (S : Finset V) :
    evoVarphi P π t S =
      (∑ y : V, min (stationaryFlowPt P π (t - 1) S y) (stationaryFlowPt P π (t - 1) Sᶜ y)) /
        (2 * ∑ z ∈ S, π (t - 1) z) := by rfl

/-- Nonnegativity of the overlap functional $\varphi_t(S) \ge 0$. -/
lemma evoVarphi_nonneg [Fintype V] [DecidableEq V] {P : ℤ → Matrix V V ℝ}
    (hP : ∀ u, IsStochasticMatrix (P u)) {π : ℤ → V → ℝ}
    (hπ : ∀ u, HasRankOneLimitAt P u (π u)) (t : ℤ) (S : Finset V) :
    0 ≤ evoVarphi P π t S :=
  div_nonneg
    (Finset.sum_nonneg fun y _ ↦
      le_min (stationaryFlowPt_nonneg hP hπ (t - 1) S y)
        (stationaryFlowPt_nonneg hP hπ (t - 1) Sᶜ y))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ ↦ (hπ (t - 1)).1.nonneg z))

/-- Upper bound $\varphi_t(S) \le 1/2$ for every nonempty $S \subseteq V$ and $t \ge 1$. -/
lemma evoVarphi_le_half [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    {t : ℤ} (ht : 1 ≤ t) {S : Finset V} (hS : S.Nonempty) :
    evoVarphi P π t S ≤ (1 / 2 : ℝ) := by
  have hm_pos : 0 < ∑ z ∈ S, π (t - 1) z :=
    lt_of_lt_of_le (piMin_pos hP hlazy hπ hpi0 (by omega : 0 ≤ t - 1))
      (piMin_le_sum hπ (t - 1) hS)
  have hsum :
      ∑ y : V, min (stationaryFlowPt P π (t - 1) S y) (stationaryFlowPt P π (t - 1) Sᶜ y) ≤
        ∑ z ∈ S, π (t - 1) z :=
    (Finset.sum_le_sum fun y _ ↦ min_le_left _ _).trans_eq
      ((stationaryFlowSet_apply P π (t - 1) S Finset.univ).symm.trans
        (stationaryFlowSet_univ_right hP π (t - 1) S))
  rw [evoVarphi_def, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Quadratic upper bound for the symmetric square-root average of $\varphi_t(S)$:
$\frac{\sqrt{1 + 2\varphi_t(S)} + \sqrt{1 - 2\varphi_t(S)}}{2} \le 1 - \frac{\varphi_t(S)^2}{2}$. -/
theorem lem33_right [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    {t : ℤ} (ht : 1 ≤ t) {S : Finset V} (hS : S.Nonempty) :
    (Real.sqrt (1 + 2 * evoVarphi P π t S) + Real.sqrt (1 - 2 * evoVarphi P π t S)) / 2 ≤
      1 - (evoVarphi P π t S) ^ 2 / 2 := by
  set x : ℝ := evoVarphi P π t S
  have hx0 : 0 ≤ x := evoVarphi_nonneg hP hπ t S
  have hx1 : x ≤ 1 / 2 := evoVarphi_le_half hP hlazy hπ hpi0 ht hS
  have huv : Real.sqrt (1 + 2 * x) * Real.sqrt (1 - 2 * x) ≤ 1 - 2 * x ^ 2 := by
    refine le_of_sq_le_sq ?_ (by nlinarith)
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    nlinarith [sq_nonneg x]
  have hsum_sq :
      (Real.sqrt (1 + 2 * x) + Real.sqrt (1 - 2 * x)) ^ 2 ≤ (2 - x ^ 2) ^ 2 := by
    calc (Real.sqrt (1 + 2 * x) + Real.sqrt (1 - 2 * x)) ^ 2
        = Real.sqrt (1 + 2 * x) ^ 2 + Real.sqrt (1 - 2 * x) ^ 2 +
            2 * (Real.sqrt (1 + 2 * x) * Real.sqrt (1 - 2 * x)) := by ring
      _ = (1 + 2 * x) + (1 - 2 * x) +
            2 * (Real.sqrt (1 + 2 * x) * Real.sqrt (1 - 2 * x)) := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      _ ≤ 2 + 2 * (1 - 2 * x ^ 2) := by linarith
      _ ≤ (2 - x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
  linarith [le_of_sq_le_sq hsum_sq (by nlinarith)]

private lemma integral_sqrt_div_le_of_half {Y : ℝ → ℝ} (hYm : Measurable Y)
    (hY0 : ∀ u, 0 ≤ Y u) (hY1 : ∀ u, Y u ≤ 1) {m : ℝ} (hm_pos : 0 < m)
    {E : Set ℝ} (hE_real : unitUniform.real E = 1 / 2)
    {c : ℝ} (hc0 : 0 ≤ c) (hEY : ∫ u in E, Y u ∂unitUniform = m * c / 2) :
    ∫ u in E, Real.sqrt (Y u / m) ∂unitUniform ≤ Real.sqrt c / 2 := by
  let ν := unitUniform.restrict E
  let f : ℝ → ℝ := fun u ↦ Real.sqrt (Y u / m)
  have hf_memLp : MemLp f (ENNReal.ofReal 2) ν := by
    refine MemLp.of_bound (hYm.div_const m).sqrt.aestronglyMeasurable
      (Real.sqrt (1 / m)) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hY1 u) hm_pos.le)
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg
    (by rw [Real.holderConjugate_iff]; norm_num : (2 : ℝ).HolderConjugate 2)
    (ae_of_all _ fun u ↦ Real.sqrt_nonneg (Y u / m))
    (ae_of_all _ fun _ ↦ zero_le_one) hf_memLp (memLp_const (1 : ℝ))
  have hf2 : ∫ u, f u ^ (2 : ℝ) ∂ν = c / 2 := by
    have hsq : (fun u ↦ f u ^ (2 : ℝ)) = fun u ↦ Y u / m := by
      ext u; rw [Real.rpow_two, Real.sq_sqrt (div_nonneg (hY0 u) hm_pos.le)]
    rw [hsq, integral_div, hEY]; field_simp [hm_pos.ne']
  have hg2 : ∫ _ : ℝ, (1 : ℝ) ^ (2 : ℝ) ∂ν = 1 / 2 := by simp [ν, hE_real]
  have hpow : (c / 2 * (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt c / 2 := by
    rw [← Real.sqrt_eq_rpow, show c / 2 * (1 / 2 : ℝ) = c / 4 by ring, Real.sqrt_div hc0,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show ∫ u in E, Real.sqrt (Y u / m) ∂unitUniform = ∫ u, f u * 1 ∂ν by simp [f, ν]]
  refine hhold.trans_eq ?_
  rw [hf2, hg2, ← Real.mul_rpow (by positivity) (by norm_num)]
  exact hpow

/-- Conditional Jensen bound on the square-root contraction rate:
$1 - \psi_t(S) \le \frac{\sqrt{1 + 2\varphi_t(S)} + \sqrt{1 - 2\varphi_t(S)}}{2}$. -/
theorem lem33_left [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    {t : ℤ} (ht : 1 ≤ t) {S : Finset V} (hS : S.Nonempty) :
    1 - evoPsi P π t S ≤
      (Real.sqrt (1 + 2 * evoVarphi P π t S) + Real.sqrt (1 - 2 * evoVarphi P π t S)) / 2 := by
  set m : ℝ := ∑ z ∈ S, π (t - 1) z
  have hm_pos : 0 < m :=
    lt_of_lt_of_le (piMin_pos hP hlazy hπ hpi0 (by omega : 0 ≤ t - 1))
      (piMin_le_sum hπ (t - 1) hS)
  have ht_eq : (t - 1) + 1 = t := by omega
  let Y : ℝ → ℝ := fun u ↦ ∑ z ∈ evolvingSetStep P π (t - 1) S u, π t z
  have hY_eq : Y = stepMass P π (t - 1) S := by ext u; simp [Y, stepMass_def, ht_eq]
  have hY_meas : Measurable Y := hY_eq ▸ measurable_stepMass P π (t - 1) S
  have hY_nonneg : ∀ u, 0 ≤ Y u := fun u ↦ Finset.sum_nonneg fun z _ ↦ (hπ t).1.nonneg z
  have hY_le_one : ∀ u, Y u ≤ 1 := fun u ↦
    (Finset.sum_le_univ_sum_of_nonneg fun z ↦ (hπ t).1.nonneg z).trans_eq (hπ t).1.sum_eq_one
  have hpsi_eq : 1 - evoPsi P π t S = ∫ u, Real.sqrt (Y u / m) ∂unitUniform := by
    rw [evoPsi_def, sub_sub_cancel]
    have hcomp :
        (fun ω : ℕ → ℝ ↦ Real.sqrt ((∑ z ∈ evolvingSetProcess P π (t - 1) S ω 1, π t z) / m)) =
          fun ω ↦ Real.sqrt (Y (ω 1) / m) := by ext ω; simp [Y, evolvingSetProcess_succ]
    rw [hcomp, integral_comp_eval_evoMeasure 1 (hY_meas.div_const m).sqrt]
  let A : Set ℝ := {u : ℝ | u ≤ (1 / 2 : ℝ)}
  have hAm : MeasurableSet A := measurableSet_Iic
  have hA_real : unitUniform.real A = 1 / 2 := unitUniform_real_Iic (by norm_num) (by norm_num)
  have hAc_real : unitUniform.real Aᶜ = 1 / 2 := by
    rw [measureReal_compl hAm, measureReal_def, measure_univ, ENNReal.toReal_one, hA_real]; norm_num
  have hA_intY : ∫ u in A, Y u ∂unitUniform = m * (1 + 2 * evoVarphi P π t S) / 2 := by
    have hsum_ind :
        A.indicator Y = fun u ↦ ∑ y : V,
          (A ∩ {u' : ℝ | u' ≤ stationaryFlowPt P π (t - 1) S y / π t y}).indicator
            (fun _ ↦ π t y) u := by
      ext u; simp only [Y, evolvingSetStep_def, ht_eq, Finset.sum_filter, Set.indicator_apply,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases hu : u ∈ A <;> simp [hu]
    have hmeas_y : ∀ y : V,
        MeasurableSet (A ∩ {u' : ℝ | u' ≤ stationaryFlowPt P π (t - 1) S y / π t y}) :=
      fun _ ↦ hAm.inter measurableSet_Iic
    rw [← integral_indicator hAm, hsum_ind]
    dsimp only
    rw [integral_finsetSum Finset.univ fun y _ ↦ (integrable_const _).indicator (hmeas_y y)]
    have hterm : ∀ y : V,
        ∫ u, (A ∩ {u' : ℝ | u' ≤ stationaryFlowPt P π (t - 1) S y / π t y}).indicator
          (fun _ ↦ π t y) u ∂unitUniform =
          (1 / 2 : ℝ) * stationaryFlowPt P π (t - 1) S y +
            (1 / 2 : ℝ) * min (stationaryFlowPt P π (t - 1) S y)
              (stationaryFlowPt P π (t - 1) Sᶜ y) := by
      intro y
      have hpy : 0 < π t y := pi_pos_of_pi_zero_pos hP hlazy hπ hpi0 (by omega : 0 ≤ t) y
      have hinter :
          A ∩ {u' : ℝ | u' ≤ stationaryFlowPt P π (t - 1) S y / π t y} =
            {u' : ℝ | u' ≤ stationaryFlowPt P π (t - 1) S y / π t y ∧ u' ≤ (1 / 2 : ℝ)} := by
        ext u'; simp [A, and_comm]
      rw [integral_indicator_const _ (hmeas_y y), smul_eq_mul, hinter,
        unitUniform_real_Iic_inter_half
          (div_nonneg (stationaryFlowPt_nonneg hP hπ (t - 1) S y) hpy.le)]
      have hmin_eq :
          min (stationaryFlowPt P π (t - 1) S y / π t y) (1 / 2 : ℝ) * π t y =
            min (stationaryFlowPt P π (t - 1) S y) ((1 / 2 : ℝ) * π t y) := by
        rcases le_total (stationaryFlowPt P π (t - 1) S y / π t y) (1 / 2 : ℝ) with h | h
        · rw [min_eq_left h, div_mul_cancel₀ _ hpy.ne', min_eq_left ((div_le_iff₀ hpy).mp h)]
        · rw [min_eq_right h, min_eq_right ((le_div_iff₀ hpy).mp h)]
      rw [hmin_eq]
      have hsum_pi : stationaryFlowPt P π (t - 1) S y + stationaryFlowPt P π (t - 1) Sᶜ y =
          π t y := by
        have h1 := stationaryFlowPt_add_compl P π (t - 1) S y
        have h2 : stationaryFlowPt P π (t - 1) Finset.univ y = π t y := by
          simpa [ht_eq] using stationaryFlowPt_univ_left hπ (t - 1) y
        linarith
      rcases le_total (stationaryFlowPt P π (t - 1) S y)
          (stationaryFlowPt P π (t - 1) Sᶜ y) with h | h
      · rw [min_eq_left (by linarith), min_eq_left h]; ring
      · rw [min_eq_right (by linarith), min_eq_right h]; linarith
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← stationaryFlowSet_apply, stationaryFlowSet_univ_right hP π (t - 1) S]
    have hphi :
        ∑ y : V, min (stationaryFlowPt P π (t - 1) S y)
            (stationaryFlowPt P π (t - 1) Sᶜ y) =
          2 * m * evoVarphi P π t S := by
      rw [evoVarphi_def, show (∑ z ∈ S, π (t - 1) z) = m from rfl]; field_simp [hm_pos.ne']
    rw [hphi]; ring
  have htot_intY : ∫ u, Y u ∂unitUniform = m :=
    hY_eq ▸ integral_unitUniform_stepMass hP hπ (t - 1) S
  have hAc_intY : ∫ u in Aᶜ, Y u ∂unitUniform = m * (1 - 2 * evoVarphi P π t S) / 2 := by
    linarith [integral_add_compl hAm (hY_eq ▸ integrable_stepMass P π (t - 1) S)]
  have hboundA := integral_sqrt_div_le_of_half hY_meas hY_nonneg hY_le_one hm_pos hA_real
    (by linarith [evoVarphi_nonneg hP hπ t S]) hA_intY
  have hboundAc := integral_sqrt_div_le_of_half hY_meas hY_nonneg hY_le_one hm_pos hAc_real
    (by linarith [evoVarphi_le_half hP hlazy hπ hpi0 ht hS]) hAc_intY
  have hint_sqrt := integrable_sqrt_sum_le (μ := unitUniform) (hY_meas.div_const m) (1 / m)
    fun u ↦ div_le_div_of_nonneg_right (hY_le_one u) hm_pos.le
  rw [hpsi_eq, ← integral_add_compl hAm hint_sqrt]
  linarith

/-- Two-sided estimate for $1 - \psi_t(S)$ in terms of the overlap functional $\varphi_t(S)$:
$1 - \psi_t(S) \le \frac{\sqrt{1 + 2\varphi_t(S)} + \sqrt{1 - 2\varphi_t(S)}}{2} \le
1 - \frac{\varphi_t(S)^2}{2}$. -/
theorem lem33 [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    {t : ℤ} (ht : 1 ≤ t) {S : Finset V} (hS : S.Nonempty) :
    1 - evoPsi P π t S ≤
        (Real.sqrt (1 + 2 * evoVarphi P π t S) + Real.sqrt (1 - 2 * evoVarphi P π t S)) / 2 ∧
      (Real.sqrt (1 + 2 * evoVarphi P π t S) + Real.sqrt (1 - 2 * evoVarphi P π t S)) / 2 ≤
        1 - (evoVarphi P π t S) ^ 2 / 2 :=
  ⟨lem33_left hP hlazy hπ hpi0 ht hS, lem33_right hP hlazy hπ hpi0 ht hS⟩

/-! ### 2. Conductance Lower Bound on the Contraction Rate -/

/-- Bounds $0 \le \frac{1}{2}\frac{g_t}{1 - \frac{1}{2}g_t} \le 1$ on the time-inhomogeneity
scaling factor at step $t \ge 1$. -/
lemma stepCoeff_bounds [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    {t : ℤ} (ht : 1 ≤ t) :
    0 ≤ (1 / 2 : ℝ) * (rateOfChange P π t / (1 - (1 / 2 : ℝ) * rateOfChange P π t)) ∧
      (1 / 2 : ℝ) * (rateOfChange P π t / (1 - (1 / 2 : ℝ) * rateOfChange P π t)) ≤ 1 := by
  have hg_pos := rateOfChange_pos hP hlazy hπ hpi0 ht
  have hg_le := rateOfChange_le_one P hπ t
  have hdenom_pos : 0 < 1 - (1 / 2 : ℝ) * rateOfChange P π t := by linarith
  refine ⟨mul_nonneg (by norm_num) (div_nonneg hg_pos.le hdenom_pos.le), ?_⟩
  rw [show (1 / 2 : ℝ) * (rateOfChange P π t / (1 - (1 / 2 : ℝ) * rateOfChange P π t)) =
      rateOfChange P π t / (2 - rateOfChange P π t) by field_simp [hdenom_pos.ne'],
    div_le_one (by linarith)]
  linarith

/-- Comparison between time-dependent conductance $\Phi_t(S)$ and the overlap functional
$\varphi_t(S)$: $\frac{1}{2}\frac{g_t}{1 - \frac{1}{2}g_t}\Phi_t(S) \le \varphi_t(S)$. -/
lemma evoPhi_le_evoVarphi [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    {t : ℤ} (ht : 1 ≤ t) {S : Finset V} (hS : S.Nonempty) :
    (1 / 2 : ℝ) * (rateOfChange P π t / (1 - (1 / 2 : ℝ) * rateOfChange P π t)) *
      evoPhi P π t S ≤ evoVarphi P π t S := by
  set g : ℝ := rateOfChange P π t
  have hg_le : g ≤ 1 := rateOfChange_le_one P hπ t
  have hdenom_pos : 0 < 1 - (1 / 2 : ℝ) * g := by linarith
  set c : ℝ := (1 / 2 : ℝ) * (g / (1 - (1 / 2 : ℝ) * g))
  obtain ⟨hc_nonneg, hc_le_one⟩ := stepCoeff_bounds hP hlazy hπ hpi0 ht
  have hpt : ∀ (T : Finset V) (y : V), y ∈ T →
      c * stationaryFlowPt P π (t - 1) Tᶜ y ≤
        min (stationaryFlowPt P π (t - 1) T y) (stationaryFlowPt P π (t - 1) Tᶜ y) := by
    intro T y hy
    have hpy : 0 < π t y := pi_pos_of_pi_zero_pos hP hlazy hπ hpi0 (by omega : 0 ≤ t) y
    have ht_eq : (t - 1) + 1 = t := by omega
    have hQ_ge : (1 / 2 : ℝ) * g * π t y ≤ stationaryFlowPt P π (t - 1) T y := by
      have h1 : π (t - 1) y * P t y y ≤ stationaryFlowPt P π (t - 1) T y := by
        rw [stationaryFlowPt_apply, ht_eq]
        exact Finset.single_le_sum
          (fun x _ ↦ mul_nonneg ((hπ (t - 1)).1.nonneg x) ((hP t).nonneg x y)) hy
      have h2 : (1 / 2 : ℝ) * π (t - 1) y ≤ π (t - 1) y * P t y y := by
        rw [mul_comm (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (hlazy t y) ((hπ (t - 1)).1.nonneg y)
      have h3 : g * π t y ≤ π (t - 1) y := (le_div_iff₀ hpy).mp (rateOfChange_le P π t y)
      linarith
    have hQc_le : stationaryFlowPt P π (t - 1) Tᶜ y ≤ (1 - (1 / 2 : ℝ) * g) * π t y := by
      have hcompl := stationaryFlowPt_compl_left hπ (t - 1) T y
      rw [ht_eq] at hcompl; linarith
    have hc_eq : c * ((1 - (1 / 2 : ℝ) * g) * π t y) = (1 / 2 : ℝ) * g * π t y := by
      have hne : (1 - (1 / 2 : ℝ) * g) ≠ 0 := hdenom_pos.ne'
      calc c * ((1 - (1 / 2 : ℝ) * g) * π t y)
          = (1 / 2 : ℝ) * π t y * (g / (1 - (1 / 2 : ℝ) * g) * (1 - (1 / 2 : ℝ) * g)) := by
              dsimp [c]; ring
        _ = (1 / 2 : ℝ) * π t y * g := by rw [div_mul_cancel₀ _ hne]
        _ = (1 / 2 : ℝ) * g * π t y := by ring
    exact le_min ((mul_le_mul_of_nonneg_left hQc_le hc_nonneg).trans (hc_eq.trans_le hQ_ge))
      (mul_le_of_le_one_left (stationaryFlowPt_nonneg hP hπ (t - 1) Tᶜ y) hc_le_one)
  have htot :
      c * (stationaryFlowSet P π (t - 1) S Sᶜ + stationaryFlowSet P π (t - 1) Sᶜ S) ≤
        ∑ y : V, min (stationaryFlowPt P π (t - 1) S y) (stationaryFlowPt P π (t - 1) Sᶜ y) := by
    have h1 : c * stationaryFlowSet P π (t - 1) Sᶜ S ≤
        ∑ y ∈ S, min (stationaryFlowPt P π (t - 1) S y) (stationaryFlowPt P π (t - 1) Sᶜ y) := by
      rw [stationaryFlowSet_apply, Finset.mul_sum]; exact Finset.sum_le_sum fun y hy ↦ hpt S y hy
    have h2 : c * stationaryFlowSet P π (t - 1) S Sᶜ ≤
        ∑ y ∈ Sᶜ, min (stationaryFlowPt P π (t - 1) S y) (stationaryFlowPt P π (t - 1) Sᶜ y) := by
      rw [stationaryFlowSet_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      have h := hpt Sᶜ y hy; rwa [compl_compl, min_comm] at h
    rw [← Finset.sum_add_sum_compl S
      (fun y ↦ min (stationaryFlowPt P π (t - 1) S y) (stationaryFlowPt P π (t - 1) Sᶜ y))]
    linarith
  have hm_pos : 0 < ∑ z ∈ S, π (t - 1) z :=
    lt_of_lt_of_le (piMin_pos hP hlazy hπ hpi0 (by omega : 0 ≤ t - 1))
      (piMin_le_sum hπ (t - 1) hS)
  rw [evoPhi_def, evoVarphi_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right htot (by positivity)

/-- Lower bound on the evolving-set contraction rate $\psi_t(S)$ in terms of conductance
$\Phi_t(S)$ and rate of change $g_t$:
$\psi_t(S) \ge \frac{1}{8} \frac{g_t^2}{(1 - \frac{1}{2} g_t)^2} \Phi_t(S)^2$. -/
theorem psiestimate [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    {t : ℤ} (ht : 1 ≤ t) {S : Finset V} (hS : S.Nonempty) :
    evoPsi P π t S ≥
      (1 / 8 : ℝ) * (rateOfChange P π t ^ 2 / (1 - (1 / 2 : ℝ) * rateOfChange P π t) ^ 2) *
        (evoPhi P π t S) ^ 2 := by
  have h33 := lem33 hP hlazy hπ hpi0 ht hS
  have hphi_le := evoPhi_le_evoVarphi hP hlazy hπ hpi0 ht hS
  have hg_le := rateOfChange_le_one P hπ t
  have hdenom_pos : 0 < 1 - (1 / 2 : ℝ) * rateOfChange P π t := by linarith
  have hsq :
      ((1 / 2 : ℝ) * (rateOfChange P π t / (1 - (1 / 2 : ℝ) * rateOfChange P π t)) *
        evoPhi P π t S) ^ 2 ≤ (evoVarphi P π t S) ^ 2 :=
    pow_le_pow_left₀
      (mul_nonneg (stepCoeff_bounds hP hlazy hπ hpi0 ht).1 (evoPhi_nonneg hP hπ t S)) hphi_le 2
  have halg :
      (1 / 8 : ℝ) * (rateOfChange P π t ^ 2 / (1 - (1 / 2 : ℝ) * rateOfChange P π t) ^ 2) *
        (evoPhi P π t S) ^ 2 =
      ((1 / 2 : ℝ) * (rateOfChange P π t / (1 - (1 / 2 : ℝ) * rateOfChange P π t)) *
        evoPhi P π t S) ^ 2 / 2 := by
    field_simp [hdenom_pos.ne']; ring
  linarith

end GrowthEstimates

/-! ### 3. Transition Probability Representation via Evolving Sets -/

section TransitionRepresentation

variable {V : Type*}

/-- Representation of $t$-step transition probabilities via the evolving set process started from
$\{x\}$: $P^{0, t}(x, y) = \frac{\pi_t(y)}{\pi_0(x)} \mathbb{P}_{\{x\}, 0}(y \in S_t)$. -/
theorem Prop2 [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x)
    (t : ℕ) (x y : V) :
    inhomogTransition P 0 t x y =
      (π t y / π 0 x) * evoMeasure.real {ω | y ∈ evolvingSetProcess P π 0 {x} ω t} := by
  induction t generalizing y with
  | zero =>
    simp only [CharP.cast_eq_zero, inhomogTransition_self, evolvingSetProcess_zero,
      Finset.mem_singleton]
    have hpx : 0 < π 0 x := hpi0 x
    by_cases hxy : y = x
    · subst hxy; simp [measureReal_def, measure_univ, div_self hpx.ne']
    · have hxy' : x ≠ y := fun h ↦ hxy h.symm
      simp [hxy, hxy']
  | succ k ih =>
    have hpx : 0 < π 0 x := hpi0 x
    let S : (ℕ → ℝ) → Finset V := fun ω ↦ evolvingSetProcess P π 0 {x} ω k
    have hprob_split :
        evoMeasure.real {ω | y ∈ evolvingSetProcess P π 0 {x} ω (k + 1)} =
          ∑ T : Finset V, evoMeasure.real {ω | S ω = T} *
            unitUniform.real {u : ℝ | y ∈ evolvingSetStep P π k T u} := by
      have hmeas_y : MeasurableSet {ω : ℕ → ℝ | y ∈ evolvingSetProcess P π 0 {x} ω (k + 1)} :=
        evoFiltration.le (k + 1) _
          (measurableSet_evolvingSetProcess_pred P π 0 {x} (k + 1) {T : Finset V | y ∈ T})
      have heq :
          {ω : ℕ → ℝ | y ∈ evolvingSetProcess P π 0 {x} ω (k + 1)}.indicator (1 : (ℕ → ℝ) → ℝ) =
            (Set.univ : Set (ℕ → ℝ)).indicator (fun ω' ↦
              (fun T u ↦ {u' : ℝ | y ∈ evolvingSetStep P π k T u'}.indicator (1 : ℝ → ℝ) u)
                (evolvingSetProcess P π 0 {x} ω' k) (ω' (k + 1))) := by
        ext ω
        simp only [evolvingSetProcess_succ, Set.indicator_apply, Set.mem_univ, ↓reduceIte,
          Set.mem_ofPred_eq, mem_evolvingSetStep_iff, zero_add, Pi.one_apply]
      have hmeas_step : ∀ T : Finset V, MeasurableSet {u' : ℝ | y ∈ evolvingSetStep P π k T u'} :=
        fun T ↦ by rw [setOf_mem_evolvingSetStep]; exact measurableSet_Iic
      rw [← integral_indicator_one hmeas_y, heq,
        integral_indicator_comp_evolvingSet P π {x} k MeasurableSet.univ
          (fun T u ↦ {u' : ℝ | y ∈ evolvingSetStep P π k T u'}.indicator (1 : ℝ → ℝ) u)
          (fun T ↦ measurable_const.indicator (hmeas_step T))
          (fun T ↦ (integrable_const 1).indicator (hmeas_step T))]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Set.univ_inter, integral_indicator_one (hmeas_step T)]
    have hcast : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by omega
    have hmul_prob :
        π ((k + 1 : ℕ) : ℤ) y * evoMeasure.real {ω | y ∈ evolvingSetProcess P π 0 {x} ω (k + 1)} =
          ∑ z : V, evoMeasure.real {ω | z ∈ S ω} * π k z * P ((k + 1 : ℕ) : ℤ) z y := by
      rw [hprob_split, Finset.mul_sum]
      have hstep1 :
          (∑ T : Finset V, π ((k + 1 : ℕ) : ℤ) y *
              (evoMeasure.real {ω | S ω = T} *
                unitUniform.real {u : ℝ | y ∈ evolvingSetStep P π k T u})) =
            ∑ T : Finset V, evoMeasure.real {ω | S ω = T} * stationaryFlowPt P π k T y := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        have hmem := unitUniform_prob_mem_step hP hπ k T y
        rw [hcast] at hmem
        calc π ((k + 1 : ℕ) : ℤ) y *
              (evoMeasure.real {ω | S ω = T} *
                unitUniform.real {u : ℝ | y ∈ evolvingSetStep P π k T u})
            = evoMeasure.real {ω | S ω = T} *
                (unitUniform.real {u : ℝ | y ∈ evolvingSetStep P π k T u} *
                  π ((k + 1 : ℕ) : ℤ) y) := by ring
          _ = evoMeasure.real {ω | S ω = T} * stationaryFlowPt P π k T y := by rw [hmem]
      rw [hstep1,
        show (∑ T : Finset V, evoMeasure.real {ω | S ω = T} * stationaryFlowPt P π k T y) =
            ∑ z : V, (∑ T : Finset V,
              if z ∈ T then evoMeasure.real {ω | S ω = T} * (π k z * P ((k + 1 : ℕ) : ℤ) z y)
              else 0) from by
        simp_rw [show ∀ T : Finset V, evoMeasure.real {ω | S ω = T} * stationaryFlowPt P π k T y =
            ∑ z : V, if z ∈ T then
              evoMeasure.real {ω | S ω = T} * (π k z * P ((k + 1 : ℕ) : ℤ) z y) else 0 from
          fun T ↦ by
            rw [stationaryFlowPt_apply, hcast, Finset.mul_sum, ← Finset.sum_filter]
            exact Finset.sum_congr (by ext z; simp) fun _ _ ↦ rfl]
        exact Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hz_eq :
          (∑ T : Finset V,
              if z ∈ T then evoMeasure.real {ω | S ω = T} * (π k z * P ((k + 1 : ℕ) : ℤ) z y)
              else 0) =
            (∑ T : Finset V, if z ∈ T then evoMeasure.real {ω | S ω = T} else 0) *
              (π k z * P ((k + 1 : ℕ) : ℤ) z y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        split_ifs <;> simp
      have hz_prob :
          (∑ T : Finset V, if z ∈ T then evoMeasure.real {ω | S ω = T} else 0) =
            evoMeasure.real {ω | z ∈ S ω} := by
        have hunion : {ω : ℕ → ℝ | z ∈ S ω} =
            ⋃ T ∈ Finset.univ.filter (fun T : Finset V ↦ z ∈ T), {ω : ℕ → ℝ | S ω = T} := by
          ext ω; simp
        rw [← Finset.sum_filter, hunion]
        exact (measureReal_biUnion_finset (s := Finset.univ.filter fun T : Finset V ↦ z ∈ T)
          (fun T₁ _ T₂ _ hT ↦ Set.disjoint_left.mpr fun ω (ha : S ω = T₁) (hb : S ω = T₂) ↦
            hT (ha.symm.trans hb))
          (fun T _ ↦ evoFiltration.le k _
            (measurableSet_evolvingSetProcess_eq P π 0 {x} k T))).symm
      rw [hz_eq, hz_prob]; ring
    rw [← hcast, inhomogTransition_succ_right P (Int.natCast_nonneg k), Matrix.mul_apply]
    have hsum_IH :
        ∑ z : V, inhomogTransition P 0 k x z * P ((k : ℤ) + 1) z y =
          (π 0 x)⁻¹ * (π ((k + 1 : ℕ) : ℤ) y *
            evoMeasure.real {ω | y ∈ evolvingSetProcess P π 0 {x} ω (k + 1)}) := by
      rw [hmul_prob, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hpkz : 0 < π k z := pi_pos_of_pi_zero_pos hP hlazy hπ hpi0 (Int.natCast_nonneg k) z
      rw [ih z, hcast]; dsimp [S]; field_simp [hpx.ne', hpkz.ne']
    rw [hsum_IH, hcast]; ring

end TransitionRepresentation

end

end Papers.arxiv_2309_14790
