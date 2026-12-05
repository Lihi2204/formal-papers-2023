module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.PerfectMatchingODE

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Uniform
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Adaptive Perfect Matching Fiber Trends `(6)--(8)` and Theorem 4.1

Chernoff boundedness and exact fiber trend bounds `(6)--(8)`, application of the Differential
Equation Method (`differential_equation_method_maximal`) along `pmDeferredFiltration`, and
**Theorem 4.1** ($\tau_{\mathtt{PM}}(k) \le u_k + 10^{-5}$, $u_k \ge 1 / 2$) under standard Lean
axioms for *Power of $k$ Choices in the Semi-Random Graph Process* by Paweł Prałat and Harjas
Singh (`arXiv:2302.13330`).

## Main declarations

* `pmY`, `pmBeta`, `pmDelta`, `pmStepGood`, `pmGood`, `pmGood_compl_prob_le`,
  `pm_condExp_trend_bound`: Chernoff boundedness event and exact fiber trend bounds `(6)--(8)`.
* `semiRandomTau_nearPerfectMatchingProp_le`, `evenSemiRandomTau_perfectMatchingProp_le`:
  **Theorem 4.1** ($\tau_{\mathtt{PM}}(k) \le u_k + 10^{-5}$) for near-perfect matchings on all
  orders and perfect matchings on even orders.

## Source correspondence

Source file: `main.tex`:
* Section 4.1 (`\label{sec:pm_upperbound}`, lines 446--495, Theorem 4.1).

## Formalization Notes

* See `Papers.arxiv_2302_13330.Properties` regarding even-order parity for
  `perfectMatchingProp` (`semiRandomTau_perfectMatchingProp_eq_top` on unrestricted orders).
-/

public section

namespace Papers.arxiv_2302_13330

open Filter Graph MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### Section 3: Chernoff Boundedness and Exact Fiber Trends `(6)--(8)` -/

section FiberTrendsAndGoodEvent

/-- History-level `(X(t), R(t))` pair. -/
noncomputable def pmYHist {n : ℕ} : Fin 2 → ∀ t : ℕ, (Fin t → Fin n × Fin n) → ℝ
  | 0, _, hist => (pmX hist : ℝ)
  | 1, _, hist => (pmR hist : ℝ)

@[simp, grind =] theorem pmYHist_zero {n t : ℕ} (hist : Fin t → Fin n × Fin n) :
    pmYHist 0 t hist = (pmX hist : ℝ) := (rfl)
@[simp, grind =] theorem pmYHist_one {n t : ℕ} (hist : Fin t → Fin n × Fin n) :
    pmYHist 1 t hist = (pmR hist : ℝ) := (rfl)

/-- Trajectory-level `(X(t), R(t))` process on `ℕ → StepSample n k`. -/
noncomputable def pmY (n k : ℕ) : Fin 2 → ℕ → (ℕ → StepSample n k) → ℝ :=
  fun j t ω ↦ pmYHist j t (SemiRandomStrategy.trajEdgePrefix t ω)

@[simp, grind =] theorem pmY_zero {n k : ℕ} (t : ℕ) (ω : ℕ → StepSample n k) :
    pmY n k 0 t ω = (pmX (SemiRandomStrategy.trajEdgePrefix t ω) : ℝ) := (rfl)
@[simp, grind =] theorem pmY_one {n k : ℕ} (t : ℕ) (ω : ℕ → StepSample n k) :
    pmY n k 1 t ω = (pmR (SemiRandomStrategy.trajEdgePrefix t ω) : ℝ) := (rfl)

theorem stronglyAdapted_pmY (n k : ℕ) (j : Fin 2) :
    StronglyAdapted (pmDeferredFiltration n k) (pmY n k j) := by
  fin_cases j <;> [exact stronglyAdapted_pmX n k; exact stronglyAdapted_pmR n k]

theorem pmY_abs_step_le {n k : ℕ} (j : Fin 2) (t : ℕ) (ω : ℕ → StepSample n k) :
    |pmY n k j (t + 1) ω - pmY n k j t ω| ≤ n := by
  have hsn : SemiRandomStrategy.trajEdgePrefix (t + 1) ω =
      pmSnoc (SemiRandomStrategy.trajEdgePrefix t ω) (trajEdges ω t) :=
    funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
  fin_cases j <;> dsimp only [pmY, pmYHist] <;> rw [hsn]
  · rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · exact False.elim (Fin.elim0 (Nat.lt_one_iff.mp hn0 ▸ (ω 0).2.2))
    · have h0 : ∀ m (h : Fin m → Fin 1 × Fin 1), pmX h = 0 := fun m h ↦ by
        have hp := (pmStateInv_card_partition (pmStateOfHist_invariant h)).2.2.2.2.2.1
        rw [pmX_def] at hp ⊢; omega
      rw [h0 _ _, h0 _ _]; simp
    · exact (pmX_step_abs_le _ _).trans (by exact_mod_cast Nat.succ_le_of_lt hn2)
  · exact pmR_step_abs_le _ _

/-- Step bound `β(n) = (log n)^2`. -/
noncomputable def pmBeta (n : ℕ) : ℝ := (Real.log n) ^ 2
theorem pmBeta_def (n : ℕ) : pmBeta n = (Real.log n) ^ 2 := (rfl)

/-- Trend error bound `δ(n, ε) = 25 / (ε^2 n)`. -/
noncomputable def pmDelta (n : ℕ) (ε : ℝ) : ℝ := 25 / (ε ^ 2 * n)
theorem pmDelta_def (n : ℕ) (ε : ℝ) : pmDelta n ε = 25 / (ε ^ 2 * n) := (rfl)

/-- Single-step good event `|Y_j(t + 1) - Y_j(t)| ≤ (log n)^2` for `j ∈ {0, 1}`. -/
def pmStepGood (n k t : ℕ) : Set (ℕ → StepSample n k) :=
  {ω | ∀ j : Fin 2, |pmY n k j (t + 1) ω - pmY n k j t ω| ≤ pmBeta n}
@[simp, grind =] theorem pmStepGood_iff {n k t : ℕ} {ω : ℕ → StepSample n k} :
    ω ∈ pmStepGood n k t ↔ ∀ j : Fin 2, |pmY n k j (t + 1) ω - pmY n k j t ω| ≤ pmBeta n :=
  Iff.rfl

/-- Uniform good event up to `2 * n` inside `{X / n < 1 - ε / 3}`. -/
def pmGood (n k : ℕ) (ε : ℝ) : Set (ℕ → StepSample n k) :=
  {ω | ∀ t < 2 * n, (pmX (SemiRandomStrategy.trajEdgePrefix t ω) : ℝ) / n < 1 - ε / 3 →
    ω ∈ pmStepGood n k t}
theorem pmGood_iff {n k : ℕ} {ε : ℝ} {ω : ℕ → StepSample n k} :
    ω ∈ pmGood n k ε ↔ ∀ t < 2 * n,
      (pmX (SemiRandomStrategy.trajEdgePrefix t ω) : ℝ) / n < 1 - ε / 3 →
        ω ∈ pmStepGood n k t := Iff.rfl

theorem pmStepGood_measurable (n k t : ℕ) :
    MeasurableSet[(pmDeferredFiltration n k) (t + 1)] (pmStepGood n k t) := by
  rw [show pmStepGood n k t = ⋂ j : Fin 2,
      {ω | |pmY n k j (t + 1) ω - pmY n k j t ω| ≤ pmBeta n} from by ext ω; simp]
  exact MeasurableSet.iInter fun j ↦ measurableSet_le (continuous_abs.measurable.comp
    ((stronglyAdapted_pmY n k j (t + 1)).measurable.sub (((stronglyAdapted_pmY n k j t).mono
      ((pmDeferredFiltration n k).mono (Nat.le_succ t))).measurable))) measurable_const

theorem pmGood_subset_stepGood {n k t : ℕ} (hn : 1 ≤ n) {ε : ℝ} {ω : ℕ → StepSample n k}
    (hω : ω ∈ pmGood n k ε)
    (ht : (t : WithTop ℕ) < domainExitTime n (pmODEDomain ε) (pmY n k) ω) :
    ω ∈ pmStepGood n k t := by
  have hmem := (lt_domainExitTime_iff.mp ht) t le_rfl
  rw [scaledState_apply, pmODEDomain_iff] at hmem
  exact hω t (by exact_mod_cast (div_lt_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp hmem.2.1)
    hmem.2.2.2.1

theorem pm_fiber_bad_prob_le {n k : ℕ} [NeZero n] [NeZero k] {ε : ℝ}
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hlog : 28 ≤ Real.log n)
    (hlog2 : 27 / ε ≤ (Real.log n) ^ 2) {t : ℕ} (q : Quotient (pmDeferredSetoid n t))
    (hX : (pmX q.out : ℝ) / n < 1 - ε / 3) :
    (pmAdaptiveStrategy n k).trajMeasure.real (pmDeferredKey t ⁻¹' {q} ∩ (pmStepGood n k t)ᶜ) ≤
      (pmAdaptiveStrategy n k).trajMeasure.real (pmDeferredKey t ⁻¹' {q}) *
        (n : ℝ) ^ (-6 : ℝ) := by
  classical
  let S := pmAdaptiveStrategy n k
  by_cases hμq : S.trajMeasure (pmDeferredKey (n := n) (k := k) t ⁻¹' {q}) = 0
  · dsimp only [S] at hμq ⊢
    rw [Measure.real_def, Measure.real_def,
      measure_mono_null Set.inter_subset_left hμq, hμq, ENNReal.toReal_zero, zero_mul]
  let hist := q.out; let G := pmGreenFinset (pmStateOfHist hist)
  let U := pmUnsatFinset (pmStateOfHist hist)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hpart := pmStateInv_card_partition (pmStateOfHist_invariant hist)
  have hU_gt : (ε / 3) * n < (U.card : ℝ) := by
    have := (div_lt_iff₀ hn_pos).mp hX
    have : (U.card : ℝ) = n - pmX hist := by rw [hpart.1, Nat.cast_sub hpart.2.2.2.2.2.1]
    linarith
  have hU_ne : U.Nonempty := Finset.card_pos.mp
    (by exact_mod_cast (by positivity : (0 : ℝ) < (ε / 3) * n).trans hU_gt)
  have hG_le : (G.card : ℝ) ≤ n := by rw [hpart.2.2.1]; exact_mod_cast (by omega : pmR hist ≤ n)
  have hU_le : (U.card : ℝ) ≤ n := by rw [hpart.1]; exact_mod_cast Nat.sub_le n (pmX hist)
  let μ₀ := 3 / ε; let t₀ := (Real.log n) ^ 2 / 3
  have hμ₀_bd : (G.card : ℝ) / U.card ≤ μ₀ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hU_ne.card_pos)]
    exact hG_le.trans ((show (n : ℝ) = (3 / ε) * ((ε / 3) * n) by
      field_simp [hε0.ne']).trans_le (mul_le_mul_of_nonneg_left hU_gt.le (by positivity)))
  have hβ_ge : 2 * (μ₀ + t₀) + 1 ≤ pmBeta n := by
    have h3e : 3 ≤ 9 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    rw [pmBeta_def, show 2 * (μ₀ + t₀) + 1 = (18 / ε + 3) / 3 + (2 / 3) * (Real.log n) ^ 2 by
      dsimp [μ₀, t₀]; ring]
    linarith [show 18 / ε + 3 ≤ (Real.log n) ^ 2 by linarith [show 27 / ε = 18 / ε + 9 / ε by ring]]
  have h2_le : 2 ≤ pmBeta n := by rw [pmBeta_def]; nlinarith
  have hexp_le : Real.exp (-t₀ ^ 2 / (2 * (μ₀ + t₀ / 3))) ≤ (n : ℝ) ^ (-7 : ℝ) := by
    have hμ_t : μ₀ ≤ t₀ / 3 := by dsimp [μ₀, t₀]; linarith [show 3 / ε = (27 / ε) / 9 by ring]
    have hnum_le : 7 * Real.log n ≤ t₀ ^ 2 / (2 * (μ₀ + t₀ / 3)) := by
      rw [le_div_iff₀ (by positivity)]
      have ht₀ : 0 ≤ t₀ := by dsimp [t₀]; positivity
      nlinarith [show 7 * Real.log n ≤ (3 / 4) * t₀ by dsimp [t₀]; nlinarith]
    calc Real.exp (-t₀ ^ 2 / (2 * (μ₀ + t₀ / 3)))
        ≤ Real.exp (-(7 * Real.log n)) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      _ = (n : ℝ) ^ (-7 : ℝ) := by
          rw [Real.rpow_def_of_pos hn_pos, show Real.log n * (-7 : ℝ) = -(7 * Real.log n) by ring]
  have hbad_n : ((Finset.univ.filter fun f : G → U ↦
      ∃ v ∈ U, μ₀ + t₀ ≤ (pmHits f v : ℝ)).card : ℝ) / (Fintype.card (G → U) : ℝ) ≤
      (n : ℝ) ^ (-6 : ℝ) := (pm_badTargets_card_le G U hU_ne hμ₀_bd (by positivity)).trans
    ((mul_le_mul hU_le hexp_le (by positivity) (by positivity)).trans_eq (by
      rw [show (n : ℝ) * (n : ℝ) ^ (-7 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-7 : ℝ) by simp,
        ← Real.rpow_add hn_pos]; norm_num))
  let g : (Fin (t + 1) → Fin n × Fin n) → ℝ := fun h1 ↦
    if ∀ j : Fin 2, |pmYHist j (t + 1) h1 - pmYHist j t (fun s ↦ h1 s.castSucc)| ≤ pmBeta n
    then 0 else 1
  have hint_lhs : ∫ ω in pmDeferredKey (n := n) (k := k) t ⁻¹' {q},
      g (SemiRandomStrategy.trajEdgePrefix (t + 1) ω) ∂S.trajMeasure =
      S.trajMeasure.real (pmDeferredKey t ⁻¹' {q} ∩ (pmStepGood n k t)ᶜ) := by
    have hind : (fun ω ↦ g (SemiRandomStrategy.trajEdgePrefix (t + 1) ω)) =
        (pmStepGood n k t)ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      have hc : (∀ j : Fin 2, |pmYHist j (t + 1) (SemiRandomStrategy.trajEdgePrefix (t + 1) ω) -
          pmYHist j t (fun s ↦ SemiRandomStrategy.trajEdgePrefix (t + 1) ω s.castSucc)| ≤
          pmBeta n) ↔ ω ∈ pmStepGood n k t := by
        rw [show (fun s : Fin t ↦ SemiRandomStrategy.trajEdgePrefix (t + 1) ω s.castSucc) =
          SemiRandomStrategy.trajEdgePrefix t ω from funext fun _ ↦ by simp]; exact Iff.rfl
      dsimp only [g]; by_cases h1 : ω ∈ pmStepGood n k t
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn (hc.mpr h1)).elim,
          Set.indicator_of_notMem (not_not.mpr h1)]
      · rw [ite_eq_right_iff.mpr fun hp ↦ (h1 (hc.mp hp)).elim, Set.indicator_of_mem h1]
    rw [hind, setIntegral_indicator ((pmDeferredFiltration n k).le (t + 1) _
      (pmStepGood_measurable n k t).compl), setIntegral_const, smul_eq_mul, mul_one]
  have hone_le : ∀ f : G → U, S.oneStepExp g ((pmFiberEquiv hist).symm f).1 ≤
      if ∃ v ∈ U, μ₀ + t₀ ≤ (pmHits f v : ℝ) then 1 else 0 := fun f ↦ by
    by_cases hbad : ∃ v ∈ U, μ₀ + t₀ ≤ (pmHits f v : ℝ)
    · simp only [hbad, ↓reduceIte, SemiRandomStrategy.oneStepExp_def]
      have hpmf1 : ∀ sq : Fin k → Fin n,
          ∑ iv : Fin k × Fin n, (S.choose t ((pmFiberEquiv hist).symm f).1 sq iv).toReal = 1 :=
        fun sq ↦ by
          have hts := (S.choose t ((pmFiberEquiv hist).symm f).1 sq).tsum_coe
          rw [tsum_fintype] at hts
          rw [← ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, hts, ENNReal.toReal_one]
      refine (Finset.sum_le_sum fun sq _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun iv _ ↦
        mul_le_of_le_one_right ENNReal.toReal_nonneg (by dsimp [g]; split_ifs <;> norm_num))
        (by positivity)).trans_eq ?_
      simp_rw [hpmf1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_inv_cancel₀ (pow_ne_zero k hn_pos.ne')
    · simp only [hbad, ↓reduceIte, SemiRandomStrategy.oneStepExp_def]; push Not at hbad
      refine Finset.sum_nonpos fun sq _ ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Finset.sum_nonpos fun iv _ ↦ mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg ?_)
      have hg0 : g (pmSnoc ((pmFiberEquiv hist).symm f).1 (sq iv.1, iv.2)) = 0 := by
        dsimp [g]; rw [ite_eq_left_iff]; intro hnot; exfalso; apply hnot; intro j
        rw [show (fun s : Fin t ↦ (pmSnoc ((pmFiberEquiv hist).symm f).1
          (sq iv.1, iv.2)) s.castSucc) = ((pmFiberEquiv hist).symm f).1 from funext fun _ ↦ by simp]
        fin_cases j
        · exact (pmX_step_abs_le _ _).trans h2_le
        · exact (pmR_step_abs_le_of_hitCount_le hist f (by positivity)
            (fun v hv ↦ (hbad v hv).le) _).trans hβ_ge
      rw [hg0]
  have hfib := pmFiber_integral_eq_sum q hμq g; dsimp only at hfib; rw [hint_lhs] at hfib
  have hpos : 0 < (pmAdaptiveStrategy n k).trajMeasure.real (pmDeferredKey t ⁻¹' {q}) :=
    ENNReal.toReal_pos hμq (measure_ne_top _ _)
  rw [← inv_mul_le_iff₀ hpos, hfib]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ hone_le f)
    (by positivity)).trans ((?_ : _ = _).le.trans hbad_n)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul]

theorem pmGood_compl_prob_le {n k : ℕ} [NeZero n] [NeZero k] (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hlog : 28 ≤ Real.log n)
    (hlog2 : 27 / ε ≤ (Real.log n) ^ 2) :
    (pmAdaptiveStrategy n k).trajMeasure.real (pmGood n k ε)ᶜ ≤ (n : ℝ) ^ (-2 : ℝ) := by
  classical
  let S := pmAdaptiveStrategy n k
  let Qgood (t : ℕ) := Finset.univ.filter fun q : Quotient (pmDeferredSetoid n t) ↦
    (pmX q.out : ℝ) / n < 1 - ε / 3
  have hsub : (pmGood n k ε)ᶜ ⊆ ⋃ t ∈ Finset.range (2 * n), ⋃ q ∈ Qgood t,
      (pmDeferredKey (n := n) (k := k) t ⁻¹' {q} ∩ (pmStepGood n k t)ᶜ) := by
    rintro ω hω; simp only [pmGood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨t, ht, hX, hbad⟩ := hω
    exact Set.mem_biUnion (Finset.mem_range.mpr ht) (Set.mem_biUnion (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [pmDeferredEquiv_pmX_eq (pmDeferredKey_out_equiv ω)] using hX⟩)
      ⟨rfl, hbad⟩)
  have ht_bd (t : ℕ) : S.trajMeasure.real (⋃ q ∈ Qgood t,
      (pmDeferredKey (n := n) (k := k) t ⁻¹' {q} ∩ (pmStepGood n k t)ᶜ)) ≤
      (n : ℝ) ^ (-6 : ℝ) := by
    have hsum1 : ∑ q ∈ Qgood t,
        S.trajMeasure.real (pmDeferredKey (n := n) (k := k) t ⁻¹' {q} ∩ (pmStepGood n k t)ᶜ) ≤
        (∑ q ∈ Qgood t, S.trajMeasure.real (pmDeferredKey t ⁻¹' {q})) * (n : ℝ) ^ (-6 : ℝ) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun q hq ↦
        pm_fiber_bad_prob_le hε0 hε_le hlog hlog2 q (Finset.mem_filter.mp hq).2
    have hsum2 : (∑ q ∈ Qgood t, S.trajMeasure.real (pmDeferredKey t ⁻¹' {q})) ≤ 1 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ by positivity).trans_eq ?_
      have huni : S.trajMeasure (⋃ q ∈ (Finset.univ : Finset (Quotient (pmDeferredSetoid n t))),
          pmDeferredKey (n := n) (k := k) t ⁻¹' {q}) =
          ∑ q : Quotient (pmDeferredSetoid n t), S.trajMeasure (pmDeferredKey t ⁻¹' {q}) :=
        measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
          hne (h1.symm.trans h2))
          (fun _ _ ↦ MeasurableSet.of_discrete.preimage (measurable_pmDeferredKey t))
      simp_rw [Measure.real_def]
      rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, ← huni,
        show (⋃ q ∈ (Finset.univ : Finset (Quotient (pmDeferredSetoid n t))),
          pmDeferredKey (n := n) (k := k) t ⁻¹' {q}) = Set.univ from by ext ω; simp,
        measure_univ, ENNReal.toReal_one]
    exact (measureReal_biUnion_finset_le _ _).trans
      (hsum1.trans ((mul_le_mul_of_nonneg_right hsum2 (by positivity)).trans_eq (one_mul _)))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  calc S.trajMeasure.real (pmGood n k ε)ᶜ
      ≤ ∑ t ∈ Finset.range (2 * n), S.trajMeasure.real (⋃ q ∈ Qgood t,
          (pmDeferredKey (n := n) (k := k) t ⁻¹' {q} ∩ (pmStepGood n k t)ᶜ)) :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ (2 * (n : ℝ)) * (n : ℝ) ^ (-6 : ℝ) := (Finset.sum_le_sum fun t _ ↦ ht_bd t).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat])
    _ ≤ ((n : ℝ) ^ (2 : ℝ)) * (n : ℝ) ^ (-6 : ℝ) := by
        gcongr; rw [Real.rpow_two]; nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    _ = (n : ℝ) ^ (-4 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    _ ≤ (n : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)

private lemma mem_pmUnsat_iff {n : ℕ} (st : PMState n) (v : Fin n) :
    v ∈ pmUnsatFinset st ↔ pmIsUnsat st v = true := by
  rw [mem_pmUnsatFinset, pmIsUnsat_def, Bool.not_eq_true', decide_eq_false_iff_not]

private lemma pm_hitCount_sum_eq_card {n : ℕ} (G U : Finset (Fin n)) (f : G → U) :
    ∑ v ∈ U, (pmHits f v : ℝ) = (G.card : ℝ) := by
  simp_rw [pmHits_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]; rw [Finset.sum_comm]
  have h1 : ∀ g ∈ G.attach, ∑ v ∈ U, (if (f g).1 = v then (1 : ℝ) else 0) = 1 := fun g _ ↦
    (Finset.sum_eq_single (f g).1 (fun _ _ h ↦ by simp [h.symm]) (fun hm ↦ absurd (f g).2 hm)).trans
      (by simp)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one]

private lemma pm_sum_step_split {n : ℕ} (G U : Finset (Fin n)) (f : G → U) (j : Fin 2)
    {y : Fin n} (hy : y ∈ U) (c : ℝ) (dx dr : Fin n → ℝ) (hxy : dx y = 0) (hry : dr y = c)
    (hne : ∀ v ∈ U, v ≠ y → dx v = 2 ∧ dr v = -((pmHits f y : ℝ) + pmHits f v)) :
    ∑ v ∈ U, (if j = 0 then dx v else dr v) =
      if j = 0 then 2 * ((U.card : ℝ) - 1)
      else c + (2 - (U.card : ℝ)) * (pmHits f y : ℝ) - (G.card : ℝ) := by
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [↓reduceIte]
    rw [Finset.sum_congr rfl fun v hv ↦ (by
        by_cases h : v = y <;> simp [h, hxy, fun h' ↦ (hne v hv h').1] :
        dx v = 2 - if v = y then 2 else 0),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
    simp [hy]; ring
  · simp only [Fin.reduceEq, ↓reduceIte]; let hyc : ℝ := (pmHits f y : ℝ)
    rw [Finset.sum_congr rfl fun v hv ↦ (by
        by_cases h : v = y
        · subst h; simp only [↓reduceIte, hry, hyc]; ring
        · simp only [h, ↓reduceIte, (hne v hv h).2, hyc]; ring :
        dr v = (if v = y then c + 2 * hyc else 0) - (hyc + pmHits f v)),
      Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hy h,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, pm_hitCount_sum_eq_card]; ring

private lemma avg_hitCount_eval {n : ℕ} (G U : Finset (Fin n)) (φ : (G → U) → U) :
    ((Fintype.card (G → U) : ℝ))⁻¹ * ∑ f : G → U, (pmHits f (φ f).1 : ℝ) =
      ∑ g : G, ((Fintype.card (G → U) : ℝ))⁻¹ *
        ∑ f : G → U, (if f g = φ f then (1 : ℝ) else 0) := by
  simp_rw [show ∀ f : G → U, (pmHits f (φ f).1 : ℝ) = ∑ g : G, if f g = φ f then (1 : ℝ) else 0
    from fun f ↦ by
      rw [pmHits_def, Finset.card_filter, ← Finset.univ_eq_attach]; push_cast
      exact Finset.sum_congr rfl fun g _ ↦ by simp only [Subtype.ext_iff]]
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma sum_pmHits_const {n : ℕ} (G U : Finset (Fin n)) (u₀ : U) :
    ∑ f : G → U, (pmHits f u₀.1 : ℝ) = Fintype.card (G → U) * ((G.card : ℝ) / U.card) := by
  classical
  have _ : Nonempty U := ⟨u₀⟩
  have hF : (Fintype.card (G → U) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg : ((Fintype.card (G → U) : ℝ))⁻¹ * ∑ f : G → U, (pmHits f u₀.1 : ℝ) =
      (G.card : ℝ) / U.card := by
    rw [avg_hitCount_eval G U (fun _ ↦ u₀)]
    simp_rw [fun g : G ↦ (avg_fiber_indicator_eq g (fun _ ↦ u₀) (fun _ _ ↦ rfl)).trans
        (by rw [Fintype.card_coe]),
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, div_eq_mul_inv]
  rw [← havg, ← mul_assoc, mul_inv_cancel₀ hF, one_mul]

private lemma sum_pmHits_coord {n : ℕ} (G U : Finset (Fin n)) [Nonempty U] (g₀ : G) :
    ∑ f : G → U, (pmHits f (f g₀).1 : ℝ) =
      Fintype.card (G → U) * (1 + ((G.card : ℝ) - 1) / U.card) := by
  classical
  have hF : (Fintype.card (G → U) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hUc : (U.card : ℝ) ≠ 0 := by
    rw [← Fintype.card_coe]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg : ((Fintype.card (G → U) : ℝ))⁻¹ * ∑ f : G → U, (pmHits f (f g₀).1 : ℝ) =
      1 + ((G.card : ℝ) - 1) / U.card := by
    rw [avg_hitCount_eval G U (fun f' ↦ f' g₀), Finset.sum_congr rfl fun g _ ↦ (by
        split_ifs with h
        · subst h; simp [Finset.sum_const, inv_mul_cancel₀ (pow_ne_zero G.card hUc)]
        · simpa [Fintype.card_coe] using avg_fiber_indicator_eq (U := U) g (fun f' ↦ f' g₀)
            (fun f' _ ↦ by simp [Function.update_of_ne (Ne.symm h)]) :
        ((Fintype.card (G → U) : ℝ))⁻¹ * ∑ f : G → U, (if f g = f g₀ then (1 : ℝ) else 0) =
          if g = g₀ then 1 else (U.card : ℝ)⁻¹)]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      show Finset.univ.filter (fun g : G ↦ g = g₀) = {g₀} from by ext; simp,
      Finset.card_singleton, one_nsmul, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.mpr ⟨g₀.1, g₀.2⟩), Nat.cast_one, div_eq_mul_inv]
  rw [← havg, ← mul_assoc, mul_inv_cancel₀ hF, one_mul]

private lemma pm_sum_uniformCirclePMF {n k : ℕ} (i₀ : Fin k)
    {U : Finset (Fin n)} (hU : U.Nonempty) (φ : Fin k × Fin n → ℝ) :
    ∑ iv : Fin k × Fin n, (uniformCirclePMF i₀ U hU iv).toReal * φ iv =
      (U.card : ℝ)⁻¹ * ∑ v ∈ U, φ (i₀, v) := by
  simp_rw [fun iv : Fin k × Fin n ↦ (by
      rw [uniformCirclePMF_apply]; split_ifs with h
      · rw [show iv = (i₀, iv.2) from Prod.ext h.1 rfl]; simp
      · simp :
      (uniformCirclePMF i₀ U hU iv).toReal * φ iv =
        if iv.1 = i₀ ∧ iv.2 ∈ U then (U.card : ℝ)⁻¹ * φ (i₀, iv.2) else 0),
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hne])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim), Finset.mul_sum]
  simp only [true_and, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma pm_choose_fiber_eq {n k t : ℕ} [NeZero k] (hist : Fin t → Fin n × Fin n)
    (f : pmG hist → pmU hist) (sq : Fin k → Fin n) :
    (pmAdaptiveStrategy n k).choose t (pmFib hist f) sq = pmAdaptiveChoose n k t hist sq := by
  rw [pmAdaptiveStrategy_choose]
  exact pmAdaptiveChoose_eq_of_state_eq (pmDeferredEquiv_pairs_eq ((pmFiberEquiv hist).symm f).2)
    (pmDeferredEquiv_greenRound_eq ((pmFiberEquiv hist).symm f).2) sq

private lemma finRange_find?_some {k : ℕ} (p : Fin k → Bool) (h : ∃ i, p i = true) :
    ∃ i₀, (List.finRange k).find? p = some i₀ ∧ p i₀ = true := by
  cases hf : (List.finRange k).find? p with
  | none => exact absurd h (not_exists.mpr fun i ↦ List.find?_eq_none.mp hf i (List.mem_finRange i))
  | some i₀ => exact ⟨i₀, rfl, List.find?_some hf⟩

private lemma pm_fiber_step_avg_of_uniform {n k t : ℕ} [NeZero k]
    (hist : Fin t → Fin n × Fin n) (hU : (pmU hist).Nonempty) (i₀ : Fin k) (j : Fin 2)
    (sq : Fin k → Fin n) (hch : pmAdaptiveChoose n k t hist sq = uniformCirclePMF i₀ (pmU hist) hU)
    (val : (pmG hist → pmU hist) → ℝ)
    (hstep : ∀ f, ∑ v ∈ pmU hist,
      (if j = 0 then (pmX (pmSnoc (pmFib hist f) (sq i₀, v)) : ℝ) - pmX hist
      else (pmR (pmSnoc (pmFib hist f) (sq i₀, v)) : ℝ) - pmR hist) = val f) :
    ((Fintype.card (pmG hist → pmU hist) : ℝ))⁻¹ * ∑ f : pmG hist → pmU hist,
      ∑ iv : Fin k × Fin n, ((pmAdaptiveStrategy n k).choose t (pmFib hist f) sq iv).toReal *
        (pmYHist j (t + 1) (pmSnoc (pmFib hist f) (sq iv.1, iv.2)) - pmYHist j t hist) =
      ((pmU hist).card : ℝ)⁻¹ * (((Fintype.card (pmG hist → pmU hist) : ℝ))⁻¹ * ∑ f, val f) := by
  have hy : ∀ h1 : Fin (t + 1) → Fin n × Fin n, pmYHist j (t + 1) h1 - pmYHist j t hist =
      if j = 0 then (pmX h1 : ℝ) - pmX hist else (pmR h1 : ℝ) - pmR hist := fun _ ↦ by
    fin_cases j <;> rfl
  simp_rw [pm_choose_fiber_eq, hch, pm_sum_uniformCirclePMF, hy, hstep, ← Finset.mul_sum]; ring

private lemma pm_fiber_step_avg {n k t : ℕ} [NeZero k]
    (hist : Fin t → Fin n × Fin n) (hU : (pmU hist).Nonempty) (j : Fin 2) (sq : Fin k → Fin n) :
    let st := pmStateOfHist hist; let G := pmG hist; let U := pmU hist
    ((Fintype.card (G → U) : ℝ))⁻¹ * ∑ f : G → U, ∑ iv : Fin k × Fin n,
        ((pmAdaptiveStrategy n k).choose t (pmFib hist f) sq iv).toReal *
          (pmYHist j (t + 1) (pmSnoc (pmFib hist f) (sq iv.1, iv.2)) - pmYHist j t hist) =
      if ∃ i, pmIsUnsat st (sq i) = true then
        (if j = 0 then 2 * (1 - (U.card : ℝ)⁻¹)
        else -2 * (G.card : ℝ) / U.card + 2 * (G.card : ℝ) / (U.card : ℝ) ^ 2)
      else if ∃ i, pmIsRed st (sq i) = true then
        (if j = 0 then 2 * (1 - (U.card : ℝ)⁻¹)
        else -1 - 2 * (G.card : ℝ) / U.card + 2 / U.card +
          2 * ((G.card : ℝ) - 1) / (U.card : ℝ) ^ 2)
      else if ∃ i, pmIsUncol st (sq i) = true then (if j = 0 then 0 else 1)
      else 0 := by
  classical
  dsimp only
  let _ : Nonempty (pmU hist) := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  have hU_pos : (0 : ℝ) < (pmU hist).card := Nat.cast_pos.mpr hU.card_pos
  have hF : (Fintype.card (pmG hist → pmU hist) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hA : ∃ i, pmIsUnsat (pmStateOfHist hist) (sq i) = true
  · simp only [hA, ↓reduceIte]; obtain ⟨i₀, hfA, hi₀⟩ := finRange_find?_some _ hA
    have hu₀ : sq i₀ ∈ pmU hist := (mem_pmUnsat_iff _ _).mpr hi₀
    have hch : pmAdaptiveChoose n k t hist sq = uniformCirclePMF i₀ (pmU hist) hU := by
      rw [pmAdaptiveChoose_def, hfA]; dsimp only; split_ifs with h' <;> [rfl; exact absurd hU h']
    rw [pm_fiber_step_avg_of_uniform hist hU i₀ j sq hch _ fun f ↦ by
      have ha := fun v ↦ (pm_snoc_step_formula hist f (sq i₀, v)).1 hi₀
      exact pm_sum_step_split (pmG hist) (pmU hist) f j hu₀ 0 _ _
        (by rw [((ha (sq i₀)).2 (by simp)).1, sub_self])
        (by rw [((ha (sq i₀)).2 (by simp)).2, sub_self]) fun v hv hne ↦ by
          obtain ⟨hx, hr⟩ := (ha v).1 ⟨(mem_pmUnsat_iff _ v).mp hv, hne⟩
          have hx' : (pmX (pmSnoc (pmFib hist f) (sq i₀, v)) : ℝ) = (pmX hist : ℝ) + 2 := by
            exact_mod_cast hx
          have hr' : (pmR (pmSnoc (pmFib hist f) (sq i₀, v)) : ℝ) + (pmHits f (sq i₀) : ℝ) +
              (pmHits f v : ℝ) = (pmR hist : ℝ) := by exact_mod_cast hr
          exact ⟨by linarith, by linarith⟩]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hF, hU_pos.ne']
    · simp only [Fin.reduceEq, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, zero_add]
      rw [← Finset.mul_sum, sum_pmHits_const (pmG hist) (pmU hist) ⟨sq i₀, hu₀⟩]
      field_simp [hF, hU_pos.ne']; ring
  · have hAf : ∀ i, pmIsUnsat (pmStateOfHist hist) (sq i) = false :=
      fun i ↦ Bool.eq_false_iff.mpr fun h ↦ hA ⟨i, h⟩
    by_cases hB : ∃ i, pmIsRed (pmStateOfHist hist) (sq i) = true
    · simp only [hA, hB, ↓reduceIte]; obtain ⟨i₀, hfB, hi₀R⟩ := finRange_find?_some _ hB
      cases hm : pmMate (pmStateOfHist hist).pairs (sq i₀) with
      | none => rw [pmIsRed_def, hm] at hi₀R; cases hi₀R
      | some x =>
        let g₀ : pmG hist := ⟨x, (mem_pmGreenFinset _ x).mpr
          (by simpa [pmIsRed_def, hm, pmIsGreen_def] using hi₀R)⟩
        have hch : pmAdaptiveChoose n k t hist sq = uniformCirclePMF i₀ (pmU hist) hU := by
          rw [pmAdaptiveChoose_def, List.find?_eq_none.mpr fun i _ ↦ by simpa using hAf i, hfB]
          dsimp only; split_ifs with h' <;> [rfl; exact absurd hU h']
        rw [pm_fiber_step_avg_of_uniform hist hU i₀ j sq hch _ fun f ↦ by
          have hbf (v : Fin n) :
              (pmIsUnsat (pmStateOfHist hist) v = true ∧ v ≠ (f g₀).1 →
                pmX (pmSnoc (pmFib hist f) (sq i₀, v)) = pmX hist + 2 ∧
                pmR (pmSnoc (pmFib hist f) (sq i₀, v)) + pmHits f (f g₀).1 +
                  pmHits f v = pmR hist) ∧
              (¬ (pmIsUnsat (pmStateOfHist hist) v = true ∧ v ≠ (f g₀).1) →
                pmX (pmSnoc (pmFib hist f) (sq i₀, v)) = pmX hist ∧
                pmR (pmSnoc (pmFib hist f) (sq i₀, v)) + 1 = pmR hist) := by
            obtain ⟨x', hmx', _, hb1, hb2⟩ :=
              (pm_snoc_step_formula hist f (sq i₀, v)).2.1 (hAf i₀) hi₀R
            obtain rfl : x' = x := Option.some.inj (hm.symm.trans hmx').symm; exact ⟨hb1, hb2⟩
          exact pm_sum_step_split (pmG hist) (pmU hist) f j (f g₀).2 (-1) _ _
            (by rw [((hbf (f g₀).1).2 (by simp)).1, sub_self])
            (by have hr : (pmR (pmSnoc (pmFib hist f) (sq i₀, (f g₀).1)) : ℝ) + 1 =
                    (pmR hist : ℝ) := by exact_mod_cast ((hbf (f g₀).1).2 (by simp)).2
                linarith)
            fun v hv hne ↦ by
              obtain ⟨hx, hr⟩ := (hbf v).1 ⟨(mem_pmUnsat_iff _ v).mp hv, hne⟩
              have hx' : (pmX (pmSnoc (pmFib hist f) (sq i₀, v)) : ℝ) = (pmX hist : ℝ) + 2 := by
                exact_mod_cast hx
              have hr' : (pmR (pmSnoc (pmFib hist f) (sq i₀, v)) : ℝ) + (pmHits f (f g₀).1 : ℝ) +
                  (pmHits f v : ℝ) = (pmR hist : ℝ) := by exact_mod_cast hr
              exact ⟨by linarith, by linarith⟩]
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
        · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hF, hU_pos.ne']
        · simp only [Fin.reduceEq, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.mul_sum, sum_pmHits_coord (pmG hist) (pmU hist) g₀]
          field_simp [hF, hU_pos.ne']; ring
    · have hBf : ∀ i, pmIsRed (pmStateOfHist hist) (sq i) = false :=
        fun i ↦ Bool.eq_false_iff.mpr fun h ↦ hB ⟨i, h⟩
      by_cases hC : ∃ i, pmIsUncol (pmStateOfHist hist) (sq i) = true
      · simp only [hA, hB, hC, ↓reduceIte]; obtain ⟨i₀, hfC, hi₀C⟩ := finRange_find?_some _ hC
        have hch : pmAdaptiveChoose n k t hist sq = uniformCirclePMF i₀ (pmU hist) hU := by
          rw [pmAdaptiveChoose_def, List.find?_eq_none.mpr fun i _ ↦ by simpa using hAf i,
            List.find?_eq_none.mpr fun i _ ↦ by simpa using hBf i, hfC]
          dsimp only; split_ifs with h' <;> [rfl; exact absurd hU h']
        rw [pm_fiber_step_avg_of_uniform hist hU i₀ j sq hch
            (fun _ ↦ if j = 0 then (0 : ℝ) else (pmU hist).card) fun f ↦ by
          have hc := fun v ↦
            (pm_snoc_step_formula hist f (sq i₀, v)).2.2.1 (hAf i₀) (hBf i₀) hi₀C
          rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
          · simp only [↓reduceIte]; exact Finset.sum_eq_zero fun v hv ↦ by
              rw [((hc v).1 ((mem_pmUnsat_iff _ v).mp hv)).1, sub_self]
          · simp only [Fin.reduceEq, ↓reduceIte]
            exact (Finset.sum_congr rfl fun v hv ↦ (by
              have h0 : (pmR (pmSnoc (pmFib hist f) (sq i₀, v)) : ℝ) = (pmR hist : ℝ) + 1 := by
                exact_mod_cast ((hc v).1 ((mem_pmUnsat_iff _ v).mp hv)).2
              linarith : (pmR (pmSnoc (pmFib hist f) (sq i₀, v)) : ℝ) - pmR hist = 1)).trans
              (by simp)]
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
        · simp
        · simp only [Fin.reduceEq, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hF, hU_pos.ne']
      · simp only [hA, hB, hC, ↓reduceIte]
        have hCf : ∀ i, pmIsUncol (pmStateOfHist hist) (sq i) = false :=
          fun i ↦ Bool.eq_false_iff.mpr fun h ↦ hC ⟨i, h⟩
        simp_rw [pm_choose_fiber_eq, pmAdaptiveChoose_def]
        rw [List.find?_eq_none.mpr fun i _ ↦ by simpa using hAf i,
          List.find?_eq_none.mpr fun i _ ↦ by simpa using hBf i,
          List.find?_eq_none.mpr fun i _ ↦ by simpa using hCf i]; dsimp only
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun f _ ↦ ?_)
        have h0k : (0 : Fin k) = ⟨0, NeZero.pos k⟩ := rfl
        rw [Finset.sum_eq_single ((0 : Fin k), sq 0)
          (fun iv _ hiv ↦ by simp [PMF.pure_apply, ← h0k, hiv])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp only [PMF.pure_apply, ← h0k, ↓reduceIte, ENNReal.toReal_one, one_mul]
        have hd := (pm_snoc_step_formula hist f (sq 0, sq 0)).2.2.2 (hAf 0) (hBf 0) (hCf 0)
        fin_cases j <;> simp [hd.1, hd.2]

private lemma card_piFinset_const_div_pow {n k : ℕ} (A : Finset (Fin n)) :
    ((Fintype.piFinset fun _ : Fin k ↦ A).card : ℝ) / (n : ℝ) ^ k = ((A.card : ℝ) / n) ^ k := by
  rw [Fintype.card_piFinset_const, Nat.cast_pow, div_pow]

theorem pm_fiber_avg_trend {n k t : ℕ} [NeZero n] [NeZero k] {ε : ℝ}
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hist : Fin t → Fin n × Fin n)
    (hX : (pmX hist : ℝ) / n < 1 - ε / 3) (j : Fin 2) :
    let st := pmStateOfHist hist
    let G := pmGreenFinset st; let U := pmUnsatFinset st
    |((Fintype.card (G → U) : ℝ))⁻¹ * ∑ f : G → U,
        (pmAdaptiveStrategy n k).oneStepExp
          (fun h1 ↦ pmYHist j (t + 1) h1 - pmYHist j t hist) ((pmFiberEquiv hist).symm f).1 -
        pmODEField k j ((t : ℝ) / n, fun i ↦ pmYHist i t hist / n)| ≤ 24 / (ε ^ 2 * n) := by
  classical
  dsimp only; set st := pmStateOfHist hist
  set G := pmGreenFinset st; set U := pmUnsatFinset st
  let S := pmAdaptiveStrategy n k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨hUc, _, hGc, hNc, _, hXn, hcov, _, hUN, hUG, hRN, hRG, hNG⟩ :=
    pmStateInv_card_partition (pmStateOfHist_invariant hist)
  have hmemU : ∀ v, v ∈ U ↔ pmIsUnsat st v = true := mem_pmUnsat_iff st
  have hmemG : ∀ v, v ∈ G ↔ pmIsGreen st v = true := fun v ↦ by
    rw [mem_pmGreenFinset, pmIsGreen_def]
  have hU_gt : (ε / 3) * n < (U.card : ℝ) := by
    have := (div_lt_iff₀ hn_pos).mp hX
    have : (U.card : ℝ) = n - pmX hist := by rw [hUc, Nat.cast_sub hXn]
    linarith
  have hU_pos : (0 : ℝ) < U.card := (by positivity : (0 : ℝ) < (ε / 3) * n).trans hU_gt
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by exact_mod_cast hU_pos)
  let SqA := Finset.univ.filter fun sq : Fin k → Fin n ↦ ∃ i, pmIsUnsat st (sq i) = true
  let SqB := Finset.univ.filter fun sq : Fin k → Fin n ↦
    (∀ i, pmIsUnsat st (sq i) = false) ∧ ∃ i, pmIsRed st (sq i) = true
  let SqC := Finset.univ.filter fun sq : Fin k → Fin n ↦ (∀ i, pmIsUnsat st (sq i) = false) ∧
    (∀ i, pmIsRed st (sq i) = false) ∧ ∃ i, pmIsUncol st (sq i) = true
  let SqD := Finset.univ.filter fun sq : Fin k → Fin n ↦ ∀ i, pmIsGreen st (sq i) = true
  have hpart_bool : ∀ v, (pmIsUnsat st v = false ∧ pmIsRed st v = false) ↔
      (pmIsUncol st v = true ∨ pmIsGreen st v = true) := fun v ↦ ⟨fun ⟨hu, hr⟩ ↦ by
    rcases hcov v with h | h | h | h; exacts [absurd (hu.symm.trans h) Bool.false_ne_true,
      absurd (hr.symm.trans h) Bool.false_ne_true, .inl h, .inr h], fun h ↦ h.elim
    (fun hc ↦ ⟨Bool.eq_false_iff.mpr fun hu ↦ Finset.disjoint_left.mp hUN ((hmemU _).mpr hu)
      ((mem_pmUncolFinset _ _).mpr hc), Bool.eq_false_iff.mpr fun hr ↦
      Finset.disjoint_left.mp hRN ((mem_pmRedFinset _ _).mpr hr) ((mem_pmUncolFinset _ _).mpr hc)⟩)
    (fun hg ↦ ⟨Bool.eq_false_iff.mpr fun hu ↦ Finset.disjoint_left.mp hUG ((hmemU _).mpr hu)
      ((hmemG _).mpr hg), Bool.eq_false_iff.mpr fun hr ↦
      Finset.disjoint_left.mp hRG ((mem_pmRedFinset _ _).mpr hr) ((hmemG _).mpr hg)⟩)⟩
  have hdisj_AB : Disjoint SqA SqB := Finset.disjoint_filter.mpr fun _ _ ⟨_, hi⟩ ⟨ha, _⟩ ↦
    Bool.false_ne_true ((ha _).symm.trans hi)
  have hdisj_ABC : Disjoint (SqA ∪ SqB) SqC := Finset.disjoint_left.mpr fun sq h1 h2 ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      SqA, SqB, SqC] at h1 h2
    rcases h1 with ⟨i, hi⟩ | ⟨_, i, hi⟩
    exacts [Bool.false_ne_true ((h2.1 i).symm.trans hi),
      Bool.false_ne_true ((h2.2.1 i).symm.trans hi)]
  have hABC_eq : SqA ∪ SqB ∪ SqC = SqDᶜ := by
    ext sq; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, not_forall, Bool.not_eq_true, SqA, SqB, SqC, SqD]; constructor
    · rintro ((⟨i, hi⟩ | ⟨_, i, hi⟩) | ⟨_, _, i, hi⟩)
      exacts [⟨i, Bool.eq_false_iff.mpr fun hg ↦ Finset.disjoint_left.mp hUG ((hmemU _).mpr hi)
        ((hmemG _).mpr hg)⟩, ⟨i, Bool.eq_false_iff.mpr fun hg ↦ Finset.disjoint_left.mp hRG
        ((mem_pmRedFinset _ _).mpr hi) ((hmemG _).mpr hg)⟩, ⟨i, Bool.eq_false_iff.mpr fun hg ↦
        Finset.disjoint_left.mp hNG ((mem_pmUncolFinset _ _).mpr hi) ((hmemG _).mpr hg)⟩]
    · rintro ⟨i, hg⟩; by_cases hA : ∃ j, pmIsUnsat st (sq j) = true
      · exact .inl (.inl hA)
      · have ha : ∀ j, pmIsUnsat st (sq j) = false :=
          fun j ↦ Bool.eq_false_iff.mpr fun h ↦ hA ⟨j, h⟩
        by_cases hB : ∃ j, pmIsRed st (sq j) = true
        · exact .inl (.inr ⟨ha, hB⟩)
        · exact .inr ⟨ha, fun j ↦ Bool.eq_false_iff.mpr fun h ↦ hB ⟨j, h⟩, i,
            ((hpart_bool (sq i)).mp ⟨ha i, Bool.eq_false_iff.mpr fun h ↦ hB ⟨i, h⟩⟩).resolve_right
              (by simp [hg])⟩
  let x := (pmX hist : ℝ) / n; let r := (pmR hist : ℝ) / n
  have h1mx : 1 - x = (U.card : ℝ) / n := by
    have : (U.card : ℝ) = n - pmX hist := by rw [hUc, Nat.cast_sub hXn]
    dsimp [x]; field_simp [hn_pos.ne']; linarith
  have hcompl_div (T : Finset (Fin k → Fin n)) (A : Finset (Fin n))
      (hT : Tᶜ = Fintype.piFinset fun _ : Fin k ↦ A) :
      (T.card : ℝ) / (n : ℝ) ^ k = 1 - ((A.card : ℝ) / n) ^ k := by
    have hc : (T.card : ℝ) + (Tᶜ).card = (n : ℝ) ^ k := by exact_mod_cast (by
      rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
    rw [show (T.card : ℝ) = (n : ℝ) ^ k - (Tᶜ).card by linarith, sub_div,
      div_self (pow_ne_zero k hn_pos.ne'), hT, card_piFinset_const_div_pow]
  have hSqA_card : (SqA.card : ℝ) / (n : ℝ) ^ k = 1 - x ^ k := by
    have h1 := hcompl_div SqA Uᶜ (by ext sq; simp [SqA, Fintype.mem_piFinset, hmemU])
    rwa [Finset.card_compl, Fintype.card_fin, hUc, Nat.sub_sub_self hXn] at h1
  have hSqAB_card : ((SqA.card + SqB.card : ℕ) : ℝ) / (n : ℝ) ^ k = 1 - (x - r) ^ k := by
    have h1 := hcompl_div (SqA ∪ SqB) (pmUncolFinset st ∪ G) (by
      ext sq; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Fintype.mem_piFinset, mem_pmUncolFinset, hmemG, not_or, not_and, not_exists,
        Bool.not_eq_true, SqA, SqB]
      exact ⟨fun ⟨h1, h2⟩ i ↦ (hpart_bool (sq i)).mp ⟨h1 i, h2 h1 i⟩, fun hi ↦
        ⟨fun i ↦ ((hpart_bool (sq i)).mpr (hi i)).1,
          fun _ i ↦ ((hpart_bool (sq i)).mpr (hi i)).2⟩⟩)
    have hCG : (pmUncolFinset st ∪ G).card = pmX hist - pmR hist := by
      rw [Finset.card_union_of_disjoint hNG, hNc, hGc]; omega
    rwa [Finset.card_union_of_disjoint hdisj_AB, hCG, Nat.cast_sub (by omega), sub_div] at h1
  have hSqB_card : (SqB.card : ℝ) / (n : ℝ) ^ k = x ^ k - (x - r) ^ k := by
    rw [show (SqB.card : ℝ) = ((SqA.card + SqB.card : ℕ) : ℝ) - SqA.card by push_cast; ring,
      sub_div, hSqAB_card, hSqA_card]; ring
  have hSqD_card : (SqD.card : ℝ) / (n : ℝ) ^ k = r ^ k := by
    rw [show SqD = Fintype.piFinset fun _ : Fin k ↦ G from by
      ext sq; simp [SqD, Fintype.mem_piFinset, hmemG], card_piFinset_const_div_pow, hGc]
  have hSqC_card : (SqC.card : ℝ) / (n : ℝ) ^ k = (x - r) ^ k - r ^ k := by
    have hc : (((SqA.card + SqB.card : ℕ) : ℝ) + SqC.card) + SqD.card = (n : ℝ) ^ k := by
      exact_mod_cast (by
        rw [← Finset.card_union_of_disjoint hdisj_AB, ← Finset.card_union_of_disjoint hdisj_ABC,
          hABC_eq, Finset.card_compl_add_card, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin])
    rw [show (SqC.card : ℝ) = (n : ℝ) ^ k - ((SqA.card + SqB.card : ℕ) : ℝ) - SqD.card by
      linarith, sub_div, sub_div, div_self (pow_ne_zero k hn_pos.ne'), hSqAB_card, hSqD_card]; ring
  let cA : ℝ := if j = 0 then 2 * (1 - (U.card : ℝ)⁻¹)
    else -2 * (G.card : ℝ) / U.card + 2 * (G.card : ℝ) / (U.card : ℝ) ^ 2
  let cB : ℝ := if j = 0 then 2 * (1 - (U.card : ℝ)⁻¹)
    else -1 - 2 * (G.card : ℝ) / U.card + 2 / U.card + 2 * ((G.card : ℝ) - 1) / (U.card : ℝ) ^ 2
  let cC : ℝ := if j = 0 then 0 else 1
  have hterm_avg (sq : Fin k → Fin n) : ((Fintype.card (G → U) : ℝ))⁻¹ * ∑ f : G → U,
      ∑ iv : Fin k × Fin n, (S.choose t (pmFib hist f) sq iv).toReal *
        (pmYHist j (t + 1) (pmSnoc (pmFib hist f) (sq iv.1, iv.2)) - pmYHist j t hist) =
      (if sq ∈ SqA then cA else 0) + (if sq ∈ SqB then cB else 0) +
        (if sq ∈ SqC then cC else 0) := by
    rw [pm_fiber_step_avg hist hU_ne j sq]
    change (if ∃ i, pmIsUnsat st (sq i) = true then cA
      else if ∃ i, pmIsRed st (sq i) = true then cB
      else if ∃ i, pmIsUncol st (sq i) = true then cC else 0) = _
    by_cases hA : sq ∈ SqA
    · have hA' : ∃ i, pmIsUnsat st (sq i) = true := (Finset.mem_filter.mp hA).2
      simp [hA, hA', Finset.disjoint_left.mp hdisj_AB hA,
        Finset.disjoint_left.mp hdisj_ABC (Finset.mem_union_left _ hA)]
    · have hA' : ¬ ∃ i, pmIsUnsat st (sq i) = true := fun h ↦ hA (by simp [SqA, h])
      have hAf : ∀ i, pmIsUnsat st (sq i) = false :=
        fun i ↦ Bool.eq_false_iff.mpr fun h ↦ hA' ⟨i, h⟩
      by_cases hB : sq ∈ SqB
      · have hB' : ∃ i, pmIsRed st (sq i) = true := (Finset.mem_filter.mp hB).2.2
        simp [hA, hA', hB, hB', Finset.disjoint_left.mp hdisj_ABC (Finset.mem_union_right _ hB)]
      · have hB' : ¬ ∃ i, pmIsRed st (sq i) = true := fun h ↦ hB (by simp [SqB, hAf, h])
        have hBf : ∀ i, pmIsRed st (sq i) = false :=
          fun i ↦ Bool.eq_false_iff.mpr fun h ↦ hB' ⟨i, h⟩
        by_cases hC : sq ∈ SqC
        · have hC' : ∃ i, pmIsUncol st (sq i) = true := (Finset.mem_filter.mp hC).2.2.2
          simp [hA, hA', hB, hB', hC, hC']
        · have hC' : ¬ ∃ i, pmIsUncol st (sq i) = true := fun h ↦ hC (by simp [SqC, hAf, hBf, h])
          simp [hA, hA', hB, hB', hC, hC']
  have hfib_sum : ((Fintype.card (G → U) : ℝ))⁻¹ * ∑ f : G → U,
      (pmAdaptiveStrategy n k).oneStepExp
        (fun h1 ↦ pmYHist j (t + 1) h1 - pmYHist j t hist) (pmFib hist f) =
      ((SqA.card : ℝ) / n ^ k) * cA + ((SqB.card : ℝ) / n ^ k) * cB +
        ((SqC.card : ℝ) / n ^ k) * cC := by
    simp only [SemiRandomStrategy.oneStepExp_def]; rw [Finset.sum_comm, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun sq _ ↦ (by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((Fintype.card (G → U) : ℝ))⁻¹, mul_assoc,
          hterm_avg sq] :
        ((Fintype.card (G → U) : ℝ))⁻¹ * ∑ f : G → U, ((n : ℝ) ^ k)⁻¹ * ∑ iv : Fin k × Fin n,
          (S.choose t (pmFib hist f) sq iv).toReal *
            (pmYHist j (t + 1) (pmSnoc (pmFib hist f) (sq iv.1, iv.2)) - pmYHist j t hist) =
          ((n : ℝ) ^ k)⁻¹ * ((if sq ∈ SqA then cA else 0) + (if sq ∈ SqB then cB else 0) +
            (if sq ∈ SqC then cC else 0))),
      ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter,
      Finset.univ_inter, Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul, nsmul_eq_mul]; ring
  rw [hfib_sum]
  have hx0 : 0 ≤ x := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hx1 : x ≤ 1 := by dsimp [x]; rw [div_le_one hn_pos]; exact_mod_cast hXn
  have hrx : r ≤ x := by
    dsimp [r, x]; rw [div_le_div_iff_of_pos_right hn_pos]
    exact_mod_cast (by omega : pmR hist ≤ pmX hist)
  have hpow_xr : 0 ≤ (x - r) ^ k ∧ (x - r) ^ k ≤ 1 :=
    ⟨pow_nonneg (sub_nonneg.mpr hrx) k, pow_le_one₀ (sub_nonneg.mpr hrx) (by linarith)⟩
  have hU_ge1 : (1 : ℝ) ≤ U.card := Nat.one_le_cast.mpr hU_ne.card_pos
  have hε_sq : ε ^ 2 ≤ ε := by nlinarith only [hε0, hε_le]
  have hU_inv : (U.card : ℝ)⁻¹ ≤ 3 / (ε * n) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hU_pos (by positivity)]; linarith only [hU_gt]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [pmODEField_zero, pmYHist_zero, pmYHist_one, ↓reduceIte, cA, cB, cC]
    rw [show (SqA.card : ℝ) / n ^ k * (2 * (1 - (U.card : ℝ)⁻¹)) + (SqB.card : ℝ) / n ^ k *
        (2 * (1 - (U.card : ℝ)⁻¹)) + (SqC.card : ℝ) / n ^ k * 0 - 2 * (1 - (x - r) ^ k) =
        (((SqA.card + SqB.card : ℕ) : ℝ) / n ^ k) * (2 * (1 - (U.card : ℝ)⁻¹)) -
          2 * (1 - (x - r) ^ k) by push_cast; ring, hSqAB_card,
      show (1 - (x - r) ^ k) * (2 * (1 - (U.card : ℝ)⁻¹)) - 2 * (1 - (x - r) ^ k) =
        -(2 * (1 - (x - r) ^ k) * (U.card : ℝ)⁻¹) by ring, abs_neg,
      abs_of_nonneg (by have := hpow_xr.2; positivity)]
    have h6 : 2 * (1 - (x - r) ^ k) * (U.card : ℝ)⁻¹ ≤ 6 / (ε * n) :=
      ((mul_le_mul (mul_le_mul_of_nonneg_left (show 1 - (x - r) ^ k ≤ 1 by
          linarith only [hpow_xr.1]) (by norm_num : (0 : ℝ) ≤ 2)) hU_inv (by positivity)
        (by positivity)).trans_eq (by ring))
    exact (h6.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right hε_sq hn_pos.le))).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · simp only [pmODEField_one, pmYHist_one, pmYHist_zero, Fin.reduceEq, ↓reduceIte, cA, cB, cC]
    have hr1mx : -2 * (1 - (x - r) ^ k) * r / (1 - x) =
        (1 - (x - r) ^ k) * (-2 * (G.card : ℝ) / U.card) := by
      have h1 : 0 < 1 - x := by rw [h1mx]; positivity
      dsimp [r]; rw [h1mx, hGc]; field_simp [hn_pos.ne', hU_pos.ne', h1.ne']
    rw [show (SqA.card : ℝ) / n ^ k *
          (-2 * (G.card : ℝ) / U.card + 2 * (G.card : ℝ) / (U.card : ℝ) ^ 2) +
        (SqB.card : ℝ) / n ^ k * (-1 - 2 * (G.card : ℝ) / U.card + 2 / U.card +
          2 * ((G.card : ℝ) - 1) / (U.card : ℝ) ^ 2) + (SqC.card : ℝ) / n ^ k * 1 -
        (-2 * (1 - (x - r) ^ k) * r / (1 - x) - x ^ k + 2 * (x - r) ^ k - r ^ k) =
        (((SqA.card + SqB.card : ℕ) : ℝ) / n ^ k) * (2 * (G.card : ℝ) / (U.card : ℝ) ^ 2) +
          ((SqB.card : ℝ) / n ^ k) * (2 / U.card - 2 / (U.card : ℝ) ^ 2) by
      rw [hr1mx, hSqC_card, hSqB_card, hSqA_card, hSqAB_card]; ring]
    have hG_le : (G.card : ℝ) ≤ n := by rw [hGc]; exact_mod_cast (by omega : pmR hist ≤ n)
    have ht1 : |(((SqA.card + SqB.card : ℕ) : ℝ) / n ^ k) *
        (2 * (G.card : ℝ) / (U.card : ℝ) ^ 2)| ≤ 18 / (ε ^ 2 * n) := by
      rw [abs_of_nonneg (by rw [hSqAB_card]; have := hpow_xr.2; positivity), hSqAB_card,
        div_eq_mul_inv, ← inv_pow]
      exact (mul_le_mul (show 1 - (x - r) ^ k ≤ 1 by linarith only [hpow_xr.1]) ((mul_le_mul
        (mul_le_mul_of_nonneg_left hG_le (by norm_num)) (pow_le_pow_left₀ (by positivity) hU_inv 2)
        (by positivity) (by positivity)).trans_eq (by field_simp [hε0.ne', hn_pos.ne']; ring))
        (by positivity) (by norm_num)).trans_eq (one_mul _)
    have ht2 : |((SqB.card : ℝ) / n ^ k) * (2 / U.card - 2 / (U.card : ℝ) ^ 2)| ≤
        6 / (ε ^ 2 * n) := by
      have hsub_nn : 0 ≤ 2 / (U.card : ℝ) - 2 / (U.card : ℝ) ^ 2 :=
        sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) hU_pos (by nlinarith only [hU_ge1]))
      rw [abs_of_nonneg (mul_nonneg (by positivity) hsub_nn), hSqB_card]
      have h2U : 2 / (U.card : ℝ) ≤ 6 / (ε ^ 2 * n) :=
        ((div_eq_mul_inv _ _).trans_le (mul_le_mul_of_nonneg_left hU_inv (by norm_num))).trans
          ((by ring : 2 * (3 / (ε * n)) = 6 / (ε * n)).trans_le (div_le_div₀ (by positivity) le_rfl
            (by positivity) (mul_le_mul_of_nonneg_right hε_sq hn_pos.le)))
      exact (mul_le_mul (show x ^ k - (x - r) ^ k ≤ 1 by
          linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hrx) (by linarith only [hr0]) k,
            pow_le_one₀ (n := k) hx0 hx1, hpow_xr.1])
        (by linarith only [h2U, (div_nonneg (by norm_num) (sq_nonneg _) :
          (0 : ℝ) ≤ 2 / (U.card : ℝ) ^ 2)]) hsub_nn (by norm_num)).trans_eq (one_mul _)
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

theorem pm_condExp_trend_bound {n k : ℕ} [NeZero n] [NeZero k] {ε : ℝ}
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) (hlog : 28 ≤ Real.log n)
    (hlog2 : 27 / ε ≤ (Real.log n) ^ 2) (t : ℕ) (j : Fin 2) :
    ∀ᵐ ω ∂(pmAdaptiveStrategy n k).trajMeasure,
      (t : WithTop ℕ) < domainExitTime n (pmODEDomain ε) (pmY n k) ω →
      |(pmAdaptiveStrategy n k).trajMeasure[(pmStepGood n k t).indicator
          (fun ω' ↦ pmY n k j (t + 1) ω' - pmY n k j t ω') | pmDeferredFiltration n k t] ω -
        pmODEField k j (scaledState n (pmY n k) t ω)| ≤ pmDelta n ε := by
  classical
  let S := pmAdaptiveStrategy n k
  have hproj : ∀ q : Quotient (pmDeferredSetoid n t),
      MeasurableSet (pmDeferredKey (n := n) (k := k) t ⁻¹' {q}) :=
    fun _ ↦ MeasurableSet.of_discrete.preimage (measurable_pmDeferredKey t)
  let Z : (ℕ → StepSample n k) → ℝ := fun ω ↦ pmY n k j (t + 1) ω - pmY n k j t ω
  have hZ_int : Integrable Z S.trajMeasure := Integrable.of_bound
    (((stronglyAdapted_pmY n k j (t + 1)).mono ((pmDeferredFiltration n k).le (t + 1))).sub
      ((stronglyAdapted_pmY n k j t).mono ((pmDeferredFiltration n k).le t))).aestronglyMeasurable
    n (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using pmY_abs_step_le j t ω)
  have hB_meas : MeasurableSet (pmStepGood n k t) :=
    (pmDeferredFiltration n k).le (t + 1) _ (pmStepGood_measurable n k t)
  let target : Quotient (pmDeferredSetoid n t) → ℝ :=
    fun q ↦ pmODEField k j ((t : ℝ) / n, fun i ↦ pmYHist i t q.out / n)
  have hfib := abs_condExp_sub_le_of_fiber_bound_top hproj (hZ_int.indicator hB_meas)
    (target := target)
    (ActiveSet := {ω | (t : WithTop ℕ) < domainExitTime n (pmODEDomain ε) (pmY n k) ω})
    (δ := pmDelta n ε) fun q hμq ⟨ω, hω_act, hωq⟩ ↦ by
      have hmem := (lt_domainExitTime_iff.mp hω_act) t le_rfl
      rw [scaledState_apply, pmODEDomain_iff] at hmem
      have hqX : (pmX q.out : ℝ) / n < 1 - ε / 3 := by
        have heq := pmDeferredKey_out_equiv (t := t) ω; rw [hωq] at heq
        simpa [pmY, pmDeferredEquiv_pmX_eq heq] using hmem.2.2.2.1
      have htrunc := abs_fiber_indicator_sub_le (hproj q) hB_meas hμq hZ_int.integrableOn
        (Nat.cast_nonneg n) (fun ω' _ ↦ pmY_abs_step_le j t ω')
      have hbad := pm_fiber_bad_prob_le (n := n) (k := k) hε0 hε_le hlog hlog2 q hqX
      have hμq_pos : 0 < S.trajMeasure.real (pmDeferredKey (n := n) (k := k) t ⁻¹' {q}) :=
        ENNReal.toReal_pos hμq (measure_ne_top _ _)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      have htrunc_le : (n : ℝ) * (S.trajMeasure.real (pmDeferredKey (n := n) (k := k) t ⁻¹' {q} ∩
          (pmStepGood n k t)ᶜ) /
          S.trajMeasure.real (pmDeferredKey (n := n) (k := k) t ⁻¹' {q})) ≤ 1 / (ε ^ 2 * n) := by
        have h5 : (n : ℝ) * (n : ℝ) ^ (-6 : ℝ) ≤ (n : ℝ)⁻¹ := by
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (NeZero.pos n)) (by norm_num)
        exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hμq_pos).mpr (hbad.trans_eq (mul_comm _ _)))
          hn_pos.le).trans (h5.trans ((one_div _).symm.trans_le
            (div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_of_le_one_left hn_pos.le (pow_le_one₀ hε0.le (by linarith))))))
      have hZ_fib : ∫ ω' in pmDeferredKey (n := n) (k := k) t ⁻¹' {q}, Z ω' ∂S.trajMeasure =
          ∫ ω' in pmDeferredKey (n := n) (k := k) t ⁻¹' {q},
            (pmYHist j (t + 1) (SemiRandomStrategy.trajEdgePrefix (t + 1) ω') -
              pmYHist j t q.out) ∂S.trajMeasure :=
        setIntegral_congr_fun (hproj q) fun ω' hω' ↦ by
          have heq := pmDeferredKey_out_equiv (n := n) (k := k) (t := t) ω'
          rw [show pmDeferredKey (n := n) (k := k) t ω' = q from hω'] at heq
          dsimp only [Z, pmY]; fin_cases j <;>
            simp [pmDeferredEquiv_pmX_eq heq, pmDeferredEquiv_pmR_eq heq]
      rw [hZ_fib] at htrunc; dsimp only [S] at htrunc ⊢
      rw [pmFiber_integral_eq_sum q hμq (fun h1 ↦ pmYHist j (t + 1) h1 - pmYHist j t q.out)]
        at htrunc
      rw [pmDelta_def]
      exact (abs_sub_le _ _ _).trans ((add_le_add (htrunc.trans htrunc_le)
        (pm_fiber_avg_trend (n := n) (k := k) hε0 hε_le q.out hqX j)).trans_eq (by ring))
  rw [← pmDeferredFiltration_seq] at hfib
  filter_upwards [hfib] with ω hω hact
  have heq := pmDeferredKey_out_equiv (t := t) ω
  rw [show pmODEField k j (scaledState n (pmY n k) t ω) =
    target (pmDeferredKey (n := n) (k := k) t ω) from by
      dsimp only [target]; rw [scaledState_apply]; congr 2; ext i
      fin_cases i <;> simp [pmY, pmDeferredEquiv_pmX_eq heq, pmDeferredEquiv_pmR_eq heq]]
  exact hω hact

end FiberTrendsAndGoodEvent

/-! ### Section 4: DE Concentration Phase 1 and Theorem 4.1 -/

section MainTheorem41

private lemma log_four_le_rpow_one_fourth {n : ℕ} (hn : 1 ≤ n) :
    ((Real.log (n : ℝ)) ^ 2) ^ 2 ≤ 65536 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have h16 : Real.log (n : ℝ) ≤ 16 * (n : ℝ) ^ (1 / 16 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 16 : ℝ))
    rw [Real.log_rpow hn_pos] at h
    linarith
  have hsq : (Real.log (n : ℝ)) ^ 2 ≤ 256 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    calc (Real.log (n : ℝ)) ^ 2
        ≤ (16 * (n : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn h16 2
      _ = 256 * ((n : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := by ring
      _ = 256 * (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 16 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
  calc ((Real.log (n : ℝ)) ^ 2) ^ 2
      ≤ (256 * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ = 65536 * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
    _ = 65536 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num

private lemma pm_phase1_eventually {k : ℕ} [NeZero k] (hk : 1 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    ∃ σ₀ ∈ Set.Ico (0 : ℝ) (pmMaxTime k ε),
      ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in Filter.atTop,
        ∀ [NeZero n],
          q ≤ (pmAdaptiveStrategy n k).probGraph
            (hasMatchingSizeGe (n / 2 - ⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊)) ⌊σ₀ * (n : ℝ)⌋₊ := by
  obtain ⟨σ₀, hσ₀_ico, hσ₀_eq, hσ₀_dist⟩ := exists_pmHitTime hk hε0 hε_le
  refine ⟨σ₀, hσ₀_ico, fun q hq ↦ ?_⟩
  let L : ℝ := (pmODELipConst k ε : ℝ)
  let R : ℝ := pmODEBound k ε
  have hL : 0 ≤ L := NNReal.coe_nonneg _
  have hR : 1 ≤ R := one_le_pmODEBound k hε0
  have hσS : σ₀ ≤ 2 := hσ₀_ico.2.le.trans (pmMaxTime_lt_two hk hε0 hε_le).le
  have ht_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_rpow34 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 4 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
  have ht_rpow14 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 4 : ℝ)) Filter.atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by dsimp only [Function.comp_apply]; norm_num
  have ht_rpow2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have ht_exp : Tendsto (fun n : ℕ ↦
      Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ) / 1048576))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (12 / ε),
    ht_log.eventually_ge_atTop 28,
    ht_log.eventually_ge_atTop (Real.sqrt (27 / ε) + 1),
    ht_rpow34.eventually_ge_atTop (50 / ε ^ 2 + R),
    ht_rpow14.eventually (Iio_mem_nhds
      (show 0 < ε / (18 * Real.exp (L * 2)) by positivity)),
    ht_rpow2.eventually (Iio_mem_nhds (show 0 < (1 - q) / 2 by linarith [hq.2])),
    ht_exp.eventually (Iio_mem_nhds (show 0 < (1 - q) / 8 by linarith [hq.2]))] with
    n hn2 hn_12e hlog28 hlog_sq hrp34 hlam_small hrp2_small hexp_small _
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog2 : 27 / ε ≤ (Real.log (n : ℝ)) ^ 2 := by
    have hs : 0 ≤ Real.sqrt (27 / ε) := Real.sqrt_nonneg _
    calc 27 / ε = (Real.sqrt (27 / ε)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (Real.sqrt (27 / ε) + 1) ^ 2 := by nlinarith
      _ ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hlog_sq 2
  let lam : ℝ := (n : ℝ) ^ (-1 / 4 : ℝ)
  have hlam : pmDelta n ε * (if 0 < L then min 2 L⁻¹ else 2) + R / n ≤ lam := by
    have hmin_le : (if 0 < L then min (2 : ℝ) L⁻¹ else 2) ≤ 2 := by
      split_ifs <;> [exact min_le_left _ _; exact le_rfl]
    calc pmDelta n ε * (if 0 < L then min 2 L⁻¹ else 2) + R / n
        ≤ (25 / (ε ^ 2 * n)) * 2 + R / n := by
          rw [pmDelta_def]; gcongr
      _ = (50 / ε ^ 2 + R) * (n : ℝ)⁻¹ := by field_simp [hε0.ne', hn_pos.ne']; ring
      _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]
          exact mul_le_mul_of_nonneg_right hrp34 (inv_nonneg.mpr hn_pos.le)
      _ = lam := by dsimp [lam]; rw [← Real.rpow_add hn_pos]; norm_num
  have h3lam_lt : 3 * lam * Real.exp (L * 2) < ε / 6 := by
    have hlt : lam < ε / (18 * Real.exp (L * 2)) := hlam_small
    have hm := mul_lt_mul_of_pos_right hlt (Real.exp_pos (L * 2))
    field_simp [(Real.exp_pos (L * 2)).ne'] at hm
    linarith
  have hinit : ∀ ω (j : Fin 2), |pmY n k j 0 ω - (0 : Fin 2 → ℝ) j * n| ≤ lam * n :=
    fun ω j ↦ by
      have h0 : pmY n k j 0 ω = 0 := by fin_cases j <;> simp [pmY, pmYHist]
      rw [h0]; simp only [Pi.zero_apply, zero_mul, sub_zero, abs_zero]; dsimp [lam]; positivity
  have hT : IsStoppingTime (pmDeferredFiltration n k) (fun _ ↦ (⊤ : WithTop ℕ)) := fun t ↦ by
    simp
  have hde := differential_equation_method_maximal (μ := (pmAdaptiveStrategy n k).trajMeasure)
    hn1 (isOpen_pmODEDomain ε) (isBounded_pmODEDomain ε) hL hR (by norm_num : (0 : ℝ) < 2)
    (fun j p hp q' hq' ↦ by
      simpa [L, Real.dist_eq] using
        (lipschitzOnWith_iff_dist_le_mul.mp (pmODEField_lipschitzOn hε0 hε_le j)) p hp q' hq')
    (fun j p hp _ ↦ pmODEField_abs_le hε0 hε_le hp j)
    (stronglyAdapted_pmY n k) hT (by rw [pmDelta_def]; positivity) (by rw [pmBeta_def]; positivity)
    (by positivity : 0 ≤ (n : ℝ) ^ (-2 : ℝ)) hlam hinit (pmStepGood_measurable n k)
    (fun _ j _ hB ↦ hB j) (pmGood_compl_prob_le hn2 hε0 hε_le hlog28 hlog2)
    (fun _ hG _ _ htD ↦ pmGood_subset_stepGood hn1 hG htD)
    (fun t j ↦ (pm_condExp_trend_bound hε0 hε_le hlog28 hlog2 t j).mono fun _ h _ htD ↦ h htD)
    hσ₀_ico.1 hσS (pmMaxSol_maximal hε0 hε_le)
    (fun s hs ↦ h3lam_lt.le.trans (hσ₀_dist s hs))
  let t₁ := ⌊σ₀ * (n : ℝ)⌋₊
  have hsub_ev : {ω | ∀ t : ℕ, (t : WithTop ℕ) ≤ ⊤ → t ≤ t₁ →
      ∀ j : Fin 2, |pmY n k j t ω - pmMaxSol k ε ((t : ℝ) / n) j * n| <
        3 * lam * Real.exp (L * 2) * n} ⊆
      {ω | hasMatchingSizeGe (n / 2 - ⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊) (trajGraph n ω t₁)} := by
    intro ω hω
    have h0 := hω t₁ le_top le_rfl 0
    rw [pmY_zero] at h0
    set hist := SemiRandomStrategy.trajEdgePrefix t₁ ω
    have ht₁_le : (t₁ : ℝ) / n ≤ σ₀ := by
      rw [div_le_iff₀ hn_pos]; exact Nat.floor_le (mul_nonneg hσ₀_ico.1 hn_pos.le)
    have ht₁_diff : σ₀ - (t₁ : ℝ) / n ≤ 1 / (n : ℝ) := by
      have hmul : (σ₀ - (t₁ : ℝ) / n) * n ≤ 1 := by
        have hfl := Nat.lt_floor_add_one (σ₀ * (n : ℝ))
        have h1 : (σ₀ - (t₁ : ℝ) / n) * n = σ₀ * n - t₁ := by field_simp [hn_pos.ne']
        dsimp [t₁] at h1 ⊢; linarith
      exact (le_div_iff₀ hn_pos).mpr hmul
    have hx_diff : (1 - ε / 2) - pmMaxSol k ε ((t₁ : ℝ) / n) 0 ≤ 2 / (n : ℝ) := by
      rw [← hσ₀_eq]
      exact (pmMaxSol_zero_lipschitz hε0 hε_le (by positivity) ht₁_le hσ₀_ico.2).trans
        (by linarith [show 2 * (1 / (n : ℝ)) = 2 / n by ring])
    have hX_gt : (1 - ε) * (n : ℝ) < (pmX hist : ℝ) := by
      have hmul : (1 - ε / 2) * n - pmMaxSol k ε ((t₁ : ℝ) / n) 0 * n ≤ 2 := by
        have := mul_le_mul_of_nonneg_right hx_diff hn_pos.le
        field_simp [hn_pos.ne'] at this; linarith
      have herr : 3 * lam * Real.exp (L * 2) * n < (ε / 6) * n :=
        mul_lt_mul_of_pos_right h3lam_lt hn_pos
      have h2_lt : (2 : ℝ) < (ε / 6) * n := by
        have := (div_lt_iff₀ hε0).mp hn_12e; linarith
      linarith [(abs_lt.mp h0).1]
    have hX_even : (pmX hist : ℝ) = 2 * ((pmX hist / 2 : ℕ) : ℝ) := by
      rw [pmX_def, Nat.mul_div_cancel_left _ (by omega)]; push_cast; ring
    have h2_le : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    have hhalf_gt : ((n / 2 : ℕ) : ℝ) - ε * ((n / 2 : ℕ) : ℝ) < ((pmX hist / 2 : ℕ) : ℝ) := by
      have h1 : (1 - ε) * (2 * ((n / 2 : ℕ) : ℝ)) ≤ (1 - ε) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left h2_le (by linarith)
      linarith
    have hm_le : n / 2 - ⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊ ≤ pmX hist / 2 := by
      by_contra! hlt_m
      have hfl := Nat.lt_floor_add_one (ε * ((n / 2 : ℕ) : ℝ))
      have hnat : pmX hist / 2 + 1 + ⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊ ≤ n / 2 := by omega
      have hreal : ((pmX hist / 2 : ℕ) : ℝ) + 1 + (⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊ : ℝ) ≤
          ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    rw [Set.mem_ofPred_eq, trajGraph_def, semiRandomGraph_eq_ofHist,
      show (fun s : Fin t₁ ↦ trajEdges ω s) = hist from
        funext fun s ↦ (SemiRandomStrategy.trajEdgePrefix_apply t₁ ω s).symm]
    exact hasMatchingSizeGe_anti_size hm_le (hasMatchingSizeGe_pmX_div_two hist)
  have hβ_pos : 0 < (pmBeta n) ^ 2 := by
    rw [pmBeta_def]; positivity
  have hexp_bound : Real.exp (-(n : ℝ) * lam ^ 2 / (8 * 2 * (pmBeta n) ^ 2)) ≤
      Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ) / 1048576)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_mul, neg_div, neg_le_neg_iff]
    have hlam2 : (n : ℝ) * lam ^ 2 = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp [lam]
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
        show (n : ℝ) * (n : ℝ) ^ (-1 / 4 * (2 : ℕ) : ℝ) =
          (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-1 / 4 * (2 : ℕ) : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      norm_num
    have hβ4 : 8 * 2 * (pmBeta n) ^ 2 ≤ 1048576 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [pmBeta_def]; linarith [log_four_le_rpow_one_fourth hn1]
    have hrp_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    calc (n : ℝ) ^ (1 / 4 : ℝ) / 1048576
        = ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) /
            (1048576 * (n : ℝ) ^ (1 / 4 : ℝ)) := by
          field_simp [hrp_pos.ne']
      _ ≤ ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) / (8 * 2 * (pmBeta n) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hβ4
      _ = (n : ℝ) * lam ^ 2 / (8 * 2 * (pmBeta n) ^ 2) := by rw [hlam2]
  have hprob_mono := (measureReal_mono hsub_ev (measure_ne_top _ _)).trans_eq
    ((pmAdaptiveStrategy n k).trajMeasure_real_trajGraph_eq_probGraph
      (hasMatchingSizeGe (n / 2 - ⌊ε * ((n / 2 : ℕ) : ℝ)⌋₊)) t₁)
  have hcast2 : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
  rw [hcast2] at hde
  change Real.exp (-((n : ℝ) ^ (1 / 4 : ℝ) / 1048576)) < (1 - q) / 8 at hexp_small
  change (n : ℝ) ^ (-2 : ℝ) < (1 - q) / 2 at hrp2_small
  linarith

/-- **Theorem 4.1 (Near-Perfect Matchings on All Orders)**: for every `k ≥ 1`,
`semiRandomTau nearPerfectMatchingProp k ≤ ENNReal.ofReal (pmThreshold k + 10 ^ (-5 : ℤ))`,
with `1 / 2 ≤ pmThreshold k`. -/
theorem semiRandomTau_nearPerfectMatchingProp_le {k : ℕ} (hk : 1 ≤ k) :
    semiRandomTau nearPerfectMatchingProp k ≤
      ENNReal.ofReal (pmThreshold k + (10 : ℝ) ^ (-5 : ℤ)) := by
  let _ : NeZero k := ⟨by omega⟩
  let ε₀ : ℝ := (1 : ℝ) / 10 ^ 14
  have hε₀0 : 0 < ε₀ := by dsimp [ε₀]; norm_num
  have hε₀_le : ε₀ ≤ 1 / 8 := by dsimp [ε₀]; norm_num
  have hε₀_ioo : ε₀ ∈ Set.Ioo (0 : ℝ) (1 / 8) := ⟨hε₀0, by dsimp [ε₀]; norm_num⟩
  obtain ⟨σ₀, hσ₀_ico, hphase1⟩ := pm_phase1_eventually hk hε₀0 hε₀_le
  let t₁ : ℕ → ℕ := fun n ↦ ⌊σ₀ * (n : ℝ)⌋₊
  have ht₁ : Filter.limsup (fun n : ℕ ↦ (t₁ n : ℝ≥0∞) / (n : ℝ≥0∞)) Filter.atTop ≤
      ENNReal.ofReal σ₀ := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    rw [ENNReal.div_le_iff_le_mul (Or.inl hn_ne) (Or.inl (ENNReal.natCast_ne_top n)),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_mul' (Nat.cast_nonneg n)]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (mul_nonneg hσ₀_ico.1 (Nat.cast_nonneg n)))
  have hle := semiRandomTau_nearPerfectMatchingProp_le_of_hasMatchingSizeGe hk hσ₀_ico.1
    hε₀0 hε₀_le ht₁ (fun q hq ↦ (hphase1 q hq).mono fun n hn _ ↦ ⟨pmAdaptiveStrategy n k, hn⟩)
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  have hσ_le : σ₀ ≤ pmThreshold k := hσ₀_ico.2.le.trans (pmMaxTime_le_pmThreshold hk hε₀_ioo)
  have hsqrt : 30 * Real.sqrt ε₀ ≤ (10 : ℝ) ^ (-5 : ℤ) := by
    rw [show ε₀ = ((1 : ℝ) / 10 ^ 7) ^ 2 by dsimp [ε₀]; norm_num,
      Real.sqrt_sq (by positivity)]
    norm_num
  linarith

/-- **Theorem 4.1 (Perfect Matchings on Even Orders)**: for every `k ≥ 1`,
`evenSemiRandomTau perfectMatchingProp k ≤ ENNReal.ofReal (pmThreshold k + 10 ^ (-5 : ℤ))`,
with `1 / 2 ≤ pmThreshold k`. -/
theorem evenSemiRandomTau_perfectMatchingProp_le {k : ℕ} (hk : 1 ≤ k) :
    evenSemiRandomTau perfectMatchingProp k ≤
      ENNReal.ofReal (pmThreshold k + (10 : ℝ) ^ (-5 : ℤ)) :=
  (evenSemiRandomTau_nearPerfectMatchingProp_eq k).symm.trans_le
    ((evenSemiRandomTau_le_semiRandomTau nearPerfectMatchingProp k).trans
      (semiRandomTau_nearPerfectMatchingProp_le hk))

end MainTheorem41

end Papers.arxiv_2302_13330
