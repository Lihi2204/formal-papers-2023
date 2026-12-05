module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Smirnova, Xiaojing Ye, "On
   Optimal Control at the Onset of a New Viral Outbreak", arXiv:2311.05738,
   https://arxiv.org/abs/2311.05738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05738.OptimalControl

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# KKT Conditions, Theorem 3.1, Optimal Control Existence, and COVID-19 Benchmark

This module completes the optimal control theory of Alexandra Smirnova and Xiaojing Ye,
*On Optimal Control at the Onset of a New Viral Outbreak* (`arXiv:2311.05738`), Section 3 and
Section 5, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2311_05738.ae_penalizedCost_le_of_isOptimalAdmissibleControl`:
  almost-everywhere Pontryagin / KKT optimality for any measurable $L^1$ optimal control.
* `Papers.arxiv_2311_05738.eq_invMarginalCost_of_isOptimalClassicalControl`,
  `Papers.arxiv_2311_05738.kkt_conditions_of_isOptimalClassicalControl`:
  pointwise Pontryagin stationarity $u(t) = (c')^{-1}_+(\psi_u(t)/\lambda)$ and the complete
  Karush–Kuhn–Tucker optimality system (C1)–(C4) on $[0, T]$.
* `Papers.arxiv_2311_05738.exists_terminal_decline_of_nonnegMarginal`,
  `Papers.arxiv_2311_05738.exists_strict_terminal_decline_of_pos_init`,
  `Papers.arxiv_2311_05738.exists_terminal_decline_of_isOptimalClassicalControl`,
  `Papers.arxiv_2311_05738.eq_zero_of_isOptimalClassicalControl_of_init_zero`:
  Theorem 3.1 in nonnegative-marginal, strict positive-state derivative (Eq. (3.9)), full
  two-sided barrier, and degenerate boundary forms.
* `Papers.arxiv_2311_05738.exists_continuous_rep_terminal_decline_of_isOptimalAdmissibleControl`,
  `Papers.arxiv_2311_05738.exists_isOptimalAdmissibleControl_and_classical`:
  almost-everywhere equivalence of any measurable $L^1$ optimal control to its continuous
  Pontryagin representative and global existence of a continuous and $L^1$ optimal control.
* `Papers.arxiv_2311_05738.covidBenchmarkInit`,
  `Papers.arxiv_2311_05738.covidBenchmarkBeta`,
  `Papers.arxiv_2311_05738.covidBenchmarkGamma`,
  `Papers.arxiv_2311_05738.covidBenchmarkHorizon`,
  `Papers.arxiv_2311_05738.covidBenchmark_exists_optimal_strict_decline`:
  Section 5 COVID-19 benchmark instantiation ($N = 10^7$, $I(0) = 200$, $T = 120$,
  $\beta = 0.3$, $\gamma = 0.1$, $\mathfrak{R}_0 = 3$, $c = c_3$).

## Source correspondence

* Source file: `control_revised.tex` (`arXiv:2311.05738`).
* Section 3, Theorem 3.1 (lines 158–160) & degenerate remark (line 162):
  `exists_terminal_decline_of_isOptimalClassicalControl`,
  `exists_terminal_decline_of_nonnegMarginal`,
  `exists_strict_terminal_decline_of_pos_init`,
  `eq_zero_of_isOptimalClassicalControl_of_init_zero`,
  `exists_continuous_rep_terminal_decline_of_isOptimalAdmissibleControl`.
* Section 3, KKT conditions (C1)–(C4) (lines 167–173):
  `kkt_conditions_of_isOptimalClassicalControl`,
  `eq_invMarginalCost_of_isOptimalClassicalControl`,
  `ae_penalizedCost_le_of_isOptimalAdmissibleControl`.
* Section 5, COVID-19 benchmark parameters (lines 445, 471):
  `covidBenchmarkInit`, `covidBenchmarkBeta`, `covidBenchmarkGamma`, `covidBenchmarkHorizon`,
  `covidBenchmark_exists_optimal_strict_decline`.

## Formalization Notes

* `control_revised.tex` (Section 2, line 144, and Section 3, Theorem 3.1, line 159) states
  $c'(u) > 0$ for $u \ge 0$ alongside $c'(u) < 0$ for $u < 0$ on an open domain containing
  $[0, 1)$, whereas continuity of $c'$ at $0$ requires $c'(0) = 0$ (as satisfied by $c_1, c_2, c_3$
  and used at line 178). All results here use `IsBarrierCost` (and `IsNonnegMarginalBarrierCost`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ContDiff NNReal ENNReal Topology

namespace Papers.arxiv_2311_05738

private noncomputable def oceCoordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma integral_Icc_eq_intervalIntegral_oce {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ t in Icc a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma integrableOn_sirField_oce (β γ : ℝ) {T : ℝ} {u : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : IntegrableOn u (Icc 0 T))
    (hx : ContinuousOn x (Icc 0 T)) :
    IntegrableOn (fun t ↦ sirField β γ (x t) (u t)) (Icc 0 T) := by
  have h1u : IntegrableOn (fun t ↦ 1 - u t) (Icc 0 T) :=
    (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).sub hu
  have hx0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) :=
    (oceCoordCLM 0).continuous.comp_continuousOn hx
  have hx1 : ContinuousOn (fun t ↦ x t 1) (Icc 0 T) :=
    (oceCoordCLM 1).continuous.comp_continuousOn hx
  have hprod : IntegrableOn (fun t ↦ (1 - u t) * (x t 0 * x t 1)) (Icc 0 T) :=
    h1u.mul_continuousOn (hx0.mul hx1) isCompact_Icc
  have hf0 : IntegrableOn (fun t ↦ (-β * ((1 - u t) * (x t 0 * x t 1))) • sirVec 1 0 0)
      (Icc 0 T) := (hprod.const_mul (-β)).smul_const (sirVec 1 0 0)
  have hf1 : IntegrableOn (fun t ↦ (β * ((1 - u t) * (x t 0 * x t 1)) - γ * x t 1) • sirVec 0 1 0)
      (Icc 0 T) :=
    ((hprod.const_mul β).sub ((hx1.const_mul γ).integrableOn_Icc)).smul_const (sirVec 0 1 0)
  have hf2 : IntegrableOn (fun t ↦ (γ * x t 1) • sirVec 0 0 1) (Icc 0 T) :=
    ((hx1.const_mul γ).integrableOn_Icc).smul_const (sirVec 0 0 1)
  refine ((hf0.add hf1).add hf2).congr (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ ?_)
  ext i; fin_cases i <;> simp <;> ring

/-! ### Pontryagin / KKT optimality conditions `(C1)–(C4)` -/

section PontryaginKKT

/-- **Almost-everywhere Pontryagin / KKT optimality** for any measurable $L^1$ optimal control:
for a.e. $t \in [0, T]$, $u(t)$ minimizes $w \mapsto \lambda c(w) - \psi_u(t) w$ over $w \in [0, 1)$
and coincides a.e. with $(c')^{-1}_+(\psi_u(t) / \lambda)$. -/
theorem ae_penalizedCost_le_of_isOptimalAdmissibleControl {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 < T) (hγ : 0 ≤ γ) (hlam : 0 < lam) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsNonnegMarginalBarrierCost c D)
    (hu : IsOptimalAdmissibleControl β γ lam T c x₀ u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (∀ w ∈ Ico (0 : ℝ) 1,
        lam * c (u t) - sirSwitchingSignal β γ T x₀ u t * u t ≤
          lam * c w - sirSwitchingSignal β γ T x₀ u t * w) ∧
      u t = invMarginalCost c (sirSwitchingSignal β γ T x₀ u t / lam) := by
  let ψ := sirSwitchingSignal β γ T x₀ u
  have hψ_cont := continuousOn_sirSwitchingSignal (β := β) hT.le hγ hx₀ hu.1.integrableOn
  have hrat : ∀ q : ℚ, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (q : ℝ) ∈ Ico (0 : ℝ) 1 →
        lam * c (u t) - ψ t * u t ≤ lam * c (q : ℝ) - ψ t * (q : ℝ) := by
    intro q
    by_cases hq : (q : ℝ) ∈ Ico (0 : ℝ) 1
    · let g : ℝ → ℝ := fun t ↦ (lam * c (q : ℝ) - ψ t * (q : ℝ)) - (lam * c (u t) - ψ t * u t)
      have hg_int : IntegrableOn g (Icc 0 T) :=
        (((continuousOn_const.integrableOn_Icc).sub
          ((hψ_cont.mul continuousOn_const).integrableOn_Icc)).sub
          ((hu.2.1.const_mul lam).sub
            (hu.1.integrableOn.continuousOn_mul hψ_cont isCompact_Icc)))
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
          (ae_tendsto_inv_mul_integral_tent hT.le hg_int),
        (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ 0),
        (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ T)] with t ht ht0 htT ht_mem _
      have ht_ioo : t ∈ Ioo 0 T := ⟨ht_mem.1.lt_of_ne' ht0, ht_mem.2.lt_of_ne htT⟩
      have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ ε⁻¹ * ∫ s in 0..T, tent t ε s * g s := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min ht_ioo.1 (sub_pos.mpr ht_ioo.2))] with ε hε
        refine mul_nonneg (inv_nonneg.mpr hε.1.le)
          (tent_variation_integral_nonneg hT hγ hlam hx₀ hc hu.1 hu.2.1
            (by linarith [hε.2.trans_le (min_le_left _ _)])
            (by linarith [hε.2.trans_le (min_le_right _ _)]) hε.1 hq fun η hη ↦
            hu.2.2 _ (isAdmissibleControl_tentVariation (τ := t) hu.1 hq hε.1 hη)
              (integrableOn_comp_tentVariation (τ := t) hc hu.1 hu.2.1 hq hε.1 hη))
      linarith [ge_of_tendsto (ht ht_mem) hnonneg]
    · exact Eventually.of_forall fun _ hq' ↦ absurd hq' hq
  have hall := ae_all_iff.mpr hrat
  filter_upwards [hall, ae_restrict_mem measurableSet_Icc] with t ht ht_mem
  have hmin : ∀ w ∈ Ico (0 : ℝ) 1, lam * c (u t) - ψ t * u t ≤ lam * c w - ψ t * w := by
    intro w hw
    rcases hw.1.eq_or_lt with rfl | hw_pos
    · simpa using ht (0 : ℚ) (by simp)
    · have hcont : ContinuousOn (fun z : ℝ ↦ lam * c z - ψ t * z) (Ico (0 : ℝ) 1) :=
        (continuousOn_const.mul (hc.continuousOn.mono hc.Ico_subset)).sub
          (continuousOn_const.mul continuousOn_id)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / w)
      have hbtwn : ∀ n : ℕ, w - 1 / ((n + N + 1 : ℕ) : ℝ) < w := fun n ↦ by
        have hpos : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
        linarith [div_pos zero_lt_one hpos]
      let qn : ℕ → ℚ := fun n ↦ (exists_rat_btwn (hbtwn n)).choose
      have hqn_spec : ∀ n, w - 1 / ((n + N + 1 : ℕ) : ℝ) < (qn n : ℝ) ∧ (qn n : ℝ) < w :=
        fun n ↦ (exists_rat_btwn (hbtwn n)).choose_spec
      have hqn_mem : ∀ n, (qn n : ℝ) ∈ Ico (0 : ℝ) 1 := fun n ↦ by
        have hpos1 : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
        have hle : (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ≤ w := by
          rw [div_le_iff₀ hpos1]
          have h1 : (1 : ℝ) < (N : ℝ) * w := (div_lt_iff₀ hw_pos).mp hN
          have h2 : (N : ℝ) ≤ ((n + N + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show N ≤ n + N + 1 by omega)
          nlinarith
        exact ⟨by linarith [(hqn_spec n).1], (hqn_spec n).2.trans hw.2⟩
      have hinv_tend : Tendsto (fun n : ℕ ↦ 1 / ((n + N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N + 1)))
      have hqn_tend : Tendsto (fun n ↦ (qn n : ℝ)) atTop (𝓝 w) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa only [sub_zero] using (tendsto_const_nhds (x := w)).sub hinv_tend)
          (tendsto_const_nhds (x := w)) (fun n ↦ (hqn_spec n).1.le) (fun n ↦ (hqn_spec n).2.le)
      exact ge_of_tendsto ((hcont w hw).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqn_tend
          (Eventually.of_forall hqn_mem)))
        (Eventually.of_forall fun n ↦ ht (qn n) (hqn_mem n))
  exact ⟨hmin, (penalizedCost_uniqueMin hc hlam (ψ t)).mp ⟨hmin, hu.1.2 t ht_mem⟩⟩

/-- **Pointwise Pontryagin stationarity** for any continuous classical optimal control on `[0, T]`:
`u(t) = (c')⁻¹₊(ψ_u(t) / λ)` at every `t ∈ [0, T]`. -/
theorem eq_invMarginalCost_of_isOptimalClassicalControl {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 < T) (hγ : 0 ≤ γ) (hlam : 0 < lam) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsNonnegMarginalBarrierCost c D)
    (hu : IsOptimalClassicalControl β γ lam T c x₀ u) :
    ∀ t ∈ Icc 0 T, u t = invMarginalCost c (sirSwitchingSignal β γ T x₀ u t / lam) := by
  let ψ := sirSwitchingSignal β γ T x₀ u
  have hψ_cont :=
    continuousOn_sirSwitchingSignal (β := β) hT.le hγ hx₀ hu.1.isAdmissibleControl.integrableOn
  have hcu_cont := continuousOn_comp_of_isClassicalAdmissibleControl
    (hc.continuousOn.mono hc.Ico_subset) hu.1
  have hmin : ∀ t ∈ Icc 0 T, ∀ w ∈ Ico (0 : ℝ) 1,
      lam * c (u t) - ψ t * u t ≤ lam * c w - ψ t * w := by
    intro t ht w hw
    let g : ℝ → ℝ := fun s ↦ (lam * c w - ψ s * w) - (lam * c (u s) - ψ s * u s)
    have hg_cont : ContinuousOn g (Icc 0 T) :=
      ((continuousOn_const.sub (hψ_cont.mul continuousOn_const)).sub
        ((continuousOn_const.mul hcu_cont).sub (hψ_cont.mul hu.1.continuousOn)))
    have hioo : ∀ s ∈ Ioo 0 T, 0 ≤ g s := fun s hs ↦ by
      have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ ε⁻¹ * ∫ r in 0..T, tent s ε r * g r := by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hs.1 (sub_pos.mpr hs.2))] with ε hε
        refine mul_nonneg (inv_nonneg.mpr hε.1.le)
          (tent_variation_integral_nonneg hT hγ hlam hx₀ hc hu.1.isAdmissibleControl
            hcu_cont.integrableOn_Icc (by linarith [hε.2.trans_le (min_le_left _ _)])
            (by linarith [hε.2.trans_le (min_le_right _ _)]) hε.1 hw fun η hη ↦
            hu.2 _ (isClassicalAdmissibleControl_tentVariation hu.1 hw hε.1 hη))
      exact ge_of_tendsto (tendsto_inv_mul_integral_tent_of_continuousOn hg_cont hs) hnonneg
    have hclos : t ∈ closure (Ioo 0 T) := by rw [closure_Ioo hT.ne]; exact ht
    obtain ⟨s_seq, hs_mem, hs_tend⟩ := mem_closure_iff_seq_limit.mp hclos
    have hg_t : 0 ≤ g t := ge_of_tendsto ((hg_cont t ht).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tend
        (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hs_mem n))))
      (Eventually.of_forall fun n ↦ hioo (s_seq n) (hs_mem n))
    dsimp only [g] at hg_t; linarith
  intro t ht
  exact (penalizedCost_uniqueMin hc hlam (ψ t)).mp ⟨hmin t ht, hu.1.2 t ht⟩

/-- **Karush–Kuhn–Tucker optimality system `(C1)–(C4)`** on `[0, T]` for any continuous classical
optimal control `u`. -/
theorem kkt_conditions_of_isOptimalClassicalControl {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 < T) (hγ : 0 ≤ γ) (hlam : 0 < lam) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsNonnegMarginalBarrierCost c D)
    (hu : IsOptimalClassicalControl β γ lam T c x₀ u) :
    ∃ q : ℝ → ℝ,
      (∀ t ∈ Icc 0 T, lam * deriv c (u t) +
        inner ℝ (sirAdjoint β γ T x₀ u t) (sirControlDeriv β (sirTraj β γ T x₀ u t)) - q t = 0) ∧
      ((∀ t ∈ Icc 0 T, HasDerivWithinAt (sirAdjoint β γ T x₀ u)
        (-(sirStateJacobian β γ (sirTraj β γ T x₀ u t) (u t)).adjoint
          (sirAdjoint β γ T x₀ u t)) (Icc 0 T) t) ∧
        sirAdjoint β γ T x₀ u T = sirTerminalCostate) ∧
      IsClassicalSIRSolution β γ T u x₀ (sirTraj β γ T x₀ u) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ q t ∧ 0 ≤ u t ∧ q t * u t = 0) ∧
      (∀ t ∈ Icc 0 T, u t = invMarginalCost c (sirSwitchingSignal β γ T x₀ u t / lam)) := by
  have hu_inv := eq_invMarginalCost_of_isOptimalClassicalControl hT hγ hlam hx₀ hc hu
  refine ⟨fun t ↦ lam * deriv c (u t) - sirSwitchingSignal β γ T x₀ u t, fun t _ ↦ ?_,
    ⟨hasDerivWithinAt_sirAdjoint hT.le hγ hx₀ hu.1.continuousOn, sirAdjoint_terminal _ _ _ _ _⟩,
    isClassicalSIRSolution_sirTraj hT.le hγ hx₀ hu.1.continuousOn, fun t ht ↦ ?_, hu_inv⟩
  · dsimp only; rw [sirSwitchingSignal_eq_neg_inner]; ring
  · obtain ⟨hq0, hu0, hqu⟩ := kkt_invMarginalCost hc hlam (sirSwitchingSignal β γ T x₀ u t)
    dsimp only; rw [← hu_inv t ht] at hq0 hu0 hqu
    exact ⟨hq0, hu0, hqu⟩

end PontryaginKKT

/-! ### Theorem 3.1: Terminal decline of optimal controls on `[τ, T]` -/

section Theorem31

private lemma exists_Ico_neg_of_continuousOn {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Icc 0 T)) (hfT : f T < 0) :
    ∃ τ ∈ Ico (0 : ℝ) T, ∀ t ∈ Icc τ T, f t < 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousOn_iff.mp hf T ⟨hT.le, le_rfl⟩ (-f T) (neg_pos.mpr hfT)
  refine ⟨max 0 (T - δ / 2), ⟨le_max_left 0 _, max_lt hT (by linarith)⟩, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Icc 0 T := ⟨(le_max_left 0 _).trans ht.1, ht.2⟩
  have hdist : dist t T < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [ht.1, le_max_right (0 : ℝ) (T - δ / 2)]
  have hlt := hδ t ht_mem hdist
  rw [Real.dist_eq, abs_lt] at hlt
  linarith [hlt.2]

/-- **Theorem 3.1 (nonnegative-marginal barrier form)**: under `IsNonnegMarginalBarrierCost`
(`c'(0) ≥ 0`), any continuous optimal control `u` is antitone on `[τ, T]` for some `τ ∈ [0, T)`. -/
theorem exists_terminal_decline_of_nonnegMarginal {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hlam : 0 < lam) (hT : 0 < T) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsNonnegMarginalBarrierCost c D)
    (hu : IsOptimalClassicalControl β γ lam T c x₀ u) :
    ∃ τ ∈ Ico (0 : ℝ) T, AntitoneOn u (Icc τ T) := by
  have hp0_cont : ContinuousOn (fun t ↦ sirAdjoint β γ T x₀ u t 0) (Icc 0 T) :=
    (oceCoordCLM 0).continuous.comp_continuousOn
      (continuousOn_sirAdjoint (β := β) hT.le hγ hx₀ hu.1.isAdmissibleControl.integrableOn)
  obtain ⟨τ, hτ, hp0_neg⟩ := exists_Ico_neg_of_continuousOn hT hp0_cont
    (by simp [sirAdjoint_terminal])
  have hx_mem :=
    sirTraj_mem_probSimplex (β := β) hT.le hγ hx₀ hu.1.isAdmissibleControl.integrableOn
  have hψ_anti : AntitoneOn (sirSwitchingSignal β γ T x₀ u) (Icc τ T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc τ T)
      ((continuousOn_sirSwitchingSignal (β := β) hT.le hγ hx₀
        hu.1.isAdmissibleControl.integrableOn).mono (Icc_subset_Icc_left hτ.1))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (((hasDerivWithinAt_sirSwitchingSignal (β := β) hT.le hγ hx₀
          hu.1.isAdmissibleControl.integrableOn t
          ⟨hτ.1.trans (Ioo_subset_Icc_self ht).1, (Ioo_subset_Icc_self ht).2⟩).mono
          (Icc_subset_Icc_left hτ.1)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
          ).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_icc : t ∈ Icc τ T := Ioo_subset_Icc_self ht
    have ht_0T : t ∈ Icc 0 T := ⟨hτ.1.trans ht_icc.1, ht_icc.2⟩
    rw [(((hasDerivWithinAt_sirSwitchingSignal (β := β) hT.le hγ hx₀
      hu.1.isAdmissibleControl.integrableOn t ht_0T).mono
      (Icc_subset_Icc_left hτ.1)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ.le hγ) (hp0_neg t ht_icc).le)
        (hx_mem t ht_0T).1)
      (hx_mem t ht_0T).2.1
  have hu_eq := eq_invMarginalCost_of_isOptimalClassicalControl hT hγ hlam hx₀ hc hu
  refine ⟨τ, hτ, fun t₁ ht₁ t₂ ht₂ h12 ↦ ?_⟩
  rw [hu_eq t₁ ⟨hτ.1.trans ht₁.1, ht₁.2⟩, hu_eq t₂ ⟨hτ.1.trans ht₂.1, ht₂.2⟩]
  exact monotone_invMarginalCost hc (div_le_div_of_nonneg_right (hψ_anti ht₁ ht₂ h12) hlam.le)

/-- **Degenerate boundary remark (Section 3)**: if `S(0) = 0` or `I(0) = 0`, every continuous
optimal control vanishes identically on `[0, T]`. -/
theorem eq_zero_of_isOptimalClassicalControl_of_init_zero {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hT : 0 < T) (hγ : 0 ≤ γ) (hlam : 0 < lam) (hx₀ : x₀ ∈ probSimplex)
    (hinit : x₀ 0 = 0 ∨ x₀ 1 = 0) (hc : IsNonnegMarginalBarrierCost c D)
    (hu : IsOptimalClassicalControl β γ lam T c x₀ u) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  have hx_sol := isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ hx₀
    hu.1.isAdmissibleControl.integrableOn
  have hu_eq := eq_invMarginalCost_of_isOptimalClassicalControl hT hγ hlam hx₀ hc hu
  intro t ht
  have hψ0 : sirSwitchingSignal β γ T x₀ u t = 0 := by
    rw [sirSwitchingSignal_def]
    rcases hinit with hS0 | hI0
    · rw [susceptible_eq_mul_exp_neg_integral hT.le hu.1.isAdmissibleControl.integrableOn hx_sol
        t ht, hS0]; simp
    · rw [infectious_eq_mul_exp_integral hT.le hu.1.isAdmissibleControl.integrableOn hx_sol t ht,
        hI0]; simp
  rw [hu_eq t ht, hψ0, zero_div]
  exact invMarginalCost_of_le hc.deriv_zero_nonneg

/-- **Theorem 3.1 (strict positive-state derivative form, Eq. (3.9))**: when `S(0) > 0`, `I(0) > 0`,
and `γ > 0`, there exists `τ ∈ [0, T)` such that on `[τ, T]`, `S(t) > 0`, `I(t) > 0`, `p₁(t) < 0`,
`0 < u(t) < 1`, `q(t) = 0`, `u` is strictly decreasing, and
`u'(t) = (β γ S(t) I(t) p₁(t)) / (λ c''(u(t))) < 0`. -/
theorem exists_strict_terminal_decline_of_pos_init {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hlam : 0 < lam) (hT : 0 < T)
    (hx₀ : x₀ ∈ probSimplex) (hS₀ : 0 < x₀ 0) (hI₀ : 0 < x₀ 1)
    (hc : IsBarrierCost c D) (hu : IsOptimalClassicalControl β γ lam T c x₀ u) :
    ∃ τ ∈ Ico (0 : ℝ) T, StrictAntiOn u (Icc τ T) ∧
      ∀ t ∈ Icc τ T,
        0 < sirTraj β γ T x₀ u t 0 ∧ 0 < sirTraj β γ T x₀ u t 1 ∧
        sirAdjoint β γ T x₀ u t 0 < 0 ∧ u t ∈ Ioo (0 : ℝ) 1 ∧
        lam * deriv c (u t) - sirSwitchingSignal β γ T x₀ u t = 0 ∧
        HasDerivWithinAt u
          ((β * γ * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 *
            sirAdjoint β γ T x₀ u t 0) / (lam * deriv (deriv c) (u t))) (Icc 0 T) t ∧
        (β * γ * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 *
          sirAdjoint β γ T x₀ u t 0) / (lam * deriv (deriv c) (u t)) < 0 := by
  have hx_sol := isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ.le hx₀
    hu.1.isAdmissibleControl.integrableOn
  have hS_pos : ∀ t ∈ Icc 0 T, 0 < sirTraj β γ T x₀ u t 0 := fun t ht ↦
    (susceptible_pos_iff hT.le hu.1.isAdmissibleControl.integrableOn hx_sol ht).mp hS₀
  have hI_pos : ∀ t ∈ Icc 0 T, 0 < sirTraj β γ T x₀ u t 1 := fun t ht ↦
    (infectious_pos_iff hT.le hu.1.isAdmissibleControl.integrableOn hx_sol ht).mp hI₀
  have hp0_cont : ContinuousOn (fun t ↦ sirAdjoint β γ T x₀ u t 0) (Icc 0 T) :=
    (oceCoordCLM 0).continuous.comp_continuousOn
      (continuousOn_sirAdjoint (β := β) hT.le hγ.le hx₀ hu.1.isAdmissibleControl.integrableOn)
  have hψ_cont := continuousOn_sirSwitchingSignal (β := β) hT.le hγ.le hx₀
    hu.1.isAdmissibleControl.integrableOn
  have hT_mem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hmaxT : max (sirAdjoint β γ T x₀ u T 0) (-sirSwitchingSignal β γ T x₀ u T) < 0 := by
    refine max_lt (by simp [sirAdjoint_terminal]) ?_
    rw [sirSwitchingSignal_terminal]
    have hprod_pos : 0 < β * sirTraj β γ T x₀ u T 0 * sirTraj β γ T x₀ u T 1 :=
      mul_pos (mul_pos hβ (hS_pos T hT_mem)) (hI_pos T hT_mem)
    linarith
  obtain ⟨τ, hτ, hboth⟩ := exists_Ico_neg_of_continuousOn hT (hp0_cont.sup hψ_cont.neg) hmaxT
  have hu_eq := eq_invMarginalCost_of_isOptimalClassicalControl hT hγ.le hlam hx₀
    hc.isNonnegMarginalBarrierCost hu
  have hpt : ∀ t ∈ Icc τ T,
      0 < sirTraj β γ T x₀ u t 0 ∧ 0 < sirTraj β γ T x₀ u t 1 ∧
      sirAdjoint β γ T x₀ u t 0 < 0 ∧ u t ∈ Ioo (0 : ℝ) 1 ∧
      lam * deriv c (u t) - sirSwitchingSignal β γ T x₀ u t = 0 ∧
      HasDerivWithinAt u
        ((β * γ * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 *
          sirAdjoint β γ T x₀ u t 0) / (lam * deriv (deriv c) (u t))) (Icc 0 T) t ∧
      (β * γ * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 *
        sirAdjoint β γ T x₀ u t 0) / (lam * deriv (deriv c) (u t)) < 0 := by
    intro t ht
    have ht_0T : t ∈ Icc 0 T := ⟨hτ.1.trans ht.1, ht.2⟩
    have hp0_neg : sirAdjoint β γ T x₀ u t 0 < 0 := (max_lt_iff.mp (hboth t ht)).1
    have hψ_pos : 0 < sirSwitchingSignal β γ T x₀ u t := by
      have hneg := (max_lt_iff.mp (hboth t ht)).2
      simp only [Pi.neg_apply] at hneg
      linarith
    have hgt : deriv c 0 < sirSwitchingSignal β γ T x₀ u t / lam := by
      rw [hc.deriv_zero]; exact div_pos hψ_pos hlam
    have hu_ioo : u t ∈ Ioo (0 : ℝ) 1 := by
      rw [hu_eq t ht_0T]; exact invMarginalCost_mem_Ioo_of_gt hc.isNonnegMarginalBarrierCost hgt
    have hq0 : lam * deriv c (u t) - sirSwitchingSignal β γ T x₀ u t = 0 := by
      rw [hu_eq t ht_0T, deriv_invMarginalCost_of_ge hc.isNonnegMarginalBarrierCost hgt.le,
        mul_div_cancel₀ _ hlam.ne', sub_self]
    have hd_inv := hasDerivAt_invMarginalCost_of_gt hc.isNonnegMarginalBarrierCost hgt
    have hd_ψ := (hasDerivWithinAt_sirSwitchingSignal (β := β) hT.le hγ.le hx₀
      hu.1.isAdmissibleControl.integrableOn t ht_0T).div_const lam
    have hd_u : HasDerivWithinAt u
        ((β * γ * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 *
          sirAdjoint β γ T x₀ u t 0) / (lam * deriv (deriv c) (u t))) (Icc 0 T) t := by
      have hc1 := (hd_inv.comp_hasDerivWithinAt t hd_ψ).congr
        (fun s hs ↦ hu_eq s hs) (hu_eq t ht_0T)
      rw [← hu_eq t ht_0T] at hc1
      exact hc1.congr_deriv (by field_simp [hlam.ne'])
    have hc2_pos : 0 < deriv (deriv c) (u t) :=
      hc.isNonnegMarginalBarrierCost.deriv2_pos
        (hc.isNonnegMarginalBarrierCost.Ico_subset (Ioo_subset_Ico_self hu_ioo))
    have hnum_neg : β * γ * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 *
        sirAdjoint β γ T x₀ u t 0 < 0 :=
      mul_neg_of_pos_of_neg
        (mul_pos (mul_pos (mul_pos hβ hγ) (hS_pos t ht_0T)) (hI_pos t ht_0T)) hp0_neg
    exact ⟨hS_pos t ht_0T, hI_pos t ht_0T, hp0_neg, hu_ioo, hq0, hd_u,
      div_neg_of_neg_of_pos hnum_neg (mul_pos hlam hc2_pos)⟩
  refine ⟨τ, hτ, strictAntiOn_of_deriv_neg (convex_Icc τ T)
    (hu.1.continuousOn.mono (Icc_subset_Icc_left hτ.1)) fun t ht ↦ ?_, hpt⟩
  rw [interior_Icc] at ht
  have ht_icc : t ∈ Icc τ T := Ioo_subset_Icc_self ht
  obtain ⟨-, -, -, -, -, hd_u, hd_neg⟩ := hpt t ht_icc
  rwa [((hd_u.mono (Icc_subset_Icc_left hτ.1)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]

/-- **Theorem 3.1 (full statement)**: for every two-sided barrier cost (`IsBarrierCost`) and every
continuous optimal control `u` on `[0, T]`, there exists `τ ∈ [0, T)` such that `u` is antitone on
`[τ, T]` and differentiable on `[τ, T]` with `u'(t) ≤ 0`. -/
theorem exists_terminal_decline_of_isOptimalClassicalControl {β γ lam T : ℝ} {c : ℝ → ℝ}
    {D : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hlam : 0 < lam) (hT : 0 < T) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsBarrierCost c D) (hu : IsOptimalClassicalControl β γ lam T c x₀ u) :
    ∃ τ ∈ Ico (0 : ℝ) T, AntitoneOn u (Icc τ T) ∧
      ∃ du : ℝ → ℝ, ∀ t ∈ Icc τ T, HasDerivWithinAt u (du t) (Icc 0 T) t ∧ du t ≤ 0 := by
  by_cases hinit : x₀ 0 = 0 ∨ x₀ 1 = 0
  · have hu0 := eq_zero_of_isOptimalClassicalControl_of_init_zero hT hγ hlam hx₀ hinit
      hc.isNonnegMarginalBarrierCost hu
    refine ⟨0, ⟨le_rfl, hT⟩, fun t₁ ht₁ t₂ ht₂ _ ↦ by rw [hu0 t₁ ht₁, hu0 t₂ ht₂],
      fun _ ↦ 0, fun t ht ↦ ⟨(hasDerivWithinAt_const t (Icc 0 T) (0 : ℝ)).congr
        (fun s hs ↦ hu0 s hs) (hu0 t ht), le_rfl⟩⟩
  · push Not at hinit
    have hS₀ : 0 < x₀ 0 := lt_of_le_of_ne hx₀.1 (Ne.symm hinit.1)
    have hI₀ : 0 < x₀ 1 := lt_of_le_of_ne hx₀.2.1 (Ne.symm hinit.2)
    rcases hγ.eq_or_lt with rfl | hγ_pos
    · have hu_eq := eq_invMarginalCost_of_isOptimalClassicalControl hT le_rfl hlam hx₀
        hc.isNonnegMarginalBarrierCost hu
      have hψ_const : ∀ t ∈ Icc 0 T, sirSwitchingSignal β 0 T x₀ u t =
          sirSwitchingSignal β 0 T x₀ u 0 := by
        have hψ_c := continuousOn_sirSwitchingSignal (β := β) hT.le le_rfl hx₀
          hu.1.isAdmissibleControl.integrableOn
        have hd0 : ∀ t ∈ Ioo 0 T,
            HasDerivAt (sirSwitchingSignal β 0 T x₀ u) 0 t := fun t ht ↦ by
          have hd := (hasDerivWithinAt_sirSwitchingSignal (β := β) hT.le le_rfl hx₀
            hu.1.isAdmissibleControl.integrableOn t (Ioo_subset_Icc_self ht)).hasDerivAt
            (Icc_mem_nhds ht.1 ht.2)
          simpa using hd
        have hanti : AntitoneOn (sirSwitchingSignal β 0 T x₀ u) (Icc 0 T) :=
          antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hψ_c
            (fun t ht ↦ by
              rw [interior_Icc] at ht; exact (hd0 t ht).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ by rw [interior_Icc] at ht; rw [(hd0 t ht).deriv])
        have hmono : MonotoneOn (sirSwitchingSignal β 0 T x₀ u) (Icc 0 T) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hψ_c
            (fun t ht ↦ by
              rw [interior_Icc] at ht; exact (hd0 t ht).differentiableAt.differentiableWithinAt)
            (fun t ht ↦ by rw [interior_Icc] at ht; rw [(hd0 t ht).deriv])
        intro t ht
        exact le_antisymm (hanti ⟨le_rfl, hT.le⟩ ht ht.1) (hmono ⟨le_rfl, hT.le⟩ ht ht.1)
      have hu_const : ∀ t ∈ Icc 0 T, u t = u 0 := fun t ht ↦ by
        rw [hu_eq t ht, hψ_const t ht, ← hu_eq 0 ⟨le_rfl, hT.le⟩]
      refine ⟨0, ⟨le_rfl, hT⟩, fun t₁ ht₁ t₂ ht₂ _ ↦ by rw [hu_const t₁ ht₁, hu_const t₂ ht₂],
        fun _ ↦ 0, fun t ht ↦ ⟨(hasDerivWithinAt_const t (Icc 0 T) (u 0)).congr
          (fun s hs ↦ hu_const s hs) (hu_const t ht), le_rfl⟩⟩
    · obtain ⟨τ, hτ, hanti, hpt⟩ := exists_strict_terminal_decline_of_pos_init hβ hγ_pos hlam hT
        hx₀ hS₀ hI₀ hc hu
      refine ⟨τ, hτ, hanti.antitoneOn,
        fun t ↦ (β * γ * sirTraj β γ T x₀ u t 0 * sirTraj β γ T x₀ u t 1 *
          sirAdjoint β γ T x₀ u t 0) / (lam * deriv (deriv c) (u t)),
        fun t ht ↦ ?_⟩
      obtain ⟨-, -, -, -, -, hd, hd_neg⟩ := hpt t ht
      exact ⟨hd, hd_neg.le⟩

end Theorem31

/-! ### Continuous representative upgrade and global optimal control existence -/

section ExistenceAndUpgrade

/-- Two `L¹([0, T])` controls that agree almost everywhere on `[0, T]` induce identical canonical
SIR trajectories on `[0, T]`. -/
theorem sirTraj_eqOn_of_ae_eq {β γ T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {u v : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : IntegrableOn u (Icc 0 T)) (hv : IntegrableOn v (Icc 0 T))
    (hae : u =ᵐ[volume.restrict (Icc 0 T)] v) :
    EqOn (sirTraj β γ T x₀ u) (sirTraj β γ T x₀ v) (Icc 0 T) := by
  have hsol_u := isCaratheodorySIRSolution_sirTraj (β := β) hT hγ hx₀ hu
  have hsol_v : IsCaratheodorySIRSolution β γ T v x₀ (sirTraj β γ T x₀ u) := by
    refine ⟨hsol_u.1, hsol_u.2.1, ?_⟩
    filter_upwards [hsol_u.2.2, hae] with t ht huv
    rwa [← huv]
  exact eqOn_sirTraj_of_isCaratheodorySIRSolution hT hγ hx₀ hv hsol_v

/-- **Measurable $L^1$ to classical continuous upgrade**: any measurable $L^1$ optimal control `u`
is almost everywhere equal on `[0, T]` to the continuous Pontryagin control
`u_cont(t) = (c')⁻¹₊(ψ_u(t) / λ)`, which is itself both `L^1`-optimal and classical-optimal and
satisfies Theorem 3.1 terminal decline on `[τ, T]`. -/
theorem exists_continuous_rep_terminal_decline_of_isOptimalAdmissibleControl
    {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hlam : 0 < lam) (hT : 0 < T) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsBarrierCost c D) (hu : IsOptimalAdmissibleControl β γ lam T c x₀ u) :
    let uCont : ℝ → ℝ := fun t ↦ invMarginalCost c (sirSwitchingSignal β γ T x₀ u t / lam)
    IsClassicalAdmissibleControl T uCont ∧
      (u =ᵐ[volume.restrict (Icc 0 T)] uCont) ∧
      EqOn (sirTraj β γ T x₀ u) (sirTraj β γ T x₀ uCont) (Icc 0 T) ∧
      IsOptimalAdmissibleControl β γ lam T c x₀ uCont ∧
      IsOptimalClassicalControl β γ lam T c x₀ uCont ∧
      ∃ τ ∈ Ico (0 : ℝ) T, AntitoneOn uCont (Icc τ T) ∧
        ∃ du : ℝ → ℝ, ∀ t ∈ Icc τ T, HasDerivWithinAt uCont (du t) (Icc 0 T) t ∧ du t ≤ 0 := by
  intro uCont
  have hψ_cont := continuousOn_sirSwitchingSignal (β := β) hT.le hγ hx₀ hu.1.integrableOn
  have hcl : IsClassicalAdmissibleControl T uCont :=
    ⟨(continuous_invMarginalCost hc.isNonnegMarginalBarrierCost).comp_continuousOn
      (hψ_cont.div_const lam), fun t _ ↦ invMarginalCost_mem_Ico c _⟩
  have hae : u =ᵐ[volume.restrict (Icc 0 T)] uCont :=
    (ae_penalizedCost_le_of_isOptimalAdmissibleControl hT hγ hlam hx₀
      hc.isNonnegMarginalBarrierCost hu).mono fun _ h ↦ h.2
  have htraj : EqOn (sirTraj β γ T x₀ u) (sirTraj β γ T x₀ uCont) (Icc 0 T) :=
    sirTraj_eqOn_of_ae_eq hT.le hγ hx₀ hu.1.integrableOn hcl.isAdmissibleControl.integrableOn hae
  have hobj_eq : sirObjective lam T c (sirTraj β γ T x₀ uCont) uCont =
      sirObjective lam T c (sirTraj β γ T x₀ u) u := by
    rw [sirObjective_def, sirObjective_def, sirTraj_zero, sirTraj_zero,
      htraj ⟨hT.le, le_rfl⟩, ← integral_Icc_eq_intervalIntegral_oce hT.le,
      ← integral_Icc_eq_intervalIntegral_oce hT.le]
    congr 2
    exact integral_congr_ae (hae.mono fun t ht ↦ by simp [ht])
  have hcuCont : IntegrableOn (fun t ↦ c (uCont t)) (Icc 0 T) :=
    integrableOn_comp_of_isClassicalAdmissibleControl
      (hc.isNonnegMarginalBarrierCost.continuousOn.mono
        hc.isNonnegMarginalBarrierCost.Ico_subset) hcl
  have hopt_adm : IsOptimalAdmissibleControl β γ lam T c x₀ uCont :=
    ⟨hcl.isAdmissibleControl, hcuCont, fun v hv hcv ↦ by
      rw [hobj_eq]; exact hu.2.2 v hv hcv⟩
  have hopt_cl : IsOptimalClassicalControl β γ lam T c x₀ uCont :=
    ⟨hcl, fun v hv ↦ hopt_adm.2.2 v hv.isAdmissibleControl
      (integrableOn_comp_of_isClassicalAdmissibleControl
        (hc.isNonnegMarginalBarrierCost.continuousOn.mono
          hc.isNonnegMarginalBarrierCost.Ico_subset) hv)⟩
  refine ⟨hcl, hae, htraj, hopt_adm, hopt_cl,
    exists_terminal_decline_of_isOptimalClassicalControl hβ hγ hlam hT hx₀ hc hopt_cl⟩

/-- **Global existence of an optimal control** (both measurable $L^1$-optimal and continuous
classical-optimal, satisfying Theorem 3.1 terminal decline on `[τ, T]`) via direct minimization
and control-affine trajectory compactness
(`Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine`). -/
theorem exists_isOptimalAdmissibleControl_and_classical {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hlam : 0 < lam) (hT : 0 < T) (hx₀ : x₀ ∈ probSimplex)
    (hc : IsBarrierCost c D) :
    ∃ u : ℝ → ℝ,
      IsOptimalAdmissibleControl β γ lam T c x₀ u ∧
      IsOptimalClassicalControl β γ lam T c x₀ u ∧
      ∃ τ ∈ Ico (0 : ℝ) T, AntitoneOn u (Icc τ T) ∧
        ∃ du : ℝ → ℝ, ∀ t ∈ Icc τ T, HasDerivWithinAt u (du t) (Icc 0 T) t ∧ du t ≤ 0 := by
  let Adm : Set (ℝ → ℝ) :=
    {u | IsAdmissibleControl T u ∧ IntegrableOn (fun t ↦ c (u t)) (Icc 0 T)}
  let J : (ℝ → ℝ) → ℝ := fun u ↦ sirObjective lam T c (sirTraj β γ T x₀ u) u
  have h0_cl : IsClassicalAdmissibleControl T (fun _ ↦ (0 : ℝ)) :=
    ⟨continuousOn_const, fun _ _ ↦ left_mem_Ico.mpr zero_lt_one⟩
  have h0_mem : (fun _ : ℝ ↦ (0 : ℝ)) ∈ Adm :=
    ⟨h0_cl.isAdmissibleControl, integrableOn_comp_of_isClassicalAdmissibleControl
      (hc.isNonnegMarginalBarrierCost.continuousOn.mono
        hc.isNonnegMarginalBarrierCost.Ico_subset) h0_cl⟩
  have hJ_bdd : BddBelow (J '' Adm) := by
    refine ⟨x₀ 0 - 1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hxT := sirTraj_mem_probSimplex (β := β) (t := T) hT.le hγ hx₀ hu.1.integrableOn
      (⟨hT.le, le_rfl⟩ : T ∈ Icc 0 T)
    have hS1 : sirTraj β γ T x₀ u T 0 ≤ 1 := coord_le_one_of_mem_probSimplex hxT 0
    have hc_nn : 0 ≤ ∫ t in 0..T, c (u t) := by
      rw [← integral_Icc_eq_intervalIntegral_oce hT.le]
      exact setIntegral_nonneg measurableSet_Icc fun t ht ↦
        hc.isNonnegMarginalBarrierCost.nonneg_of_mem_Ico (hu.1.2 t ht)
    dsimp only [J]
    rw [sirObjective_def, sirTraj_zero]
    nlinarith
  obtain ⟨y_val, _, hy_val_tend, hy_val_mem⟩ :=
    exists_seq_tendsto_sInf ⟨J (fun _ ↦ 0), mem_image_of_mem J h0_mem⟩ hJ_bdd
  let u_seq : ℕ → ℝ → ℝ := fun j ↦ (hy_val_mem j).choose
  have hu_mem_adm : ∀ j, u_seq j ∈ Adm := fun j ↦ (hy_val_mem j).choose_spec.1
  have hu_tend : Tendsto (fun j ↦ J (u_seq j)) atTop (𝓝 (sInf (J '' Adm))) :=
    hy_val_tend.congr fun j ↦ (hy_val_mem j).choose_spec.2.symm
  set J_inf : ℝ := sInf (J '' Adm)
  let U : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1
  have hU_comp : IsCompact U := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hU_conv : Convex ℝ U := convex_pi fun _ _ ↦ convex_Icc 0 1
  let F₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦
    sirVec (-β * y 0 * y 1) (β * y 0 * y 1 - γ * y 1) (γ * y 1)
  let F : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ y ↦
    sirVec (β * y 0 * y 1) (-β * y 0 * y 1) 0
  have hF₀_cont : Continuous F₀ := by
    have hc0 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) := (oceCoordCLM 0).continuous
    have hc1 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) := (oceCoordCLM 1).continuous
    have heq : F₀ = fun y ↦ (-β * y 0 * y 1) • sirVec 1 0 0 +
        (β * y 0 * y 1 - γ * y 1) • sirVec 0 1 0 + (γ * y 1) • sirVec 0 0 1 := by
      funext y; exact sirVec_eq_smul_add _ _ _
    rw [heq]
    exact ((((continuous_const.mul hc0).mul hc1).smul continuous_const).add
      ((((continuous_const.mul hc0).mul hc1).sub (continuous_const.mul hc1)).smul
        continuous_const)).add ((continuous_const.mul hc1).smul continuous_const)
  have hF_cont : ∀ k : Fin 1, Continuous (F k) := fun _ ↦ by
    have hc0 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) := (oceCoordCLM 0).continuous
    have hc1 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) := (oceCoordCLM 1).continuous
    have heq : F 0 = fun y ↦ (β * y 0 * y 1) • sirVec 1 0 0 +
        (-β * y 0 * y 1) • sirVec 0 1 0 + (0 : ℝ) • sirVec 0 0 1 := by
      funext y; exact sirVec_eq_smul_add _ _ _
    rw [heq]
    exact ((((continuous_const.mul hc0).mul hc1).smul continuous_const).add
      (((continuous_const.mul hc0).mul hc1).smul continuous_const)).add
      continuous_const
  obtain ⟨φ₁, y_lim, u_lim₁, hφ₁_mono, _, _, hy_lim_ac, hy_unif₁, _⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine (m := 1) hT hU_comp hU_conv
      hF₀_cont hF_cont (u := fun j t _ ↦ u_seq j t)
      (y := fun j ↦ sirTraj β γ T x₀ (u_seq j))
      (fun j ↦ (continuous_pi fun _ ↦ continuous_id).comp_aestronglyMeasurable
        (hu_mem_adm j).1.integrableOn.aestronglyMeasurable)
      (fun j ↦ (ae_restrict_of_forall_mem measurableSet_Icc (hu_mem_adm j).1.2).mono fun t ht _ _ ↦
        Ico_subset_Icc_self ht)
      ⟨1, fun j t ht ↦ norm_le_one_of_mem_probSimplex
        (sirTraj_mem_probSimplex (β := β) hT.le hγ hx₀ (hu_mem_adm j).1.integrableOn t ht)⟩
      (fun j t ht ↦ by
        have hs := (isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ hx₀
          (hu_mem_adm j).1.integrableOn).eq_add_intervalIntegral hT.le
          (hu_mem_adm j).1.integrableOn t ht
        rw [hs, sirTraj_zero]; congr 1
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, F₀, F]
        ext i; fin_cases i <;> simp <;> ring)
  obtain ⟨φ₂, u_lim₂, hφ₂_mono, hu_lim₂_meas, hu_lim₂_U, hweak⟩ :=
    Dynamics.exists_subseq_weak_tendsto_mem_convex (m := 1) hT.le hU_comp hU_conv
      (u := fun r t _ ↦ u_seq (φ₁ r) t)
      (fun r ↦ (continuous_pi fun _ ↦ continuous_id).comp_aestronglyMeasurable
        (hu_mem_adm (φ₁ r)).1.integrableOn.aestronglyMeasurable)
      (fun r ↦ (ae_restrict_of_forall_mem measurableSet_Icc (hu_mem_adm (φ₁ r)).1.2).mono
        fun t ht _ _ ↦ Ico_subset_Icc_self ht)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  let u_lim : ℝ → ℝ := fun t ↦ u_lim₂ t 0
  have hu_lim_meas : AEStronglyMeasurable u_lim (volume.restrict (Icc 0 T)) :=
    (continuous_apply 0).comp_aestronglyMeasurable hu_lim₂_meas
  have hu_lim_Icc : ∀ᵐ t ∂volume.restrict (Icc 0 T), u_lim t ∈ Icc (0 : ℝ) 1 :=
    hu_lim₂_U.mono fun t ht ↦ ht 0 trivial
  have hweak_s : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) →
      Tendsto (fun r ↦ ∫ t in 0..T, u_seq (φ r) t * ψ t) atTop
        (𝓝 (∫ t in 0..T, u_lim t * ψ t)) := fun ψ hψ ↦ hweak 0 ψ hψ
  let y_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦ sirTraj β γ T x₀ (u_seq (φ r))
  have hy_unif : TendstoUniformlyOn y_seq y_lim atTop (Icc 0 T) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hy_unif₁ ε hε)
      exact Filter.eventually_atTop.mpr
        ⟨N, fun r hr t ht ↦ hN (φ₂ r) (hr.trans (hφ₂_mono.id_le r)) t ht⟩
  have hy_lim_mem : ∀ t ∈ Icc 0 T, y_lim t ∈ probSimplex := fun t ht ↦
    isClosed_probSimplex.mem_of_tendsto (hy_unif.tendsto_at ht)
      (Eventually.of_forall fun r ↦
        sirTraj_mem_probSimplex (β := β) hT.le hγ hx₀ (hu_mem_adm (φ r)).1.integrableOn t ht)
  have hy_lim_cont : ContinuousOn y_lim (Icc 0 T) :=
    hy_unif.continuousOn (Eventually.of_forall fun r ↦
      (isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ hx₀
        (hu_mem_adm (φ r)).1.integrableOn).continuousOn hT.le).frequently
  have hy_lim_eq : ∀ t ∈ Icc 0 T, y_lim t =
      x₀ + ∫ s in (0 : ℝ)..t, sirField β γ (y_lim s) (u_lim s) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hF₀_tend : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, F₀ (y_seq r s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, F₀ (y_lim s))) := by
      simp_rw [← integral_Icc_eq_intervalIntegral_oce ht.1]
      obtain ⟨M₀, hM₀⟩ := (isCompact_probSimplex.image hF₀_cont).isBounded.subset_closedBall 0
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max M₀ 0)
        (Eventually.of_forall fun r ↦ (hF₀_cont.comp_continuousOn
          ((isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ hx₀
            (hu_mem_adm (φ r)).1.integrableOn).continuousOn hT.le |>.mono
            hsub)).aestronglyMeasurable measurableSet_Icc)
        (Eventually.of_forall fun r ↦ ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          have hm := hM₀ (mem_image_of_mem F₀ (sirTraj_mem_probSimplex (β := β) hT.le hγ hx₀
            (hu_mem_adm (φ r)).1.integrableOn s (hsub hs)))
          rw [Metric.mem_closedBall, dist_zero_right] at hm
          exact hm.trans (le_max_left M₀ 0))
        (continuousOn_const.integrableOn_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
          (hF₀_cont.tendsto (y_lim s)).comp (hy_unif.tendsto_at (hsub hs)))
    obtain ⟨M₁, hM₁⟩ := (isCompact_probSimplex.image (hF_cont 0)).isBounded.subset_closedBall 0
    set B₁ : ℝ := max M₁ 0
    have hB₁_nn : 0 ≤ B₁ := le_max_right M₁ 0
    have hF_diff_tend : Tendsto
        (fun r ↦ ∫ s in (0 : ℝ)..t, u_seq (φ r) s • (F 0 (y_seq r s) - F 0 (y_lim s))) atTop
        (𝓝 0) := by
      simp_rw [← integral_Icc_eq_intervalIntegral_oce ht.1]
      rw [show (0 : EuclideanSpace ℝ (Fin 3)) = ∫ _ in Icc 0 t, (0 : EuclideanSpace ℝ (Fin 3))
        by simp]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * B₁)
        (Eventually.of_forall fun r ↦
          (((hu_mem_adm (φ r)).1.integrableOn.aestronglyMeasurable.mono_set hsub).smul
            ((((hF_cont 0).comp_continuousOn
              ((isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ hx₀
                (hu_mem_adm (φ r)).1.integrableOn).continuousOn hT.le |>.mono hsub)).sub
              ((hF_cont 0).comp_continuousOn (hy_lim_cont.mono hsub))).aestronglyMeasurable
              measurableSet_Icc)))
        (Eventually.of_forall fun r ↦ ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          have hu_s := (hu_mem_adm (φ r)).1.2 s (hsub hs)
          have h1 := hM₁ (mem_image_of_mem (F 0) (sirTraj_mem_probSimplex (β := β) hT.le hγ hx₀
            (hu_mem_adm (φ r)).1.integrableOn s (hsub hs)))
          have h2 := hM₁ (mem_image_of_mem (F 0) (hy_lim_mem s (hsub hs)))
          rw [Metric.mem_closedBall, dist_zero_right] at h1 h2
          rw [norm_smul, Real.norm_of_nonneg hu_s.1]
          calc u_seq (φ r) s * ‖F 0 (y_seq r s) - F 0 (y_lim s)‖
            _ ≤ 1 * (‖F 0 (y_seq r s)‖ + ‖F 0 (y_lim s)‖) :=
                mul_le_mul hu_s.2.le (norm_sub_le _ _) (norm_nonneg _) zero_le_one
            _ ≤ 2 * B₁ := by linarith [le_max_left M₁ 0])
        (continuousOn_const.integrableOn_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          refine squeeze_zero_norm (fun r ↦ ?_)
            (tendsto_norm_zero.comp (by
              simpa only [sub_self] using
                (((hF_cont 0).tendsto (y_lim s)).comp (hy_unif.tendsto_at (hsub hs))).sub
                  (tendsto_const_nhds (x := F 0 (y_lim s)))))
          have hu_s := (hu_mem_adm (φ r)).1.2 s (hsub hs)
          rw [norm_smul, Real.norm_of_nonneg hu_s.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hu_s.2.le)
    have hF_weak_tend : Tendsto
        (fun r ↦ ∫ s in (0 : ℝ)..t, u_seq (φ r) s • F 0 (y_lim s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, u_lim s • F 0 (y_lim s))) :=
      Dynamics.tendsto_intervalIntegral_smul_of_tendsto_mul hT.le (left_mem_Icc.mpr hT.le) ht ht.1
        (R := 1)
        (fun r ↦ (hu_mem_adm (φ r)).1.integrableOn.aestronglyMeasurable)
        (fun r ↦ ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          have hu_s := (hu_mem_adm (φ r)).1.2 s hs
          rw [abs_of_nonneg hu_s.1]; exact hu_s.2.le)
        hu_lim_meas
        (hu_lim_Icc.mono fun s hs ↦ by rw [abs_of_nonneg hs.1]; exact hs.2)
        hweak_s (((hF_cont 0).comp_continuousOn hy_lim_cont).integrableOn_Icc)
    have hF_sum_tend : Tendsto
        (fun r ↦ ∫ s in (0 : ℝ)..t, u_seq (φ r) s • F 0 (y_seq r s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, u_lim s • F 0 (y_lim s))) := by
      have heq : ∀ r, ∫ s in (0 : ℝ)..t, u_seq (φ r) s • F 0 (y_seq r s) =
          (∫ s in (0 : ℝ)..t, u_seq (φ r) s • (F 0 (y_seq r s) - F 0 (y_lim s))) +
          (∫ s in (0 : ℝ)..t, u_seq (φ r) s • F 0 (y_lim s)) := fun r ↦ by
        have hi1 : IntervalIntegrable
            (fun s ↦ u_seq (φ r) s • (F 0 (y_seq r s) - F 0 (y_lim s))) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr <|
            (((hu_mem_adm (φ r)).1.integrableOn.mono_set hsub).smul_continuousOn
              (((hF_cont 0).comp_continuousOn
                ((isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ hx₀
                  (hu_mem_adm (φ r)).1.integrableOn).continuousOn hT.le |>.mono hsub)).sub
                ((hF_cont 0).comp_continuousOn (hy_lim_cont.mono hsub))) isCompact_Icc)
        have hi2 : IntervalIntegrable (fun s ↦ u_seq (φ r) s • F 0 (y_lim s)) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr <|
            (((hu_mem_adm (φ r)).1.integrableOn.mono_set hsub).smul_continuousOn
              ((hF_cont 0).comp_continuousOn (hy_lim_cont.mono hsub)) isCompact_Icc)
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [← smul_add, sub_add_cancel]
      simpa only [heq, zero_add] using hF_diff_tend.add hF_weak_tend
    have hrhs_tend : Tendsto (fun r ↦ y_seq r t) atTop
        (𝓝 (x₀ + ∫ s in (0 : ℝ)..t, sirField β γ (y_lim s) (u_lim s))) := by
      have hrewrite : ∀ r, y_seq r t =
          x₀ + ((∫ s in (0 : ℝ)..t, F₀ (y_seq r s)) +
            (∫ s in (0 : ℝ)..t, u_seq (φ r) s • F 0 (y_seq r s))) := fun r ↦ by
        have hs := (isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ hx₀
          (hu_mem_adm (φ r)).1.integrableOn).eq_add_intervalIntegral hT.le
          (hu_mem_adm (φ r)).1.integrableOn t ht
        have hi1 : IntervalIntegrable (fun s ↦ F₀ (y_seq r s)) volume 0 t :=
          (hF₀_cont.comp_continuousOn
            ((isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ hx₀
              (hu_mem_adm (φ r)).1.integrableOn).continuousOn hT.le
              |>.mono hsub)).intervalIntegrable_of_Icc ht.1
        have hi2 : IntervalIntegrable (fun s ↦ u_seq (φ r) s • F 0 (y_seq r s)) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr <|
            (((hu_mem_adm (φ r)).1.integrableOn.mono_set hsub).smul_continuousOn
              ((hF_cont 0).comp_continuousOn
                ((isCaratheodorySIRSolution_sirTraj (β := β) hT.le hγ hx₀
                  (hu_mem_adm (φ r)).1.integrableOn).continuousOn hT.le |>.mono hsub))
              isCompact_Icc)
        dsimp only [y_seq]
        rw [hs, ← intervalIntegral.integral_add hi1 hi2]
        congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [y_seq, F₀, F]; ext i; fin_cases i <;> simp <;> ring
      have hlim_eq : ∫ s in (0 : ℝ)..t, sirField β γ (y_lim s) (u_lim s) =
          (∫ s in (0 : ℝ)..t, F₀ (y_lim s)) + (∫ s in (0 : ℝ)..t, u_lim s • F 0 (y_lim s)) := by
        have hi1 : IntervalIntegrable (fun s ↦ F₀ (y_lim s)) volume 0 t :=
          (hF₀_cont.comp_continuousOn (hy_lim_cont.mono hsub)).intervalIntegrable_of_Icc ht.1
        have hu_lim_int : IntegrableOn u_lim (Icc 0 T) :=
          (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).mono' hu_lim_meas
            (hu_lim_Icc.mono fun s hs ↦ by rw [Real.norm_of_nonneg hs.1]; exact hs.2)
        have hi2 : IntervalIntegrable (fun s ↦ u_lim s • F 0 (y_lim s)) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr <|
            ((hu_lim_int.mono_set hsub).smul_continuousOn
              ((hF_cont 0).comp_continuousOn (hy_lim_cont.mono hsub)) isCompact_Icc)
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [F₀, F]; ext i; fin_cases i <;> simp <;> ring
      rw [hlim_eq]
      exact (tendsto_const_nhds.add (hF₀_tend.add hF_sum_tend)).congr fun r ↦ (hrewrite r).symm
    exact tendsto_nhds_unique (hy_unif.tendsto_at ht) hrhs_tend
  have hu_lim_int : IntegrableOn u_lim (Icc 0 T) :=
    (continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).mono' hu_lim_meas
      (hu_lim_Icc.mono fun t ht ↦ by rw [Real.norm_of_nonneg ht.1]; exact ht.2)
  have hy_lim_sol : IsCaratheodorySIRSolution β γ T u_lim x₀ y_lim := by
    have hy_lim_zero : y_lim 0 = x₀ := by
      simpa using hy_lim_eq 0 (left_mem_Icc.mpr hT.le)
    have hiff := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := y_lim) hT.le (integrableOn_sirField_oce β γ hu_lim_int hy_lim_cont)).mpr
      fun t ht ↦ by rw [hy_lim_zero]; exact hy_lim_eq t ht
    exact ⟨hy_lim_zero, hiff.1, hiff.2⟩
  have hy_lim_traj : EqOn y_lim (sirTraj β γ T x₀ u_lim) (Icc 0 T) :=
    eqOn_sirTraj_of_isCaratheodorySIRSolution hT.le hγ hx₀ hu_lim_int hy_lim_sol
  -- Step 2: Uniform cost tail bound `∫₀ᵀ c(u_seq (φ r)) ≤ M` for sufficiently large `r`.
  have hJ_φ_tend : Tendsto (fun r ↦ J (u_seq (φ r))) atTop (𝓝 J_inf) :=
    hu_tend.comp hφ_mono.tendsto_atTop
  have hJ_inf_ge : x₀ 0 - 1 ≤ J_inf :=
    le_csInf ⟨J (fun _ ↦ 0), mem_image_of_mem J h0_mem⟩ fun _ ⟨u, hu, heq⟩ ↦ by
      have hxT := sirTraj_mem_probSimplex (β := β) (t := T) hT.le hγ hx₀ hu.1.integrableOn
        (⟨hT.le, le_rfl⟩ : T ∈ Icc 0 T)
      have hS1 : sirTraj β γ T x₀ u T 0 ≤ 1 := coord_le_one_of_mem_probSimplex hxT 0
      have hc_nn : 0 ≤ ∫ t in 0..T, c (u t) := by
        rw [← integral_Icc_eq_intervalIntegral_oce hT.le]
        exact setIntegral_nonneg measurableSet_Icc fun t ht ↦
          hc.isNonnegMarginalBarrierCost.nonneg_of_mem_Ico (hu.1.2 t ht)
      rw [← heq]
      dsimp only [J]
      rw [sirObjective_def, sirTraj_zero]
      nlinarith
  set M : ℝ := (J_inf + 2) / lam
  have hM_pos : 0 < M := div_pos (by linarith [hx₀.1]) hlam
  have hc_int_le : ∀ᶠ r in atTop, ∫ t in 0..T, c (u_seq (φ r) t) ≤ M := by
    filter_upwards [(hJ_φ_tend.eventually_lt_const (by linarith : J_inf < J_inf + 1)).mono
      fun _ hr ↦ hr.le] with r hr
    have hxT := sirTraj_mem_probSimplex (β := β) (t := T) hT.le hγ hx₀
      (hu_mem_adm (φ r)).1.integrableOn (⟨hT.le, le_rfl⟩ : T ∈ Icc 0 T)
    have hS1 : sirTraj β γ T x₀ (u_seq (φ r)) T 0 ≤ 1 := coord_le_one_of_mem_probSimplex hxT 0
    have hJ_eq : J (u_seq (φ r)) =
        x₀ 0 - sirTraj β γ T x₀ (u_seq (φ r)) T 0 + lam * ∫ t in 0..T, c (u_seq (φ r) t) := by
      dsimp only [J]
      rw [sirObjective_def, sirTraj_zero]
    rw [le_div_iff₀' hlam]
    linarith [hx₀.1]
  -- Step 3: Barrier nullity of `{t ∈ [0, T] | u_lim t = 1}`.
  let u₀ : ℝ → ℝ := hu_lim_meas.mk u_lim
  have hu₀_meas : Measurable u₀ := hu_lim_meas.measurable_mk
  have hu₀_ae : u_lim =ᵐ[volume.restrict (Icc 0 T)] u₀ := hu_lim_meas.ae_eq_mk
  have hu₀_Icc : ∀ᵐ t ∂volume.restrict (Icc 0 T), u₀ t ∈ Icc (0 : ℝ) 1 :=
    hu_lim_Icc.congr (hu₀_ae.mono fun t ht ↦ by simp [ht])
  let A : Set ℝ := Icc 0 T ∩ {t | 1 ≤ u₀ t}
  have hA_meas : MeasurableSet A := measurableSet_Icc.inter (hu₀_meas measurableSet_Ici)
  have hA_sub : A ⊆ Icc 0 T := inter_subset_left
  have hA_fin : volume A ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hA_sub) measure_Icc_lt_top)
  have hA_u_lim_ae : ∀ᵐ t ∂volume.restrict A, u_lim t = 1 := by
    have hr := ae_restrict_of_ae_restrict_of_subset hA_sub (hu₀_ae.and hu₀_Icc)
    filter_upwards [hr, ae_restrict_mem hA_meas] with t ⟨hae, hmem⟩ htA
    simp only [A, mem_inter_iff, mem_ofPred_eq] at htA
    linarith [hae, hmem.2, htA.2]
  have hA_tend : Tendsto (fun r ↦ ∫ t in A, (1 - u_seq (φ r) t)) atTop (𝓝 0) := by
    have hind_int : IntegrableOn (A.indicator (fun _ : ℝ ↦ (1 : ℝ))) (Icc 0 T) :=
      (continuousOn_const.integrableOn_Icc).indicator hA_meas
    have h1 := hweak_s (A.indicator (fun _ : ℝ ↦ (1 : ℝ))) hind_int
    have heq_r : ∀ r, ∫ t in 0..T, u_seq (φ r) t * A.indicator (fun _ : ℝ ↦ (1 : ℝ)) t =
        ∫ t in A, u_seq (φ r) t := fun r ↦ by
      rw [← integral_Icc_eq_intervalIntegral_oce hT.le,
        show (fun t ↦ u_seq (φ r) t * A.indicator (fun _ : ℝ ↦ (1 : ℝ)) t) =
          A.indicator (u_seq (φ r)) by ext t; by_cases ht : t ∈ A <;> simp [ht],
        setIntegral_indicator hA_meas, inter_eq_right.mpr hA_sub]
    have heq_lim : ∫ t in 0..T, u_lim t * A.indicator (fun _ : ℝ ↦ (1 : ℝ)) t = volume.real A := by
      rw [← integral_Icc_eq_intervalIntegral_oce hT.le,
        show (fun t ↦ u_lim t * A.indicator (fun _ : ℝ ↦ (1 : ℝ)) t) =
          A.indicator u_lim by ext t; by_cases ht : t ∈ A <;> simp [ht],
        setIntegral_indicator hA_meas, inter_eq_right.mpr hA_sub,
        integral_congr_ae hA_u_lim_ae, MeasureTheory.integral_const, smul_eq_mul, mul_one,
        Measure.real, Measure.restrict_apply_univ]
      rfl
    simp only [heq_r, heq_lim] at h1
    have hsub_eq : ∀ r, ∫ t in A, (1 - u_seq (φ r) t) = volume.real A - ∫ t in A, u_seq (φ r) t :=
      fun r ↦ by
        rw [MeasureTheory.integral_sub (integrableOn_const (hs := hA_fin))
          ((hu_mem_adm (φ r)).1.integrableOn.mono_set hA_sub),
          MeasureTheory.integral_const, smul_eq_mul, mul_one,
          Measure.real, Measure.restrict_apply_univ]
        rfl
    simpa only [hsub_eq, sub_self] using (tendsto_const_nhds (x := volume.real A)).sub h1
  have hvolA_le : ∀ θ ∈ Ioo (0 : ℝ) 1, volume.real A ≤ M / c θ := by
    intro θ hθ
    let u_r : ℕ → ℝ → ℝ := fun r ↦
      ((hu_mem_adm (φ r)).1.1.aestronglyMeasurable).mk (u_seq (φ r))
    have hu_r_meas : ∀ r, Measurable (u_r r) := fun r ↦
      ((hu_mem_adm (φ r)).1.1.aestronglyMeasurable).measurable_mk
    have hu_r_ae : ∀ r, u_seq (φ r) =ᵐ[volume.restrict (Icc 0 T)] u_r r := fun r ↦
      ((hu_mem_adm (φ r)).1.1.aestronglyMeasurable).ae_eq_mk
    let B₁ : ℕ → Set ℝ := fun r ↦ A ∩ {t | u_r r t < θ}
    let B₂ : ℕ → Set ℝ := fun r ↦ A ∩ {t | θ ≤ u_r r t}
    have hB₁_m : ∀ r, MeasurableSet (B₁ r) := fun r ↦
      hA_meas.inter ((hu_r_meas r) measurableSet_Iio)
    have hB₂_m : ∀ r, MeasurableSet (B₂ r) := fun r ↦
      hA_meas.inter ((hu_r_meas r) measurableSet_Ici)
    have hB_union : ∀ r, B₁ r ∪ B₂ r = A := fun r ↦ by
      ext t; simp only [B₁, B₂, mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left, fun ht ↦ (lt_or_ge _ _).imp (⟨ht, ·⟩) (⟨ht, ·⟩)⟩
    have hB_disj : ∀ r, Disjoint (B₁ r) (B₂ r) := fun r ↦
      disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [B₁, B₂, mem_inter_iff, mem_ofPred_eq] at h1 h2; linarith
    have hB₁_tend : Tendsto (fun r ↦ volume.real (B₁ r)) atTop (𝓝 0) := by
      have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
      refine squeeze_zero (fun r ↦ ENNReal.toReal_nonneg) (fun r ↦ ?_)
        (by simpa using hA_tend.div_const (1 - θ))
      have hB₁_sub : B₁ r ⊆ A := inter_subset_left
      have hB₁_fin : volume (B₁ r) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono hB₁_sub) hA_fin.lt_top).ne
      rw [le_div_iff₀' h1θ]
      calc (1 - θ) * volume.real (B₁ r)
        _ = ∫ _ in B₁ r, (1 - θ) := by
            rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm]
            congr 1; simp [Measure.real]
        _ ≤ ∫ t in B₁ r, (1 - u_seq (φ r) t) := by
            have hae_le : ∀ᵐ t ∂volume.restrict (B₁ r), 1 - θ ≤ 1 - u_seq (φ r) t := by
              filter_upwards [ae_restrict_of_ae_restrict_of_subset (hB₁_sub.trans hA_sub)
                (hu_r_ae r), ae_restrict_mem (hB₁_m r)] with t hae ht
              simp only [B₁, mem_inter_iff, mem_ofPred_eq] at ht
              linarith [hae, ht.2]
            exact integral_mono_ae (integrableOn_const (hs := hB₁_fin))
              (((continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).sub
                (hu_mem_adm (φ r)).1.integrableOn).mono_set (hB₁_sub.trans hA_sub)) hae_le
        _ ≤ ∫ t in A, (1 - u_seq (φ r) t) :=
            setIntegral_mono_set (((continuousOn_const (c := (1 : ℝ)).integrableOn_Icc).sub
              (hu_mem_adm (φ r)).1.integrableOn).mono_set hA_sub)
              (ae_restrict_of_forall_mem hA_meas fun t ht ↦
                sub_nonneg.mpr ((hu_mem_adm (φ r)).1.2 t (hA_sub ht)).2.le)
              (Eventually.of_forall hB₁_sub)
    have hcθ_pos : 0 < c θ := by
      rw [← hc.isNonnegMarginalBarrierCost.map_zero]
      exact hc.isNonnegMarginalBarrierCost.strictMonoOn_Ico
        (left_mem_Ico.mpr zero_lt_one) (Ioo_subset_Ico_self hθ) hθ.1
    have hB₂_le : ∀ᶠ r in atTop, volume.real (B₂ r) ≤ M / c θ := by
      filter_upwards [hc_int_le] with r hr
      have hB₂_sub : B₂ r ⊆ A := inter_subset_left
      have hB₂_fin : volume (B₂ r) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono hB₂_sub) hA_fin.lt_top).ne
      rw [le_div_iff₀' hcθ_pos]
      calc c θ * volume.real (B₂ r)
        _ = ∫ _ in B₂ r, c θ := by
            rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm]
            congr 1; simp [Measure.real]
        _ ≤ ∫ t in B₂ r, c (u_seq (φ r) t) := by
            have hae_le : ∀ᵐ t ∂volume.restrict (B₂ r), c θ ≤ c (u_seq (φ r) t) := by
              filter_upwards [ae_restrict_of_ae_restrict_of_subset (hB₂_sub.trans hA_sub)
                (hu_r_ae r), ae_restrict_mem (hB₂_m r)] with t hae ht
              simp only [B₂, mem_inter_iff, mem_ofPred_eq] at ht
              have hu_mem := (hu_mem_adm (φ r)).1.2 t (hA_sub ht.1)
              exact hc.isNonnegMarginalBarrierCost.strictMonoOn_Ico.monotoneOn
                (Ioo_subset_Ico_self hθ) hu_mem (hae ▸ ht.2)
            exact integral_mono_ae (integrableOn_const (hs := hB₂_fin))
              ((hu_mem_adm (φ r)).2.mono_set (hB₂_sub.trans hA_sub)) hae_le
        _ ≤ ∫ t in Icc 0 T, c (u_seq (φ r) t) :=
            setIntegral_mono_set (hu_mem_adm (φ r)).2
              (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
                hc.isNonnegMarginalBarrierCost.nonneg_of_mem_Ico ((hu_mem_adm (φ r)).1.2 t ht))
              (Eventually.of_forall (hB₂_sub.trans hA_sub))
        _ = ∫ t in 0..T, c (u_seq (φ r) t) :=
            integral_Icc_eq_intervalIntegral_oce hT.le (fun t ↦ c (u_seq (φ r) t))
        _ ≤ M := hr
    have hsum_tend : Tendsto (fun r ↦ volume.real (B₁ r) + volume.real (B₂ r)) atTop
        (𝓝 (volume.real A)) := by
      have heq : ∀ r, volume.real (B₁ r) + volume.real (B₂ r) = volume.real A := fun r ↦ by
        rw [← measureReal_union (hB_disj r) (hB₂_m r), hB_union r]
      simpa only [heq] using tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hsum_tend
      (by simpa using hB₁_tend.add (tendsto_const_nhds (x := M / c θ)))
      (hB₂_le.mono fun r hr ↦ add_le_add_right hr _)
  have hvolA_zero : volume A = 0 := by
    have hlim0 : Tendsto (fun θ : ℝ ↦ M / c θ) (𝓝[<] 1) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hc.tendsto_one
    have hle0 : volume.real A ≤ 0 :=
      ge_of_tendsto hlim0 (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) hvolA_le)
    exact (measureReal_eq_zero_iff hA_fin).mp (le_antisymm hle0 ENNReal.toReal_nonneg)
  -- Step 4: Construct the `[0, 1)`-valued measurable control `u_meas` and prove `L¹` optimality.
  let u_meas : ℝ → ℝ := fun t ↦ if 0 ≤ u₀ t ∧ u₀ t < 1 then u₀ t else 0
  have hu_meas_m : Measurable u_meas :=
    Measurable.ite ((hu₀_meas measurableSet_Ici).inter (hu₀_meas measurableSet_Iio))
      hu₀_meas measurable_const
  have hu_meas_Ico : ∀ t, u_meas t ∈ Ico (0 : ℝ) 1 := fun t ↦ by
    dsimp only [u_meas]; split_ifs with h
    · exact h
    · exact left_mem_Ico.mpr zero_lt_one
  have hu_meas_adm : IsAdmissibleControl T u_meas :=
    isAdmissibleControl_of_aestronglyMeasurable hu_meas_m.aestronglyMeasurable
      fun t _ ↦ hu_meas_Ico t
  have hu_lim_eq_meas : u_lim =ᵐ[volume.restrict (Icc 0 T)] u_meas := by
    have hnotA : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∉ A := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
      have : {t | ¬ t ∉ A} ∩ Icc 0 T = A := by
        ext t; simp only [A, mem_inter_iff, mem_ofPred_eq, not_not]; tauto
      rw [this, hvolA_zero]
    filter_upwards [hu₀_ae, hu₀_Icc, hnotA, ae_restrict_mem measurableSet_Icc] with
      t hae hmem hnA ht
    have hlt1 : u₀ t < 1 := by
      by_contra hge
      exact hnA ⟨ht, le_of_not_gt hge⟩
    dsimp only [u_meas]
    split_ifs with h
    · exact hae
    · exact absurd ⟨hmem.1, hlt1⟩ h
  have hy_meas_eq : EqOn (sirTraj β γ T x₀ u_meas) y_lim (Icc 0 T) :=
    (sirTraj_eqOn_of_ae_eq hT.le hγ hx₀ hu_meas_adm.integrableOn hu_lim_int
      hu_lim_eq_meas.symm).trans hy_lim_traj.symm
  -- Monotone exhaustion `E k = {t ∈ [0, T] | u_meas t ≤ 1 - 1 / (k + 2)}`.
  let b : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hb_Ico : ∀ k, b k ∈ Ico (0 : ℝ) 1 := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    refine ⟨?_, sub_lt_self 1 (div_pos zero_lt_one hpos)⟩
    have : 1 / ((k : ℝ) + 2) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    linarith
  let E : ℕ → Set ℝ := fun k ↦ Icc 0 T ∩ {t | u_meas t ≤ b k}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    measurableSet_Icc.inter (hu_meas_m measurableSet_Iic)
  have hE_mono : Monotone E := fun k m hkm t ht ↦ by
    refine ⟨ht.1, show u_meas t ≤ b m from ht.2.trans ?_⟩
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hkm' : (k : ℝ) + 2 ≤ (m : ℝ) + 2 := by
      exact_mod_cast Nat.add_le_add_right hkm 2
    exact sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one hk hkm') 1
  have hE_union : (⋃ k, E k) = Icc 0 T := by
    ext t; simp only [E, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ ?_⟩
    have hpos : 0 < 1 - u_meas t := sub_pos.mpr (hu_meas_Ico t).2
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - u_meas t))
    refine ⟨k, ht, ?_⟩
    have hk2 : 1 / (1 - u_meas t) < (k : ℝ) + 2 := by linarith
    have hle : 1 / ((k : ℝ) + 2) ≤ 1 - u_meas t := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < ((k : ℝ) + 2) * (1 - u_meas t) := (div_lt_iff₀ hpos).mp hk2
      linarith
    dsimp only [b]; linarith
  let c_ext : ℝ → ℝ := (Ico (0 : ℝ) 1).piecewise c 0
  have hc_ext_meas : Measurable c_ext :=
    (hc.isNonnegMarginalBarrierCost.continuousOn.mono
      hc.isNonnegMarginalBarrierCost.Ico_subset).measurable_piecewise
      continuousOn_const measurableSet_Ico
  have hcu_eq : (fun t ↦ c (u_meas t)) = c_ext ∘ u_meas := by
    funext t; exact (Set.piecewise_eq_of_mem _ _ _ (hu_meas_Ico t)).symm
  have hcu_meas : Measurable (fun t ↦ c (u_meas t)) :=
    hcu_eq ▸ (hc_ext_meas.comp hu_meas_m)
  let d_ext : ℝ → ℝ := (Ico (0 : ℝ) 1).piecewise (deriv c) 0
  have hd_ext_meas : Measurable d_ext :=
    (hc.isNonnegMarginalBarrierCost.continuousOn_deriv.mono
      hc.isNonnegMarginalBarrierCost.Ico_subset).measurable_piecewise
      continuousOn_const measurableSet_Ico
  set L : ℝ := (J_inf - (x₀ 0 - y_lim T 0)) / lam
  have hcu_Ek_int : ∀ k : ℕ, IntegrableOn (fun t ↦ c (u_meas t)) (E k) := fun k ↦ by
    have hEk_fin : volume (E k) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono inter_subset_left) measure_Icc_lt_top).ne
    refine (integrableOn_const (hs := hEk_fin) (C := c (b k))).mono'
      hcu_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hE_meas k)] with t ht
    have hu_mem := hu_meas_Ico t
    rw [Real.norm_of_nonneg (hc.isNonnegMarginalBarrierCost.nonneg_of_mem_Ico hu_mem)]
    exact hc.isNonnegMarginalBarrierCost.strictMonoOn_Ico.monotoneOn hu_mem (hb_Ico k) ht.2
  have hEk_bound : ∀ k : ℕ, ∫ t in E k, c (u_meas t) ≤ L := by
    intro k
    let ψ_k : ℝ → ℝ := (E k).indicator (fun t ↦ d_ext (u_meas t))
    have hψ_meas : Measurable ψ_k := (hd_ext_meas.comp hu_meas_m).indicator (hE_meas k)
    have hψ_bdd : ∀ t, ‖ψ_k t‖ ≤ deriv c (b k) := fun t ↦ by
      dsimp only [ψ_k]
      by_cases ht : t ∈ E k
      · rw [indicator_of_mem ht]
        have hu_mem := hu_meas_Ico t
        have hd_eq : d_ext (u_meas t) = deriv c (u_meas t) :=
          Set.piecewise_eq_of_mem _ _ _ hu_mem
        rw [hd_eq]
        have hnn : 0 ≤ deriv c (u_meas t) :=
          hc.isNonnegMarginalBarrierCost.deriv_nonneg_of_nonneg
            (hc.isNonnegMarginalBarrierCost.Ico_subset hu_mem) hu_mem.1
        rw [Real.norm_of_nonneg hnn]
        exact hc.isNonnegMarginalBarrierCost.strictMonoOn_deriv.monotoneOn
          (hc.isNonnegMarginalBarrierCost.Ico_subset hu_mem)
          (hc.isNonnegMarginalBarrierCost.Ico_subset (hb_Ico k)) ht.2
      · rw [indicator_of_notMem ht, norm_zero]
        exact hc.isNonnegMarginalBarrierCost.deriv_nonneg_of_nonneg
          (hc.isNonnegMarginalBarrierCost.Ico_subset (hb_Ico k)) (hb_Ico k).1
    have hψ_int : IntegrableOn ψ_k (Icc 0 T) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := deriv c (b k))).mono'
        hψ_meas.aestronglyMeasurable (Eventually.of_forall hψ_bdd)
    have hEk_sub : E k ⊆ Icc 0 T := inter_subset_left
    have hψ_um_int : IntegrableOn (fun t ↦ ψ_k t * u_meas t) (Icc 0 T) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := deriv c (b k))).mono'
        (hψ_meas.mul hu_meas_m).aestronglyMeasurable (Eventually.of_forall fun t ↦ by
          have hu_mem := hu_meas_Ico t
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu_mem.1]
          exact (mul_le_of_le_one_right (norm_nonneg _) hu_mem.2.le).trans (hψ_bdd t))
    have hstep_r : ∀ r, (∫ t in E k, c (u_meas t)) - (∫ t in Icc 0 T, ψ_k t * u_meas t) +
        (∫ t in 0..T, u_seq (φ r) t * ψ_k t) ≤ ∫ t in 0..T, c (u_seq (φ r) t) := by
      intro r
      have hi1 : IntegrableOn ((E k).indicator (fun s ↦ c (u_meas s))) (Icc 0 T) := by
        rw [integrableOn_indicator_iff (hE_meas k).nullMeasurableSet, inter_comm (E k) (Icc 0 T),
          inter_eq_right.mpr hEk_sub]
        exact hcu_Ek_int k
      have hi3 : IntegrableOn (fun t ↦ u_seq (φ r) t * ψ_k t) (Icc 0 T) :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := deriv c (b k))).mono'
          ((hu_mem_adm (φ r)).1.1.aestronglyMeasurable.mul hψ_meas.aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
            have hu_mem := (hu_mem_adm (φ r)).1.2 t ht
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu_mem.1]
            exact (mul_le_of_le_one_left (norm_nonneg _) hu_mem.2.le).trans (hψ_bdd t))
      have hlhs_eq : (∫ t in E k, c (u_meas t)) - (∫ t in Icc 0 T, ψ_k t * u_meas t) +
          (∫ t in 0..T, u_seq (φ r) t * ψ_k t) =
          ∫ t in Icc 0 T, ((E k).indicator (fun s ↦ c (u_meas s)) t - ψ_k t * u_meas t +
            u_seq (φ r) t * ψ_k t) := by
        have hEk_eq : ∫ t in E k, c (u_meas t) =
            ∫ t in Icc 0 T, (E k).indicator (fun s ↦ c (u_meas s)) t := by
          rw [setIntegral_indicator (hE_meas k), inter_eq_right.mpr hEk_sub]
        rw [hEk_eq, ← integral_Icc_eq_intervalIntegral_oce hT.le,
          ← MeasureTheory.integral_sub hi1 hψ_um_int]
        symm
        exact MeasureTheory.integral_add (hi1.sub hψ_um_int) hi3
      rw [hlhs_eq, ← integral_Icc_eq_intervalIntegral_oce hT.le]
      refine setIntegral_mono_on ((hi1.sub hψ_um_int).add hi3)
        (hu_mem_adm (φ r)).2 measurableSet_Icc fun t ht ↦ ?_
      by_cases htE : t ∈ E k
      · have hψ_t : ψ_k t = deriv c (u_meas t) := by
          dsimp only [ψ_k]
          rw [indicator_of_mem htE]
          exact Set.piecewise_eq_of_mem _ _ _ (hu_meas_Ico t)
        rw [indicator_of_mem htE, hψ_t]
        have hconv : deriv c (u_meas t) * (u_seq (φ r) t - u_meas t) ≤
            c (u_seq (φ r) t) - c (u_meas t) := by
          rcases eq_or_ne (u_meas t) (u_seq (φ r) t) with heq | hne
          · rw [heq]; ring_nf; exact le_rfl
          · exact (hc.isNonnegMarginalBarrierCost.deriv_mul_sub_lt_sub
              (hc.isNonnegMarginalBarrierCost.Ico_subset (hu_meas_Ico t))
              (hc.isNonnegMarginalBarrierCost.Ico_subset ((hu_mem_adm (φ r)).1.2 t ht)) hne).le
        linarith
      · have hψ_t : ψ_k t = 0 := indicator_of_notMem htE _
        rw [indicator_of_notMem htE, hψ_t, zero_mul, mul_zero, sub_zero, add_zero]
        exact hc.isNonnegMarginalBarrierCost.nonneg_of_mem_Ico ((hu_mem_adm (φ r)).1.2 t ht)
    have hrhs_tend : Tendsto (fun r ↦ ∫ t in 0..T, c (u_seq (φ r) t)) atTop (𝓝 L) := by
      have heq : ∀ r, ∫ t in 0..T, c (u_seq (φ r) t) =
          (J (u_seq (φ r)) - (x₀ 0 - y_seq r T 0)) / lam := fun r ↦ by
        have hJ : J (u_seq (φ r)) = x₀ 0 - y_seq r T 0 + lam * ∫ t in 0..T, c (u_seq (φ r) t) := by
          dsimp only [J]
          rw [sirObjective_def, sirTraj_zero]
        field_simp [hlam.ne']; linarith
      simp only [heq]
      have hyT_tend : Tendsto (fun r ↦ y_seq r T 0) atTop (𝓝 (y_lim T 0)) :=
        ((oceCoordCLM 0).continuous.tendsto _).comp
          (hy_unif.tendsto_at (⟨hT.le, le_rfl⟩ : T ∈ Icc 0 T))
      exact (hJ_φ_tend.sub (tendsto_const_nhds.sub hyT_tend)).div_const lam
    have hlhs_tend : Tendsto
        (fun r ↦ (∫ t in E k, c (u_meas t)) - (∫ t in Icc 0 T, ψ_k t * u_meas t) +
          (∫ t in 0..T, u_seq (φ r) t * ψ_k t)) atTop
        (𝓝 (∫ t in E k, c (u_meas t))) := by
      have hweak_k := hweak_s ψ_k hψ_int
      have hlim_eq : ∫ t in 0..T, u_lim t * ψ_k t = ∫ t in Icc 0 T, ψ_k t * u_meas t := by
        rw [← integral_Icc_eq_intervalIntegral_oce hT.le]
        refine integral_congr_ae ?_
        filter_upwards [hu_lim_eq_meas] with t ht
        rw [ht, mul_comm]
      rw [hlim_eq] at hweak_k
      simpa only [sub_add_cancel] using
        (tendsto_const_nhds (x := (∫ t in E k, c (u_meas t)) -
          (∫ t in Icc 0 T, ψ_k t * u_meas t))).add hweak_k
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hstep_r)
  have hL_nn : 0 ≤ L := (MeasureTheory.integral_nonneg fun t ↦
    hc.isNonnegMarginalBarrierCost.nonneg_of_mem_Ico (hu_meas_Ico t)).trans
    (hEk_bound 0)
  have hlint_le : (∫⁻ t in Icc 0 T, ENNReal.ofReal (c (u_meas t))) ≤ ENNReal.ofReal L := by
    let f : ℕ → ℝ → ℝ≥0∞ := fun k ↦ (E k).indicator (fun t ↦ ENNReal.ofReal (c (u_meas t)))
    have hf_meas : ∀ k, Measurable (f k) := fun k ↦
      (ENNReal.measurable_ofReal.comp hcu_meas).indicator (hE_meas k)
    have hf_mono : Monotone f := fun k m hkm t ↦
      indicator_le_indicator_of_subset (hE_mono hkm) (fun _ ↦ bot_le) t
    have hsup_eq : (⨆ k, f k) = (Icc 0 T).indicator (fun t ↦ ENNReal.ofReal (c (u_meas t))) := by
      ext t; rw [iSup_apply]
      by_cases ht : t ∈ Icc 0 T
      · rw [indicator_of_mem ht]
        have htU : t ∈ ⋃ k, E k := hE_union.symm ▸ ht
        obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp htU
        refine le_antisymm (iSup_le fun k ↦ indicator_le_self _ _ t) ?_
        calc ENNReal.ofReal (c (u_meas t))
          _ = f k₀ t := (indicator_of_mem hk₀ (fun s ↦ ENNReal.ofReal (c (u_meas s)))).symm
          _ ≤ ⨆ k, f k t := le_iSup (fun k ↦ f k t) k₀
      · rw [indicator_of_notMem ht]
        have h0 : ∀ k, f k t = 0 := fun k ↦ indicator_of_notMem (fun (h : t ∈ E k) ↦ ht h.1) _
        simp [h0]
    rw [← lintegral_indicator measurableSet_Icc, ← hsup_eq]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hf_meas hf_mono]
    refine iSup_le fun k ↦ ?_
    dsimp only [f]
    rw [lintegral_indicator (hE_meas k), ← ofReal_integral_eq_lintegral_ofReal (hcu_Ek_int k)
      (Eventually.of_forall fun t ↦
        hc.isNonnegMarginalBarrierCost.nonneg_of_mem_Ico (hu_meas_Ico t))]
    exact ENNReal.ofReal_le_ofReal (hEk_bound k)
  have hcu_meas_int : IntegrableOn (fun t ↦ c (u_meas t)) (Icc 0 T) :=
    ⟨hcu_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t ↦
        hc.isNonnegMarginalBarrierCost.nonneg_of_mem_Ico (hu_meas_Ico t))).mpr
        (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  have hcu_meas_int_le : ∫ t in 0..T, c (u_meas t) ≤ L := by
    rw [← integral_Icc_eq_intervalIntegral_oce hT.le,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun t ↦
          hc.isNonnegMarginalBarrierCost.nonneg_of_mem_Ico (hu_meas_Ico t))
        hcu_meas.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
      (ENNReal.toReal_ofReal hL_nn)
  have hu_meas_opt : IsOptimalAdmissibleControl β γ lam T c x₀ u_meas := by
    refine ⟨hu_meas_adm, hcu_meas_int, fun v hv hcv ↦ ?_⟩
    have hJv : J_inf ≤ J v := csInf_le hJ_bdd (mem_image_of_mem J ⟨hv, hcv⟩)
    have hJu : J u_meas ≤ J_inf := by
      have heq : J u_meas = x₀ 0 - y_lim T 0 + lam * ∫ t in 0..T, c (u_meas t) := by
        dsimp only [J]
        rw [sirObjective_def, sirTraj_zero, hy_meas_eq (⟨hT.le, le_rfl⟩ : T ∈ Icc 0 T)]
      have hmul : lam * ∫ t in 0..T, c (u_meas t) ≤ J_inf - (x₀ 0 - y_lim T 0) :=
        (le_div_iff₀' hlam).mp hcu_meas_int_le
      linarith
    exact hJu.trans hJv
  obtain ⟨_, _, _, hopt_adm, hopt_cl, hdecl⟩ :=
    exists_continuous_rep_terminal_decline_of_isOptimalAdmissibleControl
      hβ hγ hlam hT hx₀ hc hu_meas_opt
  exact ⟨_, hopt_adm, hopt_cl, hdecl⟩

end ExistenceAndUpgrade

/-! ### Section 5 COVID-19 Benchmark Instantiation -/

section CovidBenchmark

/-- Normalized initial state `[S(0), I(0), R(0)]ᵀ` for the Section 5 COVID-19 benchmark
(`N = 10^7`, `I(0) = 200`, `R(0) = 0`, `S(0) = N - 200`). -/
noncomputable def covidBenchmarkInit : EuclideanSpace ℝ (Fin 3) :=
  sirVec ((10 ^ 7 - 200 : ℝ) / 10 ^ 7) ((200 : ℝ) / 10 ^ 7) 0

/-- Baseline transmission rate `β = 0.3` for the Section 5 COVID-19 benchmark. -/
noncomputable def covidBenchmarkBeta : ℝ := 3 / 10

/-- Baseline recovery rate `γ = 0.1` for the Section 5 COVID-19 benchmark. -/
noncomputable def covidBenchmarkGamma : ℝ := 1 / 10

/-- Planning horizon `T = 120` days for the Section 5 COVID-19 benchmark. -/
def covidBenchmarkHorizon : ℝ := 120

theorem covidBenchmarkInit_mem_probSimplex : covidBenchmarkInit ∈ probSimplex := by
  simp only [covidBenchmarkInit, mem_probSimplex_iff, sirVec_apply_zero, sirVec_apply_one,
    sirVec_apply_two]
  norm_num

theorem covidBenchmarkInit_zero_pos : 0 < covidBenchmarkInit 0 := by
  simp only [covidBenchmarkInit, sirVec_apply_zero]
  norm_num

theorem covidBenchmarkInit_one_pos : 0 < covidBenchmarkInit 1 := by
  simp only [covidBenchmarkInit, sirVec_apply_one]
  norm_num

theorem covidBenchmark_basicReprodNum :
    basicReprodNum covidBenchmarkBeta covidBenchmarkGamma = 3 := by
  rw [basicReprodNum_def, covidBenchmarkBeta, covidBenchmarkGamma]
  norm_num

/-- **Section 5 COVID-19 benchmark theorem**: for `N = 10^7`, `I(0) = 200`, `R(0) = 0`,
`S(0) = N - 200`, `T = 120`, `β = 0.3`, `γ = 0.1`, barrier cost `c = c₃`, and any `λ > 0`,
there exists a continuous optimal control `u` on `[0, 120]` that is both `L¹`-optimal and
classical-optimal and strictly decreases (`u'(t) < 0`) on a non-degenerate terminal interval
`[τ, 120]` (`0 ≤ τ < 120`). -/
theorem covidBenchmark_exists_optimal_strict_decline {lam : ℝ} (hlam : 0 < lam) :
    ∃ u : ℝ → ℝ,
      IsOptimalAdmissibleControl covidBenchmarkBeta covidBenchmarkGamma lam
        covidBenchmarkHorizon costC3 covidBenchmarkInit u ∧
      IsOptimalClassicalControl covidBenchmarkBeta covidBenchmarkGamma lam
        covidBenchmarkHorizon costC3 covidBenchmarkInit u ∧
      ∃ τ ∈ Ico (0 : ℝ) covidBenchmarkHorizon,
        StrictAntiOn u (Icc τ covidBenchmarkHorizon) ∧
        ∀ t ∈ Icc τ covidBenchmarkHorizon,
          0 < sirTraj covidBenchmarkBeta covidBenchmarkGamma
            covidBenchmarkHorizon covidBenchmarkInit u t 0 ∧
          0 < sirTraj covidBenchmarkBeta covidBenchmarkGamma
            covidBenchmarkHorizon covidBenchmarkInit u t 1 ∧
          sirAdjoint covidBenchmarkBeta covidBenchmarkGamma
            covidBenchmarkHorizon covidBenchmarkInit u t 0 < 0 ∧
          u t ∈ Ioo (0 : ℝ) 1 ∧
          lam * deriv costC3 (u t) -
            sirSwitchingSignal covidBenchmarkBeta covidBenchmarkGamma
              covidBenchmarkHorizon covidBenchmarkInit u t = 0 ∧
          HasDerivWithinAt u
            ((covidBenchmarkBeta * covidBenchmarkGamma *
              sirTraj covidBenchmarkBeta covidBenchmarkGamma
                covidBenchmarkHorizon covidBenchmarkInit u t 0 *
              sirTraj covidBenchmarkBeta covidBenchmarkGamma
                covidBenchmarkHorizon covidBenchmarkInit u t 1 *
              sirAdjoint covidBenchmarkBeta covidBenchmarkGamma
                covidBenchmarkHorizon covidBenchmarkInit u t 0) /
              (lam * deriv (deriv costC3) (u t)))
            (Icc 0 covidBenchmarkHorizon) t ∧
          (covidBenchmarkBeta * covidBenchmarkGamma *
            sirTraj covidBenchmarkBeta covidBenchmarkGamma
              covidBenchmarkHorizon covidBenchmarkInit u t 0 *
            sirTraj covidBenchmarkBeta covidBenchmarkGamma
              covidBenchmarkHorizon covidBenchmarkInit u t 1 *
            sirAdjoint covidBenchmarkBeta covidBenchmarkGamma
              covidBenchmarkHorizon covidBenchmarkInit u t 0) /
            (lam * deriv (deriv costC3) (u t)) < 0 := by
  have hβ : 0 < covidBenchmarkBeta := by rw [covidBenchmarkBeta]; norm_num
  have hγ : 0 < covidBenchmarkGamma := by rw [covidBenchmarkGamma]; norm_num
  have hT : 0 < covidBenchmarkHorizon := by rw [covidBenchmarkHorizon]; norm_num
  obtain ⟨u, hadm, hcl, _⟩ := exists_isOptimalAdmissibleControl_and_classical
    hβ hγ.le hlam hT covidBenchmarkInit_mem_probSimplex isBarrierCost_costC3
  exact ⟨u, hadm, hcl, exists_strict_terminal_decline_of_pos_init hβ hγ hlam hT
    covidBenchmarkInit_mem_probSimplex covidBenchmarkInit_zero_pos
    covidBenchmarkInit_one_pos isBarrierCost_costC3 hcl⟩

end CovidBenchmark

end Papers.arxiv_2311_05738
end
