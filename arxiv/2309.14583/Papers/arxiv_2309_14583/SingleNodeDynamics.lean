module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, "On the dynamic behavior of the network SIR epidemic model",
   arXiv:2309.14583v2, https://arxiv.org/abs/2309.14583v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14583.RankOneAggregate

import Mathlib.Order.Monotone.Union
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Single-Node Dynamic Behavior in the Rank-One Network SIR Epidemic Model

This module formalizes Section 4.1 (`\label{sec:4}`) and Appendix C (`\label{sec:proof-lemma2new}`)
of Martina Alutto, Leonardo Cianfanelli, Giacomo Como, and Fabio Fagnani, *On the dynamic behavior
of the network SIR epidemic model* (`arXiv:2309.14583v2`, `TCNS-Revision6.tex`): the logarithmic
derivative $w_i$ of the new-infection rate, the aggregate peak time $\hat{t}$ and node turning
times $\bar{t}_i$, positivity of active subpopulations, monotonicity and sign properties of $w_i$
and $\ddot{y}_i$, uniqueness and precedence of local minima of $y_i$, and the complete
three-regime classification of single-node infection curves.

## Main declarations

* `Papers.arxiv_2309_14583.sirNodeLogRate`, `Papers.arxiv_2309_14583.sirAggregatePeakTime`,
  `Papers.arxiv_2309_14583.sirNodeTurnTime`: logarithmic derivative
  $w_i = \tilde{x} - \gamma - a_i \bar{y}$, aggregate peak time $\hat{t}$, and node turning time
  $\bar{t}_i$, together with `Papers.arxiv_2309_14583.hasDerivWithinAt_newInfectionRate`, threshold
  set properties, and ordering results
  `Papers.arxiv_2309_14583.sirNodeTurnTime_le_sirAggregatePeakTime`,
  `Papers.arxiv_2309_14583.sirNodeTurnTime_le_of_le`, and
  `Papers.arxiv_2309_14583.sirNodeTurnTime_le_iff`.
* `Papers.arxiv_2309_14583.infected_eq_zero_of_add_eq_zero`,
  `Papers.arxiv_2309_14583.infected_pos_of_add_pos`: sharp single-node
  positivity characterization ($y_i(t) > 0$ for $t > 0$ iff $x_i(0) + y_i(0) > 0$).
* `Papers.arxiv_2309_14583.hasDerivWithinAt_sirNodeLogRate`,
  `Papers.arxiv_2309_14583.derivWithin_sirNodeLogRate_lt`,
  `Papers.arxiv_2309_14583.strictAntiOn_sirNodeLogRate_Icc`,
  `Papers.arxiv_2309_14583.sirNodeLogRate_neg_of_gt`,
  `Papers.arxiv_2309_14583.hasDerivWithinAt_derivWithin_infected`,
  `Papers.arxiv_2309_14583.not_isLocalMinOn_infected_of_ge_turnTime`:
  differential inequalities for $w_i$, second/third derivative formulas for $y_i$, and
  non-existence of stationary local minima on $[\bar{t}_i, \infty)$.
* `Papers.arxiv_2309_14583.subsingleton_localMinOn_infected`,
  `Papers.arxiv_2309_14583.localMinOn_infected_bounds`,
  `Papers.arxiv_2309_14583.localMinOn_infected_eq_turnTime_zero_iff`,
  `Papers.arxiv_2309_14583.not_localMinOn_after_stationary_localMaxOn`,
  `Papers.arxiv_2309_14583.strictAntiOn_infected_Ici_of_aggregate_deriv_nonpos`: uniqueness,
  temporal bounds, and precedence of local minima of $y_i$, plus post-peak aggregate persistence
  of decay.
* `Papers.arxiv_2309_14583.infected_strictAntiOn_of_deriv_nonpos_of_logRate_nonpos`,
  `Papers.arxiv_2309_14583.infected_exists_peak_of_deriv_pos_or_zero_logRate_pos`,
  `Papers.arxiv_2309_14583.infected_strictAntiOn_or_bimodal_of_deriv_neg_of_logRate_pos`,
  `Papers.arxiv_2309_14583.infected_exists_bimodal_of_deriv_neg_of_not_antitoneOn`,
  `Papers.arxiv_2309_14583.infected_strictAntiOn_forall_of_deriv_nonpos_forall`: complete
  classification of single-node infection curves (monotone decay, unimodal peak, or bimodal
  dip-and-peak).
* `Papers.arxiv_2309_14583.exists_counterexample_turnTime_le_iff_nonpos`,
  `Papers.arxiv_2309_14583.exists_counterexample_lemma2new_v_and_coro_main_i`,
  `Papers.arxiv_2309_14583.exists_counterexample_coro_main_ii`: explicit `Fin 2` counterexamples
  showing sharpness of $w_j(0) > 0$ in the turning-time equivalence and $x_i(0) + y_i(0) > 0$ in
  local-minimum and monotonicity classification results.

## Source correspondence

Corresponds to `arXiv:2309.14583v2` (`TCNS-Revision6.tex`, Section 4.1 `\label{sec:4}` and
Appendix C `\label{sec:proof-lemma2new}`):
* `\label{widef}`: `Papers.arxiv_2309_14583.sirNodeLogRate`,
  `Papers.arxiv_2309_14583.hasDerivWithinAt_newInfectionRate`.
* `\label{hattdef}` and `\label{ov_t}`: `Papers.arxiv_2309_14583.sirAggregatePeakTime`,
  `Papers.arxiv_2309_14583.sirNodeTurnTime`,
  `Papers.arxiv_2309_14583.sirNodeTurnTime_le_sirAggregatePeakTime`,
  `Papers.arxiv_2309_14583.sirNodeTurnTime_le_of_le`,
  `Papers.arxiv_2309_14583.sirNodeTurnTime_le_iff`,
  `Papers.arxiv_2309_14583.exists_counterexample_turnTime_le_iff_nonpos`.
* `\label{lemma2new}` (i)–(v), `\label{ddotyi}`, `\label{sec:proof-lemma2new}`:
  `Papers.arxiv_2309_14583.hasDerivWithinAt_sirNodeLogRate`,
  `Papers.arxiv_2309_14583.derivWithin_sirNodeLogRate_lt`,
  `Papers.arxiv_2309_14583.strictAntiOn_sirNodeLogRate_Icc`,
  `Papers.arxiv_2309_14583.sirNodeLogRate_neg_of_gt`,
  `Papers.arxiv_2309_14583.hasDerivWithinAt_derivWithin_infected`,
  `Papers.arxiv_2309_14583.not_isLocalMinOn_infected_of_ge_turnTime`.
* `\label{prop:main}`, `\label{ti}`, `\label{remark:peak_time}`:
  `Papers.arxiv_2309_14583.subsingleton_localMinOn_infected`,
  `Papers.arxiv_2309_14583.localMinOn_infected_bounds`,
  `Papers.arxiv_2309_14583.localMinOn_infected_eq_turnTime_zero_iff`,
  `Papers.arxiv_2309_14583.not_localMinOn_after_stationary_localMaxOn`,
  `Papers.arxiv_2309_14583.strictAntiOn_infected_Ici_of_aggregate_deriv_nonpos`.
* `\label{coro:main}`, `\label{ai<=gamma}`–`\label{subsupercritical2}`:
  `Papers.arxiv_2309_14583.infected_strictAntiOn_of_deriv_nonpos_of_logRate_nonpos`,
  `Papers.arxiv_2309_14583.infected_exists_peak_of_deriv_pos_or_zero_logRate_pos`,
  `Papers.arxiv_2309_14583.infected_strictAntiOn_or_bimodal_of_deriv_neg_of_logRate_pos`,
  `Papers.arxiv_2309_14583.infected_exists_bimodal_of_deriv_neg_of_not_antitoneOn`,
  `Papers.arxiv_2309_14583.infected_strictAntiOn_forall_of_deriv_nonpos_forall`,
  `Papers.arxiv_2309_14583.exists_counterexample_lemma2new_v_and_coro_main_i`,
  `Papers.arxiv_2309_14583.exists_counterexample_coro_main_ii`.

## Formalization notes

* Turning-time ordering equivalence after `\label{ov_t}` (`arXiv:2309.14583v2`, Section 4.1): the
  text states $\bar{t}_i \le \bar{t}_j \iff a_j \le a_i$. While $a_j \le a_i \implies \bar{t}_i \le
  \bar{t}_j$ holds unconditionally (`sirNodeTurnTime_le_of_le`), the converse
  requires $w_j(0) > 0$ (`Papers.arxiv_2309_14583.sirNodeTurnTime_le_iff`); when $w_j(0) \le 0$,
  both turning times can equal $0$ even when $a_i < a_j$
  (`Papers.arxiv_2309_14583.exists_counterexample_turnTime_le_iff_nonpos`).
* Active-subpopulation condition in `\label{lemma2new}` (v), `\label{prop:main}`, and
  `\label{coro:main}` (i)–(ii) (`arXiv:2309.14583v2`, Section 4.1 and Appendix C): the proofs rely
  on $y_i(t) > 0$ for all $t > 0$ under $y(0) \gneq \mathbf{0}$. For $(x(0), y(0)) \in \mathcal{S}$
  with $y(0) \neq \mathbf{0}$, strict positivity $y_i(t) > 0$ for $t > 0$ holds iff
  $x_i(0) + y_i(0) > 0$ (`Papers.arxiv_2309_14583.infected_pos_of_add_pos`); if
  $x_i(0) = y_i(0) = 0$, then $x_i(t) = y_i(t) = 0$ for all $t \ge 0$
  (`Papers.arxiv_2309_14583.infected_eq_zero_of_add_eq_zero`), refuting the unguarded statements of
  `\label{lemma2new}` (v), `\label{prop:main}`, and `\label{coro:main}` (i)–(ii)
  (`Papers.arxiv_2309_14583.exists_counterexample_lemma2new_v_and_coro_main_i`,
  `exists_counterexample_coro_main_ii`). By contrast, `\label{coro:main}` (iii)
  (`Papers.arxiv_2309_14583.infected_strictAntiOn_or_bimodal_of_deriv_neg_of_logRate_pos`) holds
  unconditionally as stated because $\dot{y}_i(0) < 0$ already forces $y_i(0) > 0$ and hence
  $x_i(0) + y_i(0) > 0$.
-/

@[expose] public section

open Filter Matrix ODE Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2309_14583

/-! ### 1. Node Logarithmic Rate, Threshold Times, and Active-Node Positivity -/

section DefinitionsAndThresholds

/-- Logarithmic derivative of the new-infection rate in subpopulation `i`:
$w_i(x, y) = \tilde{x} - \gamma - a_i \bar{y}$. -/
def sirNodeLogRate {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) : ℝ :=
  sirEffectiveSusceptible a b z.1 - γ - a i * sirWeightedInfected b z.2

theorem sirNodeLogRate_def {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    sirNodeLogRate a b γ z i =
      sirEffectiveSusceptible a b z.1 - γ - a i * sirWeightedInfected b z.2 := rfl

@[simp, grind =]
theorem sirNodeLogRate_apply {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    sirNodeLogRate a b γ z i =
      sirEffectiveSusceptible a b z.1 - γ - a i * sirWeightedInfected b z.2 := rfl

/-- Aggregate epidemic peak time $\hat{t} = \inf \{t \ge 0 : \tilde{x}(t) \le \gamma\}$. -/
noncomputable def sirAggregatePeakTime {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ sirEffectiveSusceptible a b (z t).1 ≤ γ}

theorem sirAggregatePeakTime_def {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)) :
    sirAggregatePeakTime a b γ z =
      sInf {t : ℝ | 0 ≤ t ∧ sirEffectiveSusceptible a b (z t).1 ≤ γ} := rfl

/-- Node turning time $\bar{t}_i = \inf \{t \ge 0 : w_i(t) \le 0\}$. -/
noncomputable def sirNodeTurnTime {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ sirNodeLogRate a b γ (z t) i ≤ 0}

theorem sirNodeTurnTime_def {n : ℕ} (a b : Fin n → ℝ) (γ : ℝ)
    (z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    sirNodeTurnTime a b γ z i =
      sInf {t : ℝ | 0 ≤ t ∧ sirNodeLogRate a b γ (z t) i ≤ 0} := rfl

/-- Continuity of `s ↦ sirNodeLogRate a b γ (z s) i` on `Set.Ici 0`. -/
theorem continuousOn_sirNodeLogRate {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    (i : Fin n) : ContinuousOn (fun s ↦ sirNodeLogRate a b γ (z s) i) (Ici 0) := by
  have h1 : ContinuousOn (fun s ↦ sirEffectiveSusceptible a b (z s).1) (Ici 0) :=
    (continuous_sirEffectiveSusceptible a b).comp_continuousOn
      (continuous_fst.comp_continuousOn hz.continuousOn)
  have h2 : ContinuousOn (fun s ↦ sirWeightedInfected b (z s).2) (Ici 0) :=
    (continuous_sirWeightedInfected b).comp_continuousOn
      (continuous_snd.comp_continuousOn hz.continuousOn)
  exact ((h1.sub continuousOn_const).sub (continuousOn_const.mul h2)).congr
    fun s _ ↦ (sirNodeLogRate_apply a b γ (z s) i).symm

/-- Derivative identity for the new-infection rate $f_i(t) = a_i x_i(t) \bar{y}(t)$:
$\dot{f}_i(t) = f_i(t) w_i(t)$ within `Set.Ici 0`. -/
theorem hasDerivWithinAt_newInfectionRate {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {t : ℝ} (ht : t ∈ Ici 0) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ a i * (z s).1 i * sirWeightedInfected b (z s).2)
      ((a i * (z t).1 i * sirWeightedInfected b (z t).2) * sirNodeLogRate a b γ (z t) i)
      (Ici 0) t := by
  refine (((hasDerivWithinAt_vecMulVec_susceptible hz ht i).const_mul (a i)).mul
    (hasDerivWithinAt_sirWeightedInfected hz ht)).congr_deriv ?_
  rw [sirNodeLogRate_apply]; ring

private lemma sirStateSpace_invariant_rankOne {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z) :
    ∀ t ≥ 0, z t ∈ sirStateSpace n :=
  isPositivelyInvariant_sirStateSpace (isIrreducible_vecMulVec ha hb) hγ z hz hz0

/-- The aggregate threshold set `{t | 0 ≤ t ∧ \tilde{x}(t) ≤ γ}` is nonempty, bounded below, and
closed. -/
theorem sirAggregatePeakSet_properties {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z) :
    let S := {t : ℝ | 0 ≤ t ∧ sirEffectiveSusceptible a b (z t).1 ≤ γ}
    S.Nonempty ∧ BddBelow S ∧ IsClosed S := by
  intro S; refine ⟨?_, ⟨0, fun _ ht ↦ ht.1⟩, ?_⟩
  · by_cases hx0 : (z 0).1 = 0
    · exact ⟨0, le_rfl, by rw [hx0, sirEffectiveSusceptible_zero_right]; exact hγ.le⟩
    · obtain ⟨L, hlim, hL_lt⟩ := exists_tendsto_sirEffectiveSusceptible_lt ha hb hγ hz0 hx0 hy0 hz
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hL_lt))
      exact ⟨max T₀ 0, le_max_right T₀ 0, (hT₀ (max T₀ 0) (le_max_left T₀ 0)).le⟩
  · have hcont : ContinuousOn (fun t ↦ sirEffectiveSusceptible a b (z t).1) (Ici 0) :=
      (continuous_sirEffectiveSusceptible a b).comp_continuousOn
        (continuous_fst.comp_continuousOn hz.continuousOn)
    have heq : S = Ici 0 ∩ (Ici 0 ∩ (fun t ↦ sirEffectiveSusceptible a b (z t).1) ⁻¹' Iic γ) := by
      ext t; simp [S]
    exact heq ▸ isClosed_Ici.inter (hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)

/-- The node turning-time threshold set `{t | 0 ≤ t ∧ w_i(t) ≤ 0}` is nonempty, bounded below,
and closed. -/
theorem sirNodeTurnSet_properties {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    (i : Fin n) :
    let S := {t : ℝ | 0 ≤ t ∧ sirNodeLogRate a b γ (z t) i ≤ 0}
    S.Nonempty ∧ BddBelow S ∧ IsClosed S := by
  intro S; obtain ⟨⟨t₀, ht₀_nn, ht₀_le⟩, -, -⟩ := sirAggregatePeakSet_properties ha hb hγ hz0 hy0 hz
  have hprod := mul_nonneg (ha i).le (sirWeightedInfected_pos hb hz0 hy0 hz t₀ ht₀_nn).le
  refine ⟨⟨t₀, ht₀_nn, by rw [sirNodeLogRate_apply]; linarith⟩, ⟨0, fun _ ht ↦ ht.1⟩, ?_⟩
  have heq : S = Ici 0 ∩ (Ici 0 ∩ (fun t ↦ sirNodeLogRate a b γ (z t) i) ⁻¹' Iic 0) := by
    ext t; simp [S]
  exact heq ▸ isClosed_Ici.inter
    ((continuousOn_sirNodeLogRate hz i).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)

/-- Every node turning time satisfies `0 ≤ sirNodeTurnTime a b γ z i`. -/
theorem sirNodeTurnTime_nonneg {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    (i : Fin n) : 0 ≤ sirNodeTurnTime a b γ z i :=
  let ⟨hne, hbnd, hcl⟩ := sirNodeTurnSet_properties ha hb hγ hz0 hy0 hz i
  (hcl.csInf_mem hne hbnd).1

/-- At the turning time $\bar{t}_i$, we have $w_i(\bar{t}_i) \le 0$. -/
theorem sirNodeLogRate_turnTime_nonpos {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    (i : Fin n) : sirNodeLogRate a b γ (z (sirNodeTurnTime a b γ z i)) i ≤ 0 :=
  let ⟨hne, hbnd, hcl⟩ := sirNodeTurnSet_properties ha hb hγ hz0 hy0 hz i
  (hcl.csInf_mem hne hbnd).2

/-- Equivalence `sirNodeTurnTime a b γ z i = 0 ↔ sirNodeLogRate a b γ (z 0) i ≤ 0`. -/
theorem sirNodeTurnTime_eq_zero_iff {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    (i : Fin n) : sirNodeTurnTime a b γ z i = 0 ↔ sirNodeLogRate a b γ (z 0) i ≤ 0 := by
  obtain ⟨hne, hbnd, hcl⟩ := sirNodeTurnSet_properties ha hb hγ hz0 hy0 hz i
  refine ⟨fun h0 ↦ ?_, fun hle ↦ le_antisymm (csInf_le hbnd ⟨le_rfl, hle⟩)
    (sirNodeTurnTime_nonneg ha hb hγ hz0 hy0 hz i)⟩
  have hmem := hcl.csInf_mem hne hbnd
  rw [← sirNodeTurnTime_def, h0] at hmem; exact hmem.2

/-- Strict positivity of `sirNodeTurnTime`, exact root `w_i(\bar{t}_i) = 0`, and strict positivity
of `w_i` on `[0, \bar{t}_i)` whenever `w_i(0) > 0`. -/
theorem sirNodeTurnTime_pos_and_eq_zero {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hw0 : 0 < sirNodeLogRate a b γ (z 0) i) :
    0 < sirNodeTurnTime a b γ z i ∧
      sirNodeLogRate a b γ (z (sirNodeTurnTime a b γ z i)) i = 0 ∧
      ∀ t ∈ Ico 0 (sirNodeTurnTime a b γ z i), 0 < sirNodeLogRate a b γ (z t) i := by
  have ht_pos : 0 < sirNodeTurnTime a b γ z i :=
    lt_of_le_of_ne (sirNodeTurnTime_nonneg ha hb hγ hz0 hy0 hz i) fun h0 ↦
      hw0.not_ge ((sirNodeTurnTime_eq_zero_iff ha hb hγ hz0 hy0 hz i).mp h0.symm)
  have hbelow : ∀ t ∈ Ico 0 (sirNodeTurnTime a b γ z i), 0 < sirNodeLogRate a b γ (z t) i := by
    intro t ht; by_contra hle; push Not at hle
    exact ht.2.not_ge (csInf_le (sirNodeTurnSet_properties ha hb hγ hz0 hy0 hz i).2.1 ⟨ht.1, hle⟩)
  have hge_zero : 0 ≤ sirNodeLogRate a b γ (z (sirNodeTurnTime a b γ z i)) i := by
    have hcont := continuousOn_sirNodeLogRate hz i _ ht_pos.le
    have hlt_le : 𝓝[<] (sirNodeTurnTime a b γ z i) ≤ 𝓝[Ici 0] (sirNodeTurnTime a b γ z i) :=
      nhdsWithin_le_of_mem (nhdsWithin_le_nhds (s := Iio (sirNodeTurnTime a b γ z i))
        (Ici_mem_nhds ht_pos))
    refine ge_of_tendsto (hcont.tendsto.mono_left hlt_le) ?_
    filter_upwards [Ico_mem_nhdsLT ht_pos] with t ht; exact (hbelow t ht).le
  exact ⟨ht_pos, le_antisymm (sirNodeLogRate_turnTime_nonpos ha hb hγ hz0 hy0 hz i) hge_zero,
    hbelow⟩

/-- Precedence inequality $\bar{t}_i \le \hat{t}$ between each node turning time and the aggregate
peak time. -/
theorem sirNodeTurnTime_le_sirAggregatePeakTime {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    (i : Fin n) : sirNodeTurnTime a b γ z i ≤ sirAggregatePeakTime a b γ z := by
  obtain ⟨hneA, -, _⟩ := sirAggregatePeakSet_properties ha hb hγ hz0 hy0 hz
  obtain ⟨_, hbndW, _⟩ := sirNodeTurnSet_properties ha hb hγ hz0 hy0 hz i
  rw [sirNodeTurnTime_def, sirAggregatePeakTime_def]
  refine csInf_le_csInf hbndW hneA fun t ht ↦ ⟨ht.1, ?_⟩
  rw [sirNodeLogRate_apply]
  linarith [ht.2, mul_nonneg (ha i).le (sirWeightedInfected_pos hb hz0 hy0 hz t ht.1).le]

/-- Monotonicity of turning times in susceptibility: `a j ≤ a i → \bar{t}_i ≤ \bar{t}_j`. -/
theorem sirNodeTurnTime_le_of_le {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i j : Fin n} (hij : a j ≤ a i) :
    sirNodeTurnTime a b γ z i ≤ sirNodeTurnTime a b γ z j := by
  obtain ⟨hneJ, -, _⟩ := sirNodeTurnSet_properties ha hb hγ hz0 hy0 hz j
  obtain ⟨_, hbndI, _⟩ := sirNodeTurnSet_properties ha hb hγ hz0 hy0 hz i
  rw [sirNodeTurnTime_def, sirNodeTurnTime_def]
  refine csInf_le_csInf hbndI hneJ fun t ht ↦ ⟨ht.1, ?_⟩
  have hle : sirNodeLogRate a b γ (z t) j ≤ 0 := ht.2
  rw [sirNodeLogRate_apply] at hle ⊢
  nlinarith [(sirWeightedInfected_pos hb hz0 hy0 hz t ht.1).le]

/-- Sharp susceptibility characterization of turning-time order when $w_j(0) > 0$:
$\bar{t}_i \le \bar{t}_j \iff a_j \le a_i$. -/
theorem sirNodeTurnTime_le_iff {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i j : Fin n} (hwj : 0 < sirNodeLogRate a b γ (z 0) j) :
    sirNodeTurnTime a b γ z i ≤ sirNodeTurnTime a b γ z j ↔ a j ≤ a i := by
  refine ⟨fun hle ↦ le_of_not_gt fun hlt ↦ ?_, sirNodeTurnTime_le_of_le ha hb hγ hz0 hy0 hz⟩
  obtain ⟨_, hwj_eq, hwj_pos_on⟩ := sirNodeTurnTime_pos_and_eq_zero ha hb hγ hz0 hy0 hz hwj
  let ti := sirNodeTurnTime a b γ z i
  have hti_nn : 0 ≤ ti := sirNodeTurnTime_nonneg ha hb hγ hz0 hy0 hz i
  have hwi_le : sirNodeLogRate a b γ (z ti) i ≤ 0 :=
    sirNodeLogRate_turnTime_nonpos ha hb hγ hz0 hy0 hz i
  have hybar_pos : 0 < sirWeightedInfected b (z ti).2 :=
    sirWeightedInfected_pos hb hz0 hy0 hz ti hti_nn
  have hwj_neg : sirNodeLogRate a b γ (z ti) j < 0 := by
    rw [sirNodeLogRate_apply] at hwi_le ⊢; nlinarith
  rcases eq_or_lt_of_le hle with heq | hlt_t
  · rw [show ti = sirNodeTurnTime a b γ z j from heq] at hwj_neg; exact hwj_neg.ne hwj_eq
  · exact hwj_neg.not_gt (hwj_pos_on ti ⟨hti_nn, hlt_t⟩)

/-- If subpopulation `i` begins completely recovered (`x_i(0) + y_i(0) = 0`), then `x_i(t) = 0`
and `y_i(t) = 0` for all `t ≥ 0`. -/
theorem infected_eq_zero_of_add_eq_zero {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hzero : (z 0).1 i + (z 0).2 i = 0) :
    ∀ t ≥ 0, (z t).1 i = 0 ∧ (z t).2 i = 0 := by
  have hx0_nn := susceptible_nonneg_of_mem_sirStateSpace hz0 i
  have hy0_nn := infected_nonneg_of_mem_sirStateSpace hz0 i
  have hx_all : ∀ t ≥ 0, (z t).1 i = 0 := (susceptible_eq_zero_iff hz i).mp (by linarith)
  intro t ht
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ (z r).2 i)
      ((-γ) • (z s).2 i) (Ici 0) s := fun s hs ↦
    (hasDerivWithinAt_vecMulVec_infected hz hs i).congr_deriv
      (by rw [hx_all s hs, smul_eq_mul]; ring)
  have heq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
    continuousOn_const hderiv self_mem_Ici ht
  rw [show (z 0).2 i = 0 by linarith, smul_zero] at heq; exact ⟨hx_all t ht, heq⟩

/-- Sharp single-node positivity: if `0 < (z 0).1 i + (z 0).2 i`, then `(z t).2 i > 0` for all
`t > 0`. -/
theorem infected_pos_of_add_pos {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hxy_pos : 0 < (z 0).1 i + (z 0).2 i) : ∀ t > 0, 0 < (z t).2 i := by
  have hA_nn := (isIrreducible_vecMulVec ha hb).nonneg
  have hmem := sirStateSpace_invariant_rankOne ha hb hγ hz0 hz
  have hybar_pos := sirWeightedInfected_pos hb hz0 hy0 hz
  intro t ht
  rcases lt_or_eq_of_le (infected_nonneg_of_mem_sirStateSpace hz0 i) with hy0_pos | _
  · exact infected_pos_of_init_pos hA_nn hγ.le hz0 hz hy0_pos t ht.le
  · have hx_all : ∀ s ≥ 0, 0 < (z s).1 i := (susceptible_pos_iff hz i).mp (by linarith)
    by_contra hnot
    have hy_t_eq : (z t).2 i = 0 :=
      le_antisymm (not_lt.mp hnot) (infected_nonneg_of_mem_sirStateSpace (hmem t ht.le) i)
    have hy_zero_on : ∀ s ∈ Icc 0 t, (z s).2 i = 0 := fun s hs ↦ by
      by_contra hs_ne
      have hs_pos : 0 < (z s).2 i :=
        lt_of_le_of_ne (infected_nonneg_of_mem_sirStateSpace (hmem s hs.1) i) (Ne.symm hs_ne)
      let zShift : ℝ → (Fin n → ℝ) × (Fin n → ℝ) := fun r ↦ z (r + s)
      have hshift0 : zShift 0 = z s := by simp [zShift]
      have hpos_end := infected_pos_of_init_pos (z := zShift) hA_nn hγ.le
        (hshift0 ▸ hmem s hs.1) (hshift0.symm ▸ hz.shift hs.1)
        (hshift0.symm ▸ hs_pos) (t - s) (sub_nonneg.mpr hs.2)
      simp only [zShift, sub_add_cancel] at hpos_end; exact hpos_end.ne' hy_t_eq
    let mid : ℝ := t / 2; have hmid_pos : 0 < mid := half_pos ht
    have hmid_mem : mid ∈ Ioo 0 t := ⟨hmid_pos, half_lt_self ht⟩
    have hd0 : HasDerivAt (fun s ↦ (z s).2 i) 0 mid :=
      (hasDerivAt_const mid (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hmid_mem.1 hmid_mem.2] with s hs
        exact hy_zero_on s (Ioo_subset_Icc_self hs))
    have hd_eq := (hasDerivAt_vecMulVec_infected hz hmid_pos i).unique hd0
    rw [hy_zero_on mid (Ioo_subset_Icc_self hmid_mem), mul_zero, sub_zero] at hd_eq
    exact (mul_pos (mul_pos (ha i) (hx_all mid hmid_pos.le)) (hybar_pos mid hmid_pos.le)).ne' hd_eq

/-- If `0 < (z 0).1 i + (z 0).2 i` and `derivWithin (fun s ↦ (z s).2 i) (Ici 0) 0 = 0`, then
`(z 0).2 i > 0` already at `t = 0`. -/
theorem infected_zero_pos_of_derivWithin_eq_zero {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hxy_pos : 0 < (z 0).1 i + (z 0).2 i)
    (hd0 : derivWithin (fun s ↦ (z s).2 i) (Ici 0) 0 = 0) : 0 < (z 0).2 i := by
  have heq := (hasDerivWithinAt_vecMulVec_infected hz self_mem_Ici i).derivWithin
    (uniqueDiffOn_Ici 0 0 self_mem_Ici)
  rw [hd0] at heq
  rcases lt_or_eq_of_le (infected_nonneg_of_mem_sirStateSpace hz0 i) with hy_pos | hy_eq
  · exact hy_pos
  · exfalso; rw [← hy_eq, mul_zero, sub_zero] at heq
    exact (mul_pos (mul_pos (ha i) (by linarith))
      (sirWeightedInfected_pos hb hz0 hy0 hz 0 le_rfl)).ne heq

/-- Any time `t ≥ 0` with `0 < (z 0).1 i + (z 0).2 i` and
`derivWithin (fun s ↦ (z s).2 i) (Ici 0) t = 0` satisfies `0 < (z t).2 i`. -/
theorem infected_pos_of_derivWithin_eq_zero {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hxy_pos : 0 < (z 0).1 i + (z 0).2 i) {t : ℝ} (ht : t ∈ Ici 0)
    (hdt : derivWithin (fun s ↦ (z s).2 i) (Ici 0) t = 0) : 0 < (z t).2 i :=
  (eq_or_lt_of_le ht).elim
    (fun h ↦ h ▸ infected_zero_pos_of_derivWithin_eq_zero ha hb hz0 hy0 hz hxy_pos (h ▸ hdt))
    (infected_pos_of_add_pos ha hb hγ hz0 hy0 hz hxy_pos t)

end DefinitionsAndThresholds

/-! ### 2. Differential Inequalities for $w_i$ and Second/Third Derivative Analysis -/

section LogRateAndHigherDerivatives

/-- Derivative identity for $w_i(t)$ within `Set.Ici 0`:
$\dot{w}_i(t) = -\bar{y}(t) \sum_j a_j^2 b_j x_j(t) - a_i \bar{y}(t) w_i(t) -
a_i^2 \bar{y}(t)^2$. -/
theorem hasDerivWithinAt_sirNodeLogRate {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {t : ℝ} (ht : t ∈ Ici 0) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ sirNodeLogRate a b γ (z s) i)
      (-sirWeightedInfected b (z t).2 * ∑ j, a j ^ 2 * b j * (z t).1 j -
        a i * sirWeightedInfected b (z t).2 * sirNodeLogRate a b γ (z t) i -
        a i ^ 2 * sirWeightedInfected b (z t).2 ^ 2) (Ici 0) t := by
  have hsub := ((hasDerivWithinAt_sirEffectiveSusceptible hz ht).sub_const γ).sub
    ((hasDerivWithinAt_sirWeightedInfected hz ht).const_mul (a i))
  refine (hsub.congr (fun s _ ↦ (sirNodeLogRate_apply a b γ (z s) i).symm)
    (sirNodeLogRate_apply a b γ (z t) i).symm).congr_deriv ?_
  rw [sirNodeLogRate_apply]; ring

/-- Strict differential inequality $\dot{w}_i(t) < -a_i \bar{y}(t) w_i(t)$ within `Set.Ici 0` for
every `t ≥ 0`. -/
theorem derivWithin_sirNodeLogRate_lt {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {t : ℝ} (ht : t ∈ Ici 0) (i : Fin n) :
    derivWithin (fun s ↦ sirNodeLogRate a b γ (z s) i) (Ici 0) t <
      -a i * sirWeightedInfected b (z t).2 * sirNodeLogRate a b γ (z t) i := by
  rw [(hasDerivWithinAt_sirNodeLogRate hz ht i).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have hmem := sirStateSpace_invariant_rankOne ha hb hγ hz0 hz t ht
  have hybar_pos := sirWeightedInfected_pos hb hz0 hy0 hz t ht
  have hsum_nn : 0 ≤ ∑ j, a j ^ 2 * b j * (z t).1 j := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg (a j)) (hb j).le)
      (susceptible_nonneg_of_mem_sirStateSpace hmem j)
  linarith [mul_nonneg hybar_pos.le hsum_nn,
    mul_pos (sq_pos_of_pos (ha i)) (sq_pos_of_pos hybar_pos)]

/-- Interior `deriv` form of $\dot{w}_i(t) < -a_i \bar{y}(t) w_i(t)$ for `t > 0`. -/
theorem deriv_sirNodeLogRate_lt {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {t : ℝ} (ht : 0 < t) (i : Fin n) :
    deriv (fun s ↦ sirNodeLogRate a b γ (z s) i) t <
      -a i * sirWeightedInfected b (z t).2 * sirNodeLogRate a b γ (z t) i := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  exact derivWithin_sirNodeLogRate_lt ha hb hγ hz0 hy0 hz ht.le i

/-- Strict decrease of $w_i$ on the closed interval $[0, \bar{t}_i]$. -/
theorem strictAntiOn_sirNodeLogRate_Icc {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    (i : Fin n) : StrictAntiOn (fun s ↦ sirNodeLogRate a b γ (z s) i)
      (Icc 0 (sirNodeTurnTime a b γ z i)) := by
  by_cases hw0 : sirNodeLogRate a b γ (z 0) i ≤ 0
  · rw [(sirNodeTurnTime_eq_zero_iff ha hb hγ hz0 hy0 hz i).mpr hw0, Icc_self]
    intro x hx y hy hxy; simp only [mem_singleton_iff] at hx hy; linarith
  · push Not at hw0
    have ⟨_, _, hw_pos_on⟩ := sirNodeTurnTime_pos_and_eq_zero ha hb hγ hz0 hy0 hz hw0
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (sirNodeTurnTime a b γ z i))
      ((continuousOn_sirNodeLogRate hz i).mono Icc_subset_Ici_self) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hlt := deriv_sirNodeLogRate_lt ha hb hγ hz0 hy0 hz ht.1 i
    have hpos := mul_pos (mul_pos (ha i) (sirWeightedInfected_pos hb hz0 hy0 hz t ht.1.le))
      (hw_pos_on t ⟨ht.1.le, ht.2⟩)
    linarith

/-- Strict negativity `sirNodeLogRate a b γ (z t) i < 0` for all `t > sirNodeTurnTime a b γ z i`. -/
theorem sirNodeLogRate_neg_of_gt {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} {t : ℝ} (ht : sirNodeTurnTime a b γ z i < t) :
    sirNodeLogRate a b γ (z t) i < 0 := by
  let tBar := sirNodeTurnTime a b γ z i
  have htBar_nn : 0 ≤ tBar := sirNodeTurnTime_nonneg ha hb hγ hz0 hy0 hz i
  let q : ℝ → ℝ := fun u ↦ a i * sirWeightedInfected b (z (max u 0)).2
  have hq_cont : Continuous q := by
    have hcont_ybar : ContinuousOn (fun u ↦ a i * sirWeightedInfected b (z u).2) (Ici 0) :=
      continuousOn_const.mul ((continuous_sirWeightedInfected b).comp_continuousOn
        (continuous_snd.comp_continuousOn hz.continuousOn))
    exact hcont_ybar.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  let Q : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, q u
  have hQ_deriv : ∀ s : ℝ, HasDerivAt Q (q s) s :=
    fun s ↦ (hq_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
  let W : ℝ → ℝ := fun s ↦ sirNodeLogRate a b γ (z s) i * Real.exp (Q s)
  have hW_cont : ContinuousOn W (Icc tBar t) :=
    ((continuousOn_sirNodeLogRate hz i).mono (Icc_subset_Ici_self.trans
      (Ici_subset_Ici.mpr htBar_nn))).mul (Real.continuous_exp.comp
        (continuous_iff_continuousAt.mpr fun s ↦ (hQ_deriv s).continuousAt)).continuousOn
  have hW_deriv : ∀ s ∈ interior (Icc tBar t), deriv W s < 0 := fun s hs ↦ by
    rw [interior_Icc] at hs; have hs_pos : 0 < s := htBar_nn.trans_lt hs.1
    have hw_deriv : HasDerivAt (fun r ↦ sirNodeLogRate a b γ (z r) i)
        (deriv (fun r ↦ sirNodeLogRate a b γ (z r) i) s) s := by
      have hd := (hasDerivWithinAt_sirNodeLogRate hz hs_pos.le i).hasDerivAt (Ici_mem_nhds hs_pos)
      rwa [hd.deriv]
    have hprod := (hw_deriv.mul (hQ_deriv s).exp).deriv
    change deriv W s = _ at hprod; rw [hprod]
    have hq_eq : q s = a i * sirWeightedInfected b (z s).2 := by
      dsimp [q]; rw [max_eq_left hs_pos.le]
    have hlt := deriv_sirNodeLogRate_lt ha hb hγ hz0 hy0 hz hs_pos i
    have hW_eq : deriv (fun r ↦ sirNodeLogRate a b γ (z r) i) s * Real.exp (Q s) +
        sirNodeLogRate a b γ (z s) i * (Real.exp (Q s) * q s) =
        (deriv (fun r ↦ sirNodeLogRate a b γ (z r) i) s +
          a i * sirWeightedInfected b (z s).2 * sirNodeLogRate a b γ (z s) i) *
          Real.exp (Q s) := by rw [hq_eq]; ring
    rw [hW_eq]; exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
  have hWt_lt := strictAntiOn_of_deriv_neg (convex_Icc tBar t) hW_cont hW_deriv
    (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  have hWtBar_nonpos : W tBar ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (sirNodeLogRate_turnTime_nonpos ha hb hγ hz0 hy0 hz i) (Real.exp_pos _).le
  have hWt_neg : sirNodeLogRate a b γ (z t) i * Real.exp (Q t) < 0 := hWt_lt.trans_le hWtBar_nonpos
  exact (mul_neg_iff.mp hWt_neg).elim (fun h ↦ absurd h.2 (Real.exp_pos _).not_gt) fun h ↦ h.1

/-- Second derivative identity $\ddot{y}_i(t) = a_i x_i(t) \bar{y}(t) w_i(t) - \gamma \dot{y}_i(t)$
for the infected fraction within `Set.Ici 0`. -/
theorem hasDerivWithinAt_derivWithin_infected {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {t : ℝ} (ht : t ∈ Ici 0) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ derivWithin (fun u ↦ (z u).2 i) (Ici 0) s)
      (a i * (z t).1 i * sirWeightedInfected b (z t).2 * sirNodeLogRate a b γ (z t) i -
        γ * derivWithin (fun u ↦ (z u).2 i) (Ici 0) t) (Ici 0) t := by
  have hsub := (hasDerivWithinAt_newInfectionRate hz ht i).sub
    ((hasDerivWithinAt_vecMulVec_infected hz ht i).const_mul γ)
  refine (hsub.congr (fun s hs ↦ ?_) ?_).congr_deriv ?_
  · exact (hasDerivWithinAt_vecMulVec_infected hz hs i).derivWithin (uniqueDiffOn_Ici 0 s hs)
  · exact (hasDerivWithinAt_vecMulVec_infected hz ht i).derivWithin (uniqueDiffOn_Ici 0 t ht)
  · rw [(hasDerivWithinAt_vecMulVec_infected hz ht i).derivWithin (uniqueDiffOn_Ici 0 t ht)]

/-- Interior `HasDerivAt` form of $\ddot{y}_i(t) = a_i x_i(t) \bar{y}(t) w_i(t) - \gamma
\dot{y}_i(t)$ at `t > 0`. -/
theorem hasDerivAt_deriv_infected {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {t : ℝ} (ht : 0 < t) (i : Fin n) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ (z u).2 i) s)
      (a i * (z t).1 i * sirWeightedInfected b (z t).2 * sirNodeLogRate a b γ (z t) i -
        γ * deriv (fun u ↦ (z u).2 i) t) t := by
  have hd := (hasDerivWithinAt_derivWithin_infected hz ht.le i).hasDerivAt (Ici_mem_nhds ht)
  have hev : (fun s ↦ derivWithin (fun u ↦ (z u).2 i) (Ici 0) s) =ᶠ[𝓝 t]
      (fun s ↦ deriv (fun u ↦ (z u).2 i) s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact derivWithin_of_mem_nhds (Ici_mem_nhds hs)
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]

/-- Third derivative formula within `Set.Ici 0` for $y_i$:
$\dddot{y}_i(t) = \dot{f}_i(t) w_i(t) + f_i(t) \dot{w}_i(t) - \gamma \ddot{y}_i(t)$. -/
theorem hasDerivWithinAt_secondDerivWithin_infected {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {t : ℝ} (ht : t ∈ Ici 0) (i : Fin n) :
    HasDerivWithinAt
      (fun s ↦ derivWithin (fun v ↦ derivWithin (fun u ↦ (z u).2 i) (Ici 0) v) (Ici 0) s)
      (derivWithin (fun s ↦ a i * (z s).1 i * sirWeightedInfected b (z s).2) (Ici 0) t *
          sirNodeLogRate a b γ (z t) i +
        (a i * (z t).1 i * sirWeightedInfected b (z t).2) *
          derivWithin (fun s ↦ sirNodeLogRate a b γ (z s) i) (Ici 0) t -
        γ * derivWithin (fun v ↦ derivWithin (fun u ↦ (z u).2 i) (Ici 0) v) (Ici 0) t)
      (Ici 0) t := by
  let f : ℝ → ℝ := fun s ↦ a i * (z s).1 i * sirWeightedInfected b (z s).2
  let w : ℝ → ℝ := fun s ↦ sirNodeLogRate a b γ (z s) i
  have hf : HasDerivWithinAt f (derivWithin f (Ici 0) t) (Ici 0) t := by
    have hft := hasDerivWithinAt_newInfectionRate hz ht i
    rwa [hft.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have hw : HasDerivWithinAt w (derivWithin w (Ici 0) t) (Ici 0) t := by
    have hwt := hasDerivWithinAt_sirNodeLogRate hz ht i
    rwa [hwt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have hsub := (hf.mul hw).sub ((hasDerivWithinAt_derivWithin_infected hz ht i).const_mul γ)
  refine (hsub.congr (fun s hs ↦ ?_) ?_).congr_deriv ?_
  · exact (hasDerivWithinAt_derivWithin_infected hz hs i).derivWithin (uniqueDiffOn_Ici 0 s hs)
  · exact (hasDerivWithinAt_derivWithin_infected hz ht i).derivWithin (uniqueDiffOn_Ici 0 t ht)
  · rw [(hasDerivWithinAt_derivWithin_infected hz ht i).derivWithin (uniqueDiffOn_Ici 0 t ht)]

private lemma exists_nhds_right_deriv_neg_of_stationary_logRate_nonpos
    {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ) (hz0 : z 0 ∈ sirStateSpace n)
    (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} {t : ℝ} (ht_nn : 0 ≤ t) (hy_pos : 0 < (z t).2 i)
    (hstat : derivWithin (fun s ↦ (z s).2 i) (Ici 0) t = 0)
    (hw_le : sirNodeLogRate a b γ (z t) i ≤ 0) :
    ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), derivWithin (fun u ↦ (z u).2 i) (Ici 0) s < 0 := by
  let d1 : ℝ → ℝ := fun s ↦ derivWithin (fun u ↦ (z u).2 i) (Ici 0) s
  let d2 : ℝ → ℝ := fun s ↦ derivWithin d1 (Ici 0) s
  have hd2_has : ∀ s ∈ Ici 0, HasDerivWithinAt d1 (d2 s) (Ici 0) s := fun s hs ↦ by
    have h := hasDerivWithinAt_derivWithin_infected hz hs i
    exact h.congr_deriv (h.derivWithin (uniqueDiffOn_Ici 0 s hs)).symm
  have hd1_cont : ContinuousOn d1 (Ici 0) := HasDerivWithinAt.continuousOn hd2_has
  have hd2_cont : ContinuousOn d2 (Ici 0) :=
    HasDerivWithinAt.continuousOn fun s hs ↦ hasDerivWithinAt_secondDerivWithin_infected hz hs i
  have hd_eq := (hasDerivWithinAt_vecMulVec_infected hz ht_nn i).derivWithin
    (uniqueDiffOn_Ici 0 t ht_nn)
  rw [hstat] at hd_eq
  have hfi_eq : a i * (z t).1 i * sirWeightedInfected b (z t).2 = γ * (z t).2 i := by linarith
  have h_of_d2_neg_near :
      (∃ δ > 0, ∀ u ∈ Ioo t (t + δ), d2 u < 0) →
      ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), d1 s < 0 := by
    rintro ⟨δ, hδ, hu_neg⟩
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    have hd1_anti : StrictAntiOn d1 (Icc t s) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc t s)
        (hd1_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht_nn))) fun u hu ↦ ?_
      rw [interior_Icc] at hu
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (ht_nn.trans_lt hu.1))]
      exact hu_neg u ⟨hu.1, by linarith [hu.2, hs.2]⟩
    have hlt := hd1_anti (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1
    change d1 s < d1 t at hlt; rwa [show d1 t = 0 from hstat] at hlt
  refine h_of_d2_neg_near ?_
  rcases lt_or_eq_of_le hw_le with hw_lt | hw_eq
  · have hd2_t : d2 t < 0 := by
      have h2 := (hasDerivWithinAt_derivWithin_infected hz ht_nn i).derivWithin
        (uniqueDiffOn_Ici 0 t ht_nn)
      change d2 t = _ at h2; rw [h2, hstat, hfi_eq, mul_zero, sub_zero]
      exact mul_neg_of_pos_of_neg (mul_pos hγ hy_pos) hw_lt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hd2_cont t ht_nn).tendsto (Iio_mem_nhds hd2_t))
    refine ⟨δ, hδ, fun u hu ↦ hball ⟨?_, ht_nn.trans hu.1.le⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2]
  · have hd2_t : d2 t = 0 := by
      have h2 := (hasDerivWithinAt_derivWithin_infected hz ht_nn i).derivWithin
        (uniqueDiffOn_Ici 0 t ht_nn)
      change d2 t = _ at h2; rw [h2, hstat, hw_eq, mul_zero, mul_zero, sub_zero]
    have hd3_has := hasDerivWithinAt_secondDerivWithin_infected hz ht_nn i
    have hd3_val :
        derivWithin (fun s ↦ a i * (z s).1 i * sirWeightedInfected b (z s).2) (Ici 0) t *
            sirNodeLogRate a b γ (z t) i +
          (a i * (z t).1 i * sirWeightedInfected b (z t).2) *
            derivWithin (fun s ↦ sirNodeLogRate a b γ (z s) i) (Ici 0) t -
          γ * d2 t < 0 := by
      rw [hw_eq, hd2_t, mul_zero, zero_add, mul_zero, sub_zero, hfi_eq]
      have hw_dot_lt := derivWithin_sirNodeLogRate_lt ha hb hγ hz0 hy0 hz ht_nn i
      rw [hw_eq, mul_zero] at hw_dot_lt
      exact mul_neg_of_pos_of_neg (mul_pos hγ hy_pos) hw_dot_lt
    have hslope : Tendsto (slope d2 t) (𝓝[Ici 0 \ {t}] t) (𝓝 _) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hd3_has
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hslope (Iio_mem_nhds hd3_val))
    refine ⟨δ, hδ, fun u hu ↦ ?_⟩
    have hsp : slope d2 t u < 0 := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2],
      ⟨ht_nn.trans hu.1.le, hu.1.ne'⟩⟩
    rw [slope_def_field, hd2_t, sub_zero, div_neg_iff] at hsp
    exact hsp.elim (fun h ↦ absurd (sub_pos.mpr hu.1) h.2.not_gt) fun h ↦ h.1

private lemma exists_nhds_right_deriv_pos_of_stationary_logRate_pos
    {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hγ : 0 < γ) (hz : IsGlobalForwardODESol
      (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} {t : ℝ} (ht_nn : 0 ≤ t) (hy_pos : 0 < (z t).2 i)
    (hstat : derivWithin (fun s ↦ (z s).2 i) (Ici 0) t = 0)
    (hw_pos : 0 < sirNodeLogRate a b γ (z t) i) :
    ∃ δ > 0, ∀ s ∈ Ioo t (t + δ), 0 < derivWithin (fun u ↦ (z u).2 i) (Ici 0) s := by
  let d1 : ℝ → ℝ := fun s ↦ derivWithin (fun u ↦ (z u).2 i) (Ici 0) s
  have hd1_has : ∀ s ∈ Ici 0, HasDerivWithinAt d1
      (a i * (z s).1 i * sirWeightedInfected b (z s).2 * sirNodeLogRate a b γ (z s) i -
        γ * d1 s) (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_derivWithin_infected hz hs i
  have hd1_cont : ContinuousOn d1 (Ici 0) := HasDerivWithinAt.continuousOn hd1_has
  have hd2_cont : ContinuousOn (fun s ↦
      a i * (z s).1 i * sirWeightedInfected b (z s).2 * sirNodeLogRate a b γ (z s) i -
        γ * d1 s) (Ici 0) :=
    ((HasDerivWithinAt.continuousOn fun u hu ↦ hasDerivWithinAt_newInfectionRate hz hu i).mul
      (continuousOn_sirNodeLogRate hz i)).sub (continuousOn_const.mul hd1_cont)
  have hd_eq := (hasDerivWithinAt_vecMulVec_infected hz ht_nn i).derivWithin
    (uniqueDiffOn_Ici 0 t ht_nn)
  rw [hstat] at hd_eq
  have hfi_eq : a i * (z t).1 i * sirWeightedInfected b (z t).2 = γ * (z t).2 i := by linarith
  have hd2_pos : 0 < a i * (z t).1 i * sirWeightedInfected b (z t).2 *
      sirNodeLogRate a b γ (z t) i - γ * d1 t := by
    rw [hfi_eq, show d1 t = 0 from hstat, mul_zero, sub_zero]
    exact mul_pos (mul_pos hγ hy_pos) hw_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hd2_cont t ht_nn).tendsto (Ioi_mem_nhds hd2_pos))
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hd1_smono : StrictMonoOn d1 (Icc t s) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc t s)
      (hd1_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht_nn))) fun u hu ↦ ?_
    rw [interior_Icc] at hu
    have hu_nn : 0 ≤ u := ht_nn.trans hu.1.le
    rw [(hd1_has u hu_nn).hasDerivAt (Ici_mem_nhds (ht_nn.trans_lt hu.1)) |>.deriv]
    refine hball ⟨?_, hu_nn⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2, hs.2]
  have hlt := hd1_smono (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1
  rwa [show d1 t = 0 from hstat] at hlt

private lemma strictMonoOn_infected_of_derivWithin_pos {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} {u v : ℝ} (hu0 : 0 ≤ u)
    (hpos : ∀ s ∈ Ioo u v, 0 < derivWithin (fun r ↦ (z r).2 i) (Ici 0) s) :
    StrictMonoOn (fun s ↦ (z s).2 i) (Icc u v) :=
  strictMonoOn_of_deriv_pos (convex_Icc u v) (((continuous_apply i).comp_continuousOn
    (continuous_snd.comp_continuousOn hz.continuousOn)).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hu0))) fun s hs ↦ by
    rw [interior_Icc] at hs; rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (hu0.trans_lt hs.1))]
    exact hpos s hs

private lemma strictAntiOn_infected_of_derivWithin_neg {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} {u v : ℝ} (hu0 : 0 ≤ u)
    (hneg : ∀ s ∈ Ioo u v, derivWithin (fun r ↦ (z r).2 i) (Ici 0) s < 0) :
    StrictAntiOn (fun s ↦ (z s).2 i) (Icc u v) :=
  strictAntiOn_of_deriv_neg (convex_Icc u v) (((continuous_apply i).comp_continuousOn
    (continuous_snd.comp_continuousOn hz.continuousOn)).mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hu0))) fun s hs ↦ by
    rw [interior_Icc] at hs; rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (hu0.trans_lt hs.1))]
    exact hneg s hs

private lemma not_isLocalMinOn_of_strictAntiOn_right {f : ℝ → ℝ} {t δ : ℝ} (ht_nn : 0 ≤ t)
    (hδ : 0 < δ) (hanti : StrictAntiOn f (Icc t (t + δ))) : ¬ IsLocalMinOn f (Ici 0) t := by
  intro hmin
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmin
  let r : ℝ := t + min (δ / 2) (ε / 2)
  have hr_gt : t < r := by dsimp [r]; linarith [lt_min (half_pos hδ) (half_pos hε)]
  have hr_mem : r ∈ Metric.ball t ε ∩ Ici 0 := by
    refine ⟨?_, ht_nn.trans hr_gt.le⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)]
    dsimp [r]; linarith [min_le_right (δ / 2) (ε / 2)]
  exact (hanti (left_mem_Icc.mpr (by linarith))
    ⟨hr_gt.le, by dsimp [r]; linarith [min_le_left (δ / 2) (ε / 2)]⟩ hr_gt).not_ge (hball hr_mem)

private lemma not_isLocalMaxOn_of_strictMonoOn_right {f : ℝ → ℝ} {t δ : ℝ} (ht_nn : 0 ≤ t)
    (hδ : 0 < δ) (hmono : StrictMonoOn f (Icc t (t + δ))) : ¬ IsLocalMaxOn f (Ici 0) t :=
  fun hmax ↦ not_isLocalMinOn_of_strictAntiOn_right ht_nn hδ
    (fun _ hx _ hy hxy ↦ neg_lt_neg (hmono hx hy hxy)) hmax.neg

/-- If `0 < (z 0).1 i + (z 0).2 i`, `t ≥ sirNodeTurnTime a b γ z i`, and
`derivWithin (fun s ↦ (z s).2 i) (Ici 0) t = 0`, then `t` is not a local minimum of `(z ·).2 i` on
`Set.Ici 0`. -/
theorem not_isLocalMinOn_infected_of_ge_turnTime {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hxy_pos : 0 < (z 0).1 i + (z 0).2 i) {t : ℝ}
    (ht_ge : sirNodeTurnTime a b γ z i ≤ t)
    (hstat : derivWithin (fun s ↦ (z s).2 i) (Ici 0) t = 0) :
    ¬ IsLocalMinOn (fun s ↦ (z s).2 i) (Ici 0) t := by
  have ht_nn : 0 ≤ t := (sirNodeTurnTime_nonneg ha hb hγ hz0 hy0 hz i).trans ht_ge
  have hy_pos := infected_pos_of_derivWithin_eq_zero ha hb hγ hz0 hy0 hz hxy_pos ht_nn hstat
  have hw_le : sirNodeLogRate a b γ (z t) i ≤ 0 := (eq_or_lt_of_le ht_ge).elim
    (fun h ↦ h ▸ sirNodeLogRate_turnTime_nonpos ha hb hγ hz0 hy0 hz i)
    (fun h ↦ (sirNodeLogRate_neg_of_gt ha hb hγ hz0 hy0 hz h).le)
  obtain ⟨δ, hδ, hs_neg⟩ := exists_nhds_right_deriv_neg_of_stationary_logRate_nonpos
    ha hb hγ hz0 hy0 hz ht_nn hy_pos hstat hw_le
  exact not_isLocalMinOn_of_strictAntiOn_right ht_nn (half_pos hδ)
    (strictAntiOn_infected_of_derivWithin_neg hz ht_nn fun s hs ↦
      hs_neg s ⟨hs.1, by linarith [hs.2]⟩)

end LogRateAndHigherDerivatives

/-! ### 3. Uniqueness, Temporal Bounds, and Precedence of Local Minima -/

section LocalMinima

private lemma derivWithin_nonneg_of_isLocalMinOn_zero {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivWithinAt f f' (Ici 0) 0) (hmin : IsLocalMinOn f (Ici 0) 0) : 0 ≤ f' := by
  have hmem : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 :=
    mem_posTangentConeAt_of_segment_subset fun x hx ↦ by
      rw [segment_eq_image_lineMap] at hx; rcases hx with ⟨t, ht, rfl⟩
      simp [AffineMap.lineMap_apply_module', ht.1]
  simpa using hmin.hasFDerivWithinAt_nonneg hf.hasFDerivWithinAt hmem

private lemma exists_isLocalMaxOn_Ioo_of_two_isLocalMinOn {f : ℝ → ℝ} {r u : ℝ} (hr0 : 0 ≤ r)
    (hru : r < u) (hf : ContinuousOn f (Icc r u))
    (hr_min : IsLocalMinOn f (Ici 0) r) (hu_min : IsLocalMinOn f (Ici 0) u) :
    ∃ s ∈ Ioo r u, IsLocalMaxOn f (Ici 0) s := by
  by_contra hnone; push Not at hnone
  obtain ⟨s, hs_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hru.le) hf
  have hmax_from : ∀ {e x : ℝ}, x ∈ Ioo r u → IsMaxOn f (Icc r u) e → f e ≤ f x → False :=
    fun hx hmax_e hle ↦ hnone _ hx ((IsMaxOn.isLocalMax (fun y hy ↦ (hmax_e hy).trans hle)
      (Icc_mem_nhds hx.1 hx.2)).isLocalMaxOn (Ici 0))
  have hs_not_r : s ≠ r := fun hsr ↦ by
    rw [hsr] at hs_max; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hr_min
    let x : ℝ := r + min ((u - r) / 2) (ε / 2)
    have hx_gt : r < x := by dsimp [x]; linarith [lt_min (half_pos (sub_pos.mpr hru)) (half_pos hε)]
    have hx_lt : x < u := by dsimp [x]; linarith [min_le_left ((u - r) / 2) (ε / 2)]
    refine hmax_from ⟨hx_gt, hx_lt⟩ hs_max (hball ⟨?_, hr0.trans hx_gt.le⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx_gt)]
    dsimp [x]; linarith [min_le_right ((u - r) / 2) (ε / 2)]
  have hs_not_u : s ≠ u := fun hsu ↦ by
    rw [hsu] at hs_max; obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hu_min
    let x : ℝ := u - min ((u - r) / 2) (ε / 2)
    have hx_lt : x < u := by dsimp [x]; linarith [lt_min (half_pos (sub_pos.mpr hru)) (half_pos hε)]
    have hx_gt : r < x := by dsimp [x]; linarith [min_le_left ((u - r) / 2) (ε / 2)]
    refine hmax_from ⟨hx_gt, hx_lt⟩ hs_max (hball ⟨?_, hr0.trans hx_gt.le⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]
    dsimp [x]; linarith [min_le_right ((u - r) / 2) (ε / 2)]
  have hs_Ioo : s ∈ Ioo r u :=
    ⟨lt_of_le_of_ne hs_mem.1 hs_not_r.symm, lt_of_le_of_ne hs_mem.2 hs_not_u⟩
  exact hnone s hs_Ioo ((hs_max.isLocalMax (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)).isLocalMaxOn (Ici 0))

private lemma not_isLocalMinOn_infected_of_pos_of_ge_turnTime {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hxy_pos : 0 < (z 0).1 i + (z 0).2 i) {t : ℝ} (ht_pos : 0 < t)
    (ht_ge : sirNodeTurnTime a b γ z i ≤ t) : ¬ IsLocalMinOn (fun s ↦ (z s).2 i) (Ici 0) t := by
  intro hmin
  have hd : HasDerivAt (fun s ↦ (z s).2 i) (deriv (fun s ↦ (z s).2 i) t) t := by
    have h := hasDerivAt_vecMulVec_infected hz ht_pos i; rwa [h.deriv]
  have hstat : derivWithin (fun s ↦ (z s).2 i) (Ici 0) t = 0 := by
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht_pos)]
    exact (hmin.isLocalMin (Ici_mem_nhds ht_pos)).hasDerivAt_eq_zero hd
  exact not_isLocalMinOn_infected_of_ge_turnTime ha hb hγ hz0 hy0 hz hxy_pos ht_ge hstat hmin

/-- Every local minimum `tCheck ≥ 0` of `y_i` on `Set.Ici 0` satisfies
`0 ≤ tCheck ≤ sirNodeTurnTime a b γ z i`, with strict inequality
`tCheck < sirNodeTurnTime a b γ z i` whenever `0 < sirNodeTurnTime a b γ z i`. -/
theorem localMinOn_infected_bounds {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hxy_pos : 0 < (z 0).1 i + (z 0).2 i) {tCheck : ℝ} (ht_nn : 0 ≤ tCheck)
    (hmin : IsLocalMinOn (fun s ↦ (z s).2 i) (Ici 0) tCheck) :
    0 ≤ tCheck ∧ tCheck ≤ sirNodeTurnTime a b γ z i ∧
      (0 < sirNodeTurnTime a b γ z i → tCheck < sirNodeTurnTime a b γ z i) := by
  have hle : tCheck ≤ sirNodeTurnTime a b γ z i := by
    by_contra hgt; push Not at hgt
    exact not_isLocalMinOn_infected_of_pos_of_ge_turnTime ha hb hγ hz0 hy0 hz hxy_pos
      ((sirNodeTurnTime_nonneg ha hb hγ hz0 hy0 hz i).trans_lt hgt) hgt.le hmin
  refine ⟨ht_nn, hle, fun htBar_pos ↦ lt_of_le_of_ne hle fun heq ↦ ?_⟩
  exact not_isLocalMinOn_infected_of_pos_of_ge_turnTime ha hb hγ hz0 hy0 hz hxy_pos
    (heq ▸ htBar_pos) heq.ge hmin

/-- Characterization of a boundary local minimum at `0` when $\bar{t}_i = 0$:
`(IsLocalMinOn (fun s ↦ (z s).2 i) (Ici 0) tCheck ∧ tCheck = \bar{t}_i ∧ \bar{t}_i = 0) ↔`
`tCheck = 0 ∧ w_i(0) ≤ 0 ∧ 0 < \dot{y}_i(0)`. -/
theorem localMinOn_infected_eq_turnTime_zero_iff {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hxy_pos : 0 < (z 0).1 i + (z 0).2 i) (tCheck : ℝ) :
    (IsLocalMinOn (fun s ↦ (z s).2 i) (Ici 0) tCheck ∧
        tCheck = sirNodeTurnTime a b γ z i ∧ sirNodeTurnTime a b γ z i = 0) ↔
      (tCheck = 0 ∧ sirNodeLogRate a b γ (z 0) i ≤ 0 ∧
        0 < derivWithin (fun s ↦ (z s).2 i) (Ici 0) 0) := by
  constructor
  · rintro ⟨hmin, rfl, htBar0⟩
    have hw0 := (sirNodeTurnTime_eq_zero_iff ha hb hγ hz0 hy0 hz i).mp htBar0
    have hd0_nn : 0 ≤ derivWithin (fun s ↦ (z s).2 i) (Ici 0) 0 := by
      have hd := hasDerivWithinAt_vecMulVec_infected hz self_mem_Ici i
      rw [← hd.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)] at hd
      exact derivWithin_nonneg_of_isLocalMinOn_zero hd (htBar0 ▸ hmin)
    refine ⟨htBar0, hw0, lt_of_le_of_ne hd0_nn fun heq ↦ ?_⟩
    exact not_isLocalMinOn_infected_of_ge_turnTime ha hb hγ hz0 hy0 hz hxy_pos
      htBar0.le heq.symm (htBar0 ▸ hmin)
  · rintro ⟨rfl, hw0, hd0_pos⟩
    have htBar0 := (sirNodeTurnTime_eq_zero_iff ha hb hγ hz0 hy0 hz i).mpr hw0
    refine ⟨?_, htBar0.symm, htBar0⟩
    have hd_within : HasDerivWithinAt (fun s ↦ (z s).2 i)
        (derivWithin (fun s ↦ (z s).2 i) (Ici 0) 0) (Ici 0) 0 := by
      have h := hasDerivWithinAt_vecMulVec_infected hz self_mem_Ici i
      rwa [h.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hasDerivWithinAt_iff_tendsto_slope.mp hd_within) (Ioi_mem_nhds hd0_pos))
    refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun s hs ↦ ?_⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs_pos
    · exact le_rfl
    · have hsp : 0 < slope (fun u ↦ (z u).2 i) 0 s := hball ⟨hs.1, hs.2, hs_pos.ne'⟩
      rw [slope_def_field, sub_zero, div_pos_iff] at hsp
      rcases hsp with ⟨hnum, _⟩ | ⟨_, hden⟩
      · exact sub_nonneg.mp hnum.le
      · exact absurd hs_pos hden.not_gt

/-- No local minimum occurs after a stationary local maximum: if `0 ≤ s`, `s` is a local maximum of
`y_i` on `Set.Ici 0` with `\dot{y}_i(s) = 0`, and `tCheck ≥ 0` is a local minimum of `y_i` on
`Set.Ici 0`, then `¬ s < tCheck`. -/
theorem not_localMinOn_after_stationary_localMaxOn {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hxy_pos : 0 < (z 0).1 i + (z 0).2 i) {s tCheck : ℝ} (hs_nn : 0 ≤ s)
    (hmax : IsLocalMaxOn (fun u ↦ (z u).2 i) (Ici 0) s)
    (hs_stat : derivWithin (fun u ↦ (z u).2 i) (Ici 0) s = 0) (ht_nn : 0 ≤ tCheck)
    (hmin : IsLocalMinOn (fun u ↦ (z u).2 i) (Ici 0) tCheck) : ¬ s < tCheck := by
  intro hst
  have ht_pos : 0 < tCheck := hs_nn.trans_lt hst
  have ht_stat : derivWithin (fun u ↦ (z u).2 i) (Ici 0) tCheck = 0 := by
    have hd : HasDerivAt (fun u ↦ (z u).2 i) (deriv (fun u ↦ (z u).2 i) tCheck) tCheck := by
      have h := hasDerivAt_vecMulVec_infected hz ht_pos i; rwa [h.deriv]
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht_pos)]
    exact (hmin.isLocalMin (Ici_mem_nhds ht_pos)).hasDerivAt_eq_zero hd
  have hys_pos := infected_pos_of_derivWithin_eq_zero ha hb hγ hz0 hy0 hz hxy_pos hs_nn hs_stat
  have hyt_pos := infected_pos_of_derivWithin_eq_zero ha hb hγ hz0 hy0 hz hxy_pos ht_nn ht_stat
  have ht_lt_bar : tCheck < sirNodeTurnTime a b γ z i := by
    have ⟨hle, hlt⟩ := (localMinOn_infected_bounds ha hb hγ hz0 hy0 hz hxy_pos ht_nn hmin).2
    exact hlt (ht_pos.trans_le hle)
  have hw_gt := strictAntiOn_sirNodeLogRate_Icc ha hb hγ hz0 hy0 hz i
    ⟨hs_nn, (hst.trans ht_lt_bar).le⟩ ⟨ht_nn, ht_lt_bar.le⟩ hst
  have hs_d2_nonpos : γ * (z s).2 i * sirNodeLogRate a b γ (z s) i ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hws_pos : 0 < sirNodeLogRate a b γ (z s) i :=
      (mul_pos_iff.mp hpos).elim (fun h ↦ h.2) fun h ↦ absurd h.1 (mul_pos hγ hys_pos).not_gt
    obtain ⟨δ, hδ, hs_pos⟩ := exists_nhds_right_deriv_pos_of_stationary_logRate_pos
      hγ hz hs_nn hys_pos hs_stat hws_pos
    exact not_isLocalMaxOn_of_strictMonoOn_right hs_nn (half_pos hδ)
      (strictMonoOn_infected_of_derivWithin_pos hz hs_nn fun u hu ↦
        hs_pos u ⟨hu.1, by linarith [hu.2]⟩) hmax
  have ht_d2_nonneg : 0 ≤ γ * (z tCheck).2 i * sirNodeLogRate a b γ (z tCheck) i := by
    by_contra hneg; push Not at hneg
    have hwt_lt : sirNodeLogRate a b γ (z tCheck) i < 0 :=
      (mul_neg_iff.mp hneg).elim (fun h ↦ h.2) fun h ↦ absurd h.1 (mul_pos hγ hyt_pos).not_gt
    obtain ⟨δ, hδ, hs_neg⟩ := exists_nhds_right_deriv_neg_of_stationary_logRate_nonpos
      ha hb hγ hz0 hy0 hz ht_nn hyt_pos ht_stat hwt_lt.le
    exact not_isLocalMinOn_of_strictAntiOn_right ht_nn (half_pos hδ)
      (strictAntiOn_infected_of_derivWithin_neg hz ht_nn fun u hu ↦
        hs_neg u ⟨hu.1, by linarith [hu.2]⟩) hmin
  linarith [nonpos_of_mul_nonpos_right hs_d2_nonpos (mul_pos hγ hys_pos),
    nonneg_of_mul_nonneg_right ht_d2_nonneg (mul_pos hγ hyt_pos)]

/-- Under active-subpopulation positivity `0 < (z 0).1 i + (z 0).2 i`, the set
`{t ∈ Set.Ici 0 | IsLocalMinOn (fun s ↦ (z s).2 i) (Ici 0) t}` is a subsingleton. -/
theorem subsingleton_localMinOn_infected {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hxy_pos : 0 < (z 0).1 i + (z 0).2 i) :
    {t ∈ Ici (0 : ℝ) | IsLocalMinOn (fun s ↦ (z s).2 i) (Ici 0) t}.Subsingleton := by
  have hno_pair : ∀ {r u : ℝ}, 0 ≤ r → r < u →
      IsLocalMinOn (fun s ↦ (z s).2 i) (Ici 0) r →
      IsLocalMinOn (fun s ↦ (z s).2 i) (Ici 0) u → False := by
    intro r u hr0 hru hr_min hu_min
    have hy_cont : ContinuousOn (fun s ↦ (z s).2 i) (Icc r u) :=
      ((continuous_apply i).comp_continuousOn
        (continuous_snd.comp_continuousOn hz.continuousOn)).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hr0))
    obtain ⟨s, hs_Ioo, hs_max⟩ :=
      exists_isLocalMaxOn_Ioo_of_two_isLocalMinOn hr0 hru hy_cont hr_min hu_min
    have hs_pos : 0 < s := hr0.trans_lt hs_Ioo.1
    have hs_stat : derivWithin (fun v ↦ (z v).2 i) (Ici 0) s = 0 := by
      have hd : HasDerivAt (fun v ↦ (z v).2 i) (deriv (fun v ↦ (z v).2 i) s) s := by
        have h := hasDerivAt_vecMulVec_infected hz hs_pos i; rwa [h.deriv]
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs_pos)]
      exact (hs_max.isLocalMax (Ici_mem_nhds hs_pos)).hasDerivAt_eq_zero hd
    exact not_localMinOn_after_stationary_localMaxOn ha hb hγ hz0 hy0 hz hxy_pos
      hs_pos.le hs_max hs_stat (hr0.trans hru.le) hu_min hs_Ioo.2
  intro r hr u hu
  rcases lt_trichotomy r u with hru | rfl | hur
  · exact absurd (hno_pair hr.1 hru hr.2 hu.2) id
  · rfl
  · exact absurd (hno_pair hu.1 hur hu.2 hr.2) id

/-- Equality form of `Papers.arxiv_2309_14583.subsingleton_localMinOn_infected`. -/
theorem eq_of_isLocalMinOn_infected {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hxy_pos : 0 < (z 0).1 i + (z 0).2 i) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (hmin₁ : IsLocalMinOn (fun s ↦ (z s).2 i) (Ici 0) t₁)
    (ht₂ : 0 ≤ t₂) (hmin₂ : IsLocalMinOn (fun s ↦ (z s).2 i) (Ici 0) t₂) : t₁ = t₂ :=
  subsingleton_localMinOn_infected ha hb hγ hz0 hy0 hz hxy_pos ⟨ht₁, hmin₁⟩ ⟨ht₂, hmin₂⟩

end LocalMinima

/-! ### 4. Complete Classification of Single-Node Infection Curves -/

section Classification

private lemma infected_pos_of_derivWithin_neg_at {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hz : IsGlobalForwardODESol
      (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z) {i : Fin n} {τ : ℝ} (hτ : 0 ≤ τ)
    (hd_neg : derivWithin (fun s ↦ (z s).2 i) (Ici 0) τ < 0) :
    0 < (z τ).2 i ∧ 0 < (z 0).1 i + (z 0).2 i := by
  have hmem := sirStateSpace_invariant_rankOne ha hb hγ hz0 hz τ hτ
  have hd_eq := (hasDerivWithinAt_vecMulVec_infected hz hτ i).derivWithin
    (uniqueDiffOn_Ici 0 τ hτ)
  have hprod_nn := mul_nonneg
    (mul_nonneg (ha i).le (susceptible_nonneg_of_mem_sirStateSpace hmem i))
    (sirWeightedInfected_nonneg (fun j ↦ (hb j).le) (infected_nonneg_of_mem_sirStateSpace hmem))
  refine ⟨pos_of_mul_pos_right (by linarith : 0 < γ * (z τ).2 i) hγ.le, ?_⟩
  by_contra hnot; push Not at hnot
  have hsum_nn := add_nonneg (susceptible_nonneg_of_mem_sirStateSpace hz0 i)
    (infected_nonneg_of_mem_sirStateSpace hz0 i)
  have h0 : (z τ).2 i = 0 :=
    (infected_eq_zero_of_add_eq_zero hz0 hz (le_antisymm hnot hsum_nn) τ hτ).2
  have hdt_neg : derivWithin (fun s ↦ (z s).2 i) (Ici 0) τ < 0 := hd_neg
  rw [hd_eq, h0, mul_zero, sub_zero] at hdt_neg; linarith

private lemma first_zero_of_sign_change_Icc {d : ℝ → ℝ} {a b : ℝ}
    (hd_cont : ContinuousOn d (Icc a b)) (hda : d a ≠ 0) (hzero : ∃ t₀ ∈ Icc a b, d t₀ = 0) :
    ∃ t₁ ∈ Icc a b, a < t₁ ∧ d t₁ = 0 ∧
      ∀ s ∈ Ico a t₁, (0 < d a → 0 < d s) ∧ (d a < 0 → d s < 0) := by
  let S := {s ∈ Icc a b | d s = 0}
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hzero
  have hS_bdd : BddBelow S := ⟨a, fun _ hs ↦ hs.1.1⟩
  have hS_cl : IsClosed S := (show S = Icc a b ∩ (Icc a b ∩ d ⁻¹' {0}) by ext s; simp [S]) ▸
    isClosed_Icc.inter (hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
  let t₁ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_cl.csInf_mem ⟨t₀, ht₀_mem, ht₀_eq⟩ hS_bdd
  refine ⟨t₁, ht₁_mem.1, lt_of_le_of_ne ht₁_mem.1.1 fun heq ↦ hda (heq ▸ ht₁_mem.2), ht₁_mem.2,
    fun s hs ↦ ⟨fun hda_pos ↦ ?_, fun hda_neg ↦ ?_⟩⟩
  · by_contra hs_le; push Not at hs_le
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hs.1
      (hd_cont.mono (Icc_subset_Icc_right (hs.2.le.trans ht₁_mem.1.2))) ⟨hs_le, hda_pos.le⟩
    linarith [csInf_le hS_bdd ⟨⟨hr_mem.1, hr_mem.2.trans (hs.2.le.trans ht₁_mem.1.2)⟩, hr_eq⟩,
      hr_mem.2, hs.2]
  · by_contra hs_ge; push Not at hs_ge
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hs.1
      (hd_cont.mono (Icc_subset_Icc_right (hs.2.le.trans ht₁_mem.1.2))) ⟨hda_neg.le, hs_ge⟩
    linarith [csInf_le hS_bdd ⟨⟨hr_mem.1, hr_mem.2.trans (hs.2.le.trans ht₁_mem.1.2)⟩, hr_eq⟩,
      hr_mem.2, hs.2]

private lemma infected_deriv_neg_forever_of_neg_of_logRate_nonpos {n : ℕ} {a b : Fin n → ℝ}
    {γ : ℝ} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} {τ : ℝ} (hτ : 0 ≤ τ) (hd_neg : derivWithin (fun s ↦ (z s).2 i) (Ici 0) τ < 0)
    (hw_nonpos : sirNodeLogRate a b γ (z τ) i ≤ 0) :
    ∀ t ∈ Ici τ, derivWithin (fun s ↦ (z s).2 i) (Ici 0) t < 0 := by
  have htBar_le : sirNodeTurnTime a b γ z i ≤ τ :=
    csInf_le (sirNodeTurnSet_properties ha hb hγ hz0 hy0 hz i).2.1 ⟨hτ, hw_nonpos⟩
  let d1 : ℝ → ℝ := fun s ↦ derivWithin (fun u ↦ (z u).2 i) (Ici 0) s
  have hd1_has : ∀ s ∈ Ici 0, HasDerivWithinAt d1
      (a i * (z s).1 i * sirWeightedInfected b (z s).2 * sirNodeLogRate a b γ (z s) i -
        γ * d1 s) (Ici 0) s := fun s hs ↦ hasDerivWithinAt_derivWithin_infected hz hs i
  have hd1_cont : ContinuousOn d1 (Ici 0) := HasDerivWithinAt.continuousOn hd1_has
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hτt
  · exact hd_neg
  · by_contra hnonneg; push Not at hnonneg
    have hcont_Icc : ContinuousOn d1 (Icc τ t) :=
      hd1_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ))
    have hd_neg' : d1 τ < 0 := hd_neg; have hnonneg' : 0 ≤ d1 t := hnonneg
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hτt.le hcont_Icc ⟨hd_neg'.le, hnonneg'⟩
    obtain ⟨t₁, _, ht₁_gt, ht₁_eq, hsign⟩ :=
      first_zero_of_sign_change_Icc hcont_Icc hd_neg'.ne ⟨t₀, ht₀_mem, ht₀_eq⟩
    have ht₁_nn : 0 ≤ t₁ := hτ.trans ht₁_gt.le
    have hw_lt := sirNodeLogRate_neg_of_gt ha hb hγ hz0 hy0 hz (htBar_le.trans_lt ht₁_gt)
    have hy_pos := infected_pos_of_add_pos ha hb hγ hz0 hy0 hz
      (infected_pos_of_derivWithin_neg_at ha hb hγ hz0 hz hτ hd_neg).2 t₁ (hτ.trans_lt ht₁_gt)
    have hd_eq := (hasDerivWithinAt_vecMulVec_infected hz ht₁_nn i).derivWithin
      (uniqueDiffOn_Ici 0 t₁ ht₁_nn)
    have hdt₁_zero : derivWithin (fun u ↦ (z u).2 i) (Ici 0) t₁ = 0 := ht₁_eq
    rw [hdt₁_zero] at hd_eq
    have hd := (hd1_has t₁ ht₁_nn).hasDerivAt (Ici_mem_nhds (hτ.trans_lt ht₁_gt))
    have hd2_neg : deriv d1 t₁ < 0 := by
      rw [hd.deriv, show a i * (z t₁).1 i * sirWeightedInfected b (z t₁).2 = γ * (z t₁).2 i
        from by linarith, show d1 t₁ = 0 from ht₁_eq, mul_zero, sub_zero]
      exact mul_neg_of_pos_of_neg (mul_pos hγ hy_pos) hw_lt
    have hslope : Tendsto (slope d1 t₁) (𝓝[<] t₁) (𝓝 (deriv d1 t₁)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hd.congr_deriv hd.deriv.symm)).mono_left
        (nhdsWithin_mono t₁ fun _ hx ↦ ne_of_lt hx)
    have hev_neg : ∀ᶠ s in 𝓝[<] t₁, slope d1 t₁ s < 0 := hslope (Iio_mem_nhds hd2_neg)
    obtain ⟨s, hs_neg_sp, hs_Ioo⟩ := (hev_neg.and (Ioo_mem_nhdsLT ht₁_gt)).exists
    have hds_neg := (hsign s ⟨hs_Ioo.1.le, hs_Ioo.2⟩).2 hd_neg'
    rw [slope_def_field, show d1 t₁ = 0 from ht₁_eq, sub_zero] at hs_neg_sp
    exact absurd hs_neg_sp (div_pos_of_neg_of_neg hds_neg (sub_neg.mpr hs_Ioo.2)).not_gt

private lemma strictAntiOn_infected_of_deriv_neg_after {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} {t₀ : ℝ} (ht₀_nn : 0 ≤ t₀) (hy_pos : 0 < (z t₀).2 i)
    (hstat : derivWithin (fun s ↦ (z s).2 i) (Ici 0) t₀ = 0)
    (hw_le : sirNodeLogRate a b γ (z t₀) i ≤ 0) : StrictAntiOn (fun s ↦ (z s).2 i) (Ici t₀) := by
  have htBar_le : sirNodeTurnTime a b γ z i ≤ t₀ :=
    csInf_le (sirNodeTurnSet_properties ha hb hγ hz0 hy0 hz i).2.1 ⟨ht₀_nn, hw_le⟩
  obtain ⟨δ, hδ, hneg_near⟩ := exists_nhds_right_deriv_neg_of_stationary_logRate_nonpos
    ha hb hγ hz0 hy0 hz ht₀_nn hy_pos hstat hw_le
  refine strictAntiOn_of_deriv_neg (convex_Ici t₀) (((continuous_apply i).comp_continuousOn
    (continuous_snd.comp_continuousOn hz.continuousOn)).mono (Ici_subset_Ici.mpr ht₀_nn))
    fun t ht ↦ ?_
  rw [interior_Ici] at ht; rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (ht₀_nn.trans_lt ht))]
  let r : ℝ := t₀ + min (δ / 2) ((t - t₀) / 2)
  have hr_gt : t₀ < r := by dsimp [r]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht))]
  have hr_lt_δ : r < t₀ + δ := by dsimp [r]; linarith [min_le_left (δ / 2) ((t - t₀) / 2)]
  have hr_le_t : r ≤ t := by dsimp [r]; linarith [min_le_right (δ / 2) ((t - t₀) / 2)]
  exact infected_deriv_neg_forever_of_neg_of_logRate_nonpos ha hb hγ hz0 hy0 hz
    (ht₀_nn.trans hr_gt.le) (hneg_near r ⟨hr_gt, hr_lt_δ⟩)
    (sirNodeLogRate_neg_of_gt ha hb hγ hz0 hy0 hz (htBar_le.trans_lt hr_gt)).le t hr_le_t

/-- Once the weighted aggregate infected fraction is non-increasing (`\dot{\bar{y}}(τ) ≤ 0`) at
`τ ≥ 0`, any node whose infected fraction is strictly decreasing (`\dot{y}_i(τ) < 0`) continues to
decrease strictly on `[τ, ∞)`. -/
theorem strictAntiOn_infected_Ici_of_aggregate_deriv_nonpos {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} {τ : ℝ} (hτ : 0 ≤ τ)
    (hybar_deriv : derivWithin (fun s ↦ sirWeightedInfected b (z s).2) (Ici 0) τ ≤ 0)
    (hy_deriv : derivWithin (fun s ↦ (z s).2 i) (Ici 0) τ < 0) :
    StrictAntiOn (fun s ↦ (z s).2 i) (Ici τ) := by
  have hybar_pos := sirWeightedInfected_pos hb hz0 hy0 hz τ hτ
  rw [derivWithin_sirWeightedInfected hz hτ] at hybar_deriv
  have htilde_le : sirEffectiveSusceptible a b (z τ).1 ≤ γ := by
    have hsub := nonpos_of_mul_nonpos_right hybar_deriv hybar_pos; linarith
  have hw_nonpos : sirNodeLogRate a b γ (z τ) i ≤ 0 := by
    rw [sirNodeLogRate_apply]; have hp := mul_nonneg (ha i).le hybar_pos.le; linarith
  have hneg := infected_deriv_neg_forever_of_neg_of_logRate_nonpos
    ha hb hγ hz0 hy0 hz hτ hy_deriv hw_nonpos
  refine strictAntiOn_of_deriv_neg (convex_Ici τ) (((continuous_apply i).comp_continuousOn
    (continuous_snd.comp_continuousOn hz.continuousOn)).mono (Ici_subset_Ici.mpr hτ))
    fun t ht ↦ ?_
  rw [interior_Ici] at ht; rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (hτ.trans_lt ht))]
  exact hneg t ht.le

private lemma infected_exists_peak_from_deriv_pos {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hxy_pos : 0 < (z 0).1 i + (z 0).2 i) {τ : ℝ} (hτ : 0 ≤ τ)
    (hd_pos : 0 < derivWithin (fun s ↦ (z s).2 i) (Ici 0) τ) :
    ∃ tHat > τ, StrictMonoOn (fun s ↦ (z s).2 i) (Icc τ tHat) ∧
      StrictAntiOn (fun s ↦ (z s).2 i) (Ici tHat) := by
  let d1 : ℝ → ℝ := fun s ↦ derivWithin (fun u ↦ (z u).2 i) (Ici 0) s
  have hd1_cont : ContinuousOn d1 (Ici 0) :=
    HasDerivWithinAt.continuousOn fun s hs ↦ hasDerivWithinAt_derivWithin_infected hz hs i
  have hex_neg : ∃ T > τ, d1 T < 0 := by
    by_contra hnone; push Not at hnone
    have hy_mono : MonotoneOn (fun s ↦ (z s).2 i) (Ici τ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici τ) (((continuous_apply i).comp_continuousOn
        (continuous_snd.comp_continuousOn hz.continuousOn)).mono (Ici_subset_Ici.mpr hτ))
        (fun t ht ↦ ((hasDerivAt_vecMulVec_infected hz (hτ.trans_lt
          (by simpa [interior_Ici] using ht)) i).differentiableAt).differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Ici] at ht; rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (hτ.trans_lt ht))]
      exact hnone t ht
    obtain ⟨_, _, _, _, hy_lim⟩ :=
      exists_tendsto_sir_limit (isIrreducible_vecMulVec ha hb) hγ hz0 hz
    have hy1_pos := infected_pos_of_add_pos ha hb hγ hz0 hy0 hz hxy_pos (τ + 1) (by linarith)
    have hle_zero := ge_of_tendsto (((continuous_apply i).tendsto 0).comp hy_lim) (by
      filter_upwards [eventually_ge_atTop (τ + 1)] with s hs
      exact hy_mono (by rw [mem_Ici]; linarith) (by rw [mem_Ici]; linarith) hs)
    change (z (τ + 1)).2 i ≤ (0 : Fin n → ℝ) i at hle_zero
    rw [Pi.zero_apply] at hle_zero; linarith
  obtain ⟨T, hT_gt, hT_neg⟩ := hex_neg
  have hcont_Icc : ContinuousOn d1 (Icc τ T) :=
    hd1_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ))
  have hd_pos' : 0 < d1 τ := hd_pos; have hT_neg' : d1 T < 0 := hT_neg
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
    intermediate_value_Icc' hT_gt.le hcont_Icc ⟨hT_neg'.le, hd_pos'.le⟩
  obtain ⟨tHat, _, htHat_gt, htHat_eq, hsign⟩ :=
    first_zero_of_sign_change_Icc hcont_Icc hd_pos'.ne' ⟨t₀, ht₀_mem, ht₀_eq⟩
  have htHat_pos : 0 < tHat := hτ.trans_lt htHat_gt
  have hd_pos_on : ∀ s ∈ Ico τ tHat, 0 < d1 s := fun s hs ↦ (hsign s hs).1 hd_pos'
  have hy_smono :=
    strictMonoOn_infected_of_derivWithin_pos hz hτ fun s hs ↦ hd_pos_on s ⟨hs.1.le, hs.2⟩
  have hy_pos_tHat := infected_pos_of_add_pos ha hb hγ hz0 hy0 hz hxy_pos tHat htHat_pos
  have hw_tHat_nonpos : sirNodeLogRate a b γ (z tHat) i ≤ 0 := by
    have hd_eq := (hasDerivWithinAt_vecMulVec_infected hz htHat_pos.le i).derivWithin
      (uniqueDiffOn_Ici 0 tHat htHat_pos.le)
    have hdtHat_zero : derivWithin (fun u ↦ (z u).2 i) (Ici 0) tHat = 0 := htHat_eq
    rw [hdtHat_zero] at hd_eq
    have hd := (hasDerivWithinAt_derivWithin_infected hz htHat_pos.le i).hasDerivAt
      (Ici_mem_nhds htHat_pos)
    have hslope : Tendsto (slope d1 tHat) (𝓝[<] tHat) (𝓝 (deriv d1 tHat)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hd.congr_deriv hd.deriv.symm)).mono_left
        (nhdsWithin_mono tHat fun _ hx ↦ ne_of_lt hx)
    have hd2_nonpos : deriv d1 tHat ≤ 0 := by
      refine le_of_tendsto hslope ?_; filter_upwards [Ico_mem_nhdsLT htHat_gt] with s hs
      rw [slope_def_field, show d1 tHat = 0 from htHat_eq, sub_zero]
      exact (div_neg_of_pos_of_neg (hd_pos_on s hs) (sub_neg.mpr hs.2)).le
    rw [hd.deriv, show a i * (z tHat).1 i * sirWeightedInfected b (z tHat).2 = γ * (z tHat).2 i
      from by linarith, hdtHat_zero, mul_zero, sub_zero] at hd2_nonpos
    exact nonpos_of_mul_nonpos_right hd2_nonpos (mul_pos hγ hy_pos_tHat)
  exact ⟨tHat, htHat_gt, hy_smono, strictAntiOn_infected_of_deriv_neg_after
    ha hb hγ hz0 hy0 hz htHat_pos.le hy_pos_tHat htHat_eq hw_tHat_nonpos⟩

/-- If `0 < (z 0).1 i + (z 0).2 i`, `\dot{y}_i(0) ≤ 0`, and `w_i(0) ≤ 0`, then `y_i` is strictly
decreasing on `[0, ∞)`. -/
theorem infected_strictAntiOn_of_deriv_nonpos_of_logRate_nonpos {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hxy_pos : 0 < (z 0).1 i + (z 0).2 i)
    (hd0 : derivWithin (fun s ↦ (z s).2 i) (Ici 0) 0 ≤ 0)
    (hw0 : sirNodeLogRate a b γ (z 0) i ≤ 0) : StrictAntiOn (fun s ↦ (z s).2 i) (Ici 0) := by
  rcases lt_or_eq_of_le hd0 with hd_lt | hd_eq
  · have hneg := infected_deriv_neg_forever_of_neg_of_logRate_nonpos ha hb hγ hz0 hy0 hz le_rfl
      hd_lt hw0
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      ((continuous_apply i).comp_continuousOn (continuous_snd.comp_continuousOn hz.continuousOn))
      fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]; exact hneg t ht.le
  · have hy_pos0 := infected_zero_pos_of_derivWithin_eq_zero ha hb hz0 hy0 hz hxy_pos hd_eq
    exact strictAntiOn_infected_of_deriv_neg_after ha hb hγ hz0 hy0 hz le_rfl hy_pos0 hd_eq hw0

/-- If `0 < (z 0).1 i + (z 0).2 i` and either `0 < \dot{y}_i(0)` or `\dot{y}_i(0) = 0 ∧ 0 < w_i(0)`,
then there exists a peak time `tHat > 0` such that `y_i` is strictly increasing on `[0, tHat]` and
strictly decreasing on `[tHat, ∞)`. -/
theorem infected_exists_peak_of_deriv_pos_or_zero_logRate_pos {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hxy_pos : 0 < (z 0).1 i + (z 0).2 i)
    (hcond : 0 < derivWithin (fun s ↦ (z s).2 i) (Ici 0) 0 ∨
      (derivWithin (fun s ↦ (z s).2 i) (Ici 0) 0 = 0 ∧ 0 < sirNodeLogRate a b γ (z 0) i)) :
    ∃ tHat > 0, StrictMonoOn (fun s ↦ (z s).2 i) (Icc 0 tHat) ∧
      StrictAntiOn (fun s ↦ (z s).2 i) (Ici tHat) := by
  rcases hcond with hd_pos | ⟨hd_zero, hw_pos⟩
  · exact infected_exists_peak_from_deriv_pos ha hb hγ hz0 hy0 hz hxy_pos le_rfl hd_pos
  · have hy_pos0 := infected_zero_pos_of_derivWithin_eq_zero ha hb hz0 hy0 hz hxy_pos hd_zero
    obtain ⟨δ, hδ, hd1_pos_near⟩ := exists_nhds_right_deriv_pos_of_stationary_logRate_pos
      hγ hz le_rfl hy_pos0 hd_zero hw_pos
    let r : ℝ := δ / 2; have hr_pos : 0 < r := half_pos hδ
    have hr_lt : r < 0 + δ := by dsimp [r]; linarith
    obtain ⟨tHat, htHat_gt, hy_mono_r, hy_anti⟩ :=
      infected_exists_peak_from_deriv_pos ha hb hγ hz0 hy0 hz hxy_pos hr_pos.le
        (hd1_pos_near r ⟨hr_pos, hr_lt⟩)
    have hy_mono_0r := strictMonoOn_infected_of_derivWithin_pos hz le_rfl fun u hu ↦
      hd1_pos_near u ⟨hu.1, hu.2.trans hr_lt⟩
    have hunion : Icc 0 r ∪ Icc r tHat = Icc 0 tHat := Icc_union_Icc_eq_Icc hr_pos.le htHat_gt.le
    exact ⟨tHat, hr_pos.trans htHat_gt, hunion ▸ StrictMonoOn.union hy_mono_0r hy_mono_r
      (isGreatest_Icc hr_pos.le) (isLeast_Icc htHat_gt.le), hy_anti⟩

/-- If `\dot{y}_i(0) < 0` and `0 < w_i(0)`, then either `y_i` is strictly decreasing on `[0, ∞)` or
there exist `0 < tCheck < tHat` such that `y_i` is strictly decreasing on `[0, tCheck]`, strictly
increasing on `[tCheck, tHat]`, and strictly decreasing on `[tHat, ∞)`. -/
theorem infected_strictAntiOn_or_bimodal_of_deriv_neg_of_logRate_pos {n : ℕ} {a b : Fin n → ℝ}
    {γ : ℝ} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hd0 : derivWithin (fun s ↦ (z s).2 i) (Ici 0) 0 < 0)
    (hw0 : 0 < sirNodeLogRate a b γ (z 0) i) :
    StrictAntiOn (fun s ↦ (z s).2 i) (Ici 0) ∨
      ∃ tCheck tHat : ℝ, 0 < tCheck ∧ tCheck < tHat ∧
        StrictAntiOn (fun s ↦ (z s).2 i) (Icc 0 tCheck) ∧
        StrictMonoOn (fun s ↦ (z s).2 i) (Icc tCheck tHat) ∧
        StrictAntiOn (fun s ↦ (z s).2 i) (Ici tHat) := by
  have ⟨_, hxy_pos⟩ := infected_pos_of_derivWithin_neg_at ha hb hγ hz0 hz le_rfl hd0
  let d1 : ℝ → ℝ := fun s ↦ derivWithin (fun u ↦ (z u).2 i) (Ici 0) s
  have hd1_cont : ContinuousOn d1 (Ici 0) :=
    HasDerivWithinAt.continuousOn fun s hs ↦ hasDerivWithinAt_derivWithin_infected hz hs i
  by_cases hneg_all : ∀ t > 0, d1 t < 0
  · left; refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      ((continuous_apply i).comp_continuousOn (continuous_snd.comp_continuousOn hz.continuousOn))
      fun t ht ↦ ?_
    rw [interior_Ici] at ht; rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]; exact hneg_all t ht
  · push Not at hneg_all; obtain ⟨T, hT_pos, hT_nn⟩ := hneg_all
    have hcont_Icc : ContinuousOn d1 (Icc 0 T) := hd1_cont.mono Icc_subset_Ici_self
    have hd0' : d1 0 < 0 := hd0; have hT_nn' : 0 ≤ d1 T := hT_nn
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hT_pos.le hcont_Icc ⟨hd0'.le, hT_nn'⟩
    obtain ⟨tCheck, _, htCheck_pos, htCheck_eq, hsign⟩ :=
      first_zero_of_sign_change_Icc hcont_Icc hd0'.ne ⟨t₀, ht₀_mem, ht₀_eq⟩
    have hy_anti_left := strictAntiOn_infected_of_derivWithin_neg hz le_rfl fun u hu ↦
      (hsign u ⟨hu.1.le, hu.2⟩).2 hd0'
    have hy_pos_tCheck := infected_pos_of_add_pos ha hb hγ hz0 hy0 hz hxy_pos tCheck htCheck_pos
    rcases lt_or_ge tCheck (sirNodeTurnTime a b γ z i) with hlt_bar | hge_bar
    · right
      have hw_tCheck_pos := (sirNodeTurnTime_pos_and_eq_zero ha hb hγ hz0 hy0 hz hw0).2.2
        tCheck ⟨htCheck_pos.le, hlt_bar⟩
      obtain ⟨δ, hδ, hd1_pos_near⟩ := exists_nhds_right_deriv_pos_of_stationary_logRate_pos
        hγ hz htCheck_pos.le hy_pos_tCheck htCheck_eq hw_tCheck_pos
      let r : ℝ := tCheck + δ / 2
      have hr_gt : tCheck < r := by dsimp [r]; linarith
      have hr_lt : r < tCheck + δ := by dsimp [r]; linarith
      obtain ⟨tHat, htHat_gt, hy_mono_r, hy_anti⟩ :=
        infected_exists_peak_from_deriv_pos ha hb hγ hz0 hy0 hz hxy_pos
          (htCheck_pos.le.trans hr_gt.le) (hd1_pos_near r ⟨hr_gt, hr_lt⟩)
      have hy_mono_mid := strictMonoOn_infected_of_derivWithin_pos hz htCheck_pos.le fun u hu ↦
        hd1_pos_near u ⟨hu.1, hu.2.trans hr_lt⟩
      have hunion : Icc tCheck r ∪ Icc r tHat = Icc tCheck tHat :=
        Icc_union_Icc_eq_Icc hr_gt.le htHat_gt.le
      exact ⟨tCheck, tHat, htCheck_pos, hr_gt.trans htHat_gt, hy_anti_left,
        hunion ▸ StrictMonoOn.union hy_mono_mid hy_mono_r (isGreatest_Icc hr_gt.le)
          (isLeast_Icc htHat_gt.le), hy_anti⟩
    · left
      have hw_tCheck_nonpos : sirNodeLogRate a b γ (z tCheck) i ≤ 0 := by
        rcases eq_or_lt_of_le hge_bar with rfl | hgt_bar
        · exact sirNodeLogRate_turnTime_nonpos ha hb hγ hz0 hy0 hz i
        · exact (sirNodeLogRate_neg_of_gt ha hb hγ hz0 hy0 hz hgt_bar).le
      have hy_anti_right := strictAntiOn_infected_of_deriv_neg_after ha hb hγ hz0 hy0 hz
        htCheck_pos.le hy_pos_tCheck htCheck_eq hw_tCheck_nonpos
      have hunion : Icc 0 tCheck ∪ Ici tCheck = Ici 0 := Icc_union_Ici_eq_Ici htCheck_pos.le
      exact hunion ▸ StrictAntiOn.union hy_anti_left hy_anti_right (isGreatest_Icc htCheck_pos.le)
        isLeast_Ici

/-- If `\dot{y}_i(0) < 0` and `y_i` is not antitone on `[0, ∞)`, then there exist
`0 < tCheck < tHat` such that `y_i` is strictly decreasing on `[0, tCheck]`, strictly increasing on
`[tCheck, tHat]`, and strictly decreasing on `[tHat, ∞)`. -/
theorem infected_exists_bimodal_of_deriv_neg_of_not_antitoneOn {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    {i : Fin n} (hd0 : derivWithin (fun s ↦ (z s).2 i) (Ici 0) 0 < 0)
    (hnot_anti : ¬ AntitoneOn (fun s ↦ (z s).2 i) (Ici 0)) :
    ∃ tCheck tHat : ℝ, 0 < tCheck ∧ tCheck < tHat ∧
      StrictAntiOn (fun s ↦ (z s).2 i) (Icc 0 tCheck) ∧
      StrictMonoOn (fun s ↦ (z s).2 i) (Icc tCheck tHat) ∧
      StrictAntiOn (fun s ↦ (z s).2 i) (Ici tHat) := by
  have ⟨_, hxy_pos⟩ := infected_pos_of_derivWithin_neg_at ha hb hγ hz0 hz le_rfl hd0
  have hw0 : 0 < sirNodeLogRate a b γ (z 0) i := by
    by_contra hle; push Not at hle
    exact hnot_anti (infected_strictAntiOn_of_deriv_nonpos_of_logRate_nonpos ha hb hγ hz0 hy0 hz
      hxy_pos hd0.le hle).antitoneOn
  exact (infected_strictAntiOn_or_bimodal_of_deriv_neg_of_logRate_pos ha hb hγ hz0 hy0 hz
    hd0 hw0).elim (fun hsanti ↦ absurd hsanti.antitoneOn hnot_anti) id

/-- If `∀ j, 0 < (z 0).1 j + (z 0).2 j` and `∀ j, \dot{y}_j(0) ≤ 0`, then every node infection
curve `y_j` is strictly decreasing on `[0, ∞)`. -/
theorem infected_strictAntiOn_forall_of_deriv_nonpos_forall {n : ℕ} {a b : Fin n → ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n) (hy0 : (z 0).2 ≠ 0)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z)
    (hxy_pos : ∀ j, 0 < (z 0).1 j + (z 0).2 j)
    (hd0 : ∀ j, derivWithin (fun s ↦ (z s).2 j) (Ici 0) 0 ≤ 0) :
    ∀ j, StrictAntiOn (fun s ↦ (z s).2 j) (Ici 0) := by
  have hybar_pos := sirWeightedInfected_pos hb hz0 hy0 hz 0 le_rfl
  have hsum : ∑ j, b j * derivWithin (fun s ↦ (z s).2 j) (Ici 0) 0 ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hb j).le (hd0 j)
  have hsum_eq : ∑ j, b j * derivWithin (fun s ↦ (z s).2 j) (Ici 0) 0 =
      sirWeightedInfected b (z 0).2 * (sirEffectiveSusceptible a b (z 0).1 - γ) := by
    have h1 : ∀ j, derivWithin (fun s ↦ (z s).2 j) (Ici 0) 0 =
        a j * (z 0).1 j * sirWeightedInfected b (z 0).2 - γ * (z 0).2 j := fun j ↦
      (hasDerivWithinAt_vecMulVec_infected hz self_mem_Ici j).derivWithin
        (uniqueDiffOn_Ici 0 0 self_mem_Ici)
    simp_rw [h1, mul_sub, Finset.sum_sub_distrib]
    rw [show ∑ j, b j * (a j * (z 0).1 j * sirWeightedInfected b (z 0).2) =
        sirWeightedInfected b (z 0).2 * sirEffectiveSusceptible a b (z 0).1 by
          rw [sirEffectiveSusceptible_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring,
      show ∑ j, b j * (γ * (z 0).2 j) = γ * sirWeightedInfected b (z 0).2 by
        rw [sirWeightedInfected_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    ring
  rw [hsum_eq] at hsum
  have htilde_le : sirEffectiveSusceptible a b (z 0).1 ≤ γ := by
    linarith [nonpos_of_mul_nonpos_right hsum hybar_pos]
  intro j
  exact infected_strictAntiOn_of_deriv_nonpos_of_logRate_nonpos ha hb hγ hz0 hy0 hz (hxy_pos j)
    (hd0 j) (by rw [sirNodeLogRate_apply]; linarith [mul_nonneg (ha j).le hybar_pos.le])

end Classification

/-! ### 5. Sharpness Counterexamples -/

section Counterexamples

/-- Concrete `Fin 2` counterexample showing that when $w_j(0) \le 0$, the implication
$\bar{t}_i \le \bar{t}_j \implies a_j \le a_i$ fails because both turning times equal `0`. -/
theorem exists_counterexample_turnTime_le_iff_nonpos :
    let a : Fin 2 → ℝ := ![1, 2]; let b : Fin 2 → ℝ := ![1, 1]; let γ : ℝ := 3
    let z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1 / 2, 1 / 2], ![1 / 2, 1 / 2])
    (∀ k, 0 < a k) ∧ (∀ k, 0 < b k) ∧ 0 < γ ∧ z₀ ∈ sirStateSpace 2 ∧ z₀.2 ≠ 0 ∧
      ∀ z, IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ z₀ z →
        sirNodeTurnTime a b γ z 0 ≤ sirNodeTurnTime a b γ z 1 ∧ ¬ (a 1 ≤ a 0) := by
  intro a b γ z₀
  have ha : ∀ k, 0 < a k := fun k ↦ by fin_cases k <;> norm_num [a]
  have hb : ∀ k, 0 < b k := fun k ↦ by fin_cases k <;> norm_num [b]
  have hγ : 0 < γ := by norm_num [γ]
  have hz₀ : z₀ ∈ sirStateSpace 2 := by
    refine mem_sirStateSpace_of_nonneg_of_add_le_one (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_) <;>
      (fin_cases k <;> norm_num [z₀])
  have hy₀ : z₀.2 ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [z₀] at h0
  refine ⟨ha, hb, hγ, hz₀, hy₀, fun z hz ↦ ⟨?_, by norm_num [a]⟩⟩
  have hz' : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) γ) univ (z 0) z :=
    ⟨rfl, hz.2.1, hz.2.2⟩
  have hz0_mem : z 0 ∈ sirStateSpace 2 := hz.apply_zero ▸ hz₀
  have hy0_ne : (z 0).2 ≠ 0 := hz.apply_zero ▸ hy₀
  have hw0 : sirNodeLogRate a b γ (z 0) 0 ≤ 0 := by
    rw [hz.apply_zero, sirNodeLogRate_apply, sirEffectiveSusceptible_def, sirWeightedInfected_def,
      Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [a, b, γ, z₀]
  rw [(sirNodeTurnTime_eq_zero_iff ha hb hγ hz0_mem hy0_ne hz' 0).mpr hw0]
  exact sirNodeTurnTime_nonneg ha hb hγ hz0_mem hy0_ne hz' 1

private lemma counterexample_setup_props {α β : ℝ}
    (hx1 : 0 ≤ α) (hy1_pos : 0 < β) (hsum : α + β ≤ 1) :
    let a : Fin 2 → ℝ := ![2, 2]; let b : Fin 2 → ℝ := ![1, 1]
    let z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![0, α], ![0, β])
    let z := networkSIRSol (Matrix.vecMulVec a b) 1 z₀
    (∀ j, 0 < a j) ∧ (∀ j, 0 < b j) ∧ (0 : ℝ) < 1 ∧ z₀ ∈ sirStateSpace 2 ∧ z₀.2 ≠ 0 ∧
      IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) 1) univ z₀ z ∧
      derivWithin (fun s ↦ (z s).2 0) (Ici 0) 0 = 0 ∧
      sirNodeLogRate a b 1 (z 0) 0 = 2 * α - 1 - 2 * β ∧
      (∀ t ≥ 0, (z t).2 0 = 0) := by
  intro a b z₀ z
  have ha : ∀ j, 0 < a j := fun j ↦ by fin_cases j <;> norm_num [a]
  have hb : ∀ j, 0 < b j := fun j ↦ by fin_cases j <;> norm_num [b]
  have hz₀ : z₀ ∈ sirStateSpace 2 := mem_sirStateSpace_of_nonneg_of_add_le_one
    (fun j ↦ by fin_cases j <;> [norm_num [z₀]; simpa [z₀] using hx1])
    (fun j ↦ by fin_cases j <;> [norm_num [z₀]; simpa [z₀] using hy1_pos.le])
    (fun j ↦ by fin_cases j <;> [norm_num [z₀]; simpa [z₀] using hsum])
  have hy₀ : z₀.2 ≠ 0 := fun h ↦ by
    have h1 : z₀.2 1 = 0 := congrFun h 1
    simp only [z₀, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1; exact hy1_pos.ne' h1
  have hz_sol := isGlobalForwardODESol_networkSIRSol
    (isIrreducible_vecMulVec ha hb).nonneg zero_le_one hz₀
  have hz_sol' : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) 1) univ (z 0) z :=
    ⟨rfl, hz_sol.2.1, hz_sol.2.2⟩
  have hz0_mem : z 0 ∈ sirStateSpace 2 := by dsimp [z]; rw [hz_sol.apply_zero]; exact hz₀
  have hzero : (z 0).1 0 + (z 0).2 0 = 0 := by dsimp [z]; rw [hz_sol.apply_zero]; norm_num [z₀]
  have hd0 : derivWithin (fun s ↦ (z s).2 0) (Ici 0) 0 = 0 := by
    rw [(hasDerivWithinAt_vecMulVec_infected hz_sol' self_mem_Ici 0).derivWithin
      (uniqueDiffOn_Ici 0 0 self_mem_Ici)]
    dsimp [z]; rw [hz_sol.apply_zero]; norm_num [z₀]
  have hw0 : sirNodeLogRate a b 1 (z 0) 0 = 2 * α - 1 - 2 * β := by
    rw [sirNodeLogRate_apply, sirEffectiveSusceptible_def, sirWeightedInfected_def,
      Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [z]; rw [hz_sol.apply_zero]; norm_num [a, b, z₀]
  exact ⟨ha, hb, zero_lt_one, hz₀, hy₀, hz_sol, hd0, hw0,
    fun t ht ↦ (infected_eq_zero_of_add_eq_zero hz0_mem hz_sol' hzero t ht).2⟩

/-- Concrete `Fin 2` counterexample showing that without `0 < (z 0).1 i + (z 0).2 i`, a completely
recovered node (`x_0(0) = y_0(0) = 0` with `y(0) ≠ 0`, `w_0(0) ≤ 0`, and `\dot{y}_0(0) ≤ 0`) has
`(z t).2 0 = 0` identically for all `t ≥ 0`, so every `t ≥ 0` is a local minimum on `Set.Ici 0`
and `(z ·).2 0` is not strictly decreasing on `[0, ∞)`. -/
theorem exists_counterexample_lemma2new_v_and_coro_main_i :
    let a : Fin 2 → ℝ := ![2, 2]; let b : Fin 2 → ℝ := ![1, 1]
    let z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![0, 1 / 2], ![0, 1 / 2])
    let z := networkSIRSol (Matrix.vecMulVec a b) 1 z₀
    (∀ j, 0 < a j) ∧ (∀ j, 0 < b j) ∧ (0 : ℝ) < 1 ∧ z₀ ∈ sirStateSpace 2 ∧ z₀.2 ≠ 0 ∧
      IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) 1) univ z₀ z ∧
      derivWithin (fun s ↦ (z s).2 0) (Ici 0) 0 ≤ 0 ∧ sirNodeLogRate a b 1 (z 0) 0 ≤ 0 ∧
      (∀ t ≥ 0, IsLocalMinOn (fun s ↦ (z s).2 0) (Ici 0) t) ∧
      ¬ {t ∈ Ici (0 : ℝ) | IsLocalMinOn (fun s ↦ (z s).2 0) (Ici 0) t}.Subsingleton ∧
      ¬ StrictAntiOn (fun s ↦ (z s).2 0) (Ici 0) := by
  intro a b z₀ z
  obtain ⟨ha, hb, hγ, hz0, hy0, hz_sol, hd0, hw0, hy_all⟩ :=
    counterexample_setup_props (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hmin_all : ∀ t ≥ 0, IsLocalMinOn (fun s ↦ (z s).2 0) (Ici 0) t := fun t ht ↦
    Metric.mem_nhdsWithin_iff.mpr ⟨1, zero_lt_one, fun s hs ↦ by
      change (z t).2 0 ≤ (z s).2 0; rw [hy_all t ht, hy_all s hs.2]⟩
  refine ⟨ha, hb, hγ, hz0, hy0, hz_sol, hd0.le, by linarith, hmin_all, fun hsub ↦ ?_,
    fun hsanti ↦ ?_⟩
  · exact one_ne_zero (hsub ⟨zero_le_one, hmin_all 1 zero_le_one⟩ ⟨le_rfl, hmin_all 0 le_rfl⟩)
  · have hlt := hsanti self_mem_Ici zero_le_one zero_lt_one
    change (z 1).2 0 < (z 0).2 0 at hlt; rw [hy_all 0 le_rfl, hy_all 1 zero_le_one] at hlt
    exact lt_irrefl 0 hlt

/-- Concrete `Fin 2` counterexample showing that without `0 < (z 0).1 i + (z 0).2 i`, a completely
recovered node can satisfy `\dot{y}_0(0) = 0` and `0 < w_0(0)` while `(z t).2 0 = 0` identically
for all `t ≥ 0`, admitting no positive unimodal peak time `tHat > 0`. -/
theorem exists_counterexample_coro_main_ii :
    let a : Fin 2 → ℝ := ![2, 2]; let b : Fin 2 → ℝ := ![1, 1]
    let z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![0, 9 / 10], ![0, 1 / 10])
    let z := networkSIRSol (Matrix.vecMulVec a b) 1 z₀
    (∀ j, 0 < a j) ∧ (∀ j, 0 < b j) ∧ (0 : ℝ) < 1 ∧ z₀ ∈ sirStateSpace 2 ∧ z₀.2 ≠ 0 ∧
      IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec a b) 1) univ z₀ z ∧
      derivWithin (fun s ↦ (z s).2 0) (Ici 0) 0 = 0 ∧ 0 < sirNodeLogRate a b 1 (z 0) 0 ∧
      ¬ ∃ tHat > 0, StrictMonoOn (fun s ↦ (z s).2 0) (Icc 0 tHat) ∧
        StrictAntiOn (fun s ↦ (z s).2 0) (Ici tHat) := by
  intro a b z₀ z
  obtain ⟨ha, hb, hγ, hz0, hy0, hz_sol, hd0, hw0, hy_all⟩ :=
    counterexample_setup_props (α := 9 / 10) (β := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ha, hb, hγ, hz0, hy0, hz_sol, hd0, by linarith, ?_⟩
  rintro ⟨tHat, htHat_pos, hmono, _⟩
  have hlt := hmono (left_mem_Icc.mpr htHat_pos.le) (right_mem_Icc.mpr htHat_pos.le) htHat_pos
  change (z 0).2 0 < (z tHat).2 0 at hlt; rw [hy_all 0 le_rfl, hy_all tHat htHat_pos.le] at hlt
  exact lt_irrefl 0 hlt

end Counterexamples

end Papers.arxiv_2309_14583

end
