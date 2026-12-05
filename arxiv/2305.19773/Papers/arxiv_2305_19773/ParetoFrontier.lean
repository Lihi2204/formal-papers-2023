module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Pareto
   Frontier for the Performance-Complexity Trade-off in Beyond Diagonal Reconfigurable
   Intelligent Surfaces", arXiv:2305.19773 (v2), https://arxiv.org/abs/2305.19773. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2305_19773.SystemModel
public import Papers.arxiv_2305_19773.RayleighExpectation
public import Papers.arxiv_2305_19773.GammaAsymptotics
public import Papers.arxiv_2305_19773.GraphReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Pareto Frontier and Optimal BD-RIS Architectures

This module formalizes Sections IV and V of Matteo Nerini and Bruno Clerckx,
*"Pareto Frontier for the Performance-Complexity Trade-off in Beyond Diagonal Reconfigurable
Intelligent Surfaces"* (`arXiv:2305.19773v2`), deriving the exact closed-form Pareto frontier
for the trade-off between expected received signal power and circuit complexity in SISO
beyond-diagonal reconfigurable intelligent surfaces (BD-RIS), characterizing all Pareto-optimal
BD-RIS architectures, and evaluating benchmark architectures.

## Main declarations

* `Papers.«arxiv-2305.19773».paretoFrontierUnit`,
  `Papers.«arxiv-2305.19773».paretoFrontierPower`: closed-form Pareto frontier expression
  (Equation (21)).
* `Papers.«arxiv-2305.19773».exactComponentPower_optimalGroupSizes_eq_paretoFrontierUnit`:
  identity equating the optimal `G = 2N - C` partition objective with `paretoFrontierUnit N C`.
* `Papers.«arxiv-2305.19773».paretoFrontierUnit_strictMonoOn`,
  `Papers.«arxiv-2305.19773».paretoFrontierPower_strictMonoOn`: strict monotonicity of the
  Pareto frontier along the complexity range `N ≤ C ≤ 2N - 1`.
* `Papers.«arxiv-2305.19773».paretoFrontierUnit_two_mul_sub_one`,
  `Papers.«arxiv-2305.19773».paretoFrontierUnit_self`: tree-connected (`C = 2N - 1`,
  Equation (23)) and single-connected (`C = N`, Equation (24)) endpoint formulas.
* `Papers.«arxiv-2305.19773».expectedMaxReceivedPower_le_paretoFrontierPower`,
  `Papers.«arxiv-2305.19773».expectedMaxReceivedPower_eq_paretoFrontierPower_iff`: sharp upper
  bound and equality characterization for any BD-RIS topology with `circuitComplexity G ≤ C`.
* `Papers.«arxiv-2305.19773».isEfficient_bdRisTradeoffObj_iff`,
  `Papers.«arxiv-2305.19773».mem_paretoFront_bdRisTradeoffObj_iff`: complete characterization of
  all Pareto-efficient BD-RIS graphs and the multiobjective Pareto front.
* `Papers.«arxiv-2305.19773».integral_iSup_receivedPower_le_paretoFrontierPower`,
  `Papers.«arxiv-2305.19773».exists_optimal_bdRis_achieving_paretoFrontierPower`: end-to-end
  physical SISO synthesis connecting symmetric `G`-supported scattering matrices to the Pareto
  frontier.
* `Papers.«arxiv-2305.19773».groupConnectedGraph`,
  `Papers.«arxiv-2305.19773».forestConnectedGraph`: benchmark group-connected and
  forest-connected BD-RIS topologies, their circuit complexities, expected received power
  (Equation (22)), and strict suboptimality results (Section V, Remarks 1--3).

## Source correspondence

* Equation (21) (`\eqref{eq:pareto}`): `paretoFrontierUnit`, `paretoFrontierPower`,
  `exactComponentPower_optimalGroupSizes_eq_paretoFrontierUnit`,
  `expectedMaxReceivedPower_le_paretoFrontierPower`,
  `expectedMaxReceivedPower_eq_paretoFrontierPower_iff`.
* Equation (22) (`\eqref{eq:EPR-group}`): `expectedMaxReceivedPower_groupConnectedGraph`,
  `expectedMaxReceivedPower_forestConnectedGraph`.
* Equation (23) (`\eqref{eq:EPR-fully}`): `paretoFrontierUnit_two_mul_sub_one`,
  `expectedMaxReceivedPower_of_isTree_eq_paretoFrontierPower`,
  `expectedMaxReceivedPower_top_eq_paretoFrontierPower`.
* Equation (24) (`\eqref{eq:EPR-single}`): `paretoFrontierUnit_self`,
  `expectedMaxReceivedPower_bot_eq_paretoFrontierPower`.
* Section V, Remarks 1--3: `isEfficient_bot`, `isEfficient_of_isTree`,
  `not_isEfficient_top`, `forestConnectedGraph_suboptimal_power`,
  `not_isEfficient_forestConnectedGraph`, `groupConnectedGraph_eq_forestConnectedGraph_two`,
  `not_isEfficient_groupConnectedGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2305_19773

open MeasureTheory SimpleGraph
open scoped BigOperators

/-! ### Closed-form Pareto frontier expression (Equation (21)) -/

section ParetoFormula

/-- Closed-form Pareto frontier for the expected received signal power (normalized to `P_T = 1`)
of an `N`-element BD-RIS with circuit complexity `C ∈ [N, 2N - 1]`. -/
noncomputable def paretoFrontierUnit (N C : ℕ) : ℝ :=
  ((C : ℝ) - N) ^ 2 + C +
    (2 * (N : ℝ) - C - 1) * (2 * (N : ℝ) - C - 2) * Real.Gamma (3 / 2) ^ 4 +
      2 * (2 * (N : ℝ) - C - 1) *
        (Real.Gamma ((C : ℝ) - N + 3 / 2) * Real.Gamma (3 / 2) /
          Real.Gamma ((C : ℝ) - N + 1)) ^ 2

/-- Unfolding lemma for `paretoFrontierUnit`. -/
theorem paretoFrontierUnit_def (N C : ℕ) :
    paretoFrontierUnit N C =
      ((C : ℝ) - N) ^ 2 + C +
        (2 * (N : ℝ) - C - 1) * (2 * (N : ℝ) - C - 2) * Real.Gamma (3 / 2) ^ 4 +
          2 * (2 * (N : ℝ) - C - 1) *
            (Real.Gamma ((C : ℝ) - N + 3 / 2) * Real.Gamma (3 / 2) /
              Real.Gamma ((C : ℝ) - N + 1)) ^ 2 :=
  rfl

/-- Closed-form Pareto frontier for the expected received signal power with transmit power `PT`. -/
noncomputable def paretoFrontierPower (PT : ℝ) (N C : ℕ) : ℝ :=
  PT * paretoFrontierUnit N C

/-- Unfolding lemma for `paretoFrontierPower`. -/
theorem paretoFrontierPower_def (PT : ℝ) (N C : ℕ) :
    paretoFrontierPower PT N C = PT * paretoFrontierUnit N C :=
  rfl

/-- Substituting `G = 2N - C` into `exactComponentPower (optimalGroupSizes N G)` yields
`paretoFrontierUnit N C`. -/
theorem exactComponentPower_optimalGroupSizes_eq_paretoFrontierUnit {N C : ℕ} (hN : 1 ≤ N)
    (hNC : N ≤ C) (hCN : C ≤ 2 * N - 1) :
    exactComponentPower (optimalGroupSizes N (2 * N - C)) = paretoFrontierUnit N C := by
  have hG : 1 ≤ 2 * N - C := by omega
  have hGN : 2 * N - C ≤ N := by omega
  have hC_le : C ≤ 2 * N := by omega
  have hcastG : ((2 * N - C : ℕ) : ℝ) = 2 * (N : ℝ) - C := by
    rw [Nat.cast_sub hC_le, Nat.cast_mul, Nat.cast_two]
  rw [exactComponentPower_optimalGroupSizes hG hGN, paretoFrontierUnit_def, hcastG]
  have harg1 : (N : ℝ) - (2 * (N : ℝ) - C) + 3 / 2 = (C : ℝ) - N + 3 / 2 := by ring
  have harg2 : (N : ℝ) - (2 * (N : ℝ) - C) + 1 = (C : ℝ) - N + 1 := by ring
  rw [harg1, harg2]
  ring

private lemma gamma_three_halves_sq : Real.Gamma (3 / 2) ^ 2 = gammaRatioSq 1 := by
  rw [gammaRatioSq_def, Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, Real.Gamma_one,
    div_one]

private lemma gamma_three_halves_pow_four : Real.Gamma (3 / 2) ^ 4 = gammaRatioSq 1 ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, gamma_three_halves_sq]

private lemma paretoFrontierUnit_eq_gammaRatioSq {N C : ℕ} (hNC : N ≤ C) :
    paretoFrontierUnit N C =
      ((C : ℝ) - N) ^ 2 + C +
        (2 * (N : ℝ) - C - 1) * (2 * (N : ℝ) - C - 2) * gammaRatioSq 1 ^ 2 +
          2 * (2 * (N : ℝ) - C - 1) * gammaRatioSq 1 * gammaRatioSq (C - N + 1) := by
  have hm_cast : ((C - N + 1 : ℕ) : ℝ) = (C : ℝ) - N + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hNC, Nat.cast_one]
  have hgm : (Real.Gamma ((C : ℝ) - N + 3 / 2) * Real.Gamma (3 / 2) /
      Real.Gamma ((C : ℝ) - N + 1)) ^ 2 =
      gammaRatioSq 1 * gammaRatioSq (C - N + 1) := by
    rw [gammaRatioSq_def (C - N + 1), hm_cast,
      show (C : ℝ) - N + 1 + 1 / 2 = (C : ℝ) - N + 3 / 2 by ring, ← gamma_three_halves_sq]
    ring
  rw [paretoFrontierUnit_def, gamma_three_halves_pow_four, hgm]
  ring

/-- Unit-step strict increase of `paretoFrontierUnit N` along `N ≤ C < 2N - 1`. -/
theorem paretoFrontierUnit_lt_succ {N C : ℕ} (hN : 1 ≤ N) (hNC : N ≤ C)
    (hCN : C + 1 ≤ 2 * N - 1) :
    paretoFrontierUnit N C < paretoFrontierUnit N (C + 1) := by
  let m : ℕ := C - N + 1
  let g : ℕ := 2 * N - C - 1
  have hm : 1 ≤ m := by omega
  have hg : 1 ≤ g := by omega
  have hNC1 : N ≤ C + 1 := by omega
  have hm_succ : (C + 1) - N + 1 = m + 1 := by omega
  have hm_cast : (m : ℝ) = (C : ℝ) - N + 1 := by
    dsimp [m]
    rw [Nat.cast_add, Nat.cast_sub hNC, Nat.cast_one]
  have hg_cast : (g : ℝ) = 2 * (N : ℝ) - C - 1 := by
    dsimp [g]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * N - C), Nat.cast_sub (by omega : C ≤ 2 * N),
      Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  have hdiff :
      paretoFrontierUnit N (C + 1) - paretoFrontierUnit N C =
        2 * ((m : ℝ) - gammaRatioSq 1 * gammaRatioSq m) +
          2 * ((g : ℝ) - 1) * gammaRatioSq 1 *
            (gammaRatioSq (m + 1) - gammaRatioSq m - gammaRatioSq 1) := by
    rw [paretoFrontierUnit_eq_gammaRatioSq hNC1, paretoFrontierUnit_eq_gammaRatioSq hNC,
      hm_succ, Nat.cast_add, Nat.cast_one]
    have hg1 : 2 * (N : ℝ) - ((C : ℝ) + 1) - 1 = (g : ℝ) - 1 := by linarith
    have hg2 : 2 * (N : ℝ) - ((C : ℝ) + 1) - 2 = (g : ℝ) - 2 := by linarith
    have hg0 : 2 * (N : ℝ) - (C : ℝ) - 1 = (g : ℝ) := by linarith
    have hg0' : 2 * (N : ℝ) - (C : ℝ) - 2 = (g : ℝ) - 1 := by linarith
    have hquad : (((C : ℝ) + 1 - N) ^ 2 + ((C : ℝ) + 1)) - (((C : ℝ) - N) ^ 2 + C) =
        2 * (m : ℝ) := by
      rw [hm_cast]
      ring
    rw [hg1, hg2, hg0, hg0']
    calc
      ((C : ℝ) + 1 - N) ^ 2 + ((C : ℝ) + 1) +
          ((g : ℝ) - 1) * ((g : ℝ) - 2) * gammaRatioSq 1 ^ 2 +
            2 * ((g : ℝ) - 1) * gammaRatioSq 1 * gammaRatioSq (m + 1) -
          (((C : ℝ) - N) ^ 2 + C + (g : ℝ) * ((g : ℝ) - 1) * gammaRatioSq 1 ^ 2 +
            2 * (g : ℝ) * gammaRatioSq 1 * gammaRatioSq m)
        = ((((C : ℝ) + 1 - N) ^ 2 + ((C : ℝ) + 1)) - (((C : ℝ) - N) ^ 2 + C)) +
            (((g : ℝ) - 1) * ((g : ℝ) - 2) - (g : ℝ) * ((g : ℝ) - 1)) * gammaRatioSq 1 ^ 2 +
            2 * ((g : ℝ) - 1) * gammaRatioSq 1 * gammaRatioSq (m + 1) -
            2 * (g : ℝ) * gammaRatioSq 1 * gammaRatioSq m := by ring
      _ = 2 * (m : ℝ) +
            (((g : ℝ) - 1) * ((g : ℝ) - 2) - (g : ℝ) * ((g : ℝ) - 1)) * gammaRatioSq 1 ^ 2 +
            2 * ((g : ℝ) - 1) * gammaRatioSq 1 * gammaRatioSq (m + 1) -
            2 * (g : ℝ) * gammaRatioSq 1 * gammaRatioSq m := by rw [hquad]
      _ = 2 * ((m : ℝ) - gammaRatioSq 1 * gammaRatioSq m) +
            2 * ((g : ℝ) - 1) * gammaRatioSq 1 *
              (gammaRatioSq (m + 1) - gammaRatioSq m - gammaRatioSq 1) := by ring
  have hr1_pos : 0 < gammaRatioSq 1 := gammaRatioSq_pos le_rfl
  have hr1_lt : gammaRatioSq 1 < 1 := by simpa using gammaRatioSq_lt_self le_rfl
  have hrm_pos : 0 < gammaRatioSq m := gammaRatioSq_pos hm
  have hrm_lt : gammaRatioSq m < m := gammaRatioSq_lt_self hm
  have hprod_lt : gammaRatioSq 1 * gammaRatioSq m < m :=
    (mul_lt_of_lt_one_left hrm_pos hr1_lt).trans hrm_lt
  have hfirst : 0 < 2 * ((m : ℝ) - gammaRatioSq 1 * gammaRatioSq m) := by linarith
  have hsuper : gammaRatioSq m + gammaRatioSq 1 < gammaRatioSq (m + 1) :=
    gammaRatioSq_add_lt hm le_rfl
  have hg_ge : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hsecond : 0 ≤ 2 * ((g : ℝ) - 1) * gammaRatioSq 1 *
      (gammaRatioSq (m + 1) - gammaRatioSq m - gammaRatioSq 1) :=
    mul_nonneg (mul_nonneg (by positivity) hr1_pos.le) (by linarith)
  linarith

/-- Strict monotonicity of `paretoFrontierUnit N` on `Set.Icc N (2 * N - 1)` for `1 ≤ N`. -/
theorem paretoFrontierUnit_strictMonoOn {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (paretoFrontierUnit N) (Set.Icc N (2 * N - 1)) := by
  intro C₁ hC₁ C₂ hC₂ hlt
  have hle : C₁ + 1 ≤ C₂ := hlt
  clear hlt
  induction C₂, hle using Nat.le_induction with
  | base => exact paretoFrontierUnit_lt_succ hN hC₁.1 hC₂.2
  | succ k hk ih =>
    have hC₁_le : N ≤ C₁ := hC₁.1
    have hk_le : k + 1 ≤ 2 * N - 1 := hC₂.2
    have hk_mem : k ∈ Set.Icc N (2 * N - 1) := ⟨by omega, by omega⟩
    exact (ih hk_mem).trans (paretoFrontierUnit_lt_succ hN hk_mem.1 hk_le)

/-- Monotonicity of `paretoFrontierUnit N` on `Set.Icc N (2 * N - 1)` for `1 ≤ N`. -/
theorem paretoFrontierUnit_monoOn {N : ℕ} (hN : 1 ≤ N) :
    MonotoneOn (paretoFrontierUnit N) (Set.Icc N (2 * N - 1)) :=
  (paretoFrontierUnit_strictMonoOn hN).monotoneOn

/-- Strict monotonicity of `paretoFrontierPower PT N` on `Set.Icc N (2 * N - 1)` when `0 < PT`
and `1 ≤ N`. -/
theorem paretoFrontierPower_strictMonoOn {PT : ℝ} (hPT : 0 < PT) {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (paretoFrontierPower PT N) (Set.Icc N (2 * N - 1)) := by
  intro C₁ hC₁ C₂ hC₂ hlt
  rw [paretoFrontierPower_def, paretoFrontierPower_def]
  exact mul_lt_mul_of_pos_left (paretoFrontierUnit_strictMonoOn hN hC₁ hC₂ hlt) hPT

/-- At tree complexity `2N - 1`, `paretoFrontierUnit N (2N - 1)` equals `N^2`. -/
theorem paretoFrontierUnit_two_mul_sub_one {N : ℕ} (hN : 1 ≤ N) :
    paretoFrontierUnit N (2 * N - 1) = (N : ℝ) ^ 2 := by
  have hcast : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * N), Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  rw [paretoFrontierUnit_def, hcast]
  ring

/-- At tree complexity `2N - 1` with transmit power `PT`, `paretoFrontierPower PT N (2N - 1)`
equals `PT * N^2`. -/
theorem paretoFrontierPower_two_mul_sub_one (PT : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    paretoFrontierPower PT N (2 * N - 1) = PT * (N : ℝ) ^ 2 := by
  rw [paretoFrontierPower_def, paretoFrontierUnit_two_mul_sub_one hN]

/-- At single-connected complexity `N`, `paretoFrontierUnit N N` equals
`N + N (N - 1) Γ(3 / 2)^4`. -/
theorem paretoFrontierUnit_self (N : ℕ) :
    paretoFrontierUnit N N = (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * Real.Gamma (3 / 2) ^ 4 := by
  rw [paretoFrontierUnit_def]
  have harg1 : (N : ℝ) - (N : ℝ) + 3 / 2 = 3 / 2 := by ring
  have harg2 : (N : ℝ) - (N : ℝ) + 1 = 1 := by ring
  rw [harg1, harg2, Real.Gamma_one, div_one]
  ring

/-- At single-connected complexity `N` with transmit power `PT`, `paretoFrontierPower PT N N`
equals `PT * (N + N (N - 1) Γ(3 / 2)^4)`. -/
theorem paretoFrontierPower_self (PT : ℝ) (N : ℕ) :
    paretoFrontierPower PT N N =
      PT * ((N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * Real.Gamma (3 / 2) ^ 4) := by
  rw [paretoFrontierPower_def, paretoFrontierUnit_self]

/-- Positivity of `paretoFrontierUnit N C` for `1 ≤ N` and `N ≤ C ≤ 2N - 1`. -/
theorem paretoFrontierUnit_pos {N C : ℕ} (hN : 1 ≤ N) (hNC : N ≤ C) (hCN : C ≤ 2 * N - 1) :
    0 < paretoFrontierUnit N C := by
  have hbase : 0 < paretoFrontierUnit N N := by
    rw [paretoFrontierUnit_self]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hG : 0 < Real.Gamma (3 / 2) ^ 4 := pow_pos (Real.Gamma_pos_of_pos (by norm_num)) 4
    have hnonneg : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) * Real.Gamma (3 / 2) ^ 4 :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hN1)) hG.le
    linarith
  have hle : paretoFrontierUnit N N ≤ paretoFrontierUnit N C :=
    paretoFrontierUnit_monoOn hN ⟨le_rfl, by omega⟩ ⟨hNC, hCN⟩ hNC
  exact lt_of_lt_of_le hbase hle

end ParetoFormula

/-! ### Main Pareto frontier theorems and multiobjective characterization -/

section MainParetoTheorems

private lemma exactComponentPower_equiv {K₁ K₂ : ℕ} (e : Fin K₁ ≃ Fin K₂) (n : Fin K₂ → ℕ) :
    exactComponentPower (n ∘ e) = exactComponentPower n := by
  rw [exactComponentPower_def, exactComponentPower_def]
  congr 1
  · rw [← Equiv.sum_comp e (fun i ↦ (n i : ℝ) ^ 2)]
    rfl
  · rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    have herase : Finset.univ.erase (e i₁) = (Finset.univ.erase i₁).map e.toEmbedding := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
        Equiv.coe_toEmbedding]
      exact ⟨fun hj ↦ ⟨e.symm j, fun h ↦ hj (by rw [← h, e.apply_symm_apply]),
        e.apply_symm_apply j⟩, fun ⟨i₂, hi₂, h⟩ hjeq ↦ hi₂ (e.injective (h.trans hjeq))⟩
    rw [herase, Finset.sum_map]
    rfl

private lemma exactComponentPower_componentSizeTuple_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.ConnectedComponent] {K : ℕ}
    (hK : Fintype.card G.ConnectedComponent = K) (hK_pos : 1 ≤ K)
    (hKN : K ≤ Fintype.card V) :
    exactComponentPower (componentSizeTuple G) ≤
      exactComponentPower (optimalGroupSizes (Fintype.card V) K) := by
  let e : Fin K ≃ Fin (Fintype.card G.ConnectedComponent) := finCongr hK.symm
  let n : Fin K → ℕ := componentSizeTuple G ∘ e
  have hn_pos : ∀ i : Fin K, 1 ≤ n i := fun i ↦ one_le_componentSizeTuple G (e i)
  have hn_sum : ∑ i : Fin K, n i = Fintype.card V := by
    rw [← sum_componentSizeTuple G, ← Equiv.sum_comp e (componentSizeTuple G)]
    rfl
  rw [← exactComponentPower_equiv e (componentSizeTuple G)]
  exact exactComponentPower_le_optimal hK_pos hKN hn_pos hn_sum

private lemma bdRisTradeoffObj_lt_of_le_of_lt {V : Type*} [Fintype V] [DecidableEq V] {PT : ℝ}
    {G₁ G₂ : SimpleGraph V} [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]
    (hcplx : circuitComplexity G₁ ≤ circuitComplexity G₂)
    (hexp : expectedMaxReceivedPower PT G₂ ≤ expectedMaxReceivedPower PT G₁)
    (hstrict : circuitComplexity G₁ < circuitComplexity G₂ ∨
      expectedMaxReceivedPower PT G₂ < expectedMaxReceivedPower PT G₁) :
    bdRisTradeoffObj PT G₁ < bdRisTradeoffObj PT G₂ := by
  rw [Pi.lt_def]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rcases i with ⟨_ | _ | k, hk⟩
    · change bdRisTradeoffObj PT G₁ 0 ≤ bdRisTradeoffObj PT G₂ 0
      rw [bdRisTradeoffObj_zero_eq_circuitComplexity, bdRisTradeoffObj_zero_eq_circuitComplexity]
      exact_mod_cast hcplx
    · change bdRisTradeoffObj PT G₁ 1 ≤ bdRisTradeoffObj PT G₂ 1
      rw [bdRisTradeoffObj_one, bdRisTradeoffObj_one]
      linarith
    · omega
  · rcases hstrict with hlt_c | hlt_p
    · refine ⟨⟨0, by omega⟩, ?_⟩
      change bdRisTradeoffObj PT G₁ 0 < bdRisTradeoffObj PT G₂ 0
      rw [bdRisTradeoffObj_zero_eq_circuitComplexity, bdRisTradeoffObj_zero_eq_circuitComplexity]
      exact_mod_cast hlt_c
    · refine ⟨⟨1, by omega⟩, ?_⟩
      change bdRisTradeoffObj PT G₁ 1 < bdRisTradeoffObj PT G₂ 1
      rw [bdRisTradeoffObj_one, bdRisTradeoffObj_one]
      linarith

/-- **Pareto frontier upper bound**: Any BD-RIS architecture `G` on `V` with circuit complexity
`circuitComplexity G ≤ C ≤ 2 |V| - 1` achieves expected received signal power at most
`paretoFrontierPower PT (Fintype.card V) C`. -/
theorem expectedMaxReceivedPower_le_paretoFrontierPower {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {PT : ℝ} (hPT : 0 ≤ PT) (G : SimpleGraph V) [Fintype G.edgeSet] {C : ℕ}
    (hGC : circuitComplexity G ≤ C) (hCN : C ≤ 2 * Fintype.card V - 1) :
    expectedMaxReceivedPower PT G ≤ paretoFrontierPower PT (Fintype.card V) C := by
  classical
  let N := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos
  obtain ⟨F, instF, _, hF_acyc, _, hFC, _, hexp_eq⟩ := exists_isAcyclic_le_same_power G
  have hF_bounds := isAcyclic_circuitComplexity_bounds hF_acyc
  let CF := circuitComplexity F
  have hCF_le_C : CF ≤ C := hFC.trans hGC
  have hCF_mem : CF ∈ Set.Icc N (2 * N - 1) := ⟨hF_bounds.1, hCF_le_C.trans hCN⟩
  have hC_mem : C ∈ Set.Icc N (2 * N - 1) := ⟨hF_bounds.1.trans hCF_le_C, hCN⟩
  have hcomp_F : Fintype.card F.ConnectedComponent = 2 * N - CF :=
    isAcyclic_card_components_eq_two_mul_sub_circuitComplexity hF_acyc
  have hK_pos : 1 ≤ 2 * N - CF := by omega
  have hKN : 2 * N - CF ≤ N := by omega
  have hexp_F : expectedMaxReceivedPower PT F ≤ paretoFrontierPower PT N CF := by
    rw [expectedMaxReceivedPower_eq_mul_exactComponentPower, paretoFrontierPower_def]
    refine mul_le_mul_of_nonneg_left ?_ hPT
    rw [← exactComponentPower_optimalGroupSizes_eq_paretoFrontierUnit
      hN_pos hF_bounds.1 hF_bounds.2]
    exact exactComponentPower_componentSizeTuple_le F hcomp_F hK_pos hKN
  have hmono : paretoFrontierPower PT N CF ≤ paretoFrontierPower PT N C := by
    rw [paretoFrontierPower_def, paretoFrontierPower_def]
    exact mul_le_mul_of_nonneg_left
      (paretoFrontierUnit_monoOn hN_pos hCF_mem hC_mem hCF_le_C) hPT
  rw [← hexp_eq PT]
  exact hexp_F.trans hmono

/-- Universal performance ceiling: for every BD-RIS architecture `G` on `V`,
`expectedMaxReceivedPower PT G ≤ paretoFrontierPower PT (Fintype.card V) (2 * Fintype.card V - 1)`.
-/
theorem expectedMaxReceivedPower_le_tree_bound {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {PT : ℝ} (hPT : 0 ≤ PT) (G : SimpleGraph V) :
    expectedMaxReceivedPower PT G ≤
      paretoFrontierPower PT (Fintype.card V) (2 * Fintype.card V - 1) := by
  classical
  obtain ⟨F, instF, _, hF_acyc, _, _, _, hexp_eq⟩ := exists_isAcyclic_le_same_power G
  have hF_bounds := isAcyclic_circuitComplexity_bounds hF_acyc
  rw [← hexp_eq PT]
  exact expectedMaxReceivedPower_le_paretoFrontierPower hPT F hF_bounds.2 le_rfl

/-- Universal quadratic ceiling: `expectedMaxReceivedPower PT G ≤ PT * (Fintype.card V : ℝ) ^ 2`
for every BD-RIS architecture `G` on `V`. -/
theorem expectedMaxReceivedPower_le_sq_card {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {PT : ℝ} (hPT : 0 ≤ PT) (G : SimpleGraph V) :
    expectedMaxReceivedPower PT G ≤ PT * (Fintype.card V : ℝ) ^ 2 := by
  have h1 := expectedMaxReceivedPower_le_tree_bound hPT G
  rwa [paretoFrontierPower_two_mul_sub_one PT Fintype.card_pos] at h1

/-- **Equality characterization for the Pareto frontier**: For `0 < PT` and
`N ≤ C ≤ 2N - 1`, a BD-RIS architecture `G` with `circuitComplexity G ≤ C` achieves
`paretoFrontierPower PT N C` if and only if `G` is acyclic, has `circuitComplexity G = C`, and
has one connected component of size `C - N + 1` and `2N - C - 1` isolated vertices of size `1`. -/
theorem expectedMaxReceivedPower_eq_paretoFrontierPower_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {PT : ℝ} (hPT : 0 < PT) (G : SimpleGraph V) [Fintype G.edgeSet] {C : ℕ}
    (hNC : Fintype.card V ≤ C) (hCN : C ≤ 2 * Fintype.card V - 1)
    (hGC : circuitComplexity G ≤ C) :
    expectedMaxReceivedPower PT G = paretoFrontierPower PT (Fintype.card V) C ↔
      G.IsAcyclic ∧ circuitComplexity G = C ∧
        ∃ g₀ : G.ConnectedComponent,
          (componentFinset G g₀).card = C - Fintype.card V + 1 ∧
          ∀ g ≠ g₀, (componentFinset G g).card = 1 := by
  classical
  let N := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos
  constructor
  · intro heq
    have hnot_cyc : G.IsAcyclic := by
      by_contra hnot
      obtain ⟨G', _, _, hcomp_succ, _, hexp_eq⟩ := exists_strictly_better_of_not_isAcyclic hnot
      have hG'_bounds : N ≤ circuitComplexity G' := by
        rw [circuitComplexity_def]
        exact Nat.le_add_right N _
      have hG'_lt : circuitComplexity G' < C := by omega
      have hG'_CN : circuitComplexity G' ≤ 2 * N - 1 := by omega
      have hle := expectedMaxReceivedPower_le_paretoFrontierPower hPT.le G' le_rfl hG'_CN
      have hstrict := paretoFrontierPower_strictMonoOn hPT hN_pos
        ⟨hG'_bounds, hG'_CN⟩ ⟨hNC, hCN⟩ hG'_lt
      linarith [hexp_eq PT]
    have hG_bounds := isAcyclic_circuitComplexity_bounds hnot_cyc
    have hGC_eq : circuitComplexity G = C := by
      by_contra hne
      have hlt : circuitComplexity G < C := lt_of_le_of_ne hGC hne
      have hle := expectedMaxReceivedPower_le_paretoFrontierPower hPT.le G le_rfl hG_bounds.2
      have hstrict := paretoFrontierPower_strictMonoOn hPT hN_pos hG_bounds ⟨hNC, hCN⟩ hlt
      linarith
    have hcomp_card : Fintype.card G.ConnectedComponent = 2 * N - C := by
      rw [isAcyclic_card_components_eq_two_mul_sub_circuitComplexity hnot_cyc, hGC_eq]
    have hK_pos : 1 ≤ 2 * N - C := by omega
    have hKN : 2 * N - C ≤ N := by omega
    let eCast : Fin (2 * N - C) ≃ Fin (Fintype.card G.ConnectedComponent) :=
      finCongr hcomp_card.symm
    let n : Fin (2 * N - C) → ℕ := componentSizeTuple G ∘ eCast
    have hn_pos : ∀ i : Fin (2 * N - C), 1 ≤ n i := fun i ↦ one_le_componentSizeTuple G (eCast i)
    have hn_sum : ∑ i : Fin (2 * N - C), n i = N := by
      change ∑ i : Fin (2 * N - C), n i = Fintype.card V
      rw [← sum_componentSizeTuple G, ← Equiv.sum_comp eCast (componentSizeTuple G)]
      rfl
    have hexp_n :
        exactComponentPower n = exactComponentPower (optimalGroupSizes N (2 * N - C)) := by
      have h1 :
          PT * exactComponentPower n =
            PT * exactComponentPower (optimalGroupSizes N (2 * N - C)) := by
        dsimp only [n]
        rw [exactComponentPower_equiv eCast (componentSizeTuple G),
          ← expectedMaxReceivedPower_eq_mul_exactComponentPower, heq, paretoFrontierPower_def,
          exactComponentPower_optimalGroupSizes_eq_paretoFrontierUnit hN_pos hNC hCN]
      exact mul_left_cancel₀ hPT.ne' h1
    obtain ⟨i₀, hi₀, hirest⟩ :=
      (exactComponentPower_eq_optimal_iff hK_pos hKN hn_pos hn_sum).mp hexp_n
    let e : Fin (2 * N - C) ≃ G.ConnectedComponent :=
      eCast.trans (Fintype.equivFin G.ConnectedComponent).symm
    refine ⟨hnot_cyc, hGC_eq, e i₀, ?_, ?_⟩
    · have hi₀_eq : (componentFinset G (e i₀)).card = n i₀ := rfl
      rw [hi₀_eq, hi₀]
      omega
    · intro g hg
      have hne : e.symm g ≠ i₀ := fun h ↦ hg (by rw [← h, e.apply_symm_apply])
      have hg_eq : (componentFinset G g).card = n (e.symm g) := by
        simp [n, e, componentSizeTuple_def]
      rw [hg_eq, hirest (e.symm g) hne]
  · rintro ⟨hG_acyc, hGC_eq, g₀, hg₀, hrest⟩
    have hcomp_card : Fintype.card G.ConnectedComponent = 2 * N - C := by
      rw [isAcyclic_card_components_eq_two_mul_sub_circuitComplexity hG_acyc, hGC_eq]
    have hK_pos : 1 ≤ 2 * N - C := by omega
    have hKN : 2 * N - C ≤ N := by omega
    let eCast : Fin (2 * N - C) ≃ Fin (Fintype.card G.ConnectedComponent) :=
      finCongr hcomp_card.symm
    let e : Fin (2 * N - C) ≃ G.ConnectedComponent :=
      eCast.trans (Fintype.equivFin G.ConnectedComponent).symm
    let n : Fin (2 * N - C) → ℕ := componentSizeTuple G ∘ eCast
    have hn_pos : ∀ i : Fin (2 * N - C), 1 ≤ n i := fun i ↦ one_le_componentSizeTuple G (eCast i)
    have hn_sum : ∑ i : Fin (2 * N - C), n i = N := by
      change ∑ i : Fin (2 * N - C), n i = Fintype.card V
      rw [← sum_componentSizeTuple G, ← Equiv.sum_comp eCast (componentSizeTuple G)]
      rfl
    have hext : ∃ i₀ : Fin (2 * N - C), n i₀ = N - (2 * N - C) + 1 ∧ ∀ i ≠ i₀, n i = 1 := by
      refine ⟨e.symm g₀, ?_, ?_⟩
      · have h1 : n (e.symm g₀) = (componentFinset G g₀).card := by
          simp [n, e, componentSizeTuple_def]
        rw [h1, hg₀]
        omega
      · intro i hi
        exact hrest (e i) fun h ↦ hi (by rw [← h, e.symm_apply_apply])
    have hexp_n := (exactComponentPower_eq_optimal_iff hK_pos hKN hn_pos hn_sum).mpr hext
    rw [expectedMaxReceivedPower_eq_mul_exactComponentPower,
      ← exactComponentPower_equiv eCast (componentSizeTuple G), hexp_n,
      exactComponentPower_optimalGroupSizes_eq_paretoFrontierUnit hN_pos hNC hCN,
      paretoFrontierPower_def]

/-- **Complete characterization of Pareto-optimal BD-RIS architectures**: For `0 < PT` on a
nonempty RIS `V`, a graph `G : SimpleGraph V` is Pareto-efficient for `bdRisTradeoffObj PT` if
and only if `G` is acyclic (a forest) and at most one connected component of `G` has size greater
than `1`. -/
theorem isEfficient_bdRisTradeoffObj_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {PT : ℝ} (hPT : 0 < PT) (G : SimpleGraph V) :
    Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) G ↔
      G.IsAcyclic ∧ ∃ g₀ : G.ConnectedComponent, ∀ g ≠ g₀, (componentFinset G g).card = 1 := by
  classical
  let N := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos
  constructor
  · intro heff
    have hG_acyc : G.IsAcyclic := isAcyclic_of_isEfficient_bdRisTradeoff heff
    have hbounds := isAcyclic_circuitComplexity_bounds hG_acyc
    let C := circuitComplexity G
    obtain ⟨H, instH, hH_acyc, hH_cplx, _, hH_exp⟩ :=
      exists_isAcyclic_optimal_of_complexity (V := V) hbounds.1 hbounds.2
    have hnot_lt : ¬ bdRisTradeoffObj PT H < bdRisTradeoffObj PT G :=
      heff.not_lt (Set.mem_univ H)
    have hH_le_G : expectedMaxReceivedPower PT H ≤ expectedMaxReceivedPower PT G := by
      by_contra hlt_exp
      push Not at hlt_exp
      exact hnot_lt (bdRisTradeoffObj_lt_of_le_of_lt hH_cplx.le hlt_exp.le (Or.inr hlt_exp))
    have hG_le_H : expectedMaxReceivedPower PT G ≤ expectedMaxReceivedPower PT H := by
      rw [hH_exp PT,
        exactComponentPower_optimalGroupSizes_eq_paretoFrontierUnit hN_pos hbounds.1 hbounds.2,
        ← paretoFrontierPower_def]
      exact expectedMaxReceivedPower_le_paretoFrontierPower hPT.le G le_rfl hbounds.2
    have heq_pareto : expectedMaxReceivedPower PT G = paretoFrontierPower PT N C := by
      have : expectedMaxReceivedPower PT G = expectedMaxReceivedPower PT H :=
        le_antisymm hG_le_H hH_le_G
      rw [this, hH_exp PT,
        exactComponentPower_optimalGroupSizes_eq_paretoFrontierUnit hN_pos hbounds.1 hbounds.2,
        paretoFrontierPower_def]
    obtain ⟨_, _, g₀, _, hrest⟩ :=
      (expectedMaxReceivedPower_eq_paretoFrontierPower_iff hPT G hbounds.1 hbounds.2 le_rfl).mp
        heq_pareto
    exact ⟨hG_acyc, g₀, hrest⟩
  · rintro ⟨hG_acyc, g₀, hrest⟩
    have hbounds := isAcyclic_circuitComplexity_bounds hG_acyc
    let C := circuitComplexity G
    have hcomp_card : Fintype.card G.ConnectedComponent = 2 * N - C :=
      isAcyclic_card_components_eq_two_mul_sub_circuitComplexity hG_acyc
    have hsum_rest : ∑ g ∈ Finset.univ.erase g₀, (componentFinset G g).card =
        Fintype.card G.ConnectedComponent - 1 := by
      rw [Finset.sum_congr rfl fun g hg ↦ hrest g (Finset.ne_of_mem_erase hg),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ,
        smul_eq_mul, mul_one]
    have hg₀ : (componentFinset G g₀).card = C - N + 1 := by
      have htot := sum_card_componentFinset G
      rw [← Finset.add_sum_erase Finset.univ (fun g ↦ (componentFinset G g).card)
        (Finset.mem_univ g₀), hsum_rest, hcomp_card] at htot
      change (componentFinset G g₀).card + (2 * N - C - 1) = N at htot
      omega
    have heq_G : expectedMaxReceivedPower PT G = paretoFrontierPower PT N C :=
      (expectedMaxReceivedPower_eq_paretoFrontierPower_iff hPT G hbounds.1 hbounds.2 le_rfl).mpr
        ⟨hG_acyc, rfl, g₀, hg₀, hrest⟩
    rw [Multiobjective.isEfficient_univ_iff]
    intro G' hlt
    rw [Pi.lt_def] at hlt
    obtain ⟨hle_coord, ⟨i₀, hi₀⟩⟩ := hlt
    have hC'_le : circuitComplexity G' ≤ C := by
      have h0 := hle_coord 0
      rw [bdRisTradeoffObj_zero_eq_circuitComplexity,
        bdRisTradeoffObj_zero_eq_circuitComplexity] at h0
      exact_mod_cast h0
    have hexp_le : expectedMaxReceivedPower PT G ≤ expectedMaxReceivedPower PT G' := by
      have h1 := hle_coord 1
      rw [bdRisTradeoffObj_one, bdRisTradeoffObj_one] at h1
      linarith
    have hG'_le_pareto : expectedMaxReceivedPower PT G' ≤ paretoFrontierPower PT N C :=
      expectedMaxReceivedPower_le_paretoFrontierPower hPT.le G' hC'_le hbounds.2
    rcases eq_or_lt_of_le hC'_le with hC'_eq | hC'_lt
    · rcases i₀ with ⟨_ | _ | k, hk⟩
      · change bdRisTradeoffObj PT G' 0 < bdRisTradeoffObj PT G 0 at hi₀
        rw [bdRisTradeoffObj_zero_eq_circuitComplexity,
          bdRisTradeoffObj_zero_eq_circuitComplexity, hC'_eq] at hi₀
        exact lt_irrefl _ hi₀
      · change bdRisTradeoffObj PT G' 1 < bdRisTradeoffObj PT G 1 at hi₀
        rw [bdRisTradeoffObj_one, bdRisTradeoffObj_one] at hi₀
        linarith
      · omega
    · have hG'_bounds : N ≤ circuitComplexity G' := by
        rw [circuitComplexity_def]
        exact Nat.le_add_right N _
      have hG'_CN : circuitComplexity G' ≤ 2 * N - 1 := by omega
      have hle' := expectedMaxReceivedPower_le_paretoFrontierPower hPT.le G' le_rfl hG'_CN
      have hstrict := paretoFrontierPower_strictMonoOn hPT hN_pos
        ⟨hG'_bounds, hG'_CN⟩ hbounds hC'_lt
      linarith

/-- **Multiobjective Pareto front characterization**: For `0 < PT` on a nonempty RIS `V`, the
Pareto front in objective space `(circuitComplexity, -expectedMaxReceivedPower)` consists of
precisely the points `(C, -paretoFrontierPower PT |V| C)` for `|V| ≤ C ≤ 2|V| - 1`. -/
theorem mem_paretoFront_bdRisTradeoffObj_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {PT : ℝ} (hPT : 0 < PT) (y : Fin 2 → ℝ) :
    y ∈ Multiobjective.paretoFront Set.univ (bdRisTradeoffObj (V := V) PT) ↔
      ∃ C : ℕ, Fintype.card V ≤ C ∧ C ≤ 2 * Fintype.card V - 1 ∧
        y = ![(C : ℝ), -paretoFrontierPower PT (Fintype.card V) C] := by
  classical
  let N := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos
  rw [Multiobjective.mem_paretoFront_iff]
  constructor
  · rintro ⟨G, heff, rfl⟩
    obtain ⟨hG_acyc, g₀, hrest⟩ := (isEfficient_bdRisTradeoffObj_iff hPT G).mp heff
    have hbounds := isAcyclic_circuitComplexity_bounds hG_acyc
    let C := circuitComplexity G
    have hcomp_card : Fintype.card G.ConnectedComponent = 2 * N - C :=
      isAcyclic_card_components_eq_two_mul_sub_circuitComplexity hG_acyc
    have hsum_rest : ∑ g ∈ Finset.univ.erase g₀, (componentFinset G g).card =
        Fintype.card G.ConnectedComponent - 1 := by
      rw [Finset.sum_congr rfl fun g hg ↦ hrest g (Finset.ne_of_mem_erase hg),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ g₀), Finset.card_univ,
        smul_eq_mul, mul_one]
    have hg₀ : (componentFinset G g₀).card = C - N + 1 := by
      have htot := sum_card_componentFinset G
      rw [← Finset.add_sum_erase Finset.univ (fun g ↦ (componentFinset G g).card)
        (Finset.mem_univ g₀), hsum_rest, hcomp_card] at htot
      change (componentFinset G g₀).card + (2 * N - C - 1) = N at htot
      omega
    have heq_G : expectedMaxReceivedPower PT G = paretoFrontierPower PT N C :=
      (expectedMaxReceivedPower_eq_paretoFrontierPower_iff hPT G hbounds.1 hbounds.2 le_rfl).mpr
        ⟨hG_acyc, rfl, g₀, hg₀, hrest⟩
    refine ⟨C, hbounds.1, hbounds.2, ?_⟩
    funext i
    fin_cases i
    · change bdRisTradeoffObj PT G 0 = (C : ℝ)
      rw [bdRisTradeoffObj_zero_eq_circuitComplexity]
    · change bdRisTradeoffObj PT G 1 = -paretoFrontierPower PT (Fintype.card V) C
      rw [bdRisTradeoffObj_one, heq_G]
  · rintro ⟨C, hNC, hCN, rfl⟩
    let G_cnt := 2 * N - C
    have hG_pos : 1 ≤ G_cnt := by omega
    have hGN : G_cnt ≤ N := by omega
    obtain ⟨H, instH, hH_acyc, _, hH_cplx, ⟨eH, hH_sizes⟩, hH_exp⟩ :=
      exists_isAcyclic_of_partition (V := V) (optimalGroupSizes N G_cnt)
        (fun g ↦ one_le_optimalGroupSizes g) (sum_optimalGroupSizes hG_pos hGN)
    have hH_cplx_eq : circuitComplexity H = C := by
      rw [hH_cplx]
      dsimp [G_cnt]
      omega
    let g_last : Fin G_cnt := ⟨G_cnt - 1, Nat.sub_lt hG_pos Nat.zero_lt_one⟩
    have hH_eff : Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) H := by
      rw [isEfficient_bdRisTradeoffObj_iff hPT H]
      refine ⟨hH_acyc, eH g_last, fun g hg ↦ ?_⟩
      have hne : eH.symm g ≠ g_last := fun h ↦ hg (by rw [← h, eH.apply_symm_apply])
      have hg_eq : g = eH (eH.symm g) := (eH.apply_symm_apply g).symm
      rw [hg_eq, hH_sizes, optimalGroupSizes_def]
      have hval_ne : (eH.symm g).val ≠ G_cnt - 1 := fun h ↦ hne (Fin.ext h)
      have hlt : (eH.symm g).val + 1 < G_cnt := by omega
      simp [hlt]
    have hH_exp_eq : expectedMaxReceivedPower PT H = paretoFrontierPower PT N C := by
      rw [hH_exp PT,
        exactComponentPower_optimalGroupSizes_eq_paretoFrontierUnit hN_pos hNC hCN,
        paretoFrontierPower_def]
    refine ⟨H, hH_eff, ?_⟩
    funext i
    fin_cases i
    · change bdRisTradeoffObj PT H 0 = (C : ℝ)
      rw [bdRisTradeoffObj_zero_eq_circuitComplexity, hH_cplx_eq]
    · change bdRisTradeoffObj PT H 1 = -paretoFrontierPower PT (Fintype.card V) C
      rw [bdRisTradeoffObj_one, hH_exp_eq]

/-- **End-to-end physical SISO Pareto bound**: For any passive, lossless, reciprocal BD-RIS
interconnection graph `G` with `circuitComplexity G ≤ C ≤ 2 |V| - 1` and reference impedance
`Z₀ > 0`, the expected supremum received signal power over all real symmetric `G`-supported
susceptance matrices under i.i.d. `CN(0, I)` Rayleigh fading is bounded above by
`paretoFrontierPower PT (Fintype.card V) C`. -/
theorem integral_iSup_receivedPower_le_paretoFrontierPower {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {Z₀ PT : ℝ} (hZ₀ : 0 < Z₀) (hPT : 0 ≤ PT)
    (G : SimpleGraph V) [Fintype G.edgeSet] {C : ℕ} (hGC : circuitComplexity G ≤ C)
    (hCN : C ≤ 2 * Fintype.card V - 1) :
    (∫ h : (V → ℂ) × (V → ℂ),
        (⨆ B : {B : Matrix V V ℝ // B.IsSymm ∧ SupportedOnGraph G B},
          receivedPower PT h.1 (scatteringMatrix Z₀ B.1) h.2)
      ∂(rayleighChannelMeasure V)) ≤ paretoFrontierPower PT (Fintype.card V) C := by
  have hcongr :
      (∫ h : (V → ℂ) × (V → ℂ),
          (⨆ B : {B : Matrix V V ℝ // B.IsSymm ∧ SupportedOnGraph G B},
            receivedPower PT h.1 (scatteringMatrix Z₀ B.1) h.2)
        ∂(rayleighChannelMeasure V)) = expectedMaxReceivedPower PT G := by
    rw [expectedMaxReceivedPower_def]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    exact iSup_receivedPower_eq_maxReceivedPower hZ₀ hPT G h.1 h.2
  rw [hcongr]
  exact expectedMaxReceivedPower_le_paretoFrontierPower hPT G hGC hCN

/-- **End-to-end physical SISO Pareto achievability**: For every complexity budget
`C ∈ [|V|, 2|V| - 1]`, there exists an acyclic BD-RIS topology `H` of circuit complexity `C`
whose expected supremum received signal power over symmetric `H`-supported susceptance matrices
attains `paretoFrontierPower PT (Fintype.card V) C` (and is Pareto-efficient whenever `0 < PT`). -/
theorem exists_optimal_bdRis_achieving_paretoFrontierPower {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {Z₀ PT : ℝ} (hZ₀ : 0 < Z₀) (hPT : 0 < PT) {C : ℕ}
    (hNC : Fintype.card V ≤ C) (hCN : C ≤ 2 * Fintype.card V - 1) :
    ∃ (H : SimpleGraph V) (_ : Fintype H.edgeSet),
      H.IsAcyclic ∧
      circuitComplexity H = C ∧
      Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) H ∧
      (∫ h : (V → ℂ) × (V → ℂ),
          (⨆ B : {B : Matrix V V ℝ // B.IsSymm ∧ SupportedOnGraph H B},
            receivedPower PT h.1 (scatteringMatrix Z₀ B.1) h.2)
        ∂(rayleighChannelMeasure V)) = paretoFrontierPower PT (Fintype.card V) C := by
  classical
  let N := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos
  let G_cnt := 2 * N - C
  have hG_pos : 1 ≤ G_cnt := by omega
  have hGN : G_cnt ≤ N := by omega
  obtain ⟨H, instH, hH_acyc, _, hH_cplx, ⟨eH, hH_sizes⟩, hH_exp⟩ :=
    exists_isAcyclic_of_partition (V := V) (optimalGroupSizes N G_cnt)
      (fun g ↦ one_le_optimalGroupSizes g) (sum_optimalGroupSizes hG_pos hGN)
  have hH_cplx_eq : circuitComplexity H = C := by
    rw [hH_cplx]
    dsimp [G_cnt]
    omega
  let g_last : Fin G_cnt := ⟨G_cnt - 1, Nat.sub_lt hG_pos Nat.zero_lt_one⟩
  have hH_eff : Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) H := by
    rw [isEfficient_bdRisTradeoffObj_iff hPT H]
    refine ⟨hH_acyc, eH g_last, fun g hg ↦ ?_⟩
    have hne : eH.symm g ≠ g_last := fun h ↦ hg (by rw [← h, eH.apply_symm_apply])
    have hg_eq : g = eH (eH.symm g) := (eH.apply_symm_apply g).symm
    rw [hg_eq, hH_sizes, optimalGroupSizes_def]
    have hval_ne : (eH.symm g).val ≠ G_cnt - 1 := fun h ↦ hne (Fin.ext h)
    have hlt : (eH.symm g).val + 1 < G_cnt := by omega
    simp [hlt]
  have hcongr :
      (∫ h : (V → ℂ) × (V → ℂ),
          (⨆ B : {B : Matrix V V ℝ // B.IsSymm ∧ SupportedOnGraph H B},
            receivedPower PT h.1 (scatteringMatrix Z₀ B.1) h.2)
        ∂(rayleighChannelMeasure V)) = expectedMaxReceivedPower PT H := by
    rw [expectedMaxReceivedPower_def]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    exact iSup_receivedPower_eq_maxReceivedPower hZ₀ hPT.le H h.1 h.2
  refine ⟨H, instH, hH_acyc, hH_cplx_eq, hH_eff, ?_⟩
  rw [hcongr, hH_exp PT,
    exactComponentPower_optimalGroupSizes_eq_paretoFrontierUnit hN_pos hNC hCN,
    paretoFrontierPower_def]

end MainParetoTheorems

/-! ### Benchmark BD-RIS architectures and Section V remarks -/

section BenchmarkArchitectures

private lemma mul_add_lt_of_lt {G m : ℕ} (g : Fin G) (i : Fin m) :
    g.val * m + i.val < G * m := by
  calc
    g.val * m + i.val < g.val * m + m := Nat.add_lt_add_left i.isLt _
    _ = (g.val + 1) * m := by ring
    _ ≤ G * m := Nat.mul_le_mul_right m g.isLt

/-- Group-connected BD-RIS graph on `Fin N` with `G` disjoint fully-connected groups of equal
size `N / G` (when `G ∣ N`). -/
def groupConnectedGraph (N G : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ u.val / (N / G) = v.val / (N / G)
  symm := ⟨fun _ _ ⟨hne, heq⟩ ↦ ⟨hne.symm, heq.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =]
theorem groupConnectedGraph_adj (N G : ℕ) (u v : Fin N) :
    (groupConnectedGraph N G).Adj u v ↔ u ≠ v ∧ u.val / (N / G) = v.val / (N / G) :=
  Iff.rfl

/-- Forest-connected BD-RIS graph on `Fin N` with `G` disjoint path trees of equal size `N / G`
(when `G ∣ N`). -/
def forestConnectedGraph (N G : ℕ) : SimpleGraph (Fin N) where
  Adj u v :=
    u.val / (N / G) = v.val / (N / G) ∧
      (u.val % (N / G) + 1 = v.val % (N / G) ∨ v.val % (N / G) + 1 = u.val % (N / G))
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ ↦ by omega⟩

@[simp, grind =]
theorem forestConnectedGraph_adj (N G : ℕ) (u v : Fin N) :
    (forestConnectedGraph N G).Adj u v ↔
      u.val / (N / G) = v.val / (N / G) ∧
        (u.val % (N / G) + 1 = v.val % (N / G) ∨ v.val % (N / G) + 1 = u.val % (N / G)) :=
  Iff.rfl

/-- `forestConnectedGraph N G` is a spanning subgraph of `groupConnectedGraph N G`. -/
theorem forestConnectedGraph_le_groupConnectedGraph (N G : ℕ) :
    forestConnectedGraph N G ≤ groupConnectedGraph N G := by
  intro u v hadj
  rw [forestConnectedGraph_adj] at hadj
  rw [groupConnectedGraph_adj]
  refine ⟨fun heq ↦ ?_, hadj.1⟩
  subst heq
  omega

private lemma forestConnectedGraph_walk_div {N G : ℕ} {u v : Fin N}
    (p : (forestConnectedGraph N G).Walk u v) :
    u.val / (N / G) = v.val / (N / G) := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact hadj.1.trans ih

/-- Reachability in `forestConnectedGraph N G` holds if and only if vertices share the same
group quotient `u.val / (N / G) = v.val / (N / G)`. -/
theorem forestConnectedGraph_reachable_iff {N G : ℕ} (hG : 1 ≤ G) (hN : 1 ≤ N) (hdvd : G ∣ N)
    (u v : Fin N) :
    (forestConnectedGraph N G).Reachable u v ↔ u.val / (N / G) = v.val / (N / G) := by
  let m := N / G
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hN hdvd) hG
  have hmul : G * m = N := Nat.mul_div_cancel' hdvd
  constructor
  · rintro ⟨p⟩
    exact forestConnectedGraph_walk_div p
  · intro hdiv
    let g : Fin G := ⟨u.val / m, Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; exact u.isLt)⟩
    let toFinN : Fin m → Fin N := fun i ↦ ⟨g.val * m + i.val, (mul_add_lt_of_lt g i).trans_eq hmul⟩
    have hadj_map : ∀ {a b : Fin m}, (pathGraph m).Adj a b →
        (forestConnectedGraph N G).Adj (toFinN a) (toFinN b) := by
      intro a b hab
      rw [pathGraph_adj] at hab
      rw [forestConnectedGraph_adj]
      have ha_div : (g.val * m + a.val) / m = g.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt a.isLt, Nat.zero_add]
      have hb_div : (g.val * m + b.val) / m = g.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
      have ha_mod : (g.val * m + a.val) % m = a.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
      have hb_mod : (g.val * m + b.val) % m = b.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
      exact ⟨ha_div.trans hb_div.symm, by rw [ha_mod, hb_mod]; exact hab⟩
    let hom : pathGraph m →g forestConnectedGraph N G :=
      { toFun := toFinN
        map_rel' := hadj_map }
    let iu : Fin m := ⟨u.val % m, Nat.mod_lt u.val hm_pos⟩
    let iv : Fin m := ⟨v.val % m, Nat.mod_lt v.val hm_pos⟩
    obtain ⟨p⟩ := preconnected_pathGraph m iu iv
    have hu_eq : toFinN iu = u := by
      apply Fin.ext
      change (u.val / m) * m + u.val % m = u.val
      rw [Nat.mul_comm]
      exact Nat.div_add_mod u.val m
    have hv_eq : toFinN iv = v := by
      apply Fin.ext
      change (u.val / m) * m + v.val % m = v.val
      have hg_v : u.val / m = v.val / m := hdiv
      rw [hg_v, Nat.mul_comm]
      exact Nat.div_add_mod v.val m
    rw [← hu_eq, ← hv_eq]
    exact ⟨p.map hom⟩

/-- `forestConnectedGraph N G` and `groupConnectedGraph N G` have identical reachability
relations. -/
theorem forestConnectedGraph_reachable_eq_groupConnectedGraph {N G : ℕ} (hG : 1 ≤ G)
    (hN : 1 ≤ N) (hdvd : G ∣ N) :
    (forestConnectedGraph N G).Reachable = (groupConnectedGraph N G).Reachable := by
  ext u v
  refine ⟨fun hr ↦ hr.mono (forestConnectedGraph_le_groupConnectedGraph N G), fun hr ↦ ?_⟩
  have hdiv : u.val / (N / G) = v.val / (N / G) := by
    obtain ⟨p⟩ := hr
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact hadj.2.trans ih
  exact (forestConnectedGraph_reachable_iff hG hN hdvd u v).mpr hdiv

private def projModWalk {N G : ℕ} (hm_pos : 0 < N / G) {x y : Fin N}
    (p : (forestConnectedGraph N G).Walk x y) :
    (pathGraph (N / G)).Walk ⟨x.val % (N / G), Nat.mod_lt x.val hm_pos⟩
      ⟨y.val % (N / G), Nat.mod_lt y.val hm_pos⟩ :=
  match p with
  | .nil => .nil
  | .cons hadj q => .cons (pathGraph_adj.mpr hadj.2) (projModWalk hm_pos q)

private lemma projModWalk_edges {N G : ℕ} (hG : 1 ≤ G) (hN : 1 ≤ N) (hdvd : G ∣ N)
    (g : Fin G) {x y : Fin N} (p : (forestConnectedGraph N G).Walk x y)
    (hx : x.val / (N / G) = g.val) :
    let m := N / G
    let hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hN hdvd) hG
    let hmul : G * m = N := Nat.mul_div_cancel' hdvd
    let toFinN : Fin m → Fin N := fun i ↦ ⟨g.val * m + i.val, (mul_add_lt_of_lt g i).trans_eq hmul⟩
    (projModWalk hm_pos p).edges.map (Sym2.map toFinN) = p.edges := by
  intro m hm_pos hmul toFinN
  induction p with
  | nil => rfl
  | @cons u v w hadj q ih =>
    simp only [projModWalk, Walk.edges_cons, List.map_cons]
    have hu_eq : toFinN ⟨u.val % m, Nat.mod_lt u.val hm_pos⟩ = u := by
      apply Fin.ext
      dsimp [toFinN]
      rw [← hx, Nat.mul_comm]
      exact Nat.div_add_mod u.val m
    have hv_div : v.val / m = g.val := hadj.1.symm.trans hx
    have hv_eq : toFinN ⟨v.val % m, Nat.mod_lt v.val hm_pos⟩ = v := by
      apply Fin.ext
      dsimp [toFinN]
      rw [← hv_div, Nat.mul_comm]
      exact Nat.div_add_mod v.val m
    have hedge : Sym2.map toFinN s(⟨u.val % m, Nat.mod_lt u.val hm_pos⟩,
        ⟨v.val % m, Nat.mod_lt v.val hm_pos⟩) = s(u, v) := by
      change s(toFinN ⟨u.val % m, Nat.mod_lt u.val hm_pos⟩,
        toFinN ⟨v.val % m, Nat.mod_lt v.val hm_pos⟩) = s(u, v)
      rw [hu_eq, hv_eq]
    rw [hedge, ih hv_div]

private lemma projModWalk_support {N G : ℕ} (hG : 1 ≤ G) (hN : 1 ≤ N) (hdvd : G ∣ N)
    (g : Fin G) {x y : Fin N} (p : (forestConnectedGraph N G).Walk x y)
    (hx : x.val / (N / G) = g.val) :
    let m := N / G
    let hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hN hdvd) hG
    let hmul : G * m = N := Nat.mul_div_cancel' hdvd
    let toFinN : Fin m → Fin N := fun i ↦ ⟨g.val * m + i.val, (mul_add_lt_of_lt g i).trans_eq hmul⟩
    (projModWalk hm_pos p).support.map toFinN = p.support := by
  intro m hm_pos hmul toFinN
  induction p with
  | @nil u =>
    simp only [projModWalk, Walk.support_nil, List.map_singleton, List.singleton_inj]
    apply Fin.ext
    dsimp [toFinN]
    rw [← hx, Nat.mul_comm]
    exact Nat.div_add_mod u.val m
  | @cons u v w hadj q ih =>
    simp only [projModWalk, Walk.support_cons, List.map_cons]
    have hu_eq : toFinN ⟨u.val % m, Nat.mod_lt u.val hm_pos⟩ = u := by
      apply Fin.ext
      dsimp [toFinN]
      rw [← hx, Nat.mul_comm]
      exact Nat.div_add_mod u.val m
    rw [hu_eq, ih (hadj.1.symm.trans hx)]

/-- `forestConnectedGraph N G` is acyclic (a forest). -/
theorem forestConnectedGraph_isAcyclic {N G : ℕ} (hG : 1 ≤ G) (hN : 1 ≤ N) (hdvd : G ∣ N) :
    (forestConnectedGraph N G).IsAcyclic := by
  let m := N / G
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hN hdvd) hG
  have hmul : G * m = N := Nat.mul_div_cancel' hdvd
  intro u c hc
  let g : Fin G := ⟨u.val / m, Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; exact u.isLt)⟩
  let toFinN : Fin m → Fin N := fun i ↦ ⟨g.val * m + i.val, (mul_add_lt_of_lt g i).trans_eq hmul⟩
  have hcyc : (projModWalk hm_pos c).IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def] at hc ⊢
    refine ⟨?_, ?_, ?_⟩
    · have hnodup := hc.1
      rw [← projModWalk_edges hG hN hdvd g c rfl] at hnodup
      exact hnodup.of_map _
    · intro hnil
      apply hc.2.1
      cases c with
      | nil => rfl
      | cons _ _ => simp [projModWalk] at hnil
    · have hnodup := hc.2.2
      have htail : (projModWalk hm_pos c).support.tail.map toFinN = c.support.tail := by
        rw [List.map_tail, projModWalk_support hG hN hdvd g c rfl]
      rw [← htail] at hnodup
      exact hnodup.of_map _
  exact isAcyclic_pathGraph m (projModWalk hm_pos c) hcyc

/-- Circuit complexity of the group-connected BD-RIS architecture:
`C^{Group} = N (N / G + 1) / 2`. -/
theorem circuitComplexity_groupConnectedGraph {N G : ℕ} (hG : 1 ≤ G) (hN : 1 ≤ N)
    (hdvd : G ∣ N) [Fintype (groupConnectedGraph N G).edgeSet] :
    circuitComplexity (groupConnectedGraph N G) = N * (N / G + 1) / 2 := by
  classical
  let m := N / G
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hN hdvd) hG
  have hmul : G * m = N := Nat.mul_div_cancel' hdvd
  have hdeg : ∀ v : Fin N, (groupConnectedGraph N G).degree v = m - 1 := by
    intro v
    let g : Fin G := ⟨v.val / m, Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; exact v.isLt)⟩
    let emb : Fin m ↪ Fin N :=
      ⟨fun i ↦ ⟨g.val * m + i.val, (mul_add_lt_of_lt g i).trans_eq hmul⟩,
        fun i j h ↦ by injection h with h'; exact Fin.ext (by omega)⟩
    have hv_mem : v ∈ Finset.univ.map emb := by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, emb]
      refine ⟨⟨v.val % m, Nat.mod_lt v.val hm_pos⟩, ?_⟩
      apply Fin.ext
      change (v.val / m) * m + v.val % m = v.val
      rw [Nat.mul_comm]
      exact Nat.div_add_mod v.val m
    have hnb : (groupConnectedGraph N G).neighborFinset v = (Finset.univ.map emb).erase v := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, groupConnectedGraph_adj, Finset.mem_erase,
        Finset.mem_map, Finset.mem_univ, true_and, emb]
      rw [ne_comm]
      refine and_congr_right fun _ ↦ ?_
      constructor
      · intro hdiv
        refine ⟨⟨u.val % m, Nat.mod_lt u.val hm_pos⟩, ?_⟩
        apply Fin.ext
        change (v.val / m) * m + u.val % m = u.val
        have hg_u : v.val / m = u.val / m := hdiv
        rw [hg_u, Nat.mul_comm]
        exact Nat.div_add_mod u.val m
      · rintro ⟨i, rfl⟩
        change v.val / m = (g.val * m + i.val) / m
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem hv_mem,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsum_deg : ∑ v : Fin N, (groupConnectedGraph N G).degree v =
      2 * (groupConnectedGraph N G).edgeFinset.card := by
    convert (groupConnectedGraph N G).sum_degrees_eq_twice_card_edges
  have hsum_val : ∑ v : Fin N, (groupConnectedGraph N G).degree v = N * (m - 1) := by
    rw [Finset.sum_congr rfl fun v _ ↦ hdeg v, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have h2e : 2 * (groupConnectedGraph N G).edgeFinset.card = N * (m - 1) :=
    hsum_deg.symm.trans hsum_val
  have h2c : (N + (groupConnectedGraph N G).edgeFinset.card) * 2 = N * (m + 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    rw [hk] at h2e ⊢
    simp only [Nat.succ_sub_one] at h2e
    linarith [show 2 * N + N * k = N * (k + 1 + 1) by ring]
  rw [circuitComplexity_def, Fintype.card_fin, ← h2c, Nat.mul_div_left _ two_pos]

private def forestConnectedGraphCompEquiv {N G : ℕ} (hG : 1 ≤ G) (hN : 1 ≤ N) (hdvd : G ∣ N) :
    Fin G ≃ (forestConnectedGraph N G).ConnectedComponent :=
  let m := N / G
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hN hdvd) hG
  have hmul : G * m = N := Nat.mul_div_cancel' hdvd
  { toFun := fun g ↦ (forestConnectedGraph N G).connectedComponentMk
      ⟨g.val * m, (mul_add_lt_of_lt g ⟨0, hm_pos⟩).trans_eq hmul⟩
    invFun := Quot.lift
      (fun u : Fin N ↦ ⟨u.val / m, Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; exact u.isLt)⟩)
      fun _ _ h ↦ Fin.ext ((forestConnectedGraph_reachable_iff hG hN hdvd _ _).mp h)
    left_inv := fun g ↦ Fin.ext (Nat.mul_div_left g.val hm_pos)
    right_inv := fun c ↦ by
      obtain ⟨u, hv⟩ := c.exists_rep
      rw [← hv]
      exact ConnectedComponent.sound
        ((forestConnectedGraph_reachable_iff hG hN hdvd _ _).mpr (Nat.mul_div_left _ hm_pos)) }

/-- Circuit complexity of the forest-connected BD-RIS architecture:
`C^{Forest} = 2N - G`. -/
theorem circuitComplexity_forestConnectedGraph {N G : ℕ} (hG : 1 ≤ G) (hN : 1 ≤ N)
    (hdvd : G ∣ N) [Fintype (forestConnectedGraph N G).edgeSet] :
    circuitComplexity (forestConnectedGraph N G) = 2 * N - G := by
  classical
  have hne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hcard_comp : Fintype.card (forestConnectedGraph N G).ConnectedComponent = G :=
    (Fintype.card_congr (forestConnectedGraphCompEquiv hG hN hdvd)).symm.trans (Fintype.card_fin G)
  have hacyc := forestConnectedGraph_isAcyclic hG hN hdvd
  have h1 := isAcyclic_card_components_eq_two_mul_sub_circuitComplexity hacyc
  rw [hcard_comp, Fintype.card_fin] at h1
  have hbounds := @isAcyclic_circuitComplexity_bounds (Fin N) _ hne _ _ hacyc
  rw [Fintype.card_fin] at hbounds
  omega

/-- Expected received signal power achieved by the forest-connected BD-RIS architecture with `G`
groups of size `N / G`. -/
theorem expectedMaxReceivedPower_forestConnectedGraph (PT : ℝ) {N G : ℕ} (hG : 1 ≤ G)
    (hN : 1 ≤ N) (hdvd : G ∣ N) :
    expectedMaxReceivedPower PT (forestConnectedGraph N G) =
      PT * ((N : ℝ) ^ 2 / G +
        (G : ℝ) * ((G : ℝ) - 1) *
          (Real.Gamma (((N / G : ℕ) : ℝ) + 1 / 2) / Real.Gamma ((N / G : ℕ) : ℝ)) ^ 4) := by
  classical
  let m := N / G
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hN hdvd) hG
  have hmul : G * m = N := Nat.mul_div_cancel' hdvd
  let e_comp := forestConnectedGraphCompEquiv hG hN hdvd
  have hcomp_size : ∀ g : Fin G,
      (componentFinset (forestConnectedGraph N G) (e_comp g)).card = m := by
    intro g
    let emb : Fin m ↪ Fin N :=
      ⟨fun i ↦ ⟨g.val * m + i.val, (mul_add_lt_of_lt g i).trans_eq hmul⟩,
        fun i j h ↦ by injection h with h'; exact Fin.ext (by omega)⟩
    have hbij : componentFinset (forestConnectedGraph N G) (e_comp g) = Finset.univ.map emb := by
      ext u
      simp only [mem_componentFinset, Finset.mem_map, Finset.mem_univ, true_and, emb]
      constructor
      · intro hu
        have hdiv : u.val / m = (g.val * m) / m :=
          (forestConnectedGraph_reachable_iff hG hN hdvd u
            ⟨g.val * m, (mul_add_lt_of_lt g ⟨0, hm_pos⟩).trans_eq hmul⟩).mp
            (ConnectedComponent.exact hu)
        rw [Nat.mul_div_left _ hm_pos] at hdiv
        refine ⟨⟨u.val % m, Nat.mod_lt u.val hm_pos⟩, Fin.ext ?_⟩
        change g.val * m + u.val % m = u.val
        rw [← hdiv, Nat.mul_comm]
        exact Nat.div_add_mod u.val m
      · rintro ⟨i, rfl⟩
        refine ConnectedComponent.sound ((forestConnectedGraph_reachable_iff hG hN hdvd _ _).mpr ?_)
        change (g.val * m + i.val) / m = (g.val * m) / m
        rw [Nat.mul_div_left _ hm_pos, Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
          Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard_comp : Fintype.card (forestConnectedGraph N G).ConnectedComponent = G :=
    (Fintype.card_congr e_comp).symm.trans (Fintype.card_fin G)
  let σ : Fin (Fintype.card (forestConnectedGraph N G).ConnectedComponent) ≃ Fin G :=
    (Fintype.equivFin (forestConnectedGraph N G).ConnectedComponent).symm.trans e_comp.symm
  have htuple : componentSizeTuple (forestConnectedGraph N G) = (fun _ : Fin G ↦ m) ∘ σ := by
    funext i
    rw [componentSizeTuple_def, Function.comp_apply]
    have heq : (Fintype.equivFin (forestConnectedGraph N G).ConnectedComponent).symm i =
        e_comp (σ i) := by
      simp [σ]
    rw [heq, hcomp_size]
  have hexp_const : exactComponentPower (fun _ : Fin G ↦ m) =
      (N : ℝ) ^ 2 / G +
        (G : ℝ) * ((G : ℝ) - 1) *
          (Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma m) ^ 4 := by
    rw [exactComponentPower_def]
    have hdiag : ∑ _g : Fin G, (m : ℝ) ^ 2 = (N : ℝ) ^ 2 / G := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hG_ne : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul_r : (G : ℝ) * (m : ℝ) = (N : ℝ) := by exact_mod_cast hmul
      field_simp
      rw [← hmul_r]
      ring
    have hoff : ∑ g₁ : Fin G, ∑ _g₂ ∈ Finset.univ.erase g₁,
          gammaRatioSq m * gammaRatioSq m =
        (G : ℝ) * ((G : ℝ) - 1) * (Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma m) ^ 4 := by
      have hinner : ∀ g₁ : Fin G, ∑ _g₂ ∈ Finset.univ.erase g₁,
            gammaRatioSq m * gammaRatioSq m =
          ((G : ℝ) - 1) * (gammaRatioSq m * gammaRatioSq m) := by
        intro g₁
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ g₁), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hG, Nat.cast_one]
      rw [Finset.sum_congr rfl fun g₁ _ ↦ hinner g₁, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, gammaRatioSq_def]
      ring
    rw [hdiag, hoff]
  rw [expectedMaxReceivedPower_eq_mul_exactComponentPower, htuple,
    exactComponentPower_equiv σ (fun _ : Fin G ↦ m), hexp_const]

/-- Expected received signal power achieved by the group-connected BD-RIS architecture equals
that of the forest-connected architecture. -/
theorem expectedMaxReceivedPower_groupConnectedGraph (PT : ℝ) {N G : ℕ} (hG : 1 ≤ G)
    (hN : 1 ≤ N) (hdvd : G ∣ N) :
    expectedMaxReceivedPower PT (groupConnectedGraph N G) =
      PT * ((N : ℝ) ^ 2 / G +
        (G : ℝ) * ((G : ℝ) - 1) *
          (Real.Gamma (((N / G : ℕ) : ℝ) + 1 / 2) / Real.Gamma ((N / G : ℕ) : ℝ)) ^ 4) := by
  rw [← expectedMaxReceivedPower_of_reachable_eq PT
      (forestConnectedGraph_reachable_eq_groupConnectedGraph hG hN hdvd),
    expectedMaxReceivedPower_forestConnectedGraph PT hG hN hdvd]

/-- The single-connected RIS `⊥` achieves the Pareto frontier at `C = |V|`, has minimum
complexity and minimum expected power among all BD-RIS architectures, and is Pareto-efficient
whenever `0 < PT`. -/
theorem expectedMaxReceivedPower_bot_eq_paretoFrontierPower {V : Type*} [Fintype V]
    [DecidableEq V] (PT : ℝ) :
    expectedMaxReceivedPower PT (⊥ : SimpleGraph V) =
      paretoFrontierPower PT (Fintype.card V) (Fintype.card V) := by
  rw [expectedMaxReceivedPower_def]
  have hfun : (fun h : (V → ℂ) × (V → ℂ) ↦ maxReceivedPower PT (⊥ : SimpleGraph V) h.1 h.2) =
      fun h ↦ PT * (∑ v : V, ‖h.1 v‖ * ‖h.2 v‖) ^ 2 := by
    funext h
    rw [maxReceivedPower_bot]
    simp_rw [norm_mul]
  rw [hfun, MeasureTheory.integral_const_mul, integral_sum_norm_mul_sq, paretoFrontierPower_self]

theorem isEfficient_bot {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {PT : ℝ}
    (hPT : 0 < PT) :
    Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) (⊥ : SimpleGraph V) := by
  classical
  rw [isEfficient_bdRisTradeoffObj_iff hPT]
  refine ⟨isAcyclic_bot, (⊥ : SimpleGraph V).connectedComponentMk (Classical.arbitrary V), ?_⟩
  intro g _
  obtain ⟨v, hv⟩ := g.exists_rep
  have hv' : (⊥ : SimpleGraph V).connectedComponentMk v = g := hv
  rw [← hv']
  have hsing : componentFinset (⊥ : SimpleGraph V) ((⊥ : SimpleGraph V).connectedComponentMk v) =
      {v} := by
    ext u
    simp only [mem_componentFinset, Finset.mem_singleton, ConnectedComponent.eq,
      SimpleGraph.reachable_bot]
  rw [hsing, Finset.card_singleton]

/-- Every tree-connected RIS `T` (`T.IsTree`) achieves the universal expected-power upper bound
`paretoFrontierPower PT |V| (2|V| - 1) = PT * |V|^2`, is Pareto-efficient whenever `0 < PT`, and
attains the performance ceiling with the minimum possible circuit complexity `2|V| - 1`. -/
theorem expectedMaxReceivedPower_of_isTree_eq_paretoFrontierPower {V : Type*} [Fintype V]
    [DecidableEq V] (PT : ℝ) {T : SimpleGraph V} (hT : T.IsTree) :
    expectedMaxReceivedPower PT T =
      paretoFrontierPower PT (Fintype.card V) (2 * Fintype.card V - 1) := by
  have hN : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  rw [expectedMaxReceivedPower_def]
  have hfun : (fun h : (V → ℂ) × (V → ℂ) ↦ maxReceivedPower PT T h.1 h.2) =
      fun h ↦ PT * (∑ v : V, ‖h.1 v‖ ^ 2) * (∑ v : V, ‖h.2 v‖ ^ 2) := by
    funext h
    exact maxReceivedPower_of_connected PT hT.connected h.1 h.2
  rw [hfun]
  have hfun2 : (fun h : (V → ℂ) × (V → ℂ) ↦
      PT * (∑ v : V, ‖h.1 v‖ ^ 2) * (∑ v : V, ‖h.2 v‖ ^ 2)) =
      fun h ↦ PT * (blockNorm Finset.univ h.1 * blockNorm Finset.univ h.2) ^ 2 := by
    funext h
    rw [blockNorm_def, blockNorm_def, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_assoc]
  rw [hfun2, MeasureTheory.integral_const_mul, integral_blockNorm_univ_mul_sq,
    paretoFrontierPower_two_mul_sub_one PT hN]

theorem isEfficient_of_isTree {V : Type*} [Fintype V] [DecidableEq V] {PT : ℝ} (hPT : 0 < PT)
    {T : SimpleGraph V} (hT : T.IsTree) :
    Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) T := by
  rw [@isEfficient_bdRisTradeoffObj_iff V _ _ hT.connected.nonempty PT hPT T]
  have hsub : Subsingleton T.ConnectedComponent :=
    hT.connected.preconnected.subsingleton_connectedComponent
  exact ⟨hT.isAcyclic, T.connectedComponentMk hT.connected.nonempty.some,
    fun g hg ↦ absurd (Subsingleton.elim g _) hg⟩

theorem le_circuitComplexity_of_expectedMaxReceivedPower_eq_sq_card {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {PT : ℝ} (hPT : 0 < PT) (G : SimpleGraph V)
    [Fintype G.edgeSet] (heq : expectedMaxReceivedPower PT G = PT * (Fintype.card V : ℝ) ^ 2) :
    2 * Fintype.card V - 1 ≤ circuitComplexity G := by
  classical
  let N := Fintype.card V
  have hN_pos : 1 ≤ N := Fintype.card_pos
  by_contra hlt
  push Not at hlt
  have hCN : circuitComplexity G ≤ 2 * N - 1 := by omega
  have hG_bounds : N ≤ circuitComplexity G := by
    rw [circuitComplexity_def]
    exact Nat.le_add_right N _
  have hle := expectedMaxReceivedPower_le_paretoFrontierPower hPT.le G le_rfl hCN
  have hstrict := paretoFrontierPower_strictMonoOn hPT hN_pos
    ⟨hG_bounds, hCN⟩ ⟨by omega, le_rfl⟩ hlt
  rw [paretoFrontierPower_two_mul_sub_one PT hN_pos] at hstrict
  linarith

private lemma forestConnectedGraph_not_extremal_components {N G : ℕ} (hG1 : 1 < G) (hGN : G < N)
    (hdvd : G ∣ N) :
    ¬ ∃ g₀ : (forestConnectedGraph N G).ConnectedComponent,
      ∀ g ≠ g₀, (componentFinset (forestConnectedGraph N G) g).card = 1 := by
  have hG : 1 ≤ G := by omega
  have hN : 1 ≤ N := by omega
  let m := N / G
  have hmul : G * m = N := Nat.mul_div_cancel' hdvd
  have hm_ge2 : 2 ≤ m := by
    by_contra hm1
    have hle1 : G * m ≤ G * 1 := Nat.mul_le_mul_left G (by omega)
    rw [hmul, mul_one] at hle1
    omega
  have hm_pos : 0 < m := by omega
  rintro ⟨g₀, hrest⟩
  let u₀ : Fin N := ⟨0, by omega⟩
  let u₁ : Fin N := ⟨m, by simpa using (mul_add_lt_of_lt ⟨1, hG1⟩ ⟨0, hm_pos⟩).trans_eq hmul⟩
  let g_u₀ := (forestConnectedGraph N G).connectedComponentMk u₀
  let g_u₁ := (forestConnectedGraph N G).connectedComponentMk u₁
  have hne_comp : g_u₀ ≠ g_u₁ := by
    intro h
    have hdiv := (forestConnectedGraph_reachable_iff hG hN hdvd u₀ u₁).mp
      (ConnectedComponent.exact h)
    change u₀.val / m = u₁.val / m at hdiv
    have h0 : u₀.val / m = 0 := Nat.zero_div m
    have h1 : u₁.val / m = 1 := Nat.div_self hm_pos
    rw [h0, h1] at hdiv
    exact zero_ne_one hdiv
  have hcard_ge2 : ∀ u : Fin N,
      2 ≤ (componentFinset (forestConnectedGraph N G)
        ((forestConnectedGraph N G).connectedComponentMk u)).card := by
    intro u
    let q : Fin G := ⟨u.val / m, Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; exact u.isLt)⟩
    let x₀ : Fin N := ⟨q.val * m, (mul_add_lt_of_lt q ⟨0, hm_pos⟩).trans_eq hmul⟩
    let x₁ : Fin N := ⟨q.val * m + 1, (mul_add_lt_of_lt q ⟨1, hm_ge2⟩).trans_eq hmul⟩
    have hx_ne : x₀ ≠ x₁ := fun h ↦ by injection h with h'; omega
    have hx₀_mem : x₀ ∈ componentFinset (forestConnectedGraph N G)
        ((forestConnectedGraph N G).connectedComponentMk u) := by
      rw [mem_componentFinset]
      refine ConnectedComponent.sound ((forestConnectedGraph_reachable_iff hG hN hdvd x₀ u).mpr ?_)
      change (q.val * m) / m = q.val
      exact Nat.mul_div_left q.val hm_pos
    have hx₁_mem : x₁ ∈ componentFinset (forestConnectedGraph N G)
        ((forestConnectedGraph N G).connectedComponentMk u) := by
      rw [mem_componentFinset]
      refine ConnectedComponent.sound ((forestConnectedGraph_reachable_iff hG hN hdvd x₁ u).mpr ?_)
      change (q.val * m + 1) / m = q.val
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
        Nat.div_eq_of_lt (by omega : 1 < m), Nat.zero_add]
    have hsub : ({x₀, x₁} : Finset (Fin N)) ⊆
        componentFinset (forestConnectedGraph N G)
          ((forestConnectedGraph N G).connectedComponentMk u) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hx₀_mem
      · exact hx₁_mem
    exact (Finset.card_pair hx_ne) ▸ Finset.card_le_card hsub
  by_cases hg₀_eq : g_u₀ = g₀
  · have h1 := hrest g_u₁ (by rw [← hg₀_eq]; exact hne_comp.symm)
    dsimp only [g_u₁] at h1
    have h2 := hcard_ge2 u₁
    omega
  · have h1 := hrest g_u₀ hg₀_eq
    dsimp only [g_u₀] at h1
    have h2 := hcard_ge2 u₀
    omega

/-- For `1 < G < N` with `G ∣ N`, the forest-connected BD-RIS architecture has strictly lower
expected received signal power than the Pareto frontier at the same circuit complexity `2N - G`,
and is therefore not Pareto-efficient. -/
theorem forestConnectedGraph_suboptimal_power {PT : ℝ} (hPT : 0 < PT) {N G : ℕ} (hG1 : 1 < G)
    (hGN : G < N) (hdvd : G ∣ N) :
    expectedMaxReceivedPower PT (forestConnectedGraph N G) <
      paretoFrontierPower PT N (2 * N - G) := by
  classical
  have hG : 1 ≤ G := by omega
  have hN : 1 ≤ N := by omega
  have hne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hcplx := circuitComplexity_forestConnectedGraph hG hN hdvd
  have hNC : Fintype.card (Fin N) ≤ 2 * N - G := by rw [Fintype.card_fin]; omega
  have hCN : 2 * N - G ≤ 2 * Fintype.card (Fin N) - 1 := by rw [Fintype.card_fin]; omega
  have hGC : circuitComplexity (forestConnectedGraph N G) ≤ 2 * N - G := by rw [hcplx]
  have hle : expectedMaxReceivedPower PT (forestConnectedGraph N G) ≤
      paretoFrontierPower PT (Fintype.card (Fin N)) (2 * N - G) :=
    @expectedMaxReceivedPower_le_paretoFrontierPower (Fin N) _ _ hne PT hPT.le
      (forestConnectedGraph N G) _ (2 * N - G) hGC hCN
  rw [Fintype.card_fin] at hle
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have heq' : expectedMaxReceivedPower PT (forestConnectedGraph N G) =
      paretoFrontierPower PT (Fintype.card (Fin N)) (2 * N - G) := by
    rwa [Fintype.card_fin]
  obtain ⟨_, _, g₀, _, hrest⟩ :=
    (@expectedMaxReceivedPower_eq_paretoFrontierPower_iff (Fin N) _ _ hne PT hPT
      (forestConnectedGraph N G) _ (2 * N - G) hNC hCN hGC).mp heq'
  exact forestConnectedGraph_not_extremal_components hG1 hGN hdvd ⟨g₀, hrest⟩

theorem not_isEfficient_forestConnectedGraph {PT : ℝ} (hPT : 0 < PT) {N G : ℕ} (hG1 : 1 < G)
    (hGN : G < N) (hdvd : G ∣ N) :
    ¬ Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) (forestConnectedGraph N G) := by
  have hN : 1 ≤ N := by omega
  have hne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  intro heff
  obtain ⟨_, g₀, hrest⟩ :=
    (@isEfficient_bdRisTradeoffObj_iff (Fin N) _ _ hne PT hPT (forestConnectedGraph N G)).mp heff
  exact forestConnectedGraph_not_extremal_components hG1 hGN hdvd ⟨g₀, hrest⟩

/-- When `N = 2 * G`, `groupConnectedGraph (2 * G) G` and `forestConnectedGraph (2 * G) G`
coincide. -/
theorem groupConnectedGraph_eq_forestConnectedGraph_two (G : ℕ) :
    groupConnectedGraph (2 * G) G = forestConnectedGraph (2 * G) G := by
  rcases Nat.eq_zero_or_pos G with rfl | hG
  · ext ⟨_, hk⟩
    omega
  · have hdiv : 2 * G / G = 2 := Nat.mul_div_left 2 hG
    ext u v
    rw [groupConnectedGraph_adj, forestConnectedGraph_adj, hdiv, and_comm]
    refine and_congr_right fun hq ↦ ?_
    have hu_mod : u.val % 2 < 2 := Nat.mod_lt u.val two_pos
    have hv_mod : v.val % 2 < 2 := Nat.mod_lt v.val two_pos
    have hu_rec : 2 * (u.val / 2) + u.val % 2 = u.val := Nat.div_add_mod u.val 2
    have hv_rec : 2 * (v.val / 2) + v.val % 2 = v.val := Nat.div_add_mod v.val 2
    constructor
    · intro hne
      have hval_ne : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
      omega
    · intro hmod heq
      subst heq
      omega

/-- For `2 * G < N` with `1 ≤ G` and `G ∣ N`, `groupConnectedGraph N G` achieves the exact same
expected power as `forestConnectedGraph N G` with strictly higher circuit complexity
(`2N - G < N(N/G + 1)/2`), and is therefore strictly dominated and not Pareto-efficient. -/
theorem not_isEfficient_groupConnectedGraph (PT : ℝ) {N G : ℕ} (hG : 1 ≤ G) (h2GN : 2 * G < N)
    (hdvd : G ∣ N) :
    ¬ Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) (groupConnectedGraph N G) := by
  classical
  have hN : 1 ≤ N := by omega
  let m := N / G
  have hmul : G * m = N := Nat.mul_div_cancel' hdvd
  have hm_ge3 : 3 ≤ m := by
    by_contra hm2
    have hle2 : G * m ≤ G * 2 := Nat.mul_le_mul_left G (by omega)
    rw [hmul] at hle2
    omega
  have hcplx_forest := circuitComplexity_forestConnectedGraph hG hN hdvd
  have hcplx_group := circuitComplexity_groupConnectedGraph hG hN hdvd
  have hcplx_lt : circuitComplexity (forestConnectedGraph N G) <
      circuitComplexity (groupConnectedGraph N G) := by
    rw [hcplx_forest, hcplx_group]
    have hquad : 2 * (2 * N - G) + 1 < N * (m + 1) := by
      have hm_sub : 2 ≤ (m - 1) * (m - 2) := by
        obtain ⟨k, hk⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        rw [hk, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
        nlinarith
      have hG_mul : 2 ≤ G * ((m - 1) * (m - 2)) := by
        simpa using Nat.mul_le_mul hG hm_sub
      have hid : N * (m + 1) = 2 * (2 * N - G) + G * ((m - 1) * (m - 2)) := by
        have hG_le : G ≤ 2 * N := by omega
        zify [hG_le, (by omega : 1 ≤ m), (by omega : 2 ≤ m)]
        have hmul_z : (G : ℤ) * (m : ℤ) = (N : ℤ) := by exact_mod_cast hmul
        calc
          (N : ℤ) * ((m : ℤ) + 1) = ((G : ℤ) * (m : ℤ)) * ((m : ℤ) + 1) := by rw [hmul_z]
          _ = 2 * (2 * ((G : ℤ) * (m : ℤ)) - (G : ℤ)) +
                (G : ℤ) * (((m : ℤ) - 1) * ((m : ℤ) - 2)) := by ring
          _ = 2 * (2 * (N : ℤ) - (G : ℤ)) +
                (G : ℤ) * (((m : ℤ) - 1) * ((m : ℤ) - 2)) := by rw [hmul_z]
      exact (Nat.lt_succ_self (2 * (2 * N - G) + 1)).trans_le
        ((Nat.add_le_add_left hG_mul (2 * (2 * N - G))).trans_eq hid.symm)
    exact (by omega : ∀ a b : ℕ, 2 * a + 1 < b → a < b / 2) (2 * N - G) (N * (m + 1)) hquad
  have hexp_eq : expectedMaxReceivedPower PT (forestConnectedGraph N G) =
      expectedMaxReceivedPower PT (groupConnectedGraph N G) :=
    expectedMaxReceivedPower_of_reachable_eq PT
      (forestConnectedGraph_reachable_eq_groupConnectedGraph hG hN hdvd)
  intro heff
  exact heff.not_lt (Set.mem_univ _)
    (bdRisTradeoffObj_lt_of_le_of_lt hcplx_lt.le hexp_eq.ge (Or.inl hcplx_lt))

/-- For `3 ≤ |V|` and `0 < PT`, the fully-connected RIS `⊤` achieves `PT * |V|^2` with circuit
complexity `|V|(|V| + 1)/2 > 2|V| - 1` and is strictly dominated by any tree `T`. -/
theorem expectedMaxReceivedPower_top_eq_paretoFrontierPower {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (PT : ℝ) :
    expectedMaxReceivedPower PT (⊤ : SimpleGraph V) =
      paretoFrontierPower PT (Fintype.card V) (2 * Fintype.card V - 1) := by
  have hN : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [expectedMaxReceivedPower_def]
  have hfun : (fun h : (V → ℂ) × (V → ℂ) ↦ maxReceivedPower PT (⊤ : SimpleGraph V) h.1 h.2) =
      fun h ↦ PT * (∑ v : V, ‖h.1 v‖ ^ 2) * (∑ v : V, ‖h.2 v‖ ^ 2) := by
    funext h
    exact maxReceivedPower_top PT h.1 h.2
  rw [hfun]
  have hfun2 : (fun h : (V → ℂ) × (V → ℂ) ↦
      PT * (∑ v : V, ‖h.1 v‖ ^ 2) * (∑ v : V, ‖h.2 v‖ ^ 2)) =
      fun h ↦ PT * (blockNorm Finset.univ h.1 * blockNorm Finset.univ h.2) ^ 2 := by
    funext h
    rw [blockNorm_def, blockNorm_def, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_assoc]
  rw [hfun2, MeasureTheory.integral_const_mul, integral_blockNorm_univ_mul_sq,
    paretoFrontierPower_two_mul_sub_one PT hN]

theorem not_isEfficient_top {V : Type*} [Fintype V] [DecidableEq V] (PT : ℝ)
    (hN : 3 ≤ Fintype.card V) :
    ¬ Multiobjective.IsEfficient Set.univ (bdRisTradeoffObj PT) (⊤ : SimpleGraph V) := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let N := Fintype.card V
  obtain ⟨H, instH, _, _, hH_cplx, _, hH_exp⟩ :=
    exists_isAcyclic_of_partition (V := V) (fun _ : Fin 1 ↦ N) (fun _ ↦ by omega) (by simp [N])
  have hcplx_H : circuitComplexity H = 2 * N - 1 := by rw [hH_cplx]
  have hcplx_top : circuitComplexity (⊤ : SimpleGraph V) = N * (N + 1) / 2 :=
    circuitComplexity_top
  have hcplx_lt : circuitComplexity H < circuitComplexity (⊤ : SimpleGraph V) := by
    rw [hcplx_H, hcplx_top]
    have hquad : 2 * (2 * N - 1) + 1 < N * (N + 1) := by
      obtain ⟨k, hk⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
      rw [hk, show 2 * (k + 3) - 1 = 2 * k + 5 by omega]
      nlinarith
    omega
  have hexp_H : expectedMaxReceivedPower PT H = PT * (N : ℝ) ^ 2 := by
    rw [hH_exp PT, exactComponentPower_def]
    simp [gammaRatioSq_def]
  have hexp_top : expectedMaxReceivedPower PT (⊤ : SimpleGraph V) = PT * (N : ℝ) ^ 2 := by
    rw [@expectedMaxReceivedPower_top_eq_paretoFrontierPower V _ _ hne PT,
      paretoFrontierPower_two_mul_sub_one PT (by omega)]
  intro heff
  exact heff.not_lt (Set.mem_univ _)
    (bdRisTradeoffObj_lt_of_le_of_lt hcplx_lt.le (by rw [hexp_H, hexp_top]) (Or.inl hcplx_lt))

end BenchmarkArchitectures

end Papers.arxiv_2305_19773
