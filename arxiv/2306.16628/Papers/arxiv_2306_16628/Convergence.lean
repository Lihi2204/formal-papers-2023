module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Chen, Yongyuan Yu, "Convergence Analysis
   and Strategy Control of Evolutionary Games with Imitation Rule on Toroidal Grid: A Full
   Version", arXiv:2306.16628v1, https://arxiv.org/abs/2306.16628v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_16628/README.md.
-/

public import Papers.arxiv_2306_16628.ReductionGadgets
public import Papers.arxiv_2306_16628.StagHunt

import Mathlib.Tactic.Linarith

/-!
# Convergence of Evolutionary Prisoner's Dilemma, Snowdrift Games, and Defection Control

This module formalizes the two-player symmetric payoff function and its four-neighbor grid-sum
identity, the main almost-sure finite-time convergence theorems for evolutionary Prisoner's
Dilemma (Theorem 1) and evolutionary Snowdrift, Hawk-Dove, and Chicken games (Theorem 2 and
Remark 3), consensus characterization and almost-sure convergence to total cooperation or
defection under disjoint mixed-edge payoffs (Corollary 1), and constant-node defection control on
the toroidal grid (Proposition 1: singleton MACC solution, arbitrary nonempty control set under
strong defection, and a $4 \times 4$ counterexample to the literal multi-node statement).

## Main declarations

* `Papers.arxiv_2306_16628.twoPlayerPayoff`,
  `Papers.arxiv_2306_16628.payoff_eq_sum_neighborFinset`: two-player payoff table and grid sum.
* `Papers.arxiv_2306_16628.prisonersDilemma_isConvergentPayoff`,
  `Papers.arxiv_2306_16628.snowdrift_isConvergentPayoff`,
  `Papers.arxiv_2306_16628.convergent_ae_converges`,
  `Papers.arxiv_2306_16628.convergent_dirac_ae_converges`,
  `Papers.arxiv_2306_16628.prisonersDilemma_ae_converges`,
  `Papers.arxiv_2306_16628.prisonersDilemma_dirac_ae_converges`,
  `Papers.arxiv_2306_16628.snowdrift_ae_converges`,
  `Papers.arxiv_2306_16628.snowdrift_dirac_ae_converges`,
  `Papers.arxiv_2306_16628.snowdriftGameMatrix_ae_converges`,
  `Papers.arxiv_2306_16628.hawkDoveGameMatrix_ae_converges`,
  `Papers.arxiv_2306_16628.chickenGameMatrix_ae_converges`: Theorems 1–2 and Remark 3 corollaries.
* `Papers.arxiv_2306_16628.isEquilibriumEdgeConfig_iff_allC_or_allD`,
  `Papers.arxiv_2306_16628.convergent_disjoint_ae_converges_allC_or_allD`,
  `Papers.arxiv_2306_16628.corollary1_ae_converges_allC_or_allD`,
  `Papers.arxiv_2306_16628.corollary1_ae_reach_allC_or_allD`,
  `Papers.arxiv_2306_16628.corollary1_dirac_ae_converges_allC_or_allD`: Corollary 1.
* `Papers.arxiv_2306_16628.singleton_defectControl_ae_converges_allD`,
  `Papers.arxiv_2306_16628.singleton_defectControl_ae_reach_allD`,
  `Papers.arxiv_2306_16628.singleton_defectControl_dirac_ae_converges_allD`,
  `Papers.arxiv_2306_16628.finiteTimeReachable_allD_of_nonempty_fixed_strong`,
  `Papers.arxiv_2306_16628.nonempty_defectControl_ae_converges_allD_of_strong`,
  `Papers.arxiv_2306_16628.nonempty_defectControl_dirac_ae_converges_allD_of_strong`,
  `Papers.arxiv_2306_16628.prop1CounterexampleMatrix`,
  `Papers.arxiv_2306_16628.prop1CounterexampleFixedSet`,
  `Papers.arxiv_2306_16628.prop1CounterexampleConfig`,
  `Papers.arxiv_2306_16628.isKernelInvariant_prop1CounterexampleConfig`,
  `Papers.arxiv_2306_16628.prop1Counterexample_ae_always_eq_init`,
  `Papers.arxiv_2306_16628.not_prop1Counterexample_ae_reach_allD`: Proposition 1 repairs and
  $4 \times 4$ multi-node counterexample.

## Source correspondence

* `main.tex` (`arXiv:2306.16628v1`): Section II.A (`\label{Tab_0}`, `main.tex:395-429`); Section
  III, Theorem 1 (`\label{Main_result}`,
  `main.tex:483-489`), Theorem 2 (`\label{Main_result2}`, `main.tex:503-509`), Remark 3
  (`\label{Tab_a0}`, `main.tex:513-561`), and Corollary 1 (`\label{cor_1}`, `main.tex:566-583`);
  Section IV, Proposition 1 (`\label{Main_result_2}`, `main.tex:1142-1157`) & Remark 5.

## Formalization Notes

* Section IV, Proposition 1 (`\label{Main_result_2}`, `main.tex:1142-1147`, `arXiv:2306.16628v1`):
  when $|\mathcal{N}_D| \ge 2$ and $3 p_1 + p_2 > 2 p_3 + 2 p_4$, a $2 \times 2$ block of fixed
  defectors surrounded by cooperators on $\mathcal{G}_{4,4}$ remains invariant at all times
  (`not_prop1Counterexample_ae_reach_allD`). Proposition 1 holds verbatim for every singleton set
  $\mathcal{N}_D = \{w_0\}$ (`singleton_defectControl_ae_converges_allD`, giving the Remark 5 MACC
  solution) and for arbitrary nonempty $\mathcal{N}_D$ under $3 p_1 + p_2 < p_3 + 3 p_4$
  (`nonempty_defectControl_ae_converges_allD_of_strong`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_16628

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal SimpleGraph

/-! ### 1. Two-Player Symmetric Payoff Table and Neighbor-Sum Representation -/

section TwoPlayerPayoff

/-- Two-player symmetric payoff earned by strategy `s₁` against `s₂`. -/
def twoPlayerPayoff (pm : PayoffMatrix) : Strategy → Strategy → ℝ
  | Strategy.C, Strategy.C => pm.p1
  | Strategy.C, Strategy.D => pm.p2
  | Strategy.D, Strategy.C => pm.p3
  | Strategy.D, Strategy.D => pm.p4

/-- Definitional unfolding of `twoPlayerPayoff`. -/
theorem twoPlayerPayoff_def (pm : PayoffMatrix) (s₁ s₂ : Strategy) :
    twoPlayerPayoff pm s₁ s₂ = match s₁, s₂ with
      | Strategy.C, Strategy.C => pm.p1 | Strategy.C, Strategy.D => pm.p2
      | Strategy.D, Strategy.C => pm.p3 | Strategy.D, Strategy.D => pm.p4 := by
  cases s₁ <;> cases s₂ <;> rfl

/-- Evaluation of `twoPlayerPayoff` on `(C, C)`. -/
@[simp, grind =] theorem twoPlayerPayoff_CC (pm : PayoffMatrix) :
    twoPlayerPayoff pm Strategy.C Strategy.C = pm.p1 := by rfl
/-- Evaluation of `twoPlayerPayoff` on `(C, D)`. -/
@[simp, grind =] theorem twoPlayerPayoff_CD (pm : PayoffMatrix) :
    twoPlayerPayoff pm Strategy.C Strategy.D = pm.p2 := by rfl
/-- Evaluation of `twoPlayerPayoff` on `(D, C)`. -/
@[simp, grind =] theorem twoPlayerPayoff_DC (pm : PayoffMatrix) :
    twoPlayerPayoff pm Strategy.D Strategy.C = pm.p3 := by rfl
/-- Evaluation of `twoPlayerPayoff` on `(D, D)`. -/
@[simp, grind =] theorem twoPlayerPayoff_DD (pm : PayoffMatrix) :
    twoPlayerPayoff pm Strategy.D Strategy.D = pm.p4 := by rfl

/-- For $N, M \ge 3$, `payoff pm S u` equals the sum of
`twoPlayerPayoff pm (S u) (S v)` over the four toroidal-grid neighbors `v` of `u`. -/
theorem payoff_eq_sum_neighborFinset (pm : PayoffMatrix) {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (S : StrategyConfig N M) (u : Fin N × Fin M) :
    payoff pm S u = ∑ v ∈ (SimpleGraph.toroidalGridGraph N M).neighborFinset u,
      twoPlayerPayoff pm (S u) (S v) := by
  set nbrs := (SimpleGraph.toroidalGridGraph N M).neighborFinset u
  have hdeg : nbrs.card = 4 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact SimpleGraph.toroidalGridGraph_degree hN hM u
  have hk_le : coopNeighborCount S u ≤ 4 := coopNeighborCount_le_four hN hM S u
  have hcardC : (nbrs.filter fun v ↦ S v = Strategy.C).card = coopNeighborCount S u := by
    rw [coopNeighborCount_def]
  have hcardD : (nbrs.filter fun v ↦ ¬ S v = Strategy.C).card = 4 - coopNeighborCount S u := by
    have := Finset.card_filter_add_card_filter_not (s := nbrs) (fun v ↦ S v = Strategy.C); omega
  rw [← Finset.sum_filter_add_sum_filter_not nbrs (fun v ↦ S v = Strategy.C)]
  have hsumC : ∑ v ∈ nbrs.filter (fun v ↦ S v = Strategy.C), twoPlayerPayoff pm (S u) (S v) =
      (coopNeighborCount S u : ℝ) * twoPlayerPayoff pm (S u) Strategy.C := by
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
      Finset.sum_const, hcardC, nsmul_eq_mul]
  have hsumD : ∑ v ∈ nbrs.filter (fun v ↦ ¬ S v = Strategy.C), twoPlayerPayoff pm (S u) (S v) =
      (4 - (coopNeighborCount S u : ℝ)) * twoPlayerPayoff pm (S u) Strategy.D := by
    rw [Finset.sum_congr rfl fun v hv ↦ by
      cases hsv : S v <;> [exact False.elim ((Finset.mem_filter.mp hv).2 hsv); rfl],
      Finset.sum_const, hcardD, nsmul_eq_mul, Nat.cast_sub hk_le, Nat.cast_ofNat]
  rw [hsumC, hsumD]; cases hSu : S u <;>
    [rw [payoff_coop pm S u hSu, twoPlayerPayoff_CC, twoPlayerPayoff_CD];
     rw [payoff_defect pm S u hSu, twoPlayerPayoff_DC, twoPlayerPayoff_DD]]

end TwoPlayerPayoff

/-! ### 2. Convergence of Prisoner's Dilemma (Theorem 1) and Snowdrift Games (Theorem 2) -/

section MainConvergence

private lemma hasLaw_id_fixedSegTrajMeasure {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (F : Finset (Fin N × Fin M)) (μ₀ : Measure (StrategyConfig N M)) :
    ProbabilityTheory.HasLaw (fun (ω : ℕ → StrategyConfig N M) n ↦ ω n)
      (fixedSegTrajMeasure rule hN hM F μ₀) (fixedSegTrajMeasure rule hN hM F μ₀) :=
  ⟨measurable_id.aemeasurable, Measure.map_id⟩

/-- Prisoner's Dilemma payoff ordering $p_3 > p_1 > p_4 > p_2$ implies `IsConvergentPayoff`. -/
theorem prisonersDilemma_isConvergentPayoff {pm : PayoffMatrix}
    (hPD : pm.p3 > pm.p1 ∧ pm.p1 > pm.p4 ∧ pm.p4 > pm.p2) : IsConvergentPayoff pm := by
  rw [isConvergentPayoff_iff]; exact ⟨by linarith, by linarith, hPD.1, by linarith, by linarith⟩

/-- Snowdrift payoff conditions $p_3 > p_1 > p_2 > p_4$, $p_1 + p_2 < p_3 + p_4$, and
$4 p_2 < p_3 + 3 p_4$ imply `IsConvergentPayoff`. -/
theorem snowdrift_isConvergentPayoff {pm : PayoffMatrix}
    (hSD : pm.p3 > pm.p1 ∧ pm.p1 > pm.p2 ∧ pm.p2 > pm.p4)
    (hsum : pm.p1 + pm.p2 < pm.p3 + pm.p4) (hfour : 4 * pm.p2 < pm.p3 + 3 * pm.p4) :
    IsConvergentPayoff pm := by
  rw [isConvergentPayoff_iff]; exact ⟨hSD.2.1, by linarith, hSD.1, hsum, hfour⟩

/-- Unified almost-sure finite-time convergence theorem for SEG under `IsConvergentPayoff`. -/
theorem convergent_ae_converges {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff rule.payoff)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀] {P : Measure Ω}
    {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (segTrajMeasure rule hN hM μ₀) P) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, (∀ t ≥ T, S t ω = S T ω) ∧
      ∀ u v, (SimpleGraph.toroidalGridGraph N M).Adj u v →
        S T ω u ≠ S T ω v → payoff rule.payoff (S T ω) u = payoff rule.payoff (S T ω) v := by
  have hinv : ProbabilityTheory.Kernel.IsKernelInvariant
      (fixedSegKernel rule hN hM ∅) Set.univ := by
    rw [ProbabilityTheory.Kernel.isKernelInvariant_iff]; intro _ _ _; simp
  have hreach := finiteTimeReachable_equilibrium_of_convergent rule.payoff hN hM hpm
  rw [segTrajMeasure_def] at hS
  filter_upwards [hasLaw_ae_converge_of_finiteTimeReachable_equilibrium
    rule hN hM ∅ hS hinv hreach (by simp)] with ω ⟨T, hstab, heq⟩
  exact ⟨T, hstab, isEquilibriumEdgeConfig_iff.mp heq⟩

/-- Dirac initial-state specialization of `convergent_ae_converges` for any `s₀`. -/
theorem convergent_dirac_ae_converges {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff rule.payoff) (s₀ : StrategyConfig N M) :
    ∀ᵐ ω ∂(segTrajMeasure rule hN hM (Measure.dirac s₀)),
      ∃ T : ℕ, (∀ t ≥ T, ω t = ω T) ∧ ∀ u v, (SimpleGraph.toroidalGridGraph N M).Adj u v →
        ω T u ≠ ω T v → payoff rule.payoff (ω T) u = payoff rule.payoff (ω T) v := by
  rw [segTrajMeasure_def]; exact convergent_ae_converges rule hN hM hpm
    (by rw [segTrajMeasure_def]; exact hasLaw_id_fixedSegTrajMeasure rule hN hM ∅ _)

/-- **Theorem 1**: Almost-sure finite-time convergence of the evolutionary
Prisoner's Dilemma ($p_3 > p_1 > p_4 > p_2$) on $\mathcal{G}_{N,M}$ ($N, M \ge 3$). -/
theorem prisonersDilemma_ae_converges {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hPD : rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
      rule.payoff.p4 > rule.payoff.p2)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀] {P : Measure Ω}
    {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (segTrajMeasure rule hN hM μ₀) P) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, (∀ t ≥ T, S t ω = S T ω) ∧
      ∀ u v, (SimpleGraph.toroidalGridGraph N M).Adj u v →
        S T ω u ≠ S T ω v → payoff rule.payoff (S T ω) u = payoff rule.payoff (S T ω) v :=
  convergent_ae_converges rule hN hM (prisonersDilemma_isConvergentPayoff hPD) hS

/-- **Theorem 1** (Dirac initial configuration `s₀`): almost-sure finite-time convergence of the
evolutionary Prisoner's Dilemma on `segTrajMeasure rule hN hM (Measure.dirac s₀)`. -/
theorem prisonersDilemma_dirac_ae_converges {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hPD : rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
      rule.payoff.p4 > rule.payoff.p2) (s₀ : StrategyConfig N M) :
    ∀ᵐ ω ∂(segTrajMeasure rule hN hM (Measure.dirac s₀)),
      ∃ T : ℕ, (∀ t ≥ T, ω t = ω T) ∧ ∀ u v, (SimpleGraph.toroidalGridGraph N M).Adj u v →
        ω T u ≠ ω T v → payoff rule.payoff (ω T) u = payoff rule.payoff (ω T) v :=
  convergent_dirac_ae_converges rule hN hM (prisonersDilemma_isConvergentPayoff hPD) s₀

/-- **Theorem 2**: Almost-sure finite-time convergence of the evolutionary
Snowdrift game ($p_3 > p_1 > p_2 > p_4$, $p_1 + p_2 < p_3 + p_4$, $4 p_2 < p_3 + 3 p_4$). -/
theorem snowdrift_ae_converges {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hSD : rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p2 ∧
      rule.payoff.p2 > rule.payoff.p4)
    (hsum : rule.payoff.p1 + rule.payoff.p2 < rule.payoff.p3 + rule.payoff.p4)
    (hfour : 4 * rule.payoff.p2 < rule.payoff.p3 + 3 * rule.payoff.p4)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀] {P : Measure Ω}
    {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (segTrajMeasure rule hN hM μ₀) P) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, (∀ t ≥ T, S t ω = S T ω) ∧
      ∀ u v, (SimpleGraph.toroidalGridGraph N M).Adj u v →
        S T ω u ≠ S T ω v → payoff rule.payoff (S T ω) u = payoff rule.payoff (S T ω) v :=
  convergent_ae_converges rule hN hM (snowdrift_isConvergentPayoff hSD hsum hfour) hS

/-- **Theorem 2** (Dirac initial configuration `s₀`): almost-sure finite-time convergence of the
evolutionary Snowdrift game on `segTrajMeasure rule hN hM (Measure.dirac s₀)`. -/
theorem snowdrift_dirac_ae_converges {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hSD : rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p2 ∧
      rule.payoff.p2 > rule.payoff.p4)
    (hsum : rule.payoff.p1 + rule.payoff.p2 < rule.payoff.p3 + rule.payoff.p4)
    (hfour : 4 * rule.payoff.p2 < rule.payoff.p3 + 3 * rule.payoff.p4) (s₀ : StrategyConfig N M) :
    ∀ᵐ ω ∂(segTrajMeasure rule hN hM (Measure.dirac s₀)),
      ∃ T : ℕ, (∀ t ≥ T, ω t = ω T) ∧ ∀ u v, (SimpleGraph.toroidalGridGraph N M).Adj u v →
        ω T u ≠ ω T v → payoff rule.payoff (ω T) u = payoff rule.payoff (ω T) v :=
  convergent_dirac_ae_converges rule hN hM (snowdrift_isConvergentPayoff hSD hsum hfour) s₀

/-- **Remark 3**: convergence for `snowdriftGameMatrix b c` ($0 < c < b < 4c/3$).
-/
theorem snowdriftGameMatrix_ae_converges {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M) {b c : ℝ} (hc : 0 < c) (hcb : c < b)
    (hbc : b < 4 * c / 3) (hpay : rule.payoff = snowdriftGameMatrix b c)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀] {P : Measure Ω}
    {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (segTrajMeasure rule hN hM μ₀) P) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, (∀ t ≥ T, S t ω = S T ω) ∧
      ∀ u v, (SimpleGraph.toroidalGridGraph N M).Adj u v →
        S T ω u ≠ S T ω v → payoff rule.payoff (S T ω) u = payoff rule.payoff (S T ω) v := by
  have hconv := snowdriftGameMatrix_satisfies_convergence hc hcb hbc
  rw [← hpay] at hconv; exact snowdrift_ae_converges rule hN hM hconv.1 hconv.2.1 hconv.2.2 hS

/-- **Remark 3**: convergence for `hawkDoveGameMatrix b c` ($0 < b < c < 5b/3$).
-/
theorem hawkDoveGameMatrix_ae_converges {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M) {b c : ℝ} (hb : 0 < b) (hbc : b < c)
    (hcb : c < 5 * b / 3) (hpay : rule.payoff = hawkDoveGameMatrix b c)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀] {P : Measure Ω}
    {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (segTrajMeasure rule hN hM μ₀) P) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, (∀ t ≥ T, S t ω = S T ω) ∧
      ∀ u v, (SimpleGraph.toroidalGridGraph N M).Adj u v →
        S T ω u ≠ S T ω v → payoff rule.payoff (S T ω) u = payoff rule.payoff (S T ω) v := by
  have hconv := hawkDoveGameMatrix_satisfies_convergence hb hbc hcb
  rw [← hpay] at hconv; exact snowdrift_ae_converges rule hN hM hconv.1 hconv.2.1 hconv.2.2 hS

/-- **Remark 3**: convergence for `chickenGameMatrix b c` ($b, c > 0$, $b > 3c$).
-/
theorem chickenGameMatrix_ae_converges {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hbc : b > 3 * c) (hpay : rule.payoff = chickenGameMatrix b c)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀] {P : Measure Ω}
    {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (segTrajMeasure rule hN hM μ₀) P) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, (∀ t ≥ T, S t ω = S T ω) ∧
      ∀ u v, (SimpleGraph.toroidalGridGraph N M).Adj u v →
        S T ω u ≠ S T ω v → payoff rule.payoff (S T ω) u = payoff rule.payoff (S T ω) v := by
  have hconv := chickenGameMatrix_satisfies_convergence hb hc hbc
  rw [← hpay] at hconv; exact snowdrift_ae_converges rule hN hM hconv.1 hconv.2.1 hconv.2.2 hS

end MainConvergence

/-! ### 3. Corollary 1: Convergence to Total Cooperation or Defection -/

section ConsensusCorollary

private lemma exists_mixed_edge_of_exists_C_D {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (S : StrategyConfig N M) {xC xD : Fin N × Fin M}
    (hxC : S xC = Strategy.C) (hxD : S xD = Strategy.D) :
    ∃ u v, (SimpleGraph.toroidalGridGraph N M).Adj u v ∧
      S u = Strategy.C ∧ S v = Strategy.D := by
  obtain ⟨p⟩ := SimpleGraph.connected_toroidalGridGraph hN hM xC xD
  have hex_edge : ∀ {x y : Fin N × Fin M}, (SimpleGraph.toroidalGridGraph N M).Walk x y →
      S x ≠ S y → ∃ a b, (SimpleGraph.toroidalGridGraph N M).Adj a b ∧ S a ≠ S b := by
    intro x y q; induction q with
    | nil => intro h; exact False.elim (h rfl)
    | @cons a b c hab _ ih =>
      intro hne_ac; by_cases hsb : S a = S b <;> [exact ih (hsb ▸ hne_ac); exact ⟨a, b, hab, hsb⟩]
  obtain ⟨a, b, hab, hne_ab⟩ := hex_edge p (by rw [hxC, hxD]; exact Strategy.noConfusion)
  cases ha : S a <;> cases hb : S b <;> first
    | exact False.elim (hne_ab (ha.trans hb.symm))
    | exact ⟨a, b, hab, ha, hb⟩ | exact ⟨b, a, hab.symm, hb, ha⟩

private lemma isConvergentPayoff_of_pd_or_sd {pm : PayoffMatrix}
    (hpay : (pm.p3 > pm.p1 ∧ pm.p1 > pm.p4 ∧ pm.p4 > pm.p2) ∨
      ((pm.p3 > pm.p1 ∧ pm.p1 > pm.p2 ∧ pm.p2 > pm.p4) ∧
        pm.p1 + pm.p2 < pm.p3 + pm.p4 ∧ 4 * pm.p2 < pm.p3 + 3 * pm.p4)) :
    IsConvergentPayoff pm :=
  hpay.elim prisonersDilemma_isConvergentPayoff fun ⟨hSD, hs, hf⟩ ↦
    snowdrift_isConvergentPayoff hSD hs hf

/-- Under `IsConvergentPayoff` and `DisjointEdgePayoffs` ($N, M \ge 3$), the only equilibrium edge
configurations are `allC N M` and `allD N M`. -/
theorem isEquilibriumEdgeConfig_iff_allC_or_allD {pm : PayoffMatrix} {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm) (hdisj : DisjointEdgePayoffs pm)
    (S : StrategyConfig N M) :
    IsEquilibriumEdgeConfig pm S ↔ S = allC N M ∨ S = allD N M := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hnot; push Not at hnot; obtain ⟨hneC, hneD⟩ := hnot
    have hexD : ∃ xD, S xD = Strategy.D := by
      by_contra hnoD; push Not at hnoD; apply hneC; funext x
      cases hx : S x <;> [simp [allC_apply]; exact False.elim (hnoD x hx)]
    have hexC : ∃ xC, S xC = Strategy.C := by
      by_contra hnoC; push Not at hnoC; apply hneD; funext x
      cases hx : S x <;> [exact False.elim (hnoC x hx); simp [allD_apply]]
    obtain ⟨xD, hxD⟩ := hexD; obtain ⟨xC, hxC⟩ := hexC
    obtain ⟨u, v, huv, huC, hvD⟩ :=
      exists_mixed_edge_of_exists_C_D (by omega) (by omega) S hxC hxD
    have hpay : payoff pm S u = payoff pm S v :=
      isEquilibriumEdgeConfig_iff.mp heq u v huv (by rw [huC, hvD]; exact Strategy.noConfusion)
    have hkv_lo := one_le_coopNeighborCount_of_adj_coop S huv huC
    have hku_hi := coopNeighborCount_le_three_of_adj_defect hN hM S huv hvD
    have hku_lo : 1 ≤ coopNeighborCount S u := by
      by_contra hku0; exact (coop_zero_lt_defect_ge_one hpm huC (by omega) hvD hkv_lo).ne hpay
    have hkv_hi := defect_coopCount_le_two_of_mixed_le hpm huC hku_hi hvD hpay.symm.le
    exact mixed_edge_payoff_ne_of_disjoint hdisj huC hku_lo hku_hi hvD hkv_lo hkv_hi hpay
  · rintro (rfl | rfl) <;> [exact isEquilibriumEdgeConfig_allC pm N M;
      exact isEquilibriumEdgeConfig_allD pm N M]

/-- Under `IsConvergentPayoff` and `DisjointEdgePayoffs`, almost every SEG trajectory stabilizes in
finite time at `allC N M` or `allD N M`. -/
theorem convergent_disjoint_ae_converges_allC_or_allD {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpm : IsConvergentPayoff rule.payoff) (hdisj : DisjointEdgePayoffs rule.payoff)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀] {P : Measure Ω}
    {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (segTrajMeasure rule hN hM μ₀) P) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, (∀ t ≥ T, S t ω = S T ω) ∧ (S T ω = allC N M ∨ S T ω = allD N M) := by
  filter_upwards [convergent_ae_converges rule hN hM hpm hS] with ω ⟨T, hstab, heq⟩
  exact ⟨T, hstab, (isEquilibriumEdgeConfig_iff_allC_or_allD hN hM hpm hdisj (S T ω)).mp
    (isEquilibriumEdgeConfig_iff.mpr heq)⟩

/-- **Corollary 1** (`\label{cor_1}`, stabilization form): Under Theorem 1 or Theorem 2 payoff
conditions and `DisjointEdgePayoffs`, almost every SEG trajectory stabilizes at `allC` or `allD`. -/
theorem corollary1_ae_converges_allC_or_allD {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpay : (rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
        rule.payoff.p4 > rule.payoff.p2) ∨
      ((rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p2 ∧
          rule.payoff.p2 > rule.payoff.p4) ∧
        rule.payoff.p1 + rule.payoff.p2 < rule.payoff.p3 + rule.payoff.p4 ∧
        4 * rule.payoff.p2 < rule.payoff.p3 + 3 * rule.payoff.p4))
    (hdisj : DisjointEdgePayoffs rule.payoff)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀] {P : Measure Ω}
    {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (segTrajMeasure rule hN hM μ₀) P) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, (∀ t ≥ T, S t ω = S T ω) ∧ (S T ω = allC N M ∨ S T ω = allD N M) :=
  convergent_disjoint_ae_converges_allC_or_allD rule hN hM
    (isConvergentPayoff_of_pd_or_sd hpay) hdisj hS

/-- **Corollary 1** (`\label{cor_1}`, hitting form): Under the Corollary 1 hypotheses, almost every
SEG trajectory reaches `{allC N M, allD N M}` in finite time. -/
theorem corollary1_ae_reach_allC_or_allD {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpay : (rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
        rule.payoff.p4 > rule.payoff.p2) ∨
      ((rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p2 ∧
          rule.payoff.p2 > rule.payoff.p4) ∧
        rule.payoff.p1 + rule.payoff.p2 < rule.payoff.p3 + rule.payoff.p4 ∧
        4 * rule.payoff.p2 < rule.payoff.p3 + 3 * rule.payoff.p4))
    (hdisj : DisjointEdgePayoffs rule.payoff)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀] {P : Measure Ω}
    {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (segTrajMeasure rule hN hM μ₀) P) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, S T ω ∈ ({allC N M, allD N M} : Set (StrategyConfig N M)) := by
  filter_upwards [corollary1_ae_converges_allC_or_allD rule hN hM hpay hdisj hS]
    with ω ⟨T, _, hmem⟩
  exact ⟨T, by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem⟩

/-- **Corollary 1** (Dirac initial configuration `s₀`): almost-sure finite-time convergence to
`allC N M` or `allD N M` on `segTrajMeasure rule hN hM (Measure.dirac s₀)`. -/
theorem corollary1_dirac_ae_converges_allC_or_allD {N M : ℕ} (rule : ImitationRule N M)
    (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpay : (rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
        rule.payoff.p4 > rule.payoff.p2) ∨
      ((rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p2 ∧
          rule.payoff.p2 > rule.payoff.p4) ∧
        rule.payoff.p1 + rule.payoff.p2 < rule.payoff.p3 + rule.payoff.p4 ∧
        4 * rule.payoff.p2 < rule.payoff.p3 + 3 * rule.payoff.p4))
    (hdisj : DisjointEdgePayoffs rule.payoff) (s₀ : StrategyConfig N M) :
    ∀ᵐ ω ∂(segTrajMeasure rule hN hM (Measure.dirac s₀)),
      ∃ T : ℕ, (∀ t ≥ T, ω t = ω T) ∧ (ω T = allC N M ∨ ω T = allD N M) := by
  rw [segTrajMeasure_def]; exact corollary1_ae_converges_allC_or_allD rule hN hM hpay hdisj
    (by rw [segTrajMeasure_def]; exact hasLaw_id_fixedSegTrajMeasure rule hN hM ∅ _)

end ConsensusCorollary

/-! ### 4. Proposition 1: Control to Total Defection and $4 \times 4$ Multi-Node Counterexample -/

section DefectionControl

/-- **Proposition 1 (Singleton Constant-Defection Node / Remark 5 MACC Solution)**: Under the
Corollary 1 payoff conditions, fixing a single constant
defection node `w₀` (`F = {w₀}`) drives the `{w₀}`-SEG to `allD N M` in finite time
almost surely. -/
theorem singleton_defectControl_ae_converges_allD {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpay : (rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
        rule.payoff.p4 > rule.payoff.p2) ∨
      ((rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p2 ∧
          rule.payoff.p2 > rule.payoff.p4) ∧
        rule.payoff.p1 + rule.payoff.p2 < rule.payoff.p3 + rule.payoff.p4 ∧
        4 * rule.payoff.p2 < rule.payoff.p3 + 3 * rule.payoff.p4))
    (hdisj : DisjointEdgePayoffs rule.payoff) (w₀ : Fin N × Fin M)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀] {P : Measure Ω}
    {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (fixedSegTrajMeasure rule hN hM {w₀} μ₀) P)
    (hμ₀ : μ₀ {s | s w₀ = Strategy.D}ᶜ = 0) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, ∀ t ≥ T, S t ω = allD N M := by
  have hpm := isConvergentPayoff_of_pd_or_sd hpay
  have hset : ({s : StrategyConfig N M | s w₀ = Strategy.D} : Set (StrategyConfig N M)) =
      {s | ∀ u ∈ ({w₀} : Finset (Fin N × Fin M)), s u = Strategy.D} := by ext s; simp
  have hinv : ProbabilityTheory.Kernel.IsKernelInvariant
      (fixedSegKernel rule hN hM {w₀}) {s | s w₀ = Strategy.D} := by
    rw [hset]; exact isKernelInvariant_fixedSet rule hN hM {w₀} (fun _ ↦ Strategy.D)
  have hreach := finiteTimeReachable_allD_of_singleton_fixed rule.payoff hN hM hpm hdisj w₀
  filter_upwards [hasLaw_ae_reach_of_finiteTimeReachable rule hN hM {w₀} hS hinv hreach hμ₀,
    hasLaw_ae_stabilize_of_reach_equilibrium rule hN hM {w₀} hS] with ω ⟨T, hT⟩ hstab
  rw [Set.mem_singleton_iff] at hT
  exact ⟨T, fun t ht ↦ (hstab T (hT ▸ isEquilibriumEdgeConfig_allD rule.payoff N M) t ht).trans hT⟩

/-- Hitting-form corollary of `singleton_defectControl_ae_converges_allD`. -/
theorem singleton_defectControl_ae_reach_allD {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpay : (rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
        rule.payoff.p4 > rule.payoff.p2) ∨
      ((rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p2 ∧
          rule.payoff.p2 > rule.payoff.p4) ∧
        rule.payoff.p1 + rule.payoff.p2 < rule.payoff.p3 + rule.payoff.p4 ∧
        4 * rule.payoff.p2 < rule.payoff.p3 + 3 * rule.payoff.p4))
    (hdisj : DisjointEdgePayoffs rule.payoff) (w₀ : Fin N × Fin M)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀] {P : Measure Ω}
    {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (fixedSegTrajMeasure rule hN hM {w₀} μ₀) P)
    (hμ₀ : μ₀ {s | s w₀ = Strategy.D}ᶜ = 0) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, S T ω = allD N M := by
  filter_upwards [singleton_defectControl_ae_converges_allD rule hN hM hpay hdisj w₀ hS hμ₀]
    with ω ⟨T, hT⟩
  exact ⟨T, hT T le_rfl⟩

/-- Dirac initial-state specialization of `singleton_defectControl_ae_converges_allD`. -/
theorem singleton_defectControl_dirac_ae_converges_allD {N M : ℕ}
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpay : (rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
        rule.payoff.p4 > rule.payoff.p2) ∨
      ((rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p2 ∧
          rule.payoff.p2 > rule.payoff.p4) ∧
        rule.payoff.p1 + rule.payoff.p2 < rule.payoff.p3 + rule.payoff.p4 ∧
        4 * rule.payoff.p2 < rule.payoff.p3 + 3 * rule.payoff.p4))
    (hdisj : DisjointEdgePayoffs rule.payoff)
    {w₀ : Fin N × Fin M} {s₀ : StrategyConfig N M} (hs₀ : s₀ w₀ = Strategy.D) :
    ∀ᵐ ω ∂(fixedSegTrajMeasure rule hN hM {w₀} (Measure.dirac s₀)),
      ∃ T : ℕ, ∀ t ≥ T, ω t = allD N M := by
  have hmeas : MeasurableSet {s : StrategyConfig N M | s w₀ = Strategy.D} :=
    (Set.to_countable _).measurableSet
  have hμ₀ : (Measure.dirac s₀) {s : StrategyConfig N M | s w₀ = Strategy.D}ᶜ = 0 := by
    rw [Measure.dirac_apply' _ hmeas.compl, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hs₀)]
  exact singleton_defectControl_ae_converges_allD rule hN hM hpay hdisj w₀
    (hasLaw_id_fixedSegTrajMeasure rule hN hM {w₀} _) hμ₀

/-- Under `IsConvergentPayoff` and strong defection $3 p_1 + p_2 < p_3 + 3 p_4$, for any nonempty
`F`, `{allD N M}` is uniformly finite-time reachable under $F$-CEG from `{s | ∀ u ∈ F, s u = D}`. -/
theorem finiteTimeReachable_allD_of_nonempty_fixed_strong (pm : PayoffMatrix) {N M : ℕ}
    (hN : 3 ≤ N) (hM : 3 ≤ M) (hpm : IsConvergentPayoff pm)
    (hstrong : 3 * pm.p1 + pm.p2 < pm.p3 + 3 * pm.p4)
    {F : Finset (Fin N × Fin M)} (hF : F.Nonempty) :
    FiniteTimeReachable pm F {allD N M} {s | ∀ u ∈ F, s u = Strategy.D} := by
  refine exists_finiteTimeReachable_of_strict_lyapunov pm hN hM F {allD N M}
    {s | ∀ u ∈ F, s u = Strategy.D} coopCount (N * M) (Nat.mul_pos (by omega) (by omega))
    (fun s _ ↦ coopCount_le s)
    (fun s hs c _ u hu ↦ by rw [fixedCegStep_apply, ite_eq_left hu]; exact hs u hu)
    fun s hs hne_allD ↦ ?_
  rw [Set.mem_singleton_iff] at hne_allD
  refine ⟨1, le_rfl, by omega, fun _ _ ↦ greedyDefectionControl pm s,
    fun _ _ u ↦ greedyDefectionControl_adj pm hN hM s u, ?_⟩
  refine fixedCegStep_greedy_coopCount_lt_of_ne pm hN hM hpm F s fun hfix_eq ↦ ?_
  have hfix : IsGreedyFixed pm F s := isGreedyFixed_iff.mpr hfix_eq
  obtain ⟨w₀, hw₀F⟩ := hF
  have hexC : ∃ xC, s xC = Strategy.C := by
    by_contra hnoC; push Not at hnoC; apply hne_allD; funext x
    cases hx : s x <;> [exact False.elim (hnoC x hx); simp [allD_apply]]
  obtain ⟨xC, hxC⟩ := hexC
  obtain ⟨u, v, huv, huC, hvD⟩ :=
    exists_mixed_edge_of_exists_C_D (by omega) (by omega) s hxC (hs w₀ hw₀F)
  have huF : u ∉ F := fun hu_mem ↦ Strategy.noConfusion (huC.symm.trans (hs u hu_mem))
  have hle := greedyFixed_payoff_le_of_adj hfix huF huC huv hvD
  obtain ⟨hp12, hp34, _⟩ := (isConvergentPayoff_iff pm).mp hpm
  linarith [payoff_coop_le_of_adj_defect pm hN hM hp12.le s huv huC hvD,
    payoff_defect_ge_of_adj_coop pm hN hM hp34.le s huv huC hvD]

/-- **Proposition 1 (Arbitrary Nonempty Constant-Defection Set under Strong Defection)**: For
any nonempty `F` under Theorem 1 or Theorem 2 payoff conditions and
$3 p_1 + p_2 < p_3 + 3 p_4$, the $F$-SEG converges in finite time almost surely to `allD N M`. -/
theorem nonempty_defectControl_ae_converges_allD_of_strong {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpay : (rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
        rule.payoff.p4 > rule.payoff.p2) ∨
      ((rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p2 ∧
          rule.payoff.p2 > rule.payoff.p4) ∧
        rule.payoff.p1 + rule.payoff.p2 < rule.payoff.p3 + rule.payoff.p4 ∧
        4 * rule.payoff.p2 < rule.payoff.p3 + 3 * rule.payoff.p4))
    (hstrong : 3 * rule.payoff.p1 + rule.payoff.p2 < rule.payoff.p3 + 3 * rule.payoff.p4)
    {F : Finset (Fin N × Fin M)} (hF : F.Nonempty)
    {μ₀ : Measure (StrategyConfig N M)} [IsProbabilityMeasure μ₀] {P : Measure Ω}
    {S : ℕ → Ω → StrategyConfig N M}
    (hS : ProbabilityTheory.HasLaw (fun ω n ↦ S n ω) (fixedSegTrajMeasure rule hN hM F μ₀) P)
    (hμ₀ : μ₀ {s | ∀ u ∈ F, s u = Strategy.D}ᶜ = 0) :
    ∀ᵐ ω ∂P, ∃ T : ℕ, ∀ t ≥ T, S t ω = allD N M := by
  have hpm := isConvergentPayoff_of_pd_or_sd hpay
  have hinv := isKernelInvariant_fixedSet rule hN hM F (fun _ ↦ Strategy.D)
  have hreach :=
    finiteTimeReachable_allD_of_nonempty_fixed_strong rule.payoff hN hM hpm hstrong hF
  filter_upwards [hasLaw_ae_reach_of_finiteTimeReachable rule hN hM F hS hinv hreach hμ₀,
    hasLaw_ae_stabilize_of_reach_equilibrium rule hN hM F hS] with ω ⟨T, hT⟩ hstab
  rw [Set.mem_singleton_iff] at hT
  exact ⟨T, fun t ht ↦ (hstab T (hT ▸ isEquilibriumEdgeConfig_allD rule.payoff N M) t ht).trans hT⟩

/-- Dirac initial-state specialization of `nonempty_defectControl_ae_converges_allD_of_strong`. -/
theorem nonempty_defectControl_dirac_ae_converges_allD_of_strong {N M : ℕ}
    (rule : ImitationRule N M) (hN : 3 ≤ N) (hM : 3 ≤ M)
    (hpay : (rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p4 ∧
        rule.payoff.p4 > rule.payoff.p2) ∨
      ((rule.payoff.p3 > rule.payoff.p1 ∧ rule.payoff.p1 > rule.payoff.p2 ∧
          rule.payoff.p2 > rule.payoff.p4) ∧
        rule.payoff.p1 + rule.payoff.p2 < rule.payoff.p3 + rule.payoff.p4 ∧
        4 * rule.payoff.p2 < rule.payoff.p3 + 3 * rule.payoff.p4))
    (hstrong : 3 * rule.payoff.p1 + rule.payoff.p2 < rule.payoff.p3 + 3 * rule.payoff.p4)
    {F : Finset (Fin N × Fin M)} (hF : F.Nonempty)
    {s₀ : StrategyConfig N M} (hs₀ : ∀ u ∈ F, s₀ u = Strategy.D) :
    ∀ᵐ ω ∂(fixedSegTrajMeasure rule hN hM F (Measure.dirac s₀)),
      ∃ T : ℕ, ∀ t ≥ T, ω t = allD N M := by
  have hmeas : MeasurableSet {s : StrategyConfig N M | ∀ u ∈ F, s u = Strategy.D} :=
    (Set.to_countable _).measurableSet
  have hμ₀ : (Measure.dirac s₀) {s : StrategyConfig N M | ∀ u ∈ F, s u = Strategy.D}ᶜ = 0 := by
    rw [Measure.dirac_apply' _ hmeas.compl, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hs₀)]
  exact nonempty_defectControl_ae_converges_allD_of_strong rule hN hM hpay hstrong hF
    (hasLaw_id_fixedSegTrajMeasure rule hN hM F _) hμ₀

/-- Prisoner's Dilemma payoff matrix `p1 = 9/2, p2 = 0, p3 = 5, p4 = 1` witnessing the multi-node
obstruction to Proposition 1. -/
noncomputable def prop1CounterexampleMatrix : PayoffMatrix := ⟨9 / 2, 0, 5, 1⟩
/-- Definitional unfolding of `prop1CounterexampleMatrix`. -/
theorem prop1CounterexampleMatrix_def : prop1CounterexampleMatrix = ⟨9 / 2, 0, 5, 1⟩ := by rfl
/-- Evaluation of `prop1CounterexampleMatrix.p1`. -/
@[simp, grind =] theorem prop1CounterexampleMatrix_p1 : prop1CounterexampleMatrix.p1 = 9 / 2 := by
  rfl
/-- Evaluation of `prop1CounterexampleMatrix.p2`. -/
@[simp, grind =] theorem prop1CounterexampleMatrix_p2 : prop1CounterexampleMatrix.p2 = 0 := by rfl
/-- Evaluation of `prop1CounterexampleMatrix.p3`. -/
@[simp, grind =] theorem prop1CounterexampleMatrix_p3 : prop1CounterexampleMatrix.p3 = 5 := by rfl
/-- Evaluation of `prop1CounterexampleMatrix.p4`. -/
@[simp, grind =] theorem prop1CounterexampleMatrix_p4 : prop1CounterexampleMatrix.p4 = 1 := by rfl

/-- `prop1CounterexampleMatrix` satisfies Prisoner's Dilemma and `DisjointEdgePayoffs`. -/
theorem prop1CounterexampleMatrix_satisfies_cor1 :
    (prop1CounterexampleMatrix.p3 > prop1CounterexampleMatrix.p1 ∧
      prop1CounterexampleMatrix.p1 > prop1CounterexampleMatrix.p4 ∧
      prop1CounterexampleMatrix.p4 > prop1CounterexampleMatrix.p2) ∧
    DisjointEdgePayoffs prop1CounterexampleMatrix := by
  rw [disjointEdgePayoffs_iff]; norm_num

/-- Multi-node constant-defection set $F = \{0, 1\} \times \{0, 1\}$ on $\mathcal{G}_{4,4}$. -/
def prop1CounterexampleFixedSet : Finset (Fin 4 × Fin 4) := SimpleGraph.cyclicRect 0 2 0 2
/-- Definitional unfolding of `prop1CounterexampleFixedSet`. -/
theorem prop1CounterexampleFixedSet_def :
    prop1CounterexampleFixedSet = SimpleGraph.cyclicRect 0 2 0 2 := by rfl

/-- `prop1CounterexampleFixedSet` is nonempty and a strict subset of `Fin 4 × Fin 4`. -/
theorem prop1CounterexampleFixedSet_nonempty_ssubset :
    prop1CounterexampleFixedSet.Nonempty ∧ prop1CounterexampleFixedSet ⊂ Finset.univ := by
  refine ⟨⟨(0, 0), by decide⟩, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩⟩
  exact fun heq ↦ absurd (heq ▸ Finset.mem_univ ((2 : Fin 4), (2 : Fin 4))) (by decide)

/-- Initial $4 \times 4$ configuration with defectors on `prop1CounterexampleFixedSet` and
cooperators elsewhere. -/
def prop1CounterexampleConfig : StrategyConfig 4 4 :=
  fun u ↦ if u ∈ prop1CounterexampleFixedSet then Strategy.D else Strategy.C
/-- Definitional unfolding of `prop1CounterexampleConfig`. -/
theorem prop1CounterexampleConfig_def : prop1CounterexampleConfig =
    fun u : Fin 4 × Fin 4 ↦ if u ∈ prop1CounterexampleFixedSet then Strategy.D else Strategy.C := by
  rfl
/-- Pointwise evaluation of `prop1CounterexampleConfig`. -/
@[simp, grind =] theorem prop1CounterexampleConfig_apply (u : Fin 4 × Fin 4) :
    prop1CounterexampleConfig u =
      if u ∈ prop1CounterexampleFixedSet then Strategy.D else Strategy.C := by rfl

/-- `prop1CounterexampleConfig` fixes `prop1CounterexampleFixedSet` to `D` and is not `allD 4 4`. -/
theorem prop1CounterexampleConfig_fixed_and_ne_allD :
    (∀ u ∈ prop1CounterexampleFixedSet, prop1CounterexampleConfig u = Strategy.D) ∧
      prop1CounterexampleConfig ≠ allD 4 4 := by
  refine ⟨fun u hu ↦ by simp [hu], fun h ↦ ?_⟩
  have h22 := congrFun h (2, 2)
  have hnot : ((2 : Fin 4), (2 : Fin 4)) ∉ prop1CounterexampleFixedSet := by decide
  simp only [prop1CounterexampleConfig_apply, ite_eq_right hnot, allD_apply] at h22
  exact Strategy.noConfusion h22

private lemma prop1Counterexample_defect_coopNeighborCount {v : Fin 4 × Fin 4}
    (hv : v ∈ prop1CounterexampleFixedSet) :
    coopNeighborCount prop1CounterexampleConfig v = 2 := by
  have h : ∀ w : Fin 4 × Fin 4,
      w ∈ prop1CounterexampleFixedSet → coopNeighborCount prop1CounterexampleConfig w = 2 := by
    decide
  exact h v hv
private lemma prop1Counterexample_coop_coopNeighborCount {u : Fin 4 × Fin 4}
    (hu : u ∉ prop1CounterexampleFixedSet) :
    3 ≤ coopNeighborCount prop1CounterexampleConfig u := by
  have h : ∀ w : Fin 4 × Fin 4,
      w ∉ prop1CounterexampleFixedSet → 3 ≤ coopNeighborCount prop1CounterexampleConfig w := by
    decide
  exact h u hu

/-- For every valid stochastic imitation rule `rule : ImitationRule 4 4` with payoff matrix
`prop1CounterexampleMatrix`, `{prop1CounterexampleConfig}` is kernel-invariant under
`fixedSegKernel rule _ _ prop1CounterexampleFixedSet`. -/
theorem isKernelInvariant_prop1CounterexampleConfig (rule : ImitationRule 4 4)
    (hpay : rule.payoff = prop1CounterexampleMatrix) :
    ProbabilityTheory.Kernel.IsKernelInvariant
      (fixedSegKernel rule (by omega) (by omega) prop1CounterexampleFixedSet)
      {prop1CounterexampleConfig} := by
  rw [isKernelInvariant_fixedSegKernel_iff]
  intro t s s' hs hpos; rw [Set.mem_singleton_iff] at hs ⊢; subst hs; funext u
  rcases eq_of_fixedSegKernel_pos rule (by omega) (by omega) prop1CounterexampleFixedSet t
      prop1CounterexampleConfig s' hpos u with heq | ⟨huF, v, _, hlt, hsv⟩
  · exact heq
  · have huC : prop1CounterexampleConfig u = Strategy.C := by simp [huF]
    by_cases hvF : v ∈ prop1CounterexampleFixedSet
    · have hvD : prop1CounterexampleConfig v = Strategy.D := by simp [hvF]
      rw [hpay] at hlt
      have hku : (3 : ℝ) ≤ coopNeighborCount prop1CounterexampleConfig u := by
        exact_mod_cast prop1Counterexample_coop_coopNeighborCount huF
      rw [payoff_coop _ _ _ huC, payoff_defect _ _ _ hvD,
        prop1Counterexample_defect_coopNeighborCount hvF] at hlt
      simp only [prop1CounterexampleMatrix_p1, prop1CounterexampleMatrix_p2,
        prop1CounterexampleMatrix_p3, prop1CounterexampleMatrix_p4, Nat.cast_ofNat] at hlt
      linarith
    · have hvC : prop1CounterexampleConfig v = Strategy.C := by simp [hvF]
      exact hsv.trans (hvC.trans huC.symm)

/-- Under any valid stochastic imitation rule with payoff matrix `prop1CounterexampleMatrix`, the
`prop1CounterexampleFixedSet`-SEG starting at `prop1CounterexampleConfig` stays equal to
`prop1CounterexampleConfig` at all times `t : ℕ` almost surely. -/
theorem prop1Counterexample_ae_always_eq_init (rule : ImitationRule 4 4)
    (hpay : rule.payoff = prop1CounterexampleMatrix) :
    ∀ᵐ ω ∂(fixedSegTrajMeasure rule (by omega) (by omega) prop1CounterexampleFixedSet
      (Measure.dirac prop1CounterexampleConfig)), ∀ t : ℕ, ω t = prop1CounterexampleConfig := by
  rw [fixedSegTrajMeasure_def]
  have hmeas : MeasurableSet ({prop1CounterexampleConfig} : Set (StrategyConfig 4 4)) :=
    measurableSet_singleton _
  have hdirac : (Measure.dirac prop1CounterexampleConfig)
      ({prop1CounterexampleConfig} : Set (StrategyConfig 4 4))ᶜ = 0 := by
    rw [Measure.dirac_apply' _ hmeas.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 (Set.mem_singleton _))]
  simpa only [Set.mem_singleton_iff] using
    ProbabilityTheory.Kernel.ae_forall_mem_of_isKernelInvariant
      (fixedSegKernel rule (by omega) (by omega) prop1CounterexampleFixedSet) hmeas
      (isKernelInvariant_prop1CounterexampleConfig rule hpay) _ hdirac

/-- Disproof of the literal multi-node statement of Proposition 1: for
every valid stochastic imitation rule with payoff matrix `prop1CounterexampleMatrix`, the
`prop1CounterexampleFixedSet`-SEG starting from `prop1CounterexampleConfig` does not reach
`allD 4 4` in finite time almost surely. -/
theorem not_prop1Counterexample_ae_reach_allD (rule : ImitationRule 4 4)
    (hpay : rule.payoff = prop1CounterexampleMatrix) :
    ¬ (∀ᵐ ω ∂(fixedSegTrajMeasure rule (by omega) (by omega) prop1CounterexampleFixedSet
        (Measure.dirac prop1CounterexampleConfig)), ∃ T : ℕ, ω T = allD 4 4) := by
  intro hreach
  let P := fixedSegTrajMeasure rule (by omega) (by omega) prop1CounterexampleFixedSet
    (Measure.dirac prop1CounterexampleConfig)
  have hfalse : ∀ᵐ _ω ∂P, False := by
    filter_upwards [hreach, prop1Counterexample_ae_always_eq_init rule hpay] with ω ⟨T, hT⟩ hconst
    exact prop1CounterexampleConfig_fixed_and_ne_allD.2 ((hconst T).symm.trans hT)
  have hzero : P Set.univ = 0 := by simpa using (ae_iff (μ := P) (p := fun _ ↦ False)).mp hfalse
  exact one_ne_zero ((measure_univ (μ := P)).symm.trans hzero)

/-- Concrete strictly stochastic $4 \times 4$ imitation rule realizing `prop1CounterexampleMatrix`
(`delta = 1 / 2`). -/
noncomputable def prop1CounterexampleRule : ImitationRule 4 4 where
  payoff := prop1CounterexampleMatrix
  delta := 1 / 2
  deltaPos := by norm_num
  prob := fun _ s u v ↦
    if payoff prop1CounterexampleMatrix s u < payoff prop1CounterexampleMatrix s v then 1 / 2 else 0
  nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  imitateLowerBound := fun _ _ _ _ _ hlt ↦ by rw [ite_eq_left hlt]
/-- Evaluation of `prop1CounterexampleRule.payoff`. -/
@[simp, grind =] theorem prop1CounterexampleRule_payoff :
    prop1CounterexampleRule.payoff = prop1CounterexampleMatrix := by rfl

/-- Unconditional concrete refutation instance of multi-node Proposition 1 on
`prop1CounterexampleRule`. -/
theorem not_prop1CounterexampleRule_ae_reach_allD :
    ¬ (∀ᵐ ω ∂(fixedSegTrajMeasure prop1CounterexampleRule (by omega) (by omega)
        prop1CounterexampleFixedSet (Measure.dirac prop1CounterexampleConfig)),
        ∃ T : ℕ, ω T = allD 4 4) :=
  not_prop1Counterexample_ae_reach_allD prop1CounterexampleRule prop1CounterexampleRule_payoff

end DefectionControl

/-! ### 5. Intended-Domain $3 \times 3$ Non-Vacuity Witnesses -/

section Witnesses

/-- Strictly stochastic $3 \times 3$ Prisoner's Dilemma imitation rule with payoff matrix
`⟨10, 0, 11, 2⟩` (`{10, 20, 30} ∩ {17, 26} = ∅`) and `delta = 1 / 2`. -/
noncomputable def cor1PdWitnessRule : ImitationRule 3 3 where
  payoff := ⟨10, 0, 11, 2⟩
  delta := 1 / 2
  deltaPos := by norm_num
  prob := fun _ s u v ↦ if payoff ⟨10, 0, 11, 2⟩ s u < payoff ⟨10, 0, 11, 2⟩ s v then 1 / 2 else 0
  nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  imitateLowerBound := fun _ _ _ _ _ hlt ↦ by rw [ite_eq_left hlt]
/-- Definitional unfolding of `cor1PdWitnessRule`. -/
theorem cor1PdWitnessRule_def : cor1PdWitnessRule =
    { payoff := ⟨10, 0, 11, 2⟩, delta := 1 / 2, deltaPos := by norm_num
      prob := fun _ s u v ↦
        if payoff ⟨10, 0, 11, 2⟩ s u < payoff ⟨10, 0, 11, 2⟩ s v then 1 / 2 else 0
      nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
      leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
      imitateLowerBound := fun _ _ _ _ _ hlt ↦ by rw [ite_eq_left hlt] } := by rfl
/-- Evaluation of `cor1PdWitnessRule.payoff`. -/
@[simp, grind =] theorem cor1PdWitnessRule_payoff : cor1PdWitnessRule.payoff = ⟨10, 0, 11, 2⟩ := by
  rfl
/-- Evaluation of `cor1PdWitnessRule.delta`. -/
@[simp, grind =] theorem cor1PdWitnessRule_delta : cor1PdWitnessRule.delta = 1 / 2 := by rfl

/-- End-to-end Prisoner's Dilemma witness for Corollary 1 starting from `mixedThreeConfig`. -/
theorem cor1PdWitness_ae_converges_allC_or_allD :
    ∀ᵐ ω ∂(segTrajMeasure cor1PdWitnessRule (by omega) (by omega) (Measure.dirac mixedThreeConfig)),
      ∃ T : ℕ, (∀ t ≥ T, ω t = ω T) ∧ (ω T = allC 3 3 ∨ ω T = allD 3 3) :=
  corollary1_dirac_ae_converges_allC_or_allD cor1PdWitnessRule (by omega) (by omega)
    (Or.inl (by norm_num)) (by rw [disjointEdgePayoffs_iff]; norm_num) mixedThreeConfig

/-- End-to-end Prisoner's Dilemma witness for singleton Proposition 1 with `w₀ = (0, 1)`. -/
theorem singletonPdWitness_ae_converges_allD :
    ∀ᵐ ω ∂(fixedSegTrajMeasure cor1PdWitnessRule (by omega) (by omega) {(0, 1)}
      (Measure.dirac mixedThreeConfig)), ∃ T : ℕ, ∀ t ≥ T, ω t = allD 3 3 :=
  singleton_defectControl_dirac_ae_converges_allD cor1PdWitnessRule (by omega) (by omega)
    (Or.inl (by norm_num)) (by rw [disjointEdgePayoffs_iff]; norm_num) (by decide)

/-- Strictly stochastic $3 \times 3$ Snowdrift imitation rule with traditional payoff matrix
`snowdriftGameMatrix (9 / 8) 1` (`{1, 3/2, 2} ∩ {9/8, 9/4} = ∅`) and `delta = 1 / 2`. -/
noncomputable def cor1SnowdriftWitnessRule : ImitationRule 3 3 where
  payoff := snowdriftGameMatrix (9 / 8) 1
  delta := 1 / 2
  deltaPos := by norm_num
  prob := fun _ s u v ↦ if payoff (snowdriftGameMatrix (9 / 8) 1) s u <
      payoff (snowdriftGameMatrix (9 / 8) 1) s v then 1 / 2 else 0
  nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  imitateLowerBound := fun _ _ _ _ _ hlt ↦ by rw [ite_eq_left hlt]
/-- Definitional unfolding of `cor1SnowdriftWitnessRule`. -/
theorem cor1SnowdriftWitnessRule_def : cor1SnowdriftWitnessRule =
    { payoff := snowdriftGameMatrix (9 / 8) 1, delta := 1 / 2, deltaPos := by norm_num
      prob := fun _ s u v ↦ if payoff (snowdriftGameMatrix (9 / 8) 1) s u <
          payoff (snowdriftGameMatrix (9 / 8) 1) s v then 1 / 2 else 0
      nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
      leOne := fun _ _ _ _ ↦ by split_ifs <;> norm_num
      imitateLowerBound := fun _ _ _ _ _ hlt ↦ by rw [ite_eq_left hlt] } := by rfl
/-- Evaluation of `cor1SnowdriftWitnessRule.payoff`. -/
@[simp, grind =] theorem cor1SnowdriftWitnessRule_payoff :
    cor1SnowdriftWitnessRule.payoff = snowdriftGameMatrix (9 / 8) 1 := by rfl
/-- Evaluation of `cor1SnowdriftWitnessRule.delta`. -/
@[simp, grind =] theorem cor1SnowdriftWitnessRule_delta :
    cor1SnowdriftWitnessRule.delta = 1 / 2 := by rfl

/-- End-to-end Snowdrift witness for Corollary 1 starting from `mixedThreeConfig`. -/
theorem cor1SnowdriftWitness_ae_converges_allC_or_allD :
    ∀ᵐ ω ∂(segTrajMeasure cor1SnowdriftWitnessRule (by omega) (by omega)
      (Measure.dirac mixedThreeConfig)),
      ∃ T : ℕ, (∀ t ≥ T, ω t = ω T) ∧ (ω T = allC 3 3 ∨ ω T = allD 3 3) := by
  have hconv := snowdriftGameMatrix_satisfies_convergence
    (b := 9 / 8) (c := 1) (by norm_num) (by norm_num) (by norm_num)
  exact corollary1_dirac_ae_converges_allC_or_allD cor1SnowdriftWitnessRule (by omega) (by omega)
    (Or.inr (by simpa using hconv)) (by rw [disjointEdgePayoffs_iff]; simp; norm_num)
    mixedThreeConfig

/-- End-to-end Snowdrift witness for singleton Proposition 1 with `w₀ = (0, 1)`. -/
theorem singletonSnowdriftWitness_ae_converges_allD :
    ∀ᵐ ω ∂(fixedSegTrajMeasure cor1SnowdriftWitnessRule (by omega) (by omega) {(0, 1)}
      (Measure.dirac mixedThreeConfig)), ∃ T : ℕ, ∀ t ≥ T, ω t = allD 3 3 := by
  have hconv := snowdriftGameMatrix_satisfies_convergence
    (b := 9 / 8) (c := 1) (by norm_num) (by norm_num) (by norm_num)
  exact singleton_defectControl_dirac_ae_converges_allD cor1SnowdriftWitnessRule (by omega)
    (by omega) (Or.inr (by simpa using hconv)) (by rw [disjointEdgePayoffs_iff]; simp; norm_num)
    (by decide)

end Witnesses

end Papers.arxiv_2306_16628
