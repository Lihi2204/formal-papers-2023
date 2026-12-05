module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael J. Neely, "A
   Two-Player Resource-Sharing Game with Asymmetric Information", arXiv:2306.08791 (v3),
   https://arxiv.org/abs/2306.08791. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2306_08791.AlgorithmOne
public import TauCeti.InformationTheory.KullbackLeibler.Finite
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Mirror Descent Solution for Zero Private Player-A Information (`a = 0`)

Formalizes Appendix H.1 (`subsec:solving_p2`, Algorithm `algo:5`, Lemmas `lemma:bound_on_left`,
`lemma:bound_grad`, `lemma:bregman_a_0`, lines 1360–1481) and Special Case 2 of Lemma
`lemma:push_back` (lines 434–435) from `main_v3.tex`
(`arXiv:2306.08791v3`).

## Main declarations

- `Papers.«arxiv-2306.08791».mdLoss`, `Papers.«arxiv-2306.08791».mdSubgrad`,
  `Papers.«arxiv-2306.08791».convexOn_mdLoss`, `Papers.«arxiv-2306.08791».inner_mdSubgrad_sub_le`
- `Papers.«arxiv-2306.08791».klDiv_pmfMeasure_eq_discreteKLDiv`,
  `Papers.«arxiv-2306.08791».sq_l1_le_two_mul_discreteKLDiv`,
  `Papers.«arxiv-2306.08791».discreteKLDiv_three_point`
- `Papers.«arxiv-2306.08791».convex_probSimplexSet`,
  `Papers.«arxiv-2306.08791».probSimplexSet_inter_interior_nonneg_eq_positiveSimplexSet`,
  `Papers.«arxiv-2306.08791».differentiableOn_negEntropy_interior_nonneg`,
  `Papers.«arxiv-2306.08791».bregmanDivergence_negEntropy_eq_discreteKLDiv`,
  `Papers.«arxiv-2306.08791».simplexBregmanPushBack_le`
- `Papers.«arxiv-2306.08791».mdStep`, `Papers.«arxiv-2306.08791».mdStep_mem_positiveSimplexSet`,
  `Papers.«arxiv-2306.08791».mdStep_bregman_gap_eq`,
  `Papers.«arxiv-2306.08791».mdStep_pushBack_le`, `Papers.«arxiv-2306.08791».isMinOn_mdStep`
- `Papers.«arxiv-2306.08791».mdTraj`, `Papers.«arxiv-2306.08791».mdTraj_mem_positiveSimplexSet`,
  `Papers.«arxiv-2306.08791».mdStep_objective_ge`,
  `Papers.«arxiv-2306.08791».sup_abs_mdSubgrad_sq_le`,
  `Papers.«arxiv-2306.08791».expected_sup_sq_mdSubgrad_le`,
  `Papers.«arxiv-2306.08791».integrable_sup_abs_worstCaseOmega_sq`
- `Papers.«arxiv-2306.08791».discreteKLDiv_uniform_le_log`,
  `Papers.«arxiv-2306.08791».mdTraj_step_bound`,
  `Papers.«arxiv-2306.08791».mdTraj_telescope_bound`,
  `Papers.«arxiv-2306.08791».mdTraj_avg_worstCaseObj_ge`,
  `Papers.«arxiv-2306.08791».mdTraj_eps_optimal_of_params`,
  `Papers.«arxiv-2306.08791».mdTraj_avg_worstCaseObj_ge_of_sq`,
  `Papers.«arxiv-2306.08791».mdTraj_eps_optimal_of_sq`

## Source correspondence

- `main_v3.tex` lines 434–435 (`\label{lemma:push_back}`, Bullet 2):
  `probSimplexSet_inter_interior_nonneg_eq_positiveSimplexSet`,
  `differentiableOn_negEntropy_interior_nonneg`, `bregmanDivergence_negEntropy_eq_discreteKLDiv`,
  and `simplexBregmanPushBack_le`.
- `main_v3.tex` lines 1360–1402 (`\label{subsec:solving_p2}`, `\label{eqn:sub_grd_pk_1}`,
  `\label{eqn:pkt}`, `\label{algo:5}`): `mdLoss`, `mdSubgrad`, `mdStep`, `mdTraj`.
- `main_v3.tex` lines 1405–1481 (`\label{lemma:bound_on_left}`, `\label{lemma:bound_grad}`,
  `\label{lemma:bregman_a_0}`, Eqs. 1449 and 1453): `mdStep_objective_ge`,
  `expected_sup_sq_mdSubgrad_le`, `integrable_sup_abs_worstCaseOmega_sq`,
  `mdTraj_avg_worstCaseObj_ge`, `mdTraj_eps_optimal_of_params`, `mdTraj_avg_worstCaseObj_ge_of_sq`,
  `mdTraj_eps_optimal_of_sq`.

## Formalization notes

- Line 1423 invokes the Cauchy–Schwarz inequality where the `(1, ∞)` Hölder inequality
  `-(‖g‖_∞ * ‖q - p‖_1) ≤ ⟨g, q - p⟩` is used (`mdStep_objective_ge`).
- Bullet 2 of `lemma:push_back` (lines 434–435, applied at line 1451) holds unconditionally for
  all `x ∈ probSimplexSet n` and `y ∈ positiveSimplexSet n` under `0 * Real.log 0 = 0`, while
  general `lemma:push_back` requires `Convex ℝ C` (`convex_probSimplexSet` and
  `bregmanPushBack_interior`).
-/

public section
namespace Papers.arxiv_2306_08791
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

private abbrev supFin {n : ℕ} [NeZero n] (f : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f
private abbrev infNorm {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ := supFin fun j ↦ |x j|

/-- Sample-path convex loss `-∑ k, p k * E k + (1 / 2) * max_k (p k * ωSamp k)` on `Fin n → ℝ`. -/
noncomputable def mdLoss {n : ℕ} [NeZero n] (E ωSamp p : Fin n → ℝ) : ℝ :=
  -∑ k : Fin n, p k * E k +
    (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦ p k * ωSamp k)
theorem mdLoss_def {n : ℕ} [NeZero n] (E ωSamp p : Fin n → ℝ) :
    mdLoss E ωSamp p = -∑ k : Fin n, p k * E k +
      (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun k : Fin n ↦ p k * ωSamp k) := (rfl)
/-- When `P.A = ∅`, `mdLoss` equals the negation of `onlineObj`. -/
theorem mdLoss_eq_neg_onlineObj {n : ℕ} [NeZero n] (P : ResourcePartition n) (hA : P.A = ∅)
    (E ωSamp p : Fin n → ℝ) : mdLoss E ωSamp p = -onlineObj P E ωSamp p := by
  have hAc : P.Ac = Finset.univ := by have hu := P.union_A_Ac; rwa [hA, Finset.empty_union] at hu
  rw [mdLoss_def, onlineObj_def, hA, hAc, Finset.sum_empty, zero_add, show
    ∑ k : Fin n, p k * E k = ∑ k : Fin n, E k * p k from
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring
/-- Sample-path subgradient coordinate
`-E j + (1 / 2) * 1_{argMaxFin (fun k ↦ p k * ωSamp k) = j} * ωSamp j` of `mdLoss`. -/
noncomputable def mdSubgrad {n : ℕ} [NeZero n] (E ωSamp p : Fin n → ℝ) (j : Fin n) : ℝ :=
  -E j + (1 / 2 : ℝ) *
    (if argMaxFin (fun k : Fin n ↦ p k * ωSamp k) = j then (1 : ℝ) else 0) * ωSamp j
theorem mdSubgrad_def {n : ℕ} [NeZero n] (E ωSamp p : Fin n → ℝ) (j : Fin n) :
    mdSubgrad E ωSamp p j = -E j + (1 / 2 : ℝ) *
      (if argMaxFin (fun k : Fin n ↦ p k * ωSamp k) = j then (1 : ℝ) else 0) * ωSamp j := (rfl)
/-- When `P.A = ∅`, `mdSubgrad` equals `-onlineSubgrad`. -/
theorem mdSubgrad_eq_neg_onlineSubgrad {n : ℕ} [NeZero n] (P : ResourcePartition n) (hA : P.A = ∅)
    (E ωSamp p : Fin n → ℝ) (j : Fin n) : mdSubgrad E ωSamp p j = -onlineSubgrad P E ωSamp p j := by
  rw [mdSubgrad_def, onlineSubgrad_def, baseWeight_of_notMem_A _ _ (by simp [hA])]; ring
private def emptyAPartition (n : ℕ) : ResourcePartition n where
  A := ∅; B := ∅; C := ∅; AB := Finset.univ
  disjoint_AB := Finset.disjoint_empty_left _; disjoint_AC := Finset.disjoint_empty_left _
  disjoint_AAB := Finset.disjoint_empty_left _; disjoint_BC := Finset.disjoint_empty_left _
  disjoint_BAB := Finset.disjoint_empty_left _; disjoint_CAB := Finset.disjoint_empty_left _
  union_eq_univ := by simp
/-- Convexity of the sample-path online loss `mdLoss E ωSamp` on `Fin n → ℝ`. -/
theorem convexOn_mdLoss {n : ℕ} [NeZero n] (E ωSamp : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (mdLoss E ωSamp) := by
  convert (concaveOn_onlineObj (emptyAPartition n) E ωSamp).neg using 1
  ext p; exact mdLoss_eq_neg_onlineObj (emptyAPartition n) rfl E ωSamp p
/-- Convex subgradient inequality `⟨mdSubgrad E ωSamp p, q - p⟩ ≤ mdLoss q - mdLoss p`. -/
theorem inner_mdSubgrad_sub_le {n : ℕ} [NeZero n] (E ωSamp p q : Fin n → ℝ) :
    ∑ j : Fin n, mdSubgrad E ωSamp p j * (q j - p j) ≤ mdLoss E ωSamp q - mdLoss E ωSamp p := by
  let P0 := emptyAPartition n; have hsub := onlineObj_sub_le_inner_onlineSubgrad P0 E ωSamp p q
  rw [mdLoss_eq_neg_onlineObj P0 rfl, mdLoss_eq_neg_onlineObj P0 rfl, show
    ∑ j : Fin n, mdSubgrad E ωSamp p j * (q j - p j) =
      -∑ j : Fin n, onlineSubgrad P0 E ωSamp p j * (q j - p j) by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mdSubgrad_eq_neg_onlineSubgrad P0 rfl]; ring]
  linarith

private lemma discreteKLDiv_nonneg_simplex {n : ℕ} {p q : Fin n → ℝ}
    (hp : p ∈ probSimplexSet n) (hq : q ∈ positiveSimplexSet n) :
    0 ≤ InformationTheory.discreteKLDiv p q := by
  have hp' := mem_probSimplexSet_iff.mp hp; have hq' := mem_positiveSimplexSet_iff.mp hq
  exact InformationTheory.discreteKLDiv_nonneg hp'.nonneg hq'.1.nonneg
    hp'.sum_eq_one hq'.1.sum_eq_one fun k hk ↦ absurd hk (hq'.2 k).ne'
/-- Identification of measure-theoretic relative entropy `InformationTheory.klDiv` between
induced `PMF` measures on `Fin n` with `InformationTheory.discreteKLDiv`. -/
theorem klDiv_pmfMeasure_eq_discreteKLDiv {n : ℕ} {p q : Fin n → ℝ} (hp : p ∈ probSimplexSet n)
    (hq : q ∈ positiveSimplexSet n) :
    InformationTheory.klDiv (mem_probSimplexSet_iff.mp hp).toPMF.toMeasure
        (mem_positiveSimplexSet_iff.mp hq).1.toPMF.toMeasure =
      ENNReal.ofReal (InformationTheory.discreteKLDiv p q) := by
  have hp' := mem_probSimplexSet_iff.mp hp; have hq' := mem_positiveSimplexSet_iff.mp hq
  have hq_ne : ∀ k : Fin n, hq'.1.toPMF.toMeasure {k} ≠ 0 := fun k ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), IsProbDist.toPMF_apply]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (hq'.2 k))
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hq_ne]; congr 1
  have hreal : ∀ (f : Fin n → ℝ) (d : IsProbDist f) (k : Fin n),
      d.toPMF.toMeasure.real {k} = f k := fun f d k ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
      IsProbDist.toReal_toPMF_apply]
  simp_rw [hreal p hp', hreal q hq'.1]
  rw [probReal_univ, probReal_univ, add_sub_cancel_right, ← InformationTheory.discreteKLDiv_eq_sum]
/-- **Pinsker's inequality on the probability simplex**: for `p ∈ probSimplexSet n` and
`q ∈ positiveSimplexSet n`, `(∑ k, |p k - q k|) ^ 2 ≤ 2 * InformationTheory.discreteKLDiv p q`. -/
theorem sq_l1_le_two_mul_discreteKLDiv {n : ℕ} {p q : Fin n → ℝ} (hp : p ∈ probSimplexSet n)
    (hq : q ∈ positiveSimplexSet n) :
    (∑ k : Fin n, |p k - q k|) ^ 2 ≤ 2 * InformationTheory.discreteKLDiv p q := by
  have hp' := mem_probSimplexSet_iff.mp hp; have hq' := mem_positiveSimplexSet_iff.mp hq
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ q k ≤ p k
  have hsum_zero : ∑ k : Fin n, (p k - q k) = 0 := by
    rw [Finset.sum_sub_distrib, hp'.sum_eq_one, hq'.1.sum_eq_one, sub_self]
  have hsplit_zero := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin n ↦ q k ≤ p k) (fun k : Fin n ↦ p k - q k)
  have hl1 : ∑ k : Fin n, |p k - q k| = 2 * ∑ k ∈ S, (p k - q k) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ q k ≤ p k)
      (fun k : Fin n ↦ |p k - q k|)]
    have hpos : ∑ k ∈ S, |p k - q k| = ∑ k ∈ S, (p k - q k) :=
      Finset.sum_congr rfl fun k hk ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hk).2)
    have habs : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ q k ≤ p k), |p k - q k| =
        -∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ q k ≤ p k), (p k - q k) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge (Finset.mem_filter.mp hk).2)), neg_sub]
    dsimp only [S] at *; linarith
  have hS_real : ∀ (f : Fin n → ℝ) (hf : IsProbDist f),
      hf.toPMF.toMeasure.real (S : Set (Fin n)) = ∑ k ∈ S, f k := fun f hf ↦ by
    induction S using Finset.induction_on with
    | empty => simp [Measure.real]
    | @insert a s ha ih =>
      rw [Finset.coe_insert, Set.insert_eq, Measure.real,
        measure_union (Set.disjoint_singleton_left.mpr ha) s.measurableSet,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), Finset.sum_insert ha,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
        IsProbDist.toReal_toPMF_apply, ← Measure.real, ih]
  have hp_ev := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := hp'.toPMF.toMeasure) (ν := hq'.1.toPMF.toMeasure) (Finset.measurableSet S)
  rw [klDiv_pmfMeasure_eq_discreteKLDiv hp hq] at hp_ev
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp_ev
  rw [ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (discreteKLDiv_nonneg_simplex hp hq),
    hS_real p hp', hS_real q hq'.1, ← Finset.sum_sub_distrib] at hreal
  rw [hl1]; nlinarith
/-- Three-point identity for discrete Kullback–Leibler divergence on the probability simplex:
`discreteKLDiv p r - discreteKLDiv p q - discreteKLDiv q r = ∑ k, (p k - q k) * log (q k / r k)`. -/
theorem discreteKLDiv_three_point {n : ℕ} {p q r : Fin n → ℝ} (hp : p ∈ probSimplexSet n)
    (hq : q ∈ positiveSimplexSet n) (hr : r ∈ positiveSimplexSet n) :
    InformationTheory.discreteKLDiv p r - InformationTheory.discreteKLDiv p q -
        InformationTheory.discreteKLDiv q r =
      ∑ k : Fin n, (p k - q k) * Real.log (q k / r k) := by
  have hp' := mem_probSimplexSet_iff.mp hp
  have hq' := mem_positiveSimplexSet_iff.mp hq; have hr' := mem_positiveSimplexSet_iff.mp hr
  rw [InformationTheory.discreteKLDiv_eq_sum, InformationTheory.discreteKLDiv_eq_sum,
    InformationTheory.discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases eq_or_lt_of_le (hp'.nonneg k) with hpk | hpk
  · simp [← hpk]
  · rw [Real.log_div hpk.ne' (hr'.2 k).ne', Real.log_div hpk.ne' (hq'.2 k).ne',
      Real.log_div (hq'.2 k).ne' (hr'.2 k).ne']; ring

/-- Convexity of the `n`-dimensional probability simplex `probSimplexSet n`. -/
theorem convex_probSimplexSet (n : ℕ) : Convex ℝ (probSimplexSet n) := by
  intro x hx y hy a b ha hb hab
  have hx' := mem_probSimplexSet_iff.mp hx; have hy' := mem_probSimplexSet_iff.mp hy
  refine mem_probSimplexSet_iff.mpr (isProbDist_iff.mpr ⟨fun k ↦ ?_, ?_⟩)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx'.nonneg k)) (mul_nonneg hb (hy'.nonneg k))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx'.sum_eq_one, hy'.sum_eq_one, mul_one, hab]

private lemma mem_interior_nonneg_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ interior {y : Fin n → ℝ | ∀ j, 0 ≤ y j} ↔ ∀ j : Fin n, 0 < x j := by
  have hpi : {y : Fin n → ℝ | ∀ j, 0 ≤ y j} =
      Set.pi Set.univ fun _ : Fin n ↦ Set.Ici (0 : ℝ) := by
    ext y; simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ici, forall_true_left]; rfl
  rw [hpi, interior_pi_set Set.finite_univ]
  simp only [interior_Ici, Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left]

private lemma hasFDerivAt_negEntropy {n : ℕ} {y : Fin n → ℝ} (hy : ∀ j : Fin n, y j ≠ 0) :
    HasFDerivAt (fun z : Fin n → ℝ ↦ ∑ j : Fin n, z j * Real.log (z j))
      (∑ j : Fin n,
        (ContinuousLinearMap.toSpanSingleton ℝ (Real.log (y j) + 1)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)) y := by
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  exact (Real.hasDerivAt_mul_log (hy j)).hasFDerivAt.comp y
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt

/-- Intersecting `probSimplexSet n` with the interior of the nonnegative orthant
`{x : Fin n → ℝ | ∀ j, 0 ≤ x j}` yields the strictly positive simplex `positiveSimplexSet n`. -/
theorem probSimplexSet_inter_interior_nonneg_eq_positiveSimplexSet (n : ℕ) :
    probSimplexSet n ∩ interior {x : Fin n → ℝ | ∀ j, 0 ≤ x j} = positiveSimplexSet n := by
  ext x
  simp only [Set.mem_inter_iff, mem_interior_nonneg_iff, mem_positiveSimplexSet_iff,
    mem_probSimplexSet_iff]

/-- Fréchet differentiability of the negative Shannon entropy potential
`z ↦ ∑ j, z j * Real.log (z j)` on the interior of the nonnegative orthant. -/
theorem differentiableOn_negEntropy_interior_nonneg (n : ℕ) :
    DifferentiableOn ℝ (fun z : Fin n → ℝ ↦ ∑ j : Fin n, z j * Real.log (z j))
      (interior {x : Fin n → ℝ | ∀ j, 0 ≤ x j}) := fun _ hy ↦
  (hasFDerivAt_negEntropy fun j ↦ (mem_interior_nonneg_iff.mp hy j).ne').differentiableAt
    |>.differentiableWithinAt

/-- For `x ∈ probSimplexSet n` and `y ∈ positiveSimplexSet n`, the Bregman divergence generated by
`z ↦ ∑ j, z j * Real.log (z j)` equals `InformationTheory.discreteKLDiv x y`. -/
theorem bregmanDivergence_negEntropy_eq_discreteKLDiv {n : ℕ} {x y : Fin n → ℝ}
    (hx : x ∈ probSimplexSet n) (hy : y ∈ positiveSimplexSet n) :
    bregmanDivergence (fun z : Fin n → ℝ ↦ ∑ j : Fin n, z j * Real.log (z j)) x y =
      InformationTheory.discreteKLDiv x y := by
  have hx' := mem_probSimplexSet_iff.mp hx; have hy' := mem_positiveSimplexSet_iff.mp hy
  have hf := hasFDerivAt_negEntropy fun j ↦ (hy'.2 j).ne'
  rw [hf.bregmanDivergence_eq x, InformationTheory.discreteKLDiv_eq_sum]
  have hlin : (∑ j : Fin n,
      (ContinuousLinearMap.toSpanSingleton ℝ (Real.log (y j) + 1)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)) (x - y) =
      ∑ j : Fin n, (Real.log (y j) + 1) * (x j - y j) := by
    simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hlin, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hzero : ∑ j : Fin n, (x j - y j) = 0 := by
    rw [Finset.sum_sub_distrib, hx'.sum_eq_one, hy'.1.sum_eq_one, sub_self]
  calc ∑ j : Fin n, (x j * Real.log (x j) - y j * Real.log (y j) -
          (Real.log (y j) + 1) * (x j - y j))
      = ∑ j : Fin n, (x j * Real.log (x j / y j) - (x j - y j)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rcases eq_or_lt_of_le (hx'.nonneg j) with hxj | hxj
          · rw [← hxj]; ring
          · rw [Real.log_div hxj.ne' (hy'.2 j).ne']; ring
    _ = ∑ j : Fin n, x j * Real.log (x j / y j) := by
        rw [Finset.sum_sub_distrib, hzero, sub_zero]

/-- Three-point Bregman push-back inequality on the probability simplex for a convex function `g`
on `{x : Fin n → ℝ | ∀ j, 0 ≤ x j}` and Kullback–Leibler divergence
`InformationTheory.discreteKLDiv`. -/
theorem simplexBregmanPushBack_le {n : ℕ} {g : (Fin n → ℝ) → ℝ} {α : ℝ}
    {y xStar z : Fin n → ℝ} (hg : ConvexOn ℝ {x : Fin n → ℝ | ∀ j, 0 ≤ x j} g)
    (hy : y ∈ positiveSimplexSet n) (hxStar : xStar ∈ positiveSimplexSet n)
    (hz : z ∈ probSimplexSet n)
    (hmin : IsMinOn (fun x ↦ g x + α * InformationTheory.discreteKLDiv x y)
      (probSimplexSet n) xStar) :
    g xStar + α * InformationTheory.discreteKLDiv xStar y ≤
      g z + α * InformationTheory.discreteKLDiv z y -
        α * InformationTheory.discreteKLDiv z xStar := by
  let ω : (Fin n → ℝ) → ℝ := fun w ↦ ∑ j : Fin n, w j * Real.log (w j)
  have hxStar_prob : xStar ∈ probSimplexSet n :=
    mem_probSimplexSet_iff.mpr (mem_positiveSimplexSet_iff.mp hxStar).1
  have hxStar_int : xStar ∈ probSimplexSet n ∩ interior {x : Fin n → ℝ | ∀ j, 0 ≤ x j} := by
    rwa [probSimplexSet_inter_interior_nonneg_eq_positiveSimplexSet]
  have hmin_ω : IsMinOn (fun x ↦ g x + α * bregmanDivergence ω x y) (probSimplexSet n) xStar := by
    intro x hx
    change g xStar + α * bregmanDivergence ω xStar y ≤ g x + α * bregmanDivergence ω x y
    rw [bregmanDivergence_negEntropy_eq_discreteKLDiv hxStar_prob hy,
      bregmanDivergence_negEntropy_eq_discreteKLDiv hx hy]
    exact hmin hx
  have hpush := bregmanPushBack_interior (G := {x : Fin n → ℝ | ∀ j, 0 ≤ x j})
    (convex_probSimplexSet n) (fun _ hx j ↦ (mem_probSimplexSet_iff.mp hx).nonneg j) hg
    (differentiableOn_negEntropy_interior_nonneg n) hxStar_int hz hmin_ω
  rwa [bregmanDivergence_negEntropy_eq_discreteKLDiv hxStar_prob hy,
    bregmanDivergence_negEntropy_eq_discreteKLDiv hz hy,
    bregmanDivergence_negEntropy_eq_discreteKLDiv hz hxStar] at hpush

/-- Multiplicative-weights update
`k ↦ (p k * Real.exp (-g k / α)) / ∑ j, p j * Real.exp (-g j / α)`. -/
noncomputable def mdStep {n : ℕ} (α : ℝ) (g p : Fin n → ℝ) (k : Fin n) : ℝ :=
  (p k * Real.exp (-g k / α)) / ∑ j : Fin n, p j * Real.exp (-g j / α)
theorem mdStep_def {n : ℕ} (α : ℝ) (g p : Fin n → ℝ) (k : Fin n) :
    mdStep α g p k = (p k * Real.exp (-g k / α)) / ∑ j : Fin n, p j * Real.exp (-g j / α) := (rfl)
/-- `mdStep α g p` remains in the strictly positive probability simplex `positiveSimplexSet n`. -/
theorem mdStep_mem_positiveSimplexSet {n : ℕ} [NeZero n] (α : ℝ) (g : Fin n → ℝ)
    {p : Fin n → ℝ} (hp : p ∈ positiveSimplexSet n) : mdStep α g p ∈ positiveSimplexSet n := by
  have hp' := mem_positiveSimplexSet_iff.mp hp
  have hw_pos : ∀ j : Fin n, 0 < p j * Real.exp (-g j / α) := fun j ↦
    mul_pos (hp'.2 j) (Real.exp_pos _)
  have hZ_pos := Finset.sum_pos (fun j _ ↦ hw_pos j) Finset.univ_nonempty
  refine mem_positiveSimplexSet_iff.mpr ⟨isProbDist_iff.mpr
    ⟨fun k ↦ (div_pos (hw_pos k) hZ_pos).le, ?_⟩, fun k ↦ div_pos (hw_pos k) hZ_pos⟩
  simp_rw [mdStep_def, ← Finset.sum_div]; exact div_self hZ_pos.ne'
/-- Exact three-point Bregman push-back equality for `mdStep`. -/
theorem mdStep_bregman_gap_eq {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α) (g : Fin n → ℝ)
    {p q : Fin n → ℝ} (hp : p ∈ positiveSimplexSet n) (hq : q ∈ probSimplexSet n) :
    (∑ j : Fin n, g j * (q j - p j)) + α * InformationTheory.discreteKLDiv q p -
      ((∑ j : Fin n, g j * (mdStep α g p j - p j)) +
        α * InformationTheory.discreteKLDiv (mdStep α g p) p) =
      α * InformationTheory.discreteKLDiv q (mdStep α g p) := by
  have hp' := mem_positiveSimplexSet_iff.mp hp; have hq' := mem_probSimplexSet_iff.mp hq
  let qNext := mdStep α g p
  have hqNext : qNext ∈ positiveSimplexSet n := mdStep_mem_positiveSimplexSet α g hp
  have hqNext' := mem_positiveSimplexSet_iff.mp hqNext
  let Z := ∑ j : Fin n, p j * Real.exp (-g j / α)
  have hZ_pos := Finset.sum_pos (fun j _ ↦ mul_pos (hp'.2 j) (Real.exp_pos (-g j / α)))
    Finset.univ_nonempty
  have hlog : ∀ k : Fin n, Real.log (qNext k / p k) = -g k / α - Real.log Z := fun k ↦ by
    rw [show qNext k / p k = Real.exp (-g k / α) / Z by
      dsimp only [qNext, Z]; rw [mdStep_def, div_div, mul_comm (∑ _ : Fin n, _), ← div_div,
        mul_div_cancel_left₀ _ (hp'.2 k).ne'],
      Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
  have h3 := discreteKLDiv_three_point hq hqNext hp
  simp_rw [hlog, show ∀ k : Fin n, (q k - qNext k) * (-g k / α - Real.log Z) =
      (-1 / α) * (g k * (q k - qNext k)) - Real.log Z * (q k - qNext k) from fun _ ↦ by ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hq'.sum_eq_one, hqNext'.1.sum_eq_one, sub_self, mul_zero, sub_zero] at h3
  have hα0 : α ≠ 0 := hα.ne'
  have hdiff : (∑ j : Fin n, g j * (q j - p j)) - (∑ j : Fin n, g j * (qNext j - p j)) =
      ∑ j : Fin n, g j * (q j - qNext j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmul3 : α * (InformationTheory.discreteKLDiv q p -
      InformationTheory.discreteKLDiv q qNext - InformationTheory.discreteKLDiv qNext p) =
      -∑ k : Fin n, g k * (q k - qNext k) := by rw [h3]; field_simp
  dsimp only [qNext] at hdiff hmul3 ⊢; linarith
/-- Exact optimality of `mdStep α g p` as a minimizer of the linearized Kullback–Leibler
proximal objective over `probSimplexSet n`. -/
theorem isMinOn_mdStep {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α) (g : Fin n → ℝ)
    {p : Fin n → ℝ} (hp : p ∈ positiveSimplexSet n) :
    IsMinOn (fun q ↦ (∑ j : Fin n, g j * (q j - p j)) + α * InformationTheory.discreteKLDiv q p)
      (probSimplexSet n) (mdStep α g p) := fun q hq ↦ by
  change (∑ j : Fin n, g j * (mdStep α g p j - p j)) +
      α * InformationTheory.discreteKLDiv (mdStep α g p) p ≤
    (∑ j : Fin n, g j * (q j - p j)) + α * InformationTheory.discreteKLDiv q p
  linarith [mdStep_bregman_gap_eq hα g hp hq,
    mul_nonneg hα.le (discreteKLDiv_nonneg_simplex hq (mdStep_mem_positiveSimplexSet α g hp))]
/-- Three-point Kullback–Leibler push-back inequality for the multiplicative-weights update
`mdStep α g p` against any `q ∈ probSimplexSet n`. -/
theorem mdStep_pushBack_le {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α) (g : Fin n → ℝ)
    {p q : Fin n → ℝ} (hp : p ∈ positiveSimplexSet n) (hq : q ∈ probSimplexSet n) :
    (∑ j : Fin n, g j * (mdStep α g p j - p j)) +
        α * InformationTheory.discreteKLDiv (mdStep α g p) p ≤
      (∑ j : Fin n, g j * (q j - p j)) + α * InformationTheory.discreteKLDiv q p -
        α * InformationTheory.discreteKLDiv q (mdStep α g p) := by
  have hg_conv : ConvexOn ℝ {x : Fin n → ℝ | ∀ j, 0 ≤ x j}
      (fun x ↦ ∑ j : Fin n, g j * (x j - p j)) := by
    refine ⟨fun _ hx _ hy _ _ ha hb _ j ↦
      add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j)), fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    calc g j * (a * x j + b * y j - p j)
        = g j * (a * x j + b * y j - (a + b) * p j) := by rw [hab, one_mul]
      _ = a * (g j * (x j - p j)) + b * (g j * (y j - p j)) := by ring
  exact simplexBregmanPushBack_le hg_conv hp (mdStep_mem_positiveSimplexSet α g hp) hq
    (isMinOn_mdStep hα g hp)
/-- Online mirror descent iterate sequence initialized at the uniform distribution `k ↦ 1 / n`
and updated at each step via `mdStep` along `mdSubgrad`. -/
noncomputable def mdTraj {n : ℕ} [NeZero n] (α : ℝ) (E : Fin n → ℝ)
    (ωSeq : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => fun _ ↦ 1 / (n : ℝ)
  | t + 1 => mdStep α (mdSubgrad E (ωSeq t) (mdTraj α E ωSeq t)) (mdTraj α E ωSeq t)
theorem mdTraj_zero {n : ℕ} [NeZero n] (α : ℝ) (E : Fin n → ℝ) (ωSeq : ℕ → Fin n → ℝ) :
    mdTraj α E ωSeq 0 = fun _ ↦ 1 / (n : ℝ) := (rfl)
theorem mdTraj_succ {n : ℕ} [NeZero n] (α : ℝ) (E : Fin n → ℝ) (ωSeq : ℕ → Fin n → ℝ) (t : ℕ) :
    mdTraj α E ωSeq (t + 1) =
      mdStep α (mdSubgrad E (ωSeq t) (mdTraj α E ωSeq t)) (mdTraj α E ωSeq t) := (rfl)
/-- Every iterate `mdTraj α E ωSeq t` lies in `positiveSimplexSet n`. -/
theorem mdTraj_mem_positiveSimplexSet {n : ℕ} [NeZero n] (α : ℝ) (E : Fin n → ℝ)
    (ωSeq : ℕ → Fin n → ℝ) (t : ℕ) : mdTraj α E ωSeq t ∈ positiveSimplexSet n := by
  induction t with
  | zero =>
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    refine mem_positiveSimplexSet_iff.mpr ⟨isProbDist_iff.mpr
      ⟨fun _ ↦ div_nonneg zero_le_one hn.le, ?_⟩, fun _ ↦ div_pos zero_lt_one hn⟩
    simp only [mdTraj_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hn.ne']
  | succ t ih => rw [mdTraj_succ]; exact mdStep_mem_positiveSimplexSet α _ ih

/-- Single-step lower bound on the linearized Kullback–Leibler proximal objective:
`-(1 / (2 * α)) * ‖g‖_∞ ^ 2 ≤ ⟨g, mdStep α g p - p⟩ + α * discreteKLDiv (mdStep α g p) p`. -/
theorem mdStep_objective_ge {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α) (g : Fin n → ℝ)
    {p : Fin n → ℝ} (hp : p ∈ positiveSimplexSet n) :
    -(1 / (2 * α)) * (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |g j|)) ^ 2 ≤
      (∑ j : Fin n, g j * (mdStep α g p j - p j)) +
        α * InformationTheory.discreteKLDiv (mdStep α g p) p := by
  let q := mdStep α g p; let G := infNorm g; let L := ∑ j : Fin n, |q j - p j|
  have hq : q ∈ probSimplexSet n := mem_probSimplexSet_iff.mpr
    (mem_positiveSimplexSet_iff.mp (mdStep_mem_positiveSimplexSet α g hp)).1
  have hholder : -(G * L) ≤ ∑ j : Fin n, g j * (q j - p j) := by
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ show
        -(G * |q j - p j|) ≤ g j * (q j - p j) by
      have habs : -(g j * (q j - p j)) ≤ G * |q j - p j| := (neg_le_abs _).trans ((abs_mul _
        _).trans_le (mul_le_mul_of_nonneg_right (Finset.le_sup' (fun i ↦ |g i|)
        (Finset.mem_univ j)) (abs_nonneg _)))
      linarith
    simpa only [L, Finset.sum_neg_distrib, ← Finset.mul_sum] using hsum
  have hpinsker : (α / 2) * L ^ 2 ≤ α * InformationTheory.discreteKLDiv q p := by
    nlinarith [mul_le_mul_of_nonneg_left (sq_l1_le_two_mul_discreteKLDiv hq hp) hα.le]
  have hα0 : α ≠ 0 := hα.ne'
  have hsq : 0 ≤ (α / 2) * (L - G / α) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have hid : (α / 2) * (L - G / α) ^ 2 = (α / 2) * L ^ 2 - G * L + (1 / (2 * α)) * G ^ 2 := by
    field_simp; ring
  dsimp only [q] at hholder hpinsker; linarith
/-- Pointwise `ℓ_∞²` subgradient bound: `‖∇ f_t(p)‖_∞² ≤ 2 ‖E‖_∞² + (1 / 2) ‖Ω(t)‖_∞²`. -/
theorem sup_abs_mdSubgrad_sq_le {n : ℕ} [NeZero n] (E ωSamp p : Fin n → ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |mdSubgrad E ωSamp p j|)) ^ 2 ≤
      2 * (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |E j|)) ^ 2 +
        (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |ωSamp j|)) ^ 2 := by
  let supG := infNorm (mdSubgrad E ωSamp p); let supE := infNorm E; let supΩ := infNorm ωSamp
  have hsupG_nn : 0 ≤ supG := (abs_nonneg _).trans
    (Finset.le_sup' (fun j : Fin n ↦ |mdSubgrad E ωSamp p j|) (Finset.mem_univ 0))
  have hsupG_le : supG ≤ supE + (1 / 2 : ℝ) * supΩ := Finset.sup'_le _ _ fun j _ ↦ by
    rw [mdSubgrad_def]
    let c : ℝ := if argMaxFin (fun k : Fin n ↦ p k * ωSamp k) = j then (1 : ℝ) else 0
    have hEj : |E j| ≤ supE := Finset.le_sup' (fun i : Fin n ↦ |E i|) (Finset.mem_univ j)
    have hΩj : |ωSamp j| ≤ supΩ := Finset.le_sup' (fun i : Fin n ↦ |ωSamp i|) (Finset.mem_univ j)
    have hc : |c| ≤ 1 := by dsimp only [c]; split_ifs <;> norm_num
    have htri : |-E j + (1 / 2 : ℝ) * c * ωSamp j| ≤ |E j| + (1 / 2 : ℝ) * |ωSamp j| :=
      (abs_add_le _ _).trans (by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        nlinarith [abs_nonneg (ωSamp j)])
    dsimp only [c] at htri; linarith
  nlinarith [pow_le_pow_left₀ hsupG_nn hsupG_le 2, sq_nonneg (supE - (1 / 2 : ℝ) * supΩ)]
private lemma integrable_sup_abs_mdSubgrad_sq {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (E : Fin n → ℝ)
    {ωSamp : Fin n → Ω → ℝ} (hωm : ∀ k, Measurable (ωSamp k))
    (hΩi : Integrable (fun ω ↦ infNorm (fun j ↦ ωSamp j ω) ^ 2) μ)
    {p : Ω → Fin n → ℝ} (hpm : ∀ k, Measurable (fun ω ↦ p ω k)) :
    Integrable (fun ω ↦ infNorm (mdSubgrad E (fun k ↦ ωSamp k ω) (p ω)) ^ 2) μ := by
  have harg : Measurable fun ω ↦ argMaxFin (fun k : Fin n ↦ p ω k * ωSamp k ω) :=
    measurable_argMaxFin _ fun k ↦ (hpm k).mul (hωm k)
  have hcoord : ∀ j : Fin n, Measurable fun ω ↦ |mdSubgrad E (fun k ↦ ωSamp k ω) (p ω) j| :=
    fun j ↦ continuous_abs.measurable.comp (measurable_const.add ((measurable_const.mul
      (Measurable.ite (harg (measurableSet_singleton j)) measurable_const measurable_const)).mul
      (hωm j)))
  have hsup : Measurable fun ω ↦ infNorm (mdSubgrad E (fun k ↦ ωSamp k ω) (p ω)) := by
    convert Finset.measurable_sup' Finset.univ_nonempty fun j _ ↦ hcoord j using 1
    ext ω; simp [Finset.sup'_apply]
  refine ((integrable_const (2 * infNorm E ^ 2)).add (hΩi.const_mul (1 / 2 : ℝ))).mono'
    (hsup.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sup_abs_mdSubgrad_sq_le E (fun k ↦ ωSamp k ω) (p ω)
/-- Expected squared `ℓ_∞`-norm bound for the sample-path subgradient `mdSubgrad`:
`∫ ω, ‖mdSubgrad E (ωSamp · ω) (p ω)‖_∞ ^ 2 ∂μ ≤ 2 * ‖E‖_∞ ^ 2 +`
`(1 / 2) * ∫ ω, ‖ωSamp · ω‖_∞ ^ 2 ∂μ`. -/
theorem expected_sup_sq_mdSubgrad_le {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Fin n → ℝ)
    {ωSamp : Fin n → Ω → ℝ} (hωm : ∀ k, Measurable (ωSamp k))
    (hΩi : Integrable (fun ω ↦ (Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ |ωSamp j ω|)) ^ 2) μ)
    {p : Ω → Fin n → ℝ} (hpm : ∀ k, Measurable (fun ω ↦ p ω k)) :
    (∫ ω, (Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ |mdSubgrad E (fun k ↦ ωSamp k ω) (p ω) j|)) ^ 2 ∂μ) ≤
      2 * (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |E j|)) ^ 2 +
        (1 / 2 : ℝ) * ∫ ω, (Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ |ωSamp j ω|)) ^ 2 ∂μ := by
  let C : ℝ := 2 * infNorm E ^ 2
  have hmono := integral_mono (integrable_sup_abs_mdSubgrad_sq (μ := μ) E hωm hΩi hpm)
    ((integrable_const C).add (hΩi.const_mul (1 / 2 : ℝ)))
    fun ω ↦ sup_abs_mdSubgrad_sq_le E (fun k ↦ ωSamp k ω) (p ω)
  simpa only [Pi.add_apply, integral_add (integrable_const C) (hΩi.const_mul (1 / 2 : ℝ)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, C] using hmono

/-- Upper bound `InformationTheory.discreteKLDiv p (fun _ ↦ 1 / (n : ℝ)) ≤ Real.log n` for
every `p ∈ probSimplexSet n`. -/
theorem discreteKLDiv_uniform_le_log {n : ℕ} [NeZero n] {p : Fin n → ℝ}
    (hp : p ∈ probSimplexSet n) :
    InformationTheory.discreteKLDiv p (fun _ : Fin n ↦ 1 / (n : ℝ)) ≤ Real.log (n : ℝ) := by
  have hp' := mem_probSimplexSet_iff.mp hp
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [InformationTheory.discreteKLDiv_eq_sum]
  calc ∑ k : Fin n, p k * Real.log (p k / (1 / (n : ℝ)))
      ≤ ∑ k : Fin n, p k * Real.log (n : ℝ) := Finset.sum_le_sum fun k _ ↦ by
        rcases eq_or_lt_of_le (hp'.nonneg k) with hpk | hpk
        · simp [← hpk]
        · refine mul_le_mul_of_nonneg_left ?_ (hp'.nonneg k); rw [one_div, div_inv_eq_mul]
          exact Real.log_le_log (mul_pos hpk hn) (by nlinarith [hp'.le_one k])
    _ = Real.log (n : ℝ) := by rw [← Finset.sum_mul, hp'.sum_eq_one, one_mul]
/-- Deterministic single-step regret and Kullback–Leibler drift inequality along `mdTraj`. -/
theorem mdTraj_step_bound {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α) (E : Fin n → ℝ)
    (ωSeq : ℕ → Fin n → ℝ) {pStar : Fin n → ℝ} (hpStar : pStar ∈ probSimplexSet n) (t : ℕ) :
    -(1 / (2 * α)) * (Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ |mdSubgrad E (ωSeq t) (mdTraj α E ωSeq t) j|)) ^ 2 ≤
      mdLoss E (ωSeq t) pStar - mdLoss E (ωSeq t) (mdTraj α E ωSeq t) +
        α * InformationTheory.discreteKLDiv pStar (mdTraj α E ωSeq t) -
        α * InformationTheory.discreteKLDiv pStar (mdTraj α E ωSeq (t + 1)) := by
  let pt := mdTraj α E ωSeq t; let gt := mdSubgrad E (ωSeq t) pt
  have hpt : pt ∈ positiveSimplexSet n := mdTraj_mem_positiveSimplexSet α E ωSeq t
  have h1 := mdStep_objective_ge hα gt hpt; have h2 := mdStep_pushBack_le hα gt hpt hpStar
  have h3 := inner_mdSubgrad_sub_le E (ωSeq t) pt pStar
  rw [mdTraj_succ]; dsimp only [gt, pt] at h1 h2 h3; linarith
/-- Telescoping sample-path average loss bound over `T` iterations of `mdTraj`. -/
theorem mdTraj_telescope_bound {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α) (E : Fin n → ℝ)
    (ωSeq : ℕ → Fin n → ℝ) {pStar : Fin n → ℝ} (hpStar : pStar ∈ probSimplexSet n)
    {T : ℕ} (hT : 0 < T) :
    -(∑ t ∈ Finset.range T, (Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ |mdSubgrad E (ωSeq t) (mdTraj α E ωSeq t) j|)) ^ 2) /
        (2 * α * (T : ℝ)) - (α / (T : ℝ)) * Real.log (n : ℝ) ≤
      (∑ t ∈ Finset.range T, mdLoss E (ωSeq t) pStar) / (T : ℝ) -
        (∑ t ∈ Finset.range T, mdLoss E (ωSeq t) (mdTraj α E ωSeq t)) / (T : ℝ) := by
  let gSq := fun t ↦ infNorm (mdSubgrad E (ωSeq t) (mdTraj α E ωSeq t)) ^ 2
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
    mdTraj_step_bound hα E ωSeq hpStar t
  have htel := Finset.sum_range_sub'
    (fun t ↦ α * InformationTheory.discreteKLDiv pStar (mdTraj α E ωSeq t)) T
  have hkl0 := mul_le_mul_of_nonneg_left (discreteKLDiv_uniform_le_log (p := pStar) hpStar) hα.le
  have hklT := mul_nonneg hα.le
    (discreteKLDiv_nonneg_simplex hpStar (mdTraj_mem_positiveSimplexSet α E ωSeq T))
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hα0 : α ≠ 0 := hα.ne'; have hT0 : (T : ℝ) ≠ 0 := hTR.ne'
  have hsplit : ∑ t ∈ Finset.range T,
      (mdLoss E (ωSeq t) pStar - mdLoss E (ωSeq t) (mdTraj α E ωSeq t) +
        α * InformationTheory.discreteKLDiv pStar (mdTraj α E ωSeq t) -
        α * InformationTheory.discreteKLDiv pStar (mdTraj α E ωSeq (t + 1))) =
      (∑ t ∈ Finset.range T, (mdLoss E (ωSeq t) pStar - mdLoss E (ωSeq t) (mdTraj α E ωSeq t))) +
        ∑ t ∈ Finset.range T, (α * InformationTheory.discreteKLDiv pStar (mdTraj α E ωSeq t) -
          α * InformationTheory.discreteKLDiv pStar (mdTraj α E ωSeq (t + 1))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, Finset.sum_sub_distrib, htel, ← Finset.mul_sum] at hsum
  change -(∑ t ∈ Finset.range T, gSq t) / (2 * α * (T : ℝ)) - (α / (T : ℝ)) * Real.log (n : ℝ) ≤ _
  change -(1 / (2 * α)) * (∑ t ∈ Finset.range T, gSq t) ≤ _ at hsum; rw [mdTraj_zero] at hsum
  calc -(∑ t ∈ Finset.range T, gSq t) / (2 * α * (T : ℝ)) - (α / (T : ℝ)) * Real.log (n : ℝ)
      = (-(1 / (2 * α)) * (∑ t ∈ Finset.range T, gSq t) - α * Real.log (n : ℝ)) / (T : ℝ) := by
          field_simp
    _ ≤ ((∑ t ∈ Finset.range T, mdLoss E (ωSeq t) pStar) -
          (∑ t ∈ Finset.range T, mdLoss E (ωSeq t) (mdTraj α E ωSeq t))) / (T : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hTR.le
    _ = _ := sub_div _ _ _
private lemma mdTraj_eq_of_lt {n : ℕ} [NeZero n] (α : ℝ) (E : Fin n → ℝ)
    {ωSeq₁ ωSeq₂ : ℕ → Fin n → ℝ} (t : ℕ) (h : ∀ s < t, ωSeq₁ s = ωSeq₂ s) :
    mdTraj α E ωSeq₁ t = mdTraj α E ωSeq₂ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [mdTraj_succ, mdTraj_succ, ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs),
      h t (Nat.lt_succ_self t)]
private lemma measurable_mdTraj_prefix {n : ℕ} [NeZero n] (α : ℝ) (E : Fin n → ℝ) (t : ℕ) :
    Measurable fun v : Fin t → Fin n → ℝ ↦
      mdTraj α E (fun s j ↦ if hs : s < t then v ⟨s, hs⟩ j else 0) t := by
  let extSeq (v : Fin t → Fin n → ℝ) (s : ℕ) (j : Fin n) : ℝ :=
    if hs : s < t then v ⟨s, hs⟩ j else 0
  suffices h : ∀ m ≤ t, Measurable fun v : Fin t → Fin n → ℝ ↦ mdTraj α E (extSeq v) m from
    h t le_rfl
  intro m hm; induction m with
  | zero => simp only [mdTraj_zero]; exact measurable_const
  | succ m ih =>
    have hmt : m < t := Nat.lt_of_succ_le hm
    have hprev : ∀ k : Fin n, Measurable fun v ↦ mdTraj α E (extSeq v) m k :=
      fun k ↦ (measurable_pi_apply k).comp (ih hmt.le)
    have hωm : ∀ k : Fin n, Measurable fun v ↦ extSeq v m k := fun k ↦ by
      rw [show (fun v ↦ extSeq v m k) = fun v : Fin t → Fin n → ℝ ↦ v ⟨m, hmt⟩ k by
        ext v; dsimp only [extSeq]; split_ifs; rfl]
      exact (measurable_pi_apply k).comp (measurable_pi_apply (⟨m, hmt⟩ : Fin t))
    have harg : Measurable fun v ↦ argMaxFin fun k ↦ mdTraj α E (extSeq v) m k * extSeq v m k :=
      measurable_argMaxFin _ fun k ↦ (hprev k).mul (hωm k)
    have hwt : ∀ k : Fin n, Measurable fun v ↦ mdTraj α E (extSeq v) m k *
        Real.exp (-mdSubgrad E (extSeq v m) (mdTraj α E (extSeq v) m) k / α) :=
      fun k ↦ (hprev k).mul (((measurable_const.add ((measurable_const.mul (Measurable.ite
        (harg (measurableSet_singleton k)) measurable_const measurable_const)).mul
        (hωm k))).neg.div_const α).exp)
    refine Measurable.of_eval fun k ↦ ?_; simp only [mdTraj_succ, mdStep_def]
    exact (hwt k).div (Finset.measurable_sum Finset.univ fun j _ ↦ hwt j)
private lemma measurable_mdTraj {n : ℕ} [NeZero n] {ΩT : Type*} [MeasurableSpace ΩT]
    (α : ℝ) (E : Fin n → ℝ) {ωSeq : ℕ → Fin n → ΩT → ℝ} (hωm : ∀ t k, Measurable (ωSeq t k))
    (t : ℕ) : Measurable fun ω : ΩT ↦ mdTraj α E (fun s j ↦ ωSeq s j ω) t := by
  rw [show (fun ω : ΩT ↦ mdTraj α E (fun s j ↦ ωSeq s j ω) t) =
      (fun v : Fin t → Fin n → ℝ ↦ mdTraj α E (fun s j ↦ if hs : s < t then v ⟨s, hs⟩ j else 0) t) ∘
      (fun ω : ΩT ↦ fun (s : Fin t) (j : Fin n) ↦ ωSeq s.1 j ω) by
    ext ω j; exact congr_fun (mdTraj_eq_of_lt α E t fun s hs ↦ by ext i; split_ifs; rfl) j]
  exact (measurable_mdTraj_prefix α E t).comp
    (Measurable.of_eval fun s ↦ Measurable.of_eval fun j ↦ hωm s.1 j)
private lemma map_step_pair_eq_prod {n : ℕ} [NeZero n] {ΩT : Type*} [MeasurableSpace ΩT]
    {μT : Measure ΩT} [IsProbabilityMeasure μT] (α : ℝ) (E : Fin n → ℝ)
    {ωSeq : ℕ → Fin n → ΩT → ℝ} (hωm : ∀ t k, Measurable (ωSeq t k))
    (hIndep : ∀ t : ℕ, IndepFun (fun ω j ↦ ωSeq t j ω)
      (fun ω (s : Fin t) (j : Fin n) ↦ ωSeq s.1 j ω) μT) (t : ℕ) :
    μT.map (fun ω ↦ (fun j ↦ ωSeq t j ω, mdTraj α E (fun s j ↦ ωSeq s j ω) t)) =
      (μT.map fun ω j ↦ ωSeq t j ω).prod
        (μT.map fun ω ↦ mdTraj α E (fun s j ↦ ωSeq s j ω) t) := by
  have hind := (hIndep t).comp measurable_id (measurable_mdTraj_prefix α E t)
  simp only [Function.id_comp] at hind
  rw [show (fun v : Fin t → Fin n → ℝ ↦
      mdTraj α E (fun s j ↦ if hs : s < t then v ⟨s, hs⟩ j else 0) t) ∘
      (fun ω (s : Fin t) (j : Fin n) ↦ ωSeq s.1 j ω) =
      fun ω ↦ mdTraj α E (fun s j ↦ ωSeq s j ω) t by
    ext ω j; exact (congr_fun (mdTraj_eq_of_lt α E t fun s hs ↦ by ext i; split_ifs; rfl) j).symm]
    at hind
  exact hind.map_prod_eq_prod_map_map (Measurable.of_eval fun j ↦ hωm t j).aemeasurable
    (measurable_mdTraj α E hωm t).aemeasurable
private lemma measurable_worstCaseOmega_vec {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) {W : Fin n → Ω → ℝ} (hWm : ∀ k, Measurable (W k))
    (z : P.AB → ℝ) : Measurable fun ω : Ω ↦ fun j : Fin n ↦ worstCaseOmega P μ W z j ω := by
  refine Measurable.of_eval fun j ↦ ?_; rw [funext (worstCaseOmega_def P μ W z j)]
  by_cases hjA : j ∈ P.A <;> by_cases hjB : j ∈ P.B <;>
    simp only [hjA, hjB, ↓reduceIte, measurable_const, hWm j]
private lemma integrable_worstCaseOmega_coord {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ]
    {W : Fin n → Ω → ℝ} (hWi : ∀ k, Integrable (W k) μ) (z : P.AB → ℝ) (k : Fin n) :
    Integrable (worstCaseOmega P μ W z k) μ := by
  rw [funext (worstCaseOmega_def P μ W z k)]
  by_cases hkA : k ∈ P.A <;> by_cases hkB : k ∈ P.B <;>
    simp only [hkA, hkB, ↓reduceIte, integrable_const, hWi k]
private lemma measurable_sup_abs_sq {n : ℕ} [NeZero n] :
    Measurable fun x : Fin n → ℝ ↦ infNorm x ^ 2 := by
  let f : Fin n → (Fin n → ℝ) → ℝ := fun j x ↦ |x j|
  have hm1 : Measurable fun x : Fin n → ℝ ↦ supFin (fun j ↦ f j x) := by
    convert Finset.measurable_sup' Finset.univ_nonempty (f := f)
      fun j _ ↦ continuous_abs.measurable.comp (measurable_pi_apply j) using 1
    ext x; simp [Finset.sup'_apply]
  exact hm1.pow_const 2
private lemma measurable_mdLoss_uncurry {n : ℕ} [NeZero n] (E : Fin n → ℝ) :
    Measurable fun xy : (Fin n → ℝ) × (Fin n → ℝ) ↦ mdLoss E xy.1 xy.2 := by
  have hlin : Measurable fun xy : (Fin n → ℝ) × (Fin n → ℝ) ↦ -∑ k : Fin n, xy.2 k * E k :=
    (Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).comp measurable_snd).mul measurable_const).neg
  let f : Fin n → (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun k xy ↦ xy.2 k * xy.1 k
  have hsup : Measurable fun xy : (Fin n → ℝ) × (Fin n → ℝ) ↦ supFin (fun k ↦ f k xy) := by
    convert Finset.measurable_sup' Finset.univ_nonempty (f := f) fun k _ ↦
      ((measurable_pi_apply k).comp measurable_snd).mul
        ((measurable_pi_apply k).comp measurable_fst) using 1
    ext xy; simp [Finset.sup'_apply]
  exact hlin.add (measurable_const.mul hsup)
private lemma abs_sup_mul_le_sum_abs {n : ℕ} [NeZero n] (x y : Fin n → ℝ)
    (hy : y ∈ probSimplexSet n) : |supFin (fun k : Fin n ↦ y k * x k)| ≤ ∑ k : Fin n, |x k| := by
  have hy' := mem_probSimplexSet_iff.mp hy
  have hy1 : ∀ k : Fin n, |y k| ≤ 1 := fun k ↦ by
    rw [abs_of_nonneg (hy'.nonneg k)]; exact hy'.le_one k
  rw [abs_le]; refine ⟨?_, Finset.sup'_le _ _ fun k _ ↦ ?_⟩
  · have h0 := Finset.le_sup' (fun k : Fin n ↦ y k * x k) (Finset.mem_univ (0 : Fin n))
    have h1 : -(y 0 * x 0) ≤ |x 0| := (neg_le_abs _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_right (hy1 0) (abs_nonneg _)).trans_eq (one_mul _)))
    linarith [Finset.single_le_sum (fun k _ ↦ abs_nonneg (x k)) (Finset.mem_univ (0 : Fin n))]
  · exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (((mul_le_mul_of_nonneg_right (hy1 k) (abs_nonneg _)).trans_eq (one_mul _)).trans
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ k))))
private lemma abs_mdLoss_le_of_probSimplex {n : ℕ} [NeZero n] (E x y : Fin n → ℝ)
    (hy : y ∈ probSimplexSet n) :
    |mdLoss E x y| ≤ (∑ k : Fin n, |E k|) + (1 / 2 : ℝ) * ∑ k : Fin n, |x k| := by
  have hy' := mem_probSimplexSet_iff.mp hy; rw [mdLoss_def]; change |-∑ k : Fin n, y k * E k +
    (1 / 2 : ℝ) * supFin (fun k : Fin n ↦ y k * x k)| ≤ _
  have hlin_le : |-∑ k : Fin n, y k * E k| ≤ ∑ k : Fin n, |E k| := by
    rw [abs_neg]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hy'.nonneg k)]; nlinarith [hy'.le_one k, abs_nonneg (E k)]
  have htri := (abs_add_le (-∑ k : Fin n, y k * E k)
    ((1 / 2 : ℝ) * supFin (fun k : Fin n ↦ y k * x k))).trans_eq (by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
  linarith [abs_sup_mul_le_sum_abs x y hy]
private lemma integrable_mdLoss_prod_of_probSimplex {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {ΩT : Type*} [MeasurableSpace ΩT] (P : ResourcePartition n)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Fin n → Ω → ℝ} (hWm : ∀ k, Measurable (W k))
    (hWi : ∀ k, Integrable (W k) μ) (z : P.AB → ℝ) (ν : Measure ΩT) [IsProbabilityMeasure ν]
    {Y : ΩT → Fin n → ℝ} (hYm : Measurable Y) (hY_prob : ∀ ω, Y ω ∈ probSimplexSet n) :
    Integrable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) ↦ mdLoss (condMeanReward P μ W z) xy.1 xy.2)
      ((μ.map fun ω j ↦ worstCaseOmega P μ W z j ω).prod (ν.map Y)) := by
  let X : Ω → Fin n → ℝ := fun ω j ↦ worstCaseOmega P μ W z j ω
  have hXm : Measurable X := measurable_worstCaseOmega_vec P μ hWm z
  change Integrable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) ↦ mdLoss (condMeanReward P μ W z) xy.1 xy.2)
    ((μ.map X).prod (ν.map Y)); rw [Measure.map_prod_map μ ν hXm hYm]
  refine (integrable_map_measure (measurable_mdLoss_uncurry _).aestronglyMeasurable
    (hXm.prodMap hYm).aemeasurable).2 (((integrable_const
      (∑ k : Fin n, |condMeanReward P μ W z k|)).add ((integrable_finsetSum Finset.univ fun k _ ↦
        (integrable_worstCaseOmega_coord P μ hWi z k).abs.comp_fst ν).const_mul (1 / 2 : ℝ))).mono'
      ((measurable_mdLoss_uncurry _).comp (hXm.prodMap hYm)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_))
  rw [Real.norm_eq_abs]; exact abs_mdLoss_le_of_probSimplex _ _ _ (hY_prob p.2)
private lemma integral_mdLoss_map_worstCaseOmega {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ] (hA : P.A = ∅)
    {W : Fin n → Ω → ℝ} (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    (z : P.AB → ℝ) {y : Fin n → ℝ} (hy : y ∈ probSimplexSet n) :
    (∫ x : Fin n → ℝ, mdLoss (condMeanReward P μ W z) x y
        ∂(μ.map fun ω j ↦ worstCaseOmega P μ W z j ω)) = -worstCaseObj P μ W z y := by
  let E := condMeanReward P μ W z
  have hm : Measurable fun x : Fin n → ℝ ↦ mdLoss E x y :=
    (measurable_mdLoss_uncurry E).comp (measurable_id.prodMk measurable_const)
  rw [integral_map (measurable_worstCaseOmega_vec P μ hWm z).aemeasurable hm.aestronglyMeasurable]
  have hAc : P.Ac = Finset.univ := by have hu := P.union_A_Ac; rwa [hA, Finset.empty_union] at hu
  have hint_sup : Integrable (fun ω ↦ supFin (fun k : Fin n ↦ y k * worstCaseOmega P μ W z k ω))
      μ := by
    let f : Fin n → Ω → ℝ := fun k ω ↦ y k * worstCaseOmega P μ W z k ω
    have hm_sup : Measurable fun ω ↦ supFin (fun k ↦ f k ω) := by
      convert Finset.measurable_sup' Finset.univ_nonempty (f := f) fun k _ ↦
        measurable_const.mul ((measurable_pi_apply k).comp
          (measurable_worstCaseOmega_vec P μ hWm z)) using 1
      ext ω; simp [Finset.sup'_apply]
    refine (integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_worstCaseOmega_coord P μ hWi z k).abs).mono' hm_sup.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_sup_mul_le_sum_abs (fun k ↦ worstCaseOmega P μ W z k ω) y hy
  simp_rw [mdLoss_def]
  rw [integral_add (integrable_const _) (hint_sup.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, worstCaseObj_def,
    hA, hAc, Finset.sum_empty, zero_add]
  have hsum : ∑ k : Fin n, y k * E k = ∑ k : Fin n, E k * y k :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsup : (∫ ω, supFin (fun k : Fin n ↦ y k * worstCaseOmega P μ W z k ω) ∂μ) =
      ∫ ω, supFin (fun j : Fin n ↦ worstCaseOmega P μ W z j ω * y j) ∂μ := by
    congr 1; ext ω; simp_rw [mul_comm]
  change -∑ k : Fin n, y k * E k +
      (1 / 2 : ℝ) * ∫ ω, supFin (fun k : Fin n ↦ y k * worstCaseOmega P μ W z k ω) ∂μ =
    -(∑ k : Fin n, E k * y k -
      (1 / 2 : ℝ) * ∫ ω, supFin (fun j : Fin n ↦ worstCaseOmega P μ W z j ω * y j) ∂μ)
  rw [hsum, hsup]; ring
private lemma continuous_worstCaseObj {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω) (hWm : ∀ k, Measurable (W k))
    (hWi : ∀ k, Integrable (W k) μ) {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) :
    Continuous (worstCaseObj P μ W z) := by
  rw [Metric.continuous_iff]; intro x ε hε
  let M : ℝ := (3 / 2 : ℝ) * ((P.A.card : ℝ) + ∑ j ∈ P.Ac, condMeanReward P μ W z j) + 1
  have hM : 0 < M := by
    have hE := Finset.sum_nonneg fun j (_ : j ∈ P.Ac) ↦ condMeanReward_nonneg P μ hW hz j
    positivity
  refine ⟨ε / M, div_pos hε hM, fun y hy ↦ ?_⟩; rw [dist_pi_lt_iff (div_pos hε hM)] at hy
  have hlip := abs_worstCaseObj_sub_le P μ hW hWm hWi hz y x; rw [Real.dist_eq]
  have hA : ∑ j ∈ P.A, |y j - x j| ≤ (P.A.card : ℝ) * (ε / M) :=
    (Finset.sum_le_sum fun j _ ↦ by simpa [Real.dist_eq] using (hy j).le).trans_eq (by simp)
  have hAc : ∑ j ∈ P.Ac, condMeanReward P μ W z j * |y j - x j| ≤
      (∑ j ∈ P.Ac, condMeanReward P μ W z j) * (ε / M) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hy j).le)
        (condMeanReward_nonneg P μ hW hz j)
  have hbound : (3 / 2 : ℝ) * ∑ j ∈ P.A, |y j - x j| +
      (3 / 2 : ℝ) * ∑ j ∈ P.Ac, condMeanReward P μ W z j * |y j - x j| ≤ (M - 1) * (ε / M) := by
    dsimp only [M]; nlinarith
  have hlt : (M - 1) * (ε / M) < ε := by rw [mul_div_assoc', div_lt_iff₀ hM]; nlinarith
  linarith
private lemma integrable_worstCaseObj_comp {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {ΩT : Type*} [MeasurableSpace ΩT] (P : ResourcePartition n)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hA : P.A = ∅) {W : Fin n → Ω → ℝ}
    (hW : ∀ k ω, 0 ≤ W k ω) (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k) (ν : Measure ΩT) [IsProbabilityMeasure ν]
    {Y : ΩT → Fin n → ℝ} (hYm : Measurable Y) (hY_prob : ∀ ω, Y ω ∈ probSimplexSet n) :
    Integrable (fun ω : ΩT ↦ worstCaseObj P μ W z (Y ω)) ν := by
  let B : ℝ := (3 / 2 : ℝ) * ∑ j : Fin n, condMeanReward P μ W z j
  have hAc : P.Ac = Finset.univ := by have hu := P.union_A_Ac; rwa [hA, Finset.empty_union] at hu
  have h0 : worstCaseObj P μ W z 0 = 0 := by simp [worstCaseObj_def]
  refine (integrable_const B).mono'
    ((continuous_worstCaseObj P μ hW hWm hWi hz).measurable.comp hYm).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have hy' := mem_probSimplexSet_iff.mp (hY_prob ω); rw [Real.norm_eq_abs]
  have hlip := abs_worstCaseObj_sub_le P μ hW hWm hWi hz (Y ω) 0
  rw [h0, sub_zero, hA, hAc, Finset.sum_empty, mul_zero, zero_add] at hlip
  refine hlip.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num))
  simp only [Pi.zero_apply, sub_zero, abs_of_nonneg (hy'.nonneg j)]
  exact mul_le_of_le_one_right (condMeanReward_nonneg P μ hW hz j) (hy'.le_one j)
private lemma concaveOn_avg_le {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hconc : ConcaveOn ℝ Set.univ f) (x : ℕ → Fin n → ℝ) {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T, f (x t)) / (T : ℝ) ≤ f ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 0 < m + 1 := Nat.succ_pos m
    have hk : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
    have hk1 : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    let a : ℝ := ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ); let b : ℝ := 1 / ((m + 1 + 1 : ℕ) : ℝ)
    have hab : a + b = 1 := by dsimp only [a, b]; push_cast; field_simp
    let avgPrev : Fin n → ℝ := (1 / ((m + 1 : ℕ) : ℝ)) • ∑ t ∈ Finset.range (m + 1), x t
    have hk0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := hk.ne'; have hk10 : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := hk1.ne'
    have hcomb : a • avgPrev + b • x (m + 1) =
        (1 / ((m + 1 + 1 : ℕ) : ℝ)) • ∑ t ∈ Finset.range (m + 1 + 1), x t := by
      ext j; simp only [avgPrev, a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_range_succ, Finset.sum_apply]; field_simp
    have hstep := hconc.2 (Set.mem_univ avgPrev) (Set.mem_univ (x (m + 1)))
      (div_nonneg hk.le hk1.le) (div_nonneg zero_le_one hk1.le) hab
    simp only [smul_eq_mul] at hstep; rw [hcomb] at hstep
    have hih := mul_le_mul_of_nonneg_left (ih hm1) (div_nonneg hk.le hk1.le)
    rw [Finset.sum_range_succ, show ((∑ t ∈ Finset.range (m + 1), f (x t)) + f (x (m + 1))) /
        ((m + 1 + 1 : ℕ) : ℝ) = a * ((∑ t ∈ Finset.range (m + 1), f (x t)) / ((m + 1 : ℕ) : ℝ)) +
        b * f (x (m + 1)) by dsimp only [a, b]; field_simp]
    linarith
private lemma measurableSet_probSimplexSet (n : ℕ) : MeasurableSet (probSimplexSet n) := by
  rw [show probSimplexSet n =
      (⋂ k : Fin n, {y : Fin n → ℝ | 0 ≤ y k}) ∩ {y : Fin n → ℝ | ∑ k : Fin n, y k = 1} by
    ext y; simp [isProbDist_iff]]
  exact (MeasurableSet.iInter fun k ↦ measurableSet_le measurable_const
    (measurable_pi_apply k)).inter (measurableSet_eq_fun
      (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k) measurable_const)

/-- Square-integrability of `sup_j |worstCaseOmega P μ W z j ω| ^ 2` when each reward
coordinate `W k` is measurable and square-integrable under a finite measure `μ`. -/
theorem integrable_sup_abs_worstCaseOmega_sq {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (P : ResourcePartition n) (μ : Measure Ω) [IsFiniteMeasure μ] {W : Fin n → Ω → ℝ}
    (hWm : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    (z : P.AB → ℝ) :
    Integrable (fun ω ↦ (Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|)) ^ 2) μ := by
  have hm : Measurable fun ω ↦ (Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|)) ^ 2 :=
    measurable_sup_abs_sq.comp (measurable_worstCaseOmega_vec P μ hWm z)
  have hcoord : ∀ j : Fin n, Integrable (fun ω ↦ worstCaseOmega P μ W z j ω ^ 2) μ := by
    intro j
    have hj_part : j ∈ P.A ∨ j ∈ P.B ∨ j ∈ P.C ∪ P.AB := by
      have hj : j ∈ P.A ∪ P.B ∪ P.C ∪ P.AB := by
        rw [P.union_eq_univ]; exact Finset.mem_univ j
      simpa only [Finset.mem_union, or_assoc] using hj
    rcases hj_part with hjA | hjB | hjCAB
    · simp_rw [worstCaseOmega_of_mem_A P μ W z hjA]; exact integrable_const _
    · simp_rw [worstCaseOmega_of_mem_B P μ W z hjB]; exact hW_sq j
    · simp_rw [worstCaseOmega_of_mem_CAB P μ W z hjCAB]; exact integrable_const _
  refine (integrable_finsetSum Finset.univ fun j _ ↦ hcoord j).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  let j₀ : Fin n := argMaxFin fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|) = |worstCaseOmega P μ W z j₀ ω| :=
    le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦
        le_apply_argMaxFin (fun i : Fin n ↦ |worstCaseOmega P μ W z i ω|) j)
      (Finset.le_sup' (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|) (Finset.mem_univ j₀))
  rw [hsup_eq, sq_abs]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (worstCaseOmega P μ W z j ω))
    (Finset.mem_univ j₀)

/-- Expected worst-case objective guarantee for time-averaged online mirror descent when
`P.A = ∅`, step size `0 < α`, and i.i.d. samples `ωSeq t` are distributed as
`worstCaseOmega P μ W z`. -/
theorem mdTraj_avg_worstCaseObj_ge {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {ΩT : Type*} [MeasurableSpace ΩT]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA : P.A = ∅) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (hΩ2 : Integrable (fun ω ↦ (Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|)) ^ 2) μ)
    (μT : Measure ΩT) [IsProbabilityMeasure μT]
    {ωSeq : ℕ → Fin n → ΩT → ℝ} (hωm : ∀ t k, Measurable (ωSeq t k))
    (hDist : ∀ t : ℕ, μT.map (fun ω j ↦ ωSeq t j ω) =
      μ.map (fun ω j ↦ worstCaseOmega P μ W z j ω))
    (hIndep : ∀ t : ℕ, IndepFun (fun ω j ↦ ωSeq t j ω)
      (fun ω (s : Fin t) (j : Fin n) ↦ ωSeq s.1 j ω) μT)
    {α : ℝ} (hα : 0 < α) {pStar : Fin n → ℝ} (hpStar : pStar ∈ probSimplexSet n)
    {T : ℕ} (hT : 0 < T) :
    -(2 * (Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ |condMeanReward P μ W z j|)) ^ 2 +
        (1 / 2 : ℝ) * ∫ ω, (Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|)) ^ 2 ∂μ) / (2 * α) -
      (α / (T : ℝ)) * Real.log (n : ℝ) ≤
      (∫ ω, worstCaseObj P μ W z
        ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T,
          mdTraj α (condMeanReward P μ W z) (fun s j ↦ ωSeq s j ω) t) ∂μT) -
      worstCaseObj P μ W z pStar := by
  let E := condMeanReward P μ W z
  let C : ℝ := 2 * infNorm E ^ 2 + (1 / 2 : ℝ) * ∫ ω, infNorm (worstCaseOmega P μ W z · ω) ^ 2 ∂μ
  let X : ℕ → ΩT → Fin n → ℝ := fun t ω j ↦ ωSeq t j ω
  let Y : ℕ → ΩT → Fin n → ℝ := fun t ω ↦ mdTraj α E (fun s j ↦ ωSeq s j ω) t
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hXm : ∀ t, Measurable (X t) := fun t ↦ Measurable.of_eval fun j ↦ hωm t j
  have hYm : ∀ t, Measurable (Y t) := fun t ↦ measurable_mdTraj α E hωm t
  have hY_prob : ∀ t ω, Y t ω ∈ probSimplexSet n := fun t ω ↦ mem_probSimplexSet_iff.mpr
    (mem_positiveSimplexSet_iff.mp (mdTraj_mem_positiveSimplexSet α E (fun s j ↦ ωSeq s j ω) t)).1
  have hΩ2_T : ∀ t, Integrable (fun ω ↦ infNorm (X t ω) ^ 2) μT := fun t ↦ by
    have hmap := (integrable_map_measure measurable_sup_abs_sq.aestronglyMeasurable
      (measurable_worstCaseOmega_vec P μ hWm z).aemeasurable).2 hΩ2
    rw [← hDist t] at hmap
    exact (integrable_map_measure measurable_sup_abs_sq.aestronglyMeasurable
      (hXm t).aemeasurable).1 hmap
  have hΩ2_eq : ∀ t, (∫ ω, infNorm (X t ω) ^ 2 ∂μT) =
      ∫ ω, infNorm (worstCaseOmega P μ W z · ω) ^ 2 ∂μ := fun t ↦ by
    rw [← integral_map (hXm t).aemeasurable measurable_sup_abs_sq.aestronglyMeasurable, hDist t,
      integral_map (measurable_worstCaseOmega_vec P μ hWm z).aemeasurable
        measurable_sup_abs_sq.aestronglyMeasurable]
  have hgrad_int : ∀ t, Integrable (fun ω ↦ infNorm (mdSubgrad E (X t ω) (Y t ω)) ^ 2) μT :=
    fun t ↦ integrable_sup_abs_mdSubgrad_sq E (fun k ↦ hωm t k) (hΩ2_T t)
      (fun k ↦ (measurable_pi_apply k).comp (hYm t))
  have hgrad_exp : ∀ t, (∫ ω, infNorm (mdSubgrad E (X t ω) (Y t ω)) ^ 2 ∂μT) ≤ C := fun t ↦ by
    have h := expected_sup_sq_mdSubgrad_le μT E (fun k ↦ hωm t k) (hΩ2_T t)
      (fun k ↦ (measurable_pi_apply k).comp (hYm t)); rwa [hΩ2_eq t] at h
  have hm_star : Measurable fun x : Fin n → ℝ ↦ mdLoss E x pStar :=
    (measurable_mdLoss_uncurry E).comp (measurable_id.prodMk measurable_const)
  have hloss_star_int : ∀ t, Integrable (fun ω ↦ mdLoss E (X t ω) pStar) μT := fun t ↦ by
    have hmap : Integrable (fun x : Fin n → ℝ ↦ mdLoss E x pStar)
        (μ.map fun ω j ↦ worstCaseOmega P μ W z j ω) := by
      refine ((integrable_const (∑ k : Fin n, |E k|)).add ((integrable_finsetSum Finset.univ
        fun k _ ↦ (integrable_map_measure (continuous_abs.measurable.comp
          (measurable_pi_apply k)).aestronglyMeasurable
          (measurable_worstCaseOmega_vec P μ hWm z).aemeasurable).2
          (integrable_worstCaseOmega_coord P μ hWi z k).abs).const_mul (1 / 2 : ℝ))).mono'
        hm_star.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]; exact abs_mdLoss_le_of_probSimplex E x pStar hpStar
    rw [← hDist t] at hmap
    exact (integrable_map_measure hm_star.aestronglyMeasurable (hXm t).aemeasurable).1 hmap
  have hloss_star_exp : ∀ t, (∫ ω, mdLoss E (X t ω) pStar ∂μT) = -worstCaseObj P μ W z pStar :=
    fun t ↦ by rw [← integral_map (hXm t).aemeasurable hm_star.aestronglyMeasurable, hDist t]
               exact integral_mdLoss_map_worstCaseOmega P μ hA hWm hWi z hpStar
  have hloss_traj_int : ∀ t, Integrable (fun ω ↦ mdLoss E (X t ω) (Y t ω)) μT := fun t ↦ by
    have hint_prod := integrable_mdLoss_prod_of_probSimplex P μ hWm hWi z μT (hYm t) (hY_prob t)
    rw [← hDist t, ← map_step_pair_eq_prod α E hωm hIndep t] at hint_prod
    exact (integrable_map_measure (measurable_mdLoss_uncurry E).aestronglyMeasurable
      ((hXm t).prodMk (hYm t)).aemeasurable).1 hint_prod
  have hloss_traj_exp : ∀ t,
      (∫ ω, mdLoss E (X t ω) (Y t ω) ∂μT) = -∫ ω, worstCaseObj P μ W z (Y t ω) ∂μT := fun t ↦ by
    have hint_prod := integrable_mdLoss_prod_of_probSimplex P μ hWm hWi z μT (hYm t) (hY_prob t)
    rw [← hDist t] at hint_prod; rw [← integral_map ((hXm t).prodMk (hYm t)).aemeasurable
      (measurable_mdLoss_uncurry E).aestronglyMeasurable,
      map_step_pair_eq_prod α E hωm hIndep t, integral_prod_symm _ hint_prod]
    have hae : ∀ᵐ y ∂(μT.map (Y t)), y ∈ probSimplexSet n := by
      rw [ae_map_iff (p := fun y ↦ y ∈ probSimplexSet n) (hYm t).aemeasurable
        (measurableSet_probSimplexSet n)]; exact ae_of_all μT (hY_prob t)
    have hinner : (fun y ↦ ∫ x, mdLoss E x y ∂(μT.map (X t))) =ᵐ[μT.map (Y t)]
        fun y ↦ -worstCaseObj P μ W z y := by
      filter_upwards [hae] with y hy; rw [hDist t]
      exact integral_mdLoss_map_worstCaseOmega P μ hA hWm hWi z hy
    rw [integral_congr_ae hinner, integral_neg, integral_map (hYm t).aemeasurable
      (continuous_worstCaseObj P μ hW hWm hWi hz).measurable.aestronglyMeasurable]
  have h1_int : Integrable (fun ω ↦ -(∑ t ∈ Finset.range T,
      infNorm (mdSubgrad E (X t ω) (Y t ω)) ^ 2) / (2 * α * (T : ℝ))) μT :=
    (integrable_finsetSum (Finset.range T) fun t _ ↦ hgrad_int t).neg.div_const _
  have h2_int : Integrable (fun _ : ΩT ↦ (α / (T : ℝ)) * Real.log (n : ℝ)) μT := integrable_const _
  have h3_int : Integrable (fun ω ↦ (∑ t ∈ Finset.range T, mdLoss E (X t ω) pStar) / (T : ℝ)) μT :=
    (integrable_finsetSum (Finset.range T) fun t _ ↦ hloss_star_int t).div_const _
  have h4_int : Integrable (fun ω ↦
      (∑ t ∈ Finset.range T, mdLoss E (X t ω) (Y t ω)) / (T : ℝ)) μT :=
    (integrable_finsetSum (Finset.range T) fun t _ ↦ hloss_traj_int t).div_const _
  have hm := integral_mono (h1_int.sub h2_int) (h3_int.sub h4_int)
    fun ω ↦ mdTraj_telescope_bound hα E (fun s j ↦ ωSeq s j ω) hpStar hT
  simp only [Pi.sub_apply] at hm
  rw [integral_sub h1_int h2_int, integral_sub h3_int h4_int,
    integral_div, integral_neg, integral_finsetSum (Finset.range T) fun t _ ↦ hgrad_int t,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_div, integral_finsetSum (Finset.range T) fun t _ ↦ hloss_star_int t,
    integral_div, integral_finsetSum (Finset.range T) fun t _ ↦ hloss_traj_int t] at hm
  simp_rw [hloss_star_exp, hloss_traj_exp] at hm
  have hsum_star : (∑ _ ∈ Finset.range T, -worstCaseObj P μ W z pStar) / (T : ℝ) =
      -worstCaseObj P μ W z pStar := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hTR.ne']
  have hsum_grad : (∑ t ∈ Finset.range T, ∫ ω, infNorm (mdSubgrad E (X t ω) (Y t ω)) ^ 2 ∂μT) ≤
      (T : ℝ) * C := (Finset.sum_le_sum fun t _ ↦ hgrad_exp t).trans_eq (by simp)
  have hgrad_div : -C / (2 * α) ≤ -(∑ t ∈ Finset.range T,
      ∫ ω, infNorm (mdSubgrad E (X t ω) (Y t ω)) ^ 2 ∂μT) / (2 * α * (T : ℝ)) := by
    have hα0 : α ≠ 0 := hα.ne'; have hT0 : (T : ℝ) ≠ 0 := hTR.ne'
    have h1 := div_le_div_of_nonneg_right (neg_le_neg hsum_grad)
      (by positivity : 0 ≤ 2 * α * (T : ℝ))
    have h2 : -((T : ℝ) * C) / (2 * α * (T : ℝ)) = -C / (2 * α) := by field_simp
    linarith
  have havg_prob : ∀ ω, ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, Y t ω) ∈ probSimplexSet n :=
    fun ω ↦ mem_probSimplexSet_iff.mpr (isProbDist_iff.mpr ⟨fun j ↦ by
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun t _ ↦ (mem_probSimplexSet_iff.mp (hY_prob t ω)).nonneg j), by
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_comm (s := Finset.univ) (t := Finset.range T)]
      simp_rw [fun t ↦ (mem_probSimplexSet_iff.mp (hY_prob t ω)).sum_eq_one]
      simp [inv_mul_cancel₀ hTR.ne']⟩)
  have hjensen := integral_mono
    ((integrable_finsetSum (Finset.range T) fun t _ ↦
      integrable_worstCaseObj_comp P μ hA hW hWm hWi hz μT (hYm t) (hY_prob t)).div_const (T : ℝ))
    (integrable_worstCaseObj_comp P μ hA hW hWm hWi hz μT
      ((Finset.measurable_sum (Finset.range T) fun t _ ↦ hYm t).const_smul (1 / (T : ℝ)))
      havg_prob)
    fun ω ↦ concaveOn_avg_le (concaveOn_worstCaseObj P μ hWm hWi z) (fun t ↦ Y t ω) hT
  rw [integral_div, integral_finsetSum (Finset.range T) fun t _ ↦
    integrable_worstCaseObj_comp P μ hA hW hWm hWi hz μT (hYm t) (hY_prob t)] at hjensen
  have hsum_neg : (∑ t ∈ Finset.range T, -∫ ω, worstCaseObj P μ W z (Y t ω) ∂μT) / (T : ℝ) =
      -((∑ t ∈ Finset.range T, ∫ ω, worstCaseObj P μ W z (Y t ω) ∂μT) / (T : ℝ)) := by
    rw [Finset.sum_neg_distrib, neg_div]
  rw [hsum_star, hsum_neg] at hm; change -C / (2 * α) ≤ _ at hgrad_div
  change _ ≤ (∫ ω, worstCaseObj P μ W z ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, Y t ω) ∂μT) -
    worstCaseObj P μ W z pStar
  change _ ≤ ∫ ω, worstCaseObj P μ W z ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, Y t ω) ∂μT at hjensen
  linarith

/-- `O(ε)` optimality rate of online mirror descent when `P.A = ∅`, `α = c₁ / ε`, and
`c₂ / ε ^ 2 ≤ T`. -/
theorem mdTraj_eps_optimal_of_params {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {ΩT : Type*} [MeasurableSpace ΩT]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA : P.A = ∅) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hWm : ∀ k, Measurable (W k)) (hWi : ∀ k, Integrable (W k) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (hΩ2 : Integrable (fun ω ↦ (Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|)) ^ 2) μ)
    (μT : Measure ΩT) [IsProbabilityMeasure μT]
    {ωSeq : ℕ → Fin n → ΩT → ℝ} (hωm : ∀ t k, Measurable (ωSeq t k))
    (hDist : ∀ t : ℕ, μT.map (fun ω j ↦ ωSeq t j ω) =
      μ.map (fun ω j ↦ worstCaseOmega P μ W z j ω))
    (hIndep : ∀ t : ℕ, IndepFun (fun ω j ↦ ωSeq t j ω)
      (fun ω (s : Fin t) (j : Fin n) ↦ ωSeq s.1 j ω) μT)
    {pStar : Fin n → ℝ} (hpStar : pStar ∈ probSimplexSet n)
    {ε c₁ c₂ α : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hα_eq : α = c₁ / ε) {T : ℕ} (hT : 0 < T) (hT_ge : c₂ / ε ^ 2 ≤ (T : ℝ)) :
    -((2 * (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n ↦ |condMeanReward P μ W z j|)) ^ 2 +
          (1 / 2 : ℝ) * ∫ ω, (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|)) ^ 2 ∂μ) / (2 * c₁) +
        (c₁ / c₂) * Real.log (n : ℝ)) * ε ≤
      (∫ ω, worstCaseObj P μ W z
        ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T,
          mdTraj α (condMeanReward P μ W z) (fun s j ↦ ωSeq s j ω) t) ∂μT) -
      worstCaseObj P μ W z pStar := by
  have hα : 0 < α := by rw [hα_eq]; positivity
  have hmain := mdTraj_avg_worstCaseObj_ge P μ hA hW hWm hWi hz hΩ2 μT hωm hDist hIndep
    hα hpStar hT
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Nat.succ_le_of_lt (NeZero.pos n)))
  set C : ℝ := 2 * infNorm (condMeanReward P μ W z) ^ 2 +
    (1 / 2 : ℝ) * ∫ ω, infNorm (worstCaseOmega P μ W z · ω) ^ 2 ∂μ
  have h1 : C / (2 * α) = (C / (2 * c₁)) * ε := by
    rw [hα_eq]; have hε0 : ε ≠ 0 := hε.ne'; have hc₁0 : c₁ ≠ 0 := hc₁.ne'; field_simp
  have h2 : (α / (T : ℝ)) * Real.log (n : ℝ) ≤ ((c₁ / c₂) * Real.log (n : ℝ)) * ε := by
    have hdiv : α / (T : ℝ) ≤ (c₁ / c₂) * ε := by
      rw [hα_eq, div_le_iff₀ hTR]
      calc c₁ / ε = (c₁ / c₂) * ε * (c₂ / ε ^ 2) := by
            have hε0 : ε ≠ 0 := hε.ne'; have hc₂0 : c₂ ≠ 0 := hc₂.ne'; field_simp
        _ ≤ (c₁ / c₂) * ε * (T : ℝ) := mul_le_mul_of_nonneg_left hT_ge (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hdiv hlog_nn]
  rw [neg_div] at hmain; linarith [hmain]

private lemma integrable_of_sq_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hfm : Measurable f) (hfsq : Integrable (fun ω ↦ f ω ^ 2) μ) : Integrable f μ :=
  ((integrable_const (1 : ℝ)).add hfsq).mono' hfm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|f ω| - 1), abs_nonneg (f ω), sq_abs (f ω)])

/-- Finite-variance expected worst-case objective guarantee for time-averaged online mirror
descent when `P.A = ∅`, deriving both first-moment integrability of `W` and square-integrability
of the supremum weight from coordinatewise square-integrability of `W`. -/
theorem mdTraj_avg_worstCaseObj_ge_of_sq {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {ΩT : Type*} [MeasurableSpace ΩT]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA : P.A = ∅) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hWm : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (μT : Measure ΩT) [IsProbabilityMeasure μT]
    {ωSeq : ℕ → Fin n → ΩT → ℝ} (hωm : ∀ t k, Measurable (ωSeq t k))
    (hDist : ∀ t : ℕ, μT.map (fun ω j ↦ ωSeq t j ω) =
      μ.map (fun ω j ↦ worstCaseOmega P μ W z j ω))
    (hIndep : ∀ t : ℕ, IndepFun (fun ω j ↦ ωSeq t j ω)
      (fun ω (s : Fin t) (j : Fin n) ↦ ωSeq s.1 j ω) μT)
    {α : ℝ} (hα : 0 < α) {pStar : Fin n → ℝ} (hpStar : pStar ∈ probSimplexSet n)
    {T : ℕ} (hT : 0 < T) :
    -(2 * (Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ |condMeanReward P μ W z j|)) ^ 2 +
        (1 / 2 : ℝ) * ∫ ω, (Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|)) ^ 2 ∂μ) / (2 * α) -
      (α / (T : ℝ)) * Real.log (n : ℝ) ≤
      (∫ ω, worstCaseObj P μ W z
        ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T,
          mdTraj α (condMeanReward P μ W z) (fun s j ↦ ωSeq s j ω) t) ∂μT) -
      worstCaseObj P μ W z pStar :=
  mdTraj_avg_worstCaseObj_ge P μ hA hW hWm
    (fun k ↦ integrable_of_sq_integrable (hWm k) (hW_sq k)) hz
    (integrable_sup_abs_worstCaseOmega_sq P μ hWm hW_sq z)
    μT hωm hDist hIndep hα hpStar hT

/-- Finite-variance `O(ε)` optimality rate of online mirror descent when `P.A = ∅`, `α = c₁ / ε`,
and `c₂ / ε ^ 2 ≤ T`. -/
theorem mdTraj_eps_optimal_of_sq {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {ΩT : Type*} [MeasurableSpace ΩT]
    (P : ResourcePartition n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA : P.A = ∅) {W : Fin n → Ω → ℝ} (hW : ∀ k ω, 0 ≤ W k ω)
    (hWm : ∀ k, Measurable (W k)) (hW_sq : ∀ k, Integrable (fun ω ↦ W k ω ^ 2) μ)
    {z : P.AB → ℝ} (hz : ∀ k, 0 ≤ z k)
    (μT : Measure ΩT) [IsProbabilityMeasure μT]
    {ωSeq : ℕ → Fin n → ΩT → ℝ} (hωm : ∀ t k, Measurable (ωSeq t k))
    (hDist : ∀ t : ℕ, μT.map (fun ω j ↦ ωSeq t j ω) =
      μ.map (fun ω j ↦ worstCaseOmega P μ W z j ω))
    (hIndep : ∀ t : ℕ, IndepFun (fun ω j ↦ ωSeq t j ω)
      (fun ω (s : Fin t) (j : Fin n) ↦ ωSeq s.1 j ω) μT)
    {pStar : Fin n → ℝ} (hpStar : pStar ∈ probSimplexSet n)
    {ε c₁ c₂ α : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hα_eq : α = c₁ / ε) {T : ℕ} (hT : 0 < T) (hT_ge : c₂ / ε ^ 2 ≤ (T : ℝ)) :
    -((2 * (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n ↦ |condMeanReward P μ W z j|)) ^ 2 +
          (1 / 2 : ℝ) * ∫ ω, (Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin n ↦ |worstCaseOmega P μ W z j ω|)) ^ 2 ∂μ) / (2 * c₁) +
        (c₁ / c₂) * Real.log (n : ℝ)) * ε ≤
      (∫ ω, worstCaseObj P μ W z
        ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T,
          mdTraj α (condMeanReward P μ W z) (fun s j ↦ ωSeq s j ω) t) ∂μT) -
      worstCaseObj P μ W z pStar :=
  mdTraj_eps_optimal_of_params P μ hA hW hWm
    (fun k ↦ integrable_of_sq_integrable (hWm k) (hW_sq k)) hz
    (integrable_sup_abs_worstCaseOmega_sq P μ hWm hW_sq z)
    μT hωm hDist hIndep hpStar hε hc₁ hc₂ hα_eq hT hT_ge

end Papers.arxiv_2306_08791
