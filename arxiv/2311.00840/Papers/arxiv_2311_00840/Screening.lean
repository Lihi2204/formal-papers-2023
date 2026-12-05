module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Gretta, Eric Price, "Sharp Noisy
   Binary Search with Monotonic Probabilities", arXiv:2311.00840,
   https://arxiv.org/abs/2311.00840. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00840.BayesLearn
import CslibFrontier.Probability.BennettStep
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coin-Bias Testing, Quantile Reduction, and Screening Subroutines (Section 4)

Formalizes the building blocks of Algorithm 3 (`ReductionToGamma`, repeated-flip Bernstein coin
bias estimation, linear screening scan, and extreme-coin padding) from Section 4 of Lucas Gretta
and Eric Price, *Sharp Noisy Binary Search with Monotonic Probabilities* (`arXiv:2311.00840`).

## Main definitions

* `flipCountTree`, `biasTestSamples`: repeated-flip coin-bias estimator and Bernstein budget.
* `dedupSorted`, `extractQuantiles`, `reductionToGammaTree`: sorted deduplication and
  Algorithm 3's `ReductionToGamma` stage.
* `linearScanTree`, `padCoins`: linear screening scan and padded subproblem construction.

## Main results

* `flipCountTree_upper_tail`, `flipCountTree_lower_tail`, `biasTestSamples_le`: clamped
  one-sided Bernstein guarantees and capacity-relative sample bound.
* `extractQuantiles_pairwise_lt`, `extractQuantiles_length_le`, `extractQuantiles_has_good`:
  deterministic quantile-extraction invariants.
* `linearScanTree_fail_le`, `padCoins_spec`: screening correctness and subproblem invariants.
-/

public section

namespace Papers.arxiv_2311_00840

open scoped unitInterval ENNReal
open Cslib.Probability.PMF

/-! ### Query-Tree Bind Union Bound Helper -/

theorem pmf_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (E : Set α) :
    μ.toOuterMeasure E ≤ 1 := by
  refine (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) (Set.subset_univ E)).trans_eq ?_
  rw [PMF.toOuterMeasure_apply]
  simp

theorem toOuterMeasure_le_of_support_subset {α : Type*} (μ : PMF α) (A B : Set α)
    (h : ∀ x ∈ μ.support, x ∈ A → x ∈ B) :
    μ.toOuterMeasure A ≤ μ.toOuterMeasure B := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun x => ?_
  by_cases hxA : x ∈ A
  · by_cases hsupp : x ∈ μ.support
    · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem (h x hsupp hxA)]
    · rw [Set.indicator_of_mem hxA, (μ.apply_eq_zero_iff x).2 hsupp]
      exact bot_le
  · rw [Set.indicator_of_notMem hxA]
    exact bot_le

theorem toOuterMeasure_run_eq {n : ℕ} {α : Type*} (p : Fin n → I)
    (t : QueryTree n α) (P : α → Prop) :
    ((t.runWithCount p).toOuterMeasure {z | P z.1}).toReal =
      ((t.run p).toOuterMeasure {a | P a}).toReal := by
  rw [QueryTree.run_eq_map_fst, PMF.toOuterMeasure_map_apply]
  rfl

theorem support_run_finite {n : ℕ} {α : Type*} (p : Fin n → I)
    (t : QueryTree n α) : (t.run p).support.Finite := by
  refine ((t.support_runWithCount_finite p).image Prod.fst).subset ?_
  intro a ha
  rw [QueryTree.run_eq_map_fst, PMF.mem_support_map_iff] at ha
  rcases ha with ⟨z, hz, rfl⟩
  exact ⟨z, hz, rfl⟩

theorem run_bind_fail_le {n : ℕ} {α β : Type*} (p : Fin n → I)
    (t : QueryTree n α) (k : α → QueryTree n β)
    (GoodA : α → Prop) (GoodB : β → Prop) {δ1 δ2 : ℝ} (hδ2 : 0 ≤ δ2)
    (h1 : ((t.run p).toOuterMeasure {a | ¬ GoodA a}).toReal ≤ δ1)
    (h2 : ∀ a, GoodA a → (((k a).run p).toOuterMeasure {b | ¬ GoodB b}).toReal ≤ δ2) :
    (((t.bind k).run p).toOuterMeasure {b | ¬ GoodB b}).toReal ≤ δ1 + δ2 := by
  classical
  let μ := t.run p
  have hfin : μ.support.Finite := support_run_finite p t
  let S := hfin.toFinset
  have hbind : ((t.bind k).run p).toOuterMeasure {b | ¬ GoodB b} =
      ∑ a ∈ S, μ a * ((k a).run p).toOuterMeasure {b | ¬ GoodB b} := by
    rw [QueryTree.run_bind, PMF.toOuterMeasure_bind_apply]
    refine tsum_eq_sum fun a ha => ?_
    have hnot : a ∉ μ.support := fun hm => ha (hfin.mem_toFinset.2 hm)
    rw [(μ.apply_eq_zero_iff a).2 hnot, zero_mul]
  have hne : ∀ a ∈ S, μ a * ((k a).run p).toOuterMeasure {b | ¬ GoodB b} ≠ ⊤ := fun a _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      ((pmf_toOuterMeasure_le_one _ _).trans_lt ENNReal.one_lt_top).ne
  rw [hbind, ENNReal.toReal_sum hne]
  have hterm : ∀ a ∈ S,
      (μ a * ((k a).run p).toOuterMeasure {b | ¬ GoodB b}).toReal ≤
        (if ¬ GoodA a then (μ a).toReal else 0) + (μ a).toReal * δ2 := by
    intro a _
    rw [ENNReal.toReal_mul]
    by_cases hga : GoodA a
    · simp only [hga, not_true_eq_false, ↓reduceIte, zero_add]
      exact mul_le_mul_of_nonneg_left (h2 a hga) ENNReal.toReal_nonneg
    · simp only [hga, not_false_eq_true, ↓reduceIte]
      have hle1 : (((k a).run p).toOuterMeasure {b | ¬ GoodB b}).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using pmf_toOuterMeasure_le_one ((k a).run p) _)
      have hmul1 : (μ a).toReal * (((k a).run p).toOuterMeasure {b | ¬ GoodB b}).toReal ≤
          (μ a).toReal := by nlinarith [ENNReal.toReal_nonneg (a := μ a)]
      have hnn : 0 ≤ (μ a).toReal * δ2 := mul_nonneg ENNReal.toReal_nonneg hδ2
      linarith
  have hsum1 : ∑ a ∈ S, (if ¬ GoodA a then (μ a).toReal else 0) =
      (μ.toOuterMeasure {a | ¬ GoodA a}).toReal := by
    have h1' : μ.toOuterMeasure {a | ¬ GoodA a} =
        ∑ a ∈ S, if ¬ GoodA a then μ a else 0 := by
      rw [PMF.toOuterMeasure_apply]
      calc ∑' a, Set.indicator {a | ¬ GoodA a} (fun a => μ a) a
          = ∑' a, if ¬ GoodA a then μ a else 0 := tsum_congr fun a => by
              by_cases ha : ¬ GoodA a <;> simp [ha]
        _ = ∑ a ∈ S, if ¬ GoodA a then μ a else 0 := by
              refine tsum_eq_sum fun a ha => ?_
              have hnot : a ∉ μ.support := fun hm => ha (hfin.mem_toFinset.2 hm)
              simp [(μ.apply_eq_zero_iff a).2 hnot]
    rw [h1', ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have hmass : ∑ a ∈ S, (μ a).toReal = 1 := by
    have hts : ∑ a ∈ S, μ a = 1 := by
      rw [← μ.tsum_coe]
      refine (tsum_eq_sum fun a ha => ?_).symm
      exact (μ.apply_eq_zero_iff a).2 fun hm => ha (hfin.mem_toFinset.2 hm)
    have := congrArg ENNReal.toReal hts
    rw [ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at this
    exact this
  calc ∑ a ∈ S, (μ a * ((k a).run p).toOuterMeasure {b | ¬ GoodB b}).toReal
      ≤ ∑ a ∈ S, ((if ¬ GoodA a then (μ a).toReal else 0) + (μ a).toReal * δ2) :=
        Finset.sum_le_sum hterm
    _ = (∑ a ∈ S, if ¬ GoodA a then (μ a).toReal else 0) +
          (∑ a ∈ S, (μ a).toReal) * δ2 := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = (μ.toOuterMeasure {a | ¬ GoodA a}).toReal + δ2 := by rw [hsum1, hmass, one_mul]
    _ ≤ δ1 + δ2 := by linarith

/-! ### Repeated-Flip Coin Bias Estimator and Clamped Bernstein Tail Bounds -/

/-- Auxiliary query tree flipping coin `c` `k` times and accumulating the number of heads. -/
public def flipCountAux {n : ℕ} (c : Fin n) : ℕ → ℕ → QueryTree n ℕ
  | 0, acc => .done acc
  | k + 1, acc => .query c (flipCountAux c k acc) (flipCountAux c k (acc + 1))

/-- Query tree that flips coin `c` exactly `k` times and returns the heads count. -/
public def flipCountTree {n : ℕ} (c : Fin n) (k : ℕ) : QueryTree n ℕ :=
  flipCountAux c k 0

theorem depth_flipCountAux {n : ℕ} (c : Fin n) :
    ∀ (k acc : ℕ), (flipCountAux c k acc).depth = k
  | 0, _ => by simp [flipCountAux]
  | k + 1, acc => by
    simp only [flipCountAux, QueryTree.depth_query, depth_flipCountAux c k, max_self]
    omega

theorem depth_flipCountTree {n : ℕ} (c : Fin n) (k : ℕ) :
    (flipCountTree c k).depth = k :=
  depth_flipCountAux c k 0

/-- Bernstein sample budget `⌈16 τ (1 - τ) / (ε - ε')² · ln(1 / δ₀)⌉` for distinguishing
`p_c ≤ τ - ε` from `p_c > τ - ε'` at threshold `τ - (ε + ε') / 2`. -/
public noncomputable def biasTestSamples (τ ε ε' δ₀ : ℝ) : ℕ :=
  Nat.ceil (16 * τ * (1 - τ) / (ε - ε') ^ 2 * Real.log (1 / δ₀))

private theorem flipCountAux_mgf_upper {n : ℕ} (p : Fin n → I) (c : Fin n)
    {pStar s : ℝ} (hpS0 : 0 ≤ pStar) (hpS1 : pStar ≤ 1) (hp_le : (p c : ℝ) ≤ pStar)
    (hs : 0 ≤ s) :
    ∀ (k acc : ℕ),
      ∑' m : ℕ, (((flipCountAux c k acc).run p) m).toReal *
          Real.exp (s * ((m : ℝ) - (acc : ℝ) - (k : ℝ) * pStar)) ≤
        Real.exp ((k : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s))) := by
  let qStar : PMF Bool := coin ⟨pStar, ⟨hpS0, hpS1⟩⟩
  let f : Bool → ℝ := fun b => if b then 1 else 0
  have hmean : ∑ b : Bool, (qStar b).toReal * f b = pStar := by
    simp [qStar, coin_apply_toReal, f]
  have hupper : ∀ b ∈ qStar.support, f b - ∑ a, (qStar a).toReal * f a ≤ 1 := by
    intro b _; rw [hmean]; cases b <;> simp [f] <;> linarith
  have hvar : ∑ b : Bool, (qStar b).toReal * (f b - ∑ a, (qStar a).toReal * f a) ^ 2 ≤
      pStar * (1 - pStar) := by
    rw [hmean]
    simp only [Fintype.sum_bool, qStar, coin_apply_toReal, f, ↓reduceIte, Bool.false_eq_true]
    have : pStar * (1 - pStar) ^ 2 + (1 - pStar) * (0 - pStar) ^ 2 = pStar * (1 - pStar) := by ring
    linarith
  have hben := sum_mul_exp_sub_mean_le_bennett qStar f (b := 1) (v := pStar * (1 - pStar))
    one_pos hupper hvar hs
  have hone : (p c : ℝ) * Real.exp (s * (1 - pStar)) + (1 - (p c : ℝ)) * Real.exp (s * (-pStar)) ≤
      Real.exp (pStar * (1 - pStar) * (Real.exp s - 1 - s)) := by
    have hexp_le : Real.exp (s * (-pStar)) ≤ Real.exp (s * (1 - pStar)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hdom : (p c : ℝ) * Real.exp (s * (1 - pStar)) +
        (1 - (p c : ℝ)) * Real.exp (s * (-pStar)) ≤
        pStar * Real.exp (s * (1 - pStar)) + (1 - pStar) * Real.exp (s * (-pStar)) := by
      nlinarith
    refine hdom.trans ?_
    simpa [Fintype.sum_bool, qStar, coin_apply_toReal, f, hmean] using hben
  intro k
  induction k with
  | zero =>
    intro acc
    have hrun : (flipCountAux c 0 acc).run p = PMF.pure acc := by
      simp [flipCountAux]
    rw [hrun, tsum_eq_single acc (fun m hm => by simp [PMF.pure_apply, hm])]
    simp
  | succ k ih =>
    intro acc
    have hrun : (flipCountAux c (k + 1) acc).run p =
        (coin (p c)).bind fun b =>
          if b then (flipCountAux c k (acc + 1)).run p else (flipCountAux c k acc).run p := by
      exact QueryTree.run_query p c _ _
    let μ := (flipCountAux c (k + 1) acc).run p
    let μ0 := (flipCountAux c k acc).run p
    let μ1 := (flipCountAux c k (acc + 1)).run p
    have hfin : μ.support.Finite := support_run_finite p _
    have hfin0 : μ0.support.Finite := support_run_finite p _
    have hfin1 : μ1.support.Finite := support_run_finite p _
    let S := hfin.toFinset ∪ hfin0.toFinset ∪ hfin1.toFinset
    let W (m : ℕ) : ℝ := Real.exp (s * ((m : ℝ) - (acc : ℝ) - ((k + 1 : ℕ) : ℝ) * pStar))
    have hlhs : ∑' m, (μ m).toReal * W m = ∑ m ∈ S, (μ m).toReal * W m := by
      refine tsum_eq_sum fun m hm => ?_
      have hnot : m ∉ μ.support := fun h =>
        hm (Finset.mem_union_left _ (Finset.mem_union_left _ (hfin.mem_toFinset.2 h)))
      rw [(μ.apply_eq_zero_iff m).2 hnot, ENNReal.toReal_zero, zero_mul]
    have hμ_app : ∀ m, (μ m).toReal =
        (p c : ℝ) * (μ1 m).toReal + (1 - (p c : ℝ)) * (μ0 m).toReal := by
      intro m
      rw [show μ = (coin (p c)).bind fun b => if b then μ1 else μ0 from hrun,
        PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
        ENNReal.toReal_add
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      simp [coin_apply_toReal]
    have hS0 : ∑ m ∈ S, (μ0 m).toReal * W m = ∑' m, (μ0 m).toReal * W m := by
      refine (tsum_eq_sum fun m hm => ?_).symm
      have hnot : m ∉ μ0.support := fun h =>
        hm (Finset.mem_union_left _ (Finset.mem_union_right _ (hfin0.mem_toFinset.2 h)))
      rw [(μ0.apply_eq_zero_iff m).2 hnot, ENNReal.toReal_zero, zero_mul]
    have hS1 : ∑ m ∈ S, (μ1 m).toReal * W m = ∑' m, (μ1 m).toReal * W m := by
      refine (tsum_eq_sum fun m hm => ?_).symm
      have hnot : m ∉ μ1.support := fun h =>
        hm (Finset.mem_union_right _ (hfin1.mem_toFinset.2 h))
      rw [(μ1.apply_eq_zero_iff m).2 hnot, ENNReal.toReal_zero, zero_mul]
    have hsplit : ∑' m, (μ m).toReal * W m =
        (p c : ℝ) * (∑' m, (μ1 m).toReal * W m) +
          (1 - (p c : ℝ)) * (∑' m, (μ0 m).toReal * W m) := by
      rw [hlhs]
      simp_rw [hμ_app, add_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS1, hS0]
    have hF1 : ∑' m, (μ1 m).toReal * W m ≤
        Real.exp (s * (1 - pStar)) *
          Real.exp ((k : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s))) := by
      have hf : ∀ m, (μ1 m).toReal * W m =
          Real.exp (s * (1 - pStar)) *
            ((μ1 m).toReal * Real.exp (s * ((m : ℝ) - ((acc + 1 : ℕ) : ℝ) - (k : ℝ) * pStar))) := by
        intro m
        have hex : W m = Real.exp (s * (1 - pStar)) *
            Real.exp (s * ((m : ℝ) - ((acc + 1 : ℕ) : ℝ) - (k : ℝ) * pStar)) := by
          dsimp only [W]; rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hex]; ring
      simp_rw [hf, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (ih (acc + 1)) (Real.exp_pos _).le
    have hF0 : ∑' m, (μ0 m).toReal * W m ≤
        Real.exp (s * (-pStar)) *
          Real.exp ((k : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s))) := by
      have hf : ∀ m, (μ0 m).toReal * W m =
          Real.exp (s * (-pStar)) *
            ((μ0 m).toReal * Real.exp (s * ((m : ℝ) - (acc : ℝ) - (k : ℝ) * pStar))) := by
        intro m
        have hex : W m = Real.exp (s * (-pStar)) *
            Real.exp (s * ((m : ℝ) - (acc : ℝ) - (k : ℝ) * pStar)) := by
          dsimp only [W]; rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hex]; ring
      simp_rw [hf, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (ih acc) (Real.exp_pos _).le
    change ∑' m, (μ m).toReal * W m ≤ _
    rw [hsplit]
    calc (p c : ℝ) * (∑' m, (μ1 m).toReal * W m) +
          (1 - (p c : ℝ)) * (∑' m, (μ0 m).toReal * W m)
        ≤ (p c : ℝ) * (Real.exp (s * (1 - pStar)) *
            Real.exp ((k : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s)))) +
          (1 - (p c : ℝ)) * (Real.exp (s * (-pStar)) *
            Real.exp ((k : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s)))) :=
          add_le_add (mul_le_mul_of_nonneg_left hF1 (p c).2.1)
            (mul_le_mul_of_nonneg_left hF0 (sub_nonneg.2 (p c).2.2))
      _ = ((p c : ℝ) * Real.exp (s * (1 - pStar)) +
            (1 - (p c : ℝ)) * Real.exp (s * (-pStar))) *
          Real.exp ((k : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s))) := by ring
      _ ≤ Real.exp (pStar * (1 - pStar) * (Real.exp s - 1 - s)) *
          Real.exp ((k : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s))) :=
          mul_le_mul_of_nonneg_right hone (Real.exp_pos _).le
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s))) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

private theorem flipCountAux_mgf_lower {n : ℕ} (p : Fin n → I) (c : Fin n)
    {pStar s : ℝ} (hpS0 : 0 ≤ pStar) (hpS1 : pStar ≤ 1) (hp_ge : pStar ≤ (p c : ℝ))
    (hs : 0 ≤ s) :
    ∀ (k acc : ℕ),
      ∑' m : ℕ, (((flipCountAux c k acc).run p) m).toReal *
          Real.exp (-s * ((m : ℝ) - (acc : ℝ) - (k : ℝ) * pStar)) ≤
        Real.exp ((k : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s))) := by
  let qStar : PMF Bool := coin ⟨pStar, ⟨hpS0, hpS1⟩⟩
  let f : Bool → ℝ := fun b => if b then -1 else 0
  have hmean : ∑ b : Bool, (qStar b).toReal * f b = -pStar := by
    simp [qStar, coin_apply_toReal, f]
  have hupper : ∀ b ∈ qStar.support, f b - ∑ a, (qStar a).toReal * f a ≤ 1 := by
    intro b _; rw [hmean]; cases b <;> simp [f] <;> linarith
  have hvar : ∑ b : Bool, (qStar b).toReal * (f b - ∑ a, (qStar a).toReal * f a) ^ 2 ≤
      pStar * (1 - pStar) := by
    rw [hmean]
    simp only [Fintype.sum_bool, qStar, coin_apply_toReal, f, ↓reduceIte, Bool.false_eq_true]
    have : pStar * (-1 - -pStar) ^ 2 + (1 - pStar) * (0 - -pStar) ^ 2 = pStar * (1 - pStar) := by
      ring
    linarith
  have hben := sum_mul_exp_sub_mean_le_bennett qStar f (b := 1) (v := pStar * (1 - pStar))
    one_pos hupper hvar hs
  have hone : (p c : ℝ) * Real.exp (-s * (1 - pStar)) + (1 - (p c : ℝ)) * Real.exp (s * pStar) ≤
      Real.exp (pStar * (1 - pStar) * (Real.exp s - 1 - s)) := by
    have hexp_le : Real.exp (-s * (1 - pStar)) ≤ Real.exp (s * pStar) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hdom : (p c : ℝ) * Real.exp (-s * (1 - pStar)) +
        (1 - (p c : ℝ)) * Real.exp (s * pStar) ≤
        pStar * Real.exp (-s * (1 - pStar)) + (1 - pStar) * Real.exp (s * pStar) := by
      nlinarith
    refine hdom.trans ?_
    have h1 : Real.exp (-s * (1 - pStar)) = Real.exp (s * (-1 - -pStar)) := by congr 1; ring
    have h2 : Real.exp (s * pStar) = Real.exp (s * (0 - -pStar)) := by congr 1; ring
    rw [h1, h2]
    simpa [Fintype.sum_bool, qStar, coin_apply_toReal, f, hmean] using hben
  intro k
  induction k with
  | zero =>
    intro acc
    have hrun : (flipCountAux c 0 acc).run p = PMF.pure acc := by
      simp [flipCountAux]
    rw [hrun, tsum_eq_single acc (fun m hm => by simp [PMF.pure_apply, hm])]
    simp
  | succ k ih =>
    intro acc
    have hrun : (flipCountAux c (k + 1) acc).run p =
        (coin (p c)).bind fun b =>
          if b then (flipCountAux c k (acc + 1)).run p else (flipCountAux c k acc).run p := by
      exact QueryTree.run_query p c _ _
    let μ := (flipCountAux c (k + 1) acc).run p
    let μ0 := (flipCountAux c k acc).run p
    let μ1 := (flipCountAux c k (acc + 1)).run p
    have hfin : μ.support.Finite := support_run_finite p _
    have hfin0 : μ0.support.Finite := support_run_finite p _
    have hfin1 : μ1.support.Finite := support_run_finite p _
    let S := hfin.toFinset ∪ hfin0.toFinset ∪ hfin1.toFinset
    let W (m : ℕ) : ℝ := Real.exp (-s * ((m : ℝ) - (acc : ℝ) - ((k + 1 : ℕ) : ℝ) * pStar))
    have hlhs : ∑' m, (μ m).toReal * W m = ∑ m ∈ S, (μ m).toReal * W m := by
      refine tsum_eq_sum fun m hm => ?_
      have hnot : m ∉ μ.support := fun h =>
        hm (Finset.mem_union_left _ (Finset.mem_union_left _ (hfin.mem_toFinset.2 h)))
      rw [(μ.apply_eq_zero_iff m).2 hnot, ENNReal.toReal_zero, zero_mul]
    have hμ_app : ∀ m, (μ m).toReal =
        (p c : ℝ) * (μ1 m).toReal + (1 - (p c : ℝ)) * (μ0 m).toReal := by
      intro m
      rw [show μ = (coin (p c)).bind fun b => if b then μ1 else μ0 from hrun,
        PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
        ENNReal.toReal_add
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      simp [coin_apply_toReal]
    have hS0 : ∑ m ∈ S, (μ0 m).toReal * W m = ∑' m, (μ0 m).toReal * W m := by
      refine (tsum_eq_sum fun m hm => ?_).symm
      have hnot : m ∉ μ0.support := fun h =>
        hm (Finset.mem_union_left _ (Finset.mem_union_right _ (hfin0.mem_toFinset.2 h)))
      rw [(μ0.apply_eq_zero_iff m).2 hnot, ENNReal.toReal_zero, zero_mul]
    have hS1 : ∑ m ∈ S, (μ1 m).toReal * W m = ∑' m, (μ1 m).toReal * W m := by
      refine (tsum_eq_sum fun m hm => ?_).symm
      have hnot : m ∉ μ1.support := fun h =>
        hm (Finset.mem_union_right _ (hfin1.mem_toFinset.2 h))
      rw [(μ1.apply_eq_zero_iff m).2 hnot, ENNReal.toReal_zero, zero_mul]
    have hsplit : ∑' m, (μ m).toReal * W m =
        (p c : ℝ) * (∑' m, (μ1 m).toReal * W m) +
          (1 - (p c : ℝ)) * (∑' m, (μ0 m).toReal * W m) := by
      rw [hlhs]
      simp_rw [hμ_app, add_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS1, hS0]
    have hF1 : ∑' m, (μ1 m).toReal * W m ≤
        Real.exp (-s * (1 - pStar)) *
          Real.exp ((k : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s))) := by
      have hf : ∀ m, (μ1 m).toReal * W m =
          Real.exp (-s * (1 - pStar)) *
            ((μ1 m).toReal *
              Real.exp (-s * ((m : ℝ) - ((acc + 1 : ℕ) : ℝ) - (k : ℝ) * pStar))) := by
        intro m
        have hex : W m = Real.exp (-s * (1 - pStar)) *
            Real.exp (-s * ((m : ℝ) - ((acc + 1 : ℕ) : ℝ) - (k : ℝ) * pStar)) := by
          dsimp only [W]; rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hex]; ring
      simp_rw [hf, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (ih (acc + 1)) (Real.exp_pos _).le
    have hF0 : ∑' m, (μ0 m).toReal * W m ≤
        Real.exp (s * pStar) *
          Real.exp ((k : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s))) := by
      have hf : ∀ m, (μ0 m).toReal * W m =
          Real.exp (s * pStar) *
            ((μ0 m).toReal * Real.exp (-s * ((m : ℝ) - (acc : ℝ) - (k : ℝ) * pStar))) := by
        intro m
        have hex : W m = Real.exp (s * pStar) *
            Real.exp (-s * ((m : ℝ) - (acc : ℝ) - (k : ℝ) * pStar)) := by
          dsimp only [W]; rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hex]; ring
      simp_rw [hf, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (ih acc) (Real.exp_pos _).le
    change ∑' m, (μ m).toReal * W m ≤ _
    rw [hsplit]
    calc (p c : ℝ) * (∑' m, (μ1 m).toReal * W m) +
          (1 - (p c : ℝ)) * (∑' m, (μ0 m).toReal * W m)
        ≤ (p c : ℝ) * (Real.exp (-s * (1 - pStar)) *
            Real.exp ((k : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s)))) +
          (1 - (p c : ℝ)) * (Real.exp (s * pStar) *
            Real.exp ((k : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s)))) :=
          add_le_add (mul_le_mul_of_nonneg_left hF1 (p c).2.1)
            (mul_le_mul_of_nonneg_left hF0 (sub_nonneg.2 (p c).2.2))
      _ = ((p c : ℝ) * Real.exp (-s * (1 - pStar)) +
            (1 - (p c : ℝ)) * Real.exp (s * pStar)) *
          Real.exp ((k : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s))) := by ring
      _ ≤ Real.exp (pStar * (1 - pStar) * (Real.exp s - 1 - s)) *
          Real.exp ((k : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s))) :=
          mul_le_mul_of_nonneg_right hone (Real.exp_pos _).le
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * (pStar * (1 - pStar) * (Real.exp s - 1 - s))) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

private theorem biasTest_bernstein_reduction {τ ε ε' δ₀ pStar : ℝ} {k : ℕ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε'0 : 0 < ε') (hε'lt : ε' < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1)
    (hpS_lo : τ - ε ≤ pStar) (hpS_hi : pStar ≤ τ)
    (hk : biasTestSamples τ ε ε' δ₀ ≤ k) :
    0 < k ∧
    0 < (k : ℝ) * (pStar * (1 - pStar)) ∧
    Real.exp (-((k : ℝ) * ((ε - ε') / 2)) ^ 2 /
      (2 * ((k : ℝ) * (pStar * (1 - pStar)) + (k : ℝ) * ((ε - ε') / 2) / 3))) ≤ δ₀ := by
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : ε ≤ (1 - τ) / 2 :=
    hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hdiff : 0 < ε - ε' := sub_pos.2 hε'lt
  have hL : 0 < Real.log (1 / δ₀) := Real.log_pos ((one_lt_div hδ0).2 hδ1)
  have hk_ge : 16 * τ * (1 - τ) / (ε - ε') ^ 2 * Real.log (1 / δ₀) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 hk)
  have hnum_pos : 0 < 16 * τ * (1 - τ) / (ε - ε') ^ 2 * Real.log (1 / δ₀) := by
    have : 0 < 1 - τ := sub_pos.2 hτ1
    positivity
  have hkR : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hnum_pos hk_ge
  have hk_pos : 0 < k := Nat.cast_pos.1 hkR
  have hpS_pos : 0 < pStar := by linarith
  have h1mpS_pos : 0 < 1 - pStar := by linarith
  have hv_pos : 0 < (k : ℝ) * (pStar * (1 - pStar)) := by positivity
  refine ⟨hk_pos, hv_pos, ?_⟩
  have hvar_le : pStar * (1 - pStar) ≤ (3 / 2 : ℝ) * (τ * (1 - τ)) := by
    have h1m : 1 - pStar ≤ (3 / 2 : ℝ) * (1 - τ) := by linarith
    nlinarith
  have hmin_le : min τ (1 - τ) ≤ 2 * (τ * (1 - τ)) := by
    by_cases h : τ ≤ 1 / 2
    · have hm : min τ (1 - τ) = τ := min_eq_left (by linarith)
      rw [hm]; nlinarith
    · have hm : min τ (1 - τ) = 1 - τ := min_eq_right (by linarith)
      rw [hm]; nlinarith
  have hΔ_le : (ε - ε') / 2 ≤ (1 / 2 : ℝ) * (τ * (1 - τ)) := by linarith
  have hden_le : 2 * ((k : ℝ) * (pStar * (1 - pStar)) + (k : ℝ) * ((ε - ε') / 2) / 3) ≤
      4 * (k : ℝ) * (τ * (1 - τ)) := by nlinarith
  have hden1 : 0 < 2 * ((k : ℝ) * (pStar * (1 - pStar)) + (k : ℝ) * ((ε - ε') / 2) / 3) := by
    positivity
  have hden2 : 0 < 4 * (k : ℝ) * (τ * (1 - τ)) := by
    have : 0 < 1 - τ := sub_pos.2 hτ1; positivity
  have hquot : ((k : ℝ) * ((ε - ε') / 2)) ^ 2 / (4 * (k : ℝ) * (τ * (1 - τ))) ≤
      ((k : ℝ) * ((ε - ε') / 2)) ^ 2 /
        (2 * ((k : ℝ) * (pStar * (1 - pStar)) + (k : ℝ) * ((ε - ε') / 2) / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hden1 hden_le
  have hsimp : ((k : ℝ) * ((ε - ε') / 2)) ^ 2 / (4 * (k : ℝ) * (τ * (1 - τ))) =
      (k : ℝ) * (ε - ε') ^ 2 / (16 * τ * (1 - τ)) := by
    have h1mt : 1 - τ ≠ 0 := (sub_pos.2 hτ1).ne'
    field_simp [hkR.ne', hτ0.ne', h1mt]; ring
  have hgeL : Real.log (1 / δ₀) ≤ (k : ℝ) * (ε - ε') ^ 2 / (16 * τ * (1 - τ)) := by
    have h1mt : 0 < 1 - τ := sub_pos.2 hτ1
    have h16 : 0 < 16 * τ * (1 - τ) := by positivity
    rw [le_div_iff₀ h16]
    have hmul := (div_le_iff₀ (sq_pos_of_pos hdiff)).1 (by
      have : 16 * τ * (1 - τ) * Real.log (1 / δ₀) / (ε - ε') ^ 2 ≤ (k : ℝ) := by
        linarith [show 16 * τ * (1 - τ) / (ε - ε') ^ 2 * Real.log (1 / δ₀) =
          16 * τ * (1 - τ) * Real.log (1 / δ₀) / (ε - ε') ^ 2 by ring]
      exact this)
    linarith
  have hexp_arg : -((k : ℝ) * ((ε - ε') / 2)) ^ 2 /
      (2 * ((k : ℝ) * (pStar * (1 - pStar)) + (k : ℝ) * ((ε - ε') / 2) / 3)) ≤
      -Real.log (1 / δ₀) := by
    rw [neg_div]; linarith
  calc Real.exp (-((k : ℝ) * ((ε - ε') / 2)) ^ 2 /
        (2 * ((k : ℝ) * (pStar * (1 - pStar)) + (k : ℝ) * ((ε - ε') / 2) / 3)))
      ≤ Real.exp (-Real.log (1 / δ₀)) := Real.exp_le_exp.2 hexp_arg
    _ = δ₀ := by
        rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]

/-- Upper-tail guarantee for `flipCountTree`: if `p_c ≤ τ - ε`, the empirical heads frequency
exceeds `τ - (ε + ε') / 2` with probability at most `δ₀`. -/
theorem flipCountTree_upper_tail {n : ℕ} (p : Fin n → I) (c : Fin n)
    {τ ε ε' δ₀ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε'0 : 0 < ε') (hε'lt : ε' < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1)
    (hp : (p c : ℝ) ≤ τ - ε) {k : ℕ} (hk : biasTestSamples τ ε ε' δ₀ ≤ k) :
    (((flipCountTree c k).run p).toOuterMeasure
      {m : ℕ | τ - (ε + ε') / 2 < (m : ℝ) / (k : ℝ)}).toReal ≤ δ₀ := by
  classical
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  set pStar : ℝ := τ - ε
  obtain ⟨hk_pos, hv_pos, hbern_le⟩ :=
    biasTest_bernstein_reduction hτ0 hτ1 hε'0 hε'lt hε hδ0 hδ1 le_rfl (by linarith) hk
  set v : ℝ := (k : ℝ) * (pStar * (1 - pStar))
  set dev : ℝ := (k : ℝ) * ((ε - ε') / 2)
  have hdev_nn : 0 ≤ dev := by
    have : 0 < ε - ε' := sub_pos.2 hε'lt; positivity
  have hlap := Cslib.Probability.bennett_laplace_exponent_eq (b := 1) (v := v) (ε := dev)
    one_pos hv_pos hdev_nn
  set s : ℝ := Real.log (1 + dev / v)
  have hs_nn : 0 ≤ s := Real.log_nonneg (by linarith [div_nonneg hdev_nn hv_pos.le])
  have hmgf := flipCountAux_mgf_upper p c (pStar := pStar) (by linarith) (by linarith) hp hs_nn k 0
  let μ := (flipCountTree c k).run p
  let E : Set ℕ := {m | τ - (ε + ε') / 2 < (m : ℝ) / (k : ℝ)}
  have hfin : μ.support.Finite := support_run_finite p _
  let S := hfin.toFinset
  have hprob_eq : (μ.toOuterMeasure E).toReal = ∑ m ∈ S, if m ∈ E then (μ m).toReal else 0 := by
    have h1' : μ.toOuterMeasure E = ∑ m ∈ S, if m ∈ E then μ m else 0 := by
      rw [PMF.toOuterMeasure_apply]
      calc ∑' m, Set.indicator E (fun m => μ m) m
          = ∑' m, if m ∈ E then μ m else 0 :=
            tsum_congr fun m => by by_cases hm : m ∈ E <;> simp [hm]
        _ = ∑ m ∈ S, if m ∈ E then μ m else 0 := by
              refine tsum_eq_sum fun m hm => ?_
              have hnot : m ∉ μ.support := fun h => hm (hfin.mem_toFinset.2 h)
              simp [(μ.apply_eq_zero_iff m).2 hnot]
    rw [h1', ENNReal.toReal_sum (fun m _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  have hmarkov : (μ.toOuterMeasure E).toReal * Real.exp (s * dev) ≤
      Real.exp (v * (Real.exp s - 1 - s)) := by
    rw [hprob_eq, Finset.sum_mul]
    have hle : ∑ m ∈ S, (if m ∈ E then (μ m).toReal else 0) * Real.exp (s * dev) ≤
        ∑ m ∈ S, (μ m).toReal * Real.exp (s * ((m : ℝ) - (0 : ℕ) - (k : ℝ) * pStar)) := by
      refine Finset.sum_le_sum fun m _ => ?_
      by_cases hmE : m ∈ E
      · simp only [hmE, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg
        have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk_pos
        have hm_gt : (k : ℝ) * (τ - (ε + ε') / 2) < (m : ℝ) := by
          have h := (lt_div_iff₀ hkR).1 hmE
          linarith [mul_comm (τ - (ε + ε') / 2) (k : ℝ)]
        have hdiff_ge : dev ≤ (m : ℝ) - (0 : ℕ) - (k : ℝ) * pStar := by
          dsimp only [dev, pStar]; push_cast; linarith
        exact mul_le_mul_of_nonneg_left hdiff_ge hs_nn
      · simp only [hmE, ↓reduceIte, zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
    have hts : ∑ m ∈ S, (μ m).toReal * Real.exp (s * ((m : ℝ) - (0 : ℕ) - (k : ℝ) * pStar)) =
        ∑' m, (μ m).toReal * Real.exp (s * ((m : ℝ) - (0 : ℕ) - (k : ℝ) * pStar)) := by
      refine (tsum_eq_sum fun m hm => ?_).symm
      have hnot : m ∉ μ.support := fun h => hm (hfin.mem_toFinset.2 h)
      rw [(μ.apply_eq_zero_iff m).2 hnot, ENNReal.toReal_zero, zero_mul]
    refine (hle.trans_eq hts).trans ?_
    simpa [μ, flipCountTree, v, mul_assoc] using hmgf
  have hprob_kl : (μ.toOuterMeasure E).toReal ≤
      Real.exp (-v * InformationTheory.klFun (1 + dev / v)) := by
    have h1' := (le_div_iff₀ (Real.exp_pos (s * dev))).2 hmarkov
    refine h1'.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    have hlap2 := hlap.2
    simp only [one_mul, one_pow, div_one, mul_one] at hlap2
    linarith
  have hbern := Cslib.Probability.exp_neg_klFun_le_exp_bernstein (b := 1) (v := v) (ε := dev)
    one_pos hv_pos hdev_nn
  simp only [one_pow, div_one, one_mul] at hbern
  exact (hprob_kl.trans hbern).trans hbern_le

/-- Lower-tail guarantee for `flipCountTree`: if `τ - ε' < p_c`, the empirical heads frequency is
at most `τ - (ε + ε') / 2` with probability at most `δ₀`. -/
theorem flipCountTree_lower_tail {n : ℕ} (p : Fin n → I) (c : Fin n)
    {τ ε ε' δ₀ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε'0 : 0 < ε') (hε'lt : ε' < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1)
    (hp : τ - ε' < (p c : ℝ)) {k : ℕ} (hk : biasTestSamples τ ε ε' δ₀ ≤ k) :
    (((flipCountTree c k).run p).toOuterMeasure
      {m : ℕ | (m : ℝ) / (k : ℝ) ≤ τ - (ε + ε') / 2}).toReal ≤ δ₀ := by
  classical
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  set pStar : ℝ := τ - ε'
  obtain ⟨hk_pos, hv_pos, hbern_le⟩ :=
    biasTest_bernstein_reduction (pStar := pStar) hτ0 hτ1 hε'0 hε'lt hε hδ0 hδ1
      (by linarith) (by linarith) hk
  set v : ℝ := (k : ℝ) * (pStar * (1 - pStar))
  set dev : ℝ := (k : ℝ) * ((ε - ε') / 2)
  have hdev_nn : 0 ≤ dev := by
    have : 0 < ε - ε' := sub_pos.2 hε'lt; positivity
  have hlap := Cslib.Probability.bennett_laplace_exponent_eq (b := 1) (v := v) (ε := dev)
    one_pos hv_pos hdev_nn
  set s : ℝ := Real.log (1 + dev / v)
  have hs_nn : 0 ≤ s := Real.log_nonneg (by linarith [div_nonneg hdev_nn hv_pos.le])
  have hmgf := flipCountAux_mgf_lower p c (pStar := pStar) (by linarith) (by linarith) hp.le
    hs_nn k 0
  let μ := (flipCountTree c k).run p
  let E : Set ℕ := {m | (m : ℝ) / (k : ℝ) ≤ τ - (ε + ε') / 2}
  have hfin : μ.support.Finite := support_run_finite p _
  let S := hfin.toFinset
  have hprob_eq : (μ.toOuterMeasure E).toReal = ∑ m ∈ S, if m ∈ E then (μ m).toReal else 0 := by
    have h1' : μ.toOuterMeasure E = ∑ m ∈ S, if m ∈ E then μ m else 0 := by
      rw [PMF.toOuterMeasure_apply]
      calc ∑' m, Set.indicator E (fun m => μ m) m
          = ∑' m, if m ∈ E then μ m else 0 :=
            tsum_congr fun m => by by_cases hm : m ∈ E <;> simp [hm]
        _ = ∑ m ∈ S, if m ∈ E then μ m else 0 := by
              refine tsum_eq_sum fun m hm => ?_
              have hnot : m ∉ μ.support := fun h => hm (hfin.mem_toFinset.2 h)
              simp [(μ.apply_eq_zero_iff m).2 hnot]
    rw [h1', ENNReal.toReal_sum (fun m _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  have hmarkov : (μ.toOuterMeasure E).toReal * Real.exp (s * dev) ≤
      Real.exp (v * (Real.exp s - 1 - s)) := by
    rw [hprob_eq, Finset.sum_mul]
    have hle : ∑ m ∈ S, (if m ∈ E then (μ m).toReal else 0) * Real.exp (s * dev) ≤
        ∑ m ∈ S, (μ m).toReal * Real.exp (-s * ((m : ℝ) - (0 : ℕ) - (k : ℝ) * pStar)) := by
      refine Finset.sum_le_sum fun m _ => ?_
      by_cases hmE : m ∈ E
      · simp only [hmE, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg
        have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk_pos
        have hm_le : (m : ℝ) ≤ (k : ℝ) * (τ - (ε + ε') / 2) := by
          have h := (div_le_iff₀ hkR).1 hmE
          linarith [mul_comm (τ - (ε + ε') / 2) (k : ℝ)]
        have hdiff_ge : dev ≤ -((m : ℝ) - (0 : ℕ) - (k : ℝ) * pStar) := by
          dsimp only [dev, pStar]; push_cast; linarith
        nlinarith
      · simp only [hmE, ↓reduceIte, zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
    have hts : ∑ m ∈ S, (μ m).toReal * Real.exp (-s * ((m : ℝ) - (0 : ℕ) - (k : ℝ) * pStar)) =
        ∑' m, (μ m).toReal * Real.exp (-s * ((m : ℝ) - (0 : ℕ) - (k : ℝ) * pStar)) := by
      refine (tsum_eq_sum fun m hm => ?_).symm
      have hnot : m ∉ μ.support := fun h => hm (hfin.mem_toFinset.2 h)
      rw [(μ.apply_eq_zero_iff m).2 hnot, ENNReal.toReal_zero, zero_mul]
    refine (hle.trans_eq hts).trans ?_
    simpa [μ, flipCountTree, v, mul_assoc] using hmgf
  have hprob_kl : (μ.toOuterMeasure E).toReal ≤
      Real.exp (-v * InformationTheory.klFun (1 + dev / v)) := by
    have h1' := (le_div_iff₀ (Real.exp_pos (s * dev))).2 hmarkov
    refine h1'.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    have hlap2 := hlap.2
    simp only [one_mul, one_pow, div_one, mul_one] at hlap2
    linarith
  have hbern := Cslib.Probability.exp_neg_klFun_le_exp_bernstein (b := 1) (v := v) (ε := dev)
    one_pos hv_pos hdev_nn
  simp only [one_pow, div_one, one_mul] at hbern
  exact (hprob_kl.trans hbern).trans hbern_le

theorem biasTestSamples_le {τ ε ε' δ₀ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hε0 : 0 < ε) (hε'lt : ε' < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1) :
    (biasTestSamples τ ε ε' δ₀ : ℝ) ≤
      1 + 32 * (ε / (ε - ε')) ^ 2 * Real.log (1 / δ₀) / bacCapacity τ ε := by
  have hcap_up := bacCapacity_upper_bound hτ0 hτ1 hε0 hε
  have hcpos := bacCapacity_pos hτ0 hτ1 hε0 hε
  have hL : 0 < Real.log (1 / δ₀) := Real.log_pos ((one_lt_div hδ0).2 hδ1)
  have hdiff : 0 < ε - ε' := sub_pos.2 hε'lt
  have h1mt : 0 < 1 - τ := sub_pos.2 hτ1
  have hceil : (biasTestSamples τ ε ε' δ₀ : ℝ) <
      16 * τ * (1 - τ) / (ε - ε') ^ 2 * Real.log (1 / δ₀) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hratio : τ * (1 - τ) / ε ^ 2 ≤ 2 / bacCapacity τ ε := by
    have hl2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [one_div, Real.log_inv] at h; linarith
    have hl2_pos : 0 < Real.log 2 := by linarith
    have hmul := (le_div_iff₀ (show 0 < Real.log 2 * τ * (1 - τ) by positivity)).1 hcap_up
    have hcap2 : bacCapacity τ ε * (τ * (1 - τ)) ≤ 2 * ε ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (sq_pos_of_pos hε0) hcpos]
    linarith
  have hmain : 16 * τ * (1 - τ) / (ε - ε') ^ 2 * Real.log (1 / δ₀) ≤
      32 * (ε / (ε - ε')) ^ 2 * Real.log (1 / δ₀) / bacCapacity τ ε := by
    have heq1 : 16 * τ * (1 - τ) / (ε - ε') ^ 2 * Real.log (1 / δ₀) =
        (τ * (1 - τ) / ε ^ 2) * (16 * (ε / (ε - ε')) ^ 2 * Real.log (1 / δ₀)) := by
      field_simp [hε0.ne', hdiff.ne']
    have heq2 : (2 / bacCapacity τ ε) * (16 * (ε / (ε - ε')) ^ 2 * Real.log (1 / δ₀)) =
        32 * (ε / (ε - ε')) ^ 2 * Real.log (1 / δ₀) / bacCapacity τ ε := by ring
    rw [heq1, ← heq2]
    exact mul_le_mul_of_nonneg_right hratio (by positivity)
  linarith

/-! ### Sorted Deduplication and Algorithm 3's `ReductionToGamma` -/

/-- Remove consecutive duplicates from a list, preserving order and converting `Pairwise (· ≤ ·)`
into strict monotonicity `Pairwise (· < ·)`. -/
public def dedupSorted {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x = y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

theorem dedupSorted_length_le {α : Type*} [DecidableEq α] :
    ∀ l : List α, (dedupSorted l).length ≤ l.length
  | [] => le_rfl
  | [_] => le_rfl
  | x :: y :: rest => by
    dsimp only [dedupSorted]
    split_ifs
    · exact (dedupSorted_length_le (y :: rest)).trans (Nat.le_succ _)
    · simpa using Nat.succ_le_succ (dedupSorted_length_le (y :: rest))

theorem mem_dedupSorted {α : Type*} [DecidableEq α] (a : α) :
    ∀ l : List α, a ∈ dedupSorted l ↔ a ∈ l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | x :: y :: rest => by
    dsimp only [dedupSorted]
    split_ifs with h
    · subst h
      rw [mem_dedupSorted a (x :: rest)]
      simp
    · simp [mem_dedupSorted a (y :: rest)]

theorem pairwise_lt_dedupSorted {α : Type*} [LinearOrder α] :
    ∀ l : List α, l.Pairwise (· ≤ ·) → (dedupSorted l).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, h => by
    rw [List.pairwise_cons] at h
    have hrest := pairwise_lt_dedupSorted (y :: rest) h.2
    dsimp only [dedupSorted]
    split_ifs with hxy
    · exact hrest
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, hrest⟩
      rw [mem_dedupSorted] at hz
      have hxz : x ≤ z := h.1 z hz
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact lt_of_le_of_ne hxz hxy
      · have hyz : y ≤ z := (List.pairwise_cons.1 h.2).1 z hz'
        have hxy_lt : x < y := lt_of_le_of_ne (h.1 y (by simp)) hxy
        exact lt_of_lt_of_le hxy_lt hyz

/-- Quantile extraction on a list of intervals `L`: sort ascending, take every `⌈γ |L|⌉`-th entry,
and deduplicate. -/
public noncomputable def extractQuantiles {n : ℕ} (L : List (Fin (n - 1))) (γ : ℝ) :
    List (Fin (n - 1)) :=
  let Lsorted := L.mergeSort (· ≤ ·)
  let step := max 1 (Nat.ceil (γ * (L.length : ℝ)))
  let cnt := L.length / step
  let raw := (List.range cnt).filterMap fun i => Lsorted[((i + 1) * step - 1)]?
  dedupSorted raw

/-- Algorithm 3's `ReductionToGamma` query tree. -/
public noncomputable def reductionToGammaTree {n : ℕ} (hn : 2 ≤ n) (τ ε δ γ : ℝ) :
    QueryTree n (List (Fin (n - 1))) :=
  (bayesLearnTree hn τ ε (bayesLearnIters n τ ε δ γ)).map fun L => extractQuantiles L γ

theorem reductionToGammaTree_eq {n : ℕ} (hn : 2 ≤ n) (τ ε δ γ : ℝ) :
    reductionToGammaTree hn τ ε δ γ =
      (bayesLearnTree hn τ ε (bayesLearnIters n τ ε δ γ)).map fun L =>
        extractQuantiles L γ := by rfl

theorem depth_reductionToGammaTree {n : ℕ} (hn : 2 ≤ n) (τ ε δ γ : ℝ) :
    (reductionToGammaTree hn τ ε δ γ).depth = bayesLearnIters n τ ε δ γ := by
  simp [reductionToGammaTree, QueryTree.depth_map, depth_bayesLearnTree]

theorem extractQuantiles_pairwise_lt {n : ℕ} (L : List (Fin (n - 1))) (γ : ℝ) :
    (extractQuantiles L γ).Pairwise (· < ·) := by
  dsimp only [extractQuantiles]
  refine pairwise_lt_dedupSorted _ ?_
  set Lsorted := L.mergeSort (· ≤ ·)
  set step := max 1 (Nat.ceil (γ * (L.length : ℝ)))
  set cnt := L.length / step
  have hsorted : Lsorted.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := fun a b : Fin (n - 1) => decide (a ≤ b))
      (fun a b c h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun a b => by rcases le_total a b with h | h <;> simp [h]) L
    exact h.imp fun h => of_decide_eq_true h
  have hlen : Lsorted.length = L.length := List.length_mergeSort L
  have hstep : 1 ≤ step := le_max_left _ _
  by_cases hcnt : cnt = 0
  · simp [hcnt]
  · have hLpos : 0 < Lsorted.length := by
      rw [hlen]
      by_contra h0
      have hL0 : L.length = 0 := by omega
      simp [cnt, hL0] at hcnt
    let g : ℕ → Fin (n - 1) := fun i =>
      if h : (i + 1) * step - 1 < Lsorted.length then Lsorted[(i + 1) * step - 1]'h
      else Lsorted[0]'hLpos
    have hfm : ∀ l : List ℕ, (∀ i ∈ l, Lsorted[((i + 1) * step - 1)]? = some (g i)) →
        l.filterMap (fun i => Lsorted[((i + 1) * step - 1)]?) = l.map g := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a as ih =>
        intro hall
        simp only [List.filterMap_cons, List.map_cons, hall a (by simp)]
        rw [ih fun x hx => hall x (by simp [hx])]
    have hraw : ((List.range cnt).filterMap fun i => Lsorted[((i + 1) * step - 1)]?) =
        (List.range cnt).map g := by
      refine hfm _ fun i hi => ?_
      have hi' : i < cnt := List.mem_range.1 hi
      have hmul : (i + 1) * step ≤ L.length :=
        (Nat.mul_le_mul_right step (Nat.succ_le_of_lt hi')).trans (Nat.div_mul_le_self _ _)
      have hpos : 0 < (i + 1) * step := Nat.mul_pos (Nat.succ_pos i) (by omega)
      have hlt : (i + 1) * step - 1 < Lsorted.length := by omega
      simp [g, hlt]
    rw [hraw, List.pairwise_iff_getElem]
    intro i1 i2 hi1 hi2 hlt
    simp only [List.length_map, List.length_range] at hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    have hlt1 : (i1 + 1) * step - 1 < Lsorted.length := by
      have hmul : (i1 + 1) * step ≤ L.length :=
        (Nat.mul_le_mul_right step (Nat.succ_le_of_lt hi1)).trans (Nat.div_mul_le_self _ _)
      have hpos : 0 < (i1 + 1) * step := Nat.mul_pos (Nat.succ_pos i1) (by omega)
      omega
    have hlt2 : (i2 + 1) * step - 1 < Lsorted.length := by
      have hmul : (i2 + 1) * step ≤ L.length :=
        (Nat.mul_le_mul_right step (Nat.succ_le_of_lt hi2)).trans (Nat.div_mul_le_self _ _)
      have hpos : 0 < (i2 + 1) * step := Nat.mul_pos (Nat.succ_pos i2) (by omega)
      omega
    simp only [g, hlt1, hlt2, ↓reduceDIte]
    refine List.pairwise_iff_getElem.1 hsorted _ _ _ _ ?_
    have hlt_mul : (i1 + 1) * step < (i2 + 1) * step :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hpos1 : 0 < (i1 + 1) * step := Nat.mul_pos (Nat.succ_pos i1) (by omega)
    omega

theorem extractQuantiles_length_le {n : ℕ} (L : List (Fin (n - 1))) {γ : ℝ}
    (hγ0 : 0 < γ) :
    (extractQuantiles L γ).length ≤ Nat.floor (1 / γ) := by
  dsimp only [extractQuantiles]
  set Lsorted := L.mergeSort (· ≤ ·)
  set step := max 1 (Nat.ceil (γ * (L.length : ℝ)))
  set cnt := L.length / step
  set raw : List (Fin (n - 1)) :=
    (List.range cnt).filterMap fun i => Lsorted[((i + 1) * step - 1)]?
  have h1 : (dedupSorted raw).length ≤ cnt := by
    refine (dedupSorted_length_le raw).trans ?_
    exact (List.length_filterMap_le _ _).trans (by simp [cnt])
  refine h1.trans ?_
  by_cases hL : L.length = 0
  · simp [cnt, hL]
  · have hLpos : (0 : ℝ) < (L.length : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hL)
    have hstep_ge : γ * (L.length : ℝ) ≤ (step : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
    have hstep_pos : (0 : ℝ) < (step : ℝ) := lt_of_lt_of_le (mul_pos hγ0 hLpos) hstep_ge
    have hcnt_le : (cnt : ℝ) ≤ 1 / γ := by
      have hdiv : (cnt : ℝ) ≤ (L.length : ℝ) / (step : ℝ) := Nat.cast_div_le
      have hdiv2 : (L.length : ℝ) / (step : ℝ) ≤ (L.length : ℝ) / (γ * (L.length : ℝ)) :=
        div_le_div_of_nonneg_left hLpos.le (mul_pos hγ0 hLpos) hstep_ge
      have hsimp : (L.length : ℝ) / (γ * (L.length : ℝ)) = 1 / γ := by
        field_simp [hLpos.ne', hγ0.ne']
      linarith
    exact Nat.le_floor hcnt_le

theorem extractQuantiles_has_good {n : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ)
    {ε γ : ℝ} (hε0 : 0 < ε) (hγ0 : 0 < γ) (L : List (Fin (n - 1)))
    (hgood : γ * (L.length : ℝ) < (goodCount inst.probs τ ε L : ℝ)) :
    ∃ x ∈ extractQuantiles L γ, IsGoodInterval inst.probs τ ε x := by
  classical
  dsimp only [extractQuantiles]
  set Lsorted := L.mergeSort (· ≤ ·)
  set step := max 1 (Nat.ceil (γ * (L.length : ℝ)))
  set cnt := L.length / step
  have hlen : Lsorted.length = L.length := List.length_mergeSort L
  have hperm : Lsorted.Perm L := List.mergeSort_perm L _
  have hgc_eq : goodCount inst.probs τ ε Lsorted = goodCount inst.probs τ ε L :=
    goodCount_perm inst.probs τ ε hperm
  have hgc_ge : step ≤ goodCount inst.probs τ ε Lsorted := by
    rw [hgc_eq]
    have hceil : Nat.ceil (γ * (L.length : ℝ)) ≤ goodCount inst.probs τ ε L :=
      Nat.ceil_le.2 hgood.le
    have hpos : 1 ≤ goodCount inst.probs τ ε L := by
      have : (0 : ℝ) < (goodCount inst.probs τ ε L : ℝ) :=
        lt_of_le_of_lt (mul_nonneg hγ0.le (Nat.cast_nonneg _)) hgood
      exact Nat.pos_of_ne_zero (Nat.cast_pos.1 this).ne'
    exact max_le hpos hceil
  have hstep_pos : 1 ≤ step := le_max_left _ _
  have hsorted : Lsorted.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := fun a b : Fin (n - 1) => decide (a ≤ b))
      (fun a b c h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun a b => by rcases le_total a b with h | h <;> simp [h]) L
    exact h.imp fun h => of_decide_eq_true h
  let S : Finset (Fin Lsorted.length) :=
    Finset.univ.filter fun idx => IsGoodInterval inst.probs τ ε Lsorted[idx]
  have hcard : S.card = goodCount inst.probs τ ε Lsorted := by
    have hcp : ∀ l : List (Fin (n - 1)),
        (Finset.univ.filter fun idx : Fin l.length =>
          IsGoodInterval inst.probs τ ε l[idx]).card = goodCount inst.probs τ ε l := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        change (Finset.univ.filter fun idx : Fin (xs.length + 1) =>
          IsGoodInterval inst.probs τ ε (x :: xs)[idx]).card = _
        rw [Fin.card_filter_univ_succ]
        simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getElem_cons_succ]
        rw [show (Finset.univ.filter fun j : Fin xs.length =>
          IsGoodInterval inst.probs τ ε xs[j.1]).card = goodCount inst.probs τ ε xs from ih]
        by_cases hx : IsGoodInterval inst.probs τ ε x
        · rw [goodCount_cons_of_good _ _ _ hx]; simp [hx, Nat.add_comm]
        · rw [goodCount_cons_of_not_good _ _ _ hx]; simp [hx]
    exact hcp Lsorted
  have hS_ne : S.Nonempty := Finset.card_pos.1 (by omega)
  let a := S.min' hS_ne
  let b := S.max' hS_ne
  have haS : a ∈ S := Finset.min'_mem S hS_ne
  have hbS : b ∈ S := Finset.max'_mem S hS_ne
  have hsub : S ⊆ Finset.Icc a b := fun idx hidx =>
    Finset.mem_Icc.2 ⟨Finset.min'_le S idx hidx, Finset.le_max' S idx hidx⟩
  have hab : a.1 ≤ b.1 := Finset.min'_le S b hbS
  have hcard_le : S.card + a.1 ≤ b.1 + 1 := by
    have h1 := Finset.card_le_card hsub
    have h2 : (Finset.Icc a b).card = b.1 + 1 - a.1 := Fin.card_Icc a b
    omega
  have hab_step : a.1 + step - 1 ≤ b.1 := by omega
  let i : ℕ := a.1 / step
  have hi_eq : (i + 1) * step = (a.1 / step) * step + step := by dsimp [i]; ring
  have hi_lo : a.1 ≤ (i + 1) * step - 1 := by
    have hlt : a.1 < (a.1 / step) * step + step :=
      Nat.lt_div_mul_add (a := a.1) (b := step) (by omega)
    omega
  have hi_hi : (i + 1) * step - 1 ≤ b.1 := by
    have hle : (a.1 / step) * step ≤ a.1 := Nat.div_mul_le_self a.1 step
    omega
  have hi_cnt : i < cnt := by
    have hpos_mul : 0 < (i + 1) * step := Nat.mul_pos (Nat.succ_pos i) (by omega)
    have hmul : (i + 1) * step ≤ L.length := by have := b.2; omega
    have hle : i + 1 ≤ L.length / step := (Nat.le_div_iff_mul_le (by omega)).2 hmul
    omega
  have hidx_lt : (i + 1) * step - 1 < Lsorted.length := by have := b.2; omega
  let idx : Fin Lsorted.length := ⟨(i + 1) * step - 1, hidx_lt⟩
  refine ⟨Lsorted[idx], ?_, ?_⟩
  · rw [mem_dedupSorted, List.mem_filterMap]
    refine ⟨i, List.mem_range.2 hi_cnt, ?_⟩
    simp [idx, hidx_lt]
  · have ha_good : IsGoodInterval inst.probs τ ε Lsorted[a] := (Finset.mem_filter.1 haS).2
    have hb_good : IsGoodInterval inst.probs τ ε Lsorted[b] := (Finset.mem_filter.1 hbS).2
    rw [isGoodInterval_iff_of_mono inst.mono hε0] at ha_good hb_good ⊢
    have hle_a : Lsorted[a] ≤ Lsorted[idx] := by
      rcases eq_or_lt_of_le hi_lo with heq | hlt
      · exact le_of_eq (by congr 1; exact Fin.ext heq)
      · exact List.pairwise_iff_getElem.1 hsorted a.1 idx.1 a.2 idx.2 hlt
    have hle_b : Lsorted[idx] ≤ Lsorted[b] := by
      rcases eq_or_lt_of_le hi_hi with heq | hlt
      · exact le_of_eq (by congr 1; exact Fin.ext heq)
      · exact List.pairwise_iff_getElem.1 hsorted idx.1 b.1 idx.2 b.2 hlt
    have hp1 : (inst.probs ⟨(Lsorted[idx]).1, by have := inst.hn; omega⟩ : ℝ) ≤
        (inst.probs ⟨(Lsorted[b]).1, by have := inst.hn; omega⟩ : ℝ) :=
      inst.mono (Fin.mk_le_mk.2 hle_b)
    have hp2 : (inst.probs ⟨(Lsorted[a]).1 + 1, by have := inst.hn; omega⟩ : ℝ) ≤
        (inst.probs ⟨(Lsorted[idx]).1 + 1, by have := inst.hn; omega⟩ : ℝ) :=
      inst.mono (Fin.mk_le_mk.2 (Nat.add_le_add_right hle_a 1))
    exact ⟨lt_of_le_of_lt hp1 hb_good.1, lt_of_lt_of_le ha_good.2 hp2⟩

/-! ### Linear Screening Scan and Algorithm 3 (`BayesianScreeningSearch`) -/

/-- Linear screening scan over a candidate list `R`: tests `p_{x + 1}` for each `x ∈ R` with `k`
flips and returns the first `x` whose empirical frequency exceeds `T`. -/
public noncomputable def linearScanTree {n : ℕ} (hn : 2 ≤ n) (T : ℝ) (k : ℕ) :
    List (Fin (n - 1)) → QueryTree n (Fin (n - 1))
  | [] => .done ⟨0, by omega⟩
  | x :: xs =>
      (flipCountTree ⟨x.1 + 1, by omega⟩ k).bind fun heads =>
        if T < (heads : ℝ) / (k : ℝ) then .done x
        else linearScanTree hn T k xs

theorem depth_linearScanTree_le {n : ℕ} (hn : 2 ≤ n) (T : ℝ) (k : ℕ) :
    ∀ R : List (Fin (n - 1)), (linearScanTree hn T k R).depth ≤ R.length * k
  | [] => by simp [linearScanTree]
  | x :: xs => by
    dsimp only [linearScanTree]
    have h1 := QueryTree.depth_bind_le (flipCountTree ⟨x.1 + 1, by omega⟩ k)
      (fun heads => if T < (heads : ℝ) / (k : ℝ) then .done x else linearScanTree hn T k xs)
      (B := xs.length * k) (fun heads => by
        split_ifs
        · simp
        · exact depth_linearScanTree_le hn T k xs)
    rw [depth_flipCountTree] at h1
    simp only [List.length_cons]
    linarith

theorem linearScanTree_fail_le {n : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ)
    {ε ε' δ₀ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε'0 : 0 < ε') (hε'lt : ε' < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1)
    {k : ℕ} (hk : biasTestSamples τ ε ε' δ₀ ≤ k) :
    ∀ R : List (Fin (n - 1)),
      R.Pairwise (· < ·) →
      (∃ x ∈ R, IsGoodInterval inst.probs τ ε' x) →
      (((linearScanTree inst.hn (τ - (ε + ε') / 2) k R).run inst.probs).toOuterMeasure
        {j | ¬ IsGoodInterval inst.probs τ ε j}).toReal ≤ (R.length : ℝ) * δ₀ := by
  intro R
  induction R with
  | nil => intro _ h; rcases h with ⟨_, hx, _⟩; cases hx
  | cons x xs ih =>
    intro hpair hgood
    simp only [linearScanTree, List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases hxg' : IsGoodInterval inst.probs τ ε' x
    · have hxg : IsGoodInterval inst.probs τ ε x := hxg'.mono_eps hε'lt.le
      have hp_gt : τ - ε' < (inst.probs ⟨x.1 + 1, by have := inst.hn; omega⟩ : ℝ) :=
        ((isGoodInterval_iff_of_mono inst.mono hε'0 x).1 hxg').2
      have hfail := run_bind_fail_le inst.probs
        (flipCountTree ⟨x.1 + 1, by have := inst.hn; omega⟩ k)
        (fun heads => if τ - (ε + ε') / 2 < (heads : ℝ) / (k : ℝ) then .done x
          else linearScanTree inst.hn (τ - (ε + ε') / 2) k xs)
        (fun heads => τ - (ε + ε') / 2 < (heads : ℝ) / (k : ℝ))
        (IsGoodInterval inst.probs τ ε) (δ1 := δ₀) (δ2 := 0) le_rfl
        (by
          have hset : {m : ℕ | ¬ (τ - (ε + ε') / 2 < (m : ℝ) / (k : ℝ))} =
              {m : ℕ | (m : ℝ) / (k : ℝ) ≤ τ - (ε + ε') / 2} := by ext m; simp
          rw [hset]
          exact flipCountTree_lower_tail inst.probs ⟨x.1 + 1, by have := inst.hn; omega⟩
            hτ0 hτ1 hε'0 hε'lt hε hδ0 hδ1 hp_gt hk)
        (fun heads hheads => by
          simp only [hheads, ↓reduceIte, QueryTree.run_done]
          have h0 : (PMF.pure x).toOuterMeasure {j | ¬ IsGoodInterval inst.probs τ ε j} = 0 := by
            rw [PMF.toOuterMeasure_pure_apply]
            simp [hxg]
          simp [h0])
      have hnn : 0 ≤ (xs.length : ℝ) * δ₀ := by positivity
      linarith
    · rcases hgood with ⟨xstar, hxstar, hxgstar⟩
      have hxstar_xs : xstar ∈ xs := by
        rcases List.mem_cons.1 hxstar with rfl | hmem
        · exact absurd hxgstar hxg'
        · exact hmem
      have hxs_pair : xs.Pairwise (· < ·) := (List.pairwise_cons.1 hpair).2
      have hx_lt_xstar : x < xstar := (List.pairwise_cons.1 hpair).1 xstar hxstar_xs
      have hih := ih hxs_pair ⟨xstar, hxstar_xs, hxgstar⟩
      have hpx_lt : (inst.probs ⟨x.1, by have := inst.hn; omega⟩ : ℝ) < τ + ε := by
        have h1 : (inst.probs ⟨x.1, by have := inst.hn; omega⟩ : ℝ) ≤
            (inst.probs ⟨xstar.1, by have := inst.hn; omega⟩ : ℝ) :=
          inst.mono (Fin.mk_le_mk.2 hx_lt_xstar.le)
        have h2 := ((isGoodInterval_iff_of_mono inst.mono hε'0 xstar).1 hxgstar).1
        linarith
      by_cases hxg : IsGoodInterval inst.probs τ ε x
      · have hfail := run_bind_fail_le inst.probs
          (flipCountTree ⟨x.1 + 1, by have := inst.hn; omega⟩ k)
          (fun heads => if τ - (ε + ε') / 2 < (heads : ℝ) / (k : ℝ) then .done x
            else linearScanTree inst.hn (τ - (ε + ε') / 2) k xs)
          (fun _ => True)
          (IsGoodInterval inst.probs τ ε) (δ1 := 0) (δ2 := (xs.length : ℝ) * δ₀) (by positivity)
          (by simp)
          (fun heads _ => by
            split_ifs
            · simp only [QueryTree.run_done]
              have h0 : (PMF.pure x).toOuterMeasure
                  {j | ¬ IsGoodInterval inst.probs τ ε j} = 0 := by
                rw [PMF.toOuterMeasure_pure_apply]; simp [hxg]
              rw [h0, ENNReal.toReal_zero]; positivity
            · exact hih)
        linarith
      · have hp_le : (inst.probs ⟨x.1 + 1, by have := inst.hn; omega⟩ : ℝ) ≤ τ - ε := by
          by_contra hgt
          push Not at hgt
          exact hxg ((isGoodInterval_iff_of_mono inst.mono (hε'0.trans hε'lt) x).2 ⟨hpx_lt, hgt⟩)
        have hfail := run_bind_fail_le inst.probs
          (flipCountTree ⟨x.1 + 1, by have := inst.hn; omega⟩ k)
          (fun heads => if τ - (ε + ε') / 2 < (heads : ℝ) / (k : ℝ) then .done x
            else linearScanTree inst.hn (τ - (ε + ε') / 2) k xs)
          (fun heads => (heads : ℝ) / (k : ℝ) ≤ τ - (ε + ε') / 2)
          (IsGoodInterval inst.probs τ ε) (δ1 := δ₀) (δ2 := (xs.length : ℝ) * δ₀) (by positivity)
          (by
            have hset : {m : ℕ | ¬ ((m : ℝ) / (k : ℝ) ≤ τ - (ε + ε') / 2)} =
                {m : ℕ | τ - (ε + ε') / 2 < (m : ℝ) / (k : ℝ)} := by ext m; simp
            rw [hset]
            exact flipCountTree_upper_tail inst.probs ⟨x.1 + 1, by have := inst.hn; omega⟩
              hτ0 hτ1 hε'0 hε'lt hε hδ0 hδ1 hp_le hk)
          (fun heads hheads => by
            have hnot : ¬ (τ - (ε + ε') / 2 < (heads : ℝ) / (k : ℝ)) := not_lt.2 hheads
            simp only [hnot, ↓reduceIte]
            exact hih)
        linarith

/-- Pad a strictly increasing list of interval indices `R : List (Fin (n - 1))` with extreme coins
`0` and `n - 1` (Algorithm 3, line 14). -/
public def padCoins {n : ℕ} (hn : 2 ≤ n) (R : List (Fin (n - 1))) : List (Fin n) :=
  dedupSorted ((⟨0, by omega⟩ : Fin n) :: R.map (fun x => ⟨x.1, by omega⟩) ++ [⟨n - 1, by omega⟩])

theorem padCoins_length_le_add_two {n : ℕ} (hn : 2 ≤ n) (R : List (Fin (n - 1))) :
    (padCoins hn R).length ≤ R.length + 2 := by
  refine (dedupSorted_length_le _).trans ?_
  simp

theorem padCoins_spec {n : ℕ} (hn : 2 ≤ n) {R : List (Fin (n - 1))}
    (hpair : R.Pairwise (· < ·)) :
    let P := padCoins hn R
    2 ≤ P.length ∧
    P.length ≤ R.length + 2 ∧
    P.Pairwise (· < ·) ∧
    (∀ h : 0 < P.length, P[0] = ⟨0, by omega⟩) ∧
    (∀ h : 0 < P.length, P[P.length - 1] = ⟨n - 1, by omega⟩) ∧
    (∀ x ∈ R, (⟨x.1, by omega⟩ : Fin n) ∈ P) := by
  dsimp only
  set raw : List (Fin n) :=
    (⟨0, by omega⟩ : Fin n) :: R.map (fun x => ⟨x.1, by omega⟩) ++ [⟨n - 1, by omega⟩]
  have hraw_le : raw.Pairwise (· ≤ ·) := by
    have hmap : (R.map fun x : Fin (n - 1) => (⟨x.1, by omega⟩ : Fin n)).Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      exact hpair.imp fun h => Nat.le_of_lt h
    have happ : (R.map (fun x : Fin (n - 1) => (⟨x.1, by omega⟩ : Fin n)) ++
        [(⟨n - 1, by omega⟩ : Fin n)]).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨hmap, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb; subst hb
      rw [List.mem_map] at ha
      rcases ha with ⟨x, _, rfl⟩
      exact show x.1 ≤ n - 1 by omega
    dsimp only [raw]
    rw [List.cons_append, List.pairwise_cons]
    refine ⟨fun b _ => Nat.zero_le b.1, happ⟩
  have hP_lt : (padCoins hn R).Pairwise (· < ·) := pairwise_lt_dedupSorted raw hraw_le
  have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ padCoins hn R := by
    rw [padCoins, mem_dedupSorted]; simp
  have hn1_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ padCoins hn R := by
    rw [padCoins, mem_dedupSorted]; simp
  have hR_mem : ∀ x ∈ R, (⟨x.1, by omega⟩ : Fin n) ∈ padCoins hn R := by
    intro x hx; rw [padCoins, mem_dedupSorted]
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    right; left; exact ⟨x, hx, rfl⟩
  have hlen_le : (padCoins hn R).length ≤ R.length + 2 := by
    refine (dedupSorted_length_le raw).trans ?_
    simp [raw]
  have hlen_ge : 2 ≤ (padCoins hn R).length := by
    rcases hP : padCoins hn R with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rw [hP] at h0_mem; cases h0_mem
    · rw [hP, List.mem_singleton] at h0_mem hn1_mem
      have : (0 : ℕ) = n - 1 := congrArg Fin.val (h0_mem.trans hn1_mem.symm)
      omega
    · simp
  have hfirst : ∀ h : 0 < (padCoins hn R).length, (padCoins hn R)[0] = ⟨0, by omega⟩ := by
    intro h
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem h0_mem
    cases idx with
    | zero => exact hidx_eq
    | succ k =>
      have hlt := List.pairwise_iff_getElem.1 hP_lt 0 (k + 1) h hidx_lt (Nat.zero_lt_succ k)
      rw [hidx_eq] at hlt
      exact absurd hlt (not_lt.2 (Nat.zero_le _))
  have hlast : ∀ h : 0 < (padCoins hn R).length,
      (padCoins hn R)[(padCoins hn R).length - 1] = ⟨n - 1, by omega⟩ := by
    intro h
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hn1_mem
    by_cases heq : idx = (padCoins hn R).length - 1
    · subst heq; exact hidx_eq
    · have hlt := List.pairwise_iff_getElem.1 hP_lt idx ((padCoins hn R).length - 1)
        hidx_lt (by omega) (by omega)
      rw [hidx_eq] at hlt
      have hle : ((padCoins hn R)[(padCoins hn R).length - 1]'(by omega)).1 ≤ n - 1 := by omega
      exact absurd hlt (not_lt.2 hle)
  exact ⟨hlen_ge, hlen_le, hP_lt, hfirst, hlast, hR_mem⟩

end Papers.arxiv_2311_00840
