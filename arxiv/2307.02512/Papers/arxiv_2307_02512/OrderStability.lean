module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Application of the Deffuant
   model in money exchange", arXiv:2307.02512 (v1), https://arxiv.org/abs/2307.02512. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Papers.arxiv_2307_02512.Basic

import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Order-Statistic Asymptotic Stability via Reverse Majorization

This module formalizes the asymptotic stability of wealth order statistics in the expansive and
over-reversing transaction regime `inf_t |μ(t) - 1 / 2| ≥ 1 / 2` of Hsin-Lun Li, *Application of
the Deffuant model in money exchange* (`arXiv:2307.02512v1`), under standard Lean axioms. Each
pre-transaction vector `m(t)` is a convex combination of `m(t + 1)` and a coordinate transposition
of `m(t + 1)`, giving step-by-step reverse majorization `m(t) ≺ m(t + 1)`, antitonicity of sorted
prefix sums above debt credibility limits, and almost-sure convergence of every order statistic.

## Main declarations

* `bddBelow_range_abs_sub_half`, `half_le_ciInf_abs_sub_half_iff`, `half_le_abs_sub_half_iff`:
  infimum lower bound and equivalence with `μ t ≤ 0 ∨ 1 ≤ μ t` for all `t`.
* `majorizedBy_convex_swap`, `majorizedBy_self_moneyStep_of_half_le_abs_sub_half`:
  majorization of `θ • y + (1 - θ) • (y ∘ π)` by `y`, and `m ≺ moneyStep H U μ m` when
  `U.card ≤ 1` and `1 / 2 ≤ |μ - 1 / 2|`.
* `antitone_prefixSum_incSort_of_majorizedBy_succ`,
  `exists_monotone_tendsto_incSort_of_majorizedBy_succ`,
  `exists_tendsto_incSort_of_majorizedBy_succ`: antitonicity of sorted prefix sums and convergence
  of order statistics under reverse majorization above a lower bound.
* `ae_exists_tendsto_orderStatistic`, `ae_exists_monotone_sum_eq_tendsto_orderStatistic`:
  almost-sure convergence of all wealth order statistics with monotonicity, credibility bounds,
  and total-money conservation.
* `orderStability_joint_nonvacuity`, `orderStability_not_tendsto_abs_sub_half_when_empty_steps`:
  three-agent probability space witnesses inhabiting all compiled hypotheses and showing that
  `|μ(t) - 1 / 2|` need not converge to `1 / 2` when empty social graphs occur infinitely often.

## Source correspondence

* `\label{thm: order}` (Section 2 statement and Section 3 order-statistic stability):
  `bddBelow_range_abs_sub_half`, `ciInf_abs_sub_half_nonneg`, `ciInf_abs_sub_half_le`,
  `half_le_ciInf_abs_sub_half_iff`, `half_le_abs_sub_half_iff`, `one_le_abs_one_sub_two_mul_iff`,
  `moneyStep_bot`, `majorizedBy_convex_swap`,
  `majorizedBy_self_moneyStep_of_half_le_abs_sub_half`,
  `antitone_prefixSum_incSort_of_majorizedBy_succ`,
  `exists_monotone_tendsto_incSort_of_majorizedBy_succ`,
  `exists_tendsto_incSort_of_majorizedBy_succ`,
  `ae_exists_monotone_sum_eq_tendsto_orderStatistic`, `ae_exists_tendsto_orderStatistic`,
  `frequently_orderStabilityGraph_eq_top`, `frequently_orderStabilityGraph_ne_top`,
  `orderStabilityRate_bounds`, `half_lt_abs_orderStabilityRate_sub_half`,
  `half_le_ciInf_abs_orderStabilityRate_sub_half`, `abs_moneyTrajectory_orderStabilityRate_le`,
  `abs_moneyTrajectory_orderStability_le`, `moneyTrajectory_orderStabilityAltRate_eq`,
  `edgeSet_top_subset_candidateSupport_orderStability`,
  `pairwiseSqDispersion_lt_succ_zero_orderStability`, `orderStability_joint_nonvacuity`,
  `orderStability_not_tendsto_abs_sub_half_when_empty_steps`.

## Formalization Notes

* In the proof of `\label{thm: order}` (`arXiv:2307.02512v1`, Section 3), the intermediate step
  claiming `lim_{t → ∞} |μ(t) - 1 / 2| = 1 / 2` applies the second Borel–Cantelli lemma along an
  arbitrary subsequence `(t_k)` on which `|μ(t_k) - 1 / 2| ≥ 1 / 2 + δ`, without ensuring that
  `G(t_k)` contains edges at those times. When `G(2k) = ⊤` and `G(2k + 1) = ⊥` (so `G(t)` is
  complete infinitely many times) while `μ(2k + 1) ∈ [3 / 2, 5 / 2]`, all standing and local
  hypotheses of `\label{thm: order}` hold, yet `|μ(2k + 1) - 1 / 2| ≥ 1` prevents `|μ(t) - 1 / 2|`
  from converging to `1 / 2` (`orderStability_not_tendsto_abs_sub_half_when_empty_steps`).
  The conclusion of `\label{thm: order}` itself holds in full generality—and without requiring
  infinite completeness of `G` or candidate-support coverage—via reverse majorization of the
  wealth vector at each step (`ae_exists_tendsto_orderStatistic`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Sym2 unitInterval

namespace Papers.arxiv_2307_02512

/-! ### Infimum Characterization for `⨅ t, |μ(t) - 1 / 2| ≥ 1 / 2` -/

section InfimumCharacterization

/-- The range of `t ↦ |μ t - 1 / 2|` is always bounded below by `0`, ensuring that the real
infimum `⨅ t : ℕ, |μ t - 1 / 2|` is always a genuine infimum rather than a junk value. -/
theorem bddBelow_range_abs_sub_half (μ : ℕ → ℝ) :
    BddBelow (Set.range fun t : ℕ ↦ |μ t - 1 / 2|) := by
  refine ⟨0, ?_⟩; rintro _ ⟨t, rfl⟩; exact abs_nonneg _

/-- The infimum `⨅ t : ℕ, |μ t - 1 / 2|` is always nonnegative. -/
theorem ciInf_abs_sub_half_nonneg (μ : ℕ → ℝ) : 0 ≤ ⨅ t : ℕ, |μ t - 1 / 2| :=
  le_ciInf fun t ↦ abs_nonneg (μ t - 1 / 2)

/-- Evaluation bound `⨅ s, |μ s - 1 / 2| ≤ |μ t - 1 / 2|` at any step `t : ℕ`. -/
theorem ciInf_abs_sub_half_le (μ : ℕ → ℝ) (t : ℕ) :
    (⨅ s : ℕ, |μ s - 1 / 2|) ≤ |μ t - 1 / 2| :=
  ciInf_le (bddBelow_range_abs_sub_half μ) t

/-- Pointwise characterization of the condition `1 / 2 ≤ ⨅ t : ℕ, |μ t - 1 / 2|`. -/
theorem half_le_ciInf_abs_sub_half_iff {μ : ℕ → ℝ} :
    (1 / 2 : ℝ) ≤ (⨅ t : ℕ, |μ t - 1 / 2|) ↔ ∀ t : ℕ, 1 / 2 ≤ |μ t - 1 / 2| :=
  ⟨fun h t ↦ h.trans (ciInf_abs_sub_half_le μ t), fun h ↦ le_ciInf h⟩

/-- Simp-normal-form companion for `half_le_ciInf_abs_sub_half_iff` (where `1 / 2` normalizes to
`2⁻¹`). -/
@[simp]
theorem inv_two_le_ciInf_abs_sub_inv_two_iff {μ : ℕ → ℝ} :
    (2 : ℝ)⁻¹ ≤ (⨅ t : ℕ, |μ t - (2 : ℝ)⁻¹|) ↔ ∀ t : ℕ, (2 : ℝ)⁻¹ ≤ |μ t - (2 : ℝ)⁻¹| := by
  simpa only [one_div] using (half_le_ciInf_abs_sub_half_iff (μ := μ))

/-- Real-line characterization of `1 / 2 ≤ |x - 1 / 2|` as the union `x ≤ 0 ∨ 1 ≤ x`. -/
@[grind =]
theorem half_le_abs_sub_half_iff {x : ℝ} : 1 / 2 ≤ |x - 1 / 2| ↔ x ≤ 0 ∨ 1 ≤ x := by
  rw [le_abs]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith))⟩

/-- Rescaled equivalence between `1 / 2 ≤ |x - 1 / 2|` and `1 ≤ |1 - 2 * x|`. -/
theorem one_le_abs_one_sub_two_mul_iff {x : ℝ} : 1 ≤ |1 - 2 * x| ↔ 1 / 2 ≤ |x - 1 / 2| := by
  have hscale : |1 - 2 * x| = 2 * |x - 1 / 2| := by
    calc
      |1 - 2 * x| = |(-2) * (x - 1 / 2)| := by ring_nf
      _ = |-2| * |x - 1 / 2| := abs_mul (-2) (x - 1 / 2)
      _ = 2 * |x - 1 / 2| := by norm_num
  rw [hscale]; constructor <;> intro h <;> linarith

end InfimumCharacterization

/-! ### Reverse Majorization and Deterministic Order-Statistic Convergence -/

section ReverseMajorization

/-- Updating money along the empty social graph `⊥` leaves every wealth vector unchanged,
regardless of the candidate finset `U` and transaction rate `μ`. -/
@[simp, grind =]
theorem moneyStep_bot {n : ℕ} (U : Finset (Sym2 (Fin n))) (μ : ℝ) (m : Fin n → ℝ) :
    moneyStep (⊥ : SimpleGraph (Fin n)) U μ m = m := by
  refine moneyStep_eq_self_of_disjoint ?_ μ m
  simp

/-- Any convex combination `θ • y + (1 - θ) • (y ∘ π)` of a vector `y : Fin n → ℝ` with a
coordinate permutation `y ∘ π` (`0 ≤ θ ≤ 1`) is majorized by `y`. -/
theorem majorizedBy_convex_swap {n : ℕ} (y : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    TauCeti.MajorizedBy (θ • y + (1 - θ) • (y ∘ π)) y := by
  let x : Fin n → ℝ := θ • y + (1 - θ) • (y ∘ π)
  rw [TauCeti.majorizedBy_def, TauCeti.weaklySupermajorizedBy_def]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [← TauCeti.prefixSum_min k (TauCeti.incSort y),
      ← TauCeti.prefixSum_min k (TauCeti.incSort x)]
    set m : ℕ := min k n
    have hm : m ≤ n := min_le_right k n
    let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < m
    have hAcard : A.card = m := by
      have hbij : A = Finset.univ.map (Fin.castLEEmb hm) := by
        ext i
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]
        exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      rw [hbij, Finset.card_map, Finset.card_fin]
    let S : Finset (Fin n) := A.map (Tuple.sort x).toEmbedding
    have hScard : S.card = m := by rw [Finset.card_map, hAcard]
    have hps_x : TauCeti.prefixSum m (TauCeti.incSort x) = ∑ j ∈ S, x j := by
      rw [TauCeti.prefixSum_def, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TauCeti.incSort_def]
      rfl
    have hexp :
        ∑ j ∈ S, x j =
          θ * (∑ j ∈ S, y j) + (1 - θ) * (∑ j ∈ S.map π.toEmbedding, y j) := by
      dsimp only [x]
      rw [Finset.sum_map S π.toEmbedding y]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.coe_toEmbedding]
    have hS1 : TauCeti.prefixSum m (TauCeti.incSort y) ≤ ∑ j ∈ S, y j := by
      simpa only [hScard] using TauCeti.prefixSum_incSort_le_sum y S
    have hS2 : TauCeti.prefixSum m (TauCeti.incSort y) ≤ ∑ j ∈ S.map π.toEmbedding, y j := by
      have hmap_card : (S.map π.toEmbedding).card = m := by rw [Finset.card_map, hScard]
      simpa only [hmap_card] using TauCeti.prefixSum_incSort_le_sum y (S.map π.toEmbedding)
    have h1mθ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    rw [hps_x, hexp]
    calc
      TauCeti.prefixSum m (TauCeti.incSort y)
        = θ * TauCeti.prefixSum m (TauCeti.incSort y) +
            (1 - θ) * TauCeti.prefixSum m (TauCeti.incSort y) := by ring
      _ ≤ θ * (∑ j ∈ S, y j) + (1 - θ) * (∑ j ∈ S.map π.toEmbedding, y j) :=
            add_le_add (mul_le_mul_of_nonneg_left hS1 hθ0)
              (mul_le_mul_of_nonneg_left hS2 h1mθ)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Finset.sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp π y]
    ring

/-- Reverse majorization under expansive or over-reversing transactions: whenever `U.card ≤ 1`
and `1 / 2 ≤ |μ - 1 / 2|`, the pre-transaction wealth vector `m` is majorized by the
post-transaction wealth vector `moneyStep H U μ m`. -/
theorem majorizedBy_self_moneyStep_of_half_le_abs_sub_half {n : ℕ} {H : SimpleGraph (Fin n)}
    {U : Finset (Sym2 (Fin n))} {μ : ℝ} (m : Fin n → ℝ)
    (hcard : U.card ≤ 1) (hμ : 1 / 2 ≤ |μ - 1 / 2|) :
    TauCeti.MajorizedBy m (moneyStep H U μ m) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, moneyStep_empty]; exact TauCeti.MajorizedBy.refl m
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    induction e using Sym2.ind with
    | _ p q =>
      by_cases hadj : H.Adj p q
      · let y : Fin n → ℝ := moneyStep H {s(p, q)} μ m
        have h1 : 1 ≤ |1 - 2 * μ| := one_le_abs_one_sub_two_mul_iff.mpr hμ
        have hne : 1 - 2 * μ ≠ 0 := fun hzero ↦ by rw [hzero, abs_zero] at h1; linarith
        have habs_inv : |1 / (1 - 2 * μ)| ≤ 1 := by
          rw [abs_div, abs_one]; exact div_le_one_of_le₀ h1 (abs_nonneg _)
        rcases abs_le.mp habs_inv with ⟨hinv_lo, hinv_hi⟩
        let θ : ℝ := 1 / 2 + (1 / 2) * (1 / (1 - 2 * μ))
        have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
        have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
        have hm_eq : m = θ • y + (1 - θ) • (y ∘ Equiv.swap p q) := by
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
          by_cases hip : i = p
          · subst hip; rw [Equiv.swap_apply_left]
            change m i = θ * moneyStep H {s(i, q)} μ m i + (1 - θ) * moneyStep H {s(i, q)} μ m q
            rw [moneyStep_singleton_left hadj μ m, moneyStep_singleton_right hadj μ m]
            dsimp [θ]; field_simp [hne]; ring
          · by_cases hiq : i = q
            · subst hiq; rw [Equiv.swap_apply_right]
              change m i = θ * moneyStep H {s(p, i)} μ m i + (1 - θ) * moneyStep H {s(p, i)} μ m p
              rw [moneyStep_singleton_right hadj μ m, moneyStep_singleton_left hadj μ m]
              dsimp [θ]; field_simp [hne]; ring
            · rw [Equiv.swap_apply_of_ne_of_ne hip hiq]
              change m i = θ * moneyStep H {s(p, q)} μ m i + (1 - θ) * moneyStep H {s(p, q)} μ m i
              rw [moneyStep_singleton_of_ne H μ m hip hiq]; ring
        change TauCeti.MajorizedBy m y
        rw [hm_eq]
        exact majorizedBy_convex_swap y (Equiv.swap p q) hθ0 hθ1
      · rw [moneyStep_singleton_of_not_adj hadj μ m]; exact TauCeti.MajorizedBy.refl m

/-- If a sequence of vectors `(m t)` satisfies `m t ≺ m (t + 1)` at every time step, then every
prefix sum of the increasing rearrangement `TauCeti.incSort (m t)` is `Antitone` in `t`. -/
theorem antitone_prefixSum_incSort_of_majorizedBy_succ {n : ℕ} {m : ℕ → Fin n → ℝ}
    (hmaj : ∀ t : ℕ, TauCeti.MajorizedBy (m t) (m (t + 1))) (k : ℕ) :
    Antitone (fun t ↦ TauCeti.prefixSum k (TauCeti.incSort (m t))) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  exact TauCeti.weaklySupermajorizedBy_def.mp (hmaj t).weaklySupermajorizedBy k

/-- Deterministic convergence of increasing rearrangements under reverse majorization: if
`m t ≺ m (t + 1)` for all `t` and `b ≤ m t` coordinatewise for a time-independent lower bound `b`,
then `TauCeti.incSort (m t)` converges coordinatewise as `t → ∞` to a monotone vector `L`
satisfying total-sum conservation `∑ i, L i = ∑ i, m 0 i` and sorted lower bounds
`TauCeti.incSort b ≤ L`. -/
theorem exists_monotone_tendsto_incSort_of_majorizedBy_succ {n : ℕ} {m : ℕ → Fin n → ℝ}
    {b : Fin n → ℝ} (hmaj : ∀ t : ℕ, TauCeti.MajorizedBy (m t) (m (t + 1)))
    (hb : ∀ (t : ℕ) (i : Fin n), b i ≤ m t i) :
    ∃ L : Fin n → ℝ, Monotone L ∧ (∑ i : Fin n, L i = ∑ i : Fin n, m 0 i) ∧
      (∀ i : Fin n, TauCeti.incSort b i ≤ L i) ∧
      ∀ i : Fin n, Filter.Tendsto (fun t ↦ TauCeti.incSort (m t) i) Filter.atTop (nhds (L i)) := by
  let P : ℕ → ℕ → ℝ := fun k t ↦ TauCeti.prefixSum k (TauCeti.incSort (m t))
  have hbdd : ∀ k : ℕ, BddBelow (Set.range (P k)) := fun k ↦
    ⟨TauCeti.prefixSum k (TauCeti.incSort b), by
      rintro _ ⟨t, rfl⟩; exact TauCeti.prefixSum_mono k (TauCeti.incSort_mono (hb t))⟩
  have htend_P : ∀ k : ℕ, Filter.Tendsto (P k) Filter.atTop (nhds (⨅ t : ℕ, P k t)) :=
    fun k ↦ tendsto_atTop_ciInf (antitone_prefixSum_incSort_of_majorizedBy_succ hmaj k) (hbdd k)
  let L : Fin n → ℝ := fun i ↦ (⨅ t : ℕ, P (i.val + 1) t) - ⨅ t : ℕ, P i.val t
  have hconv : ∀ i : Fin n,
      Filter.Tendsto (fun t ↦ TauCeti.incSort (m t) i) Filter.atTop (nhds (L i)) := fun i ↦ by
    have hdiff : (fun t ↦ TauCeti.incSort (m t) i) = fun t ↦ P (i.val + 1) t - P i.val t := by
      ext t; have hsucc := TauCeti.prefixSum_succ i.isLt (TauCeti.incSort (m t))
      dsimp [P]; linarith
    rw [hdiff]; exact (htend_P (i.val + 1)).sub (htend_P i.val)
  have hmono : Monotone L := fun i j hij ↦ le_of_tendsto_of_tendsto (hconv i) (hconv j)
    (Filter.Eventually.of_forall fun t ↦ TauCeti.incSort_monotone (m t) hij)
  have hsum_const : ∀ t : ℕ, ∑ i : Fin n, m t i = ∑ i : Fin n, m 0 i := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => rw [← (hmaj t).sum_eq, ih]
  have hsum : ∑ i : Fin n, L i = ∑ i : Fin n, m 0 i := by
    have htend_finset : ∀ s : Finset (Fin n), Filter.Tendsto
        (fun t ↦ ∑ i ∈ s, TauCeti.incSort (m t) i) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hconv a).add ih
    have htend_sum := htend_finset Finset.univ
    have heq_const :
        (fun t ↦ ∑ i : Fin n, TauCeti.incSort (m t) i) = fun _ ↦ ∑ i : Fin n, m 0 i := by
      ext t; rw [TauCeti.sum_incSort, hsum_const t]
    rw [heq_const] at htend_sum; exact tendsto_nhds_unique htend_sum tendsto_const_nhds
  exact ⟨L, hmono, hsum,
    fun i ↦ ge_of_tendsto' (hconv i) fun t ↦ TauCeti.incSort_mono (hb t) i, hconv⟩

/-- Coordinatewise convergence of each order statistic `TauCeti.incSort (m t) i` for any sequence
`(m t)` satisfying step-by-step reverse majorization above a lower bound `b`. -/
theorem exists_tendsto_incSort_of_majorizedBy_succ {n : ℕ} {m : ℕ → Fin n → ℝ}
    {b : Fin n → ℝ} (hmaj : ∀ t : ℕ, TauCeti.MajorizedBy (m t) (m (t + 1)))
    (hb : ∀ (t : ℕ) (i : Fin n), b i ≤ m t i) (i : Fin n) :
    ∃ L : ℝ, Filter.Tendsto (fun t ↦ TauCeti.incSort (m t) i) Filter.atTop (nhds L) := by
  obtain ⟨L, _, _, _, hconv⟩ := exists_monotone_tendsto_incSort_of_majorizedBy_succ hmaj hb
  exact ⟨L i, hconv i⟩

end ReverseMajorization

/-! ### Almost-Sure Asymptotic Stability of Wealth Order Statistics -/

section OrderStabilityTheorem

/-- Almost-sure convergence of the vector of wealth order statistics to a monotone limit vector
preserving total initial wealth and respecting sorted debt credibility bounds whenever
`1 / 2 ≤ ⨅ t : ℕ, |μ t ω - 1 / 2|` holds almost surely. -/
theorem ae_exists_monotone_sum_eq_tendsto_orderStatistic {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {G : ℕ → SimpleGraph (Fin n)} {U : ℕ → Ω → Finset (Sym2 (Fin n))}
    {μ : ℕ → Ω → ℝ} {m₀ : Fin n → Ω → ℝ} {d : Fin n → ℝ} {P : Measure Ω}
    [inst : IsMoneyExchange G U μ m₀ d P]
    (hμ : ∀ᵐ ω ∂P, (1 / 2 : ℝ) ≤ ⨅ t : ℕ, |μ t ω - 1 / 2|) :
    ∀ᵐ ω ∂P, ∃ L : Fin n → ℝ, Monotone L ∧ (∑ i : Fin n, L i = ∑ i : Fin n, m₀ i ω) ∧
      (∀ i : Fin n, TauCeti.incSort (-d) i ≤ L i) ∧ ∀ i : Fin n,
        Filter.Tendsto (fun t ↦ TauCeti.incSort (fun j ↦ moneyTrajectory G U μ m₀ t j ω) i)
          Filter.atTop (nhds (L i)) := by
  refine hμ.mono fun ω hω ↦ ?_
  have hμ_all : ∀ t : ℕ, 1 / 2 ≤ |μ t ω - 1 / 2| := half_le_ciInf_abs_sub_half_iff.mp hω
  let m : ℕ → Fin n → ℝ := fun t j ↦ moneyTrajectory G U μ m₀ t j ω
  have hmaj : ∀ t : ℕ, TauCeti.MajorizedBy (m t) (m (t + 1)) := fun t ↦ by
    rw [show m (t + 1) = moneyStep (G t) (U t ω) (μ t ω) (m t) from
      funext fun j ↦ moneyTrajectory_succ G U μ m₀ t j ω]
    exact majorizedBy_self_moneyStep_of_half_le_abs_sub_half (m t)
      (inst.card_U_le_one t ω) (hμ_all t)
  have hrec := exists_monotone_tendsto_incSort_of_majorizedBy_succ (b := -d) hmaj
    (fun t j ↦ inst.credibility_le t j ω)
  simpa only [m, moneyTrajectory_zero] using hrec

/-- Almost-sure asymptotic stability of every wealth order statistic `m_{(i)}(t)` in an
`IsMoneyExchange` process satisfying `∀ᵐ ω ∂P, 1 / 2 ≤ ⨅ t : ℕ, |μ t ω - 1 / 2|`. -/
theorem ae_exists_tendsto_orderStatistic {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {G : ℕ → SimpleGraph (Fin n)} {U : ℕ → Ω → Finset (Sym2 (Fin n))}
    {μ : ℕ → Ω → ℝ} {m₀ : Fin n → Ω → ℝ} {d : Fin n → ℝ} {P : Measure Ω}
    [IsMoneyExchange G U μ m₀ d P]
    (hμ : ∀ᵐ ω ∂P, (1 / 2 : ℝ) ≤ ⨅ t : ℕ, |μ t ω - 1 / 2|) :
    ∀ᵐ ω ∂P, ∀ i : Fin n, ∃ L : ℝ,
      Filter.Tendsto (fun t ↦ TauCeti.incSort (fun j ↦ moneyTrajectory G U μ m₀ t j ω) i)
        Filter.atTop (nhds L) := by
  refine (ae_exists_monotone_sum_eq_tendsto_orderStatistic
    (G := G) (U := U) (μ := μ) (m₀ := m₀) (d := d) (P := P) hμ).mono ?_
  rintro ω ⟨L, _, _, _, hconv⟩ i; exact ⟨L i, hconv i⟩

end OrderStabilityTheorem

/-! ### Three-Agent Intended-Domain Witness and Proof-Step Counterexample -/

section OrderStabilityWitness

/-- Product probability measure on `ThreeAgentSample` for the order-stability witnesses. -/
noncomputable def orderStabilityMeasure : Measure ThreeAgentSample :=
  Measure.infinitePi fun _ ↦ (volume : Measure I)

private lemma orderStabilityMeasure_def :
    orderStabilityMeasure = Measure.infinitePi fun _ ↦ (volume : Measure I) := by rfl

/-- `orderStabilityMeasure` is a probability measure on `ThreeAgentSample`. -/
instance instIsProbabilityMeasureOrderStability :
    IsProbabilityMeasure orderStabilityMeasure := by
  rw [orderStabilityMeasure_def]; infer_instance

/-- Time-varying three-agent social graph alternating between the complete graph `⊤` at even times
and the empty graph `⊥` at odd times. -/
def orderStabilityGraph (t : ℕ) : SimpleGraph (Fin 3) := if Even t then ⊤ else ⊥

/-- Explicit formula for `orderStabilityGraph`. -/
theorem orderStabilityGraph_def (t : ℕ) : orderStabilityGraph t = if Even t then ⊤ else ⊥ := by
  rfl

@[simp, grind =]
theorem orderStabilityGraph_of_even {t : ℕ} (ht : Even t) : orderStabilityGraph t = ⊤ := by
  rw [orderStabilityGraph_def]; exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht)

@[simp, grind =]
theorem orderStabilityGraph_of_not_even {t : ℕ} (ht : ¬ Even t) : orderStabilityGraph t = ⊥ := by
  rw [orderStabilityGraph_def]; exact ite_eq_right_iff.mpr fun hev ↦ False.elim (ht hev)

/-- `orderStabilityGraph` equals the complete graph `⊤` infinitely many times. -/
theorem frequently_orderStabilityGraph_eq_top :
    ∃ᶠ t in Filter.atTop, orderStabilityGraph t = ⊤ := by
  rw [Filter.frequently_atTop]
  exact fun N ↦ ⟨2 * N, by omega, orderStabilityGraph_of_even (even_two_mul N)⟩

/-- `orderStabilityGraph` is genuinely time-varying: it is strictly non-complete infinitely many
times. -/
theorem frequently_orderStabilityGraph_ne_top :
    ∃ᶠ t in Filter.atTop, orderStabilityGraph t ≠ ⊤ := by
  rw [Filter.frequently_atTop]; intro N
  refine ⟨2 * N + 1, by omega, fun hbot ↦ ?_⟩
  rw [orderStabilityGraph_of_not_even (Nat.not_even_two_mul_add_one N)] at hbot
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by simp
  rw [← hbot] at hadj; simp at hadj

private noncomputable def orderStabilityEdgeChoice (x : I) : Finset (Sym2 (Fin 3)) :=
  if (x : ℝ) < 1 / 3 then {s(0, 1)} else if (x : ℝ) < 2 / 3 then {s(1, 2)} else {s(0, 2)}

/-- I.i.d. candidate-pair process on `ThreeAgentSample` assigning probability `1 / 3` to each of
the three off-diagonal pairs `{s(0, 1)}`, `{s(1, 2)}`, and `{s(0, 2)}`. -/
noncomputable def orderStabilityCandidates (t : ℕ) (ω : ThreeAgentSample) :
    Finset (Sym2 (Fin 3)) :=
  orderStabilityEdgeChoice (ω (Sum.inr t))

/-- Independent continuous initial wealths on `ThreeAgentSample`, supported on `[0, 1]`, `[2, 3]`,
and `[4, 5]` for agents `0`, `1`, and `2`. -/
noncomputable def orderStabilityInitialMoney (i : Fin 3) (ω : ThreeAgentSample) : ℝ :=
  2 * (i.1 : ℝ) + 1 * (ω (Sum.inl (Sum.inl i)) : ℝ)

/-- Explicit formula for `orderStabilityInitialMoney`. -/
theorem orderStabilityInitialMoney_def (i : Fin 3) (ω : ThreeAgentSample) :
    orderStabilityInitialMoney i ω = 2 * (i.1 : ℝ) + 1 * (ω (Sum.inl (Sum.inl i)) : ℝ) := by rfl

/-- Expansive negative transaction-rate process on `ThreeAgentSample`, taking values in
`[-1 / 2 ^ (t + 3), -1 / 2 ^ (t + 4)] ⊂ (-∞, 0)` at step `t`. -/
noncomputable def orderStabilityRate (t : ℕ) (ω : ThreeAgentSample) : ℝ :=
  -(1 / (2 : ℝ) ^ (t + 4)) - (1 / (2 : ℝ) ^ (t + 4)) * (ω (Sum.inl (Sum.inr t)) : ℝ)

/-- Explicit formula for `orderStabilityRate`. -/
theorem orderStabilityRate_def (t : ℕ) (ω : ThreeAgentSample) :
    orderStabilityRate t ω =
      -(1 / (2 : ℝ) ^ (t + 4)) - (1 / (2 : ℝ) ^ (t + 4)) * (ω (Sum.inl (Sum.inr t)) : ℝ) := by
  rfl

/-- Credibility limit vector `d = (10, 10, 10)` for the three-agent order-stability witnesses. -/
def orderStabilityCredibility : Fin 3 → ℝ := fun _ ↦ 10

/-- Explicit formula for `orderStabilityCredibility`. -/
@[simp, grind =]
theorem orderStabilityCredibility_apply (i : Fin 3) : orderStabilityCredibility i = 10 := by rfl

/-- Modified transaction-rate process that agrees with `orderStabilityRate` on even steps (when
`orderStabilityGraph (2k) = ⊤`) and takes values in `[3 / 2, 5 / 2]` on odd steps (when
`orderStabilityGraph (2k + 1) = ⊥`). -/
noncomputable def orderStabilityAltRate (t : ℕ) (ω : ThreeAgentSample) : ℝ :=
  if Even t then orderStabilityRate t ω else 3 / 2 + 1 * (ω (Sum.inl (Sum.inr t)) : ℝ)

/-- Explicit formula for `orderStabilityAltRate`. -/
theorem orderStabilityAltRate_def (t : ℕ) (ω : ThreeAgentSample) :
    orderStabilityAltRate t ω =
      if Even t then orderStabilityRate t ω else 3 / 2 + 1 * (ω (Sum.inl (Sum.inr t)) : ℝ) := by
  rfl

@[simp, grind =]
theorem orderStabilityAltRate_of_even {t : ℕ} (ht : Even t) (ω : ThreeAgentSample) :
    orderStabilityAltRate t ω = orderStabilityRate t ω := by
  rw [orderStabilityAltRate_def]; exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht)

@[simp, grind =]
theorem orderStabilityAltRate_of_not_even {t : ℕ} (ht : ¬ Even t) (ω : ThreeAgentSample) :
    orderStabilityAltRate t ω = 3 / 2 + 1 * (ω (Sum.inl (Sum.inr t)) : ℝ) := by
  rw [orderStabilityAltRate_def]; exact ite_eq_right_iff.mpr fun hev ↦ False.elim (ht hev)

private lemma measurable_orderStabilityEdgeChoice : Measurable orderStabilityEdgeChoice := by
  unfold orderStabilityEdgeChoice
  have hm : Measurable (fun x : I ↦ (x : ℝ)) := measurable_subtype_coe
  refine Measurable.ite (measurableSet_lt hm measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const

private lemma orderStabilityCandidates_card_le_one (t : ℕ) (ω : ThreeAgentSample) :
    (orderStabilityCandidates t ω).card ≤ 1 := by
  unfold orderStabilityCandidates orderStabilityEdgeChoice; split_ifs <;> simp

private lemma orderStabilityCandidates_not_isDiag (t : ℕ) (ω : ThreeAgentSample)
    {e : Sym2 (Fin 3)} (he : e ∈ orderStabilityCandidates t ω) : ¬ e.IsDiag := by
  unfold orderStabilityCandidates orderStabilityEdgeChoice at he
  split_ifs at he <;> (rw [Finset.mem_singleton] at he; subst he; decide)

private lemma orderStabilityCandidates_ne_empty (t : ℕ) (ω : ThreeAgentSample) :
    orderStabilityCandidates t ω ≠ ∅ := by
  unfold orderStabilityCandidates orderStabilityEdgeChoice; split_ifs <;> simp

private lemma nullSingleton_affine_orderStability (idx : (Fin 3 ⊕ ℕ) ⊕ ℕ) {a b : ℝ} (hb : b ≠ 0) :
    NullSingletonClass
      (Measure.map (fun ω : ThreeAgentSample ↦ a + b * (ω idx : ℝ)) orderStabilityMeasure) := by
  let f : I → ℝ := fun x ↦ a + b * (x : ℝ)
  have hf : Measurable f := measurable_const.add (measurable_const.mul measurable_subtype_coe)
  have heval : Measurable (fun ω : ThreeAgentSample ↦ ω idx) := measurable_pi_apply idx
  have hcomp : Measure.map (fun ω : ThreeAgentSample ↦ a + b * (ω idx : ℝ)) orderStabilityMeasure =
      Measure.map f (volume : Measure I) := by
    change Measure.map (f ∘ fun ω : ThreeAgentSample ↦ ω idx) orderStabilityMeasure = _
    rw [← Measure.map_map hf heval, orderStabilityMeasure_def,
      Measure.infinitePi_map_eval (fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) idx]
  rw [hcomp]; refine ⟨fun c ↦ ?_⟩
  rw [Measure.map_apply hf (measurableSet_singleton c)]
  have hsub : (f ⁻¹' {c}).Subsingleton := fun x hx y hy ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f] at hx hy
    exact Subtype.ext (mul_left_cancel₀ hb (by linarith))
  exact hsub.measure_zero _

private lemma isMoneyExchange_of_affine_rate (G : ℕ → SimpleGraph (Fin 3))
    (a b : ℕ → ℝ) (μ : ℕ → ThreeAgentSample → ℝ)
    (hμ_eq : ∀ t ω, μ t ω = a t + b t * (ω (Sum.inl (Sum.inr t)) : ℝ)) (hb_ne : ∀ t, b t ≠ 0)
    (hμ_ne_zero : ∀ t ω, μ t ω ≠ 0) (hcred : ∀ t i ω, -orderStabilityCredibility i ≤
      moneyTrajectory G orderStabilityCandidates μ orderStabilityInitialMoney t i ω) :
    IsMoneyExchange G orderStabilityCandidates μ orderStabilityInitialMoney
      orderStabilityCredibility orderStabilityMeasure where
  measurable_m0 i := measurable_const.add (measurable_const.mul
    (measurable_subtype_coe.comp (measurable_pi_apply (Sum.inl (Sum.inl i)))))
  measurable_μ t := by
    rw [show μ t = fun ω ↦ a t + b t * (ω (Sum.inl (Sum.inr t)) : ℝ) from funext (hμ_eq t)]
    exact measurable_const.add (measurable_const.mul
      (measurable_subtype_coe.comp (measurable_pi_apply (Sum.inl (Sum.inr t)))))
  indep_m0_μ := by
    let hcoord : ((Fin 3 ⊕ ℕ) ⊕ ℕ) → I → ℝ := fun idx x ↦ match idx with
      | Sum.inl (Sum.inl i) => 2 * (i.1 : ℝ) + 1 * (x : ℝ)
      | Sum.inl (Sum.inr t) => a t + b t * (x : ℝ)
      | Sum.inr _ => 0
    have hh : ∀ idx, Measurable (hcoord idx) := by
      rintro ((i | t) | _)
      · exact measurable_const.add (measurable_const.mul measurable_subtype_coe)
      · exact measurable_const.add (measurable_const.mul measurable_subtype_coe)
      · exact measurable_const
    have hpre := iIndepFun.precomp (f := fun idx (ω : ThreeAgentSample) ↦ hcoord idx (ω idx))
      Sum.inl_injective
      (iIndepFun_infinitePi (P := fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) hh)
    have heq : (fun k (ω : ThreeAgentSample) ↦ hcoord (Sum.inl k) (ω (Sum.inl k))) =
        Sum.elim orderStabilityInitialMoney μ := by
      ext (i | t) ω
      · rfl
      · exact (hμ_eq t ω).symm
    simpa [orderStabilityMeasure_def, heq] using hpre
  nullSingleton_m0 i := nullSingleton_affine_orderStability (Sum.inl (Sum.inl i)) one_ne_zero
  nullSingleton_μ t := by
    rw [show μ t = fun ω ↦ a t + b t * (ω (Sum.inl (Sum.inr t)) : ℝ) from funext (hμ_eq t)]
    exact nullSingleton_affine_orderStability (Sum.inl (Sum.inr t)) (hb_ne t)
  d_pos _ := by norm_num [orderStabilityCredibility]
  credibility_le := hcred
  measurable_U t := measurable_orderStabilityEdgeChoice.comp (measurable_pi_apply (Sum.inr t))
  iIndepFun_U := by
    let hcoord : ((Fin 3 ⊕ ℕ) ⊕ ℕ) → I → Finset (Sym2 (Fin 3)) :=
      fun _ x ↦ orderStabilityEdgeChoice x
    exact iIndepFun.precomp (f := fun idx (ω : ThreeAgentSample) ↦ hcoord idx (ω idx))
      Sum.inr_injective (iIndepFun_infinitePi
        (P := fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I))
        (fun _ ↦ measurable_orderStabilityEdgeChoice))
  identDistrib_U t := by
    have hmt : Measurable (fun ω : ThreeAgentSample ↦ ω (Sum.inr t)) :=
      measurable_pi_apply (Sum.inr t)
    have hm0 : Measurable (fun ω : ThreeAgentSample ↦ ω (Sum.inr 0)) :=
      measurable_pi_apply (Sum.inr 0)
    refine ⟨(measurable_orderStabilityEdgeChoice.comp hmt).aemeasurable,
      (measurable_orderStabilityEdgeChoice.comp hm0).aemeasurable, ?_⟩
    change Measure.map (orderStabilityEdgeChoice ∘ fun ω : ThreeAgentSample ↦ ω (Sum.inr t))
        orderStabilityMeasure =
      Measure.map (orderStabilityEdgeChoice ∘ fun ω : ThreeAgentSample ↦ ω (Sum.inr 0))
        orderStabilityMeasure
    rw [← Measure.map_map measurable_orderStabilityEdgeChoice hmt,
      ← Measure.map_map measurable_orderStabilityEdgeChoice hm0, orderStabilityMeasure_def,
      Measure.infinitePi_map_eval (fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) (Sum.inr t),
      Measure.infinitePi_map_eval (fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) (Sum.inr 0)]
  card_U_le_one := orderStabilityCandidates_card_le_one
  not_isDiag_of_mem_U t ω _ he := orderStabilityCandidates_not_isDiag t ω he
  U_eq_empty_iff_μ_eq_zero t ω :=
    ⟨fun h ↦ False.elim (orderStabilityCandidates_ne_empty t ω h),
      fun h ↦ False.elim (hμ_ne_zero t ω h)⟩

/-- Bounds on `orderStabilityRate`: every step satisfies
`-1 / 2 ^ (t + 3) ≤ orderStabilityRate t ω ≤ -1 / 2 ^ (t + 4) < 0`. -/
theorem orderStabilityRate_bounds (t : ℕ) (ω : ThreeAgentSample) :
    -(1 / (2 : ℝ) ^ (t + 3)) ≤ orderStabilityRate t ω ∧
      orderStabilityRate t ω ≤ -(1 / (2 : ℝ) ^ (t + 4)) ∧ orderStabilityRate t ω < 0 := by
  rw [orderStabilityRate_def]
  have hx := (ω (Sum.inl (Sum.inr t))).2
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (t + 4) := by positivity
  have hpow : (1 : ℝ) / (2 : ℝ) ^ (t + 3) = 2 * (1 / (2 : ℝ) ^ (t + 4)) := by
    rw [pow_succ (2 : ℝ) (t + 3)]; ring
  exact ⟨by rw [hpow]; nlinarith [hx.2], by nlinarith [hx.1], by nlinarith [hx.1]⟩

/-- Strict inequality `1 / 2 < |orderStabilityRate t ω - 1 / 2|` at every step and sample. -/
theorem half_lt_abs_orderStabilityRate_sub_half (t : ℕ) (ω : ThreeAgentSample) :
    (1 / 2 : ℝ) < |orderStabilityRate t ω - 1 / 2| := by
  have hneg := (orderStabilityRate_bounds t ω).2.2
  rw [abs_of_neg (by linarith : orderStabilityRate t ω - 1 / 2 < 0)]; linarith

/-- Uniform infimum bound `1 / 2 ≤ ⨅ t : ℕ, |orderStabilityRate t ω - 1 / 2|` for every sample. -/
theorem half_le_ciInf_abs_orderStabilityRate_sub_half (ω : ThreeAgentSample) :
    (1 / 2 : ℝ) ≤ ⨅ t : ℕ, |orderStabilityRate t ω - 1 / 2| :=
  half_le_ciInf_abs_sub_half_iff.mpr fun t ↦ (half_lt_abs_orderStabilityRate_sub_half t ω).le

private lemma abs_moneyStep_le_mul {n : ℕ} (H : SimpleGraph (Fin n))
    {U : Finset (Sym2 (Fin n))} (hcard : U.card ≤ 1) (μ : ℝ) {m : Fin n → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hm : ∀ j : Fin n, |m j| ≤ B) (i : Fin n) :
    |moneyStep H U μ m i| ≤ (1 + 2 * |μ|) * B := by
  have hextra : 0 ≤ 2 * |μ| * B := by positivity
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, moneyStep_empty]; linarith [hm i]
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    induction e using Sym2.ind with
    | _ p q =>
      by_cases hadj : H.Adj p q
      · have hpair : ∀ u v : Fin n, |m u + μ * (m v - m u)| ≤ (1 + 2 * |μ|) * B := fun u v ↦ by
          have hdiff : |m v - m u| ≤ 2 * B := by linarith [abs_sub (m v) (m u), hm v, hm u]
          have hmul : |μ * (m v - m u)| ≤ |μ| * (2 * B) := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg μ)
          linarith [abs_add_le (m u) (μ * (m v - m u)), hm u]
        by_cases hip : i = p
        · subst hip; rw [moneyStep_singleton_left hadj]; exact hpair i q
        · by_cases hiq : i = q
          · subst hiq; rw [moneyStep_singleton_right hadj]; exact hpair i p
          · rw [moneyStep_singleton_of_ne H μ m hip hiq]; linarith [hm i]
      · rw [moneyStep_singleton_of_not_adj hadj]; linarith [hm i]

private lemma abs_orderStabilityInitialMoney_le_five (i : Fin 3) (ω : ThreeAgentSample) :
    |orderStabilityInitialMoney i ω| ≤ 5 := by
  rw [orderStabilityInitialMoney_def]
  have hx := (ω (Sum.inl (Sum.inl i))).2
  have hi : (i.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.2
  have h0 : 0 ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Elementary uniform trajectory bound for `orderStabilityRate` along any social graph sequence
`G` and candidate process `U` with `(U t ω).card ≤ 1` starting from initial wealths bounded by `5`
in absolute value: every coordinate stays within `10 - 5 / 2 ^ t < 10` for all `t`. -/
theorem abs_moneyTrajectory_orderStabilityRate_le (G : ℕ → SimpleGraph (Fin 3))
    {U : ℕ → ThreeAgentSample → Finset (Sym2 (Fin 3))} (hcard : ∀ t ω, (U t ω).card ≤ 1)
    {m₀ : Fin 3 → ThreeAgentSample → ℝ} (hm₀ : ∀ i ω, |m₀ i ω| ≤ 5)
    (t : ℕ) (i : Fin 3) (ω : ThreeAgentSample) :
    |moneyTrajectory G U orderStabilityRate m₀ t i ω| ≤ 10 - 5 / (2 : ℝ) ^ t := by
  induction t generalizing i with
  | zero =>
    rw [moneyTrajectory_zero]; linarith [hm₀ i ω, (by norm_num : (10 : ℝ) - 5 / (2 : ℝ) ^ 0 = 5)]
  | succ t ih =>
    rw [moneyTrajectory_succ]
    let u : ℝ := 1 / (2 : ℝ) ^ t
    have hu_le_one : u ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
    have h10 : 10 - 5 / (2 : ℝ) ^ t = 10 - 5 * u := by dsimp [u]; ring
    have hBt_nonneg : 0 ≤ 10 - 5 / (2 : ℝ) ^ t := by linarith
    have hstep := abs_moneyStep_le_mul (G t) (hcard t ω) (orderStabilityRate t ω)
      hBt_nonneg (fun j ↦ ih j) i
    have habs_μ : |orderStabilityRate t ω| ≤ u / 8 := by
      rcases orderStabilityRate_bounds t ω with ⟨hlo, _, hneg⟩
      have hpow : (1 : ℝ) / (2 : ℝ) ^ (t + 3) = u / 8 := by
        dsimp [u]; rw [pow_succ (2 : ℝ) (t + 2), pow_succ (2 : ℝ) (t + 1), pow_succ (2 : ℝ) t]; ring
      rw [abs_of_neg hneg, ← hpow]; linarith
    have hpow_succ : 10 - 5 / (2 : ℝ) ^ (t + 1) = 10 - 5 * (u / 2) := by
      dsimp [u]; rw [pow_succ (2 : ℝ) t]; ring
    rw [hpow_succ]; rw [h10] at hstep hBt_nonneg
    have hmul : (1 + 2 * |orderStabilityRate t ω|) * (10 - 5 * u) ≤
        (1 + u / 4) * (10 - 5 * u) := mul_le_mul_of_nonneg_right (by linarith) hBt_nonneg
    have hquad : (1 + u / 4) * (10 - 5 * u) = 10 - 5 * (u / 2) - (5 / 4) * u ^ 2 := by ring
    have hsq : 0 ≤ (5 / 4) * u ^ 2 := by positivity
    linarith

/-- Samplewise trajectory bound `|m_i(t)| ≤ 10 - 5 / 2 ^ t` for the concrete three-agent
order-stability process. -/
theorem abs_moneyTrajectory_orderStability_le (t : ℕ) (i : Fin 3) (ω : ThreeAgentSample) :
    |moneyTrajectory orderStabilityGraph orderStabilityCandidates orderStabilityRate
        orderStabilityInitialMoney t i ω| ≤ 10 - 5 / (2 : ℝ) ^ t :=
  abs_moneyTrajectory_orderStabilityRate_le orderStabilityGraph
    orderStabilityCandidates_card_le_one abs_orderStabilityInitialMoney_le_five t i ω

/-- The concrete three-agent order-stability process satisfies all standing `IsMoneyExchange`
assumptions. -/
instance instIsMoneyExchangeOrderStability :
    IsMoneyExchange orderStabilityGraph orderStabilityCandidates orderStabilityRate
      orderStabilityInitialMoney orderStabilityCredibility orderStabilityMeasure := by
  refine isMoneyExchange_of_affine_rate orderStabilityGraph
    (fun t ↦ -(1 / (2 : ℝ) ^ (t + 4))) (fun t ↦ -(1 / (2 : ℝ) ^ (t + 4))) orderStabilityRate
    (fun t ω ↦ by rw [orderStabilityRate_def]; ring) (fun _ ↦ neg_ne_zero.mpr (by positivity))
    (fun t ω ↦ (orderStabilityRate_bounds t ω).2.2.ne) fun t i ω ↦ ?_
  have habs := abs_moneyTrajectory_orderStability_le t i ω
  have hpos : (0 : ℝ) ≤ 5 / (2 : ℝ) ^ t := by positivity
  rw [orderStabilityCredibility_apply]; linarith [(abs_le.mp habs).1]

/-- Because `orderStabilityGraph` is empty at odd steps, replacing `orderStabilityRate` by
`orderStabilityAltRate` on odd steps produces the exact same sample-path wealth trajectory at
every time `t`. -/
theorem moneyTrajectory_orderStabilityAltRate_eq (t : ℕ) (i : Fin 3) (ω : ThreeAgentSample) :
    moneyTrajectory orderStabilityGraph orderStabilityCandidates orderStabilityAltRate
        orderStabilityInitialMoney t i ω =
      moneyTrajectory orderStabilityGraph orderStabilityCandidates orderStabilityRate
        orderStabilityInitialMoney t i ω := by
  induction t generalizing i with
  | zero => rw [moneyTrajectory_zero, moneyTrajectory_zero]
  | succ t ih =>
    rw [moneyTrajectory_succ, moneyTrajectory_succ, show
      (fun j ↦ moneyTrajectory orderStabilityGraph orderStabilityCandidates
          orderStabilityAltRate orderStabilityInitialMoney t j ω) =
        fun j ↦ moneyTrajectory orderStabilityGraph orderStabilityCandidates
          orderStabilityRate orderStabilityInitialMoney t j ω from funext fun j ↦ ih j]
    by_cases hev : Even t
    · rw [orderStabilityAltRate_of_even hev]
    · rw [orderStabilityGraph_of_not_even hev, moneyStep_bot, moneyStep_bot]

/-- The modified rate process `orderStabilityAltRate` also satisfies all standing
`IsMoneyExchange` assumptions on `(ThreeAgentSample, orderStabilityMeasure)`. -/
instance instIsMoneyExchangeOrderStabilityAlt :
    IsMoneyExchange orderStabilityGraph orderStabilityCandidates orderStabilityAltRate
      orderStabilityInitialMoney orderStabilityCredibility orderStabilityMeasure := by
  refine isMoneyExchange_of_affine_rate orderStabilityGraph
    (fun t ↦ if Even t then -(1 / (2 : ℝ) ^ (t + 4)) else 3 / 2)
    (fun t ↦ if Even t then -(1 / (2 : ℝ) ^ (t + 4)) else 1) orderStabilityAltRate
    (fun t ω ↦ by
      by_cases hev : Even t
      · simp only [hev, ↓reduceIte, orderStabilityAltRate_of_even hev, orderStabilityRate_def]; ring
      · simp [hev])
    (fun _ ↦ by
      split_ifs
      · exact neg_ne_zero.mpr (by positivity)
      · exact one_ne_zero)
    (fun t ω ↦ by
      by_cases hev : Even t
      · rw [orderStabilityAltRate_of_even hev]; exact (orderStabilityRate_bounds t ω).2.2.ne
      · rw [orderStabilityAltRate_of_not_even hev]
        linarith [(ω (Sum.inl (Sum.inr t))).2.1])
    fun t i ω ↦ ?_
  rw [moneyTrajectory_orderStabilityAltRate_eq]
  exact IsMoneyExchange.credibility_le
    (G := orderStabilityGraph) (U := orderStabilityCandidates) (μ := orderStabilityRate)
    (m₀ := orderStabilityInitialMoney) (d := orderStabilityCredibility)
    (P := orderStabilityMeasure) t i ω

private lemma measure_eval_Ico_ne_zero (idx : (Fin 3 ⊕ ℕ) ⊕ ℕ) {a b : I} (hab : (a : ℝ) < (b : ℝ)) :
    orderStabilityMeasure ((fun ω : ThreeAgentSample ↦ ω idx) ⁻¹' Set.Ico a b) ≠ 0 := fun h0 ↦ by
  rw [← Measure.map_apply (measurable_pi_apply idx) measurableSet_Ico, orderStabilityMeasure_def,
    Measure.infinitePi_map_eval (fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) idx,
    unitInterval.volume_Ico] at h0
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h0

/-- The union of `candidateSupport orderStabilityCandidates orderStabilityMeasure` covers all
off-diagonal pairs of `Fin 3`. -/
theorem edgeSet_top_subset_candidateSupport_orderStability :
    (⊤ : SimpleGraph (Fin 3)).edgeSet ⊆
      ⋃ a ∈ candidateSupport orderStabilityCandidates orderStabilityMeasure,
        (a : Set (Sym2 (Fin 3))) := by
  let aThird : I := ⟨1 / 3, by constructor <;> norm_num⟩
  let twoThirds : I := ⟨2 / 3, by constructor <;> norm_num⟩
  have h01 : {s(0, 1)} ∈ candidateSupport orderStabilityCandidates orderStabilityMeasure := by
    rw [mem_candidateSupport_iff]
    refine fun h0 ↦ measure_eval_Ico_ne_zero (Sum.inr 0)
      (a := (0 : I)) (b := aThird) (by norm_num [aThird]) (measure_mono_null ?_ h0)
    intro ω hω; have hlt : (ω (Sum.inr 0) : ℝ) < 1 / 3 := hω.2
    change orderStabilityCandidates 0 ω = {s(0, 1)}
    unfold orderStabilityCandidates orderStabilityEdgeChoice
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt)
  have h12 : {s(1, 2)} ∈ candidateSupport orderStabilityCandidates orderStabilityMeasure := by
    rw [mem_candidateSupport_iff]
    refine fun h0 ↦ measure_eval_Ico_ne_zero (Sum.inr 0)
      (a := aThird) (b := twoThirds) (by norm_num [aThird, twoThirds]) (measure_mono_null ?_ h0)
    intro ω hω; have hge : (1 : ℝ) / 3 ≤ (ω (Sum.inr 0) : ℝ) := hω.1
    have hlt : (ω (Sum.inr 0) : ℝ) < 2 / 3 := hω.2
    change orderStabilityCandidates 0 ω = {s(1, 2)}
    unfold orderStabilityCandidates orderStabilityEdgeChoice; split_ifs <;> first | rfl | linarith
  have h02 : {s(0, 2)} ∈ candidateSupport orderStabilityCandidates orderStabilityMeasure := by
    rw [mem_candidateSupport_iff]
    refine fun h0 ↦ measure_eval_Ico_ne_zero (Sum.inr 0)
      (a := twoThirds) (b := (1 : I)) (by norm_num [twoThirds]) (measure_mono_null ?_ h0)
    intro ω hω; have hge2 : (2 : ℝ) / 3 ≤ (ω (Sum.inr 0) : ℝ) := hω.1
    change orderStabilityCandidates 0 ω = {s(0, 2)}
    unfold orderStabilityCandidates orderStabilityEdgeChoice; split_ifs <;> first | rfl | linarith
  intro e he
  induction e using Sym2.ind with
  | _ p q =>
    have hpq : p ≠ q := by simpa [SimpleGraph.mem_edgeSet] using he
    have hcases : s(p, q) = s(0, 1) ∨ s(p, q) = s(1, 2) ∨ s(p, q) = s(0, 2) := by
      fin_cases p <;> fin_cases q <;> simp_all
    rcases hcases with h | h | h <;> rw [h]
    · exact Set.mem_biUnion h01 (Finset.mem_singleton_self _)
    · exact Set.mem_biUnion h12 (Finset.mem_singleton_self _)
    · exact Set.mem_biUnion h02 (Finset.mem_singleton_self _)

/-- Strict dispersion growth at `t = 0` on every sample path of the three-agent order-stability
witness, confirming that the wealth order statistics genuinely spread out rather than merely
permuting a fixed vector. -/
theorem pairwiseSqDispersion_lt_succ_zero_orderStability (ω : ThreeAgentSample) :
    pairwiseSqDispersion (fun i ↦ orderStabilityInitialMoney i ω) <
      pairwiseSqDispersion (fun i ↦
        moneyTrajectory orderStabilityGraph orderStabilityCandidates orderStabilityRate
          orderStabilityInitialMoney 1 i ω) := by
  have hcard1 : (orderStabilityCandidates 0 ω).card = 1 :=
    Nat.le_antisymm (orderStabilityCandidates_card_le_one 0 ω)
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
        (orderStabilityCandidates_ne_empty 0 ω)))
  obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hcard1
  induction e using Sym2.ind with
  | _ p q =>
    have hnd : ¬ (s(p, q) : Sym2 (Fin 3)).IsDiag :=
      orderStabilityCandidates_not_isDiag 0 ω (heq ▸ Finset.mem_singleton_self _)
    have hpq : p ≠ q := by rwa [Sym2.mk_isDiag_iff] at hnd
    have hadj : (orderStabilityGraph 0).Adj p q := by
      rw [orderStabilityGraph_of_even Even.zero, SimpleGraph.top_adj]; exact hpq
    have hdiff_ge : 1 ≤ (orderStabilityInitialMoney p ω - orderStabilityInitialMoney q ω) ^ 2 := by
      have hp_mem := (ω (Sum.inl (Sum.inl p))).2; have hq_mem := (ω (Sum.inl (Sum.inl q))).2
      rw [orderStabilityInitialMoney_def, orderStabilityInitialMoney_def]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hgt
      · have hle : (p.1 : ℝ) + 1 ≤ (q.1 : ℝ) := by exact_mod_cast hlt
        nlinarith [hp_mem.2, hq_mem.1]
      · have hle : (q.1 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast hgt
        nlinarith [hp_mem.1, hq_mem.2]
    have h1_eq :
        (fun i ↦ moneyTrajectory orderStabilityGraph orderStabilityCandidates orderStabilityRate
          orderStabilityInitialMoney 1 i ω) =
          moneyStep (orderStabilityGraph 0) (orderStabilityCandidates 0 ω)
            (orderStabilityRate 0 ω) (fun i ↦ orderStabilityInitialMoney i ω) := by
      ext i; rw [moneyTrajectory_succ]; simp only [moneyTrajectory_zero]
    have hstep :
        pairwiseSqDispersion (fun i ↦ orderStabilityInitialMoney i ω) -
          pairwiseSqDispersion (fun i ↦
            moneyTrajectory orderStabilityGraph orderStabilityCandidates orderStabilityRate
              orderStabilityInitialMoney 1 i ω) =
          4 * (3 : ℝ) * orderStabilityRate 0 ω * (1 - orderStabilityRate 0 ω) *
            (orderStabilityInitialMoney p ω - orderStabilityInitialMoney q ω) ^ 2 := by
      rw [h1_eq, heq]
      exact pairwiseSqDispersion_sub_moneyStep_singleton_eq_mul hadj
        (orderStabilityRate 0 ω) (fun i ↦ orderStabilityInitialMoney i ω)
    have hneg : orderStabilityRate 0 ω < 0 := (orderStabilityRate_bounds 0 ω).2.2
    have hcoef : orderStabilityRate 0 ω * (1 - orderStabilityRate 0 ω) < 0 :=
      mul_neg_of_neg_of_pos hneg (by linarith)
    nlinarith

/-- Joint non-vacuity witness for the order-statistic stability theorem on the three-agent
probability space `(ThreeAgentSample, orderStabilityMeasure)`: all standing `IsMoneyExchange`
assumptions, the uniform infimum condition `1 / 2 ≤ ⨅ t, |μ(t) - 1 / 2|` (with strict inequality
at every step), full candidate-support edge coverage, infinitely many complete social graphs,
infinitely many non-complete social graphs, strict dispersion growth, and almost-sure convergence
of all three order statistics hold simultaneously. -/
theorem orderStability_joint_nonvacuity :
    IsMoneyExchange orderStabilityGraph orderStabilityCandidates orderStabilityRate
        orderStabilityInitialMoney orderStabilityCredibility orderStabilityMeasure ∧
      (∀ᵐ ω ∂orderStabilityMeasure,
        (1 / 2 : ℝ) ≤ ⨅ t : ℕ, |orderStabilityRate t ω - 1 / 2|) ∧
      (∀ (t : ℕ) (ω : ThreeAgentSample), (1 / 2 : ℝ) < |orderStabilityRate t ω - 1 / 2|) ∧
      ((⊤ : SimpleGraph (Fin 3)).edgeSet ⊆
        ⋃ a ∈ candidateSupport orderStabilityCandidates orderStabilityMeasure,
          (a : Set (Sym2 (Fin 3)))) ∧
      (∃ᶠ t in Filter.atTop, orderStabilityGraph t = ⊤) ∧
      (∃ᶠ t in Filter.atTop, orderStabilityGraph t ≠ ⊤) ∧
      (∀ ω : ThreeAgentSample,
        pairwiseSqDispersion (fun i ↦ orderStabilityInitialMoney i ω) <
          pairwiseSqDispersion (fun i ↦
            moneyTrajectory orderStabilityGraph orderStabilityCandidates orderStabilityRate
              orderStabilityInitialMoney 1 i ω)) ∧
      ∀ᵐ ω ∂orderStabilityMeasure, ∀ i : Fin 3, ∃ L : ℝ,
        Filter.Tendsto (fun t ↦ TauCeti.incSort (fun j ↦
          moneyTrajectory orderStabilityGraph orderStabilityCandidates orderStabilityRate
            orderStabilityInitialMoney t j ω) i) Filter.atTop (nhds L) := by
  have hae_μ : ∀ᵐ ω ∂orderStabilityMeasure,
      (1 / 2 : ℝ) ≤ ⨅ t : ℕ, |orderStabilityRate t ω - 1 / 2| :=
    Filter.Eventually.of_forall half_le_ciInf_abs_orderStabilityRate_sub_half
  exact ⟨instIsMoneyExchangeOrderStability, hae_μ, half_lt_abs_orderStabilityRate_sub_half,
    edgeSet_top_subset_candidateSupport_orderStability, frequently_orderStabilityGraph_eq_top,
    frequently_orderStabilityGraph_ne_top, pairwiseSqDispersion_lt_succ_zero_orderStability,
    ae_exists_tendsto_orderStatistic (d := orderStabilityCredibility) hae_μ⟩

/-- Proof-step counterexample for the order-statistic stability theorem on genuine three-agent
`IsMoneyExchange` carriers: when `orderStabilityGraph` alternates between `⊤` (even steps) and `⊥`
(odd steps) and `orderStabilityAltRate` takes values in `[3 / 2, 5 / 2]` on odd steps, **all**
standing and local hypotheses of the order-statistic theorem hold (and all wealth order statistics
still converge almost surely by `ae_exists_tendsto_orderStatistic`), yet
`|orderStabilityAltRate t ω - 1 / 2|` fails to converge to `1 / 2` as `t → ∞` for every sample
`ω`. -/
theorem orderStability_not_tendsto_abs_sub_half_when_empty_steps :
    IsMoneyExchange orderStabilityGraph orderStabilityCandidates orderStabilityAltRate
        orderStabilityInitialMoney orderStabilityCredibility orderStabilityMeasure ∧
      (∀ᵐ ω ∂orderStabilityMeasure,
        (1 / 2 : ℝ) ≤ ⨅ t : ℕ, |orderStabilityAltRate t ω - 1 / 2|) ∧
      ((⊤ : SimpleGraph (Fin 3)).edgeSet ⊆
        ⋃ a ∈ candidateSupport orderStabilityCandidates orderStabilityMeasure,
          (a : Set (Sym2 (Fin 3)))) ∧
      (∃ᶠ t in Filter.atTop, orderStabilityGraph t = ⊤) ∧
      (∀ᵐ ω ∂orderStabilityMeasure, ∀ i : Fin 3, ∃ L : ℝ,
        Filter.Tendsto (fun t ↦ TauCeti.incSort (fun j ↦
          moneyTrajectory orderStabilityGraph orderStabilityCandidates orderStabilityAltRate
            orderStabilityInitialMoney t j ω) i) Filter.atTop (nhds L)) ∧
      ∀ ω : ThreeAgentSample,
        ¬ Filter.Tendsto (fun t ↦ |orderStabilityAltRate t ω - 1 / 2|)
          Filter.atTop (nhds (1 / 2)) := by
  have hall_μ : ∀ (t : ℕ) (ω : ThreeAgentSample),
      (1 / 2 : ℝ) ≤ |orderStabilityAltRate t ω - 1 / 2| := fun t ω ↦ by
    by_cases hev : Even t
    · rw [orderStabilityAltRate_of_even hev]; exact (half_lt_abs_orderStabilityRate_sub_half t ω).le
    · rw [orderStabilityAltRate_of_not_even hev]
      have hx := (ω (Sum.inl (Sum.inr t))).2.1
      rw [abs_of_nonneg (by linarith : 0 ≤ 3 / 2 + 1 * (ω (Sum.inl (Sum.inr t)) : ℝ) - 1 / 2)]
      linarith
  have hae_μ : ∀ᵐ ω ∂orderStabilityMeasure,
      (1 / 2 : ℝ) ≤ ⨅ t : ℕ, |orderStabilityAltRate t ω - 1 / 2| :=
    Filter.Eventually.of_forall fun ω ↦ half_le_ciInf_abs_sub_half_iff.mpr fun t ↦ hall_μ t ω
  refine ⟨instIsMoneyExchangeOrderStabilityAlt, hae_μ,
    edgeSet_top_subset_candidateSupport_orderStability, frequently_orderStabilityGraph_eq_top,
    ae_exists_tendsto_orderStatistic (d := orderStabilityCredibility) hae_μ, fun ω htend ↦ ?_⟩
  rcases Filter.eventually_atTop.mp
      (htend.eventually (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))) with ⟨N, hN⟩
  have hodd_lt := hN (2 * N + 1) (by omega)
  rw [orderStabilityAltRate_of_not_even (Nat.not_even_two_mul_add_one N)] at hodd_lt
  have hx := (ω (Sum.inl (Sum.inr (2 * N + 1)))).2.1
  rw [abs_of_nonneg (by linarith)] at hodd_lt; linarith

end OrderStabilityWitness

end Papers.arxiv_2307_02512
