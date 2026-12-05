module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diptarka Chakraborty, Sourav Chakraborty,
   Gunjan Kumar, Kuldeep S. Meel, "Approximate Model Counting: Is SAT Oracle More Powerful than
   NP Oracle?", arXiv:2306.10281, https://arxiv.org/abs/2306.10281, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.129. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Computability.QueryComplexity.YaoMinimax
public import Papers.arxiv_2306_10281.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Yao's Minimax Principle and Exact $2^n$-Query Counter Non-Vacuity

This module formalizes under standard Lean axioms Yao's Minimax Principle for `PMF`-weighted
error tables and finite cost tables, together with an explicit $2^n$-query deterministic/randomized
counter that achieves zero error on all $n$-variable Boolean formulas against both $\mathsf{SAT}$
and $\mathsf{SAT\textrm{-}Sample}$ oracles.

## Main declarations

- `Papers.arxiv_2306_10281.yao_minimax_pmf`,
  `Papers.arxiv_2306_10281.yao_minimax_finite_table`: Yao's Minimax Principle for `PMF`-weighted
  `ℝ≥0∞` error tables and finite real cost tables.
- `Papers.arxiv_2306_10281.exists_exact_queryCounter`: exact $2^n$-query counter witnessing joint
  satisfiability of both `RandQueryCounter.IsSatSampleApproxCounter` and
  `RandQueryCounter.IsSatOracleApproxCounter`.

## Source correspondence

Formalizes Yao's minimax preliminaries from Diptarka Chakraborty, Sourav Chakraborty, Gunjan Kumar,
and Kuldeep S. Meel, *Approximate Model Counting: Is SAT Oracle More Powerful than NP Oracle?*
(`arXiv:2306.10281v1`):

- Section 2 (`mainfile.tex:468-478`, Minimax theorem):
  `yao_minimax_pmf`, `yao_minimax_finite_table`.
- Joint intended-domain non-vacuity of the query-counter predicates:
  `exists_exact_queryCounter`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2306_10281

/-! ### Yao's Minimax Principle -/

section YaoMinimax

/-- Yao's Minimax Principle for `PMF`-weighted `ℝ≥0∞` error tables: if a randomized distribution
`p : PMF T` achieves expected error at most $\delta$ on every input $x \in X$, then for any input
distribution $\mu : \mathrm{PMF}\, X$ there exists a deterministic $t \in T$ with distributional
error at most $\delta$. -/
theorem yao_minimax_pmf {T X : Type*} (p : PMF T) (μ : PMF X) (err : T → X → ℝ≥0∞)
    {δ : ℝ≥0∞} (h : ∀ x, ∑' t, p t * err t x ≤ δ) :
    ∃ t : T, ∑' x, μ x * err t x ≤ δ := by
  by_contra hcontra
  push Not at hcontra
  have havg : ∑' t, p t * ∑' x, μ x * err t x ≤ δ := by
    calc
      ∑' t, p t * ∑' x, μ x * err t x
          = ∑' t, ∑' x, p t * (μ x * err t x) :=
            tsum_congr fun t ↦ ENNReal.tsum_mul_left.symm
      _ = ∑' x, ∑' t, p t * (μ x * err t x) := tsum_comm
      _ = ∑' x, μ x * ∑' t, p t * err t x := by
            refine tsum_congr fun x ↦ ?_
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun t ↦ by ring
      _ ≤ ∑' x, μ x * δ := tsum_le_tsum fun x ↦ mul_le_mul_right (h x) (μ x)
      _ = (∑' x, μ x) * δ := ENNReal.tsum_mul_right
      _ = δ := by rw [μ.tsum_coe, one_mul]
  obtain ⟨t₀, ht₀⟩ := p.support_nonempty
  have hp_pos : 0 < p t₀ := (p.apply_pos_iff t₀).mpr ht₀
  have hterm_lt : p t₀ * δ < p t₀ * ∑' x, μ x * err t₀ x := by
    rw [mul_comm (p t₀) δ, mul_comm (p t₀)]
    exact ENNReal.mul_lt_mul_left hp_pos.ne' (p.apply_ne_top t₀) (hcontra t₀)
  have hsum_gt : δ < ∑' t, p t * ∑' x, μ x * err t x := by
    have hδ_lt_top : δ < ⊤ := lt_of_lt_of_le (hcontra t₀) le_top
    have hleft_ne_top : (∑' t, p t * δ) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
      exact hδ_lt_top.ne
    calc
      δ = ∑' t, p t * δ := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
      _ < ∑' t, p t * ∑' x, μ x * err t x :=
        ENNReal.tsum_lt_tsum hleft_ne_top
          (fun t ↦ mul_le_mul_right (le_of_lt (hcontra t)) (p t)) hterm_lt
  exact (not_lt_of_ge havg) hsum_gt

/-- Yao's Minimax Principle for finite real-valued cost tables: the minimum distributional error of
a deterministic algorithm under $\mu$ is at most the worst-case expected error of a randomized
algorithm $p$. -/
theorem yao_minimax_finite_table {T X : Type*} [Fintype T] [Fintype X] [Nonempty T] [Nonempty X]
    (c : T → X → ℝ) {p : T → ℝ} {μ : X → ℝ}
    (hp : QueryComplexity.IsProbVec p) (hμ : QueryComplexity.IsProbVec μ) :
    QueryComplexity.minDistCost c μ ≤ QueryComplexity.worstCaseExpectedCost c p :=
  QueryComplexity.minDistCost_le_worstCaseExpectedCost c hp hμ

end YaoMinimax

/-! ### Joint Intended-Domain Non-Vacuity Counter -/

section NonVacuity

/-- Deterministic $2^n$-query exact model counter that enumerates all $2^n$ assignments
$\tau \in \mathrm{Fin}\, n \to \mathrm{Bool}$ via singleton queries $\{\tau\}$ and counts how many
queries return `some _`. -/
private noncomputable def exactDetCounter (n : ℕ) : DetQueryCounter n (2 ^ n) :=
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Bool) = 2 ^ n)).symm
  { query := fun i _ ↦ formulaOfSet {e i}
    output := fun tr ↦ ((Finset.univ.filter fun i : Fin (2 ^ n) ↦ (tr i).isSome).card : ℝ) }

private lemma exactDetCounter_sol_singleton {n : ℕ} (φ : BooleanCircuit.Formula (Fin n))
    (τ : Fin n → Bool) :
    sol (φ.inf (formulaOfSet {τ})) = if τ ∈ sol φ then {τ} else ∅ := by
  ext x
  simp only [sol_inf, sol_formulaOfSet, Finset.mem_inter, Finset.mem_singleton]
  by_cases hτ : τ ∈ sol φ
  · rw [ite_eq_left hτ]
    simp only [Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hτ, h⟩⟩
  · rw [ite_eq_right hτ]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro hx hEq; exact hτ (hEq ▸ hx)

private lemma exactDetCounter_runSatOracle {n : ℕ}
    (O : BooleanCircuit.Formula (Fin n) → Option (Fin n → Bool)) (hO : IsSatOracle n O)
    (φ : BooleanCircuit.Formula (Fin n)) :
    (exactDetCounter n).runSatOracle O φ = ((sol φ).card : ℝ) := by
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Bool) = 2 ^ n)).symm
  have htrace : ∀ (i : ℕ) (hi : i ≤ 2 ^ n) (r : Fin i),
      (exactDetCounter n).runSatOraclePrefix O φ i hi r =
        O (φ.inf (formulaOfSet {e ⟨r.val, Nat.lt_of_lt_of_le r.isLt hi⟩})) := by
    intro i hi
    induction i with
    | zero => intro r; exact Fin.elim0 r
    | succ i ih =>
      intro r
      rw [DetQueryCounter.runSatOraclePrefix_succ]
      by_cases hr : r.val < i
      · have hfin : r = (⟨r.val, hr⟩ : Fin i).castSucc := by ext; rfl
        rw [hfin, Fin.snoc_castSucc]
        exact ih (Nat.le_of_succ_le hi) ⟨r.val, hr⟩
      · have hfin : r = Fin.last i := by ext; simp only [Fin.val_last]; have := r.isLt; omega
        rw [hfin, Fin.snoc_last]; rfl
  rw [DetQueryCounter.runSatOracle_def, DetQueryCounter.runSatOracleTrace_def]
  change ((Finset.univ.filter fun i : Fin (2 ^ n) ↦
    ((exactDetCounter n).runSatOraclePrefix O φ (2 ^ n) le_rfl i).isSome).card : ℝ) =
    ((sol φ).card : ℝ)
  congr 1
  have hcard :
      (Finset.univ.filter fun i : Fin (2 ^ n) ↦
        ((exactDetCounter n).runSatOraclePrefix O φ (2 ^ n) le_rfl i).isSome).card =
      (Finset.univ.filter fun i : Fin (2 ^ n) ↦ e i ∈ sol φ).card := by
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrace (2 ^ n) le_rfl i]
    have hnone_iff := (isSatOracle_iff.mp hO (φ.inf (formulaOfSet {e i}))).2
    rw [exactDetCounter_sol_singleton] at hnone_iff
    cases hval : O (φ.inf (formulaOfSet {e i})) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hmem
      have hemp : ({e i} : Finset (Fin n → Bool)) = ∅ := by
        have := hnone_iff.mp hval; rwa [ite_eq_left hmem] at this
      exact Finset.singleton_ne_empty (e i) hemp
    | some _ =>
      simp only [Option.isSome_some, true_iff]
      by_contra hnot
      have hnone := hnone_iff.mpr (ite_eq_right hnot)
      rw [hval] at hnone; cases hnone
  rw [hcard]
  refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ hEq ↦ e.injective hEq) ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
  · intro τ hτ
    refine ⟨e.symm τ, ?_, e.apply_symm_apply τ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply, hτ]

private lemma exactDetCounter_satSampleErrorProb_eq_zero {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (φ : BooleanCircuit.Formula (Fin n)) :
    (exactDetCounter n).satSampleErrorProb ε φ = 0 := by
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Bool) = 2 ^ n)).symm
  have hsupp : ∀ (i : ℕ) (hi : i ≤ 2 ^ n) (tr : Fin i → Option (Fin n → Bool)),
      (exactDetCounter n).runSatSamplePrefix φ i hi tr ≠ 0 →
        ∀ r : Fin i,
          (tr r).isSome = decide (e ⟨r.val, Nat.lt_of_lt_of_le r.isLt hi⟩ ∈ sol φ) := by
    intro i hi
    induction i with
    | zero => intro tr _ r; exact Fin.elim0 r
    | succ i ih =>
      intro tr hpos r
      rw [DetQueryCounter.runSatSamplePrefix_succ_apply] at hpos
      have hinit_pos := left_ne_zero_of_mul hpos
      have hlast_pos := right_ne_zero_of_mul hpos
      by_cases hr : r.val < i
      · have hfin : r = (⟨r.val, hr⟩ : Fin i).castSucc := by ext; rfl
        rw [hfin]
        exact ih (Nat.le_of_succ_le hi) (Fin.init tr) hinit_pos ⟨r.val, hr⟩
      · have hfin : r = Fin.last i := by ext; simp only [Fin.val_last]; have := r.isLt; omega
        rw [hfin]
        cases hval : tr (Fin.last i) with
        | none =>
          dsimp only [exactDetCounter] at hlast_pos
          rw [hval, satSampleOracle_apply_none, exactDetCounter_sol_singleton] at hlast_pos
          have hnot : e ⟨i, hi⟩ ∉ sol φ := fun hmem ↦ by
            rw [ite_eq_left hmem, ite_eq_right (Finset.singleton_ne_empty _)] at hlast_pos
            exact hlast_pos rfl
          simp [hnot]
        | some s =>
          dsimp only [exactDetCounter] at hlast_pos
          rw [hval, satSampleOracle_apply_some, exactDetCounter_sol_singleton] at hlast_pos
          have hmem : e ⟨i, hi⟩ ∈ sol φ := by
            by_contra hnot
            rw [ite_eq_right hnot, ite_eq_right (Finset.notMem_empty s)] at hlast_pos
            exact hlast_pos rfl
          simp [hmem]
  rw [DetQueryCounter.satSampleErrorProb_eq_sum]
  refine Finset.sum_eq_zero fun tr _ ↦ ?_
  by_cases hzero : (exactDetCounter n).runSatSampleTrace φ tr = 0
  · rw [hzero, zero_mul]
  · rw [DetQueryCounter.runSatSampleTrace_def] at hzero
    have htr := hsupp (2 ^ n) le_rfl tr hzero
    have hout : (exactDetCounter n).output tr = ((sol φ).card : ℝ) := by
      change ((Finset.univ.filter fun i : Fin (2 ^ n) ↦ (tr i).isSome).card : ℝ) =
        ((sol φ).card : ℝ)
      congr 1
      have hfilt : (Finset.univ.filter fun i : Fin (2 ^ n) ↦ (tr i).isSome) =
          Finset.univ.filter fun i : Fin (2 ^ n) ↦ e i ∈ sol φ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, htr i, decide_eq_true_eq]
      rw [hfilt]
      refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ hEq ↦ e.injective hEq) ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
      · intro τ hτ
        refine ⟨e.symm τ, ?_, e.apply_symm_apply τ⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply, hτ]
    rw [hout, ite_eq_left (isApproxEst_self (sol φ).card hε.le), mul_zero]

/-- Joint intended-domain non-vacuity witness: for every $n$, there exists a $2^n$-query randomized
counter that is simultaneously an $(\varepsilon, \delta)$-approximate $\mathsf{SAT\textrm{-}Sample}$
counter and an $(\varepsilon, \delta)$-approximate $\mathsf{SAT}$-oracle counter for all
$\varepsilon > 0$ and $\delta \ge 0$. -/
theorem exists_exact_queryCounter (n : ℕ) :
    ∃ Alg : RandQueryCounter.{0} n (2 ^ n),
      ∀ ε δ : ℝ, 0 < ε → 0 ≤ δ →
        Alg.IsSatSampleApproxCounter ε δ ∧ Alg.IsSatOracleApproxCounter ε δ := by
  refine ⟨⟨Unit, PMF.pure (), fun _ ↦ exactDetCounter n⟩, ?_⟩
  intro ε δ hε _
  constructor
  · rw [RandQueryCounter.isSatSampleApproxCounter_iff]
    intro φ
    simp only [exactDetCounter_satSampleErrorProb_eq_zero hε φ, mul_zero, tsum_zero, zero_le]
  · rw [RandQueryCounter.isSatOracleApproxCounter_iff]
    intro O hO φ
    have hout : (exactDetCounter n).runSatOracle O φ = ((sol φ).card : ℝ) :=
      exactDetCounter_runSatOracle O hO φ
    have hzero : ∀ r : Unit,
        PMF.pure () r *
          @ite ℝ≥0∞ (IsApproxEst (sol φ).card ε ((exactDetCounter n).runSatOracle O φ))
            (Classical.propDecidable _) 0 1 = 0 := fun r ↦ by
      rw [hout, ite_eq_left (isApproxEst_self (sol φ).card hε.le), mul_zero]
    rw [tsum_congr hzero, tsum_zero]
    exact zero_le

end NonVacuity

end Papers.arxiv_2306_10281

end
