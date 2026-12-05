module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2309_03986.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Product Bernoulli Weights, Stochastic Dominance, and Binomial Matching

This module defines finite product Bernoulli weights `prodBernoulliWeight` and their probability
mass function `prodBernoulliPMF` over `Fin n → Bool`, and establishes:
- subset-avoidance probability `prodBernoulli_avoid_subset`;
- monotone expectation comparison `prodBernoulli_expectation_mono` for stochastic dominance;
- exact binomial distribution matching `prodBernoulli_countTrue_eq_binomial`.

## Main declarations

- `prodBernoulliWeight`, `prodBernoulliWeight_nonneg`, `sum_prodBernoulliWeight_eq_one`,
  `prodBernoulli_avoid_subset`, `prodBernoulli_expectation_mono`, `boolCountTrue`,
  `prodBernoulli_countTrue_eq_binomial`, `prodBernoulliPMF`,
  `prodBernoulliPMF_countTrue_eq_binomial`, `lintegral_prodBernoulliPMF`,
  `integral_prodBernoulliPMF`.

## Source correspondence

- `journal_paper.tex`:
  - Stage 1 stochastic domination by $\mathrm{Binom}(n, \delta)$ in Lemma 3.3 (line 428).
  - Random subset $\mathcal{S}$ sampling with probability $1 / \log n$ in Algorithm 6 and
    Lemmas 4.5–4.6 (lines 591 and 788–819).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_03986

/-- Product Bernoulli probability weight on `Fin n → Bool` with coordinate success probabilities
`p : Fin n → ℝ`. -/
def prodBernoulliWeight {n : ℕ} (p : Fin n → ℝ) (y : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if y i then p i else 1 - p i

theorem prodBernoulliWeight_def {n : ℕ} (p : Fin n → ℝ) (y : Fin n → Bool) :
    prodBernoulliWeight p y = ∏ i : Fin n, if y i then p i else 1 - p i := by
  unfold prodBernoulliWeight; rfl

theorem prodBernoulliWeight_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (y : Fin n → Bool) :
    0 ≤ prodBernoulliWeight p y :=
  Finset.prod_nonneg fun i _ ↦ by cases y i <;> [exact sub_nonneg.mpr (hp i).2; exact (hp i).1]

theorem sum_prodBernoulliWeight_eq_one {n : ℕ} (p : Fin n → ℝ) :
    ∑ y : Fin n → Bool, prodBernoulliWeight p y = 1 := by
  unfold prodBernoulliWeight
  have h : (∑ y : Fin n → Bool, ∏ i : Fin n, (if y i then p i else 1 - p i)) =
      ∏ i : Fin n, ∑ b : Bool, (if b then p i else 1 - p i) :=
    (Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦ if b then p i else 1 - p i).symm
  rw [h]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp

/-- Probability of hitting zero successes across a subset `T : Finset (Fin n)` under
`prodBernoulliWeight p`. -/
theorem prodBernoulli_avoid_subset {n : ℕ} (p : Fin n → ℝ) (T : Finset (Fin n)) :
    (∑ y : Fin n → Bool, if ∀ i ∈ T, y i = false then prodBernoulliWeight p y else 0) =
      ∏ i ∈ T, (1 - p i) := by
  let g : Fin n → Bool → ℝ := fun i b ↦ if b then (if i ∈ T then 0 else p i) else 1 - p i
  have hterm : ∀ y : Fin n → Bool,
      (if ∀ i ∈ T, y i = false then prodBernoulliWeight p y else 0) = ∏ i : Fin n, g i (y i) := by
    intro y
    split_ifs with hy
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [g]
      cases hb : y i
      · simp
      · have hiT : i ∉ T := fun h ↦ by simp [hy i h] at hb
        simp [hiT]
    · push Not at hy
      rcases hy with ⟨i, hiT, hyi⟩
      have hy_true : y i = true := by cases h : y i <;> simp_all
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hiT, hy_true])
  simp_rw [hterm, ← Fintype.prod_sum g]
  have hcoord : ∀ i : Fin n, ∑ b : Bool, g i b = if i ∈ T then 1 - p i else 1 := fun i ↦ by
    rw [Fintype.sum_bool]
    dsimp only [g]
    by_cases hi : i ∈ T <;> simp [hi]
  simp_rw [hcoord, Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr (by ext i; simp) fun i _ ↦ rfl

private theorem prodBernoulliWeight_cons {n : ℕ} (p : Fin (n + 1) → ℝ)
    (b : Bool) (y : Fin n → Bool) :
    prodBernoulliWeight p (Fin.cons b y) =
      (if b then p 0 else 1 - p 0) * prodBernoulliWeight (Fin.tail p) y := by
  unfold prodBernoulliWeight
  rw [Fin.prod_univ_succ]
  congr 1

/-- Stochastic dominance for product Bernoulli expectations: if `p i ≤ q i` coordinatewise and
`f : (Fin n → Bool) → ℝ` is monotone in `Bool` (`false ≤ true`), then `E_p[f] ≤ E_q[f]`. -/
theorem prodBernoulli_expectation_mono :
    ∀ {n : ℕ} {p q : Fin n → ℝ},
      (∀ i, 0 ≤ p i) → (∀ i, p i ≤ q i) → (∀ i, q i ≤ 1) →
      ∀ {f : (Fin n → Bool) → ℝ}, Monotone f →
        ∑ y : Fin n → Bool, prodBernoulliWeight p y * f y ≤
          ∑ y : Fin n → Bool, prodBernoulliWeight q y * f y
  | 0, p, q, _, _, _, f, _ => by
    refine le_of_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
    simp [prodBernoulliWeight]
  | n + 1, p, q, hp0, hpq, hq1, f, hf => by
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun y ↦ (y 0, Fin.tail y)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun y ↦ Fin.cons_self_tail y
        right_inv := fun ⟨b, y'⟩ ↦ by ext <;> simp }
    let fMid : (Fin n → Bool) → ℝ :=
      fun y' ↦ (1 - q 0) * f (Fin.cons false y') + q 0 * f (Fin.cons true y')
    have hfMid_mono : Monotone fMid := by
      intro y₁ y₂ hy
      dsimp only [fMid]
      have h0 : (Fin.cons false y₁ : Fin (n + 1) → Bool) ≤
          (Fin.cons false y₂ : Fin (n + 1) → Bool) := by
        intro i
        refine Fin.cases (by simp) (fun j ↦ by simpa using hy j) i
      have h1 : (Fin.cons true y₁ : Fin (n + 1) → Bool) ≤
          (Fin.cons true y₂ : Fin (n + 1) → Bool) := by
        intro i
        refine Fin.cases (by simp) (fun j ↦ by simpa using hy j) i
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hf h0) (sub_nonneg.mpr (hq1 0)))
        (mul_le_mul_of_nonneg_left (hf h1) ((hp0 0).trans (hpq 0)))
    have hsplit : ∀ (r : Fin (n + 1) → ℝ),
        (∑ y : Fin (n + 1) → Bool, prodBernoulliWeight r y * f y) =
          ∑ y' : Fin n → Bool, prodBernoulliWeight (Fin.tail r) y' *
            ((1 - r 0) * f (Fin.cons false y') + r 0 * f (Fin.cons true y')) := fun r ↦ by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      rw [Fintype.sum_bool]
      have heF : e.symm (false, y') = Fin.cons false y' := (rfl)
      have heT : e.symm (true, y') = Fin.cons true y' := (rfl)
      rw [heF, heT, prodBernoulliWeight_cons, prodBernoulliWeight_cons]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    rw [hsplit p, hsplit q]
    have hpt : ∀ y' : Fin n → Bool,
        prodBernoulliWeight (Fin.tail p) y' *
            ((1 - p 0) * f (Fin.cons false y') + p 0 * f (Fin.cons true y')) ≤
          prodBernoulliWeight (Fin.tail p) y' * fMid y' := fun y' ↦ by
      have hw : 0 ≤ prodBernoulliWeight (Fin.tail p) y' :=
        prodBernoulliWeight_nonneg (fun i ↦ ⟨hp0 i.succ, (hpq i.succ).trans (hq1 i.succ)⟩) y'
      refine mul_le_mul_of_nonneg_left ?_ hw
      have hle_tf : f (Fin.cons false y') ≤ f (Fin.cons true y') := hf fun i ↦ by
        refine Fin.cases (by simp) (fun j ↦ by simp) i
      have hdiff : 0 ≤ (q 0 - p 0) * (f (Fin.cons true y') - f (Fin.cons false y')) :=
        mul_nonneg (sub_nonneg.mpr (hpq 0)) (sub_nonneg.mpr hle_tf)
      dsimp only [fMid]; linarith
    refine (Finset.sum_le_sum fun y' _ ↦ hpt y').trans ?_
    exact prodBernoulli_expectation_mono (fun i ↦ hp0 i.succ) (fun i ↦ hpq i.succ)
      (fun i ↦ hq1 i.succ) hfMid_mono

/-- Counts `true` coordinates in `y : Fin n → Bool`. -/
def boolCountTrue {n : ℕ} (y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ y i = true).card

theorem boolCountTrue_def {n : ℕ} (y : Fin n → Bool) :
    boolCountTrue y = (Finset.univ.filter fun i ↦ y i = true).card := by
  unfold boolCountTrue; rfl

private def finsetBoolEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun := fun s i ↦ decide (i ∈ s)
  invFun := fun y ↦ Finset.univ.filter fun i ↦ y i = true
  left_inv := fun s ↦ by ext i; simp
  right_inv := fun y ↦ by ext i; simp

/-- Exact binomial distribution matching for i.i.d. `Bern(q)` boolean weights on `Fin n → Bool`. -/
theorem prodBernoulli_countTrue_eq_binomial (n : ℕ) (q : unitInterval) (A : Set ℕ)
    [DecidablePred (· ∈ A)] :
    (∑ y : Fin n → Bool,
        if boolCountTrue y ∈ A then prodBernoulliWeight (fun _ ↦ (q : ℝ)) y else 0) =
      Bin(n, q).real A := by
  classical
  have hsum_finset :
      (∑ y : Fin n → Bool,
          if boolCountTrue y ∈ A then prodBernoulliWeight (fun _ ↦ (q : ℝ)) y else 0) =
        ∑ s : Finset (Fin n),
          if s.card ∈ A then (q : ℝ) ^ s.card * (1 - (q : ℝ)) ^ (n - s.card) else 0 := by
    rw [← Equiv.sum_comp (finsetBoolEquiv n)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hcnt : boolCountTrue ((finsetBoolEquiv n) s) = s.card := by
      simp [boolCountTrue, finsetBoolEquiv]
    have hw : prodBernoulliWeight (fun _ ↦ (q : ℝ)) ((finsetBoolEquiv n) s) =
        (q : ℝ) ^ s.card * (1 - (q : ℝ)) ^ (n - s.card) := by
      unfold prodBernoulliWeight finsetBoolEquiv
      simp only [Equiv.coe_fn_mk, decide_eq_true_eq]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcard_in : (Finset.univ.filter (fun i : Fin n ↦ i ∈ s)).card = s.card := by
        congr 1; ext i; simp
      have hcard_out : (Finset.univ.filter (fun i : Fin n ↦ i ∉ s)).card = n - s.card := by
        rw [show Finset.univ.filter (fun i : Fin n ↦ i ∉ s) = sᶜ by ext; simp,
          Finset.card_compl, Fintype.card_fin]
      rw [hcard_in, hcard_out]
    rw [hcnt, hw]
  rw [hsum_finset]
  have hfib :
      (∑ s : Finset (Fin n),
          if s.card ∈ A then (q : ℝ) ^ s.card * (1 - (q : ℝ)) ^ (n - s.card) else 0) =
        ∑ k ∈ Finset.Iic n, ∑ _s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k),
          if k ∈ A then (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (n - k) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Iic n)
      (fun s _ ↦ Finset.mem_Iic.mpr (by simpa using s.card_le_univ))]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    rw [(Finset.mem_filter.mp hs).2]
  have hcard : ∀ k ∈ Finset.Iic n,
      (Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k)).card = n.choose k := fun k _ ↦ by
    rw [show Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k) =
        Finset.powersetCard k Finset.univ by ext; simp,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsum_k :
      (∑ k ∈ Finset.Iic n, ∑ _s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ s.card = k),
          if k ∈ A then (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (n - k) else 0) =
        ∑ k ∈ Finset.Iic n,
          if k ∈ A then (n.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (n - k) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_const, hcard k hk, nsmul_eq_mul]
    split_ifs <;> ring
  rw [hfib, hsum_k, ← integral_indicator_one (MeasurableSet.of_discrete),
    ProbabilityTheory.integral_binomial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ A
  · simp [hk]
  · simp [hk]

/-- Probability mass function on `Fin n → Bool` with independent coordinate Bernoulli
probabilities `p : Fin n → unitInterval`. -/
noncomputable def prodBernoulliPMF (n : ℕ) (p : Fin n → unitInterval) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (prodBernoulliWeight (fun i ↦ (p i : ℝ)) y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦
      prodBernoulliWeight_nonneg (fun i ↦ (p i).2) y),
      sum_prodBernoulliWeight_eq_one, ENNReal.ofReal_one])

theorem prodBernoulliPMF_apply {n : ℕ} (p : Fin n → unitInterval) (y : Fin n → Bool) :
    prodBernoulliPMF n p y = ENNReal.ofReal (prodBernoulliWeight (fun i ↦ (p i : ℝ)) y) := by
  simp [prodBernoulliPMF]

theorem lintegral_prodBernoulliPMF {n : ℕ} (p : Fin n → unitInterval)
    (f : (Fin n → Bool) → ℝ≥0∞) :
    ∫⁻ y, f y ∂(prodBernoulliPMF n p).toMeasure =
      ∑ y : Fin n → Bool, ENNReal.ofReal (prodBernoulliWeight (fun i ↦ (p i : ℝ)) y) * f y := by
  rw [MeasureTheory.lintegral_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ .of_discrete, prodBernoulliPMF_apply, mul_comm]

theorem integral_prodBernoulliPMF {n : ℕ} (p : Fin n → unitInterval)
    (f : (Fin n → Bool) → ℝ) :
    ∫ y, f y ∂(prodBernoulliPMF n p).toMeasure =
      ∑ y : Fin n → Bool, prodBernoulliWeight (fun i ↦ (p i : ℝ)) y * f y := by
  rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ .of_discrete, prodBernoulliPMF_apply,
    ENNReal.toReal_ofReal (prodBernoulliWeight_nonneg (fun i ↦ (p i).2) y), smul_eq_mul]

theorem prodBernoulliPMF_countTrue_eq_binomial (n : ℕ) (q : unitInterval) (A : Set ℕ) :
    (prodBernoulliPMF n fun _ ↦ q).toMeasure.real {y : Fin n → Bool | boolCountTrue y ∈ A} =
      Bin(n, q).real A := by
  classical
  rw [← integral_indicator_one (MeasurableSet.of_discrete), integral_prodBernoulliPMF,
    ← prodBernoulli_countTrue_eq_binomial n q A]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [Set.indicator_apply, Set.mem_ofPred_eq]

end Papers.arxiv_2309_03986
