module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitrios Los and Thomas Sauerwald, "Balanced Allocations in Batches: The Tower of Two Choices",
arXiv:2302.04399 (v2), https://arxiv.org/abs/2302.04399 (SPAA 2023,
https://doi.org/10.1145/3558481.3591088). Original paper copyright (c) 2023 Dimitrios Los and
Thomas Sauerwald, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_04399.BatchedDisintegration
public import Papers.arxiv_2302_04399.Tools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Observation 5.1 and Lower-Bound Probabilistic Primitives

This module formalizes the multinomial thinning engine, scaled Binomial mode-tail
anti-concentration, and Observation 5.1 (`\label{obs:simple_lower}`, lines 1150–1158) from
Section 5 ("Lower Bounds on the Gap") of Dimitrios Los and Thomas Sauerwald,
*Balanced Allocations in Batches: The Tower of Two Choices* (`arXiv:2302.04399v2`).
Theorem 5.2 (`\label{thm:lower}`) is formalized in `Papers.«arxiv-2302.04399».AdaptiveLowerBound`.

## Main declarations

* `Papers.«arxiv-2302.04399».batchMeasure_real_forall_lt_le`: sequential multinomial thinning
  upper bound on `batchMeasure` via conditional Binomial tail bounds.
* `Papers.«arxiv-2302.04399».binomial_tail_lower_scaled`: mode-tail lower bound for a scaled
  Binomial distribution `Bin(m, p)` with `p ≤ 1 / 2` and `4 ≤ m * p`.
* `Papers.«arxiv-2302.04399».lem_binomial_counterexample_n_eq_two`: small-`n` counterexample at
  `n = 2, m = 2, p = 1 / 2` showing that Lemma A.3 (`\label{lem:binomial}`) requires a
  sufficiently-large-`n` threshold.
* `Papers.«arxiv-2302.04399».ae_batchDraw_weight_eq_one`: a.e. unit-weight property under
  `allocMeasure (Measure.dirac 1)`.
* `Papers.«arxiv-2302.04399».measureReal_mono_ae`: a.e. monotonicity for `Measure.real`.
* `Papers.«arxiv-2302.04399».obs_simple_lower_counterexample_n_eq_two`: small-`n` discrepancy
  counterexample at `n = 2, b = 2` showing that Observation 5.1 with constant `1 / 10` does not
  hold for `n = 2`.
* `Papers.«arxiv-2302.04399».obs_simple_lower`: Observation 5.1 (`\label{obs:simple_lower}`),
  establishing that for `n ≥ N₀ + 1`, `b ≥ n * Real.log n`, and any random tie-breaking process
  under unit weights, `Gap(b) ≥ (1 / 10) * √((b / n) * log n)` with probability at least
  `1 - n ^ (-2)`.

## Source correspondence

* `main.tex`, Observation 5.1 (`\label{obs:simple_lower}`,
  lines 1150–1158): `obs_simple_lower`, `obs_simple_lower_counterexample_n_eq_two`.
* `main.tex`, Lemma A.3 (`\label{lem:binomial}`,
  lines 1392–1397): `lem_binomial_counterexample_n_eq_two` (with repairs in `Tools.lean`).
-/

public noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2302_04399

/-! ### 1. Finite Multinomial Thinning Engine -/

private lemma measurePreserving_sampleBin_batchMeasure {n : ℕ} (hn : 0 < n) (b : ℕ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : Fin n → ℝ) :
    let ν : Measure (Fin n) := (TauCeti.Probability.uniformMeasure 0 1).map (sampleBin hn p)
    MeasurePreserving
      (fun z : Fin b → BatchStepSpace ↦ fun l : Fin b ↦ sampleBin hn p (z l).1)
      (batchMeasure b μ) (Measure.pi fun _ : Fin b ↦ ν) := by
  intro ν
  have hcoord : MeasurePreserving (fun x : BatchStepSpace ↦ sampleBin hn p x.1)
      (allocStepMeasure μ) ν :=
    MeasurePreserving.comp ⟨measurable_sampleBin hn p, rfl⟩
      (by rw [allocStepMeasure_def]; exact measurePreserving_fst)
  rw [batchMeasure_def]
  exact measurePreserving_pi _ _ (fun _ ↦ hcoord)

private lemma real_map_sampleBin_singleton {n : ℕ} (hn : 0 < n)
    {p : Fin n → ℝ} (hp : IsProbVec p) (i : Fin n) :
    ((TauCeti.Probability.uniformMeasure 0 1).map (sampleBin hn p)).real {i} = p i := by
  rw [Measure.real, Measure.map_apply (measurable_sampleBin hn p) (measurableSet_singleton i)]
  exact uniformMeasure_real_sampleBin_eq hn hp i

private lemma measureReal_pi_sampleBin_eq_sum {n : ℕ} (hn : 0 < n) (b : ℕ)
    {p : Fin n → ℝ} (hp : IsProbVec p) (S : Finset (Fin b → Fin n)) :
    (Measure.pi fun _ : Fin b ↦
      (TauCeti.Probability.uniformMeasure 0 1).map (sampleBin hn p)).real
        (S : Set (Fin b → Fin n)) =
      ∑ x ∈ S, ∏ l : Fin b, p (x l) := by
  let ν : Measure (Fin n) := (TauCeti.Probability.uniformMeasure 0 1).map (sampleBin hn p)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sampleBin hn p).aemeasurable).mpr
      inferInstance
  have hS_eq : (S : Set (Fin b → Fin n)) = ⋃ x ∈ S, ({x} : Set (Fin b → Fin n)) := by ext x; simp
  have hbi := measureReal_biUnion_finset (μ := Measure.pi fun _ : Fin b ↦ ν) (s := S)
    (f := fun x : Fin b → Fin n ↦ ({x} : Set (Fin b → Fin n)))
    (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton x) (fun _ _ ↦ measure_ne_top _ _)
  change (Measure.pi fun _ : Fin b ↦ ν).real (S : Set (Fin b → Fin n)) = _
  rw [hS_eq, hbi]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [← Measure.real, real_map_sampleBin_singleton hn hp]

private lemma sum_pi_prod_eq_one {n : ℕ} (b : ℕ) {p : Fin n → ℝ} (hp : IsProbVec p) :
    (∑ x : Fin b → Fin n, ∏ l : Fin b, p (x l)) = 1 := by
  rw [← Fintype.sum_pow, hp.sum_eq_one, one_pow]

private lemma sum_filter_lt_eq_prob_zero {n : ℕ} (m : ℕ) {q : Fin n → ℝ} (hq : IsProbVec q)
    (T : Fin n → ℝ) (j : Fin n) (rest : List (Fin n)) (hj : T j ≤ (m : ℝ)) (hqj : q j = 1) :
    (∑ x : Fin m → Fin n,
      (if ∀ r ∈ j :: rest,
          ((Finset.univ.filter (fun l : Fin m ↦ x l = r)).card : ℝ) < T r
       then ∏ l : Fin m, q (x l) else 0)) = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  split_ifs with hlt
  · have hx_ne : ∃ l : Fin m, x l ≠ j := by
      by_contra! hall
      have hcard : (Finset.univ.filter (fun l : Fin m ↦ x l = j)).card = m := by
        rw [Finset.filter_true_of_mem (fun l _ ↦ hall l), Finset.card_univ, Fintype.card_fin]
      have hj_lt : ((Finset.univ.filter (fun l : Fin m ↦ x l = j)).card : ℝ) < T j :=
        hlt j (by simp)
      rw [hcard] at hj_lt
      linarith
    rcases hx_ne with ⟨l₀, hl₀⟩
    have hql : q (x l₀) = 0 := by
      have hle : q (x l₀) + q j ≤ ∑ i : Fin n, q i := by
        rw [← Finset.sum_pair hl₀]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hq.nonneg i
      linarith [hq.sum_eq_one, hq.nonneg (x l₀)]
    exact Finset.prod_eq_zero (Finset.mem_univ l₀) hql
  · rfl

private lemma sum_filter_lt_le_one {n : ℕ} (m : ℕ) {q : Fin n → ℝ} (hq : IsProbVec q)
    (T : Fin n → ℝ) (l : List (Fin n)) :
    (∑ x : Fin m → Fin n,
      (if ∀ r ∈ l, ((Finset.univ.filter (fun k : Fin m ↦ x k = r)).card : ℝ) < T r
       then ∏ k : Fin m, q (x k) else 0)) ≤ 1 := by
  calc
    (∑ x : Fin m → Fin n,
        (if ∀ r ∈ l, ((Finset.univ.filter (fun k : Fin m ↦ x k = r)).card : ℝ) < T r
         then ∏ k : Fin m, q (x k) else 0))
      ≤ ∑ x : Fin m → Fin n, ∏ k : Fin m, q (x k) :=
        Finset.sum_le_sum fun x _ ↦ by
          split_ifs; exacts [le_rfl, Finset.prod_nonneg fun k _ ↦ hq.nonneg (x k)]
    _ = 1 := sum_pi_prod_eq_one m hq

private lemma isProbVec_cond_drop {n : ℕ} {q : Fin n → ℝ} (hq : IsProbVec q)
    (j : Fin n) (hqj_lt : q j < 1) :
    IsProbVec (fun i : Fin n ↦ if i = j then 0 else q i / (1 - q j)) := by
  have h1q : 0 < 1 - q j := sub_pos.mpr hqj_lt
  refine ⟨fun i ↦ by dsimp only; split_ifs; exacts [le_rfl, div_nonneg (hq.nonneg i) h1q.le], ?_⟩
  have hsum : (∑ i : Fin n, if i = j then (0 : ℝ) else q i / (1 - q j)) =
      (∑ i ∈ Finset.univ.erase j, q i) / (1 - q j) := by
    rw [← Finset.add_sum_erase (s := (Finset.univ : Finset (Fin n)))
      (f := fun i ↦ if i = j then (0 : ℝ) else q i / (1 - q j)) (Finset.mem_univ j)]
    simp only [↓reduceIte, zero_add]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte]
  rw [hsum, Finset.sum_erase_eq_sub (Finset.mem_univ j), hq.sum_eq_one, div_self h1q.ne']

private lemma sum_fiber_eq_bin_mul {n : ℕ} (m : ℕ) (q : Fin n → ℝ)
    (j : Fin n) (hqj_lt : q j < 1) (T : Fin n → ℝ) (rest : List (Fin n)) (hj_not : j ∉ rest)
    (S : Finset (Fin m)) :
    let q' : Fin n → ℝ := fun i ↦ if i = j then 0 else q i / (1 - q j)
    (∑ x ∈ Finset.univ.filter (fun x : Fin m → Fin n ↦
        Finset.univ.filter (fun l : Fin m ↦ x l = j) = S),
      (if ∀ r ∈ rest, ((Finset.univ.filter (fun l : Fin m ↦ x l = r)).card : ℝ) < T r
       then ∏ l : Fin m, q (x l) else 0)) =
      (q j) ^ S.card * (1 - q j) ^ (m - S.card) *
        (∑ y : Fin (m - S.card) → Fin n,
          (if ∀ r ∈ rest,
              ((Finset.univ.filter (fun t : Fin (m - S.card) ↦ y t = r)).card : ℝ) < T r
           then ∏ t : Fin (m - S.card), q' (y t) else 0)) := by
  classical
  intro q'
  have h1q : 0 < 1 - q j := sub_pos.mpr hqj_lt
  let U : Finset (Fin m) := Finset.univ \ S
  have hU_card : U.card = m - S.card := by rw [Finset.card_sdiff]; simp [Fintype.card_fin]
  let e : U ≃ Fin (m - S.card) := Finset.equivFinOfCardEq hU_card
  let fiber : Finset (Fin m → Fin n) := Finset.univ.filter (fun x : Fin m → Fin n ↦
    Finset.univ.filter (fun l : Fin m ↦ x l = j) = S)
  let Φ : (Fin (m - S.card) → Fin n) → (Fin m → Fin n) :=
    fun y l ↦ if hl : l ∈ S then j else y (e ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, hl⟩⟩)
  let Ψ : (Fin m → Fin n) → (Fin (m - S.card) → Fin n) := fun x t ↦ x (e.symm t).1
  have hxS : ∀ x ∈ fiber, ∀ l, l ∈ S ↔ x l = j := fun x hx l ↦ by
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [← hx, Finset.mem_filter]; simp
  have hΦΨ : ∀ x ∈ fiber, Φ (Ψ x) = x := fun x hx ↦ funext fun l ↦ by
    simp only [Φ, Ψ]
    split_ifs with hl
    · exact ((hxS x hx l).mp hl).symm
    · simp only [Equiv.symm_apply_apply]
  have hcard_rest : ∀ (x : Fin m → Fin n), x ∈ fiber → ∀ r ∈ rest,
      (Finset.univ.filter (fun l : Fin m ↦ x l = r)).card =
        (Finset.univ.filter (fun t : Fin (m - S.card) ↦ Ψ x t = r)).card := fun x hx r hr ↦ by
    have hrj : r ≠ j := fun h ↦ hj_not (h ▸ hr)
    refine Finset.card_bij (fun l hl ↦ e ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, fun hS ↦
      hrj ((Finset.mem_filter.mp hl).2.symm.trans ((hxS x hx l).mp hS))⟩⟩)
      (fun l hl ↦ by simp [(Finset.mem_filter.mp hl).2, Ψ])
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective h))
      (fun t ht ↦ ⟨(e.symm t).1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, by simp⟩)
  have hprod_eq : ∀ x ∈ fiber, ∏ l : Fin m, q (x l) = (q j) ^ S.card * (1 - q j) ^ (m - S.card) *
      ∏ t : Fin (m - S.card), q' (Ψ x t) := fun x hx ↦ by
    have hsplit : (∏ l : Fin m, q (x l)) = (∏ l ∈ S, q (x l)) * (∏ l ∈ U, q (x l)) :=
      (Finset.prod_sdiff (f := fun l : Fin m ↦ q (x l)) (Finset.subset_univ S)).symm.trans
        (mul_comm _ _)
    have hS_prod : (∏ l ∈ S, q (x l)) = (q j) ^ S.card := by
      rw [Finset.prod_congr rfl fun l hl ↦ by rw [(hxS x hx l).mp hl], Finset.prod_const]
    have hU_bij : (∏ l ∈ U, q (x l)) = ∏ t : Fin (m - S.card), q (Ψ x t) :=
      Finset.prod_bij (fun l hl ↦ e ⟨l, hl⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective h))
        (fun t _ ↦ ⟨(e.symm t).1, (e.symm t).2, by simp⟩) (fun l hl ↦ by simp [Ψ])
    have hmul_q' : ∀ t : Fin (m - S.card), q (Ψ x t) = (1 - q j) * q' (Ψ x t) := fun t ↦ by
      have hnotj : Ψ x t ≠ j := fun hxj ↦
        (Finset.mem_sdiff.mp (e.symm t).2).2 ((hxS x hx _).mpr hxj)
      dsimp only [q']
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnotj h))]
      field_simp [h1q.ne']
    rw [hsplit, hS_prod, hU_bij]
    simp_rw [hmul_q', Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  have hsum_zero :
      (∑ y ∈ Finset.univ.filter (fun y : Fin (m - S.card) → Fin n ↦
          ¬ ∀ t : Fin (m - S.card), y t ≠ j),
        (q j) ^ S.card * (1 - q j) ^ (m - S.card) *
          (if ∀ r ∈ rest,
              ((Finset.univ.filter (fun t : Fin (m - S.card) ↦ y t = r)).card : ℝ) < T r
           then ∏ t : Fin (m - S.card), q' (y t) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_ne_iff] at hy
    rcases hy with ⟨t₀, ht₀⟩
    split_ifs
    · rw [Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [q', ht₀]), mul_zero]
    · rw [mul_zero]
  have hsum_split :
      (∑ y : Fin (m - S.card) → Fin n,
        (q j) ^ S.card * (1 - q j) ^ (m - S.card) *
          (if ∀ r ∈ rest,
              ((Finset.univ.filter (fun t : Fin (m - S.card) ↦ y t = r)).card : ℝ) < T r
           then ∏ t : Fin (m - S.card), q' (y t) else 0)) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin (m - S.card) → Fin n ↦
          ∀ t : Fin (m - S.card), y t ≠ j),
        (q j) ^ S.card * (1 - q j) ^ (m - S.card) *
          (if ∀ r ∈ rest,
              ((Finset.univ.filter (fun t : Fin (m - S.card) ↦ y t = r)).card : ℝ) < T r
           then ∏ t : Fin (m - S.card), q' (y t) else 0) := by
    have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin (m - S.card) → Fin n ↦ ∀ t : Fin (m - S.card), y t ≠ j)
      (fun y ↦ (q j) ^ S.card * (1 - q j) ^ (m - S.card) *
        (if ∀ r ∈ rest,
            ((Finset.univ.filter (fun t : Fin (m - S.card) ↦ y t = r)).card : ℝ) < T r
         then ∏ t : Fin (m - S.card), q' (y t) else 0))
    linarith [hsum_zero]
  rw [Finset.mul_sum, hsum_split]
  refine Finset.sum_nbij' (i := Ψ) (j := Φ) ?_ ?_ hΦΨ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro t hxj
    exact (Finset.mem_sdiff.mp (e.symm t).2).2 ((hxS x hx _).mpr hxj)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ]
    split_ifs with hl
    · simp [hl]
    · simp only [hl, iff_false]; exact hy _
  · intro y _; funext t; simp [Ψ, Φ, (Finset.mem_sdiff.mp (e.symm t).2).2]
  · intro x hx
    have hiff : (∀ r ∈ rest,
        ((Finset.univ.filter (fun l : Fin m ↦ x l = r)).card : ℝ) < T r) ↔
        (∀ r ∈ rest,
          ((Finset.univ.filter (fun t : Fin (m - S.card) ↦ Ψ x t = r)).card : ℝ) < T r) :=
      forall₂_congr fun r hr ↦ by rw [hcard_rest x hx r hr]
    rw [hprod_eq x hx]
    by_cases hcond : ∀ r ∈ rest,
        ((Finset.univ.filter (fun l : Fin m ↦ x l = r)).card : ℝ) < T r
    · rw [ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc hcond)),
        ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc (hiff.mp hcond)))]
    · rw [ite_eq_right_iff.mpr (fun hc ↦ False.elim (hcond hc)),
        ite_eq_right_iff.mpr (fun hc ↦ False.elim ((mt hiff.mpr hcond) hc)), mul_zero]

private lemma sum_filter_lt_le_of_invariant {n : ℕ} (T : Fin n → ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (P : ℕ → (Fin n → ℝ) → List (Fin n) → Prop)
    (hP_prob : ∀ {m q l}, P m q l → IsProbVec q)
    (hP_bin : ∀ {m q j rest}, P m q (j :: rest) →
      ∀ (hq0 : 0 ≤ q j) (hq1 : q j ≤ 1),
        α ≤ Bin(m, ⟨q j, hq0, hq1⟩).real {k : ℕ | T j ≤ (k : ℝ)})
    (hP_step : ∀ {m q j rest}, P m q (j :: rest) → q j < 1 →
      ∀ k ≤ m, (k : ℝ) < T j →
        P (m - k) (fun i ↦ if i = j then 0 else q i / (1 - q j)) rest) :
    ∀ (l : List (Fin n)) (m : ℕ) (q : Fin n → ℝ),
      l.Nodup → P m q l →
      (∑ x : Fin m → Fin n,
        (if ∀ r ∈ l, ((Finset.univ.filter (fun k : Fin m ↦ x k = r)).card : ℝ) < T r
         then ∏ k : Fin m, q (x k) else 0)) ≤ (1 - α) ^ l.length := by
  classical
  intro l
  induction l with
  | nil =>
    intro m q _ hP
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.length_nil, pow_zero]
    have h1 : (∑ x : Fin m → Fin n, (if True then ∏ k : Fin m, q (x k) else 0)) =
        ∑ x : Fin m → Fin n, ∏ k : Fin m, q (x k) :=
      Finset.sum_congr rfl fun x _ ↦ by simp
    rw [h1]
    exact (sum_pi_prod_eq_one m (hP_prob hP)).le
  | cons j rest ih =>
    intro m q hnodup hP
    have hq : IsProbVec q := hP_prob hP
    rw [List.nodup_cons] at hnodup
    rcases (hq.le_one j).eq_or_lt with hqj_eq | hqj_lt
    · rcases hα0.eq_or_lt with hα_zero | hα_pos
      · rw [← hα_zero, sub_zero, one_pow]
        exact sum_filter_lt_le_one m hq T (j :: rest)
      · have hbin := hP_bin hP (hq.nonneg j) (hq.le_one j)
        have hTm : T j ≤ (m : ℝ) := by
          by_contra! hmT
          have hle_m : ∀ᵐ k ∂Bin(m, ⟨q j, hq.nonneg j, hq.le_one j⟩), k ≤ m :=
            ProbabilityTheory.ae_le_of_hasLaw_binomial
              (HasLaw.id (μ := Bin(m, ⟨q j, hq.nonneg j, hq.le_one j⟩)))
          have hsub_null : Bin(m, ⟨q j, hq.nonneg j, hq.le_one j⟩) {k : ℕ | T j ≤ (k : ℝ)} = 0 :=
            measure_mono_null (fun k hk ↦ by
              simp only [Set.mem_ofPred_eq, not_le] at hk ⊢
              exact Nat.lt_of_not_le fun hkm ↦
                by linarith [show (k : ℝ) ≤ (m : ℝ) from by exact_mod_cast hkm]) (ae_iff.mp hle_m)
          simp only [Measure.real, hsub_null, ENNReal.toReal_zero] at hbin
          linarith
        rw [sum_filter_lt_eq_prob_zero m hq T j rest hTm hqj_eq]
        exact pow_nonneg (sub_nonneg.mpr hα1) _
    · let q' : Fin n → ℝ := fun i ↦ if i = j then 0 else q i / (1 - q j)
      have hrewrite :
          (∑ x : Fin m → Fin n,
            (if ∀ r ∈ j :: rest,
                ((Finset.univ.filter (fun l : Fin m ↦ x l = r)).card : ℝ) < T r
             then ∏ l : Fin m, q (x l) else 0)) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ (S.card : ℝ) < T j),
            ∑ x ∈ Finset.univ.filter (fun x : Fin m → Fin n ↦
                Finset.univ.filter (fun l : Fin m ↦ x l = j) = S),
              (if ∀ r ∈ rest,
                  ((Finset.univ.filter (fun l : Fin m ↦ x l = r)).card : ℝ) < T r
               then ∏ l : Fin m, q (x l) else 0) := by
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin m → Fin n))
          (fun x ↦ Finset.univ.filter (fun l : Fin m ↦ x l = j))
          (fun x ↦ if ∀ r ∈ j :: rest,
              ((Finset.univ.filter (fun l : Fin m ↦ x l = r)).card : ℝ) < T r
            then ∏ l : Fin m, q (x l) else 0)]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin m)))
          (fun S ↦ (S.card : ℝ) < T j)]
        have hzero_ge :
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ ¬ (S.card : ℝ) < T j),
              ∑ x ∈ Finset.univ.filter (fun x : Fin m → Fin n ↦
                  Finset.univ.filter (fun l : Fin m ↦ x l = j) = S),
                (if ∀ r ∈ j :: rest,
                    ((Finset.univ.filter (fun l : Fin m ↦ x l = r)).card : ℝ) < T r
                 then ∏ l : Fin m, q (x l) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun S hS ↦ Finset.sum_eq_zero fun x hx ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hx
          split_ifs with hlt
          · exact False.elim (hS (hx ▸ hlt j (by simp)))
          · rfl
        rw [hzero_ge, add_zero]
        refine Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hx
        simp only [List.mem_cons, forall_eq_or_imp, hx, hS, true_and]
      rw [hrewrite]
      have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ (S.card : ℝ) < T j),
          (∑ x ∈ Finset.univ.filter (fun x : Fin m → Fin n ↦
              Finset.univ.filter (fun l : Fin m ↦ x l = j) = S),
            (if ∀ r ∈ rest,
                ((Finset.univ.filter (fun l : Fin m ↦ x l = r)).card : ℝ) < T r
             then ∏ l : Fin m, q (x l) else 0)) ≤
          (q j) ^ S.card * (1 - q j) ^ (m - S.card) * (1 - α) ^ rest.length := by
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rw [sum_fiber_eq_bin_mul m q j hqj_lt T rest hnodup.1 S]
        have hS_le_m : S.card ≤ m := by simpa using Finset.card_le_univ S
        have h_ih := ih (m - S.card) q' hnodup.2 (hP_step hP hqj_lt S.card hS_le_m hS)
        exact mul_le_mul_of_nonneg_left h_ih
          (mul_nonneg (pow_nonneg (hq.nonneg j) _) (pow_nonneg (sub_nonneg.mpr (hq.le_one j)) _))
      let qj : unitInterval := ⟨q j, hq.nonneg j, hq.le_one j⟩
      have hgroup :
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ (S.card : ℝ) < T j),
            (q j) ^ S.card * (1 - q j) ^ (m - S.card) * (1 - α) ^ rest.length) =
          (∑ k ∈ (Finset.Iic m).filter (fun k : ℕ ↦ (k : ℝ) < T j),
            Bin(m, qj).real {k}) * (1 - α) ^ rest.length := by
        rw [← Finset.sum_mul]
        congr 1
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun S : Finset (Fin m) ↦ (S.card : ℝ) < T j))
          (t := (Finset.Iic m).filter (fun k : ℕ ↦ (k : ℝ) < T j))
          (g := Finset.card)
          (fun S hS ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at hS ⊢
            exact ⟨by simpa using Finset.card_le_univ S, hS⟩)
          (fun S ↦ (q j) ^ S.card * (1 - q j) ^ (m - S.card))
        rw [← hfib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Iic] at hk
        have hfil_eq : (Finset.univ.filter (fun S : Finset (Fin m) ↦ (S.card : ℝ) < T j)).filter
            (fun S : Finset (Fin m) ↦ S.card = k) =
            (Finset.univ : Finset (Fin m)).powersetCard k := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hk.2, h⟩⟩
        rw [hfil_eq, Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2],
          Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, binomial_real_singleton]
        ring
      have hbin_sum :
          (∑ k ∈ (Finset.Iic m).filter (fun k : ℕ ↦ (k : ℝ) < T j), Bin(m, qj).real {k}) ≤
            1 - α := by
        have htot : (∑ k ∈ Finset.Iic m, Bin(m, qj).real {k}) = 1 := by
          have h1 : ∫ _ : ℝ, (1 : ℝ) ∂Bin(ℝ, m, qj) = 1 := by simp
          rw [integral_map_cast_binomial] at h1
          simpa only [binomial_real_singleton, smul_eq_mul, mul_one] using h1
        have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Iic m)
          (fun k : ℕ ↦ (k : ℝ) < T j) (fun k ↦ Bin(m, qj).real {k})
        have hge_eq : (∑ k ∈ (Finset.Iic m).filter (fun k : ℕ ↦ ¬ (k : ℝ) < T j),
            Bin(m, qj).real {k}) = Bin(m, qj).real {k : ℕ | T j ≤ (k : ℝ)} := by
          have hle_m : ∀ᵐ k ∂Bin(m, qj), k ≤ m :=
            ProbabilityTheory.ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(m, qj)))
          have hsub_ae : ({k : ℕ | T j ≤ (k : ℝ)} : Set ℕ) =ᵐ[Bin(m, qj)]
              ((Finset.Iic m).filter (fun k : ℕ ↦ T j ≤ (k : ℝ)) : Set ℕ) :=
            hle_m.mono fun k hk ↦ by
              simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic]
              exact ⟨fun h ↦ ⟨hk, h⟩, fun h ↦ h.2⟩
          rw [measureReal_congr hsub_ae, ← sum_measureReal_singleton]
          exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, not_lt]) fun _ _ ↦ rfl
        have hbin := hP_bin hP (hq.nonneg j) (hq.le_one j)
        linarith
      calc
        _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ (S.card : ℝ) < T j),
              (q j) ^ S.card * (1 - q j) ^ (m - S.card) * (1 - α) ^ rest.length :=
            Finset.sum_le_sum hterm
        _ = (∑ k ∈ (Finset.Iic m).filter (fun k : ℕ ↦ (k : ℝ) < T j),
              Bin(m, qj).real {k}) * (1 - α) ^ rest.length := hgroup
        _ ≤ (1 - α) * (1 - α) ^ rest.length :=
            mul_le_mul_of_nonneg_right hbin_sum (pow_nonneg (sub_nonneg.mpr hα1) _)
        _ = (1 - α) ^ (j :: rest).length := by rw [List.length_cons, pow_succ']

/-- Sequential multinomial thinning bound on `batchMeasure`: if every conditional bin probability
in a `Nodup` list `binsList` yields a Binomial tail probability at least `α` whenever the remaining
balls satisfy the residual threshold lower bound, then the probability that every bin in `binsList`
receives strictly fewer than `T j` balls is at most `(1 - α) ^ binsList.length`. -/
theorem batchMeasure_real_forall_lt_le {n : ℕ} (hn : 0 < n) (b : ℕ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : Fin n → ℝ} (hp : IsProbVec p)
    (binsList : List (Fin n)) (hnodup : binsList.Nodup)
    (T : Fin n → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hstep : ∀ (prev : List (Fin n)) (j : Fin n) (rest : List (Fin n)),
      binsList = prev ++ j :: rest →
      ∀ (m' : ℕ) (q : Fin n → ℝ), IsProbVec q →
        (∀ i ∈ prev, q i = 0) →
        (∀ i, i ∉ prev → q i * (1 - ∑ r ∈ prev.toFinset, p r) = p i) →
        ((b : ℝ) - ∑ r ∈ prev.toFinset, T r ≤ (m' : ℝ)) →
        ∀ (hq0 : 0 ≤ q j) (hq1 : q j ≤ 1),
          α ≤ Bin(m', ⟨q j, hq0, hq1⟩).real {k : ℕ | T j ≤ (k : ℝ)}) :
    (batchMeasure b μ).real {z : Fin b → BatchStepSpace |
      ∀ j ∈ binsList,
        ((Finset.univ.filter (fun l : Fin b ↦ sampleBin hn p (z l).1 = j)).card : ℝ) < T j} ≤
      (1 - α) ^ binsList.length := by
  classical
  let f : (Fin b → BatchStepSpace) → (Fin b → Fin n) := fun z l ↦ sampleBin hn p (z l).1
  let E_fin : Finset (Fin b → Fin n) := Finset.univ.filter (fun x : Fin b → Fin n ↦
    ∀ j ∈ binsList, ((Finset.univ.filter (fun l : Fin b ↦ x l = j)).card : ℝ) < T j)
  have hmp := measurePreserving_sampleBin_batchMeasure hn b μ p
  have hpre : {z : Fin b → BatchStepSpace |
      ∀ j ∈ binsList,
        ((Finset.univ.filter (fun l : Fin b ↦ sampleBin hn p (z l).1 = j)).card : ℝ) < T j} =
      f ⁻¹' (E_fin : Set (Fin b → Fin n)) := by ext z; simp [f, E_fin]
  have hprob_nu : IsProbabilityMeasure
      ((TauCeti.Probability.uniformMeasure 0 1).map (sampleBin hn p)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_sampleBin hn p).aemeasurable).mpr inferInstance
  rw [hpre, hmp.measureReal_preimage (MeasurableSet.of_discrete.nullMeasurableSet),
    measureReal_pi_sampleBin_eq_sum hn b hp E_fin]
  dsimp only [E_fin]; rw [Finset.sum_filter]
  let P : ℕ → (Fin n → ℝ) → List (Fin n) → Prop := fun m q l ↦
    ∃ prev : List (Fin n), binsList = prev ++ l ∧ IsProbVec q ∧ (∀ i ∈ prev, q i = 0) ∧
      (∀ i, i ∉ prev → q i * (1 - ∑ r ∈ prev.toFinset, p r) = p i) ∧
      ((b : ℝ) - ∑ r ∈ prev.toFinset, T r ≤ (m : ℝ))
  refine sum_filter_lt_le_of_invariant T hα0 hα1 P
    (fun ⟨_, _, hq, _, _, _⟩ ↦ hq)
    (fun ⟨prev, hsplit, hq, hzero, hprop, hm⟩ hq0 hq1 ↦
      hstep prev _ _ hsplit _ _ hq hzero hprop hm hq0 hq1)
    ?_ binsList b p hnodup ⟨[], rfl, hp, by simp, by simp, by simp⟩
  rintro m q j rest ⟨prev, hsplit, hq, hzero, hprop, hm⟩ hqj_lt k hk_le_m hk_lt
  have hj_not_prev : j ∉ prev := by
    have hnd := hnodup; rw [hsplit, List.nodup_append] at hnd
    exact fun hj_mem ↦ hnd.2.2 j hj_mem j (by simp) rfl
  refine ⟨prev ++ [j], by simp [hsplit], isProbVec_cond_drop hq j hqj_lt, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hip | rfl
    · simp [hip, hzero]
    · simp
  · intro i hi
    simp only [List.mem_append, List.mem_singleton, not_or] at hi
    have hfil : (prev ++ [j]).toFinset = insert j prev.toFinset := by ext r; simp
    rw [hfil, Finset.sum_insert (by simpa using hj_not_prev)]
    have h1qj : 1 - q j ≠ 0 := (sub_pos.mpr hqj_lt).ne'
    have hq_i : (if i = j then (0 : ℝ) else q i / (1 - q j)) = q i / (1 - q j) := by
      split_ifs with h
      · exact False.elim (hi.2 h)
      · rfl
    change (if i = j then (0 : ℝ) else q i / (1 - q j)) *
        (1 - (p j + ∑ r ∈ prev.toFinset, p r)) = p i
    rw [hq_i]
    have hS_eq : 1 - (p j + ∑ r ∈ prev.toFinset, p r) =
        (1 - q j) * (1 - ∑ r ∈ prev.toFinset, p r) := by linarith [hprop j hj_not_prev]
    rw [hS_eq]
    calc
      (q i / (1 - q j)) * ((1 - q j) * (1 - ∑ r ∈ prev.toFinset, p r))
        = q i * (1 - ∑ r ∈ prev.toFinset, p r) := by field_simp [h1qj]
      _ = p i := hprop i hi.1
  · have hfil : (prev ++ [j]).toFinset = insert j prev.toFinset := by ext r; simp
    rw [hfil, Finset.sum_insert (by simpa using hj_not_prev), Nat.cast_sub hk_le_m]
    linarith

/-! ### 2. Scaled Binomial Mode-Tail Anti-Concentration -/

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h2 : (1 - x) * (1 + 2 * x) ≤ (1 - x) * Real.exp (2 * x) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * x)]) (by linarith)
  have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg (-2 * x))
  rw [mul_assoc, ← Real.exp_add, show 2 * x + -2 * x = 0 by ring, Real.exp_zero,
    mul_one, one_mul] at h3
  exact h3

private lemma binomial_real_singleton_succ_mul (m k : ℕ) (p : unitInterval) (hkm : k < m) :
    Bin(m, p).real {k + 1} * ((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) =
      Bin(m, p).real {k} * ((m - k : ℕ) : ℝ) * (p : ℝ) := by
  simp only [binomial_real_singleton]
  have hchoose : (m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq m k
  have hsub : m - k = (m - (k + 1)) + 1 := by omega
  calc
    (m.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (m - (k + 1)) *
        ((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ))
      = ((m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((p : ℝ) ^ k * (p : ℝ)) *
          ((1 - (p : ℝ)) ^ (m - (k + 1)) * (1 - (p : ℝ))) := by rw [pow_succ]; ring
    _ = (m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k) *
          ((m - k : ℕ) : ℝ) * (p : ℝ) := by rw [hchoose, hsub, pow_succ]; ring

private lemma binomial_real_singleton_le_mode (m k : ℕ) (p : unitInterval) (hp1 : (p : ℝ) < 1) :
    Bin(m, p).real {k} ≤ Bin(m, p).real {⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊} := by
  set z₀ : ℕ := ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hz₀_le_mp : (z₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (p : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hp0)
  have hmp_lt_z₀ : ((m + 1 : ℕ) : ℝ) * (p : ℝ) < (z₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hz₀_le_m : z₀ ≤ m := by
    have hlt : z₀ < m + 1 := (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hp0)).mpr
      (mul_lt_of_lt_one_right (Nat.cast_pos.mpr (Nat.succ_pos m)) hp1)
    omega
  have hup : ∀ j : ℕ, j < z₀ → Bin(m, p).real {j} ≤ Bin(m, p).real {j + 1} := fun j hj ↦ by
    have hjm : j < m := lt_of_lt_of_le hj hz₀_le_m
    have hrec := binomial_real_singleton_succ_mul m j p hjm
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hj
    have hineq : ((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) ≤ ((m - j : ℕ) : ℝ) * (p : ℝ) := by
      rw [Nat.cast_sub hjm.le]; push_cast at hj1 hz₀_le_mp ⊢; linarith
    have hpos : 0 < ((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) := by positivity
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hineq measureReal_nonneg).trans_eq
      (by linarith [hrec])) hpos
  have hdown : ∀ j : ℕ, z₀ ≤ j → j < m →
      Bin(m, p).real {j + 1} ≤ Bin(m, p).real {j} := fun j hj hjm ↦ by
    have hrec := binomial_real_singleton_succ_mul m j p hjm
    have hj1 : (z₀ : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hj
    have hineq : ((m - j : ℕ) : ℝ) * (p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) := by
      rw [Nat.cast_sub hjm.le]; push_cast at hj1 hmp_lt_z₀ ⊢; linarith
    have hpos : 0 < ((j + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) := by positivity
    exact le_of_mul_le_mul_right (le_trans (by linarith [hrec])
      (mul_le_mul_of_nonneg_left hineq measureReal_nonneg)) hpos
  have hup_iter : ∀ d j : ℕ, j + d ≤ z₀ → Bin(m, p).real {j} ≤ Bin(m, p).real {j + d} := by
    intro d; induction d with
    | zero => intro j _; simp
    | succ d ih =>
      intro j hjd
      exact (hup j (by omega)).trans
        (by rw [show j + (d + 1) = (j + 1) + d by omega]; exact ih _ (by omega))
  have hdown_iter : ∀ d : ℕ, z₀ + d ≤ m → Bin(m, p).real {z₀ + d} ≤ Bin(m, p).real {z₀} := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hzd; rw [show z₀ + (d + 1) = (z₀ + d) + 1 by omega]
      exact (hdown (z₀ + d) (by omega) (by omega)).trans (ih (by omega))
  rcases le_or_gt k z₀ with hkz | hkz
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkz; rw [hd]; exact hup_iter d k (by omega)
  · rcases le_or_gt k m with hkm | hkm
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkz.le; rw [hd]; exact hdown_iter d (by omega)
    · rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hkm]; simp [measureReal_nonneg]

private lemma sum_Iic_binomial_real_singleton (m : ℕ) (p : unitInterval) :
    (∑ k ∈ Finset.Iic m, Bin(m, p).real {k}) = 1 := by
  have h1 : ∫ _ : ℝ, (1 : ℝ) ∂Bin(ℝ, m, p) = 1 := by simp
  rw [integral_map_cast_binomial] at h1
  simpa only [binomial_real_singleton, smul_eq_mul, mul_one] using h1

private lemma sum_Iic_binomial_real_singleton_mul_sub_sq (m : ℕ) (p : unitInterval) :
    (∑ k ∈ Finset.Iic m, Bin(m, p).real {k} * ((k : ℝ) - (m : ℝ) * (p : ℝ)) ^ 2) =
      (p : ℝ) * (1 - (p : ℝ)) * (m : ℝ) := by
  have hmean : ∫ x : ℝ, x ∂Bin(ℝ, m, p) = (p : ℝ) * m :=
    integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, m, p)))
  have hsq : ∫ x : ℝ, x ^ 2 ∂Bin(ℝ, m, p) = (p : ℝ) * (1 - p) * m + ((p : ℝ) * m) ^ 2 :=
    TauCeti.Probability.integral_sq_id_map_cast_binomial m p
  have h1 := sum_Iic_binomial_real_singleton m p
  rw [integral_map_cast_binomial] at hmean hsq
  simp only [smul_eq_mul, ← binomial_real_singleton] at hmean hsq
  calc
    (∑ k ∈ Finset.Iic m, Bin(m, p).real {k} * ((k : ℝ) - (m : ℝ) * (p : ℝ)) ^ 2)
      = (∑ k ∈ Finset.Iic m, Bin(m, p).real {k} * (k : ℝ) ^ 2) -
          2 * ((p : ℝ) * m) * (∑ k ∈ Finset.Iic m, Bin(m, p).real {k} * (k : ℝ)) +
          ((p : ℝ) * m) ^ 2 * (∑ k ∈ Finset.Iic m, Bin(m, p).real {k}) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (p : ℝ) * (1 - (p : ℝ)) * (m : ℝ) := by rw [hsq, hmean, h1]; ring

private lemma three_div_twenty_sqrt_le_binomial_mode {m : ℕ} {p : unitInterval}
    (hp1 : (p : ℝ) ≤ 1 / 2) (hμ : 4 ≤ (m : ℝ) * (p : ℝ)) :
    3 / (20 * Real.sqrt ((m : ℝ) * (p : ℝ))) ≤
      Bin(m, p).real {⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊} := by
  set μ : ℝ := (m : ℝ) * (p : ℝ)
  set z₀ : ℕ := ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊
  have hμ_pos : 0 < μ := by linarith
  have hsqrt_ge : 2 ≤ Real.sqrt μ := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by linarith)
  let S : Finset ℕ := (Finset.Iic m).filter (fun k : ℕ ↦ |(k : ℝ) - μ| ≤ 2 * Real.sqrt μ)
  let Sc : Finset ℕ := (Finset.Iic m).filter (fun k : ℕ ↦ ¬ (|(k : ℝ) - μ| ≤ 2 * Real.sqrt μ))
  have hSc_le : (∑ k ∈ Sc, Bin(m, p).real {k}) ≤ 1 / 4 := by
    have hmul : 4 * μ * (∑ k ∈ Sc, Bin(m, p).real {k}) ≤
        ∑ k ∈ Finset.Iic m, Bin(m, p).real {k} * ((k : ℝ) - μ) ^ 2 := by
      calc
        4 * μ * (∑ k ∈ Sc, Bin(m, p).real {k})
          = ∑ k ∈ Sc, Bin(m, p).real {k} * (4 * μ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ ∑ k ∈ Sc, Bin(m, p).real {k} * ((k : ℝ) - μ) ^ 2 :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (by
              simp only [Sc, Finset.mem_filter, not_le] at hk
              have hsq : (2 * Real.sqrt μ) ^ 2 ≤ |(k : ℝ) - μ| ^ 2 :=
                pow_le_pow_left₀ (by positivity) hk.2.le 2
              rw [sq_abs, mul_pow, Real.sq_sqrt hμ_pos.le] at hsq; linarith) measureReal_nonneg
        _ ≤ ∑ k ∈ Finset.Iic m, Bin(m, p).real {k} * ((k : ℝ) - μ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              mul_nonneg measureReal_nonneg (sq_nonneg _)
    have hvar : (∑ k ∈ Finset.Iic m, Bin(m, p).real {k} * ((k : ℝ) - μ) ^ 2) ≤ μ := by
      rw [sum_Iic_binomial_real_singleton_mul_sub_sq]
      nlinarith [unitInterval.nonneg p, Nat.cast_nonneg (α := ℝ) m,
        show 1 - (p : ℝ) ≤ 1 from sub_le_self 1 (unitInterval.nonneg p)]
    nlinarith
  have hS_ge : 3 / 4 ≤ ∑ k ∈ S, Bin(m, p).real {k} := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Iic m)
      (fun k : ℕ ↦ |(k : ℝ) - μ| ≤ 2 * Real.sqrt μ) (fun k : ℕ ↦ Bin(m, p).real {k})
    rw [sum_Iic_binomial_real_singleton] at hsplit
    change (∑ k ∈ S, Bin(m, p).real {k}) + (∑ k ∈ Sc, Bin(m, p).real {k}) = 1 at hsplit
    linarith
  have hS_le_card : (∑ k ∈ S, Bin(m, p).real {k}) ≤ (S.card : ℝ) * Bin(m, p).real {z₀} :=
    (Finset.sum_le_sum fun k _ ↦ binomial_real_singleton_le_mode m k p (by linarith)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have hcard_le : (S.card : ℝ) ≤ 5 * Real.sqrt μ := by
    set a : ℕ := ⌈μ - 2 * Real.sqrt μ⌉₊
    set b : ℕ := ⌊μ + 2 * Real.sqrt μ⌋₊
    have hcard_nat : S.card ≤ b + 1 - a := by
      rw [← Nat.card_Icc]
      refine Finset.card_le_card fun k hk ↦ ?_
      simp only [S, Finset.mem_filter, abs_le, Finset.mem_Icc] at hk ⊢
      exact ⟨Nat.ceil_le.mpr (by linarith), (Nat.le_floor_iff (by positivity)).mpr (by linarith)⟩
    have ha_ge : μ - 2 * Real.sqrt μ ≤ (a : ℝ) := Nat.le_ceil _
    have hb_le : (b : ℝ) ≤ μ + 2 * Real.sqrt μ := Nat.floor_le (by positivity)
    rcases le_or_gt a (b + 1) with hab | hab
    · have hcast : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
        rw [Nat.cast_sub hab, Nat.cast_add, Nat.cast_one]
      have h1 : (S.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      linarith
    · rw [Nat.sub_eq_zero_of_le hab.le] at hcard_nat
      have h0 : (S.card : ℝ) ≤ 0 := by exact_mod_cast hcard_nat
      linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(measureReal_nonneg : 0 ≤ Bin(m, p).real {z₀})]

private lemma binomial_mode_add_ge {m K k : ℕ} {p : unitInterval}
    (hp1 : (p : ℝ) ≤ 1 / 2) (hμ_pos : 0 < (m : ℝ) * (p : ℝ))
    (hK : 4 * (K : ℝ) ≤ (m : ℝ) * (p : ℝ))
    (hzm : ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊ + K ≤ m) (hk : k ≤ K) :
    Bin(m, p).real {⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊} *
        Real.exp (-4 * (K : ℝ) * (k : ℝ) / ((m : ℝ) * (p : ℝ))) ≤
      Bin(m, p).real {⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊ + k} := by
  set μ : ℝ := (m : ℝ) * (p : ℝ)
  set z₀ : ℕ := ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hz₀_le : (z₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (p : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hp0)
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ K := Nat.le_of_succ_le hk
    have hzk_lt_m : z₀ + k < m := by omega
    have hrec := binomial_real_singleton_succ_mul m (z₀ + k) p hzk_lt_m
    set A : ℝ := ((z₀ + k + 1 : ℕ) : ℝ) * (1 - (p : ℝ))
    set B : ℝ := ((m - (z₀ + k) : ℕ) : ℝ) * (p : ℝ)
    have hA_ge : μ / 2 ≤ A := by
      have : ((m + 1 : ℕ) : ℝ) * (p : ℝ) ≤ (z₀ : ℝ) + (k : ℝ) + 1 := by
        linarith [Nat.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * (p : ℝ)), Nat.cast_nonneg (α := ℝ) k]
      dsimp only [μ, A]; push_cast at this ⊢; nlinarith
    have hA_pos : 0 < A := by linarith
    have hAB_le : A - B ≤ (K : ℝ) := by
      have hk1 : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk
      dsimp only [A, B]; rw [Nat.cast_sub hzk_lt_m.le]; push_cast at hz₀_le ⊢; linarith
    have hratio : 1 - 2 * (K : ℝ) / μ ≤ B / A := by
      have h1 : (A - B) / A ≤ (K : ℝ) / (μ / 2) :=
        div_le_div₀ (Nat.cast_nonneg K) hAB_le (by linarith) hA_ge
      have h2 : B / A = 1 - (A - B) / A := by field_simp [hA_pos.ne']; ring
      linarith [show (K : ℝ) / (μ / 2) = 2 * (K : ℝ) / μ by ring]
    have hexp_step : Real.exp (-4 * (K : ℝ) / μ) ≤ B / A := by
      have hexp := exp_neg_two_mul_le_one_sub (by positivity : 0 ≤ 2 * (K : ℝ) / μ)
        ((div_le_iff₀ hμ_pos).mpr (by linarith))
      rw [show -2 * (2 * (K : ℝ) / μ) = -4 * (K : ℝ) / μ by ring] at hexp
      exact hexp.trans hratio
    have hstep_eq : Bin(m, p).real {z₀ + (k + 1)} = Bin(m, p).real {z₀ + k} * (B / A) := by
      rw [show z₀ + (k + 1) = z₀ + k + 1 by omega, ← mul_div_assoc, eq_div_iff hA_pos.ne']
      dsimp only [A, B]; linarith [hrec]
    calc
      Bin(m, p).real {z₀} * Real.exp (-4 * (K : ℝ) * ((k + 1 : ℕ) : ℝ) / μ)
        = (Bin(m, p).real {z₀} * Real.exp (-4 * (K : ℝ) * (k : ℝ) / μ)) *
            Real.exp (-4 * (K : ℝ) / μ) := by
          symm; rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      _ ≤ Bin(m, p).real {z₀ + k} * (B / A) :=
          mul_le_mul (ih hk_le) hexp_step (Real.exp_nonneg _) measureReal_nonneg
      _ = Bin(m, p).real {z₀ + (k + 1)} := hstep_eq.symm

/-- Mode-tail lower bound for a scaled Binomial distribution `Bin(m, p)` with `p ≤ 1 / 2` and
`4 ≤ m * p`: `n ^ (-2 * exp_tail) ≤ Bin(m, p).real {k | m * p + a * √(m * p * log n) ≤ k}`. -/
theorem binomial_tail_lower_scaled {m n : ℕ} {p : unitInterval} {a b_hi exp_tail : ℝ}
    (hp1 : (p : ℝ) ≤ 1 / 2) (hμ_ge4 : 4 ≤ (m : ℝ) * (p : ℝ))
    (ha_pos : 0 < a) (hab : 2 * a ≤ b_hi)
    (hL_ge : 4 ≤ a * Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log (n : ℝ)))
    (h4K_le_μ : 4 * b_hi * Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log (n : ℝ)) ≤ (m : ℝ) * (p : ℝ))
    (hexp_bnd : (n : ℝ) ^ (-exp_tail) ≤ Real.exp (-4 * b_hi ^ 2 * Real.log (n : ℝ)))
    (hpow_bnd : (n : ℝ) ^ (-exp_tail) ≤ (3 * (b_hi - a) / 40) * Real.sqrt (Real.log (n : ℝ)))
    (hn_pos : 0 < (n : ℝ)) :
    (n : ℝ) ^ (-2 * exp_tail) ≤
      Bin(m, p).real {k : ℕ |
        (m : ℝ) * (p : ℝ) + a * Real.sqrt ((m : ℝ) * (p : ℝ) * Real.log (n : ℝ)) ≤ (k : ℝ)} := by
  set μ : ℝ := (m : ℝ) * (p : ℝ)
  set L : ℝ := Real.sqrt (μ * Real.log (n : ℝ))
  set z₀ : ℕ := ⌊((m + 1 : ℕ) : ℝ) * (p : ℝ)⌋₊
  have hμ_pos : 0 < μ := by linarith
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  set K₁ : ℕ := ⌈a * L⌉₊
  set K₂ : ℕ := ⌊b_hi * L⌋₊
  have hK₂_le : (K₂ : ℝ) ≤ b_hi * L := Nat.floor_le (mul_nonneg (by linarith) hL0)
  have hK₁_ge : a * L ≤ (K₁ : ℝ) := Nat.le_ceil _
  have hdiff_K' : (b_hi - a) * (1 / 2) * L ≤ (K₂ : ℝ) - (K₁ : ℝ) := by
    have hK₂_gt : b_hi * L - 1 < (K₂ : ℝ) := by linarith [Nat.lt_floor_add_one (b_hi * L)]
    have hK₁_lt : (K₁ : ℝ) < a * L + 1 := Nat.ceil_lt_add_one (mul_nonneg ha_pos.le hL0)
    nlinarith [hL_ge, hab, hL0]
  have hK₁_lt_K₂ : K₁ < K₂ := by
    have : 2 ≤ (b_hi - a) * (1 / 2) * L := by nlinarith [hL_ge, hab]
    exact_mod_cast (by linarith only [this, hdiff_K'] : (K₁ : ℝ) < (K₂ : ℝ))
  have h4K₂_le_μ : 4 * (K₂ : ℝ) ≤ μ := by linarith [hK₂_le, h4K_le_μ]
  have hz₀_le : (z₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (p : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg p))
  have hz₀_gt : μ < (z₀ : ℝ) + 1 := by
    have h1 := Nat.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * (p : ℝ))
    have h2 : ((m + 1 : ℕ) : ℝ) * (p : ℝ) = μ + (p : ℝ) := by dsimp only [μ]; push_cast; ring
    linarith [unitInterval.nonneg p, h1, h2]
  have hz₀K₂_le_m : z₀ + K₂ ≤ m := by
    have h2 : ((m + 1 : ℕ) : ℝ) * (p : ℝ) = μ + (p : ℝ) := by dsimp only [μ]; push_cast; ring
    have hμ_le_m : μ ≤ (m : ℝ) / 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m, hp1]
    have hlt : z₀ + K₂ < m + 1 := by
      exact_mod_cast (by linarith only [hz₀_le, h2, hp1, h4K₂_le_μ, hμ_le_m, hμ_ge4] :
        (z₀ : ℝ) + (K₂ : ℝ) < (m : ℝ) + 1)
    omega
  let T : Finset ℕ := Finset.Icc (z₀ + K₁ + 1) (z₀ + K₂)
  have hmeas_ge : (∑ z ∈ T, Bin(m, p).real {z}) ≤ Bin(m, p).real {k : ℕ | μ + a * L ≤ (k : ℝ)} := by
    rw [sum_measureReal_singleton]
    refine measureReal_mono fun z hz ↦ ?_
    simp only [T, Finset.mem_coe, Finset.mem_Icc] at hz
    have hz_ge : (z₀ : ℝ) + (K₁ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz.1
    change μ + a * L ≤ (z : ℝ)
    linarith only [hz_ge, hz₀_gt, hK₁_ge]
  have hsum_T : ((K₂ - K₁ : ℕ) : ℝ) * Bin(m, p).real {z₀} * Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) ≤
      ∑ z ∈ T, Bin(m, p).real {z} := by
    have hcardT : ((K₂ - K₁ : ℕ) : ℝ) = (T.card : ℝ) := by
      dsimp only [T]; rw [Nat.card_Icc, show z₀ + K₂ + 1 - (z₀ + K₁ + 1) = K₂ - K₁ by omega]
    rw [hcardT, mul_assoc, show (T.card : ℝ) *
        (Bin(m, p).real {z₀} * Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ)) =
      ∑ _z ∈ T, Bin(m, p).real {z₀} * Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) by simp]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    simp only [T, Finset.mem_Icc] at hz
    set k : ℕ := z - z₀
    have hk_le : k ≤ K₂ := by omega
    rw [show z = z₀ + k by omega]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) measureReal_nonneg).trans
      (binomial_mode_add_ge hp1 hμ_pos h4K₂_le_μ hz₀K₂_le_m hk_le)
    have hnum : 4 * (K₂ : ℝ) * (k : ℝ) ≤ 4 * (K₂ : ℝ) ^ 2 := by
      nlinarith [show (k : ℝ) ≤ (K₂ : ℝ) from by exact_mod_cast hk_le, Nat.cast_nonneg (α := ℝ) K₂]
    have hdiv := div_le_div_of_nonneg_right hnum hμ_pos.le
    linarith [show -4 * (K₂ : ℝ) ^ 2 / μ = -(4 * (K₂ : ℝ) ^ 2 / μ) by ring,
      show -4 * (K₂ : ℝ) * (k : ℝ) / μ = -(4 * (K₂ : ℝ) * (k : ℝ) / μ) by ring]
  have hexp_ge : (n : ℝ) ^ (-exp_tail) ≤ Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) := by
    refine hexp_bnd.trans (Real.exp_le_exp.mpr ?_)
    have hK₂_sq : 4 * (K₂ : ℝ) ^ 2 ≤ 4 * b_hi ^ 2 * L ^ 2 := by
      linarith [pow_le_pow_left₀ (Nat.cast_nonneg K₂) hK₂_le 2]
    have hL_sq : L ^ 2 = μ * Real.log (n : ℝ) := Real.sq_sqrt (by positivity)
    have hdiv : 4 * (K₂ : ℝ) ^ 2 / μ ≤ 4 * b_hi ^ 2 * Real.log (n : ℝ) :=
      (div_le_iff₀ hμ_pos).mpr (hK₂_sq.trans_eq (by rw [hL_sq]; ring))
    linarith [show -(4 * (K₂ : ℝ) ^ 2 / μ) = -4 * (K₂ : ℝ) ^ 2 / μ by ring,
      show -(4 * b_hi ^ 2 * Real.log (n : ℝ)) = -4 * b_hi ^ 2 * Real.log (n : ℝ) by ring]
  have hcoeff_ge : ((3 * (b_hi - a) / 40) * Real.sqrt (Real.log (n : ℝ))) *
        Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) ≤
      ((K₂ - K₁ : ℕ) : ℝ) * Bin(m, p).real {z₀} * Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    have hK_sub : (b_hi - a) * (1 / 2) * L ≤ ((K₂ - K₁ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hK₁_lt_K₂.le]; exact hdiff_K'
    have hsqrt_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
    have hprod : (3 * (b_hi - a) / 40) * Real.sqrt (Real.log (n : ℝ)) =
        ((b_hi - a) * (1 / 2) * L) * (3 / (20 * Real.sqrt μ)) := by
      rw [show L = Real.sqrt μ * Real.sqrt (Real.log (n : ℝ)) from Real.sqrt_mul hμ_pos.le _]
      field_simp [hsqrt_ne]; ring
    rw [hprod]
    exact mul_le_mul hK_sub (three_div_twenty_sqrt_le_binomial_mode hp1 hμ_ge4)
      (by positivity) (Nat.cast_nonneg _)
  have hpow_split : (n : ℝ) ^ (-2 * exp_tail) = (n : ℝ) ^ (-exp_tail) * (n : ℝ) ^ (-exp_tail) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc
    (n : ℝ) ^ (-2 * exp_tail) = (n : ℝ) ^ (-exp_tail) * (n : ℝ) ^ (-exp_tail) := hpow_split
    _ ≤ ((3 * (b_hi - a) / 40) * Real.sqrt (Real.log (n : ℝ))) *
          Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) :=
        mul_le_mul hpow_bnd hexp_ge (Real.rpow_nonneg hn_pos.le _)
          (mul_nonneg (div_nonneg (by linarith) (by norm_num)) (Real.sqrt_nonneg _))
    _ ≤ ((K₂ - K₁ : ℕ) : ℝ) * Bin(m, p).real {z₀} * Real.exp (-4 * (K₂ : ℝ) ^ 2 / μ) := hcoeff_ge
    _ ≤ ∑ z ∈ T, Bin(m, p).real {z} := hsum_T
    _ ≤ Bin(m, p).real {k : ℕ | μ + a * L ≤ (k : ℝ)} := hmeas_ge

/-- Small-`n` counterexample for Lemma A.3 (`\label{lem:binomial}`, `main.tex:1392–1397`):
at `n = 2`, `m = 2`, and `p = 1 / 2` (which satisfy `m ≥ n * log n`, `1 / (2 * n) ≤ p ≤ 1 / 2`,
and integer mean `m * p = 1`), for every `ξ ∈ (0, 4 / 5]` and every `κ ≥ 0`,
`Bin(2, 1 / 2).real {k : ℕ | 2 * (1 / 2) + κ * √(2 * (1 / 2) * log 2) ≤ k} ≤ 3 / 4 < 2 ^ (-ξ / 2)`.
Thus Lemma A.3 requires a sufficiently-large-`n` threshold as formalized in
`Tools.lem_binomial`. -/
theorem lem_binomial_counterexample_n_eq_two :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (2 : ℝ) * Real.log (2 : ℝ) ≤ (2 : ℝ) ∧
      1 / (2 * (2 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) ≤ 1 / 2 ∧
      ∀ {ξ : ℝ}, 0 < ξ → ξ ≤ 4 / 5 → ∀ {κ : ℝ}, 0 ≤ κ →
        Bin(2, p).real {k : ℕ |
          (2 : ℝ) * (p : ℝ) + κ * Real.sqrt ((2 : ℝ) * (p : ℝ) * Real.log (2 : ℝ)) ≤ (k : ℝ)} <
          (2 : ℝ) ^ (-ξ / 2) := by
  intro p
  refine ⟨by linarith [Real.log_two_lt_d9], by norm_num [p], by norm_num [p],
    fun {ξ} _ hξ_hi {κ} hκ ↦ ?_⟩
  let S : Set ℕ := {k : ℕ |
    (2 : ℝ) * (p : ℝ) + κ * Real.sqrt ((2 : ℝ) * (p : ℝ) * Real.log (2 : ℝ)) ≤ (k : ℝ)}
  have hS_sub : S ⊆ ({0} : Set ℕ)ᶜ := by
    intro k hk h0
    rw [Set.mem_singleton_iff] at h0
    subst h0
    have hsqrt : 0 ≤ κ * Real.sqrt ((2 : ℝ) * (p : ℝ) * Real.log (2 : ℝ)) :=
      mul_nonneg hκ (Real.sqrt_nonneg _)
    have h1 : (1 : ℝ) ≤ 0 := by
      simpa [S, p] using le_trans (le_add_of_nonneg_right hsqrt) hk
    linarith
  have hmeas_le : Bin(2, p).real S ≤ 3 / 4 := by
    have h1 := measureReal_mono hS_sub (measure_ne_top Bin(2, p) _)
    rw [probReal_compl_eq_one_sub (measurableSet_singleton 0), binomial_real_singleton] at h1
    have hp_val : (p : ℝ) = 1 / 2 := rfl
    rw [hp_val] at h1
    norm_num at h1
    exact h1
  have hpow_ge : (2 : ℝ) ^ (-(2 / 5 : ℝ)) ≤ (2 : ℝ) ^ (-ξ / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlt_rpow : (3 / 4 : ℝ) < (2 : ℝ) ^ (-(2 / 5 : ℝ)) := by
    by_contra! hle
    have hpow5 := pow_le_pow_left₀ (Real.rpow_nonneg zero_le_two _) hle 5
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      show (-(2 / 5 : ℝ)) * ((5 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg zero_le_two, Real.rpow_natCast] at hpow5
    norm_num at hpow5
  exact hmeas_le.trans_lt (hlt_rpow.trans_le hpow_ge)

/-! ### 3. Observation 5.1 (`\label{obs:simple_lower}`) and Small-`n` Discrepancy -/

/-- Almost everywhere under `allocMeasure (Measure.dirac 1)`, every ball in batch `k` has weight
`1`. -/
theorem ae_batchDraw_weight_eq_one (b k : ℕ) :
    ∀ᵐ ω ∂allocMeasure (Measure.dirac (1 : ℝ)), ∀ l : Fin b, (batchDraw b k ω l).2 = 1 := by
  rw [ae_all_iff]
  intro l
  have hm : Measurable (stepWeight (k * b + l.val)) :=
    (measurable_stepWeight_filtration (Nat.lt_succ_self _)).mono (allocFiltration.le _) le_rfl
  have hmp := (hasLaw_stepWeight (Measure.dirac (1 : ℝ)) (k * b + l.val)).measurePreserving hm
  refine ae_iff.mpr ?_
  change (allocMeasure (Measure.dirac (1 : ℝ)))
    (stepWeight (k * b + l.val) ⁻¹' ({1}ᶜ : Set ℝ)) = 0
  rw [← Measure.map_apply hm (measurableSet_singleton (1 : ℝ)).compl, hmp.map_eq,
    Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ)).compl]
  simp

/-- A.e. set monotonicity for `Measure.real` on finite measures. -/
theorem measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : Set Ω} (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

private lemma stepGap_batchSortedLoad_dirac_one_ge_of_count {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {p : Fin n → ℝ} (hp : IsProbVec p) (ω : AllocTraj)
    (hw : ∀ l : Fin b, (batchDraw b 0 ω l).2 = 1) (i : Fin n) {T : ℝ}
    (hi : T ≤ ((Finset.univ.filter (fun l : Fin b ↦
      sampleBin hn (oneChoiceVec n) (batchDraw b 0 ω l).1 = i)).card : ℝ)) :
    T - (b : ℝ) / (n : ℝ) ≤ stepGap hn b (tieBrokenPolicy hn b p) b ω := by
  have h1 := stepGap_mul_right hn hb (tieBrokenPolicy hn b p) 1 ω
  rw [one_mul] at h1
  rw [h1, batchSortedLoad_tieBrokenPolicy_one hn b hp, batchSortedLoad_succ, batchSortedLoad_zero,
    batchSortedUpdate_def, sortDesc_apply]
  let raw := batchRawUpdate (0 : Fin n → ℝ)
    (fun l : Fin b ↦ sampleBin hn (oneChoiceVec n) (batchDraw b 0 ω l).1)
    (fun l : Fin b ↦ (batchDraw b 0 ω l).2) b
  have hsum0 : (∑ j : Fin n, raw j) = 0 := by
    dsimp only [raw]; rw [sum_batchRawUpdate_eq hn]; simp
  change sortDesc raw ⟨0, hn⟩ ≥ T - (b : ℝ) / (n : ℝ)
  have hgap : sortDesc raw ⟨0, hn⟩ = gap raw := by
    rw [gap_eq_sortedNormalizedLoad_zero hn, sortedNormalizedLoad_of_sum_eq_zero hsum0]
  rw [hgap]
  have hnorm : normalizedLoad raw i =
      ((Finset.univ.filter (fun l : Fin b ↦
        sampleBin hn (oneChoiceVec n) (batchDraw b 0 ω l).1 = i)).card : ℝ) -
        (b : ℝ) / (n : ℝ) := by
    rw [normalizedLoad_apply, totalWeight_def, hsum0, zero_div, sub_zero]
    dsimp only [raw]; rw [batchRawUpdate_apply]
    rw [Finset.filter_true_of_mem fun j _ ↦ j.isLt, Pi.zero_apply, zero_add, Finset.sum_sub_distrib]
    have hs1 : (∑ x : Fin b,
        if sampleBin hn (oneChoiceVec n) (batchDraw b 0 ω x).1 = i
        then (batchDraw b 0 ω x).2 else 0) =
        ((Finset.univ.filter (fun l : Fin b ↦
          sampleBin hn (oneChoiceVec n) (batchDraw b 0 ω l).1 = i)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_congr rfl (fun l _ ↦ hw l), Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hs2 : (∑ x : Fin b, (batchDraw b 0 ω x).2 / (n : ℝ)) = (b : ℝ) / (n : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_congr rfl (fun l _ ↦ hw l), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hs1, hs2]
  exact (sub_le_sub_right hi _).trans (hnorm ▸ normalizedLoad_le_gap raw i)

private lemma stepGap_tieBrokenPolicy_two_zero_of_distinct (ω : AllocTraj)
    (hw : ∀ l : Fin 2, (batchDraw 2 0 ω l).2 = 1)
    (hdiff : sampleBin (by decide : 0 < 2) (oneChoiceVec 2) (batchDraw 2 0 ω 0).1 ≠
      sampleBin (by decide : 0 < 2) (oneChoiceVec 2) (batchDraw 2 0 ω 1).1) :
    stepGap (by decide : 0 < 2) 2 (tieBrokenPolicy (by decide) 2 (oneChoiceVec 2)) 2 ω = 0 := by
  have hmul := stepGap_mul_right (by decide : 0 < 2) (by decide : 0 < 2)
    (tieBrokenPolicy (by decide) 2 (oneChoiceVec 2)) 1 ω
  rw [one_mul] at hmul
  rw [hmul, batchSortedLoad_tieBrokenPolicy_one (by decide) 2 (isProbVec_oneChoiceVec (by decide)),
    batchSortedLoad_succ, batchSortedLoad_zero, batchSortedUpdate_def, sortDesc_apply]
  let raw := batchRawUpdate (0 : Fin 2 → ℝ)
    (fun l : Fin 2 ↦ sampleBin (by decide : 0 < 2) (oneChoiceVec 2) (batchDraw 2 0 ω l).1)
    (fun l : Fin 2 ↦ (batchDraw 2 0 ω l).2) 2
  have hsum0 : (∑ j : Fin 2, raw j) = 0 := by
    dsimp only [raw]; rw [sum_batchRawUpdate_eq (by decide)]; simp
  have hgap : sortDesc raw ⟨0, by decide⟩ = gap raw := by
    rw [gap_eq_sortedNormalizedLoad_zero (by decide), sortedNormalizedLoad_of_sum_eq_zero hsum0]
  change sortDesc raw ⟨0, by decide⟩ = 0
  rw [hgap]
  refine le_antisymm (gap_le_of_forall_le le_rfl fun i ↦ ?_) (nonneg_gap (by decide) raw)
  rw [normalizedLoad_apply, totalWeight_def, hsum0, zero_div, sub_zero]
  dsimp only [raw]; rw [batchRawUpdate_apply]
  rw [Finset.filter_true_of_mem fun j _ ↦ j.isLt, Pi.zero_apply, zero_add,
    Fin.sum_univ_two, hw 0, hw 1]
  let b0 := sampleBin (by decide : 0 < 2) (oneChoiceVec 2) (batchDraw 2 0 ω 0).1
  let b1 := sampleBin (by decide : 0 < 2) (oneChoiceVec 2) (batchDraw 2 0 ω 1).1
  change (if b0 = i then (1 : ℝ) else 0) - 1 / (2 : ℝ) +
    ((if b1 = i then (1 : ℝ) else 0) - 1 / (2 : ℝ)) ≤ 0
  by_cases hb0 : b0 = 0 <;> by_cases hb1 : b1 = 0
  · exact False.elim (hdiff (hb0.trans hb1.symm))
  · rw [hb0, show b1 = 1 from Fin.ext (by omega)]
    by_cases hi0 : i = 0
    · rw [hi0]; norm_num
    · rw [show i = 1 from Fin.ext (by omega)]; norm_num
  · rw [show b0 = 1 from Fin.ext (by omega), hb1]
    by_cases hi0 : i = 0
    · rw [hi0]; norm_num
    · rw [show i = 1 from Fin.ext (by omega)]; norm_num
  · exact False.elim
      (hdiff ((Fin.ext (by omega) : b0 = 1).trans (Fin.ext (by omega) : b1 = 1).symm))

/-- Small-`n` discrepancy counterexample for Observation 5.1 (`\label{obs:simple_lower}`):
at `n = 2`, `b = 2` (satisfying `b ≥ n * log n` since `log 2 < 1`), for `One-Choice` under unit
weights `Measure.dirac 1`, the event `Gap(2) ≥ (1 / 10) * √((2 / 2) * log 2)` has probability
`1 / 2 < 3 / 4 = 1 - 2 ^ (-2)`. -/
theorem obs_simple_lower_counterexample_n_eq_two :
    (2 : ℝ) * Real.log (2 : ℝ) ≤ (2 : ℝ) ∧
      (allocMeasure (Measure.dirac (1 : ℝ))).real
        {ω : AllocTraj |
          (1 / 10 : ℝ) * Real.sqrt (((2 : ℝ) / (2 : ℝ)) * Real.log (2 : ℝ)) ≤
            stepGap (by decide) 2 (tieBrokenPolicy (by decide) 2 (oneChoiceVec 2)) 2 ω} <
        1 - (2 : ℝ) ^ (-2 : ℝ) := by
  refine ⟨by linarith [Real.log_two_lt_d9], ?_⟩
  let S : Set AllocTraj := {ω : AllocTraj |
    (1 / 10 : ℝ) * Real.sqrt (((2 : ℝ) / (2 : ℝ)) * Real.log (2 : ℝ)) ≤
      stepGap (by decide) 2 (tieBrokenPolicy (by decide) 2 (oneChoiceVec 2)) 2 ω}
  let D : Set AllocTraj := {ω : AllocTraj |
    sampleBin (by decide : 0 < 2) (oneChoiceVec 2) (batchDraw 2 0 ω 0).1 ≠
      sampleBin (by decide : 0 < 2) (oneChoiceVec 2) (batchDraw 2 0 ω 1).1}
  have hD_meas : MeasurableSet D := by
    have hb0 : Measurable (fun ω : AllocTraj ↦
        sampleBin (by decide : 0 < 2) (oneChoiceVec 2) (batchDraw 2 0 ω 0).1) :=
      (measurable_sampleBin (by decide) _).comp
        (measurable_fst.comp ((measurable_pi_apply 0).comp (measurable_batchDraw 2 0)))
    have hb1 : Measurable (fun ω : AllocTraj ↦
        sampleBin (by decide : 0 < 2) (oneChoiceVec 2) (batchDraw 2 0 ω 1).1) :=
      (measurable_sampleBin (by decide) _).comp
        (measurable_fst.comp ((measurable_pi_apply 1).comp (measurable_batchDraw 2 0)))
    exact (measurableSet_eq_fun hb0 hb1).compl
  have hdisj_ae : S ≤ᵐ[allocMeasure (Measure.dirac (1 : ℝ))] Dᶜ := by
    filter_upwards [ae_batchDraw_weight_eq_one 2 0] with ω hw hS hD
    have hgap0 := stepGap_tieBrokenPolicy_two_zero_of_distinct ω hw hD
    have hlog : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpos :
        0 < (1 / 10 : ℝ) * Real.sqrt (((2 : ℝ) / (2 : ℝ)) * Real.log (2 : ℝ)) := by positivity
    change (1 / 10 : ℝ) * Real.sqrt (((2 : ℝ) / (2 : ℝ)) * Real.log (2 : ℝ)) ≤
      stepGap (by decide) 2 (tieBrokenPolicy (by decide) 2 (oneChoiceVec 2)) 2 ω at hS
    linarith
  have hS_le : (allocMeasure (Measure.dirac (1 : ℝ))).real S ≤
      1 - (allocMeasure (Measure.dirac (1 : ℝ))).real D := by
    have h1 := measureReal_mono_ae hdisj_ae
    rwa [probReal_compl_eq_one_sub hD_meas] at h1
  have hD_eq : (allocMeasure (Measure.dirac (1 : ℝ))).real D = 1 / 2 := by
    let f : (Fin 2 → BatchStepSpace) → (Fin 2 → Fin 2) :=
      fun z l ↦ sampleBin (by decide : 0 < 2) (oneChoiceVec 2) (z l).1
    have hmp := (measurePreserving_sampleBin_batchMeasure (by decide : 0 < 2) 2
      (Measure.dirac (1 : ℝ)) (oneChoiceVec 2)).comp
      ((hasLaw_batchDraw 2 0 (Measure.dirac (1 : ℝ))).measurePreserving (measurable_batchDraw 2 0))
    let E_fin : Finset (Fin 2 → Fin 2) := Finset.univ.filter (fun x : Fin 2 → Fin 2 ↦ x 0 ≠ x 1)
    have hpre : D = (f ∘ batchDraw 2 0) ⁻¹' (E_fin : Set (Fin 2 → Fin 2)) := by
      ext ω; simp [D, f, E_fin]
    have hprob_nu : IsProbabilityMeasure
        ((TauCeti.Probability.uniformMeasure 0 1).map
          (sampleBin (by decide : 0 < 2) (oneChoiceVec 2))) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_sampleBin (by decide : 0 < 2) (oneChoiceVec 2)).aemeasurable).mpr inferInstance
    rw [hpre, hmp.measureReal_preimage (MeasurableSet.of_discrete.nullMeasurableSet),
      measureReal_pi_sampleBin_eq_sum (by decide : 0 < 2) 2 (isProbVec_oneChoiceVec (by decide))]
    have hcard : E_fin.card = 2 := by decide
    have hterm : ∀ x ∈ E_fin, ∏ l : Fin 2, oneChoiceVec 2 (x l) = (1 / 4 : ℝ) := fun x _ ↦ by
      rw [Fin.prod_univ_two, oneChoiceVec_apply, oneChoiceVec_apply]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  have hpow : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    norm_num
  rw [hD_eq] at hS_le
  rw [hpow]
  dsimp only [S] at hS_le
  linarith only [hS_le]

/-- **Observation 5.1 (`\label{obs:simple_lower}`, lines 1150–1158)**:
for unit-weight balls and any batch size `b ≥ n * log n`, any process that uses a fixed
probability allocation vector with random tie-breaking satisfies
`P[Gap(b) ≥ (1 / 10) * √((b / n) * log n)] ≥ 1 - n ^ (-2)` for all sufficiently large
`n ≥ N₀ + 1`. -/
theorem obs_simple_lower :
    ∃ N₀ : ℕ, ∀ {n b : ℕ} (hn : N₀ + 1 ≤ n),
      (n : ℝ) * Real.log (n : ℝ) ≤ (b : ℝ) →
      ∀ {p : Fin n → ℝ}, IsProbVec p →
      1 - (n : ℝ) ^ (-2 : ℝ) ≤
        (allocMeasure (Measure.dirac (1 : ℝ))).real
          {ω : AllocTraj |
            (1 / 10 : ℝ) * Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) ≤
              stepGap (by omega) b (tieBrokenPolicy (by omega) b p) b ω} := by
  have hev_pow_tail : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
        (3 * (22 / 100 - 11 / 100) / 40) * Real.sqrt (Real.log (n : ℝ)) := by
    have ht1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have ht2 : Tendsto (fun x : ℝ ↦ (3 * (22 / 100 - 11 / 100) / 40) * Real.sqrt (Real.log x))
        atTop atTop :=
      (tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop (by norm_num)
    exact tendsto_natCast_atTop_atTop.eventually
      (((ht1.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))).and
        (ht2.eventually_ge_atTop 1)).mono fun _ hx ↦ hx.1.trans hx.2)
  have hev_log : ∀ᶠ n : ℕ in atTop, (400 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 400
  have hev_exp_dom : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(2 / 5 : ℝ)) * ((n : ℝ) / 2000) ≥ 3 * Real.log (n : ℝ) := by
    have ho : (fun x : ℝ ↦ 3 * Real.log x) =o[atTop] fun x ↦ x ^ (3 / 5 : ℝ) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).const_mul_left 3
    have hev_x : ∀ᶠ x : ℝ in atTop,
        1 ≤ x ∧ ‖3 * Real.log x‖ ≤ (1 / 2000 : ℝ) * ‖x ^ (3 / 5 : ℝ)‖ :=
      (eventually_ge_atTop (1 : ℝ)).and (ho.bound (by norm_num : (0 : ℝ) < 1 / 2000))
    refine (tendsto_natCast_atTop_atTop.eventually hev_x).mono fun n ⟨hn1, hbound⟩ ↦ ?_
    have hn_pos : 0 < (n : ℝ) := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hn1)),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hbound
    have hsplit : (n : ℝ) ^ (-(2 / 5 : ℝ)) * ((n : ℝ) / 2000) =
        (1 / 2000 : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) := by
      calc
        (n : ℝ) ^ (-(2 / 5 : ℝ)) * ((n : ℝ) / 2000)
          = (1 / 2000 : ℝ) * ((n : ℝ) ^ (-(2 / 5 : ℝ)) * (n : ℝ) ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
        _ = (1 / 2000 : ℝ) * (n : ℝ) ^ (-(2 / 5 : ℝ) + 1) := by rw [← Real.rpow_add hn_pos]
        _ = (1 / 2000 : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) := by norm_num
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_pow_tail.and (hev_log.and hev_exp_dom))
  refine ⟨max N₀ 2000, fun {n b} hn hb p hp ↦ ?_⟩
  have hn_pos_nat : 0 < n := by omega
  obtain ⟨hpow_q, hlog_ge, hexp_dom⟩ := hN₀ n ((le_max_left N₀ 2000).trans (by omega))
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hn_ge2000 : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₀ 2000).trans (by omega)
  have hb_pos : 0 < b := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hb : (0 : ℝ) < (b : ℝ))
  let K : ℕ := n / 1000
  have hK_ge : (n : ℝ) / 2000 ≤ (K : ℝ) := by
    have hcast : (n : ℝ) ≤ 2000 * (K : ℝ) := by exact_mod_cast (by omega : n ≤ 2000 * K)
    linarith
  have hKn_le : K ≤ n := Nat.div_le_self n 1000
  let binsList : List (Fin n) :=
    List.ofFn (fun r : Fin K ↦ ⟨r.val, lt_of_lt_of_le r.isLt hKn_le⟩)
  have hnodup : binsList.Nodup := by
    rw [List.nodup_ofFn]; exact fun _ _ hxy ↦ Fin.ext (by simpa using congrArg Fin.val hxy)
  have hlen : binsList.length = K := List.length_ofFn
  let L : ℝ := Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ))
  let T : Fin n → ℝ := fun _ ↦ (b : ℝ) / (n : ℝ) + (1 / 10 : ℝ) * L
  have hL_le_bn : L ≤ (b : ℝ) / (n : ℝ) := by
    have hbn0 : 0 ≤ (b : ℝ) / (n : ℝ) := by positivity
    have hlog_bn : Real.log (n : ℝ) ≤ (b : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
    calc
      L = Real.sqrt (((b : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) := rfl
      _ ≤ Real.sqrt (((b : ℝ) / (n : ℝ)) * ((b : ℝ) / (n : ℝ))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_bn hbn0)
      _ = (b : ℝ) / (n : ℝ) := Real.sqrt_mul_self hbn0
  have h_alpha_le1 : (n : ℝ) ^ (-(2 / 5 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hthin := batchMeasure_real_forall_lt_le hn_pos_nat b (Measure.dirac (1 : ℝ))
    (isProbVec_oneChoiceVec hn_pos_nat) binsList hnodup T
    (Real.rpow_nonneg hn_pos.le _) h_alpha_le1
    (fun prev j rest hsplit m' q _ _ hprop hm hq0 hq1 ↦ ?_)
  · let E_draw : Set (Fin b → BatchStepSpace) := {z : Fin b → BatchStepSpace |
      ∀ j ∈ binsList,
        ((Finset.univ.filter (fun l : Fin b ↦
          sampleBin hn_pos_nat (oneChoiceVec n) (z l).1 = j)).card : ℝ) < T j}
    have hE_draw_meas : MeasurableSet E_draw := by
      have : E_draw = ⋂ j ∈ binsList.toFinset, {z : Fin b → BatchStepSpace |
          ((Finset.univ.filter (fun l : Fin b ↦
            sampleBin hn_pos_nat (oneChoiceVec n) (z l).1 = j)).card : ℝ) < T j} := by
        ext z; simp [E_draw]
      rw [this]
      refine Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt ?_ measurable_const
      have h_eq : (fun z : Fin b → BatchStepSpace ↦
          ((Finset.univ.filter (fun l : Fin b ↦
            sampleBin hn_pos_nat (oneChoiceVec n) (z l).1 = j)).card : ℝ)) =
          fun z ↦ ∑ l : Fin b,
            if sampleBin hn_pos_nat (oneChoiceVec n) (z l).1 = j then (1 : ℝ) else 0 := by
        ext z
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [h_eq]
      refine Finset.measurable_sum _ fun l _ ↦ Measurable.ite ?_ measurable_const measurable_const
      exact ((measurable_sampleBin hn_pos_nat _).comp
        (measurable_fst.comp (measurable_pi_apply l))) (measurableSet_singleton j)
    let S_good : Set AllocTraj := {ω : AllocTraj |
      (1 / 10 : ℝ) * L ≤ stepGap hn_pos_nat b (tieBrokenPolicy hn_pos_nat b p) b ω}
    have hS_meas : MeasurableSet S_good := measurableSet_le measurable_const
      ((measurable_stepGap hn_pos_nat b
        (isAdaptiveBatchPolicy_tieBrokenPolicy hn_pos_nat b hp).1 b).mono
        (allocFiltration.le b) le_rfl)
    have hbad_sub : (S_goodᶜ : Set AllocTraj) ≤ᵐ[allocMeasure (Measure.dirac (1 : ℝ))]
        (batchDraw b 0 ⁻¹' E_draw) := by
      filter_upwards [ae_batchDraw_weight_eq_one b 0] with ω hw hnotS
      by_contra hnotE
      simp only [Set.mem_preimage, E_draw, Set.mem_ofPred_eq, not_forall, not_lt] at hnotE
      rcases hnotE with ⟨j, _, hjT⟩
      have hge := stepGap_batchSortedLoad_dirac_one_ge_of_count hn_pos_nat hb_pos hp ω hw j hjT
      exact hnotS (by dsimp only [S_good, Set.mem_ofPred_eq]; dsimp only [T] at hge; linarith)
    have hcompl_le : (allocMeasure (Measure.dirac (1 : ℝ))).real S_goodᶜ ≤ (n : ℝ) ^ (-2 : ℝ) := by
      have h1 := measureReal_mono_ae hbad_sub
      have hpre_eq : (allocMeasure (Measure.dirac (1 : ℝ))).real (batchDraw b 0 ⁻¹' E_draw) =
          (batchMeasure b (Measure.dirac (1 : ℝ))).real E_draw :=
        ((hasLaw_batchDraw b 0 (Measure.dirac (1 : ℝ))).measurePreserving
          (measurable_batchDraw b 0)).measureReal_preimage hE_draw_meas.nullMeasurableSet
      have hexp_le : (1 - (n : ℝ) ^ (-(2 / 5 : ℝ))) ^ K ≤ (n : ℝ) ^ (-2 : ℝ) := by
        have hpow_le := pow_le_pow_left₀ (by linarith [h_alpha_le1])
          (Real.one_sub_le_exp_neg ((n : ℝ) ^ (-(2 / 5 : ℝ)))) K
        rw [← Real.exp_nat_mul] at hpow_le
        have hexp_arg : (K : ℝ) * -((n : ℝ) ^ (-(2 / 5 : ℝ))) ≤ -2 * Real.log (n : ℝ) := by
          have : (n : ℝ) ^ (-(2 / 5 : ℝ)) * (K : ℝ) ≥ 3 * Real.log (n : ℝ) := by
            nlinarith [hexp_dom, hK_ge]
          linarith
        have h2 : Real.exp (-2 * Real.log (n : ℝ)) = (n : ℝ) ^ (-2 : ℝ) := by
          rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
        exact hpow_le.trans ((Real.exp_le_exp.mpr hexp_arg).trans_eq h2)
      rw [← hlen] at hexp_le
      exact h1.trans (hpre_eq.symm ▸ (hthin.trans hexp_le))
    rw [probReal_compl_eq_one_sub hS_meas] at hcompl_le
    convert (by linarith only [hcompl_le] :
      1 - (n : ℝ) ^ (-2 : ℝ) ≤ (allocMeasure (Measure.dirac (1 : ℝ))).real S_good)
  · have hprev_len : prev.length < K := by
      have : binsList.length = prev.length + 1 + rest.length := by
        rw [hsplit, List.length_append, List.length_cons]; omega
      rw [hlen] at this; omega
    have hprev_card : (prev.toFinset.card : ℝ) ≤ (n : ℝ) / 1000 := by
      have h2 : (prev.toFinset.card : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (List.toFinset_card_le prev).trans hprev_len.le
      have h3 : (K : ℝ) ≤ (n : ℝ) / 1000 := by
        have hcast : (1000 : ℝ) * (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 1000
        linarith
      exact h2.trans h3
    have hj_not_prev : j ∉ prev := by
      have hnd := hnodup; rw [hsplit, List.nodup_append] at hnd
      exact fun hmem ↦ hnd.2.2 j hmem j (by simp) rfl
    have hPprev_eq :
        ∑ r ∈ prev.toFinset, oneChoiceVec n r = (prev.toFinset.card : ℝ) * (1 / (n : ℝ)) := by
      simp only [oneChoiceVec_apply, Finset.sum_const, nsmul_eq_mul]
    have hPprev_le : ∑ r ∈ prev.toFinset, oneChoiceVec n r ≤ 1 / 1000 := by
      rw [hPprev_eq]
      calc (prev.toFinset.card : ℝ) * (1 / (n : ℝ))
          ≤ ((n : ℝ) / 1000) * (1 / (n : ℝ)) := by gcongr
        _ = 1 / 1000 := by field_simp [hn_pos.ne']
    have h1_P_ge : 999 / 1000 ≤ 1 - ∑ r ∈ prev.toFinset, oneChoiceVec n r := by linarith
    have hqj_eq : q j * (1 - ∑ r ∈ prev.toFinset, oneChoiceVec n r) = 1 / (n : ℝ) := by
      simpa only [oneChoiceVec_apply] using hprop j hj_not_prev
    have h1_P_le : 1 - ∑ r ∈ prev.toFinset, oneChoiceVec n r ≤ 1 :=
      sub_le_self 1 (Finset.sum_nonneg fun r _ ↦ (isProbVec_oneChoiceVec hn_pos_nat).nonneg r)
    have hqj_lo : 1 / (n : ℝ) ≤ q j := by nlinarith only [hqj_eq, h1_P_le, hq0]
    have hqj_hi : q j ≤ 1 / 2 := by
      have h2 : q j * (999 / 1000) ≤ 1 / (n : ℝ) := by nlinarith only [hqj_eq, h1_P_ge, hq0]
      linarith only [h2, one_div_le_one_div_of_le (by norm_num) hn_ge2000]
    have hm'_exact : (b : ℝ) * (1 - ∑ r ∈ prev.toFinset, oneChoiceVec n r) -
        ((prev.toFinset.card : ℝ) * (1 / 10 : ℝ)) * L ≤ (m' : ℝ) := by
      have hsumT : ∑ r ∈ prev.toFinset, T r =
          (prev.toFinset.card : ℝ) * ((b : ℝ) / (n : ℝ)) +
            ((prev.toFinset.card : ℝ) * (1 / 10 : ℝ)) * L := by
        simp only [T, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hPprev_eq]
      rw [hsumT] at hm
      have hid : (b : ℝ) * (1 - (prev.toFinset.card : ℝ) * (1 / (n : ℝ))) -
          ((prev.toFinset.card : ℝ) * (1 / 10 : ℝ)) * L =
          (b : ℝ) - ((prev.toFinset.card : ℝ) * ((b : ℝ) / (n : ℝ)) +
            ((prev.toFinset.card : ℝ) * (1 / 10 : ℝ)) * L) := by ring
      linarith only [hm, hid]
    have hm'_ge : (1 - (11 / 10000 : ℝ)) * (b : ℝ) ≤ (m' : ℝ) := by
      have hsumT_le : ∑ r ∈ prev.toFinset, T r ≤ (11 / 10000 : ℝ) * (b : ℝ) := by
        simp only [T, Finset.sum_const, nsmul_eq_mul]
        calc
          (prev.toFinset.card : ℝ) * ((b : ℝ) / (n : ℝ) + (1 / 10 : ℝ) * L)
            ≤ ((n : ℝ) / 1000) * ((11 / 10 : ℝ) * ((b : ℝ) / (n : ℝ))) := by
              gcongr; linarith only [show 0 ≤ (b : ℝ) / (n : ℝ) by positivity, hL_le_bn]
          _ = (11 / 10000 : ℝ) * (b : ℝ) := by field_simp [hn_pos.ne']; ring
      linarith only [hm, hsumT_le]
    have hμ_ge : (99 / 100 : ℝ) * ((b : ℝ) / (n : ℝ)) ≤ (m' : ℝ) * q j := by
      have h1 := mul_le_mul hm'_ge hqj_lo (by positivity) (by positivity)
      have hbn0 : 0 ≤ (b : ℝ) / (n : ℝ) := by positivity
      nlinarith only [h1, hbn0, show (1 - (11 / 10000 : ℝ)) * (b : ℝ) * (1 / (n : ℝ)) =
        (9989 / 10000 : ℝ) * ((b : ℝ) / (n : ℝ)) by ring]
    set μ : ℝ := (m' : ℝ) * q j
    have hbn : Real.log (n : ℝ) ≤ (b : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
    have hμ_ge4 : 4 ≤ μ := by linarith only [hμ_ge, hbn, hlog_ge]
    have hμ_pos : 0 < μ := by linarith
    have hL'_ge : (99 / 100 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt μ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (99 / 100 : ℝ) * Real.sqrt (Real.log (n : ℝ)))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith only [hμ_ge, hbn, hlog_ge, show (99 / 100 : ℝ) ^ 2 ≤ 99 / 100 by norm_num]
    have hL'_ge4 : 4 ≤ (11 / 100 : ℝ) * Real.sqrt (μ * Real.log (n : ℝ)) := by
      have h1 : (11 / 100 : ℝ) * ((99 / 100 : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.sqrt (Real.log (n : ℝ))) ≤ (11 / 100 : ℝ) * Real.sqrt (μ * Real.log (n : ℝ)) := by
        rw [Real.sqrt_mul hμ_pos.le]; gcongr
      rw [mul_assoc, Real.mul_self_sqrt (by linarith)] at h1
      linarith only [h1, hlog_ge]
    have h4K_le_μ : 4 * (22 / 100 : ℝ) * Real.sqrt (μ * Real.log (n : ℝ)) ≤ μ := by
      rw [Real.sqrt_mul hμ_pos.le]
      have h1 : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt μ / (99 / 100 : ℝ) :=
        (le_div_iff₀ (by norm_num)).mpr (by linarith [hL'_ge])
      have h2 : Real.sqrt μ * Real.sqrt (Real.log (n : ℝ)) ≤ μ / (99 / 100 : ℝ) :=
        (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans_eq
          (by rw [← mul_div_assoc, Real.mul_self_sqrt hμ_pos.le])
      linarith only [h2, hμ_pos]
    have hexp_bnd : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤
        Real.exp (-4 * (22 / 100 : ℝ) ^ 2 * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      nlinarith only [show 4 * (22 / 100 : ℝ) ^ 2 ≤ 1 / 5 by norm_num, hlog_ge]
    have htail := binomial_tail_lower_scaled (p := ⟨q j, hq0, hq1⟩) hqj_hi hμ_ge4
      (by norm_num : (0 : ℝ) < 11 / 100) (by norm_num : 2 * (11 / 100 : ℝ) ≤ 22 / 100)
      hL'_ge4 h4K_le_μ hexp_bnd hpow_q hn_pos
    rw [show (n : ℝ) ^ (-2 * (1 / 5 : ℝ)) = (n : ℝ) ^ (-(2 / 5 : ℝ)) by congr 1; norm_num] at htail
    refine htail.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    intro k (hk : μ + (11 / 100 : ℝ) * Real.sqrt (μ * Real.log (n : ℝ)) ≤ (k : ℝ))
    change T j ≤ (k : ℝ)
    have hden_pos : 0 < 1 - ∑ r ∈ prev.toFinset, oneChoiceVec n r := by linarith
    have hqj_val : q j = (1 / (n : ℝ)) / (1 - ∑ r ∈ prev.toFinset, oneChoiceVec n r) :=
      (eq_div_iff hden_pos.ne').mpr hqj_eq
    have hμ_exact : (b : ℝ) / (n : ℝ) - (1 / 500 : ℝ) * L ≤ μ := by
      have h1 : (b : ℝ) / (n : ℝ) -
          ((prev.toFinset.card : ℝ) * (1 / 10 : ℝ) /
            ((n : ℝ) * (1 - ∑ r ∈ prev.toFinset, oneChoiceVec n r))) * L ≤ μ := by
        dsimp only [μ]; rw [hqj_val]
        calc
          _ = ((b : ℝ) * (1 - ∑ r ∈ prev.toFinset, oneChoiceVec n r) -
                ((prev.toFinset.card : ℝ) * (1 / 10 : ℝ)) * L) *
                ((1 / (n : ℝ)) / (1 - ∑ r ∈ prev.toFinset, oneChoiceVec n r)) := by
              field_simp [hn_pos.ne', hden_pos.ne']
          _ ≤ (m' : ℝ) * ((1 / (n : ℝ)) / (1 - ∑ r ∈ prev.toFinset, oneChoiceVec n r)) :=
              mul_le_mul_of_nonneg_right hm'_exact (by positivity)
      have h2 : (prev.toFinset.card : ℝ) * (1 / 10 : ℝ) /
          ((n : ℝ) * (1 - ∑ r ∈ prev.toFinset, oneChoiceVec n r)) ≤ 1 / 500 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [show (prev.toFinset.card : ℝ) * (1 / 10 : ℝ) ≤ (n : ℝ) / 10000 by linarith,
          h1_P_ge, hn_pos]
      nlinarith only [h1, h2, show 0 ≤ L from Real.sqrt_nonneg _]
    have hL'_bn : (99 / 100 : ℝ) * L ≤ Real.sqrt (μ * Real.log (n : ℝ)) := by
      dsimp only [L]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (99 / 100 : ℝ)), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have h2 : ((99 / 100 : ℝ) ^ 2) * ((b : ℝ) / (n : ℝ)) ≤ μ := by
        nlinarith only [show (99 / 100 : ℝ) ^ 2 ≤ 99 / 100 by norm_num,
          show 0 ≤ (b : ℝ) / (n : ℝ) by positivity, hμ_ge]
      nlinarith only [h2, show 0 ≤ Real.log (n : ℝ) by linarith]
    have hT_le : T j ≤ μ + (11 / 100 : ℝ) * Real.sqrt (μ * Real.log (n : ℝ)) := by
      dsimp only [T]; linarith only [hμ_exact, hL'_bn, show 0 ≤ L from Real.sqrt_nonneg _]
    exact hT_le.trans hk

end Papers.arxiv_2302_04399
