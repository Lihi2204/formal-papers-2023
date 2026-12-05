module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Beame and Sajin Koroth, "On
   Disperser／Lifting Properties of the Index and Inner－Product Functions", lipics-itcs-2023-14,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.14. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_14.BinomialMedian
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Computability.Communication.Lifting.Gadget
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Insufficiency of Low Deficiency and High Min-Entropy Rate

This module formalizes Definitions 2.1--2.2, Fact 2.3, Observation 3.1, Lemma 3.2, Theorem 1.2,
Conjecture 1.1, Corollary 1.3, and Theorem 1.4 from `lipics-itcs-2023-14`.

## Main definitions

* `deficiency`, `subsetDeficiency`: entropy deficiency `D_∞(X) = log₂ |U| - H_∞(X)` (Def. 2.1).
* `blockMarginal`, `HasMinEntropyRate`: block min-entropy rate on `U^N` (Def. 2.2).
* `countAllOneBlocks`, `countAllZeroBlocks`: counts of constant blocks in `({0,1}^m)^N`.
* `ipN`: `N` independent copies of the `b`-bit inner-product gadget `IP_b`.
* `Conjecture1_1`: the LMMPZ disperser conjecture for `IND_m^N`.

## Main results

* `two_rpow_neg_subsetDeficiency`: `2^(-D_∞(S)) = |S| / |U|`.
* `hasMinEntropyRate_iff_minEntropy`: equivalence between probability and min-entropy forms.
* `fact_2_3`: conditioning lowers min-entropy by at most `log₂(1 / Pr[E])`.
* `observation_3_1`: the count of all-1 blocks in a uniform string follows `Bin(N, 1 / 2^m)`.
* `lemma_3_2`: for `2^m ≤ N / K`, at least `1 / 2` of strings have `> K - 1` all-1 blocks.
* `theorem_1_2`: counterexample set `Y ⊆ ({0,1}^m)^N` for `IND_m^N` avoiding the all-0 string.
* `corollary_1_3_disproof`, `corollary_1_3_omega_bound`: disproof of Conjecture 1.1 and the
  `Ω(N^α)` lower bound when `m ≤ (1 - α) log₂ N`.
* `theorem_1_4`: analogous counterexample set `Y ⊂ ({0,1}^b)^N` for `IP_b^N` avoiding all-1.
-/

open Finset MeasureTheory
open scoped ProbabilityTheory

namespace Papers.lipics_itcs_2023_14

public section

/-! ### Entropy deficiency, min-entropy rate, and conditioning (Section 2) -/

/-- **Definition 2.1**: Entropy deficiency `D_∞(X) = log₂ |U| - H_∞(X)` of a distribution `X`
on a finite universe `U`. -/
noncomputable def deficiency {U : Type*} [Fintype U] (X : PMF U) : ℝ :=
  Real.logb 2 (Fintype.card U) - Cslib.Probability.PMF.minEntropy X

/-- **Definition 2.1**: Entropy deficiency of a nonempty subset `S ⊆ U`, defined as the deficiency
of the uniform distribution on `S`. -/
noncomputable def subsetDeficiency {U : Type*} [Fintype U] (S : Finset U) (hS : S.Nonempty) : ℝ :=
  deficiency (Cslib.Probability.PMF.uniformOfFinset S hS)

/-- The uniform distribution on the whole universe has zero deficiency. -/
theorem deficiency_uniformOfFintype {U : Type*} [Fintype U] [Nonempty U] :
    deficiency (Cslib.Probability.PMF.uniformOfFintype U) = 0 := by
  simp [deficiency]

/-- **Definition 2.1 identity**: for any nonempty subset `S ⊆ U`,
`2^(-D_∞(S)) = |S| / |U|`. -/
theorem two_rpow_neg_subsetDeficiency {U : Type*} [Fintype U] (S : Finset U) (hS : S.Nonempty) :
    (2 : ℝ) ^ (-(subsetDeficiency S hS)) = (S.card : ℝ) / (Fintype.card U : ℝ) := by
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have hUpos : (0 : ℝ) < Fintype.card U := by
    have : 0 < Fintype.card U := lt_of_lt_of_le hS.card_pos (Finset.card_le_univ S)
    exact_mod_cast this
  rw [subsetDeficiency, deficiency, Cslib.Probability.PMF.minEntropy_uniformOfFinset S hS,
    neg_sub, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    Real.rpow_logb (by norm_num) (by norm_num) hSpos,
    Real.rpow_logb (by norm_num) (by norm_num) hUpos]

/-- Projection of a distribution on `Fin N → U` onto the coordinates `J ⊆ Fin N`. -/
noncomputable def blockMarginal {U : Type*} {N : ℕ} (X : PMF (Fin N → U))
    (J : Finset (Fin N)) : PMF (J → U) :=
  X.map fun x (i : J) => x i.1

/-- **Definition 2.2**: A distribution `X` on `U^N` has min-entropy rate at least `τ` when every
projection onto `J ⊆ [N]` assigns probability at most `|U|^(-τ |J|)` to every `α ∈ U^J`. -/
def HasMinEntropyRate {U : Type*} [Fintype U] {N : ℕ} (X : PMF (Fin N → U)) (τ : ℝ) : Prop :=
  ∀ (J : Finset (Fin N)) (α : J → U),
    ((blockMarginal X J) α).toReal ≤ (Fintype.card U : ℝ) ^ (-(τ * (J.card : ℝ)))

/-- **Definition 2.2 equivalence**: for `|U| > 1`, `HasMinEntropyRate X τ` is equivalent to
`H_∞(X_J) ≥ τ |J| log₂ |U|` for all `J ⊆ [N]`. -/
theorem hasMinEntropyRate_iff_minEntropy {U : Type*} [Fintype U] (hU : 1 < Fintype.card U)
    {N : ℕ} (X : PMF (Fin N → U)) (τ : ℝ) :
    HasMinEntropyRate X τ ↔
      ∀ J : Finset (Fin N),
        τ * (J.card : ℝ) * Real.logb 2 (Fintype.card U) ≤
          Cslib.Probability.PMF.minEntropy (blockMarginal X J) := by
  have hUpos : (0 : ℝ) < Fintype.card U := by exact_mod_cast (lt_trans Nat.zero_lt_one hU)
  have hpow (J : Finset (Fin N)) :
      (2 : ℝ) ^ (-(τ * (J.card : ℝ) * Real.logb 2 (Fintype.card U))) =
        (Fintype.card U : ℝ) ^ (-(τ * (J.card : ℝ))) := by
    rw [show -(τ * (J.card : ℝ) * Real.logb 2 (Fintype.card U)) =
        Real.logb 2 (Fintype.card U) * (-(τ * (J.card : ℝ))) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hUpos]
  constructor
  · intro h J
    rw [Cslib.Probability.PMF.le_minEntropy_iff, hpow J]
    exact h J
  · intro h J α
    rw [← hpow J]
    exact (Cslib.Probability.PMF.le_minEntropy_iff _).1 (h J) α

/-- **Fact 2.3**: Conditioning a random variable `X` on an event `E` with positive probability
reduces its min-entropy by at most `log₂(1 / Pr[E])`. -/
theorem fact_2_3 {α : Type*} (X : PMF α) (E : Set α) (hE : ∃ a ∈ E, a ∈ X.support) :
    Cslib.Probability.PMF.minEntropy X -
        Real.logb 2 (1 / (X.toOuterMeasure E).toReal) ≤
      Cslib.Probability.PMF.minEntropy (X.filter E hE) := by
  classical
  have hEpos : 0 < (X.toOuterMeasure E).toReal :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff X E).2 hE
  rw [Cslib.Probability.PMF.le_minEntropy_iff]
  intro a
  rw [Cslib.Probability.PMF.filter_apply_toReal X E hE a]
  split_ifs with ha
  · have hbound : (X a).toReal ≤ (2 : ℝ) ^ (-Cslib.Probability.PMF.minEntropy X) :=
      Cslib.Probability.PMF.toReal_apply_le_rpow_neg_minEntropy X a
    have hlog : (2 : ℝ) ^ Real.logb 2 (1 / (X.toOuterMeasure E).toReal) =
        1 / (X.toOuterMeasure E).toReal :=
      Real.rpow_logb (by norm_num) (by norm_num) (div_pos one_pos hEpos)
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), hlog,
      one_div, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hbound hEpos.le
  · positivity

/-! ### Block counting and Observation 3.1 / Lemma 3.2 -/

/-- Number of blocks equal to a fixed target bitstring `t : BitString m` in `y`. -/
def countTargetBlocks {N m : ℕ} (t : Cslib.BitString m) (y : Fin N → Cslib.BitString m) : ℕ :=
  (Finset.univ.filter fun i : Fin N => y i = t).card

/-- Number of all-1 blocks in `y : Fin N → BitString m`. -/
def countAllOneBlocks {N m : ℕ} (y : Fin N → Cslib.BitString m) : ℕ :=
  countTargetBlocks (fun _ => true) y

/-- Number of all-0 blocks in `y : Fin N → BitString b`. -/
def countAllZeroBlocks {N b : ℕ} (y : Fin N → Cslib.BitString b) : ℕ :=
  countTargetBlocks (fun _ => false) y

/-- `N` copies of the `b`-bit inner-product gadget `IP_b(x_i, y_i) = x_i · y_i mod 2`. -/
def ipN {N b : ℕ} (x y : Fin N → Cslib.BitString b) : Fin N → Bool :=
  fun i => x i ⬝ᵥ y i

private theorem card_filter_eq_target_set {N m : ℕ} (t : Cslib.BitString m)
    (A : Finset (Fin N)) :
    (Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
        Finset.univ.filter (fun i : Fin N => y i = t) = A).card =
      (2 ^ m - 1) ^ (N - A.card) := by
  classical
  let nonT := {v : Cslib.BitString m // v ≠ t}
  let e : {y : Fin N → Cslib.BitString m //
        Finset.univ.filter (fun i : Fin N => y i = t) = A} ≃
      ((i : {i : Fin N // i ∉ A}) → nonT) :=
    { toFun := fun ⟨y, hy⟩ ⟨i, hi⟩ =>
        ⟨y i, fun heq => hi (by
          rw [← hy]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ i, heq⟩)⟩
      invFun := fun f =>
        ⟨fun i => if h : i ∈ A then t else (f ⟨i, h⟩).1, by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : i ∈ A
          · simp [h]
          · simp only [h, ↓reduceDIte, iff_false]
            exact (f ⟨i, h⟩).2⟩
      left_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        funext i
        by_cases h : i ∈ A
        · simp only [h, ↓reduceDIte]
          rw [← hy] at h
          exact (Finset.mem_filter.1 h).2.symm
        · simp [h]
      right_inv := fun f => by
        funext ⟨i, hi⟩
        apply Subtype.ext
        simp [hi] }
  have hcard_lhs : (Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
        Finset.univ.filter (fun i : Fin N => y i = t) = A).card =
      Fintype.card {y : Fin N → Cslib.BitString m //
        Finset.univ.filter (fun i : Fin N => y i = t) = A} := by
    rw [Fintype.card_subtype]
  have hcard_nonT : Fintype.card nonT = 2 ^ m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Cslib.BitString.card]
  have hcard_idx : Fintype.card {i : Fin N // i ∉ A} = N - A.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  rw [hcard_lhs, Fintype.card_congr e, Fintype.card_fun, hcard_nonT, hcard_idx]

private theorem card_filter_countTargetBlocks_eq {N m : ℕ} (t : Cslib.BitString m) (k : ℕ) :
    (Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
        countTargetBlocks t y = k).card =
      N.choose k * (2 ^ m - 1) ^ (N - k) := by
  classical
  let f : (Fin N → Cslib.BitString m) → Finset (Fin N) :=
    fun y => Finset.univ.filter (fun i : Fin N => y i = t)
  have hpart : (Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
        countTargetBlocks t y = k) =
      (Finset.univ.powersetCard k).biUnion fun A =>
        Finset.univ.filter fun y : Fin N → Cslib.BitString m => f y = A := by
    ext y
    constructor
    · intro h
      have hy : countTargetBlocks t y = k := (Finset.mem_filter.1 h).2
      exact Finset.mem_biUnion.2 ⟨f y, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hy⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    · intro h
      rcases Finset.mem_biUnion.1 h with ⟨A, hA, hyA⟩
      have hcard : A.card = k := (Finset.mem_powersetCard.1 hA).2
      have hfy : f y = A := (Finset.mem_filter.1 hyA).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [countTargetBlocks, ← hcard, ← hfy]⟩
  let P : Finset (Finset (Fin N)) := Finset.univ.powersetCard k
  have hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin N)))
      (fun A => Finset.univ.filter fun y : Fin N → Cslib.BitString m => f y = A) := by
    intro A _ B _ hAB
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hyA hyB
    exact hAB ((Finset.mem_filter.1 hyA).2.symm.trans (Finset.mem_filter.1 hyB).2)
  rw [hpart, Finset.card_biUnion hdisj]
  have hsum : ∑ A ∈ P,
      (Finset.univ.filter fun y : Fin N → Cslib.BitString m => f y = A).card =
      ∑ _A ∈ P, (2 ^ m - 1) ^ (N - k) := by
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [card_filter_eq_target_set t A, (Finset.mem_powersetCard.1 hA).2]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- The fraction of strings in `({0,1}^m)^N` with exactly `k` blocks equal to `t` equals the
binomial probability `Bin(N, 1 / 2^m)({k})`. -/
theorem card_countTargetBlocks_div_eq_binomial (N m k : ℕ) (t : Cslib.BitString m) :
    ((Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
        countTargetBlocks t y = k).card : ℝ) / ((2 : ℝ) ^ (m * N)) =
      (ProbabilityTheory.binomial N
        ⟨1 / (2 : ℝ) ^ m, by positivity,
          div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)⟩).real {k} := by
  rw [card_filter_countTargetBlocks_eq t k, ProbabilityTheory.binomial_real_singleton]
  dsimp only
  rcases le_or_gt k N with hkN | hNk
  · have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.one_le_two_pow
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hsub_cast : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h1sub : (1 : ℝ) - 1 / (2 : ℝ) ^ m = ((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m := by
      field_simp
    rw [Nat.cast_mul, Nat.cast_pow, hsub_cast, h1sub, div_pow, div_pow, one_pow]
    have hpow : (2 : ℝ) ^ (m * N) = ((2 : ℝ) ^ m) ^ k * ((2 : ℝ) ^ m) ^ (N - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkN, pow_mul]
    rw [hpow]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt hNk]
    simp

/-- **Observation 3.1**: For `y` chosen uniformly from `({0,1}^m)^N`, the number of all-1 blocks
in `y` has the binomial distribution `Bin(N, 1 / 2^m)`. -/
theorem observation_3_1 (N m k : ℕ) :
    (((Cslib.Probability.PMF.uniformOfFintype
        (Fin N → Cslib.BitString m)).map countAllOneBlocks) k).toReal =
      (ProbabilityTheory.binomial N
        ⟨1 / (2 : ℝ) ^ m, by positivity,
          div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)⟩).real {k} := by
  classical
  rw [← card_countTargetBlocks_div_eq_binomial N m k (fun _ => true)]
  have hcard_univ : Fintype.card (Fin N → Cslib.BitString m) = 2 ^ (m * N) := by
    rw [Fintype.card_fun, Cslib.BitString.card, Fintype.card_fin, ← pow_mul]
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top)]
  simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  trans (∑ _y ∈ Finset.univ.filter (fun y : Fin N → Cslib.BitString m =>
      countTargetBlocks (fun _ => true) y = k), ((2 : ℝ) ^ (m * N))⁻¹)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h1 h2 h2
    · simp [Cslib.Probability.PMF.uniformOfFintype_apply, hcard_univ]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  · rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Strictly more than `1 / 2` of strings in `({0,1}^m)^N` have at least `⌊N / 2^m⌋₊` blocks
equal to `t`. -/
theorem half_lt_card_countTargetBlocks_ge (N m : ℕ) (t : Cslib.BitString m) :
    (1 / 2 : ℝ) * ((2 : ℝ) ^ (m * N)) <
      ((Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
        ⌊(N : ℝ) / (2 : ℝ) ^ m⌋₊ ≤ countTargetBlocks t y).card : ℝ) := by
  classical
  let p : unitInterval := ⟨1 / (2 : ℝ) ^ m, by positivity,
    div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)⟩
  let k := ⌊(N : ℝ) * p⌋₊
  have hk_eq : k = ⌊(N : ℝ) / (2 : ℝ) ^ m⌋₊ := by
    simp [k, p, div_eq_mul_inv]
  have hbinom_gt : (1 / 2 : ℝ) < (ProbabilityTheory.binomial N p).real (Set.Ici k) :=
    one_half_lt_binomial_Ici_floor N p
  have hsum_eq : (ProbabilityTheory.binomial N p).real (Set.Ici k) =
      ((Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
        k ≤ countTargetBlocks t y).card : ℝ) / ((2 : ℝ) ^ (m * N)) := by
    have hsplit : (Set.Ici k : Set ℕ) =
        ((Finset.Icc k N : Finset ℕ) : Set ℕ) ∪ {r : ℕ | N < r} := by
      ext r
      simp only [Set.mem_Ici, Set.mem_union, Finset.mem_coe, Finset.mem_Icc, Set.mem_ofPred_eq]
      have hkN : k ≤ N := by
        rw [← Nat.cast_le (α := ℝ)]
        exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) p.2.1)).trans
          (mul_le_of_le_one_right (Nat.cast_nonneg N) p.2.2)
      omega
    have hnull : (ProbabilityTheory.binomial N p) {r : ℕ | N < r} = 0 := by
      have hlaw : ProbabilityTheory.HasLaw (id : ℕ → ℕ)
          (ProbabilityTheory.binomial N p) (ProbabilityTheory.binomial N p) :=
        ⟨aemeasurable_id, Measure.map_id⟩
      have hae : ∀ᵐ r ∂ProbabilityTheory.binomial N p, r ≤ N :=
        ProbabilityTheory.ae_le_of_hasLaw_binomial hlaw
      have hset : ({r : ℕ | N < r} : Set ℕ) = {r : ℕ | ¬ r ≤ N} := by ext r; simp [not_le]
      rw [hset]
      exact ae_iff.1 hae
    have hdisj : Disjoint ((Finset.Icc k N : Finset ℕ) : Set ℕ) {r : ℕ | N < r} :=
      Set.disjoint_left.2 fun r hr₁ hr₂ => by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁
        simp only [Set.mem_ofPred_eq] at hr₂
        omega
    have hreal_null : (ProbabilityTheory.binomial N p).real {r : ℕ | N < r} = 0 := by
      simp [measureReal_def, hnull]
    rw [hsplit, measureReal_union hdisj MeasurableSet.of_discrete, hreal_null, add_zero,
      ← sum_measureReal_singleton]
    have hterm : ∑ r ∈ Finset.Icc k N, (ProbabilityTheory.binomial N p).real {r} =
        (∑ r ∈ Finset.Icc k N, ((Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
          countTargetBlocks t y = r).card : ℝ)) / ((2 : ℝ) ^ (m * N)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => (card_countTargetBlocks_div_eq_binomial N m r t).symm
    rw [hterm]
    congr 1
    norm_cast
    have hbi : (Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
        k ≤ countTargetBlocks t y) =
        (Finset.Icc k N).biUnion fun r =>
          Finset.univ.filter fun y : Fin N → Cslib.BitString m => countTargetBlocks t y = r := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · intro h
        refine ⟨countTargetBlocks t y, ⟨h, ?_⟩, rfl⟩
        exact (Finset.card_filter_le _ _).trans (by simp)
      · rintro ⟨r, ⟨hkr, _⟩, hr⟩
        omega
    have hdisj' : Set.PairwiseDisjoint (Finset.Icc k N : Set ℕ)
        (fun r => Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
          countTargetBlocks t y = r) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      exact hne ((Finset.mem_filter.1 hy₁).2.symm.trans (Finset.mem_filter.1 hy₂).2)
    rw [hbi, Finset.card_biUnion hdisj']
  rw [hsum_eq, lt_div_iff₀ (by positivity)] at hbinom_gt
  rw [← hk_eq]
  linarith

/-- **Lemma 3.2**: For `2^m ≤ N / K` with `K > 0`, at least half (indeed strictly more than half)
of all strings in `({0,1}^m)^N` have strictly more than `K - 1` all-1 blocks. -/
theorem lemma_3_2 {N m : ℕ} {K : ℝ} (hK : 0 < K) (hbound : (2 : ℝ) ^ m ≤ (N : ℝ) / K) :
    (1 / 2 : ℝ) * ((2 : ℝ) ^ (m * N)) <
      ((Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
        K - 1 < (countAllOneBlocks y : ℝ)).card : ℝ) := by
  have hNK : K ≤ (N : ℝ) / (2 : ℝ) ^ m := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [le_div_iff₀ h2pos]
    rw [le_div_iff₀ hK] at hbound
    linarith
  have hsub : (Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
        ⌊(N : ℝ) / (2 : ℝ) ^ m⌋₊ ≤ countAllOneBlocks y) ⊆
      (Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
        K - 1 < (countAllOneBlocks y : ℝ)) := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 : (N : ℝ) / (2 : ℝ) ^ m - 1 < (⌊(N : ℝ) / (2 : ℝ) ^ m⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) / (2 : ℝ) ^ m)
      linarith
    have h2 : (⌊(N : ℝ) / (2 : ℝ) ^ m⌋₊ : ℝ) ≤ (countAllOneBlocks y : ℝ) :=
      Nat.cast_le.2 hy.2
    linarith
  have hcard_le :
      ((Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
          ⌊(N : ℝ) / (2 : ℝ) ^ m⌋₊ ≤ countAllOneBlocks y).card : ℝ) ≤
      ((Finset.univ.filter fun y : Fin N → Cslib.BitString m =>
          K - 1 < (countAllOneBlocks y : ℝ)).card : ℝ) :=
    Nat.cast_le.2 (Finset.card_le_card hsub)
  exact (half_lt_card_countTargetBlocks_ge N m (fun _ => true)).trans_le hcard_le

/-! ### Common uniform-subset properties for Theorems 1.2 and 1.4 -/

private theorem blockMarginal_uniformOfFinset_le {U : Type*} [Fintype U] {N : ℕ}
    (S : Finset (Fin N → U)) (hS : S.Nonempty) (J : Finset (Fin N)) (α : J → U) :
    ((blockMarginal (Cslib.Probability.PMF.uniformOfFinset S hS) J) α).toReal ≤
      ((Fintype.card U : ℝ) ^ (N - J.card)) / (S.card : ℝ) := by
  classical
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have hfib_card : (Finset.univ.filter fun y : Fin N → U => (fun i : J => y i.1) = α).card =
      (Fintype.card U) ^ (N - J.card) := by
    let e : {y : Fin N → U // (fun i : J => y i.1) = α} ≃
        ({i : Fin N // i ∉ J} → U) :=
      { toFun := fun ⟨y, _⟩ ⟨i, _⟩ => y i
        invFun := fun f =>
          ⟨fun i => if h : i ∈ J then α ⟨i, h⟩ else f ⟨i, h⟩, by
            funext ⟨i, hi⟩
            simp [hi]⟩
        left_inv := fun ⟨y, hy⟩ => by
          apply Subtype.ext
          funext i
          by_cases h : i ∈ J
          · simp only [h, ↓reduceDIte]
            exact (congrFun hy ⟨i, h⟩).symm
          · simp [h]
        right_inv := fun f => by
          funext ⟨i, hi⟩
          simp [hi] }
    have hidx : Fintype.card {i : Fin N // i ∉ J} = N - J.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, hidx]
  rw [blockMarginal, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ => by
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top)]
  simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  refine (Finset.sum_le_sum (g := fun y : Fin N → U =>
      if (fun i : J => y i.1) = α then (S.card : ℝ)⁻¹ else 0) fun y _ => ?_).trans_eq ?_
  · by_cases h : (fun i : J => y i.1) = α
    · rw [ite_eq_left h.symm, ite_eq_left h]
      by_cases hy : y ∈ S
      · simp [Cslib.Probability.PMF.uniformOfFinset_apply, hy]
      · simp [Cslib.Probability.PMF.uniformOfFinset_apply, hy]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfib_card, Nat.cast_pow,
      div_eq_mul_inv]

/-- Any subset `S ⊆ ({0,1}^m)^N` with `|S| > (1/2) * 2^(m * N)` has deficiency `< 1` and
min-entropy rate strictly greater than `1 - 1 / m` (for `m ≥ 1`). -/
private theorem deficiency_and_rate_of_gt_half {N m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin N → Cslib.BitString m)) (hS : S.Nonempty)
    (hcard : (1 / 2 : ℝ) * ((2 : ℝ) ^ (m * N)) < (S.card : ℝ)) :
    subsetDeficiency S hS < 1 ∧
      ∃ τ : ℝ, 1 - 1 / (m : ℝ) < τ ∧
        HasMinEntropyRate (Cslib.Probability.PMF.uniformOfFinset S hS) τ := by
  have hUcard : (Fintype.card (Fin N → Cslib.BitString m) : ℝ) = (2 : ℝ) ^ (m * N) := by
    rw [Fintype.card_fun, Cslib.BitString.card, Fintype.card_fin, ← pow_mul]
    norm_cast
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m * N) := by positivity
  have hdef_lt : subsetDeficiency S hS < 1 := by
    have hlog : Real.logb 2 ((1 / 2 : ℝ) * (2 : ℝ) ^ (m * N)) < Real.logb 2 (S.card : ℝ) :=
      Real.logb_lt_logb (by norm_num) (by positivity) hcard
    have hlhs : Real.logb 2 ((1 / 2 : ℝ) * (2 : ℝ) ^ (m * N)) =
        Real.logb 2 ((2 : ℝ) ^ (m * N)) - 1 := by
      rw [Real.logb_mul (by norm_num) h2pos.ne', one_div, Real.logb_inv,
        Real.logb_self_eq_one (by norm_num)]
      ring
    rw [subsetDeficiency, deficiency, Cslib.Probability.PMF.minEntropy_uniformOfFinset S hS, hUcard]
    linarith
  have hdef_nn : 0 ≤ subsetDeficiency S hS := by
    rw [subsetDeficiency, deficiency, Cslib.Probability.PMF.minEntropy_uniformOfFinset S hS]
    have hle : (S.card : ℝ) ≤ (Fintype.card (Fin N → Cslib.BitString m) : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_univ S)
    linarith [Real.logb_le_logb_of_le (b := 2) (by norm_num) hSpos hle]
  let τ : ℝ := 1 - subsetDeficiency S hS / (m : ℝ)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hτ_gt : 1 - 1 / (m : ℝ) < τ := by
    dsimp [τ]
    have hdiv : subsetDeficiency S hS / (m : ℝ) < 1 / (m : ℝ) :=
      div_lt_div_of_pos_right hdef_lt hmpos
    linarith
  refine ⟨hdef_lt, τ, hτ_gt, fun J α => ?_⟩
  have hbm := blockMarginal_uniformOfFinset_le S hS J α
  have hcardB : (Fintype.card (Cslib.BitString m) : ℝ) = (2 : ℝ) ^ m := by
    rw [Cslib.BitString.card]
    norm_cast
  rcases Nat.eq_zero_or_pos J.card with hJ0 | hJpos
  · simp only [hJ0, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  · have hS_eq : (S.card : ℝ) = (2 : ℝ) ^ (m * N) * (2 : ℝ) ^ (-(subsetDeficiency S hS)) := by
      have h1 := two_rpow_neg_subsetDeficiency S hS
      rw [hUcard] at h1
      rw [h1, mul_div_cancel₀ _ h2pos.ne']
    have hJleN : J.card ≤ N := by
      simpa using Finset.card_le_univ J
    have hpow_div : ((2 : ℝ) ^ m) ^ (N - J.card) / (2 : ℝ) ^ (m * N) =
        ((2 : ℝ) ^ m) ^ (-(J.card : ℝ)) := by
      rw [← pow_mul,
        show (2 : ℝ) ^ (m * N) = (2 : ℝ) ^ (m * (N - J.card)) * (2 : ℝ) ^ (m * J.card) by
          rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hJleN]]
      rw [div_mul_eq_div_div, div_self (by positivity), one_div, Real.rpow_neg (by positivity),
        Real.rpow_natCast, ← pow_mul]
    have h2def : (2 : ℝ) ^ (subsetDeficiency S hS) ≤
        ((2 : ℝ) ^ m) ^ ((subsetDeficiency S hS / (m : ℝ)) * (J.card : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJpos
      have hexp : subsetDeficiency S hS ≤
          (m : ℝ) * ((subsetDeficiency S hS / (m : ℝ)) * (J.card : ℝ)) := by
        have hmul : (m : ℝ) * (subsetDeficiency S hS / (m : ℝ)) = subsetDeficiency S hS :=
          mul_div_cancel₀ _ hmpos.ne'
        rw [← mul_assoc, hmul]
        exact le_mul_of_one_le_right hdef_nn h1
      calc (2 : ℝ) ^ (subsetDeficiency S hS)
          ≤ (2 : ℝ) ^ ((m : ℝ) * ((subsetDeficiency S hS / (m : ℝ)) * (J.card : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = ((2 : ℝ) ^ (m : ℝ)) ^ ((subsetDeficiency S hS / (m : ℝ)) * (J.card : ℝ)) := by
            rw [Real.rpow_mul (by norm_num)]
        _ = ((2 : ℝ) ^ m) ^ ((subsetDeficiency S hS / (m : ℝ)) * (J.card : ℝ)) := by
            rw [Real.rpow_natCast]
    calc ((blockMarginal (Cslib.Probability.PMF.uniformOfFinset S hS) J) α).toReal
        ≤ ((Fintype.card (Cslib.BitString m) : ℝ) ^ (N - J.card)) / (S.card : ℝ) := hbm
      _ = (((2 : ℝ) ^ m) ^ (N - J.card) / (2 : ℝ) ^ (m * N)) *
            (2 : ℝ) ^ (subsetDeficiency S hS) := by
          rw [hcardB, hS_eq, div_mul_eq_div_div, Real.rpow_neg (by norm_num), div_inv_eq_mul]
      _ = ((2 : ℝ) ^ m) ^ (-(J.card : ℝ)) * (2 : ℝ) ^ (subsetDeficiency S hS) := by
          rw [hpow_div]
      _ ≤ ((2 : ℝ) ^ m) ^ (-(J.card : ℝ)) *
            ((2 : ℝ) ^ m) ^ ((subsetDeficiency S hS / (m : ℝ)) * (J.card : ℝ)) := by
          gcongr
      _ = ((2 : ℝ) ^ m) ^ (-(τ * (J.card : ℝ))) := by
          rw [← Real.rpow_add (by positivity)]
          congr 1
          dsimp [τ]
          ring
      _ = (Fintype.card (Cslib.BitString m) : ℝ) ^ (-(τ * (J.card : ℝ))) := by
          rw [hcardB]

private theorem hasMinEntropyRate_mono {U : Type*} [Fintype U] (hU : 1 ≤ Fintype.card U)
    {N : ℕ} {X : PMF (Fin N → U)} {τ₁ τ₂ : ℝ} (h : HasMinEntropyRate X τ₂) (hle : τ₁ ≤ τ₂) :
    HasMinEntropyRate X τ₁ := by
  intro J α
  refine (h J α).trans ?_
  have hU1 : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast hU
  refine Real.rpow_le_rpow_of_exponent_le hU1 ?_
  have hJ : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
  nlinarith

/-! ### Theorem 1.2, Conjecture 1.1, Corollary 1.3, and Theorem 1.4 -/

/-- **Theorem 1.2** (`lipics-itcs-2023-14`, Theorem 1.2):
For any `Δ ≥ 1`, `K ≥ 1`, and `m ≥ 1` with `2^m ≤ N / (K * Δ)`, there exists a nonempty set
`Y ⊆ ({0,1}^m)^N` of entropy deficiency at most `Δ` and min-entropy rate at least `1 - 1 / m`
such that for every `I ⊆ Fin N` with `|I| ≤ (K - 1) * Δ`, `IND_m^{N \ I}([m]^N, Y)` does not
contain the all-0 string. -/
theorem theorem_1_2 {N m : ℕ} {Δ K : ℝ} (hm : 1 ≤ m) (hΔ : 1 ≤ Δ) (hK : 1 ≤ K)
    (hbound : (2 : ℝ) ^ m ≤ (N : ℝ) / (K * Δ)) :
    ∃ (Y : Finset (Fin N → Cslib.BitString m)) (hY : Y.Nonempty),
      subsetDeficiency Y hY ≤ Δ ∧
      HasMinEntropyRate (Cslib.Probability.PMF.uniformOfFinset Y hY) (1 - 1 / (m : ℝ)) ∧
      ∀ I : Finset (Fin N), (I.card : ℝ) ≤ (K - 1) * Δ →
        ¬∃ x : Fin N → Fin m, ∃ y ∈ Y,
          ∀ i ∉ I, Cslib.Communication.Lifting.ind x y i = false := by
  classical
  let k : ℕ := ⌊(N : ℝ) / (2 : ℝ) ^ m⌋₊
  let Y : Finset (Fin N → Cslib.BitString m) :=
    Finset.univ.filter fun y => k ≤ countAllOneBlocks y
  have hcard : (1 / 2 : ℝ) * ((2 : ℝ) ^ (m * N)) < (Y.card : ℝ) :=
    half_lt_card_countTargetBlocks_ge N m (fun _ => true)
  have hY : Y.Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (m * N) by positivity]
  obtain ⟨hdef_lt, τ, hτ_gt, hrate_τ⟩ := deficiency_and_rate_of_gt_half hm Y hY hcard
  have hU1 : 1 ≤ Fintype.card (Cslib.BitString m) := by
    rw [Cslib.BitString.card]
    exact Nat.one_le_two_pow
  have hrate : HasMinEntropyRate (Cslib.Probability.PMF.uniformOfFinset Y hY) (1 - 1 / (m : ℝ)) :=
    hasMinEntropyRate_mono hU1 hrate_τ hτ_gt.le
  refine ⟨Y, hY, hdef_lt.le.trans hΔ, hrate, ?_⟩
  intro I hI ⟨x, y, hy, hind⟩
  have hyk : k ≤ countAllOneBlocks y := (Finset.mem_filter.1 hy).2
  have hKΔ_le : K * Δ ≤ (N : ℝ) / (2 : ℝ) ^ m := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hbound
    linarith
  have hk_gt : (K - 1) * Δ < (k : ℝ) := by
    have hfl : (N : ℝ) / (2 : ℝ) ^ m - 1 < (k : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) / (2 : ℝ) ^ m)
      linarith
    nlinarith
  have hcard_lt : I.card < countAllOneBlocks y := by
    have : (I.card : ℝ) < (countAllOneBlocks y : ℝ) :=
      hI.trans_lt (hk_gt.trans_le (Nat.cast_le.2 hyk))
    exact_mod_cast this
  have hnot_sub : ¬(Finset.univ.filter fun i : Fin N => y i = fun _ => true) ⊆ I := fun hsub =>
    not_le_of_gt hcard_lt (Finset.card_le_card hsub)
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨i, hi_one, hi_notI⟩ := hnot_sub
  have hyi : y i = fun _ => true := (Finset.mem_filter.1 hi_one).2
  have hfalse := hind i hi_notI
  simp [Cslib.Communication.Lifting.ind, hyi] at hfalse

/-- **Conjecture 1.1** (`lipics-itcs-2023-14`, Conjecture 1.1 / LMMPZ Conjecture 11):
There exists `c` such that for all large enough `m`, any distributions `X` on `[m]^N` and `Y` on
`({0,1}^m)^N` of entropy deficiency at most `Δ` yield a sub-cube of co-dimension at most `c * Δ`
inside the support of `IND_m^N(X, Y)`. -/
def Conjecture1_1 : Prop :=
  ∃ c : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (N : ℕ) (Δ : ℝ), 1 ≤ Δ →
    ∀ (X : PMF (Fin N → Fin m)) (Y : PMF (Fin N → Cslib.BitString m)),
      deficiency X ≤ Δ → deficiency Y ≤ Δ →
      ∃ (I : Finset (Fin N)) (γ : I → Bool),
        (I.card : ℝ) ≤ c * Δ ∧
        ∀ z : Fin N → Bool, (∀ i : I, z i.1 = γ i) →
          ∃ x ∈ X.support, ∃ y ∈ Y.support,
            Cslib.Communication.Lifting.ind x y = z

/-- **Corollary 1.3 (disproof of Conjecture 1.1)**:
Conjecture 1.1 is false; in fact, for every `c` and every `m ≥ 1`, taking `N` large enough with
`m ≤ log₂(N / Δ) - log₂(max(c + 2, 2))` gives a counterexample. -/
theorem corollary_1_3_disproof : ¬Conjecture1_1 := by
  rintro ⟨c, m₀, hc⟩
  let m : ℕ := max m₀ 1
  have hm1 : 1 ≤ m := le_max_right m₀ 1
  have hmm₀ : m₀ ≤ m := le_max_left m₀ 1
  let K : ℝ := max (c + 2) 2
  have hK1 : 1 ≤ K := le_trans (by norm_num) (le_max_right (c + 2) 2)
  have hcK : c ≤ K - 1 := by
    have : c + 2 ≤ K := le_max_left (c + 2) 2
    linarith
  let N : ℕ := ⌈K * (2 : ℝ) ^ m⌉₊
  have hbound : (2 : ℝ) ^ m ≤ (N : ℝ) / (K * 1) := by
    rw [mul_one, le_div_iff₀ (by positivity)]
    have hceil : K * (2 : ℝ) ^ m ≤ (N : ℝ) := Nat.le_ceil _
    linarith
  obtain ⟨Y, hY, hdefY, _, havoid⟩ := theorem_1_2 (N := N) (m := m) (Δ := 1) (K := K)
    hm1 le_rfl hK1 hbound
  let _ : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  let X : PMF (Fin N → Fin m) := Cslib.Probability.PMF.uniformOfFintype (Fin N → Fin m)
  have hdefX : deficiency X ≤ 1 := by
    rw [deficiency_uniformOfFintype]
    norm_num
  obtain ⟨I, γ, hIcard, hcube⟩ :=
    hc m hmm₀ N 1 le_rfl X (Cslib.Probability.PMF.uniformOfFinset Y hY) hdefX hdefY
  have hI_le : (I.card : ℝ) ≤ (K - 1) * 1 := by linarith
  let z : Fin N → Bool := fun i => if h : i ∈ I then γ ⟨i, h⟩ else false
  obtain ⟨x, _, y, hy_supp, hxy⟩ := hcube z (fun i => by simp [z, i.2])
  have hyY : y ∈ Y := (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff hY y).1 hy_supp
  refine havoid I hI_le ⟨x, y, hyY, fun i hi => ?_⟩
  rw [congrFun hxy i]
  simp [z, hi]

/-- **Corollary 1.3 (quantitative `Ω(N^α)` bound)**:
For all `Δ ≥ 1`, `α ∈ (0, 1]`, `N ≥ 1`, and `m ≥ 1` with `m ≤ (1 - α) * log₂ N`, there exists a
nonempty set `Y ⊆ ({0,1}^m)^N` of deficiency at most `Δ` (and min-entropy rate at least
`1 - 1 / m`) such that any sub-cube `(I, γ)` contained in `IND_m^N([m]^N, Y)` must satisfy
`|I| ≥ N^α - 1` (and when `N^α ≥ 2`, `|I| ≥ N^α / 2`). -/
theorem corollary_1_3_omega_bound {N m : ℕ} {Δ α : ℝ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hΔ : 1 ≤ Δ) (hα0 : 0 ≤ α) (hmα : (m : ℝ) ≤ (1 - α) * Real.logb 2 N) :
    ∃ (Y : Finset (Fin N → Cslib.BitString m)) (hY : Y.Nonempty),
      subsetDeficiency Y hY ≤ Δ ∧
      HasMinEntropyRate (Cslib.Probability.PMF.uniformOfFinset Y hY) (1 - 1 / (m : ℝ)) ∧
      ∀ (I : Finset (Fin N)) (γ : I → Bool),
        (∀ z : Fin N → Bool, (∀ i : I, z i.1 = γ i) →
          ∃ x : Fin N → Fin m, ∃ y ∈ Y, Cslib.Communication.Lifting.ind x y = z) →
        (N : ℝ) ^ α - 1 < (I.card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK1 : 1 ≤ (N : ℝ) ^ α := Real.one_le_rpow hN1 hα0
  have hbound : (2 : ℝ) ^ m ≤ (N : ℝ) / ((N : ℝ) ^ α * 1) := by
    rw [mul_one, le_div_iff₀ (by positivity)]
    have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ ((1 - α) * Real.logb 2 N) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hmα
    have hpow : (2 : ℝ) ^ ((1 - α) * Real.logb 2 N) = (N : ℝ) ^ (1 - α) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hNpos]
    have hmul : (N : ℝ) ^ (1 - α) * (N : ℝ) ^ α = (N : ℝ) := by
      rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
    calc (2 : ℝ) ^ m * (N : ℝ) ^ α
        ≤ (2 : ℝ) ^ ((1 - α) * Real.logb 2 N) * (N : ℝ) ^ α := by gcongr
      _ = (N : ℝ) ^ (1 - α) * (N : ℝ) ^ α := by rw [hpow]
      _ = N := hmul
  obtain ⟨Y, hY, hdef1, hrate, havoid⟩ :=
    theorem_1_2 (N := N) (m := m) (Δ := 1) (K := (N : ℝ) ^ α) hm le_rfl hK1 hbound
  refine ⟨Y, hY, hdef1.trans hΔ, hrate, fun I γ hcube => ?_⟩
  by_contra hle
  rw [not_lt] at hle
  let z : Fin N → Bool := fun i => if h : i ∈ I then γ ⟨i, h⟩ else false
  obtain ⟨x, y, hyY, hxy⟩ := hcube z (fun i => by simp [z, i.2])
  refine havoid I (by simpa using hle) ⟨x, y, hyY, fun i hi => ?_⟩
  rw [congrFun hxy i]
  simp [z, hi]

/-- **Theorem 1.4** (`lipics-itcs-2023-14`, Theorem 1.4):
For `b ≥ 1`, `Δ ≥ 1`, `K ≥ 1`, and `b ≤ log₂(N / (K * Δ))`, there exists a proper nonempty subset
`Y ⊂ ({0,1}^b)^N` of entropy deficiency at most `Δ` and min-entropy rate strictly greater than
`1 - 1 / b` such that for every `I ⊆ Fin N` with `|I| ≤ (K - 1) * Δ`,
`IP_b^{N \ I}(({0,1}^b)^N, Y)` does not contain the all-1 string. -/
theorem theorem_1_4 {N b : ℕ} {Δ K : ℝ} (hb : 1 ≤ b) (hΔ : 1 ≤ Δ) (hK : 1 ≤ K)
    (hbound : (b : ℝ) ≤ Real.logb 2 ((N : ℝ) / (K * Δ))) :
    ∃ (Y : Finset (Fin N → Cslib.BitString b)) (hY : Y.Nonempty),
      Y ⊂ Finset.univ ∧
      subsetDeficiency Y hY ≤ Δ ∧
      (∃ τ : ℝ, 1 - 1 / (b : ℝ) < τ ∧
        HasMinEntropyRate (Cslib.Probability.PMF.uniformOfFinset Y hY) τ) ∧
      ∀ I : Finset (Fin N), (I.card : ℝ) ≤ (K - 1) * Δ →
        ¬∃ x : Fin N → Cslib.BitString b, ∃ y ∈ Y,
          ∀ i ∉ I, ipN x y i = true := by
  classical
  have hKΔ_pos : 0 < K * Δ := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) / (K * Δ) := by
    by_contra hle
    rw [not_lt] at hle
    have hlog0 : Real.logb 2 ((N : ℝ) / (K * Δ)) ≤ 0 := by
      have h0 : (N : ℝ) / (K * Δ) = 0 := le_antisymm hle (by positivity)
      rw [h0, Real.logb_zero]
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
    linarith
  have h2b : (2 : ℝ) ^ b ≤ (N : ℝ) / (K * Δ) := by
    rw [← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le (by norm_num) hN_pos).1 hbound
  let k : ℕ := ⌊(N : ℝ) / (2 : ℝ) ^ b⌋₊
  let Y : Finset (Fin N → Cslib.BitString b) :=
    Finset.univ.filter fun y => k ≤ countAllZeroBlocks y
  have hcard : (1 / 2 : ℝ) * ((2 : ℝ) ^ (b * N)) < (Y.card : ℝ) :=
    half_lt_card_countTargetBlocks_ge N b (fun _ => false)
  have hY : Y.Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (b * N) by positivity]
  have hKΔ_le : K * Δ ≤ (N : ℝ) / (2 : ℝ) ^ b := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hKΔ_pos] at h2b
    linarith
  have hk_pos : 1 ≤ k := by
    have h1 : ((1 : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ b := by
      rw [Nat.cast_one]
      exact le_trans (by nlinarith) hKΔ_le
    exact Nat.le_floor h1
  have hstrict_sub : Y ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ Y, fun heq => ?_⟩
    have hmem : (fun (_ : Fin N) (_ : Fin b) => true) ∈ Y := heq ▸ Finset.mem_univ _
    have hcnt : k ≤ countAllZeroBlocks (fun (_ : Fin N) (_ : Fin b) => true) :=
      (Finset.mem_filter.1 hmem).2
    have hzero : countAllZeroBlocks (fun (_ : Fin N) (_ : Fin b) => true) = 0 := by
      rw [countAllZeroBlocks, countTargetBlocks, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ htrue
      have h0 := congrFun htrue ⟨0, hb⟩
      exact Bool.noConfusion h0
    omega
  obtain ⟨hdef_lt, τ, hτ_gt, hrate_τ⟩ := deficiency_and_rate_of_gt_half hb Y hY hcard
  refine ⟨Y, hY, hstrict_sub, hdef_lt.le.trans hΔ, ⟨τ, hτ_gt, hrate_τ⟩, ?_⟩
  intro I hI ⟨x, y, hy, hip⟩
  have hyk : k ≤ countAllZeroBlocks y := (Finset.mem_filter.1 hy).2
  have hk_gt : (K - 1) * Δ < (k : ℝ) := by
    have hfl : (N : ℝ) / (2 : ℝ) ^ b - 1 < (k : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) / (2 : ℝ) ^ b)
      linarith
    nlinarith
  have hcard_lt : I.card < countAllZeroBlocks y := by
    have : (I.card : ℝ) < (countAllZeroBlocks y : ℝ) :=
      hI.trans_lt (hk_gt.trans_le (Nat.cast_le.2 hyk))
    exact_mod_cast this
  have hnot_sub : ¬(Finset.univ.filter fun i : Fin N => y i = fun _ => false) ⊆ I := fun hsub =>
    not_le_of_gt hcard_lt (Finset.card_le_card hsub)
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨i, hi_zero, hi_notI⟩ := hnot_sub
  have hyi : y i = fun _ => false := (Finset.mem_filter.1 hi_zero).2
  have htrue := hip i hi_notI
  have hdot : ipN x y i = false := by
    simp only [ipN, hyi, dotProduct]
    change ∑ j : Fin b, x i j * (0 : Bool) = (0 : Bool)
    simp
  rw [hdot] at htrue
  exact Bool.false_ne_true htrue

end

end Papers.lipics_itcs_2023_14
