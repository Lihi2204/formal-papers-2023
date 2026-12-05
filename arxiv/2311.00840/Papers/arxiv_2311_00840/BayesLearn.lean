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

public import Papers.arxiv_2311_00840.CapacityBounds
import CslibFrontier.Probability.BennettStep
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bayesian Learner, Potential Submartingale, and Key Lemma (Section 3)

Formalizes Algorithms 1 and 2 (`BayesLearn`), Lemma `Martingale`, and Lemma `lem:keylemma`
from Section 3 of Lucas Gretta and Eric Price, *Sharp Noisy Binary Search with Monotonic
Probabilities* (`arXiv:2311.00840`).

## Main definitions

* `prefixWeight`, `getIntervalFromQuantile`, `roundIntervalToCoin`, `bayesWeightUpdate`,
  `bayesLearnTree`: the general-`τ` Bayesian learner (Algorithm 2) and its `τ = 1 / 2`
  specialization (Algorithm 1).
* `bayesPotential`: the potential function `Φ(w, L)` from Section 3.1.
* `bayesLearnIters`: explicit closed-form iteration count achieving the Lemma `lem:keylemma` bound.

## Main results

* `bayesWeightUpdate_pos`, `sum_bayesWeightUpdate`: posterior distribution invariants.
* `bayesLearn_half_update`: Algorithm 1 is the `τ = 1 / 2` specialization of Algorithm 2.
* `expected_potential_step_ge`: Lemma `Martingale` (`E[Φ_{t+1} - Φ_t | hist] ≥ (1 - 6γ) C_{τ,ε}`).
* `bayesLearn_good_fraction_prob`: Lemma `lem:keylemma` (with probability `≥ 1 - δ`, strictly more
  than a `γ` fraction of the intervals visited by `BayesLearn` are `(τ, ε)`-good).
-/

public section

namespace Papers.arxiv_2311_00840

open scoped unitInterval ENNReal
open Cslib.Probability.PMF

/-! ### Algorithm 2: Quantile Selection, Rounding, Posterior Update, and `BayesLearn` -/

/-- Cumulative weight `W(i) = ∑_{k < i} w(k)` over intervals `k : Fin (n - 1)`. -/
public noncomputable def prefixWeight {n : ℕ} (w : Fin (n - 1) → ℝ) (i : ℕ) : ℝ :=
  ∑ j : Fin (n - 1), if j.1 < i then w j else 0

/-- Initial uniform prior over the `n - 1` intervals `[i, i + 1]`. -/
public noncomputable def uniformWeight {n : ℕ} : Fin (n - 1) → ℝ :=
  fun _ => 1 / ((n - 1 : ℕ) : ℝ)

/-- Select the smallest interval index `j : Fin (n - 1)` with cumulative weight `W(j + 1) ≥ q`
(`getIntervalFromQuantile` in Algorithm 2). -/
public noncomputable def getIntervalFromQuantile {n : ℕ} (hn : 2 ≤ n)
    (w : Fin (n - 1) → ℝ) (q : ℝ) : Fin (n - 1) := by
  classical
  let S : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun j => q ≤ prefixWeight w (j.1 + 1)
  exact if hS : S.Nonempty then S.min' hS else ⟨n - 2, by omega⟩

/-- Round interval `j` to its left coin `j` if `(q - W(j)) / w(j) ≤ q`, else to its right coin
`j + 1` (`roundIntervalToCoin` in Algorithm 2). -/
public noncomputable def roundIntervalToCoin {n : ℕ} (hn : 2 ≤ n)
    (w : Fin (n - 1) → ℝ) (q : ℝ) (j : Fin (n - 1)) : Fin n := by
  classical
  exact if (q - prefixWeight w j.1) / w j ≤ q then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩

/-- Fractional Bayesian posterior update (Algorithm 2, lines 14–19). -/
public noncomputable def bayesWeightUpdate {n : ℕ} (τ ε : ℝ)
    (w : Fin (n - 1) → ℝ) (j : Fin (n - 1)) (flip : Bool) : Fin (n - 1) → ℝ :=
  fun x =>
    if x.1 < j.1 then w x * dFactor τ ε flip false
    else if x.1 = j.1 then
      dFactor τ ε flip false * (bacOptQ τ ε - prefixWeight w j.1) +
        dFactor τ ε flip true * (prefixWeight w (j.1 + 1) - bacOptQ τ ε)
    else w x * dFactor τ ε flip true

/-- Auxiliary recursion for `BayesLearn` maintaining current weights and reversed interval log. -/
public noncomputable def bayesLearnAux {n : ℕ} (hn : 2 ≤ n) (τ ε : ℝ) :
    ℕ → (Fin (n - 1) → ℝ) → List (Fin (n - 1)) → QueryTree n (List (Fin (n - 1)))
  | 0, _, acc => .done acc.reverse
  | m + 1, w, acc =>
      let q := bacOptQ τ ε
      let j := getIntervalFromQuantile hn w q
      let x := roundIntervalToCoin hn w q j
      .query x
        (bayesLearnAux hn τ ε m (bayesWeightUpdate τ ε w j false) (j :: acc))
        (bayesLearnAux hn τ ε m (bayesWeightUpdate τ ε w j true) (j :: acc))

/-- Algorithm 2 (`BayesLearn`): runs `M` adaptive Bayesian iterations from the uniform prior and
returns the list of `M` chosen intervals. -/
public noncomputable def bayesLearnTree {n : ℕ} (hn : 2 ≤ n) (τ ε : ℝ) (M : ℕ) :
    QueryTree n (List (Fin (n - 1))) :=
  bayesLearnAux hn τ ε M uniformWeight []

/-- Number of `(τ, ε)`-good intervals appearing in a list `L`. -/
public noncomputable def goodCount {n : ℕ} (p : Fin n → I) (τ ε : ℝ)
    (L : List (Fin (n - 1))) : ℕ := by
  classical
  exact L.countP fun j => decide (IsGoodInterval p τ ε j)

/-- Potential function `Φ(w, L) = lg w(a) + 6 C_{τ,ε} (goodCount(L) - γ |L|)` (Section 3.1). -/
public noncomputable def bayesPotential {n : ℕ} (p : Fin n → I) (τ ε γ : ℝ)
    (a : Fin (n - 1)) (w : Fin (n - 1) → ℝ) (L : List (Fin (n - 1))) : ℝ :=
  Real.logb 2 (w a) +
    6 * bacCapacity τ ε * ((goodCount p τ ε L : ℝ) - γ * (L.length : ℝ))

/-- Explicit universal-constant iteration count `M` for Lemma `lem:keylemma`:
`⌈(lg(n - 1) + √(490 lg(n - 1) ln(1 / δ)) + 490 ln(1 / δ)) / ((1 - 6γ) C_{τ, ε})⌉`. -/
public noncomputable def bayesLearnIters (n : ℕ) (τ ε δ γ : ℝ) : ℕ :=
  Nat.ceil ((Real.logb 2 ((n - 1 : ℕ) : ℝ) +
    Real.sqrt (490 * Real.logb 2 ((n - 1 : ℕ) : ℝ) * Real.log (1 / δ)) +
    490 * Real.log (1 / δ)) / ((1 - 6 * γ) * bacCapacity τ ε))

theorem bayesLearnIters_eq (n : ℕ) (τ ε δ γ : ℝ) :
    bayesLearnIters n τ ε δ γ =
      Nat.ceil ((Real.logb 2 ((n - 1 : ℕ) : ℝ) +
        Real.sqrt (490 * Real.logb 2 ((n - 1 : ℕ) : ℝ) * Real.log (1 / δ)) +
        490 * Real.log (1 / δ)) / ((1 - 6 * γ) * bacCapacity τ ε)) := by rfl

/-! ### Prefix-weight and posterior-distribution invariants -/

@[simp]
theorem goodCount_nil {n : ℕ} (p : Fin n → I) (τ ε : ℝ) : goodCount p τ ε [] = 0 := by
  classical
  simp [goodCount]

theorem goodCount_cons_of_good {n : ℕ} (p : Fin n → I) (τ ε : ℝ) {x : Fin (n - 1)}
    (hx : IsGoodInterval p τ ε x) (xs : List (Fin (n - 1))) :
    goodCount p τ ε (x :: xs) = goodCount p τ ε xs + 1 := by
  classical
  simp [goodCount, hx]

theorem goodCount_cons_of_not_good {n : ℕ} (p : Fin n → I) (τ ε : ℝ) {x : Fin (n - 1)}
    (hx : ¬ IsGoodInterval p τ ε x) (xs : List (Fin (n - 1))) :
    goodCount p τ ε (x :: xs) = goodCount p τ ε xs := by
  classical
  simp [goodCount, hx]

theorem goodCount_perm {n : ℕ} (p : Fin n → I) (τ ε : ℝ) {l1 l2 : List (Fin (n - 1))}
    (h : l1.Perm l2) : goodCount p τ ε l1 = goodCount p τ ε l2 := by
  classical
  exact h.countP_eq _

theorem prefixWeight_zero {n : ℕ} (w : Fin (n - 1) → ℝ) : prefixWeight w 0 = 0 := by
  simp [prefixWeight]

theorem prefixWeight_full {n : ℕ} (w : Fin (n - 1) → ℝ) :
    prefixWeight w (n - 1) = ∑ j : Fin (n - 1), w j := by
  simp only [prefixWeight]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [j.2]

theorem prefixWeight_succ_sub {n : ℕ} (w : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    prefixWeight w (j.1 + 1) - prefixWeight w j.1 = w j := by
  simp only [prefixWeight, ← Finset.sum_sub_distrib]
  have hterm : ∀ x : Fin (n - 1),
      (if x.1 < j.1 + 1 then w x else 0) - (if x.1 < j.1 then w x else 0) =
        if x = j then w j else 0 := by
    intro x
    by_cases hx : x = j
    · subst hx
      have h1 : x.1 < x.1 + 1 := Nat.lt_succ_self _
      simp [h1]
    · have hne : x.1 ≠ j.1 := fun h => hx (Fin.ext h)
      have hiff : x.1 < j.1 + 1 ↔ x.1 < j.1 := by omega
      simp [hx, hiff]
  simp_rw [hterm]
  simp

theorem uniformWeight_pos {n : ℕ} (hn : 2 ≤ n) (x : Fin (n - 1)) :
    0 < uniformWeight (n := n) x := by
  dsimp [uniformWeight]
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  positivity

theorem sum_uniformWeight {n : ℕ} (hn : 2 ≤ n) :
    ∑ x : Fin (n - 1), uniformWeight (n := n) x = 1 := by
  simp only [uniformWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
  field_simp [hpos]

theorem getIntervalFromQuantile_spec {n : ℕ} (hn : 2 ≤ n) {w : Fin (n - 1) → ℝ}
    (hsum : ∑ x, w x = 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let j := getIntervalFromQuantile hn w q
    prefixWeight w j.1 < q ∧ q ≤ prefixWeight w (j.1 + 1) := by
  classical
  let S : Finset (Fin (n - 1)) := Finset.univ.filter fun j => q ≤ prefixWeight w (j.1 + 1)
  have htop : (⟨n - 2, by omega⟩ : Fin (n - 1)) ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have heq : (n - 2) + 1 = n - 1 := by omega
    rw [heq, prefixWeight_full, hsum]
    exact hq1.le
  have hS : S.Nonempty := ⟨⟨n - 2, by omega⟩, htop⟩
  have hjeq : getIntervalFromQuantile hn w q = S.min' hS := by
    simp only [getIntervalFromQuantile]
    exact dite_eq_left hS
  rw [hjeq]
  set j := S.min' hS
  have hjS : j ∈ S := Finset.min'_mem S hS
  refine ⟨?_, (Finset.mem_filter.1 hjS).2⟩
  cases hval : j.1 with
  | zero => rw [prefixWeight_zero]; exact hq0
  | succ k =>
    have hklt : k < n - 1 := by have := j.2; omega
    let prev : Fin (n - 1) := ⟨k, hklt⟩
    have hnot : prev ∉ S := by
      intro hmem
      have hle : j.1 ≤ k := Finset.min'_le S prev hmem
      omega
    have hlt : prefixWeight w (k + 1) < q := by
      by_contra hge
      push Not at hge
      exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
    exact hlt

/-- Positivity of weights is preserved by `bayesWeightUpdate`. -/
theorem bayesWeightUpdate_pos {n : ℕ} (hn : 2 ≤ n) {τ ε : ℝ} (hε0 : 0 < ε)
    (hεl : ε < τ) (hεr : ε < 1 - τ) {w : Fin (n - 1) → ℝ}
    (hwpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1) (flip : Bool) :
    ∀ x, 0 < bayesWeightUpdate τ ε w (getIntervalFromQuantile hn w (bacOptQ τ ε)) flip x := by
  have hq := bacOptQ_mem_Ioo (by linarith) (by linarith) hε0 hεl hεr
  have hspec := getIntervalFromQuantile_spec hn hsum hq.1 hq.2
  set j := getIntervalFromQuantile hn w (bacOptQ τ ε)
  have hd0 := dFactor_pos hε0 hεl hεr flip false
  have hd1 := dFactor_pos hε0 hεl hεr flip true
  intro x
  dsimp only [bayesWeightUpdate]
  split_ifs
  · exact mul_pos (hwpos x) hd0
  · have h1 : 0 < bacOptQ τ ε - prefixWeight w j.1 := sub_pos.2 hspec.1
    have h2 : 0 ≤ prefixWeight w (j.1 + 1) - bacOptQ τ ε := sub_nonneg.2 hspec.2
    nlinarith
  · exact mul_pos (hwpos x) hd1

/-- Total weight `1` is preserved by `bayesWeightUpdate`. -/
theorem sum_bayesWeightUpdate {n : ℕ} {τ ε : ℝ} (hε0 : 0 < ε)
    {w : Fin (n - 1) → ℝ} (hsum : ∑ x, w x = 1) (j : Fin (n - 1)) (flip : Bool) :
    ∑ x : Fin (n - 1), bayesWeightUpdate τ ε w j flip x = 1 := by
  classical
  set q := bacOptQ τ ε
  set d0 := dFactor τ ε flip false
  set d1 := dFactor τ ε flip true
  have hright : ∑ x : Fin (n - 1), (if j.1 < x.1 then w x else 0) =
      1 - prefixWeight w (j.1 + 1) := by
    rw [← hsum, prefixWeight, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : j.1 < x.1
    · have h2 : ¬ (x.1 < j.1 + 1) := by omega
      simp [h, h2]
    · have h2 : x.1 < j.1 + 1 := by omega
      simp [h, h2]
  have hsplit : ∀ x : Fin (n - 1), bayesWeightUpdate τ ε w j flip x =
      (if x.1 < j.1 then w x else 0) * d0 +
      (if x = j then d0 * (q - prefixWeight w j.1) + d1 * (prefixWeight w (j.1 + 1) - q) else 0) +
      (if j.1 < x.1 then w x else 0) * d1 := by
    intro x
    dsimp only [bayesWeightUpdate]
    by_cases hlt : x.1 < j.1
    · have hne : x ≠ j := fun h => by subst h; omega
      have hnot : ¬ (j.1 < x.1) := by omega
      simp [hlt, hne, hnot, d0, d1]
    · by_cases heq : x.1 = j.1
      · have hxeq : x = j := Fin.ext heq
        simp [hxeq, d0, d1, q]
      · have hgt : j.1 < x.1 := by omega
        have hne : x ≠ j := fun h => heq (congrArg Fin.val h)
        simp [hlt, heq, hne, hgt, d0, d1]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hmid : ∑ x : Fin (n - 1), (if x = j then
      d0 * (q - prefixWeight w j.1) + d1 * (prefixWeight w (j.1 + 1) - q) else 0) =
      d0 * (q - prefixWeight w j.1) + d1 * (prefixWeight w (j.1 + 1) - q) := by simp
  rw [hmid]
  change prefixWeight w j.1 * d0 +
      (d0 * (q - prefixWeight w j.1) + d1 * (prefixWeight w (j.1 + 1) - q)) +
      (∑ x : Fin (n - 1), if j.1 < x.1 then w x else 0) * d1 = 1
  rw [hright]
  have hnorm := dFactor_weighted_sum_eq_one (τ := τ) hε0 flip
  dsimp only [q, d0, d1]
  linarith

/-- Algorithm 1 is the `τ = 1 / 2` specialization of Algorithm 2: intervals left of `j` scale by
`1 + 2ε` on heads and `1 - 2ε` on tails, intervals right of `j` scale oppositely, and the new
weights sum to `1`. -/
theorem bayesLearn_half_update {n : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    {w : Fin (n - 1) → ℝ} (hsum : ∑ x, w x = 1) (j : Fin (n - 1)) (flip : Bool) :
    (∀ x : Fin (n - 1), x.1 < j.1 →
      bayesWeightUpdate (1 / 2) ε w j flip x = w x * (if flip then 1 + 2 * ε else 1 - 2 * ε)) ∧
    (∀ x : Fin (n - 1), j.1 < x.1 →
      bayesWeightUpdate (1 / 2) ε w j flip x = w x * (if flip then 1 - 2 * ε else 1 + 2 * ε)) ∧
    ∑ x : Fin (n - 1), bayesWeightUpdate (1 / 2) ε w j flip x = 1 := by
  refine ⟨?_, ?_, sum_bayesWeightUpdate hε0 hsum j flip⟩
  · intro x hx
    simp only [bayesWeightUpdate, hx, ↓reduceIte, dFactor_half hε0]
    cases flip <;> simp
  · intro x hx
    have h1 : ¬ (x.1 < j.1) := by omega
    have h2 : ¬ (x.1 = j.1) := by omega
    simp only [bayesWeightUpdate, h1, h2, ↓reduceIte, dFactor_half hε0]
    cases flip <;> simp

theorem depth_bayesLearnAux {n : ℕ} (hn : 2 ≤ n) (τ ε : ℝ) :
    ∀ (m : ℕ) (w : Fin (n - 1) → ℝ) (acc : List (Fin (n - 1))),
      (bayesLearnAux hn τ ε m w acc).depth = m
  | 0, _, _ => by simp [bayesLearnAux]
  | m + 1, w, acc => by
    simp only [bayesLearnAux, QueryTree.depth_query, depth_bayesLearnAux hn τ ε m, max_self]
    omega

theorem depth_bayesLearnTree {n : ℕ} (hn : 2 ≤ n) (τ ε : ℝ) (M : ℕ) :
    (bayesLearnTree hn τ ε M).depth = M :=
  depth_bayesLearnAux hn τ ε M uniformWeight []

theorem mem_support_bayesLearnAux_length {n : ℕ} (hn : 2 ≤ n) (τ ε : ℝ) (p : Fin n → I) :
    ∀ (m : ℕ) (w : Fin (n - 1) → ℝ) (acc : List (Fin (n - 1))) {z : List (Fin (n - 1)) × ℕ},
      z ∈ ((bayesLearnAux hn τ ε m w acc).runWithCount p).support →
        z.1.length = acc.length + m
  | 0, _, acc, z, hz => by
    rw [bayesLearnAux, QueryTree.runWithCount_done, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp
  | m + 1, w, acc, z, hz => by
    rw [bayesLearnAux, QueryTree.runWithCount_query, PMF.mem_support_bind_iff] at hz
    rcases hz with ⟨b, _, hb⟩
    rw [PMF.mem_support_map_iff] at hb
    rcases hb with ⟨z0, hz0, rfl⟩
    cases b
    · have h := mem_support_bayesLearnAux_length hn τ ε p m _ _ (by simpa using hz0)
      simp only [List.length_cons] at h
      dsimp only
      omega
    · have h := mem_support_bayesLearnAux_length hn τ ε p m _ _ (by simpa using hz0)
      simp only [List.length_cons] at h
      dsimp only
      omega

theorem mem_support_bayesLearnTree_length {n : ℕ} (hn : 2 ≤ n) (τ ε : ℝ) (p : Fin n → I)
    (M : ℕ) {z : List (Fin (n - 1)) × ℕ}
    (hz : z ∈ ((bayesLearnTree hn τ ε M).runWithCount p).support) :
    z.1.length = M := by
  simpa using mem_support_bayesLearnAux_length hn τ ε p M uniformWeight [] hz

/-! ### Lemma `Martingale` and One-Step Clamped Bennett MGF Bound -/

private theorem tau_good_loss_bound {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    -5 * bacCapacity τ ε ≤
      τ * Real.logb 2 (dFactor τ ε true false) + (1 - τ) * Real.logb 2 (dFactor τ ε false false) ∧
    -5 * bacCapacity τ ε ≤
      τ * Real.logb 2 (dFactor τ ε true true) + (1 - τ) * Real.logb 2 (dFactor τ ε false true) := by
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : ε ≤ (1 - τ) / 2 :=
    hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hcaplo := bacCapacity_lower_bound hτ0 hτ1 hε0 hε
  have hlog2 : Real.log 2 < 5 / 6 := log_two_lt_five_sixths
  have hpos : 0 < τ * (1 - τ) := mul_pos hτ0 (sub_pos.2 hτ1)
  have hfive : 3 * ε ^ 2 / (τ * (1 - τ)) ≤ 5 * bacCapacity τ ε := by
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hmul : 6 * Real.log 2 * (ε ^ 2 / (2 * Real.log 2 * τ * (1 - τ))) =
        3 * ε ^ 2 / (τ * (1 - τ)) := by field_simp [hl2, hpos.ne']; ring
    have hle1 : 3 * ε ^ 2 / (τ * (1 - τ)) ≤ 6 * Real.log 2 * bacCapacity τ ε := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left hcaplo (by positivity)
    nlinarith [bacCapacity_pos hτ0 hτ1 hε0 hε]
  constructor
  · have hkl := bacCapacity_eq_kl_high hτ0 hε0 (by linarith)
    have hrg := logb_d10_sub_logb_d00_le hτ0 hτ1 hε0 hε
    have hid : τ * Real.logb 2 (dFactor τ ε true false) +
        (1 - τ) * Real.logb 2 (dFactor τ ε false false) =
        bacCapacity τ ε - ε * (Real.logb 2 (dFactor τ ε true false) -
          Real.logb 2 (dFactor τ ε false false)) := by rw [hkl]; ring
    rw [hid]
    have hmul := mul_le_mul_of_nonneg_left hrg hε0.le
    have hcap_pos := bacCapacity_pos hτ0 hτ1 hε0 hε
    linarith [show ε * (3 * ε / (τ * (1 - τ))) = 3 * ε ^ 2 / (τ * (1 - τ)) by ring]
  · have hkl := bacCapacity_eq_kl_low hτ1 hε0 (by linarith)
    have hrg := logb_d01_sub_logb_d11_le hτ0 hτ1 hε0 hε
    have hid : τ * Real.logb 2 (dFactor τ ε true true) +
        (1 - τ) * Real.logb 2 (dFactor τ ε false true) =
        bacCapacity τ ε - ε * (Real.logb 2 (dFactor τ ε false true) -
          Real.logb 2 (dFactor τ ε true true)) := by rw [hkl]; ring
    rw [hid]
    have hmul := mul_le_mul_of_nonneg_left hrg hε0.le
    have hcap_pos := bacCapacity_pos hτ0 hτ1 hε0 hε
    linarith [show ε * (3 * ε / (τ * (1 - τ))) = 3 * ε ^ 2 / (τ * (1 - τ)) by ring]

/-- Single-step potential change `Φ(w', j :: L) - Φ(w, L)` on flip outcome `flip`. -/
private noncomputable def stepDelta {n : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ)
    (ε γ : ℝ) (a : Fin (n - 1)) (w : Fin (n - 1) → ℝ) (j : Fin (n - 1)) (flip : Bool) : ℝ := by
  classical
  exact Real.logb 2 (bayesWeightUpdate τ ε w j flip a / w a) +
    6 * bacCapacity τ ε * ((if IsGoodInterval inst.probs τ ε j then (1 : ℝ) else 0) - γ)

private theorem potential_step_eq {n : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ)
    {ε γ : ℝ} (hε0 : 0 < ε) (hεl : ε < τ) (hεr : ε < 1 - τ)
    (a : Fin (n - 1)) {w : Fin (n - 1) → ℝ} (hwpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (L : List (Fin (n - 1))) (flip : Bool) :
    let j := getIntervalFromQuantile inst.hn w (bacOptQ τ ε)
    bayesPotential inst.probs τ ε γ a (bayesWeightUpdate τ ε w j flip) (j :: L) -
      bayesPotential inst.probs τ ε γ a w L =
      stepDelta inst ε γ a w j flip := by
  classical
  set j := getIntervalFromQuantile inst.hn w (bacOptQ τ ε)
  have hw'pos := bayesWeightUpdate_pos inst.hn hε0 hεl hεr hwpos hsum flip a
  simp only [bayesPotential, stepDelta, goodCount, List.countP_cons, List.length_cons]
  rw [Real.logb_div hw'pos.ne' (hwpos a).ne']
  by_cases hg : IsGoodInterval inst.probs τ ε j <;> simp [hg] <;> ring

/-- Strict margin bounds `ε < τ` and `ε < 1 - τ` from `ε ≤ min(τ, 1 - τ) / 2`. -/
private theorem eps_lt_tau_and_one_sub {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hε : ε ≤ min τ (1 - τ) / 2) : ε < τ ∧ ε < 1 - τ := by
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : ε ≤ (1 - τ) / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  exact ⟨by linarith, by linarith⟩

/-- Convex-combination arithmetic for the split interval `j = a` in `stepDelta_clamped`. -/
private theorem split_interval_bounds {τ ε k : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) (hk0 : 0 < k) (hk1 : k ≤ 1) :
    let r1 := k * dFactor τ ε true false + (1 - k) * dFactor τ ε true true
    let r0 := k * dFactor τ ε false false + (1 - k) * dFactor τ ε false true
    0 < r1 ∧ 0 < r0 ∧
    |Real.logb 2 r1 - Real.logb 2 r0| ≤ 3 * ε / (τ * (1 - τ)) ∧
    -5 * bacCapacity τ ε ≤ τ * Real.logb 2 r1 + (1 - τ) * Real.logb 2 r0 := by
  obtain ⟨hεl, hεr⟩ := eps_lt_tau_and_one_sub hτ0 hτ1 hε
  have hord := dFactor_ordering hτ0 hτ1 hε0 hεl hεr
  have hdpos := fun f r => dFactor_pos hε0 hεl hεr f r
  have hloss := tau_good_loss_bound hτ0 hτ1 hε0 hε
  have hrg1 := logb_d10_sub_logb_d00_le hτ0 hτ1 hε0 hε
  have hrg2 := logb_d01_sub_logb_d11_le hτ0 hτ1 hε0 hε
  set r1 := k * dFactor τ ε true false + (1 - k) * dFactor τ ε true true
  set r0 := k * dFactor τ ε false false + (1 - k) * dFactor τ ε false true
  have h1mk : 0 ≤ 1 - k := sub_nonneg.2 hk1
  have hr1_pos : 0 < r1 :=
    add_pos_of_pos_of_nonneg (mul_pos hk0 (hdpos true false)) (mul_nonneg h1mk (hdpos true true).le)
  have hr0_pos : 0 < r0 :=
    add_pos_of_pos_of_nonneg (mul_pos hk0 (hdpos false false))
      (mul_nonneg h1mk (hdpos false true).le)
  have hr1_hi : r1 ≤ dFactor τ ε true false := by
    have hlt : dFactor τ ε true true ≤ dFactor τ ε true false := hord.2.2.1.le.trans hord.2.2.2.le
    calc r1 ≤ k * dFactor τ ε true false + (1 - k) * dFactor τ ε true false :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hlt h1mk)
      _ = dFactor τ ε true false := by ring
  have hr1_lo : dFactor τ ε true true ≤ r1 := by
    have hlt : dFactor τ ε true true ≤ dFactor τ ε true false := hord.2.2.1.le.trans hord.2.2.2.le
    calc dFactor τ ε true true
        = k * dFactor τ ε true true + (1 - k) * dFactor τ ε true true := by ring
      _ ≤ r1 := add_le_add (mul_le_mul_of_nonneg_left hlt hk0.le) le_rfl
  have hr0_lo : dFactor τ ε false false ≤ r0 := by
    have hlt : dFactor τ ε false false ≤ dFactor τ ε false true := hord.1.le.trans hord.2.1.le
    calc dFactor τ ε false false
        = k * dFactor τ ε false false + (1 - k) * dFactor τ ε false false := by ring
      _ ≤ r0 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hlt h1mk)
  have hr0_hi : r0 ≤ dFactor τ ε false true := by
    have hlt : dFactor τ ε false false ≤ dFactor τ ε false true := hord.1.le.trans hord.2.1.le
    calc r0 ≤ k * dFactor τ ε false true + (1 - k) * dFactor τ ε false true :=
          add_le_add (mul_le_mul_of_nonneg_left hlt hk0.le) le_rfl
      _ = dFactor τ ε false true := by ring
  have habs : |Real.logb 2 r1 - Real.logb 2 r0| ≤ 3 * ε / (τ * (1 - τ)) := by
    rw [abs_le]
    have hl1 := Real.logb_le_logb_of_le one_lt_two hr1_pos hr1_hi
    have hl2 := Real.logb_le_logb_of_le one_lt_two (hdpos false false) hr0_lo
    have hl3 := Real.logb_le_logb_of_le one_lt_two (hdpos true true) hr1_lo
    have hl4 := Real.logb_le_logb_of_le one_lt_two hr0_pos hr0_hi
    constructor <;> linarith
  have hconc : -5 * bacCapacity τ ε ≤ τ * Real.logb 2 r1 + (1 - τ) * Real.logb 2 r0 := by
    have hlog_conc : ∀ a b : ℝ, 0 < a → 0 < b →
        k * Real.log a + (1 - k) * Real.log b ≤ Real.log (k * a + (1 - k) * b) := by
      intro a b ha hb
      set r := k * a + (1 - k) * b
      have hr : 0 < r := add_pos_of_pos_of_nonneg (mul_pos hk0 ha) (mul_nonneg h1mk hb.le)
      have h1 := Real.log_le_sub_one_of_pos (div_pos ha hr)
      have h2 := Real.log_le_sub_one_of_pos (div_pos hb hr)
      rw [Real.log_div ha.ne' hr.ne'] at h1
      rw [Real.log_div hb.ne' hr.ne'] at h2
      have hcomb : k * (Real.log a - Real.log r) + (1 - k) * (Real.log b - Real.log r) ≤
          k * (a / r - 1) + (1 - k) * (b / r - 1) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hk0.le) (mul_le_mul_of_nonneg_left h2 h1mk)
      have hzero : k * (a / r - 1) + (1 - k) * (b / r - 1) = 0 := by
        dsimp only [r]; field_simp [hr.ne']; ring
      linarith
    have hlog1 := hlog_conc _ _ (hdpos true false) (hdpos true true)
    have hlog0 := hlog_conc _ _ (hdpos false false) (hdpos false true)
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hb1 : k * Real.logb 2 (dFactor τ ε true false) +
        (1 - k) * Real.logb 2 (dFactor τ ε true true) ≤ Real.logb 2 r1 := by
      simp only [Real.logb]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hlog1 hl2.le
    have hb0 : k * Real.logb 2 (dFactor τ ε false false) +
        (1 - k) * Real.logb 2 (dFactor τ ε false true) ≤ Real.logb 2 r0 := by
      simp only [Real.logb]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hlog0 hl2.le
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hb1 hτ0.le)
      (mul_le_mul_of_nonneg_left hb0 (sub_pos.2 hτ1).le)
    have hlhs : k * (-5 * bacCapacity τ ε) + (1 - k) * (-5 * bacCapacity τ ε) ≤
        k * (τ * Real.logb 2 (dFactor τ ε true false) +
          (1 - τ) * Real.logb 2 (dFactor τ ε false false)) +
        (1 - k) * (τ * Real.logb 2 (dFactor τ ε true true) +
          (1 - τ) * Real.logb 2 (dFactor τ ε false true)) :=
      add_le_add (mul_le_mul_of_nonneg_left hloss.1 hk0.le)
        (mul_le_mul_of_nonneg_left hloss.2 h1mk)
    linarith
  exact ⟨hr1_pos, hr0_pos, habs, hconc⟩

/-- Core one-step clamping theorem: at every valid posterior state `w`, there exists a clamped coin
bias `pStar ∈ [τ - ε, τ + ε]` such that:
1. the true conditional expectation of `stepDelta` is at least the clamped expectation,
2. the clamped expectation is at least `(1 - 6γ) C_{τ, ε}`,
3. the true conditional MGF `E[exp(-s (Δ - g))]` is at most the clamped MGF for every `s ≥ 0`,
4. the step range `|Δ(true) - Δ(false)| ≤ 3ε / (τ(1 - τ)) ≤ 3`. -/
private theorem stepDelta_clamped {n : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ)
    {ε γ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    {a : Fin (n - 1)} (halo : (inst.probs ⟨a.1, by have := inst.hn; omega⟩ : ℝ) ≤ τ)
    (hahi : τ ≤ (inst.probs ⟨a.1 + 1, by have := inst.hn; omega⟩ : ℝ))
    {w : Fin (n - 1) → ℝ} (hwpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1) :
    let j := getIntervalFromQuantile inst.hn w (bacOptQ τ ε)
    let x := roundIntervalToCoin inst.hn w (bacOptQ τ ε) j
    let p : ℝ := (inst.probs x : ℝ)
    let u0 := stepDelta inst ε γ a w j false
    let u1 := stepDelta inst ε γ a w j true
    ∃ pStar : ℝ, pStar ∈ Set.Icc (τ - ε) (τ + ε) ∧
      (1 - 6 * γ) * bacCapacity τ ε ≤ pStar * u1 + (1 - pStar) * u0 ∧
      pStar * u1 + (1 - pStar) * u0 ≤ p * u1 + (1 - p) * u0 ∧
      (∀ s : ℝ, 0 ≤ s → p * Real.exp (-s * u1) + (1 - p) * Real.exp (-s * u0) ≤
        pStar * Real.exp (-s * u1) + (1 - pStar) * Real.exp (-s * u0)) ∧
      |u1 - u0| ≤ 3 * ε / (τ * (1 - τ)) := by
  classical
  obtain ⟨hεl, hεr⟩ := eps_lt_tau_and_one_sub hτ0 hτ1 hε
  have hq := bacOptQ_mem_Ioo hτ0 hτ1 hε0 hεl hεr
  have hspec := getIntervalFromQuantile_spec inst.hn hsum hq.1 hq.2
  have hord := dFactor_ordering hτ0 hτ1 hε0 hεl hεr
  have hdpos := fun f r => dFactor_pos hε0 hεl hεr f r
  have hloss := tau_good_loss_bound hτ0 hτ1 hε0 hε
  have hrg1 := logb_d10_sub_logb_d00_le hτ0 hτ1 hε0 hε
  have hrg2 := logb_d01_sub_logb_d11_le hτ0 hτ1 hε0 hε
  set q := bacOptQ τ ε
  set j := getIntervalFromQuantile inst.hn w q
  set x := roundIntervalToCoin inst.hn w q j
  set p : ℝ := (inst.probs x : ℝ)
  set u0 := stepDelta inst ε γ a w j false
  set u1 := stepDelta inst ε γ a w j true
  -- Helper: monotonicity of affine expectation and MGF
  have haff_ge : ∀ pS : ℝ, u0 ≤ u1 → pS ≤ p →
      (pS * u1 + (1 - pS) * u0 ≤ p * u1 + (1 - p) * u0) ∧
      (∀ s ≥ 0, p * Real.exp (-s * u1) + (1 - p) * Real.exp (-s * u0) ≤
        pS * Real.exp (-s * u1) + (1 - pS) * Real.exp (-s * u0)) := by
    intro pS hu hp
    refine ⟨by nlinarith, fun s hs => ?_⟩
    have hexp : Real.exp (-s * u1) ≤ Real.exp (-s * u0) := Real.exp_le_exp.2 (by nlinarith)
    nlinarith
  have haff_le : ∀ pS : ℝ, u1 ≤ u0 → p ≤ pS →
      (pS * u1 + (1 - pS) * u0 ≤ p * u1 + (1 - p) * u0) ∧
      (∀ s ≥ 0, p * Real.exp (-s * u1) + (1 - p) * Real.exp (-s * u0) ≤
        pS * Real.exp (-s * u1) + (1 - pS) * Real.exp (-s * u0)) := by
    intro pS hu hp
    refine ⟨by nlinarith, fun s hs => ?_⟩
    have hexp : Real.exp (-s * u0) ≤ Real.exp (-s * u1) := Real.exp_le_exp.2 (by nlinarith)
    nlinarith
  have hxj_lo : j.1 ≤ x.1 := by
    dsimp only [x, roundIntervalToCoin]; split_ifs <;> simp
  have hxj_hi : x.1 ≤ j.1 + 1 := by
    dsimp only [x, roundIntervalToCoin]; split_ifs <;> simp
  -- Case split on `a < j`, `j < a`, `a = j`
  rcases lt_trichotomy a.1 j.1 with haj | haj | hja
  · -- `a.1 < j.1`: left update factors `d_{1,0}` and `d_{0,0}`
    have hw_ratio : ∀ b, bayesWeightUpdate τ ε w j b a / w a = dFactor τ ε b false := by
      intro b
      simp only [bayesWeightUpdate, haj, ↓reduceIte]
      exact mul_div_cancel_left₀ _ (hwpos a).ne'
    have hu_diff : u1 - u0 = Real.logb 2 (dFactor τ ε true false) -
        Real.logb 2 (dFactor τ ε false false) := by
      simp only [u1, u0, stepDelta, hw_ratio]; ring
    have hu_le : u0 ≤ u1 := by
      have h1 : Real.logb 2 (dFactor τ ε false false) ≤ 0 :=
        Real.logb_nonpos one_lt_two (hdpos false false).le hord.1.le
      have h2 : 0 ≤ Real.logb 2 (dFactor τ ε true false) :=
        Real.logb_nonneg one_lt_two hord.2.2.2.le
      linarith
    have habs : |u1 - u0| ≤ 3 * ε / (τ * (1 - τ)) := by
      rw [abs_of_nonneg (sub_nonneg.2 hu_le), hu_diff]; exact hrg1
    by_cases hgood : IsGoodInterval inst.probs τ ε j
    · -- Good query with `a < j`: `p ≥ p_{a+1} ≥ τ`, clamp to `pStar = τ`
      have hx_ge : a.1 + 1 ≤ x.1 := by omega
      have hp_ge : τ ≤ p := hahi.trans (inst.mono (Fin.mk_le_mk.2 hx_ge))
      have hm := haff_ge τ hu_le hp_ge
      refine ⟨τ, ⟨by linarith, by linarith⟩, ?_, hm.1, hm.2, habs⟩
      have hexp_eq : τ * u1 + (1 - τ) * u0 =
          τ * Real.logb 2 (dFactor τ ε true false) +
          (1 - τ) * Real.logb 2 (dFactor τ ε false false) +
          6 * bacCapacity τ ε * (1 - γ) := by
        simp only [u1, u0, stepDelta, hw_ratio, hgood, ↓reduceIte]; ring
      linarith [hloss.1]
    · -- Bad query with `a < j`: `p ≥ p_j ≥ τ + ε`, clamp to `pStar = τ + ε`
      have hpj_ge : τ + ε ≤ (inst.probs ⟨j.1, by have := inst.hn; omega⟩ : ℝ) := by
        by_contra hlt
        push Not at hlt
        have hlt2 : τ - ε < (inst.probs ⟨j.1 + 1, by have := inst.hn; omega⟩ : ℝ) := by
          have hge : τ ≤ (inst.probs ⟨j.1 + 1, by have := inst.hn; omega⟩ : ℝ) :=
            hahi.trans (inst.mono (Fin.mk_le_mk.2 (by omega)))
          linarith
        exact hgood ((isGoodInterval_iff_of_mono inst.mono hε0 j).2 ⟨hlt, hlt2⟩)
      have hp_ge : τ + ε ≤ p := hpj_ge.trans (inst.mono (Fin.mk_le_mk.2 hxj_lo))
      have hm := haff_ge (τ + ε) hu_le hp_ge
      refine ⟨τ + ε, ⟨by linarith, le_rfl⟩, ?_, hm.1, hm.2, habs⟩
      have hexp_eq : (τ + ε) * u1 + (1 - (τ + ε)) * u0 =
          (τ + ε) * Real.logb 2 (dFactor τ ε true false) +
          (1 - τ - ε) * Real.logb 2 (dFactor τ ε false false) -
          6 * γ * bacCapacity τ ε := by
        simp only [u1, u0, stepDelta, hw_ratio, hgood, ↓reduceIte]; ring
      have hkl := bacCapacity_eq_kl_high hτ0 hε0 hεr
      linarith
  · -- `a.1 = j.1`: split interval `j = a`, which is ALWAYS good since `p_a ≤ τ ≤ p_{a+1}`!
    have hja_eq : j = a := Fin.ext haj.symm
    have hgood : IsGoodInterval inst.probs τ ε j := by
      rw [hja_eq, isGoodInterval_iff_of_mono inst.mono hε0]
      exact ⟨by linarith, by linarith⟩
    set k : ℝ := (q - prefixWeight w j.1) / w j
    have hwj_pos : 0 < w j := hwpos j
    have hk_gt : 0 < k := div_pos (sub_pos.2 hspec.1) hwj_pos
    have hk_le : k ≤ 1 := by
      rw [div_le_one hwj_pos]
      have hsub := prefixWeight_succ_sub w j
      linarith [hspec.2]
    have h1mk : 1 - k = (prefixWeight w (j.1 + 1) - q) / w j := by
      have hsub := prefixWeight_succ_sub w j
      dsimp only [k]
      field_simp [hwj_pos.ne']
      linarith
    have hw_ratio : ∀ b, bayesWeightUpdate τ ε w j b a / w a =
        k * dFactor τ ε b false + (1 - k) * dFactor τ ε b true := by
      intro b
      rw [← hja_eq]
      have hnot : ¬ (j.1 < j.1) := lt_irrefl _
      simp only [bayesWeightUpdate, hnot, ↓reduceIte]
      rw [h1mk]
      dsimp only [k]
      field_simp [hwj_pos.ne']
      ring
    set r1 := k * dFactor τ ε true false + (1 - k) * dFactor τ ε true true
    set r0 := k * dFactor τ ε false false + (1 - k) * dFactor τ ε false true
    obtain ⟨hr1_pos, hr0_pos, hr_abs, hconc_bound⟩ :=
      split_interval_bounds hτ0 hτ1 hε0 hε hk_gt hk_le
    have hnorm1 := dFactor_weighted_sum_eq_one (τ := τ) hε0 true
    have hnorm0 := dFactor_weighted_sum_eq_one (τ := τ) hε0 false
    have habs : |u1 - u0| ≤ 3 * ε / (τ * (1 - τ)) := by
      have hu_diff : u1 - u0 = Real.logb 2 r1 - Real.logb 2 r0 := by
        simp only [u1, u0, stepDelta, hw_ratio]; ring
      rw [hu_diff]; exact hr_abs
    have hbase : (1 - 6 * γ) * bacCapacity τ ε ≤ τ * u1 + (1 - τ) * u0 := by
      have hexp_eq : τ * u1 + (1 - τ) * u0 =
          τ * Real.logb 2 r1 + (1 - τ) * Real.logb 2 r0 + 6 * bacCapacity τ ε * (1 - γ) := by
        simp only [u1, u0, stepDelta, hw_ratio, hgood, ↓reduceIte]; ring
      linarith
    by_cases hkq : k ≤ q
    · -- `k ≤ q`: we flip coin `j = a`, so `p = p_a ≤ τ` and `r1 ≤ 1 ≤ r0`, hence `u1 ≤ u0`!
      have hx_eq : x = ⟨a.1, by have := inst.hn; omega⟩ := by
        dsimp only [x, roundIntervalToCoin]
        have hcond : (q - prefixWeight w j.1) / w j ≤ q := hkq
        simp only [hcond, ↓reduceIte]
        exact Fin.ext haj.symm
      have hp_le : p ≤ τ := by simpa [p, hx_eq] using halo
      have hr1_le : r1 ≤ 1 := by
        have hlt : 0 ≤ dFactor τ ε true false - dFactor τ ε true true := by
          linarith [hord.2.2.1, hord.2.2.2]
        have hdiff : q * dFactor τ ε true false + (1 - q) * dFactor τ ε true true - r1 =
            (q - k) * (dFactor τ ε true false - dFactor τ ε true true) := by dsimp [r1]; ring
        have : 0 ≤ (q - k) * (dFactor τ ε true false - dFactor τ ε true true) :=
          mul_nonneg (sub_nonneg.2 hkq) hlt
        linarith
      have hr0_ge : 1 ≤ r0 := by
        have hlt : 0 ≤ dFactor τ ε false true - dFactor τ ε false false := by
          linarith [hord.1, hord.2.1]
        have hdiff : r0 - (q * dFactor τ ε false false + (1 - q) * dFactor τ ε false true) =
            (q - k) * (dFactor τ ε false true - dFactor τ ε false false) := by dsimp [r0]; ring
        have : 0 ≤ (q - k) * (dFactor τ ε false true - dFactor τ ε false false) :=
          mul_nonneg (sub_nonneg.2 hkq) hlt
        linarith
      have hu_le : u1 ≤ u0 := by
        have h1 : Real.logb 2 r1 ≤ 0 := Real.logb_nonpos one_lt_two hr1_pos.le hr1_le
        have h2 : 0 ≤ Real.logb 2 r0 := Real.logb_nonneg one_lt_two hr0_ge
        simp only [u1, u0, stepDelta, hw_ratio]; linarith
      have hm := haff_le τ hu_le hp_le
      exact ⟨τ, ⟨by linarith, by linarith⟩, hbase, hm.1, hm.2, habs⟩
    · -- `k > q`: we flip coin `j + 1 = a + 1`, so `p = p_{a+1} ≥ τ` and `r0 ≤ 1 ≤ r1`, `u0 ≤ u1`!
      push Not at hkq
      have hx_eq : x = ⟨a.1 + 1, by have := inst.hn; omega⟩ := by
        dsimp only [x, roundIntervalToCoin]
        have hnot : ¬ ((q - prefixWeight w j.1) / w j ≤ q) := not_le.2 hkq
        simp only [hnot, ↓reduceIte]
        exact Fin.ext (by simp [haj])
      have hp_ge : τ ≤ p := by simpa [p, hx_eq] using hahi
      have hr1_ge : 1 ≤ r1 := by
        have hlt : 0 ≤ dFactor τ ε true false - dFactor τ ε true true := by
          linarith [hord.2.2.1, hord.2.2.2]
        have hdiff : r1 - (q * dFactor τ ε true false + (1 - q) * dFactor τ ε true true) =
            (k - q) * (dFactor τ ε true false - dFactor τ ε true true) := by dsimp [r1]; ring
        have : 0 ≤ (k - q) * (dFactor τ ε true false - dFactor τ ε true true) :=
          mul_nonneg (sub_nonneg.2 hkq.le) hlt
        linarith
      have hr0_le : r0 ≤ 1 := by
        have hlt : 0 ≤ dFactor τ ε false true - dFactor τ ε false false := by
          linarith [hord.1, hord.2.1]
        have hdiff : q * dFactor τ ε false false + (1 - q) * dFactor τ ε false true - r0 =
            (k - q) * (dFactor τ ε false true - dFactor τ ε false false) := by dsimp [r0]; ring
        have : 0 ≤ (k - q) * (dFactor τ ε false true - dFactor τ ε false false) :=
          mul_nonneg (sub_nonneg.2 hkq.le) hlt
        linarith
      have hu_le : u0 ≤ u1 := by
        have h1 : 0 ≤ Real.logb 2 r1 := Real.logb_nonneg one_lt_two hr1_ge
        have h2 : Real.logb 2 r0 ≤ 0 := Real.logb_nonpos one_lt_two hr0_pos.le hr0_le
        simp only [u1, u0, stepDelta, hw_ratio]; linarith
      have hm := haff_ge τ hu_le hp_ge
      exact ⟨τ, ⟨by linarith, by linarith⟩, hbase, hm.1, hm.2, habs⟩
  · -- `j.1 < a.1`: right update factors `d_{1,1}` and `d_{0,1}`
    have hw_ratio : ∀ b, bayesWeightUpdate τ ε w j b a / w a = dFactor τ ε b true := by
      intro b
      have h1 : ¬ (a.1 < j.1) := by omega
      have h2 : ¬ (a.1 = j.1) := by omega
      simp only [bayesWeightUpdate, h1, h2, ↓reduceIte]
      exact mul_div_cancel_left₀ _ (hwpos a).ne'
    have hu_diff : u0 - u1 = Real.logb 2 (dFactor τ ε false true) -
        Real.logb 2 (dFactor τ ε true true) := by
      simp only [u1, u0, stepDelta, hw_ratio]; ring
    have hu_le : u1 ≤ u0 := by
      have h1 : Real.logb 2 (dFactor τ ε true true) ≤ 0 :=
        Real.logb_nonpos one_lt_two (hdpos true true).le hord.2.2.1.le
      have h2 : 0 ≤ Real.logb 2 (dFactor τ ε false true) :=
        Real.logb_nonneg one_lt_two hord.2.1.le
      linarith
    have habs : |u1 - u0| ≤ 3 * ε / (τ * (1 - τ)) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu_le), hu_diff]; exact hrg2
    by_cases hgood : IsGoodInterval inst.probs τ ε j
    · -- Good query with `j < a`: `p ≤ p_a ≤ τ`, clamp to `pStar = τ`
      have hx_le : x.1 ≤ a.1 := by omega
      have hpx_le : (inst.probs x : ℝ) ≤ (inst.probs ⟨a.1, by have := inst.hn; omega⟩ : ℝ) :=
        inst.mono (show x ≤ ⟨a.1, by have := inst.hn; omega⟩ from hx_le)
      have hp_le : p ≤ τ := hpx_le.trans halo
      have hm := haff_le τ hu_le hp_le
      refine ⟨τ, ⟨by linarith, by linarith⟩, ?_, hm.1, hm.2, habs⟩
      have hexp_eq : τ * u1 + (1 - τ) * u0 =
          τ * Real.logb 2 (dFactor τ ε true true) +
          (1 - τ) * Real.logb 2 (dFactor τ ε false true) +
          6 * bacCapacity τ ε * (1 - γ) := by
        simp only [u1, u0, stepDelta, hw_ratio, hgood, ↓reduceIte]; ring
      linarith [hloss.2]
    · -- Bad query with `j < a`: `p ≤ p_{j+1} ≤ τ - ε`, clamp to `pStar = τ - ε`
      have hpj_le : (inst.probs ⟨j.1 + 1, by have := inst.hn; omega⟩ : ℝ) ≤ τ - ε := by
        by_contra hgt
        push Not at hgt
        have hlt1 : (inst.probs ⟨j.1, by have := inst.hn; omega⟩ : ℝ) < τ + ε := by
          have hle_p : (inst.probs ⟨j.1, by have := inst.hn; omega⟩ : ℝ) ≤
              (inst.probs ⟨a.1, by have := inst.hn; omega⟩ : ℝ) :=
            inst.mono (Fin.mk_le_mk.2 hja.le)
          linarith
        exact hgood ((isGoodInterval_iff_of_mono inst.mono hε0 j).2 ⟨hlt1, hgt⟩)
      have hpx_le : (inst.probs x : ℝ) ≤ (inst.probs ⟨j.1 + 1, by have := inst.hn; omega⟩ : ℝ) :=
        inst.mono (show x ≤ ⟨j.1 + 1, by have := inst.hn; omega⟩ from hxj_hi)
      have hp_le : p ≤ τ - ε := hpx_le.trans hpj_le
      have hm := haff_le (τ - ε) hu_le hp_le
      refine ⟨τ - ε, ⟨le_rfl, by linarith⟩, ?_, hm.1, hm.2, habs⟩
      have hexp_eq : (τ - ε) * u1 + (1 - (τ - ε)) * u0 =
          (τ - ε) * Real.logb 2 (dFactor τ ε true true) +
          (1 - τ + ε) * Real.logb 2 (dFactor τ ε false true) -
          6 * γ * bacCapacity τ ε := by
        simp only [u1, u0, stepDelta, hw_ratio, hgood, ↓reduceIte]; ring
      have hkl := bacCapacity_eq_kl_low hτ1 hε0 hεl
      linarith

/-- **Lemma `Martingale`** (Section 3.2): at every step of `BayesLearn`, the conditional expected
increase in the potential `Φ` is at least `(1 - 6γ) C_{τ, ε}`. -/
theorem expected_potential_step_ge {n : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ)
    {ε γ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    {a : Fin (n - 1)} (halo : (inst.probs ⟨a.1, by have := inst.hn; omega⟩ : ℝ) ≤ τ)
    (hahi : τ ≤ (inst.probs ⟨a.1 + 1, by have := inst.hn; omega⟩ : ℝ))
    {w : Fin (n - 1) → ℝ} (hwpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    (L : List (Fin (n - 1))) :
    let j := getIntervalFromQuantile inst.hn w (bacOptQ τ ε)
    let x := roundIntervalToCoin inst.hn w (bacOptQ τ ε) j
    (1 - 6 * γ) * bacCapacity τ ε ≤
      ∑ b : Bool, (coin (inst.probs x) b).toReal *
        (bayesPotential inst.probs τ ε γ a (bayesWeightUpdate τ ε w j b) (j :: L) -
          bayesPotential inst.probs τ ε γ a w L) := by
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : ε ≤ (1 - τ) / 2 :=
    hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  obtain ⟨pStar, _, hlo, hle, _, _⟩ :=
    stepDelta_clamped (γ := γ) inst hτ0 hτ1 hε0 hε halo hahi hwpos hsum
  simp only [Fintype.sum_bool, coin_apply_toReal, ↓reduceIte, Bool.false_eq_true]
  rw [potential_step_eq inst hε0 (by linarith) (by linarith) a hwpos hsum L true,
    potential_step_eq inst hε0 (by linarith) (by linarith) a hwpos hsum L false]
  exact hlo.trans hle

/-! ### Exponential Supermartingale Bound and Lemma `lem:keylemma` -/

private theorem one_step_mgf_le_bennett {n : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ)
    {ε γ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    {a : Fin (n - 1)} (halo : (inst.probs ⟨a.1, by have := inst.hn; omega⟩ : ℝ) ≤ τ)
    (hahi : τ ≤ (inst.probs ⟨a.1 + 1, by have := inst.hn; omega⟩ : ℝ))
    {w : Fin (n - 1) → ℝ} (hwpos : ∀ x, 0 < w x) (hsum : ∑ x, w x = 1)
    {s : ℝ} (hs : 0 ≤ s) :
    let j := getIntervalFromQuantile inst.hn w (bacOptQ τ ε)
    let x := roundIntervalToCoin inst.hn w (bacOptQ τ ε) j
    let g := (1 - 6 * γ) * bacCapacity τ ε
    let v0 := 34 * bacCapacity τ ε
    ∑ b : Bool, (coin (inst.probs x) b).toReal *
        Real.exp (-s * (stepDelta inst ε γ a w j b - g)) ≤
      Real.exp ((v0 / 3 ^ 2) * (Real.exp (3 * s) - 1 - 3 * s)) := by
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : ε ≤ (1 - τ) / 2 :=
    hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  obtain ⟨pStar, hpStar, hmean_ge, _, hmgf_le, hrange⟩ :=
    stepDelta_clamped (γ := γ) inst hτ0 hτ1 hε0 hε halo hahi hwpos hsum
  set j := getIntervalFromQuantile inst.hn w (bacOptQ τ ε)
  set x := roundIntervalToCoin inst.hn w (bacOptQ τ ε) j
  set g := (1 - 6 * γ) * bacCapacity τ ε
  set v0 := 34 * bacCapacity τ ε
  set u0 := stepDelta inst ε γ a w j false
  set u1 := stepDelta inst ε γ a w j true
  have hpStarI : pStar ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hpStar.1], by linarith [hpStar.2]⟩
  let qStar : PMF Bool := coin ⟨pStar, hpStarI⟩
  let f : Bool → ℝ := fun b => if b then -u1 else -u0
  set μ : ℝ := ∑ b : Bool, (qStar b).toReal * f b
  have hμ_eq : μ = -(pStar * u1 + (1 - pStar) * u0) := by
    simp only [μ, Fintype.sum_bool, qStar, coin_apply_toReal, f, ↓reduceIte, Bool.false_eq_true]
    ring
  have hdiff_le_3 : |u1 - u0| ≤ 3 :=
    hrange.trans (by
      have := eps_div_tau_mul_one_sub_tau_le_one hτ0 hτ1 hε
      linarith [show 3 * ε / (τ * (1 - τ)) = 3 * (ε / (τ * (1 - τ))) by ring])
  have hupper : ∀ b ∈ qStar.support, f b - μ ≤ 3 := by
    intro b _
    rw [hμ_eq]
    cases b
    · have : f false - (-(pStar * u1 + (1 - pStar) * u0)) = pStar * (u1 - u0) := by
        simp only [f, Bool.false_eq_true, ↓reduceIte]; ring
      rw [this]
      have hab := abs_le.1 hdiff_le_3
      nlinarith [hpStarI.1, hpStarI.2]
    · have : f true - (-(pStar * u1 + (1 - pStar) * u0)) = (1 - pStar) * (u0 - u1) := by
        simp only [f, ↓reduceIte]; ring
      rw [this]
      have hab := abs_le.1 hdiff_le_3
      nlinarith [hpStarI.1, hpStarI.2]
  have hvar : ∑ b : Bool, (qStar b).toReal * (f b - μ) ^ 2 ≤ v0 := by
    have hvar_eq : ∑ b : Bool, (qStar b).toReal * (f b - μ) ^ 2 =
        pStar * (1 - pStar) * (u1 - u0) ^ 2 := by
      simp only [Fintype.sum_bool, qStar, coin_apply_toReal, f, hμ_eq, ↓reduceIte,
        Bool.false_eq_true]
      ring
    rw [hvar_eq]
    have hp_prod : pStar * (1 - pStar) ≤ (9 / 4 : ℝ) * (τ * (1 - τ)) := by
      have ha : pStar ≤ (3 / 2) * τ := by linarith [hpStar.2]
      have hb : 1 - pStar ≤ (3 / 2) * (1 - τ) := by linarith [hpStar.1]
      nlinarith [hpStarI.1, hpStarI.2]
    have hsq : (u1 - u0) ^ 2 ≤ (3 * ε / (τ * (1 - τ))) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hrange 2
    have hden : 0 < τ * (1 - τ) := mul_pos hτ0 (sub_pos.2 hτ1)
    have hstep1 : pStar * (1 - pStar) * (u1 - u0) ^ 2 ≤
        (81 / 4 : ℝ) * (ε ^ 2 / (τ * (1 - τ))) := by
      calc pStar * (1 - pStar) * (u1 - u0) ^ 2
          ≤ (9 / 4 : ℝ) * (τ * (1 - τ)) * (3 * ε / (τ * (1 - τ))) ^ 2 :=
            mul_le_mul hp_prod hsq (sq_nonneg _) (by positivity)
        _ = (81 / 4 : ℝ) * (ε ^ 2 / (τ * (1 - τ))) := by field_simp [hden.ne']; ring
    have hcaplo := bacCapacity_lower_bound hτ0 hτ1 hε0 hε
    have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hl2_lt : Real.log 2 < 5 / 6 := log_two_lt_five_sixths
    have hcap_eq : 2 * Real.log 2 * (ε ^ 2 / (2 * Real.log 2 * τ * (1 - τ))) =
        ε ^ 2 / (τ * (1 - τ)) := by field_simp [hl2_pos.ne', hden.ne']
    have hle2 : ε ^ 2 / (τ * (1 - τ)) ≤ 2 * Real.log 2 * bacCapacity τ ε := by
      rw [← hcap_eq]; exact mul_le_mul_of_nonneg_left hcaplo (by positivity)
    have hcpos := bacCapacity_pos hτ0 hτ1 hε0 hε
    dsimp only [v0]
    nlinarith
  have hben := sum_mul_exp_sub_mean_le_bennett qStar f (b := 3) (v := v0) (by norm_num)
    hupper hvar hs
  have hclamp : ∑ b : Bool, (coin (inst.probs x) b).toReal *
        Real.exp (-s * (stepDelta inst ε γ a w j b - g)) ≤
      Real.exp (s * (g + μ)) * ∑ b : Bool, (qStar b).toReal * Real.exp (s * (f b - μ)) := by
    simp only [Fintype.sum_bool, coin_apply_toReal, ↓reduceIte, Bool.false_eq_true, qStar, f]
    have hrew : ∀ u : ℝ, Real.exp (-s * (u - g)) = Real.exp (s * g) * Real.exp (-s * u) :=
      fun u => by rw [← Real.exp_add]; congr 1; ring
    have hrew2 : ∀ u : ℝ, Real.exp (s * (g + μ)) * Real.exp (s * (-u - μ)) =
        Real.exp (s * g) * Real.exp (-s * u) :=
      fun u => by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hrew u1, hrew u0, mul_add]
    have h1eq : Real.exp (s * (g + μ)) * (pStar * Real.exp (s * (-u1 - μ))) =
        Real.exp (s * g) * (pStar * Real.exp (-s * u1)) := by
      calc _ = pStar * (Real.exp (s * (g + μ)) * Real.exp (s * (-u1 - μ))) := by ring
        _ = pStar * (Real.exp (s * g) * Real.exp (-s * u1)) := by rw [hrew2]
        _ = _ := by ring
    have h2eq : Real.exp (s * (g + μ)) * ((1 - pStar) * Real.exp (s * (-u0 - μ))) =
        Real.exp (s * g) * ((1 - pStar) * Real.exp (-s * u0)) := by
      calc _ = (1 - pStar) * (Real.exp (s * (g + μ)) * Real.exp (s * (-u0 - μ))) := by ring
        _ = (1 - pStar) * (Real.exp (s * g) * Real.exp (-s * u0)) := by rw [hrew2]
        _ = _ := by ring
    rw [h1eq, h2eq, ← mul_add]
    have hlhs : (inst.probs x : ℝ) * (Real.exp (s * g) * Real.exp (-s * u1)) +
        (1 - (inst.probs x : ℝ)) * (Real.exp (s * g) * Real.exp (-s * u0)) =
        Real.exp (s * g) * ((inst.probs x : ℝ) * Real.exp (-s * u1) +
          (1 - (inst.probs x : ℝ)) * Real.exp (-s * u0)) := by ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left (hmgf_le s hs) (Real.exp_pos _).le
  have hexp_le1 : Real.exp (s * (g + μ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : g + μ ≤ 0 := by rw [hμ_eq]; linarith
    nlinarith
  have hsum_nn : 0 ≤ ∑ b : Bool, (qStar b).toReal * Real.exp (s * (f b - μ)) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  calc ∑ b : Bool, (coin (inst.probs x) b).toReal *
        Real.exp (-s * (stepDelta inst ε γ a w j b - g))
      ≤ Real.exp (s * (g + μ)) * ∑ b : Bool, (qStar b).toReal * Real.exp (s * (f b - μ)) := hclamp
    _ ≤ 1 * ∑ b : Bool, (qStar b).toReal * Real.exp (s * (f b - μ)) :=
        mul_le_mul_of_nonneg_right hexp_le1 hsum_nn
    _ = ∑ b : Bool, (qStar b).toReal * Real.exp (s * (f b - μ)) := one_mul _
    _ ≤ Real.exp ((v0 / 3 ^ 2) * (Real.exp (3 * s) - 1 - 3 * s)) := by
        rw [mul_comm 3 s]
        exact hben

/-- Exact expected-MGF inequality for the final potential term
`T(L) = 6 C_{τ, ε} (goodCount(L) - γ |L|)` along `bayesLearnAux`. -/
private theorem bayesLearnAux_tsum_exp_le {n : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ)
    {ε γ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    {a : Fin (n - 1)} (halo : (inst.probs ⟨a.1, by have := inst.hn; omega⟩ : ℝ) ≤ τ)
    (hahi : τ ≤ (inst.probs ⟨a.1 + 1, by have := inst.hn; omega⟩ : ℝ))
    {s : ℝ} (hs : 0 ≤ s) :
    ∀ (m : ℕ) (w : Fin (n - 1) → ℝ) (_hwpos : ∀ x, 0 < w x) (_hsum : ∑ x, w x = 1)
      (acc : List (Fin (n - 1))),
      let g := (1 - 6 * γ) * bacCapacity τ ε
      let v0 := 34 * bacCapacity τ ε
      let cap := (v0 / 3 ^ 2) * (Real.exp (3 * s) - 1 - 3 * s)
      ∑' z : List (Fin (n - 1)) × ℕ,
        (((bayesLearnAux inst.hn τ ε m w acc).runWithCount inst.probs) z).toReal *
          Real.exp (-s * (6 * bacCapacity τ ε *
            ((goodCount inst.probs τ ε z.1 : ℝ) - γ * (z.1.length : ℝ)) -
            bayesPotential inst.probs τ ε γ a w acc - (m : ℝ) * g)) ≤
        Real.exp ((m : ℝ) * cap) := by
  obtain ⟨hεl, hεr⟩ := eps_lt_tau_and_one_sub hτ0 hτ1 hε
  intro m
  induction m with
  | zero =>
    intro w hwpos hsum acc
    dsimp only
    rw [bayesLearnAux, QueryTree.runWithCount_done]
    rw [tsum_eq_single (acc.reverse, 0) (fun z hz => by simp [PMF.pure_apply, hz])]
    simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, Nat.cast_zero, zero_mul,
      sub_zero, Real.exp_zero]
    rw [Real.exp_le_one_iff]
    have hwa_le : w a ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun x _ => (hwpos x).le) (Finset.mem_univ a)
    have hlog_nonpos : Real.logb 2 (w a) ≤ 0 := Real.logb_nonpos one_lt_two (hwpos a).le hwa_le
    have hgc_rev : goodCount inst.probs τ ε acc.reverse = goodCount inst.probs τ ε acc := by
      classical
      simp [goodCount, List.countP_reverse]
    simp only [bayesPotential, hgc_rev, List.length_reverse]
    nlinarith
  | succ m ih =>
    intro w hwpos hsum acc
    dsimp only
    set q := bacOptQ τ ε
    set j := getIntervalFromQuantile inst.hn w q
    set x := roundIntervalToCoin inst.hn w q j
    set g := (1 - 6 * γ) * bacCapacity τ ε
    set v0 := 34 * bacCapacity τ ε
    set cap := (v0 / 3 ^ 2) * (Real.exp (3 * s) - 1 - 3 * s)
    let T (z : List (Fin (n - 1)) × ℕ) : ℝ :=
      6 * bacCapacity τ ε * ((goodCount inst.probs τ ε z.1 : ℝ) - γ * (z.1.length : ℝ))
    let F (b : Bool) : ℝ :=
      ∑' z, (((bayesLearnAux inst.hn τ ε m (bayesWeightUpdate τ ε w j b) (j :: acc)).runWithCount
          inst.probs) z).toReal *
        Real.exp (-s * (T z - bayesPotential inst.probs τ ε γ a w acc - ((m + 1 : ℕ) : ℝ) * g))
    have hstep_sum :
        ∑' z : List (Fin (n - 1)) × ℕ,
          (((bayesLearnAux inst.hn τ ε (m + 1) w acc).runWithCount inst.probs) z).toReal *
            Real.exp (-s * (T z - bayesPotential inst.probs τ ε γ a w acc -
              ((m + 1 : ℕ) : ℝ) * g)) =
        ∑ b : Bool, (coin (inst.probs x) b).toReal * F b := by
      let μ := (bayesLearnAux inst.hn τ ε (m + 1) w acc).runWithCount inst.probs
      let μb : Bool → PMF (List (Fin (n - 1)) × ℕ) := fun b =>
        (bayesLearnAux inst.hn τ ε m (bayesWeightUpdate τ ε w j b) (j :: acc)).runWithCount
          inst.probs
      have hfin : μ.support.Finite :=
        QueryTree.support_runWithCount_finite inst.probs _
      have hfin0 : (μb false).support.Finite := QueryTree.support_runWithCount_finite inst.probs _
      have hfin1 : (μb true).support.Finite := QueryTree.support_runWithCount_finite inst.probs _
      let S := hfin.toFinset ∪
        (hfin0.image (fun z : List (Fin (n - 1)) × ℕ => (z.1, z.2 + 1))).toFinset ∪
        (hfin1.image (fun z : List (Fin (n - 1)) × ℕ => (z.1, z.2 + 1))).toFinset
      have hlhs : ∑' z, (μ z).toReal *
            Real.exp (-s * (T z - bayesPotential inst.probs τ ε γ a w acc -
              ((m + 1 : ℕ) : ℝ) * g)) =
          ∑ z ∈ S, (μ z).toReal *
            Real.exp (-s * (T z - bayesPotential inst.probs τ ε γ a w acc -
              ((m + 1 : ℕ) : ℝ) * g)) := by
        refine tsum_eq_sum fun z hz => ?_
        have hnot : z ∉ μ.support := fun hm =>
          hz (Finset.mem_union_left _ (Finset.mem_union_left _ (hfin.mem_toFinset.2 hm)))
        rw [(μ.apply_eq_zero_iff z).2 hnot, ENNReal.toReal_zero, zero_mul]
      have hμ_apply : ∀ z, (μ z).toReal =
          ∑ b : Bool, (coin (inst.probs x) b).toReal *
            (((μb b).map fun w => (w.1, w.2 + 1)) z).toReal := by
        intro z
        have hqeq : μ = (coin (inst.probs x)).bind fun b =>
            (μb b).map fun w => (w.1, w.2 + 1) := by
          simp only [μ, bayesLearnAux, QueryTree.runWithCount_query, μb, x, j, q]
          congr 1; funext b; cases b <;> rfl
        rw [hqeq, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool,
          ENNReal.toReal_add
            (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
            (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul]
      rw [hlhs]
      simp_rw [hμ_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      have hmap_sum : ∑ z ∈ S, (((μb b).map fun w => (w.1, w.2 + 1)) z).toReal *
            Real.exp (-s * (T z - bayesPotential inst.probs τ ε γ a w acc -
              ((m + 1 : ℕ) : ℝ) * g)) =
          ∑' z, (((μb b).map fun w => (w.1, w.2 + 1)) z).toReal *
            Real.exp (-s * (T z - bayesPotential inst.probs τ ε γ a w acc -
              ((m + 1 : ℕ) : ℝ) * g)) := by
        refine (tsum_eq_sum fun z hz => ?_).symm
        have hnot : z ∉ ((μb b).map fun w => (w.1, w.2 + 1)).support := by
          intro hm
          rw [PMF.mem_support_map_iff] at hm
          rcases hm with ⟨w0, hw0, rfl⟩
          apply hz
          cases b
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ ((hfin0.image _).mem_toFinset.2 ⟨w0, hw0, rfl⟩))
          · exact Finset.mem_union_right _ ((hfin1.image _).mem_toFinset.2 ⟨w0, hw0, rfl⟩)
        rw [(((μb b).map fun w => (w.1, w.2 + 1)).apply_eq_zero_iff z).2 hnot,
          ENNReal.toReal_zero, zero_mul]
      rw [hmap_sum]
      -- Pull back along the injective map `w ↦ (w.1, w.2 + 1)`
      have hfinb : (μb b).support.Finite := QueryTree.support_runWithCount_finite inst.probs _
      let Sb := hfinb.toFinset
      have hinj : Function.Injective (fun w : List (Fin (n - 1)) × ℕ => (w.1, w.2 + 1)) := by
        rintro ⟨l1, k1⟩ ⟨l2, k2⟩ h
        simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
        exact Prod.ext h.1 h.2
      have ht1 : ∑' z, (((μb b).map fun w => (w.1, w.2 + 1)) z).toReal *
            Real.exp (-s * (T z - bayesPotential inst.probs τ ε γ a w acc -
              ((m + 1 : ℕ) : ℝ) * g)) =
          ∑ z ∈ Sb.image (fun w => (w.1, w.2 + 1)),
            (((μb b).map fun w => (w.1, w.2 + 1)) z).toReal *
              Real.exp (-s * (T z - bayesPotential inst.probs τ ε γ a w acc -
                ((m + 1 : ℕ) : ℝ) * g)) := by
        refine tsum_eq_sum fun z hz => ?_
        have hnot : z ∉ ((μb b).map fun w => (w.1, w.2 + 1)).support := by
          intro hm
          rw [PMF.mem_support_map_iff] at hm
          rcases hm with ⟨w0, hw0, rfl⟩
          exact hz (Finset.mem_image.2 ⟨w0, hfinb.mem_toFinset.2 hw0, rfl⟩)
        rw [(((μb b).map fun w => (w.1, w.2 + 1)).apply_eq_zero_iff z).2 hnot,
          ENNReal.toReal_zero, zero_mul]
      have ht2 : F b = ∑ z ∈ Sb, (μb b z).toReal *
            Real.exp (-s * (T z - bayesPotential inst.probs τ ε γ a w acc -
              ((m + 1 : ℕ) : ℝ) * g)) := by
        dsimp only [F, μb]
        refine tsum_eq_sum fun z hz => ?_
        have hnot : z ∉ (μb b).support := fun hm => hz (hfinb.mem_toFinset.2 hm)
        rw [((μb b).apply_eq_zero_iff z).2 hnot, ENNReal.toReal_zero, zero_mul]
      rw [ht1, ht2, Finset.sum_image (fun x _ y _ h => hinj h)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_apply_of_injective _ hinj]
    rw [hstep_sum]
    have hFb : ∀ b : Bool, F b ≤ Real.exp (-s * (stepDelta inst ε γ a w j b - g)) *
        Real.exp ((m : ℝ) * cap) := by
      intro b
      have hwb_pos := bayesWeightUpdate_pos inst.hn hε0 hεl hεr hwpos hsum b
      have hwb_sum := sum_bayesWeightUpdate (τ := τ) hε0 hsum j b
      have hih := ih (bayesWeightUpdate τ ε w j b) hwb_pos hwb_sum (j :: acc)
      have hpot := potential_step_eq (γ := γ) inst hε0 hεl hεr a hwpos hsum acc b
      have hfactor : ∀ z : List (Fin (n - 1)) × ℕ,
          Real.exp (-s * (T z - bayesPotential inst.probs τ ε γ a w acc -
            ((m + 1 : ℕ) : ℝ) * g)) =
          Real.exp (-s * (stepDelta inst ε γ a w j b - g)) *
            Real.exp (-s * (T z - bayesPotential inst.probs τ ε γ a
              (bayesWeightUpdate τ ε w j b) (j :: acc) - (m : ℝ) * g)) := by
        intro z
        rw [← Real.exp_add]
        congr 1
        dsimp only at hpot
        rw [← hpot]
        push_cast
        ring
      dsimp only [F]
      simp_rw [hfactor]
      have hmul_pull : ∀ z : List (Fin (n - 1)) × ℕ,
          (((bayesLearnAux inst.hn τ ε m (bayesWeightUpdate τ ε w j b) (j :: acc)).runWithCount
              inst.probs) z).toReal *
            (Real.exp (-s * (stepDelta inst ε γ a w j b - g)) *
              Real.exp (-s * (T z - bayesPotential inst.probs τ ε γ a
                (bayesWeightUpdate τ ε w j b) (j :: acc) - (m : ℝ) * g))) =
          Real.exp (-s * (stepDelta inst ε γ a w j b - g)) *
            ((((bayesLearnAux inst.hn τ ε m (bayesWeightUpdate τ ε w j b) (j :: acc)).runWithCount
                inst.probs) z).toReal *
              Real.exp (-s * (T z - bayesPotential inst.probs τ ε γ a
                (bayesWeightUpdate τ ε w j b) (j :: acc) - (m : ℝ) * g))) := fun z => by ring
      simp_rw [hmul_pull, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
    calc ∑ b : Bool, (coin (inst.probs x) b).toReal * F b
        ≤ ∑ b : Bool, (coin (inst.probs x) b).toReal *
            (Real.exp (-s * (stepDelta inst ε γ a w j b - g)) * Real.exp ((m : ℝ) * cap)) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hFb b) ENNReal.toReal_nonneg
      _ = (∑ b : Bool, (coin (inst.probs x) b).toReal *
            Real.exp (-s * (stepDelta inst ε γ a w j b - g))) * Real.exp ((m : ℝ) * cap) := by
          simp_rw [← mul_assoc, ← Finset.sum_mul]
      _ ≤ Real.exp cap * Real.exp ((m : ℝ) * cap) :=
          mul_le_mul_of_nonneg_right
            (one_step_mgf_le_bennett inst hτ0 hτ1 hε0 hε halo hahi hwpos hsum hs)
            (Real.exp_pos _).le
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * cap) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Exponential tail bound for `bayesLearnTree` via Bennett/Bernstein concentration. -/
theorem bayesLearnTree_failure_prob_le_exp {n : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ)
    {ε γ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 7) {M : ℕ} (hM : 0 < M)
    (hdrift : Real.logb 2 ((n - 1 : ℕ) : ℝ) ≤ (1 - 6 * γ) * bacCapacity τ ε * (M : ℝ)) :
    (((bayesLearnTree inst.hn τ ε M).runWithCount inst.probs).toOuterMeasure
      {z | (goodCount inst.probs τ ε z.1 : ℝ) ≤ γ * (M : ℝ)}).toReal ≤
      Real.exp (-((1 - 6 * γ) * bacCapacity τ ε * (M : ℝ) -
        Real.logb 2 ((n - 1 : ℕ) : ℝ)) ^ 2 / (70 * (M : ℝ) * bacCapacity τ ε)) := by
  obtain ⟨a, halo, hahi⟩ := inst.exists_crossing
  have hcpos : 0 < bacCapacity τ ε := bacCapacity_pos hτ0 hτ1 hε0 hε
  set g := (1 - 6 * γ) * bacCapacity τ ε
  set v : ℝ := (M : ℝ) * (34 * bacCapacity τ ε)
  set dev : ℝ := g * (M : ℝ) - Real.logb 2 ((n - 1 : ℕ) : ℝ)
  have hvpos : 0 < v := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
    dsimp only [v]; positivity
  have hdev_nn : 0 ≤ dev := sub_nonneg.2 hdrift
  have hlap := Cslib.Probability.bennett_laplace_exponent_eq (b := 3) (v := v) (ε := dev)
    (by norm_num) hvpos hdev_nn
  set s : ℝ := Real.log (1 + 3 * dev / v) / 3
  have hs_nn : 0 ≤ s := by
    refine div_nonneg (Real.log_nonneg ?_) (by norm_num)
    have : 0 ≤ 3 * dev / v := by positivity
    linarith
  have htsum := bayesLearnAux_tsum_exp_le (γ := γ) inst hτ0 hτ1 hε0 hε halo hahi hs_nn M
    uniformWeight (uniformWeight_pos inst.hn) (sum_uniformWeight inst.hn) []
  have hpot0 : bayesPotential inst.probs τ ε γ a (uniformWeight (n := n)) [] =
      -Real.logb 2 ((n - 1 : ℕ) : ℝ) := by
    classical
    simp only [bayesPotential, uniformWeight, goodCount, List.countP_nil, List.length_nil,
      Nat.cast_zero, mul_zero, sub_zero, add_zero, one_div, Real.logb_inv]
  -- Markov's inequality on the finite support of `bayesLearnTree`
  let μ := (bayesLearnTree inst.hn τ ε M).runWithCount inst.probs
  let E : Set (List (Fin (n - 1)) × ℕ) := {z | (goodCount inst.probs τ ε z.1 : ℝ) ≤ γ * (M : ℝ)}
  have hfin : μ.support.Finite := QueryTree.support_runWithCount_finite inst.probs _
  let S := hfin.toFinset
  have hprob_eq : (μ.toOuterMeasure E).toReal =
      ∑ z ∈ S, if z ∈ E then (μ z).toReal else 0 := by
    classical
    have h1 : μ.toOuterMeasure E = ∑' z, if z ∈ E then μ z else 0 := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr fun z => by by_cases hz : z ∈ E <;> simp [hz]
    have h2 : ∑' z, (if z ∈ E then μ z else 0) = ∑ z ∈ S, (if z ∈ E then μ z else 0) := by
      refine tsum_eq_sum fun z hz => ?_
      have hnot : z ∉ μ.support := fun hm => hz (hfin.mem_toFinset.2 hm)
      simp [(μ.apply_eq_zero_iff z).2 hnot]
    rw [h1, h2, ENNReal.toReal_sum (fun z _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
  have htsum_eq : ∑' z, (μ z).toReal *
      Real.exp (-s * (6 * bacCapacity τ ε *
        ((goodCount inst.probs τ ε z.1 : ℝ) - γ * (z.1.length : ℝ)) -
        bayesPotential inst.probs τ ε γ a uniformWeight [] - (M : ℝ) * g)) =
      ∑ z ∈ S, (μ z).toReal *
        Real.exp (-s * (6 * bacCapacity τ ε *
          ((goodCount inst.probs τ ε z.1 : ℝ) - γ * (z.1.length : ℝ)) -
          bayesPotential inst.probs τ ε γ a uniformWeight [] - (M : ℝ) * g)) := by
    refine tsum_eq_sum fun z hz => ?_
    have hnot : z ∉ μ.support := fun hm => hz (hfin.mem_toFinset.2 hm)
    rw [(μ.apply_eq_zero_iff z).2 hnot, ENNReal.toReal_zero, zero_mul]
  have hmarkov : (μ.toOuterMeasure E).toReal * Real.exp (s * dev) ≤
      Real.exp ((v / 3 ^ 2) * (Real.exp (3 * s) - 1 - 3 * s)) := by
    rw [hprob_eq, Finset.sum_mul]
    have hle_sum : ∑ z ∈ S, (if z ∈ E then (μ z).toReal else 0) * Real.exp (s * dev) ≤
        ∑ z ∈ S, (μ z).toReal *
          Real.exp (-s * (6 * bacCapacity τ ε *
            ((goodCount inst.probs τ ε z.1 : ℝ) - γ * (z.1.length : ℝ)) -
            bayesPotential inst.probs τ ε γ a uniformWeight [] - (M : ℝ) * g)) := by
      refine Finset.sum_le_sum fun z hz => ?_
      by_cases hzE : z ∈ E
      · simp only [hzE, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ENNReal.toReal_nonneg
        have hlen : z.1.length = M :=
          mem_support_bayesLearnTree_length inst.hn τ ε inst.probs M (hfin.mem_toFinset.1 hz)
        rw [hlen, hpot0]
        have hle0 : 6 * bacCapacity τ ε *
            ((goodCount inst.probs τ ε z.1 : ℝ) - γ * (M : ℝ)) ≤ 0 := by
          have : (goodCount inst.probs τ ε z.1 : ℝ) ≤ γ * (M : ℝ) := hzE
          nlinarith
        dsimp only [dev]
        nlinarith
      · simp only [hzE, ↓reduceIte, zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
    refine hle_sum.trans ?_
    rw [← htsum_eq]
    have heq_cap : (M : ℝ) * (34 * bacCapacity τ ε / 3 ^ 2 * (Real.exp (3 * s) - 1 - 3 * s)) =
        (v / 3 ^ 2) * (Real.exp (3 * s) - 1 - 3 * s) := by dsimp only [v]; ring
    rw [← heq_cap]
    exact htsum
  have hprob_le_kl : (μ.toOuterMeasure E).toReal ≤
      Real.exp (-(v / 3 ^ 2) * InformationTheory.klFun (1 + 3 * dev / v)) := by
    have h1 := (le_div_iff₀ (Real.exp_pos (s * dev))).2 hmarkov
    refine h1.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    have hlap2 := hlap.2
    have hs_eq : 1 / 3 * Real.log (1 + 3 * dev / v) = s := by dsimp only [s]; ring
    rw [hs_eq] at hlap2
    rw [mul_comm s 3] at hlap2
    linarith
  have hbern := Cslib.Probability.exp_neg_klFun_le_exp_bernstein (b := 3) (v := v) (ε := dev)
    (by norm_num) hvpos hdev_nn
  refine (hprob_le_kl.trans hbern).trans (Real.exp_le_exp.2 ?_)
  have hdev_le : dev ≤ (M : ℝ) * bacCapacity τ ε := by
    have hlog_nn : 0 ≤ Real.logb 2 ((n - 1 : ℕ) : ℝ) := by
      refine Real.logb_nonneg one_lt_two ?_
      exact_mod_cast (show 1 ≤ n - 1 by have := inst.hn; omega)
    dsimp only [dev, g]
    nlinarith [show (0 : ℝ) < (M : ℝ) from Nat.cast_pos.2 hM]
  have hden1 : 0 < 2 * (v + 3 * dev / 3) := by positivity
  have hden2 : 0 < 70 * (M : ℝ) * bacCapacity τ ε := by
    have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
    positivity
  have hden_le : 2 * (v + 3 * dev / 3) ≤ 70 * (M : ℝ) * bacCapacity τ ε := by
    dsimp only [v]; linarith
  have hquot : dev ^ 2 / (70 * (M : ℝ) * bacCapacity τ ε) ≤ dev ^ 2 / (2 * (v + 3 * dev / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hden1 hden_le
  rw [neg_div, neg_div]
  linarith

/-- **Lemma `lem:keylemma`** (Bayesian performance, Section 1.1 & Section 3.2):
For any `0 < τ < 1`, `0 < ε ≤ min(τ, 1 - τ) / 2`, `0 < δ < 1`, `0 < γ ≤ 1 / 7`, running
`BayesLearn` for `M ≥ bayesLearnIters n τ ε δ γ` iterations yields strictly more than a `γ`
fraction of `(τ, ε)`-good intervals with probability at least `1 - δ`. -/
theorem bayesLearn_good_fraction_prob {n : ℕ} {τ : ℝ} (inst : MonotonicNBSInstance n τ)
    {ε δ γ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε) (hε : ε ≤ min τ (1 - τ) / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 7)
    {M : ℕ} (hM : bayesLearnIters n τ ε δ γ ≤ M) :
    1 - δ ≤
      (((bayesLearnTree inst.hn τ ε M).runWithCount inst.probs).toOuterMeasure
        {z | γ * (M : ℝ) < (goodCount inst.probs τ ε z.1 : ℝ)}).toReal := by
  have hcpos : 0 < bacCapacity τ ε := bacCapacity_pos hτ0 hτ1 hε0 hε
  have hg_fac : (1 / 7 : ℝ) ≤ 1 - 6 * γ := by linarith
  have hg_pos : 0 < (1 - 6 * γ) * bacCapacity τ ε := by positivity
  set A : ℝ := Real.logb 2 ((n - 1 : ℕ) : ℝ)
  set L : ℝ := Real.log (1 / δ)
  have hA_nn : 0 ≤ A := Real.logb_nonneg one_lt_two
    (by exact_mod_cast (show 1 ≤ n - 1 by have := inst.hn; omega))
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).2 hδ1)
  have hM_ge : (A + Real.sqrt (490 * A * L) + 490 * L) / ((1 - 6 * γ) * bacCapacity τ ε) ≤
      (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hM)
  have hM_pos_R : (0 : ℝ) < (M : ℝ) := by
    have hnum_pos : 0 < A + Real.sqrt (490 * A * L) + 490 * L := by
      have : 0 ≤ Real.sqrt (490 * A * L) := Real.sqrt_nonneg _
      linarith
    exact lt_of_lt_of_le (div_pos hnum_pos hg_pos) hM_ge
  have hM_pos : 0 < M := Nat.cast_pos.1 hM_pos_R
  set g := (1 - 6 * γ) * bacCapacity τ ε
  have hprod : A + Real.sqrt (490 * A * L) + 490 * L ≤ g * (M : ℝ) := by
    have h := (div_le_iff₀ hg_pos).1 hM_ge
    linarith [mul_comm (M : ℝ) g]
  have hdrift : A ≤ g * (M : ℝ) := by
    have : 0 ≤ Real.sqrt (490 * A * L) := Real.sqrt_nonneg _
    linarith
  -- Step 1: Algebraic verification that `(g M - A)² ≥ 70 M C_{τ, ε} L`
  have hquad : 70 * (M : ℝ) * bacCapacity τ ε * L ≤ (g * (M : ℝ) - A) ^ 2 := by
    set X := g * (M : ℝ) - A
    have hX_ge : Real.sqrt (490 * A * L) + 490 * L ≤ X := by dsimp [X]; linarith
    have hX_nn : 0 ≤ X := by linarith [Real.sqrt_nonneg (490 * A * L)]
    have hB_le : 70 * bacCapacity τ ε * L / g ≤ 490 * L := by
      rw [div_le_iff₀ hg_pos]
      have hcl : 0 < bacCapacity τ ε * L := mul_pos hcpos hL_pos
      dsimp only [g]
      nlinarith
    have hquad_X : 490 * L * (A + X) ≤ X ^ 2 := by
      have hsq : (Real.sqrt (490 * A * L) + 490 * L) ^ 2 =
          490 * A * L + 2 * Real.sqrt (490 * A * L) * (490 * L) + (490 * L) ^ 2 := by
        have := Real.sq_sqrt (show 0 ≤ 490 * A * L by positivity)
        nlinarith
      have h1 : 490 * L * A + 490 * L * (Real.sqrt (490 * A * L) + 490 * L) ≤
          (Real.sqrt (490 * A * L) + 490 * L) ^ 2 := by
        rw [hsq]
        have : 0 ≤ Real.sqrt (490 * A * L) * (490 * L) := by positivity
        nlinarith
      have h2 : 0 ≤ (X - (Real.sqrt (490 * A * L) + 490 * L)) *
          (X + (Real.sqrt (490 * A * L) + 490 * L) - 490 * L) :=
        mul_nonneg (by linarith) (by linarith [Real.sqrt_nonneg (490 * A * L)])
      nlinarith
    have hM_eq : (M : ℝ) = (A + X) / g := by
      dsimp only [X]; field_simp [hg_pos.ne']; ring
    calc 70 * (M : ℝ) * bacCapacity τ ε * L
        = (70 * bacCapacity τ ε * L / g) * (A + X) := by rw [hM_eq]; ring
      _ ≤ (490 * L) * (A + X) := mul_le_mul_of_nonneg_right hB_le (by linarith)
      _ ≤ X ^ 2 := hquad_X
  -- Step 2: Apply the exponential tail bound and pass to the complement event
  have hfail := bayesLearnTree_failure_prob_le_exp inst hτ0 hτ1 hε0 hε hγ0 hγ1 hM_pos hdrift
  have hexp_le : Real.exp (-(g * (M : ℝ) - A) ^ 2 / (70 * (M : ℝ) * bacCapacity τ ε)) ≤ δ := by
    have hden : 0 < 70 * (M : ℝ) * bacCapacity τ ε := by positivity
    have hle : -(g * (M : ℝ) - A) ^ 2 / (70 * (M : ℝ) * bacCapacity τ ε) ≤ -L := by
      rw [div_le_iff₀ hden]; linarith
    calc Real.exp (-(g * (M : ℝ) - A) ^ 2 / (70 * (M : ℝ) * bacCapacity τ ε))
        ≤ Real.exp (-L) := Real.exp_le_exp.2 hle
      _ = δ := by rw [show -L = Real.log δ by dsimp [L]; rw [one_div, Real.log_inv, neg_neg],
          Real.exp_log hδ0]
  have hfail_le : (((bayesLearnTree inst.hn τ ε M).runWithCount inst.probs).toOuterMeasure
      {z | (goodCount inst.probs τ ε z.1 : ℝ) ≤ γ * (M : ℝ)}).toReal ≤ δ :=
    hfail.trans hexp_le
  have hcompl := toOuterMeasure_toReal_add_compl
    ((bayesLearnTree inst.hn τ ε M).runWithCount inst.probs)
    {z | γ * (M : ℝ) < (goodCount inst.probs τ ε z.1 : ℝ)}
  have hset : ({z : List (Fin (n - 1)) × ℕ |
      γ * (M : ℝ) < (goodCount inst.probs τ ε z.1 : ℝ)})ᶜ =
      {z | (goodCount inst.probs τ ε z.1 : ℝ) ≤ γ * (M : ℝ)} := by
    ext z; simp [Set.mem_compl_iff, not_lt]
  rw [hset] at hcompl
  linarith

end Papers.arxiv_2311_00840
