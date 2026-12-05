module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Nadezhda Voronova, "Approximate
   degree lower bounds for oracle identification problems", arXiv:2303.03921,
   https://arxiv.org/abs/2303.03921. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03921.AnchoredHiddenString
public import Papers.arxiv_2303_03921.Defs
public import Papers.arxiv_2303_03921.OrderedSearch
import CslibFrontier.Computability.QueryComplexity.Degree
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Unbounded-Error Upper Bounds and Non-Vacuity Witnesses

This module formalizes Appendix A (`sec:unbounded-ub`) of Mark Bun and Nadezhda Voronova,
"Approximate degree lower bounds for oracle identification problems" (arXiv:2303.03921),
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together
with concrete intended-domain non-vacuity witnesses for the problem domains and good bases:

- **Ordered Search deterministic & unbounded-error upper bounds** (`main.tex:992-1005`):
  - `osPrefixTree`: `t`-query deterministic binary search recovering the first `t` bits of `x`.
  - `osDetTree`: `n`-query deterministic reconstruction of `x` from `osVector x`.
  - `osRandReconstruct_prob`: `t`-query randomized reconstruction succeeding with probability
    `2 ^ (-(n - t))`.
  - `osRandDecision_approx` & `orderedSearch_partialApproxDegree_ub`: `(t + 2)`-query randomized
    decision algorithm succeeding with probability `1 / 2 + 2 ^ (-(n - t) - 1)`, yielding
    `adeg_{1/2 - 2 ^ (-(n - t) - 1)}(OS_{2^n}) ≤ t + 2`.
- **Hidden String deterministic (Skiena–Sundaram `Theorem*`, `main.tex:1011`) & unbounded-error
  upper bounds** (`main.tex:1007-1035`):
  - `hsPrefixTree` & `hsDetTree`: explicit Skiena–Sundaram deterministic decision tree of depth
    `≤ 2 * t + 1 ≤ 2 * t + 2` recovering a length-`t` substring of `x` (and reconstructing `x`
    completely when `t = n` in `≤ 2 * n + 2` queries).
  - `hsRandReconstruct_prob`: `(2 * t + 1)`-query randomized reconstruction succeeding with
    probability `≥ 1 / ((n - t + 1) * 2 ^ (n - t))`.
  - `hsRandDecision_approx` & `hiddenString_partialApproxDegree_ub`: `(2 * t + 2)`-query randomized
    decision algorithm succeeding with probability `≥ 1 / 2 + 1 / (2 * (n - t + 1) * 2 ^ (n - t))`.
- **Intended-domain non-vacuity witnesses**: explicit non-degenerate witnesses on `n = 4` showing
  that `orderedSearchDomain 4`, `hiddenStringDomain 4`, `anchoredHiddenStringDomain 4`,
  `goodBaseOS 4`, `goodBaseOSPlus 4`, and `goodBaseAHS 4` are non-empty and non-constant.
-/

public section

namespace Papers.arxiv_2303_03921

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators

/-! ### Appendix A.1: Ordered Search Upper Bounds -/

/-- Helper for deterministic binary search on `osVector x`: given an interval
`[lo, lo + 2 ^ (n - d))` containing `toNatMSB x` (with `lo` a multiple of `2 ^ (n - d)`),
recovers the next `rem` bits of `x` (indices `d, d + 1, ..., d + rem - 1`) in `rem` queries. -/
def osBinPrefixGo (n t : ℕ) (ht : t ≤ n) :
    (d rem : ℕ) → (lo : ℕ) → (acc : BitString t) → DecisionTree (Fin (2 ^ n)) (BitString t)
  | _, 0, _, acc => .leaf acc
  | d, rem + 1, lo, acc =>
    let half := 2 ^ (n - 1 - d)
    if hlt : lo + half - 1 < 2 ^ n then
      let qIdx : Fin (2 ^ n) := ⟨lo + half - 1, hlt⟩
      if hd : d < t then
        .node qIdx
          (osBinPrefixGo n t ht (d + 1) rem (lo + half) (Function.update acc ⟨d, hd⟩ true))
          (osBinPrefixGo n t ht (d + 1) rem lo (Function.update acc ⟨d, hd⟩ false))
      else
        .leaf acc
    else
      .leaf acc

/-- `osBinPrefixGo` has depth at most `rem`. -/
theorem depth_osBinPrefixGo (n t : ℕ) (ht : t ≤ n) (d rem lo : ℕ) (acc : BitString t) :
    (osBinPrefixGo n t ht d rem lo acc).depth ≤ rem := by
  induction rem generalizing d lo acc with
  | zero => simp [osBinPrefixGo]
  | succ rem ih =>
    simp only [osBinPrefixGo]
    split_ifs with hlt hd
    · simp only [DecisionTree.depth_node]
      have h1 := ih (d + 1) (lo + 2 ^ (n - 1 - d)) (Function.update acc ⟨d, hd⟩ true)
      have h2 := ih (d + 1) lo (Function.update acc ⟨d, hd⟩ false)
      omega
    · simp
    · simp

private lemma toNatMSB_bit_eq_decide {n : ℕ} (x : BitString n) {d lo : ℕ} (hd : d < n)
    (hlo_le : lo ≤ toNatMSB x) (hhi : toNatMSB x < lo + 2 ^ (n - d))
    (hdvd : 2 ^ (n - d) ∣ lo) :
    x ⟨d, hd⟩ = decide (lo + 2 ^ (n - 1 - d) ≤ toNatMSB x) := by
  have hhalf_pos : 0 < 2 ^ (n - 1 - d) := Nat.two_pow_pos _
  have hpow : 2 ^ (n - d) = 2 * 2 ^ (n - 1 - d) := by
    rw [show n - d = (n - 1 - d) + 1 by omega, pow_succ']
  obtain ⟨q, rfl⟩ := hdvd
  have hbit : x ⟨d, hd⟩ = Nat.testBit (toNatMSB x) (n - 1 - d) := by
    have h := congrFun (ofNatMSB_toNatMSB x) ⟨d, hd⟩
    simpa [ofNatMSB_apply] using h.symm
  rw [hbit, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdiv_lo : (2 ^ (n - d) * q) / 2 ^ (n - 1 - d) = 2 * q := by
    rw [hpow, mul_assoc, mul_comm (2 ^ (n - 1 - d)) q, ← mul_assoc,
      Nat.mul_div_cancel _ hhalf_pos]
  by_cases hge : 2 ^ (n - d) * q + 2 ^ (n - 1 - d) ≤ toNatMSB x
  · have hdiv : toNatMSB x / 2 ^ (n - 1 - d) = 2 * q + 1 := by
      refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [hpow] at hge; nlinarith
      · rw [hpow] at hhi; nlinarith
    simp [hge, hdiv]
  · have hdiv : toNatMSB x / 2 ^ (n - 1 - d) = 2 * q := by
      refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [hpow] at hlo_le; nlinarith
      · rw [hpow] at hge; nlinarith
    simp [hge, hdiv]

private lemma eval_osBinPrefixGo {n t : ℕ} (ht : t ≤ n) (x : BitString n) :
    ∀ (rem d lo : ℕ) (acc : BitString t),
      d + rem = t →
      lo ≤ toNatMSB x → toNatMSB x < lo + 2 ^ (n - d) → 2 ^ (n - d) ∣ lo →
      (∀ j : Fin t, j.1 < d → acc j = x ⟨j.1, by omega⟩) →
      ∀ j : Fin t, (osBinPrefixGo n t ht d rem lo acc).eval (osVector x) j =
        x ⟨j.1, by omega⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro d lo acc hdr _ _ _ hacc j
    simp only [osBinPrefixGo, DecisionTree.eval]
    exact hacc j (by omega)
  | succ rem ih =>
    intro d lo acc hdr hlo hhi hdvd hacc j
    have hd_lt_t : d < t := by omega
    have hd_lt_n : d < n := by omega
    have hhalf_pos : 0 < 2 ^ (n - 1 - d) := Nat.two_pow_pos _
    have hpow : 2 ^ (n - d) = 2 * 2 ^ (n - 1 - d) := by
      rw [show n - d = (n - 1 - d) + 1 by omega, pow_succ']
    have hq_lt : lo + 2 ^ (n - 1 - d) - 1 < 2 ^ n := by
      have h1 : toNatMSB x < 2 ^ n := toNatMSB_lt x
      have h2 : lo + 2 ^ (n - d) ≤ 2 ^ n := by
        obtain ⟨q, rfl⟩ := hdvd
        have hdiv : 2 ^ (n - d) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨M, hM⟩ := hdiv
        have hqlt : q < M := by
          have : 2 ^ (n - d) * q < 2 ^ (n - d) * M := by rw [← hM]; omega
          exact Nat.lt_of_mul_lt_mul_left this
        rw [hM]
        have : 2 ^ (n - d) * (q + 1) ≤ 2 ^ (n - d) * M := Nat.mul_le_mul_left _ hqlt
        linarith
      omega
    simp only [osBinPrefixGo, hq_lt, hd_lt_t, ↓reduceDIte, DecisionTree.eval]
    have hos_val :
        osVector x ⟨lo + 2 ^ (n - 1 - d) - 1, hq_lt⟩ =
          decide (toNatMSB x ≤ lo + 2 ^ (n - 1 - d) - 1) :=
      osVector_apply x ⟨lo + 2 ^ (n - 1 - d) - 1, hq_lt⟩
    rw [hos_val]
    have hbit := toNatMSB_bit_eq_decide x hd_lt_n hlo hhi hdvd
    have hnext_dvd : 2 ^ (n - (d + 1)) ∣ lo := by
      have : n - (d + 1) = n - 1 - d := by omega
      rw [this]
      exact dvd_trans (by rw [hpow]; exact dvd_mul_left _ _) hdvd
    by_cases hle : toNatMSB x ≤ lo + 2 ^ (n - 1 - d) - 1
    · have hxf : x ⟨d, hd_lt_n⟩ = false := by
        rw [hbit, decide_eq_false_iff_not]; omega
      simp only [hle, decide_true]
      refine ih (d + 1) lo (Function.update acc ⟨d, hd_lt_t⟩ false) (by omega) hlo
        (by rw [show n - (d + 1) = n - 1 - d by omega]; omega) hnext_dvd ?_ j
      intro i hi
      by_cases hid : i.1 = d
      · have hif : i = ⟨d, hd_lt_t⟩ := Fin.ext hid
        subst hif; simp [hxf]
      · simp [Function.update, show i ≠ ⟨d, hd_lt_t⟩ from fun h => hid (congrArg Fin.val h),
          hacc i (by omega)]
    · have hxt : x ⟨d, hd_lt_n⟩ = true := by
        rw [hbit, decide_eq_true_eq]; omega
      simp only [hle, decide_false]
      have hnext_dvd' : 2 ^ (n - (d + 1)) ∣ lo + 2 ^ (n - 1 - d) := by
        refine dvd_add hnext_dvd ?_
        rw [show n - (d + 1) = n - 1 - d by omega]
      refine ih (d + 1) (lo + 2 ^ (n - 1 - d)) (Function.update acc ⟨d, hd_lt_t⟩ true) (by omega)
        (by omega) (by rw [show n - (d + 1) = n - 1 - d by omega]; omega) hnext_dvd' ?_ j
      intro i hi
      by_cases hid : i.1 = d
      · have hif : i = ⟨d, hd_lt_t⟩ := Fin.ext hid
        subst hif; simp [hxt]
      · simp [Function.update, show i ≠ ⟨d, hd_lt_t⟩ from fun h => hid (congrArg Fin.val h),
          hacc i (by omega)]

/-- Deterministic `t`-query binary-search tree recovering the first `t` (MSB) bits of `x` from
`osVector x`. -/
def osPrefixTree (n t : ℕ) (ht : t ≤ n) : DecisionTree (Fin (2 ^ n)) (BitString t) :=
  osBinPrefixGo n t ht 0 t 0 (fun _ => false)

/-- `osPrefixTree n t ht` has depth at most `t`. -/
theorem depth_osPrefixTree (n t : ℕ) (ht : t ≤ n) : (osPrefixTree n t ht).depth ≤ t :=
  depth_osBinPrefixGo n t ht 0 t 0 _

/-- `osPrefixTree n t ht` recovers the exact first `t` bits of `x`. -/
theorem eval_osPrefixTree {n t : ℕ} (ht : t ≤ n) (x : BitString n) (j : Fin t) :
    (osPrefixTree n t ht).eval (osVector x) j = x ⟨j.1, by omega⟩ :=
  eval_osBinPrefixGo ht x t 0 0 _ (zero_add t) (Nat.zero_le _)
    (by simpa using toNatMSB_lt x) (dvd_zero _) (fun _ h => by omega) j

/-- Full deterministic `n`-query binary-search tree reconstructing `x` from `osVector x`. -/
def osDetTree (n : ℕ) : DecisionTree (Fin (2 ^ n)) (BitString n) :=
  osPrefixTree n n le_rfl

/-- `osDetTree n` has depth at most `n` and reconstructs every `x : BitString n` from
`osVector x`. -/
theorem osDetTree_correct (n : ℕ) :
    (osDetTree n).depth ≤ n ∧ ∀ x : BitString n, (osDetTree n).eval (osVector x) = x :=
  ⟨depth_osPrefixTree n n le_rfl, fun x => funext fun j => eval_osPrefixTree le_rfl x j⟩

/-- Combine a `t`-bit prefix `pre` and an `(n - t)`-bit suffix `suf` into an `n`-bit string. -/
private def joinPrefixSuffix {n t : ℕ} (ht : t ≤ n) (pre : BitString t) (suf : BitString (n - t)) :
    BitString n :=
  fun j => if h : j.1 < t then pre ⟨j.1, h⟩ else suf ⟨j.1 - t, by omega⟩

/-- Map a function over the leaves of a decision tree. -/
private def mapTree {ι α β : Type*} (f : α → β) : DecisionTree ι α → DecisionTree ι β
  | .leaf a => .leaf (f a)
  | .node i t₀ t₁ => .node i (mapTree f t₀) (mapTree f t₁)

private lemma depth_mapTree {ι α β : Type*} (f : α → β) (tree : DecisionTree ι α) :
    (mapTree f tree).depth = tree.depth := by
  induction tree with
  | leaf _ => rfl
  | node _ _ _ ih₀ ih₁ => simp [mapTree, ih₀, ih₁]

private lemma eval_mapTree {ι α β : Type*} (f : α → β) (tree : DecisionTree ι α) (y : ι → Bool) :
    (mapTree f tree).eval y = f (tree.eval y) := by
  induction tree with
  | leaf _ => rfl
  | node i _ _ ih₀ ih₁ =>
    simp only [mapTree, DecisionTree.eval]; cases y i <;> [exact ih₀; exact ih₁]

/-- **Appendix A.1 (Ordered Search Reconstruction)**: For any `t ≤ n`, there is a family of
depth-`≤ t` deterministic query trees indexed by random coins `r : BitString (n - t)` that
reconstructs every hidden `x : BitString n` from `osVector x` with probability exactly
`2 ^ (-(n - t))` under the uniform distribution on `r`. -/
theorem osRandReconstruct_prob {n t : ℕ} (ht : t ≤ n) :
    ∃ T : BitString (n - t) → DecisionTree (Fin (2 ^ n)) (BitString n),
      (∀ r, (T r).depth ≤ t) ∧
      ∀ x : BitString n,
        ((PMF.uniformOfFintype (BitString (n - t))).toOuterMeasure
          {r | (T r).eval (osVector x) = x}).toReal = (1 / 2 : ℝ) ^ (n - t) := by
  classical
  refine ⟨fun r => mapTree (fun pre => joinPrefixSuffix ht pre r) (osPrefixTree n t ht),
    fun r => by rw [depth_mapTree]; exact depth_osPrefixTree n t ht, fun x => ?_⟩
  let rStar : BitString (n - t) := fun j => x ⟨t + j.1, by omega⟩
  have hevent : {r : BitString (n - t) |
      (mapTree (fun pre => joinPrefixSuffix ht pre r)
        (osPrefixTree n t ht)).eval (osVector x) = x} =
      {rStar} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, eval_mapTree]
    constructor
    · intro h
      funext j
      have hj := congrFun h ⟨t + j.1, by omega⟩
      simp only [joinPrefixSuffix, show ¬(t + j.1 < t) by omega, ↓reduceDIte,
        show t + j.1 - t = j.1 by omega] at hj
      exact hj
    · rintro rfl
      funext j
      simp only [joinPrefixSuffix]
      split_ifs with hlt
      · exact eval_osPrefixTree ht x ⟨j.1, hlt⟩
      · simp only [rStar]; congr 1; ext; dsimp only; omega
  rw [hevent, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    one_div, inv_pow]

/-- Attach a 2-query verification check (`toNatMSB x = toNatMSB x'`) to the leaves of a candidate
decision tree: outputs `parity n x'` if verified, else `coin`. -/
private def osVerifyLeaf {n : ℕ} (coin : Bool) (x' : BitString n) :
    DecisionTree (Fin (2 ^ n)) Bool :=
  let k := toNatMSB x'
  let idxCur : Fin (2 ^ n) := ⟨k, toNatMSB_lt x'⟩
  if hk : 0 < k then
    let idxPrev : Fin (2 ^ n) := ⟨k - 1, by have := toNatMSB_lt x'; omega⟩
    .node idxCur (.leaf coin) (.node idxPrev (.leaf (parity n x')) (.leaf coin))
  else
    .node idxCur (.leaf coin) (.leaf (parity n x'))

private lemma depth_osVerifyLeaf {n : ℕ} (coin : Bool) (x' : BitString n) :
    (osVerifyLeaf coin x').depth ≤ 2 := by
  simp only [osVerifyLeaf]
  split_ifs <;> simp

private lemma eval_osVerifyLeaf {n : ℕ} (coin : Bool) (x' x : BitString n) :
    (osVerifyLeaf coin x').eval (osVector x) = if x' = x then parity n x else coin := by
  simp only [osVerifyLeaf]
  have hcur : osVector x ⟨toNatMSB x', toNatMSB_lt x'⟩ = decide (toNatMSB x ≤ toNatMSB x') :=
    osVector_apply x ⟨toNatMSB x', toNatMSB_lt x'⟩
  by_cases hk : 0 < toNatMSB x'
  · simp only [hk, ↓reduceDIte]
    have hprev : osVector x ⟨toNatMSB x' - 1, by have := toNatMSB_lt x'; omega⟩ =
        decide (toNatMSB x ≤ toNatMSB x' - 1) :=
      osVector_apply x ⟨toNatMSB x' - 1, by have := toNatMSB_lt x'; omega⟩
    simp only [DecisionTree.eval, hcur, hprev]
    by_cases heq : x' = x
    · subst heq
      have h2 : ¬(toNatMSB x' ≤ toNatMSB x' - 1) := by omega
      simp [h2]
    · have hne : toNatMSB x ≠ toNatMSB x' :=
        fun h => heq ((equivFinPow n).injective (Fin.ext h)).symm
      by_cases hle : toNatMSB x ≤ toNatMSB x'
      · have hle' : toNatMSB x ≤ toNatMSB x' - 1 := by omega
        simp [heq, hle, hle']
      · simp [heq, hle]
  · simp only [hk, ↓reduceDIte, DecisionTree.eval, hcur]
    have hk0 : toNatMSB x' = 0 := by omega
    by_cases heq : x' = x
    · subst heq; simp [hk0]
    · have hne : toNatMSB x ≠ 0 := fun h =>
        heq ((equivFinPow n).injective (Fin.ext (h.trans hk0.symm))).symm
      have hnot : ¬(toNatMSB x ≤ 0) := by omega
      simp [heq, hk0, hnot]

/-- Bind a continuation tree at every leaf of a decision tree. -/
private def bindTree {ι α β : Type*} (f : α → DecisionTree ι β) :
    DecisionTree ι α → DecisionTree ι β
  | .leaf a => f a
  | .node i t₀ t₁ => .node i (bindTree f t₀) (bindTree f t₁)

private lemma depth_bindTree {ι α β : Type*} (f : α → DecisionTree ι β) {d : ℕ}
    (hf : ∀ a, (f a).depth ≤ d) (tree : DecisionTree ι α) :
    (bindTree f tree).depth ≤ tree.depth + d := by
  induction tree with
  | leaf a => simpa [bindTree] using hf a
  | node _ _ _ ih₀ ih₁ => simp only [bindTree, DecisionTree.depth_node]; omega

private lemma eval_bindTree {ι α β : Type*} (f : α → DecisionTree ι β)
    (tree : DecisionTree ι α) (y : ι → Bool) :
    (bindTree f tree).eval y = (f (tree.eval y)).eval y := by
  induction tree with
  | leaf _ => rfl
  | node i _ _ ih₀ ih₁ =>
    simp only [bindTree, DecisionTree.eval]; cases y i <;> [exact ih₀; exact ih₁]

/-- **Appendix A.1 (Ordered Search Unbounded-Error Decision Upper Bound)**:
For every `t ≤ n`, there is a `(t + 2)`-query randomized algorithm (equivalently, a degree-`≤ t + 2`
bounded approximating polynomial) computing `OS_{2^n}` on `orderedSearchDomain n` with error at
most `1 / 2 - (1 / 2) ^ (n - t + 1)`. In particular,
`partialApproxDegree (1 / 2 - (1 / 2) ^ (n - t + 1)) (orderedSearchDomain n) (orderedSearch n) ≤
  t + 2`. -/
theorem orderedSearch_partialApproxDegree_ub {n t : ℕ} (ht : t ≤ n) :
    partialApproxDegree (1 / 2 - (1 / 2 : ℝ) ^ (n - t + 1))
      (orderedSearchDomain n) (orderedSearch n) ≤ t + 2 := by
  classical
  let R := BitString (n - t) × Bool
  let treeOf (rc : R) : DecisionTree (Fin (2 ^ n)) Bool :=
    bindTree (fun pre => osVerifyLeaf rc.2 (joinPrefixSuffix ht pre rc.1)) (osPrefixTree n t ht)
  have hdepth (rc : R) : (treeOf rc).depth ≤ t + 2 :=
    (depth_bindTree _ (fun _ => depth_osVerifyLeaf _ _) _).trans
      (Nat.add_le_add_right (depth_osPrefixTree n t ht) 2)
  let poly (y : BitString (2 ^ n)) : ℝ :=
    (1 / (Fintype.card R : ℝ)) * ∑ rc : R, bitVal ℝ ((treeOf rc).eval y)
  have hcardR : (Fintype.card R : ℝ) = (2 : ℝ) ^ (n - t + 1) := by
    simp only [R, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rw [pow_succ]
  have hpoly_deg : poly ∈ lowDegree ℝ (Fin (2 ^ n)) (t + 2) := by
    have hsmul : poly = (1 / (Fintype.card R : ℝ)) • ∑ rc : R,
        (fun y => bitVal ℝ ((treeOf rc).eval y)) := by
      funext y; simp [poly, Finset.sum_apply]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun rc _ =>
      lowDegree_mono (hdepth rc) (DecisionTree.comp_eval_mem_lowDegree (bitVal ℝ) (treeOf rc)))
  refine partialApproxDegree_le_of_mem_lowDegree hpoly_deg ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [orderedSearch_osVector]
    let rStar : BitString (n - t) := fun j => x ⟨t + j.1, by omega⟩
    have heval (rc : R) :
        (treeOf rc).eval (osVector x) = if rc.1 = rStar then parity n x else rc.2 := by
      simp only [treeOf, eval_bindTree, eval_osVerifyLeaf]
      have hiff : joinPrefixSuffix ht ((osPrefixTree n t ht).eval (osVector x)) rc.1 = x ↔
          rc.1 = rStar := by
        constructor
        · intro h; funext j
          have hj := congrFun h ⟨t + j.1, by omega⟩
          simp only [joinPrefixSuffix, show ¬(t + j.1 < t) by omega, ↓reduceDIte,
            show t + j.1 - t = j.1 by omega] at hj
          exact hj
        · intro hrc; funext j
          simp only [joinPrefixSuffix]
          split_ifs with hlt
          · exact eval_osPrefixTree ht x ⟨j.1, hlt⟩
          · rw [hrc]; simp only [rStar]; congr 1; ext; dsimp only; omega
      simp [hiff]
    have hsum : ∑ rc : R, bitVal ℝ ((treeOf rc).eval (osVector x)) =
        (2 : ℝ) * bitVal ℝ (parity n x) +
          ((2 : ℝ) ^ (n - t) - 1) := by
      simp_rw [heval]
      rw [Fintype.sum_prod_type]
      have hterm (r : BitString (n - t)) :
          ∑ c : Bool, bitVal ℝ (if r = rStar then parity n x else c) =
            if r = rStar then 2 * bitVal ℝ (parity n x) else 1 := by
        rw [Fintype.sum_bool]
        split_ifs
        · ring
        · simp only [bitVal_true, bitVal_false]; norm_num
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have hcard1 : #(univ.filter fun r : BitString (n - t) => r = rStar) = 1 := by
        simp [Finset.filter_eq']
      have hcard2 : #(univ.filter fun r : BitString (n - t) => r ≠ rStar) = 2 ^ (n - t) - 1 := by
        have htot := Finset.card_filter_add_card_filter_not (s :=
          (univ : Finset (BitString (n - t))))
          (fun r => r = rStar)
        have hne : (univ.filter fun r : BitString (n - t) => ¬r = rStar) =
            (univ.filter fun r : BitString (n - t) => r ≠ rStar) := rfl
        rw [hne, hcard1, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
        omega
      rw [hcard1, hcard2, Nat.cast_one, one_mul, Nat.cast_sub (Nat.one_le_two_pow)]
      push_cast; ring
    have hval : poly (osVector x) =
        ((2 : ℝ) * bitVal ℝ (parity n x) + ((2 : ℝ) ^ (n - t) - 1)) / (2 : ℝ) ^ (n - t + 1) := by
      simp only [poly, hsum, hcardR]; ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - t + 1) := by positivity
    rw [hval]
    cases parity n x
    · simp only [bitVal_false, mul_zero, zero_add, sub_zero]
      have hrew : ((2 : ℝ) ^ (n - t) - 1) / (2 : ℝ) ^ (n - t + 1) =
          1 / 2 - (1 / 2 : ℝ) ^ (n - t + 1) := by
        rw [one_div_pow, pow_succ]; field_simp
      rw [hrew, abs_of_nonneg]
      have : (1 / 2 : ℝ) ^ (n - t + 1) ≤ 1 / 2 := by
        rw [pow_succ]
        nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := n - t)]
      linarith
    · simp only [bitVal_true, mul_one]
      have hrew : (2 + ((2 : ℝ) ^ (n - t) - 1)) / (2 : ℝ) ^ (n - t + 1) - 1 =
          -(1 / 2 - (1 / 2 : ℝ) ^ (n - t + 1)) := by
        rw [one_div_pow, pow_succ]; field_simp; ring
      rw [hrew, abs_neg, abs_of_nonneg]
      have : (1 / 2 : ℝ) ^ (n - t + 1) ≤ 1 / 2 := by
        rw [pow_succ]
        nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := n - t)]
      linarith
  · intro y
    have hnn : 0 ≤ ∑ rc : R, bitVal ℝ ((treeOf rc).eval y) :=
      Finset.sum_nonneg fun rc _ => by cases (treeOf rc).eval y <;> simp
    have hle : ∑ rc : R, bitVal ℝ ((treeOf rc).eval y) ≤ Fintype.card R := by
      calc ∑ rc : R, bitVal ℝ ((treeOf rc).eval y)
          ≤ ∑ _rc : R, (1 : ℝ) := Finset.sum_le_sum fun rc _ => by cases (treeOf rc).eval y <;> simp
        _ = Fintype.card R := by simp
    have hcard_pos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
    have hε : 0 ≤ 1 / 2 - (1 / 2 : ℝ) ^ (n - t + 1) := by
      rw [pow_succ]
      nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := n - t)]
    have h0 : 0 ≤ poly y := by simp only [poly]; positivity
    have h1 : poly y ≤ 1 := by
      simp only [poly]; rw [one_div_mul_eq_div, div_le_one hcard_pos]; exact hle
    exact ⟨by linarith, by linarith⟩

/-! ### Appendix A.2: Skiena–Sundaram Deterministic & Unbounded-Error Hidden String Upper Bounds -/

/-- Whether a Boolean list `s` occurs as a contiguous substring of `x : BitString n`. -/
def isListSubstring {n : ℕ} (s : List Bool) (x : BitString n) : Prop :=
  ∃ (i : ℕ) (hi : i + s.length ≤ n), ∀ j : Fin s.length, x ⟨i + j.1, by omega⟩ = s[j.1]

/-- Whether a Boolean list `s` occurs as a suffix of `x : BitString n`. -/
def isListSuffix {n : ℕ} (s : List Bool) (x : BitString n) : Prop :=
  ∃ (hs : s.length ≤ n), ∀ j : Fin s.length, x ⟨n - s.length + j.1, by omega⟩ = s[j.1]

/-- Convert a Boolean list `s` of length `≤ n` to a `SubstrQuery n`. -/
private def listToSubstrQuery (n : ℕ) (s : List Bool) (hs : s.length ≤ n) : SubstrQuery n :=
  ⟨⟨s.length, Nat.lt_succ_of_le hs⟩, fun j => s[j.1]⟩

private lemma isSubstring_listToSubstrQuery {n : ℕ} (s : List Bool) (hs : s.length ≤ n)
    (x : BitString n) :
    isSubstring (listToSubstrQuery n s hs) x = true ↔ isListSubstring s x := by
  rw [isSubstring_eq_true_iff]
  dsimp only [listToSubstrQuery, isListSubstring]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i.1, by omega, hi⟩
  · rintro ⟨i, hle, hi⟩; exact ⟨⟨i, by omega⟩, hi⟩

/-- Phase 2 of Skiena–Sundaram: assuming `s` is a right-maximal suffix of `x`, extend `s` to the
left `rem` times using 1 query per extension (`false :: s`). -/
private noncomputable def hsPhase2 (n t : ℕ) : (rem : ℕ) → (s : List Bool) →
    DecisionTree (Fin (2 ^ (n + 1) - 1)) (BitString t)
  | 0, s => .leaf (fun j => if h : j.1 < s.length then s[j.1] else false)
  | rem + 1, s =>
    if h : (false :: s).length ≤ n then
      .node (equivSubstrFin n (listToSubstrQuery n (false :: s) h))
        (hsPhase2 n t rem (true :: s))
        (hsPhase2 n t rem (false :: s))
    else
      .leaf (fun j => if h : j.1 < s.length then s[j.1] else false)

private lemma depth_hsPhase2 (n t rem : ℕ) (s : List Bool) :
    (hsPhase2 n t rem s).depth ≤ rem := by
  induction rem generalizing s with
  | zero => simp [hsPhase2]
  | succ rem ih =>
    simp only [hsPhase2]
    split_ifs
    · simp only [DecisionTree.depth_node]
      have h1 := ih (true :: s)
      have h2 := ih (false :: s)
      omega
    · simp

/-- Phase 1 of Skiena–Sundaram: extend `s` to the right (`s ++ [false]` or `s ++ [true]`); if
neither occurs, `s` is right-maximal (hence a unique suffix of `x`), so switch to Phase 2. -/
private noncomputable def hsPhase1 (n t : ℕ) : (rem : ℕ) → (s : List Bool) →
    DecisionTree (Fin (2 ^ (n + 1) - 1)) (BitString t)
  | 0, s => .leaf (fun j => if h : j.1 < s.length then s[j.1] else false)
  | rem + 1, s =>
    if h : (s ++ [false]).length ≤ n then
      .node (equivSubstrFin n (listToSubstrQuery n (s ++ [false]) h))
        (.node (equivSubstrFin n (listToSubstrQuery n (s ++ [true]) (by simpa using h)))
          (hsPhase2 n t (rem + 1) s)
          (hsPhase1 n t rem (s ++ [true])))
        (hsPhase1 n t rem (s ++ [false]))
    else
      .leaf (fun j => if h : j.1 < s.length then s[j.1] else false)

private lemma depth_hsPhase1 (n t rem : ℕ) (s : List Bool) :
    (hsPhase1 n t rem s).depth ≤ 2 * rem + 1 := by
  induction rem generalizing s with
  | zero => simp [hsPhase1]
  | succ rem ih =>
    simp only [hsPhase1]
    split_ifs
    · simp only [DecisionTree.depth_node]
      have h1 := depth_hsPhase2 n t (rem + 1) s
      have h2 := ih (s ++ [true])
      have h3 := ih (s ++ [false])
      omega
    · simp

private lemma eval_hsPhase2 {n t : ℕ} (ht : t ≤ n) (x : BitString n) :
    ∀ (rem : ℕ) (s : List Bool),
      s.length + rem = t → isListSuffix s x →
      (∀ b : Bool, ¬isListSubstring (s ++ [b]) x) →
      ∃ (i : ℕ) (hi : i + t ≤ n),
        ∀ j : Fin t, x ⟨i + j.1, by omega⟩ = (hsPhase2 n t rem s).eval (hsVector x) j := by
  intro rem
  induction rem with
  | zero =>
    intro s hslen hsuf _
    obtain ⟨_, hsuf_eq⟩ := hsuf
    refine ⟨n - t, by omega, fun j => ?_⟩
    have hlt : j.1 < s.length := by omega
    simp only [hsPhase2, DecisionTree.eval, hlt, ↓reduceDIte]
    have h1 := hsuf_eq ⟨j.1, hlt⟩
    simpa only [show s.length = t by omega] using h1
  | succ rem ih =>
    intro s hslen hsuf hmax
    obtain ⟨_, hsuf_eq⟩ := hsuf
    have hlen : (false :: s).length ≤ n := by simp; omega
    simp only [hsPhase2, hlen, ↓reduceDIte, DecisionTree.eval, hsVector_equivSubstrFin]
    let bStar : Bool := x ⟨n - 1 - s.length, by omega⟩
    have hbStar_suf : isListSuffix (bStar :: s) x := by
      refine ⟨by simp; omega, fun ⟨k, hk⟩ => ?_⟩
      cases k with
      | zero =>
        simp only [List.length_cons, List.getElem_cons_zero, bStar]
        congr 1; ext; dsimp only; omega
      | succ m =>
        simp only [List.length_cons, List.getElem_cons_succ]
        have hm : m < s.length := by simp at hk; omega
        have h1 := hsuf_eq ⟨m, hm⟩
        convert h1 using 2
        ext; dsimp only; omega
    have hnot_other : ¬isListSubstring ((!bStar) :: s) x := by
      rintro ⟨i, hle, hmatch⟩
      simp only [List.length_cons] at hle
      by_cases hend : i + 1 + s.length < n
      · refine hmax (x ⟨i + 1 + s.length, hend⟩) ⟨i + 1, by simp; omega, fun j => ?_⟩
        by_cases hj : j.1 < s.length
        · have hm := hmatch ⟨j.1 + 1, by simp; omega⟩
          simp only [List.getElem_cons_succ] at hm
          rw [List.getElem_append_left hj, ← hm]
          congr 1; ext; dsimp only; omega
        · have hj_eq : j.1 = s.length := by have := j.2; simp at this; omega
          simp only [hj_eq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      · have hi_eq : i = n - 1 - s.length := by omega
        have hm0 := hmatch ⟨0, by simp⟩
        simp only [List.getElem_cons_zero, add_zero] at hm0
        have hb : x ⟨i, by omega⟩ = bStar := by simp only [bStar]; congr 1; ext; exact hi_eq
        rw [hb] at hm0
        cases bStar <;> simp at hm0
    have hmax_next : ∀ c : Bool, ¬isListSubstring ((bStar :: s) ++ [c]) x := by
      rintro c ⟨i, hle, hmatch⟩
      refine hmax c ⟨i + 1, by simp at hle ⊢; omega, fun j => ?_⟩
      have hj2 : j.1 < s.length + 1 := by simpa using j.2
      have hlen1 : j.1 + 1 < ((bStar :: s) ++ [c]).length := by simp; omega
      have hm := hmatch ⟨j.1 + 1, hlen1⟩
      have hge : ((bStar :: s) ++ [c])[j.1 + 1]'hlen1 = (s ++ [c])[j.1] := by
        simp only [List.cons_append, List.getElem_cons_succ]
      rw [← hge, ← hm]
      congr 1; ext; dsimp only; omega
    cases hb : bStar
    · have ⟨_, hbStar_eq⟩ := hbStar_suf
      have hsub_f : isSubstring (listToSubstrQuery n (false :: s) hlen) x = true :=
        (isSubstring_listToSubstrQuery (false :: s) hlen x).mpr
          ⟨n - (false :: s).length, by simp; omega, by simpa [hb] using hbStar_eq⟩
      rw [hsub_f]
      exact ih (false :: s) (by simp; omega) (by simpa [hb] using hbStar_suf)
        (by simpa [hb] using hmax_next)
    · have hsub_f : isSubstring (listToSubstrQuery n (false :: s) hlen) x = false := by
        rw [Bool.eq_false_iff]; intro ht'
        have := (isSubstring_listToSubstrQuery (false :: s) hlen x).mp ht'
        exact hnot_other (by simpa [hb] using this)
      rw [hsub_f]
      exact ih (true :: s) (by simp; omega) (by simpa [hb] using hbStar_suf)
        (by simpa [hb] using hmax_next)

private lemma eval_hsPhase1 {n t : ℕ} (ht : t ≤ n) (x : BitString n) :
    ∀ (rem : ℕ) (s : List Bool),
      s.length + rem = t → isListSubstring s x →
      ∃ (i : ℕ) (hi : i + t ≤ n),
        ∀ j : Fin t, x ⟨i + j.1, by omega⟩ = (hsPhase1 n t rem s).eval (hsVector x) j := by
  intro rem
  induction rem with
  | zero =>
    intro s hslen ⟨i, hle, hmatch⟩
    refine ⟨i, by omega, fun j => ?_⟩
    have hlt : j.1 < s.length := by omega
    simp only [hsPhase1, DecisionTree.eval, hlt, ↓reduceDIte]
    exact hmatch ⟨j.1, hlt⟩
  | succ rem ih =>
    intro s hslen hsub
    have hlen : (s ++ [false]).length ≤ n := by simp; omega
    simp only [hsPhase1, hlen, ↓reduceDIte, DecisionTree.eval, hsVector_equivSubstrFin]
    cases hf : isSubstring (listToSubstrQuery n (s ++ [false]) hlen) x
    · cases htr : isSubstring (listToSubstrQuery n (s ++ [true]) (by simpa using hlen)) x
      · have hmax : ∀ b : Bool, ¬isListSubstring (s ++ [b]) x := by
          intro b hb
          cases b
          · have := (isSubstring_listToSubstrQuery (s ++ [false]) hlen x).mpr hb
            rw [hf] at this; exact Bool.false_ne_true this
          · have := (isSubstring_listToSubstrQuery (s ++ [true]) (by simpa using hlen) x).mpr hb
            rw [htr] at this; exact Bool.false_ne_true this
        obtain ⟨i, hle, hmatch⟩ := hsub
        have hi_eq : i + s.length = n := by
          by_contra hlt
          have hlt' : i + s.length < n := by omega
          refine hmax (x ⟨i + s.length, hlt'⟩) ⟨i, by simp; omega, fun j => ?_⟩
          by_cases hj : j.1 < s.length
          · rw [List.getElem_append_left hj]; exact hmatch ⟨j.1, hj⟩
          · have hj_eq : j.1 = s.length := by have := j.2; simp at this; omega
            simp only [hj_eq, List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_cons_zero]
        have hsuf : isListSuffix s x := ⟨by omega, fun j => by
          have := hmatch j; convert this using 2; ext; dsimp only; omega⟩
        exact eval_hsPhase2 ht x (rem + 1) s hslen hsuf hmax
      · exact ih (s ++ [true]) (by simp; omega)
          ((isSubstring_listToSubstrQuery (s ++ [true]) (by simpa using hlen) x).mp htr)
    · exact ih (s ++ [false]) (by simp; omega)
        ((isSubstring_listToSubstrQuery (s ++ [false]) hlen x).mp hf)

/-- Deterministic `(≤ 2 * t + 1)`-query Skiena–Sundaram prefix tree finding a length-`t` substring
of `x : BitString n` from `hsVector x`. -/
noncomputable def hsPrefixTree (n t : ℕ) : DecisionTree (Fin (2 ^ (n + 1) - 1)) (BitString t) :=
  hsPhase1 n t t []

/-- `hsPrefixTree n t` has depth at most `2 * t + 1` (hence `≤ 2 * t + 2`). -/
theorem depth_hsPrefixTree (n t : ℕ) : (hsPrefixTree n t).depth ≤ 2 * t + 1 :=
  depth_hsPhase1 n t t []

/-- For every `t ≤ n` and `x : BitString n`, `(hsPrefixTree n t).eval (hsVector x)` occurs as a
contiguous length-`t` substring of `x`. -/
theorem eval_hsPrefixTree_isSubstring {n t : ℕ} (ht : t ≤ n) (x : BitString n) :
    ∃ (i : ℕ) (hi : i + t ≤ n),
      ∀ j : Fin t, x ⟨i + j.1, by omega⟩ = (hsPrefixTree n t).eval (hsVector x) j :=
  eval_hsPhase1 ht x t [] (by simp) ⟨0, by simp, fun j => j.elim0⟩

/-- **Appendix A.2 `Theorem*` (Skiena–Sundaram 1995, `main.tex:1011`)**:
For every `n : ℕ`, there exists an explicit deterministic query algorithm (`DecisionTree`) of depth
at most `2 * n + 2` that reconstructs every hidden string `x : BitString n` from its substring
oracle `hsVector x`. -/
theorem skiena_sundaram_hiddenString_reconstruct (n : ℕ) :
    ∃ T : DecisionTree (Fin (2 ^ (n + 1) - 1)) (BitString n),
      T.depth ≤ 2 * n + 2 ∧ ∀ x : BitString n, T.eval (hsVector x) = x := by
  refine ⟨hsPrefixTree n n, (depth_hsPrefixTree n n).trans (by omega), fun x => ?_⟩
  obtain ⟨i, hle, hmatch⟩ := eval_hsPrefixTree_isSubstring (t := n) le_rfl x
  have hi0 : i = 0 := by omega
  funext j
  have := hmatch j
  simpa only [hi0, zero_add] using this.symm

/-- Insert a length-`t` substring `sub` into an `(n - t)`-bit string `rest` at split index
`pos : Fin (n - t + 1)`. -/
private def insertSubstring {n t : ℕ} (ht : t ≤ n) (sub : BitString t)
    (rest : BitString (n - t)) (pos : Fin (n - t + 1)) : BitString n :=
  fun j =>
    if h1 : j.1 < pos.1 then rest ⟨j.1, by omega⟩
    else if h2 : j.1 < pos.1 + t then sub ⟨j.1 - pos.1, by omega⟩
    else rest ⟨j.1 - t, by omega⟩

/-- **Appendix A.2 (Hidden String Unbounded-Error Reconstruction)**:
For every `t ≤ n`, there is a family of depth-`≤ 2 * t + 1` deterministic query trees indexed by
`(pos, rest) : Fin (n - t + 1) × BitString (n - t)` that reconstructs every `x : BitString n` from
`hsVector x` with probability at least `1 / ((n - t + 1) * 2 ^ (n - t))`. -/
theorem hsRandReconstruct_prob {n t : ℕ} (ht : t ≤ n) :
    ∃ T : (Fin (n - t + 1) × BitString (n - t)) →
        DecisionTree (Fin (2 ^ (n + 1) - 1)) (BitString n),
      (∀ pr, (T pr).depth ≤ 2 * t + 1) ∧
      ∀ x : BitString n,
        (1 : ℝ) / (((n - t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - t)) ≤
          ((PMF.uniformOfFintype (Fin (n - t + 1) × BitString (n - t))).toOuterMeasure
            {pr | (T pr).eval (hsVector x) = x}).toReal := by
  classical
  refine ⟨fun pr => mapTree (fun sub => insertSubstring ht sub pr.2 pr.1) (hsPrefixTree n t),
    fun pr => by rw [depth_mapTree]; exact depth_hsPrefixTree n t, fun x => ?_⟩
  obtain ⟨i, hle, hmatch⟩ := eval_hsPrefixTree_isSubstring ht x
  let posStar : Fin (n - t + 1) := ⟨i, by omega⟩
  let restStar : BitString (n - t) :=
    fun j => if h : j.1 < i then x ⟨j.1, by omega⟩ else x ⟨j.1 + t, by omega⟩
  have hhit : (mapTree (fun sub => insertSubstring ht sub restStar posStar)
      (hsPrefixTree n t)).eval (hsVector x) = x := by
    rw [eval_mapTree]
    funext j
    simp only [insertSubstring, posStar, restStar]
    by_cases h1 : j.1 < i
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : j.1 < i + t
      · simp only [h1, h2, ↓reduceDIte]
        have := hmatch ⟨j.1 - i, by omega⟩
        convert this.symm using 2; ext; dsimp only; omega
      · have h3 : ¬(j.1 - t < i) := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
  have hsub : ({(posStar, restStar)} : Set (Fin (n - t + 1) × BitString (n - t))) ⊆
      {pr | (mapTree (fun sub => insertSubstring ht sub pr.2 pr.1)
        (hsPrefixTree n t)).eval (hsVector x) = x} := by
    intro pr hpr
    simp only [Set.mem_singleton_iff] at hpr
    subst hpr; exact hhit
  have hmono := ENNReal.toReal_mono
    (Cslib.Probability.PMF.toOuterMeasure_ne_top
      (PMF.uniformOfFintype (Fin (n - t + 1) × BitString (n - t))) _)
    (MeasureTheory.measure_mono
      (μ := (PMF.uniformOfFintype (Fin (n - t + 1) × BitString (n - t))).toOuterMeasure) hsub)
  refine le_trans ?_ hmono
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
    PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    one_div, le_refl]

/-- Verify whether candidate `x' : BitString n` equals `x` via a single full-length substring
query: outputs `parity n x'` if verified, else `coin`. -/
private noncomputable def hsVerifyLeaf {n : ℕ} (coin : Bool) (x' : BitString n) :
    DecisionTree (Fin (2 ^ (n + 1) - 1)) Bool :=
  let q : SubstrQuery n := ⟨⟨n, Nat.lt_succ_self n⟩, x'⟩
  .node (equivSubstrFin n q) (.leaf coin) (.leaf (parity n x'))

private lemma eval_hsVerifyLeaf {n : ℕ} (coin : Bool) (x' x : BitString n) :
    (hsVerifyLeaf coin x').eval (hsVector x) = if x' = x then parity n x else coin := by
  simp only [hsVerifyLeaf, DecisionTree.eval, hsVector_equivSubstrFin]
  have hiff : isSubstring ⟨⟨n, Nat.lt_succ_self n⟩, x'⟩ x = true ↔ x' = x := by
    simp only [isSubstring_eq_true_iff]
    constructor
    · rintro ⟨i, hi⟩
      have hi0 : i.1 = 0 := by have := i.2; omega
      funext j; have := hi j; simpa only [hi0, zero_add] using this.symm
    · rintro rfl; exact ⟨⟨0, by omega⟩, fun j => by simp⟩
  by_cases heq : x' = x
  · rw [hiff.mpr heq]; simp [heq]
  · have hf : isSubstring ⟨⟨n, Nat.lt_succ_self n⟩, x'⟩ x = false :=
      Bool.eq_false_iff.mpr (mt hiff.mp heq)
    rw [hf]; simp [heq]

/-- **Appendix A.2 (Hidden String Unbounded-Error Decision Upper Bound)**:
For every `t ≤ n`, letting `γ = 1 / (2 * (n - t + 1) * 2 ^ (n - t))`, there is a `(2 * t + 2)`-query
randomized algorithm (hence a degree-`≤ 2 * t + 2` bounded approximating polynomial) computing
`HS_{2^{n+1}-1}` on `hiddenStringDomain n` with error at most `1 / 2 - γ`:
`partialApproxDegree (1 / 2 - γ) (hiddenStringDomain n) (hiddenString n) ≤ 2 * t + 2`. -/
theorem hiddenString_partialApproxDegree_ub {n t : ℕ} (ht : t ≤ n) :
    let γ : ℝ := 1 / (2 * ((n - t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - t))
    partialApproxDegree (1 / 2 - γ) (hiddenStringDomain n) (hiddenString n) ≤ 2 * t + 2 := by
  classical
  intro γ
  let R := (Fin (n - t + 1) × BitString (n - t)) × Bool
  let treeOf (rc : R) : DecisionTree (Fin (2 ^ (n + 1) - 1)) Bool :=
    bindTree (fun sub => hsVerifyLeaf rc.2 (insertSubstring ht sub rc.1.2 rc.1.1))
      (hsPrefixTree n t)
  have hdepth (rc : R) : (treeOf rc).depth ≤ 2 * t + 2 :=
    (depth_bindTree _ (fun _ => by simp [hsVerifyLeaf]) _).trans
      (Nat.add_le_add_right (depth_hsPrefixTree n t) 1)
  let poly (y : BitString (2 ^ (n + 1) - 1)) : ℝ :=
    (1 / (Fintype.card R : ℝ)) * ∑ rc : R, bitVal ℝ ((treeOf rc).eval y)
  have hcardR : (Fintype.card R : ℝ) = 2 * ((n - t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - t) := by
    simp only [R, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    push_cast; ring
  have hpoly_deg : poly ∈ lowDegree ℝ (Fin (2 ^ (n + 1) - 1)) (2 * t + 2) := by
    have hsmul : poly = (1 / (Fintype.card R : ℝ)) • ∑ rc : R,
        (fun y => bitVal ℝ ((treeOf rc).eval y)) := by
      funext y; simp [poly, Finset.sum_apply]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun rc _ =>
      lowDegree_mono (hdepth rc) (DecisionTree.comp_eval_mem_lowDegree (bitVal ℝ) (treeOf rc)))
  refine partialApproxDegree_le_of_mem_lowDegree hpoly_deg ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [hiddenString_hsVector]
    let good : Finset (Fin (n - t + 1) × BitString (n - t)) :=
      univ.filter fun pr =>
        insertSubstring ht ((hsPrefixTree n t).eval (hsVector x)) pr.2 pr.1 = x
    have hgood_pos : 1 ≤ #good := by
      obtain ⟨i, hle, hmatch⟩ := eval_hsPrefixTree_isSubstring ht x
      let posStar : Fin (n - t + 1) := ⟨i, by omega⟩
      let restStar : BitString (n - t) :=
        fun j => if h : j.1 < i then x ⟨j.1, by omega⟩ else x ⟨j.1 + t, by omega⟩
      have hmem : (posStar, restStar) ∈ good := by
        simp only [good, mem_filter, mem_univ, true_and]
        funext j
        simp only [insertSubstring, posStar, restStar]
        by_cases h1 : j.1 < i
        · simp only [h1, ↓reduceDIte]
        · by_cases h2 : j.1 < i + t
          · simp only [h1, h2, ↓reduceDIte]
            have := hmatch ⟨j.1 - i, by omega⟩
            convert this.symm using 2; ext; dsimp only; omega
          · have h3 : ¬(j.1 - t < i) := by omega
            simp only [h1, h2, h3, ↓reduceDIte]
            congr 1; ext; dsimp only; omega
      exact Finset.one_le_card.mpr ⟨_, hmem⟩
    let M : ℕ := Fintype.card (Fin (n - t + 1) × BitString (n - t))
    have hM_val : (M : ℝ) = ((n - t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - t) := by
      simp only [M, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
      push_cast; rfl
    have hgood_le : #good ≤ M := by
      simpa [M] using Finset.card_le_univ good
    have hsum : ∑ rc : R, bitVal ℝ ((treeOf rc).eval (hsVector x)) =
        2 * (#good : ℝ) * bitVal ℝ (parity n x) + ((M : ℝ) - (#good : ℝ)) := by
      rw [Fintype.sum_prod_type]
      have hterm (pr : Fin (n - t + 1) × BitString (n - t)) :
          ∑ c : Bool, bitVal ℝ ((treeOf (pr, c)).eval (hsVector x)) =
            if pr ∈ good then 2 * bitVal ℝ (parity n x) else 1 := by
        rw [Fintype.sum_bool]
        simp only [treeOf, eval_bindTree, eval_hsVerifyLeaf, good, mem_filter, mem_univ, true_and]
        split_ifs
        · ring
        · simp only [bitVal_true, bitVal_false]; norm_num
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have hcomp : #(univ.filter fun pr => pr ∉ good) = M - #good := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (univ : Finset (Fin (n - t + 1) × BitString (n - t)))) (fun pr => pr ∈ good)
        have hf1 : (univ.filter fun pr => pr ∈ good) = good := by ext; simp
        rw [hf1, card_univ] at htot
        omega
      have hf1 : (univ.filter fun pr => pr ∈ good) = good := by ext; simp
      rw [hf1, hcomp, Nat.cast_sub hgood_le]; ring
    have hval : poly (hsVector x) =
        (2 * (#good : ℝ) * bitVal ℝ (parity n x) + ((M : ℝ) - (#good : ℝ))) / (2 * (M : ℝ)) := by
      simp only [poly, hsum, hcardR, hM_val]; ring
    have hM_pos : (0 : ℝ) < M := by rw [hM_val]; positivity
    have hgoodR_ge : (1 : ℝ) ≤ #good := by exact_mod_cast hgood_pos
    have hgoodR_le : (#good : ℝ) ≤ M := by exact_mod_cast hgood_le
    have hγ_eq : γ = 1 / (2 * (M : ℝ)) := by simp only [γ, hM_val]; ring
    rw [hval, hγ_eq]
    cases parity n x
    · simp only [bitVal_false, mul_zero, zero_add, sub_zero]
      rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 / 2 - 1 / (2 * (M : ℝ))) * (2 * (M : ℝ)) = (M : ℝ) - 1 := by
        field_simp [hM_pos.ne']
      linarith
    · simp only [bitVal_true, mul_one]
      have hdiff : (2 * (#good : ℝ) + ((M : ℝ) - (#good : ℝ))) / (2 * (M : ℝ)) - 1 =
          -(((M : ℝ) - (#good : ℝ)) / (2 * (M : ℝ))) := by
        field_simp [hM_pos.ne']; ring
      rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 / 2 - 1 / (2 * (M : ℝ))) * (2 * (M : ℝ)) = (M : ℝ) - 1 := by
        field_simp [hM_pos.ne']
      linarith
  · intro y
    have hnn : 0 ≤ ∑ rc : R, bitVal ℝ ((treeOf rc).eval y) :=
      Finset.sum_nonneg fun rc _ => by cases (treeOf rc).eval y <;> simp
    have hle : ∑ rc : R, bitVal ℝ ((treeOf rc).eval y) ≤ Fintype.card R := by
      calc ∑ rc : R, bitVal ℝ ((treeOf rc).eval y)
          ≤ ∑ _rc : R, (1 : ℝ) := Finset.sum_le_sum fun rc _ => by cases (treeOf rc).eval y <;> simp
        _ = Fintype.card R := by simp
    have hcard_pos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
    have hγ_le : γ ≤ 1 / 2 := by
      have h1 : (1 : ℝ) ≤ ((n - t + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - t) := by
        have ha : (1 : ℝ) ≤ ((n - t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n - t)
        have hb : (1 : ℝ) ≤ (2 : ℝ) ^ (n - t) := by
          exact_mod_cast Nat.one_le_two_pow (n := n - t)
        nlinarith
      simp only [γ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h0 : 0 ≤ poly y := by simp only [poly]; positivity
    have h1 : poly y ≤ 1 := by
      simp only [poly]; rw [one_div_mul_eq_div, div_le_one hcard_pos]; exact hle
    exact ⟨by linarith, by linarith⟩

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete intended-domain non-vacuity witness on `n = 4`: the zero string `x₀ = 0000` and
single-one string `x₁ = 1000` lie in the domains of `OS_{16}`, `HS_{31}`, `AHS_{56}`, and the
good bases `goodBaseOS 4`, `goodBaseOSPlus 4`, and `goodBaseAHS 4`, attaining both Boolean outputs
`false` and `true` with distinct oracle encodings. -/
theorem intended_domain_nonvacuity_witness :
    let x₀ : BitString 4 := fun _ => false
    let x₁ : BitString 4 := fun i => decide (i.1 = 0)
    osVector x₀ ∈ orderedSearchDomain 4 ∧ osVector x₁ ∈ orderedSearchDomain 4 ∧
      orderedSearch 4 (osVector x₀) = false ∧ orderedSearch 4 (osVector x₁) = true ∧
    hsVector x₀ ∈ hiddenStringDomain 4 ∧ hsVector x₁ ∈ hiddenStringDomain 4 ∧
      hiddenString 4 (hsVector x₀) = false ∧ hiddenString 4 (hsVector x₁) = true ∧
    ahsVector x₀ ∈ anchoredHiddenStringDomain 4 ∧ ahsVector x₁ ∈ anchoredHiddenStringDomain 4 ∧
      anchoredHiddenString 4 (ahsVector x₀) = false ∧
      anchoredHiddenString 4 (ahsVector x₁) = true ∧
    Nonempty (goodBaseOS 4).Sample ∧ Nonempty (goodBaseOSPlus 4).Sample ∧
      Nonempty (goodBaseAHS 4).Sample := by
  intro x₀ x₁
  have hp0 : parity 4 x₀ = false := by decide
  have hp1 : parity 4 x₁ = true := by decide
  refine ⟨⟨x₀, rfl⟩, ⟨x₁, rfl⟩, by rw [orderedSearch_osVector, hp0],
    by rw [orderedSearch_osVector, hp1],
    ⟨x₀, rfl⟩, ⟨x₁, rfl⟩, by rw [hiddenString_hsVector, hp0],
    by rw [hiddenString_hsVector, hp1],
    ⟨x₀, rfl⟩, ⟨x₁, rfl⟩, by rw [anchoredHiddenString_ahsVector, hp0],
    by rw [anchoredHiddenString_ahsVector, hp1],
    inferInstance, inferInstance, inferInstance⟩

end Papers.arxiv_2303_03921
