module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kushagra Chatterjee, Biswadeep Sen, Yuhao
   Wang, "Online fair division with arbitrary entitlements", arXiv:2304.08864,
   https://arxiv.org/abs/2304.08864. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08864.Defs
import CslibFrontier.Probability.PMF
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strategy-Proofness Results for Online Fair Division Mechanisms

Formalization of all strategy-proofness theorems (positive and negative) from Sections 3.2.1
and 5 of *Online fair division with arbitrary entitlements* (`arXiv:2304.08864`,
`main.tex:406-439` and `main.tex:549-585`).

## Main results

* `Papers.arxiv_2304_08864.weightedLike_isDominantStrategyProof` &
  `weightedLike_isStrategyProof` (Theorem 9, `main.tex:551`): Weighted LIKE is strategy-proof
  (in fact dominant-strategy incentive compatible) even with general nonnegative utilities.
* `Papers.arxiv_2304_08864.like_isStrategyProof` (Theorem 1, `main.tex:410`,
  ): LIKE is strategy-proof.
* `Papers.arxiv_2304_08864.weightedBalancedLike_two_agents_isDominantStrategyProof` &
  `weightedBalancedLike_two_agents_isStrategyProof` (Theorem 10, `main.tex:560`): Weighted
  Balanced LIKE is strategy-proof for `2` agents with `0/1` utilities under arbitrary positive
  entitlements (proved via backward induction on the two-agent value function, which also yields
  adaptive strategy-proofness `wblTwoValue_adaptive_le_sincere`).
* `Papers.arxiv_2304_08864.balancedLike_two_agents_isStrategyProof` (Theorem 2, `main.tex:414`,
  ): Balanced LIKE is strategy-proof for `2` agents
  with `0/1` utilities.
* `Papers.arxiv_2304_08864.balancedLike_not_strategyProof_three_agents` &
  `balancedLike_not_strategyProof_of_three_le` (Theorem 3, `main.tex:424`,
  ): Balanced LIKE (and hence Weighted Balanced LIKE) is not
  strategy-proof for `n ≥ 3` agents even with `0/1` utilities (`9/8 < 5/4`).
* `Papers.arxiv_2304_08864.balancedLike_not_strategyProof_general_utilities` (Theorem 4,
  `main.tex:432`, ): Balanced LIKE (and hence Weighted
  Balanced LIKE) is not strategy-proof for `2` agents with general utilities (`1/2 < 3/4`).
-/

public section

namespace Papers.arxiv_2304_08864

open Cslib.GameTheory.FairDivision.Indivisible
open scoped BigOperators

/-! ### Part 1: Strategy-proofness of Weighted LIKE and LIKE (Theorems 9 and 1) -/

/-- **Theorem 9** (`main.tex:551-559`): The Weighted LIKE mechanism is dominant-strategy
incentive compatible for arbitrary positive entitlements and arbitrary nonnegative additive
utilities. -/
theorem weightedLike_isDominantStrategyProof {n m : ℕ} (w : Entitlements n)
    (W : AdditiveValuation n m ℝ) :
    IsDominantStrategyProofOn (weightedLikePMF w) W := by
  rw [isDominantStrategyProofOn_iff]
  intro bids i b_i
  simp only [expectedUtility_weightedLike]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hpos : 0 < W.weight i k
  · have hsin : sincereBids W i k = true := (sincereBids_eq_true_iff W i k).2 hpos
    have hmem_sin : i ∈ bidders (Function.update bids i (sincereBids W i)) k := by
      simp [mem_bidders, hsin]
    by_cases hbi : b_i k = true
    · have hb_eq : bidders (Function.update bids i b_i) k =
          bidders (Function.update bids i (sincereBids W i)) k := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [mem_bidders, hbi, hsin]
        · simp [mem_bidders, hji]
      rw [hb_eq]
    · have hnot : i ∉ bidders (Function.update bids i b_i) k := by
        simp [mem_bidders, hbi]
      simp only [hnot, hmem_sin, ↓reduceIte, zero_mul]
      have hB : (bidders (Function.update bids i (sincereBids W i)) k).Nonempty := ⟨i, hmem_sin⟩
      have htot : 0 < ∑ l ∈ bidders (Function.update bids i (sincereBids W i)) k, w.weight l :=
        w.sum_weight_pos hB
      exact mul_nonneg (div_nonneg (w.weight_nonneg i) htot.le) (W.weight_nonneg i k)
  · have hzero : W.weight i k = 0 := IsZeroOneValuation.eq_zero_of_not_pos hpos
    simp [hzero]

/-- **Theorem 9** (`main.tex:551-559`): The Weighted LIKE mechanism is strategy-proof even with
general nonnegative additive utilities. -/
theorem weightedLike_isStrategyProof {n m : ℕ} (w : Entitlements n)
    (W : AdditiveValuation n m ℝ) :
    IsStrategyProofOn (weightedLikePMF w) W :=
  (weightedLike_isDominantStrategyProof w W).isStrategyProofOn

/-- **Theorem 1** (`main.tex:410-412`, ): The equal-entitlement LIKE
mechanism is strategy-proof (even with general nonnegative additive utilities). -/
theorem like_isStrategyProof {n m : ℕ} (W : AdditiveValuation n m ℝ) :
    IsStrategyProofOn (likePMF (n := n) (m := m)) W := by
  rw [likePMF_eq_fun]
  exact weightedLike_isStrategyProof (Entitlements.equal n) W

/-! ### Part 2: Strategy-proofness of 2-agent Weighted Balanced LIKE (Theorems 10 and 2) -/

/-- Tie-breaking probability that agent `1` wins a contested round under Weighted Balanced LIKE
with positive entitlements `w₁, w₂` at bundle counts `(x, y)`. -/
noncomputable def wblTwoWinProb (w₁ w₂ : ℝ) (x y : ℕ) : ℝ :=
  if (x : ℝ) / w₁ < (y : ℝ) / w₂ then 1
  else if (y : ℝ) / w₂ < (x : ℝ) / w₁ then 0
  else 1 / 2

private theorem wblTwoWinProb_nonneg (w₁ w₂ : ℝ) (x y : ℕ) :
    0 ≤ wblTwoWinProb w₁ w₂ x y := by
  unfold wblTwoWinProb
  split_ifs <;> norm_num

private theorem wblTwoWinProb_le_one (w₁ w₂ : ℝ) (x y : ℕ) :
    wblTwoWinProb w₁ w₂ x y ≤ 1 := by
  unfold wblTwoWinProb
  split_ifs <;> norm_num

private theorem wblTwoWinProb_antitone_left {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (x y : ℕ) :
    wblTwoWinProb w₁ w₂ (x + 1) y ≤ wblTwoWinProb w₁ w₂ x y := by
  have hlt : (x : ℝ) / w₁ < ((x + 1 : ℕ) : ℝ) / w₁ := by
    apply div_lt_div_of_pos_right _ hw₁
    exact_mod_cast Nat.lt_succ_self x
  unfold wblTwoWinProb
  split_ifs <;> linarith

private theorem wblTwoWinProb_monotone_right {w₁ w₂ : ℝ} (hw₂ : 0 < w₂) (x y : ℕ) :
    wblTwoWinProb w₁ w₂ x y ≤ wblTwoWinProb w₁ w₂ x (y + 1) := by
  have hlt : (y : ℝ) / w₂ < ((y + 1 : ℕ) : ℝ) / w₂ := by
    apply div_lt_div_of_pos_right _ hw₂
    exact_mod_cast Nat.lt_succ_self y
  unfold wblTwoWinProb
  split_ifs <;> linarith

/-- Expected remaining utility for agent `1` under 2-agent Weighted Balanced LIKE when agent `1`
bids sincerely on a list of remaining rounds `(u₁, b₂)` starting at counts `(x, y)`. -/
noncomputable def wblTwoSincereValue (w₁ w₂ : ℝ) : List (Bool × Bool) → ℕ → ℕ → ℝ
  | [], _, _ => 0
  | (false, false) :: rest, x, y => wblTwoSincereValue w₁ w₂ rest x y
  | (false, true) :: rest, x, y => wblTwoSincereValue w₁ w₂ rest x (y + 1)
  | (true, false) :: rest, x, y => 1 + wblTwoSincereValue w₁ w₂ rest (x + 1) y
  | (true, true) :: rest, x, y =>
    let p := wblTwoWinProb w₁ w₂ x y
    p * (1 + wblTwoSincereValue w₁ w₂ rest (x + 1) y) +
      (1 - p) * wblTwoSincereValue w₁ w₂ rest x (y + 1)

/-- Expected remaining utility for agent `1` under 2-agent Weighted Balanced LIKE for an arbitrary
(possibly adaptive) bidding policy `π : ℕ → ℕ → ℕ → Bool` on remaining rounds `(u₁, b₂)` starting
at counts `(x, y)` (indexed by remaining round count). -/
noncomputable def wblTwoPolicyValue (w₁ w₂ : ℝ) (π : ℕ → ℕ → ℕ → Bool) :
    List (Bool × Bool) → ℕ → ℕ → ℝ
  | [], _, _ => 0
  | (u₁, b₂) :: rest, x, y =>
    let val : ℝ := if u₁ then 1 else 0
    match π rest.length x y, b₂ with
    | false, false => wblTwoPolicyValue w₁ w₂ π rest x y
    | false, true => wblTwoPolicyValue w₁ w₂ π rest x (y + 1)
    | true, false => val + wblTwoPolicyValue w₁ w₂ π rest (x + 1) y
    | true, true =>
      let p := wblTwoWinProb w₁ w₂ x y
      p * (val + wblTwoPolicyValue w₁ w₂ π rest (x + 1) y) +
        (1 - p) * wblTwoPolicyValue w₁ w₂ π rest x (y + 1)

private theorem convex_comb_mono {p q a₁ a₂ b₁ b₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpq : p ≤ q) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hba : b₂ ≤ a₂) :
    p * a₁ + (1 - p) * b₁ ≤ q * a₂ + (1 - q) * b₂ := by
  have h1 : p * a₁ + (1 - p) * b₁ ≤ p * a₂ + (1 - p) * b₂ := by
    nlinarith
  have h2 : p * a₂ + (1 - p) * b₂ ≤ q * a₂ + (1 - q) * b₂ := by
    nlinarith
  exact h1.trans h2

/-- The three backward-induction structural inequalities for `wblTwoSincereValue`:
1. Antitone in own count `x`;
2. Monotone in opponent count `y`;
3. Dropping one item now (`(x, y+1)` vs `(x+1, y)`) increases future value by at most `1`. -/
private theorem wblTwoSincereValue_invariants {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    ∀ (L : List (Bool × Bool)) (x y : ℕ),
      wblTwoSincereValue w₁ w₂ L (x + 1) y ≤ wblTwoSincereValue w₁ w₂ L x y ∧
      wblTwoSincereValue w₁ w₂ L x y ≤ wblTwoSincereValue w₁ w₂ L x (y + 1) ∧
      wblTwoSincereValue w₁ w₂ L x (y + 1) ≤ 1 + wblTwoSincereValue w₁ w₂ L (x + 1) y
  | [], _, _ => by simp [wblTwoSincereValue]
  | (false, false) :: rest, x, y => wblTwoSincereValue_invariants hw₁ hw₂ rest x y
  | (false, true) :: rest, x, y => wblTwoSincereValue_invariants hw₁ hw₂ rest x (y + 1)
  | (true, false) :: rest, x, y => by
    obtain ⟨h1, h2, h3⟩ := wblTwoSincereValue_invariants hw₁ hw₂ rest (x + 1) y
    simp only [wblTwoSincereValue]
    exact ⟨by linarith, by linarith, by linarith⟩
  | (true, true) :: rest, x, y => by
    have ih := wblTwoSincereValue_invariants hw₁ hw₂ rest
    have hxy := ih x y
    have hx1y := ih (x + 1) y
    have hxy1 := ih x (y + 1)
    simp only [wblTwoSincereValue]
    refine ⟨?_, ?_, ?_⟩
    · exact convex_comb_mono
        (wblTwoWinProb_nonneg w₁ w₂ (x + 1) y) (wblTwoWinProb_le_one w₁ w₂ (x + 1) y)
        (wblTwoWinProb_antitone_left hw₁ x y)
        (by linarith [hx1y.1]) hxy1.1 hxy.2.2
    · exact convex_comb_mono
        (wblTwoWinProb_nonneg w₁ w₂ x y) (wblTwoWinProb_le_one w₁ w₂ x y)
        (wblTwoWinProb_monotone_right hw₂ x y)
        (by linarith [hx1y.2.1]) hxy1.2.1 hxy1.2.2
    · have hp_xy1_0 := wblTwoWinProb_nonneg w₁ w₂ x (y + 1)
      have hp_xy1_1 := wblTwoWinProb_le_one w₁ w₂ x (y + 1)
      have hp_x1y_0 := wblTwoWinProb_nonneg w₁ w₂ (x + 1) y
      have hp_x1y_1 := wblTwoWinProb_le_one w₁ w₂ (x + 1) y
      have hle_top :
          wblTwoWinProb w₁ w₂ x (y + 1) * (1 + wblTwoSincereValue w₁ w₂ rest (x + 1) (y + 1)) +
            (1 - wblTwoWinProb w₁ w₂ x (y + 1)) * wblTwoSincereValue w₁ w₂ rest x (y + 2) ≤
            1 + wblTwoSincereValue w₁ w₂ rest (x + 1) (y + 1) := by
        nlinarith [hxy1.2.2]
      have hge_bot :
          wblTwoSincereValue w₁ w₂ rest (x + 1) (y + 1) ≤
            wblTwoWinProb w₁ w₂ (x + 1) y * (1 + wblTwoSincereValue w₁ w₂ rest (x + 2) y) +
              (1 - wblTwoWinProb w₁ w₂ (x + 1) y) *
                wblTwoSincereValue w₁ w₂ rest (x + 1) (y + 1) := by
        nlinarith [hx1y.2.2]
      linarith

/-- Adaptive dominant-strategy optimality of sincere bidding for 2-agent Weighted Balanced LIKE
with `0/1` utilities and arbitrary positive entitlements `w₁, w₂ > 0`. -/
theorem wblTwoValue_adaptive_le_sincere {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (π : ℕ → ℕ → ℕ → Bool) :
    ∀ (L : List (Bool × Bool)) (x y : ℕ),
      wblTwoPolicyValue w₁ w₂ π L x y ≤ wblTwoSincereValue w₁ w₂ L x y
  | [], _, _ => le_rfl
  | (u₁, b₂) :: rest, x, y => by
    have ih := fun x' y' ↦ wblTwoValue_adaptive_le_sincere hw₁ hw₂ π rest x' y'
    obtain ⟨h_dec_x, h_inc_y, h_step⟩ := wblTwoSincereValue_invariants hw₁ hw₂ rest x y
    have hp0 := wblTwoWinProb_nonneg w₁ w₂ x y
    have hp1 := wblTwoWinProb_le_one w₁ w₂ x y
    cases u₁ <;> cases b₂ <;> cases hπ : π rest.length x y <;>
      simp only [wblTwoPolicyValue, wblTwoSincereValue, hπ, Bool.false_eq_true, ↓reduceIte,
        zero_add]
    · exact ih x y
    · exact (ih (x + 1) y).trans h_dec_x
    · exact ih x (y + 1)
    · have h1 := ih (x + 1) y
      have h2 := ih x (y + 1)
      have h3 : wblTwoSincereValue w₁ w₂ rest (x + 1) y ≤
          wblTwoSincereValue w₁ w₂ rest x (y + 1) := h_dec_x.trans h_inc_y
      nlinarith
    · exact (ih x y).trans (h_inc_y.trans h_step)
    · linarith [ih (x + 1) y]
    · have h1 := ih x (y + 1)
      nlinarith
    · have h1 := ih (x + 1) y
      have h2 := ih x (y + 1)
      nlinarith

/-- Expected remaining utility for agent `1` under non-adaptive bid vector `(u₁, b₁, b₂)` list. -/
private noncomputable def wblTwoNonAdaptiveValue (w₁ w₂ : ℝ) :
    List (Bool × Bool × Bool) → ℕ → ℕ → ℝ
  | [], _, _ => 0
  | (u₁, b₁, b₂) :: rest, x, y =>
    let val : ℝ := if u₁ then 1 else 0
    match b₁, b₂ with
    | false, false => wblTwoNonAdaptiveValue w₁ w₂ rest x y
    | false, true => wblTwoNonAdaptiveValue w₁ w₂ rest x (y + 1)
    | true, false => val + wblTwoNonAdaptiveValue w₁ w₂ rest (x + 1) y
    | true, true =>
      let p := wblTwoWinProb w₁ w₂ x y
      p * (val + wblTwoNonAdaptiveValue w₁ w₂ rest (x + 1) y) +
        (1 - p) * wblTwoNonAdaptiveValue w₁ w₂ rest x (y + 1)

private theorem wblTwoNonAdaptiveValue_eq_policyValue (w₁ w₂ : ℝ)
    (L : List (Bool × Bool × Bool)) (b_fn : ℕ → Bool)
    (hb : ∀ (r : ℕ) (h : r < L.length), (L[r]'h).2.1 = b_fn (L.length - 1 - r)) :
    ∀ x y : ℕ,
      wblTwoNonAdaptiveValue w₁ w₂ L x y =
        wblTwoPolicyValue w₁ w₂ (fun rem _ _ ↦ b_fn rem)
          (L.map fun t ↦ (t.1, t.2.2)) x y := by
  induction L with
  | nil => intro x y; rfl
  | cons hd tl ih =>
    rcases hd with ⟨u₁, b₁, b₂⟩
    intro x y
    have h0 : b₁ = b_fn tl.length := by
      simpa using hb 0 (Nat.zero_lt_succ tl.length)
    have htl : ∀ (r : ℕ) (h : r < tl.length), (tl[r]'h).2.1 = b_fn (tl.length - 1 - r) := by
      intro r hr
      have h' := hb (r + 1) (Nat.succ_lt_succ hr)
      have hlen : ((u₁, b₁, b₂) :: tl).length - 1 - (r + 1) = tl.length - 1 - r := by
        simp; omega
      rw [hlen] at h'
      exact h'
    simp only [List.map_cons, wblTwoNonAdaptiveValue, wblTwoPolicyValue, List.length_map, ← h0]
    cases b₁ <;> cases b₂ <;> simp [ih htl]

/-- The other agent `j ≠ i` in a 2-agent system. -/
private def otherAgent (i : Fin 2) : Fin 2 :=
  if i = 0 then 1 else 0

private theorem otherAgent_ne (i : Fin 2) : otherAgent i ≠ i := by
  fin_cases i <;> decide

private theorem eq_or_eq_otherAgent (i a : Fin 2) : a = i ∨ a = otherAgent i := by
  fin_cases i <;> fin_cases a <;> simp [otherAgent]

/-- Step-probability characterization of 2-agent Weighted Balanced LIKE at count vector `c`. -/
private theorem wbl_two_step_sum (w : Entitlements 2) (c : Fin 2 → ℕ) (B : Finset (Fin 2))
    (i : Fin 2) (f : Option (Fin 2) → ℝ) :
    let j := otherAgent i
    ∑ o : Option (Fin 2), (weightedBalancedLikeStepPMF w c B o).toReal * f o =
      match decide (i ∈ B), decide (j ∈ B) with
      | false, false => f none
      | false, true => f (some j)
      | true, false => f (some i)
      | true, true =>
        let p := wblTwoWinProb (w.weight i) (w.weight j) (c i) (c j)
        p * f (some i) + (1 - p) * f (some j) := by
  intro j
  have hji : j ≠ i := otherAgent_ne i
  have hall : ∀ a : Fin 2, a = i ∨ a = j := eq_or_eq_otherAgent i
  rw [Fintype.sum_option]
  have hsum2 : ∑ a : Fin 2,
      (weightedBalancedLikeStepPMF w c B (some a)).toReal * f (some a) =
      (weightedBalancedLikeStepPMF w c B (some i)).toReal * f (some i) +
      (weightedBalancedLikeStepPMF w c B (some j)).toReal * f (some j) := by
    fin_cases i
    · rw [Fin.sum_univ_two]
      rfl
    · rw [Fin.sum_univ_two, add_comm]
      rfl
  rw [hsum2]
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B
  · -- Both `i` and `j` bid
    have hB : B.Nonempty := ⟨i, hi⟩
    have hnone : (weightedBalancedLikeStepPMF w c B none).toReal = 0 := by
      simp [weightedBalancedLikeStepPMF_apply_none w c hB]
    rw [hnone, zero_mul, zero_add]
    simp only [decide_eq_true hi, decide_eq_true hj]
    rw [weightedBalancedLikeStepPMF_apply_some_toReal w c B hB i,
      weightedBalancedLikeStepPMF_apply_some_toReal w c B hB j]
    unfold wblTwoWinProb
    by_cases hlt : (c i : ℝ) / w.weight i < (c j : ℝ) / w.weight j
    · have hmin : minLoadBidders w c B hB = {i} := by
        ext a
        rw [mem_minLoadBidders_iff, Finset.mem_singleton]
        rcases hall a with rfl | rfl
        · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨hi, fun l hl ↦ by
            rcases hall l with rfl | rfl
            · exact le_rfl
            · exact hlt.le⟩⟩
        · exact ⟨fun ⟨_, hle⟩ ↦ absurd (hle i hi) (not_le.2 hlt), fun h ↦ absurd h hji⟩
      simp [hmin, hlt, hji]
    · by_cases hgt : (c j : ℝ) / w.weight j < (c i : ℝ) / w.weight i
      · have hmin : minLoadBidders w c B hB = {j} := by
          ext a
          rw [mem_minLoadBidders_iff, Finset.mem_singleton]
          rcases hall a with rfl | rfl
          · exact ⟨fun ⟨_, hle⟩ ↦ absurd (hle j hj) (not_le.2 hgt), fun h ↦ absurd h.symm hji⟩
          · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨hj, fun l hl ↦ by
              rcases hall l with rfl | rfl
              · exact hgt.le
              · exact le_rfl⟩⟩
        simp [hmin, hlt, hgt, hji.symm]
      · have heq : (c i : ℝ) / w.weight i = (c j : ℝ) / w.weight j :=
          le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
        have hmin : minLoadBidders w c B hB = {i, j} := by
          ext a
          rw [mem_minLoadBidders_iff]
          rcases hall a with rfl | rfl
          · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨hi, fun l _ ↦ by
              rcases hall l with rfl | rfl <;> simp [heq]⟩⟩
          · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨hj, fun l _ ↦ by
              rcases hall l with rfl | rfl <;> simp [heq]⟩⟩
        have hcard : (minLoadBidders w c B hB).card = 2 := by
          rw [hmin, Finset.card_pair hji.symm]
        have hi_mem : i ∈ minLoadBidders w c B hB := by rw [hmin]; simp
        have hj_mem : j ∈ minLoadBidders w c B hB := by rw [hmin]; simp
        simp only [hlt, hgt, hi_mem, hj_mem, hcard, ↓reduceIte]
        norm_num
  · -- Only `i` bids
    have hB : B = {i} := by
      ext a
      rcases hall a with rfl | rfl <;> simp [hi, hj, hji]
    have hBne : B.Nonempty := ⟨i, hi⟩
    have hnone : (weightedBalancedLikeStepPMF w c B none).toReal = 0 := by
      simp [weightedBalancedLikeStepPMF_apply_none w c hBne]
    have hmin : minLoadBidders w c B hBne = {i} := by
      ext a
      rw [mem_minLoadBidders_iff, hB, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, fun l hl ↦ by
        rw [Finset.mem_singleton] at hl; rw [ha, hl]⟩⟩
    rw [hnone, zero_mul, zero_add,
      weightedBalancedLikeStepPMF_apply_some_toReal w c B hBne i,
      weightedBalancedLikeStepPMF_apply_some_toReal w c B hBne j, hmin]
    simp [decide_eq_true hi, decide_eq_false hj, hji]
  · -- Only `j` bids
    have hB : B = {j} := by
      ext a
      rcases hall a with rfl | rfl <;> simp [hi, hj, hji.symm]
    have hBne : B.Nonempty := ⟨j, hj⟩
    have hnone : (weightedBalancedLikeStepPMF w c B none).toReal = 0 := by
      simp [weightedBalancedLikeStepPMF_apply_none w c hBne]
    have hmin : minLoadBidders w c B hBne = {j} := by
      ext a
      rw [mem_minLoadBidders_iff, hB, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, fun l hl ↦ by
        rw [Finset.mem_singleton] at hl; rw [ha, hl]⟩⟩
    rw [hnone, zero_mul, zero_add,
      weightedBalancedLikeStepPMF_apply_some_toReal w c B hBne i,
      weightedBalancedLikeStepPMF_apply_some_toReal w c B hBne j, hmin]
    simp [decide_eq_false hi, decide_eq_true hj, hji.symm]
  · -- Neither bids
    have hB : B = ∅ := by
      ext a
      rcases hall a with rfl | rfl <;> simp [hi, hj]
    subst hB
    simp [weightedBalancedLikeStepPMF_empty]

/-- Bridge connecting `expectedUtility` under `wblFromCountsPMF` (for `n = 2` and `0/1` utilities)
to `wblTwoNonAdaptiveValue`. -/
private theorem expectedUtility_wblFromCounts_two {w : Entitlements 2} (i : Fin 2) :
    ∀ {m : ℕ} (c : Fin 2 → ℕ) (W : AdditiveValuation 2 m ℝ) (_ : IsZeroOneValuation W)
      (bids : BidProfile 2 m),
      expectedUtility ((wblFromCountsPMF w c bids).map traceToAllocation) W i i =
        wblTwoNonAdaptiveValue (w.weight i) (w.weight (otherAgent i))
          (List.ofFn fun k : Fin m ↦ (sincereBids W i k, bids i k, bids (otherAgent i) k))
          (c i) (c (otherAgent i))
  | 0, c, W, _, bids => by
    rw [expectedUtility_wblFromCounts_zero]
    rfl
  | m + 1, c, W, h01, bids => by
    let j := otherAgent i
    have hji : j ≠ i := otherAgent_ne i
    rw [expectedUtility_wblFromCounts_succ]
    have h01' : IsZeroOneValuation
        ⟨fun a r ↦ W.weight a r.succ, fun a r ↦ W.weight_nonneg a r.succ⟩ :=
      (isZeroOneValuation_iff _).2 fun a r ↦ (isZeroOneValuation_iff W).1 h01 a r.succ
    have hih : ∀ o : Option (Fin 2),
        expectedUtility
          ((wblFromCountsPMF w (fun a ↦ c a + if o = some a then 1 else 0)
            (fun a r ↦ bids a r.succ)).map traceToAllocation)
          ⟨fun a r ↦ W.weight a r.succ, fun a r ↦ W.weight_nonneg a r.succ⟩ i i =
        wblTwoNonAdaptiveValue (w.weight i) (w.weight j)
          (List.ofFn fun k : Fin m ↦
            (sincereBids W i k.succ, bids i k.succ, bids j k.succ))
          (c i + if o = some i then 1 else 0) (c j + if o = some j then 1 else 0) := fun o ↦ by
      have hsinc : ∀ k : Fin m,
          sincereBids ⟨fun a r ↦ W.weight a r.succ, fun a r ↦ W.weight_nonneg a r.succ⟩ i k =
            sincereBids W i k.succ := fun k ↦ by
        apply Bool.eq_iff_iff.2
        rw [sincereBids_eq_true_iff, sincereBids_eq_true_iff]
      simpa [hsinc, j] using
        expectedUtility_wblFromCounts_two (w := w) i
          (fun a ↦ c a + if o = some a then 1 else 0)
          ⟨fun a r ↦ W.weight a r.succ, fun a r ↦ W.weight_nonneg a r.succ⟩ h01'
          (fun a r ↦ bids a r.succ)
    simp_rw [hih]
    rw [wbl_two_step_sum w c (bidders bids 0) i]
    have hval0 : W.weight i 0 = if sincereBids W i 0 then 1 else 0 := by
      cases hs : sincereBids W i 0
      · simp [(sincereBids_eq_false_iff W i 0).1 hs]
      · simp [h01.eq_one_of_pos ((sincereBids_eq_true_iff W i 0).1 hs)]
    have hdi : decide (i ∈ bidders bids 0) = bids i 0 := by simp [mem_bidders]
    have hdj : decide (j ∈ bidders bids 0) = bids j 0 := by simp [mem_bidders]
    rw [List.ofFn_succ, hdi, hdj, hval0]
    cases hb_i : bids i 0 <;> cases hb_j : bids j 0 <;>
      simp [wblTwoNonAdaptiveValue, j, hji, hji.symm]

/-- **Theorem 10** (`main.tex:560-578`): The Weighted Balanced LIKE mechanism is dominant-strategy
incentive compatible for `2` agents with `0/1` utilities and arbitrary positive entitlements. -/
theorem weightedBalancedLike_two_agents_isDominantStrategyProof {m : ℕ} (w : Entitlements 2)
    (W : AdditiveValuation 2 m ℝ) (h01 : IsZeroOneValuation W) :
    IsDominantStrategyProofOn (weightedBalancedLikePMF w) W := by
  rw [isDominantStrategyProofOn_iff]
  intro bids i b_i
  have hji : otherAgent i ≠ i := otherAgent_ne i
  simp only [weightedBalancedLikePMF_eq_map, ← wblFromCountsPMF_zero_eq_tracePMF]
  rw [expectedUtility_wblFromCounts_two i (fun _ ↦ 0) W h01 (Function.update bids i b_i),
    expectedUtility_wblFromCounts_two i (fun _ ↦ 0) W h01
      (Function.update bids i (sincereBids W i))]
  let L_mis := List.ofFn fun k : Fin m ↦
    (sincereBids W i k, Function.update bids i b_i i k,
      Function.update bids i b_i (otherAgent i) k)
  let L_sin := List.ofFn fun k : Fin m ↦
    (sincereBids W i k, Function.update bids i (sincereBids W i) i k,
      Function.update bids i (sincereBids W i) (otherAgent i) k)
  let L_base := List.ofFn fun k : Fin m ↦ (sincereBids W i k, bids (otherAgent i) k)
  have hmap_mis : (L_mis.map fun t ↦ (t.1, t.2.2)) = L_base := by
    simp [L_mis, L_base, List.map_ofFn, Function.comp_def, hji]
  have hsin_eq : wblTwoNonAdaptiveValue (w.weight i) (w.weight (otherAgent i)) L_sin 0 0 =
      wblTwoSincereValue (w.weight i) (w.weight (otherAgent i)) L_base 0 0 := by
    have hgen : ∀ (L : List (Bool × Bool)) (x y : ℕ),
        wblTwoNonAdaptiveValue (w.weight i) (w.weight (otherAgent i))
          (L.map fun t ↦ (t.1, t.1, t.2)) x y =
        wblTwoSincereValue (w.weight i) (w.weight (otherAgent i)) L x y := by
      intro L
      induction L with
      | nil => intro x y; rfl
      | cons hd tl ih =>
        rcases hd with ⟨u₁, b₂⟩
        intro x y
        cases u₁ <;> cases b₂ <;>
          simp [wblTwoNonAdaptiveValue, wblTwoSincereValue, ih]
    have hL_sin : L_sin = L_base.map fun t ↦ (t.1, t.1, t.2) := by
      simp [L_sin, L_base, List.map_ofFn, Function.comp_def, hji]
    rw [hL_sin]
    exact hgen L_base 0 0
  let b_fn : ℕ → Bool := fun rem ↦
    if h : m - 1 - rem < m then b_i ⟨m - 1 - rem, h⟩ else false
  have hmis_eq : wblTwoNonAdaptiveValue (w.weight i) (w.weight (otherAgent i)) L_mis 0 0 =
      wblTwoPolicyValue (w.weight i) (w.weight (otherAgent i)) (fun rem _ _ ↦ b_fn rem)
        L_base 0 0 := by
    rw [← hmap_mis]
    refine wblTwoNonAdaptiveValue_eq_policyValue (w.weight i) (w.weight (otherAgent i)) L_mis
      b_fn ?_ 0 0
    intro r hr
    have hrm : r < m := by simpa [L_mis] using hr
    have hidx : m - 1 - (m - 1 - r) = r := by omega
    simp [L_mis, b_fn, hidx, hrm]
  rw [hmis_eq, hsin_eq]
  exact wblTwoValue_adaptive_le_sincere (w.weight_pos i) (w.weight_pos (otherAgent i)) _ L_base 0 0

/-- **Theorem 10** (`main.tex:560-578`): The Weighted Balanced LIKE mechanism is strategy-proof
for `2` agents with `0/1` utilities and arbitrary positive entitlements. -/
theorem weightedBalancedLike_two_agents_isStrategyProof {m : ℕ} (w : Entitlements 2)
    (W : AdditiveValuation 2 m ℝ) (h01 : IsZeroOneValuation W) :
    IsStrategyProofOn (weightedBalancedLikePMF w) W :=
  (weightedBalancedLike_two_agents_isDominantStrategyProof w W h01).isStrategyProofOn

/-- **Theorem 2** (`main.tex:414-416`, ): The
equal-entitlement Balanced LIKE mechanism is strategy-proof for `2` agents with `0/1`
utilities. -/
theorem balancedLike_two_agents_isStrategyProof {m : ℕ}
    (W : AdditiveValuation 2 m ℝ) (h01 : IsZeroOneValuation W) :
    IsStrategyProofOn (balancedLikePMF (n := 2) (m := m)) W := by
  rw [balancedLikePMF_eq_fun]
  exact weightedBalancedLike_two_agents_isStrategyProof (Entitlements.equal 2) W h01

/-! ### Part 3: Negative strategy-proofness results (Theorems 3 and 4) -/

/-- Counterexample valuation for Theorem 3 (`main.tex:429`): `n ≥ 3` agents, `3` items; agent `0`
values all 3 items at `1`, agent `1` values items `0, 2` at `1`, agent `2` values item `1` at `1`,
and any additional agents `≥ 3` have `0` utility for all items. -/
def thm3Valuation (n : ℕ) : AdditiveValuation n 3 ℝ :=
  zeroOneValuationOfBool fun a k ↦
    if a.val = 0 then true
    else if a.val = 1 then k ≠ 1
    else if a.val = 2 then k = 1
    else false

theorem thm3Valuation_isZeroOne (n : ℕ) : IsZeroOneValuation (thm3Valuation n) :=
  isZeroOneValuation_zeroOneValuationOfBool _

private theorem wbl_step_sum_singleton {n : ℕ} (w : Entitlements n) (c : Fin n → ℕ)
    {B : Finset (Fin n)} {a : Fin n} (hB : B.Nonempty) (hmin : minLoadBidders w c B hB = {a})
    (f : Option (Fin n) → ℝ) :
    ∑ o : Option (Fin n), (weightedBalancedLikeStepPMF w c B o).toReal * f o = f (some a) := by
  rw [Fintype.sum_option, weightedBalancedLikeStepPMF_apply_none w c hB]
  simp only [ENNReal.toReal_zero, zero_mul, zero_add]
  rw [Finset.sum_eq_single a]
  · rw [weightedBalancedLikeStepPMF_apply_some_toReal w c B hB a, hmin]
    simp
  · intro x _ hxa
    rw [weightedBalancedLikeStepPMF_apply_some_toReal w c B hB x, hmin]
    simp [hxa]
  · intro h; exact absurd (Finset.mem_univ a) h

private theorem wbl_step_sum_pair {n : ℕ} (w : Entitlements n) (c : Fin n → ℕ)
    {B : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b) (hB : B.Nonempty)
    (hmin : minLoadBidders w c B hB = {a, b}) (f : Option (Fin n) → ℝ) :
    ∑ o : Option (Fin n), (weightedBalancedLikeStepPMF w c B o).toReal * f o =
      (1 / 2 : ℝ) * f (some a) + (1 / 2 : ℝ) * f (some b) := by
  rw [Fintype.sum_option, weightedBalancedLikeStepPMF_apply_none w c hB]
  simp only [ENNReal.toReal_zero, zero_mul, zero_add]
  have hsub : ∀ x ∈ (Finset.univ : Finset (Fin n)), x ∉ ({a, b} : Finset (Fin n)) →
      (weightedBalancedLikeStepPMF w c B (some x)).toReal * f (some x) = 0 := by
    intro x _ hx
    rw [weightedBalancedLikeStepPMF_apply_some_toReal w c B hB x, hmin]
    simp [hx]
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}) hsub, Finset.sum_pair hab]
  rw [weightedBalancedLikeStepPMF_apply_some_toReal w c B hB a,
    weightedBalancedLikeStepPMF_apply_some_toReal w c B hB b, hmin,
    Finset.card_pair hab]
  simp

private theorem eqMinBidders_pair_eq {n : ℕ} (c : Fin n → ℕ) (a b : Fin n) (hcab : c a = c b) :
    minLoadBidders (Entitlements.equal n) c {a, b} (Finset.insert_nonempty a {b}) = {a, b} := by
  ext x
  rw [mem_minLoadBidders_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Entitlements.equal_weight, div_one]
  constructor
  · exact fun h ↦ h.1
  · intro hx
    refine ⟨hx, fun l hl ↦ ?_⟩
    rcases hx with rfl | rfl <;> rcases hl with rfl | rfl <;> simp [hcab]

private theorem eqMinBidders_pair_lt {n : ℕ} (c : Fin n → ℕ) (a b : Fin n) (hcab : c a < c b) :
    minLoadBidders (Entitlements.equal n) c {a, b} (Finset.insert_nonempty a {b}) = {a} := by
  ext x
  rw [mem_minLoadBidders_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Entitlements.equal_weight, div_one]
  constructor
  · rintro ⟨rfl | rfl, hle⟩
    · rfl
    · exfalso
      exact absurd (Nat.cast_le.1 (hle a (Or.inl rfl))) (not_le.2 hcab)
  · rintro rfl
    refine ⟨Or.inl rfl, fun l hl ↦ ?_⟩
    rcases hl with rfl | rfl
    · exact le_rfl
    · exact Nat.cast_le.2 hcab.le

private theorem eqMinBidders_pair_gt {n : ℕ} (c : Fin n → ℕ) (a b : Fin n) (hcba : c b < c a) :
    minLoadBidders (Entitlements.equal n) c {a, b} (Finset.insert_nonempty a {b}) = {b} := by
  ext x
  rw [mem_minLoadBidders_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Entitlements.equal_weight, div_one]
  constructor
  · rintro ⟨rfl | rfl, hle⟩
    · exfalso
      exact absurd (Nat.cast_le.1 (hle b (Or.inr rfl))) (not_le.2 hcba)
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, fun l hl ↦ ?_⟩
    rcases hl with rfl | rfl
    · exact Nat.cast_le.2 hcba.le
    · exact le_rfl

private theorem eqMinBidders_singleton {n : ℕ} (c : Fin n → ℕ) (a : Fin n) :
    minLoadBidders (Entitlements.equal n) c {a} (Finset.singleton_nonempty a) = {a} := by
  ext x
  rw [mem_minLoadBidders_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun l hl ↦ by
    rw [Finset.mem_singleton] at hl; rw [hx, hl]⟩⟩

/-- Exact sincere expected utility `9 / 8` for agent `0` in the Theorem 3 counterexample
(`main.tex:429`), valid for every `n ≥ 3`. -/
theorem thm3_sincere_expectedUtility {n : ℕ} (hn : 3 ≤ n) :
    let i0 : Fin n := ⟨0, by omega⟩
    expectedUtility (balancedLikePMF (sincereBids (thm3Valuation n)))
      (thm3Valuation n) i0 i0 = 9 / 8 := by
  intro i0
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let bids := sincereBids (thm3Valuation n)
  have hb0 : bidders bids 0 = {i0, i1} := by
    ext a
    simp only [bids, thm3Valuation, sincereBids_zeroOneValuationOfBool, mem_bidders,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1]
    by_cases h0 : a.val = 0 <;> by_cases h1 : a.val = 1 <;> by_cases h2 : a.val = 2 <;>
      simp [h0, h1, h2]
  have hb1 : bidders bids 1 = {i0, i2} := by
    ext a
    simp only [bids, thm3Valuation, sincereBids_zeroOneValuationOfBool, mem_bidders,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i2]
    by_cases h0 : a.val = 0 <;> by_cases h1 : a.val = 1 <;> by_cases h2 : a.val = 2 <;>
      simp [h0, h1, h2]
  have hb2 : bidders bids 2 = {i0, i1} := by
    ext a
    simp only [bids, thm3Valuation, sincereBids_zeroOneValuationOfBool, mem_bidders,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1]
    by_cases h0 : a.val = 0 <;> by_cases h1 : a.val = 1 <;> by_cases h2 : a.val = 2 <;>
      simp [h0, h1, h2]
  have hw0 : (thm3Valuation n).weight i0 0 = 1 := by simp [thm3Valuation, i0]
  have hw1 : (thm3Valuation n).weight i0 1 = 1 := by simp [thm3Valuation, i0]
  have hw2 : (thm3Valuation n).weight i0 2 = 1 := by simp [thm3Valuation, i0]
  have hr2 : ∀ c : Fin n → ℕ,
      expectedUtility
        ((wblFromCountsPMF (Entitlements.equal n) c (fun a (r : Fin 1) ↦ bids a r.succ.succ)).map
          traceToAllocation)
        ⟨fun a r ↦ (thm3Valuation n).weight a r.succ.succ,
         fun a r ↦ (thm3Valuation n).weight_nonneg a r.succ.succ⟩ i0 i0 =
        if c i0 < c i1 then 1 else if c i1 < c i0 then 0 else 1 / 2 := by
    intro c
    rw [expectedUtility_wblFromCounts_succ]
    have hbb : bidders (fun a (r : Fin 1) ↦ bids a r.succ.succ) 0 = bidders bids 2 :=
      bidders_ext fun _ ↦ rfl
    rw [hbb, hb2]
    by_cases hlt : c i0 < c i1
    · rw [wbl_step_sum_singleton _ _ (Finset.insert_nonempty i0 {i1})
        (eqMinBidders_pair_lt c i0 i1 hlt)]
      simp [hlt, expectedUtility_wblFromCounts_zero, hw2]
    · by_cases hgt : c i1 < c i0
      · rw [wbl_step_sum_singleton _ _ (Finset.insert_nonempty i0 {i1})
          (eqMinBidders_pair_gt c i0 i1 hgt)]
        simp [hlt, hgt, expectedUtility_wblFromCounts_zero, h01.symm]
      · have heq : c i0 = c i1 := le_antisymm (not_lt.1 hgt) (not_lt.1 hlt)
        rw [wbl_step_sum_pair _ _ h01 (Finset.insert_nonempty i0 {i1})
          (eqMinBidders_pair_eq c i0 i1 heq)]
        simp [hlt, hgt, expectedUtility_wblFromCounts_zero, hw2, h01.symm]
  simp only [balancedLikePMF_eq, weightedBalancedLikePMF_eq_map,
    ← wblFromCountsPMF_zero_eq_tracePMF]
  rw [expectedUtility_wblFromCounts_succ, hb0,
    wbl_step_sum_pair _ _ h01 (Finset.insert_nonempty i0 {i1}) (eqMinBidders_pair_eq _ i0 i1 rfl)]
  have hbr1 : expectedUtility
      ((wblFromCountsPMF (Entitlements.equal n)
        (fun a ↦ 0 + if some i0 = some a then 1 else 0)
        (fun a r ↦ bids a r.succ)).map traceToAllocation)
      ⟨fun a r ↦ (thm3Valuation n).weight a r.succ,
       fun a r ↦ (thm3Valuation n).weight_nonneg a r.succ⟩ i0 i0 = 0 := by
    rw [expectedUtility_wblFromCounts_succ]
    have hbb : bidders (fun a (r : Fin 2) ↦ bids a r.succ) 0 = bidders bids 1 :=
      bidders_ext fun _ ↦ rfl
    rw [hbb, hb1]
    have hgt : (0 + if some i0 = some i2 then 1 else 0) <
        (0 + if some i0 = some i0 then 1 else 0) := by simp [h02]
    rw [wbl_step_sum_singleton _ _ (Finset.insert_nonempty i0 {i2})
      (eqMinBidders_pair_gt _ i0 i2 hgt)]
    simp only [Option.some.injEq, h02.symm, ↓reduceIte, zero_add]
    rw [hr2]
    simp [h01, h12.symm]
  have hbr2 : expectedUtility
      ((wblFromCountsPMF (Entitlements.equal n)
        (fun a ↦ 0 + if some i1 = some a then 1 else 0)
        (fun a r ↦ bids a r.succ)).map traceToAllocation)
      ⟨fun a r ↦ (thm3Valuation n).weight a r.succ,
       fun a r ↦ (thm3Valuation n).weight_nonneg a r.succ⟩ i0 i0 = 5 / 4 := by
    rw [expectedUtility_wblFromCounts_succ]
    have hbb : bidders (fun a (r : Fin 2) ↦ bids a r.succ) 0 = bidders bids 1 :=
      bidders_ext fun _ ↦ rfl
    rw [hbb, hb1]
    have heq : (0 + if some i1 = some i0 then 1 else 0) =
        (0 + if some i1 = some i2 then 1 else 0) := by simp [h01.symm, h12]
    rw [wbl_step_sum_pair _ _ h02 (Finset.insert_nonempty i0 {i2})
      (eqMinBidders_pair_eq _ i0 i2 heq)]
    simp only [hr2, Option.some.injEq, ↓reduceIte, h02.symm, h01.symm, h01, h12.symm, zero_add]
    have h1eq : (Fin.succ (0 : Fin 2) : Fin 3) = 1 := rfl
    rw [h1eq, hw1]
    norm_num
  rw [hbr1, hbr2]
  simp only [Option.some.injEq, ↓reduceIte, h01.symm, hw0]
  norm_num

/-- Exact misreported expected utility `5 / 4` for agent `0` bidding only on items `1, 2` in the
Theorem 3 counterexample (`main.tex:429`), valid for every `n ≥ 3`. -/
theorem thm3_misreport_expectedUtility {n : ℕ} (hn : 3 ≤ n) :
    let i0 : Fin n := ⟨0, by omega⟩
    let b_lie : Fin 3 → Bool := fun k ↦ k ≠ 0
    expectedUtility (balancedLikePMF (Function.update (sincereBids (thm3Valuation n)) i0 b_lie))
      (thm3Valuation n) i0 i0 = 5 / 4 := by
  intro i0 b_lie
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let bids := Function.update (sincereBids (thm3Valuation n)) i0 b_lie
  have hb0 : bidders bids 0 = {i1} := by
    ext a
    by_cases ha0 : a = i0
    · subst ha0; simp [bids, b_lie, h01]
    · simp only [bids, Function.update_of_ne ha0, thm3Valuation,
        sincereBids_zeroOneValuationOfBool, mem_bidders, Finset.mem_singleton, Fin.ext_iff, i0, i1]
      have ha0v : a.val ≠ 0 := fun hv ↦ ha0 (Fin.ext hv)
      by_cases h1 : a.val = 1 <;> by_cases h2 : a.val = 2 <;>
        simp [ha0v, h1, h2]
  have hb1 : bidders bids 1 = {i0, i2} := by
    ext a
    by_cases ha0 : a = i0
    · subst ha0; simp [bids, b_lie]
    · simp only [bids, Function.update_of_ne ha0, thm3Valuation,
        sincereBids_zeroOneValuationOfBool, mem_bidders, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, i0, i2]
      have ha0v : a.val ≠ 0 := fun hv ↦ ha0 (Fin.ext hv)
      by_cases h1 : a.val = 1 <;> by_cases h2 : a.val = 2 <;>
        simp [ha0v, h1, h2]
  have hb2 : bidders bids 2 = {i0, i1} := by
    ext a
    by_cases ha0 : a = i0
    · subst ha0; simp [bids, b_lie]
    · simp only [bids, Function.update_of_ne ha0, thm3Valuation,
        sincereBids_zeroOneValuationOfBool, mem_bidders, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, i0, i1]
      have ha0v : a.val ≠ 0 := fun hv ↦ ha0 (Fin.ext hv)
      by_cases h1 : a.val = 1 <;> by_cases h2 : a.val = 2 <;>
        simp [ha0v, h1, h2]
  have hw1 : (thm3Valuation n).weight i0 1 = 1 := by simp [thm3Valuation, i0]
  have hw2 : (thm3Valuation n).weight i0 2 = 1 := by simp [thm3Valuation, i0]
  have hr2 : ∀ c : Fin n → ℕ, c i0 ≤ c i1 →
      expectedUtility
        ((wblFromCountsPMF (Entitlements.equal n) c (fun a (r : Fin 1) ↦ bids a r.succ.succ)).map
          traceToAllocation)
        ⟨fun a r ↦ (thm3Valuation n).weight a r.succ.succ,
         fun a r ↦ (thm3Valuation n).weight_nonneg a r.succ.succ⟩ i0 i0 =
        if c i0 < c i1 then 1 else 1 / 2 := by
    intro c hle
    rw [expectedUtility_wblFromCounts_succ]
    have hbb : bidders (fun a (r : Fin 1) ↦ bids a r.succ.succ) 0 = bidders bids 2 :=
      bidders_ext fun _ ↦ rfl
    rw [hbb, hb2]
    by_cases hlt : c i0 < c i1
    · rw [wbl_step_sum_singleton _ _ (Finset.insert_nonempty i0 {i1})
        (eqMinBidders_pair_lt c i0 i1 hlt)]
      simp [hlt, expectedUtility_wblFromCounts_zero, hw2]
    · have heq : c i0 = c i1 := le_antisymm hle (not_lt.1 hlt)
      rw [wbl_step_sum_pair _ _ h01 (Finset.insert_nonempty i0 {i1})
        (eqMinBidders_pair_eq c i0 i1 heq)]
      simp [hlt, expectedUtility_wblFromCounts_zero, hw2, h01.symm]
  simp only [balancedLikePMF_eq, weightedBalancedLikePMF_eq_map,
    ← wblFromCountsPMF_zero_eq_tracePMF]
  rw [expectedUtility_wblFromCounts_succ, hb0,
    wbl_step_sum_singleton _ _ (Finset.singleton_nonempty i1) (eqMinBidders_singleton _ i1)]
  simp only [Option.some.injEq, h01.symm, ↓reduceIte, zero_add]
  rw [expectedUtility_wblFromCounts_succ]
  have hbb1 : bidders (fun a (r : Fin 2) ↦ bids a r.succ) 0 = bidders bids 1 :=
    bidders_ext fun _ ↦ rfl
  rw [hbb1, hb1]
  have heq : (0 + if some i1 = some i0 then 1 else 0) =
      (0 + if some i1 = some i2 then 1 else 0) := by simp [h01.symm, h12]
  rw [wbl_step_sum_pair _ _ h02 (Finset.insert_nonempty i0 {i2})
    (eqMinBidders_pair_eq _ i0 i2 heq)]
  rw [hr2 _ (by simp [h01, h01.symm]), hr2 _ (by simp [h01.symm, h02.symm, h12.symm])]
  simp only [Option.some.injEq, ↓reduceIte, h02.symm, h01.symm, h01, h12.symm, zero_add]
  have h1eq : (Fin.succ (0 : Fin 2) : Fin 3) = 1 := rfl
  rw [h1eq, hw1]
  norm_num

/-- **Theorem 3** (`main.tex:424-430`, ): The Balanced LIKE
mechanism is not strategy-proof for any `n ≥ 3` agents even with `0/1` utilities. -/
theorem balancedLike_not_strategyProof_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ W : AdditiveValuation n 3 ℝ,
      IsZeroOneValuation W ∧ ¬ IsStrategyProofOn (balancedLikePMF (n := n) (m := 3)) W := by
  refine ⟨thm3Valuation n, thm3Valuation_isZeroOne n, fun hsp ↦ ?_⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let b_lie : Fin 3 → Bool := fun k ↦ k ≠ 0
  have hle := (isStrategyProofOn_iff _ _).1 hsp i0 b_lie
  rw [thm3_sincere_expectedUtility hn, thm3_misreport_expectedUtility hn] at hle
  norm_num at hle

/-- **Theorem 3** (`main.tex:424-430`, 3-agent instantiation): Balanced LIKE is not
strategy-proof for `3` agents with `0/1` utilities. -/
theorem balancedLike_not_strategyProof_three_agents :
    ∃ W : AdditiveValuation 3 3 ℝ,
      IsZeroOneValuation W ∧ ¬ IsStrategyProofOn (balancedLikePMF (n := 3) (m := 3)) W :=
  balancedLike_not_strategyProof_of_three_le le_rfl

/-- Counterexample valuation for Theorem 4 (`main.tex:437`): `2` agents, `2` items,
`u_0 = (1/2, 1/2)` and `u_1 = (1/4, 3/4)`. -/
noncomputable def thm4Valuation : AdditiveValuation 2 2 ℝ where
  weight i k :=
    match i.val, k.val with
    | 0, _ => 1 / 2
    | _, 0 => 1 / 4
    | _, _ => 3 / 4
  weight_nonneg i k := by
    fin_cases i <;> fin_cases k <;> norm_num

/-- Exact sincere expected utility `1 / 2` for agent `1` in the Theorem 4 counterexample
(`main.tex:437`). -/
theorem thm4_sincere_expectedUtility :
    expectedUtility (balancedLikePMF (sincereBids thm4Valuation))
      thm4Valuation (1 : Fin 2) (1 : Fin 2) = 1 / 2 := by
  have hb0 : bidders (sincereBids thm4Valuation) 0 = {0, 1} := by
    ext a
    rw [mem_bidders_sincereBids]
    fin_cases a <;> simp [thm4Valuation]
  have hb1 : bidders (sincereBids thm4Valuation) 1 = {0, 1} := by
    ext a
    rw [mem_bidders_sincereBids]
    fin_cases a <;> simp [thm4Valuation]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [balancedLikePMF_eq, weightedBalancedLikePMF_eq_map,
    ← wblFromCountsPMF_zero_eq_tracePMF]
  rw [expectedUtility_wblFromCounts_succ, hb0,
    wbl_step_sum_pair _ _ h01 (Finset.insert_nonempty 0 {1}) (eqMinBidders_pair_eq _ 0 1 rfl)]
  have hbr0 : expectedUtility
      ((wblFromCountsPMF (Entitlements.equal 2)
        (fun a ↦ 0 + if some (0 : Fin 2) = some a then 1 else 0)
        (fun a r ↦ sincereBids thm4Valuation a r.succ)).map traceToAllocation)
      ⟨fun a r ↦ thm4Valuation.weight a r.succ,
       fun a r ↦ thm4Valuation.weight_nonneg a r.succ⟩ 1 1 = 3 / 4 := by
    rw [expectedUtility_wblFromCounts_succ]
    have hbb : bidders (fun a (r : Fin 1) ↦ sincereBids thm4Valuation a r.succ) 0 =
        bidders (sincereBids thm4Valuation) 1 := bidders_ext fun _ ↦ rfl
    rw [hbb, hb1, wbl_step_sum_singleton _ _ (Finset.insert_nonempty 0 {1})
      (eqMinBidders_pair_gt _ 0 1 (by simp))]
    simp [expectedUtility_wblFromCounts_zero, thm4Valuation]
  have hbr1 : expectedUtility
      ((wblFromCountsPMF (Entitlements.equal 2)
        (fun a ↦ 0 + if some (1 : Fin 2) = some a then 1 else 0)
        (fun a r ↦ sincereBids thm4Valuation a r.succ)).map traceToAllocation)
      ⟨fun a r ↦ thm4Valuation.weight a r.succ,
       fun a r ↦ thm4Valuation.weight_nonneg a r.succ⟩ 1 1 = 0 := by
    rw [expectedUtility_wblFromCounts_succ]
    have hbb : bidders (fun a (r : Fin 1) ↦ sincereBids thm4Valuation a r.succ) 0 =
        bidders (sincereBids thm4Valuation) 1 := bidders_ext fun _ ↦ rfl
    rw [hbb, hb1, wbl_step_sum_singleton _ _ (Finset.insert_nonempty 0 {1})
      (eqMinBidders_pair_lt _ 0 1 (by simp))]
    simp [expectedUtility_wblFromCounts_zero]
  rw [hbr0, hbr1]
  simp [thm4Valuation]
  norm_num

/-- Exact misreported expected utility `3 / 4` for agent `1` bidding only on item `1` in the
Theorem 4 counterexample (`main.tex:437`). -/
theorem thm4_misreport_expectedUtility :
    let b_lie : Fin 2 → Bool := fun k ↦ k = 1
    expectedUtility (balancedLikePMF (Function.update (sincereBids thm4Valuation) 1 b_lie))
      thm4Valuation (1 : Fin 2) (1 : Fin 2) = 3 / 4 := by
  intro b_lie
  let bids := Function.update (sincereBids thm4Valuation) 1 b_lie
  have hb0 : bidders bids 0 = {0} := by
    ext a
    fin_cases a
    · simp [bids, mem_bidders, sincereBids_eq_true_iff, thm4Valuation]
    · simp [bids, b_lie, mem_bidders]
  have hb1 : bidders bids 1 = {0, 1} := by
    ext a
    fin_cases a
    · simp [bids, mem_bidders, sincereBids_eq_true_iff, thm4Valuation]
    · simp [bids, b_lie, mem_bidders]
  simp only [balancedLikePMF_eq, weightedBalancedLikePMF_eq_map,
    ← wblFromCountsPMF_zero_eq_tracePMF]
  rw [expectedUtility_wblFromCounts_succ, hb0,
    wbl_step_sum_singleton _ _ (Finset.singleton_nonempty 0) (eqMinBidders_singleton _ 0)]
  simp only [Option.some.injEq, Fin.reduceEq, ↓reduceIte, zero_add]
  rw [expectedUtility_wblFromCounts_succ]
  have hbb : bidders (fun a (r : Fin 1) ↦ bids a r.succ) 0 = bidders bids 1 :=
    bidders_ext fun _ ↦ rfl
  rw [hbb, hb1, wbl_step_sum_singleton _ _ (Finset.insert_nonempty 0 {1})
    (eqMinBidders_pair_gt _ 0 1 (by simp))]
  simp [expectedUtility_wblFromCounts_zero, thm4Valuation]

/-- **Theorem 4** (`main.tex:432-438`, ): The Balanced LIKE
mechanism (and hence Weighted Balanced LIKE) is not strategy-proof for `2` agents with general
nonnegative additive utilities. -/
theorem balancedLike_not_strategyProof_general_utilities :
    ∃ W : AdditiveValuation 2 2 ℝ,
      ¬ IsStrategyProofOn (balancedLikePMF (n := 2) (m := 2)) W := by
  refine ⟨thm4Valuation, fun hsp ↦ ?_⟩
  have hle := (isStrategyProofOn_iff _ _).1 hsp 1 (fun k ↦ k = 1)
  rw [thm4_sincere_expectedUtility, thm4_misreport_expectedUtility] at hle
  norm_num at hle

end Papers.arxiv_2304_08864
