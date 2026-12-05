module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Liam Pavlovic, Emanuele
   Viola, "On correlation bounds against polynomials", arXiv:2311.09370,
   https://arxiv.org/abs/2311.09370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09370.LowDegreeIndep
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Choose
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Quadratic Polynomials Maximize Complex Modular Correlation (`arXiv:2311.09370`, §5)

Formalizes Lemma 19, Lemma 20,
Lemma 21, **Theorem 5**, and its
extension to all real angles `φ ∈ ℝ` (Conjecture 2 for `d = 2`).
-/

public section

namespace Papers.arxiv_2311_09370

open Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

/-! ### Lemma 19 (`\label{lem:e2-upper-bound}`, `corr_may17.tex:1098-1102, 1579-1612`) -/

/-- Canonical linear decomposition `ℓ x = ℓ 0 + ∑ i ∈ T, bitVal (ZMod 2) (x i)` for any
`ℓ : BoolPoly n` with `IsLinearPoly n ℓ`. -/
theorem linearPoly_eq_const_add_sum_support {n : ℕ} {ℓ : BoolPoly n} (hℓ : IsLinearPoly n ℓ) :
    let T := univ.filter fun i : Fin n ↦ ℓ (singleBit i) + ℓ 0 = 1
    ∀ x : Cslib.BitString n, ℓ x = ℓ 0 + ∑ i ∈ T, bitVal (ZMod 2) (x i) := by
  intro T x
  let rhs : BoolPoly n := fun z ↦ ℓ 0 + ∑ i ∈ T, bitVal (ZMod 2) (z i)
  have hrhs : IsLinearPoly n rhs := by
    have hrhs_eq : rhs = constPoly n (ℓ 0) +
        ∑ i ∈ T, (fun z : Cslib.BitString n ↦ bitVal (ZMod 2) (z i)) := by
      funext z
      simp [rhs, Finset.sum_apply]
    rw [hrhs_eq]
    exact (lowDegree (ZMod 2) (Fin n) 1).add_mem (const_mem_lowDegree 1 _)
      ((lowDegree (ZMod 2) (Fin n) 1).sum_mem fun i _ ↦ bitVal_mem_lowDegree (R := ZMod 2) i)
  have hdiff : ℓ - rhs = 0 := by
    refine eq_zero_of_mem_lowDegree_of_forall_weight_le (Submodule.sub_mem _ hℓ hrhs) ?_
    intro z hz
    interval_cases hwz : weight z
    · have hz0 : z = 0 := by
        funext i; by_contra hzi
        have ht := Bool.eq_true_of_not_eq_false hzi
        have hp : 0 < weight z := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, ht⟩⟩
        omega
      subst hz0; simp [rhs, bitVal_false]
    · obtain ⟨i, hi⟩ := card_eq_one.mp hwz
      have hzi : z = singleBit i := funext fun m ↦ by
        have hm : m ∈ univ.filter (fun k ↦ z k = true) ↔ m = i := by rw [hi, mem_singleton]
        by_cases hmi : m = i
        · subst hmi; simpa using (mem_filter.mp (hm.mpr rfl)).2
        · have hnot : ¬ z m = true := fun ht ↦ hmi (hm.mp (mem_filter.mpr ⟨mem_univ m, ht⟩))
          rw [singleBit_of_ne hmi, Bool.eq_false_iff.mpr hnot]
      subst hzi
      simp only [Pi.sub_apply, rhs]
      by_cases hiT : i ∈ T
      · have hsum : (∑ m ∈ T, bitVal (ZMod 2) (singleBit i m)) = 1 := by
          rw [sum_eq_single i]
          · simp [bitVal_true]
          · intro m _ hmi; rw [singleBit_of_ne hmi]; simp [bitVal_false]
          · intro hnot; exact absurd hiT hnot
        rw [hsum]
        have hc1 := (mem_filter.mp hiT).2
        calc
          ℓ (singleBit i) - (ℓ 0 + 1) = (ℓ (singleBit i) + ℓ 0) - 1 := by
            have : ∀ a b : ZMod 2, a - (b + 1) = (a + b) - 1 := by decide
            exact this _ _
          _ = 0 := by rw [hc1, sub_self]
      · have hsum : (∑ m ∈ T, bitVal (ZMod 2) (singleBit i m)) = 0 :=
          sum_eq_zero fun m hm ↦ by
            have hmi : m ≠ i := fun h ↦ hiT (h ▸ hm)
            rw [singleBit_of_ne hmi]; simp [bitVal_false]
        rw [hsum, add_zero]
        have hc0 : ℓ (singleBit i) + ℓ 0 = 0 := by
          rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (ℓ (singleBit i) + ℓ 0) with h0 | h1
          · exact h0
          · exact absurd (mem_filter.mpr ⟨mem_univ i, h1⟩) hiT
        have : ∀ a b : ZMod 2, a + b = 0 → a - b = 0 := by decide
        exact this _ _ hc0
  exact sub_eq_zero.mp (congrFun hdiff x)

/-- **Lemma 19** (`corr_may17.tex:1098-1102`):
for `φ ∈ (π/4, π/2]` and any `p = e^2 + ℓ` where `ℓ` is linear and neither constant nor `e^1` plus
a constant, `𝔼_y (c_y(p)).re ≤ (39 / 40) * v_φ = (1 - 1 / 40) * v_φ` for all `n`. -/
theorem expect_contrib_re_e2_add_linear_le {n : ℕ} {φ : ℝ} (hφ1 : Real.pi / 4 < φ)
    (hφ2 : φ ≤ Real.pi / 2) {ℓ : BoolPoly n} (hℓ : IsLinearPoly n ℓ)
    (hnot_const : ∀ c : ZMod 2, ℓ ≠ constPoly n c)
    (hnot_e1 : ∀ c : ZMod 2, ℓ ≠ e1 n + constPoly n c) :
    (𝔼 y : Cslib.BitString n, (contrib n φ (e2 n + ℓ) y).re) ≤ (39 / 40 : ℝ) * vPhi n φ := by
  classical
  obtain ⟨hcos_nn, hcos_lt_sin, hsin_gt, hcos_lt, _⟩ := sin_cos_bounds_high hφ1 hφ2
  let T := univ.filter fun i : Fin n ↦ ℓ (singleBit i) + ℓ 0 = 1
  have hℓ_eq : ∀ x : Cslib.BitString n, ℓ x = ℓ 0 + ∑ i ∈ T, bitVal (ZMod 2) (x i) :=
    linearPoly_eq_const_add_sum_support hℓ
  -- `T` is non-empty and proper (`1 ≤ #T ≤ n - 1`).
  have hT_nonempty : T.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    apply hnot_const (ℓ 0)
    funext x; rw [hℓ_eq x, hempty, sum_empty, add_zero, constPoly_apply]
  have hT_ne_univ : T ≠ univ := by
    intro huniv
    apply hnot_e1 (ℓ 0)
    funext x; rw [hℓ_eq x, huniv, ← e1_eq_sum, add_comm]; rfl
  let U := univ \ T
  have hU_nonempty : U.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
    exact hT_ne_univ (Subset.antisymm (subset_univ T) hempty)
  have hT_pos : 1 ≤ #T := card_pos.mpr hT_nonempty
  have hU_pos : 1 ≤ #U := card_pos.mpr hU_nonempty
  have hTU_n : #U + #T = n := by
    simpa using card_sdiff_add_card_eq_card (subset_univ T)
  have hn_ge2 : 2 ≤ n := by omega
  -- Note `polyDeriv ℓ y x = ∑ i ∈ T, bitVal (ZMod 2) (y i)` (independent of `x`!).
  have hderiv_ℓ : ∀ y x : Cslib.BitString n,
      polyDeriv ℓ y x = ∑ i ∈ T, bitVal (ZMod 2) (y i) := by
    intro y x
    rw [polyDeriv_apply, hℓ_eq x, hℓ_eq (x + y)]
    simp only [Pi.add_apply, bitVal_zmod2_add, sum_add_distrib]
    calc
      ℓ 0 + ∑ i ∈ T, bitVal (ZMod 2) (x i) +
          (ℓ 0 + (∑ i ∈ T, bitVal (ZMod 2) (x i) + ∑ i ∈ T, bitVal (ZMod 2) (y i)))
          = (ℓ 0 + ℓ 0) + (∑ i ∈ T, bitVal (ZMod 2) (x i) + ∑ i ∈ T, bitVal (ZMod 2) (x i)) +
              ∑ i ∈ T, bitVal (ZMod 2) (y i) := by ring
      _ = ∑ i ∈ T, bitVal (ZMod 2) (y i) := by
            rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, zero_add]
  -- Hence `contrib n φ (e2 n + ℓ) y = (-1)^(∑_{i ∈ T} y_i) * contrib n φ (e2 n) y`!
  have hcontrib_eq : ∀ y : Cslib.BitString n,
      contrib n φ (e2 n + ℓ) y =
        ((-1 : ℂ) ^ (∑ i ∈ T, bitVal (ZMod 2) (y i)).val) * contrib n φ (e2 n) y := by
    intro y
    rw [contrib_eq_expect, contrib_eq_expect]
    have hpt : ∀ x : Cslib.BitString n,
        polySignC (polyDeriv (e2 n + ℓ) y) x =
          ((-1 : ℂ) ^ (∑ i ∈ T, bitVal (ZMod 2) (y i)).val) *
            polySignC (polyDeriv (e2 n) y) x := fun x ↦ by
      rw [polyDeriv_add, polySignC_apply, polySignC_apply, Pi.add_apply, zmod2_neg_one_pow_add,
        hderiv_ℓ y x, mul_comm]
    simp_rw [hpt, mul_assoc]
    exact (mul_expect univ _ _).symm
  -- Use `allStars n` so `splitStarEquiv` splits `BitString n` across `T` and `U`!
  let r := allStars n
  have hstar_univ : starSet r = univ := starSet_allStars n
  have hT_sub : T ⊆ starSet r := by rw [hstar_univ]; exact subset_univ T
  have happ_id : ∀ y : starSet r → Bool,
      weight (applyRestriction r y) = weight y := by
    intro y; rw [weight_applyRestriction]; simp [r]
  -- Relate `∑_{i ∈ T} bitVal (y i)` to `weight (splitStarEquiv hT_sub ...)`.
  let e_all : Cslib.BitString n ≃ (starSet r → Bool) :=
    { toFun := fun y s ↦ y s.1
      invFun := applyRestriction r
      left_inv := fun y ↦ funext fun i ↦ by simp [applyRestriction_eq_dite, r]
      right_inv := fun y ↦ funext fun s ↦ by simp [applyRestriction_eq_dite, r] }
  have hsign_T : ∀ y : Cslib.BitString n,
      ((-1 : ℝ) ^ (∑ i ∈ T, bitVal (ZMod 2) (y i)).val) =
        if Even (weight (splitStarEquiv hT_sub (e_all y)).1) then 1 else -1 := by
    intro y
    have hsum_w : (∑ i ∈ T, bitVal (ZMod 2) (y i)) =
        (weight (splitStarEquiv hT_sub (e_all y)).1 : ZMod 2) := by
      rw [weight_eq_sum_toNat, Nat.cast_sum, ← sum_attach T]
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [splitStarEquiv_fst, Equiv.coe_fn_mk, e_all]
      cases y a.1 <;> rfl
    rw [hsum_w, zmod2_neg_one_pow_natCast]
    rcases Nat.even_or_odd (weight (splitStarEquiv hT_sub (e_all y)).1) with hev | hodd
    · rw [ite_eq_left hev, hev.neg_one_pow]
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), hodd.neg_one_pow]
  -- Evaluate `2^n * vPhi n φ - ∑_{Even w(y)} (contrib).re = 2 * ∑_{Odd yT, Odd yU} sin φ ^ w(y)`.
  have heven_diff :
      (∑ y ∈ evenWeightStrings n, Real.sin φ ^ weight y) -
        (∑ y ∈ evenWeightStrings n, (contrib n φ (e2 n + ℓ) y).re) =
        2 * ((∑ yT : T → Bool with Odd (weight yT), Real.sin φ ^ weight yT) *
          (∑ yU : ↑(starSet r \ T) → Bool with Odd (weight yU), Real.sin φ ^ weight yU)) := by
    have hterm : ∀ y ∈ evenWeightStrings n,
        Real.sin φ ^ weight y - (contrib n φ (e2 n + ℓ) y).re =
          if Odd (weight (splitStarEquiv hT_sub (e_all y)).1) then
            2 * Real.sin φ ^ weight y else 0 := by
      intro y hy
      have hev : Even (weight y) := mem_evenWeightStrings.mp hy
      rw [hcontrib_eq y, (contrib_e2_of_even φ hev).1]
      have hre : (((-1 : ℂ) ^ (∑ i ∈ T, bitVal (ZMod 2) (y i)).val) *
          (Real.sin φ : ℂ) ^ weight y).re =
          ((-1 : ℝ) ^ (∑ i ∈ T, bitVal (ZMod 2) (y i)).val) * Real.sin φ ^ weight y := by
        have hcast : ((-1 : ℂ) ^ (∑ i ∈ T, bitVal (ZMod 2) (y i)).val) *
            (Real.sin φ : ℂ) ^ weight y =
            ((((-1 : ℝ) ^ (∑ i ∈ T, bitVal (ZMod 2) (y i)).val) *
              Real.sin φ ^ weight y : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.ofReal_re]
      rw [hre, hsign_T y]
      rcases Nat.even_or_odd (weight (splitStarEquiv hT_sub (e_all y)).1) with hevT | hoddT
      · rw [ite_eq_left hevT, ite_eq_right (Nat.not_odd_iff_even.mpr hevT)]; ring
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hoddT), ite_eq_left hoddT]; ring
    rw [← sum_sub_distrib, sum_congr rfl hterm, ← sum_splitStar_pow hT_sub Odd Odd, mul_sum]
    rw [evenWeightStrings_eq_filter, sum_filter, sum_filter]
    refine Fintype.sum_equiv e_all _ _ fun y ↦ ?_
    have hw_eq : weight (e_all y) = weight y := by
      have h := happ_id (e_all y)
      have he : applyRestriction r (e_all y) = y := e_all.symm_apply_apply y
      rw [he] at h
      exact h.symm
    rw [← hw_eq, weight_splitStarEquiv hT_sub (e_all y)]
    rcases Nat.even_or_odd (weight (splitStarEquiv hT_sub (e_all y)).1) with ⟨k₁, hk₁⟩ | ⟨k₁,
      hk₁⟩ <;>
      rcases Nat.even_or_odd (weight (splitStarEquiv hT_sub (e_all y)).2) with ⟨k₂, hk₂⟩ | ⟨k₂, hk₂⟩
    · have h1 : ¬Odd (weight (splitStarEquiv hT_sub (e_all y)).1) := by
        rw [Nat.not_odd_iff_even]; exact ⟨k₁, hk₁⟩
      simp [h1]
    · have h1 : ¬Odd (weight (splitStarEquiv hT_sub (e_all y)).1) := by
        rw [Nat.not_odd_iff_even]; exact ⟨k₁, hk₁⟩
      simp [h1]
    · have hnot_ev : ¬Even (weight (splitStarEquiv hT_sub (e_all y)).1 +
          weight (splitStarEquiv hT_sub (e_all y)).2) := by
        rintro ⟨q, hq⟩; omega
      have hnot_odd2 : ¬Odd (weight (splitStarEquiv hT_sub (e_all y)).2) := by
        rw [Nat.not_odd_iff_even]; exact ⟨k₂, hk₂⟩
      simp [hnot_ev, hnot_odd2]
    · have hev : Even (weight (splitStarEquiv hT_sub (e_all y)).1 +
          weight (splitStarEquiv hT_sub (e_all y)).2) := ⟨k₁ + k₂ + 1, by omega⟩
      have hodd1 : Odd (weight (splitStarEquiv hT_sub (e_all y)).1) := ⟨k₁, hk₁⟩
      have hodd2 : Odd (weight (splitStarEquiv hT_sub (e_all y)).2) := ⟨k₂, hk₂⟩
      simp [hev, hodd1, hodd2]
  -- Lower bound `2 * (∑ Odd yT) * (∑ Odd yU) ≥ (1 + sin φ) ^ n / 8`.
  have hstarU_card : #(starSet r \ T) = #U := by rw [hstar_univ]
  set a := 1 + Real.sin φ
  set b := 1 - Real.sin φ
  have hb_le : b ≤ a / 2 := one_sub_sin_le_half_one_add_sin hφ1.le hφ2
  have hb_nn : 0 ≤ b := by dsimp only [b]; linarith [Real.sin_le_one φ]
  have ha_pos : 0 < a := by
    dsimp only [a]; linarith [lt_trans (by positivity : (0 : ℝ) < Real.sqrt 2 / 2) hsin_gt]
  have hT_lb : a ^ #T / 4 ≤ ∑ yT : T → Bool with Odd (weight yT), Real.sin φ ^ weight yT := by
    rw [sum_filter_odd_weight_pow, Fintype.card_coe]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : #T ≠ 0)
    have hbp : b ^ #T ≤ a ^ #T / 2 := by
      rw [hk, pow_succ', pow_succ']
      have hpow_k : b ^ k ≤ a ^ k :=
        pow_le_pow_left₀ hb_nn (by dsimp only [a, b]; linarith) k
      calc
        b * b ^ k ≤ (a / 2) * a ^ k :=
          mul_le_mul hb_le hpow_k (pow_nonneg hb_nn k) (div_nonneg ha_pos.le zero_le_two)
        _ = a * a ^ k / 2 := by ring
    dsimp only [a, b] at hbp ⊢
    linarith
  have hU_lb : a ^ #U / 4 ≤
      ∑ yU : ↑(starSet r \ T) → Bool with Odd (weight yU), Real.sin φ ^ weight yU := by
    rw [sum_filter_odd_weight_pow, Fintype.card_coe, hstarU_card]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : #U ≠ 0)
    have hbp : b ^ #U ≤ a ^ #U / 2 := by
      rw [hk, pow_succ', pow_succ']
      have hpow_k : b ^ k ≤ a ^ k :=
        pow_le_pow_left₀ hb_nn (by dsimp only [a, b]; linarith) k
      calc
        b * b ^ k ≤ (a / 2) * a ^ k :=
          mul_le_mul hb_le hpow_k (pow_nonneg hb_nn k) (div_nonneg ha_pos.le zero_le_two)
        _ = a * a ^ k / 2 := by ring
    dsimp only [a, b] at hbp ⊢
    linarith
  have heven_gap : a ^ n / 8 ≤
      (∑ y ∈ evenWeightStrings n, Real.sin φ ^ weight y) -
        (∑ y ∈ evenWeightStrings n, (contrib n φ (e2 n + ℓ) y).re) := by
    rw [heven_diff]
    calc
      a ^ n / 8 = 2 * ((a ^ #T / 4) * (a ^ #U / 4)) := by
        have hn_pow : a ^ n = a ^ #U * a ^ #T := by rw [← pow_add, hTU_n]
        rw [hn_pow]; ring
      _ ≤ 2 * ((∑ yT : T → Bool with Odd (weight yT), Real.sin φ ^ weight yT) *
            (∑ yU : ↑(starSet r \ T) → Bool with Odd (weight yU), Real.sin φ ^ weight yU)) := by
        have hsin_nn : 0 ≤ Real.sin φ := by
          linarith [lt_trans (by positivity : (0 : ℝ) < Real.sqrt 2 / 2) hsin_gt]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hT_lb hU_lb
            (div_nonneg (pow_nonneg ha_pos.le _) (by norm_num))
            (sum_nonneg fun _ _ ↦ pow_nonneg hsin_nn _))
          zero_le_two
  -- Bound the odd-weight sum `∑_{ ¬Even(weight y) } (contrib).re ≤ a ^ n / 10`.
  have hodd_sum_ub :
      (∑ y ∈ univ.filter (fun y : Cslib.BitString n ↦ ¬Even (weight y)),
        (contrib n φ (e2 n + ℓ) y).re) ≤ a ^ n / 10 := by
    rcases Nat.even_or_odd n with hn_ev | hn_odd
    · have h0 : (∑ y ∈ univ.filter (fun y : Cslib.BitString n ↦ ¬Even (weight y)),
          (contrib n φ (e2 n + ℓ) y).re) = 0 := by
        refine sum_eq_zero fun y hy ↦ ?_
        have hodd_y : Odd (weight y) := Nat.not_even_iff_odd.mp (mem_filter.mp hy).2
        have hlt_n : weight y < n := by
          have hle := weight_le_length y
          have hne : weight y ≠ n := fun heq ↦
            (Nat.not_even_iff_odd.mpr hodd_y) (heq.symm ▸ hn_ev)
          omega
        rw [hcontrib_eq y, (contrib_e2_of_odd_lt φ hodd_y hlt_n).1, mul_zero, Complex.zero_re]
      rw [h0]
      exact div_nonneg (pow_nonneg ha_pos.le _) (by norm_num)
    · -- `n` odd and `n ≥ 2`, so `n ≥ 3`; only `allOnes` can be nonzero, bounded by `cos φ ^ n`.
      have hn_ge3 : 3 ≤ n := by rcases hn_odd with ⟨k, hk⟩; omega
      let allOnes : Cslib.BitString n := fun _ ↦ true
      have hall_w : weight allOnes = n := by simp [allOnes, weight]
      have hall_not_even : ¬ Even (weight allOnes) := by
        rw [hall_w]; exact Nat.not_even_iff_odd.mpr hn_odd
      have hsub_single : (∑ y ∈ univ.filter (fun y : Cslib.BitString n ↦ ¬Even (weight y)),
          (contrib n φ (e2 n + ℓ) y).re) ≤ Real.cos φ ^ n := by
        rw [sum_eq_single allOnes]
        · refine (Complex.re_le_norm _).trans ?_
          rw [hcontrib_eq allOnes, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by rcases hn_odd with ⟨k, hk⟩; omega
          rcases hmod4 with hm1 | hm3
          · rw [((contrib_e2_of_weight_eq_odd φ hall_w hn_odd).1 hm1).1, norm_pow,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcos_nn]
          · rw [((contrib_e2_of_weight_eq_odd φ hall_w hn_odd).2 hm3).1, norm_neg, norm_pow,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcos_nn]
        · intro y hy hne
          have hodd_y : Odd (weight y) := Nat.not_even_iff_odd.mp (mem_filter.mp hy).2
          have hlt_n : weight y < n := by
            have hle := weight_le_length y
            by_contra hnot; have hwy : weight y = n := by omega
            apply hne; funext i; by_contra hyi
            have hsub : (univ.filter fun j : Fin n ↦ y j = true) ⊆ univ.erase i := fun j hj ↦
              mem_erase.mpr ⟨fun hji ↦ hyi (hji ▸ (mem_filter.mp hj).2), mem_univ j⟩
            have hlt' : weight y < n := (card_le_card hsub).trans_lt
              ((card_erase_lt_of_mem (mem_univ i)).trans_eq (by simp))
            omega
          rw [hcontrib_eq y, (contrib_e2_of_odd_lt φ hodd_y hlt_n).1, mul_zero, Complex.zero_re]
        · intro hnot
          exact (hnot (mem_filter.mpr ⟨mem_univ allOnes, hall_not_even⟩)).elim
      -- On `(π/4, π/2]`, `cos φ ≤ (5 / 11) * (1 + sin φ)`, so `cos φ ^ n ≤ (5/11)^3 a^n ≤ a^n /
      -- 10`.
      have hcos_ratio : Real.cos φ ≤ (5 / 11 : ℝ) * a := by
        dsimp only [a]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hrt2_ub : Real.sqrt 2 < 5 / 3 := by
          nlinarith [Real.sqrt_nonneg 2]
        linarith
      calc
        (∑ y ∈ univ.filter (fun y : Cslib.BitString n ↦ ¬Even (weight y)),
            (contrib n φ (e2 n + ℓ) y).re)
            ≤ Real.cos φ ^ n := hsub_single
        _ ≤ ((5 / 11 : ℝ) * a) ^ n := pow_le_pow_left₀ hcos_nn hcos_ratio n
        _ = (5 / 11 : ℝ) ^ n * a ^ n := mul_pow _ _ _
        _ ≤ (5 / 11 : ℝ) ^ 3 * a ^ n :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_ge3)
                (pow_nonneg ha_pos.le _)
        _ ≤ a ^ n / 10 := by
              have ha_nn : 0 ≤ a ^ n := pow_nonneg ha_pos.le _
              linarith
  -- Combine even and odd sums!
  rw [expect_eq_sum_div_card, card_univ, card_bitString, Nat.cast_pow, Nat.cast_ofNat,
    ← sum_filter_add_sum_filter_not univ (fun y : Cslib.BitString n ↦ Even (weight y))]
  have hv_sum : (2 : ℝ) ^ n * vPhi n φ = ∑ y ∈ evenWeightStrings n, Real.sin φ ^ weight y := by
    rw [vPhi_eq_sum_evenWeightStrings, mul_div_cancel₀ _ (by positivity)]
  have hv_ub_a : (2 : ℝ) ^ n * vPhi n φ ≤ a ^ n := by
    rw [vPhi_eq_div]
    have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    rw [h2]
    have hcancel : (2 : ℝ) ^ n * ((a ^ n + b ^ n) / (2 * (2 : ℝ) ^ n)) = (a ^ n + b ^ n) / 2 := by
      field_simp
    rw [hcancel]
    have hbn : b ^ n ≤ a ^ n := pow_le_pow_left₀ hb_nn (by dsimp only [a, b]; linarith) n
    linarith
  rw [div_le_iff₀ (by positivity)]
  rw [← evenWeightStrings_eq_filter]
  linarith

/-! ### Lemmas 20 & 21 -/

/-- A quadratic polynomial `p` has empty graph `quadGraph p = ⊥` iff `p` is linear. -/
theorem quadGraph_eq_bot_iff_isLinearPoly {n : ℕ} {p : BoolPoly n} (hp : IsQuadraticPoly n p) :
    quadGraph p = ⊥ ↔ IsLinearPoly n p := by
  constructor
  · intro hbot
    -- `p + e2 n` has `quadGraph = ⊤`, hence `p + e2 n = e2 n + ℓ`, so `p = ℓ`!
    have htop : quadGraph (p + e2 n) = ⊤ := by
      ext i j
      simp only [quadGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
      intro hij
      have hp0 : quadEdgeCoeff p i j = 0 := by
        have hnot_adj : ¬ (quadGraph p).Adj i j := by rw [hbot]; simp
        rw [quadGraph_adj] at hnot_adj
        rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (quadEdgeCoeff p i j) with h0 | h1
        · exact h0
        · exact absurd ⟨hij, h1⟩ hnot_adj
      have he2 : quadEdgeCoeff (e2 n) i j = 1 := by
        have hadj : (quadGraph (e2 n)).Adj i j := by rw [quadGraph_e2]; exact hij
        exact (quadGraph_adj _ _ _).mp hadj |>.2
      have hadd : quadEdgeCoeff (p + e2 n) i j =
        quadEdgeCoeff p i j + quadEdgeCoeff (e2 n) i j := by
        rw [quadEdgeCoeff_eq, quadEdgeCoeff_eq, quadEdgeCoeff_eq]; simp only [Pi.add_apply]; ring
      rw [hadd, hp0, he2, zero_add]
    obtain ⟨ℓ, hℓ, heq⟩ := (quadGraph_eq_top_iff_exists_linear
      (Submodule.add_mem _ hp (isDegreeLE_esymmPoly n 2))).mp htop
    have hp_eq : p = ℓ := by
      funext x
      have hx := congrFun heq x
      simp only [Pi.add_apply] at hx
      have : ∀ a b c : ZMod 2, a + b = b + c → a = c := by decide
      exact this _ _ _ hx
    exact hp_eq ▸ hℓ
  · intro hlin
    ext i j
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    have h := quadGraph_add_of_isLinearPoly 0 p hlin
    rw [zero_add] at h
    rw [h] at hadj
    have h0 : quadEdgeCoeff (0 : BoolPoly n) i j = 0 := by simp [quadEdgeCoeff_eq]
    exact zero_ne_one (h0 ▸ ((quadGraph_adj _ _ _).mp hadj).2)

/-- **Lemma 20** (`corr_may17.tex:1111-1114, 1613-1650`):
for `φ ∈ [0, π/4]` and any quadratic polynomial `p` that is not linear,
`𝔼_y ‖c_y(p)‖ ≤ (7 / 8) * ((1 + cos φ) / 2) ^ n`. -/
theorem expect_norm_contrib_le_of_not_isLinearPoly {n : ℕ} {φ : ℝ} (hφ1 : 0 ≤ φ)
    (hφ2 : φ ≤ Real.pi / 4) {p : BoolPoly n} (hp : IsQuadraticPoly n p)
    (hnot_lin : ¬ IsLinearPoly n p) :
    (𝔼 y : Cslib.BitString n, ‖contrib n φ p y‖) ≤ (7 / 8 : ℝ) * ((1 + Real.cos φ) / 2) ^ n := by
  classical
  have hsin_nn : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_mem_Icc ⟨hφ1, hφ2.trans (by linarith [Real.pi_pos])⟩
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos φ := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hφ1 (by linarith [Real.pi_pos]) hφ2
  have hsin_le_cos : Real.sin φ ≤ Real.cos φ := by
    have hsin_le : Real.sin φ ≤ Real.sqrt 2 / 2 := by
      rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hφ2
    exact hsin_le.trans hcos_ge
  have hmax : max (Real.sin φ) (Real.cos φ) = Real.cos φ := max_eq_right hsin_le_cos
  have hφ_le_half : φ ≤ Real.pi / 2 := hφ2.trans (by linarith [Real.pi_pos])
  -- Since `p` is not linear, `quadGraph p ≠ ⊥`, so some vertex `i₀` has degree `≥ 1`!
  have hne_bot : quadGraph p ≠ ⊥ := mt (quadGraph_eq_bot_iff_isLinearPoly hp).mp hnot_lin
  have hex_edge : ∃ i₀ j₀ : Fin n, (quadGraph p).Adj i₀ j₀ := by
    by_contra hall
    push Not at hall
    apply hne_bot
    ext i j; simp [hall i j]
  obtain ⟨i₀, j₀, hadj₀⟩ := hex_edge
  have hn_ge2 : 2 ≤ n := by
    have hne : i₀ ≠ j₀ := (quadGraph p).ne_of_adj hadj₀
    by_contra hlt; interval_cases n
    · exact Fin.elim0 i₀
    · exact hne (Subsingleton.elim _ _)
  -- Split `c(p, *^n) = (c(p, r₀) + c(p, r₁)) / 2` at `i₀`.
  have hi₀_star : i₀ ∈ starSet (allStars n) := by simp
  rw [← restrictedContrib_allStars, restrictedContrib_eq_avg_update φ p (allStars n) hi₀_star]
  let r₀ := Function.update (allStars n) i₀ .zero
  let r₁ := Function.update (allStars n) i₀ .one
  have hstar₀ : starSet r₀ = univ.erase i₀ := by
    ext j; by_cases hji : j = i₀ <;> simp [r₀, hji]
  have hstar₁ : starSet r₁ = univ.erase i₀ := by
    ext j; by_cases hji : j = i₀ <;> simp [r₁, hji]
  have hsc₀ : starCount r₀ = n - 1 := by
    rw [starCount_eq_card, hstar₀, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
  have hsc₁ : starCount r₁ = n - 1 := by
    rw [starCount_eq_card, hstar₁, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
  have hrw₀ : rWeight r₀ = 0 := by
    have hone₀ : oneSet r₀ = ∅ := by
      ext j; by_cases hji : j = i₀ <;> simp [r₀, hji]
    rw [rWeight_eq_card, hone₀, card_empty]
  have hrw₁ : rWeight r₁ = 1 := by
    have hone₁ : oneSet r₁ = {i₀} := by
      ext j; by_cases hji : j = i₀ <;> simp [r₁, hji]
    rw [rWeight_eq_card, hone₁, card_singleton]
  -- Bound `r₁`: `2 ^ (n - 1) * c(p, r₁) ≤ cos φ * (1 + cos φ) ^ (n - 1)`.
  have h1cos_pos : 0 < 1 + Real.cos φ :=
    lt_of_lt_of_le (by positivity) (by linarith : Real.sqrt 2 / 2 ≤ 1 + Real.cos φ)
  have hr₁_ub : restrictedContrib n φ p r₁ ≤
      Real.cos φ * (1 + Real.cos φ) ^ (n - 1) / (2 : ℝ) ^ (n - 1) := by
    rw [restrictedContrib_eq_expect, expect_eq_sum_div_card, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, ← starCount_eq_card, Nat.cast_pow, Nat.cast_ofNat]
    change (∑ y : starSet r₁ → Bool, ‖contrib n φ p (applyRestriction r₁ y)‖) /
      (2 : ℝ) ^ starCount r₁ ≤ _
    rw [hsc₁]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      (∑ y : starSet r₁ → Bool, ‖contrib n φ p (applyRestriction r₁ y)‖)
          ≤ ∑ y : starSet r₁ → Bool, Real.cos φ * Real.cos φ ^ weight y := by
            refine sum_le_sum fun y _ ↦ ?_
            have hb := norm_contrib_le_max_pow_weight hφ1 hφ_le_half hp (applyRestriction r₁ y)
            rwa [hmax, weight_applyRestriction, hrw₁, pow_add, pow_one] at hb
      _ = Real.cos φ * (1 + Real.cos φ) ^ (n - 1) := by
            rw [← mul_sum, sum_pow_weight, Fintype.card_coe, ← starCount_eq_card, hsc₁]
  -- Bound `r₀`: `i₀` has `0` neighbors in `oneSet r₀` and `#T ≥ 1` neighbors in `starSet r₀`.
  have hr₀_ub : restrictedContrib n φ p r₀ ≤
      (3 / 4 : ℝ) * (1 + Real.cos φ) ^ (n - 1) / (2 : ℝ) ^ (n - 1) := by
    let T := (quadGraph p).neighborFinset i₀ ∩ starSet r₀
    have hT : T ⊆ starSet r₀ := inter_subset_right
    have hj₀_T : j₀ ∈ T := mem_inter.mpr
      ⟨((quadGraph p).mem_neighborFinset _ _).mpr hadj₀,
        hstar₀.symm ▸ mem_erase.mpr ⟨(quadGraph p).ne_of_adj hadj₀ |>.symm, mem_univ j₀⟩⟩
    have hT_pos : 1 ≤ #T := card_pos.mpr ⟨j₀, hj₀_T⟩
    have hTU : #(starSet r₀ \ T) + #T = n - 1 := by
      rw [← hsc₀, starCount_eq_card]; exact card_sdiff_add_card_eq_card hT
    have hone₀ : oneSet r₀ = ∅ := by
      ext j; by_cases hji : j = i₀ <;> simp [r₀, hji]
    have hvanish : ∀ y : starSet r₀ → Bool, Odd (weight (splitStarEquiv hT y).1) →
        contrib n φ p (applyRestriction r₀ y) = 0 := by
      intro y hoddT
      refine contrib_eq_zero_of_false_of_derivLinCoeff_eq_one (i := i₀) φ hp
        (by simp [applyRestriction_eq_dite, r₀]) ?_
      have hcoeff := derivLinCoeff_applyRestriction p r₀ i₀ y
      dsimp only at hcoeff
      have hw1 : (weight (splitStarEquiv hT y).1 : ZMod 2) = 1 := by
        rcases hoddT with ⟨k, hk⟩
        rw [hk, two_mul]
        push_cast
        rw [CharTwo.add_self_eq_zero, zero_add]
      rw [hcoeff, hone₀, inter_empty, card_empty, Nat.cast_zero, zero_add, hw1]
    rw [restrictedContrib_eq_expect, expect_eq_sum_div_card, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, ← starCount_eq_card, Nat.cast_pow, Nat.cast_ofNat]
    change (∑ y : starSet r₀ → Bool, ‖contrib n φ p (applyRestriction r₀ y)‖) /
      (2 : ℝ) ^ starCount r₀ ≤ _
    rw [hsc₀]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← sum_filter_add_sum_filter_not univ
      (fun y : starSet r₀ → Bool ↦ Even (weight (splitStarEquiv hT y).1))]
    have h0 : (∑ y : starSet r₀ → Bool with ¬Even (weight (splitStarEquiv hT y).1),
        ‖contrib n φ p (applyRestriction r₀ y)‖) = 0 :=
      sum_eq_zero fun y hy ↦ by
        rw [hvanish y (Nat.not_even_iff_odd.mp (mem_filter.mp hy).2), norm_zero]
    rw [h0, add_zero]
    calc
      (∑ y : starSet r₀ → Bool with Even (weight (splitStarEquiv hT y).1),
          ‖contrib n φ p (applyRestriction r₀ y)‖)
          ≤ ∑ y : starSet r₀ → Bool with Even (weight (splitStarEquiv hT y).1) ∧ True,
              Real.cos φ ^ weight y := by
            have hflt : univ.filter (fun y : starSet r₀ → Bool ↦
                Even (weight (splitStarEquiv hT y).1) ∧ True) =
                univ.filter (fun y ↦ Even (weight (splitStarEquiv hT y).1)) :=
              filter_congr fun _ _ ↦ ⟨And.left, fun h ↦ ⟨h, trivial⟩⟩
            rw [hflt]
            refine sum_le_sum fun y _ ↦ ?_
            have hb := norm_contrib_le_max_pow_weight hφ1 hφ_le_half hp (applyRestriction r₀ y)
            rwa [hmax, weight_applyRestriction, hrw₀, zero_add] at hb
      _ = (∑ yT : T → Bool with Even (weight yT), Real.cos φ ^ weight yT) *
            (∑ yU : ↑(starSet r₀ \ T) → Bool, Real.cos φ ^ weight yU) := by
            rw [sum_splitStar_pow hT Even (fun _ ↦ True)]
            congr 1
            rw [filter_true_of_mem (fun _ _ ↦ trivial)]
      _ = (((1 + Real.cos φ) ^ #T + (1 - Real.cos φ) ^ #T) / 2) *
            (1 + Real.cos φ) ^ #(starSet r₀ \ T) := by
            rw [sum_filter_even_weight_pow, sum_pow_weight, Fintype.card_coe, Fintype.card_coe]
      _ ≤ ((3 / 4 : ℝ) * (1 + Real.cos φ) ^ #T) * (1 + Real.cos φ) ^ #(starSet r₀ \ T) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h1cos_pos.le _)
            have hb_le := one_sub_cos_le_half_one_add_cos hφ1 hφ2
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : #T ≠ 0)
            have hbp : (1 - Real.cos φ) ^ #T ≤ (1 + Real.cos φ) ^ #T / 2 := by
              rw [hk, pow_succ', pow_succ']
              have hpow_k : (1 - Real.cos φ) ^ k ≤ (1 + Real.cos φ) ^ k :=
                pow_le_pow_left₀ (by linarith [Real.cos_le_one φ]) (by linarith) k
              calc
                (1 - Real.cos φ) * (1 - Real.cos φ) ^ k
                    ≤ ((1 + Real.cos φ) / 2) * (1 + Real.cos φ) ^ k :=
                      mul_le_mul hb_le hpow_k
                        (pow_nonneg (by linarith [Real.cos_le_one φ]) k)
                        (div_nonneg h1cos_pos.le zero_le_two)
                _ = (1 + Real.cos φ) * (1 + Real.cos φ) ^ k / 2 := by ring
            linarith
      _ = (3 / 4 : ℝ) * (1 + Real.cos φ) ^ (n - 1) := by
            rw [mul_assoc, ← pow_add, add_comm #T, hTU]
  -- Combine `r₀` and `r₁`: `(3/4 + cos φ) ≤ (7/8) * (1 + cos φ)` since `cos φ ≤ 1`.
  have hcos_le1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hstep : ((3 / 4 : ℝ) * (1 + Real.cos φ) ^ (n - 1) / (2 : ℝ) ^ (n - 1) +
      Real.cos φ * (1 + Real.cos φ) ^ (n - 1) / (2 : ℝ) ^ (n - 1)) / 2 ≤
      (7 / 8 : ℝ) * ((1 + Real.cos φ) / 2) ^ n := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hn1, pow_succ', div_pow]
    have h34 : (3 / 4 : ℝ) + Real.cos φ ≤ (7 / 8 : ℝ) * (1 + Real.cos φ) := by linarith
    have hfac_nn : 0 ≤ (1 + Real.cos φ) ^ (n - 1) / ((2 : ℝ) ^ (n - 1) * 2) :=
      div_nonneg (pow_nonneg h1cos_pos.le _) (by positivity)
    calc
      ((3 / 4 : ℝ) * (1 + Real.cos φ) ^ (n - 1) / (2 : ℝ) ^ (n - 1) +
          Real.cos φ * (1 + Real.cos φ) ^ (n - 1) / (2 : ℝ) ^ (n - 1)) / 2
          = ((3 / 4 : ℝ) + Real.cos φ) *
              ((1 + Real.cos φ) ^ (n - 1) / ((2 : ℝ) ^ (n - 1) * 2)) := by ring
      _ ≤ ((7 / 8 : ℝ) * (1 + Real.cos φ)) *
            ((1 + Real.cos φ) ^ (n - 1) / ((2 : ℝ) ^ (n - 1) * 2)) :=
          mul_le_mul_of_nonneg_right h34 hfac_nn
      _ = (7 / 8 : ℝ) * ((1 + Real.cos φ) / 2 * ((1 + Real.cos φ) ^ (n - 1) / 2 ^ (n - 1))) := by
          ring
  linarith

/-- **Lemma 21** (`corr_may17.tex:1116-1120, 1651-1665`):
for `φ ∈ [0, π/4]` and any non-constant linear polynomial `p`,
`𝔼_y (c_y(p)).re ≤ (1 / 2) * ((1 + cos φ) / 2) ^ n`. -/
theorem expect_contrib_re_linear_le {n : ℕ} {φ : ℝ} (hφ1 : 0 ≤ φ) (hφ2 : φ ≤ Real.pi / 4)
    {p : BoolPoly n} (hp : IsLinearPoly n p) (hnot_const : ∀ c : ZMod 2, p ≠ constPoly n c) :
    (𝔼 y : Cslib.BitString n, (contrib n φ p y).re) ≤ (1 / 2 : ℝ) * ((1 + Real.cos φ) / 2) ^ n := by
  classical
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos φ := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hφ1 (by linarith [Real.pi_pos]) hφ2
  have hcos_le1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
  let T := univ.filter fun i : Fin n ↦ p (singleBit i) + p 0 = 1
  have hp_eq : ∀ x : Cslib.BitString n, p x = p 0 + ∑ i ∈ T, bitVal (ZMod 2) (x i) :=
    linearPoly_eq_const_add_sum_support hp
  have hT_nonempty : T.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    apply hnot_const (p 0)
    funext x; rw [hp_eq x, hempty, sum_empty, add_zero, constPoly_apply]
  have hT_pos : 1 ≤ #T := card_pos.mpr hT_nonempty
  have hTU_n : #(univ \ T) + #T = n := by simpa using card_sdiff_add_card_eq_card (subset_univ T)
  -- Compute `𝔼_y (c_y(p)).re = modCorr n φ p ^ 2` directly by factoring `modExp n φ p`!
  rw [← modCorr_sq_eq_expect_contrib_re]
  -- Shift by `constPoly n (p 0)` so `q x = ∑ i ∈ T, bitVal (ZMod 2) (x i)`.
  let q : BoolPoly n := fun x ↦ ∑ i ∈ T, bitVal (ZMod 2) (x i)
  have hp_shift : p = q + constPoly n (p 0) := by
    funext x; rw [hp_eq x, add_comm]; rfl
  rw [hp_shift, modCorr_add_constPoly, ← norm_modExp_eq_modCorr]
  have hq_exp : modExp n φ q =
      ((1 - Complex.exp ((φ : ℂ) * Complex.I)) / 2) ^ #T *
        ((1 + Complex.exp ((φ : ℂ) * Complex.I)) / 2) ^ #(univ \ T) := by
    rw [modExp_eq_expect]
    have hpt : ∀ x : Cslib.BitString n,
        ((-1 : ℂ) ^ (q x).val) * modPhase φ x =
          ∏ i : Fin n,
            (if i ∈ T then -Complex.exp ((φ : ℂ) * Complex.I)
              else Complex.exp ((φ : ℂ) * Complex.I)) ^ (x i).toNat := by
      intro x
      have hq_sign : (-1 : ℂ) ^ (q x).val = ∏ i ∈ T, (-1 : ℂ) ^ (x i).toNat := by
        dsimp only [q]
        have hsum_pow : ∀ s : Finset (Fin n),
            (-1 : ℂ) ^ (∑ i ∈ s, bitVal (ZMod 2) (x i)).val =
              ∏ i ∈ s, (-1 : ℂ) ^ (x i).toNat := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert i s hi ih =>
            rw [sum_insert hi, prod_insert hi, zmod2_neg_one_pow_add, ih]
            congr 1; cases x i <;> simp [bitVal_false, bitVal_true]
        exact hsum_pow T
      rw [hq_sign, modPhase_eq_pow, weight_eq_sum_toNat, ← prod_pow_eq_pow_sum,
        ← prod_sdiff (subset_univ T), mul_comm (∏ i ∈ univ \ T, _)]
      -- Match `T` and `univ \ T` factors.
      calc
        (∏ i ∈ T, (-1 : ℂ) ^ (x i).toNat) *
            ((∏ i ∈ T, Complex.exp ((φ : ℂ) * Complex.I) ^ (x i).toNat) *
              (∏ i ∈ univ \ T, Complex.exp ((φ : ℂ) * Complex.I) ^ (x i).toNat))
            = (∏ i ∈ T, ((-1 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) ^ (x i).toNat) *
                (∏ i ∈ univ \ T, Complex.exp ((φ : ℂ) * Complex.I) ^ (x i).toNat) := by
              rw [← mul_assoc, ← prod_mul_distrib]
              congr 1; refine prod_congr rfl fun i _ ↦ (mul_pow _ _ _).symm
        _ = (∏ i ∈ univ \ T,
              (if i ∈ T then -Complex.exp ((φ : ℂ) * Complex.I)
                else Complex.exp ((φ : ℂ) * Complex.I)) ^ (x i).toNat) *
            (∏ i ∈ T,
              (if i ∈ T then -Complex.exp ((φ : ℂ) * Complex.I)
                else Complex.exp ((φ : ℂ) * Complex.I)) ^ (x i).toNat) := by
              rw [mul_comm]
              congr 1
              · refine prod_congr rfl fun i hi ↦ ?_
                rw [ite_eq_right (mem_sdiff.mp hi).2]
              · refine prod_congr rfl fun i hi ↦ ?_
                rw [ite_eq_left hi]; simp
        _ = ∏ i : Fin n,
              (if i ∈ T then -Complex.exp ((φ : ℂ) * Complex.I)
                else Complex.exp ((φ : ℂ) * Complex.I)) ^ (x i).toNat :=
              prod_sdiff (subset_univ T)
    simp_rw [hpt]
    rw [← Fintype.prod_expect
        (fun i : Fin n ↦ fun b : Bool ↦
          (if i ∈ T then -Complex.exp ((φ : ℂ) * Complex.I)
            else Complex.exp ((φ : ℂ) * Complex.I)) ^ b.toNat),
      ← prod_sdiff (subset_univ T), mul_comm]
    congr 1
    · have h1 : ∀ i ∈ T, (𝔼 b : Bool,
          (if i ∈ T then -Complex.exp ((φ : ℂ) * Complex.I)
            else Complex.exp ((φ : ℂ) * Complex.I)) ^ b.toNat) =
          (1 - Complex.exp ((φ : ℂ) * Complex.I)) / 2 := fun i hi ↦ by
        rw [ite_eq_left hi, Fintype.expect_bool]; simp [sub_eq_add_neg]
      rw [prod_congr rfl h1, prod_const]
    · have h2 : ∀ i ∈ univ \ T, (𝔼 b : Bool,
          (if i ∈ T then -Complex.exp ((φ : ℂ) * Complex.I)
            else Complex.exp ((φ : ℂ) * Complex.I)) ^ b.toNat) =
          (1 + Complex.exp ((φ : ℂ) * Complex.I)) / 2 := fun i hi ↦ by
        rw [ite_eq_right (mem_sdiff.mp hi).2, Fintype.expect_bool]; simp
      rw [prod_congr rfl h2, prod_const]
  rw [hq_exp, norm_mul, norm_pow, norm_pow, mul_pow]
  -- Recall `‖(1 - exp(i φ))/2‖^2 = (1 - cos φ)/2` and `‖(1 + exp(i φ))/2‖^2 = (1 + cos φ)/2`.
  have hsub_sq : (‖(1 - Complex.exp ((φ : ℂ) * Complex.I)) / 2‖ ^ #T) ^ 2 =
      ((1 - Real.cos φ) / 2) ^ #T := by
    have h1 := modCorr_e1_sq #T φ
    rw [← norm_modExp_eq_modCorr, modExp_e1, norm_pow] at h1
    exact h1
  have hadd_sq : (‖(1 + Complex.exp ((φ : ℂ) * Complex.I)) / 2‖ ^ #(univ \ T)) ^ 2 =
      ((1 + Real.cos φ) / 2) ^ #(univ \ T) := by
    have h1 := modCorr_zero_sq #(univ \ T) φ
    rw [← norm_modExp_eq_modCorr, modExp_zero, norm_pow] at h1
    exact h1
  rw [hsub_sq, hadd_sq]
  have hb_le := one_sub_cos_le_half_one_add_cos hφ1 hφ2
  have hb_div : (1 - Real.cos φ) / 2 ≤ (1 / 2 : ℝ) * ((1 + Real.cos φ) / 2) := by linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : #T ≠ 0)
  calc
    ((1 - Real.cos φ) / 2) ^ #T * ((1 + Real.cos φ) / 2) ^ #(univ \ T)
        ≤ ((1 / 2 : ℝ) * ((1 + Real.cos φ) / 2) * ((1 + Real.cos φ) / 2) ^ k) *
            ((1 + Real.cos φ) / 2) ^ #(univ \ T) := by
          rw [hk, pow_succ']
          have hcos_pos : 0 ≤ (1 + Real.cos φ) / 2 :=
            div_nonneg (by linarith [Real.sqrt_nonneg 2]) zero_le_two
          have hpow_k : ((1 - Real.cos φ) / 2) ^ k ≤ ((1 + Real.cos φ) / 2) ^ k :=
            pow_le_pow_left₀ (by linarith) (by linarith) k
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hcos_pos _)
          exact mul_le_mul hb_div hpow_k
            (pow_nonneg (by linarith) k) (mul_nonneg (by norm_num) hcos_pos)
    _ = (1 / 2 : ℝ) * ((1 + Real.cos φ) / 2) ^ n := by
          have hkn : (k + 1) + #(univ \ T) = n := by omega
          rw [mul_assoc (1 / 2 : ℝ), ← pow_succ', mul_assoc, ← pow_add, hkn]

/-! ### Theorem 5 (`\label{thm:main-general}`, `corr_may17.tex:395-414`) -/

/-- **Theorem 5, Item 1(d)** (`corr_may17.tex:407-409`):
for `φ ∈ (π/4, π/2]` and all sufficiently large `n`, any quadratic polynomial `p` that is not a
constant shift of `e^2` or `e^2 + e^1` satisfies
`C_φ(p) ≤ √(1 - (sin φ - cos φ) / 40) * √(v_φ)`. -/
theorem modCorr_quadratic_le_of_high_angle {φ : ℝ} (hφ1 : Real.pi / 4 < φ)
    (hφ2 : φ ≤ Real.pi / 2) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : BoolPoly n, IsQuadraticPoly n p →
      (∀ c : ZMod 2, p ≠ e2 n + constPoly n c ∧ p ≠ e2 n + e1 n + constPoly n c) →
      modCorr n φ p ≤ Real.sqrt (1 - (Real.sin φ - Real.cos φ) / 40) * Real.sqrt (vPhi n φ) := by
  obtain ⟨N, hN⟩ := expect_norm_contrib_le_of_not_e2_add_linear hφ1 hφ2
  refine ⟨N, fun n hn p hp hne ↦ ?_⟩
  obtain ⟨hcos_nn, hcos_lt_sin, _, _, hsin_le1⟩ := sin_cos_bounds_high hφ1 hφ2
  have hfac_nn : 0 ≤ 1 - (Real.sin φ - Real.cos φ) / 40 := by linarith
  have hv_nn : 0 ≤ vPhi n φ := (vPhi_pos n φ).le
  rw [← Real.sqrt_mul hfac_nn,
    ← Real.sqrt_sq (show 0 ≤ modCorr n φ p from modCorrelation_nonneg _ _)]
  refine Real.sqrt_le_sqrt ?_
  by_cases hex_lin : ∃ ℓ : BoolPoly n, IsLinearPoly n ℓ ∧ p = e2 n + ℓ
  · obtain ⟨ℓ, hℓ, rfl⟩ := hex_lin
    have hnot_c : ∀ c : ZMod 2, ℓ ≠ constPoly n c := fun c hc ↦ (hne c).1 (hc ▸ rfl)
    have hnot_e1 : ∀ c : ZMod 2, ℓ ≠ e1 n + constPoly n c := fun c hc ↦
      (hne c).2 (by rw [hc, add_assoc])
    rw [modCorr_sq_eq_expect_contrib_re]
    have h19 := expect_contrib_re_e2_add_linear_le hφ1 hφ2 hℓ hnot_c hnot_e1
    have hdiff_le1 : Real.sin φ - Real.cos φ ≤ 1 := by linarith
    calc
      (𝔼 y : Cslib.BitString n, (contrib n φ (e2 n + ℓ) y).re)
          ≤ (39 / 40 : ℝ) * vPhi n φ := h19
      _ ≤ (1 - (Real.sin φ - Real.cos φ) / 40) * vPhi n φ :=
            mul_le_mul_of_nonneg_right (by linarith) hv_nn
  · exact (modCorr_sq_le_expect_norm_contrib n φ p).trans (hN n hn p hp hex_lin)

/-- Specialization of Theorem 5 Item 1(d) to constant-free polynomials (`p 0 = 0`), matching the
literal text `p ≠ e2 n ∧ p ≠ e2 n + e1 n`. -/
theorem modCorr_quadratic_le_of_high_angle_zero_const {φ : ℝ} (hφ1 : Real.pi / 4 < φ)
    (hφ2 : φ ≤ Real.pi / 2) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : BoolPoly n, IsQuadraticPoly n p → p 0 = 0 →
      p ≠ e2 n → p ≠ e2 n + e1 n →
      modCorr n φ p ≤ Real.sqrt (1 - (Real.sin φ - Real.cos φ) / 40) * Real.sqrt (vPhi n φ) := by
  obtain ⟨N, hN⟩ := modCorr_quadratic_le_of_high_angle hφ1 hφ2
  refine ⟨N, fun n hn p hp hp0 hne1 hne2 ↦ hN n hn p hp fun c ↦ ?_⟩
  have he2_0 : e2 n 0 = 0 := by rw [e2_eq_choose]; simp [weight]
  have he1_0 : e1 n 0 = 0 := by rw [e1_eq_weight]; simp [weight]
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
  · constructor
    · intro h; apply hne1; simpa using h
    · intro h; apply hne2; simpa using h
  · constructor
    · intro h; have h0 := congrFun h 0; simp [hp0, he2_0] at h0
    · intro h; have h0 := congrFun h 0; simp [hp0, he2_0, he1_0] at h0

/-- Formalization-note witness for constant `+ 1` invariance in Theorem 5(1)(d) & Theorem 5(2)
(`corr_may17.tex:407, 412`): `e2 n + 1 ≠ e2 n` and `e2 n + 1 ≠ e2 n + e1 n`, yet
`C_φ(e2 n + 1) = C_φ(e2 n)`; likewise `constPoly n 1 ≠ 0` yet `C_φ(constPoly n 1) = C_φ(0)`. -/
theorem modCorr_const_shift_witness (n : ℕ) (φ : ℝ) :
    (e2 n + constPoly n 1 ≠ e2 n ∧ e2 n + constPoly n 1 ≠ e2 n + e1 n ∧
      modCorr n φ (e2 n + constPoly n 1) = modCorr n φ (e2 n)) ∧
    (constPoly n 1 ≠ 0 ∧ modCorr n φ (constPoly n 1) = modCorr n φ 0) := by
  have he2_0 : e2 n 0 = 0 := by rw [e2_eq_choose]; simp [weight]
  have he1_0 : e1 n 0 = 0 := by rw [e1_eq_weight]; simp [weight]
  refine ⟨⟨?_, ?_, modCorr_add_constPoly n φ (e2 n) 1⟩, ⟨?_, ?_⟩⟩
  · intro h; have h0 := congrFun h 0; simp [he2_0] at h0
  · intro h; have h0 := congrFun h 0; simp [he2_0, he1_0] at h0
  · intro h; have h0 := congrFun h 0; simp at h0
  · simpa using modCorr_add_constPoly n φ 0 1

/-- **Theorem 5, Item 2** (`corr_may17.tex:411-412`):
for any `φ ∈ [0, π/4]` and all `n`, `C_φ(0) = √(((1 + cos φ) / 2) ^ n)` and every non-constant
quadratic polynomial `p` satisfies `C_φ(p) ≤ (15 / 16) * C_φ(0)` (in fact `≤ √(7 / 8) * C_φ(0)`).
-/
theorem modCorr_quadratic_le_of_low_angle {n : ℕ} {φ : ℝ} (hφ1 : 0 ≤ φ) (hφ2 : φ ≤ Real.pi / 4) :
    modCorr n φ 0 = Real.sqrt (((1 + Real.cos φ) / 2) ^ n) ∧
      ∀ p : BoolPoly n, IsQuadraticPoly n p → (∀ c : ZMod 2, p ≠ constPoly n c) →
        modCorr n φ p ≤ (15 / 16 : ℝ) * modCorr n φ 0 := by
  refine ⟨modCorr_zero n φ, fun p hp hnot_c ↦ ?_⟩
  have hsq : modCorr n φ p ^ 2 ≤ (7 / 8 : ℝ) * modCorr n φ 0 ^ 2 := by
    rw [modCorr_zero_sq]
    by_cases hlin : IsLinearPoly n p
    · rw [modCorr_sq_eq_expect_contrib_re]
      have h21 := expect_contrib_re_linear_le hφ1 hφ2 hlin hnot_c
      have hnn : 0 ≤ ((1 + Real.cos φ) / 2) ^ n :=
        pow_nonneg (by linarith [Real.neg_one_le_cos φ]) n
      linarith
    · exact (modCorr_sq_le_expect_norm_contrib n φ p).trans
        (expect_norm_contrib_le_of_not_isLinearPoly hφ1 hφ2 hp hlin)
  have h78 : (7 / 8 : ℝ) * modCorr n φ 0 ^ 2 ≤ ((15 / 16 : ℝ) * modCorr n φ 0) ^ 2 := by
    have hnn : 0 ≤ modCorr n φ 0 ^ 2 := sq_nonneg _
    nlinarith
  rw [← Real.sqrt_sq (show 0 ≤ modCorr n φ p from modCorrelation_nonneg _ _),
    ← Real.sqrt_sq (show 0 ≤ (15 / 16 : ℝ) * modCorr n φ 0 from
      mul_nonneg (by norm_num) (modCorrelation_nonneg _ _))]
  exact Real.sqrt_le_sqrt (hsq.trans h78)

/-- **Theorem 5 (`\label{thm:main-general}`, complete combined statement on `[0, π/2]`)**
(`corr_may17.tex:395-414`): for any fixed `φ ∈ [0, π/2]` and all sufficiently large `n`, the
maximum of `C_φ(p)` over all quadratic polynomials `p` on `n` variables is attained by a symmetric
quadratic polynomial (`0` on `[0, π/4]`, `e^2` or `e^2 + e^1` on `(π/4, π/2]`). -/
theorem quadratic_modCorr_main {φ : ℝ} (hφ1 : 0 ≤ φ) (hφ2 : φ ≤ Real.pi / 2) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ p : BoolPoly n, IsQuadraticPoly n p →
        ∃ s : BoolPoly n, IsQuadraticPoly n s ∧ IsSymmetricPoly n s ∧
          modCorr n φ p ≤ modCorr n φ s) ∧
      (Real.pi / 4 < φ →
        (Even n →
          modCorr n φ (e2 n) = Real.sqrt (vPhi n φ) ∧
            modCorr n φ (e2 n + e1 n) = Real.sqrt (vPhi n φ)) ∧
        (n % 4 = 1 →
          modCorr n φ (e2 n) = Real.sqrt (vPhi n φ + (Real.cos φ / 2) ^ n) ∧
            modCorr n φ (e2 n + e1 n) = Real.sqrt (vPhi n φ - (Real.cos φ / 2) ^ n)) ∧
        (n % 4 = 3 →
          modCorr n φ (e2 n) = Real.sqrt (vPhi n φ - (Real.cos φ / 2) ^ n) ∧
            modCorr n φ (e2 n + e1 n) = Real.sqrt (vPhi n φ + (Real.cos φ / 2) ^ n)) ∧
        (∀ p : BoolPoly n, IsQuadraticPoly n p →
          (∀ c : ZMod 2, p ≠ e2 n + constPoly n c ∧ p ≠ e2 n + e1 n + constPoly n c) →
          modCorr n φ p ≤
            Real.sqrt (1 - (Real.sin φ - Real.cos φ) / 40) * Real.sqrt (vPhi n φ))) ∧
      (φ ≤ Real.pi / 4 →
        modCorr n φ 0 = Real.sqrt (((1 + Real.cos φ) / 2) ^ n) ∧
          ∀ p : BoolPoly n, IsQuadraticPoly n p → (∀ c : ZMod 2, p ≠ constPoly n c) →
            modCorr n φ p ≤ (15 / 16 : ℝ) * modCorr n φ 0) := by
  by_cases hhi : Real.pi / 4 < φ
  · obtain ⟨N₁, hN₁⟩ := modCorr_quadratic_le_of_high_angle hhi hφ2
    -- Also ensure `(cos φ / 2) ^ n` is tiny enough when `n` is odd? Wait: for `n` odd,
    -- `max (C_φ(e^2)) (C_φ(e^2 + e^1)) = √(v_φ + (cos φ / 2)^n) ≥ √(v_φ)` since `cos φ ≥ 0`!!
    refine ⟨N₁, fun n hn ↦ ⟨?_, fun _ ↦ ⟨fun hev ↦ modCorr_e2_of_even hev φ,
      fun hm1 ↦ modCorr_e2_of_mod_four_eq_one hm1 φ,
      fun hm3 ↦ modCorr_e2_of_mod_four_eq_three hm3 φ,
      hN₁ n hn⟩, fun hlo ↦ absurd hhi (not_lt.mpr hlo)⟩⟩
    intro p hp
    have he2_quad : IsQuadraticPoly n (e2 n) := isDegreeLE_esymmPoly n 2
    have he21_quad : IsQuadraticPoly n (e2 n + e1 n) :=
      Submodule.add_mem _ he2_quad (lowDegree_mono (by decide) (isDegreeLE_esymmPoly n 1))
    have he2_sym : IsSymmetricPoly n (e2 n) := isSymmetricPoly_esymmPoly n 2
    have he21_sym : IsSymmetricPoly n (e2 n + e1 n) :=
      (isSymmetricPoly_esymmPoly n 2).add (isSymmetricPoly_esymmPoly n 1)
    by_cases hshift : ∃ c : ZMod 2, p = e2 n + constPoly n c ∨ p = e2 n + e1 n + constPoly n c
    · rcases hshift with ⟨c, rfl | rfl⟩
      · exact ⟨e2 n, he2_quad, he2_sym, (modCorr_add_constPoly n φ (e2 n) c).le⟩
      · exact ⟨e2 n + e1 n, he21_quad, he21_sym, (modCorr_add_constPoly n φ _ c).le⟩
    · push Not at hshift
      have hub := hN₁ n hn p hp hshift
      obtain ⟨hcos_nn, hcos_lt_sin, _, _, _⟩ := sin_cos_bounds_high hhi hφ2
      have hle_sqrt_v : modCorr n φ p ≤ Real.sqrt (vPhi n φ) := by
        refine hub.trans ?_
        refine mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_
        rw [Real.sqrt_le_one]
        linarith
      rcases Nat.even_or_odd n with hn_ev | hn_odd
      · exact ⟨e2 n, he2_quad, he2_sym, hle_sqrt_v.trans_eq (modCorr_e2_of_even hn_ev φ).1.symm⟩
      · have hcos_pow_nn : 0 ≤ (Real.cos φ / 2) ^ n := pow_nonneg (by positivity) n
        have hv_le : Real.sqrt (vPhi n φ) ≤ Real.sqrt (vPhi n φ + (Real.cos φ / 2) ^ n) :=
          Real.sqrt_le_sqrt (by linarith)
        have hmod4 : n % 4 = 1 ∨ n % 4 = 3 := by rcases hn_odd with ⟨k, hk⟩; omega
        rcases hmod4 with hm1 | hm3
        · exact ⟨e2 n, he2_quad, he2_sym,
            (hle_sqrt_v.trans hv_le).trans_eq (modCorr_e2_of_mod_four_eq_one hm1 φ).1.symm⟩
        · exact ⟨e2 n + e1 n, he21_quad, he21_sym,
            (hle_sqrt_v.trans hv_le).trans_eq (modCorr_e2_of_mod_four_eq_three hm3 φ).2.symm⟩
  · have hlo : φ ≤ Real.pi / 4 := not_lt.mp hhi
    refine ⟨0, fun n _ ↦ ⟨?_, fun hhi' ↦ absurd hhi' hhi,
      fun _ ↦ modCorr_quadratic_le_of_low_angle hφ1 hlo⟩⟩
    intro p hp
    refine ⟨0, Submodule.zero_mem _, isWeightSymmetric_const 0, ?_⟩
    by_cases hc : ∃ c : ZMod 2, p = constPoly n c
    · obtain ⟨c, rfl⟩ := hc
      have : constPoly n c = 0 + constPoly n c := by ext; simp
      rw [this, modCorr_add_constPoly]
    · push Not at hc
      have h2 := (modCorr_quadratic_le_of_low_angle hφ1 hlo).2 p hp hc
      have hnn : 0 ≤ modCorr n φ 0 := modCorrelation_nonneg _ _
      linarith

/-- **Conjecture 2 for `d = 2` and ALL angles `φ ∈ ℝ`** (`corr_may17.tex:378-385`):
using the angle symmetries `C_{-φ}(p) = C_φ(p)`, `C_{φ + 2π}(p) = C_φ(p)`, and
`C_{π - φ}(p) = C_φ(p + e^1)`, Theorem 5 extends from `[0, π/2]` to every real angle `φ : ℝ`! -/
theorem quadratic_symmetric_maximizes_modCorr_all_angles (φ : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : BoolPoly n, IsQuadraticPoly n p →
      ∃ s : BoolPoly n, IsQuadraticPoly n s ∧ IsSymmetricPoly n s ∧
        modCorr n φ p ≤ modCorr n φ s := by
  -- Reduce arbitrary `φ : ℝ` to `[0, 2π)` by subtracting `2π * ⌊φ / (2π)⌋`, then to `[0, π]` via
  -- `-`, then to `[0, π/2]` via `π - ·`!
  have htwo_pi_pos : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊φ / (2 * Real.pi)⌋
  let φ₁ : ℝ := φ - k * (2 * Real.pi)
  have hφ₁_lo : 0 ≤ φ₁ := by
    dsimp only [φ₁, k]
    have := Int.floor_le (φ / (2 * Real.pi))
    have := (le_div_iff₀ htwo_pi_pos).mp this
    linarith
  have hφ₁_hi : φ₁ < 2 * Real.pi := by
    dsimp only [φ₁, k]
    have := Int.lt_floor_add_one (φ / (2 * Real.pi))
    have := (div_lt_iff₀ htwo_pi_pos).mp this
    linarith
  have hper : ∀ (n : ℕ) (q : BoolPoly n), modCorr n φ q = modCorr n φ₁ q := by
    intro n q
    have hshift : ∀ m : ℤ, modCorr n (φ₁ + m * (2 * Real.pi)) q = modCorr n φ₁ q := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
        push_cast at ih ⊢
        have : φ₁ + ((m : ℝ) + 1) * (2 * Real.pi) =
            (φ₁ + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
        rw [this, modCorr_add_two_pi, ih]
      | pred m ih =>
        push_cast at ih ⊢
        have : (φ₁ + (-(m : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi =
            φ₁ + (-(m : ℝ)) * (2 * Real.pi) := by ring
        rw [← modCorr_add_two_pi n (φ₁ + (-(m : ℝ) - 1) * (2 * Real.pi)) q, this, ih]
    have hφ_eq : φ = φ₁ + k * (2 * Real.pi) := by dsimp only [φ₁]; ring
    rw [hφ_eq, hshift k]
  let φ₂ : ℝ := if φ₁ ≤ Real.pi then φ₁ else 2 * Real.pi - φ₁
  have hφ₂_lo : 0 ≤ φ₂ := by dsimp only [φ₂]; split_ifs <;> linarith
  have hφ₂_hi : φ₂ ≤ Real.pi := by dsimp only [φ₂]; split_ifs <;> linarith
  have hper₂ : ∀ (n : ℕ) (q : BoolPoly n), modCorr n φ q = modCorr n φ₂ q := by
    intro n q
    rw [hper n q]
    dsimp only [φ₂]
    split_ifs with hle
    · rfl
    · have : 2 * Real.pi - φ₁ = -φ₁ + 2 * Real.pi := by ring
      rw [this, modCorr_add_two_pi, modCorr_neg]
  let φ₃ : ℝ := if φ₂ ≤ Real.pi / 2 then φ₂ else Real.pi - φ₂
  have hφ₃_lo : 0 ≤ φ₃ := by dsimp only [φ₃]; split_ifs <;> linarith
  have hφ₃_hi : φ₃ ≤ Real.pi / 2 := by dsimp only [φ₃]; split_ifs <;> linarith
  obtain ⟨N, hN⟩ := quadratic_modCorr_main hφ₃_lo hφ₃_hi
  refine ⟨N, fun n hn p hp ↦ ?_⟩
  dsimp only [φ₃] at hN
  split_ifs at hN with hhalf
  · obtain ⟨s, hs_quad, hs_sym, hle⟩ := (hN n hn).1 p hp
    exact ⟨s, hs_quad, hs_sym, by rwa [hper₂ n p, hper₂ n s]⟩
  · -- `modCorr n φ₂ p = modCorr n (π - φ₂) (p + e1 n)` since `φ₂ = π - (π - φ₂)`.
    have hsym_e1 : ∀ (q : BoolPoly n),
        modCorr n φ₂ q = modCorr n (Real.pi - φ₂) (q + e1 n) := fun q ↦ by
      have : φ₂ = Real.pi - (Real.pi - φ₂) := by ring
      conv_lhs => rw [this]
      exact modCorr_pi_sub n (Real.pi - φ₂) q
    have hp_e1 : IsQuadraticPoly n (p + e1 n) :=
      Submodule.add_mem _ hp (lowDegree_mono (by decide) (isDegreeLE_esymmPoly n 1))
    obtain ⟨s, hs_quad, hs_sym, hle⟩ := (hN n hn).1 (p + e1 n) hp_e1
    refine ⟨s + e1 n,
      Submodule.add_mem _ hs_quad (lowDegree_mono (by decide) (isDegreeLE_esymmPoly n 1)),
      hs_sym.add (isSymmetricPoly_esymmPoly n 1), ?_⟩
    rw [hper₂ n p, hper₂ n (s + e1 n), hsym_e1 p, hsym_e1 (s + e1 n)]
    have hcancel : s + e1 n + e1 n = s := by
      funext x; simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rwa [hcancel]

/-- Non-degenerate joint-hypothesis witness for Theorem 5: at angle `φ = π / 3 ∈ (π/4, π/2]`,
for every `n ≥ 3`, the single-edge quadratic polynomial `x₀ x₁` is quadratic (`IsQuadraticPoly n`)
and not a constant shift of `e^2` or `e^2 + e^1`. -/
theorem quadratic_modCorr_main_witness {n : ℕ} (hn : 3 ≤ n) :
    let φ : ℝ := Real.pi / 3
    let p : BoolPoly n := monomial (ZMod 2) {⟨0, by omega⟩, ⟨1, by omega⟩}
    Real.pi / 4 < φ ∧ φ ≤ Real.pi / 2 ∧ IsQuadraticPoly n p ∧
      ∀ c : ZMod 2, p ≠ e2 n + constPoly n c ∧ p ≠ e2 n + e1 n + constPoly n c := by
  intro φ p
  refine ⟨by dsimp only [φ]; linarith [Real.pi_pos],
    by dsimp only [φ]; linarith [Real.pi_pos],
    monomial_mem_lowDegree (card_le_two), fun c ↦ ?_⟩
  -- `quadGraph p` has non-adjacent pair `(0, 2)`, whereas `e2 + ...` has `quadGraph = ⊤`!
  have hp_not_top : quadGraph p ≠ ⊤ := by
    intro htop
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by intro h; have hv := congrArg Fin.val h; simp [i0, i1] at hv
    have h10 : i1 ≠ i0 := h01.symm
    have h12 : i1 ≠ i2 := by intro h; have hv := congrArg Fin.val h; simp [i1, i2] at hv
    have h02 : i0 ≠ i2 := by intro h; have hv := congrArg Fin.val h; simp [i0, i2] at hv
    have hadj : (quadGraph p).Adj i0 i2 := by
      rw [htop, SimpleGraph.top_adj]; exact h02
    have h0 : quadEdgeCoeff p i0 i2 = 0 := by
      rw [quadEdgeCoeff_eq]
      unfold p monomial
      have hpair : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) = {i0, i1} := rfl
      rw [hpair, prod_pair h01, prod_pair h01, prod_pair h01, prod_pair h01]
      simp only [Pi.add_apply, Pi.zero_apply, bool_zero_eq_false, bitVal_zmod2_add,
        singleBit_self, singleBit_of_ne h10, singleBit_of_ne h12, singleBit_of_ne h02,
        bitVal_true, bitVal_false]
      decide
    exact zero_ne_one (h0 ▸ ((quadGraph_adj _ _ _).mp hadj).2)
  constructor
  · intro heq
    apply hp_not_top
    rw [heq, quadGraph_add_of_isLinearPoly (e2 n) _ (isDegreeLE_constPoly n 1 c), quadGraph_e2]
  · intro heq
    apply hp_not_top
    have hlin : IsLinearPoly n (e1 n + constPoly n c) :=
      Submodule.add_mem _ (isDegreeLE_esymmPoly n 1) (isDegreeLE_constPoly n 1 c)
    rw [heq, add_assoc, quadGraph_add_of_isLinearPoly (e2 n) _ hlin, quadGraph_e2]

end Papers.arxiv_2311_09370
