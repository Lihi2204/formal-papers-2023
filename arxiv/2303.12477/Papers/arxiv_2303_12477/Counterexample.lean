module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Grieshammer, Lukas Pflug, Michael
   Stingl, Andrian Uihlein, "The Continuous Stochastic Gradient Method: Part II -- Application
   and Numerics", arXiv:2303.12477 (v1), https://arxiv.org/abs/2303.12477v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample to Unguarded Step-Size Rate Preservation

This module constructs an explicit counterexample on canonical carriers (`U = Set.Icc (0 : ℝ) 1`,
`d_r = 10`) demonstrating that the hypothesis
`‖G_hat n - ∇ J (u n)‖ = O(log n * n ^ (-1 / max 2 d_r))` together with `L`-smoothness
(`L = 1`), compactness and convexity of `U`, and constant step size `τ = 1 < 2 / L` does not
imply `‖u (n + 1) - u n‖ = O(log n * n ^ (-1 / max 2 d_r))` when `d_r ≥ 3` without an
additional coercivity or strong-convexity condition.

## Main declarations

- `dyadicCellGrad`: compactly supported tent derivative on `[2 ^ (-(m + 1)), 2 ^ (-m)]`.
- `dyadicCascadeGrad`: globally `1`-Lipschitz derivative assembled from `dyadicCellGrad m`
  (`m ≥ 1`).
- `dyadicCascadeObj`: primitive `∫ t in (0 : ℝ)..u, dyadicCascadeGrad t` satisfying
  `TauCeti.HasLipschitzGrad 1 dyadicCascadeObj dyadicCascadeGrad`.
- `not_step_norm_isBigO_of_grad_error_isBigO`: disproof of the unguarded rate-preservation
  statement for `d_r = 10` under standard Lean axioms.

## Source correspondence

- `main.tex`, Proposition 4.2 (,
  lines 621–654): in `arXiv:2303.12477v1`, the proof negates
  `O(log n * n ^ (-1 / max 2 d_r))` as an eventual lower bound for all `n ≥ N` and invokes
  square-summability of `‖u_{n+1} - u_n‖`, which does not preclude sparse steps of order
  `2 ^ (-(m + 2))` at epochs `n ≈ 2 ^ (20 * m)` when `d_r = 10`.

## Formalization Notes

- Proposition 4.2 in `arXiv:2303.12477v1` is false without
  an additional regularity hypothesis such as strong convexity; see
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2303_12477

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

/-- Local dyadic tent derivative on `[2 ^ (-(m + 1)), 2 ^ (-m)]`, vanishing at both endpoints
and having slope `1` on the left three-quarters and `-1` on the right quarter. -/
noncomputable def dyadicCellGrad (m : ℕ) (u : ℝ) : ℝ :=
  if u ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) then
    max 0 (u - (2 : ℝ) ^ (-(m + 1 : ℤ)))
  else
    max 0 ((2 : ℝ) ^ (-(m : ℤ)) - u)

/-- Untagged definitional unfolding for `dyadicCellGrad`. -/
theorem dyadicCellGrad_def (m : ℕ) (u : ℝ) :
    dyadicCellGrad m u =
      if u ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) then
        max 0 (u - (2 : ℝ) ^ (-(m + 1 : ℤ)))
      else
        max 0 ((2 : ℝ) ^ (-(m : ℤ)) - u) :=
  rfl

private lemma two_zpow_neg_succ_eq (m : ℕ) :
    (2 : ℝ) ^ (-(m + 1 : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
  have h : (-(m + 1 : ℤ)) = (-1 : ℤ) + (-(m : ℤ)) := by omega
  rw [h, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

private lemma dyadicCellGrad_nonneg (m : ℕ) (u : ℝ) : 0 ≤ dyadicCellGrad m u := by
  dsimp only [dyadicCellGrad]
  split_ifs <;> exact le_max_left 0 _

private lemma dyadicCellGrad_eq_zero_of_le {m : ℕ} {u : ℝ}
    (hu : u ≤ (2 : ℝ) ^ (-(m + 1 : ℤ))) : dyadicCellGrad m u = 0 := by
  have hb : 0 < (2 : ℝ) ^ (-(m : ℤ)) := zpow_pos (by norm_num) _
  have ha : (2 : ℝ) ^ (-(m + 1 : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) :=
    two_zpow_neg_succ_eq m
  dsimp only [dyadicCellGrad]
  split_ifs with hmid
  · exact max_eq_left (sub_nonpos.mpr hu)
  · exfalso; apply hmid; linarith

private lemma dyadicCellGrad_eq_zero_of_ge {m : ℕ} {u : ℝ}
    (hu : (2 : ℝ) ^ (-(m : ℤ)) ≤ u) : dyadicCellGrad m u = 0 := by
  have hb : 0 < (2 : ℝ) ^ (-(m : ℤ)) := zpow_pos (by norm_num) _
  dsimp only [dyadicCellGrad]
  split_ifs with hmid
  · exfalso; linarith
  · exact max_eq_left (sub_nonpos.mpr hu)

private lemma dyadicCellGrad_eq_min (m : ℕ) (u : ℝ) :
    dyadicCellGrad m u =
      max 0 (min (u - (2 : ℝ) ^ (-(m + 1 : ℤ))) ((2 : ℝ) ^ (-(m : ℤ)) - u)) := by
  have ha : (2 : ℝ) ^ (-(m + 1 : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) :=
    two_zpow_neg_succ_eq m
  dsimp only [dyadicCellGrad]
  split_ifs with h
  · have hle : u - (2 : ℝ) ^ (-(m + 1 : ℤ)) ≤ (2 : ℝ) ^ (-(m : ℤ)) - u := by linarith
    rw [min_eq_left hle]
  · have hle : (2 : ℝ) ^ (-(m : ℤ)) - u ≤ u - (2 : ℝ) ^ (-(m + 1 : ℤ)) := by linarith
    rw [min_eq_right hle]

private lemma abs_dyadicCellGrad_sub_le (m : ℕ) (u v : ℝ) :
    |dyadicCellGrad m u - dyadicCellGrad m v| ≤ |u - v| := by
  rw [dyadicCellGrad_eq_min, dyadicCellGrad_eq_min]
  set a := (2 : ℝ) ^ (-(m + 1 : ℤ))
  set b := (2 : ℝ) ^ (-(m : ℤ))
  have h1 : |max 0 (min (u - a) (b - u)) - max 0 (min (v - a) (b - v))| ≤
      |min (u - a) (b - u) - min (v - a) (b - v)| := by
    have hmax : ∀ p q : ℝ, |max 0 p - max 0 q| ≤ |p - q| := by
      intro p q
      rw [abs_le]
      constructor <;> cases le_total 0 p <;> cases le_total 0 q <;>
        simp [*] <;> linarith [abs_nonneg (p - q), neg_abs_le (p - q), le_abs_self (p - q)]
    exact hmax _ _
  have h2 : |min (u - a) (b - u) - min (v - a) (b - v)| ≤
      max |(u - a) - (v - a)| |(b - u) - (b - v)| := by
    have hmin : ∀ x₁ y₁ x₂ y₂ : ℝ, |min x₁ y₁ - min x₂ y₂| ≤ max |x₁ - x₂| |y₁ - y₂| := by
      intro x₁ y₁ x₂ y₂
      rw [abs_le]
      constructor
      · have hgoal : min x₂ y₂ - min x₁ y₁ ≤ max |x₁ - x₂| |y₁ - y₂| := by
          rw [le_max_iff]
          by_cases h : x₁ ≤ y₁
          · left
            have hle : x₂ - x₁ ≤ |x₁ - x₂| := by rw [abs_sub_comm]; exact le_abs_self _
            have hm1 : min x₁ y₁ = x₁ := min_eq_left h
            have hm2 : min x₂ y₂ ≤ x₂ := min_le_left x₂ y₂
            linarith
          · right
            have hle : y₂ - y₁ ≤ |y₁ - y₂| := by rw [abs_sub_comm]; exact le_abs_self _
            have hm1 : min x₁ y₁ = y₁ := min_eq_right (le_of_not_ge h)
            have hm2 : min x₂ y₂ ≤ y₂ := min_le_right x₂ y₂
            linarith
        linarith
      · have hgoal : min x₁ y₁ - min x₂ y₂ ≤ max |x₁ - x₂| |y₁ - y₂| := by
          rw [le_max_iff]
          by_cases h : x₂ ≤ y₂
          · left
            have hle : x₁ - x₂ ≤ |x₁ - x₂| := le_abs_self _
            have hm1 : min x₁ y₁ ≤ x₁ := min_le_left x₁ y₁
            have hm2 : min x₂ y₂ = x₂ := min_eq_left h
            linarith
          · right
            have hle : y₁ - y₂ ≤ |y₁ - y₂| := le_abs_self _
            have hm1 : min x₁ y₁ ≤ y₁ := min_le_right x₁ y₁
            have hm2 : min x₂ y₂ = y₂ := min_eq_right (le_of_not_ge h)
            linarith
        linarith
    exact hmin _ _ _ _
  have h3 : max |(u - a) - (v - a)| |(b - u) - (b - v)| = |u - v| := by
    have ha' : (u - a) - (v - a) = u - v := by ring
    have hb' : (b - u) - (b - v) = -(u - v) := by ring
    rw [ha', hb', abs_neg, max_self]
  exact h1.trans (h2.trans_eq h3)

private lemma dyadicCellGrad_le_pow (m : ℕ) (u : ℝ) :
    dyadicCellGrad m u ≤ (1 / 2 : ℝ) ^ m := by
  have hb : (2 : ℝ) ^ (-(m : ℤ)) = (1 / 2 : ℝ) ^ m := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]
  have ha : (2 : ℝ) ^ (-(m + 1 : ℤ)) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
    rw [two_zpow_neg_succ_eq, hb]
  rw [dyadicCellGrad_eq_min, ha, hb]
  set p := (1 / 2 : ℝ) ^ m
  have hpow : 0 ≤ p := by positivity
  have hmin : min (u - 1 / 2 * p) (p - u) ≤ p := by
    by_cases h : 0 ≤ u
    · exact le_trans (min_le_right _ _) (by linarith)
    · exact le_trans (min_le_left _ _) (by linarith)
  exact max_le hpow hmin

/-- Globally `1`-Lipschitz derivative assembled from `dyadicCellGrad m` for `m ≥ 1`. -/
noncomputable def dyadicCascadeGrad (u : ℝ) : ℝ :=
  ∑' m : ℕ, if 1 ≤ m then dyadicCellGrad m u else 0

/-- Untagged definitional unfolding for `dyadicCascadeGrad`. -/
theorem dyadicCascadeGrad_def (u : ℝ) :
    dyadicCascadeGrad u = ∑' m : ℕ, if 1 ≤ m then dyadicCellGrad m u else 0 :=
  rfl

private lemma summable_dyadicCascade (u : ℝ) :
    Summable (fun m : ℕ ↦ if 1 ≤ m then dyadicCellGrad m u else 0) := by
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  · split_ifs
    · exact dyadicCellGrad_nonneg m u
    · exact le_rfl
  · split_ifs
    · exact dyadicCellGrad_le_pow m u
    · positivity

private lemma dyadicCascadeGrad_nonneg (u : ℝ) : 0 ≤ dyadicCascadeGrad u :=
  tsum_nonneg fun m ↦ by split_ifs; exacts [dyadicCellGrad_nonneg m u, le_rfl]

private lemma dyadicCascadeGrad_eq_zero_of_le_zero {u : ℝ} (hu : u ≤ 0) :
    dyadicCascadeGrad u = 0 := by
  have hzero : (fun m : ℕ ↦ if 1 ≤ m then dyadicCellGrad m u else 0) = 0 := by
    ext m
    simp only [Pi.zero_apply]
    split_ifs with hm
    · exact dyadicCellGrad_eq_zero_of_le (le_trans hu (zpow_nonneg (by norm_num) _))
    · rfl
  rw [dyadicCascadeGrad, hzero]
  exact hasSum_zero.tsum_eq

private lemma dyadicCascadeGrad_eq_zero_of_half_le {u : ℝ} (hu : (1 / 2 : ℝ) ≤ u) :
    dyadicCascadeGrad u = 0 := by
  have hzero : (fun m : ℕ ↦ if 1 ≤ m then dyadicCellGrad m u else 0) = 0 := by
    ext m
    simp only [Pi.zero_apply]
    split_ifs with hm
    · apply dyadicCellGrad_eq_zero_of_ge
      calc (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(1 : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = (1 / 2 : ℝ) := by norm_num
        _ ≤ u := hu
    · rfl
  rw [dyadicCascadeGrad, hzero]
  exact hasSum_zero.tsum_eq

private lemma dyadicCascadeGrad_eq_cell {m : ℕ} (hm : 1 ≤ m) {u : ℝ}
    (hlo : (2 : ℝ) ^ (-(m + 1 : ℤ)) ≤ u) (hhi : u ≤ (2 : ℝ) ^ (-(m : ℤ))) :
    dyadicCascadeGrad u = dyadicCellGrad m u := by
  rw [dyadicCascadeGrad, tsum_eq_single m]
  · simp [hm]
  · intro k hk
    split_ifs with hk1
    · obtain hlt | hgt := lt_or_gt_of_ne hk
      · apply dyadicCellGrad_eq_zero_of_le
        calc u ≤ (2 : ℝ) ^ (-(m : ℤ)) := hhi
          _ ≤ (2 : ℝ) ^ (-(k + 1 : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      · apply dyadicCellGrad_eq_zero_of_ge
        calc (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-(m + 1 : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ ≤ u := hlo
    · rfl

private lemma exists_dyadic_cell_of_mem_Ioo {u : ℝ} (h0 : 0 < u) (h1 : u < (1 / 2 : ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧ (2 : ℝ) ^ (-(m + 1 : ℤ)) ≤ u ∧ u ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one h0 (by norm_num : (1 / 2 : ℝ) < 1)
  have hN2 : (2 : ℝ) ^ (-(N : ℤ)) < u := by
    simpa [zpow_neg, zpow_natCast, inv_pow, one_div] using hN
  have h1' : u ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by norm_num; exact h1.le
  clear hN
  induction N with
  | zero =>
    norm_num at hN2
    linarith
  | succ k ih =>
    by_cases hk1 : k = 0
    · subst hk1
      refine ⟨1, le_rfl, ?_, h1'⟩
      norm_num at hN2 ⊢
      linarith
    · have hk_ge : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk1
      by_cases hmid : (2 : ℝ) ^ (-(k : ℤ)) < u
      · exact ih hmid
      · refine ⟨k, hk_ge, ?_, le_of_not_gt hmid⟩
        simpa [Nat.cast_add] using hN2.le

private lemma abs_dyadicCascadeGrad_sub_le (u v : ℝ) :
    |dyadicCascadeGrad u - dyadicCascadeGrad v| ≤ |u - v| := by
  by_cases hu : 0 < u ∧ u < (1 / 2 : ℝ)
  · obtain ⟨m, hm, hulo, huhi⟩ := exists_dyadic_cell_of_mem_Ioo hu.1 hu.2
    rw [dyadicCascadeGrad_eq_cell hm hulo huhi]
    by_cases hv : 0 < v ∧ v < (1 / 2 : ℝ)
    · obtain ⟨k, hk, hvlo, hvhi⟩ := exists_dyadic_cell_of_mem_Ioo hv.1 hv.2
      rw [dyadicCascadeGrad_eq_cell hk hvlo hvhi]
      by_cases hmk : m = k
      · subst hmk; exact abs_dyadicCellGrad_sub_le m u v
      · obtain hlt | hgt := lt_or_gt_of_ne hmk
        · have hsep : (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-(m + 1 : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          have hvu : v ≤ u := le_trans hvhi (le_trans hsep hulo)
          have hnonneg_m := dyadicCellGrad_nonneg m u
          have hnonneg_k := dyadicCellGrad_nonneg k v
          have h1 : dyadicCellGrad m u ≤ u - (2 : ℝ) ^ (-(m + 1 : ℤ)) := by
            have := abs_dyadicCellGrad_sub_le m u ((2 : ℝ) ^ (-(m + 1 : ℤ)))
            rw [dyadicCellGrad_eq_zero_of_le le_rfl, sub_zero, abs_of_nonneg hnonneg_m,
              abs_of_nonneg (sub_nonneg.mpr hulo)] at this
            exact this
          have h2 : dyadicCellGrad k v ≤ (2 : ℝ) ^ (-(k : ℤ)) - v := by
            have := abs_dyadicCellGrad_sub_le k ((2 : ℝ) ^ (-(k : ℤ))) v
            rw [dyadicCellGrad_eq_zero_of_ge le_rfl, zero_sub, abs_neg, abs_of_nonneg hnonneg_k,
              abs_of_nonneg (sub_nonneg.mpr hvhi)] at this
            exact this
          rw [abs_le, abs_of_nonneg (sub_nonneg.mpr hvu)]
          constructor <;> linarith
        · have hsep : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(k + 1 : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          have huv : u ≤ v := le_trans huhi (le_trans hsep hvlo)
          have hnonneg_m := dyadicCellGrad_nonneg m u
          have hnonneg_k := dyadicCellGrad_nonneg k v
          have h1 : dyadicCellGrad m u ≤ (2 : ℝ) ^ (-(m : ℤ)) - u := by
            have := abs_dyadicCellGrad_sub_le m ((2 : ℝ) ^ (-(m : ℤ))) u
            rw [dyadicCellGrad_eq_zero_of_ge le_rfl, zero_sub, abs_neg, abs_of_nonneg hnonneg_m,
              abs_of_nonneg (sub_nonneg.mpr huhi)] at this
            exact this
          have h2 : dyadicCellGrad k v ≤ v - (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
            have := abs_dyadicCellGrad_sub_le k v ((2 : ℝ) ^ (-(k + 1 : ℤ)))
            rw [dyadicCellGrad_eq_zero_of_le le_rfl, sub_zero, abs_of_nonneg hnonneg_k,
              abs_of_nonneg (sub_nonneg.mpr hvlo)] at this
            exact this
          rw [abs_le, abs_of_nonpos (sub_nonpos.mpr huv)]
          constructor <;> linarith
    · have hv0 : dyadicCascadeGrad v = 0 := by
        push Not at hv
        by_cases hvle : v ≤ 0
        · exact dyadicCascadeGrad_eq_zero_of_le_zero hvle
        · exact dyadicCascadeGrad_eq_zero_of_half_le (hv (lt_of_not_ge hvle))
      have hcellv : dyadicCellGrad m v = 0 := by
        have hle : dyadicCellGrad m v ≤ dyadicCascadeGrad v := by
          have h := le_hasSum (summable_dyadicCascade v).hasSum m fun k _ ↦ by
            split_ifs; exacts [dyadicCellGrad_nonneg k v, le_rfl]
          simpa [dyadicCascadeGrad, hm] using h
        linarith [dyadicCellGrad_nonneg m v]
      rw [hv0, ← hcellv]
      exact abs_dyadicCellGrad_sub_le m u v
  · have hu0 : dyadicCascadeGrad u = 0 := by
      push Not at hu
      by_cases hule : u ≤ 0
      · exact dyadicCascadeGrad_eq_zero_of_le_zero hule
      · exact dyadicCascadeGrad_eq_zero_of_half_le (hu (lt_of_not_ge hule))
    rw [hu0, zero_sub, abs_neg]
    by_cases hv : 0 < v ∧ v < (1 / 2 : ℝ)
    · obtain ⟨k, hk, hvlo, hvhi⟩ := exists_dyadic_cell_of_mem_Ioo hv.1 hv.2
      rw [dyadicCascadeGrad_eq_cell hk hvlo hvhi]
      have hcellu : dyadicCellGrad k u = 0 := by
        have hle : dyadicCellGrad k u ≤ dyadicCascadeGrad u := by
          have h := le_hasSum (summable_dyadicCascade u).hasSum k fun j _ ↦ by
            split_ifs; exacts [dyadicCellGrad_nonneg j u, le_rfl]
          simpa [dyadicCascadeGrad, hk] using h
        linarith [dyadicCellGrad_nonneg k u]
      have hdiff : |dyadicCellGrad k u - dyadicCellGrad k v| ≤ |u - v| :=
        abs_dyadicCellGrad_sub_le k u v
      rw [hcellu, zero_sub, abs_neg] at hdiff
      exact hdiff
    · have hv0 : dyadicCascadeGrad v = 0 := by
        push Not at hv
        by_cases hvle : v ≤ 0
        · exact dyadicCascadeGrad_eq_zero_of_le_zero hvle
        · exact dyadicCascadeGrad_eq_zero_of_half_le (hv (lt_of_not_ge hvle))
      rw [hv0, abs_zero]
      exact abs_nonneg _

/-- Primitive objective `J(u) = ∫ t in 0..u, dyadicCascadeGrad t` on `ℝ`. -/
noncomputable def dyadicCascadeObj (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, dyadicCascadeGrad t

/-- Untagged definitional unfolding for `dyadicCascadeObj`. -/
theorem dyadicCascadeObj_def (u : ℝ) :
    dyadicCascadeObj u = ∫ t in (0 : ℝ)..u, dyadicCascadeGrad t :=
  rfl

/-- `dyadicCascadeObj` has globally `1`-Lipschitz gradient `dyadicCascadeGrad`. -/
theorem hasLipschitzGrad_dyadicCascadeObj :
    TauCeti.HasLipschitzGrad 1 dyadicCascadeObj dyadicCascadeGrad := by
  have hcont : Continuous dyadicCascadeGrad := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε, hε, fun v hv ↦ ?_⟩
    rw [Real.dist_eq] at hv ⊢
    rw [abs_sub_comm] at hv ⊢
    exact lt_of_le_of_lt (abs_dyadicCascadeGrad_sub_le u v) hv
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun u ↦ ?_, fun u v ↦ ?_⟩
  · have hderiv : HasDerivAt dyadicCascadeObj (dyadicCascadeGrad u) u :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have hfderiv := hderiv.hasFDerivAt
    convert hfderiv using 1
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp
  · simpa [Real.norm_eq_abs, one_mul] using abs_dyadicCascadeGrad_sub_le u v

/-- Epoch start index `2 ^ (20 * m)` for the `m`-th cascade event. -/
def cascadeEpoch (m : ℕ) : ℕ := 2 ^ (20 * m)

/-- Untagged definitional unfolding for `cascadeEpoch`. -/
theorem cascadeEpoch_def (m : ℕ) : cascadeEpoch m = 2 ^ (20 * m) := rfl

/-- Auxiliary state `(u_n, active_epoch)` evolving under `u_{n+1} = u_n - G_hat_n` (`τ = 1`)
on `[0, 1]`. -/
noncomputable def cascadeState : ℕ → ℝ × ℕ
  | 0 => ((1 / 2 : ℝ), 1)
  | n + 1 =>
    let u := (cascadeState n).1
    let m := (cascadeState n).2
    if n = cascadeEpoch m then
      (u - (2 : ℝ) ^ (-(2 * m + 2 : ℤ)), m)
    else if u = (2 : ℝ) ^ (-(m + 1 : ℤ)) then
      (u, m + 1)
    else
      (u - dyadicCascadeGrad u, m)

/-- Counterexample iterate sequence `u_n ∈ [0, 1]`. -/
noncomputable def cascadeIterate (n : ℕ) : ℝ := (cascadeState n).1

/-- Untagged definitional unfolding for `cascadeIterate`. -/
theorem cascadeIterate_def (n : ℕ) : cascadeIterate n = (cascadeState n).1 := rfl

/-- Counterexample gradient approximation sequence `G_hat_n`. -/
noncomputable def cascadeGradEst (n : ℕ) : ℝ :=
  let u := (cascadeState n).1
  let m := (cascadeState n).2
  if n = cascadeEpoch m then
    dyadicCascadeGrad u + (2 : ℝ) ^ (-(2 * m + 2 : ℤ))
  else
    dyadicCascadeGrad u

/-- Untagged definitional unfolding for `cascadeGradEst`. -/
theorem cascadeGradEst_def (n : ℕ) :
    cascadeGradEst n =
      let u := (cascadeState n).1
      let m := (cascadeState n).2
      if n = cascadeEpoch m then
        dyadicCascadeGrad u + (2 : ℝ) ^ (-(2 * m + 2 : ℤ))
      else
        dyadicCascadeGrad u :=
  rfl

private lemma cascadeState_during_doubling {m : ℕ} (hm : 1 ≤ m)
    (hstart : cascadeState (cascadeEpoch m) = ((2 : ℝ) ^ (-(m : ℤ)), m)) :
    ∀ t : ℕ, t ≤ m →
      cascadeState (cascadeEpoch m + t + 1) =
        ((2 : ℝ) ^ (-(m : ℤ)) - (2 : ℝ) ^ ((t : ℤ) - 2 * m - 2), m) := by
  intro t ht
  induction t with
  | zero =>
    rw [add_zero, cascadeState, hstart]
    simp only [↓reduceIte, Nat.cast_zero, zero_sub]
    ring_nf
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep : cascadeEpoch m + (k + 1) + 1 = (cascadeEpoch m + k + 1) + 1 := by omega
    rw [hstep, cascadeState, hprev]
    have hne_ep : cascadeEpoch m + k + 1 ≠ cascadeEpoch m := by omega
    have hb : 0 < (2 : ℝ) ^ (-(m : ℤ)) := zpow_pos (by norm_num) _
    have ha : (2 : ℝ) ^ (-(m + 1 : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) :=
      two_zpow_neg_succ_eq m
    have hpow_lt : (2 : ℝ) ^ ((k : ℤ) - 2 * m - 2) < (1 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
      have h1 : (2 : ℝ) ^ ((k : ℤ) - 2 * m - 2) < (2 : ℝ) ^ (-(m + 2 : ℤ)) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (-(m + 2 : ℤ)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
        have h2' : (-(m + 2 : ℤ)) = (-2 : ℤ) + (-(m : ℤ)) := by omega
        rw [h2', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      linarith
    have hpow_pos : 0 < (2 : ℝ) ^ ((k : ℤ) - 2 * m - 2) := zpow_pos (by norm_num) _
    have hne_a : (2 : ℝ) ^ (-(m : ℤ)) - (2 : ℝ) ^ ((k : ℤ) - 2 * m - 2) ≠
        (2 : ℝ) ^ (-(m + 1 : ℤ)) := by linarith
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ep),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne_a)]
    have hlo : (2 : ℝ) ^ (-(m + 1 : ℤ)) ≤
        (2 : ℝ) ^ (-(m : ℤ)) - (2 : ℝ) ^ ((k : ℤ) - 2 * m - 2) := by linarith
    have hhi : (2 : ℝ) ^ (-(m : ℤ)) - (2 : ℝ) ^ ((k : ℤ) - 2 * m - 2) ≤
        (2 : ℝ) ^ (-(m : ℤ)) := by linarith
    have hgrad : dyadicCascadeGrad ((2 : ℝ) ^ (-(m : ℤ)) - (2 : ℝ) ^ ((k : ℤ) - 2 * m - 2)) =
        (2 : ℝ) ^ ((k : ℤ) - 2 * m - 2) := by
      rw [dyadicCascadeGrad_eq_cell hm hlo hhi]
      dsimp only [dyadicCellGrad]
      split_ifs with hmid
      · exfalso; linarith
      · rw [max_eq_right (by linarith)]
        ring
    rw [hgrad]
    congr 1
    have hpow_twice :
        (2 : ℝ) ^ ((k : ℤ) - 2 * m - 2) + (2 : ℝ) ^ ((k : ℤ) - 2 * m - 2) =
          (2 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 2 * m - 2) := by
      have hexp : (((k + 1 : ℕ) : ℤ) - 2 * m - 2) = 1 + ((k : ℤ) - 2 * m - 2) := by omega
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    linarith

private lemma cascadeState_at_epoch (m : ℕ) (hm : 1 ≤ m) :
    cascadeState (cascadeEpoch m) = ((2 : ℝ) ^ (-(m : ℤ)), m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hwait : ∀ k ≤ cascadeEpoch 1, cascadeState k = ((2 : ℝ) ^ (-(1 : ℤ)), 1) := by
      intro k hk
      induction k with
      | zero =>
        rw [cascadeState]
        norm_num
      | succ j ih =>
        have hj := ih (by omega)
        rw [cascadeState, hj]
        have hj_ne : j ≠ cascadeEpoch 1 := by omega
        have ha_ne : (2 : ℝ) ^ (-(1 : ℤ)) ≠ (2 : ℝ) ^ (-((1 : ℕ) + 1 : ℤ)) := by norm_num
        have hgrad : dyadicCascadeGrad ((2 : ℝ) ^ (-(1 : ℤ))) = 0 := by
          apply dyadicCascadeGrad_eq_zero_of_half_le
          norm_num
        dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne),
          ite_eq_right_iff.mpr (fun h ↦ absurd h ha_ne), hgrad, sub_zero]
    exact hwait (cascadeEpoch 1) le_rfl
  | succ k hk ih =>
    have hmid := cascadeState_during_doubling hk ih k le_rfl
    have hexp_mid : ((k : ℤ) - 2 * k - 2) = -(k + 2 : ℤ) := by omega
    have hval_mid : (2 : ℝ) ^ (-(k : ℤ)) - (2 : ℝ) ^ (-(k + 2 : ℤ)) =
        (3 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
      have h2 : (2 : ℝ) ^ (-(k + 2 : ℤ)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
        have h2' : (-(k + 2 : ℤ)) = (-2 : ℤ) + (-(k : ℤ)) := by omega
        rw [h2', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      linarith
    rw [hexp_mid, hval_mid] at hmid
    have hstep1 : cascadeEpoch k + k + 2 = (cascadeEpoch k + k + 1) + 1 := by omega
    have hland : cascadeState (cascadeEpoch k + k + 2) = ((2 : ℝ) ^ (-(k + 1 : ℤ)), k) := by
      rw [hstep1, cascadeState, hmid]
      have hne1 : cascadeEpoch k + k + 1 ≠ cascadeEpoch k := by omega
      have hb : 0 < (2 : ℝ) ^ (-(k : ℤ)) := zpow_pos (by norm_num) _
      have ha : (2 : ℝ) ^ (-(k + 1 : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) :=
        two_zpow_neg_succ_eq k
      have hne2 : (3 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ≠ (2 : ℝ) ^ (-(k + 1 : ℤ)) := by linarith
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
      have hgrad : dyadicCascadeGrad ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) =
          (1 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
        rw [dyadicCascadeGrad_eq_cell hk (by linarith) (by linarith)]
        dsimp only [dyadicCellGrad]
        split_ifs with hmid
        · rw [max_eq_right (by linarith)]
          linarith
        · exact absurd le_rfl hmid
      rw [hgrad]
      congr 1
      linarith
    have hstep2 : cascadeEpoch k + k + 3 = (cascadeEpoch k + k + 2) + 1 := by omega
    have hadvance : cascadeState (cascadeEpoch k + k + 3) =
        ((2 : ℝ) ^ (-(k + 1 : ℤ)), k + 1) := by
      rw [hstep2, cascadeState, hland]
      have hne1 : cascadeEpoch k + k + 2 ≠ cascadeEpoch k := by omega
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1)]
      simp
    have hbound : cascadeEpoch k + k + 3 ≤ cascadeEpoch (k + 1) := by
      rw [cascadeEpoch_def, cascadeEpoch_def]
      have h1 : 2 ^ (20 * k) + k + 3 ≤ 2 ^ (20 * k + 2) := by
        have hpow : k + 3 ≤ 3 * 2 ^ (20 * k) := by
          have hk_pow : k + 1 ≤ 2 ^ k := by
            have := Nat.lt_two_pow_self (n := k)
            omega
          have : 2 ^ k ≤ 2 ^ (20 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        calc 2 ^ (20 * k) + k + 3 ≤ 2 ^ (20 * k) + 3 * 2 ^ (20 * k) := by omega
          _ = 2 ^ (20 * k + 2) := by rw [pow_add]; norm_num; ring
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hwait : ∀ t : ℕ, cascadeEpoch k + k + 3 + t ≤ cascadeEpoch (k + 1) →
        cascadeState (cascadeEpoch k + k + 3 + t) = ((2 : ℝ) ^ (-(k + 1 : ℤ)), k + 1) := by
      intro t ht
      induction t with
      | zero => simpa using hadvance
      | succ j ihj =>
        have hprev := ihj (by omega)
        have hstepj : cascadeEpoch k + k + 3 + (j + 1) =
            (cascadeEpoch k + k + 3 + j) + 1 := by omega
        rw [hstepj, cascadeState, hprev]
        have hne_ep : cascadeEpoch k + k + 3 + j ≠ cascadeEpoch (k + 1) := by omega
        have hb : 0 < (2 : ℝ) ^ (-(k + 1 : ℤ)) := zpow_pos (by norm_num) _
        have ha : (2 : ℝ) ^ (-((k + 1 : ℕ) + 1 : ℤ)) =
            (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
          simpa [Nat.cast_add] using two_zpow_neg_succ_eq (k + 1)
        have hne_a : (2 : ℝ) ^ (-(k + 1 : ℤ)) ≠ (2 : ℝ) ^ (-((k + 1 : ℕ) + 1 : ℤ)) := by
          linarith
        have hgrad : dyadicCascadeGrad ((2 : ℝ) ^ (-(k + 1 : ℤ))) = 0 := by
          have hhi_cell : (2 : ℝ) ^ (-(k + 1 : ℤ)) ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          exact (dyadicCascadeGrad_eq_cell hk le_rfl hhi_cell).trans
            (dyadicCellGrad_eq_zero_of_le le_rfl)
        dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_ep),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne_a), hgrad, sub_zero]
    have heq : cascadeEpoch k + k + 3 + (cascadeEpoch (k + 1) - (cascadeEpoch k + k + 3)) =
        cascadeEpoch (k + 1) := by omega
    rw [← heq]
    exact hwait _ (by omega)

private lemma cascadeState_invariant (n : ℕ) :
    (cascadeState n).1 ∈ Set.Icc ((2 : ℝ) ^ (-((cascadeState n).2 + 1 : ℤ)))
      ((2 : ℝ) ^ (-((cascadeState n).2 : ℤ))) ∧ 1 ≤ (cascadeState n).2 := by
  induction n with
  | zero =>
    rw [cascadeState]
    norm_num
  | succ j ih =>
    obtain ⟨⟨hlo, hhi⟩, hm⟩ := ih
    have hb : 0 < (2 : ℝ) ^ (-((cascadeState j).2 : ℤ)) := zpow_pos (by norm_num) _
    have ha : (2 : ℝ) ^ (-((cascadeState j).2 + 1 : ℤ)) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-((cascadeState j).2 : ℤ)) :=
      two_zpow_neg_succ_eq (cascadeState j).2
    rw [cascadeState]
    split_ifs with h1 h2
    · dsimp only
      have hep_eq : (cascadeState j).1 = (2 : ℝ) ^ (-((cascadeState j).2 : ℤ)) := by
        have hst := cascadeState_at_epoch (cascadeState j).2 hm
        have hj_st : cascadeState j =
            ((2 : ℝ) ^ (-((cascadeState j).2 : ℤ)), (cascadeState j).2) := by
          simpa [← h1] using hst
        exact congrArg Prod.fst hj_st
      refine ⟨⟨?_, ?_⟩, hm⟩
      · have h2' : (2 : ℝ) ^ (-(2 * (cascadeState j).2 + 2 : ℤ)) ≤
            (1 / 4 : ℝ) * (2 : ℝ) ^ (-((cascadeState j).2 : ℤ)) := by
          have h2a : (2 : ℝ) ^ (-(2 * (cascadeState j).2 + 2 : ℤ)) ≤
              (2 : ℝ) ^ (-((cascadeState j).2 + 2 : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h2b : (2 : ℝ) ^ (-((cascadeState j).2 + 2 : ℤ)) =
              (1 / 4 : ℝ) * (2 : ℝ) ^ (-((cascadeState j).2 : ℤ)) := by
            have h2c : (-((cascadeState j).2 + 2 : ℤ)) =
                (-2 : ℤ) + (-((cascadeState j).2 : ℤ)) := by omega
            rw [h2c, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num
          linarith
        linarith
      · have : 0 ≤ (2 : ℝ) ^ (-(2 * (cascadeState j).2 + 2 : ℤ)) := zpow_nonneg (by norm_num) _
        linarith
    · dsimp only
      refine ⟨⟨?_, ?_⟩, by omega⟩
      · rw [h2]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      · rw [h2]
        exact le_rfl
    · dsimp only
      refine ⟨⟨?_, ?_⟩, hm⟩
      · rw [dyadicCascadeGrad_eq_cell hm hlo hhi]
        dsimp only [dyadicCellGrad]
        split_ifs with hmid
        · have : max 0 ((cascadeState j).1 - (2 : ℝ) ^ (-((cascadeState j).2 + 1 : ℤ))) =
              (cascadeState j).1 - (2 : ℝ) ^ (-((cascadeState j).2 + 1 : ℤ)) :=
            max_eq_right (sub_nonneg.mpr hlo)
          linarith
        · have : max 0 ((2 : ℝ) ^ (-((cascadeState j).2 : ℤ)) - (cascadeState j).1) =
              (2 : ℝ) ^ (-((cascadeState j).2 : ℤ)) - (cascadeState j).1 :=
            max_eq_right (sub_nonneg.mpr hhi)
          linarith
      · have : 0 ≤ dyadicCascadeGrad (cascadeState j).1 :=
          dyadicCascadeGrad_nonneg (cascadeState j).1
        linarith

/-- The iterates `cascadeIterate n` remain in the compact convex interval `Set.Icc (0 : ℝ) 1`. -/
theorem cascadeIterate_mem_Icc (n : ℕ) : cascadeIterate n ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨⟨hlo, hhi⟩, hm⟩ := cascadeState_invariant n
  rw [cascadeIterate_def]
  refine ⟨le_trans (zpow_nonneg (by norm_num) _) hlo, le_trans hhi ?_⟩
  calc (2 : ℝ) ^ (-((cascadeState n).2 : ℤ)) ≤ (2 : ℝ) ^ (-(1 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ ≤ 1 := by norm_num

/-- Each step `cascadeIterate (n + 1)` equals the Hilbert projection onto `Set.Icc (0 : ℝ) 1`
of `cascadeIterate n - (1 : ℝ) • cascadeGradEst n`. -/
theorem cascadeIterate_succ_eq_hilbertProjection (n : ℕ) :
    cascadeIterate (n + 1) =
      GameTheory.hilbertProjection (Set.Icc (0 : ℝ) 1)
        (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : (Set.Icc (0 : ℝ) 1).Nonempty)
        isClosed_Icc.isComplete (convex_Icc 0 1)
        (cascadeIterate n - (1 : ℝ) • cascadeGradEst n) := by
  have hstep : cascadeIterate (n + 1) = cascadeIterate n - (1 : ℝ) • cascadeGradEst n := by
    rw [cascadeIterate_def, cascadeIterate_def, cascadeGradEst_def, cascadeState, one_smul]
    dsimp only
    split_ifs with h1 h2
    · have hm : 1 ≤ (cascadeState n).2 := (cascadeState_invariant n).2
      have hep_eq : (cascadeState n).1 = (2 : ℝ) ^ (-((cascadeState n).2 : ℤ)) := by
        have hst := cascadeState_at_epoch (cascadeState n).2 hm
        have hn_st : cascadeState n =
            ((2 : ℝ) ^ (-((cascadeState n).2 : ℤ)), (cascadeState n).2) := by
          simpa [← h1] using hst
        exact congrArg Prod.fst hn_st
      have hgrad : dyadicCascadeGrad (cascadeState n).1 = 0 := by
        rw [hep_eq]
        exact (dyadicCascadeGrad_eq_cell hm
          (zpow_le_zpow_right₀ (by norm_num) (by omega)) le_rfl).trans
          (dyadicCellGrad_eq_zero_of_ge le_rfl)
      rw [hgrad, zero_add]
    · have hm : 1 ≤ (cascadeState n).2 := (cascadeState_invariant n).2
      have hgrad : dyadicCascadeGrad (cascadeState n).1 = 0 := by
        rw [h2]
        exact (dyadicCascadeGrad_eq_cell hm le_rfl
          (zpow_le_zpow_right₀ (by norm_num) (by omega))).trans
          (dyadicCellGrad_eq_zero_of_le le_rfl)
      rw [hgrad, sub_zero]
    · rfl
  have hproj := GameTheory.hilbertProjection_eq_self
    (K := Set.Icc (0 : ℝ) 1)
    (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : (Set.Icc (0 : ℝ) 1).Nonempty)
    isClosed_Icc.isComplete (convex_Icc 0 1) (cascadeIterate_mem_Icc (n + 1))
  rw [← hstep, hproj]

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
    linarith
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- The gradient estimation error `‖cascadeGradEst n - dyadicCascadeGrad (cascadeIterate n)‖`
is `O(log n * n ^ (-1 / max 2 10))` as `n → ∞`. -/
theorem cascadeGradEst_isBigO :
    (fun n : ℕ ↦ ‖cascadeGradEst n - dyadicCascadeGrad (cascadeIterate n)‖)
      =O[atTop] (fun n : ℕ ↦ Real.log n * (n : ℝ) ^ (-(1 : ℝ) / (max 2 10 : ℕ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨16, fun n hn ↦ ?_⟩⟩
  have hlog : 1 ≤ Real.log n := by
    have hexp : Real.exp 1 ≤ (n : ℝ) := by
      have h2 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
      linarith [exp_one_le_four]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hexp
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / (max 2 10 : ℕ)) := by positivity
  have hprod_nonneg : 0 ≤ Real.log n * (n : ℝ) ^ (-(1 : ℝ) / (max 2 10 : ℕ)) :=
    mul_nonneg (by linarith) hrpow_nonneg
  rw [norm_norm, Real.norm_of_nonneg hprod_nonneg, Real.norm_eq_abs, one_mul]
  rw [cascadeGradEst_def, cascadeIterate_def]
  dsimp only
  split_ifs with hep
  · set m := (cascadeState n).2
    have herr : |(dyadicCascadeGrad (cascadeState n).1 + (2 : ℝ) ^ (-(2 * m + 2 : ℤ))) -
        dyadicCascadeGrad (cascadeState n).1| = (2 : ℝ) ^ (-(2 * m + 2 : ℤ)) := by
      rw [add_sub_cancel_left, abs_of_nonneg (zpow_nonneg (by norm_num) _)]
    rw [herr]
    rw [hep] at hlog ⊢
    rw [cascadeEpoch_def] at hlog ⊢
    have hpow_eq : ((2 ^ (20 * m) : ℕ) : ℝ) ^ (-(1 : ℝ) / (max 2 10 : ℕ)) =
        (2 : ℝ) ^ (-(2 * m : ℤ)) := by
      have hmax : ((max 2 10 : ℕ) : ℝ) = 10 := by norm_num
      rw [hmax, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hexp : ((20 * m : ℕ) : ℝ) * (-(1 : ℝ) / 10) = (-(2 * m : ℤ) : ℝ) := by
        push_cast; ring
      rw [hexp, ← Real.rpow_intCast]
      push_cast
      rfl
    rw [hpow_eq]
    have hle_pow : (2 : ℝ) ^ (-(2 * m + 2 : ℤ)) ≤ (2 : ℝ) ^ (-(2 * m : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    nlinarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(2 * m : ℤ))]
  · simp only [sub_self, abs_zero]
    exact hprod_nonneg

/-- Disproof of the unguarded statement of Proposition 4.2:
for `d_r = 10`, `dyadicCascadeObj` has `1`-Lipschitz gradient, `U = Set.Icc (0 : ℝ) 1` is compact
and convex, `τ = 1 < 2 / 1`, and `‖G_hat n - ∇ J (u n)‖ = O(log n * n ^ (-1 / max 2 10))`, yet
`‖u (n + 1) - u n‖` is not `O(log n * n ^ (-1 / max 2 10))`. -/
theorem not_step_norm_isBigO_of_grad_error_isBigO :
    ¬ ((fun n : ℕ ↦ ‖cascadeIterate (n + 1) - cascadeIterate n‖)
      =O[atTop] (fun n : ℕ ↦ Real.log n * (n : ℝ) ^ (-(1 : ℝ) / (max 2 10 : ℕ)))) := by
  intro hbig
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  have htend : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (m : ℤ) / (84 * (m : ℝ))) atTop atTop := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlin : Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.log 2) atTop atTop :=
      Tendsto.atTop_mul_const hlog2 tendsto_natCast_atTop_atTop
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp x / x) atTop atTop := by
      simpa using Real.tendsto_exp_div_pow_atTop 1
    have hcomp := hexp.comp hlin
    have hscale : Tendsto (fun m : ℕ ↦ (Real.log 2 / 84) *
        (Real.exp ((m : ℝ) * Real.log 2) / ((m : ℝ) * Real.log 2))) atTop atTop :=
      Tendsto.const_mul_atTop (div_pos hlog2 (by norm_num)) hcomp
    refine hscale.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have h2m : Real.exp ((m : ℝ) * Real.log 2) = (2 : ℝ) ^ (m : ℤ) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num), zpow_natCast]
    dsimp only [Function.comp_apply]
    rw [h2m]
    field_simp [hlog2.ne', hm_ne]
  rw [Filter.tendsto_atTop] at htend
  have hev := htend (|C| + 1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  set m := max (max M 1) (N₀ + 1)
  have hm1 : 1 ≤ m := by omega
  have hmM : M ≤ m := by omega
  have hmN : N₀ < m := by omega
  have hm_pow : m + 1 ≤ 2 ^ m := by
    induction m with
    | zero => norm_num
    | succ d ihd =>
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      calc d + 1 + 1 ≤ 2 ^ d + 2 ^ d := by omega
        _ = 2 ^ (d + 1) := by rw [pow_succ]; ring
  set n := cascadeEpoch m + m + 1
  have hn_def : n = cascadeEpoch m + m + 1 := rfl
  have hn_pos_nat : 0 < n := by omega
  have hn_ge : N₀ ≤ n := by
    have h1 : m ≤ cascadeEpoch m := by
      rw [cascadeEpoch_def]
      have : 2 ^ m ≤ 2 ^ (20 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega
  have hbound := hN₀ n hn_ge
  have hmid := cascadeState_during_doubling hm1 (cascadeState_at_epoch m hm1) m le_rfl
  have hexp_mid : ((m : ℤ) - 2 * m - 2) = -(m + 2 : ℤ) := by omega
  have hval_mid : (2 : ℝ) ^ (-(m : ℤ)) - (2 : ℝ) ^ (-(m + 2 : ℤ)) =
      (3 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
    have h2 : (2 : ℝ) ^ (-(m + 2 : ℤ)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
      have h2' : (-(m + 2 : ℤ)) = (-2 : ℤ) + (-(m : ℤ)) := by omega
      rw [h2', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    linarith
  rw [hexp_mid, hval_mid] at hmid
  have hstep_val : ‖cascadeIterate (n + 1) - cascadeIterate n‖ = (2 : ℝ) ^ (-(m + 2 : ℤ)) := by
    rw [cascadeIterate_def, cascadeIterate_def, cascadeState, hmid]
    have hne1 : n ≠ cascadeEpoch m := by omega
    have hb : 0 < (2 : ℝ) ^ (-(m : ℤ)) := zpow_pos (by norm_num) _
    have ha : (2 : ℝ) ^ (-(m + 1 : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) :=
      two_zpow_neg_succ_eq m
    have hne2 : (3 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ≠ (2 : ℝ) ^ (-(m + 1 : ℤ)) := by linarith
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
    have hgrad : dyadicCascadeGrad ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) =
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [dyadicCascadeGrad_eq_cell hm1 (by linarith) (by linarith)]
      dsimp only [dyadicCellGrad]
      split_ifs with hmid
      · rw [max_eq_right (by linarith)]
        linarith
      · exact absurd le_rfl hmid
    rw [hgrad, Real.norm_eq_abs]
    have h2 : (2 : ℝ) ^ (-(m + 2 : ℤ)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
      have h2' : (-(m + 2 : ℤ)) = (-2 : ℤ) + (-(m : ℤ)) := by omega
      rw [h2', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    dsimp only
    have hsub_eq : (3 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) -
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) - (3 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) =
        -((1 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) := by ring
    rw [hsub_eq, abs_neg, h2, abs_of_nonneg (by positivity)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hn_lo : ((2 ^ (20 * m) : ℕ) : ℝ) ≤ (n : ℝ) := by
    have : 2 ^ (20 * m) ≤ n := by rw [hn_def, cascadeEpoch_def]; omega
    exact_mod_cast this
  have hn_hi : (n : ℝ) ≤ ((2 ^ (21 * m) : ℕ) : ℝ) := by
    have : n ≤ 2 ^ (21 * m) := by
      calc n = 2 ^ (20 * m) + m + 1 := by rw [hn_def, cascadeEpoch_def]
        _ ≤ 2 ^ (20 * m) + 2 ^ (20 * m) := by
          have : 2 ^ m ≤ 2 ^ (20 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        _ = 2 ^ (20 * m + 1) := by rw [pow_add]; ring
        _ ≤ 2 ^ (21 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hlog_le : Real.log n ≤ 21 * (m : ℝ) := by
    calc Real.log n ≤ Real.log ((2 ^ (21 * m) : ℕ) : ℝ) := Real.log_le_log hn_pos hn_hi
      _ = ((21 * m : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      _ ≤ (21 * (m : ℝ)) * 1 := by
        push_cast
        exact mul_le_mul_of_nonneg_left hlog2_le_one (by positivity)
      _ = 21 * (m : ℝ) := mul_one _
  have hrpow_le : (n : ℝ) ^ (-(1 : ℝ) / (max 2 10 : ℕ)) ≤ (2 : ℝ) ^ (-(2 * m : ℤ)) := by
    have hmax : ((max 2 10 : ℕ) : ℝ) = 10 := by norm_num
    rw [hmax]
    calc (n : ℝ) ^ (-(1 : ℝ) / 10) ≤ ((2 ^ (20 * m) : ℕ) : ℝ) ^ (-(1 : ℝ) / 10) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hn_lo (by norm_num)
      _ = (2 : ℝ) ^ (-(2 * m : ℤ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : ((20 * m : ℕ) : ℝ) * (-(1 : ℝ) / 10) = (-(2 * m : ℤ) : ℝ) := by
          push_cast; ring
        rw [hexp, ← Real.rpow_intCast]
        push_cast
        rfl
  have hlog_nonneg : 0 ≤ Real.log n :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / (max 2 10 : ℕ)) := by positivity
  rw [hstep_val, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (zpow_nonneg (by norm_num) _),
    abs_of_nonneg (mul_nonneg hlog_nonneg hrpow_nonneg)] at hbound
  have hprod_le : Real.log n * (n : ℝ) ^ (-(1 : ℝ) / (max 2 10 : ℕ)) ≤
      (21 * (m : ℝ)) * (2 : ℝ) ^ (-(2 * m : ℤ)) :=
    mul_le_mul hlog_le hrpow_le hrpow_nonneg (by positivity)
  have hC_le : C ≤ |C| := le_abs_self C
  have hupper : (2 : ℝ) ^ (-(m + 2 : ℤ)) ≤ |C| * ((21 * (m : ℝ)) * (2 : ℝ) ^ (-(2 * m : ℤ))) := by
    calc (2 : ℝ) ^ (-(m + 2 : ℤ)) ≤ C * (Real.log n * (n : ℝ) ^ (-(1 : ℝ) / (max 2 10 : ℕ))) :=
          hbound
      _ ≤ |C| * ((21 * (m : ℝ)) * (2 : ℝ) ^ (-(2 * m : ℤ))) :=
          mul_le_mul hC_le hprod_le (mul_nonneg hlog_nonneg hrpow_nonneg) (abs_nonneg C)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpow_pos : 0 < (2 : ℝ) ^ (-(2 * m : ℤ)) := zpow_pos (by norm_num) _
  have hratio : (2 : ℝ) ^ (m : ℤ) / (84 * (m : ℝ)) ≤ |C| := by
    rw [div_le_iff₀ (by positivity)]
    have hscale : (2 : ℝ) ^ (m : ℤ) =
        84 * (m : ℝ) *
          ((2 : ℝ) ^ (-(m + 2 : ℤ)) / ((21 * (m : ℝ)) * (2 : ℝ) ^ (-(2 * m : ℤ)))) := by
      have hpow_rel : (2 : ℝ) ^ (-(m + 2 : ℤ)) =
          (1 / 4 : ℝ) * (2 : ℝ) ^ (m : ℤ) * (2 : ℝ) ^ (-(2 * m : ℤ)) := by
        have hexp : (-(m + 2 : ℤ)) = (-2 : ℤ) + ((m : ℤ) + (-(2 * m : ℤ))) := by omega
        rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
        ring
      rw [hpow_rel]
      field_simp [hm_pos.ne', hpow_pos.ne']
      ring
    rw [hscale]
    have hdiv : (2 : ℝ) ^ (-(m + 2 : ℤ)) / ((21 * (m : ℝ)) * (2 : ℝ) ^ (-(2 * m : ℤ))) ≤ |C| :=
      (div_le_iff₀ (by positivity)).mpr hupper
    nlinarith
  linarith [hM m hmM]

end

end Papers.arxiv_2303_12477
