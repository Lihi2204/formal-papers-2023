module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Zargar, "The union-closed sets
   conjecture for non-uniform distributions", arXiv:2305.19338,
   https://arxiv.org/abs/2305.19338v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2305_19338.Functionals
public import Papers.arxiv_2305_19338.TypeI

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type II Optimization for `F_{k,m}`

This module formalizes Section 5 of `arXiv:2305.19338v2`, treating type II two-point measures
`(1 - φ / x) δ_0 + (φ / x) δ_x` for `x ∈ [φ, 1]` and `0 < φ < 1 / 2`.

## Main declarations

* `Papers.arxiv_2305_19338.F_km_twoPointProb_zero_one`: closed-form evaluation of `F_{k,m}` at
  `(1 - φ) δ_0 + φ δ_1`.
* `Papers.arxiv_2305_19338.F_km_typeII_one_pos`: positivity at the right endpoint `x = 1` for
  `k ≥ 5`, `1 ≤ m ≤ √k`, and `0 < φ < 1 / 2`.
* `Papers.arxiv_2305_19338.tauExpr`: simplified `negMulLog`-linear decomposition of
  `τ(x) = x * F_{k,m}((1 - φ / x) δ_0 + (φ / x) δ_x)`.
* `Papers.arxiv_2305_19338.tau_concaveOn`: concavity of `τ(x)` on `[φ, 1]`.
* `Papers.arxiv_2305_19338.tau_ge_convexComb`: endpoint convexity lower bound for
  `x * F_{k,m}((1 - φ / x) δ_0 + (φ / x) δ_x)` on `[φ, 1]`.

## Source correspondence

* Section 5 (`arXiv:2305.19338v2`, lines 689–786): `F_km_twoPointProb_zero_one`,
  `F_km_typeII_one_pos`, `tau_concaveOn`, `tau_ge_convexComb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19338

section Helpers

private lemma sum_range_cast (k : ℕ) :
    (∑ j ∈ Finset.range k, (j : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma sum_range_sq_cast (k : ℕ) :
    (∑ j ∈ Finset.range k, (j : ℝ) ^ 2) =
      ((k : ℝ) - 1) * (k : ℝ) * (2 * (k : ℝ) - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma sum_range_cube_cast (k : ℕ) :
    (∑ j ∈ Finset.range k, (j : ℝ) ^ 3) = ((k : ℝ) * ((k : ℝ) - 1) / 2) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma log_le_sub_one_sub_half_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.log t ≤ (t - 1) - (1 - t) ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u ↦ Real.log u - (u - 1) + (1 - u) ^ 2 / 2
  let f' : ℝ → ℝ := fun u ↦ (1 - u) ^ 2 / u
  have hcont : ContinuousOn f (Set.Ioi 0) := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ (continuousOn_id.sub continuousOn_const)) ?_
    · exact Real.continuousOn_log.mono fun u hu ↦ ne_of_gt hu
    · exact ((continuousOn_const.sub continuousOn_id).pow 2).div_const 2
  have hderiv : ∀ u ∈ interior (Set.Ioi (0 : ℝ)),
      HasDerivWithinAt f (f' u) (interior (Set.Ioi (0 : ℝ))) u := by
    intro u hu
    rw [interior_Ioi] at hu
    have hlog := Real.hasDerivAt_log hu.ne'
    have hlin := (hasDerivAt_id u).sub_const (1 : ℝ)
    have hsq := (((hasDerivAt_id u).const_sub (1 : ℝ)).pow 2).div_const (2 : ℝ)
    have hall := (hlog.sub hlin).add hsq
    refine hall.hasDerivWithinAt.congr_deriv ?_
    have hu0 : u ≠ 0 := hu.ne'
    dsimp [f']
    field_simp
    ring
  have hnonneg : ∀ u ∈ interior (Set.Ioi (0 : ℝ)), 0 ≤ f' u := by
    intro u hu
    rw [interior_Ioi] at hu
    exact div_nonneg (sq_nonneg _) hu.le
  have hmono : MonotoneOn f (Set.Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) hcont hderiv hnonneg
  have hle := hmono ht0 (Set.mem_Ioi.mpr zero_lt_one) ht1
  dsimp [f] at hle
  simp only [Real.log_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero] at hle
  linarith

private lemma concaveOn_negMulLog_affine {s : Set ℝ} (hs : Convex ℝ s) (a b : ℝ)
    (hnonneg : ∀ x ∈ s, 0 ≤ a + b * x) :
    ConcaveOn ℝ s (fun x ↦ Real.negMulLog (a + b * x)) := by
  refine ⟨hs, fun x hx y hy u v hu hv huv ↦ ?_⟩
  dsimp only
  have harg : a + b * (u • x + v • y) = u • (a + b * x) + v • (a + b * y) := by
    simp only [smul_eq_mul]
    calc
      a + b * (u * x + v * y) = (u + v) * a + b * (u * x + v * y) := by rw [huv, one_mul]
      _ = u * (a + b * x) + v * (a + b * y) := by ring
  rw [harg]
  exact Real.concaveOn_negMulLog.2 (hnonneg x hx) (hnonneg y hy) hu hv huv

private lemma concaveOn_affine {s : Set ℝ} (hs : Convex ℝ s) (a b : ℝ) :
    ConcaveOn ℝ s (fun x ↦ a + b * x) := by
  refine ⟨hs, fun x _ y _ u v _ _ huv ↦ ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  calc
    u * (a + b * x) + v * (a + b * y) = (u + v) * a + b * (u * x + v * y) := by ring
    _ ≤ a + b * (u * x + v * y) := by rw [huv, one_mul]

private lemma concaveOn_finset_sum {ι : Type*} (t : Finset ι) {s : Set ℝ} (hs : Convex ℝ s)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ t, ConcaveOn ℝ s (f i)) :
    ConcaveOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  refine ⟨hs, fun x hx y hy u v hu hv huv ↦ ?_⟩
  dsimp only
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 hx hy hu hv huv

end Helpers

section RightEndpoint

private noncomputable def Q_k (k : ℕ) : ℝ :=
  ((k : ℝ) ^ 2 + 3 * k - 2) / (2 * (k : ℝ) ^ 2) *
      Real.log (((k : ℝ) ^ 2 + 3 * k - 2) / (2 * (k : ℝ) ^ 2)) -
    ((k : ℝ) - 1) / (k : ℝ) ^ 2 * Real.log (((k : ℝ) - 1) / (k : ℝ) ^ 2) -
    ((k : ℝ) - 1) * Real.log k / (2 * k) +
    (∑ j ∈ Finset.range k, (1 / (k : ℝ)) * ((j : ℝ) / k) * Real.log ((j : ℝ) / k)) +
    3 / 2 * Real.log k

private lemma g_km_inv_inv (k m : ℕ) (hk : 1 ≤ k) :
    g_km k m (1 / (k : ℝ)) (1 / (k : ℝ)) =
      Real.negMulLog (((k : ℝ) ^ 2 + 3 * k - 2) / (2 * (k : ℝ) ^ 2)) +
        ∑ j ∈ Finset.Ico 1 k, Real.negMulLog (((j : ℝ) - 1) / (k : ℝ) ^ 2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [g_km_apply]
  have h1 : (1 - (k : ℝ) * (1 / (k : ℝ))) * (1 - (k : ℝ) * (1 / (k : ℝ))) = 0 := by
    field_simp; ring
  have h2 : 1 / (k : ℝ) + 1 / (k : ℝ) +
      ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * (1 / (k : ℝ)) * (1 / (k : ℝ)) =
      ((k : ℝ) ^ 2 + 3 * k - 2) / (2 * (k : ℝ) ^ 2) := by
    field_simp; ring
  have h3 : ∀ j ∈ Finset.Ico 1 k,
      1 / (k : ℝ) + 1 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * (1 / (k : ℝ)) * (1 / (k : ℝ)) =
        ((j : ℝ) - 1) / (k : ℝ) ^ 2 := by
    intro j _
    field_simp; ring
  rw [h1, Real.negMulLog_zero, zero_mul, add_zero, h2, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ congrArg Real.negMulLog (h3 j hj)

private lemma sum_ico_inv_sq_eq (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.Ico 1 k, Real.negMulLog (((j : ℝ) - 1) / (k : ℝ) ^ 2)) =
      -Real.negMulLog (((k : ℝ) - 1) / (k : ℝ) ^ 2) +
        (∑ j ∈ Finset.range k, (1 / (k : ℝ)) * Real.negMulLog ((j : ℝ) / k)) +
        ((k : ℝ) - 1) * Real.log k / (2 * k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hshift :
      (∑ j ∈ Finset.Ico 1 k, Real.negMulLog (((j : ℝ) - 1) / (k : ℝ) ^ 2)) =
        ∑ i ∈ Finset.range (k - 1), Real.negMulLog ((i : ℝ) / (k : ℝ) ^ 2) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring_nf
  have hsplit :
      (∑ i ∈ Finset.range k, Real.negMulLog ((i : ℝ) / (k : ℝ) ^ 2)) =
        (∑ i ∈ Finset.range (k - 1), Real.negMulLog ((i : ℝ) / (k : ℝ) ^ 2)) +
          Real.negMulLog (((k : ℝ) - 1) / (k : ℝ) ^ 2) := by
    nth_rw 1 [← Nat.sub_add_cancel hk]
    rw [Finset.sum_range_succ, Nat.cast_sub hk, Nat.cast_one]
  have hmul : ∀ i ∈ Finset.range k,
      Real.negMulLog ((i : ℝ) / (k : ℝ) ^ 2) =
        (1 / (k : ℝ)) * Real.negMulLog ((i : ℝ) / k) +
          ((i : ℝ) / (k : ℝ) ^ 2) * Real.log k := by
    intro i _
    have hi_eq : (i : ℝ) / (k : ℝ) ^ 2 = ((i : ℝ) / k) * (k : ℝ)⁻¹ := by
      field_simp
    have hinv : Real.negMulLog (k : ℝ)⁻¹ = (k : ℝ)⁻¹ * Real.log k := by
      rw [Real.negMulLog_def]; dsimp only; rw [Real.log_inv]; ring
    rw [hi_eq, Real.negMulLog_mul, hinv]
    field_simp
  have hsum_full :
      (∑ i ∈ Finset.range k, Real.negMulLog ((i : ℝ) / (k : ℝ) ^ 2)) =
        (∑ i ∈ Finset.range k, (1 / (k : ℝ)) * Real.negMulLog ((i : ℝ) / k)) +
          ((k : ℝ) - 1) * Real.log k / (2 * k) := by
    rw [Finset.sum_congr rfl hmul, Finset.sum_add_distrib]
    congr 1
    have hsum_i :
        (∑ i ∈ Finset.range k, (i : ℝ) / (k : ℝ) ^ 2 * Real.log k) =
          (∑ i ∈ Finset.range k, (i : ℝ)) * (Real.log k / (k : ℝ) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum_i, sum_range_cast]
    field_simp
  linarith

/-- Closed-form evaluation of `F_{k,m}` at the right-endpoint measure `(1 - φ) δ_0 + φ δ_1`. -/
theorem F_km_twoPointProb_zero_one (k m : ℕ) (hk : 1 ≤ k) {φ : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    F_km k m (twoPointProb 0 1 φ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hφ) =
      φ ^ 2 * (Real.negMulLog (((k : ℝ) ^ 2 + 3 * k - 2) / (2 * (k : ℝ) ^ 2)) +
        ∑ j ∈ Finset.Ico 1 k, Real.negMulLog (((j : ℝ) - 1) / (k : ℝ) ^ 2)) +
        φ * (1 - 2 * φ) * Real.log k - φ * (1 - φ) * Real.log m := by
  have htwo := F_km_twoPointProb k m (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) hφ
  rw [htwo, zero_div, g_km_zero_zero, g_km_zero_div k m hk, h_km_zero,
    show (1 : ℝ) / k = 1 / (k : ℝ) from rfl, h_km_div k m hk 1, Real.negMulLog_one,
    sub_self, Real.negMulLog_zero, zero_add, one_mul, add_zero, zero_mul, add_zero,
    g_km_inv_inv k m hk]
  ring

private lemma F_km_twoPointProb_zero_one_Q_k (k m : ℕ) (hk : 1 ≤ k) {φ : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    F_km k m (twoPointProb 0 1 φ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hφ) =
      -φ * (φ * Q_k k - 1 / 2 * Real.log k) +
        φ * (1 - φ) * (1 / 2 * Real.log k - Real.log m) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [F_km_twoPointProb_zero_one k m hk hφ, sum_ico_inv_sq_eq k hk]
  have hQ : Q_k k =
      -Real.negMulLog (((k : ℝ) ^ 2 + 3 * k - 2) / (2 * (k : ℝ) ^ 2)) +
        Real.negMulLog (((k : ℝ) - 1) / (k : ℝ) ^ 2) -
        ((k : ℝ) - 1) * Real.log k / (2 * k) -
        (∑ j ∈ Finset.range k, (1 / (k : ℝ)) * Real.negMulLog ((j : ℝ) / k)) +
        3 / 2 * Real.log k := by
    rw [Q_k]
    simp only [Real.negMulLog_def]
    have hsum :
        (∑ j ∈ Finset.range k, (1 / (k : ℝ)) * (-((j : ℝ) / k) * Real.log ((j : ℝ) / k))) =
          -(∑ j ∈ Finset.range k, (1 / (k : ℝ)) * ((j : ℝ) / k) * Real.log ((j : ℝ) / k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    ring
  rw [hQ]
  field_simp
  ring

private lemma Q_k_pos {k : ℕ} (hk : 6 ≤ k) : 0 < Q_k k := by
  have hk_real : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  let a : ℝ := ((k : ℝ) ^ 2 + 3 * k - 2) / (2 * (k : ℝ) ^ 2)
  let b : ℝ := ((k : ℝ) - 1) / (k : ℝ) ^ 2
  have ha0 : 0 < a := by
    dsimp [a]
    refine div_pos ?_ (by positivity)
    nlinarith
  have ha_ge : 1 / 2 ≤ a := by
    dsimp [a]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have ha_log : a - 1 ≤ a * Real.log a := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ha0)
    rw [Real.log_inv] at h1
    have h2 : a * (-Real.log a) ≤ a * (a⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 ha0.le
    rw [mul_sub, mul_inv_cancel₀ ha0.ne', mul_one] at h2
    linarith
  have hb0 : 0 < b := div_pos hk1_pos (by positivity)
  have hb1 : b ≤ 1 := by
    dsimp [b]
    rw [div_le_one (by positivity)]
    nlinarith
  have hb_log : 0 ≤ -(b * Real.log b) := by
    have hlog_le : Real.log b ≤ 0 := Real.log_nonpos hb0.le hb1
    nlinarith
  have hsum_lb : -((k : ℝ) - 1) * Real.log k / (2 * k) ≤
      ∑ j ∈ Finset.range k, (1 / (k : ℝ)) * ((j : ℝ) / k) * Real.log ((j : ℝ) / k) := by
    have hterm : ∀ j ∈ Finset.range k,
        -(1 / (k : ℝ)) * ((j : ℝ) / k) * Real.log k ≤
          (1 / (k : ℝ)) * ((j : ℝ) / k) * Real.log ((j : ℝ) / k) := by
      intro j _
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hj0
        have hjk : 1 / (k : ℝ) ≤ (j : ℝ) / k :=
          div_le_div_of_nonneg_right hj1 hk0.le
        have hlog := Real.log_le_log (by positivity) hjk
        rw [one_div, Real.log_inv] at hlog
        have hcoeff : 0 ≤ (1 / (k : ℝ)) * ((j : ℝ) / k) := by positivity
        nlinarith
    have hsum := Finset.sum_le_sum hterm
    have hlhs :
        (∑ j ∈ Finset.range k, -(1 / (k : ℝ)) * ((j : ℝ) / k) * Real.log k) =
          -((k : ℝ) - 1) * Real.log k / (2 * k) := by
      have hfac : ∀ j ∈ Finset.range k,
          -(1 / (k : ℝ)) * ((j : ℝ) / k) * Real.log k =
            (j : ℝ) * (-(Real.log k / (k : ℝ) ^ 2)) := by
        intro j _
        ring
      rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, sum_range_cast]
      field_simp
    linarith
  have hlogk : 1 < Real.log (k : ℝ) := by
    have hlog6 : 1 < Real.log (6 : ℝ) := by
      have hmul : (6 : ℝ) = 2 * 3 := by norm_num
      rw [hmul, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
    exact hlog6.trans_le (Real.log_le_log (by norm_num) hk_real)
  have hcomb : -1 / 2 + (1 / 2 + 1 / (k : ℝ)) * Real.log k ≤ Q_k k := by
    dsimp [Q_k, a, b] at *
    have hlin : -((k : ℝ) - 1) * Real.log k / (2 * k) -
        ((k : ℝ) - 1) * Real.log k / (2 * k) + 3 / 2 * Real.log k =
        (1 / 2 + 1 / (k : ℝ)) * Real.log k := by
      field_simp; ring
    linarith
  have hk_coeff : 1 / 2 < 1 / 2 + 1 / (k : ℝ) := lt_add_of_pos_right _ (by positivity)
  nlinarith

private lemma Q_k_lt_log {k : ℕ} (hk : 6 ≤ k) : Q_k k < Real.log (k : ℝ) := by
  have hk_real : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  let a : ℝ := ((k : ℝ) ^ 2 + 3 * k - 2) / (2 * (k : ℝ) ^ 2)
  let b : ℝ := ((k : ℝ) - 1) / (k : ℝ) ^ 2
  have ha0 : 0 < a := by
    dsimp [a]
    refine div_pos ?_ (by positivity)
    nlinarith
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_one (by positivity)]
    nlinarith
  have ha_ub : a * Real.log a ≤ a * ((a - 1) - (1 - a) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (log_le_sub_one_sub_half_sq ha0 ha1) ha0.le
  have hb_nonneg : 0 ≤ b := div_nonneg hk1_pos.le (by positivity)
  have hb_ub : -(b * Real.log b) ≤ ((k : ℝ) - 1) / (k : ℝ) ^ 2 * Real.log k + 1 / (k : ℝ) ^ 2 := by
    have hdiv : Real.log b = Real.log ((k : ℝ) - 1) - 2 * Real.log k := by
      dsimp [b]
      rw [Real.log_div hk1_pos.ne' (by positivity), Real.log_pow]
      ring
    have hratio : Real.log (k : ℝ) - Real.log ((k : ℝ) - 1) ≤ 1 / ((k : ℝ) - 1) := by
      rw [← Real.log_div hk0.ne' hk1_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk0 hk1_pos)
      have h2 : (k : ℝ) / ((k : ℝ) - 1) - 1 = 1 / ((k : ℝ) - 1) := by
        field_simp; ring
      linarith
    have hneg_b : -Real.log b ≤ Real.log k + 1 / ((k : ℝ) - 1) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hneg_b hb_nonneg
    have hsimp : b * (Real.log k + 1 / ((k : ℝ) - 1)) =
        ((k : ℝ) - 1) / (k : ℝ) ^ 2 * Real.log k + 1 / (k : ℝ) ^ 2 := by
      dsimp [b]
      field_simp
    linarith
  have hsum_ub :
      (∑ j ∈ Finset.range k, (1 / (k : ℝ)) * ((j : ℝ) / k) * Real.log ((j : ℝ) / k)) ≤
        -5 * ((k : ℝ) ^ 2 - 1) / (24 * (k : ℝ) ^ 2) := by
    have hterm : ∀ j ∈ Finset.range k,
        (1 / (k : ℝ)) * ((j : ℝ) / k) * Real.log ((j : ℝ) / k) ≤
          (1 / (k : ℝ)) * ((j : ℝ) / k) * (((j : ℝ) / k - 1) - (1 - (j : ℝ) / k) ^ 2 / 2) := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have hj_lt : j < k := Finset.mem_range.mp hj
        have hjk_pos : 0 < (j : ℝ) / k :=
          div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) hk0
        have hjk_le : (j : ℝ) / k ≤ 1 := by
          rw [div_le_one hk0]
          exact_mod_cast hj_lt.le
        exact mul_le_mul_of_nonneg_left (log_le_sub_one_sub_half_sq hjk_pos hjk_le)
          (by positivity)
    have hsum_le := Finset.sum_le_sum hterm
    have hpoly : ∀ j ∈ Finset.range k,
        (1 / (k : ℝ)) * ((j : ℝ) / k) * (((j : ℝ) / k - 1) - (1 - (j : ℝ) / k) ^ 2 / 2) =
          (j : ℝ) * (-(3 / (2 * (k : ℝ) ^ 2))) +
            (j : ℝ) ^ 2 * (2 / (k : ℝ) ^ 3) +
            (j : ℝ) ^ 3 * (-(1 / (2 * (k : ℝ) ^ 4))) := by
      intro j _
      ring
    have heval :
        (∑ j ∈ Finset.range k, (1 / (k : ℝ)) * ((j : ℝ) / k) *
            (((j : ℝ) / k - 1) - (1 - (j : ℝ) / k) ^ 2 / 2)) =
          -5 * ((k : ℝ) ^ 2 - 1) / (24 * (k : ℝ) ^ 2) := by
      rw [Finset.sum_congr rfl hpoly, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
        sum_range_cast, sum_range_sq_cast, sum_range_cube_cast]
      field_simp
      ring
    linarith
  have hlogk_ub : Real.log (k : ℝ) ≤ 9 / 5 + ((k : ℝ) - 6) / 6 := by
    have hlog6 : Real.log (6 : ℝ) ≤ 9 / 5 := by
      have hmul : (6 : ℝ) = 2 * 3 := by norm_num
      rw [hmul, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
    have hdiv6 : Real.log ((k : ℝ) / 6) ≤ (k : ℝ) / 6 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hk0.ne' (by norm_num)] at hdiv6
    linarith
  have hcoeff_logk : 0 ≤ (3 * (k : ℝ) - 2) / (2 * (k : ℝ) ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  have hlog_part :
      (3 * (k : ℝ) - 2) / (2 * (k : ℝ) ^ 2) * Real.log (k : ℝ) ≤
        (3 * (k : ℝ) - 2) / (2 * (k : ℝ) ^ 2) * (9 / 5 + ((k : ℝ) - 6) / 6) :=
    mul_le_mul_of_nonneg_left hlogk_ub hcoeff_logk
  have hlog_rearr :
      -(((k : ℝ) - 1) * Real.log k / (2 * k)) + 3 / 2 * Real.log k - Real.log k +
          ((k : ℝ) - 1) / (k : ℝ) ^ 2 * Real.log k =
        (3 * (k : ℝ) - 2) / (2 * (k : ℝ) ^ 2) * Real.log k := by
    field_simp; ring
  have hdiff_ub :
      Q_k k - Real.log k ≤
        a * ((a - 1) - (1 - a) ^ 2 / 2) +
          (3 * (k : ℝ) - 2) / (2 * (k : ℝ) ^ 2) * (9 / 5 + ((k : ℝ) - 6) / 6) +
          1 / (k : ℝ) ^ 2 - 5 * ((k : ℝ) ^ 2 - 1) / (24 * (k : ℝ) ^ 2) := by
    have hQ_eq : Q_k k - Real.log k =
        a * Real.log a + (-(b * Real.log b)) +
          (∑ j ∈ Finset.range k, (1 / (k : ℝ)) * ((j : ℝ) / k) * Real.log ((j : ℝ) / k)) +
          (-(((k : ℝ) - 1) * Real.log k / (2 * k)) + 3 / 2 * Real.log k - Real.log k) := by
      dsimp [Q_k, a, b]; ring
    calc Q_k k - Real.log k
        ≤ a * ((a - 1) - (1 - a) ^ 2 / 2) +
            (((k : ℝ) - 1) / (k : ℝ) ^ 2 * Real.log k + 1 / (k : ℝ) ^ 2) +
            (-(5 * ((k : ℝ) ^ 2 - 1) / (24 * (k : ℝ) ^ 2))) +
            (-(((k : ℝ) - 1) * Real.log k / (2 * k)) + 3 / 2 * Real.log k - Real.log k) := by
          rw [hQ_eq]
          refine add_le_add (add_le_add (add_le_add ha_ub hb_ub) ?_) le_rfl
          rw [show -(5 * ((k : ℝ) ^ 2 - 1) / (24 * (k : ℝ) ^ 2)) =
              -5 * ((k : ℝ) ^ 2 - 1) / (24 * (k : ℝ) ^ 2) by ring]
          exact hsum_ub
      _ = a * ((a - 1) - (1 - a) ^ 2 / 2) +
            (3 * (k : ℝ) - 2) / (2 * (k : ℝ) ^ 2) * Real.log k +
            1 / (k : ℝ) ^ 2 - 5 * ((k : ℝ) ^ 2 - 1) / (24 * (k : ℝ) ^ 2) := by
          rw [← hlog_rearr]; ring
      _ ≤ a * ((a - 1) - (1 - a) ^ 2 / 2) +
            (3 * (k : ℝ) - 2) / (2 * (k : ℝ) ^ 2) * (9 / 5 + ((k : ℝ) - 6) / 6) +
            1 / (k : ℝ) ^ 2 - 5 * ((k : ℝ) ^ 2 - 1) / (24 * (k : ℝ) ^ 2) := by
          gcongr
  let n : ℝ := (k : ℝ) - 6
  have hn : 0 ≤ n := by dsimp [n]; linarith
  have hk_eq : (k : ℝ) = n + 6 := by dsimp [n]; ring
  have hneg_poly :
      0 < -(a * ((a - 1) - (1 - a) ^ 2 / 2) +
          (3 * (k : ℝ) - 2) / (2 * (k : ℝ) ^ 2) * (9 / 5 + ((k : ℝ) - 6) / 6) +
          1 / (k : ℝ) ^ 2 - 5 * ((k : ℝ) ^ 2 - 1) / (24 * (k : ℝ) ^ 2)) * (120 * (k : ℝ) ^ 6) := by
    have hpoly_eq :
        -(a * ((a - 1) - (1 - a) ^ 2 / 2) +
            (3 * (k : ℝ) - 2) / (2 * (k : ℝ) ^ 2) * (9 / 5 + ((k : ℝ) - 6) / 6) +
            1 / (k : ℝ) ^ 2 - 5 * ((k : ℝ) ^ 2 - 1) / (24 * (k : ℝ) ^ 2)) *
            (120 * (k : ℝ) ^ 6) =
          65 / 2 * n ^ 6 + 2047 / 2 * n ^ 5 + 25567 / 2 * n ^ 4 + 158793 / 2 * n ^ 3 +
            246306 * n ^ 2 + 310104 * n + 18192 := by
      dsimp [a]
      rw [hk_eq]
      field_simp
      ring
    rw [hpoly_eq]
    positivity
  have hk6_pos : 0 < 120 * (k : ℝ) ^ 6 := by positivity
  have hexpr_neg :
      a * ((a - 1) - (1 - a) ^ 2 / 2) +
          (3 * (k : ℝ) - 2) / (2 * (k : ℝ) ^ 2) * (9 / 5 + ((k : ℝ) - 6) / 6) +
          1 / (k : ℝ) ^ 2 - 5 * ((k : ℝ) ^ 2 - 1) / (24 * (k : ℝ) ^ 2) < 0 := by
    nlinarith
  linarith

private lemma F_km_typeII_one_pos_five {m : ℕ} (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt 5)
    {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) :
    0 < F_km 5 m (twoPointProb 0 1 φ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩) := by
  have hm_sq : (m : ℝ) ^ 2 ≤ (Real.sqrt 5) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg m) hm2 2
  rw [Real.sq_sqrt (by norm_num)] at hm_sq
  have hm_le2 : (m : ℝ) ≤ 2 := by
    have hm_lt3 : m < 3 := by
      by_contra h
      have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_not_lt h
      nlinarith
    exact_mod_cast Nat.le_of_lt_succ hm_lt3
  have hlog_m : Real.log (m : ℝ) ≤ Real.log 2 :=
    Real.log_le_log (Nat.cast_pos.mpr hm1) hm_le2
  have hg5 :
      Real.negMulLog (((5 : ℝ) ^ 2 + 3 * 5 - 2) / (2 * (5 : ℝ) ^ 2)) +
          ∑ j ∈ Finset.Ico (1 : ℕ) 5, Real.negMulLog (((j : ℝ) - 1) / (5 : ℝ) ^ 2) =
        Real.negMulLog (19 / 25) + Real.negMulLog (1 / 25) + Real.negMulLog (2 / 25) +
          Real.negMulLog (3 / 25) := by
    have hico : Finset.Ico (1 : ℕ) 5 = {1, 2, 3, 4} := by decide
    rw [hico]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
    ring
  have h19 : 114 / 625 ≤ Real.negMulLog (19 / 25) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 19 / 25 by norm_num)
    rw [Real.negMulLog_def]
    dsimp only
    nlinarith
  have h1 : Real.negMulLog (1 / 25) = 2 / 25 * Real.log 5 := by
    rw [Real.negMulLog_def]
    dsimp only
    rw [show (1 : ℝ) / 25 = ((5 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have h2 : Real.negMulLog (2 / 25) = 4 / 25 * Real.log 5 - 2 / 25 * Real.log 2 := by
    rw [Real.negMulLog_def]
    dsimp only
    rw [Real.log_div (by norm_num) (by norm_num), show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num,
      Real.log_pow]
    push_cast
    ring
  have h3 : Real.negMulLog (3 / 25) = 6 / 25 * Real.log 5 - 3 / 25 * Real.log 3 := by
    rw [Real.negMulLog_def]
    dsimp only
    rw [Real.log_div (by norm_num) (by norm_num), show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num,
      Real.log_pow]
    push_cast
    ring
  have hg5_gt : Real.log 2 <
      Real.negMulLog (((5 : ℝ) ^ 2 + 3 * 5 - 2) / (2 * (5 : ℝ) ^ 2)) +
        ∑ j ∈ Finset.Ico (1 : ℕ) 5, Real.negMulLog (((j : ℝ) - 1) / (5 : ℝ) ^ 2) := by
    rw [hg5, h1, h2, h3]
    linarith [Real.log_five_gt_d9, Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hlog5_gt_log2 : 0 < Real.log 5 - Real.log 2 := by
    linarith [Real.log_five_gt_d9, Real.log_two_lt_d9]
  have hφ_mem : φ ∈ Set.Icc (0 : ℝ) 1 := ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩
  rw [F_km_twoPointProb_zero_one 5 m (by norm_num) hφ_mem]
  have hφ_nonneg : 0 ≤ φ * (1 - φ) := mul_nonneg hφ0.le (by linarith)
  have hstep1 :
      φ ^ 2 * (Real.negMulLog (((5 : ℝ) ^ 2 + 3 * 5 - 2) / (2 * (5 : ℝ) ^ 2)) +
          ∑ j ∈ Finset.Ico (1 : ℕ) 5, Real.negMulLog (((j : ℝ) - 1) / (5 : ℝ) ^ 2)) +
          φ * (1 - 2 * φ) * Real.log 5 - φ * (1 - φ) * Real.log 2 ≤
        φ ^ 2 * (Real.negMulLog (((5 : ℝ) ^ 2 + 3 * 5 - 2) / (2 * (5 : ℝ) ^ 2)) +
          ∑ j ∈ Finset.Ico (1 : ℕ) 5, Real.negMulLog (((j : ℝ) - 1) / (5 : ℝ) ^ 2)) +
          φ * (1 - 2 * φ) * Real.log 5 - φ * (1 - φ) * Real.log m := by
    have hmul := mul_le_mul_of_nonneg_left hlog_m hφ_nonneg
    linarith
  have hfac :
      φ ^ 2 * (Real.negMulLog (((5 : ℝ) ^ 2 + 3 * 5 - 2) / (2 * (5 : ℝ) ^ 2)) +
          ∑ j ∈ Finset.Ico (1 : ℕ) 5, Real.negMulLog (((j : ℝ) - 1) / (5 : ℝ) ^ 2)) +
          φ * (1 - 2 * φ) * Real.log 5 - φ * (1 - φ) * Real.log 2 =
        φ * ((1 - 2 * φ) * (Real.log 5 - Real.log 2) +
          φ * (Real.negMulLog (((5 : ℝ) ^ 2 + 3 * 5 - 2) / (2 * (5 : ℝ) ^ 2)) +
            ∑ j ∈ Finset.Ico (1 : ℕ) 5, Real.negMulLog (((j : ℝ) - 1) / (5 : ℝ) ^ 2) -
              Real.log 2)) := by
    ring
  have hpos_inner :
      0 < (1 - 2 * φ) * (Real.log 5 - Real.log 2) +
        φ * (Real.negMulLog (((5 : ℝ) ^ 2 + 3 * 5 - 2) / (2 * (5 : ℝ) ^ 2)) +
          ∑ j ∈ Finset.Ico (1 : ℕ) 5, Real.negMulLog (((j : ℝ) - 1) / (5 : ℝ) ^ 2) -
            Real.log 2) := by
    have ht1 : 0 < (1 - 2 * φ) * (Real.log 5 - Real.log 2) :=
      mul_pos (by linarith) hlog5_gt_log2
    have ht2 : 0 < φ * (Real.negMulLog (((5 : ℝ) ^ 2 + 3 * 5 - 2) / (2 * (5 : ℝ) ^ 2)) +
        ∑ j ∈ Finset.Ico (1 : ℕ) 5, Real.negMulLog (((j : ℝ) - 1) / (5 : ℝ) ^ 2) -
          Real.log 2) :=
      mul_pos hφ0 (sub_pos.mpr hg5_gt)
    linarith
  have hpos : 0 < φ * ((1 - 2 * φ) * (Real.log 5 - Real.log 2) +
      φ * (Real.negMulLog (((5 : ℝ) ^ 2 + 3 * 5 - 2) / (2 * (5 : ℝ) ^ 2)) +
        ∑ j ∈ Finset.Ico (1 : ℕ) 5, Real.negMulLog (((j : ℝ) - 1) / (5 : ℝ) ^ 2) -
          Real.log 2)) :=
    mul_pos hφ0 hpos_inner
  linarith

/-- Positivity of `F_{k,m}` at the type II right endpoint `(1 - φ) δ_0 + φ δ_1`
for `k ≥ 5`, `1 ≤ m ≤ √k`, and `0 < φ < 1 / 2`. -/
theorem F_km_typeII_one_pos {k m : ℕ} (hk : 5 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : (m : ℝ) ≤ Real.sqrt k) {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) :
    0 < F_km k m (twoPointProb 0 1 φ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩) := by
  rcases eq_or_lt_of_le hk with rfl | hk6
  · exact F_km_typeII_one_pos_five hm1 hm2 hφ0 hφ1
  · have hk6' : 6 ≤ k := hk6
    have hk1 : 1 ≤ k := by omega
    have hk_real : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6'
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hlog_m : Real.log (m : ℝ) ≤ 1 / 2 * Real.log (k : ℝ) := by
      have h1 : Real.log (m : ℝ) ≤ Real.log (Real.sqrt k) :=
        Real.log_le_log (Nat.cast_pos.mpr hm1) hm2
      have h2 : 2 * Real.log (Real.sqrt k) = Real.log (k : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
          Real.sq_sqrt (Nat.cast_nonneg k)]
      linarith
    have hφ_nonneg : 0 ≤ φ * (1 - φ) := mul_nonneg hφ0.le (by linarith)
    have hφ_mem : φ ∈ Set.Icc (0 : ℝ) 1 := ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩
    rw [F_km_twoPointProb_zero_one_Q_k k m hk1 hφ_mem]
    have hrem : 0 ≤ φ * (1 - φ) * (1 / 2 * Real.log k - Real.log m) :=
      mul_nonneg hφ_nonneg (sub_nonneg.mpr hlog_m)
    have hmain :
        -φ * (φ * Q_k k - 1 / 2 * Real.log k) =
          φ * ((1 - 2 * φ) * (1 / 2 * Real.log k) + φ * (Real.log k - Q_k k)) := by
      ring
    have ht1 : 0 < (1 - 2 * φ) * (1 / 2 * Real.log k) :=
      mul_pos (by linarith) (by linarith)
    have ht2 : 0 < φ * (Real.log k - Q_k k) :=
      mul_pos hφ0 (sub_pos.mpr (Q_k_lt_log hk6'))
    have hQpos := Q_k_pos hk6'
    have hpos : 0 < φ * ((1 - 2 * φ) * (1 / 2 * Real.log k) + φ * (Real.log k - Q_k k)) :=
      mul_pos hφ0 (by linarith [hQpos])
    linarith

end RightEndpoint

section Concavity

/-- Simplified representation of `τ(x) = x * F_{k,m}((1 - φ / x) δ_0 + (φ / x) δ_x)` as a
nonnegative linear combination of `Real.negMulLog` composed with affine functions plus an affine
function of `x`. -/
@[expose] noncomputable def tauExpr (k m : ℕ) (φ x : ℝ) : ℝ :=
  φ * (1 - 2 * φ) * Real.negMulLog (1 - x) +
    φ * (1 - φ) * Real.negMulLog x +
    φ * (x - 2 * φ) * Real.log k -
    φ * (1 - φ) * x * Real.log m +
    φ ^ 2 * Real.negMulLog (2 / (k : ℝ) + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * x / (k : ℝ) ^ 2) +
    φ ^ 2 * ∑ j ∈ Finset.Ico 1 k,
      Real.negMulLog (2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * x / (k : ℝ) ^ 2)

lemma tauExpr_apply (k m : ℕ) (φ x : ℝ) :
    tauExpr k m φ x =
      φ * (1 - 2 * φ) * Real.negMulLog (1 - x) +
        φ * (1 - φ) * Real.negMulLog x +
        φ * (x - 2 * φ) * Real.log k -
        φ * (1 - φ) * x * Real.log m +
        φ ^ 2 * Real.negMulLog
          (2 / (k : ℝ) + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * x / (k : ℝ) ^ 2) +
        φ ^ 2 * ∑ j ∈ Finset.Ico 1 k,
          Real.negMulLog (2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * x / (k : ℝ) ^ 2) := rfl

private lemma sum_ico_linear_factors (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    (2 / (k : ℝ) + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * x / (k : ℝ) ^ 2) +
        ∑ j ∈ Finset.Ico 1 k, (2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * x / (k : ℝ) ^ 2) =
      2 - x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_j : (∑ j ∈ Finset.Ico 1 k, (j : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have h0 :
        (∑ j ∈ Finset.range k, (j : ℝ)) = 0 + ∑ j ∈ Finset.Ico 1 k, (j : ℝ) := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hk, Nat.cast_zero]
    linarith [sum_range_cast k]
  have hsum_ico :
      (∑ j ∈ Finset.Ico 1 k, (2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * x / (k : ℝ) ^ 2)) =
        (∑ _j ∈ Finset.Ico 1 k, (2 / (k : ℝ))) -
          (∑ _j ∈ Finset.Ico 1 k, (2 * (k : ℝ) + 1) * x / (k : ℝ) ^ 2) +
          (∑ j ∈ Finset.Ico 1 k, (j : ℝ)) * (x / (k : ℝ) ^ 2) := by
    have hsplit : ∀ j ∈ Finset.Ico 1 k,
        (2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * x / (k : ℝ) ^ 2) =
          (2 / (k : ℝ) - (2 * (k : ℝ) + 1) * x / (k : ℝ) ^ 2) +
            (j : ℝ) * (x / (k : ℝ) ^ 2) := fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
  rw [hsum_ico, Finset.sum_const, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub hk, Nat.cast_one, hsum_j]
  field_simp
  ring

/-- Closed-form evaluation of `x * F_{k,m}((1 - φ / x) δ_0 + (φ / x) δ_x)` matching `tauExpr`. -/
theorem mul_F_km_typeII_eq_tauExpr {k m : ℕ} (hk : 1 ≤ k) {φ x : ℝ} (hφ0 : 0 < φ)
    (hx : x ∈ Set.Icc φ 1) :
    x * F_km k m (twoPointProb 0 x (φ / x) ⟨le_rfl, zero_le_one⟩
        ⟨hφ0.le.trans hx.1, hx.2⟩
        ⟨div_nonneg hφ0.le (hφ0.le.trans hx.1),
          (div_le_one (hφ0.trans_le hx.1)).mpr hx.1⟩) =
      tauExpr k m φ x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx0 : x ≠ 0 := (hφ0.trans_le hx.1).ne'
  have htwo := F_km_twoPointProb k m (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨hφ0.le.trans hx.1, hx.2⟩ : x ∈ Set.Icc 0 1)
    (⟨div_nonneg hφ0.le (hφ0.le.trans hx.1),
      (div_le_one (hφ0.trans_le hx.1)).mpr hx.1⟩ : φ / x ∈ Set.Icc 0 1)
  rw [htwo, zero_div, g_km_zero_zero, g_km_zero_div k m hk, h_km_zero, h_km_div k m hk x,
    g_km_apply]
  have h1 : (1 - (k : ℝ) * (x / k)) * (1 - (k : ℝ) * (x / k)) = (1 - x) * (1 - x) := by
    field_simp
  have h2 : x / (k : ℝ) + x / k +
      ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * (x / k) * (x / k) =
      x * (2 / (k : ℝ) + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * x / (k : ℝ) ^ 2) := by
    field_simp; ring
  have h3 : ∀ j ∈ Finset.Ico 1 k,
      x / (k : ℝ) + x / k - (2 * (k : ℝ) - (j : ℝ) + 1) * (x / k) * (x / k) =
        x * (2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * x / (k : ℝ) ^ 2) := by
    intro j _
    field_simp; ring
  rw [h1, Real.negMulLog_mul, h2, Real.negMulLog_mul]
  have hsum_negMulLog :
      (∑ j ∈ Finset.Ico 1 k,
          Real.negMulLog (x / (k : ℝ) + x / k -
            (2 * (k : ℝ) - (j : ℝ) + 1) * (x / k) * (x / k))) =
        (∑ j ∈ Finset.Ico 1 k,
            (2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * x / (k : ℝ) ^ 2)) *
          Real.negMulLog x +
          x * ∑ j ∈ Finset.Ico 1 k,
            Real.negMulLog (2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * x / (k : ℝ) ^ 2) := by
    have hterm : ∀ j ∈ Finset.Ico 1 k,
        Real.negMulLog (x / (k : ℝ) + x / k -
            (2 * (k : ℝ) - (j : ℝ) + 1) * (x / k) * (x / k)) =
          (2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * x / (k : ℝ) ^ 2) * Real.negMulLog x +
            x * Real.negMulLog (2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * x / (k : ℝ) ^ 2) := by
      intro j hj
      rw [h3 j hj, Real.negMulLog_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum_negMulLog]
  have hlin := sum_ico_linear_factors k hk x
  rw [tauExpr_apply]
  have hsum_eq :
      (∑ j ∈ Finset.Ico 1 k,
          (2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * x / (k : ℝ) ^ 2)) =
        (2 - x) - (2 / (k : ℝ) + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * x / (k : ℝ) ^ 2) := by
    linarith
  rw [hsum_eq]
  field_simp
  ring

private lemma tauExpr_concaveOn {k m : ℕ} (hk : 2 ≤ k) {φ : ℝ} (hφ0 : 0 < φ)
    (hφ1 : φ < 1 / 2) :
    ConcaveOn ℝ (Set.Icc φ 1) (fun x ↦ tauExpr k m φ x) := by
  have hs : Convex ℝ (Set.Icc φ 1) := convex_Icc φ 1
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hc1 : ConcaveOn ℝ (Set.Icc φ 1)
      (fun x ↦ φ * (1 - 2 * φ) * Real.negMulLog (1 - x)) := by
    have hbase := concaveOn_negMulLog_affine hs 1 (-1) fun x hx ↦ by
      have : x ≤ 1 := hx.2
      linarith
    have hnonneg : 0 ≤ φ * (1 - 2 * φ) := mul_nonneg hφ0.le (by linarith)
    have hsmul := hbase.smul hnonneg
    refine hsmul.congr fun x _ ↦ ?_
    simp only [smul_eq_mul]
    exact congrArg (fun z ↦ φ * (1 - 2 * φ) * Real.negMulLog z) (by ring)
  have hc2 : ConcaveOn ℝ (Set.Icc φ 1)
      (fun x ↦ φ * (1 - φ) * Real.negMulLog x) := by
    have hbase := concaveOn_negMulLog_affine hs 0 1 fun x hx ↦ by
      have : 0 ≤ x := hφ0.le.trans hx.1
      linarith
    have hnonneg : 0 ≤ φ * (1 - φ) := mul_nonneg hφ0.le (by linarith)
    have hsmul := hbase.smul hnonneg
    refine hsmul.congr fun x _ ↦ ?_
    simp only [smul_eq_mul, zero_add, one_mul]
  have hc3 : ConcaveOn ℝ (Set.Icc φ 1) (fun x ↦ φ * (x - 2 * φ) * Real.log k) := by
    refine (concaveOn_affine hs (-2 * φ ^ 2 * Real.log k) (φ * Real.log k)).congr fun x _ ↦ ?_
    ring
  have hc4 : ConcaveOn ℝ (Set.Icc φ 1) (fun x ↦ -(φ * (1 - φ) * x * Real.log m)) := by
    refine (concaveOn_affine hs 0 (-(φ * (1 - φ) * Real.log m))).congr fun x _ ↦ ?_
    ring
  have hc5 : ConcaveOn ℝ (Set.Icc φ 1)
      (fun x ↦ φ ^ 2 * Real.negMulLog
        (2 / (k : ℝ) + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * x / (k : ℝ) ^ 2)) := by
    have hc_pos : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 - 1 := by nlinarith
    have hbase := concaveOn_negMulLog_affine hs (2 / (k : ℝ))
        (((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / (k : ℝ) ^ 2) fun x hx ↦ by
      have hx0 : 0 ≤ x := hφ0.le.trans hx.1
      have hterm : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / (k : ℝ) ^ 2 * x := by positivity
      positivity
    have hsmul := hbase.smul (sq_nonneg φ)
    refine hsmul.congr fun x _ ↦ ?_
    simp only [smul_eq_mul]
    exact congrArg (fun z ↦ φ ^ 2 * Real.negMulLog z) (by ring)
  have hc6 : ConcaveOn ℝ (Set.Icc φ 1)
      (fun x ↦ φ ^ 2 * ∑ j ∈ Finset.Ico 1 k,
        Real.negMulLog (2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * x / (k : ℝ) ^ 2)) := by
    have hsum : ConcaveOn ℝ (Set.Icc φ 1)
        (fun x ↦ ∑ j ∈ Finset.Ico 1 k,
          Real.negMulLog (2 / (k : ℝ) - (2 * (k : ℝ) - (j : ℝ) + 1) * x / (k : ℝ) ^ 2)) := by
      refine concaveOn_finset_sum (Finset.Ico 1 k) hs _ fun j hj ↦ ?_
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      have hjk : (j : ℝ) < k := by exact_mod_cast (Finset.mem_Ico.mp hj).2
      have hbase := concaveOn_negMulLog_affine hs (2 / (k : ℝ))
          (-((2 * (k : ℝ) - (j : ℝ) + 1) / (k : ℝ) ^ 2)) fun x hx ↦ by
        have hx0 : 0 ≤ x := hφ0.le.trans hx.1
        have hx1 : x ≤ 1 := hx.2
        have hcoef_nonneg : 0 ≤ 2 * (k : ℝ) - (j : ℝ) + 1 := by linarith
        have hcoef_le : 2 * (k : ℝ) - (j : ℝ) + 1 ≤ 2 * k := by linarith
        have hprod : (2 * (k : ℝ) - (j : ℝ) + 1) * x ≤ 2 * k := by
          calc (2 * (k : ℝ) - (j : ℝ) + 1) * x ≤ (2 * k) * 1 :=
            mul_le_mul hcoef_le hx1 hx0 (by linarith)
            _ = 2 * k := mul_one _
        have hle : (2 * (k : ℝ) - (j : ℝ) + 1) / (k : ℝ) ^ 2 * x ≤ 2 / (k : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hk0]
          nlinarith
        linarith
      refine hbase.congr fun x _ ↦ ?_
      exact congrArg Real.negMulLog (by ring)
    have hsmul := hsum.smul (sq_nonneg φ)
    refine hsmul.congr fun x _ ↦ ?_
    simp only [smul_eq_mul]
  have hall := (((((hc1.add hc2).add hc3).add hc4).add hc5).add hc6)
  refine hall.congr fun x _ ↦ ?_
  rw [tauExpr_apply]
  simp only [Pi.add_apply]
  ring

/-- Concavity of `τ(x) = x * F_{k,m}((1 - φ / x) δ_0 + (φ / x) δ_x)` on `x ∈ [φ, 1]` for `k ≥ 2`. -/
theorem tau_concaveOn {k m : ℕ} (hk : 2 ≤ k) {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) :
    ConcaveOn ℝ (Set.Icc φ 1) (fun x ↦
      if hx : x ∈ Set.Icc φ 1 then
        x * F_km k m (twoPointProb 0 x (φ / x) ⟨le_rfl, zero_le_one⟩
          ⟨hφ0.le.trans hx.1, hx.2⟩
          ⟨div_nonneg hφ0.le (hφ0.le.trans hx.1),
            (div_le_one (hφ0.trans_le hx.1)).mpr hx.1⟩)
      else 0) := by
  refine (tauExpr_concaveOn (m := m) hk hφ0 hφ1).congr fun x hx ↦ ?_
  rw [dite_eq_left hx, mul_F_km_typeII_eq_tauExpr (by omega) hφ0 hx]

/-- Convex-combination lower bound for `τ(x)` from its endpoints at `x = φ` and `x = 1`. -/
theorem tau_ge_convexComb {k m : ℕ} (hk : 2 ≤ k) {φ x : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2)
    (hx : x ∈ Set.Icc φ 1) :
    ((1 - x) / (1 - φ)) *
        (φ * F_km k m (diracProb φ ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩)) +
      ((x - φ) / (1 - φ)) *
        F_km k m (twoPointProb 0 1 φ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
          ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩) ≤
      x * F_km k m (twoPointProb 0 x (φ / x) ⟨le_rfl, zero_le_one⟩
        ⟨hφ0.le.trans hx.1, hx.2⟩
        ⟨div_nonneg hφ0.le (hφ0.le.trans hx.1),
          (div_le_one (hφ0.trans_le hx.1)).mpr hx.1⟩) := by
  have h1φ : 0 < 1 - φ := by linarith
  let a : ℝ := (1 - x) / (1 - φ)
  let b : ℝ := (x - φ) / (1 - φ)
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx.2) h1φ.le
  have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx.1) h1φ.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp
    ring
  have hx_comb : a • φ + b • (1 : ℝ) = x := by
    change a * φ + b * 1 = x
    dsimp [a, b]
    field_simp
    ring
  have hφ_mem : φ ∈ Set.Icc φ 1 := ⟨le_rfl, hφ1.le.trans (by norm_num)⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc φ 1 := ⟨hφ1.le.trans (by norm_num), le_rfl⟩
  have hφ_01 : φ ∈ Set.Icc (0 : ℝ) 1 := ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩
  have hineq := (tau_concaveOn (m := m) hk hφ0 hφ1).2 hφ_mem h1_mem ha0 hb0 hab
  dsimp only at hineq
  rw [hx_comb, dite_eq_left hφ_mem, dite_eq_left h1_mem, dite_eq_left hx] at hineq
  have hleft_pt :
      twoPointProb 0 φ (φ / φ) ⟨le_rfl, zero_le_one⟩ hφ_01
          ⟨div_nonneg hφ0.le hφ0.le, (div_le_one hφ0).mpr le_rfl⟩ =
        diracProb φ hφ_01 := by
    have hdiv : φ / φ = 1 := div_self hφ0.ne'
    simp only [hdiv]
    exact twoPointProb_one 0 φ ⟨le_rfl, zero_le_one⟩ hφ_01
  have hright_pt :
      twoPointProb 0 1 (φ / 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
          ⟨div_nonneg hφ0.le zero_le_one, (div_le_one zero_lt_one).mpr h1_mem.1⟩ =
        twoPointProb 0 1 φ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hφ_01 := by
    simp only [div_one]
  rw [hleft_pt, hright_pt, one_mul] at hineq
  simpa only [smul_eq_mul] using hineq

/-- Positivity of `F_{k,m}` on all type II measures `(1 - φ / x) δ_0 + (φ / x) δ_x` for `k ≥ 5`,
`1 ≤ m ≤ √k`, `0 < φ < 1 / 2`, and `x ∈ [φ, 1]`. -/
theorem F_km_typeII_pos {k m : ℕ} (hk : 5 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : (m : ℝ) ≤ Real.sqrt k) {φ x : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2)
    (hx : x ∈ Set.Icc φ 1) :
    0 < F_km k m (twoPointProb 0 x (φ / x) ⟨le_rfl, zero_le_one⟩
      ⟨hφ0.le.trans hx.1, hx.2⟩
      ⟨div_nonneg hφ0.le (hφ0.le.trans hx.1),
        (div_le_one (hφ0.trans_le hx.1)).mpr hx.1⟩) := by
  have hx0 : 0 < x := hφ0.trans_le hx.1
  have h1φ : 0 < 1 - φ := by linarith
  have hcomb := tau_ge_convexComb (k := k) (m := m) (by omega) hφ0 hφ1 hx
  have hI : 0 < φ * F_km k m (diracProb φ ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩) :=
    mul_pos hφ0 (F_km_typeI_pos hk hm1 hm2 hφ0 hφ1)
  have hII1 : 0 < F_km k m (twoPointProb 0 1 φ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩) :=
    F_km_typeII_one_pos hk hm1 hm2 hφ0 hφ1
  have ha0 : 0 ≤ (1 - x) / (1 - φ) := div_nonneg (sub_nonneg.mpr hx.2) h1φ.le
  have hb0 : 0 ≤ (x - φ) / (1 - φ) := div_nonneg (sub_nonneg.mpr hx.1) h1φ.le
  have hsum_pos : 0 < ((1 - x) / (1 - φ)) *
      (φ * F_km k m (diracProb φ ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩)) +
    ((x - φ) / (1 - φ)) *
      F_km k m (twoPointProb 0 1 φ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩) := by
    rcases lt_or_eq_of_le hx.2 with hxlt | rfl
    · have ha_pos : 0 < (1 - x) / (1 - φ) := div_pos (sub_pos.mpr hxlt) h1φ
      linarith [mul_pos ha_pos hI, mul_nonneg hb0 hII1.le]
    · have hb_pos : 0 < (1 - φ) / (1 - φ) := div_pos h1φ h1φ
      linarith [mul_nonneg ha0 hI.le, mul_pos hb_pos hII1]
  exact pos_of_mul_pos_right (hsum_pos.trans_le hcomb) hx0.le

end Concavity

end Papers.arxiv_2305_19338
