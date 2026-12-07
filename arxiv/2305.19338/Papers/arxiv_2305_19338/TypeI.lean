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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type I Optimization (`\delta_\phi` Measures)

This module proves positivity of `F_{k,m}(\delta_\phi)` for integers `k \ge 5`,
`1 \le m \le \sqrt{k}`, and `0 < \phi < 1/2` (Section 4 of `arXiv:2305.19338v2`).

## Main declarations

* `Papers.arxiv_2305_19338.F_km_diracProb_zero`: `F_{k,m}(\delta_0) = 0`.
* `Papers.arxiv_2305_19338.F_km_diracProb_eq`: closed-form expansion of `F_{k,m}(\delta_\phi)`.
* `Papers.arxiv_2305_19338.F_km_diracProb_half_pos`: `F_{k,m}(\delta_{1/2}) > 0` for
  `k \ge 5` and `1 \le m \le \sqrt{k}`.
* `Papers.arxiv_2305_19338.F_km_typeI_pos`: `F_{k,m}(\delta_\phi) > 0` for `k \ge 5`,
  `1 \le m \le \sqrt{k}`, and `0 < \phi < 1/2`.

## Source correspondence

* Section 4 (`arXiv:2305.19338v2`, lines 617–688): expansion of `F_{k,m}(\delta_\phi)`,
  positivity at `\phi = 1/2`, concavity on `[0, 1/2]`, and positivity for `0 < \phi < 1/2`.

## Formalization Notes

* In `arXiv:2305.19338v2` (Section 4, lines 662–669), the upper bound on the second derivative
  of `\phi \mapsto F_{k,m}(\delta_\phi)` drops the negative sum
  `-\sum_{j=1}^{k-1} (2/k - 2(2k-j+1)\phi/k^2)^2 / (2\phi/k - (2k-j+1)\phi^2/k^2)` and
  mis-evaluates the Riemann-integral bound; we retain those negative terms and prove concavity
  on `[0, 1/2]` via elementary termwise upper bounds.
-/

public section

namespace Papers.arxiv_2305_19338

section Expansion

private noncomputable def typeIAlpha (k : ℕ) : ℝ :=
  ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) / (k : ℝ) ^ 2

private noncomputable def typeID (k j : ℕ) : ℝ :=
  2 * (k : ℝ) - (j : ℝ) + 1

private noncomputable def typeIVal (k m : ℕ) (φ : ℝ) : ℝ :=
  Real.negMulLog ((1 - φ) ^ 2) +
    Real.negMulLog (2 * φ / k + typeIAlpha k * φ ^ 2) +
    (∑ j ∈ Finset.Ico 1 k,
      Real.negMulLog (2 * φ / k - typeID k j * φ ^ 2 / (k : ℝ) ^ 2)) -
    Real.negMulLog φ - Real.negMulLog (1 - φ) - φ * Real.log k -
    φ * (1 - φ) * Real.log m

private lemma continuous_typeIVal (k m : ℕ) : Continuous (typeIVal k m) := by
  unfold typeIVal
  refine ((((((Continuous.add ?_ ?_).add ?_).sub ?_).sub ?_).sub ?_).sub ?_)
  · fun_prop
  · fun_prop
  · induction Finset.Ico 1 k using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact Continuous.add (by fun_prop) ih
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop

private lemma typeIVal_zero (k m : ℕ) : typeIVal k m 0 = 0 := by
  simp [typeIVal]

/-- At `\phi = 0`, the functional `F_{k,m}` vanishes on the Dirac measure `\delta_0`. -/
theorem F_km_diracProb_zero (k m : ℕ) :
    F_km k m (diracProb 0 ⟨le_rfl, zero_le_one⟩) = 0 := by
  have h := F_km_diracProb k m 0 ⟨le_rfl, zero_le_one⟩
  rw [h, zero_div, g_km_zero_zero, h_km_zero, sub_self]

/-- Closed-form expansion of `F_{k,m}(\delta_\phi)` for `1 \le k` and `\phi \in [0, 1]`. -/
theorem F_km_diracProb_eq {k m : ℕ} (hk : 1 ≤ k) {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    F_km k m (diracProb φ hφ) =
      Real.negMulLog ((1 - φ) ^ 2) +
        Real.negMulLog
          (2 * φ / k + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * φ ^ 2 / (k : ℝ) ^ 2) +
        (∑ j ∈ Finset.Ico 1 k,
          Real.negMulLog (2 * φ / k - (2 * (k : ℝ) - (j : ℝ) + 1) * φ ^ 2 / (k : ℝ) ^ 2)) -
        Real.negMulLog φ - Real.negMulLog (1 - φ) - φ * Real.log k -
        φ * (1 - φ) * Real.log m := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [F_km_diracProb, g_km_apply, h_km_div k m hk φ]
  have h1 : (1 - (k : ℝ) * (φ / k)) * (1 - (k : ℝ) * (φ / k)) = (1 - φ) ^ 2 := by field_simp
  have h2 : φ / k + φ / k + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * (φ / k) * (φ / k) =
      2 * φ / k + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * φ ^ 2 / (k : ℝ) ^ 2 := by
    field_simp; ring
  have h3 : (∑ j ∈ Finset.Ico 1 k,
      Real.negMulLog (φ / k + φ / k - (2 * (k : ℝ) - (j : ℝ) + 1) * (φ / k) * (φ / k))) =
      ∑ j ∈ Finset.Ico 1 k,
        Real.negMulLog (2 * φ / k - (2 * (k : ℝ) - (j : ℝ) + 1) * φ ^ 2 / (k : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ congrArg Real.negMulLog ?_
    field_simp; ring
  rw [h1, h2, h3]
  ring

private lemma F_km_diracProb_eq_typeIVal {k m : ℕ} (hk : 1 ≤ k) {φ : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    F_km k m (diracProb φ hφ) = typeIVal k m φ := by
  rw [F_km_diracProb_eq hk hφ, typeIVal, typeIAlpha]
  simp only [typeID]
  ring_nf

end Expansion

section EndpointHalf

private lemma sum_range_nat_cast (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

private noncomputable def halfIntegrand (t : ℝ) : ℝ :=
  Real.negMulLog (1 / 2 + t / 4)

private noncomputable def halfAntideriv (t : ℝ) : ℝ :=
  -2 * (1 / 2 + t / 4) ^ 2 * Real.log (1 / 2 + t / 4) + (1 / 2 + t / 4) ^ 2

private lemma antitoneOn_halfIntegrand : AntitoneOn halfIntegrand (Set.Icc (0 : ℝ) 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    (f' := fun t ↦ (1 / 4 : ℝ) * (-Real.log (1 / 2 + t / 4) - 1)) ?_ ?_ ?_
  · unfold halfIntegrand; fun_prop
  · intro t ht
    rw [interior_Icc] at ht
    have hpos : 0 < 1 / 2 + t / 4 := by linarith [ht.1]
    have hu : HasDerivAt (fun x : ℝ ↦ 1 / 2 + x / 4) (1 / 4) t := by
      simpa using ((hasDerivAt_id' t).div_const 4).const_add (1 / 2)
    refine (((Real.hasDerivAt_negMulLog hpos.ne').comp t hu).congr_deriv ?_).hasDerivWithinAt
    ring
  · intro t ht
    rw [interior_Icc] at ht
    have hhalf : Real.exp (-1) < 1 / 2 + t / 4 := by linarith [Real.exp_neg_one_lt_half, ht.1]
    have hlog : -1 < Real.log (1 / 2 + t / 4) := by
      rw [← Real.log_exp (-1)]
      exact Real.log_lt_log (Real.exp_pos (-1)) hhalf
    linarith

private lemma halfIntegrand_integral_eq :
    ∫ t in (0 : ℝ)..1, halfIntegrand t = 7 / 4 * Real.log 2 - 9 / 8 * Real.log 3 + 5 / 16 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt halfAntideriv (halfIntegrand t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 / 2 + t / 4 := by linarith [ht.1]
    have hu : HasDerivAt (fun x : ℝ ↦ 1 / 2 + x / 4) (1 / 4) t := by
      simpa using ((hasDerivAt_id' t).div_const 4).const_add (1 / 2)
    have hsq : HasDerivAt (fun x : ℝ ↦ (1 / 2 + x / 4) ^ 2) (2 * (1 / 2 + t / 4) * (1 / 4)) t :=
      by simpa using hu.fun_pow 2
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 / 2 + x / 4)) ((1 / 4) / (1 / 2 + t / 4)) t :=
      hu.log hpos.ne'
    have hprod := (hsq.const_mul (-2)).mul hlog |>.add hsq
    refine hprod.congr_deriv ?_
    simp only [halfIntegrand, Real.negMulLog]
    field_simp
    ring
  have hint : IntervalIntegrable halfIntegrand MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by unfold halfIntegrand; fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [halfAntideriv]
  have h34 : Real.log (1 / 2 + 1 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [show (1 / 2 + 1 / 4 : ℝ) = 3 / (2 ^ 2 : ℝ) by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h12 : Real.log (1 / 2 + 0 / 4 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 + 0 / 4 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [h34, h12]
  ring

private lemma riemann_sum_halfIntegrand {k : ℕ} (hk : 1 ≤ k) :
    7 / 4 * Real.log 2 - 9 / 8 * Real.log 3 + 5 / 16 ≤
      (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, halfIntegrand ((j : ℝ) / k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hanti : AntitoneOn (fun x : ℝ ↦ halfIntegrand (x / k)) (Set.Icc (0 : ℝ) (0 + (k : ℝ))) := by
    intro x hx y hy hxy
    simp only [zero_add] at hx hy
    exact antitoneOn_halfIntegrand
      ⟨div_nonneg hx.1 hk_pos.le, (div_le_one hk_pos).mpr hx.2⟩
      ⟨div_nonneg hy.1 hk_pos.le, (div_le_one hk_pos).mpr hy.2⟩
      (div_le_div_of_nonneg_right hxy hk_pos.le)
  have hsum := hanti.integral_le_sum
  simp only [zero_add] at hsum
  have hint :
      ∫ x in (0 : ℝ)..(k : ℝ), halfIntegrand (x / k) =
        (k : ℝ) * ∫ t in (0 : ℝ)..1, halfIntegrand t := by
    rw [intervalIntegral.integral_comp_div halfIntegrand hk_pos.ne', smul_eq_mul,
      zero_div, div_self hk_pos.ne']
  rw [hint, halfIntegrand_integral_eq] at hsum
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hk_pos]
  linarith

private noncomputable def halfLower (x : ℝ) : ℝ :=
  -((x ^ 2 + 7 * x - 2) / (8 * x ^ 2)) * Real.log ((x ^ 2 + 7 * x - 2) / (8 * x)) +
    1 / 8 * Real.log x +
    ((3 * x - 1) / (4 * x ^ 2)) * Real.log ((3 * x - 1) / (4 * x)) +
    (5 / 4 * Real.log 2 - 9 / 8 * Real.log 3 + 5 / 16)

private lemma typeIVal_half_eq {k m : ℕ} (hk : 2 ≤ k) :
    typeIVal k m (1 / 2) =
      -((k : ℝ) ^ 2 + 7 * k - 2) / (8 * k ^ 2) *
          Real.log (((k : ℝ) ^ 2 + 7 * k - 2) / (8 * k ^ 2)) -
        1 / 2 * Real.log (2 * k) +
        (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, halfIntegrand ((j : ℝ) / k) +
        ((k : ℝ) - 1) * (5 * k - 2) / (8 * k ^ 2) * Real.log k -
        (1 / (k : ℝ)) * halfIntegrand (((k : ℝ) - 1) / k) -
        1 / 4 * Real.log m := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [typeIVal]
  have harg1 :
      2 * (1 / 2 : ℝ) / k + typeIAlpha k * (1 / 2) ^ 2 =
        ((k : ℝ) ^ 2 + 7 * k - 2) / (8 * k ^ 2) := by
    rw [typeIAlpha]; field_simp; ring
  have hlogs :
      Real.negMulLog ((1 - 1 / 2 : ℝ) ^ 2) - Real.negMulLog (1 / 2) -
          Real.negMulLog (1 - 1 / 2) - 1 / 2 * Real.log k =
        -(1 / 2) * Real.log (2 * k) := by
    have h12 : (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    have h12' : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h12, h12', Real.negMulLog, Real.negMulLog, Real.log_pow, Real.log_inv,
      Real.log_mul two_ne_zero hk_ne]
    ring
  have hsum :
      (∑ j ∈ Finset.Ico 1 k,
          Real.negMulLog (2 * (1 / 2 : ℝ) / k - typeID k j * (1 / 2) ^ 2 / (k : ℝ) ^ 2)) =
        (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, halfIntegrand ((j : ℝ) / k) +
          ((k : ℝ) - 1) * (5 * k - 2) / (8 * k ^ 2) * Real.log k -
          (1 / (k : ℝ)) * halfIntegrand (((k : ℝ) - 1) / k) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hterm :
        ∀ i ∈ Finset.range (k - 1),
          Real.negMulLog
              (2 * (1 / 2 : ℝ) / k - typeID k (1 + i) * (1 / 2) ^ 2 / (k : ℝ) ^ 2) =
            (1 / 2 + (i : ℝ) / (4 * k)) * (1 / (k : ℝ)) * Real.log k +
              (1 / (k : ℝ)) * halfIntegrand ((i : ℝ) / k) := by
      intro i _
      have heq :
          2 * (1 / 2 : ℝ) / k - typeID k (1 + i) * (1 / 2) ^ 2 / (k : ℝ) ^ 2 =
            (1 / (k : ℝ)) * (1 / 2 + (i : ℝ) / (4 * k)) := by
        rw [typeID, Nat.cast_add, Nat.cast_one]; field_simp; ring
      rw [heq, Real.negMulLog_mul]
      have hinv : Real.negMulLog (1 / (k : ℝ)) = (1 / (k : ℝ)) * Real.log k := by
        rw [one_div, Real.negMulLog, Real.log_inv]; ring
      rw [hinv]
      simp only [halfIntegrand, show (i : ℝ) / k / 4 = (i : ℝ) / (4 * k) by ring]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hlogk :
        (∑ i ∈ Finset.range (k - 1), (1 / 2 + (i : ℝ) / (4 * k)) * (1 / (k : ℝ)) * Real.log k) =
          ((k : ℝ) - 1) * (5 * k - 2) / (8 * k ^ 2) * Real.log k := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.sum_div, sum_range_nat_cast,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      field_simp; ring
    have hsplit :
        ∑ j ∈ Finset.range k, halfIntegrand ((j : ℝ) / k) =
          (∑ j ∈ Finset.range (k - 1), halfIntegrand ((j : ℝ) / k)) +
            halfIntegrand (((k - 1 : ℕ) : ℝ) / k) := by
      rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hpsi :
        (∑ i ∈ Finset.range (k - 1), (1 / (k : ℝ)) * halfIntegrand ((i : ℝ) / k)) =
          (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, halfIntegrand ((j : ℝ) / k) -
            (1 / (k : ℝ)) * halfIntegrand (((k : ℝ) - 1) / k) := by
      rw [← Finset.mul_sum, hsplit, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      ring
    rw [hlogk, hpsi]; ring
  have h1 :
      Real.negMulLog (2 * (1 / 2 : ℝ) / k + typeIAlpha k * (1 / 2) ^ 2) =
        -((k : ℝ) ^ 2 + 7 * k - 2) / (8 * k ^ 2) *
          Real.log (((k : ℝ) ^ 2 + 7 * k - 2) / (8 * k ^ 2)) := by
    rw [harg1, Real.negMulLog]; ring
  have hm_term : (1 / 2 : ℝ) * (1 - 1 / 2) * Real.log m = 1 / 4 * Real.log m := by ring
  linarith [h1, hlogs, hsum, hm_term]

private lemma typeIVal_half_ge_halfLower {k m : ℕ} (hk : 2 ≤ k) :
    halfLower k + 1 / 8 * Real.log k - 1 / 4 * Real.log m ≤ typeIVal k m (1 / 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hnum_pos : (0 : ℝ) < (k : ℝ) ^ 2 + 7 * k - 2 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hlog1 :
      Real.log (((k : ℝ) ^ 2 + 7 * k - 2) / (8 * k ^ 2)) =
        Real.log (((k : ℝ) ^ 2 + 7 * k - 2) / (8 * k)) - Real.log k := by
    rw [Real.log_div hnum_pos.ne' (by positivity), Real.log_div hnum_pos.ne' (by positivity),
      Real.log_mul (by norm_num) (pow_ne_zero 2 hk_ne),
      Real.log_mul (by norm_num) hk_ne, Real.log_pow]
    norm_num; ring
  have hlog2 : Real.log (2 * (k : ℝ)) = Real.log 2 + Real.log k :=
    Real.log_mul two_ne_zero hk_ne
  have hpsi_last :
      halfIntegrand (((k : ℝ) - 1) / k) =
        -((3 * (k : ℝ) - 1) / (4 * k)) * Real.log ((3 * (k : ℝ) - 1) / (4 * k)) := by
    rw [halfIntegrand, Real.negMulLog]
    congr 2
    · field_simp; ring
    · field_simp; ring
  have hriem := riemann_sum_halfIntegrand (by omega : 1 ≤ k)
  rw [typeIVal_half_eq hk, hlog1, hlog2, hpsi_last]
  have hid :
      halfLower k + 1 / 8 * Real.log k - 1 / 4 * Real.log m =
        -((k : ℝ) ^ 2 + 7 * k - 2) / (8 * k ^ 2) *
            (Real.log (((k : ℝ) ^ 2 + 7 * k - 2) / (8 * k)) - Real.log k) -
          1 / 2 * (Real.log 2 + Real.log k) +
          (7 / 4 * Real.log 2 - 9 / 8 * Real.log 3 + 5 / 16) +
          ((k : ℝ) - 1) * (5 * k - 2) / (8 * k ^ 2) * Real.log k -
          (1 / (k : ℝ)) *
            (-((3 * (k : ℝ) - 1) / (4 * k)) * Real.log ((3 * (k : ℝ) - 1) / (4 * k))) -
          1 / 4 * Real.log m := by
    rw [halfLower]; field_simp; ring
  linarith

private lemma halfLower_five_pos {m : ℕ} (hm1 : 1 ≤ m) (hm2 : (m : ℝ) ≤ Real.sqrt 5) :
    0 < halfLower 5 + 1 / 8 * Real.log 5 - 1 / 4 * Real.log m := by
  have hm_sq : m ^ 2 ≤ 5 := by
    have hsq : ((m : ℝ)) ^ 2 ≤ 5 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm2 2
      rwa [Real.sq_sqrt (by norm_num)] at this
    exact_mod_cast hsq
  have hm_le2 : m ≤ 2 := by nlinarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hlogm : Real.log m ≤ Real.log 2 :=
    Real.log_le_log hm_pos (by exact_mod_cast hm_le2)
  have h29 : Real.log ((5 ^ 2 + 7 * 5 - 2 : ℝ) / (8 * 5)) ≤
      Real.log 3 - Real.log 2 - 1 / 30 := by
    have hdiv : ((5 ^ 2 + 7 * 5 - 2 : ℝ) / (8 * 5)) = (3 / 2) * (29 / 30) := by norm_num
    have hlog29 : Real.log (29 / 30 : ℝ) ≤ -1 / 30 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 29 / 30 by norm_num)]
    rw [hdiv, Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    linarith
  have h7 : Real.log 3 - 2 * Real.log 2 - 1 / 14 ≤
      Real.log ((3 * 5 - 1 : ℝ) / (4 * 5)) := by
    have hdiv : ((3 * 5 - 1 : ℝ) / (4 * 5)) = (3 / 4) * (15 / 14 : ℝ)⁻¹ := by norm_num
    have hlog15 : Real.log (15 / 14 : ℝ) ≤ 1 / 14 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 15 / 14 by norm_num)]
    have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
    rw [hdiv, Real.log_mul (by norm_num) (by norm_num), Real.log_inv, hlog34]
    linarith
  have hval :
      halfLower 5 + 1 / 8 * Real.log 5 - 1 / 4 * Real.log m ≥
        -(29 / 100 : ℝ) * (Real.log 3 - Real.log 2 - 1 / 30) +
          1 / 4 * Real.log 5 +
          (7 / 50 : ℝ) * (Real.log 3 - 2 * Real.log 2 - 1 / 14) +
          (5 / 4 * Real.log 2 - 9 / 8 * Real.log 3 + 5 / 16) -
          1 / 4 * Real.log 2 := by
    rw [halfLower]
    norm_num at h29 h7 ⊢
    nlinarith [h29, h7, hlogm]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9,
    Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma halfLower_ge_six {k : ℕ} (hk : 6 ≤ k) : halfLower 6 ≤ halfLower k := by
  by_cases hk6 : k = 6
  · subst hk6; norm_num
  have h6k : (6 : ℝ) < k := by exact_mod_cast (by omega : 6 < k)
  let derivL : ℝ → ℝ := fun x ↦
    ((7 * x - 4) * Real.log ((x ^ 2 + 7 * x - 2) / (8 * x)) +
      (4 - 6 * x) * Real.log (3 / 4 - 1 / (4 * x))) / (8 * x ^ 3)
  have hderiv : ∀ x ∈ Set.Icc (6 : ℝ) k, HasDerivAt halfLower (derivL x) x := by
    intro x hx
    have hx_pos : (0 : ℝ) < x := by linarith [hx.1]
    have hp1 : 0 < x ^ 2 + 7 * x - 2 := by nlinarith [hx.1]
    have hp2 : 0 < 3 * x - 1 := by linarith [hx.1]
    have hd1 :
        HasDerivAt (fun t : ℝ ↦ -((t ^ 2 + 7 * t - 2) / (8 * t ^ 2)))
          ((7 * x - 4) / (8 * x ^ 3)) x := by
      have hnum := ((hasDerivAt_pow 2 x).add ((hasDerivAt_id' x).const_mul 7)).sub_const 2
      have hden := (hasDerivAt_pow 2 x).const_mul 8
      refine ((hnum.div hden (by positivity)).neg).congr_deriv ?_
      simp only [Pi.add_apply]
      field_simp; ring
    have hu1 :
        HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 7 * t - 2) / (8 * t))
          ((x ^ 2 + 2) / (8 * x ^ 2)) x := by
      have hnum := ((hasDerivAt_pow 2 x).add ((hasDerivAt_id' x).const_mul 7)).sub_const 2
      have hden := (hasDerivAt_id' x).const_mul 8
      refine (hnum.div hden (by positivity)).congr_deriv ?_
      simp only [Pi.add_apply]
      field_simp; ring
    have hlog1 :
        HasDerivAt (fun t : ℝ ↦ Real.log ((t ^ 2 + 7 * t - 2) / (8 * t)))
          ((x ^ 2 + 2) / (x * (x ^ 2 + 7 * x - 2))) x := by
      refine (hu1.log (div_pos hp1 (by positivity)).ne').congr_deriv ?_
      field_simp
    have hterm1 :
        HasDerivAt (fun t ↦ -((t ^ 2 + 7 * t - 2) / (8 * t ^ 2)) *
            Real.log ((t ^ 2 + 7 * t - 2) / (8 * t)))
          ((7 * x - 4) / (8 * x ^ 3) * Real.log ((x ^ 2 + 7 * x - 2) / (8 * x)) -
            (x ^ 2 + 2) / (8 * x ^ 3)) x := by
      refine (hd1.mul hlog1).congr_deriv ?_
      have hcan :
          -((x ^ 2 + 7 * x - 2) / (8 * x ^ 2)) * ((x ^ 2 + 2) / (x * (x ^ 2 + 7 * x - 2))) =
            -(x ^ 2 + 2) / (8 * x ^ 3) := by
        rw [neg_mul, div_mul_div_comm,
          show 8 * x ^ 2 * (x * (x ^ 2 + 7 * x - 2)) =
            (x ^ 2 + 7 * x - 2) * (8 * x ^ 3) by ring,
          mul_div_mul_left _ _ hp1.ne']
        ring
      rw [hcan]; ring
    have hterm2 := (Real.hasDerivAt_log hx_pos.ne').const_mul (1 / 8 : ℝ)
    have hd3 :
        HasDerivAt (fun t : ℝ ↦ (3 * t - 1) / (4 * t ^ 2))
          ((4 - 6 * x) / (8 * x ^ 3)) x := by
      have hnum := ((hasDerivAt_id' x).const_mul 3).sub_const 1
      have hden := (hasDerivAt_pow 2 x).const_mul 4
      refine (hnum.div hden (by positivity)).congr_deriv ?_
      field_simp; ring
    have hu3 :
        HasDerivAt (fun t : ℝ ↦ (3 * t - 1) / (4 * t)) (1 / (4 * x ^ 2)) x := by
      have hnum := ((hasDerivAt_id' x).const_mul 3).sub_const 1
      have hden := (hasDerivAt_id' x).const_mul 4
      refine (hnum.div hden (by positivity)).congr_deriv ?_
      field_simp; ring
    have hlog3 :
        HasDerivAt (fun t : ℝ ↦ Real.log ((3 * t - 1) / (4 * t)))
          (1 / (x * (3 * x - 1))) x := by
      refine (hu3.log (div_pos hp2 (by positivity)).ne').congr_deriv ?_
      field_simp
    have hterm3 :
        HasDerivAt (fun t ↦ (3 * t - 1) / (4 * t ^ 2) * Real.log ((3 * t - 1) / (4 * t)))
          ((4 - 6 * x) / (8 * x ^ 3) * Real.log ((3 * x - 1) / (4 * x)) + 1 / (4 * x ^ 3)) x := by
      refine (hd3.mul hlog3).congr_deriv ?_
      have hcan : (3 * x - 1) / (4 * x ^ 2) * (1 / (x * (3 * x - 1))) = 1 / (4 * x ^ 3) := by
        rw [div_mul_div_comm,
          show 4 * x ^ 2 * (x * (3 * x - 1)) = (3 * x - 1) * (4 * x ^ 3) by ring,
          mul_div_mul_left _ _ hp2.ne']
      rw [hcan]
    have htot := ((hterm1.add hterm2).add hterm3).add_const
      (5 / 4 * Real.log 2 - 9 / 8 * Real.log 3 + 5 / 16)
    refine htot.congr_deriv ?_
    simp only [derivL, show 3 / 4 - 1 / (4 * x) = (3 * x - 1) / (4 * x) by field_simp]
    field_simp; ring
  have hcont : ContinuousOn halfLower (Set.Icc 6 k) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hmv⟩ :=
    exists_hasDerivAt_eq_slope halfLower derivL h6k hcont
      (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
  have hc_pos : (0 : ℝ) < c := by linarith [hc.1]
  have hc1 : 1 < (c ^ 2 + 7 * c - 2) / (8 * c) := by
    rw [one_lt_div (by positivity)]; nlinarith [hc.1]
  have hc2_pos : 0 < 3 / 4 - 1 / (4 * c) := by
    have : 1 / (4 * c) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [hc.1]
    linarith
  have hc2_lt : 3 / 4 - 1 / (4 * c) < 1 := by
    have : 0 < 1 / (4 * c) := by positivity
    linarith
  have hderiv_pos : 0 ≤ derivL c := by
    refine div_nonneg ?_ (by positivity)
    have hlogc1 : 0 < Real.log ((c ^ 2 + 7 * c - 2) / (8 * c)) := Real.log_pos hc1
    have hlogc2 : Real.log (3 / 4 - 1 / (4 * c)) < 0 := Real.log_neg hc2_pos hc2_lt
    nlinarith [mul_nonneg (by linarith [hc.1] : 0 ≤ 7 * c - 4) hlogc1.le,
      mul_nonneg_of_nonpos_of_nonpos (by linarith [hc.1] : 4 - 6 * c ≤ 0) hlogc2.le]
  rw [hmv, le_div_iff₀ (sub_pos.mpr h6k)] at hderiv_pos
  linarith

private lemma halfLower_six_pos : 0 < halfLower 6 := by
  have h19 : Real.log ((6 ^ 2 + 7 * 6 - 2 : ℝ) / (8 * 6)) ≤
      Real.log 3 - Real.log 2 + 1 / 18 := by
    have hdiv : ((6 ^ 2 + 7 * 6 - 2 : ℝ) / (8 * 6)) = (3 / 2) * (19 / 18) := by norm_num
    have hlog19 : Real.log (19 / 18 : ℝ) ≤ 1 / 18 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 19 / 18 by norm_num)]
    rw [hdiv, Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    linarith
  have h17 : Real.log 3 - 2 * Real.log 2 - 1 / 17 ≤
      Real.log ((3 * 6 - 1 : ℝ) / (4 * 6)) := by
    have hdiv : ((3 * 6 - 1 : ℝ) / (4 * 6)) = (3 / 4) * (18 / 17 : ℝ)⁻¹ := by norm_num
    have hlog18 : Real.log (18 / 17 : ℝ) ≤ 1 / 17 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 18 / 17 by norm_num)]
    have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
    rw [hdiv, Real.log_mul (by norm_num) (by norm_num), Real.log_inv, hlog34]
    linarith
  have hlog6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hval :
      halfLower 6 ≥
        -(19 / 72 : ℝ) * (Real.log 3 - Real.log 2 + 1 / 18) +
          1 / 8 * (Real.log 2 + Real.log 3) +
          (17 / 144 : ℝ) * (Real.log 3 - 2 * Real.log 2 - 1 / 17) +
          (5 / 4 * Real.log 2 - 9 / 8 * Real.log 3 + 5 / 16) := by
    rw [halfLower, hlog6]
    norm_num at h19 h17 ⊢
    nlinarith [h19, h17]
  linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9]

/-- Positivity at the endpoint `\phi = 1/2`: `F_{k,m}(\delta_{1/2}) > 0` for `k \ge 5` and
`1 \le m \le \sqrt{k}`. -/
theorem F_km_diracProb_half_pos {k m : ℕ} (hk : 5 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : (m : ℝ) ≤ Real.sqrt k) :
    0 < F_km k m (diracProb (1 / 2) ⟨by norm_num, by norm_num⟩) := by
  have heq := F_km_diracProb_eq_typeIVal (k := k) (m := m) (by omega)
    (φ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hlow := typeIVal_half_ge_halfLower (m := m) (by omega : 2 ≤ k)
  rcases eq_or_lt_of_le hk with rfl | hk6
  · linarith [halfLower_five_pos hm1 hm2]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hlogm : Real.log m ≤ Real.log k / 2 := by
      calc Real.log m ≤ Real.log (Real.sqrt k) := Real.log_le_log hm_pos hm2
        _ = Real.log k / 2 := Real.log_sqrt (Nat.cast_nonneg k)
    linarith [halfLower_six_pos, halfLower_ge_six (by omega : 6 ≤ k)]

end EndpointHalf

section Concavity

private noncomputable def typeIA (k : ℕ) (φ : ℝ) : ℝ :=
  2 * φ / k + typeIAlpha k * φ ^ 2

private noncomputable def typeIA' (k : ℕ) (φ : ℝ) : ℝ :=
  2 / k + 2 * typeIAlpha k * φ

private noncomputable def typeIB (k j : ℕ) (φ : ℝ) : ℝ :=
  2 * φ / k - typeID k j * φ ^ 2 / (k : ℝ) ^ 2

private noncomputable def typeIB' (k j : ℕ) (φ : ℝ) : ℝ :=
  2 / k - 2 * typeID k j * φ / (k : ℝ) ^ 2

private lemma hasDerivAt_negMulLog_comp {u : ℝ → ℝ} {u' φ : ℝ}
    (hu : HasDerivAt u u' φ) (hne : u φ ≠ 0) :
    HasDerivAt (fun t ↦ Real.negMulLog (u t)) ((-Real.log (u φ) - 1) * u') φ :=
  (Real.hasDerivAt_negMulLog hne).comp φ hu

private lemma hasDerivAt_negMulLog_deriv_comp {u u' : ℝ → ℝ} {u'' φ : ℝ}
    (hu : HasDerivAt u (u' φ) φ) (hu' : HasDerivAt u' u'' φ) (hne : u φ ≠ 0) :
    HasDerivAt (fun t ↦ (-Real.log (u t) - 1) * u' t)
      (-(u' φ) ^ 2 / u φ + (-Real.log (u φ) - 1) * u'') φ := by
  have hlog : HasDerivAt (fun t ↦ -Real.log (u t) - 1) (-(u' φ / u φ)) φ := by
    simpa using ((hu.log hne).neg).sub_const 1
  refine (hlog.mul hu').congr_deriv ?_
  ring

private noncomputable def typeIValDeriv (k m : ℕ) (φ : ℝ) : ℝ :=
  (-Real.log ((1 - φ) ^ 2) - 1) * (-2 * (1 - φ)) +
    (-Real.log (typeIA k φ) - 1) * typeIA' k φ +
    (∑ j ∈ Finset.Ico 1 k, (-Real.log (typeIB k j φ) - 1) * typeIB' k j φ) -
    (-Real.log φ - 1) - (-Real.log (1 - φ) - 1) * (-1) - Real.log k -
    (1 - 2 * φ) * Real.log m

private noncomputable def typeIValDeriv2 (k m : ℕ) (φ : ℝ) : ℝ :=
  (-(-2 * (1 - φ)) ^ 2 / (1 - φ) ^ 2 + (-Real.log ((1 - φ) ^ 2) - 1) * 2) +
    (-(typeIA' k φ) ^ 2 / typeIA k φ + (-Real.log (typeIA k φ) - 1) * (2 * typeIAlpha k)) +
    (∑ j ∈ Finset.Ico 1 k,
      (-(typeIB' k j φ) ^ 2 / typeIB k j φ +
        (-Real.log (typeIB k j φ) - 1) * (-2 * typeID k j / (k : ℝ) ^ 2))) +
    1 / φ + 1 / (1 - φ) + 2 * Real.log m

private lemma typeIA_pos {k : ℕ} (hk : 5 ≤ k) {φ : ℝ} (hφ0 : 0 < φ) : 0 < typeIA k φ := by
  have hk_real : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hα : 0 < typeIAlpha k := by
    rw [typeIAlpha]
    have hnum : 0 < (k : ℝ) * ((k : ℝ) - 1) / 2 - 1 := by nlinarith
    positivity
  rw [typeIA]; positivity

private lemma typeIB_pos {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) : 0 < typeIB k j φ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hd_le : typeID k j ≤ 2 * (k : ℝ) := by
    rw [typeID]
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    linarith
  have hsub : 1 < 2 - typeID k j * φ / k := by
    have : typeID k j * φ / k ≤ (2 * (k : ℝ)) * φ / k := by gcongr
    have h2k : (2 * (k : ℝ)) * φ / k = 2 * φ := by field_simp
    linarith
  have hfact : typeIB k j φ = (φ / k) * (2 - typeID k j * φ / k) := by
    rw [typeIB]; field_simp
  rw [hfact]; positivity

private lemma hasDerivAt_typeIA (k : ℕ) (φ : ℝ) : HasDerivAt (typeIA k) (typeIA' k φ) φ := by
  unfold typeIA typeIA'
  have h1 := ((hasDerivAt_id' φ).const_mul 2).div_const (k : ℝ)
  have h2 := (hasDerivAt_pow 2 φ).const_mul (typeIAlpha k)
  refine (h1.add h2).congr_deriv ?_; ring

private lemma hasDerivAt_typeIA' (k : ℕ) (φ : ℝ) : HasDerivAt (typeIA' k) (2 * typeIAlpha k) φ := by
  unfold typeIA'
  refine (((hasDerivAt_id' φ).const_mul (2 * typeIAlpha k)).const_add (2 / (k : ℝ))).congr_deriv ?_
  ring

private lemma hasDerivAt_typeIB (k j : ℕ) (φ : ℝ) :
    HasDerivAt (typeIB k j) (typeIB' k j φ) φ := by
  unfold typeIB typeIB'
  have h1 := ((hasDerivAt_id' φ).const_mul 2).div_const (k : ℝ)
  have h2 := ((hasDerivAt_pow 2 φ).const_mul (typeID k j)).div_const ((k : ℝ) ^ 2)
  refine (h1.sub h2).congr_deriv ?_; ring

private lemma hasDerivAt_typeIB' (k j : ℕ) (φ : ℝ) :
    HasDerivAt (typeIB' k j) (-2 * typeID k j / (k : ℝ) ^ 2) φ := by
  unfold typeIB'
  have h := (((hasDerivAt_id' φ).const_mul (2 * typeID k j)).div_const ((k : ℝ) ^ 2)).const_sub
    (2 / (k : ℝ))
  refine h.congr_deriv ?_; ring

private lemma hasDerivAt_typeIVal {k m : ℕ} (hk : 5 ≤ k) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) :
    HasDerivAt (typeIVal k m) (typeIValDeriv k m φ) φ := by
  have h1φ : 0 < 1 - φ := by linarith
  have hu1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - φ)) φ := by
    have h := (hasDerivAt_pow 2 (1 - φ)).comp φ ((hasDerivAt_id' φ).const_sub 1)
    refine h.congr_deriv ?_; ring
  have hd1 := hasDerivAt_negMulLog_comp hu1 (pow_ne_zero 2 h1φ.ne')
  have hd2 := hasDerivAt_negMulLog_comp (hasDerivAt_typeIA k φ) (typeIA_pos hk hφ0).ne'
  have hd3 :
      HasDerivAt
        (fun t ↦ ∑ j ∈ Finset.Ico 1 k, Real.negMulLog (typeIB k j t))
        (∑ j ∈ Finset.Ico 1 k, (-Real.log (typeIB k j φ) - 1) * typeIB' k j φ) φ := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    exact hasDerivAt_negMulLog_comp (hasDerivAt_typeIB k j φ)
      (typeIB_pos hj.1 hj.2 hφ0 hφ1).ne'
  have hd4 := Real.hasDerivAt_negMulLog hφ0.ne'
  have hd5 := hasDerivAt_negMulLog_comp ((hasDerivAt_id' φ).const_sub 1) h1φ.ne'
  have hd6 : HasDerivAt (fun t : ℝ ↦ t * Real.log k) (Real.log k) φ := by
    simpa using (hasDerivAt_id' φ).mul_const (Real.log k)
  have hd7 : HasDerivAt (fun t : ℝ ↦ t * (1 - t) * Real.log m) ((1 - 2 * φ) * Real.log m) φ := by
    have hp := (hasDerivAt_id' φ).mul ((hasDerivAt_id' φ).const_sub 1)
    refine (hp.mul_const (Real.log m)).congr_deriv ?_; ring
  have htot := (((((hd1.add hd2).add hd3).sub hd4).sub hd5).sub hd6).sub hd7
  have hfun :
      (fun t ↦
        Real.negMulLog ((1 - t) ^ 2) + Real.negMulLog (typeIA k t) +
          (∑ j ∈ Finset.Ico 1 k, Real.negMulLog (typeIB k j t)) -
          Real.negMulLog t - Real.negMulLog (1 - t) - t * Real.log k -
          t * (1 - t) * Real.log m) = typeIVal k m := by
    ext t; simp [typeIVal, typeIA, typeIB]
  exact hfun ▸ htot.congr_deriv (by simp [typeIValDeriv])

private lemma hasDerivAt_typeIValDeriv {k m : ℕ} (hk : 5 ≤ k) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) :
    HasDerivAt (typeIValDeriv k m) (typeIValDeriv2 k m φ) φ := by
  have h1φ : 0 < 1 - φ := by linarith
  have hu1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - φ)) φ := by
    have h := (hasDerivAt_pow 2 (1 - φ)).comp φ ((hasDerivAt_id' φ).const_sub 1)
    refine h.congr_deriv ?_; ring
  have hu1' : HasDerivAt (fun t : ℝ ↦ -2 * (1 - t)) 2 φ := by
    refine (((hasDerivAt_id' φ).const_sub 1).const_mul (-2 : ℝ)).congr_deriv ?_; ring
  have hd1 := hasDerivAt_negMulLog_deriv_comp (u := fun t : ℝ ↦ (1 - t) ^ 2)
    (u' := fun t : ℝ ↦ -2 * (1 - t)) hu1 hu1' (pow_ne_zero 2 h1φ.ne')
  have hd2 := hasDerivAt_negMulLog_deriv_comp (u := typeIA k) (u' := typeIA' k)
    (hasDerivAt_typeIA k φ) (hasDerivAt_typeIA' k φ) (typeIA_pos hk hφ0).ne'
  have hd3 :
      HasDerivAt
        (fun t ↦ ∑ j ∈ Finset.Ico 1 k, (-Real.log (typeIB k j t) - 1) * typeIB' k j t)
        (∑ j ∈ Finset.Ico 1 k,
          (-(typeIB' k j φ) ^ 2 / typeIB k j φ +
            (-Real.log (typeIB k j φ) - 1) * (-2 * typeID k j / (k : ℝ) ^ 2))) φ := by
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    exact hasDerivAt_negMulLog_deriv_comp (u := typeIB k j) (u' := typeIB' k j)
      (hasDerivAt_typeIB k j φ) (hasDerivAt_typeIB' k j φ)
      (typeIB_pos hj.1 hj.2 hφ0 hφ1).ne'
  have hd4 : HasDerivAt (fun t : ℝ ↦ -Real.log t - 1) (-(1 / φ)) φ := by
    simpa [one_div] using ((Real.hasDerivAt_log hφ0.ne').neg).sub_const 1
  have hd5 : HasDerivAt (fun t : ℝ ↦ (-Real.log (1 - t) - 1) * (-1 : ℝ)) (-(1 / (1 - φ))) φ := by
    have h := (((((hasDerivAt_id' φ).const_sub 1).log h1φ.ne').neg).sub_const 1).mul_const
      (-1 : ℝ)
    refine h.congr_deriv ?_; field_simp
  have hd7 : HasDerivAt (fun t : ℝ ↦ (1 - 2 * t) * Real.log m) (-2 * Real.log m) φ := by
    refine ((((hasDerivAt_id' φ).const_mul 2).const_sub 1).mul_const (Real.log m)).congr_deriv ?_
    ring
  have htot := (((((hd1.add hd2).add hd3).sub hd4).sub hd5).sub_const (Real.log k)).sub hd7
  have hfun :
      (fun t ↦
        (-Real.log ((1 - t) ^ 2) - 1) * (-2 * (1 - t)) +
          (-Real.log (typeIA k t) - 1) * typeIA' k t +
          (∑ j ∈ Finset.Ico 1 k, (-Real.log (typeIB k j t) - 1) * typeIB' k j t) -
          (-Real.log t - 1) - (-Real.log (1 - t) - 1) * (-1) - Real.log k -
          (1 - 2 * t) * Real.log m) = typeIValDeriv k m := by
    ext t; rfl
  exact hfun ▸ htot.congr_deriv (by simp only [typeIValDeriv2]; ring)

private lemma sum_Ico_typeID (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Ico 1 k, 2 * typeID k j / (k : ℝ) ^ 2 =
      (3 * (k : ℝ) ^ 2 - k - 2) / (k : ℝ) ^ 2 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_div, ← Finset.mul_sum]
  have hsum :
      (∑ i ∈ Finset.range (k - 1), typeID k (1 + i)) =
        (3 * (k : ℝ) ^ 2 - k - 2) / 2 := by
    have h1 : ∀ i ∈ Finset.range (k - 1), typeID k (1 + i) = 2 * (k : ℝ) - (i : ℝ) := by
      intro i _; rw [typeID, Nat.cast_add, Nat.cast_one]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sum_range_nat_cast, Nat.cast_sub hk, Nat.cast_one]
    ring
  rw [hsum]; field_simp

private noncomputable def typeIDeriv2Upper (k : ℕ) (φ : ℝ) : ℝ :=
  1 / (1 - φ) - 4 * Real.log (1 - φ) - 4 - 3 * typeIAlpha k - Real.log k +
    2 * Real.log (2 * φ) - 1 / φ + 8 * (((k : ℝ) - 1) / k) * (1 - φ)

private lemma typeIValDeriv2_le {k m : ℕ} (hk : 5 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : (m : ℝ) ≤ Real.sqrt k) {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) :
    typeIValDeriv2 k m φ ≤ typeIDeriv2Upper k φ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have h1φ : 0 < 1 - φ := by linarith
  have hα_pos : 0 < typeIAlpha k := by
    rw [typeIAlpha]
    have : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have : 0 < (k : ℝ) * ((k : ℝ) - 1) / 2 - 1 := by nlinarith
    positivity
  have hfirst :
      -(-2 * (1 - φ)) ^ 2 / (1 - φ) ^ 2 + (-Real.log ((1 - φ) ^ 2) - 1) * 2 =
        -4 * Real.log (1 - φ) - 6 := by
    have hlog : Real.log ((1 - φ) ^ 2) = 2 * Real.log (1 - φ) := by rw [Real.log_pow]; ring
    have hsq : -(-2 * (1 - φ)) ^ 2 / (1 - φ) ^ 2 = -4 := by field_simp [h1φ.ne']; ring
    rw [hsq, hlog]
    ring
  have hlogm : 2 * Real.log m ≤ Real.log k := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hm1) hm2
    rw [Real.log_sqrt hk_pos.le] at h
    linarith
  have hlogA :
      (-Real.log (typeIA k φ) - 1) * (2 * typeIAlpha k) ≤
        (-Real.log (2 * φ / k) - 1) * (2 * typeIAlpha k) := by
    have hle : 2 * φ / k ≤ typeIA k φ := by
      rw [typeIA]; linarith [mul_nonneg hα_pos.le (sq_nonneg φ)]
    have hlog := Real.log_le_log (by positivity) hle
    nlinarith
  have hquadA :
      -(typeIA' k φ) ^ 2 / typeIA k φ ≤ -2 / (k * φ) - 3 * typeIAlpha k := by
    have hA_pos : 0 < typeIA k φ := typeIA_pos hk hφ0
    have hprod :
        (2 / (k * φ) + 3 * typeIAlpha k) * typeIA k φ ≤ (typeIA' k φ) ^ 2 := by
      have hid :
          (typeIA' k φ) ^ 2 - (2 / (k * φ) + 3 * typeIAlpha k) * typeIA k φ =
            (typeIAlpha k * φ) ^ 2 := by
        rw [typeIA, typeIA']; field_simp [hφ0.ne', hk_ne]; ring
      linarith [sq_nonneg (typeIAlpha k * φ)]
    have hneg : -(typeIA' k φ) ^ 2 ≤ (-2 / (k * φ) - 3 * typeIAlpha k) * typeIA k φ := by
      have hne : (-2 / (k * φ) - 3 * typeIAlpha k) * typeIA k φ =
          -((2 / (k * φ) + 3 * typeIAlpha k) * typeIA k φ) := by ring
      linarith
    exact (div_le_iff₀ hA_pos).mpr hneg
  have hs1 :
      (∑ j ∈ Finset.Ico 1 k,
          (-Real.log (typeIB k j φ) - 1) * (-2 * typeID k j / (k : ℝ) ^ 2)) ≤
        (3 * (k : ℝ) ^ 2 - k - 2) / (k : ℝ) ^ 2 * (1 + Real.log (2 * φ / k)) := by
    have hterm :
        ∀ j ∈ Finset.Ico 1 k,
          (-Real.log (typeIB k j φ) - 1) * (-2 * typeID k j / (k : ℝ) ^ 2) ≤
            (2 * typeID k j / (k : ℝ) ^ 2) * (1 + Real.log (2 * φ / k)) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hd_pos : 0 < typeID k j := by
        rw [typeID]
        have : (j : ℝ) ≤ k := by exact_mod_cast hj.2.le
        linarith
      have hB_pos : 0 < typeIB k j φ := typeIB_pos hj.1 hj.2 hφ0 hφ1
      have hB_le : typeIB k j φ ≤ 2 * φ / k := by
        rw [typeIB]
        have : 0 ≤ typeID k j * φ ^ 2 / (k : ℝ) ^ 2 := by positivity
        linarith
      have hlog := Real.log_le_log hB_pos hB_le
      have hcoeff : 0 ≤ 2 * typeID k j / (k : ℝ) ^ 2 := by positivity
      calc
        (-Real.log (typeIB k j φ) - 1) * (-2 * typeID k j / (k : ℝ) ^ 2) =
            (2 * typeID k j / (k : ℝ) ^ 2) * (1 + Real.log (typeIB k j φ)) := by ring
        _ ≤ (2 * typeID k j / (k : ℝ) ^ 2) * (1 + Real.log (2 * φ / k)) := by gcongr
    calc
      (∑ j ∈ Finset.Ico 1 k,
          (-Real.log (typeIB k j φ) - 1) * (-2 * typeID k j / (k : ℝ) ^ 2)) ≤
          ∑ j ∈ Finset.Ico 1 k,
            (2 * typeID k j / (k : ℝ) ^ 2) * (1 + Real.log (2 * φ / k)) :=
        Finset.sum_le_sum hterm
      _ = (3 * (k : ℝ) ^ 2 - k - 2) / (k : ℝ) ^ 2 * (1 + Real.log (2 * φ / k)) := by
        rw [← Finset.sum_mul, sum_Ico_typeID k (by omega)]
  have hs2 :
      (∑ j ∈ Finset.Ico 1 k, -(typeIB' k j φ) ^ 2 / typeIB k j φ) ≤
        -(2 * ((k : ℝ) - 1) / (k * φ) * (1 - 2 * φ) ^ 2) := by
    have hterm :
        ∀ j ∈ Finset.Ico 1 k,
          2 * (1 - 2 * φ) ^ 2 / (k * φ) ≤ (typeIB' k j φ) ^ 2 / typeIB k j φ := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hd_pos : 0 < typeID k j := by
        rw [typeID]
        have : (j : ℝ) ≤ k := by exact_mod_cast hj.2.le
        linarith
      have hd_le : typeID k j ≤ 2 * k := by
        rw [typeID]
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
        linarith
      have h1_le : 0 < 1 - 2 * φ := by linarith
      have hq_le : 1 - 2 * φ ≤ 1 - typeID k j * φ / k := by
        have : typeID k j * φ / k ≤ (2 * (k : ℝ)) * φ / k := by gcongr
        have h2k : (2 * (k : ℝ)) * φ / k = 2 * φ := by field_simp
        linarith
      have hnum : (2 / (k : ℝ) * (1 - 2 * φ)) ^ 2 ≤ (typeIB' k j φ) ^ 2 := by
        have hid : typeIB' k j φ = 2 / (k : ℝ) * (1 - typeID k j * φ / k) := by
          rw [typeIB']; field_simp
        rw [hid]
        exact pow_le_pow_left₀ (by positivity) (by gcongr) 2
      have hB_pos : 0 < typeIB k j φ := typeIB_pos hj.1 hj.2 hφ0 hφ1
      have hB_le : typeIB k j φ ≤ 2 * φ / k := by
        rw [typeIB]
        have : 0 ≤ typeID k j * φ ^ 2 / (k : ℝ) ^ 2 := by positivity
        linarith
      have hdiv := div_le_div₀ (by positivity) hnum hB_pos hB_le
      have heq : (2 / (k : ℝ) * (1 - 2 * φ)) ^ 2 / (2 * φ / k) =
          2 * (1 - 2 * φ) ^ 2 / (k * φ) := by field_simp
      linarith
    have hsum :
        2 * ((k : ℝ) - 1) / (k * φ) * (1 - 2 * φ) ^ 2 ≤
          ∑ j ∈ Finset.Ico 1 k, (typeIB' k j φ) ^ 2 / typeIB k j φ := by
      calc
        2 * ((k : ℝ) - 1) / (k * φ) * (1 - 2 * φ) ^ 2 =
            ((k : ℝ) - 1) * (2 * (1 - 2 * φ) ^ 2 / (k * φ)) := by ring
        _ = ∑ _j ∈ Finset.Ico 1 k, 2 * (1 - 2 * φ) ^ 2 / (k * φ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k),
            Nat.cast_one]
        _ ≤ ∑ j ∈ Finset.Ico 1 k, (typeIB' k j φ) ^ 2 / typeIB k j φ :=
          Finset.sum_le_sum hterm
    simp_rw [neg_div, Finset.sum_neg_distrib]
    linarith
  have hlog2φ : Real.log (2 * φ / k) = Real.log (2 * φ) - Real.log k :=
    Real.log_div (by positivity) hk_ne
  have hid_alpha : (3 * (k : ℝ) ^ 2 - k - 2) / (k : ℝ) ^ 2 - 2 * typeIAlpha k = 2 := by
    rw [typeIAlpha]; field_simp; ring
  have hid_phi :
      1 / φ - 2 / (k * φ) - 2 * ((k : ℝ) - 1) / (k * φ) * (1 - 2 * φ) ^ 2 =
        -1 / φ + 8 * (((k : ℝ) - 1) / k) * (1 - φ) := by
    field_simp [hφ0.ne', hk_ne]; ring
  rw [typeIValDeriv2, Finset.sum_add_distrib, hfirst]
  have hcomb :
      -4 * Real.log (1 - φ) - 6 +
          ((-2 / (k * φ) - 3 * typeIAlpha k) + (-Real.log (2 * φ / k) - 1) * (2 * typeIAlpha k)) +
          (-(2 * ((k : ℝ) - 1) / (k * φ) * (1 - 2 * φ) ^ 2) +
            (3 * (k : ℝ) ^ 2 - k - 2) / (k : ℝ) ^ 2 * (1 + Real.log (2 * φ / k))) +
          1 / φ + 1 / (1 - φ) + Real.log k =
        typeIDeriv2Upper k φ := by
    have hsum_ab :
        (-Real.log (2 * φ / k) - 1) * (2 * typeIAlpha k) +
            (3 * (k : ℝ) ^ 2 - k - 2) / (k : ℝ) ^ 2 * (1 + Real.log (2 * φ / k)) =
          2 + 2 * Real.log (2 * φ) - 2 * Real.log k := by
      have h1 :
          (-Real.log (2 * φ / k) - 1) * (2 * typeIAlpha k) +
              (3 * (k : ℝ) ^ 2 - k - 2) / (k : ℝ) ^ 2 * (1 + Real.log (2 * φ / k)) =
            ((3 * (k : ℝ) ^ 2 - k - 2) / (k : ℝ) ^ 2 - 2 * typeIAlpha k) *
              (1 + Real.log (2 * φ / k)) := by ring
      rw [h1, hid_alpha, hlog2φ]
      ring
    calc
      -4 * Real.log (1 - φ) - 6 +
            ((-2 / (k * φ) - 3 * typeIAlpha k) +
              (-Real.log (2 * φ / k) - 1) * (2 * typeIAlpha k)) +
            (-(2 * ((k : ℝ) - 1) / (k * φ) * (1 - 2 * φ) ^ 2) +
              (3 * (k : ℝ) ^ 2 - k - 2) / (k : ℝ) ^ 2 * (1 + Real.log (2 * φ / k))) +
            1 / φ + 1 / (1 - φ) + Real.log k =
          1 / (1 - φ) - 4 * Real.log (1 - φ) - 6 - 3 * typeIAlpha k + Real.log k +
            ((-Real.log (2 * φ / k) - 1) * (2 * typeIAlpha k) +
              (3 * (k : ℝ) ^ 2 - k - 2) / (k : ℝ) ^ 2 * (1 + Real.log (2 * φ / k))) +
            (1 / φ - 2 / (k * φ) - 2 * ((k : ℝ) - 1) / (k * φ) * (1 - 2 * φ) ^ 2) := by ring
      _ = 1 / (1 - φ) - 4 * Real.log (1 - φ) - 6 - 3 * typeIAlpha k + Real.log k +
            (2 + 2 * Real.log (2 * φ) - 2 * Real.log k) +
            (-1 / φ + 8 * (((k : ℝ) - 1) / k) * (1 - φ)) := by rw [hsum_ab, hid_phi]
      _ = typeIDeriv2Upper k φ := by rw [typeIDeriv2Upper]; ring
  linarith [hlogm, hlogA, hquadA, hs1, hs2, hcomb]

private lemma typeIDeriv2Upper_neg {k : ℕ} (hk : 5 ≤ k) {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) :
    typeIDeriv2Upper k φ < 0 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let upper' : ℝ → ℝ := fun x ↦
    1 / (1 - x) ^ 2 + 4 / (1 - x) - 8 * (((k : ℝ) - 1) / k) + 1 / x ^ 2 + 2 / x
  have hderiv : ∀ x ∈ Set.Icc φ (1 / 2), HasDerivAt (typeIDeriv2Upper k) (upper' x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hφ0 hx.1
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / (1 - t)) (1 / (1 - x) ^ 2) x := by
      refine ((hasDerivAt_const x (1 : ℝ)).fun_div ((hasDerivAt_id' x).const_sub 1)
        h1x.ne').congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun t : ℝ ↦ 4 * Real.log (1 - t)) (-4 / (1 - x)) x := by
      refine ((((hasDerivAt_id' x).const_sub 1).log h1x.ne').const_mul 4).congr_deriv ?_; ring
    have hd3 : HasDerivAt (fun t : ℝ ↦ 2 * Real.log (2 * t)) (2 / x) x := by
      refine ((((hasDerivAt_id' x).const_mul 2).log (by positivity)).const_mul 2).congr_deriv ?_
      field_simp
    have hd4 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / x ^ 2) x := by
      refine ((hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_id' x) hx0.ne').congr_deriv ?_
      ring
    have hd5 :
        HasDerivAt (fun t : ℝ ↦ 8 * (((k : ℝ) - 1) / k) * (1 - t))
          (-8 * (((k : ℝ) - 1) / k)) x := by
      refine (((hasDerivAt_id' x).const_sub 1).const_mul (8 * (((k : ℝ) - 1) / k))).congr_deriv ?_
      ring
    have htot :=
      ((((((hd1.sub hd2).sub_const 4).sub_const (3 * typeIAlpha k)).sub_const (Real.log k)).add
        hd3).sub hd4).add hd5
    refine htot.congr_deriv ?_; simp only [upper']; ring
  have hcont : ContinuousOn (typeIDeriv2Upper k) (Set.Icc φ (1 / 2)) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hmv⟩ :=
    exists_hasDerivAt_eq_slope (typeIDeriv2Upper k) upper' hφ1 hcont
      (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
  have hc0 : 0 < c := lt_trans hφ0 hc.1
  have h1c : 0 < 1 - c := by linarith [hc.2]
  have hc_bound : 0 ≤ upper' c := by
    have h4 : 4 < 4 / (1 - c) := by rw [lt_div_iff₀ h1c]; linarith
    have h2 : 4 < 2 / c := by rw [lt_div_iff₀ hc0]; linarith [hc.2]
    have hk_le : ((k : ℝ) - 1) / k ≤ 1 := by rw [div_le_one hk_pos]; linarith
    have hs1 : 0 ≤ 1 / (1 - c) ^ 2 := by positivity
    have hs2 : 0 ≤ 1 / c ^ 2 := by positivity
    simp only [upper']
    linarith
  have hle_half : typeIDeriv2Upper k φ ≤ typeIDeriv2Upper k (1 / 2) := by
    rw [hmv, le_div_iff₀ (sub_pos.mpr hφ1)] at hc_bound
    linarith
  have h_half_eq :
      typeIDeriv2Upper k (1 / 2) =
        4 * Real.log 2 - 4 / (k : ℝ) - 3 * typeIAlpha k - Real.log k := by
    rw [typeIDeriv2Upper]
    have h12 : Real.log (1 - 1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [h12]
    norm_num
    field_simp [hk_ne]
    ring
  have hα_bound : 3 / 2 ≤ 4 / (k : ℝ) + 3 * typeIAlpha k := by
    have hid :
        4 / (k : ℝ) + 3 * typeIAlpha k - 3 / 2 = (5 * (k : ℝ) - 6) / (2 * (k : ℝ) ^ 2) := by
      rw [typeIAlpha]; field_simp; ring
    have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have hnn : 0 ≤ (5 * (k : ℝ) - 6) / (2 * (k : ℝ) ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hlogk : Real.log 5 ≤ Real.log k :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hhalf_neg : typeIDeriv2Upper k (1 / 2) < 0 := by
    rw [h_half_eq]
    linarith [Real.log_two_lt_d9, Real.log_five_gt_d9, hα_bound, hlogk]
  exact lt_of_le_of_lt hle_half hhalf_neg

private lemma concaveOn_typeIVal {k m : ℕ} (hk : 5 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : (m : ℝ) ≤ Real.sqrt k) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) (typeIVal k m) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 (1 / 2))
    (f' := typeIValDeriv k m) (f'' := typeIValDeriv2 k m)
    (continuous_typeIVal k m).continuousOn ?_ ?_ ?_
  · intro φ hφ; rw [interior_Icc] at hφ
    exact (hasDerivAt_typeIVal hk hφ.1 hφ.2).hasDerivWithinAt
  · intro φ hφ; rw [interior_Icc] at hφ
    exact (hasDerivAt_typeIValDeriv hk hφ.1 hφ.2).hasDerivWithinAt
  · intro φ hφ; rw [interior_Icc] at hφ
    exact (typeIValDeriv2_le hk hm1 hm2 hφ.1 hφ.2).trans
      (typeIDeriv2Upper_neg hk hφ.1 hφ.2).le

end Concavity

section MainTheorem

/-- Positivity of `F_{k,m}(\delta_\phi)` for `k \ge 5`, `1 \le m \le \sqrt{k}`, and
`0 < \phi < 1/2`. -/
theorem F_km_typeI_pos {k m : ℕ} (hk : 5 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : (m : ℝ) ≤ Real.sqrt k) {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1 / 2) :
    0 < F_km k m (diracProb φ ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩) := by
  have hconc := concaveOn_typeIVal hk hm1 hm2
  have hineq := hconc.2 (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 (1 / 2))
    (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 (1 / 2))
    (by linarith : 0 ≤ 1 - 2 * φ) (by linarith : 0 ≤ 2 * φ) (by ring : 1 - 2 * φ + 2 * φ = 1)
  have hpt : (1 - 2 * φ) • (0 : ℝ) + (2 * φ) • (1 / 2 : ℝ) = φ := by
    simp only [smul_eq_mul]; ring
  rw [hpt, smul_eq_mul, smul_eq_mul, typeIVal_zero, mul_zero, zero_add] at hineq
  have hhalf_eq := F_km_diracProb_eq_typeIVal (k := k) (m := m) (by omega) (φ := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hhalf_pos : 0 < typeIVal k m (1 / 2) := by
    linarith [F_km_diracProb_half_pos hk hm1 hm2]
  have hpos : 0 < 2 * φ * typeIVal k m (1 / 2) := mul_pos (by linarith) hhalf_pos
  have heq := F_km_diracProb_eq_typeIVal (k := k) (m := m) (by omega)
    (φ := φ) ⟨hφ0.le, hφ1.le.trans (by norm_num)⟩
  linarith

end MainTheorem

end Papers.arxiv_2305_19338
