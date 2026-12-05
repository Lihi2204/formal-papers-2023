module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Kline, Antti V. Vähäkangas,
   "Characterization of the upper Assouad codimension", arXiv:2311.12748v1,
   https://arxiv.org/abs/2311.12748v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12748.Truncation
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dyadic Truncation Energy Sum for Fractional Gagliardo Seminorms

Formalization of Lemma 4.1 of *Characterization of the upper Assouad codimension*: the dyadic
level truncation $u_k$ and the energy bound
$\sum_{k \in \mathbb{Z}} 2^{kp} \mathcal{E}_{s,p}(B(z, R), u_k) \le
\frac{2^{p+2}}{1 - 2^{-p}} \mathcal{E}_{s,p}(B(z, R), u)$.

## Main declarations

- `Papers.arxiv_2311_12748.mazyaTrunc`: Dyadic level truncation $u_k$ of a real-valued function.
- `Papers.arxiv_2311_12748.mazya_truncation_energy_sum`: Dyadic truncation energy sum
  $\sum_{k \in \mathbb{Z}} 2^{kp} \mathcal{E}_{s,p}(B(z, R), u_k) \le
  \frac{2^{p+2}}{1 - 2^{-p}} \mathcal{E}_{s,p}(B(z, R), u)$ (Lemma 4.1).

## Source correspondence

- Lemma 4.1 (`\label{l.mazya}`): `mazyaTrunc` and `mazya_truncation_energy_sum`.
-/

public section

namespace Papers.arxiv_2311_12748

open MeasureTheory Metric Set
open scoped ENNReal NNReal

section MazyaTruncation

variable {X : Type*}

/-- Dyadic level truncation $u_k(x) = \max\{0, \min\{1, 2^{-k} |u(x)| - 1\}\}$. -/
@[expose] noncomputable def mazyaTrunc (u : X → ℝ) (k : ℤ) (x : X) : ℝ :=
  max 0 (min 1 (|u x| / (2 : ℝ) ^ k - 1))

/-- Definitional unfolding of `mazyaTrunc`. -/
theorem mazyaTrunc_def (u : X → ℝ) (k : ℤ) (x : X) :
    mazyaTrunc u k x = max 0 (min 1 (|u x| / (2 : ℝ) ^ k - 1)) :=
  rfl

/-- `mazyaTrunc u k x` is nonnegative. -/
theorem mazyaTrunc_nonneg (u : X → ℝ) (k : ℤ) (x : X) : 0 ≤ mazyaTrunc u k x :=
  le_max_left _ _

/-- `mazyaTrunc u k x` is at most `1`. -/
theorem mazyaTrunc_le_one (u : X → ℝ) (k : ℤ) (x : X) : mazyaTrunc u k x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- `mazyaTrunc u k x = 1` when `2 ^ (k + 1) ≤ |u x|`. -/
theorem mazyaTrunc_eq_one_of_le {u : X → ℝ} {k : ℤ} {x : X} (hx : (2 : ℝ) ^ (k + 1) ≤ |u x|) :
    mazyaTrunc u k x = 1 := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos zero_lt_two k
  have hdiv : 2 ≤ |u x| / (2 : ℝ) ^ k := by
    rw [le_div_iff₀ h2k]
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
    linarith
  rw [mazyaTrunc_def, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- `mazyaTrunc u k x = 0` when `|u x| ≤ 2 ^ k`. -/
theorem mazyaTrunc_eq_zero_of_le {u : X → ℝ} {k : ℤ} {x : X} (hx : |u x| ≤ (2 : ℝ) ^ k) :
    mazyaTrunc u k x = 0 := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos zero_lt_two k
  have hdiv : |u x| / (2 : ℝ) ^ k ≤ 1 := (div_le_one h2k).mpr hx
  rw [mazyaTrunc_def, max_eq_left (le_trans (min_le_right _ _) (by linarith))]

/-- Pointwise Lipschitz contraction `|u_k(x) - u_k(y)| ≤ 2 ^ (-k) * |u(x) - u(y)|`. -/
theorem abs_mazyaTrunc_sub_le (u : X → ℝ) (k : ℤ) (x y : X) :
    |mazyaTrunc u k x - mazyaTrunc u k y| ≤ (2 : ℝ) ^ (-k) * |u x - u y| := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos zero_lt_two k
  set a : ℝ := |u x| / (2 : ℝ) ^ k - 1
  set b : ℝ := |u y| / (2 : ℝ) ^ k - 1
  have hmin : |min (1 : ℝ) a - min (1 : ℝ) b| ≤ |a - b| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (a - b))] using
      abs_min_sub_min_le_max (1 : ℝ) a 1 b
  have hmax : |max (0 : ℝ) (min 1 a) - max (0 : ℝ) (min 1 b)| ≤ |min 1 a - min 1 b| := by
    rw [max_comm (0 : ℝ) (min 1 a), max_comm (0 : ℝ) (min 1 b)]
    exact abs_max_sub_max_le_abs (min 1 a) (min 1 b) 0
  have hab_diff : |a - b| ≤ (2 : ℝ) ^ (-k) * |u x - u y| := by
    have hsub : a - b = (|u x| - |u y|) / (2 : ℝ) ^ k := by dsimp [a, b]; ring
    rw [hsub, abs_div, abs_of_pos h2k, div_eq_mul_inv, ← zpow_neg, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (zpow_nonneg zero_le_two _)
  exact (hmax.trans hmin).trans hab_diff

/-- `mazyaTrunc u k` is Lipschitz whenever `u` is Lipschitz. -/
theorem lipschitzWith_mazyaTrunc [PseudoMetricSpace X] {u : X → ℝ} {L : ℝ≥0}
    (hu : LipschitzWith L u) (k : ℤ) :
    LipschitzWith (Real.toNNReal ((2 : ℝ) ^ (-k)) * L) (mazyaTrunc u k) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ (zpow_nonneg zero_le_two _), mul_assoc]
  exact (abs_mazyaTrunc_sub_le u k x y).trans
    (mul_le_mul_of_nonneg_left (hu.dist_le_mul x y) (zpow_nonneg zero_le_two _))

private noncomputable def mazyaKernel [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s p : ℝ) (v : X → ℝ) (x y : X) : ℝ≥0∞ :=
  ENNReal.ofReal (|v x - v y| ^ p) /
    (ENNReal.ofReal (dist x y ^ (s * p)) * μ (Metric.ball x (dist x y)))

private lemma mazya_ball_dyadic_cover (u : X → ℝ) (B : Set X) :
    B ⊆ {x ∈ B | u x = 0} ∪
      ⋃ i : ℤ, {x ∈ B | (2 : ℝ) ^ i < |u x| ∧ |u x| ≤ (2 : ℝ) ^ (i + 1)} := by
  intro x hxB
  by_cases hux : u x = 0
  · exact Or.inl ⟨hxB, hux⟩
  · refine Or.inr (mem_iUnion.mpr ?_)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have habs : 0 < |u x| := abs_pos.mpr hux
    let t : ℝ := Real.log |u x| / Real.log 2
    let i : ℤ := Int.ceil t - 1
    have hi_lt : (i : ℝ) < t := by
      have h1 : (Int.ceil t : ℝ) - 1 < t := sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one t)
      simpa [i] using h1
    have hi_le : t ≤ ((i + 1 : ℤ) : ℝ) := by
      have h1 : t ≤ (Int.ceil t : ℝ) := Int.le_ceil t
      have hcast : ((i + 1 : ℤ) : ℝ) = (Int.ceil t : ℝ) := by dsimp [i]; push_cast; ring
      rwa [hcast]
    refine ⟨i, hxB, ?_, ?_⟩
    · have h1 : (i : ℝ) * Real.log 2 < Real.log |u x| := (lt_div_iff₀ hlog2).mp hi_lt
      calc (2 : ℝ) ^ i = (2 : ℝ) ^ (i : ℝ) := (Real.rpow_intCast 2 i).symm
        _ = Real.exp ((i : ℝ) * Real.log 2) := by
          rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
        _ < Real.exp (Real.log |u x|) := Real.exp_lt_exp.mpr h1
        _ = |u x| := Real.exp_log habs
    · have h1 : Real.log |u x| ≤ ((i + 1 : ℤ) : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hi_le
      calc |u x| = Real.exp (Real.log |u x|) := (Real.exp_log habs).symm
        _ ≤ Real.exp (((i + 1 : ℤ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
        _ = (2 : ℝ) ^ ((i + 1 : ℤ) : ℝ) := by
          rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2)]
        _ = (2 : ℝ) ^ (i + 1) := Real.rpow_intCast 2 (i + 1)

private lemma abs_mazyaTrunc_sub_le_of_step {u : X → ℝ} {k j : ℤ} {x y : X} (hkj : k ≤ j)
    (hdiff_gt : k + 1 < j → (2 : ℝ) ^ (j - 1) ≤ |u x - u y|) :
    |mazyaTrunc u k x - mazyaTrunc u k y| ≤ 2 * (2 : ℝ) ^ (-j) * |u x - u y| := by
  by_cases hjk : j ≤ k + 1
  · have hpow : (2 : ℝ) ^ (-k) ≤ 2 * (2 : ℝ) ^ (-j) := by
      have h1 : (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-(j - 1)) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      have h2 : (2 : ℝ) ^ (-(j - 1)) = 2 * (2 : ℝ) ^ (-j) := by
        have : -(j - 1) = 1 + -j := by ring
        rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      linarith
    calc |mazyaTrunc u k x - mazyaTrunc u k y|
      _ ≤ (2 : ℝ) ^ (-k) * |u x - u y| := abs_mazyaTrunc_sub_le u k x y
      _ ≤ (2 * (2 : ℝ) ^ (-j)) * |u x - u y| :=
        mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
  · push Not at hjk
    have hosc : |mazyaTrunc u k x - mazyaTrunc u k y| ≤ 1 := by
      have h0x := mazyaTrunc_nonneg u k x
      have h1x := mazyaTrunc_le_one u k x
      have h0y := mazyaTrunc_nonneg u k y
      have h1y := mazyaTrunc_le_one u k y
      rw [abs_le]; constructor <;> linarith
    have hdiff : (2 : ℝ) ^ (j - 1) ≤ |u x - u y| := hdiff_gt hjk
    have h1_le : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (-j) * |u x - u y| := by
      have hprod : 2 * (2 : ℝ) ^ (-j) * (2 : ℝ) ^ (j - 1) = 1 := by
        have h1 : (2 : ℝ) ^ (-j) * (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ (-1 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
        rw [mul_assoc, h1]; norm_num
      calc (1 : ℝ) = (2 * (2 : ℝ) ^ (-j)) * (2 : ℝ) ^ (j - 1) := hprod.symm
        _ ≤ (2 * (2 : ℝ) ^ (-j)) * |u x - u y| :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
    exact hosc.trans h1_le

private lemma mazya_geom_tsum_eq {p : ℝ} (hp0 : 0 < p) (j : ℤ) :
    (∑' k : ℤ,
      if k ≤ j then ENNReal.ofReal ((2 : ℝ) ^ p * (2 : ℝ) ^ ((k - j : ℤ) * p)) else 0) =
      ENNReal.ofReal ((2 : ℝ) ^ p / (1 - (2 : ℝ) ^ (-p))) := by
  let f : ℤ → ℝ≥0∞ := fun k ↦
    if k ≤ j then ENNReal.ofReal ((2 : ℝ) ^ p * (2 : ℝ) ^ ((k - j : ℤ) * p)) else 0
  have hreidx : (∑' k : ℤ, f k) =
      ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ p * ((2 : ℝ) ^ (-p)) ^ n) := by
    have heq : (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ p * ((2 : ℝ) ^ (-p)) ^ n)) =
        fun n : ℕ ↦ f (j - (n : ℤ)) := by
      ext n
      dsimp [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j - (n : ℤ) ≤ j) h]
      congr 2
      have hexp : ((j - (n : ℤ) - j : ℤ) : ℝ) * p = -p * (n : ℝ) := by push_cast; ring
      rw [hexp, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    rw [heq]
    let e : ℕ ≃ {k : ℤ // k ≤ j} :=
      { toFun := fun n ↦ ⟨j - (n : ℤ), by omega⟩
        invFun := fun k ↦ (j - k.1).toNat
        left_inv := fun n ↦ by simp
        right_inv := fun k ↦ by ext; have := k.2; simp; omega }
    have hsupp : (∑' k : ℤ, f k) = ∑' k : {k : ℤ // k ≤ j}, f k.1 := by
      refine (tsum_subtype_eq_of_support_subset (s := {k : ℤ | k ≤ j}) fun k hk ↦ ?_).symm
      rw [Function.mem_support] at hk
      by_contra hnot
      exact hk (ite_eq_right_iff.mpr fun hle ↦ absurd hle hnot)
    rw [hsupp, ← Equiv.tsum_eq e (fun k : {k : ℤ // k ≤ j} ↦ f k.1)]
    rfl
  rw [hreidx]
  have hq0 : 0 ≤ (2 : ℝ) ^ (-p) := Real.rpow_nonneg zero_le_two _
  have hq1 : (2 : ℝ) ^ (-p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp0)
  have hsumm : Summable fun n : ℕ ↦ (2 : ℝ) ^ p * ((2 : ℝ) ^ (-p)) ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm,
    tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

private lemma mazya_pair_sum_le [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {s p : ℝ} (hp0 : 0 < p) {u : X → ℝ} (x y : X) (j : ℤ)
    (h_bound : ∀ k : ℤ, k ≤ j →
      |mazyaTrunc u k x - mazyaTrunc u k y| ≤ 2 * (2 : ℝ) ^ (-j) * |u x - u y|)
    (h_vanish_hi : ∀ k : ℤ, j < k → mazyaTrunc u k x = 0 ∧ mazyaTrunc u k y = 0) :
    (∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k * p)) * mazyaKernel μ s p (mazyaTrunc u k) x y) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p + 2) / (1 - (2 : ℝ) ^ (-p))) * mazyaKernel μ s p u x y := by
  have hterm : ∀ k : ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ (k * p)) * mazyaKernel μ s p (mazyaTrunc u k) x y ≤
        (if k ≤ j then ENNReal.ofReal ((2 : ℝ) ^ p * (2 : ℝ) ^ ((k - j : ℤ) * p)) else 0) *
          mazyaKernel μ s p u x y := by
    intro k
    by_cases hkj : k ≤ j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkj h]
      dsimp [mazyaKernel]
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        mul_comm (ENNReal.ofReal ((2 : ℝ) ^ (k * p))), mul_assoc,
        mul_comm (ENNReal.ofReal ((2 : ℝ) ^ p * (2 : ℝ) ^ ((k - j : ℤ) * p))), mul_assoc]
      refine mul_le_mul_right ?_ _
      rw [mul_comm _ (ENNReal.ofReal ((2 : ℝ) ^ (k * p))),
        mul_comm _ (ENNReal.ofReal ((2 : ℝ) ^ p * (2 : ℝ) ^ ((k - j : ℤ) * p))),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hpow_le : |mazyaTrunc u k x - mazyaTrunc u k y| ^ p ≤
          (2 * (2 : ℝ) ^ (-j) * |u x - u y|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (h_bound k hkj) hp0.le
      have hpow_eq : (2 : ℝ) ^ ((k : ℝ) * p) * (2 * (2 : ℝ) ^ (-j) * |u x - u y|) ^ p =
          (2 : ℝ) ^ p * (2 : ℝ) ^ (((k - j : ℤ) : ℝ) * p) * |u x - u y| ^ p := by
        rw [Real.mul_rpow (by positivity) (abs_nonneg _),
          Real.mul_rpow zero_le_two (zpow_nonneg zero_le_two _),
          ← Real.rpow_intCast 2 (-j), ← Real.rpow_mul zero_le_two]
        have h2 : (2 : ℝ) ^ ((k : ℝ) * p) * (2 : ℝ) ^ (((-j : ℤ) : ℝ) * p) =
            (2 : ℝ) ^ (((k - j : ℤ) : ℝ) * p) := by
          rw [← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
        calc (2 : ℝ) ^ ((k : ℝ) * p) *
              ((2 : ℝ) ^ p * (2 : ℝ) ^ (((-j : ℤ) : ℝ) * p) * |u x - u y| ^ p)
          _ = (2 : ℝ) ^ p * ((2 : ℝ) ^ ((k : ℝ) * p) * (2 : ℝ) ^ (((-j : ℤ) : ℝ) * p)) *
                |u x - u y| ^ p := by ring
          _ = (2 : ℝ) ^ p * (2 : ℝ) ^ (((k - j : ℤ) : ℝ) * p) * |u x - u y| ^ p := by rw [h2]
      calc (2 : ℝ) ^ ((k : ℝ) * p) * |mazyaTrunc u k x - mazyaTrunc u k y| ^ p
        _ ≤ (2 : ℝ) ^ ((k : ℝ) * p) * (2 * (2 : ℝ) ^ (-j) * |u x - u y|) ^ p :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (2 : ℝ) ^ p * (2 : ℝ) ^ (((k - j : ℤ) : ℝ) * p) * |u x - u y| ^ p := hpow_eq
    · push Not at hkj
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hkj), zero_mul]
      obtain ⟨hx0, hy0⟩ := h_vanish_hi k hkj
      simp [mazyaKernel, hx0, hy0, Real.zero_rpow hp0.ne']
  have h_le4 : ENNReal.ofReal ((2 : ℝ) ^ p / (1 - (2 : ℝ) ^ (-p))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p + 2) / (1 - (2 : ℝ) ^ (-p))) := by
    apply ENNReal.ofReal_le_ofReal
    have hden : 0 < 1 - (2 : ℝ) ^ (-p) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp0))
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) hden.le
  calc (∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k * p)) * mazyaKernel μ s p (mazyaTrunc u k) x y)
    _ ≤ ∑' k : ℤ,
          (if k ≤ j then ENNReal.ofReal ((2 : ℝ) ^ p * (2 : ℝ) ^ ((k - j : ℤ) * p)) else 0) *
            mazyaKernel μ s p u x y := tsum_le_tsum hterm
    _ = (∑' k : ℤ,
          if k ≤ j then ENNReal.ofReal ((2 : ℝ) ^ p * (2 : ℝ) ^ ((k - j : ℤ) * p)) else 0) *
          mazyaKernel μ s p u x y := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal ((2 : ℝ) ^ p / (1 - (2 : ℝ) ^ (-p))) * mazyaKernel μ s p u x y := by
      rw [mazya_geom_tsum_eq hp0 j]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (p + 2) / (1 - (2 : ℝ) ^ (-p))) * mazyaKernel μ s p u x y :=
      mul_le_mul_left h_le4 _

private lemma mazya_pointwise_tsum_le [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {s p : ℝ} (hp0 : 0 < p) {u : X → ℝ} {B : Set X} {x y : X}
    (hxB : x ∈ B) (hyB : y ∈ B) :
    (∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (k * p)) * mazyaKernel μ s p (mazyaTrunc u k) x y) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p + 2) / (1 - (2 : ℝ) ^ (-p))) * mazyaKernel μ s p u x y := by
  have h2_pos : ∀ k : ℤ, (0 : ℝ) < (2 : ℝ) ^ k := fun k ↦ zpow_pos (zero_lt_two (α := ℝ)) k
  have hstep_NA : ∀ {k j : ℤ}, k ≤ j → ∀ a b : X, u a = 0 → (2 : ℝ) ^ j < |u b| →
      |mazyaTrunc u k a - mazyaTrunc u k b| ≤ 2 * (2 : ℝ) ^ (-j) * |u a - u b| := by
    intro k j hkj a b ha0 hbg
    refine abs_mazyaTrunc_sub_le_of_step hkj fun _ ↦ ?_
    rw [ha0, zero_sub, abs_neg]
    exact (zpow_le_zpow_right₀ one_le_two (by omega)).trans hbg.le
  have hstep_AA : ∀ {i k j : ℤ}, i ≤ k → k ≤ j → ∀ a b : X,
      |u a| ≤ (2 : ℝ) ^ (i + 1) → (2 : ℝ) ^ j < |u b| →
      |mazyaTrunc u k a - mazyaTrunc u k b| ≤ 2 * (2 : ℝ) ^ (-j) * |u a - u b| := by
    intro i k j hik hkj a b ha_le hb_gt
    refine abs_mazyaTrunc_sub_le_of_step hkj fun hjk ↦ ?_
    have ha' : |u a| ≤ (2 : ℝ) ^ (j - 1) :=
      ha_le.trans (zpow_le_zpow_right₀ one_le_two (by omega))
    have h2j : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      have : j = 1 + (j - 1) := by ring
      conv_lhs => rw [this]
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    have htri : |u b| - |u a| ≤ |u a - u b| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (u b) (u a)
    linarith
  have h_one_eq : ∀ {i k j : ℤ} {a b : X}, k < i → i ≤ j →
      (2 : ℝ) ^ i < |u a| → (2 : ℝ) ^ j < |u b| →
      mazyaTrunc u k a = 1 ∧ mazyaTrunc u k b = 1 := fun hik hij ha hb ↦
    ⟨mazyaTrunc_eq_one_of_le
      ((zpow_le_zpow_right₀ one_le_two (Int.add_one_le_iff.mpr hik)).trans ha.le),
      mazyaTrunc_eq_one_of_le
      ((zpow_le_zpow_right₀ one_le_two (Int.add_one_le_iff.mpr (hik.trans_le hij))).trans hb.le)⟩
  rcases mazya_ball_dyadic_cover u B hxB with hxN | hxA_ex <;>
      rcases mazya_ball_dyadic_cover u B hyB with hyN | hyA_ex
  · have hzero : ∀ k : ℤ,
        ENNReal.ofReal ((2 : ℝ) ^ (k * p)) * mazyaKernel μ s p (mazyaTrunc u k) x y = 0 := by
      intro k
      have hux : mazyaTrunc u k x = 0 :=
        mazyaTrunc_eq_zero_of_le (by simp [hxN.2, (h2_pos k).le])
      have huy : mazyaTrunc u k y = 0 :=
        mazyaTrunc_eq_zero_of_le (by simp [hyN.2, (h2_pos k).le])
      simp [mazyaKernel, hux, huy, Real.zero_rpow hp0.ne']
    simp [hzero]
  · obtain ⟨j, hyA⟩ := mem_iUnion.mp hyA_ex
    refine mazya_pair_sum_le hp0 x y j (fun k hkj ↦ hstep_NA hkj x y hxN.2 hyA.2.1)
      (fun k hkj ↦ ⟨mazyaTrunc_eq_zero_of_le (by simp [hxN.2, (h2_pos k).le]),
        mazyaTrunc_eq_zero_of_le
          (hyA.2.2.trans (zpow_le_zpow_right₀ one_le_two (Int.add_one_le_iff.mpr hkj)))⟩)
  · obtain ⟨j, hxA⟩ := mem_iUnion.mp hxA_ex
    refine mazya_pair_sum_le hp0 x y j
      (fun k hkj ↦ by
        rw [abs_sub_comm, abs_sub_comm (u x)]
        exact hstep_NA hkj y x hyN.2 hxA.2.1)
      (fun k hkj ↦ ⟨mazyaTrunc_eq_zero_of_le
          (hxA.2.2.trans (zpow_le_zpow_right₀ one_le_two (Int.add_one_le_iff.mpr hkj))),
        mazyaTrunc_eq_zero_of_le (by simp [hyN.2, (h2_pos k).le])⟩)
  · obtain ⟨i, hxA⟩ := mem_iUnion.mp hxA_ex
    obtain ⟨j, hyA⟩ := mem_iUnion.mp hyA_ex
    rcases le_total i j with hij | hji
    · refine mazya_pair_sum_le hp0 x y j
        (fun k hkj ↦ by
          by_cases hik : i ≤ k
          · exact hstep_AA hik hkj x y hxA.2.2 hyA.2.1
          · push Not at hik
            obtain ⟨hux, huy⟩ := h_one_eq hik hij hxA.2.1 hyA.2.1
            rw [hux, huy, sub_self, abs_zero]; positivity)
        (fun k hkj ↦
          ⟨mazyaTrunc_eq_zero_of_le (hxA.2.2.trans (zpow_le_zpow_right₀ one_le_two
              (Int.add_one_le_iff.mpr (hij.trans_lt hkj)))),
            mazyaTrunc_eq_zero_of_le (hyA.2.2.trans (zpow_le_zpow_right₀ one_le_two
              (Int.add_one_le_iff.mpr hkj)))⟩)
    · refine mazya_pair_sum_le hp0 x y i
        (fun k hki ↦ by
          rw [abs_sub_comm, abs_sub_comm (u x)]
          by_cases hjk : j ≤ k
          · exact hstep_AA hjk hki y x hyA.2.2 hxA.2.1
          · push Not at hjk
            obtain ⟨huy, hux⟩ := h_one_eq hjk hji hyA.2.1 hxA.2.1
            rw [hux, huy, sub_self, abs_zero]; positivity)
        (fun k hki ↦
          ⟨mazyaTrunc_eq_zero_of_le (hxA.2.2.trans (zpow_le_zpow_right₀ one_le_two
              (Int.add_one_le_iff.mpr hki))),
            mazyaTrunc_eq_zero_of_le (hyA.2.2.trans (zpow_le_zpow_right₀ one_le_two
              (Int.add_one_le_iff.mpr (hji.trans_lt hki))))⟩)

/-- Dyadic truncation energy sum on `Metric.ball z R`. -/
theorem mazya_truncation_energy_sum [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {s p : ℝ} (hs0 : 0 < s) (hp : 1 ≤ p)
    {u : X → ℝ} (hu_meas : Measurable u) (z : X) (R : ℝ) :
    (∑' k : ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ (k * p)) * fracEnergy μ s p (Metric.ball z R) (mazyaTrunc u k)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p + 2) / (1 - (2 : ℝ) ^ (-p))) *
        fracEnergy μ s p (Metric.ball z R) u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let B : Set X := Metric.ball z R
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have huk_meas : ∀ k : ℤ, Measurable (mazyaTrunc u k) := fun k ↦
    measurable_const.max
      (measurable_const.min ((hu_meas.norm.div_const _).sub measurable_const))
  have hK_meas : ∀ k : ℤ, Measurable fun q : X × X ↦ mazyaKernel μ s p (mazyaTrunc u k) q.1 q.2 :=
    fun k ↦ measurable_fracEnergy_kernel hs0.le hp0.le (huk_meas k)
  have h_pull_const : ∀ k : ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ (k * p)) * fracEnergy μ s p B (mazyaTrunc u k) =
        ∫⁻ x in B, ∫⁻ y in B,
          ENNReal.ofReal ((2 : ℝ) ^ (k * p)) * mazyaKernel μ s p (mazyaTrunc u k) x y ∂μ ∂μ := by
    intro k
    rw [fracEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun hB_meas fun x _ ↦
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  rw [tsum_congr h_pull_const]
  have h_outer_meas : ∀ k : ℤ,
      Measurable fun x : X ↦ ∫⁻ y in B,
        ENNReal.ofReal ((2 : ℝ) ^ (k * p)) * mazyaKernel μ s p (mazyaTrunc u k) x y ∂μ := fun k ↦
    Measurable.lintegral_prod_right' (measurable_const.mul (hK_meas k))
  rw [← lintegral_tsum fun k ↦ (h_outer_meas k).aemeasurable]
  have h_inner_swap : ∀ x : X,
      (∑' k : ℤ, ∫⁻ y in B,
        ENNReal.ofReal ((2 : ℝ) ^ (k * p)) * mazyaKernel μ s p (mazyaTrunc u k) x y ∂μ) =
        ∫⁻ y in B,
          ∑' k : ℤ,
            ENNReal.ofReal ((2 : ℝ) ^ (k * p)) * mazyaKernel μ s p (mazyaTrunc u k) x y ∂μ :=
    fun x ↦
      (lintegral_tsum fun k ↦
        (measurable_const.mul ((hK_meas k).comp measurable_prodMk_left)).aemeasurable).symm
  simp_rw [h_inner_swap]
  calc ∫⁻ x in B, ∫⁻ y in B,
        (∑' k : ℤ,
          ENNReal.ofReal ((2 : ℝ) ^ (k * p)) * mazyaKernel μ s p (mazyaTrunc u k) x y) ∂μ ∂μ
    _ ≤ ∫⁻ x in B, ∫⁻ y in B,
          ENNReal.ofReal ((2 : ℝ) ^ (p + 2) / (1 - (2 : ℝ) ^ (-p))) *
            mazyaKernel μ s p u x y ∂μ ∂μ :=
      setLIntegral_mono' hB_meas fun x hxB ↦
        setLIntegral_mono' hB_meas fun y hyB ↦ mazya_pointwise_tsum_le hp0 hxB hyB
    _ = ENNReal.ofReal ((2 : ℝ) ^ (p + 2) / (1 - (2 : ℝ) ^ (-p))) *
          fracEnergy μ s p B u := by
      rw [fracEnergy_def]
      have h_in : ∀ x : X,
          (∫⁻ y in B,
            ENNReal.ofReal ((2 : ℝ) ^ (p + 2) / (1 - (2 : ℝ) ^ (-p))) *
              mazyaKernel μ s p u x y ∂μ) =
            ENNReal.ofReal ((2 : ℝ) ^ (p + 2) / (1 - (2 : ℝ) ^ (-p))) *
              ∫⁻ y in B, mazyaKernel μ s p u x y ∂μ :=
        fun x ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      simp_rw [h_in]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end MazyaTruncation

end Papers.arxiv_2311_12748
