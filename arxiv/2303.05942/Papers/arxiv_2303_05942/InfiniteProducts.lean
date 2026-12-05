module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Papers.arxiv_2303_05942.ThetaDefs

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Infinite Product Representations of Jacobi Theta Functions

Analytic complex Jacobi triple product on `‖a * b‖ < 1` proved from the bilateral `q`-binomial
identity `QAnalogue.prod_one_add_mul_one_add_eq_sum_Icc` and dominated convergence under standard
Lean axioms, infinite product expansions of $\theta_1, \theta_2, \theta_3, \theta_4$, quotient
product for $\theta_4(0, q)$, non-vanishing of theta constants, and normalized cosine and
hyperbolic cosine infinite products of $\theta_2$ and $\theta_3$.

## Source correspondence and errata

Corresponds to `main.tex` (`arXiv:2303.05942v1`, Section 2,
lines 188–232; Section 7.2, lines 1196–1213). No source discrepancies in this module.
-/

public section

noncomputable section

open Complex Real Filter Topology

namespace Papers.arxiv_2303_05942

/-! ### 1. Analytic Complex Jacobi Triple Product -/

private lemma multipliable_one_add_mul_pow_complex (c : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 + c * q ^ n := by
  refine Complex.multipliable_one_add_of_summable (Summable.of_norm ?_)
  simpa [norm_mul, norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖c‖

private lemma multipliable_one_sub_pow_succ_complex {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
  simpa using TauCeti.multipliable_one_sub_pow_mul hq (1 : ℂ)

private lemma qPochhammer_self_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    QAnalogue.qPochhammer q q n ≠ 0 := by
  rw [QAnalogue.qPochhammer_self_eq_prod_range]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr fun hk ↦ ?_
  have hnorm : ‖q ^ (k + 1)‖ = 1 := by rw [← hk, norm_one]
  have hlt : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  linarith

private lemma tendsto_qPochhammer_self {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ ↦ QAnalogue.qPochhammer q q n) atTop
      (𝓝 (∏' n : ℕ, (1 - q ^ (n + 1)))) :=
  (multipliable_one_sub_pow_succ_complex hq).hasProd.tendsto_prod_nat.congr fun n ↦
    (QAnalogue.qPochhammer_self_eq_prod_range q n).symm

private lemma tendsto_toNat_add_atTop (k : ℤ) :
    Tendsto (fun N : ℕ ↦ ((N : ℤ) + k).toNat) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k.natAbs, fun _ _ ↦ by omega⟩

private lemma tendsto_toNat_sub_atTop (k : ℤ) :
    Tendsto (fun N : ℕ ↦ ((N : ℤ) - k).toNat) atTop atTop := by
  simpa [sub_eq_add_neg] using tendsto_toNat_add_atTop (-k)

private lemma bounded_of_tendsto_atTop {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, u n ≤ C := by
  rcases (Metric.tendsto_atTop.mp hu) 1 zero_lt_one with ⟨N₀, hN₀⟩
  refine ⟨|L| + 1 + ∑ j ∈ Finset.range N₀, |u j|, by positivity, fun n ↦ ?_⟩
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range N₀, |u j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  by_cases hn : n < N₀
  · have hle : |u n| ≤ ∑ j ∈ Finset.range N₀, |u j| :=
      Finset.single_le_sum (f := fun j ↦ |u j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hn)
    linarith [le_abs_self (u n), abs_nonneg L]
  · have hdist : |u n - L| < 1 := by
      simpa [Real.dist_eq] using hN₀ n (Nat.le_of_not_lt hn)
    linarith [(le_abs_self (u n - L)).trans hdist.le, le_abs_self L]

private lemma summable_norm_jacobiTerm_nat (a b : ℂ) (hq : ‖a * b‖ < 1) :
    Summable fun n : ℕ ↦ ‖QAnalogue.jacobiTerm a b (n : ℤ)‖ := by
  set r : ℝ := ‖a * b‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hlim : Tendsto (fun K : ℕ ↦ (‖a‖ + 1) * r ^ K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hq).const_mul (‖a‖ + 1)
  rcases (Metric.tendsto_atTop.mp hlim) (1 / 2) (by positivity) with ⟨K, hK⟩
  have hKr : (‖a‖ + 1) * r ^ K ≤ 1 / 2 := by
    have hdist : |(‖a‖ + 1) * r ^ K - 0| < 1 / 2 := by simpa [Real.dist_eq] using hK K le_rfl
    linarith [le_abs_self ((‖a‖ + 1) * r ^ K - 0)]
  rw [← summable_nat_add_iff (2 * K + 1)]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (summable_geometric_two.comp_injective (add_left_injective (2 * K + 1)))
  set n : ℕ := m + (2 * K + 1)
  have hdiv : n * K ≤ n * (n - 1) / 2 := by
    refine (Nat.le_div_iff_mul_le zero_lt_two).mpr ?_
    have h2K : 2 * K ≤ n - 1 := by omega
    calc n * K * 2 = n * (2 * K) := by ring
      _ ≤ n * (n - 1) := Nat.mul_le_mul_left n h2K
  rw [QAnalogue.jacobiTerm_eq_mul_pow]
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  rw [norm_mul, norm_pow, norm_pow]
  have hr_pow : r ^ (n * (n - 1) / 2) ≤ (r ^ K) ^ n := by
    rw [← pow_mul, mul_comm K n]; exact pow_le_pow_of_le_one hr0 hq.le hdiv
  calc
    ‖a‖ ^ n * r ^ (n * (n - 1) / 2) ≤ (‖a‖ + 1) ^ n * (r ^ K) ^ n := by gcongr; linarith
    _ = ((‖a‖ + 1) * r ^ K) ^ n := (mul_pow _ _ _).symm
    _ ≤ (1 / 2 : ℝ) ^ n := by gcongr

/-- Absolute summability of `QAnalogue.jacobiTerm a b` over `ℤ` for `‖a * b‖ < 1`. -/
theorem summable_norm_jacobiTerm {a b : ℂ} (hq : ‖a * b‖ < 1) :
    Summable fun k : ℤ ↦ ‖QAnalogue.jacobiTerm a b k‖ := by
  have hba : ‖b * a‖ < 1 := by rwa [mul_comm]
  refine Summable.of_nat_of_neg (summable_norm_jacobiTerm_nat a b hq) ?_
  exact (summable_norm_jacobiTerm_nat b a hba).congr fun n ↦ by rw [QAnalogue.jacobiTerm_neg]

/-- Summability of `QAnalogue.jacobiTerm a b` over `ℤ` for `‖a * b‖ < 1`. -/
theorem summable_jacobiTerm_complex {a b : ℂ} (hq : ‖a * b‖ < 1) :
    Summable (QAnalogue.jacobiTerm a b) :=
  (summable_norm_jacobiTerm hq).of_norm

/-- Analytic Jacobi triple product in factored form for `a, b : ℂ` with `‖a * b‖ < 1`. -/
theorem complex_jacobi_triple_product_factored {a b : ℂ} (hq : ‖a * b‖ < 1) :
    (∏' n : ℕ, (1 - (a * b) ^ (n + 1))) * (∏' n : ℕ, (1 + a * (a * b) ^ n)) *
        (∏' n : ℕ, (1 + b * (a * b) ^ n)) =
      ∑' k : ℤ, QAnalogue.jacobiTerm a b k := by
  set q : ℂ := a * b
  set L₀ : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))
  have hL₀ : L₀ ≠ 0 := TauCeti.tprod_one_sub_pow_ne_zero hq
  have hP₀ : Tendsto (fun n : ℕ ↦ QAnalogue.qPochhammer q q n) atTop (𝓝 L₀) :=
    tendsto_qPochhammer_self hq
  rcases bounded_of_tendsto_atTop hP₀.norm with ⟨M₁, hM₁_nonneg, hM₁⟩
  rcases bounded_of_tendsto_atTop (hP₀.norm.inv₀ (norm_ne_zero_iff.mpr hL₀)) with
    ⟨M₂, hM₂_nonneg, hM₂⟩
  set F : ℕ → ℤ → ℂ := fun N k ↦
    if k ∈ Finset.Icc (-(N : ℤ)) N then
      QAnalogue.qPochhammer q q (2 * N) *
        QAnalogue.qBinom q (2 * N) ((N : ℤ) + k).toNat * QAnalogue.jacobiTerm a b k
    else 0
  have hF_ratio : ∀ (N : ℕ) (k : ℤ), k ∈ Finset.Icc (-(N : ℤ)) N →
      QAnalogue.qPochhammer q q (2 * N) * QAnalogue.qBinom q (2 * N) ((N : ℤ) + k).toNat =
        QAnalogue.qPochhammer q q (2 * N) ^ 2 /
          (QAnalogue.qPochhammer q q ((N : ℤ) + k).toNat *
            QAnalogue.qPochhammer q q ((N : ℤ) - k).toNat) := by
    intro N k hk
    rw [Finset.mem_Icc] at hk
    have hle : ((N : ℤ) + k).toNat ≤ 2 * N := by omega
    have hsub : 2 * N - ((N : ℤ) + k).toNat = ((N : ℤ) - k).toNat := by omega
    have hbinom := QAnalogue.qBinom_mul_qPochhammer_mul_qPochhammer q hle
    rw [hsub] at hbinom
    rw [eq_div_iff (mul_ne_zero (qPochhammer_self_ne_zero hq _) (qPochhammer_self_ne_zero hq _))]
    linear_combination QAnalogue.qPochhammer q q (2 * N) * hbinom
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ _ ↦ by omega⟩
  have hF_lim : ∀ k : ℤ, Tendsto (fun N : ℕ ↦ F N k) atTop (𝓝 (QAnalogue.jacobiTerm a b k)) := by
    intro k
    have hnum := (hP₀.comp h2N).pow 2
    have hden := (hP₀.comp (tendsto_toNat_add_atTop k)).mul (hP₀.comp (tendsto_toNat_sub_atTop k))
    have hquot := (hnum.mul (hden.inv₀ (mul_ne_zero hL₀ hL₀))).mul_const
      (QAnalogue.jacobiTerm a b k)
    have h1 : (L₀ ^ 2 * (L₀ * L₀)⁻¹) * QAnalogue.jacobiTerm a b k =
        QAnalogue.jacobiTerm a b k := by field_simp [hL₀]
    rw [h1] at hquot
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k.natAbs] with N hN
    have hk : k ∈ Finset.Icc (-(N : ℤ)) N := Finset.mem_Icc.mpr (by omega)
    simp only [Function.comp_apply, F, hk, ↓reduceIte, hF_ratio N k hk, div_eq_mul_inv]
  have hF_bound : ∀ᶠ N : ℕ in atTop, ∀ k : ℤ,
      ‖F N k‖ ≤ M₁ ^ 2 * M₂ * M₂ * ‖QAnalogue.jacobiTerm a b k‖ := by
    refine Filter.Eventually.of_forall fun N k ↦ ?_
    dsimp only [F]
    split_ifs with hk
    · rw [hF_ratio N k hk, norm_mul, norm_div, norm_pow, norm_mul, div_eq_mul_inv, mul_inv]
      have h1 := hM₁ (2 * N)
      have h2 := hM₂ ((N : ℤ) + k).toNat
      have h3 := hM₂ ((N : ℤ) - k).toNat
      calc
        ‖QAnalogue.qPochhammer q q (2 * N)‖ ^ 2 *
            (‖QAnalogue.qPochhammer q q ((N : ℤ) + k).toNat‖⁻¹ *
              ‖QAnalogue.qPochhammer q q ((N : ℤ) - k).toNat‖⁻¹) *
            ‖QAnalogue.jacobiTerm a b k‖
          ≤ M₁ ^ 2 * (M₂ * M₂) * ‖QAnalogue.jacobiTerm a b k‖ := by gcongr
        _ = M₁ ^ 2 * M₂ * M₂ * ‖QAnalogue.jacobiTerm a b k‖ := by ring
    · rw [norm_zero]; positivity
  have hrhs_tendsto := tendsto_tsum_of_dominated_convergence
    ((summable_norm_jacobiTerm hq).mul_left (M₁ ^ 2 * M₂ * M₂)) hF_lim hF_bound
  have hm1 := multipliable_one_add_mul_pow_complex a hq
  have hm2 := multipliable_one_add_mul_pow_complex b hq
  have hlhs_tendsto :
      Tendsto (fun N : ℕ ↦ ∑' k : ℤ, F N k) atTop
        (𝓝 (L₀ * (∏' n : ℕ, (1 + a * q ^ n)) * (∏' n : ℕ, (1 + b * q ^ n)))) := by
    have hp12 := (hm1.mul hm2).hasProd.tendsto_prod_nat
    rw [hm1.tprod_mul hm2] at hp12
    rw [mul_assoc]
    refine ((hP₀.comp h2N).mul hp12).congr fun N ↦ ?_
    rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N)]
    · rw [QAnalogue.prod_one_add_mul_one_add_eq_sum_Icc a b N, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by
        simp only [Function.comp_apply, F, hk, ↓reduceIte, q, mul_assoc]
    · intro k hk; simp only [F, hk, ↓reduceIte]
  exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto

/-- Analytic complex Jacobi triple product for `a, b : ℂ` with `‖a * b‖ < 1`. -/
theorem complex_jacobi_triple_product {a b : ℂ} (hq : ‖a * b‖ < 1) :
    (∏' n : ℕ, (1 - (a * b) ^ (n + 1)) * (1 + a * (a * b) ^ n) * (1 + b * (a * b) ^ n)) =
      ∑' k : ℤ, QAnalogue.jacobiTerm a b k := by
  have hm0 := multipliable_one_sub_pow_succ_complex hq
  have hm1 := multipliable_one_add_mul_pow_complex a hq
  have hm2 := multipliable_one_add_mul_pow_complex b hq
  rw [(hm0.mul hm1).tprod_mul hm2, hm0.tprod_mul hm1]
  exact complex_jacobi_triple_product_factored hq

/-! ### 2. Infinite Product Expansions of $\theta_1, \theta_2, \theta_3, \theta_4$ -/

private lemma add_two_mul_div_two_pred (m : ℕ) : m + 2 * (m * (m - 1) / 2) = m ^ 2 := by
  rcases m with _ | d
  · simp
  · rcases Nat.even_mul_pred_self (d + 1) with ⟨k, hk⟩
    simp only [Nat.add_sub_cancel] at hk ⊢
    rw [hk, show (k + k) / 2 = k by omega]; nlinarith

private lemma two_mul_add_two_mul_div_two_pred (m : ℕ) :
    2 * m + 2 * (m * (m - 1) / 2) = m * (m + 1) := by
  linarith [add_two_mul_div_two_pred m]

private lemma one_add_exp_I_mul_one_add_exp_neg_I (w u : ℂ) :
    (1 + w * Complex.exp (Complex.I * u)) * (1 + w * Complex.exp (-(Complex.I * u))) =
      1 + 2 * w * Complex.cos u + w ^ 2 := by
  have hexp : Complex.exp (Complex.I * u) * Complex.exp (-(Complex.I * u)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcos : Complex.exp (Complex.I * u) + Complex.exp (-(Complex.I * u)) =
      2 * Complex.cos u := by
    rw [Complex.cos, show u * Complex.I = Complex.I * u by ring,
      show -u * Complex.I = -(Complex.I * u) by ring]
    ring
  linear_combination w ^ 2 * hexp + w * hcos

private lemma jacobiTerm_theta3_nat (q u : ℂ) (m : ℕ) :
    QAnalogue.jacobiTerm (q * Complex.exp u) (q * Complex.exp (-u)) (m : ℤ) =
      q ^ (m ^ 2) * Complex.exp ((m : ℂ) * u) := by
  rw [QAnalogue.jacobiTerm_eq_mul_pow]
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  have hprod : (q * Complex.exp u) * (q * Complex.exp (-u)) = q ^ 2 := by
    rw [mul_mul_mul_comm, ← sq, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  rw [hprod, mul_pow, ← pow_mul, mul_right_comm, ← pow_add, add_two_mul_div_two_pred,
    ← Complex.exp_nat_mul]

/-- Infinite product expansion of $\theta_3(z, q)$ for `‖q‖ < 1`:
$\theta_3(z, q) = \prod_{n=1}^\infty (1 - q^{2n})(1 + 2q^{2n-1}\cos(2z) + q^{4n-2})$. -/
theorem theta3_eq_tprod (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    theta3 z q =
      ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) *
        (1 + 2 * q ^ (2 * n + 1) * Complex.cos (2 * z) + q ^ (4 * n + 2)) := by
  set a : ℂ := q * Complex.exp (Complex.I * (2 * z))
  set b : ℂ := q * Complex.exp (-(Complex.I * (2 * z)))
  have hab : a * b = q ^ 2 := by
    dsimp only [a, b]
    rw [mul_mul_mul_comm, ← sq, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hq2 : ‖a * b‖ < 1 := by
    rw [hab, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [theta3_apply]
  refine (tsum_congr fun k ↦ ?_).trans
    ((complex_jacobi_triple_product hq2).symm.trans (tprod_congr fun n ↦ ?_))
  · rcases k with m | m
    · rw [Int.ofNat_eq_natCast]
      have hsq : (((m : ℤ) ^ 2).natAbs : ℕ) = m ^ 2 := by zify; rw [abs_of_nonneg (sq_nonneg _)]
      rw [hsq]
      refine Eq.trans ?_ (jacobiTerm_theta3_nat q (Complex.I * (2 * z)) m).symm
      congr 2; push_cast; ring
    · rw [Int.negSucc_eq, show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
        QAnalogue.jacobiTerm_neg]
      have hm := jacobiTerm_theta3_nat q (-(Complex.I * (2 * z))) (m + 1)
      simp only [neg_neg] at hm
      have hsq : (((-((m + 1 : ℕ) : ℤ)) ^ 2).natAbs : ℕ) = (m + 1) ^ 2 := by
        zify; rw [abs_of_nonneg (sq_nonneg _)]; ring
      rw [hsq]; refine Eq.trans ?_ hm.symm; congr 2; push_cast; ring
  · rw [hab, mul_assoc]
    congr 1
    · rw [← pow_mul]
    · have ha_pow : a * (q ^ 2) ^ n = q ^ (2 * n + 1) * Complex.exp (Complex.I * (2 * z)) := by
        dsimp only [a]; rw [← pow_mul, mul_right_comm, ← pow_succ']
      have hb_pow :
          b * (q ^ 2) ^ n = q ^ (2 * n + 1) * Complex.exp (-(Complex.I * (2 * z))) := by
        dsimp only [b]; rw [← pow_mul, mul_right_comm, ← pow_succ']
      rw [ha_pow, hb_pow, one_add_exp_I_mul_one_add_exp_neg_I, ← pow_mul]; ring

/-- Infinite product expansion of $\theta_4(z, q)$ for `‖q‖ < 1`:
$\theta_4(z, q) = \prod_{n=1}^\infty (1 - q^{2n})(1 - 2q^{2n-1}\cos(2z) + q^{4n-2})$. -/
theorem theta4_eq_tprod (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    theta4 z q =
      ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) *
        (1 - 2 * q ^ (2 * n + 1) * Complex.cos (2 * z) + q ^ (4 * n + 2)) := by
  rw [← theta3_add_pi_div_two z q, theta3_eq_tprod (z + Real.pi / 2) hq]
  refine tprod_congr fun n ↦ ?_
  rw [show 2 * (z + (Real.pi : ℂ) / 2) = 2 * z + Real.pi by ring, Complex.cos_add_pi]; ring

private lemma norm_exp_pi_I_tau_lt_one' {τ : ℂ} (hτ : 0 < τ.im) :
    ‖Complex.exp (Real.pi * Complex.I * τ)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hre : (Real.pi * Complex.I * τ).re = -Real.pi * τ.im := by simp [Complex.mul_re]
  rw [hre]; nlinarith [Real.pi_pos]

/-- Lattice-parameter infinite product expansion of $\theta_3(z \mid \tau)$ for `0 < τ.im`. -/
theorem theta3Tau_eq_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3Tau z τ =
      ∏' n : ℕ,
        (1 - (Complex.exp (Real.pi * Complex.I * τ)) ^ (2 * (n + 1))) *
          (1 + 2 * (Complex.exp (Real.pi * Complex.I * τ)) ^ (2 * n + 1) *
            Complex.cos (2 * z) +
            (Complex.exp (Real.pi * Complex.I * τ)) ^ (4 * n + 2)) := by
  rw [theta3Tau_apply]; exact theta3_eq_tprod z (norm_exp_pi_I_tau_lt_one' hτ)

/-- Lattice-parameter infinite product expansion of $\theta_4(z \mid \tau)$ for `0 < τ.im`. -/
theorem theta4Tau_eq_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta4Tau z τ =
      ∏' n : ℕ,
        (1 - (Complex.exp (Real.pi * Complex.I * τ)) ^ (2 * (n + 1))) *
          (1 - 2 * (Complex.exp (Real.pi * Complex.I * τ)) ^ (2 * n + 1) *
            Complex.cos (2 * z) +
            (Complex.exp (Real.pi * Complex.I * τ)) ^ (4 * n + 2)) := by
  rw [theta4Tau_apply]; exact theta4_eq_tprod z (norm_exp_pi_I_tau_lt_one' hτ)

private lemma jacobiTerm_theta2_pos (q z : ℂ) (m : ℕ) :
    Complex.exp (Complex.I * z) *
        QAnalogue.jacobiTerm (q ^ 2 * Complex.exp (Complex.I * (2 * z)))
          (Complex.exp (-(Complex.I * (2 * z)))) (m : ℤ) =
      q ^ (m * (m + 1)) * Complex.exp (Complex.I * (2 * (m : ℂ) + 1) * z) := by
  rw [QAnalogue.jacobiTerm_eq_mul_pow]
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  have hab : (q ^ 2 * Complex.exp (Complex.I * (2 * z))) *
      Complex.exp (-(Complex.I * (2 * z))) = q ^ 2 := by
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  rw [hab, mul_pow, ← pow_mul, ← pow_mul, mul_right_comm (q ^ (2 * m)),
    ← pow_add, two_mul_add_two_mul_div_two_pred, ← Complex.exp_nat_mul,
    mul_left_comm (Complex.exp (Complex.I * z)), ← Complex.exp_add]
  congr 2; ring

private lemma jacobiTerm_theta2_neg (q z : ℂ) (m : ℕ) :
    Complex.exp (Complex.I * z) *
        QAnalogue.jacobiTerm (q ^ 2 * Complex.exp (Complex.I * (2 * z)))
          (Complex.exp (-(Complex.I * (2 * z)))) (-((m + 1 : ℕ) : ℤ)) =
      q ^ ((m + 1) * m) *
        Complex.exp (Complex.I * (2 * ((-((m + 1 : ℕ) : ℤ)) : ℂ) + 1) * z) := by
  rw [QAnalogue.jacobiTerm_neg, QAnalogue.jacobiTerm_eq_mul_pow]
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  have hba : Complex.exp (-(Complex.I * (2 * z))) *
      (q ^ 2 * Complex.exp (Complex.I * (2 * z))) = q ^ 2 := by
    rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have heven : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
    rcases Nat.even_mul_pred_self (m + 1) with ⟨d, hd⟩
    simp only [Nat.add_sub_cancel] at hd; omega
  rw [hba, ← pow_mul, Nat.add_sub_cancel, heven,
    mul_comm (Complex.exp (-(Complex.I * (2 * z))) ^ (m + 1)),
    mul_left_comm (Complex.exp (Complex.I * z)), ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma tprod_eq_zero_mul_shift {g : ℕ → ℂ} (hg : Multipliable g)
    (hg1 : Multipliable fun n : ℕ ↦ g (n + 1)) :
    (∏' n : ℕ, g n) = g 0 * ∏' n : ℕ, g (n + 1) := by
  have h1 := hg.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  have h2 := hg1.hasProd.tendsto_prod_nat.const_mul (g 0)
  refine tendsto_nhds_unique h1 (h2.congr fun N ↦ ?_)
  simp only [Function.comp_apply]; rw [Finset.prod_range_succ', mul_comm]

private lemma tsum_theta2_core_eq_tprod (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℤ, q ^ (n * (n + 1)).natAbs *
      Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * z)) =
      2 * Complex.cos z *
        ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) *
          (1 + 2 * q ^ (2 * (n + 1)) * Complex.cos (2 * z) + q ^ (4 * (n + 1))) := by
  set u : ℂ := Complex.I * (2 * z)
  set a : ℂ := q ^ 2 * Complex.exp u
  set b : ℂ := Complex.exp (-u)
  have hab : a * b = q ^ 2 := by
    dsimp only [a, b]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq2' : ‖a * b‖ < 1 := by rwa [hab]
  have hsum :
      (∑' n : ℤ, q ^ (n * (n + 1)).natAbs *
        Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * z)) =
        Complex.exp (Complex.I * z) * ∑' k : ℤ, QAnalogue.jacobiTerm a b k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rcases k with m | m
    · rw [Int.ofNat_eq_natCast]
      have hnat : (((m : ℤ) * ((m : ℤ) + 1)).natAbs : ℕ) = m * (m + 1) := by
        zify; rw [abs_of_nonneg (by positivity)]
      rw [hnat, Int.cast_natCast]; dsimp only [a, b, u]; exact (jacobiTerm_theta2_pos q z m).symm
    · rw [Int.negSucc_eq, show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring]
      have hnat : (((-((m + 1 : ℕ) : ℤ)) * ((-((m + 1 : ℕ) : ℤ)) + 1)).natAbs : ℕ) =
          (m + 1) * m := by
        zify
        rw [show (-((m : ℤ) + 1)) * (-((m : ℤ) + 1) + 1) = ((m : ℤ) + 1) * m by ring,
          abs_of_nonneg (by positivity)]
      rw [hnat, Int.cast_neg]; dsimp only [a, b, u]; exact (jacobiTerm_theta2_neg q z m).symm
  rw [hsum, ← complex_jacobi_triple_product_factored hq2', hab]
  have hm0 := multipliable_one_sub_pow_succ_complex hq2
  have hm1 := multipliable_one_add_mul_pow_complex a hq2
  have hm2 := multipliable_one_add_mul_pow_complex b hq2
  have hm2_shift : Multipliable fun n : ℕ ↦ 1 + b * (q ^ 2) ^ (n + 1) :=
    (multipliable_one_add_mul_pow_complex (b * q ^ 2) hq2).congr fun n ↦ by
      rw [mul_assoc, ← pow_succ']
  have htprod2 :
      (∏' n : ℕ, (1 + b * (q ^ 2) ^ n)) = (1 + b) * ∏' n : ℕ, (1 + b * (q ^ 2) ^ (n + 1)) := by
    simpa [pow_zero, mul_one] using tprod_eq_zero_mul_shift hm2 hm2_shift
  have hcos_z : Complex.exp (Complex.I * z) * (1 + b) = 2 * Complex.cos z := by
    dsimp only [b, u]
    rw [mul_add, mul_one, ← Complex.exp_add,
      show Complex.I * z + -(Complex.I * (2 * z)) = -(Complex.I * z) by ring,
      Complex.cos, show z * Complex.I = Complex.I * z by ring,
      show -z * Complex.I = -(Complex.I * z) by ring]
    ring
  rw [htprod2, show Complex.exp (Complex.I * z) *
      ((∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) * (∏' n : ℕ, (1 + a * (q ^ 2) ^ n)) *
        ((1 + b) * ∏' n : ℕ, (1 + b * (q ^ 2) ^ (n + 1)))) =
      (Complex.exp (Complex.I * z) * (1 + b)) *
        (((∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) * (∏' n : ℕ, (1 + a * (q ^ 2) ^ n))) *
          ∏' n : ℕ, (1 + b * (q ^ 2) ^ (n + 1))) by ring,
    hcos_z, ← hm0.tprod_mul hm1, ← (hm0.mul hm1).tprod_mul hm2_shift]
  congr 1
  refine tprod_congr fun n ↦ ?_
  rw [mul_assoc]
  congr 1
  · rw [← pow_mul]
  · have ha_n : a * (q ^ 2) ^ n = q ^ (2 * (n + 1)) * Complex.exp u := by
      dsimp only [a]; rw [mul_right_comm, ← pow_succ', ← pow_mul]
    have hb_n : b * (q ^ 2) ^ (n + 1) = q ^ (2 * (n + 1)) * Complex.exp (-u) := by
      dsimp only [b]; rw [mul_comm, ← pow_mul]
    rw [ha_n, hb_n]; dsimp only [u]; rw [one_add_exp_I_mul_one_add_exp_neg_I, ← pow_mul]; ring

private lemma int_mul_add_one_nonneg' (n : ℤ) : 0 ≤ n * (n + 1) := by
  rcases le_total 0 n with hn | hn
  · positivity
  · rcases (by omega : n + 1 ≤ 0 ∨ n = 0) with h1 | rfl
    · exact mul_nonneg_of_nonpos_of_nonpos hn h1
    · simp

private lemma natAbs_mul_add_one_cast_complex (n : ℤ) :
    ((n * (n + 1)).natAbs : ℂ) = (n : ℂ) * ((n : ℂ) + 1) := by
  simpa using congrArg (Int.cast (R := ℂ)) (Int.natAbs_of_nonneg (int_mul_add_one_nonneg' n))

private lemma cpow_add_half_sq' (q : ℂ) (n : ℤ) :
    q ^ (((n : ℂ) + 1 / 2) ^ 2) = q ^ (1 / 4 : ℂ) * q ^ (n * (n + 1)).natAbs := by
  by_cases hq : q = 0
  · subst hq
    have h1 : (((n : ℂ) + 1 / 2) ^ 2) ≠ 0 := by
      refine pow_ne_zero 2 fun h ↦ ?_
      have hre : (n : ℝ) + 1 / 2 = 0 := by simpa using congrArg Complex.re h
      have hz : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : 2 * (n : ℝ) + 1 = 0)
      omega
    rw [Complex.zero_cpow h1, Complex.zero_cpow (by norm_num), zero_mul]
  · rw [show ((n : ℂ) + 1 / 2) ^ 2 = (1 / 4 : ℂ) + ((n * (n + 1)).natAbs : ℂ) by
      rw [natAbs_mul_add_one_cast_complex]; ring, Complex.cpow_add _ _ hq, Complex.cpow_natCast]

private lemma exp_shift_sub_pi_div_two (n : ℤ) (z : ℂ) :
    Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * (z - Real.pi / 2)) =
      (-Complex.I) * (-1 : ℂ) ^ n * Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * z) := by
  rw [show Complex.I * (2 * (n : ℂ) + 1) * (z - Real.pi / 2) =
      ((-n : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) + -((Real.pi / 2 : ℂ) * Complex.I) +
        Complex.I * (2 * (n : ℂ) + 1) * z by push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg,
    ← inv_zpow, inv_neg, inv_one, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  ring

/-- Infinite product expansion of $\theta_2(z, q)$ for `‖q‖ < 1`:
$\theta_2(z, q) = 2 q^{1/4} \cos z \prod_{n=1}^\infty (1 - q^{2n})
(1 + 2 q^{2n} \cos(2z) + q^{4n})$. -/
theorem theta2_eq_tprod (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    theta2 z q =
      2 * q ^ (1 / 4 : ℂ) * Complex.cos z *
        ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) *
          (1 + 2 * q ^ (2 * (n + 1)) * Complex.cos (2 * z) + q ^ (4 * (n + 1))) := by
  have heq : theta2 z q = q ^ (1 / 4 : ℂ) * ∑' n : ℤ, q ^ (n * (n + 1)).natAbs *
      Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * z) := by
    rw [theta2_apply, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [cpow_add_half_sq', mul_assoc]
  rw [heq, tsum_theta2_core_eq_tprod z hq]; ring

/-- Lattice-parameter infinite product expansion of $\theta_2(z \mid \tau)$ for `0 < τ.im`. -/
theorem theta2Tau_eq_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2Tau z τ =
      2 * Complex.exp (Real.pi * Complex.I * τ / 4) * Complex.cos z *
        ∏' n : ℕ, (1 - (Complex.exp (Real.pi * Complex.I * τ)) ^ (2 * (n + 1))) *
          (1 + 2 * (Complex.exp (Real.pi * Complex.I * τ)) ^ (2 * (n + 1)) * Complex.cos (2 * z) +
            (Complex.exp (Real.pi * Complex.I * τ)) ^ (4 * (n + 1))) := by
  set q : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  have heq : theta2Tau z τ = Complex.exp (Real.pi * Complex.I * τ / 4) *
      ∑' n : ℤ, q ^ (n * (n + 1)).natAbs * Complex.exp (Complex.I * (2 * (n : ℂ) + 1) * z) := by
    rw [theta2Tau_apply]
    congr 1; refine tsum_congr fun n ↦ ?_
    dsimp only [q]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, natAbs_mul_add_one_cast_complex]
    congr 1; push_cast; ring
  rw [heq, tsum_theta2_core_eq_tprod z (norm_exp_pi_I_tau_lt_one' hτ)]; ring

private lemma theta1_eq_theta2_sub_pi_div_two (z q : ℂ) :
    theta1 z q = theta2 (z - Real.pi / 2) q := by
  rw [theta1_apply, theta2_apply]
  refine tsum_congr fun n ↦ ?_
  have hneg1 : (-1 : ℂ) ^ ((n : ℂ) - 1 / 2) = (-1 : ℂ) ^ n * (-Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
      show (Real.pi : ℂ) * Complex.I * ((n : ℂ) - 1 / 2) =
        (n : ℂ) * ((Real.pi : ℂ) * Complex.I) + -((Real.pi / 2 : ℂ) * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]
  rw [hneg1, exp_shift_sub_pi_div_two]; ring

private lemma theta1Tau_eq_theta2Tau_sub_pi_div_two (z τ : ℂ) :
    theta1Tau z τ = theta2Tau (z - Real.pi / 2) τ := by
  rw [theta1Tau_apply, theta2Tau_apply, mul_assoc (-Complex.I), ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.exp_add, Complex.exp_add, exp_shift_sub_pi_div_two]; ring

private lemma cos_sub_pi_div_two' (z : ℂ) : Complex.cos (z - Real.pi / 2) = Complex.sin z := by
  rw [show z - (Real.pi : ℂ) / 2 = -(Real.pi / 2 - z) by ring, Complex.cos_neg,
    Complex.cos_pi_div_two_sub]

private lemma cos_two_mul_sub_pi_div_two (z : ℂ) :
    Complex.cos (2 * (z - Real.pi / 2)) = -Complex.cos (2 * z) := by
  rw [show 2 * (z - (Real.pi : ℂ) / 2) = 2 * z - Real.pi by ring, Complex.cos_sub_pi]

/-- Infinite product expansion of $\theta_1(z, q)$ for `‖q‖ < 1`:
$\theta_1(z, q) = 2 q^{1/4} \sin z \prod_{n=1}^\infty (1 - q^{2n})
(1 - 2 q^{2n} \cos(2z) + q^{4n})$. -/
theorem theta1_eq_tprod (z : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    theta1 z q =
      2 * q ^ (1 / 4 : ℂ) * Complex.sin z *
        ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) *
          (1 - 2 * q ^ (2 * (n + 1)) * Complex.cos (2 * z) + q ^ (4 * (n + 1))) := by
  rw [theta1_eq_theta2_sub_pi_div_two, theta2_eq_tprod _ hq, cos_sub_pi_div_two',
    cos_two_mul_sub_pi_div_two]
  exact congrArg _ (tprod_congr fun n ↦ by ring)

/-- Lattice-parameter infinite product expansion of $\theta_1(z \mid \tau)$ for `0 < τ.im`. -/
theorem theta1Tau_eq_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1Tau z τ =
      2 * Complex.exp (Real.pi * Complex.I * τ / 4) * Complex.sin z *
        ∏' n : ℕ, (1 - (Complex.exp (Real.pi * Complex.I * τ)) ^ (2 * (n + 1))) *
          (1 - 2 * (Complex.exp (Real.pi * Complex.I * τ)) ^ (2 * (n + 1)) * Complex.cos (2 * z) +
            (Complex.exp (Real.pi * Complex.I * τ)) ^ (4 * (n + 1))) := by
  rw [theta1Tau_eq_theta2Tau_sub_pi_div_two, theta2Tau_eq_tprod _ hτ, cos_sub_pi_div_two',
    cos_two_mul_sub_pi_div_two]
  exact congrArg _ (tprod_congr fun n ↦ by ring)

/-! ### 3. Quotient Product for $\theta_4(0, q)$ and Non-Vanishing of Theta Constants -/

/-- Quotient infinite product for $\theta_4(0, q)$ when `‖q‖ < 1`:
$\theta_4(0, q) = \prod_{n=1}^\infty (1 - q^n) / (1 + q^n)$. -/
theorem theta4_zero_eq_tprod_div {q : ℂ} (hq : ‖q‖ < 1) :
    theta4 0 q = ∏' n : ℕ, (1 - q ^ (n + 1)) / (1 + q ^ (n + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hm_sq := multipliable_one_sub_pow_succ_complex hq2
  have hm_odd := TauCeti.multipliable_one_sub_pow_odd hq
  have hm_sub := multipliable_one_sub_pow_succ_complex hq
  have hm_add := TauCeti.multipliable_one_add_pow hq
  have h0 : theta4 0 q =
      (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) *
        ((∏' n : ℕ, (1 - q ^ (2 * n + 1))) * ∏' n : ℕ, (1 - q ^ (2 * n + 1))) := by
    rw [theta4_eq_tprod 0 hq, ← hm_odd.tprod_mul hm_odd, ← hm_sq.tprod_mul (hm_odd.mul hm_odd)]
    exact tprod_congr fun n ↦ by rw [mul_zero, Complex.cos_zero, ← pow_mul]; ring
  have heuler := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq
  have hsq_eq := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow hq
  have hadd_ne : (∏' n : ℕ, (1 + q ^ (n + 1))) ≠ 0 := left_ne_zero_of_mul_eq_one heuler
  rw [h0, ← hsq_eq, hm_sub.tprod_div₀ hm_add hadd_ne, eq_div_iff hadd_ne]
  calc
    (∏' n : ℕ, (1 + q ^ (n + 1))) * (∏' n : ℕ, (1 - q ^ (n + 1))) *
        ((∏' n : ℕ, (1 - q ^ (2 * n + 1))) * ∏' n : ℕ, (1 - q ^ (2 * n + 1))) *
        ∏' n : ℕ, (1 + q ^ (n + 1))
      = (∏' n : ℕ, (1 - q ^ (n + 1))) *
          ((∏' n : ℕ, (1 + q ^ (n + 1))) * ∏' n : ℕ, (1 - q ^ (2 * n + 1))) ^ 2 := by ring
    _ = ∏' n : ℕ, (1 - q ^ (n + 1)) := by rw [heuler]; ring

/-- Real positive-imaginary-axis quotient product for $\theta_4(0, e^{-\pi c})$ when `0 < c`. -/
theorem theta4Real_eq_tprod_div {c : ℝ} (hc : 0 < c) :
    theta4Real c =
      ∏' n : ℕ,
        (1 - Real.exp (-Real.pi * c) ^ (n + 1)) / (1 + Real.exp (-Real.pi * c) ^ (n + 1)) := by
  set r : ℝ := Real.exp (-Real.pi * c)
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hm_sub : Multipliable fun n : ℕ ↦ 1 - r ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hr1 (1 : ℝ)
  have hm_add := TauCeti.multipliable_one_add_pow hr1
  have hadd_ne : (∏' n : ℕ, (1 + r ^ (n + 1))) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hr1)
  have hm_div := hm_sub.div₀ hm_add hadd_ne
  apply Complex.ofReal_injective
  have hq : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real]; exact hr1
  have hr_eq : theta4 0 (Real.exp (-Real.pi * c)) = theta4 0 (r : ℂ) := rfl
  rw [ofReal_theta4Real c, hr_eq, theta4_zero_eq_tprod_div hq]
  have hmap :=
    (hm_div.hasProd.map (Complex.ofRealHom : ℝ →+* ℂ) Complex.continuous_ofReal).tprod_eq
  refine (tprod_congr fun n ↦ ?_).trans hmap
  simp only [Function.comp_apply, map_div₀, map_sub, map_add, map_one, map_pow,
    Complex.ofRealHom_eq_coe]

/-- Non-vanishing $\theta_4(0, q) \neq 0$ on the open unit disk `‖q‖ < 1`. -/
theorem theta4_zero_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : theta4 0 q ≠ 0 := by
  have hm_sub := multipliable_one_sub_pow_succ_complex hq
  have hm_add := TauCeti.multipliable_one_add_pow hq
  have hadd_ne : (∏' n : ℕ, (1 + q ^ (n + 1))) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq)
  rw [theta4_zero_eq_tprod_div hq, hm_sub.tprod_div₀ hm_add hadd_ne]
  exact div_ne_zero (TauCeti.tprod_one_sub_pow_ne_zero hq) hadd_ne

/-- Non-vanishing $\theta_3(0, q) \neq 0$ on the open unit disk `‖q‖ < 1`. -/
theorem theta3_zero_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : theta3 0 q ≠ 0 := by
  have hneg : ‖-q‖ < 1 := by simpa using hq
  have h34 : theta3 0 q = theta4 0 (-q) := by
    rw [theta3_eq_tprod 0 hq, theta4_eq_tprod 0 hneg]
    refine tprod_congr fun n ↦ ?_
    have heven1 : (-q) ^ (2 * (n + 1)) = q ^ (2 * (n + 1)) := by rw [pow_mul, neg_sq, ← pow_mul]
    have heven2 : (-q) ^ (4 * n + 2) = q ^ (4 * n + 2) := by
      rw [show 4 * n + 2 = 2 * (2 * n + 1) by ring, pow_mul, neg_sq, ← pow_mul]
    rw [heven1, heven2, Odd.neg_pow ⟨n, rfl⟩ q, mul_zero, Complex.cos_zero]; ring
  rw [h34]; exact theta4_zero_ne_zero hneg

/-- Non-vanishing $\theta_3(0 \mid \tau) \neq 0$ on the upper half-plane `0 < τ.im`. -/
theorem theta3Tau_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : theta3Tau 0 τ ≠ 0 := by
  rw [theta3Tau_apply]; exact theta3_zero_ne_zero (norm_exp_pi_I_tau_lt_one' hτ)

/-- Non-vanishing $\theta_4(0 \mid \tau) \neq 0$ on the upper half-plane `0 < τ.im`. -/
theorem theta4Tau_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : theta4Tau 0 τ ≠ 0 := by
  rw [theta4Tau_apply]; exact theta4_zero_ne_zero (norm_exp_pi_I_tau_lt_one' hτ)

private lemma tprod_theta2_zero_factor_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (2 * (n + 1))) *
      (1 + 2 * q ^ (2 * (n + 1)) * Complex.cos (2 * 0) + q ^ (4 * (n + 1)))) ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hm_sq := multipliable_one_sub_pow_succ_complex hq2
  have hm_add := TauCeti.multipliable_one_add_pow hq2
  have hadd_ne : (∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1))) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq2)
  have heq :
      (∏' n : ℕ, (1 - q ^ (2 * (n + 1))) *
        (1 + 2 * q ^ (2 * (n + 1)) * Complex.cos (2 * 0) + q ^ (4 * (n + 1)))) =
      (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) *
        ((∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1))) * ∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1))) := by
    rw [← hm_add.tprod_mul hm_add, ← hm_sq.tprod_mul (hm_add.mul hm_add)]
    exact tprod_congr fun n ↦ by rw [mul_zero, Complex.cos_zero, ← pow_mul]; ring
  rw [heq]
  exact mul_ne_zero (TauCeti.tprod_one_sub_pow_ne_zero hq2) (mul_ne_zero hadd_ne hadd_ne)

/-- Non-vanishing $\theta_2(0, q) \neq 0$ for `q ≠ 0` and `‖q‖ < 1`. -/
theorem theta2_zero_ne_zero {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : theta2 0 q ≠ 0 := by
  have hquarter : q ^ (1 / 4 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hq0]; exact Complex.exp_ne_zero _
  rw [theta2_eq_tprod 0 hq, Complex.cos_zero, mul_one]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hquarter) (tprod_theta2_zero_factor_ne_zero hq)

/-- Non-vanishing $\theta_2(0 \mid \tau) \neq 0$ on the upper half-plane `0 < τ.im`. -/
theorem theta2Tau_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : theta2Tau 0 τ ≠ 0 := by
  rw [theta2Tau_eq_tprod 0 hτ, Complex.cos_zero, mul_one]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
    (tprod_theta2_zero_factor_ne_zero (norm_exp_pi_I_tau_lt_one' hτ))

/-! ### 4. Normalized Cosine and Hyperbolic Cosine Infinite Products -/

private lemma quadratic_exp_eq_four_mul_cos_mul_cos (α z : ℂ) :
    1 + 2 * Complex.exp (2 * Complex.I * α) * Complex.cos (2 * z) +
      Complex.exp (4 * Complex.I * α) =
    4 * Complex.exp (2 * Complex.I * α) * (Complex.cos (α + z) * Complex.cos (α - z)) := by
  have hf : ∀ w : ℂ, 2 * Complex.exp (Complex.I * α) * Complex.cos (α + w) =
      Complex.exp (2 * Complex.I * α + Complex.I * w) + Complex.exp (-(Complex.I * w)) :=
    fun w ↦ by
    rw [Complex.cos, show 2 * Complex.exp (Complex.I * α) *
        ((Complex.exp ((α + w) * Complex.I) + Complex.exp (-(α + w) * Complex.I)) / 2) =
        Complex.exp (Complex.I * α) * Complex.exp ((α + w) * Complex.I) +
          Complex.exp (Complex.I * α) * Complex.exp (-(α + w) * Complex.I) by ring,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> ring
  have h2 := hf (-z)
  rw [mul_neg, neg_neg] at h2
  simp only [← sub_eq_add_neg] at h2
  have hprod : 4 * Complex.exp (2 * Complex.I * α) * (Complex.cos (α + z) * Complex.cos (α - z)) =
      (2 * Complex.exp (Complex.I * α) * Complex.cos (α + z)) *
        (2 * Complex.exp (Complex.I * α) * Complex.cos (α - z)) := by
    rw [show 2 * Complex.I * α = Complex.I * α + Complex.I * α by ring, Complex.exp_add]; ring
  rw [hprod, hf z, h2, add_mul, mul_add, mul_add]
  have he1 : Complex.exp (2 * Complex.I * α + Complex.I * z) *
      Complex.exp (2 * Complex.I * α - Complex.I * z) = Complex.exp (4 * Complex.I * α) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp (2 * Complex.I * α + Complex.I * z) * Complex.exp (Complex.I * z) =
      Complex.exp (2 * Complex.I * α) * Complex.exp (2 * Complex.I * z) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have he3 : Complex.exp (-(Complex.I * z)) * Complex.exp (2 * Complex.I * α - Complex.I * z) =
      Complex.exp (2 * Complex.I * α) * Complex.exp (-(2 * Complex.I * z)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have he4 : Complex.exp (-(Complex.I * z)) * Complex.exp (Complex.I * z) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hcos2z : Complex.exp (2 * Complex.I * z) + Complex.exp (-(2 * Complex.I * z)) =
      2 * Complex.cos (2 * z) := by
    rw [Complex.cos, show 2 * z * Complex.I = 2 * Complex.I * z by ring,
      show -(2 * z) * Complex.I = -(2 * Complex.I * z) by ring]; ring
  rw [he1, he2, he3, he4]; linear_combination -Complex.exp (2 * Complex.I * α) * hcos2z

private lemma quadratic_exp_div_sq_eq_cos_mul_cos_div_sq (α z : ℂ) :
    (1 + 2 * Complex.exp (2 * Complex.I * α) * Complex.cos (2 * z) +
        Complex.exp (4 * Complex.I * α)) /
      (1 + Complex.exp (2 * Complex.I * α)) ^ 2 =
    (Complex.cos (α + z) * Complex.cos (α - z)) / Complex.cos α ^ 2 := by
  have h0 := quadratic_exp_eq_four_mul_cos_mul_cos α 0
  rw [mul_zero, Complex.cos_zero, add_zero, sub_zero, ← sq (Complex.cos α)] at h0
  have hden : (1 + Complex.exp (2 * Complex.I * α)) ^ 2 =
      4 * Complex.exp (2 * Complex.I * α) * Complex.cos α ^ 2 := by
    rw [show (1 + Complex.exp (2 * Complex.I * α)) ^ 2 =
      1 + 2 * Complex.exp (2 * Complex.I * α) * 1 + Complex.exp (4 * Complex.I * α) by
      rw [show 4 * Complex.I * α = 2 * Complex.I * α + 2 * Complex.I * α by ring,
        Complex.exp_add]; ring]
    exact h0
  rw [quadratic_exp_eq_four_mul_cos_mul_cos α z, hden,
    mul_div_mul_left _ _ (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))]

private lemma multipliable_quadratic_cos (w z : ℂ) {r : ℂ} (hr : ‖r‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 + 2 * (w * r ^ n) * Complex.cos (2 * z) + (w * r ^ n) ^ 2 := by
  have hm_a := multipliable_one_add_mul_pow_complex (w * Complex.exp (Complex.I * (2 * z))) hr
  have hm_b := multipliable_one_add_mul_pow_complex (w * Complex.exp (-(Complex.I * (2 * z)))) hr
  refine (hm_a.mul hm_b).congr fun n ↦ ?_
  rw [mul_right_comm w _ (r ^ n), mul_right_comm w _ (r ^ n),
    one_add_exp_I_mul_one_add_exp_neg_I]

private lemma tprod_sq_ne_zero {f : ℕ → ℂ} (hf : Multipliable f) (hne : (∏' n : ℕ, f n) ≠ 0) :
    (∏' n : ℕ, f n ^ 2) ≠ 0 := by
  rw [(hf.tprod_mul hf).symm.trans (tprod_congr fun n ↦ (sq (f n)).symm) |>.symm]
  exact mul_ne_zero hne hne

private lemma tprod_quadratic_cos_div (z : ℂ) {w r : ℂ} (hr : ‖r‖ < 1)
    (hne : (∏' n : ℕ, (1 + w * r ^ n)) ≠ 0) :
    (∏' n : ℕ, (1 - r ^ (n + 1)) *
        (1 + 2 * (w * r ^ n) * Complex.cos (2 * z) + (w * r ^ n) ^ 2)) /
      (∏' n : ℕ, (1 - r ^ (n + 1)) *
        (1 + 2 * (w * r ^ n) * Complex.cos (2 * 0) + (w * r ^ n) ^ 2)) =
      ∏' n : ℕ, (1 + 2 * (w * r ^ n) * Complex.cos (2 * z) + (w * r ^ n) ^ 2) /
        (1 + w * r ^ n) ^ 2 := by
  have hm_r := multipliable_one_sub_pow_succ_complex hr
  have hm_num := multipliable_quadratic_cos w z hr
  have hm_add := multipliable_one_add_mul_pow_complex w hr
  have hm_den : Multipliable fun n : ℕ ↦ (1 + w * r ^ n) ^ 2 :=
    (hm_add.mul hm_add).congr fun n ↦ (sq _).symm
  have h0 : (∏' n : ℕ, (1 - r ^ (n + 1)) *
      (1 + 2 * (w * r ^ n) * Complex.cos (2 * 0) + (w * r ^ n) ^ 2)) =
      (∏' n : ℕ, (1 - r ^ (n + 1))) * ∏' n : ℕ, (1 + w * r ^ n) ^ 2 := by
    rw [← hm_r.tprod_mul hm_den]
    exact tprod_congr fun n ↦ by rw [mul_zero, Complex.cos_zero]; ring
  rw [hm_r.tprod_mul hm_num, h0, mul_div_mul_left _ _ (TauCeti.tprod_one_sub_pow_ne_zero hr),
    ← hm_num.tprod_div₀ hm_den (tprod_sq_ne_zero hm_add hne)]

/-- Normalized cosine infinite product for $\theta_3(z \mid \tau) / \theta_3(0 \mid \tau)$ on the
upper half-plane `0 < τ.im`. -/
theorem theta3Tau_div_theta3Tau_zero_eq_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta3Tau z τ / theta3Tau 0 τ =
      ∏' n : ℕ,
        (Complex.cos (((n : ℂ) + 1 / 2) * Real.pi * τ + z) *
          Complex.cos (((n : ℂ) + 1 / 2) * Real.pi * τ - z)) /
          Complex.cos (((n : ℂ) + 1 / 2) * Real.pi * τ) ^ 2 := by
  set q : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  have hq : ‖q‖ < 1 := norm_exp_pi_I_tau_lt_one' hτ
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hrew : ∀ w : ℂ, theta3Tau w τ =
      ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) *
        (1 + 2 * (q * (q ^ 2) ^ n) * Complex.cos (2 * w) + (q * (q ^ 2) ^ n) ^ 2) := fun w ↦ by
    rw [theta3Tau_eq_tprod w hτ]
    refine tprod_congr fun n ↦ ?_
    have hpow : q * (q ^ 2) ^ n = q ^ (2 * n + 1) := by rw [← pow_mul, ← pow_succ']
    dsimp only [q] at hpow ⊢
    rw [hpow, ← pow_mul, ← pow_mul, show (2 * n + 1) * 2 = 4 * n + 2 by omega]
  have hne : (∏' n : ℕ, (1 + q * (q ^ 2) ^ n)) ≠ 0 := by
    have hcongr : (∏' n : ℕ, (1 + q * (q ^ 2) ^ n)) = ∏' n : ℕ, (1 + q ^ (2 * n + 1)) :=
      tprod_congr fun n ↦ by rw [← pow_mul, ← pow_succ']
    rw [hcongr]
    exact right_ne_zero_of_mul
      ((TauCeti.tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd hq).symm ▸
        TauCeti.tprod_one_sub_pow_odd_ne_zero hq2)
  rw [hrew z, hrew 0, tprod_quadratic_cos_div z hq2 hne]
  refine tprod_congr fun n ↦ ?_
  set α : ℂ := ((n : ℂ) + 1 / 2) * Real.pi * τ
  have hq_odd : q * (q ^ 2) ^ n = Complex.exp (2 * Complex.I * α) := by
    rw [← pow_mul, ← pow_succ']; dsimp only [q, α]
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hq_odd, sq (Complex.exp (2 * Complex.I * α)), ← Complex.exp_add,
    show 2 * Complex.I * α + 2 * Complex.I * α = 4 * Complex.I * α by ring]
  exact quadratic_exp_div_sq_eq_cos_mul_cos_div_sq α z

/-- Normalized cosine infinite product for $\theta_2(z \mid \tau) / \theta_2(0 \mid \tau)$ on the
upper half-plane `0 < τ.im`. -/
theorem theta2Tau_div_theta2Tau_zero_eq_tprod (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta2Tau z τ / theta2Tau 0 τ =
      Complex.cos z *
        ∏' n : ℕ, (Complex.cos (((n + 1 : ℕ) : ℂ) * Real.pi * τ + z) *
          Complex.cos (((n + 1 : ℕ) : ℂ) * Real.pi * τ - z)) /
          Complex.cos (((n + 1 : ℕ) : ℂ) * Real.pi * τ) ^ 2 := by
  set q : ℂ := Complex.exp (Real.pi * Complex.I * τ)
  have hq : ‖q‖ < 1 := norm_exp_pi_I_tau_lt_one' hτ
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hrew : ∀ w : ℂ, theta2Tau w τ =
      (2 * Complex.exp (Real.pi * Complex.I * τ / 4)) *
        (Complex.cos w * ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) *
          (1 + 2 * (q ^ 2 * (q ^ 2) ^ n) * Complex.cos (2 * w) + (q ^ 2 * (q ^ 2) ^ n) ^ 2)) :=
    fun w ↦ by
      rw [theta2Tau_eq_tprod w hτ, mul_assoc]
      congr 2; refine tprod_congr fun n ↦ ?_
      have hpow : q ^ 2 * (q ^ 2) ^ n = q ^ (2 * (n + 1)) := by rw [← pow_succ', ← pow_mul]
      dsimp only [q] at hpow ⊢
      rw [hpow, ← pow_mul, ← pow_mul, show (2 * (n + 1)) * 2 = 4 * (n + 1) by omega]
  have hne : (∏' n : ℕ, (1 + q ^ 2 * (q ^ 2) ^ n)) ≠ 0 := by
    have hcongr : (∏' n : ℕ, (1 + q ^ 2 * (q ^ 2) ^ n)) = ∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1)) :=
      tprod_congr fun n ↦ by rw [← pow_succ']
    rw [hcongr]
    exact left_ne_zero_of_mul_eq_one (TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq2)
  have hC : 2 * Complex.exp (Real.pi * Complex.I * τ / 4) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  rw [hrew z, hrew 0, Complex.cos_zero, one_mul, mul_div_mul_left _ _ hC, mul_div_assoc,
    tprod_quadratic_cos_div z hq2 hne]
  congr 1; refine tprod_congr fun n ↦ ?_
  set α : ℂ := ((n + 1 : ℕ) : ℂ) * Real.pi * τ
  have hq_even : q ^ 2 * (q ^ 2) ^ n = Complex.exp (2 * Complex.I * α) := by
    rw [← pow_succ', ← pow_mul]; dsimp only [q, α]
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hq_even, sq (Complex.exp (2 * Complex.I * α)), ← Complex.exp_add,
    show 2 * Complex.I * α + 2 * Complex.I * α = 4 * Complex.I * α by ring]
  exact quadratic_exp_div_sq_eq_cos_mul_cos_div_sq α z

private lemma cos_I_mul_eq_cosh (u : ℂ) : Complex.cos (Complex.I * u) = Complex.cosh u := by
  rw [mul_comm, Complex.cos_mul_I]

private lemma div_two_mul_I (z : ℂ) : z / (2 * Complex.I) = -(Complex.I * (z / 2)) := by
  field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring

private lemma exp_pi_I_mul_I_real (c : ℝ) :
    Complex.exp (Real.pi * Complex.I * (Complex.I * c)) = (Real.exp (-Real.pi * c) : ℂ) := by
  rw [Complex.ofReal_exp]; congr 1
  rw [show (Real.pi : ℂ) * Complex.I * (Complex.I * c) =
    (Real.pi : ℂ) * (Complex.I ^ 2) * c by ring, Complex.I_sq]
  push_cast; ring

private lemma cos_imag_axis_factor (s z : ℂ) (c : ℝ) :
    (Complex.cos (s * Real.pi * (Complex.I * c) + z / (2 * Complex.I)) *
      Complex.cos (s * Real.pi * (Complex.I * c) - z / (2 * Complex.I))) /
      Complex.cos (s * Real.pi * (Complex.I * c)) ^ 2 =
    (Complex.cosh (s * Real.pi * c + z / 2) * Complex.cosh (s * Real.pi * c - z / 2)) /
      Complex.cosh (s * Real.pi * c) ^ 2 := by
  rw [div_two_mul_I, show s * Real.pi * (Complex.I * c) + -(Complex.I * (z / 2)) =
      Complex.I * (s * Real.pi * c - z / 2) by ring,
    show s * Real.pi * (Complex.I * c) - -(Complex.I * (z / 2)) =
      Complex.I * (s * Real.pi * c + z / 2) by ring,
    show s * Real.pi * (Complex.I * c) = Complex.I * (s * Real.pi * c) by ring,
    cos_I_mul_eq_cosh, cos_I_mul_eq_cosh, cos_I_mul_eq_cosh, mul_comm]

/-- Hyperbolic cosine infinite product for
$\theta_3(z / (2i), e^{-\pi c}) / \theta_3(0, e^{-\pi c})$ when `0 < c`. -/
theorem theta3_div_theta3_zero_eq_tprod_cosh (z : ℂ) {c : ℝ} (hc : 0 < c) :
    theta3 (z / (2 * Complex.I)) (Real.exp (-Real.pi * c)) /
        theta3 0 (Real.exp (-Real.pi * c)) =
      ∏' n : ℕ, (Complex.cosh (((n : ℂ) + 1 / 2) * Real.pi * c + z / 2) *
        Complex.cosh (((n : ℂ) + 1 / 2) * Real.pi * c - z / 2)) /
        Complex.cosh (((n : ℂ) + 1 / 2) * Real.pi * c) ^ 2 := by
  have hτ : 0 < (Complex.I * (c : ℂ)).im := by simpa using hc
  have h := theta3Tau_div_theta3Tau_zero_eq_tprod (z / (2 * Complex.I)) hτ
  rw [theta3Tau_apply, theta3Tau_apply, exp_pi_I_mul_I_real c] at h
  exact h.trans (tprod_congr fun n ↦ cos_imag_axis_factor ((n : ℂ) + 1 / 2) z c)

/-- Hyperbolic cosine infinite product for
$\theta_2(z / (2i), e^{-\pi c}) / \theta_2(0, e^{-\pi c})$ when `0 < c`. -/
theorem theta2_div_theta2_zero_eq_tprod_cosh (z : ℂ) {c : ℝ} (hc : 0 < c) :
    theta2 (z / (2 * Complex.I)) (Real.exp (-Real.pi * c)) /
        theta2 0 (Real.exp (-Real.pi * c)) =
      Complex.cosh (z / 2) *
        ∏' n : ℕ, (Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c + z / 2) *
          Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c - z / 2)) /
          Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c) ^ 2 := by
  set τ : ℂ := Complex.I * c
  have hτ : 0 < τ.im := by simpa [τ] using hc
  have h := theta2Tau_div_theta2Tau_zero_eq_tprod (z / (2 * Complex.I)) hτ
  rw [theta2Tau_eq_theta2 _ (by simp [τ]) (by simp [τ]),
    theta2Tau_eq_theta2 _ (by simp [τ]) (by simp [τ]), exp_pi_I_mul_I_real c] at h
  rw [h]; congr 1
  · rw [div_two_mul_I, Complex.cos_neg, cos_I_mul_eq_cosh]
  · exact tprod_congr fun n ↦ cos_imag_axis_factor ((n + 1 : ℕ) : ℂ) z c

end Papers.arxiv_2303_05942
