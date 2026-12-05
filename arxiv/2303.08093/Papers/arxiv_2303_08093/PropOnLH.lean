module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nguyen, "A note on $\theta_2$",
   arXiv:2303.08093v1, https://arxiv.org/abs/2303.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08093.D2Convexity
public import Papers.arxiv_2303_08093.Defs

import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import PaperLib.NumberTheory.Kloosterman.CompositeBound
import Mathlib.Analysis.MeanInequalities
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Proposition 1 on the Lindelöf Hypothesis: Unbounded-$N$ Refutation (`arXiv:2303.08093`, Section 5)

This module formalizes the unconditional refutation of the literal unbounded-$N$ statement of
Proposition 1 in Section 5 of David Nguyen, *A note on
$\theta_2$* (`arXiv:2303.08093v1`). The sharp repaired Proposition 1 for $1 \le N_1 < N \le p$
under `conjectureLHPrime` is proved in `Papers.arxiv_2303_08093.PropOnLHRepaired`.

At prime modulus $p = 3$, $a = 1$, and $t = 0$, the Dirichlet series $D_2(s; 3, 1)$ has a nonzero
double pole at $s = 1$ with leading coefficient $\mu(3)/3 = -1/3$, and the coprime-restricted
series has leading coefficient $2/9 \ne 0$. By Abel summation, any uniform bound
$O_\varepsilon(p^{1/2+\varepsilon} N_1^{-1/2})$ over all $1 \le N_1 < N$ for
$0 < \varepsilon < 1/2$ would keep the series bounded as $\sigma \to 1^+$, contradicting the double
pole (`prop_onLH_unbounded_counterexample`, `prop_onLH_unbounded_coprime_counterexample`,
`not_prop_onLH_unbounded`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_08093

open Complex DirichletCharacter Filter Finset MeasureTheory Real Set Topology

/-! ## 0. Analytic and Arithmetic Helpers -/

private lemma norm_natCast_cpow {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]

private lemma summable_divisors_card_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ (n.divisors.card : ℝ) / (n : ℝ) ^ σ) := by
  have h1 : Summable (fun n : ℕ ↦ ((n.divisors.card : ℂ) / (n : ℂ) ^ (σ : ℂ))) := by
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    have hL : LSeriesSummable (1 : ℕ → ℂ) (σ : ℂ) := LSeriesSummable_one_iff.mpr hs
    have hconv : LSeriesSummable (LSeries.convolution (1 : ℕ → ℂ) 1) (σ : ℂ) := hL.convolution hL
    have hfun : LSeries.convolution (1 : ℕ → ℂ) 1 = fun n : ℕ ↦ (n.divisors.card : ℂ) := by
      funext n
      simp only [LSeries.convolution_def, Pi.one_apply, mul_one, Finset.sum_const, nsmul_eq_mul]
      have hcard : n.divisorsAntidiagonal.card = n.divisors.card := by
        simpa using Nat.sum_divisorsAntidiagonal (fun _ _ ↦ (1 : ℕ)) (n := n)
      rw [hcard]
    rw [hfun] at hconv
    refine hconv.congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp [LSeries.term_of_ne_zero hn]
  refine h1.norm.congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [Real.zero_rpow (by linarith : σ ≠ 0)]
  · rw [norm_div, Complex.norm_natCast, norm_natCast_cpow hn, ofReal_re]

/-! ## 1. Unconditional Refutation of the Literal Unbounded-$N$ Proposition 1 -/

private lemma rpow_succ_sub_le {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α ≤ α * (k : ℝ) ^ (α - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ham := Real.geom_mean_le_arith_mean2_weighted hα0 (sub_nonneg.mpr hα1)
    (by positivity : (0 : ℝ) ≤ 1 + (k : ℝ)⁻¹) zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at ham
  have hmul : ((k : ℝ) * (1 + (k : ℝ)⁻¹)) ^ α ≤ (k : ℝ) ^ α * (1 + α * (k : ℝ)⁻¹) := by
    rw [Real.mul_rpow hk_pos.le (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hk_pos.le _)
    linarith
  have hbase : (k : ℝ) * (1 + (k : ℝ)⁻¹) = ((k + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hk_pos.ne']
  rw [hbase] at hmul
  have hpow : (k : ℝ) ^ α * (k : ℝ)⁻¹ = (k : ℝ) ^ (α - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hk_pos, sub_eq_add_neg]
  linarith [show (k : ℝ) ^ α * (1 + α * (k : ℝ)⁻¹) = (k : ℝ) ^ α + α * (k : ℝ) ^ (α - 1) by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm ((k : ℝ) ^ α) α, mul_assoc, hpow]]

private lemma bounded_dirichlet_series_of_tail_bound
    {f : ℕ → ℂ} {ε C' : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2) (hC' : 0 ≤ C')
    (hf_summ : ∀ σ : ℝ, 1 < σ → Summable (fun n : ℕ ↦ f n / (n : ℂ) ^ (σ : ℂ)))
    (hbound : ∀ N₁ N : ℕ, 1 ≤ N₁ → N₁ < N →
      ‖∑ n ∈ Finset.Ioo N₁ N, f n / (n : ℂ) ^ ((1 + ε : ℝ) : ℂ)‖ ≤
        C' * (N₁ : ℝ) ^ (-(1 / 2 : ℝ))) :
    ∃ M : ℝ, ∀ σ : ℝ, 1 < σ → σ < 1 + ε →
      ‖∑' n : ℕ, f n / (n : ℂ) ^ (σ : ℂ)‖ ≤ M := by
  let g : ℕ → ℂ := fun n ↦ f n / (n : ℂ) ^ ((1 + ε : ℝ) : ℂ)
  have hg_summ : Summable g := hf_summ (1 + ε) (by linarith)
  let R : ℕ → ℂ := fun k ↦ ∑' n : ℕ, g (n + k + 1)
  have hR_step : ∀ k : ℕ, g (k + 1) = R k - R (k + 1) := fun k ↦ by
    have hs : Summable (fun n : ℕ ↦ g (n + k + 1)) := (summable_nat_add_iff (k + 1)).mpr hg_summ
    have h0 := hs.tsum_eq_zero_add
    dsimp [R]
    have hshift : (∑' n : ℕ, g (n + 1 + k + 1)) = ∑' n : ℕ, g (n + (k + 1) + 1) :=
      tsum_congr fun n ↦ by congr 1; omega
    rw [zero_add, hshift] at h0
    linear_combination -h0
  have hR_bd : ∀ k : ℕ, 1 ≤ k → ‖R k‖ ≤ C' * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro k hk
    have hs : Summable (fun n : ℕ ↦ g (n + k + 1)) := (summable_nat_add_iff (k + 1)).mpr hg_summ
    have htend : Tendsto (fun m : ℕ ↦ ‖∑ j ∈ Finset.range m, g (j + k + 1)‖)
        atTop (𝓝 ‖R k‖) := hs.hasSum.tendsto_sum_nat.norm
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hsum_eq : ∑ j ∈ Finset.range m, g (j + k + 1) =
        ∑ n ∈ Finset.Ioo k (k + m + 1), g n := by
      refine Finset.sum_bij (fun j _ ↦ j + k + 1)
        (fun j hj ↦ Finset.mem_Ioo.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
        (fun j₁ _ j₂ _ h ↦ by omega)
        (fun n hn ↦ ⟨n - k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ioo] at hn; omega),
          by rw [Finset.mem_Ioo] at hn; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_eq]
    exact hbound k (k + m + 1) hk (by omega)
  have htail_summ : Summable (fun k : ℕ ↦ (k : ℝ) ^ (ε - 3 / 2)) := by
    rw [Real.summable_nat_rpow]; linarith
  set S_tail : ℝ := ∑' k : ℕ, (k : ℝ) ^ (ε - 3 / 2)
  refine ⟨‖R 0‖ + C' + (C' / 2) * S_tail, fun σ hσ1 hσε ↦ ?_⟩
  set α : ℝ := 1 + ε - σ
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα_lt : α < 1 / 2 := by dsimp [α]; linarith
  have hterm_eq : ∀ n : ℕ, 1 ≤ n →
      f n / (n : ℂ) ^ (σ : ℂ) = g n * (((n : ℝ) ^ α : ℝ) : ℂ) := by
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcpow : (n : ℂ) ^ ((1 + ε : ℝ) : ℂ) = (n : ℂ) ^ (σ : ℂ) * (((n : ℝ) ^ α : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast,
        ← Complex.cpow_add _ _ hn0]
      congr 1; push_cast [α]; ring
    dsimp [g]
    rw [hcpow, div_mul_eq_div_div, div_mul_cancel₀ _
      (by rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
          exact Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))]
  have hpart_eq : ∀ K : ℕ, 1 ≤ K →
      (∑ k ∈ Finset.range K, g (k + 1) * ((((k + 1 : ℕ) : ℝ) ^ α : ℝ) : ℂ)) =
        R 0 - R K * (((K : ℝ) ^ α : ℝ) : ℂ) +
          ∑ k ∈ Finset.Ico 1 K,
            R k * (((((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α : ℝ) : ℂ)) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.cast_one, Real.one_rpow,
        Complex.ofReal_one, mul_one, Finset.Ico_self, Finset.sum_empty, add_zero]
      exact hR_step 0
    | succ K hK ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top hK, hR_step K]
      push_cast
      ring
  have hsumm_shift : Summable (fun n : ℕ ↦ f (n + 1) / ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ)) :=
    (summable_nat_add_iff 1).mpr (hf_summ σ hσ1)
  have htsum_shift : ∑' n : ℕ, f n / (n : ℂ) ^ (σ : ℂ) =
      ∑' n : ℕ, f (n + 1) / ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ) := by
    rw [(hf_summ σ hσ1).tsum_eq_zero_add]
    have h0 : f 0 / ((0 : ℕ) : ℂ) ^ (σ : ℂ) = 0 := by
      simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (by linarith))]
    rw [h0, zero_add]
  rw [htsum_shift]
  have htend : Tendsto (fun K : ℕ ↦ ‖∑ k ∈ Finset.range K,
      f (k + 1) / ((k + 1 : ℕ) : ℂ) ^ (σ : ℂ)‖)
      atTop (𝓝 ‖∑' n : ℕ, f (n + 1) / ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ)‖) :=
    hsumm_shift.hasSum.tendsto_sum_nat.norm
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
  have hcongr : ∑ k ∈ Finset.range K, f (k + 1) / ((k + 1 : ℕ) : ℂ) ^ (σ : ℂ) =
      ∑ k ∈ Finset.range K, g (k + 1) * ((((k + 1 : ℕ) : ℝ) ^ α : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun k _ ↦ hterm_eq (k + 1) (Nat.succ_pos k)
  rw [hcongr, hpart_eq K hK]
  have hK_bd : ‖R K * (((K : ℝ) ^ α : ℝ) : ℂ)‖ ≤ C' := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg K) _)]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    calc ‖R K‖ * (K : ℝ) ^ α
        ≤ (C' * (K : ℝ) ^ (-(1 / 2 : ℝ))) * (K : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right (hR_bd K hK) (Real.rpow_nonneg hK_pos.le _)
      _ = C' * ((K : ℝ) ^ (-(1 / 2 : ℝ)) * (K : ℝ) ^ α) := by ring
      _ = C' * (K : ℝ) ^ (α - 1 / 2) := by
          rw [← Real.rpow_add hK_pos]; congr 2; ring
      _ ≤ C' * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos hK_ge1 (by linarith)) hC'
      _ = C' := mul_one C'
  have hsum_bd :
      ‖∑ k ∈ Finset.Ico 1 K, R k * (((((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α : ℝ) : ℂ))‖ ≤
        (C' / 2) * S_tail := by
    have hterm_le : ∀ k ∈ Finset.Ico 1 K,
        ‖R k * (((((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α : ℝ) : ℂ))‖ ≤
          (C' / 2) * (k : ℝ) ^ (ε - 3 / 2) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hdiff_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α :=
        sub_nonneg.mpr (Real.rpow_le_rpow hk_pos.le (by exact_mod_cast Nat.le_succ k) hα0.le)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
      have hdiff_le : ((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α ≤ (1 / 2) * (k : ℝ) ^ (ε - 1) := by
        calc ((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α
            ≤ α * (k : ℝ) ^ (α - 1) := rpow_succ_sub_le hk1 hα0.le (by linarith)
          _ ≤ (1 / 2) * (k : ℝ) ^ (ε - 1) := mul_le_mul hα_lt.le
              (Real.rpow_le_rpow_of_exponent_le hk_ge1 (by dsimp [α]; linarith))
              (Real.rpow_nonneg hk_pos.le _) (by norm_num)
      calc ‖R k‖ * (((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α)
          ≤ (C' * (k : ℝ) ^ (-(1 / 2 : ℝ))) * ((1 / 2) * (k : ℝ) ^ (ε - 1)) :=
            mul_le_mul (hR_bd k hk1) hdiff_le hdiff_nn (by positivity)
        _ = (C' / 2) * ((k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (ε - 1)) := by ring
        _ = (C' / 2) * (k : ℝ) ^ (ε - 3 / 2) := by
            rw [← Real.rpow_add hk_pos]; congr 2; ring
    calc ‖∑ k ∈ Finset.Ico 1 K, R k * (((((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α : ℝ) : ℂ))‖
        ≤ ∑ k ∈ Finset.Ico 1 K, ‖R k * (((((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico 1 K, (C' / 2) * (k : ℝ) ^ (ε - 3 / 2) := Finset.sum_le_sum hterm_le
      _ = (C' / 2) * ∑ k ∈ Finset.Ico 1 K, (k : ℝ) ^ (ε - 3 / 2) := by rw [← Finset.mul_sum]
      _ ≤ (C' / 2) * S_tail := mul_le_mul_of_nonneg_left
          (htail_summ.sum_le_tsum (Finset.Ico 1 K) fun n _ ↦
            Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)
  calc ‖R 0 - R K * (((K : ℝ) ^ α : ℝ) : ℂ) +
          ∑ k ∈ Finset.Ico 1 K, R k * (((((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α : ℝ) : ℂ))‖
      ≤ ‖R 0 - R K * (((K : ℝ) ^ α : ℝ) : ℂ)‖ +
          ‖∑ k ∈ Finset.Ico 1 K, R k * (((((k + 1 : ℕ) : ℝ) ^ α - (k : ℝ) ^ α : ℝ) : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ (‖R 0‖ + ‖R K * (((K : ℝ) ^ α : ℝ) : ℂ)‖) + (C' / 2) * S_tail :=
        add_le_add (norm_sub_le _ _) hsum_bd
    _ ≤ ‖R 0‖ + C' + (C' / 2) * S_tail := by linarith

private lemma summable_tau2_kloosterman_three {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦
      (n.divisors.card : ℂ) * Int.kloostermanSum 1 n 3 / (n : ℂ) ^ (σ : ℂ)) := by
  have hreal := (summable_divisors_card_div_rpow hσ).mul_left (3 : ℝ)
  refine Summable.of_norm_bounded hreal fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [Real.zero_rpow (by linarith : σ ≠ 0)]
  · rw [norm_div, norm_mul, Complex.norm_natCast, norm_natCast_cpow hn, ofReal_re]
    have hK : ‖Int.kloostermanSum 1 (n : ℤ) 3‖ ≤ (3 : ℝ) := Int.norm_kloostermanSum_le 1 n 3
    calc (n.divisors.card : ℝ) * ‖Int.kloostermanSum 1 (n : ℤ) 3‖ / (n : ℝ) ^ σ
        ≤ (n.divisors.card : ℝ) * 3 / (n : ℝ) ^ σ := by gcongr
      _ = 3 * ((n.divisors.card : ℝ) / (n : ℝ) ^ σ) := by ring

/-- **Unconditional counterexample refuting the literal unbounded-$N$ statement of Proposition 1**:
at prime modulus $p = 3$, $a = 1$, and $t = 0$, for every $0 < \varepsilon < 1/2$ and every
$C \in \mathbb{R}$, there exist $1 \le N_1 < N$ violating the bound
$C \cdot 3^{1/2 + \varepsilon} N_1^{-1/2}$. -/
theorem prop_onLH_unbounded_counterexample {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2) (C : ℝ) :
    ∃ N₁ N : ℕ, 1 ≤ N₁ ∧ N₁ < N ∧
      C * (3 : ℝ) ^ (1 / 2 + ε) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) <
        ‖∑ n ∈ Finset.Ioo N₁ N,
          (n.divisors.card : ℂ) * Int.kloostermanSum 1 n 3 /
            (n : ℂ) ^ ((1 + ε : ℝ) : ℂ)‖ := by
  by_contra h
  push Not at h
  set C' : ℝ := max (C * (3 : ℝ) ^ (1 / 2 + ε)) 0
  have hbd : ∀ N₁ N : ℕ, 1 ≤ N₁ → N₁ < N →
      ‖∑ n ∈ Finset.Ioo N₁ N,
        (n.divisors.card : ℂ) * Int.kloostermanSum 1 n 3 /
          (n : ℂ) ^ ((1 + ε : ℝ) : ℂ)‖ ≤ C' * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) := fun N₁ N h1 h2 ↦
    (h N₁ N h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg N₁) _))
  obtain ⟨M, hM⟩ := bounded_dirichlet_series_of_tail_bound hε hε_lt (le_max_right _ _)
    (fun σ hσ ↦ summable_tau2_kloosterman_three hσ) hbd
  have htend_zero :
      Tendsto (fun σ : ℝ ↦ (((σ : ℂ) - 1) ^ 2 * D2 3 (1 : ZMod 3) (σ : ℂ)))
        (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (show Tendsto (fun σ : ℝ ↦ (σ - 1) ^ 2 * max M 0) (𝓝[>] (1 : ℝ)) (𝓝 0) from by
        have h1 : Tendsto (fun σ : ℝ ↦ (σ - 1) ^ 2 * max M 0) (𝓝 (1 : ℝ))
            (𝓝 ((1 - 1) ^ 2 * max M 0)) :=
          (((continuous_id.sub continuous_const).pow 2).mul continuous_const).continuousAt
        simpa using h1.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (1 : ℝ) < 1 + ε)] with σ hσ
    rw [norm_mul, norm_pow, show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hD2 : D2 3 (1 : ZMod 3) (σ : ℂ) =
        ∑' n : ℕ, (n.divisors.card : ℂ) * Int.kloostermanSum 1 n 3 / (n : ℂ) ^ (σ : ℂ) := by
      have h1cast : (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) := by simp
      rw [h1cast, D2_eq_tsum_of_one_lt_re (q := 3) (A := 1) (by simpa using hσ.1)]
      refine tsum_congr fun n ↦ ?_
      simp
    rw [hD2]
    exact mul_le_mul_of_nonneg_left ((hM σ hσ.1 hσ.2).trans (le_max_left M 0)) (sq_nonneg _)
  have htend_pole :
      Tendsto (fun σ : ℝ ↦ (((σ : ℂ) - 1) ^ 2 * D2 3 (1 : ZMod 3) (σ : ℂ)))
        (𝓝[>] (1 : ℝ)) (𝓝 ((ArithmeticFunction.moebius 3 : ℂ) / (3 : ℂ))) := by
    have hmap : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by
          filter_upwards [self_mem_nhdsWithin] with σ hσ
          intro heq
          have hre := congrArg Complex.re heq
          simp only [ofReal_re, one_re] at hre
          exact ne_of_gt hσ hre)
    exact (lemma_seven_D2_tendsto_sub_one_sq (q := 3) (A := (1 : ZMod 3)) isUnit_one).comp hmap
  have huniq := tendsto_nhds_unique htend_zero htend_pole
  rw [ArithmeticFunction.moebius_apply_prime Nat.prime_three] at huniq
  norm_num at huniq

/-- **Unconditional counterexample for the coprime-restricted sum `(n, 3) = 1`**: even if the
Kloosterman sum is restricted to indices coprime to $p = 3$ (matching `\eqref{eq:Kl2def}`), the
Dirichlet series still has a nonzero double pole of leading coefficient $2/9$ at $s = 1$, refuting
the uniform unbounded-$N$ bound for every $0 < \varepsilon < 1/2$. -/
theorem prop_onLH_unbounded_coprime_counterexample {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2)
    (C : ℝ) :
    ∃ N₁ N : ℕ, 1 ≤ N₁ ∧ N₁ < N ∧
      C * (3 : ℝ) ^ (1 / 2 + ε) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) <
        ‖∑ n ∈ Finset.Ioo N₁ N,
          if Nat.Coprime n 3 then
            (n.divisors.card : ℂ) * Int.kloostermanSum 1 n 3 / (n : ℂ) ^ ((1 + ε : ℝ) : ℂ)
          else 0‖ := by
  by_contra h
  push Not at h
  let f : ℕ → ℂ := fun n ↦
    if Nat.Coprime n 3 then (n.divisors.card : ℂ) * Int.kloostermanSum 1 n 3 else 0
  have hf_summ : ∀ σ : ℝ, 1 < σ → Summable (fun n : ℕ ↦ f n / (n : ℂ) ^ (σ : ℂ)) := by
    intro σ hσ
    refine Summable.of_norm_bounded (summable_tau2_kloosterman_three hσ).norm fun n ↦ ?_
    dsimp [f]; split_ifs
    · exact le_rfl
    · simp only [zero_div, norm_zero]; exact norm_nonneg _
  set C' : ℝ := max (C * (3 : ℝ) ^ (1 / 2 + ε)) 0
  have hbd : ∀ N₁ N : ℕ, 1 ≤ N₁ → N₁ < N →
      ‖∑ n ∈ Finset.Ioo N₁ N, f n / (n : ℂ) ^ ((1 + ε : ℝ) : ℂ)‖ ≤
        C' * (N₁ : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro N₁ N h1 h2
    have hcongr : ∑ n ∈ Finset.Ioo N₁ N, f n / (n : ℂ) ^ ((1 + ε : ℝ) : ℂ) =
        ∑ n ∈ Finset.Ioo N₁ N,
          if Nat.Coprime n 3 then
            (n.divisors.card : ℂ) * Int.kloostermanSum 1 n 3 / (n : ℂ) ^ ((1 + ε : ℝ) : ℂ)
          else 0 := Finset.sum_congr rfl fun n _ ↦ by dsimp [f]; split_ifs <;> simp
    rw [hcongr]
    exact (h N₁ N h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg N₁) _))
  obtain ⟨M, hM⟩ := bounded_dirichlet_series_of_tail_bound hε hε_lt (le_max_right _ _) hf_summ hbd
  have htsum_eq : ∀ σ : ℝ, 1 < σ →
      ∑' n : ℕ, f n / (n : ℂ) ^ (σ : ℂ) =
        D2 3 (1 : ZMod 3) (σ : ℂ) +
          (2 * (3 : ℂ) ^ (-(σ : ℂ)) - (3 : ℂ) ^ (-(2 * (σ : ℂ)))) * riemannZeta (σ : ℂ) ^ 2 := by
    intro σ hσ
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    have h1 : LSeriesSummable (1 : ℕ → ℂ) (σ : ℂ) := LSeriesSummable_one_iff.mpr hs
    let ind3 : ℕ → ℂ := fun n ↦ if 3 ∣ n then 1 else 0
    have hind3_summ : LSeriesSummable ind3 (σ : ℂ) := by
      refine Summable.of_norm_bounded h1.norm fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, ind3]
        split_ifs
        · exact le_rfl
        · simp only [zero_div, norm_zero]; exact norm_nonneg _
    have hcop_summ :
        LSeriesSummable (fun n : ℕ ↦ if Nat.Coprime n 3 then (1 : ℂ) else 0) (σ : ℂ) := by
      refine Summable.of_norm_bounded h1.norm fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply]
        split_ifs
        · exact le_rfl
        · simp only [zero_div, norm_zero]; exact norm_nonneg _
    have hL_ind3 : LSeries ind3 (σ : ℂ) = (3 : ℂ) ^ (-(σ : ℂ)) * riemannZeta (σ : ℂ) := by
      rw [← LSeries_one_eq_riemannZeta hs, LSeries, LSeries, ← tsum_mul_left]
      have hinj :
          ∑' m : ℕ, LSeries.term ind3 (σ : ℂ) (3 * m) = ∑' n : ℕ, LSeries.term ind3 (σ : ℂ) n :=
        (mul_right_injective₀ (by norm_num : (3 : ℕ) ≠ 0)).tsum_eq fun n hn ↦ by
          rw [Function.mem_support] at hn
          by_cases h3n : 3 ∣ n
          · obtain ⟨m, rfl⟩ := h3n; exact ⟨m, rfl⟩
          · exfalso
            by_cases hn0 : n = 0
            · subst hn0; exact hn (by simp [LSeries.term])
            · exact hn (by simp [LSeries.term_of_ne_zero hn0, ind3, h3n])
      rw [← hinj]
      refine tsum_congr fun m ↦ ?_
      by_cases hm : m = 0
      · subst hm; simp [LSeries.term]
      · have h3m : 3 * m ≠ 0 := mul_ne_zero (by norm_num) hm
        simp only [LSeries.term_of_ne_zero h3m, LSeries.term_of_ne_zero hm, ind3, dvd_mul_right,
          ↓reduceIte, Pi.one_apply]
        rw [Nat.cast_mul, show ((3 : ℕ) : ℂ) * (m : ℂ) = ((3 : ℝ) : ℂ) * ((m : ℝ) : ℂ) by
              norm_num,
          Complex.mul_cpow_ofReal_nonneg (by positivity) (Nat.cast_nonneg m),
          Complex.cpow_neg]
        norm_num
        ring
    have hL_cop : LSeries (fun n : ℕ ↦ if Nat.Coprime n 3 then (1 : ℂ) else 0) (σ : ℂ) =
        (1 - (3 : ℂ) ^ (-(σ : ℂ))) * riemannZeta (σ : ℂ) := by
      have hsub : (fun n : ℕ ↦ if Nat.Coprime n 3 then (1 : ℂ) else 0) = (1 : ℕ → ℂ) - ind3 := by
        funext n
        simp only [Pi.sub_apply, Pi.one_apply, ind3]
        have hiff : Nat.Coprime n 3 ↔ ¬ 3 ∣ n := by
          rw [Nat.coprime_comm]; exact Nat.prime_three.coprime_iff_not_dvd
        by_cases h3 : 3 ∣ n
        · simp [hiff, h3]
        · simp [hiff, h3]
      rw [hsub, LSeries_sub h1 hind3_summ, LSeries_one_eq_riemannZeta hs, hL_ind3]
      ring
    have hconv_cop :
        LSeries (fun n : ℕ ↦ if Nat.Coprime n 3 then (n.divisors.card : ℂ) else 0) (σ : ℂ) =
          ((1 - (3 : ℂ) ^ (-(σ : ℂ))) * riemannZeta (σ : ℂ)) ^ 2 := by
      rw [sq, ← hL_cop, ← LSeries_convolution' hcop_summ hcop_summ]
      congr 1; funext n
      simp only [LSeries.convolution_def]
      by_cases hcop : Nat.Coprime n 3
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcop).elim)]
        have hterm : ∑ d ∈ n.divisorsAntidiagonal,
            (if Nat.Coprime d.1 3 then (1 : ℂ) else 0) * (if Nat.Coprime d.2 3 then 1 else 0) =
            ∑ _d ∈ n.divisorsAntidiagonal, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hmul : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
          have hc12 : Nat.Coprime (d.1 * d.2) 3 := hmul ▸ hcop
          rw [Nat.coprime_mul_iff_left] at hc12
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hc12.1).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hc12.2).elim), mul_one]
        rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : n.divisorsAntidiagonal.card = n.divisors.card := by
          simpa using Nat.sum_divisorsAntidiagonal (fun _ _ ↦ (1 : ℕ)) (n := n)
        rw [hcard]
      · rw [ite_eq_right_iff.mpr (fun hn ↦ (hcop hn).elim)]
        symm
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hmul : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
        by_cases hc1 : Nat.Coprime d.1 3
        · have hc2 : ¬ Nat.Coprime d.2 3 := fun hc2 ↦
            hcop (hmul ▸ Nat.Coprime.mul_left hc1 hc2)
          simp [hc2]
        · simp [hc1]
    have hK3 : ∀ n : ℕ, 3 ∣ n → Int.kloostermanSum 1 n 3 = -1 := by
      intro n h3n
      rw [Int.kloostermanSum_eq_sum]
      have hn0 : ((n : ℤ) : ZMod 3) = 0 := by
        rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff n 3).mpr h3n
      have hsum : ∑ u : (ZMod 3)ˣ, ZMod.stdExpChar 3
          (((1 : ℤ) : ZMod 3) * (u : ZMod 3) +
            ((n : ℤ) : ZMod 3) * ((u⁻¹ : (ZMod 3)ˣ) : ZMod 3)) =
          ZMod.ramanujanSum 3 1 := by
        rw [ZMod.ramanujanSum_eq_sum_units]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [ZMod.stdExpChar_eq_stdAddChar, hn0, zero_mul, add_zero, Int.cast_one, one_mul]
      rw [hsum, ZMod.ramanujanSum_one, ArithmeticFunction.moebius_apply_prime Nat.prime_three]
      norm_num
    have hfun : f = (fun n : ℕ ↦ (n.divisors.card : ℂ) * Int.kloostermanSum 1 n 3) +
        ((fun n : ℕ ↦ (n.divisors.card : ℂ)) -
          fun n : ℕ ↦ if Nat.Coprime n 3 then (n.divisors.card : ℂ) else 0) := by
      funext n
      simp only [Pi.add_apply, Pi.sub_apply, f]
      by_cases hcop : Nat.Coprime n 3
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hcop).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn hcop).elim), sub_self, add_zero]
      · have h3n : 3 ∣ n := by
          have := Nat.prime_three.coprime_iff_not_dvd (n := n)
          rw [Nat.coprime_comm] at hcop; tauto
        rw [ite_eq_right_iff.mpr (fun hn ↦ (hcop hn).elim),
          ite_eq_right_iff.mpr (fun hn ↦ (hcop hn).elim), hK3 n h3n]
        ring
    have hL_f : LSeries f (σ : ℂ) = ∑' n : ℕ, f n / (n : ℂ) ^ (σ : ℂ) := by
      rw [LSeries]
      refine tsum_congr fun n ↦ ?_
      exact LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs) f n
    have hL_D2 : LSeries (fun n : ℕ ↦ (n.divisors.card : ℂ) * Int.kloostermanSum 1 n 3) (σ : ℂ) =
        D2 3 (1 : ZMod 3) (σ : ℂ) := by
      have h1cast : (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) := by simp
      rw [h1cast, D2_eq_LSeries (q := 3) (A := 1) hs]
      congr 1; funext n; simp
    have hL_tau2 :
        LSeries (fun n : ℕ ↦ (n.divisors.card : ℂ)) (σ : ℂ) = riemannZeta (σ : ℂ) ^ 2 := by
      have h1' := LSeries.estermannZeta_eq_LSeries (0 : ZMod 1) hs
      rw [LSeries.estermannZeta_modOne] at h1'
      simpa only [mul_zero, AddChar.map_zero_eq_one, mul_one] using h1'.symm
    have hsumm_D2 : LSeriesSummable (fun n : ℕ ↦ (n.divisors.card : ℂ) * Int.kloostermanSum 1 n 3)
        (σ : ℂ) := (summable_tau2_kloosterman_three hσ).congr fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term, Complex.zero_cpow (ne_zero_of_one_lt_re hs)]
      · simp [LSeries.term_of_ne_zero hn]
    have hsumm_tau2 : LSeriesSummable (fun n : ℕ ↦ (n.divisors.card : ℂ)) (σ : ℂ) := by
      have hconv := h1.convolution h1
      have hfun' : LSeries.convolution (1 : ℕ → ℂ) 1 = fun n : ℕ ↦ (n.divisors.card : ℂ) := by
        funext n
        simp only [LSeries.convolution_def, Pi.one_apply, mul_one, Finset.sum_const, nsmul_eq_mul]
        have hcard : n.divisorsAntidiagonal.card = n.divisors.card := by
          simpa using Nat.sum_divisorsAntidiagonal (fun _ _ ↦ (1 : ℕ)) (n := n)
        rw [hcard]
      rwa [hfun'] at hconv
    have hsumm_cop2 :
        LSeriesSummable (fun n : ℕ ↦ if Nat.Coprime n 3 then (n.divisors.card : ℂ) else 0)
          (σ : ℂ) := by
      refine Summable.of_norm_bounded hsumm_tau2.norm fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term_of_ne_zero hn]
        split_ifs
        · exact le_rfl
        · simp only [zero_div, norm_zero]; exact norm_nonneg _
    rw [← hL_f, hfun, LSeries_add hsumm_D2 (hsumm_tau2.sub hsumm_cop2),
      LSeries_sub hsumm_tau2 hsumm_cop2, hL_D2, hL_tau2, hconv_cop]
    have h3sq : ((3 : ℂ) ^ (-(σ : ℂ))) ^ 2 = (3 : ℂ) ^ (-(2 * (σ : ℂ))) := by
      rw [sq, ← Complex.cpow_add _ _ (by norm_num : (3 : ℂ) ≠ 0)]
      congr 1; ring
    linear_combination -riemannZeta (σ : ℂ) ^ 2 * h3sq
  have htend_zero :
      Tendsto (fun σ : ℝ ↦ (((σ : ℂ) - 1) ^ 2 * ∑' n : ℕ, f n / (n : ℂ) ^ (σ : ℂ)))
        (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (show Tendsto (fun σ : ℝ ↦ (σ - 1) ^ 2 * max M 0) (𝓝[>] (1 : ℝ)) (𝓝 0) from by
        have h1 : Tendsto (fun σ : ℝ ↦ (σ - 1) ^ 2 * max M 0) (𝓝 (1 : ℝ))
            (𝓝 ((1 - 1) ^ 2 * max M 0)) :=
          (((continuous_id.sub continuous_const).pow 2).mul continuous_const).continuousAt
        simpa using h1.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (1 : ℝ) < 1 + ε)] with σ hσ
    rw [norm_mul, norm_pow, show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left ((hM σ hσ.1 hσ.2).trans (le_max_left M 0)) (sq_nonneg _)
  have hmap : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        intro heq
        have hre := congrArg Complex.re heq
        simp only [ofReal_re, one_re] at hre
        exact ne_of_gt hσ hre)
  have htend_pole :
      Tendsto (fun σ : ℝ ↦ (((σ : ℂ) - 1) ^ 2 * ∑' n : ℕ, f n / (n : ℂ) ^ (σ : ℂ)))
        (𝓝[>] (1 : ℝ)) (𝓝 ((2 / 9 : ℂ))) := by
    have hD2 :=
      (lemma_seven_D2_tendsto_sub_one_sq (q := 3) (A := (1 : ZMod 3)) isUnit_one).comp hmap
    have hzeta_sq : Tendsto (fun σ : ℝ ↦ (((σ : ℂ) - 1) * riemannZeta (σ : ℂ)) ^ 2)
        (𝓝[>] (1 : ℝ)) (𝓝 (1 ^ 2)) := (riemannZeta_residue_one.comp hmap).pow 2
    have hcoeff : Tendsto (fun σ : ℝ ↦ 2 * (3 : ℂ) ^ (-(σ : ℂ)) - (3 : ℂ) ^ (-(2 * (σ : ℂ))))
        (𝓝[>] (1 : ℝ)) (𝓝 (2 * (3 : ℂ) ^ (-(1 : ℂ)) - (3 : ℂ) ^ (-(2 * (1 : ℂ))))) := by
      have hc : Continuous (fun σ : ℝ ↦ 2 * (3 : ℂ) ^ (-(σ : ℂ)) - (3 : ℂ) ^ (-(2 * (σ : ℂ)))) := by
        refine Continuous.sub (continuous_const.mul ?_) ?_
        · exact Continuous.const_cpow (Complex.continuous_ofReal.neg) (Or.inl (by norm_num))
        · exact Continuous.const_cpow ((continuous_const.mul Complex.continuous_ofReal).neg)
            (Or.inl (by norm_num))
      have h1 := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      simpa only [Complex.ofReal_one] using h1
    have hsum := hD2.add (hcoeff.mul hzeta_sq)
    have hval : (ArithmeticFunction.moebius 3 : ℂ) / ((3 : ℕ) : ℂ) +
        (2 * (3 : ℂ) ^ (-(1 : ℂ)) - (3 : ℂ) ^ (-(2 * (1 : ℂ)))) * (1 : ℂ) ^ 2 = (2 / 9 : ℂ) := by
      rw [ArithmeticFunction.moebius_apply_prime Nat.prime_three, Complex.cpow_neg_one,
        show -(2 * (1 : ℂ)) = (-2 : ℤ) by norm_num, Complex.cpow_intCast]
      norm_num
    rw [hval] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    dsimp only [Function.comp_apply]
    rw [htsum_eq σ hσ]
    ring
  have huniq := tendsto_nhds_unique htend_zero htend_pole
  norm_num at huniq

/-- **Negation of the quantified literal unbounded-$N$ statement of Proposition 1**:
taking $\delta = 1/2$, no $0 < \varepsilon < \delta$ admits a constant $C > 0$ valid uniformly
for all primes $p$, $a$ coprime to $p$, $t \in \mathbb{R}$, and unbounded $1 \le N_1 < N$. -/
theorem not_prop_onLH_unbounded :
    ¬ (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      ∃ C > 0, ∀ (p : ℕ) [Fact p.Prime] (a : ℤ), ¬ (p : ℤ) ∣ a → ∀ (t : ℝ) (N₁ N : ℕ),
        1 ≤ N₁ → N₁ < N →
        ‖∑ n ∈ Finset.Ioo N₁ N,
          (n.divisors.card : ℂ) * Int.kloostermanSum 1 (a * (n : ℤ)) p /
            (n : ℂ) ^ (((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * (p : ℝ) ^ (1 / 2 + ε) * (N₁ : ℝ) ^ (-(1 / 2 : ℝ))) := by
  intro h
  obtain ⟨ε, hε, hε_lt, C, _, hbd⟩ := h (1 / 2) (by norm_num)
  obtain ⟨N₁, N, h1, h2, hlt⟩ := prop_onLH_unbounded_counterexample hε hε_lt C
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 := hbd 3 1 (by decide) 0 N₁ N h1 h2
  simp only [one_mul, Complex.ofReal_zero, zero_mul, add_zero, Nat.cast_ofNat] at h3
  exact not_lt_of_ge h3 hlt

end Papers.arxiv_2303_08093
