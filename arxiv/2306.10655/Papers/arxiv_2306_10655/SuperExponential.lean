module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v2, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_10655.SuperExponentialBridge

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Super-Exponential Growth of `dCoeff` and `fCoeff` and PPE Divergence (`arXiv:2306.10655v2`)

Formalization of Section 4.1 (`dGrowth`, `fGrowth`, Eqs. (4.20)–(4.22), and divergence of the
formal Padé-type power product expansion) from N. S. Witte, *An Infinite Product of the Incomplete
Beta Function-type Hypergeometric Function and its Probabilistic Origins*
(`2f1_products_v-4.tex`, `arXiv:2306.10655v2`, lines 1272–1408),
building on `Papers.arxiv_2306_10655.SuperExponentialBridge`.

## Main declarations

- **Logarithmic-derivative growth (`dGrowth`)**: `isBigO_neg_dCoeff_div_sub_one`,
  `tendsto_neg_dCoeff_div`, `tendsto_inv_mul_abs_dCoeff_rpow_inv`,
  `limsup_inv_mul_abs_dCoeff_rpow_inv`.
- **Super-exponential `fCoeff` growth and PPE divergence (`fGrowth`)**:
  `isBigO_mul_fCoeff_div_dCoeff_sub_one_of_half_lt`, `isBigO_mul_fCoeff_div_dCoeff_sub_one`,
  `tendsto_fCoeff_div_tCoeff`, `tendsto_mul_fCoeff_div_dCoeff`,
  `tendsto_inv_mul_abs_fCoeff_rpow_inv`, `limsup_inv_mul_abs_fCoeff_rpow_inv`,
  `tendsto_abs_fCoeff_div_pow_atTop`, `not_tendsto_prod_one_add_fCoeff_div_pow_of_ne_zero`,
  `exists_tendsto_abs_tail_prod_fCoeff_atTop`, `exists_not_tendsto_tail_prod_fCoeff`,
  `alphaSun_superExp_witness_half_half`.

## Source correspondence

Source file: `2f1_products_v-4.tex` (`arXiv:2306.10655v2`):
- `\label{dGrowth}`, `\label{d2tratio}`: `isBigO_neg_dCoeff_div_sub_one`, `tendsto_neg_dCoeff_div`,
  `tendsto_inv_mul_abs_dCoeff_rpow_inv`, `limsup_inv_mul_abs_dCoeff_rpow_inv`.
- `\label{fGrowth}`, `\label{f2tratio}`:
  `isBigO_mul_fCoeff_div_dCoeff_sub_one`, `tendsto_mul_fCoeff_div_dCoeff`,
  `tendsto_fCoeff_div_tCoeff`, `limsup_inv_mul_abs_fCoeff_rpow_inv`,
  `not_tendsto_prod_one_add_fCoeff_div_pow_of_ne_zero`, `exists_not_tendsto_tail_prod_fCoeff`.

## Formalization Notes

At `α = 1/2, γ = 1/2, j = 2`, `f_2 = -4` makes `1 + f_2 / 2^2 = 0`, so the full partial product
`∏_{k=1}^m (1 + f_k / j^k)` can vanish identically if an early factor hits `0`; divergence holds
unconditionally for every nonzero limit `L ≠ 0` and for all tail products `∏_{k=m₀}^m`
(`alphaSun_superExp_witness_half_half`). In `\label{fGrowth}`, prime `n` gives `n f_n / d_n - 1 =`
`O(κ^n)` for every `κ > 1/2`, which implies Eq. (4.21) (`κ = 0.7514184...`).
-/

@[expose] public section

namespace Papers.arxiv_2306_10655

open Filter Asymptotics
open scoped Topology

private lemma tendsto_const_rpow_inv_nat {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ a ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have heq : (fun n : ℕ ↦ a ^ ((n : ℝ)⁻¹)) = fun n : ℕ ↦ Real.exp (Real.log a * (n : ℝ)⁻¹) := by
    funext n; rw [Real.rpow_def_of_pos ha]
  rw [heq, ← Real.exp_zero]
  refine Real.continuous_exp.continuousAt.tendsto.comp ?_
  simpa using (tendsto_const_nhds (x := Real.log a)).mul
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_add_const_rpow_inv_nat (b s : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + b) ^ (s / (n : ℝ))) atTop (𝓝 1) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + b) / (n : ℝ)) atTop (𝓝 0) := by
    have hsplit : ∀ᶠ n : ℕ in atTop,
        Real.log ((n : ℝ) + b) / (n : ℝ) =
          Real.log (n : ℝ) / (n : ℝ) + Real.log (1 + b / (n : ℝ)) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (⌈|b|⌉₊ + 2)] with n hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := by positivity
      have hnb_pos : 0 < (n : ℝ) + b := by
        have h1 : |b| + 1 ≤ (n : ℝ) := by
          have : (⌈|b|⌉₊ : ℝ) + 2 ≤ n := by exact_mod_cast hn
          linarith [Nat.le_ceil |b|]
        linarith [(abs_le.mp (le_refl |b|)).1]
      have h1b_pos : 0 < 1 + b / (n : ℝ) := by
        rw [show 1 + b / (n : ℝ) = ((n : ℝ) + b) / n by field_simp]
        exact div_pos hnb_pos hn_pos
      rw [show (n : ℝ) + b = (n : ℝ) * (1 + b / (n : ℝ)) by field_simp,
        Real.log_mul hn_pos.ne' h1b_pos.ne', add_div]
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (1 + b / (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
      have h_in : Tendsto (fun n : ℕ ↦ 1 + b / (n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_const_nhds (x := b)).div_atTop tendsto_natCast_atTop_atTop)
      have h_log : Tendsto (fun n : ℕ ↦ Real.log (1 + b / (n : ℝ))) atTop (𝓝 0) := by
        rw [← Real.log_one]
        exact (Real.continuousAt_log one_ne_zero).tendsto.comp h_in
      simpa [div_eq_mul_inv] using
        h_log.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine Tendsto.congr' (hsplit.mono fun _ h ↦ h.symm) ?_
    simpa using h1.add h2
  have heq : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + b) ^ (s / (n : ℝ)) = Real.exp (s * (Real.log ((n : ℝ) + b) / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop (⌈|b|⌉₊ + 2)] with n hn
    have hnb_pos : 0 < (n : ℝ) + b := by
      have h1 : |b| + 1 ≤ (n : ℝ) := by
        have : (⌈|b|⌉₊ : ℝ) + 2 ≤ n := by exact_mod_cast hn
        linarith [Nat.le_ceil |b|]
      linarith [(abs_le.mp (le_refl |b|)).1]
    rw [Real.rpow_def_of_pos hnb_pos]; ring_nf
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  rw [← Real.exp_zero]
  exact Real.continuous_exp.continuousAt.tendsto.comp (by simpa using hlog_div.const_mul s)

private lemma tendsto_add_const_sq_mul_rpow_zero {γ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + γ) ^ 2 * r ^ n) atTop (𝓝 0) := by
  have hlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  have ht2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (-Real.log r) hlog).comp
    tendsto_natCast_atTop_atTop
  have ht1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log r) hlog).comp
    tendsto_natCast_atTop_atTop
  have ht0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (-Real.log r) hlog).comp
    tendsto_natCast_atTop_atTop
  have heq : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + γ) ^ 2 * r ^ n =
        ((n : ℝ) ^ (2 : ℝ) * Real.exp (-(-Real.log r) * (n : ℝ))) +
          2 * γ * ((n : ℝ) ^ (1 : ℝ) * Real.exp (-(-Real.log r) * (n : ℝ))) +
          γ ^ 2 * ((n : ℝ) ^ (0 : ℝ) * Real.exp (-(-Real.log r) * (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have hrn : r ^ n = Real.exp (-(-Real.log r) * (n : ℝ)) := by
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr0]
    rw [hrn, Real.rpow_two, Real.rpow_one, Real.rpow_zero]; ring
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  simpa using (ht2.add (tendsto_const_nhds.mul ht1)).add (tendsto_const_nhds.mul ht0)

/-! ### Proposition 4.6 (`dGrowth`, Eq. (4.20)) -/

section DGrowth

private lemma neg_dCoeff_div_sub_one_eq {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    {m : ℕ} (hm : 1 ≤ m) :
    -dCoeff α γ m / ((m : ℝ) * tCoeff α γ m) - 1 =
      ∑ j ∈ Finset.Ico 1 m, ((j : ℝ) / (m : ℝ)) *
        (tCoeff α γ (m - j) * tCoeff α γ j / tCoeff α γ m) *
          (dCoeff α γ j / ((j : ℝ) * tCoeff α γ j)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htm_ne : tCoeff α γ m ≠ 0 := tCoeff_ne_zero hα0 hα1 hγ m
  have hrec := dCoeff_recur α γ hm
  have hdiv : dCoeff α γ m / ((m : ℝ) * tCoeff α γ m) =
      -(∑ j ∈ Finset.Icc 1 (m - 1), tCoeff α γ (m - j) * dCoeff α γ j) /
          ((m : ℝ) * tCoeff α γ m) - 1 := by
    rw [hrec, sub_div, div_self (mul_ne_zero hm_ne htm_ne)]
  have hIco : Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [show -dCoeff α γ m / ((m : ℝ) * tCoeff α γ m) - 1 =
      -(dCoeff α γ m / ((m : ℝ) * tCoeff α γ m) + 1) by ring, hdiv, sub_add_cancel,
    neg_div, neg_neg, Finset.sum_div, hIco]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hj).1; omega)
  have htj_ne : tCoeff α γ j ≠ 0 := tCoeff_ne_zero hα0 hα1 hγ j
  field_simp [hm_ne, htm_ne, hj_ne, htj_ne]

private lemma abs_sum_tCoeff_ratio_mul_le {α γ C_sum B : ℝ} (hB : 0 ≤ B) {u : ℕ → ℝ} {m : ℕ}
    (hsum_le : ∑ j ∈ Finset.Ico 1 m, ((j : ℝ) / (m : ℝ)) *
      (|tCoeff α γ (m - j)| * |tCoeff α γ j| / |tCoeff α γ m|) ≤ C_sum / (m : ℝ))
    (hu : ∀ j ∈ Finset.Ico 1 m, |u j| ≤ B) :
    |∑ j ∈ Finset.Ico 1 m, ((j : ℝ) / (m : ℝ)) *
        (tCoeff α γ (m - j) * tCoeff α γ j / tCoeff α γ m) * u j| ≤
      B * (C_sum / (m : ℝ)) := by
  calc
    |∑ j ∈ Finset.Ico 1 m, ((j : ℝ) / (m : ℝ)) *
        (tCoeff α γ (m - j) * tCoeff α γ j / tCoeff α γ m) * u j|
        ≤ ∑ j ∈ Finset.Ico 1 m, |((j : ℝ) / (m : ℝ)) *
            (tCoeff α γ (m - j) * tCoeff α γ j / tCoeff α γ m) * u j| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Ico 1 m, ((j : ℝ) / (m : ℝ)) *
          (|tCoeff α γ (m - j)| * |tCoeff α γ j| / |tCoeff α γ m|) * B := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [abs_mul, abs_mul, abs_div, abs_div, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
          abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        exact mul_le_mul_of_nonneg_left (hu j hj) (by positivity)
    _ = (∑ j ∈ Finset.Ico 1 m, ((j : ℝ) / (m : ℝ)) *
          (|tCoeff α γ (m - j)| * |tCoeff α γ j| / |tCoeff α γ m|)) * B := by
        rw [Finset.sum_mul]
    _ ≤ (C_sum / (m : ℝ)) * B := mul_le_mul_of_nonneg_right hsum_le hB
    _ = B * (C_sum / (m : ℝ)) := mul_comm _ _

private lemma exists_abs_dCoeff_div_sub_one_le {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    ∃ C > 0, ∀ {m : ℕ}, 2 ≤ m →
      |-dCoeff α γ m / ((m : ℝ) * tCoeff α γ m) - 1| ≤ C / (m : ℝ) := by
  obtain ⟨C_sum, hC_sum, hsum_le⟩ := exists_sum_mul_tCoeff_ratio_le hα0 hα1 hγ
  let u : ℕ → ℝ := fun m ↦ dCoeff α γ m / ((m : ℝ) * tCoeff α γ m)
  set M₀ : ℕ := ⌈2 * C_sum⌉₊ + 2
  set B : ℝ := max 2 (∑ j ∈ Finset.range M₀, |u j|)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by linarith
  have hu_bound : ∀ m : ℕ, 1 ≤ m → |u m| ≤ B := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hlt : m < M₀
      · refine (Finset.single_le_sum (fun j _ ↦ abs_nonneg (u j))
          (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)
      · have hm_ge : M₀ ≤ m := by omega
        have hm2 : 2 ≤ m := by omega
        have hC_half : C_sum / (m : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < m)]
          have h1 : 2 * C_sum ≤ (M₀ : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 2)
          have h2 : (M₀ : ℝ) ≤ m := by exact_mod_cast hm_ge
          linarith
        have hstep : |-u m - 1| ≤ B * (C_sum / (m : ℝ)) := by
          rw [show -u m - 1 = -dCoeff α γ m / ((m : ℝ) * tCoeff α γ m) - 1 by dsimp [u]; ring,
            neg_dCoeff_div_sub_one_eq hα0 hα1 hγ hm]
          exact abs_sum_tCoeff_ratio_mul_le hB_pos.le (hsum_le hm2) fun j hj ↦
            ih j (Finset.mem_Ico.mp hj).2 (Finset.mem_Ico.mp hj).1
        have hum : |u m| ≤ 1 + |-u m - 1| := by
          have h1 : |u m| = |(-u m - 1) + 1| := by
            rw [show (-u m - 1) + 1 = -u m by ring, abs_neg]
          rw [h1]; exact (abs_add_le _ _).trans (by norm_num [add_comm])
        have hbc : B * (C_sum / (m : ℝ)) ≤ B / 2 :=
          (mul_le_mul_of_nonneg_left hC_half hB_pos.le).trans_eq (by ring)
        linarith
  refine ⟨B * C_sum, mul_pos hB_pos hC_sum, fun {m} hm2 ↦ ?_⟩
  rw [neg_dCoeff_div_sub_one_eq hα0 hα1 hγ (by omega : 1 ≤ m)]
  exact (abs_sum_tCoeff_ratio_mul_le hB_pos.le (hsum_le hm2) fun j hj ↦
    hu_bound j (Finset.mem_Ico.mp hj).1).trans_eq (by ring)

/-- Linear asymptotic comparison `-dCoeff α γ m / (m * tCoeff α γ m) - 1 = O(m⁻¹)` as `m → ∞`
for `0 < α < 1` and `0 < γ`. -/
theorem isBigO_neg_dCoeff_div_sub_one {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    (fun m : ℕ ↦ -dCoeff α γ m / ((m : ℝ) * tCoeff α γ m) - 1) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ)⁻¹) := by
  obtain ⟨C, _, hle⟩ := exists_abs_dCoeff_div_sub_one_le hα0 hα1 hγ
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  exact (hle hm).trans_eq (div_eq_mul_inv C (m : ℝ))

/-- Ratio limit `-dCoeff α γ m / (m * tCoeff α γ m) → 1` as `m → ∞`. -/
theorem tendsto_neg_dCoeff_div {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    Tendsto (fun m : ℕ ↦ -dCoeff α γ m / ((m : ℝ) * tCoeff α γ m)) atTop (𝓝 1) := by
  have h0 := (isBigO_neg_dCoeff_div_sub_one hα0 hα1 hγ).trans_tendsto
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa [sub_add_cancel] using h0.add_const 1

/-- Root-growth limit `n⁻¹ * |dCoeff α γ n|^(1/n) → 1 / (e * γ * log α⁻¹)` as `n → ∞`. -/
theorem tendsto_inv_mul_abs_dCoeff_rpow_inv {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * |dCoeff α γ n| ^ ((n : ℝ)⁻¹))
      atTop (𝓝 (1 / (Real.exp 1 * γ * Real.log α⁻¹))) := by
  have hratio : Tendsto (fun n : ℕ ↦
      (|dCoeff α γ n| / ((n : ℝ) * |tCoeff α γ n|)) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ ↦ |-dCoeff α γ n / ((n : ℝ) * tCoeff α γ n)|) atTop (𝓝 1) := by
      simpa using (tendsto_neg_dCoeff_div hα0 hα1 hγ).abs
    have hev : ∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) ≤ |dCoeff α γ n| / ((n : ℝ) * |tCoeff α γ n|) ∧
          |dCoeff α γ n| / ((n : ℝ) * |tCoeff α γ n|) ≤ 3 / 2 := by
      have hmem := (tendsto_nhds.mp hlim) (Set.Ioo (1 / 2 : ℝ) (3 / 2)) isOpen_Ioo (by norm_num)
      filter_upwards [hmem, eventually_ge_atTop 1] with n hn _
      simp only [Set.mem_preimage, Set.mem_Ioo] at hn
      have heq : |-dCoeff α γ n / ((n : ℝ) * tCoeff α γ n)| =
          |dCoeff α γ n| / ((n : ℝ) * |tCoeff α γ n|) := by
        rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [heq] at hn
      exact ⟨hn.1.le, hn.2.le⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_rpow_inv_nat (by norm_num : (0 : ℝ) < 1 / 2))
      (tendsto_const_rpow_inv_nat (by norm_num : (0 : ℝ) < 3 / 2))
      (hev.mono fun n hn ↦
        Real.rpow_le_rpow (by norm_num) hn.1 (inv_nonneg.mpr (Nat.cast_nonneg n)))
      (hev.mono fun n hn ↦
        Real.rpow_le_rpow (by positivity) hn.2 (inv_nonneg.mpr (Nat.cast_nonneg n)))
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) :=
    (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [one_div]
  have heq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * |dCoeff α γ n| ^ ((n : ℝ)⁻¹) =
        ((n : ℝ)⁻¹ * |tCoeff α γ n| ^ ((n : ℝ)⁻¹)) * (n : ℝ) ^ ((n : ℝ)⁻¹) *
          (|dCoeff α γ n| / ((n : ℝ) * |tCoeff α γ n|)) ^ ((n : ℝ)⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have htn : 0 < |tCoeff α γ n| := by
      rw [abs_tCoeff_eq hα0 hα1 hγ n]; exact neg_one_pow_mul_tCoeff_pos hα0 hα1 hγ n
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [Real.div_rpow (abs_nonneg _) (by positivity), Real.mul_rpow hn_pos.le htn.le]
    field_simp [(Real.rpow_pos_of_pos hn_pos _).ne', (Real.rpow_pos_of_pos htn _).ne']
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  simpa using ((tendsto_inv_mul_abs_tCoeff_rpow_inv hα0 hα1 hγ).mul hnat).mul hratio

/-- Root-growth limsup identity for `dCoeff α γ`:
`limsup_{n → ∞} n⁻¹ * |dCoeff α γ n|^(1/n) = 1 / (e * γ * log α⁻¹)`. -/
theorem limsup_inv_mul_abs_dCoeff_rpow_inv {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * |dCoeff α γ n| ^ ((n : ℝ)⁻¹)) atTop =
      1 / (Real.exp 1 * γ * Real.log α⁻¹) :=
  (tendsto_inv_mul_abs_dCoeff_rpow_inv hα0 hα1 hγ).limsup_eq

end DGrowth

/-! ### Proposition 4.7 (`fGrowth`, Eqs. (4.16)–(4.17)) and PPE divergence -/

section FGrowth

private lemma exists_abs_dCoeff_two_sided {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    let L : ℝ := Real.log α⁻¹
    let G : ℕ → ℝ := fun n ↦ Real.Gamma ((n : ℝ) + γ) / (γ * L) ^ n
    (∃ C_d > 0, ∀ {n : ℕ}, 1 ≤ n → |dCoeff α γ n| ≤ C_d * (n : ℝ) * G n) ∧
      (∃ c_d > 0, ∃ N_d : ℕ, 1 ≤ N_d ∧ ∀ {n : ℕ}, N_d ≤ n →
        c_d * (n : ℝ) * G n ≤ |dCoeff α γ n|) := by
  intro L G
  have hL : 0 < L := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  obtain ⟨c_t, hc_t, hlow_t⟩ := exists_mul_Gamma_div_le_abs_tCoeff hα0 hα1 hγ
  obtain ⟨C_t, hC_t, hhigh_t⟩ := exists_abs_tCoeff_le_mul_Gamma_div hα0 hα1 hγ
  have hlim := tendsto_neg_dCoeff_div hα0 hα1 hγ
  have hmem := (tendsto_nhds.mp hlim) (Set.Ioo (1 / 2 : ℝ) (3 / 2)) isOpen_Ioo (by norm_num)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hmem
  let N_d : ℕ := max N₀ 1
  have hN_d : 1 ≤ N_d := le_max_right _ _
  have h_mid : ∀ {n : ℕ}, N_d ≤ n →
      (1 / 2 : ℝ) * (n : ℝ) * |tCoeff α γ n| ≤ |dCoeff α γ n| ∧
        |dCoeff α γ n| ≤ (3 / 2 : ℝ) * (n : ℝ) * |tCoeff α γ n| := by
    intro n hn
    have hmem_n := hN₀ n ((le_max_left _ _).trans hn)
    simp only [Set.mem_Ioo] at hmem_n
    have hn_pos : (0 : ℝ) < n := by have : 1 ≤ n := hN_d.trans hn; positivity
    have htn_pos : 0 < |tCoeff α γ n| := by
      rw [abs_tCoeff_eq hα0 hα1 hγ n]; exact neg_one_pow_mul_tCoeff_pos hα0 hα1 hγ n
    have hratio : |dCoeff α γ n| / ((n : ℝ) * |tCoeff α γ n|) =
        |-dCoeff α γ n / ((n : ℝ) * tCoeff α γ n)| := by
      rw [abs_div, abs_neg, abs_mul, abs_of_nonneg hn_pos.le]
    have hpos_r : 0 < -dCoeff α γ n / ((n : ℝ) * tCoeff α γ n) := by linarith [hmem_n.1]
    rw [← abs_of_pos hpos_r, ← hratio] at hmem_n
    refine ⟨?_, ?_⟩
    · have := (le_div_iff₀ (mul_pos hn_pos htn_pos)).mp hmem_n.1.le; linarith
    · have := (div_le_iff₀ (mul_pos hn_pos htn_pos)).mp hmem_n.2.le; linarith
  let rat : ℕ → ℝ := fun n ↦ |dCoeff α γ n| / ((n : ℝ) * G n)
  let C_d : ℝ := max ((3 / 2 : ℝ) * C_t) (1 + ∑ n ∈ Finset.Ico 1 N_d, rat n)
  have hC_d : 0 < C_d := by positivity
  refine ⟨⟨C_d, hC_d, fun {n} hn ↦ ?_⟩,
    ⟨(1 / 2 : ℝ) * c_t, by positivity, N_d, hN_d, fun {n} hn ↦ ?_⟩⟩
  · by_cases hsm : n < N_d
    · have hleC : 1 + ∑ k ∈ Finset.Ico 1 N_d, rat k ≤ C_d := le_max_right _ _
      have hle : rat n ≤ C_d := (Finset.single_le_sum (fun k _ ↦ by dsimp [rat]; positivity)
        (Finset.mem_Ico.mpr ⟨hn, hsm⟩)).trans (by linarith)
      have hden : 0 < (n : ℝ) * G n := mul_pos (by positivity)
        (div_pos (Real.Gamma_pos_of_pos (by positivity)) (pow_pos (mul_pos hγ hL) n))
      simpa [rat, mul_assoc] using (div_le_iff₀ hden).mp hle
    · have hn_ge : N_d ≤ n := by omega
      calc
        |dCoeff α γ n| ≤ (3 / 2 : ℝ) * (n : ℝ) * |tCoeff α γ n| := (h_mid hn_ge).2
        _ ≤ (3 / 2 : ℝ) * (n : ℝ) * (C_t * G n) :=
            mul_le_mul_of_nonneg_left (hhigh_t hn) (by positivity)
        _ = ((3 / 2 : ℝ) * C_t) * (n : ℝ) * G n := by ring
        _ ≤ C_d * (n : ℝ) * G n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Nat.cast_nonneg n)) (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
                (pow_nonneg (mul_pos hγ hL).le n))
  · calc
      (1 / 2 : ℝ) * c_t * (n : ℝ) * G n
          = (1 / 2 : ℝ) * (n : ℝ) * (c_t * G n) := by ring
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) * |tCoeff α γ n| :=
          mul_le_mul_of_nonneg_left (hlow_t (hN_d.trans hn)) (by positivity)
      _ ≤ |dCoeff α γ n| := (h_mid hn).1

private lemma gamma_add_stirling_upper_mul {γ : ℝ} (hγ : 0 < γ) (p : ℕ) (hp : 1 ≤ p) :
    Real.Gamma ((p : ℝ) + γ) ≤
      (Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)) *
        (((p : ℝ) + γ) ^ ((p : ℝ) + γ - 1 / 2) * Real.exp (-((p : ℝ) + γ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) + γ := by positivity
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) + γ := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hst := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hp_pos
  have hexp : Real.exp (1 / (12 * ((p : ℝ) + γ))) ≤ Real.exp (1 / 12) := by
    rw [Real.exp_le_exp]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  calc
    Real.Gamma ((p : ℝ) + γ)
        ≤ Real.sqrt (2 * Real.pi) * ((p : ℝ) + γ) ^ ((p : ℝ) + γ - 1 / 2) *
            Real.exp (-((p : ℝ) + γ)) * Real.exp (1 / (12 * ((p : ℝ) + γ))) := hst.le
    _ ≤ Real.sqrt (2 * Real.pi) * ((p : ℝ) + γ) ^ ((p : ℝ) + γ - 1 / 2) *
          Real.exp (-((p : ℝ) + γ)) * Real.exp (1 / 12) := by gcongr
    _ = (Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)) *
          (((p : ℝ) + γ) ^ ((p : ℝ) + γ - 1 / 2) * Real.exp (-((p : ℝ) + γ))) := by ring

private lemma rpow_add_div_rpow_add_pow_le {γ : ℝ} (hγ : 0 < γ) {p n : ℕ}
    (hp : 1 ≤ p) (hpn : p < n) (hdvd : p ∣ n) :
    (((p : ℝ) + γ) / ((n : ℝ) + γ)) ^ n ≤
      ((p : ℝ) / (n : ℝ)) ^ n * (Real.exp γ) ^ (n / p) := by
  set d : ℕ := n / p
  have hpd : p * d = n := Nat.mul_div_cancel' hdvd
  have hp_pos : (0 : ℝ) < (p : ℝ) + γ := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hp.trans hpn.le)
  have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbase_ratio : ((p : ℝ) + γ) / ((n : ℝ) + γ) ≤ ((p : ℝ) / (n : ℝ)) * (1 + γ / (p : ℝ)) := by
    have heq : ((p : ℝ) / (n : ℝ)) * (1 + γ / (p : ℝ)) = ((p : ℝ) + γ) / (n : ℝ) := by
      field_simp [hpne]
    rw [heq]
    exact div_le_div_of_nonneg_left hp_pos.le hnpos (by linarith)
  have h1g_exp : (1 + γ / (p : ℝ)) ^ p ≤ Real.exp γ := by
    rw [add_comm (1 : ℝ)]
    have h1 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (γ / (p : ℝ))) p
    rw [← Real.exp_nat_mul] at h1
    simpa [mul_div_cancel₀ _ hpne] using h1
  calc
    (((p : ℝ) + γ) / ((n : ℝ) + γ)) ^ n
        ≤ (((p : ℝ) / (n : ℝ)) * (1 + γ / (p : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) hbase_ratio n
    _ = ((p : ℝ) / (n : ℝ)) ^ n * (1 + γ / (p : ℝ)) ^ (p * d) := by rw [mul_pow, hpd]
    _ = ((p : ℝ) / (n : ℝ)) ^ n * ((1 + γ / (p : ℝ)) ^ p) ^ d := by rw [pow_mul]
    _ ≤ ((p : ℝ) / (n : ℝ)) ^ n * (Real.exp γ) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1g_exp d) (by positivity)

private lemma gamma_pow_div_gamma_le {L γ : ℝ} (hL : 0 < L) (hγ : 0 < γ) {p n : ℕ}
    (hp : 1 ≤ p) (hpn : p < n) (hdvd : p ∣ n) :
    let G : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + γ) / (γ * L) ^ m
    let C_st : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)
    let F₀ : ℕ → ℝ := fun m ↦
      (max 1 (C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((m : ℝ)⁻¹)
    G p ^ (n / p) / G n ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) * (((p : ℝ) / (n : ℝ)) * F₀ p) ^ n := by
  intro G C_st F₀
  set d : ℕ := n / p
  have hpd : p * d = n := Nat.mul_div_cancel' hdvd
  have hG_eq : G p ^ d / G n = Real.Gamma ((p : ℝ) + γ) ^ d / Real.Gamma ((n : ℝ) + γ) := by
    dsimp [G]; rw [div_pow, ← pow_mul, hpd]
    have hne : (γ * L) ^ n ≠ 0 := pow_ne_zero n (mul_pos hγ hL).ne'
    field_simp [hne]
  rw [hG_eq]
  have hp_pos : (0 : ℝ) < (p : ℝ) + γ := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) + γ := by positivity
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) + γ := by linarith [Nat.one_le_cast (α := ℝ).mpr hp]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) + γ := by
    linarith [Nat.one_le_cast (α := ℝ).mpr (hp.trans hpn.le)]
  have hup_p := gamma_add_stirling_upper_mul hγ p hp
  have hlo_n := Real.sqrt_two_pi_mul_rpow_lt_Gamma hn_pos
  have hexp_ratio : Real.exp (-((p : ℝ) + γ)) ^ d / Real.exp (-((n : ℝ) + γ)) ≤ 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_one_iff]
    have hmul : (d : ℝ) * (p : ℝ) = n := by exact_mod_cast (mul_comm d p ▸ hpd)
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun hd0 ↦ by
      rw [hd0, mul_zero] at hpd; omega)
    nlinarith
  have hrpow_p : (((p : ℝ) + γ) ^ ((p : ℝ) + γ - 1 / 2)) ^ d =
      ((p : ℝ) + γ) ^ n * ((p : ℝ) + γ) ^ ((d : ℝ) * (γ - 1 / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_natCast ((p : ℝ) + γ) n,
      ← Real.rpow_add hp_pos]
    congr 1; have hmul : (p : ℝ) * (d : ℝ) = n := by exact_mod_cast hpd
    linarith
  have hrpow_p_le : ((p : ℝ) + γ) ^ ((d : ℝ) * (γ - 1 / 2)) ≤
      (((p : ℝ) + γ) ^ |γ - 1 / 2|) ^ d := by
    rw [← Real.rpow_natCast (((p : ℝ) + γ) ^ |γ - 1 / 2|) d, ← Real.rpow_mul hp_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1
      ((mul_le_mul_of_nonneg_right (le_abs_self (γ - 1 / 2)) (Nat.cast_nonneg d)).trans_eq'
        (mul_comm (γ - 1 / 2) d))
  have hrpow_n_inv : (((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2))⁻¹ ≤
      ((n : ℝ) + γ) * (((n : ℝ) + γ) ^ n)⁻¹ := by
    have hsplit : ((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) =
        ((n : ℝ) + γ) ^ n * ((n : ℝ) + γ) ^ (γ - 1 / 2) := by
      rw [← Real.rpow_natCast ((n : ℝ) + γ) n, ← Real.rpow_add hn_pos]; congr 1; ring
    rw [hsplit, mul_inv, ← Real.rpow_neg hn_pos.le, mul_comm ((((n : ℝ) + γ) ^ n)⁻¹)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : -(γ - 1 / 2) ≤ 1)
  have hpow_ratio := rpow_add_div_rpow_add_pow_le hγ hp hpn hdvd
  have hF0_pow : (C_st * Real.exp γ * ((p : ℝ) + γ) ^ |γ - 1 / 2|) ^ d ≤ F₀ p ^ n := by
    have h1 : C_st * Real.exp γ * ((p : ℝ) + γ) ^ |γ - 1 / 2| ≤ F₀ p ^ p := by
      have hp_ne : p ≠ 0 := by omega
      have hmax : max 1 (C_st * Real.exp γ * ((p : ℝ) + γ) ^ |γ - 1 / 2|) = F₀ p ^ p :=
        (Real.rpow_inv_natCast_pow (by positivity) hp_ne).symm
      rw [← hmax]; exact le_max_right _ _
    calc
      (C_st * Real.exp γ * ((p : ℝ) + γ) ^ |γ - 1 / 2|) ^ d
          ≤ (F₀ p ^ p) ^ d := pow_le_pow_left₀ (by positivity) h1 d
      _ = F₀ p ^ n := by rw [← pow_mul, hpd]
  have hnum : Real.Gamma ((p : ℝ) + γ) ^ d ≤
      C_st ^ d * ((p : ℝ) + γ) ^ n * (((p : ℝ) + γ) ^ |γ - 1 / 2|) ^ d *
        Real.exp (-((p : ℝ) + γ)) ^ d := by
    calc
      Real.Gamma ((p : ℝ) + γ) ^ d
          ≤ (C_st * (((p : ℝ) + γ) ^ ((p : ℝ) + γ - 1 / 2) * Real.exp (-((p : ℝ) + γ)))) ^ d :=
            pow_le_pow_left₀ (Real.Gamma_pos_of_pos hp_pos).le hup_p d
      _ = C_st ^ d * (((p : ℝ) + γ) ^ ((p : ℝ) + γ - 1 / 2)) ^ d *
            Real.exp (-((p : ℝ) + γ)) ^ d := by rw [mul_pow, mul_pow]; ring
      _ = C_st ^ d * (((p : ℝ) + γ) ^ n * ((p : ℝ) + γ) ^ ((d : ℝ) * (γ - 1 / 2))) *
            Real.exp (-((p : ℝ) + γ)) ^ d := by rw [hrpow_p]
      _ ≤ C_st ^ d * (((p : ℝ) + γ) ^ n * (((p : ℝ) + γ) ^ |γ - 1 / 2|) ^ d) *
            Real.exp (-((p : ℝ) + γ)) ^ d := by gcongr
      _ = _ := by ring
  calc
    Real.Gamma ((p : ℝ) + γ) ^ d / Real.Gamma ((n : ℝ) + γ)
        ≤ (C_st ^ d * ((p : ℝ) + γ) ^ n * (((p : ℝ) + γ) ^ |γ - 1 / 2|) ^ d *
              Real.exp (-((p : ℝ) + γ)) ^ d) /
            (Real.sqrt (2 * Real.pi) * ((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) *
              Real.exp (-((n : ℝ) + γ))) :=
          div_le_div₀ (by positivity) hnum (by positivity) hlo_n.le
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          ((((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2))⁻¹ * ((p : ℝ) + γ) ^ n) *
          (C_st * ((p : ℝ) + γ) ^ |γ - 1 / 2|) ^ d *
          (Real.exp (-((p : ℝ) + γ)) ^ d / Real.exp (-((n : ℝ) + γ))) := by
        rw [mul_pow]; ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
          ((((n : ℝ) + γ) * (((n : ℝ) + γ) ^ n)⁻¹) * ((p : ℝ) + γ) ^ n) *
          (C_st * ((p : ℝ) + γ) ^ |γ - 1 / 2|) ^ d * 1 := by gcongr
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) *
          (((p : ℝ) + γ) / ((n : ℝ) + γ)) ^ n *
          (C_st * ((p : ℝ) + γ) ^ |γ - 1 / 2|) ^ d := by rw [div_pow, mul_one]; ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) *
          (((p : ℝ) / (n : ℝ)) ^ n * (Real.exp γ) ^ d) *
          (C_st * ((p : ℝ) + γ) ^ |γ - 1 / 2|) ^ d := by gcongr
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) * ((p : ℝ) / (n : ℝ)) ^ n *
          (C_st * Real.exp γ * ((p : ℝ) + γ) ^ |γ - 1 / 2|) ^ d := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) * ((p : ℝ) / (n : ℝ)) ^ n * F₀ p ^ n := by
        gcongr
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) * (((p : ℝ) / (n : ℝ)) * F₀ p) ^ n := by
        rw [mul_pow]; ring

private lemma tendsto_F0_one {γ : ℝ} (hγ : 0 < γ) :
    let C_st : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)
    let F₀ : ℕ → ℝ := fun m ↦
      (max 1 (C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((m : ℝ)⁻¹)
    (∀ m : ℕ, 1 ≤ m → 1 ≤ F₀ m) ∧ Tendsto F₀ atTop (𝓝 1) := by
  intro C_st F₀
  have h1 : ∀ m : ℕ, 1 ≤ m → 1 ≤ F₀ m := fun m _ ↦
    Real.one_le_rpow (le_max_left _ _) (inv_nonneg.mpr (Nat.cast_nonneg m))
  have hA : Tendsto (fun m : ℕ ↦
      (C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|) ^ ((m : ℝ)⁻¹)) atTop (𝓝 1) := by
    have heq : ∀ᶠ m : ℕ in atTop,
        (C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|) ^ ((m : ℝ)⁻¹) =
          (C_st * Real.exp γ) ^ ((m : ℝ)⁻¹) *
            ((m : ℝ) + γ) ^ (|γ - 1 / 2| / (m : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with m _
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← div_eq_mul_inv]
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    simpa using (tendsto_const_rpow_inv_nat (by positivity : 0 < C_st * Real.exp γ)).mul
      (tendsto_add_const_rpow_inv_nat γ |γ - 1 / 2|)
  have hmax : Tendsto (fun m : ℕ ↦ max (1 : ℝ)
      ((C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|) ^ ((m : ℝ)⁻¹))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).max hA
  refine ⟨h1, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax
    (eventually_ge_atTop 1 |>.mono fun m hm ↦ h1 m hm) ?_⟩
  filter_upwards [eventually_ge_atTop 1] with m _
  dsimp [F₀]
  rcases le_total 1 (C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|) with hle | hge
  · rw [max_eq_right hle]; exact le_max_right _ _
  · rw [max_eq_left hge, Real.one_rpow]; exact le_max_left _ _

private lemma fCoeff_v_step_le {α γ C_d : ℝ} (hL : 0 < Real.log α⁻¹) (hγ : 0 < γ)
    (hd : ∀ {n : ℕ}, 1 ≤ n → |dCoeff α γ n| ≤
      C_d * (n : ℝ) * (Real.Gamma ((n : ℝ) + γ) / (γ * Real.log α⁻¹) ^ n))
    {n : ℕ} (hn : 1 ≤ n) :
    let G : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + γ) / (γ * Real.log α⁻¹) ^ m
    let C_st : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)
    let F₀ : ℕ → ℝ := fun m ↦
      (max 1 (C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((m : ℝ)⁻¹)
    let v : ℕ → ℝ := fun m ↦ |fCoeff α γ m| / G m
    let w : ℕ → ℝ := fun m ↦ (max 1 (v m)) ^ ((m : ℝ)⁻¹)
    v n ≤ C_d + (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) *
      ∑ p ∈ n.divisors.erase n, ((p : ℝ) / (n : ℝ)) * (((p : ℝ) / (n : ℝ)) * F₀ p * w p) ^ n := by
  intro G C_st F₀ v w
  have hn_pos : (0 : ℝ) < n := by positivity
  have hGn_pos : 0 < G n := div_pos (Real.Gamma_pos_of_pos (by positivity))
    (pow_pos (mul_pos hγ hL) n)
  have hbase := div_le_div_of_nonneg_right (abs_natCast_mul_fCoeff_le α γ hn)
    (mul_pos hn_pos hGn_pos).le
  have hterm : ∀ p ∈ n.divisors.erase n,
      (p : ℝ) * |fCoeff α γ p| ^ (n / p) / ((n : ℝ) * G n) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) *
          (((p : ℝ) / (n : ℝ)) * (((p : ℝ) / (n : ℝ)) * F₀ p * w p) ^ n) := by
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    have hdvd := Nat.dvd_of_mem_divisors hmem.2
    have hp1 : 1 ≤ p := Nat.pos_of_dvd_of_pos hdvd hn
    have hpn : p < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) hmem.1
    have hpd : p * (n / p) = n := Nat.mul_div_cancel' hdvd
    have hGp_pos : 0 < G p := div_pos (Real.Gamma_pos_of_pos (by positivity))
      (pow_pos (mul_pos hγ hL) p)
    have hf_le : |fCoeff α γ p| ≤ w p ^ p * G p := by
      have hmax : max 1 (v p) = w p ^ p := (Real.rpow_inv_natCast_pow (by positivity)
        (by omega : p ≠ 0)).symm
      have hvp : |fCoeff α γ p| = v p * G p := (div_mul_cancel₀ _ hGp_pos.ne').symm
      rw [hvp, ← hmax]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hGp_pos.le
    have hG_ratio := gamma_pow_div_gamma_le hL hγ hp1 hpn hdvd
    have hw_nn : 0 ≤ w p := Real.rpow_nonneg (by positivity) _
    calc
      (p : ℝ) * |fCoeff α γ p| ^ (n / p) / ((n : ℝ) * G n)
          ≤ (p : ℝ) * (w p ^ p * G p) ^ (n / p) / ((n : ℝ) * G n) := by gcongr
      _ = ((p : ℝ) / (n : ℝ)) * (G p ^ (n / p) / G n) * w p ^ n := by
          rw [mul_pow, ← pow_mul, hpd]; ring
      _ ≤ ((p : ℝ) / (n : ℝ)) * ((Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) *
            (((p : ℝ) / (n : ℝ)) * F₀ p) ^ n) * w p ^ n := by gcongr
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) *
            (((p : ℝ) / (n : ℝ)) * (((p : ℝ) / (n : ℝ)) * F₀ p * w p) ^ n) := by
          rw [mul_pow]; ring
  calc
    v n = (n : ℝ) * |fCoeff α γ n| / ((n : ℝ) * G n) := by
        dsimp [v]; field_simp [hn_pos.ne']
    _ ≤ (|dCoeff α γ n| + ∑ p ∈ n.divisors.erase n, (p : ℝ) * |fCoeff α γ p| ^ (n / p)) /
          ((n : ℝ) * G n) := hbase
    _ = |dCoeff α γ n| / ((n : ℝ) * G n) +
          ∑ p ∈ n.divisors.erase n, (p : ℝ) * |fCoeff α γ p| ^ (n / p) / ((n : ℝ) * G n) := by
        rw [add_div, Finset.sum_div]
    _ ≤ C_d + ∑ p ∈ n.divisors.erase n, (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) *
          (((p : ℝ) / (n : ℝ)) * (((p : ℝ) / (n : ℝ)) * F₀ p * w p) ^ n) := by
        refine add_le_add ((div_le_iff₀ (mul_pos hn_pos hGn_pos)).mpr (by linarith [hd hn]))
          (Finset.sum_le_sum hterm)
    _ = C_d + (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) *
          ∑ p ∈ n.divisors.erase n, ((p : ℝ) / (n : ℝ)) * (((p : ℝ) / (n : ℝ)) * F₀ p * w p) ^ n :=
        by rw [Finset.mul_sum]

private lemma proper_divisor_half_le {n p : ℕ} (hn : 1 ≤ n) (hp : p ∈ n.divisors.erase n) :
    (p : ℝ) / (n : ℝ) ≤ 1 / 2 := by
  have hmem := Finset.mem_erase.mp hp
  have hdvd := Nat.dvd_of_mem_divisors hmem.2
  have hp1 : 1 ≤ p := Nat.pos_of_dvd_of_pos hdvd hn
  have hpn : p < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) hmem.1
  obtain ⟨d, hd⟩ := hdvd
  have hd2 : 2 ≤ d := by nlinarith
  have h2p : 2 * p ≤ n := by nlinarith
  rw [div_le_div_iff₀ (by positivity) two_pos]
  exact_mod_cast (by omega : p * 2 ≤ 1 * n)

private lemma exists_nat_threshold_poly_rpow {C_d γ r : ℝ} (hγ : 0 < γ)
    (hr0 : 0 < r) (hr1 : r < 1) (P : ℕ) (S : ℝ) :
    ∃ N : ℕ, P ≤ N ∧ 1 ≤ N ∧ ∀ {n : ℕ}, N ≤ n →
      C_d ≤ (1 / 2 : ℝ) * (4 / 3 : ℝ) ^ n ∧
        (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) * (n : ℝ) * r ^ n ≤ 1 / 2 ∧
        (P : ℝ) / (n : ℝ) * S ≤ 1 / 2 := by
  have h1 : Tendsto (fun n : ℕ ↦ C_d / (4 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C_d)).mul hpow.inv_tendsto_atTop
  have h2 : Tendsto (fun n : ℕ ↦
      (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) * (n : ℝ) * r ^ n) atTop (𝓝 0) := by
    have h_sq := tendsto_add_const_sq_mul_rpow_zero (γ := γ) hr0 hr1
    have h_lim : Tendsto (fun n : ℕ ↦
        (Real.sqrt (2 * Real.pi))⁻¹ * (((n : ℝ) + γ) ^ 2 * r ^ n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using h_sq.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hle : (n : ℝ) ≤ (n : ℝ) + γ := by linarith
    have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) * r ^ n := by positivity
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) * (n : ℝ) * r ^ n
          = (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) * r ^ n * (n : ℝ) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) * r ^ n * ((n : ℝ) + γ) :=
          mul_le_mul_of_nonneg_left hle hnn
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (((n : ℝ) + γ) ^ 2 * r ^ n) := by ring
  have h3 : Tendsto (fun n : ℕ ↦ (P : ℝ) / (n : ℝ) * S) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_const_nhds (x := (P : ℝ))).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul_const S
  have hev1 := h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hev2 := h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hev3 := h3.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Filter.eventually_atTop] at hev1 hev2 hev3
  obtain ⟨N₁, hN₁⟩ := hev1; obtain ⟨N₂, hN₂⟩ := hev2; obtain ⟨N₃, hN₃⟩ := hev3
  refine ⟨max (max P 1) (max N₁ (max N₂ N₃)),
    (le_max_left P 1).trans (le_max_left _ _), (le_max_right P 1).trans (le_max_left _ _),
    fun {n} hn ↦ ?_⟩
  have hA := hN₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hB := hN₂ n
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hC := hN₃ n
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  exact ⟨(div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 4 / 3) n)).mp hA, hB, hC⟩

private lemma step_w_le_of_bounds {α γ C_d M : ℝ} (hL : 0 < Real.log α⁻¹) (hγ : 0 < γ)
    (hd : ∀ {n : ℕ}, 1 ≤ n → |dCoeff α γ n| ≤
      C_d * (n : ℝ) * (Real.Gamma ((n : ℝ) + γ) / (γ * Real.log α⁻¹) ^ n))
    (hM : 4 / 3 ≤ M) {n : ℕ} (hn : 1 ≤ n)
    (h1 : C_d ≤ (1 / 2 : ℝ) * (4 / 3 : ℝ) ^ n)
    (h2 : (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) * (n : ℝ) * (8 / 9 : ℝ) ^ n ≤ 1 / 2)
    (hw_step : ∀ p ∈ n.divisors.erase n,
      ((p : ℝ) / (n : ℝ)) *
        ((max 1 (Real.sqrt (2 * Real.pi) * Real.exp (1 / 12) * Real.exp γ *
          ((p : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((p : ℝ)⁻¹)) *
        ((max 1 (|fCoeff α γ p| / (Real.Gamma ((p : ℝ) + γ) / (γ * Real.log α⁻¹) ^ p))) ^
          ((p : ℝ)⁻¹)) ≤ (8 / 9 : ℝ) * M) :
    (max 1 (|fCoeff α γ n| / (Real.Gamma ((n : ℝ) + γ) / (γ * Real.log α⁻¹) ^ n))) ^
      ((n : ℝ)⁻¹) ≤ M := by
  have hv := fCoeff_v_step_le hL hγ hd hn
  set G : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + γ) / (γ * Real.log α⁻¹) ^ m
  set C_st : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)
  set F₀ : ℕ → ℝ := fun m ↦ (max 1 (C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((m : ℝ)⁻¹)
  set v : ℕ → ℝ := fun m ↦ |fCoeff α γ m| / G m
  set w : ℕ → ℝ := fun m ↦ (max 1 (v m)) ^ ((m : ℝ)⁻¹)
  have hM_pos : 0 < M := by linarith
  have hsum_le : ∑ p ∈ n.divisors.erase n,
      ((p : ℝ) / (n : ℝ)) * (((p : ℝ) / (n : ℝ)) * F₀ p * w p) ^ n ≤
      (n : ℝ) * ((8 / 9 : ℝ) * M) ^ n := by
    have hcard : ((n.divisors.erase n).card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _ |>.trans
        (fun x hx ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hx) hn,
          Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hx)⟩)) |>.trans (by simp))
    calc
      ∑ p ∈ n.divisors.erase n, ((p : ℝ) / (n : ℝ)) * (((p : ℝ) / (n : ℝ)) * F₀ p * w p) ^ n
          ≤ ∑ _p ∈ n.divisors.erase n, ((8 / 9 : ℝ) * M) ^ n := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hpn_le := (proper_divisor_half_le hn hp).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
            have hw_p : ((p : ℝ) / (n : ℝ)) * F₀ p * w p ≤ (8 / 9 : ℝ) * M := hw_step p hp
            have hpow : (((p : ℝ) / (n : ℝ)) * F₀ p * w p) ^ n ≤ ((8 / 9 : ℝ) * M) ^ n :=
              pow_le_pow_left₀ (by positivity) hw_p n
            exact (mul_le_of_le_one_left (by positivity) hpn_le).trans hpow
      _ = ((n.divisors.erase n).card : ℝ) * ((8 / 9 : ℝ) * M) ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((8 / 9 : ℝ) * M) ^ n := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hv_le_Mn : v n ≤ M ^ n := by
    have h1' : C_d ≤ (1 / 2 : ℝ) * M ^ n :=
      h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hM n) (by norm_num))
    have h2' : (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) *
        ∑ p ∈ n.divisors.erase n, ((p : ℝ) / (n : ℝ)) * (((p : ℝ) / (n : ℝ)) * F₀ p * w p) ^ n ≤
        (1 / 2 : ℝ) * M ^ n := by
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) *
            ∑ p ∈ n.divisors.erase n,
              ((p : ℝ) / (n : ℝ)) * (((p : ℝ) / (n : ℝ)) * F₀ p * w p) ^ n
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) *
                ((n : ℝ) * ((8 / 9 : ℝ) * M) ^ n) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) * (n : ℝ) * (8 / 9 : ℝ) ^ n) * M ^ n := by
            rw [mul_pow]; ring
        _ ≤ (1 / 2 : ℝ) * M ^ n := mul_le_mul_of_nonneg_right h2 (pow_nonneg hM_pos.le n)
    linarith [hv]
  have hmax_le : max 1 (v n) ≤ M ^ n := max_le (one_le_pow₀ (by linarith)) hv_le_Mn
  calc
    (max 1 (v n)) ^ ((n : ℝ)⁻¹) ≤ (M ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hmax_le (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = M := Real.pow_rpow_inv_natCast hM_pos.le (by omega)

private lemma mul_two_thirds_le_eight_ninths_max (W : ℝ) :
    (2 / 3 : ℝ) * W ≤ (8 / 9 : ℝ) * max (4 / 3 : ℝ) ((3 / 4 : ℝ) * W) := by
  by_cases h : (4 / 3 : ℝ) ≤ (3 / 4 : ℝ) * W
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left (le_of_not_ge h)]; linarith

private lemma prefix_F0_mul_w_step_le {α γ : ℝ} {P n p : ℕ} (hp1 : 1 ≤ p) (hpP : p < P) :
    let G : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + γ) / (γ * Real.log α⁻¹) ^ m
    let C_st : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)
    let F₀ : ℕ → ℝ := fun m ↦
      (max 1 (C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((m : ℝ)⁻¹)
    let w : ℕ → ℝ := fun m ↦ (max 1 (|fCoeff α γ m| / G m)) ^ ((m : ℝ)⁻¹)
    ((p : ℝ) / (n : ℝ)) * F₀ p * w p ≤ (P : ℝ) / (n : ℝ) * ∑ q ∈ Finset.Ico 1 P, F₀ q * w q := by
  intro G C_st F₀ w
  have hnn : ∀ q : ℕ, 0 ≤ F₀ q * w q := fun q ↦
    mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
      (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  have hle_sum := Finset.single_le_sum (fun q _ ↦ hnn q) (Finset.mem_Ico.mpr ⟨hp1, hpP⟩)
  rw [mul_assoc]
  exact mul_le_mul (div_le_div_of_nonneg_right (by exact_mod_cast hpP.le) (Nat.cast_nonneg n))
    hle_sum (hnn p) (by positivity)

private lemma exists_w_initial_bound {α γ C_d : ℝ} (hL : 0 < Real.log α⁻¹) (hγ : 0 < γ)
    (hd : ∀ {n : ℕ}, 1 ≤ n → |dCoeff α γ n| ≤
      C_d * (n : ℝ) * (Real.Gamma ((n : ℝ) + γ) / (γ * Real.log α⁻¹) ^ n))
    {P₀ : ℕ}
    (hP₀ : ∀ p, P₀ ≤ p → (max 1 (Real.sqrt (2 * Real.pi) * Real.exp (1 / 12) * Real.exp γ *
      ((p : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((p : ℝ)⁻¹) ≤ 4 / 3) :
    let G : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + γ) / (γ * Real.log α⁻¹) ^ m
    let w : ℕ → ℝ := fun m ↦ (max 1 (|fCoeff α γ m| / G m)) ^ ((m : ℝ)⁻¹)
    ∃ W₀ : ℝ, 4 / 3 ≤ W₀ ∧ ∀ n : ℕ, 1 ≤ n → w n ≤ W₀ := by
  intro G w
  set C_st : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)
  set F₀ : ℕ → ℝ := fun m ↦
    (max 1 (C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((m : ℝ)⁻¹)
  obtain ⟨N₁, _, _, hN₁⟩ := exists_nat_threshold_poly_rpow (C_d := C_d) hγ
    (by norm_num : (0 : ℝ) < 8 / 9) (by norm_num : (8 / 9 : ℝ) < 1) P₀
    (∑ q ∈ Finset.Ico 1 P₀, F₀ q * w q)
  set W₀ : ℝ := max (4 / 3 : ℝ) (1 + ∑ j ∈ Finset.Ico 1 N₁, w j)
  refine ⟨W₀, le_max_left _ _, fun n hn ↦ ?_⟩
  have hW₀_43 : 4 / 3 ≤ W₀ := le_max_left _ _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < N₁
    · refine (Finset.single_le_sum (f := w) (fun j _ ↦ Real.rpow_nonneg (by positivity) _)
        (Finset.mem_Ico.mpr ⟨hn, hlt⟩)).trans
        ((le_add_of_nonneg_left zero_le_one).trans (le_max_right (4 / 3 : ℝ) _))
    · obtain ⟨h1, h2, h3⟩ := hN₁ (by omega : N₁ ≤ n)
      refine step_w_le_of_bounds hL hγ hd hW₀_43 hn h1 h2 fun p hp ↦ ?_
      have hpn := proper_divisor_half_le hn hp
      have hmem := Finset.mem_erase.mp hp
      have hdvd := Nat.dvd_of_mem_divisors hmem.2
      have hp1 : 1 ≤ p := Nat.pos_of_dvd_of_pos hdvd hn
      have hplt : p < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) hmem.1
      by_cases hpP : p < P₀
      · have hstep := prefix_F0_mul_w_step_le (α := α) (γ := γ) (n := n) hp1 hpP
        have : (1 / 2 : ℝ) ≤ (8 / 9 : ℝ) * W₀ := by linarith
        simpa [C_st, mul_assoc] using (hstep.trans h3).trans this
      · have hFp : F₀ p ≤ 4 / 3 := hP₀ p (by omega)
        have hwp : w p ≤ W₀ := ih p hplt hp1
        have hw_nn : 0 ≤ w p := Real.rpow_nonneg (by positivity) _
        calc
          ((p : ℝ) / (n : ℝ)) * (max 1 (C_st * Real.exp γ * ((p : ℝ) + γ) ^ |γ - 1 / 2|)) ^
              ((p : ℝ)⁻¹) * w p
              = ((p : ℝ) / (n : ℝ)) * F₀ p * w p := rfl
          _ ≤ (1 / 2 : ℝ) * (4 / 3 : ℝ) * W₀ :=
              mul_le_mul (mul_le_mul hpn hFp (Real.rpow_nonneg (by positivity) _) (by norm_num))
                hwp hw_nn (by positivity)
          _ = (2 / 3 : ℝ) * W₀ := by ring
          _ ≤ (8 / 9 : ℝ) * W₀ := by linarith

private lemma descent_w_step {α γ C_d : ℝ} (hL : 0 < Real.log α⁻¹) (hγ : 0 < γ)
    (hd : ∀ {n : ℕ}, 1 ≤ n → |dCoeff α γ n| ≤
      C_d * (n : ℝ) * (Real.Gamma ((n : ℝ) + γ) / (γ * Real.log α⁻¹) ^ n))
    {P₀ : ℕ}
    (hP₀ : ∀ p, P₀ ≤ p → (max 1 (Real.sqrt (2 * Real.pi) * Real.exp (1 / 12) * Real.exp γ *
      ((p : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((p : ℝ)⁻¹) ≤ 4 / 3)
    (W : ℝ) (N : ℕ)
    (hNw : ∀ n, N ≤ n → (max 1 (|fCoeff α γ n| /
      (Real.Gamma ((n : ℝ) + γ) / (γ * Real.log α⁻¹) ^ n))) ^ ((n : ℝ)⁻¹) ≤ W) :
    ∃ N' : ℕ, 1 ≤ N' ∧ ∀ n, N' ≤ n →
      (max 1 (|fCoeff α γ n| /
        (Real.Gamma ((n : ℝ) + γ) / (γ * Real.log α⁻¹) ^ n))) ^ ((n : ℝ)⁻¹) ≤
        max (4 / 3 : ℝ) ((3 / 4 : ℝ) * W) := by
  set G : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + γ) / (γ * Real.log α⁻¹) ^ m
  set C_st : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)
  set F₀ : ℕ → ℝ := fun m ↦
    (max 1 (C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((m : ℝ)⁻¹)
  set w : ℕ → ℝ := fun m ↦ (max 1 (|fCoeff α γ m| / G m)) ^ ((m : ℝ)⁻¹)
  set P : ℕ := max P₀ N
  obtain ⟨N', _, hN'1, hN'⟩ := exists_nat_threshold_poly_rpow (C_d := C_d) hγ
    (by norm_num : (0 : ℝ) < 8 / 9) (by norm_num : (8 / 9 : ℝ) < 1) P
    (∑ q ∈ Finset.Ico 1 P, F₀ q * w q)
  refine ⟨N', hN'1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hN'1.trans hn
  obtain ⟨h1, h2, h3⟩ := hN' hn
  refine step_w_le_of_bounds hL hγ hd (le_max_left _ _) hn1 h1 h2 fun p hp ↦ ?_
  have hpn := proper_divisor_half_le hn1 hp
  have hmem := Finset.mem_erase.mp hp
  have hdvd := Nat.dvd_of_mem_divisors hmem.2
  have hp1 : 1 ≤ p := Nat.pos_of_dvd_of_pos hdvd hn1
  by_cases hpP : p < P
  · have hstep := prefix_F0_mul_w_step_le (α := α) (γ := γ) (n := n) hp1 hpP
    have hhalf : (1 / 2 : ℝ) ≤ (8 / 9 : ℝ) * max (4 / 3 : ℝ) ((3 / 4 : ℝ) * W) := by
      linarith [le_max_left (4 / 3 : ℝ) ((3 / 4 : ℝ) * W)]
    simpa [C_st, mul_assoc] using (hstep.trans h3).trans hhalf
  · have hFp : F₀ p ≤ 4 / 3 := hP₀ p (le_trans (le_max_left P₀ N) (by omega))
    have hwp : w p ≤ W := hNw p (le_trans (le_max_right P₀ N) (by omega))
    have hw_nn : 0 ≤ w p := Real.rpow_nonneg (by positivity) _
    calc
      ((p : ℝ) / (n : ℝ)) * (max 1 (C_st * Real.exp γ * ((p : ℝ) + γ) ^ |γ - 1 / 2|)) ^
          ((p : ℝ)⁻¹) * w p
          ≤ (1 / 2 : ℝ) * (4 / 3 : ℝ) * W :=
            mul_le_mul (mul_le_mul hpn hFp (Real.rpow_nonneg (by positivity) _) (by norm_num))
              hwp hw_nn (by positivity)
      _ = (2 / 3 : ℝ) * W := by ring
      _ ≤ (8 / 9 : ℝ) * max (4 / 3 : ℝ) ((3 / 4 : ℝ) * W) :=
          mul_two_thirds_le_eight_ninths_max W

private lemma exists_w_eventually_four_thirds {α γ C_d : ℝ} (hL : 0 < Real.log α⁻¹) (hγ : 0 < γ)
    (hd : ∀ {n : ℕ}, 1 ≤ n → |dCoeff α γ n| ≤
      C_d * (n : ℝ) * (Real.Gamma ((n : ℝ) + γ) / (γ * Real.log α⁻¹) ^ n)) :
    let G : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + γ) / (γ * Real.log α⁻¹) ^ m
    let w : ℕ → ℝ := fun m ↦ (max 1 (|fCoeff α γ m| / G m)) ^ ((m : ℝ)⁻¹)
    ∃ N_s : ℕ, 1 ≤ N_s ∧ ∀ n, N_s ≤ n → w n ≤ 4 / 3 := by
  intro G w
  set C_st : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)
  set F₀ : ℕ → ℝ := fun m ↦ (max 1 (C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((m : ℝ)⁻¹)
  obtain ⟨_, hF_lim⟩ := tendsto_F0_one hγ
  have hF_43 : ∀ᶠ p : ℕ in atTop, F₀ p ≤ 4 / 3 :=
    hF_lim.eventually_le_const (by norm_num : (1 : ℝ) < 4 / 3)
  rw [Filter.eventually_atTop] at hF_43
  obtain ⟨P₀, hP₀⟩ := hF_43
  obtain ⟨W₀, hW₀_43, hw₀⟩ := exists_w_initial_bound hL hγ hd hP₀
  have hiter : ∀ k : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n →
      w n ≤ max (4 / 3 : ℝ) ((3 / 4 : ℝ) ^ k * W₀) := by
    intro k; induction k with
    | zero => exact ⟨1, le_rfl, fun n hn ↦ by
        rw [pow_zero, one_mul]; exact (hw₀ n hn).trans (le_max_right _ _)⟩
    | succ k ih =>
      obtain ⟨N, _, hNw⟩ := ih
      obtain ⟨N', hN', hNw'⟩ := descent_w_step hL hγ hd hP₀ _ N hNw
      refine ⟨N', hN', fun n hn ↦ (hNw' n hn).trans (max_le (le_max_left _ _) ?_)⟩
      rcases le_total (4 / 3 : ℝ) ((3 / 4 : ℝ) ^ k * W₀) with hle | hge
      · rw [max_eq_right hle]
        exact (le_of_eq (by rw [pow_succ', mul_assoc])).trans (le_max_right _ _)
      · rw [max_eq_left hge]
        exact le_trans (by norm_num) (le_max_left (4 / 3 : ℝ) _)
  have hpow34 : Tendsto (fun k : ℕ ↦ (3 / 4 : ℝ) ^ k * W₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const W₀
  have hk_ev := hpow34.eventually_le_const (by norm_num : (0 : ℝ) < 4 / 3)
  rw [Filter.eventually_atTop] at hk_ev
  obtain ⟨k₀, hk₀⟩ := hk_ev
  obtain ⟨N_s, hN_s, hNw_s⟩ := hiter k₀
  exact ⟨N_s, hN_s, fun n hn ↦ (hNw_s n hn).trans (max_le le_rfl (hk₀ k₀ le_rfl))⟩

private lemma exists_abs_fCoeff_le_mul_Gamma_div {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    ∃ M_f > 0, ∀ {n : ℕ}, 1 ≤ n →
      |fCoeff α γ n| ≤ M_f * (Real.Gamma ((n : ℝ) + γ) / (Real.log α⁻¹ * γ) ^ n) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  obtain ⟨⟨C_d, hC_d, hd⟩, _⟩ := exists_abs_dCoeff_two_sided hα0 hα1 hγ
  set G : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + γ) / (γ * Real.log α⁻¹) ^ m
  set C_st : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)
  set F₀ : ℕ → ℝ := fun m ↦
    (max 1 (C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((m : ℝ)⁻¹)
  set v : ℕ → ℝ := fun m ↦ |fCoeff α γ m| / G m
  set w : ℕ → ℝ := fun m ↦ (max 1 (v m)) ^ ((m : ℝ)⁻¹)
  obtain ⟨_, hF_lim⟩ := tendsto_F0_one hγ
  obtain ⟨N_s, _, hw_43⟩ := exists_w_eventually_four_thirds hL hγ hd
  have hF_54 : ∀ᶠ p : ℕ in atTop, F₀ p ≤ 5 / 4 :=
    hF_lim.eventually_le_const (by norm_num : (1 : ℝ) < 5 / 4)
  rw [Filter.eventually_atTop] at hF_54
  obtain ⟨P'₀, hP'₀⟩ := hF_54
  set P' : ℕ := max P'₀ N_s
  obtain ⟨N₂, _, hN₂_1, hN₂⟩ := exists_nat_threshold_poly_rpow (C_d := C_d) hγ
    (by norm_num : (0 : ℝ) < 5 / 6) (by norm_num : (5 / 6 : ℝ) < 1) P'
    (∑ q ∈ Finset.Ico 1 P', F₀ q * w q)
  have hv_large : ∀ n, N₂ ≤ n → v n ≤ C_d + 1 := fun n hn ↦ by
    have hn1 : 1 ≤ n := hN₂_1.trans hn
    obtain ⟨_, h2, h3⟩ := hN₂ hn
    have hv_step := fCoeff_v_step_le hL hγ hd hn1
    have hcard : ((n.divisors.erase n).card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _ |>.trans
        (fun x hx ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hx) hn1,
          Nat.le_of_dvd hn1 (Nat.dvd_of_mem_divisors hx)⟩)) |>.trans (by simp))
    have hsum_le : ∑ p ∈ n.divisors.erase n,
        ((p : ℝ) / (n : ℝ)) * (((p : ℝ) / (n : ℝ)) * F₀ p * w p) ^ n ≤
          (n : ℝ) * (5 / 6 : ℝ) ^ n := by
      calc
        ∑ p ∈ n.divisors.erase n, ((p : ℝ) / (n : ℝ)) * (((p : ℝ) / (n : ℝ)) * F₀ p * w p) ^ n
            ≤ ∑ _p ∈ n.divisors.erase n, (5 / 6 : ℝ) ^ n := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hpn := proper_divisor_half_le hn1 hp
              have hmem := Finset.mem_erase.mp hp
              have hp1 : 1 ≤ p := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hmem.2) hn1
              have hbase : ((p : ℝ) / (n : ℝ)) * F₀ p * w p ≤ 5 / 6 := by
                by_cases hpP : p < P'
                · exact ((prefix_F0_mul_w_step_le (α := α) (γ := γ) (n := n) hp1 hpP).trans
                    h3).trans (by norm_num)
                · have hFp : F₀ p ≤ 5 / 4 := hP'₀ p (le_trans (le_max_left P'₀ N_s) (by omega))
                  have hwp : w p ≤ 4 / 3 := hw_43 p (le_trans (le_max_right P'₀ N_s) (by omega))
                  calc
                    ((p : ℝ) / (n : ℝ)) * F₀ p * w p ≤ (1 / 2 : ℝ) * (5 / 4 : ℝ) * (4 / 3 : ℝ) :=
                        mul_le_mul (mul_le_mul hpn hFp (Real.rpow_nonneg (by positivity) _)
                          (by norm_num)) hwp (Real.rpow_nonneg (by positivity) _) (by positivity)
                    _ = 5 / 6 := by ring
              exact (mul_le_of_le_one_left (by positivity) (hpn.trans (by norm_num))).trans
                (pow_le_pow_left₀ (by positivity) hbase n)
        _ = ((n.divisors.erase n).card : ℝ) * (5 / 6 : ℝ) ^ n := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (5 / 6 : ℝ) ^ n := mul_le_mul_of_nonneg_right hcard (by positivity)
    have hmul_le : (Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) *
        ∑ p ∈ n.divisors.erase n,
          ((p : ℝ) / (n : ℝ)) * (((p : ℝ) / (n : ℝ)) * F₀ p * w p) ^ n ≤ 1 := by
      refine ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)).trans
        (h2.trans (by norm_num))
    linarith [hv_step]
  set M_f : ℝ := max (C_d + 1) (1 + ∑ j ∈ Finset.Ico 1 N₂, v j)
  refine ⟨M_f, by positivity, fun {n} hn ↦ ?_⟩
  have hGn_pos : 0 < G n := div_pos (Real.Gamma_pos_of_pos (by positivity))
    (pow_pos (mul_pos hγ hL) n)
  have hvn : v n ≤ M_f := by
    by_cases hsm : n < N₂
    · exact (Finset.single_le_sum (fun j _ ↦ by dsimp [v]; positivity)
        (Finset.mem_Ico.mpr ⟨hn, hsm⟩)).trans
        ((le_add_of_nonneg_left zero_le_one).trans (le_max_right (C_d + 1) _))
    · exact (hv_large n (by omega)).trans (le_max_left _ _)
  have heq : Real.Gamma ((n : ℝ) + γ) / (Real.log α⁻¹ * γ) ^ n = G n := by
    dsimp [G]; rw [mul_comm (Real.log α⁻¹) γ]
  rw [heq, ← div_le_iff₀ hGn_pos]
  exact hvn

private lemma small_p_gamma_rpow_bound {M_small γ L r : ℝ} (hM : 0 ≤ M_small) (hγ : 0 < γ)
    (hL : 0 < L) (hr : 0 < r) {n : ℕ} (hn1 : 1 ≤ n)
    (hT : M_small * γ * L * Real.exp 1 / r ≤ (n : ℝ) + γ) :
    (M_small * γ * L) ^ n / Real.Gamma ((n : ℝ) + γ) ≤
      (Real.sqrt (2 * Real.pi) * Real.exp (-γ))⁻¹ * ((n : ℝ) + γ) * r ^ n := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) + γ := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) + γ := by positivity
  have hst := Real.sqrt_two_pi_mul_rpow_lt_Gamma hn_pos
  have hsplit : ((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) =
      ((n : ℝ) + γ) ^ n * ((n : ℝ) + γ) ^ (γ - 1 / 2) := by
    rw [← Real.rpow_natCast ((n : ℝ) + γ) n, ← Real.rpow_add hn_pos]; congr 1; ring
  have hrpow_lb : ((n : ℝ) + γ) ^ (-(1 / 2 : ℝ)) ≤ ((n : ℝ) + γ) ^ (γ - 1 / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hexp_split : Real.exp (-((n : ℝ) + γ)) = Real.exp (-γ) * (Real.exp 1) ^ (-(n : ℝ)) := by
    rw [show -((n : ℝ) + γ) = -γ + -(n : ℝ) by ring, Real.exp_add, Real.exp_one_rpow]
  have hexp_inv : (Real.exp 1) ^ (-(n : ℝ)) = ((Real.exp 1) ^ n)⁻¹ := by
    rw [Real.rpow_neg (Real.exp_pos 1).le, Real.rpow_natCast]
  have hG_lb : Real.sqrt (2 * Real.pi) * Real.exp (-γ) * ((n : ℝ) + γ) ^ (-(1 / 2 : ℝ)) *
      (((n : ℝ) + γ) / Real.exp 1) ^ n ≤ Real.Gamma ((n : ℝ) + γ) := by
    calc
      Real.sqrt (2 * Real.pi) * Real.exp (-γ) * ((n : ℝ) + γ) ^ (-(1 / 2 : ℝ)) *
          (((n : ℝ) + γ) / Real.exp 1) ^ n
          = Real.sqrt (2 * Real.pi) * (((n : ℝ) + γ) ^ n * ((n : ℝ) + γ) ^ (-(1 / 2 : ℝ))) *
              (Real.exp (-γ) * ((Real.exp 1) ^ n)⁻¹) := by rw [div_pow]; ring
      _ ≤ Real.sqrt (2 * Real.pi) * (((n : ℝ) + γ) ^ n * ((n : ℝ) + γ) ^ (γ - 1 / 2)) *
            (Real.exp (-γ) * (Real.exp 1) ^ (-(n : ℝ))) := by rw [hexp_inv]; gcongr
      _ = Real.sqrt (2 * Real.pi) * ((n : ℝ) + γ) ^ ((n : ℝ) + γ - 1 / 2) *
            Real.exp (-((n : ℝ) + γ)) := by rw [hsplit, hexp_split]
      _ ≤ Real.Gamma ((n : ℝ) + γ) := hst.le
  have hratio_le : M_small * γ * L / (((n : ℝ) + γ) / Real.exp 1) ≤ r := by
    rw [div_div_eq_mul_div, div_le_iff₀ hn_pos]
    have hmul := (div_le_iff₀ hr).mp hT
    nlinarith
  have hpow_le : (M_small * γ * L) ^ n / (((n : ℝ) + γ) / Real.exp 1) ^ n ≤ r ^ n := by
    rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hratio_le n
  have hrpow_ub : ((n : ℝ) + γ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) + γ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  calc
    (M_small * γ * L) ^ n / Real.Gamma ((n : ℝ) + γ)
        ≤ (M_small * γ * L) ^ n /
            (Real.sqrt (2 * Real.pi) * Real.exp (-γ) * ((n : ℝ) + γ) ^ (-(1 / 2 : ℝ)) *
              (((n : ℝ) + γ) / Real.exp 1) ^ n) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hG_lb
    _ = (Real.sqrt (2 * Real.pi) * Real.exp (-γ))⁻¹ * ((n : ℝ) + γ) ^ (1 / 2 : ℝ) *
          ((M_small * γ * L) ^ n / (((n : ℝ) + γ) / Real.exp 1) ^ n) := by
        rw [Real.rpow_neg hn_pos.le]
        field_simp [(Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne',
          (Real.exp_pos _).ne', (Real.rpow_pos_of_pos hn_pos _).ne']
    _ ≤ (Real.sqrt (2 * Real.pi) * Real.exp (-γ))⁻¹ * ((n : ℝ) + γ) * r ^ n := by gcongr

private lemma fCoeff_divisor_term_le {α γ c_d M_f r : ℝ} (hc_d : 0 < c_d) (hγ : 0 < γ)
    (hL : 0 < Real.log α⁻¹) (hr : 0 < r)
    (hf_ub : ∀ {n : ℕ}, 1 ≤ n → |fCoeff α γ n| ≤
      M_f * (Real.Gamma ((n : ℝ) + γ) / (Real.log α⁻¹ * γ) ^ n))
    {P_r₀ P_r : ℕ} (hP_r_max : P_r₀ ≤ P_r)
    (hP_r₀ : ∀ b, P_r₀ ≤ b →
      (max 1 (Real.sqrt (2 * Real.pi) * Real.exp (1 / 12) * Real.exp γ *
        ((b : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((b : ℝ)⁻¹) * (max 1 M_f) ^ ((b : ℝ)⁻¹) ≤ 2 * r)
    {n : ℕ} (hn1 : 1 ≤ n)
    (hT : (max 1 (∑ j ∈ Finset.Ico 1 P_r, |fCoeff α γ j|)) * γ * Real.log α⁻¹ * Real.exp 1 / r ≤
      (n : ℝ) + γ)
    {p : ℕ} (hp : p ∈ n.divisors.erase n) :
    let G : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + γ) / (γ * Real.log α⁻¹) ^ m
    let C_big : ℝ := max ((Real.sqrt (2 * Real.pi))⁻¹)
      ((P_r : ℝ) * (Real.sqrt (2 * Real.pi) * Real.exp (-γ))⁻¹)
    (p : ℝ) * |fCoeff α γ p| ^ (n / p) / (c_d * (n : ℝ) * G n) ≤
      (C_big / c_d) * ((n : ℝ) + γ) * r ^ n := by
  intro G C_big
  set L : ℝ := Real.log α⁻¹
  set M_small : ℝ := max 1 (∑ j ∈ Finset.Ico 1 P_r, |fCoeff α γ j|)
  have hM_small : 1 ≤ M_small := le_max_left _ _
  have hn_pos : (0 : ℝ) < n := by positivity
  have hmem := Finset.mem_erase.mp hp
  have hdvd := Nat.dvd_of_mem_divisors hmem.2
  have hp1 : 1 ≤ p := Nat.pos_of_dvd_of_pos hdvd hn1
  have hpn : p < n := lt_of_le_of_ne (Nat.le_of_dvd hn1 hdvd) hmem.1
  have hpd : p * (n / p) = n := Nat.mul_div_cancel' hdvd
  by_cases hpP : p < P_r
  · have hf_sm : |fCoeff α γ p| ≤ M_small :=
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (fCoeff α γ j))
        (Finset.mem_Ico.mpr ⟨hp1, hpP⟩)).trans (le_max_right _ _)
    have hf_pow : |fCoeff α γ p| ^ (n / p) ≤ M_small ^ n :=
      (pow_le_pow_left₀ (abs_nonneg _) hf_sm (n / p)).trans
        (pow_le_pow_right₀ hM_small (Nat.div_le_self n p))
    have hG_eq : (p : ℝ) * |fCoeff α γ p| ^ (n / p) / (c_d * (n : ℝ) * G n) =
        ((p : ℝ) / (n : ℝ)) * (1 / c_d) *
          (|fCoeff α γ p| ^ (n / p) * (γ * L) ^ n / Real.Gamma ((n : ℝ) + γ)) := by
      have hG_def : G n = Real.Gamma ((n : ℝ) + γ) / (γ * L) ^ n := rfl
      rw [hG_def]
      field_simp [hc_d.ne', hn_pos.ne',
        (Real.Gamma_pos_of_pos (by positivity)).ne', (pow_pos (mul_pos hγ hL) n).ne']
    have hpn_le : (p : ℝ) / (n : ℝ) ≤ P_r :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hpP.le) hn_pos.le).trans
        (div_le_self (Nat.cast_nonneg P_r) (by exact_mod_cast hn1))
    have h1 : (p : ℝ) * |fCoeff α γ p| ^ (n / p) / (c_d * (n : ℝ) * G n) ≤
        (P_r : ℝ) / c_d * ((M_small * γ * L) ^ n / Real.Gamma ((n : ℝ) + γ)) := by
      rw [hG_eq]
      calc ((p : ℝ) / (n : ℝ)) * (1 / c_d) *
            (|fCoeff α γ p| ^ (n / p) * (γ * L) ^ n / Real.Gamma ((n : ℝ) + γ))
          ≤ (P_r : ℝ) * (1 / c_d) * (M_small ^ n * (γ * L) ^ n / Real.Gamma ((n : ℝ) + γ)) := by
            gcongr
        _ = (P_r : ℝ) / c_d * ((M_small * γ * L) ^ n / Real.Gamma ((n : ℝ) + γ)) := by
            rw [← mul_pow]; ring
    have hsm_b := small_p_gamma_rpow_bound (by positivity) hγ hL hr hn1 hT
    refine h1.trans ?_
    calc (P_r : ℝ) / c_d * ((M_small * γ * L) ^ n / Real.Gamma ((n : ℝ) + γ))
        ≤ (P_r : ℝ) / c_d * ((Real.sqrt (2 * Real.pi) * Real.exp (-γ))⁻¹ *
            ((n : ℝ) + γ) * r ^ n) := mul_le_mul_of_nonneg_left hsm_b (by positivity)
      _ = (((P_r : ℝ) * (Real.sqrt (2 * Real.pi) * Real.exp (-γ))⁻¹) / c_d) *
            ((n : ℝ) + γ) * r ^ n := by ring
      _ ≤ (C_big / c_d) * ((n : ℝ) + γ) * r ^ n := by gcongr; exact le_max_right _ _
  · set C_st : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)
    set F₀ : ℕ → ℝ := fun m ↦
      (max 1 (C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((m : ℝ)⁻¹)
    have hpr_bound := hP_r₀ p (hP_r_max.trans (by omega))
    let W_M : ℝ := (max 1 M_f) ^ ((p : ℝ)⁻¹)
    have hM_eq : max 1 M_f = W_M ^ p :=
      (Real.rpow_inv_natCast_pow (by positivity) (by omega : p ≠ 0)).symm
    have hfp : |fCoeff α γ p| ≤ W_M ^ p * G p := by
      have hf_ub' : |fCoeff α γ p| ≤ M_f * G p := by
        simpa only [G, mul_comm γ (Real.log α⁻¹)] using hf_ub hp1
      have h1 := hf_ub'.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M_f)
        (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (pow_nonneg (mul_pos hγ hL).le p)))
      rwa [hM_eq] at h1
    have hGp := gamma_pow_div_gamma_le hL hγ hp1 hpn hdvd
    have hpn_half := proper_divisor_half_le hn1 hp
    have hbase_r : ((p : ℝ) / (n : ℝ)) * F₀ p * W_M ≤ r := by
      have h1 : ((p : ℝ) / (n : ℝ)) * F₀ p * W_M ≤ (1 / 2 : ℝ) * (F₀ p * W_M) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hpn_half (by positivity)
      linarith [hpr_bound]
    have hpn_le1 : (p : ℝ) / (n : ℝ) ≤ 1 := hpn_half.trans (by norm_num)
    calc
      (p : ℝ) * |fCoeff α γ p| ^ (n / p) / (c_d * (n : ℝ) * G n)
          ≤ (p : ℝ) * (W_M ^ p * G p) ^ (n / p) / (c_d * (n : ℝ) * G n) := by gcongr
      _ = (1 / c_d) * ((p : ℝ) / (n : ℝ)) * (G p ^ (n / p) / G n) * W_M ^ n := by
          rw [mul_pow, ← pow_mul, hpd]; ring
      _ ≤ (1 / c_d) * 1 * ((Real.sqrt (2 * Real.pi))⁻¹ * ((n : ℝ) + γ) *
            (((p : ℝ) / (n : ℝ)) * F₀ p) ^ n) * W_M ^ n := by gcongr
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ / c_d) * ((n : ℝ) + γ) *
            (((p : ℝ) / (n : ℝ)) * F₀ p * W_M) ^ n := by rw [mul_pow]; ring
      _ ≤ (C_big / c_d) * ((n : ℝ) + γ) * r ^ n := by
          have hpow_r : (((p : ℝ) / (n : ℝ)) * F₀ p * W_M) ^ n ≤ r ^ n :=
            pow_le_pow_left₀ (by positivity) hbase_r n
          have hC1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ C_big := le_max_left _ _
          gcongr

/-- Super-exponential ratio asymptotic `n * fCoeff α γ n / dCoeff α γ n - 1 = O(κ ^ n)`
for `0 < α < 1`, `0 < γ`, and every rate `κ > 1 / 2`. -/
theorem isBigO_mul_fCoeff_div_dCoeff_sub_one_of_half_lt {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) {κ : ℝ} (hκ : 1 / 2 < κ) :
    (fun n : ℕ ↦ (n : ℝ) * fCoeff α γ n / dCoeff α γ n - 1) =O[atTop]
      (fun n : ℕ ↦ κ ^ n) := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  set L : ℝ := Real.log α⁻¹
  set G : ℕ → ℝ := fun n ↦ Real.Gamma ((n : ℝ) + γ) / (γ * L) ^ n
  obtain ⟨_, ⟨c_d, hc_d, N_d, hN_d, hd_lo⟩⟩ := exists_abs_dCoeff_two_sided hα0 hα1 hγ
  obtain ⟨M_f, hM_f, hf_ub⟩ := exists_abs_fCoeff_le_mul_Gamma_div hα0 hα1 hγ
  set r : ℝ := (1 / 2 + min κ 1) / 2
  have hr_half : 1 / 2 < r := by
    have : 1 / 2 < min κ 1 := lt_min hκ (by norm_num)
    dsimp [r]; linarith
  have hr_lt_κ : r < κ := by
    have : min κ 1 ≤ κ := min_le_left κ 1
    have : 1 / 2 < min κ 1 := lt_min hκ (by norm_num)
    dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  set C_st : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (1 / 12)
  set F₀ : ℕ → ℝ := fun m ↦ (max 1 (C_st * Real.exp γ * ((m : ℝ) + γ) ^ |γ - 1 / 2|)) ^ ((m : ℝ)⁻¹)
  obtain ⟨_, hF_lim⟩ := tendsto_F0_one hγ
  have hprod_lim : Tendsto (fun p : ℕ ↦ F₀ p * (max 1 M_f) ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [mul_one] using
      hF_lim.mul (tendsto_const_rpow_inv_nat (by positivity : 0 < max 1 M_f))
  have hPr_ev := hprod_lim.eventually_le_const (by linarith : 1 < 2 * r)
  rw [Filter.eventually_atTop] at hPr_ev
  obtain ⟨P_r₀, hP_r₀⟩ := hPr_ev
  set P_r : ℕ := max P_r₀ 1
  set M_small : ℝ := max 1 (∑ j ∈ Finset.Ico 1 P_r, |fCoeff α γ j|)
  set T_s : ℝ := M_small * γ * L * Real.exp 1 / r
  set N_s : ℕ := max N_d (⌈T_s⌉₊ + 1)
  have hN_s1 : 1 ≤ N_s := hN_d.trans (le_max_left _ _)
  set C_big : ℝ := max ((Real.sqrt (2 * Real.pi))⁻¹)
    ((P_r : ℝ) * (Real.sqrt (2 * Real.pi) * Real.exp (-γ))⁻¹)
  have hC_big_nn : 0 ≤ C_big := by positivity
  have hmain : ∀ {n : ℕ}, N_s ≤ n →
      |(n : ℝ) * fCoeff α γ n / dCoeff α γ n - 1| ≤
        (C_big / c_d) * ((n : ℝ) + γ) ^ 2 * r ^ n := by
    intro n hn
    have hn1 : 1 ≤ n := hN_s1.trans hn
    have hd_lb : c_d * (n : ℝ) * G n ≤ |dCoeff α γ n| := hd_lo ((le_max_left _ _).trans hn)
    have hGn_pos : 0 < G n := div_pos (Real.Gamma_pos_of_pos (by positivity))
      (pow_pos (mul_pos hγ hL) n)
    have hd_pos : 0 < |dCoeff α γ n| := lt_of_lt_of_le (by positivity) hd_lb
    have hd_ne : dCoeff α γ n ≠ 0 := abs_pos.mp hd_pos
    have hsub_num : |(n : ℝ) * fCoeff α γ n - dCoeff α γ n| ≤
        ∑ p ∈ n.divisors.erase n, (p : ℝ) * |fCoeff α γ p| ^ (n / p) := by
      rw [natCast_mul_fCoeff_sub_dCoeff_eq α γ hn1]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p), abs_pow, abs_neg]
    have hsub : |(n : ℝ) * fCoeff α γ n / dCoeff α γ n - 1| ≤
        (∑ p ∈ n.divisors.erase n, (p : ℝ) * |fCoeff α γ p| ^ (n / p)) / |dCoeff α γ n| := by
      rw [show (n : ℝ) * fCoeff α γ n / dCoeff α γ n - 1 =
          ((n : ℝ) * fCoeff α γ n - dCoeff α γ n) / dCoeff α γ n by field_simp [hd_ne],
        abs_div]
      exact div_le_div_of_nonneg_right hsub_num hd_pos.le
    have hT : T_s ≤ (n : ℝ) + γ := by
      have h1 : T_s ≤ (⌈T_s⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil T_s]
      have h2 : (⌈T_s⌉₊ : ℝ) + 1 ≤ n := by
        exact_mod_cast (le_max_right N_d (⌈T_s⌉₊ + 1)).trans hn
      linarith
    have hterm_le : ∀ p ∈ n.divisors.erase n,
        (p : ℝ) * |fCoeff α γ p| ^ (n / p) / (c_d * (n : ℝ) * G n) ≤
          (C_big / c_d) * ((n : ℝ) + γ) * r ^ n := fun p hp ↦
      fCoeff_divisor_term_le hc_d hγ hL hr_pos hf_ub (le_max_left P_r₀ 1) hP_r₀ hn1 hT hp
    have hcard : ((n.divisors.erase n).card : ℝ) ≤ (n : ℝ) + γ := by
      have h1 : (n.divisors.erase n).card ≤ n :=
        (Finset.card_le_card (Finset.erase_subset _ _ |>.trans
          (fun x hx ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hx) hn1,
            Nat.le_of_dvd hn1 (Nat.dvd_of_mem_divisors hx)⟩))).trans (by simp)
      have h2 : ((n.divisors.erase n).card : ℝ) ≤ n := by exact_mod_cast h1
      linarith
    calc
      |(n : ℝ) * fCoeff α γ n / dCoeff α γ n - 1|
          ≤ (∑ p ∈ n.divisors.erase n, (p : ℝ) * |fCoeff α γ p| ^ (n / p)) / |dCoeff α γ n| :=
            hsub
      _ ≤ (∑ p ∈ n.divisors.erase n, (p : ℝ) * |fCoeff α γ p| ^ (n / p)) /
            (c_d * (n : ℝ) * G n) :=
          div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (by positivity) hd_lb
      _ = ∑ p ∈ n.divisors.erase n, (p : ℝ) * |fCoeff α γ p| ^ (n / p) / (c_d * (n : ℝ) * G n) :=
          Finset.sum_div _ _ _
      _ ≤ ∑ _p ∈ n.divisors.erase n, ((C_big / c_d) * ((n : ℝ) + γ) * r ^ n) :=
          Finset.sum_le_sum hterm_le
      _ ≤ ((n : ℝ) + γ) * ((C_big / c_d) * ((n : ℝ) + γ) * r ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (C_big / c_d) * ((n : ℝ) + γ) ^ 2 * r ^ n := by ring
  have hratio_lim : Tendsto (fun n : ℕ ↦ (C_big / c_d) * ((n : ℝ) + γ) ^ 2 * (r / κ) ^ n)
      atTop (𝓝 0) := by
    have h0 : 0 < r / κ := div_pos hr_pos (by linarith)
    have h1 : r / κ < 1 := (div_lt_one (by linarith)).mpr hr_lt_κ
    simpa [mul_assoc] using (tendsto_add_const_sq_mul_rpow_zero (γ := γ) h0 h1).const_mul
      (C_big / c_d)
  have hev := hratio_lim.eventually_le_const zero_lt_one
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N_fin, hN_fin⟩ := hev
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (max N_s N_fin)] with n hn
  have h1 := hmain ((le_max_left N_s N_fin).trans hn)
  have h2 := hN_fin n ((le_max_right N_s N_fin).trans hn)
  have hκ_pos : 0 < κ := by linarith
  have hdiv_le : (C_big / c_d) * ((n : ℝ) + γ) ^ 2 * r ^ n ≤ κ ^ n := by
    have hmul := mul_le_mul_of_nonneg_right h2 (pow_nonneg hκ_pos.le n)
    rw [one_mul, mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero n hκ_pos.ne')] at hmul
    exact hmul
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hκ_pos.le n), one_mul]
  exact h1.trans hdiv_le

/-- Exponential-logarithmic asymptotic
`n * fCoeff α γ n / dCoeff α γ n - 1 = O((0.7514184)^n * (log n)^(log 2))` as `n → ∞`
for `0 < α < 1` and `0 < γ`. -/
theorem isBigO_mul_fCoeff_div_dCoeff_sub_one {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    (fun n : ℕ ↦ (n : ℝ) * fCoeff α γ n / dCoeff α γ n - 1) =O[atTop]
      (fun n : ℕ ↦ (0.7514184 : ℝ) ^ n * (Real.log (n : ℝ)) ^ Real.log 2) := by
  have h35 := isBigO_mul_fCoeff_div_dCoeff_sub_one_of_half_lt hα0 hα1 hγ
    (by norm_num : (1 / 2 : ℝ) < 3 / 5)
  have hcmp : (fun n : ℕ ↦ (3 / 5 : ℝ) ^ n) =O[atTop]
      (fun n : ℕ ↦ (0.7514184 : ℝ) ^ n * (Real.log (n : ℝ)) ^ Real.log 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hrpow_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ Real.log 2 := Real.one_le_rpow hlog_ge1 hlog2_nn
    have hpow_le : (3 / 5 : ℝ) ^ n ≤ (0.7514184 : ℝ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    rw [Real.norm_of_nonneg (pow_nonneg (by norm_num) n),
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) n) (Real.rpow_nonneg
        (by linarith) _)), one_mul]
    calc
      (3 / 5 : ℝ) ^ n ≤ (0.7514184 : ℝ) ^ n * 1 := by linarith
      _ ≤ (0.7514184 : ℝ) ^ n * (Real.log (n : ℝ)) ^ Real.log 2 :=
          mul_le_mul_of_nonneg_left hrpow_ge1 (pow_nonneg (by norm_num) n)
  exact h35.trans hcmp

/-- Ratio limit `n * fCoeff α γ n / dCoeff α γ n → 1` as `n → ∞`. -/
theorem tendsto_mul_fCoeff_div_dCoeff {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * fCoeff α γ n / dCoeff α γ n) atTop (𝓝 1) := by
  have h0 := (isBigO_mul_fCoeff_div_dCoeff_sub_one_of_half_lt hα0 hα1 hγ
    (by norm_num : (1 / 2 : ℝ) < 3 / 4)).trans_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  simpa [sub_add_cancel] using h0.add_const 1

/-- Ratio limit `fCoeff α γ n / tCoeff α γ n → -1` as `n → ∞` for `0 < α < 1` and `0 < γ`. -/
theorem tendsto_fCoeff_div_tCoeff {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ fCoeff α γ n / tCoeff α γ n) atTop (𝓝 (-1)) := by
  obtain ⟨_, ⟨c_d, hc_d, N_d, hN_d, hd_lo⟩⟩ := exists_abs_dCoeff_two_sided hα0 hα1 hγ
  have heq : ∀ᶠ n : ℕ in atTop,
      fCoeff α γ n / tCoeff α γ n =
        -((n : ℝ) * fCoeff α γ n / dCoeff α γ n) *
          (-dCoeff α γ n / ((n : ℝ) * tCoeff α γ n)) := by
    filter_upwards [eventually_ge_atTop N_d] with n hn
    have hn1 : 1 ≤ n := hN_d.trans hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ht_ne : tCoeff α γ n ≠ 0 := tCoeff_ne_zero hα0 hα1 hγ n
    have hd_pos : 0 < |dCoeff α γ n| := by
      have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
      have hG : 0 < Real.Gamma ((n : ℝ) + γ) / (γ * Real.log α⁻¹) ^ n :=
        div_pos (Real.Gamma_pos_of_pos (by positivity)) (pow_pos (mul_pos hγ hL) n)
      exact lt_of_lt_of_le (by positivity) (hd_lo hn)
    have hd_ne : dCoeff α γ n ≠ 0 := abs_pos.mp hd_pos
    field_simp [hn_ne, ht_ne, hd_ne]
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  simpa using ((tendsto_mul_fCoeff_div_dCoeff hα0 hα1 hγ).neg).mul
    (tendsto_neg_dCoeff_div hα0 hα1 hγ)

/-- Root-growth limit `n⁻¹ * |fCoeff α γ n|^(1/n) → 1 / (e * γ * log α⁻¹)` as `n → ∞`
for `0 < α < 1` and `0 < γ`. -/
theorem tendsto_inv_mul_abs_fCoeff_rpow_inv {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * |fCoeff α γ n| ^ ((n : ℝ)⁻¹))
      atTop (𝓝 (1 / (Real.exp 1 * γ * Real.log α⁻¹))) := by
  have hratio : Tendsto (fun n : ℕ ↦
      (|fCoeff α γ n| / |tCoeff α γ n|) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ ↦ |fCoeff α γ n / tCoeff α γ n|) atTop (𝓝 1) := by
      simpa using (tendsto_fCoeff_div_tCoeff hα0 hα1 hγ).abs
    have hev : ∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) ≤ |fCoeff α γ n| / |tCoeff α γ n| ∧
          |fCoeff α γ n| / |tCoeff α γ n| ≤ 3 / 2 := by
      have hmem := (tendsto_nhds.mp hlim) (Set.Ioo (1 / 2 : ℝ) (3 / 2)) isOpen_Ioo (by norm_num)
      filter_upwards [hmem] with n hn
      simp only [Set.mem_preimage, Set.mem_Ioo, abs_div] at hn
      exact ⟨hn.1.le, hn.2.le⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_rpow_inv_nat (by norm_num : (0 : ℝ) < 1 / 2))
      (tendsto_const_rpow_inv_nat (by norm_num : (0 : ℝ) < 3 / 2))
      (hev.mono fun n hn ↦
        Real.rpow_le_rpow (by norm_num) hn.1 (inv_nonneg.mpr (Nat.cast_nonneg n)))
      (hev.mono fun n hn ↦
        Real.rpow_le_rpow (by positivity) hn.2 (inv_nonneg.mpr (Nat.cast_nonneg n)))
  have heq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * |fCoeff α γ n| ^ ((n : ℝ)⁻¹) =
        ((n : ℝ)⁻¹ * |tCoeff α γ n| ^ ((n : ℝ)⁻¹)) *
          (|fCoeff α γ n| / |tCoeff α γ n|) ^ ((n : ℝ)⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have htn : 0 < |tCoeff α γ n| := by
      rw [abs_tCoeff_eq hα0 hα1 hγ n]; exact neg_one_pow_mul_tCoeff_pos hα0 hα1 hγ n
    rw [Real.div_rpow (abs_nonneg _) htn.le]
    field_simp [(Real.rpow_pos_of_pos htn _).ne']
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  simpa using (tendsto_inv_mul_abs_tCoeff_rpow_inv hα0 hα1 hγ).mul hratio

/-- Limsup formula `limsup_{n → ∞} n⁻¹ * |fCoeff α γ n|^(1/n) = 1 / (e * γ * log α⁻¹)`
for `0 < α < 1` and `0 < γ`. -/
theorem limsup_inv_mul_abs_fCoeff_rpow_inv {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    Filter.limsup (fun n : ℕ ↦ (n : ℝ)⁻¹ * |fCoeff α γ n| ^ ((n : ℝ)⁻¹)) atTop =
      1 / (Real.exp 1 * γ * Real.log α⁻¹) :=
  (tendsto_inv_mul_abs_fCoeff_rpow_inv hα0 hα1 hγ).limsup_eq

/-- Super-exponential divergence of `|fCoeff α γ m / j^m|` for every fixed `j ≥ 1`. -/
theorem tendsto_abs_fCoeff_div_pow_atTop {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun m : ℕ ↦ |fCoeff α γ m / (j : ℝ) ^ m|) atTop atTop := by
  have hL : 0 < Real.log α⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hα0, hα1⟩)
  set c : ℝ := 1 / (Real.exp 1 * γ * Real.log α⁻¹)
  have hc : 0 < c := by positivity
  have hlim := tendsto_inv_mul_abs_fCoeff_rpow_inv hα0 hα1 hγ
  have hev1 := (tendsto_nhds.mp hlim) (Set.Ioi (c / 2)) isOpen_Ioi
    (by change c / 2 < c; linarith)
  have hlin : Tendsto (fun m : ℕ ↦ (m : ℝ) * (c / 2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)
  have hev2 := hlin.eventually_ge_atTop (2 * (j : ℝ))
  have hpow2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  refine tendsto_atTop_mono' atTop ?_ hpow2
  filter_upwards [hev1, hev2, eventually_ge_atTop 1] with m hm1 hm2 hm_ge1
  simp only [Set.mem_preimage, Set.mem_Ioi] at hm1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hj_pos : (0 : ℝ) < j := by positivity
  have hroot_lb : 2 * (j : ℝ) ≤ |fCoeff α γ m| ^ ((m : ℝ)⁻¹) := by
    have h1 := mul_le_mul_of_nonneg_left hm1.le hm_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at h1
    exact hm2.trans h1
  have hpow_lb : (2 * (j : ℝ)) ^ m ≤ |fCoeff α γ m| := by
    have h1 := pow_le_pow_left₀ (by positivity) hroot_lb m
    rwa [Real.rpow_inv_natCast_pow (abs_nonneg _) (by omega)] at h1
  rw [mul_pow] at hpow_lb
  rw [abs_div, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) m)]
  exact (le_div_iff₀ (pow_pos hj_pos m)).mpr hpow_lb

/-- For `0 < α < 1`, `0 < γ`, and any `j ≥ 1`, the partial products
`∏_{k=1}^m (1 + fCoeff α γ k / j^k)` cannot converge to any nonzero limit `L ≠ 0`. -/
theorem not_tendsto_prod_one_add_fCoeff_div_pow_of_ne_zero {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) {j : ℕ} (hj : 1 ≤ j) {L : ℝ} (hL : L ≠ 0) :
    ¬ Tendsto (fun m : ℕ ↦ ∏ k ∈ Finset.Icc 1 m, (1 + fCoeff α γ k / (j : ℝ) ^ k))
      atTop (𝓝 L) := by
  intro hconv
  let P : ℕ → ℝ := fun m ↦ ∏ k ∈ Finset.Icc 1 m, (1 + fCoeff α γ k / (j : ℝ) ^ k)
  have hP_succ : Tendsto (fun m : ℕ ↦ P (m + 1)) atTop (𝓝 L) :=
    hconv.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun m : ℕ ↦ P (m + 1) / P m) atTop (𝓝 (L / L)) :=
    hP_succ.div hconv hL
  rw [div_self hL] at hratio
  have hfac : Tendsto (fun m : ℕ ↦ 1 + fCoeff α γ (m + 1) / (j : ℝ) ^ (m + 1)) atTop (𝓝 1) := by
    have hev : ∀ᶠ m : ℕ in atTop, P m ≠ 0 :=
      (tendsto_nhds.mp hconv) ({0}ᶜ) isOpen_compl_singleton (by simpa using hL)
    refine hratio.congr' ?_
    filter_upwards [hev] with m hm
    have hmul : P (m + 1) = P m * (1 + fCoeff α γ (m + 1) / (j : ℝ) ^ (m + 1)) := by
      dsimp [P]; rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
    rw [hmul, mul_div_cancel_left₀ _ hm]
  have hzero : Tendsto (fun m : ℕ ↦ |fCoeff α γ (m + 1) / (j : ℝ) ^ (m + 1)|) atTop (𝓝 0) := by
    simpa using (hfac.sub_const 1).abs
  have hinf := (tendsto_abs_fCoeff_div_pow_atTop hα0 hα1 hγ hj).comp (tendsto_add_atTop_nat 1)
  have hev0 := hzero.eventually_le_const zero_lt_one
  have hev2 := hinf.eventually_ge_atTop (2 : ℝ)
  obtain ⟨m, hm1, hm2⟩ := (hev0.and hev2).exists
  dsimp at hm2
  linarith

/-- For every `j ≥ 1`, there exists `m₀ ≥ 1` such that the tail product
`|∏_{k=m₀}^m (1 + fCoeff α γ k / j^k)| → +∞` as `m → ∞`. -/
theorem exists_tendsto_abs_tail_prod_fCoeff_atTop {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : 0 < γ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ Tendsto
      (fun m : ℕ ↦ |∏ k ∈ Finset.Icc m₀ m, (1 + fCoeff α γ k / (j : ℝ) ^ k)|) atTop atTop := by
  have hinf := tendsto_abs_fCoeff_div_pow_atTop hα0 hα1 hγ hj
  have hev3 := hinf.eventually_ge_atTop (3 : ℝ)
  rw [Filter.eventually_atTop] at hev3
  obtain ⟨N, hN⟩ := hev3
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  set m₀ : ℕ := max N 1
  have hfac : ∀ k : ℕ, m₀ ≤ k → 2 ≤ |1 + fCoeff α γ k / (j : ℝ) ^ k| := fun k hk ↦ by
    have hkN : 3 ≤ |fCoeff α γ k / (j : ℝ) ^ k| := hN k ((le_max_left N 1).trans hk)
    have htri : |fCoeff α γ k / (j : ℝ) ^ k| ≤ |1 + fCoeff α γ k / (j : ℝ) ^ k| + 1 := by
      have h1 : fCoeff α γ k / (j : ℝ) ^ k = (1 + fCoeff α γ k / (j : ℝ) ^ k) + (-1) := by ring
      rw [h1]; exact (abs_add_le _ _).trans (by norm_num)
    linarith
  have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (m + 1 - m₀)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + m₀, fun m hm ↦ by omega⟩)
  refine tendsto_atTop_mono' atTop ?_ hpow
  filter_upwards [eventually_ge_atTop m₀] with m hm
  rw [Finset.abs_prod]
  have hconst : (2 : ℝ) ^ (m + 1 - m₀) = ∏ _k ∈ Finset.Icc m₀ m, (2 : ℝ) := by
    rw [Finset.prod_const, Nat.card_Icc]
  rw [hconst]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun k hk ↦ hfac k (Finset.mem_Icc.mp hk).1

/-- For every `j ≥ 1`, there exists `m₀ ≥ 1` such that the tail product
`∏_{k=m₀}^m (1 + fCoeff α γ k / j^k)` diverges (has no finite limit `L : ℝ`) as `m → ∞`. -/
theorem exists_not_tendsto_tail_prod_fCoeff {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    {j : ℕ} (hj : 1 ≤ j) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ L : ℝ, ¬ Tendsto
      (fun m : ℕ ↦ ∏ k ∈ Finset.Icc m₀ m, (1 + fCoeff α γ k / (j : ℝ) ^ k)) atTop (𝓝 L) := by
  obtain ⟨m₀, hm₀, hinf⟩ := exists_tendsto_abs_tail_prod_fCoeff_atTop hα0 hα1 hγ hj
  refine ⟨m₀, hm₀, fun L hconv ↦ ?_⟩
  have hev1 := (hconv.abs).eventually_le_const (by linarith [abs_nonneg L] : |L| < |L| + 1)
  have hev2 := hinf.eventually_ge_atTop (|L| + 2)
  obtain ⟨m, hm1, hm2⟩ := (hev1.and hev2).exists
  linarith

/-- Concrete intended-domain witness at `α = 1 / 2`, `γ = 1 / 2`: verifies low-order `dCoeff`
values (`d₁ = 1`, `d₂ = -9`, `d₃ = 97`), the vanishing factor `1 + f₂ / 2² = 0` explaining why
the full product can vanish for `j = 2`, the limit `f_m / t_m → -1`, and the super-exponential
root-growth limit `n⁻¹ |f_n|^{1/n} → 2 / (e log 2)`. -/
theorem alphaSun_superExp_witness_half_half :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ 0 < (1 / 2 : ℝ) ∧
      dCoeff (1 / 2) (1 / 2) 1 = 1 ∧ dCoeff (1 / 2) (1 / 2) 2 = -9 ∧
      dCoeff (1 / 2) (1 / 2) 3 = 97 ∧
      1 + fCoeff (1 / 2) (1 / 2) 2 / (2 : ℝ) ^ 2 = 0 ∧
      Tendsto (fun m : ℕ ↦ fCoeff (1 / 2) (1 / 2) m / tCoeff (1 / 2) (1 / 2) m)
        atTop (𝓝 (-1)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * |fCoeff (1 / 2) (1 / 2) n| ^ ((n : ℝ)⁻¹))
        atTop (𝓝 (2 / (Real.exp 1 * Real.log 2))) := by
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hγ : (0 : ℝ) < 1 / 2 := by norm_num
  have hne1 : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hne0 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have ht1 : tCoeff (1 / 2) (1 / 2) 1 = -1 := by linarith [tCoeff_one hne1 hne0]
  have ht2 : tCoeff (1 / 2) (1 / 2) 2 = 5 := by linarith [tCoeff_two hne1 hne0]
  have ht3 : tCoeff (1 / 2) (1 / 2) 3 = -37 := by linarith [tCoeff_three hne1 hne0]
  have hd1 : dCoeff (1 / 2) (1 / 2) 1 = 1 := by
    have h := dCoeff_recur (1 / 2) (1 / 2) (m := 1) le_rfl
    simp only [Nat.sub_self, show Finset.Icc 1 0 = ∅ by simp, Finset.sum_empty, neg_zero,
      zero_sub, Nat.cast_one, one_mul, ht1] at h
    linarith
  have hd2 : dCoeff (1 / 2) (1 / 2) 2 = -9 := by
    have h := dCoeff_recur (1 / 2) (1 / 2) (m := 2) (by decide)
    simp only [show 2 - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton, ht1, ht2, hd1] at h
    norm_num at h; exact h
  have hd3 : dCoeff (1 / 2) (1 / 2) 3 = 97 := by
    have h := dCoeff_recur (1 / 2) (1 / 2) (m := 3) (by decide)
    rw [show 3 - 1 = 2 by rfl, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
      show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, ht1, ht2, ht3, hd1, hd2] at h
    norm_num at h; exact h
  have hf2 : fCoeff (1 / 2) (1 / 2) 2 = -4 := by
    have h := fCoeff_two_eq_tCoeff (1 / 2) (1 / 2)
    rw [ht1, ht2] at h; norm_num at h; exact h
  have hlim_root := tendsto_inv_mul_abs_fCoeff_rpow_inv hα0 hα1 hγ
  rw [show 1 / (Real.exp 1 * (1 / 2 : ℝ) * Real.log (1 / 2 : ℝ)⁻¹) =
      2 / (Real.exp 1 * Real.log 2) by
    rw [show (1 / 2 : ℝ)⁻¹ = (2 : ℝ) by norm_num]; ring] at hlim_root
  refine ⟨hα0, hα1, hγ, hd1, hd2, hd3, by rw [hf2]; norm_num,
    tendsto_fCoeff_div_tCoeff hα0 hα1 hγ, hlim_root⟩

end FGrowth
end Papers.arxiv_2306_10655
