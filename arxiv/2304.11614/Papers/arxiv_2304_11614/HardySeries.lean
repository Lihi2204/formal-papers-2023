module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Nguyen, "On Some Series Involving
   Harmonic and Skew-Harmonic Numbers", arXiv:2304.11614, https://arxiv.org/abs/2304.11614, DOI:
   https://doi.org/10.7153/jca-2023-22-03. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BarnesG
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hardy Series Involving Rising Factorials, the Gamma Function, and the Barnes G-Function

This module formalizes the unweighted Hardy-type infinite series of `arXiv:2304.11614`, evaluating
both the conditionally convergent alternating series
`\sum_{n=1}^\infty (-1)^n (H_n - \log\sqrt[k]{(n+x-1)^{\overline{k}}} - \gamma)` in terms of the
Euler Gamma function and the absolutely convergent series
`\sum_{n=1}^\infty (H_n - \log\sqrt[k]{(n+x-1)^{\overline{k}}} - \gamma + \frac{x-2}{n} +`
`\frac{k}{2n})` in terms of the Barnes `G`-function, together with their specializations at `x = 1`
and `k = 1`. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_11614

open Filter Topology Finset Polynomial

/-! ### Finite-Sum, Harmonic, and Weierstrass Gamma Helpers -/

private theorem sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ m ∈ Finset.range N, f (m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by
      simp
    rw [hIcc, Finset.sum_insert hnotmem, ih, Finset.sum_range_succ, add_comm]

private theorem sum_range_cast_real (k : ℕ) :
    ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_range_log_add_one_eq_log_factorial (N : ℕ) :
    ∑ m ∈ Finset.range N, Real.log ((m + 1 : ℕ) : ℝ) = Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), add_comm]

private theorem harmonic_succ_real (n : ℕ) :
    (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [harmonic_succ]
  push_cast
  ring

private theorem sum_range_inv_add_one_eq_harmonic (N : ℕ) :
    ∑ m ∈ Finset.range N, (1 / ((m + 1 : ℕ) : ℝ)) = (harmonic N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ_real]

private theorem sum_range_harmonic_succ (N : ℕ) :
    ∑ m ∈ Finset.range N, (harmonic (m + 1) : ℝ) =
      ((N : ℝ) + 1) * (harmonic N : ℝ) - (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ_real]
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    push_cast at hpos ⊢
    field_simp
    ring

private theorem tendsto_div_add_one_atTop (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)

private theorem summable_inv_add_one_sq :
    Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
  have hp : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  exact (summable_nat_add_iff 1).mpr hp

private theorem summable_log_one_add_div_sub (z : ℝ) :
    Summable (fun m : ℕ ↦
      Real.log (1 + z / ((m + 1 : ℕ) : ℝ)) - z / ((m + 1 : ℕ) : ℝ)) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * |z|)
  rw [← summable_nat_add_iff M]
  refine Summable.of_norm_bounded (summable_inv_add_one_sq.mul_left (2 * z ^ 2)) fun m ↦ ?_
  set d : ℝ := ((m + M + 1 : ℕ) : ℝ)
  have hd_pos : 0 < d := by positivity
  have hd_gt : 2 * |z| < d := by
    have : (M : ℝ) < d := by
      dsimp [d]
      push_cast
      linarith
    linarith
  have hquot_le : |z| / d ≤ 1 / 2 := by
    rw [div_le_iff₀ hd_pos]
    linarith
  have habs_lt : |-(z / d)| < 1 := by
    rw [abs_neg, abs_div, abs_of_pos hd_pos]
    linarith
  have hlog := Real.abs_log_sub_add_sum_range_le habs_lt 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add,
    abs_neg, abs_div, abs_of_pos hd_pos] at hlog
  have h1 : Real.log (1 + z / d) - z / d = -(z / d) + Real.log (1 + z / d) := by ring
  rw [Real.norm_eq_abs, h1]
  have h2 : (|z| / d) ^ 2 / (1 - |z| / d) ≤ 2 * (|z| / d) ^ 2 := by
    have hden : 1 / 2 ≤ 1 - |z| / d := by linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (|z| / d)]
  have h3 : 2 * (|z| / d) ^ 2 = 2 * z ^ 2 * (1 / d ^ 2) := by
    rw [div_pow, sq_abs]
    ring
  have hd_ge : ((m + 1 : ℕ) : ℝ) ≤ d := by
    dsimp [d]
    push_cast
    linarith
  have h4 : 1 / d ^ 2 ≤ 1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    gcongr
  calc
    |-(z / d) + Real.log (1 + z / d)| ≤ (|z| / d) ^ 2 / (1 - |z| / d) := hlog
    _ ≤ 2 * (|z| / d) ^ 2 := h2
    _ = 2 * z ^ 2 * (1 / d ^ 2) := h3
    _ ≤ 2 * z ^ 2 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)

private theorem tendsto_sum_log_one_add_div_sub {z : ℝ} (hz : -1 < z) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
      (Real.log (1 + z / ((m + 1 : ℕ) : ℝ)) - z / ((m + 1 : ℕ) : ℝ)))
      atTop (𝓝 (-Real.eulerMascheroniConstant * z - Real.log (Real.Gamma (z + 1)))) := by
  have hy : 0 < z + 1 := by linarith
  have heq : (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
      (Real.log (1 + z / ((m + 1 : ℕ) : ℝ)) - z / ((m + 1 : ℕ) : ℝ))) =ᶠ[atTop] fun N : ℕ ↦
        -z * ((harmonic N : ℝ) - Real.log (N : ℝ)) -
          Real.log (1 + (z + 1) / (N : ℝ)) -
          Real.BohrMollerup.logGammaSeq (z + 1) N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : 0 < (N : ℝ) := by positivity
    have hterm : ∀ m ∈ Finset.range N,
        Real.log (1 + z / ((m + 1 : ℕ) : ℝ)) - z / ((m + 1 : ℕ) : ℝ) =
          Real.log (z + 1 + (m : ℝ)) - Real.log ((m + 1 : ℕ) : ℝ) -
            z * (1 / ((m + 1 : ℕ) : ℝ)) := by
      intro m _
      have hm1 : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
      have hzm : 0 < z + 1 + (m : ℝ) := by positivity
      have hdiv : 1 + z / ((m + 1 : ℕ) : ℝ) = (z + 1 + (m : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      rw [hdiv, Real.log_div hzm.ne' hm1.ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_range_log_add_one_eq_log_factorial,
      sum_range_inv_add_one_eq_harmonic]
    have hseq : Real.BohrMollerup.logGammaSeq (z + 1) N =
        (z + 1) * Real.log (N : ℝ) + Real.log (N.factorial : ℝ) -
          (∑ m ∈ Finset.range N, Real.log (z + 1 + (m : ℝ)) +
            Real.log (z + 1 + (N : ℝ))) := by
      rw [Real.BohrMollerup.logGammaSeq, Finset.sum_range_succ]
    have hlogN : Real.log (z + 1 + (N : ℝ)) =
        Real.log (N : ℝ) + Real.log (1 + (z + 1) / (N : ℝ)) := by
      have h1 : 0 < 1 + (z + 1) / (N : ℝ) := by positivity
      have h2 : z + 1 + (N : ℝ) = (N : ℝ) * (1 + (z + 1) / (N : ℝ)) := by
        field_simp
        ring
      rw [h2, Real.log_mul hN_pos.ne' h1.ne']
    linarith
  refine Tendsto.congr' heq.symm ?_
  have ht1 : Tendsto (fun N : ℕ ↦ -z * ((harmonic N : ℝ) - Real.log (N : ℝ))) atTop
      (𝓝 (-z * Real.eulerMascheroniConstant)) :=
    tendsto_const_nhds.mul Real.tendsto_harmonic_sub_log
  have ht2 : Tendsto (fun N : ℕ ↦ Real.log (1 + (z + 1) / (N : ℝ))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun N : ℕ ↦ 1 + (z + 1) / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (z + 1))
    rw [add_zero] at hdiv
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
    rwa [Real.log_one] at hlog
  have ht3 := Real.BohrMollerup.tendsto_log_gamma hy
  have hlim : -z * Real.eulerMascheroniConstant - 0 - Real.log (Real.Gamma (z + 1)) =
      -Real.eulerMascheroniConstant * z - Real.log (Real.Gamma (z + 1)) := by ring
  rw [← hlim]
  exact (ht1.sub ht2).sub ht3

/-- Logarithmic form of Weierstrass's infinite-product representation of the Gamma function:
for `z > -1`, `\sum_{n=1}^\infty (\log(1 + z/n) - z/n) = -\gamma z - \log\Gamma(z+1)`. -/
theorem hasSum_log_one_add_div_sub {z : ℝ} (hz : -1 < z) :
    HasSum (fun m : ℕ ↦
      Real.log (1 + z / ((m + 1 : ℕ) : ℝ)) - z / ((m + 1 : ℕ) : ℝ))
      (-Real.eulerMascheroniConstant * z - Real.log (Real.Gamma (z + 1))) := by
  have hs := summable_log_one_add_div_sub z
  have huniq := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (tendsto_sum_log_one_add_div_sub hz)
  exact huniq ▸ hs.hasSum

/-! ### Alternating Pochhammer Hardy Series -/

private theorem abel_sum_alternating (b : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * b n =
      (-1 + (-1 : ℝ) ^ N) / 2 * b (N + 1) +
        ∑ n ∈ Finset.Icc 1 N, (1 - (-1 : ℝ) ^ n) / 2 * (b (n + 1) - b n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, ih, pow_succ]
    ring

private theorem sum_Icc_even_odd_projector (c : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 (2 * M), (1 - (-1 : ℝ) ^ n) / 2 * c n =
      ∑ m ∈ Finset.range M, c (2 * m + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
    have hIcc2 : Finset.Icc 1 (2 * M + 1 + 1) =
        insert (2 * M + 1 + 1) (insert (2 * M + 1) (Finset.Icc 1 (2 * M))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnm1 : 2 * M + 1 + 1 ∉ insert (2 * M + 1) (Finset.Icc 1 (2 * M)) := by
      simp
    have hnm2 : 2 * M + 1 ∉ Finset.Icc 1 (2 * M) := by simp
    have hpow_even : (-1 : ℝ) ^ (2 * M + 1 + 1) = 1 := by
      have : 2 * M + 1 + 1 = 2 * (M + 1) := by omega
      rw [this, pow_mul]
      norm_num
    have hpow_odd : (-1 : ℝ) ^ (2 * M + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [h1, hIcc2, Finset.sum_insert hnm1, Finset.sum_insert hnm2, ih,
      hpow_even, hpow_odd, Finset.sum_range_succ]
    ring

private theorem sum_Icc_odd_projector (c : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 - (-1 : ℝ) ^ n) / 2 * c n =
      ∑ m ∈ Finset.range ((N + 1) / 2), c (2 * m + 1) := by
  rcases Nat.even_or_odd N with ⟨M, rfl⟩ | ⟨M, rfl⟩
  · have h2M : M + M = 2 * M := by omega
    have hdiv : (2 * M + 1) / 2 = M := by omega
    rw [h2M, hdiv, sum_Icc_even_odd_projector]
  · have hdiv : (2 * M + 1 + 1) / 2 = M + 1 := by omega
    have hIcc : Finset.Icc 1 (2 * M + 1) = insert (2 * M + 1) (Finset.Icc 1 (2 * M)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnm : 2 * M + 1 ∉ Finset.Icc 1 (2 * M) := by simp
    have hpow_odd : (-1 : ℝ) ^ (2 * M + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hdiv, hIcc, Finset.sum_insert hnm, sum_Icc_even_odd_projector, hpow_odd,
      Finset.sum_range_succ]
    ring

private noncomputable def hardyPochhammerTerm (k : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (harmonic n : ℝ) -
    Real.log (((ascPochhammer ℝ k).eval ((n : ℝ) + x - 1)) ^ (1 / (k : ℝ))) -
    Real.eulerMascheroniConstant

private theorem log_rpow_ascPochhammer {z : ℝ} (hz : 0 < z) (k : ℕ) :
    Real.log (((ascPochhammer ℝ k).eval z) ^ (1 / (k : ℝ))) =
      (∑ j ∈ Finset.range k, Real.log (z + (j : ℝ))) / (k : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  have hpos : 0 < (ascPochhammer ℝ k).eval z := ascPochhammer_pos k z hz
  rw [Real.log_rpow hpos]
  have hsum : Real.log ((ascPochhammer ℝ k).eval z) =
      ∑ j ∈ Finset.range k, Real.log (z + (j : ℝ)) := by
    clear hk0 hpos
    induction k with
    | zero => simp [ascPochhammer_zero]
    | succ k ih =>
      have hk_pos : 0 < (ascPochhammer ℝ k).eval z := ascPochhammer_pos k z hz
      have hzk_pos : 0 < z + (k : ℝ) := by positivity
      rw [ascPochhammer_succ_eval, Real.log_mul hk_pos.ne' hzk_pos.ne', ih,
        Finset.sum_range_succ]
  rw [hsum]
  ring

private theorem hardyPochhammerTerm_eq_sum {k : ℕ} {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    hardyPochhammerTerm k x n =
      (harmonic n : ℝ) -
        (∑ j ∈ Finset.range k, Real.log ((n : ℝ) + x - 1 + (j : ℝ))) / (k : ℝ) -
        Real.eulerMascheroniConstant := by
  have hz : 0 < (n : ℝ) + x - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hlog := log_rpow_ascPochhammer hz k
  rw [hardyPochhammerTerm, hlog]

private theorem hardyPochhammerTerm_succ_sub {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x)
    {n : ℕ} (hn : 1 ≤ n) :
    hardyPochhammerTerm k x (n + 1) - hardyPochhammerTerm k x n =
      1 / ((n + 1 : ℕ) : ℝ) +
        1 / (k : ℝ) * Real.log (((n : ℝ) + x - 1) / ((n : ℝ) + x + (k : ℝ) - 1)) := by
  rw [hardyPochhammerTerm_eq_sum hx (by omega), hardyPochhammerTerm_eq_sum hx hn,
    harmonic_succ_real]
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have h1 : 0 < (n : ℝ) + x - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have h2 : 0 < (n : ℝ) + x + (k : ℝ) - 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  let f : ℕ → ℝ := fun j ↦ Real.log ((n : ℝ) + x - 1 + (j : ℝ))
  have hshift : (∑ j ∈ Finset.range k, Real.log (((n + 1 : ℕ) : ℝ) + x - 1 + (j : ℝ))) -
      (∑ j ∈ Finset.range k, Real.log ((n : ℝ) + x - 1 + (j : ℝ))) =
      Real.log ((n : ℝ) + x + (k : ℝ) - 1) - Real.log ((n : ℝ) + x - 1) := by
    have hcongr : ∀ j ∈ Finset.range k,
        Real.log (((n + 1 : ℕ) : ℝ) + x - 1 + (j : ℝ)) = f (j + 1) := by
      intro j _
      dsimp [f]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_sub_distrib, Finset.sum_range_sub f k]
    dsimp [f]
    have htop : (n : ℝ) + x - 1 + (k : ℝ) = (n : ℝ) + x + (k : ℝ) - 1 := by ring
    simp [htop]
  have hdiv : -(Real.log ((n : ℝ) + x + (k : ℝ) - 1) - Real.log ((n : ℝ) + x - 1)) =
      Real.log (((n : ℝ) + x - 1) / ((n : ℝ) + x + (k : ℝ) - 1)) := by
    rw [Real.log_div h1.ne' h2.ne']
    ring
  calc
    (harmonic n : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) -
        (∑ j ∈ Finset.range k, Real.log (((n + 1 : ℕ) : ℝ) + x - 1 + (j : ℝ))) / (k : ℝ) -
        Real.eulerMascheroniConstant -
        ((harmonic n : ℝ) -
          (∑ j ∈ Finset.range k, Real.log ((n : ℝ) + x - 1 + (j : ℝ))) / (k : ℝ) -
          Real.eulerMascheroniConstant)
      = 1 / ((n + 1 : ℕ) : ℝ) + 1 / (k : ℝ) *
          (-((∑ j ∈ Finset.range k, Real.log (((n + 1 : ℕ) : ℝ) + x - 1 + (j : ℝ))) -
            (∑ j ∈ Finset.range k, Real.log ((n : ℝ) + x - 1 + (j : ℝ))))) := by ring
    _ = 1 / ((n + 1 : ℕ) : ℝ) +
          1 / (k : ℝ) * Real.log (((n : ℝ) + x - 1) / ((n : ℝ) + x + (k : ℝ) - 1)) := by
        rw [hshift, hdiv]

private theorem tendsto_hardyPochhammerTerm_succ {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ hardyPochhammerTerm k x (n + 1)) atTop (𝓝 0) := by
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have heq : (fun n : ℕ ↦ hardyPochhammerTerm k x (n + 1)) = fun n : ℕ ↦
      ((harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) - Real.eulerMascheroniConstant) -
        (∑ j ∈ Finset.range k,
          Real.log (1 + (x + (j : ℝ) - 1) / ((n + 1 : ℕ) : ℝ))) / (k : ℝ) := by
    ext n
    rw [hardyPochhammerTerm_eq_sum hx (by omega)]
    have hn1 : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsum : ∑ j ∈ Finset.range k, Real.log (((n + 1 : ℕ) : ℝ) + x - 1 + (j : ℝ)) =
        (k : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) +
          ∑ j ∈ Finset.range k, Real.log (1 + (x + (j : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) := by
      have hterm : ∀ j ∈ Finset.range k,
          Real.log (((n + 1 : ℕ) : ℝ) + x - 1 + (j : ℝ)) =
            Real.log ((n + 1 : ℕ) : ℝ) +
              Real.log (1 + (x + (j : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) := by
        intro j _
        have hpos : 0 < 1 + (x + (j : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) := by
          have : 0 < ((n + 1 : ℕ) : ℝ) + x - 1 + (j : ℝ) := by
            push_cast
            linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
          have hq : 1 + (x + (j : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) =
              (((n + 1 : ℕ) : ℝ) + x - 1 + (j : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
            field_simp
            ring
          rw [hq]
          positivity
        have hmul : ((n + 1 : ℕ) : ℝ) + x - 1 + (j : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (1 + (x + (j : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) := by
          field_simp
          ring
        rw [hmul, Real.log_mul hn1.ne' hpos.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    rw [hsum]
    field_simp
    ring
  rw [heq]
  have ht1 : Tendsto (fun n : ℕ ↦
      (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) - Real.eulerMascheroniConstant)
      atTop (𝓝 0) := by
    have hh := (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)).sub_const
      Real.eulerMascheroniConstant
    simpa using hh
  have hterm_zero : ∀ j : ℕ,
      Tendsto (fun n : ℕ ↦ Real.log (1 + (x + (j : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
    intro j
    have hd : Tendsto (fun n : ℕ ↦ 1 + (x + (j : ℝ) - 1) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_div_add_one_atTop (x + (j : ℝ) - 1))
    rw [add_zero] at hd
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hd
    rwa [Real.log_one] at hlog
  have hsum : ∀ m : ℕ,
      Tendsto (fun n : ℕ ↦
        ∑ j ∈ Finset.range m, Real.log (1 + (x + (j : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      simpa using ih.add (hterm_zero m)
  have ht2 : Tendsto (fun n : ℕ ↦
      (∑ j ∈ Finset.range k,
        Real.log (1 + (x + (j : ℝ) - 1) / ((n + 1 : ℕ) : ℝ))) / (k : ℝ))
      atTop (𝓝 0) := by
    simpa using (hsum k).div_const (k : ℝ)
  simpa using ht1.sub ht2

private theorem hasSum_hardyPochhammer_odd_diff {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℕ ↦
      hardyPochhammerTerm k x (2 * m + 2) - hardyPochhammerTerm k x (2 * m + 1))
      (Real.eulerMascheroniConstant / 2 +
        1 / (k : ℝ) * Real.log (Real.Gamma ((x + (k : ℝ)) / 2) / Real.Gamma (x / 2))) := by
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hz1 : -1 < (x - 2) / 2 := by linarith
  have hz2 : -1 < (x + (k : ℝ) - 2) / 2 := by linarith
  have hs1 := hasSum_log_one_add_div_sub hz1
  have hs2 := hasSum_log_one_add_div_sub hz2
  have hdiff := (hs1.sub hs2).mul_left (1 / (k : ℝ))
  have hterm : (fun m : ℕ ↦ 1 / (k : ℝ) *
      ((Real.log (1 + ((x - 2) / 2) / ((m + 1 : ℕ) : ℝ)) -
          ((x - 2) / 2) / ((m + 1 : ℕ) : ℝ)) -
        (Real.log (1 + ((x + (k : ℝ) - 2) / 2) / ((m + 1 : ℕ) : ℝ)) -
          ((x + (k : ℝ) - 2) / 2) / ((m + 1 : ℕ) : ℝ)))) =
      fun m : ℕ ↦
        hardyPochhammerTerm k x (2 * m + 2) - hardyPochhammerTerm k x (2 * m + 1) := by
    ext m
    have hstep := hardyPochhammerTerm_succ_sub hk hx (n := 2 * m + 1) (by omega)
    have h2m2 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [h2m2] at hstep
    rw [hstep]
    have hm1 : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have hp1 : 0 < ((2 * m + 1 : ℕ) : ℝ) + x - 1 := by
      push_cast
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hp2 : 0 < ((2 * m + 1 : ℕ) : ℝ) + x + (k : ℝ) - 1 := by
      push_cast
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hq1 : 1 + ((x - 2) / 2) / ((m + 1 : ℕ) : ℝ) =
        (((2 * m + 1 : ℕ) : ℝ) + x - 1) / (2 * ((m + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp
      ring
    have hq2 : 1 + ((x + (k : ℝ) - 2) / 2) / ((m + 1 : ℕ) : ℝ) =
        (((2 * m + 1 : ℕ) : ℝ) + x + (k : ℝ) - 1) / (2 * ((m + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp
      ring
    have h2m_cast : ((2 * m + 1 + 1 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hq1, hq2, Real.log_div hp1.ne' (by positivity), Real.log_div hp2.ne' (by positivity),
      Real.log_div hp1.ne' hp2.ne', h2m_cast]
    field_simp
    ring
  have hval : 1 / (k : ℝ) *
      ((-Real.eulerMascheroniConstant * ((x - 2) / 2) -
          Real.log (Real.Gamma ((x - 2) / 2 + 1))) -
        (-Real.eulerMascheroniConstant * ((x + (k : ℝ) - 2) / 2) -
          Real.log (Real.Gamma ((x + (k : ℝ) - 2) / 2 + 1)))) =
      Real.eulerMascheroniConstant / 2 +
        1 / (k : ℝ) * Real.log (Real.Gamma ((x + (k : ℝ)) / 2) / Real.Gamma (x / 2)) := by
    have hg1 : (x - 2) / 2 + 1 = x / 2 := by ring
    have hg2 : (x + (k : ℝ) - 2) / 2 + 1 = (x + (k : ℝ)) / 2 := by ring
    have hpos1 : 0 < Real.Gamma (x / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hpos2 : 0 < Real.Gamma ((x + (k : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
    rw [hg1, hg2, Real.log_div hpos2.ne' hpos1.ne']
    field_simp
    ring
  rw [hterm, hval] at hdiff
  exact hdiff

/-- Evaluation of the generalized alternating Hardy series involving the `k`-th root of the
rising factorial: for `k ≥ 1` and `x > 0`,
`\sum_{n=1}^\infty (-1)^n (H_n - \log((n+x-1)^{\overline{k}})^{1/k} - \gamma)` converges to
`\gamma / 2 + \frac{1}{k}\log(\Gamma((x+k)/2) / \Gamma(x/2))`. -/
theorem tendsto_alternating_hardy_pochhammer {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n *
      ((harmonic n : ℝ) -
        Real.log (((ascPochhammer ℝ k).eval ((n : ℝ) + x - 1)) ^ (1 / (k : ℝ))) -
        Real.eulerMascheroniConstant))
      atTop
      (𝓝 (Real.eulerMascheroniConstant / 2 +
        1 / (k : ℝ) * Real.log (Real.Gamma ((x + (k : ℝ)) / 2) / Real.Gamma (x / 2)))) := by
  have heq : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n *
      ((harmonic n : ℝ) -
        Real.log (((ascPochhammer ℝ k).eval ((n : ℝ) + x - 1)) ^ (1 / (k : ℝ))) -
        Real.eulerMascheroniConstant)) = fun N : ℕ ↦
      (-1 + (-1 : ℝ) ^ N) / 2 * hardyPochhammerTerm k x (N + 1) +
        ∑ m ∈ Finset.range ((N + 1) / 2),
          (hardyPochhammerTerm k x (2 * m + 2) - hardyPochhammerTerm k x (2 * m + 1)) := by
    ext N
    change ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * hardyPochhammerTerm k x n = _
    rw [abel_sum_alternating,
      sum_Icc_odd_projector (fun n ↦ hardyPochhammerTerm k x (n + 1) - hardyPochhammerTerm k x n)]
  rw [heq]
  have hbnd : Tendsto (fun N : ℕ ↦
      (-1 + (-1 : ℝ) ^ N) / 2 * hardyPochhammerTerm k x (N + 1)) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun N : ℕ ↦ ‖hardyPochhammerTerm k x (N + 1)‖) atTop (𝓝 0) := by
      simpa using (tendsto_hardyPochhammerTerm_succ hk hx).norm
    refine squeeze_zero_norm (fun N ↦ ?_) hnorm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hcoeff : |(-1 + (-1 : ℝ) ^ N) / 2| ≤ 1 := by
      rcases neg_one_pow_eq_or ℝ N with h | h <;> rw [h] <;> norm_num
    exact mul_le_of_le_one_left (abs_nonneg _) hcoeff
  have hdiv_atTop : Tendsto (fun N : ℕ ↦ (N + 1) / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨2 * b, fun N hN ↦ ?_⟩
    omega
  have hmain := (hasSum_hardyPochhammer_odd_diff hk hx).tendsto_sum_nat.comp hdiv_atTop
  simpa using hbnd.add hmain

/-- Specialization of the alternating rising-factorial Hardy series at `x = 1`: for `k ≥ 1`,
`\sum_{n=1}^\infty (-1)^n (H_n - \log(n^{\overline{k}})^{1/k} - \gamma)` converges to
`\gamma / 2 - \log\pi / (2k) + \frac{1}{k}\log\Gamma((k+1)/2)`. -/
theorem tendsto_alternating_hardy_pochhammer_one {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n *
      ((harmonic n : ℝ) -
        Real.log (((ascPochhammer ℝ k).eval (n : ℝ)) ^ (1 / (k : ℝ))) -
        Real.eulerMascheroniConstant))
      atTop
      (𝓝 (Real.eulerMascheroniConstant / 2 - Real.log Real.pi / (2 * (k : ℝ)) +
        1 / (k : ℝ) * Real.log (Real.Gamma (((k : ℝ) + 1) / 2)))) := by
  have h := tendsto_alternating_hardy_pochhammer hk zero_lt_one
  have hterm : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n *
      ((harmonic n : ℝ) -
        Real.log (((ascPochhammer ℝ k).eval ((n : ℝ) + 1 - 1)) ^ (1 / (k : ℝ))) -
        Real.eulerMascheroniConstant)) =
      fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n *
        ((harmonic n : ℝ) -
          Real.log (((ascPochhammer ℝ k).eval (n : ℝ)) ^ (1 / (k : ℝ))) -
          Real.eulerMascheroniConstant) := by
    ext N
    congr 1 with n
    rw [add_sub_cancel_right]
  have hrhs : Real.eulerMascheroniConstant / 2 +
      1 / (k : ℝ) * Real.log (Real.Gamma ((1 + (k : ℝ)) / 2) / Real.Gamma (1 / 2)) =
      Real.eulerMascheroniConstant / 2 - Real.log Real.pi / (2 * (k : ℝ)) +
        1 / (k : ℝ) * Real.log (Real.Gamma (((k : ℝ) + 1) / 2)) := by
    have hgpos : 0 < Real.Gamma (((k : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have h1k : (1 + (k : ℝ)) / 2 = ((k : ℝ) + 1) / 2 := by ring
    rw [h1k, Real.Gamma_one_half_eq,
      Real.log_div hgpos.ne' (Real.sqrt_pos.mpr Real.pi_pos).ne',
      Real.log_sqrt Real.pi_pos.le]
    ring
  rw [hterm, hrhs] at h
  exact h

/-- Specialization of the alternating rising-factorial Hardy series at `k = 1`: for `x > 0`,
`\sum_{n=1}^\infty (-1)^n (H_n - \log(n+x-1) - \gamma)` converges to
`\gamma / 2 + \log(\Gamma((x+1)/2) / \Gamma(x/2))`. -/
theorem tendsto_alternating_hardy_log_shift {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n *
      ((harmonic n : ℝ) - Real.log ((n : ℝ) + x - 1) - Real.eulerMascheroniConstant))
      atTop
      (𝓝 (Real.eulerMascheroniConstant / 2 +
        Real.log (Real.Gamma ((x + 1) / 2) / Real.Gamma (x / 2)))) := by
  have h := tendsto_alternating_hardy_pochhammer (le_rfl : 1 ≤ 1) hx
  have hterm : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n *
      ((harmonic n : ℝ) -
        Real.log (((ascPochhammer ℝ 1).eval ((n : ℝ) + x - 1)) ^ (1 / ((1 : ℕ) : ℝ))) -
        Real.eulerMascheroniConstant)) =
      fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n *
        ((harmonic n : ℝ) - Real.log ((n : ℝ) + x - 1) - Real.eulerMascheroniConstant) := by
    ext N
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [ascPochhammer_one]
  rw [hterm] at h
  simpa using h

/-- Hardy's classical alternating series `\sum_{n=1}^\infty (-1)^n (H_n - \log n - \gamma) =
(\gamma - \log\pi) / 2`. -/
theorem tendsto_alternating_hardy :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n *
      ((harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant))
      atTop
      (𝓝 ((Real.eulerMascheroniConstant - Real.log Real.pi) / 2)) := by
  have h := tendsto_alternating_hardy_log_shift zero_lt_one
  have hterm : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n *
      ((harmonic n : ℝ) - Real.log ((n : ℝ) + 1 - 1) - Real.eulerMascheroniConstant)) =
      fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n *
        ((harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant) := by
    ext N
    congr 1 with n
    rw [add_sub_cancel_right]
  have hrhs : Real.eulerMascheroniConstant / 2 +
      Real.log (Real.Gamma ((1 + 1) / 2) / Real.Gamma (1 / 2)) =
      (Real.eulerMascheroniConstant - Real.log Real.pi) / 2 := by
    have h2 : (1 + 1 : ℝ) / 2 = 1 := by norm_num
    rw [h2, Real.Gamma_one, Real.Gamma_one_half_eq, one_div, Real.log_inv,
      Real.log_sqrt Real.pi_pos.le]
    ring
  rw [hterm, hrhs] at h
  exact h

/-! ### Absolutely Convergent Pochhammer–Barnes G Hardy Series -/

private noncomputable def furduiTerm (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant - 1 / (2 * (n : ℝ))

private theorem abs_furduiTerm_sub_succ_le {m : ℕ} (hm : 2 ≤ m) :
    |furduiTerm m - furduiTerm (m + 1)| ≤ 1 / ((m : ℝ) - 1) ^ 2 - 1 / (m : ℝ) ^ 2 := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm_pos : 0 < (m : ℝ) := by linarith
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hlog_step : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) =
      Real.log (1 + 1 / (m : ℝ)) := by
    have hq : 1 + 1 / (m : ℝ) = ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
      push_cast
      field_simp
    rw [hq, Real.log_div (by positivity) hm_pos.ne']
  have hdecomp : furduiTerm m - furduiTerm (m + 1) =
      (-(1 / (m : ℝ)) + (1 / (m : ℝ)) ^ 2 / 2 + Real.log (1 + 1 / (m : ℝ))) -
        1 / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1)) := by
    rw [furduiTerm, furduiTerm, harmonic_succ_real]
    have h1 : Real.log ((m + 1 : ℕ) : ℝ) = Real.log (m : ℝ) + Real.log (1 + 1 / (m : ℝ)) := by
      linarith [hlog_step]
    rw [h1]
    push_cast
    field_simp
    ring
  have habs_lt : |-(1 / (m : ℝ))| < 1 := by
    rw [abs_neg, abs_of_pos (by positivity)]
    have : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hm_ge2
    linarith
  have htaylor := Real.abs_log_sub_add_sum_range_le habs_lt 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, pow_one, div_one, sub_neg_eq_add, abs_neg,
    abs_of_pos (one_div_pos.mpr hm_pos)] at htaylor
  have htaylor_eq : (-(1 / (m : ℝ)) + (-(1 / (m : ℝ))) ^ 2 / (1 + 1) +
      Real.log (1 + 1 / (m : ℝ))) =
      -(1 / (m : ℝ)) + (1 / (m : ℝ)) ^ 2 / 2 + Real.log (1 + 1 / (m : ℝ)) := by ring
  have hrhs_eq : (1 / (m : ℝ)) ^ (2 + 1) / (1 - 1 / (m : ℝ)) =
      1 / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) := by
    rw [one_div_pow]
    field_simp
  rw [htaylor_eq, hrhs_eq] at htaylor
  have htri : |furduiTerm m - furduiTerm (m + 1)| ≤
      1 / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) + 1 / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1)) := by
    rw [hdecomp]
    have hsub_le :
        |(-(1 / (m : ℝ)) + (1 / (m : ℝ)) ^ 2 / 2 + Real.log (1 + 1 / (m : ℝ))) -
          1 / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1))| ≤
        |-(1 / (m : ℝ)) + (1 / (m : ℝ)) ^ 2 / 2 + Real.log (1 + 1 / (m : ℝ))| +
          |1 / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1))| := by
      have hn :=
        norm_sub_le (-(1 / (m : ℝ)) + (1 / (m : ℝ)) ^ 2 / 2 + Real.log (1 + 1 / (m : ℝ)))
          (1 / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1)))
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at hn
    have hpos_term : 0 < 1 / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1)) := by positivity
    rw [abs_of_pos hpos_term] at hsub_le
    linarith
  have hgap : 0 ≤ (1 / ((m : ℝ) - 1) ^ 2 - 1 / (m : ℝ) ^ 2) -
      (1 / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) + 1 / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1))) := by
    have heq : (1 / ((m : ℝ) - 1) ^ 2 - 1 / (m : ℝ) ^ 2) -
        (1 / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) + 1 / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1))) =
        ((m : ℝ) ^ 2 + 4 * (m : ℝ) - 1) /
          (2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 * ((m : ℝ) + 1)) := by
      field_simp
      ring
    rw [heq]
    exact div_nonneg (by nlinarith) (by positivity)
  linarith

private theorem abs_furduiTerm_sub_add_le {n : ℕ} (hn : 2 ≤ n) (K : ℕ) :
    |furduiTerm n - furduiTerm (n + K)| ≤
      1 / ((n : ℝ) - 1) ^ 2 - 1 / (((n + K : ℕ) : ℝ) - 1) ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : furduiTerm n - furduiTerm (n + (K + 1)) =
        (furduiTerm n - furduiTerm (n + K)) + (furduiTerm (n + K) - furduiTerm (n + K + 1)) := by
      have : n + (K + 1) = n + K + 1 := by omega
      rw [this]
      ring
    have hstep := abs_furduiTerm_sub_succ_le (m := n + K) (by omega)
    calc
      |furduiTerm n - furduiTerm (n + (K + 1))|
        ≤ |furduiTerm n - furduiTerm (n + K)| +
            |furduiTerm (n + K) - furduiTerm (n + K + 1)| := by
          rw [hsplit]
          exact abs_add_le _ _
      _ ≤ (1 / ((n : ℝ) - 1) ^ 2 - 1 / (((n + K : ℕ) : ℝ) - 1) ^ 2) +
            (1 / (((n + K : ℕ) : ℝ) - 1) ^ 2 - 1 / ((n + K : ℕ) : ℝ) ^ 2) :=
          add_le_add ih hstep
      _ = 1 / ((n : ℝ) - 1) ^ 2 - 1 / (((n + (K + 1) : ℕ) : ℝ) - 1) ^ 2 := by
          have hcast : (((n + (K + 1) : ℕ) : ℝ) - 1) = ((n + K : ℕ) : ℝ) := by
            push_cast
            ring
          rw [hcast]
          ring

private theorem tendsto_furduiTerm : Tendsto furduiTerm atTop (𝓝 0) := by
  have ht1 : Tendsto (fun n : ℕ ↦
      (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant) atTop (𝓝 0) := by
    simpa using Real.tendsto_harmonic_sub_log.sub_const Real.eulerMascheroniConstant
  have ht2 : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [div_div] using tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)
  have hsub := ht1.sub ht2
  rw [sub_zero] at hsub
  exact hsub

private theorem abs_furduiTerm_le {n : ℕ} (hn : 2 ≤ n) :
    |furduiTerm n| ≤ 1 / ((n : ℝ) - 1) ^ 2 := by
  have ht : Tendsto (fun K : ℕ ↦ |furduiTerm n - furduiTerm (n + K)|)
      atTop (𝓝 |furduiTerm n|) := by
    have hshift : Tendsto (fun K : ℕ ↦ furduiTerm (n + K)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, add_comm] using
        tendsto_furduiTerm.comp (tendsto_add_atTop_nat n)
    simpa using (tendsto_const_nhds.sub hshift).abs
  refine le_of_tendsto ht (Filter.Eventually.of_forall fun K ↦ ?_)
  have hle := abs_furduiTerm_sub_add_le hn K
  have hnonneg : 0 ≤ 1 / (((n + K : ℕ) : ℝ) - 1) ^ 2 := by positivity
  linarith

private theorem summable_furduiTerm_succ : Summable (fun m : ℕ ↦ furduiTerm (m + 1)) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded summable_inv_add_one_sq fun m ↦ ?_
  rw [Real.norm_eq_abs]
  have hb := abs_furduiTerm_le (n := m + 1 + 1) (by omega)
  have hcast : (((m + 1 + 1 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rwa [hcast] at hb

private theorem tendsto_robbinsRem : Tendsto Real.robbinsRem atTop (𝓝 0) := by
  have hlow : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ Real.robbinsRem n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlt := Real.one_div_twelve_mul_add_one_lt_robbinsRem hn
    have hpos : (0 : ℝ) < 1 / (12 * (n : ℝ) + 1) := by positivity
    linarith
  have hhigh : ∀ᶠ n : ℕ in atTop, Real.robbinsRem n ≤ 1 / (12 * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (Real.robbinsRem_lt_one_div_twelve_mul hn).le
  have ht : Tendsto (fun n : ℕ ↦ 1 / (12 * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [div_div] using tendsto_const_div_atTop_nhds_zero_nat (1 / 12 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht hlow hhigh

/-- Evaluation of the absolutely convergent series
`\sum_{n=1}^\infty (H_n - \log n - \gamma - \frac{1}{2n}) = \frac{\gamma + 1 - \log(2\pi)}{2}`. -/
theorem hasSum_harmonic_sub_log_sub_euler_sub_half :
    HasSum (fun m : ℕ ↦ (harmonic (m + 1) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) -
      Real.eulerMascheroniConstant - 1 / (2 * ((m + 1 : ℕ) : ℝ)))
      ((Real.eulerMascheroniConstant + 1 - Real.log (2 * Real.pi)) / 2) := by
  change HasSum (fun m : ℕ ↦ furduiTerm (m + 1)) _
  have hs := summable_furduiTerm_succ
  suffices ht : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, furduiTerm (m + 1)) atTop
      (𝓝 ((Real.eulerMascheroniConstant + 1 - Real.log (2 * Real.pi)) / 2)) by
    exact (tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ht) ▸ hs.hasSum
  have heq : (fun N : ℕ ↦ ∑ m ∈ Finset.range N, furduiTerm (m + 1)) =ᶠ[atTop] fun N : ℕ ↦
      (Real.eulerMascheroniConstant + 1 - Real.log (2 * Real.pi)) / 2 +
        ((N : ℝ) + 1 / 2) * furduiTerm N + 1 / (4 * (N : ℝ)) - Real.robbinsRem N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN_pos : 0 < (N : ℝ) := by positivity
    have hsum_half : ∑ m ∈ Finset.range N, (1 / (2 * ((m + 1 : ℕ) : ℝ))) =
        (1 / 2 : ℝ) * (harmonic N : ℝ) := by
      have hcongr : ∀ m ∈ Finset.range N,
          (1 / (2 * ((m + 1 : ℕ) : ℝ))) = (1 / 2 : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) := by
        intro m _
        ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_range_inv_add_one_eq_harmonic]
    have hsum : ∑ m ∈ Finset.range N, furduiTerm (m + 1) =
        ((N : ℝ) + 1) * (harmonic N : ℝ) - (N : ℝ) - Real.log (N.factorial : ℝ) -
          (N : ℝ) * Real.eulerMascheroniConstant - (1 / 2 : ℝ) * (harmonic N : ℝ) := by
      simp only [furduiTerm, Finset.sum_sub_distrib, sum_range_harmonic_succ,
        sum_range_log_add_one_eq_log_factorial, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, hsum_half]
    have hrobbins : Real.log (N.factorial : ℝ) =
        ((N : ℝ) + 1 / 2) * Real.log (N : ℝ) - (N : ℝ) + Real.log (2 * Real.pi) / 2 +
          Real.robbinsRem N := by
      have hr := Real.robbinsRem_def N
      have hlog : Real.log (2 * Real.pi * (N : ℝ)) =
          Real.log (2 * Real.pi) + Real.log (N : ℝ) :=
        Real.log_mul (by positivity) hN_pos.ne'
      linarith
    have hfN : furduiTerm N =
        (harmonic N : ℝ) - Real.log (N : ℝ) - Real.eulerMascheroniConstant -
          1 / (2 * (N : ℝ)) := rfl
    rw [hsum, hrobbins, hfN]
    field_simp
    ring
  refine Tendsto.congr' heq.symm ?_
  have ht_rem : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1 / 2) * furduiTerm N) atTop (𝓝 0) := by
    have hmaj_shift : Tendsto (fun N : ℕ ↦ 3 / ((N : ℝ) - 1)) atTop (𝓝 0) := by
      have hcomp := (tendsto_div_add_one_atTop 3).comp (tendsto_sub_atTop_nat 2)
      refine Tendsto.congr' ?_ hcomp
      filter_upwards [eventually_ge_atTop 2] with N hN
      dsimp
      have hcast : (((N - 2 + 1 : ℕ) : ℝ)) = (N : ℝ) - 1 := by
        rw [Nat.cast_add, Nat.cast_sub hN]
        push_cast
        ring
      rw [hcast]
    refine squeeze_zero_norm' ?_ hmaj_shift
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    have hN1 : 0 < (N : ℝ) - 1 := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    calc
      ((N : ℝ) + 1 / 2) * |furduiTerm N|
        ≤ ((N : ℝ) + 1 / 2) * (1 / ((N : ℝ) - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (abs_furduiTerm_le hN) (by positivity)
      _ ≤ (3 * ((N : ℝ) - 1)) * (1 / ((N : ℝ) - 1) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 3 / ((N : ℝ) - 1) := by
          field_simp
  have ht_quarter : Tendsto (fun N : ℕ ↦ 1 / (4 * (N : ℝ))) atTop (𝓝 0) := by
    simpa only [div_div] using tendsto_const_div_atTop_nhds_zero_nat (1 / 4 : ℝ)
  have hcomb := (((tendsto_const_nhds
    (x := (Real.eulerMascheroniConstant + 1 - Real.log (2 * Real.pi)) / 2)).add
      ht_rem).add ht_quarter).sub tendsto_robbinsRem
  have hlim : (Real.eulerMascheroniConstant + 1 - Real.log (2 * Real.pi)) / 2 + 0 + 0 - 0 =
      (Real.eulerMascheroniConstant + 1 - Real.log (2 * Real.pi)) / 2 := by ring
  rwa [hlim] at hcomb

private theorem hasSum_single_hardy_gamma {y : ℝ} (hy : 0 < y) :
    HasSum (fun m : ℕ ↦ (harmonic (m + 1) : ℝ) - Real.log (((m + 1 : ℕ) : ℝ) + y - 1) -
      Real.eulerMascheroniConstant + y / ((m + 1 : ℕ) : ℝ) -
      3 / (2 * ((m + 1 : ℕ) : ℝ)))
      (Real.eulerMascheroniConstant * (y - 1 / 2) + (1 - Real.log (2 * Real.pi)) / 2 +
        Real.log (Real.Gamma y)) := by
  have hz : -1 < y - 1 := by linarith
  have hs := hasSum_harmonic_sub_log_sub_euler_sub_half.sub (hasSum_log_one_add_div_sub hz)
  have hterm : (fun m : ℕ ↦
      ((harmonic (m + 1) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) -
          Real.eulerMascheroniConstant - 1 / (2 * ((m + 1 : ℕ) : ℝ))) -
        (Real.log (1 + (y - 1) / ((m + 1 : ℕ) : ℝ)) - (y - 1) / ((m + 1 : ℕ) : ℝ))) =
      fun m : ℕ ↦ (harmonic (m + 1) : ℝ) - Real.log (((m + 1 : ℕ) : ℝ) + y - 1) -
        Real.eulerMascheroniConstant + y / ((m + 1 : ℕ) : ℝ) -
        3 / (2 * ((m + 1 : ℕ) : ℝ)) := by
    ext m
    have hm1 : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have hmy : 0 < ((m + 1 : ℕ) : ℝ) + y - 1 := by
      push_cast
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hq : 1 + (y - 1) / ((m + 1 : ℕ) : ℝ) =
        (((m + 1 : ℕ) : ℝ) + y - 1) / ((m + 1 : ℕ) : ℝ) := by
      field_simp
      ring
    rw [hq, Real.log_div hmy.ne' hm1.ne']
    field_simp
    ring
  have hval : (Real.eulerMascheroniConstant + 1 - Real.log (2 * Real.pi)) / 2 -
      (-Real.eulerMascheroniConstant * (y - 1) - Real.log (Real.Gamma (y - 1 + 1))) =
      Real.eulerMascheroniConstant * (y - 1 / 2) + (1 - Real.log (2 * Real.pi)) / 2 +
        Real.log (Real.Gamma y) := by
    rw [sub_add_cancel]
    ring
  rw [hterm, hval] at hs
  exact hs

private theorem sum_range_log_gamma_eq_log_barnesG_div {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ∑ j ∈ Finset.range k, Real.log (Real.Gamma (x + (j : ℝ))) =
      Real.log (Real.barnesG (x + (k : ℝ)) / Real.barnesG x) := by
  induction k with
  | zero =>
    simp [div_self (Real.barnesG_pos hx).ne']
  | succ k ih =>
    have hxk : 0 < x + (k : ℝ) := by positivity
    have hbx : 0 < Real.barnesG x := Real.barnesG_pos hx
    have hbxk : 0 < Real.barnesG (x + (k : ℝ)) := Real.barnesG_pos hxk
    have hgxk : 0 < Real.Gamma (x + (k : ℝ)) := Real.Gamma_pos_of_pos hxk
    have hcast : x + ((k + 1 : ℕ) : ℝ) = x + (k : ℝ) + 1 := by
      push_cast
      ring
    rw [Finset.sum_range_succ, ih, hcast, Real.barnesG_add_one hxk.ne',
      Real.log_div hbxk.ne' hbx.ne',
      Real.log_div (mul_pos hgxk hbxk).ne' hbx.ne',
      Real.log_mul hgxk.ne' hbxk.ne']
    ring

/-- Evaluation of the absolutely convergent rising-factorial Hardy series in terms of the Barnes
`G`-function: for `k ≥ 1` and `x > 0`,
`\sum_{n=1}^\infty (H_n - \log((n+x-1)^{\overline{k}})^{1/k} - \gamma + \frac{x-2}{n}`
`+ \frac{k}{2n})` has sum `\gamma(x + k/2 - 1) + \frac{1 - \log(2\pi)}{2}`
`+ \frac{1}{k}\log(G(x+k)/G(x))`. -/
theorem hasSum_hardy_pochhammer_barnesG {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) -
      Real.log (((ascPochhammer ℝ k).eval (((n + 1 : ℕ) : ℝ) + x - 1)) ^ (1 / (k : ℝ))) -
      Real.eulerMascheroniConstant + (x - 2) / ((n + 1 : ℕ) : ℝ) +
      (k : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)))
      (Real.eulerMascheroniConstant * (x + (k : ℝ) / 2 - 1) +
        (1 - Real.log (2 * Real.pi)) / 2 +
        1 / (k : ℝ) * Real.log (Real.barnesG (x + (k : ℝ)) / Real.barnesG x)) := by
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hsum := (hasSum_sum fun j (_ : j ∈ Finset.range k) ↦
    hasSum_single_hardy_gamma (y := x + (j : ℝ)) (by positivity)).mul_left (1 / (k : ℝ))
  have hterm : (fun n : ℕ ↦ 1 / (k : ℝ) * ∑ j ∈ Finset.range k,
      ((harmonic (n + 1) : ℝ) - Real.log (((n + 1 : ℕ) : ℝ) + (x + (j : ℝ)) - 1) -
        Real.eulerMascheroniConstant + (x + (j : ℝ)) / ((n + 1 : ℕ) : ℝ) -
        3 / (2 * ((n + 1 : ℕ) : ℝ)))) =
      fun n : ℕ ↦ (harmonic (n + 1) : ℝ) -
        Real.log (((ascPochhammer ℝ k).eval (((n + 1 : ℕ) : ℝ) + x - 1)) ^ (1 / (k : ℝ))) -
        Real.eulerMascheroniConstant + (x - 2) / ((n + 1 : ℕ) : ℝ) +
        (k : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)) := by
    ext n
    have hz : 0 < ((n + 1 : ℕ) : ℝ) + x - 1 := by
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hn1 : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpoch := log_rpow_ascPochhammer hz k
    have hcongr : ∀ j ∈ Finset.range k,
        ((harmonic (n + 1) : ℝ) - Real.log (((n + 1 : ℕ) : ℝ) + (x + (j : ℝ)) - 1) -
          Real.eulerMascheroniConstant + (x + (j : ℝ)) / ((n + 1 : ℕ) : ℝ) -
          3 / (2 * ((n + 1 : ℕ) : ℝ))) =
        ((harmonic (n + 1) : ℝ) - Real.eulerMascheroniConstant +
          (x - 3 / 2) / ((n + 1 : ℕ) : ℝ)) -
          Real.log ((((n + 1 : ℕ) : ℝ) + x - 1) + (j : ℝ)) +
          (1 / ((n + 1 : ℕ) : ℝ)) * (j : ℝ) := by
      intro j _
      have harg : ((n + 1 : ℕ) : ℝ) + (x + (j : ℝ)) - 1 =
          (((n + 1 : ℕ) : ℝ) + x - 1) + (j : ℝ) := by ring
      rw [harg]
      field_simp
      ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      sum_range_cast_real, hpoch]
    field_simp
    ring
  have hval : 1 / (k : ℝ) * ∑ j ∈ Finset.range k,
      (Real.eulerMascheroniConstant * (x + (j : ℝ) - 1 / 2) +
        (1 - Real.log (2 * Real.pi)) / 2 + Real.log (Real.Gamma (x + (j : ℝ)))) =
      Real.eulerMascheroniConstant * (x + (k : ℝ) / 2 - 1) +
        (1 - Real.log (2 * Real.pi)) / 2 +
        1 / (k : ℝ) * Real.log (Real.barnesG (x + (k : ℝ)) / Real.barnesG x) := by
    have hcongr : ∀ j ∈ Finset.range k,
        Real.eulerMascheroniConstant * (x + (j : ℝ) - 1 / 2) +
          (1 - Real.log (2 * Real.pi)) / 2 + Real.log (Real.Gamma (x + (j : ℝ))) =
        (Real.eulerMascheroniConstant * (x - 1 / 2) + (1 - Real.log (2 * Real.pi)) / 2) +
          Real.eulerMascheroniConstant * (j : ℝ) + Real.log (Real.Gamma (x + (j : ℝ))) := by
      intro j _
      ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      sum_range_cast_real, sum_range_log_gamma_eq_log_barnesG_div hx]
    field_simp
    ring
  rw [hterm, hval] at hsum
  exact hsum

/-- `tsum` form of the rising-factorial Barnes `G`-function Hardy series for `k ≥ 1` and `x > 0`. -/
theorem tsum_hardy_pochhammer_barnesG {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, ((harmonic (n + 1) : ℝ) -
      Real.log (((ascPochhammer ℝ k).eval (((n + 1 : ℕ) : ℝ) + x - 1)) ^ (1 / (k : ℝ))) -
      Real.eulerMascheroniConstant + (x - 2) / ((n + 1 : ℕ) : ℝ) +
      (k : ℝ) / (2 * ((n + 1 : ℕ) : ℝ)))) =
      Real.eulerMascheroniConstant * (x + (k : ℝ) / 2 - 1) +
        (1 - Real.log (2 * Real.pi)) / 2 +
        1 / (k : ℝ) * Real.log (Real.barnesG (x + (k : ℝ)) / Real.barnesG x) :=
  (hasSum_hardy_pochhammer_barnesG hk hx).tsum_eq

/-- Partial-sum convergence over `1 ≤ n ≤ N` for the rising-factorial Barnes `G`-function Hardy
series (`k ≥ 1`, `x > 0`). -/
theorem tendsto_sum_Icc_hardy_pochhammer_barnesG {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      ((harmonic n : ℝ) -
        Real.log (((ascPochhammer ℝ k).eval ((n : ℝ) + x - 1)) ^ (1 / (k : ℝ))) -
        Real.eulerMascheroniConstant + (x - 2) / (n : ℝ) +
        (k : ℝ) / (2 * (n : ℝ))))
      atTop
      (𝓝 (Real.eulerMascheroniConstant * (x + (k : ℝ) / 2 - 1) +
        (1 - Real.log (2 * Real.pi)) / 2 +
        1 / (k : ℝ) * Real.log (Real.barnesG (x + (k : ℝ)) / Real.barnesG x))) := by
  have ht := (hasSum_hardy_pochhammer_barnesG hk hx).tendsto_sum_nat
  simpa only [sum_Icc_one_eq_sum_range] using ht

/-- Specialization of the Barnes `G`-function Hardy series at `x = 1`: for `k ≥ 1`,
`\sum_{n=1}^\infty (H_n - \log(n^{\overline{k}})^{1/k} - \gamma + \frac{k-2}{2n})` has sum
`\frac{\gamma k + 1 - \log(2\pi)}{2} + \frac{\log G(k+1)}{k}`. -/
theorem hasSum_hardy_pochhammer_one_barnesG {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) -
      Real.log (((ascPochhammer ℝ k).eval ((n + 1 : ℕ) : ℝ)) ^ (1 / (k : ℝ))) -
      Real.eulerMascheroniConstant + ((k : ℝ) - 2) / (2 * ((n + 1 : ℕ) : ℝ)))
      ((Real.eulerMascheroniConstant * (k : ℝ) + 1 - Real.log (2 * Real.pi)) / 2 +
        Real.log (Real.barnesG ((k : ℝ) + 1)) / (k : ℝ)) := by
  have h := hasSum_hardy_pochhammer_barnesG hk zero_lt_one
  have hterm : (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) -
      Real.log (((ascPochhammer ℝ k).eval (((n + 1 : ℕ) : ℝ) + 1 - 1)) ^ (1 / (k : ℝ))) -
      Real.eulerMascheroniConstant + ((1 : ℝ) - 2) / ((n + 1 : ℕ) : ℝ) +
      (k : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) =
      fun n : ℕ ↦ (harmonic (n + 1) : ℝ) -
        Real.log (((ascPochhammer ℝ k).eval ((n + 1 : ℕ) : ℝ)) ^ (1 / (k : ℝ))) -
        Real.eulerMascheroniConstant + ((k : ℝ) - 2) / (2 * ((n + 1 : ℕ) : ℝ)) := by
    ext n
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [add_sub_cancel_right]
    field_simp
    ring
  have hval : Real.eulerMascheroniConstant * (1 + (k : ℝ) / 2 - 1) +
      (1 - Real.log (2 * Real.pi)) / 2 +
      1 / (k : ℝ) * Real.log (Real.barnesG (1 + (k : ℝ)) / Real.barnesG 1) =
      (Real.eulerMascheroniConstant * (k : ℝ) + 1 - Real.log (2 * Real.pi)) / 2 +
        Real.log (Real.barnesG ((k : ℝ) + 1)) / (k : ℝ) := by
    have h1k : 1 + (k : ℝ) = (k : ℝ) + 1 := by ring
    rw [Real.barnesG_one, div_one, h1k]
    ring
  rw [hterm, hval] at h
  exact h

/-- `tsum` form of the `x = 1` rising-factorial Barnes `G`-function Hardy series (`k ≥ 1`). -/
theorem tsum_hardy_pochhammer_one_barnesG {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, ((harmonic (n + 1) : ℝ) -
      Real.log (((ascPochhammer ℝ k).eval ((n + 1 : ℕ) : ℝ)) ^ (1 / (k : ℝ))) -
      Real.eulerMascheroniConstant + ((k : ℝ) - 2) / (2 * ((n + 1 : ℕ) : ℝ)))) =
      ((Real.eulerMascheroniConstant * (k : ℝ) + 1 - Real.log (2 * Real.pi)) / 2 +
        Real.log (Real.barnesG ((k : ℝ) + 1)) / (k : ℝ)) :=
  (hasSum_hardy_pochhammer_one_barnesG hk).tsum_eq

/-- Partial-sum convergence over `1 ≤ n ≤ N` for the `x = 1` rising-factorial Barnes `G`-function
Hardy series (`k ≥ 1`). -/
theorem tendsto_sum_Icc_hardy_pochhammer_one_barnesG {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      ((harmonic n : ℝ) -
        Real.log (((ascPochhammer ℝ k).eval (n : ℝ)) ^ (1 / (k : ℝ))) -
        Real.eulerMascheroniConstant + ((k : ℝ) - 2) / (2 * (n : ℝ))))
      atTop
      (𝓝 ((Real.eulerMascheroniConstant * (k : ℝ) + 1 - Real.log (2 * Real.pi)) / 2 +
        Real.log (Real.barnesG ((k : ℝ) + 1)) / (k : ℝ))) := by
  have ht := (hasSum_hardy_pochhammer_one_barnesG hk).tendsto_sum_nat
  simpa only [sum_Icc_one_eq_sum_range] using ht

/-- Specialization of the Barnes `G`-function Hardy series at `k = 1`: for `x > 0`,
`\sum_{n=1}^\infty (H_n - \log(n+x-1) - \gamma + \frac{x}{n} - \frac{3}{2n})` has sum
`\gamma x + \log\Gamma(x) + \frac{1 - \gamma - \log(2\pi)}{2}`. -/
theorem hasSum_hardy_log_shift_gamma {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) -
      Real.log (((n + 1 : ℕ) : ℝ) + x - 1) -
      Real.eulerMascheroniConstant + x / ((n + 1 : ℕ) : ℝ) -
      3 / (2 * ((n + 1 : ℕ) : ℝ)))
      (Real.eulerMascheroniConstant * x + Real.log (Real.Gamma x) +
        (1 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) / 2) := by
  have h := hasSum_hardy_pochhammer_barnesG (le_rfl : 1 ≤ 1) hx
  have hterm : (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) -
      Real.log (((ascPochhammer ℝ 1).eval (((n + 1 : ℕ) : ℝ) + x - 1)) ^ (1 / ((1 : ℕ) : ℝ))) -
      Real.eulerMascheroniConstant + (x - 2) / ((n + 1 : ℕ) : ℝ) +
      ((1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) =
      fun n : ℕ ↦ (harmonic (n + 1) : ℝ) -
        Real.log (((n + 1 : ℕ) : ℝ) + x - 1) -
        Real.eulerMascheroniConstant + x / ((n + 1 : ℕ) : ℝ) -
        3 / (2 * ((n + 1 : ℕ) : ℝ)) := by
    ext n
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [ascPochhammer_one, Polynomial.eval_X, Nat.cast_one, div_self one_ne_zero,
      Real.rpow_one]
    field_simp
    ring
  have hval : Real.eulerMascheroniConstant * (x + ((1 : ℕ) : ℝ) / 2 - 1) +
      (1 - Real.log (2 * Real.pi)) / 2 +
      1 / ((1 : ℕ) : ℝ) * Real.log (Real.barnesG (x + ((1 : ℕ) : ℝ)) / Real.barnesG x) =
      Real.eulerMascheroniConstant * x + Real.log (Real.Gamma x) +
        (1 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) / 2 := by
    have hbx : 0 < Real.barnesG x := Real.barnesG_pos hx
    simp only [Nat.cast_one]
    rw [Real.barnesG_add_one hx.ne', mul_div_cancel_right₀ _ hbx.ne']
    ring
  rw [hterm, hval] at h
  exact h

/-- `tsum` form of the `k = 1` shifted-logarithm Hardy series (`x > 0`). -/
theorem tsum_hardy_log_shift_gamma {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, ((harmonic (n + 1) : ℝ) -
      Real.log (((n + 1 : ℕ) : ℝ) + x - 1) -
      Real.eulerMascheroniConstant + x / ((n + 1 : ℕ) : ℝ) -
      3 / (2 * ((n + 1 : ℕ) : ℝ)))) =
      Real.eulerMascheroniConstant * x + Real.log (Real.Gamma x) +
        (1 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) / 2 :=
  (hasSum_hardy_log_shift_gamma hx).tsum_eq

/-- Partial-sum convergence over `1 ≤ n ≤ N` for the `k = 1` shifted-logarithm Hardy series
(`x > 0`). -/
theorem tendsto_sum_Icc_hardy_log_shift_gamma {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      ((harmonic n : ℝ) - Real.log ((n : ℝ) + x - 1) -
        Real.eulerMascheroniConstant + x / (n : ℝ) - 3 / (2 * (n : ℝ))))
      atTop
      (𝓝 (Real.eulerMascheroniConstant * x + Real.log (Real.Gamma x) +
        (1 - Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) / 2)) := by
  have ht := (hasSum_hardy_log_shift_gamma hx).tendsto_sum_nat
  simpa only [sum_Icc_one_eq_sum_range] using ht

end Papers.arxiv_2304_11614
