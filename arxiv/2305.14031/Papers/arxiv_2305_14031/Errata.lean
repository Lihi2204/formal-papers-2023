module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Lu Yan, "Generating functions
   of multiple $t$-star values of general level", arXiv:2305.14031,
   https://arxiv.org/abs/2305.14031, DOI: https://doi.org/10.1016/j.aam.2025.102853. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14031.Defs
public import Papers.arxiv_2305_14031.InterpolatedValues

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Source Discrepancy Counterexamples

This module provides compiling Lean counterexamples on genuine carriers satisfying all standing
and local hypotheses of the unamended statements in `main.tex`
for the boundary case $d = 0$:
* **Lemma 3.3** (`main.tex:521-529`): at $N = 1, a = 1, d = 0, z_0 = 0$ (inside the failure locus
  $d = 0, 2a \ge N$), $\widetilde{D}_{k_0}(\emptyset; (0)) = 2(-1)^{k_0}$, so
  $|\widetilde{D}_{k_0}| = 2$ for every $k_0 \in \mathbb{N}$, refuting the claimed
  $O(\log^q(Nk_0+N+a) / (k_0^p + \varepsilon))$ ($p > 1$) decay bound;
* **Theorem 3.4** (`main.tex:568-576`): at $N = 1, a = 1, d = 0, z_0 = 0$, the right-hand partial
  sums $\frac{1}{B(1,1)} \sum_{k_0=0}^K \widetilde{D}_{k_0}(\emptyset; (0))$ alternate between $2$
  and $0$ and therefore do not converge to any limit (whereas $D(\emptyset; (0)) = 1$);
* **Theorem 3.5** (`main.tex:580-588`), **Theorem 4.2** (`main.tex:653-671`),
  **Corollary 4.4** (`main.tex:690-695`), and **Corollary 4.8** (`main.tex:723-729`): at
  $N = 1, a = 1, d = 0, b_0 = 0$, $\widetilde{D}_{k_0}(\emptyset; (0)) = 2(-1)^{k_0}$ so the
  right-hand series diverges while $t_{1,1}^\star(\emptyset) = 1$;
* **Corollary 4.7** (`main.tex:712-719`): at $N = 2, a = 1, d = 0, b_0 = 0$, the literal $d = 0$
  endpoint formula with $\overline{2b_0 + 2} = \overline{2}$ gives
  $\frac{4}{\pi} \widetilde{t}_{2,1}(\overline{2}) = \frac{4G}{\pi} \ge \frac{32}{9\pi} > 1
  = t_{2,1}^\star(\emptyset)$.

## Main declarations

- `tildeD_one_one_d_zero`: exact evaluation $\widetilde{D}_{k_0}(\emptyset; (0)) = 2(-1)^{k_0}$
- `tildeDCoef_one_one_d_zero`: exact evaluation $\widetilde{D}_{k_0}(\emptyset; (0)) = 2(-1)^{k_0}$
- `counterexample_lemma_3_3`: refutation of Lemma 3.3 at $N = 1, a = 1, d = 0, z_0 = 0$
- `counterexample_theorem_3_4`: divergence of Theorem 3.4's RHS series at
  $N = 1, a = 1, d = 0, z_0 = 0$
- `counterexample_theorem_3_5`: divergence of Theorem 3.5 / Theorem 4.2 / Corollary 4.4 /
  Corollary 4.8's RHS series at $N = 1, a = 1, d = 0, b_0 = 0$
- `counterexample_corollary_4_7`: refutation of Corollary 4.7's literal $d = 0$ formula at
  $N = 2, a = 1, d = 0, b_0 = 0$
-/

@[expose] public section

namespace Papers.arxiv_2305_14031

open Filter Finset Topology

private theorem poch_two_eq_factorial_succ (k : ℕ) :
    (ascPochhammer ℝ k).eval (2 : ℝ) = ((k + 1).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]
    push_cast; ring

private theorem poch_two_div_fact_mul (k : ℕ) :
    (ascPochhammer ℝ k).eval ((2 * 1 : ℝ) / (1 : ℕ)) /
      ((k.factorial : ℝ) * ((1 : ℕ) * k + (1 : ℕ) : ℝ)) = 1 := by
  have h2 : (2 * 1 : ℝ) / (1 : ℕ) = 2 := by norm_num
  rw [h2, poch_two_eq_factorial_succ, Nat.factorial_succ]
  have hpos : (0 : ℝ) < (k.factorial : ℝ) * (k + 1 : ℝ) := by positivity
  push_cast
  field_simp [hpos.ne']

/-- At $N = 1, a = 1, d = 0, z_0 = 0$, the inner sum equals $2(-1)^{k_0}$ for every $k_0$. -/
theorem tildeD_one_one_d_zero (k₀ : ℕ) :
    tildeD 1 1 (Fin.elim0 : Fin 0 → ℕ) (fun _ => (0 : ℂ)) k₀ = 2 * (-1 : ℂ) ^ k₀ := by
  rw [tildeD_def]
  let e : AntitoneChain 0 k₀ ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => ⟨k₀, Nat.lt_succ_self k₀⟩, fun _ _ _ => le_rfl, rfl⟩
      left_inv := fun k => by
        ext i
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        exact k.2.2.symm
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e _ (fun _ : Unit => 2 * (-1 : ℂ) ^ k₀)]
  · simp
  · intro k
    have hk0 : (k.1 0 : ℕ) = k₀ := k.2.2
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hlast, hk0, Fin.prod_univ_one]
    rw [prevIndex_zero, deltaIdx_d_zero, hk0]
    have hc0 : cExt (Fin.elim0 : Fin 0 → ℕ) (0 : Fin 1).castSucc = 1 := cExt_zero _
    rw [hc0]
    simp only [Nat.reduceSub, List.replicate_zero, wHash_neg_one, Complex.ofReal_ofNat,
      zero_pow (by norm_num : 2 ≠ 0), sub_zero]
    have hpoch := poch_two_div_fact_mul k₀
    have h1 : (ascPochhammer ℝ k₀).eval ((2 * (1 : ℕ) : ℝ) / (1 : ℕ)) /
        ((k₀.factorial : ℝ) * ((1 : ℕ) * k₀ + (1 : ℕ) : ℝ)) = 1 := by
      simpa using hpoch
    rw [h1, Complex.ofReal_one, one_mul]
    have hpow : (-1 : ℂ) ^ (k₀ * 3) = (-1 : ℂ) ^ k₀ := by
      rw [mul_comm, pow_mul]; norm_num
    have hzpow : ((1 : ℕ) * (k₀ : ℂ) + (1 : ℕ)) ^ (((3 : ℕ) : ℤ) - 1) =
        ((1 : ℕ) * (k₀ : ℂ) + (1 : ℕ)) ^ 2 := by
      have h2 : (((3 : ℕ) : ℤ) - 1) = ((2 : ℕ) : ℤ) := by norm_num
      rw [h2, zpow_natCast]
    have hne : ((1 : ℕ) * (k₀ : ℂ) + (1 : ℕ)) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < (k₀ : ℝ) + 1 := by positivity
      exact pow_ne_zero 2 (by
        have h : ((1 : ℕ) * (k₀ : ℂ) + (1 : ℕ)) = (((k₀ : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [h]; exact_mod_cast this.ne')
    rw [hpow, hzpow, mul_div_assoc, div_self hne, mul_one, mul_comm]

/-- At $N = 1, a = 1, d = 0, b_0 = 0$, $\widetilde{D}_{k_0}(\emptyset; (0)) = 2(-1)^{k_0}$. -/
theorem tildeDCoef_one_one_d_zero (k₀ : ℕ) :
    tildeDCoef 1 1 (Fin.elim0 : Fin 0 → ℕ) (fun _ => 0) k₀ = 2 * (-1 : ℝ) ^ k₀ := by
  rw [tildeDCoef_def]
  let e : AntitoneChain 0 k₀ ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => ⟨k₀, Nat.lt_succ_self k₀⟩, fun _ _ _ => le_rfl, rfl⟩
      left_inv := fun k => by
        ext i
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        exact k.2.2.symm
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e _ (fun _ : Unit => 2 * (-1 : ℝ) ^ k₀)]
  · simp
  · intro k
    have hk0 : (k.1 0 : ℕ) = k₀ := k.2.2
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hlast, hk0, Fin.prod_univ_one]
    rw [prevIndex_zero, deltaIdx_d_zero, hk0]
    have hc0 : cExt (Fin.elim0 : Fin 0 → ℕ) (0 : Fin 1).castSucc = 1 := cExt_zero _
    rw [hc0]
    simp only [Nat.reduceSub, List.replicate_zero, wHash_neg_one, mul_zero, zero_add,
      Nat.sub_self, pow_zero, div_one]
    have hpoch := poch_two_div_fact_mul k₀
    have h1 : (ascPochhammer ℝ k₀).eval ((2 * (1 : ℕ) : ℝ) / (1 : ℕ)) /
        ((k₀.factorial : ℝ) * ((1 : ℕ) * k₀ + (1 : ℕ) : ℝ)) = 1 := by
      simpa using hpoch
    rw [h1, one_mul]
    have hpow : (-1 : ℝ) ^ (k₀ * 3) = (-1 : ℝ) ^ k₀ := by
      rw [mul_comm, pow_mul]; norm_num
    rw [hpow, mul_comm]

/-- Counterexample to Lemma 3.3 (`main.tex:521-529`) at $N = 1, a = 1, d = 0, z_0 = 0$:
all hypotheses ($1 \le a \le N$, $d \in \mathbb{N}_0$, $|z_0| = 0 < 1$) hold, yet
$|\widetilde{D}_{k_0}(\emptyset; (0))| = 2$ for every $k_0 \in \mathbb{N}$, so no constants
$\varepsilon, p, q, C$ with $p > 1$ and $\varepsilon, C > 0$ satisfy the claimed decay bound. -/
theorem counterexample_lemma_3_3 :
    ¬ ∃ (ε p q C : ℝ), 1 < p ∧ 0 < ε ∧ 0 < C ∧
      ∀ k₀ : ℕ, ‖tildeD 1 1 (Fin.elim0 : Fin 0 → ℕ) (fun _ => (0 : ℂ)) k₀‖ <
        C * (Real.log ((1 : ℕ) * k₀ + (1 : ℕ) + (1 : ℕ) : ℝ)) ^ q / ((k₀ : ℝ) ^ p + ε) := by
  rintro ⟨ε, p, q, C, hp, hε, hC, hbound⟩
  have hr : 0 < p / 2 := by linarith
  have hlim_arg : Tendsto (fun k : ℕ => ((k : ℝ) + 2)) atTop atTop :=
    tendsto_atTop_mono (fun k => by linarith) tendsto_natCast_atTop_atTop
  have hlog_o :
      Tendsto (fun k : ℕ => (Real.log ((k : ℝ) + 2)) ^ q / ((k : ℝ) + 2) ^ (p / 2))
        atTop (𝓝 0) :=
    ((isLittleO_log_rpow_rpow_atTop q hr).tendsto_div_nhds_zero).comp hlim_arg
  have hpow_o : Tendsto (fun k : ℕ => ((k : ℝ) + 2) ^ (p / 2) / ((k : ℝ) ^ p + ε)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun k : ℕ => (2 : ℝ) ^ (p / 2) * ((k : ℝ) ^ (-(p / 2)))) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ (p / 2))).mul h1
    refine squeeze_zero_norm' ?_ hbase
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hden_pos : 0 < (k : ℝ) ^ p + ε := by positivity
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) hden_pos.le)]
    have hle : (k : ℝ) + 2 ≤ 2 * (k : ℝ) := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    calc
      ((k : ℝ) + 2) ^ (p / 2) / ((k : ℝ) ^ p + ε)
          ≤ (2 * (k : ℝ)) ^ (p / 2) / (k : ℝ) ^ p :=
            div_le_div₀ (by positivity) (Real.rpow_le_rpow (by positivity) hle hr.le)
              (Real.rpow_pos_of_pos hk_pos p) (by linarith)
      _ = (2 : ℝ) ^ (p / 2) * ((k : ℝ) ^ (p / 2) / (k : ℝ) ^ p) := by
            rw [Real.mul_rpow (by positivity) hk_pos.le]; ring
      _ = (2 : ℝ) ^ (p / 2) * (k : ℝ) ^ (-(p / 2)) := by
            rw [← Real.rpow_sub hk_pos]; congr 2; ring
  have hprod :
      Tendsto (fun k : ℕ => C * (Real.log ((k : ℝ) + 2)) ^ q / ((k : ℝ) ^ p + ε))
        atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := C)).mul (hlog_o.mul hpow_o)
    simp only [mul_zero] at h
    refine h.congr fun k => ?_
    have hne : ((k : ℝ) + 2) ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hne]
  rw [Metric.tendsto_atTop] at hprod
  obtain ⟨K, hK⟩ := hprod 1 one_pos
  have h1 := hK K le_rfl
  rw [Real.dist_eq, sub_zero] at h1
  have h2 := hbound K
  rw [tildeD_one_one_d_zero, norm_mul, Complex.norm_ofNat, norm_pow, norm_neg, norm_one,
    one_pow, mul_one] at h2
  have hcast : ((1 : ℕ) * (K : ℝ) + (1 : ℕ) + (1 : ℕ)) = (K : ℝ) + 2 := by push_cast; ring
  rw [hcast] at h2
  have habs : |C * (Real.log ((K : ℝ) + 2)) ^ q / ((K : ℝ) ^ p + ε)| < 1 := h1
  linarith [le_abs_self (C * (Real.log ((K : ℝ) + 2)) ^ q / ((K : ℝ) ^ p + ε))]

private theorem sum_two_mul_neg_one_pow_even (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), (2 : ℝ) * (-1 : ℝ) ^ k = 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
    rw [h1, h2]; ring

private theorem sum_two_mul_neg_one_pow_odd (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 2), (2 : ℝ) * (-1 : ℝ) ^ k = 0 := by
  rw [Finset.sum_range_succ, sum_two_mul_neg_one_pow_even]
  have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [h1]; ring

private theorem beta_one_one : ProbabilityTheory.beta ((1 : ℝ) / 1) ((1 : ℝ) / 1) = 1 := by
  rw [div_one, ProbabilityTheory.beta, Real.Gamma_one,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
  norm_num

/-- Counterexample to Theorem 3.4 (`main.tex:568-576`) at $N = 1, a = 1, d = 0, z_0 = 0$:
the right-hand partial sums alternate between $2$ and $0$, so the series diverges. -/
theorem counterexample_theorem_3_4 :
    ¬ ∃ L : ℂ, Tendsto (fun K : ℕ =>
      (((1 : ℝ) / ProbabilityTheory.beta ((1 : ℝ) / 1) ((1 : ℝ) / 1) : ℝ) : ℂ) *
        ∑ k₀ ∈ Finset.range (K + 1), tildeD 1 1 (Fin.elim0 : Fin 0 → ℕ) (fun _ => 0) k₀)
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hre : Tendsto (fun K : ℕ =>
      ∑ k₀ ∈ Finset.range (K + 1), (2 : ℝ) * (-1 : ℝ) ^ k₀) atTop (𝓝 L.re) := by
    have h := (Complex.continuous_re.tendsto L).comp hL
    refine h.congr fun K => ?_
    dsimp only [Function.comp_apply]
    simp_rw [tildeD_one_one_d_zero, beta_one_one]
    simp only [div_one, Complex.ofReal_one, one_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (2 : ℂ) * (-1 : ℂ) ^ k = (((2 : ℝ) * (-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  have h2m : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by change m ≤ 2 * m; omega) tendsto_id
  have h2m1 : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => by change m ≤ 2 * m + 1; omega) tendsto_id
  have heven : Tendsto (fun m : ℕ => (2 : ℝ)) atTop (𝓝 L.re) :=
    (hre.comp h2m).congr fun m => sum_two_mul_neg_one_pow_even m
  have hodd : Tendsto (fun m : ℕ => (0 : ℝ)) atTop (𝓝 L.re) :=
    (hre.comp h2m1).congr fun m => sum_two_mul_neg_one_pow_odd m
  have h2 : L.re = 2 := tendsto_nhds_unique heven tendsto_const_nhds
  have h0 : L.re = 0 := tendsto_nhds_unique hodd tendsto_const_nhds
  linarith

/-- Counterexample to Theorem 3.5 (`main.tex:580-588`), Theorem 4.2 (`main.tex:653-671`), and
Corollary 4.4 (`main.tex:690-695`) at $N = 1, a = 1, d = 0, b_0 = 0$:
the right-hand partial sums oscillate between $2$ and $0$, so the series diverges while
$t_{1,1}^\star(\emptyset) = 1$. -/
theorem counterexample_theorem_3_5 :
    tStarLevelN 1 1 (twoBlockList (Fin.elim0 : Fin 0 → ℕ) (fun _ => 0)) = 1 ∧
      ¬ ∃ L : ℝ, Tendsto (fun K : ℕ =>
        ((1 : ℝ) / ProbabilityTheory.beta ((1 : ℝ) / 1) ((1 : ℝ) / 1)) *
          ∑ k₀ ∈ Finset.range (K + 1),
            tildeDCoef 1 1 (Fin.elim0 : Fin 0 → ℕ) (fun _ => 0) k₀)
        atTop (𝓝 L) := by
  refine ⟨by simp, ?_⟩
  rintro ⟨L, hL⟩
  have hsimp : Tendsto (fun K : ℕ =>
      ∑ k₀ ∈ Finset.range (K + 1), (2 : ℝ) * (-1 : ℝ) ^ k₀) atTop (𝓝 L) := by
    refine hL.congr fun K => ?_
    simp_rw [tildeDCoef_one_one_d_zero, beta_one_one]
    simp
  have h2m : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by change m ≤ 2 * m; omega) tendsto_id
  have h2m1 : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => by change m ≤ 2 * m + 1; omega) tendsto_id
  have heven : Tendsto (fun m : ℕ => (2 : ℝ)) atTop (𝓝 L) :=
    (hsimp.comp h2m).congr fun m => sum_two_mul_neg_one_pow_even m
  have hodd : Tendsto (fun m : ℕ => (0 : ℝ)) atTop (𝓝 L) :=
    (hsimp.comp h2m1).congr fun m => sum_two_mul_neg_one_pow_odd m
  have h2 : L = 2 := tendsto_nhds_unique heven tendsto_const_nhds
  have h0 : L = 0 := tendsto_nhds_unique hodd tendsto_const_nhds
  linarith

private theorem poch_one_eq_factorial (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 : ℝ) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast; ring

private theorem altTValFinite_two_one_neg_two (K : ℕ) :
    altTValFinite 2 1 K [MultipleZeta.SignedIndex.ofNeg (by omega : 1 ≤ 2)] =
      ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) ^ 2) := by
  rw [altTValFinite_singleton]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (2 * (1 : ℕ) : ℝ) / (2 : ℕ) = 1 := by norm_num
  rw [h1, poch_one_eq_factorial, div_self (by positivity : (k.factorial : ℝ) ≠ 0), mul_one]
  simp

private theorem sum_alt_odd_sq_ge (K : ℕ) (hK : 1 ≤ K) :
    (8 : ℝ) / 9 ≤ ∑ k ∈ Finset.range (K + 1), (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) ^ 2) := by
  have hstep : ∀ m : ℕ, (8 : ℝ) / 9 ≤
      ∑ k ∈ Finset.range (2 * m + 2), (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) ^ 2) := by
    intro m
    induction m with
    | zero =>
      rw [show 2 * 0 + 2 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    | succ m ih =>
      rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hev : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
      have hodd : (-1 : ℝ) ^ (2 * m + 2 + 1) = -1 := by
        rw [pow_succ, hev]; norm_num
      rw [hev, hodd]
      have hdiff : 0 ≤ 1 / (2 * ((2 * m + 2 : ℕ) : ℝ) + 1) ^ 2 +
          (-1) / (2 * ((2 * m + 2 + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        have hpos1 : (0 : ℝ) < (2 * ((2 * m + 2 : ℕ) : ℝ) + 1) ^ 2 := by positivity
        have hle : (2 * ((2 * m + 2 : ℕ) : ℝ) + 1) ^ 2 ≤
            (2 * ((2 * m + 2 + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          have hcast : ((2 * m + 2 + 1 : ℕ) : ℝ) = ((2 * m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          nlinarith [Nat.cast_nonneg (α := ℝ) (2 * m + 2)]
        have hdiv : 1 / (2 * ((2 * m + 2 + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
            1 / (2 * ((2 * m + 2 : ℕ) : ℝ) + 1) ^ 2 := one_div_le_one_div_of_le hpos1 hle
        rw [neg_div]
        linarith
      linarith
  rcases Nat.even_or_odd K with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm1 : 1 ≤ m := by omega
    rw [show K + 1 = (2 * (m - 1) + 2) + 1 by omega, Finset.sum_range_succ]
    have hev : (-1 : ℝ) ^ (2 * (m - 1) + 2) = 1 := by
      rw [show 2 * (m - 1) + 2 = 2 * m by omega, pow_mul]; norm_num
    rw [hev]
    have hpos : (0 : ℝ) ≤ 1 / (2 * ((2 * (m - 1) + 2 : ℕ) : ℝ) + 1) ^ 2 := by positivity
    linarith [hstep (m - 1)]
  · rw [show K + 1 = 2 * m + 2 by omega]
    exact hstep m

/-- Counterexample to Corollary 4.7 (`main.tex:712-719`) at $d = 0$: for $N = 2, a = 1, b_0 = 0$,
all standing and local hypotheses ($1 \le a \le N$, $d, b_0 \in \mathbb{N}_0$, and vacuously
$c_i \ge 3$) hold, while the literal single-entry endpoint formula with $\overline{2b_0 + 2}
= \overline{2}$ evaluates to $\frac{4}{\pi} \widetilde{t}_{2,1}(\overline{2}) = \frac{4G}{\pi}
\ge \frac{32}{9\pi} > 1 = t_{2,1}^\star(\emptyset)$. -/
theorem counterexample_corollary_4_7 :
    tStarLevelN 2 1 (twoBlockList (Fin.elim0 : Fin 0 → ℕ) (fun _ => 0)) ≠
      ((2 : ℝ) ^ ((∑ i : Fin 0, (Fin.elim0 : Fin 0 → ℕ) i) + 1 - 2 * 0) * (2 : ℝ) /
        ProbabilityTheory.beta ((1 : ℝ) / 2) ((1 : ℝ) / 2)) *
      interpAltTVal 2 1 (1 / 2) [MultipleZeta.SignedIndex.ofNeg (by omega : 1 ≤ 2 * 0 + 2)] := by
  have hlhs : tStarLevelN 2 1 (twoBlockList (Fin.elim0 : Fin 0 → ℕ) (fun _ => 0)) = 1 := by simp
  have hbeta : ProbabilityTheory.beta ((1 : ℝ) / 2) ((1 : ℝ) / 2) = Real.pi := by
    rw [ProbabilityTheory.beta, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.Gamma_one,
      div_one, Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]
  have hsumm : Summable (fun k : ℕ => (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) ^ 2)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) ?_ fun k => ?_
    · have h : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
      have hshift : Summable (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)) :=
        (summable_nat_add_iff 1).mpr h
      simpa [Nat.cast_add, Nat.cast_one] using hshift
    · rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (2 * k + 1 : ℝ) ^ 2)]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have htend : Tendsto (fun K : ℕ =>
      altTValFinite 2 1 K [MultipleZeta.SignedIndex.ofNeg (by omega : 1 ≤ 2)])
      atTop (𝓝 (∑' k : ℕ, (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) ^ 2))) := by
    have h := (hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    exact h.congr fun K => (altTValFinite_two_one_neg_two K).symm
  have hval : altTVal 2 1 [MultipleZeta.SignedIndex.ofNeg (by omega : 1 ≤ 2)] =
      ∑' k : ℕ, (-1 : ℝ) ^ k / ((2 * k + 1 : ℝ) ^ 2) :=
    htend.limUnder_eq
  have hge : (8 : ℝ) / 9 ≤ altTVal 2 1 [MultipleZeta.SignedIndex.ofNeg (by omega : 1 ≤ 2)] := by
    rw [hval]
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    rw [altTValFinite_two_one_neg_two]
    exact sum_alt_odd_sq_ge K hK
  have hgt :
      1 < (4 / Real.pi) * altTVal 2 1 [MultipleZeta.SignedIndex.ofNeg (by omega : 1 ≤ 2)] := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have h1 : (32 : ℝ) / (9 * Real.pi) ≤
        (4 / Real.pi) * altTVal 2 1 [MultipleZeta.SignedIndex.ofNeg (by omega : 1 ≤ 2)] :=
      calc
        (32 : ℝ) / (9 * Real.pi) = (4 / Real.pi) * ((8 : ℝ) / 9) := by ring
        _ ≤ (4 / Real.pi) *
              altTVal 2 1 [MultipleZeta.SignedIndex.ofNeg (by omega : 1 ≤ 2)] :=
          mul_le_mul_of_nonneg_left hge (by positivity)
    have h2 : (1 : ℝ) < 32 / (9 * Real.pi) := by
      rw [one_lt_div (by positivity)]
      linarith
    linarith
  rw [hlhs, hbeta, interpAltTVal_singleton]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add, Nat.sub_zero, pow_one]
  have h4 : (2 : ℝ) * 2 / Real.pi = 4 / Real.pi := by norm_num
  rw [h4]
  exact hgt.ne

end Papers.arxiv_2305_14031
