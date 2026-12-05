module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingyu Wang, "Probabilistic Counting in
   Generalized Turnstile Models", arXiv:2310.14977, https://arxiv.org/abs/2310.14977. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2310_14977.Density
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Appendix A Asymptotic Analysis: Cumulant Expansion and $\psi_{\mathbb{E}}, \psi_{\mathbb{V}}$

This module formalizes the moment bounds, Lemma 5 (`lem:taylor_expansion`), and Theorem 6
(`thm:psi_asym`) from Appendix A (`main.tex:751-837`) of Dingyu Wang, *Probabilistic Counting in
Generalized Turnstile Models* (`arXiv:2310.14977`):

* `moment_bound_of_nuMeasure` (`eq:moment_bound`, `main.tex:772`): $\mathbb{E}|X_r|^k <
  4 \cdot 3.2^k \cdot k^k$ for $k \ge 1$ and $r \in [1/2, 1]$.
* `lem_taylor_expansion` (`lem:taylor_expansion`, `main.tex:751-796`): cumulant expansion
  $\log \mathbb{E}[e^{t X_r}] = t \mathbb{E}[X_r] + \frac{t^2}{2} \mathbb{V}[X_r] + O(t^3)$ as
  $t \to 0$.
* `psiExpectation`, `psiVariance`, `thm_psi_asym` (`thm:psi_asym`, `main.tex:798-837`), and
  `log_two_sq_mul_psiVariance_lt` (`eq:rough_bound`, `main.tex:587, 804`): asymptotic expansions
  of $\phi(1/m, r)^{-m}$ and $\phi(2/m, r)^m / \phi(1/m, r)^{2m}$ as $m \to \infty$, plus the
  uniform bound $(\log 2)^2 \mathbb{V}[X_r] < 79$.
-/

public section

namespace Papers.arxiv_2310_14977

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal

section Asymptotics

private lemma two_rpow_neg_div_six_mul_pow_le {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ (-s / 6) * s ^ k ≤ Real.exp (-(k : ℝ)) * (6 * (k : ℝ) / Real.log 2) ^ k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set c : ℝ := Real.log 2 / 6
  have hc : 0 < c := by positivity
  have h1 : c * s / (k : ℝ) ≤ Real.exp (c * s / (k : ℝ) - 1) := by
    have := Real.add_one_le_exp (c * s / (k : ℝ) - 1)
    linarith
  have hpow : (c * s / (k : ℝ)) ^ k ≤ Real.exp (c * s / (k : ℝ) - 1) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  rw [← Real.exp_nat_mul] at hpow
  have hexp_eq : (k : ℝ) * (c * s / (k : ℝ) - 1) = c * s - (k : ℝ) := by
    field_simp [hk_pos.ne']
  rw [hexp_eq, Real.exp_sub] at hpow
  have h2pow : Real.exp (c * s) = (2 : ℝ) ^ (s / 6) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [c]
    ring_nf
  rw [h2pow] at hpow
  have h2pos : 0 < (2 : ℝ) ^ (s / 6) := Real.rpow_pos_of_pos (by norm_num) _
  have hek : 0 < Real.exp (k : ℝ) := Real.exp_pos _
  have hmain : (2 : ℝ) ^ (-s / 6) * (c * s / (k : ℝ)) ^ k ≤ Real.exp (-(k : ℝ)) := by
    rw [show -s / 6 = -(s / 6) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.exp_neg]
    calc
      ((2 : ℝ) ^ (s / 6))⁻¹ * (c * s / (k : ℝ)) ^ k
          ≤ ((2 : ℝ) ^ (s / 6))⁻¹ * ((2 : ℝ) ^ (s / 6) / Real.exp (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr h2pos.le)
      _ = (Real.exp (k : ℝ))⁻¹ := by field_simp [h2pos.ne', hek.ne']
  have hrew : s ^ k = (c * s / (k : ℝ)) ^ k * ((k : ℝ) / c) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp [hc.ne', hk_pos.ne']
  have hkc : (k : ℝ) / c = 6 * (k : ℝ) / Real.log 2 := by
    dsimp [c]; field_simp [hlog2.ne']
  calc
    (2 : ℝ) ^ (-s / 6) * s ^ k
        = ((2 : ℝ) ^ (-s / 6) * (c * s / (k : ℝ)) ^ k) * ((k : ℝ) / c) ^ k := by
      rw [hrew]; ring
    _ ≤ Real.exp (-(k : ℝ)) * ((k : ℝ) / c) ^ k :=
      mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = Real.exp (-(k : ℝ)) * (6 * (k : ℝ) / Real.log 2) ^ k := by rw [hkc]

private lemma six_div_exp_one_log_two_lt : 6 / (Real.exp 1 * Real.log 2) < 3.2 := by
  have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have hl : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- Moment bound (`eq:moment_bound`, `main.tex:765-773`):
for $r \in [1/2, 1]$, any random variable $X$ with law `nuMeasure r`, and any $k \ge 1$,
$\mathbb{E}|X|^k < 4 \cdot 3.2^k \cdot k^k$. -/
theorem moment_bound_of_nuMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    (hmap : P.map X = nuMeasure r) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ |X ω| ^ k) P ∧
    ∫ ω, |X ω| ^ k ∂P < 4 * (3.2 : ℝ) ^ k * (k : ℝ) ^ k := by
  have hsub := lem_sub_exponential hX hr0 hr1 hmap
  set C : ℝ := Real.exp (-(k : ℝ)) * (6 * (k : ℝ) / Real.log 2) ^ k
  have hC_pos : 0 < C := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [C]; positivity
  have hdom : ∀ ω, |X ω| ^ k ≤ C * (2 : ℝ) ^ (|X ω| / 6) := by
    intro ω
    have hle := two_rpow_neg_div_six_mul_pow_le (abs_nonneg (X ω)) hk
    have hpos : 0 < (2 : ℝ) ^ (|X ω| / 6) := Real.rpow_pos_of_pos (by norm_num) _
    have hmul : (2 : ℝ) ^ (|X ω| / 6) * ((2 : ℝ) ^ (-|X ω| / 6) * |X ω| ^ k) = |X ω| ^ k := by
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have : |X ω| / 6 + -|X ω| / 6 = 0 := by ring
      rw [this, Real.rpow_zero, one_mul]
    calc
      |X ω| ^ k = (2 : ℝ) ^ (|X ω| / 6) * ((2 : ℝ) ^ (-|X ω| / 6) * |X ω| ^ k) := hmul.symm
      _ ≤ (2 : ℝ) ^ (|X ω| / 6) * C := mul_le_mul_of_nonneg_left hle hpos.le
      _ = C * (2 : ℝ) ^ (|X ω| / 6) := mul_comm _ _
  have hint : Integrable (fun ω ↦ |X ω| ^ k) P := by
    have hmeas_abs : AEMeasurable (fun ω ↦ |X ω| ^ k) P :=
      (continuous_abs.measurable.pow_const k).comp_aemeasurable hX
    apply (hsub.1.const_mul C).mono' hmeas_abs.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact hdom ω
  refine ⟨hint, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_lt : C < (3.2 : ℝ) ^ k * (k : ℝ) ^ k := by
    have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    have heq : C = (6 / (Real.exp 1 * Real.log 2)) ^ k * (k : ℝ) ^ k := by
      dsimp [C]
      rw [Real.exp_neg, hexpk, ← inv_pow, ← mul_pow, ← mul_pow]
      congr 1
      field_simp [hlog2.ne', (Real.exp_pos 1).ne']
    rw [heq]
    have hbase := six_div_exp_one_log_two_lt
    have hpow_lt : (6 / (Real.exp 1 * Real.log 2)) ^ k < (3.2 : ℝ) ^ k :=
      pow_lt_pow_left₀ hbase (by positivity) (by omega)
    exact mul_lt_mul_of_pos_right hpow_lt (pow_pos hk_pos k)
  calc
    ∫ ω, |X ω| ^ k ∂P ≤ ∫ ω, C * (2 : ℝ) ^ (|X ω| / 6) ∂P :=
      integral_mono hint (hsub.1.const_mul C) hdom
    _ = C * ∫ ω, (2 : ℝ) ^ (|X ω| / 6) ∂P := integral_const_mul _ _
    _ < C * 4 := mul_lt_mul_of_pos_left hsub.2 hC_pos
    _ < ((3.2 : ℝ) ^ k * (k : ℝ) ^ k) * 4 := mul_lt_mul_of_pos_right hC_lt (by norm_num)
    _ = 4 * (3.2 : ℝ) ^ k * (k : ℝ) ^ k := by ring

lemma integrable_pow_of_nuMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    (hmap : P.map X = nuMeasure r) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ X ω ^ k) P := by
  have h := (moment_bound_of_nuMeasure hX hr0 hr1 hmap hk).1
  apply h.mono' (hX.pow_const k).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow]

lemma memLp_two_of_nuMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    (hmap : P.map X = nuMeasure r) :
    MemLp X 2 P := by
  rw [memLp_two_iff_integrable_sq hX.aestronglyMeasurable]
  exact integrable_pow_of_nuMeasure hX hr0 hr1 hmap (by decide : 1 ≤ 2)

private lemma pow_div_factorial_le_exp (k : ℕ) :
    ((k : ℝ) ^ k) / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (k : ℝ)) (Nat.cast_nonneg k) (k + 1)
  have hsingle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  exact hsingle.trans hsum

private lemma abs_log_one_add_sub_quadratic_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  have hlt : |-u| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  simp only [Nat.reduceAdd, pow_one, Nat.cast_zero, zero_add, div_one, Nat.cast_one,
    one_add_one_eq_two, sub_neg_eq_add, abs_neg] at h
  have hlhs : (-u + (-u) ^ 2 / 2 + Real.log (1 + u)) = Real.log (1 + u) - (u - u ^ 2 / 2) := by
    ring
  rw [hlhs] at h
  have hden : 1 / 2 ≤ 1 - |u| := by linarith
  calc
    |Real.log (1 + u) - (u - u ^ 2 / 2)|
        ≤ |u| ^ 3 / (1 - |u|) := h
    _ ≤ |u| ^ 3 / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 2 * |u| ^ 3 := by ring

private lemma abs_exp_sub_one_sub_le {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp u - (1 + u)| ≤ 2 * u ^ 2 := by
  have h := Real.exp_bound hu (n := 2) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
  rw [sq_abs] at h
  have hc : ((Nat.succ 2 : ℕ) : ℝ) / ((2 : ℝ) * 2) ≤ 2 := by norm_num
  calc
    |Real.exp u - (1 + u)| ≤ u ^ 2 * (((Nat.succ 2 : ℕ) : ℝ) / ((2 : ℝ) * 2)) := h
    _ ≤ u ^ 2 * 2 := mul_le_mul_of_nonneg_left hc (sq_nonneg u)
    _ = 2 * u ^ 2 := mul_comm _ _

/-- **Lemma 5** (`lem:taylor_expansion`, `main.tex:751-796`):
Let $X_r$ be a random variable with density $\nu(z, r)$ and $r \in [1/2, 1]$. Then
$$\log \mathbb{E}[e^{t X_r}] = t \mathbb{E}[X_r] + \frac{t^2}{2} \mathbb{V}[X_r] + O(t^3)
\quad (t \to 0).$$ -/
theorem lem_taylor_expansion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {r : ℝ}
    (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1) (hmap : P.map X = nuMeasure r) :
    (fun t : ℝ ↦ Real.log (∫ ω, Real.exp (t * X ω) ∂P) -
      (t * ∫ ω, X ω ∂P + (t ^ 2 / 2) * variance X P)) =O[𝓝 0] (fun t : ℝ ↦ t ^ 3) := by
  set α : ℝ := 3.2 * Real.exp 1
  have hα_pos : 0 < α := by dsimp [α]; positivity
  set μ₁ : ℝ := ∫ ω, X ω ∂P
  set μ₂ : ℝ := ∫ ω, X ω ^ 2 ∂P
  have hvar : variance X P = μ₂ - μ₁ ^ 2 :=
    variance_eq_sub (memLp_two_of_nuMeasure hX hr0 hr1 hmap)
  -- Step 1: Bound the MGF remainder for |t| ≤ 1 / (2 * α).
  have hmgf_bound : ∀ t : ℝ, |t| ≤ 1 / (2 * α) →
      |∫ ω, Real.exp (t * X ω) ∂P - (1 + t * μ₁ + (t ^ 2 / 2) * μ₂)| ≤
        8 * α ^ 3 * |t| ^ 3 := by
    intro t ht
    have hq_le : α * |t| ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left ht hα_pos.le
      have heq : α * (1 / (2 * α)) = 1 / 2 := by field_simp [hα_pos.ne']
      linarith
    have hterm_bound : ∀ k : ℕ, 1 ≤ k →
        ∫ ω, ‖t ^ k / (k.factorial : ℝ) * X ω ^ k‖ ∂P ≤ 4 * (α * |t|) ^ k := by
      intro k hk
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hrew : (fun ω ↦ ‖t ^ k / (k.factorial : ℝ) * X ω ^ k‖) =
          fun ω ↦ (|t| ^ k / (k.factorial : ℝ)) * |X ω| ^ k := by
        ext ω
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow, abs_of_pos hfac_pos]
      rw [hrew, integral_const_mul]
      have hmom := (moment_bound_of_nuMeasure hX hr0 hr1 hmap hk).2
      have hfac := pow_div_factorial_le_exp k
      calc
        |t| ^ k / (k.factorial : ℝ) * ∫ ω, |X ω| ^ k ∂P
            ≤ |t| ^ k / (k.factorial : ℝ) * (4 * (3.2 : ℝ) ^ k * (k : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hmom.le (by positivity)
        _ = 4 * (3.2 : ℝ) ^ k * |t| ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by ring
        _ ≤ 4 * (3.2 : ℝ) ^ k * |t| ^ k * Real.exp (k : ℝ) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = 4 * (α * |t|) ^ k := by
          dsimp [α]
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
          ring
    have hsummable_norm :
        Summable (fun k : ℕ ↦ ∫ ω, ‖t ^ k / (k.factorial : ℝ) * X ω ^ k‖ ∂P) := by
      have hgeom : Summable (fun k : ℕ ↦ 4 * (α * |t|) ^ k) :=
        (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left 4
      rw [← summable_nat_add_iff 1]
      apply Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ hterm_bound (k + 1) (by omega))
      exact (summable_nat_add_iff 1).mpr hgeom
    have hint_k : ∀ k : ℕ, Integrable (fun ω ↦ t ^ k / (k.factorial : ℝ) * X ω ^ k) P := by
      intro k
      cases k with
      | zero => simp
      | succ k =>
        exact (integrable_pow_of_nuMeasure hX hr0 hr1 hmap (by omega)).const_mul _
    have hseries : ∫ ω, Real.exp (t * X ω) ∂P =
        ∑' k : ℕ, ∫ ω, t ^ k / (k.factorial : ℝ) * X ω ^ k ∂P := by
      rw [integral_tsum_of_summable_integral_norm hint_k hsummable_norm]
      congr 1
      ext ω
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      apply tsum_congr
      intro k
      rw [mul_pow, div_mul_eq_mul_div, mul_div_right_comm]
    have hsum_int : Summable (fun k : ℕ ↦ ∫ ω, t ^ k / (k.factorial : ℝ) * X ω ^ k ∂P) :=
      hsummable_norm.of_norm_bounded (fun k ↦ norm_integral_le_integral_norm _)
    have hsplit := hsum_int.sum_add_tsum_nat_add 3
    have hfirst3 :
        ∑ k ∈ Finset.range 3, ∫ ω, t ^ k / (k.factorial : ℝ) * X ω ^ k ∂P =
          1 + t * μ₁ + (t ^ 2 / 2) * μ₂ := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        integral_const, probReal_univ, smul_eq_mul, pow_one, Nat.factorial_one, integral_const_mul,
        Nat.factorial_two, Nat.cast_ofNat, μ₁, μ₂]
    rw [hseries, ← hsplit, hfirst3, add_sub_cancel_left]
    have hgeom3 : HasSum (fun k : ℕ ↦ 4 * (α * |t|) ^ (k + 3))
        (4 * (α * |t|) ^ 3 / (1 - α * |t|)) := by
      have h0 := hasSum_geometric_of_lt_one (r := α * |t|) (by positivity) (by linarith)
      have h1 := (h0.mul_left ((α * |t|) ^ 3)).mul_left 4
      convert h1 using 1
      · ext k; rw [pow_add]; ring
      · ring
    have hsum_tail_norm :
        Summable (fun k : ℕ ↦ ∫ ω, ‖t ^ (k + 3) / ((k + 3).factorial : ℝ) * X ω ^ (k + 3)‖ ∂P) :=
      (summable_nat_add_iff 3).mpr hsummable_norm
    calc
      |∑' k : ℕ, ∫ ω, t ^ (k + 3) / ((k + 3).factorial : ℝ) * X ω ^ (k + 3) ∂P|
          = ‖∑' k : ℕ, ∫ ω, t ^ (k + 3) / ((k + 3).factorial : ℝ) * X ω ^ (k + 3) ∂P‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖∫ ω, t ^ (k + 3) / ((k + 3).factorial : ℝ) * X ω ^ (k + 3) ∂P‖ :=
        norm_tsum_le_tsum_norm ((summable_nat_add_iff 3).mpr hsum_int).norm
      _ ≤ ∑' k : ℕ, ∫ ω, ‖t ^ (k + 3) / ((k + 3).factorial : ℝ) * X ω ^ (k + 3)‖ ∂P :=
        (((summable_nat_add_iff 3).mpr hsum_int).norm).tsum_le_tsum
          (fun k ↦ norm_integral_le_integral_norm _) hsum_tail_norm
      _ ≤ ∑' k : ℕ, 4 * (α * |t|) ^ (k + 3) :=
        hsum_tail_norm.tsum_le_tsum (fun k ↦ hterm_bound (k + 3) (by omega)) hgeom3.summable
      _ = 4 * (α * |t|) ^ 3 / (1 - α * |t|) := hgeom3.tsum_eq
      _ ≤ 4 * (α * |t|) ^ 3 / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = 8 * α ^ 3 * |t| ^ 3 := by rw [mul_pow]; ring
  -- Step 2: Apply log(1 + u) = u - u^2 / 2 + O(u^3).
  set M : ℝ := |μ₁| + μ₂ / 2 + 8 * α ^ 3
  have hμ₂_nn : 0 ≤ μ₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hM_pos : 0 < M := by dsimp [M]; positivity
  set δ : ℝ := min (1 / (2 * α)) (min 1 (1 / (2 * M)))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  set K_diff : ℝ := (μ₂ / 2 + 8 * α ^ 3) * (2 * |μ₁| + μ₂ / 2 + 8 * α ^ 3) / 2
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * M ^ 3 + 8 * α ^ 3 + K_diff, ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  have ht_α : |t| ≤ 1 / (2 * α) := ht.le.trans (min_le_left _ _)
  have ht_1 : |t| ≤ 1 := ht.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_M : |t| ≤ 1 / (2 * M) := ht.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  set E : ℝ := ∫ ω, Real.exp (t * X ω) ∂P
  set u : ℝ := E - 1
  set R : ℝ := E - (1 + t * μ₁ + (t ^ 2 / 2) * μ₂)
  have hR : |R| ≤ 8 * α ^ 3 * |t| ^ 3 := hmgf_bound t ht_α
  have hu_eq : u = t * μ₁ + (t ^ 2 / 2) * μ₂ + R := by dsimp [u, R]; ring
  have hu_le : |u| ≤ M * |t| := by
    have ht2 : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
    have ht3 : |t| ^ 3 ≤ |t| := by nlinarith [abs_nonneg t]
    have hR1 : |R| ≤ 8 * α ^ 3 * |t| :=
      hR.trans (mul_le_mul_of_nonneg_left ht3 (by positivity))
    have hmid : (|t| ^ 2 / 2) * μ₂ ≤ (|t| / 2) * μ₂ := by
      have : |t| ^ 2 / 2 ≤ |t| / 2 := by linarith
      exact mul_le_mul_of_nonneg_right this hμ₂_nn
    calc
      |u| = |t * μ₁ + (t ^ 2 / 2) * μ₂ + R| := by rw [hu_eq]
      _ ≤ |t * μ₁ + (t ^ 2 / 2) * μ₂| + |R| := abs_add_le _ _
      _ ≤ |t * μ₁| + |(t ^ 2 / 2) * μ₂| + |R| := by
        linarith [abs_add_le (t * μ₁) ((t ^ 2 / 2) * μ₂)]
      _ = |t| * |μ₁| + (|t| ^ 2 / 2) * μ₂ + |R| := by
        rw [abs_mul, abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hμ₂_nn]
      _ ≤ |t| * |μ₁| + (|t| / 2) * μ₂ + 8 * α ^ 3 * |t| := by linarith
      _ = M * |t| := by dsimp [M]; ring
  have hu_half : |u| ≤ 1 / 2 := by
    calc
      |u| ≤ M * |t| := hu_le
      _ ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left ht_M hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hlog := abs_log_one_add_sub_quadratic_le hu_half
  have hE_eq : 1 + u = E := by dsimp [u]; ring
  rw [hE_eq] at hlog
  have halg :
      Real.log E - (t * μ₁ + (t ^ 2 / 2) * (μ₂ - μ₁ ^ 2)) =
        (Real.log E - (u - u ^ 2 / 2)) + R - ((u ^ 2 - (t * μ₁) ^ 2) / 2) := by
    rw [hu_eq]; ring
  have hdiff_sq : |(u ^ 2 - (t * μ₁) ^ 2) / 2| ≤ K_diff * |t| ^ 3 := by
    have hfac : (u ^ 2 - (t * μ₁) ^ 2) / 2 = (u - t * μ₁) * (u + t * μ₁) / 2 := by ring
    have h1 : |u - t * μ₁| ≤ (μ₂ / 2 + 8 * α ^ 3) * |t| ^ 2 := by
      have hrew : u - t * μ₁ = (t ^ 2 / 2) * μ₂ + R := by rw [hu_eq]; ring
      rw [hrew]
      have ht32 : |t| ^ 3 ≤ |t| ^ 2 := by nlinarith [abs_nonneg t, sq_nonneg |t|]
      have hR2 : |R| ≤ 8 * α ^ 3 * |t| ^ 2 :=
        hR.trans (mul_le_mul_of_nonneg_left ht32 (by positivity))
      calc
        |(t ^ 2 / 2) * μ₂ + R| ≤ |(t ^ 2 / 2) * μ₂| + |R| := abs_add_le _ _
        _ = (|t| ^ 2 / 2) * μ₂ + |R| := by
          rw [abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg hμ₂_nn]
        _ ≤ (|t| ^ 2 / 2) * μ₂ + 8 * α ^ 3 * |t| ^ 2 := by linarith
        _ = (μ₂ / 2 + 8 * α ^ 3) * |t| ^ 2 := by ring
    have h2 : |u + t * μ₁| ≤ (2 * |μ₁| + μ₂ / 2 + 8 * α ^ 3) * |t| := by
      calc
        |u + t * μ₁| ≤ |u| + |t * μ₁| := abs_add_le _ _
        _ ≤ M * |t| + |t| * |μ₁| := by rw [abs_mul]; linarith
        _ = (2 * |μ₁| + μ₂ / 2 + 8 * α ^ 3) * |t| := by dsimp [M]; ring
    rw [hfac, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hprod := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    calc
      |u - t * μ₁| * |u + t * μ₁| / 2
          ≤ ((μ₂ / 2 + 8 * α ^ 3) * |t| ^ 2) * ((2 * |μ₁| + μ₂ / 2 + 8 * α ^ 3) * |t|) / 2 :=
        div_le_div_of_nonneg_right hprod (by norm_num)
      _ = K_diff * |t| ^ 3 := by dsimp [K_diff]; ring
  have hu3 : 2 * |u| ^ 3 ≤ 2 * M ^ 3 * |t| ^ 3 := by
    have : |u| ^ 3 ≤ (M * |t|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hu_le 3
    rw [mul_pow] at this
    linarith
  have hstep1 :
      |(Real.log E - (u - u ^ 2 / 2)) + R - (u ^ 2 - (t * μ₁) ^ 2) / 2| ≤
        |Real.log E - (u - u ^ 2 / 2)| + |R| + |(u ^ 2 - (t * μ₁) ^ 2) / 2| := by
    have ha := abs_sub ((Real.log E - (u - u ^ 2 / 2)) + R) ((u ^ 2 - (t * μ₁) ^ 2) / 2)
    have hb := abs_add_le (Real.log E - (u - u ^ 2 / 2)) R
    linarith
  rw [hvar, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, halg]
  calc
    |(Real.log E - (u - u ^ 2 / 2)) + R - (u ^ 2 - (t * μ₁) ^ 2) / 2|
        ≤ |Real.log E - (u - u ^ 2 / 2)| + |R| + |(u ^ 2 - (t * μ₁) ^ 2) / 2| := hstep1
    _ ≤ 2 * |u| ^ 3 + 8 * α ^ 3 * |t| ^ 3 + K_diff * |t| ^ 3 := by linarith
    _ ≤ 2 * M ^ 3 * |t| ^ 3 + 8 * α ^ 3 * |t| ^ 3 + K_diff * |t| ^ 3 := by linarith
    _ = (2 * M ^ 3 + 8 * α ^ 3 + K_diff) * |t| ^ 3 := by ring

/-- The asymptotic mean constant $\psi_{\mathbb{E}}(q) = \mathbb{E}[X_{1 - q^{-1}}]$
(`thm:psi_asym`, `main.tex:805`). -/
noncomputable def psiExpectation (q : ℕ) : ℝ :=
  ∫ z, z * nu z (1 - (q : ℝ)⁻¹)

/-- The asymptotic variance constant $\psi_{\mathbb{V}}(q) = \mathbb{V}[X_{1 - q^{-1}}]$
(`thm:psi_asym`, `main.tex:805`). -/
noncomputable def psiVariance (q : ℕ) : ℝ :=
  variance id (nuMeasure (1 - (q : ℝ)⁻¹))

lemma psiExpectation_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {q : ℕ} (hq : 2 ≤ q)
    (hmap : P.map X = nuMeasure (1 - (q : ℝ)⁻¹)) :
    psiExpectation q = ∫ ω, X ω ∂P := by
  have hr0 : (0 : ℝ) ≤ 1 - (q : ℝ)⁻¹ := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
    linarith
  have hr1 : 1 - (q : ℝ)⁻¹ ≤ 1 := by
    have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
    linarith
  exact (integral_comp_of_map_eq_nuMeasure hX hr0 hr1 hmap
    (g := id) measurable_id.aestronglyMeasurable).symm

lemma psiVariance_eq_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {q : ℕ}
    (hmap : P.map X = nuMeasure (1 - (q : ℝ)⁻¹)) :
    psiVariance q = variance X P := by
  unfold psiVariance
  rw [← hmap, variance_id_map hX]

private lemma isBigO_exp_of_sub_isBigO {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {c : ℝ}
    (h : (fun n ↦ f n - c) =O[l] g) (hg0 : Tendsto g l (𝓝 0)) :
    (fun n ↦ Real.exp (f n) - Real.exp c) =O[l] g := by
  obtain ⟨C, hC⟩ := h.bound
  set C' : ℝ := max C 0
  have hC' : ∀ᶠ n in l, |f n - c| ≤ C' * |g n| := by
    filter_upwards [hC] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))
  have hsmall : ∀ᶠ n in l, |f n - c| ≤ 1 := by
    have hlim : Tendsto (fun n ↦ C' * |g n|) l (𝓝 0) := by
      simpa using (hg0.abs.const_mul C')
    filter_upwards [hC', hlim.eventually (Iic_mem_nhds zero_lt_one)] with n h1 h2
    exact h1.trans h2
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp c * (3 * C'), ?_⟩
  filter_upwards [hC', hsmall] with n h1 h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hfact : Real.exp (f n) - Real.exp c = Real.exp c * (Real.exp (f n - c) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  rw [hfact, abs_mul, abs_of_pos (Real.exp_pos c)]
  have hexp : |Real.exp (f n - c) - 1| ≤ 3 * |f n - c| := by
    have hq := abs_exp_sub_one_sub_le h2
    have hsq : (f n - c) ^ 2 ≤ |f n - c| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (f n - c)]
    have htri : |Real.exp (f n - c) - 1| ≤ |Real.exp (f n - c) - (1 + (f n - c))| + |f n - c| := by
      have : Real.exp (f n - c) - 1 = (Real.exp (f n - c) - (1 + (f n - c))) + (f n - c) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
  calc
    Real.exp c * |Real.exp (f n - c) - 1|
        ≤ Real.exp c * (3 * |f n - c|) := mul_le_mul_of_nonneg_left hexp (Real.exp_pos c).le
    _ ≤ Real.exp c * (3 * (C' * |g n|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) (Real.exp_pos c).le
    _ = Real.exp c * (3 * C') * |g n| := by ring

/-- **Theorem 6** (`thm:psi_asym`, `main.tex:798-837`):
Let $X_r$ be a random variable with density $\nu(z, r)$ and $r \in [1/2, 1]$. Then as
$m \to \infty$:
1. $\phi(1/m, r)^{-m} = 2^{-\mathbb{E}[X_r]} + O(m^{-1})$,
2. $\frac{\phi(2/m, r)^m}{\phi(1/m, r)^{2m}} = 1 + (\log 2)^2 m^{-1} \mathbb{V}[X_r] + O(m^{-2})$,
3. $(\log 2)^2 \mathbb{V}[X_r] < 79$. -/
theorem thm_psi_asym {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {r : ℝ}
    (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1) (hmap : P.map X = nuMeasure r) :
    ((fun m : ℕ ↦ phi (1 / (m : ℝ)) r ^ (-(m : ℤ)) - (2 : ℝ) ^ (-(∫ ω, X ω ∂P))) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ))⁻¹)) ∧
    ((fun m : ℕ ↦ phi (2 / (m : ℝ)) r ^ m / phi (1 / (m : ℝ)) r ^ (2 * m) -
      (1 + (Real.log 2) ^ 2 * (m : ℝ)⁻¹ * variance X P)) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) ∧
    (Real.log 2) ^ 2 * variance X P < 79 := by
  have hrpos : 0 < r := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set μ₁ : ℝ := ∫ ω, X ω ∂P
  set σ₂ : ℝ := variance X P
  have htaylor := lem_taylor_expansion hX hr0 hr1 hmap
  have hphi_eq_exp : ∀ t : ℝ, phi t r = ∫ ω, Real.exp ((t * Real.log 2) * X ω) ∂P := by
    intro t
    rw [← phi_eq_integral_rpow hX hrpos.le hr1 hmap]
    congr 1
    ext ω
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have htend1 : Tendsto (fun m : ℕ ↦ Real.log 2 / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend2 : Tendsto (fun m : ℕ ↦ 2 * Real.log 2 / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1_bigO :
      (fun m : ℕ ↦ Real.log (phi (1 / (m : ℝ)) r) -
        ((Real.log 2 / (m : ℝ)) * μ₁ + ((Real.log 2 / (m : ℝ)) ^ 2 / 2) * σ₂)) =O[atTop]
      (fun m : ℕ ↦ (Real.log 2 / (m : ℝ)) ^ 3) := by
    have hcomp := htaylor.comp_tendsto htend1
    refine hcomp.congr' (Eventually.of_forall fun m ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp only [Function.comp_apply, hphi_eq_exp, one_div, inv_mul_eq_div, μ₁, σ₂]
  have h2_bigO :
      (fun m : ℕ ↦ Real.log (phi (2 / (m : ℝ)) r) -
        ((2 * Real.log 2 / (m : ℝ)) * μ₁ + ((2 * Real.log 2 / (m : ℝ)) ^ 2 / 2) * σ₂)) =O[atTop]
      (fun m : ℕ ↦ (2 * Real.log 2 / (m : ℝ)) ^ 3) := by
    have hcomp := htaylor.comp_tendsto htend2
    refine hcomp.congr' (Eventually.of_forall fun m ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    have h2eq : (2 : ℝ) / (m : ℝ) * Real.log 2 = 2 * Real.log 2 / (m : ℝ) := by ring
    simp only [Function.comp_apply, hphi_eq_exp, h2eq, μ₁, σ₂]
  have h1_m3 :
      (fun m : ℕ ↦ Real.log (phi (1 / (m : ℝ)) r) -
        ((Real.log 2 / (m : ℝ)) * μ₁ + ((Real.log 2 / (m : ℝ)) ^ 2 / 2) * σ₂)) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 3)⁻¹) := by
    refine h1_bigO.trans ?_
    rw [Asymptotics.isBigO_iff]
    refine ⟨(Real.log 2) ^ 3, Eventually.of_forall fun m ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, div_pow, abs_div, abs_inv,
      abs_of_nonneg (pow_nonneg hlog2_pos.le 3), abs_of_nonneg (pow_nonneg (Nat.cast_nonneg m) 3),
      div_eq_mul_inv]
  have h2_m3 :
      (fun m : ℕ ↦ Real.log (phi (2 / (m : ℝ)) r) -
        ((2 * Real.log 2 / (m : ℝ)) * μ₁ + ((2 * Real.log 2 / (m : ℝ)) ^ 2 / 2) * σ₂)) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 3)⁻¹) := by
    refine h2_bigO.trans ?_
    rw [Asymptotics.isBigO_iff]
    refine ⟨(2 * Real.log 2) ^ 3, Eventually.of_forall fun m ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, div_pow, abs_div, abs_inv,
      abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.log 2) 3),
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg m) 3), div_eq_mul_inv]
  -- Part 1: phi(1/m, r)^(-m) = 2^(-μ₁) + O(m⁻¹)
  have hlog_part1 :
      (fun m : ℕ ↦ -(m : ℝ) * Real.log (phi (1 / (m : ℝ)) r) - (-(Real.log 2 * μ₁))) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ))⁻¹) := by
    obtain ⟨C, hC⟩ := h1_m3.bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨max C 0 + (Real.log 2) ^ 2 / 2 * |σ₂|, ?_⟩
    filter_upwards [hC, eventually_ge_atTop 1] with m hm hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm ⊢
    rw [abs_inv, abs_of_pos hm_pos]
    rw [abs_inv, abs_of_pos (pow_pos hm_pos 3)] at hm
    have hrew : -(m : ℝ) * Real.log (phi (1 / (m : ℝ)) r) - (-(Real.log 2 * μ₁)) =
        -(m : ℝ) * (Real.log (phi (1 / (m : ℝ)) r) -
          ((Real.log 2 / (m : ℝ)) * μ₁ + ((Real.log 2 / (m : ℝ)) ^ 2 / 2) * σ₂)) -
        ((Real.log 2) ^ 2 / 2 * σ₂) * ((m : ℝ))⁻¹ := by
      field_simp [hm_pos.ne']
      ring
    rw [hrew]
    have htri := abs_sub
      (-(m : ℝ) * (Real.log (phi (1 / (m : ℝ)) r) -
        ((Real.log 2 / (m : ℝ)) * μ₁ + ((Real.log 2 / (m : ℝ)) ^ 2 / 2) * σ₂)))
      (((Real.log 2) ^ 2 / 2 * σ₂) * ((m : ℝ))⁻¹)
    rw [abs_mul, abs_neg, abs_of_pos hm_pos, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.log 2) ^ 2 / 2), abs_inv,
      abs_of_pos hm_pos] at htri
    have hC_le : C * ((m : ℝ) ^ 3)⁻¹ ≤ max C 0 * ((m : ℝ) ^ 3)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    have hm2_le : (m : ℝ) * ((m : ℝ) ^ 3)⁻¹ ≤ ((m : ℝ))⁻¹ := by
      have : (m : ℝ) * ((m : ℝ) ^ 3)⁻¹ = ((m : ℝ) ^ 2)⁻¹ := by field_simp [hm_pos.ne']
      rw [this]
      exact inv_anti₀ hm_pos (by nlinarith)
    have h1 : (m : ℝ) * |Real.log (phi (1 / (m : ℝ)) r) -
        ((Real.log 2 / (m : ℝ)) * μ₁ + ((Real.log 2 / (m : ℝ)) ^ 2 / 2) * σ₂)| ≤
        max C 0 * ((m : ℝ))⁻¹ := by
      calc
        (m : ℝ) * |Real.log (phi (1 / (m : ℝ)) r) -
            ((Real.log 2 / (m : ℝ)) * μ₁ + ((Real.log 2 / (m : ℝ)) ^ 2 / 2) * σ₂)|
            ≤ (m : ℝ) * (max C 0 * ((m : ℝ) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (hm.trans hC_le) hm_pos.le
        _ = max C 0 * ((m : ℝ) * ((m : ℝ) ^ 3)⁻¹) := by ring
        _ ≤ max C 0 * ((m : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hm2_le (le_max_right C 0)
    linarith
  have hpart1 :
      (fun m : ℕ ↦ phi (1 / (m : ℝ)) r ^ (-(m : ℤ)) - (2 : ℝ) ^ (-μ₁)) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ))⁻¹) := by
    have hexp := isBigO_exp_of_sub_isBigO hlog_part1
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine hexp.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht0 : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    have ht1 : 1 / (m : ℝ) < 1 := by
      rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m)
    have hphi_pos : 0 < phi (1 / (m : ℝ)) r := phi_pos ht0 ht1 hrpos hr1
    have h1 : Real.exp (-(m : ℝ) * Real.log (phi (1 / (m : ℝ)) r)) =
        phi (1 / (m : ℝ)) r ^ (-(m : ℤ)) := by
      rw [zpow_neg, zpow_natCast, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hphi_pos]
    have h2 : Real.exp (-(Real.log 2 * μ₁)) = (2 : ℝ) ^ (-μ₁) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    rw [h1, h2]
  -- Part 2: phi(2/m, r)^m / phi(1/m, r)^(2m) = 1 + (log 2)^2 * m⁻¹ * σ₂ + O(m⁻²)
  have hlog_part2 :
      (fun m : ℕ ↦ ((m : ℝ) * Real.log (phi (2 / (m : ℝ)) r) -
          2 * (m : ℝ) * Real.log (phi (1 / (m : ℝ)) r)) -
        (Real.log 2) ^ 2 * ((m : ℝ))⁻¹ * σ₂) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
    obtain ⟨C₁, hC₁⟩ := h1_m3.bound
    obtain ⟨C₂, hC₂⟩ := h2_m3.bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨max C₂ 0 + 2 * max C₁ 0, ?_⟩
    filter_upwards [hC₁, hC₂, eventually_ge_atTop 1] with m hm₁ hm₂ hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm₁ hm₂ ⊢
    rw [abs_inv, abs_of_pos (pow_pos hm_pos 3)] at hm₁ hm₂
    rw [abs_inv, abs_of_pos (pow_pos hm_pos 2)]
    set e₁ := Real.log (phi (1 / (m : ℝ)) r) -
      ((Real.log 2 / (m : ℝ)) * μ₁ + ((Real.log 2 / (m : ℝ)) ^ 2 / 2) * σ₂)
    set e₂ := Real.log (phi (2 / (m : ℝ)) r) -
      ((2 * Real.log 2 / (m : ℝ)) * μ₁ + ((2 * Real.log 2 / (m : ℝ)) ^ 2 / 2) * σ₂)
    have halg :
        ((m : ℝ) * Real.log (phi (2 / (m : ℝ)) r) -
          2 * (m : ℝ) * Real.log (phi (1 / (m : ℝ)) r)) -
        (Real.log 2) ^ 2 * ((m : ℝ))⁻¹ * σ₂ = (m : ℝ) * e₂ - 2 * (m : ℝ) * e₁ := by
      dsimp [e₁, e₂]
      field_simp [hm_pos.ne']
      ring
    rw [halg]
    have htri := abs_sub ((m : ℝ) * e₂) (2 * (m : ℝ) * e₁)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hm_pos] at htri
    have hm_simp : (m : ℝ) * ((m : ℝ) ^ 3)⁻¹ = ((m : ℝ) ^ 2)⁻¹ := by field_simp [hm_pos.ne']
    have h1 : (m : ℝ) * |e₁| ≤ max C₁ 0 * ((m : ℝ) ^ 2)⁻¹ := by
      calc
        (m : ℝ) * |e₁| ≤ (m : ℝ) * (max C₁ 0 * ((m : ℝ) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (hm₁.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0)
            (by positivity))) hm_pos.le
        _ = max C₁ 0 * ((m : ℝ) * ((m : ℝ) ^ 3)⁻¹) := by ring
        _ = max C₁ 0 * ((m : ℝ) ^ 2)⁻¹ := by rw [hm_simp]
    have h2 : (m : ℝ) * |e₂| ≤ max C₂ 0 * ((m : ℝ) ^ 2)⁻¹ := by
      calc
        (m : ℝ) * |e₂| ≤ (m : ℝ) * (max C₂ 0 * ((m : ℝ) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (hm₂.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0)
            (by positivity))) hm_pos.le
        _ = max C₂ 0 * ((m : ℝ) * ((m : ℝ) ^ 3)⁻¹) := by ring
        _ = max C₂ 0 * ((m : ℝ) ^ 2)⁻¹ := by rw [hm_simp]
    linarith
  have hpart2 :
      (fun m : ℕ ↦ phi (2 / (m : ℝ)) r ^ m / phi (1 / (m : ℝ)) r ^ (2 * m) -
        (1 + (Real.log 2) ^ 2 * (m : ℝ)⁻¹ * σ₂)) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
    obtain ⟨C, hC⟩ := hlog_part2.bound
    set C' : ℝ := max C 0
    set B : ℝ := (Real.log 2) ^ 2 * |σ₂| + C'
    rw [Asymptotics.isBigO_iff]
    refine ⟨C' + 2 * B ^ 2, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (max 3 (Nat.ceil B + 1))] with m hm hm_big
    have hm3 : 3 ≤ m := (le_max_left _ _).trans hm_big
    have hmB : B ≤ (m : ℝ) := by
      have h1 : Nat.ceil B + 1 ≤ m := (le_max_right _ _).trans hm_big
      have h2 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
      have h3 : (Nat.ceil B : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : Nat.ceil B ≤ m)
      exact h2.trans h3
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hphi1_pos : 0 < phi (1 / (m : ℝ)) r := phi_pos (by positivity)
      (by rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m)) hrpos hr1
    have hphi2_pos : 0 < phi (2 / (m : ℝ)) r := phi_pos (by positivity)
      (by rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 2 < m)) hrpos hr1
    set L : ℝ := (m : ℝ) * Real.log (phi (2 / (m : ℝ)) r) -
      2 * (m : ℝ) * Real.log (phi (1 / (m : ℝ)) r)
    set a : ℝ := (Real.log 2) ^ 2 * (m : ℝ)⁻¹ * σ₂
    have hexpL : Real.exp L = phi (2 / (m : ℝ)) r ^ m / phi (1 / (m : ℝ)) r ^ (2 * m) := by
      dsimp [L]
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hphi2_pos,
        show 2 * (m : ℝ) * Real.log (phi (1 / (m : ℝ)) r) =
          ((2 * m : ℕ) : ℝ) * Real.log (phi (1 / (m : ℝ)) r) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log hphi1_pos]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm ⊢
    rw [abs_inv, abs_of_pos (pow_pos hm_pos 2)] at hm ⊢
    have hLa : |L - a| ≤ C' * ((m : ℝ) ^ 2)⁻¹ :=
      hm.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    have hL_le : |L| ≤ B * (m : ℝ)⁻¹ := by
      have ha_abs : |a| = (Real.log 2) ^ 2 * |σ₂| * (m : ℝ)⁻¹ := by
        dsimp [a]
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_inv, abs_of_pos hm_pos]
        ring
      have hm2_le : ((m : ℝ) ^ 2)⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hm_pos (by nlinarith)
      calc
        |L| = |(L - a) + a| := by ring_nf
        _ ≤ |L - a| + |a| := abs_add_le _ _
        _ ≤ C' * ((m : ℝ) ^ 2)⁻¹ + (Real.log 2) ^ 2 * |σ₂| * (m : ℝ)⁻¹ := by linarith
        _ ≤ C' * (m : ℝ)⁻¹ + (Real.log 2) ^ 2 * |σ₂| * (m : ℝ)⁻¹ := by
          linarith [mul_le_mul_of_nonneg_left hm2_le (le_max_right C 0)]
        _ = B * (m : ℝ)⁻¹ := by dsimp [B]; ring
    have hL_le1 : |L| ≤ 1 := by
      calc
        |L| ≤ B * (m : ℝ)⁻¹ := hL_le
        _ ≤ (m : ℝ) * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hmB (by positivity)
        _ = 1 := mul_inv_cancel₀ hm_pos.ne'
    have hexp_err := abs_exp_sub_one_sub_le hL_le1
    have hLsq : L ^ 2 ≤ B ^ 2 * ((m : ℝ) ^ 2)⁻¹ := by
      rw [← sq_abs, ← inv_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hL_le 2
    rw [← hexpL]
    have htri : |Real.exp L - (1 + a)| ≤ |Real.exp L - (1 + L)| + |L - a| := by
      have : Real.exp L - (1 + a) = (Real.exp L - (1 + L)) + (L - a) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
  -- Part 3: (log 2)^2 * variance X P < 79
  have hpart3 : (Real.log 2) ^ 2 * σ₂ < 79 := by
    have hvar_le : σ₂ ≤ ∫ ω, X ω ^ 2 ∂P :=
      variance_le_expectation_sq hX.aestronglyMeasurable
    have hmom2 := (moment_bound_of_nuMeasure hX hr0 hr1 hmap (k := 2) (by decide)).2
    have hsq_eq : ∫ ω, X ω ^ 2 ∂P = ∫ ω, |X ω| ^ 2 ∂P := by
      congr 1; ext ω; exact (sq_abs _).symm
    have hσ_lt : σ₂ < 164 := by
      have hnum : (4 * (3.2 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ 2) < 164 := by norm_num
      linarith
    have hlog_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hvar_nn : 0 ≤ σ₂ := variance_nonneg X P
    nlinarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Uniform bound on `psiVariance q` for every finite field order `q ≥ 2` (`eq:rough_bound`,
`main.tex:587, 804`): $(\log 2)^2 \psi_{\mathbb{V}}(q) < 79$. -/
theorem log_two_sq_mul_psiVariance_lt {q : ℕ} (hq : 2 ≤ q) :
    (Real.log 2) ^ 2 * psiVariance q < 79 := by
  have hr0 : (1 / 2 : ℝ) ≤ 1 - (q : ℝ)⁻¹ := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have : (q : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hq2
    linarith
  have hr1 : 1 - (q : ℝ)⁻¹ ≤ 1 := by
    have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
    linarith
  have hprob : IsProbabilityMeasure (nuMeasure (1 - (q : ℝ)⁻¹)) :=
    isProbabilityMeasure_nuMeasure (by linarith) hr1
  exact (thm_psi_asym (P := nuMeasure (1 - (q : ℝ)⁻¹)) (X := id)
    aemeasurable_id hr0 hr1 (Measure.map_id)).2.2

end Asymptotics

end Papers.arxiv_2310_14977
