module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate harmonic and degenerate higher-order harmonic numbers", arXiv:2308.15013,
   https://arxiv.org/abs/2308.15013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2308_15013.Defs
public import Papers.arxiv_2308_15013.Section1

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Difference Series and Shifted Harmonic Sums

Formalizes Theorems 4 and 5 together with the supporting identities `(31)`--`(38)` of Taekyun Kim
and Dae San Kim, *"Some identities on degenerate harmonic and degenerate higher-order harmonic
numbers"* (`arXiv:2308.15013`, `main.tex:246-307`), as well as convergence errata counterexamples at
$\lambda = -2$ showing the necessity of the convergence condition $\lambda > -1$.

## Main declarations

- `eq31_series_eq_polylogMoment_sum`, `eq32_series_eq_polylogMoment_sum`,
  `eq32_eq_harmonic_series`, `eq33_series_eq_choose`: moment and binomial transformations
  (`eqs. (31)-(33)`).
- `theorem_4`: Abel/Fubini binomial-denominator identity for $H_{k,\lambda}^{(p)}$ (`Theorem 4`,
  `main.tex:261-266`), proved uniformly for $n \ge 1$, $p \ge 1$, $\lambda > -1$, $\lambda \ne 0$.
- `shifted_harmonic_series`: shifted harmonic difference series evaluated in terms of
  $\zeta_\lambda(p + 1)$ and polylogarithm moments (`eq. (36)`, `main.tex:267-286`).
- `theorem_5_one`, `theorem_5_two`: specializations $(n, m) = (0, 1)$ and $(n, m) = (0, 2)$
  (`Theorem 5`, `eqs. (37)-(38)`, `main.tex:287-307`).
- `theorem_4_diverges_at_neg_two`, `theorem_5_two_diverges_at_neg_two`,
  `theorem_5_two_p2_diverges_at_neg_two`: convergence errata counterexamples at $\lambda = -2$.

## Source correspondence

- `main.tex:246-259` (`\label{31}`--`\label{33}`): `eq31_series_eq_polylogMoment_sum`,
  `eq32_series_eq_polylogMoment_sum`, `eq32_eq_harmonic_series`, `eq33_series_eq_choose`.
- `main.tex:261-266` (`Theorem 4`): `theorem_4`.
- `main.tex:267-286` (`\label{34}`--`\label{36}`): `shifted_harmonic_series`.
- `main.tex:287-307` (`\label{37}`, `Theorem 5`): `theorem_5_one`,
  `theorem_5_two`.
-/

public section

namespace Papers.arxiv_2308_15013

open Finset Filter MeasureTheory
open scoped Topology

/-! ### Theorem 4 and Eqs. (31)-(33) -/

private lemma choose_add_succ_mul (k n : ℕ) :
    (k + 1) * Nat.choose (k + 1 + n) n = (k + 1 + n) * Nat.choose (k + n) n := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n k)
  rw [Nat.add_sub_cancel_right] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n (k + 1))
  rw [Nat.add_sub_cancel_right] at h2
  have hfac : (k + 1) * Nat.choose (k + 1 + n) n * (k.factorial * n.factorial) =
      (k + 1 + n) * Nat.choose (k + n) n * (k.factorial * n.factorial) := by
    calc (k + 1) * Nat.choose (k + 1 + n) n * (k.factorial * n.factorial)
        = (Nat.choose (k + 1 + n) n * n.factorial * ((k + 1) * k.factorial)) := by ring
      _ = Nat.choose (k + 1 + n) n * n.factorial * (k + 1).factorial := by
          rw [Nat.factorial_succ]
      _ = (k + 1 + n).factorial := h2
      _ = (k + 1 + n) * (k + n).factorial := by
          rw [add_right_comm k 1 n, Nat.factorial_succ, add_right_comm k n 1]
      _ = (k + 1 + n) * (Nat.choose (k + n) n * n.factorial * k.factorial) := by rw [h1]
      _ = (k + 1 + n) * Nat.choose (k + n) n * (k.factorial * n.factorial) := by ring
  exact Nat.mul_right_cancel (mul_pos k.factorial_pos n.factorial_pos) hfac

private lemma div_choose_mul_eq_sub (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / ((Nat.choose (k + n) n : ℝ) * (k + 1 + n)) =
      (Nat.choose (k + n) n : ℝ)⁻¹ - (Nat.choose (k + 1 + n) n : ℝ)⁻¹ := by
  have hc1 : (Nat.choose (k + n) n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left n k)).ne'
  have hc2 : (Nat.choose (k + 1 + n) n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left n (k + 1))).ne'
  have hkn : (k + 1 + n : ℝ) ≠ 0 := by positivity
  have hid : ((k : ℝ) + 1) * (Nat.choose (k + 1 + n) n : ℝ) =
      (k + 1 + n : ℝ) * (Nat.choose (k + n) n : ℝ) := by
    exact_mod_cast choose_add_succ_mul k n
  have hn' : (n : ℝ) = (k + 1 + n : ℝ) - ((k : ℝ) + 1) := by ring
  field_simp [hc1, hc2, hkn]
  linarith

private lemma add_one_le_choose_add (l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    l + 1 ≤ Nat.choose (l + n) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show l + (m + 1 + 1) = l + (m + 1) + 1 by omega, Nat.choose_succ_succ]
    exact ih.trans (Nat.le_add_right _ _)

private lemma summable_degenCoeff_div_pow_choose {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {lam : ℝ} (hlam1 : -1 < lam) (hlam : lam ≠ 0) :
    Summable fun l : ℕ => |degenCoeff lam l / ((l + 1 : ℝ) ^ p * (Nat.choose (l + n) n : ℝ))| := by
  obtain ⟨C, hC, hbd⟩ := degenCoeff_abs_le hlam
  have hbase : Summable fun l : ℕ => C * ((l + 1 : ℝ) ^ (2 + lam))⁻¹ := by
    have h := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 + lam)
    refine ((h.comp_injective Nat.succ_injective).mul_left C).congr fun l => ?_
    simp [Nat.succ_eq_add_one]
  refine hbase.of_nonneg_of_le (fun _ => abs_nonneg _) fun l => ?_
  have hl1 : (1 : ℝ) ≤ (l + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hch : (l + 1 : ℝ) ≤ (Nat.choose (l + n) n : ℝ) := by
    exact_mod_cast add_one_le_choose_add l hn
  have hpow : (l + 1 : ℝ) ^ 1 ≤ (l + 1 : ℝ) ^ p := pow_le_pow_right₀ hl1 hp
  have hden : (l + 1 : ℝ) ^ 2 ≤ (l + 1 : ℝ) ^ p * (Nat.choose (l + n) n : ℝ) := by
    calc (l + 1 : ℝ) ^ 2 = (l + 1 : ℝ) ^ 1 * (l + 1 : ℝ) := by ring
      _ ≤ (l + 1 : ℝ) ^ p * (Nat.choose (l + n) n : ℝ) :=
          mul_le_mul hpow hch (by positivity) (by positivity)
  have hden_pos : 0 < (l + 1 : ℝ) ^ p * (Nat.choose (l + n) n : ℝ) := by
    have : 0 < Nat.choose (l + n) n := Nat.choose_pos (Nat.le_add_left n l)
    positivity
  rw [abs_div, abs_of_pos hden_pos]
  calc |degenCoeff lam l| / ((l + 1 : ℝ) ^ p * (Nat.choose (l + n) n : ℝ))
      ≤ (C * (l + 1 : ℝ) ^ (-lam)) / (l + 1 : ℝ) ^ 2 :=
        div_le_div₀ (by positivity) (hbd l) (by positivity) hden
    _ = C * ((l + 1 : ℝ) ^ (-lam) / (l + 1 : ℝ) ^ 2) := by ring
    _ = C * ((l + 1 : ℝ) ^ (2 + lam))⁻¹ := by
        congr 1
        rw [← Real.rpow_natCast (l + 1 : ℝ) 2, ← Real.rpow_sub (by positivity),
          ← Real.rpow_neg (by positivity)]
        ring_nf

private lemma hasSum_choose_inv_sub (l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    HasSum
      (fun m : ℕ =>
        (Nat.choose (l + m + n) n : ℝ)⁻¹ - (Nat.choose (l + m + 1 + n) n : ℝ)⁻¹)
      (Nat.choose (l + n) n : ℝ)⁻¹ := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun m => ?_) _).mpr ?_
  · have hpos : 0 < Nat.choose (l + m + n) n := Nat.choose_pos (Nat.le_add_left n (l + m))
    have hle : Nat.choose (l + m + n) n ≤ Nat.choose (l + m + 1 + n) n :=
      Nat.choose_le_choose n (by omega)
    rw [sub_nonneg]
    exact inv_anti₀ (by exact_mod_cast hpos) (by exact_mod_cast hle)
  · have hsum : ∀ N : ℕ,
        ∑ m ∈ Finset.range N,
          ((Nat.choose (l + m + n) n : ℝ)⁻¹ - (Nat.choose (l + m + 1 + n) n : ℝ)⁻¹) =
          (Nat.choose (l + n) n : ℝ)⁻¹ - (Nat.choose (l + N + n) n : ℝ)⁻¹ := by
      intro N
      have htele := Finset.sum_range_sub'
        (fun m => (Nat.choose (l + m + n) n : ℝ)⁻¹) N
      simpa [add_assoc, add_left_comm, add_comm] using htele
    simp_rw [hsum]
    have htail : Tendsto (fun N : ℕ => (Nat.choose (l + N + n) n : ℝ)⁻¹) atTop (𝓝 0) := by
      refine squeeze_zero (fun N => inv_nonneg.mpr (Nat.cast_nonneg _))
        (g := fun N : ℕ => (l + N + 1 : ℝ)⁻¹) (fun N => ?_) ?_
      · have hle : (l + N + 1 : ℝ) ≤ (Nat.choose (l + N + n) n : ℝ) := by
          exact_mod_cast add_one_le_choose_add (l + N) hn
        exact inv_anti₀ (by positivity) hle
      · have ht : Tendsto (fun N : ℕ => (l : ℝ) + (N : ℝ) + 1) atTop atTop :=
          ((tendsto_const_nhds (x := (l : ℝ))).add_atTop
            tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
        simpa [Function.comp_def, add_assoc] using tendsto_inv_atTop_zero.comp ht
    simpa using tendsto_const_nhds.sub htail

/-- **Theorem 4** (`main.tex:261-266`): for all `n ≥ 1`, `p ≥ 1`, `-1 < lam`, and `lam ≠ 0`,
$$\sum_{k=1}^\infty \frac{n H_{k,\lambda}^{(p)}}{\binom{k+n-1}{n}(k+n)}
= \sum_{k=1}^\infty \frac{(-\lambda)^{k-1}(1)_{k,1/\lambda}}{(k-1)! k^p \binom{k+n-1}{n}}.$$ -/
theorem theorem_4 {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) {lam : ℝ}
    (hlam1 : -1 < lam) (hlam : lam ≠ 0) :
    ∑' k : ℕ, (n : ℝ) * degenHigherHarmonic (k + 1) p lam /
        ((Nat.choose (k + n) n : ℝ) * (k + 1 + n)) =
      ∑' k : ℕ, degenCoeff lam k /
        ((k + 1 : ℝ) ^ p * (Nat.choose (k + n) n : ℝ)) := by
  let c : ℕ → ℝ := fun l => degenCoeff lam l / ((l + 1 : ℝ) ^ p)
  let w : ℕ → ℝ := fun k =>
    (Nat.choose (k + n) n : ℝ)⁻¹ - (Nat.choose (k + 1 + n) n : ℝ)⁻¹
  let g : ℕ → ℕ → ℝ := fun k l => if l ≤ k then c l * w k else 0
  have hw_nonneg : ∀ k : ℕ, 0 ≤ w k := fun k => by
    have hpos : 0 < Nat.choose (k + n) n := Nat.choose_pos (Nat.le_add_left n k)
    have hle : Nat.choose (k + n) n ≤ Nat.choose (k + 1 + n) n :=
      Nat.choose_le_choose n (by omega)
    exact sub_nonneg.mpr (inv_anti₀ (by exact_mod_cast hpos) (by exact_mod_cast hle))
  have hg_col : ∀ l : ℕ, HasSum (fun k : ℕ => g k l) (c l * (Nat.choose (l + n) n : ℝ)⁻¹) := by
    intro l
    rw [← hasSum_nat_add_iff' l]
    have hzero : ∑ x ∈ Finset.range l, g x l = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hlt : x < l := Finset.mem_range.mp hx
      simp [g, not_le.mpr hlt]
    rw [hzero, sub_zero]
    have hshift : (fun m : ℕ => g (m + l) l) = fun m : ℕ => c l * w (l + m) := by
      ext m
      simp [g, add_comm]
    rw [hshift]
    simpa [w, add_assoc] using (hasSum_choose_inv_sub l hn).mul_left (c l)
  have hg_abs_col : ∀ l : ℕ,
      HasSum (fun k : ℕ => |g k l|) (|c l| * (Nat.choose (l + n) n : ℝ)⁻¹) := by
    intro l
    rw [← hasSum_nat_add_iff' l]
    have hzero : ∑ x ∈ Finset.range l, |g x l| = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hlt : x < l := Finset.mem_range.mp hx
      simp [g, not_le.mpr hlt]
    rw [hzero, sub_zero]
    have hshift : (fun m : ℕ => |g (m + l) l|) = fun m : ℕ => |c l| * w (l + m) := by
      ext m
      simp [g, add_comm, abs_mul, abs_of_nonneg (hw_nonneg (l + m))]
    rw [hshift]
    simpa [w, add_assoc] using (hasSum_choose_inv_sub l hn).mul_left |c l|
  have habs_prod : Summable fun q : ℕ × ℕ => |g q.2 q.1| := by
    rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
    refine ⟨fun l => (hg_abs_col l).summable, ?_⟩
    have hsum : (fun l : ℕ => ∑' k : ℕ, |g k l|) =
        fun l : ℕ => |degenCoeff lam l / ((l + 1 : ℝ) ^ p * (Nat.choose (l + n) n : ℝ))| := by
      ext l
      rw [(hg_abs_col l).tsum_eq]
      have hpos1 : 0 < (l + 1 : ℝ) ^ p := by positivity
      have hpos2 : (0 : ℝ) < (Nat.choose (l + n) n : ℝ) :=
        by exact_mod_cast Nat.choose_pos (Nat.le_add_left n l)
      simp only [c, abs_div, abs_of_pos hpos1, abs_of_pos (mul_pos hpos1 hpos2)]
      ring
    rw [hsum]
    exact summable_degenCoeff_div_pow_choose hn hp hlam1 hlam
  have hg_prod : Summable (Function.uncurry g) := by
    have hnorm : Summable fun q : ℕ × ℕ => g q.2 q.1 :=
      Summable.of_norm (by simpa [Real.norm_eq_abs] using habs_prod)
    exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hnorm
  have hcomm := hg_prod.tsum_comm.symm
  have hlhs : (∑' k : ℕ, ∑' l : ℕ, g k l) =
      ∑' k : ℕ, (n : ℝ) * degenHigherHarmonic (k + 1) p lam /
        ((Nat.choose (k + n) n : ℝ) * (k + 1 + n)) := by
    refine tsum_congr fun k => ?_
    have hfin : (∑' l : ℕ, g k l) = ∑ l ∈ Finset.range (k + 1), c l * w k := by
      rw [tsum_eq_sum (s := Finset.range (k + 1))]
      · refine Finset.sum_congr rfl fun l hl => ?_
        have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        simp [g, hlk]
      · intro l hl
        have hlt : k < l := not_le.mp (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hl)
        simp [g, not_le.mpr hlt]
    rw [hfin, ← Finset.sum_mul, ← degenHigherHarmonic_def,
      show w k = (n : ℝ) / ((Nat.choose (k + n) n : ℝ) * (k + 1 + n)) from
        (div_choose_mul_eq_sub k hn).symm]
    ring
  have hrhs : (∑' l : ℕ, ∑' k : ℕ, g k l) =
      ∑' k : ℕ, degenCoeff lam k / ((k + 1 : ℝ) ^ p * (Nat.choose (k + n) n : ℝ)) := by
    refine tsum_congr fun l => ?_
    rw [(hg_col l).tsum_eq]
    simp only [c]
    ring
  rw [← hlhs, ← hrhs]
  exact hcomm

private lemma prod_range_mul_factorial (k n : ℕ) :
    (∏ j ∈ Finset.range n, (k + 1 + j)) * k.factorial = (k + n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih,
      show k + (n + 1) = k + n + 1 by omega, Nat.factorial_succ (k + n), mul_comm]
    ring

private lemma prod_Icc_mul_succ_eq_choose_mul_factorial (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (k + 1) * ∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j) = Nat.choose (k + n) n * n.factorial := by
  have h1 : (k + 1) * ∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j) =
      ∏ j ∈ Finset.range n, (k + 1 + j) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [add_tsub_cancel_right, Finset.prod_range_succ', add_zero, mul_comm]
    congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    refine Finset.prod_congr rfl fun j _ => by ring
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n k)
  rw [Nat.add_sub_cancel_right] at h2
  have h3 : (∏ j ∈ Finset.range n, (k + 1 + j)) * k.factorial =
      Nat.choose (k + n) n * n.factorial * k.factorial := by
    rw [prod_range_mul_factorial, h2]
  rw [h1]
  exact Nat.mul_right_cancel k.factorial_pos h3

/-- Combinatorial identity connecting the factorial-product denominator in `eq. (33)`
(`main.tex:257`) to the binomial denominator of `Theorem 4`. -/
theorem eq33_series_eq_choose {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {lam : ℝ} (hlam1 : -1 < lam) (hlam : lam ≠ 0) :
    (n.factorial : ℝ) *
        ∑' k : ℕ, degenCoeff lam k /
          ((k + 1 : ℝ) ^ (p + 1) * ∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j : ℝ)) =
      ∑' k : ℕ, degenCoeff lam k / ((k + 1 : ℝ) ^ p * (Nat.choose (k + n) n : ℝ)) := by
  have hterm : ∀ k : ℕ,
      (n.factorial : ℝ) * (degenCoeff lam k /
          ((k + 1 : ℝ) ^ (p + 1) * ∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j : ℝ))) =
        degenCoeff lam k / ((k + 1 : ℝ) ^ p * (Nat.choose (k + n) n : ℝ)) := by
    intro k
    have hnat : ((k + 1 : ℝ) * ∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j : ℝ)) =
        (Nat.choose (k + n) n : ℝ) * (n.factorial : ℝ) := by
      exact_mod_cast prod_Icc_mul_succ_eq_choose_mul_factorial k hn
    have hden1 :
        ((k + 1 : ℝ) ^ (p + 1) * ∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j : ℝ)) ≠ 0 :=
      mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.mpr fun j _ => by positivity)
    have hden2 : ((k + 1 : ℝ) ^ p * (Nat.choose (k + n) n : ℝ)) ≠ 0 := by
      have hpos : 0 < Nat.choose (k + n) n := Nat.choose_pos (Nat.le_add_left n k)
      positivity
    rw [mul_div_assoc', div_eq_div_iff hden1 hden2]
    calc (n.factorial : ℝ) * degenCoeff lam k *
            ((k + 1 : ℝ) ^ p * (Nat.choose (k + n) n : ℝ))
        = degenCoeff lam k *
            ((k + 1 : ℝ) ^ p * ((Nat.choose (k + n) n : ℝ) * (n.factorial : ℝ))) := by ring
      _ = degenCoeff lam k *
            ((k + 1 : ℝ) ^ p * ((k + 1 : ℝ) * ∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j : ℝ))) := by
          rw [hnat]
      _ = degenCoeff lam k *
            ((k + 1 : ℝ) ^ (p + 1) * ∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j : ℝ)) := by
          rw [pow_succ']
          ring
  have hsum_rhs : Summable fun k : ℕ =>
      degenCoeff lam k / ((k + 1 : ℝ) ^ p * (Nat.choose (k + n) n : ℝ)) :=
    (summable_degenCoeff_div_pow_choose hn hp hlam1 hlam).of_norm
  have hsum_lhs : Summable fun k : ℕ =>
      degenCoeff lam k /
        ((k + 1 : ℝ) ^ (p + 1) * ∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j : ℝ)) := by
    refine (hsum_rhs.mul_left (n.factorial : ℝ)⁻¹).congr fun k => ?_
    rw [← hterm k, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  rw [← hsum_lhs.tsum_mul_left]
  exact tsum_congr hterm

/-- Identity `(31)` (`main.tex:248`): evaluating the factorial-product series via finite
alternating combinations of `polylogMoment`. -/
theorem eq31_series_eq_polylogMoment_sum {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    {lam : ℝ} (hlam1 : -1 < lam) (hlam : lam ≠ 0) :
    ((n - 2).factorial : ℝ) *
        ∑' k : ℕ, degenCoeff lam k /
          ((k + 1 : ℝ) ^ (p + 1) * ∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j : ℝ)) =
      ∑ j ∈ Finset.range (n - 1),
        (Nat.choose (n - 2) j : ℝ) * (-1 : ℝ) ^ j * polylogMoment lam (j + 1) (p + 1) := by
  have hk_lt : 1 - lam < ((p + 1 : ℕ) : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
    linarith
  have hcont_li : ContinuousOn (degenPolylog ((p + 1 : ℕ) : ℤ) lam) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (continuousOn_degenPolylog_Icc hlam hk_lt).mono fun x hx =>
      ⟨by linarith [hx.1], hx.2⟩
  have hlhs_int :
      ∫ x in (0 : ℝ)..1, (1 - x) ^ (n - 2) * degenPolylog ((p + 1 : ℕ) : ℤ) lam x =
        ∑ j ∈ Finset.range (n - 1),
          (Nat.choose (n - 2) j : ℝ) * (-1 : ℝ) ^ j * polylogMoment lam (j + 1) (p + 1) := by
    have hbin : ∀ x : ℝ, (1 - x) ^ (n - 2) * degenPolylog ((p + 1 : ℕ) : ℤ) lam x =
        ∑ j ∈ Finset.range (n - 1),
          (Nat.choose (n - 2) j : ℝ) * (-1 : ℝ) ^ j *
            (x ^ j * degenPolylog ((p + 1 : ℕ) : ℤ) lam x) := by
      intro x
      have hap := add_pow (-x) 1 (n - 2)
      rw [show (-x + 1 : ℝ) = 1 - x by ring, show n - 2 + 1 = n - 1 by omega] at hap
      rw [hap, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, neg_pow]
      ring
    simp_rw [hbin]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, polylogMoment_def, Nat.add_sub_cancel]
    · intro j _
      exact (continuousOn_const.mul
        ((continuous_pow j).continuousOn.mul hcont_li)).intervalIntegrable
  have hrhs_int :
      ∫ x in (0 : ℝ)..1, (1 - x) ^ (n - 2) * degenPolylog ((p + 1 : ℕ) : ℤ) lam x =
        ((n - 2).factorial : ℝ) *
          ∑' k : ℕ, degenCoeff lam k /
            ((k + 1 : ℝ) ^ (p + 1) * ∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j : ℝ)) := by
    let f : ℕ → ℝ → ℝ := fun k x =>
      degenCoeff lam k / ((k + 1 : ℝ) ^ (p + 1)) * (x ^ (k + 1) * (1 - x) ^ (n - 2))
    have hcongr : ∀ x : ℝ, (1 - x) ^ (n - 2) * degenPolylog ((p + 1 : ℕ) : ℤ) lam x =
        ∑' k : ℕ, f k x := by
      intro x
      rw [degenPolylog_def, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      simp only [f, zpow_natCast]
      ring
    have hf_int : ∀ k : ℕ, IntervalIntegrable (f k) volume 0 1 := fun k =>
      (continuous_const.mul ((continuous_pow (k + 1)).mul
        ((continuous_const.sub continuous_id).pow (n - 2)))).intervalIntegrable 0 1
    have hf_sum : Summable fun k : ℕ => ∫ x in (0 : ℝ)..1, ‖f k x‖ := by
      have hbd := summable_degenPolylog_norm_Icc hlam hk_lt
      refine hbd.of_nonneg_of_le (fun k => intervalIntegral.integral_nonneg (by norm_num)
        fun _ _ => norm_nonneg _) fun k => ?_
      have hle : ∫ x in (0 : ℝ)..1, ‖f k x‖ ≤
          ∫ _x in (0 : ℝ)..1, |degenCoeff lam k / ((k + 1 : ℝ) ^ ((p + 1 : ℕ) : ℤ))| := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((hf_int k).norm) (intervalIntegrable_const) fun x hx => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
        have hx01 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        have h1x : |1 - x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have hmul : |x| ^ (k + 1) * |1 - x| ^ (n - 2) ≤ 1 := by
          have hxpow : |x| ^ (k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hx01
          have h1xpow : |1 - x| ^ (n - 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) h1x
          calc |x| ^ (k + 1) * |1 - x| ^ (n - 2) ≤ 1 * 1 :=
                mul_le_mul hxpow h1xpow (by positivity) zero_le_one
            _ = 1 := one_mul 1
        calc |degenCoeff lam k / ((k + 1 : ℝ) ^ (p + 1))| * (|x| ^ (k + 1) * |1 - x| ^ (n - 2))
            ≤ |degenCoeff lam k / ((k + 1 : ℝ) ^ (p + 1))| * 1 :=
              mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
          _ = |degenCoeff lam k / ((k + 1 : ℝ) ^ ((p + 1 : ℕ) : ℤ))| := by
              rw [mul_one, zpow_natCast]
      simpa using hle
    simp_rw [hcongr]
    rw [intervalIntegral_tsum_of_summable_integral_norm hf_int hf_sum, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hterm : ∫ x in (0 : ℝ)..1, f k x =
        degenCoeff lam k / ((k + 1 : ℝ) ^ (p + 1)) *
          ∫ x in (0 : ℝ)..1, x ^ (k + 1) * (1 - x) ^ (n - 2) := by
      rw [← intervalIntegral.integral_const_mul]
    rw [hterm, integral_pow_mul_one_sub_pow (k + 1) (n - 2)]
    have hprod : ∏ j ∈ Finset.range (n - 2 + 1), ((k + 1 : ℕ) + 1 + j : ℝ) =
        ∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j : ℝ) := by
      rw [show n - 2 + 1 = n - 1 by omega, ← Finset.Ico_add_one_right_eq_Icc,
        Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
      refine Finset.prod_congr rfl fun j _ => by push_cast; ring
    rw [hprod]
    have hden1 : (k + 1 : ℝ) ^ (p + 1) ≠ 0 := by positivity
    have hden2 : (∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
    field_simp [hden1, hden2]
  exact hrhs_int.symm.trans hlhs_int

/-- First equality of `(32)` (`main.tex:252`): multiplying `(31)` by `n - 1`. -/
theorem eq32_series_eq_polylogMoment_sum {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    {lam : ℝ} (hlam1 : -1 < lam) (hlam : lam ≠ 0) :
    ((n - 1).factorial : ℝ) *
        ∑' k : ℕ, degenCoeff lam k /
          ((k + 1 : ℝ) ^ (p + 1) * ∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j : ℝ)) =
      (n - 1 : ℝ) * ∑ j ∈ Finset.range (n - 1),
        (Nat.choose (n - 2) j : ℝ) * (-1 : ℝ) ^ j * polylogMoment lam (j + 1) (p + 1) := by
  have hfac : ((n - 1).factorial : ℝ) = (n - 1 : ℝ) * ((n - 2).factorial : ℝ) := by
    have hnat : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
      rw [show n - 2 + 1 = n - 1 by omega]
    have hreal : ((n - 1).factorial : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hreal
  rw [hfac, mul_assoc, eq31_series_eq_polylogMoment_sum hn hp hlam1 hlam]

/-- Second equality of `(32)` (`main.tex:252-253`): linking the moment combination to the
harmonic difference series. -/
theorem eq32_eq_harmonic_series {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    {lam : ℝ} (hlam1 : -1 < lam) (hlam : lam ≠ 0) :
    (n - 1 : ℝ) * ∑ j ∈ Finset.range (n - 1),
        (Nat.choose (n - 2) j : ℝ) * (-1 : ℝ) ^ j * polylogMoment lam (j + 1) (p + 1) =
      ∑' k : ℕ, degenHigherHarmonic (k + 1) p lam /
        ((Nat.choose (k + n) n : ℝ) * (k + 1 + n)) := by
  have hn1 : 1 ≤ n := by omega
  have h1 := eq32_series_eq_polylogMoment_sum hn hp hlam1 hlam
  have h2 := eq33_series_eq_choose hn1 hp hlam1 hlam
  have h3 := theorem_4 hn1 hp hlam1 hlam
  have hn_pos : (n : ℝ) ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have hnat : n.factorial = n * (n - 1).factorial := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
      rw [show n - 1 + 1 = n by omega]
    exact_mod_cast hnat
  have hlhs : (n : ℝ) *
      (((n - 1).factorial : ℝ) * ∑' k : ℕ, degenCoeff lam k /
        ((k + 1 : ℝ) ^ (p + 1) * ∏ j ∈ Finset.Icc 1 (n - 1), (k + 1 + j : ℝ))) =
      (n : ℝ) * ∑' k : ℕ, degenHigherHarmonic (k + 1) p lam /
        ((Nat.choose (k + n) n : ℝ) * (k + 1 + n)) := by
    rw [← mul_assoc, ← hfac, h2, ← h3, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    ring
  exact mul_left_cancel₀ hn_pos (by rw [← h1, hlhs])

/-! ### Shifted harmonic series and Theorem 5 (`eqs. (34)-(38)`) -/

private lemma ae_restrict_Ioc_mem_Ioo :
    ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1), x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have h1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
  filter_upwards [h1] with x hx1 hx
  exact ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩

private lemma intervalIntegrable_deriv_degenPolylog {p : ℕ} (hp : 1 ≤ p)
    {lam : ℝ} (hlam1 : -1 < lam) (hlam : lam ≠ 0) :
    IntervalIntegrable (deriv (degenPolylog (p + 1 : ℤ) lam)) volume 0 1 := by
  have hmeas : AEStronglyMeasurable (deriv (degenPolylog (p + 1 : ℤ) lam))
      (volume.restrict (Set.uIoc 0 1)) :=
    aestronglyMeasurable_deriv (degenPolylog (p + 1 : ℤ) lam) _
  rcases eq_or_lt_of_le hp with rfl | hp2
  · let M : ℝ := ∑' k : ℕ, |degenCoeff lam k / (k + 1 : ℝ)| * (1 / 2 : ℝ) ^ k
    have hM_sum : Summable fun k : ℕ => |degenCoeff lam k / (k + 1 : ℝ)| * (1 / 2 : ℝ) ^ k := by
      have h := summable_norm_degenPolylog hlam (1 : ℤ) (t := 1 / 2) (by norm_num)
      refine (h.mul_right 2).congr fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num,
        pow_succ, zpow_one]
      ring
    have hbound_int : IntervalIntegrable
        (fun x : ℝ => M + (2 / |lam|) * (1 + (1 - x) ^ lam)) volume 0 1 := by
      refine IntervalIntegrable.add intervalIntegrable_const ?_
      refine IntervalIntegrable.const_mul ?_ _
      refine IntervalIntegrable.add intervalIntegrable_const ?_
      have hr : IntervalIntegrable (fun x : ℝ => x ^ lam) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' hlam1
      simpa using (hr.comp_sub_left 1).symm
    refine hbound_int.mono_fun hmeas ?_
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_Ioc_mem_Ioo] with x hx
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have h1x : 0 ≤ (1 - x) ^ lam := Real.rpow_nonneg (by linarith [hx.2]) _
    have hM0 : 0 ≤ M := tsum_nonneg fun k => by positivity
    rw [Real.norm_eq_abs (M + _), abs_of_nonneg (by positivity)]
    have hd := hasDerivAt_degenPolylog hlam ((1 : ℕ) + 1 : ℤ) hx_abs
    by_cases hx_half : x ≤ 1 / 2
    · rw [hd.deriv]
      have hx_term : Summable fun k : ℕ => |degenCoeff lam k / (k + 1 : ℝ) * x ^ k| := by
        have h := summable_norm_degenPolylog hlam (1 : ℤ) hx_abs
        have hx0 : x ≠ 0 := hx.1.ne'
        refine (h.mul_right |x|⁻¹).congr fun k => ?_
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ, zpow_one]
        field_simp [hx0]
      have h1 : ‖∑' k : ℕ, degenCoeff lam k / ((k + 1 : ℝ) ^ ((1 + 1 : ℤ) - 1)) * x ^ k‖ ≤ M := by
        rw [Real.norm_eq_abs]
        calc |∑' k : ℕ, degenCoeff lam k / ((k + 1 : ℝ) ^ ((1 + 1 : ℤ) - 1)) * x ^ k|
            ≤ ∑' k : ℕ, |degenCoeff lam k / (k + 1 : ℝ) * x ^ k| := by
              have hx_norm : Summable fun k : ℕ =>
                  ‖degenCoeff lam k / ((k + 1 : ℝ) ^ ((1 + 1 : ℤ) - 1)) * x ^ k‖ := by
                simpa only [Real.norm_eq_abs, show (1 + 1 : ℤ) - 1 = 1 by ring, zpow_one]
                  using hx_term
              simpa only [Real.norm_eq_abs, show (1 + 1 : ℤ) - 1 = 1 by ring, zpow_one]
                using norm_tsum_le_tsum_norm hx_norm
          _ ≤ M := by
              refine hx_term.tsum_le_tsum (fun k => ?_) hM_sum
              rw [abs_mul, abs_pow, abs_of_pos hx.1]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx_half k) (abs_nonneg _)
      have hadd : 0 ≤ (2 / |lam|) * (1 + (1 - x) ^ lam) := by positivity
      linarith
    · have hhalf_lt : 1 / 2 < x := lt_of_not_ge hx_half
      have hd0 := hasDerivAt_degenPolylog_of_ne_zero hlam ((1 : ℕ) + 1 : ℤ) hx_abs hx.1.ne'
      rw [hd0.deriv, show ((1 : ℕ) + 1 : ℤ) - 1 = 1 by ring,
        degenPolylog_one_eq_neg_degenLog hlam hx_abs, degenLog_def]
      have hnorm : ‖(-(((1 - x) ^ lam - 1) / lam)) / x‖ ≤ (2 / |lam|) * (1 + (1 - x) ^ lam) := by
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_div, abs_of_pos hx.1]
        have htri : |(1 - x) ^ lam - 1| ≤ 1 + (1 - x) ^ lam := by
          calc |(1 - x) ^ lam - 1| ≤ |(1 - x) ^ lam| + |(-1 : ℝ)| := abs_add_le _ _
            _ = 1 + (1 - x) ^ lam := by rw [abs_of_nonneg h1x, abs_neg, abs_one]; ring
        have hmul : |(1 - x) ^ lam - 1| / |lam| / x ≤ (1 + (1 - x) ^ lam) / |lam| / (1 / 2) := by
          refine div_le_div₀ (by positivity) (div_le_div_of_nonneg_right htri (abs_nonneg _))
            (by norm_num) hhalf_lt.le
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
      linarith
  · have hp_lt : 1 - lam < (p : ℝ) := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp2
      linarith
    let M : ℝ := ∑' k : ℕ, |degenCoeff lam k / ((k + 1 : ℝ) ^ (p : ℤ))|
    have hM_sum : Summable fun k : ℕ => |degenCoeff lam k / ((k + 1 : ℝ) ^ (p : ℤ))| :=
      summable_degenPolylog_norm_Icc hlam hp_lt
    have hbound_int : IntervalIntegrable (fun _ : ℝ => M) volume 0 1 := intervalIntegrable_const
    refine hbound_int.mono_fun hmeas ?_
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_Ioc_mem_Ioo] with x hx
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hd := hasDerivAt_degenPolylog hlam (p + 1 : ℤ) hx_abs
    have hM0 : 0 ≤ M := tsum_nonneg fun _ => abs_nonneg _
    rw [hd.deriv, Real.norm_of_nonneg hM0]
    have hx_term : Summable fun k : ℕ => |degenCoeff lam k / ((k + 1 : ℝ) ^ (p : ℤ)) * x ^ k| := by
      refine hM_sum.of_nonneg_of_le (fun _ => abs_nonneg _) fun k => ?_
      rw [abs_mul, abs_pow, abs_of_pos hx.1]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
    rw [Real.norm_eq_abs]
    calc |∑' k : ℕ, degenCoeff lam k / ((k + 1 : ℝ) ^ ((p + 1 : ℤ) - 1)) * x ^ k|
        ≤ ∑' k : ℕ, |degenCoeff lam k / ((k + 1 : ℝ) ^ (p : ℤ)) * x ^ k| := by
          have hx_norm : Summable fun k : ℕ =>
              ‖degenCoeff lam k / ((k + 1 : ℝ) ^ ((p + 1 : ℤ) - 1)) * x ^ k‖ := by
            simpa only [Real.norm_eq_abs, add_sub_cancel_right] using hx_term
          simpa only [Real.norm_eq_abs, add_sub_cancel_right] using norm_tsum_le_tsum_norm hx_norm
      _ ≤ M := by
          refine hx_term.tsum_le_tsum (fun k => ?_) hM_sum
          rw [abs_mul, abs_pow, abs_of_pos hx.1]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)

private lemma intervalIntegral_deriv_degenPolylog_mul_geom {n m p : ℕ} (hnm : n < m)
    (hp : 1 ≤ p) {lam : ℝ} (hlam1 : -1 < lam) (hlam : lam ≠ 0) :
    ∫ x in (0 : ℝ)..1,
        deriv (degenPolylog (p + 1 : ℤ) lam) x * ∑ j ∈ Finset.Ico n m, x ^ j =
      (m - n : ℝ) * ∑' k : ℕ, degenHigherHarmonic (k + 1) p lam /
        ((n + k + 1 : ℝ) * (m + k + 1 : ℝ)) := by
  let f : ℕ → ℝ → ℝ := fun k x =>
    degenHigherHarmonic (k + 1) p lam * (x ^ (n + k) - x ^ (m + k))
  have hf_eq : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      deriv (degenPolylog (p + 1 : ℤ) lam) x * ∑ j ∈ Finset.Ico n m, x ^ j =
        ∑' k : ℕ, f k x := by
    filter_upwards [ae_restrict_Ioc_mem_Ioo] with x hx
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : x ≠ 1 := hx.2.ne
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    have hd := hasDerivAt_degenPolylog_of_ne_zero hlam (p + 1 : ℤ) hx_abs hx0
    rw [hd.deriv, add_sub_cancel_right, geom_sum_Ico' hx1 hnm.le]
    have hgf := degenPolylog_div_one_sub_eq_tsum hlam p hx_abs
    have hsum_gf : Summable fun k : ℕ => degenHigherHarmonic k p lam * x ^ k :=
      summable_degenHigherHarmonic_mul_pow hlam p hx_abs
    have hshift : degenPolylog (p : ℤ) lam x / (1 - x) =
        x * ∑' k : ℕ, degenHigherHarmonic (k + 1) p lam * x ^ k := by
      rw [hgf, hsum_gf.tsum_eq_zero_add, degenHigherHarmonic_zero, zero_mul, zero_add]
      have hsum_shift : Summable fun k : ℕ => degenHigherHarmonic (k + 1) p lam * x ^ k := by
        have h1 := (summable_nat_add_iff 1).mpr hsum_gf
        have hx0' : x ≠ 0 := hx0
        refine (h1.mul_right x⁻¹).congr fun k => ?_
        rw [pow_succ]
        field_simp [hx0']
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [pow_succ]
      ring
    have hdiv : degenPolylog (p : ℤ) lam x / x * ((x ^ n - x ^ m) / (1 - x)) =
        (x ^ n - x ^ m) * ∑' k : ℕ, degenHigherHarmonic (k + 1) p lam * x ^ k := by
      calc degenPolylog (p : ℤ) lam x / x * ((x ^ n - x ^ m) / (1 - x))
          = (degenPolylog (p : ℤ) lam x / (1 - x)) / x * (x ^ n - x ^ m) := by ring
        _ = (x * ∑' k : ℕ, degenHigherHarmonic (k + 1) p lam * x ^ k) / x * (x ^ n - x ^ m) := by
            rw [hshift]
        _ = (x ^ n - x ^ m) * ∑' k : ℕ, degenHigherHarmonic (k + 1) p lam * x ^ k := by
            field_simp [hx0]
    rw [hdiv, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [f, pow_add]
    ring
  have hf_int : ∀ k : ℕ, IntervalIntegrable (f k) volume 0 1 := fun k =>
    (continuous_const.mul
      ((continuous_pow (n + k)).sub (continuous_pow (m + k)))).intervalIntegrable 0 1
  have hf_sum : Summable fun k : ℕ => ∫ x in (0 : ℝ)..1, ‖f k x‖ := by
    obtain ⟨a, ha0, ha1, C, hC, hbd⟩ := degenHigherHarmonic_abs_le_rpow hlam hlam1
    have hbase : Summable fun k : ℕ => C * (m - n : ℝ) * ((k + 1 : ℝ) ^ (2 - a))⁻¹ := by
      have h := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 - a)
      refine ((h.comp_injective Nat.succ_injective).mul_left (C * (m - n : ℝ))).congr fun k => ?_
      simp [Nat.succ_eq_add_one]
    refine hbase.of_nonneg_of_le (fun k => intervalIntegral.integral_nonneg (by norm_num)
      fun _ _ => norm_nonneg _) fun k => ?_
    have hcongr : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ‖f k x‖ = |degenHigherHarmonic (k + 1) p lam| * (x ^ (n + k) - x ^ (m + k)) := by
      intro x hx
      have hpow : x ^ (m + k) ≤ x ^ (n + k) :=
        pow_le_pow_of_le_one hx.1 hx.2 (by omega)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hpow)]
    rw [intervalIntegral.integral_congr (fun x hx => hcongr x (by simpa using hx)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        ((continuous_pow (n + k)).intervalIntegrable 0 1)
        ((continuous_pow (m + k)).intervalIntegrable 0 1),
      integral_pow, integral_pow, one_pow, one_pow,
      zero_pow (by omega), zero_pow (by omega), sub_zero]
    have hdiff : 1 / ((n + k : ℝ) + 1) - 1 / ((m + k : ℝ) + 1) =
        (m - n : ℝ) / ((n + k + 1 : ℝ) * (m + k + 1 : ℝ)) := by
      have h1 : (n + k + 1 : ℝ) ≠ 0 := by positivity
      have h2 : (m + k + 1 : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    have hpow_le : (k + 1 : ℝ) ^ a / ((n + k + 1 : ℝ) * (m + k + 1 : ℝ)) ≤
        ((k + 1 : ℝ) ^ (2 - a))⁻¹ := by
      have hden : (k + 1 : ℝ) ^ 2 ≤ (n + k + 1 : ℝ) * (m + k + 1 : ℝ) := by
        have hkn : (k + 1 : ℝ) ≤ (n + k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hkm : (k + 1 : ℝ) ≤ (m + k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
        calc (k + 1 : ℝ) ^ 2 = (k + 1 : ℝ) * (k + 1 : ℝ) := by ring
          _ ≤ (n + k + 1 : ℝ) * (m + k + 1 : ℝ) :=
              mul_le_mul hkn hkm (by positivity) (by positivity)
      calc (k + 1 : ℝ) ^ a / ((n + k + 1 : ℝ) * (m + k + 1 : ℝ))
          ≤ (k + 1 : ℝ) ^ a / (k + 1 : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = ((k + 1 : ℝ) ^ (2 - a))⁻¹ := by
            rw [← Real.rpow_natCast (k + 1 : ℝ) 2, ← Real.rpow_sub (by positivity),
              ← Real.rpow_neg (by positivity)]
            ring_nf
    have hmn_pos : 0 ≤ (m - n : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hnm.le)
    calc |degenHigherHarmonic (k + 1) p lam| * (1 / ((n + k : ℕ) + 1) - 1 / ((m + k : ℕ) + 1))
        = |degenHigherHarmonic (k + 1) p lam| *
            ((m - n : ℝ) / ((n + k + 1 : ℝ) * (m + k + 1 : ℝ))) := by
          push_cast; rw [hdiff]
      _ ≤ (C * ((k + 1 : ℕ) : ℝ) ^ a) *
            ((m - n : ℝ) / ((n + k + 1 : ℝ) * (m + k + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_right (hbd p hp (k + 1)) (by positivity)
      _ = C * (m - n : ℝ) * ((k + 1 : ℝ) ^ a / ((n + k + 1 : ℝ) * (m + k + 1 : ℝ))) := by
          push_cast; ring
      _ ≤ C * (m - n : ℝ) * ((k + 1 : ℝ) ^ (2 - a))⁻¹ :=
          mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC.le hmn_pos)
  have hcongr_int : ∫ x in (0 : ℝ)..1,
        deriv (degenPolylog (p + 1 : ℤ) lam) x * ∑ j ∈ Finset.Ico n m, x ^ j =
      ∫ x in (0 : ℝ)..1, ∑' k : ℕ, f k x := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
    exact hf_eq
  rw [hcongr_int, intervalIntegral_tsum_of_summable_integral_norm hf_int hf_sum, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hterm : ∫ x in (0 : ℝ)..1, f k x =
      degenHigherHarmonic (k + 1) p lam *
        ((∫ x in (0 : ℝ)..1, x ^ (n + k)) - (∫ x in (0 : ℝ)..1, x ^ (m + k))) := by
    rw [← intervalIntegral.integral_sub ((continuous_pow (n + k)).intervalIntegrable 0 1)
      ((continuous_pow (m + k)).intervalIntegrable 0 1), ← intervalIntegral.integral_const_mul]
  rw [hterm, integral_pow, integral_pow, one_pow, one_pow,
    zero_pow (by omega), zero_pow (by omega), sub_zero]
  have h1 : (n + k + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (m + k + 1 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2]
  ring

/-- Shifted harmonic difference series (`eq. (36)`, `main.tex:285`): for `n < m`, `1 ≤ p`,
`-1 < lam`, `lam ≠ 0`,
$$\sum_{k=1}^\infty \frac{H_{k,\lambda}^{(p)}}{(n+k)(m+k)}
= \zeta_\lambda(p+1) - \frac{1}{m-n}\sum_{j=n}^{m-1} j\, I_\lambda(j, p+1).$$ -/
theorem shifted_harmonic_series {n m p : ℕ} (hnm : n < m) (hp : 1 ≤ p) {lam : ℝ}
    (hlam1 : -1 < lam) (hlam : lam ≠ 0) :
    ((∑' k : ℕ, degenHigherHarmonic (k + 1) p lam /
        (((n + k + 1 : ℝ) * (m + k + 1))) : ℝ) : ℂ) =
      degenZeta lam (p + 1 : ℕ) -
        ((1 : ℂ) / ((m - n : ℕ) : ℂ)) *
          ∑ j ∈ Finset.Ico n m, (j : ℂ) * (polylogMoment lam j (p + 1) : ℂ) := by
  have hk_lt : 1 - lam < ((p + 1 : ℕ) : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
    linarith
  let u : ℝ → ℝ := degenPolylog (p + 1 : ℤ) lam
  let u' : ℝ → ℝ := deriv u
  let v : ℝ → ℝ := fun x => ∑ j ∈ Finset.Ico n m, x ^ j
  let v' : ℝ → ℝ := fun x => ∑ j ∈ Finset.Ico n m, (j : ℝ) * x ^ (j - 1)
  have hu_cont : ContinuousOn u (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (continuousOn_degenPolylog_Icc hlam hk_lt).mono fun x hx =>
      ⟨by linarith [hx.1], hx.2⟩
  have hv_cont : ContinuousOn v (Set.uIcc (0 : ℝ) 1) :=
    (by fun_prop : Continuous v).continuousOn
  have hu : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' x) x := by
    intro x hx
    norm_num at hx
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    exact (hasDerivAt_degenPolylog hlam (p + 1 : ℤ) hx_abs).differentiableAt.hasDerivAt
  have hv : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' x) x := by
    intro x _
    exact HasDerivAt.fun_sum fun j _ => hasDerivAt_pow j x
  have hu_int : IntervalIntegrable u' volume 0 1 :=
    intervalIntegrable_deriv_degenPolylog hp hlam1 hlam
  have hv_int : IntervalIntegrable v' volume 0 1 :=
    (by fun_prop : Continuous v').intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu hv hu_int hv_int
  have hbound : u 1 * v 1 - u 0 * v 0 = (m - n : ℝ) * u 1 := by
    have hv1 : v 1 = (m - n : ℝ) := by
      simp [v, Finset.sum_const, Nat.card_Ico, Nat.cast_sub hnm.le]
    have hu0 : u 0 = 0 := degenPolylog_apply_zero (p + 1 : ℤ) lam
    rw [hv1, hu0, zero_mul, sub_zero, mul_comm]
  have huv' : ∫ x in (0 : ℝ)..1, u x * v' x =
      ∑ j ∈ Finset.Ico n m, (j : ℝ) * polylogMoment lam j (p + 1) := by
    have hcongr : ∀ x : ℝ, u x * v' x =
        ∑ j ∈ Finset.Ico n m, (j : ℝ) * (x ^ (j - 1) * degenPolylog ((p + 1 : ℕ) : ℤ) lam x) := by
      intro x
      simp only [v', u, Finset.mul_sum, Nat.cast_add, Nat.cast_one]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, polylogMoment_def]
    · intro j _
      exact (continuousOn_const.mul
        ((continuous_pow (j - 1)).continuousOn.mul hu_cont)).intervalIntegrable
  have hu'v := intervalIntegral_deriv_degenPolylog_mul_geom hnm hp hlam1 hlam
  have hreal : (m - n : ℝ) *
      ∑' k : ℕ, degenHigherHarmonic (k + 1) p lam / ((n + k + 1 : ℝ) * (m + k + 1 : ℝ)) =
      (m - n : ℝ) * degenPolylog (p + 1 : ℤ) lam 1 -
        ∑ j ∈ Finset.Ico n m, (j : ℝ) * polylogMoment lam j (p + 1) := by
    have hsum : (∫ x in (0 : ℝ)..1, u x * v' x) + (∫ x in (0 : ℝ)..1, u' x * v x) =
        u 1 * v 1 - u 0 * v 0 := by
      linarith [hibp]
    rw [huv', hu'v, hbound] at hsum
    change (m - n : ℝ) *
        ∑' k : ℕ, degenHigherHarmonic (k + 1) p lam / ((n + k + 1 : ℝ) * (m + k + 1 : ℝ)) =
      (m - n : ℝ) * degenPolylog (p + 1 : ℤ) lam 1 -
        ∑ j ∈ Finset.Ico n m, (j : ℝ) * polylogMoment lam j (p + 1)
    linarith
  have hmn_ne : (m - n : ℝ) ≠ 0 := by
    have : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hnm
    linarith
  have hreal_div :
      ∑' k : ℕ, degenHigherHarmonic (k + 1) p lam / ((n + k + 1 : ℝ) * (m + k + 1 : ℝ)) =
        degenPolylog (p + 1 : ℤ) lam 1 -
          (1 / (m - n : ℝ)) *
            ∑ j ∈ Finset.Ico n m, (j : ℝ) * polylogMoment lam j (p + 1) := by
    field_simp [hmn_ne]
    linarith [hreal]
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal_div
  rw [hcast]
  push_cast
  rw [show ((p : ℤ) + 1) = ((p + 1 : ℕ) : ℤ) by omega,
    degenPolylog_one_eq_degenZeta hlam hk_lt, Nat.cast_sub hnm.le]
  push_cast
  rfl

/-- First identity of **Theorem 5** (`eq. (37)`, `main.tex:301`):
$$\sum_{k=1}^\infty \frac{H_{k,\lambda}^{(p)}}{k(k+1)} = \zeta_\lambda(p+1).$$ -/
theorem theorem_5_one {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam1 : -1 < lam) (hlam : lam ≠ 0) :
    ((∑' k : ℕ, degenHigherHarmonic (k + 1) p lam /
        (((k + 1 : ℝ) * (k + 2))) : ℝ) : ℂ) =
      degenZeta lam (p + 1 : ℕ) := by
  have h := shifted_harmonic_series (n := 0) (m := 1) (by omega) hp hlam1 hlam
  rw [Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton] at h
  simpa only [Nat.cast_zero, zero_add, zero_mul, mul_zero, sub_zero, tsub_zero, Nat.cast_one,
    show ∀ k : ℕ, ((k : ℝ) + 1) * (1 + k + 1) = (k + 1 : ℝ) * (k + 2) by
      intro k; ring] using h

private lemma polylogMoment_one_one {lam : ℝ} (hlam1 : -1 < lam) (hlam : lam ≠ 0) :
    polylogMoment lam 1 1 = 1 / (lam + 1) := by
  rw [polylogMoment_def]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one]
  have hae : ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      degenPolylog 1 lam x = (1 - (1 - x) ^ lam) / lam := by
    rw [Set.uIoc_of_le zero_le_one]
    have h1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [h1] with x hx1 hx
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], lt_of_le_of_ne hx.2 hx1⟩
    rw [degenPolylog_one_eq_neg_degenLog hlam hx_abs, degenLog_def]
    ring
  have hr : IntervalIntegrable (fun x : ℝ => x ^ lam) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hlam1
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
      (by simpa using (hr.comp_sub_left 1).symm),
    intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ lam) 1, sub_zero, sub_self,
    integral_rpow (Or.inl hlam1)]
  have hlam_pos : 0 < lam + 1 := by linarith
  rw [Real.one_rpow, Real.zero_rpow hlam_pos.ne', sub_zero]
  field_simp [hlam, hlam_pos.ne']
  ring

private lemma polylogMoment_one_succ {q : ℕ} (hq : 1 ≤ q) {lam : ℝ}
    (hlam1 : -1 < lam) (hlam : lam ≠ 0) :
    polylogMoment lam 1 (q + 1) = degenPolylog (q + 1 : ℤ) lam 1 - polylogMoment lam 1 q := by
  have hk_lt : 1 - lam < ((q + 1 : ℕ) : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    linarith
  let u : ℝ → ℝ := degenPolylog (q + 1 : ℤ) lam
  let u' : ℝ → ℝ := deriv u
  have hu_cont : ContinuousOn u (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (continuousOn_degenPolylog_Icc hlam hk_lt).mono fun x hx =>
      ⟨by linarith [hx.1], hx.2⟩
  have hv_cont : ContinuousOn (fun x : ℝ => x) (Set.uIcc (0 : ℝ) 1) := continuousOn_id
  have hu : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' x) x := by
    intro x hx
    norm_num at hx
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    exact (hasDerivAt_degenPolylog hlam (q + 1 : ℤ) hx_abs).differentiableAt.hasDerivAt
  have hv : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (fun t : ℝ => t) 1 x := fun x _ => hasDerivAt_id x
  have hu_int : IntervalIntegrable u' volume 0 1 :=
    intervalIntegrable_deriv_degenPolylog hq hlam1 hlam
  have hv_int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu hv hu_int hv_int
  have hae : ∀ᵐ x : ℝ ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      u' x * x = degenPolylog (q : ℤ) lam x := by
    rw [Set.uIoc_of_le zero_le_one]
    have h1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
    filter_upwards [h1] with x hx1 hx
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], lt_of_le_of_ne hx.2 hx1⟩
    have hd := hasDerivAt_degenPolylog_of_ne_zero hlam (q + 1 : ℤ) hx_abs hx.1.ne'
    rw [show u' x = deriv u x from rfl, hd.deriv, add_sub_cancel_right]
    exact div_mul_cancel₀ _ hx.1.ne'
  have hint_eq : ∫ x in (0 : ℝ)..1, u' x * x = polylogMoment lam 1 q := by
    rw [intervalIntegral.integral_congr_ae hae, polylogMoment_def]
    simp only [Nat.sub_self, pow_zero, one_mul]
  have hlhs : ∫ x in (0 : ℝ)..1, u x * (1 : ℝ) = polylogMoment lam 1 (q + 1) := by
    rw [polylogMoment_def]
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one, Nat.cast_add, Nat.cast_one, u]
  have hbound : u 1 * 1 - u 0 * 0 = degenPolylog (q + 1 : ℤ) lam 1 := by
    simp [u]
  rw [hlhs, hint_eq, hbound] at hibp
  linarith

private lemma polylogMoment_one_add_one_eq {p : ℕ} (hp : 1 ≤ p) {lam : ℝ}
    (hlam1 : -1 < lam) (hlam : lam ≠ 0) :
    (polylogMoment lam 1 (p + 1) : ℂ) =
      (∑ k ∈ Finset.Icc 1 p, (-1 : ℂ) ^ (k - 1) * degenZeta lam (p + 2 - k : ℕ)) +
        (-1 : ℂ) ^ p / ((lam : ℂ) + 1) := by
  induction p with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hp) with rfl | hn
    · rw [polylogMoment_one_succ (by omega) hlam1 hlam, polylogMoment_one_one hlam1 hlam]
      have hk_lt : 1 - lam < ((2 : ℕ) : ℝ) := by norm_num; linarith
      have hz2 : (degenPolylog 2 lam 1 : ℂ) = degenZeta lam 2 := by
        simpa using degenPolylog_one_eq_degenZeta hlam hk_lt
      push_cast
      rw [hz2]
      simp
      ring
    · have ih' := ih (by omega)
      rw [polylogMoment_one_succ (by omega) hlam1 hlam]
      have hk_lt : 1 - lam < ((n + 2 : ℕ) : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        linarith
      push_cast
      rw [show ((n : ℤ) + 1 + 1) = ((n + 2 : ℕ) : ℤ) by omega,
        degenPolylog_one_eq_degenZeta hlam hk_lt, ih']
      have hsplit : ∑ k ∈ Finset.Icc 1 (n + 1),
          (-1 : ℂ) ^ (k - 1) * degenZeta lam (n + 1 + 2 - k : ℕ) =
          degenZeta lam (n + 2 : ℕ) +
            ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * degenZeta lam (n + 2 - k : ℕ) := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
          Nat.add_sub_cancel, Finset.sum_range_succ', add_comm, add_zero, tsub_self, pow_zero,
          one_mul, show n + 1 + 2 - 1 = n + 2 by omega]
        congr 1
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show 1 + (k + 1) - 1 = 1 + k by omega,
          show n + 1 + 2 - (1 + (k + 1)) = n + 2 - (1 + k) by omega, add_comm 1 k]
      rw [hsplit]
      have hneg : ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * degenZeta lam (n + 2 - k : ℕ) =
          -(∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) * degenZeta lam (n + 2 - k : ℕ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [show k = (k - 1) + 1 by omega, pow_succ]
        simp only [Nat.add_sub_cancel]
        ring
      rw [hneg, pow_succ]
      ring

/-- Second identity of **Theorem 5** (`eq. (38)`, `main.tex:305`):
$$\sum_{k=1}^\infty \frac{H_{k,\lambda}^{(p)}}{k(k+2)}
= \frac{1}{2}\left(\zeta_\lambda(p+1) + \sum_{k=2}^p (-1)^k \zeta_\lambda(p+2-k)
+ \frac{(-1)^{p+1}}{\lambda + 1}\right).$$ -/
theorem theorem_5_two {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam1 : -1 < lam) (hlam : lam ≠ 0) :
    ((∑' k : ℕ, degenHigherHarmonic (k + 1) p lam /
        (((k + 1 : ℝ) * (k + 3))) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (degenZeta lam (p + 1 : ℕ) +
        (∑ k ∈ Finset.Icc 2 p, (-1 : ℂ) ^ k * degenZeta lam (p + 2 - k : ℕ)) +
        (-1 : ℂ) ^ (p + 1) / ((lam : ℂ) + 1)) := by
  have h := shifted_harmonic_series (n := 0) (m := 2) (by omega) hp hlam1 hlam
  have hsum : ∑ j ∈ Finset.Ico (0 : ℕ) 2, (j : ℂ) * (polylogMoment lam j (p + 1) : ℂ) =
      (polylogMoment lam 1 (p + 1) : ℂ) := by
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
    simp
  have hlhs : ((∑' k : ℕ, degenHigherHarmonic (k + 1) p lam /
        (((k + 1 : ℝ) * (k + 3))) : ℝ) : ℂ) =
      degenZeta lam (p + 1 : ℕ) - (1 / 2 : ℂ) * (polylogMoment lam 1 (p + 1) : ℂ) := by
    rw [hsum] at h
    simpa only [Nat.cast_zero, zero_add, tsub_zero, Nat.cast_ofNat,
      show ∀ k : ℕ, ((k : ℝ) + 1) * (2 + k + 1) = (k + 1 : ℝ) * (k + 3) by
        intro k; ring] using h
  rw [hlhs, polylogMoment_one_add_one_eq hp hlam1 hlam]
  have hsplit : ∑ k ∈ Finset.Icc 1 p, (-1 : ℂ) ^ (k - 1) * degenZeta lam (p + 2 - k : ℕ) =
      degenZeta lam (p + 1 : ℕ) -
        ∑ k ∈ Finset.Icc 2 p, (-1 : ℂ) ^ k * degenZeta lam (p + 2 - k : ℕ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      Finset.Ico_add_one_right_eq_Icc]
    simp only [tsub_self, pow_zero, one_mul, show p + 2 - 1 = p + 1 by omega]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [show k = (k - 1) + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  rw [hsplit, pow_succ (-1 : ℂ) p]
  ring

/-! ### Convergence Errata Counterexamples at `lam = -2` -/

private lemma degenHigherHarmonic_one_neg_two (k : ℕ) :
    degenHigherHarmonic (k + 1) 1 (-2) = ((k + 1 : ℝ) * (k + 4)) / 4 := by
  induction k with
  | zero =>
    simp [degenHigherHarmonic_def]
  | succ k ih =>
    rw [degenHigherHarmonic_succ, ih, degenCoeff_neg_two]
    push_cast
    have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
    field_simp [hk2]
    ring

/-- Convergence erratum counterexample for **Theorem 4** (`main.tex:264`): even with
`(-2 : ℝ) ≠ 0`, `1 ≤ 1`, and `1 ≤ 1`, the LHS series of Theorem 4 diverges at `lam = -2`,
`n = 1`, `p = 1`. -/
theorem theorem_4_diverges_at_neg_two :
    (-2 : ℝ) ≠ 0 ∧ (1 : ℕ) ≤ 1 ∧
      ¬ Summable fun k : ℕ =>
        (1 : ℝ) * degenHigherHarmonic (k + 1) 1 (-2) /
          ((Nat.choose (k + 1) 1 : ℝ) * (k + 1 + 1)) := by
  refine ⟨by norm_num, le_rfl, fun hsum => ?_⟩
  have hlim := hsum.tendsto_atTop_zero
  have hge : ∀ k : ℕ, (1 / 4 : ℝ) ≤
      (1 : ℝ) * degenHigherHarmonic (k + 1) 1 (-2) /
        ((Nat.choose (k + 1) 1 : ℝ) * (k + 1 + 1)) := by
    intro k
    rw [degenHigherHarmonic_one_neg_two, Nat.choose_one_right]
    push_cast
    have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hk2 : (0 : ℝ) < (k + 1 + 1 : ℝ) := by positivity
    rw [le_div_iff₀ (mul_pos hk1 hk2)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h0 := ge_of_tendsto hlim (Eventually.of_forall hge)
  norm_num at h0

private lemma sum_inv_sqrt_le (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1), (Real.sqrt (l + 1 : ℝ))⁻¹ ≤ 2 * Real.sqrt (k + 1 : ℝ) := by
  have hstep : ∀ l : ℕ, (Real.sqrt (l + 1 : ℝ))⁻¹ ≤
      2 * Real.sqrt (l + 1 : ℝ) - 2 * Real.sqrt (l : ℝ) := by
    intro l
    have hl0 : 0 ≤ Real.sqrt (l : ℝ) := Real.sqrt_nonneg _
    have hl1 : 0 < Real.sqrt (l + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hle : Real.sqrt (l : ℝ) ≤ Real.sqrt (l + 1 : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    have hdiff : (Real.sqrt (l + 1 : ℝ) - Real.sqrt (l : ℝ)) *
        (Real.sqrt (l + 1 : ℝ) + Real.sqrt (l : ℝ)) = 1 := by
      have hsq1 : Real.sqrt (l + 1 : ℝ) ^ 2 = (l + 1 : ℝ) := Real.sq_sqrt (by positivity)
      have hsq0 : Real.sqrt (l : ℝ) ^ 2 = (l : ℝ) := Real.sq_sqrt (Nat.cast_nonneg l)
      nlinarith
    have hmul_le : 1 ≤ (2 * Real.sqrt (l + 1 : ℝ) - 2 * Real.sqrt (l : ℝ)) *
        Real.sqrt (l + 1 : ℝ) := by
      nlinarith
    exact (inv_le_iff_one_le_mul₀ hl1).mpr hmul_le
  calc ∑ l ∈ Finset.range (k + 1), (Real.sqrt (l + 1 : ℝ))⁻¹
      ≤ ∑ l ∈ Finset.range (k + 1), (2 * Real.sqrt (l + 1 : ℝ) - 2 * Real.sqrt (l : ℝ)) :=
        Finset.sum_le_sum fun l _ => hstep l
    _ = 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (0 : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          Finset.sum_range_sub (fun l : ℕ => 2 * Real.sqrt (l : ℝ)) (k + 1)
    _ = 2 * Real.sqrt (k + 1 : ℝ) := by simp

/-- Convergence erratum counterexample for **Theorem 5(2)** (`main.tex:305`): at `lam = -2`
(`lam ≠ 0`, `lam + 1 ≠ 0`) and `p = 3`, the LHS series of Theorem 5(2) converges (`Summable`),
whereas the `degenZeta (-2) 2` defining series appearing on the RHS diverges (`¬ Summable`). -/
theorem theorem_5_two_diverges_at_neg_two :
    (-2 : ℝ) ≠ 0 ∧ (-2 : ℝ) + 1 ≠ 0 ∧ (1 : ℕ) ≤ 3 ∧
      Summable (fun k : ℕ =>
        degenHigherHarmonic (k + 1) 3 (-2) / (((k + 1 : ℝ) * (k + 3)))) ∧
      ¬ Summable fun n : ℕ => (degenCoeff (-2) n : ℂ) / ((n + 1 : ℂ) ^ (2 : ℂ)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, degenZeta_diverges_at_neg_two.2.2⟩
  have hbase : Summable fun k : ℕ => 2 * ((k + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    refine ((h.comp_injective Nat.succ_injective).mul_left 2).congr fun k => ?_
    simp [Nat.succ_eq_add_one]
  refine hbase.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
  · have hsum_nn : 0 ≤ degenHigherHarmonic (k + 1) 3 (-2) := by
      rw [degenHigherHarmonic_def]
      refine Finset.sum_nonneg fun l _ => ?_
      rw [degenCoeff_neg_two]
      positivity
    positivity
  · have hharm_le : degenHigherHarmonic (k + 1) 3 (-2) ≤ 2 * Real.sqrt (k + 1 : ℝ) := by
      rw [degenHigherHarmonic_def]
      refine (Finset.sum_le_sum fun l _ => ?_).trans (sum_inv_sqrt_le k)
      rw [degenCoeff_neg_two]
      have hl1 : 0 < Real.sqrt (l + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsq : Real.sqrt (l + 1 : ℝ) ^ 2 = (l + 1 : ℝ) := Real.sq_sqrt (by positivity)
      have hpoly : ((l + 2 : ℝ)) ^ 2 ≤ 4 * (l + 1 : ℝ) ^ 3 := by
        have h1 : (l + 2 : ℝ) ^ 2 ≤ 4 * (l + 1 : ℝ) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) l]
        have h2 : (l + 1 : ℝ) ^ 2 ≤ (l + 1 : ℝ) ^ 3 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) l]
        linarith
      have hsqrt_le : (l + 2 : ℝ) ≤ 2 * (l + 1 : ℝ) * Real.sqrt (l + 1 : ℝ) := by
        have h1 : (l + 2 : ℝ) ^ 2 ≤ (2 * (l + 1 : ℝ) * Real.sqrt (l + 1 : ℝ)) ^ 2 := by
          calc (l + 2 : ℝ) ^ 2 ≤ 4 * (l + 1 : ℝ) ^ 3 := hpoly
            _ = 4 * (l + 1 : ℝ) ^ 2 * (l + 1 : ℝ) := by ring
            _ = 4 * (l + 1 : ℝ) ^ 2 * Real.sqrt (l + 1 : ℝ) ^ 2 := by rw [hsq]
            _ = (2 * (l + 1 : ℝ) * Real.sqrt (l + 1 : ℝ)) ^ 2 := by ring
        nlinarith [sq_nonneg ((2 * (l + 1 : ℝ) * Real.sqrt (l + 1 : ℝ)) - (l + 2 : ℝ))]
      have hden_pos : (0 : ℝ) < 2 * (l + 1 : ℝ) ^ 3 := by positivity
      rw [div_div, inv_eq_one_div, div_le_div_iff₀ hden_pos hl1, one_mul]
      calc (l + 1 : ℝ) * (l + 2 : ℝ) * Real.sqrt (l + 1 : ℝ)
          ≤ (l + 1 : ℝ) * (2 * (l + 1 : ℝ) * Real.sqrt (l + 1 : ℝ)) * Real.sqrt (l + 1 : ℝ) := by
            gcongr
        _ = 2 * (l + 1 : ℝ) ^ 2 * Real.sqrt (l + 1 : ℝ) ^ 2 := by ring
        _ = 2 * (l + 1 : ℝ) ^ 3 := by rw [hsq]; ring
    have hden : (k + 1 : ℝ) ^ 2 ≤ (k + 1 : ℝ) * (k + 3 : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc degenHigherHarmonic (k + 1) 3 (-2) / ((k + 1 : ℝ) * (k + 3 : ℝ))
        ≤ (2 * Real.sqrt (k + 1 : ℝ)) / ((k + 1 : ℝ) * (k + 3 : ℝ)) :=
          div_le_div_of_nonneg_right hharm_le (by positivity)
      _ ≤ (2 * Real.sqrt (k + 1 : ℝ)) / (k + 1 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 2 * ((k + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (k + 1 : ℝ) 2, mul_div_assoc,
            ← Real.rpow_sub (by positivity), ← Real.rpow_neg (by positivity)]
          ring_nf

/-- At `lam = -2` and `p = 2`, the LHS series of **Theorem 5(2)** (`main.tex:305`) itself
diverges, alongside the `degenZeta (-2) 2` defining series on the RHS. -/
theorem theorem_5_two_p2_diverges_at_neg_two :
    (-2 : ℝ) ≠ 0 ∧ (-2 : ℝ) + 1 ≠ 0 ∧ (1 : ℕ) ≤ 2 ∧
      ¬ Summable (fun k : ℕ =>
        degenHigherHarmonic (k + 1) 2 (-2) / (((k + 1 : ℝ) * (k + 3)))) ∧
      ¬ Summable fun n : ℕ => (degenCoeff (-2) n : ℂ) / ((n + 1 : ℂ) ^ (2 : ℂ)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun hsum => ?_, degenZeta_diverges_at_neg_two.2.2⟩
  have hharm_ge : ∀ k : ℕ, (k + 1 : ℝ) / 2 ≤ degenHigherHarmonic (k + 1) 2 (-2) := by
    intro k
    rw [degenHigherHarmonic_def]
    calc (k + 1 : ℝ) / 2 = ∑ _l ∈ Finset.range (k + 1), (1 / 2 : ℝ) := by simp; ring
      _ ≤ ∑ l ∈ Finset.range (k + 1), degenCoeff (-2) l / ((l + 1 : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [degenCoeff_neg_two]
          have hl1 : (0 : ℝ) < (l + 1 : ℝ) ^ 2 := by positivity
          rw [div_le_div_iff₀ (by norm_num) hl1]
          nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hinv : Summable fun k : ℕ => (k + 3 : ℝ)⁻¹ := by
    have hle : ∀ k : ℕ, (2 : ℝ)⁻¹ * (k + 3 : ℝ)⁻¹ ≤
        degenHigherHarmonic (k + 1) 2 (-2) / ((k + 1 : ℝ) * (k + 3 : ℝ)) := by
      intro k
      have hdiv : ((k + 1 : ℝ) / 2) / ((k + 1 : ℝ) * (k + 3 : ℝ)) ≤
          degenHigherHarmonic (k + 1) 2 (-2) / ((k + 1 : ℝ) * (k + 3 : ℝ)) :=
        div_le_div_of_nonneg_right (hharm_ge k) (by positivity)
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have heq : ((k + 1 : ℝ) / 2) / ((k + 1 : ℝ) * (k + 3 : ℝ)) = (2 : ℝ)⁻¹ * (k + 3 : ℝ)⁻¹ := by
        field_simp [hk1]
      linarith
    have hmul := Summable.of_nonneg_of_le (fun _ => by positivity) hle hsum
    simpa using hmul.mul_left 2
  have hdiv : ¬ Summable fun k : ℕ => (k + 3 : ℝ)⁻¹ := by
    intro hinv'
    have hinv'' : Summable fun k : ℕ => ((k + 3 : ℕ) : ℝ)⁻¹ := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using hinv'
    rw [summable_nat_add_iff (f := fun k : ℕ => (k : ℝ)⁻¹) 3] at hinv''
    exact Real.not_summable_natCast_inv hinv''
  exact hdiv hinv

end Papers.arxiv_2308_15013
