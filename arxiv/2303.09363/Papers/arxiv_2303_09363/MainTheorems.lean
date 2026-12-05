module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran and K Vishnu Namboothiri,
   "Some asymptotic formulae involving Cohen-Ramanujan expansions", arXiv:2303.09363 (v1),
   https://arxiv.org/abs/2303.09363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09363.CorrelationLemmas
public import Papers.arxiv_2303_09363.Expansions

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Main Asymptotic Formulae for Cohen–Ramanujan Expansions (`arXiv:2303.09363v1`)

Main asymptotic correlation theorems and shifted-function mean-value results for arithmetic
functions admitting absolutely convergent Cohen–Ramanujan expansions, formalizing Section 1 and
Section 3 of Arya Chandran and K Vishnu Namboothiri, *Some asymptotic formulae involving
Cohen-Ramanujan expansions* (`main.tex`, `arXiv:2303.09363v1`):

1. **Unshifted correlation asymptotic**: under the generalized-GCD and power-divisor summability
   condition, establishes summability of the diagonal series
   $\sum_r \widehat{f}(r)\widehat{g}(r)\Phi_s(r^s)$
   (`Papers.arxiv_2303_09363.summable_norm_mul_kleeTotient_of_unshifted_cond`,
   `Papers.arxiv_2303_09363.summable_mul_kleeTotient_of_unshifted_cond`), the mean-value limit
   (`Papers.arxiv_2303_09363.arithMeanValue_mul_of_cohenRamanujanExpansion`), the $o(N)$ error
   estimate (`Papers.arxiv_2303_09363.sum_Icc_mul_eq_mul_tsum_add_isLittleO`), and the
   asymptotic equivalence when the limiting mean value is nonzero
   (`Papers.arxiv_2303_09363.isEquivalent_sum_Icc_mul_of_ne_zero`).
2. **Shifted correlation asymptotic**: under the multiplicative-divisor summability condition,
   establishes summability of $\sum_r \widehat{f}(r)\widehat{g}(r) c_r^s(h)$
   (`Papers.arxiv_2303_09363.summable_norm_mul_cohenRamanujanSum_of_shifted_cond`,
   `Papers.arxiv_2303_09363.summable_mul_cohenRamanujanSum_of_shifted_cond`), the mean-value
   limit (`Papers.arxiv_2303_09363.arithMeanValue_mul_shift_of_cohenRamanujanExpansion`), the
   $o(N)$ error estimate
   (`Papers.arxiv_2303_09363.sum_Icc_mul_shift_eq_mul_tsum_add_isLittleO`), and the asymptotic
   equivalence when the limiting mean value is nonzero
   (`Papers.arxiv_2303_09363.isEquivalent_sum_Icc_mul_shift_of_ne_zero`).
3. **Shifted Cohen–Ramanujan mean values and candidate coefficients**: under
   $\sum_q \lVert \widehat{f}(q) \rVert \sigma_0(q) < \infty$, proves the mean-value formula
   $M(f_h c_r^s) = \widehat{f}(r) c_r^s(h)$
   (`Papers.arxiv_2303_09363.arithMeanValue_shift_mul_cohenRamanujanSum`), the normalized
   candidate-coefficient limit
   (`Papers.arxiv_2303_09363.arithMeanValue_shift_mul_cohenRamanujanSum_div_kleeTotient`),
   absolute convergence of the candidate expansion
   (`Papers.arxiv_2303_09363.summable_norm_shifted_candidate_expansion`,
   `Papers.arxiv_2303_09363.summable_shifted_candidate_expansion`), and a counterexample
   showing that the candidate expansion need not equal $f(n + h)$
   (`Papers.arxiv_2303_09363.exists_not_hasAbsConvCohenRamanujanExpansion_shift_candidate`).
4. **Unconditional non-vacuity witnesses**: constructs non-constant functions satisfying the full
   joint hypotheses and non-vanishing mean-value conditions of Theorems 1.1 and 1.2 for all
   `s ≥ 1` (`Papers.arxiv_2303_09363.witness_theo1_nonvacuous`,
   `Papers.arxiv_2303_09363.witness_con_sum_nonvacuous`).

## Main declarations

- `Papers.arxiv_2303_09363.summable_norm_mul_kleeTotient_of_unshifted_cond`,
  `Papers.arxiv_2303_09363.summable_mul_kleeTotient_of_unshifted_cond`,
  `Papers.arxiv_2303_09363.arithMeanValue_mul_of_cohenRamanujanExpansion`,
  `Papers.arxiv_2303_09363.sum_Icc_mul_eq_mul_tsum_add_isLittleO`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_mul_of_ne_zero`: unshifted product asymptotic.
- `Papers.arxiv_2303_09363.summable_norm_mul_cohenRamanujanSum_of_shifted_cond`,
  `Papers.arxiv_2303_09363.summable_mul_cohenRamanujanSum_of_shifted_cond`,
  `Papers.arxiv_2303_09363.arithMeanValue_mul_shift_of_cohenRamanujanExpansion`,
  `Papers.arxiv_2303_09363.sum_Icc_mul_shift_eq_mul_tsum_add_isLittleO`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_mul_shift_of_ne_zero`: shifted product
  asymptotic.
- `Papers.arxiv_2303_09363.arithMeanValue_shift_mul_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.arithMeanValue_shift_mul_cohenRamanujanSum_div_kleeTotient`,
  `Papers.arxiv_2303_09363.summable_norm_shifted_candidate_expansion`,
  `Papers.arxiv_2303_09363.summable_shifted_candidate_expansion`,
  `Papers.arxiv_2303_09363.exists_not_hasAbsConvCohenRamanujanExpansion_shift_candidate`:
  shifted mean values, absolute convergence of the candidate series, and counterexample to
  pointwise representation.
- `Papers.arxiv_2303_09363.witness_theo1_nonvacuous`,
  `Papers.arxiv_2303_09363.witness_con_sum_nonvacuous`: unconditional non-degenerate
  joint-hypothesis witnesses for Theorems 1.1 and 1.2.

## Source correspondence

- `main.tex`, Theorem 1.1 (`\label{theo1}`, lines 121–123; proof
  lines 361–408): `Papers.arxiv_2303_09363.summable_norm_mul_kleeTotient_of_unshifted_cond`,
  `Papers.arxiv_2303_09363.summable_mul_kleeTotient_of_unshifted_cond`,
  `Papers.arxiv_2303_09363.arithMeanValue_mul_of_cohenRamanujanExpansion`,
  `Papers.arxiv_2303_09363.sum_Icc_mul_eq_mul_tsum_add_isLittleO`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_mul_of_ne_zero`, and non-vacuity witness
  `Papers.arxiv_2303_09363.witness_theo1_nonvacuous`.
- `main.tex`, Theorem 1.2 (`\label{con-sum}`, lines 125–128; proof
  lines 412–448):
  `Papers.arxiv_2303_09363.summable_norm_mul_cohenRamanujanSum_of_shifted_cond`,
  `Papers.arxiv_2303_09363.summable_mul_cohenRamanujanSum_of_shifted_cond`,
  `Papers.arxiv_2303_09363.arithMeanValue_mul_shift_of_cohenRamanujanExpansion`,
  `Papers.arxiv_2303_09363.sum_Icc_mul_shift_eq_mul_tsum_add_isLittleO`,
  `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_mul_shift_of_ne_zero`, and non-vacuity witness
  `Papers.arxiv_2303_09363.witness_con_sum_nonvacuous`.
- `main.tex`, Theorem 1.3 (`\label{th:fhexpansion}`, lines 132–134;
  proof lines 564–593, repaired sound form):
  `Papers.arxiv_2303_09363.arithMeanValue_shift_mul_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.arithMeanValue_shift_mul_cohenRamanujanSum_div_kleeTotient`,
  `Papers.arxiv_2303_09363.summable_norm_shifted_candidate_expansion`,
  `Papers.arxiv_2303_09363.summable_shifted_candidate_expansion`,
  `Papers.arxiv_2303_09363.exists_not_hasAbsConvCohenRamanujanExpansion_shift_candidate`.

## Formalization Notes

- On line 122 of `main.tex` (`arXiv:2303.09363v1`, Theorem 1.1), the summability condition writes
  $\lvert \widehat{f}(k)\widehat{g}(k) \rvert$
  in place of $\lvert \widehat{f}(r)\widehat{g}(k) \rvert$ (while line 384 of the proof uses
  $\lvert \widehat{f}(r)\rvert \lvert \widehat{g}(k)\rvert$).
- On lines 132–134 and 564–593 of `main.tex` (`arXiv:2303.09363v1`,
  Theorem 1.3), the proof establishes the mean-value identity
  $M(f_h c_r^s) = \widehat{f}(r) c_r^s(h)$
  (`Papers.arxiv_2303_09363.arithMeanValue_shift_mul_cohenRamanujanSum`), the normalized quotient
  limit (`Papers.arxiv_2303_09363.arithMeanValue_shift_mul_cohenRamanujanSum_div_kleeTotient`),
  and absolute convergence of the resulting candidate series
  (`Papers.arxiv_2303_09363.summable_norm_shifted_candidate_expansion`). However, the candidate
  series need not equal $f(n + h)$: for any $s \ge 1$, taking $f(n) = c_3^s(n)$ and $h = 1$ yields
  a candidate series evaluating at $n = 1$ to $1 / (3^s - 1) > 0$, whereas
  $f(1 + 1) = c_3^s(2) = -1 < 0$
  (`Papers.arxiv_2303_09363.exists_not_hasAbsConvCohenRamanujanExpansion_shift_candidate`). On
  line 574 of the proof, $N c_r^s(h)$ also omits the factor $\widehat{f}(r)$ restored on line 581.
-/

public section

namespace Papers.arxiv_2303_09363

open Filter Finset PaperLib
open scoped Asymptotics Topology

/-! ### Private Interchange and Dominated-Convergence Helpers -/

section Helpers

private lemma hasSum_prod_mul_sum_Icc_cohenRamanujanSum {s : ℕ} (h : ℕ)
    {f fHat g gHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hg : HasAbsConvCohenRamanujanExpansion s g gHat) (N : ℕ) :
    HasSum (fun p : ℕ × ℕ ↦ (fHat p.1 * gHat p.2) *
        ∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s p.1 n * Complex.cohenRamanujanSum s p.2 (n + h))
      (∑ n ∈ Finset.Icc 1 N, f n * g (n + h)) := by
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      HasSum (fun p : ℕ × ℕ ↦ (fHat p.1 * gHat p.2) *
        (Complex.cohenRamanujanSum s p.1 n * Complex.cohenRamanujanSum s p.2 (n + h)))
        (f n * g (n + h)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := hn.1
    have hnh : 1 ≤ n + h := by omega
    have hprod : Summable (fun p : ℕ × ℕ ↦
        (fHat p.1 * Complex.cohenRamanujanSum s p.1 n) *
          (gHat p.2 * Complex.cohenRamanujanSum s p.2 (n + h))) :=
      summable_mul_of_summable_norm (hf.summable_norm hn1) (hg.summable_norm hnh)
    have hmul := (hf.hasSum hn1).mul (hg.hasSum hnh) hprod
    refine hmul.congr_fun fun p ↦ ?_
    rw [Nat.cast_add]
    ring
  refine (hasSum_sum hterm).congr_fun fun p ↦ ?_
  rw [Finset.mul_sum]

private lemma hasSum_shift_mul_sum_Icc_cohenRamanujanSum {s : ℕ} (h : ℕ)
    {f fHat : ℕ → ℂ} (hf : HasAbsConvCohenRamanujanExpansion s f fHat) (r N : ℕ) :
    HasSum (fun q : ℕ ↦ fHat q *
        ∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s q (n + h))
      (∑ n ∈ Finset.Icc 1 N, f (n + h) * Complex.cohenRamanujanSum s r n) := by
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      HasSum (fun q : ℕ ↦ fHat q *
        (Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s q (n + h)))
        (f (n + h) * Complex.cohenRamanujanSum s r n) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hnh : 1 ≤ n + h := by omega
    have hmul := (hf.hasSum hnh).mul_right (Complex.cohenRamanujanSum s r n)
    refine hmul.congr_fun fun q ↦ ?_
    rw [Nat.cast_add]
    ring
  refine (hasSum_sum hterm).congr_fun fun q ↦ ?_
  rw [Finset.mul_sum]

private lemma tendsto_inv_mul_sum_Icc_cohenRamanujanSum_mul_shift {s : ℕ} (hs : 1 ≤ s)
    (r k : ℕ) (h : ℤ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h))
      atTop (𝓝 (if r = k then Complex.cohenRamanujanSum s r h else 0)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · have hzero : (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s 0 n * Complex.cohenRamanujanSum s k (n + h)) = 0 := by
      ext N
      simp
    have hrhs : (if (0 : ℕ) = k then Complex.cohenRamanujanSum s 0 h else 0) = 0 := by
      split_ifs <;> simp
    rw [hzero, hrhs]
    exact tendsto_const_nhds
  rcases eq_or_ne k 0 with rfl | hk0
  · have hzero : (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s 0 (n + h)) = 0 := by
      ext N
      simp
    have hrhs : (if r = 0 then Complex.cohenRamanujanSum s r h else 0) = 0 := by
      split_ifs with h0
      · subst h0; simp
      · rfl
    rw [hzero, hrhs]
    exact tendsto_const_nhds
  have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  let C : ℝ := 3 * ((r ^ s * k ^ s : ℕ) : ℝ) * Real.log ((r ^ s * k ^ s : ℕ) : ℝ)
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hinv.mul_const C
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ hlim0
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : (N : ℂ)⁻¹ *
      (∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h)) -
      (if r = k then Complex.cohenRamanujanSum s r h else 0) =
      (N : ℂ)⁻¹ *
        ((∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s k (n + h)) -
          (if r = k then (N : ℂ) * Complex.cohenRamanujanSum s r h else 0)) := by
    split_ifs with hrk
    · rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul]
    · simp
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    (norm_sum_Icc_cohenRamanujanSum_mul_shift_sub_le hs hr hk h N) (by positivity)

private lemma arithMeanValue_mul_shift_of_bound {s : ℕ} (hs : 1 ≤ s) (h : ℕ)
    {f fHat g gHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hg : HasAbsConvCohenRamanujanExpansion s g gHat)
    (w : ℕ × ℕ → ℝ) (hw_nonneg : ∀ p : ℕ × ℕ, 0 ≤ w p) (hw_sum : Summable w)
    (hw_bound : ∀ N : ℕ, max h 1 ≤ N → ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      ‖(fHat p.1 * gHat p.2) * ∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s p.1 n * Complex.cohenRamanujanSum s p.2 (n + h)‖ ≤
        2 * (N : ℝ) * w p)
    (hw_diag : ∀ r : ℕ, 1 ≤ r →
      ‖fHat r * gHat r * Complex.cohenRamanujanSum s r h‖ ≤ w (r, r)) :
    ArithMeanValue (fun n ↦ f n * g (n + h))
      (∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r h) := by
  rw [arithMeanValue_iff]
  let F : ℕ → ℕ × ℕ → ℂ := fun N p ↦ (N : ℂ)⁻¹ * ((fHat p.1 * gHat p.2) *
    ∑ n ∈ Finset.Icc 1 N,
      Complex.cohenRamanujanSum s p.1 n * Complex.cohenRamanujanSum s p.2 (n + h))
  let G : ℕ × ℕ → ℂ := fun p ↦
    if p.1 = p.2 then fHat p.1 * gHat p.2 * Complex.cohenRamanujanSum s p.1 h else 0
  have havg_eq : ∀ N : ℕ,
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n * g (n + h) = ∑' p : ℕ × ℕ, F N p := fun N ↦ by
    exact ((hasSum_prod_mul_sum_Icc_cohenRamanujanSum h hf hg N).mul_left (N : ℂ)⁻¹).tsum_eq.symm
  have hpt : ∀ p : ℕ × ℕ, Tendsto (fun N ↦ F N p) atTop (𝓝 (G p)) := by
    intro p
    have ht := (tendsto_inv_mul_sum_Icc_cohenRamanujanSum_mul_shift hs p.1 p.2 (h : ℤ)).const_mul
      (fHat p.1 * gHat p.2)
    have hrhs : fHat p.1 * gHat p.2 *
        (if p.1 = p.2 then Complex.cohenRamanujanSum s p.1 (h : ℤ) else 0) = G p := by
      dsimp only [G]
      split_ifs with hp
      · rw [hp, mul_assoc]
      · simp
    rw [hrhs] at ht
    refine ht.congr fun N ↦ ?_
    dsimp only [F]
    ring
  have hbound : ∀ᶠ N in atTop, ∀ p : ℕ × ℕ, ‖F N p‖ ≤ 2 * w p := by
    filter_upwards [eventually_ge_atTop (max h 1)] with N hN p
    have hN1 : 1 ≤ N := le_trans (le_max_right h 1) hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    dsimp only [F]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    rcases eq_or_ne p.1 0 with hp1 | hp1
    · rw [hp1]
      simp only [Complex.cohenRamanujanSum_zero_right, zero_mul, Finset.sum_const_zero, mul_zero,
        norm_zero]
      exact mul_nonneg zero_le_two (hw_nonneg p)
    rcases eq_or_ne p.2 0 with hp2 | hp2
    · rw [hp2]
      simp only [Complex.cohenRamanujanSum_zero_right, mul_zero, Finset.sum_const_zero, norm_zero]
      exact mul_nonneg zero_le_two (hw_nonneg p)
    have hle := hw_bound N hN p (Nat.pos_of_ne_zero hp1) (Nat.pos_of_ne_zero hp2)
    calc
      (N : ℝ)⁻¹ * ‖(fHat p.1 * gHat p.2) * ∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s p.1 n * Complex.cohenRamanujanSum s p.2 (n + h)‖
        ≤ (N : ℝ)⁻¹ * (2 * (N : ℝ) * w p) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * w p := by field_simp [hN_pos.ne']
  have htannery := tendsto_tsum_of_dominated_convergence (hw_sum.mul_left 2) hpt hbound
  have hdiag_norm : Summable (fun r : ℕ ↦ ‖fHat r * gHat r * Complex.cohenRamanujanSum s r h‖) := by
    have hdiag : Summable (fun r : ℕ ↦ w (r, r)) :=
      hw_sum.comp_injective (i := fun r : ℕ ↦ (r, r)) fun _ _ heq ↦ (Prod.mk.inj heq).1
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hdiag
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [Complex.cohenRamanujanSum_zero_right, mul_zero, norm_zero]
      exact hw_nonneg (0, 0)
    · exact hw_diag r (Nat.pos_of_ne_zero hr0)
  have hdiag_tsum : ∑' p : ℕ × ℕ, G p =
      ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r h := by
    have hinj : Function.Injective (fun r : ℕ ↦ (r, r)) := fun _ _ heq ↦ (Prod.mk.inj heq).1
    have hsupp : ∀ p ∉ Set.range (fun r : ℕ ↦ (r, r)), G p = 0 := by
      intro p hp
      have hne : p.1 ≠ p.2 := fun heq ↦ hp ⟨p.1, Prod.ext rfl heq⟩
      exact ite_eq_right hne
    have hhas_comp : HasSum (G ∘ fun r : ℕ ↦ (r, r))
        (∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r h) :=
      hdiag_norm.of_norm.hasSum.congr_fun fun r ↦ by simp [G]
    exact ((hinj.hasSum_iff hsupp).mp hhas_comp).tsum_eq
  rw [hdiag_tsum] at htannery
  exact htannery.congr fun N ↦ (havg_eq N).symm

private lemma norm_mul_kleeTotient_le {s : ℕ} (hs : 1 ≤ s) (fHat gHat : ℕ → ℂ) (r : ℕ) :
    ‖fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)‖ ≤
      ‖fHat r * gHat r‖ * (Nat.genGcd s (r ^ s) (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [zero_pow (by omega), ArithmeticFunction.map_zero, Nat.cast_zero, mul_zero, norm_zero]
    positivity
  · have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have htau : (1 : ℝ) ≤ (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) := by
      exact_mod_cast ArithmeticFunction.powDivisorCount_pos hs (Nat.one_le_pow s r hr)
    have hphi : (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) ≤
        (Nat.genGcd s (r ^ s) (r ^ s) : ℝ) := by
      have hle := ArithmeticFunction.kleeTotient_le s (r ^ s)
      rw [Nat.genGcd_pow_eq_pow_gcd hs r r, Nat.gcd_self]
      exact_mod_cast hle
    rw [norm_mul, Complex.norm_natCast]
    calc
      ‖fHat r * gHat r‖ * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ)
        ≤ ‖fHat r * gHat r‖ * (Nat.genGcd s (r ^ s) (r ^ s) : ℝ) :=
          mul_le_mul_of_nonneg_left hphi (norm_nonneg _)
      _ ≤ ‖fHat r * gHat r‖ * (Nat.genGcd s (r ^ s) (r ^ s) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) :=
          le_mul_of_one_le_right (by positivity) htau
      _ ≤ ‖fHat r * gHat r‖ * (Nat.genGcd s (r ^ s) (r ^ s) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) :=
          le_mul_of_one_le_right (by positivity) htau

private lemma norm_mul_cohenRamanujanSum_le {s : ℕ} (hs : 1 ≤ s) (h : ℕ)
    (fHat gHat : ℕ → ℂ) (r : ℕ) :
    ‖fHat r * gHat r * Complex.cohenRamanujanSum s r h‖ ≤
      ‖fHat r‖ * ‖gHat r‖ * Real.sqrt ((r ^ s * r ^ s : ℕ) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [Complex.cohenRamanujanSum_zero_right, mul_zero, norm_zero]
    positivity
  · have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have htau : (1 : ℝ) ≤ (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) := by
      exact_mod_cast ArithmeticFunction.powDivisorCount_pos hs (Nat.one_le_pow s r hr)
    have hsqrt : Real.sqrt ((r ^ s * r ^ s : ℕ) : ℝ) = ((r ^ s : ℕ) : ℝ) := by
      have hsq : ((r ^ s * r ^ s : ℕ) : ℝ) = ((r ^ s : ℕ) : ℝ) ^ 2 := by push_cast; ring
      rw [hsq, Real.sqrt_sq (Nat.cast_nonneg _)]
    have hcr : ‖Complex.cohenRamanujanSum s r h‖ ≤ Real.sqrt ((r ^ s * r ^ s : ℕ) : ℝ) := by
      rw [hsqrt, Nat.cast_pow]
      exact Complex.norm_cohenRamanujanSum_le s r h
    rw [norm_mul, norm_mul]
    calc
      ‖fHat r‖ * ‖gHat r‖ * ‖Complex.cohenRamanujanSum s r h‖
        ≤ ‖fHat r‖ * ‖gHat r‖ * Real.sqrt ((r ^ s * r ^ s : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hcr (by positivity)
      _ ≤ ‖fHat r‖ * ‖gHat r‖ * Real.sqrt ((r ^ s * r ^ s : ℕ) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) :=
          le_mul_of_one_le_right (by positivity) htau
      _ ≤ ‖fHat r‖ * ‖gHat r‖ * Real.sqrt ((r ^ s * r ^ s : ℕ) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) :=
          le_mul_of_one_le_right (by positivity) htau

end Helpers

/-! ### Unshifted Product Correlation Asymptotic -/

section UnshiftedAsymptotic

/-- Diagonal absolute summability under the unshifted generalized-GCD and power-divisor
summability condition. -/
theorem summable_norm_mul_kleeTotient_of_unshifted_cond {s : ℕ} (hs : 1 ≤ s)
    {fHat gHat : ℕ → ℂ}
    (hcond : Summable (fun p : ℕ × ℕ ↦
      ‖fHat p.1 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ))) :
    Summable (fun r : ℕ ↦
      ‖fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)‖) := by
  let w : ℕ × ℕ → ℝ := fun p ↦
    ‖fHat p.1 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
      (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
      (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)
  have hdiag : Summable (fun r : ℕ ↦ w (r, r)) :=
    hcond.comp_injective fun _ _ heq ↦ (Prod.mk.inj heq).1
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun r ↦ norm_mul_kleeTotient_le hs fHat gHat r) hdiag

/-- Diagonal summability under the unshifted generalized-GCD and power-divisor summability
condition. -/
theorem summable_mul_kleeTotient_of_unshifted_cond {s : ℕ} (hs : 1 ≤ s)
    {fHat gHat : ℕ → ℂ}
    (hcond : Summable (fun p : ℕ × ℕ ↦
      ‖fHat p.1 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ))) :
    Summable (fun r : ℕ ↦
      fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) :=
  (summable_norm_mul_kleeTotient_of_unshifted_cond hs hcond).of_norm

/-- Unshifted product mean-value formula for functions with absolutely convergent Cohen–Ramanujan
expansions satisfying the generalized-GCD and power-divisor summability condition. -/
theorem arithMeanValue_mul_of_cohenRamanujanExpansion {s : ℕ} (hs : 1 ≤ s)
    {f fHat g gHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hg : HasAbsConvCohenRamanujanExpansion s g gHat)
    (hcond : Summable (fun p : ℕ × ℕ ↦
      ‖fHat p.1 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ))) :
    ArithMeanValue (fun n ↦ f n * g n)
      (∑' r : ℕ, fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) := by
  let w : ℕ × ℕ → ℝ := fun p ↦
    ‖fHat p.1 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
      (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
      (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)
  have hmain := arithMeanValue_mul_shift_of_bound hs 0 hf hg w
    (fun _ ↦ by positivity) hcond
    (fun N _ p hp1 hp2 ↦ by
      simp only [Nat.cast_zero, add_zero]
      rw [norm_mul]
      have hlem := abs_sum_Icc_cohenRamanujanSum_mul_le hs hp1 hp2 N
      have h1 : ‖fHat p.1 * gHat p.2‖ *
          ‖∑ n ∈ Finset.Icc 1 N,
            Complex.cohenRamanujanSum s p.1 n * Complex.cohenRamanujanSum s p.2 n‖ ≤
          (N : ℝ) * w p := by
        calc
          ‖fHat p.1 * gHat p.2‖ *
              ‖∑ n ∈ Finset.Icc 1 N,
                Complex.cohenRamanujanSum s p.1 n * Complex.cohenRamanujanSum s p.2 n‖
            ≤ ‖fHat p.1 * gHat p.2‖ * ((N : ℝ) *
                (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
                (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ) *
                (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ)) :=
              mul_le_mul_of_nonneg_left hlem (norm_nonneg _)
          _ = (N : ℝ) * w p := by dsimp [w]; ring
      calc
        ‖fHat p.1 * gHat p.2‖ *
            ‖∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s p.1 n * Complex.cohenRamanujanSum s p.2 n‖
          ≤ (N : ℝ) * w p := h1
        _ = 1 * ((N : ℝ) * w p) := (one_mul _).symm
        _ ≤ 2 * ((N : ℝ) * w p) :=
            mul_le_mul_of_nonneg_right one_le_two (mul_nonneg (Nat.cast_nonneg _) (by positivity))
        _ = 2 * (N : ℝ) * w p := (mul_assoc _ _ _).symm)
    (fun r _ ↦ by
      rw [Nat.cast_zero, Complex.cohenRamanujanSum_zero_arg]
      exact norm_mul_kleeTotient_le hs fHat gHat r)
  simpa only [add_zero, Nat.cast_zero, Complex.cohenRamanujanSum_zero_arg] using hmain

/-- Little-$o$ asymptotic error estimate for the unshifted product partial sums. -/
theorem sum_Icc_mul_eq_mul_tsum_add_isLittleO {s : ℕ} (hs : 1 ≤ s)
    {f fHat g gHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hg : HasAbsConvCohenRamanujanExpansion s g gHat)
    (hcond : Summable (fun p : ℕ × ℕ ↦
      ‖fHat p.1 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ))) :
    (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n * g n) -
      (N : ℂ) * ∑' r : ℕ, fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) =o[
        Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) :=
  (arithMeanValue_iff_isLittleO _ _).mp
    (arithMeanValue_mul_of_cohenRamanujanExpansion hs hf hg hcond)

/-- Asymptotic equivalence `∑_{n=1}^N f(n) g(n) ~ N ∑_r fHat(r) gHat(r) Φ_s(r^s)` when the
limiting mean value is nonzero. -/
theorem isEquivalent_sum_Icc_mul_of_ne_zero {s : ℕ} (hs : 1 ≤ s)
    {f fHat g gHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hg : HasAbsConvCohenRamanujanExpansion s g gHat)
    (hcond : Summable (fun p : ℕ × ℕ ↦
      ‖fHat p.1 * gHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)))
    (hL : (∑' r : ℕ, fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) ≠ 0) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n * g n) ~[Filter.atTop]
      (fun N : ℕ ↦
        (N : ℂ) * ∑' r : ℕ, fHat r * gHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) :=
  isEquivalent_of_arithMeanValue
    (arithMeanValue_mul_of_cohenRamanujanExpansion hs hf hg hcond) hL

end UnshiftedAsymptotic

/-! ### Shifted Product Correlation Asymptotic -/

section ShiftedAsymptotic

/-- Diagonal absolute summability under the shifted square-root and power-divisor summability
condition. -/
theorem summable_norm_mul_cohenRamanujanSum_of_shifted_cond {s : ℕ} (hs : 1 ≤ s) (h : ℕ)
    {fHat gHat : ℕ → ℂ}
    (hcond : Summable (fun p : ℕ × ℕ ↦
      ‖fHat p.1‖ * ‖gHat p.2‖ * Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ))) :
    Summable (fun r : ℕ ↦
      ‖fHat r * gHat r * Complex.cohenRamanujanSum s r h‖) := by
  let w : ℕ × ℕ → ℝ := fun p ↦
    ‖fHat p.1‖ * ‖gHat p.2‖ * Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) *
      (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
      (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)
  have hdiag : Summable (fun r : ℕ ↦ w (r, r)) :=
    hcond.comp_injective fun _ _ heq ↦ (Prod.mk.inj heq).1
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun r ↦ norm_mul_cohenRamanujanSum_le hs h fHat gHat r) hdiag

/-- Diagonal summability under the shifted square-root and power-divisor summability condition. -/
theorem summable_mul_cohenRamanujanSum_of_shifted_cond {s : ℕ} (hs : 1 ≤ s) (h : ℕ)
    {fHat gHat : ℕ → ℂ}
    (hcond : Summable (fun p : ℕ × ℕ ↦
      ‖fHat p.1‖ * ‖gHat p.2‖ * Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ))) :
    Summable (fun r : ℕ ↦
      fHat r * gHat r * Complex.cohenRamanujanSum s r h) :=
  (summable_norm_mul_cohenRamanujanSum_of_shifted_cond hs h hcond).of_norm

/-- Shifted product mean-value formula for functions with absolutely convergent Cohen–Ramanujan
expansions satisfying the square-root and power-divisor summability condition. -/
theorem arithMeanValue_mul_shift_of_cohenRamanujanExpansion {s : ℕ} (hs : 1 ≤ s) (h : ℕ)
    {f fHat g gHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hg : HasAbsConvCohenRamanujanExpansion s g gHat)
    (hcond : Summable (fun p : ℕ × ℕ ↦
      ‖fHat p.1‖ * ‖gHat p.2‖ * Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ))) :
    ArithMeanValue (fun n ↦ f n * g (n + h))
      (∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r h) := by
  let w : ℕ × ℕ → ℝ := fun p ↦
    ‖fHat p.1‖ * ‖gHat p.2‖ * Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) *
      (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
      (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)
  exact arithMeanValue_mul_shift_of_bound hs h hf hg w
    (fun _ ↦ by positivity) hcond
    (fun N hN p hp1 hp2 ↦ by
      have hN2 : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith
      have hNh2 : (N : ℝ) + (h : ℝ) ≤ 2 * (N : ℝ) := by
        exact_mod_cast (by have := le_trans (le_max_left h 1) hN; omega : N + h ≤ 2 * N)
      have hsqrt_le : Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ) + (h : ℝ)) ≤ 2 * (N : ℝ) := by
        calc
          Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ) + (h : ℝ))
            ≤ Real.sqrt (2 * (N : ℝ)) * Real.sqrt (2 * (N : ℝ)) :=
              mul_le_mul (Real.sqrt_le_sqrt hN2) (Real.sqrt_le_sqrt hNh2)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = 2 * (N : ℝ) := Real.mul_self_sqrt (by positivity)
      have hlem := norm_sum_Icc_cohenRamanujanSum_mul_shift_le hs hp1 hp2 N h
      rw [norm_mul, norm_mul]
      calc
        ‖fHat p.1‖ * ‖gHat p.2‖ *
            ‖∑ n ∈ Finset.Icc 1 N,
              Complex.cohenRamanujanSum s p.1 n * Complex.cohenRamanujanSum s p.2 (n + h)‖
          ≤ ‖fHat p.1‖ * ‖gHat p.2‖ *
              (Real.sqrt N * Real.sqrt (N + h) * Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) *
                (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
                (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) :=
            mul_le_mul_of_nonneg_left hlem (by positivity)
        _ = (Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ) + (h : ℝ))) * w p := by dsimp [w]; ring
        _ ≤ (2 * (N : ℝ)) * w p := mul_le_mul_of_nonneg_right hsqrt_le (by positivity))
    (fun r _ ↦ norm_mul_cohenRamanujanSum_le hs h fHat gHat r)

/-- Little-$o$ asymptotic error estimate for the shifted product partial sums. -/
theorem sum_Icc_mul_shift_eq_mul_tsum_add_isLittleO {s : ℕ} (hs : 1 ≤ s) (h : ℕ)
    {f fHat g gHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hg : HasAbsConvCohenRamanujanExpansion s g gHat)
    (hcond : Summable (fun p : ℕ × ℕ ↦
      ‖fHat p.1‖ * ‖gHat p.2‖ * Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ))) :
    (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f n * g (n + h)) -
      (N : ℂ) * ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r h) =o[Filter.atTop]
        (fun N : ℕ ↦ (N : ℝ)) :=
  (arithMeanValue_iff_isLittleO _ _).mp
    (arithMeanValue_mul_shift_of_cohenRamanujanExpansion hs h hf hg hcond)

/-- Asymptotic equivalence `∑_{n=1}^N f(n) g(n + h) ~ N ∑_r fHat(r) gHat(r) c_r^s(h)` when the
limiting mean value is nonzero. -/
theorem isEquivalent_sum_Icc_mul_shift_of_ne_zero {s : ℕ} (hs : 1 ≤ s) (h : ℕ)
    {f fHat g gHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hg : HasAbsConvCohenRamanujanExpansion s g gHat)
    (hcond : Summable (fun p : ℕ × ℕ ↦
      ‖fHat p.1‖ * ‖gHat p.2‖ * Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)))
    (hL : (∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r h) ≠ 0) :
    (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n * g (n + h)) ~[Filter.atTop]
      (fun N : ℕ ↦ (N : ℂ) * ∑' r : ℕ, fHat r * gHat r * Complex.cohenRamanujanSum s r h) :=
  isEquivalent_of_arithMeanValue
    (arithMeanValue_mul_shift_of_cohenRamanujanExpansion hs h hf hg hcond) hL

end ShiftedAsymptotic

/-! ### Shifted Mean Values, Candidate Coefficients, and Counterexample -/

section ShiftedMeanValues

/-- Mean-value orthogonality formula for a shifted function `n ↦ f (n + h)`: for `1 ≤ r`,
`M(n ↦ f (n + h) * c_r^s(n)) = fHat r * c_r^s(h)`. -/
theorem arithMeanValue_shift_mul_cohenRamanujanSum {s : ℕ} (hs : 1 ≤ s) (h : ℕ)
    {f fHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hcond : Summable (fun q : ℕ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)))
    {r : ℕ} (hr : 1 ≤ r) :
    ArithMeanValue (fun n ↦ f (n + h) * Complex.cohenRamanujanSum s r n)
      (fHat r * Complex.cohenRamanujanSum s r h) := by
  rw [arithMeanValue_iff]
  let F : ℕ → ℕ → ℂ := fun N q ↦ (N : ℂ)⁻¹ * (fHat q *
    ∑ n ∈ Finset.Icc 1 N,
      Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s q (n + h))
  let G : ℕ → ℂ := fun q ↦ if q = r then fHat r * Complex.cohenRamanujanSum s r h else 0
  have havg_eq : ∀ N : ℕ,
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (n + h) * Complex.cohenRamanujanSum s r n =
        ∑' q : ℕ, F N q := fun N ↦ by
    exact ((hasSum_shift_mul_sum_Icc_cohenRamanujanSum h hf r N).mul_left (N : ℂ)⁻¹).tsum_eq.symm
  have hpt : ∀ q : ℕ, Tendsto (fun N ↦ F N q) atTop (𝓝 (G q)) := fun q ↦ by
    have ht := (tendsto_inv_mul_sum_Icc_cohenRamanujanSum_mul_shift hs r q (h : ℤ)).const_mul
      (fHat q)
    have hrhs : fHat q * (if r = q then Complex.cohenRamanujanSum s r (h : ℤ) else 0) = G q := by
      dsimp only [G]
      split_ifs with h1 h2 h2
      · subst h1; rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    rw [hrhs] at ht
    refine ht.congr fun N ↦ ?_
    dsimp only [F]
    ring
  let K : ℝ := 2 * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ)
  have hbound : ∀ᶠ N in atTop, ∀ q : ℕ,
      ‖F N q‖ ≤ K * (‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max h 1)] with N hN q
    have hN1 : 1 ≤ N := le_trans (le_max_right h 1) hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hh : h ≤ N := le_trans (le_max_left h 1) hN
    dsimp only [F]
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul]
    rcases eq_or_ne q 0 with rfl | hq0
    · simp only [Complex.cohenRamanujanSum_zero_right, mul_zero, Finset.sum_const_zero, norm_zero]
      exact mul_nonneg (by positivity) (by positivity)
    · have hlem := norm_sum_Icc_cohenRamanujanSum_mul_shift_le_two_mul hs hr
        (Nat.pos_of_ne_zero hq0) hh
      calc
        (N : ℝ)⁻¹ * (‖fHat q‖ * ‖∑ n ∈ Finset.Icc 1 N,
            Complex.cohenRamanujanSum s r n * Complex.cohenRamanujanSum s q (n + h)‖)
          ≤ (N : ℝ)⁻¹ * (‖fHat q‖ * (2 * (N : ℝ) *
              (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
              (ArithmeticFunction.sigma 0 q : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlem (norm_nonneg _))
              (by positivity)
        _ = K * (‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)) := by
            dsimp [K]
            field_simp [hN_pos.ne']
  have htannery := tendsto_tsum_of_dominated_convergence (hcond.mul_left K) hpt hbound
  have htsum_eq : ∑' q : ℕ, G q = fHat r * Complex.cohenRamanujanSum s r h := tsum_ite_eq r _
  rw [htsum_eq] at htannery
  exact htannery.congr fun N ↦ (havg_eq N).symm

/-- Normalized candidate-coefficient limit for a shifted function: for `1 ≤ r`, dividing the
mean value of `f (n + h) * c_r^s(n)` by `Φ_s(r^s)` converges to `fHat r * c_r^s(h) / Φ_s(r^s)`.
-/
theorem arithMeanValue_shift_mul_cohenRamanujanSum_div_kleeTotient {s : ℕ} (hs : 1 ≤ s)
    (h : ℕ) {f fHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat)
    (hcond : Summable (fun q : ℕ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)))
    {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto (fun N : ℕ ↦
        ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (n + h) * Complex.cohenRamanujanSum s r n) /
          (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ))
      Filter.atTop
      (nhds (fHat r * Complex.cohenRamanujanSum s r h /
        (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ))) :=
  ((arithMeanValue_iff _ _).mp
    (arithMeanValue_shift_mul_cohenRamanujanSum hs h hf hcond hr)).div_const _

/-- Absolute convergence of the candidate Cohen–Ramanujan expansion for the shifted function at
every `n ≥ 1`. -/
theorem summable_norm_shifted_candidate_expansion {s : ℕ} (hs : 1 ≤ s) (h : ℕ)
    {fHat : ℕ → ℂ}
    (hcond : Summable (fun q : ℕ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun r : ℕ ↦
      ‖(if r = 0 then 0
        else fHat r * Complex.cohenRamanujanSum s r h /
          (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) *
        Complex.cohenRamanujanSum s r n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    (hcond.mul_left (n : ℝ))
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [↓reduceIte, zero_mul, norm_zero]
    positivity
  · have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hphi_pos : (0 : ℝ) < (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) :=
      Nat.cast_pos.mpr (ArithmeticFunction.kleeTotient_pos hs (Nat.one_le_pow s r hr))
    have hdiv_le : ‖Complex.cohenRamanujanSum s r h‖ /
        (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) ≤ 1 :=
      (div_le_one hphi_pos).mpr (Complex.norm_cohenRamanujanSum_le_kleeTotient s r h)
    have hn_ne : (n : ℤ) ≠ 0 := by omega
    have hcr_n : ‖Complex.cohenRamanujanSum s r n‖ ≤
        (n : ℝ) * (ArithmeticFunction.sigma 0 r : ℝ) := by
      simpa using Complex.norm_cohenRamanujanSum_le_natAbs_mul_sigma_zero s r hn_ne
    rw [ite_eq_right hr0, norm_mul, norm_div, norm_mul, Complex.norm_natCast]
    calc
      ‖fHat r‖ * ‖Complex.cohenRamanujanSum s r h‖ /
          (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
          ‖Complex.cohenRamanujanSum s r n‖
        = ‖fHat r‖ * (‖Complex.cohenRamanujanSum s r h‖ /
            (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ)) *
            ‖Complex.cohenRamanujanSum s r n‖ := by ring
      _ ≤ ‖fHat r‖ * 1 * ((n : ℝ) * (ArithmeticFunction.sigma 0 r : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)) hcr_n
            (norm_nonneg _) (by positivity)
      _ = (n : ℝ) * (‖fHat r‖ * (ArithmeticFunction.sigma 0 r : ℝ)) := by ring

/-- Summability of the candidate Cohen–Ramanujan expansion for the shifted function at every
`n ≥ 1`. -/
theorem summable_shifted_candidate_expansion {s : ℕ} (hs : 1 ≤ s) (h : ℕ)
    {fHat : ℕ → ℂ}
    (hcond : Summable (fun q : ℕ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun r : ℕ ↦
      (if r = 0 then 0
        else fHat r * Complex.cohenRamanujanSum s r h /
          (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) *
        Complex.cohenRamanujanSum s r n) :=
  (summable_norm_shifted_candidate_expansion hs h hcond hn).of_norm

/-- Counterexample showing that for every `s ≥ 1`, there exist `h ≥ 1` and a function `f`
satisfying all standing hypotheses whose candidate series fails to represent `f (n + h)`. -/
theorem exists_not_hasAbsConvCohenRamanujanExpansion_shift_candidate {s : ℕ} (hs : 1 ≤ s) :
    ∃ (h : ℕ) (f fHat : ℕ → ℂ), 1 ≤ h ∧
      HasAbsConvCohenRamanujanExpansion s f fHat ∧
      Summable (fun q : ℕ ↦ ‖fHat q‖ * (ArithmeticFunction.sigma 0 q : ℝ)) ∧
      ¬ HasAbsConvCohenRamanujanExpansion s (fun n ↦ f (n + h))
        (fun r ↦ if r = 0 then 0
          else fHat r * Complex.cohenRamanujanSum s r h /
            (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) := by
  let f : ℕ → ℂ := fun n ↦ Complex.cohenRamanujanSum s 3 n
  let fHat : ℕ → ℂ := fun r ↦ if r = 3 then 1 else 0
  refine ⟨1, f, fHat, le_rfl, ?_, ?_, ?_⟩
  · refine hasAbsConvCohenRamanujanExpansion_of_finset {3}
      (fun r hr ↦ by simp only [Finset.mem_singleton] at hr; simp [fHat, hr])
      fun n _ ↦ by simp [f, fHat]
  · refine summable_of_ne_finset_zero (s := {3}) fun q hq ↦ ?_
    simp only [Finset.mem_singleton] at hq
    simp [fHat, hq]
  · intro hbad
    have htsum := hbad.tsum_eq (n := 1) le_rfl
    have hsingle : (∑' r : ℕ,
        (if r = 0 then 0 else fHat r * Complex.cohenRamanujanSum s r (1 : ℕ) /
          (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) *
          Complex.cohenRamanujanSum s r (1 : ℕ)) =
        (Complex.cohenRamanujanSum s 3 1 /
          (ArithmeticFunction.kleeTotient s (3 ^ s) : ℂ)) *
          Complex.cohenRamanujanSum s 3 1 := by
      rw [tsum_eq_single 3]
      · simp [fHat]
      · intro r hr
        simp [fHat, hr]
    have h3s_ge : 3 ≤ 3 ^ s := by
      calc
        3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) hs
    have hndvd1 : ¬ ((3 ^ s : ℕ) : ℤ) ∣ (1 : ℤ) := by
      intro hdvd
      have h1 : 3 ^ s ∣ 1 := by exact_mod_cast hdvd
      have hle := Nat.le_of_dvd one_pos h1
      omega
    have hndvd2 : ¬ ((3 ^ s : ℕ) : ℤ) ∣ (2 : ℤ) := by
      intro hdvd
      have h1 : 3 ^ s ∣ 2 := by exact_mod_cast hdvd
      have hle := Nat.le_of_dvd (by decide) h1
      omega
    have hc1 : Complex.cohenRamanujanSum s 3 1 = -1 := by
      rw [Complex.cohenRamanujanSum_prime (by decide : Nat.Prime 3) 1, ite_eq_right hndvd1]
    have hc2 : Complex.cohenRamanujanSum s 3 2 = -1 := by
      rw [Complex.cohenRamanujanSum_prime (by decide : Nat.Prime 3) 2, ite_eq_right hndvd2]
    have hphi_pos : (0 : ℝ) < (ArithmeticFunction.kleeTotient s (3 ^ s) : ℝ) :=
      Nat.cast_pos.mpr (ArithmeticFunction.kleeTotient_pos hs (Nat.one_le_pow s 3 (by decide)))
    rw [htsum, hc1] at hsingle
    have hf2 : f (1 + 1) = -1 := by simpa [f] using hc2
    rw [hf2] at hsingle
    have hre := congrArg Complex.re hsingle
    have hlhs : (-1 : ℂ).re = -1 := by simp
    have hrhs : ((-1 : ℂ) / (ArithmeticFunction.kleeTotient s (3 ^ s) : ℂ) * (-1 : ℂ)).re =
        ((ArithmeticFunction.kleeTotient s (3 ^ s) : ℝ))⁻¹ := by
      rw [show (-1 : ℂ) / (ArithmeticFunction.kleeTotient s (3 ^ s) : ℂ) * (-1 : ℂ) =
          (((ArithmeticFunction.kleeTotient s (3 ^ s) : ℝ)⁻¹ : ℝ) : ℂ) by
        push_cast; ring]
      exact Complex.ofReal_re _
    rw [hlhs, hrhs] at hre
    have hinv_pos : 0 < ((ArithmeticFunction.kleeTotient s (3 ^ s) : ℝ))⁻¹ :=
      inv_pos.mpr hphi_pos
    linarith

end ShiftedMeanValues

/-! ### Unconditional Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma cohenRamanujanSum_two_one {s : ℕ} (hs : 1 ≤ s) :
    Complex.cohenRamanujanSum s 2 1 = -1 := by
  have hndvd : ¬ ((2 ^ s : ℕ) : ℤ) ∣ (1 : ℤ) := by
    intro hdvd
    have h1 : 2 ^ s ∣ 1 := by exact_mod_cast hdvd
    have hle := Nat.le_of_dvd one_pos h1
    have h2 : 2 ≤ 2 ^ s := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    omega
  rw [Complex.cohenRamanujanSum_prime (by decide : Nat.Prime 2) 1, ite_eq_right hndvd]

private lemma witness_two_expansion_and_nonconst {s : ℕ} (hs : 1 ≤ s) :
    let f : ℕ → ℂ := fun n ↦ Complex.cohenRamanujanSum s 2 n
    let fHat : ℕ → ℂ := fun r ↦ if r = 2 then 1 else 0
    HasAbsConvCohenRamanujanExpansion s f fHat ∧
      (∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ f n₁ ≠ f n₂) := by
  intro f fHat
  refine ⟨?_, ⟨1, 2 ^ s, le_rfl, Nat.one_le_pow s 2 (by decide), ?_⟩⟩
  · refine hasAbsConvCohenRamanujanExpansion_of_finset {2}
      (fun r hr ↦ by simp only [Finset.mem_singleton] at hr; simp [fHat, hr])
      fun n _ ↦ by simp [f, fHat]
  · have h1 : f 1 = -1 := cohenRamanujanSum_two_one hs
    have h2 : f (2 ^ s) = ((2 ^ s : ℕ) : ℂ) - 1 := by
      dsimp only [f]
      rw [Complex.cohenRamanujanSum_prime (by decide : Nat.Prime 2) ((2 ^ s : ℕ) : ℤ),
        ite_eq_left (dvd_refl _)]
    rw [h1, h2]
    intro heq
    have hzero : ((2 ^ s : ℕ) : ℂ) = 0 := by linear_combination -heq
    exact Nat.cast_ne_zero.mpr (pow_ne_zero s (by decide)) hzero

/-- Unconditional non-vacuity witness for the unshifted product asymptotic (Theorem 1.1,
`Papers.arxiv_2303_09363.isEquivalent_sum_Icc_mul_of_ne_zero`): for every `s ≥ 1`, taking
`f(n) = c_2^s(n)` and `g = f` satisfies `HasAbsConvCohenRamanujanExpansion`, the unshifted
generalized-GCD and power-divisor summability condition, non-vanishing of the limiting mean value
`Φ_s(2^s) ≠ 0`, and non-constancy on `n ≥ 1`. -/
theorem witness_theo1_nonvacuous {s : ℕ} (hs : 1 ≤ s) :
    let f : ℕ → ℂ := fun n ↦ Complex.cohenRamanujanSum s 2 n
    let fHat : ℕ → ℂ := fun r ↦ if r = 2 then 1 else 0
    HasAbsConvCohenRamanujanExpansion s f fHat ∧
      Summable (fun p : ℕ × ℕ ↦
        ‖fHat p.1 * fHat p.2‖ * (Nat.genGcd s (p.1 ^ s) (p.2 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) ∧
      (∑' r : ℕ, fHat r * fHat r * (ArithmeticFunction.kleeTotient s (r ^ s) : ℂ)) ≠ 0 ∧
      (∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ f n₁ ≠ f n₂) := by
  intro f fHat
  obtain ⟨hexp, hnonconst⟩ := witness_two_expansion_and_nonconst hs
  refine ⟨hexp, ?_, ?_, hnonconst⟩
  · refine summable_of_ne_finset_zero (s := {(2, 2)}) fun ⟨a, b⟩ hp ↦ ?_
    simp only [Finset.mem_singleton, Prod.mk.injEq, not_and] at hp
    rcases eq_or_ne a 2 with rfl | ha
    · simp [fHat, hp rfl]
    · simp [fHat, ha]
  · rw [tsum_eq_single 2 (fun r hr ↦ by simp [fHat, hr])]
    simp only [fHat, ↓reduceIte, one_mul]
    exact Nat.cast_ne_zero.mpr
      (ArithmeticFunction.kleeTotient_pos hs (Nat.one_le_pow s 2 (by decide))).ne'

/-- Unconditional non-vacuity witness for the shifted product asymptotic (Theorem 1.2,
`Papers.arxiv_2303_09363.isEquivalent_sum_Icc_mul_shift_of_ne_zero`): for every `s ≥ 1`, taking
`f(n) = c_2^s(n)`, `g = f`, and shift `h = 1` satisfies `HasAbsConvCohenRamanujanExpansion`, the
shifted square-root and power-divisor summability condition, non-vanishing of the limiting mean
value `c_2^s(1) = -1 ≠ 0`, and non-constancy on `n ≥ 1`. -/
theorem witness_con_sum_nonvacuous {s : ℕ} (hs : 1 ≤ s) :
    let f : ℕ → ℂ := fun n ↦ Complex.cohenRamanujanSum s 2 n
    let fHat : ℕ → ℂ := fun r ↦ if r = 2 then 1 else 0
    HasAbsConvCohenRamanujanExpansion s f fHat ∧
      Summable (fun p : ℕ × ℕ ↦
        ‖fHat p.1‖ * ‖fHat p.2‖ * Real.sqrt ((p.1 ^ s * p.2 ^ s : ℕ) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.1 ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (p.2 ^ s) : ℝ)) ∧
      (∑' r : ℕ, fHat r * fHat r * Complex.cohenRamanujanSum s r 1) ≠ 0 ∧
      (∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ f n₁ ≠ f n₂) := by
  intro f fHat
  obtain ⟨hexp, hnonconst⟩ := witness_two_expansion_and_nonconst hs
  refine ⟨hexp, ?_, ?_, hnonconst⟩
  · refine summable_of_ne_finset_zero (s := {(2, 2)}) fun ⟨a, b⟩ hp ↦ ?_
    simp only [Finset.mem_singleton, Prod.mk.injEq, not_and] at hp
    rcases eq_or_ne a 2 with rfl | ha
    · simp [fHat, hp rfl]
    · simp [fHat, ha]
  · rw [tsum_eq_single 2 (fun r hr ↦ by simp [fHat, hr])]
    simp only [fHat, ↓reduceIte, one_mul, cohenRamanujanSum_two_one hs]
    norm_num

end NonVacuityWitnesses

end Papers.arxiv_2303_09363
