module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, Junesang Choi, "Four types of
   variant Euler harmonic sums", arXiv:2301.06317, https://arxiv.org/abs/2301.06317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06317.GammaBinomDerivs
import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Formalization Counterexamples and Standing-Hypothesis Non-Vacuity

Formalizes genuine-carrier disproofs under all standing and local source hypotheses for the
six un-repaired source statements needing correction together with the omitted RHS
pole-singularity witness for `\ref{Cor2.6}` in Batir and Choi,
*Four types of variant Euler harmonic sums* (`arXiv:2301.06317v1`), plus non-vacuity witnesses
for the repaired standing hypotheses.

## Main declarations

* `Papers.arxiv_2301_06317.disproof_cor2_1`: disproves `\ref{Cor2.1}` (`\eqref{e:15}`) at
  $x = -3/2$, $m = 1$ (series diverges because $\mathrm{Re}(x) \le -m$).
* `Papers.arxiv_2301_06317.disproof_theorem2_5`: disproves `\ref{Theorem2.5}` (`\eqref{e:25}`)
  at $p = 1$, $x = -5/2$, $m = 1$ (series diverges because $\mathrm{Re}(x) \le -(m + 1)$).
* `Papers.arxiv_2301_06317.cor2_6_rhs_poles`: witnesses the genuine poles of
  $\Gamma(s + 1/2)$ and $\psi(s + 1/2)$ at $p = (1 - 2k)/2$ ($k \ge 1$) omitted from
  `\ref{Cor2.6}` (`\eqref{Cor26-eq}`).
* `Papers.arxiv_2301_06317.disproof_cor2_10`: disproves un-repaired `\ref{Cor2.10}`
  (`\eqref{Cr2-10-eq}`) at $p = 2$, $m = 0$ ($7/8 \ne 7/4$ from missing $1 / p^{m + 1}$).
* `Papers.arxiv_2301_06317.disproof_theorem2_11`: disproves un-repaired `\ref{Theorem2.11}`
  (`\eqref{Th211-eq}`) at $p = 1$, $m = 1$, $n = 0$ ($2 \ne -8 + 2(\zeta(2)+\zeta(3)+\zeta(4))$).
* `Papers.arxiv_2301_06317.disproof_cor2_12`: disproves un-repaired `\ref{Cor2.12}`
  (`\eqref{Cor2.12-eq}`) at $p = 1$, $m = 1$, $z = 1$.
* `Papers.arxiv_2301_06317.disproof_example4`, `Papers.arxiv_2301_06317.disproof_example4_pos`:
  disproves un-repaired `Example 4` (`\eqref{Cr2-10-eq-a}`) at $m = 0$ (both with $k - 1/2$ and
  with the literal $p = 1/2$ claim).
* `Papers.arxiv_2301_06317.nonvacuity_standing_hypotheses`,
  `Papers.arxiv_2301_06317.nonvacuity_cor2_6_hypotheses`,
  `Papers.arxiv_2301_06317.nonvacuity_example3_hypotheses`: non-vacuity witnesses on genuine
  non-degenerate domain points.

## Source correspondence

* `main.tex` (`arXiv:2301.06317v1`):
  - `\ref{Cor2.1}` (`\eqref{e:15}`, L345–351), `\ref{Theorem2.5}` (`\eqref{e:25}`, L840–845),
    `\ref{Cor2.6}` (`\eqref{Cor26-eq}`, L932–939), `\ref{Cor2.10}` (`\eqref{Cr2-10-eq}`,
    L1044–1055), `\ref{Theorem2.11}` (`\eqref{Th211-eq}`, L1077–1098), `\ref{Cor2.12}`
    (`\eqref{Cor2.12-eq}`, L1108–1133), `Example 4` (`\eqref{Cr2-10-eq-a}`, L1262–1272).

## Formalization notes

Each disproof and pole-singularity theorem here witnesses a compiled domain omission or
typographical discrepancy in `arXiv:2301.06317v1`; see `Papers/arxiv_2301_06317/README.md`
(`## Formalization Notes`) for details and sharp repairs.
-/

public section

namespace Papers.arxiv_2301_06317

noncomputable section

open Complex Filter Set Topology
open scoped Nat BigOperators

/-! ### Shared helpers for non-summability, non-pole checks, and zeta bounds -/

private theorem not_summable_ofReal_of_not_summable {f : ℕ → ℝ} (hf : ¬ Summable f) :
    ¬ Summable (fun k : ℕ ↦ (f k : ℂ)) := fun h ↦
  hf ((Complex.reCLM.summable h).congr fun k ↦ Complex.ofReal_re (f k))

private theorem not_tendsto_sum_of_not_summable_nonneg {f : ℕ → ℝ} (hf_nonneg : ∀ k, 0 ≤ f k)
    (hf_nsum : ¬ Summable f) :
    ¬ ∃ L : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (f k : ℂ)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hre : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) atTop (𝓝 L.re) :=
    ((Complex.continuous_re.tendsto L).comp hL).congr fun N ↦ by
      simp only [Function.comp_def, Complex.re_sum, Complex.ofReal_re]
  exact hf_nsum ((hasSum_iff_tendsto_nat_of_nonneg hf_nonneg L.re).mpr hre).summable

private theorem not_summable_one_div_nat_add_one :
    ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
  intro h
  have h1 : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) :=
    (summable_nat_add_iff 1).mp (h.congr fun k ↦ by push_cast; ring)
  exact Real.not_summable_one_div_natCast h1

private theorem harmonic_nonneg_real (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  rw [← Harmonic.genHarmonic_one n]
  exact Harmonic.genHarmonic_nonneg n 1

private theorem pos_nat_add_nat_ne_zero (c : ℕ) (hc : 1 ≤ c) (k : ℕ) :
    (c : ℂ) + (k : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem pos_nat_ne_neg_nat (c : ℕ) (hc : 1 ≤ c) (k : ℕ) : (c : ℂ) ≠ -(k : ℂ) := by
  intro h
  exact pos_nat_add_nat_ne_zero c hc k (by linear_combination h)

private theorem half_sub_nat_ne_neg_nat (c : ℝ) (hc : c = -3 / 2 ∨ c = -5 / 2) (k : ℕ) :
    (c : ℂ) + 1 ≠ -(k : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.neg_re,
    Complex.natCast_re] at hre
  rcases hc with rfl | rfl
  · have : (1 : ℤ) = 2 * (k : ℤ) := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
    omega
  · have : (3 : ℤ) = 2 * (k : ℤ) := by exact_mod_cast (by linarith : (3 : ℝ) = 2 * (k : ℝ))
    omega

private theorem iteratedDeriv_gammaChoose_zero_right_eq_zero {r : ℕ} (hr : 1 ≤ r) :
    iteratedDeriv r (fun t : ℂ ↦ Complex.gammaChoose t 0) 0 = 0 := by
  have hev : (fun t : ℂ ↦ Complex.gammaChoose t 0) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    refine Complex.gammaChoose_zero_right (Complex.Gamma_ne_zero fun k hk ↦ ?_)
    have h1 : ‖t‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using ht
    have hre1 : -(1 / 2 : ℝ) < t.re :=
      by linarith [(abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm t) h1)).1]
    have hre2 := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre2
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hev.iteratedDeriv_eq r, iteratedDeriv_const]
  simp [Nat.pos_iff_ne_zero.mp hr]

/-! ### 1. Disproof of Corollary `\ref{Cor2.1}` (`\eqref{e:15}`) at $x = -3/2$, $m = 1$ -/

private theorem cor2_1_counterexample_term (k : ℕ) :
    (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ 1 * Complex.gammaChoose ((-3 / 2 : ℝ) : ℂ) ((k : ℂ) + 1) =
      -((∏ j ∈ Finset.range (k + 1), (1 + (1 / 2 : ℝ) / ((j : ℝ) + 1))) /
        ((k : ℝ) + 1) : ℝ) := by
  have hx_ne := half_sub_nat_ne_neg_nat (-3 / 2) (Or.inl rfl)
  have hk_cast : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [pow_one, hk_cast, gammaChoose_natCast_right _ (k + 1) hx_ne,
    descPochhammer_eval_div_factorial_eq_prod]
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hprod_cast :
      (∏ j ∈ Finset.range (k + 1), (1 - (((-3 / 2 : ℝ) : ℂ) + 1) / ((j : ℂ) + 1))) =
        ((∏ j ∈ Finset.range (k + 1), (1 + (1 / 2 : ℝ) / ((j : ℝ) + 1)) : ℝ) : ℂ) := by
    push_cast
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hprod_cast]
  calc (-1 : ℂ) ^ k / ((k + 1 : ℕ) : ℂ) *
        ((-1 : ℂ) ^ (k + 1) *
          ((∏ j ∈ Finset.range (k + 1), (1 + (1 / 2 : ℝ) / ((j : ℝ) + 1)) : ℝ) : ℂ))
      = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (k + 1)) *
          (((∏ j ∈ Finset.range (k + 1), (1 + (1 / 2 : ℝ) / ((j : ℝ) + 1)) : ℝ) : ℂ) /
            (((k : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; ring
    _ = -((∏ j ∈ Finset.range (k + 1), (1 + (1 / 2 : ℝ) / ((j : ℝ) + 1))) /
          ((k : ℝ) + 1) : ℝ) := by rw [hsign, Complex.ofReal_div]; ring

/-- Disproof of un-repaired Corollary `\ref{Cor2.1}` (`\eqref{e:15}`) at $x = -3/2$, $m = 1$:
all source hypotheses ($x \in \mathbb{R} \setminus \mathbb{Z}_{\le -1}$, $m \ge 1$) hold, yet the
series is not summable (all terms are negative and bounded above by $-1/(k + 1)$). -/
theorem disproof_cor2_1 :
    (∀ k : ℕ, ((-3 / 2 : ℝ) : ℂ) + 1 ≠ -(k : ℂ)) ∧
      ¬ Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ 1 *
        Complex.gammaChoose ((-3 / 2 : ℝ) : ℂ) ((k : ℂ) + 1)) ∧
      ¬ ∃ L : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ 1 *
          Complex.gammaChoose ((-3 / 2 : ℝ) : ℂ) ((k : ℂ) + 1))
        atTop (𝓝 L) := by
  have hx_ne := half_sub_nat_ne_neg_nat (-3 / 2) (Or.inl rfl)
  let g : ℕ → ℝ := fun k ↦
    (∏ j ∈ Finset.range (k + 1), (1 + (1 / 2 : ℝ) / ((j : ℝ) + 1))) / ((k : ℝ) + 1)
  have hg_ge : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ≤ g k := fun k ↦ by
    have h1 : (1 : ℝ) ≤ ∏ j ∈ Finset.range (k + 1), (1 + (1 / 2 : ℝ) / ((j : ℝ) + 1)) := by
      simpa using Finset.prod_le_prod₀ (f := fun _ ↦ (1 : ℝ)) (s := Finset.range (k + 1))
        (fun _ _ ↦ zero_le_one) fun j _ ↦ by
          have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) / ((j : ℝ) + 1) := by positivity
          linarith
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hg_nsum : ¬ Summable g := fun hs ↦
    not_summable_one_div_nat_add_one
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hg_ge hs)
  have hterm : (fun k : ℕ ↦ (-1 : ℂ) ^ k / ((k : ℂ) + 1) ^ 1 *
      Complex.gammaChoose ((-3 / 2 : ℝ) : ℂ) ((k : ℂ) + 1)) = fun k ↦ -(g k : ℂ) :=
    funext cor2_1_counterexample_term
  refine ⟨hx_ne, ?_, ?_⟩
  · rw [hterm]
    exact fun h ↦ not_summable_ofReal_of_not_summable hg_nsum (by simpa using h.neg)
  · rw [hterm]
    rintro ⟨L, hL⟩
    have hL' : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (g k : ℂ)) atTop (𝓝 (-L)) :=
      hL.neg.congr fun N ↦ by simp [Finset.sum_neg_distrib]
    exact not_tendsto_sum_of_not_summable_nonneg (fun k ↦ by dsimp [g]; positivity) hg_nsum
      ⟨-L, hL'⟩

/-! ### 2. Disproof of Theorem `\ref{Theorem2.5}` (`\eqref{e:25}`) at $p = 1$, $x = -5/2$ -/

private theorem theorem2_5_counterexample_term (k : ℕ) :
    (-1 : ℂ) ^ k / ((1 : ℂ) + (k : ℂ)) ^ (1 + 1) * Complex.gammaChoose (-5 / 2 : ℂ) (k : ℂ) =
      ((∏ j ∈ Finset.range k, (1 + (3 / 2 : ℝ) / ((j : ℝ) + 1))) / ((k : ℝ) + 1) ^ 2 : ℝ) := by
  have hx_ne : ∀ m : ℕ, (-5 / 2 : ℂ) + 1 ≠ -(m : ℂ) := by
    simpa using half_sub_nat_ne_neg_nat (-5 / 2) (Or.inr rfl)
  rw [gammaChoose_natCast_right _ k hx_ne, descPochhammer_eval_div_factorial_eq_prod]
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hprod_cast :
      (∏ j ∈ Finset.range k, (1 - ((-5 / 2 : ℂ) + 1) / ((j : ℂ) + 1))) =
        ((∏ j ∈ Finset.range k, (1 + (3 / 2 : ℝ) / ((j : ℝ) + 1)) : ℝ) : ℂ) := by
    push_cast
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hprod_cast]
  calc (-1 : ℂ) ^ k / ((1 : ℂ) + (k : ℂ)) ^ (1 + 1) *
        ((-1 : ℂ) ^ k *
          ((∏ j ∈ Finset.range k, (1 + (3 / 2 : ℝ) / ((j : ℝ) + 1)) : ℝ) : ℂ))
      = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
          (((∏ j ∈ Finset.range k, (1 + (3 / 2 : ℝ) / ((j : ℝ) + 1)) : ℝ) : ℂ) /
            ((((k : ℝ) + 1) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    _ = ((∏ j ∈ Finset.range k, (1 + (3 / 2 : ℝ) / ((j : ℝ) + 1))) /
          ((k : ℝ) + 1) ^ 2 : ℝ) := by rw [hsign, Complex.ofReal_div]; ring

/-- Disproof of un-repaired Theorem `\ref{Theorem2.5}` (`\eqref{e:25}`) at $p = 1$, $x = -5/2$,
$m = 1$: all source hypotheses hold, yet every term is $\ge 1 / (k + 1)$ so the series diverges. -/
theorem disproof_theorem2_5 :
    (∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0) ∧
      (∀ k : ℕ, (-5 / 2 : ℂ) + 1 ≠ -(k : ℂ)) ∧
      ¬ Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k / ((1 : ℂ) + (k : ℂ)) ^ (1 + 1) *
        Complex.gammaChoose (-5 / 2 : ℂ) (k : ℂ)) ∧
      ¬ ∃ L : ℂ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ k / ((1 : ℂ) + (k : ℂ)) ^ (1 + 1) *
          Complex.gammaChoose (-5 / 2 : ℂ) (k : ℂ))
        atTop (𝓝 L) := by
  have hp_ne : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := by
    simpa using pos_nat_add_nat_ne_zero 1 le_rfl
  have hx_ne : ∀ k : ℕ, (-5 / 2 : ℂ) + 1 ≠ -(k : ℂ) := by
    simpa using half_sub_nat_ne_neg_nat (-5 / 2) (Or.inr rfl)
  let g : ℕ → ℝ := fun k ↦
    (∏ j ∈ Finset.range k, (1 + (3 / 2 : ℝ) / ((j : ℝ) + 1))) / ((k : ℝ) + 1) ^ 2
  have hprod_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤
      ∏ j ∈ Finset.range k, (1 + (3 / 2 : ℝ) / ((j : ℝ) + 1)) := by
    intro k
    have htel : ∏ j ∈ Finset.range k, (((j : ℝ) + 2) / ((j : ℝ) + 1)) = (k : ℝ) + 1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ih]
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hk]; push_cast; ring
    have h1 : ∏ j ∈ Finset.range k, (((j : ℝ) + 2) / ((j : ℝ) + 1)) ≤
        ∏ j ∈ Finset.range k, (1 + (3 / 2 : ℝ) / ((j : ℝ) + 1)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hj]
      have heq : (1 + (3 / 2 : ℝ) / ((j : ℝ) + 1)) * ((j : ℝ) + 1) = (j : ℝ) + 5 / 2 := by
        field_simp [hj.ne']; ring
      linarith
    linarith
  have hg_ge : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ≤ g k := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc (1 : ℝ) / ((k : ℝ) + 1) = ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2 := by
          field_simp [hk.ne']
      _ ≤ g k := div_le_div_of_nonneg_right (hprod_ge k) (by positivity)
  have hg_nsum : ¬ Summable g := fun hs ↦
    not_summable_one_div_nat_add_one
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hg_ge hs)
  have hterm : (fun k : ℕ ↦ (-1 : ℂ) ^ k / ((1 : ℂ) + (k : ℂ)) ^ (1 + 1) *
      Complex.gammaChoose (-5 / 2 : ℂ) (k : ℂ)) = fun k ↦ (g k : ℂ) :=
    funext theorem2_5_counterexample_term
  refine ⟨hp_ne, hx_ne, ?_, ?_⟩
  · rw [hterm]; exact not_summable_ofReal_of_not_summable hg_nsum
  · rw [hterm]
    exact not_tendsto_sum_of_not_summable_nonneg (fun k ↦ by dsimp [g]; positivity) hg_nsum

/-! ### 3. Omitted RHS pole singularities in Corollary `\ref{Cor2.6}` (`\eqref{Cor26-eq}`) -/

private theorem tendsto_norm_pole_atTop {f : ℂ → ℂ} {p a c : ℂ} (hp : p + 1 / 2 = a)
    (hc : c ≠ 0) (hres : Tendsto (fun w : ℂ ↦ (w - a) * f w) (𝓝[≠] a) (𝓝 c)) :
    Tendsto (fun s : ℂ ↦ ‖f (s + 1 / 2)‖) (𝓝[≠] p) atTop := by
  have hmap : Tendsto (fun s : ℂ ↦ s + 1 / 2) (𝓝[≠] p) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun s : ℂ ↦ s + 1 / 2) p := continuousAt_id.add continuousAt_const
      have h1 : Tendsto (fun s : ℂ ↦ s + 1 / 2) (𝓝[≠] p) (𝓝 (p + 1 / 2)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hp] at h1
    · filter_upwards [self_mem_nhdsWithin] with s hs heq
      have heq' : s + 1 / 2 = a := Set.mem_singleton_iff.mp heq
      exact Set.mem_compl_singleton_iff.mp hs (by linear_combination heq' - hp)
  have hnorm_res := (continuous_norm.tendsto c).comp hres
  have hinv : Tendsto (fun w : ℂ ↦ ‖w - a‖⁻¹) (𝓝[≠] a) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hcont : ContinuousAt (fun w : ℂ ↦ ‖w - a‖) a :=
        (continuousAt_id.sub continuousAt_const).norm
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hw))
  have hmul : Tendsto (fun w : ℂ ↦ ‖f w‖) (𝓝[≠] a) atTop := by
    refine (Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hc) hnorm_res hinv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hne : ‖w - a‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hw))
    dsimp [Function.comp_def]
    rw [norm_mul, mul_right_comm, mul_inv_cancel₀ hne, one_mul]
  exact hmul.comp hmap

/-- Genuine mathematical singularity of the right-hand side of Corollary `\ref{Cor2.6}` at the
omitted points $p = (1 - 2k)/2$ ($k \ge 1$): all standing hypotheses ($p \notin -\mathbb{N}$)
hold, yet both $\Gamma(s + 1/2)$ and $\psi(s + 1/2)$ have poles at $s = p$. -/
theorem cor2_6_rhs_poles (k : ℕ) (hk : 1 ≤ k) :
    (∀ n : ℕ, (1 - 2 * (k : ℂ)) / 2 + (n : ℂ) ≠ 0) ∧
      Tendsto (fun s : ℂ ↦ ‖Complex.Gamma (s + 1 / 2)‖)
        (𝓝[≠] ((1 - 2 * (k : ℂ)) / 2)) atTop ∧
      Tendsto (fun s : ℂ ↦ ‖Complex.digamma (s + 1 / 2)‖)
        (𝓝[≠] ((1 - 2 * (k : ℂ)) / 2)) atTop := by
  let p : ℂ := (1 - 2 * (k : ℂ)) / 2
  have hp_ne : ∀ n : ℕ, p + (n : ℂ) ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [p, Complex.add_re, Complex.div_ofNat_re, Complex.sub_re, Complex.one_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero, Complex.zero_re] at hre
    have hint : (1 : ℤ) = 2 * ((k : ℤ) - (n : ℤ)) := by
      exact_mod_cast (by linarith : (1 : ℝ) = 2 * ((k : ℝ) - (n : ℝ)))
    omega
  have hp_add : p + 1 / 2 = -((k - 1 : ℕ) : ℂ) := by
    dsimp [p]; rw [Nat.cast_sub hk]; push_cast; ring
  have hc1 : (-1 : ℂ) ^ (k - 1) / ((k - 1).factorial : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  refine ⟨hp_ne, tendsto_norm_pole_atTop hp_add hc1 ?_,
    tendsto_norm_pole_atTop hp_add (by norm_num : (-1 : ℂ) ≠ 0) ?_⟩
  · simpa [sub_neg_eq_add] using tendsto_add_nat_mul_gamma (k - 1)
  · simpa [sub_neg_eq_add] using tendsto_add_nat_mul_digamma (k - 1)

/-! ### 4. Disproof of Corollary `\ref{Cor2.10}` (`\eqref{Cr2-10-eq}`) at $p = 2$, $m = 0$ -/

private theorem quadZetaPsi_two : quadZetaPsi 2 = 7 / 2 := by
  rw [quadZetaPsi_def]
  have hh : (Real.eulerMascheroniConstant : ℂ) + Complex.digamma ((2 : ℂ) + 1) = 3 / 2 := by
    have h1 := (harmonic_eq_eulerMascheroni_add_digamma 2).symm
    have h2 : (harmonic 2 : ℂ) = 3 / 2 := by
      simp only [harmonic_succ, harmonic_zero]; norm_num
    have h1' : (Real.eulerMascheroniConstant : ℂ) + Complex.digamma ((2 : ℂ) + 1) =
        (harmonic 2 : ℂ) := by simpa using h1
    rw [h1', h2]
  have hp1 : Complex.polygamma 1 ((2 : ℂ) + 1) = riemannZeta 2 - 5 / 4 := by
    have h1 := genHarmonicC_succ_eq_zeta_add_polygamma (m := 1) le_rfl 2
    have h2 : genHarmonicC 2 2 = 5 / 4 := by
      rw [genHarmonicC_succ, genHarmonicC_succ, genHarmonicC_zero_left]; norm_num
    norm_num at h1
    rw [h2] at h1
    rw [show (2 : ℂ) + 1 = 3 by ring]
    linear_combination h1
  rw [hh, hp1]
  ring

/-- Disproof of un-repaired Corollary `\ref{Cor2.10}` (`\eqref{Cr2-10-eq}`) at $p = 2$, $m = 0$:
the standing hypotheses ($p \notin \mathbb{Z}_{\le 0}$, $m \ge 0$) hold, yet the series sums to
$7/8$ whereas the un-repaired right-hand side (missing $1 / p^{m + 1}$) equals $7/4$. -/
theorem disproof_cor2_10 :
    (∀ k : ℕ, (2 : ℂ) + (k : ℂ) ≠ 0) ∧
      ¬ HasSum (fun k : ℕ ↦ (harmonic k : ℂ) /
          (((k + 1 : ℕ) : ℂ) * ((2 : ℂ) + ((k + 1 : ℕ) : ℂ)) ^ (0 + 1)))
        (1 / 2 * (((Real.eulerMascheroniConstant : ℂ) + Complex.digamma ((2 : ℂ) + 1)) ^ 2 +
            riemannZeta 2 - Complex.polygamma 1 ((2 : ℂ) + 1)) +
          1 / 2 * ∑ l ∈ Finset.Icc 1 0, (-1 : ℂ) ^ l / ((l.factorial : ℂ) * (2 : ℂ) ^ (0 - l + 1)) *
            (2 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma l ((2 : ℂ) + 1) -
              Complex.polygamma (l + 1) ((2 : ℂ) + 1) +
              ∑ j ∈ Finset.range (l + 1), (l.choose j : ℂ) *
                Complex.polygamma j ((2 : ℂ) + 1) * Complex.polygamma (l - j) ((2 : ℂ) + 1))) := by
  have hp2 : ∀ k : ℕ, (2 : ℂ) + (k : ℂ) ≠ 0 := by simpa using pos_nat_add_nat_ne_zero 2 (by omega)
  refine ⟨hp2, fun hbad ↦ ?_⟩
  have hbase := hasSum_iteratedDeriv_betaKernel_binom_series (x := 0) (p := 2) 2 0
    (by norm_num) (by simpa using pos_nat_ne_neg_nat 1 le_rfl) hp2
  rw [betaMixedDerivShift_def, betaKernel_iteratedDeriv_comm
    (by simpa using pos_nat_ne_neg_nat 1 le_rfl) (by simpa using pos_nat_ne_neg_nat 2 (by omega))
    2 0] at hbase
  simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul] at hbase
  rw [iteratedDeriv_two_betaKernel_zero (by simpa using pos_nat_ne_neg_nat 2 (by omega)),
    quadZetaPsi_two] at hbase
  have hshift := (hasSum_nat_add_iff' 1).mpr hbase
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add] at hshift
  rw [iteratedDeriv_gammaChoose_zero_right_eq_zero (by omega), mul_zero, sub_zero] at hshift
  have htrue : HasSum (fun k : ℕ ↦ (harmonic k : ℂ) /
      (((k + 1 : ℕ) : ℂ) * ((2 : ℂ) + ((k + 1 : ℕ) : ℂ)) ^ (0 + 1))) (7 / 8 : ℂ) := by
    have hdiv := hshift.mul_left (1 / 2 : ℂ)
    rw [show (1 / 2 : ℂ) * ((7 / 2 : ℂ) / 2) = 7 / 8 by norm_num] at hdiv
    refine hdiv.congr_fun fun k ↦ ?_
    have hL2 := L2_gammaChoose_nat_tail 0 k
    simp only [Nat.cast_zero, harmonic_zero, zero_add, Nat.choose_self,
      Nat.cast_one, mul_one] at hL2
    norm_num [add_comm 1 k] at hL2
    push_cast
    rw [hL2]
    have hsign : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k = -1 := by
      rw [pow_succ, mul_right_comm, ← pow_add, ← two_mul, pow_mul]; norm_num
    have hk1 : (k : ℂ) + 1 ≠ 0 := by simpa [add_comm] using pos_nat_add_nat_ne_zero 1 le_rfl k
    have hk2 : (2 : ℂ) + ((k : ℂ) + 1) ≠ 0 := by
      simpa [add_assoc, Nat.cast_add, Nat.cast_one] using hp2 (k + 1)
    calc (harmonic k : ℂ) / (((k : ℂ) + 1) * ((2 : ℂ) + ((k : ℂ) + 1)) ^ (0 + 1))
        = -((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k) * ((harmonic k : ℂ) /
            (((k : ℂ) + 1) * ((2 : ℂ) + ((k : ℂ) + 1)) ^ 1)) := by
          rw [hsign]; simp only [neg_neg, one_mul, zero_add]
      _ = 1 / 2 * ((-1 : ℂ) ^ (k + 1) / ((2 : ℂ) + ((k : ℂ) + 1)) ^ 1 *
            (-(2 * (-1 : ℂ) ^ k * (harmonic k : ℂ)) / ((k : ℂ) + 1))) := by
          field_simp
  have heq := htrue.unique hbad
  have hIcc : Finset.Icc 1 0 = ∅ := by simp
  rw [hIcc, Finset.sum_empty, mul_zero, add_zero, ← quadZetaPsi_def, quadZetaPsi_two] at heq
  norm_num at heq

/-! ### 5–6. Disproofs of Theorem `\ref{Theorem2.11}` (`\eqref{Th211-eq}`) and `\ref{Cor2.12}` -/

private theorem polygamma_two_two : Complex.polygamma 2 2 = 2 - 2 * riemannZeta 3 := by
  have h := genHarmonicC_succ_eq_zeta_add_polygamma (m := 2) (by omega) 1
  have h1 : genHarmonicC 1 3 = 1 := by
    rw [genHarmonicC_succ, genHarmonicC_zero_left]; norm_num
  norm_num at h
  rw [h1] at h
  linear_combination 2 * h.symm

private theorem polygamma_three_two : Complex.polygamma 3 2 = 6 * riemannZeta 4 - 6 := by
  have h := genHarmonicC_succ_eq_zeta_add_polygamma (m := 3) (by omega) 1
  have h1 : genHarmonicC 1 4 = 1 := by
    rw [genHarmonicC_succ, genHarmonicC_zero_left]; norm_num
  norm_num at h
  rw [h1] at h
  linear_combination 6 * h

private theorem cubicZetaPsi_one : cubicZetaPsi 1 = -6 := by
  rw [cubicZetaPsi_def]
  have hh : (Real.eulerMascheroniConstant : ℂ) + Complex.digamma ((1 : ℂ) + 1) = 1 := by
    simpa using (harmonic_eq_eulerMascheroni_add_digamma 1).symm
  have hp1 : Complex.polygamma 1 ((1 : ℂ) + 1) = riemannZeta 2 - 1 := by
    have h := genHarmonicC_succ_eq_zeta_add_polygamma (m := 1) le_rfl 1
    have h1 : genHarmonicC 1 2 = 1 := by
      rw [genHarmonicC_succ, genHarmonicC_zero_left]; norm_num
    norm_num at h
    rw [h1] at h
    rw [show (1 : ℂ) + 1 = 2 by ring]
    linear_combination h
  have hdig : Complex.digamma ((1 : ℂ) + 1) = 1 - (Real.eulerMascheroniConstant : ℂ) := by
    linear_combination hh
  rw [show (1 : ℂ) + 1 = 2 by ring] at hdig hp1 ⊢
  rw [hdig, hp1, polygamma_two_two]
  ring

private theorem hasDerivAt_cubicZetaPsi_one :
    HasDerivAt cubicZetaPsi
      (18 - 6 * riemannZeta 2 - 6 * riemannZeta 3 - 6 * riemannZeta 4) 1 := by
  let u : ℂ → ℂ := fun z ↦ (Real.eulerMascheroniConstant : ℂ) + Complex.digamma (z + 1)
  let v : ℂ → ℂ := fun z ↦ riemannZeta 2 - Complex.polygamma 1 (z + 1)
  let w : ℂ → ℂ := fun z ↦ 2 * riemannZeta 3 + Complex.polygamma 2 (z + 1)
  have hcu : (fun z ↦ -(u z ^ 3 + 3 * u z * v z + w z)) = cubicZetaPsi := by
    ext z; dsimp [u, v, w]; rw [cubicZetaPsi_def]; ring
  have hp_d : ∀ m : ℕ, HasDerivAt (fun z : ℂ ↦ Complex.polygamma m (z + 1))
      (Complex.polygamma (m + 1) 2) 1 := fun m ↦ by
    have hd : HasDerivAt (Complex.polygamma m) (Complex.polygamma (m + 1) ((1 : ℂ) + 1))
        ((1 : ℂ) + 1) := by
      rw [Complex.polygamma_succ]
      exact (Complex.differentiableAt_polygamma m fun k hk ↦ by
        simpa [add_assoc] using pos_nat_add_nat_ne_zero 2 (by omega) k (by linear_combination hk)
        ).hasDerivAt
    have hc := hd.comp_add_const (1 : ℂ) (1 : ℂ)
    rw [show (1 : ℂ) + 1 = 2 by ring] at hc
    exact hc
  have hu_has : HasDerivAt u (Complex.polygamma 1 2) 1 := by
    have h0 := (hp_d 0).const_add (Real.eulerMascheroniConstant : ℂ)
    simpa only [u, Complex.polygamma_zero] using h0
  have hv_has : HasDerivAt v (-Complex.polygamma 2 2) 1 := by
    simpa only [v] using (hp_d 1).const_sub (riemannZeta 2)
  have hw_has : HasDerivAt w (Complex.polygamma 3 2) 1 := by
    simpa only [w] using (hp_d 2).const_add (2 * riemannZeta 3)
  have htot : HasDerivAt (fun z ↦ -(u z ^ 3 + 3 * u z * v z + w z)) _ 1 :=
    (((hu_has.pow 3).add ((hu_has.const_mul 3).mul hv_has)).add hw_has).neg
  rw [hcu] at htot
  refine htot.congr_deriv ?_
  have hu1 : u 1 = 1 := by
    dsimp [u]; simpa using (harmonic_eq_eulerMascheroni_add_digamma 1).symm
  have hp12 : Complex.polygamma 1 2 = riemannZeta 2 - 1 := by
    have h := genHarmonicC_succ_eq_zeta_add_polygamma (m := 1) le_rfl 1
    have h1 : genHarmonicC 1 2 = 1 := by
      rw [genHarmonicC_succ, genHarmonicC_zero_left]; norm_num
    norm_num at h
    rw [h1] at h
    linear_combination h
  have hv1 : v 1 = 1 := by dsimp [v]; rw [show (1 : ℂ) + 1 = 2 by ring, hp12]; ring
  rw [hu1, hv1, hp12, polygamma_two_two, polygamma_three_two]
  norm_num; ring

private theorem sum_cubic_tail_one_eq_two :
    HasSum (fun k : ℕ ↦ ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) /
        (((k + 1 : ℕ) : ℂ) * ((1 : ℂ) + (0 : ℂ) + ((k + 1 : ℕ) : ℂ)) ^ 1 *
          ((0 + (k + 1)).choose (k + 1) : ℂ))) 2 := by
  have hp1 : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := by simpa using pos_nat_add_nat_ne_zero 1 le_rfl
  have hbase := hasSum_iteratedDeriv_betaKernel_binom_series (x := 0) (p := 1) 3 0
    (by norm_num) (by simpa using pos_nat_ne_neg_nat 1 le_rfl) hp1
  rw [betaMixedDerivShift_def, betaKernel_iteratedDeriv_comm (x := 0) (s := 1)
    (by simpa using pos_nat_ne_neg_nat 1 le_rfl) (by simpa using pos_nat_ne_neg_nat 1 le_rfl)
    3 0] at hbase
  simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul] at hbase
  rw [iteratedDeriv_three_betaKernel_zero (by simpa using pos_nat_ne_neg_nat 1 le_rfl),
    cubicZetaPsi_one] at hbase
  have hshift := (hasSum_nat_add_iff' 1).mpr hbase
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add] at hshift
  rw [iteratedDeriv_gammaChoose_zero_right_eq_zero (by omega), mul_zero, sub_zero] at hshift
  have hdiv := hshift.mul_left (-1 / 3 : ℂ)
  rw [show (-1 / 3 : ℂ) * (-6 / 1) = 2 by norm_num] at hdiv
  refine hdiv.congr_fun fun k ↦ ?_
  have hL3 := L3_gammaChoose_nat_tail 0 k
  simp only [Nat.cast_zero, harmonic_zero, genHarmonicC_zero_left, zero_add,
    Nat.choose_self, Nat.cast_one, mul_one] at hL3
  norm_num [add_comm 1 k] at hL3
  simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one]
  push_cast
  rw [hL3]
  have hsign : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k = -1 := by
    rw [pow_succ, mul_right_comm, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hk1 : (k : ℂ) + 1 ≠ 0 := by simpa [add_comm] using hp1 k
  have hk2 : (1 : ℂ) + ((k : ℂ) + 1) ≠ 0 := by
    simpa [add_assoc, Nat.cast_add, Nat.cast_one] using hp1 (k + 1)
  calc ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) /
        (((k : ℂ) + 1) * ((1 : ℂ) + 0 + ((k : ℂ) + 1)) ^ 1)
      = -((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ k) * (((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) /
          (((k : ℂ) + 1) * ((1 : ℂ) + ((k : ℂ) + 1)) ^ 1)) := by
        rw [hsign]; simp only [neg_neg, one_mul, add_zero]
    _ = -1 / 3 * ((-1 : ℂ) ^ (k + 1) / ((1 : ℂ) + ((k : ℂ) + 1)) ^ 1 *
          (3 * (-1 : ℂ) ^ k * ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) / ((k : ℂ) + 1))) := by
        field_simp

private theorem riemannZeta_two_re_bounds :
    (1.64 : ℝ) < (riemannZeta 2).re ∧ (riemannZeta 2).re < 1.66 := by
  rw [Harmonic.riemannZeta_two_re]
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor <;> nlinarith

private theorem riemannZeta_three_re_bounds :
    (1.16 : ℝ) < (riemannZeta 3).re ∧ (riemannZeta 3).re < 1.51 := by
  have hs1 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 3) :=
    Harmonic.summable_one_div_nat_add_one_pow (by omega)
  constructor
  · have hle := hs1.sum_le_tsum (Finset.range 3) fun _ _ ↦ by positivity
    rw [Harmonic.tsum_one_div_nat_add_one_pow (by omega : 2 ≤ 3)] at hle
    norm_num [Finset.sum_range_succ] at hle
    linarith
  · have htel : (∑' k : ℕ, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) = 1 := by
      have h := Harmonic.tsum_one_div_nat_add_one_mul_add (m := 1) le_rfl
      rw [Harmonic.genHarmonic_one_left, Nat.cast_one, div_one] at h
      exact (tsum_congr fun k ↦ by field_simp; ring).trans h
    have hs_tel : Summable (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) :=
      (Harmonic.hasSum_one_div_nat_add_one_mul_add (m := 1) le_rfl).summable.congr fun k ↦ by
        push_cast; ring
    have hsplit : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) = 1 + ∑' k : ℕ, 1 / ((k : ℝ) + 2) ^ 3 := by
      rw [hs1.tsum_eq_zero_add]
      norm_num
      exact tsum_congr fun k ↦ by ring
    have hcmp : (∑' k : ℕ, 1 / ((k : ℝ) + 2) ^ 3) ≤
        ∑' k : ℕ, (1 / 2 : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        (((summable_nat_add_iff 1).mpr hs1).congr fun k ↦ by push_cast; ring) (hs_tel.mul_left _)
      have hge1 : 2 * ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hge : 2 * (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ ((k : ℝ) + 2) ^ 3 := by
        nlinarith [hge1, show (0 : ℝ) ≤ (k : ℝ) + 2 by positivity]
      calc 1 / ((k : ℝ) + 2) ^ 3
          ≤ 1 / (2 * (((k : ℝ) + 1) * ((k : ℝ) + 2))) :=
            one_div_le_one_div_of_le (by positivity) hge
        _ = (1 / 2 : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by field_simp
    rw [Harmonic.tsum_one_div_nat_add_one_pow (by omega : 2 ≤ 3)] at hsplit
    rw [tsum_mul_left, htel] at hcmp
    linarith

private theorem riemannZeta_four_re_bounds :
    (1.06 : ℝ) < (riemannZeta 4).re ∧ (riemannZeta 4).re < 1.11 := by
  rw [Harmonic.riemannZeta_four_re]
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  constructor
  · have : (3.14 : ℝ) ^ 4 < Real.pi ^ 4 := by gcongr
    linarith
  · have : Real.pi ^ 4 < (3.15 : ℝ) ^ 4 := by gcongr
    linarith

/-- Disproof of un-repaired Theorem `\ref{Theorem2.11}` (`\eqref{Th211-eq}`) at $p = 1$, $m = 1$,
$n = 0$: the standing hypotheses ($p \notin \mathbb{Z}_{\le 0}$, $m \ge 1$, $n \ge 0$) hold, yet the
series sums to $2$ while the un-repaired right-hand side equals
$-8 + 2(\zeta(2) + \zeta(3) + \zeta(4)) < 1 < 2$. -/
theorem disproof_theorem2_11 :
    (∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0) ∧
      ¬ HasSum (fun k : ℕ ↦ ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) /
          (((k + 1 : ℕ) : ℂ) * ((1 : ℂ) + (0 : ℂ) + ((k + 1 : ℕ) : ℂ)) ^ 1 *
            ((0 + (k + 1)).choose (k + 1) : ℂ)))
        ((-1 : ℂ) ^ 0 / 3 * ∑ k ∈ Finset.range (0 + 1), (-1 : ℂ) ^ k / ((1 : ℂ) + (k : ℂ)) ^ 1 *
            ((0 : ℕ).choose k : ℂ) * (cubicHarmonicCombo 0 - cubicHarmonicCombo (0 - k)) +
          (-1 : ℂ) ^ (1 + 0) * ((harmonic 0 : ℂ) ^ 2 + genHarmonicC 0 2) / ((1 - 1).factorial : ℂ) *
            betaMixedDerivShift 1 1 0 1 -
          (-1 : ℂ) ^ (1 + 0) * (harmonic 0 : ℂ) / ((1 - 1).factorial : ℂ) *
            betaMixedDerivShift 2 1 0 1 +
          (-1 : ℂ) ^ (1 + 0) / (3 * ((1 - 1).factorial : ℂ)) * betaMixedDerivShift 3 1 0 1) := by
  have hp1 : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := by simpa using pos_nat_add_nat_ne_zero 1 le_rfl
  refine ⟨hp1, fun hbad ↦ ?_⟩
  have heq := sum_cubic_tail_one_eq_two.unique hbad
  have hcomm : betaMixedDerivShift 3 1 0 1 = deriv (fun s : ℂ ↦ cubicZetaPsi s / s) 1 := by
    rw [betaMixedDerivShift_def, betaKernel_iteratedDeriv_comm (x := 0) (s := 1)
      (by simpa using pos_nat_ne_neg_nat 1 le_rfl)
      (by simpa using pos_nat_ne_neg_nat 1 le_rfl) 3 1, iteratedDeriv_one]
    have hev : (fun s : ℂ ↦ iteratedDeriv 3 (fun t : ℂ ↦ betaKernel t s) 0) =ᶠ[𝓝 (1 : ℂ)]
        fun s : ℂ ↦ cubicZetaPsi s / s := by
      filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      refine iteratedDeriv_three_betaKernel_zero fun k hk ↦ ?_
      have h1 : ‖s - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hre : 1 / 2 < s.re := by
        have := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm (s - 1)) h1)).1
        rw [Complex.sub_re, Complex.one_re] at this; linarith
      rw [hk, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hev.deriv_eq
  have hdiv : deriv (fun s : ℂ ↦ cubicZetaPsi s / s) 1 =
      24 - 6 * riemannZeta 2 - 6 * riemannZeta 3 - 6 * riemannZeta 4 := by
    rw [(hasDerivAt_cubicZetaPsi_one.fun_div (hasDerivAt_id' (1 : ℂ)) one_ne_zero).deriv,
      cubicZetaPsi_one]
    ring
  rw [Finset.range_one, Finset.sum_singleton] at heq
  simp only [Nat.choose_self, Nat.cast_one, Nat.cast_zero, Nat.sub_self, sub_self, mul_zero,
    add_zero, zero_add, harmonic_zero, genHarmonicC_zero_left, pow_one, Nat.factorial_zero] at heq
  rw [hcomm, hdiv] at heq
  have hz2e : riemannZeta 2 = ((riemannZeta 2).re : ℂ) := by
    simpa using (Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ 2)).symm
  have hz3e : riemannZeta 3 = ((riemannZeta 3).re : ℂ) := by
    simpa using (Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ 3)).symm
  have hz4e : riemannZeta 4 = ((riemannZeta 4).re : ℂ) := by
    simpa using (Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ 4)).symm
  rw [hz2e, hz3e, hz4e] at heq
  have hre := congrArg Complex.re heq
  norm_num [← Complex.ofReal_ofNat] at hre
  have hz2 := riemannZeta_two_re_bounds.2
  have hz3 := riemannZeta_three_re_bounds.2
  have hz4 := riemannZeta_four_re_bounds.2
  linarith

/-- Disproof of un-repaired Corollary `\ref{Cor2.12}` (`\eqref{Cor2.12-eq}`) at $p = 1$, $m = 1$,
$z = 1$: the series sums to $2$ while the un-repaired right-hand side equals
$24 - 6(\zeta(2) + \zeta(3) + \zeta(4)) < 1 < 2$. -/
theorem disproof_cor2_12 :
    (∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0) ∧
      ¬ HasSum (fun k : ℕ ↦ ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) /
          (((k + 1 : ℕ) : ℂ) * ((1 : ℂ) + ((k + 1 : ℕ) : ℂ)) ^ 1))
        (∑ l ∈ Finset.range (1 + 1), (Nat.choose 1 l : ℂ) * (-1 : ℂ) ^ (1 - l) *
          ((1 - l).factorial : ℂ) / (1 : ℂ) ^ (1 - l + 1) * iteratedDeriv l cubicZetaPsi 1) := by
  have hp1 : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := by simpa using pos_nat_add_nat_ne_zero 1 le_rfl
  refine ⟨hp1, fun hbad ↦ ?_⟩
  have htrue : HasSum (fun k : ℕ ↦ ((harmonic k : ℂ) ^ 2 - genHarmonicC k 2) /
      (((k + 1 : ℕ) : ℂ) * ((1 : ℂ) + ((k + 1 : ℕ) : ℂ)) ^ 1)) 2 := by
    refine sum_cubic_tail_one_eq_two.congr_fun fun k ↦ ?_
    simp only [zero_add, add_zero, Nat.choose_self, Nat.cast_one, mul_one]
  have heq := htrue.unique hbad
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, one_pow, div_one, one_mul,
    iteratedDeriv_zero, iteratedDeriv_one, cubicZetaPsi_one, hasDerivAt_cubicZetaPsi_one.deriv]
    at heq
  have hz2e : riemannZeta 2 = ((riemannZeta 2).re : ℂ) := by
    simpa using (Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ 2)).symm
  have hz3e : riemannZeta 3 = ((riemannZeta 3).re : ℂ) := by
    simpa using (Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ 3)).symm
  have hz4e : riemannZeta 4 = ((riemannZeta 4).re : ℂ) := by
    simpa using (Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ 4)).symm
  rw [hz2e, hz3e, hz4e] at heq
  have hre := congrArg Complex.re heq
  norm_num [← Complex.ofReal_ofNat] at hre
  have hz2 := riemannZeta_two_re_bounds.1
  have hz3 := riemannZeta_three_re_bounds.1
  have hz4 := riemannZeta_four_re_bounds.1
  linarith

/-! ### 7. Disproof of un-repaired `Example 4` (`\eqref{Cr2-10-eq-a}`) at $m = 0$ -/

private theorem re_example4_bad_rhs_lt_zero :
    (2 * (Complex.log 2) ^ 2 - riemannZeta 2).re < 0 := by
  have hlog_eq : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat, Complex.ofReal_log (by norm_num)]
  have hre : (2 * (Complex.log 2) ^ 2 - riemannZeta 2).re =
      2 * (Real.log 2) ^ 2 - (riemannZeta 2).re := by
    rw [hlog_eq, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.sub_re, Complex.ofReal_re]
  have hlog := Real.log_two_lt_d9
  have hlog_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hz2 : (3 : ℝ) ^ 2 / 6 < (riemannZeta 2).re := by
    rw [Harmonic.riemannZeta_two_re]; have hpi := Real.pi_gt_three; nlinarith
  nlinarith

private theorem not_hasSum_ofReal_nonneg_gt_rhs {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    {i : ℕ} {c : ℝ} (hc : c ≤ a i) {rhs : ℂ} (hrhs : rhs.re < c) :
    ¬ HasSum (fun k : ℕ ↦ (a k : ℂ)) rhs := by
  intro hsum
  have hre := Complex.reCLM.hasSum hsum
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  have hle := hre.summable.le_tsum i fun k _ ↦ ha k
  rw [hre.tsum_eq] at hle
  linarith

/-- Disproof of un-repaired `Example 4` (`\eqref{Cr2-10-eq-a}`) at $m = 0$: every term of
$\sum_{k=2}^\infty \frac{H_{k-1}}{k(k - 1/2)}$ is positive (and the $k = 2$ term is $1/3$),
whereas the un-repaired right-hand side $2 \log^2 2 - \zeta(2)$ has strictly negative real part. -/
theorem disproof_example4 :
    ¬ HasSum (fun k : ℕ ↦ (harmonic (k + 1) : ℂ) /
        (((k + 2 : ℕ) : ℂ) * (((k + 2 : ℕ) : ℂ) - 1 / 2) ^ (0 + 1)))
      (2 * (Complex.log 2) ^ 2 - riemannZeta 2) := by
  let a : ℕ → ℝ := fun k ↦
    (harmonic (k + 1) : ℝ) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1 / 2))
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
    have hden : 0 < ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1 / 2) := by
      have : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
      positivity
    exact div_nonneg (harmonic_nonneg_real (k + 1)) hden.le
  have ha0 : (1 / 3 : ℝ) ≤ a 0 := by
    dsimp [a]; simp only [zero_add, harmonic_succ, harmonic_zero]; norm_num
  have hcast : (fun k : ℕ ↦ (harmonic (k + 1) : ℂ) /
      (((k + 2 : ℕ) : ℂ) * (((k + 2 : ℕ) : ℂ) - 1 / 2) ^ (0 + 1))) = fun k ↦ (a k : ℂ) :=
    funext fun k ↦ by dsimp [a]; push_cast; ring
  rw [hcast]
  exact not_hasSum_ofReal_nonneg_gt_rhs ha_nonneg ha0
    (lt_trans re_example4_bad_rhs_lt_zero (by norm_num))

/-- Also disproves the literal text claim in `Example 4` ("Setting $p = 1/2$ in \eqref{Cr2-10-eq}
produces \eqref{Cr2-10-eq-a}") at $m = 0$: the $p = 1/2$ series is non-negative (with $k = 1$ term
$1/5$), whereas $2\log^2 2 - \zeta(2)$ has negative real part. -/
theorem disproof_example4_pos :
    ¬ HasSum (fun k : ℕ ↦ (harmonic k : ℂ) /
        (((k + 1 : ℕ) : ℂ) * ((1 / 2 : ℂ) + ((k + 1 : ℕ) : ℂ)) ^ (0 + 1)))
      (2 * (Complex.log 2) ^ 2 - riemannZeta 2) := by
  let a : ℕ → ℝ := fun k ↦
    (harmonic k : ℝ) / (((k + 1 : ℕ) : ℝ) * (1 / 2 + ((k + 1 : ℕ) : ℝ)))
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦
    div_nonneg (harmonic_nonneg_real k) (by positivity)
  have ha1 : (1 / 5 : ℝ) ≤ a 1 := by
    dsimp [a]; simp only [harmonic_succ, harmonic_zero, zero_add]; norm_num
  have hcast : (fun k : ℕ ↦ (harmonic k : ℂ) /
      (((k + 1 : ℕ) : ℂ) * ((1 / 2 : ℂ) + ((k + 1 : ℕ) : ℂ)) ^ (0 + 1))) = fun k ↦ (a k : ℂ) :=
    funext fun k ↦ by dsimp [a]; push_cast; ring
  rw [hcast]
  exact not_hasSum_ofReal_nonneg_gt_rhs ha_nonneg ha1
    (lt_trans re_example4_bad_rhs_lt_zero (by norm_num))

/-! ### Standing-hypothesis non-vacuity witnesses -/

/-- Non-vacuity of the repaired standing hypotheses across `Cor 2.1`, `Theorem 2.5`, and
`Cor 2.10`–`Cor 2.12` on a genuine non-integer domain point ($p = 2$, $x = 1/2$, $m = 1$). -/
theorem nonvacuity_standing_hypotheses :
    ∃ (p x : ℂ) (m : ℕ), 1 ≤ m ∧ -(m : ℝ) < x.re ∧ -(m + 1 : ℝ) < x.re ∧
      (∀ k : ℕ, x + 1 ≠ -(k : ℂ)) ∧ (∀ k : ℕ, p + (k : ℂ) ≠ 0) := by
  refine ⟨2, (1 / 2 : ℂ), 1, le_rfl, by norm_num, by norm_num, fun k hk ↦ ?_,
    by simpa using pos_nat_add_nat_ne_zero 2 (by omega)⟩
  have hre := congrArg Complex.re hk
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Non-vacuity of the repaired Corollary `\ref{Cor2.6}` hypotheses ($p = 1/2$). -/
theorem nonvacuity_cor2_6_hypotheses :
    ∃ p : ℂ, (∀ k : ℕ, p + (k : ℂ) ≠ 0) ∧ (∀ k : ℕ, 1 ≤ k → p ≠ (1 - 2 * (k : ℂ)) / 2) := by
  refine ⟨(1 / 2 : ℂ), fun k hk ↦ ?_, fun k hk heq ↦ ?_⟩
  · have hre := congrArg Complex.re hk
    norm_num at hre
    have hint : (1 : ℤ) = -2 * (k : ℤ) := by
      exact_mod_cast (by linarith : (1 : ℝ) = -2 * (k : ℝ))
    omega
  · have hre := congrArg Complex.re heq
    norm_num at hre
    have : (k : ℝ) = 0 := by linarith
    have hk0 : k = 0 := by exact_mod_cast this
    omega

/-- Non-vacuity of the `Example 3` hypotheses ($p = 1$ satisfies $p \notin -\mathbb{N}$ and
$\|p\| < \|1 + p\|$). -/
theorem nonvacuity_example3_hypotheses :
    ∃ p : ℂ, (∀ k : ℕ, p + (k : ℂ) ≠ 0) ∧ ‖p‖ < ‖1 + p‖ :=
  ⟨1, by simpa using pos_nat_add_nat_ne_zero 1 le_rfl, by norm_num⟩

end

end Papers.arxiv_2301_06317
