module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Broadhurst, Stephan Ohlmeyer,
   "Dickman multiple polylogarithms and the Lindemann-Furry letters", arXiv:2305.00563,
   https://arxiv.org/abs/2305.00563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.GoncharovIntegral
public import PaperLib.NumberTheory.MultipleZeta.PolylogIdentities
public import PaperLib.NumberTheory.SmoothNumbers.BuchstabFunction
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Dickman Multiple Polylogarithms, Expansion Theorems, and Algorithms

This module formalizes the core polylogarithmic expansions, iterated-integral functions $P_k(u)$,
and recursive evaluation algorithms from David Broadhurst and Stephan Ohlmeyer,
*Dickman multiple polylogarithms and the Lindemann--Furry letters* (`arXiv:2305.00563`,
`whf19.tex`):
* the auxiliary multiple polylogarithms $M_{j, n}(y)$ (`dickmanM`), their Goncharov iterated
  integral representation, continuity on $[0, 1]$, and differential recurrence
  $(n - y) M'_{j, n}(y) = M_{j - 1, n - 1}(y)$;
* the unit-step multiple-polylogarithm expansions of the Dickman function $\rho(n - y)$ and the
  integrated Buchstab function $\sigma(n - y)$ proved by descent in weight;
* the Furry probability / Dickman multiple polylogarithm family $P_k(u)$ (`furryP`), its
  regularity, delay differential equation $u P'_{k + 1}(u) = P_k(u - 1)$, positivity, strict
  monotonicity, weight-$1$ and weight-$2$ closed forms, terminating expansions of $\sigma(u)$ and
  $\rho(u)$, $\lambda$-deformed expansion, and nested multiple-sum evaluation;
* the polynomial recursion $S_n(\lambda)$ (`algoPoly`), coefficient extraction for $P_k(n)$,
  explicit weight-$1, 2, 3$ evaluations at $n = 4$, real-argument evaluation from stored integer
  constants, repaired weight-$2$ formulas, and concrete counterexamples to sign and derivative
  discrepancies in the preprint.

## Main declarations

- `Papers.arxiv_2305_00563.dickmanMLetters`, `Papers.arxiv_2305_00563.dickmanMArgs`,
  `Papers.arxiv_2305_00563.dickmanM`: auxiliary multiple polylogarithms $M_{j, n}(y)$ and their
  Goncharov dictionary, continuity, and differential recurrence
- `Papers.arxiv_2305_00563.theorem1_dickman_expansion`,
  `Papers.arxiv_2305_00563.theorem2_buchstab_expansion`: unit-step multiple-polylogarithm
  expansions of $\rho(n - y)$ and $\sigma(n - y)$
- `Papers.arxiv_2305_00563.furryP`, `Papers.arxiv_2305_00563.furryP_two_eq`,
  `Papers.arxiv_2305_00563.buchstabSigma_eq_sum_furryP`,
  `Papers.arxiv_2305_00563.dickmanRho_eq_alternating_sum_furryP`,
  `Papers.arxiv_2305_00563.furryP_param_expansion`,
  `Papers.arxiv_2305_00563.furryPArgs`,
  `Papers.arxiv_2305_00563.theorem3_furryP_nested_sum`: Dickman multiple polylogarithms $P_k(u)$,
  weight-$2$ dilogarithm identity, terminating series for $\sigma$ and $\rho$, and nested-sum
  representation
- `Papers.arxiv_2305_00563.algoPoly`, `Papers.arxiv_2305_00563.algoPoly_coeff_eq_furryP`,
  `Papers.arxiv_2305_00563.algoPoly_eval_one`,
  `Papers.arxiv_2305_00563.algoPoly_eval_neg_one`,
  `Papers.arxiv_2305_00563.furryP_one_four`, `Papers.arxiv_2305_00563.furryP_two_four`,
  `Papers.arxiv_2305_00563.furryP_three_four`,
  `Papers.arxiv_2305_00563.algorithm2_furryP`,
  `Papers.arxiv_2305_00563.algorithm2_furryP_ceil`: polynomial recursion, explicit $n = 4$
  identities, and real-argument evaluation
- `Papers.arxiv_2305_00563.furryP_two_step_repaired`,
  `Papers.arxiv_2305_00563.furryP_two_alg2_repaired`,
  `Papers.arxiv_2305_00563.errata_line200_counterexample`,
  `Papers.arxiv_2305_00563.errata_line201_counterexample`,
  `Papers.arxiv_2305_00563.errata_line201_counterexample_ceil`,
  `Papers.arxiv_2305_00563.errata_line360_counterexample`: repaired weight-$2$ formulas and
  counterexamples to source-statement discrepancies

## Source correspondence

Corresponds to `whf19.tex` (`arXiv:2305.00563`):
- Eq.  (lines 77--79): `dickmanMLetters`, `dickmanMArgs`, `dickmanM`,
  `dickmanM_eq_goncharov`, `hasDerivAt_dickmanM`, `mul_deriv_dickmanM`
- Eq. ,  (lines 81--82, 366--377): `theorem1_dickman_expansion`
- Eq. ,  (lines 93--94, 379--384): `theorem2_buchstab_expansion`
- Eq.  (lines 98--100): `buchstabSigma_eq_sum_furryP`,
  `dickmanRho_eq_alternating_sum_furryP`
- Eq.  (lines 102--113): `furryP`, `furryP_one_eq_log`, `furryP_two_eq`
- Eq.  (lines 134--137, 386--391): `furryPArgs`, `theorem3_furryP_nested_sum`
- Eq.  (lines 152--157): `algoPoly`, `algoPoly_coeff_eq_furryP`,
  `algoPoly_eval_one`, `algoPoly_eval_neg_one`
- Eqs. -- (lines 160--164): `furryP_one_four`, `furryP_two_four`,
  `furryP_three_four`
- Eq.  (lines 166--168): `algorithm2_furryP`, `algorithm2_furryP_ceil`
- Lines 200--201 and line 360: `furryP_two_step_repaired`, `furryP_two_alg2_repaired`,
  `errata_line200_counterexample`, `errata_line201_counterexample`,
  `errata_line201_counterexample_ceil`, `errata_line360_counterexample`

## Formalization Notes

Two statement discrepancies in `whf19.tex` (`arXiv:2305.00563`) are
documented and resolved here with compiling counterexamples:
1. Lines 200--201 invert the signs of the $M_{2, n}$ and $\log(n - 1)$ terms in the weight-$2$
   specializations of the integer step and real-argument formulas; see
   `furryP_two_step_repaired`, `furryP_two_alg2_repaired`, `errata_line200_counterexample`,
   `errata_line201_counterexample`, and `errata_line201_counterexample_ceil`.
2. Line 360 omits the differentiation prime on $G_k$ in $(y - a_1) G'_k(\mathbf{a}, y) =
   G_{k - 1}(\mathbf{b}, y)$; see `errata_line360_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2305_00563

open Finset MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Auxiliary Multiple Polylogarithms `dickmanM` -/

section AuxiliaryPolylog

private lemma eq_of_continuousOn_Icc_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) :
    f b = f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    rw [(hderiv c hc).deriv] at hslope
    have hzero : f b - f a = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith

private lemma hasDerivAt_primitive_of_continuousOn_Ioi {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun x ↦ ∫ t in a..x, f t) (f u) u := by
  have hsub : uIcc a u ⊆ Ioi 0 := fun _ ht ↦ lt_of_lt_of_le (lt_min ha hu) ht.1
  exact integral_hasDerivAt_right (hf.mono hsub).intervalIntegrable
    (hf.stronglyMeasurableAtFilter isOpen_Ioi u hu) (hf.continuousAt (Ioi_mem_nhds hu))

/-- Goncharov letter list $[n, n - 1, \dots, n + 1 - j]$ associated to the auxiliary multiple
polylogarithm $M_{j, n}(y)$. -/
def dickmanMLetters (j n : ℕ) : List ℝ :=
  List.ofFn fun i : Fin j ↦ (n : ℝ) - (i : ℕ)

/-- Explicit definition of `dickmanMLetters`. -/
theorem dickmanMLetters_def (j n : ℕ) :
    dickmanMLetters j n = List.ofFn fun i : Fin j ↦ (n : ℝ) - (i : ℕ) :=
  rfl

/-- At weight $0$, `dickmanMLetters` is empty. -/
@[simp, grind =]
theorem dickmanMLetters_zero (n : ℕ) : dickmanMLetters 0 n = [] :=
  rfl

/-- Length of `dickmanMLetters j n`. -/
@[simp]
theorem dickmanMLetters_length (j n : ℕ) : (dickmanMLetters j n).length = j :=
  List.length_ofFn

private lemma dickmanMLetters_succ {j n : ℕ} (hn : 1 ≤ n) :
    dickmanMLetters (j + 1) n = (n : ℝ) :: dickmanMLetters j (n - 1) := by
  simp only [dickmanMLetters_def, List.ofFn_succ, Fin.val_zero, Nat.cast_zero, sub_zero,
    Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 1
  congr 1; funext i
  rw [Nat.cast_sub hn, Nat.cast_one]; ring

/-- Complex argument list $[y / n, n / (n - 1), \dots, (n + 2 - j) / (n + 1 - j)]$ for the
auxiliary multiple polylogarithm $M_{j, n}(y)$. -/
noncomputable def dickmanMArgs : ℕ → ℕ → ℝ → List ℂ
  | 0, _, _ => []
  | j + 1, n, y =>
      ((y / (n : ℝ) : ℝ) : ℂ) ::
        List.ofFn fun i : Fin j ↦
          ((((n : ℝ) - (i : ℕ)) / ((n : ℝ) - 1 - (i : ℕ)) : ℝ) : ℂ)

/-- Explicit recursive definition of `dickmanMArgs`. -/
theorem dickmanMArgs_def (j n : ℕ) (y : ℝ) :
    dickmanMArgs j n y = match j with
      | 0 => []
      | j + 1 =>
          ((y / (n : ℝ) : ℝ) : ℂ) ::
            List.ofFn fun i : Fin j ↦
              ((((n : ℝ) - (i : ℕ)) / ((n : ℝ) - 1 - (i : ℕ)) : ℝ) : ℂ) := by
  cases j <;> rfl

/-- At weight $0$, `dickmanMArgs` is empty. -/
@[simp, grind =]
theorem dickmanMArgs_zero (n : ℕ) (y : ℝ) : dickmanMArgs 0 n y = [] :=
  rfl

private lemma goncharovRatioTail_ofFn_sub (a : ℝ) (m : ℕ) :
    MultipleZeta.goncharovRatioTail a (List.ofFn fun i : Fin m ↦ a - 1 - (i : ℕ)) =
      List.ofFn fun i : Fin m ↦ (((a - (i : ℕ)) / (a - 1 - (i : ℕ)) : ℝ) : ℂ) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, MultipleZeta.goncharovRatioTail_cons, List.ofFn_succ]
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    congr 1
    have hfun : (fun i : Fin m ↦ a - 1 - ((i : ℕ) + 1 : ℝ)) =
        fun i : Fin m ↦ (a - 1) - 1 - (i : ℕ) := funext fun i ↦ by ring
    rw [hfun, ih (a - 1)]
    congr 1; funext i; congr 1; ring

/-- The Goncharov ratio list of `dickmanMLetters j n` at $y$ equals `dickmanMArgs j n y`. -/
theorem goncharovRatios_dickmanMLetters (j n : ℕ) (y : ℝ) :
    MultipleZeta.goncharovRatios (dickmanMLetters j n) y = dickmanMArgs j n y := by
  cases j with
  | zero => simp [dickmanMArgs_zero]
  | succ m =>
    rw [dickmanMLetters_def, List.ofFn_succ, MultipleZeta.goncharovRatios_cons, dickmanMArgs_def]
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    congr 1
    have hfun : (fun i : Fin m ↦ (n : ℝ) - ((i : ℕ) + 1 : ℝ)) =
        fun i : Fin m ↦ (n : ℝ) - 1 - (i : ℕ) := funext fun i ↦ by ring
    rw [hfun, goncharovRatioTail_ofFn_sub]

/-- Auxiliary multiple polylogarithm
$M_{j, n}(y) = \mathrm{Re}\,\mathrm{Li}_{1, \dots, 1}(y/n, n/(n-1), \dots, (n+2-j)/(n+1-j))$,
with $M_{0, n}(y) = 1$. -/
noncomputable def dickmanM (j n : ℕ) (y : ℝ) : ℝ :=
  (MultipleZeta.mvPolylog (List.replicate j 1) (dickmanMArgs j n y)).re

/-- Explicit definition of `dickmanM`. -/
theorem dickmanM_def (j n : ℕ) (y : ℝ) :
    dickmanM j n y = (MultipleZeta.mvPolylog (List.replicate j 1) (dickmanMArgs j n y)).re :=
  rfl

/-- At weight $0$, $M_{0, n}(y) = 1$. -/
@[simp, grind =]
theorem dickmanM_zero (n : ℕ) (y : ℝ) : dickmanM 0 n y = 1 := by
  simp [dickmanM_def]

/-- For positive weight $j > 0$, $M_{j, n}(0) = 0$. -/
theorem dickmanM_zero_right {j n : ℕ} (hj : 0 < j) : dickmanM j n 0 = 0 := by
  cases j with
  | zero => omega
  | succ m => simp [dickmanM_def, dickmanMArgs_def, List.replicate_succ]

/-- At weight $1$, $M_{1, n}(y) = \mathrm{Li}_1(y / n)$ for $n > 1$ and $y \in [0, 1]$. -/
theorem dickmanM_one {n : ℕ} {y : ℝ} (hn : 1 < n) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    dickmanM 1 n y = MultipleZeta.polylog 1 (y / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have habs : |y / (n : ℝ)| < 1 := by
    rw [abs_of_nonneg (div_nonneg hy0 hn_pos.le), div_lt_one hn_pos]; linarith
  rw [dickmanM_def, dickmanMArgs_def]
  simp only [List.replicate_succ, List.replicate_zero, List.ofFn_zero,
    MultipleZeta.mvPolylog_singleton_ofReal habs, Complex.ofReal_re]

/-- At weight $1$, $M_{1, n}(y) = -\log(1 - y / n)$ for $n > 1$ and $y \in [0, 1]$. -/
theorem dickmanM_one_eq_neg_log {n : ℕ} {y : ℝ} (hn : 1 < n) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    dickmanM 1 n y = -Real.log (1 - y / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have habs : |y / (n : ℝ)| < 1 := by
    rw [abs_of_nonneg (div_nonneg hy0 hn_pos.le), div_lt_one hn_pos]; linarith
  rw [dickmanM_one hn hy0 hy1, MultipleZeta.polylog_one_eq_neg_log habs]

private lemma dickmanMLetters_ge_two {j n : ℕ} (hjn : j < n) {a : ℝ}
    (ha : a ∈ dickmanMLetters j n) : (2 : ℝ) ≤ a := by
  rw [dickmanMLetters_def, List.mem_ofFn] at ha
  rcases ha with ⟨i, rfl⟩
  have hcast : ((i : ℕ) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : (i : ℕ) + 2 ≤ n)
  linarith

private lemma dickmanM_eq_goncharov_of_abs_lt {j n : ℕ} (hjn : j < n) {y : ℝ} (hy : |y| < 2) :
    dickmanM j n y = (-1 : ℝ) ^ j * MultipleZeta.goncharovIntegral (dickmanMLetters j n) y := by
  have habs : ∀ a ∈ dickmanMLetters j n, |y| < |a| := fun a ha ↦ by
    have h2 : (2 : ℝ) ≤ a := dickmanMLetters_ge_two hjn ha
    rw [abs_of_pos (by linarith : 0 < a)]
    linarith
  have hdict := MultipleZeta.neg_one_pow_mul_goncharovIntegral_eq_mvPolylog_re_of_abs_lt habs
  rw [dickmanMLetters_length, goncharovRatios_dickmanMLetters] at hdict
  exact hdict.symm

/-- Goncharov iterated-integral representation of $M_{j, n}(y)$: for $j < n$ and $y \in [0, 1]$,
$M_{j, n}(y) = (-1)^j G(n, n - 1, \dots, n + 1 - j; y)$. -/
theorem dickmanM_eq_goncharov {j n : ℕ} (hjn : j < n) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    dickmanM j n y = (-1 : ℝ) ^ j * MultipleZeta.goncharovIntegral (dickmanMLetters j n) y :=
  dickmanM_eq_goncharov_of_abs_lt hjn (by rw [abs_of_nonneg hy0]; linarith)

/-- Continuity of $y \mapsto M_{j, n}(y)$ on $[0, 1]$ whenever $j < n$. -/
theorem continuousOn_dickmanM {j n : ℕ} (hjn : j < n) :
    ContinuousOn (dickmanM j n) (Icc 0 1) := by
  have hcont : ContinuousOn
      (fun y ↦ (-1 : ℝ) ^ j * MultipleZeta.goncharovIntegral (dickmanMLetters j n) y)
      (Icc 0 1) :=
    continuousOn_const.mul (MultipleZeta.continuousOn_goncharovIntegral ⟨le_rfl, zero_le_one⟩
      (convex_Icc 0 1) fun a ha haI ↦ by linarith [dickmanMLetters_ge_two hjn ha, haI.2])
  exact hcont.congr fun y hy ↦ dickmanM_eq_goncharov hjn hy.1 hy.2

/-- Differential recurrence for $M_{j, n}(y)$: for $1 \le j < n$ and $y \in [0, 1]$,
$\frac{d}{dy} M_{j, n}(y) = M_{j - 1, n - 1}(y) / (n - y)$. -/
theorem hasDerivAt_dickmanM {j n : ℕ} (hj : 1 ≤ j) (hjn : j < n) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) :
    HasDerivAt (dickmanM j n) (dickmanM (j - 1) (n - 1) y / ((n : ℝ) - y)) y := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hmn : m < n - 1 := by omega
  let I : Set ℝ := Ioo (-2) 2
  have h0I : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hyI : y ∈ I := ⟨by linarith, by linarith⟩
  have havoid : ∀ a ∈ dickmanMLetters (m + 1) n, a ∉ I := fun a ha haI ↦ by
    linarith [dickmanMLetters_ge_two hjn ha, haI.2]
  have hlet : dickmanMLetters (m + 1) n = (n : ℝ) :: dickmanMLetters m (n - 1) :=
    dickmanMLetters_succ hn1
  have hgon := MultipleZeta.hasDerivAt_goncharovIntegral (a := (n : ℝ))
    (rest := dickmanMLetters m (n - 1)) isOpen_Ioo h0I (convex_Ioo (-2) 2)
    (hlet ▸ havoid) hyI
  have heq : dickmanM (m + 1) n =ᶠ[𝓝 y]
      fun t ↦ (-1 : ℝ) ^ (m + 1) * MultipleZeta.goncharovIntegral
        ((n : ℝ) :: dickmanMLetters m (n - 1)) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hyI] with t ht
    rw [← hlet, dickmanM_eq_goncharov_of_abs_lt hjn (abs_lt.mpr ht)]
  refine ((hgon.const_mul ((-1 : ℝ) ^ (m + 1))).congr_of_eventuallyEq heq).congr_deriv ?_
  have hny : (n : ℝ) - y ≠ 0 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hyn : y - (n : ℝ) ≠ 0 := by intro h; apply hny; linarith
  rw [Nat.add_sub_cancel, dickmanM_eq_goncharov hmn hy0 hy1, pow_succ]
  field_simp [hny, hyn]; ring

/-- Multiplicative form of the differential recurrence for $M_{j, n}(y)$: for $1 \le j < n$ and
$y \in [0, 1]$, $(n - y) M'_{j, n}(y) = M_{j - 1, n - 1}(y)$. -/
theorem mul_deriv_dickmanM {j n : ℕ} (hj : 1 ≤ j) (hjn : j < n) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) :
    ((n : ℝ) - y) * deriv (dickmanM j n) y = dickmanM (j - 1) (n - 1) y := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  rw [(hasDerivAt_dickmanM hj hjn hy0 hy1).deriv, mul_div_cancel₀ _ (by linarith)]

end AuxiliaryPolylog

/-! ### Delay-Equation Descent and Unit-Step Expansions of $\rho$ and $\sigma$ -/

section ExpansionTheorems

private lemma dde_dickmanM_expansion {N : ℕ} {c : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 (N : ℝ)))
    (hf_init : ∀ u, 0 ≤ u → u ≤ 1 → f u = 1)
    (hf_deriv : ∀ u, 1 < u → u < (N : ℝ) → HasDerivAt f (c * f (u - 1) / u) u)
    {n : ℕ} (hn : 0 < n) (hnN : n ≤ N) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    f ((n : ℝ) - y) =
      f (n : ℝ) +
        ∑ j ∈ Finset.Ico 1 n, (-c) ^ j * f ((n - j : ℕ) : ℝ) * dickmanM j n y := by
  induction n, hn using Nat.le_induction generalizing y with
  | base =>
    simp only [Nat.cast_one, Finset.Ico_self, Finset.sum_empty, add_zero]
    rw [hf_init (1 - y) (by linarith) (by linarith), hf_init 1 zero_le_one le_rfl]
  | succ n hn ih =>
    have hnN' : n ≤ N := Nat.le_of_succ_le hnN
    let g : ℝ → ℝ := fun t ↦
      f ((n + 1 : ℕ) - t) -
        (f (n + 1 : ℕ) +
          ∑ j ∈ Finset.Ico 1 (n + 1),
            (-c) ^ j * f ((n + 1 - j : ℕ) : ℝ) * dickmanM j (n + 1) t)
    have hg0 : g 0 = 0 := by
      have hsum0 : ∑ j ∈ Finset.Ico 1 (n + 1),
          (-c) ^ j * f ((n + 1 - j : ℕ) : ℝ) * dickmanM j (n + 1) 0 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [dickmanM_zero_right (Finset.mem_Ico.mp hj).1, mul_zero]
      simp [g, hsum0]
    have hg_cont : ContinuousOn g (Icc 0 1) := by
      have hleft : ContinuousOn (fun t : ℝ ↦ f ((n + 1 : ℕ) - t)) (Icc 0 1) :=
        hf_cont.comp (continuousOn_const.sub continuousOn_id) fun t ht ↦ by
          have hn_le : ((n + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          exact ⟨by push_cast; linarith [ht.2], by linarith [ht.1]⟩
      have hsum : ContinuousOn (fun t : ℝ ↦
          ∑ j ∈ Finset.Ico 1 (n + 1),
            (-c) ^ j * f ((n + 1 - j : ℕ) : ℝ) * dickmanM j (n + 1) t) (Icc 0 1) :=
        continuousOn_finsetSum _ fun j hj ↦
          continuousOn_const.mul (continuousOn_dickmanM (Finset.mem_Ico.mp hj).2)
      exact hleft.sub (continuousOn_const.add hsum)
    have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 t := by
      intro t ht
      have hnt_gt : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) - t := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast; linarith [ht.2]
      have hnt_lt : ((n + 1 : ℕ) : ℝ) - t < (N : ℝ) := by
        have hn_le : ((n + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
        linarith [ht.1]
      have hfd : HasDerivAt (fun x : ℝ ↦ f (((n + 1 : ℕ) : ℝ) - x))
          ((c * f (((n + 1 : ℕ) : ℝ) - t - 1) / (((n + 1 : ℕ) : ℝ) - t)) * (-1)) t :=
        (hf_deriv _ hnt_gt hnt_lt).comp t ((hasDerivAt_id t).const_sub ((n + 1 : ℕ) : ℝ))
      have hsum_d : HasDerivAt (fun x : ℝ ↦
          ∑ j ∈ Finset.Ico 1 (n + 1),
            (-c) ^ j * f ((n + 1 - j : ℕ) : ℝ) * dickmanM j (n + 1) x)
          (∑ j ∈ Finset.Ico 1 (n + 1),
            (-c) ^ j * f ((n + 1 - j : ℕ) : ℝ) *
              (dickmanM (j - 1) n t / (((n + 1 : ℕ) : ℝ) - t))) t := by
        refine HasDerivAt.fun_sum fun j hj ↦ ?_
        have hd := hasDerivAt_dickmanM (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
          ht.1.le ht.2.le
        rw [Nat.add_sub_cancel] at hd
        exact hd.const_mul _
      refine (hfd.sub (hsum_d.const_add _)).congr_deriv ?_
      have hsplit : ∑ j ∈ Finset.Ico 1 (n + 1),
          (-c) ^ j * f ((n + 1 - j : ℕ) : ℝ) *
            (dickmanM (j - 1) n t / (((n + 1 : ℕ) : ℝ) - t)) =
          ((-c) * (f (n : ℝ) +
            ∑ k ∈ Finset.Ico 1 n, (-c) ^ k * f ((n - k : ℕ) : ℝ) * dickmanM k n t)) /
            (((n + 1 : ℕ) : ℝ) - t) := by
        have h1 : Finset.Ico 1 (n + 1) = insert 1 (Finset.Ico 2 (n + 1)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), Nat.add_sub_cancel, Nat.sub_self, dickmanM_zero,
          pow_one]
        have hreindex : ∑ j ∈ Finset.Ico 2 (n + 1),
            (-c) ^ j * f ((n + 1 - j : ℕ) : ℝ) *
              (dickmanM (j - 1) n t / (((n + 1 : ℕ) : ℝ) - t)) =
            ∑ k ∈ Finset.Ico 1 n,
              (-c) * ((-c) ^ k * f ((n - k : ℕ) : ℝ) * dickmanM k n t) /
                (((n + 1 : ℕ) : ℝ) - t) := by
          refine Finset.sum_bij (fun j _ ↦ j - 1)
            (fun j hj ↦ by simp only [Finset.mem_Ico] at hj ⊢; omega)
            (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
            (fun k hk ↦ ⟨k + 1, by simp only [Finset.mem_Ico] at hk ⊢; omega, by omega⟩)
            fun j hj ↦ ?_
          have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
          rw [show n + 1 - j = n - (j - 1) by omega,
            show (-c) ^ j = (-c) * (-c) ^ (j - 1) by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
          ring
        rw [hreindex, ← Finset.sum_div, ← Finset.mul_sum]; ring
      rw [hsplit, ← ih hnN' ht.1.le ht.2.le,
        show ((n + 1 : ℕ) : ℝ) - t - 1 = (n : ℝ) - t by push_cast; ring]
      ring
    exact sub_eq_zero.mp ((eq_of_continuousOn_Icc_hasDerivAt_zero hy0
      (hg_cont.mono fun t ht ↦ ⟨ht.1, ht.2.trans hy1⟩)
      fun t ht ↦ hg_deriv t ⟨ht.1, ht.2.trans_le hy1⟩).trans hg0)

/-- Unit-step expansion of the Dickman--de Bruijn function in auxiliary multiple polylogarithms:
for every integer $n > 0$ and $y \in [0, 1]$,
$\rho(n - y) = \rho(n) + \sum_{j = 1}^{n - 1} \rho(n - j) M_{j, n}(y)$. -/
theorem theorem1_dickman_expansion {n : ℕ} (hn : 0 < n) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    dickmanRho ((n : ℝ) - y) =
      dickmanRho (n : ℝ) +
        ∑ j ∈ Finset.Ico 1 n, dickmanRho ((n - j : ℕ) : ℝ) * dickmanM j n y := by
  simpa using dde_dickmanM_expansion (N := n) (c := -1) (f := dickmanRho)
    continuous_dickmanRho.continuousOn (fun _ _ hu1 ↦ dickmanRho_of_le_one hu1)
    (fun u hu _ ↦ by simpa [neg_one_mul, neg_div] using hasDerivAt_dickmanRho hu)
    hn le_rfl hy0 hy1

/-- Unit-step expansion of the integrated Buchstab function in auxiliary multiple polylogarithms:
for every integer $n > 0$ and $y \in [0, 1]$,
$\sigma(n - y) = \sigma(n) + \sum_{j = 1}^{n - 1} (-1)^j \sigma(n - j) M_{j, n}(y)$. -/
theorem theorem2_buchstab_expansion {n : ℕ} (hn : 0 < n) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    SmoothNumbers.buchstabSigma ((n : ℝ) - y) =
      SmoothNumbers.buchstabSigma (n : ℝ) +
        ∑ j ∈ Finset.Ico 1 n,
          (-1 : ℝ) ^ j * SmoothNumbers.buchstabSigma ((n - j : ℕ) : ℝ) * dickmanM j n y := by
  simpa using dde_dickmanM_expansion (N := n) (c := 1) (f := SmoothNumbers.buchstabSigma)
    SmoothNumbers.continuous_buchstabSigma.continuousOn
    (fun _ _ hu1 ↦ SmoothNumbers.buchstabSigma_of_le_one hu1)
    (fun u hu _ ↦ by simpa [one_mul] using SmoothNumbers.hasDerivAt_buchstabSigma hu)
    hn le_rfl hy0 hy1

end ExpansionTheorems

/-! ### Dickman Multiple Polylogarithms `furryP` and Nested-Sum Representation -/

section FurryProbabilities

/-- Dickman multiple polylogarithm / Furry probability function $P_k : \mathbb{R} \to \mathbb{R}$
defined recursively by $P_0(u) = \mathbf{1}_{u \ge 0}$ and
$P_{k + 1}(u) = \int_{k + 1}^u \frac{P_k(t - 1)}{t}\,dt$ for $u > k + 1$ (and $0$ for
$u \le k + 1$). -/
noncomputable def furryP : ℕ → ℝ → ℝ
  | 0, u => if 0 ≤ u then 1 else 0
  | k + 1, u =>
      if u ≤ (k + 1 : ℝ) then 0 else ∫ t in (k + 1 : ℝ)..u, furryP k (t - 1) / t

/-- Explicit recursive definition of `furryP`. -/
theorem furryP_def (k : ℕ) (u : ℝ) :
    furryP k u = match k with
      | 0 => if 0 ≤ u then 1 else 0
      | k + 1 =>
          if u ≤ (k + 1 : ℝ) then 0 else ∫ t in (k + 1 : ℝ)..u, furryP k (t - 1) / t := by
  cases k <;> rfl

private lemma furryP_succ (k : ℕ) (u : ℝ) :
    furryP (k + 1) u =
      if u ≤ (k + 1 : ℝ) then 0 else ∫ t in (k + 1 : ℝ)..u, furryP k (t - 1) / t :=
  rfl

/-- At weight $0$, $P_0(u) = 1$ for every $u \ge 0$. -/
theorem furryP_zero_of_nonneg {u : ℝ} (hu : 0 ≤ u) : furryP 0 u = 1 := by
  simp [furryP_def, hu]

/-- Support vanishing: for $k \ge 1$ and $u \le k$, $P_k(u) = 0$. -/
theorem furryP_of_le {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : u ≤ (k : ℝ)) : furryP k u = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hu' : u ≤ (m + 1 : ℝ) := by simpa using hu
  simp [furryP_succ, hu']

/-- Boundary condition: for $k \ge 1$, $P_k(k) = 0$. -/
theorem furryP_self {k : ℕ} (hk : 1 ≤ k) : furryP k (k : ℝ) = 0 :=
  furryP_of_le hk le_rfl

/-- Integral recurrence for $P_{k + 1}$: for every $k \in \mathbb{N}$ and $u \ge k + 1$,
$P_{k + 1}(u) = \int_{k + 1}^u \frac{P_k(t - 1)}{t}\,dt$. -/
theorem furryP_eq_integral (k : ℕ) {u : ℝ} (hu : (k + 1 : ℝ) ≤ u) :
    furryP (k + 1) u = ∫ t in (k + 1 : ℝ)..u, furryP k (t - 1) / t := by
  rw [furryP_succ]
  split_ifs with hle
  · simp [le_antisymm hle hu]
  · rfl

/-- Closed form at weight $1$: for every $u \ge 1$, $P_1(u) = \log u$. -/
theorem furryP_one_eq_log {u : ℝ} (hu : 1 ≤ u) : furryP 1 u = Real.log u := by
  rw [furryP_eq_integral 0 (by simpa using hu)]
  have hcongr : (∫ t in (1 : ℝ)..u, furryP 0 (t - 1) / t) = ∫ t in (1 : ℝ)..u, t⁻¹ := by
    refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hu] at ht
    rw [furryP_zero_of_nonneg (by linarith [ht.1]), one_div]
  have h0 : (0 : ℝ) ∉ uIcc 1 u := by rw [uIcc_of_le hu]; intro h; linarith [h.1]
  simpa using hcongr.trans (by rw [integral_inv h0, div_one])

/-- Global continuity of $P_k$ on $\mathbb{R}$ for every positive weight $k \ge 1$. -/
theorem continuous_furryP {k : ℕ} (hk : 1 ≤ k) : Continuous (furryP k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have heq : furryP 1 = fun u : ℝ ↦ if u ≤ 1 then 0 else Real.log (max u 1) := by
      ext u; split_ifs with hle
      · exact furryP_of_le le_rfl (by simpa using hle)
      · rw [furryP_one_eq_log (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)]
    rw [heq]
    have hlog : Continuous (fun u : ℝ ↦ Real.log (max u 1)) :=
      (continuous_id.max continuous_const).log fun u ↦ by dsimp; linarith [le_max_right u (1 : ℝ)]
    exact Continuous.if_le continuous_const hlog continuous_id continuous_const fun u hu ↦ by
      simp [hu]
  | succ k hk ih =>
    have hf_cont : ContinuousOn (fun t : ℝ ↦ furryP k (t - 1) / t) (Ioi 0) :=
      (ih.comp (continuous_id.sub continuous_const)).continuousOn.div continuousOn_id
        fun _ ht ↦ ne_of_gt ht
    have hk_pos : 0 < (k + 1 : ℝ) := by positivity
    let g : ℝ → ℝ := fun u ↦ ∫ t in (k + 1 : ℝ)..max u (k + 1 : ℝ), furryP k (t - 1) / t
    have hprim : ContinuousOn (fun x : ℝ ↦ ∫ t in (k + 1 : ℝ)..x, furryP k (t - 1) / t) (Ioi 0) :=
      fun _ hx ↦ (hasDerivAt_primitive_of_continuousOn_Ioi hf_cont hk_pos hx).continuousAt
        |>.continuousWithinAt
    have hg_cont : Continuous g :=
      hprim.comp_continuous (continuous_id.max continuous_const)
        fun u ↦ lt_of_lt_of_le hk_pos (le_max_right u (k + 1 : ℝ))
    have heq : furryP (k + 1) = fun u ↦ if u ≤ (k + 1 : ℝ) then 0 else g u := by
      ext u; rw [furryP_succ]
      split_ifs with h
      · rfl
      · simp [g, max_eq_left (le_of_not_ge h)]
    rw [heq]
    exact Continuous.if_le continuous_const hg_cont continuous_id continuous_const fun u hu ↦ by
      simp [g, hu]

/-- Delay differential equation for $P_{k + 1}$ across the entire ray $(1, \infty)$: for every
$k \in \mathbb{N}$ and $u > 1$, $P_{k + 1}$ has derivative $P_k(u - 1) / u$ at $u$. -/
theorem hasDerivAt_furryP_of_one_lt (k : ℕ) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (furryP (k + 1)) (furryP k (u - 1) / u) u := by
  cases k with
  | zero =>
    have heq : furryP 1 =ᶠ[𝓝 u] Real.log := by
      filter_upwards [Ioi_mem_nhds hu] with x hx
      exact furryP_one_eq_log (le_of_lt hx)
    refine ((Real.hasDerivAt_log (zero_lt_one.trans hu).ne').congr_of_eventuallyEq heq)
      |>.congr_deriv ?_
    rw [furryP_zero_of_nonneg (by linarith), one_div]
  | succ m =>
    have hk1 : 1 ≤ m + 1 := Nat.succ_pos m
    set a : ℝ := ((m + 1 : ℕ) : ℝ) + 1
    have ha_pos : 0 < a := by positivity
    have hf_cont : ContinuousOn (fun t : ℝ ↦ furryP (m + 1) (t - 1) / t) (Ioi 0) :=
      ((continuous_furryP hk1).comp (continuous_id.sub continuous_const)).continuousOn.div
        continuousOn_id fun _ ht ↦ ne_of_gt ht
    rcases lt_trichotomy u a with hlt | rfl | hgt
    · have heq : furryP (m + 1 + 1) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        have hx' : x < ((m + 1 : ℕ) : ℝ) + 1 := hx
        exact furryP_of_le (by omega) (by push_cast at hx' ⊢; linarith)
      have hz : furryP (m + 1) (u - 1) = 0 :=
        furryP_of_le hk1 (by dsimp [a] at hlt; linarith)
      simpa [hz] using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq
    · have hleft : HasDerivWithinAt (furryP (m + 1 + 1)) 0 (Iic a) a :=
        (hasDerivWithinAt_const a (Iic a) (0 : ℝ)).congr
          (fun x hx ↦ furryP_of_le (by omega) (by
            have hx' : x ≤ ((m + 1 : ℕ) : ℝ) + 1 := hx
            push_cast at hx' ⊢; exact hx'))
          (furryP_of_le (by omega) (by dsimp [a]; push_cast; exact le_rfl))
      have hright : HasDerivWithinAt (furryP (m + 1 + 1)) 0 (Ici a) a := by
        have hprim := hasDerivAt_primitive_of_continuousOn_Ioi hf_cont ha_pos ha_pos
        have hval : furryP (m + 1) (a - 1) / a = 0 := by
          rw [show a - 1 = ((m + 1 : ℕ) : ℝ) by dsimp [a]; ring, furryP_self hk1, zero_div]
        rw [hval] at hprim
        exact hprim.hasDerivWithinAt.congr (fun x hx ↦ furryP_eq_integral (m + 1) hx)
          (furryP_eq_integral (m + 1) le_rfl)
      have hall : HasDerivAt (furryP (m + 1 + 1)) 0 a := by
        have hunion := hleft.union hright
        rw [Iic_union_Ici] at hunion
        exact hasDerivWithinAt_univ.mp hunion
      have hval : furryP (m + 1) (a - 1) / a = 0 := by
        rw [show a - 1 = ((m + 1 : ℕ) : ℝ) by dsimp [a]; ring, furryP_self hk1, zero_div]
      rwa [hval]
    · have hprim := hasDerivAt_primitive_of_continuousOn_Ioi hf_cont ha_pos (ha_pos.trans hgt)
      have heq : furryP (m + 1 + 1) =ᶠ[𝓝 u]
          fun x ↦ ∫ t in a..x, furryP (m + 1) (t - 1) / t := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        exact furryP_eq_integral (m + 1) (le_of_lt hx)
      exact hprim.congr_of_eventuallyEq heq

/-- Delay differential equation for $P_{k + 1}$ on its open support $(k + 1, \infty)$:
for every $k \in \mathbb{N}$ and $u > k + 1$, $P_{k + 1}$ has derivative $P_k(u - 1) / u$ at $u$.
-/
theorem hasDerivAt_furryP (k : ℕ) {u : ℝ} (hu : (k + 1 : ℝ) < u) :
    HasDerivAt (furryP (k + 1)) (furryP k (u - 1) / u) u :=
  hasDerivAt_furryP_of_one_lt k (lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) k]) hu)

/-- Multiplicative delay differential equation: for every $k \in \mathbb{N}$ and $u > k + 1$,
$u P'_{k + 1}(u) = P_k(u - 1)$. -/
theorem mul_deriv_furryP (k : ℕ) {u : ℝ} (hu : (k + 1 : ℝ) < u) :
    u * deriv (furryP (k + 1)) u = furryP k (u - 1) := by
  have hu0 : 0 < u := lt_trans (by positivity) hu
  rw [(hasDerivAt_furryP k hu).deriv, mul_div_cancel₀ _ hu0.ne']

/-- Nonnegativity of $P_k(u)$ for all $k \in \mathbb{N}$ and $u \in \mathbb{R}$. -/
theorem furryP_nonneg (k : ℕ) (u : ℝ) : 0 ≤ furryP k u := by
  induction k generalizing u with
  | zero => rw [furryP_def]; split_ifs <;> norm_num
  | succ k ih =>
    rw [furryP_succ]
    split_ifs with hle
    · exact le_rfl
    · refine intervalIntegral.integral_nonneg (le_of_not_ge hle) fun t ht ↦ ?_
      exact div_nonneg (ih (t - 1)) (lt_of_lt_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1) ht.1).le

private lemma continuousOn_furryP_sub_one_div (k : ℕ) :
    ContinuousOn (fun t : ℝ ↦ furryP k (t - 1) / t) (Ici (k + 1 : ℝ)) := by
  cases k with
  | zero =>
    refine ((continuousOn_const (c := (1 : ℝ))).div continuousOn_id fun t ht ↦ ?_).congr
      fun t ht ↦ ?_
    · have ht1 : (1 : ℝ) ≤ t := by simpa using ht
      dsimp; linarith
    · dsimp; rw [furryP_zero_of_nonneg (by simpa using (sub_nonneg.mpr ht))]
  | succ m =>
    exact ((continuous_furryP (Nat.succ_pos m)).comp
      (continuous_id.sub continuous_const)).continuousOn.div continuousOn_id fun t ht ↦
      (lt_of_lt_of_le (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1) ht).ne'

/-- Strict positivity of $P_k(u)$ on its open support: for every $k \in \mathbb{N}$ and $u > k$,
$P_k(u) > 0$. -/
theorem furryP_pos {k : ℕ} {u : ℝ} (hu : (k : ℝ) < u) : 0 < furryP k u := by
  induction k generalizing u with
  | zero => rw [furryP_zero_of_nonneg (by simpa using hu.le)]; exact zero_lt_one
  | succ k ih =>
    have hu' : (k + 1 : ℝ) < u := by simpa using hu
    rw [furryP_eq_integral k hu'.le]
    have hcont : ContinuousOn (fun t : ℝ ↦ furryP k (t - 1) / t) (Icc (k + 1 : ℝ) u) :=
      (continuousOn_furryP_sub_one_div k).mono fun _ ht ↦ ht.1
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine intervalIntegral.integral_pos hu' hcont
      (fun t ht ↦ div_nonneg (furryP_nonneg k (t - 1)) (hk_pos.trans_le ht.1.le).le)
      ⟨u, ⟨hu'.le, le_rfl⟩, div_pos (ih (by linarith)) (hk_pos.trans hu')⟩

/-- Strict monotonicity of $P_k$ on $[k, \infty)$ for every positive weight $k \ge 1$. -/
theorem strictMonoOn_furryP {k : ℕ} (hk : 1 ≤ k) : StrictMonoOn (furryP k) (Ici (k : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  intro a ha b hb hab
  have ha' : (m + 1 : ℝ) ≤ a := by simpa using ha
  have hb' : (m + 1 : ℝ) ≤ b := by simpa using hb
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [furryP_eq_integral m ha', furryP_eq_integral m hb']
  have hcont_ab : ContinuousOn (fun t : ℝ ↦ furryP m (t - 1) / t) (Icc a b) :=
    (continuousOn_furryP_sub_one_div m).mono fun _ ht ↦ ha'.trans ht.1
  have hcont_ma : ContinuousOn (fun t : ℝ ↦ furryP m (t - 1) / t) (uIcc (m + 1 : ℝ) a) := by
    rw [uIcc_of_le ha']; exact (continuousOn_furryP_sub_one_div m).mono fun _ ht ↦ ht.1
  have hcont_ab' : ContinuousOn (fun t : ℝ ↦ furryP m (t - 1) / t) (uIcc a b) := by
    rwa [uIcc_of_le hab.le]
  have hadj := integral_add_adjacent_intervals (μ := volume)
    hcont_ma.intervalIntegrable hcont_ab'.intervalIntegrable
  have hpos : 0 < ∫ t in a..b, furryP m (t - 1) / t :=
    intervalIntegral.integral_pos hab hcont_ab
      (fun t ht ↦ div_nonneg (furryP_nonneg m (t - 1)) (hm_pos.trans_le (ha'.trans ht.1.le)).le)
      ⟨b, ⟨hab.le, le_rfl⟩, div_pos (furryP_pos (by linarith)) (hm_pos.trans_le hb')⟩
  linarith

/-- Closed dilogarithmic form at weight $2$: for every $u \ge 2$,
$P_2(u) = \frac{(\log u)^2 - \mathrm{Li}_2(1)}{2} + \mathrm{Li}_2(1 / u)$. -/
theorem furryP_two_eq {u : ℝ} (hu : 2 ≤ u) :
    furryP 2 u =
      (Real.log u ^ 2 - MultipleZeta.polylog 2 1) / 2 + MultipleZeta.polylog 2 (1 / u) := by
  let g : ℝ → ℝ := fun t ↦
    furryP 2 t -
      ((Real.log t ^ 2 - MultipleZeta.polylog 2 1) / 2 + MultipleZeta.polylog 2 (1 / t))
  have hg2 : g 2 = 0 := by
    dsimp only [g]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, furryP_self (by omega)]
    norm_num [MultipleZeta.polylog_two_one, MultipleZeta.polylog_two_one_half]
    ring
  have hg_cont : ContinuousOn g (Icc 2 u) := by
    have hlog : ContinuousOn Real.log (Icc 2 u) :=
      continuousOn_id.log fun t ht ↦ by dsimp; linarith [ht.1]
    have hinv : ContinuousOn (fun t : ℝ ↦ 1 / t) (Icc 2 u) :=
      continuousOn_const.div continuousOn_id fun t ht ↦ by linarith [ht.1]
    have hli : ContinuousOn (fun t : ℝ ↦ MultipleZeta.polylog 2 (1 / t)) (Icc 2 u) :=
      (MultipleZeta.continuousOn_polylog_of_two_le le_rfl).comp hinv fun t ht ↦
        ⟨by linarith [div_nonneg zero_le_one (by linarith [ht.1] : (0 : ℝ) ≤ t)],
          (div_le_one (by linarith [ht.1])).mpr (by linarith [ht.1])⟩
    exact (continuous_furryP (by omega)).continuousOn.sub
      (((hlog.pow 2).sub continuousOn_const |>.div_const 2).add hli)
  have hg_deriv : ∀ t ∈ Ioo (2 : ℝ) u, HasDerivAt g 0 t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 1 < t - 1 := by linarith [ht.1]
    have hinv_ne : 1 / t ≠ 0 := one_div_ne_zero ht0.ne'
    have hinv_abs : |1 / t| < 1 := by
      rw [abs_of_pos (one_div_pos.mpr ht0), div_lt_one ht0]; linarith [ht.1]
    have h1 : HasDerivAt (furryP 2) (Real.log (t - 1) / t) t := by
      have h := hasDerivAt_furryP 1 (by norm_num; exact ht.1)
      rwa [furryP_one_eq_log ht1.le] at h
    have h2 : HasDerivAt (fun x : ℝ ↦ (Real.log x ^ 2 - MultipleZeta.polylog 2 1) / 2)
        (Real.log t / t) t := by
      refine ((((Real.hasDerivAt_log ht0.ne').pow 2).sub_const _).div_const 2).congr_deriv ?_
      rw [pow_one]; field_simp [ht0.ne']; ring
    have hinv_d : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(t ^ 2)⁻¹) t :=
      (hasDerivAt_inv ht0.ne').congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ one_div x)
    have h3 : HasDerivAt (fun x : ℝ ↦ MultipleZeta.polylog 2 (1 / x))
        ((-Real.log (1 - 1 / t) / (1 / t)) * (-(t ^ 2)⁻¹)) t :=
      HasDerivAt.comp (h₂ := MultipleZeta.polylog 2) t
        (MultipleZeta.hasDerivAt_polylog_two hinv_ne hinv_abs) hinv_d
    refine (h1.sub (h2.add h3)).congr_deriv ?_
    have hsub_ne : 1 - 1 / t ≠ 0 := by
      have hpos : 0 < (t - 1) / t := div_pos (by linarith [ht.1]) ht0
      rw [show 1 - 1 / t = (t - 1) / t by field_simp [ht0.ne']]
      exact hpos.ne'
    have hlog_sum : Real.log t + Real.log (1 - 1 / t) = Real.log (t - 1) := by
      rw [← Real.log_mul ht0.ne' hsub_ne, show t * (1 - 1 / t) = t - 1 by field_simp [ht0.ne']]
    have hsimp : (-Real.log (1 - 1 / t) / (1 / t)) * -(t ^ 2)⁻¹ = Real.log (1 - 1 / t) / t := by
      field_simp [ht0.ne']
    rw [hsimp, ← add_div, hlog_sum, sub_self]
  exact sub_eq_zero.mp ((eq_of_continuousOn_Icc_hasDerivAt_zero hu hg_cont hg_deriv).trans hg2)

private lemma continuousOn_furryP_param (N : ℕ) (c : ℝ) :
    ContinuousOn (fun u : ℝ ↦ ∑ k ∈ Finset.range N, furryP k u * c ^ k) (Ici 0) := by
  refine continuousOn_finsetSum _ fun k _ ↦ ?_
  cases k with
  | zero =>
    refine (continuousOn_const (c := (1 : ℝ))).congr fun u hu ↦ ?_
    rw [furryP_zero_of_nonneg hu, pow_zero, mul_one]
  | succ m =>
    exact (continuous_furryP (Nat.succ_pos m)).continuousOn.mul continuousOn_const

private lemma furryP_param_init {N : ℕ} (hN : 1 ≤ N) (c : ℝ) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    ∑ k ∈ Finset.range N, furryP k u * c ^ k = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ', furryP_zero_of_nonneg hu0, pow_zero, mul_one]
  have hz : ∑ k ∈ Finset.range m, furryP (k + 1) u * c ^ (k + 1) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [furryP_of_le (Nat.succ_pos k) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]),
        zero_mul]
  rw [hz, zero_add]

private lemma hasDerivAt_furryP_param {N : ℕ} (hN : 1 ≤ N) (c : ℝ) {u : ℝ} (hu1 : 1 < u)
    (huN : u ≤ (N : ℝ)) :
    HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.range N, furryP k x * c ^ k)
      (c * (∑ k ∈ Finset.range N, furryP k (u - 1) * c ^ k) / u) u := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hfun : (fun x : ℝ ↦ ∑ k ∈ Finset.range (m + 1), furryP k x * c ^ k) =
      fun x : ℝ ↦ (∑ k ∈ Finset.range m, furryP (k + 1) x * c ^ (k + 1)) + furryP 0 x * c ^ 0 :=
    funext fun x ↦ Finset.sum_range_succ' _ m
  rw [hfun]
  have hd0 : HasDerivAt (fun x : ℝ ↦ furryP 0 x * c ^ 0) 0 u := by
    have heq : (fun x : ℝ ↦ furryP 0 x * c ^ 0) =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (zero_lt_one.trans hu1)] with x hx
      rw [furryP_zero_of_nonneg hx.le, pow_zero, mul_one]
    exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq heq
  have hd_sum : HasDerivAt
      (fun x : ℝ ↦ ∑ k ∈ Finset.range m, furryP (k + 1) x * c ^ (k + 1))
      (∑ k ∈ Finset.range m, (furryP k (u - 1) / u) * c ^ (k + 1)) u :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_furryP_of_one_lt k hu1).mul_const _
  refine (hd_sum.add hd0).congr_deriv ?_
  rw [add_zero]
  have hlast : ∑ k ∈ Finset.range (m + 1), furryP k (u - 1) * c ^ k =
      ∑ k ∈ Finset.range m, furryP k (u - 1) * c ^ k := by
    rw [Finset.sum_range_succ]
    cases m with
    | zero => exfalso; norm_num at huN; linarith
    | succ r =>
      have hle : u - 1 ≤ ((r + 1 : ℕ) : ℝ) := by push_cast at huN ⊢; linarith
      rw [furryP_of_le (Nat.succ_pos r) hle, zero_mul, add_zero]
  rw [hlast, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ']; ring

private lemma dde_eq_of_init_of_deriv {N : ℕ} {c : ℝ} {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 (N : ℝ)))
    (hg_cont : ContinuousOn g (Icc 0 (N : ℝ)))
    (hinit : ∀ u, 0 ≤ u → u ≤ 1 → f u = g u)
    (hf_deriv : ∀ u, 1 < u → u < (N : ℝ) → HasDerivAt f (c * f (u - 1) / u) u)
    (hg_deriv : ∀ u, 1 < u → u < (N : ℝ) → HasDerivAt g (c * g (u - 1) / u) u)
    {u : ℝ} (hu0 : 0 ≤ u) (huN : u ≤ (N : ℝ)) :
    f u = g u := by
  have hstep : ∀ m ≤ N, ∀ x, 0 ≤ x → x ≤ (m : ℝ) → f x = g x := by
    intro m; induction m with
    | zero => intro _ x hx0 hx1; exact hinit x hx0 (hx1.trans (by norm_num))
    | succ m ih =>
      intro hmN x hx0 hxm1
      by_cases hxm : x ≤ (m : ℝ)
      · exact ih (Nat.le_of_succ_le hmN) x hx0 hxm
      · push Not at hxm
        by_cases hm0 : m = 0
        · subst hm0; exact hinit x hx0 (by simpa using hxm1)
        · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm0)
          have hsub : Icc (m : ℝ) x ⊆ Icc 0 (N : ℝ) := fun t ht ↦
            ⟨by linarith [ht.1], ht.2.trans (hxm1.trans (by exact_mod_cast hmN))⟩
          have hdiff_deriv : ∀ t ∈ Ioo (m : ℝ) x, HasDerivAt (fun s ↦ f s - g s) 0 t := by
            intro t ht
            have ht1 : 1 < t := lt_of_le_of_lt hm1 ht.1
            have htN : t < (N : ℝ) :=
              lt_of_lt_of_le ht.2 (hxm1.trans (by exact_mod_cast hmN))
            have hprev : f (t - 1) = g (t - 1) :=
              ih (Nat.le_of_succ_le hmN) (t - 1) (by linarith) (by
                have ht_le : t ≤ (m + 1 : ℝ) := ht.2.le.trans (by simpa using hxm1)
                linarith)
            simpa [hprev, sub_self] using (hf_deriv t ht1 htN).fun_sub (hg_deriv t ht1 htN)
          have heq := eq_of_continuousOn_Icc_hasDerivAt_zero hxm.le
            ((hf_cont.mono hsub).sub (hg_cont.mono hsub)) hdiff_deriv
          simp only [Pi.sub_apply] at heq
          have hfm := ih (Nat.le_of_succ_le hmN) (m : ℝ) (by positivity) le_rfl
          linarith
  exact hstep N le_rfl u hu0 huN

/-- Terminating expansion of the integrated Buchstab function $\sigma(u)$ over `Finset.range`:
for every $u > 0$, $\sigma(u) = \sum_{k = 0}^{\lceil u \rceil - 1} P_k(u)$. -/
theorem buchstabSigma_eq_sum_range_furryP {u : ℝ} (hu : 0 < u) :
    SmoothNumbers.buchstabSigma u = ∑ k ∈ Finset.range ⌈u⌉₊, furryP k u := by
  have hN : 1 ≤ ⌈u⌉₊ := Nat.ceil_pos.mpr hu
  have h := dde_eq_of_init_of_deriv (N := ⌈u⌉₊) (c := 1) (f := SmoothNumbers.buchstabSigma)
    (g := fun x ↦ ∑ k ∈ Finset.range ⌈u⌉₊, furryP k x * (1 : ℝ) ^ k)
    SmoothNumbers.continuous_buchstabSigma.continuousOn
    ((continuousOn_furryP_param ⌈u⌉₊ 1).mono fun _ ht ↦ ht.1)
    (fun x hx0 hx1 ↦ by
      rw [SmoothNumbers.buchstabSigma_of_le_one hx1, furryP_param_init hN 1 hx0 hx1])
    (fun x hx1 _ ↦ by simpa [one_mul] using SmoothNumbers.hasDerivAt_buchstabSigma hx1)
    (fun x hx1 hxN ↦ hasDerivAt_furryP_param hN 1 hx1 hxN.le)
    hu.le (Nat.le_ceil u)
  simpa using h

/-- Terminating expansion of the integrated Buchstab function $\sigma(u)$:
for every $u > 0$, $\sigma(u) = 1 + \sum_{0 < k < \lceil u \rceil} P_k(u)$. -/
theorem buchstabSigma_eq_sum_furryP {u : ℝ} (hu : 0 < u) :
    SmoothNumbers.buchstabSigma u = 1 + ∑ k ∈ Finset.Ioo 0 ⌈u⌉₊, furryP k u := by
  have hN : 0 < ⌈u⌉₊ := Nat.ceil_pos.mpr hu
  rw [buchstabSigma_eq_sum_range_furryP hu]
  have hsplit : Finset.range ⌈u⌉₊ = insert 0 (Finset.Ioo 0 ⌈u⌉₊) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hsplit, Finset.sum_insert (by simp), furryP_zero_of_nonneg hu.le]

/-- Terminating alternating expansion of the Dickman--de Bruijn function $\rho(u)$ over
`Finset.range`: for every $u > 0$, $\rho(u) = \sum_{k = 0}^{\lceil u \rceil - 1} (-1)^k P_k(u)$.
-/
theorem dickmanRho_eq_alternating_sum_range_furryP {u : ℝ} (hu : 0 < u) :
    dickmanRho u = ∑ k ∈ Finset.range ⌈u⌉₊, (-1 : ℝ) ^ k * furryP k u := by
  have hN : 1 ≤ ⌈u⌉₊ := Nat.ceil_pos.mpr hu
  have h := dde_eq_of_init_of_deriv (N := ⌈u⌉₊) (c := -1) (f := dickmanRho)
    (g := fun x ↦ ∑ k ∈ Finset.range ⌈u⌉₊, furryP k x * (-1 : ℝ) ^ k)
    continuous_dickmanRho.continuousOn
    ((continuousOn_furryP_param ⌈u⌉₊ (-1)).mono fun _ ht ↦ ht.1)
    (fun x hx0 hx1 ↦ by rw [dickmanRho_of_le_one hx1, furryP_param_init hN (-1) hx0 hx1])
    (fun x hx1 _ ↦ by simpa [neg_one_mul, neg_div] using hasDerivAt_dickmanRho hx1)
    (fun x hx1 hxN ↦ hasDerivAt_furryP_param hN (-1) hx1 hxN.le)
    hu.le (Nat.le_ceil u)
  rw [h]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Terminating alternating expansion of the Dickman--de Bruijn function $\rho(u)$:
for every $u > 0$, $\rho(u) = 1 + \sum_{0 < k < \lceil u \rceil} (-1)^k P_k(u)$. -/
theorem dickmanRho_eq_alternating_sum_furryP {u : ℝ} (hu : 0 < u) :
    dickmanRho u = 1 + ∑ k ∈ Finset.Ioo 0 ⌈u⌉₊, (-1 : ℝ) ^ k * furryP k u := by
  have hN : 0 < ⌈u⌉₊ := Nat.ceil_pos.mpr hu
  rw [dickmanRho_eq_alternating_sum_range_furryP hu]
  have hsplit : Finset.range ⌈u⌉₊ = insert 0 (Finset.Ioo 0 ⌈u⌉₊) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_zero, one_mul, furryP_zero_of_nonneg hu.le]

/-- Parametric unit-step expansion linking $P_k(n - y)$ to $P_k(n - j)$ and $M_{j, n}(y)$:
for any integer $n > 0$, $y \in [0, 1]$, and $\lambda \in \mathbb{R}$,
$\sum_{k < n} P_k(n - y)\lambda^k = \sum_{k < n} P_k(n)\lambda^k +
\sum_{j = 1}^{n - 1} (-\lambda)^j \bigl(\sum_{k < n - j} P_k(n - j)\lambda^k\bigr) M_{j, n}(y)$.
-/
theorem furryP_param_expansion {n : ℕ} (hn : 0 < n) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (c : ℝ) :
    ∑ k ∈ Finset.range n, furryP k ((n : ℝ) - y) * c ^ k =
      (∑ k ∈ Finset.range n, furryP k (n : ℝ) * c ^ k) +
        ∑ j ∈ Finset.Ico 1 n,
          (-c) ^ j * (∑ k ∈ Finset.range (n - j), furryP k ((n - j : ℕ) : ℝ) * c ^ k) *
            dickmanM j n y := by
  have h := dde_dickmanM_expansion (N := n) (c := c)
    (f := fun u ↦ ∑ k ∈ Finset.range n, furryP k u * c ^ k)
    ((continuousOn_furryP_param n c).mono fun _ ht ↦ ht.1)
    (fun _ hu0 hu1 ↦ furryP_param_init hn c hu0 hu1)
    (fun _ hu1 hun ↦ hasDerivAt_furryP_param hn c hu1 hun.le)
    hn le_rfl hy0 hy1
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := (Finset.mem_Ico.mp hj).2
  have htrunc : ∑ k ∈ Finset.range n, furryP k ((n - j : ℕ) : ℝ) * c ^ k =
      ∑ k ∈ Finset.range (n - j), furryP k ((n - j : ℕ) : ℝ) * c ^ k := by
    refine (Finset.sum_subset (Finset.range_mono (Nat.sub_le n j)) fun k _ hknot ↦ ?_).symm
    have hge : n - j ≤ k := by simp only [Finset.mem_range] at hknot; omega
    rw [furryP_of_le (by omega) (by exact_mod_cast hge), zero_mul]
  rw [htrunc]

/-- Complex argument list $[1 - 1 / (u - k + 1), \dots, 1 - 1 / u]$ for the nested multiple-sum
evaluation of $P_k(u)$. -/
noncomputable def furryPArgs (k : ℕ) (u : ℝ) : List ℂ :=
  List.ofFn fun i : Fin k ↦ ((1 - 1 / (u - (k : ℝ) + ((i : ℕ) + 1 : ℝ)) : ℝ) : ℂ)

/-- Explicit definition of `furryPArgs`. -/
theorem furryPArgs_def (k : ℕ) (u : ℝ) :
    furryPArgs k u =
      List.ofFn fun i : Fin k ↦ ((1 - 1 / (u - (k : ℝ) + ((i : ℕ) + 1 : ℝ)) : ℝ) : ℂ) :=
  rfl

private def furryNegLetters (k : ℕ) : List ℝ :=
  List.ofFn fun i : Fin k ↦ -((k : ℝ) - (i : ℕ))

private lemma furryNegLetters_succ (k : ℕ) :
    furryNegLetters (k + 1) = (-(k + 1 : ℝ)) :: furryNegLetters k := by
  simp only [furryNegLetters, List.ofFn_succ, Fin.val_zero, Nat.cast_zero, sub_zero,
    Fin.val_succ, Nat.cast_add, Nat.cast_one]
  congr 1; congr 1; funext i; ring

private lemma furryP_shift_eq_goncharov (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    furryP k ((k : ℝ) + y) = MultipleZeta.goncharovIntegral (furryNegLetters k) y := by
  induction k generalizing y with
  | zero => simp [furryNegLetters, furryP_zero_of_nonneg hy]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, furryP_eq_integral k (by linarith), furryNegLetters_succ,
      MultipleZeta.goncharovIntegral_cons]
    have hshift := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ furryP k (t - 1) / t) (k + 1 : ℝ) (a := (0 : ℝ)) (b := y)
    rw [zero_add, add_comm y (k + 1 : ℝ)] at hshift
    rw [← hshift]
    refine integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hy] at hx
    rw [show x + (k + 1 : ℝ) - 1 = (k : ℝ) + x by ring,
      show x + (k + 1 : ℝ) = x - (-(k + 1 : ℝ)) by ring, ih hx.1]

private lemma goncharovRatioTail_ofFn_add (a : ℝ) (m : ℕ)
    (ha : ∀ i : Fin m, a + ((i : ℕ) + 1 : ℝ) ≠ 0) :
    MultipleZeta.goncharovRatioTail a (List.ofFn fun i : Fin m ↦ a + ((i : ℕ) + 1 : ℝ)) =
      List.ofFn fun i : Fin m ↦ ((1 - 1 / (a + ((i : ℕ) + 1 : ℝ)) : ℝ) : ℂ) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, MultipleZeta.goncharovRatioTail_cons, List.ofFn_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    congr 1
    · have ha1 : a + 1 ≠ 0 := by simpa using ha ⟨0, Nat.succ_pos m⟩
      congr 1; field_simp [ha1]; ring
    · have hfun : (fun i : Fin m ↦ a + (((i : ℕ) + 1 : ℝ) + 1)) =
          fun i : Fin m ↦ (a + 1) + ((i : ℕ) + 1 : ℝ) := funext fun i ↦ by ring
      rw [hfun, ih (a + 1) fun i ↦ by
        have h := ha i.succ
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at h
        convert h using 1; ring]
      congr 1; funext i; congr 1; congr 2; ring

/-- Nested multiple-sum representation of the Dickman multiple polylogarithm $P_k(u)$:
for every $k \in \mathbb{N}$ and $u \ge k$,
$P_k(u) = \mathrm{Re}\,\mathrm{Li}_{1, \dots, 1}(1 - \frac{1}{u - k + 1}, \dots, 1 - \frac{1}{u})$.
-/
theorem theorem3_furryP_nested_sum (k : ℕ) {u : ℝ} (hu : (k : ℝ) ≤ u) :
    furryP k u = (MultipleZeta.mvPolylog (List.replicate k 1) (furryPArgs k u)).re := by
  set y : ℝ := u - (k : ℝ)
  have hy0 : 0 ≤ y := sub_nonneg.mpr hu
  have hshift : furryP k u = MultipleZeta.goncharovIntegral (furryNegLetters k) y := by
    rw [show u = (k : ℝ) + y by dsimp [y]; ring, furryP_shift_eq_goncharov k hy0]
  have havoid : ∀ a ∈ furryNegLetters k, a ∉ uIcc 0 y := fun a ha haI ↦ by
    rw [furryNegLetters, List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩
    rw [uIcc_of_le hy0] at haI
    have hi : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
    linarith [haI.1]
  have hrev := MultipleZeta.goncharovIntegral_reverse_sub havoid
  let posLetters : List ℝ := List.ofFn fun i : Fin k ↦ y + ((i : ℕ) + 1 : ℝ)
  have hmap : (furryNegLetters k).reverse.map (fun a ↦ y - a) = posLetters := by
    refine List.ext_getElem (by simp [furryNegLetters, posLetters]) fun i _ hi₂ ↦ ?_
    have hik : i < k := by simpa [posLetters] using hi₂
    simp only [List.getElem_map, List.getElem_reverse, furryNegLetters, posLetters,
      List.length_ofFn, List.getElem_ofFn]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [hmap, show (furryNegLetters k).length = k by simp [furryNegLetters]] at hrev
  have hgon : MultipleZeta.goncharovIntegral (furryNegLetters k) y =
      (-1 : ℝ) ^ k * MultipleZeta.goncharovIntegral posLetters y := by
    rw [hrev, ← mul_assoc, ← mul_pow]; norm_num
  have hpos : ∀ a ∈ posLetters, y < a := fun a ha ↦ by
    rw [List.mem_ofFn] at ha; rcases ha with ⟨i, rfl⟩
    linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  have hdict := MultipleZeta.neg_one_pow_mul_goncharovIntegral_eq_mvPolylog_re hy0 hpos
  have hlen : posLetters.length = k := List.length_ofFn
  have hratios : MultipleZeta.goncharovRatios posLetters y = furryPArgs k u := by
    cases k with
    | zero => simp [posLetters, furryPArgs_def]
    | succ m =>
      have hpos_eq : posLetters =
          (y + 1) :: List.ofFn (fun i : Fin m ↦ (y + 1) + ((i : ℕ) + 1 : ℝ)) := by
        dsimp [posLetters]; rw [List.ofFn_succ]
        simp only [Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        congr 1; congr 1; funext i; ring
      rw [hpos_eq, MultipleZeta.goncharovRatios_cons, goncharovRatioTail_ofFn_add (y + 1) m
        (fun i ↦ by positivity), furryPArgs_def, List.ofFn_succ]
      simp only [Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have huy : u - ((m : ℝ) + 1) = y := by dsimp [y]; push_cast; rfl
      rw [huy]
      congr 1
      · have hy1 : y + 1 ≠ 0 := by linarith
        congr 1; field_simp [hy1]; ring
      · congr 1; funext i; congr 1; congr 2; ring
  rw [hshift, hgon, ← hlen, hdict, hlen, hratios]

end FurryProbabilities

/-! ### Polynomial Recursion, Evaluation Algorithms, and Source Discrepancies -/

section AlgorithmsAndErrata

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (c : ℝ) :
    (∑ i ∈ s, f i).eval c = ∑ i ∈ s, (f i).eval c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Recursive polynomial family $S_n(\lambda) \in \mathbb{R}[\lambda]$ generating the integer
values $P_k(n)$: $S_0 = 0$, $S_1 = 1$, and
$S_n(\lambda) = S_{n - 1}(\lambda) - \sum_{j = 1}^{n - 1} (-\lambda)^j S_{n - j}(\lambda)
M_{j, n}(1)$ for $n \ge 2$. -/
noncomputable def algoPoly : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      algoPoly (n + 1) -
        ∑ j ∈ (Finset.Ico 1 (n + 2)).attach,
          (-Polynomial.X) ^ (j : ℕ) * algoPoly (n + 2 - (j : ℕ)) *
            Polynomial.C (dickmanM (j : ℕ) (n + 2) 1)
termination_by n => n
decreasing_by
  · omega
  · have hj : 1 ≤ (j : ℕ) := (Finset.mem_Ico.mp j.2).1
    omega

/-- At $n = 0$, `algoPoly 0 = 0`. -/
@[simp]
theorem algoPoly_zero : algoPoly 0 = 0 := by
  rw [algoPoly]

/-- At $n = 1$, `algoPoly 1 = 1`. -/
@[simp]
theorem algoPoly_one : algoPoly 1 = 1 := by
  rw [algoPoly]

/-- Recursive step of `algoPoly` for $n \ge 2$:
$S_{n + 2} = S_{n + 1} - \sum_{j = 1}^{n + 1} (-X)^j S_{n + 2 - j} M_{j, n + 2}(1)$. -/
theorem algoPoly_succ_succ (n : ℕ) :
    algoPoly (n + 2) =
      algoPoly (n + 1) -
        ∑ j ∈ Finset.Ico 1 (n + 2),
          (-Polynomial.X) ^ j * algoPoly (n + 2 - j) * Polynomial.C (dickmanM j (n + 2) 1) := by
  rw [algoPoly]
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (n + 2))
    (fun j ↦ (-Polynomial.X) ^ j * algoPoly (n + 2 - j) * Polynomial.C (dickmanM j (n + 2) 1))

/-- Explicit polynomial expansion of `algoPoly`: for every $n \ge 1$,
$S_n(X) = \sum_{k = 0}^{n - 1} P_k(n) X^k$. -/
theorem algoPoly_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    algoPoly n = ∑ k ∈ Finset.range n, Polynomial.C (furryP k (n : ℝ)) * Polynomial.X ^ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [furryP_zero_of_nonneg zero_le_one]
    | m + 2 =>
      refine Polynomial.funext fun c ↦ ?_
      rw [algoPoly_succ_succ m, Polynomial.eval_sub, poly_eval_sum,
        ih (m + 1) (by omega) (Nat.succ_pos m)]
      have h_inner : ∑ j ∈ Finset.Ico 1 (m + 2),
          Polynomial.eval c ((-Polynomial.X) ^ j * algoPoly (m + 2 - j) *
            Polynomial.C (dickmanM j (m + 2) 1)) =
          ∑ j ∈ Finset.Ico 1 (m + 2),
            (-c) ^ j *
              (∑ k ∈ Finset.range (m + 2 - j), furryP k ((m + 2 - j : ℕ) : ℝ) * c ^ k) *
              dickmanM j (m + 2) 1 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjm : j < m + 2 := (Finset.mem_Ico.mp hj).2
        rw [ih (m + 2 - j) (by omega) (by omega)]
        simp [poly_eval_sum]
      rw [h_inner, poly_eval_sum, poly_eval_sum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hparam := furryP_param_expansion (n := m + 2) (by omega) zero_le_one le_rfl c
      have hsub_arg : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hsub_arg, Finset.sum_range_succ, furryP_self (by omega), zero_mul, add_zero] at hparam
      linarith

/-- Correctness of the integer-table recursion: for every $n \ge 1$ and $k \in \mathbb{N}$, the
coefficient of $X^k$ in $S_n(X)$ equals $P_k(n)$. -/
theorem algoPoly_coeff_eq_furryP {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (algoPoly n).coeff k = furryP k (n : ℝ) := by
  rw [algoPoly_eq_sum hn, poly_coeff_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hlt
  · rfl
  · exact (furryP_of_le (by omega) (by exact_mod_cast (not_lt.mp hlt))).symm

/-- Vanishing of coefficients above degree $n - 1$: for all $k \ge n$,
`(algoPoly n).coeff k = 0`. -/
theorem algoPoly_coeff_of_ge {n k : ℕ} (hk : n ≤ k) : (algoPoly n).coeff k = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [algoPoly_coeff_eq_furryP (Nat.succ_pos m) k]
    exact furryP_of_le (by omega) (by exact_mod_cast hk)

/-- Specialization of $S_n(\lambda)$ at $\lambda = 1$: for every $n \ge 1$,
$S_n(1) = \sigma(n)$. -/
theorem algoPoly_eval_one {n : ℕ} (hn : 1 ≤ n) :
    (algoPoly n).eval 1 = SmoothNumbers.buchstabSigma (n : ℝ) := by
  rw [algoPoly_eq_sum hn, buchstabSigma_eq_sum_range_furryP (by positivity : (0 : ℝ) < (n : ℝ)),
    Nat.ceil_natCast, poly_eval_sum]
  simp

/-- Specialization of $S_n(\lambda)$ at $\lambda = -1$: for every $n \ge 1$,
$S_n(-1) = \rho(n)$. -/
theorem algoPoly_eval_neg_one {n : ℕ} (hn : 1 ≤ n) :
    (algoPoly n).eval (-1) = dickmanRho (n : ℝ) := by
  rw [algoPoly_eq_sum hn,
    dickmanRho_eq_alternating_sum_range_furryP (by positivity : (0 : ℝ) < (n : ℝ)),
    Nat.ceil_natCast, poly_eval_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma algoPoly_two :
    algoPoly 2 = 1 + Polynomial.C (dickmanM 1 2 1) * Polynomial.X := by
  rw [algoPoly_succ_succ 0, algoPoly_one, show Finset.Ico 1 2 = {1} by decide,
    Finset.sum_singleton]
  norm_num [algoPoly_one]

private lemma algoPoly_three :
    algoPoly 3 =
      1 + Polynomial.C (dickmanM 1 2 1 + dickmanM 1 3 1) * Polynomial.X +
        Polynomial.C (dickmanM 1 2 1 * dickmanM 1 3 1 - dickmanM 2 3 1) * Polynomial.X ^ 2 := by
  rw [algoPoly_succ_succ 1, show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide),
    algoPoly_two, algoPoly_one]
  simp only [map_add, map_sub, map_mul]; ring

private lemma algoPoly_four :
    algoPoly 4 =
      1 + Polynomial.C (dickmanM 1 2 1 + dickmanM 1 3 1 + dickmanM 1 4 1) * Polynomial.X +
        Polynomial.C (dickmanM 1 2 1 * (dickmanM 1 3 1 + dickmanM 1 4 1) +
          dickmanM 1 3 1 * dickmanM 1 4 1 - dickmanM 2 3 1 - dickmanM 2 4 1) * Polynomial.X ^ 2 +
        Polynomial.C (dickmanM 1 2 1 * dickmanM 1 3 1 * dickmanM 1 4 1 -
          dickmanM 2 3 1 * dickmanM 1 4 1 - dickmanM 2 4 1 * dickmanM 1 2 1 +
          dickmanM 3 4 1) * Polynomial.X ^ 3 := by
  rw [algoPoly_succ_succ 2, show Finset.Ico 1 4 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), algoPoly_three, algoPoly_two,
    algoPoly_one]
  simp only [map_add, map_sub, map_mul]; ring

private lemma furryP_four_coeff (k : ℕ) :
    furryP k 4 =
      (1 : Polynomial ℝ).coeff k +
        (dickmanM 1 2 1 + dickmanM 1 3 1 + dickmanM 1 4 1) * (Polynomial.X : Polynomial ℝ).coeff k +
        (dickmanM 1 2 1 * (dickmanM 1 3 1 + dickmanM 1 4 1) +
          dickmanM 1 3 1 * dickmanM 1 4 1 - dickmanM 2 3 1 - dickmanM 2 4 1) *
          ((Polynomial.X : Polynomial ℝ) ^ 2).coeff k +
        (dickmanM 1 2 1 * dickmanM 1 3 1 * dickmanM 1 4 1 -
          dickmanM 2 3 1 * dickmanM 1 4 1 - dickmanM 2 4 1 * dickmanM 1 2 1 +
          dickmanM 3 4 1) * ((Polynomial.X : Polynomial ℝ) ^ 3).coeff k := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← algoPoly_coeff_eq_furryP (n := 4) (by omega) k,
    algoPoly_four]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]

/-- Explicit weight-$1$ evaluation at $n = 4$:
$P_1(4) = M_{1, 2}(1) + M_{1, 3}(1) + M_{1, 4}(1)$. -/
theorem furryP_one_four :
    furryP 1 4 = dickmanM 1 2 1 + dickmanM 1 3 1 + dickmanM 1 4 1 := by
  simpa [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] using furryP_four_coeff 1

/-- Explicit weight-$2$ evaluation at $n = 4$:
$P_2(4) = M_{1, 2}(1)(M_{1, 3}(1) + M_{1, 4}(1)) + M_{1, 3}(1) M_{1, 4}(1) -
M_{2, 3}(1) - M_{2, 4}(1)$. -/
theorem furryP_two_four :
    furryP 2 4 =
      dickmanM 1 2 1 * (dickmanM 1 3 1 + dickmanM 1 4 1) +
        dickmanM 1 3 1 * dickmanM 1 4 1 - dickmanM 2 3 1 - dickmanM 2 4 1 := by
  simpa [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] using furryP_four_coeff 2

/-- Explicit weight-$3$ evaluation at $n = 4$:
$P_3(4) = M_{1, 2}(1) M_{1, 3}(1) M_{1, 4}(1) - M_{2, 3}(1) M_{1, 4}(1) -
M_{2, 4}(1) M_{1, 2}(1) + M_{3, 4}(1)$. -/
theorem furryP_three_four :
    furryP 3 4 =
      dickmanM 1 2 1 * dickmanM 1 3 1 * dickmanM 1 4 1 -
        dickmanM 2 3 1 * dickmanM 1 4 1 - dickmanM 2 4 1 * dickmanM 1 2 1 +
        dickmanM 3 4 1 := by
  simpa [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] using furryP_four_coeff 3

/-- Real-argument evaluation from stored integer values: for $n \ge 1$, $k < n$, and
$u \in [n - 1, n]$,
$P_k(u) = \sum_{j = 0}^k (-1)^j P_{k - j}(n - j) M_{j, n}(n - u)$. -/
theorem algorithm2_furryP {n k : ℕ} (hn : 1 ≤ n) (hkn : k < n) {u : ℝ}
    (hu1 : (n : ℝ) - 1 ≤ u) (hu2 : u ≤ (n : ℝ)) :
    furryP k u =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * furryP (k - j) ((n - j : ℕ) : ℝ) * dickmanM j n ((n : ℝ) - u) := by
  set y : ℝ := (n : ℝ) - u
  have hy0 : 0 ≤ y := sub_nonneg.mpr hu2
  have hy1 : y ≤ 1 := by dsimp [y]; linarith
  have hu_eq : (n : ℝ) - y = u := by dsimp [y]; ring
  let L : Polynomial ℝ := ∑ i ∈ Finset.range n, Polynomial.C (furryP i u) * Polynomial.X ^ i
  let R : Polynomial ℝ :=
    ∑ j ∈ Finset.range n,
      (-Polynomial.X) ^ j *
        (∑ r ∈ Finset.range (n - j),
          Polynomial.C (furryP r ((n - j : ℕ) : ℝ)) * Polynomial.X ^ r) *
        Polynomial.C (dickmanM j n y)
  have hLR : L = R := by
    refine Polynomial.funext fun c ↦ ?_
    have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hparam := furryP_param_expansion hn hy0 hy1 c
    rw [hu_eq] at hparam
    dsimp only [L, R]
    rw [poly_eval_sum, poly_eval_sum]
    conv_rhs => rw [hsplit, Finset.sum_insert (by simp)]
    simp only [poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
      Polynomial.eval_X, Polynomial.eval_C, pow_zero, one_mul, Nat.sub_zero, dickmanM_zero,
      mul_one]
    exact hparam
  have hcoeff := congr_arg (fun p : Polynomial ℝ ↦ p.coeff k) hLR
  have hL : L.coeff k = furryP k u := by
    simp only [L, poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, hkn, ↓reduceIte]
  have hR : R.coeff k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * furryP (k - j) ((n - j : ℕ) : ℝ) * dickmanM j n y := by
    dsimp only [R]
    rw [poly_coeff_sum]
    have hterm : ∀ j ∈ Finset.range n,
        ((-Polynomial.X) ^ j *
          (∑ r ∈ Finset.range (n - j),
            Polynomial.C (furryP r ((n - j : ℕ) : ℝ)) * Polynomial.X ^ r) *
          Polynomial.C (dickmanM j n y)).coeff k =
          if j ≤ k then (-1 : ℝ) ^ j * furryP (k - j) ((n - j : ℕ) : ℝ) * dickmanM j n y
          else 0 := by
      intro j _
      have hnegX : (-Polynomial.X : Polynomial ℝ) ^ j =
          Polynomial.C ((-1 : ℝ) ^ j) * Polynomial.X ^ j := by
        rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow]
      have hrew : (-Polynomial.X : Polynomial ℝ) ^ j *
          (∑ r ∈ Finset.range (n - j),
            Polynomial.C (furryP r ((n - j : ℕ) : ℝ)) * Polynomial.X ^ r) *
          Polynomial.C (dickmanM j n y) =
          Polynomial.C ((-1 : ℝ) ^ j * dickmanM j n y) *
            (Polynomial.X ^ j *
              ∑ r ∈ Finset.range (n - j),
                Polynomial.C (furryP r ((n - j : ℕ) : ℝ)) * Polynomial.X ^ r) := by
        rw [hnegX, map_mul]; ring
      rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with hjk
      · have hkj_lt : k - j < n - j := by omega
        simp only [poly_coeff_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, hkj_lt, ↓reduceIte]
        ring
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.range n).filter (fun j ↦ j ≤ k) = Finset.range (k + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  rw [← hL, hcoeff, hR]

/-- Real-argument evaluation specialized to $n = \lceil u \rceil$: for $u > 0$ and
$k < \lceil u \rceil$,
$P_k(u) = \sum_{j = 0}^k (-1)^j P_{k - j}(\lceil u \rceil - j)
M_{j, \lceil u \rceil}(\lceil u \rceil - u)$. -/
theorem algorithm2_furryP_ceil {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : k < ⌈u⌉₊) :
    furryP k u =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * furryP (k - j) ((⌈u⌉₊ - j : ℕ) : ℝ) *
          dickmanM j ⌈u⌉₊ ((⌈u⌉₊ : ℝ) - u) :=
  algorithm2_furryP (Nat.ceil_pos.mpr hu) hk
    (by linarith [Nat.ceil_lt_add_one hu.le]) (Nat.le_ceil u)

/-- Repaired weight-$2$ real-argument formula: for every integer $N \ge 3$ and
$u \in [N - 1, N]$,
$P_2(u) = P_2(N) + M_{2, N}(N - u) - \log(N - 1) \log(N / u)$. -/
theorem furryP_two_alg2_repaired {N : ℕ} (hN : 3 ≤ N) {u : ℝ} (hu1 : (N : ℝ) - 1 ≤ u)
    (hu2 : u ≤ (N : ℝ)) :
    furryP 2 u =
      furryP 2 (N : ℝ) + dickmanM 2 N ((N : ℝ) - u) -
        Real.log ((N - 1 : ℕ) : ℝ) * Real.log ((N : ℝ) / u) := by
  have h := algorithm2_furryP (n := N) (k := 2) (by omega) (by omega) hu1 hu2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.sub_zero, pow_zero, one_mul, dickmanM_zero, mul_one, pow_one, neg_mul,
    even_two, Even.neg_pow, one_pow, Nat.reduceSub] at h
  have hP0 : furryP 0 ((N - 2 : ℕ) : ℝ) = 1 := furryP_zero_of_nonneg (Nat.cast_nonneg _)
  have hP1 : furryP 1 ((N - 1 : ℕ) : ℝ) = Real.log ((N - 1 : ℕ) : ℝ) :=
    furryP_one_eq_log (by exact_mod_cast (by omega : 1 ≤ N - 1))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hu_pos : 0 < u := by
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hM1 : dickmanM 1 N ((N : ℝ) - u) = Real.log ((N : ℝ) / u) := by
    rw [dickmanM_one_eq_neg_log (by omega) (sub_nonneg.mpr hu2) (by linarith)]
    have harg : 1 - ((N : ℝ) - u) / (N : ℝ) = ((N : ℝ) / u)⁻¹ := by
      field_simp [hN_pos.ne', hu_pos.ne']; ring
    rw [harg, Real.log_inv, neg_neg]
  rw [hP0, hP1, hM1] at h
  linarith

/-- Repaired weight-$2$ integer-step recurrence: for every $n \ge 3$,
$P_2(n) = P_2(n - 1) - M_{2, n}(1) + \log(n - 1)\,\mathrm{Li}_1(1 / n)$. -/
theorem furryP_two_step_repaired {n : ℕ} (hn : 3 ≤ n) :
    furryP 2 (n : ℝ) =
      furryP 2 ((n - 1 : ℕ) : ℝ) - dickmanM 2 n 1 +
        Real.log ((n - 1 : ℕ) : ℝ) * MultipleZeta.polylog 1 (1 / (n : ℝ)) := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h := furryP_two_alg2_repaired hn (u := ((n - 1 : ℕ) : ℝ)) hcast.symm.le (by linarith)
  have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hlog : Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) = MultipleZeta.polylog 1 (1 / (n : ℝ)) := by
    rw [← dickmanM_one (by omega) zero_le_one le_rfl,
      dickmanM_one_eq_neg_log (by omega) zero_le_one le_rfl]
    have harg : 1 - 1 / (n : ℝ) = ((n : ℝ) / ((n - 1 : ℕ) : ℝ))⁻¹ := by
      rw [hcast]; field_simp [hn_pos.ne', (by linarith : (n : ℝ) - 1 ≠ 0)]
    rw [harg, Real.log_inv, neg_neg]
  rw [hsub1, hlog] at h
  linarith

/-- Counterexample showing that the sign-inverted weight-$2$ step formula
$P_2(n) = P_2(n - 1) + M_{2, n}(1) - \log(n - 1)\,\mathrm{Li}_1(1 / n)$ fails at $n = 3$. -/
theorem errata_line200_counterexample :
    furryP 2 3 ≠
      furryP 2 2 + dickmanM 2 3 1 - Real.log 2 * MultipleZeta.polylog 1 (1 / 3) := by
  have hrep := furryP_two_step_repaired (n := 3) le_rfl
  norm_num at hrep
  have hP22 : furryP 2 2 = 0 := by simpa using furryP_self (k := 2) (by omega)
  have hP23 : 0 < furryP 2 3 := furryP_pos (k := 2) (by norm_num)
  intro heq
  linarith

/-- Counterexample showing that the sign-inverted weight-$2$ real-argument formula
$P_2(u) = P_2(N) - M_{2, N}(N - u) + \log(N - 1)\log(N / u)$ fails at $N = 3$ and $u = 2$. -/
theorem errata_line201_counterexample :
    furryP 2 2 ≠
      furryP 2 3 - dickmanM 2 3 (3 - 2) + Real.log 2 * Real.log (3 / 2) := by
  have hrep := furryP_two_alg2_repaired (N := 3) le_rfl (u := 2) (by norm_num) (by norm_num)
  norm_num at hrep
  have hP22 : furryP 2 2 = 0 := by simpa using furryP_self (k := 2) (by omega)
  have hP23 : 0 < furryP 2 3 := furryP_pos (k := 2) (by norm_num)
  intro heq
  linarith

/-- Counterexample at $u = 5 / 2$ with $N = \lceil 5 / 2 \rceil = 3$ showing that the sign-inverted
weight-$2$ real-argument formula fails on an interior point satisfying $N = \lceil u \rceil$. -/
theorem errata_line201_counterexample_ceil :
    ⌈(5 / 2 : ℝ)⌉₊ = 3 ∧
      furryP 2 (5 / 2) ≠
        furryP 2 3 - dickmanM 2 3 (3 - 5 / 2) + Real.log 2 * Real.log (3 / (5 / 2)) := by
  refine ⟨by norm_num [Nat.ceil_eq_iff], ?_⟩
  have hrep := furryP_two_alg2_repaired (N := 3) le_rfl (u := 5 / 2) (by norm_num) (by norm_num)
  norm_num at hrep
  have hlt : furryP 2 (5 / 2) < furryP 2 3 :=
    strictMonoOn_furryP (k := 2) (by omega) (by norm_num) (by norm_num) (by norm_num)
  intro heq
  linarith

/-- Counterexample showing that $(y - a_1) G_k(\mathbf{a}, y) = G_{k - 1}(\mathbf{b}, y)$
(missing the derivative on $G_k$) fails for $\mathbf{a} = [2]$ and $y = 1$. -/
theorem errata_line360_counterexample :
    ((1 : ℝ) - 2) * MultipleZeta.goncharovIntegral [2] 1 ≠ MultipleZeta.goncharovIntegral [] 1 := by
  rw [MultipleZeta.goncharovIntegral_singleton (by norm_num : |(1 : ℝ)| < |(2 : ℝ)|),
    MultipleZeta.goncharovIntegral_nil]
  have hlog : Real.log (1 - 1 / (2 : ℝ)) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  rw [hlog]
  linarith

end AlgorithmsAndErrata

end Papers.arxiv_2305_00563
