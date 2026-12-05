module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Angst, Dominique Malicet, Guillaume
   Poly, "Almost sure behavior of the critical points of random polynomials", arXiv:2301.06973v1,
   https://arxiv.org/abs/2301.06973v1, DOI: https://doi.org/10.1112/blms.12963. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.StrongLaw

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Random Polynomial Setup, Finite-Support Convergence, and Generic Circle Upper Bounds

This module formalizes the foundational random polynomial objects, the almost sure weak convergence
of critical point empirical measures when the root distribution has finite support, and the almost
sure logarithmic upper bound for the supremum of the logarithmic derivative on generic circles,
all under standard Lean axioms.

Given a sequence `Z : ℕ → Ω → ℂ` of complex random variables, we study the monic degree-`n` random
polynomial
$$P_n(\omega)(X) = \prod_{k=0}^{n-1} (X - Z_k(\omega)),$$
the empirical measure $\mu_n^\omega$ of its roots, the empirical measure $\nu_n^\omega$ of its
critical points (zeros of $P_n'(\omega)$ counted with multiplicity), and its logarithmic derivative
$S_n^\omega(z) = P_n'(\omega)(z) / P_n(\omega)(z)$.

## Main declarations

* `Papers.«arxiv-2301.06973».randPoly`: the random monic polynomial
  $\prod_{k < n} (X - Z_k(\omega))$ in $\mathbb{C}[X]$, together with degree, monicity, and
  derivative root-count lemmas.
* `Papers.«arxiv-2301.06973».rootEmpiricalMeasure`: the empirical probability measure $\mu_n^\omega$
  of the first $n$ roots $Z_0(\omega), \dots, Z_{n-1}(\omega)$, with integral and Giry
  measurability lemmas.
* `Papers.«arxiv-2301.06973».critEmpiricalMeasure`: the empirical probability measure $\nu_n^\omega$
  of the $n - 1$ critical points of `randPoly Z n ω` (counted with multiplicity), with exact
  integral formula `integral_critEmpiricalMeasure` and Giry measurability
  `measurable_critEmpiricalMeasure`.
* `Papers.«arxiv-2301.06973».logDerivRand`: the logarithmic derivative
  $P_n'(\omega)(z) / P_n(\omega)(z)$ and its partial-fraction expansion `logDerivRand_eq_sum`.
* `Papers.«arxiv-2301.06973».support_finite_iff_exists_finset` and
  `Papers.«arxiv-2301.06973».measure_singleton_pos_of_mem_support`: characterization of complex
  measures with finite topological support and positivity of singleton masses on their support.
* `Papers.«arxiv-2301.06973».derivative_randPoly_eq_mul_discreteAuxPoly`: algebraic factorization of
  $P_n'$ when all roots belong to a finite set $S$ with positive multiplicities.
* `Papers.«arxiv-2301.06973».ae_tendsto_critEmpiricalMeasure_of_finite_support`: almost sure weak
  convergence of $\nu_n^\omega$ to $\mu$ when the i.i.d. root law $\mu$ has finite support.
* `Papers.«arxiv-2301.06973».ae_logPos_sup_logDeriv_isBigO_log` and
  `Papers.«arxiv-2301.06973».ae_iSup_logPos_logDeriv_isBigO_log`: almost surely in $\omega$, for
  Lebesgue-almost every circle $C(a, r)$ ($a \in \mathbb{C}$, $r > 0$), no $Z_k(\omega)$ lies on
  $C(a, r)$ and $\sup_{z \in C(a, r)} \log^+ |S_n^\omega(z)| = O(\log n)$.

## Source correspondence

* `main.tex`, Section 1 (`\label{sec.intro}`, lines 61–75, 157–159):
  `randPoly`, `rootEmpiricalMeasure`, `critEmpiricalMeasure`, `logDerivRand`.
* `main.tex`, Section 2.1 (`\label{sec.discrete}`, lines 119–149):
  `rootCount`, `discreteAuxPoly`, `derivative_randPoly_eq_mul_discreteAuxPoly`,
  `ae_tendsto_rootEmpiricalMeasure_of_finite_support`,
  `ae_tendsto_critEmpiricalMeasure_of_finite_support`.
* `main.tex`, Section 2.3, Lemma 2.3 (`\label{lem.major}`,
  lines 277–305): `ae_logPos_sup_logDeriv_isBigO_log`, `ae_iSup_logPos_logDeriv_isBigO_log`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped ENNReal NNReal Real Topology BoundedContinuousFunction

namespace Papers.arxiv_2301_06973

/-! ### Core random polynomial setup -/

/-- The degree-`n` monic random polynomial $\prod_{k=0}^{n-1} (X - Z_k(\omega))$ in $\mathbb{C}[X]$
associated with a sequence `Z : ℕ → Ω → ℂ` of complex random variables. -/
def randPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) : ℂ[X] :=
  ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (Z k ω))

theorem randPoly_def {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    randPoly Z n ω = ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (Z k ω)) := by
  rfl

@[simp, grind =]
theorem randPoly_zero {Ω : Type*} (Z : ℕ → Ω → ℂ) (ω : Ω) :
    randPoly Z 0 ω = 1 := by
  simp [randPoly]

theorem randPoly_succ {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    randPoly Z (n + 1) ω = randPoly Z n ω * (Polynomial.X - Polynomial.C (Z n ω)) := by
  simp [randPoly, Finset.prod_range_succ]

/-- Evaluating `randPoly Z n ω` at `z : ℂ` gives the product $\prod_{k < n} (z - Z_k(\omega))$. -/
@[simp, grind =]
theorem eval_randPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) (z : ℂ) :
    (randPoly Z n ω).eval z = ∏ k ∈ Finset.range n, (z - Z k ω) := by
  simp [randPoly, Polynomial.eval_prod]

/-- Every realization of `randPoly Z n ω` is monic. -/
@[simp]
theorem randPoly_monic {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    (randPoly Z n ω).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (Z k ω)

/-- Every realization of `randPoly Z n ω` is nonzero. -/
@[simp]
theorem randPoly_ne_zero {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    randPoly Z n ω ≠ 0 :=
  (randPoly_monic Z n ω).ne_zero

/-- The degree of `randPoly Z n ω` is `n`. -/
@[simp]
theorem randPoly_natDegree {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    (randPoly Z n ω).natDegree = n := by
  rw [randPoly, Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (Z k ω)]
  simp

/-- The root multiset of `randPoly Z n ω` is `(Finset.range n).val.map (fun k ↦ Z k ω)`. -/
@[simp]
theorem roots_randPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    (randPoly Z n ω).roots = (Finset.range n).val.map fun k ↦ Z k ω := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [randPoly_succ, Polynomial.roots_mul (mul_ne_zero (randPoly_ne_zero Z m ω)
      (Polynomial.X_sub_C_ne_zero (Z m ω))), ih, Polynomial.roots_X_sub_C, Finset.range_add_one,
      Finset.insert_val_of_notMem Finset.notMem_range_self, Multiset.map_cons, add_comm,
      Multiset.singleton_add]

/-- For `1 ≤ n`, the derivative of `randPoly Z n ω` has degree `n - 1`. -/
theorem derivative_randPoly_natDegree {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    (randPoly Z n ω).derivative.natDegree = n - 1 := by
  have hcoeff_n : (randPoly Z n ω).coeff n = 1 := by
    have h := (randPoly_monic Z n ω).coeff_natDegree
    rwa [randPoly_natDegree] at h
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine (Polynomial.natDegree_derivative_le (randPoly Z n ω)).trans ?_
    rw [randPoly_natDegree]
  · rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, hcoeff_n, one_mul]
    have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast Nat.sub_add_cancel hn
    rw [hcast]
    exact Nat.cast_ne_zero.mpr (by omega)

/-- For `1 ≤ n`, the derivative of `randPoly Z n ω` has leading coefficient `(n : ℂ)`. -/
theorem derivative_randPoly_leadingCoeff {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) :
    (randPoly Z n ω).derivative.leadingCoeff = (n : ℂ) := by
  have hcoeff_n : (randPoly Z n ω).coeff n = 1 := by
    have h := (randPoly_monic Z n ω).coeff_natDegree
    rwa [randPoly_natDegree] at h
  rw [← Polynomial.coeff_natDegree, derivative_randPoly_natDegree Z hn ω,
    Polynomial.coeff_derivative, Nat.sub_add_cancel hn, hcoeff_n, one_mul]
  exact_mod_cast Nat.sub_add_cancel hn

/-- For `1 ≤ n`, the derivative of `randPoly Z n ω` is nonzero. -/
theorem derivative_randPoly_ne_zero {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    (randPoly Z n ω).derivative ≠ 0 := by
  rw [← Polynomial.leadingCoeff_ne_zero, derivative_randPoly_leadingCoeff Z hn ω]
  exact Nat.cast_ne_zero.mpr (by omega)

/-- For `1 ≤ n`, the derivative of `randPoly Z n ω` has `n - 1` complex roots counted with
multiplicity. -/
theorem derivative_randPoly_roots_card {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) :
    (randPoly Z n ω).derivative.roots.card = n - 1 := by
  rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (randPoly Z n ω).derivative),
    derivative_randPoly_natDegree Z hn ω]

/-! ### Empirical measures of roots and critical points -/

private theorem finset_sum_dirac_apply {ι : Type*} (t : Finset ι) (x : ι → ℂ) (s : Set ℂ) :
    (∑ i ∈ t, Measure.dirac (x i)) s = ∑ i ∈ t, s.indicator 1 (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp [Finset.sum_insert ha, Measure.dirac_apply, ih]

private theorem multiset_sum_dirac_apply (m : Multiset ℂ) (s : Set ℂ) :
    (m.map Measure.dirac).sum s = (m.map (s.indicator 1)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp [Measure.dirac_apply, ih]

private theorem isProbabilityMeasure_finset_sum_dirac {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (x : ι → ℂ) :
    IsProbabilityMeasure ((s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (x i)) := by
  refine ⟨?_⟩
  rw [smul_apply, finset_sum_dirac_apply, smul_eq_mul]
  simp only [mem_univ, indicator_of_mem, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hs.card_ne_zero) (ENNReal.natCast_ne_top _)

private theorem multiset_sum_dirac_univ (s : Multiset ℂ) :
    (s.map Measure.dirac).sum Set.univ = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp [ih, add_comm]

private theorem isProbabilityMeasure_multiset_sum_dirac {s : Multiset ℂ} (hs : s.card ≠ 0) :
    IsProbabilityMeasure ((s.card : ℝ≥0∞)⁻¹ • (s.map Measure.dirac).sum) := by
  refine ⟨?_⟩
  rw [smul_apply, multiset_sum_dirac_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hs) (ENNReal.natCast_ne_top _)

private theorem integrable_multiset_sum_dirac (s : Multiset ℂ) (f : ℂ → ℝ) :
    Integrable f (s.map Measure.dirac).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero]
    exact integrable_zero_measure
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (integrable_dirac (by simp)).add_measure ih

private theorem integral_multiset_sum_dirac (s : Multiset ℂ) (f : ℂ → ℝ) :
    ∫ z, f z ∂(s.map Measure.dirac).sum = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_multiset_sum_dirac t f),
      integral_dirac, ih]

private theorem lintegral_multiset_sum_dirac (s : Multiset ℂ) (f : ℂ → ℝ≥0∞) :
    ∫⁻ z, f z ∂(s.map Measure.dirac).sum = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [lintegral_add_measure, lintegral_dirac, ih]

/-- The empirical probability measure $\frac{1}{n} \sum_{k=0}^{n-1} \delta_{Z_k(\omega)}$
associated with the roots of `randPoly Z n ω`, with fallback $\delta_0$ at $n = 0$. -/
def rootEmpiricalMeasure {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) : ProbabilityMeasure ℂ :=
  if hn : 1 ≤ n then
    ⟨(n : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range n, Measure.dirac (Z k ω), by
      have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
      simpa using isProbabilityMeasure_finset_sum_dirac hne (fun k ↦ Z k ω)⟩
  else
    diracProba 0

theorem rootEmpiricalMeasure_def {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    rootEmpiricalMeasure Z n ω =
      if hn : 1 ≤ n then
        ⟨(n : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range n, Measure.dirac (Z k ω), by
          have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
          simpa using isProbabilityMeasure_finset_sum_dirac hne (fun k ↦ Z k ω)⟩
      else
        diracProba 0 := by
  rfl

@[simp]
theorem coe_rootEmpiricalMeasure_zero {Ω : Type*} (Z : ℕ → Ω → ℂ) (ω : Ω) :
    (rootEmpiricalMeasure Z 0 ω : Measure ℂ) = Measure.dirac 0 := by
  simp [rootEmpiricalMeasure, diracProba]

@[simp]
theorem coe_rootEmpiricalMeasure_of_one_le {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) :
    (rootEmpiricalMeasure Z n ω : Measure ℂ) =
      (n : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range n, Measure.dirac (Z k ω) := by
  simp [rootEmpiricalMeasure, hn]

/-- Evaluation of `rootEmpiricalMeasure Z n ω` on any set `s : Set ℂ` for `1 ≤ n`. -/
theorem rootEmpiricalMeasure_toMeasure_apply {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) (s : Set ℂ) :
    (rootEmpiricalMeasure Z n ω : Measure ℂ) s =
      (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, s.indicator 1 (Z k ω) := by
  rw [coe_rootEmpiricalMeasure_of_one_le Z hn ω, smul_apply, smul_eq_mul,
    finset_sum_dirac_apply]

/-- Integral of any real-valued function against `rootEmpiricalMeasure Z n ω` for `1 ≤ n`. -/
theorem integral_rootEmpiricalMeasure {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    (f : ℂ → ℝ) :
    ∫ z, f z ∂(rootEmpiricalMeasure Z n ω : Measure ℂ) =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (Z k ω) := by
  rw [coe_rootEmpiricalMeasure_of_one_le Z hn ω, integral_smul_measure,
    integral_finsetSum_measure fun _ _ ↦ integrable_dirac (by simp)]
  simp [integral_dirac, ENNReal.toReal_inv]

/-- Lower Lebesgue integral of any `ℝ≥0∞`-valued function against `rootEmpiricalMeasure Z n ω`
for `1 ≤ n`. -/
theorem lintegral_rootEmpiricalMeasure {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    (f : ℂ → ℝ≥0∞) :
    ∫⁻ z, f z ∂(rootEmpiricalMeasure Z n ω : Measure ℂ) =
      (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, f (Z k ω) := by
  rw [coe_rootEmpiricalMeasure_of_one_le Z hn ω, lintegral_smul_measure,
    lintegral_finsetSum_measure]
  simp [lintegral_dirac]

/-- The empirical probability measure $\nu_n^\omega = \frac{1}{n-1} \sum_{w} \delta_w$ of the
critical points (zeros of `(randPoly Z n ω).derivative` counted with multiplicity) for `2 ≤ n`,
with fallback $\delta_0$ for $n < 2$. -/
def critEmpiricalMeasure {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) : ProbabilityMeasure ℂ :=
  if hn : 2 ≤ n then
    ⟨((n - 1 : ℕ) : ℝ≥0∞)⁻¹ • ((randPoly Z n ω).derivative.roots.map Measure.dirac).sum, by
      have hcard := derivative_randPoly_roots_card Z (by omega : 1 ≤ n) ω
      have hne : (randPoly Z n ω).derivative.roots.card ≠ 0 := by omega
      rw [← hcard]
      exact isProbabilityMeasure_multiset_sum_dirac hne⟩
  else
    diracProba 0

theorem critEmpiricalMeasure_def {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) :
    critEmpiricalMeasure Z n ω =
      if hn : 2 ≤ n then
        ⟨((n - 1 : ℕ) : ℝ≥0∞)⁻¹ • ((randPoly Z n ω).derivative.roots.map Measure.dirac).sum, by
          have hcard := derivative_randPoly_roots_card Z (by omega : 1 ≤ n) ω
          have hne : (randPoly Z n ω).derivative.roots.card ≠ 0 := by omega
          rw [← hcard]
          exact isProbabilityMeasure_multiset_sum_dirac hne⟩
      else
        diracProba 0 := by
  rfl

@[simp]
theorem coe_critEmpiricalMeasure_of_lt_two {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : n < 2)
    (ω : Ω) :
    (critEmpiricalMeasure Z n ω : Measure ℂ) = Measure.dirac 0 := by
  have hnot : ¬ 2 ≤ n := by omega
  simp [critEmpiricalMeasure, hnot, diracProba]

@[simp]
theorem coe_critEmpiricalMeasure_of_two_le {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) :
    (critEmpiricalMeasure Z n ω : Measure ℂ) =
      ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ • ((randPoly Z n ω).derivative.roots.map Measure.dirac).sum := by
  simp [critEmpiricalMeasure, hn]

/-- Evaluation of `critEmpiricalMeasure Z n ω` on any set `s : Set ℂ` for `2 ≤ n`. -/
theorem critEmpiricalMeasure_toMeasure_apply {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 2 ≤ n)
    (ω : Ω) (s : Set ℂ) :
    (critEmpiricalMeasure Z n ω : Measure ℂ) s =
      ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ * ((randPoly Z n ω).derivative.roots.map (s.indicator 1)).sum := by
  rw [coe_critEmpiricalMeasure_of_two_le Z hn ω, smul_apply, smul_eq_mul,
    multiset_sum_dirac_apply]

/-- Integral of any real-valued function against `critEmpiricalMeasure Z n ω` for `2 ≤ n`. -/
theorem integral_critEmpiricalMeasure {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 2 ≤ n) (ω : Ω)
    (f : ℂ → ℝ) :
    ∫ z, f z ∂(critEmpiricalMeasure Z n ω : Measure ℂ) =
      (n - 1 : ℝ)⁻¹ * ((randPoly Z n ω).derivative.roots.map f).sum := by
  rw [coe_critEmpiricalMeasure_of_two_le Z hn ω, integral_smul_measure,
    integral_multiset_sum_dirac]
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, hsub, smul_eq_mul]

/-- Lower Lebesgue integral of any `ℝ≥0∞`-valued function against `critEmpiricalMeasure Z n ω`
for `2 ≤ n`. -/
theorem lintegral_critEmpiricalMeasure {Ω : Type*} (Z : ℕ → Ω → ℂ) {n : ℕ} (hn : 2 ≤ n) (ω : Ω)
    (f : ℂ → ℝ≥0∞) :
    ∫⁻ z, f z ∂(critEmpiricalMeasure Z n ω : Measure ℂ) =
      ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ * ((randPoly Z n ω).derivative.roots.map f).sum := by
  rw [coe_critEmpiricalMeasure_of_two_le Z hn ω, lintegral_smul_measure,
    lintegral_multiset_sum_dirac, smul_eq_mul]

/-! ### Giry measurability of `rootEmpiricalMeasure` and `critEmpiricalMeasure` -/

private def symEmpiricalMeasure {m : ℕ} (hm : 1 ≤ m) (s : Sym ℂ m) : ProbabilityMeasure ℂ :=
  ⟨(m : ℝ≥0∞)⁻¹ • ((s : Multiset ℂ).map Measure.dirac).sum, by
    refine ⟨?_⟩
    rw [smul_apply, multiset_sum_dirac_univ, Sym.card_coe, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)⟩

private theorem continuous_symEmpiricalMeasure {m : ℕ} (hm : 1 ≤ m) :
    Continuous (symEmpiricalMeasure hm) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have hint : (fun s : Sym ℂ m ↦ ∫ z, f z ∂(symEmpiricalMeasure hm s : Measure ℂ)) =
      fun s : Sym ℂ m ↦ (m : ℝ)⁻¹ * ((s : Multiset ℂ).map f).sum := by
    funext s
    simp [symEmpiricalMeasure, integral_smul_measure, integral_multiset_sum_dirac,
      ENNReal.toReal_inv]
  rw [hint, Sym.continuous_iff_comp_ofFn]
  have hcomp : ((fun s : Sym ℂ m ↦ (m : ℝ)⁻¹ * ((s : Multiset ℂ).map f).sum) ∘ Sym.ofFn) =
      fun v : Fin m → ℂ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, f (v i) := by
    funext v
    simp [Function.comp_def, Sym.coe_ofFn, List.sum_ofFn]
  rw [hcomp]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    f.continuous.comp (continuous_apply i))

private def derivLowerCoeff (n : ℕ) (v : Fin n → ℂ) : Fin (n - 1) → ℂ :=
  fun i ↦ (n : ℂ)⁻¹ * ((∏ j : Fin n, (Polynomial.X - Polynomial.C (v j))).derivative).coeff i

private theorem continuous_derivLowerCoeff (n : ℕ) : Continuous (derivLowerCoeff n) := by
  refine continuous_pi fun i ↦ continuous_const.mul ?_
  have hcoeff : (fun v : Fin n → ℂ ↦
      ((∏ j : Fin n, (Polynomial.X - Polynomial.C (v j))).derivative).coeff i) =
      fun v : Fin n → ℂ ↦
        (∏ j : Fin n, (Polynomial.X - Polynomial.C (v j))).coeff ((i : ℕ) + 1) *
          ((i : ℂ) + 1) := by
    funext v
    rw [Polynomial.coeff_derivative]
  rw [hcoeff]
  exact (TauCeti.Polynomial.continuous_coeff_prod_X_sub_C Finset.univ ((i : ℕ) + 1)).mul
    continuous_const

/-- The root empirical measure `ω ↦ rootEmpiricalMeasure Z n ω` is Giry measurable whenever each
coordinate `Z k` is measurable. -/
theorem measurable_rootEmpiricalMeasure {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℂ}
    (hZ : ∀ k, Measurable (Z k)) (n : ℕ) :
    Measurable fun ω ↦ rootEmpiricalMeasure Z n ω := by
  by_cases hn : 1 ≤ n
  · let Φ : (Fin n → ℂ) → ProbabilityMeasure ℂ :=
      symEmpiricalMeasure hn ∘ Sym.ofFn
    have hΦ_cont : Continuous Φ :=
      (continuous_symEmpiricalMeasure hn).comp Sym.continuous_ofFn
    have hΦ_meas : Measurable Φ := hΦ_cont.measurable_probabilityMeasure
    have htuple : Measurable fun ω : Ω ↦ fun j : Fin n ↦ Z j ω :=
      measurable_pi_iff.mpr fun j ↦ hZ j
    have heq : (fun ω ↦ rootEmpiricalMeasure Z n ω) =
        fun ω ↦ Φ (fun j : Fin n ↦ Z j ω) := by
      funext ω
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_rootEmpiricalMeasure_of_one_le Z hn ω]
      simp only [Φ, Function.comp_apply, symEmpiricalMeasure, ProbabilityMeasure.coe_mk,
        Sym.coe_ofFn, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ Measure.dirac (Z k ω)) n]
    rw [heq]
    exact hΦ_meas.comp htuple
  · have heq : (fun ω ↦ rootEmpiricalMeasure Z n ω) = fun _ ↦ diracProba 0 := by
      funext ω
      simp [rootEmpiricalMeasure, hn]
    rw [heq]
    exact measurable_const

/-- The critical point empirical measure `ω ↦ critEmpiricalMeasure Z n ω` is Giry measurable
whenever each coordinate `Z k` is measurable. -/
theorem measurable_critEmpiricalMeasure {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℂ}
    (hZ : ∀ k, Measurable (Z k)) (n : ℕ) :
    Measurable fun ω ↦ critEmpiricalMeasure Z n ω := by
  by_cases hn : 2 ≤ n
  · have hm : 1 ≤ n - 1 := by omega
    let Φ : (Fin n → ℂ) → ProbabilityMeasure ℂ :=
      symEmpiricalMeasure hm ∘ (Sym.coeffHomeomorph ℂ (n - 1)).symm ∘ derivLowerCoeff n
    have hΦ_cont : Continuous Φ :=
      (continuous_symEmpiricalMeasure hm).comp
        ((Sym.coeffHomeomorph ℂ (n - 1)).symm.continuous.comp (continuous_derivLowerCoeff n))
    have hΦ_meas : Measurable Φ := hΦ_cont.measurable_probabilityMeasure
    have htuple : Measurable fun ω : Ω ↦ fun j : Fin n ↦ Z j ω :=
      measurable_pi_iff.mpr fun j ↦ hZ j
    have heq : (fun ω ↦ critEmpiricalMeasure Z n ω) =
        fun ω ↦ Φ (fun j : Fin n ↦ Z j ω) := by
      funext ω
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_critEmpiricalMeasure_of_two_le Z hn ω]
      simp only [Φ, Function.comp_apply, symEmpiricalMeasure, ProbabilityMeasure.coe_mk]
      congr 2
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn_inv_ne : (n : ℂ)⁻¹ ≠ 0 := inv_ne_zero hn_ne
      let q : ℂ[X] := Polynomial.C ((n : ℂ)⁻¹) * (randPoly Z n ω).derivative
      have hq_deg : q.natDegree = n - 1 := by
        rw [Polynomial.natDegree_C_mul hn_inv_ne,
          derivative_randPoly_natDegree Z (by omega : 1 ≤ n) ω]
      have hq_monic : q.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          derivative_randPoly_leadingCoeff Z (by omega : 1 ≤ n) ω, inv_mul_cancel₀ hn_ne]
      have hprod : (∏ j : Fin n, (Polynomial.X - Polynomial.C (Z j ω))) = randPoly Z n ω :=
        Fin.prod_univ_eq_prod_range (fun k ↦ Polynomial.X - Polynomial.C (Z k ω)) n
      have hcoeff : derivLowerCoeff n (fun j : Fin n ↦ Z j ω) =
          fun i : Fin (n - 1) ↦ q.coeff (i : ℕ) := by
        funext i
        simp [derivLowerCoeff, q, hprod, Polynomial.coeff_C_mul]
      rw [hcoeff, Sym.coeffHomeomorph_symm_apply,
        Sym.coeffEquiv_symm_coeff_of_monic hq_monic hq_deg]
      have hq_smul : q = (n : ℂ)⁻¹ • (randPoly Z n ω).derivative :=
        (Polynomial.smul_eq_C_mul _).symm
      rw [hq_smul, Polynomial.roots_smul_of_ne_zero (randPoly Z n ω).derivative hn_inv_ne]
    rw [heq]
    exact hΦ_meas.comp htuple
  · have hlt : n < 2 := by omega
    have heq : (fun ω ↦ critEmpiricalMeasure Z n ω) = fun _ ↦ diracProba 0 := by
      funext ω
      apply ProbabilityMeasure.toMeasure_injective
      simp [hlt, diracProba]
    rw [heq]
    exact measurable_const

/-! ### Logarithmic derivative -/

/-- The logarithmic derivative $S_n^\omega(z) = P_n'(\omega)(z) / P_n(\omega)(z)$ of the random
polynomial `randPoly Z n ω`. -/
def logDerivRand {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) (z : ℂ) : ℂ :=
  (randPoly Z n ω).derivative.eval z / (randPoly Z n ω).eval z

theorem logDerivRand_def {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) (z : ℂ) :
    logDerivRand Z n ω z = (randPoly Z n ω).derivative.eval z / (randPoly Z n ω).eval z := by
  rfl

@[simp, grind =]
theorem logDerivRand_zero {Ω : Type*} (Z : ℕ → Ω → ℂ) (ω : Ω) (z : ℂ) :
    logDerivRand Z 0 ω z = 0 := by
  simp [logDerivRand]

/-- Away from the roots $Z_0(\omega), \dots, Z_{n-1}(\omega)$, the logarithmic derivative expands
as the partial-fraction sum $\sum_{k=0}^{n-1} (z - Z_k(\omega))^{-1}$. -/
theorem logDerivRand_eq_sum {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) {z : ℂ}
    (hz : ∀ k < n, z ≠ Z k ω) :
    logDerivRand Z n ω z = ∑ k ∈ Finset.range n, (z - Z k ω)⁻¹ := by
  have heval : (randPoly Z n ω).eval z ≠ 0 := by
    rw [eval_randPoly, Finset.prod_ne_zero_iff]
    intro k hk
    exact sub_ne_zero.mpr (hz k (Finset.mem_range.mp hk))
  rw [logDerivRand,
    (IsAlgClosed.splits (randPoly Z n ω)).eval_derivative_div_eval_of_ne_zero heval,
    roots_randPoly, Multiset.map_map]
  simp [Finset.sum_eq_multiset_sum, one_div]

/-! ### Finite-support case -/

/-- A Borel measure `μ` on `ℂ` has finite topological support if and only if it is concentrated on
some finite subset `S : Finset ℂ` (`μ (S : Set ℂ)ᶜ = 0`). -/
theorem support_finite_iff_exists_finset (μ : Measure ℂ) :
    μ.support.Finite ↔ ∃ S : Finset ℂ, μ (S : Set ℂ)ᶜ = 0 := by
  refine ⟨fun hfin ↦ ⟨hfin.toFinset, ?_⟩, ?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact Measure.measure_compl_support
  · rintro ⟨S, hS⟩
    exact S.finite_toSet.subset (Measure.support_subset_of_isClosed S.finite_toSet.isClosed hS)

/-- Every point of a finite measure-support `μ.support` in `ℂ` is an atom (`0 < μ {z}`). -/
theorem measure_singleton_pos_of_mem_support {μ : Measure ℂ} (hfin : μ.support.Finite) {z : ℂ}
    (hz : z ∈ μ.support) :
    0 < μ {z} := by
  let U : Set ℂ := (μ.support \ {z})ᶜ
  have hU_open : IsOpen U := hfin.sdiff.isClosed.isOpen_compl
  have hzU : z ∈ U := by simp [U]
  have hpos : 0 < μ U := (Measure.mem_support_iff_forall z).mp hz U (hU_open.mem_nhds hzU)
  have hsub : U ⊆ {z} ∪ μ.supportᶜ := by
    intro w hw
    by_cases hwz : w = z
    · exact Or.inl hwz
    · refine Or.inr fun hwsupp ↦ hw ⟨hwsupp, hwz⟩
  have hle : μ U ≤ μ {z} + μ μ.supportᶜ :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [Measure.measure_compl_support, add_zero] at hle
  exact hpos.trans_le hle

private theorem measureReal_singleton_pos_of_mem_support {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hfin : μ.support.Finite) {z : ℂ} (hz : z ∈ μ.support) :
    0 < μ.real {z} :=
  ENNReal.toReal_pos (measure_singleton_pos_of_mem_support hfin hz).ne' (measure_ne_top μ {z})

/-- Multiplicity $N_n^\omega(z) = \#\{k < n \mid Z_k(\omega) = z\}$ of a value `z : ℂ` among the
first `n` roots `Z 0 ω, ..., Z (n - 1) ω`. -/
def rootCount {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) (z : ℂ) : ℕ :=
  ((Finset.range n).filter fun k ↦ Z k ω = z).card

theorem rootCount_def {Ω : Type*} (Z : ℕ → Ω → ℂ) (n : ℕ) (ω : Ω) (z : ℂ) :
    rootCount Z n ω z = ((Finset.range n).filter fun k ↦ Z k ω = z).card := by
  rfl

/-- If `Z k ω ∈ S` for all `k < n`, the multiplicities `rootCount Z n ω z` over `z ∈ S` sum to
`n`. -/
theorem sum_rootCount_eq {Ω : Type*} (Z : ℕ → Ω → ℂ) {S : Finset ℂ} {n : ℕ} {ω : Ω}
    (hmem : ∀ k < n, Z k ω ∈ S) :
    ∑ z ∈ S, rootCount Z n ω z = n := by
  have hmaps : ∀ k ∈ Finset.range n, Z k ω ∈ S := fun k hk ↦ hmem k (Finset.mem_range.mp hk)
  simpa [rootCount] using (Finset.card_eq_sum_card_fiberwise hmaps).symm

/-- If `Z k ω ∈ S` for all `k < n`, `randPoly Z n ω` factors as
$\prod_{z \in S} (X - z)^{N_n^\omega(z)}$. -/
theorem randPoly_eq_prod_pow_of_mem {Ω : Type*} (Z : ℕ → Ω → ℂ) {S : Finset ℂ} {n : ℕ} {ω : Ω}
    (hmem : ∀ k < n, Z k ω ∈ S) :
    randPoly Z n ω = ∏ z ∈ S, (Polynomial.X - Polynomial.C z) ^ rootCount Z n ω z := by
  have hmaps : ∀ k ∈ Finset.range n, Z k ω ∈ S := fun k hk ↦ hmem k (Finset.mem_range.mp hk)
  rw [randPoly, ← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun z _ ↦ ?_
  have hcongr : ∏ k ∈ (Finset.range n).filter (fun k ↦ Z k ω = z),
      (Polynomial.X - Polynomial.C (Z k ω)) =
      ∏ _k ∈ (Finset.range n).filter (fun k ↦ Z k ω = z), (Polynomial.X - Polynomial.C z) :=
    Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  rw [hcongr, Finset.prod_const, rootCount]

/-- The auxiliary polynomial $Q_r(X) = \sum_{z \in S} N_n^\omega(z) \prod_{w \in S \setminus \{z\}}
(X - w)$ capturing the non-trivial critical points when all roots belong to `S`. -/
def discreteAuxPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) (S : Finset ℂ) (n : ℕ) (ω : Ω) : ℂ[X] :=
  ∑ z ∈ S, Polynomial.C (rootCount Z n ω z : ℂ) *
    ∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w)

theorem discreteAuxPoly_def {Ω : Type*} (Z : ℕ → Ω → ℂ) (S : Finset ℂ) (n : ℕ) (ω : Ω) :
    discreteAuxPoly Z S n ω =
      ∑ z ∈ S, Polynomial.C (rootCount Z n ω z : ℂ) *
        ∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w) := by
  rfl

/-- Algebraic factorization of `(randPoly Z n ω).derivative` when all roots `Z k ω` (`k < n`) lie
in `S` and every `z ∈ S` appears at least once. -/
theorem derivative_randPoly_eq_mul_discreteAuxPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) {S : Finset ℂ}
    {n : ℕ} {ω : Ω} (hmem : ∀ k < n, Z k ω ∈ S) (hpos : ∀ z ∈ S, 1 ≤ rootCount Z n ω z) :
    (randPoly Z n ω).derivative =
      (∏ z ∈ S, (Polynomial.X - Polynomial.C z) ^ (rootCount Z n ω z - 1)) *
        discreteAuxPoly Z S n ω := by
  classical
  rw [randPoly_eq_prod_pow_of_mem Z hmem, Polynomial.derivative_prod_finset, discreteAuxPoly,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hderiv : ((Polynomial.X - Polynomial.C z) ^ rootCount Z n ω z).derivative =
      Polynomial.C (rootCount Z n ω z : ℂ) *
        (Polynomial.X - Polynomial.C z) ^ (rootCount Z n ω z - 1) := by
    simp [Polynomial.derivative_pow]
  have hrest : (∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w) ^ rootCount Z n ω w) =
      (∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w) ^ (rootCount Z n ω w - 1)) *
        (∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hw_pos : 1 ≤ rootCount Z n ω w := hpos w (S.mem_of_mem_erase hw)
    rw [← pow_succ, Nat.sub_add_cancel hw_pos]
  have hcombine : (Polynomial.X - Polynomial.C z) ^ (rootCount Z n ω z - 1) *
      (∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w) ^ (rootCount Z n ω w - 1)) =
      ∏ w ∈ S, (Polynomial.X - Polynomial.C w) ^ (rootCount Z n ω w - 1) :=
    Finset.mul_prod_erase S (fun w ↦ (Polynomial.X - Polynomial.C w) ^ (rootCount Z n ω w - 1)) hz
  rw [hderiv, hrest]
  calc
    ((∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w) ^ (rootCount Z n ω w - 1)) *
        ∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w)) *
        (Polynomial.C (rootCount Z n ω z : ℂ) *
          (Polynomial.X - Polynomial.C z) ^ (rootCount Z n ω z - 1))
      = ((Polynomial.X - Polynomial.C z) ^ (rootCount Z n ω z - 1) *
          ∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w) ^ (rootCount Z n ω w - 1)) *
          (Polynomial.C (rootCount Z n ω z : ℂ) *
            ∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w)) := by ring
    _ = (∏ w ∈ S, (Polynomial.X - Polynomial.C w) ^ (rootCount Z n ω w - 1)) *
          (Polynomial.C (rootCount Z n ω z : ℂ) *
            ∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w)) := by rw [hcombine]

private theorem coeff_discreteAuxPoly_top {Ω : Type*} (Z : ℕ → Ω → ℂ) {S : Finset ℂ} {n : ℕ}
    {ω : Ω} (hmem : ∀ k < n, Z k ω ∈ S) :
    (discreteAuxPoly Z S n ω).coeff (S.card - 1) = (n : ℂ) := by
  rw [discreteAuxPoly, Polynomial.finsetSum_coeff]
  trans ∑ z ∈ S, (rootCount Z n ω z : ℂ)
  · refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hdeg : (∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w)).natDegree = S.card - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C w]
      simp [Finset.card_erase_of_mem hz]
    have hmon : (∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C w
    rw [Polynomial.coeff_C_mul, ← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, mul_one]
  · rw [← Nat.cast_sum, sum_rootCount_eq Z hmem]

/-- When `1 ≤ n` and all roots `Z k ω` (`k < n`) lie in `S`, `discreteAuxPoly Z S n ω` has exact
degree `S.card - 1`. -/
theorem natDegree_discreteAuxPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) {S : Finset ℂ} {n : ℕ}
    (hn : 1 ≤ n) {ω : Ω} (hmem : ∀ k < n, Z k ω ∈ S) :
    (discreteAuxPoly Z S n ω).natDegree = S.card - 1 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [discreteAuxPoly]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun z hz ↦ ?_
    have hdeg : (∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w)).natDegree = S.card - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C w]
      simp [Finset.card_erase_of_mem hz]
    exact (Polynomial.natDegree_C_mul_le _ _).trans_eq hdeg
  · rw [coeff_discreteAuxPoly_top Z hmem]
    exact Nat.cast_ne_zero.mpr (by omega)

/-- When `1 ≤ n` and all roots `Z k ω` (`k < n`) lie in `S`, `discreteAuxPoly Z S n ω` is
nonzero. -/
theorem discreteAuxPoly_ne_zero {Ω : Type*} (Z : ℕ → Ω → ℂ) {S : Finset ℂ} {n : ℕ}
    (hn : 1 ≤ n) {ω : Ω} (hmem : ∀ k < n, Z k ω ∈ S) :
    discreteAuxPoly Z S n ω ≠ 0 := by
  intro hzero
  have h := coeff_discreteAuxPoly_top Z hmem
  rw [hzero, Polynomial.coeff_zero] at h
  exact Nat.cast_ne_zero.mpr (by omega) h.symm

/-- When `1 ≤ n` and all roots `Z k ω` (`k < n`) lie in `S`, `discreteAuxPoly Z S n ω` has
`S.card - 1` roots in `ℂ` counted with multiplicity. -/
theorem roots_card_discreteAuxPoly {Ω : Type*} (Z : ℕ → Ω → ℂ) {S : Finset ℂ} {n : ℕ}
    (hn : 1 ≤ n) {ω : Ω} (hmem : ∀ k < n, Z k ω ∈ S) :
    (discreteAuxPoly Z S n ω).roots.card = S.card - 1 := by
  rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (discreteAuxPoly Z S n ω)),
    natDegree_discreteAuxPoly Z hn hmem]

private theorem roots_prod_X_sub_C_pow (S : Finset ℂ) (m : ℂ → ℕ) :
    (∏ z ∈ S, (Polynomial.X - Polynomial.C z) ^ m z).roots =
      S.val.bind fun z ↦ Multiset.replicate (m z) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hmon1 : ((Polynomial.X - Polynomial.C a) ^ m a).Monic :=
      (Polynomial.monic_X_sub_C a).pow (m a)
    have hmon2 : (∏ z ∈ s, (Polynomial.X - Polynomial.C z) ^ m z).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun z _ ↦ (Polynomial.monic_X_sub_C z).pow (m z)
    rw [Finset.prod_insert ha,
      Polynomial.roots_mul (mul_ne_zero hmon1.ne_zero hmon2.ne_zero),
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, ih,
      Finset.insert_val_of_notMem ha, Multiset.cons_bind, Multiset.nsmul_singleton]

/-- Explicit decomposition of the critical-point multiset `(randPoly Z n ω).derivative.roots` when
`1 ≤ n`, all roots lie in `S`, and each `z ∈ S` appears at least once. -/
theorem derivative_randPoly_roots_of_mem {Ω : Type*} (Z : ℕ → Ω → ℂ) {S : Finset ℂ} {n : ℕ}
    (hn : 1 ≤ n) {ω : Ω} (hmem : ∀ k < n, Z k ω ∈ S) (hpos : ∀ z ∈ S, 1 ≤ rootCount Z n ω z) :
    (randPoly Z n ω).derivative.roots =
      (S.val.bind fun z ↦ Multiset.replicate (rootCount Z n ω z - 1) z) +
        (discreteAuxPoly Z S n ω).roots := by
  have hmon : (∏ z ∈ S, (Polynomial.X - Polynomial.C z) ^ (rootCount Z n ω z - 1)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun z _ ↦ (Polynomial.monic_X_sub_C z).pow _
  rw [derivative_randPoly_eq_mul_discreteAuxPoly Z hmem hpos,
    Polynomial.roots_mul (mul_ne_zero hmon.ne_zero (discreteAuxPoly_ne_zero Z hn hmem)),
    roots_prod_X_sub_C_pow]

private theorem ae_mem_and_tendsto_rootCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℂ} {Z : ℕ → Ω → ℂ}
    (hZ : ∀ k, Measurable (Z k)) (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hlaw : Measure.map (Z 0) P = μ)
    {S : Finset ℂ} (hS : μ (S : Set ℂ)ᶜ = 0) :
    ∀ᵐ ω ∂P, (∀ k, Z k ω ∈ S) ∧
      ∀ z ∈ S, Tendsto (fun n : ℕ ↦ (rootCount Z n ω z : ℝ) / (n : ℝ)) atTop
        (𝓝 (μ.real {z})) := by
  have hmem_ae : ∀ᵐ ω ∂P, ∀ k, Z k ω ∈ S := by
    rw [ae_all_iff]
    intro k
    have hmap_k : Measure.map (Z k) P = μ := (hident k).map_eq.trans hlaw
    have hmeas_compl : MeasurableSet (S : Set ℂ)ᶜ :=
      S.finite_toSet.isClosed.isOpen_compl.measurableSet
    rw [ae_iff]
    have hpre : {ω : Ω | ¬ Z k ω ∈ S} = Z k ⁻¹' (S : Set ℂ)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (hZ k) hmeas_compl, hmap_k, hS]
  have hslln : ∀ z ∈ S, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (rootCount Z n ω z : ℝ) / (n : ℝ)) atTop (𝓝 (μ.real {z})) := by
    intro z _
    let ind : ℂ → ℝ := ({z} : Set ℂ).indicator 1
    have hind_meas : Measurable ind := measurable_const.indicator (measurableSet_singleton z)
    let Y : ℕ → Ω → ℝ := fun k ω ↦ ind (Z k ω)
    have hY0_int : Integrable (Y 0) P := by
      refine Integrable.of_bound (hind_meas.comp (hZ 0)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ ?_)
      simp only [Y, ind, Real.norm_eq_abs]
      by_cases h : Z 0 ω = z <;> simp [h]
    have hY_indep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) Y) :=
      fun i j hij ↦ (hindep hij).comp hind_meas hind_meas
    have hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P P :=
      fun k ↦ (hident k).comp hind_meas
    have hY_mean : ∫ ω, Y 0 ω ∂P = μ.real {z} := by
      have haesm : AEStronglyMeasurable ind (Measure.map (Z 0) P) :=
        hind_meas.aestronglyMeasurable
      have hmap_int : ∫ ω, Y 0 ω ∂P = ∫ w, ind w ∂Measure.map (Z 0) P :=
        (integral_map (hZ 0).aemeasurable haesm).symm
      rw [hmap_int, hlaw, integral_indicator_one (measurableSet_singleton z)]
    have hY_sum : ∀ n ω, (∑ k ∈ Finset.range n, Y k ω) = (rootCount Z n ω z : ℝ) := by
      intro n ω
      simp only [Y, ind, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, rootCount,
        Finset.sum_boole]
    filter_upwards [ProbabilityTheory.strong_law_ae_real Y hY0_int hY_indep hY_ident] with ω hω
    simpa only [hY_sum, hY_mean] using hω
  filter_upwards [hmem_ae, (ae_ball_iff S.countable_toSet).mpr hslln] with ω h1 h2
  exact ⟨h1, h2⟩

private theorem integral_eq_sum_of_compl_null {μ : Measure ℂ} [IsFiniteMeasure μ] {S : Finset ℂ}
    (hS : μ (S : Set ℂ)ᶜ = 0) (φ : ℂ →ᵇ ℝ) :
    ∫ x, φ x ∂μ = ∑ z ∈ S, μ.real {z} * φ z := by
  have hrest : μ.restrict (S : Set ℂ) = μ := Measure.restrict_eq_self_of_ae_mem hS
  have hint : IntegrableOn φ (S : Set ℂ) μ := (φ.integrable (μ := μ)).integrableOn
  nth_rw 1 [← hrest]
  rw [MeasureTheory.setIntegral_finset S hint]
  simp [smul_eq_mul]

/-- Almost sure weak convergence of `rootEmpiricalMeasure Z n ω` to `μ` when the common law `μ`
of the i.i.d. roots `Z k` has finite support. -/
theorem ae_tendsto_rootEmpiricalMeasure_of_finite_support {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hlaw : Measure.map (Z 0) P = μ) (hfin : μ.support.Finite) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ rootEmpiricalMeasure Z n ω) atTop (𝓝 μ.toProbabilityMeasure) := by
  let S : Finset ℂ := hfin.toFinset
  have hS_null : μ (S : Set ℂ)ᶜ = 0 := by
    rw [Set.Finite.coe_toFinset]
    exact Measure.measure_compl_support
  filter_upwards [ae_mem_and_tendsto_rootCount hZ hindep hident hlaw hS_null] with ω ⟨hmem, hslln⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  rw [Measure.coe_toProbabilityMeasure, integral_eq_sum_of_compl_null hS_null φ]
  have hlim : Tendsto (fun n : ℕ ↦ ∑ z ∈ S, ((rootCount Z n ω z : ℝ) / (n : ℝ)) * φ z) atTop
      (𝓝 (∑ z ∈ S, μ.real {z} * φ z)) :=
    tendsto_finsetSum S fun z hz ↦ (hslln z hz).mul_const (φ z)
  refine hlim.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 1] with n hn
  have hn1 : 1 ≤ n := hn
  rw [integral_rootEmpiricalMeasure Z hn1 ω φ]
  have hmaps : ∀ k ∈ Finset.range n, Z k ω ∈ S := fun k _ ↦ hmem k
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hsum : (∑ k ∈ (Finset.range n).filter (fun k ↦ Z k ω = z), φ (Z k ω)) =
      ∑ _k ∈ (Finset.range n).filter (fun k ↦ Z k ω = z), φ z :=
    Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, rootCount]
  ring

/-- Almost sure weak convergence of `critEmpiricalMeasure Z n ω` to `μ` when the common law `μ`
of the i.i.d. roots `Z k` has finite support. -/
theorem ae_tendsto_critEmpiricalMeasure_of_finite_support {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hlaw : Measure.map (Z 0) P = μ) (hfin : μ.support.Finite) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ critEmpiricalMeasure Z n ω) atTop (𝓝 μ.toProbabilityMeasure) := by
  let S : Finset ℂ := hfin.toFinset
  have hS_null : μ (S : Set ℂ)ᶜ = 0 := by
    rw [Set.Finite.coe_toFinset]
    exact Measure.measure_compl_support
  filter_upwards [ae_mem_and_tendsto_rootCount hZ hindep hident hlaw hS_null] with ω ⟨hmem, hslln⟩
  have hev_pos : ∀ᶠ n : ℕ in atTop, ∀ z ∈ S, 1 ≤ rootCount Z n ω z := by
    rw [Filter.eventually_all_finset]
    intro z hz
    have hz_supp : z ∈ μ.support := (Set.Finite.mem_toFinset hfin).mp hz
    have hpos_z : 0 < μ.real {z} := measureReal_singleton_pos_of_mem_support hfin hz_supp
    filter_upwards [(tendsto_order.mp (hslln z hz)).1 0 hpos_z] with n hn
    by_contra hlt
    have hzero : rootCount Z n ω z = 0 := by omega
    simp [hzero] at hn
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1)⁻¹) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hsub
  have hratio_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have hinv_n : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hinv_n
    have hinv_sub : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1⁻¹) :=
      hinv_n.inv₀ one_ne_zero
    rw [inv_one] at hinv_sub
    refine hinv_sub.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop 2] with n hn
    have hn2 : 2 ≤ n := hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have hweight : ∀ z ∈ S,
      Tendsto (fun n : ℕ ↦ ((rootCount Z n ω z : ℝ) - 1) / ((n : ℝ) - 1)) atTop
        (𝓝 (μ.real {z})) := by
    intro z hz
    have h1 : Tendsto (fun n : ℕ ↦ (rootCount Z n ω z : ℝ) / (n : ℝ) - (n : ℝ)⁻¹) atTop
        (𝓝 (μ.real {z} - 0)) :=
      (hslln z hz).sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have h2 := h1.mul hratio_tendsto
    rw [sub_zero, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop 2] with n hn
    have hn2 : 2 ≤ n := hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    field_simp [hn_ne, hn1_ne]
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  rw [Measure.coe_toProbabilityMeasure, integral_eq_sum_of_compl_null hS_null φ]
  have hmain : Tendsto
      (fun n : ℕ ↦ ∑ z ∈ S, (((rootCount Z n ω z : ℝ) - 1) / ((n : ℝ) - 1)) * φ z)
      atTop (𝓝 (∑ z ∈ S, μ.real {z} * φ z)) :=
    tendsto_finsetSum S fun z hz ↦ (hweight z hz).mul_const (φ z)
  have herr : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) - 1)⁻¹ * ((discreteAuxPoly Z S n ω).roots.map φ).sum)
      atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1)⁻¹ * (((S.card - 1 : ℕ) : ℝ) * ‖φ‖))
        atTop (𝓝 0) := by
      simpa using hinv_tendsto.mul_const (((S.card - 1 : ℕ) : ℝ) * ‖φ‖)
    refine squeeze_zero_norm' ?_ hbound_lim
    filter_upwards [Filter.Ici_mem_atTop 2] with n hn
    have hn2 : 2 ≤ n := hn
    have hn_pos : (0 : ℝ) ≤ ((n : ℝ) - 1)⁻¹ := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      exact inv_nonneg.mpr (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn_pos]
    gcongr
    have hle : |((discreteAuxPoly Z S n ω).roots.map φ).sum| ≤
        (((discreteAuxPoly Z S n ω).roots.map fun _ ↦ ‖φ‖).sum) := by
      refine (Multiset.abs_sum_le_sum_abs).trans ?_
      rw [Multiset.map_map]
      exact Multiset.sum_map_le_sum_map _ _ fun w _ ↦ φ.norm_coe_le_norm w
    simpa [roots_card_discreteAuxPoly Z (by omega : 1 ≤ n) fun k _ ↦ hmem k] using hle
  have htot := hmain.add herr
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [Filter.Ici_mem_atTop 2, hev_pos] with n hn hpos_n
  have hn2 : 2 ≤ n := hn
  rw [integral_critEmpiricalMeasure Z hn2 ω φ,
    derivative_randPoly_roots_of_mem Z (by omega : 1 ≤ n) (fun k _ ↦ hmem k) hpos_n,
    Multiset.map_add, Multiset.sum_add, mul_add]
  congr 1
  have hbind : ((S.val.bind fun z ↦ Multiset.replicate (rootCount Z n ω z - 1) z).map φ).sum =
      ∑ z ∈ S, ((rootCount Z n ω z - 1 : ℕ) : ℝ) * φ z := by
    simp only [Multiset.map_bind, Multiset.map_replicate, Multiset.sum_bind,
      Multiset.sum_replicate, nsmul_eq_mul, Finset.sum_map_val]
  rw [hbind, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hsub_z : ((rootCount Z n ω z - 1 : ℕ) : ℝ) = (rootCount Z n ω z : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (hpos_n z hz)
  rw [hsub_z]
  ring

/-! ### Generic circle upper bound on the logarithmic derivative -/

private def invSqrtDist (a : ℂ) (r : ℝ) (w : ℂ) : ℝ≥0∞ :=
  if r = ‖w - a‖ then ⊤ else ENNReal.ofReal (|r - ‖w - a‖| ^ (-1 / 2 : ℝ))

private def invSqrtDistNear (a : ℂ) (r : ℝ) (w : ℂ) : ℝ≥0∞ :=
  if |r - ‖w - a‖| ≤ 1 then invSqrtDist a r w else 0

private theorem measurable_invSqrtDist_uncurry (a : ℂ) :
    Measurable fun p : ℝ × ℂ ↦ invSqrtDist a p.1 p.2 := by
  have hdiff : Continuous fun p : ℝ × ℂ ↦ p.1 - ‖p.2 - a‖ :=
    continuous_fst.sub ((continuous_snd.sub continuous_const).norm)
  have heq_set : MeasurableSet {p : ℝ × ℂ | p.1 = ‖p.2 - a‖} :=
    (isClosed_eq continuous_fst ((continuous_snd.sub continuous_const).norm)).measurableSet
  have hrpow : Measurable fun p : ℝ × ℂ ↦ ENNReal.ofReal (|p.1 - ‖p.2 - a‖| ^ (-1 / 2 : ℝ)) :=
    ENNReal.measurable_ofReal.comp ((hdiff.abs.measurable).pow_const (-1 / 2 : ℝ))
  exact Measurable.ite heq_set measurable_const hrpow

private theorem measurable_invSqrtDistNear_uncurry (a : ℂ) :
    Measurable fun p : ℝ × ℂ ↦ invSqrtDistNear a p.1 p.2 := by
  have hnear : MeasurableSet {p : ℝ × ℂ | |p.1 - ‖p.2 - a‖| ≤ 1} :=
    (isClosed_le (continuous_fst.sub ((continuous_snd.sub continuous_const).norm)).abs
      continuous_const).measurableSet
  exact Measurable.ite hnear (measurable_invSqrtDist_uncurry a) measurable_const

private theorem invSqrtDist_le_near_add_one (a : ℂ) (r : ℝ) (w : ℂ) :
    invSqrtDist a r w ≤ invSqrtDistNear a r w + 1 := by
  simp only [invSqrtDistNear]
  split_ifs with hle
  · exact le_self_add
  · rw [zero_add]
    have hgt : 1 < |r - ‖w - a‖| := lt_of_not_ge hle
    have hne : r ≠ ‖w - a‖ := fun heq ↦ by
      rw [heq, sub_self, abs_zero] at hgt
      linarith
    simp only [invSqrtDist, hne, ↓reduceIte]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_one_of_one_le_of_nonpos hgt.le (by norm_num))

private theorem lintegral_invSqrtDistNear_lt_top :
    (∫⁻ t in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ)) ∂(volume : Measure ℝ)) <
      ⊤ := by
  have hloc : LocallyIntegrable (fun t : ℝ ↦ |t| ^ (-1 / 2 : ℝ)) (volume : Measure ℝ) := by
    refine MeasureTheory.locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1 / 2)
      (by simp) (by simp; norm_num)
      (Eventually.of_forall fun t ↦ ?_)
      ((continuous_abs.measurable.pow_const (-1 / 2 : ℝ)).aestronglyMeasurable)
    have hnn : 0 ≤ |t| ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg t) _
    rw [Real.norm_of_nonneg hnn, Real.norm_eq_abs, one_mul]
    have hexp : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
    rw [hexp]
  have hint : IntegrableOn (fun t : ℝ ↦ |t| ^ (-1 / 2 : ℝ)) (Set.Icc (-1 : ℝ) 1) volume :=
    hloc.integrableOn_isCompact isCompact_Icc
  have heq : (∫⁻ t in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ)) ∂volume) =
      ∫⁻ t in Set.Icc (-1 : ℝ) 1, ‖|t| ^ (-1 / 2 : ℝ)‖ₑ ∂volume := by
    refine lintegral_congr fun t ↦ ?_
    have hnn : 0 ≤ |t| ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg t) _
    rw [← ofReal_norm, Real.norm_of_nonneg hnn]
  rw [heq]
  exact hint.2

private theorem lintegral_invSqrtDistNear_eq (a w : ℂ) :
    (∫⁻ r : ℝ, invSqrtDistNear a r w ∂(volume : Measure ℝ)) =
      ∫⁻ t in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ)) ∂(volume : Measure ℝ) := by
  let g : ℝ → ℝ≥0∞ :=
    (Set.Icc (-1 : ℝ) 1).indicator fun t ↦ ENNReal.ofReal (|t| ^ (-1 / 2 : ℝ))
  have hae : (fun r : ℝ ↦ invSqrtDistNear a r w) =ᵐ[volume] fun r : ℝ ↦ g (r - ‖w - a‖) := by
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ ‖w - a‖ := by
      rw [ae_iff]
      have : {r : ℝ | ¬ r ≠ ‖w - a‖} = {‖w - a‖} := by ext r; simp
      rw [this]
      exact measure_singleton _
    filter_upwards [hne] with r hr
    simp only [invSqrtDistNear, invSqrtDist, hr, ↓reduceIte, g, Set.indicator_apply,
      Set.mem_Icc, abs_le]
  rw [lintegral_congr_ae hae]
  have htrans : (∫⁻ r : ℝ, g (r + (-‖w - a‖)) ∂volume) = ∫⁻ t : ℝ, g t ∂volume :=
    lintegral_add_right_eq_self g (-‖w - a‖)
  simpa only [sub_eq_add_neg, g, lintegral_indicator measurableSet_Icc] using htrans

private theorem ae_lintegral_invSqrtDist_lt_top (μ : Measure ℂ) [IsProbabilityMeasure μ] (a : ℂ) :
    ∀ᵐ r : ℝ ∂((volume : Measure ℝ).restrict (Set.Ioi 0)),
      0 < r ∧ (∫⁻ w : ℂ, invSqrtDist a r w ∂μ) < ⊤ := by
  have hmeas_int : Measurable fun r : ℝ ↦ ∫⁻ w : ℂ, invSqrtDistNear a r w ∂μ :=
    (measurable_invSqrtDistNear_uncurry a).lintegral_prod_right'
  have htonelli : (∫⁻ r : ℝ, (∫⁻ w : ℂ, invSqrtDistNear a r w ∂μ) ∂volume) < ⊤ := by
    rw [lintegral_lintegral_swap (measurable_invSqrtDistNear_uncurry a).aemeasurable]
    simp_rw [lintegral_invSqrtDistNear_eq a]
    rw [lintegral_const, measure_univ, mul_one]
    exact lintegral_invSqrtDistNear_lt_top
  have hae_vol : ∀ᵐ r : ℝ ∂(volume : Measure ℝ),
      (∫⁻ w : ℂ, invSqrtDistNear a r w ∂μ) < ⊤ :=
    ae_lt_top hmeas_int htonelli.ne
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi, ae_restrict_of_ae hae_vol] with r hr hfin
  refine ⟨hr, ?_⟩
  have hle : (∫⁻ w : ℂ, invSqrtDist a r w ∂μ) ≤
      (∫⁻ w : ℂ, (invSqrtDistNear a r w + 1) ∂μ) :=
    lintegral_mono fun w ↦ invSqrtDist_le_near_add_one a r w
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, one_mul] at hle
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hfin, ENNReal.one_lt_top⟩)

private def majorGoodSet {Ω : Type*} (Z : ℕ → Ω → ℂ) : Set (Ω × (ℂ × ℝ)) :=
  {q | 0 < q.2.2 ∧ (∀ k : ℕ, Z k q.1 ∉ Metric.sphere q.2.1 q.2.2) ∧
    ∃ M : ℕ, ∀ n : ℕ,
      ∑ k ∈ Finset.range n, |q.2.2 - ‖Z k q.1 - q.2.1‖| ^ (-1 / 2 : ℝ) ≤ (M : ℝ) * n}

private theorem measurableSet_majorGoodSet {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℂ}
    (hZ : ∀ k, Measurable (Z k)) :
    MeasurableSet (majorGoodSet Z) := by
  have hm_pos : MeasurableSet {q : Ω × (ℂ × ℝ) | 0 < q.2.2} :=
    measurableSet_Ioi.preimage (measurable_snd.comp measurable_snd)
  have hm_dist : ∀ k : ℕ, Measurable fun q : Ω × (ℂ × ℝ) ↦ ‖Z k q.1 - q.2.1‖ := fun k ↦
    (((hZ k).comp measurable_fst).sub (measurable_fst.comp measurable_snd)).norm
  have hm_sphere : MeasurableSet
      {q : Ω × (ℂ × ℝ) | ∀ k : ℕ, Z k q.1 ∉ Metric.sphere q.2.1 q.2.2} := by
    have heq : {q : Ω × (ℂ × ℝ) | ∀ k : ℕ, Z k q.1 ∉ Metric.sphere q.2.1 q.2.2} =
        ⋂ k : ℕ, {q : Ω × (ℂ × ℝ) | ‖Z k q.1 - q.2.1‖ ≠ q.2.2} := by
      ext q
      simp [mem_sphere_iff_norm]
    rw [heq]
    exact MeasurableSet.iInter fun k ↦
      (measurableSet_eq_fun (hm_dist k) (measurable_snd.comp measurable_snd)).compl
  have hm_bound : MeasurableSet {q : Ω × (ℂ × ℝ) | ∃ M : ℕ, ∀ n : ℕ,
      ∑ k ∈ Finset.range n, |q.2.2 - ‖Z k q.1 - q.2.1‖| ^ (-1 / 2 : ℝ) ≤ (M : ℝ) * n} := by
    have heq : {q : Ω × (ℂ × ℝ) | ∃ M : ℕ, ∀ n : ℕ,
        ∑ k ∈ Finset.range n, |q.2.2 - ‖Z k q.1 - q.2.1‖| ^ (-1 / 2 : ℝ) ≤ (M : ℝ) * n} =
        ⋃ M : ℕ, ⋂ n : ℕ, {q : Ω × (ℂ × ℝ) |
          ∑ k ∈ Finset.range n, |q.2.2 - ‖Z k q.1 - q.2.1‖| ^ (-1 / 2 : ℝ) ≤ (M : ℝ) * n} := by
      ext q
      simp
    rw [heq]
    refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun n ↦ ?_
    have hsum_meas : Measurable fun q : Ω × (ℂ × ℝ) ↦
        ∑ k ∈ Finset.range n, |q.2.2 - ‖Z k q.1 - q.2.1‖| ^ (-1 / 2 : ℝ) :=
      Finset.measurable_sum _ fun k _ ↦
        (((measurable_snd.comp measurable_snd).sub (hm_dist k)).norm.pow_const (-1 / 2 : ℝ))
    exact measurableSet_le hsum_meas measurable_const
  exact hm_pos.inter (hm_sphere.inter hm_bound)

private theorem ae_mem_majorGoodSet_fiber {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hfin : (∫⁻ w : ℂ, invSqrtDist a r w ∂Measure.map (Z 0) P) < ⊤) :
    ∀ᵐ ω ∂P, (ω, (a, r)) ∈ majorGoodSet Z := by
  let μ : Measure ℂ := Measure.map (Z 0) P
  have hμ_sphere : μ (Metric.sphere a r) = 0 := by
    by_contra hne
    have htop : ⊤ ≤ ∫⁻ w : ℂ, invSqrtDist a r w ∂μ := calc
      ⊤ = ⊤ * μ (Metric.sphere a r) := (ENNReal.top_mul hne).symm
      _ = ∫⁻ _w in Metric.sphere a r, (⊤ : ℝ≥0∞) ∂μ := by simp
      _ ≤ ∫⁻ w in Metric.sphere a r, invSqrtDist a r w ∂μ := by
        refine setLIntegral_mono' Metric.isClosed_sphere.measurableSet fun w hw ↦ ?_
        have hnorm : r = ‖w - a‖ := (mem_sphere_iff_norm.mp hw).symm
        simp [invSqrtDist, hnorm]
      _ ≤ ∫⁻ w : ℂ, invSqrtDist a r w ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
    exact not_top_lt (htop.trans_lt hfin)
  have hae_sphere : ∀ᵐ ω ∂P, ∀ k : ℕ, Z k ω ∉ Metric.sphere a r := by
    rw [ae_all_iff]
    intro k
    have hmap_k : Measure.map (Z k) P = μ := (hident k).map_eq
    rw [ae_iff]
    have hpre : {ω : Ω | ¬ Z k ω ∉ Metric.sphere a r} = Z k ⁻¹' Metric.sphere a r := by
      ext ω
      simp
    rw [hpre, ← Measure.map_apply (hZ k) Metric.isClosed_sphere.measurableSet, hmap_k, hμ_sphere]
  let g : ℂ → ℝ := fun w ↦ |r - ‖w - a‖| ^ (-1 / 2 : ℝ)
  have hg_meas : Measurable g :=
    ((measurable_const.sub ((measurable_id.sub measurable_const).norm)).norm).pow_const
      (-1 / 2 : ℝ)
  let X : ℕ → Ω → ℝ := fun k ω ↦ g (Z k ω)
  have hX0_int : Integrable (X 0) P := by
    refine ⟨(hg_meas.comp (hZ 0)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have henorm : (∫⁻ ω, ‖X 0 ω‖ₑ ∂P) = ∫⁻ w, ENNReal.ofReal (g w) ∂μ := by
      have h1 : (fun ω ↦ ‖X 0 ω‖ₑ) = fun ω ↦ ENNReal.ofReal (g (Z 0 ω)) := by
        funext ω
        have hnn : 0 ≤ g (Z 0 ω) := Real.rpow_nonneg (abs_nonneg _) _
        rw [← ofReal_norm, Real.norm_of_nonneg hnn]
      rw [h1]
      exact (lintegral_map (ENNReal.measurable_ofReal.comp hg_meas) (hZ 0)).symm
    rw [henorm]
    refine (lintegral_mono fun w ↦ ?_).trans_lt hfin
    simp only [invSqrtDist]
    split_ifs
    · exact le_top
    · exact le_rfl
  have hX_indep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) X) :=
    fun i j hij ↦ (hindep hij).comp hg_meas hg_meas
  have hX_ident : ∀ k, IdentDistrib (X k) (X 0) P P :=
    fun k ↦ (hident k).comp hg_meas
  filter_upwards [hae_sphere,
    ProbabilityTheory.strong_law_ae_real X hX0_int hX_indep hX_ident] with ω hω_sph hω_slln
  obtain ⟨B, hB⟩ := hω_slln.bddAbove_range
  obtain ⟨M, hM⟩ := exists_nat_ge B
  refine ⟨hr, hω_sph, M, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hdiv : (∑ k ∈ Finset.range n, X k ω) / (n : ℝ) ≤ (M : ℝ) :=
      (hB ⟨n, rfl⟩).trans hM
    exact (div_le_iff₀ hn_pos).mp hdiv

private theorem ae_ae_majorGoodSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) :
    ∀ᵐ ω ∂P,
      ∀ᵐ (p : ℂ × ℝ) ∂((volume : Measure ℂ).prod (volume.restrict (Set.Ioi (0 : ℝ)))),
        (ω, p) ∈ majorGoodSet Z := by
  have hm := measurableSet_majorGoodSet hZ
  rw [Measure.ae_ae_comm hm]
  have hm_sec : MeasurableSet {p : ℂ × ℝ | ∀ᵐ ω ∂P, (ω, p) ∈ majorGoodSet Z} := by
    have heq : {p : ℂ × ℝ | ∀ᵐ ω ∂P, (ω, p) ∈ majorGoodSet Z} =
        (fun p : ℂ × ℝ ↦ P (Prod.mk p ⁻¹' (Prod.swap ⁻¹' (majorGoodSet Z)ᶜ))) ⁻¹' {0} := by
      ext p
      simp [ae_iff, Set.preimage]
    rw [heq]
    exact (measurable_measure_prodMk_left (measurable_swap hm.compl)) (measurableSet_singleton 0)
  rw [Measure.ae_prod_iff_ae_ae hm_sec]
  refine Eventually.of_forall fun a ↦ ?_
  filter_upwards [ae_lintegral_invSqrtDist_lt_top (Measure.map (Z 0) P) a] with r ⟨hr, hfin⟩
  exact ae_mem_majorGoodSet_fiber hZ hindep hident hr hfin

private theorem norm_logDerivRand_le_of_majorGoodSet {Ω : Type*} {Z : ℕ → Ω → ℂ} {ω : Ω}
    {a : ℂ} {r : ℝ} (hsphere : ∀ k : ℕ, Z k ω ∉ Metric.sphere a r) {M : ℕ}
    (hM : ∀ n : ℕ, ∑ k ∈ Finset.range n, |r - ‖Z k ω - a‖| ^ (-1 / 2 : ℝ) ≤ (M : ℝ) * n)
    (n : ℕ) {z : ℂ} (hz : z ∈ Metric.sphere a r) :
    ‖logDerivRand Z n ω z‖ ≤ (M : ℝ) ^ 2 * (n : ℝ) ^ 3 := by
  have hz_norm : ‖z - a‖ = r := mem_sphere_iff_norm.mp hz
  have hne : ∀ k < n, z ≠ Z k ω := by
    intro k _ hzk
    exact hsphere k (hzk ▸ hz)
  rw [logDerivRand_eq_sum Z n ω hne]
  refine (norm_sum_le (Finset.range n) _).trans ?_
  have hterm : ∀ k ∈ Finset.range n, ‖(z - Z k ω)⁻¹‖ ≤ (M : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
    intro k hk
    have hk_not : Z k ω ∉ Metric.sphere a r := hsphere k
    have hdist_ne : r - ‖Z k ω - a‖ ≠ 0 := by
      intro h0
      exact hk_not (mem_sphere_iff_norm.mpr (sub_eq_zero.mp h0).symm)
    have hd_pos : 0 < |r - ‖Z k ω - a‖| := abs_pos.mpr hdist_ne
    have htri : |r - ‖Z k ω - a‖| ≤ ‖z - Z k ω‖ := by
      have hsub : (z - a) - (Z k ω - a) = z - Z k ω := by ring
      rw [← hz_norm, ← hsub]
      exact abs_norm_sub_norm_le (z - a) (Z k ω - a)
    have hinv_le : ‖(z - Z k ω)⁻¹‖ ≤ |r - ‖Z k ω - a‖|⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hd_pos htri
    have hsingle : |r - ‖Z k ω - a‖| ^ (-1 / 2 : ℝ) ≤ (M : ℝ) * n := calc
      |r - ‖Z k ω - a‖| ^ (-1 / 2 : ℝ)
        ≤ ∑ j ∈ Finset.range n, |r - ‖Z j ω - a‖| ^ (-1 / 2 : ℝ) :=
          Finset.single_le_sum (f := fun j ↦ |r - ‖Z j ω - a‖| ^ (-1 / 2 : ℝ))
            (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hk
      _ ≤ (M : ℝ) * n := hM n
    have hsq : |r - ‖Z k ω - a‖|⁻¹ ≤ ((M : ℝ) * n) ^ 2 := by
      have hrpow_sq : (|r - ‖Z k ω - a‖| ^ (-1 / 2 : ℝ)) ^ 2 = |r - ‖Z k ω - a‖|⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd_pos.le]
        norm_num
        exact Real.rpow_neg_one _
      rw [← hrpow_sq]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hd_pos.le _) hsingle 2
    exact hinv_le.trans (hsq.trans_eq (by ring))
  calc
    ∑ k ∈ Finset.range n, ‖(z - Z k ω)⁻¹‖
      ≤ ∑ _k ∈ Finset.range n, (M : ℝ) ^ 2 * (n : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (M : ℝ) ^ 2 * (n : ℝ) ^ 3 := by simp; ring

private theorem posLog_le_of_le_mul_cube {M n : ℕ} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ (M : ℝ) ^ 2 * (n : ℝ) ^ 3) (hn : 2 ≤ n) :
    log⁺ x ≤ (log⁺ ((M : ℝ) ^ 2) / Real.log 2 + 3) * Real.log n := by
  have h1 : log⁺ x ≤ log⁺ ((M : ℝ) ^ 2 * (n : ℝ) ^ 3) :=
    Real.posLog_le_posLog (by linarith) hx
  have h2 : log⁺ ((M : ℝ) ^ 2 * (n : ℝ) ^ 3) ≤ log⁺ ((M : ℝ) ^ 2) + 3 * Real.log n := by
    calc
      log⁺ ((M : ℝ) ^ 2 * (n : ℝ) ^ 3)
        ≤ log⁺ ((M : ℝ) ^ 2) + log⁺ ((n : ℝ) ^ 3) := Real.posLog_mul
      _ = log⁺ ((M : ℝ) ^ 2) + 3 * log⁺ (n : ℝ) := by
        rw [Real.posLog_pow 3 (n : ℝ)]
        norm_num
      _ = log⁺ ((M : ℝ) ^ 2) + 3 * Real.log n := by rw [Real.log_of_nat_eq_posLog]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log 2 ≤ Real.log n :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn)
  have h3 : log⁺ ((M : ℝ) ^ 2) ≤ (log⁺ ((M : ℝ) ^ 2) / Real.log 2) * Real.log n := by
    calc
      log⁺ ((M : ℝ) ^ 2) = (log⁺ ((M : ℝ) ^ 2) / Real.log 2) * Real.log 2 := by
        rw [div_mul_cancel₀ _ hlog2.ne']
      _ ≤ (log⁺ ((M : ℝ) ^ 2) / Real.log 2) * Real.log n :=
        mul_le_mul_of_nonneg_left hlog_le (div_nonneg Real.posLog_nonneg hlog2.le)
  calc
    log⁺ x ≤ log⁺ ((M : ℝ) ^ 2) + 3 * Real.log n := h1.trans h2
    _ ≤ (log⁺ ((M : ℝ) ^ 2) / Real.log 2) * Real.log n + 3 * Real.log n := by gcongr
    _ = (log⁺ ((M : ℝ) ^ 2) / Real.log 2 + 3) * Real.log n := by ring

/-- Almost surely with respect to `P`, for Lebesgue-almost every circle parameter
`(a, r) ∈ ℂ × (0, ∞)`, no root `Z k ω` lies on `Metric.sphere a r` and
`log⁺ ‖logDerivRand Z n ω z‖` is bounded uniformly in `z ∈ Metric.sphere a r` by `C * Real.log n`
for all `n ≥ 2`. -/
theorem ae_logPos_sup_logDeriv_isBigO_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) :
    ∀ᵐ ω ∂P, ∀ᵐ (p : ℂ × ℝ) ∂((volume : Measure ℂ).prod (volume.restrict (Set.Ioi (0 : ℝ)))),
      (∀ k, Z k ω ∉ Metric.sphere p.1 p.2) ∧
        ∃ C : ℝ, ∀ n ≥ 2, ∀ z ∈ Metric.sphere p.1 p.2,
          log⁺ ‖logDerivRand Z n ω z‖ ≤ C * Real.log n := by
  filter_upwards [ae_ae_majorGoodSet hZ hindep hident] with ω hω
  filter_upwards [hω] with p ⟨_, hsphere, M, hM⟩
  refine ⟨hsphere, log⁺ ((M : ℝ) ^ 2) / Real.log 2 + 3, fun n hn z hz ↦ ?_⟩
  exact posLog_le_of_le_mul_cube (norm_nonneg _)
    (norm_logDerivRand_le_of_majorGoodSet hsphere hM n hz) hn

/-- Supremum and `IsBigO` formulation of the generic-circle logarithmic derivative upper bound:
almost surely in `ω`, for Lebesgue-almost every `(a, r) ∈ ℂ × (0, ∞)`, `0 < r`, no root `Z k ω`
lies on `Metric.sphere a r`, `‖logDerivRand Z n ω ·‖` is bounded above on `Metric.sphere a r` for
every `n`, and both `⨆ z : Metric.sphere a r, log⁺ ‖logDerivRand Z n ω z‖` and
`log⁺ (⨆ z : Metric.sphere a r, ‖logDerivRand Z n ω z‖)` are `O(Real.log n)` as `n → ∞`. -/
theorem ae_iSup_logPos_logDeriv_isBigO_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) :
    ∀ᵐ ω ∂P, ∀ᵐ (p : ℂ × ℝ) ∂((volume : Measure ℂ).prod (volume.restrict (Set.Ioi (0 : ℝ)))),
      0 < p.2 ∧ (∀ k, Z k ω ∉ Metric.sphere p.1 p.2) ∧
        (∀ n : ℕ, BddAbove (Set.range fun z : Metric.sphere p.1 p.2 ↦ ‖logDerivRand Z n ω z‖)) ∧
        (∃ C : ℝ, ∀ n ≥ 2,
          (⨆ z : Metric.sphere p.1 p.2, log⁺ ‖logDerivRand Z n ω z‖) ≤ C * Real.log n ∧
          log⁺ (⨆ z : Metric.sphere p.1 p.2, ‖logDerivRand Z n ω z‖) ≤ C * Real.log n) ∧
        Asymptotics.IsBigO atTop
          (fun n : ℕ ↦ ⨆ z : Metric.sphere p.1 p.2, log⁺ ‖logDerivRand Z n ω z‖)
          (fun n : ℕ ↦ Real.log n) ∧
        Asymptotics.IsBigO atTop
          (fun n : ℕ ↦ log⁺ (⨆ z : Metric.sphere p.1 p.2, ‖logDerivRand Z n ω z‖))
          (fun n : ℕ ↦ Real.log n) := by
  filter_upwards [ae_ae_majorGoodSet hZ hindep hident] with ω hω
  filter_upwards [hω] with p ⟨hr, hsphere, M, hM⟩
  let C : ℝ := log⁺ ((M : ℝ) ^ 2) / Real.log 2 + 3
  have hne : Nonempty (Metric.sphere p.1 p.2) := by
    refine ⟨⟨p.1 + (p.2 : ℂ), ?_⟩⟩
    rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hbdd : ∀ n : ℕ,
      BddAbove (Set.range fun z : Metric.sphere p.1 p.2 ↦ ‖logDerivRand Z n ω z‖) := fun n ↦
    ⟨(M : ℝ) ^ 2 * (n : ℝ) ^ 3, by
      rintro _ ⟨z, rfl⟩
      exact norm_logDerivRand_le_of_majorGoodSet hsphere hM n z.2⟩
  have hpt : ∀ n ≥ 2, ∀ z : Metric.sphere p.1 p.2,
      log⁺ ‖logDerivRand Z n ω z‖ ≤ C * Real.log n :=
    fun n hn z ↦ posLog_le_of_le_mul_cube (norm_nonneg _)
      (norm_logDerivRand_le_of_majorGoodSet hsphere hM n z.2) hn
  have hsup1 : ∀ n ≥ 2,
      (⨆ z : Metric.sphere p.1 p.2, log⁺ ‖logDerivRand Z n ω z‖) ≤ C * Real.log n :=
    fun n hn ↦ ciSup_le (hpt n hn)
  have hsup2 : ∀ n ≥ 2,
      log⁺ (⨆ z : Metric.sphere p.1 p.2, ‖logDerivRand Z n ω z‖) ≤ C * Real.log n := by
    intro n hn
    refine posLog_le_of_le_mul_cube ?_ ?_ hn
    · exact le_ciSup_of_le (hbdd n) hne.some (norm_nonneg _)
    · exact ciSup_le fun z ↦ norm_logDerivRand_le_of_majorGoodSet hsphere hM n z.2
  refine ⟨hr, hsphere, hbdd, ⟨C, fun n hn ↦ ⟨hsup1 n hn, hsup2 n hn⟩⟩, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.Ici_mem_atTop 2] with n hn
    have hn2 : 2 ≤ n := hn
    have hsup_nn : 0 ≤ ⨆ z : Metric.sphere p.1 p.2, log⁺ ‖logDerivRand Z n ω z‖ :=
      le_ciSup_of_le (⟨C * Real.log n, by rintro _ ⟨z, rfl⟩; exact hpt n hn2 z⟩)
        hne.some Real.posLog_nonneg
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.norm_of_nonneg hsup_nn, Real.norm_of_nonneg hlog_nn]
    exact hsup1 n hn2
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.Ici_mem_atTop 2] with n hn
    have hn2 : 2 ≤ n := hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [Real.norm_of_nonneg Real.posLog_nonneg, Real.norm_of_nonneg hlog_nn]
    exact hsup2 n hn2

end Papers.arxiv_2301_06973

end
