module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Thurnher, George Haller, Shobhit
   Jain, "Nonautonomous Spectral Submanifolds for Model Reduction of Nonlinear Mechanical
   Systems under Parametric Resonance", arXiv:2307.10240v1, https://arxiv.org/abs/2307.10240.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Index Calculus and Multivariate Power Series Composition

Multi-index calculus, formal power series composition coefficients, Haro–Ponsioen recursion,
formal directional derivatives, multi-index counting versus tensor redundancy, and phase-space
multi-index splitting from `arXiv:2307.10240v1` under standard Lean axioms (`Fin M →₀ ℕ` and
`MvPowerSeries σ R`).

## Main declarations

* `spectralSum`, `shiftedSpectralSum`, `evalMonomial`, `hasDerivAt_evalMonomial`.
* `scalarCompCoeff`, `vecCompCoeff`, `vecCompCoeff_congr_lt`, `scalarCompCoeff_recursion`,
  `scalarCompCoeff_recursion_minSupportIndex`, `coeff_subst_eq_finsum_vecCompCoeff`.
* `formalDirDeriv`, `coeff_formalDirDeriv`, `coeff_formalDirDeriv_autonomous_decomp`,
  `coeff_formalDirDeriv_nonaut_left`, `coeff_formalDirDeriv_nonaut_right_swap`.
* `card_multiIndices_degree`, `tensor_unique_quadratic`, `phaseMultiIndexEquiv`,
  `eval_phaseMonomial`.

## Source correspondence

* `\label{lem:HomAut}`, `\label{Lem:HomNonaut}`: `spectralSum`, `shiftedSpectralSum`.
* `\label{app_sec:MathMultiIndex}`: `evalMonomial`, `hasDerivAt_evalMonomial`, `scalarCompCoeff`,
  `scalarCompCoeff_recursion`, `scalarCompCoeff_recursion_minSupportIndex`, `vecCompCoeff`,
  `vecCompCoeff_eq_sum_finsuppAntidiag`, `vecCompCoeff_eq_finsum_tuples`,
  `coeff_subst_eq_finsum_vecCompCoeff`.
* `\label{app_sec:SSMComp_2ndorder}`: `formalDirDeriv`, `coeff_formalDirDeriv`,
  `coeff_formalDirDeriv_autonomous_decomp`, `coeff_formalDirDeriv_nonaut_left`,
  `coeff_formalDirDeriv_nonaut_right`, `coeff_formalDirDeriv_nonaut_right_swap`.
* `\label{App:TensorRedundancy}`, `\label{eq:tensor_unique}`: `finite_multiIndices_degree`,
  `card_multiIndices_degree`, `card_multiIndices_degree_two`, `card_tensorIndices_two`,
  `lt_two_pow_of_two_le`, `card_multiIndices_lt_card_tensorIndices_two`, `tensor_unique_quadratic`,
  `tensor_redundancy_index_and_exponent_counterexample`.
* `\label{App:ForceExpansion}`, `\label{eq:expF}`: `phaseMultiIndexEquiv`, `eval_phaseMonomial`.

## Formalization Notes

* In `\label{App:TensorRedundancy}` (lines 1203–1217 of `arXiv:2307.10240v1`), comparing with
  `\label{eq:tensor_unique}` (lines 1162 and 1177–1182) shows that $\bm{W}_{(0,2)}$ is the fourth
  column $[W_{14}, W_{24}]^\top$ rather than $[W_{13}, W_{23}]^\top$, and that at expansion order
  $\Gamma$ on $\mathbb{C}^2$ the Kronecker tensor $\bm{p}^{\otimes \Gamma}$ has $2^\Gamma$ columns
  ($N 2^\Gamma$ entries, matching $2 \cdot 2^2 = 8$ at $\Gamma = 2$) rather than $2^{\Gamma+1}$
  ($N 2^{\Gamma+1}$), with strict inequality $\Gamma + 1 < 2^\Gamma$ holding for $\Gamma \ge 2$;
  see `tensor_redundancy_index_and_exponent_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2307_10240

open Matrix MvPowerSeries

/-! ### Multi-index spectral sums and monomial time derivative -/

/-- Autonomous spectral inner product $\sum_j m_j \lambda_j$ for eigenvalues `lam` and `m`. -/
def spectralSum {M : ℕ} (lam : Fin M → ℂ) (m : Fin M →₀ ℕ) : ℂ := ∑ j : Fin M, (m j : ℂ) * lam j

theorem spectralSum_def {M : ℕ} (lam : Fin M → ℂ) (m : Fin M →₀ ℕ) :
    spectralSum lam m = ∑ j : Fin M, (m j : ℂ) * lam j := rfl
@[simp] theorem spectralSum_zero {M : ℕ} (lam : Fin M → ℂ) : spectralSum lam 0 = 0 := by
  simp [spectralSum]
@[simp] theorem spectralSum_add {M : ℕ} (lam : Fin M → ℂ) (m₁ m₂ : Fin M →₀ ℕ) :
    spectralSum lam (m₁ + m₂) = spectralSum lam m₁ + spectralSum lam m₂ := by
  simp [spectralSum, add_mul, Finset.sum_add_distrib]
@[simp] theorem spectralSum_single_one {M : ℕ} (lam : Fin M → ℂ) (j : Fin M) :
    spectralSum lam (Finsupp.single j 1) = lam j := by
  rw [spectralSum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Ne.symm hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Non-autonomous shifted spectral sum $\sum_j m_j \lambda_j + i \sum_r \Omega_r \kappa_r$. -/
def shiftedSpectralSum {M K : ℕ} (lam : Fin M → ℂ) (Omega : Fin K → ℝ)
    (m : Fin M →₀ ℕ) (kappa : Fin K → ℤ) : ℂ :=
  spectralSum lam m + Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ)

theorem shiftedSpectralSum_def {M K : ℕ} (lam : Fin M → ℂ) (Omega : Fin K → ℝ)
    (m : Fin M →₀ ℕ) (kappa : Fin K → ℤ) : shiftedSpectralSum lam Omega m kappa =
      spectralSum lam m + Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ) := rfl
@[simp] theorem shiftedSpectralSum_zero_right {M K : ℕ} (lam : Fin M → ℂ) (Omega : Fin K → ℝ)
    (m : Fin M →₀ ℕ) : shiftedSpectralSum lam Omega m 0 = spectralSum lam m := by
  simp [shiftedSpectralSum]
/-- At the zero spatial multi-index, `shiftedSpectralSum` reduces to $i \Omega \cdot \kappa$. -/
theorem shiftedSpectralSum_zero_left {M K : ℕ} (lam : Fin M → ℂ) (Omega : Fin K → ℝ)
    (kappa : Fin K → ℤ) : shiftedSpectralSum lam Omega 0 kappa =
      Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ) := by simp [shiftedSpectralSum]
/-- Additivity of `shiftedSpectralSum` in the spatial multi-index argument. -/
theorem shiftedSpectralSum_add_left {M K : ℕ} (lam : Fin M → ℂ) (Omega : Fin K → ℝ)
    (m₁ m₂ : Fin M →₀ ℕ) (kappa : Fin K → ℤ) : shiftedSpectralSum lam Omega (m₁ + m₂) kappa =
      spectralSum lam m₁ + shiftedSpectralSum lam Omega m₂ kappa := by
  simp [shiftedSpectralSum, add_assoc]
@[simp] theorem shiftedSpectralSum_single_one_left {M K : ℕ} (lam : Fin M → ℂ) (Omega : Fin K → ℝ)
    (j : Fin M) (kappa : Fin K → ℤ) : shiftedSpectralSum lam Omega (Finsupp.single j 1) kappa =
      lam j + Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ) := by simp [shiftedSpectralSum]

/-- Multivariate monomial $\prod_{j} p_j^{m_j}$ evaluated at vector `p` with multi-index `m`. -/
def evalMonomial {M : ℕ} {R : Type*} [CommSemiring R] (p : Fin M → R) (m : Fin M →₀ ℕ) : R :=
  ∏ j : Fin M, (p j) ^ (m j)

theorem evalMonomial_def {M : ℕ} {R : Type*} [CommSemiring R] (p : Fin M → R) (m : Fin M →₀ ℕ) :
    evalMonomial p m = ∏ j : Fin M, (p j) ^ (m j) := rfl
@[simp] theorem evalMonomial_zero {M : ℕ} {R : Type*} [CommSemiring R] (p : Fin M → R) :
    evalMonomial p 0 = 1 := by simp [evalMonomial]
@[simp] theorem evalMonomial_add {M : ℕ} {R : Type*} [CommSemiring R]
    (p : Fin M → R) (m₁ m₂ : Fin M →₀ ℕ) :
    evalMonomial p (m₁ + m₂) = evalMonomial p m₁ * evalMonomial p m₂ := by
  simp [evalMonomial, pow_add, Finset.prod_mul_distrib]
@[simp] theorem evalMonomial_single_one {M : ℕ} {R : Type*} [CommSemiring R]
    (p : Fin M → R) (j : Fin M) : evalMonomial p (Finsupp.single j 1) = p j := by
  rw [evalMonomial, Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Ne.symm hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Chain rule for the time derivative of a multivariate monomial along `p : ℝ → Fin M → ℂ`. -/
theorem hasDerivAt_evalMonomial {M : ℕ} {p : ℝ → Fin M → ℂ} {dp : Fin M → ℂ} {t : ℝ}
    (m : Fin M →₀ ℕ) (hp : ∀ j, HasDerivAt (fun τ ↦ p τ j) (dp j) t) :
    HasDerivAt (fun τ ↦ evalMonomial (p τ) m)
      (∑ j : Fin M, (m j : ℂ) * evalMonomial (p t) (m - Finsupp.single j 1) * dp j) t := by
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin M)))
    (f := fun j τ ↦ (p τ j) ^ (m j))
    (f' := fun j ↦ (m j : ℂ) * (p t j) ^ (m j - 1) * dp j) (x := t)
    (fun j _ ↦ by simpa [mul_assoc] using (hp j).fun_pow (m j))
  refine hprod.congr_deriv (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [smul_eq_mul]
  by_cases hmj : m j = 0
  · simp [hmj]
  · have herase : evalMonomial (p t) (m - Finsupp.single j 1) =
        (p t j) ^ (m j - 1) * ∏ i ∈ Finset.univ.erase j, (p t i) ^ (m i) := by
      rw [evalMonomial, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      refine congr_arg₂ _ (by simp) (Finset.prod_congr rfl fun i hi ↦ ?_)
      simp [Ne.symm (Finset.ne_of_mem_erase hi)]
    rw [herase]; ring

/-! ### Scalar and vector composition coefficients and Haro–Ponsioen recursion -/

/-- Scalar power composition coefficient $H_{s,h} = [f^s]_h$ for formal power series `f`. -/
noncomputable def scalarCompCoeff {σ R : Type*} [CommSemiring R]
    (f : MvPowerSeries σ R) (s : ℕ) (h : σ →₀ ℕ) : R := coeff h (f ^ s)
theorem scalarCompCoeff_def {σ R : Type*} [CommSemiring R]
    (f : MvPowerSeries σ R) (s : ℕ) (h : σ →₀ ℕ) : scalarCompCoeff f s h = coeff h (f ^ s) := rfl

/-- Vector composition coefficient $H_{n,h} = [\prod_i W_i^{n_i}]_h$ for power series `W`. -/
noncomputable def vecCompCoeff {ι σ R : Type*} [CommSemiring R]
    (W : ι → MvPowerSeries σ R) (n : ι →₀ ℕ) (h : σ →₀ ℕ) : R :=
  coeff h (n.prod fun i e ↦ (W i) ^ e)
theorem vecCompCoeff_def {ι σ R : Type*} [CommSemiring R]
    (W : ι → MvPowerSeries σ R) (n : ι →₀ ℕ) (h : σ →₀ ℕ) :
    vecCompCoeff W n h = coeff h (n.prod fun i e ↦ (W i) ^ e) := rfl

@[simp] theorem scalarCompCoeff_zero_zero {σ R : Type*} [CommSemiring R] (f : MvPowerSeries σ R) :
    scalarCompCoeff f 0 0 = 1 := by simp [scalarCompCoeff, coeff_zero_one]
/-- At exponent `0`, every nonzero multi-index composition coefficient vanishes. -/
theorem scalarCompCoeff_zero_of_ne {σ R : Type*} [CommSemiring R]
    (f : MvPowerSeries σ R) {h : σ →₀ ℕ} (hh : h ≠ 0) : scalarCompCoeff f 0 h = 0 := by
  classical simp [scalarCompCoeff, coeff_one, hh]
@[simp] theorem scalarCompCoeff_one {σ R : Type*} [CommSemiring R]
    (f : MvPowerSeries σ R) (h : σ →₀ ℕ) : scalarCompCoeff f 1 h = coeff h f := by
  simp [scalarCompCoeff]
/-- For a formal power series with zero constant term, $H_{1,0} = 0$. -/
theorem scalarCompCoeff_one_zero_of_constantCoeff_zero {σ R : Type*} [CommSemiring R]
    {f : MvPowerSeries σ R} (hf : constantCoeff f = 0) : scalarCompCoeff f 1 0 = 0 := by
  simpa [scalarCompCoeff] using hf
/-- If `f` has zero constant term, then `[f^s]_h = 0` whenever `|h| < s`. -/
theorem scalarCompCoeff_eq_zero_of_degree_lt {σ R : Type*} [CommSemiring R]
    {f : MvPowerSeries σ R} (hf : constantCoeff f = 0) {s : ℕ} {h : σ →₀ ℕ}
    (hdeg : h.degree < s) : scalarCompCoeff f s h = 0 :=
  coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) (by simpa using hf) (by omega)
@[simp] theorem vecCompCoeff_zero_zero {ι σ R : Type*} [CommSemiring R]
    (W : ι → MvPowerSeries σ R) : vecCompCoeff W 0 0 = 1 := by simp [vecCompCoeff, coeff_zero_one]
/-- For the zero outer multi-index, every nonzero inner multi-index coefficient vanishes. -/
theorem vecCompCoeff_zero_of_ne {ι σ R : Type*} [CommSemiring R]
    (W : ι → MvPowerSeries σ R) {h : σ →₀ ℕ} (hh : h ≠ 0) : vecCompCoeff W 0 h = 0 := by
  classical simp [vecCompCoeff, coeff_one, hh]

/-- If every coordinate series `W i` has zero constant term, then $H_{n,h} = 0$ for `|h| < |n|`. -/
theorem vecCompCoeff_eq_zero_of_degree_lt {ι σ R : Type*} [CommSemiring R]
    {W : ι → MvPowerSeries σ R} (hW : ∀ i, constantCoeff (W i) = 0)
    {n : ι →₀ ℕ} {h : σ →₀ ℕ} (hdeg : h.degree < n.degree) : vecCompCoeff W n h = 0 := by
  classical
  rw [vecCompCoeff, Finsupp.prod, coeff_prod]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  rw [Finset.mem_finsuppAntidiag] at hl
  have hex : ∃ i ∈ n.support, (l i).degree < n i := by
    by_contra! hge
    have hsum : n.degree ≤ h.degree := by
      calc n.degree = ∑ i ∈ n.support, n i := rfl
        _ ≤ ∑ i ∈ n.support, (l i).degree := Finset.sum_le_sum hge
        _ = h.degree := by rw [← map_sum Finsupp.degree l n.support, hl.1]
    exact not_lt_of_ge hsum hdeg
  rcases hex with ⟨i, hi, hilt⟩
  exact Finset.prod_eq_zero hi (scalarCompCoeff_eq_zero_of_degree_lt (hW i) hilt)

private lemma scalarCompCoeff_congr_le {σ R : Type*} [CommSemiring R]
    {f₁ f₂ : MvPowerSeries σ R} {s : ℕ} {h : σ →₀ ℕ}
    (hfg : ∀ u : σ →₀ ℕ, u.degree ≤ h.degree → coeff u f₁ = coeff u f₂) :
    scalarCompCoeff f₁ s h = scalarCompCoeff f₂ s h := by
  classical
  rw [scalarCompCoeff, scalarCompCoeff, coeff_pow, coeff_pow]
  refine Finset.sum_congr rfl fun l hl ↦ Finset.prod_congr rfl fun r hr ↦ hfg (l r) ?_
  exact Finsupp.degree_mono
    ((Finset.mem_finsuppAntidiag.mp hl).1 ▸ Finset.single_le_sum (f := l) (fun _ _ ↦ zero_le) hr)

private lemma scalarCompCoeff_congr_lt {σ R : Type*} [CommSemiring R]
    {f₁ f₂ : MvPowerSeries σ R} (hf₁ : constantCoeff f₁ = 0) (hf₂ : constantCoeff f₂ = 0)
    {s : ℕ} (hs : 2 ≤ s) {h : σ →₀ ℕ}
    (hfg : ∀ u : σ →₀ ℕ, u.degree < h.degree → coeff u f₁ = coeff u f₂) :
    scalarCompCoeff f₁ s h = scalarCompCoeff f₂ s h := by
  classical
  rw [scalarCompCoeff, scalarCompCoeff, coeff_pow, coeff_pow]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_finsuppAntidiag] at hl
  by_cases hzero : ∃ r ∈ Finset.range s, l r = 0
  · rcases hzero with ⟨r, hr, hlr⟩
    rw [Finset.prod_eq_zero hr (by simpa [hlr] using hf₁),
      Finset.prod_eq_zero hr (by simpa [hlr] using hf₂)]
  · push Not at hzero
    refine Finset.prod_congr rfl fun r hr ↦ hfg (l r) ?_
    obtain ⟨r', hr', hne⟩ : ∃ r' ∈ Finset.range s, r' ≠ r :=
      if hr0 : r = 0 then ⟨1, Finset.mem_range.mpr (by omega), by omega⟩
      else ⟨0, Finset.mem_range.mpr (by omega), Ne.symm hr0⟩
    have hpos : 1 ≤ (l r').degree :=
      Nat.one_le_iff_ne_zero.mpr (mt (Finsupp.degree_eq_zero_iff _).mp (hzero r' hr'))
    have hsum : ∑ x ∈ Finset.range s, (l x).degree = h.degree := by
      rw [← map_sum Finsupp.degree l _, hl.1]
    have hdeg : (l r).degree + (l r').degree ≤ h.degree := by
      rw [← hsum, ← Finset.add_sum_erase _ _ hr]
      exact Nat.add_le_add_left (Finset.single_le_sum (f := fun k ↦ (l k).degree)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, hr'⟩)) _
    omega

/-- Vector composition coefficients at `h` depend only on coefficients of degree `≤ h.degree`. -/
theorem vecCompCoeff_congr_le {ι σ R : Type*} [CommSemiring R]
    {W₁ W₂ : ι → MvPowerSeries σ R} {n : ι →₀ ℕ} {h : σ →₀ ℕ}
    (hW : ∀ i (u : σ →₀ ℕ), u.degree ≤ h.degree → coeff u (W₁ i) = coeff u (W₂ i)) :
    vecCompCoeff W₁ n h = vecCompCoeff W₂ n h := by
  classical
  rw [vecCompCoeff, vecCompCoeff, Finsupp.prod, Finsupp.prod, coeff_prod, coeff_prod]
  refine Finset.sum_congr rfl fun l hl ↦ Finset.prod_congr rfl fun i hi ↦ ?_
  refine scalarCompCoeff_congr_le fun u hu ↦ hW i u (hu.trans ?_)
  exact Finsupp.degree_mono
    ((Finset.mem_finsuppAntidiag.mp hl).1 ▸ Finset.single_le_sum (f := l) (fun _ _ ↦ zero_le) hi)

/-- When `2 ≤ n.degree` and constant terms vanish, `vecCompCoeff W n m` depends on `< m.degree`. -/
theorem vecCompCoeff_congr_lt {ι σ R : Type*} [CommSemiring R] {W₁ W₂ : ι → MvPowerSeries σ R}
    (hW₁ : ∀ i, constantCoeff (W₁ i) = 0) (hW₂ : ∀ i, constantCoeff (W₂ i) = 0)
    {n : ι →₀ ℕ} (hn : 2 ≤ n.degree) {m : σ →₀ ℕ}
    (hW : ∀ i (u : σ →₀ ℕ), u.degree < m.degree → coeff u (W₁ i) = coeff u (W₂ i)) :
    vecCompCoeff W₁ n m = vecCompCoeff W₂ n m := by
  classical
  rw [vecCompCoeff, vecCompCoeff, Finsupp.prod, Finsupp.prod, coeff_prod, coeff_prod]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_finsuppAntidiag] at hl
  by_cases hlt : ∃ i ∈ n.support, (l i).degree < n i
  · rcases hlt with ⟨i, hi, hili⟩
    rw [Finset.prod_eq_zero hi (scalarCompCoeff_eq_zero_of_degree_lt (hW₁ i) hili),
      Finset.prod_eq_zero hi (scalarCompCoeff_eq_zero_of_degree_lt (hW₂ i) hili)]
  · push Not at hlt
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hsum : ∑ j ∈ n.support, (l j).degree = m.degree := by
      rw [← map_sum Finsupp.degree l n.support, hl.1]
    by_cases hstrict : (l i).degree < m.degree
    · exact scalarCompCoeff_congr_le fun u hu ↦ hW i u (hu.trans_lt hstrict)
    · have hni_ge : 2 ≤ n i := by
        by_cases hex : ∃ j ∈ n.support, j ≠ i
        · rcases hex with ⟨j, hj, hji⟩
          have hlj : 1 ≤ (l j).degree :=
            (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)).trans (hlt j hj)
          have hpair : (l i).degree + (l j).degree ≤ m.degree := by
            rw [← hsum, ← Finset.add_sum_erase _ _ hi]
            exact Nat.add_le_add_left (Finset.single_le_sum (f := fun k ↦ (l k).degree)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji, hj⟩)) _
          omega
        · push Not at hex
          have hsupp : n.support = {i} := Finset.ext fun j ↦
            ⟨fun hj ↦ Finset.mem_singleton.mpr (hex j hj), fun hj ↦ Finset.mem_singleton.mp hj ▸ hi⟩
          have hndeg : n.degree = n i := by rw [Finsupp.degree_apply, hsupp, Finset.sum_singleton]
          omega
      have hli_eq : (l i).degree = m.degree := by
        have := hsum ▸ Finset.single_le_sum (f := fun k ↦ (l k).degree)
          (fun _ _ ↦ Nat.zero_le _) hi
        omega
      exact scalarCompCoeff_congr_lt (hW₁ i) (hW₂ i) hni_ge (fun u hu ↦ hW i u (hli_eq ▸ hu))

private lemma coeff_pderiv_mul {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (A B : MvPowerSeries σ R) (j : σ) (m : σ →₀ ℕ) :
    coeff m (pderiv j A * B) = ∑ uk ∈ Finset.antidiagonal (m + Finsupp.single j 1),
      coeff uk.1 A * (uk.1 j : R) * coeff uk.2 B := by
  rw [coeff_mul]
  have hbij : (∑ vk ∈ Finset.antidiagonal m, coeff vk.1 (pderiv j A) * coeff vk.2 B) =
      ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter (fun uk ↦ uk.1 j ≠ 0),
        coeff uk.1 A * (uk.1 j : R) * coeff uk.2 B := by
    refine Finset.sum_nbij' (fun vk ↦ (vk.1 + Finsupp.single j 1, vk.2))
      (fun uk ↦ (uk.1 - Finsupp.single j 1, uk.2)) ?_ ?_ ?_ ?_ ?_
    · intro vk hvk; rw [Finset.mem_antidiagonal] at hvk
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_antidiagonal.mpr (by rw [add_right_comm, hvk]), by simp⟩
    · intro uk huk; rw [Finset.mem_filter, Finset.mem_antidiagonal] at huk
      rw [Finset.mem_antidiagonal]; ext i
      have hi := congr_arg (fun u : σ →₀ ℕ ↦ u i) huk.1
      simp only [Finsupp.coe_add, Pi.add_apply] at hi
      by_cases hij : i = j
      · subst hij; have := Nat.one_le_iff_ne_zero.mpr huk.2
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_same] at hi ⊢; omega
      · simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_of_ne hij] at hi ⊢; omega
    · intro vk _; ext i <;> simp
    · intro uk huk; rw [Finset.mem_filter] at huk; ext i
      · by_cases hij : i = j
        · subst hij; have := Nat.one_le_iff_ne_zero.mpr huk.2
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hij]
      · rfl
    · intro vk _; rw [coeff_pderiv]; simp [Finsupp.single_eq_same]
  rw [hbij]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun uk huk hnot ↦ ?_
  rw [Finset.mem_filter, not_and, not_not] at hnot; simp [hnot huk]

/-- Haro–Ponsioen recursive formula for scalar power coefficients (`1 ≤ s`, `h j ≠ 0`). -/
theorem scalarCompCoeff_recursion {σ R : Type*} [DecidableEq σ] [Field R] [CharZero R]
    (f : MvPowerSeries σ R) {s : ℕ} (hs : 1 ≤ s) {h : σ →₀ ℕ} {j : σ} (hj : h j ≠ 0) :
    scalarCompCoeff f s h = ((s : R) / (h j : R)) * ∑ m ∈ Finset.Iic h,
      (m j : R) * coeff m f * scalarCompCoeff f (s - 1) (h - m) := by
  cases s with
  | zero => omega
  | succ k =>
    have hle : Finsupp.single j 1 ≤ h := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simpa [Nat.one_le_iff_ne_zero] using hj
      · simp [Finsupp.single_eq_of_ne hij]
    set h' : σ →₀ ℕ := h - Finsupp.single j 1
    have hh' : h' + Finsupp.single j 1 = h := tsub_add_cancel_of_le hle
    have hh'j : (h' j : R) + 1 = (h j : R) := by
      exact_mod_cast (by simpa using congr_arg (fun u : σ →₀ ℕ ↦ u j) hh' : h' j + 1 = h j)
    have hp := congr_arg (coeff h') (pderiv_pow (i := j) f (k + 1))
    rw [coeff_pderiv, hh', hh'j, Nat.add_sub_cancel, mul_assoc, ← map_natCast C (k + 1),
      coeff_C_mul, mul_comm (f ^ k), coeff_pderiv_mul, hh'] at hp
    have hbij : (∑ uk ∈ Finset.antidiagonal h, coeff uk.1 f * (uk.1 j : R) * coeff uk.2 (f ^ k)) =
        ∑ m ∈ Finset.Iic h, (m j : R) * coeff m f * scalarCompCoeff f k (h - m) := by
      refine Finset.sum_nbij' Prod.fst (fun m ↦ (m, h - m)) ?_ ?_ ?_ ?_ ?_
      · intro uk huk; exact Finset.mem_Iic.mpr (Finset.mem_antidiagonal.mp huk ▸ le_self_add)
      · intro m hm; exact Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le (Finset.mem_Iic.mp hm))
      · intro uk huk
        exact Prod.ext rfl (by rw [← Finset.mem_antidiagonal.mp huk, add_tsub_cancel_left])
      · intro _ _; rfl
      · intro uk huk
        have hsub : h - uk.1 = uk.2 := by
          rw [← Finset.mem_antidiagonal.mp huk, add_tsub_cancel_left]
        rw [hsub, scalarCompCoeff]; ring
    rw [hbij] at hp
    rw [Nat.add_sub_cancel, scalarCompCoeff, div_mul_eq_mul_div,
      eq_div_iff (Nat.cast_ne_zero.mpr hj)]
    exact hp

/-- Smallest coordinate index `j : Fin M` with `h j ≠ 0`, defined via `Fin.find`. -/
def minSupportIndex {M : ℕ} (h : Fin M →₀ ℕ) (hh : h ≠ 0) : Fin M :=
  Fin.find (fun j : Fin M ↦ h j ≠ 0) (by simpa [DFunLike.ext_iff, not_forall] using hh)
theorem minSupportIndex_def {M : ℕ} (h : Fin M →₀ ℕ) (hh : h ≠ 0) : minSupportIndex h hh =
    Fin.find (fun j : Fin M ↦ h j ≠ 0) (by simpa [DFunLike.ext_iff, not_forall] using hh) := rfl
/-- The entry of `h` at `minSupportIndex h hh` is nonzero. -/
theorem apply_minSupportIndex_ne_zero {M : ℕ} (h : Fin M →₀ ℕ) (hh : h ≠ 0) :
    h (minSupportIndex h hh) ≠ 0 := Fin.find_spec (p := fun j : Fin M ↦ h j ≠ 0) _
/-- Every entry strictly preceding `minSupportIndex h hh` vanishes. -/
theorem apply_eq_zero_of_lt_minSupportIndex {M : ℕ} (h : Fin M →₀ ℕ) (hh : h ≠ 0)
    {i : Fin M} (hi : i < minSupportIndex h hh) : h i = 0 :=
  not_not.mp (Fin.find_min (p := fun j : Fin M ↦ h j ≠ 0) _ hi)

/-- Haro–Ponsioen recursive formula on `Fin M` evaluated at `minSupportIndex h hh`. -/
theorem scalarCompCoeff_recursion_minSupportIndex {M : ℕ} {R : Type*} [Field R] [CharZero R]
    (f : MvPowerSeries (Fin M) R) {s : ℕ} (hs : 1 ≤ s) {h : Fin M →₀ ℕ} (hh : h ≠ 0) :
    let j := minSupportIndex h hh
    scalarCompCoeff f s h = ((s : R) / (h j : R)) * ∑ m ∈ Finset.Iic h,
      (m j : R) * coeff m f * scalarCompCoeff f (s - 1) (h - m) :=
  scalarCompCoeff_recursion f hs (apply_minSupportIndex_ne_zero h hh)

/-- Finite-index product representation of `n.prod (fun i e ↦ (W i) ^ e)` on `Fin N`. -/
theorem finsuppProd_pow_eq_finset_prod {N : ℕ} {σ R : Type*} [CommSemiring R]
    (W : Fin N → MvPowerSeries σ R) (n : Fin N →₀ ℕ) :
    (∏ i : Fin N, (W i) ^ (n i)) = n.prod fun i e ↦ (W i) ^ e :=
  (Finsupp.prod_fintype n (fun i e ↦ (W i) ^ e) (fun i ↦ pow_zero (W i))).symm
/-- Equivalence between `vecCompCoeff W n h` and the `h`-th coefficient of $\prod_i W_i^{n_i}$. -/
theorem coeff_prod_pow_eq_vecCompCoeff {N : ℕ} {σ R : Type*} [CommSemiring R]
    (W : Fin N → MvPowerSeries σ R) (n : Fin N →₀ ℕ) (h : σ →₀ ℕ) :
    coeff h (∏ i : Fin N, (W i) ^ (n i)) = vecCompCoeff W n h := by
  rw [finsuppProd_pow_eq_finset_prod, vecCompCoeff]
/-- Cauchy product expansion of `vecCompCoeff W n h` over `finsuppAntidiag` summing to `h`. -/
theorem vecCompCoeff_eq_sum_finsuppAntidiag {N : ℕ} {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (W : Fin N → MvPowerSeries σ R) (n : Fin N →₀ ℕ) (h : σ →₀ ℕ) :
    vecCompCoeff W n h = ∑ u ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin N)) h,
      ∏ i : Fin N, scalarCompCoeff (W i) (n i) (u i) := by
  rw [← coeff_prod_pow_eq_vecCompCoeff, coeff_prod]; rfl

/-- Cauchy product expansion of `vecCompCoeff W n h` over tuples `u : Fin N → (σ →₀ ℕ)`. -/
theorem vecCompCoeff_eq_finsum_tuples {N : ℕ} {σ R : Type*} [CommSemiring R]
    (W : Fin N → MvPowerSeries σ R) (n : Fin N →₀ ℕ) (h : σ →₀ ℕ) :
    vecCompCoeff W n h = ∑ᶠ u : {u : Fin N → (σ →₀ ℕ) // ∑ i : Fin N, u i = h},
      ∏ i : Fin N, scalarCompCoeff (W i) (n i) (u.1 i) := by
  classical
  let S : Finset (Fin N →₀ (σ →₀ ℕ)) := Finset.finsuppAntidiag Finset.univ h
  let e : S ≃ {u : Fin N → (σ →₀ ℕ) // ∑ i : Fin N, u i = h} :=
    { toFun := fun u ↦ ⟨u.1, (Finset.mem_finsuppAntidiag.mp u.2).1⟩
      invFun := fun u ↦ ⟨Finsupp.equivFunOnFinite.symm u.1,
        Finset.mem_finsuppAntidiag.mpr ⟨u.2, Finset.subset_univ _⟩⟩
      left_inv := fun u ↦ Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply u.1)
      right_inv := fun u ↦ Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply u.1) }
  have : Fintype {u : Fin N → (σ →₀ ℕ) // ∑ i : Fin N, u i = h} := Fintype.ofEquiv S e
  rw [vecCompCoeff_eq_sum_finsuppAntidiag, finsum_eq_sum_of_fintype, ← Finset.sum_attach S]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Bridge between `MvPowerSeries.subst` and `vecCompCoeff` for constant-free series `W`. -/
theorem coeff_subst_eq_finsum_vecCompCoeff {ι σ R : Type*} [CommRing R] [Finite ι]
    {W : ι → MvPowerSeries σ R} (hW : ∀ i, constantCoeff (W i) = 0)
    (F : MvPowerSeries ι R) (m : σ →₀ ℕ) :
    coeff m (MvPowerSeries.subst W F) = ∑ᶠ n : ι →₀ ℕ, coeff n F * vecCompCoeff W n m := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hW) F m]; rfl

/-! ### Formal directional derivative on multivariate power series -/

/-- Formal directional derivative $\sum_{j=1}^M R^j \partial_{p_j} W^l$ on `MvPowerSeries`. -/
noncomputable def formalDirDeriv {ι : Type*} {M : ℕ} {R : Type*} [CommSemiring R]
    (W : ι → MvPowerSeries (Fin M) R) (R_field : Fin M → MvPowerSeries (Fin M) R) (l : ι) :
    MvPowerSeries (Fin M) R := ∑ j : Fin M, R_field j * pderiv j (W l)
theorem formalDirDeriv_def {ι : Type*} {M : ℕ} {R : Type*} [CommSemiring R]
    (W : ι → MvPowerSeries (Fin M) R) (R_field : Fin M → MvPowerSeries (Fin M) R) (l : ι) :
    formalDirDeriv W R_field l = ∑ j : Fin M, R_field j * pderiv j (W l) := rfl

/-- Multi-index coefficient expansion of `formalDirDeriv`. -/
theorem coeff_formalDirDeriv {ι : Type*} {M : ℕ} {R : Type*} [CommSemiring R]
    (W : ι → MvPowerSeries (Fin M) R) (R_field : Fin M → MvPowerSeries (Fin M) R)
    (l : ι) (m : Fin M →₀ ℕ) : coeff m (formalDirDeriv W R_field l) =
      ∑ j : Fin M, ∑ uk ∈ Finset.antidiagonal (m + Finsupp.single j 1),
        coeff uk.1 (W l) * (uk.1 j : R) * coeff uk.2 (R_field j) := by
  rw [formalDirDeriv, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (R_field j), coeff_pderiv_mul]

private lemma eq_single_one_of_degree_eq_one {M : ℕ} {u : Fin M →₀ ℕ} (hu : u.degree = 1) :
    ∃ i : Fin M, u = Finsupp.single i 1 := by
  have hmem : u ∈ {d : Fin M →₀ ℕ | d.degree = 1} := hu
  rw [← Finsupp.range_single_one] at hmem; rcases hmem with ⟨i, rfl⟩; exact ⟨i, rfl⟩

private lemma dirDeriv_term_zero_of_fst_deg_one {M : ℕ} {W_l R_j : MvPowerSeries (Fin M) ℂ}
    {m : Fin M →₀ ℕ} {j : Fin M} {uk : (Fin M →₀ ℕ) × (Fin M →₀ ℕ)}
    (hsum : uk.1 + uk.2 = m + Finsupp.single j 1) (hu1 : uk.1.degree = 1)
    (hne : uk ≠ (Finsupp.single j 1, m)) : coeff uk.1 W_l * (uk.1 j : ℂ) * coeff uk.2 R_j = 0 := by
  rcases eq_single_one_of_degree_eq_one hu1 with ⟨i, hi⟩
  by_cases hij : i = j
  · subst hij; rw [hi, add_comm (Finsupp.single i 1) uk.2] at hsum
    exact absurd (Prod.ext hi (add_right_cancel hsum)) hne
  · simp [hi, Finsupp.single_eq_of_ne (Ne.symm hij)]

/-- Non-autonomous directional derivative decomposition when `W` has prescribed linear part `v`. -/
theorem coeff_formalDirDeriv_nonaut_left {ι : Type*} {M : ℕ}
    (W : ι → MvPowerSeries (Fin M) ℂ) (S_k : Fin M → MvPowerSeries (Fin M) ℂ)
    (v : Fin M → ι → ℂ) (l : ι)
    (hW1 : ∀ j, coeff (Finsupp.single j 1) (W l) = v j l) (m : Fin M →₀ ℕ) :
    coeff m (formalDirDeriv W S_k l) = ∑ j : Fin M, v j l * coeff m (S_k j) +
      ∑ j : Fin M, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
          (fun uk ↦ uk.2.degree < m.degree),
        coeff uk.1 (W l) * (uk.1 j : ℂ) * coeff uk.2 (S_k j) := by
  rw [coeff_formalDirDeriv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set A := Finset.antidiagonal (m + Finsupp.single j 1)
  have hmem : (Finsupp.single j 1, m) ∈ A.filter (fun uk ↦ ¬ uk.2.degree < m.degree) := by
    simp [A, Finset.mem_antidiagonal, add_comm]
  rw [← Finset.sum_filter_add_sum_filter_not A (fun uk ↦ uk.2.degree < m.degree), add_comm]
  congr 1; rw [Finset.sum_eq_single (Finsupp.single j 1, m)]
  · simp [hW1 j]
  · intro uk huk hne
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at huk
    have hdeg : uk.1.degree + uk.2.degree = m.degree + 1 := by
      simpa [map_add] using congr_arg Finsupp.degree huk.1
    by_cases hk_eq : uk.2.degree = m.degree
    · exact dirDeriv_term_zero_of_fst_deg_one huk.1 (by omega) hne
    · simp [(Finsupp.degree_eq_zero_iff uk.1).mp (by omega)]
  · intro hnotmem; exact absurd hmem hnotmem

/-- Non-autonomous directional derivative decomposition when `R_field` has diagonal linear part. -/
theorem coeff_formalDirDeriv_nonaut_right {ι : Type*} {M : ℕ}
    (X_k : ι → MvPowerSeries (Fin M) ℂ) (R_field : Fin M → MvPowerSeries (Fin M) ℂ)
    (lam : Fin M → ℂ) (l : ι) (hR0 : ∀ j, constantCoeff (R_field j) = 0)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R_field j) = if j = i then lam j else 0)
    (m : Fin M →₀ ℕ) :
    coeff m (formalDirDeriv X_k R_field l) = spectralSum lam m * coeff m (X_k l) +
      ∑ j : Fin M, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
          (fun uk ↦ uk.1.degree < m.degree),
        coeff uk.1 (X_k l) * (uk.1 j : ℂ) * coeff uk.2 (R_field j) := by
  rw [coeff_formalDirDeriv, spectralSum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set A := Finset.antidiagonal (m + Finsupp.single j 1)
  have hmem : (m, Finsupp.single j 1) ∈ A.filter (fun uk ↦ ¬ uk.1.degree < m.degree) := by
    simp [A, Finset.mem_antidiagonal]
  rw [← Finset.sum_filter_add_sum_filter_not A (fun uk ↦ uk.1.degree < m.degree), add_comm]
  congr 1; rw [Finset.sum_eq_single (m, Finsupp.single j 1)]
  · simp [hR1 j j]; ring
  · intro uk huk hne
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at huk
    have hdeg : uk.1.degree + uk.2.degree = m.degree + 1 := by
      simpa [map_add] using congr_arg Finsupp.degree huk.1
    by_cases hu_eq : uk.1.degree = m.degree
    · rcases eq_single_one_of_degree_eq_one (by omega : uk.2.degree = 1) with ⟨i, hi⟩
      by_cases hij : j = i
      · subst hij; have h1 := huk.1; rw [hi] at h1
        exact absurd (Prod.ext (add_right_cancel h1) hi) hne
      · simp [hi, hR1 j i, hij]
    · have hk_eq : uk.2 = 0 := (Finsupp.degree_eq_zero_iff uk.2).mp (by omega)
      simpa [hk_eq] using Or.inr (hR0 j)
  · intro hnotmem; exact absurd hmem hnotmem

/-- Index-swapped non-autonomous directional derivative decomposition (`uk.2.degree < m.degree`). -/
theorem coeff_formalDirDeriv_nonaut_right_swap {ι : Type*} {M : ℕ}
    (X_k : ι → MvPowerSeries (Fin M) ℂ) (R_field : Fin M → MvPowerSeries (Fin M) ℂ)
    (lam : Fin M → ℂ) (l : ι) (hR0 : ∀ j, constantCoeff (R_field j) = 0)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R_field j) = if j = i then lam j else 0)
    (m : Fin M →₀ ℕ) :
    coeff m (formalDirDeriv X_k R_field l) = spectralSum lam m * coeff m (X_k l) +
      ∑ j : Fin M, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
          (fun uk ↦ uk.2.degree < m.degree),
        coeff uk.2 (X_k l) * (uk.2 j : ℂ) * coeff uk.1 (R_field j) := by
  rw [coeff_formalDirDeriv_nonaut_right X_k R_field lam l hR0 hR1 m]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_
    (fun uk _ ↦ Prod.swap_swap uk) (fun uk _ ↦ Prod.swap_swap uk) (fun _ _ ↦ rfl) <;>
  · intro uk huk; rw [Finset.mem_filter, Finset.mem_antidiagonal] at huk ⊢
    exact ⟨add_comm uk.1 uk.2 ▸ huk.1, huk.2⟩

/-- Three-way autonomous directional derivative decomposition for multi-indices of degree `≥ 2`. -/
theorem coeff_formalDirDeriv_autonomous_decomp {ι : Type*} {M : ℕ}
    (W : ι → MvPowerSeries (Fin M) ℂ) (R_field : Fin M → MvPowerSeries (Fin M) ℂ)
    (v : Fin M → ι → ℂ) (lam : Fin M → ℂ) (l : ι) (hR0 : ∀ j, constantCoeff (R_field j) = 0)
    (hW1 : ∀ j, coeff (Finsupp.single j 1) (W l) = v j l)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R_field j) = if j = i then lam j else 0)
    {m : Fin M →₀ ℕ} (hm : 2 ≤ m.degree) :
    coeff m (formalDirDeriv W R_field l) =
      spectralSum lam m * coeff m (W l) + ∑ j : Fin M, v j l * coeff m (R_field j) +
        ∑ j : Fin M, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
            (fun uk ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree),
          coeff uk.1 (W l) * (uk.1 j : ℂ) * coeff uk.2 (R_field j) := by
  rw [coeff_formalDirDeriv_nonaut_right W R_field lam l hR0 hR1 m, add_assoc]
  congr 1; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  set B := (Finset.antidiagonal (m + Finsupp.single j 1)).filter (fun uk ↦ uk.1.degree < m.degree)
  rw [← Finset.sum_filter_add_sum_filter_not B (fun uk ↦ 1 < uk.1.degree), add_comm]
  have hB : B.filter (fun uk ↦ 1 < uk.1.degree) =
      (Finset.antidiagonal (m + Finsupp.single j 1)).filter
        (fun uk ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree) := by
    ext uk; simp only [B, Finset.mem_filter]; tauto
  rw [hB]; congr 1
  have hmem : (Finsupp.single j 1, m) ∈ B.filter (fun uk ↦ ¬ 1 < uk.1.degree) := by
    simp only [B, Finset.mem_filter, Finset.mem_antidiagonal, Finsupp.degree_single]
    exact ⟨⟨add_comm _ _, by omega⟩, by omega⟩
  rw [Finset.sum_eq_single (Finsupp.single j 1, m)]
  · simp [hW1 j]
  · intro uk huk hne; simp only [B, Finset.mem_filter, Finset.mem_antidiagonal] at huk
    by_cases hu0 : uk.1.degree = 0
    · simp [(Finsupp.degree_eq_zero_iff uk.1).mp hu0]
    · exact dirDeriv_term_zero_of_fst_deg_one huk.1.1 (by omega) hne
  · intro hnotmem; exact absurd hmem hnotmem

/-! ### Multi-index counting, tensor redundancy, and phase-space splitting -/

/-- The set of multi-indices in `Fin M →₀ ℕ` of total degree `Γ` is finite. -/
theorem finite_multiIndices_degree (M Γ : ℕ) :
    {m : Fin M →₀ ℕ | m.degree = Γ}.Finite := Finsupp.finite_of_degree_eq Γ
/-- Stars-and-bars count of homogeneous multi-indices of degree `Γ` in `Fin M →₀ ℕ` (`1 ≤ M`). -/
theorem card_multiIndices_degree {M : ℕ} (hM : 1 ≤ M) (Γ : ℕ) :
    Set.ncard {m : Fin M →₀ ℕ | m.degree = Γ} = Nat.choose (Γ + M - 1) (M - 1) := by
  have hset : {m : Fin M →₀ ℕ | m.degree = Γ} =
      ((Finset.univ : Finset (Fin M)).finsuppAntidiag Γ : Set (Fin M →₀ ℕ)) := by
    ext m; simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [hset, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_fin]
  rw [show M + Γ - 1 = Γ + (M - 1) by omega, show Γ + M - 1 = Γ + (M - 1) by omega,
    Nat.choose_symm_add]
/-- For `M = 2`, there are `Γ + 1` multi-indices of total degree `Γ`. -/
theorem card_multiIndices_degree_two (Γ : ℕ) :
    Set.ncard {m : Fin 2 →₀ ℕ | m.degree = Γ} = Γ + 1 := by
  simpa using card_multiIndices_degree (by decide : 1 ≤ 2) Γ
/-- Full rank-`Γ` tensor indexing over `Fin 2` has cardinality $2^\Gamma$. -/
theorem card_tensorIndices_two (Γ : ℕ) : Fintype.card (Fin Γ → Fin 2) = 2 ^ Γ := by simp
/-- Exponential redundancy of tensor indices over multi-indices in dimension `2` for `Γ ≥ 2`. -/
theorem lt_two_pow_of_two_le {Γ : ℕ} (hΓ : 2 ≤ Γ) : Γ + 1 < 2 ^ Γ := by
  induction Γ, hΓ using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega
/-- For `Γ ≥ 2`, dimension `2` has strictly fewer multi-indices than full tensor indices. -/
theorem card_multiIndices_lt_card_tensorIndices_two {Γ : ℕ} (hΓ : 2 ≤ Γ) :
    Set.ncard {m : Fin 2 →₀ ℕ | m.degree = Γ} < Fintype.card (Fin Γ → Fin 2) := by
  rw [card_multiIndices_degree_two, card_tensorIndices_two]; exact lt_two_pow_of_two_le hΓ
/-- Quadratic Kronecker-product compression identity collapsing `8` tensor entries onto `6`. -/
theorem tensor_unique_quadratic (W₂ : Matrix (Fin 2) (Fin 4) ℂ) (p : Fin 2 → ℂ) :
    W₂ *ᵥ ![p 0 * p 0, p 0 * p 1, p 1 * p 0, p 1 * p 1] =
      ![W₂ 0 0 * p 0 ^ 2 + (W₂ 0 1 + W₂ 0 2) * (p 0 * p 1) + W₂ 0 3 * p 1 ^ 2,
        W₂ 1 0 * p 0 ^ 2 + (W₂ 1 1 + W₂ 1 2) * (p 0 * p 1) + W₂ 1 3 * p 1 ^ 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Concrete quadratic tensor witness `W₂ : Matrix (Fin 2) (Fin 4) ℂ` at `(p 0, p 1) = (0, 1)`
showing that the `(0, 2)` monomial vector is column `3` (`![W₂ 0 3, W₂ 1 3]`) rather than column
`2` (`![W₂ 0 2, W₂ 1 2]`), that rank-`2` tensor indices over `Fin 2` have cardinality `4 ≠ 2 ^ 3`,
and that `Γ + 1 = 2 ^ Γ` at `Γ = 1`. -/
theorem tensor_redundancy_index_and_exponent_counterexample :
    let W₂ : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of ![![0, 0, 1, 2], ![0, 0, 3, 4]]
    let p : Fin 2 → ℂ := ![0, 1]
    W₂ *ᵥ ![p 0 * p 0, p 0 * p 1, p 1 * p 0, p 1 * p 1] = ![W₂ 0 3, W₂ 1 3] ∧
      W₂ *ᵥ ![p 0 * p 0, p 0 * p 1, p 1 * p 0, p 1 * p 1] ≠ ![W₂ 0 2, W₂ 1 2] ∧
      Fintype.card (Fin 2 → Fin 2) = 4 ∧ Fintype.card (Fin 2 → Fin 2) ≠ 2 ^ (2 + 1) ∧
      Set.ncard {m : Fin 2 →₀ ℕ | m.degree = 1} = Fintype.card (Fin 1 → Fin 2) := by
  intro W₂ p
  refine ⟨by rw [tensor_unique_quadratic]; simp [p], fun h ↦ ?_,
    card_tensorIndices_two 2, by rw [card_tensorIndices_two]; decide,
    by rw [card_multiIndices_degree_two, card_tensorIndices_two]; rfl⟩
  rw [tensor_unique_quadratic] at h
  have h0 := congr_fun h 0
  simp [W₂, p] at h0

/-- Additive equivalence splitting a phase-space multi-index on `Fin n ⊕ Fin n` into `(a, b)`. -/
noncomputable def phaseMultiIndexEquiv {n : ℕ} :
    ((Fin n ⊕ Fin n) →₀ ℕ) ≃+ ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) :=
  Finsupp.sumFinsuppAddEquivProdFinsupp
theorem phaseMultiIndexEquiv_def {n : ℕ} :
    phaseMultiIndexEquiv (n := n) = Finsupp.sumFinsuppAddEquivProdFinsupp := rfl
@[simp] theorem fst_phaseMultiIndexEquiv {n : ℕ} (n_idx : (Fin n ⊕ Fin n) →₀ ℕ) (i : Fin n) :
    (phaseMultiIndexEquiv n_idx).1 i = n_idx (Sum.inl i) :=
  Finsupp.fst_sumFinsuppAddEquivProdFinsupp n_idx i
@[simp] theorem snd_phaseMultiIndexEquiv {n : ℕ} (n_idx : (Fin n ⊕ Fin n) →₀ ℕ) (i : Fin n) :
    (phaseMultiIndexEquiv n_idx).2 i = n_idx (Sum.inr i) :=
  Finsupp.snd_sumFinsuppAddEquivProdFinsupp n_idx i
@[simp] theorem phaseMultiIndexEquiv_symm_inl {n : ℕ}
    (ab : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) (i : Fin n) :
    (phaseMultiIndexEquiv.symm ab) (Sum.inl i) = ab.1 i :=
  Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl ab i
@[simp] theorem phaseMultiIndexEquiv_symm_inr {n : ℕ}
    (ab : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) (i : Fin n) :
    (phaseMultiIndexEquiv.symm ab) (Sum.inr i) = ab.2 i :=
  Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr ab i
/-- Phase-space multi-index degree equals the sum of displacement and velocity degrees. -/
theorem degree_phaseMultiIndexEquiv {n : ℕ} (n_idx : (Fin n ⊕ Fin n) →₀ ℕ) :
    (phaseMultiIndexEquiv n_idx).1.degree + (phaseMultiIndexEquiv n_idx).2.degree = n_idx.degree :=
  by simp [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
/-- Phase-space monomial factorization $z^n = y^a \dot{y}^b$ under `phaseMultiIndexEquiv`. -/
theorem eval_phaseMonomial {n : ℕ} {R : Type*} [CommSemiring R]
    (y dy : Fin n → R) (n_idx : (Fin n ⊕ Fin n) →₀ ℕ) :
    (∏ idx : Fin n ⊕ Fin n, (Sum.elim y dy idx) ^ (n_idx idx)) =
      evalMonomial y (phaseMultiIndexEquiv n_idx).1 *
        evalMonomial dy (phaseMultiIndexEquiv n_idx).2 := by
  rw [Fintype.prod_sum_type]; simp [evalMonomial]

end Papers.arxiv_2307_10240
