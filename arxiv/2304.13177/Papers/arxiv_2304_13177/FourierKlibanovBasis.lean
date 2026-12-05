module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thi Yen Ngoc, Vo Anh Khoa, "An
   explicit Fourier-Klibanov method for an age-dependent tumor growth model of Gompertz type",
   arXiv:2304.13177, https://arxiv.org/abs/2304.13177. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fourier–Klibanov Orthonormal Basis and Galerkin Transport-Like PDE System

This module formalizes Section 2.2 of Ngoc and Khoa (`arXiv:2304.13177`):

1. **Fourier–Klibanov basis in $L^2(-\ell, \ell)$**: starting from the exponential-monomial
   sequence $\varphi_n(x) = x^{n-1} e^x$ ($0$-indexed as `fkGen n x = x ^ n * Real.exp x`) on
   $(-\ell, \ell)$ ($\ell > 0$), we prove linear independence in
   `MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioc (-ℓ) ℓ))` and construct the Gram–Schmidt
   orthonormal basis $\{\Psi_n\}_{n=1}^\infty$ (`fkBasisL2`).
2. **Smooth polynomial-exponential structure and stiffness matrix $S_N$**: we prove that each
   basis element has a smooth representative $\Psi_n(x) = P_n(x) e^x$ (`fkBasisFun`) with
   $\deg P_n = n - 1$ ($n$ in $0$-indexed notation), $\Psi_n \in C^\infty(\mathbb{R})$,
   $\Psi_n'(x) = \Psi_n(x) + P_n'(x) e^x \not\equiv 0$, and that the stiffness matrix
   $S_N = (\langle \Psi_n', \Psi_m \rangle_{L^2(-\ell, \ell)})_{m,n=1}^N$ is upper triangular with
   unit diagonal ($s_{mn} = 1$ for $m = n$, $s_{mn} = 0$ for $n < m$), hence $\det S_N = 1$ and
   $S_N$ is invertible for every $N \ge 1$.
3. **Galerkin projection to the coupled transport-like PDE system**: we define the Galerkin
   tensors $\kappa_{mn} = \langle \Psi_n''', \Psi_m \rangle$ and
   $\varsigma_{mnk} = \langle \Psi_n' \Psi_k'', \Psi_m \rangle$, derive the coupled nonlinear
   transport-like system from the truncated expansion,
   and verify initial/newborn boundary coefficient compatibility.

## Main declarations

* `fkGen`, `fkGenL2`, `fkGenL2_linearIndependent`: generating sequence $x^n e^x$ and its linear
  independence in $L^2(-\ell, \ell)$.
* `fkBasisL2`, `fkBasisL2_orthonormal`, `fkBasisL2_inner`: Gram–Schmidt orthonormal
  Fourier–Klibanov basis in $L^2(-\ell, \ell)$.
* `fkPoly`, `fkBasisFun`, `fkPoly_natDegree`, `fkBasisFun_contDiff`, `hasDerivAt_fkBasisFun`,
  `deriv_fkBasisFun_not_identically_zero`: smooth representation $\Psi_n(x) = P_n(x) e^x$ and
  derivative properties.
* `stiffnessEntry`, `stiffnessMatrix`, `stiffnessEntry_of_lt`, `stiffnessEntry_self`,
  `stiffnessMatrix_blockTriangular`, `det_stiffnessMatrix`, `isUnit_stiffnessMatrix`: upper
  triangularity, unit determinant, and invertibility of $S_N$.
* `galerkinThirdDerivCoeff`, `galerkinNonlinearCoeff`, `truncatedSeriesEval`,
  `galerkin_projection_transport_system`, `projectedInitialCoeff`, `projectedNewbornCoeff`,
  `projectedInitial_compat`: coupled nonlinear transport-like PDE system and boundary projections.

## Source correspondence

* `prob.tex`, Section 2.2 (lines 269–294).

## Formalization Notes

* On line 276 of `prob.tex`, the polynomial factor $P_n(x)$ of the $1$-indexed basis function
  $\Psi_n(x) = P_n(x) e^x$ is described as having "degree $n$"; since $\varphi_n(x) = x^{n-1} e^x$,
  the exact degree is $n - 1$ (equal to $n$ in $0$-indexed notation `fkPoly ℓ n`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

open Real Set MeasureTheory intervalIntegral Submodule
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2304_13177

/-! ### Generating exponential-monomial sequence and Gram–Schmidt basis in $L^2(-\ell, \ell)$ -/

section FourierKlibanovConstruction

/-- Restricted Lebesgue measure on $(-\ell, \ell]$ representing $L^2(-\ell, \ell)$. -/
noncomputable def domainMeasure (ℓ : ℝ) : Measure ℝ :=
  volume.restrict (Ioc (-ℓ) ℓ)

private lemma continuous_memLp_domainMeasure {f : ℝ → ℝ} (hf : Continuous f) (ℓ : ℝ) :
    MemLp f 2 (domainMeasure ℓ) := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  have hsq : Continuous (fun x ↦ f x ^ 2) := hf.pow 2
  exact hsq.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma coeFn_finset_sum_smul_ae {μ : Measure ℝ} (s : Finset ℕ) (c : ℕ → ℝ)
    (f : ℕ → Lp ℝ 2 μ) (g : ℕ → ℝ → ℝ) (hg : ∀ j, (f j : ℝ → ℝ) =ᵐ[μ] g j) :
    (∑ j ∈ s, c j • f j : Lp ℝ 2 μ) =ᵐ[μ] fun x ↦ ∑ j ∈ s, c j * g j x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ j ∈ s, c j • f j),
      Lp.coeFn_smul (c a) (f a), hg a, ih] with x hx1 hx2 hx3 hx4
    rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, hx4]

private lemma eqOn_Ioo_of_continuous_ae_eq_zero {ℓ : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hae : f =ᵐ[volume.restrict (Ioo (-ℓ) ℓ)] (0 : ℝ → ℝ)) :
    ∀ x ∈ Ioo (-ℓ) ℓ, f x = 0 := by
  intro x hx
  by_contra hfx
  have hopen : IsOpen (Ioo (-ℓ) ℓ ∩ {y | f y ≠ 0}) :=
    isOpen_Ioo.inter (isOpen_ne.preimage hf)
  have hpos : 0 < volume (Ioo (-ℓ) ℓ ∩ {y | f y ≠ 0}) :=
    hopen.measure_pos volume ⟨x, hx, hfx⟩
  have hae' : ∀ᵐ y ∂(volume.restrict (Ioo (-ℓ) ℓ)), f y = 0 := hae
  rw [ae_iff] at hae'
  have hmeas : MeasurableSet {y | ¬f y = 0} :=
    (isClosed_eq hf continuous_const).isOpen_compl.measurableSet
  rw [Measure.restrict_apply hmeas] at hae'
  have hinter : {y | ¬f y = 0} ∩ Ioo (-ℓ) ℓ = Ioo (-ℓ) ℓ ∩ {y | f y ≠ 0} := inter_comm _ _
  rw [← hinter, hae'] at hpos
  exact lt_irrefl 0 hpos

private lemma coeff_finset_sum_monomial (s : Finset ℕ) (c : ℕ → ℝ) (i : ℕ) :
    (∑ j ∈ s, Polynomial.monomial j (c j)).coeff i = if i ∈ s then c i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, Polynomial.coeff_monomial, ih]
    by_cases hia : a = i
    · subst hia
      simp [ha]
    · have hia' : i ≠ a := Ne.symm hia
      simp [hia']

private lemma eval_finset_sum_monomial (s : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) :
    (∑ j ∈ s, Polynomial.monomial j (c j)).eval x = ∑ j ∈ s, c j * x ^ j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.eval_add, Polynomial.eval_monomial, ih,
      Finset.sum_insert ha]

private lemma contDiff_poly_eval (Q : Polynomial ℝ) : ContDiff ℝ ⊤ (fun x : ℝ ↦ Q.eval x) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

private lemma continuous_poly_eval (Q : Polynomial ℝ) : Continuous (fun x : ℝ ↦ Q.eval x) :=
  (contDiff_poly_eval Q).continuous

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    have hint1 : IntervalIntegrable (f k) volume a b := hf k (Finset.mem_insert_self k t)
    have hint2 : IntervalIntegrable (fun x ↦ ∑ j ∈ t, f j x) volume a b :=
      intervalIntegrable_finset_sum_real t f a b fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfun : (fun x ↦ f k x + ∑ j ∈ t, f j x) = fun x ↦ f k x + (fun y ↦ ∑ j ∈ t, f j y) x :=
      rfl
    rw [hfun, intervalIntegral.integral_add hint1 hint2,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Generating exponential-monomial function $\varphi_{n+1}(x) = x^n e^x$ ($0$-indexed). -/
noncomputable def fkGen (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n * Real.exp x

lemma fkGen_def (n : ℕ) (x : ℝ) : fkGen n x = x ^ n * Real.exp x := rfl

lemma fkGen_continuous (n : ℕ) : Continuous (fkGen n) :=
  (continuous_pow n).mul Real.continuous_exp

lemma fkGen_contDiff (n : ℕ) : ContDiff ℝ ⊤ (fkGen n) :=
  (contDiff_id.pow n).mul Real.contDiff_exp

lemma fkGen_memLp (ℓ : ℝ) (n : ℕ) : MemLp (fkGen n) 2 (domainMeasure ℓ) :=
  continuous_memLp_domainMeasure (fkGen_continuous n) ℓ

/-- $L^2(-\ell, \ell)$ element corresponding to $\varphi_{n+1}(x) = x^n e^x$. -/
noncomputable def fkGenL2 (ℓ : ℝ) (n : ℕ) : Lp ℝ 2 (domainMeasure ℓ) :=
  (fkGen_memLp ℓ n).toLp (fkGen n)

lemma fkGenL2_coeFn_ae (ℓ : ℝ) (n : ℕ) :
    (fkGenL2 ℓ n : ℝ → ℝ) =ᵐ[domainMeasure ℓ] fkGen n :=
  MemLp.coeFn_toLp (fkGen_memLp ℓ n)

/-- Linear independence of $\{\varphi_{n+1}(x) = x^n e^x\}_{n \ge 0}$ in $L^2(-\ell, \ell)$ for
any $\ell > 0$. -/
theorem fkGenL2_linearIndependent {ℓ : ℝ} (hℓ : 0 < ℓ) :
    LinearIndependent ℝ (fkGenL2 ℓ) := by
  rw [linearIndependent_iff']
  intro s c hsum i hi
  have hae_zero : (∑ j ∈ s, c j • fkGenL2 ℓ j : Lp ℝ 2 (domainMeasure ℓ)) =ᵐ[domainMeasure ℓ]
      (0 : ℝ → ℝ) := by
    rw [hsum]
    exact Lp.coeFn_zero ℝ 2 (domainMeasure ℓ)
  have hae_lin := coeFn_finset_sum_smul_ae s c (fkGenL2 ℓ) fkGen (fkGenL2_coeFn_ae ℓ)
  have hae_eq : (fun x ↦ ∑ j ∈ s, c j * fkGen j x) =ᵐ[domainMeasure ℓ] (0 : ℝ → ℝ) :=
    hae_lin.symm.trans hae_zero
  have hcont : Continuous (fun x ↦ ∑ j ∈ s, c j * fkGen j x) :=
    continuous_finset_sum_real s (fun j x ↦ c j * fkGen j x)
      (fun j _ ↦ continuous_const.mul (fkGen_continuous j))
  have hae_Ioo : (fun x ↦ ∑ j ∈ s, c j * fkGen j x) =ᵐ[volume.restrict (Ioo (-ℓ) ℓ)]
      (0 : ℝ → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae_eq
  have heqOn := eqOn_Ioo_of_continuous_ae_eq_zero hcont hae_Ioo
  let P : Polynomial ℝ := ∑ j ∈ s, Polynomial.monomial j (c j)
  have hP_root : ∀ x ∈ Ioo (-ℓ) ℓ, P.IsRoot x := by
    intro x hx
    have hx0 := heqOn x hx
    simp only [fkGen] at hx0
    have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
    have hpoly : ∑ j ∈ s, c j * x ^ j = 0 := by
      have hfac : (∑ j ∈ s, c j * x ^ j) * Real.exp x = 0 := by
        simpa [Finset.sum_mul, mul_assoc] using hx0
      exact (mul_eq_zero.mp hfac).resolve_right hexp
    rw [Polynomial.IsRoot, eval_finset_sum_monomial]
    exact hpoly
  have hinf : (Ioo (-ℓ) ℓ).Infinite := Ioo_infinite (by linarith)
  have hP_zero : P = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono hP_root)
  have hcoeff := congr_arg (fun q : Polynomial ℝ ↦ q.coeff i) hP_zero
  simp only [P, coeff_finset_sum_monomial, Polynomial.coeff_zero, hi, ↓reduceIte] at hcoeff
  exact hcoeff

/-- Orthonormal Fourier–Klibanov basis $\{\Psi_{n+1}\}_{n \ge 0}$ in $L^2(-\ell, \ell)$,
obtained via Gram–Schmidt orthonormalization of `fkGenL2 ℓ`. -/
noncomputable def fkBasisL2 (ℓ : ℝ) : ℕ → Lp ℝ 2 (domainMeasure ℓ) :=
  InnerProductSpace.gramSchmidtNormed ℝ (fkGenL2 ℓ)

theorem fkBasisL2_orthonormal {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Orthonormal ℝ (fkBasisL2 ℓ) :=
  InnerProductSpace.gramSchmidtNormed_orthonormal (fkGenL2_linearIndependent hℓ)

theorem fkBasisL2_inner {ℓ : ℝ} (hℓ : 0 < ℓ) (m n : ℕ) :
    ⟪fkBasisL2 ℓ m, fkBasisL2 ℓ n⟫_ℝ = if m = n then 1 else 0 := by
  by_cases h : m = n
  · subst h
    simp [(fkBasisL2_orthonormal hℓ).1 m]
  · simp [(fkBasisL2_orthonormal hℓ).2 h, h]

/-! ### Polynomial-exponential representation $\Psi_n(x) = P_n(x) e^x$ -/

private lemma fkBasisL2_mem_span_Iic (ℓ : ℝ) (n : ℕ) :
    fkBasisL2 ℓ n ∈ Submodule.span ℝ (fkGenL2 ℓ '' Iic n) := by
  have h1 : fkBasisL2 ℓ n ∈ Submodule.span ℝ (fkBasisL2 ℓ '' Iic n) :=
    subset_span ⟨n, mem_Iic.mpr le_rfl, rfl⟩
  rw [fkBasisL2, InnerProductSpace.span_gramSchmidtNormed,
    InnerProductSpace.span_gramSchmidt_Iic] at h1
  exact h1

/-- Existence of finite expansion coefficients for `fkBasisL2 ℓ n` in terms of `fkGenL2 ℓ k`
(`k ≤ n`). -/
lemma exists_fkPolyCoeffs (ℓ : ℝ) (n : ℕ) :
    ∃ a : ℕ → ℝ, ∑ k ∈ Finset.range (n + 1), a k • fkGenL2 ℓ k = fkBasisL2 ℓ n := by
  obtain ⟨s, hs, c, hsum⟩ := (mem_span_image_iff_exists_fun ℝ).mp (fkBasisL2_mem_span_Iic ℓ n)
  classical
  refine ⟨fun k ↦ if hk : k ∈ s then c ⟨k, hk⟩ else 0, ?_⟩
  have hs_sub : s ⊆ Finset.range (n + 1) := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact hs hk
  rw [← hsum]
  symm
  rw [← Finset.sum_subset hs_sub]
  · rw [← Finset.sum_attach s fun k ↦ (if hk : k ∈ s then c ⟨k, hk⟩ else 0) • fkGenL2 ℓ k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  · intro k _ hks
    simp [hks]

/-- Expansion coefficients of the $n$-th Fourier–Klibanov basis element in terms of
$\{\varphi_1, \dots, \varphi_{n+1}\}$. -/
noncomputable def fkPolyCoeffs (ℓ : ℝ) (n : ℕ) : ℕ → ℝ :=
  Classical.choose (exists_fkPolyCoeffs ℓ n)

private lemma fkPolyCoeffs_spec (ℓ : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), fkPolyCoeffs ℓ n k • fkGenL2 ℓ k = fkBasisL2 ℓ n :=
  Classical.choose_spec (exists_fkPolyCoeffs ℓ n)

/-- Polynomial factor $P_{n+1}(x)$ in $\Psi_{n+1}(x) = P_{n+1}(x) e^x$ ($0$-indexed). -/
noncomputable def fkPoly (ℓ : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (fkPolyCoeffs ℓ n k)

/-- Smooth point-value representative $\Psi_{n+1}(x) = P_{n+1}(x) e^x$ of the $n$-th
Fourier–Klibanov basis function ($0$-indexed). -/
noncomputable def fkBasisFun (ℓ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (fkPoly ℓ n).eval x * Real.exp x

lemma fkBasisFun_def (ℓ : ℝ) (n : ℕ) (x : ℝ) :
    fkBasisFun ℓ n x = (fkPoly ℓ n).eval x * Real.exp x := rfl

lemma fkBasisFun_contDiff (ℓ : ℝ) (n : ℕ) : ContDiff ℝ ⊤ (fkBasisFun ℓ n) :=
  (contDiff_poly_eval (fkPoly ℓ n)).mul Real.contDiff_exp

lemma fkBasisFun_continuous (ℓ : ℝ) (n : ℕ) : Continuous (fkBasisFun ℓ n) :=
  (fkBasisFun_contDiff ℓ n).continuous

lemma fkBasisFun_memLp (ℓ : ℝ) (n : ℕ) : MemLp (fkBasisFun ℓ n) 2 (domainMeasure ℓ) :=
  continuous_memLp_domainMeasure (fkBasisFun_continuous ℓ n) ℓ

private lemma poly_eval_eq_sum_range (P : Polynomial ℝ) (N : ℕ) (hP : ∀ k ≥ N, P.coeff k = 0)
    (x : ℝ) :
    P.eval x = ∑ k ∈ Finset.range N, P.coeff k * x ^ k := by
  by_cases hP0 : P = 0
  · simp [hP0]
  · have hdeg : P.natDegree < N := by
      by_contra hge
      have hlc : P.leadingCoeff = 0 := hP P.natDegree (Nat.not_lt.mp hge)
      exact hP0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- The smooth representative `fkBasisFun ℓ n` represents `fkBasisL2 ℓ n` in $L^2(-\ell, \ell)$. -/
theorem fkBasisFun_toLp (ℓ : ℝ) (n : ℕ) :
    (fkBasisFun_memLp ℓ n).toLp (fkBasisFun ℓ n) = fkBasisL2 ℓ n := by
  have hL2 : (fkBasisFun_memLp ℓ n).toLp (fkBasisFun ℓ n) =
      ∑ k ∈ Finset.range (n + 1), fkPolyCoeffs ℓ n k • fkGenL2 ℓ k := by
    ext1
    have hae1 := MemLp.coeFn_toLp (fkBasisFun_memLp ℓ n)
    have hae2 := coeFn_finset_sum_smul_ae (Finset.range (n + 1)) (fkPolyCoeffs ℓ n)
      (fkGenL2 ℓ) fkGen (fkGenL2_coeFn_ae ℓ)
    filter_upwards [hae1, hae2] with x hx1 hx2
    rw [hx1, hx2]
    have hdeg : ∀ k ≥ n + 1, (fkPoly ℓ n).coeff k = 0 := by
      intro k hk
      simp only [fkPoly, coeff_finset_sum_monomial, Finset.mem_range]
      simp [show ¬(k < n + 1) by omega]
    have hcoeff_eq : ∀ k ∈ Finset.range (n + 1), (fkPoly ℓ n).coeff k = fkPolyCoeffs ℓ n k := by
      intro k hk
      simp only [fkPoly, coeff_finset_sum_monomial, hk, ↓reduceIte]
    rw [fkBasisFun, poly_eval_eq_sum_range (fkPoly ℓ n) (n + 1) hdeg x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcoeff_eq k hk, fkGen]
    ring
  exact hL2.trans (fkPolyCoeffs_spec ℓ n)

/-- Any polynomial-exponential function $Q(x) e^x$ with $\deg Q < n$ (or $Q = 0$) belongs to the
span of $\{\Psi_0, \dots, \Psi_{n-1}\}$ in $L^2(-\ell, \ell)$, hence is orthogonal to $\Psi_m$ for
all $m \ge n$. -/
lemma poly_exp_inner_fkBasisFun_eq_zero {ℓ : ℝ} (hℓ : 0 < ℓ) (Q : Polynomial ℝ)
    {m n : ℕ} (hQ : ∀ k ≥ n, Q.coeff k = 0) (hnm : n ≤ m) :
    ∫ x in (-ℓ)..ℓ, (Q.eval x * Real.exp x) * fkBasisFun ℓ m x = 0 := by
  have hQcont : Continuous (fun x ↦ Q.eval x * Real.exp x) :=
    (continuous_poly_eval Q).mul Real.continuous_exp
  have hQmem : MemLp (fun x ↦ Q.eval x * Real.exp x) 2 (domainMeasure ℓ) :=
    continuous_memLp_domainMeasure hQcont ℓ
  have hQL2 : hQmem.toLp (fun x ↦ Q.eval x * Real.exp x) =
      ∑ k ∈ Finset.range n, Q.coeff k • fkGenL2 ℓ k := by
    ext1
    have hae1 := MemLp.coeFn_toLp hQmem
    have hae2 := coeFn_finset_sum_smul_ae (Finset.range n) (fun k ↦ Q.coeff k)
      (fkGenL2 ℓ) fkGen (fkGenL2_coeFn_ae ℓ)
    filter_upwards [hae1, hae2] with x hx1 hx2
    rw [hx1, hx2, poly_eval_eq_sum_range Q n hQ x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fkGen]
    ring
  have hinner : ⟪hQmem.toLp (fun x ↦ Q.eval x * Real.exp x), fkBasisL2 ℓ m⟫_ℝ = 0 := by
    rw [hQL2, sum_inner]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [real_inner_smul_left]
    have hkm : k < m := lt_of_lt_of_le (Finset.mem_range.mp hk) hnm
    have hk_span : fkGenL2 ℓ k ∈ Submodule.span ℝ (fkBasisL2 ℓ '' Iio m) := by
      have hk1 : fkGenL2 ℓ k ∈ Submodule.span ℝ (fkGenL2 ℓ '' Iio m) :=
        subset_span ⟨k, hkm, rfl⟩
      rw [← InnerProductSpace.span_gramSchmidt_Iio,
        ← InnerProductSpace.span_gramSchmidtNormed] at hk1
      exact hk1
    have horth : ⟪fkGenL2 ℓ k, fkBasisL2 ℓ m⟫_ℝ = 0 := by
      refine Submodule.span_induction
        (p := fun y _ ↦ ⟪y, fkBasisL2 ℓ m⟫_ℝ = 0) ?_ ?_ ?_ ?_ hk_span
      · rintro _ ⟨j, hjm, rfl⟩
        exact (fkBasisL2_orthonormal hℓ).2 (Nat.ne_of_lt hjm)
      · simp
      · intro x y _ _ hx hy
        rw [inner_add_left, hx, hy, add_zero]
      · intro r x _ hx
        rw [real_inner_smul_left, hx, mul_zero]
    rw [horth, mul_zero]
  rw [← fkBasisFun_toLp ℓ m, L2.inner_def] at hinner
  have hae_prod : (fun x ↦ ⟪(hQmem.toLp (fun x ↦ Q.eval x * Real.exp x)) x,
      ((fkBasisFun_memLp ℓ m).toLp (fkBasisFun ℓ m)) x⟫_ℝ) =ᵐ[domainMeasure ℓ]
      fun x ↦ (Q.eval x * Real.exp x) * fkBasisFun ℓ m x := by
    filter_upwards [MemLp.coeFn_toLp hQmem, MemLp.coeFn_toLp (fkBasisFun_memLp ℓ m)]
      with x hx1 hx2
    simp [hx1, hx2, mul_comm]
  rw [integral_congr_ae hae_prod, domainMeasure,
    ← intervalIntegral.integral_of_le (by linarith : -ℓ ≤ ℓ)] at hinner
  exact hinner

/-- Orthonormality of the smooth Fourier–Klibanov basis functions on $[-\ell, \ell]$:
$\int_{-\ell}^\ell \Psi_m(x) \Psi_n(x)\,dx = \delta_{mn}$. -/
theorem fkBasisFun_inner {ℓ : ℝ} (hℓ : 0 < ℓ) (m n : ℕ) :
    ∫ x in (-ℓ)..ℓ, fkBasisFun ℓ m x * fkBasisFun ℓ n x = if m = n then 1 else 0 := by
  have h := fkBasisL2_inner hℓ m n
  rw [← fkBasisFun_toLp ℓ m, ← fkBasisFun_toLp ℓ n, L2.inner_def] at h
  have hae : (fun x ↦ ⟪((fkBasisFun_memLp ℓ m).toLp (fkBasisFun ℓ m)) x,
      ((fkBasisFun_memLp ℓ n).toLp (fkBasisFun ℓ n)) x⟫_ℝ) =ᵐ[domainMeasure ℓ]
      fun x ↦ fkBasisFun ℓ m x * fkBasisFun ℓ n x := by
    filter_upwards [MemLp.coeFn_toLp (fkBasisFun_memLp ℓ m),
      MemLp.coeFn_toLp (fkBasisFun_memLp ℓ n)] with x hx1 hx2
    simp [hx1, hx2, mul_comm]
  rw [integral_congr_ae hae, domainMeasure,
    ← intervalIntegral.integral_of_le (by linarith : -ℓ ≤ ℓ)] at h
  exact h

/-- Exact polynomial degree (`prob.tex`, line 276): in $0$-indexed notation `fkPoly ℓ n` has
`natDegree = n` (corresponding to degree $n - 1$ for $1$-indexed $n \ge 1$). -/
theorem fkPoly_natDegree {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    (fkPoly ℓ n).natDegree = n := by
  have hle : (fkPoly ℓ n).natDegree ≤ n := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun k hk ↦ ?_⟩
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  by_contra hne
  have hlt : (fkPoly ℓ n).natDegree < n := lt_of_le_of_ne hle hne
  have hcoeff : ∀ k ≥ n, (fkPoly ℓ n).coeff k = 0 := by
    intro k hk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hk)
  have horth := poly_exp_inner_fkBasisFun_eq_zero hℓ (fkPoly ℓ n) hcoeff le_rfl
  change ∫ x in (-ℓ)..ℓ, fkBasisFun ℓ n x * fkBasisFun ℓ n x = 0 at horth
  rw [fkBasisFun_inner hℓ n n] at horth
  simp at horth

theorem fkPoly_ne_zero {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    fkPoly ℓ n ≠ 0 := by
  intro h0
  have hdeg := fkPoly_natDegree hℓ n
  rw [h0, Polynomial.natDegree_zero] at hdeg
  subst hdeg
  have h1 := fkBasisFun_inner hℓ 0 0
  simp [fkBasisFun, h0] at h1

/-! ### Derivative identity and upper-triangular stiffness matrix $S_N$ -/

/-- Derivative formula (`prob.tex`, line 280):
$\Psi_n'(x) = \Psi_n(x) + P_n'(x) e^x$. -/
theorem hasDerivAt_fkBasisFun (ℓ : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fkBasisFun ℓ n)
      (fkBasisFun ℓ n x + (fkPoly ℓ n).derivative.eval x * Real.exp x) x := by
  have h1 : HasDerivAt (fun y ↦ (fkPoly ℓ n).eval y) ((fkPoly ℓ n).derivative.eval x) x :=
    (fkPoly ℓ n).hasDerivAt x
  have h2 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h3 := h1.fun_mul h2
  convert h3 using 1
  · rfl
  · simp only [fkBasisFun]
    ring

theorem deriv_fkBasisFun_eq (ℓ : ℝ) (n : ℕ) (x : ℝ) :
    deriv (fkBasisFun ℓ n) x = fkBasisFun ℓ n x + (fkPoly ℓ n).derivative.eval x * Real.exp x :=
  (hasDerivAt_fkBasisFun ℓ n x).deriv

/-- Non-vanishing of $\Psi_n'$ on $(-\ell, \ell)$ for every $n$ (`prob.tex`, line 280). -/
theorem deriv_fkBasisFun_not_identically_zero {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    ∃ x ∈ Ioo (-ℓ) ℓ, deriv (fkBasisFun ℓ n) x ≠ 0 := by
  by_contra hall
  push Not at hall
  let Q : Polynomial ℝ := fkPoly ℓ n + (fkPoly ℓ n).derivative
  have hQ_root : ∀ x ∈ Ioo (-ℓ) ℓ, Q.IsRoot x := by
    intro x hx
    have h0 := hall x hx
    rw [deriv_fkBasisFun_eq, fkBasisFun] at h0
    have hfac : Q.eval x * Real.exp x = 0 := by
      simp only [Q, Polynomial.eval_add]
      linarith
    exact (mul_eq_zero.mp hfac).resolve_right (Real.exp_ne_zero x)
  have hQ_zero : Q = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot Q ((Ioo_infinite (by linarith)).mono hQ_root)
  have hdeg_n : (fkPoly ℓ n).natDegree = n := fkPoly_natDegree hℓ n
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hsub : fkPoly ℓ n = -(fkPoly ℓ n).derivative := eq_neg_of_add_eq_zero_left h0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hder0 : (fkPoly ℓ 0).derivative = 0 :=
        Polynomial.derivative_of_natDegree_zero hdeg_n
      rw [hder0, neg_zero] at hsub
      exact fkPoly_ne_zero hℓ 0 hsub
    · have hlt : (fkPoly ℓ n).derivative.natDegree < (fkPoly ℓ n).natDegree :=
        Polynomial.natDegree_derivative_lt (by omega)
      have hdeg_eq := congr_arg Polynomial.natDegree hsub
      rw [Polynomial.natDegree_neg] at hdeg_eq
      omega
  exact hQ_ne hQ_zero

/-- Stiffness matrix entry $s_{mn} = \langle \Psi_n', \Psi_m \rangle_{L^2(-\ell, \ell)}$
(`prob.tex`, line 282). -/
noncomputable def stiffnessEntry (ℓ : ℝ) (m n : ℕ) : ℝ :=
  ∫ x in (-ℓ)..ℓ, deriv (fkBasisFun ℓ n) x * fkBasisFun ℓ m x

/-- Stiffness matrix $S_N = (s_{mn})_{m,n=1}^N \in \mathbb{R}^{N \times N}$
(`prob.tex`, line 284). -/
noncomputable def stiffnessMatrix (ℓ : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n ↦ stiffnessEntry ℓ m n

lemma stiffnessMatrix_def (ℓ : ℝ) (N : ℕ) :
    stiffnessMatrix ℓ N = Matrix.of fun (m n : Fin N) ↦ stiffnessEntry ℓ m n := rfl

@[simp]
lemma stiffnessMatrix_apply (ℓ : ℝ) (N : ℕ) (m n : Fin N) :
    stiffnessMatrix ℓ N m n = stiffnessEntry ℓ m n := rfl

lemma stiffnessEntry_eq_inner_add (ℓ : ℝ) (m n : ℕ) :
    stiffnessEntry ℓ m n =
      (∫ x in (-ℓ)..ℓ, fkBasisFun ℓ n x * fkBasisFun ℓ m x) +
      (∫ x in (-ℓ)..ℓ, ((fkPoly ℓ n).derivative.eval x * Real.exp x) * fkBasisFun ℓ m x) := by
  unfold stiffnessEntry
  have hfun : (fun x ↦ deriv (fkBasisFun ℓ n) x * fkBasisFun ℓ m x) =
      fun x ↦ fkBasisFun ℓ n x * fkBasisFun ℓ m x +
        ((fkPoly ℓ n).derivative.eval x * Real.exp x) * fkBasisFun ℓ m x := by
    ext x
    rw [deriv_fkBasisFun_eq]
    ring
  rw [hfun]
  have hint1 : IntervalIntegrable (fun x ↦ fkBasisFun ℓ n x * fkBasisFun ℓ m x) volume (-ℓ) ℓ :=
    ((fkBasisFun_continuous ℓ n).mul (fkBasisFun_continuous ℓ m)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun x ↦ ((fkPoly ℓ n).derivative.eval x * Real.exp x) * fkBasisFun ℓ m x) volume (-ℓ) ℓ :=
    (((continuous_poly_eval (fkPoly ℓ n).derivative).mul Real.continuous_exp).mul
      (fkBasisFun_continuous ℓ m)).intervalIntegrable _ _
  exact intervalIntegral.integral_add hint1 hint2

private lemma poly_deriv_coeff_ge_zero {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) {k : ℕ} (hk : n ≤ k) :
    (fkPoly ℓ n).derivative.coeff k = 0 := by
  have hdeg_n : (fkPoly ℓ n).natDegree = n := fkPoly_natDegree hℓ n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Polynomial.derivative_of_natDegree_zero hdeg_n, Polynomial.coeff_zero]
  · have hlt : (fkPoly ℓ n).derivative.natDegree < n := by
      calc (fkPoly ℓ n).derivative.natDegree
        _ < (fkPoly ℓ n).natDegree := Polynomial.natDegree_derivative_lt (by omega)
        _ = n := hdeg_n
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hk)

/-- Subdiagonal vanishing of $S_N$: $s_{mn} = 0$ whenever $n < m$ (`prob.tex`, line 290). -/
theorem stiffnessEntry_of_lt {ℓ : ℝ} (hℓ : 0 < ℓ) {m n : ℕ} (hnm : n < m) :
    stiffnessEntry ℓ m n = 0 := by
  rw [stiffnessEntry_eq_inner_add ℓ m n, fkBasisFun_inner hℓ n m]
  simp only [Nat.ne_of_lt hnm, ↓reduceIte, zero_add]
  exact poly_exp_inner_fkBasisFun_eq_zero hℓ (fkPoly ℓ n).derivative
    (fun _ hk ↦ poly_deriv_coeff_ge_zero hℓ n hk) (le_of_lt hnm)

/-- Unit diagonal of $S_N$: $s_{nn} = 1$ for every $n$ (`prob.tex`, line 289). -/
theorem stiffnessEntry_self {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) :
    stiffnessEntry ℓ n n = 1 := by
  rw [stiffnessEntry_eq_inner_add ℓ n n, fkBasisFun_inner hℓ n n]
  simp only [↓reduceIte]
  have hzero := poly_exp_inner_fkBasisFun_eq_zero hℓ (fkPoly ℓ n).derivative
    (fun _ hk ↦ poly_deriv_coeff_ge_zero hℓ n hk) le_rfl
  rw [hzero, add_zero]

/-- $S_N$ is upper triangular (`BlockTriangular id`). -/
theorem stiffnessMatrix_blockTriangular {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    (stiffnessMatrix ℓ N).BlockTriangular id := by
  intro m n hnm
  exact stiffnessEntry_of_lt hℓ hnm

/-- Determinant identity (`prob.tex`, line 294): $\det(S_N) = 1$ for every $N$. -/
theorem det_stiffnessMatrix {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    (stiffnessMatrix ℓ N).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (stiffnessMatrix_blockTriangular hℓ N)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  exact stiffnessEntry_self hℓ i

/-- Invertibility of $S_N$ for every $N \ge 1$ (`prob.tex`, line 285). -/
theorem isUnit_stiffnessMatrix {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ) :
    IsUnit (stiffnessMatrix ℓ N) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_stiffnessMatrix hℓ N]
  exact isUnit_one

/-! ### Galerkin coefficients and coupled nonlinear transport-like PDE system -/

/-- Third-derivative Galerkin matrix entry $\kappa_{mn} = \langle \Psi_n''', \Psi_m \rangle$
(`prob.tex`, line 327). -/
noncomputable def galerkinThirdDerivCoeff (ℓ : ℝ) (m n : ℕ) : ℝ :=
  ∫ x in (-ℓ)..ℓ, iteratedDeriv 3 (fkBasisFun ℓ n) x * fkBasisFun ℓ m x

/-- Quadratic convection Galerkin tensor entry
$\varsigma_{mnk} = \langle \Psi_n' \Psi_k'', \Psi_m \rangle$ (`prob.tex`, line 328). -/
noncomputable def galerkinNonlinearCoeff (ℓ : ℝ) (m n k : ℕ) : ℝ :=
  ∫ x in (-ℓ)..ℓ,
    (deriv (fkBasisFun ℓ n) x * iteratedDeriv 2 (fkBasisFun ℓ k) x) * fkBasisFun ℓ m x

/-- Truncated Fourier–Klibanov series $v_N(x) = \sum_{n=1}^N v_n \Psi_n(x)$
(`\label{eq:truncated}`, line 309). -/
noncomputable def truncatedSeriesEval (ℓ : ℝ) (N : ℕ) (vCoeff : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ n : Fin N, vCoeff n * fkBasisFun ℓ n x

/-- Galerkin projection of the auxiliary PDE (`\label{eq:2.5}` -> `\label{eq:2.6}`, lines 314–326):
multiplying the truncated-series residual by $\Psi_m(x)$ and integrating over $(-\ell, \ell)$
produces the coupled nonlinear transport-like ODE/PDE system for the modal vector
$(v_1, \dots, v_N)$. -/
theorem galerkin_projection_transport_system {ℓ D μ ρ_eff pi : ℝ} (N : ℕ)
    (vCoeff vAdvCoeff : Fin N → ℝ) (m : Fin N) :
    (∫ x in (-ℓ)..ℓ,
      ((∑ n : Fin N, (vAdvCoeff n - (μ - ρ_eff) * vCoeff n) * deriv (fkBasisFun ℓ n) x) -
        D * (∑ n : Fin N, vCoeff n * iteratedDeriv 3 (fkBasisFun ℓ n) x) -
        2 * D * pi * ∑ n : Fin N, ∑ k : Fin N,
          vCoeff n * vCoeff k * (deriv (fkBasisFun ℓ n) x * iteratedDeriv 2 (fkBasisFun ℓ k) x)) *
      fkBasisFun ℓ m x) =
    (∑ n : Fin N, stiffnessEntry ℓ m n * (vAdvCoeff n - (μ - ρ_eff) * vCoeff n)) -
      D * (∑ n : Fin N, galerkinThirdDerivCoeff ℓ m n * vCoeff n) -
      2 * D * pi * ∑ n : Fin N, ∑ k : Fin N,
        galerkinNonlinearCoeff ℓ m n k * vCoeff n * vCoeff k := by
  have hcBasis : Continuous (fkBasisFun ℓ m) := fkBasisFun_continuous ℓ m
  have hcDeriv : ∀ n : Fin N, Continuous (deriv (fkBasisFun ℓ n)) := fun n ↦
    (fkBasisFun_contDiff ℓ n).continuous_deriv le_top
  have hcIter2 : ∀ n : Fin N, Continuous (iteratedDeriv 2 (fkBasisFun ℓ n)) := fun n ↦
    (fkBasisFun_contDiff ℓ n).continuous_iteratedDeriv 2 le_top
  have hcIter3 : ∀ n : Fin N, Continuous (iteratedDeriv 3 (fkBasisFun ℓ n)) := fun n ↦
    (fkBasisFun_contDiff ℓ n).continuous_iteratedDeriv 3 le_top
  have h1 : IntervalIntegrable
      (fun x ↦ (∑ n : Fin N, (vAdvCoeff n - (μ - ρ_eff) * vCoeff n) * deriv (fkBasisFun ℓ n) x) *
        fkBasisFun ℓ m x) volume (-ℓ) ℓ :=
    ((continuous_finset_sum_real Finset.univ _ fun n _ ↦
      continuous_const.mul (hcDeriv n)).mul hcBasis).intervalIntegrable _ _
  have h2 : IntervalIntegrable
      (fun x ↦ (D * ∑ n : Fin N, vCoeff n * iteratedDeriv 3 (fkBasisFun ℓ n) x) *
        fkBasisFun ℓ m x) volume (-ℓ) ℓ :=
    ((continuous_const.mul (continuous_finset_sum_real Finset.univ _ fun n _ ↦
      continuous_const.mul (hcIter3 n))).mul hcBasis).intervalIntegrable _ _
  have h3 : IntervalIntegrable
      (fun x ↦ (2 * D * pi * ∑ n : Fin N, ∑ k : Fin N,
        vCoeff n * vCoeff k * (deriv (fkBasisFun ℓ n) x * iteratedDeriv 2 (fkBasisFun ℓ k) x)) *
        fkBasisFun ℓ m x) volume (-ℓ) ℓ :=
    ((continuous_const.mul (continuous_finset_sum_real Finset.univ _ fun n _ ↦
      continuous_finset_sum_real Finset.univ _ fun k _ ↦
        continuous_const.mul ((hcDeriv n).mul (hcIter2 k)))).mul hcBasis).intervalIntegrable _ _
  have hsplit : (fun x ↦
      ((∑ n : Fin N, (vAdvCoeff n - (μ - ρ_eff) * vCoeff n) * deriv (fkBasisFun ℓ n) x) -
        D * (∑ n : Fin N, vCoeff n * iteratedDeriv 3 (fkBasisFun ℓ n) x) -
        2 * D * pi * ∑ n : Fin N, ∑ k : Fin N,
          vCoeff n * vCoeff k * (deriv (fkBasisFun ℓ n) x * iteratedDeriv 2 (fkBasisFun ℓ k) x)) *
      fkBasisFun ℓ m x) =
      fun x ↦
        ((∑ n : Fin N, (vAdvCoeff n - (μ - ρ_eff) * vCoeff n) * deriv (fkBasisFun ℓ n) x) *
          fkBasisFun ℓ m x -
        (D * ∑ n : Fin N, vCoeff n * iteratedDeriv 3 (fkBasisFun ℓ n) x) *
          fkBasisFun ℓ m x) -
        (2 * D * pi * ∑ n : Fin N, ∑ k : Fin N,
          vCoeff n * vCoeff k * (deriv (fkBasisFun ℓ n) x * iteratedDeriv 2 (fkBasisFun ℓ k) x)) *
          fkBasisFun ℓ m x := by
    ext x
    ring
  rw [hsplit, intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2]
  congr 1
  · congr 1
    · have hsum1 : (fun x ↦ (∑ n : Fin N, (vAdvCoeff n - (μ - ρ_eff) * vCoeff n) *
          deriv (fkBasisFun ℓ n) x) * fkBasisFun ℓ m x) =
          fun x ↦ ∑ n : Fin N, (vAdvCoeff n - (μ - ρ_eff) * vCoeff n) *
            (deriv (fkBasisFun ℓ n) x * fkBasisFun ℓ m x) := by
        ext x
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hsum1, intervalIntegral_finset_sum_real]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, stiffnessEntry, mul_comm]
      · intro n _
        exact (continuous_const.mul ((hcDeriv n).mul hcBasis)).intervalIntegrable _ _
    · have hsum2 : (fun x ↦ (D * ∑ n : Fin N, vCoeff n * iteratedDeriv 3 (fkBasisFun ℓ n) x) *
          fkBasisFun ℓ m x) =
          fun x ↦ D * ∑ n : Fin N, vCoeff n *
            (iteratedDeriv 3 (fkBasisFun ℓ n) x * fkBasisFun ℓ m x) := by
        ext x
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hsum2, intervalIntegral.integral_const_mul, intervalIntegral_finset_sum_real]
      · congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, galerkinThirdDerivCoeff, mul_comm]
      · intro n _
        exact (continuous_const.mul ((hcIter3 n).mul hcBasis)).intervalIntegrable _ _
  · have hsum3 : (fun x ↦ (2 * D * pi * ∑ n : Fin N, ∑ k : Fin N,
        vCoeff n * vCoeff k * (deriv (fkBasisFun ℓ n) x * iteratedDeriv 2 (fkBasisFun ℓ k) x)) *
        fkBasisFun ℓ m x) =
        fun x ↦ 2 * D * pi * ∑ n : Fin N, ∑ k : Fin N, (vCoeff n * vCoeff k) *
          ((deriv (fkBasisFun ℓ n) x * iteratedDeriv 2 (fkBasisFun ℓ k) x) * fkBasisFun ℓ m x) := by
      ext x
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum3, intervalIntegral.integral_const_mul, intervalIntegral_finset_sum_real]
    · congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [intervalIntegral_finset_sum_real]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, galerkinNonlinearCoeff]
        ring
      · intro k _
        have hcont_k : Continuous (fun x ↦ (vCoeff n * vCoeff k) *
            ((deriv (fkBasisFun ℓ n) x * iteratedDeriv 2 (fkBasisFun ℓ k) x) *
              fkBasisFun ℓ m x)) :=
          continuous_const.mul (((hcDeriv n).mul (hcIter2 k)).mul hcBasis)
        exact hcont_k.intervalIntegrable _ _
    · intro n _
      have hcont_n : Continuous (fun x ↦ ∑ k : Fin N, (vCoeff n * vCoeff k) *
          ((deriv (fkBasisFun ℓ n) x * iteratedDeriv 2 (fkBasisFun ℓ k) x) *
            fkBasisFun ℓ m x)) :=
        continuous_finset_sum_real Finset.univ _ fun k _ ↦
          continuous_const.mul (((hcDeriv n).mul (hcIter2 k)).mul hcBasis)
      exact hcont_n.intervalIntegrable _ _

/-- Projected initial coefficient $v_n(0, a) = \Pi(a)^{-1} \int_{-\ell}^\ell
\ln(u_0(a, x) / e^{\mathfrak{K}/\mathrm{d}}) \Psi_n(x)\,dx$ (`\label{ini1}`, line 333). -/
noncomputable def projectedInitialCoeff (ℓ κ d pi : ℝ) (u₀_a : ℝ → ℝ) (n : ℕ) : ℝ :=
  pi⁻¹ * ∫ x in (-ℓ)..ℓ, Real.log (u₀_a x / Real.exp (κ / d)) * fkBasisFun ℓ n x

/-- Projected newborn coefficient $v_n(t, 0) = \int_{-\ell}^\ell
\ln(\overline{u}_0(t, x) / e^{\mathfrak{K}/\mathrm{d}}) \Psi_n(x)\,dx$
(`\label{ini2}`, line 334). -/
noncomputable def projectedNewbornCoeff (ℓ κ d : ℝ) (uBar₀_t : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in (-ℓ)..ℓ, Real.log (uBar₀_t x / Real.exp (κ / d)) * fkBasisFun ℓ n x

/-- Compatibility of projected initial and newborn modal data at $(t, a) = (0, 0)$ when
$\Pi(0) = 1$ and $u_0(0, x) = \overline{u}_0(0, x)$. -/
theorem projectedInitial_compat {ℓ κ d : ℝ} {u₀ uBar₀ : ℝ → ℝ → ℝ}
    (hcompat : ∀ x, u₀ 0 x = uBar₀ 0 x) (n : ℕ) :
    projectedInitialCoeff ℓ κ d 1 (u₀ 0) n = projectedNewbornCoeff ℓ κ d (uBar₀ 0) n := by
  simp [projectedInitialCoeff, projectedNewbornCoeff, hcompat]

end FourierKlibanovConstruction

end Papers.arxiv_2304_13177
