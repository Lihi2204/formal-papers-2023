module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Alvise Sommariva,
   Marco Vianello, "Random sampling and unisolvent interpolation by almost everywhere analytic
   functions", arXiv:2303.14074, https://arxiv.org/abs/2303.14074. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14074.MainTheorem
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polynomial, Trigonometric, Rational, and Analytic-Surface Applications

This module formalizes the polynomial, trigonometric polynomial, rational function, and parametric
surface applications of almost sure random unisolvency:

1. **Multivariate polynomials and canonical monomial bases**: proves entire real analyticity of
   `MvPolynomial.eval` on `EuclideanSpace ℝ (Fin d)`, restriction linear independence on any
   nonempty open subset $\Omega \subseteq \mathbb{R}^d$, and almost sure unisolvency of random
   samples for arbitrary linearly independent polynomial families
   (`ae_isUnit_vandermondeLike_mvPolynomial`) and for the canonical degree-$\mathrm{deg}$ monomial
   basis (`ae_isUnit_vandermondeLike_monomials`).
2. **Multivariate trigonometric polynomials**: defines the tensor-product trigonometric monomials
   `trigMonomial`, proves entire real analyticity and $L^2([0, 2\pi]^d)$ orthogonality, deduces
   linear independence on every nonempty open subset $\Omega \subseteq \mathbb{R}^d$, and proves
   almost sure unisolvency for trigonometric polynomial interpolation
   (`ae_isUnit_vandermondeLike_trigPolynomial`).
3. **Multivariate rational functions**: proves real analyticity and almost sure unisolvency for
   linearly independent families of rational functions $p_j / q_j$ whose denominators do not
   vanish on $\Omega$ (`ae_isUnit_vandermondeLike_rational`).
4. **Analytic parametric surfaces (`ae_isUnit_vandermondeLike_analyticSurface`)**: proves that
   pushing forward continuous random samples $w_i \in D \subseteq \mathbb{R}^2$ through a
   real-analytic parametrization $\psi : D \to \mathbb{R}^3$ onto $\mathcal{S} = \psi(D)$ produces
   almost surely unisolvent nodes $x_i = \psi(w_i)$ for any linearly independent family of
   trivariate polynomials on $\mathcal{S}$, accompanied by a concrete paraboloid witness
   (`analyticSurface_paraboloid_witness`).

## Main declarations

* `Papers.arxiv_2303_14074.analyticOnNhd_eval_mvPolynomial`: entire real analyticity of
  multivariate polynomial evaluation on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2303_14074.ae_isUnit_vandermondeLike_mvPolynomial`,
  `Papers.arxiv_2303_14074.ae_isUnit_vandermondeLike_monomials`: almost sure unisolvency for
  multivariate polynomials and monomials of total degree $\le \mathrm{deg}$.
* `Papers.arxiv_2303_14074.uniTrig`, `Papers.arxiv_2303_14074.trigMonomial`,
  `Papers.arxiv_2303_14074.ae_isUnit_vandermondeLike_trigPolynomial`: almost sure unisolvency
  for multivariate trigonometric polynomials.
* `Papers.arxiv_2303_14074.ae_isUnit_vandermondeLike_rational`: almost sure unisolvency for
  multivariate rational functions with nonvanishing denominators on $\Omega$.
* `Papers.arxiv_2303_14074.ae_isUnit_vandermondeLike_analyticSurface`: almost sure polynomial
  unisolvency on analytically parametrized surfaces $\mathcal{S} = \psi(D) \subseteq \mathbb{R}^3$.
* `Papers.arxiv_2303_14074.analyticSurface_paraboloid_witness`: intended-domain non-vacuity
  witness on an open paraboloid graph in $\mathbb{R}^3$.

## Source correspondence

`mainAML.tex` (`arXiv:2303.14074v1`):
* Lines 198–202 (polynomial, trigonometric polynomial, and rational function applications):
  `analyticOnNhd_eval_mvPolynomial`, `ae_isUnit_vandermondeLike_mvPolynomial`,
  `ae_isUnit_vandermondeLike_monomials`, `trigMonomial`,
  `ae_isUnit_vandermondeLike_trigPolynomial`, `ae_isUnit_vandermondeLike_rational`.
* Lines 261–278 (`\begin{Corollary}` and surface examples):
  `ae_isUnit_vandermondeLike_analyticSurface`, `analyticSurface_paraboloid_witness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Topology Matrix
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2303_14074

private lemma measurable_of_analyticOnNhd_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : E → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) : Measurable f :=
  (continuousOn_univ.mp hf.continuousOn).measurable

private lemma analyticAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (S : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ S, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y ↦ ∑ i ∈ S, f i y) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using analyticAt_const (v := (0 : ℝ)) (x := x)
  | insert a s ha ih =>
    have hrew : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma analyticAt_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (S : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ S, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y ↦ ∏ i ∈ S, f i y) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using analyticAt_const (v := (1 : ℝ)) (x := x)
  | insert a s ha ih =>
    have hrew : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Multivariate Polynomials and Monomial Bases -/

/-- Every multivariate polynomial `p : MvPolynomial (Fin d) ℝ` defines an entire real-analytic
function on `EuclideanSpace ℝ (Fin d)`. -/
theorem analyticOnNhd_eval_mvPolynomial {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    AnalyticOnNhd ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun i ↦ x i) p)
      Set.univ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro x _
    simpa using analyticAt_const (v := a) (x := x)
  | add p q hp hq =>
    intro x hx
    simpa only [map_add] using (hp x hx).fun_add (hq x hx)
  | mul_X p n hp =>
    intro x hx
    have hproj : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ y n) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) n).analyticAt x
    simpa only [map_mul, MvPolynomial.eval_X] using (hp x hx).fun_mul hproj

/-- Any linearly independent family of multivariate polynomials in `MvPolynomial (Fin d) ℝ`
remains linearly independent as real-valued functions restricted to any nonempty open subset
`Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem linearIndependent_restrict_eval_mvPolynomial {d m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {p : Fin m → MvPolynomial (Fin d) ℝ} (hp : LinearIndependent ℝ p) :
    LinearIndependent ℝ
      (fun j : Fin m ↦ fun x : Ω ↦ MvPolynomial.eval (fun i ↦ x.1 i) (p j)) := by
  rw [Fintype.linearIndependent_iff] at hp ⊢
  intro c hc
  let P : MvPolynomial (Fin d) ℝ := ∑ j : Fin m, c j • p j
  have hP_an : AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun i ↦ x i) P) Set.univ :=
    analyticOnNhd_eval_mvPolynomial P
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have hP_ev :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun i ↦ x i) P) =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [hΩ_open.mem_nhds hx₀] with x hx
    have hcx := congrFun hc ⟨x, hx⟩
    simpa [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcx
  have hP_univ : ∀ x : EuclideanSpace ℝ (Fin d), MvPolynomial.eval (fun i ↦ x i) P = 0 := fun x ↦
    hP_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x₀)
      hP_ev (mem_univ x)
  have hP0 : P = 0 := by
    refine MvPolynomial.funext fun y ↦ ?_
    let x : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm y
    have hxy : (fun i : Fin d ↦ x i) = y := funext fun i ↦ by simp [x]
    simpa [hxy] using hP_univ x
  exact hp c hP0

/-- **Multivariate Polynomial Interpolation**: for any open connected set
$\Omega \subseteq \mathbb{R}^d$ and any sequence $\{p_j\}_{j \ge 0}$ of multivariate polynomials
whose first $m \ge 1$ elements are linearly independent in `MvPolynomial (Fin d) ℝ`, random samples
$X_0, \dots, X_{m-1}$ on $\Omega$ with respect to any probability density $\sigma$ are almost
surely unisolvent. -/
theorem ae_isUnit_vandermondeLike_mvPolynomial {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {p : ℕ → MvPolynomial (Fin d) ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hp : LinearIndependent ℝ (fun j : Fin m ↦ p j.1))
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hindep : iIndepFun X μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ)) :
    ∀ᵐ ω ∂μ₀, (∀ i : Fin m, X i.1 ω ∈ Ω) ∧
      IsUnit (vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          MvPolynomial.eval (fun r ↦ x r) (p j.1))
        (fun i : Fin m ↦ X i.1 ω)) := by
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j x ↦ MvPolynomial.eval (fun r ↦ x r) (p j)
  have hf_meas : ∀ j : ℕ, Measurable (f j) := fun j ↦
    measurable_of_analyticOnNhd_univ (analyticOnNhd_eval_mvPolynomial (p j))
  have hf_indep : IsAEAnalyticIndependent Ω f m :=
    isAEAnalyticIndependent_of_analyticOnNhd hΩ_open hΩ_conn
      (fun j ↦ (analyticOnNhd_eval_mvPolynomial (p j.1)).mono (subset_univ Ω))
      (linearIndependent_restrict_eval_mvPolynomial hΩ_open hΩ_conn.nonempty hp)
  exact ae_isUnit_vandermondeLike (f := f) hΩ_open hf_meas hm hf_indep hX_meas hindep hlaw

/-- **Total-Degree Monomial Interpolation**: on any open connected domain
$\Omega \subseteq \mathbb{R}^d$, random samples of length
$m = \binom{d + \mathrm{deg}}{\mathrm{deg}}$ with respect to any probability density $\sigma$ are
almost surely unisolvent for multivariate polynomials of total degree at most `deg`. -/
theorem ae_isUnit_vandermondeLike_monomials (d deg : ℕ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hindep : iIndepFun X μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ)) :
    let m := Fintype.card (MvPolynomial.PrincipalLattice d deg)
    let e : Fin m ≃ MvPolynomial.PrincipalLattice d deg :=
      (Fintype.equivFin (MvPolynomial.PrincipalLattice d deg)).symm
    ∀ᵐ ω ∂μ₀, (∀ i : Fin m, X i.1 ω ∈ Ω) ∧
      IsUnit (vandermondeLikeMatrix
        (fun j : Fin m ↦ RadialBasis.euclideanMonomial d (e j).1)
        (fun i : Fin m ↦ X i.1 ω)) := by
  intro m e
  have hm : 1 ≤ m := by
    dsimp [m]
    rw [MvPolynomial.card_principalLattice]
    exact Nat.choose_pos (Nat.le_add_left deg d)
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
    if h : j < m then RadialBasis.euclideanMonomial d (e ⟨j, h⟩).1 x else 0
  have hf_meas : ∀ j : ℕ, Measurable (f j) := by
    intro j
    by_cases hj : j < m
    · simp only [f, hj, ↓reduceDIte]
      exact (RadialBasis.contDiff_euclideanMonomial d (e ⟨j, hj⟩).1 0).continuous.measurable
    · simp [f, hj]
  have hf_an : ∀ j : Fin m, AnalyticOnNhd ℝ (f j.1) Ω := by
    intro j x _
    have hfj : f j.1 = RadialBasis.euclideanMonomial d (e j).1 := by
      ext y; simp [f, j.2]
    rw [hfj]
    refine analyticAt_finset_prod Finset.univ fun r _ ↦ ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) r).analyticAt x).pow ((e j).1 r)
  have hf_li : LinearIndependent ℝ (fun j : Fin m ↦ fun x : Ω ↦ f j.1 x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let P : MvPolynomial (Fin d) ℝ :=
      ∑ j : Fin m, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (e j).1) (c j)
    have hP_eval : ∀ x : EuclideanSpace ℝ (Fin d),
        MvPolynomial.eval (fun r ↦ x r) P = ∑ j : Fin m, c j * f j.1 x := by
      intro x
      simp only [P, map_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfj : f j.1 x = RadialBasis.euclideanMonomial d (e j).1 x := by simp [f, j.2]
      rw [hfj, RadialBasis.euclideanMonomial_def]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      exact Finset.prod_congr rfl fun r _ ↦
        congrArg (x r ^ ·) (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (e j).1) r)
    have hP_an : AnalyticOnNhd ℝ
        (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun r ↦ x r) P) Set.univ :=
      analyticOnNhd_eval_mvPolynomial P
    obtain ⟨x₀, hx₀⟩ := hΩ_conn.nonempty
    have hP_ev :
        (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun r ↦ x r) P) =ᶠ[𝓝 x₀] 0 := by
      filter_upwards [hΩ_open.mem_nhds hx₀] with x hx
      rw [hP_eval x]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc ⟨x, hx⟩
    have hP_univ : ∀ x : EuclideanSpace ℝ (Fin d), MvPolynomial.eval (fun r ↦ x r) P = 0 := fun x ↦
      hP_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x₀)
        hP_ev (mem_univ x)
    have hP0 : P = 0 := by
      refine MvPolynomial.funext fun y ↦ ?_
      let x : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm y
      have hxy : (fun r : Fin d ↦ x r) = y := funext fun r ↦ by simp [x]
      simpa [hxy] using hP_univ x
    intro j₀
    have hcoeff : P.coeff (Finsupp.equivFunOnFinite.symm (e j₀).1) = 0 := by rw [hP0]; simp
    rw [MvPolynomial.coeff_sum] at hcoeff
    have hiff : ∀ j : Fin m,
        (Finsupp.equivFunOnFinite.symm (e j).1 = Finsupp.equivFunOnFinite.symm (e j₀).1) ↔
          j = j₀ := fun j ↦ by
      rw [Finsupp.equivFunOnFinite.symm.injective.eq_iff, Subtype.val_injective.eq_iff,
        e.injective.eq_iff]
    simpa [MvPolynomial.coeff_monomial, hiff] using hcoeff
  have hf_indep := isAEAnalyticIndependent_of_analyticOnNhd hΩ_open hΩ_conn hf_an hf_li
  have hmain := ae_isUnit_vandermondeLike (f := f) hΩ_open hf_meas hm hf_indep hX_meas hindep hlaw
  filter_upwards [hmain] with ω hω
  rcases hω with ⟨hω1, hω2⟩
  refine ⟨hω1, ?_⟩
  have hmat : vandermondeLikeMatrix (fun j : Fin m ↦ f j.1) (fun i : Fin m ↦ X i.1 ω) =
      vandermondeLikeMatrix (fun j : Fin m ↦ RadialBasis.euclideanMonomial d (e j).1)
        (fun i : Fin m ↦ X i.1 ω) := by
    ext i j
    simp [f]
  rwa [hmat] at hω2

/-! ### 2. Multivariate Trigonometric Polynomials -/

/-- Univariate trigonometric basis functions on $\mathbb{R}$: `uniTrig 0 t = 1`,
`uniTrig (2 * n + 1) t = cos ((n + 1) * t)`, and `uniTrig (2 * n + 2) t = sin ((n + 1) * t)`. -/
noncomputable def uniTrig : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, t =>
    if Even k then Real.cos (((k / 2 + 1 : ℕ) : ℝ) * t)
    else Real.sin (((k / 2 + 1 : ℕ) : ℝ) * t)

/-- Multivariate tensor-product trigonometric monomial $\prod_{r=0}^{d-1} \phi_{s_r}(x_r)$
indexed by `s : Fin d → ℕ`. -/
noncomputable def trigMonomial {d : ℕ} (s : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ r : Fin d, uniTrig (s r) (x r)

/-- Every univariate trigonometric basis function `uniTrig k` is entire real-analytic on
$\mathbb{R}$. -/
theorem analyticOnNhd_uniTrig (k : ℕ) : AnalyticOnNhd ℝ (uniTrig k) Set.univ := by
  cases k with
  | zero =>
    intro t _
    have h0 : uniTrig 0 = fun _ ↦ (1 : ℝ) := funext fun _ ↦ rfl
    rw [h0]
    exact analyticAt_const
  | succ k =>
    intro t _
    have hsucc : uniTrig (k + 1) = fun s ↦
        if Even k then Real.cos (((k / 2 + 1 : ℕ) : ℝ) * s)
        else Real.sin (((k / 2 + 1 : ℕ) : ℝ) * s) := funext fun _ ↦ rfl
    rw [hsucc]
    split_ifs
    · exact Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id)
    · exact Real.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)

/-- Every multivariate trigonometric monomial `trigMonomial s` is entire real-analytic on
`EuclideanSpace ℝ (Fin d)`. -/
theorem analyticOnNhd_trigMonomial {d : ℕ} (s : Fin d → ℕ) :
    AnalyticOnNhd ℝ (trigMonomial s) Set.univ := by
  intro x _
  refine analyticAt_finset_prod Finset.univ fun r _ ↦ ?_
  have h1 : AnalyticAt ℝ (uniTrig (s r)) ((EuclideanSpace.proj (𝕜 := ℝ) r) x) :=
    analyticOnNhd_uniTrig (s r) (x r) (mem_univ _)
  exact h1.comp ((EuclideanSpace.proj (𝕜 := ℝ) r).analyticAt x)

private lemma intervalIntegral_cos_mul_eq_zero {n : ℕ} (hn : 0 < n) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * t) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ ↦ Real.sin ((n : ℝ) * s) / (n : ℝ)) (Real.cos ((n : ℝ) * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s) (n : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    convert (h1.sin).div_const (n : ℝ) using 1
    field_simp [hn_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have hsin : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * n)
  simp [hsin]

private lemma intervalIntegral_sin_mul_eq_zero {n : ℕ} (hn : 0 < n) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * t) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ ↦ -Real.cos ((n : ℝ) * s) / (n : ℝ)) (Real.sin ((n : ℝ) * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s) (n : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    convert ((h1.cos).neg).div_const (n : ℝ) using 1
    field_simp [hn_ne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have hcos : Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := by
    have harg : (n : ℝ) * (2 * Real.pi) = 0 + (n : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_zero]
  simp [hcos]

private lemma cos_mul_cos (x y : ℝ) :
    Real.cos x * Real.cos y = (Real.cos (x - y) + Real.cos (x + y)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

private lemma cos_mul_sin (x y : ℝ) :
    Real.cos x * Real.sin y = (Real.sin (y + x) + Real.sin (y - x)) / 2 := by
  rw [Real.sin_add, Real.sin_sub]; ring

private lemma sin_mul_sin (x y : ℝ) :
    Real.sin x * Real.sin y = (Real.cos (x - y) - Real.cos (x + y)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

private lemma intervalIntegral_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ S, f i t) = ∑ i ∈ S, ∫ t in a..b, f i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
      have h1 := IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact h1.congr fun t _ ↦ Finset.sum_apply t s f
    have hadd := intervalIntegral.integral_add (f := f x) (g := fun t ↦ ∑ i ∈ s, f i t)
      (hf x (Finset.mem_insert_self x s)) hsum_int
    exact hadd.trans (congrArg _ (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma intervalIntegral_uniTrig_mul (k l : ℕ) :
    (k = l → 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), uniTrig k t * uniTrig l t) ∧
      (k ≠ l → ∫ t in (0 : ℝ)..(2 * Real.pi), uniTrig k t * uniTrig l t = 0) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  cases k with
  | zero =>
    cases l with
    | zero =>
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd rfl h⟩
      change 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) * 1
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, mul_one]
      exact hpi
    | succ l =>
      refine ⟨fun h ↦ absurd h (Nat.zero_ne_add_one l), fun _ ↦ ?_⟩
      simp only [uniTrig]
      split_ifs
      · simpa using intervalIntegral_cos_mul_eq_zero (Nat.succ_pos (l / 2))
      · simpa using intervalIntegral_sin_mul_eq_zero (Nat.succ_pos (l / 2))
  | succ k =>
    cases l with
    | zero =>
      refine ⟨fun h ↦ absurd h (Nat.succ_ne_zero k), fun _ ↦ ?_⟩
      simp only [uniTrig]
      split_ifs
      · simpa using intervalIntegral_cos_mul_eq_zero (Nat.succ_pos (k / 2))
      · simpa using intervalIntegral_sin_mul_eq_zero (Nat.succ_pos (k / 2))
    | succ l =>
      let a : ℕ := k / 2 + 1
      let b : ℕ := l / 2 + 1
      have ha : 0 < a := Nat.succ_pos _
      have hb : 0 < b := Nat.succ_pos _
      simp only [uniTrig]
      split_ifs with hk hl hl
      · by_cases hab : a = b
        · have hkl : k + 1 = l + 1 := by
            rcases hk with ⟨k', rfl⟩; rcases hl with ⟨l', rfl⟩; omega
          refine ⟨fun _ ↦ ?_, fun h ↦ absurd hkl h⟩
          have hid : ∀ t : ℝ, Real.cos ((a : ℝ) * t) * Real.cos ((b : ℝ) * t) =
              (1 + Real.cos (((2 * a : ℕ) : ℝ) * t)) / 2 := fun t ↦ by
            rw [hab, ← sq, Real.cos_sq, Nat.cast_mul, Nat.cast_ofNat]
            ring_nf
          rw [intervalIntegral.integral_congr fun t _ ↦ hid t]
          rw [intervalIntegral.integral_div,
            intervalIntegral.integral_add
              (intervalIntegrable_const (c := (1 : ℝ)))
              (Continuous.intervalIntegrable
                (u := fun t : ℝ ↦ Real.cos (((2 * a : ℕ) : ℝ) * t)) (by fun_prop) _ _),
            intervalIntegral_cos_mul_eq_zero (by omega : 0 < 2 * a), add_zero,
            intervalIntegral.integral_const]
          simp only [sub_zero, smul_eq_mul, mul_one]
          positivity
        · have hkl : k + 1 ≠ l + 1 := fun h ↦ hab (by omega)
          refine ⟨fun h ↦ absurd h hkl, fun _ ↦ ?_⟩
          let d1 : ℕ := if a ≤ b then b - a else a - b
          have hd1 : 0 < d1 := by dsimp [d1]; split_ifs <;> omega
          have hid : ∀ t : ℝ, Real.cos ((a : ℝ) * t) * Real.cos ((b : ℝ) * t) =
              (Real.cos ((d1 : ℝ) * t) + Real.cos (((a + b : ℕ) : ℝ) * t)) / 2 := fun t ↦ by
            rw [cos_mul_cos]
            have hdiff : Real.cos ((a : ℝ) * t - (b : ℝ) * t) = Real.cos ((d1 : ℝ) * t) := by
              dsimp [d1]
              split_ifs with hle
              · rw [← Real.cos_neg, Nat.cast_sub hle]; dsimp [a, b]; ring_nf
              · rw [Nat.cast_sub (Nat.le_of_not_ge hle)]; dsimp [a, b]; ring_nf
            rw [hdiff]
            congr 1; congr 1; congr 1; push_cast; ring
          rw [intervalIntegral.integral_congr fun t _ ↦ hid t]
          have h1 :
              IntervalIntegrable (fun t : ℝ ↦ Real.cos ((d1 : ℝ) * t)) volume 0 (2 * Real.pi) :=
            Continuous.intervalIntegrable (u := fun t : ℝ ↦ Real.cos ((d1 : ℝ) * t))
              (by fun_prop) _ _
          have h2 :
              IntervalIntegrable (fun t : ℝ ↦ Real.cos (((a + b : ℕ) : ℝ) * t))
                volume 0 (2 * Real.pi) :=
            Continuous.intervalIntegrable (u := fun t : ℝ ↦ Real.cos (((a + b : ℕ) : ℝ) * t))
              (by fun_prop) _ _
          rw [intervalIntegral.integral_div, intervalIntegral.integral_add h1 h2,
            intervalIntegral_cos_mul_eq_zero hd1, intervalIntegral_cos_mul_eq_zero (by omega)]
          norm_num
      · have hkl : k + 1 ≠ l + 1 := by
          rcases hk with ⟨k', rfl⟩; rw [Nat.not_even_iff_odd] at hl; rcases hl with ⟨l', rfl⟩; omega
        refine ⟨fun h ↦ absurd h hkl, fun _ ↦ ?_⟩
        by_cases hab : a = b
        · have hid : ∀ t : ℝ, Real.cos ((a : ℝ) * t) * Real.sin ((b : ℝ) * t) =
              Real.sin (((2 * a : ℕ) : ℝ) * t) / 2 := fun t ↦ by
            rw [hab, Nat.cast_mul, Nat.cast_ofNat,
              show (2 : ℝ) * (b : ℝ) * t = 2 * ((b : ℝ) * t) by ring, Real.sin_two_mul]
            ring
          rw [intervalIntegral.integral_congr fun t _ ↦ hid t]
          rw [intervalIntegral.integral_div, intervalIntegral_sin_mul_eq_zero (by omega)]
          norm_num
        · let d1 : ℕ := if a ≤ b then b - a else a - b
          have hd1 : 0 < d1 := by dsimp [d1]; split_ifs <;> omega
          have hid : ∀ t : ℝ, Real.cos ((a : ℝ) * t) * Real.sin ((b : ℝ) * t) =
              (Real.sin (((a + b : ℕ) : ℝ) * t) +
                (if a ≤ b then Real.sin ((d1 : ℝ) * t) else -Real.sin ((d1 : ℝ) * t))) / 2 :=
              fun t ↦ by
            rw [cos_mul_sin]
            have hdiff : Real.sin ((b : ℝ) * t - (a : ℝ) * t) =
                if a ≤ b then Real.sin ((d1 : ℝ) * t) else -Real.sin ((d1 : ℝ) * t) := by
              dsimp [d1]
              split_ifs with hle
              · rw [Nat.cast_sub hle]; dsimp [a, b]; ring_nf
              · rw [Nat.cast_sub (Nat.le_of_not_ge hle), ← Real.sin_neg]; dsimp [a, b]; ring_nf
            rw [hdiff]
            congr 1; congr 1; congr 1; push_cast; ring
          rw [intervalIntegral.integral_congr fun t _ ↦ hid t]
          have h1 :
              IntervalIntegrable (fun t : ℝ ↦ Real.sin (((a + b : ℕ) : ℝ) * t))
                volume 0 (2 * Real.pi) :=
            Continuous.intervalIntegrable (u := fun t : ℝ ↦ Real.sin (((a + b : ℕ) : ℝ) * t))
              (by fun_prop) _ _
          have h2 : IntervalIntegrable
              (fun t : ℝ ↦ if a ≤ b then Real.sin ((d1 : ℝ) * t) else -Real.sin ((d1 : ℝ) * t))
              volume 0 (2 * Real.pi) := by
            split_ifs
            · exact Continuous.intervalIntegrable (u := fun t : ℝ ↦ Real.sin ((d1 : ℝ) * t))
                (by fun_prop) _ _
            · exact Continuous.intervalIntegrable (u := fun t : ℝ ↦ -Real.sin ((d1 : ℝ) * t))
                (by fun_prop) _ _
          rw [intervalIntegral.integral_div, intervalIntegral.integral_add h1 h2,
            intervalIntegral_sin_mul_eq_zero (by omega)]
          split_ifs
          · rw [intervalIntegral_sin_mul_eq_zero hd1]; norm_num
          · rw [intervalIntegral.integral_neg, intervalIntegral_sin_mul_eq_zero hd1]; norm_num
      · have hkl : k + 1 ≠ l + 1 := by
          rw [Nat.not_even_iff_odd] at hk; rcases hk with ⟨k', rfl⟩; rcases hl with ⟨l', rfl⟩; omega
        refine ⟨fun h ↦ absurd h hkl, fun _ ↦ ?_⟩
        by_cases hab : a = b
        · have hid : ∀ t : ℝ, Real.sin ((a : ℝ) * t) * Real.cos ((b : ℝ) * t) =
              Real.sin (((2 * a : ℕ) : ℝ) * t) / 2 := fun t ↦ by
            rw [hab, Nat.cast_mul, Nat.cast_ofNat,
              show (2 : ℝ) * (b : ℝ) * t = 2 * ((b : ℝ) * t) by ring, Real.sin_two_mul]
            ring
          rw [intervalIntegral.integral_congr fun t _ ↦ hid t]
          rw [intervalIntegral.integral_div, intervalIntegral_sin_mul_eq_zero (by omega)]
          norm_num
        · let d1 : ℕ := if a ≤ b then b - a else a - b
          have hd1 : 0 < d1 := by dsimp [d1]; split_ifs <;> omega
          have hid : ∀ t : ℝ, Real.sin ((a : ℝ) * t) * Real.cos ((b : ℝ) * t) =
              (Real.sin (((a + b : ℕ) : ℝ) * t) +
                (if b ≤ a then Real.sin ((d1 : ℝ) * t) else -Real.sin ((d1 : ℝ) * t))) / 2 :=
              fun t ↦ by
            rw [mul_comm, cos_mul_sin]
            have hdiff : Real.sin ((a : ℝ) * t - (b : ℝ) * t) =
                if b ≤ a then Real.sin ((d1 : ℝ) * t) else -Real.sin ((d1 : ℝ) * t) := by
              dsimp [d1]
              split_ifs with hle hle' hle'
              · omega
              · rw [Nat.cast_sub hle]; dsimp [a, b]; ring_nf
              · rw [Nat.cast_sub hle', ← Real.sin_neg]; dsimp [a, b]; ring_nf
              · omega
            rw [hdiff]
            congr 1; congr 1; congr 1; push_cast; ring
          rw [intervalIntegral.integral_congr fun t _ ↦ hid t]
          have h1 :
              IntervalIntegrable (fun t : ℝ ↦ Real.sin (((a + b : ℕ) : ℝ) * t))
                volume 0 (2 * Real.pi) :=
            Continuous.intervalIntegrable (u := fun t : ℝ ↦ Real.sin (((a + b : ℕ) : ℝ) * t))
              (by fun_prop) _ _
          have h2 : IntervalIntegrable
              (fun t : ℝ ↦ if b ≤ a then Real.sin ((d1 : ℝ) * t) else -Real.sin ((d1 : ℝ) * t))
              volume 0 (2 * Real.pi) := by
            split_ifs
            · exact Continuous.intervalIntegrable (u := fun t : ℝ ↦ Real.sin ((d1 : ℝ) * t))
                (by fun_prop) _ _
            · exact Continuous.intervalIntegrable (u := fun t : ℝ ↦ -Real.sin ((d1 : ℝ) * t))
                (by fun_prop) _ _
          rw [intervalIntegral.integral_div, intervalIntegral.integral_add h1 h2,
            intervalIntegral_sin_mul_eq_zero (by omega)]
          split_ifs
          · rw [intervalIntegral_sin_mul_eq_zero hd1]; norm_num
          · rw [intervalIntegral.integral_neg, intervalIntegral_sin_mul_eq_zero hd1]; norm_num
      · by_cases hab : a = b
        · have hkl : k + 1 = l + 1 := by
            rw [Nat.not_even_iff_odd] at hk hl
            rcases hk with ⟨k', rfl⟩; rcases hl with ⟨l', rfl⟩; omega
          refine ⟨fun _ ↦ ?_, fun h ↦ absurd hkl h⟩
          have hid : ∀ t : ℝ, Real.sin ((a : ℝ) * t) * Real.sin ((b : ℝ) * t) =
              (1 - Real.cos (((2 * a : ℕ) : ℝ) * t)) / 2 := fun t ↦ by
            rw [hab, ← sq, Real.sin_sq, Real.cos_sq, Nat.cast_mul, Nat.cast_ofNat]
            ring_nf
          rw [intervalIntegral.integral_congr fun t _ ↦ hid t]
          rw [intervalIntegral.integral_div,
            intervalIntegral.integral_sub
              (intervalIntegrable_const (c := (1 : ℝ)))
              (Continuous.intervalIntegrable
                (u := fun t : ℝ ↦ Real.cos (((2 * a : ℕ) : ℝ) * t)) (by fun_prop) _ _),
            intervalIntegral_cos_mul_eq_zero (by omega : 0 < 2 * a), sub_zero,
            intervalIntegral.integral_const]
          simp only [sub_zero, smul_eq_mul, mul_one]
          positivity
        · have hkl : k + 1 ≠ l + 1 := fun h ↦ hab (by omega)
          refine ⟨fun h ↦ absurd h hkl, fun _ ↦ ?_⟩
          let d1 : ℕ := if a ≤ b then b - a else a - b
          have hd1 : 0 < d1 := by dsimp [d1]; split_ifs <;> omega
          have hid : ∀ t : ℝ, Real.sin ((a : ℝ) * t) * Real.sin ((b : ℝ) * t) =
              (Real.cos ((d1 : ℝ) * t) - Real.cos (((a + b : ℕ) : ℝ) * t)) / 2 := fun t ↦ by
            rw [sin_mul_sin]
            have hdiff : Real.cos ((a : ℝ) * t - (b : ℝ) * t) = Real.cos ((d1 : ℝ) * t) := by
              dsimp [d1]
              split_ifs with hle
              · rw [← Real.cos_neg, Nat.cast_sub hle]; dsimp [a, b]; ring_nf
              · rw [Nat.cast_sub (Nat.le_of_not_ge hle)]; dsimp [a, b]; ring_nf
            rw [hdiff]
            congr 1; congr 1; congr 1; push_cast; ring
          rw [intervalIntegral.integral_congr fun t _ ↦ hid t]
          have h1 :
              IntervalIntegrable (fun t : ℝ ↦ Real.cos ((d1 : ℝ) * t)) volume 0 (2 * Real.pi) :=
            Continuous.intervalIntegrable (u := fun t : ℝ ↦ Real.cos ((d1 : ℝ) * t))
              (by fun_prop) _ _
          have h2 :
              IntervalIntegrable (fun t : ℝ ↦ Real.cos (((a + b : ℕ) : ℝ) * t))
                volume 0 (2 * Real.pi) :=
            Continuous.intervalIntegrable (u := fun t : ℝ ↦ Real.cos (((a + b : ℕ) : ℝ) * t))
              (by fun_prop) _ _
          rw [intervalIntegral.integral_div, intervalIntegral.integral_sub h1 h2,
            intervalIntegral_cos_mul_eq_zero hd1, intervalIntegral_cos_mul_eq_zero (by omega)]
          norm_num

private lemma linearIndependent_uniTrig : LinearIndependent ℝ uniTrig := by
  rw [linearIndependent_iff']
  intro S c hc l hl
  have hprod : ∫ t in (0 : ℝ)..(2 * Real.pi),
      (∑ k ∈ S, c k * uniTrig k t) * uniTrig l t = 0 := by
    have hzero : ∀ t : ℝ, (∑ k ∈ S, c k * uniTrig k t) * uniTrig l t = 0 := fun t ↦ by
      have hct := congrFun hc t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hct
      simp [hct]
    simp_rw [hzero]
    simp
  have hsum_int :
      (∫ t in (0 : ℝ)..(2 * Real.pi), (∑ k ∈ S, c k * uniTrig k t) * uniTrig l t) =
        ∑ k ∈ S, c k * ∫ t in (0 : ℝ)..(2 * Real.pi), uniTrig k t * uniTrig l t := by
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    · intro k _
      have hk := continuousOn_univ.mp (analyticOnNhd_uniTrig k).continuousOn
      have hl' := continuousOn_univ.mp (analyticOnNhd_uniTrig l).continuousOn
      exact ((continuous_const.mul hk).mul hl').intervalIntegrable _ _
  rw [hsum_int, Finset.sum_eq_single l] at hprod
  · exact (mul_eq_zero.mp hprod).resolve_right ((intervalIntegral_uniTrig_mul l l).1 rfl).ne'
  · intro k _ hkl
    rw [(intervalIntegral_uniTrig_mul k l).2 hkl, mul_zero]
  · intro hnot
    exact absurd hl hnot

private lemma linearIndependent_trigMonomial_pi :
    ∀ {d : ℕ}, LinearIndependent ℝ
      (fun s : Fin d → ℕ ↦ fun x : Fin d → ℝ ↦ ∏ r : Fin d, uniTrig (s r) (x r))
  | 0 => by
    rw [linearIndependent_iff']
    intro S c hc s hs
    have h0 := congrFun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, Pi.zero_apply] at h0
    have hS : S = {s} := by
      ext t
      simp [Subsingleton.elim t s, hs]
    simpa [hS] using h0
  | d + 1 => by
    rw [linearIndependent_iff']
    intro S c hc s hs
    let K : Finset ℕ := S.image (fun t : Fin (d + 1) → ℕ ↦ t 0)
    let g : ℕ → (Fin d → ℝ) → ℝ := fun k y ↦
      ∑ t ∈ S.filter (fun t ↦ t 0 = k),
        c t * ∏ r : Fin d, uniTrig (t r.succ) (y r)
    have hg_zero : ∀ y : Fin d → ℝ, ∀ k ∈ K, g k y = 0 := by
      intro y
      have h1d : ∑ k ∈ K, g k y • uniTrig k = 0 := by
        ext u
        have hcu := congrFun hc (Fin.cons u y)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcu ⊢
        have hpart :
            (∑ t ∈ S, c t * ∏ r : Fin (d + 1), uniTrig (t r) ((Fin.cons u y : Fin (d + 1) → ℝ) r)) =
              ∑ k ∈ K, g k y * uniTrig k u := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : Fin (d + 1) → ℕ ↦ t 0) (t := K)
            (fun t ht ↦ Finset.mem_image_of_mem _ ht)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [g]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Fin.prod_univ_succ, (Finset.mem_filter.mp ht).2]
          simp only [Fin.cons_zero, Fin.cons_succ]
          ring
        rw [← hpart]
        exact hcu
      intro k hk
      have h1d_att : ∑ a ∈ K.attach, g a.1 y • uniTrig a.1 = 0 := by
        rw [Finset.sum_attach K (fun m ↦ g m y • uniTrig m)]
        exact h1d
      exact Fintype.linearIndependent_iff.mp (linearIndependent_uniTrig.comp
        (fun a : K ↦ a.1) Subtype.val_injective) (fun a : K ↦ g a.1 y) h1d_att ⟨k, hk⟩
    let S' : Finset (Fin d → ℕ) :=
      (S.filter (fun t ↦ t 0 = s 0)).image (fun t : Fin (d + 1) → ℕ ↦ fun r : Fin d ↦ t r.succ)
    let c' : (Fin d → ℕ) → ℝ := fun u ↦ c (Fin.cons (s 0) u)
    have hbij : ∀ t ∈ S.filter (fun t ↦ t 0 = s 0),
        Fin.cons (s 0) (fun r : Fin d ↦ t r.succ) = t := fun t ht ↦ by
      ext r
      refine Fin.cases ?_ (fun _ ↦ rfl) r
      exact (Finset.mem_filter.mp ht).2.symm
    have hc' : ∑ u ∈ S', c' u • (fun y : Fin d → ℝ ↦ ∏ r : Fin d, uniTrig (u r) (y r)) = 0 := by
      ext y
      have hgy := hg_zero y (s 0) (Finset.mem_image_of_mem _ hs)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hgy]
      dsimp only [g, S', c']
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [hbij t ht]
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [← hbij t₁ ht₁, ← hbij t₂ ht₂]
        congr 1
    have hs'_mem : (fun r : Fin d ↦ s r.succ) ∈ S' :=
      Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, rfl⟩, rfl⟩
    have hres := linearIndependent_iff'.mp (linearIndependent_trigMonomial_pi (d := d))
      S' c' hc' (fun r : Fin d ↦ s r.succ) hs'_mem
    dsimp only [c'] at hres
    have hs_cons : Fin.cons (s 0) (fun r : Fin d ↦ s r.succ) = s := by
      ext r; refine Fin.cases rfl (fun _ ↦ rfl) r
    rwa [hs_cons] at hres

/-- Any family of distinct multivariate trigonometric monomials `trigMonomial (s j)` is linearly
independent on every nonempty open subset `Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem linearIndependent_restrict_trigMonomial {d m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {s : Fin m → (Fin d → ℕ)} (hs : Function.Injective s) :
    LinearIndependent ℝ (fun j : Fin m ↦ fun x : Ω ↦ trigMonomial (s j) x.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ j : Fin m, c j * trigMonomial (s j) x
  have hg_an : AnalyticOnNhd ℝ g Set.univ := fun x _ ↦
    analyticAt_finset_sum Finset.univ fun j _ ↦
      analyticAt_const.fun_mul (analyticOnNhd_trigMonomial (s j) x (mem_univ x))
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have hg_ev : g =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [hΩ_open.mem_nhds hx₀] with x hx
    simpa [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc ⟨x, hx⟩
  have hg_univ : ∀ x : EuclideanSpace ℝ (Fin d), g x = 0 := fun x ↦
    hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x₀)
      hg_ev (mem_univ x)
  have hpi :
      ∑ j : Fin m, c j • (fun y : Fin d → ℝ ↦ ∏ r : Fin d, uniTrig (s j r) (y r)) = 0 := by
    ext y
    let x : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm y
    have hxy : ∀ r : Fin d, x r = y r := fun r ↦ by simp [x]
    simpa [g, trigMonomial, hxy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hg_univ x
  exact Fintype.linearIndependent_iff.mp
    (linearIndependent_trigMonomial_pi.comp s hs) c hpi

/-- **Multivariate Trigonometric Polynomial Interpolation**: for any open connected set
$\Omega \subseteq \mathbb{R}^d$ and any injective sequence $\{s_j\}_{j \ge 0}$ of frequency
multi-indices, random samples $X_0, \dots, X_{m-1}$ on $\Omega$ with respect to any probability
density $\sigma$ are almost surely unisolvent for `trigMonomial (s j)`. -/
theorem ae_isUnit_vandermondeLike_trigPolynomial {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {s : ℕ → (Fin d → ℕ)} (hs : Function.Injective s) {m : ℕ} (hm : 1 ≤ m)
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hindep : iIndepFun X μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ)) :
    ∀ᵐ ω ∂μ₀, (∀ i : Fin m, X i.1 ω ∈ Ω) ∧
      IsUnit (vandermondeLikeMatrix (fun j : Fin m ↦ trigMonomial (s j.1))
        (fun i : Fin m ↦ X i.1 ω)) := by
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun j ↦ trigMonomial (s j)
  have hf_meas : ∀ j : ℕ, Measurable (f j) := fun j ↦
    measurable_of_analyticOnNhd_univ (analyticOnNhd_trigMonomial (s j))
  let s' : Fin m → (Fin d → ℕ) := fun j ↦ s j.1
  have hs' : Function.Injective s' := hs.comp Fin.val_injective
  have hli := linearIndependent_restrict_trigMonomial hΩ_open hΩ_conn.nonempty hs'
  have hf_indep := isAEAnalyticIndependent_of_analyticOnNhd (f := f) hΩ_open hΩ_conn
    (fun j ↦ (analyticOnNhd_trigMonomial (s j.1)).mono (subset_univ Ω)) hli
  exact ae_isUnit_vandermondeLike (f := f) hΩ_open hf_meas hm hf_indep hX_meas hindep hlaw

/-! ### 3. Multivariate Rational Functions with Nonvanishing Denominators -/

/-- **Multivariate Rational Function Interpolation**: for any open connected set
$\Omega \subseteq \mathbb{R}^d$ and sequences $\{p_j\}, \{q_j\}$ of multivariate polynomials whose
denominators $q_j$ do not vanish on $\Omega$ and whose quotients $p_j / q_j$ are linearly
independent on $\Omega$, random samples $X_0, \dots, X_{m-1}$ on $\Omega$ with respect to any
probability density $\sigma$ are almost surely unisolvent. -/
theorem ae_isUnit_vandermondeLike_rational {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {p q : ℕ → MvPolynomial (Fin d) ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hq_ne : ∀ j : Fin m, ∀ x ∈ Ω, MvPolynomial.eval (fun r ↦ x r) (q j.1) ≠ 0)
    (hr_li : LinearIndependent ℝ
      (fun j : Fin m ↦ fun x : Ω ↦
        MvPolynomial.eval (fun r ↦ x.1 r) (p j.1) / MvPolynomial.eval (fun r ↦ x.1 r) (q j.1)))
    {σ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hindep : iIndepFun X μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (X i) = volume.withDensity (Ω.indicator σ)) :
    ∀ᵐ ω ∂μ₀, (∀ i : Fin m, X i.1 ω ∈ Ω) ∧
      IsUnit (vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin d) ↦
          MvPolynomial.eval (fun r ↦ x r) (p j.1) / MvPolynomial.eval (fun r ↦ x r) (q j.1))
        (fun i : Fin m ↦ X i.1 ω)) := by
  let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
    MvPolynomial.eval (fun r ↦ x r) (p j) / MvPolynomial.eval (fun r ↦ x r) (q j)
  have hf_meas : ∀ j : ℕ, Measurable (f j) := fun j ↦
    (measurable_of_analyticOnNhd_univ (analyticOnNhd_eval_mvPolynomial (p j))).div
      (measurable_of_analyticOnNhd_univ (analyticOnNhd_eval_mvPolynomial (q j)))
  have hf_an : ∀ j : Fin m, AnalyticOnNhd ℝ (f j.1) Ω := fun j x hx ↦
    (analyticOnNhd_eval_mvPolynomial (p j.1) x (mem_univ x)).div
      (analyticOnNhd_eval_mvPolynomial (q j.1) x (mem_univ x)) (hq_ne j x hx)
  have hf_indep := isAEAnalyticIndependent_of_analyticOnNhd (f := f) hΩ_open hΩ_conn hf_an hr_li
  exact ae_isUnit_vandermondeLike (f := f) hΩ_open hf_meas hm hf_indep hX_meas hindep hlaw

/-! ### 4. Polynomial Interpolation on Analytically Parametrized Surfaces -/

/-- **Analytic Parametric Surface Corollary**: Let $D \subseteq \mathbb{R}^2$ be open and
connected, $\psi : D \to \mathbb{R}^3$ a real-analytic parametrization with image
$\mathcal{S} = \psi(D)$, and $\{p_j\}_{j \ge 0}$ a sequence of trivariate polynomials whose
first $m \ge 1$ elements are linearly independent on $\mathcal{S}$. If $\{W_i\}_{i \ge 0}$ is an
i.i.d. sequence of random points in $D$ distributed with respect to any probability density
$\sigma$, then the pushed-forward nodes $x_i = \psi(W_i) \in \mathcal{S}$ ($0 \le i < m$) are
almost surely unisolvent for $\mathrm{span}(p_0, \dots, p_{m-1})$. -/
theorem ae_isUnit_vandermondeLike_analyticSurface {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hψ_meas : Measurable ψ) (hψ_an : AnalyticOnNhd ℝ ψ D)
    {p : ℕ → MvPolynomial (Fin 3) ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hp_li : LinearIndependent ℝ
      (fun j : Fin m ↦ fun x : (ψ '' D) ↦ MvPolynomial.eval (fun r ↦ x.1 r) (p j.1)))
    {σ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    {W : ℕ → Ω₀ → EuclideanSpace ℝ (Fin 2)} (hW_meas : ∀ i : ℕ, Measurable (W i))
    (hindep : iIndepFun W μ₀)
    (hlaw : ∀ i : ℕ, μ₀.map (W i) = volume.withDensity (D.indicator σ)) :
    ∀ᵐ ω ∂μ₀, (∀ i : Fin m, ψ (W i.1 ω) ∈ ψ '' D) ∧
      IsUnit (vandermondeLikeMatrix
        (fun j : Fin m ↦ fun x : EuclideanSpace ℝ (Fin 3) ↦
          MvPolynomial.eval (fun r ↦ x r) (p j.1))
        (fun i : Fin m ↦ ψ (W i.1 ω))) := by
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun j w ↦ MvPolynomial.eval (fun r ↦ ψ w r) (p j)
  have hf_meas : ∀ j : ℕ, Measurable (f j) := fun j ↦
    (measurable_of_analyticOnNhd_univ (analyticOnNhd_eval_mvPolynomial (p j))).comp hψ_meas
  have hf_an : ∀ j : Fin m, AnalyticOnNhd ℝ (f j.1) D := fun j w hw ↦
    (analyticOnNhd_eval_mvPolynomial (p j.1) (ψ w) (mem_univ _)).comp (hψ_an w hw)
  have hf_li : LinearIndependent ℝ (fun j : Fin m ↦ fun w : D ↦ f j.1 w.1) := by
    rw [Fintype.linearIndependent_iff] at hp_li ⊢
    intro c hc
    refine hp_li c ?_
    ext ⟨x, w, hwD, rfl⟩
    simpa [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc ⟨w, hwD⟩
  have hf_indep := isAEAnalyticIndependent_of_analyticOnNhd (f := f) hD_open hD_conn hf_an hf_li
  have hmain := ae_isUnit_vandermondeLike (f := f) hD_open hf_meas hm hf_indep hW_meas hindep hlaw
  filter_upwards [hmain] with ω hω
  rcases hω with ⟨hω1, hω2⟩
  exact ⟨fun i ↦ mem_image_of_mem ψ (hω1 i), hω2⟩

/-- **Intended-domain non-vacuity witness for parametric surface interpolation**: the open unit
square $D = (-1, 1)^2 \subseteq \mathbb{R}^2$, the real-analytic paraboloid chart
$\psi(u, v) = (u, v, u^2 + v^2)$, and the three linear polynomials $1, X_0, X_1$ satisfy all
geometric and linear-independence hypotheses of `ae_isUnit_vandermondeLike_analyticSurface`. -/
theorem analyticSurface_paraboloid_witness :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := {w | |w 0| < 1 ∧ |w 1| < 1}
    let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
      fun w ↦ !₂[w 0, w 1, (w 0) ^ 2 + (w 1) ^ 2]
    let p : Fin 3 → MvPolynomial (Fin 3) ℝ :=
      ![1, MvPolynomial.X 0, MvPolynomial.X 1]
    IsOpen D ∧ IsConnected D ∧ AnalyticOnNhd ℝ ψ D ∧
      LinearIndependent ℝ
        (fun j : Fin 3 ↦ fun x : (ψ '' D) ↦ MvPolynomial.eval (fun r ↦ x.1 r) (p j)) := by
  intro D ψ p
  have hD_open : IsOpen D :=
    (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
      continuous_const).inter
      (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
        continuous_const)
  have hD_conv : Convex ℝ D := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨?_, ?_⟩
    · have ha1 : a * |w₁ 0| ≤ a * 1 := mul_le_mul_of_nonneg_left hw₁.1.le ha
      have hb1 : b * |w₂ 0| ≤ b * 1 := mul_le_mul_of_nonneg_left hw₂.1.le hb
      have hlt : a * |w₁ 0| + b * |w₂ 0| < a * 1 + b * 1 := by
        by_cases ha0 : a = 0
        · have hb_eq : b = 1 := by linarith
          rw [ha0, hb_eq]
          simpa using hw₂.1
        · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          linarith [mul_lt_mul_of_pos_left hw₁.1 hapos]
      calc |a * w₁ 0 + b * w₂ 0| ≤ |a * w₁ 0| + |b * w₂ 0| := abs_add_le _ _
        _ = a * |w₁ 0| + b * |w₂ 0| := by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * 1 + b * 1 := hlt
        _ = 1 := by linarith
    · have hb_lt : a * |w₁ 1| + b * |w₂ 1| < a * 1 + b * 1 := by
        by_cases ha0 : a = 0
        · have hb_eq : b = 1 := by linarith
          rw [ha0, hb_eq]
          simpa using hw₂.2
        · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hb1 : b * |w₂ 1| ≤ b * 1 := mul_le_mul_of_nonneg_left hw₂.2.le hb
          linarith [mul_lt_mul_of_pos_left hw₁.2 hapos]
      calc |a * w₁ 1 + b * w₂ 1| ≤ |a * w₁ 1| + |b * w₂ 1| := abs_add_le _ _
        _ = a * |w₁ 1| + b * |w₂ 1| := by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * 1 + b * 1 := hb_lt
        _ = 1 := by linarith
  have hD_conn : IsConnected D := ⟨⟨0, by simp [D]⟩, hD_conv.isPreconnected⟩
  have hψ_eq : ψ = fun w : EuclideanSpace ℝ (Fin 2) ↦
      (w 0) • EuclideanSpace.single 0 (1 : ℝ) +
      (w 1) • EuclideanSpace.single 1 (1 : ℝ) +
      ((w 0) ^ 2 + (w 1) ^ 2) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext w r
    fin_cases r <;> simp [ψ]
  have hψ_an : AnalyticOnNhd ℝ ψ D := by
    rw [hψ_eq]
    intro w _
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).analyticAt w
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).analyticAt w
    exact ((hp0.smul analyticAt_const).fun_add (hp1.smul analyticAt_const)).fun_add
      (((hp0.pow 2).fun_add (hp1.pow 2)).smul analyticAt_const)
  refine ⟨hD_open, hD_conn, hψ_an, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have eval_at (u v : ℝ) (hu : |u| < 1) (hv : |v| < 1) :
      c 0 + c 1 * u + c 2 * v = 0 := by
    let w : EuclideanSpace ℝ (Fin 2) := !₂[u, v]
    have hwD : w ∈ D := by simp [D, w, hu, hv]
    have h0 := congrFun hc ⟨ψ w, mem_image_of_mem ψ hwD⟩
    simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      p, ψ, w, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, MvPolynomial.eval_X] at h0
    have h2 : (![1, MvPolynomial.X 0, MvPolynomial.X 1] : Fin 3 → MvPolynomial (Fin 3) ℝ) 2 =
        MvPolynomial.X 1 := rfl
    rw [h2] at h0
    simp only [MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    linarith
  have hc0 : c 0 = 0 := by simpa using eval_at 0 0 (by norm_num) (by norm_num)
  have hc1 : c 1 = 0 := by
    have h := eval_at (1 / 2) 0 (by norm_num) (by norm_num)
    linarith
  have hc2 : c 2 = 0 := by
    have h := eval_at 0 (1 / 2) (by norm_num) (by norm_num)
    linarith
  intro j
  fin_cases j <;> simp [hc0, hc1, hc2]

end Papers.arxiv_2303_14074
