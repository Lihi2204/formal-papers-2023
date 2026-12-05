module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Samuel C. Crew, S.
   Jonathan Chapman, "Exponential Asymptotics using Numerical Rational Approximation in Linear
   Differential Equations", arXiv:2312.07773, https://arxiv.org/abs/2312.07773, DOI:
   https://doi.org/10.1017/S1446181124000038. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Barycentric.Loewner
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Papers.arxiv_2312_07773.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Contour.PolarPart.PartialFraction

/-!
# AAA Rational Approximation and Stokes Phenomenon for Rational Forcing

Formalization of the AAA / Loewner rational approximation properties (`\eqref{e:intro_aaa}`,
`\eqref{e.LOapp}`, `\eqref{e.AAA}`), closed-form asymptotic series coefficients
(`\eqref{e.AAAu0}`, `\eqref{e.uhatn}`), exact truncated remainder ODE (`\eqref{eq.AAAode}`), and
simple-pole Stokes-curve analysis (`\eqref{eq.RNapp}`, `\eqref{e.AAAuexp}`) from Sections 1.1 and
3 of Lustri, Crew, and Chapman (`arXiv:2312.07773`).

## Main declarations

* `Papers.arxiv_2312_07773.aaa_loewner_residual_eq`,
  `Papers.arxiv_2312_07773.exists_aaa_unit_weights`,
  `Papers.arxiv_2312_07773.exists_aaa_greedy_support`,
  `Papers.arxiv_2312_07773.exists_aaa_greedy_nonlinear_support`,
  `Papers.arxiv_2312_07773.aaa_barycentric_eq_partialFraction`,
  `Papers.arxiv_2312_07773.aaa_poleResidue_eq_barycentricNum_div_deriv`: discrete $\ell^2$
  Loewner residual identity, unit-norm least-squares weight existence, greedy residual maximizer
  existence, strictly proper simple-pole partial-fraction representation, and off-node residue
  formula matching `NumericalAnalysis.circleIntegral_barycentricQuot_of_simpleZero`.
* `Papers.arxiv_2312_07773.rationalSeriesTerm_eq_formula`,
  `Papers.arxiv_2312_07773.rational_remainder_ode`: closed-form asymptotic series terms
  $\hat{u}_n(z) = (-1)^n \sum_r a_r (2n)! / (z - p_r)^{2n+1}$ and exact truncated remainder ODE
  $\epsilon^2 \hat{R}''(z) + \hat{R}(z) = \epsilon^{2N} \hat{u}_N(z)$.
* `Papers.arxiv_2312_07773.remainder_ode_stokesMultiplier`,
  `Papers.arxiv_2312_07773.rational_polar_stokes_ode`,
  `Papers.arxiv_2312_07773.rational_stokes_curve_iff`,
  `Papers.arxiv_2312_07773.tendsto_factorial_two_mul_stirling`,
  `Papers.arxiv_2312_07773.tendsto_polar_stokes_inner_gaussian`,
  `Papers.arxiv_2312_07773.gaussian_jump_integral`,
  `Papers.arxiv_2312_07773.rationalPoleJump_eq_gaussian_integral`,
  `Papers.arxiv_2312_07773.norm_rationalPoleJump`,
  `Papers.arxiv_2312_07773.abs_rationalExpContribution_le`,
  `Papers.arxiv_2312_07773.norm_rationalPoleJump_anti_im`: Stokes multiplier transport in
  polar coordinates around a simple pole, vertical Stokes-curve characterization, Stirling
  optimal-truncation and inner-variable Gaussian limits, exact Gaussian jump evaluation, and
  exponential decay in $\mathrm{Im}(p_r)$.

## Source correspondence

`main.tex` (`arXiv:2312.07773`):
* Section 1.1 (`main.tex:152-170`, `\eqref{e:intro_aaa}`, `\eqref{e.AAA}`):
  `aaa_loewner_residual_eq`, `exists_aaa_unit_weights`, `exists_aaa_greedy_support`,
  `exists_aaa_greedy_nonlinear_support`, `aaa_barycentric_eq_partialFraction`,
  `aaa_poleResidue_eq_barycentricNum_div_deriv`.
* Section 3.1–3.2 (`main.tex:386-473`, `\eqref{e.LOapp}`, `\eqref{eq.AAAode}`–`\eqref{e.uhatn}`):
  `rationalSeriesTerm_eq_formula`, `rational_remainder_ode`.
* Section 3.3 (`main.tex:476-583`, `\eqref{eq.RNapp}`, `\eqref{e.AAAuexp}`):
  `remainder_ode_stokesMultiplier`, `rational_polar_stokes_ode`, `rational_stokes_curve_iff`,
  `tendsto_factorial_two_mul_stirling`, `tendsto_polar_stokes_inner_gaussian`,
  `gaussian_jump_integral`, `rationalPoleJump_eq_gaussian_integral`, `norm_rationalPoleJump`,
  `abs_rationalExpContribution_le`, `norm_rationalPoleJump_anti_im`.

## Formalization Notes

In `main.tex:472` (`\eqref{e.uhatn}`), the alternating sign $(-1)^n$ produced by differentiating
$(z - p_r)^{-(2n+1)}$ twice under $\hat{u}_n = -\hat{u}_{n-1}''$ (`\eqref{e.AAAu0}`) is omitted;
`rationalSeriesTerm_eq_formula` establishes the exact sign $(-1)^n$. See
`README.md#formalization-notes`.
-/

public section

open PaperLib Complex Filter Topology Bornology
open scoped Matrix

namespace Papers.arxiv_2312_07773

/-! ### 1. AAA / Loewner rational approximation and partial-fraction decomposition -/

/-- Discrete $\ell^2$ equivalence between the linearized barycentric residual on sample points `X`
and the Loewner matrix-vector product `barycentricLoewnerMatrix X (f ∘ X) x (f ∘ x) *ᵥ w`
(`main.tex:157`). -/
theorem aaa_loewner_residual_eq {M N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Fin M → 𝕜) (x w : Fin N → 𝕜) (f : 𝕜 → 𝕜) :
    ∑ i : Fin M,
        ‖f (X i) * NumericalAnalysis.barycentricDen Finset.univ x w (X i) -
          NumericalAnalysis.barycentricNum Finset.univ x w (f ∘ x) (X i)‖ ^ 2 =
      ∑ i : Fin M,
        ‖(NumericalAnalysis.barycentricLoewnerMatrix X (f ∘ X) x (f ∘ x) *ᵥ w) i‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NumericalAnalysis.barycentricLoewnerMatrix_mulVec_apply]
  rfl

/-- **Existence of unit-norm AAA Loewner weights (`main.tex:157`)**: for any nonempty finite set
of support points `x : Fin (n + 1) → 𝕜` and sample points `X : Fin M → 𝕜` over `RCLike 𝕜`
(`ℝ` or `ℂ`), there exists a unit-norm weight vector `w` minimizing the discrete $\ell^2$
linearized residual $\sum_i \|f(X_i) d(X_i) - n(X_i)\|^2$. -/
theorem exists_aaa_unit_weights {M n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X : Fin M → 𝕜) (x : Fin (n + 1) → 𝕜) (f : 𝕜 → 𝕜) :
    ∃ w : EuclideanSpace 𝕜 (Fin (n + 1)), ‖w‖ = 1 ∧
      ∀ v : EuclideanSpace 𝕜 (Fin (n + 1)), ‖v‖ = 1 →
        ∑ i : Fin M,
            ‖f (X i) * NumericalAnalysis.barycentricDen Finset.univ x w.ofLp (X i) -
              NumericalAnalysis.barycentricNum Finset.univ x w.ofLp (f ∘ x) (X i)‖ ^ 2 ≤
          ∑ i : Fin M,
            ‖f (X i) * NumericalAnalysis.barycentricDen Finset.univ x v.ofLp (X i) -
              NumericalAnalysis.barycentricNum Finset.univ x v.ofLp (f ∘ x) (X i)‖ ^ 2 := by
  let A := NumericalAnalysis.barycentricLoewnerMatrix X (f ∘ X) x (f ∘ x)
  refine ⟨NumericalAnalysis.rightSingularVector A (Fin.last n),
    NumericalAnalysis.norm_rightSingularVector A (Fin.last n), fun v hv ↦ ?_⟩
  have hnorm_sq : ∀ u : EuclideanSpace 𝕜 (Fin (n + 1)),
      ∑ i : Fin M, ‖(A *ᵥ u.ofLp) i‖ ^ 2 = ‖A.toEuclideanLin u‖ ^ 2 := fun u ↦ by
    have hvec : A.toEuclideanLin u = WithLp.toLp 2 (A *ᵥ u.ofLp) :=
      Matrix.toLpLin_apply 2 2 A u
    rw [EuclideanSpace.norm_sq_eq, hvec]
  rw [aaa_loewner_residual_eq, aaa_loewner_residual_eq, hnorm_sq, hnorm_sq]
  have hle := NumericalAnalysis.singularValues_last_le_norm_toEuclideanLin A hv
  rw [← NumericalAnalysis.norm_toEuclideanLin_rightSingularVector_last A] at hle
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **Existence of a greedy AAA next support point (`main.tex:160-163`)**: on any nonempty finite
candidate sample set `S : Finset 𝕜`, there exists `z₀ ∈ S` maximizing the linearized greedy
residual norm $\bigl\|\sum_j \frac{w_j f(z)}{z - x_j} - \sum_j \frac{w_j f(x_j)}{z - x_j}\bigr\|$,
which equals `‖f z * barycentricDen Finset.univ x w z - barycentricNum Finset.univ x w (f ∘ x) z‖`.
-/
theorem exists_aaa_greedy_support {ι 𝕜 : Type*} [Fintype ι] [NormedField 𝕜]
    (w x : ι → 𝕜) (f : 𝕜 → 𝕜) {S : Finset 𝕜} (hS : S.Nonempty) :
    ∃ z₀ ∈ S, ∀ z ∈ S,
      ‖(∑ j, w j * f z / (z - x j)) - (∑ j, w j * f (x j) / (z - x j))‖ ≤
        ‖(∑ j, w j * f z₀ / (z₀ - x j)) - (∑ j, w j * f (x j) / (z₀ - x j))‖ :=
  Finset.exists_max_image S
    (fun z ↦ ‖(∑ j, w j * f z / (z - x j)) - (∑ j, w j * f (x j) / (z - x j))‖) hS

/-- **Existence of a greedy AAA nonlinear error maximizer**: on any nonempty finite candidate
sample set `S : Finset 𝕜`, there exists `z₀ ∈ S` maximizing
`‖f z - NumericalAnalysis.barycentricQuot Finset.univ x w (f ∘ x) z‖`. -/
theorem exists_aaa_greedy_nonlinear_support {ι 𝕜 : Type*} [Fintype ι] [NormedField 𝕜]
    (w x : ι → 𝕜) (f : 𝕜 → 𝕜) {S : Finset 𝕜} (hS : S.Nonempty) :
    ∃ z₀ ∈ S, ∀ z ∈ S,
      ‖f z - NumericalAnalysis.barycentricQuot Finset.univ x w (f ∘ x) z‖ ≤
        ‖f z₀ - NumericalAnalysis.barycentricQuot Finset.univ x w (f ∘ x) z₀‖ :=
  Finset.exists_max_image S
    (fun z ↦ ‖f z - NumericalAnalysis.barycentricQuot Finset.univ x w (f ∘ x) z‖) hS

/-- **Partial-fraction representation of a strictly proper AAA rational approximation
(`\eqref{e:intro_aaa}`, `\eqref{e.LOapp}`, `\eqref{e.AAA}`)**: when $\sum_j w_j \neq 0$,
$\sum_j w_j f(\xi_j) = 0$, and `barycentricDenPoly Finset.univ ξ w` is separable,
`barycentricQuot Finset.univ ξ w (f ∘ ξ) z` agrees off the support nodes and poles with
`rationalPartialFraction` over the simple-pole set `(barycentricDenPoly Finset.univ ξ w).roots`.
-/
theorem aaa_barycentric_eq_partialFraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w ξ : ι → ℂ} {f : ℂ → ℂ}
    (hsum : ∑ j, w j ≠ 0) (hnum : ∑ j, w j * f (ξ j) = 0)
    (hsep : (NumericalAnalysis.barycentricDenPoly Finset.univ ξ w).Separable)
    {z : ℂ} (hξ : ∀ j, z ≠ ξ j)
    (hpole : z ∉ (NumericalAnalysis.barycentricDenPoly Finset.univ ξ w).roots.toFinset) :
    NumericalAnalysis.barycentricQuot Finset.univ ξ w (f ∘ ξ) z =
      rationalPartialFraction
        (fun s : (NumericalAnalysis.barycentricDenPoly Finset.univ ξ w).roots.toFinset ↦
          (NumericalAnalysis.barycentricNumPoly Finset.univ ξ w (f ∘ ξ)).eval s.1 /
            (NumericalAnalysis.barycentricDenPoly Finset.univ ξ w).derivative.eval s.1)
        (fun s : (NumericalAnalysis.barycentricDenPoly Finset.univ ξ w).roots.toFinset ↦ s.1)
        z := by
  let P := NumericalAnalysis.barycentricNumPoly Finset.univ ξ w (f ∘ ξ)
  let Q := NumericalAnalysis.barycentricDenPoly Finset.univ ξ w
  let S : Finset ℂ := Q.roots.toFinset
  let g : ℂ → ℂ := NumericalAnalysis.barycentricPolyQuot Finset.univ ξ w (f ∘ ξ)
  let res : ℂ → ℂ := fun p ↦ P.eval p / Q.derivative.eval p
  have hQ_ne : Q ≠ 0 := hsep.ne_zero
  have hg_def : g = fun t ↦ P.eval t / Q.eval t := funext fun t ↦
    NumericalAnalysis.barycentricPolyQuot_def Finset.univ ξ w (f ∘ ξ) t
  have hg_diff : DifferentiableOn ℂ g (↑S)ᶜ := by
    intro t ht
    have htQ : Q.eval t ≠ 0 := fun h0 ↦
      ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr h0))
    rw [hg_def]
    exact (P.differentiableAt.div Q.differentiableAt htQ).differentiableWithinAt
  have hg_pole : ∀ p ∈ S, Tendsto (fun t ↦ (t - p) * g t) (𝓝[≠] p) (𝓝 (res p)) := by
    intro p hp
    have hp_eval : Q.eval p = 0 :=
      (Polynomial.mem_roots hQ_ne).mp (Multiset.mem_toFinset.mp hp)
    have hp_aeval : (Polynomial.aeval p) Q = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using hp_eval
    have hQ'_ne : Q.derivative.eval p ≠ 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using
        hsep.aeval_derivative_ne_zero hp_aeval
    have hQ_slope : Tendsto (fun t ↦ Q.eval t / (t - p)) (𝓝[≠] p)
        (𝓝 (Q.derivative.eval p)) := by
      have ht := (Q.hasDerivAt p).tendsto_slope
      refine ht.congr' (Eventually.of_forall fun t ↦ ?_)
      rw [slope_def_field, hp_eval, sub_zero]
    have hP_tend : Tendsto (fun t ↦ P.eval t) (𝓝[≠] p) (𝓝 (P.eval p)) :=
      P.differentiableAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hquot : Tendsto (fun t ↦ P.eval t / (Q.eval t / (t - p))) (𝓝[≠] p) (𝓝 (res p)) :=
      hP_tend.div hQ_slope hQ'_ne
    refine hquot.congr' (Eventually.of_forall fun t ↦ ?_)
    rw [hg_def, div_div_eq_mul_div, mul_comm (P.eval t) (t - p), mul_div_assoc]
  have hg_lim : Tendsto g (cobounded ℂ) (𝓝 0) := by
    have hnum_lim : Tendsto
        (fun t : ℂ ↦ t * NumericalAnalysis.barycentricNum Finset.univ ξ w (f ∘ ξ) t)
        (cobounded ℂ) (𝓝 0) := by
      simpa [NumericalAnalysis.barycentricNum_def, hnum] using
        TauCeti.tendsto_mul_sum_div_sub_cobounded
          (S := (Finset.univ : Finset ι)) ξ (fun j ↦ w j * f (ξ j))
    have hden_lim : Tendsto
        (fun t : ℂ ↦ t * NumericalAnalysis.barycentricDen Finset.univ ξ w t)
        (cobounded ℂ) (𝓝 (∑ j, w j)) := by
      simpa [NumericalAnalysis.barycentricDen_def] using
        TauCeti.tendsto_mul_sum_div_sub_cobounded (S := (Finset.univ : Finset ι)) ξ w
    have hdiv : Tendsto
        (fun t : ℂ ↦
          (t * NumericalAnalysis.barycentricNum Finset.univ ξ w (f ∘ ξ) t) /
            (t * NumericalAnalysis.barycentricDen Finset.univ ξ w t))
        (cobounded ℂ) (𝓝 0) := by
      have hdiv0 := hnum_lim.div hden_lim hsum
      rw [zero_div] at hdiv0
      exact hdiv0
    have h_ev : ∀ᶠ t : ℂ in cobounded ℂ, ∑ j : ι, ‖ξ j‖ < ‖t‖ :=
      tendsto_norm_cobounded_atTop.eventually_gt_atTop (∑ j : ι, ‖ξ j‖)
    refine hdiv.congr' ?_
    filter_upwards [h_ev] with t ht
    have ht_pos : 0 < ‖t‖ := lt_of_le_of_lt
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ht
    have ht0 : t ≠ 0 := norm_pos_iff.mp ht_pos
    have ht_notMem : t ∉ ξ '' ↑(Finset.univ : Finset ι) := by
      rintro ⟨j, _, rfl⟩
      have hj_le : ‖ξ j‖ ≤ ∑ k : ι, ‖ξ k‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      exact not_lt_of_ge hj_le ht
    rw [mul_div_mul_left _ _ ht0, ← NumericalAnalysis.barycentricQuot_def,
      ← NumericalAnalysis.barycentricPolyQuot_eq_barycentricQuot _ _ ht_notMem]
  have heq := TauCeti.Contour.eqOn_sum_div_sub_of_tendsto hg_diff hg_pole hg_lim hpole
  have hz_notMem : z ∉ ξ '' ↑(Finset.univ : Finset ι) := by
    rintro ⟨j, _, rfl⟩
    exact hξ j rfl
  rw [← NumericalAnalysis.barycentricPolyQuot_eq_barycentricQuot w (f ∘ ξ) hz_notMem]
  change g z = _
  rw [heq, rationalPartialFraction_def]
  exact (Finset.sum_coe_sort S (fun s ↦ res s / (z - s))).symm

/-- Away from the support nodes `ξ`, the polynomial-ratio residue at any pole `p` equals
`barycentricNum / deriv barycentricDen`, matching the Cauchy contour residue formula
`NumericalAnalysis.circleIntegral_barycentricQuot_of_simpleZero`. -/
theorem aaa_poleResidue_eq_barycentricNum_div_deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w ξ : ι → ℂ} {f : ℂ → ℂ} {p : ℂ} (hp : ∀ j, p ≠ ξ j)
    (hQ : (NumericalAnalysis.barycentricDenPoly Finset.univ ξ w).eval p = 0) :
    (NumericalAnalysis.barycentricNumPoly Finset.univ ξ w (f ∘ ξ)).eval p /
        (NumericalAnalysis.barycentricDenPoly Finset.univ ξ w).derivative.eval p =
      NumericalAnalysis.barycentricNum Finset.univ ξ w (f ∘ ξ) p /
        deriv (NumericalAnalysis.barycentricDen Finset.univ ξ w) p := by
  have hp_notMem : p ∉ ξ '' ↑(Finset.univ : Finset ι) := by
    rintro ⟨j, _, rfl⟩
    exact hp j rfl
  have hden0 : NumericalAnalysis.barycentricDen Finset.univ ξ w p = 0 :=
    (NumericalAnalysis.barycentricDenPoly_eval_eq_zero_iff w hp_notMem).mp hQ
  have hopen : IsOpen {t : ℂ | ∀ j : ι, t ≠ ξ j} := by
    have heq : {t : ℂ | ∀ j : ι, t ≠ ξ j} = ⋂ j : ι, {t : ℂ | t ≠ ξ j} := by ext t; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun _ ↦ isOpen_ne
  let N := NumericalAnalysis.barycentricNodeProd Finset.univ ξ
  have hev : (fun t ↦ (NumericalAnalysis.barycentricDenPoly Finset.univ ξ w).eval t) =ᶠ[𝓝 p]
      (fun t ↦ N.eval t * NumericalAnalysis.barycentricDen Finset.univ ξ w t) := by
    filter_upwards [hopen.mem_nhds hp] with t ht
    have ht_notMem : t ∉ ξ '' ↑(Finset.univ : Finset ι) := by
      rintro ⟨j, _, rfl⟩
      exact ht j rfl
    exact NumericalAnalysis.barycentricDenPoly_eval_eq_mul w ht_notMem
  have hN_deriv : HasDerivAt (fun t ↦ N.eval t) (N.derivative.eval p) p := N.hasDerivAt p
  have hD_deriv : HasDerivAt (NumericalAnalysis.barycentricDen Finset.univ ξ w)
      (deriv (NumericalAnalysis.barycentricDen Finset.univ ξ w) p) p :=
    (NumericalAnalysis.deriv_barycentricDen Finset.univ w hp_notMem) ▸
      (NumericalAnalysis.hasDerivAt_barycentricDen Finset.univ w hp_notMem)
  have hQ_deriv :
      (NumericalAnalysis.barycentricDenPoly Finset.univ ξ w).derivative.eval p =
        N.eval p * deriv (NumericalAnalysis.barycentricDen Finset.univ ξ w) p := by
    have h1 := ((NumericalAnalysis.barycentricDenPoly Finset.univ ξ w).hasDerivAt p).deriv
    have h2 := (hN_deriv.fun_mul hD_deriv).deriv
    rw [hden0, mul_zero, zero_add] at h2
    rw [← h1, hev.deriv_eq, h2]
  have hP_eval := NumericalAnalysis.barycentricNumPoly_eval_eq_mul w (f ∘ ξ) hp_notMem
  have hN_ne : N.eval p ≠ 0 := NumericalAnalysis.barycentricNodeProd_eval_ne_zero hp_notMem
  rw [hP_eval, hQ_deriv, mul_div_mul_left _ _ hN_ne]


/-! ### 2. Closed-form rational asymptotic series and truncated remainder ODE -/

private lemma isOpen_ne_poles {ι : Type*} [Finite ι] (p : ι → ℂ) :
    IsOpen {w : ℂ | ∀ r : ι, w ≠ p r} := by
  have heq : {w : ℂ | ∀ r : ι, w ≠ p r} = ⋂ r : ι, {w : ℂ | w ≠ p r} := by ext w; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_ne

private lemma hasDerivAt_const_div_sub_pow (c q : ℂ) (k : ℕ) {z : ℂ} (hz : z ≠ q) :
    HasDerivAt (fun w : ℂ ↦ c / (w - q) ^ (k + 1))
      (-c * ((k + 1 : ℕ) : ℂ) / (z - q) ^ (k + 2)) z := by
  have hz_sub : z - q ≠ 0 := sub_ne_zero.mpr hz
  have h1 : HasDerivAt (fun w : ℂ ↦ (w - q) ^ (k + 1))
      (((k + 1 : ℕ) : ℂ) * (z - q) ^ k * 1) z := ((hasDerivAt_id z).sub_const q).pow (k + 1)
  have hfun : (fun w : ℂ ↦ c / (w - q) ^ (k + 1)) = fun w ↦ c * ((w - q) ^ (k + 1))⁻¹ := by
    ext w; exact div_eq_mul_inv _ _
  rw [hfun]
  convert (h1.inv (pow_ne_zero _ hz_sub)).const_mul c using 1
  have hpow1 : (z - q) ^ (k + 1) = (z - q) ^ k * (z - q) := pow_succ (z - q) k
  have hpow2 : (z - q) ^ (k + 2) = (z - q) ^ k * (z - q) ^ 2 := by
    rw [show k + 2 = k + 1 + 1 from rfl, pow_succ, hpow1]; ring
  have hzk : (z - q) ^ k ≠ 0 := pow_ne_zero _ hz_sub
  rw [hpow1, hpow2]; field_simp

private lemma hasDerivAt_rationalSeriesFormula {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (n : ℕ) {z : ℂ} (hz : ∀ r, z ≠ p r) :
    HasDerivAt (rationalSeriesFormula a p n)
      (∑ r : ι, -(a r * (Nat.factorial (2 * n) : ℂ)) * ((2 * n + 1 : ℕ) : ℂ) /
        (z - p r) ^ (2 * n + 2)) z := by
  have hfun : rationalSeriesFormula a p n =
      fun w ↦ ∑ r : ι, a r * (Nat.factorial (2 * n) : ℂ) / (w - p r) ^ (2 * n + 1) := by
    ext w; exact rationalSeriesFormula_def a p n w
  rw [hfun]
  exact HasDerivAt.fun_sum fun r _ ↦
    hasDerivAt_const_div_sub_pow (a r * (Nat.factorial (2 * n) : ℂ)) (p r) (2 * n) (hz r)

private lemma differentiableAt_deriv_rationalSeriesFormula {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (n : ℕ) {z : ℂ} (hz : ∀ r, z ≠ p r) :
    DifferentiableAt ℂ (deriv (rationalSeriesFormula a p n)) z := by
  have hev : deriv (rationalSeriesFormula a p n) =ᶠ[𝓝 z]
      fun w ↦ ∑ r : ι, -(a r * (Nat.factorial (2 * n) : ℂ)) * ((2 * n + 1 : ℕ) : ℂ) /
        (w - p r) ^ (2 * n + 2) := by
    filter_upwards [(isOpen_ne_poles p).mem_nhds hz] with w hw
    exact (hasDerivAt_rationalSeriesFormula a p n hw).deriv
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  exact DifferentiableAt.fun_sum fun r _ ↦
    (hasDerivAt_const_div_sub_pow _ (p r) (2 * n + 1) (hz r)).differentiableAt

private lemma deriv_deriv_rationalSeriesFormula {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (n : ℕ) {z : ℂ} (hz : ∀ r, z ≠ p r) :
    deriv (deriv (rationalSeriesFormula a p n)) z =
      rationalSeriesFormula a p (n + 1) z := by
  have hev : deriv (rationalSeriesFormula a p n) =ᶠ[𝓝 z]
      fun w ↦ ∑ r : ι, -(a r * (Nat.factorial (2 * n) : ℂ)) * ((2 * n + 1 : ℕ) : ℂ) /
        (w - p r) ^ (2 * n + 2) := by
    filter_upwards [(isOpen_ne_poles p).mem_nhds hz] with w hw
    exact (hasDerivAt_rationalSeriesFormula a p n hw).deriv
  rw [hev.deriv_eq]
  have hsum : HasDerivAt
      (fun w ↦ ∑ r : ι, -(a r * (Nat.factorial (2 * n) : ℂ)) * ((2 * n + 1 : ℕ) : ℂ) /
        (w - p r) ^ (2 * n + 2))
      (∑ r : ι, -(-(a r * (Nat.factorial (2 * n) : ℂ)) * ((2 * n + 1 : ℕ) : ℂ)) *
        ((2 * n + 2 : ℕ) : ℂ) / (z - p r) ^ (2 * n + 3)) z :=
    HasDerivAt.fun_sum fun r _ ↦ hasDerivAt_const_div_sub_pow _ (p r) (2 * n + 1) (hz r)
  rw [hsum.deriv, rationalSeriesFormula_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfac : Nat.factorial (2 * (n + 1)) =
      Nat.factorial (2 * n) * ((2 * n + 1) * (2 * n + 2)) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 from by omega, Nat.factorial_succ,
      Nat.factorial_succ]
    ring
  rw [hfac, show 2 * (n + 1) + 1 = 2 * n + 3 from by omega]
  push_cast; ring

/-- **Closed-form rational asymptotic series coefficient (`\eqref{e.AAAu0}`, `\eqref{e.uhatn}`)**:
for every finite pole family `(a, p)`, order `n : ℕ`, and `z : ℂ` away from all poles `p r`,
the recursive coefficient `rationalSeriesTerm a p n z` satisfies
$$\hat{u}_n(z) = (-1)^n \sum_r \frac{a_r (2n)!}{(z - p_r)^{2n+1}}
  = (-1)^n \mathrm{rationalSeriesFormula}(a, p, n, z).$$ -/
theorem rationalSeriesTerm_eq_formula {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (n : ℕ) {z : ℂ} (hz : ∀ r, z ≠ p r) :
    rationalSeriesTerm a p n z = (-1 : ℂ) ^ n * rationalSeriesFormula a p n z := by
  induction n generalizing z with
  | zero => simp [rationalSeriesTerm_zero, rationalPartialFraction_def, rationalSeriesFormula_def]
  | succ n ih =>
    have hev2 : deriv (rationalSeriesTerm a p n) =ᶠ[𝓝 z]
        fun w ↦ (-1 : ℂ) ^ n * deriv (rationalSeriesFormula a p n) w := by
      filter_upwards [(isOpen_ne_poles p).mem_nhds hz] with w hw
      have hw' : rationalSeriesTerm a p n =ᶠ[𝓝 w]
          fun t ↦ (-1 : ℂ) ^ n * rationalSeriesFormula a p n t := by
        filter_upwards [(isOpen_ne_poles p).mem_nhds hw] with t ht; exact ih ht
      rw [hw'.deriv_eq,
        deriv_const_mul _ (hasDerivAt_rationalSeriesFormula a p n hw).differentiableAt]
    rw [rationalSeriesTerm_succ, hev2.deriv_eq,
      deriv_const_mul _ (differentiableAt_deriv_rationalSeriesFormula a p n hz),
      deriv_deriv_rationalSeriesFormula a p n hz]
    ring

private lemma differentiableAt_rationalSeriesTerm {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (n : ℕ) {z : ℂ} (hz : ∀ r, z ≠ p r) :
    DifferentiableAt ℂ (rationalSeriesTerm a p n) z ∧
      DifferentiableAt ℂ (deriv (rationalSeriesTerm a p n)) z := by
  have hev1 : rationalSeriesTerm a p n =ᶠ[𝓝 z]
      fun w ↦ (-1 : ℂ) ^ n * rationalSeriesFormula a p n w := by
    filter_upwards [(isOpen_ne_poles p).mem_nhds hz] with w hw
    exact rationalSeriesTerm_eq_formula a p n hw
  have hev2 : deriv (rationalSeriesTerm a p n) =ᶠ[𝓝 z]
      fun w ↦ (-1 : ℂ) ^ n * deriv (rationalSeriesFormula a p n) w := by
    filter_upwards [(isOpen_ne_poles p).mem_nhds hz] with w hw
    have hw' : rationalSeriesTerm a p n =ᶠ[𝓝 w]
        fun t ↦ (-1 : ℂ) ^ n * rationalSeriesFormula a p n t := by
      filter_upwards [(isOpen_ne_poles p).mem_nhds hw] with t ht
      exact rationalSeriesTerm_eq_formula a p n ht
    rw [hw'.deriv_eq,
      deriv_const_mul _ (hasDerivAt_rationalSeriesFormula a p n hw).differentiableAt]
  exact ⟨(((hasDerivAt_rationalSeriesFormula a p n hz).differentiableAt).const_mul
      _).congr_of_eventuallyEq hev1,
    ((differentiableAt_deriv_rationalSeriesFormula a p n hz).const_mul
      _).congr_of_eventuallyEq hev2⟩

/-- **Exact truncated remainder ODE for rational forcing (`\eqref{eq.AAAode}`, `main.tex:464`)**:
if `u : ℂ → ℂ` is twice differentiable on a neighborhood of `z` with `∀ r, z ≠ p r` and satisfies
`IsRationalODE a p ε u z`, then for every `N : ℕ`, the $N$-term remainder
$\hat{R}(z) = u(z) - \sum_{n=0}^{N-1} \epsilon^{2n} \hat{u}_n(z)$ satisfies
$$\epsilon^2 \hat{R}''(z) + \hat{R}(z) = \epsilon^{2N} \hat{u}_N(z).$$ -/
theorem rational_remainder_ode {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) (ε : ℝ) {u : ℂ → ℂ} {z : ℂ}
    (hu1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ u w) (hu2 : DifferentiableAt ℂ (deriv u) z)
    (hz : ∀ r, z ≠ p r) (hode : IsRationalODE a p ε u z) {N : ℕ} :
    let Rhat : ℂ → ℂ := fun w ↦ u w - rationalPartialSum a p N ε w
    (ε : ℂ) ^ 2 * deriv (deriv Rhat) z + Rhat z =
      (ε : ℂ) ^ (2 * N) * rationalSeriesTerm a p N z := by
  dsimp only
  have hsum_fun : rationalPartialSum a p N ε =
      fun t ↦ ∑ n ∈ Finset.range N, (ε : ℂ) ^ (2 * n) * rationalSeriesTerm a p n t := by
    ext t; exact rationalPartialSum_def a p N ε t
  have hsum_diff1 : ∀ w, (∀ r, w ≠ p r) → DifferentiableAt ℂ (rationalPartialSum a p N ε) w := by
    intro w hw; rw [hsum_fun]
    exact DifferentiableAt.fun_sum fun n _ ↦
      (differentiableAt_rationalSeriesTerm a p n hw).1.const_mul _
  have hev_sum_deriv1 : deriv (rationalPartialSum a p N ε) =ᶠ[𝓝 z]
      fun w ↦ ∑ n ∈ Finset.range N, (ε : ℂ) ^ (2 * n) * deriv (rationalSeriesTerm a p n) w := by
    filter_upwards [(isOpen_ne_poles p).mem_nhds hz] with w hw
    rw [hsum_fun, deriv_fun_sum fun n _ ↦
      (differentiableAt_rationalSeriesTerm a p n hw).1.const_mul _]
    exact Finset.sum_congr rfl fun n _ ↦
      deriv_const_mul _ (differentiableAt_rationalSeriesTerm a p n hw).1
  have hsum_diff2 : DifferentiableAt ℂ (deriv (rationalPartialSum a p N ε)) z :=
    (DifferentiableAt.fun_sum fun n _ ↦
      (differentiableAt_rationalSeriesTerm a p n hz).2.const_mul _).congr_of_eventuallyEq
      hev_sum_deriv1
  have hsum_deriv2 : deriv (deriv (rationalPartialSum a p N ε)) z =
      ∑ n ∈ Finset.range N,
        (ε : ℂ) ^ (2 * n) * deriv (deriv (rationalSeriesTerm a p n)) z := by
    rw [hev_sum_deriv1.deriv_eq, deriv_fun_sum fun n _ ↦
      (differentiableAt_rationalSeriesTerm a p n hz).2.const_mul _]
    exact Finset.sum_congr rfl fun n _ ↦
      deriv_const_mul _ (differentiableAt_rationalSeriesTerm a p n hz).2
  have hR_deriv1 : deriv (fun w ↦ u w - rationalPartialSum a p N ε w) =ᶠ[𝓝 z]
      fun w ↦ deriv u w - deriv (rationalPartialSum a p N ε) w := by
    filter_upwards [hu1, (isOpen_ne_poles p).mem_nhds hz] with w huw hw
    exact deriv_sub huw (hsum_diff1 w hw)
  rw [hR_deriv1.deriv_eq, deriv_fun_sub hu2 hsum_diff2, hsum_deriv2, rationalPartialSum_def]
  have hode' : (ε : ℂ) ^ 2 * deriv (deriv u) z + u z = rationalSeriesTerm a p 0 z := by
    simpa [isRationalODE_iff, rationalSeriesTerm_zero] using hode
  have htel : ∑ n ∈ Finset.range N,
      ((ε : ℂ) ^ (2 * n) * rationalSeriesTerm a p n z -
        (ε : ℂ) ^ (2 * (n + 1)) * rationalSeriesTerm a p (n + 1) z) =
      (ε : ℂ) ^ 0 * rationalSeriesTerm a p 0 z -
        (ε : ℂ) ^ (2 * N) * rationalSeriesTerm a p N z :=
    Finset.sum_range_sub' (fun n ↦ (ε : ℂ) ^ (2 * n) * rationalSeriesTerm a p n z) N
  calc
    (ε : ℂ) ^ 2 * (deriv (deriv u) z - ∑ n ∈ Finset.range N,
          (ε : ℂ) ^ (2 * n) * deriv (deriv (rationalSeriesTerm a p n)) z) +
        (u z - ∑ n ∈ Finset.range N, (ε : ℂ) ^ (2 * n) * rationalSeriesTerm a p n z)
      = ((ε : ℂ) ^ 2 * deriv (deriv u) z + u z) - ∑ n ∈ Finset.range N,
          ((ε : ℂ) ^ (2 * n) * rationalSeriesTerm a p n z -
            (ε : ℂ) ^ (2 * (n + 1)) * rationalSeriesTerm a p (n + 1) z) := by
        rw [mul_sub, Finset.mul_sum, sub_add_sub_comm, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [rationalSeriesTerm_succ, show 2 * (n + 1) = 2 + 2 * n from by omega, pow_add]; ring
    _ = (ε : ℂ) ^ (2 * N) * rationalSeriesTerm a p N z := by rw [hode', htel]; simp

/-! ### 3. Simple-pole Stokes curves, polar ODE, Stirling limit, and Gaussian jump -/

/-- **Exact Stokes-multiplier differential identity**: for
$R_r(z) = S_r(z)\mathrm{e}^{-\mathrm{i}(z - p)/\epsilon}$ with `ε ≠ 0` and `S_r` twice
differentiable near `z`,
$$\epsilon^2 R_r''(z) + R_r(z) =
  \bigl(\epsilon^2 S_r''(z) - 2\mathrm{i}\epsilon S_r'(z)\bigr)
  \mathrm{e}^{-\mathrm{i}(z - p)/\epsilon}.$$
-/
theorem remainder_ode_stokesMultiplier (p : ℂ) {ε : ℝ} (hε : ε ≠ 0)
    {S_r : ℂ → ℂ} {z : ℂ}
    (hS1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ S_r w) (hS2 : DifferentiableAt ℂ (deriv S_r) z) :
    let R_r : ℂ → ℂ := fun w ↦ S_r w * Complex.exp (-I * (w - p) / (ε : ℂ))
    (ε : ℂ) ^ 2 * deriv (deriv R_r) z + R_r z =
      ((ε : ℂ) ^ 2 * deriv (deriv S_r) z - 2 * I * (ε : ℂ) * deriv S_r z) *
        Complex.exp (-I * (z - p) / (ε : ℂ)) := by
  dsimp only
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  let E : ℂ → ℂ := fun w ↦ Complex.exp (-I * (w - p) / (ε : ℂ))
  have hE : ∀ w : ℂ, HasDerivAt E (E w * (-I / (ε : ℂ))) w := fun w ↦ by
    have h1 : HasDerivAt (fun t : ℂ ↦ -I * (t - p) / (ε : ℂ)) (-I / (ε : ℂ)) w := by
      simpa using (((hasDerivAt_id w).sub_const p).const_mul (-I)).div_const (ε : ℂ)
    exact h1.cexp
  have hev1 : deriv (fun t ↦ S_r t * E t) =ᶠ[𝓝 z]
      fun w ↦ (deriv S_r w - I / (ε : ℂ) * S_r w) * E w := by
    filter_upwards [hS1] with w hSw
    exact (hSw.hasDerivAt.mul (hE w)).deriv.trans (by ring)
  have hdiff_factor : HasDerivAt (fun w ↦ deriv S_r w - I / (ε : ℂ) * S_r w)
      (deriv (deriv S_r) z - I / (ε : ℂ) * deriv S_r z) z :=
    hS2.hasDerivAt.sub (hS1.self_of_nhds.hasDerivAt.const_mul (I / (ε : ℂ)))
  have hR2 : deriv (fun w ↦ (deriv S_r w - I / (ε : ℂ) * S_r w) * E w) z =
      (deriv (deriv S_r) z - I / (ε : ℂ) * deriv S_r z) * E z +
        (deriv S_r z - I / (ε : ℂ) * S_r z) * (E z * (-I / (ε : ℂ))) :=
    (hdiff_factor.mul (hE z)).deriv
  change (ε : ℂ) ^ 2 * deriv (deriv (fun t ↦ S_r t * E t)) z + S_r z * E z =
    ((ε : ℂ) ^ 2 * deriv (deriv S_r) z - 2 * I * (ε : ℂ) * deriv S_r z) * E z
  rw [hev1.deriv_eq, hR2]
  field_simp; ring_nf; simp [I_sq]

/-- **Polar Stokes-multiplier ODE (`main.tex:478-575`)**: in polar coordinates
$z(\theta) = p - \mathrm{i} r_0 \mathrm{e}^{\mathrm{i}\theta}$ ($r_0 > 0$) centered at a simple
pole $p \in \mathbb{C}$ with residue $a \in \mathbb{C}$, if `S_r : ℂ → ℂ` is differentiable at
`z θ` and satisfies the leading-order Stokes transport equation
$$-2\mathrm{i}\epsilon S_r'(z(\theta))\mathrm{e}^{-\mathrm{i}(z(\theta) - p)/\epsilon} =
  \epsilon^{2N} \frac{(-1)^N a (2N)!}{(z(\theta) - p)^{2N+1}},$$
then for every `ε ≠ 0`, `r₀ > 0`, and `N ≥ 1`,
$$\frac{\mathrm{d}(S_r \circ z)}{\mathrm{d}\theta}(\theta) =
  -\frac{a (2N)! \epsilon^{2N-1}}{2 (r_0 \mathrm{e}^{\mathrm{i}\theta})^{2N}}
  \exp\left(\frac{r_0 \mathrm{e}^{\mathrm{i}\theta}}{\epsilon}\right).$$ -/
theorem rational_polar_stokes_ode (a p : ℂ) {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hε : ε ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) {S_r : ℂ → ℂ}
    (hS : DifferentiableAt ℂ S_r (p - I * (r₀ : ℂ) * Complex.exp (I * (θ : ℂ))))
    (hode :
      let zθ : ℂ := p - I * (r₀ : ℂ) * Complex.exp (I * (θ : ℂ));
      -2 * I * (ε : ℂ) * deriv S_r zθ * Complex.exp (-I * (zθ - p) / (ε : ℂ)) =
        (ε : ℂ) ^ (2 * N) *
          ((-1 : ℂ) ^ N * a * (Nat.factorial (2 * N) : ℂ) / (zθ - p) ^ (2 * N + 1))) :
    deriv (S_r ∘ fun t : ℝ ↦ p - I * (r₀ : ℂ) * Complex.exp (I * (t : ℂ))) θ =
      -(a * (Nat.factorial (2 * N) : ℂ) * (ε : ℂ) ^ (2 * N - 1) /
          (2 * ((r₀ : ℂ) * Complex.exp (I * (θ : ℂ))) ^ (2 * N))) *
        Complex.exp ((r₀ : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ)) := by
  dsimp only at hode
  set w : ℂ := (r₀ : ℂ) * Complex.exp (I * (θ : ℂ))
  set zθ : ℂ := p - I * w
  have hz_eq : p - I * (r₀ : ℂ) * Complex.exp (I * (θ : ℂ)) = zθ := by simp [zθ, w, mul_assoc]
  have hz_deriv : HasDerivAt (fun t : ℝ ↦ p - I * (r₀ : ℂ) * Complex.exp (I * (t : ℂ))) w θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ I * (t : ℂ)) I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul I
    have h2 : HasDerivAt (fun t : ℝ ↦ p - I * (r₀ : ℂ) * Complex.exp (I * (t : ℂ)))
        (0 - I * (r₀ : ℂ) * (Complex.exp (I * (θ : ℂ)) * I)) θ :=
      (hasDerivAt_const θ p).sub (h1.cexp.const_mul (I * (r₀ : ℂ)))
    convert h2 using 1
    calc
      w = -(I * I) * ((r₀ : ℂ) * Complex.exp (I * (θ : ℂ))) := by simp [w, I_mul_I]
      _ = 0 - I * (r₀ : ℂ) * (Complex.exp (I * (θ : ℂ)) * I) := by ring
  have hcomp : deriv (S_r ∘ fun t : ℝ ↦ p - I * (r₀ : ℂ) * Complex.exp (I * (t : ℂ))) θ =
      deriv S_r zθ * w := by
    have hS' : HasDerivAt S_r (deriv S_r zθ) (p - I * (r₀ : ℂ) * Complex.exp (I * (θ : ℂ))) := by
      convert (hz_eq ▸ hS).hasDerivAt using 1
    exact (hS'.comp θ hz_deriv).deriv
  have hsub : zθ - p = -I * w := by simp [zθ]
  have hexp_arg : -I * (zθ - p) / (ε : ℂ) = -(w / (ε : ℂ)) := by
    rw [hsub]; calc
      -I * (-I * w) / (ε : ℂ) = (I * I) * w / (ε : ℂ) := by ring
      _ = -(w / (ε : ℂ)) := by rw [I_mul_I]; ring
  have hpow_negI : (-I : ℂ) ^ (2 * N + 1) = -I * (-1 : ℂ) ^ N := by
    have hsq : (-I : ℂ) ^ 2 = -1 := by calc
      (-I : ℂ) ^ 2 = I ^ 2 := by ring
      _ = -1 := I_sq
    rw [pow_succ, pow_mul, hsq, mul_comm]
  have hpow_sub : (zθ - p) ^ (2 * N + 1) = -I * (-1 : ℂ) ^ N * w ^ (2 * N) * w := by
    rw [hsub, mul_pow, hpow_negI, pow_succ]; ring
  have hε_pow : (ε : ℂ) ^ (2 * N) = (ε : ℂ) ^ (2 * N - 1) * (ε : ℂ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * N)]
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hw0 : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀.ne') (Complex.exp_ne_zero _)
  have hw_pow0 : w ^ (2 * N) ≠ 0 := pow_ne_zero _ hw0
  have hneg1_pow0 : (-1 : ℂ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
  have hI0 : (I : ℂ) ≠ 0 := I_ne_zero
  simp only [hz_eq] at hode
  rw [hcomp]
  rw [hexp_arg, Complex.exp_neg, hpow_sub, hε_pow] at hode
  have hmul := congrArg (fun u : ℂ ↦ u * Complex.exp (w / (ε : ℂ))) hode
  rw [mul_assoc (-2 * I * (ε : ℂ) * deriv S_r zθ), inv_mul_cancel₀ (Complex.exp_ne_zero _),
    mul_one] at hmul
  have hsolve : deriv S_r zθ =
      -(a * (Nat.factorial (2 * N) : ℂ) * (ε : ℂ) ^ (2 * N - 1) / (2 * w ^ (2 * N))) *
        Complex.exp (w / (ε : ℂ)) / w := by
    have h1 : deriv S_r zθ =
        ((ε : ℂ) ^ (2 * N - 1) * (ε : ℂ) *
            ((-1 : ℂ) ^ N * a * (Nat.factorial (2 * N) : ℂ) /
              (-I * (-1 : ℂ) ^ N * w ^ (2 * N) * w)) *
          Complex.exp (w / (ε : ℂ))) / (-2 * I * (ε : ℂ)) := by
      rw [← hmul]; field_simp
    rw [h1]; field_simp; rw [I_sq]; ring
  rw [hsolve, div_mul_cancel₀ _ hw0]

/-- **Vertical Stokes curve characterization around a simple pole (`main.tex:570`)**: for
$r_0 > 0$ and $\theta \in (-\pi, \pi]$, the singulant real part
$\mathrm{Re}\bigl(r_0 (\mathrm{e}^{\mathrm{i}\theta} - 1)\bigr) = r_0(\cos\theta - 1)$
vanishes if and only if $\theta = 0$, which holds if and only if
$z(\theta) = p - \mathrm{i} r_0 \mathrm{e}^{\mathrm{i}\theta}$ lies on the vertical ray
$\mathrm{Re}(z) = \mathrm{Re}(p)$, $\mathrm{Im}(z) < \mathrm{Im}(p)$ extending downwards from the
pole $p$. -/
theorem rational_stokes_curve_iff (p : ℂ) {r₀ θ : ℝ} (hr₀ : 0 < r₀)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (((r₀ : ℂ) * (Complex.exp (I * (θ : ℂ)) - 1)).re = 0 ↔ θ = 0) ∧
      (θ = 0 ↔
        let z := p - I * (r₀ : ℂ) * Complex.exp (I * (θ : ℂ))
        z.re = p.re ∧ z.im < p.im) := by
  have hsin_iff : Real.sin θ = 0 ↔ θ = 0 ∨ θ = Real.pi := by
    rw [Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have hgt : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; nlinarith [hθ.1, Real.pi_pos]
      have hle : (k : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; nlinarith [hθ.2, Real.pi_pos]
      have hk01 : k = 0 ∨ k = 1 := by
        have := Int.cast_lt.mp hgt
        have := Int.cast_le.mp hle
        omega
      rcases hk01 with rfl | rfl
      · left; simp
      · right; simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have hexp : Complex.exp (I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
  have h1 : ((r₀ : ℂ) * (Complex.exp (I * (θ : ℂ)) - 1)).re = 0 ↔ θ = 0 := by
    have hre : ((r₀ : ℂ) * (Complex.exp (I * (θ : ℂ)) - 1)).re = r₀ * (Real.cos θ - 1) := by
      rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, mul_comm (I : ℂ),
        Complex.exp_ofReal_mul_I_re]
    rw [hre, mul_eq_zero, or_iff_right hr₀.ne', sub_eq_zero]
    constructor
    · intro hcos
      have hsin2 : Real.sin θ ^ 2 = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ, hcos]
      rcases hsin_iff.mp (sq_eq_zero_iff.mp hsin2) with rfl | hpi
      · rfl
      · subst hpi; rw [Real.cos_pi] at hcos; norm_num at hcos
    · rintro rfl; exact Real.cos_zero
  have hz_re : (p - I * (r₀ : ℂ) * Complex.exp (I * (θ : ℂ))).re = p.re + r₀ * Real.sin θ := by
    rw [hexp]
    simp only [sub_re, mul_re, I_re, ofReal_re, ofReal_im, add_re, I_im, mul_im, add_im]
    ring
  have hz_im : (p - I * (r₀ : ℂ) * Complex.exp (I * (θ : ℂ))).im = p.im - r₀ * Real.cos θ := by
    rw [hexp]
    simp only [sub_im, mul_im, I_im, mul_re, ofReal_re, ofReal_im, add_im, add_re, I_re]
    ring
  have h2 : θ = 0 ↔
      let z := p - I * (r₀ : ℂ) * Complex.exp (I * (θ : ℂ))
      z.re = p.re ∧ z.im < p.im := by
    dsimp only
    rw [hz_re, hz_im]
    constructor
    · rintro rfl; simp [hr₀]
    · rintro ⟨hre, him⟩
      have hsin : Real.sin θ = 0 := by
        have hmul : r₀ * Real.sin θ = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hr₀.ne'
      rcases hsin_iff.mp hsin with rfl | hpi
      · rfl
      · subst hpi; rw [Real.cos_pi] at him; linarith
  exact ⟨h1, h2⟩

/-- **Stirling optimal-truncation asymptotic limit (`main.tex:297, 570`)**:
$$\lim_{N \to \infty} \frac{(2N)!}{(2N/\mathrm{e})^{2N}\sqrt{4\pi N}} = 1.$$ -/
theorem tendsto_factorial_two_mul_stirling :
    Tendsto (fun N : ℕ ↦ ((Nat.factorial (2 * N) : ℝ) /
      ((2 * (N : ℝ) / Real.exp 1) ^ (2 * N) * Real.sqrt (4 * Real.pi * N))))
      atTop (𝓝 1) := by
  have h2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h) fun b ↦ ⟨b, by omega⟩
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hlim : Tendsto (fun N : ℕ ↦ Stirling.stirlingSeq (2 * N) / Real.sqrt Real.pi)
      atTop (𝓝 1) := by
    simpa [div_self hpi] using
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp h2).div_const (Real.sqrt Real.pi)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  rw [Stirling.stirlingSeq, Nat.cast_mul, Nat.cast_ofNat, div_div]
  congr 1
  have hsqrt : Real.sqrt (2 * (2 * (N : ℝ))) * Real.sqrt Real.pi =
      Real.sqrt (4 * Real.pi * (N : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  calc
    Real.sqrt (2 * (2 * (N : ℝ))) * (2 * (N : ℝ) / Real.exp 1) ^ (2 * N) * Real.sqrt Real.pi
      = (2 * (N : ℝ) / Real.exp 1) ^ (2 * N) *
          (Real.sqrt (2 * (2 * (N : ℝ))) * Real.sqrt Real.pi) := by ring
    _ = (2 * (N : ℝ) / Real.exp 1) ^ (2 * N) * Real.sqrt (4 * Real.pi * (N : ℝ)) := by rw [hsqrt]

private lemma tendsto_ceil_div_two_mul_nhdsGT_zero {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (fun ε : ℝ ↦ Nat.ceil (r₀ / (2 * ε))) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r₀ / (2 * ((M : ℝ) + 1)))] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hlt : 2 * ε * ((M : ℝ) + 1) < r₀ := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * ((M : ℝ) + 1))).mp hε.2; linarith
  have hle : (M : ℝ) ≤ r₀ / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  exact (Nat.ceil_natCast M).symm.trans_le (Nat.ceil_mono hle)

private lemma tendsto_inner_exp_quad (ϑ : ℝ) :
    Tendsto (fun ε : ℝ ↦
      (Complex.exp (I * ((Real.sqrt ε * ϑ : ℝ) : ℂ)) - 1 -
        I * ((Real.sqrt ε * ϑ : ℝ) : ℂ)) / (ε : ℂ))
      (𝓝[>] 0) (𝓝 (-(ϑ : ℂ) ^ 2 / 2)) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun ε : ℝ ↦ Real.sqrt ε * |ϑ| ^ 3 * Real.exp (Real.sqrt ε * |ϑ|))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.sqrt ε * |ϑ| ^ 3 * Real.exp (Real.sqrt ε * |ϑ|)) := by
      fun_prop
    have h0 : Real.sqrt 0 * |ϑ| ^ 3 * Real.exp (Real.sqrt 0 * |ϑ|) = 0 := by simp
    exact (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
  set w : ℂ := I * ((Real.sqrt ε * ϑ : ℝ) : ℂ)
  have hw2 : w ^ 2 / 2 = (ε : ℂ) * (-(ϑ : ℂ) ^ 2 / 2) := by
    dsimp [w]; rw [Complex.ofReal_mul, mul_pow, I_sq, mul_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt hε_pos.le]; ring
  have hdiff : (Complex.exp w - 1 - w) / (ε : ℂ) - (-(ϑ : ℂ) ^ 2 / 2) =
      (Complex.exp w - ∑ m ∈ Finset.range 3, w ^ m / (m.factorial : ℂ)) / (ε : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.cast_one, pow_zero, div_one, zero_add, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat]
    rw [hw2]; field_simp; ring
  rw [hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
    Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hε_pos.le), div_le_iff₀ hε_pos]
  have hbound := Complex.norm_exp_sub_sum_le_norm_mul_exp w 3
  have hnorm_w : ‖w‖ = Real.sqrt ε * |ϑ| := by
    simp [w, Real.norm_of_nonneg (Real.sqrt_nonneg ε)]
  rw [hnorm_w] at hbound
  have hsq : Real.sqrt ε ^ 3 = Real.sqrt ε * ε := by rw [pow_succ', Real.sq_sqrt hε_pos.le]
  calc
    ‖Complex.exp w - ∑ m ∈ Finset.range 3, w ^ m / (m.factorial : ℂ)‖
      ≤ (Real.sqrt ε * |ϑ|) ^ 3 * Real.exp (Real.sqrt ε * |ϑ|) := hbound
    _ = Real.sqrt ε * |ϑ| ^ 3 * Real.exp (Real.sqrt ε * |ϑ|) * ε := by
        calc
          (Real.sqrt ε * |ϑ|) ^ 3 * Real.exp (Real.sqrt ε * |ϑ|)
            = Real.sqrt ε ^ 3 * |ϑ| ^ 3 * Real.exp (Real.sqrt ε * |ϑ|) := by ring
          _ = Real.sqrt ε * |ϑ| ^ 3 * Real.exp (Real.sqrt ε * |ϑ|) * ε := by rw [hsq]; ring

/-- **Inner-variable Gaussian limit along the Stokes curve (`main.tex:355-358, 570-575`)**:
with optimal truncation $N(\epsilon) = \lceil r_0 / (2\epsilon) \rceil$ and inner angle
$\theta = \sqrt{\epsilon}\,\vartheta$, as $\epsilon \to 0^+$ the rescaled angular Stokes
derivative from `rational_polar_stokes_ode` converges to the Gaussian kernel:
$$\lim_{\epsilon \to 0^+} \epsilon \cdot \sqrt{\epsilon}\,
  \left(-\frac{a (2N)! \epsilon^{2N-1}}
  {2 (r_0 \mathrm{e}^{\mathrm{i}\sqrt{\epsilon}\vartheta})^{2N}}
  \exp\left(\frac{r_0 \mathrm{e}^{\mathrm{i}\sqrt{\epsilon}\vartheta}}{\epsilon}\right)\right)
  = -\frac{a \sqrt{2\pi r_0}}{2}\,\mathrm{e}^{-r_0 \vartheta^2 / 2}.$$ -/
theorem tendsto_polar_stokes_inner_gaussian (a : ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) (ϑ : ℝ) :
    Tendsto (fun ε : ℝ ↦
      let N := Nat.ceil (r₀ / (2 * ε))
      let θ : ℂ := ((Real.sqrt ε * ϑ : ℝ) : ℂ)
      (ε : ℂ) * ((Real.sqrt ε : ℂ) *
        (-(a * (Nat.factorial (2 * N) : ℂ) * (ε : ℂ) ^ (2 * N - 1) /
          (2 * ((r₀ : ℂ) * Complex.exp (I * θ)) ^ (2 * N)))) *
        Complex.exp ((r₀ : ℂ) * Complex.exp (I * θ) / (ε : ℂ))))
      (𝓝[>] 0) (𝓝 (-(a * Real.sqrt (2 * Real.pi * r₀) / 2) *
        Complex.exp (-(r₀ : ℂ) * (ϑ : ℂ) ^ 2 / 2))) := by
  let N : ℝ → ℕ := fun ε ↦ Nat.ceil (r₀ / (2 * ε))
  let ω : ℝ → ℝ := fun ε ↦ (N ε : ℝ) - r₀ / (2 * ε)
  have hω_bounds : ∀ {ε : ℝ}, 0 < ε → 0 ≤ ω ε ∧ ω ε < 1 := fun {ε} hε ↦
    ⟨by dsimp [ω, N]; linarith [Nat.le_ceil (r₀ / (2 * ε))],
     by dsimp [ω, N]; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ r₀ / (2 * ε))]⟩
  have h1_stirling : Tendsto (fun ε : ℝ ↦
      (((Nat.factorial (2 * N ε) : ℝ) /
        ((2 * (N ε : ℝ) / Real.exp 1) ^ (2 * N ε) *
          Real.sqrt (4 * Real.pi * (N ε : ℝ))) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 1) :=
    (Complex.continuous_ofReal.tendsto 1).comp
      (tendsto_factorial_two_mul_stirling.comp (tendsto_ceil_div_two_mul_nhdsGT_zero hr₀))
  have h2_alg : Tendsto (fun ε : ℝ ↦
      ((Real.sqrt (Real.pi * ((N ε : ℝ) * ε)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((Real.sqrt (2 * Real.pi * r₀) : ℂ) / 2)) := by
    have hNε : Tendsto (fun ε : ℝ ↦ (N ε : ℝ) * ε) (𝓝[>] 0) (𝓝 (r₀ / 2)) := by
      have hεω : Tendsto (fun ε : ℝ ↦ ε * ω ε) (𝓝[>] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_ ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with ε hε
        obtain ⟨h0, h1⟩ := hω_bounds hε
        have hε_pos : 0 < ε := hε
        rw [norm_norm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε_pos.le h0), id_eq]
        nlinarith
      have h0 : Tendsto (fun ε : ℝ ↦ r₀ / 2 + ε * ω ε) (𝓝[>] 0) (𝓝 (r₀ / 2)) := by
        simpa using tendsto_const_nhds.add hεω
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : ε ≠ 0 := hε.ne'
      have hN_eq : (N ε : ℝ) = r₀ / (2 * ε) + ω ε := by simp [ω]
      rw [hN_eq]; field_simp
    have hsqrt : Tendsto (fun ε : ℝ ↦ Real.sqrt (Real.pi * ((N ε : ℝ) * ε)))
        (𝓝[>] 0) (𝓝 (Real.sqrt (2 * Real.pi * r₀) / 2)) := by
      have h1 := (Real.continuous_sqrt.tendsto (Real.pi * (r₀ / 2))).comp (hNε.const_mul Real.pi)
      have heq : Real.sqrt (Real.pi * (r₀ / 2)) = Real.sqrt (2 * Real.pi * r₀) / 2 := by
        have h4 : Real.sqrt (2 * Real.pi * r₀) = 2 * Real.sqrt (Real.pi * (r₀ / 2)) := by
          have hmul : 2 * Real.pi * r₀ = 2 ^ 2 * (Real.pi * (r₀ / 2)) := by ring
          rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        linarith
      rwa [heq] at h1
    have hof := (Complex.continuous_ofReal.tendsto (Real.sqrt (2 * Real.pi * r₀) / 2)).comp hsqrt
    push_cast at hof; exact hof
  have h3_amp : Tendsto (fun ε : ℝ ↦
      (((2 * (N ε : ℝ) * ε / r₀) ^ (2 * N ε) * Real.exp (-2 * ω ε) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 1) := by
    have hexp_lim : Tendsto (fun ε : ℝ ↦
        (2 * (N ε : ℝ)) * Real.log (2 * (N ε : ℝ) * ε / r₀) - 2 * ω ε)
        (𝓝[>] 0) (𝓝 0) := by
      have hup : Tendsto (fun ε : ℝ ↦ 4 * ε / r₀) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ 4 * ε / r₀).tendsto 0).mono_left
          nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        obtain ⟨h0, _⟩ := hω_bounds hε
        have hε_pos : 0 < ε := hε
        have hN_eq : (N ε : ℝ) = r₀ / (2 * ε) + ω ε := by simp [ω]
        have hu : 2 * (N ε : ℝ) * ε / r₀ = 1 + 2 * ε * ω ε / r₀ := by
          rw [hN_eq]; field_simp [hε.ne', hr₀.ne']
        have hu_nonneg : 0 ≤ 2 * ε * ω ε / r₀ :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε_pos.le) h0) hr₀.le
        have hpos : 0 < 1 + 2 * ε * ω ε / r₀ := by linarith
        have hpos2 : r₀ + ε * ω ε * 2 ≠ 0 := by nlinarith
        have hlog := Real.one_sub_inv_le_log_of_pos hpos
        rw [hu]
        have h1 : (1 - (1 + 2 * ε * ω ε / r₀)⁻¹) * (2 * (N ε : ℝ)) = 2 * ω ε := by
          apply mul_right_cancel₀ hpos2
          calc
            (1 - (1 + 2 * ε * ω ε / r₀)⁻¹) * (2 * (N ε : ℝ)) * (r₀ + ε * ω ε * 2)
              = (1 - (1 + 2 * ε * ω ε / r₀)⁻¹) * (2 * (r₀ / (2 * ε) + ω ε)) *
                  (r₀ + ε * ω ε * 2) := by rw [hN_eq]
            _ = 2 * ω ε * (r₀ + ε * ω ε * 2) := by field_simp [hε.ne', hr₀.ne', hpos2]; ring
        have hnonneg_N : (0 : ℝ) ≤ 2 * (N ε : ℝ) := by positivity
        nlinarith
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        obtain ⟨h0, h1⟩ := hω_bounds hε
        have hε_pos : 0 < ε := hε
        have hN_eq : (N ε : ℝ) = r₀ / (2 * ε) + ω ε := by simp [ω]
        have hu : 2 * (N ε : ℝ) * ε / r₀ = 1 + 2 * ε * ω ε / r₀ := by
          rw [hN_eq]; field_simp [hε.ne', hr₀.ne']
        have hu_nonneg : 0 ≤ 2 * ε * ω ε / r₀ :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε_pos.le) h0) hr₀.le
        have hpos : 0 < 1 + 2 * ε * ω ε / r₀ := by linarith
        have hlog := Real.log_le_sub_one_of_pos hpos
        rw [hu]
        have hbound : (2 * (N ε : ℝ)) * (2 * ε * ω ε / r₀) - 2 * ω ε = 4 * ε * (ω ε) ^ 2 / r₀ := by
          calc
            (2 * (N ε : ℝ)) * (2 * ε * ω ε / r₀) - 2 * ω ε
              = (2 * (r₀ / (2 * ε) + ω ε)) * (2 * ε * ω ε / r₀) - 2 * ω ε := by rw [hN_eq]
            _ = 4 * ε * (ω ε) ^ 2 / r₀ := by field_simp [hε.ne', hr₀.ne']; ring
        have hωsq : (ω ε) ^ 2 ≤ 1 := by nlinarith
        have hnonneg_N : (0 : ℝ) ≤ 2 * (N ε : ℝ) := by positivity
        have hle1 : (2 * (N ε : ℝ)) * Real.log (1 + 2 * ε * ω ε / r₀) - 2 * ω ε ≤
            4 * ε * (ω ε) ^ 2 / r₀ := by nlinarith
        exact hle1.trans (by rw [div_le_div_iff_of_pos_right hr₀]; nlinarith [hε.le])
    have hreal : Tendsto (fun ε : ℝ ↦
        (2 * (N ε : ℝ) * ε / r₀) ^ (2 * N ε) * Real.exp (-2 * ω ε)) (𝓝[>] 0) (𝓝 1) := by
      have hexp := (Real.continuous_exp.tendsto 0).comp hexp_lim
      rw [Real.exp_zero] at hexp
      refine hexp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨h0, _⟩ := hω_bounds hε
      have hε_pos : 0 < ε := hε
      have hN_eq : (N ε : ℝ) = r₀ / (2 * ε) + ω ε := by simp [ω]
      have hpos : 0 < 2 * (N ε : ℝ) * ε / r₀ := by
        have hbase : 0 < r₀ / (2 * ε) := by positivity
        rw [hN_eq]; exact div_pos (mul_pos (by linarith) hε_pos) hr₀
      have hcast : 2 * (N ε : ℝ) = ((2 * N ε : ℕ) : ℝ) := by push_cast; ring
      dsimp only [Function.comp_def]
      rw [Real.exp_sub, mul_comm (2 * (N ε : ℝ)), Real.exp_mul, Real.exp_log hpos, hcast,
        Real.rpow_natCast, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
    exact (Complex.continuous_ofReal.tendsto 1).comp hreal
  have h4_phase : Tendsto (fun ε : ℝ ↦
      Complex.exp ((r₀ : ℂ) *
        (Complex.exp (I * ((Real.sqrt ε * ϑ : ℝ) : ℂ)) - 1 -
          I * ((Real.sqrt ε * ϑ : ℝ) : ℂ)) / (ε : ℂ) -
        2 * I * (ω ε : ℂ) * ((Real.sqrt ε * ϑ : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (Complex.exp (-(r₀ : ℂ) * (ϑ : ℂ) ^ 2 / 2))) := by
    have hrem : Tendsto (fun ε : ℝ ↦ 2 * I * (ω ε : ℂ) * ((Real.sqrt ε * ϑ : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun ε : ℝ ↦ 2 * (Real.sqrt ε * |ϑ|)) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ 2 * (Real.sqrt ε * |ϑ|)).tendsto
          0).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨h0, h1⟩ := hω_bounds hε
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg h0, abs_of_nonneg (Real.sqrt_nonneg ε)]
      nlinarith [mul_nonneg (Real.sqrt_nonneg ε) (abs_nonneg ϑ)]
    have hmain := ((tendsto_inner_exp_quad ϑ).const_mul (r₀ : ℂ)).sub hrem
    have htarget : (r₀ : ℂ) * (-(ϑ : ℂ) ^ 2 / 2) - 0 = -(r₀ : ℂ) * (ϑ : ℂ) ^ 2 / 2 := by ring
    rw [htarget] at hmain
    have hrew : (fun ε : ℝ ↦
        (r₀ : ℂ) *
          (Complex.exp (I * ((Real.sqrt ε * ϑ : ℝ) : ℂ)) - 1 -
            I * ((Real.sqrt ε * ϑ : ℝ) : ℂ)) / (ε : ℂ) -
          2 * I * (ω ε : ℂ) * ((Real.sqrt ε * ϑ : ℝ) : ℂ)) =
        fun ε : ℝ ↦
          (r₀ : ℂ) * ((Complex.exp (I * ((Real.sqrt ε * ϑ : ℝ) : ℂ)) - 1 -
            I * ((Real.sqrt ε * ϑ : ℝ) : ℂ)) / (ε : ℂ)) -
          2 * I * (ω ε : ℂ) * ((Real.sqrt ε * ϑ : ℝ) : ℂ) := funext fun ε ↦ by ring
    exact (Complex.continuous_exp.tendsto _).comp (hrew ▸ hmain)
  have hprod := ((((tendsto_const_nhds (x := a)).mul h1_stirling).mul h2_alg).mul
    (h3_amp.mul h4_phase)).neg
  have hlim_val : -(a * 1 * ((Real.sqrt (2 * Real.pi * r₀) : ℂ) / 2) *
      (1 * Complex.exp (-(r₀ : ℂ) * (ϑ : ℂ) ^ 2 / 2))) =
      -(a * Real.sqrt (2 * Real.pi * r₀) / 2) *
        Complex.exp (-(r₀ : ℂ) * (ϑ : ℂ) ^ 2 / 2) := by ring
  rw [hlim_val] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  have hε0 : ε ≠ 0 := hε_pos.ne'
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0
  have hr₀c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
  have hN_pos : 1 ≤ N ε := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hN_eq : (N ε : ℝ) = r₀ / (2 * ε) + ω ε := by simp [ω]
  set θ : ℂ := ((Real.sqrt ε * ϑ : ℝ) : ℂ)
  have hε_pow : (ε : ℂ) ^ (2 * N ε - 1) * (ε : ℂ) = (ε : ℂ) ^ (2 * N ε) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * N ε)]
  have hsqrt_rel : (Real.sqrt ε : ℂ) *
      ((Real.sqrt (4 * Real.pi * (N ε : ℝ)) : ℝ) : ℂ) / 2 =
      ((Real.sqrt (Real.pi * ((N ε : ℝ) * ε)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]; congr 1
    have h4 : Real.sqrt (4 * Real.pi * (N ε : ℝ)) = 2 * Real.sqrt (Real.pi * (N ε : ℝ)) := by
      have : 4 * Real.pi * (N ε : ℝ) = 2 ^ 2 * (Real.pi * (N ε : ℝ)) := by ring
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [h4, Real.sqrt_mul Real.pi_pos.le]
    calc
      Real.sqrt ε * (2 * (Real.sqrt Real.pi * Real.sqrt (N ε : ℝ))) / 2
        = Real.sqrt Real.pi * (Real.sqrt (N ε : ℝ) * Real.sqrt ε) := by ring
      _ = Real.sqrt Real.pi * Real.sqrt ((N ε : ℝ) * ε) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      _ = Real.sqrt (Real.pi * ((N ε : ℝ) * ε)) := by rw [← Real.sqrt_mul Real.pi_pos.le]
  have hexp_alg :
      ((Real.exp (-2 * ω ε) : ℝ) : ℂ) *
        Complex.exp ((r₀ : ℂ) * (Complex.exp (I * θ) - 1 - I * θ) / (ε : ℂ) -
          2 * I * (ω ε : ℂ) * θ) =
      (Complex.exp 1)⁻¹ ^ (2 * N ε) *
        Complex.exp ((r₀ : ℂ) * Complex.exp (I * θ) / (ε : ℂ)) /
        (Complex.exp (I * θ)) ^ (2 * N ε) := by
    rw [Complex.ofReal_exp]; push_cast
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
    congr 1
    have h2N : ((2 * N ε : ℕ) : ℂ) = (r₀ : ℂ) / (ε : ℂ) + 2 * (ω ε : ℂ) := by
      have hreal : ((2 * N ε : ℕ) : ℝ) = r₀ / ε + 2 * ω ε := by
        push_cast; rw [hN_eq]; field_simp [hε0]
      exact_mod_cast hreal
    rw [h2N]; field_simp; ring
  have hden_pow : ((r₀ : ℂ) * Complex.exp (I * θ)) ^ (2 * N ε) =
      (r₀ : ℂ) ^ (2 * N ε) * (Complex.exp (I * θ)) ^ (2 * N ε) := mul_pow _ _ _
  have hden_ne : (r₀ : ℂ) ^ (2 * N ε) * (Complex.exp (I * θ)) ^ (2 * N ε) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hr₀c) (pow_ne_zero _ (Complex.exp_ne_zero _))
  have hstirling_den :
      (((2 * (N ε : ℝ) / Real.exp 1) ^ (2 * N ε) *
        Real.sqrt (4 * Real.pi * (N ε : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  calc
    -((a * (((Nat.factorial (2 * N ε) : ℝ) /
              ((2 * (N ε : ℝ) / Real.exp 1) ^ (2 * N ε) *
                Real.sqrt (4 * Real.pi * (N ε : ℝ))) : ℝ) : ℂ) *
            ((Real.sqrt (Real.pi * ((N ε : ℝ) * ε)) : ℝ) : ℂ)) *
          ((((2 * (N ε : ℝ) * ε / r₀) ^ (2 * N ε) * Real.exp (-2 * ω ε) : ℝ) : ℂ) *
            Complex.exp ((r₀ : ℂ) * (Complex.exp (I * θ) - 1 - I * θ) / (ε : ℂ) -
              2 * I * (ω ε : ℂ) * θ)))
      = -(a * (((Nat.factorial (2 * N ε) : ℂ) /
                (((2 * (N ε : ℝ) / Real.exp 1) ^ (2 * N ε) *
                  Real.sqrt (4 * Real.pi * (N ε : ℝ)) : ℝ) : ℂ)) *
              ((Real.sqrt ε : ℂ) *
                ((Real.sqrt (4 * Real.pi * (N ε : ℝ)) : ℝ) : ℂ) / 2))) *
            ((((2 * (N ε : ℝ) * ε / r₀) ^ (2 * N ε) : ℝ) : ℂ) *
              (((Complex.exp 1)⁻¹ ^ (2 * N ε) *
                Complex.exp ((r₀ : ℂ) * Complex.exp (I * θ) / (ε : ℂ)) /
                (Complex.exp (I * θ)) ^ (2 * N ε)))) := by
          rw [hsqrt_rel, ← hexp_alg]; push_cast; ring
    _ = (ε : ℂ) * ((Real.sqrt ε : ℂ) *
          (-(a * (Nat.factorial (2 * N ε) : ℂ) * (ε : ℂ) ^ (2 * N ε - 1) /
            (2 * ((r₀ : ℂ) * Complex.exp (I * θ)) ^ (2 * N ε)))) *
          Complex.exp ((r₀ : ℂ) * Complex.exp (I * θ) / (ε : ℂ))) := by
        rw [hden_pow]; push_cast; simp only [div_pow, mul_pow, inv_pow]; field_simp
        rw [mul_assoc (a * (Nat.factorial (2 * N ε) : ℂ) * (Real.sqrt ε : ℂ)),
          mul_comm (ε : ℂ), hε_pow]
        field_simp
        have hden2 :
            ((N ε : ℂ) ^ (2 * N ε) * ((Real.sqrt (4 * Real.pi * (N ε : ℝ)) : ℝ) : ℂ)) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
            (Complex.ofReal_ne_zero.mpr (by positivity))
        calc
          -(a * (Nat.factorial (2 * N ε) : ℂ) * (N ε : ℂ) ^ (2 * N ε) *
                ((Real.sqrt (4 * Real.pi * (N ε : ℝ)) : ℝ) : ℂ) * (Real.sqrt ε : ℂ) /
              ((N ε : ℂ) ^ (2 * N ε) * ((Real.sqrt (4 * Real.pi * (N ε : ℝ)) : ℝ) : ℂ)))
            = -((a * (Nat.factorial (2 * N ε) : ℂ) * (Real.sqrt ε : ℂ)) *
                ((N ε : ℂ) ^ (2 * N ε) * ((Real.sqrt (4 * Real.pi * (N ε : ℝ)) : ℝ) : ℂ)) /
              ((N ε : ℂ) ^ (2 * N ε) * ((Real.sqrt (4 * Real.pi * (N ε : ℝ)) : ℝ) : ℂ))) := by
              ring
          _ = -(a * (Nat.factorial (2 * N ε) : ℂ) * (Real.sqrt ε : ℂ)) := by
              rw [mul_div_cancel_right₀ _ hden2]

/-- **Simple-pole Gaussian jump integral (resolving the $-2$ sign/factor discrepancy in
`\eqref{eq.RNapp}`, `main.tex:574`)**: for `r₀ > 0`, `ε > 0`, and residue `a : ℂ`,
$$-\frac{a \sqrt{2\pi r_0}}{2\epsilon} \int_{-\infty}^{\infty}
  \mathrm{e}^{-r_0 \vartheta^2 / 2}\,\mathrm{d}\vartheta = -\frac{\pi a}{\epsilon}.$$ -/
theorem gaussian_jump_integral (a : ℂ) {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) :
    -(a * Real.sqrt (2 * Real.pi * r₀) / (2 * (ε : ℂ))) *
      ∫ ϑ : ℝ, Complex.exp (-(r₀ : ℂ) * (ϑ : ℂ) ^ 2 / 2) =
      -(↑Real.pi * a / (ε : ℂ)) := by
  have hint : ∫ ϑ : ℝ, Complex.exp (-(r₀ : ℂ) * (ϑ : ℂ) ^ 2 / 2) =
      (↑Real.pi / ((r₀ : ℂ) / 2)) ^ (1 / 2 : ℂ) := by
    have heq : (fun ϑ : ℝ ↦ Complex.exp (-(r₀ : ℂ) * (ϑ : ℂ) ^ 2 / 2)) =
        fun ϑ : ℝ ↦ Complex.exp (-((r₀ : ℂ) / 2) * (ϑ : ℂ) ^ 2) := by
      ext ϑ; congr 1; ring
    rw [heq]; exact integral_gaussian_complex (by simp [hr₀])
  rw [hint]
  have hdiv : (↑Real.pi / ((r₀ : ℂ) / 2)) = ((2 * Real.pi / r₀ : ℝ) : ℂ) := by
    push_cast; field_simp [hr₀.ne']
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hdiv, hhalf, ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi / r₀),
    ← Real.sqrt_eq_rpow]
  have hprod : Real.sqrt (2 * Real.pi * r₀) * Real.sqrt (2 * Real.pi / r₀) = 2 * Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : (2 * Real.pi * r₀) * (2 * Real.pi / r₀) = (2 * Real.pi) ^ 2 := by
      field_simp [hr₀.ne']
    rw [hmul, Real.sqrt_sq (by positivity)]
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  calc
    -(a * (Real.sqrt (2 * Real.pi * r₀) : ℂ) / (2 * (ε : ℂ))) *
        (Real.sqrt (2 * Real.pi / r₀) : ℂ)
      = -(a * ((Real.sqrt (2 * Real.pi * r₀) * Real.sqrt (2 * Real.pi / r₀) : ℝ) : ℂ) /
          (2 * (ε : ℂ))) := by push_cast; ring
    _ = -(↑Real.pi * a / (ε : ℂ)) := by rw [hprod]; push_cast; field_simp

/-- **Exact Gaussian representation of `rationalPoleJump` (`\eqref{eq.RNapp}`)**:
for `r₀ > 0`, `ε > 0`, and `x : ℝ`, `rationalPoleJump a p ε x` equals the Gaussian Stokes-layer
integral multiplied by the oscillatory exponential factor
$\mathrm{e}^{-\mathrm{i}(x - p)/\epsilon}$. -/
theorem rationalPoleJump_eq_gaussian_integral (a p : ℂ) {r₀ ε : ℝ}
    (hr₀ : 0 < r₀) (hε : 0 < ε) (x : ℝ) :
    rationalPoleJump a p ε x =
      (-(a * Real.sqrt (2 * Real.pi * r₀) / (2 * (ε : ℂ))) *
        ∫ ϑ : ℝ, Complex.exp (-(r₀ : ℂ) * (ϑ : ℂ) ^ 2 / 2)) *
        Complex.exp (-I * ((x : ℂ) - p) / (ε : ℂ)) := by
  rw [gaussian_jump_integral a hr₀ hε, rationalPoleJump_def]

/-- **Exact exponential decay rate in $\mathrm{Im}(p)$ (`main.tex:582`)**:
for `ε > 0` and `x : ℝ`,
$$\left\|-\frac{\pi a}{\epsilon}\mathrm{e}^{-\mathrm{i}(x - p)/\epsilon}\right\| =
  \frac{\pi \|a\|}{\epsilon}\,\mathrm{e}^{-\mathrm{Im}(p)/\epsilon}.$$ -/
theorem norm_rationalPoleJump (a p : ℂ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ‖rationalPoleJump a p ε x‖ = (Real.pi * ‖a‖ / ε) * Real.exp (-p.im / ε) := by
  rw [rationalPoleJump_def, norm_mul, norm_neg, norm_div, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_real, Real.norm_of_nonneg hε.le, Complex.norm_exp]
  congr 2
  have hmul : (-I * ((x : ℂ) - p)).re = -p.im := by
    simp [sub_eq_add_neg]
  calc
    (-I * ((x : ℂ) - p) / (ε : ℂ)).re
      = ((-I * ((x : ℂ) - p)) * ((ε⁻¹ : ℝ) : ℂ)).re := by
        rw [div_eq_mul_inv, Complex.ofReal_inv]
    _ = (-I * ((x : ℂ) - p)).re * ε⁻¹ := Complex.re_mul_ofReal _ _
    _ = -p.im / ε := by rw [hmul, div_eq_mul_inv]

/-- **Upper bound on total rational exponential Stokes contribution (`\eqref{e.AAAuexp}`,
`main.tex:578-582`)**: for `ε > 0` and `x : ℝ`,
$$|\hat{u}_{\mathrm{exp}}(x)| \le
  \sum_{\substack{r \\ \mathrm{Im}(p_r) > 0,\, \mathrm{Re}(p_r) < x}}
    \frac{2\pi \|a_r\|}{\epsilon}\,\mathrm{e}^{-\mathrm{Im}(p_r)/\epsilon}.$$ -/
theorem abs_rationalExpContribution_le {ι : Type*} [Fintype ι]
    (a p : ι → ℂ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |rationalExpContribution a p ε x| ≤
      ∑ r ∈ Finset.univ.filter (fun r ↦ 0 < (p r).im ∧ (p r).re < x),
        (2 * Real.pi * ‖a r‖ / ε) * Real.exp (-(p r).im / ε) := by
  rw [rationalExpContribution_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    2 * |(rationalPoleJump (a r) (p r) ε x).re|
      ≤ 2 * ‖rationalPoleJump (a r) (p r) ε x‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ = 2 * ((Real.pi * ‖a r‖ / ε) * Real.exp (-(p r).im / ε)) := by
        rw [norm_rationalPoleJump (a r) (p r) hε x]
    _ = (2 * Real.pi * ‖a r‖ / ε) * Real.exp (-(p r).im / ε) := by ring

/-- **Monotone exponential suppression for poles farther from the real axis (`main.tex:582`)**:
if `0 < ε`, `(p₁).im ≤ (p₂).im`, and `‖a₂‖ ≤ ‖a₁‖`, then
`‖rationalPoleJump a₂ p₂ ε x‖ ≤ ‖rationalPoleJump a₁ p₁ ε x‖`. -/
theorem norm_rationalPoleJump_anti_im {a₁ a₂ p₁ p₂ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (him : p₁.im ≤ p₂.im) (ha : ‖a₂‖ ≤ ‖a₁‖) (x : ℝ) :
    ‖rationalPoleJump a₂ p₂ ε x‖ ≤ ‖rationalPoleJump a₁ p₁ ε x‖ := by
  rw [norm_rationalPoleJump a₂ p₂ hε x, norm_rationalPoleJump a₁ p₁ hε x]
  refine mul_le_mul ?_ ?_ (Real.exp_nonneg _) (by positivity)
  · gcongr
  · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg him) hε.le)

end Papers.arxiv_2312_07773
