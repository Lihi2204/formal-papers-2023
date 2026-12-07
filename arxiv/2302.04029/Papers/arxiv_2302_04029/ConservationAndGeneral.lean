module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, "Geometrical optics of
   first-passage functionals of random acceleration", arXiv:2302.04029 (v3),
   https://arxiv.org/abs/2302.04029v3, DOI: https://doi.org/10.1103/PhysRevE.107.064122. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2302_04029.ActionAndScaling

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First Integral, Monotonicity, Virial Identities, and Emden-Fowler Reduction

This module formalizes the general properties of optimal paths for arbitrary exponent $n > 0$
of the random-acceleration first-passage functional problem: the fourth-order energy-like
conservation law, vanishing of the integration constant, strict monotonicity of the path and
its derivatives, the universal initial acceleration $\ddot{x}(0) = -\sqrt{2}$, the virial
identity linking $I_n[x]$ and $\int_0^T \ddot{x}^2\,dt$, the repaired alternative formulas for
$\alpha_n$, and the reduction of the conservation law to the second-order Emden-Fowler equation.

## Main declarations

- `Papers.arxiv_2302_04029.conservedQuantity`: the first integral
  $C(t) = \dot{x}(t)\dddot{x}(t) - \frac{1}{2}\ddot{x}(t)^2 + x(t)^n$.
- `Papers.arxiv_2302_04029.hasDerivAt_conservedQuantity_zero`,
  `Papers.arxiv_2302_04029.conservedQuantity_eq_const`,
  `Papers.arxiv_2302_04029.conservedQuantity_eq_zero`: conservation along Euler-Lagrange
  solutions and vanishing of the constant for $n > 0$.
- `Papers.arxiv_2302_04029.iteratedDeriv_four_neg`,
  `Papers.arxiv_2302_04029.iteratedDeriv_three_pos`,
  `Papers.arxiv_2302_04029.iteratedDeriv_two_neg`,
  `Papers.arxiv_2302_04029.deriv_neg_on_Ioc`,
  `Papers.arxiv_2302_04029.strictAntiOn_optimal_path`: strict sign and monotonicity chain.
- `Papers.arxiv_2302_04029.initial_accel_eq_neg_sqrt_two`: universal initial acceleration
  $\ddot{x}(0) = -\sqrt{2}$ for all $n > 0$.
- `Papers.arxiv_2302_04029.firstPassageFunctional_eq_three_halves_accel_sq`,
  `Papers.arxiv_2302_04029.alphaFactor_eq_one_sixth_pow_four`,
  `Papers.arxiv_2302_04029.alphaFactor_eq_27_div_32_pow_four`: virial identity and
  equivalent formulas for $\alpha_n$.
- `Papers.arxiv_2302_04029.emden_fowler_reduction`: reduction of the zero-constant first
  integral to $z''(x) = -\frac{3}{2} x^n z(x)^{-5/3}$ for $z(x) = (-\dot{x})^{3/2}$.

## Source correspondence

Formalizes Section III.A (, Eqs. --
) and Footnote `\bibitem{Emden}` of Baruch Meerson,
*Geometrical optics of first-passage functionals of random acceleration*,
`arXiv:2302.04029v3` (`M6.tex`).

## Formalization Notes

In Eq.  of `arXiv:2302.04029v3`, the first alternative expression
for $\alpha_n$ is printed with exponent $3$,
$\frac{1}{6}\left[\int_0^{T_*} x^n(t)\,dt\right]^3$, rather than exponent $4$; substituting
$\int_0^{T_*} \ddot{x}^2\,dt = \frac{2}{3}\int_0^{T_*} x^n\,dt$ into Eq.
gives $\alpha_n = \frac{1}{6}\left[\int_0^{T_*} x^n(t)\,dt\right]^4$, proved in
`alphaFactor_eq_one_sixth_pow_four`.
-/

@[expose] public section

namespace Papers.arxiv_2302_04029

open MeasureTheory Set Filter
open scoped Topology

/-! ### Conservation Law -/

/-- The energy-like first integral of the fourth-order Euler-Lagrange equation:
$C(t) = \dot{x}(t)\dddot{x}(t) - \frac{1}{2}\ddot{x}(t)^2 + x(t)^n$. -/
noncomputable def conservedQuantity (n : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv x t * iteratedDeriv 3 x t - (1 / 2) * (iteratedDeriv 2 x t) ^ 2 + (x t) ^ n

lemma conservedQuantity_def (n : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    conservedQuantity n x t =
      deriv x t * iteratedDeriv 3 x t - (1 / 2) * (iteratedDeriv 2 x t) ^ 2 + (x t) ^ n := rfl

private lemma contDiffAt_iteratedDeriv_add {f : ℝ → ℝ} {t : ℝ} :
    ∀ (k m : ℕ), ContDiffAt ℝ ((k + m : ℕ) : WithTop ℕ∞) f t →
      ContDiffAt ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) t
  | 0, m, h => by simpa only [zero_add, iteratedDeriv_zero] using h
  | k + 1, m, h => by
      have h' : ContDiffAt ℝ (((k + m : ℕ) + 1 : ℕ) : WithTop ℕ∞) f t := by
        have heq : ((k + 1 + m : ℕ) : WithTop ℕ∞) = (((k + m : ℕ) + 1 : ℕ) : WithTop ℕ∞) := by
          norm_cast
          omega
        rwa [heq] at h
      obtain ⟨f', ⟨u, hu, hf'eq⟩, hf'cd⟩ := contDiffAt_succ_iff_hasFDerivAt.mp h'
      have hd_eq : deriv f =ᶠ[𝓝 t] fun y ↦ f' y 1 :=
        Filter.eventually_of_mem hu fun y hy ↦ (hf'eq y hy).hasDerivAt.deriv
      have hd : ContDiffAt ℝ ((k + m : ℕ) : WithTop ℕ∞) (deriv f) t :=
        (hf'cd.clm_apply contDiffAt_const).congr_of_eventuallyEq hd_eq
      rw [iteratedDeriv_succ']
      exact contDiffAt_iteratedDeriv_add k m hd

private lemma differentiableAt_iteratedDeriv_of_contDiffAt {N k : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f t) (hk : k < N) :
    DifferentiableAt ℝ (iteratedDeriv k f) t := by
  have hle : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ (N : WithTop ℕ∞) := by
    norm_cast
  have h1 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f t := hf.of_le hle
  exact (contDiffAt_iteratedDeriv_add k 1 h1).differentiableAt (by simp)

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn_four {T : ℝ} {x : ℝ → ℝ}
    (hC4 : ContDiffOn ℝ 4 x (Ioo 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) (k : ℕ) (hk : k ≤ 3) :
    HasDerivAt (iteratedDeriv k x) (iteratedDeriv (k + 1) x t) t := by
  have hAt : ContDiffAt ℝ (4 : ℕ) x t := hC4.contDiffAt (Ioo_mem_nhds ht.1 ht.2)
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k x) t :=
    differentiableAt_iteratedDeriv_of_contDiffAt hAt (by omega)
  simpa only [iteratedDeriv_succ] using hdiff.hasDerivAt

/-- Along any solution of $x^{(4)} + n x^{n-1} = 0$ with $x(t) > 0$, the conserved quantity has
zero derivative at $t$. -/
theorem hasDerivAt_conservedQuantity_zero {n t : ℝ} {x : ℝ → ℝ}
    (hx0 : DifferentiableAt ℝ x t) (hx1 : DifferentiableAt ℝ (deriv x) t)
    (hx2 : DifferentiableAt ℝ (iteratedDeriv 2 x) t)
    (hx3 : DifferentiableAt ℝ (iteratedDeriv 3 x) t)
    (hpos : 0 < x t) (hel : iteratedDeriv 4 x t + n * (x t) ^ (n - 1) = 0) :
    HasDerivAt (conservedQuantity n x) 0 t := by
  have hd0 : HasDerivAt x (deriv x t) t := hx0.hasDerivAt
  have hd1 : HasDerivAt (deriv x) (iteratedDeriv 2 x t) t := by
    have h := hx1.hasDerivAt
    rwa [show deriv (deriv x) t = iteratedDeriv 2 x t by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
  have hd2 : HasDerivAt (iteratedDeriv 2 x) (iteratedDeriv 3 x t) t := by
    simpa only [iteratedDeriv_succ] using hx2.hasDerivAt
  have hd3 : HasDerivAt (iteratedDeriv 3 x) (iteratedDeriv 4 x t) t := by
    simpa only [iteratedDeriv_succ] using hx3.hasDerivAt
  have hmul : HasDerivAt (fun s ↦ deriv x s * iteratedDeriv 3 x s)
      (iteratedDeriv 2 x t * iteratedDeriv 3 x t + deriv x t * iteratedDeriv 4 x t) t :=
    hd1.mul hd3
  have hsq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (iteratedDeriv 2 x s) ^ 2)
      ((1 / 2 : ℝ) * (2 * (iteratedDeriv 2 x t) ^ (2 - 1) * iteratedDeriv 3 x t)) t :=
    (hd2.pow 2).const_mul (1 / 2)
  have hpow : HasDerivAt (fun s ↦ (x s) ^ n) (n * (x t) ^ (n - 1) * deriv x t) t := by
    have hr := (Real.hasDerivAt_rpow_const (p := n) (Or.inl (ne_of_gt hpos))).comp t hd0
    simpa only [Function.comp_def] using hr
  have hcomb : HasDerivAt (conservedQuantity n x)
      ((iteratedDeriv 2 x t * iteratedDeriv 3 x t + deriv x t * iteratedDeriv 4 x t) -
        (1 / 2 : ℝ) * (2 * (iteratedDeriv 2 x t) ^ (2 - 1) * iteratedDeriv 3 x t) +
        n * (x t) ^ (n - 1) * deriv x t) t :=
    (hmul.sub hsq).add hpow
  refine hcomb.congr_deriv ?_
  have hval :
      (iteratedDeriv 2 x t * iteratedDeriv 3 x t + deriv x t * iteratedDeriv 4 x t) -
        (1 / 2 : ℝ) * (2 * (iteratedDeriv 2 x t) ^ (2 - 1) * iteratedDeriv 3 x t) +
        n * (x t) ^ (n - 1) * deriv x t =
      deriv x t * (iteratedDeriv 4 x t + n * (x t) ^ (n - 1)) := by ring
  rw [hval, hel, mul_zero]

/-- For $n \ge 0$ and a $C^4(0, T) \cap C^3[0, T]$ positive solution of the Euler-Lagrange
equation on $(0, T)$, `conservedQuantity n x` is constant on $[0, T]$. -/
theorem conservedQuantity_eq_const {n T : ℝ} (hn : 0 ≤ n) {x : ℝ → ℝ}
    (hpos : PositiveOnOpen T x) (hel : SatisfiesEL n T x)
    (hC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T))
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    conservedQuantity n x t = conservedQuantity n x s := by
  have hc0 : ContinuousOn x (Icc 0 T) := by
    simpa only [iteratedDeriv_zero] using hcont 0 (by omega)
  have hc1 : ContinuousOn (deriv x) (Icc 0 T) := by
    simpa only [iteratedDeriv_one] using hcont 1 (by omega)
  have hc2 : ContinuousOn (iteratedDeriv 2 x) (Icc 0 T) := hcont 2 (by omega)
  have hc3 : ContinuousOn (iteratedDeriv 3 x) (Icc 0 T) := hcont 3 (by omega)
  have hcpow : ContinuousOn (fun u ↦ (x u) ^ n) (Icc 0 T) :=
    (Real.continuous_rpow_const hn).comp_continuousOn hc0
  have hcC : ContinuousOn (conservedQuantity n x) (Icc 0 T) :=
    ((hc1.mul hc3).sub (continuousOn_const.mul (hc2.pow 2))).add hcpow
  have hhas : ∀ u ∈ interior (Icc 0 T), HasDerivAt (conservedQuantity n x) 0 u := by
    intro u hu
    rw [interior_Icc] at hu
    have hAt : ContDiffAt ℝ (4 : ℕ) x u := hC4.contDiffAt (Ioo_mem_nhds hu.1 hu.2)
    have hd0 : DifferentiableAt ℝ x u := by
      simpa only [iteratedDeriv_zero] using
        differentiableAt_iteratedDeriv_of_contDiffAt hAt (by omega : 0 < 4)
    have hd1 : DifferentiableAt ℝ (deriv x) u := by
      simpa only [iteratedDeriv_one] using
        differentiableAt_iteratedDeriv_of_contDiffAt hAt (by omega : 1 < 4)
    have hd2 : DifferentiableAt ℝ (iteratedDeriv 2 x) u :=
      differentiableAt_iteratedDeriv_of_contDiffAt hAt (by omega : 2 < 4)
    have hd3 : DifferentiableAt ℝ (iteratedDeriv 3 x) u :=
      differentiableAt_iteratedDeriv_of_contDiffAt hAt (by omega : 3 < 4)
    exact hasDerivAt_conservedQuantity_zero hd0 hd1 hd2 hd3 (hpos u hu) (hel u hu)
  have hderiv : ∀ u ∈ interior (Icc 0 T), deriv (conservedQuantity n x) u = 0 :=
    fun u hu ↦ (hhas u hu).deriv
  have hdiff : DifferentiableOn ℝ (conservedQuantity n x) (interior (Icc 0 T)) :=
    fun u hu ↦ (hhas u hu).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (conservedQuantity n x) (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hcC hdiff (fun u hu ↦ by rw [hderiv u hu])
  have hanti : AntitoneOn (conservedQuantity n x) (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcC hdiff (fun u hu ↦ by rw [hderiv u hu])
  rcases le_total t s with hts | hst
  · exact le_antisymm (hmono ht hs hts) (hanti ht hs hts)
  · exact le_antisymm (hanti hs ht hst) (hmono hs ht hst)

/-- For $n > 0$, the free-endpoint boundary conditions $x(T) = \ddot{x}(T) = \dddot{x}(T) = 0$
force the conservation constant to vanish: `conservedQuantity n x t = 0` on $[0, T]$. -/
theorem conservedQuantity_eq_zero {n T : ℝ} (hn : 0 < n) (hT : 0 < T) {x : ℝ → ℝ}
    (hpos : PositiveOnOpen T x) (hel : SatisfiesEL n T x)
    (hfix : SatisfiesFixedBC T x) (hnat : SatisfiesNaturalBC T x)
    (hfree : SatisfiesFreeTimeBC T x)
    (hC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    conservedQuantity n x t = 0 := by
  have hTmem : T ∈ Icc 0 T := ⟨le_of_lt hT, le_refl T⟩
  rw [conservedQuantity_eq_const (le_of_lt hn) hpos hel hC4 hcont ht hTmem,
    conservedQuantity_def, hfix.2.2, hnat, hfree, Real.zero_rpow (ne_of_gt hn)]
  ring

/-! ### Strict Sign and Monotonicity Chain -/

/-- For $n > 0$, any positive solution of the Euler-Lagrange equation satisfies
$x^{(4)}(t) < 0$ on $(0, T)$. -/
theorem iteratedDeriv_four_neg {n T : ℝ} (hn : 0 < n) {x : ℝ → ℝ}
    (hpos : PositiveOnOpen T x) (hel : SatisfiesEL n T x)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    iteratedDeriv 4 x t < 0 := by
  have h := hel t ht
  have hxpow : 0 < (x t) ^ (n - 1) := Real.rpow_pos_of_pos (hpos t ht) (n - 1)
  have hprod : 0 < n * (x t) ^ (n - 1) := mul_pos hn hxpow
  linarith

/-- For $n > 0$, $\dddot{x}$ is strictly decreasing on $[0, T]$ and strictly positive on
$[0, T)$ when $\dddot{x}(T) = 0$. -/
theorem iteratedDeriv_three_pos {n T : ℝ} (hn : 0 < n) (hT : 0 < T) {x : ℝ → ℝ}
    (hpos : PositiveOnOpen T x) (hel : SatisfiesEL n T x)
    (hfree : SatisfiesFreeTimeBC T x)
    (hC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 < iteratedDeriv 3 x t := by
  have hanti : StrictAntiOn (iteratedDeriv 3 x) (Icc 0 T) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 T) (hcont 3 (by omega)) ?_
    intro u hu
    rw [interior_Icc] at hu
    have hd := hasDerivAt_iteratedDeriv_of_contDiffOn_four hC4 hu 3 (by omega)
    rw [hd.deriv]
    exact iteratedDeriv_four_neg hn hpos hel hu
  have hTmem : T ∈ Icc 0 T := ⟨le_of_lt hT, le_refl T⟩
  have htmem : t ∈ Icc 0 T := ⟨ht.1, le_of_lt ht.2⟩
  have hlt := hanti htmem hTmem ht.2
  rwa [hfree] at hlt

/-- For $n > 0$, $\ddot{x}$ is strictly increasing on $[0, T]$ and strictly negative on
$[0, T)$ when $\ddot{x}(T) = \dddot{x}(T) = 0$. -/
theorem iteratedDeriv_two_neg {n T : ℝ} (hn : 0 < n) (hT : 0 < T) {x : ℝ → ℝ}
    (hpos : PositiveOnOpen T x) (hel : SatisfiesEL n T x)
    (hnat : SatisfiesNaturalBC T x) (hfree : SatisfiesFreeTimeBC T x)
    (hC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    iteratedDeriv 2 x t < 0 := by
  have hmono : StrictMonoOn (iteratedDeriv 2 x) (Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 T) (hcont 2 (by omega)) ?_
    intro u hu
    rw [interior_Icc] at hu
    have hd := hasDerivAt_iteratedDeriv_of_contDiffOn_four hC4 hu 2 (by omega)
    rw [hd.deriv]
    exact iteratedDeriv_three_pos hn hT hpos hel hfree hC4 hcont ⟨le_of_lt hu.1, hu.2⟩
  have hTmem : T ∈ Icc 0 T := ⟨le_of_lt hT, le_refl T⟩
  have htmem : t ∈ Icc 0 T := ⟨ht.1, le_of_lt ht.2⟩
  have hlt := hmono htmem hTmem ht.2
  rwa [hnat] at hlt

/-- For $n > 0$, $\dot{x}$ is strictly decreasing on $[0, T]$ and strictly negative on
$(0, T]$ when $\dot{x}(0) = \ddot{x}(T) = \dddot{x}(T) = 0$. -/
theorem deriv_neg_on_Ioc {n T : ℝ} (hn : 0 < n) (hT : 0 < T) {x : ℝ → ℝ}
    (hpos : PositiveOnOpen T x) (hel : SatisfiesEL n T x)
    (hfix : SatisfiesFixedBC T x) (hnat : SatisfiesNaturalBC T x)
    (hfree : SatisfiesFreeTimeBC T x)
    (hC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    deriv x t < 0 := by
  have hc1 : ContinuousOn (deriv x) (Icc 0 T) := by
    simpa only [iteratedDeriv_one] using hcont 1 (by omega)
  have hanti : StrictAntiOn (deriv x) (Icc 0 T) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 T) hc1 ?_
    intro u hu
    rw [interior_Icc] at hu
    have hd := hasDerivAt_iteratedDeriv_of_contDiffOn_four hC4 hu 1 (by omega)
    rw [iteratedDeriv_one] at hd
    rw [hd.deriv]
    exact iteratedDeriv_two_neg hn hT hpos hel hnat hfree hC4 hcont ⟨le_of_lt hu.1, hu.2⟩
  have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_refl 0, le_of_lt hT⟩
  have htmem : t ∈ Icc 0 T := ⟨le_of_lt ht.1, ht.2⟩
  have hlt := hanti h0mem htmem ht.1
  rwa [hfix.2.1] at hlt

/-- For $n > 0$, the optimal path $x$ is strictly decreasing on $[0, T]$. -/
theorem strictAntiOn_optimal_path {n T : ℝ} (hn : 0 < n) (hT : 0 < T) {x : ℝ → ℝ}
    (hpos : PositiveOnOpen T x) (hel : SatisfiesEL n T x)
    (hfix : SatisfiesFixedBC T x) (hnat : SatisfiesNaturalBC T x)
    (hfree : SatisfiesFreeTimeBC T x)
    (hC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T)) :
    StrictAntiOn x (Icc 0 T) := by
  have hc0 : ContinuousOn x (Icc 0 T) := by
    simpa only [iteratedDeriv_zero] using hcont 0 (by omega)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 T) hc0 ?_
  intro u hu
  rw [interior_Icc] at hu
  exact deriv_neg_on_Ioc hn hT hpos hel hfix hnat hfree hC4 hcont ⟨hu.1, le_of_lt hu.2⟩

/-! ### Universal Initial Acceleration -/

/-- Universal initial acceleration: for every $n > 0$, the optimal path satisfies
$\ddot{x}(0) = -\sqrt{2}$. -/
theorem initial_accel_eq_neg_sqrt_two {n T : ℝ} (hn : 0 < n) (hT : 0 < T) {x : ℝ → ℝ}
    (hpos : PositiveOnOpen T x) (hel : SatisfiesEL n T x)
    (hfix : SatisfiesFixedBC T x) (hnat : SatisfiesNaturalBC T x)
    (hfree : SatisfiesFreeTimeBC T x)
    (hC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T)) :
    iteratedDeriv 2 x 0 = -Real.sqrt 2 := by
  have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_refl 0, le_of_lt hT⟩
  have hC0 := conservedQuantity_eq_zero hn hT hpos hel hfix hnat hfree hC4 hcont h0mem
  rw [conservedQuantity_def, hfix.1, hfix.2.1, Real.one_rpow] at hC0
  have hsq : (iteratedDeriv 2 x 0) ^ 2 = 2 := by linarith
  have hneg : iteratedDeriv 2 x 0 < 0 :=
    iteratedDeriv_two_neg hn hT hpos hel hnat hfree hC4 hcont ⟨le_refl 0, hT⟩
  have hpos_neg : 0 ≤ -iteratedDeriv 2 x 0 := by linarith
  have hsq' : (-iteratedDeriv 2 x 0) ^ 2 = 2 := by linarith
  have hsqrt : Real.sqrt ((-iteratedDeriv 2 x 0) ^ 2) = Real.sqrt 2 := congrArg Real.sqrt hsq'
  rw [Real.sqrt_sq hpos_neg] at hsqrt
  linarith

/-! ### Virial Identity and Repaired Alternative Forms of $\alpha_n$ -/

/-- Virial identity: for every $n > 0$, integrating the zero-constant conservation law and
integrating $\dot{x}\dddot{x}$ by parts yields
$\int_0^T x(t)^n\,dt = \frac{3}{2} \int_0^T \ddot{x}(t)^2\,dt$. -/
theorem firstPassageFunctional_eq_three_halves_accel_sq {n T : ℝ} (hn : 0 < n) (hT : 0 < T)
    {x : ℝ → ℝ} (hpos : PositiveOnOpen T x) (hel : SatisfiesEL n T x)
    (hfix : SatisfiesFixedBC T x) (hnat : SatisfiesNaturalBC T x)
    (hfree : SatisfiesFreeTimeBC T x)
    (hC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T)) :
    firstPassageFunctional n T x = (3 / 2) * ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t) ^ 2 := by
  have hc1 : ContinuousOn (deriv x) (Icc 0 T) := by
    simpa only [iteratedDeriv_one] using hcont 1 (by omega)
  have hc2 : ContinuousOn (iteratedDeriv 2 x) (Icc 0 T) := hcont 2 (by omega)
  have hc3 : ContinuousOn (iteratedDeriv 3 x) (Icc 0 T) := hcont 3 (by omega)
  have hFcont : ContinuousOn (fun t ↦ deriv x t * iteratedDeriv 2 x t) (Icc 0 T) := hc1.mul hc2
  have hFderiv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ deriv x s * iteratedDeriv 2 x s)
        ((iteratedDeriv 2 x t) ^ 2 + deriv x t * iteratedDeriv 3 x t) t := by
    intro t ht
    have hd1 := hasDerivAt_iteratedDeriv_of_contDiffOn_four hC4 ht 1 (by omega)
    rw [iteratedDeriv_one] at hd1
    have hd2 := hasDerivAt_iteratedDeriv_of_contDiffOn_four hC4 ht 2 (by omega)
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hint_sq : IntervalIntegrable (fun t ↦ (iteratedDeriv 2 x t) ^ 2) volume 0 T :=
    (hc2.pow 2).intervalIntegrable_of_Icc (le_of_lt hT)
  have hint_prod : IntervalIntegrable (fun t ↦ deriv x t * iteratedDeriv 3 x t) volume 0 T :=
    (hc1.mul hc3).intervalIntegrable_of_Icc (le_of_lt hT)
  have hftc : ∫ t in (0 : ℝ)..T,
        ((iteratedDeriv 2 x t) ^ 2 + deriv x t * iteratedDeriv 3 x t) =
      deriv x T * iteratedDeriv 2 x T - deriv x 0 * iteratedDeriv 2 x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hT) hFcont hFderiv
      (hint_sq.add hint_prod)
  rw [hnat, hfix.2.1, mul_zero, zero_mul, sub_self,
    intervalIntegral.integral_add hint_sq hint_prod] at hftc
  have hibp : ∫ t in (0 : ℝ)..T, deriv x t * iteratedDeriv 3 x t =
      -∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t) ^ 2 := by linarith
  have hcongr : ∫ t in (0 : ℝ)..T, (x t) ^ n =
      ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * (iteratedDeriv 2 x t) ^ 2 -
        deriv x t * iteratedDeriv 3 x t) := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hT)] at ht
    have hC0 := conservedQuantity_eq_zero hn hT hpos hel hfix hnat hfree hC4 hcont ht
    rw [conservedQuantity_def] at hC0
    linarith
  rw [firstPassageFunctional_def, hcongr,
    intervalIntegral.integral_sub (hint_sq.const_mul (1 / 2)) hint_prod,
    intervalIntegral.integral_const_mul, hibp]
  ring

/-- Repaired first alternative formula for $\alpha_n$ (Eq.  with
exponent $4$ instead of printed $3$):
$\alpha_n = \frac{1}{6} \left[\int_0^T x(t)^n\,dt\right]^4$. -/
theorem alphaFactor_eq_one_sixth_pow_four {n T : ℝ} (hn : 0 < n) (hT : 0 < T) {x : ℝ → ℝ}
    (hpos : PositiveOnOpen T x) (hel : SatisfiesEL n T x)
    (hfix : SatisfiesFixedBC T x) (hnat : SatisfiesNaturalBC T x)
    (hfree : SatisfiesFreeTimeBC T x)
    (hC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T)) :
    alphaFactor n T x = (1 / 6) * (firstPassageFunctional n T x) ^ 4 := by
  have hvir := firstPassageFunctional_eq_three_halves_accel_sq hn hT hpos hel hfix hnat hfree
    hC4 hcont
  rw [alphaFactor_def]
  have hJ : ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t) ^ 2 =
      (2 / 3) * firstPassageFunctional n T x := by linarith
  rw [hJ]
  ring

/-- Second alternative formula for $\alpha_n$ (Eq. ):
$\alpha_n = \frac{27}{32} \left[\int_0^T \ddot{x}(t)^2\,dt\right]^4$. -/
theorem alphaFactor_eq_27_div_32_pow_four {n T : ℝ} (hn : 0 < n) (hT : 0 < T) {x : ℝ → ℝ}
    (hpos : PositiveOnOpen T x) (hel : SatisfiesEL n T x)
    (hfix : SatisfiesFixedBC T x) (hnat : SatisfiesNaturalBC T x)
    (hfree : SatisfiesFreeTimeBC T x)
    (hC4 : ContDiffOn ℝ 4 x (Ioo 0 T))
    (hcont : ∀ k ≤ 3, ContinuousOn (iteratedDeriv k x) (Icc 0 T)) :
    alphaFactor n T x = (27 / 32) * (∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t) ^ 2) ^ 4 := by
  have hvir := firstPassageFunctional_eq_three_halves_accel_sq hn hT hpos hel hfix hnat hfree
    hC4 hcont
  rw [alphaFactor_def, hvir]
  ring

/-! ### Emden-Fowler Reduction -/

/-- Emden-Fowler reduction (Footnote `\bibitem{Emden}`): if $x$ satisfies the zero-constant
conservation law at $t$ with $\dot{x}(t) < 0$ and $v(x(s)) = -\dot{x}(s)$ near $t$, then
$z(u) = v(u)^{3/2}$ satisfies $z''(x(t)) = -\frac{3}{2} x(t)^n z(x(t))^{-5/3}$. -/
theorem emden_fowler_reduction {n t : ℝ} {x v : ℝ → ℝ}
    (hcons : conservedQuantity n x t = 0) (hdx : deriv x t < 0)
    (hx : ContDiffAt ℝ 3 x t) (hv : ContDiffAt ℝ 2 v (x t))
    (hvx : (fun s ↦ v (x s)) =ᶠ[𝓝 t] (fun s ↦ -deriv x s)) :
    iteratedDeriv 2 (fun u ↦ (v u) ^ ((3 : ℝ) / 2)) (x t) =
      -(3 / 2) * (x t) ^ n * ((v (x t)) ^ ((3 : ℝ) / 2)) ^ (-(5 : ℝ) / 3) := by
  set y := x t
  set z : ℝ → ℝ := fun u ↦ (v u) ^ ((3 : ℝ) / 2)
  have hv_eq_t : v y = -deriv x t := hvx.eq_of_nhds
  have hv_pos : 0 < v y := by linarith
  have hx_cont : ContinuousAt x t := hx.continuousAt
  have hv_diff_nhds : ∀ᶠ u in 𝓝 y, DifferentiableAt ℝ v u :=
    (hv.eventually (by norm_num)).mono fun u hu ↦ hu.differentiableAt (by norm_num)
  have hx_diff_nhds : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ x s :=
    (hx.eventually (by norm_num)).mono fun s hs ↦ hs.differentiableAt (by norm_num)
  have hdx_diff_nhds : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv x) s :=
    (hx.eventually (by norm_num)).mono fun s hs ↦ by
      simpa only [iteratedDeriv_one] using
        differentiableAt_iteratedDeriv_of_contDiffAt (N := 3) hs (by omega : 1 < 3)
  have hddx_diff : DifferentiableAt ℝ (iteratedDeriv 2 x) t :=
    differentiableAt_iteratedDeriv_of_contDiffAt (N := 3) hx (by omega : 2 < 3)
  have hdv_diff : DifferentiableAt ℝ (deriv v) y := by
    simpa only [iteratedDeriv_one] using
      differentiableAt_iteratedDeriv_of_contDiffAt (N := 2) hv (by omega : 1 < 2)
  have h1_nhds : (fun s ↦ deriv v (x s) * deriv x s) =ᶠ[𝓝 t]
      (fun s ↦ -iteratedDeriv 2 x s) := by
    have hcomp_diff : ∀ᶠ s in 𝓝 t,
        HasDerivAt (fun r ↦ v (x r)) (deriv v (x s) * deriv x s) s := by
      filter_upwards [hx_cont.eventually hv_diff_nhds, hx_diff_nhds] with s hvs hxs
      exact hvs.hasDerivAt.comp s hxs.hasDerivAt
    have hneg_diff : ∀ᶠ s in 𝓝 t,
        HasDerivAt (fun r ↦ -deriv x r) (-iteratedDeriv 2 x s) s := by
      filter_upwards [hdx_diff_nhds] with s hds
      have h := hds.hasDerivAt.neg
      rwa [show deriv (deriv x) s = iteratedDeriv 2 x s by
        rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
    filter_upwards [hvx.deriv, hcomp_diff, hneg_diff] with s hdeq h1 h2
    rw [← h1.deriv, hdeq, h2.deriv]
  have hddx_nhds : (fun s ↦ iteratedDeriv 2 x s) =ᶠ[𝓝 t]
      (fun s ↦ v (x s) * deriv v (x s)) := by
    filter_upwards [h1_nhds, hvx] with s h1 hs
    have hdx_s : deriv x s = -v (x s) := by linarith
    rw [hdx_s] at h1
    linarith
  have hddx_t : iteratedDeriv 2 x t = v y * deriv v y := hddx_nhds.eq_of_nhds
  have hdddx_t : iteratedDeriv 3 x t =
      -v y * ((deriv v y) ^ 2 + v y * iteratedDeriv 2 v y) := by
    have h_lhs : HasDerivAt (iteratedDeriv 2 x) (iteratedDeriv 3 x t) t := by
      simpa only [iteratedDeriv_succ] using hddx_diff.hasDerivAt
    have h_vx : HasDerivAt (fun s ↦ v (x s)) (deriv v y * deriv x t) t :=
      (hv.differentiableAt (by norm_num)).hasDerivAt.comp t
        (hx.differentiableAt (by norm_num)).hasDerivAt
    have h_dvx : HasDerivAt (fun s ↦ deriv v (x s)) (iteratedDeriv 2 v y * deriv x t) t := by
      have h := hdv_diff.hasDerivAt
      rw [show deriv (deriv v) y = iteratedDeriv 2 v y by
        rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
      exact h.comp t (hx.differentiableAt (by norm_num)).hasDerivAt
    have h_rhs : HasDerivAt (fun s ↦ v (x s) * deriv v (x s))
        ((deriv v y * deriv x t) * deriv v y +
          v y * (iteratedDeriv 2 v y * deriv x t)) t :=
      h_vx.mul h_dvx
    have h_eq : iteratedDeriv 3 x t =
        (deriv v y * deriv x t) * deriv v y + v y * (iteratedDeriv 2 v y * deriv x t) := by
      rw [← h_lhs.deriv, hddx_nhds.deriv.eq_of_nhds, h_rhs.deriv]
    rw [h_eq, show deriv x t = -v y by linarith]
    ring
  have hcons_v : (1 / 2 : ℝ) * (v y) ^ 2 * (deriv v y) ^ 2 +
      (v y) ^ 3 * iteratedDeriv 2 v y = -y ^ n := by
    rw [conservedQuantity_def, show deriv x t = -v y by linarith, hddx_t, hdddx_t] at hcons
    linarith
  have hv_pos_nhds : ∀ᶠ u in 𝓝 y, 0 < v u :=
    hv.continuousAt.eventually (Ioi_mem_nhds hv_pos)
  have hdz_nhds : (fun u ↦ deriv z u) =ᶠ[𝓝 y]
      (fun u ↦ ((3 : ℝ) / 2) * (v u) ^ ((1 : ℝ) / 2) * deriv v u) := by
    filter_upwards [hv_pos_nhds, hv_diff_nhds] with u hupos hudiff
    have hr := (Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2)
      (Or.inl (ne_of_gt hupos))).comp u hudiff.hasDerivAt
    have hexp : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
    rw [hexp] at hr
    exact hr.deriv
  have hd_v_half : HasDerivAt (fun u ↦ (v u) ^ ((1 : ℝ) / 2))
      (((1 : ℝ) / 2) * (v y) ^ (-(1 : ℝ) / 2) * deriv v y) y := by
    have hr := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2)
      (Or.inl (ne_of_gt hv_pos))).comp y (hv.differentiableAt (by norm_num)).hasDerivAt
    have hexp : (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 := by norm_num
    rw [hexp] at hr
    exact hr
  have hd_dv : HasDerivAt (deriv v) (iteratedDeriv 2 v y) y := by
    have h := hdv_diff.hasDerivAt
    rwa [show deriv (deriv v) y = iteratedDeriv 2 v y by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
  have hddz : HasDerivAt (fun u ↦ ((3 : ℝ) / 2) * (v u) ^ ((1 : ℝ) / 2) * deriv v u)
      (((3 : ℝ) / 2) * (((1 : ℝ) / 2) * (v y) ^ (-(1 : ℝ) / 2) * deriv v y) * deriv v y +
        ((3 : ℝ) / 2) * (v y) ^ ((1 : ℝ) / 2) * iteratedDeriv 2 v y) y :=
    (hd_v_half.const_mul ((3 : ℝ) / 2)).mul hd_dv
  have hddz_val : iteratedDeriv 2 z y =
      ((3 : ℝ) / 2) * (((1 : ℝ) / 2) * (v y) ^ (-(1 : ℝ) / 2) * deriv v y) * deriv v y +
        ((3 : ℝ) / 2) * (v y) ^ ((1 : ℝ) / 2) * iteratedDeriv 2 v y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdz_nhds.deriv.eq_of_nhds, hddz.deriv]
  have hzpow : ((v y) ^ ((3 : ℝ) / 2)) ^ (-(5 : ℝ) / 3) = (v y) ^ (-(5 : ℝ) / 2) := by
    rw [← Real.rpow_mul (le_of_lt hv_pos)]
    congr 1
    norm_num
  have hp1 : (v y) ^ (-(5 : ℝ) / 2) * (v y) ^ (2 : ℕ) = (v y) ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (v y) 2, ← Real.rpow_add hv_pos]
    congr 1
    norm_num
  have hp2 : (v y) ^ (-(5 : ℝ) / 2) * (v y) ^ (3 : ℕ) = (v y) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (v y) 3, ← Real.rpow_add hv_pos]
    congr 1
    norm_num
  rw [hddz_val, hzpow]
  calc
    (3 / 2 : ℝ) * ((1 / 2) * (v y) ^ (-(1 : ℝ) / 2) * deriv v y) * deriv v y +
        (3 / 2) * (v y) ^ ((1 : ℝ) / 2) * iteratedDeriv 2 v y
      = (3 / 2) * (v y) ^ (-(5 : ℝ) / 2) *
          ((1 / 2) * (v y) ^ 2 * (deriv v y) ^ 2 + (v y) ^ 3 * iteratedDeriv 2 v y) := by
        rw [← hp1, ← hp2]
        ring
    _ = (3 / 2) * (v y) ^ (-(5 : ℝ) / 2) * (-y ^ n) := by rw [hcons_v]
    _ = -(3 / 2) * y ^ n * (v y) ^ (-(5 : ℝ) / 2) := by ring

end Papers.arxiv_2302_04029
