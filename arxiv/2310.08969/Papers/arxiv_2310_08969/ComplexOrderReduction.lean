module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Generalization of splitting methods based on modified
   potentials to nonlinear evolution equations of parabolic and Schr\"odinger type",
   arXiv:2310.08969, https://arxiv.org/abs/2310.08969. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2310_08969.SplittingMethods

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order Reduction of Complex Splitting Methods for Cubic Nonlinearity

This module formalizes Appendix B (`\label{sec:AppendixOrderReduction}`, lines 1176–1242) of
Blanes, Casas, González, and Thalhammer (`arXiv:2310.08969`), analyzing why fourth-order splitting
methods with complex coefficients such as Yoshida's complex scheme experience local order reduction
to $\mathcal{O}(\tau^3)$ (and global order two) when applied to the non-holomorphic cubic
nonlinearity $F_2^{(2)}(u) = |u|^2 u$.

## Main declarations

* `cubicRhsReal` and `cubicRhsComplex`: the real cubic vector field $F_2^{(1)}(u) = u^3$ and the
  complex modulus-squared cubic vector field $F_2^{(2)}(u) = |u|^2 u$, together with
  `cubicRhsComplex_ofReal` showing coincidence on real initial states.
* `hasDerivAt_cubic_real_1`–`hasDerivAt_cubic_real_4`, `iteratedDeriv_cubic_real`,
  `cubic_real_local_solution_witness`, `cubicRealTaylor4`, and `cubicRealTaylor4_coeff_match`:
  pointwise and local iterated derivatives, explicit local solutions, and exact fourth-order Taylor
  expansion of the real cubic ODE $u'(t) = u(t)^3$ up to $\mathcal{O}(\tau^5)$ (lines 1204–1209).
* `hasDerivAt_cubic_complex_1`–`hasDerivAt_cubic_complex_4`, `iteratedDeriv_cubic_complex`,
  `cubic_complex_local_solution_witness`, `cubicComplexTaylor4`, and
  `cubicComplexTaylor4_coeff_match`: pointwise and local iterated derivatives, explicit local
  solutions, and exact fourth-order Taylor expansion of the complex cubic ODE
  $u'(t) = b |u(t)|^2 u(t)$ for $b, u_0 \in \mathbb{C}$ (lines 1216–1220).
* `cubicComplexStep3`, `yoshidaComplexCubicStep3`, `yoshidaComplexOrder3ErrorCoeff`,
  `yoshidaComplexCubicStep3_expansion`, `yoshidaComplexScheme_order_reduction`, and
  `yoshidaComplex_local_solution_witness`: fourfold palindromic composition with $b_4 = b_1$,
  $b_3 = b_2$, $b_1 + b_2 + b_3 + b_4 = 1$, proving exact agreement at orders
  $\tau^0, \tau^1, \tau^2$, the exact $\mathcal{O}(\tau^3)$ discrepancy
  $\frac{4}{3}\mathrm{i}\, u_0^7\, \Im(b_1)\,(1 - \Re(b_1))\,\tau^3$ (line 1234), which is strictly
  nonzero for Yoshida's complex scheme, and local solution witnesses in the finite-time blow-up
  regime $\Re(b_j) \neq 0$.

## Source correspondence

* Appendix B, lines 1185–1196: $F_2^{(1)}(u) = u^3$ and $F_2^{(2)}(u) = |u|^2 u$.
* Appendix B, lines 1200–1209: real fourth-order Taylor series expansion for $b \in \mathbb{R}$.
* Appendix B, lines 1215–1220: complex fourth-order Taylor series expansion for
  $b, u_0 \in \mathbb{C}$.
* Appendix B, lines 1226–1236: fourfold symmetric composition and $\mathcal{O}(\tau^3)$ local
  order reduction.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08969

section CubicVectorFields

/-- Real cubic nonlinear right-hand side $F_2^{(1)}(u) = u^3$ (line 1185). -/
def cubicRhsReal (u : ℝ) : ℝ :=
  u ^ 3

/-- Complex modulus-squared cubic right-hand side $F_2^{(2)}(u) = |u|^2 u$ (line 1189). -/
def cubicRhsComplex (u : ℂ) : ℂ :=
  (Complex.normSq u : ℂ) * u

/-- Definitional unfolding of `cubicRhsReal`. -/
theorem cubicRhsReal_def (u : ℝ) : cubicRhsReal u = u ^ 3 := by
  unfold cubicRhsReal
  rfl

/-- Definitional unfolding of `cubicRhsComplex`. -/
theorem cubicRhsComplex_def (u : ℂ) : cubicRhsComplex u = (Complex.normSq u : ℂ) * u := by
  unfold cubicRhsComplex
  rfl

/-- Coincidence of $F_2^{(1)}$ and $F_2^{(2)}$ on real-valued states (line 1196). -/
theorem cubicRhsComplex_ofReal (u : ℝ) :
    cubicRhsComplex (u : ℂ) = (cubicRhsReal u : ℂ) := by
  simp only [cubicRhsComplex_def, cubicRhsReal_def, Complex.normSq_ofReal, Complex.ofReal_pow,
    Complex.ofReal_mul]
  ring

end CubicVectorFields

section RealCubicTaylor

private lemma iteratedDeriv_succ_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {u g h : ℝ → E} {t : ℝ}
    (heq : iteratedDeriv n u =ᶠ[nhds t] g)
    (hd : ∀ᶠ s in nhds t, HasDerivAt g (h s) s) :
    iteratedDeriv (n + 1) u =ᶠ[nhds t] h := by
  filter_upwards [heq.eventually_nhds, hd] with s hs hds
  rw [iteratedDeriv_succ]
  exact (hds.congr_of_eventuallyEq hs).deriv

/-- First derivative $u'(t) = u(t)^3$ along a solution of the real cubic ODE. -/
theorem hasDerivAt_cubic_real_1 {u : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivAt u (cubicRhsReal (u t)) t) :
    HasDerivAt u (u t ^ 3) t :=
  hu

/-- Second derivative $u''(t) = 3 u(t)^5$ along a solution of the real cubic ODE. -/
theorem hasDerivAt_cubic_real_2 {u : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivAt u (cubicRhsReal (u t)) t) :
    HasDerivAt (fun s ↦ u s ^ 3) (3 * u t ^ 5) t := by
  have h := hu.pow 3
  simp only [cubicRhsReal_def] at h
  convert h using 1
  ring

/-- Third derivative $u'''(t) = 15 u(t)^7$ along a solution of the real cubic ODE. -/
theorem hasDerivAt_cubic_real_3 {u : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivAt u (cubicRhsReal (u t)) t) :
    HasDerivAt (fun s ↦ 3 * u s ^ 5) (15 * u t ^ 7) t := by
  have h := (hu.pow 5).const_mul (3 : ℝ)
  simp only [cubicRhsReal_def] at h
  convert h using 1
  ring

/-- Fourth derivative $u^{(4)}(t) = 105 u(t)^9$ along a solution of the real cubic ODE. -/
theorem hasDerivAt_cubic_real_4 {u : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivAt u (cubicRhsReal (u t)) t) :
    HasDerivAt (fun s ↦ 15 * u s ^ 7) (105 * u t ^ 9) t := by
  have h := (hu.pow 7).const_mul (15 : ℝ)
  simp only [cubicRhsReal_def] at h
  convert h using 1
  ring

/-- Higher derivatives $u^{(1)}(t), \dots, u^{(4)}(t)$ of a local solution to the real cubic ODE
$u'(s) = u(s)^3$ on a neighborhood of $t$. -/
theorem iteratedDeriv_cubic_real {u : ℝ → ℝ} {t : ℝ}
    (hu : ∀ᶠ s in nhds t, HasDerivAt u (cubicRhsReal (u s)) s) :
    iteratedDeriv 1 u t = u t ^ 3 ∧
    iteratedDeriv 2 u t = 3 * u t ^ 5 ∧
    iteratedDeriv 3 u t = 15 * u t ^ 7 ∧
    iteratedDeriv 4 u t = 105 * u t ^ 9 := by
  have h0 : iteratedDeriv 0 u =ᶠ[nhds t] u :=
    Filter.EventuallyEq.of_eq iteratedDeriv_zero
  have h1 : iteratedDeriv 1 u =ᶠ[nhds t] fun s ↦ u s ^ 3 :=
    iteratedDeriv_succ_eventuallyEq h0 (hu.mono fun _ hs ↦ hasDerivAt_cubic_real_1 hs)
  have h2 : iteratedDeriv 2 u =ᶠ[nhds t] fun s ↦ 3 * u s ^ 5 :=
    iteratedDeriv_succ_eventuallyEq h1 (hu.mono fun _ hs ↦ hasDerivAt_cubic_real_2 hs)
  have h3 : iteratedDeriv 3 u =ᶠ[nhds t] fun s ↦ 15 * u s ^ 7 :=
    iteratedDeriv_succ_eventuallyEq h2 (hu.mono fun _ hs ↦ hasDerivAt_cubic_real_3 hs)
  have h4 : iteratedDeriv 4 u =ᶠ[nhds t] fun s ↦ 105 * u s ^ 9 :=
    iteratedDeriv_succ_eventuallyEq h3 (hu.mono fun _ hs ↦ hasDerivAt_cubic_real_4 hs)
  exact ⟨h1.self_of_nhds, h2.self_of_nhds, h3.self_of_nhds, h4.self_of_nhds⟩

/-- Explicit local solution witness for the real cubic ODE $u'(t) = u(t)^3$ with arbitrary
initial datum $u(0) = u_0 \in \mathbb{R}$, given by $u(t) = u_0 / \sqrt{1 - 2 u_0^2 t}$ on the
open neighborhood $\{t \in \mathbb{R} \mid 1 - 2 u_0^2 t > 0\}$ of $0$. -/
theorem cubic_real_local_solution_witness (u₀ : ℝ) :
    ∃ u : ℝ → ℝ, u 0 = u₀ ∧
      ∀ᶠ t in nhds (0 : ℝ), HasDerivAt u (cubicRhsReal (u t)) t := by
  refine ⟨fun t ↦ u₀ / Real.sqrt (1 - 2 * u₀ ^ 2 * t), by simp, ?_⟩
  have hcont : ContinuousAt (fun t : ℝ ↦ 1 - 2 * u₀ ^ 2 * t) 0 := by fun_prop
  have hpos : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 - 2 * u₀ ^ 2 * t :=
    hcont.eventually (Ioi_mem_nhds (by norm_num))
  filter_upwards [hpos] with t ht
  have hsqrt_pos : 0 < Real.sqrt (1 - 2 * u₀ ^ 2 * t) := Real.sqrt_pos.mpr ht
  have hsqrt_ne : Real.sqrt (1 - 2 * u₀ ^ 2 * t) ≠ 0 := ne_of_gt hsqrt_pos
  have hg : HasDerivAt (fun s : ℝ ↦ 1 - 2 * u₀ ^ 2 * s) (-(2 * u₀ ^ 2)) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (2 * u₀ ^ 2))
    exact h1.congr_deriv (by ring)
  have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - 2 * u₀ ^ 2 * s))
      ((1 / (2 * Real.sqrt (1 - 2 * u₀ ^ 2 * t))) * (-(2 * u₀ ^ 2))) t :=
    (Real.hasDerivAt_sqrt (ne_of_gt ht)).comp t hg
  have hdiv : HasDerivAt (fun s : ℝ ↦ u₀ / Real.sqrt (1 - 2 * u₀ ^ 2 * s))
      ((0 * Real.sqrt (1 - 2 * u₀ ^ 2 * t) -
          u₀ * ((1 / (2 * Real.sqrt (1 - 2 * u₀ ^ 2 * t))) * (-(2 * u₀ ^ 2)))) /
        Real.sqrt (1 - 2 * u₀ ^ 2 * t) ^ 2) t :=
    (hasDerivAt_const t u₀).div hsq hsqrt_ne
  refine hdiv.congr_deriv ?_
  simp only [cubicRhsReal_def]
  field_simp [hsqrt_ne]
  ring

/-- Degree-4 Taylor polynomial for $u(b \tau)$ in the real cubic ODE $u'(t) = u(t)^3$
(line 1209 of `arXiv:2310.08969`):
$$u(b \tau) \approx \Big(1 + b \tau u_0^2 + \tfrac{3}{2} b^2 \tau^2 u_0^4
  + \tfrac{5}{2} b^3 \tau^3 u_0^6 + \tfrac{35}{8} b^4 \tau^4 u_0^8\Big) u_0.$$ -/
noncomputable def cubicRealTaylor4 (b τ u₀ : ℝ) : ℝ :=
  (1 + b * τ * u₀ ^ 2 + (3 / 2 : ℝ) * b ^ 2 * τ ^ 2 * u₀ ^ 4 +
    (5 / 2 : ℝ) * b ^ 3 * τ ^ 3 * u₀ ^ 6 + (35 / 8 : ℝ) * b ^ 4 * τ ^ 4 * u₀ ^ 8) * u₀

/-- Definitional unfolding of `cubicRealTaylor4`. -/
theorem cubicRealTaylor4_def (b τ u₀ : ℝ) :
    cubicRealTaylor4 b τ u₀ =
      (1 + b * τ * u₀ ^ 2 + (3 / 2 : ℝ) * b ^ 2 * τ ^ 2 * u₀ ^ 4 +
        (5 / 2 : ℝ) * b ^ 3 * τ ^ 3 * u₀ ^ 6 + (35 / 8 : ℝ) * b ^ 4 * τ ^ 4 * u₀ ^ 8) * u₀ := by
  unfold cubicRealTaylor4
  rfl

/-- Exact match between the Taylor coefficients $u(0), u'(0), \frac{1}{2} u''(0),
\frac{1}{6} u'''(0), \frac{1}{24} u^{(4)}(0)$ and `cubicRealTaylor4` (lines 1200–1209). -/
theorem cubicRealTaylor4_coeff_match (b τ u₀ : ℝ) :
    u₀ + (b * τ) * (u₀ ^ 3) + (1 / 2 : ℝ) * (b * τ) ^ 2 * (3 * u₀ ^ 5) +
      (1 / 6 : ℝ) * (b * τ) ^ 3 * (15 * u₀ ^ 7) +
      (1 / 24 : ℝ) * (b * τ) ^ 4 * (105 * u₀ ^ 9) =
      cubicRealTaylor4 b τ u₀ := by
  simp only [cubicRealTaylor4_def]
  ring

end RealCubicTaylor

section ComplexCubicTaylor

private lemma hasDerivAt_conj_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ star (f s)) (star f') t := by
  simpa [Function.comp_def] using (Complex.conjCLE.hasFDerivAt.comp t h.hasFDerivAt).hasDerivAt

private lemma hasDerivAt_normSq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (Complex.normSq (f s) : ℂ))
      (star (f t) * f' + f t * star f') t := by
  have heq : (fun s ↦ (Complex.normSq (f s) : ℂ)) = fun s ↦ f s * star (f s) := by
    ext s
    exact (Complex.mul_conj (f s)).symm
  rw [heq]
  refine (h.mul (hasDerivAt_conj_complex h)).congr_deriv ?_
  ring

private lemma hasDerivAt_cexp_real {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Complex.exp (f s)) (Complex.exp (f t) * f') t := by
  have hexp : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (f t))).restrictScalars ℝ)
      (f t) :=
    (Complex.hasDerivAt_exp (f t)).hasFDerivAt.restrictScalars ℝ
  have hcomp := (hexp.comp t h.hasFDerivAt).hasDerivAt
  refine hcomp.congr_deriv ?_
  simp [mul_comm]

/-- Derivative of the squared modulus $|u(t)|^2$ along $u'(t) = b |u(t)|^2 u(t)$:
$\frac{\mathrm{d}}{\mathrm{d}t} |u(t)|^2 = (b + \bar{b}) |u(t)|^4$. -/
theorem hasDerivAt_normSq_cubic_complex (b : ℂ) {u : ℝ → ℂ} {t : ℝ}
    (hu : HasDerivAt u (b * cubicRhsComplex (u t)) t) :
    HasDerivAt (fun s ↦ (Complex.normSq (u s) : ℂ))
      ((b + star b) * (Complex.normSq (u t) : ℂ) ^ 2) t := by
  have h := hasDerivAt_normSq_complex hu
  simp only [cubicRhsComplex_def] at h
  refine h.congr_deriv ?_
  have hc : u t * starRingEnd ℂ (u t) = (Complex.normSq (u t) : ℂ) := Complex.mul_conj (u t)
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  linear_combination (b + starRingEnd ℂ b) * (Complex.normSq (u t) : ℂ) * hc

/-- First derivative $u'(t) = b |u(t)|^2 u(t)$ along a solution of the complex cubic ODE. -/
theorem hasDerivAt_cubic_complex_1 (b : ℂ) {u : ℝ → ℂ} {t : ℝ}
    (hu : HasDerivAt u (b * cubicRhsComplex (u t)) t) :
    HasDerivAt u (b * (Complex.normSq (u t) : ℂ) * u t) t := by
  convert hu using 1
  simp only [cubicRhsComplex_def]
  ring

/-- Second derivative $u''(t) = (2 b^2 + |b|^2) |u(t)|^4 u(t)$ along $u'(t) = b |u(t)|^2 u(t)$. -/
theorem hasDerivAt_cubic_complex_2 (b : ℂ) {u : ℝ → ℂ} {t : ℝ}
    (hu : HasDerivAt u (b * cubicRhsComplex (u t)) t) :
    HasDerivAt (fun s ↦ b * (Complex.normSq (u s) : ℂ) * u s)
      ((2 * b ^ 2 + (Complex.normSq b : ℂ)) * (Complex.normSq (u t) : ℂ) ^ 2 * u t) t := by
  have hn := hasDerivAt_normSq_cubic_complex b hu
  have hu1 := hasDerivAt_cubic_complex_1 b hu
  have hprod := (hn.const_mul b).mul hu1
  have hb : b * star b = (Complex.normSq b : ℂ) := Complex.mul_conj b
  refine hprod.congr_deriv ?_
  calc
    b * ((b + star b) * (Complex.normSq (u t) : ℂ) ^ 2) * u t +
        b * (Complex.normSq (u t) : ℂ) * (b * (Complex.normSq (u t) : ℂ) * u t)
      = (2 * b ^ 2 + b * star b) * (Complex.normSq (u t) : ℂ) ^ 2 * u t := by ring
    _ = (2 * b ^ 2 + (Complex.normSq b : ℂ)) * (Complex.normSq (u t) : ℂ) ^ 2 * u t := by
          rw [hb]

/-- Third derivative $u'''(t) = (6 b^3 + (7 b + 2 \bar{b}) |b|^2) |u(t)|^6 u(t)$ along
$u'(t) = b |u(t)|^2 u(t)$. -/
theorem hasDerivAt_cubic_complex_3 (b : ℂ) {u : ℝ → ℂ} {t : ℝ}
    (hu : HasDerivAt u (b * cubicRhsComplex (u t)) t) :
    HasDerivAt
      (fun s ↦ (2 * b ^ 2 + (Complex.normSq b : ℂ)) * (Complex.normSq (u s) : ℂ) ^ 2 * u s)
      ((6 * b ^ 3 + (7 * b + 2 * star b) * (Complex.normSq b : ℂ)) *
        (Complex.normSq (u t) : ℂ) ^ 3 * u t) t := by
  have hn := hasDerivAt_normSq_cubic_complex b hu
  have hu1 := hasDerivAt_cubic_complex_1 b hu
  have hn2 : HasDerivAt (fun s ↦ (Complex.normSq (u s) : ℂ) ^ 2)
      (2 * (Complex.normSq (u t) : ℂ) * ((b + star b) * (Complex.normSq (u t) : ℂ) ^ 2)) t := by
    convert hn.pow 2 using 1
    ring
  let c₂ : ℂ := 2 * b ^ 2 + (Complex.normSq b : ℂ)
  have hprod := (hn2.const_mul c₂).mul hu1
  have hb : b * star b = (Complex.normSq b : ℂ) := Complex.mul_conj b
  refine hprod.congr_deriv ?_
  calc
    c₂ * (2 * (Complex.normSq (u t) : ℂ) *
          ((b + star b) * (Complex.normSq (u t) : ℂ) ^ 2)) * u t +
        c₂ * (Complex.normSq (u t) : ℂ) ^ 2 * (b * (Complex.normSq (u t) : ℂ) * u t)
      = (6 * b ^ 3 + 4 * b * (b * star b) + 3 * b * (Complex.normSq b : ℂ) +
          2 * star b * (Complex.normSq b : ℂ)) * (Complex.normSq (u t) : ℂ) ^ 3 * u t := by
          simp only [c₂]
          ring
    _ = (6 * b ^ 3 + (7 * b + 2 * star b) * (Complex.normSq b : ℂ)) *
          (Complex.normSq (u t) : ℂ) ^ 3 * u t := by
          rw [hb]
          ring

/-- Fourth derivative
$u^{(4)}(t) = (24 b^4 + (46 b^2 + 6 \bar{b}^2 + 29 |b|^2) |b|^2) |u(t)|^8 u(t)$ along
$u'(t) = b |u(t)|^2 u(t)$. -/
theorem hasDerivAt_cubic_complex_4 (b : ℂ) {u : ℝ → ℂ} {t : ℝ}
    (hu : HasDerivAt u (b * cubicRhsComplex (u t)) t) :
    HasDerivAt
      (fun s ↦ (6 * b ^ 3 + (7 * b + 2 * star b) * (Complex.normSq b : ℂ)) *
        (Complex.normSq (u s) : ℂ) ^ 3 * u s)
      ((24 * b ^ 4 + (46 * b ^ 2 + 6 * star b ^ 2 + 29 * (Complex.normSq b : ℂ)) *
        (Complex.normSq b : ℂ)) * (Complex.normSq (u t) : ℂ) ^ 4 * u t) t := by
  have hn := hasDerivAt_normSq_cubic_complex b hu
  have hu1 := hasDerivAt_cubic_complex_1 b hu
  have hn3 : HasDerivAt (fun s ↦ (Complex.normSq (u s) : ℂ) ^ 3)
      (3 * (Complex.normSq (u t) : ℂ) ^ 2 *
        ((b + star b) * (Complex.normSq (u t) : ℂ) ^ 2)) t := by
    convert hn.pow 3 using 1
  let c₃ : ℂ := 6 * b ^ 3 + (7 * b + 2 * star b) * (Complex.normSq b : ℂ)
  have hprod := (hn3.const_mul c₃).mul hu1
  have hb : b * star b = (Complex.normSq b : ℂ) := Complex.mul_conj b
  refine hprod.congr_deriv ?_
  calc
    c₃ * (3 * (Complex.normSq (u t) : ℂ) ^ 2 *
          ((b + star b) * (Complex.normSq (u t) : ℂ) ^ 2)) * u t +
        c₃ * (Complex.normSq (u t) : ℂ) ^ 3 * (b * (Complex.normSq (u t) : ℂ) * u t)
      = (24 * b ^ 4 + 18 * b ^ 2 * (b * star b) + 28 * b ^ 2 * (Complex.normSq b : ℂ) +
          29 * (b * star b) * (Complex.normSq b : ℂ) +
          6 * star b ^ 2 * (Complex.normSq b : ℂ)) * (Complex.normSq (u t) : ℂ) ^ 4 * u t := by
          simp only [c₃]
          ring
    _ = (24 * b ^ 4 + (46 * b ^ 2 + 6 * star b ^ 2 + 29 * (Complex.normSq b : ℂ)) *
          (Complex.normSq b : ℂ)) * (Complex.normSq (u t) : ℂ) ^ 4 * u t := by
          rw [hb]
          ring

/-- Higher derivatives $u^{(1)}(t), \dots, u^{(4)}(t)$ of a local solution to the complex cubic
ODE $u'(s) = b |u(s)|^2 u(s)$ on a neighborhood of $t$. -/
theorem iteratedDeriv_cubic_complex (b : ℂ) {u : ℝ → ℂ} {t : ℝ}
    (hu : ∀ᶠ s in nhds t, HasDerivAt u (b * cubicRhsComplex (u s)) s) :
    iteratedDeriv 1 u t = b * (Complex.normSq (u t) : ℂ) * u t ∧
    iteratedDeriv 2 u t =
      (2 * b ^ 2 + (Complex.normSq b : ℂ)) * (Complex.normSq (u t) : ℂ) ^ 2 * u t ∧
    iteratedDeriv 3 u t =
      (6 * b ^ 3 + (7 * b + 2 * star b) * (Complex.normSq b : ℂ)) *
        (Complex.normSq (u t) : ℂ) ^ 3 * u t ∧
    iteratedDeriv 4 u t =
      (24 * b ^ 4 + (46 * b ^ 2 + 6 * star b ^ 2 + 29 * (Complex.normSq b : ℂ)) *
        (Complex.normSq b : ℂ)) * (Complex.normSq (u t) : ℂ) ^ 4 * u t := by
  have h0 : iteratedDeriv 0 u =ᶠ[nhds t] u :=
    Filter.EventuallyEq.of_eq iteratedDeriv_zero
  have h1 : iteratedDeriv 1 u =ᶠ[nhds t]
      fun s ↦ b * (Complex.normSq (u s) : ℂ) * u s :=
    iteratedDeriv_succ_eventuallyEq h0 (hu.mono fun _ hs ↦ hasDerivAt_cubic_complex_1 b hs)
  have h2 : iteratedDeriv 2 u =ᶠ[nhds t]
      fun s ↦ (2 * b ^ 2 + (Complex.normSq b : ℂ)) * (Complex.normSq (u s) : ℂ) ^ 2 * u s :=
    iteratedDeriv_succ_eventuallyEq h1 (hu.mono fun _ hs ↦ hasDerivAt_cubic_complex_2 b hs)
  have h3 : iteratedDeriv 3 u =ᶠ[nhds t]
      fun s ↦ (6 * b ^ 3 + (7 * b + 2 * star b) * (Complex.normSq b : ℂ)) *
        (Complex.normSq (u s) : ℂ) ^ 3 * u s :=
    iteratedDeriv_succ_eventuallyEq h2 (hu.mono fun _ hs ↦ hasDerivAt_cubic_complex_3 b hs)
  have h4 : iteratedDeriv 4 u =ᶠ[nhds t]
      fun s ↦ (24 * b ^ 4 + (46 * b ^ 2 + 6 * star b ^ 2 + 29 * (Complex.normSq b : ℂ)) *
        (Complex.normSq b : ℂ)) * (Complex.normSq (u s) : ℂ) ^ 4 * u s :=
    iteratedDeriv_succ_eventuallyEq h3 (hu.mono fun _ hs ↦ hasDerivAt_cubic_complex_4 b hs)
  exact ⟨h1.self_of_nhds, h2.self_of_nhds, h3.self_of_nhds, h4.self_of_nhds⟩

/-- Explicit non-degenerate local solution witness for the complex cubic ODE
$u'(t) = b |u(t)|^2 u(t)$ with $u(0) = 1$, covering both the conservative regime $\Re(b) = 0$
and the finite-time blow-up regime $\Re(b) \neq 0$. -/
theorem cubic_complex_local_solution_witness (b : ℂ) :
    ∃ u : ℝ → ℂ, u 0 = 1 ∧
      ∀ᶠ t in nhds (0 : ℝ), HasDerivAt u (b * cubicRhsComplex (u t)) t := by
  by_cases hre : b.re = 0
  · refine ⟨fun t ↦ Complex.exp (b * (t : ℂ)), by simp, Filter.Eventually.of_forall fun t ↦ ?_⟩
    have hf : HasDerivAt (fun s : ℝ ↦ b * (s : ℂ)) b t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul b
    have hexp := hasDerivAt_cexp_real hf
    refine hexp.congr_deriv ?_
    have hnsq : Complex.normSq (Complex.exp (b * (t : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
      simp [Complex.mul_re, hre]
    simp only [cubicRhsComplex_def, hnsq, Complex.ofReal_one, one_mul]
    ring
  · let c : ℂ := -(b / (2 * (b.re : ℂ)))
    refine ⟨fun t ↦ Complex.exp (c * (Real.log (1 - 2 * b.re * t) : ℂ)), by simp, ?_⟩
    have hcont : ContinuousAt (fun t : ℝ ↦ 1 - 2 * b.re * t) 0 := by fun_prop
    have hpos : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 - 2 * b.re * t :=
      hcont.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hpos] with t ht
    have hg : HasDerivAt (fun s : ℝ ↦ 1 - 2 * b.re * s) (-(2 * b.re)) t := by
      have h1 := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (2 * b.re))
      exact h1.congr_deriv (by ring)
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - 2 * b.re * s))
        (-(2 * b.re) / (1 - 2 * b.re * t)) t :=
      hg.log (ne_of_gt ht)
    have hf : HasDerivAt (fun s : ℝ ↦ c * (Real.log (1 - 2 * b.re * s) : ℂ))
        (c * ((-(2 * b.re) / (1 - 2 * b.re * t) : ℝ) : ℂ)) t :=
      (hlog.ofReal_comp).const_mul c
    have hexp := hasDerivAt_cexp_real hf
    refine hexp.congr_deriv ?_
    have hcre : c.re = -(1 / 2 : ℝ) := by
      have hce : c = -(((2 * b.re)⁻¹ : ℝ) : ℂ) * b := by
        simp only [c, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      rw [hce]
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      field_simp [hre]
    have hnsq : Complex.normSq (Complex.exp (c * (Real.log (1 - 2 * b.re * t) : ℂ))) =
        (1 - 2 * b.re * t)⁻¹ := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
      have hmul_re : (c * (Real.log (1 - 2 * b.re * t) : ℂ)).re =
          -(1 / 2 : ℝ) * Real.log (1 - 2 * b.re * t) := by
        simp [Complex.mul_re, hcre]
      rw [hmul_re, ← Real.exp_nat_mul]
      have harg : (2 : ℕ) * (-(1 / 2 : ℝ) * Real.log (1 - 2 * b.re * t)) =
          -Real.log (1 - 2 * b.re * t) := by push_cast; ring
      rw [harg, Real.exp_neg, Real.exp_log ht]
    have hbre_ne : (b.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hre
    have hy_ne : ((1 - 2 * b.re * t : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    simp only [cubicRhsComplex_def, hnsq, c, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
    field_simp [hbre_ne, hy_ne]

/-- Degree-4 Taylor expansion of $\mathcal{E}_{\tau, b F_2^{(2)}}(u_0)$ for complex
$b, u_0 \in \mathbb{C}$ (lines 1216–1220 of `arXiv:2310.08969`):
$$\begin{aligned}
&\Big(1 + b \tau |u_0|^2 + \big(b^2 + \tfrac{1}{2}|b|^2\big) \tau^2 |u_0|^4
  + \big(b^3 + (\tfrac{7}{6} b + \tfrac{1}{3} \bar{b}) |b|^2\big) \tau^3 |u_0|^6 \\
&\quad + \big(b^4 + \tfrac{1}{24}(46 b^2 + 6 \bar{b}^2 + 29 |b|^2)|b|^2\big)
  \tau^4 |u_0|^8\Big) u_0.
\end{aligned}$$ -/
noncomputable def cubicComplexTaylor4 (b τ u₀ : ℂ) : ℂ :=
  (1 + b * τ * (Complex.normSq u₀ : ℂ) +
    (b ^ 2 + (1 / 2 : ℂ) * (Complex.normSq b : ℂ)) * τ ^ 2 * (Complex.normSq u₀ : ℂ) ^ 2 +
    (b ^ 3 + ((7 / 6 : ℂ) * b + (1 / 3 : ℂ) * star b) * (Complex.normSq b : ℂ)) *
      τ ^ 3 * (Complex.normSq u₀ : ℂ) ^ 3 +
    (b ^ 4 + (1 / 24 : ℂ) * (46 * b ^ 2 + 6 * star b ^ 2 + 29 * (Complex.normSq b : ℂ)) *
      (Complex.normSq b : ℂ)) * τ ^ 4 * (Complex.normSq u₀ : ℂ) ^ 4) * u₀

/-- Definitional unfolding of `cubicComplexTaylor4`. -/
theorem cubicComplexTaylor4_def (b τ u₀ : ℂ) :
    cubicComplexTaylor4 b τ u₀ =
      (1 + b * τ * (Complex.normSq u₀ : ℂ) +
        (b ^ 2 + (1 / 2 : ℂ) * (Complex.normSq b : ℂ)) * τ ^ 2 * (Complex.normSq u₀ : ℂ) ^ 2 +
        (b ^ 3 + ((7 / 6 : ℂ) * b + (1 / 3 : ℂ) * star b) * (Complex.normSq b : ℂ)) *
          τ ^ 3 * (Complex.normSq u₀ : ℂ) ^ 3 +
        (b ^ 4 + (1 / 24 : ℂ) * (46 * b ^ 2 + 6 * star b ^ 2 + 29 * (Complex.normSq b : ℂ)) *
          (Complex.normSq b : ℂ)) * τ ^ 4 * (Complex.normSq u₀ : ℂ) ^ 4) * u₀ := by
  unfold cubicComplexTaylor4
  rfl

/-- Exact match between the complex ODE Taylor derivatives $u^{(k)}(0) / k!$ ($k = 0, \dots, 4$)
and `cubicComplexTaylor4`. -/
theorem cubicComplexTaylor4_coeff_match (b τ u₀ : ℂ) :
    u₀ + τ * (b * (Complex.normSq u₀ : ℂ) * u₀) +
      (1 / 2 : ℂ) * τ ^ 2 *
        ((2 * b ^ 2 + (Complex.normSq b : ℂ)) * (Complex.normSq u₀ : ℂ) ^ 2 * u₀) +
      (1 / 6 : ℂ) * τ ^ 3 *
        ((6 * b ^ 3 + (7 * b + 2 * star b) * (Complex.normSq b : ℂ)) *
          (Complex.normSq u₀ : ℂ) ^ 3 * u₀) +
      (1 / 24 : ℂ) * τ ^ 4 *
        ((24 * b ^ 4 + (46 * b ^ 2 + 6 * star b ^ 2 + 29 * (Complex.normSq b : ℂ)) *
          (Complex.normSq b : ℂ)) * (Complex.normSq u₀ : ℂ) ^ 4 * u₀) =
      cubicComplexTaylor4 b τ u₀ := by
  simp only [cubicComplexTaylor4_def]
  ring

/-- Reduction of `cubicComplexTaylor4` to `cubicRealTaylor4` when $b, \tau, u_0 \in \mathbb{R}$. -/
theorem cubicComplexTaylor4_ofReal (b τ u₀ : ℝ) :
    cubicComplexTaylor4 (b : ℂ) (τ : ℂ) (u₀ : ℂ) = (cubicRealTaylor4 b τ u₀ : ℂ) := by
  simp only [cubicComplexTaylor4_def, cubicRealTaylor4_def, Complex.normSq_ofReal,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

end ComplexCubicTaylor

section FourStageOrderReduction

/-- Degree-3 truncation of $\mathcal{E}_{\tau, b F_2^{(2)}}(u_0)$ used to extract the leading
$\mathcal{O}(\tau^3)$ order-reduction term in lines 1230–1236. -/
noncomputable def cubicComplexStep3 (b τ u₀ : ℂ) : ℂ :=
  (1 + b * τ * (Complex.normSq u₀ : ℂ) +
    (b ^ 2 + (1 / 2 : ℂ) * (Complex.normSq b : ℂ)) * τ ^ 2 * (Complex.normSq u₀ : ℂ) ^ 2 +
    (b ^ 3 + ((7 / 6 : ℂ) * b + (1 / 3 : ℂ) * star b) * (Complex.normSq b : ℂ)) *
      τ ^ 3 * (Complex.normSq u₀ : ℂ) ^ 3) * u₀

/-- Definitional unfolding of `cubicComplexStep3`. -/
theorem cubicComplexStep3_def (b τ u₀ : ℂ) :
    cubicComplexStep3 b τ u₀ =
      (1 + b * τ * (Complex.normSq u₀ : ℂ) +
        (b ^ 2 + (1 / 2 : ℂ) * (Complex.normSq b : ℂ)) * τ ^ 2 * (Complex.normSq u₀ : ℂ) ^ 2 +
        (b ^ 3 + ((7 / 6 : ℂ) * b + (1 / 3 : ℂ) * star b) * (Complex.normSq b : ℂ)) *
          τ ^ 3 * (Complex.normSq u₀ : ℂ) ^ 3) * u₀ := by
  unfold cubicComplexStep3
  rfl

/-- Fourfold symmetric composition
$u_{\mathrm{Splitting}}(\tau)
  = (\mathcal{E}_{\tau, b_1 F_2^{(2)}} \circ \mathcal{E}_{\tau, b_2 F_2^{(2)}} \circ
     \mathcal{E}_{\tau, b_2 F_2^{(2)}} \circ \mathcal{E}_{\tau, b_1 F_2^{(2)}})(u_0)$
from line 1230 of `arXiv:2310.08969`. -/
noncomputable def yoshidaComplexCubicStep3 (b₁ b₂ τ u₀ : ℂ) : ℂ :=
  cubicComplexStep3 b₁ τ
    (cubicComplexStep3 b₂ τ
      (cubicComplexStep3 b₂ τ
        (cubicComplexStep3 b₁ τ u₀)))

/-- Definitional unfolding of `yoshidaComplexCubicStep3`. -/
theorem yoshidaComplexCubicStep3_def (b₁ b₂ τ u₀ : ℂ) :
    yoshidaComplexCubicStep3 b₁ b₂ τ u₀ =
      cubicComplexStep3 b₁ τ
        (cubicComplexStep3 b₂ τ
          (cubicComplexStep3 b₂ τ
            (cubicComplexStep3 b₁ τ u₀))) := by
  unfold yoshidaComplexCubicStep3
  rfl

/-- Exact $\tau^3$ error coefficient of the symmetric four-stage complex step with
$b_4 = b_1$, $b_3 = b_2$, and $b_1 + b_2 + b_3 + b_4 = 1$ (so $b_2 = \frac{1}{2} - b_1$)
from line 1234 of `arXiv:2310.08969`:
$$\mathrm{err}_3(b_1) = \frac{4}{3} \mathrm{i} \, \Im(b_1) \, \big(1 - \Re(b_1)\big).$$ -/
noncomputable def yoshidaComplexOrder3ErrorCoeff (b₁ : ℂ) : ℂ :=
  Complex.I * (((4 / 3 : ℝ) * b₁.im * (1 - b₁.re) : ℝ) : ℂ)

/-- Definitional unfolding of `yoshidaComplexOrder3ErrorCoeff`. -/
theorem yoshidaComplexOrder3ErrorCoeff_def (b₁ : ℂ) :
    yoshidaComplexOrder3ErrorCoeff b₁ =
      Complex.I * (((4 / 3 : ℝ) * b₁.im * (1 - b₁.re) : ℝ) : ℂ) := by
  unfold yoshidaComplexOrder3ErrorCoeff
  rfl

private noncomputable def step3CoeffUpdate (A B D d : ℂ) : ℂ × ℂ × ℂ :=
  let c₂ : ℂ := d ^ 2 + (1 / 2 : ℂ) * (Complex.normSq d : ℂ)
  let c₃ : ℂ := d ^ 3 + ((7 / 6 : ℂ) * d + (1 / 3 : ℂ) * star d) * (Complex.normSq d : ℂ)
  (A + d,
   B + d * (2 * A + star A) + c₂,
   D + d * (2 * B + star B + 2 * (A * star A) + A ^ 2) + c₂ * (3 * A + 2 * star A) + c₃)

private lemma poly_exists_X_pow_four_mul {p : Polynomial ℂ}
    (h0 : p.coeff 0 = 0) (h1 : p.coeff 1 = 0) (h2 : p.coeff 2 = 0) (h3 : p.coeff 3 = 0) :
    ∃ q : Polynomial ℂ, ∀ t : ℂ, p.eval t = t ^ 4 * q.eval t := by
  have hdvd : Polynomial.X ^ 4 ∣ p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    match k, hk with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | k + 4, hk => exact absurd hk (by omega)
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q, fun t ↦ ?_⟩
  simp [hq]

private lemma poly_diff_factor {R : Type*} [CommRing R] (X d c₂ c₃ P₀ P R' N₀ N E : R)
    (hP : P = P₀ + X ^ 4 * R') (hN : N = N₀ + X ^ 4 * E) :
    (1 + d * X * N + c₂ * X ^ 2 * N ^ 2 + c₃ * X ^ 3 * N ^ 3) * P -
      (1 + d * X * N₀ + c₂ * X ^ 2 * N₀ ^ 2 + c₃ * X ^ 3 * N₀ ^ 3) * P₀ =
      X ^ 4 * (R' + d * X * (N₀ * R' + P * E) +
        c₂ * X ^ 2 * (N₀ ^ 2 * R' + P * (2 * N₀ + X ^ 4 * E) * E) +
        c₃ * X ^ 3 * (N₀ ^ 3 * R' +
          P * (3 * N₀ ^ 2 + 3 * N₀ * (X ^ 4 * E) + (X ^ 4 * E) ^ 2) * E)) := by
  subst hP hN
  ring

private lemma step3_Q0T_core {R : Type*} [CommRing R]
    (X d c₂ c₃ U A As B Bs D Ds : R) :
    let P₀ := (1 + A * U ^ 2 * X + B * U ^ 4 * X ^ 2 + D * U ^ 6 * X ^ 3) * U
    let s₁ := (A + As) * U ^ 2
    let s₂ := (B + Bs + A * As) * U ^ 4
    let s₃ := (D + Ds + A * Bs + B * As) * U ^ 6
    let N₁ := 1 + s₁ * X + s₂ * X ^ 2 + s₃ * X ^ 3
    let M₂ := 1 + 2 * s₁ * X
    let A' := A + d
    let B' := B + d * (2 * A + As) + c₂
    let D' := D + d * (2 * B + Bs + 2 * (A * As) + A ^ 2) + c₂ * (3 * A + 2 * As) + c₃
    let T := (1 + A' * U ^ 2 * X + B' * U ^ 4 * X ^ 2 + D' * U ^ 6 * X ^ 3) * U
    (1 + d * X * (U ^ 2 * N₁) + c₂ * X ^ 2 * (U ^ 4 * M₂) + c₃ * X ^ 3 * U ^ 6) * P₀ - T =
      X ^ 4 *
        ((d * U ^ 3 * (s₃ + s₂ * A * U ^ 2 + s₁ * B * U ^ 4 + D * U ^ 6) +
            c₂ * U ^ 5 * (2 * s₁ * A * U ^ 2 + B * U ^ 4) +
            c₃ * U ^ 7 * (A * U ^ 2)) +
         (d * U ^ 3 * (s₃ * A * U ^ 2 + s₂ * B * U ^ 4 + s₁ * D * U ^ 6) +
            c₂ * U ^ 5 * (2 * s₁ * B * U ^ 4 + D * U ^ 6) +
            c₃ * U ^ 7 * (B * U ^ 4)) * X +
         (d * U ^ 3 * (s₃ * B * U ^ 4 + s₂ * D * U ^ 6) +
            c₂ * U ^ 5 * (2 * s₁ * D * U ^ 6) +
            c₃ * U ^ 7 * (D * U ^ 6)) * X ^ 2 +
         (d * U ^ 3 * s₃ * D * U ^ 6) * X ^ 3) := by
  intro P₀ s₁ s₂ s₃ N₁ M₂ A' B' D' T
  ring

private lemma step3_Q0T_split {R : Type*} [CommRing R]
    (X d c₂ c₃ U2 U4 U6 N₁ M₂ Nrem M₂rem M₃rem P₀ T core : R)
    (hcore : (1 + d * X * (U2 * N₁) + c₂ * X ^ 2 * (U4 * M₂) + c₃ * X ^ 3 * U6) * P₀ - T =
      X ^ 4 * core) :
    (1 + d * X * (U2 * (N₁ + X ^ 4 * Nrem)) + c₂ * X ^ 2 * (U4 * (M₂ + X ^ 2 * M₂rem)) +
        c₃ * X ^ 3 * (U6 * (1 + X * M₃rem))) * P₀ - T =
      X ^ 4 * (core + d * X * U2 * Nrem * P₀ + c₂ * U4 * M₂rem * P₀ +
        c₃ * U6 * M₃rem * P₀) := by
  linear_combination hcore

private lemma cubicComplexStep3_poly_step (A B D d : ℂ) (u₀ : ℝ) (R : Polynomial ℂ) :
    ∃ R' : Polynomial ℂ, ∀ τ : ℝ,
      cubicComplexStep3 d (τ : ℂ)
          (((1 : ℂ) + A * (τ : ℂ) * (u₀ : ℂ) ^ 2 + B * (τ : ℂ) ^ 2 * (u₀ : ℂ) ^ 4 +
            D * (τ : ℂ) ^ 3 * (u₀ : ℂ) ^ 6) * (u₀ : ℂ) + (τ : ℂ) ^ 4 * R.eval (τ : ℂ)) =
        ((1 : ℂ) + (step3CoeffUpdate A B D d).1 * (τ : ℂ) * (u₀ : ℂ) ^ 2 +
          (step3CoeffUpdate A B D d).2.1 * (τ : ℂ) ^ 2 * (u₀ : ℂ) ^ 4 +
          (step3CoeffUpdate A B D d).2.2 * (τ : ℂ) ^ 3 * (u₀ : ℂ) ^ 6) * (u₀ : ℂ) +
          (τ : ℂ) ^ 4 * R'.eval (τ : ℂ) := by
  open Polynomial in
  let c₂ : ℂ := d ^ 2 + (1 / 2 : ℂ) * (Complex.normSq d : ℂ)
  let c₃ : ℂ := d ^ 3 + ((7 / 6 : ℂ) * d + (1 / 3 : ℂ) * star d) * (Complex.normSq d : ℂ)
  let U : ℂ := (u₀ : ℂ)
  let P₀ : Polynomial ℂ :=
    (C 1 + C (A * U ^ 2) * X + C (B * U ^ 4) * X ^ 2 + C (D * U ^ 6) * X ^ 3) * C U
  let P₀star : Polynomial ℂ :=
    (C 1 + C (star A * U ^ 2) * X + C (star B * U ^ 4) * X ^ 2 + C (star D * U ^ 6) * X ^ 3) * C U
  let P : Polynomial ℂ := P₀ + X ^ 4 * R
  let Pstar : Polynomial ℂ := P₀star + X ^ 4 * R.map (starRingEnd ℂ)
  let N₀ : Polynomial ℂ := P₀ * P₀star
  let N : Polynomial ℂ := P * Pstar
  let Q₀ : Polynomial ℂ :=
    (C 1 + C d * X * N₀ + C c₂ * X ^ 2 * N₀ ^ 2 + C c₃ * X ^ 3 * N₀ ^ 3) * P₀
  let Q : Polynomial ℂ :=
    (C 1 + C d * X * N + C c₂ * X ^ 2 * N ^ 2 + C c₃ * X ^ 3 * N ^ 3) * P
  let A' := (step3CoeffUpdate A B D d).1
  let B' := (step3CoeffUpdate A B D d).2.1
  let D' := (step3CoeffUpdate A B D d).2.2
  let T : Polynomial ℂ :=
    (C 1 + C (A' * U ^ 2) * X + C (B' * U ^ 4) * X ^ 2 + C (D' * U ^ 6) * X ^ 3) * C U
  let s₁ : ℂ := (A + star A) * U ^ 2
  let s₂ : ℂ := (B + star B + A * star A) * U ^ 4
  let s₃ : ℂ := (D + star D + A * star B + B * star A) * U ^ 6
  let s₄ : ℂ := (A * star D + B * star B + D * star A) * U ^ 8
  let s₅ : ℂ := (B * star D + D * star B) * U ^ 10
  let s₆ : ℂ := (D * star D) * U ^ 12
  let N₁ : Polynomial ℂ := C 1 + C s₁ * X + C s₂ * X ^ 2 + C s₃ * X ^ 3
  let Nrem : Polynomial ℂ := C s₄ + C s₅ * X + C s₆ * X ^ 2
  have hN₀ : N₀ = C (U ^ 2) * (N₁ + X ^ 4 * Nrem) := by
    simp only [N₀, P₀, P₀star, N₁, Nrem, s₁, s₂, s₃, s₄, s₅, s₆,
      map_add, map_mul, map_pow, map_one]
    ring
  let M₂ : Polynomial ℂ := C 1 + C (2 * s₁) * X
  let M₂rem : Polynomial ℂ := C (2 * s₂ + s₁ ^ 2) + C (2 * s₃ + 2 * s₁ * s₂) * X +
    (C (2 * s₁ * s₃ + s₂ ^ 2) + C (2 * s₂ * s₃) * X + C (s₃ ^ 2) * X ^ 2) * X ^ 2 +
    X ^ 2 * (2 * N₁ + X ^ 4 * Nrem) * Nrem
  have hN₀_sq : N₀ ^ 2 = C (U ^ 4) * (M₂ + X ^ 2 * M₂rem) := by
    rw [hN₀]
    simp only [M₂, M₂rem, N₁, map_add, map_mul, map_pow, map_one, map_ofNat]
    ring
  let M₃base : Polynomial ℂ :=
    C s₁ + C s₂ * X + C s₃ * X ^ 2 + X ^ 3 * Nrem
  let M₃rem : Polynomial ℂ :=
    3 * M₃base + 3 * X * M₃base ^ 2 + X ^ 2 * M₃base ^ 3
  have hN₀_cube : N₀ ^ 3 = C (U ^ 6) * (C 1 + X * M₃rem) := by
    have h1 : N₀ = C (U ^ 2) * (C 1 + X * M₃base) := by
      rw [hN₀]
      simp only [N₁, M₃base]
      ring
    rw [h1]
    simp only [M₃rem, map_pow, map_one]
    ring
  have hdvd_Q₀T : X ^ 4 ∣ Q₀ - T := by
    have hcore : (1 + C d * X * (C (U ^ 2) * N₁) + C c₂ * X ^ 2 * (C (U ^ 4) * M₂) +
        C c₃ * X ^ 3 * C (U ^ 6)) * P₀ - T =
        X ^ 4 *
          (C (d * U ^ 3 * (s₃ + s₂ * A * U ^ 2 + s₁ * B * U ^ 4 + D * U ^ 6) +
              c₂ * U ^ 5 * (2 * s₁ * A * U ^ 2 + B * U ^ 4) +
              c₃ * U ^ 7 * (A * U ^ 2)) +
           C (d * U ^ 3 * (s₃ * A * U ^ 2 + s₂ * B * U ^ 4 + s₁ * D * U ^ 6) +
              c₂ * U ^ 5 * (2 * s₁ * B * U ^ 4 + D * U ^ 6) +
              c₃ * U ^ 7 * (B * U ^ 4)) * X +
           C (d * U ^ 3 * (s₃ * B * U ^ 4 + s₂ * D * U ^ 6) +
              c₂ * U ^ 5 * (2 * s₁ * D * U ^ 6) +
              c₃ * U ^ 7 * (D * U ^ 6)) * X ^ 2 +
           C (d * U ^ 3 * s₃ * D * U ^ 6) * X ^ 3) := by
      simp only [T, P₀, N₁, M₂, A', B', D', step3CoeffUpdate, c₂, c₃, s₁, s₂, s₃,
        map_add, map_mul, map_pow, map_one, map_ofNat]
      exact step3_Q0T_core X (C d)
        (C d ^ 2 + C (1 / 2) * C (Complex.normSq d : ℂ))
        (C d ^ 3 + (C (7 / 6) * C d + C (1 / 3) * C (star d)) * C (Complex.normSq d : ℂ))
        (C U) (C A) (C (star A)) (C B) (C (star B)) (C D) (C (star D))
    have hQ₀T : Q₀ - T = X ^ 4 *
        (C (d * U ^ 3 * (s₃ + s₂ * A * U ^ 2 + s₁ * B * U ^ 4 + D * U ^ 6) +
            c₂ * U ^ 5 * (2 * s₁ * A * U ^ 2 + B * U ^ 4) +
            c₃ * U ^ 7 * (A * U ^ 2)) +
         C (d * U ^ 3 * (s₃ * A * U ^ 2 + s₂ * B * U ^ 4 + s₁ * D * U ^ 6) +
            c₂ * U ^ 5 * (2 * s₁ * B * U ^ 4 + D * U ^ 6) +
            c₃ * U ^ 7 * (B * U ^ 4)) * X +
         C (d * U ^ 3 * (s₃ * B * U ^ 4 + s₂ * D * U ^ 6) +
            c₂ * U ^ 5 * (2 * s₁ * D * U ^ 6) +
            c₃ * U ^ 7 * (D * U ^ 6)) * X ^ 2 +
         C (d * U ^ 3 * s₃ * D * U ^ 6) * X ^ 3 +
         C d * X * C (U ^ 2) * Nrem * P₀ +
         C c₂ * C (U ^ 4) * M₂rem * P₀ +
         C c₃ * C (U ^ 6) * M₃rem * P₀) := by
      dsimp only [Q₀]
      rw [hN₀_cube, hN₀_sq, hN₀, map_one]
      exact step3_Q0T_split X (C d) (C c₂) (C c₃) (C (U ^ 2)) (C (U ^ 4)) (C (U ^ 6))
        N₁ M₂ Nrem M₂rem M₃rem P₀ T _ hcore
    exact ⟨_, hQ₀T⟩
  have hdvd_diff : X ^ 4 ∣ Q - Q₀ := by
    let Rstar := R.map (starRingEnd ℂ)
    let E : Polynomial ℂ := P₀ * Rstar + P₀star * R + X ^ 4 * (R * Rstar)
    have hN : N = N₀ + X ^ 4 * E := by
      dsimp only [N, N₀, P, Pstar, Rstar, E]
      ring
    have hQ : Q - Q₀ = X ^ 4 *
        (R + C d * X * (N₀ * R + P * E) +
         C c₂ * X ^ 2 * (N₀ ^ 2 * R + P * (2 * N₀ + X ^ 4 * E) * E) +
         C c₃ * X ^ 3 * (N₀ ^ 3 * R +
           P * (3 * N₀ ^ 2 + 3 * N₀ * (X ^ 4 * E) + (X ^ 4 * E) ^ 2) * E)) := by
      dsimp only [Q, Q₀]
      rw [map_one]
      exact poly_diff_factor X (C d) (C c₂) (C c₃) P₀ P R N₀ N E rfl hN
    exact ⟨_, hQ⟩
  have hdvd_total : X ^ 4 ∣ Q - T := by
    rw [← sub_add_sub_cancel Q Q₀ T]
    exact dvd_add hdvd_diff hdvd_Q₀T
  rcases hdvd_total with ⟨R', hR'⟩
  refine ⟨R', fun τ ↦ ?_⟩
  let t : ℂ := (τ : ℂ)
  have hP_eval : P.eval t =
      ((1 : ℂ) + A * t * U ^ 2 + B * t ^ 2 * U ^ 4 + D * t ^ 3 * U ^ 6) * U +
        t ^ 4 * R.eval t := by
    simp only [P, P₀, t, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  have hPstar_eval : Pstar.eval t = star (P.eval t) := by
    have hmap : (R.map (starRingEnd ℂ)).eval t = star (R.eval t) := by
      rw [eval_map, Complex.star_def, eval₂_eq_sum_range, eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [t, Complex.conj_ofReal]
    have hstar_real (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    rw [hP_eval]
    simp only [Pstar, P₀star, t, hmap, U, eval_add, eval_mul, eval_C, eval_X, eval_pow,
      star_add, star_mul, star_pow, star_one, hstar_real]
    ring
  have hN_eval : N.eval t = (Complex.normSq (P.eval t) : ℂ) := by
    simp only [N, eval_mul, hPstar_eval]
    exact Complex.mul_conj (P.eval t)
  have hQ_eval : Q.eval t = cubicComplexStep3 d t (P.eval t) := by
    simp only [Q, cubicComplexStep3_def, eval_mul, eval_add, eval_C, eval_X, eval_pow,
      hN_eval]
    ring
  have hT_eval : T.eval t =
      ((1 : ℂ) + A' * t * U ^ 2 + B' * t ^ 2 * U ^ 4 + D' * t ^ 3 * U ^ 6) * U := by
    simp only [T, t, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  have hlin := congr_arg (Polynomial.eval t) hR'
  simp only [eval_sub, eval_mul, eval_pow, eval_X, hQ_eval, hT_eval, hP_eval] at hlin
  exact sub_eq_iff_eq_add'.mp hlin

/-- **Four-stage complex splitting expansion (lines 1226–1236)**: under the palindromic
consistency conditions $b_4 = b_1$, $b_3 = b_2$, $b_1 + b_2 + b_3 + b_4 = 1$, and real initial
state $u_0 \in \mathbb{R}$, the fourfold composition agrees with the exact solution up to
$\mathcal{O}(\tau^2)$ and exhibits the exact $\mathcal{O}(\tau^3)$ discrepancy
$$u_{\mathrm{Splitting}}(\tau) - u(\tau)
  = \frac{4}{3} \mathrm{i} \, u_0^7 \, \Im(b_1) \, \big(1 - \Re(b_1)\big) \, \tau^3
    + \mathcal{O}(\tau^4)$$
with a polynomial remainder in $\tau$. -/
theorem yoshidaComplexCubicStep3_expansion (b₁ : ℂ) (u₀ : ℝ) :
    ∃ rem : Polynomial ℂ, ∀ τ : ℝ,
      yoshidaComplexCubicStep3 b₁ ((1 / 2 : ℂ) - b₁) (τ : ℂ) (u₀ : ℂ) -
        ((1 + τ * u₀ ^ 2 + (3 / 2 : ℝ) * τ ^ 2 * u₀ ^ 4 +
          (5 / 2 : ℝ) * τ ^ 3 * u₀ ^ 6) * u₀ : ℝ) =
        yoshidaComplexOrder3ErrorCoeff b₁ * ((τ ^ 3 * u₀ ^ 7 : ℝ) : ℂ) +
          ((τ ^ 4 : ℝ) : ℂ) * rem.eval (τ : ℂ) := by
  let b₂ : ℂ := (1 / 2 : ℂ) - b₁
  let s₁ := step3CoeffUpdate 0 0 0 b₁
  let s₂ := step3CoeffUpdate s₁.1 s₁.2.1 s₁.2.2 b₂
  let s₃ := step3CoeffUpdate s₂.1 s₂.2.1 s₂.2.2 b₂
  let s₄ := step3CoeffUpdate s₃.1 s₃.2.1 s₃.2.2 b₁
  obtain ⟨R₁, hR₁⟩ := cubicComplexStep3_poly_step 0 0 0 b₁ u₀ 0
  obtain ⟨R₂, hR₂⟩ := cubicComplexStep3_poly_step s₁.1 s₁.2.1 s₁.2.2 b₂ u₀ R₁
  obtain ⟨R₃, hR₃⟩ := cubicComplexStep3_poly_step s₂.1 s₂.2.1 s₂.2.2 b₂ u₀ R₂
  obtain ⟨R₄, hR₄⟩ := cubicComplexStep3_poly_step s₃.1 s₃.2.1 s₃.2.2 b₁ u₀ R₃
  let x : ℂ := (b₁.re : ℂ)
  let y : ℂ := (b₁.im : ℂ)
  have hx_conj : starRingEnd ℂ x = x := Complex.conj_ofReal _
  have hy_conj : starRingEnd ℂ y = y := Complex.conj_ofReal _
  have hb₁ : b₁ = x + y * Complex.I := by
    simp only [x, y]
    exact (Complex.re_add_im b₁).symm
  have hstar_b₁ : star b₁ = x - y * Complex.I := by
    rw [hb₁]
    simp only [star_add, star_mul, Complex.star_def, hx_conj, hy_conj, Complex.conj_I]
    ring
  have hnsq_b₁ : (Complex.normSq b₁ : ℂ) = x ^ 2 + y ^ 2 := by
    rw [← Complex.mul_conj b₁, ← Complex.star_def, hstar_b₁, hb₁]
    linear_combination -y ^ 2 * Complex.I_sq
  have hb₂_eq : b₂ = ((1 / 2 : ℂ) - x) - y * Complex.I := by
    simp only [b₂, hb₁]
    ring
  have hstar_b₂ : star b₂ = ((1 / 2 : ℂ) - x) + y * Complex.I := by
    rw [hb₂_eq]
    simp only [star_sub, star_mul, star_div₀, star_one, star_ofNat,
      Complex.star_def, hx_conj, hy_conj, Complex.conj_I]
    ring
  have hnsq_b₂ : (Complex.normSq b₂ : ℂ) = ((1 / 2 : ℂ) - x) ^ 2 + y ^ 2 := by
    rw [← Complex.mul_conj b₂, ← Complex.star_def, hstar_b₂, hb₂_eq]
    linear_combination -y ^ 2 * Complex.I_sq
  have hs₄_1 : s₄.1 = 1 := by
    dsimp only [s₄, s₃, s₂, s₁, step3CoeffUpdate, b₂]
    ring
  have hs₄_21 : s₄.2.1 = (3 / 2 : ℂ) := by
    dsimp only [s₄, s₃, s₂, s₁, step3CoeffUpdate]
    rw [hnsq_b₁, hnsq_b₂, hb₁, hb₂_eq]
    simp only [zero_add, add_zero, star_add, star_sub, star_mul, star_div₀, star_one,
      star_ofNat, star_zero, Complex.star_def, hx_conj, hy_conj, Complex.conj_I]
    linear_combination (2 * y ^ 2) * Complex.I_sq
  have hs₄_22 : s₄.2.2 - (5 / 2 : ℂ) = yoshidaComplexOrder3ErrorCoeff b₁ := by
    have hcoeff : yoshidaComplexOrder3ErrorCoeff b₁ =
        Complex.I * (((4 / 3 : ℝ) : ℂ) * y * (1 - x)) := by
      simp only [yoshidaComplexOrder3ErrorCoeff_def, x, y, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [hcoeff]
    dsimp only [s₄, s₃, s₂, s₁, step3CoeffUpdate]
    rw [hnsq_b₁, hnsq_b₂, hb₁, hb₂_eq]
    simp only [zero_add, add_zero, star_add, star_sub, star_mul, star_pow, star_div₀,
      star_one, star_ofNat, star_zero, Complex.star_def, map_neg, hx_conj, hy_conj,
      Complex.conj_I]
    norm_num
    linear_combination (15 / 2 : ℂ) * y ^ 2 * Complex.I_sq
  refine ⟨R₄, fun τ ↦ ?_⟩
  have hstep1 : cubicComplexStep3 b₁ (τ : ℂ) (u₀ : ℂ) =
      ((1 : ℂ) + s₁.1 * (τ : ℂ) * (u₀ : ℂ) ^ 2 + s₁.2.1 * (τ : ℂ) ^ 2 * (u₀ : ℂ) ^ 4 +
        s₁.2.2 * (τ : ℂ) ^ 3 * (u₀ : ℂ) ^ 6) * (u₀ : ℂ) + (τ : ℂ) ^ 4 * R₁.eval (τ : ℂ) := by
    simpa using hR₁ τ
  have hcomp : yoshidaComplexCubicStep3 b₁ b₂ (τ : ℂ) (u₀ : ℂ) =
      ((1 : ℂ) + s₄.1 * (τ : ℂ) * (u₀ : ℂ) ^ 2 + s₄.2.1 * (τ : ℂ) ^ 2 * (u₀ : ℂ) ^ 4 +
        s₄.2.2 * (τ : ℂ) ^ 3 * (u₀ : ℂ) ^ 6) * (u₀ : ℂ) + (τ : ℂ) ^ 4 * R₄.eval (τ : ℂ) := by
    simp only [yoshidaComplexCubicStep3_def]
    rw [hstep1, hR₂ τ, hR₃ τ, hR₄ τ]
  change yoshidaComplexCubicStep3 b₁ b₂ (τ : ℂ) (u₀ : ℂ) - _ = _
  rw [hcomp, hs₄_1, hs₄_21]
  have hC : s₄.2.2 = (5 / 2 : ℂ) + yoshidaComplexOrder3ErrorCoeff b₁ :=
    sub_eq_iff_eq_add'.mp hs₄_22
  rw [hC]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- **Local order reduction for Yoshida's complex fourth-order scheme**: for
$b_1 = \frac{1}{2} - yoshidaComplexB2$ from `\eqref{eq:CoefficientsYoshidaComplex}`, the
$\mathcal{O}(\tau^3)$ order-reduction coefficient `yoshidaComplexOrder3ErrorCoeff b₁` has strictly
nonzero imaginary part, contradicting fourth-order accuracy and reducing local accuracy to
$\mathcal{O}(\tau^3)$ (global order two). -/
theorem yoshidaComplexScheme_order_reduction :
    let b₁ : ℂ := yoshidaComplexScheme.b 0
    yoshidaComplexScheme.b 3 = b₁ ∧
    yoshidaComplexScheme.b 2 = yoshidaComplexScheme.b 1 ∧
    yoshidaComplexScheme.b 1 = (1 / 2 : ℂ) - b₁ ∧
    (yoshidaComplexOrder3ErrorCoeff b₁).im ≠ 0 := by
  intro b₁
  have hb0 : yoshidaComplexScheme.b 0 = 1 / 2 - yoshidaComplexB2 := yoshidaComplexScheme_b_0
  have hb1 : yoshidaComplexScheme.b 1 = yoshidaComplexB2 := yoshidaComplexScheme_b_1
  have hb2 : yoshidaComplexScheme.b 2 = yoshidaComplexB2 := yoshidaComplexScheme_b_2
  have hb3 : yoshidaComplexScheme.b 3 = 1 / 2 - yoshidaComplexB2 := yoshidaComplexScheme_b_3
  have h2 := yoshidaCubeRootTwo_cubed
  have h4 := yoshidaCubeRootFour_eq_sq
  have h2_pos := yoshidaCubeRootTwo_pos
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hre : b₁.re =
      (1 / 3 : ℝ) - (1 / 12 : ℝ) * yoshidaCubeRootTwo - (1 / 24 : ℝ) * yoshidaCubeRootFour := by
    simp only [b₁, hb0, Complex.sub_re, Complex.div_ofNat, Complex.one_re, yoshidaComplexB2_re]
    ring
  have him : b₁.im =
      -(Real.sqrt 3 / 12 : ℝ) * ((1 / 2 : ℝ) * yoshidaCubeRootFour - yoshidaCubeRootTwo) := by
    simp only [b₁, hb0, Complex.sub_im, Complex.div_ofNat, Complex.one_im, yoshidaComplexB2_im]
    ring
  have him_ne : b₁.im ≠ 0 := by
    rw [him, h4]
    intro heq
    have hfac : (1 / 2 : ℝ) * yoshidaCubeRootTwo ^ 2 - yoshidaCubeRootTwo = 0 := by
      have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3_pos
      nlinarith
    have hroot : yoshidaCubeRootTwo = 2 := by
      have h2_ne : yoshidaCubeRootTwo ≠ 0 := ne_of_gt h2_pos
      have hmul : yoshidaCubeRootTwo * ((1 / 2 : ℝ) * yoshidaCubeRootTwo - 1) = 0 := by
        linarith
      rcases mul_eq_zero.mp hmul with h0 | h1
      · exact absurd h0 h2_ne
      · linarith
    rw [hroot] at h2
    norm_num at h2
  have h1re_pos : 0 < 1 - b₁.re := by
    rw [hre, h4]
    nlinarith [sq_pos_of_pos h2_pos]
  refine ⟨by dsimp [b₁]; rw [hb3, hb0], by rw [hb2, hb1], ?_, ?_⟩
  · rw [hb1]
    dsimp [b₁]
    rw [hb0]
    ring
  · simp only [yoshidaComplexOrder3ErrorCoeff_def, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
    exact mul_ne_zero (mul_ne_zero (by norm_num) him_ne) (ne_of_gt h1re_pos)

/-- Non-degenerate local solution witnesses for Yoshida's complex stages $b_1$ and $b_2$,
establishing $\Re(b_1) \neq 0$ and $\Re(b_2) \neq 0$ (the finite-time blow-up regime of
Appendix B) together with explicit local solutions of $u'(t) = b_j |u(t)|^2 u(t)$ near $t = 0$
with $u(0) = 1$. -/
theorem yoshidaComplex_local_solution_witness :
    (yoshidaComplexScheme.b 0).re ≠ 0 ∧
    (yoshidaComplexScheme.b 1).re ≠ 0 ∧
    (∃ u : ℝ → ℂ, u 0 = 1 ∧
      ∀ᶠ t in nhds (0 : ℝ),
        HasDerivAt u (yoshidaComplexScheme.b 0 * cubicRhsComplex (u t)) t) ∧
    (∃ u : ℝ → ℂ, u 0 = 1 ∧
      ∀ᶠ t in nhds (0 : ℝ),
        HasDerivAt u (yoshidaComplexScheme.b 1 * cubicRhsComplex (u t)) t) := by
  have hb0 : yoshidaComplexScheme.b 0 = 1 / 2 - yoshidaComplexB2 := yoshidaComplexScheme_b_0
  have hb1 : yoshidaComplexScheme.b 1 = yoshidaComplexB2 := yoshidaComplexScheme_b_1
  have h2 := yoshidaCubeRootTwo_cubed
  have h4 := yoshidaCubeRootFour_eq_sq
  have h2_pos := yoshidaCubeRootTwo_pos
  have h2_lt : yoshidaCubeRootTwo < 2 := by
    by_contra hge
    push Not at hge
    have hsq : 4 ≤ yoshidaCubeRootTwo ^ 2 := by nlinarith
    nlinarith
  have hb0_re_pos : 0 < (yoshidaComplexScheme.b 0).re := by
    have hre : (yoshidaComplexScheme.b 0).re =
        (1 / 3 : ℝ) - (1 / 12 : ℝ) * yoshidaCubeRootTwo -
          (1 / 24 : ℝ) * yoshidaCubeRootFour := by
      simp only [hb0, Complex.sub_re, Complex.div_ofNat, Complex.one_re, yoshidaComplexB2_re]
      ring
    rw [hre, h4]
    nlinarith
  have hb1_re_pos : 0 < (yoshidaComplexScheme.b 1).re := by
    rw [hb1, yoshidaComplexB2_re, h4]
    nlinarith [sq_pos_of_pos h2_pos]
  exact ⟨ne_of_gt hb0_re_pos, ne_of_gt hb1_re_pos,
    cubic_complex_local_solution_witness (yoshidaComplexScheme.b 0),
    cubic_complex_local_solution_witness (yoshidaComplexScheme.b 1)⟩

end FourStageOrderReduction

end Papers.arxiv_2310_08969
