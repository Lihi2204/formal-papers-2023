module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. J. Gutierrez Guillen, E. Aldo Arroyo, P.
   Mardesic, D. Sugny, "Signatures of physical constraints in rotating rigid bodies",
   arXiv:2302.01758 (v1), https://arxiv.org/abs/2302.01758v1, DOI:
   https://doi.org/10.1088/1751-8121/acded5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2302_01758.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Integrals.SqrtQuadratic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Incomplete Elliptic Integral $F_{a,b}(c, u)$ and Appendix A Properties

This module formalizes the incomplete elliptic integral $F_{a,b}(c, u)$ and its diagonal
specialization $F_{a,b}(-bu, u)$ studied in Section 3 (Eqs. (10)–(14)), Section 4 (Eqs. (17)–(20)),
and Appendix A (Lemmas 9 and 10) of `arXiv:2302.01758v1`:

* The trigonometric integrand
  $h_{a,b,c}(\psi) = \frac{1 - b\cos^2\psi}{\sqrt{(a+b\cos^2\psi)(c+b\cos^2\psi)}}$,
  the half-TRE integral
  $I_{a,b}(c, \varepsilon) = \int_0^{\pi/2 - \varepsilon} h_{a,b,c}(\psi)\,d\psi$,
  and the incomplete elliptic integral
  $F_{a,b}(c, u) = \frac{1}{\sqrt{ab}} \int_u^1
  \frac{1 - bx}{\sqrt{x(1-x)(1+\frac{b}{a}x)(x+\frac{c}{b})}}\,dx$.
* The change of variables $x = \cos^2\psi$ giving
  $2 I_{a,b}(c, \varepsilon) = F_{a,b}(c, \sin^2\varepsilon)$ for $\varepsilon \in [0, \pi/2]$.
* The desingularizing substitution $x = u + (1 - u)y^2$ (Eqs. (34)–(35)), the negative radial
  derivative of the weight $g_{a,b}(x) = \frac{1 - bx}{\sqrt{bx(a+bx)}}$ (Eq. (36)), and strict
  anti-monotonicity of $u \mapsto F_{a,b}(-bu, u)$ on $(0, 1]$ (Lemma 9).
* The limiting behaviors $\lim_{u \to 0^+} F_{a,b}(-bu, u) = +\infty$ and
  $\lim_{u \to 1^-} F_{a,b}(-bu, u) = \pi \mathcal{I}(a,b)$ (Lemma 10).

## Main declarations

* `Papers.arxiv_2302_01758.trigIntegrand`, `Papers.arxiv_2302_01758.algIntegrand`,
  `Papers.arxiv_2302_01758.incompleteEllipticF`, `Papers.arxiv_2302_01758.halfTreIntegral`:
  integrands and elliptic integrals of the paper.
* `Papers.arxiv_2302_01758.two_mul_halfTreIntegral_eq_incompleteEllipticF`: change of variables
  $x = \cos^2\psi$.
* `Papers.arxiv_2302_01758.strictAntiOn_incompleteEllipticF_diag`: Lemma 9.
* `Papers.arxiv_2302_01758.tendsto_incompleteEllipticF_diag_nhdsGT_zero`,
  `Papers.arxiv_2302_01758.tendsto_incompleteEllipticF_diag_nhdsLT_one`: Lemma 10.

## Source correspondence

* `file_01_02_23.tex` (`arXiv:2302.01758v1`):
  - Section 3 Eqs. (10)–(13) & Section 4 Eqs. (17)–(20): `trigIntegrand`, `incompleteEllipticF`,
    `halfTreIntegral`, `two_mul_halfTreIntegral_eq_incompleteEllipticF`.
  - Appendix A, Eqs. (34)–(37): `strictAntiOn_incompleteEllipticF_diag`,
    `tendsto_incompleteEllipticF_diag_nhdsGT_zero` and
    `tendsto_incompleteEllipticF_diag_nhdsLT_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_01758

open Real MeasureTheory intervalIntegral Filter Set
open scoped Topology

/-! ### Integrands and integral definitions -/

/-- Trigonometric integrand
$h_{a,b,c}(\psi) = \frac{1 - b\cos^2\psi}{\sqrt{(a+b\cos^2\psi)(c+b\cos^2\psi)}}$
(Eq. (24) and Eq. (17)). -/
noncomputable def trigIntegrand (a b c ψ : ℝ) : ℝ :=
  (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2))

/-- Algebraic integrand $\frac{1 - b x}{\sqrt{x(1 - x)(a + b x)(c + b x)}}$ obtained under the
change of variables $x = \cos^2\psi$. -/
noncomputable def algIntegrand (a b c x : ℝ) : ℝ :=
  (1 - b * x) / √(x * (1 - x) * (a + b * x) * (c + b * x))

/-- Smooth radial weight $g_{a,b}(x) = \frac{1 - b x}{\sqrt{b x (a + b x)}}$ factoring the
diagonal integrand at $c = -b u$. -/
noncomputable def diagWeight (a b x : ℝ) : ℝ :=
  (1 - b * x) / √(b * x * (a + b * x))

/-- The incomplete elliptic integral $F_{a,b}(c, u)$ (Eq. (19) and Eq. (11)):
$F_{a,b}(c, u) = \frac{1}{\sqrt{ab}} \int_u^1
\frac{1 - b x}{\sqrt{x(1 - x)(1 + \frac{b}{a}x)(x + \frac{c}{b})}}\,dx$. -/
noncomputable def incompleteEllipticF (a b c u : ℝ) : ℝ :=
  (1 / √(a * b)) *
    ∫ x in u..1, (1 - b * x) / √(x * (1 - x) * (1 + (b / a) * x) * (x + c / b))

/-- Half-trajectory TRE integral
$I_{a,b}(c, \varepsilon) = \int_0^{\pi/2 - \varepsilon} h_{a,b,c}(\psi)\,d\psi$ (Eq. (20)). -/
noncomputable def halfTreIntegral (a b c ε : ℝ) : ℝ :=
  ∫ ψ in (0 : ℝ)..(π / 2 - ε), trigIntegrand a b c ψ

/-- Continuous extension of $u \mapsto F_{a,b}(-b u, u)$ to $(0, 1]$ with value
$\pi \mathcal{I}(a,b)$ at $u = 1$. -/
noncomputable def diagEllipticF (a b u : ℝ) : ℝ :=
  if u = 1 then π * geometricConstI a b else incompleteEllipticF a b (-b * u) u

/-- Definitional expansion of `trigIntegrand`. -/
theorem trigIntegrand_def (a b c ψ : ℝ) :
    trigIntegrand a b c ψ = (1 - b * cos ψ ^ 2) / √((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) :=
  rfl

/-- Definitional expansion of `algIntegrand`. -/
theorem algIntegrand_def (a b c x : ℝ) :
    algIntegrand a b c x = (1 - b * x) / √(x * (1 - x) * (a + b * x) * (c + b * x)) :=
  rfl

/-- Definitional expansion of `diagWeight`. -/
theorem diagWeight_def (a b x : ℝ) :
    diagWeight a b x = (1 - b * x) / √(b * x * (a + b * x)) :=
  rfl

/-- Definitional expansion of `incompleteEllipticF`. -/
theorem incompleteEllipticF_def (a b c u : ℝ) :
    incompleteEllipticF a b c u =
      (1 / √(a * b)) *
        ∫ x in u..1, (1 - b * x) / √(x * (1 - x) * (1 + (b / a) * x) * (x + c / b)) :=
  rfl

/-- Definitional expansion of `halfTreIntegral`. -/
theorem halfTreIntegral_def (a b c ε : ℝ) :
    halfTreIntegral a b c ε = ∫ ψ in (0 : ℝ)..(π / 2 - ε), trigIntegrand a b c ψ :=
  rfl

/-- Definitional expansion of `diagEllipticF`. -/
theorem diagEllipticF_def (a b u : ℝ) :
    diagEllipticF a b u =
      if u = 1 then π * geometricConstI a b else incompleteEllipticF a b (-b * u) u :=
  rfl

/-! ### Algebraic equivalence of $F_{a,b}(c, u)$ and $\int_u^1 \text{algIntegrand}$ -/

/-- For `a > 0` and `b > 0`, the prefactor $1/\sqrt{ab}$ combines with the denominator to give
`algIntegrand a b c x`. -/
theorem incompleteEllipticF_eq_integral_algIntegrand {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c u : ℝ) :
    incompleteEllipticF a b c u = ∫ x in u..1, algIntegrand a b c x := by
  rw [incompleteEllipticF, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  unfold algIntegrand
  have hab : 0 < a * b := mul_pos ha hb
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hprod : (x * (1 - x) * (1 + b / a * x) * (x + c / b)) * (a * b) =
      x * (1 - x) * (a + b * x) * (c + b * x) := by
    field_simp
    ring
  rw [one_div_mul_eq_div, div_div, ← Real.sqrt_mul' _ hab.le, hprod]

/-- Factoring `algIntegrand a b (-b * u) x` as `diagWeight a b x * (1 / √((x - u) * (1 - x)))`
for `0 ≤ u ≤ x ≤ 1`, `a > 0`, and `b > 0`. -/
theorem algIntegrand_diag_eq {a b u x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 ≤ u) (hux : u ≤ x) (hx1 : x ≤ 1) :
    algIntegrand a b (-b * u) x = diagWeight a b x * (1 / √((x - u) * (1 - x))) := by
  unfold algIntegrand diagWeight
  have hx0 : 0 ≤ x := hu0.trans hux
  have hxu : 0 ≤ x - u := sub_nonneg.2 hux
  have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx1
  have hq : 0 ≤ b * x * (a + b * x) := by positivity
  have hfac : x * (1 - x) * (a + b * x) * (-b * u + b * x) =
      (b * x * (a + b * x)) * ((x - u) * (1 - x)) := by ring
  rw [hfac, Real.sqrt_mul hq, mul_one_div, div_div]

/-- Positivity and continuity of `diagWeight a b` on `(0, ∞)` for `a > 0`, `b ∈ (0, 1)`. -/
theorem diagWeight_pos {a b x : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 < diagWeight a b x := by
  unfold diagWeight
  have hnum : 0 < 1 - b * x := by nlinarith
  positivity

theorem continuousOn_diagWeight {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) :
    ContinuousOn (diagWeight a b) (Ioi 0) := by
  unfold diagWeight
  refine ContinuousOn.div (by fun_prop) (ContinuousOn.sqrt (by fun_prop)) fun x hx ↦ ?_
  have hx0 : 0 < x := hx
  exact (Real.sqrt_pos.2 (by positivity)).ne'

/-- **Derivative formula Eq. (36)**: for `a > 0`, `b > 0`, `x > 0`,
`g'_{a,b}(x) = -b (a + (a + 2) b x) / (2 (b x (a + b x))^(3/2))`. -/
theorem hasDerivAt_diagWeight {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (diagWeight a b)
      (-(b * (a + (a + 2) * b * x)) / (2 * (b * x * (a + b * x)) * √(b * x * (a + b * x)))) x := by
  unfold diagWeight
  have hq : 0 < b * x * (a + b * x) := by positivity
  have hq' : HasDerivAt (fun t ↦ b * t * (a + b * t)) (b * (a + 2 * b * x)) x := by
    refine (((hasDerivAt_id x).const_mul b).mul
      ((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b))).congr_deriv ?_
    simp only [Pi.add_apply, id_eq]
    ring
  have hnum : HasDerivAt (fun t ↦ 1 - b * t) (-b) x := by
    refine ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul b)).congr_deriv ?_
    ring
  have hden : HasDerivAt (fun t ↦ √(b * t * (a + b * t)))
      (b * (a + 2 * b * x) / (2 * √(b * x * (a + b * x)))) x :=
    hq'.sqrt hq.ne'
  refine (hnum.div hden (Real.sqrt_pos.2 hq).ne').congr_deriv ?_
  have hsq : √(b * x * (a + b * x)) ^ 2 = b * x * (a + b * x) := Real.sq_sqrt hq.le
  have hne : √(b * x * (a + b * x)) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  field_simp
  rw [hsq]
  ring

/-- The smooth weight `diagWeight a b` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_diagWeight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictAntiOn (diagWeight a b) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_diagWeight ha hb) fun x hx ↦ ?_
  have hx0 : 0 < x := by simpa using hx
  rw [(hasDerivAt_diagWeight ha hb hx0).deriv]
  have hnum : 0 < b * (a + (a + 2) * b * x) := by positivity
  have hden : 0 < 2 * (b * x * (a + b * x)) * √(b * x * (a + b * x)) := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.2 hnum) hden

/-! ### Change of variables $x = \cos^2\psi$ -/

/-- **Change of variables $x = \cos^2\psi$ (Eq. (11) & Eq. (19))**:
for `a > 0`, `b > 0`, and `ε ∈ [0, π / 2]`,
`2 * halfTreIntegral a b c ε = incompleteEllipticF a b c (sin ε ^ 2)`. -/
theorem two_mul_halfTreIntegral_eq_incompleteEllipticF {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ π / 2) :
    2 * halfTreIntegral a b c ε = incompleteEllipticF a b c (sin ε ^ 2) := by
  rw [incompleteEllipticF_eq_integral_algIntegrand ha hb, halfTreIntegral]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := 0) (b := π / 2 - ε) (f := fun ψ ↦ cos ψ ^ 2)
    (f' := fun ψ ↦ -2 * sin ψ * cos ψ) (g := algIntegrand a b c)
    (by fun_prop)
    (fun ψ _ ↦ by
      refine ((hasDerivAt_cos ψ).pow 2).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring)
    (fun ψ hψ ↦ by
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hψ
      obtain ⟨hψ0, hψ1⟩ := hψ
      have hlt_pi : ψ < π := by linarith [Real.pi_pos]
      have hgt_neg : -(π / 2) < ψ := by linarith [Real.pi_pos]
      have hlt_half : ψ < π / 2 := by linarith
      have hs : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi hψ0.le hlt_pi.le
      have hc : 0 ≤ cos ψ := (cos_pos_of_mem_Ioo ⟨hgt_neg, hlt_half⟩).le
      nlinarith)
  have hlim0 : cos 0 ^ 2 = 1 := by simp
  have hlim1 : cos (π / 2 - ε) ^ 2 = sin ε ^ 2 := by rw [cos_pi_div_two_sub]
  rw [hlim0, hlim1, intervalIntegral.integral_symm (sin ε ^ 2) 1] at hsub
  have hcongr : ∫ ψ in (0 : ℝ)..(π / 2 - ε), (algIntegrand a b c ∘ fun ψ ↦ cos ψ ^ 2) ψ *
      (-2 * sin ψ * cos ψ) =
      ∫ ψ in (0 : ℝ)..(π / 2 - ε), -(2 * trigIntegrand a b c ψ) := by
    refine intervalIntegral.integral_congr_uIoo fun ψ hψ ↦ ?_
    rw [uIoo_of_le (by linarith)] at hψ
    obtain ⟨hψ0, hψ1⟩ := hψ
    have hlt_pi : ψ < π := by linarith [Real.pi_pos]
    have hgt_neg : -(π / 2) < ψ := by linarith [Real.pi_pos]
    have hlt_half : ψ < π / 2 := by linarith
    have hs : 0 < sin ψ := sin_pos_of_pos_of_lt_pi hψ0 hlt_pi
    have hc : 0 < cos ψ := cos_pos_of_mem_Ioo ⟨hgt_neg, hlt_half⟩
    dsimp only [Function.comp_apply, algIntegrand, trigIntegrand]
    have h1c : 1 - cos ψ ^ 2 = sin ψ ^ 2 := by linarith [sin_sq_add_cos_sq ψ]
    have hfac : cos ψ ^ 2 * sin ψ ^ 2 * (a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2) =
        (cos ψ * sin ψ) ^ 2 * ((a + b * cos ψ ^ 2) * (c + b * cos ψ ^ 2)) := by ring
    rw [h1c, hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsc : cos ψ * sin ψ ≠ 0 := by positivity
    field_simp
  rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hsub
  linarith

/-! ### Desingularization $x = u + (1 - u) y^2$ and Lemma 9 -/

/-- **Desingularization identity (Eq. (35))**: for `a > 0`, `b > 0`, and `u ∈ (0, 1)`,
`F_{a,b}(-b u, u) = ∫ y in 0..1, 2 * diagWeight a b (u + (1 - u) * y ^ 2) / √(1 - y ^ 2)`. -/
theorem incompleteEllipticF_diag_eq_desing {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) :
    incompleteEllipticF a b (-b * u) u =
      ∫ y in (0 : ℝ)..1, 2 * diagWeight a b (u + (1 - u) * y ^ 2) / √(1 - y ^ 2) := by
  rw [incompleteEllipticF_eq_integral_algIntegrand ha hb]
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := 1) (f := fun y ↦ u + (1 - u) * y ^ 2)
    (f' := fun y ↦ 2 * (1 - u) * y) (g := algIntegrand a b (-b * u))
    (by fun_prop)
    (fun y _ ↦ by
      refine ((hasDerivAt_const y u).add
        (((hasDerivAt_id y).pow 2).const_mul (1 - u))).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id]
      ring)
    (fun y hy ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hy
      obtain ⟨hy0, _⟩ := hy
      nlinarith)
  have hf0 : u + (1 - u) * (0 : ℝ) ^ 2 = u := by ring
  have hf1 : u + (1 - u) * (1 : ℝ) ^ 2 = 1 := by ring
  rw [hf0, hf1] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr_uIoo fun y hy ↦ ?_
  rw [uIoo_of_le zero_le_one] at hy
  obtain ⟨hy0, hy1⟩ := hy
  have hy_sq : y ^ 2 ≤ 1 := by nlinarith
  have hxu : u ≤ u + (1 - u) * y ^ 2 := by nlinarith [sq_nonneg y]
  have hx1 : u + (1 - u) * y ^ 2 ≤ 1 := by nlinarith
  dsimp only [Function.comp_apply]
  rw [algIntegrand_diag_eq ha hb hu0.le hxu hx1]
  have hd1 : u + (1 - u) * y ^ 2 - u = (1 - u) * y ^ 2 := by ring
  have hd2 : 1 - (u + (1 - u) * y ^ 2) = (1 - u) * (1 - y ^ 2) := by ring
  rw [hd1, hd2,
    show (1 - u) * y ^ 2 * ((1 - u) * (1 - y ^ 2)) = ((1 - u) * y) ^ 2 * (1 - y ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by nlinarith)]
  have h1u : 0 < 1 - u := sub_pos.2 hu1
  have h1y : 0 < 1 - y ^ 2 := by nlinarith
  have hsq1y : 0 < √(1 - y ^ 2) := Real.sqrt_pos.2 h1y
  field_simp

/-- Integrability of `x ↦ 1 / √((x - u) * (1 - x))` on `u..1`. -/
private lemma intervalIntegrable_diag_kernel (u : ℝ) :
    IntervalIntegrable (fun x ↦ 1 / √((x - u) * (1 - x))) volume u 1 :=
  TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub

/-- Value `∫ x in u..1, 1 / √((x - u) * (1 - x)) = π` for `u < 1`. -/
private lemma integral_diag_kernel {u : ℝ} (hu : u < 1) :
    ∫ x in u..1, 1 / √((x - u) * (1 - x)) = π :=
  TauCeti.integral_one_div_sqrt_mul_sub_mul_sub hu

/-- Integrability of `algIntegrand a b (-b * u)` on `u..1` for `0 < u < 1`. -/
theorem intervalIntegrable_algIntegrand_diag {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) :
    IntervalIntegrable (algIntegrand a b (-b * u)) volume u 1 := by
  have hmul : IntervalIntegrable
      (fun x ↦ diagWeight a b x * (1 / √((x - u) * (1 - x)))) volume u 1 :=
    (intervalIntegrable_diag_kernel u).continuousOn_mul
      ((continuousOn_diagWeight ha hb).mono (by
        rw [uIcc_of_le hu1.le]
        exact fun x hx ↦ hu0.trans_le hx.1))
  refine IntervalIntegrable.congr_ae hmul ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ ?_
  rw [uIoc_of_le hu1.le] at hx
  exact (algIntegrand_diag_eq ha hb hu0.le hx.1.le hx.2).symm

/-- Sandwich bounds `π * diagWeight a b 1 ≤ F_{a,b}(-b u, u) ≤ π * diagWeight a b u`
for `u ∈ (0, 1)`. -/
theorem incompleteEllipticF_diag_bounds {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u < 1) :
    π * diagWeight a b 1 ≤ incompleteEllipticF a b (-b * u) u ∧
      incompleteEllipticF a b (-b * u) u ≤ π * diagWeight a b u := by
  rw [incompleteEllipticF_eq_integral_algIntegrand ha hb]
  have hint1 : IntervalIntegrable (fun x ↦ diagWeight a b 1 * (1 / √((x - u) * (1 - x))))
      volume u 1 := (intervalIntegrable_diag_kernel u).const_mul _
  have hint2 : IntervalIntegrable (fun x ↦ diagWeight a b u * (1 / √((x - u) * (1 - x))))
      volume u 1 := (intervalIntegrable_diag_kernel u).const_mul _
  have hintM : IntervalIntegrable (algIntegrand a b (-b * u)) volume u 1 :=
    intervalIntegrable_algIntegrand_diag ha hb hu0 hu1
  have hanti := strictAntiOn_diagWeight ha hb
  constructor
  · have hle : ∀ x ∈ Icc u 1, diagWeight a b 1 * (1 / √((x - u) * (1 - x))) ≤
        algIntegrand a b (-b * u) x := by
      intro x hx
      rw [algIntegrand_diag_eq ha hb hu0.le hx.1 hx.2]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact hanti.antitoneOn (hu0.trans_le hx.1) zero_lt_one hx.2
    have h := intervalIntegral.integral_mono_on hu1.le hint1 hintM hle
    rw [intervalIntegral.integral_const_mul, integral_diag_kernel hu1, mul_comm] at h
    simpa [mul_comm] using h
  · have hle : ∀ x ∈ Icc u 1, algIntegrand a b (-b * u) x ≤
        diagWeight a b u * (1 / √((x - u) * (1 - x))) := by
      intro x hx
      rw [algIntegrand_diag_eq ha hb hu0.le hx.1 hx.2]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact hanti.antitoneOn hu0 (hu0.trans_le hx.1) hx.1
    have h := intervalIntegral.integral_mono_on hu1.le hintM hint2 hle
    rw [intervalIntegral.integral_const_mul, integral_diag_kernel hu1, mul_comm] at h
    simpa [mul_comm] using h

/-- Evaluation `diagWeight a b 1 = geometricConstI a b`. -/
theorem diagWeight_one (a b : ℝ) :
    diagWeight a b 1 = geometricConstI a b := by
  unfold diagWeight
  rw [geometricConstI_def]
  ring_nf

/-- **Lemma 10 (`\label{lema.F}`, part 2)**:
$\lim_{u \to 1^-} F_{a,b}(-b u, u) = \pi \mathcal{I}(a,b)$. -/
theorem tendsto_incompleteEllipticF_diag_nhdsLT_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun u ↦ incompleteEllipticF a b (-b * u) u) (𝓝[<] 1)
      (𝓝 (π * geometricConstI a b)) := by
  have hcont : ContinuousWithinAt (fun u ↦ π * diagWeight a b u) (Ioo 0 1) 1 :=
    (continuousAt_const.mul ((continuousOn_diagWeight ha hb).continuousAt
      (Ioi_mem_nhds zero_lt_one))).continuousWithinAt
  have hlimR : Tendsto (fun u ↦ π * diagWeight a b u) (𝓝[<] 1) (𝓝 (π * geometricConstI a b)) := by
    rw [← diagWeight_one a b]
    exact hcont.tendsto.mono_left (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT zero_lt_one))
  have hlo : (fun _ : ℝ ↦ π * geometricConstI a b) ≤ᶠ[𝓝[<] 1]
      (fun u ↦ incompleteEllipticF a b (-b * u) u) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    rw [← diagWeight_one a b]
    exact (incompleteEllipticF_diag_bounds ha hb hu.1 hu.2).1
  have hhi : (fun u ↦ incompleteEllipticF a b (-b * u) u) ≤ᶠ[𝓝[<] 1]
      (fun u ↦ π * diagWeight a b u) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    exact (incompleteEllipticF_diag_bounds ha hb hu.1 hu.2).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimR hlo hhi

/-- **Lemma 10 (`\label{lema.F}`, part 1)**: $\lim_{u \to 0^+} F_{a,b}(-b u, u) = +\infty$. -/
theorem tendsto_incompleteEllipticF_diag_nhdsGT_zero {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b)
    (hb1 : b < 1) :
    Tendsto (fun u ↦ incompleteEllipticF a b (-b * u) u) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  set c0 := (1 - b / 2) / √(b * (a + b / 2))
  have hc0 : 0 < c0 := by
    have : 0 < 1 - b / 2 := by linarith
    positivity
  have hlim : Tendsto (fun u ↦ c0 * Real.log ((1 / 2) / u)) (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop hc0 ?_
    refine Real.tendsto_log_atTop.comp ?_
    refine Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) ?_
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero
  filter_upwards [hlim.eventually (eventually_ge_atTop M),
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with u hM hu
  have hu0 : 0 < u := hu.1
  have hu4 : u < 1 / 4 := hu.2
  have hu1 : u < 1 := by linarith
  have h12 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hintM : IntervalIntegrable (algIntegrand a b (-b * u)) volume u 1 :=
    intervalIntegrable_algIntegrand_diag ha hb0 hu0 hu1
  have hintSub : IntervalIntegrable (algIntegrand a b (-b * u)) volume u (1 / 2) :=
    hintM.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le hu1.le]
      exact Icc_subset_Icc_right h12)
  have hintLog : IntervalIntegrable (fun x ↦ c0 * x⁻¹) volume u (1 / 2) :=
    ((continuousOn_id.inv₀ (fun x hx ↦ by
      rw [uIcc_of_le (by linarith)] at hx
      have : 0 < x := hu0.trans_le hx.1
      exact this.ne')).const_mul c0).intervalIntegrable
  have hnonneg : 0 ≤ ∫ x in (1 / 2 : ℝ)..1, algIntegrand a b (-b * u) x := by
    refine intervalIntegral.integral_nonneg h12 fun x hx ↦ ?_
    obtain ⟨hx1, hx2⟩ := hx
    rw [algIntegrand_diag_eq ha hb0 hu0.le (by linarith) hx2]
    exact mul_nonneg (diagWeight_pos ha hb0 hb1 (by linarith) hx2).le (by positivity)
  have hmono : ∫ x in u..(1 / 2 : ℝ), c0 * x⁻¹ ≤
      ∫ x in u..(1 / 2 : ℝ), algIntegrand a b (-b * u) x := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    refine MeasureTheory.setIntegral_mono_on hintLog.1 hintSub.1 measurableSet_Ioc fun x hx ↦ ?_
    obtain ⟨hx1, hx2⟩ := hx
    rw [algIntegrand_diag_eq ha hb0 hu0.le hx1.le (by linarith)]
    have hx0 : 0 < x := hu0.trans hx1
    have h1x : 0 < 1 - x := by linarith
    have hxu : 0 < x - u := sub_pos.2 hx1
    unfold diagWeight
    rw [div_mul_div_comm, mul_one, ← Real.sqrt_mul (by positivity)]
    have hnum_nonneg : 0 ≤ 1 - b / 2 := by linarith
    have hnum_le : 1 - b / 2 ≤ 1 - b * x := by nlinarith
    have hden_pos : 0 < √(b * x * (a + b * x) * ((x - u) * (1 - x))) := by positivity
    have hden_le : √(b * x * (a + b * x) * ((x - u) * (1 - x))) ≤ √(b * (a + b / 2)) * x := by
      conv_rhs => rw [← Real.sqrt_sq hx0.le, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have h1 : (x - u) * (1 - x) ≤ x := by nlinarith
      have h2 : a + b * x ≤ a + b / 2 := by linarith
      have h3 : 0 ≤ b * x * (a + b * x) := by positivity
      have h4 : 0 ≤ b * x := by positivity
      have h5 : b * x * (a + b * x) ≤ b * x * (a + b / 2) := mul_le_mul_of_nonneg_left h2 h4
      calc b * x * (a + b * x) * ((x - u) * (1 - x))
          ≤ b * x * (a + b * x) * x := mul_le_mul_of_nonneg_left h1 h3
        _ ≤ b * x * (a + b / 2) * x := mul_le_mul_of_nonneg_right h5 hx0.le
        _ = b * (a + b / 2) * x ^ 2 := by ring
    calc c0 * x⁻¹ = (1 - b / 2) / (√(b * (a + b / 2)) * x) := by
          unfold c0
          rw [div_mul_eq_div_div, ← div_eq_mul_inv]
      _ ≤ (1 - b * x) / √(b * x * (a + b * x) * ((x - u) * (1 - x))) :=
          div_le_div₀ (by linarith) hnum_le hden_pos hden_le
  have hlog : ∫ x in u..(1 / 2 : ℝ), c0 * x⁻¹ = c0 * Real.log ((1 / 2) / u) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hu0 (by norm_num)]
  rw [incompleteEllipticF_eq_integral_algIntegrand ha hb0,
    ← intervalIntegral.integral_add_adjacent_intervals hintSub
      (hintM.mono_set (by
        rw [uIcc_of_le h12, uIcc_of_le hu1.le]
        exact Icc_subset_Icc_left (by linarith)))]
  linarith

private lemma intervalIntegrable_unit_semicircle :
    IntervalIntegrable (fun y ↦ 1 / √(1 - y ^ 2)) volume 0 1 := by
  have h := TauCeti.intervalIntegrable_one_div_sqrt_mul_sub_mul_sub (a := -1) (b := 1)
  have hsub : IntervalIntegrable (fun x ↦ 1 / √((x - -1) * (1 - x))) volume 0 1 :=
    h.mono_set (by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left (by norm_num))
  refine IntervalIntegrable.congr_ae hsub (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have : (y - -1) * (1 - y) = 1 - y ^ 2 := by ring
  rw [this]

private lemma intervalIntegrable_desing {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    IntervalIntegrable
      (fun y ↦ 2 * diagWeight a b (u + (1 - u) * y ^ 2) / √(1 - y ^ 2)) volume 0 1 := by
  have hmaps : MapsTo (fun y : ℝ ↦ u + (1 - u) * y ^ 2) (uIcc 0 1) (Ioi 0) := by
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    change 0 < u + (1 - u) * y ^ 2
    have : 0 ≤ (1 - u) * y ^ 2 := mul_nonneg (sub_nonneg.2 hu1) (sq_nonneg y)
    linarith
  have hm := intervalIntegrable_unit_semicircle.continuousOn_mul
    (ContinuousOn.mul (continuousOn_const (c := (2 : ℝ)))
      ((continuousOn_diagWeight ha hb).comp (by fun_prop) hmaps))
  refine IntervalIntegrable.congr_ae hm (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.mul_apply, Function.comp_apply]
  rw [mul_one_div]

/-- **Lemma 9**: For `a > 0` and `b ∈ (0, 1)`, the function
`u ↦ F_{a,b}(-b u, u)` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_incompleteEllipticF_diag {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    StrictAntiOn (fun u ↦ incompleteEllipticF a b (-b * u) u) (Ioc 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  dsimp only
  rcases eq_or_lt_of_le hu₂.2 with rfl | hu₂1
  · have hzero : incompleteEllipticF a b (-b * 1) 1 = 0 := by simp [incompleteEllipticF]
    rw [hzero]
    have hlow := (incompleteEllipticF_diag_bounds ha hb0 hu₁.1 hlt).1
    rw [diagWeight_one a b] at hlow
    have hpos : 0 < π * geometricConstI a b := mul_pos Real.pi_pos (geometricConstI_pos ha hb0 hb1)
    linarith
  · rw [incompleteEllipticF_diag_eq_desing ha hb0 hu₁.1 (hlt.trans hu₂1),
      incompleteEllipticF_diag_eq_desing ha hb0 hu₂.1 hu₂1]
    have hanti := strictAntiOn_diagWeight ha hb0
    have hmaps1 : MapsTo (fun y : ℝ ↦ u₁ + (1 - u₁) * y ^ 2) (Icc 0 (1 / 2)) (Ioi 0) := by
      intro y _
      change 0 < u₁ + (1 - u₁) * y ^ 2
      have : 0 ≤ (1 - u₁) * y ^ 2 := mul_nonneg (sub_nonneg.2 hu₁.2) (sq_nonneg y)
      linarith [hu₁.1]
    have hmaps2 : MapsTo (fun y : ℝ ↦ u₂ + (1 - u₂) * y ^ 2) (Icc 0 (1 / 2)) (Ioi 0) := by
      intro y _
      change 0 < u₂ + (1 - u₂) * y ^ 2
      have : 0 ≤ (1 - u₂) * y ^ 2 := mul_nonneg (sub_nonneg.2 hu₂.2) (sq_nonneg y)
      linarith [hu₂.1]
    have hcont1 : ContinuousOn
        (fun y ↦ 2 * diagWeight a b (u₁ + (1 - u₁) * y ^ 2) / √(1 - y ^ 2)) (Icc 0 (1 / 2)) := by
      refine ContinuousOn.div (ContinuousOn.mul continuousOn_const
        ((continuousOn_diagWeight ha hb0).comp (by fun_prop) hmaps1))
        (ContinuousOn.sqrt (by fun_prop)) fun y hy ↦ ?_
      have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      exact (Real.sqrt_pos.2 this).ne'
    have hcont2 : ContinuousOn
        (fun y ↦ 2 * diagWeight a b (u₂ + (1 - u₂) * y ^ 2) / √(1 - y ^ 2)) (Icc 0 (1 / 2)) := by
      refine ContinuousOn.div (ContinuousOn.mul continuousOn_const
        ((continuousOn_diagWeight ha hb0).comp (by fun_prop) hmaps2))
        (ContinuousOn.sqrt (by fun_prop)) fun y hy ↦ ?_
      have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      exact (Real.sqrt_pos.2 this).ne'
    have hlt_half : ∫ y in (0 : ℝ)..(1 / 2),
        2 * diagWeight a b (u₂ + (1 - u₂) * y ^ 2) / √(1 - y ^ 2) <
        ∫ y in (0 : ℝ)..(1 / 2),
        2 * diagWeight a b (u₁ + (1 - u₁) * y ^ 2) / √(1 - y ^ 2) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by norm_num) hcont2 hcont1 (fun y hy ↦ ?_)
        ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
      · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two)
          (Real.sqrt_nonneg _)
        have hm1 : 0 < u₁ + (1 - u₁) * y ^ 2 := by nlinarith [hu₁.1, sq_nonneg y]
        have hm2 : 0 < u₂ + (1 - u₂) * y ^ 2 := by nlinarith [hu₂.1, sq_nonneg y]
        refine hanti.antitoneOn hm1 hm2 ?_
        have hy1 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
        nlinarith
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
          sub_zero, Real.sqrt_one, div_one]
        exact mul_lt_mul_of_pos_left (hanti hu₁.1 hu₂.1 hlt) two_pos
    have hint1 := intervalIntegrable_desing ha hb0 hu₁.1 hu₁.2
    have hint2 := intervalIntegrable_desing ha hb0 hu₂.1 hu₂.2
    have hle_top : ∫ y in (1 / 2 : ℝ)..1,
        2 * diagWeight a b (u₂ + (1 - u₂) * y ^ 2) / √(1 - y ^ 2) ≤
        ∫ y in (1 / 2 : ℝ)..1,
        2 * diagWeight a b (u₁ + (1 - u₁) * y ^ 2) / √(1 - y ^ 2) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hint2.mono_set (by
          rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_left (by norm_num)))
        (hint1.mono_set (by
          rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_left (by norm_num)))
        fun y hy ↦ ?_
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        (Real.sqrt_nonneg _)
      have hm1 : 0 < u₁ + (1 - u₁) * y ^ 2 := by nlinarith [hu₁.1, sq_nonneg y]
      have hm2 : 0 < u₂ + (1 - u₂) * y ^ 2 := by nlinarith [hu₂.1, sq_nonneg y]
      refine hanti.antitoneOn hm1 hm2 ?_
      have hy1 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
      nlinarith
    have hsplit1 : ∫ y in (0 : ℝ)..1,
        2 * diagWeight a b (u₁ + (1 - u₁) * y ^ 2) / √(1 - y ^ 2) =
        (∫ y in (0 : ℝ)..(1 / 2),
          2 * diagWeight a b (u₁ + (1 - u₁) * y ^ 2) / √(1 - y ^ 2)) +
        ∫ y in (1 / 2 : ℝ)..1,
          2 * diagWeight a b (u₁ + (1 - u₁) * y ^ 2) / √(1 - y ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint1.mono_set (by
          rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_right (by norm_num)))
        (hint1.mono_set (by
          rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_left (by norm_num)))).symm
    have hsplit2 : ∫ y in (0 : ℝ)..1,
        2 * diagWeight a b (u₂ + (1 - u₂) * y ^ 2) / √(1 - y ^ 2) =
        (∫ y in (0 : ℝ)..(1 / 2),
          2 * diagWeight a b (u₂ + (1 - u₂) * y ^ 2) / √(1 - y ^ 2)) +
        ∫ y in (1 / 2 : ℝ)..1,
          2 * diagWeight a b (u₂ + (1 - u₂) * y ^ 2) / √(1 - y ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint2.mono_set (by
          rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_right (by norm_num)))
        (hint2.mono_set (by
          rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_left (by norm_num)))).symm
    linarith

/-- Strict anti-monotonicity of the continuous extension `diagEllipticF a b` on `(0, 1]`. -/
theorem strictAntiOn_diagEllipticF {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    StrictAntiOn (diagEllipticF a b) (Ioc 0 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have h1ne : u₁ ≠ 1 := (lt_of_lt_of_le hlt hu₂.2).ne
  rcases eq_or_lt_of_le hu₂.2 with rfl | hu₂1
  · simp only [diagEllipticF, h1ne, ↓reduceIte]
    have hanti := strictAntiOn_incompleteEllipticF_diag ha hb0 hb1
    obtain ⟨umid, hum1, hum2⟩ := exists_between hlt
    have hle : π * geometricConstI a b ≤ incompleteEllipticF a b (-b * umid) umid := by
      have hbnd := (incompleteEllipticF_diag_bounds ha hb0 (hu₁.1.trans hum1) hum2).1
      rwa [diagWeight_one a b] at hbnd
    exact hle.trans_lt (hanti hu₁ ⟨hu₁.1.trans hum1, hum2.le⟩ hum1)
  · simp only [diagEllipticF, h1ne, hu₂1.ne, ↓reduceIte]
    exact strictAntiOn_incompleteEllipticF_diag ha hb0 hb1 hu₁ hu₂ hlt

/-- Continuity of `diagEllipticF a b` on `(0, 1]`. -/
theorem continuousOn_diagEllipticF {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    ContinuousOn (diagEllipticF a b) (Ioc 0 1) := by
  intro u₀ hu₀
  rcases eq_or_lt_of_le hu₀.2 with rfl | hu₀1
  · have hlim := tendsto_incompleteEllipticF_diag_nhdsLT_one ha hb0
    have hcongr : (fun u ↦ incompleteEllipticF a b (-b * u) u) =ᶠ[𝓝[<] 1] diagEllipticF a b := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
      simp [diagEllipticF, hu.2.ne]
    have hlim' : Tendsto (diagEllipticF a b) (𝓝[<] 1) (𝓝 (diagEllipticF a b 1)) := by
      simp only [diagEllipticF, ↓reduceIte]
      exact hlim.congr' hcongr
    have hcont_ioo : ContinuousWithinAt (diagEllipticF a b) (Ioo 0 1) 1 :=
      hlim'.mono_left (nhdsWithin_mono 1 Ioo_subset_Iio_self)
    have hins : insert (1 : ℝ) (Ioo 0 1) = Ioc 0 1 := insert_right_Ioo zero_lt_one
    rw [← hins]
    exact continuousWithinAt_insert_self.2 hcont_ioo
  · have h1u₀ : 0 < 1 - u₀ := sub_pos.2 hu₀1
    have hu₀0 : 0 < u₀ := hu₀.1
    obtain ⟨δ, hδ0, hδlo, hδhi⟩ : ∃ δ > 0, δ < u₀ ∧ u₀ + δ < 1 := by
      refine ⟨min (u₀ / 2) ((1 - u₀) / 2), by positivity, ?_, ?_⟩
      · exact (min_le_left _ _).trans_lt (by linarith)
      · have := min_le_right (u₀ / 2) ((1 - u₀) / 2)
        linarith
    have hdom_int : IntervalIntegrable
        (fun y ↦ 2 * diagWeight a b δ / √(1 - y ^ 2)) volume 0 1 := by
      simpa [div_eq_mul_inv] using
        intervalIntegrable_unit_semicircle.const_mul (2 * diagWeight a b δ)
    have hnhds : Ioo δ (u₀ + δ) ∈ 𝓝 u₀ := Ioo_mem_nhds hδlo (by linarith)
    have hlim : Tendsto (fun u ↦ incompleteEllipticF a b (-b * u) u) (𝓝 u₀)
        (𝓝 (incompleteEllipticF a b (-b * u₀) u₀)) := by
      have heq : (fun u ↦ incompleteEllipticF a b (-b * u) u) =ᶠ[𝓝 u₀]
          (fun u ↦ ∫ y in (0 : ℝ)..1,
            2 * diagWeight a b (u + (1 - u) * y ^ 2) / √(1 - y ^ 2)) := by
        filter_upwards [hnhds] with u hu
        exact incompleteEllipticF_diag_eq_desing ha hb0 (hδ0.trans hu.1) (hu.2.trans hδhi)
      rw [tendsto_congr' heq, incompleteEllipticF_diag_eq_desing ha hb0 hu₀.1 hu₀1]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun y ↦ 2 * diagWeight a b δ / √(1 - y ^ 2)) ?_ ?_ hdom_int ?_
      · filter_upwards [hnhds] with u hu
        have hdes :=
          intervalIntegrable_desing ha hb0 (hδ0.trans hu.1) (hu.2.trans hδhi).le
        exact hdes.aestronglyMeasurable_restrict_uIoc
      · filter_upwards [hnhds] with u hu
        refine Filter.Eventually.of_forall fun y hy ↦ ?_
        rw [uIoc_of_le zero_le_one] at hy
        have hu0 : 0 < u := hδ0.trans hu.1
        have hu1 : u < 1 := hu.2.trans hδhi
        have hx0 : δ ≤ u + (1 - u) * y ^ 2 := by nlinarith [hu.1, sq_nonneg y]
        have hx1 : u + (1 - u) * y ^ 2 ≤ 1 := by
          have : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
          nlinarith
        have hw_pos : 0 ≤ diagWeight a b (u + (1 - u) * y ^ 2) :=
          (diagWeight_pos ha hb0 hb1 (hδ0.trans_le hx0) hx1).le
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two hw_pos)
          (Real.sqrt_nonneg _))]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two)
          (Real.sqrt_nonneg _)
        exact (strictAntiOn_diagWeight ha hb0).antitoneOn hδ0 (hδ0.trans_le hx0) hx0
      · refine Filter.Eventually.of_forall fun y hy ↦ ?_
        rw [uIoc_of_le zero_le_one] at hy
        have hc_arg : ContinuousAt (fun u ↦ u + (1 - u) * y ^ 2) u₀ := by fun_prop
        have hc_w : ContinuousAt (diagWeight a b) (u₀ + (1 - u₀) * y ^ 2) :=
          (continuousOn_diagWeight ha hb0).continuousAt
            (Ioi_mem_nhds (by nlinarith [hu₀.1, sq_nonneg y]))
        exact ((continuousAt_const.mul (hc_w.comp (f := fun u ↦ u + (1 - u) * y ^ 2)
          hc_arg)).div_const _).tendsto
    have heq' : diagEllipticF a b =ᶠ[𝓝 u₀] (fun u ↦ incompleteEllipticF a b (-b * u) u) := by
      filter_upwards [hnhds] with u hu
      simp [diagEllipticF, (hu.2.trans hδhi).ne]
    have hca : ContinuousAt (diagEllipticF a b) u₀ := by
      rw [ContinuousAt, diagEllipticF, ite_eq_right_iff.2 (fun h ↦ absurd h hu₀1.ne)]
      exact hlim.congr' heq'.symm
    exact hca.continuousWithinAt

end Papers.arxiv_2302_01758
