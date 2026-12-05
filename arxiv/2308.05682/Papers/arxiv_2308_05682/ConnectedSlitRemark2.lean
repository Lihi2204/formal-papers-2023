module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan V. Fyodorov, "On the density of complex
   eigenvalues of Wigner reaction matrix in a disordered or chaotic system with absorption",
   arXiv:2308.05682 (v1), https://arxiv.org/abs/2308.05682. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05682.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Remark 2: Complex Cartan Variable, Branch-Side Sign Condition, and Cut Distributional Limit

Formalization of Remark 2 of Yan V. Fyodorov (`arXiv:2308.05682v1`, Section 2.2, lines 368–386,
Eqs. `\ref{xtilddef}` and `\ref{corrGperf1xtild}`): complex extension $\tilde{x}(p, q)$ of the
Cartan variable, exact real and imaginary parts along $q = -v - i\varepsilon$, the exact region
$v^2 < u^2 + \gamma^2$ where $\mathrm{Im}\,\tilde{x} > 0$, a counterexample showing that
$\tilde{x} \to -x_\gamma + i 0$ fails when $v^2 \ge u^2 + \gamma^2$ (e.g. $(\gamma, u, v) =
(1, 0, 2)$), and the finite-$\eta$ and distributional cut-jump identities of lines 380–385.

## Main declarations

- `cartanVarComplex`: complex Cartan coordinate $\tilde{x} = (p^2 + q^2 + \gamma^2)/(2\gamma q)$.
- `corrGperf1_complex_xtild`: complexified Remark 2 ratio formula
  $((p^2 + q^2 + 2\gamma q \lambda + \gamma^2)/(p^2 + q^2 + 2\gamma q \lambda_1 + \gamma^2))^M
  = ((\tilde{x} + \lambda)/(\tilde{x} + \lambda_1))^M$.
- `cartanVarComplex_neg_sub_I_eq`, `cartanVarComplex_neg_sub_I_tendsto`,
  `cartanVarComplex_neg_sub_I_im_pos`, `cartanVarComplex_neg_sub_I_im_pos_witness`:
  exact real/imaginary decomposition along $q = -v - i\varepsilon$, convergence to $-x_\gamma$,
  and positive imaginary part when $v^2 < u^2 + \gamma^2$.
- `erratum_remark2_cartanVarComplex_im_neg`: verified counterexample to the unconditional claim
  $q \to -v - i 0 \implies \tilde{x} \to -x_\gamma + i 0$ (line 378) when $u^2 + \gamma^2 \le v^2$,
  instantiated at $(\gamma, u, v) = (1, 0, 2)$.
- `remark2_kernel_finite_eta_deriv`, `tendsto_im_remark2_kernel_x`,
  `tendsto_im_remark2_kernel_lam1`, `remark2_kernel_witness`:
  finite-$\eta$ derivative identity and $\eta \to 0^+$ distributional limits of
  $\mathrm{Im}(((-x + i\eta + \lambda)/(-x + i\eta + \lambda_1))^M)$ in both $x$ and
  $\lambda_1$.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.2, Remark 2 (lines 368–386, Eqs. `\ref{xtilddef}` and `\ref{corrGperf1xtild}`).

## Formalization notes

- Line 378 asserts unconditionally that $q \to -v - i 0$ implies $\tilde{x} \to -x_\gamma + i 0$;
  this holds only when $u^2 + \gamma^2 > v^2$ (`cartanVarComplex_neg_sub_I_im_pos`) and has
  strictly negative imaginary part $\tilde{x} \to -x_\gamma - i 0$ whenever $u^2 + \gamma^2 \le v^2$
  (`erratum_remark2_cartanVarComplex_im_neg`). See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2308_05682

public section

open scoped Interval

/-! ### 1. Complex Cartan Variable and Branch-Side Sign Analysis -/

/-- Complex Cartan coordinate $\tilde{x}(p, q) = \frac{p^2 + q^2 + \gamma^2}{2 \gamma q}$
(Eq. `\ref{xtilddef}`). -/
noncomputable def cartanVarComplex (γ : ℝ) (p q : ℂ) : ℂ :=
  (p ^ 2 + q ^ 2 + (γ : ℂ) ^ 2) / (2 * (γ : ℂ) * q)

/-- Unfolding lemma for `cartanVarComplex`. -/
theorem cartanVarComplex_def (γ : ℝ) (p q : ℂ) :
    cartanVarComplex γ p q = (p ^ 2 + q ^ 2 + (γ : ℂ) ^ 2) / (2 * (γ : ℂ) * q) := by
  unfold cartanVarComplex
  rfl

/-- Agreement of `cartanVarComplex` with `cartanVar` on real arguments. -/
theorem cartanVarComplex_ofReal (γ u v : ℝ) :
    cartanVarComplex γ (u : ℂ) (v : ℂ) = (cartanVar γ u v : ℂ) := by
  rw [cartanVarComplex_def, cartanVar_def]
  push_cast
  rfl

/-- Complexified Remark 2 channel ratio (Eq. `\ref{corrGperf1xtild}`): for $\gamma \ne 0$,
$q \ne 0$, and nonvanishing denominator, the channel product equals
$((\tilde{x} + \lambda)/(\tilde{x} + \lambda_1))^M$. -/
theorem corrGperf1_complex_xtild (M : ℕ) {γ : ℝ} (hγ : γ ≠ 0) {p q : ℂ} (hq : q ≠ 0)
    (lam lam1 : ℝ)
    (hden : p ^ 2 + q ^ 2 + 2 * (γ : ℂ) * q * (lam1 : ℂ) + (γ : ℂ) ^ 2 ≠ 0) :
    ((p ^ 2 + q ^ 2 + 2 * (γ : ℂ) * q * (lam : ℂ) + (γ : ℂ) ^ 2) /
        (p ^ 2 + q ^ 2 + 2 * (γ : ℂ) * q * (lam1 : ℂ) + (γ : ℂ) ^ 2)) ^ M =
      ((cartanVarComplex γ p q + (lam : ℂ)) / (cartanVarComplex γ p q + (lam1 : ℂ))) ^ M := by
  rw [cartanVarComplex_def]
  have h2gq : 2 * (γ : ℂ) * q ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hγ)) hq
  have hden2 : (p ^ 2 + q ^ 2 + (γ : ℂ) ^ 2) / (2 * (γ : ℂ) * q) + (lam1 : ℂ) ≠ 0 := by
    intro h0
    apply hden
    have hm := congrArg (· * (2 * (γ : ℂ) * q)) h0
    rw [add_mul, div_mul_cancel₀ _ h2gq, zero_mul] at hm
    linear_combination hm
  congr 1
  have h1 : (p ^ 2 + q ^ 2 + (γ : ℂ) ^ 2) / (2 * (γ : ℂ) * q) + (lam : ℂ) =
      (p ^ 2 + q ^ 2 + 2 * (γ : ℂ) * q * (lam : ℂ) + (γ : ℂ) ^ 2) / (2 * (γ : ℂ) * q) := by
    rw [div_add' _ _ _ h2gq]; ring_nf
  have h2 : (p ^ 2 + q ^ 2 + (γ : ℂ) ^ 2) / (2 * (γ : ℂ) * q) + (lam1 : ℂ) =
      (p ^ 2 + q ^ 2 + 2 * (γ : ℂ) * q * (lam1 : ℂ) + (γ : ℂ) ^ 2) / (2 * (γ : ℂ) * q) := by
    rw [div_add' _ _ _ h2gq]; ring_nf
  rw [h1, h2, div_div_div_cancel_right₀ h2gq]

/-- Exact real and imaginary parts of $\tilde{x}(u, -v - i\varepsilon)$ for real $u, v, \varepsilon$
with $\gamma \ne 0$ and $(v, \varepsilon) \ne (0, 0)$:
$\mathrm{Im}\,\tilde{x}(u, -v - i\varepsilon) =
\frac{\varepsilon (u^2 + \gamma^2 - v^2 - \varepsilon^2)}{2\gamma (v^2 + \varepsilon^2)}$. -/
theorem cartanVarComplex_neg_sub_I_eq {γ u v ε : ℝ} (hγ : γ ≠ 0) (hvε : v ≠ 0 ∨ ε ≠ 0) :
    cartanVarComplex γ (u : ℂ) ((-v : ℂ) - (ε : ℂ) * Complex.I) =
      ((-v * (u ^ 2 + v ^ 2 + ε ^ 2 + γ ^ 2) / (2 * γ * (v ^ 2 + ε ^ 2)) : ℝ) : ℂ) +
        ((ε * (u ^ 2 + γ ^ 2 - v ^ 2 - ε ^ 2) / (2 * γ * (v ^ 2 + ε ^ 2)) : ℝ) : ℂ) *
          Complex.I := by
  rw [cartanVarComplex_def]
  have hsq_pos : 0 < v ^ 2 + ε ^ 2 := by
    rcases hvε with hv | hε
    · positivity
    · positivity
  have hq_ne : (-v : ℂ) - (ε : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
      Complex.zero_re, Complex.sub_im, Complex.neg_im, Complex.mul_im, add_zero,
      Complex.zero_im] at hre him
    rcases hvε with hv | hε
    · exact hv (by linarith)
    · exact hε (by linarith)
  have hden_c : 2 * (γ : ℂ) * ((-v : ℂ) - (ε : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hγ)) hq_ne
  have hden_r : 2 * γ * (v ^ 2 + ε ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hγ) hsq_pos.ne'
  have hrhs :
      ((-v * (u ^ 2 + v ^ 2 + ε ^ 2 + γ ^ 2) / (2 * γ * (v ^ 2 + ε ^ 2)) : ℝ) : ℂ) +
        ((ε * (u ^ 2 + γ ^ 2 - v ^ 2 - ε ^ 2) / (2 * γ * (v ^ 2 + ε ^ 2)) : ℝ) : ℂ) *
          Complex.I =
      (((-v * (u ^ 2 + v ^ 2 + ε ^ 2 + γ ^ 2) : ℝ) : ℂ) +
        ((ε * (u ^ 2 + γ ^ 2 - v ^ 2 - ε ^ 2) : ℝ) : ℂ) * Complex.I) /
          ((2 * γ * (v ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hrhs, div_eq_div_iff hden_c (Complex.ofReal_ne_zero.mpr hden_r)]
  push_cast
  apply Complex.ext <;> simp [sq] <;> ring

/-- Convergence $\tilde{x}(u, -v - i\varepsilon) \to -x_\gamma(u, v)$ as $\varepsilon \to 0^+$
whenever $\gamma \ne 0$ and $v \ne 0$. -/
theorem cartanVarComplex_neg_sub_I_tendsto {γ u v : ℝ} (hγ : γ ≠ 0) (hv : v ≠ 0) :
    Filter.Tendsto
      (fun ε : ℝ ↦ cartanVarComplex γ (u : ℂ) ((-v : ℂ) - (ε : ℂ) * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(cartanVar γ u v : ℂ))) := by
  have hcont : ContinuousAt
      (fun ε : ℝ ↦ cartanVarComplex γ (u : ℂ) ((-v : ℂ) - (ε : ℂ) * Complex.I)) 0 := by
    have hden : 2 * (γ : ℂ) * ((-v : ℂ) - ((0 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      simp only [Complex.ofReal_zero, zero_mul, sub_zero, ne_eq, mul_eq_zero,
        OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero, neg_eq_zero, false_or]
      exact not_or.mpr ⟨hγ, hv⟩
    rw [show (fun ε : ℝ ↦ cartanVarComplex γ (u : ℂ) ((-v : ℂ) - (ε : ℂ) * Complex.I)) =
        fun ε : ℝ ↦
          ((u : ℂ) ^ 2 + ((-v : ℂ) - (ε : ℂ) * Complex.I) ^ 2 + (γ : ℂ) ^ 2) /
            (2 * (γ : ℂ) * ((-v : ℂ) - (ε : ℂ) * Complex.I)) from
      funext fun ε ↦ cartanVarComplex_def γ (u : ℂ) _]
    fun_prop (disch := exact hden)
  have hval : cartanVarComplex γ (u : ℂ) ((-v : ℂ) - ((0 : ℝ) : ℂ) * Complex.I) =
      -(cartanVar γ u v : ℂ) := by
    rw [cartanVarComplex_neg_sub_I_eq hγ (Or.inl hv), cartanVar_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_mul,
      zero_div, Complex.ofReal_zero]
    push_cast
    have h2 : 2 * γ * v ^ 2 ≠ 0 := by positivity
    field_simp [hγ, hv, h2]
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rwa [hval] at ht

/-- On the regime $v^2 < u^2 + \gamma^2$ ($\gamma > 0$),
$\mathrm{Im}\,\tilde{x}(u, -v - i\varepsilon) > 0$ for all sufficiently small $\varepsilon > 0$. -/
theorem cartanVarComplex_neg_sub_I_im_pos {γ u v : ℝ} (hγ : 0 < γ) (hreg : v ^ 2 < u ^ 2 + γ ^ 2) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < (cartanVarComplex γ (u : ℂ) ((-v : ℂ) - (ε : ℂ) * Complex.I)).im := by
  have hsqrt : 0 < Real.sqrt (u ^ 2 + γ ^ 2 - v ^ 2) := Real.sqrt_pos.mpr (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hsqrt] with ε ⟨hε0, hε1⟩
  rw [cartanVarComplex_neg_sub_I_eq hγ.ne' (Or.inr hε0.ne')]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add]
  have hsq : ε ^ 2 < u ^ 2 + γ ^ 2 - v ^ 2 := by
    calc ε ^ 2 < Real.sqrt (u ^ 2 + γ ^ 2 - v ^ 2) ^ 2 := by nlinarith
      _ = u ^ 2 + γ ^ 2 - v ^ 2 := Real.sq_sqrt (by linarith)
  have hnum : 0 < ε * (u ^ 2 + γ ^ 2 - v ^ 2 - ε ^ 2) := mul_pos hε0 (by linarith)
  have hden : 0 < 2 * γ * (v ^ 2 + ε ^ 2) := by positivity
  exact div_pos hnum hden

/-- Joint non-vacuity witness for `cartanVarComplex_neg_sub_I_im_pos` and
`cartanVarComplex_neg_sub_I_tendsto` at $(\gamma, u, v) = (1, 1, 1)$, where $x_\gamma = 3/2 > 1$
and $\mathrm{Im}\,\tilde{x}(1, -1 - i\varepsilon) > 0$ for all $0 < \varepsilon < 1$. -/
theorem cartanVarComplex_neg_sub_I_im_pos_witness :
    let γ : ℝ := 1
    let u : ℝ := 1
    let v : ℝ := 1
    1 < cartanVar γ u v ∧
      cartanVar γ u v = 3 / 2 ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        0 < (cartanVarComplex γ (u : ℂ) ((-v : ℂ) - (ε : ℂ) * Complex.I)).im) ∧
      Filter.Tendsto
        (fun ε : ℝ ↦ cartanVarComplex γ (u : ℂ) ((-v : ℂ) - (ε : ℂ) * Complex.I))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(3 / 2 : ℂ))) := by
  dsimp only
  have hx : cartanVar 1 1 1 = 3 / 2 := by rw [cartanVar_def]; norm_num
  refine ⟨by rw [hx]; norm_num, hx, fun ε hε0 hε1 ↦ ?_, ?_⟩
  · rw [cartanVarComplex_neg_sub_I_eq one_ne_zero (Or.inr hε0.ne')]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add]
    have hnum : 0 < ε * ((1 : ℝ) ^ 2 + 1 ^ 2 - 1 ^ 2 - ε ^ 2) := by nlinarith
    exact div_pos hnum (by positivity)
  · have ht := cartanVarComplex_neg_sub_I_tendsto (γ := 1) (u := 1) (v := 1)
      one_ne_zero one_ne_zero
    rw [hx] at ht
    simpa using ht

/-- Counterexample for Remark 2 (`K-eigenvalues.tex`, Section 2.2, line 378):
replacing $q \to -v - i\varepsilon$ ($\varepsilon > 0$) does NOT unconditionally give
$\mathrm{Im}\,\tilde{x} > 0$. Whenever $u^2 + \gamma^2 \le v^2$ (with $\gamma > 0$),
$\mathrm{Im}\,\tilde{x}(u, -v - i\varepsilon) < 0$ for every $\varepsilon > 0$. In particular, at
$(\gamma, u, v) = (1, 0, 2)$ (where $x_\gamma = 5/4 > 1$), both $\mathrm{Im}\,\tilde{x} < 0$
and $\mathrm{Im}(\tilde{x}/(\tilde{x} + 2)) < 0$ for every $\varepsilon > 0$, opposite to
$\mathrm{Im}((-5/4 + i\varepsilon)/(-5/4 + i\varepsilon + 2)) > 0$. -/
theorem erratum_remark2_cartanVarComplex_im_neg :
    (∀ {γ u v ε : ℝ}, 0 < γ → u ^ 2 + γ ^ 2 ≤ v ^ 2 → 0 < ε →
      (cartanVarComplex γ (u : ℂ) ((-v : ℂ) - (ε : ℂ) * Complex.I)).im < 0) ∧
    (1 < cartanVar 1 0 2 ∧
      cartanVar 1 0 2 = 5 / 4 ∧
      ∀ ε : ℝ, 0 < ε →
        let w := cartanVarComplex 1 (0 : ℂ) ((-2 : ℂ) - (ε : ℂ) * Complex.I)
        w.im < 0 ∧
        (w / (w + 2)).im < 0 ∧
        0 < (((-(5 / 4 : ℝ) : ℂ) + (ε : ℂ) * Complex.I) /
          ((-(5 / 4 : ℝ) : ℂ) + (ε : ℂ) * Complex.I + 2)).im) := by
  have hgen : ∀ {γ u v ε : ℝ}, 0 < γ → u ^ 2 + γ ^ 2 ≤ v ^ 2 → 0 < ε →
      (cartanVarComplex γ (u : ℂ) ((-v : ℂ) - (ε : ℂ) * Complex.I)).im < 0 := by
    intro γ u v ε hγ hle hε
    rw [cartanVarComplex_neg_sub_I_eq hγ.ne' (Or.inr hε.ne')]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add]
    have hnum : ε * (u ^ 2 + γ ^ 2 - v ^ 2 - ε ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hε (by nlinarith [sq_pos_of_pos hε])
    have hden : 0 < 2 * γ * (v ^ 2 + ε ^ 2) := by positivity
    exact div_neg_of_neg_of_pos hnum hden
  have hx : cartanVar 1 0 2 = 5 / 4 := by rw [cartanVar_def]; norm_num
  refine ⟨hgen, by rw [hx]; norm_num, hx, fun ε hε ↦ ?_⟩
  dsimp only
  have hw_im : (cartanVarComplex 1 (0 : ℂ) ((-2 : ℂ) - (ε : ℂ) * Complex.I)).im < 0 :=
    hgen zero_lt_one (by norm_num) hε
  have hquot_im : ∀ {z : ℂ}, z.im ≠ 0 → (z / (z + 2)).im =
      2 * z.im / ((z.re + 2) ^ 2 + z.im ^ 2) := by
    intro z hzim
    have hz2 : z + 2 ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.im_ofNat, add_zero, Complex.zero_im] at him
      exact hzim him
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re]
    have hns : Complex.normSq (z + 2) = (z.re + 2) ^ 2 + z.im ^ 2 := by
      rw [Complex.normSq_apply]; simp; ring
    have hre : (z + 2).re = z.re + 2 := by simp
    have him : (z + 2).im = z.im := by simp
    rw [hns, hre, him]
    field_simp
    ring
  have hw_quot_im :
      (cartanVarComplex 1 (0 : ℂ) ((-2 : ℂ) - (ε : ℂ) * Complex.I) /
        (cartanVarComplex 1 (0 : ℂ) ((-2 : ℂ) - (ε : ℂ) * Complex.I) + 2)).im < 0 := by
    rw [hquot_im hw_im.ne]
    exact div_neg_of_neg_of_pos (by linarith)
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hw_im.ne))
  have hz_im : ((-(5 / 4 : ℝ) : ℂ) + (ε : ℂ) * Complex.I).im = ε := by simp
  have hz_quot_im :
      0 < (((-(5 / 4 : ℝ) : ℂ) + (ε : ℂ) * Complex.I) /
        ((-(5 / 4 : ℝ) : ℂ) + (ε : ℂ) * Complex.I + 2)).im := by
    rw [hquot_im (by rw [hz_im]; exact hε.ne'), hz_im]
    exact div_pos (by linarith) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
  exact ⟨hw_im, hw_quot_im, hz_quot_im⟩

/-! ### 2. Finite-`η` Derivative Identity and Distributional Cut Limit (`lines 380–385`) -/

private lemma im_iteratedDeriv {n : ℕ} {g : ℝ → ℂ} (hg : ContDiff ℝ (n : WithTop ℕ∞) g)
    (x : ℝ) :
    iteratedDeriv n (fun t ↦ (g t).im) x = (iteratedDeriv n g x).im := by
  induction n generalizing g x with
  | zero => simp
  | succ n ih =>
    have hg1 : ContDiff ℝ (1 : WithTop ℕ∞) g :=
      hg.of_le (WithTop.coe_le_coe.mpr ((Nat.cast_le (α := ℕ∞)).mpr (by omega)))
    have hg_cd : ContDiff ℝ (n : WithTop ℕ∞) (deriv g) := by
      have hsucc := ((contDiff_succ_iff_deriv (n := (n : ℕ∞))).mp hg).2.2
      exact hsucc
    have hdiff : ∀ t : ℝ, HasDerivAt (fun s ↦ (g s).im) ((deriv g t).im) t := fun t ↦
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
        ((hg1.differentiable one_ne_zero t).hasDerivAt)
    have hderiv_eq : (deriv fun s : ℝ ↦ (g s).im) = fun t ↦ (deriv g t).im :=
      funext fun t ↦ (hdiff t).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv_eq]
    exact ih hg_cd x

private lemma iteratedDeriv_ofReal {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n : WithTop ℕ∞) f)
    (t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ (f s : ℂ)) t = Complex.ofReal (iteratedDeriv n f t) := by
  induction n generalizing f t with
  | zero => simp
  | succ n ih =>
    have hf1 : ContDiff ℝ (1 : WithTop ℕ∞) f :=
      hf.of_le (WithTop.coe_le_coe.mpr ((Nat.cast_le (α := ℕ∞)).mpr (by omega)))
    have hf_cd : ContDiff ℝ (n : WithTop ℕ∞) (deriv f) :=
      ((contDiff_succ_iff_deriv (n := (n : ℕ∞))).mp hf).2.2
    have hderiv_eq : (deriv fun s : ℝ ↦ (f s : ℂ)) = fun s ↦ Complex.ofReal (deriv f s) :=
      funext fun s ↦ ((hf1.differentiable one_ne_zero s).hasDerivAt.ofReal_comp).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv_eq]
    exact ih hf_cd t

private lemma iteratedDeriv_sub_inv_complex (z : ℂ) :
    ∀ (n : ℕ) {t : ℝ}, (t : ℂ) - z ≠ 0 →
      iteratedDeriv n (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) t =
        (-1 : ℂ) ^ n * (Nat.factorial n : ℂ) * ((t : ℂ) - z)⁻¹ ^ (n + 1)
  | 0, t, _ => by simp
  | n + 1, t, ht => by
    have hopen : IsOpen {s : ℝ | (s : ℂ) - z ≠ 0} :=
      isOpen_ne.preimage (Complex.continuous_ofReal.sub continuous_const)
    have hev : iteratedDeriv n (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) =ᶠ[nhds t]
        fun s : ℝ ↦ (-1 : ℂ) ^ n * (Nat.factorial n : ℂ) * ((s : ℂ) - z)⁻¹ ^ (n + 1) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact iteratedDeriv_sub_inv_complex z n hs
    have hd_sub : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - z) 1 t := by
      simpa using Complex.ofRealCLM.hasDerivAt.sub_const z
    have hd_inv : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) (-(((t : ℂ) - z)⁻¹ ^ 2)) t := by
      convert hd_sub.inv ht using 1
      rw [neg_div, one_div, inv_pow]
    have hd_pow : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹ ^ (n + 1))
        ((↑(n + 1) : ℂ) * ((t : ℂ) - z)⁻¹ ^ n * (-(((t : ℂ) - z)⁻¹ ^ 2))) t := by
      simpa only [Function.comp_def, Nat.add_one_sub_one] using
        (hasDerivAt_pow (n + 1) ((t : ℂ) - z)⁻¹).comp t hd_inv
    rw [iteratedDeriv_succ, hev.deriv_eq, (hd_pow.const_mul _).deriv, Nat.factorial_succ,
      Nat.cast_mul, pow_succ (-1 : ℂ), show n + 1 + 1 = n + 2 by omega, pow_add]
    ring

private lemma iteratedDeriv_const_sub_inv_complex (z : ℂ) :
    ∀ (n : ℕ) {t : ℝ}, z - (t : ℂ) ≠ 0 →
      iteratedDeriv n (fun s : ℝ ↦ (z - (s : ℂ))⁻¹) t =
        (Nat.factorial n : ℂ) * (z - (t : ℂ))⁻¹ ^ (n + 1)
  | 0, t, _ => by simp
  | n + 1, t, ht => by
    have hopen : IsOpen {s : ℝ | z - (s : ℂ) ≠ 0} :=
      isOpen_ne.preimage (continuous_const.sub Complex.continuous_ofReal)
    have hev : iteratedDeriv n (fun s : ℝ ↦ (z - (s : ℂ))⁻¹) =ᶠ[nhds t]
        fun s : ℝ ↦ (Nat.factorial n : ℂ) * (z - (s : ℂ))⁻¹ ^ (n + 1) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact iteratedDeriv_const_sub_inv_complex z n hs
    have hd_sub : HasDerivAt (fun s : ℝ ↦ z - (s : ℂ)) (-1) t := by
      convert (hasDerivAt_const t z).sub Complex.ofRealCLM.hasDerivAt using 1
      · ext s; simp
      · simp
    have hd_inv : HasDerivAt (fun s : ℝ ↦ (z - (s : ℂ))⁻¹) ((z - (t : ℂ))⁻¹ ^ 2) t := by
      convert hd_sub.inv ht using 1
      rw [neg_neg, one_div, inv_pow]
    have hd_pow : HasDerivAt (fun s : ℝ ↦ (z - (s : ℂ))⁻¹ ^ (n + 1))
        ((↑(n + 1) : ℂ) * (z - (t : ℂ))⁻¹ ^ n * ((z - (t : ℂ))⁻¹ ^ 2)) t := by
      simpa only [Function.comp_def, Nat.add_one_sub_one] using
        (hasDerivAt_pow (n + 1) (z - (t : ℂ))⁻¹).comp t hd_inv
    rw [iteratedDeriv_succ, hev.deriv_eq, (hd_pow.const_mul _).deriv, Nat.factorial_succ,
      Nat.cast_mul, show n + 1 + 1 = n + 2 by omega, pow_add]
    ring

/-- Finite-$\eta$ derivative identity in Remark 2 (`K-eigenvalues.tex`, line 380): for $M \ge 1$
and $\eta \ne 0$,
$(x - \lambda)^M \frac{(-1)^{M-1}}{(M-1)!} \frac{\partial^{M-1}}{\partial x^{M-1}}
\mathrm{Im}\frac{1}{x - \lambda_1 - i\eta}
= (x - \lambda)^M \mathrm{Im}\frac{1}{(x - \lambda_1 - i\eta)^M}$. -/
theorem remark2_kernel_finite_eta_deriv {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη : η ≠ 0)
    (x lam lam1 : ℝ) :
    (x - lam) ^ M * ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)) *
        iteratedDeriv (M - 1)
          (fun t : ℝ ↦ (1 / ((t : ℂ) - (lam1 : ℂ) - (η : ℂ) * Complex.I)).im) x =
      (x - lam) ^ M * (1 / ((x : ℂ) - (lam1 : ℂ) - (η : ℂ) * Complex.I) ^ M).im := by
  let z : ℂ := (lam1 : ℂ) + (η : ℂ) * Complex.I
  have hne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [z, Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add,
      zero_sub, Complex.zero_im, neg_eq_zero] at him
    exact hη him
  have hg_cd : ContDiff ℝ ⊤ (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) := by
    refine ContDiff.inv ?_ hne
    exact Complex.ofRealCLM.contDiff.sub contDiff_const
  have hfn1 : (fun t : ℝ ↦ (1 / ((t : ℂ) - (lam1 : ℂ) - (η : ℂ) * Complex.I)).im) =
      fun t : ℝ ↦ (((t : ℂ) - z)⁻¹).im := by
    ext t; simp only [z, one_div]; ring_nf
  rw [hfn1, im_iteratedDeriv (hg_cd.of_le le_top) x,
    iteratedDeriv_sub_inv_complex z (M - 1) (hne x)]
  have hm1_ne : (Nat.factorial (M - 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h1 : ((((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ) : ℝ)) : ℂ) *
      ((-1 : ℂ) ^ (M - 1) * (Nat.factorial (M - 1) : ℂ) * ((x : ℂ) - z)⁻¹ ^ (M - 1 + 1)) =
      ((x : ℂ) - z)⁻¹ ^ M := by
    rw [Nat.sub_add_cancel hM]
    push_cast
    have hsq : ((-1 : ℂ) ^ (M - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp [hm1_ne]
    rw [hsq, one_mul]
  have him_eq : ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)) *
      ((-1 : ℂ) ^ (M - 1) * (Nat.factorial (M - 1) : ℂ) * ((x : ℂ) - z)⁻¹ ^ (M - 1 + 1)).im =
      (1 / ((x : ℂ) - (lam1 : ℂ) - (η : ℂ) * Complex.I) ^ M).im := by
    have hre : ((((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ) : ℝ)) : ℂ) *
        ((-1 : ℂ) ^ (M - 1) * (Nat.factorial (M - 1) : ℂ) * ((x : ℂ) - z)⁻¹ ^ (M - 1 + 1)) =
        (((x : ℂ) - z)⁻¹ ^ M) := h1
    have him := congrArg Complex.im hre
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
    rw [him]
    congr 1
    simp only [z, one_div, inv_pow]; ring_nf
  rw [mul_assoc, him_eq]

private lemma tsupport_iteratedDeriv_subset_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} : ∀ k : ℕ, tsupport (iteratedDeriv k f) ⊆ tsupport f
  | 0 => by simp
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans (tsupport_iteratedDeriv_subset_self k)

private lemma hasCompactSupport_iteratedDeriv_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact
    (subset_tsupport (iteratedDeriv k f) |>.trans (tsupport_iteratedDeriv_subset_self k))

private lemma contDiff_iteratedDeriv_real {n k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : ContDiff ℝ ((n + k : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (n : WithTop ℕ∞) (iteratedDeriv k f) := by
  induction k generalizing n with
  | zero => simpa using hf
  | succ k ih =>
    have h1 : ContDiff ℝ ((n + 1 + k : ℕ) : WithTop ℕ∞) f := by
      have : n + 1 + k = n + (k + 1) := by omega
      rwa [this]
    have h2 := ((contDiff_succ_iff_deriv (n := (n : ℕ∞))).mp (ih h1)).2.2
    simpa [iteratedDeriv_succ] using h2

private lemma integral_mul_iteratedDeriv_compactSupport (n : ℕ) {ψ g : ℝ → ℂ}
    (hψ_cd : ContDiff ℝ (n : WithTop ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ)
    (hg_cd : ContDiff ℝ ⊤ g) :
    (∫ t : ℝ, ψ t * iteratedDeriv n g t) =
      (-1 : ℂ) ^ n * ∫ t : ℝ, iteratedDeriv n ψ t * g t := by
  induction n generalizing ψ with
  | zero => simp
  | succ n ih =>
    obtain ⟨R, hR⟩ := hψ_supp.isCompact.isBounded.subset_closedBall 0
    let B : ℝ := max R 0 + 1
    have hB_pos : 0 < B := by positivity
    have hR_lt : R < B := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
    have hψ_not : ∀ {t : ℝ}, t ∉ Set.Ioo (-B) B → t ∉ tsupport ψ := fun ht hmem ↦ by
      have hd := Metric.mem_closedBall.mp (hR hmem)
      rw [Real.dist_eq, sub_zero, abs_le] at hd
      exact ht ⟨by linarith, by linarith⟩
    have hψ_van : ∀ t ∉ Set.Ioo (-B) B, ψ t = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport (hψ_not ht)
    have hdψ_van : ∀ t ∉ Set.Ioo (-B) B, deriv ψ t = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hψ_not ht (tsupport_deriv_subset hmem)
    have hψ1 : ContDiff ℝ (1 : WithTop ℕ∞) ψ :=
      hψ_cd.of_le (WithTop.coe_le_coe.mpr ((Nat.cast_le (α := ℕ∞)).mpr (by omega)))
    have hdn_g : ContDiff ℝ (1 : WithTop ℕ∞) (iteratedDeriv n g) := by
      have hcd : ContDiff ℝ ((1 + n : ℕ) : WithTop ℕ∞) g := hg_cd.of_le le_top
      exact contDiff_iteratedDeriv_real hcd
    have hdn1_g : Continuous (deriv (iteratedDeriv n g)) :=
      hdn_g.continuous_deriv (by norm_num)
    have h1 : (∫ t : ℝ, ψ t * iteratedDeriv (n + 1) g t) =
        ∫ t in (-B)..B, ψ t * deriv (iteratedDeriv n g) t := by
      simp_rw [iteratedDeriv_succ]
      rw [intervalIntegral.integral_of_le (by linarith)]
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      have ht0 : t ∉ Set.Ioo (-B) B := fun h ↦ ht ⟨h.1, h.2.le⟩
      simp [hψ_van t ht0]
    have h2 : (∫ t : ℝ, deriv ψ t * iteratedDeriv n g t) =
        ∫ t in (-B)..B, deriv ψ t * iteratedDeriv n g t := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
      have ht0 : t ∉ Set.Ioo (-B) B := fun h ↦ ht ⟨h.1, h.2.le⟩
      simp [hdψ_van t ht0]
    have hibp : (∫ t in (-B)..B, ψ t * deriv (iteratedDeriv n g) t) =
        -∫ t in (-B)..B, deriv ψ t * iteratedDeriv n g t := by
      have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun t _ ↦ (hψ1.differentiable one_ne_zero t).hasDerivAt)
        (fun t _ ↦ (hdn_g.differentiable one_ne_zero t).hasDerivAt)
        (hψ1.continuous_deriv (by norm_num) |>.intervalIntegrable (-B) B)
        (hdn1_g.intervalIntegrable (-B) B)
      rw [hψ_van B (by simp), hψ_van (-B) (by simp), zero_mul, zero_mul, sub_self, zero_sub]
        at hp
      exact hp
    have hdψ_cd : ContDiff ℝ (n : WithTop ℕ∞) (deriv ψ) := by
      have hs := ((contDiff_succ_iff_deriv (n := (n : ℕ∞))).mp hψ_cd).2.2
      exact hs
    have hIH := ih hdψ_cd hψ_supp.deriv
    rw [h1, hibp, ← h2, hIH]
    have h_it : iteratedDeriv n (deriv ψ) = iteratedDeriv (n + 1) ψ := by
      ext x; rw [iteratedDeriv_succ']
    rw [h_it, pow_succ]
    ring

private lemma tendsto_poisson_kernel_real {v₀ : ℝ} {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) :
    Filter.Tendsto
      (fun η : ℝ ↦ ∫ x : ℝ, (η / ((x - v₀) ^ 2 + η ^ 2)) * g x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.pi * g v₀)) := by
  obtain ⟨C, hC⟩ := hg_cont.bounded_above_of_compact_support hg_supp
  have hscale : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∫ x : ℝ, (η / ((x - v₀) ^ 2 + η ^ 2)) * g x) =
        ∫ y : ℝ, (1 + y ^ 2)⁻¹ * g (v₀ + η * y) := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hshift : (∫ x : ℝ, (η / ((x - v₀) ^ 2 + η ^ 2)) * g x) =
        ∫ x : ℝ, (η / (x ^ 2 + η ^ 2)) * g (v₀ + x) := by
      rw [← MeasureTheory.integral_add_left_eq_self _ v₀]
      refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [add_sub_cancel_left]
    rw [hshift]
    have heq := MeasureTheory.Measure.integral_comp_mul_left
      (fun x : ℝ ↦ (η / (x ^ 2 + η ^ 2)) * g (v₀ + x)) η
    rw [abs_of_pos (inv_pos.mpr hη), smul_eq_mul] at heq
    have heq2 := congrArg (fun r : ℝ ↦ η * r) heq
    rw [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul, ← MeasureTheory.integral_const_mul] at heq2
    rw [← heq2]
    refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    field_simp [hη.ne']
    ring
  rw [Filter.tendsto_congr' hscale]
  have hlim : Filter.Tendsto
      (fun η : ℝ ↦ ∫ y : ℝ, (1 + y ^ 2)⁻¹ * g (v₀ + η * y))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ y : ℝ, (1 + y ^ 2)⁻¹ * g v₀)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ (1 + y ^ 2)⁻¹ * C) ?_ ?_ ?_ ?_
    · filter_upwards with η
      exact (by fun_prop (disch := intro _; positivity) : Continuous fun y : ℝ ↦
        (1 + y ^ 2)⁻¹ * g (v₀ + η * y)).aestronglyMeasurable
    · filter_upwards with η
      refine .of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
    · exact integrable_inv_one_add_sq.mul_const C
    · refine .of_forall fun y ↦ ?_
      have ht := (by fun_prop : ContinuousAt
        (fun η : ℝ ↦ (1 + y ^ 2)⁻¹ * g (v₀ + η * y)) 0).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa only [zero_mul, add_zero] using ht
  have heval : (∫ y : ℝ, (1 + y ^ 2)⁻¹ * g v₀) = Real.pi * g v₀ := by
    rw [MeasureTheory.integral_mul_const, integral_univ_inv_one_add_sq]
  rwa [heval] at hlim

private lemma tendsto_pow_eta_div_sub_zero {j : ℕ} (hj : 1 ≤ j) (c sgn : ℝ)
    (hsgn : sgn = -1 ∨ sgn = 1) {ψ : ℝ → ℂ} (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) :
    Filter.Tendsto
      (fun η : ℝ ↦ ∫ t : ℝ,
        ((-(η : ℂ) * Complex.I) ^ j / ((t : ℂ) - ((c : ℂ) + (sgn * η : ℝ) * Complex.I))) * ψ t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have hlim : Filter.Tendsto
      (fun η : ℝ ↦ ∫ t : ℝ,
        ((-(η : ℂ) * Complex.I) ^ j / ((t : ℂ) - ((c : ℂ) + (sgn * η : ℝ) * Complex.I))) * ψ t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ _t : ℝ, (0 : ℂ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ ‖ψ t‖) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      have hden : ∀ t : ℝ, (t : ℂ) - ((c : ℂ) + (sgn * η : ℝ) * Complex.I) ≠ 0 := fun t h0 ↦ by
        have him := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add,
          zero_sub, Complex.zero_im, neg_eq_zero] at him
        rcases hsgn with rfl | rfl <;> linarith
      exact (by fun_prop (disch := exact hden) : Continuous fun t : ℝ ↦
        ((-(η : ℂ) * Complex.I) ^ j /
          ((t : ℂ) - ((c : ℂ) + (sgn * η : ℝ) * Complex.I))) * ψ t).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with η ⟨hη0, hη1⟩
      refine .of_forall fun t ↦ ?_
      have hnorm_num : ‖(-(η : ℂ) * Complex.I) ^ j‖ = η ^ j := by
        rw [norm_pow, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg hη0.le]
      have hnorm_den : η ≤ ‖(t : ℂ) - ((c : ℂ) + (sgn * η : ℝ) * Complex.I)‖ := by
        have him : |((t : ℂ) - ((c : ℂ) + (sgn * η : ℝ) * Complex.I)).im| = η := by
          rcases hsgn with rfl | rfl <;> simp [abs_of_pos hη0]
        calc η = |((t : ℂ) - ((c : ℂ) + (sgn * η : ℝ) * Complex.I)).im| := him.symm
          _ ≤ ‖(t : ℂ) - ((c : ℂ) + (sgn * η : ℝ) * Complex.I)‖ :=
              Complex.abs_im_le_norm _
      have hdiv_le : ‖(-(η : ℂ) * Complex.I) ^ j /
          ((t : ℂ) - ((c : ℂ) + (sgn * η : ℝ) * Complex.I))‖ ≤ 1 := by
        rw [norm_div, hnorm_num]
        have hpow_le : η ^ j ≤ η := by
          have := pow_le_pow_of_le_one hη0.le hη1.le hj
          simpa using this
        have hden_pos : 0 < ‖(t : ℂ) - ((c : ℂ) + (sgn * η : ℝ) * Complex.I)‖ :=
          lt_of_lt_of_le hη0 hnorm_den
        rw [div_le_one hden_pos]
        exact hpow_le.trans hnorm_den
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hdiv_le
    · exact hψ_cont.norm.integrable_of_hasCompactSupport (hψ_supp.comp_left norm_zero)
    · have hae : ∀ᵐ t : ℝ, t ≠ c := by
        rw [MeasureTheory.ae_iff]
        have hs : {t : ℝ | ¬t ≠ c} = ({c} : Set ℝ) := by ext t; simp
        rw [hs, MeasureTheory.measure_singleton]
      refine hae.mono fun t (ht : t ≠ c) ↦ ?_
      have hden0 : (t : ℂ) - ((c : ℂ) + ((sgn * (0 : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero, Complex.sub_re,
          Complex.ofReal_re, Complex.zero_re] at hre
        exact ht (sub_eq_zero.mp hre)
      have hct : ContinuousAt (fun η : ℝ ↦
          ((-(η : ℂ) * Complex.I) ^ j /
            ((t : ℂ) - ((c : ℂ) + (sgn * η : ℝ) * Complex.I))) * ψ t) 0 := by
        fun_prop (disch := exact hden0)
      have h0 : ((-(0 : ℂ) * Complex.I) ^ j /
          ((t : ℂ) - ((c : ℂ) + ((sgn * (0 : ℝ) : ℝ) : ℂ) * Complex.I))) * ψ t = 0 := by
        have hj0 : j ≠ 0 := by omega
        simp [hj0]
      have hlim_t := hct.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa only [Complex.ofReal_zero, h0] using hlim_t
  simpa only [MeasureTheory.integral_zero] using hlim

/-- Distributional cut-jump limit in $x$ for Remark 2 (`K-eigenvalues.tex`, lines 380–385):
for $M \ge 1$, $\lambda, \lambda_1 \in \mathbb{R}$, and $\varphi \in C_c^{M-1}(\mathbb{R})$,
$\lim_{\eta \to 0^+} \int_{\mathbb{R}}
\mathrm{Im}\left(\frac{-x + i\eta + \lambda}{-x + i\eta + \lambda_1}\right)^M \varphi(x)\,dx
= \frac{\pi}{(M-1)!}\,\partial_x^{M-1}\bigl[(x - \lambda)^M \varphi(x)\bigr]\big|_{x = \lambda_1}$.
-/
theorem tendsto_im_remark2_kernel_x {M : ℕ} (hM : 1 ≤ M) (lam lam1 : ℝ) {φ : ℝ → ℝ}
    (hφ_cd : ContDiff ℝ ((M - 1 : ℕ) : WithTop ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    Filter.Tendsto
      (fun η : ℝ ↦ ∫ x : ℝ,
        (((-(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ)) /
          (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ))) ^ M).im * φ x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Real.pi / (Nat.factorial (M - 1) : ℝ)) *
        iteratedDeriv (M - 1) (fun t : ℝ ↦ (t - lam) ^ M * φ t) lam1)) := by
  let ψC : ℕ → ℝ → ℂ := fun j x ↦
    ((Nat.choose M j : ℝ) : ℂ) * (((x - lam : ℝ) ^ (M - j) * φ x : ℝ) : ℂ)
  have hψC_cd : ∀ j : ℕ, ContDiff ℝ ((M - 1 : ℕ) : WithTop ℕ∞) (ψC j) := fun j ↦ by
    dsimp [ψC]
    have hpow : ContDiff ℝ ((M - 1 : ℕ) : WithTop ℕ∞) (fun x : ℝ ↦ (x - lam) ^ (M - j)) := by
      fun_prop
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hpow.mul hφ_cd))
  have hψC_supp : ∀ j : ℕ, HasCompactSupport (ψC j) := fun j ↦
    (HasCompactSupport.comp_left (hφ_supp.mul_left) Complex.ofReal_zero).mul_left
  let g_main : ℝ → ℝ := fun x ↦
    iteratedDeriv (M - 1) (fun t : ℝ ↦ (t - lam) ^ M * φ t) x
  have hg_main_cont : Continuous g_main := by
    have hcd : ContDiff ℝ ((0 + (M - 1) : ℕ) : WithTop ℕ∞) (fun t : ℝ ↦ (t - lam) ^ M * φ t) := by
      rw [zero_add]
      exact ((by fun_prop : ContDiff ℝ ((M - 1 : ℕ) : WithTop ℕ∞)
        (fun t : ℝ ↦ (t - lam) ^ M)).mul hφ_cd)
    exact (contDiff_iteratedDeriv_real hcd).continuous
  have hg_main_supp : HasCompactSupport g_main :=
    hasCompactSupport_iteratedDeriv_self hφ_supp.mul_left (M - 1)
  have hψ0_deriv : iteratedDeriv (M - 1) (ψC 0) = fun t : ℝ ↦ (g_main t : ℂ) := by
    have h0 : ψC 0 = fun t : ℝ ↦ (((t - lam : ℝ) ^ M * φ t : ℝ) : ℂ) := by
      ext t; dsimp [ψC]; simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [h0]
    ext t
    have hcd : ContDiff ℝ ((M - 1 : ℕ) : WithTop ℕ∞) (fun s : ℝ ↦ (s - lam) ^ M * φ s) :=
      (by fun_prop : ContDiff ℝ ((M - 1 : ℕ) : WithTop ℕ∞)
        (fun s : ℝ ↦ (s - lam) ^ M)).mul hφ_cd
    exact iteratedDeriv_ofReal hcd t
  have hrew : ∀ᶠ η : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      (∫ x : ℝ,
        (((-(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ)) /
          (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ))) ^ M).im * φ x) =
      (1 / (Nat.factorial (M - 1) : ℝ)) *
          (∫ x : ℝ, (η / ((x - lam1) ^ 2 + η ^ 2)) * g_main x) +
        ∑ j ∈ Finset.Icc 1 M,
          ((1 / (Nat.factorial (M - 1) : ℂ)) *
            ∫ x : ℝ,
              ((-(η : ℂ) * Complex.I) ^ j /
                ((x : ℂ) - ((lam1 : ℂ) + (1 * η : ℝ) * Complex.I))) *
                iteratedDeriv (M - 1) (ψC j) x).im := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    let z : ℂ := (lam1 : ℂ) + (1 * η : ℝ) * Complex.I
    have hne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [z, one_mul, Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add,
        zero_sub, Complex.zero_im, neg_eq_zero] at him
      exact hη.ne' him
    have hg_cd : ContDiff ℝ ⊤ (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) :=
      ContDiff.inv (Complex.ofRealCLM.contDiff.sub contDiff_const) hne
    have hdg_cont : Continuous (iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹)) :=
      (contDiff_iteratedDeriv_real (n := 0) (k := M - 1) (hg_cd.of_le le_top)).continuous
    have hm1_ne : (Nat.factorial (M - 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsplit_fun :
        (fun x : ℝ ↦
          (((-(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ)) /
            (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ))) ^ M).im * φ x) =
        fun x : ℝ ↦
          (ψC 0 x * (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
            iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)).im +
          ∑ j ∈ Finset.Icc 1 M,
            ((-(η : ℂ) * Complex.I) ^ j * ψC j x *
              (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
                iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)).im := by
      ext x
      have hpow_neg : ((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
          iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x =
          ((x : ℂ) - z)⁻¹ ^ M := by
        rw [iteratedDeriv_sub_inv_complex z (M - 1) (hne x), Nat.sub_add_cancel hM]
        have hsq : ((-1 : ℂ) ^ (M - 1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        field_simp [hm1_ne]
        rw [hsq, one_mul]
      have hbin : (((-(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ)) /
            (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ))) ^ M) * (φ x : ℂ) =
          ψC 0 x * ((x : ℂ) - z)⁻¹ ^ M +
            ∑ j ∈ Finset.Icc 1 M, (-(η : ℂ) * Complex.I) ^ j * ψC j x * ((x : ℂ) - z)⁻¹ ^ M := by
        have hratio : (-(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ)) /
            (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ)) =
            (((x - lam : ℝ) : ℂ) + (-(η : ℂ) * Complex.I)) * ((x : ℂ) - z)⁻¹ := by
          have hz' : (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ)) = -((x : ℂ) - z) := by
            dsimp [z]; push_cast; ring
          rw [hz', div_eq_mul_inv, inv_neg]
          push_cast; ring
        rw [hratio, add_comm (((x - lam : ℝ) : ℂ)), mul_pow, add_pow, Finset.sum_mul,
          Finset.sum_mul]
        have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp)]
        simp only [Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
        congr 1
        · dsimp [ψC]; simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
          push_cast; ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [ψC]; push_cast; ring
      have him := congrArg Complex.im hbin
      have hφ_im : (((-(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ)) /
            (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ))) ^ M * (φ x : ℂ)).im =
          (((-(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ)) /
            (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ))) ^ M).im * φ x := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      have him_sum :
          (∑ j ∈ Finset.Icc 1 M, (-(η : ℂ) * Complex.I) ^ j * ψC j x * ((x : ℂ) - z)⁻¹ ^ M).im =
          ∑ j ∈ Finset.Icc 1 M,
            ((-(η : ℂ) * Complex.I) ^ j * ψC j x * ((x : ℂ) - z)⁻¹ ^ M).im :=
        map_sum Complex.imCLM _ _
      rw [hφ_im, Complex.add_im, him_sum] at him
      simp_rw [hpow_neg]
      exact him
    have hint_j : ∀ j : ℕ, MeasureTheory.Integrable (fun x : ℝ ↦
        ((-(η : ℂ) * Complex.I) ^ j * ψC j x *
          (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
            iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)).im) := fun j ↦ by
      have hc : Continuous fun x : ℝ ↦
          ((-(η : ℂ) * Complex.I) ^ j * ψC j x *
            (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
              iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)).im := by
        have hc1 : Continuous (ψC j) := (hψC_cd j).continuous
        exact Complex.continuous_im.comp
          ((continuous_const.mul hc1).mul (continuous_const.mul hdg_cont))
      have hs : HasCompactSupport fun x : ℝ ↦
          ((-(η : ℂ) * Complex.I) ^ j * ψC j x *
            (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
              iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)).im :=
        ((hψC_supp j).mul_left.mul_right).comp_left Complex.zero_im
      exact hc.integrable_of_hasCompactSupport hs
    have hint_0 : MeasureTheory.Integrable (fun x : ℝ ↦
        (ψC 0 x * (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
          iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)).im) := by
      simpa only [pow_zero, one_mul] using hint_j 0
    have hibp_c : ∀ j : ℕ,
        (∫ x : ℝ, (ψC j x * (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
          iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x))) =
        (1 / (Nat.factorial (M - 1) : ℂ)) *
          ∫ x : ℝ, ((x : ℂ) - z)⁻¹ * iteratedDeriv (M - 1) (ψC j) x := fun j ↦ by
      have hpull : (fun x : ℝ ↦ ψC j x * (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
          iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)) =
          fun x : ℝ ↦ ((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
            (ψC j x * iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x) := by
        ext x; ring
      rw [hpull, MeasureTheory.integral_const_mul,
        integral_mul_iteratedDeriv_compactSupport (M - 1) (hψC_cd j) (hψC_supp j) hg_cd]
      have hsq : (-1 : ℂ) ^ (M - 1) * (-1 : ℂ) ^ (M - 1) = 1 := by
        rw [← mul_pow]; norm_num
      have h2 : ((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) * (-1 : ℂ) ^ (M - 1) =
          1 / (Nat.factorial (M - 1) : ℂ) := by
        calc ((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) * (-1 : ℂ) ^ (M - 1)
            = ((-1 : ℂ) ^ (M - 1) * (-1 : ℂ) ^ (M - 1)) / (Nat.factorial (M - 1) : ℂ) := by ring
          _ = 1 / (Nat.factorial (M - 1) : ℂ) := by rw [hsq]
      rw [← mul_assoc, h2]
      congr 1; refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ by ring)
    have him_int : ∀ {f : ℝ → ℂ}, MeasureTheory.Integrable f →
        (∫ x : ℝ, (f x).im) = (∫ x : ℝ, f x).im := fun {f} hf ↦ by
      change ∫ x : ℝ, Complex.imCLM (f x) = Complex.imCLM (∫ x : ℝ, f x)
      exact Complex.imCLM.integral_comp_comm hf
    have h0_cint : MeasureTheory.Integrable (fun x : ℝ ↦
        ψC 0 x * (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
          iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)) := by
      have hc : Continuous (fun x : ℝ ↦
          ψC 0 x * (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
            iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)) :=
        (hψC_cd 0).continuous.mul (continuous_const.mul hdg_cont)
      exact hc.integrable_of_hasCompactSupport ((hψC_supp 0).mul_right)
    have h0_eval : (∫ x : ℝ,
        (ψC 0 x * (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
          iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)).im) =
        (1 / (Nat.factorial (M - 1) : ℝ)) *
          (∫ x : ℝ, (η / ((x - lam1) ^ 2 + η ^ 2)) * g_main x) := by
      rw [him_int h0_cint, hibp_c 0, hψ0_deriv]
      have hfac : (1 / (Nat.factorial (M - 1) : ℂ)) =
          ((1 / (Nat.factorial (M - 1) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      have hm_int : MeasureTheory.Integrable (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹ * (g_main x : ℂ)) := by
        have hc : Continuous (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹ * (g_main x : ℂ)) :=
          (hg_cd.continuous).mul (Complex.continuous_ofReal.comp hg_main_cont)
        exact hc.integrable_of_hasCompactSupport
          ((HasCompactSupport.comp_left hg_main_supp Complex.ofReal_zero).mul_left)
      rw [hfac, ← MeasureTheory.integral_const_mul, ← him_int (hm_int.const_mul _)]
      conv_rhs => rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have him_inv : (((x : ℂ) - z)⁻¹).im = η / ((x - lam1) ^ 2 + η ^ 2) := by
        rw [Complex.inv_im]
        have hns : Complex.normSq ((x : ℂ) - z) = (x - lam1) ^ 2 + η ^ 2 := by
          rw [Complex.normSq_apply]; simp [z]; ring
        have himz : ((x : ℂ) - z).im = -η := by simp [z]
        rw [hns, himz]; ring
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
        add_zero, zero_add, him_inv]
    have hj_eval : ∀ j : ℕ,
        (∫ x : ℝ,
          ((-(η : ℂ) * Complex.I) ^ j * ψC j x *
            (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
              iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)).im) =
        ((1 / (Nat.factorial (M - 1) : ℂ)) *
          ∫ x : ℝ,
            ((-(η : ℂ) * Complex.I) ^ j /
              ((x : ℂ) - ((lam1 : ℂ) + (1 * η : ℝ) * Complex.I))) *
              iteratedDeriv (M - 1) (ψC j) x).im := fun j ↦ by
      have hj_cint : MeasureTheory.Integrable (fun x : ℝ ↦
          (-(η : ℂ) * Complex.I) ^ j * ψC j x *
            (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
              iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)) := by
        have hc : Continuous (fun x : ℝ ↦
            (-(η : ℂ) * Complex.I) ^ j * ψC j x *
              (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
                iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)) :=
          (continuous_const.mul (hψC_cd j).continuous).mul
            (continuous_const.mul hdg_cont)
        exact hc.integrable_of_hasCompactSupport ((hψC_supp j).mul_left.mul_right)
      rw [him_int hj_cint]
      congr 1
      have hpull : (fun x : ℝ ↦ (-(η : ℂ) * Complex.I) ^ j * ψC j x *
          (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
            iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)) =
          fun x : ℝ ↦ (-(η : ℂ) * Complex.I) ^ j * (ψC j x *
            (((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
              iteratedDeriv (M - 1) (fun s : ℝ ↦ ((s : ℂ) - z)⁻¹) x)) := by
        ext x; ring
      rw [hpull, MeasureTheory.integral_const_mul, hibp_c j, mul_left_comm,
        ← MeasureTheory.integral_const_mul]
      congr 1
      refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [z]
      rw [div_eq_mul_inv]; ring
    rw [hsplit_fun, MeasureTheory.integral_add hint_0 (MeasureTheory.integrable_finsetSum _
        (fun j _ ↦ hint_j j)),
      MeasureTheory.integral_finsetSum (Finset.Icc 1 M) (fun j _ ↦ hint_j j), h0_eval]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ hj_eval j
  rw [Filter.tendsto_congr' hrew]
  have hmain := (tendsto_poisson_kernel_real (v₀ := lam1) hg_main_cont hg_main_supp).const_mul
    (1 / (Nat.factorial (M - 1) : ℝ))
  have hmain_val : (1 / (Nat.factorial (M - 1) : ℝ)) * (Real.pi * g_main lam1) =
      (Real.pi / (Nat.factorial (M - 1) : ℝ)) *
        iteratedDeriv (M - 1) (fun t : ℝ ↦ (t - lam) ^ M * φ t) lam1 := by
    dsimp [g_main]; ring
  rw [hmain_val] at hmain
  have herr_sum : Filter.Tendsto (fun η : ℝ ↦ ∑ j ∈ Finset.Icc 1 M,
      ((1 / (Nat.factorial (M - 1) : ℂ)) *
        ∫ x : ℝ,
          ((-(η : ℂ) * Complex.I) ^ j /
            ((x : ℂ) - ((lam1 : ℂ) + (1 * η : ℝ) * Complex.I))) *
            iteratedDeriv (M - 1) (ψC j) x).im)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hz : (∑ _j ∈ Finset.Icc 1 M, (0 : ℝ)) = 0 := by simp
    conv_rhs => rw [← hz]
    refine tendsto_finsetSum (Finset.Icc 1 M) fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hcdj : Continuous (iteratedDeriv (M - 1) (ψC j)) := by
      have h0 : ContDiff ℝ ((0 + (M - 1) : ℕ) : WithTop ℕ∞) (ψC j) := by
        rw [zero_add]; exact hψC_cd j
      exact (contDiff_iteratedDeriv_real h0).continuous
    have hsj : HasCompactSupport (iteratedDeriv (M - 1) (ψC j)) :=
      hasCompactSupport_iteratedDeriv_self (hψC_supp j) (M - 1)
    have h0j := (tendsto_pow_eta_div_sub_zero hj1 lam1 1 (Or.inr rfl) hcdj hsj).const_mul
      (1 / (Nat.factorial (M - 1) : ℂ))
    rw [mul_zero] at h0j
    have him_j := Complex.continuous_im.continuousAt.tendsto.comp h0j
    rw [Complex.zero_im] at him_j
    exact him_j.congr fun _ ↦ rfl
  simpa only [add_zero] using hmain.add herr_sum

/-- Distributional cut-jump limit in $\lambda_1$ for Remark 2 (`K-eigenvalues.tex`, lines 380–385):
for $M \ge 1$, $x, \lambda \in \mathbb{R}$, and $\varphi \in C_c^{M-1}(\mathbb{R})$,
$\lim_{\eta \to 0^+} \int_{\mathbb{R}}
\mathrm{Im}\left(\frac{-x + i\eta + \lambda}{-x + i\eta + \lambda_1}\right)^M
\varphi(\lambda_1)\,d\lambda_1
= \pi (x - \lambda)^M \frac{(-1)^{M-1}}{(M-1)!} \varphi^{(M-1)}(x)$. -/
theorem tendsto_im_remark2_kernel_lam1 {M : ℕ} (hM : 1 ≤ M) (x lam : ℝ) {φ : ℝ → ℝ}
    (hφ_cd : ContDiff ℝ ((M - 1 : ℕ) : WithTop ℕ∞) φ) (hφ_supp : HasCompactSupport φ) :
    Filter.Tendsto
      (fun η : ℝ ↦ ∫ lam1 : ℝ,
        (((-(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ)) /
          (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ))) ^ M).im * φ lam1)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.pi * (x - lam) ^ M *
        ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)) *
        iteratedDeriv (M - 1) φ x)) := by
  let φC : ℝ → ℂ := fun lam1 ↦ (φ lam1 : ℂ)
  have hφC_cd : ContDiff ℝ ((M - 1 : ℕ) : WithTop ℕ∞) φC :=
    Complex.ofRealCLM.contDiff.comp hφ_cd
  have hφC_supp : HasCompactSupport φC := HasCompactSupport.comp_left hφ_supp Complex.ofReal_zero
  let g_main : ℝ → ℝ := fun lam1 ↦ iteratedDeriv (M - 1) φ lam1
  have hg_main_cont : Continuous g_main := by
    have hcd : ContDiff ℝ ((0 + (M - 1) : ℕ) : WithTop ℕ∞) φ := by rw [zero_add]; exact hφ_cd
    exact (contDiff_iteratedDeriv_real hcd).continuous
  have hg_main_supp : HasCompactSupport g_main :=
    hasCompactSupport_iteratedDeriv_self hφ_supp (M - 1)
  have hφ_deriv : iteratedDeriv (M - 1) φC = fun t : ℝ ↦ (g_main t : ℂ) := by
    ext t
    exact iteratedDeriv_ofReal hφ_cd t
  have hrew : ∀ᶠ η : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      (∫ lam1 : ℝ,
        (((-(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ)) /
          (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ))) ^ M).im * φ lam1) =
      ((x - lam) ^ M * ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ))) *
          (∫ lam1 : ℝ, (η / ((lam1 - x) ^ 2 + η ^ 2)) * g_main lam1) +
        ∑ j ∈ Finset.Icc 1 M,
          ((-((Nat.choose M j : ℝ) * (x - lam) ^ (M - j) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
            ∫ lam1 : ℝ,
              ((-(η : ℂ) * Complex.I) ^ j /
                ((lam1 : ℂ) - ((x : ℂ) + (-1 * η : ℝ) * Complex.I))) *
                iteratedDeriv (M - 1) φC lam1).im := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    let z0 : ℂ := (x : ℂ) + (-1 * η : ℝ) * Complex.I
    have hne : ∀ t : ℝ, z0 - (t : ℂ) ≠ 0 := fun t h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [z0, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add,
        sub_zero, Complex.zero_im, neg_mul, one_mul, neg_eq_zero] at him
      exact hη.ne' him
    have hg_cd : ContDiff ℝ ⊤ (fun t : ℝ ↦ (z0 - (t : ℂ))⁻¹) :=
      ContDiff.inv (contDiff_const.sub Complex.ofRealCLM.contDiff) hne
    have hdg_cont : Continuous (iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹)) :=
      (contDiff_iteratedDeriv_real (n := 0) (k := M - 1) (hg_cd.of_le le_top)).continuous
    have hm1_ne : (Nat.factorial (M - 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsplit_fun :
        (fun lam1 : ℝ ↦
          (((-(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ)) /
            (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ))) ^ M).im * φ lam1) =
        fun lam1 : ℝ ↦
          (((x - lam : ℝ) ^ M : ℂ) * φC lam1 *
            ((1 / (Nat.factorial (M - 1) : ℂ)) *
              iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)).im +
          ∑ j ∈ Finset.Icc 1 M,
            (((Nat.choose M j : ℝ) : ℂ) * (-(η : ℂ) * Complex.I) ^ j *
              ((x - lam : ℝ) ^ (M - j) : ℂ) * φC lam1 *
              ((1 / (Nat.factorial (M - 1) : ℂ)) *
                iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)).im := by
      ext lam1
      have hpow_pos : (1 / (Nat.factorial (M - 1) : ℂ)) *
          iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1 =
          (z0 - (lam1 : ℂ))⁻¹ ^ M := by
        rw [iteratedDeriv_const_sub_inv_complex z0 (M - 1) (hne lam1), Nat.sub_add_cancel hM]
        field_simp [hm1_ne]
      have hbin : (((-(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ)) /
            (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ))) ^ M) * (φ lam1 : ℂ) =
          ((x - lam : ℝ) ^ M : ℂ) * φC lam1 * (z0 - (lam1 : ℂ))⁻¹ ^ M +
            ∑ j ∈ Finset.Icc 1 M,
              ((Nat.choose M j : ℝ) : ℂ) * (-(η : ℂ) * Complex.I) ^ j *
                ((x - lam : ℝ) ^ (M - j) : ℂ) * φC lam1 * (z0 - (lam1 : ℂ))⁻¹ ^ M := by
        have hratio : (-(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ)) /
            (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ)) =
            (((x - lam : ℝ) : ℂ) + (-(η : ℂ) * Complex.I)) * (z0 - (lam1 : ℂ))⁻¹ := by
          have hz1 : -(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ) = -(z0 - (lam1 : ℂ)) := by
            dsimp [z0]; push_cast; ring
          have hz2 : -(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ) =
              -((((x - lam : ℝ) : ℂ) + (-(η : ℂ) * Complex.I))) := by
            push_cast; ring
          rw [hz1, hz2, neg_div_neg_eq, div_eq_mul_inv]
        rw [hratio, add_comm (((x - lam : ℝ) : ℂ)), mul_pow, add_pow, Finset.sum_mul,
          Finset.sum_mul]
        have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp)]
        simp only [Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
        congr 1
        · dsimp [φC]; push_cast; ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [φC]; push_cast; ring
      have him := congrArg Complex.im hbin
      have hφ_im : (((-(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ)) /
            (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ))) ^ M * (φ lam1 : ℂ)).im =
          (((-(x : ℂ) + (η : ℂ) * Complex.I + (lam : ℂ)) /
            (-(x : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ))) ^ M).im * φ lam1 := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      have him_sum :
          (∑ j ∈ Finset.Icc 1 M, ((Nat.choose M j : ℝ) : ℂ) * (-(η : ℂ) * Complex.I) ^ j *
            ((x - lam : ℝ) ^ (M - j) : ℂ) * φC lam1 * (z0 - (lam1 : ℂ))⁻¹ ^ M).im =
          ∑ j ∈ Finset.Icc 1 M, (((Nat.choose M j : ℝ) : ℂ) * (-(η : ℂ) * Complex.I) ^ j *
            ((x - lam : ℝ) ^ (M - j) : ℂ) * φC lam1 * (z0 - (lam1 : ℂ))⁻¹ ^ M).im :=
        map_sum Complex.imCLM _ _
      rw [hφ_im, Complex.add_im, him_sum] at him
      simp_rw [hpow_pos]
      exact him
    have hint_0 : MeasureTheory.Integrable (fun lam1 : ℝ ↦
        (((x - lam : ℝ) ^ M : ℂ) * φC lam1 *
          ((1 / (Nat.factorial (M - 1) : ℂ)) *
            iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)).im) := by
      have hc : Continuous (fun lam1 : ℝ ↦
          (((x - lam : ℝ) ^ M : ℂ) * φC lam1 *
            ((1 / (Nat.factorial (M - 1) : ℂ)) *
              iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)).im) :=
        Complex.continuous_im.comp ((continuous_const.mul hφC_cd.continuous).mul
          (continuous_const.mul hdg_cont))
      have hs : HasCompactSupport (fun lam1 : ℝ ↦
          (((x - lam : ℝ) ^ M : ℂ) * φC lam1 *
            ((1 / (Nat.factorial (M - 1) : ℂ)) *
              iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)).im) :=
        ((hφC_supp.mul_left).mul_right).comp_left Complex.zero_im
      exact hc.integrable_of_hasCompactSupport hs
    have hint_j : ∀ j : ℕ, MeasureTheory.Integrable (fun lam1 : ℝ ↦
        (((Nat.choose M j : ℝ) : ℂ) * (-(η : ℂ) * Complex.I) ^ j *
          ((x - lam : ℝ) ^ (M - j) : ℂ) * φC lam1 *
          ((1 / (Nat.factorial (M - 1) : ℂ)) *
            iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)).im) := fun j ↦ by
      have hc : Continuous (fun lam1 : ℝ ↦
          (((Nat.choose M j : ℝ) : ℂ) * (-(η : ℂ) * Complex.I) ^ j *
            ((x - lam : ℝ) ^ (M - j) : ℂ) * φC lam1 *
            ((1 / (Nat.factorial (M - 1) : ℂ)) *
              iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)).im) :=
        Complex.continuous_im.comp ((continuous_const.mul hφC_cd.continuous).mul
          (continuous_const.mul hdg_cont))
      have hs : HasCompactSupport (fun lam1 : ℝ ↦
          (((Nat.choose M j : ℝ) : ℂ) * (-(η : ℂ) * Complex.I) ^ j *
            ((x - lam : ℝ) ^ (M - j) : ℂ) * φC lam1 *
            ((1 / (Nat.factorial (M - 1) : ℂ)) *
              iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)).im) :=
        ((hφC_supp.mul_left).mul_right).comp_left Complex.zero_im
      exact hc.integrable_of_hasCompactSupport hs
    have him_int : ∀ {f : ℝ → ℂ}, MeasureTheory.Integrable f →
        (∫ t : ℝ, (f t).im) = (∫ t : ℝ, f t).im := fun {f} hf ↦ by
      change ∫ t : ℝ, Complex.imCLM (f t) = Complex.imCLM (∫ t : ℝ, f t)
      exact Complex.imCLM.integral_comp_comm hf
    have h0_cint : MeasureTheory.Integrable (fun lam1 : ℝ ↦
        ((x - lam : ℝ) ^ M : ℂ) * φC lam1 *
          ((1 / (Nat.factorial (M - 1) : ℂ)) *
            iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)) := by
      have hc : Continuous (fun lam1 : ℝ ↦
          ((x - lam : ℝ) ^ M : ℂ) * φC lam1 *
            ((1 / (Nat.factorial (M - 1) : ℂ)) *
              iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)) :=
        (continuous_const.mul hφC_cd.continuous).mul
          (continuous_const.mul hdg_cont)
      exact hc.integrable_of_hasCompactSupport ((hφC_supp.mul_left).mul_right)
    have h0_eval : (∫ lam1 : ℝ,
        (((x - lam : ℝ) ^ M : ℂ) * φC lam1 *
          ((1 / (Nat.factorial (M - 1) : ℂ)) *
            iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)).im) =
        ((x - lam) ^ M * ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ))) *
          (∫ lam1 : ℝ, (η / ((lam1 - x) ^ 2 + η ^ 2)) * g_main lam1) := by
      rw [him_int h0_cint]
      have hpull : (fun lam1 : ℝ ↦ ((x - lam : ℝ) ^ M : ℂ) * φC lam1 *
          ((1 / (Nat.factorial (M - 1) : ℂ)) *
            iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)) =
          fun lam1 : ℝ ↦ (((x - lam : ℝ) ^ M : ℂ) * (1 / (Nat.factorial (M - 1) : ℂ))) *
            (φC lam1 * iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1) := by
        ext lam1; ring
      rw [hpull, MeasureTheory.integral_const_mul,
        integral_mul_iteratedDeriv_compactSupport (M - 1) hφC_cd hφC_supp hg_cd, hφ_deriv]
      have hm_int : MeasureTheory.Integrable (fun lam1 : ℝ ↦
          (z0 - (lam1 : ℂ))⁻¹ * (g_main lam1 : ℂ)) := by
        have hc : Continuous (fun lam1 : ℝ ↦ (z0 - (lam1 : ℂ))⁻¹ * (g_main lam1 : ℂ)) :=
          hg_cd.continuous.mul (Complex.continuous_ofReal.comp hg_main_cont)
        exact hc.integrable_of_hasCompactSupport
          ((HasCompactSupport.comp_left hg_main_supp Complex.ofReal_zero).mul_left)
      have hconst : (((x - lam : ℝ) ^ M : ℂ) * (1 / (Nat.factorial (M - 1) : ℂ))) *
          (-1 : ℂ) ^ (M - 1) =
          (((x - lam) ^ M * ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      have hswap_int : (∫ lam1 : ℝ, (g_main lam1 : ℂ) * (z0 - (lam1 : ℂ))⁻¹) =
          ∫ lam1 : ℝ, (z0 - (lam1 : ℂ))⁻¹ * (g_main lam1 : ℂ) :=
        MeasureTheory.integral_congr_ae (.of_forall fun lam1 ↦ by ring)
      rw [← mul_assoc, hconst, hswap_int, ← MeasureTheory.integral_const_mul,
        ← him_int (hm_int.const_mul _)]
      conv_rhs => rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (.of_forall fun lam1 ↦ ?_)
      dsimp only
      have him_inv : ((z0 - (lam1 : ℂ))⁻¹).im = η / ((lam1 - x) ^ 2 + η ^ 2) := by
        rw [Complex.inv_im]
        have hns : Complex.normSq (z0 - (lam1 : ℂ)) = (lam1 - x) ^ 2 + η ^ 2 := by
          rw [Complex.normSq_apply]; simp [z0]; ring
        have himz : (z0 - (lam1 : ℂ)).im = -η := by simp [z0]
        rw [hns, himz]; ring
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
        add_zero, zero_add, him_inv]
    have hj_eval : ∀ j : ℕ,
        (∫ lam1 : ℝ,
          (((Nat.choose M j : ℝ) : ℂ) * (-(η : ℂ) * Complex.I) ^ j *
            ((x - lam : ℝ) ^ (M - j) : ℂ) * φC lam1 *
            ((1 / (Nat.factorial (M - 1) : ℂ)) *
              iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)).im) =
        ((-((Nat.choose M j : ℝ) * (x - lam) ^ (M - j) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
          ∫ lam1 : ℝ,
            ((-(η : ℂ) * Complex.I) ^ j /
              ((lam1 : ℂ) - ((x : ℂ) + (-1 * η : ℝ) * Complex.I))) *
              iteratedDeriv (M - 1) φC lam1).im := fun j ↦ by
      have hj_cint : MeasureTheory.Integrable (fun lam1 : ℝ ↦
          ((Nat.choose M j : ℝ) : ℂ) * (-(η : ℂ) * Complex.I) ^ j *
            ((x - lam : ℝ) ^ (M - j) : ℂ) * φC lam1 *
            ((1 / (Nat.factorial (M - 1) : ℂ)) *
              iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)) := by
        have hc : Continuous (fun lam1 : ℝ ↦
            ((Nat.choose M j : ℝ) : ℂ) * (-(η : ℂ) * Complex.I) ^ j *
              ((x - lam : ℝ) ^ (M - j) : ℂ) * φC lam1 *
              ((1 / (Nat.factorial (M - 1) : ℂ)) *
                iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)) :=
          (continuous_const.mul hφC_cd.continuous).mul
            (continuous_const.mul hdg_cont)
        exact hc.integrable_of_hasCompactSupport ((hφC_supp.mul_left).mul_right)
      rw [him_int hj_cint]
      congr 1
      have hpull : (fun lam1 : ℝ ↦
          ((Nat.choose M j : ℝ) : ℂ) * (-(η : ℂ) * Complex.I) ^ j *
            ((x - lam : ℝ) ^ (M - j) : ℂ) * φC lam1 *
            ((1 / (Nat.factorial (M - 1) : ℂ)) *
              iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1)) =
          fun lam1 : ℝ ↦
            (((Nat.choose M j : ℝ) : ℂ) * ((x - lam : ℝ) ^ (M - j) : ℂ) *
              (1 / (Nat.factorial (M - 1) : ℂ)) * (-(η : ℂ) * Complex.I) ^ j) *
            (φC lam1 * iteratedDeriv (M - 1) (fun s : ℝ ↦ (z0 - (s : ℂ))⁻¹) lam1) := by
        ext lam1; ring
      rw [hpull, MeasureTheory.integral_const_mul,
        integral_mul_iteratedDeriv_compactSupport (M - 1) hφC_cd hφC_supp hg_cd]
      have hneg_inv : ∀ lam1 : ℝ, (z0 - (lam1 : ℂ))⁻¹ =
          -(((lam1 : ℂ) - ((x : ℂ) + (-1 * η : ℝ) * Complex.I))⁻¹) := fun lam1 ↦ by
        dsimp [z0]; rw [← inv_neg]; congr 1; ring
      have hpull2 : (fun lam1 : ℝ ↦ iteratedDeriv (M - 1) φC lam1 * (z0 - (lam1 : ℂ))⁻¹) =
          fun lam1 : ℝ ↦ -(((lam1 : ℂ) - ((x : ℂ) + (-1 * η : ℝ) * Complex.I))⁻¹ *
            iteratedDeriv (M - 1) φC lam1) := by
        ext lam1; rw [hneg_inv]; ring
      rw [hpull2, MeasureTheory.integral_neg]
      have hrew_const :
          ((Nat.choose M j : ℝ) : ℂ) * ((x - lam : ℝ) ^ (M - j) : ℂ) *
            (1 / (Nat.factorial (M - 1) : ℂ)) * (-(η : ℂ) * Complex.I) ^ j *
            ((-1 : ℂ) ^ (M - 1) * -∫ lam1 : ℝ,
              ((lam1 : ℂ) - ((x : ℂ) + (-1 * η : ℝ) * Complex.I))⁻¹ *
                iteratedDeriv (M - 1) φC lam1) =
          (-((Nat.choose M j : ℝ) * (x - lam) ^ (M - j) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
            ((-(η : ℂ) * Complex.I) ^ j * ∫ lam1 : ℝ,
              ((lam1 : ℂ) - ((x : ℂ) + (-1 * η : ℝ) * Complex.I))⁻¹ *
                iteratedDeriv (M - 1) φC lam1) := by
        push_cast; ring
      rw [hrew_const, ← MeasureTheory.integral_const_mul]
      congr 1; refine MeasureTheory.integral_congr_ae (.of_forall fun lam1 ↦ ?_)
      dsimp only
      rw [div_eq_mul_inv]; ring
    rw [hsplit_fun, MeasureTheory.integral_add hint_0 (MeasureTheory.integrable_finsetSum _
        (fun j _ ↦ hint_j j)),
      MeasureTheory.integral_finsetSum (Finset.Icc 1 M) (fun j _ ↦ hint_j j), h0_eval]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ hj_eval j
  rw [Filter.tendsto_congr' hrew]
  have hmain := (tendsto_poisson_kernel_real (v₀ := x) hg_main_cont hg_main_supp).const_mul
    ((x - lam) ^ M * ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)))
  have hmain_val : (x - lam) ^ M * ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)) *
      (Real.pi * g_main x) =
      Real.pi * (x - lam) ^ M * ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)) *
        iteratedDeriv (M - 1) φ x := by
    dsimp [g_main]; ring
  rw [hmain_val] at hmain
  have herr_sum : Filter.Tendsto (fun η : ℝ ↦ ∑ j ∈ Finset.Icc 1 M,
      ((-((Nat.choose M j : ℝ) * (x - lam) ^ (M - j) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)) *
        ∫ lam1 : ℝ,
          ((-(η : ℂ) * Complex.I) ^ j /
            ((lam1 : ℂ) - ((x : ℂ) + (-1 * η : ℝ) * Complex.I))) *
            iteratedDeriv (M - 1) φC lam1).im)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hz : (∑ _j ∈ Finset.Icc 1 M, (0 : ℝ)) = 0 := by simp
    conv_rhs => rw [← hz]
    refine tendsto_finsetSum (Finset.Icc 1 M) fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hcdj : Continuous (iteratedDeriv (M - 1) φC) := by
      have h0 : ContDiff ℝ ((0 + (M - 1) : ℕ) : WithTop ℕ∞) φC := by
        rw [zero_add]; exact hφC_cd
      exact (contDiff_iteratedDeriv_real h0).continuous
    have hsj : HasCompactSupport (iteratedDeriv (M - 1) φC) :=
      hasCompactSupport_iteratedDeriv_self hφC_supp (M - 1)
    have h0j := (tendsto_pow_eta_div_sub_zero hj1 x (-1) (Or.inl rfl) hcdj hsj).const_mul
      ((-((Nat.choose M j : ℝ) * (x - lam) ^ (M - j) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ (M - 1) / (Nat.factorial (M - 1) : ℂ)))
    rw [mul_zero] at h0j
    have him_j := Complex.continuous_im.continuousAt.tendsto.comp h0j
    rw [Complex.zero_im] at him_j
    exact him_j.congr fun _ ↦ rfl
  simpa only [add_zero] using hmain.add herr_sum

/-- Joint non-vacuity witness for `tendsto_im_remark2_kernel_x` and `tendsto_im_remark2_kernel_lam1`
at $M = 2$, $\lambda = 0$, $x = \lambda_1 = 2$, using smooth compactly supported bump test
functions equal to $1$ near $2$. -/
theorem remark2_kernel_witness :
    ∃ φ₀ φ₁ : ℝ → ℝ,
      ContDiff ℝ 1 φ₀ ∧ HasCompactSupport φ₀ ∧
      ContDiff ℝ 1 φ₁ ∧ HasCompactSupport φ₁ ∧
      Filter.Tendsto
        (fun η : ℝ ↦ ∫ x : ℝ,
          (((-(x : ℂ) + (η : ℂ) * Complex.I + (0 : ℂ)) /
            (-(x : ℂ) + (η : ℂ) * Complex.I + (2 : ℂ))) ^ 2).im * φ₀ x)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (4 * Real.pi)) ∧
      Filter.Tendsto
        (fun η : ℝ ↦ ∫ lam1 : ℝ,
          (((-(2 : ℂ) + (η : ℂ) * Complex.I + (0 : ℂ)) /
            (-(2 : ℂ) + (η : ℂ) * Complex.I + (lam1 : ℂ))) ^ 2).im * φ₁ lam1)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-4 * Real.pi)) := by
  let b : ContDiffBump (2 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ₀ : ℝ → ℝ := fun t ↦ b t
  let φ₁ : ℝ → ℝ := fun t ↦ (t - 1) * b t
  have hb_cd : ContDiff ℝ 1 (b : ℝ → ℝ) :=
    ContDiff.of_le (n := (1 : WithTop ℕ∞)) b.contDiff (by simp)
  have hφ₀_cd : ContDiff ℝ ((2 - 1 : ℕ) : WithTop ℕ∞) φ₀ := by simpa using hb_cd
  have hφ₀_supp : HasCompactSupport φ₀ := b.hasCompactSupport
  have hφ₁_cd : ContDiff ℝ ((2 - 1 : ℕ) : WithTop ℕ∞) φ₁ := by
    have hl : ContDiff ℝ ((2 - 1 : ℕ) : WithTop ℕ∞) (fun t : ℝ ↦ t - 1) := by fun_prop
    exact hl.mul hφ₀_cd
  have hφ₁_supp : HasCompactSupport φ₁ := b.hasCompactSupport.mul_left
  have hb_ev : (b : ℝ → ℝ) =ᶠ[nhds (2 : ℝ)] fun _ ↦ 1 := by
    filter_upwards [Metric.ball_mem_nhds (2 : ℝ) zero_lt_one] with t ht
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
  have ht_x := tendsto_im_remark2_kernel_x (M := 2) (by norm_num) 0 2 hφ₀_cd hφ₀_supp
  have hx_val : (Real.pi / (Nat.factorial (2 - 1) : ℝ)) *
      iteratedDeriv (2 - 1) (fun t : ℝ ↦ (t - 0) ^ 2 * φ₀ t) 2 = 4 * Real.pi := by
    have hev : (fun t : ℝ ↦ (t - 0) ^ 2 * φ₀ t) =ᶠ[nhds (2 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
      filter_upwards [hb_ev] with t ht
      dsimp [φ₀]; rw [ht]; ring
    rw [show (2 - 1 : ℕ) = 1 by rfl, iteratedDeriv_one, hev.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) 4 (2 : ℝ) := by
      convert hasDerivAt_pow 2 (2 : ℝ) using 1; norm_num
    rw [hd.deriv, Nat.factorial_one, Nat.cast_one, div_one]
    ring
  have ht_l := tendsto_im_remark2_kernel_lam1 (M := 2) (by norm_num) 2 0 hφ₁_cd hφ₁_supp
  have hl_val : Real.pi * (2 - 0) ^ 2 *
      ((-1 : ℝ) ^ (2 - 1) / (Nat.factorial (2 - 1) : ℝ)) *
      iteratedDeriv (2 - 1) φ₁ 2 = -4 * Real.pi := by
    have hev : φ₁ =ᶠ[nhds (2 : ℝ)] fun t : ℝ ↦ t - 1 := by
      filter_upwards [hb_ev] with t ht
      dsimp [φ₁]; rw [ht]; ring
    rw [show (2 - 1 : ℕ) = 1 by rfl, iteratedDeriv_one, hev.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ t - 1) 1 (2 : ℝ) := by
      simpa using (hasDerivAt_id (2 : ℝ)).sub_const 1
    rw [hd.deriv, Nat.factorial_one, Nat.cast_one]
    ring
  rw [hx_val] at ht_x
  rw [hl_val] at ht_l
  exact ⟨φ₀, φ₁, hb_cd, hφ₀_supp, hφ₁_cd, hφ₁_supp, ht_x, ht_l⟩

end

end Papers.arxiv_2308_05682
