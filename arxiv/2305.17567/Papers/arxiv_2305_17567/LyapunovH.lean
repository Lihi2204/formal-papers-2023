module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengzi Amy Guo, Donghao Ying, Javad Lavaei,
   Zuo-Jun Max Shen, "No-Regret Learning in Dynamic Competition with Reference Effects Under
   Logit Demand", arXiv:2305.17567 (v1), https://arxiv.org/abs/2305.17567v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_17567/README.md.
-/

public import Papers.arxiv_2305_17567.LyapunovG

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Local Quadratic Coercivity of the Lyapunov Function $\mathcal{H}$

This module proves **Lemma E.3** of Guo, Ying, Lavaei, and Shen
(`arXiv:2305.17567v1`, `appendix/appendix_E.tex:102-182`): near the unique stationary Nash
equilibrium $\mathbf{p}^{\star\star}$, the quadratic Lyapunov function
$\mathcal{H}(\mathbf{p})$ satisfies
$$\mathcal{H}(\mathbf{p}) \ge \gamma \|\mathbf{p} - \mathbf{p}^{\star\star}\|_2^2$$
on an open neighborhood $U_\gamma \ni \mathbf{p}^{\star\star}$ for some $\gamma > 0$.

The proof computes the exact first and second directional derivatives of $\mathcal{H}$ along
segments starting at $\mathbf{p}^{\star\star}$, establishes strict positive definiteness of
$\nabla^2 \mathcal{H}(\mathbf{p}^{\star\star})$ via its Schur complement, transfers coercivity
to an open ball $B(\mathbf{p}^{\star\star}, r_0)$ by continuity of the Hessian coefficients,
and concludes using Cauchy's and Lagrange's mean value theorems.

## Main declarations

- `Papers.arxiv_2305_17567.DuopolyMarket.exists_lyapH_quadratic_lowerBound`:
  Lemma E.3.

## Source correspondence

- Appendix E (`appendix/appendix_E.tex:102-182`): Lemma E.3.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2305_17567

namespace DuopolyMarket

section LemmaHessian

variable (m : DuopolyMarket)

private noncomputable def hessCoeff (i j : Firm) (p : PriceVec) : ℝ :=
  if i = j then
    2 * (m.sne i) / (p i) ^ 3 +
      2 * m.b i * (m.b i + m.c i) * m.demand i p p * (1 - m.demand i p p) +
      (m.b i) ^ 2 * (m.b i + m.c i) * m.demand i p p * (1 - m.demand i p p) *
        (1 - 2 * m.demand i p p) * (m.sne i - p i) -
      (m.b i) ^ 2 * (m.b i.other + m.c i.other) * m.demand i.other p p *
        m.demand i p p * (1 - 2 * m.demand i p p) * (m.sne i.other - p i.other)
  else
    -(m.b .H * (m.b .L + m.c .L) + m.b .L * (m.b .H + m.c .H)) *
      m.demand .H p p * m.demand .L p p -
    m.b .H * m.b .L * (m.b i + m.c i) * m.demand i p p * m.demand i.other p p *
      (1 - 2 * m.demand i p p) * (m.sne i - p i) -
    m.b .H * m.b .L * (m.b i.other + m.c i.other) * m.demand i.other p p * m.demand i p p *
      (1 - 2 * m.demand i.other p p) * (m.sne i.other - p i.other)

private noncomputable def lyapHPartDeriv (i : Firm) (p : PriceVec) : ℝ :=
  -(m.sne i / (p i) ^ 2) - (m.b i + m.c i) * (m.demand i p p - 1) -
    m.b i * (m.b i + m.c i) * m.demand i p p * (1 - m.demand i p p) * (m.sne i - p i) +
    m.b i * (m.b i.other + m.c i.other) * m.demand i p p * m.demand i.other p p *
      (m.sne i.other - p i.other)

private theorem lyapHPartDeriv_sne (i : Firm) :
    m.lyapHPartDeriv i m.sne = 0 := by
  have hsne := m.scaledGrad_sne i
  simp only [scaledGrad_apply] at hsne
  have hβ : m.b i + m.c i ≠ 0 := (m.beta_pos i).ne'
  have hp : m.sne i ≠ 0 := (m.sne_pos i).ne'
  simp only [lyapHPartDeriv, sub_self, mul_zero, sub_zero, add_zero]
  field_simp [hβ, hp] at hsne ⊢
  linarith

private theorem hasDerivAt_lyapH_line (p : PriceVec) :
    ∀ t : ℝ, 0 < m.sne .H + t * (p .H - m.sne .H) →
      0 < m.sne .L + t * (p .L - m.sne .L) →
      HasDerivAt
        (fun s ↦ m.lyapH ((1 - s) • m.sne + s • p))
        ((p .H - m.sne .H) *
            m.lyapHPartDeriv .H ((1 - t) • m.sne + t • p) +
          (p .L - m.sne .L) *
            m.lyapHPartDeriv .L ((1 - t) • m.sne + t • p)) t := by
  intro t htH htL
  set q : PriceVec := (1 - t) • m.sne + t • p
  have hqH_pos : q .H ≠ 0 := by
    have : q .H = m.sne .H + t * (p .H - m.sne .H) := by
      simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    linarith
  have hqL_pos : q .L ≠ 0 := by
    have : q .L = m.sne .L + t * (p .L - m.sne .L) := by
      simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    linarith
  let vH : ℝ := p .H - m.sne .H
  let vL : ℝ := p .L - m.sne .L
  have hq_lin : ∀ i : Firm, HasDerivAt
      (fun s ↦ ((1 - s) • m.sne + s • p) i) (p i - m.sne i) t := by
    intro i
    have hfn : (fun s ↦ ((1 - s) • m.sne + s • p) i) =
        fun s ↦ (p i - m.sne i) * s + m.sne i := by
      ext s
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hfn]
    simpa using ((hasDerivAt_id t).const_mul (p i - m.sne i)).add_const (m.sne i)
  have huH : HasDerivAt (fun s ↦ m.utility .H ((1 - s) • m.sne + s • p)
      ((1 - s) • m.sne + s • p)) (-m.b .H * vH) t := by
    have h0 := ((hq_lin .H).const_mul (m.b .H)).const_sub (m.a .H)
    refine (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · rw [utility_self]
    · dsimp [vH]; ring
  have huL : HasDerivAt (fun s ↦ m.utility .L ((1 - s) • m.sne + s • p)
      ((1 - s) • m.sne + s • p)) (-m.b .L * vL) t := by
    have h0 := ((hq_lin .L).const_mul (m.b .L)).const_sub (m.a .L)
    refine (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · rw [utility_self]
    · dsimp [vL]; ring
  have heH : HasDerivAt
      (fun s ↦ Real.exp (m.utility .H ((1 - s) • m.sne + s • p)
        ((1 - s) • m.sne + s • p)))
      (Real.exp (m.utility .H q q) * (-m.b .H * vH)) t := HasDerivAt.exp huH
  have heL : HasDerivAt
      (fun s ↦ Real.exp (m.utility .L ((1 - s) • m.sne + s • p)
        ((1 - s) • m.sne + s • p)))
      (Real.exp (m.utility .L q q) * (-m.b .L * vL)) t := HasDerivAt.exp huL
  have hden_ne : 1 + Real.exp (m.utility .H q q) + Real.exp (m.utility .L q q) ≠ 0 := by positivity
  have hdH : HasDerivAt
      (fun s ↦ m.demand .H ((1 - s) • m.sne + s • p) ((1 - s) • m.sne + s • p))
      (-vH * m.b .H * m.demand .H q q * (1 - m.demand .H q q) +
        vL * m.b .L * m.demand .H q q * m.demand .L q q) t := by
    have hdiv := heH.div (((hasDerivAt_const t 1).add heH).add heL) hden_ne
    refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [demand_def, Firm.other_H, Pi.div_apply, Pi.add_apply]
    · simp only [Pi.add_apply, demand_def, Firm.other_H, Firm.other_L]
      field_simp [hden_ne]
      ring
  have hdL : HasDerivAt
      (fun s ↦ m.demand .L ((1 - s) • m.sne + s • p) ((1 - s) • m.sne + s • p))
      (-vL * m.b .L * m.demand .L q q * (1 - m.demand .L q q) +
        vH * m.b .H * m.demand .L q q * m.demand .H q q) t := by
    have hdiv := heL.div (((hasDerivAt_const t 1).add heH).add heL) hden_ne
    refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [demand_def, Firm.other_L, Pi.div_apply, Pi.add_apply]
      ring
    · simp only [Pi.add_apply, demand_def, Firm.other_H, Firm.other_L]
      field_simp [hden_ne]
      ring
  have hinvH : HasDerivAt (fun s ↦ (((1 - s) • m.sne + s • p) .H)⁻¹)
      (-(q .H ^ 2)⁻¹ * vH) t := by
    have hi := ((hq_lin .H).inv hqH_pos)
    convert hi using 1
    ring
  have hinvL : HasDerivAt (fun s ↦ (((1 - s) • m.sne + s • p) .L)⁻¹)
      (-(q .L ^ 2)⁻¹ * vL) t := by
    have hi := ((hq_lin .L).inv hqL_pos)
    convert hi using 1
    ring
  have hgH : HasDerivAt
      (fun s ↦ m.scaledGrad .H ((1 - s) • m.sne + s • p) ((1 - s) • m.sne + s • p))
      ((1 / (m.b .H + m.c .H)) * (-(q .H ^ 2)⁻¹ * vH) +
        (-vH * m.b .H * m.demand .H q q * (1 - m.demand .H q q) +
          vL * m.b .L * m.demand .H q q * m.demand .L q q)) t := by
    have hsum := ((hinvH.const_mul (1 / (m.b .H + m.c .H))).add hdH).sub_const 1
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [scaledGrad_apply, Pi.add_apply, one_div, mul_inv_rev]
    ring
  have hgL : HasDerivAt
      (fun s ↦ m.scaledGrad .L ((1 - s) • m.sne + s • p) ((1 - s) • m.sne + s • p))
      ((1 / (m.b .L + m.c .L)) * (-(q .L ^ 2)⁻¹ * vL) +
        (-vL * m.b .L * m.demand .L q q * (1 - m.demand .L q q) +
          vH * m.b .H * m.demand .L q q * m.demand .H q q)) t := by
    have hsum := ((hinvL.const_mul (1 / (m.b .L + m.c .L))).add hdL).sub_const 1
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [scaledGrad_apply, Pi.add_apply, one_div, mul_inv_rev]
    ring
  have hdiffH : HasDerivAt
      (fun s ↦ m.sne .H - ((1 - s) • m.sne + s • p) .H) (-vH) t :=
    (hq_lin .H).const_sub (m.sne .H)
  have hdiffL : HasDerivAt
      (fun s ↦ m.sne .L - ((1 - s) • m.sne + s • p) .L) (-vL) t :=
    (hq_lin .L).const_sub (m.sne .L)
  have htermH := (hgH.const_mul (m.b .H + m.c .H)).mul hdiffH
  have htermL := (hgL.const_mul (m.b .L + m.c .L)).mul hdiffL
  have htot := htermH.add htermL
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [lyapH_def, Pi.add_apply, Pi.mul_apply]
  · have hβH : m.b .H + m.c .H ≠ 0 := (m.beta_pos .H).ne'
    have hβL : m.b .L + m.c .L ≠ 0 := (m.beta_pos .L).ne'
    have hq_def : (1 - t) • m.sne + t • p = q := rfl
    simp only [lyapHPartDeriv, Firm.other_H, Firm.other_L, scaledGrad_apply, vH, vL, hq_def]
    field_simp [hβH, hβL, hqH_pos, hqL_pos]
    ring

private theorem hasDerivAt_lyapHPartDeriv_line (i : Firm) (p : PriceVec) :
    ∀ t : ℝ, 0 < m.sne .H + t * (p .H - m.sne .H) →
      0 < m.sne .L + t * (p .L - m.sne .L) →
      HasDerivAt
        (fun s ↦ m.lyapHPartDeriv i ((1 - s) • m.sne + s • p))
        ((p i - m.sne i) * m.hessCoeff i i ((1 - t) • m.sne + t • p) +
          (p i.other - m.sne i.other) *
            m.hessCoeff i i.other ((1 - t) • m.sne + t • p)) t := by
  intro t htH htL
  set q : PriceVec := (1 - t) • m.sne + t • p
  have hqi_pos : q i ≠ 0 := by
    have hq_exp : ∀ j : Firm, q j = m.sne j + t * (p j - m.sne j) := fun j ↦ by
      simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    cases i
    · linarith [hq_exp .H]
    · linarith [hq_exp .L]
  let vi : ℝ := p i - m.sne i
  let vo : ℝ := p i.other - m.sne i.other
  have hq_lin : ∀ j : Firm, HasDerivAt
      (fun s ↦ ((1 - s) • m.sne + s • p) j) (p j - m.sne j) t := by
    intro j
    have hfn : (fun s ↦ ((1 - s) • m.sne + s • p) j) =
        fun s ↦ (p j - m.sne j) * s + m.sne j := by
      ext s
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hfn]
    simpa using ((hasDerivAt_id t).const_mul (p j - m.sne j)).add_const (m.sne j)
  have hu : ∀ j : Firm, HasDerivAt (fun s ↦ m.utility j ((1 - s) • m.sne + s • p)
      ((1 - s) • m.sne + s • p)) (-m.b j * (p j - m.sne j)) t := by
    intro j
    have h0 := ((hq_lin j).const_mul (m.b j)).const_sub (m.a j)
    refine (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · rw [utility_self]
    · ring
  have hei : HasDerivAt
      (fun s ↦ Real.exp (m.utility i ((1 - s) • m.sne + s • p)
        ((1 - s) • m.sne + s • p)))
      (Real.exp (m.utility i q q) * (-m.b i * vi)) t := HasDerivAt.exp (hu i)
  have heo : HasDerivAt
      (fun s ↦ Real.exp (m.utility i.other ((1 - s) • m.sne + s • p)
        ((1 - s) • m.sne + s • p)))
      (Real.exp (m.utility i.other q q) * (-m.b i.other * vo)) t := HasDerivAt.exp (hu i.other)
  have hden_ne : 1 + Real.exp (m.utility i q q) + Real.exp (m.utility i.other q q) ≠ 0 := by
    positivity
  have hdi : HasDerivAt
      (fun s ↦ m.demand i ((1 - s) • m.sne + s • p) ((1 - s) • m.sne + s • p))
      (-vi * m.b i * m.demand i q q * (1 - m.demand i q q) +
        vo * m.b i.other * m.demand i q q * m.demand i.other q q) t := by
    have hdiv := hei.div (((hasDerivAt_const t 1).add hei).add heo) hden_ne
    refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · cases i <;>
        simp only [demand_def, Firm.other_H, Firm.other_L, Pi.div_apply, Pi.add_apply]
    · cases i <;> simp only [Pi.add_apply, demand_def, Firm.other_H, Firm.other_L] <;>
        field_simp [hden_ne] <;> ring
  have hdo : HasDerivAt
      (fun s ↦ m.demand i.other ((1 - s) • m.sne + s • p) ((1 - s) • m.sne + s • p))
      (-vo * m.b i.other * m.demand i.other q q * (1 - m.demand i.other q q) +
        vi * m.b i * m.demand i.other q q * m.demand i q q) t := by
    have hdiv := heo.div (((hasDerivAt_const t 1).add hei).add heo) hden_ne
    refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · cases i <;>
        simp only [demand_def, Firm.other_H, Firm.other_L, Pi.div_apply, Pi.add_apply] <;> ring
    · cases i <;> simp only [Pi.add_apply, demand_def, Firm.other_H, Firm.other_L] <;>
        field_simp [hden_ne] <;> ring
  have hpow : HasDerivAt (fun s ↦ (((1 - s) • m.sne + s • p) i) ^ 2) (2 * q i * vi) t := by
    have hm := (hq_lin i).mul (hq_lin i)
    refine (hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [Pi.mul_apply, sq]
    · ring
  have hinv_sq : HasDerivAt (fun s ↦ m.sne i / (((1 - s) • m.sne + s • p) i) ^ 2)
      (-(2 * m.sne i * vi) / q i ^ 3) t := by
    convert (hasDerivAt_const t (m.sne i)).div hpow (pow_ne_zero 2 hqi_pos) using 1
    change -(2 * m.sne i * vi) / q i ^ 3 =
      (0 * q i ^ 2 - m.sne i * (2 * q i * vi)) / (q i ^ 2) ^ 2
    field_simp [hqi_pos]
    ring
  have hd_prod1 : HasDerivAt
      (fun s ↦ m.demand i ((1 - s) • m.sne + s • p) ((1 - s) • m.sne + s • p) *
        (1 - m.demand i ((1 - s) • m.sne + s • p) ((1 - s) • m.sne + s • p)))
      ((-vi * m.b i * m.demand i q q * (1 - m.demand i q q) +
          vo * m.b i.other * m.demand i q q * m.demand i.other q q) *
        (1 - 2 * m.demand i q q)) t := by
    have hmul := hdi.mul ((hasDerivAt_const t 1).sub hdi)
    refine hmul.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hdiff_i : HasDerivAt
      (fun s ↦ m.sne i - ((1 - s) • m.sne + s • p) i) (-vi) t :=
    (hq_lin i).const_sub (m.sne i)
  have hdiff_o : HasDerivAt
      (fun s ↦ m.sne i.other - ((1 - s) • m.sne + s • p) i.other) (-vo) t :=
    (hq_lin i.other).const_sub (m.sne i.other)
  have hterm3 := ((hd_prod1.const_mul (m.b i * (m.b i + m.c i))).mul hdiff_i)
  have hterm4 := (((hdi.mul hdo).const_mul (m.b i * (m.b i.other + m.c i.other))).mul hdiff_o)
  have htot :=
    ((hinv_sq.neg.sub ((hdi.sub_const 1).const_mul (m.b i + m.c i))).sub hterm3).add hterm4
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [lyapHPartDeriv, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]
    ring
  · have hne_i_o : i ≠ i.other := Firm.ne_other i
    have hq_def : (1 - t) • m.sne + t • p = q := rfl
    simp only [hessCoeff, ↓reduceIte, hne_i_o, vi, vo, hq_def, Pi.mul_apply]
    cases i
    · simp only [Firm.other_H]
      field_simp [hqi_pos]
      ring
    · simp only [Firm.other_L]
      field_simp [hqi_pos]
      ring

private theorem schur_bracket_ge {dH dL kH kL : ℝ}
    (hdH_pos : 0 < dH) (hdL_pos : 0 < dL) (hdH_lt : dH < 1) (hdL_lt : dL < 1)
    (hkH0 : 0 ≤ kH) (hkH1 : kH ≤ 1) (hkL0 : 0 ≤ kL) (hkL1 : kL ≤ 1)
    (h1dH_ge : dL ≤ 1 - dH) (h1dL_ge : dH ≤ 1 - dL) :
    4 * dH * dL * (1 - dH - dL) ≤
      4 * (1 - dH) * (1 - dL) * (1 - (1 - kH) * dH) * (1 - (1 - kL) * dL) -
        (kH + kL) ^ 2 * (dH * dL) ^ 2 := by
  have hk_sum : (kH + kL) ^ 2 ≤ 4 := by
    have h2 : kH + kL ≤ 2 := by linarith
    have h0 : 0 ≤ kH + kL := add_nonneg hkH0 hkL0
    nlinarith
  have hdelta1 : (kH + kL) ^ 2 * (dH * dL) ^ 2 ≤ 4 * (dH * dL) ^ 2 :=
    mul_le_mul_of_nonneg_right hk_sum (sq_nonneg _)
  have h1dH_pos : 0 ≤ 1 - dH := sub_nonneg.mpr hdH_lt.le
  have h1dL_pos : 0 ≤ 1 - dL := sub_nonneg.mpr hdL_lt.le
  have h1kH_pos : 0 ≤ 1 - (1 - kH) * dH := by
    have hle : (1 - kH) * dH ≤ 1 * 1 :=
      mul_le_mul (by linarith) hdH_lt.le hdH_pos.le zero_le_one
    linarith
  have h1kL_pos : 0 ≤ 1 - (1 - kL) * dL := by
    have hle : (1 - kL) * dL ≤ 1 * 1 :=
      mul_le_mul (by linarith) hdL_lt.le hdL_pos.le zero_le_one
    linarith
  have h1kH_ge : 1 - dH ≤ 1 - (1 - kH) * dH := by nlinarith
  have h1kL_ge : 1 - dL ≤ 1 - (1 - kL) * dL := by nlinarith
  have hdelta2 : 4 * (dH * dL) * (1 - (1 - kH) * dH) * (1 - (1 - kL) * dL) ≤
      4 * (1 - dH) * (1 - dL) * (1 - (1 - kH) * dH) * (1 - (1 - kL) * dL) := by
    have hdd : 4 * (dH * dL) ≤ 4 * (1 - dH) * (1 - dL) := by
      have : dL * dH ≤ (1 - dH) * (1 - dL) := mul_le_mul h1dH_ge h1dL_ge hdH_pos.le h1dH_pos
      linarith
    have hprod := mul_le_mul_of_nonneg_right hdd (mul_nonneg h1kH_pos h1kL_pos)
    linarith
  have hdelta3 : 4 * (dH * dL) * (1 - dH) * (1 - dL) ≤
      4 * (dH * dL) * (1 - (1 - kH) * dH) * (1 - (1 - kL) * dL) := by
    have hprod : (1 - dH) * (1 - dL) ≤ (1 - (1 - kH) * dH) * (1 - (1 - kL) * dL) :=
      mul_le_mul h1kH_ge h1kL_ge h1dL_pos h1kH_pos
    nlinarith [mul_pos hdH_pos hdL_pos]
  have h4_eq : 4 * (dH * dL) * (1 - dH) * (1 - dL) - 4 * (dH * dL) ^ 2 =
      4 * dH * dL * (1 - dH - dL) := by ring
  linarith

private theorem hessian_diag_at_sne (i : Firm) :
    m.hessCoeff i i m.sne =
      2 * (m.b i + m.c i) * (1 - m.demand i m.sne m.sne) *
        ((m.b i + m.c i) - m.c i * m.demand i m.sne m.sne) := by
  set d := m.demand i m.sne m.sne
  set β := m.b i + m.c i
  have hβ : 0 < β := m.beta_pos i
  have hp_pos : 0 < m.sne i := m.sne_pos i
  have hsne := m.scaledGrad_sne i
  simp only [scaledGrad_apply] at hsne
  have hinv : 1 / (β * m.sne i) = 1 - d := by linarith
  have h1d_pos : 0 < 1 - d := sub_pos.mpr (m.demand_lt_one i _ _)
  have hp_eq : m.sne i = 1 / (β * (1 - d)) := by
    field_simp [hβ.ne', h1d_pos.ne', hp_pos.ne'] at hinv ⊢
    linarith
  have h2 : 2 * m.sne i / (m.sne i) ^ 3 = 2 * β ^ 2 * (1 - d) ^ 2 := by
    have hdiv : 2 * m.sne i / (m.sne i) ^ 3 = 2 / m.sne i ^ 2 := by
      field_simp [hp_pos.ne']
    rw [hdiv, hp_eq]
    field_simp [hβ.ne', h1d_pos.ne']
  simp only [hessCoeff, ↓reduceIte, sub_self, mul_zero, sub_zero]
  rw [h2]
  simp only [β]
  ring

private theorem hessian_pos_def_sne :
    ∃ c0 > 0, ∀ vH vL : ℝ,
      c0 * (vH ^ 2 + vL ^ 2) ≤
        m.hessCoeff .H .H m.sne * vH ^ 2 +
          2 * m.hessCoeff .H .L m.sne * vH * vL +
          m.hessCoeff .L .L m.sne * vL ^ 2 := by
  let dH := m.demand .H m.sne m.sne
  let dL := m.demand .L m.sne m.sne
  let βH := m.b .H + m.c .H
  let βL := m.b .L + m.c .L
  have hβH : 0 < βH := m.beta_pos .H
  have hβL : 0 < βL := m.beta_pos .L
  have h1dH_pos : 0 < 1 - dH := sub_pos.mpr (m.demand_lt_one .H _ _)
  have h1dL_pos : 0 < 1 - dL := sub_pos.mpr (m.demand_lt_one .L _ _)
  have hA_eq : m.hessCoeff .H .H m.sne = 2 * βH * (1 - dH) * (βH - m.c .H * dH) :=
    m.hessian_diag_at_sne .H
  have hC_eq : m.hessCoeff .L .L m.sne = 2 * βL * (1 - dL) * (βL - m.c .L * dL) :=
    m.hessian_diag_at_sne .L
  have hB_eq : m.hessCoeff .H .L m.sne = -(m.b .H * βL + m.b .L * βH) * dH * dL := by
    simp only [hessCoeff, sub_self, mul_zero, sub_zero, Firm.other_H, reduceCtorEq, ↓reduceIte]
    rfl
  set A := m.hessCoeff .H .H m.sne
  set B := m.hessCoeff .H .L m.sne
  set C := m.hessCoeff .L .L m.sne
  have hdH_pos : 0 < dH := m.demand_pos .H _ _
  have hdL_pos : 0 < dL := m.demand_pos .L _ _
  have hd0_pos : 0 < 1 - dH - dL := by
    have := m.demand_add_other_lt_one .H m.sne m.sne
    simp only [Firm.other_H] at this
    linarith
  have hA_pos : 0 < A := by
    rw [hA_eq]
    have hsub : m.c .H * dH < βH := by
      have hc_le : m.c .H < βH := by simp only [βH]; linarith [m.hb .H]
      have hd_lt : dH < 1 := m.demand_lt_one .H _ _
      nlinarith [m.hc .H]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hβH) h1dH_pos) (sub_pos.mpr hsub)
  let kH := m.b .H / βH
  let kL := m.b .L / βL
  have hkH_bounds : 0 ≤ kH ∧ kH ≤ 1 := by
    refine ⟨div_nonneg (m.hb .H).le hβH.le, (div_le_one hβH).mpr ?_⟩
    simp only [βH]
    linarith [m.hc .H]
  have hkL_bounds : 0 ≤ kL ∧ kL ≤ 1 := by
    refine ⟨div_nonneg (m.hb .L).le hβL.le, (div_le_one hβL).mpr ?_⟩
    simp only [βL]
    linarith [m.hc .L]
  have hdet_pos : 0 < A * C - B ^ 2 := by
    have hdet_eq : A * C - B ^ 2 = βH ^ 2 * βL ^ 2 *
        (4 * (1 - dH) * (1 - dL) * (1 - (1 - kH) * dH) * (1 - (1 - kL) * dL) -
          (kH + kL) ^ 2 * (dH * dL) ^ 2) := by
      rw [hA_eq, hB_eq, hC_eq]
      simp only [kH, kL]
      field_simp [hβH.ne', hβL.ne']
      simp only [βH, βL]
      ring
    have hbr_ge := schur_bracket_ge hdH_pos hdL_pos (m.demand_lt_one .H _ _)
      (m.demand_lt_one .L _ _) hkH_bounds.1 hkH_bounds.2 hkL_bounds.1 hkL_bounds.2
      (by linarith) (by linarith)
    have hterm_pos : 0 < 4 * dH * dL * (1 - dH - dL) := by positivity
    rw [hdet_eq]
    exact mul_pos (mul_pos (sq_pos_of_pos hβH) (sq_pos_of_pos hβL))
      (lt_of_lt_of_le hterm_pos hbr_ge)
  have hC_pos : 0 < C := by
    nlinarith [sq_nonneg B, hA_pos]
  set c0 := min (A / 2) ((A * C - B ^ 2) / (2 * (A + C)))
  have hc0_pos : 0 < c0 := lt_min (half_pos hA_pos) (div_pos hdet_pos (by positivity))
  refine ⟨c0, hc0_pos, fun vH vL ↦ ?_⟩
  have h1 : c0 ≤ A / 2 := min_le_left _ _
  have h2 : c0 ≤ (A * C - B ^ 2) / (2 * (A + C)) := min_le_right _ _
  have hAc0_pos : 0 < A - c0 := by linarith
  have hsq : A * vH ^ 2 + 2 * B * vH * vL + C * vL ^ 2 - c0 * (vH ^ 2 + vL ^ 2) =
      (A - c0) * (vH + B / (A - c0) * vL) ^ 2 +
        ((A - c0) * (C - c0) - B ^ 2) / (A - c0) * vL ^ 2 := by
    have hAc0_ne : A - c0 ≠ 0 := hAc0_pos.ne'
    field_simp [hAc0_ne]
    ring
  have hnum_nonneg : 0 ≤ (A - c0) * (C - c0) - B ^ 2 := by
    have hmul : (A + C) * c0 ≤ (A * C - B ^ 2) / 2 := by
      calc
        (A + C) * c0 ≤ (A + C) * ((A * C - B ^ 2) / (2 * (A + C))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (A * C - B ^ 2) / 2 := by
          have hAC_ne : A + C ≠ 0 := by positivity
          field_simp [hAC_ne]
    have h1' : (A - c0) * (C - c0) - B ^ 2 = (A * C - B ^ 2) - (A + C) * c0 + c0 ^ 2 := by
      ring
    nlinarith [sq_nonneg c0]
  have hterm1 : 0 ≤ (A - c0) * (vH + B / (A - c0) * vL) ^ 2 :=
    mul_nonneg hAc0_pos.le (sq_nonneg _)
  have hterm2 : 0 ≤ ((A - c0) * (C - c0) - B ^ 2) / (A - c0) * vL ^ 2 :=
    mul_nonneg (div_nonneg hnum_nonneg hAc0_pos.le) (sq_nonneg _)
  linarith

private theorem hasDerivAt_lyapH_second_line (p : PriceVec) :
    ∀ t : ℝ, 0 < m.sne .H + t * (p .H - m.sne .H) →
      0 < m.sne .L + t * (p .L - m.sne .L) →
      HasDerivAt
        (fun s ↦
          (p .H - m.sne .H) *
              m.lyapHPartDeriv .H ((1 - s) • m.sne + s • p) +
            (p .L - m.sne .L) *
              m.lyapHPartDeriv .L ((1 - s) • m.sne + s • p))
        (m.hessCoeff .H .H ((1 - t) • m.sne + t • p) * (p .H - m.sne .H) ^ 2 +
          2 * m.hessCoeff .H .L ((1 - t) • m.sne + t • p) *
            (p .H - m.sne .H) * (p .L - m.sne .L) +
          m.hessCoeff .L .L ((1 - t) • m.sne + t • p) * (p .L - m.sne .L) ^ 2)
        t := by
  intro t htH htL
  have dH := m.hasDerivAt_lyapHPartDeriv_line .H p t htH htL
  have dL := m.hasDerivAt_lyapHPartDeriv_line .L p t htH htL
  have htot := (dH.const_mul (p .H - m.sne .H)).add (dL.const_mul (p .L - m.sne .L))
  have hsym : m.hessCoeff .L .H ((1 - t) • m.sne + t • p) =
      m.hessCoeff .H .L ((1 - t) • m.sne + t • p) := by
    have hLH : (Firm.L = Firm.H) ↔ False := by simp
    have hHL : (Firm.H = Firm.L) ↔ False := by simp
    simp only [hessCoeff, hLH, hHL, ↓reduceIte, Firm.other_H, Firm.other_L]
    ring
  convert htot using 1
  simp only [Firm.other_H, Firm.other_L] at hsym ⊢
  rw [hsym]
  ring

private theorem continuousAt_hessCoeff_sne (i j : Firm) :
    ContinuousAt (m.hessCoeff i j) m.sne := by
  have hcoord : ∀ k : Firm, Continuous (fun q : PriceVec ↦ q k) := fun k ↦
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) k
  have hp_pos : (m.sne i) ^ 3 ≠ 0 := pow_ne_zero 3 (m.sne_pos i).ne'
  have hu : ∀ k : Firm, Continuous (fun q : PriceVec ↦ m.utility k q q) := fun k ↦ by
    have heq : (fun q : PriceVec ↦ m.utility k q q) = fun q ↦ m.a k - m.b k * q k := by
      ext q; rw [utility_self]
    rw [heq]
    exact continuous_const.sub (continuous_const.mul (hcoord k))
  have hd : ∀ k : Firm, ContinuousAt (fun q : PriceVec ↦ m.demand k q q) m.sne := by
    intro k
    have hdem : (fun q : PriceVec ↦ m.demand k q q) =
        fun q ↦ Real.exp (m.utility k q q) /
          (1 + Real.exp (m.utility k q q) + Real.exp (m.utility k.other q q)) := by
      ext q
      exact m.demand_def k q q
    rw [hdem]
    have hnum : ContinuousAt (fun q : PriceVec ↦ Real.exp (m.utility k q q)) m.sne :=
      (Real.continuous_exp.comp (hu k)).continuousAt
    have hden : ContinuousAt
        (fun q : PriceVec ↦ 1 + Real.exp (m.utility k q q) +
          Real.exp (m.utility k.other q q)) m.sne :=
      (continuousAt_const.add hnum).add (Real.continuous_exp.comp (hu k.other)).continuousAt
    have hden_k : 1 + Real.exp (m.utility k m.sne m.sne) +
        Real.exp (m.utility k.other m.sne m.sne) ≠ 0 := by positivity
    exact hnum.div hden hden_k
  by_cases hij : i = j
  · subst hij
    have heq : m.hessCoeff i i = fun q ↦
        2 * (m.sne i) / (q i) ^ 3 +
          2 * m.b i * (m.b i + m.c i) * m.demand i q q * (1 - m.demand i q q) +
          (m.b i) ^ 2 * (m.b i + m.c i) * m.demand i q q * (1 - m.demand i q q) *
            (1 - 2 * m.demand i q q) * (m.sne i - q i) -
          (m.b i) ^ 2 * (m.b i.other + m.c i.other) * m.demand i.other q q *
            m.demand i q q * (1 - 2 * m.demand i q q) * (m.sne i.other - q i.other) := by
      ext q
      simp [hessCoeff]
    rw [heq]
    have h1 : ContinuousAt (fun q : PriceVec ↦ 2 * m.sne i / (q i) ^ 3) m.sne :=
      continuousAt_const.div ((hcoord i).pow 3).continuousAt hp_pos
    have h2 : ContinuousAt (fun q : PriceVec ↦
        2 * m.b i * (m.b i + m.c i) * m.demand i q q * (1 - m.demand i q q)) m.sne :=
      (continuousAt_const.mul (hd i)).mul (continuousAt_const.sub (hd i))
    have h3 : ContinuousAt (fun q : PriceVec ↦
        (m.b i) ^ 2 * (m.b i + m.c i) * m.demand i q q * (1 - m.demand i q q) *
          (1 - 2 * m.demand i q q) * (m.sne i - q i)) m.sne :=
      ((((continuousAt_const.mul (hd i)).mul (continuousAt_const.sub (hd i))).mul
        (continuousAt_const.sub (continuousAt_const.mul (hd i)))).mul
        (continuousAt_const.sub (hcoord i).continuousAt))
    have h4 : ContinuousAt (fun q : PriceVec ↦
        (m.b i) ^ 2 * (m.b i.other + m.c i.other) * m.demand i.other q q *
          m.demand i q q * (1 - 2 * m.demand i q q) * (m.sne i.other - q i.other))
          m.sne :=
      ((((continuousAt_const.mul (hd i.other)).mul (hd i)).mul
        (continuousAt_const.sub (continuousAt_const.mul (hd i)))).mul
        (continuousAt_const.sub (hcoord i.other).continuousAt))
    exact ((h1.add h2).add h3).sub h4
  · have heq : m.hessCoeff i j = fun q ↦
        -(m.b .H * (m.b .L + m.c .L) + m.b .L * (m.b .H + m.c .H)) *
          m.demand .H q q * m.demand .L q q -
        m.b .H * m.b .L * (m.b i + m.c i) * m.demand i q q * m.demand i.other q q *
          (1 - 2 * m.demand i q q) * (m.sne i - q i) -
        m.b .H * m.b .L * (m.b i.other + m.c i.other) * m.demand i.other q q * m.demand i q q *
          (1 - 2 * m.demand i.other q q) * (m.sne i.other - q i.other) := by
      ext q
      simp [hessCoeff, hij]
    rw [heq]
    have h1 : ContinuousAt (fun q : PriceVec ↦
        -(m.b .H * (m.b .L + m.c .L) + m.b .L * (m.b .H + m.c .H)) *
          m.demand .H q q * m.demand .L q q) m.sne :=
      (continuousAt_const.mul (hd .H)).mul (hd .L)
    have h2 : ContinuousAt (fun q : PriceVec ↦
        m.b .H * m.b .L * (m.b i + m.c i) * m.demand i q q * m.demand i.other q q *
          (1 - 2 * m.demand i q q) * (m.sne i - q i)) m.sne :=
      ((((continuousAt_const.mul (hd i)).mul (hd i.other)).mul
        (continuousAt_const.sub (continuousAt_const.mul (hd i)))).mul
        (continuousAt_const.sub (hcoord i).continuousAt))
    have h3 : ContinuousAt (fun q : PriceVec ↦
        m.b .H * m.b .L * (m.b i.other + m.c i.other) * m.demand i.other q q * m.demand i q q *
          (1 - 2 * m.demand i.other q q) * (m.sne i.other - q i.other)) m.sne :=
      ((((continuousAt_const.mul (hd i.other)).mul (hd i)).mul
        (continuousAt_const.sub (continuousAt_const.mul (hd i.other)))).mul
        (continuousAt_const.sub (hcoord i.other).continuousAt))
    exact (h1.sub h2).sub h3

/-- Local quadratic coercivity of $\mathcal{H}(\mathbf{p})$ around $\mathbf{p}^{\star\star}$:
there exist $\gamma > 0$ and an open neighborhood $U_\gamma \ni \mathbf{p}^{\star\star}$ such that
$\mathcal{H}(\mathbf{p}) \ge \gamma \|\mathbf{p} - \mathbf{p}^{\star\star}\|_2^2$ for all
$\mathbf{p} \in U_\gamma$. -/
theorem exists_lyapH_quadratic_lowerBound :
    ∃ gamma > 0, ∃ U : Set PriceVec,
      IsOpen U ∧ m.sne ∈ U ∧
        ∀ p ∈ U, gamma * ‖p - m.sne‖ ^ 2 ≤ m.lyapH p := by
  obtain ⟨c0, hc0_pos, hc0⟩ := m.hessian_pos_def_sne
  have hsneH_pos : 0 < m.sne .H := m.sne_pos .H
  have hsneL_pos : 0 < m.sne .L := m.sne_pos .L
  let sMin := min (m.sne .H / 2) (m.sne .L / 2)
  have hsMin_pos : 0 < sMin := lt_min (half_pos hsneH_pos) (half_pos hsneL_pos)
  let Upos : Set PriceVec := {q : PriceVec | sMin < q .H ∧ sMin < q .L}
  have hcont_H : Continuous (fun q : PriceVec ↦ q Firm.H) :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) Firm.H
  have hcont_L : Continuous (fun q : PriceVec ↦ q Firm.L) :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) Firm.L
  have hUpos_open : IsOpen Upos :=
    (isOpen_lt continuous_const hcont_H).inter (isOpen_lt continuous_const hcont_L)
  have hUpos_sne : m.sne ∈ Upos :=
    ⟨lt_of_le_of_lt (min_le_left _ _) (half_lt_self hsneH_pos),
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hsneL_pos)⟩
  have hclose : ∃ r0 > 0, Metric.ball m.sne r0 ⊆ Upos ∧
      ∀ q ∈ Metric.ball m.sne r0,
        |m.hessCoeff .H .H q - m.hessCoeff .H .H m.sne| < c0 / 4 ∧
        |m.hessCoeff .H .L q - m.hessCoeff .H .L m.sne| < c0 / 4 ∧
        |m.hessCoeff .L .L q - m.hessCoeff .L .L m.sne| < c0 / 4 := by
    obtain ⟨r1, hr1_pos, hr1⟩ :=
      (Metric.continuousAt_iff.mp (m.continuousAt_hessCoeff_sne .H .H)) (c0 / 4)
        (by positivity)
    obtain ⟨r2, hr2_pos, hr2⟩ :=
      (Metric.continuousAt_iff.mp (m.continuousAt_hessCoeff_sne .H .L)) (c0 / 4)
        (by positivity)
    obtain ⟨r3, hr3_pos, hr3⟩ :=
      (Metric.continuousAt_iff.mp (m.continuousAt_hessCoeff_sne .L .L)) (c0 / 4)
        (by positivity)
    obtain ⟨r4, hr4_pos, hr4⟩ := Metric.isOpen_iff.mp hUpos_open _ hUpos_sne
    refine ⟨min (min r1 r2) (min r3 r4),
      lt_min (lt_min hr1_pos hr2_pos) (lt_min hr3_pos hr4_pos), ?_, ?_⟩
    · intro q hq
      apply hr4
      rw [Metric.mem_ball] at hq ⊢
      exact hq.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    · intro q hq
      rw [Metric.mem_ball] at hq
      refine ⟨?_, ?_, ?_⟩
      · simpa [Real.dist_eq] using hr1 (hq.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      · simpa [Real.dist_eq] using hr2 (hq.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      · simpa [Real.dist_eq] using hr3 (hq.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨r0, hr0_pos, hr0_pos_sub, hr0_bnd⟩ := hclose
  refine ⟨c0 / 4, by positivity, Metric.ball m.sne r0, Metric.isOpen_ball,
    Metric.mem_ball_self hr0_pos, fun p hp ↦ ?_⟩
  have hquad_on_ball : ∀ q ∈ Metric.ball m.sne r0, ∀ vH vL : ℝ,
      (c0 / 2) * (vH ^ 2 + vL ^ 2) ≤
        m.hessCoeff .H .H q * vH ^ 2 +
          2 * m.hessCoeff .H .L q * vH * vL +
          m.hessCoeff .L .L q * vL ^ 2 := by
    intro q hq vH vL
    obtain ⟨hHH, hHL, hLL⟩ := hr0_bnd q hq
    have hbase := hc0 vH vL
    have hvv : 2 * |vH| * |vL| ≤ vH ^ 2 + vL ^ 2 := by
      nlinarith [sq_nonneg (|vH| - |vL|), sq_abs vH, sq_abs vL]
    have hdiff :
        |(m.hessCoeff .H .H q - m.hessCoeff .H .H m.sne) * vH ^ 2 +
          2 * (m.hessCoeff .H .L q - m.hessCoeff .H .L m.sne) * vH * vL +
          (m.hessCoeff .L .L q - m.hessCoeff .L .L m.sne) * vL ^ 2| ≤
          (c0 / 2) * (vH ^ 2 + vL ^ 2) := by
      have ht1 : |(m.hessCoeff .H .H q - m.hessCoeff .H .H m.sne) * vH ^ 2| ≤
          (c0 / 4) * vH ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg vH)]
        exact mul_le_mul_of_nonneg_right hHH.le (sq_nonneg _)
      have ht2 : |2 * (m.hessCoeff .H .L q - m.hessCoeff .H .L m.sne) *
          vH * vL| ≤ (c0 / 4) * (vH ^ 2 + vL ^ 2) := by
        have heq : |2 * (m.hessCoeff .H .L q - m.hessCoeff .H .L m.sne) *
            vH * vL| =
            |m.hessCoeff .H .L q - m.hessCoeff .H .L m.sne| *
              (2 * |vH| * |vL|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
        rw [heq]
        calc
          |m.hessCoeff .H .L q - m.hessCoeff .H .L m.sne| * (2 * |vH| * |vL|)
              ≤ (c0 / 4) * (2 * |vH| * |vL|) := mul_le_mul_of_nonneg_right hHL.le (by positivity)
          _ ≤ (c0 / 4) * (vH ^ 2 + vL ^ 2) := mul_le_mul_of_nonneg_left hvv (by positivity)
      have ht3 : |(m.hessCoeff .L .L q - m.hessCoeff .L .L m.sne) * vL ^ 2| ≤
          (c0 / 4) * vL ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg vL)]
        exact mul_le_mul_of_nonneg_right hLL.le (sq_nonneg _)
      calc
        |(m.hessCoeff .H .H q - m.hessCoeff .H .H m.sne) * vH ^ 2 +
            2 * (m.hessCoeff .H .L q - m.hessCoeff .H .L m.sne) * vH * vL +
            (m.hessCoeff .L .L q - m.hessCoeff .L .L m.sne) * vL ^ 2|
            ≤ |(m.hessCoeff .H .H q - m.hessCoeff .H .H m.sne) * vH ^ 2 +
                2 * (m.hessCoeff .H .L q - m.hessCoeff .H .L m.sne) * vH * vL| +
              |(m.hessCoeff .L .L q - m.hessCoeff .L .L m.sne) * vL ^ 2| :=
          abs_add_le _ _
        _ ≤ |(m.hessCoeff .H .H q - m.hessCoeff .H .H m.sne) * vH ^ 2| +
              |2 * (m.hessCoeff .H .L q - m.hessCoeff .H .L m.sne) * vH * vL| +
              |(m.hessCoeff .L .L q - m.hessCoeff .L .L m.sne) * vL ^ 2| :=
          add_le_add_left (abs_add_le _ _) _
        _ ≤ (c0 / 4) * vH ^ 2 + (c0 / 4) * (vH ^ 2 + vL ^ 2) + (c0 / 4) * vL ^ 2 :=
          add_le_add (add_le_add ht1 ht2) ht3
        _ = (c0 / 2) * (vH ^ 2 + vL ^ 2) := by ring
    have hlow := (abs_le.mp hdiff).1
    linarith
  let g : ℝ → ℝ := fun s ↦ m.lyapH ((1 - s) • m.sne + s • p)
  let g' : ℝ → ℝ := fun s ↦
    (p .H - m.sne .H) * m.lyapHPartDeriv .H ((1 - s) • m.sne + s • p) +
      (p .L - m.sne .L) * m.lyapHPartDeriv .L ((1 - s) • m.sne + s • p)
  let g'' : ℝ → ℝ := fun s ↦
    m.hessCoeff .H .H ((1 - s) • m.sne + s • p) * (p .H - m.sne .H) ^ 2 +
      2 * m.hessCoeff .H .L ((1 - s) • m.sne + s • p) *
        (p .H - m.sne .H) * (p .L - m.sne .L) +
      m.hessCoeff .L .L ((1 - s) • m.sne + s • p) * (p .L - m.sne .L) ^ 2
  have hseg_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • m.sne + s • p ∈
      Metric.ball m.sne r0 := by
    intro s hs
    have hsub : (1 - s) • m.sne + s • p - m.sne = s • (p - m.sne) := by
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [Metric.mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hs.1]
    have hp_norm : ‖p - m.sne‖ < r0 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    calc
      s * ‖p - m.sne‖ ≤ 1 * ‖p - m.sne‖ :=
        mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ = ‖p - m.sne‖ := one_mul _
      _ < r0 := hp_norm
  have hseg_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      0 < m.sne .H + s * (p .H - m.sne .H) ∧
      0 < m.sne .L + s * (p .L - m.sne .L) := by
    intro s hs
    have hmem := hr0_pos_sub (hseg_ball s hs)
    have hH : ((1 - s) • m.sne + s • p) .H = m.sne .H + s * (p .H - m.sne .H) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hL : ((1 - s) • m.sne + s • p) .L = m.sne .L + s * (p .L - m.sne .L) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = m.lyapH p := by simp [g]
  have hg'0 : g' 0 = 0 := by
    simp [g', m.lyapHPartDeriv_sne .H, m.lyapHPartDeriv_sne .L]
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs ↦
    m.hasDerivAt_lyapH_line p s (hseg_pos s hs).1 (hseg_pos s hs).2
  have hg'_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' s) s := fun s hs ↦
    m.hasDerivAt_lyapH_second_line p s (hseg_pos s hs).1 (hseg_pos s hs).2
  have hF_cont : ContinuousOn g (Set.Icc 0 1) := fun s hs ↦
    (hg_deriv s hs).continuousAt.continuousWithinAt
  have hG_cont : ContinuousOn (fun s : ℝ ↦ s ^ 2 / 2) (Set.Icc 0 1) := by fun_prop
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' zero_lt_one
    hF_cont (fun s hs ↦ hg_deriv s (Set.Ioo_subset_Icc_self hs))
    (fun s : ℝ ↦ s ^ 2 / 2) (fun s : ℝ ↦ s) hG_cont
    (fun s _ ↦ by
      have hsq : HasDerivAt (fun x : ℝ ↦ x * x) (1 * s + s * 1) s :=
        (hasDerivAt_id s).mul (hasDerivAt_id s)
      convert hsq.div_const 2 using 1
      · ext x
        simp [sq]
      · ring)
  have hξ_pos : 0 < ξ := hξ_mem.1
  have hξ_Icc : Set.Icc (0 : ℝ) ξ ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right hξ_mem.2.le
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope g' g'' hξ_pos
    (fun s hs ↦ (hg'_deriv s (hξ_Icc hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hg'_deriv s (hξ_Icc (Set.Ioo_subset_Icc_self hs)))
  have hη_Icc : η ∈ Set.Icc (0 : ℝ) 1 := hξ_Icc (Set.Ioo_subset_Icc_self hη_mem)
  have hη_ball : (1 - η) • m.sne + η • p ∈ Metric.ball m.sne r0 := hseg_ball η hη_Icc
  have h_quad := hquad_on_ball ((1 - η) • m.sne + η • p) hη_ball
    (p .H - m.sne .H) (p .L - m.sne .L)
  have h_norm_sq : (p .H - m.sne .H) ^ 2 + (p .L - m.sne .L) ^ 2 =
      ‖p - m.sne‖ ^ 2 := (priceVec_sub_norm_sq p m.sne).symm
  have h_g''_eq : (c0 / 2) * ‖p - m.sne‖ ^ 2 ≤ g'' η := by
    rw [← h_norm_sq]
    exact h_quad
  rw [hg1, hg0, sub_zero] at hξ_eq
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, one_pow] at hξ_eq
  rw [hg'0, sub_zero, sub_zero] at hη_eq
  have hg'_val : g' ξ = g'' η * ξ := ((eq_div_iff hξ_pos.ne').mp hη_eq).symm
  rw [hg'_val] at hξ_eq
  have hlyap_eq : m.lyapH p = g'' η / 2 := by
    have hmul_eq : m.lyapH p * ξ = (g'' η / 2) * ξ := by linarith
    exact mul_right_cancel₀ hξ_pos.ne' hmul_eq
  rw [hlyap_eq]
  linarith

end LemmaHessian

end DuopolyMarket

end Papers.arxiv_2305_17567
