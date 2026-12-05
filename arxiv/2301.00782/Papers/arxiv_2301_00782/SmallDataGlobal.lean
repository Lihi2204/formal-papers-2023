module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Maria I. Delova, "On
   Multidimensional Axisymmetric Oscillations of a Collisional Cold Plasma", arXiv:2301.00782,
   https://arxiv.org/abs/2301.00782. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00782.Defs
public import Papers.arxiv_2301_00782.EulerianPDE

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Small-Data Global Smoothness and Exponential Decay (Theorem 1)

Formalization of Section 3 and Theorem 1 of Olga S. Rozanova and Maria I. Delova,
*On Radially Symmetric Oscillations of a Collisional Cold Plasma* (`arXiv:2301.00782`).

## Main declarations

* **Radial $C^1$ perturbation norm bounds (`\eqref{GFuv0}`)**:
  `euclidDiv_radialField_sub_of_ne`, `euclidDiv_radialField_sub_zero`,
  `euclidDiv_radialField_sub_eq`, `c1RadialDensity`, `abs_le_of_fderiv_radialField_le`,
  `abs_mul_deriv_le_of_fderiv_radialField_le`, `norm_fderiv_radialField_le`,
  `radial_c1_perturb_bound`.
* **Quantitative 4D Lyapunov contraction (`\eqref{FG4}`, `\eqref{uv}`, `\eqref{GFexp1}`)**:
  `oscFreq`, `rotLyapunovW`, `lyapunovCubicRemainder`, `hasDerivWithinAt_rotLyapunovW`,
  `rotLyapunovW_le`, `sum_sq_le_rotLyapunovW`, `abs_lyapunovCubicRemainder_le`,
  `smallData_fourVar_decay`.
* **Global ODE existence and Theorem 1 (`\label{T1}`, `\eqref{T1CD}`, `\eqref{T1ass}`,
  `\eqref{EP}`)**:
  `exists_global_fourVar_sol`, `theorem1_smallData_global`, `theorem1_smallData_eulerPoisson`.

## Source correspondence

- `Radial_EP_friction_corr3.tex`, Section 1 (`\label{T1}`,
  `\eqref{T1CD}`, `\eqref{T1ass}`) and Section 3 (`\eqref{GFuv0}`, `\eqref{GFexp1}`).

## Formalization Notes

- None.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2301_00782

/-! ### 1. Radial $C^1$ Perturbation Norm Bounds (`\eqref{GFuv0}`) -/

section RadialC1Norm

private noncomputable def unitVec {d : ℕ} (hd : 1 ≤ d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, hd⟩ 1

private lemma norm_unitVec {d : ℕ} (hd : 1 ≤ d) : ‖unitVec hd‖ = 1 := by
  simp [unitVec]

/-- Spatial $C^1$ density `‖V₀(x)‖ + ‖DV₀(x)‖ + ‖E₀(x)‖ + ‖DE₀(x)‖` of a radial pair
`(F₀, G₀)` on `EuclideanSpace ℝ (Fin d)` (`\eqref{T1CD}`). -/
noncomputable def c1RadialDensity (d : ℕ) (F₀ G₀ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖radialField F₀ x‖ + ‖fderiv ℝ (radialField F₀) x‖ +
    ‖radialField G₀ x‖ + ‖fderiv ℝ (radialField G₀) x‖

theorem c1RadialDensity_def (d : ℕ) (F₀ G₀ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    c1RadialDensity d F₀ G₀ x =
      ‖radialField F₀ x‖ + ‖fderiv ℝ (radialField F₀) x‖ +
        ‖radialField G₀ x‖ + ‖fderiv ℝ (radialField G₀) x‖ := rfl

/-- At `x ≠ 0`, `div(H(‖x‖) x) - d H(‖x‖) = ‖x‖ H'(‖x‖)` (`\eqref{uvdef}`, `\eqref{GFuv0}`). -/
theorem euclidDiv_radialField_sub_of_ne {d : ℕ} {H : ℝ → ℝ} {H' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hH : HasDerivAt H H' ‖x‖) :
    euclidDiv (radialField H) x - (d : ℝ) * H ‖x‖ = ‖x‖ * H' := by
  rw [euclidDiv_radialField_of_ne hx hH]
  ring

/-- At `x = 0`, `div(H(‖x‖) x) - d H(0) = 0` (`\eqref{GFuv0}`). -/
theorem euclidDiv_radialField_sub_zero {d : ℕ} {H : ℝ → ℝ} (hH : ContinuousAt H 0) :
    euclidDiv (radialField (d := d) H) 0 - (d : ℝ) * H 0 = 0 := by
  rw [euclidDiv_radialField_zero hH, sub_self]

/-- Unified identity `div(H(‖x‖) x) - d H(‖x‖) = ‖x‖ H'(‖x‖)` for all `x` (`\eqref{GFuv0}`). -/
theorem euclidDiv_radialField_sub_eq {d : ℕ} {H H' : ℝ → ℝ}
    (hH₀ : ContinuousAt H 0) (hH : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt H (H' r) (Ici 0) r)
    {x : EuclideanSpace ℝ (Fin d)} :
    euclidDiv (radialField H) x - (d : ℝ) * H ‖x‖ = ‖x‖ * H' ‖x‖ := by
  by_cases hx : x = 0
  · subst hx
    rw [norm_zero, zero_mul]
    exact euclidDiv_radialField_sub_zero hH₀
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    exact euclidDiv_radialField_sub_of_ne hx ((hH ‖x‖ hpos.le).hasDerivAt (Ici_mem_nhds hpos))

private lemma differentiable_radialField {d : ℕ} {H H' : ℝ → ℝ}
    (hH₀ : ContinuousAt H 0) (hH : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt H (H' r) (Ici 0) r) :
    Differentiable ℝ (radialField (d := d) H) := by
  intro x
  by_cases hx : x = 0
  · subst hx
    exact (hasFDerivAt_radialField_zero hH₀).differentiableAt
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hd := (hH ‖x‖ hpos.le).hasDerivAt (Ici_mem_nhds hpos)
    exact (hasFDerivAt_radialField_of_ne hx hd).differentiableAt

/-- Uniform bound on `|H r|` across `r ≥ 0` from a bound on `‖fderiv ℝ (radialField H) x‖`. -/
theorem abs_le_of_fderiv_radialField_le {d : ℕ} (hd : 1 ≤ d) {H H' : ℝ → ℝ} {M : ℝ}
    (hH₀ : ContinuousAt H 0) (hH : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt H (H' r) (Ici 0) r)
    (hM : ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (radialField H) x‖ ≤ M)
    {r : ℝ} (hr : 0 ≤ r) :
    |H r| ≤ M := by
  have he : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨unitVec hd, 0, fun h ↦ by simpa [norm_unitVec hd] using congrArg norm h⟩⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have h0 := hM 0
    rw [(hasFDerivAt_radialField_zero hH₀).fderiv, norm_smul, Real.norm_eq_abs,
      ContinuousLinearMap.norm_id, mul_one] at h0
    exact h0
  · let x : EuclideanSpace ℝ (Fin d) := r • unitVec hd
    have hnx : ‖x‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr, norm_unitVec hd, mul_one]
    have hdiff := differentiable_radialField (d := d) hH₀ hH
    have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hdiff.differentiableAt) (fun y _ ↦ hM y) (mem_univ 0) (mem_univ x)
    rw [radialField_zero, sub_zero, sub_zero, radialField_apply, norm_smul,
      Real.norm_eq_abs, hnx] at hmvt
    exact le_of_mul_le_mul_right hmvt hr_pos

/-- Uniform bound on `|r * H' r|` across `r ≥ 0` from a bound on `‖fderiv ℝ (radialField H) x‖`. -/
theorem abs_mul_deriv_le_of_fderiv_radialField_le {d : ℕ} (hd : 1 ≤ d) {H H' : ℝ → ℝ} {M : ℝ}
    (hH₀ : ContinuousAt H 0) (hH : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt H (H' r) (Ici 0) r)
    (hM : ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (radialField H) x‖ ≤ M)
    {r : ℝ} (hr : 0 ≤ r) :
    |r * H' r| ≤ 2 * M := by
  have hHr : |H r| ≤ M := abs_le_of_fderiv_radialField_le hd hH₀ hH hM hr
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [zero_mul, abs_zero]
    linarith [abs_nonneg (H 0)]
  · let x : EuclideanSpace ℝ (Fin d) := r • unitVec hd
    have hnx : ‖x‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr, norm_unitVec hd, mul_one]
    have hx : x ≠ 0 := norm_ne_zero_iff.mp (hnx ▸ hr_pos.ne')
    have hderiv : HasDerivAt H (H' ‖x‖) ‖x‖ := by
      rw [hnx]
      exact (hH r hr).hasDerivAt (Ici_mem_nhds hr_pos)
    have hval : fderiv ℝ (radialField H) x x = (H r + r * H' r) • x := by
      rw [(hasFDerivAt_radialField_of_ne hx hderiv).fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        innerSL_apply_apply, real_inner_self_eq_norm_sq, hnx, smul_smul, ← add_smul]
      congr 1
      field_simp [hr_pos.ne']
    have hop : ‖fderiv ℝ (radialField H) x x‖ ≤ ‖fderiv ℝ (radialField H) x‖ * ‖x‖ :=
      ContinuousLinearMap.le_opNorm _ _
    rw [hval, norm_smul, Real.norm_eq_abs, hnx] at hop
    have hsum : |H r + r * H' r| ≤ M := (le_of_mul_le_mul_right hop hr_pos).trans (hM x)
    have htri : |r * H' r| ≤ |H r + r * H' r| + |H r| := by
      calc |r * H' r| = |(H r + r * H' r) - H r| := by ring_nf
        _ ≤ |H r + r * H' r| + |H r| := abs_sub _ _
    linarith

/-- Pointwise upper bound `‖Df(x)‖ ≤ |H(‖x‖)| + |‖x‖ H'(‖x‖)|` for radial vector fields. -/
theorem norm_fderiv_radialField_le {d : ℕ} {H H' : ℝ → ℝ}
    (hH₀ : ContinuousAt H 0) (hH : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt H (H' r) (Ici 0) r)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (radialField H) x‖ ≤ |H ‖x‖| + |‖x‖ * H' ‖x‖| := by
  by_cases hx : x = 0
  · subst hx
    rw [(hasFDerivAt_radialField_zero hH₀).fderiv, norm_smul, Real.norm_eq_abs]
    simp only [norm_zero, zero_mul, abs_zero, add_zero]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hderiv := (hH ‖x‖ hpos.le).hasDerivAt (Ici_mem_nhds hpos)
    rw [(hasFDerivAt_radialField_of_ne hx hderiv).fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
    · rw [norm_smul, Real.norm_eq_abs]
      have hcomp : ‖(ContinuousLinearMap.toSpanSingleton ℝ x).comp (innerSL ℝ x)‖ ≤
          ‖x‖ * ‖x‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simp)
      refine (mul_le_mul_of_nonneg_left hcomp (abs_nonneg _)).trans_eq ?_
      rw [abs_mul, abs_inv, abs_of_pos hpos, mul_comm]
      calc ‖x‖ * ‖x‖ * (|H' ‖x‖| * ‖x‖⁻¹)
          = ‖x‖ * |H' ‖x‖| * (‖x‖ * ‖x‖⁻¹) := by ring
        _ = ‖x‖ * |H' ‖x‖| * 1 := by rw [mul_inv_cancel₀ hpos.ne']
        _ = ‖x‖ * |H' ‖x‖| := mul_one _
        _ = |‖x‖ * H' ‖x‖| := by rw [abs_mul, abs_of_pos hpos]

/-- Uniform radial perturbation bound (`\eqref{GFuv0}`): smallness of the spatial $C^1$ norm
controls `(F₀ r, G₀ r, u₀ r, v₀ r)` uniformly across all `r ≥ 0` with explicit constants. -/
theorem radial_c1_perturb_bound {d : ℕ} (hd : 1 ≤ d) {F₀ G₀ F₀' G₀' : ℝ → ℝ} {δ : ℝ}
    (hF₀_cont : ContinuousAt F₀ 0) (hG₀_cont : ContinuousAt G₀ 0)
    (hF₀_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r)
    (hG₀_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hbdd : BddAbove (Set.range (c1RadialDensity d F₀ G₀)))
    (hsmall : sSup (Set.range (c1RadialDensity d F₀ G₀)) ≤ δ)
    {r : ℝ} (hr : 0 ≤ r) :
    |F₀ r| ≤ δ ∧ |G₀ r| ≤ δ ∧ |r * F₀' r| ≤ 2 * δ ∧ |r * G₀' r| ≤ 2 * δ ∧
      F₀ r ^ 2 + G₀ r ^ 2 + (r * F₀' r) ^ 2 + (r * G₀' r) ^ 2 ≤ 10 * δ ^ 2 := by
  have hDF : ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (radialField F₀) x‖ ≤ δ := by
    intro x
    have hx := (le_csSup hbdd (mem_range_self x)).trans hsmall
    rw [c1RadialDensity_def] at hx
    linarith [norm_nonneg (radialField F₀ x), norm_nonneg (radialField G₀ x),
      norm_nonneg (fderiv ℝ (radialField G₀) x)]
  have hDG : ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (radialField G₀) x‖ ≤ δ := by
    intro x
    have hx := (le_csSup hbdd (mem_range_self x)).trans hsmall
    rw [c1RadialDensity_def] at hx
    linarith [norm_nonneg (radialField F₀ x), norm_nonneg (fderiv ℝ (radialField F₀) x),
      norm_nonneg (radialField G₀ x)]
  have h1 := abs_le_of_fderiv_radialField_le hd hF₀_cont hF₀_deriv hDF hr
  have h2 := abs_le_of_fderiv_radialField_le hd hG₀_cont hG₀_deriv hDG hr
  have h3 := abs_mul_deriv_le_of_fderiv_radialField_le hd hF₀_cont hF₀_deriv hDF hr
  have h4 := abs_mul_deriv_le_of_fderiv_radialField_le hd hG₀_cont hG₀_deriv hDG hr
  refine ⟨h1, h2, h3, h4, ?_⟩
  have h1' : F₀ r ^ 2 ≤ δ ^ 2 := by nlinarith [abs_nonneg (F₀ r), sq_abs (F₀ r)]
  have h2' : G₀ r ^ 2 ≤ δ ^ 2 := by nlinarith [abs_nonneg (G₀ r), sq_abs (G₀ r)]
  have h3' : (r * F₀' r) ^ 2 ≤ (2 * δ) ^ 2 := by
    nlinarith [abs_nonneg (r * F₀' r), sq_abs (r * F₀' r)]
  have h4' : (r * G₀' r) ^ 2 ≤ (2 * δ) ^ 2 := by
    nlinarith [abs_nonneg (r * G₀' r), sq_abs (r * G₀' r)]
  linarith

end RadialC1Norm

/-! ### 2. Quantitative 4D Lyapunov Contraction (`\eqref{FG4}`, `\eqref{uv}`, `\eqref{GFexp1}`) -/

section FourVarLyapunov

/-- Damped oscillation frequency `ω = √(4 - ν^2) / 2` in the underdamped regime `0 < ν < 2`. -/
noncomputable def oscFreq (ν : ℝ) : ℝ :=
  Real.sqrt (4 - ν ^ 2) / 2

theorem oscFreq_def (ν : ℝ) : oscFreq ν = Real.sqrt (4 - ν ^ 2) / 2 := rfl

lemma oscFreq_pos {ν : ℝ} (hν₀ : 0 < ν) (hν₂ : ν < 2) : 0 < oscFreq ν := by
  have h4 : 0 < 4 - ν ^ 2 := by nlinarith only [hν₀, hν₂]
  exact div_pos (Real.sqrt_pos.mpr h4) two_pos

lemma oscFreq_le_one {ν : ℝ} : oscFreq ν ≤ 1 := by
  have hsq : Real.sqrt (4 - ν ^ 2) ≤ 2 := by
    calc Real.sqrt (4 - ν ^ 2) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  unfold oscFreq
  linarith

lemma oscFreq_sq {ν : ℝ} (hν₀ : 0 < ν) (hν₂ : ν < 2) : oscFreq ν ^ 2 = 1 - ν ^ 2 / 4 := by
  unfold oscFreq
  rw [div_pow, Real.sq_sqrt (by nlinarith)]
  ring

/-- Rotated 4D quadratic Lyapunov function
`W = (F + (ν/2) G)^2 + (ω G)^2 + (u + (ν/2) v)^2 + (ω v)^2`
diagonalizing the linear part of `\eqref{FG4}`–`\eqref{uv}` for `0 < ν < 2`. -/
noncomputable def rotLyapunovW (ν F G u v : ℝ) : ℝ :=
  (F + (ν / 2) * G) ^ 2 + (oscFreq ν * G) ^ 2 +
    (u + (ν / 2) * v) ^ 2 + (oscFreq ν * v) ^ 2

theorem rotLyapunovW_def (ν F G u v : ℝ) :
    rotLyapunovW ν F G u v =
      (F + (ν / 2) * G) ^ 2 + (oscFreq ν * G) ^ 2 +
        (u + (ν / 2) * v) ^ 2 + (oscFreq ν * v) ^ 2 := rfl

lemma rotLyapunovW_nonneg (ν F G u v : ℝ) : 0 ≤ rotLyapunovW ν F G u v := by
  unfold rotLyapunovW
  positivity

/-- Cubic remainder in `(d/dt) W(F, G, u, v) = -ν W + cubicRemainder` along
`\eqref{FG4}`–`\eqref{uv}`. -/
noncomputable def lyapunovCubicRemainder (d : ℕ) (ν F G u v : ℝ) : ℝ :=
  2 * (F + (ν / 2) * G) * (-F ^ 2 + (ν / 2) * (-(d : ℝ) * F * G)) +
    2 * (oscFreq ν * G) * (oscFreq ν * (-(d : ℝ) * F * G)) +
    2 * (u + (ν / 2) * v) *
      (-u ^ 2 - 2 * u * F + (ν / 2) * (-u * v - (d : ℝ) * G * u - (d : ℝ) * F * v)) +
    2 * (oscFreq ν * v) * (oscFreq ν * (-u * v - (d : ℝ) * G * u - (d : ℝ) * F * v))

private lemma hasDerivWithinAt_sq {f : ℝ → ℝ} {f' : ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun x ↦ f x ^ 2) (2 * f t * f') s t := by
  have h := hf.fun_mul hf
  simp only [← sq] at h
  exact h.congr_deriv (by ring)

/-- Exact derivative identity for `W(t)` along `\eqref{FG4}` and `\eqref{uv}` when `0 < ν < 2`. -/
theorem hasDerivWithinAt_rotLyapunovW {d : ℕ} {ν : ℝ} (hν₀ : 0 < ν) (hν₂ : ν < 2)
    {F G u v : ℝ → ℝ} {J : Set ℝ}
    (hFG : IsCharacteristicFG d ν F G J) (huv : IsPerturbedDivODE d ν F G u v J)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ rotLyapunovW ν (F s) (G s) (u s) (v s))
      (-ν * rotLyapunovW ν (F t) (G t) (u t) (v t) +
        lyapunovCubicRemainder d ν (F t) (G t) (u t) (v t)) J t := by
  obtain ⟨hFt, hGt⟩ := hFG t ht
  obtain ⟨hut, hvt⟩ := huv t ht
  have h1 := hasDerivWithinAt_sq (hFt.fun_add (hGt.const_mul (ν / 2)))
  have h2 := hasDerivWithinAt_sq (hGt.const_mul (oscFreq ν))
  have h3 := hasDerivWithinAt_sq (hut.fun_add (hvt.const_mul (ν / 2)))
  have h4 := hasDerivWithinAt_sq (hvt.const_mul (oscFreq ν))
  unfold rotLyapunovW lyapunovCubicRemainder
  refine (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv ?_
  have hω := oscFreq_sq hν₀ hν₂
  ring_nf
  rw [hω]
  ring

/-- Upper quadratic equivalence `W ≤ 2 (F^2 + G^2 + u^2 + v^2)` for `0 < ν < 2`. -/
theorem rotLyapunovW_le {ν : ℝ} (hν₀ : 0 < ν) (hν₂ : ν < 2) (F G u v : ℝ) :
    rotLyapunovW ν F G u v ≤ 2 * (F ^ 2 + G ^ 2 + u ^ 2 + v ^ 2) := by
  unfold rotLyapunovW
  have hω := oscFreq_sq hν₀ hν₂
  have hpair : ∀ x y : ℝ, (x + ν / 2 * y) ^ 2 + (oscFreq ν * y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    intro x y
    have hid : (x + ν / 2 * y) ^ 2 + (oscFreq ν * y) ^ 2 = x ^ 2 + ν * x * y + y ^ 2 := by
      calc (x + ν / 2 * y) ^ 2 + (oscFreq ν * y) ^ 2
          = x ^ 2 + ν * x * y + (ν ^ 2 / 4 + oscFreq ν ^ 2) * y ^ 2 := by ring
        _ = x ^ 2 + ν * x * y + y ^ 2 := by rw [hω]; ring
    rw [hid]
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  linarith [hpair F G, hpair u v]

/-- Lower quadratic equivalence `F^2 + G^2 + u^2 + v^2 ≤ (12 / (4 - ν^2)) W` for `0 < ν < 2`. -/
theorem sum_sq_le_rotLyapunovW {ν : ℝ} (hν₀ : 0 < ν) (hν₂ : ν < 2) (F G u v : ℝ) :
    F ^ 2 + G ^ 2 + u ^ 2 + v ^ 2 ≤ (12 / (4 - ν ^ 2)) * rotLyapunovW ν F G u v := by
  have h4 : 0 < 4 - ν ^ 2 := by nlinarith
  have hω := oscFreq_sq hν₀ hν₂
  have hpair : ∀ x y : ℝ,
      x ^ 2 + y ^ 2 ≤ (12 / (4 - ν ^ 2)) * ((x + ν / 2 * y) ^ 2 + (oscFreq ν * y) ^ 2) := by
    intro x y
    rw [div_mul_eq_mul_div, le_div_iff₀ h4]
    have hid : 12 * ((x + ν / 2 * y) ^ 2 + (oscFreq ν * y) ^ 2) - (4 - ν ^ 2) * (x ^ 2 + y ^ 2) =
        6 * ν * (x + y) ^ 2 + (2 - ν) * (4 - ν) * (x ^ 2 + y ^ 2) := by
      calc 12 * ((x + ν / 2 * y) ^ 2 + (oscFreq ν * y) ^ 2) - (4 - ν ^ 2) * (x ^ 2 + y ^ 2)
          = 12 * (x ^ 2 + ν * x * y + (ν ^ 2 / 4 + oscFreq ν ^ 2) * y ^ 2) -
              (4 - ν ^ 2) * (x ^ 2 + y ^ 2) := by ring
        _ = 12 * (x ^ 2 + ν * x * y + y ^ 2) - (4 - ν ^ 2) * (x ^ 2 + y ^ 2) := by rw [hω]; ring
        _ = 6 * ν * (x + y) ^ 2 + (2 - ν) * (4 - ν) * (x ^ 2 + y ^ 2) := by ring
    have hpos : 0 ≤ 6 * ν * (x + y) ^ 2 + (2 - ν) * (4 - ν) * (x ^ 2 + y ^ 2) := by
      nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    linarith
  unfold rotLyapunovW
  linarith [hpair F G, hpair u v]

/-- Cubic remainder bound `|cubicRemainder| ≤ (22 + 18 d) √N N` where
`N = F^2 + G^2 + u^2 + v^2`. -/
theorem abs_lyapunovCubicRemainder_le (d : ℕ) {ν : ℝ} (hν₀ : 0 < ν) (hν₂ : ν < 2)
    (F G u v : ℝ) :
    |lyapunovCubicRemainder d ν F G u v| ≤
      (22 + 18 * (d : ℝ)) * Real.sqrt (F ^ 2 + G ^ 2 + u ^ 2 + v ^ 2) *
        (F ^ 2 + G ^ 2 + u ^ 2 + v ^ 2) := by
  set N := F ^ 2 + G ^ 2 + u ^ 2 + v ^ 2
  have hN : 0 ≤ N := by positivity
  set s := Real.sqrt N
  have hs : 0 ≤ s := Real.sqrt_nonneg N
  have hss : s * s = N := Real.mul_self_sqrt hN
  have hF : |F| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg G, sq_nonneg u, sq_nonneg v])
  have hG : |G| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg F, sq_nonneg u, sq_nonneg v])
  have hu : |u| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg F, sq_nonneg G, sq_nonneg v])
  have hv : |v| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg F, sq_nonneg G, sq_nonneg u])
  have hprod : ∀ a b : ℝ, |a| ≤ s → |b| ≤ s → |a * b| ≤ N := fun a b ha hb ↦ by
    rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg b) hs).trans_eq hss
  have hν_half : |ν / 2| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hω_abs : |oscFreq ν| ≤ 1 := by
    rw [abs_of_pos (oscFreq_pos hν₀ hν₂)]; exact oscFreq_le_one
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hA1 : |F + ν / 2 * G| ≤ 2 * s := by
    have := abs_add_le F (ν / 2 * G); rw [abs_mul] at this; nlinarith [abs_nonneg G]
  have hB1 : |-F ^ 2 + ν / 2 * (-(d : ℝ) * F * G)| ≤ (1 + (d : ℝ)) * N := by
    have hF2 : |-F ^ 2| ≤ N := by simpa [sq] using hprod F F hF hF
    have hdFG : |-(d : ℝ) * F * G| ≤ (d : ℝ) * N := by
      have : |-(d : ℝ) * F * G| = (d : ℝ) * |F * G| := by
        rw [show -(d : ℝ) * F * G = -((d : ℝ) * (F * G)) by ring, abs_neg, abs_mul,
          abs_of_nonneg hd_nn]
      rw [this]; exact mul_le_mul_of_nonneg_left (hprod F G hF hG) hd_nn
    have := abs_add_le (-F ^ 2) (ν / 2 * (-(d : ℝ) * F * G)); rw [abs_mul] at this
    nlinarith [abs_nonneg (-(d : ℝ) * F * G)]
  have hA2 : |oscFreq ν * G| ≤ s := by rw [abs_mul]; nlinarith [abs_nonneg G]
  have hB2 : |oscFreq ν * (-(d : ℝ) * F * G)| ≤ (d : ℝ) * N := by
    have hdFG : |-(d : ℝ) * F * G| ≤ (d : ℝ) * N := by
      have : |-(d : ℝ) * F * G| = (d : ℝ) * |F * G| := by
        rw [show -(d : ℝ) * F * G = -((d : ℝ) * (F * G)) by ring, abs_neg, abs_mul,
          abs_of_nonneg hd_nn]
      rw [this]; exact mul_le_mul_of_nonneg_left (hprod F G hF hG) hd_nn
    rw [abs_mul]; nlinarith [abs_nonneg (-(d : ℝ) * F * G)]
  have hA3 : |u + ν / 2 * v| ≤ 2 * s := by
    have := abs_add_le u (ν / 2 * v); rw [abs_mul] at this; nlinarith [abs_nonneg v]
  have hRv : |-u * v - (d : ℝ) * G * u - (d : ℝ) * F * v| ≤ (1 + 2 * (d : ℝ)) * N := by
    have huv_le : |-u * v| ≤ N := by simpa using hprod u v hu hv
    have hdGu : |(d : ℝ) * G * u| ≤ (d : ℝ) * N := by
      rw [mul_assoc, abs_mul, abs_of_nonneg hd_nn]
      exact mul_le_mul_of_nonneg_left (hprod G u hG hu) hd_nn
    have hdFv : |(d : ℝ) * F * v| ≤ (d : ℝ) * N := by
      rw [mul_assoc, abs_mul, abs_of_nonneg hd_nn]
      exact mul_le_mul_of_nonneg_left (hprod F v hF hv) hd_nn
    have := abs_sub (-u * v - (d : ℝ) * G * u) ((d : ℝ) * F * v)
    have := abs_sub (-u * v) ((d : ℝ) * G * u)
    linarith
  have hB3 : |-u ^ 2 - 2 * u * F + ν / 2 * (-u * v - (d : ℝ) * G * u - (d : ℝ) * F * v)| ≤
      (4 + 2 * (d : ℝ)) * N := by
    have hu2 : |-u ^ 2| ≤ N := by simpa [sq] using hprod u u hu hu
    have huF : |2 * u * F| ≤ 2 * N := by
      rw [mul_assoc, abs_mul, abs_of_pos two_pos]; linarith [hprod u F hu hF]
    have h1 := abs_add_le (-u ^ 2 - 2 * u * F)
      (ν / 2 * (-u * v - (d : ℝ) * G * u - (d : ℝ) * F * v))
    have h2 := abs_sub (-u ^ 2) (2 * u * F)
    rw [abs_mul] at h1
    nlinarith [abs_nonneg (-u * v - (d : ℝ) * G * u - (d : ℝ) * F * v)]
  have hA4 : |oscFreq ν * v| ≤ s := by rw [abs_mul]; nlinarith [abs_nonneg v]
  have hB4 : |oscFreq ν * (-u * v - (d : ℝ) * G * u - (d : ℝ) * F * v)| ≤
      (1 + 2 * (d : ℝ)) * N := by
    rw [abs_mul]; nlinarith [abs_nonneg (-u * v - (d : ℝ) * G * u - (d : ℝ) * F * v)]
  have hmul_le : ∀ a b A B : ℝ, |a| ≤ A → |b| ≤ B → |2 * a * b| ≤ 2 * A * B := by
    intro a b A B ha hb
    rw [mul_assoc, abs_mul, abs_of_pos two_pos, abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg b]
  unfold lyapunovCubicRemainder
  have hT1 := hmul_le _ _ _ _ hA1 hB1
  have hT2 := hmul_le _ _ _ _ hA2 hB2
  have hT3 := hmul_le _ _ _ _ hA3 hB3
  have hT4 := hmul_le _ _ _ _ hA4 hB4
  set T1 := 2 * (F + ν / 2 * G) * (-F ^ 2 + ν / 2 * (-(d : ℝ) * F * G))
  set T2 := 2 * (oscFreq ν * G) * (oscFreq ν * (-(d : ℝ) * F * G))
  set T3 := 2 * (u + ν / 2 * v) *
    (-u ^ 2 - 2 * u * F + ν / 2 * (-u * v - (d : ℝ) * G * u - (d : ℝ) * F * v))
  set T4 := 2 * (oscFreq ν * v) * (oscFreq ν * (-u * v - (d : ℝ) * G * u - (d : ℝ) * F * v))
  have ha1 := abs_add_le (T1 + T2 + T3) T4
  have ha2 := abs_add_le (T1 + T2) T3
  have ha3 := abs_add_le T1 T2
  linarith

private lemma deriv_nonpos_step {d : ℕ} {ν : ℝ} (hν₀ : 0 < ν) (hν₂ : ν < 2)
    {F G u v : ℝ} (hN : Real.sqrt (F ^ 2 + G ^ 2 + u ^ 2 + v ^ 2) ≤
      ν / (2 * ((22 + 18 * (d : ℝ)) * (12 / (4 - ν ^ 2))))) :
    -ν * rotLyapunovW ν F G u v + lyapunovCubicRemainder d ν F G u v ≤
      -(ν / 2) * rotLyapunovW ν F G u v := by
  set cInv := 12 / (4 - ν ^ 2)
  set kCubic := (22 + 18 * (d : ℝ)) * cInv
  set Nt := F ^ 2 + G ^ 2 + u ^ 2 + v ^ 2
  have hcInv : 0 < cInv := div_pos (by norm_num) (by nlinarith)
  have hkCubic : 0 < kCubic := by positivity
  have hrem := abs_lyapunovCubicRemainder_le d hν₀ hν₂ F G u v
  have hrem_W : |lyapunovCubicRemainder d ν F G u v| ≤ (ν / 2) * rotLyapunovW ν F G u v := by
    calc |lyapunovCubicRemainder d ν F G u v|
        ≤ (22 + 18 * (d : ℝ)) * Real.sqrt Nt * Nt := hrem
      _ ≤ (22 + 18 * (d : ℝ)) * Real.sqrt Nt * (cInv * rotLyapunovW ν F G u v) :=
          mul_le_mul_of_nonneg_left (sum_sq_le_rotLyapunovW hν₀ hν₂ F G u v) (by positivity)
      _ = kCubic * Real.sqrt Nt * rotLyapunovW ν F G u v := by dsimp [kCubic]; ring
      _ ≤ (kCubic * (ν / (2 * kCubic))) * rotLyapunovW ν F G u v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hkCubic.le)
            (rotLyapunovW_nonneg ν F G u v)
      _ = (ν / 2) * rotLyapunovW ν F G u v := by field_simp [hkCubic.ne']
  linarith [le_abs_self (lyapunovCubicRemainder d ν F G u v)]

private lemma liminf_slope_right_lt_of_hasDerivWithinAt {W W' : ℝ → ℝ} {x r : ℝ}
    (hW : HasDerivWithinAt W (W' x) (Ici 0) x) (hx : 0 ≤ x) (hr : W' x < r) :
    ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (W z - W x) < r := by
  have hsub : HasDerivWithinAt W (W' x) (Ioi x) x :=
    hW.mono (fun z hz ↦ le_trans hx (le_of_lt hz))
  have htend := hasDerivWithinAt_iff_tendsto_slope.mp hsub
  rw [Set.sdiff_singleton_eq_self (lt_irrefl x)] at htend
  exact (htend.eventually (gt_mem_nhds hr)).frequently

private lemma lyapunov_bootstrap_decay {W W' : ℝ → ℝ} {ν B : ℝ}
    (hν₀ : 0 < ν) (hW_cont : ContinuousOn W (Ici 0))
    (hW_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' t) (Ici 0) t)
    (hW0_nn : 0 ≤ W 0) (hW0 : W 0 < B)
    (hstep : ∀ t ∈ Ici (0 : ℝ), W t ≤ B → W' t ≤ -(ν / 2) * W t) :
    ∀ t ∈ Ici (0 : ℝ), W t < B ∧ W t ≤ W 0 * Real.exp (-(ν / 2) * t) := by
  have hlt : ∀ T ∈ Ici (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) T, W t < B := by
    intro T hT
    by_contra! h_ex
    obtain ⟨t₀, ht₀_mem, ht₀_ge⟩ := h_ex
    let S : Set ℝ := Icc 0 T ∩ W ⁻¹' Ici B
    have hS_closed : IsClosed S :=
      (hW_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
    let t₁ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_comp.sInf_mem ⟨t₀, ht₀_mem, ht₀_ge⟩
    have ht₁_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁_mem.1.1 with h0 | hpos
      · exfalso
        have hB_le : B ≤ W 0 := by
          have h := ht₁_mem.2
          simp only [mem_preimage, mem_Ici, ← h0] at h
          exact h
        linarith only [hB_le, hW0]
      · exact hpos
    have h_gron := le_gronwallBound_of_liminf_deriv_right_le
      (hW_cont.mono (Icc_subset_Ici_self.trans' (Icc_subset_Icc_right ht₁_mem.1.2)))
      (fun x hx _r hr ↦ liminf_slope_right_lt_of_hasDerivWithinAt (hW_deriv x hx.1) hx.1 hr)
      (le_refl (W 0))
      (fun x hx ↦ by
        have hxB : W x < B := by
          by_contra! hge
          exact not_lt_of_ge (csInf_le hS_comp.bddBelow
            ⟨⟨hx.1, hx.2.le.trans ht₁_mem.1.2⟩, hge⟩) hx.2
        calc W' x ≤ -(ν / 2) * W x := hstep x hx.1 hxB.le
          _ = -(ν / 2) * W x + 0 := (add_zero _).symm)
      t₁ ⟨ht₁_pos.le, le_refl t₁⟩
    rw [sub_zero, gronwallBound_ε0] at h_gron
    have hexp_le : Real.exp (-(ν / 2) * t₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hlt_B : W t₁ < B := calc
      W t₁ ≤ W 0 * Real.exp (-(ν / 2) * t₁) := h_gron
      _ ≤ W 0 * 1 := mul_le_mul_of_nonneg_left hexp_le hW0_nn
      _ < B := by linarith only [hW0]
    have hge_B : B ≤ W t₁ := ht₁_mem.2
    linarith only [hlt_B, hge_B]
  intro t ht
  have h_gron := le_gronwallBound_of_liminf_deriv_right_le
    (hW_cont.mono Icc_subset_Ici_self)
    (fun x hx _r hr ↦ liminf_slope_right_lt_of_hasDerivWithinAt (hW_deriv x hx.1) hx.1 hr)
    (le_refl (W 0))
    (fun x hx ↦ by
      calc W' x ≤ -(ν / 2) * W x := hstep x hx.1 (hlt t ht x ⟨hx.1, hx.2.le⟩).le
        _ = -(ν / 2) * W x + 0 := (add_zero _).symm)
    t ⟨ht, le_refl t⟩
  rw [sub_zero, gronwallBound_ε0] at h_gron
  exact ⟨hlt t ht t ⟨ht, le_refl t⟩, h_gron⟩

/-- Quantitative 4D Lyapunov contraction (`\eqref{GFexp1}`): for `1 ≤ d` and `0 < ν < 2`, there
exist explicit `ε > 0` and `C > 0` (independent of `r₀ ≥ 0`) such that any solution `(F, G, u, v)`
on `Ici 0` with `F 0 ^ 2 + G 0 ^ 2 + u 0 ^ 2 + v 0 ^ 2 < ε ^ 2` satisfies `G t < 1 / d` and
`|F t| + |G t| + |u t| + |v t| ≤ C exp(-(ν / 2) t) (|F 0| + |G 0| + |u 0| + |v 0|)` for all
`t ∈ Ici 0`. -/
theorem smallData_fourVar_decay {d : ℕ} (hd : 1 ≤ d) {ν : ℝ} (hν₀ : 0 < ν) (hν₂ : ν < 2) :
    ∃ ε > 0, ∃ C > 0, ∀ {F G u v : ℝ → ℝ},
      IsCharacteristicFG d ν F G (Ici 0) →
      IsPerturbedDivODE d ν F G u v (Ici 0) →
      F 0 ^ 2 + G 0 ^ 2 + u 0 ^ 2 + v 0 ^ 2 < ε ^ 2 →
      ∀ t ∈ Ici (0 : ℝ),
        G t < 1 / (d : ℝ) ∧
        |F t| + |G t| + |u t| + |v t| ≤
          C * Real.exp (-(ν / 2) * t) * (|F 0| + |G 0| + |u 0| + |v 0|) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨cInv, hcInv_eq⟩ : ∃ x, x = 12 / (4 - ν ^ 2) := ⟨_, rfl⟩
  have hcInv : 0 < cInv := by rw [hcInv_eq]; exact div_pos (by norm_num) (by nlinarith)
  obtain ⟨kCubic, hkCubic_eq⟩ : ∃ x, x = (22 + 18 * (d : ℝ)) * cInv := ⟨_, rfl⟩
  have hkCubic : 0 < kCubic := by rw [hkCubic_eq]; positivity
  obtain ⟨η, hη_eq⟩ : ∃ x, x = min (ν / (2 * kCubic)) (1 / (2 * (d : ℝ))) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hη_eq]; exact lt_min (by positivity) (by positivity)
  obtain ⟨ε, hε_eq⟩ : ∃ x, x = η / Real.sqrt (2 * cInv) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε_eq]; positivity
  obtain ⟨C, hC_eq⟩ : ∃ x, x = 2 * Real.sqrt (2 * cInv * Real.exp 2) := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hC_eq]; positivity
  refine ⟨ε, hε, C, hC, fun {F G u v} hFG huv hinit ↦ ?_⟩
  obtain ⟨W, hW_eq⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ rotLyapunovW ν (F t) (G t) (u t) (v t) :=
    ⟨_, rfl⟩
  obtain ⟨W', hW'_eq⟩ : ∃ f : ℝ → ℝ, f = fun t ↦
      -ν * W t + lyapunovCubicRemainder d ν (F t) (G t) (u t) (v t) := ⟨_, rfl⟩
  have hW_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' t) (Ici 0) t := by
    intro t ht; rw [hW'_eq]; dsimp only; rw [hW_eq]
    exact hasDerivWithinAt_rotLyapunovW hν₀ hν₂ hFG huv ht
  obtain ⟨B, hB_eq⟩ : ∃ x, x = η ^ 2 / cInv := ⟨_, rfl⟩
  have hB : 0 < B := by rw [hB_eq]; positivity
  have hW0 : W 0 < B := by
    have h0 : W 0 ≤ 2 * (F 0 ^ 2 + G 0 ^ 2 + u 0 ^ 2 + v 0 ^ 2) := by
      rw [hW_eq]; exact rotLyapunovW_le hν₀ hν₂ (F 0) (G 0) (u 0) (v 0)
    have h2ε : 2 * ε ^ 2 = B := by
      rw [hε_eq, hB_eq, div_pow, Real.sq_sqrt (by positivity)]; field_simp [hcInv.ne']
    linarith
  have hW0_nn : 0 ≤ W 0 := by rw [hW_eq]; exact rotLyapunovW_nonneg ν (F 0) (G 0) (u 0) (v 0)
  have hboot := lyapunov_bootstrap_decay hν₀
    (fun t ht ↦ (hW_deriv t ht).continuousWithinAt) hW_deriv hW0_nn hW0
    (fun t _ hWt ↦ by
      have hNt_le : F t ^ 2 + G t ^ 2 + u t ^ 2 + v t ^ 2 ≤ η ^ 2 := by
        calc F t ^ 2 + G t ^ 2 + u t ^ 2 + v t ^ 2
            ≤ cInv * W t := by
              rw [hcInv_eq, hW_eq]; exact sum_sq_le_rotLyapunovW hν₀ hν₂ (F t) (G t) (u t) (v t)
          _ ≤ cInv * B := mul_le_mul_of_nonneg_left hWt hcInv.le
          _ = η ^ 2 := by rw [hB_eq]; field_simp [hcInv.ne']
      have hsqrt_le : Real.sqrt (F t ^ 2 + G t ^ 2 + u t ^ 2 + v t ^ 2) ≤ η :=
        (Real.sqrt_le_sqrt hNt_le).trans_eq (Real.sqrt_sq hη.le)
      have hη_le1 : η ≤ ν / (2 * ((22 + 18 * (d : ℝ)) * (12 / (4 - ν ^ 2)))) := by
        rw [hη_eq, ← hcInv_eq, ← hkCubic_eq]; exact min_le_left _ _
      rw [hW'_eq, hW_eq]
      exact deriv_nonpos_step hν₀ hν₂ (hsqrt_le.trans hη_le1))
  obtain ⟨A, hA_eq⟩ : ∃ x, x = kCubic * Real.sqrt (cInv * W 0) := ⟨_, rfl⟩
  have hA_nn : 0 ≤ A := by rw [hA_eq]; positivity
  have hA_le : 4 * A / ν ≤ 2 := by
    have hsqrt0 : Real.sqrt (cInv * W 0) ≤ η := by
      have : cInv * W 0 ≤ η ^ 2 :=
        (mul_le_mul_of_nonneg_left hW0.le hcInv.le).trans_eq (by rw [hB_eq]; field_simp [hcInv.ne'])
      exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq hη.le)
    have hA_half : A ≤ ν / 2 := by
      calc A ≤ kCubic * η := by rw [hA_eq]; exact mul_le_mul_of_nonneg_left hsqrt0 hkCubic.le
        _ ≤ kCubic * (ν / (2 * kCubic)) := by
            rw [hη_eq]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) hkCubic.le
        _ = ν / 2 := by field_simp [hkCubic.ne']
    rw [div_le_iff₀ hν₀]
    linarith
  obtain ⟨Φ, hΦ_eq⟩ : ∃ f : ℝ → ℝ, f = fun t ↦
      Real.exp (ν * t) * W t * Real.exp ((4 * A / ν) * Real.exp (-(ν / 4) * t)) := ⟨_, rfl⟩
  obtain ⟨Φ', hΦ'_eq⟩ : ∃ f : ℝ → ℝ, f = fun t ↦
      Real.exp (ν * t) * Real.exp ((4 * A / ν) * Real.exp (-(ν / 4) * t)) *
        (lyapunovCubicRemainder d ν (F t) (G t) (u t) (v t) -
          A * Real.exp (-(ν / 4) * t) * W t) := ⟨_, rfl⟩
  have hΦ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt Φ (Φ' t) (Ici 0) t := by
    intro t ht
    rw [hΦ_eq, hΦ'_eq]
    have he1 : HasDerivWithinAt (fun s ↦ Real.exp (ν * s)) (ν * Real.exp (ν * t)) (Ici 0) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).const_mul ν).exp.hasDerivWithinAt (s := Ici 0))
    have he2 : HasDerivWithinAt (fun s ↦ Real.exp ((4 * A / ν) * Real.exp (-(ν / 4) * s)))
        (-A * Real.exp (-(ν / 4) * t) *
          Real.exp ((4 * A / ν) * Real.exp (-(ν / 4) * t))) (Ici 0) t := by
      have hinner : HasDerivAt (fun s ↦ (4 * A / ν) * Real.exp (-(ν / 4) * s))
          (-A * Real.exp (-(ν / 4) * t)) t := by
        convert (((hasDerivAt_id t).const_mul (-(ν / 4))).exp.const_mul (4 * A / ν)) using 1
        · rfl
        · simp only [id_eq]; field_simp [hν₀.ne']
      convert (hinner.exp.hasDerivWithinAt (s := Ici 0)) using 1; ring
    refine ((he1.fun_mul (hW_deriv t ht)).fun_mul he2).congr_deriv ?_
    rw [hW'_eq]; ring
  have hΦ_nonpos : ∀ t ∈ interior (Ici (0 : ℝ)), Φ' t ≤ 0 := by
    intro t ht
    have hWt_le := (hboot t (interior_subset ht)).2
    set Nt := F t ^ 2 + G t ^ 2 + u t ^ 2 + v t ^ 2
    have hsqrt_exp : Real.sqrt Nt ≤ Real.sqrt (cInv * W 0) * Real.exp (-(ν / 4) * t) := by
      have hsq0 : Real.sqrt (cInv * W 0) ^ 2 = cInv * W 0 := Real.sq_sqrt (by positivity)
      have hexp2 : Real.exp (-(ν / 4) * t) ^ 2 = Real.exp (-(ν / 2) * t) := by
        rw [← Real.exp_nat_mul]; ring_nf
      have hNt_bound : Nt ≤ (Real.sqrt (cInv * W 0) * Real.exp (-(ν / 4) * t)) ^ 2 := by
        calc Nt ≤ cInv * W t := by
              rw [hcInv_eq, hW_eq]; exact sum_sq_le_rotLyapunovW hν₀ hν₂ (F t) (G t) (u t) (v t)
          _ ≤ cInv * (W 0 * Real.exp (-(ν / 2) * t)) := mul_le_mul_of_nonneg_left hWt_le hcInv.le
          _ = (Real.sqrt (cInv * W 0) * Real.exp (-(ν / 4) * t)) ^ 2 := by
              rw [mul_pow, hsq0, hexp2]; ring
      exact (Real.sqrt_le_sqrt hNt_bound).trans_eq (Real.sqrt_sq (by positivity))
    have hWt_nn : 0 ≤ W t := by rw [hW_eq]; exact rotLyapunovW_nonneg ν (F t) (G t) (u t) (v t)
    have hrem_le : lyapunovCubicRemainder d ν (F t) (G t) (u t) (v t) ≤
        A * Real.exp (-(ν / 4) * t) * W t := by
      calc lyapunovCubicRemainder d ν (F t) (G t) (u t) (v t)
          ≤ |lyapunovCubicRemainder d ν (F t) (G t) (u t) (v t)| := le_abs_self _
        _ ≤ (22 + 18 * (d : ℝ)) * Real.sqrt Nt * Nt :=
            abs_lyapunovCubicRemainder_le d hν₀ hν₂ (F t) (G t) (u t) (v t)
        _ ≤ (22 + 18 * (d : ℝ)) * Real.sqrt Nt * (cInv * W t) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hcInv_eq, hW_eq]; exact sum_sq_le_rotLyapunovW hν₀ hν₂ (F t) (G t) (u t) (v t)
        _ = kCubic * Real.sqrt Nt * W t := by rw [hkCubic_eq]; ring
        _ ≤ kCubic * (Real.sqrt (cInv * W 0) * Real.exp (-(ν / 4) * t)) * W t := by gcongr
        _ = A * Real.exp (-(ν / 4) * t) * W t := by rw [hA_eq]; ring
    rw [hΦ'_eq]
    have hexp_pos : 0 < Real.exp (ν * t) * Real.exp ((4 * A / ν) * Real.exp (-(ν / 4) * t)) := by
      positivity
    nlinarith
  have hΦ_anti : AntitoneOn Φ (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hΦ_deriv t ht).continuousWithinAt)
      (fun t ht ↦ ((hΦ_deriv t (interior_subset ht)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [((hΦ_deriv t (interior_subset ht)).hasDerivAt
          (mem_interior_iff_mem_nhds.mp ht)).deriv]
        exact hΦ_nonpos t ht)
  intro t ht
  have hGt_lt : G t < 1 / (d : ℝ) := by
    have hη_le : η ≤ 1 / (2 * (d : ℝ)) := by rw [hη_eq]; exact min_le_right _ _
    have hη2 : η ^ 2 < (1 / (d : ℝ)) ^ 2 := by
      have : 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hd_pos]; linarith
      nlinarith [sq_nonneg η]
    have hG2 : G t ^ 2 < (1 / (d : ℝ)) ^ 2 := by
      calc G t ^ 2 ≤ F t ^ 2 + G t ^ 2 + u t ^ 2 + v t ^ 2 := by
            linarith [sq_nonneg (F t), sq_nonneg (u t), sq_nonneg (v t)]
        _ ≤ cInv * W t := by
            rw [hcInv_eq, hW_eq]; exact sum_sq_le_rotLyapunovW hν₀ hν₂ (F t) (G t) (u t) (v t)
        _ < cInv * B := mul_lt_mul_of_pos_left (hboot t ht).1 hcInv
        _ = η ^ 2 := by rw [hB_eq]; field_simp [hcInv.ne']
        _ < (1 / (d : ℝ)) ^ 2 := hη2
    have habs : |G t| < 1 / (d : ℝ) := by
      nlinarith [abs_nonneg (G t), sq_abs (G t), show (0 : ℝ) < 1 / (d : ℝ) by positivity]
    exact (le_abs_self (G t)).trans_lt habs
  refine ⟨hGt_lt, ?_⟩
  have hWt_nn : 0 ≤ W t := by rw [hW_eq]; exact rotLyapunovW_nonneg ν (F t) (G t) (u t) (v t)
  have hΦ_le : Φ t ≤ Φ 0 := hΦ_anti (le_refl 0) ht ht
  have hexp_ge_one : 1 ≤ Real.exp ((4 * A / ν) * Real.exp (-(ν / 4) * t)) :=
    Real.one_le_exp (by positivity)
  have hWt_exp : W t ≤ Real.exp 2 * W 0 * Real.exp (-ν * t) := by
    have h1 : Real.exp (ν * t) * W t ≤ Φ t := by
      rw [hΦ_eq]
      exact le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le hWt_nn) hexp_ge_one
    have hΦ0 : Φ 0 ≤ W 0 * Real.exp 2 := by
      rw [hΦ_eq]; simp only [mul_zero, Real.exp_zero, one_mul, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA_le) hW0_nn
    have hmul := mul_le_mul_of_nonneg_left (h1.trans (hΦ_le.trans hΦ0)) (Real.exp_pos (-ν * t)).le
    have hexp_cancel : Real.exp (-ν * t) * (Real.exp (ν * t) * W t) = W t := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [hexp_cancel] at hmul
    linarith [show Real.exp (-ν * t) * (W 0 * Real.exp 2) =
      Real.exp 2 * W 0 * Real.exp (-ν * t) by ring]
  set S₀ := |F 0| + |G 0| + |u 0| + |v 0|
  have hN0_le : F 0 ^ 2 + G 0 ^ 2 + u 0 ^ 2 + v 0 ^ 2 ≤ S₀ ^ 2 := by
    have hS0_def : S₀ = |F 0| + |G 0| + |u 0| + |v 0| := rfl
    nlinarith only [hS0_def, abs_nonneg (F 0), abs_nonneg (G 0), abs_nonneg (u 0), abs_nonneg (v 0),
      sq_abs (F 0), sq_abs (G 0), sq_abs (u 0), sq_abs (v 0)]
  have hsum_sq : (|F t| + |G t| + |u t| + |v t|) ^ 2 ≤
      4 * (F t ^ 2 + G t ^ 2 + u t ^ 2 + v t ^ 2) := by
    nlinarith only [sq_nonneg (|F t| - |G t|), sq_nonneg (|u t| - |v t|),
      sq_nonneg (|F t| + |G t| - |u t| - |v t|),
      sq_abs (F t), sq_abs (G t), sq_abs (u t), sq_abs (v t)]
  have hbound_sq : (|F t| + |G t| + |u t| + |v t|) ^ 2 ≤
      (C * Real.exp (-(ν / 2) * t) * S₀) ^ 2 := by
    have hC_sq : C ^ 2 = 8 * cInv * Real.exp 2 := by
      rw [hC_eq, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hexp_sq : Real.exp (-(ν / 2) * t) ^ 2 = Real.exp (-ν * t) := by
      rw [← Real.exp_nat_mul]; ring_nf
    calc (|F t| + |G t| + |u t| + |v t|) ^ 2
        ≤ 4 * (F t ^ 2 + G t ^ 2 + u t ^ 2 + v t ^ 2) := hsum_sq
      _ ≤ 4 * (cInv * W t) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [hcInv_eq, hW_eq]; exact sum_sq_le_rotLyapunovW hν₀ hν₂ (F t) (G t) (u t) (v t)
      _ ≤ 4 * (cInv * (Real.exp 2 * W 0 * Real.exp (-ν * t))) := by gcongr
      _ ≤ 4 * (cInv * (Real.exp 2 * (2 * (F 0 ^ 2 + G 0 ^ 2 + u 0 ^ 2 + v 0 ^ 2)) *
            Real.exp (-ν * t))) := by
          have : W 0 ≤ 2 * (F 0 ^ 2 + G 0 ^ 2 + u 0 ^ 2 + v 0 ^ 2) := by
            rw [hW_eq]; exact rotLyapunovW_le hν₀ hν₂ (F 0) (G 0) (u 0) (v 0)
          gcongr
      _ ≤ 4 * (cInv * (Real.exp 2 * (2 * S₀ ^ 2) * Real.exp (-ν * t))) := by gcongr
      _ = (C * Real.exp (-(ν / 2) * t) * S₀) ^ 2 := by rw [mul_pow, mul_pow, hC_sq, hexp_sq]; ring
  have hrhs_nn : 0 ≤ C * Real.exp (-(ν / 2) * t) * S₀ := by dsimp [S₀]; positivity
  have hlhs_nn : 0 ≤ |F t| + |G t| + |u t| + |v t| := by positivity
  nlinarith only [hbound_sq, hrhs_nn, hlhs_nn]

end FourVarLyapunov

/-! ### 3. Global Existence and Theorem 1 (`\label{T1}`, `\eqref{T1CD}`, `\eqref{T1ass}`) -/

section Theorem1

private def clampR (R x : ℝ) : ℝ := max (-R) (min R x)

private lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampR R x| ≤ R := by
  unfold clampR; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampR_eq_self {R x : ℝ} (hx : |x| ≤ R) : clampR R x = x := by
  rw [abs_le] at hx; unfold clampR; rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma abs_clampR_sub_le (R x y : ℝ) : |clampR R x - clampR R y| ≤ |x - y| := by
  unfold clampR
  have h1 : |min R x - min R y| ≤ |x - y| := by
    rcases le_total R x with hRx | hRx <;> rcases le_total R y with hRy | hRy
    · simp [min_eq_left hRx, min_eq_left hRy]
    · rw [min_eq_left hRx, min_eq_right hRy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hRx, min_eq_left hRy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right hRx, min_eq_right hRy]
  rcases le_total (-R) (min R x) with hx | hx <;> rcases le_total (-R) (min R y) with hy | hy
  · simpa [max_eq_right hx, max_eq_right hy] using h1
  · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith)]
    calc min R x - (-R) ≤ min R x - min R y := by linarith
      _ ≤ |min R x - min R y| := le_abs_self _
      _ ≤ |x - y| := h1
  · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith)]
    calc -(-R - min R y) = min R y - (-R) := by ring
      _ ≤ min R y - min R x := by linarith
      _ ≤ |min R y - min R x| := le_abs_self _
      _ = |min R x - min R y| := abs_sub_comm _ _
      _ ≤ |x - y| := h1
  · simp [max_eq_left hx, max_eq_left hy]

private def clampVec (R : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ := fun i ↦ clampR R (z i)

private noncomputable def plasmaODEField (d : ℕ) (ν : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => -z 0 ^ 2 - z 1 - ν * z 0
  | 1 => z 0 - (d : ℝ) * z 0 * z 1
  | 2 => -z 2 ^ 2 - 2 * z 2 * z 0 - z 3 - ν * z 2
  | 3 => -z 2 * z 3 + (1 - (d : ℝ) * z 1) * z 2 - (d : ℝ) * z 0 * z 3

private noncomputable def truncatedPlasmaField (d : ℕ) (ν R : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  plasmaODEField d ν (clampVec R z)

private lemma abs_sub4 (a b c e : ℝ) : |a - b - c - e| ≤ |a| + |b| + |c| + |e| := by
  have h1 := abs_sub (a - b - c) e
  have h2 := abs_sub (a - b) c
  have h3 := abs_sub a b
  linarith

private lemma lipschitzWith_truncatedPlasmaField (d : ℕ) (ν : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith (Real.toNNReal (4 + |ν| + (6 + 4 * (d : ℝ)) * R))
      (truncatedPlasmaField d ν R) := by
  set L : ℝ := 4 + |ν| + (6 + 4 * (d : ℝ)) * R
  have hL : 0 ≤ L := by positivity
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [Real.coe_toNNReal L hL, dist_pi_le_iff (mul_nonneg hL dist_nonneg)]
  have hc_le : ∀ i : Fin 4, |clampVec R z i| ≤ R ∧ |clampVec R w i| ≤ R :=
    fun i ↦ ⟨abs_clampR_le hR _, abs_clampR_le hR _⟩
  have hdiff_le : ∀ i : Fin 4, |clampVec R z i - clampVec R w i| ≤ dist z w := fun i ↦
    (abs_clampR_sub_le R (z i) (w i)).trans
      ((Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist z w i))
  have hsq : ∀ i : Fin 4, |clampVec R z i ^ 2 - clampVec R w i ^ 2| ≤ 2 * R * dist z w := by
    intro i
    rw [show clampVec R z i ^ 2 - clampVec R w i ^ 2 =
      (clampVec R z i - clampVec R w i) * (clampVec R z i + clampVec R w i) by ring, abs_mul]
    have hsum : |clampVec R z i + clampVec R w i| ≤ 2 * R := by
      linarith [abs_add_le (clampVec R z i) (clampVec R w i), (hc_le i).1, (hc_le i).2]
    nlinarith [abs_nonneg (clampVec R z i - clampVec R w i), hdiff_le i]
  have hmul : ∀ i j : Fin 4,
      |clampVec R z i * clampVec R z j - clampVec R w i * clampVec R w j| ≤ 2 * R * dist z w := by
    intro i j
    rw [show clampVec R z i * clampVec R z j - clampVec R w i * clampVec R w j =
      (clampVec R z i - clampVec R w i) * clampVec R z j +
        clampVec R w i * (clampVec R z j - clampVec R w j) by ring]
    have ha := abs_add_le ((clampVec R z i - clampVec R w i) * clampVec R z j)
      (clampVec R w i * (clampVec R z j - clampVec R w j))
    rw [abs_mul, abs_mul] at ha
    nlinarith [abs_nonneg (clampVec R z i - clampVec R w i), abs_nonneg (clampVec R z j),
      abs_nonneg (clampVec R w i), abs_nonneg (clampVec R z j - clampVec R w j),
      hdiff_le i, hdiff_le j, (hc_le j).1, (hc_le i).2]
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdist_nn : 0 ≤ dist z w := dist_nonneg
  have hν_abs : 0 ≤ |ν| := abs_nonneg ν
  intro i
  have hL_eq : (4 + |ν| + (6 + 4 * (d : ℝ)) * R) * dist z w =
      4 * dist z w + |ν| * dist z w + (6 + 4 * (d : ℝ)) * R * dist z w := by ring
  have hνd : 0 ≤ |ν| * dist z w := mul_nonneg hν_abs hdist_nn
  have habs2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  rw [Real.dist_eq]
  fin_cases i
  · dsimp [truncatedPlasmaField, plasmaODEField]
    change |(-clampVec R z 0 ^ 2 - clampVec R z 1 - ν * clampVec R z 0) -
        (-clampVec R w 0 ^ 2 - clampVec R w 1 - ν * clampVec R w 0)| ≤
      (4 + |ν| + (6 + 4 * (d : ℝ)) * R) * dist z w
    rw [show (-clampVec R z 0 ^ 2 - clampVec R z 1 - ν * clampVec R z 0) -
        (-clampVec R w 0 ^ 2 - clampVec R w 1 - ν * clampVec R w 0) =
        -(clampVec R z 0 ^ 2 - clampVec R w 0 ^ 2) - (clampVec R z 1 - clampVec R w 1) -
          ν * (clampVec R z 0 - clampVec R w 0) - 0 by ring]
    refine (abs_sub4 _ _ _ _).trans ?_
    rw [abs_neg, abs_mul, abs_zero, add_zero]
    have hν0 : |ν| * |clampVec R z 0 - clampVec R w 0| ≤ |ν| * dist z w :=
      mul_le_mul_of_nonneg_left (hdiff_le 0) hν_abs
    have hR_le : 2 * R * dist z w ≤ (6 + 4 * (d : ℝ)) * R * dist z w :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hR, hd_nn]) hdist_nn
    linarith only [hsq 0, hdiff_le 1, hν0, hR_le, hdist_nn, hL_eq]
  · dsimp [truncatedPlasmaField, plasmaODEField]
    change |(clampVec R z 0 - (d : ℝ) * clampVec R z 0 * clampVec R z 1) -
        (clampVec R w 0 - (d : ℝ) * clampVec R w 0 * clampVec R w 1)| ≤
      (4 + |ν| + (6 + 4 * (d : ℝ)) * R) * dist z w
    rw [show (clampVec R z 0 - (d : ℝ) * clampVec R z 0 * clampVec R z 1) -
        (clampVec R w 0 - (d : ℝ) * clampVec R w 0 * clampVec R w 1) =
        (clampVec R z 0 - clampVec R w 0) -
          (d : ℝ) * (clampVec R z 0 * clampVec R z 1 - clampVec R w 0 * clampVec R w 1) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hd_nn]
    have hd01 : (d : ℝ) * |clampVec R z 0 * clampVec R z 1 - clampVec R w 0 * clampVec R w 1| ≤
        (d : ℝ) * (2 * R * dist z w) := mul_le_mul_of_nonneg_left (hmul 0 1) hd_nn
    have hR_le : (d : ℝ) * (2 * R * dist z w) ≤ (6 + 4 * (d : ℝ)) * R * dist z w := by
      have h1 : 2 * (d : ℝ) * R ≤ (6 + 4 * (d : ℝ)) * R := by nlinarith only [hR, hd_nn]
      convert mul_le_mul_of_nonneg_right h1 hdist_nn using 1
      ring
    linarith only [hdiff_le 0, hd01, hR_le, hdist_nn, hνd, hL_eq]
  · dsimp [truncatedPlasmaField, plasmaODEField]
    change |(-clampVec R z 2 ^ 2 - 2 * clampVec R z 2 * clampVec R z 0 -
          clampVec R z 3 - ν * clampVec R z 2) -
        (-clampVec R w 2 ^ 2 - 2 * clampVec R w 2 * clampVec R w 0 -
          clampVec R w 3 - ν * clampVec R w 2)| ≤
      (4 + |ν| + (6 + 4 * (d : ℝ)) * R) * dist z w
    rw [show (-clampVec R z 2 ^ 2 - 2 * clampVec R z 2 * clampVec R z 0 -
          clampVec R z 3 - ν * clampVec R z 2) -
        (-clampVec R w 2 ^ 2 - 2 * clampVec R w 2 * clampVec R w 0 -
          clampVec R w 3 - ν * clampVec R w 2) =
        -(clampVec R z 2 ^ 2 - clampVec R w 2 ^ 2) -
          2 * (clampVec R z 2 * clampVec R z 0 - clampVec R w 2 * clampVec R w 0) -
          (clampVec R z 3 - clampVec R w 3) - ν * (clampVec R z 2 - clampVec R w 2) by ring]
    refine (abs_sub4 _ _ _ _).trans ?_
    rw [abs_neg, abs_mul (a := (2 : ℝ)), habs2, abs_mul]
    have hν2 : |ν| * |clampVec R z 2 - clampVec R w 2| ≤ |ν| * dist z w :=
      mul_le_mul_of_nonneg_left (hdiff_le 2) hν_abs
    have hR_le : 6 * R * dist z w ≤ (6 + 4 * (d : ℝ)) * R * dist z w :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hR, hd_nn]) hdist_nn
    linarith only [hsq 2, hmul 2 0, hdiff_le 3, hν2, hR_le, hdist_nn, hL_eq]
  · dsimp [truncatedPlasmaField, plasmaODEField]
    change |(-clampVec R z 2 * clampVec R z 3 +
          (1 - (d : ℝ) * clampVec R z 1) * clampVec R z 2 -
          (d : ℝ) * clampVec R z 0 * clampVec R z 3) -
        (-clampVec R w 2 * clampVec R w 3 +
          (1 - (d : ℝ) * clampVec R w 1) * clampVec R w 2 -
          (d : ℝ) * clampVec R w 0 * clampVec R w 3)| ≤
      (4 + |ν| + (6 + 4 * (d : ℝ)) * R) * dist z w
    rw [show (-clampVec R z 2 * clampVec R z 3 +
          (1 - (d : ℝ) * clampVec R z 1) * clampVec R z 2 -
          (d : ℝ) * clampVec R z 0 * clampVec R z 3) -
        (-clampVec R w 2 * clampVec R w 3 +
          (1 - (d : ℝ) * clampVec R w 1) * clampVec R w 2 -
          (d : ℝ) * clampVec R w 0 * clampVec R w 3) =
        -(clampVec R z 2 * clampVec R z 3 - clampVec R w 2 * clampVec R w 3) -
          -(clampVec R z 2 - clampVec R w 2) -
          (d : ℝ) * (clampVec R z 1 * clampVec R z 2 - clampVec R w 1 * clampVec R w 2) -
          (d : ℝ) * (clampVec R z 0 * clampVec R z 3 - clampVec R w 0 * clampVec R w 3) by ring]
    refine (abs_sub4 _ _ _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_of_nonneg hd_nn, abs_mul, abs_of_nonneg hd_nn]
    have hd12 : (d : ℝ) * |clampVec R z 1 * clampVec R z 2 - clampVec R w 1 * clampVec R w 2| ≤
        (d : ℝ) * (2 * R * dist z w) := mul_le_mul_of_nonneg_left (hmul 1 2) hd_nn
    have hd03 : (d : ℝ) * |clampVec R z 0 * clampVec R z 3 - clampVec R w 0 * clampVec R w 3| ≤
        (d : ℝ) * (2 * R * dist z w) := mul_le_mul_of_nonneg_left (hmul 0 3) hd_nn
    have hR_le : (2 + 4 * (d : ℝ)) * R * dist z w ≤ (6 + 4 * (d : ℝ)) * R * dist z w :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hR, hd_nn]) hdist_nn
    linarith only [hmul 2 3, hdiff_le 2, hd12, hd03, hR_le, hdist_nn, hνd, hL_eq]

/-- Global existence of small-data solutions `(F, G, u, v)` to `\eqref{FG4}` and `\eqref{uv}`
on `Ici 0` for `1 ≤ d` and `0 < ν < 2`. -/
theorem exists_global_fourVar_sol {d : ℕ} (hd : 1 ≤ d) {ν : ℝ} (hν₀ : 0 < ν) (hν₂ : ν < 2) :
    ∃ ε > 0, ∀ {f₀ g₀ u₀ v₀ : ℝ},
      f₀ ^ 2 + g₀ ^ 2 + u₀ ^ 2 + v₀ ^ 2 < ε ^ 2 →
      ∃ F G u v : ℝ → ℝ,
        F 0 = f₀ ∧ G 0 = g₀ ∧ u 0 = u₀ ∧ v 0 = v₀ ∧
        IsCharacteristicFG d ν F G (Ici 0) ∧
        IsPerturbedDivODE d ν F G u v (Ici 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨cInv, hcInv_eq⟩ : ∃ x, x = 12 / (4 - ν ^ 2) := ⟨_, rfl⟩
  have hcInv : 0 < cInv := by rw [hcInv_eq]; exact div_pos (by norm_num) (by nlinarith)
  obtain ⟨kCubic, hkCubic_eq⟩ : ∃ x, x = (22 + 18 * (d : ℝ)) * cInv := ⟨_, rfl⟩
  have hkCubic : 0 < kCubic := by rw [hkCubic_eq]; positivity
  obtain ⟨η, hη_eq⟩ : ∃ x, x = min (ν / (2 * kCubic)) (1 / (2 * (d : ℝ))) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hη_eq]; exact lt_min (by positivity) (by positivity)
  obtain ⟨ε, hε_eq⟩ : ∃ x, x = η / Real.sqrt (2 * cInv) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε_eq]; positivity
  obtain ⟨B, hB_eq⟩ : ∃ x, x = η ^ 2 / cInv := ⟨_, rfl⟩
  have hB : 0 < B := by rw [hB_eq]; positivity
  obtain ⟨R, hR_eq⟩ : ∃ x, x = Real.sqrt (cInv * B) + 1 := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hR_eq]; positivity
  refine ⟨ε, hε, fun {f₀ g₀ u₀ v₀} hinit ↦ ?_⟩
  let z₀ : Fin 4 → ℝ := ![f₀, g₀, u₀, v₀]
  let γ : ℝ → (Fin 4 → ℝ) :=
    ODE.globalSolution (truncatedPlasmaField d ν R)
      (lipschitzWith_truncatedPlasmaField d ν hR.le) z₀
  let F : ℝ → ℝ := fun t ↦ γ t 0
  let G : ℝ → ℝ := fun t ↦ γ t 1
  let u : ℝ → ℝ := fun t ↦ γ t 2
  let v : ℝ → ℝ := fun t ↦ γ t 3
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (truncatedPlasmaField d ν R (γ t)) t :=
    ODE.hasDerivAt_globalSolution _ _ z₀
  have hγ_comp : ∀ (i : Fin 4) (t : ℝ),
      HasDerivWithinAt (fun s ↦ γ s i) (truncatedPlasmaField d ν R (γ t) i) (Ici 0) t :=
    fun i t ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        t (hγ_deriv t)).hasDerivWithinAt
  obtain ⟨W, hW_eq⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ rotLyapunovW ν (F t) (G t) (u t) (v t) :=
    ⟨_, rfl⟩
  have hclamp_of_W : ∀ t : ℝ, W t ≤ B → clampVec R (γ t) = γ t := by
    intro t hWt
    have hN : γ t 0 ^ 2 + γ t 1 ^ 2 + γ t 2 ^ 2 + γ t 3 ^ 2 ≤ cInv * B := by
      calc γ t 0 ^ 2 + γ t 1 ^ 2 + γ t 2 ^ 2 + γ t 3 ^ 2
          ≤ cInv * W t := by
            rw [hcInv_eq, hW_eq]; exact sum_sq_le_rotLyapunovW hν₀ hν₂ _ _ _ _
        _ ≤ cInv * B := mul_le_mul_of_nonneg_left hWt hcInv.le
    have hR2 : cInv * B < R ^ 2 := by
      have hsq : Real.sqrt (cInv * B) ^ 2 = cInv * B := Real.sq_sqrt (by positivity)
      rw [hR_eq]; nlinarith only [hsq, Real.sqrt_nonneg (cInv * B)]
    ext i
    have hi2 : (γ t i) ^ 2 ≤ R ^ 2 := by
      rcases i with ⟨_ | _ | _ | _ | k, hk⟩
      · change (γ t 0) ^ 2 ≤ R ^ 2
        nlinarith only [hN, hR2, sq_nonneg (γ t 1), sq_nonneg (γ t 2), sq_nonneg (γ t 3)]
      · change (γ t 1) ^ 2 ≤ R ^ 2
        nlinarith only [hN, hR2, sq_nonneg (γ t 0), sq_nonneg (γ t 2), sq_nonneg (γ t 3)]
      · change (γ t 2) ^ 2 ≤ R ^ 2
        nlinarith only [hN, hR2, sq_nonneg (γ t 0), sq_nonneg (γ t 1), sq_nonneg (γ t 3)]
      · change (γ t 3) ^ 2 ≤ R ^ 2
        nlinarith only [hN, hR2, sq_nonneg (γ t 0), sq_nonneg (γ t 1), sq_nonneg (γ t 2)]
      · omega
    exact clampR_eq_self (by nlinarith only [hi2, hR, abs_nonneg (γ t i), sq_abs (γ t i)])
  obtain ⟨W', hW'_eq⟩ : ∃ f : ℝ → ℝ, f = fun t ↦
      2 * (F t + (ν / 2) * G t) * (truncatedPlasmaField d ν R (γ t) 0 +
          (ν / 2) * truncatedPlasmaField d ν R (γ t) 1) +
        2 * (oscFreq ν * G t) * (oscFreq ν * truncatedPlasmaField d ν R (γ t) 1) +
        2 * (u t + (ν / 2) * v t) * (truncatedPlasmaField d ν R (γ t) 2 +
          (ν / 2) * truncatedPlasmaField d ν R (γ t) 3) +
        2 * (oscFreq ν * v t) * (oscFreq ν * truncatedPlasmaField d ν R (γ t) 3) := ⟨_, rfl⟩
  have hW_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' t) (Ici 0) t := by
    intro t _
    rw [hW_eq, hW'_eq]
    unfold rotLyapunovW
    have h1 := hasDerivWithinAt_sq ((hγ_comp 0 t).fun_add ((hγ_comp 1 t).const_mul (ν / 2)))
    have h2 := hasDerivWithinAt_sq ((hγ_comp 1 t).const_mul (oscFreq ν))
    have h3 := hasDerivWithinAt_sq ((hγ_comp 2 t).fun_add ((hγ_comp 3 t).const_mul (ν / 2)))
    have h4 := hasDerivWithinAt_sq ((hγ_comp 3 t).const_mul (oscFreq ν))
    refine (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv ?_
    dsimp only [F, G, u, v]
  have hW0 : W 0 < B := by
    have h0 := rotLyapunovW_le hν₀ hν₂ f₀ g₀ u₀ v₀
    have h2ε : 2 * ε ^ 2 = B := by
      rw [hε_eq, hB_eq, div_pow, Real.sq_sqrt (by positivity)]; field_simp [hcInv.ne']
    have h0_eq : W 0 = rotLyapunovW ν f₀ g₀ u₀ v₀ := by simp [hW_eq, F, G, u, v, γ, z₀]
    linarith only [hinit, h0, h2ε, h0_eq]
  have hW0_nn : 0 ≤ W 0 := by rw [hW_eq]; exact rotLyapunovW_nonneg ν (F 0) (G 0) (u 0) (v 0)
  have hboot := lyapunov_bootstrap_decay hν₀
    (fun t ht ↦ (hW_deriv t ht).continuousWithinAt) hW_deriv hW0_nn hW0
    (fun t _ hWt ↦ by
      have hc := hclamp_of_W t hWt
      have htrunc : truncatedPlasmaField d ν R (γ t) = plasmaODEField d ν (γ t) := by
        simp [truncatedPlasmaField, hc]
      have hW'_eq' : W' t = -ν * W t + lyapunovCubicRemainder d ν (F t) (G t) (u t) (v t) := by
        rw [hW'_eq, hW_eq]
        dsimp only [F, G, u, v]
        rw [htrunc]
        dsimp only [plasmaODEField]
        unfold rotLyapunovW lyapunovCubicRemainder
        have hω := oscFreq_sq hν₀ hν₂
        ring_nf
        rw [hω]
        ring
      have hNt_le : F t ^ 2 + G t ^ 2 + u t ^ 2 + v t ^ 2 ≤ η ^ 2 := by
        calc F t ^ 2 + G t ^ 2 + u t ^ 2 + v t ^ 2
            ≤ cInv * W t := by
              rw [hcInv_eq, hW_eq]; exact sum_sq_le_rotLyapunovW hν₀ hν₂ (F t) (G t) (u t) (v t)
          _ ≤ cInv * B := mul_le_mul_of_nonneg_left hWt hcInv.le
          _ = η ^ 2 := by rw [hB_eq]; field_simp [hcInv.ne']
      have hsqrt_le : Real.sqrt (F t ^ 2 + G t ^ 2 + u t ^ 2 + v t ^ 2) ≤ η :=
        (Real.sqrt_le_sqrt hNt_le).trans_eq (Real.sqrt_sq hη.le)
      have hη_le1 : η ≤ ν / (2 * ((22 + 18 * (d : ℝ)) * (12 / (4 - ν ^ 2)))) := by
        rw [hη_eq, ← hcInv_eq, ← hkCubic_eq]; exact min_le_left _ _
      rw [hW'_eq', hW_eq]
      exact deriv_nonpos_step hν₀ hν₂ (hsqrt_le.trans hη_le1))
  refine ⟨F, G, u, v, by simp [F, γ, z₀], by simp [G, γ, z₀],
    by simp [u, γ, z₀], by simp [v, γ, z₀], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hc := hclamp_of_W t (hboot t ht).1.le
    exact ⟨(hγ_comp 0 t).congr_deriv (by simp [truncatedPlasmaField, hc, plasmaODEField, F, G]),
      (hγ_comp 1 t).congr_deriv (by simp [truncatedPlasmaField, hc, plasmaODEField, F, G])⟩
  · have hc := hclamp_of_W t (hboot t ht).1.le
    exact ⟨(hγ_comp 2 t).congr_deriv (by simp [truncatedPlasmaField, hc, plasmaODEField, F, u, v]),
      (hγ_comp 3 t).congr_deriv (by simp [truncatedPlasmaField, hc, plasmaODEField, F, G, u, v])⟩

private def SmallDataCharBound (d : ℕ) (ν R C : ℝ) (hR : 0 < R)
    (F₀ G₀ F₀' G₀' : ℝ → ℝ) (t r₀ : ℝ) : Prop :=
  (charState d ν R hR F₀ G₀ t r₀).2.1 < 1 / (d : ℝ) ∧
  |(d : ℝ) * (charState d ν R hR F₀ G₀ t r₀).2.1 +
    radonP2 d ν R hR F₀ G₀ F₀' G₀' t r₀ / radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀| < 1 ∧
  charRadius d ν R hR F₀ G₀ t r₀ *
      (|(charState d ν R hR F₀ G₀ t r₀).1| + |(charState d ν R hR F₀ G₀ t r₀).2.1|) +
    (|(charState d ν R hR F₀ G₀ t r₀).1| +
      |radonP1 d ν R hR F₀ G₀ F₀' G₀' t r₀ / radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀| +
      |(charState d ν R hR F₀ G₀ t r₀).2.1| +
      |radonP2 d ν R hR F₀ G₀ F₀' G₀' t r₀ / radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀|) ≤
    C * Real.exp (-(ν / 2) * t)

private theorem radial_max_zero_aux {d : ℕ} {H H' : ℝ → ℝ}
    (hH : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt H (H' r) (Ici 0) r) :
    radialField (d := d) (fun r ↦ H (max r 0)) = radialField (d := d) H ∧
    ContinuousAt (fun r : ℝ ↦ H (max r 0)) 0 ∧
    (∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ H (max s 0)) (H' r) (Ici 0) r) := by
  refine ⟨by ext x; simp [radialField_apply], ?_,
    fun r hr ↦ (hH r hr).congr (fun s hs ↦ by simp [max_eq_left hs]) (by simp [max_eq_left hr])⟩
  have hmax : Continuous (fun r : ℝ ↦ max r 0) := continuous_id.max continuous_const
  rw [ContinuousAt, max_self]
  exact (hH 0 le_rfl).continuousWithinAt.tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hmax.continuousAt (x := (0 : ℝ))).tendsto)
      (Eventually.of_forall fun r ↦ le_max_right r 0))

private theorem radial_c1_perturb_bound_of_ici {d : ℕ} (hd : 1 ≤ d) {F₀ G₀ F₀' G₀' : ℝ → ℝ} {δ : ℝ}
    (hF₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r)
    (hG₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hbdd : BddAbove (Set.range (c1RadialDensity d F₀ G₀)))
    (hsmall : sSup (Set.range (c1RadialDensity d F₀ G₀)) ≤ δ) {r : ℝ} (hr : 0 ≤ r) :
    |F₀ r| ≤ δ ∧ |G₀ r| ≤ δ ∧ |r * F₀' r| ≤ 2 * δ ∧ |r * G₀' r| ≤ 2 * δ ∧
      F₀ r ^ 2 + G₀ r ^ 2 + (r * F₀' r) ^ 2 + (r * G₀' r) ^ 2 ≤ 10 * δ ^ 2 ∧
      r * |F₀ r| ≤ δ ∧ r * |G₀ r| ≤ δ := by
  obtain ⟨hFm, hFc, hFd⟩ := radial_max_zero_aux (d := d) hF₀
  obtain ⟨hGm, hGc, hGd⟩ := radial_max_zero_aux (d := d) hG₀
  have hc1 : c1RadialDensity d (fun s ↦ F₀ (max s 0)) (fun s ↦ G₀ (max s 0)) =
      c1RadialDensity d F₀ G₀ := by ext x; simp [c1RadialDensity_def, hFm, hGm]
  have hb := radial_c1_perturb_bound hd hFc hGc hFd hGd
    (by simpa [hc1] using hbdd) (by simpa [hc1] using hsmall) hr
  simp only [max_eq_left hr] at hb
  let x : EuclideanSpace ℝ (Fin d) := r • unitVec hd
  have hxn : ‖x‖ = r := by simp [x, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, norm_unitVec hd]
  have hnorm : ∀ H : ℝ → ℝ, ‖radialField H x‖ = r * |H r| := fun H ↦ by
    rw [radialField_apply, norm_smul, Real.norm_eq_abs, hxn, mul_comm]
  have hx_le : c1RadialDensity d F₀ G₀ x ≤ δ := (le_csSup hbdd (mem_range_self x)).trans hsmall
  rw [c1RadialDensity_def, hnorm F₀, hnorm G₀] at hx_le
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2,
    by linarith [norm_nonneg (fderiv ℝ (radialField F₀) x), mul_nonneg hr (abs_nonneg (G₀ r)),
      norm_nonneg (fderiv ℝ (radialField G₀) x)],
    by linarith [mul_nonneg hr (abs_nonneg (F₀ r)), norm_nonneg (fderiv ℝ (radialField F₀) x),
      norm_nonneg (fderiv ℝ (radialField G₀) x)]⟩

private theorem radonQ_pos_and_ratio_of_perturbedDiv {d : ℕ} {ν R : ℝ} (hR : 0 < R)
    {F₀ G₀ F₀' G₀' Fc Gc u v : ℝ → ℝ} {r₀ T : ℝ} (hT : 0 ≤ T)
    (hFG : IsCharacteristicFG d ν Fc Gc (Ici 0)) (huv : IsPerturbedDivODE d ν Fc Gc u v (Ici 0))
    (hu0 : u 0 = r₀ * F₀' r₀) (hv0 : v 0 = r₀ * G₀' r₀)
    (hball : ∀ t ∈ Ici (0 : ℝ),
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2)
    (hcs_eq : ∀ t ∈ Ici (0 : ℝ),
      Fc t = (charState d ν R hR F₀ G₀ t r₀).1 ∧ Gc t = (charState d ν R hR F₀ G₀ t r₀).2.1) :
    0 < radonQ d ν R hR F₀ G₀ F₀' G₀' T r₀ ∧
    radonP1 d ν R hR F₀ G₀ F₀' G₀' T r₀ / radonQ d ν R hR F₀ G₀ F₀' G₀' T r₀ = u T ∧
    radonP2 d ν R hR F₀ G₀ F₀' G₀' T r₀ / radonQ d ν R hR F₀ G₀ F₀' G₀' T r₀ = v T := by
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := fun _ hs ↦ hs.1
  let uext : ℝ → ℝ := fun s ↦ u (Set.projIcc 0 T hT s)
  have huext : Continuous uext :=
    (show ContinuousOn u (Icc 0 T) from fun s hs ↦ ((huv s hs.1).1.mono hsub).continuousWithinAt)
      |>.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.coe_prop _
  let q : ℝ → ℝ := fun t ↦ Real.exp (∫ τ in (0 : ℝ)..t, uext τ)
  have hq_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt q (q t * u t) (Icc 0 T) t := fun t ht ↦ by
    have hd := (intervalIntegral.integral_hasDerivAt_right (huext.intervalIntegrable 0 t)
      huext.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
      huext.continuousAt).hasDerivWithinAt (s := Icc 0 T)
    rw [show uext t = u t by simp [uext, Set.projIcc_of_mem hT ht]] at hd
    exact hd.exp.congr_deriv (by ring)
  let Qaux : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.of fun _ _ ↦ q t
  let Paux : ℝ → Matrix (Fin 2) (Fin 1) ℝ := uvMatrix (fun t ↦ q t * u t) (fun t ↦ q t * v t)
  have hQP_aux : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν Fc Gc) Qaux Paux (Icc 0 T) := by
    rw [Matrix.isBlockLinearSolOn_iff]; intro t ht
    refine ⟨Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦ ?_,
      Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦ ?_⟩
    · fin_cases i; fin_cases j
      exact (hq_deriv t ht).congr_deriv (by simp [Paux, Matrix.mul_apply])
    · fin_cases i <;> fin_cases j
      · exact ((hq_deriv t ht).mul ((huv t ht.1).1.mono hsub)).congr_deriv
          (by simp [Paux, Matrix.mul_apply, Fin.sum_univ_two]; ring)
      · exact ((hq_deriv t ht).mul ((huv t ht.1).2.mono hsub)).congr_deriv
          (by simp [Paux, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  obtain ⟨hQP_v, hQv0, hPv0⟩ := variational_isBlockLinearSolOn hR
    (F₀ := F₀) (G₀ := G₀) (F₀' := F₀') (G₀' := G₀') (J := Icc 0 T) (r₀ := r₀)
    (fun t ht ↦ hball t ht.1)
  have hQP_v' : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν Fc Gc)
      (fun t ↦ Matrix.of fun _ _ ↦ radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀)
      (uvMatrix (fun t ↦ radonP1 d ν R hR F₀ G₀ F₀' G₀' t r₀)
        (fun t ↦ radonP2 d ν R hR F₀ G₀ F₀' G₀' t r₀)) (Icc 0 T) := by
    rw [Matrix.isBlockLinearSolOn_iff] at hQP_v ⊢; intro t ht
    have hM_eq : plasmaRiccatiM22 d ν (fun s ↦ (charState d ν R hR F₀ G₀ s r₀).1)
        (fun s ↦ (charState d ν R hR F₀ G₀ s r₀).2.1) t = plasmaRiccatiM22 d ν Fc Gc t := by
      ext i j; simp only [plasmaRiccatiM22_apply, ← (hcs_eq t ht.1).1, ← (hcs_eq t ht.1).2]
    have h := hQP_v t ht; rwa [hM_eq] at h
  dsimp only at hQv0 hPv0
  have huniq := blockLinear_unique_on_ordConnected ordConnected_Icc ⟨le_rfl, hT⟩
    (fun t ht ↦ ((hFG t ht.1).1.mono hsub).continuousWithinAt)
    (fun t ht ↦ ((hFG t ht.1).2.mono hsub).continuousWithinAt) hQP_v' hQP_aux
    (by rw [hQv0]; ext i j; fin_cases i; fin_cases j; simp [Qaux, q])
    (by rw [hPv0]; ext i j; fin_cases i <;> fin_cases j <;> simp [Paux, q, hu0, hv0]) T ⟨hT, le_rfl⟩
  have hQ : radonQ d ν R hR F₀ G₀ F₀' G₀' T r₀ = q T := by
    simpa [Qaux] using congrFun (congrFun huniq.1 0) 0
  have hq : 0 < q T := Real.exp_pos _
  exact ⟨hQ ▸ hq,
    by rw [show radonP1 d ν R hR F₀ G₀ F₀' G₀' T r₀ = q T * u T by
        simpa [Paux] using congrFun (congrFun huniq.2 0) 0, hQ, mul_div_cancel_left₀ _ hq.ne'],
    by rw [show radonP2 d ν R hR F₀ G₀ F₀' G₀' T r₀ = q T * v T by
        simpa [Paux] using congrFun (congrFun huniq.2 1) 0, hQ, mul_div_cancel_left₀ _ hq.ne']⟩

private theorem smallData_char_bounds {d : ℕ} (hd : 1 ≤ d) {ν ε₀ C₂ δ R₀ R : ℝ}
    (hν₀ : 0 < ν) (hε₀ : 0 < ε₀) (hC₂ : 0 < C₂) (hδ_nn : 0 ≤ δ) (hδ_lt : δ < ε₀)
    (hR₀_eq : R₀ = C₂ * (6 * ε₀)) (hR_eq : R = R₀ + 1) (hR : 0 < R)
    (hδ_prod : (1 + (d : ℝ)) * C₂ * (6 * δ) < 1)
    {F₀ G₀ F₀' G₀' Fc Gc u v : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hFc0 : Fc 0 = F₀ r₀) (hGc0 : Gc 0 = G₀ r₀) (hu0 : u 0 = r₀ * F₀' r₀) (hv0 : v 0 = r₀ * G₀' r₀)
    (hFG : IsCharacteristicFG d ν Fc Gc (Ici 0)) (huv : IsPerturbedDivODE d ν Fc Gc u v (Ici 0))
    (hS₀ : |Fc 0| + |Gc 0| + |u 0| + |v 0| ≤ 6 * δ) (hinit_r : r₀ * (|F₀ r₀| + |G₀ r₀|) ≤ 2 * ε₀)
    (hdec4 : ∀ t ∈ Ici (0 : ℝ), Gc t < 1 / (d : ℝ) ∧
      |Fc t| + |Gc t| + |u t| + |v t| ≤
        C₂ * Real.exp (-(ν / 2) * t) * (|Fc 0| + |Gc 0| + |u 0| + |v 0|))
    (hdec2 : ∀ t ∈ Ici (0 : ℝ),
      |Fc t| + |Gc t| ≤ C₂ * Real.exp (-(ν / 2) * t) * (|F₀ r₀| + |G₀ r₀|)) :
    ∀ t ∈ Ici (0 : ℝ),
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 ≤ R₀ ^ 2 ∧
      0 < radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ ∧
      SmallDataCharBound d ν R ((6 + 2 * Real.exp ((2 / ν) * R₀)) * C₂ * ε₀) hR
        F₀ G₀ F₀' G₀' t r₀ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hR₀ : 0 < R₀ := by rw [hR₀_eq]; positivity
  have hR₀_sq_lt : R₀ ^ 2 < R ^ 2 := by rw [hR_eq]; nlinarith only [hR₀]
  have hFG_sq_le : ∀ t ∈ Ici (0 : ℝ), Fc t ^ 2 + Gc t ^ 2 ≤ R₀ ^ 2 := fun t ht ↦ by
    have hexp1 : Real.exp (-(ν / 2) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [hν₀, show (0 : ℝ) ≤ t from ht])
    have hsum : |Fc t| + |Gc t| ≤ R₀ := calc
      |Fc t| + |Gc t| ≤ |Fc t| + |Gc t| + |u t| + |v t| := by
          linarith [abs_nonneg (u t), abs_nonneg (v t)]
      _ ≤ C₂ * Real.exp (-(ν / 2) * t) * (|Fc 0| + |Gc 0| + |u 0| + |v 0|) := (hdec4 t ht).2
      _ ≤ C₂ * 1 * (6 * ε₀) := by gcongr; linarith only [hS₀, hδ_lt]
      _ = R₀ := by rw [hR₀_eq]; ring
    nlinarith only [hsum, sq_abs (Fc t), sq_abs (Gc t), abs_nonneg (Fc t), abs_nonneg (Gc t)]
  have hcs_eq : ∀ t ∈ Ici (0 : ℝ),
      Fc t = (charState d ν R hR F₀ G₀ t r₀).1 ∧ Gc t = (charState d ν R hR F₀ G₀ t r₀).2.1 :=
    fun t ht ↦ by
      simpa only [charState_apply, hFc0, hGc0] using isCharacteristicFG_eq_smoothPlasmaFlow hR
        ordConnected_Ici le_rfl hFG (fun s hs ↦ (hFG_sq_le s hs).trans hR₀_sq_lt.le) t ht
  have hball_lt : ∀ t ∈ Ici (0 : ℝ),
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2 :=
    fun t ht ↦ by
      rw [← (hcs_eq t ht).1, ← (hcs_eq t ht).2]; exact (hFG_sq_le t ht).trans_lt hR₀_sq_lt
  have hint_le : ∀ t ∈ Ici (0 : ℝ), (charState d ν R hR F₀ G₀ t r₀).2.2 ≤ (2 / ν) * R₀ := by
    have hderiv_int := (smoothPlasmaFlow_isCharacteristicFG (d := d) (ν := ν) hR
      (z₀ := (F₀ r₀, G₀ r₀, 0)) (J := Ici 0)
      (fun s hs ↦ by rw [← charState_apply]; exact (hball_lt s hs).le)).2
    let ψ : ℝ → ℝ := fun s ↦ (smoothPlasmaFlow d ν R hR (F₀ r₀, G₀ r₀, 0) s).2.2 +
      ((2 / ν) * R₀) * Real.exp (-(ν / 2) * s)
    have hψ_deriv : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt ψ (Fc s - R₀ * Real.exp (-(ν / 2) * s)) (Ici 0) s := fun s hs ↦ by
      have h1 := hderiv_int s hs; rw [← charState_apply, ← (hcs_eq s hs).1] at h1
      have h2 := (((hasDerivAt_id s).const_mul (-(ν / 2))).exp.const_mul ((2 / ν) * R₀)).congr_deriv
        (show ((2 / ν) * R₀) * (Real.exp (-(ν / 2) * id s) * (-(ν / 2) * 1)) =
          -R₀ * Real.exp (-(ν / 2) * s) by simp only [id_eq]; field_simp [hν₀.ne'])
      exact (h1.fun_add h2.hasDerivWithinAt).congr_deriv (by ring)
    have hψ_anti : AntitoneOn ψ (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs ↦ (hψ_deriv s hs).continuousWithinAt)
        (fun s hs ↦ ((hψ_deriv s (interior_subset hs)).hasDerivAt
          (mem_interior_iff_mem_nhds.mp hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [((hψ_deriv s (interior_subset hs)).hasDerivAt
            (mem_interior_iff_mem_nhds.mp hs)).deriv]
          have hFc_le : Fc s ≤ R₀ * Real.exp (-(ν / 2) * s) := calc
            Fc s ≤ |Fc s| := le_abs_self _
            _ ≤ |Fc s| + |Gc s| + |u s| + |v s| := by
                linarith [abs_nonneg (Gc s), abs_nonneg (u s), abs_nonneg (v s)]
            _ ≤ C₂ * Real.exp (-(ν / 2) * s) * (|Fc 0| + |Gc 0| + |u 0| + |v 0|) :=
                (hdec4 s (interior_subset hs)).2
            _ ≤ C₂ * Real.exp (-(ν / 2) * s) * (6 * ε₀) := by gcongr; linarith only [hS₀, hδ_lt]
            _ = R₀ * Real.exp (-(ν / 2) * s) := by rw [hR₀_eq]; ring
          linarith only [hFc_le])
    intro t ht; rw [charState_apply]
    have hle := hψ_anti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    have hψ0 : ψ 0 = (2 / ν) * R₀ := by simp [ψ, smoothPlasmaFlow_zero]
    linarith only [hle, hψ0, show 0 ≤ ((2 / ν) * R₀) * Real.exp (-(ν / 2) * t) by positivity]
  intro t ht
  obtain ⟨hQt, hP1_eq, hP2_eq⟩ := radonQ_pos_and_ratio_of_perturbedDiv hR ht hFG huv hu0 hv0
    hball_lt hcs_eq
  have hexp1 : Real.exp (-(ν / 2) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [hν₀, show (0 : ℝ) ≤ t from ht])
  have h4bound : |Fc t| + |Gc t| + |u t| + |v t| ≤ C₂ * Real.exp (-(ν / 2) * t) * (6 * δ) :=
    (hdec4 t ht).2.trans (by gcongr)
  have hdiv_lt : |(d : ℝ) * Gc t + v t| < 1 := calc
    |(d : ℝ) * Gc t + v t| ≤ (d : ℝ) * |Gc t| + |v t| := by
        simpa [abs_mul, abs_of_nonneg hd_pos.le] using abs_add_le ((d : ℝ) * Gc t) (v t)
    _ ≤ (1 + (d : ℝ)) * (|Fc t| + |Gc t| + |u t| + |v t|) := by
        nlinarith only [hd_pos, abs_nonneg (Fc t), abs_nonneg (Gc t), abs_nonneg (u t),
          abs_nonneg (v t)]
    _ ≤ (1 + (d : ℝ)) * (C₂ * Real.exp (-(ν / 2) * t) * (6 * δ)) :=
        mul_le_mul_of_nonneg_left h4bound (by positivity)
    _ ≤ (1 + (d : ℝ)) * (C₂ * 1 * (6 * δ)) := by gcongr
    _ < 1 := by linarith only [hδ_prod]
  have hrad_le : charRadius d ν R hR F₀ G₀ t r₀ ≤ r₀ * Real.exp ((2 / ν) * R₀) := by
    rw [charRadius_apply]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hint_le t ht)) hr₀
  have hrad_prod : charRadius d ν R hR F₀ G₀ t r₀ * (|Fc t| + |Gc t|) ≤
      2 * Real.exp ((2 / ν) * R₀) * C₂ * ε₀ * Real.exp (-(ν / 2) * t) := calc
    charRadius d ν R hR F₀ G₀ t r₀ * (|Fc t| + |Gc t|)
        ≤ (r₀ * Real.exp ((2 / ν) * R₀)) * (C₂ * Real.exp (-(ν / 2) * t) * (|F₀ r₀| + |G₀ r₀|)) :=
          mul_le_mul hrad_le (hdec2 t ht) (by positivity) (by positivity)
    _ = Real.exp ((2 / ν) * R₀) * C₂ * Real.exp (-(ν / 2) * t) * (r₀ * (|F₀ r₀| + |G₀ r₀|)) := by
          ring
    _ ≤ Real.exp ((2 / ν) * R₀) * C₂ * Real.exp (-(ν / 2) * t) * (2 * ε₀) := by gcongr
    _ = 2 * Real.exp ((2 / ν) * R₀) * C₂ * ε₀ * Real.exp (-(ν / 2) * t) := by ring
  have h4b : |Fc t| + |Gc t| + |u t| + |v t| ≤ C₂ * Real.exp (-(ν / 2) * t) * (6 * ε₀) :=
    h4bound.trans (by gcongr)
  unfold SmallDataCharBound; rw [← (hcs_eq t ht).1, ← (hcs_eq t ht).2, hP1_eq, hP2_eq]
  exact ⟨hFG_sq_le t ht, hQt, (hdec4 t ht).1, hdiv_lt, by linarith only [hrad_prod, h4b]⟩

private theorem smallData_flow_package {d : ℕ} (hd : 1 ≤ d) {ν : ℝ} (hν₀ : 0 < ν) (hν₂ : ν < 2) :
    ∃ ε > 0, ∃ C > 0, ∃ (R : ℝ) (hR : 0 < R), ∀ {F₀ G₀ F₀' G₀' : ℝ → ℝ},
      (∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r) →
      (∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r) →
      BddAbove (Set.range (c1RadialDensity d F₀ G₀)) →
      sSup (Set.range (c1RadialDensity d F₀ G₀)) < ε →
      ∃ δ_t > 0,
        (∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ioi (-δ_t),
          (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2 ∧
          0 < radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀) ∧
        (∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
          SmallDataCharBound d ν R C hR F₀ G₀ F₀' G₀' t r₀) := by
  obtain ⟨ε₁, hε₁, hex⟩ := exists_global_fourVar_sol hd hν₀ hν₂
  obtain ⟨ε₂, hε₂, C₂, hC₂, hdec⟩ := smallData_fourVar_decay hd hν₀ hν₂
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let ε₀ : ℝ := min ε₁ ε₂; have hε₀ : 0 < ε₀ := lt_min hε₁ hε₂
  let R₀ : ℝ := C₂ * (6 * ε₀); have hR₀ : 0 < R₀ := by positivity
  let R : ℝ := R₀ + 1; have hR : 0 < R := by dsimp only [R]; linarith only [hR₀]
  let C : ℝ := (6 + 2 * Real.exp ((2 / ν) * R₀)) * C₂ * ε₀
  let ε : ℝ := min (ε₀ / Real.sqrt 10) (1 / (2 * ((1 + (d : ℝ)) * C₂ * 6)))
  refine ⟨ε, lt_min (by positivity) (by positivity), C, by positivity, R, hR,
    fun {F₀ G₀ F₀' G₀'} hF₀ hG₀ hbdd hsmall ↦ ?_⟩
  set δ := sSup (Set.range (c1RadialDensity d F₀ G₀))
  have hδ_nn : 0 ≤ δ := (by rw [c1RadialDensity_def]; positivity :
    0 ≤ c1RadialDensity d F₀ G₀ 0).trans (le_csSup hbdd (mem_range_self 0))
  have hδ_lt_div : δ < ε₀ / Real.sqrt 10 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hδ_lt_ε₀ : δ < ε₀ := hδ_lt_div.trans_le (div_le_self hε₀.le
    ((Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt (by norm_num))))
  have h10 : 10 * δ ^ 2 < ε₀ ^ 2 := by
    have hlt : δ * Real.sqrt 10 < ε₀ := (lt_div_iff₀ (by positivity)).mp hδ_lt_div
    have hsq : (δ * Real.sqrt 10) ^ 2 < ε₀ ^ 2 := by
      nlinarith only [hlt, mul_nonneg hδ_nn (Real.sqrt_nonneg 10), hε₀]
    calc 10 * δ ^ 2 = (δ * Real.sqrt 10) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      _ < ε₀ ^ 2 := hsq
  have hδ_prod : (1 + (d : ℝ)) * C₂ * (6 * δ) < 1 := by
    have h1 : δ * (2 * ((1 + (d : ℝ)) * C₂ * 6)) < 1 :=
      (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hsmall (min_le_right _ _))
    linarith only [h1]
  have hchar : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 ≤ R₀ ^ 2 ∧
      0 < radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ ∧
      SmallDataCharBound d ν R C hR F₀ G₀ F₀' G₀' t r₀ := fun r₀ hr₀ ↦ by
    have hbδ := radial_c1_perturb_bound_of_ici hd hF₀ hG₀ hbdd (le_refl δ) hr₀
    have hinit_ε₀ : F₀ r₀ ^ 2 + G₀ r₀ ^ 2 + (r₀ * F₀' r₀) ^ 2 + (r₀ * G₀' r₀) ^ 2 < ε₀ ^ 2 :=
      hbδ.2.2.2.2.1.trans_lt h10
    obtain ⟨Fc, Gc, u, v, hFc0, hGc0, hu0, hv0, hFG, huv⟩ := hex (hinit_ε₀.trans_le
      (by nlinarith only [hε₀, hε₁, min_le_left ε₁ ε₂]))
    have hinit_ε₂ : Fc 0 ^ 2 + Gc 0 ^ 2 + u 0 ^ 2 + v 0 ^ 2 < ε₂ ^ 2 := by
      rw [hFc0, hGc0, hu0, hv0]
      exact hinit_ε₀.trans_le (by nlinarith only [hε₀, hε₂, min_le_right ε₁ ε₂])
    have huv0 : IsPerturbedDivODE d ν Fc Gc (fun _ ↦ 0) (fun _ ↦ 0) (Ici 0) :=
      fun t _ ↦ ⟨by simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ),
        by simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)⟩
    have hdec2 := hdec hFG huv0 ((show Fc 0 ^ 2 + Gc 0 ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤
        Fc 0 ^ 2 + Gc 0 ^ 2 + u 0 ^ 2 + v 0 ^ 2 by
      nlinarith only [sq_nonneg (u 0), sq_nonneg (v 0)]).trans_lt hinit_ε₂)
    exact smallData_char_bounds hd hν₀ hε₀ hC₂ hδ_nn hδ_lt_ε₀ rfl rfl hR hδ_prod hr₀
      hFc0 hGc0 hu0 hv0 hFG huv
      (by rw [hFc0, hGc0, hu0, hv0]; linarith only [hbδ.1, hbδ.2.1, hbδ.2.2.1, hbδ.2.2.2.1])
      (by linarith only [hbδ.2.2.2.2.2.1, hbδ.2.2.2.2.2.2, hδ_lt_ε₀])
      (hdec hFG huv hinit_ε₂)
      (fun t ht ↦ by simpa only [abs_zero, add_zero, hFc0, hGc0] using (hdec2 t ht).2)
  obtain ⟨δ_t, hδ_t, hleft⟩ := extend_ball_and_radonQ_left (d := d) (ν := ν) (R := R) (R₀ := R₀)
    (B := 2 * δ) hR hR₀.le (by dsimp only [R]; linarith only [hR₀]) (by positivity)
    (fun r₀ hr₀ ↦ by
      simpa only [charState_apply, smoothPlasmaFlow_zero] using (hchar r₀ hr₀ 0 le_rfl).1)
    (fun r₀ hr₀ ↦ let hb := radial_c1_perturb_bound_of_ici hd hF₀ hG₀ hbdd (le_refl δ) hr₀
      ⟨hb.2.2.1, hb.2.2.2.1⟩)
  refine ⟨δ_t, hδ_t, fun r₀ hr₀ t ht ↦ ?_, fun r₀ hr₀ t ht ↦ (hchar r₀ hr₀ t ht).2.2⟩
  rcases le_total t 0 with ht0 | ht0
  · exact hleft r₀ hr₀ t ⟨le_of_lt ht, ht0⟩
  · exact ⟨(hchar r₀ hr₀ t ht0).1.trans_lt (by dsimp only [R]; nlinarith only [hR₀]),
      (hchar r₀ hr₀ t ht0).2.1⟩

private theorem smallData_pointwise_bounds {d : ℕ} {ν R C : ℝ} (hR : 0 < R)
    {F₀ G₀ F₀' G₀' : ℝ → ℝ} {F G F_r G_r r₀Inv : ℝ → ℝ → ℝ}
    (hderiv : ∀ t ∈ Ici (0 : ℝ), ∀ r ∈ Ici (0 : ℝ),
      HasDerivWithinAt (F t) (F_r t r) (Ici 0) r ∧ HasDerivWithinAt (G t) (G_r t r) (Ici 0) r)
    (hcorr : ∀ t ∈ Ici (0 : ℝ), ∀ r ∈ Ici (0 : ℝ),
      let r₀ := r₀Inv t r
      0 ≤ r₀ ∧ charRadius d ν R hR F₀ G₀ t r₀ = r ∧
      F t r = (charState d ν R hR F₀ G₀ t r₀).1 ∧ G t r = (charState d ν R hR F₀ G₀ t r₀).2.1 ∧
      r * F_r t r = radonP1 d ν R hR F₀ G₀ F₀' G₀' t r₀ / radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ ∧
      r * G_r t r = radonP2 d ν R hR F₀ G₀ F₀' G₀' t r₀ / radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀)
    (hflow : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      SmallDataCharBound d ν R C hR F₀ G₀ F₀' G₀' t r₀) :
    ∀ t ∈ Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      G t ‖x‖ < 1 / (d : ℝ) ∧ 0 < 1 - euclidDiv (radialField (d := d) (G t)) x ∧
      c1RadialDensity d (F t) (G t) x ≤ C * Real.exp (-(ν / 2) * t) := by
  intro t ht x; set r := ‖x‖
  obtain ⟨hr₀, hrad, hF_eq, hG_eq, hFr_eq, hGr_eq⟩ := hcorr t ht r (norm_nonneg x)
  obtain ⟨hG_lt, hdiv_lt, hc1_le⟩ := hflow (r₀Inv t r) hr₀ t ht
  obtain ⟨hFm, hFc, hFd⟩ := radial_max_zero_aux (d := d) (fun s hs ↦ (hderiv t ht s hs).1)
  obtain ⟨hGm, hGc, hGd⟩ := radial_max_zero_aux (d := d) (fun s hs ↦ (hderiv t ht s hs).2)
  have hDF : ‖fderiv ℝ (radialField (d := d) (F t)) x‖ ≤ |F t r| + |r * F_r t r| := by
    simpa [hFm, r] using norm_fderiv_radialField_le hFc hFd x
  have hDG : ‖fderiv ℝ (radialField (d := d) (G t)) x‖ ≤ |G t r| + |r * G_r t r| := by
    simpa [hGm, r] using norm_fderiv_radialField_le hGc hGd x
  have hdiv_sub : euclidDiv (radialField (d := d) (G t)) x - (d : ℝ) * G t r = r * G_r t r := by
    simpa [hGm, r] using euclidDiv_radialField_sub_eq hGc hGd (x := x)
  refine ⟨hG_eq.symm ▸ hG_lt, ?_, ?_⟩
  · rw [show euclidDiv (radialField (d := d) (G t)) x = (d : ℝ) * G t r + r * G_r t r by
      linarith only [hdiv_sub], hG_eq, hGr_eq]
    linarith only [hdiv_lt, le_abs_self ((d : ℝ) * (charState d ν R hR F₀ G₀ t (r₀Inv t r)).2.1 +
      radonP2 d ν R hR F₀ G₀ F₀' G₀' t (r₀Inv t r) / radonQ d ν R hR F₀ G₀ F₀' G₀' t (r₀Inv t r))]
  · rw [c1RadialDensity_def, radialField_apply, radialField_apply, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_comm |F t ‖x‖|, mul_comm |G t ‖x‖|]
    rw [hrad, ← hF_eq, ← hG_eq, ← hFr_eq, ← hGr_eq] at hc1_le; linarith only [hDF, hDG, hc1_le]

/-- **Theorem 1 (`\label{T1}`, `\eqref{T1CD}`, `\eqref{T1ass}`)**: for any spatial dimension
`1 ≤ d` and small friction `0 < ν < 2`, there exist `ε > 0` and `C > 0` such that for any `C¹`
radial initial profiles `(F₀, G₀)` on `[0, ∞)` with spatial `C¹` norm `< ε`, there exists a global
`C¹` radial solution `(F, G)` of both the radial cold-plasma PDE `\eqref{FGr}` on `[0, ∞) × (0, ∞)`
and the full Eulerian cold-plasma PDE `\eqref{4}` on `[0, ∞) × ℝ^d`, preserving `G < 1 / d`,
strictly positive density `0 < 1 - div E`, and full spatial `C¹` exponential decay
`c1RadialDensity d (F t) (G t) x ≤ C exp(-(ν / 2) t)` uniformly across all `t ≥ 0` and `x ∈ ℝ^d`. -/
theorem theorem1_smallData_global {d : ℕ} (hd : 1 ≤ d) {ν : ℝ} (hν₀ : 0 < ν) (hν₂ : ν < 2) :
    ∃ ε > 0, ∃ C > 0, ∀ {F₀ G₀ F₀' G₀' : ℝ → ℝ},
      (∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r) →
      ContinuousOn F₀' (Ici 0) →
      (∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r) →
      ContinuousOn G₀' (Ici 0) →
      BddAbove (Set.range (c1RadialDensity d F₀ G₀)) →
      sSup (Set.range (c1RadialDensity d F₀ G₀)) < ε →
      ∃ F G F_r G_r : ℝ → ℝ → ℝ,
        let V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
          fun t ↦ radialField (d := d) (F t)
        let E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
          fun t ↦ radialField (d := d) (G t)
        ((∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
          V 0 = radialField (d := d) F₀ ∧ E 0 = radialField (d := d) G₀) ∧
        IsRadialColdPlasmaSol d ν F G F_r G_r (Ici 0) (Ioi 0) ∧
        IsColdPlasmaSol ν V E (Ici 0) Set.univ ∧
        (∀ t ∈ Ici (0 : ℝ), ContDiff ℝ 1 (V t) ∧ ContDiff ℝ 1 (E t)) ∧
        (∀ t ∈ Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
          G t ‖x‖ < 1 / (d : ℝ) ∧ 0 < 1 - euclidDiv (E t) x ∧
          c1RadialDensity d (F t) (G t) x ≤ C * Real.exp (-(ν / 2) * t)) := by
  obtain ⟨ε, hε, C, hC, R, hR, hpkg⟩ := smallData_flow_package hd hν₀ hν₂
  refine ⟨ε, hε, C, hC, fun {F₀ G₀ F₀' G₀'} hF₀ hF₀' hG₀ hG₀' hbdd hsmall ↦ ?_⟩
  obtain ⟨δ_t, hδ_t, hopen, hflow⟩ := hpkg hF₀ hG₀ hbdd hsmall
  obtain ⟨F, G, F_r, G_r, r₀Inv, hinit, hradSol, hcpSol, hcd1, hderiv, hcorr⟩ :=
    exists_radialColdPlasmaSol_of_flow (d := d) (ν := ν) (R := R) hR
      (J_open := Ioi (-δ_t)) (I := Ici 0) isOpen_Ioi ordConnected_Ioi
      (show (0 : ℝ) ∈ Ioi (-δ_t) by simp [hδ_t])
      (fun t ht ↦ lt_of_lt_of_le (neg_lt_zero.mpr hδ_t) ht) hF₀ hF₀' hG₀ hG₀'
      (fun r₀ hr₀ t ht ↦ (hopen r₀ hr₀ t ht).1) (fun r₀ hr₀ t ht ↦ (hopen r₀ hr₀ t ht).2)
  exact ⟨F, G, F_r, G_r, hinit, hradSol, hcpSol, hcd1,
    smallData_pointwise_bounds hR hderiv hcorr hflow⟩

/-- **Theorem 1 Euler–Poisson reformulation (`\label{T1}`, `\eqref{EP}`)**: under the small-data
threshold of Theorem 1 and `C²` radial initial profiles `(F₀, G₀)` on `[0, ∞)` (`\eqref{CD1}`),
the global radial solution `(F, G)` defines a classical full-space solution
`(n, V, ∇Φ) = (1 - div E, V, -E)` of the repulsive Euler–Poisson system `IsEulerPoissonSol` on
`[0, ∞) × ℝ^d` with strictly positive electron density `n > 0` and uniform spatial `C¹`
exponential decay `c1RadialDensity d (F t) (G t) x ≤ C exp(-(ν / 2) t)`. -/
theorem theorem1_smallData_eulerPoisson {d : ℕ} (hd : 1 ≤ d) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₂ : ν < 2) :
    ∃ ε > 0, ∃ C > 0, ∀ {F₀ G₀ F₀' G₀' F₀'' G₀'' : ℝ → ℝ},
      (∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r) →
      (∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀' (F₀'' r) (Ici 0) r) →
      ContinuousOn F₀'' (Ici 0) →
      (∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r) →
      (∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀' (G₀'' r) (Ici 0) r) →
      ContinuousOn G₀'' (Ici 0) →
      BddAbove (Set.range (c1RadialDensity d F₀ G₀)) →
      sSup (Set.range (c1RadialDensity d F₀ G₀)) < ε →
      ∃ F G F_r G_r : ℝ → ℝ → ℝ,
        let V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
          fun t ↦ radialField (d := d) (F t)
        let E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
          fun t ↦ radialField (d := d) (G t)
        ((∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
          V 0 = radialField (d := d) F₀ ∧ E 0 = radialField (d := d) G₀) ∧
        IsRadialColdPlasmaSol d ν F G F_r G_r (Ici 0) (Ioi 0) ∧
        IsColdPlasmaSol ν V E (Ici 0) Set.univ ∧
        IsEulerPoissonSol ν (fun t x ↦ 1 - euclidDiv (E t) x) V
          (fun t ↦ radialPotential (d := d) (G t)) (fun t x ↦ -E t x) (Ici 0) Set.univ ∧
        (∀ t ∈ Ici (0 : ℝ), ContDiff ℝ 1 (V t) ∧ ContDiff ℝ 1 (E t)) ∧
        (∀ t ∈ Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
          G t ‖x‖ < 1 / (d : ℝ) ∧ 0 < 1 - euclidDiv (E t) x ∧
          c1RadialDensity d (F t) (G t) x ≤ C * Real.exp (-(ν / 2) * t)) := by
  obtain ⟨ε, hε, C, hC, R, hR, hpkg⟩ := smallData_flow_package hd hν₀ hν₂
  refine ⟨ε, hε, C, hC,
    fun {F₀ G₀ F₀' G₀' F₀'' G₀''} hF₀ hF₀' hF₀'' hG₀ hG₀' hG₀'' hbdd hsmall ↦ ?_⟩
  obtain ⟨δ_t, hδ_t, hopen, hflow⟩ := hpkg hF₀ hG₀ hbdd hsmall
  obtain ⟨F, G, F_r, G_r, r₀Inv, hinit, hradSol, hcpSol, hepSol, _, _, hcd1, hderiv, hcorr⟩ :=
    exists_eulerPoissonSol_of_flow (d := d) (ν := ν) (R := R) hR
      (J_open := Ioi (-δ_t)) (I := Ici 0) isOpen_Ioi ordConnected_Ioi
      (show (0 : ℝ) ∈ Ioi (-δ_t) by simp [hδ_t])
      (fun t ht ↦ lt_of_lt_of_le (neg_lt_zero.mpr hδ_t) ht) hF₀ hF₀' hF₀'' hG₀ hG₀' hG₀''
      (fun r₀ hr₀ t ht ↦ (hopen r₀ hr₀ t ht).1) (fun r₀ hr₀ t ht ↦ (hopen r₀ hr₀ t ht).2)
  exact ⟨F, G, F_r, G_r, hinit, hradSol, hcpSol, hepSol, hcd1,
    smallData_pointwise_bounds hR hderiv hcorr hflow⟩

end Theorem1

end Papers.arxiv_2301_00782

end
