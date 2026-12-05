module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v1), https://arxiv.org/abs/2302.05108v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05108.MultiphaseTheorem
public import Papers.arxiv_2302_05108.PoleReduction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Periodic Hilbert Transform `(1.1c)`, Fourier Equivalence, and Cotangent Kernel Evaluation

Formalizes the periodic principal value Hilbert transform `(1.1c)` on `(-L, L)` and its
globally defined centered representation for `2L`-periodic functions, evaluates both `(1.1b)`
and `(1.1c)` on Fourier modes and trigonometric polynomials, evaluates both operators on the
cotangent derivative poles `cotKernelDeriv` and `(|u|^2)_x` for the pole ansatz `(4.2)`, and
establishes the commensurable periodicity of Remark 2.1.

## Main declarations

- `Papers.arxiv_2302_05108.periodicHilbertPV`, `HasPeriodicHilbertPVAt`: periodic principal
  value Hilbert transform `(1.1c)` on `x ∈ (-L, L)`.
- `Papers.arxiv_2302_05108.periodicHilbertPVCentered`, `HasPeriodicHilbertPVCenteredAt`:
  centered symmetric representation valid for all `x ∈ ℝ`.
- `Papers.arxiv_2302_05108.periodicHilbertPV_eq_shifted_of_periodic`: equivalence of `(1.1c)`
  with the centered integral for `2L`-periodic continuous functions.
- `Papers.arxiv_2302_05108.sin_sum_dirichlet_identity`: trigonometric identity for
  `\sum_{m=1}^N \sin(m \theta)`.
- `Papers.arxiv_2302_05108.periodicHilbertPV_fourierMode`,
  `Papers.arxiv_2302_05108.matsunoHilbertPV_fourierMode`,
  `Papers.arxiv_2302_05108.matsunoHilbertPV_eq_periodicHilbertPV_of_trigPoly`: Fourier action
  and agreement of `(1.1b)` and `(1.1c)` on trigonometric polynomials.
- `Papers.arxiv_2302_05108.matsunoHilbertPV_normSq_deriv_periodicPoleAnsatz`,
  `Papers.arxiv_2302_05108.periodicHilbertPVCentered_normSq_deriv_periodicPoleAnsatz`,
  `Papers.arxiv_2302_05108.periodicHilbertPV_normSq_deriv_periodicPoleAnsatz`: Hilbert
  transform of `(|u|^2)_x` for the periodic pole ansatz `(4.2)`.
- `Papers.arxiv_2302_05108.nPhaseSol_periodic_of_commensurable`: Remark 2.1 periodicity under
  commensurable wavenumbers `p_j - q_j = 2 \pi m_j / L`.

## Source correspondence

- `preprintR.tex` (`arXiv:2302.05108v1`):
  Section 1.1 (`(1.1b)`–`(1.1c)` and trigonometric equivalence), Remark 2.1, and
  Section 4.1 (`(4.2)`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_05108

open Complex Filter MeasureTheory intervalIntegral Topology Finset

public section

noncomputable section

/-! ### Periodic principal value Hilbert transform `(1.1c)` and centered representation -/

/-- Periodic principal value Hilbert transform `(1.1c)` on `x ∈ (-L, L)` for `2L`-periodic
functions:
`H u(x) = (1 / (2L)) P \int_{-L}^L \cot(\pi (y - x) / (2L)) u(y)\,dy`. -/
def periodicHilbertPV (L : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
    ((2 * L : ℝ) : ℂ)⁻¹ *
      ((∫ y in (-L)..(x - δ),
          Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y) +
        (∫ y in (x + δ)..L,
          Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y))

theorem periodicHilbertPV_def :
    periodicHilbertPV = fun (L : ℝ) (u : ℝ → ℂ) (x : ℝ) ↦
      limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
        ((2 * L : ℝ) : ℂ)⁻¹ *
          ((∫ y in (-L)..(x - δ),
              Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y) +
            (∫ y in (x + δ)..L,
              Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y)) := by
  unfold periodicHilbertPV; rfl

@[simp]
theorem periodicHilbertPV_apply (L : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    periodicHilbertPV L u x =
      limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
        ((2 * L : ℝ) : ℂ)⁻¹ *
          ((∫ y in (-L)..(x - δ),
              Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y) +
            (∫ y in (x + δ)..L,
              Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y)) := by
  unfold periodicHilbertPV; rfl

/-- Convergence of the principal value limit defining `periodicHilbertPV L u x` to `val`. -/
def HasPeriodicHilbertPVAt (L : ℝ) (u : ℝ → ℂ) (x : ℝ) (val : ℂ) : Prop :=
  Tendsto (fun δ : ℝ ↦
    ((2 * L : ℝ) : ℂ)⁻¹ *
      ((∫ y in (-L)..(x - δ),
          Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y) +
        (∫ y in (x + δ)..L,
          Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y)))
    (𝓝[>] 0) (𝓝 val)

theorem HasPeriodicHilbertPVAt_def :
    HasPeriodicHilbertPVAt = fun (L : ℝ) (u : ℝ → ℂ) (x : ℝ) (val : ℂ) ↦
      Tendsto (fun δ : ℝ ↦
        ((2 * L : ℝ) : ℂ)⁻¹ *
          ((∫ y in (-L)..(x - δ),
              Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y) +
            (∫ y in (x + δ)..L,
              Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y)))
        (𝓝[>] 0) (𝓝 val) := by unfold HasPeriodicHilbertPVAt; rfl

theorem HasPeriodicHilbertPVAt.eq {L : ℝ} {u : ℝ → ℂ} {x : ℝ} {val : ℂ}
    (h : HasPeriodicHilbertPVAt L u x val) : periodicHilbertPV L u x = val := by
  rw [periodicHilbertPV_apply]; exact h.limUnder_eq

/-- Centered symmetric periodic Hilbert transform
`(1 / (2L)) P \int_0^L \cot(\pi t / (2L)) (u(x + t) - u(x - t))\,dt`, defined for all
`x : ℝ`. -/
def periodicHilbertPVCentered (L : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
    ((2 * L : ℝ) : ℂ)⁻¹ *
      ∫ t in δ..L,
        Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) * (u (x + t) - u (x - t))

theorem periodicHilbertPVCentered_def :
    periodicHilbertPVCentered = fun (L : ℝ) (u : ℝ → ℂ) (x : ℝ) ↦
      limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
        ((2 * L : ℝ) : ℂ)⁻¹ *
          ∫ t in δ..L,
            Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
              (u (x + t) - u (x - t)) := by unfold periodicHilbertPVCentered; rfl

@[simp]
theorem periodicHilbertPVCentered_apply (L : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    periodicHilbertPVCentered L u x =
      limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
        ((2 * L : ℝ) : ℂ)⁻¹ *
          ∫ t in δ..L,
            Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
              (u (x + t) - u (x - t)) := by unfold periodicHilbertPVCentered; rfl

/-- Convergence of `periodicHilbertPVCentered L u x` to `val`. -/
def HasPeriodicHilbertPVCenteredAt (L : ℝ) (u : ℝ → ℂ) (x : ℝ) (val : ℂ) : Prop :=
  Tendsto (fun δ : ℝ ↦
    ((2 * L : ℝ) : ℂ)⁻¹ *
      ∫ t in δ..L,
        Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) * (u (x + t) - u (x - t)))
    (𝓝[>] 0) (𝓝 val)

theorem HasPeriodicHilbertPVCenteredAt_def :
    HasPeriodicHilbertPVCenteredAt = fun (L : ℝ) (u : ℝ → ℂ) (x : ℝ) (val : ℂ) ↦
      Tendsto (fun δ : ℝ ↦
        ((2 * L : ℝ) : ℂ)⁻¹ *
          ∫ t in δ..L,
            Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
              (u (x + t) - u (x - t)))
        (𝓝[>] 0) (𝓝 val) := by unfold HasPeriodicHilbertPVCenteredAt; rfl

theorem HasPeriodicHilbertPVCenteredAt.eq {L : ℝ} {u : ℝ → ℂ} {x : ℝ} {val : ℂ}
    (h : HasPeriodicHilbertPVCenteredAt L u x val) :
    periodicHilbertPVCentered L u x = val := by
  rw [periodicHilbertPVCentered_apply]; exact h.limUnder_eq

private lemma sin_pi_div_two_mul_ne_zero {L s : ℝ} (hL : 0 < L) (hs0 : s ≠ 0)
    (hs : |s| < 2 * L) :
    Complex.sin ((Real.pi : ℂ) * (s : ℂ) / ((2 * L : ℝ) : ℂ)) ≠ 0 := by
  intro hsin
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
  have hk_re := congr_arg Complex.re hk
  simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.intCast_re, Complex.intCast_im] at hk_re
  have h2L : (2 * L : ℝ) ≠ 0 := by positivity
  have hs_eq : s = (k : ℝ) * (2 * L) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [h2L, hpi] at hk_re ⊢; linarith
  have hk_lt : |(k : ℝ)| < 1 := by
    rw [hs_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * L)] at hs
    exact (lt_div_iff₀ (by positivity : 0 < 2 * L)).mpr hs |>.trans_eq
      (div_self (by positivity))
  have hk0 : k = 0 := by
    rw [← Int.cast_abs] at hk_lt
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hk_lt)
  subst hk0; simp only [Int.cast_zero, zero_mul] at hs_eq; exact hs0 hs_eq

private lemma continuousOn_cot_pi_div_two_mul {L : ℝ} (hL : 0 < L) :
    ContinuousOn (fun s : ℝ ↦
      Complex.cot ((Real.pi : ℂ) * (s : ℂ) / ((2 * L : ℝ) : ℂ))) (Set.Ioo 0 (2 * L)) := by
  simp_rw [Complex.cot_eq_cos_div_sin]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_
  exact sin_pi_div_two_mul_ne_zero hL hs.1.ne' (abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩)

private lemma intervalIntegrable_cot_mul_left {L : ℝ} (hL : 0 < L)
    {u : ℝ → ℂ} (hu : Continuous u) {x δ : ℝ} (hx : x ∈ Set.Ioo (-L) L)
    (hδ0 : 0 < δ) (hδL : δ < L + x) :
    IntervalIntegrable (fun y : ℝ ↦
      Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y)
      volume (-L) (x - δ) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by linarith : -L ≤ x - δ)]; simp_rw [Complex.cot_eq_cos_div_sin]
  refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_)
    hu.continuousOn
  exact sin_pi_div_two_mul_ne_zero hL (by linarith [hy.2])
    (abs_lt.mpr ⟨by linarith [hy.1, hx.2], by linarith [hy.2, hx.1]⟩)

private lemma intervalIntegrable_cot_mul_right {L : ℝ} (hL : 0 < L)
    {u : ℝ → ℂ} (hu : Continuous u) {x δ : ℝ} (hx : x ∈ Set.Ioo (-L) L)
    (hδ0 : 0 < δ) (hδL : δ < L - x) :
    IntervalIntegrable (fun y : ℝ ↦
      Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y)
      volume (x + δ) L := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by linarith : x + δ ≤ L)]; simp_rw [Complex.cot_eq_cos_div_sin]
  refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ ?_)
    hu.continuousOn
  exact sin_pi_div_two_mul_ne_zero hL (by linarith [hy.1])
    (abs_lt.mpr ⟨by linarith [hy.1, hx.2], by linarith [hy.2, hx.1]⟩)

private lemma intervalIntegrable_cot_centered {L : ℝ} (hL : 0 < L)
    {u : ℝ → ℂ} (hu : Continuous u) (x : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδL : δ ≤ L) :
    IntervalIntegrable (fun t : ℝ ↦
      Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) * (u (x + t) - u (x - t)))
      volume δ L := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hδL]
  exact ((continuousOn_cot_pi_div_two_mul hL).mono fun t ht ↦ ⟨by linarith [ht.1],
    by linarith [ht.2]⟩).mul ((hu.comp (continuous_const.add continuous_id)).sub
    (hu.comp (continuous_const.sub continuous_id))).continuousOn

private lemma cot_pi_sub (z : ℂ) : Complex.cot ((Real.pi : ℂ) - z) = -Complex.cot z := by
  simp only [Complex.cot_eq_cos_div_sin, Complex.cos_pi_sub, Complex.sin_pi_sub, neg_div]

private lemma complex_cot_neg (z : ℂ) : Complex.cot (-z) = -Complex.cot z := by
  simp only [Complex.cot_eq_cos_div_sin, Complex.cos_neg, Complex.sin_neg, div_neg]

private lemma cot_ofReal_star (r : ℝ) : star (Complex.cot (r : ℂ)) = Complex.cot (r : ℂ) := by
  rw [Complex.star_def, ← Complex.cot_conj, Complex.conj_ofReal]

private lemma intervalIntegral_star_eq {a b : ℝ} {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ y in a..b, star (f y)) = star (∫ y in a..b, f y) := by
  have h := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hf
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Complex.star_def] at h
  exact h

private lemma limUnder_congr {α β : Type*} [TopologicalSpace β] [Nonempty β]
    {F : Filter α} {f g : α → β} (h : f =ᶠ[F] g) : limUnder F f = limUnder F g := by
  simp only [Filter.limUnder, Filter.map_congr h]

theorem hasPeriodicHilbertPVAt_zero (L : ℝ) (x : ℝ) :
    HasPeriodicHilbertPVAt L (fun _ ↦ 0) x 0 := by
  rw [HasPeriodicHilbertPVAt_def]
  simpa only [mul_zero, intervalIntegral.integral_zero, add_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) (𝓝[>] 0) (𝓝 0))

theorem periodicHilbertPV_zero (L : ℝ) (x : ℝ) :
    periodicHilbertPV L (fun _ ↦ 0) x = 0 :=
  (hasPeriodicHilbertPVAt_zero L x).eq

theorem hasPeriodicHilbertPVAt_const_mul {L : ℝ} {u : ℝ → ℂ} {x : ℝ}
    (c : ℂ) {v : ℂ} (h : HasPeriodicHilbertPVAt L u x v) :
    HasPeriodicHilbertPVAt L (fun y ↦ c * u y) x (c * v) := by
  rw [HasPeriodicHilbertPVAt_def] at h ⊢
  refine (h.const_mul c).congr fun δ ↦ ?_
  simp only [mul_left_comm _ c, intervalIntegral.integral_const_mul]; ring

theorem periodicHilbertPV_const_mul {L : ℝ} {u : ℝ → ℂ} {x : ℝ} {v : ℂ}
    (c : ℂ) (h : HasPeriodicHilbertPVAt L u x v) :
    periodicHilbertPV L (fun y ↦ c * u y) x = c * periodicHilbertPV L u x := by
  rw [(hasPeriodicHilbertPVAt_const_mul c h).eq, h.eq]

theorem hasPeriodicHilbertPVAt_add {L : ℝ} {u v : ℝ → ℂ} {x : ℝ} {Lu Lv : ℂ}
    (hL : 0 < L) (hx : x ∈ Set.Ioo (-L) L) (hu : Continuous u) (hv : Continuous v)
    (h1 : HasPeriodicHilbertPVAt L u x Lu) (h2 : HasPeriodicHilbertPVAt L v x Lv) :
    HasPeriodicHilbertPVAt L (fun y ↦ u y + v y) x (Lu + Lv) := by
  rw [HasPeriodicHilbertPVAt_def] at h1 h2 ⊢
  refine (h1.add h2).congr' ?_
  have hm : 0 < min (L - x) (L + x) := lt_min (sub_pos.mpr hx.2) (by linarith [hx.1])
  filter_upwards [Ioo_mem_nhdsGT hm] with δ hδ
  have hδL1 : δ < L + x := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  have hδL2 : δ < L - x := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hiL := intervalIntegral.integral_add
    (intervalIntegrable_cot_mul_left hL hu hx hδ.1 hδL1)
    (intervalIntegrable_cot_mul_left hL hv hx hδ.1 hδL1)
  have hiR := intervalIntegral.integral_add
    (intervalIntegrable_cot_mul_right hL hu hx hδ.1 hδL2)
    (intervalIntegrable_cot_mul_right hL hv hx hδ.1 hδL2)
  simp only [mul_add] at hiL hiR ⊢
  rw [hiL, hiR]; ring

theorem periodicHilbertPV_add {L : ℝ} {u v : ℝ → ℂ} {x : ℝ} {Lu Lv : ℂ}
    (hL : 0 < L) (hx : x ∈ Set.Ioo (-L) L) (hu : Continuous u) (hv : Continuous v)
    (h1 : HasPeriodicHilbertPVAt L u x Lu) (h2 : HasPeriodicHilbertPVAt L v x Lv) :
    periodicHilbertPV L (fun y ↦ u y + v y) x =
      periodicHilbertPV L u x + periodicHilbertPV L v x := by
  rw [(hasPeriodicHilbertPVAt_add hL hx hu hv h1 h2).eq, h1.eq, h2.eq]

theorem hasPeriodicHilbertPVAt_star {L : ℝ} {u : ℝ → ℂ} {x : ℝ} {val : ℂ}
    (hL : 0 < L) (hx : x ∈ Set.Ioo (-L) L) (hu : Continuous u)
    (h : HasPeriodicHilbertPVAt L u x val) :
    HasPeriodicHilbertPVAt L (fun y ↦ star (u y)) x (star val) := by
  rw [HasPeriodicHilbertPVAt_def] at h ⊢
  refine ((continuous_star.continuousAt.tendsto).comp h).congr' ?_
  have hm : 0 < min (L - x) (L + x) := lt_min (sub_pos.mpr hx.2) (by linarith [hx.1])
  filter_upwards [Ioo_mem_nhdsGT hm] with δ hδ
  have hδL1 : δ < L + x := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  have hδL2 : δ < L - x := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hstar_int {a b : ℝ}
      (hi : IntervalIntegrable (fun y : ℝ ↦
        Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y)
        volume a b) :
      (∫ y in a..b,
          Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * star (u y)) =
        star (∫ y in a..b,
          Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y) := by
    rw [← intervalIntegral_star_eq hi]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [star_mul, mul_comm, show ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) =
      ((Real.pi * (y - x) / (2 * L) : ℝ) : ℂ) from by push_cast; ring, cot_ofReal_star]
  rw [Function.comp_apply, star_mul, star_add,
    hstar_int (intervalIntegrable_cot_mul_left hL hu hx hδ.1 hδL1),
    hstar_int (intervalIntegrable_cot_mul_right hL hu hx hδ.1 hδL2), mul_comm]
  congr 1; rw [Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]

theorem periodicHilbertPV_star {L : ℝ} {u : ℝ → ℂ} {x : ℝ} {val : ℂ}
    (hL : 0 < L) (hx : x ∈ Set.Ioo (-L) L) (hu : Continuous u)
    (h : HasPeriodicHilbertPVAt L u x val) :
    periodicHilbertPV L (fun y ↦ star (u y)) x = star (periodicHilbertPV L u x) := by
  rw [(hasPeriodicHilbertPVAt_star hL hx hu h).eq, h.eq]

theorem hasPeriodicHilbertPVCenteredAt_zero (L : ℝ) (x : ℝ) :
    HasPeriodicHilbertPVCenteredAt L (fun _ ↦ 0) x 0 := by
  rw [HasPeriodicHilbertPVCenteredAt_def]
  simpa only [sub_self, mul_zero, intervalIntegral.integral_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℂ)) (𝓝[>] 0) (𝓝 0))

theorem periodicHilbertPVCentered_zero (L : ℝ) (x : ℝ) :
    periodicHilbertPVCentered L (fun _ ↦ 0) x = 0 :=
  (hasPeriodicHilbertPVCenteredAt_zero L x).eq

theorem hasPeriodicHilbertPVCenteredAt_const_mul {L : ℝ} {u : ℝ → ℂ} {x : ℝ} {val : ℂ}
    (c : ℂ) (h : HasPeriodicHilbertPVCenteredAt L u x val) :
    HasPeriodicHilbertPVCenteredAt L (fun y ↦ c * u y) x (c * val) := by
  rw [HasPeriodicHilbertPVCenteredAt_def] at h ⊢
  refine (h.const_mul c).congr fun δ ↦ ?_
  simp only [← mul_sub, mul_left_comm _ c, intervalIntegral.integral_const_mul]

theorem periodicHilbertPVCentered_const_mul {L : ℝ} {u : ℝ → ℂ} {x : ℝ} {val : ℂ}
    (c : ℂ) (h : HasPeriodicHilbertPVCenteredAt L u x val) :
    periodicHilbertPVCentered L (fun y ↦ c * u y) x = c * periodicHilbertPVCentered L u x := by
  rw [(hasPeriodicHilbertPVCenteredAt_const_mul c h).eq, h.eq]

theorem hasPeriodicHilbertPVCenteredAt_add {L : ℝ} {u v : ℝ → ℂ} {x : ℝ} {Lu Lv : ℂ}
    (hL : 0 < L) (hu : Continuous u) (hv : Continuous v)
    (h1 : HasPeriodicHilbertPVCenteredAt L u x Lu)
    (h2 : HasPeriodicHilbertPVCenteredAt L v x Lv) :
    HasPeriodicHilbertPVCenteredAt L (fun y ↦ u y + v y) x (Lu + Lv) := by
  rw [HasPeriodicHilbertPVCenteredAt_def] at h1 h2 ⊢
  refine (h1.add h2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hL] with δ hδ
  have hi := intervalIntegral.integral_add
    (intervalIntegrable_cot_centered hL hu x hδ.1 hδ.2.le)
    (intervalIntegrable_cot_centered hL hv x hδ.1 hδ.2.le)
  have heq : (fun t : ℝ ↦
      Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
        (u (x + t) + v (x + t) - (u (x - t) + v (x - t)))) =
      fun t : ℝ ↦
        Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) * (u (x + t) - u (x - t)) +
        Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) * (v (x + t) - v (x - t)) :=
    funext fun _ ↦ by ring
  rw [heq, hi]; ring

theorem periodicHilbertPVCentered_add {L : ℝ} {u v : ℝ → ℂ} {x : ℝ} {Lu Lv : ℂ}
    (hL : 0 < L) (hu : Continuous u) (hv : Continuous v)
    (h1 : HasPeriodicHilbertPVCenteredAt L u x Lu)
    (h2 : HasPeriodicHilbertPVCenteredAt L v x Lv) :
    periodicHilbertPVCentered L (fun y ↦ u y + v y) x =
      periodicHilbertPVCentered L u x + periodicHilbertPVCentered L v x := by
  rw [(hasPeriodicHilbertPVCenteredAt_add hL hu hv h1 h2).eq, h1.eq, h2.eq]

theorem hasPeriodicHilbertPVCenteredAt_sub {L : ℝ} {u v : ℝ → ℂ} {x : ℝ} {Lu Lv : ℂ}
    (hL : 0 < L) (hu : Continuous u) (hv : Continuous v)
    (h1 : HasPeriodicHilbertPVCenteredAt L u x Lu)
    (h2 : HasPeriodicHilbertPVCenteredAt L v x Lv) :
    HasPeriodicHilbertPVCenteredAt L (fun y ↦ u y - v y) x (Lu - Lv) := by
  rw [show (fun y ↦ u y - v y) = fun y ↦ u y + (-1 : ℂ) * v y from funext fun _ ↦ by ring,
    show Lu - Lv = Lu + (-1 : ℂ) * Lv by ring]
  exact hasPeriodicHilbertPVCenteredAt_add hL hu (continuous_const.mul hv) h1
    (hasPeriodicHilbertPVCenteredAt_const_mul (-1 : ℂ) h2)

theorem hasPeriodicHilbertPVCenteredAt_star {L : ℝ} {u : ℝ → ℂ} {x : ℝ} {val : ℂ}
    (hL : 0 < L) (hu : Continuous u) (h : HasPeriodicHilbertPVCenteredAt L u x val) :
    HasPeriodicHilbertPVCenteredAt L (fun y ↦ star (u y)) x (star val) := by
  rw [HasPeriodicHilbertPVCenteredAt_def] at h ⊢
  refine ((continuous_star.continuousAt.tendsto).comp h).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hL] with δ hδ
  have hi : (∫ t in δ..L,
      Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
        (star (u (x + t)) - star (u (x - t)))) =
      star (∫ t in δ..L,
        Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
          (u (x + t) - u (x - t))) := by
    rw [← intervalIntegral_star_eq (intervalIntegrable_cot_centered hL hu x hδ.1 hδ.2.le)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [star_mul, star_sub, mul_comm,
      show ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) =
        ((Real.pi * t / (2 * L) : ℝ) : ℂ) from by push_cast; ring, cot_ofReal_star]
  rw [Function.comp_apply, star_mul, hi, mul_comm]
  congr 1; rw [Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]

theorem periodicHilbertPVCentered_star {L : ℝ} {u : ℝ → ℂ} {x : ℝ} {val : ℂ}
    (hL : 0 < L) (hu : Continuous u) (h : HasPeriodicHilbertPVCenteredAt L u x val) :
    periodicHilbertPVCentered L (fun y ↦ star (u y)) x =
      star (periodicHilbertPVCentered L u x) := by
  rw [(hasPeriodicHilbertPVCenteredAt_star hL hu h).eq, h.eq]

/-! ### Equivalence of `(1.1c)` and the centered integral for `2L`-periodic functions -/

private lemma periodicHilbertPV_integrand_eventuallyEq_centered {L : ℝ} (hL : 0 < L)
    {u : ℝ → ℂ} (hu_per : Function.Periodic u (2 * L)) (hu_cont : Continuous u)
    {x : ℝ} (hx : x ∈ Set.Ioo (-L) L) :
    (fun δ : ℝ ↦ ((2 * L : ℝ) : ℂ)⁻¹ *
      ((∫ y in (-L)..(x - δ),
          Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y) +
        (∫ y in (x + δ)..L,
          Complex.cot ((Real.pi : ℂ) * ((y - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ)) * u y)))
      =ᶠ[𝓝[>] 0]
    (fun δ : ℝ ↦ ((2 * L : ℝ) : ℂ)⁻¹ *
      ∫ t in δ..L,
        Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) * (u (x + t) - u (x - t))) := by
  let K : ℝ → ℂ := fun s ↦ Complex.cot ((Real.pi : ℂ) * (s : ℂ) / ((2 * L : ℝ) : ℂ))
  have hm : 0 < min (L - x) (L + x) := lt_min (sub_pos.mpr hx.2) (by linarith [hx.1])
  filter_upwards [Ioo_mem_nhdsGT hm] with δ hδ
  have hi_ker {g : ℝ → ℂ} (hg : Continuous g) {a b : ℝ}
      (ha : a ∈ Set.Ioo 0 (2 * L)) (hb : b ∈ Set.Ioo 0 (2 * L)) :
      IntervalIntegrable (fun t : ℝ ↦ K t * g t) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((continuousOn_cot_pi_div_two_mul hL).mono
      (Set.ordConnected_Ioo.uIcc_subset ha hb)).mul hg.continuousOn
  have hcp : Continuous fun t : ℝ ↦ u (x + t) := hu_cont.comp (continuous_const.add continuous_id)
  have hcm : Continuous fun t : ℝ ↦ u (x - t) := hu_cont.comp (continuous_const.sub continuous_id)
  have hδ_mem : δ ∈ Set.Ioo 0 (2 * L) :=
    ⟨hδ.1, by linarith [hδ.2, min_le_left (L - x) (L + x), hx.1]⟩
  have hL_mem : L ∈ Set.Ioo 0 (2 * L) := ⟨hL, by linarith⟩
  have hLx1 : L - x ∈ Set.Ioo 0 (2 * L) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hLx2 : L + x ∈ Set.Ioo 0 (2 * L) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hright : (∫ y in (x + δ)..L, K (y - x) * u y) = ∫ t in δ..(L - x), K t * u (x + t) := by
    have hs := intervalIntegral.integral_comp_add_left (fun y ↦ K (y - x) * u y) x
      (a := δ) (b := L - x)
    simp only [add_sub_cancel_left, show x + (L - x) = L by ring] at hs
    exact hs.symm
  have hleft : (∫ y in (-L)..(x - δ), K (y - x) * u y) = -∫ t in δ..(L + x), K t * u (x - t) := by
    have hs := intervalIntegral.integral_comp_sub_left (fun y ↦ K (y - x) * u y) x
      (a := δ) (b := L + x)
    rw [show x - (L + x) = -L by ring] at hs
    have hneg : (∫ t in δ..(L + x), K ((x - t) - x) * u (x - t)) =
        -∫ t in δ..(L + x), K t * u (x - t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : (Real.pi : ℂ) * (((x - t) - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ) =
          -((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) := by push_cast; ring
      dsimp only [K]; rw [harg, complex_cot_neg]; ring
    rw [← hs, hneg]
  have hrem_eq : (∫ s in L..(L + x), K s * u (x - s)) = ∫ t in L..(L - x), K t * u (x + t) := by
    have hs := intervalIntegral.integral_comp_sub_left (fun s ↦ K s * u (x - s)) (2 * L)
      (a := L - x) (b := L)
    rw [show 2 * L - L = L by ring, show 2 * L - (L - x) = L + x by ring] at hs
    rw [← hs, intervalIntegral.integral_symm L (L - x), ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hK_shift : K (2 * L - t) = -K t := by
      have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      have harg : (Real.pi : ℂ) * ((2 * L - t : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ) =
          (Real.pi : ℂ) - (Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ) := by
        push_cast; field_simp [hLc]
      dsimp only [K]; rw [harg, cot_pi_sub]
    have hu_shift : u (x - (2 * L - t)) = u (x + t) := by
      rw [show x - (2 * L - t) = (x + t) - 2 * L by ring]; exact hu_per.sub_eq (x + t)
    rw [hK_shift, hu_shift, neg_mul, neg_neg]
  have hadj_plus := intervalIntegral.integral_add_adjacent_intervals
    (hi_ker hcp hδ_mem hL_mem) (hi_ker hcp hL_mem hLx1)
  have hadj_minus := intervalIntegral.integral_add_adjacent_intervals
    (hi_ker hcm hδ_mem hL_mem) (hi_ker hcm hL_mem hLx2)
  have hsub_center := intervalIntegral.integral_sub
    (hi_ker hcp hδ_mem hL_mem) (hi_ker hcm hδ_mem hL_mem)
  have hsub_eq : (∫ t in δ..L, K t * u (x + t)) - (∫ t in δ..L, K t * u (x - t)) =
      ∫ t in δ..L, K t * (u (x + t) - u (x - t)) := by
    rw [← hsub_center]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  congr 1
  change (∫ y in (-L)..(x - δ), K (y - x) * u y) + (∫ y in (x + δ)..L, K (y - x) * u y) = _
  rw [hleft, hright, ← hadj_plus, ← hadj_minus, hrem_eq, ← hsub_eq]; ring

theorem hasPeriodicHilbertPVAt_iff_centered_of_periodic {L : ℝ} (hL : 0 < L)
    {u : ℝ → ℂ} (hu_per : Function.Periodic u (2 * L)) (hu_cont : Continuous u)
    {x : ℝ} (hx : x ∈ Set.Ioo (-L) L) (val : ℂ) :
    HasPeriodicHilbertPVAt L u x val ↔ HasPeriodicHilbertPVCenteredAt L u x val := by
  rw [HasPeriodicHilbertPVAt_def, HasPeriodicHilbertPVCenteredAt_def]
  exact tendsto_congr' (periodicHilbertPV_integrand_eventuallyEq_centered hL hu_per hu_cont hx)

theorem periodicHilbertPV_eq_shifted_of_periodic {L : ℝ} (hL : 0 < L)
    {u : ℝ → ℂ} (hu_per : Function.Periodic u (2 * L)) (hu_cont : Continuous u)
    {x : ℝ} (hx : x ∈ Set.Ioo (-L) L) :
    periodicHilbertPV L u x = periodicHilbertPVCentered L u x := by
  rw [periodicHilbertPV_apply, periodicHilbertPVCentered_apply]
  exact limUnder_congr (periodicHilbertPV_integrand_eventuallyEq_centered hL hu_per hu_cont hx)

/-! ### Dirichlet sine sum identity and real cotangent integrals -/

/-- Trigonometric identity
`2 \sin(\theta / 2) \sum_{m=1}^N \sin(m \theta) = \cos(\theta / 2) - \cos((N + 1/2)\theta)`. -/
theorem sin_sum_dirichlet_identity (N : ℕ) (θ : ℝ) :
    2 * Real.sin (θ / 2) * ∑ m ∈ Finset.Icc 1 N, Real.sin ((m : ℝ) * θ) =
      Real.cos (θ / 2) - Real.cos (((N : ℝ) + 1 / 2) * θ) := by
  induction N with
  | zero => simp [div_eq_inv_mul]
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
    have hstep : 2 * Real.sin (θ / 2) * Real.sin (((N + 1 : ℕ) : ℝ) * θ) =
        Real.cos (((N : ℝ) + 1 / 2) * θ) - Real.cos ((((N + 1 : ℕ) : ℝ) + 1 / 2) * θ) := by
      have h1 : (((N : ℝ) + 1 / 2) * θ) = ((N + 1 : ℕ) : ℝ) * θ - θ / 2 := by push_cast; ring
      have h2 : ((((N + 1 : ℕ) : ℝ) + 1 / 2) * θ) = ((N + 1 : ℕ) : ℝ) * θ + θ / 2 := by
        push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
    linarith

private lemma sin_mul_cos_add_cos_eq (m : ℕ) (θ : ℝ) :
    Real.sin θ * (Real.cos (2 * ((m + 1 : ℕ) : ℝ) * θ) + Real.cos (2 * (m : ℝ) * θ)) =
      Real.cos θ * (Real.sin (2 * ((m + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (m : ℝ) * θ)) := by
  have h1 : 2 * ((m + 1 : ℕ) : ℝ) * θ = (2 * (m : ℝ) + 1) * θ + θ := by push_cast; ring
  have h2 : 2 * (m : ℝ) * θ = (2 * (m : ℝ) + 1) * θ - θ := by ring
  rw [h1, h2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring

private lemma sin_pos_on_Icc_pi_div_two {ε θ : ℝ} (hε0 : 0 < ε) (hθ1 : ε ≤ θ)
    (hθ2 : θ ≤ Real.pi / 2) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε0 hθ1)
    (lt_of_le_of_lt hθ2 (by linarith [Real.pi_pos]))

private lemma continuousOn_cot_mul_sin (m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2) :
    ContinuousOn (fun θ : ℝ ↦ Real.cot θ * Real.sin (2 * (m : ℝ) * θ))
      (Set.uIcc ε (Real.pi / 2)) := by
  rw [Set.uIcc_of_le hεpi]
  simp_rw [Real.cot_eq_cos_div_sin]
  have h1 : ContinuousOn (fun θ : ℝ ↦ Real.cos θ / Real.sin θ) (Set.Icc ε (Real.pi / 2)) :=
    Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn
      fun θ hθ ↦ ne_of_gt (sin_pos_on_Icc_pi_div_two hε0 hθ.1 hθ.2)
  exact h1.mul (by fun_prop)

private lemma integral_cot_mul_sin_one {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2) :
    (∫ θ in ε..(Real.pi / 2), Real.cot θ * Real.sin (2 * (1 : ℝ) * θ)) =
      (Real.pi / 2 - ε) - Real.sin (2 * ε) / 2 := by
  have heq : Set.EqOn (fun θ : ℝ ↦ Real.cot θ * Real.sin (2 * (1 : ℝ) * θ))
      (fun θ : ℝ ↦ 1 + Real.cos (2 * θ)) (Set.uIcc ε (Real.pi / 2)) := by
    intro θ hθ; dsimp only
    rw [Set.uIcc_of_le hεpi] at hθ
    have hsin : Real.sin θ ≠ 0 := ne_of_gt (sin_pos_on_Icc_pi_div_two hε0 hθ.1 hθ.2)
    have hpyth := Real.sin_sq_add_cos_sq θ
    rw [mul_one, Real.cot_eq_cos_div_sin, Real.sin_two_mul, Real.cos_two_mul]
    field_simp [hsin]; linarith
  have hd : ∀ θ ∈ Set.uIcc ε (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ t + Real.sin (2 * t) / 2) (1 + Real.cos (2 * θ)) θ := by
    intro θ _
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ (by simpa using (hasDerivAt_id θ).const_mul 2)
    simpa [mul_comm] using (hasDerivAt_id θ).fun_add (hsin.div_const 2)
  have hc : Continuous (fun θ : ℝ ↦ 1 + Real.cos (2 * θ)) := by fun_prop
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp only [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.sin_pi, zero_div, add_zero]; ring

private lemma integral_cot_mul_sin_succ {m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2) :
    (∫ θ in ε..(Real.pi / 2), Real.cot θ * Real.sin (2 * ((m + 1 : ℕ) : ℝ) * θ)) -
      (∫ θ in ε..(Real.pi / 2), Real.cot θ * Real.sin (2 * (m : ℝ) * θ)) =
      -(Real.sin (2 * ((m + 1 : ℕ) : ℝ) * ε) / (2 * ((m + 1 : ℕ) : ℝ)) +
        Real.sin (2 * (m : ℝ) * ε) / (2 * (m : ℝ))) := by
  have heq : Set.EqOn
      (fun θ : ℝ ↦ Real.cot θ * Real.sin (2 * ((m + 1 : ℕ) : ℝ) * θ) -
        Real.cot θ * Real.sin (2 * (m : ℝ) * θ))
      (fun θ : ℝ ↦ Real.cos (2 * ((m + 1 : ℕ) : ℝ) * θ) + Real.cos (2 * (m : ℝ) * θ))
      (Set.uIcc ε (Real.pi / 2)) := by
    intro θ hθ; dsimp only
    rw [Set.uIcc_of_le hεpi] at hθ
    have hsin : Real.sin θ ≠ 0 := ne_of_gt (sin_pos_on_Icc_pi_div_two hε0 hθ.1 hθ.2)
    rw [← mul_sub, Real.cot_eq_cos_div_sin, div_mul_eq_mul_div, div_eq_iff hsin]
    exact (sin_mul_cos_add_cos_eq m θ).symm.trans (mul_comm _ _)
  have hd : ∀ θ ∈ Set.uIcc ε (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ Real.sin (2 * ((m + 1 : ℕ) : ℝ) * t) / (2 * ((m + 1 : ℕ) : ℝ)) +
        Real.sin (2 * (m : ℝ) * t) / (2 * (m : ℝ)))
      (Real.cos (2 * ((m + 1 : ℕ) : ℝ) * θ) + Real.cos (2 * (m : ℝ) * θ)) θ := by
    intro θ _
    have hm1 : (2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hm0 : (2 * (m : ℝ)) ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * ((m + 1 : ℕ) : ℝ) * t))
        (Real.cos (2 * ((m + 1 : ℕ) : ℝ) * θ) * (2 * ((m + 1 : ℕ) : ℝ))) θ :=
      (Real.hasDerivAt_sin _).comp θ (by simpa using (hasDerivAt_id θ).const_mul _)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * (m : ℝ) * t))
        (Real.cos (2 * (m : ℝ) * θ) * (2 * (m : ℝ))) θ :=
      (Real.hasDerivAt_sin _).comp θ (by simpa using (hasDerivAt_id θ).const_mul _)
    exact ((hd1.div_const _).congr_deriv (by field_simp [hm1])).add
      ((hd2.div_const _).congr_deriv (by field_simp [hm0]))
  have hc : Continuous (fun θ : ℝ ↦
      Real.cos (2 * ((m + 1 : ℕ) : ℝ) * θ) + Real.cos (2 * (m : ℝ) * θ)) := by fun_prop
  rw [← intervalIntegral.integral_sub
    (continuousOn_cot_mul_sin (m + 1) hε0 hεpi).intervalIntegrable
    (continuousOn_cot_mul_sin m hε0 hεpi).intervalIntegrable,
    intervalIntegral.integral_congr heq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have hs1 : Real.sin (2 * ((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 0 := by
    rw [show 2 * ((m + 1 : ℕ) : ℝ) * (Real.pi / 2) = ((m + 1 : ℕ) : ℝ) * Real.pi by ring]
    exact Real.sin_nat_mul_pi (m + 1)
  have hs2 : Real.sin (2 * (m : ℝ) * (Real.pi / 2)) = 0 := by
    rw [show 2 * (m : ℝ) * (Real.pi / 2) = (m : ℝ) * Real.pi by ring]
    exact Real.sin_nat_mul_pi m
  rw [hs1, hs2, zero_div, zero_div, add_zero, zero_sub]

private lemma tendsto_integral_cot_mul_sin {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun ε : ℝ ↦ ∫ θ in ε..(Real.pi / 2), Real.cot θ * Real.sin (2 * (m : ℝ) * θ))
      (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hc : Continuous (fun ε : ℝ ↦ (Real.pi / 2 - ε) - Real.sin (2 * ε) / 2) := by fun_prop
    have h0 : Tendsto (fun ε : ℝ ↦ (Real.pi / 2 - ε) - Real.sin (2 * ε) / 2)
        (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with ε hε
    simpa using (integral_cot_mul_sin_one hε.1 hε.2.le).symm
  | succ k hk ih =>
    have hc : Continuous (fun ε : ℝ ↦
        -(Real.sin (2 * ((k + 1 : ℕ) : ℝ) * ε) / (2 * ((k + 1 : ℕ) : ℝ)) +
          Real.sin (2 * (k : ℝ) * ε) / (2 * (k : ℝ)))) := by fun_prop
    have hdiff_lim : Tendsto (fun ε : ℝ ↦
        -(Real.sin (2 * ((k + 1 : ℕ) : ℝ) * ε) / (2 * ((k + 1 : ℕ) : ℝ)) +
          Real.sin (2 * (k : ℝ) * ε) / (2 * (k : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hsum := ih.add hdiff_lim
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_div_two_pos] with ε hε
    linarith [integral_cot_mul_sin_succ hk hε.1 hε.2.le]

private lemma tendsto_scaled_cot_mul_sin {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun δ : ℝ ↦
      (2 / Real.pi : ℝ) * ∫ θ in (c * δ)..(Real.pi / 2), Real.cot θ * Real.sin (2 * (m : ℝ) * θ))
      (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun δ : ℝ ↦ c * δ) := continuous_const.mul continuous_id
  have hscale : Tendsto (fun δ : ℝ ↦ c * δ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with δ hδ; exact mul_pos hc hδ)
  have hlim := ((tendsto_integral_cot_mul_sin hm).comp hscale).const_mul (2 / Real.pi)
  rw [Function.comp_def, show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero]]
    at hlim
  exact hlim

private lemma norm_integral_cot_mul_sin_le (m : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2) :
    ‖∫ θ in ε..(Real.pi / 2), Real.cot θ * Real.sin (2 * (m : ℝ) * θ)‖ ≤ (m : ℝ) * Real.pi := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [zero_add, Nat.cast_one, one_mul, integral_cot_mul_sin_one hε0 hεpi, Real.norm_eq_abs]
      have hsin : |Real.sin (2 * ε)| ≤ 1 := Real.abs_sin_le_one _
      have h2pi := Real.two_le_pi
      rw [abs_le] at hsin ⊢; constructor <;> linarith
    · have hstep := integral_cot_mul_sin_succ hm_pos hε0 hεpi
      have hm1 : 0 < (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
      have hm0 : 0 < (2 * (m : ℝ)) := by positivity
      have h1 : |Real.sin (2 * ((m + 1 : ℕ) : ℝ) * ε)| / (2 * ((m + 1 : ℕ) : ℝ)) ≤ 1 / 2 :=
        (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hm1.le).trans
          (div_le_div_of_nonneg_left zero_le_one two_pos
            (le_mul_of_one_le_right two_pos.le (by exact_mod_cast Nat.succ_pos m)))
      have h2 : |Real.sin (2 * (m : ℝ) * ε)| / (2 * (m : ℝ)) ≤ 1 / 2 :=
        (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hm0.le).trans
          (div_le_div_of_nonneg_left zero_le_one two_pos
            (le_mul_of_one_le_right two_pos.le (by exact_mod_cast hm_pos)))
      have hdiff_le : ‖(∫ θ in ε..(Real.pi / 2),
          Real.cot θ * Real.sin (2 * ((m + 1 : ℕ) : ℝ) * θ)) -
          (∫ θ in ε..(Real.pi / 2), Real.cot θ * Real.sin (2 * (m : ℝ) * θ))‖ ≤ Real.pi := by
        rw [hstep, norm_neg, Real.norm_eq_abs]
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_of_pos hm1, abs_div, abs_of_pos hm0]; linarith [Real.two_le_pi]
      have htri := norm_add_le
        (∫ θ in ε..(Real.pi / 2), Real.cot θ * Real.sin (2 * (m : ℝ) * θ))
        ((∫ θ in ε..(Real.pi / 2), Real.cot θ * Real.sin (2 * ((m + 1 : ℕ) : ℝ) * θ)) -
          (∫ θ in ε..(Real.pi / 2), Real.cot θ * Real.sin (2 * (m : ℝ) * θ)))
      rw [add_sub_cancel] at htri
      exact htri.trans ((add_le_add ih hdiff_le).trans_eq (by push_cast; ring))

/-! ### Fourier modes and equivalence of `(1.1b)` and `(1.1c)` on trigonometric polynomials -/

private lemma periodic_fourierMode {L : ℝ} (hL : L ≠ 0) (n : ℤ) :
    Function.Periodic
      (fun y : ℝ ↦ Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ)))
      (2 * L) := by
  intro y; dsimp only
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have harg : Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * ((y + 2 * L : ℝ) : ℂ) =
      Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ) +
        (n : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hLc]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_sub_exp_neg_ofReal (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) - Complex.exp (-Complex.I * (r : ℂ)) =
      2 * Complex.I * (Real.sin r : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin, show (r : ℂ) * Complex.I = Complex.I * (r : ℂ) by ring,
    show -(r : ℂ) * Complex.I = -Complex.I * (r : ℂ) by ring]
  linear_combination -(Complex.exp (-Complex.I * (r : ℂ)) - Complex.exp (Complex.I * (r : ℂ))) *
    Complex.I_sq

theorem hasPeriodicHilbertPVCenteredAt_fourierMode {L : ℝ} (hL : 0 < L) (n : ℤ) (x : ℝ) :
    HasPeriodicHilbertPVCenteredAt L
      (fun y : ℝ ↦ Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ))) x
      (Complex.I * ((Real.sign ((n : ℝ) * Real.pi / L) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (x : ℂ))) := by
  rw [HasPeriodicHilbertPVCenteredAt_def]
  let ω : ℝ := (n : ℝ) * Real.pi / L
  have hdiff (t : ℝ) :
      Complex.exp (Complex.I * (ω : ℂ) * ((x + t : ℝ) : ℂ)) -
        Complex.exp (Complex.I * (ω : ℂ) * ((x - t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        (2 * Complex.I * (Real.sin (ω * t) : ℂ)) := by
    have h1 : Complex.I * (ω : ℂ) * ((x + t : ℝ) : ℂ) =
        Complex.I * (ω : ℂ) * (x : ℂ) + Complex.I * ((ω * t : ℝ) : ℂ) := by push_cast; ring
    have h2 : Complex.I * (ω : ℂ) * ((x - t : ℝ) : ℂ) =
        Complex.I * (ω : ℂ) * (x : ℂ) + -Complex.I * ((ω * t : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub, exp_sub_exp_neg_ofReal]
  have hscale (δ : ℝ) :
      ((2 * L : ℝ) : ℂ)⁻¹ *
        ∫ t in δ..L,
          Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (ω : ℂ) * ((x + t : ℝ) : ℂ)) -
              Complex.exp (Complex.I * (ω : ℂ) * ((x - t : ℝ) : ℂ))) =
      Complex.I * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        (((2 / Real.pi : ℝ) *
          ∫ θ in (Real.pi / (2 * L) * δ)..(Real.pi / 2),
            Real.cot θ * Real.sin (2 * (n : ℝ) * θ) : ℝ) : ℂ) := by
    have hc : (Real.pi / (2 * L) : ℝ) ≠ 0 := by positivity
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ Real.cot θ * Real.sin (2 * (n : ℝ) * θ)) hc (a := δ) (b := L)
    rw [show (Real.pi / (2 * L)) * L = Real.pi / 2 by field_simp [hL.ne'], smul_eq_mul] at hcomp
    have hof : (∫ t in δ..L,
        Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) * (Real.sin (ω * t) : ℂ)) =
        ((∫ t in δ..L, Real.cot (Real.pi / (2 * L) * t) * Real.sin (ω * t) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show (Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ) =
        ((Real.pi / (2 * L) * t : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cot, ← Complex.ofReal_mul]
    have hpull : (∫ t in δ..L,
        Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
            (2 * Complex.I * (Real.sin (ω * t) : ℂ)))) =
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (2 * Complex.I) *
          (∫ t in δ..L,
            Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
              (Real.sin (ω * t) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have heq_int : (fun t : ℝ ↦ Real.cot (Real.pi / (2 * L) * t) * Real.sin (ω * t)) =
        fun t : ℝ ↦ Real.cot (Real.pi / (2 * L) * t) *
          Real.sin (2 * (n : ℝ) * (Real.pi / (2 * L) * t)) :=
      funext fun t ↦ by dsimp only [ω]; ring_nf
    simp_rw [hdiff, hpull, hof, heq_int, hcomp]
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hLc, hpi_c]
  refine Tendsto.congr (fun δ ↦ (hscale δ).symm) ?_
  rcases n with (_ | m) | m
  · dsimp only [ω]; simp
  · have hω_pos : 0 < ω :=
      div_pos (mul_pos (by change (0 : ℝ) < ((m + 1 : ℕ) : ℝ); positivity) Real.pi_pos) hL
    have hJ : Tendsto (fun δ : ℝ ↦
        (2 / Real.pi : ℝ) * ∫ θ in (Real.pi / (2 * L) * δ)..(Real.pi / 2),
          Real.cot θ * Real.sin (2 * ((Int.ofNat (m + 1) : ℤ) : ℝ) * θ)) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_scaled_cot_mul_sin (by positivity : 0 < Real.pi / (2 * L))
        (Nat.succ_pos m)
    have hlim_c := ((Complex.continuous_ofReal.continuousAt.tendsto).comp hJ).const_mul
      (Complex.I * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)))
    rw [Real.sign_of_pos hω_pos, Complex.ofReal_one, mul_one]
    simpa only [Function.comp_def, Complex.ofReal_one, mul_one] using hlim_c
  · have hω_neg : ω < 0 := by
      dsimp only [ω]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by exact_mod_cast Int.negSucc_lt_zero m) Real.pi_pos) hL
    have hJ : Tendsto (fun δ : ℝ ↦
        (2 / Real.pi : ℝ) * ∫ θ in (Real.pi / (2 * L) * δ)..(Real.pi / 2),
          Real.cot θ * Real.sin (2 * ((Int.negSucc m : ℤ) : ℝ) * θ)) (𝓝[>] 0) (𝓝 (-1)) := by
      have hlim := (tendsto_scaled_cot_mul_sin (by positivity : 0 < Real.pi / (2 * L))
        (Nat.succ_pos m)).neg
      refine hlim.congr fun δ ↦ ?_
      have hn_eq : ((Int.negSucc m : ℤ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
      simp_rw [hn_eq, mul_neg, neg_mul, Real.sin_neg, mul_neg, intervalIntegral.integral_neg]
      ring
    have hlim_c := ((Complex.continuous_ofReal.continuousAt.tendsto).comp hJ).const_mul
      (Complex.I * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)))
    rw [Real.sign_of_neg hω_neg, Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one, neg_mul]
    simpa only [Function.comp_def, Complex.ofReal_neg, Complex.ofReal_one,
      mul_neg_one] using hlim_c

theorem periodicHilbertPVCentered_fourierMode {L : ℝ} (hL : 0 < L) (n : ℤ) (x : ℝ) :
    periodicHilbertPVCentered L
      (fun y : ℝ ↦ Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ))) x =
      Complex.I * ((Real.sign ((n : ℝ) * Real.pi / L) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (x : ℂ)) :=
  (hasPeriodicHilbertPVCenteredAt_fourierMode hL n x).eq

theorem hasPeriodicHilbertPVAt_fourierMode {L : ℝ} (hL : 0 < L) {x : ℝ}
    (hx : x ∈ Set.Ioo (-L) L) (n : ℤ) :
    HasPeriodicHilbertPVAt L
      (fun y : ℝ ↦ Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ))) x
      (Complex.I * ((Real.sign ((n : ℝ) * Real.pi / L) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (x : ℂ))) :=
  (hasPeriodicHilbertPVAt_iff_centered_of_periodic hL (periodic_fourierMode hL.ne' n)
    (by fun_prop) hx _).mpr (hasPeriodicHilbertPVCenteredAt_fourierMode hL n x)

theorem periodicHilbertPV_fourierMode {L : ℝ} (hL : 0 < L) {x : ℝ}
    (hx : x ∈ Set.Ioo (-L) L) (n : ℤ) :
    periodicHilbertPV L
      (fun y : ℝ ↦ Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ))) x =
      Complex.I * ((Real.sign ((n : ℝ) * Real.pi / L) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (x : ℂ)) :=
  (hasPeriodicHilbertPVAt_fourierMode hL hx n).eq

theorem hasMatsunoHilbertPVAt_fourierMode (k x : ℝ) :
    HasMatsunoHilbertPVAt (fun y : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x
      (Complex.I * ((Real.sign k : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  have hpos {r : ℝ} (hr : 0 < r) :
      HasMatsunoHilbertPVAt (fun y : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (y : ℂ))) x
        (Complex.I * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))) := by
    let G : ℂ → ℂ := fun z ↦
      (Complex.I * (r : ℂ))⁻¹ * Complex.exp (Complex.I * (r : ℂ) * z)
    have hG_diff : ∀ z : ℂ, DifferentiableAt ℂ G z := fun z ↦ by fun_prop
    have hG_deriv (z : ℂ) : deriv G z = Complex.exp (Complex.I * (r : ℂ) * z) := by
      have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hd : HasDerivAt G (Complex.exp (Complex.I * (r : ℂ) * z)) z := by
        have h1 := ((hasDerivAt_id z).const_mul (Complex.I * (r : ℂ))).cexp.const_mul
          (Complex.I * (r : ℂ))⁻¹
        refine h1.congr_deriv ?_
        simp only [id_eq, mul_one]; field_simp [Complex.I_ne_zero, hr_c]
      exact hd.deriv
    have hM : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ M := by
      refine ⟨‖(Complex.I * (r : ℂ))⁻¹‖, fun z hz ↦ ?_⟩
      dsimp only [G]
      rw [norm_mul, Complex.norm_exp]
      have hre : (Complex.I * (r : ℂ) * z).re ≤ 0 := by simp [Complex.mul_re]; nlinarith
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)
    have hg_cont : Continuous (fun z : ℂ ↦ Complex.exp (Complex.I * (r : ℂ) * z)) := by fun_prop
    have hres := hasMatsunoHilbertPVAt_of_bounded_upperHalfPlane
      (fun z _ ↦ hG_diff z) (hg_cont.continuousOn.congr fun z _ ↦ hG_deriv z) hM x
    simpa only [hG_deriv] using hres
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hk' : 0 < -k := neg_pos.mpr hk_neg
    have hstar := hasMatsunoHilbertPVAt_star (by fun_prop) (hpos hk')
    have hfn : (fun y : ℝ ↦ star (Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (y : ℂ)))) =
        fun y : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) := by
      ext y; rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm]
    rw [hfn] at hstar
    rw [Real.sign_of_neg hk_neg, Complex.ofReal_neg, Complex.ofReal_one]
    convert hstar using 1
    rw [star_mul, Complex.star_def, Complex.conj_I, ← Complex.exp_conj]
    simp [mul_comm, Complex.ofReal_neg]
  · have hzero_int {R δ : ℝ} :
        (∫ y in (x - R)..(x - δ), (1 : ℂ) / ((y - x : ℝ) : ℂ)) +
          (∫ y in (x + δ)..(x + R), (1 : ℂ) / ((y - x : ℝ) : ℂ)) = 0 := by
      have h1 := intervalIntegral.integral_comp_sub_right
        (fun s : ℝ ↦ (1 : ℂ) / (s : ℂ)) x (a := x - R) (b := x - δ)
      have h2 := intervalIntegral.integral_comp_sub_right
        (fun s : ℝ ↦ (1 : ℂ) / (s : ℂ)) x (a := x + δ) (b := x + R)
      simp only [sub_sub_cancel_left, add_sub_cancel_left] at h1 h2
      have h3 := intervalIntegral.integral_comp_neg (fun s : ℝ ↦ (1 : ℂ) / (s : ℂ))
        (a := -R) (b := -δ)
      simp only [neg_neg, Complex.ofReal_neg, div_neg, intervalIntegral.integral_neg] at h3
      rw [h1, h2, ← h3]; ring
    rw [HasMatsunoHilbertPVAt_def]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Real.sign_zero,
      hzero_int, mul_zero]
    refine ⟨Eventually.of_forall fun _ ↦ ⟨0, tendsto_const_nhds⟩, ?_⟩
    simp only [tendsto_const_nhds_iff, tendsto_const_nhds.limUnder_eq]
  · rw [Real.sign_of_pos hk_pos, Complex.ofReal_one, mul_one]; exact hpos hk_pos

theorem matsunoHilbertPV_fourierMode (k x : ℝ) :
    matsunoHilbertPV (fun y : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x =
      Complex.I * ((Real.sign k : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) :=
  (hasMatsunoHilbertPVAt_fourierMode k x).eq

theorem matsunoHilbertPV_eq_periodicHilbertPVCentered_of_trigPoly {L : ℝ} (hL : 0 < L)
    (S : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) :
    matsunoHilbertPV (fun y : ℝ ↦ ∑ n ∈ S,
        c n * Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ))) x =
      periodicHilbertPVCentered L (fun y : ℝ ↦ ∑ n ∈ S,
        c n * Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ))) x := by
  classical
  have hboth :
      HasMatsunoHilbertPVAt (fun y : ℝ ↦ ∑ n ∈ S,
          c n * Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ))) x
        (∑ n ∈ S, c n * (Complex.I * ((Real.sign ((n : ℝ) * Real.pi / L) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (x : ℂ)))) ∧
      HasPeriodicHilbertPVCenteredAt L (fun y : ℝ ↦ ∑ n ∈ S,
          c n * Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ))) x
        (∑ n ∈ S, c n * (Complex.I * ((Real.sign ((n : ℝ) * Real.pi / L) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (x : ℂ)))) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨hasMatsunoHilbertPVAt_zero x, hasPeriodicHilbertPVCenteredAt_zero L x⟩
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      have hca : Continuous (fun y : ℝ ↦
          c a * Complex.exp (Complex.I * (((a : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ))) := by
        fun_prop
      have hcS : Continuous (fun y : ℝ ↦ ∑ n ∈ S,
          c n * Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ))) :=
        continuous_finsetSum _ fun _ _ ↦ by fun_prop
      exact ⟨hasMatsunoHilbertPVAt_add hca hcS
        (hasMatsunoHilbertPVAt_const_mul (c a) (hasMatsunoHilbertPVAt_fourierMode _ x)) ih.1,
        hasPeriodicHilbertPVCenteredAt_add hL hca hcS
          (hasPeriodicHilbertPVCenteredAt_const_mul (c a)
            (hasPeriodicHilbertPVCenteredAt_fourierMode hL a x)) ih.2⟩
  rw [hboth.1.eq, hboth.2.eq]

theorem matsunoHilbertPV_eq_periodicHilbertPV_of_trigPoly {L : ℝ} (hL : 0 < L)
    {x : ℝ} (hx : x ∈ Set.Ioo (-L) L) (S : Finset ℤ) (c : ℤ → ℂ) :
    matsunoHilbertPV (fun y : ℝ ↦ ∑ n ∈ S,
        c n * Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ))) x =
      periodicHilbertPV L (fun y : ℝ ↦ ∑ n ∈ S,
        c n * Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ))) x := by
  have hper : Function.Periodic (fun y : ℝ ↦ ∑ n ∈ S,
      c n * Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ))) (2 * L) :=
    fun y ↦ Finset.sum_congr rfl fun n _ ↦ congrArg (c n * ·) (periodic_fourierMode hL.ne' n y)
  have hcont : Continuous (fun y : ℝ ↦ ∑ n ∈ S,
      c n * Complex.exp (Complex.I * (((n : ℝ) * Real.pi / L : ℝ) : ℂ) * (y : ℂ))) :=
    continuous_finsetSum _ fun _ _ ↦ by fun_prop
  rw [matsunoHilbertPV_eq_periodicHilbertPVCentered_of_trigPoly hL S c x,
    ← periodicHilbertPV_eq_shifted_of_periodic hL hper hcont hx]

/-! ### Cotangent pole kernel Hilbert transforms (`(1.1b)`, `(1.1c)`, and pole ansatz `(4.2)`) -/

private lemma cotKernelDeriv_periodic {k : ℝ} (hk : k ≠ 0) (a : ℂ) :
    Function.Periodic (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) (2 * (Real.pi / k)) := by
  intro y
  simp only [cotKernelDeriv_def]
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have harg : (k : ℂ) * (((y + 2 * (Real.pi / k) : ℝ) : ℂ) - a) / 2 =
      (k : ℂ) * ((y : ℂ) - a) / 2 + (Real.pi : ℂ) := by
    push_cast; field_simp [hk_c]; ring
  rw [harg, Complex.sin_add_pi, neg_sq]

private lemma continuous_cotKernelDeriv_of_im_ne_zero {k : ℝ} (hk : k ≠ 0) {a : ℂ}
    (ha : a.im ≠ 0) : Continuous (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) := by
  simp_rw [cotKernelDeriv_def]
  refine continuous_const.div ((Complex.continuous_sin.comp (by fun_prop)).pow 2) fun y ↦ ?_
  exact pow_ne_zero 2 (sin_half_mul_ne_zero_of_im_ne_zero hk (by simp [ha]))

private lemma summable_one_add_mul_r_pow (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (c : ℝ) : Summable fun n : ℕ ↦ c * (((n + 1 : ℕ) : ℝ) ^ p * r ^ (n + 1)) := by
  have hs : Summable fun n : ℕ ↦ (n : ℝ) ^ p * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one p (by simpa [abs_of_nonneg hr0] using hr1)
  exact ((summable_nat_add_iff 1).mpr hs).mul_left c

private lemma cotKernelDeriv_tsum_fourier_of_im_neg {k : ℝ} (hk : 0 < k) {a : ℂ}
    (ha : a.im < 0) (z : ℂ) (hz : 0 ≤ z.im) :
    cotKernelDeriv k (z - a) =
      ∑' n : ℕ, ((k ^ 2 : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
        Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * (z - a)) := by
  let q : ℂ := Complex.exp (Complex.I * (k : ℂ) * (z - a))
  have hq_norm : ‖q‖ < 1 := by
    dsimp only [q]
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simp [Complex.mul_re]; nlinarith
  have h1q : 1 - q ≠ 0 := fun h0 ↦ by
    have hq1 : q = 1 := (sub_eq_zero.mp h0).symm
    rw [hq1, norm_one] at hq_norm; exact lt_irrefl 1 hq_norm
  have hcotD : cotKernelDeriv k (z - a) = ((k ^ 2 : ℝ) : ℂ) * (q / (1 - q) ^ 2) := by
    rw [cotKernelDeriv_def]
    let w : ℂ := Complex.exp (Complex.I * (k : ℂ) * (z - a) / 2)
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hw2 : w ^ 2 = q := by dsimp only [w, q]; rw [← Complex.exp_nat_mul]; congr 1; ring
    have hsin : Complex.sin ((k : ℂ) * (z - a) / 2) = (w⁻¹ - w) * Complex.I / 2 := by
      rw [Complex.sin, show -((k : ℂ) * (z - a) / 2) * Complex.I =
          -(Complex.I * (k : ℂ) * (z - a) / 2) by ring,
        show ((k : ℂ) * (z - a) / 2) * Complex.I = Complex.I * (k : ℂ) * (z - a) / 2 by ring,
        Complex.exp_neg]
    rw [hsin, ← hw2]
    have hnum : ((w⁻¹ - w) * Complex.I / 2) ^ 2 = -((1 - w ^ 2) ^ 2) / (4 * w ^ 2) := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp [hw_ne]; rw [hI2]; ring
    rw [hnum, hw2]; push_cast
    have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
    field_simp [h1q, hq_ne]
  have hsum := tsum_coe_mul_geometric_of_norm_lt_one hq_norm
  have hsumm : Summable (fun n : ℕ ↦ (n : ℂ) * q ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hq_norm).summable
  rw [hsumm.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add] at hsum
  rw [hcotD, ← hsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hq_pow : q ^ (n + 1) =
      Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * (z - a)) := by
    dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [hq_pow]; push_cast; ring

theorem hasMatsunoHilbertPVAt_cotKernelDeriv_of_im_neg {k : ℝ} (hk : 0 < k) {a : ℂ}
    (ha : a.im < 0) (x : ℝ) :
    HasMatsunoHilbertPVAt (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) x
      (Complex.I * cotKernelDeriv k ((x : ℂ) - a)) := by
  let G : ℂ → ℂ := fun z ↦ cotKernel k (z - a)
  have hG_diff : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ G z := fun z hz ↦ by
    have hsin : Complex.sin ((k : ℂ) * (z - a) / 2) ≠ 0 :=
      sin_half_mul_ne_zero_of_im_ne_zero hk.ne' (by simp; linarith)
    exact ((hasDerivAt_cotKernel hsin).comp z ((hasDerivAt_id z).sub_const a)).differentiableAt
  have hG_deriv (z : ℂ) (hz : 0 ≤ z.im) : deriv G z = cotKernelDeriv k (z - a) := by
    have hsin : Complex.sin ((k : ℂ) * (z - a) / 2) ≠ 0 :=
      sin_half_mul_ne_zero_of_im_ne_zero hk.ne' (by simp; linarith)
    simpa [G, Function.comp_def] using
      ((hasDerivAt_cotKernel hsin).comp z ((hasDerivAt_id z).sub_const a)).deriv
  have hg_cont : ContinuousOn (deriv G) {z : ℂ | 0 ≤ z.im} := by
    have hcont : ContinuousOn (fun z : ℂ ↦ cotKernelDeriv k (z - a)) {z : ℂ | 0 ≤ z.im} := by
      simp_rw [cotKernelDeriv_def]
      refine continuousOn_const.div (by fun_prop) fun z hz ↦ ?_
      exact pow_ne_zero 2 (sin_half_mul_ne_zero_of_im_ne_zero hk.ne' (by simp at hz ⊢; linarith))
    exact hcont.congr fun z hz ↦ hG_deriv z hz
  have hM : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ M := by
    let r : ℝ := Real.exp (k * a.im)
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hk ha)
    refine ⟨k / (1 - r), fun z hz ↦ ?_⟩
    let q : ℂ := Complex.exp (Complex.I * (k : ℂ) * (z - a))
    have hq_le : ‖q‖ ≤ r := by
      dsimp only [q, r]
      rw [Complex.norm_exp, Real.exp_le_exp]
      simp [Complex.mul_re]; nlinarith
    have hcot : G z = ((k / 2 : ℝ) : ℂ) * ((q + 1) / (Complex.I * (1 - q))) := by
      dsimp only [G]; rw [cotKernel_def, mul_div_assoc]; congr 1
      change Complex.cot ((k : ℂ) * (z - a) / 2) = _
      rw [Complex.cot_eq_exp_ratio,
        show 2 * Complex.I * ((k : ℂ) * (z - a) / 2) = Complex.I * (k : ℂ) * (z - a) by ring]
    have hden : 1 - r ≤ ‖Complex.I * (1 - q)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have htri := norm_sub_norm_le 1 q
      rw [norm_one] at htri; linarith
    rw [hcot, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hk), norm_div]
    calc (k / 2) * (‖q + 1‖ / ‖Complex.I * (1 - q)‖)
        ≤ (k / 2) * (2 / (1 - r)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_two
            ((norm_add_le q 1).trans (by rw [norm_one]; linarith)) (sub_pos.mpr hr1) hden)
            (by positivity)
      _ = k / (1 - r) := by ring
  have hres := hasMatsunoHilbertPVAt_of_bounded_upperHalfPlane hG_diff hg_cont hM x
  have hfn : (fun y : ℝ ↦ deriv G (y : ℂ)) = fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a) :=
    funext fun y ↦ hG_deriv (y : ℂ) (by simp)
  rwa [hfn, hG_deriv (x : ℂ) (by simp)] at hres

theorem matsunoHilbertPV_cotKernelDeriv_of_im_neg {k : ℝ} (hk : 0 < k) {a : ℂ}
    (ha : a.im < 0) (x : ℝ) :
    matsunoHilbertPV (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) x =
      Complex.I * cotKernelDeriv k ((x : ℂ) - a) :=
  (hasMatsunoHilbertPVAt_cotKernelDeriv_of_im_neg hk ha x).eq

private lemma star_cotKernelDeriv (k : ℝ) (z : ℂ) :
    star (cotKernelDeriv k z) = cotKernelDeriv k (star z) := by
  simp only [cotKernelDeriv_def, Complex.star_def, map_div₀, map_neg, map_pow, map_mul,
    Complex.conj_ofReal, Complex.conj_ofNat, ← Complex.sin_conj]

theorem hasMatsunoHilbertPVAt_cotKernelDeriv_of_im_pos {k : ℝ} (hk : 0 < k) {a : ℂ}
    (ha : 0 < a.im) (x : ℝ) :
    HasMatsunoHilbertPVAt (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) x
      (-Complex.I * cotKernelDeriv k ((x : ℂ) - a)) := by
  have ha' : (star a).im < 0 := by simp [ha]
  have hstar := hasMatsunoHilbertPVAt_star
    (continuous_cotKernelDeriv_of_im_ne_zero hk.ne' ha'.ne)
    (hasMatsunoHilbertPVAt_cotKernelDeriv_of_im_neg hk ha' x)
  have hfn : (fun y : ℝ ↦ star (cotKernelDeriv k ((y : ℂ) - star a))) =
      fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a) := by
    ext y; rw [star_cotKernelDeriv, star_sub, star_star]; simp
  rw [hfn] at hstar
  convert hstar using 1
  rw [star_mul, Complex.star_def, Complex.conj_I, ← Complex.star_def, star_cotKernelDeriv,
    star_sub, star_star]; simp [mul_comm]

theorem matsunoHilbertPV_cotKernelDeriv_of_im_pos {k : ℝ} (hk : 0 < k) {a : ℂ}
    (ha : 0 < a.im) (x : ℝ) :
    matsunoHilbertPV (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) x =
      -Complex.I * cotKernelDeriv k ((x : ℂ) - a) :=
  (hasMatsunoHilbertPVAt_cotKernelDeriv_of_im_pos hk ha x).eq

theorem hasPeriodicHilbertPVCenteredAt_cotKernelDeriv_of_im_neg {k : ℝ} (hk : 0 < k)
    {a : ℂ} (ha : a.im < 0) (x : ℝ) :
    HasPeriodicHilbertPVCenteredAt (Real.pi / k)
      (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) x
      (Complex.I * cotKernelDeriv k ((x : ℂ) - a)) := by
  rw [HasPeriodicHilbertPVCenteredAt_def]
  let L : ℝ := Real.pi / k
  have hL : 0 < L := div_pos Real.pi_pos hk
  let r : ℝ := Real.exp (k * a.im)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hk ha)
  let A_n : ℕ → ℂ := fun n ↦ ((k ^ 2 : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
    Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * ((x : ℂ) - a))
  have hA_norm (n : ℕ) : ‖A_n n‖ = k ^ 2 * ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) := by
    dsimp only [A_n]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_pos (sq_pos_of_pos hk), Complex.norm_exp]
    have hre : (Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * ((x : ℂ) - a)).re =
        ((n + 1 : ℕ) : ℝ) * (k * a.im) := by simp [Complex.mul_re]; ring
    rw [hre, Real.exp_nat_mul]
  have hs_bd : Summable fun n : ℕ ↦ k ^ 2 * ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) :=
    (summable_one_add_mul_r_pow 1 hr0 hr_lt (k ^ 2)).congr fun n ↦ by rw [pow_one, mul_assoc]
  have hdiff (t : ℝ) :
      cotKernelDeriv k (((x + t : ℝ) : ℂ) - a) - cotKernelDeriv k (((x - t : ℝ) : ℂ) - a) =
      ∑' n : ℕ, 2 * Complex.I * A_n n * (Real.sin (((n + 1 : ℕ) : ℝ) * k * t) : ℂ) := by
    have hsum_pm (σ : ℂ) (hσ : σ.re = 0) : Summable fun n : ℕ ↦
        A_n n * Complex.exp (σ * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * (t : ℂ)) :=
      Summable.of_norm_bounded hs_bd fun n ↦ by
        rw [norm_mul, Complex.norm_exp,
          show (σ * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * (t : ℂ)).re = 0 by simp [Complex.mul_re, hσ],
          Real.exp_zero, mul_one, hA_norm n]
    have hp := cotKernelDeriv_tsum_fourier_of_im_neg hk ha (((x + t : ℝ) : ℂ)) (by simp)
    have hm := cotKernelDeriv_tsum_fourier_of_im_neg hk ha (((x - t : ℝ) : ℂ)) (by simp)
    have harg1 (n : ℕ) : ((k ^ 2 : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
        Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * (((x + t : ℝ) : ℂ) - a)) =
        A_n n * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * (t : ℂ)) := by
      dsimp only [A_n]; rw [mul_assoc _ (Complex.exp _), ← Complex.exp_add]
      congr 2; push_cast; ring
    have harg2 (n : ℕ) : ((k ^ 2 : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
        Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * (((x - t : ℝ) : ℂ) - a)) =
        A_n n * Complex.exp (-Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * (t : ℂ)) := by
      dsimp only [A_n]; rw [mul_assoc _ (Complex.exp _), ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [harg1] at hp; simp_rw [harg2] at hm
    rw [hp, hm, ← (hsum_pm Complex.I Complex.I_re).tsum_sub (hsum_pm (-Complex.I) (by simp))]
    refine tsum_congr fun n ↦ ?_
    rw [← mul_sub, show Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * (t : ℂ) =
      Complex.I * ((((n + 1 : ℕ) : ℝ) * k * t : ℝ) : ℂ) by push_cast; ring,
      show -Complex.I * ((n + 1 : ℕ) : ℂ) * (k : ℂ) * (t : ℂ) =
      -Complex.I * ((((n + 1 : ℕ) : ℝ) * k * t : ℝ) : ℂ) by push_cast; ring,
      exp_sub_exp_neg_ofReal]; ring
  have hterm_eq (δ : ℝ) (n : ℕ) :
      ((2 * L : ℝ) : ℂ)⁻¹ *
        ∫ t in δ..L, Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
          (2 * Complex.I * A_n n * (Real.sin (((n + 1 : ℕ) : ℝ) * k * t) : ℂ)) =
      Complex.I * A_n n * (((2 / Real.pi : ℝ) *
        ∫ θ in (k / 2 * δ)..(Real.pi / 2),
          Real.cot θ * Real.sin (2 * ((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ Real.cot θ * Real.sin (2 * ((n + 1 : ℕ) : ℝ) * θ))
      (half_pos hk).ne' (a := δ) (b := L)
    rw [show (k / 2) * L = Real.pi / 2 by dsimp only [L]; field_simp [hk.ne'],
      smul_eq_mul] at hcomp
    have hof : (∫ t in δ..L,
        Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
          (2 * Complex.I * A_n n * (Real.sin (((n + 1 : ℕ) : ℝ) * k * t) : ℂ))) =
        2 * Complex.I * A_n n * ((∫ t in δ..L, Real.cot (k / 2 * t) *
          Real.sin (2 * ((n + 1 : ℕ) : ℝ) * (k / 2 * t)) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show (Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ) = ((k / 2 * t : ℝ) : ℂ) by
        dsimp only [L]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hk.ne'],
        ← Complex.ofReal_cot, mul_left_comm _ (2 * Complex.I * A_n n), ← Complex.ofReal_mul,
        show 2 * ((n + 1 : ℕ) : ℝ) * (k / 2 * t) = ((n + 1 : ℕ) : ℝ) * k * t by ring]
    rw [hof, hcomp]
    have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    dsimp only [L]; push_cast; field_simp [hpi_c, hk_c]
  have hsum_term (δ : ℝ) (hδ0 : 0 < δ) (hδL : δ ≤ L) :
      ((2 * L : ℝ) : ℂ)⁻¹ *
        ∫ t in δ..L, Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
          (cotKernelDeriv k (((x + t : ℝ) : ℂ) - a) -
            cotKernelDeriv k (((x - t : ℝ) : ℂ) - a)) =
      ∑' n : ℕ, Complex.I * A_n n * (((2 / Real.pi : ℝ) *
        ∫ θ in (k / 2 * δ)..(Real.pi / 2),
          Real.cot θ * Real.sin (2 * ((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
    obtain ⟨M_δ, hM_δ⟩ := (isCompact_Icc (a := δ) (b := L)).exists_bound_of_continuousOn
      ((continuousOn_cot_pi_div_two_mul hL).mono fun t ht ↦
        ⟨lt_of_lt_of_le hδ0 ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩)
    let bound : ℕ → ℝ → ℝ := fun n _ ↦ 2 * M_δ * (k ^ 2 * ((n + 1 : ℕ) : ℝ) * r ^ (n + 1))
    have hhs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := δ)
      (b := L) (f := fun t ↦ Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
        (cotKernelDeriv k (((x + t : ℝ) : ℂ) - a) - cotKernelDeriv k (((x - t : ℝ) : ℂ) - a)))
      (F := fun n t ↦ Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
        (2 * Complex.I * A_n n * (Real.sin (((n + 1 : ℕ) : ℝ) * k * t) : ℂ)))
      bound
      (fun n ↦ by
        have hcont : ContinuousOn (fun t : ℝ ↦
            Complex.cot ((Real.pi : ℂ) * (t : ℂ) / ((2 * L : ℝ) : ℂ)) *
              (2 * Complex.I * A_n n * (Real.sin (((n + 1 : ℕ) : ℝ) * k * t) : ℂ)))
            (Set.Icc δ L) :=
          ((continuousOn_cot_pi_div_two_mul hL).mono fun t (ht : t ∈ Set.Icc δ L) ↦
            ⟨lt_of_lt_of_le hδ0 ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩).mul (by fun_prop)
        rw [Set.uIoc_of_le hδL]
        exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (fun n ↦ Eventually.of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le hδL] at ht
        have hK := hM_δ t (Set.Ioc_subset_Icc_self ht)
        rw [norm_mul, norm_mul, norm_mul, norm_mul, (by norm_num : ‖(2 : ℂ)‖ = 2),
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hA_norm n]
        have h1 : 2 * (k ^ 2 * ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) *
            |Real.sin (((n + 1 : ℕ) : ℝ) * k * t)| ≤
            2 * (k ^ 2 * ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        exact (mul_le_mul hK h1 (by positivity) ((norm_nonneg _).trans hK)).trans_eq
          (by dsimp only [bound]; ring))
      (Eventually.of_forall fun _ _ ↦
        (summable_one_add_mul_r_pow 1 hr0 hr_lt (2 * M_δ * k ^ 2)).congr fun n ↦ by
          dsimp only [bound]; rw [pow_one]; ring)
      (by dsimp only [bound]; exact intervalIntegrable_const)
      (Eventually.of_forall fun t _ ↦ by
        rw [hdiff t, ← tsum_mul_left]
        refine Summable.hasSum (Summable.mul_left _ (Summable.of_norm_bounded
          (g := fun n : ℕ ↦ (2 * k ^ 2) * (((n + 1 : ℕ) : ℝ) ^ 1 * r ^ (n + 1)))
          (summable_one_add_mul_r_pow 1 hr0 hr_lt (2 * k ^ 2)) fun n ↦ by
            rw [norm_mul, norm_mul, norm_mul, (by norm_num : ‖(2 : ℂ)‖ = 2), Complex.norm_I,
              mul_one, Complex.norm_real, Real.norm_eq_abs, hA_norm n, pow_one]
            exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq
              (by ring))))
    have hmul := congr_arg (((2 * L : ℝ) : ℂ)⁻¹ * ·) hhs.tsum_eq.symm
    rw [← tsum_mul_left] at hmul; rw [hmul]; exact tsum_congr fun n ↦ hterm_eq δ n
  have hlim_n (n : ℕ) :
      Tendsto (fun δ : ℝ ↦ Complex.I * A_n n * (((2 / Real.pi : ℝ) *
        ∫ θ in (k / 2 * δ)..(Real.pi / 2),
          Real.cot θ * Real.sin (2 * ((n + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (Complex.I * A_n n)) := by
    have hJ := tendsto_scaled_cot_mul_sin (half_pos hk) (Nat.succ_pos n)
    simpa using ((Complex.continuous_ofReal.continuousAt.tendsto).comp hJ).const_mul
      (Complex.I * A_n n)
  have htannery := tendsto_tsum_of_dominated_convergence
    (summable_one_add_mul_r_pow 2 hr0 hr_lt (2 * k ^ 2)) hlim_n (by
    filter_upwards [Ioo_mem_nhdsGT hL] with δ ⟨hδ0, hδL⟩ n
    have hJ_bd : |∫ θ in (k / 2 * δ)..(Real.pi / 2),
        Real.cot θ * Real.sin (2 * ((n + 1 : ℕ) : ℝ) * θ)| ≤ ((n + 1 : ℕ) : ℝ) * Real.pi := by
      simpa [Real.norm_eq_abs] using norm_integral_cot_mul_sin_le (n + 1) (by positivity)
        (by calc k / 2 * δ ≤ k / 2 * L := by gcongr
          _ = Real.pi / 2 := by dsimp only [L]; field_simp [hk.ne'])
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos), hA_norm n]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ_bd (by positivity))
      (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero]))
  have htsum_lim :
      (∑' n : ℕ, Complex.I * A_n n) = Complex.I * cotKernelDeriv k ((x : ℂ) - a) := by
    rw [tsum_mul_left, cotKernelDeriv_tsum_fourier_of_im_neg hk ha (x : ℂ) (by simp)]
  rw [htsum_lim] at htannery
  refine htannery.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hL] with δ hδ
  exact (hsum_term δ hδ.1 hδ.2.le).symm

theorem periodicHilbertPVCentered_cotKernelDeriv_of_im_neg {k : ℝ} (hk : 0 < k)
    {a : ℂ} (ha : a.im < 0) (x : ℝ) :
    periodicHilbertPVCentered (Real.pi / k)
      (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) x =
      Complex.I * cotKernelDeriv k ((x : ℂ) - a) :=
  (hasPeriodicHilbertPVCenteredAt_cotKernelDeriv_of_im_neg hk ha x).eq

theorem hasPeriodicHilbertPVCenteredAt_cotKernelDeriv_of_im_pos {k : ℝ} (hk : 0 < k)
    {a : ℂ} (ha : 0 < a.im) (x : ℝ) :
    HasPeriodicHilbertPVCenteredAt (Real.pi / k)
      (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) x
      (-Complex.I * cotKernelDeriv k ((x : ℂ) - a)) := by
  have ha' : (star a).im < 0 := by simp [ha]
  have hstar := hasPeriodicHilbertPVCenteredAt_star (div_pos Real.pi_pos hk)
    (continuous_cotKernelDeriv_of_im_ne_zero hk.ne' ha'.ne)
    (hasPeriodicHilbertPVCenteredAt_cotKernelDeriv_of_im_neg hk ha' x)
  have hfn : (fun y : ℝ ↦ star (cotKernelDeriv k ((y : ℂ) - star a))) =
      fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a) := by
    ext y; rw [star_cotKernelDeriv, star_sub, star_star]; simp
  rw [hfn] at hstar
  convert hstar using 1
  rw [star_mul, Complex.star_def, Complex.conj_I, ← Complex.star_def, star_cotKernelDeriv,
    star_sub, star_star]; simp [mul_comm]

theorem periodicHilbertPVCentered_cotKernelDeriv_of_im_pos {k : ℝ} (hk : 0 < k)
    {a : ℂ} (ha : 0 < a.im) (x : ℝ) :
    periodicHilbertPVCentered (Real.pi / k)
      (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) x =
      -Complex.I * cotKernelDeriv k ((x : ℂ) - a) :=
  (hasPeriodicHilbertPVCenteredAt_cotKernelDeriv_of_im_pos hk ha x).eq

theorem hasPeriodicHilbertPVAt_cotKernelDeriv_of_im_neg {k : ℝ} (hk : 0 < k)
    {a : ℂ} (ha : a.im < 0) {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / k)) (Real.pi / k)) :
    HasPeriodicHilbertPVAt (Real.pi / k)
      (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) x
      (Complex.I * cotKernelDeriv k ((x : ℂ) - a)) :=
  (hasPeriodicHilbertPVAt_iff_centered_of_periodic (div_pos Real.pi_pos hk)
    (cotKernelDeriv_periodic hk.ne' a) (continuous_cotKernelDeriv_of_im_ne_zero hk.ne' ha.ne)
    hx _).mpr (hasPeriodicHilbertPVCenteredAt_cotKernelDeriv_of_im_neg hk ha x)

theorem periodicHilbertPV_cotKernelDeriv_of_im_neg {k : ℝ} (hk : 0 < k)
    {a : ℂ} (ha : a.im < 0) {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / k)) (Real.pi / k)) :
    periodicHilbertPV (Real.pi / k)
      (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) x =
      Complex.I * cotKernelDeriv k ((x : ℂ) - a) :=
  (hasPeriodicHilbertPVAt_cotKernelDeriv_of_im_neg hk ha hx).eq

theorem hasPeriodicHilbertPVAt_cotKernelDeriv_of_im_pos {k : ℝ} (hk : 0 < k)
    {a : ℂ} (ha : 0 < a.im) {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / k)) (Real.pi / k)) :
    HasPeriodicHilbertPVAt (Real.pi / k)
      (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) x
      (-Complex.I * cotKernelDeriv k ((x : ℂ) - a)) :=
  (hasPeriodicHilbertPVAt_iff_centered_of_periodic (div_pos Real.pi_pos hk)
    (cotKernelDeriv_periodic hk.ne' a) (continuous_cotKernelDeriv_of_im_ne_zero hk.ne' ha.ne')
    hx _).mpr (hasPeriodicHilbertPVCenteredAt_cotKernelDeriv_of_im_pos hk ha x)

theorem periodicHilbertPV_cotKernelDeriv_of_im_pos {k : ℝ} (hk : 0 < k)
    {a : ℂ} (ha : 0 < a.im) {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / k)) (Real.pi / k)) :
    periodicHilbertPV (Real.pi / k)
      (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - a)) x =
      -Complex.I * cotKernelDeriv k ((x : ℂ) - a) :=
  (hasPeriodicHilbertPVAt_cotKernelDeriv_of_im_pos hk ha hx).eq

private lemma hasPV_sum_fin (P : (ℝ → ℂ) → ℂ → Prop) (hzero : P (fun _ ↦ 0) 0)
    (hadd : ∀ {u v : ℝ → ℂ} {lu lv : ℂ},
      Continuous u → Continuous v → P u lu → P v lv → P (fun y ↦ u y + v y) (lu + lv))
    {N : ℕ} {f : Fin N → ℝ → ℂ} {val : Fin N → ℂ} (hcont : ∀ j : Fin N, Continuous (f j))
    (h : ∀ j : Fin N, P (f j) (val j)) :
    P (fun y : ℝ ↦ ∑ j : Fin N, f j y) (∑ j : Fin N, val j) := by
  classical
  have hS : ∀ S : Finset (Fin N),
      P (fun y : ℝ ↦ ∑ j ∈ S, f j y) (∑ j ∈ S, val j) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hzero
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact hadd (hcont a) (continuous_finsetSum _ fun j _ ↦ hcont j) (h a) ih
  exact hS Finset.univ

private lemma hasPV_normSq_deriv_periodicPoleAnsatz (P : (ℝ → ℂ) → ℂ → Prop)
    (hzero : P (fun _ ↦ 0) 0)
    (hmul : ∀ {u : ℝ → ℂ} (c : ℂ) {v : ℂ}, P u v → P (fun y ↦ c * u y) (c * v))
    (hadd : ∀ {u v : ℝ → ℂ} {lu lv : ℂ},
      Continuous u → Continuous v → P u lu → P v lv → P (fun y ↦ u y + v y) (lu + lv))
    {N : ℕ} {k β : ℝ} (hk : 0 < k) (c x_pole : Fin N → ℂ)
    (him : ∀ j : Fin N, (x_pole j).im < 0) (x : ℝ)
    (hneg : ∀ j : Fin N, P (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - x_pole j))
      (Complex.I * cotKernelDeriv k ((x : ℂ) - x_pole j)))
    (hpos : ∀ j : Fin N, P (fun y : ℝ ↦ cotKernelDeriv k ((y : ℂ) - star (x_pole j)))
      (-Complex.I * cotKernelDeriv k ((x : ℂ) - star (x_pole j)))) :
    P (fun y : ℝ ↦
        deriv (fun z : ℝ ↦ (Complex.normSq (periodicPoleAnsatz k β c x_pole z) : ℂ)) y)
      (Complex.I * ∑ j : Fin N, poleAmpA k β c x_pole j * cotKernelDeriv k ((x : ℂ) - x_pole j) -
        Complex.I * ∑ j : Fin N,
          star (poleAmpA k β c x_pole j) * cotKernelDeriv k ((x : ℂ) - star (x_pole j))) := by
  have hc1 (j : Fin N) : Continuous
      (fun y : ℝ ↦ poleAmpA k β c x_pole j * cotKernelDeriv k ((y : ℂ) - x_pole j)) :=
    continuous_const.mul (continuous_cotKernelDeriv_of_im_ne_zero hk.ne' (him j).ne)
  have hc2 (j : Fin N) : Continuous
      (fun y : ℝ ↦ star (poleAmpA k β c x_pole j) *
        cotKernelDeriv k ((y : ℂ) - star (x_pole j))) :=
    continuous_const.mul (continuous_cotKernelDeriv_of_im_ne_zero hk.ne' (by simp [(him j).ne]))
  have h1 := hasPV_sum_fin P hzero hadd hc1 fun j ↦ hmul (poleAmpA k β c x_pole j) (hneg j)
  have h2 := hasPV_sum_fin P hzero hadd hc2 fun j ↦ hmul (star (poleAmpA k β c x_pole j)) (hpos j)
  have htot := hadd (continuous_finsetSum _ fun j _ ↦ hc1 j)
    (continuous_finsetSum _ fun j _ ↦ hc2 j) h1 h2
  have hfn : (fun y : ℝ ↦
      deriv (fun z : ℝ ↦ (Complex.normSq (periodicPoleAnsatz k β c x_pole z) : ℂ)) y) =
      fun y : ℝ ↦ (∑ j : Fin N, poleAmpA k β c x_pole j * cotKernelDeriv k ((y : ℂ) - x_pole j)) +
        ∑ j : Fin N, star (poleAmpA k β c x_pole j) *
          cotKernelDeriv k ((y : ℂ) - star (x_pole j)) :=
    funext fun y ↦ (hasDerivAt_normSq_periodicPoleAnsatz hk.ne' c x_pole him y).deriv
  have hval : (∑ j : Fin N,
        poleAmpA k β c x_pole j * (Complex.I * cotKernelDeriv k ((x : ℂ) - x_pole j))) +
      ∑ j : Fin N, star (poleAmpA k β c x_pole j) *
        (-Complex.I * cotKernelDeriv k ((x : ℂ) - star (x_pole j))) =
      Complex.I * ∑ j : Fin N, poleAmpA k β c x_pole j * cotKernelDeriv k ((x : ℂ) - x_pole j) -
        Complex.I * ∑ j : Fin N,
          star (poleAmpA k β c x_pole j) * cotKernelDeriv k ((x : ℂ) - star (x_pole j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfn, ← hval]; exact htot

/-- Real-line principal value Hilbert transform `(1.1b)` of `(|u|^2)_x` for the periodic pole
ansatz `(4.2)`, verifying the `hH` condition of `prop4_1_pole_dynamics` everywhere on `ℝ`. -/
theorem matsunoHilbertPV_normSq_deriv_periodicPoleAnsatz {N : ℕ} {k β : ℝ} (hk : 0 < k)
    (c x_pole : Fin N → ℂ) (him : ∀ j : Fin N, (x_pole j).im < 0) (x : ℝ) :
    matsunoHilbertPV (fun y : ℝ ↦
      deriv (fun z : ℝ ↦ (Complex.normSq (periodicPoleAnsatz k β c x_pole z) : ℂ)) y) x =
      Complex.I * ∑ j : Fin N, poleAmpA k β c x_pole j * cotKernelDeriv k ((x : ℂ) - x_pole j) -
        Complex.I * ∑ j : Fin N,
          star (poleAmpA k β c x_pole j) * cotKernelDeriv k ((x : ℂ) - star (x_pole j)) :=
  (hasPV_normSq_deriv_periodicPoleAnsatz (fun u v ↦ HasMatsunoHilbertPVAt u x v)
    (hasMatsunoHilbertPVAt_zero x) (fun c _ h ↦ hasMatsunoHilbertPVAt_const_mul c h)
    hasMatsunoHilbertPVAt_add hk c x_pole him x
    (fun j ↦ hasMatsunoHilbertPVAt_cotKernelDeriv_of_im_neg hk (him j) x)
    (fun j ↦ hasMatsunoHilbertPVAt_cotKernelDeriv_of_im_pos hk
      (show 0 < (star (x_pole j)).im by simp [him j]) x)).eq

/-- Centered periodic principal value Hilbert transform `(1.1c)` of `(|u|^2)_x` for the
periodic pole ansatz `(4.2)`, verifying the `hH` condition of `prop4_1_pole_dynamics` everywhere
on `ℝ`. -/
theorem periodicHilbertPVCentered_normSq_deriv_periodicPoleAnsatz {N : ℕ} {k β : ℝ} (hk : 0 < k)
    (c x_pole : Fin N → ℂ) (him : ∀ j : Fin N, (x_pole j).im < 0) (x : ℝ) :
    periodicHilbertPVCentered (Real.pi / k) (fun y : ℝ ↦
      deriv (fun z : ℝ ↦ (Complex.normSq (periodicPoleAnsatz k β c x_pole z) : ℂ)) y) x =
      Complex.I * ∑ j : Fin N, poleAmpA k β c x_pole j * cotKernelDeriv k ((x : ℂ) - x_pole j) -
        Complex.I * ∑ j : Fin N,
          star (poleAmpA k β c x_pole j) * cotKernelDeriv k ((x : ℂ) - star (x_pole j)) :=
  (hasPV_normSq_deriv_periodicPoleAnsatz
    (fun u v ↦ HasPeriodicHilbertPVCenteredAt (Real.pi / k) u x v)
    (hasPeriodicHilbertPVCenteredAt_zero (Real.pi / k) x)
    (fun c _ h ↦ hasPeriodicHilbertPVCenteredAt_const_mul c h)
    (hasPeriodicHilbertPVCenteredAt_add (div_pos Real.pi_pos hk)) hk c x_pole him x
    (fun j ↦ hasPeriodicHilbertPVCenteredAt_cotKernelDeriv_of_im_neg hk (him j) x)
    (fun j ↦ hasPeriodicHilbertPVCenteredAt_cotKernelDeriv_of_im_pos hk
      (show 0 < (star (x_pole j)).im by simp [him j]) x)).eq

/-- Periodic principal value Hilbert transform `(1.1c)` of `(|u|^2)_x` for the periodic pole
ansatz `(4.2)` on `x ∈ (-π / k, π / k)`. -/
theorem periodicHilbertPV_normSq_deriv_periodicPoleAnsatz {N : ℕ} {k β : ℝ} (hk : 0 < k)
    (c x_pole : Fin N → ℂ) (him : ∀ j : Fin N, (x_pole j).im < 0)
    {x : ℝ} (hx : x ∈ Set.Ioo (-(Real.pi / k)) (Real.pi / k)) :
    periodicHilbertPV (Real.pi / k) (fun y : ℝ ↦
      deriv (fun z : ℝ ↦ (Complex.normSq (periodicPoleAnsatz k β c x_pole z) : ℂ)) y) x =
      Complex.I * ∑ j : Fin N, poleAmpA k β c x_pole j * cotKernelDeriv k ((x : ℂ) - x_pole j) -
        Complex.I * ∑ j : Fin N,
          star (poleAmpA k β c x_pole j) * cotKernelDeriv k ((x : ℂ) - star (x_pole j)) :=
  (hasPV_normSq_deriv_periodicPoleAnsatz (fun u v ↦ HasPeriodicHilbertPVAt (Real.pi / k) u x v)
    (hasPeriodicHilbertPVAt_zero (Real.pi / k) x)
    (fun c _ h ↦ hasPeriodicHilbertPVAt_const_mul c h)
    (hasPeriodicHilbertPVAt_add (div_pos Real.pi_pos hk) hx) hk c x_pole him x
    (fun j ↦ hasPeriodicHilbertPVAt_cotKernelDeriv_of_im_neg hk (him j) hx)
    (fun j ↦ hasPeriodicHilbertPVAt_cotKernelDeriv_of_im_pos hk
      (show 0 < (star (x_pole j)).im by simp [him j]) hx)).eq

/-! ### Commensurable spatial periodicity (Remark 2.1) -/

/-- Under the commensurability condition `p_j - q_j = 2 \pi m_j / L` of Remark 2.1, the
`N`-phase solution is `L`-periodic in `x`. -/
theorem nPhaseSol_add_period_of_commensurable {N : ℕ} [NeZero N] (P : NPhaseParams N)
    {L : ℝ} (hL : L ≠ 0) (m : Fin N → ℕ)
    (hm : ∀ j : Fin N, P.p j - P.q j = 2 * Real.pi * (m j : ℝ) / L) (x t : ℂ) :
    nPhaseSol P (x + (L : ℂ)) t = nPhaseSol P x t := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hζ (j : Fin N) : zetaEntry P j (x + (L : ℂ)) t = zetaEntry P j x t := by
    rw [zetaEntry_def, zetaEntry_def, phaseTheta_def, phaseTheta_def]
    have hshift :
        -Complex.I * (((P.p j - P.q j : ℝ) : ℂ) *
          (x + (L : ℂ) - ((P.p j + P.q j : ℝ) : ℂ) * t - (P.x0 j : ℂ))) +
          (deltaParam P j : ℂ) =
        -Complex.I * (((P.p j - P.q j : ℝ) : ℂ) *
          (x - ((P.p j + P.q j : ℝ) : ℂ) * t - (P.x0 j : ℂ))) +
          (deltaParam P j : ℂ) + (-(m j : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
      rw [hm j]; push_cast; field_simp [hLc]; ring
    rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hF : matrixF P (x + (L : ℂ)) t = matrixF P x t := by
    ext j k; simp only [matrixF_def, Matrix.of_apply, hζ j]
  have hG : matrixG P (x + (L : ℂ)) t = matrixG P x t := by
    rw [matrixG_def, matrixG_def, hF]
  rw [nPhaseSol_def, nPhaseSol_def, tauG_def, tauG_def, tauF_def, tauF_def, hF, hG]

/-- Remark 2.1: if `p_j - q_j = 2 \pi m_j / L` (`m_j \in \mathbb{N}`, `L \ne 0`), then
`x \mapsto u(x, t)` is periodic of period `L` (and hence also `2L`). -/
theorem nPhaseSol_periodic_of_commensurable {N : ℕ} [NeZero N] (P : NPhaseParams N)
    {L : ℝ} (hL : L ≠ 0) (m : Fin N → ℕ)
    (hm : ∀ j : Fin N, P.p j - P.q j = 2 * Real.pi * (m j : ℝ) / L) (t : ℝ) :
    Function.Periodic (fun x : ℝ ↦ nPhaseSol P (x : ℂ) t) L ∧
      Function.Periodic (fun x : ℝ ↦ nPhaseSol P (x : ℂ) t) (2 * L) := by
  have hperL : Function.Periodic (fun x : ℝ ↦ nPhaseSol P (x : ℂ) t) L := fun x ↦ by
    simpa [Complex.ofReal_add] using
      nPhaseSol_add_period_of_commensurable P hL m hm (x : ℂ) (t : ℂ)
  refine ⟨hperL, fun x ↦ ?_⟩
  rw [show x + 2 * L = (x + L) + L by ring, hperL (x + L), hperL x]

end

end

end Papers.arxiv_2302_05108
