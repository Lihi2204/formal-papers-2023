module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Lefèvre, Daniel Li, Hervé Queffélec,
   Luis Rodríguez-Piazza, "Characterization of weighted Hardy spaces on which all composition
   operators are bounded", arXiv:2312.03482, https://arxiv.org/abs/2312.03482, DOI:
   https://doi.org/10.2140/apde.2025.18.1921. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Van der Corput and Stationary Phase Estimates for Oscillatory Integrals

This module formalizes the one-dimensional oscillatory integral and stationary phase estimates
used to analyze Fourier coefficients of powers of disk automorphisms in
`arXiv:2312.03482`:

- Monotonic-phase bounds for convex phases $F \in C^2([u, v])$ with $F'' > 0$ and non-vanishing
  $F'$ via integration by parts with exact boundary cancellation.
- Quantitative stationary phase with local lower curvature bound $F'' \ge l_2$ on
  $[c - \eta, c + \eta] \subseteq [A, B]$ and global third-derivative bound $|F'''| \le l_3$ on
  $[A, B]$, allowing $F''$ to vanish at the endpoints $A$ and $B$.
- First-derivative Van der Corput estimates with explicit second-derivative remainder
  $\frac{2}{\xi \delta} + \frac{C (B - A)}{\xi \delta^2}$.
- Concrete linear, quadratic, and cubic phase witnesses on $[0, 1]$ and $[-1, 1]$ verifying
  non-vacuity of every main theorem.

## Main declarations

- `norm_integral_exp_I_le_two_div_derivWithin_of_pos`,
  `norm_integral_exp_I_le_two_div_abs_derivWithin_of_neg`,
  `norm_integral_exp_I_le_two_div_deriv_of_pos`,
  `norm_integral_exp_I_le_two_div_abs_deriv_of_neg`:
  convex-phase oscillatory integral bounds $2 / F'(u)$ (for $F' > 0$) and $2 / |F'(v)|$ (for
  $F' < 0$), in both `ContDiffOn` (`derivWithin`) and global `ContDiff` (`deriv`) forms.
- `norm_integral_exp_I_sub_stationaryPhase_derivWithin_le`,
  `exists_stationaryPhase_derivWithin_bound`,
  `norm_integral_exp_I_sub_stationaryPhase_le`,
  `exists_stationaryPhase_bound`:
  stationary phase approximation around an interior critical point $F'(c) = 0$ with explicit
  absolute constant $C = 8$ as well as existential universal-constant form, in both `ContDiffOn`
  and global `ContDiff` forms.
- `norm_integral_exp_I_mul_le_of_abs_derivWithin_ge`,
  `norm_integral_exp_I_natCast_mul_le_of_abs_derivWithin_ge`,
  `norm_integral_exp_I_mul_le_of_abs_deriv_ge`,
  `norm_integral_exp_I_natCast_mul_le_of_abs_deriv_ge`:
  first-derivative Van der Corput bounds with bounded second derivative for real frequencies
  $\xi > 0$ and positive integer frequencies $n \ge 1$.
- `norm_integral_exp_I_sq_add_id_zero_one_le`,
  `norm_integral_exp_I_sq_sub_three_mul_zero_one_le`,
  `exists_stationaryPhase_quadratic_witness`,
  `exists_stationaryPhase_cubic_witness`,
  `norm_integral_exp_I_natCast_mul_id_zero_one_le`,
  `norm_integral_exp_I_natCast_mul_sq_add_id_zero_one_le`:
  concrete linear, quadratic, and cubic phase witnesses on $[0, 1]$ and $[-1, 1]$.

## Source correspondence

All anchors refer to `main.tex`:

- `\label{spc}` (Appendix):
  `norm_integral_exp_I_le_two_div_derivWithin_of_pos`,
  `norm_integral_exp_I_le_two_div_abs_derivWithin_of_neg`,
  `norm_integral_exp_I_le_two_div_deriv_of_pos`,
  `norm_integral_exp_I_le_two_div_abs_deriv_of_neg`.
- `\label{tihebr}`, `\label{aia}`:
  `norm_integral_exp_I_sub_stationaryPhase_derivWithin_le`,
  `exists_stationaryPhase_derivWithin_bound`,
  `norm_integral_exp_I_sub_stationaryPhase_le`,
  `exists_stationaryPhase_bound`.
- `\label{vdc}`:
  `norm_integral_exp_I_mul_le_of_abs_derivWithin_ge`,
  `norm_integral_exp_I_natCast_mul_le_of_abs_derivWithin_ge`,
  `norm_integral_exp_I_mul_le_of_abs_deriv_ge`,
  `norm_integral_exp_I_natCast_mul_le_of_abs_deriv_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2312_03482

/-! ### Internal integration-by-parts and calculus helpers -/

private lemma norm_exp_I_mul_ofReal_sub_one_le (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ)) - 1‖ ≤ |r| := by
  have hsq : ‖Complex.exp (Complex.I * (r : ℂ)) - 1‖ ^ 2 ≤ |r| ^ 2 := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hnorm : ‖((Real.cos r : ℂ) + (Real.sin r : ℂ) * Complex.I) - 1‖ ^ 2 =
        (Real.cos r - 1) ^ 2 + Real.sin r ^ 2 := by
      have heq : ((Real.cos r : ℂ) + (Real.sin r : ℂ) * Complex.I) - 1 =
          ((Real.cos r - 1 : ℝ) : ℂ) + ((Real.sin r : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.sq_norm, Complex.normSq_add_mul_I]
    have htrig : (Real.cos r - 1) ^ 2 + Real.sin r ^ 2 = 4 * Real.sin (r / 2) ^ 2 := by
      have hcos : Real.cos r = 1 - 2 * Real.sin (r / 2) ^ 2 := by
        have h1 : Real.cos r = Real.cos (2 * (r / 2)) := by ring_nf
        rw [h1, Real.cos_two_mul]; linear_combination 2 * Real.sin_sq_add_cos_sq (r / 2)
      have hsin2 : Real.sin r ^ 2 = 1 - Real.cos r ^ 2 := by
        linear_combination Real.sin_sq_add_cos_sq r
      rw [hsin2, hcos]; ring
    have hsin_sq : Real.sin (r / 2) ^ 2 ≤ (r / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (r / 2)), ← sq_abs (r / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    rw [hnorm, htrig, sq_abs]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma hasDerivWithinAt_of_contDiffOn_two {u v : ℝ} {F : ℝ → ℝ}
    (hu : u < v) (hF : ContDiffOn ℝ 2 F (Set.Icc u v)) :
    (∀ x ∈ Set.Icc u v, HasDerivWithinAt F (derivWithin F (Set.Icc u v) x) (Set.Icc u v) x) ∧
      (∀ x ∈ Set.Icc u v, HasDerivWithinAt (derivWithin F (Set.Icc u v))
        (iteratedDerivWithin 2 F (Set.Icc u v) x) (Set.Icc u v) x) ∧
      ContinuousOn (iteratedDerivWithin 2 F (Set.Icc u v)) (Set.Icc u v) := by
  have hs : UniqueDiffOn ℝ (Set.Icc u v) := uniqueDiffOn_Icc hu
  have hd0 : DifferentiableOn ℝ F (Set.Icc u v) := by
    simpa only [iteratedDerivWithin_zero] using
      hF.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num) hs
  have hd1 : DifferentiableOn ℝ (derivWithin F (Set.Icc u v)) (Set.Icc u v) := by
    simpa only [iteratedDerivWithin_one] using
      hF.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hs
  refine ⟨fun x hx ↦ (hd0 x hx).hasDerivWithinAt, fun x hx ↦ ?_,
    hF.continuousOn_iteratedDerivWithin (m := 2) le_rfl hs⟩
  have h : HasDerivWithinAt (derivWithin F (Set.Icc u v))
      (derivWithin (derivWithin F (Set.Icc u v)) (Set.Icc u v) x) (Set.Icc u v) x :=
    (hd1 x hx).hasDerivWithinAt
  have heq : derivWithin (derivWithin F (Set.Icc u v)) (Set.Icc u v) x =
      iteratedDerivWithin 2 F (Set.Icc u v) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact heq ▸ h

private lemma derivWithin_eq_of_contDiff_two {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiff ℝ 2 f) :
    (∀ x ∈ Set.Icc a b, derivWithin f (Set.Icc a b) x = deriv f x) ∧
      (∀ x ∈ Set.Icc a b, iteratedDerivWithin 2 f (Set.Icc a b) x = iteratedDeriv 2 f x) := by
  have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ iteratedDerivWithin_eq_iteratedDeriv hs hf.contDiffAt hx⟩
  simpa only [iteratedDerivWithin_one, iteratedDeriv_one] using
    iteratedDerivWithin_eq_iteratedDeriv (n := 1) hs (hf.contDiffAt.of_le (by norm_num)) hx

private lemma derivWithin_eq_of_contDiff_three {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiff ℝ 3 f) :
    (∀ x ∈ Set.Icc a b, derivWithin f (Set.Icc a b) x = deriv f x) ∧
      (∀ x ∈ Set.Icc a b, iteratedDerivWithin 2 f (Set.Icc a b) x = iteratedDeriv 2 f x) ∧
      (∀ x ∈ Set.Icc a b, iteratedDerivWithin 3 f (Set.Icc a b) x = iteratedDeriv 3 f x) := by
  obtain ⟨h1, h2⟩ := derivWithin_eq_of_contDiff_two hab (hf.of_le (by norm_num))
  exact ⟨h1, h2, fun x hx ↦
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hf.contDiffAt hx⟩

private lemma norm_integral_exp_I_phase_le_master {u v : ℝ} {F F' F'' : ℝ → ℝ}
    (huv : u ≤ v)
    (hF : ∀ x ∈ Set.Icc u v, HasDerivWithinAt F (F' x) (Set.Icc u v) x)
    (hF' : ∀ x ∈ Set.Icc u v, HasDerivWithinAt F' (F'' x) (Set.Icc u v) x)
    (hF''_cont : ContinuousOn F'' (Set.Icc u v))
    (hF'_ne : ∀ x ∈ Set.Icc u v, F' x ≠ 0) :
    ‖∫ x in u..v, Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      1 / |F' v| + 1 / |F' u| + ∫ x in u..v, |F'' x| / (F' x) ^ 2 := by
  have huIcc : Set.uIcc u v = Set.Icc u v := Set.uIcc_of_le huv
  have hF_cont : ContinuousOn F (Set.Icc u v) := fun x hx ↦ (hF x hx).continuousWithinAt
  have hF'_cont : ContinuousOn F' (Set.Icc u v) := fun x hx ↦ (hF' x hx).continuousWithinAt
  let g : ℝ → ℂ := fun x ↦ (Complex.I * (F' x : ℂ))⁻¹
  let g' : ℝ → ℂ := fun x ↦ Complex.I * ((F'' x / (F' x) ^ 2 : ℝ) : ℂ)
  let w : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (F x : ℂ))
  let w' : ℝ → ℂ := fun x ↦ w x * (Complex.I * (F' x : ℂ))
  have hg_deriv : ∀ x ∈ Set.uIcc u v, HasDerivWithinAt g (g' x) (Set.uIcc u v) x := by
    rw [huIcc]; intro x hx
    have hF'c : (F' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hF'_ne x hx)
    have hne : Complex.I * (F' x : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hF'c
    have hd1 : HasDerivWithinAt (fun y ↦ Complex.I * (F' y : ℂ))
        (Complex.I * (F'' x : ℂ)) (Set.Icc u v) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x (hF' x hx)).const_mul Complex.I
    refine (hd1.inv hne).congr_deriv ?_
    dsimp only [g']; push_cast; field_simp [hF'c, Complex.I_ne_zero]; ring_nf
    simp only [Complex.I_sq]; ring
  have hw_deriv : ∀ x ∈ Set.uIcc u v, HasDerivWithinAt w (w' x) (Set.uIcc u v) x := by
    rw [huIcc]; intro x hx
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x
      (hF x hx)).const_mul Complex.I).cexp
  have hg'_cont : ContinuousOn g' (Set.Icc u v) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (hF''_cont.div (hF'_cont.pow 2) fun x hx ↦ pow_ne_zero 2 (hF'_ne x hx)))
  have hw'_cont : ContinuousOn w' (Set.Icc u v) :=
    (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hF_cont))).mul
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hF'_cont))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hg_deriv hw_deriv (hg'_cont.intervalIntegrable_of_Icc huv)
    (hw'_cont.intervalIntegrable_of_Icc huv)
  have hcongr : Set.EqOn (fun x ↦ Complex.exp (Complex.I * (F x : ℂ)))
      (fun x ↦ g x * w' x) (Set.uIcc u v) := by
    rw [huIcc]; intro x hx
    have hne : Complex.I * (F' x : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hF'_ne x hx))
    dsimp only [g, w, w']; rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [intervalIntegral.integral_congr hcongr, hibp]
  have hmaj_cont : ContinuousOn (fun x ↦ |F'' x| / (F' x) ^ 2) (Set.Icc u v) :=
    hF''_cont.abs.div (hF'_cont.pow 2) fun x hx ↦ pow_ne_zero 2 (hF'_ne x hx)
  have hnorm_gw : ∀ x, ‖g x * w x‖ = 1 / |F' x| := fun x ↦ by
    simp only [g, w, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_inv, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, one_div]
  calc
    ‖g v * w v - g u * w u - ∫ x in u..v, g' x * w x‖
        ≤ ‖g v * w v - g u * w u‖ + ‖∫ x in u..v, g' x * w x‖ := norm_sub_le _ _
    _ ≤ ‖g v * w v‖ + ‖g u * w u‖ + ∫ x in u..v, |F'' x| / (F' x) ^ 2 := by
      gcongr
      · exact norm_sub_le _ _
      · refine intervalIntegral.norm_integral_le_of_norm_le huv ?_
          (hmaj_cont.intervalIntegrable_of_Icc huv)
        refine Eventually.of_forall fun x _ ↦ ?_
        dsimp only [g', w]
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_sq]
    _ = 1 / |F' v| + 1 / |F' u| + ∫ x in u..v, |F'' x| / (F' x) ^ 2 := by
      rw [hnorm_gw v, hnorm_gw u]

private lemma integral_div_sq_eq_sub_inv {u v : ℝ} {F' F'' : ℝ → ℝ}
    (huv : u ≤ v)
    (hF' : ∀ x ∈ Set.Icc u v, HasDerivWithinAt F' (F'' x) (Set.Icc u v) x)
    (hF''_cont : ContinuousOn F'' (Set.Icc u v))
    (hF'_ne : ∀ x ∈ Set.Icc u v, F' x ≠ 0) :
    ∫ x in u..v, F'' x / (F' x) ^ 2 = 1 / F' u - 1 / F' v := by
  have hF'_cont : ContinuousOn F' (Set.Icc u v) := fun x hx ↦ (hF' x hx).continuousWithinAt
  have hcont : ContinuousOn (fun x ↦ -(1 / F' x)) (Set.Icc u v) :=
    (continuousOn_const.div hF'_cont hF'_ne).neg
  have hderiv : ∀ x ∈ Set.Ioo u v,
      HasDerivAt (fun y ↦ -(1 / F' y)) (F'' x / (F' x) ^ 2) x := by
    intro x hx
    have hx_mem : x ∈ Set.Icc u v := Set.Ioo_subset_Icc_self hx
    have hd : HasDerivAt F' (F'' x) x := (hF' x hx_mem).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    refine ((hd.inv (hF'_ne x hx_mem)).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv (by ring)
    simp only [one_div, Pi.neg_apply, Pi.inv_apply]
  have hint : IntervalIntegrable (fun x ↦ F'' x / (F' x) ^ 2) volume u v :=
    (hF''_cont.div (hF'_cont.pow 2)
      fun x hx ↦ pow_ne_zero 2 (hF'_ne x hx)).intervalIntegrable_of_Icc huv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hcont hderiv hint]; ring

private lemma norm_integral_exp_I_le_two_div_of_deriv_pos_aux {u v : ℝ} {F F' F'' : ℝ → ℝ}
    (huv : u ≤ v)
    (hF : ∀ x ∈ Set.Icc u v, HasDerivWithinAt F (F' x) (Set.Icc u v) x)
    (hF' : ∀ x ∈ Set.Icc u v, HasDerivWithinAt F' (F'' x) (Set.Icc u v) x)
    (hF''_cont : ContinuousOn F'' (Set.Icc u v))
    (hF''_nonneg : ∀ x ∈ Set.Icc u v, 0 ≤ F'' x)
    (hF'_pos : ∀ x ∈ Set.Icc u v, 0 < F' x) :
    ‖∫ x in u..v, Complex.exp (Complex.I * (F x : ℂ))‖ ≤ 2 / F' u := by
  have hF'_ne : ∀ x ∈ Set.Icc u v, F' x ≠ 0 := fun x hx ↦ (hF'_pos x hx).ne'
  have hmaster := norm_integral_exp_I_phase_le_master huv hF hF' hF''_cont hF'_ne
  have hcongr : Set.EqOn (fun x ↦ |F'' x| / (F' x) ^ 2)
      (fun x ↦ F'' x / (F' x) ^ 2) (Set.uIcc u v) := by
    rw [Set.uIcc_of_le huv]; intro x hx; dsimp only; rw [abs_of_nonneg (hF''_nonneg x hx)]
  rw [intervalIntegral.integral_congr hcongr,
    integral_div_sq_eq_sub_inv huv hF' hF''_cont hF'_ne,
    abs_of_pos (hF'_pos v ⟨huv, le_rfl⟩), abs_of_pos (hF'_pos u ⟨le_rfl, huv⟩)] at hmaster
  exact hmaster.trans_eq (by ring)

private lemma norm_integral_exp_I_le_two_div_abs_of_deriv_neg_aux {u v : ℝ} {F F' F'' : ℝ → ℝ}
    (huv : u ≤ v)
    (hF : ∀ x ∈ Set.Icc u v, HasDerivWithinAt F (F' x) (Set.Icc u v) x)
    (hF' : ∀ x ∈ Set.Icc u v, HasDerivWithinAt F' (F'' x) (Set.Icc u v) x)
    (hF''_cont : ContinuousOn F'' (Set.Icc u v))
    (hF''_nonneg : ∀ x ∈ Set.Icc u v, 0 ≤ F'' x)
    (hF'_neg : ∀ x ∈ Set.Icc u v, F' x < 0) :
    ‖∫ x in u..v, Complex.exp (Complex.I * (F x : ℂ))‖ ≤ 2 / |F' v| := by
  have hF'_ne : ∀ x ∈ Set.Icc u v, F' x ≠ 0 := fun x hx ↦ (hF'_neg x hx).ne
  have hmaster := norm_integral_exp_I_phase_le_master huv hF hF' hF''_cont hF'_ne
  have hcongr : Set.EqOn (fun x ↦ |F'' x| / (F' x) ^ 2)
      (fun x ↦ F'' x / (F' x) ^ 2) (Set.uIcc u v) := by
    rw [Set.uIcc_of_le huv]; intro x hx; dsimp only; rw [abs_of_nonneg (hF''_nonneg x hx)]
  have hv_neg : F' v < 0 := hF'_neg v ⟨huv, le_rfl⟩
  have hu_neg : F' u < 0 := hF'_neg u ⟨le_rfl, huv⟩
  rw [intervalIntegral.integral_congr hcongr,
    integral_div_sq_eq_sub_inv huv hF' hF''_cont hF'_ne,
    abs_of_neg hv_neg, abs_of_neg hu_neg] at hmaster
  rw [abs_of_neg hv_neg]
  exact hmaster.trans_eq (by field_simp [hv_neg.ne, hu_neg.ne]; ring)

/-! ### Convex-phase oscillatory integral bounds -/

/-- If $u < v$ and $F : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $[u, v]$ with $F'' > 0$ and $F' > 0$
throughout $[u, v]$, then
$\left\|\int_u^v \exp(i F(x)) \, dx\right\| \le \frac{2}{F'(u)}$. -/
theorem norm_integral_exp_I_le_two_div_derivWithin_of_pos
    {u v : ℝ} {F : ℝ → ℝ} (hu : u < v)
    (hF : ContDiffOn ℝ 2 F (Set.Icc u v))
    (hF2 : ∀ x ∈ Set.Icc u v, 0 < iteratedDerivWithin 2 F (Set.Icc u v) x)
    (hF1 : ∀ x ∈ Set.Icc u v, 0 < derivWithin F (Set.Icc u v) x) :
    ‖∫ x in u..v, Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      2 / derivWithin F (Set.Icc u v) u := by
  obtain ⟨hd0, hd1, hc2⟩ := hasDerivWithinAt_of_contDiffOn_two hu hF
  exact norm_integral_exp_I_le_two_div_of_deriv_pos_aux hu.le hd0 hd1 hc2
    (fun x hx ↦ (hF2 x hx).le) hF1

/-- If $u < v$ and $F : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $[u, v]$ with $F'' > 0$ and $F' < 0$
throughout $[u, v]$, then
$\left\|\int_u^v \exp(i F(x)) \, dx\right\| \le \frac{2}{|F'(v)|}$. -/
theorem norm_integral_exp_I_le_two_div_abs_derivWithin_of_neg
    {u v : ℝ} {F : ℝ → ℝ} (hu : u < v)
    (hF : ContDiffOn ℝ 2 F (Set.Icc u v))
    (hF2 : ∀ x ∈ Set.Icc u v, 0 < iteratedDerivWithin 2 F (Set.Icc u v) x)
    (hF1 : ∀ x ∈ Set.Icc u v, derivWithin F (Set.Icc u v) x < 0) :
    ‖∫ x in u..v, Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      2 / |derivWithin F (Set.Icc u v) v| := by
  obtain ⟨hd0, hd1, hc2⟩ := hasDerivWithinAt_of_contDiffOn_two hu hF
  exact norm_integral_exp_I_le_two_div_abs_of_deriv_neg_aux hu.le hd0 hd1 hc2
    (fun x hx ↦ (hF2 x hx).le) hF1

/-- Global $C^2$ specialization of `norm_integral_exp_I_le_two_div_derivWithin_of_pos`: if $u < v$
and $F : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $\mathbb{R}$ with $F'' > 0$ and $F' > 0$ on
$[u, v]$, then $\left\|\int_u^v \exp(i F(x)) \, dx\right\| \le \frac{2}{F'(u)}$. -/
theorem norm_integral_exp_I_le_two_div_deriv_of_pos
    {u v : ℝ} {F : ℝ → ℝ} (hu : u < v)
    (hF : ContDiff ℝ 2 F)
    (hF2 : ∀ x ∈ Set.Icc u v, 0 < iteratedDeriv 2 F x)
    (hF1 : ∀ x ∈ Set.Icc u v, 0 < deriv F x) :
    ‖∫ x in u..v, Complex.exp (Complex.I * (F x : ℂ))‖ ≤ 2 / deriv F u := by
  obtain ⟨heq1, heq2⟩ := derivWithin_eq_of_contDiff_two hu hF
  rw [← heq1 u ⟨le_rfl, hu.le⟩]
  exact norm_integral_exp_I_le_two_div_derivWithin_of_pos hu hF.contDiffOn
    (fun x hx ↦ (heq2 x hx).symm ▸ hF2 x hx) (fun x hx ↦ (heq1 x hx).symm ▸ hF1 x hx)

/-- Global $C^2$ specialization of `norm_integral_exp_I_le_two_div_abs_derivWithin_of_neg`: if
$u < v$ and $F : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $\mathbb{R}$ with $F'' > 0$ and $F' < 0$ on
$[u, v]$, then $\left\|\int_u^v \exp(i F(x)) \, dx\right\| \le \frac{2}{|F'(v)|}$. -/
theorem norm_integral_exp_I_le_two_div_abs_deriv_of_neg
    {u v : ℝ} {F : ℝ → ℝ} (hu : u < v)
    (hF : ContDiff ℝ 2 F)
    (hF2 : ∀ x ∈ Set.Icc u v, 0 < iteratedDeriv 2 F x)
    (hF1 : ∀ x ∈ Set.Icc u v, deriv F x < 0) :
    ‖∫ x in u..v, Complex.exp (Complex.I * (F x : ℂ))‖ ≤ 2 / |deriv F v| := by
  obtain ⟨heq1, heq2⟩ := derivWithin_eq_of_contDiff_two hu hF
  rw [← heq1 v ⟨hu.le, le_rfl⟩]
  exact norm_integral_exp_I_le_two_div_abs_derivWithin_of_neg hu hF.contDiffOn
    (fun x hx ↦ (heq2 x hx).symm ▸ hF2 x hx) (fun x hx ↦ (heq1 x hx).symm ▸ hF1 x hx)

/-! ### Stationary phase with local curvature bound -/

private lemma norm_fresnelTail_le_one_div {a : ℝ} (ha : 0 < a) :
    ‖(Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ)‖ ≤ 1 / a := by
  have hfin : ∀ b : ℝ, a < b →
      ‖∫ y in a..b, Complex.exp (Complex.I * (y : ℂ) ^ 2)‖ ≤ 1 / a := by
    intro b hab
    let sqFn : ℝ → ℝ := fun t ↦ t ^ 2
    have h1 : ∀ y : ℝ, deriv sqFn y = 2 * y := fun y ↦ by
      simpa only [sqFn, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
        (hasDerivAt_pow 2 y).deriv
    have h2 : ∀ y : ℝ, iteratedDeriv 2 sqFn y = 2 := fun y ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext h1]
      have hd : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) y := (hasDerivAt_id y).const_mul 2
      simpa only [mul_one] using hd.deriv
    have hbound := norm_integral_exp_I_le_two_div_deriv_of_pos (F := sqFn) hab (by fun_prop)
      (fun y _ ↦ by rw [h2]; norm_num) (fun y hy ↦ by rw [h1]; linarith [hy.1])
    have hcongr : (∫ y in a..b, Complex.exp (Complex.I * (y : ℂ) ^ 2)) =
        ∫ y in a..b, Complex.exp (Complex.I * ((sqFn y : ℝ) : ℂ)) := by
      congr 1 with y; dsimp only [sqFn]; push_cast; ring_nf
    rw [hcongr]
    exact hbound.trans_eq (by rw [h1]; field_simp [ha.ne'])
  exact le_of_tendsto (Real.tendsto_intervalIntegral_exp_I_sq_atTop a).norm
    ((eventually_gt_atTop a).mono hfin)

private lemma fresnel_gaussian_main_term_eq {Fc α : ℝ} (hα : 0 < α) :
    Complex.exp (Complex.I * (Fc : ℂ)) * (((2 / Real.sqrt (α / 2) : ℝ) : ℂ) *
        ((Real.fresnelCosTail 0 : ℂ) + Complex.I * (Real.fresnelSinTail 0 : ℂ))) =
      (Real.sqrt (2 * Real.pi) : ℂ) *
        Complex.exp (Complex.I * ((Fc + Real.pi / 4 : ℝ) : ℂ)) /
        (((α ^ (1 / 2 : ℝ) : ℝ)) : ℂ) := by
  let s : ℝ := Real.sqrt (α / 2)
  change Complex.exp (Complex.I * (Fc : ℂ)) * (((2 / s : ℝ) : ℂ) * _) = _
  rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero, ← Real.sqrt_eq_rpow]
  have hexp_split : Complex.exp (Complex.I * ((Fc + Real.pi / 4 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (Fc : ℂ)) *
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) := by
    have hsum : Complex.I * ((Fc + Real.pi / 4 : ℝ) : ℂ) =
        Complex.I * (Fc : ℂ) + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hsum, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have hreal_id : (2 / s) * (Real.sqrt (Real.pi / 2) / 2) =
      Real.sqrt (2 * Real.pi) * (Real.sqrt 2 / 2) / Real.sqrt α := by
    dsimp only [s]
    rw [Real.sqrt_div Real.pi_pos.le 2, Real.sqrt_div hα.le 2, Real.sqrt_mul zero_le_two Real.pi]
    have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hα_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    field_simp [h2_ne, hα_ne]
    rw [Real.sq_sqrt zero_le_two]
  have hreal_id_c : (((2 / s : ℝ) : ℂ) * (((Real.sqrt (Real.pi / 2) / 2 : ℝ)) : ℂ)) =
      (Real.sqrt (2 * Real.pi) : ℂ) * (((Real.sqrt 2 / 2 : ℝ)) : ℂ) / (Real.sqrt α : ℂ) := by
    exact_mod_cast hreal_id
  rw [hexp_split]
  have hgoal : Complex.exp (Complex.I * (Fc : ℂ)) *
        ((((2 / s : ℝ) : ℂ) * (((Real.sqrt (Real.pi / 2) / 2 : ℝ)) : ℂ)) * (1 + Complex.I)) =
      Complex.exp (Complex.I * (Fc : ℂ)) *
        (((Real.sqrt (2 * Real.pi) : ℂ) * (((Real.sqrt 2 / 2 : ℝ)) : ℂ) /
          (Real.sqrt α : ℂ)) * (1 + Complex.I)) := by rw [hreal_id_c]
  linear_combination hgoal

private lemma norm_quadratic_fresnel_approx {Fc α c η : ℝ} (hα : 0 < α) (hη : 0 < η) :
    ‖(∫ x in (c - η)..(c + η),
          Complex.exp (Complex.I * ((Fc + (x - c) ^ 2 / 2 * α : ℝ) : ℂ))) -
        (Real.sqrt (2 * Real.pi) : ℂ) *
          Complex.exp (Complex.I * ((Fc + Real.pi / 4 : ℝ) : ℂ)) /
          (((α ^ (1 / 2 : ℝ) : ℝ)) : ℂ)‖ ≤
      4 / (η * α) := by
  let s : ℝ := Real.sqrt (α / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = α / 2 := Real.sq_sqrt (by positivity)
  let Φ : ℝ → ℂ := fun u ↦
    -((Real.fresnelCosTail u : ℂ) + Complex.I * (Real.fresnelSinTail u : ℂ))
  have hΦ_deriv : ∀ u : ℝ, HasDerivAt Φ (Complex.exp (Complex.I * ((u ^ 2 : ℝ) : ℂ))) u := by
    intro u
    have hc : HasDerivAt (fun t : ℝ ↦ (Real.fresnelCosTail t : ℂ))
        ((-Real.cos (u ^ 2) : ℝ) : ℂ) u :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (Real.hasDerivAt_fresnelCosTail u)
    have hsin : HasDerivAt (fun t : ℝ ↦ (Real.fresnelSinTail t : ℂ))
        ((-Real.sin (u ^ 2) : ℝ) : ℂ) u :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (Real.hasDerivAt_fresnelSinTail u)
    refine ((hc.add (hsin.const_mul Complex.I)).neg).congr_deriv ?_
    rw [show Complex.I * ((u ^ 2 : ℝ) : ℂ) = ((u ^ 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  let Ψ : ℝ → ℂ := fun x ↦ (s : ℂ)⁻¹ * Φ (s * (x - c))
  have hΨ_deriv : ∀ x ∈ Set.uIcc (c - η) (c + η),
      HasDerivAt Ψ (Complex.exp (Complex.I * (((x - c) ^ 2 / 2 * α : ℝ) : ℂ))) x := by
    intro x _
    have hlin0 : HasDerivAt (fun y : ℝ ↦ s * (y - c)) (s * 1) x :=
      ((hasDerivAt_id x).sub_const c).const_mul s
    have hlin : HasDerivAt (fun y : ℝ ↦ s * (y - c)) s x := by simpa only [mul_one] using hlin0
    refine (((hΦ_deriv (s * (x - c))).scomp x hlin).const_mul (s : ℂ)⁻¹).congr_deriv ?_
    have hphase : (s * (x - c)) ^ 2 = (x - c) ^ 2 / 2 * α := by rw [mul_pow, hs_sq]; ring
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    rw [Complex.real_smul, hphase]; field_simp [hs_ne]
  have hint_quad : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (((x - c) ^ 2 / 2 * α : ℝ) : ℂ)))
      volume (c - η) (c + η) :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * (((x - c) ^ 2 / 2 * α : ℝ) : ℂ))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ_deriv hint_quad
  have hfactor : (∫ x in (c - η)..(c + η),
        Complex.exp (Complex.I * ((Fc + (x - c) ^ 2 / 2 * α : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (Fc : ℂ)) *
        ∫ x in (c - η)..(c + η),
          Complex.exp (Complex.I * (((x - c) ^ 2 / 2 * α : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1 with x
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  let a : ℝ := s * η
  have ha_pos : 0 < a := mul_pos hs_pos hη
  have hcos_symm : Real.fresnelCosTail (-a) - Real.fresnelCosTail a =
      2 * Real.fresnelCosTail 0 - 2 * Real.fresnelCosTail a := by
    rw [Real.fresnelCosTail_def (-a), Real.fresnelCosTail_def a, Real.fresnelCosTail_zero,
      neg_mul, Real.fresnelC_neg]; ring
  have hsin_symm : Real.fresnelSinTail (-a) - Real.fresnelSinTail a =
      2 * Real.fresnelSinTail 0 - 2 * Real.fresnelSinTail a := by
    rw [Real.fresnelSinTail_def (-a), Real.fresnelSinTail_def a, Real.fresnelSinTail_zero,
      neg_mul, Real.fresnelS_neg]; ring
  have hΨ_diff : Ψ (c + η) - Ψ (c - η) =
      ((2 / s : ℝ) : ℂ) *
        (((Real.fresnelCosTail 0 : ℂ) + Complex.I * (Real.fresnelSinTail 0 : ℂ)) -
          ((Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ))) := by
    dsimp only [Ψ, Φ]
    rw [show s * (c + η - c) = a by dsimp only [a]; ring,
      show s * (c - η - c) = -a by dsimp only [a]; ring]
    have hc_eq : ((Real.fresnelCosTail (-a) : ℂ) - (Real.fresnelCosTail a : ℂ)) =
        2 * (Real.fresnelCosTail 0 : ℂ) - 2 * (Real.fresnelCosTail a : ℂ) := by
      exact_mod_cast hcos_symm
    have hs_eq : ((Real.fresnelSinTail (-a) : ℂ) - (Real.fresnelSinTail a : ℂ)) =
        2 * (Real.fresnelSinTail 0 : ℂ) - 2 * (Real.fresnelSinTail a : ℂ) := by
      exact_mod_cast hsin_symm
    push_cast; rw [div_eq_mul_inv]
    linear_combination (s : ℂ)⁻¹ * hc_eq + (s : ℂ)⁻¹ * Complex.I * hs_eq
  have hcancel : ∀ z k b d : ℂ, z * (k * (b - d)) - z * (k * b) = -(z * (k * d)) :=
    fun _ _ _ _ ↦ by ring
  rw [hfactor, hftc, hΨ_diff, ← fresnel_gaussian_main_term_eq hα, hcancel, norm_neg, norm_mul,
    Complex.norm_exp_I_mul_ofReal, one_mul, norm_mul,
    Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / s)]
  calc
    2 / s * ‖(Real.fresnelCosTail a : ℂ) + Complex.I * (Real.fresnelSinTail a : ℂ)‖
        ≤ 2 / s * (1 / a) :=
      mul_le_mul_of_nonneg_left (norm_fresnelTail_le_one_div ha_pos) (by positivity)
    _ = 4 / (η * α) := by
      dsimp only [a]
      rw [show 2 / s * (1 / (s * η)) = 2 / (s ^ 2 * η) by field_simp [hs_pos.ne', hη.ne'], hs_sq]
      field_simp [hα.ne', hη.ne']; ring

private lemma taylor_quadratic_remainder_le {A B c η l₃ : ℝ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Set.Icc A B))
    (hc : c ∈ Set.Ioo A B)
    (hFc' : derivWithin F (Set.Icc A B) c = 0)
    (hsub : Set.Icc (c - η) (c + η) ⊆ Set.Icc A B)
    (hF3_le : ∀ x ∈ Set.Icc A B, |iteratedDerivWithin 3 F (Set.Icc A B) x| ≤ l₃)
    {x : ℝ} (hx : x ∈ Set.Icc (c - η) (c + η)) :
    |F x - (F c + (x - c) ^ 2 / 2 * iteratedDerivWithin 2 F (Set.Icc A B) c)| ≤
      |x - c| ^ 3 / 6 * l₃ := by
  have hAB : A < B := hc.1.trans hc.2
  have huAB : UniqueDiffOn ℝ (Set.Icc A B) := uniqueDiffOn_Icc hAB
  by_cases hcx : c = x
  · subst hcx; simp
  · have hcx_sub : Set.uIcc c x ⊆ Set.Icc A B :=
      (Set.uIcc_subset_Icc ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩ hx).trans hsub
    have hF_cx : ContDiffOn ℝ 3 F (Set.uIcc c x) := hF.mono hcx_sub
    have hu_cx : UniqueDiffOn ℝ (Set.uIcc c x) := uniqueDiffOn_uIcc hcx
    have hd2 : DifferentiableOn ℝ (iteratedDerivWithin 2 F (Set.uIcc c x)) (Set.uIcc c x) :=
      hF_cx.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num) hu_cx
    obtain ⟨x', hx'_mem, hx'_eq⟩ :=
      taylor_mean_remainder_lagrange hcx hF_cx.of_succ (hd2.mono Set.Ioo_subset_Icc_self)
    have hF_at_c : ContDiffAt ℝ 3 F c := hF.contDiffAt (Icc_mem_nhds hc.1 hc.2)
    have h_id1 : derivWithin F (Set.uIcc c x) c = derivWithin F (Set.Icc A B) c := by
      simpa only [iteratedDerivWithin_one] using
        (iteratedDerivWithin_eq_iteratedDeriv (n := 1) hu_cx
          (hF_at_c.of_le (by norm_num)) Set.left_mem_uIcc).trans
          (iteratedDerivWithin_eq_iteratedDeriv (n := 1) huAB
            (hF_at_c.of_le (by norm_num)) (Set.Ioo_subset_Icc_self hc)).symm
    have h_id2 : iteratedDerivWithin 2 F (Set.uIcc c x) c =
        iteratedDerivWithin 2 F (Set.Icc A B) c :=
      (iteratedDerivWithin_eq_iteratedDeriv (n := 2) hu_cx
        (hF_at_c.of_le (by norm_num)) Set.left_mem_uIcc).trans
        (iteratedDerivWithin_eq_iteratedDeriv (n := 2) huAB
          (hF_at_c.of_le (by norm_num)) (Set.Ioo_subset_Icc_self hc)).symm
    have htaylor_eval : taylorWithinEval F 2 (Set.uIcc c x) c x =
        F c + (x - c) ^ 2 / 2 * iteratedDerivWithin 2 F (Set.Icc A B) c := by
      rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, zero_add, pow_one,
        iteratedDerivWithin_one, smul_eq_mul]
      rw [h_id1, hFc', h_id2]; ring
    have hx'_Ioo : x' ∈ Set.Ioo A B := by
      rw [Set.uIoo] at hx'_mem
      exact ⟨lt_of_le_of_lt (le_min hc.1.le (hsub hx).1) hx'_mem.1,
        lt_of_lt_of_le hx'_mem.2 (max_le hc.2.le (hsub hx).2)⟩
    have hF_at_x' : ContDiffAt ℝ 3 F x' := hF.contDiffAt (Icc_mem_nhds hx'_Ioo.1 hx'_Ioo.2)
    have h_id3 : iteratedDerivWithin 3 F (Set.uIcc c x) x' =
        iteratedDerivWithin 3 F (Set.Icc A B) x' :=
      (iteratedDerivWithin_eq_iteratedDeriv hu_cx hF_at_x'
        (Set.Ioo_subset_Icc_self hx'_mem)).trans
        (iteratedDerivWithin_eq_iteratedDeriv huAB hF_at_x' (Set.Ioo_subset_Icc_self hx'_Ioo)).symm
    rw [htaylor_eval, h_id3] at hx'_eq
    have hfac : ((2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hx'_eq, hfac, abs_div, abs_mul, abs_pow, show |(6 : ℝ)| = 6 by norm_num]
    calc
      |iteratedDerivWithin 3 F (Set.Icc A B) x'| * |x - c| ^ 3 / 6
          ≤ l₃ * |x - c| ^ 3 / 6 := by gcongr; exact hF3_le x' (Set.Ioo_subset_Icc_self hx'_Ioo)
      _ = |x - c| ^ 3 / 6 * l₃ := by ring

private lemma norm_integral_exp_I_sub_quadratic_le {A B c η l₃ : ℝ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Set.Icc A B))
    (hc : c ∈ Set.Ioo A B)
    (hFc' : derivWithin F (Set.Icc A B) c = 0)
    (hη : 0 < η)
    (hsub : Set.Icc (c - η) (c + η) ⊆ Set.Icc A B)
    (hF3_le : ∀ x ∈ Set.Icc A B, |iteratedDerivWithin 3 F (Set.Icc A B) x| ≤ l₃) :
    ‖(∫ x in (c - η)..(c + η), Complex.exp (Complex.I * (F x : ℂ))) -
        ∫ x in (c - η)..(c + η),
          Complex.exp (Complex.I *
            ((F c + (x - c) ^ 2 / 2 * iteratedDerivWithin 2 F (Set.Icc A B) c : ℝ) : ℂ))‖ ≤
      η ^ 4 * l₃ / 12 := by
  let Q : ℝ → ℝ := fun x ↦ F c + (x - c) ^ 2 / 2 * iteratedDerivWithin 2 F (Set.Icc A B) c
  have hintF : IntervalIntegrable (fun x ↦ Complex.exp (Complex.I * (F x : ℂ)))
      volume (c - η) (c + η) :=
    (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn
          (hF.continuousOn.mono hsub)))).intervalIntegrable_of_Icc (by linarith)
  have hintQ : IntervalIntegrable (fun x ↦ Complex.exp (Complex.I * (Q x : ℂ)))
      volume (c - η) (c + η) :=
    (by fun_prop : Continuous fun x ↦
      Complex.exp (Complex.I * (Q x : ℂ))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hintF hintQ]
  have hmaj_cont : Continuous (fun x : ℝ ↦ |x - c| ^ 3 / 6 * l₃) := by fun_prop
  have hpt : ∀ x ∈ Set.Ioc (c - η) (c + η),
      ‖Complex.exp (Complex.I * (F x : ℂ)) - Complex.exp (Complex.I * (Q x : ℂ))‖ ≤
        |x - c| ^ 3 / 6 * l₃ := by
    intro x hx
    have hfactor_exp : Complex.exp (Complex.I * (F x : ℂ)) -
          Complex.exp (Complex.I * (Q x : ℂ)) =
        Complex.exp (Complex.I * (Q x : ℂ)) *
          (Complex.exp (Complex.I * ((F x - Q x : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hfactor_exp, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    exact (norm_exp_I_mul_ofReal_sub_one_le (F x - Q x)).trans
      (taylor_quadratic_remainder_le hF hc hFc' hsub hF3_le (Set.Ioc_subset_Icc_self hx))
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith : c - η ≤ c + η)
    (Eventually.of_forall hpt)
    (hmaj_cont.intervalIntegrable (μ := volume) (c - η) (c + η))).trans ?_
  have hint_split := (intervalIntegral.integral_add_adjacent_intervals
    (hmaj_cont.intervalIntegrable (μ := volume) (c - η) c)
    (hmaj_cont.intervalIntegrable (μ := volume) c (c + η))).symm
  have hleft_eval : ∫ x in (c - η)..c, |x - c| ^ 3 / 6 * l₃ = η ^ 4 * l₃ / 24 := by
    have hcongr : Set.EqOn (fun x : ℝ ↦ |x - c| ^ 3 / 6 * l₃)
        (fun x : ℝ ↦ (c - x) ^ 3 / 6 * l₃) (Set.uIcc (c - η) c) := by
      rw [Set.uIcc_of_le (by linarith)]; intro x hx; dsimp only
      rw [abs_of_nonpos (by linarith [hx.2]), neg_sub]
    have hd : ∀ x ∈ Set.uIcc (c - η) c,
        HasDerivAt (fun y : ℝ ↦ -((c - y) ^ 4 / 24 * l₃)) ((c - x) ^ 3 / 6 * l₃) x := by
      intro x _
      have hlin : HasDerivAt (fun y : ℝ ↦ c - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub c
      exact (((hlin.pow 4).div_const 24 |>.mul_const l₃).neg).congr_deriv (by ring)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ ↦ (c - x) ^ 3 / 6 * l₃).intervalIntegrable _ _)]
    ring
  have hright_eval : ∫ x in c..(c + η), |x - c| ^ 3 / 6 * l₃ = η ^ 4 * l₃ / 24 := by
    have hcongr : Set.EqOn (fun x : ℝ ↦ |x - c| ^ 3 / 6 * l₃)
        (fun x : ℝ ↦ (x - c) ^ 3 / 6 * l₃) (Set.uIcc c (c + η)) := by
      rw [Set.uIcc_of_le (by linarith)]; intro x hx; dsimp only
      rw [abs_of_nonneg (by linarith [hx.1])]
    have hd : ∀ x ∈ Set.uIcc c (c + η),
        HasDerivAt (fun y : ℝ ↦ (y - c) ^ 4 / 24 * l₃) ((x - c) ^ 3 / 6 * l₃) x := by
      intro x _
      have hlin : HasDerivAt (fun y : ℝ ↦ y - c) 1 x := by
        simpa using (hasDerivAt_id x).sub_const c
      exact (((hlin.pow 4).div_const 24).mul_const l₃).congr_deriv (by ring)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ ↦ (x - c) ^ 3 / 6 * l₃).intervalIntegrable _ _)]
    ring
  rw [hint_split, hleft_eval, hright_eval]; linarith

private lemma derivWithin_tail_bounds_of_critical {A B c l₂ η : ℝ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Set.Icc A B))
    (hF2_pos : ∀ x ∈ Set.Ioo A B, 0 < iteratedDerivWithin 2 F (Set.Icc A B) x)
    (hc : c ∈ Set.Ioo A B)
    (hFc' : derivWithin F (Set.Icc A B) c = 0)
    (hη : 0 < η)
    (hsub : Set.Icc (c - η) (c + η) ⊆ Set.Icc A B)
    (hF2_ge : ∀ x ∈ Set.Icc (c - η) (c + η), l₂ ≤ iteratedDerivWithin 2 F (Set.Icc A B) x) :
    (∀ x ∈ Set.Icc A B, 0 ≤ iteratedDerivWithin 2 F (Set.Icc A B) x) ∧
      StrictMonoOn (derivWithin F (Set.Icc A B)) (Set.Icc A B) ∧
      derivWithin F (Set.Icc A B) (c - η) ≤ -(η * l₂) ∧
      η * l₂ ≤ derivWithin F (Set.Icc A B) (c + η) := by
  have hAB : A < B := hc.1.trans hc.2
  obtain ⟨_, hd1, hc2⟩ := hasDerivWithinAt_of_contDiffOn_two hAB hF
  let F' : ℝ → ℝ := derivWithin F (Set.Icc A B)
  let F'' : ℝ → ℝ := iteratedDerivWithin 2 F (Set.Icc A B)
  have hF''_nonneg : ∀ x ∈ Set.Icc A B, 0 ≤ F'' x := by
    intro x hx
    have hx_cl : x ∈ closure (Set.Ioo A B) := by rwa [closure_Ioo hAB.ne]
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx_cl
    have hu_lim' : Tendsto u atTop (𝓝[Set.Icc A B] x) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hu_lim, Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hu_mem n)⟩
    exact ge_of_tendsto ((hc2 x hx).tendsto.comp hu_lim')
      (Eventually.of_forall fun n ↦ (hF2_pos (u n) (hu_mem n)).le)
  have hF'_cont_AB : ContinuousOn F' (Set.Icc A B) := fun z hz ↦ (hd1 z hz).continuousWithinAt
  have hmvt : ∀ {x y : ℝ}, x ∈ Set.Icc A B → y ∈ Set.Icc A B → x < y →
      ∃ ξ ∈ Set.Ioo x y, F' y - F' x = F'' ξ * (y - x) := by
    intro x y hx hy hxy
    have hder : ∀ z ∈ Set.Ioo x y, HasDerivAt F' (F'' z) z := by
      intro z hz
      have hz_Ioo : z ∈ Set.Ioo A B := ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
      exact (hd1 z (Set.Ioo_subset_Icc_self hz_Ioo)).hasDerivAt (Icc_mem_nhds hz_Ioo.1 hz_Ioo.2)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope F' F'' hxy
      (hF'_cont_AB.mono (Set.Icc_subset_Icc hx.1 hy.2)) hder
    exact ⟨ξ, hξ_mem, by rw [hξ_eq, div_mul_cancel₀ _ (sub_pos.mpr hxy).ne']⟩
  have hF'_mono : StrictMonoOn F' (Set.Icc A B) := by
    intro x hx y hy hxy
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hmvt hx hy hxy
    have hξ_Ioo : ξ ∈ Set.Ioo A B := ⟨lt_of_le_of_lt hx.1 hξ_mem.1, lt_of_lt_of_le hξ_mem.2 hy.2⟩
    have hpos : 0 < F'' ξ * (y - x) := mul_pos (hF2_pos ξ hξ_Ioo) (sub_pos.mpr hxy)
    linarith
  have hleft : F' (c - η) ≤ -(η * l₂) := by
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      hmvt (hsub ⟨le_rfl, by linarith⟩) (Set.Ioo_subset_Icc_self hc) (by linarith)
    have hξ_ge : l₂ ≤ F'' ξ := hF2_ge ξ ⟨hξ_mem.1.le, by linarith [hξ_mem.2]⟩
    have h1 : F' c = 0 := hFc'
    rw [h1, show c - (c - η) = η by ring] at hξ_eq; nlinarith
  have hright : η * l₂ ≤ F' (c + η) := by
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      hmvt (Set.Ioo_subset_Icc_self hc) (hsub ⟨by linarith, le_rfl⟩) (by linarith)
    have hξ_ge : l₂ ≤ F'' ξ := hF2_ge ξ ⟨by linarith [hξ_mem.1], hξ_mem.2.le⟩
    have h1 : F' c = 0 := hFc'
    rw [h1, show c + η - c = η by ring] at hξ_eq; nlinarith
  exact ⟨hF''_nonneg, hF'_mono, hleft, hright⟩

private lemma norm_integral_exp_I_sub_stationaryPhase_sharp_aux
    {A B : ℝ} {F : ℝ → ℝ} {c l₂ l₃ η : ℝ}
    (hF : ContDiffOn ℝ 3 F (Set.Icc A B))
    (hF2_pos : ∀ x ∈ Set.Ioo A B, 0 < iteratedDerivWithin 2 F (Set.Icc A B) x)
    (hc : c ∈ Set.Ioo A B)
    (hFc' : derivWithin F (Set.Icc A B) c = 0)
    (hl₂ : 0 < l₂)
    (hη : 0 < η)
    (hsub : Set.Icc (c - η) (c + η) ⊆ Set.Icc A B)
    (hF2_ge : ∀ x ∈ Set.Icc (c - η) (c + η), l₂ ≤ iteratedDerivWithin 2 F (Set.Icc A B) x)
    (hF3_le : ∀ x ∈ Set.Icc A B, |iteratedDerivWithin 3 F (Set.Icc A B) x| ≤ l₃) :
    ‖(∫ x in A..B, Complex.exp (Complex.I * (F x : ℂ))) -
        (Real.sqrt (2 * Real.pi) : ℂ) *
          Complex.exp (Complex.I * ((F c + Real.pi / 4 : ℝ) : ℂ)) /
          (((iteratedDerivWithin 2 F (Set.Icc A B) c) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
      8 / (η * l₂) + η ^ 4 * l₃ / 12 := by
  have hAB : A < B := hc.1.trans hc.2
  have hF2 : ContDiffOn ℝ 2 F (Set.Icc A B) := hF.of_le (by norm_num)
  obtain ⟨hd0, hd1, hc2⟩ := hasDerivWithinAt_of_contDiffOn_two hAB hF2
  obtain ⟨hF''_nonneg, hF'_mono, hF'_left_le, hF'_right_ge⟩ :=
    derivWithin_tail_bounds_of_critical hF2 hF2_pos hc hFc' hη hsub hF2_ge
  let F' : ℝ → ℝ := derivWithin F (Set.Icc A B)
  let F'' : ℝ → ℝ := iteratedDerivWithin 2 F (Set.Icc A B)
  have hcη_left_mem : c - η ∈ Set.Icc (c - η) (c + η) := ⟨le_rfl, by linarith⟩
  have hcη_right_mem : c + η ∈ Set.Icc (c - η) (c + η) := ⟨by linarith, le_rfl⟩
  have hAcη : A ≤ c - η := (hsub hcη_left_mem).1
  have hcηB : c + η ≤ B := (hsub hcη_right_mem).2
  have hI1 : ‖∫ x in A..(c - η), Complex.exp (Complex.I * (F x : ℂ))‖ ≤ 2 / (η * l₂) := by
    rcases eq_or_lt_of_le hAcη with hA_eq | hA_lt
    · rw [hA_eq, intervalIntegral.integral_same, norm_zero]; positivity
    · have hsub1 : Set.Icc A (c - η) ⊆ Set.Icc A B :=
        Set.Icc_subset_Icc_right (hsub hcη_left_mem).2
      have hF'_neg : ∀ x ∈ Set.Icc A (c - η), F' x < 0 := fun x hx ↦ by
        have hle := hF'_mono.monotoneOn (hsub1 hx) (hsub hcη_left_mem) hx.2
        nlinarith [mul_pos hη hl₂]
      have hb1 := norm_integral_exp_I_le_two_div_abs_of_deriv_neg_aux hA_lt.le
        (fun x hx ↦ (hd0 x (hsub1 hx)).mono hsub1) (fun x hx ↦ (hd1 x (hsub1 hx)).mono hsub1)
        (hc2.mono hsub1) (fun x hx ↦ hF''_nonneg x (hsub1 hx)) hF'_neg
      have habs_ge : η * l₂ ≤ |F' (c - η)| := by
        rw [abs_of_neg (by nlinarith [mul_pos hη hl₂])]; linarith
      exact hb1.trans (div_le_div_of_nonneg_left zero_le_two (mul_pos hη hl₂) habs_ge)
  have hI3 : ‖∫ x in (c + η)..B, Complex.exp (Complex.I * (F x : ℂ))‖ ≤ 2 / (η * l₂) := by
    rcases eq_or_lt_of_le hcηB with hB_eq | hB_lt
    · rw [← hB_eq, intervalIntegral.integral_same, norm_zero]; positivity
    · have hsub3 : Set.Icc (c + η) B ⊆ Set.Icc A B :=
        Set.Icc_subset_Icc_left (hsub hcη_right_mem).1
      have hF'_pos : ∀ x ∈ Set.Icc (c + η) B, 0 < F' x := fun x hx ↦ by
        have hge := hF'_mono.monotoneOn (hsub hcη_right_mem) (hsub3 hx) hx.1
        nlinarith [mul_pos hη hl₂]
      have hb3 := norm_integral_exp_I_le_two_div_of_deriv_pos_aux hB_lt.le
        (fun x hx ↦ (hd0 x (hsub3 hx)).mono hsub3) (fun x hx ↦ (hd1 x (hsub3 hx)).mono hsub3)
        (hc2.mono hsub3) (fun x hx ↦ hF''_nonneg x (hsub3 hx)) hF'_pos
      exact hb3.trans (div_le_div_of_nonneg_left zero_le_two (mul_pos hη hl₂) hF'_right_ge)
  let Q : ℝ → ℝ := fun x ↦ F c + (x - c) ^ 2 / 2 * F'' c
  have hS := norm_integral_exp_I_sub_quadratic_le hF hc hFc' hη hsub hF3_le
  have hF''c_ge : l₂ ≤ F'' c := hF2_ge c ⟨by linarith, by linarith⟩
  have hQ_approx :
      ‖(∫ x in (c - η)..(c + η), Complex.exp (Complex.I * (Q x : ℂ))) -
          (Real.sqrt (2 * Real.pi) : ℂ) *
            Complex.exp (Complex.I * ((F c + Real.pi / 4 : ℝ) : ℂ)) /
            (((F'' c ^ (1 / 2 : ℝ) : ℝ)) : ℂ)‖ ≤
        4 / (η * l₂) :=
    (norm_quadratic_fresnel_approx (lt_of_lt_of_le hl₂ hF''c_ge) hη).trans
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos hη hl₂)
        (mul_le_mul_of_nonneg_left hF''c_ge hη.le))
  have hexp_cont : ContinuousOn (fun x ↦ Complex.exp (Complex.I * (F x : ℂ))) (Set.Icc A B) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hF.continuousOn))
  have hint1 := (hexp_cont.mono
    (Set.Icc_subset_Icc_right (hsub hcη_left_mem).2)).intervalIntegrable_of_Icc (μ := volume) hAcη
  have hint2 := (hexp_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume)
    (by linarith : c - η ≤ c + η)
  have hint3 := (hexp_cont.mono
    (Set.Icc_subset_Icc_left (hsub hcη_right_mem).1)).intervalIntegrable_of_Icc (μ := volume) hcηB
  have hsplit : (∫ x in A..B, Complex.exp (Complex.I * (F x : ℂ))) =
      (∫ x in A..(c - η), Complex.exp (Complex.I * (F x : ℂ))) +
        (∫ x in (c - η)..(c + η), Complex.exp (Complex.I * (F x : ℂ))) +
        (∫ x in (c + η)..B, Complex.exp (Complex.I * (F x : ℂ))) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3]
  let mainTerm : ℂ := (Real.sqrt (2 * Real.pi) : ℂ) *
    Complex.exp (Complex.I * ((F c + Real.pi / 4 : ℝ) : ℂ)) /
    (((F'' c ^ (1 / 2 : ℝ) : ℝ)) : ℂ)
  have hdecomp : (∫ x in A..B, Complex.exp (Complex.I * (F x : ℂ))) - mainTerm =
      (∫ x in A..(c - η), Complex.exp (Complex.I * (F x : ℂ))) +
        ((∫ x in (c - η)..(c + η), Complex.exp (Complex.I * (F x : ℂ))) -
          ∫ x in (c - η)..(c + η), Complex.exp (Complex.I * (Q x : ℂ))) +
        ((∫ x in (c - η)..(c + η), Complex.exp (Complex.I * (Q x : ℂ))) - mainTerm) +
        (∫ x in (c + η)..B, Complex.exp (Complex.I * (F x : ℂ))) := by
    rw [hsplit]; ring
  calc
    ‖(∫ x in A..B, Complex.exp (Complex.I * (F x : ℂ))) - mainTerm‖
        ≤ ‖∫ x in A..(c - η), Complex.exp (Complex.I * (F x : ℂ))‖ +
          ‖(∫ x in (c - η)..(c + η), Complex.exp (Complex.I * (F x : ℂ))) -
            ∫ x in (c - η)..(c + η), Complex.exp (Complex.I * (Q x : ℂ))‖ +
          ‖(∫ x in (c - η)..(c + η), Complex.exp (Complex.I * (Q x : ℂ))) - mainTerm‖ +
          ‖∫ x in (c + η)..B, Complex.exp (Complex.I * (F x : ℂ))‖ := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans ?_; gcongr
      refine (norm_add_le _ _).trans ?_; gcongr
      exact norm_add_le _ _
    _ ≤ 2 / (η * l₂) + η ^ 4 * l₃ / 12 + 4 / (η * l₂) + 2 / (η * l₂) := by gcongr
    _ = 8 / (η * l₂) + η ^ 4 * l₃ / 12 := by ring

/-- **Stationary phase approximation** on $[A, B]$ with explicit constant $8$: if $F$ is $C^3$ on
$[A, B]$ with $F'' > 0$ on $(A, B)$, $c \in (A, B)$ satisfies $F'(c) = 0$, and for $l_2 > 0$,
$\eta > 0$ with $[c - \eta, c + \eta] \subseteq [A, B]$ one has $F'' \ge l_2$ on
$[c - \eta, c + \eta]$ and $|F'''| \le l_3$ on $[A, B]$, then
$$
\left\|\int_A^B e^{i F(x)} \, dx - \sqrt{2\pi} \frac{e^{i(F(c) + \pi/4)}}{F''(c)^{1/2}}\right\|
\le 8 \left(\frac{1}{\eta l_2} + \eta^4 l_3\right).
$$ -/
theorem norm_integral_exp_I_sub_stationaryPhase_derivWithin_le
    {A B : ℝ} {F : ℝ → ℝ} {c l₂ l₃ η : ℝ}
    (hF : ContDiffOn ℝ 3 F (Set.Icc A B))
    (hF2_pos : ∀ x ∈ Set.Ioo A B, 0 < iteratedDerivWithin 2 F (Set.Icc A B) x)
    (hc : c ∈ Set.Ioo A B)
    (hFc' : derivWithin F (Set.Icc A B) c = 0)
    (hl₂ : 0 < l₂)
    (hη : 0 < η)
    (hsub : Set.Icc (c - η) (c + η) ⊆ Set.Icc A B)
    (hF2_ge : ∀ x ∈ Set.Icc (c - η) (c + η), l₂ ≤ iteratedDerivWithin 2 F (Set.Icc A B) x)
    (hF3_le : ∀ x ∈ Set.Icc A B, |iteratedDerivWithin 3 F (Set.Icc A B) x| ≤ l₃) :
    ‖(∫ x in A..B, Complex.exp (Complex.I * (F x : ℂ))) -
        (Real.sqrt (2 * Real.pi) : ℂ) *
          Complex.exp (Complex.I * ((F c + Real.pi / 4 : ℝ) : ℂ)) /
          (((iteratedDerivWithin 2 F (Set.Icc A B) c) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
      8 * (1 / (η * l₂) + η ^ 4 * l₃) := by
  have hsharp := norm_integral_exp_I_sub_stationaryPhase_sharp_aux
    hF hF2_pos hc hFc' hl₂ hη hsub hF2_ge hF3_le
  have hl₃_nonneg : 0 ≤ l₃ := (abs_nonneg _).trans (hF3_le c (Set.Ioo_subset_Icc_self hc))
  have hη4_nonneg : 0 ≤ η ^ 4 * l₃ := mul_nonneg (pow_nonneg hη.le 4) hl₃_nonneg
  rw [show 8 * (1 / (η * l₂) + η ^ 4 * l₃) = 8 / (η * l₂) + 8 * (η ^ 4 * l₃) by ring]
  linarith

/-- **Stationary phase approximation** (universal absolute-constant form on $[A, B]$): there exists
an absolute constant $C > 0$ such that for every interval $[A, B]$, every $C^3$ phase
$F : \mathbb{R} \to \mathbb{R}$ on $[A, B]$ with $F'' > 0$ on $(A, B)$, every stationary point
$c \in (A, B)$ with $F'(c) = 0$, and all $l_2, l_3, \eta > 0$ with
$[c - \eta, c + \eta] \subseteq [A, B]$, $F'' \ge l_2$ on $[c - \eta, c + \eta]$, and
$|F'''| \le l_3$ on $[A, B]$,
$$
\left\|\int_A^B e^{i F(x)} \, dx - \sqrt{2\pi} \frac{e^{i(F(c) + \pi/4)}}{F''(c)^{1/2}}\right\|
\le C \left(\frac{1}{\eta l_2} + \eta^4 l_3\right).
$$ -/
theorem exists_stationaryPhase_derivWithin_bound :
    ∃ C > 0, ∀ {A B : ℝ} {F : ℝ → ℝ} {c l₂ l₃ η : ℝ},
      ContDiffOn ℝ 3 F (Set.Icc A B) →
      (∀ x ∈ Set.Ioo A B, 0 < iteratedDerivWithin 2 F (Set.Icc A B) x) →
      c ∈ Set.Ioo A B →
      derivWithin F (Set.Icc A B) c = 0 →
      0 < l₂ →
      0 < l₃ →
      0 < η →
      Set.Icc (c - η) (c + η) ⊆ Set.Icc A B →
      (∀ x ∈ Set.Icc (c - η) (c + η), l₂ ≤ iteratedDerivWithin 2 F (Set.Icc A B) x) →
      (∀ x ∈ Set.Icc A B, |iteratedDerivWithin 3 F (Set.Icc A B) x| ≤ l₃) →
      ‖(∫ x in A..B, Complex.exp (Complex.I * (F x : ℂ))) -
          (Real.sqrt (2 * Real.pi) : ℂ) *
            Complex.exp (Complex.I * ((F c + Real.pi / 4 : ℝ) : ℂ)) /
            (((iteratedDerivWithin 2 F (Set.Icc A B) c) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
        C * (1 / (η * l₂) + η ^ 4 * l₃) := by
  refine ⟨8, by norm_num, ?_⟩
  intro A B F c l₂ l₃ η hF hF2 hc hFc' hl₂ hl₃ hη hsub hF2_ge hF3_le
  have hsharp := norm_integral_exp_I_sub_stationaryPhase_sharp_aux
    hF hF2 hc hFc' hl₂ hη hsub hF2_ge hF3_le
  have hη4_pos : 0 < η ^ 4 * l₃ := mul_pos (pow_pos hη 4) hl₃
  rw [show 8 * (1 / (η * l₂) + η ^ 4 * l₃) = 8 / (η * l₂) + 8 * (η ^ 4 * l₃) by ring]
  linarith

/-- Global $C^3$ specialization of `norm_integral_exp_I_sub_stationaryPhase_derivWithin_le` with
explicit constant $8$: if $F : \mathbb{R} \to \mathbb{R}$ is $C^3$ on $\mathbb{R}$ with $F'' > 0$
on $(A, B)$, $c \in (A, B)$ satisfies $F'(c) = 0$, and for $l_2 > 0$, $\eta > 0$ with
$[c - \eta, c + \eta] \subseteq [A, B]$ one has $F'' \ge l_2$ on $[c - \eta, c + \eta]$ and
$|F'''| \le l_3$ on $[A, B]$, then
$$
\left\|\int_A^B e^{i F(x)} \, dx - \sqrt{2\pi} \frac{e^{i(F(c) + \pi/4)}}{F''(c)^{1/2}}\right\|
\le 8 \left(\frac{1}{\eta l_2} + \eta^4 l_3\right).
$$ -/
theorem norm_integral_exp_I_sub_stationaryPhase_le
    {A B : ℝ} {F : ℝ → ℝ} {c l₂ l₃ η : ℝ}
    (hF : ContDiff ℝ 3 F)
    (hF2_pos : ∀ x ∈ Set.Ioo A B, 0 < iteratedDeriv 2 F x)
    (hc : c ∈ Set.Ioo A B)
    (hFc' : deriv F c = 0)
    (hl₂ : 0 < l₂)
    (hη : 0 < η)
    (hsub : Set.Icc (c - η) (c + η) ⊆ Set.Icc A B)
    (hF2_ge : ∀ x ∈ Set.Icc (c - η) (c + η), l₂ ≤ iteratedDeriv 2 F x)
    (hF3_le : ∀ x ∈ Set.Icc A B, |iteratedDeriv 3 F x| ≤ l₃) :
    ‖(∫ x in A..B, Complex.exp (Complex.I * (F x : ℂ))) -
        (Real.sqrt (2 * Real.pi) : ℂ) *
          Complex.exp (Complex.I * ((F c + Real.pi / 4 : ℝ) : ℂ)) /
          (((iteratedDeriv 2 F c) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
      8 * (1 / (η * l₂) + η ^ 4 * l₃) := by
  obtain ⟨heq1, heq2, heq3⟩ := derivWithin_eq_of_contDiff_three (hc.1.trans hc.2) hF
  have hc_mem : c ∈ Set.Icc A B := Set.Ioo_subset_Icc_self hc
  rw [← heq2 c hc_mem]
  exact norm_integral_exp_I_sub_stationaryPhase_derivWithin_le hF.contDiffOn
    (fun x hx ↦ (heq2 x (Set.Ioo_subset_Icc_self hx)).symm ▸ hF2_pos x hx)
    hc ((heq1 c hc_mem).trans hFc') hl₂ hη hsub
    (fun x hx ↦ (heq2 x (hsub hx)).symm ▸ hF2_ge x hx)
    (fun x hx ↦ (heq3 x hx).symm ▸ hF3_le x hx)

/-- Global $C^3$ specialization of `exists_stationaryPhase_derivWithin_bound`: there exists an
absolute constant $C > 0$ bounding the stationary phase remainder by
$C \left(\frac{1}{\eta l_2} + \eta^4 l_3\right)$ for all globally $C^3$ phases
$F : \mathbb{R} \to \mathbb{R}$. -/
theorem exists_stationaryPhase_bound :
    ∃ C > 0, ∀ {A B : ℝ} {F : ℝ → ℝ} {c l₂ l₃ η : ℝ},
      ContDiff ℝ 3 F →
      (∀ x ∈ Set.Ioo A B, 0 < iteratedDeriv 2 F x) →
      c ∈ Set.Ioo A B →
      deriv F c = 0 →
      0 < l₂ →
      0 < l₃ →
      0 < η →
      Set.Icc (c - η) (c + η) ⊆ Set.Icc A B →
      (∀ x ∈ Set.Icc (c - η) (c + η), l₂ ≤ iteratedDeriv 2 F x) →
      (∀ x ∈ Set.Icc A B, |iteratedDeriv 3 F x| ≤ l₃) →
      ‖(∫ x in A..B, Complex.exp (Complex.I * (F x : ℂ))) -
          (Real.sqrt (2 * Real.pi) : ℂ) *
            Complex.exp (Complex.I * ((F c + Real.pi / 4 : ℝ) : ℂ)) /
            (((iteratedDeriv 2 F c) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤
        C * (1 / (η * l₂) + η ^ 4 * l₃) := by
  obtain ⟨C, hC, hbound⟩ := exists_stationaryPhase_derivWithin_bound
  refine ⟨C, hC, ?_⟩
  intro A B F c l₂ l₃ η hF hF2 hc hFc' hl₂ hl₃ hη hsub hF2_ge hF3_le
  obtain ⟨heq1, heq2, heq3⟩ := derivWithin_eq_of_contDiff_three (hc.1.trans hc.2) hF
  have hc_mem : c ∈ Set.Icc A B := Set.Ioo_subset_Icc_self hc
  rw [← heq2 c hc_mem]
  exact hbound hF.contDiffOn
    (fun x hx ↦ (heq2 x (Set.Ioo_subset_Icc_self hx)).symm ▸ hF2 x hx)
    hc ((heq1 c hc_mem).trans hFc') hl₂ hl₃ hη hsub
    (fun x hx ↦ (heq2 x (hsub hx)).symm ▸ hF2_ge x hx)
    (fun x hx ↦ (heq3 x hx).symm ▸ hF3_le x hx)

/-! ### First-derivative Van der Corput estimates with bounded second derivative -/

/-- **First-derivative Van der Corput bound** with bounded second derivative (real frequency
$\xi > 0$): if $A < B$ and $f : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $[A, B]$ with
$|f'| \ge \delta$ ($\delta > 0$) and $|f''| \le C$ on $[A, B]$, then
$$
\left\|\int_A^B \exp(i \xi f(x)) \, dx\right\|
\le \frac{2}{\xi \delta} + \frac{C (B - A)}{\xi \delta^2}.
$$ -/
theorem norm_integral_exp_I_mul_le_of_abs_derivWithin_ge
    {A B ξ δ C : ℝ} {f : ℝ → ℝ} (hAB : A < B)
    (hf : ContDiffOn ℝ 2 f (Set.Icc A B))
    (hξ : 0 < ξ) (hδ : 0 < δ)
    (hf1 : ∀ x ∈ Set.Icc A B, δ ≤ |derivWithin f (Set.Icc A B) x|)
    (hf2 : ∀ x ∈ Set.Icc A B, |iteratedDerivWithin 2 f (Set.Icc A B) x| ≤ C) :
    ‖∫ x in A..B, Complex.exp (Complex.I * ((ξ * f x : ℝ) : ℂ))‖ ≤
      2 / (ξ * δ) + C * (B - A) / (ξ * δ ^ 2) := by
  obtain ⟨hd0, hd1, hc2⟩ := hasDerivWithinAt_of_contDiffOn_two hAB hf
  let f' : ℝ → ℝ := derivWithin f (Set.Icc A B)
  let f'' : ℝ → ℝ := iteratedDerivWithin 2 f (Set.Icc A B)
  have hC_nonneg : 0 ≤ C := (abs_nonneg _).trans (hf2 A ⟨le_rfl, hAB.le⟩)
  have hξf'_ne : ∀ x ∈ Set.Icc A B, ξ * f' x ≠ 0 := by
    intro x hx h0
    have habs : ξ * δ ≤ |ξ * f' x| := by
      rw [abs_mul, abs_of_pos hξ]; exact mul_le_mul_of_nonneg_left (hf1 x hx) hξ.le
    rw [h0, abs_zero] at habs; linarith [mul_pos hξ hδ]
  have hmaster : ‖∫ x in A..B, Complex.exp (Complex.I * ((ξ * f x : ℝ) : ℂ))‖ ≤
      1 / |ξ * f' B| + 1 / |ξ * f' A| + ∫ x in A..B, |ξ * f'' x| / (ξ * f' x) ^ 2 :=
    norm_integral_exp_I_phase_le_master hAB.le (fun x hx ↦ (hd0 x hx).const_mul ξ)
      (fun x hx ↦ (hd1 x hx).const_mul ξ) (continuousOn_const.mul hc2) hξf'_ne
  have hb_end : ∀ x ∈ Set.Icc A B, 1 / |ξ * f' x| ≤ 1 / (ξ * δ) := fun x hx ↦ by
    rw [abs_mul, abs_of_pos hξ]
    exact one_div_le_one_div_of_le (mul_pos hξ hδ) (mul_le_mul_of_nonneg_left (hf1 x hx) hξ.le)
  have hint_le : (∫ x in A..B, |ξ * f'' x| / (ξ * f' x) ^ 2) ≤
      C * (B - A) / (ξ * δ ^ 2) := by
    have hf'_cont : ContinuousOn f' (Set.Icc A B) := fun x hx ↦ (hd1 x hx).continuousWithinAt
    have hint_lhs : IntervalIntegrable (fun x ↦ |ξ * f'' x| / (ξ * f' x) ^ 2) volume A B :=
      ((continuousOn_const.mul hc2).abs.div
        ((continuousOn_const.mul hf'_cont).pow 2)
        fun x hx ↦ pow_ne_zero 2 (hξf'_ne x hx)).intervalIntegrable_of_Icc hAB.le
    have hpt : ∀ x ∈ Set.Icc A B, |ξ * f'' x| / (ξ * f' x) ^ 2 ≤ C / (ξ * δ ^ 2) := by
      intro x hx
      have hsq : δ ^ 2 ≤ (f' x) ^ 2 := by
        rw [← sq_abs (f' x)]; exact pow_le_pow_left₀ hδ.le (hf1 x hx) 2
      rw [show |ξ * f'' x| / (ξ * f' x) ^ 2 = |f'' x| / (ξ * (f' x) ^ 2) by
        rw [abs_mul, abs_of_pos hξ, mul_pow]; field_simp [hξ.ne']]
      exact (div_le_div_of_nonneg_right (hf2 x hx) (by positivity)).trans
        (div_le_div_of_nonneg_left hC_nonneg (mul_pos hξ (sq_pos_of_pos hδ))
          (mul_le_mul_of_nonneg_left hsq hξ.le))
    calc
      (∫ x in A..B, |ξ * f'' x| / (ξ * f' x) ^ 2)
          ≤ ∫ _ in A..B, C / (ξ * δ ^ 2) :=
        intervalIntegral.integral_mono_on hAB.le hint_lhs intervalIntegrable_const hpt
      _ = C * (B - A) / (ξ * δ ^ 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc
    ‖∫ x in A..B, Complex.exp (Complex.I * ((ξ * f x : ℝ) : ℂ))‖
        ≤ 1 / |ξ * f' B| + 1 / |ξ * f' A| + ∫ x in A..B, |ξ * f'' x| / (ξ * f' x) ^ 2 := hmaster
    _ ≤ 1 / (ξ * δ) + 1 / (ξ * δ) + C * (B - A) / (ξ * δ ^ 2) :=
      add_le_add (add_le_add (hb_end B ⟨hAB.le, le_rfl⟩) (hb_end A ⟨le_rfl, hAB.le⟩)) hint_le
    _ = 2 / (ξ * δ) + C * (B - A) / (ξ * δ ^ 2) := by ring

/-- **First-derivative Van der Corput bound** with bounded second derivative (integer frequency
$n \ge 1$): if $A < B$, $n \ge 1$, and $f : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $[A, B]$ with
$|f'| \ge \delta$ ($\delta > 0$) and $|f''| \le C$ on $[A, B]$, then
$$
\left\|\int_A^B \exp(i n f(x)) \, dx\right\|
\le \frac{2}{n \delta} + \frac{C (B - A)}{n \delta^2}.
$$ -/
theorem norm_integral_exp_I_natCast_mul_le_of_abs_derivWithin_ge
    {A B δ C : ℝ} {f : ℝ → ℝ} {n : ℕ} (hAB : A < B)
    (hf : ContDiffOn ℝ 2 f (Set.Icc A B))
    (hn : 1 ≤ n) (hδ : 0 < δ)
    (hf1 : ∀ x ∈ Set.Icc A B, δ ≤ |derivWithin f (Set.Icc A B) x|)
    (hf2 : ∀ x ∈ Set.Icc A B, |iteratedDerivWithin 2 f (Set.Icc A B) x| ≤ C) :
    ‖∫ x in A..B, Complex.exp (Complex.I * ((n : ℝ) * f x : ℂ))‖ ≤
      2 / ((n : ℝ) * δ) + C * (B - A) / ((n : ℝ) * δ ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mp hn |>.bot_lt)
  have hcongr : (∫ x in A..B, Complex.exp (Complex.I * ((n : ℝ) * f x : ℂ))) =
      ∫ x in A..B, Complex.exp (Complex.I * (((n : ℝ) * f x : ℝ) : ℂ)) := by
    congr 1 with x; push_cast; rfl
  rw [hcongr]
  exact norm_integral_exp_I_mul_le_of_abs_derivWithin_ge hAB hf hn_pos hδ hf1 hf2

/-- Global $C^2$ specialization of `norm_integral_exp_I_mul_le_of_abs_derivWithin_ge` for real
frequency $\xi > 0$. -/
theorem norm_integral_exp_I_mul_le_of_abs_deriv_ge
    {A B ξ δ C : ℝ} {f : ℝ → ℝ} (hAB : A < B)
    (hf : ContDiff ℝ 2 f)
    (hξ : 0 < ξ) (hδ : 0 < δ)
    (hf1 : ∀ x ∈ Set.Icc A B, δ ≤ |deriv f x|)
    (hf2 : ∀ x ∈ Set.Icc A B, |iteratedDeriv 2 f x| ≤ C) :
    ‖∫ x in A..B, Complex.exp (Complex.I * ((ξ * f x : ℝ) : ℂ))‖ ≤
      2 / (ξ * δ) + C * (B - A) / (ξ * δ ^ 2) := by
  obtain ⟨heq1, heq2⟩ := derivWithin_eq_of_contDiff_two hAB hf
  exact norm_integral_exp_I_mul_le_of_abs_derivWithin_ge hAB hf.contDiffOn hξ hδ
    (fun x hx ↦ (heq1 x hx).symm ▸ hf1 x hx) (fun x hx ↦ (heq2 x hx).symm ▸ hf2 x hx)

/-- Global $C^2$ specialization of `norm_integral_exp_I_natCast_mul_le_of_abs_derivWithin_ge` for
integer frequency $n \ge 1$. -/
theorem norm_integral_exp_I_natCast_mul_le_of_abs_deriv_ge
    {A B δ C : ℝ} {f : ℝ → ℝ} {n : ℕ} (hAB : A < B)
    (hf : ContDiff ℝ 2 f)
    (hn : 1 ≤ n) (hδ : 0 < δ)
    (hf1 : ∀ x ∈ Set.Icc A B, δ ≤ |deriv f x|)
    (hf2 : ∀ x ∈ Set.Icc A B, |iteratedDeriv 2 f x| ≤ C) :
    ‖∫ x in A..B, Complex.exp (Complex.I * ((n : ℝ) * f x : ℂ))‖ ≤
      2 / ((n : ℝ) * δ) + C * (B - A) / ((n : ℝ) * δ ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mp hn |>.bot_lt)
  have hcongr : (∫ x in A..B, Complex.exp (Complex.I * ((n : ℝ) * f x : ℂ))) =
      ∫ x in A..B, Complex.exp (Complex.I * (((n : ℝ) * f x : ℝ) : ℂ)) := by
    congr 1 with x; push_cast; rfl
  rw [hcongr]
  exact norm_integral_exp_I_mul_le_of_abs_deriv_ge hAB hf hn_pos hδ hf1 hf2

/-! ### Non-vacuity witnesses on `[0, 1]` and `[-1, 1]` -/

private lemma deriv_quad_linear (a b : ℝ) :
    (∀ x : ℝ, deriv (fun t : ℝ ↦ a * t ^ 2 + b * t) x = 2 * a * x + b) ∧
      (∀ x : ℝ, iteratedDeriv 2 (fun t : ℝ ↦ a * t ^ 2 + b * t) x = 2 * a) := by
  have hd1 : ∀ x : ℝ, deriv (fun t : ℝ ↦ a * t ^ 2 + b * t) x = 2 * a * x + b := fun x ↦ by
    have h : HasDerivAt (fun t : ℝ ↦ a * t ^ 2 + b * t) (a * (2 * x ^ (2 - 1)) + b * 1) x :=
      ((hasDerivAt_pow 2 x).const_mul a).add ((hasDerivAt_id x).const_mul b)
    rw [h.deriv]; ring
  refine ⟨hd1, fun x ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
  have h : HasDerivAt (fun t : ℝ ↦ 2 * a * t + b) (2 * a * 1) x :=
    ((hasDerivAt_id x).const_mul (2 * a)).add_const b
  simpa only [mul_one] using h.deriv

/-- Positive-slope convex-phase witness on $[0, 1]$: for $F(x) = x^2 + x$,
$F'(x) = 2x + 1 > 0$ and $F''(x) = 2 > 0$, yielding
$\left\|\int_0^1 \exp(i (x^2 + x)) \, dx\right\| \le 2$. -/
theorem norm_integral_exp_I_sq_add_id_zero_one_le :
    ‖∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((x ^ 2 + x : ℝ) : ℂ))‖ ≤ 2 := by
  obtain ⟨hd1, hd2⟩ := deriv_quad_linear 1 1
  have hb := norm_integral_exp_I_le_two_div_deriv_of_pos (F := fun t : ℝ ↦ 1 * t ^ 2 + 1 * t)
    zero_lt_one (by fun_prop) (fun x _ ↦ by rw [hd2]; norm_num)
    (fun x hx ↦ by rw [hd1]; linarith [hx.1])
  have hcongr : (∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((x ^ 2 + x : ℝ) : ℂ))) =
      ∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((1 * x ^ 2 + 1 * x : ℝ) : ℂ)) := by
    congr 1 with x; ring_nf
  rw [hcongr]
  exact hb.trans_eq (by rw [hd1]; norm_num)

/-- Negative-slope convex-phase witness on $[0, 1]$: for $F(x) = x^2 - 3x$,
$F'(x) = 2x - 3 < 0$ and $F''(x) = 2 > 0$, yielding
$\left\|\int_0^1 \exp(i (x^2 - 3x)) \, dx\right\| \le 2$. -/
theorem norm_integral_exp_I_sq_sub_three_mul_zero_one_le :
    ‖∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((x ^ 2 - 3 * x : ℝ) : ℂ))‖ ≤ 2 := by
  obtain ⟨hd1, hd2⟩ := deriv_quad_linear 1 (-3)
  have hb := norm_integral_exp_I_le_two_div_abs_deriv_of_neg
    (F := fun t : ℝ ↦ 1 * t ^ 2 + (-3) * t) zero_lt_one (by fun_prop)
    (fun x _ ↦ by rw [hd2]; norm_num) (fun x hx ↦ by rw [hd1]; linarith [hx.2])
  have hcongr : (∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((x ^ 2 - 3 * x : ℝ) : ℂ))) =
      ∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((1 * x ^ 2 + (-3) * x : ℝ) : ℂ)) := by
    congr 1 with x; ring_nf
  rw [hcongr]
  exact hb.trans_eq (by rw [hd1]; norm_num)

/-- Stationary phase witness on $[-1, 1]$: for every frequency $\omega > 0$, the quadratic phase
$F(x) = \omega x^2$ has critical point $c = 0 \in (-1, 1)$ with $F''(x) = 2\omega$ and
$F'''(x) = 0$, and satisfies
$$
\left\|\int_{-1}^1 e^{i \omega x^2} \, dx -
  \sqrt{2\pi} \frac{e^{i \pi / 4}}{(2\omega)^{1/2}}\right\| \le \frac{4}{\omega}.
$$ -/
theorem exists_stationaryPhase_quadratic_witness {ω : ℝ} (hω : 0 < ω) :
    ‖(∫ x in (-1 : ℝ)..1, Complex.exp (Complex.I * ((ω * x ^ 2 : ℝ) : ℂ))) -
        (Real.sqrt (2 * Real.pi) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
          ((((2 * ω) ^ (1 / 2 : ℝ) : ℝ)) : ℂ)‖ ≤
      4 / ω := by
  obtain ⟨hd1, hd2⟩ := deriv_quad_linear ω 0
  have hd3 : ∀ x : ℝ, iteratedDeriv 3 (fun t : ℝ ↦ ω * t ^ 2 + 0 * t) x = 0 := fun x ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, funext hd2, deriv_const]
  have hb := norm_integral_exp_I_sub_stationaryPhase_le (A := -1) (B := 1)
    (F := fun t : ℝ ↦ ω * t ^ 2 + 0 * t) (c := 0) (l₂ := 2 * ω) (l₃ := 0) (η := 1)
    (by fun_prop) (fun x _ ↦ by rw [hd2]; positivity) ⟨by norm_num, by norm_num⟩
    (by rw [hd1]; ring) (by positivity) one_pos (by simp)
    (fun x _ ↦ by rw [hd2]) (fun x _ ↦ by rw [hd3, abs_zero])
  rw [hd2] at hb
  have hb' : ‖(∫ x in (-1 : ℝ)..1, Complex.exp (Complex.I * ((ω * x ^ 2 + 0 * x : ℝ) : ℂ))) -
      (Real.sqrt (2 * Real.pi) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
        ((((2 * ω) ^ (1 / 2 : ℝ) : ℝ)) : ℂ)‖ ≤ 4 / ω := by
    rw [show ω * 0 ^ 2 + 0 * 0 + Real.pi / 4 = Real.pi / 4 by ring] at hb
    exact hb.trans_eq (by field_simp [hω.ne']; ring)
  simpa only [zero_mul, add_zero] using hb'

/-- Cubic stationary phase witness on $[-1, 1]$ instantiating `exists_stationaryPhase_bound`
with genuinely nonzero third derivative ($F''' \equiv 1$): there exists an absolute constant
$C > 0$ such that for all $\omega \ge 2$ and $F(x) = \omega x^2 + x^3 / 6$ (with $\eta = 1 / 2$,
$l_2 = \omega$, $l_3 = 1$),
$$
\left\|\int_{-1}^1 e^{i (\omega x^2 + x^3 / 6)} \, dx -
  \sqrt{2\pi} \frac{e^{i \pi / 4}}{(2\omega)^{1/2}}\right\|
\le C \left(\frac{1}{\frac{1}{2} \omega} + \left(\frac{1}{2}\right)^4\right).
$$ -/
theorem exists_stationaryPhase_cubic_witness :
    ∃ C > 0, ∀ {ω : ℝ}, 2 ≤ ω →
      ‖(∫ x in (-1 : ℝ)..1, Complex.exp (Complex.I * ((ω * x ^ 2 + x ^ 3 / 6 : ℝ) : ℂ))) -
          (Real.sqrt (2 * Real.pi) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) /
            ((((2 * ω) ^ (1 / 2 : ℝ) : ℝ)) : ℂ)‖ ≤
        C * (1 / ((1 / 2 : ℝ) * ω) + (1 / 2 : ℝ) ^ 4 * 1) := by
  obtain ⟨C, hC, hbound⟩ := exists_stationaryPhase_bound
  refine ⟨C, hC, ?_⟩
  intro ω hω
  let fn : ℝ → ℝ := fun t ↦ ω * t ^ 2 + t ^ 3 / 6
  have hd1 : ∀ x : ℝ, deriv fn x = 2 * ω * x + x ^ 2 / 2 := fun x ↦ by
    have h : HasDerivAt fn (ω * (2 * x ^ (2 - 1)) + 3 * x ^ (3 - 1) / 6) x :=
      ((hasDerivAt_pow 2 x).const_mul ω).add ((hasDerivAt_pow 3 x).div_const 6)
    rw [h.deriv]; ring
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 fn x = 2 * ω + x := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
    have h : HasDerivAt (fun t : ℝ ↦ 2 * ω * t + t ^ 2 / 2)
        (2 * ω * 1 + 2 * x ^ (2 - 1) / 2) x :=
      ((hasDerivAt_id x).const_mul (2 * ω)).add ((hasDerivAt_pow 2 x).div_const 2)
    rw [h.deriv]; ring
  have hd3 : ∀ x : ℝ, iteratedDeriv 3 fn x = 1 := fun x ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, funext hd2]
    have h : HasDerivAt (fun t : ℝ ↦ 2 * ω + t) 1 x := (hasDerivAt_id x).const_add (2 * ω)
    exact h.deriv
  have hb := hbound (A := -1) (B := 1) (F := fn) (c := 0) (l₂ := ω) (l₃ := 1) (η := 1 / 2)
    (by fun_prop) (fun x hx ↦ by rw [hd2]; linarith [hx.1]) ⟨by norm_num, by norm_num⟩
    (by rw [hd1]; ring) (by linarith) one_pos (by norm_num)
    (fun _ ⟨hx1, hx2⟩ ↦ ⟨by linarith, by linarith⟩)
    (fun x hx ↦ by rw [hd2]; linarith [hx.1])
    (fun x _ ↦ by rw [hd3]; norm_num)
  have hfn0 : fn 0 = 0 := by simp [fn]
  have hd2_0 : iteratedDeriv 2 fn 0 = 2 * ω := by rw [hd2]; ring
  rwa [hfn0, zero_add, hd2_0] at hb

/-- Linear-phase Van der Corput witness on $[0, 1]$: for $f(x) = x$ and every integer $n \ge 1$,
$\left\|\int_0^1 \exp(i n x) \, dx\right\| \le \frac{2}{n}$. -/
theorem norm_integral_exp_I_natCast_mul_id_zero_one_le {n : ℕ} (hn : 1 ≤ n) :
    ‖∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((n : ℝ) * x : ℂ))‖ ≤ 2 / (n : ℝ) := by
  have hd2 : ∀ x : ℝ, iteratedDeriv 2 (fun t : ℝ ↦ t) x = 0 := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const]
  have hb := norm_integral_exp_I_natCast_mul_le_of_abs_deriv_ge (A := 0) (B := 1)
    (δ := 1) (C := 0) (f := fun t : ℝ ↦ t) (n := n)
    zero_lt_one contDiff_id hn one_pos (fun _ _ ↦ by simp) (fun x _ ↦ by rw [hd2, abs_zero])
  simpa using hb

/-- Quadratic-phase Van der Corput witness on $[0, 1]$: for $f(x) = x^2 + x$ ($|f'| \ge 1$,
$|f''| = 2$) and every integer $n \ge 1$,
$\left\|\int_0^1 \exp(i n (x^2 + x)) \, dx\right\| \le \frac{4}{n}$. -/
theorem norm_integral_exp_I_natCast_mul_sq_add_id_zero_one_le {n : ℕ} (hn : 1 ≤ n) :
    ‖∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((n : ℝ) * (x ^ 2 + x) : ℂ))‖ ≤
      4 / (n : ℝ) := by
  let fn : ℝ → ℝ := fun t ↦ 1 * t ^ 2 + 1 * t
  obtain ⟨hd1, hd2⟩ := deriv_quad_linear 1 1
  have hb := norm_integral_exp_I_natCast_mul_le_of_abs_deriv_ge (A := 0) (B := 1)
    (δ := 1) (C := 2) (f := fn) (n := n)
    zero_lt_one (by fun_prop) hn one_pos
    (fun x hx ↦ by rw [hd1, abs_of_pos (by linarith [hx.1])]; linarith [hx.1])
    (fun x _ ↦ by rw [hd2]; norm_num)
  have hcongr : (∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((n : ℝ) * (x ^ 2 + x) : ℂ))) =
      ∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * ((n : ℝ) * fn x : ℂ)) := by
    congr 1 with x; dsimp only [fn]; push_cast; ring_nf
  rw [hcongr]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  exact hb.trans_eq (by field_simp [hn_ne]; ring)

end Papers.arxiv_2312_03482
