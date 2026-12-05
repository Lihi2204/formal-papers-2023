module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "Generalized Bohr
   inequalities for certain classes of functions and their applications", arXiv:2308.13188 (v1),
   https://arxiv.org/abs/2308.13188. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13188.Defs

import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Topology.Connected.Clopen
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Homotopy

/-!
# Coefficient, Growth, and Koebe Coverage Bounds for $\tilde{G}^0_{\mathcal{H}}(\beta)$

Proves the harmonic mapping estimates for
$f = h + \overline{g} \in \tilde{G}^0_{\mathcal{H}}(\beta)$:
- `harmonic_coeff_sum_le`: $|a_n| + |b_n| \le 2(1 - \beta)$ for $n \ge 2$.
- `harmonic_growth_bounds`: lower and upper growth estimates \eqref{Eq-3.8}.
- `harmonic_ball_subset_image`, `beta_le_boundaryDist`: Koebe disc containment
  `Metric.ball 0 beta ⊆ f '' Metric.ball 0 1` and
  $d(f(0), \partial f(\mathbb{D})) \ge \beta$ when `(f '' Metric.ball 0 1)ᶜ.Nonempty`.

## Main declarations

- `harmonic_coeff_sum_le`: coefficient bound
  `‖Complex.taylorCoeffAtZero h n‖ + ‖Complex.taylorCoeffAtZero g n‖ ≤ 2 * (1 - β)` for `n ≥ 2`.
- `harmonic_growth_bounds`: two-sided distortion/growth inequality on `ball (0 : ℂ) 1`.
- `harmonic_ball_subset_image`: Koebe covering `ball (0 : ℂ) β ⊆ harmEval h g '' ball (0 : ℂ) 1`
  for `0 ≤ β`.
- `beta_le_boundaryDist`: boundary distance lower bound `β ≤ boundaryDist ...` for `0 ≤ β`.

## Source correspondence

- `main.tex` (Section 3, `\eqref{B-eq-3.1}`, `\eqref{Eq-3.8}`,
  `\eqref{Eq-3.9}`).

## Formalization notes

None in these foundational harmonic estimates (the surjectivity boundary edge case is handled via
the `(harmEval h g '' ball 0 1)ᶜ.Nonempty` hypothesis).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real ENNReal NNReal

namespace Papers.arxiv_2308_13188

/-! ### Removable-singularity `dslope` and Carathéodory reductions -/

private lemma inClassGtilde0_specs {β : ℝ} {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g) :
    DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧ DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      g 0 = 0 ∧ h 0 = 0 ∧ deriv h 0 = 1 ∧ deriv g 0 = 0 ∧ β < 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ‖g z / z‖ < (h z / z).re - β := by
  simp only [inClassGtilde0_iff, inClassH0_iff, inClassH_iff, isHarmonicOnDisc_iff] at hf
  exact ⟨hf.1.1.1.1, hf.1.1.1.2.1, hf.1.1.1.2.2, hf.1.1.2.1, hf.1.1.2.2, hf.1.2,
    hf.2.1, hf.2.2⟩

private lemma dslope_zero_differentiableOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (dslope f 0) (ball (0 : ℂ) 1) :=
  (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).mpr hf

private lemma dslope_zero_apply_ne {f : ℂ → ℂ} (hf0 : f 0 = 0) {z : ℂ} (hz : z ≠ 0) :
    dslope f 0 z = f z / z := by
  rw [dslope_of_ne _ hz, slope_def_module, sub_zero, hf0, sub_zero, smul_eq_mul,
    div_eq_inv_mul]

private lemma dslope_zero_hasSum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ Complex.taylorCoeffAtZero f (k + 1) * z ^ k) (dslope f 0 z) := by
  have hsum : HasSum (fun n : ℕ ↦ Complex.taylorCoeffAtZero f n * z ^ n) (f z) := by
    refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n ↦ ?_
    rw [Complex.taylorCoeffAtZero_def, sub_zero, smul_eq_mul, smul_eq_mul]; ring
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, ← Complex.taylorCoeffAtZero_one f]
    have hite : (fun k : ℕ ↦ Complex.taylorCoeffAtZero f (k + 1) * (0 : ℂ) ^ k) =
        fun k ↦ if k = 0 then Complex.taylorCoeffAtZero f 1 else 0 := by
      ext k; cases k <;> simp
    rw [hite]
    exact hasSum_ite_eq 0 (Complex.taylorCoeffAtZero f 1)
  · rw [dslope_zero_apply_ne hf0 hz0]
    have h1 :
        HasSum (fun k : ℕ ↦ Complex.taylorCoeffAtZero f (k + 1) * z ^ (k + 1)) (f z) := by
      have h := (hasSum_nat_add_iff' 1).mpr hsum
      simpa [Finset.sum_range_one, Complex.taylorCoeffAtZero_zero, hf0] using h
    have h2 := h1.mul_left z⁻¹
    rw [← div_eq_inv_mul] at h2
    refine h2.congr_fun fun k ↦ ?_
    rw [pow_succ']
    field_simp [hz0]

private lemma taylorCoeffAtZero_eq_of_hasSum_on_ball {F : ℂ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * z ^ k) (F z)) (k : ℕ) :
    Complex.taylorCoeffAtZero F k = c k := by
  have hrad : 0 < (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num) ?_
    refine (FormalMultilinearSeries.ofScalars ℂ c).le_radius_of_summable_norm ?_
    have hw : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    convert (hsum _ hw).summable.norm using 1
    ext n; simp
  have hev : F =ᶠ[𝓝 (0 : ℂ)] FormalMultilinearSeries.ofScalarsSum (E := ℂ) c :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun w hw ↦ by
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      exact (hsum w hw).tsum_eq.symm
  rw [Complex.taylorCoeffAtZero_def, hev.iteratedDeriv_eq,
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c hrad k, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

private lemma caratheodory_aux {β : ℝ} {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    {ε : ℂ} (hε : ‖ε‖ = 1) :
    let P : ℂ → ℂ := fun z ↦
      (dslope h 0 z - (β : ℂ) - ε * dslope g 0 z) / ((1 - β : ℝ) : ℂ)
    Complex.IsNormalizedCaratheodory P ∧
      ∀ k : ℕ, 1 ≤ k → Complex.taylorCoeffAtZero P k =
        (Complex.taylorCoeffAtZero h (k + 1) - ε * Complex.taylorCoeffAtZero g (k + 1)) /
          ((1 - β : ℝ) : ℂ) := by
  intro P
  obtain ⟨hh_diff, hg_diff, hg0, hh0, hh1, hg1, hβ_lt, hineq⟩ := inClassGtilde0_specs hf
  have hβ1 : 0 < 1 - β := sub_pos.mpr hβ_lt
  have hden : ((1 - β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ1.ne'
  have hdh : DifferentiableOn ℂ (dslope h 0) (ball (0 : ℂ) 1) :=
    dslope_zero_differentiableOn hh_diff
  have hdg : DifferentiableOn ℂ (dslope g 0) (ball (0 : ℂ) 1) :=
    dslope_zero_differentiableOn hg_diff
  have hP_diff : DifferentiableOn ℂ P (ball (0 : ℂ) 1) :=
    ((hdh.sub (differentiableOn_const _)).sub (hdg.const_mul ε)).div_const _
  have hP0 : P 0 = 1 := by
    dsimp [P]
    rw [dslope_same, dslope_same, hh1, hg1, mul_zero, sub_zero,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, div_self hden]
    simp
  have hP_re : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (P z).re := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, hP0]; simp
    · dsimp [P]
      rw [dslope_zero_apply_ne hh0 hz0, dslope_zero_apply_ne hg0 hz0, Complex.div_ofReal_re]
      refine div_nonneg ?_ hβ1.le
      simp only [Complex.sub_re, Complex.ofReal_re]
      have hle : (ε * (g z / z)).re ≤ ‖g z / z‖ := by
        calc (ε * (g z / z)).re ≤ ‖ε * (g z / z)‖ := Complex.re_le_norm _
          _ = ‖g z / z‖ := by rw [norm_mul, hε, one_mul]
      linarith [hineq z ⟨hz, hz0⟩]
  refine ⟨Complex.isNormalizedCaratheodory_iff.mpr
    ⟨Complex.isCaratheodoryOnDisc_iff.mpr ⟨hP_diff, hP_re⟩, hP0⟩, fun k hk ↦ ?_⟩
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 1
    else (Complex.taylorCoeffAtZero h (n + 1) - ε * Complex.taylorCoeffAtZero g (n + 1)) /
      ((1 - β : ℝ) : ℂ)
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (P z) := by
    intro z hz
    have sh := dslope_zero_hasSum hh_diff hh0 hz
    have sg := dslope_zero_hasSum hg_diff hg0 hz
    have sβ : HasSum (fun n : ℕ ↦ (if n = 0 then (β : ℂ) else 0) * z ^ n) (β : ℂ) := by
      refine (hasSum_ite_eq (0 : ℕ) (β : ℂ)).congr_fun fun n ↦ ?_
      cases n <;> simp
    have hcomb := (((sh.sub sβ).sub (sg.mul_left ε)).mul_left ((1 - β : ℝ) : ℂ)⁻¹)
    refine hcomb.congr_fun (fun n ↦ ?_) |>.trans_eq ?_
    · cases n with
      | zero =>
        simp only [c, ↓reduceIte, pow_zero, mul_one, zero_add, Complex.taylorCoeffAtZero_one,
          hh1, hg1, mul_zero, sub_zero]
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, inv_mul_cancel₀ hden]
        simp
      | succ m =>
        simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_mul,
          sub_zero, div_eq_inv_mul]
        ring
    · dsimp [P]
      rw [div_eq_inv_mul]
  rw [taylorCoeffAtZero_eq_of_hasSum_on_ball hsum k]
  simp [c, Nat.one_le_iff_ne_zero.mp hk]

/-! ### Harmonic coefficient, growth, and Koebe coverage estimates -/

/-- Coefficient estimate for $f = h + \overline{g} \in \tilde{G}^0_{\mathcal{H}}(\beta)$:
`‖Complex.taylorCoeffAtZero h n‖ + ‖Complex.taylorCoeffAtZero g n‖ ≤ 2 * (1 - β)` for every
`n ≥ 2`. -/
theorem harmonic_coeff_sum_le {β : ℝ} {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖Complex.taylorCoeffAtZero h n‖ + ‖Complex.taylorCoeffAtZero g n‖ ≤ 2 * (1 - β) := by
  obtain ⟨_, _, _, _, _, _, hβ_lt, _⟩ := inClassGtilde0_specs hf
  set a : ℂ := Complex.taylorCoeffAtZero h n
  set b : ℂ := Complex.taylorCoeffAtZero g n
  let ε : ℂ := if a = 0 ∨ b = 0 then 1 else -(a / (‖a‖ : ℂ)) * ((‖b‖ : ℂ) / b)
  have hε : ‖ε‖ = 1 := by
    dsimp [ε]
    split_ifs with h0
    · simp
    · push Not at h0
      rw [norm_mul, norm_neg, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg a), Real.norm_of_nonneg (norm_nonneg b),
        div_self (norm_ne_zero_iff.mpr h0.1), div_self (norm_ne_zero_iff.mpr h0.2), one_mul]
  have hnorm_eq : ‖a - ε * b‖ = ‖a‖ + ‖b‖ := by
    dsimp [ε]
    split_ifs with h0
    · rcases h0 with ha | hb
      · simp [ha]
      · simp [hb]
    · push Not at h0
      have ha_n : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0.1)
      have hb_n : b ≠ 0 := h0.2
      have heq : a - (-(a / (‖a‖ : ℂ)) * ((‖b‖ : ℂ) / b)) * b =
          (((‖a‖ + ‖b‖) / ‖a‖ : ℝ) : ℂ) * a := by
        push_cast
        field_simp [ha_n, hb_n]
        ring
      have hpos : 0 ≤ (‖a‖ + ‖b‖) / ‖a‖ := by positivity
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0.1)]
  obtain ⟨hP, hP_coeff⟩ := caratheodory_aux hf hε
  have hk : 1 ≤ n - 1 := by omega
  have hbound := hP.norm_iteratedDeriv_zero_div_factorial_le hk
  rw [div_eq_inv_mul, ← Complex.taylorCoeffAtZero_def, hP_coeff (n - 1) hk,
    Nat.sub_add_cancel (by omega : 1 ≤ n)] at hbound
  have hβ1 : 0 < 1 - β := sub_pos.mpr hβ_lt
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hβ1.le, div_le_iff₀ hβ1] at hbound
  simpa [a, b, hnorm_eq] using hbound

private lemma re_harmEval_div_ge {β : ℝ} {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    β + (1 - β) * ((1 - ‖z‖) / (1 + ‖z‖)) ≤ (harmEval h g z / z).re := by
  obtain ⟨_, _, hg0, hh0, _, _, hβ_lt, _⟩ := inClassGtilde0_specs hf
  let w : ℂ := g z / z
  let ε : ℂ := if w = 0 then 1 else (‖w‖ : ℂ) / w
  have hε : ‖ε‖ = 1 := by
    dsimp [ε]
    split_ifs with hw
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        div_self (norm_ne_zero_iff.mpr hw)]
  have hε_re : (ε * w).re = ‖w‖ := by
    dsimp [ε]
    split_ifs with hw
    · simp [hw]
    · rw [div_mul_cancel₀ _ hw, Complex.ofReal_re]
  obtain ⟨hP, _⟩ := caratheodory_aux hf hε
  have hP_disc := (Complex.isNormalizedCaratheodory_iff.mp hP).1
  have hP0 := (Complex.isNormalizedCaratheodory_iff.mp hP).2
  have hlow := hP_disc.re_zero_mul_one_sub_div_one_add_le_re hz
  have hP0_re : (((dslope h 0 0 - (β : ℂ) - ε * dslope g 0 0) / ((1 - β : ℝ) : ℂ))).re = 1 := by
    rw [hP0, Complex.one_re]
  rw [hP0_re, one_mul] at hlow
  have hβ1 : 0 < 1 - β := sub_pos.mpr hβ_lt
  have hPz_re : (((dslope h 0 z - (β : ℂ) - ε * dslope g 0 z) / ((1 - β : ℝ) : ℂ))).re =
      ((h z / z).re - β - ‖w‖) / (1 - β) := by
    rw [dslope_zero_apply_ne hh0 hz0, dslope_zero_apply_ne hg0 hz0, Complex.div_ofReal_re]
    simp only [Complex.sub_re, Complex.ofReal_re]
    change ((h z / z).re - β - (ε * w).re) / (1 - β) = _
    rw [hε_re]
  rw [hPz_re, le_div_iff₀ hβ1] at hlow
  have hconj_ge : -‖w‖ ≤ (star (g z) / z).re := by
    have h1 : (-(star (g z) / z)).re ≤ ‖-(star (g z) / z)‖ := Complex.re_le_norm _
    have h2 : ‖-(star (g z) / z)‖ = ‖w‖ := by
      rw [norm_neg, norm_div, norm_star, ← norm_div]
    rw [Complex.neg_re, h2] at h1
    linarith
  have hharm_re : (harmEval h g z / z).re = (h z / z).re + (star (g z) / z).re := by
    rw [harmEval_apply, add_div, Complex.add_re]
  linarith

/-- Sharp two-sided growth estimates for $f = h + \overline{g} \in \tilde{G}^0_{\mathcal{H}}(\beta)$
on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonic_growth_bounds {β : ℝ} {h g : ℂ → ℂ} (hf : InClassGtilde0 β h g)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ * (β + (1 - β) * ((1 - ‖z‖) / (1 + ‖z‖))) ≤ ‖harmEval h g z‖ ∧
    ‖harmEval h g z‖ ≤ ‖z‖ * (β + (1 - β) * ((1 + ‖z‖) / (1 - ‖z‖))) := by
  obtain ⟨_, _, hg0, hh0, _, _, hβ_lt, _⟩ := inClassGtilde0_specs hf
  by_cases hz0 : z = 0
  · subst hz0
    simp [harmEval_apply, hh0, hg0]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hlow_div : β + (1 - β) * ((1 - ‖z‖) / (1 + ‖z‖)) ≤ ‖harmEval h g z‖ / ‖z‖ := by
    rw [← norm_div]
    exact (re_harmEval_div_ge hf hz hz0).trans (Complex.re_le_norm _)
  have hlow : ‖z‖ * (β + (1 - β) * ((1 - ‖z‖) / (1 + ‖z‖))) ≤ ‖harmEval h g z‖ := by
    rw [le_div_iff₀ hz_pos] at hlow_div
    linarith
  let ε : ℂ := if g z = 0 then 1 else -(star (g z) / g z)
  have hε : ‖ε‖ = 1 := by
    dsimp [ε]
    split_ifs with hgz
    · simp
    · rw [norm_neg, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hgz)]
  let P : ℂ → ℂ := fun w ↦ (dslope h 0 w - (β : ℂ) - ε * dslope g 0 w) / ((1 - β : ℝ) : ℂ)
  obtain ⟨hP, _⟩ := caratheodory_aux hf hε
  change Complex.IsNormalizedCaratheodory P at hP
  have hharm_eq : harmEval h g z / z = (β : ℂ) + ((1 - β : ℝ) : ℂ) * P z := by
    have hβ1 : ((1 - β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hβ_lt).ne'
    have hneg_eps : -(ε * dslope g 0 z) = star (g z) / z := by
      rw [dslope_zero_apply_ne hg0 hz0]
      dsimp [ε]
      split_ifs with hgz
      · simp [hgz]
      · field_simp [hgz, hz0]
    dsimp [P]
    rw [mul_div_cancel₀ _ hβ1, harmEval_apply, add_div, dslope_zero_apply_ne hh0 hz0]
    linear_combination -hneg_eps
  have hup_div : ‖harmEval h g z‖ / ‖z‖ ≤ β + (1 - β) * ((1 + ‖z‖) / (1 - ‖z‖)) := by
    rw [← norm_div, hharm_eq]
    have hβ1 : 0 ≤ 1 - β := (sub_pos.mpr hβ_lt).le
    by_cases hβ0 : 0 ≤ β
    · calc ‖(β : ℂ) + ((1 - β : ℝ) : ℂ) * P z‖
          ≤ ‖(β : ℂ)‖ + ‖((1 - β : ℝ) : ℂ) * P z‖ := norm_add_le _ _
        _ = β + (1 - β) * ‖P z‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hβ0,
              Real.norm_of_nonneg hβ1]
        _ ≤ β + (1 - β) * ((1 + ‖z‖) / (1 - ‖z‖)) := by
            gcongr
            exact hP.norm_le_one_add_div_one_sub hz
    · push Not at hβ0
      obtain ⟨_, _, hω_norm, hP_eq⟩ := hP.cayleySchwarzMap_spec
      set u : ℂ := Complex.cayleySchwarzMap P z
      have hu_norm : ‖u‖ ≤ ‖z‖ := hω_norm z hz
      have hu_lt : ‖u‖ < 1 := hu_norm.trans_lt hz_lt
      have h1u_ne : 1 - u ≠ 0 := (isUnit_one_sub_of_norm_lt_one hu_lt).ne_zero
      have hu_eq : P z = (1 + u) / (1 - u) := hP_eq z hz
      have hrew : (β : ℂ) + ((1 - β : ℝ) : ℂ) * P z =
          (1 + ((1 - 2 * β : ℝ) : ℂ) * u) / (1 - u) := by
        rw [hu_eq]
        push_cast
        field_simp [h1u_ne]
        ring
      have h12β : 0 ≤ 1 - 2 * β := by linarith
      have hnum : ‖1 + ((1 - 2 * β : ℝ) : ℂ) * u‖ ≤ 1 + (1 - 2 * β) * ‖z‖ := by
        calc ‖1 + ((1 - 2 * β : ℝ) : ℂ) * u‖
            ≤ ‖(1 : ℂ)‖ + ‖((1 - 2 * β : ℝ) : ℂ) * u‖ := norm_add_le _ _
          _ = 1 + (1 - 2 * β) * ‖u‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h12β]
          _ ≤ 1 + (1 - 2 * β) * ‖z‖ := by gcongr
      have hden : 1 - ‖z‖ ≤ ‖1 - u‖ := by
        have h1 : 1 - ‖u‖ ≤ ‖1 - u‖ := by simpa using norm_sub_norm_le (1 : ℂ) u
        linarith
      have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
      rw [hrew, norm_div]
      calc ‖1 + ((1 - 2 * β : ℝ) : ℂ) * u‖ / ‖1 - u‖
          ≤ (1 + (1 - 2 * β) * ‖z‖) / (1 - ‖z‖) :=
            div_le_div₀ (by positivity) hnum h1z_pos hden
        _ = β + (1 - β) * ((1 + ‖z‖) / (1 - ‖z‖)) := by
            field_simp [h1z_pos.ne']
            ring
  have hup : ‖harmEval h g z‖ ≤ ‖z‖ * (β + (1 - β) * ((1 + ‖z‖) / (1 - ‖z‖))) := by
    rw [div_le_iff₀ hz_pos] at hup_div
    linarith
  exact ⟨hlow, hup⟩

/-- Koebe disc containment for $f = h + \overline{g} \in \tilde{G}^0_{\mathcal{H}}(\beta)$
with $\beta \ge 0$: `Metric.ball 0 β ⊆ harmEval h g '' Metric.ball 0 1`. -/
theorem harmonic_ball_subset_image {β : ℝ} (hβ : 0 ≤ β) {h g : ℂ → ℂ}
    (hf : InClassGtilde0 β h g) :
    ball (0 : ℂ) β ⊆ harmEval h g '' ball (0 : ℂ) 1 := by
  obtain ⟨hh_diff, hg_diff, _, _, _, _, hβ_lt, _⟩ := inClassGtilde0_specs hf
  rcases hβ.eq_or_lt with rfl | _
  · simp [Metric.ball_zero]
  intro w hw
  rw [mem_ball_zero_iff] at hw
  by_contra hw_not
  let ψ : ℝ → ℝ := fun r ↦ r * (β + (1 - β) * ((1 - r) / (1 + r)))
  have hψ_cont : ContinuousAt ψ 1 := by
    dsimp [ψ]
    fun_prop (disch := norm_num)
  have hψ_one : ψ 1 = β := by simp [ψ]
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖w‖ < ψ r :=
    (hψ_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (hψ_one ▸ hw))
  obtain ⟨r, hr_lt, hr_mem⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hr0 : 0 < r := hr_mem.1
  have hr1 : r < 1 := hr_mem.2
  have hc1_ball : ContDiffOn ℝ 1 (harmEval h g) (ball (0 : ℂ) 1) := by
    have hh_c1 : ContDiffOn ℝ 1 h (ball (0 : ℂ) 1) :=
      ((hh_diff.contDiffOn isOpen_ball).restrict_scalars ℝ).of_le le_top
    have hg_c1 : ContDiffOn ℝ 1 g (ball (0 : ℂ) 1) :=
      ((hg_diff.contDiffOn isOpen_ball).restrict_scalars ℝ).of_le le_top
    have hconj_c1 : ContDiffOn ℝ 1 (fun z ↦ star (g z)) (ball (0 : ℂ) 1) := by
      have hfn : (fun z ↦ star (g z)) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g := by
        ext z; rfl
      rw [hfn]
      exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hg_c1
    have hfun : harmEval h g = fun z ↦ h z + star (g z) :=
      funext fun z ↦ harmEval_apply h g z
    rw [hfun]
    exact hh_c1.add hconj_c1
  have hc1_cb : ContDiffOn ℝ 1 (harmEval h g) (closedBall (0 : ℂ) r) :=
    hc1_ball.mono (closedBall_subset_ball hr1)
  have havoid_cb : ∀ z ∈ closedBall (0 : ℂ) r, harmEval h g z ≠ w := fun z hz hzw ↦
    hw_not ⟨z, closedBall_subset_ball hr1 hz, hzw⟩
  have hwind0 : TauCeti.Contour.windingNumber (harmEval h g ∘ circleMap 0 r) 0
      (2 * Real.pi) w = 0 := by
    simpa only [zero_add] using TauCeti.Contour.windingNumber_comp_circleMap_eq_zero hr0.le
      hc1_cb havoid_cb 0
  let H : ℝ → ℝ → ℂ := fun s θ ↦
    ((1 - s : ℝ) : ℂ) * harmEval h g (circleMap 0 r θ) + (s : ℂ) * circleMap 0 r θ
  have hmaps_cb : ∀ θ : ℝ, circleMap 0 r θ ∈ closedBall (0 : ℂ) r := fun θ ↦ by
    rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hr0]
  have hmaps_ball : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦
    closedBall_subset_ball hr1 (hmaps_cb θ)
  have hH_cont : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ uIcc 0 (2 * Real.pi)) := by
    have hcirc_cont : Continuous fun p : ℝ × ℝ ↦ circleMap 0 r p.2 :=
      (continuous_circleMap 0 r).comp continuous_snd
    have hharm_cont : ContinuousOn (fun p : ℝ × ℝ ↦ harmEval h g (circleMap 0 r p.2))
        (Icc (0 : ℝ) 1 ×ˢ uIcc 0 (2 * Real.pi)) :=
      hc1_cb.continuousOn.comp hcirc_cont.continuousOn fun p _ ↦ hmaps_cb p.2
    have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ ((1 - p.1 : ℝ) : ℂ))
        (Icc (0 : ℝ) 1 ×ˢ uIcc 0 (2 * Real.pi)) := by fun_prop
    have hc2 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * circleMap 0 r p.2)
        (Icc (0 : ℝ) 1 ×ˢ uIcc 0 (2 * Real.pi)) :=
      ((Complex.continuous_ofReal.comp continuous_fst).mul hcirc_cont).continuousOn
    exact (hc1.mul hharm_cont).add hc2
  have hH_pw : ∀ s ∈ Icc (0 : ℝ) 1, TauCeti.IsPiecewiseC1On (H s) 0 (2 * Real.pi) := by
    intro s _
    refine TauCeti.IsPiecewiseC1On.of_contDiffOn ?_
    have hc_harm : ContDiffOn ℝ 1 (fun θ ↦ harmEval h g (circleMap 0 r θ))
        (uIcc 0 (2 * Real.pi)) :=
      hc1_cb.comp (contDiff_circleMap 0 r).contDiffOn fun θ _ ↦ hmaps_cb θ
    have hc_circ : ContDiffOn ℝ 1 (circleMap 0 r) (uIcc 0 (2 * Real.pi)) :=
      (contDiff_circleMap 0 r).contDiffOn.of_le le_top
    exact (contDiffOn_const.mul hc_harm).add (contDiffOn_const.mul hc_circ)
  have hH_closed : ∀ s ∈ Icc (0 : ℝ) 1, H s 0 = H s (2 * Real.pi) := fun s _ ↦ by
    have hper : circleMap 0 r (2 * Real.pi) = circleMap 0 r 0 := by
      simpa using periodic_circleMap 0 r 0
    simp [H, hper]
  have hlow_lt_one : β + (1 - β) * ((1 - r) / (1 + r)) ≤ 1 := by
    have h1r : (1 - r) / (1 + r) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    nlinarith [sub_pos.mpr hβ_lt]
  have hH_avoid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ ∈ uIcc 0 (2 * Real.pi), H s θ ≠ w := by
    intro s hs θ _
    set z : ℂ := circleMap 0 r θ
    have hz_norm : ‖z‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr0]
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hre := re_harmEval_div_ge hf (hmaps_ball θ) hz0
    rw [hz_norm] at hre
    have hH_div : H s θ / z = ((1 - s : ℝ) : ℂ) * (harmEval h g z / z) + (s : ℂ) := by
      change (((1 - s : ℝ) : ℂ) * harmEval h g z + (s : ℂ) * z) / z =
        ((1 - s : ℝ) : ℂ) * (harmEval h g z / z) + (s : ℂ)
      rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hz0]
    have hH_re : β + (1 - β) * ((1 - r) / (1 + r)) ≤ (H s θ / z).re := by
      rw [hH_div, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      have hs0 : 0 ≤ s := hs.1
      have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      nlinarith
    have hnorm_H : ‖w‖ < ‖H s θ‖ := by
      have h1 : β + (1 - β) * ((1 - r) / (1 + r)) ≤ ‖H s θ‖ / r := by
        calc β + (1 - β) * ((1 - r) / (1 + r)) ≤ (H s θ / z).re := hH_re
          _ ≤ ‖H s θ / z‖ := Complex.re_le_norm _
          _ = ‖H s θ‖ / r := by rw [norm_div, hz_norm]
      rw [le_div_iff₀ hr0] at h1
      dsimp [ψ] at hr_lt
      linarith
    exact fun hEq ↦ hnorm_H.ne (by rw [hEq])
  have hwind_eq : TauCeti.Contour.windingNumber (harmEval h g ∘ circleMap 0 r) 0 (2 * Real.pi) w =
      TauCeti.Contour.windingNumber (circleMap 0 r) 0 (2 * Real.pi) w := by
    have heq := TauCeti.Contour.windingNumber_eq_of_continuousOn_uncurry isPreconnected_Icc
      hH_cont hH_pw hH_closed hH_avoid (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    simpa [H, Function.comp_def] using heq
  have hw_dist : dist w 0 < r := by
    rw [dist_zero_right]
    dsimp [ψ] at hr_lt
    nlinarith
  have hwind1 : TauCeti.Contour.windingNumber (circleMap 0 r) 0 (2 * Real.pi) w = 1 :=
    TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt hw_dist
  rw [hwind0, hwind1] at hwind_eq
  exact zero_ne_one hwind_eq

/-- Boundary distance lower bound $d(f(0), \partial f(\mathbb{D})) \ge \beta$ for
$f = h + \overline{g} \in \tilde{G}^0_{\mathcal{H}}(\beta)$ with $\beta \ge 0$, provided
$f(\mathbb{D}) \neq \mathbb{C}$. -/
theorem beta_le_boundaryDist {β : ℝ} (hβ : 0 ≤ β) {h g : ℂ → ℂ}
    (hf : InClassGtilde0 β h g) (hnc : (harmEval h g '' ball (0 : ℂ) 1)ᶜ.Nonempty) :
    β ≤ boundaryDist (harmEval h g '' ball (0 : ℂ) 1) (harmEval h g 0) := by
  obtain ⟨_, _, hg0, hh0, _, _, _, _⟩ := inClassGtilde0_specs hf
  have h0 : harmEval h g 0 = 0 := by simp [harmEval_apply, hh0, hg0]
  rw [h0, boundaryDist_def]
  rcases hβ.eq_or_lt with rfl | _
  · exact Metric.infDist_nonneg
  let U : Set ℂ := harmEval h g '' ball (0 : ℂ) 1
  have hU_ne : U.Nonempty := ⟨harmEval h g 0, 0, mem_ball_self one_pos, rfl⟩
  have hfront_ne : (frontier U).Nonempty := by
    rw [Set.nonempty_iff_ne_empty, ne_eq, frontier_eq_empty_iff]
    rintro (h_empty | h_univ)
    · exact hU_ne.ne_empty h_empty
    · exact hnc.ne_empty (by rw [← Set.compl_univ, ← h_univ])
  have hsub_int : ball (0 : ℂ) β ⊆ interior U :=
    interior_maximal (harmonic_ball_subset_image hβ hf) isOpen_ball
  refine (Metric.le_infDist hfront_ne).mpr fun y hy ↦ ?_
  have hy_not : y ∉ ball (0 : ℂ) β := fun hyb ↦ hy.2 (hsub_int hyb)
  simpa [Metric.mem_ball, dist_comm] using hy_not

end Papers.arxiv_2308_13188
