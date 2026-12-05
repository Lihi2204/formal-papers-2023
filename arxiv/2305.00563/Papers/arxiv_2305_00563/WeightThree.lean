module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Broadhurst, Stephan Ohlmeyer,
   "Dickman multiple polylogarithms and the Lindemann-Furry letters", arXiv:2305.00563,
   https://arxiv.org/abs/2305.00563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.PolylogIdentities
public import Papers.arxiv_2305_00563.FurryPolylog

import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2305_00563.DickmanAsymptotics

/-!
# Weight-3 Closed Form for $P_3(u)$ and Trilogarithm Constant Identities

This module formalizes the weight-$3$ reduction of the Dickman multiple polylogarithm $P_3(u)$ to
classical polylogarithms (Theorem 4), proved faithfully by Broadhurst--Ohlmeyer's descent in
weight, together with the resulting trilogarithm constant identities at $1/3$, $-1/3$, and $-3$
from David Broadhurst and Stephan Ohlmeyer,
*Dickman multiple polylogarithms and the Lindemann--Furry letters* (`arXiv:2305.00563`,
`whf19.tex`):

* the weight-$2$ partial-fraction auxiliary functions $A_2(u)$ and $B_2(u)$
  (Eqs.  and ), their vanishing derivatives on $(2, \infty)$, their
  vanishing limits as $u \to \infty$, and hence $A_2(u) = B_2(u) = 0$ for all $u > 2$;
* the weight-$3$ classical polylogarithm closed form `weightThreeClosedForm`, its continuity on
  $[3, \infty)$, its derivative relation
  $\frac{d}{du}\bigl(\mathrm{weightThreeClosedForm}(u + 1) - P_3(u + 1)\bigr) =
  \frac{A_2(u)}{u - 1} + \frac{B_2(u)}{u + 1} = 0$ for $u > 2$, its large-$u$ asymptotic agreement
  with $\frac{1}{3}\zeta_3 - \frac{1}{2}\zeta_2\log u + \frac{1}{6}(\log u)^3$, and **Theorem 4**
  (Eq. ) for all $u \ge 3$;
* the trilogarithm constant identity
  $2\,\mathrm{Li}_3(1/3) - \mathrm{Li}_3(-1/3) =
  (13\,\zeta_3 - \pi^2\log 3 + (\log 3)^3) / 6$ (Eq. ), obtained by evaluating
  Theorem 4 at $u = 3$, and its equivalence with the five-term Spence--Kummer--Lewin identity
  (Eq. ) involving $\mathrm{Li}_3^{\mathrm{BE}}(-3)$.

## Main declarations

- `Papers.arxiv_2305_00563.weightTwoA2`, `Papers.arxiv_2305_00563.weightTwoB2`,
  `Papers.arxiv_2305_00563.hasDerivAt_weightTwoA2`,
  `Papers.arxiv_2305_00563.hasDerivAt_weightTwoB2`,
  `Papers.arxiv_2305_00563.tendsto_weightTwoA2_atTop`,
  `Papers.arxiv_2305_00563.tendsto_weightTwoB2_atTop`,
  `Papers.arxiv_2305_00563.weightTwoA2_eq_zero`,
  `Papers.arxiv_2305_00563.weightTwoB2_eq_zero`: weight-$2$ auxiliary functions $A_2(u)$ and
  $B_2(u)$ and their vanishing on $(2, \infty)$ by descent in weight
- `Papers.arxiv_2305_00563.weightThreeClosedForm`,
  `Papers.arxiv_2305_00563.continuousOn_weightThreeClosedForm`,
  `Papers.arxiv_2305_00563.hasDerivAt_weightThreeClosedForm_sub_furryP`,
  `Papers.arxiv_2305_00563.hasDerivAt_weightThreeClosedForm_sub_furryP_zero`,
  `Papers.arxiv_2305_00563.tendsto_weightThreeClosedForm_sub_asymp`,
  `Papers.arxiv_2305_00563.theorem4_furryP_three`: weight-$3$ closed form and Theorem 4
- `Papers.arxiv_2305_00563.trilog_one_third_identity`,
  `Papers.arxiv_2305_00563.spence_kummer_lewin_identity`: trilogarithm constant identities
  Eq.  and Eq.

## Source correspondence

Corresponds to `whf19.tex` (`arXiv:2305.00563`):
- Eqs. -- (lines 414--422): `weightTwoA2`, `weightTwoB2`,
  `hasDerivAt_weightTwoA2`, `hasDerivAt_weightTwoB2`, `tendsto_weightTwoA2_atTop`,
  `tendsto_weightTwoB2_atTop`, `weightTwoA2_eq_zero`, `weightTwoB2_eq_zero`
- Theorem 4, Eq.  (lines 210--218, 410--422): `weightThreeClosedForm`,
  `continuousOn_weightThreeClosedForm`, `hasDerivAt_weightThreeClosedForm_sub_furryP`,
  `hasDerivAt_weightThreeClosedForm_sub_furryP_zero`,
  `tendsto_weightThreeClosedForm_sub_asymp`, `theorem4_furryP_three`
- Eq.  (lines 424--427): `trilog_one_third_identity`
- Eq.  (lines 431--442): `spence_kummer_lewin_identity`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00563

open Filter Set
open scoped Topology

/-! ### Common Calculus and Limit Helpers -/

section Helpers

private lemma eq_zero_of_hasDerivAt_zero_Ioi_of_tendsto {f : ℝ → ℝ} {a : ℝ}
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt f 0 x) (hlim : Tendsto f atTop (𝓝 0))
    {u : ℝ} (hu : a < u) : f u = 0 := by
  have hconst : ∀ x ∈ Ioi a, f x = f u := fun x hx ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hderiv t ht).deriv) hx hu
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop a] with x hx
      exact (hconst x hx).symm))
    hlim

private lemma tendsto_polylog_of_two_le_of_tendsto_zero {k : ℕ} (hk : 2 ≤ k) {f : ℝ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun u : ℝ ↦ MultipleZeta.polylog k (f u)) atTop (𝓝 0) := by
  have hcont : ContinuousAt (MultipleZeta.polylog k) 0 :=
    (MultipleZeta.continuousOn_polylog_of_two_le hk).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  rw [ContinuousAt, MultipleZeta.polylog_zero_right] at hcont
  exact hcont.comp hf

private lemma tendsto_polylog_one_of_tendsto_zero {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun u : ℝ ↦ MultipleZeta.polylog 1 (f u)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun u : ℝ ↦ -Real.log (1 - f u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ 1 - f u) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hf
    simpa [Real.log_one] using (h1.log one_ne_zero).neg
  refine hlog.congr' ?_
  filter_upwards [hf.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)] with u hu
  exact (MultipleZeta.polylog_one_eq_neg_log (abs_lt.mpr hu)).symm

private lemma tendsto_one_div_add_one : Tendsto (fun u : ℝ ↦ 1 / (u + 1)) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def, id_eq] using
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)

private lemma tendsto_one_div_sub_atTop (c : ℝ) :
    Tendsto (fun u : ℝ ↦ 1 / (c - u)) atTop (𝓝 0) := by
  have h : Tendsto (fun u : ℝ ↦ -(u + -c)⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero, Function.comp_def, id_eq] using
      (tendsto_inv_atTop_zero.comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -c)))).neg
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop c] with u hu
  have hne1 : u + -c ≠ 0 := by linarith
  have hne2 : c - u ≠ 0 := by linarith
  field_simp [hne1, hne2]
  ring

private lemma tendsto_one_div_one_sub_sq :
    Tendsto (fun u : ℝ ↦ 1 / (1 - u ^ 2)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun u : ℝ ↦ u ^ 2 - 1) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have h : Tendsto (fun u : ℝ ↦ -(u ^ 2 - 1)⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero, Function.comp_def] using (tendsto_inv_atTop_zero.comp hsq).neg
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
  have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hne' : u ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hne, hne']
  ring

private lemma polylog_one_two_div_add_one {u : ℝ} (hu : 2 < u) :
    MultipleZeta.polylog 1 (2 / (u + 1)) = Real.log (u + 1) - Real.log (u - 1) := by
  have hpos : 0 < u + 1 := by linarith
  have habs : |2 / (u + 1)| < 1 := by
    rw [abs_of_pos (div_pos two_pos hpos), div_lt_one hpos]; linarith
  rw [MultipleZeta.polylog_one_eq_neg_log habs,
    show 1 - 2 / (u + 1) = (u - 1) / (u + 1) by field_simp [hpos.ne']; ring,
    Real.log_div (by linarith) hpos.ne']
  ring

private lemma polylog_one_one_div {u : ℝ} (hu : 2 < u) :
    MultipleZeta.polylog 1 (1 / u) = Real.log u - Real.log (u - 1) := by
  have hpos : 0 < u := by linarith
  have habs : |1 / u| < 1 := by
    rw [abs_of_pos (one_div_pos.mpr hpos), div_lt_one hpos]; linarith
  rw [MultipleZeta.polylog_one_eq_neg_log habs,
    show 1 - 1 / u = (u - 1) / u by field_simp [hpos.ne'],
    Real.log_div (by linarith) hpos.ne']
  ring

private lemma hasDerivAt_one_div_add_one {u : ℝ} (hu : u + 1 ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 / (x + 1)) (-1 / (u + 1) ^ 2) u := by
  refine ((hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_id' u).add_const 1) hu).congr_deriv ?_
  ring

private lemma hasDerivAt_one_div_one_sub {u : ℝ} (hu : 1 - u ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 / (1 - x)) (1 / (1 - u) ^ 2) u := by
  refine ((hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_id' u).const_sub 1) hu).congr_deriv ?_
  ring

private lemma hasDerivAt_one_div_one_sub_sq {u : ℝ} (hu : 1 - u ^ 2 ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 / (1 - x ^ 2)) (2 * u / (1 - u ^ 2) ^ 2) u := by
  refine ((hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_pow 2 u).const_sub 1) hu).congr_deriv ?_
  ring

private lemma hasDerivAt_polylog_two_inv_add_one {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x : ℝ ↦ MultipleZeta.polylog 2 (1 / (x + 1)))
      ((Real.log u - Real.log (u + 1)) / (u + 1)) u := by
  have hu1 : 0 < u + 1 := by linarith
  have hx_ne : 1 / (u + 1) ≠ 0 := one_div_ne_zero hu1.ne'
  have hx_abs : |1 / (u + 1)| < 1 := by
    rw [abs_of_pos (one_div_pos.mpr hu1), div_lt_one hu1]; linarith
  refine (HasDerivAt.comp (h₂ := MultipleZeta.polylog 2) u
    (MultipleZeta.hasDerivAt_polylog_two hx_ne hx_abs)
    (hasDerivAt_one_div_add_one hu1.ne')).congr_deriv ?_
  rw [show 1 - 1 / (u + 1) = u / (u + 1) by field_simp [hu1.ne']; ring,
    Real.log_div (by linarith) hu1.ne']
  field_simp [hu1.ne']

private lemma hasDerivAt_polylog_two_inv_one_sub {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x : ℝ ↦ MultipleZeta.polylog 2 (1 / (1 - x)))
      ((Real.log u - Real.log (u - 1)) / (u - 1)) u := by
  have h1u : 1 - u < 0 := by linarith
  have hu1 : 0 < u - 1 := by linarith
  have hx_ne : 1 / (1 - u) ≠ 0 := one_div_ne_zero h1u.ne
  have hx_abs : |1 / (1 - u)| < 1 := by
    rw [abs_div, abs_one, abs_of_neg h1u, div_lt_one (by linarith)]; linarith
  refine (HasDerivAt.comp (h₂ := MultipleZeta.polylog 2) u
    (MultipleZeta.hasDerivAt_polylog_two hx_ne hx_abs)
    (hasDerivAt_one_div_one_sub h1u.ne)).congr_deriv ?_
  rw [show 1 - 1 / (1 - u) = u / (u - 1) by field_simp [h1u.ne, hu1.ne']; ring,
    Real.log_div (by linarith) hu1.ne']
  field_simp [h1u.ne, hu1.ne']
  ring

private lemma hasDerivAt_polylog_two_inv_one_sub_sq {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x : ℝ ↦ MultipleZeta.polylog 2 (1 / (1 - x ^ 2)))
      ((2 * u / (u ^ 2 - 1)) * (2 * Real.log u - Real.log (u - 1) - Real.log (u + 1))) u := by
  have h1u2 : 1 - u ^ 2 < 0 := by nlinarith
  have hu2 : 0 < u ^ 2 - 1 := by nlinarith
  have hx_ne : 1 / (1 - u ^ 2) ≠ 0 := one_div_ne_zero h1u2.ne
  have hx_abs : |1 / (1 - u ^ 2)| < 1 := by
    rw [abs_div, abs_one, abs_of_neg h1u2, div_lt_one (by linarith)]; nlinarith
  refine (HasDerivAt.comp (h₂ := MultipleZeta.polylog 2) u
    (MultipleZeta.hasDerivAt_polylog_two hx_ne hx_abs)
    (hasDerivAt_one_div_one_sub_sq h1u2.ne)).congr_deriv ?_
  have harg : 1 - 1 / (1 - u ^ 2) = u ^ 2 / ((u - 1) * (u + 1)) := by
    field_simp [h1u2.ne, (by linarith : u - 1 ≠ 0), (by linarith : u + 1 ≠ 0)]
    ring
  rw [harg, Real.log_div (by positivity) (mul_ne_zero (by linarith) (by linarith)),
    Real.log_pow, Real.log_mul (by linarith) (by linarith)]
  push_cast
  field_simp [h1u2.ne, hu2.ne']
  ring

private lemma hasDerivAt_polylog_two_inv {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x : ℝ ↦ MultipleZeta.polylog 2 (1 / x))
      ((Real.log (u - 1) - Real.log u) / u) u := by
  have hu0 : 0 < u := by linarith
  have hx_ne : 1 / u ≠ 0 := one_div_ne_zero hu0.ne'
  have hx_abs : |1 / u| < 1 := by
    rw [abs_of_pos (one_div_pos.mpr hu0), div_lt_one hu0]; linarith
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-1 / u ^ 2) u := by
    refine ((hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id' u) hu0.ne').congr_deriv ?_; ring
  refine (HasDerivAt.comp (h₂ := MultipleZeta.polylog 2) u
    (MultipleZeta.hasDerivAt_polylog_two hx_ne hx_abs) hinv).congr_deriv ?_
  rw [show 1 - 1 / u = (u - 1) / u by field_simp [hu0.ne'],
    Real.log_div (by linarith) hu0.ne']
  field_simp [hu0.ne']

end Helpers

/-! ### Weight-2 Auxiliary Functions $A_2(u)$ and $B_2(u)$ (Eqs. --) -/

section WeightTwoAuxiliaries

/-- Weight-$2$ partial-fraction auxiliary function $A_2(u)$:
$A_2(u) = \mathrm{Li}_2\!\left(\frac{1}{u + 1}\right) +
\mathrm{Li}_2\!\left(\frac{1}{1 - u}\right) -
\frac{1}{2}\mathrm{Li}_2\!\left(\frac{1}{1 - u^2}\right) +
\frac{1}{4}\mathrm{Li}_1\!\left(\frac{2}{u + 1}\right)^2$. -/
noncomputable def weightTwoA2 (u : ℝ) : ℝ :=
  MultipleZeta.polylog 2 (1 / (u + 1)) + MultipleZeta.polylog 2 (1 / (1 - u)) -
    (1 / 2 : ℝ) * MultipleZeta.polylog 2 (1 / (1 - u ^ 2)) +
    (1 / 4 : ℝ) * MultipleZeta.polylog 1 (2 / (u + 1)) ^ 2

/-- Explicit definition of `weightTwoA2`. -/
theorem weightTwoA2_def (u : ℝ) :
    weightTwoA2 u =
      MultipleZeta.polylog 2 (1 / (u + 1)) + MultipleZeta.polylog 2 (1 / (1 - u)) -
        (1 / 2 : ℝ) * MultipleZeta.polylog 2 (1 / (1 - u ^ 2)) +
        (1 / 4 : ℝ) * MultipleZeta.polylog 1 (2 / (u + 1)) ^ 2 :=
  rfl

/-- Weight-$2$ partial-fraction auxiliary function $B_2(u)$:
$B_2(u) = A_2(u) - \mathrm{Li}_2\!\left(\frac{1}{u}\right) -
\mathrm{Li}_2\!\left(\frac{1}{1 - u}\right) -
\frac{1}{2}\mathrm{Li}_1\!\left(\frac{1}{u}\right)^2$. -/
noncomputable def weightTwoB2 (u : ℝ) : ℝ :=
  weightTwoA2 u - MultipleZeta.polylog 2 (1 / u) - MultipleZeta.polylog 2 (1 / (1 - u)) -
    (1 / 2 : ℝ) * MultipleZeta.polylog 1 (1 / u) ^ 2

/-- Explicit definition of `weightTwoB2`. -/
theorem weightTwoB2_def (u : ℝ) :
    weightTwoB2 u =
      weightTwoA2 u - MultipleZeta.polylog 2 (1 / u) - MultipleZeta.polylog 2 (1 / (1 - u)) -
        (1 / 2 : ℝ) * MultipleZeta.polylog 1 (1 / u) ^ 2 :=
  rfl

/-- Weight-$1$ differential vanishing of $A_2(u)$: for every $u > 2$, $A_2'(u) = 0$. -/
theorem hasDerivAt_weightTwoA2 {u : ℝ} (hu : 2 < u) : HasDerivAt weightTwoA2 0 u := by
  have hu1 : u + 1 ≠ 0 := by linarith
  have hum1 : u - 1 ≠ 0 := by linarith
  have hu2 : u ^ 2 - 1 ≠ 0 := by nlinarith
  have h1 := hasDerivAt_polylog_two_inv_add_one hu
  have h2 := hasDerivAt_polylog_two_inv_one_sub hu
  have h3 := (hasDerivAt_polylog_two_inv_one_sub_sq hu).const_mul (1 / 2 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x + 1) - Real.log (x - 1))
      ((u + 1)⁻¹ - (u - 1)⁻¹) u := by
    have ha : HasDerivAt (fun x : ℝ ↦ Real.log (x + 1)) (1 / (u + 1)) u :=
      ((hasDerivAt_id' u).add_const 1).log hu1
    have hb : HasDerivAt (fun x : ℝ ↦ Real.log (x - 1)) (1 / (u - 1)) u :=
      ((hasDerivAt_id' u).sub_const 1).log hum1
    simpa only [one_div] using ha.fun_sub hb
  have h4_eq : (fun x : ℝ ↦ (1 / 4 : ℝ) * MultipleZeta.polylog 1 (2 / (x + 1)) ^ 2) =ᶠ[𝓝 u]
      fun x : ℝ ↦ (1 / 4 : ℝ) * (Real.log (x + 1) - Real.log (x - 1)) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [polylog_one_two_div_add_one hx]
  have h4 := ((hlog.fun_pow 2).const_mul (1 / 4 : ℝ)).congr_of_eventuallyEq h4_eq
  refine (((h1.fun_add h2).fun_sub h3).fun_add h4).congr_deriv ?_
  rw [pow_one]
  field_simp [hu1, hum1, hu2]
  ring

/-- Weight-$1$ differential vanishing of $B_2(u)$: for every $u > 2$, $B_2'(u) = 0$. -/
theorem hasDerivAt_weightTwoB2 {u : ℝ} (hu : 2 < u) : HasDerivAt weightTwoB2 0 u := by
  have hu0 : u ≠ 0 := by linarith
  have hum1 : u - 1 ≠ 0 := by linarith
  have hA := hasDerivAt_weightTwoA2 hu
  have h1 := hasDerivAt_polylog_two_inv hu
  have h2 := hasDerivAt_polylog_two_inv_one_sub hu
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log x - Real.log (x - 1)) (u⁻¹ - (u - 1)⁻¹) u := by
    have hb : HasDerivAt (fun x : ℝ ↦ Real.log (x - 1)) (1 / (u - 1)) u :=
      ((hasDerivAt_id' u).sub_const 1).log hum1
    simpa only [one_div] using (Real.hasDerivAt_log hu0).fun_sub hb
  have h3_eq : (fun x : ℝ ↦ (1 / 2 : ℝ) * MultipleZeta.polylog 1 (1 / x) ^ 2) =ᶠ[𝓝 u]
      fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.log x - Real.log (x - 1)) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [polylog_one_one_div hx]
  have h3 := ((hlog.fun_pow 2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq h3_eq
  refine (((hA.fun_sub h1).fun_sub h2).fun_sub h3).congr_deriv ?_
  rw [pow_one]
  field_simp [hu0, hum1]
  ring

/-- Large-$u$ vanishing of $A_2(u)$: $A_2(u) \to 0$ as $u \to \infty$. -/
theorem tendsto_weightTwoA2_atTop : Tendsto weightTwoA2 atTop (𝓝 0) := by
  have h1 := tendsto_polylog_of_two_le_of_tendsto_zero le_rfl tendsto_one_div_add_one
  have h2 := tendsto_polylog_of_two_le_of_tendsto_zero le_rfl (tendsto_one_div_sub_atTop 1)
  have h3 := (tendsto_polylog_of_two_le_of_tendsto_zero le_rfl tendsto_one_div_one_sub_sq).const_mul
    (1 / 2 : ℝ)
  have harg4 : Tendsto (fun u : ℝ ↦ 2 / (u + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using tendsto_one_div_add_one.const_mul (2 : ℝ)
  have h4 := ((tendsto_polylog_one_of_tendsto_zero harg4).pow 2).const_mul (1 / 4 : ℝ)
  change Tendsto (fun u : ℝ ↦
    MultipleZeta.polylog 2 (1 / (u + 1)) + MultipleZeta.polylog 2 (1 / (1 - u)) -
      (1 / 2 : ℝ) * MultipleZeta.polylog 2 (1 / (1 - u ^ 2)) +
      (1 / 4 : ℝ) * MultipleZeta.polylog 1 (2 / (u + 1)) ^ 2) atTop (𝓝 0)
  simpa only [add_zero, sub_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0)] using
    ((h1.add h2).sub h3).add h4

/-- Large-$u$ vanishing of $B_2(u)$: $B_2(u) \to 0$ as $u \to \infty$. -/
theorem tendsto_weightTwoB2_atTop : Tendsto weightTwoB2 atTop (𝓝 0) := by
  have hinv : Tendsto (fun u : ℝ ↦ 1 / u) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have h1 := tendsto_polylog_of_two_le_of_tendsto_zero le_rfl hinv
  have h2 := tendsto_polylog_of_two_le_of_tendsto_zero le_rfl (tendsto_one_div_sub_atTop 1)
  have h3 := ((tendsto_polylog_one_of_tendsto_zero hinv).pow 2).const_mul (1 / 2 : ℝ)
  change Tendsto (fun u : ℝ ↦
    weightTwoA2 u - MultipleZeta.polylog 2 (1 / u) - MultipleZeta.polylog 2 (1 / (1 - u)) -
      (1 / 2 : ℝ) * MultipleZeta.polylog 1 (1 / u) ^ 2) atTop (𝓝 0)
  simpa only [sub_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0)] using
    ((tendsto_weightTwoA2_atTop.sub h1).sub h2).sub h3

/-- Vanishing of $A_2(u)$ on $(2, \infty)$: $A_2(u) = 0$ for every $u > 2$. -/
theorem weightTwoA2_eq_zero {u : ℝ} (hu : 2 < u) : weightTwoA2 u = 0 :=
  eq_zero_of_hasDerivAt_zero_Ioi_of_tendsto (fun _ hx ↦ hasDerivAt_weightTwoA2 hx)
    tendsto_weightTwoA2_atTop hu

/-- Vanishing of $B_2(u)$ on $(2, \infty)$: $B_2(u) = 0$ for every $u > 2$. -/
theorem weightTwoB2_eq_zero {u : ℝ} (hu : 2 < u) : weightTwoB2 u = 0 :=
  eq_zero_of_hasDerivAt_zero_Ioi_of_tendsto (fun _ hx ↦ hasDerivAt_weightTwoB2 hx)
    tendsto_weightTwoB2_atTop hu

end WeightTwoAuxiliaries

/-! ### Weight-3 Closed Form and Theorem 4 (Eq. ) -/

section TheoremFour

/-- Closed-form classical polylogarithm expression for $P_3(u)$ on $[3, \infty)$:
$\frac{1}{2}\mathrm{Li}_3\!\left(\frac{1}{u(2 - u)}\right) - \mathrm{Li}_3(1 / u) -
\mathrm{Li}_3\!\left(\frac{1}{2 - u}\right) + \mathrm{Li}_2(1 / u)\log(u - 2) +
\frac{1}{3}\mathrm{Li}_3(1) - \frac{1}{2}\mathrm{Li}_2(1)\log u +
\frac{1}{12}(\log(u(u - 2)))^3 - \frac{1}{2}(\log(u - 2))^2 \log u$. -/
noncomputable def weightThreeClosedForm (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * MultipleZeta.polylog 3 (1 / (u * (2 - u))) -
    MultipleZeta.polylog 3 (1 / u) - MultipleZeta.polylog 3 (1 / (2 - u)) +
    MultipleZeta.polylog 2 (1 / u) * Real.log (u - 2) +
    (1 / 3 : ℝ) * MultipleZeta.polylog 3 1 -
    (1 / 2 : ℝ) * MultipleZeta.polylog 2 1 * Real.log u +
    (1 / 12 : ℝ) * Real.log (u * (u - 2)) ^ 3 -
    (1 / 2 : ℝ) * Real.log (u - 2) ^ 2 * Real.log u

/-- Explicit definition of `weightThreeClosedForm`. -/
theorem weightThreeClosedForm_def (u : ℝ) :
    weightThreeClosedForm u =
      (1 / 2 : ℝ) * MultipleZeta.polylog 3 (1 / (u * (2 - u))) -
        MultipleZeta.polylog 3 (1 / u) - MultipleZeta.polylog 3 (1 / (2 - u)) +
        MultipleZeta.polylog 2 (1 / u) * Real.log (u - 2) +
        (1 / 3 : ℝ) * MultipleZeta.polylog 3 1 -
        (1 / 2 : ℝ) * MultipleZeta.polylog 2 1 * Real.log u +
        (1 / 12 : ℝ) * Real.log (u * (u - 2)) ^ 3 -
        (1 / 2 : ℝ) * Real.log (u - 2) ^ 2 * Real.log u :=
  rfl

/-- Continuity of `weightThreeClosedForm` on the closed ray $[3, \infty)$, including the boundary
point $u = 3$ where $1 / (2 - u) = -1$. -/
theorem continuousOn_weightThreeClosedForm :
    ContinuousOn weightThreeClosedForm (Ici (3 : ℝ)) := by
  have hli3 : ContinuousOn (MultipleZeta.polylog 3) (Icc (-1) 1) :=
    MultipleZeta.continuousOn_polylog_of_two_le (by omega)
  have hli2 : ContinuousOn (MultipleZeta.polylog 2) (Icc (-1) 1) :=
    MultipleZeta.continuousOn_polylog_of_two_le le_rfl
  have h1 : ContinuousOn (fun u : ℝ ↦ (1 / 2 : ℝ) * MultipleZeta.polylog 3 (1 / (u * (2 - u))))
      (Ici 3) := by
    refine continuousOn_const.mul (hli3.comp
      (continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
        fun u (hu : 3 ≤ u) ↦ by nlinarith) fun u (hu : 3 ≤ u) ↦ ?_)
    have hden : u * (2 - u) ≤ -3 := by nlinarith
    exact ⟨by rw [le_div_iff_of_neg (by linarith)]; linarith,
      le_trans (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)) zero_le_one⟩
  have h2 : ContinuousOn (fun u : ℝ ↦ MultipleZeta.polylog 3 (1 / u)) (Ici 3) :=
    hli3.comp (continuousOn_const.div continuousOn_id fun u (hu : 3 ≤ u) ↦ by linarith)
      fun u (hu : 3 ≤ u) ↦ ⟨by linarith [one_div_pos.mpr (by linarith : 0 < u)],
        (div_le_one (by linarith)).mpr (by linarith)⟩
  have h3 : ContinuousOn (fun u : ℝ ↦ MultipleZeta.polylog 3 (1 / (2 - u))) (Ici 3) := by
    refine hli3.comp (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun u (hu : 3 ≤ u) ↦ by linarith) fun u (hu : 3 ≤ u) ↦ ?_
    have hden : 2 - u ≤ -1 := by linarith
    exact ⟨by rw [le_div_iff_of_neg (by linarith)]; linarith,
      le_trans (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)) zero_le_one⟩
  have hli2_u : ContinuousOn (fun u : ℝ ↦ MultipleZeta.polylog 2 (1 / u)) (Ici 3) :=
    hli2.comp (continuousOn_const.div continuousOn_id fun u (hu : 3 ≤ u) ↦ by linarith)
      fun u (hu : 3 ≤ u) ↦ ⟨by linarith [one_div_pos.mpr (by linarith : 0 < u)],
        (div_le_one (by linarith)).mpr (by linarith)⟩
  have hlog_u : ContinuousOn Real.log (Ici 3) :=
    continuousOn_id.log fun u (hu : 3 ≤ u) ↦ by dsimp; linarith
  have hlog_u2 : ContinuousOn (fun u : ℝ ↦ Real.log (u - 2)) (Ici 3) :=
    (continuousOn_id.sub continuousOn_const).log fun u (hu : 3 ≤ u) ↦ by dsimp; linarith
  have hlog_prod : ContinuousOn (fun u : ℝ ↦ Real.log (u * (u - 2))) (Ici 3) :=
    (continuousOn_id.mul (continuousOn_id.sub continuousOn_const)).log
      fun u (hu : 3 ≤ u) ↦ by dsimp; nlinarith
  exact ((((((h1.sub h2).sub h3).add (hli2_u.mul hlog_u2)).add continuousOn_const).sub
    (continuousOn_const.mul hlog_u)).add (continuousOn_const.mul (hlog_prod.pow 3))).sub
    ((continuousOn_const.mul (hlog_u2.pow 2)).mul hlog_u)

/-- Descent-in-weight derivative of the difference `weightThreeClosedForm (u + 1) - P_3(u + 1)`:
for every $u > 2$, its derivative equals $A_2(u) / (u - 1) + B_2(u) / (u + 1)$. -/
theorem hasDerivAt_weightThreeClosedForm_sub_furryP {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x : ℝ ↦ weightThreeClosedForm (x + 1) - furryP 3 (x + 1))
      (weightTwoA2 u / (u - 1) + weightTwoB2 u / (u + 1)) u := by
  have hu1 : 0 < u + 1 := by linarith
  have hum1 : 0 < u - 1 := by linarith
  have h1u : 1 - u < 0 := by linarith
  have h1u2 : 1 - u ^ 2 < 0 := by nlinarith
  have hEq : (fun x : ℝ ↦ weightThreeClosedForm (x + 1)) =ᶠ[𝓝 u] fun x : ℝ ↦
      (1 / 2 : ℝ) * MultipleZeta.polylog 3 (1 / (1 - x ^ 2)) -
        MultipleZeta.polylog 3 (1 / (x + 1)) - MultipleZeta.polylog 3 (1 / (1 - x)) +
        MultipleZeta.polylog 2 (1 / (x + 1)) * Real.log (x - 1) +
        (1 / 3 : ℝ) * MultipleZeta.polylog 3 1 -
        (1 / 2 : ℝ) * MultipleZeta.polylog 2 1 * Real.log (x + 1) +
        (1 / 12 : ℝ) * (Real.log (x + 1) + Real.log (x - 1)) ^ 3 -
        (1 / 2 : ℝ) * Real.log (x - 1) ^ 2 * Real.log (x + 1) := by
    filter_upwards [Ioi_mem_nhds hu] with x (hx : 2 < x)
    dsimp only [weightThreeClosedForm]
    rw [show (x + 1) * (2 - (x + 1)) = 1 - x ^ 2 by ring,
      show 2 - (x + 1) = 1 - x by ring,
      show x + 1 - 2 = x - 1 by ring,
      Real.log_mul (by linarith) (by linarith)]
  have hd1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * MultipleZeta.polylog 3 (1 / (1 - x ^ 2)))
      ((u / (1 - u ^ 2)) * MultipleZeta.polylog 2 (1 / (1 - u ^ 2))) u := by
    have hx_ne : 1 / (1 - u ^ 2) ≠ 0 := one_div_ne_zero h1u2.ne
    have hx_abs : |1 / (1 - u ^ 2)| < 1 := by
      rw [abs_div, abs_one, abs_of_neg h1u2, div_lt_one (by linarith)]; nlinarith
    refine ((HasDerivAt.comp (h₂ := MultipleZeta.polylog 3) u
      (MultipleZeta.hasDerivAt_polylog_three hx_ne hx_abs)
      (hasDerivAt_one_div_one_sub_sq h1u2.ne)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    field_simp [h1u2.ne]
  have hd2 : HasDerivAt (fun x : ℝ ↦ MultipleZeta.polylog 3 (1 / (x + 1)))
      (-(MultipleZeta.polylog 2 (1 / (u + 1)) / (u + 1))) u := by
    have hx_ne : 1 / (u + 1) ≠ 0 := one_div_ne_zero hu1.ne'
    have hx_abs : |1 / (u + 1)| < 1 := by
      rw [abs_of_pos (one_div_pos.mpr hu1), div_lt_one hu1]; linarith
    refine (HasDerivAt.comp (h₂ := MultipleZeta.polylog 3) u
      (MultipleZeta.hasDerivAt_polylog_three hx_ne hx_abs)
      (hasDerivAt_one_div_add_one hu1.ne')).congr_deriv ?_
    field_simp [hu1.ne']
  have hd3 : HasDerivAt (fun x : ℝ ↦ MultipleZeta.polylog 3 (1 / (1 - x)))
      (-(MultipleZeta.polylog 2 (1 / (1 - u)) / (u - 1))) u := by
    have hx_ne : 1 / (1 - u) ≠ 0 := one_div_ne_zero h1u.ne
    have hx_abs : |1 / (1 - u)| < 1 := by
      rw [abs_div, abs_one, abs_of_neg h1u, div_lt_one (by linarith)]; linarith
    refine (HasDerivAt.comp (h₂ := MultipleZeta.polylog 3) u
      (MultipleZeta.hasDerivAt_polylog_three hx_ne hx_abs)
      (hasDerivAt_one_div_one_sub h1u.ne)).congr_deriv ?_
    field_simp [h1u.ne, hum1.ne']
    ring
  have hlog_add : HasDerivAt (fun x : ℝ ↦ Real.log (x + 1)) (1 / (u + 1)) u :=
    ((hasDerivAt_id' u).add_const 1).log hu1.ne'
  have hlog_sub : HasDerivAt (fun x : ℝ ↦ Real.log (x - 1)) (1 / (u - 1)) u :=
    ((hasDerivAt_id' u).sub_const 1).log hum1.ne'
  have hd4 := (hasDerivAt_polylog_two_inv_add_one hu).fun_mul hlog_sub
  have hd5 := hasDerivAt_const u ((1 / 3 : ℝ) * MultipleZeta.polylog 3 1)
  have hd6 := hlog_add.const_mul ((1 / 2 : ℝ) * MultipleZeta.polylog 2 1)
  have hd7 := ((hlog_add.fun_add hlog_sub).fun_pow 3).const_mul (1 / 12 : ℝ)
  have hd8 := ((hlog_sub.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_mul hlog_add
  have hdW :=
    (((((((hd1.fun_sub hd2).fun_sub hd3).fun_add hd4).fun_add hd5).fun_sub hd6).fun_add hd7)
      |>.fun_sub hd8).congr_of_eventuallyEq hEq
  have hdP : HasDerivAt (fun x : ℝ ↦ furryP 3 (x + 1)) (furryP 2 u / (u + 1)) u := by
    have h := HasDerivAt.comp (h₂ := furryP 3) u
      (hasDerivAt_furryP 2 (by norm_num; linarith : ((2 : ℕ) + 1 : ℝ) < u + 1))
      ((hasDerivAt_id' u).add_const 1)
    simpa only [add_sub_cancel_right, mul_one, Function.comp_def] using h
  refine (hdW.fun_sub hdP).congr_deriv ?_
  rw [furryP_two_eq hu.le, weightTwoB2_def, weightTwoA2_def,
    polylog_one_two_div_add_one hu, polylog_one_one_div hu, pow_one]
  field_simp [hu1.ne', hum1.ne', h1u2.ne]
  ring

/-- Vanishing derivative of `weightThreeClosedForm (u + 1) - P_3(u + 1)` on $(2, \infty)$. -/
theorem hasDerivAt_weightThreeClosedForm_sub_furryP_zero {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun x : ℝ ↦ weightThreeClosedForm (x + 1) - furryP 3 (x + 1)) 0 u := by
  have h := hasDerivAt_weightThreeClosedForm_sub_furryP hu
  rwa [weightTwoA2_eq_zero hu, weightTwoB2_eq_zero hu, zero_div, zero_div, add_zero] at h

private lemma tendsto_polylog_two_inv_mul_log_sub_two :
    Tendsto (fun u : ℝ ↦ MultipleZeta.polylog 2 (1 / u) * Real.log (u - 2)) atTop (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun u hu ↦
      (le_max_left b 0).trans <| by
        rw [← Real.sqrt_sq (le_max_right b 0)]; exact Real.sqrt_le_sqrt hu⟩
  have hdom : Tendsto (fun u : ℝ ↦ 4 * (Real.sqrt u)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hsqrt).const_mul (4 : ℝ)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with u (hu : 3 ≤ u)
  have hu_pos : 0 < u := by linarith
  have hinv0 : 0 ≤ 1 / u := by positivity
  have hinv1 : 1 / u ≤ 1 := (div_le_one hu_pos).mpr (by linarith)
  have hli_nonneg : 0 ≤ MultipleZeta.polylog 2 (1 / u) := MultipleZeta.polylog_nonneg 2 hinv0
  have hlog_nonneg : 0 ≤ Real.log (u - 2) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg hli_nonneg hlog_nonneg)]
  have hli_le : MultipleZeta.polylog 2 (1 / u) ≤ 2 / u := by
    have htail := MultipleZeta.polylog_two_sub_sum_Icc_le hinv0 hinv1 le_rfl
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one, one_pow,
      div_one, Nat.reduceAdd] at htail
    have hsq : (1 / u) ^ 2 ≤ 1 / u := by nlinarith
    have h2u : 2 / u = 1 / u + 1 / u := by ring
    linarith
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hlog_le : Real.log (u - 2) ≤ 2 * Real.sqrt u := by
    have h1 : Real.log (u - 2) ≤ Real.log u := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
      conv_lhs => rw [← Real.sq_sqrt hu_pos.le]
      rw [Real.log_pow]; push_cast; rfl
    have h3 : Real.log (Real.sqrt u) ≤ Real.sqrt u :=
      (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
    linarith
  calc
    MultipleZeta.polylog 2 (1 / u) * Real.log (u - 2)
      ≤ (2 / u) * (2 * Real.sqrt u) := mul_le_mul hli_le hlog_le hlog_nonneg (by positivity)
    _ = 4 * (Real.sqrt u)⁻¹ := by
        have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
        field_simp [hu_pos.ne', hsqrt_pos.ne']
        linarith

/-- Large-$u$ asymptotic expansion of `weightThreeClosedForm`, matching `furryP_three_asymptotic`:
$\mathrm{weightThreeClosedForm}(u) -
\bigl(\frac{1}{3}\zeta_3 - \frac{1}{2}\zeta_2\log u + \frac{1}{6}(\log u)^3\bigr) \to 0$
as $u \to \infty$. -/
theorem tendsto_weightThreeClosedForm_sub_asymp :
    Tendsto
      (fun u : ℝ ↦
        weightThreeClosedForm u -
          ((1 / 3 : ℝ) * MultipleZeta.polylog 3 1 -
            (1 / 2 : ℝ) * MultipleZeta.polylog 2 1 * Real.log u +
            (1 / 6 : ℝ) * Real.log u ^ 3))
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun u : ℝ ↦ 1 / u) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hprod_inv : Tendsto (fun u : ℝ ↦ 1 / (u * (2 - u))) atTop (𝓝 0) := by
    have h := hinv.mul (tendsto_one_div_sub_atTop 2)
    rw [mul_zero] at h
    exact h.congr fun u ↦ by rw [one_div_mul_one_div]
  have h1 := (tendsto_polylog_of_two_le_of_tendsto_zero (k := 3) (by omega) hprod_inv).const_mul
    (1 / 2 : ℝ)
  have h2 := tendsto_polylog_of_two_le_of_tendsto_zero (k := 3) (by omega) hinv
  have h3 := tendsto_polylog_of_two_le_of_tendsto_zero (k := 3) (by omega)
    (tendsto_one_div_sub_atTop 2)
  have h4 := tendsto_polylog_two_inv_mul_log_sub_two
  have hlog_delta : Tendsto (fun u : ℝ ↦ Real.log (1 - 2 / u)) atTop (𝓝 0) := by
    have h1sub : Tendsto (fun u : ℝ ↦ 1 - 2 / u) atTop (𝓝 1) := by
      have h2u : Tendsto (fun u : ℝ ↦ 2 / u) atTop (𝓝 0) := by
        simpa only [mul_one_div, mul_zero] using hinv.const_mul (2 : ℝ)
      simpa using tendsto_const_nhds.sub h2u
    simpa [Real.log_one] using h1sub.log one_ne_zero
  have h5 := (hlog_delta.pow 3).const_mul (1 / 12 : ℝ)
  have hcomb : Tendsto
      (fun u : ℝ ↦
        (1 / 2 : ℝ) * MultipleZeta.polylog 3 (1 / (u * (2 - u))) -
          MultipleZeta.polylog 3 (1 / u) - MultipleZeta.polylog 3 (1 / (2 - u)) +
          MultipleZeta.polylog 2 (1 / u) * Real.log (u - 2) +
          (1 / 12 : ℝ) * Real.log (1 - 2 / u) ^ 3)
      atTop (𝓝 0) := by
    simpa only [add_zero, sub_zero, mul_zero, zero_pow (by norm_num : 3 ≠ 0)] using
      (((h1.sub h2).sub h3).add h4).add h5
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with u (hu : 2 < u)
  have hlog_prod : Real.log (u * (u - 2)) = Real.log u + Real.log (u - 2) :=
    Real.log_mul (by linarith) (by linarith)
  have hlog_ratio : Real.log (1 - 2 / u) = Real.log (u - 2) - Real.log u := by
    rw [show 1 - 2 / u = (u - 2) / u by field_simp [(by linarith : u ≠ 0)],
      Real.log_div (by linarith) (by linarith)]
  dsimp only [weightThreeClosedForm]
  rw [hlog_prod, hlog_ratio]
  ring

/-- Closed-form classical polylogarithm formula for $P_3(u)$: for every $u \ge 3$,
$$P_3(u) = \frac{1}{2}\mathrm{Li}_3\!\left(\frac{1}{u(2 - u)}\right) -
\mathrm{Li}_3\!\left(\frac{1}{u}\right) - \mathrm{Li}_3\!\left(\frac{1}{2 - u}\right) +
\mathrm{Li}_2\!\left(\frac{1}{u}\right)\log(u - 2) + \frac{1}{3}\zeta_3 -
\frac{1}{2}\zeta_2\log u + \frac{1}{12}(\log(u(u - 2)))^3 -
\frac{1}{2}(\log(u - 2))^2 \log u.$$ -/
theorem theorem4_furryP_three {u : ℝ} (hu : 3 ≤ u) :
    furryP 3 u =
      (1 / 2 : ℝ) * MultipleZeta.polylog 3 (1 / (u * (2 - u))) -
        MultipleZeta.polylog 3 (1 / u) - MultipleZeta.polylog 3 (1 / (2 - u)) +
        MultipleZeta.polylog 2 (1 / u) * Real.log (u - 2) +
        (1 / 3 : ℝ) * MultipleZeta.polylog 3 1 -
        (1 / 2 : ℝ) * MultipleZeta.polylog 2 1 * Real.log u +
        (1 / 12 : ℝ) * Real.log (u * (u - 2)) ^ 3 -
        (1 / 2 : ℝ) * Real.log (u - 2) ^ 2 * Real.log u := by
  change furryP 3 u = weightThreeClosedForm u
  have hgt : ∀ v : ℝ, 3 < v → furryP 3 v = weightThreeClosedForm v := by
    intro v hv
    have hdiff_lim : Tendsto (fun x : ℝ ↦ weightThreeClosedForm (x + 1) - furryP 3 (x + 1))
        atTop (𝓝 0) := by
      have hshift : Tendsto (fun x : ℝ ↦ x + 1) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have hsub := (tendsto_weightThreeClosedForm_sub_asymp.comp hshift).sub
        (furryP_three_asymptotic.comp hshift)
      rw [sub_zero] at hsub
      exact hsub.congr fun x ↦ by dsimp only [Function.comp_def]; ring
    have hzero := eq_zero_of_hasDerivAt_zero_Ioi_of_tendsto
      (fun _ hx ↦ hasDerivAt_weightThreeClosedForm_sub_furryP_zero hx) hdiff_lim
      (u := v - 1) (by linarith)
    rw [sub_add_cancel] at hzero
    linarith
  rcases eq_or_lt_of_le hu with rfl | hlt
  · have hlimP : Tendsto (furryP 3) (𝓝[>] (3 : ℝ)) (𝓝 (furryP 3 3)) :=
      ((continuous_furryP (by omega)).continuousAt (x := (3 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have hlimW : Tendsto weightThreeClosedForm (𝓝[>] (3 : ℝ)) (𝓝 (weightThreeClosedForm 3)) :=
      (continuousOn_weightThreeClosedForm 3 le_rfl).tendsto.mono_left
        (nhdsWithin_mono 3 Ioi_subset_Ici_self)
    have heq : furryP 3 =ᶠ[𝓝[>] (3 : ℝ)] weightThreeClosedForm := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact hgt v hv
    exact tendsto_nhds_unique (hlimP.congr' heq) hlimW
  · exact hgt u hlt

end TheoremFour

/-! ### Trilogarithm Constant Identities (Eqs.  and ) -/

section ConstantIdentities

/-- Trilogarithm constant identity at $1/3$ and $-1/3$, proved by evaluating `theorem4_furryP_three`
at $u = 3$:
$2\,\mathrm{Li}_3(1/3) - \mathrm{Li}_3(-1/3) =
\frac{13\,\zeta_3 - \pi^2\log 3 + (\log 3)^3}{6}$. -/
theorem trilog_one_third_identity :
    2 * MultipleZeta.polylog 3 (1 / 3) - MultipleZeta.polylog 3 (-(1 / 3)) =
      (13 * MultipleZeta.polylog 3 1 - Real.pi ^ 2 * Real.log 3 + Real.log 3 ^ 3) / 6 := by
  have h := theorem4_furryP_three (u := (3 : ℝ)) le_rfl
  have hP3 : furryP 3 (3 : ℝ) = 0 := by
    simpa using furryP_self (k := 3) (by omega)
  rw [hP3] at h
  norm_num [MultipleZeta.polylog_three_neg_one, MultipleZeta.polylog_two_one] at h
  linarith

/-- Five-term Spence--Kummer--Lewin trilogarithm identity:
$\mathrm{Li}_3^{\mathrm{BE}}(-3) - 6\,\mathrm{Li}_3(-1) - 6\,\mathrm{Li}_3(1/3) +
2\,\mathrm{Li}_3(-1/3) + 2\,\zeta_3 = \frac{\pi^2\log 3 - 2(\log 3)^3}{3}$. -/
theorem spence_kummer_lewin_identity :
    Real.boseEinsteinIntegral 3 (-3) - 6 * MultipleZeta.polylog 3 (-1) -
      6 * MultipleZeta.polylog 3 (1 / 3) + 2 * MultipleZeta.polylog 3 (-(1 / 3)) +
      2 * MultipleZeta.polylog 3 1 =
      (Real.pi ^ 2 * Real.log 3 - 2 * Real.log 3 ^ 3) / 3 := by
  have hid := trilog_one_third_identity
  rw [MultipleZeta.boseEinsteinIntegral_three_neg_three, MultipleZeta.polylog_three_neg_one]
  linarith

end ConstantIdentities

end Papers.arxiv_2305_00563
