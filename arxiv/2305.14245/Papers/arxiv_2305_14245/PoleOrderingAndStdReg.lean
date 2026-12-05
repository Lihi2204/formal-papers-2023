module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio García-Valladares, Carlos A.
   Plata, Antonio Prados, Alessandro Manacorda, "Optimal resetting strategies for search
   processes in heterogeneous environments", arXiv:2305.14245 (v2),
   https://arxiv.org/abs/2305.14245v2, DOI: https://doi.org/10.1088/1367-2630/ad06da. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14245.Defs
public import Papers.arxiv_2305_14245.PolesAndMoments
public import Papers.arxiv_2305_14245.OptimalRates
import Papers.arxiv_2305_14245.Optimisation
import Papers.arxiv_2305_14245.SmallDisorderAsymptotics
import Papers.arxiv_2305_14245.TrueOptimalAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.LeftRight

/-!
# Ordering of Real Poles and Standard Deviation Regularisation

Formalization of Section 4.2–4.3 and Appendix D of García-Valladares et al.
(`arXiv:2305.14245v2`).

## Source correspondence

- `draft-njp-3.tex` (`arXiv:2305.14245v2`), Abstract,
  Sections 4.2–4.3 (`eq:STD-opt`), and Appendix D (`ap:opt-poles`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_14245

open Filter Set
open scoped Topology

/-! ### Part 1: Pole Ordering $s_-^* < s_+^*$, Merging at $p = 1/2$, and $s_-^* \to -\pi^2/4$ -/

private lemma pos_of_deriv_pos_zero {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x > 0, 0 < f' x) {x : ℝ} (hx : 0 < x) :
    0 < f x := by
  have hm := strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Ici] at ht; rw [(hd t).deriv]; exact hpos t ht)
  simpa [hf0] using hm self_mem_Ici hx.le hx

private lemma x_cosh_sub_sinh_pos' {x : ℝ} (hx : 0 < x) :
    0 < x * Real.cosh x - Real.sinh x :=
  pos_of_deriv_pos_zero (by simp) (fun t ↦ (((hasDerivAt_id' t).mul
    (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)).congr_deriv (by simp))
    (fun t ht ↦ mul_pos ht (Real.sinh_pos_iff.mpr ht)) hx

private lemma x_sinh_sub_two_cosh_pos' {x : ℝ} (hx : 0 < x) :
    0 < x * Real.sinh x - 2 * (Real.cosh x - 1) :=
  pos_of_deriv_pos_zero (by simp) (fun t ↦ (((hasDerivAt_id' t).mul
    (Real.hasDerivAt_sinh t)).sub (((Real.hasDerivAt_cosh t).sub_const 1).const_mul 2)).congr_deriv
      (by simp; ring)) (fun _ ht ↦ x_cosh_sub_sinh_pos' ht) hx

private lemma strictMonoOn_cosh_sub_one_div_sq :
    StrictMonoOn (fun x : ℝ ↦ (Real.cosh x - 1) / x ^ 2) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx ↦
    (((Real.hasDerivAt_cosh x).sub_const 1).div (hasDerivAt_pow 2 x)
      (pow_ne_zero 2 hx.ne')).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hd : HasDerivAt (fun t ↦ (Real.cosh t - 1) / t ^ 2)
      ((x * Real.sinh x - 2 * (Real.cosh x - 1)) / x ^ 3) x := by
    refine (((Real.hasDerivAt_cosh x).sub_const 1).div (hasDerivAt_pow 2 x)
      (pow_ne_zero 2 hx.ne')).congr_deriv ?_
    field_simp [hx.ne']; ring
  rw [hd.deriv]
  exact div_pos (x_sinh_sub_two_cosh_pos' hx) (pow_pos hx 3)

private lemma strictMonoOn_sinh_div_self' :
    StrictMonoOn (fun x : ℝ ↦ Real.sinh x / x) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx ↦
    ((Real.hasDerivAt_sinh x).div (hasDerivAt_id' x) hx.ne').continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hd : HasDerivAt (fun t ↦ Real.sinh t / t) ((x * Real.cosh x - Real.sinh x) / x ^ 2) x := by
    refine ((Real.hasDerivAt_sinh x).div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
    ring
  rw [hd.deriv]
  exact div_pos (x_cosh_sub_sinh_pos' hx) (sq_pos_of_pos hx)

/-- Strict comparison $\phi_+^{-1}(s \mid 0) < \phi_-^{-1}(s \mid 0)$ for $0 < \alpha_- <
\alpha_+$ and $s \in (-\alpha_-^2, 0)$ (Appendix D). -/
theorem invMgfPlusOrigin_lt_invMgfMinusOrigin {αPlus αMinus s : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus < αPlus) (hs : s ∈ Set.Ioo (-αMinus ^ 2) 0) :
    invMgfPlusOrigin αPlus αMinus s < invMgfPlusOrigin αMinus αPlus s := by
  have hs_m : -αMinus ^ 2 < s := hs.1
  have hs_p : -αPlus ^ 2 < s := by nlinarith only [hαMinus, hα, hs_m]
  have hs0 : s < 0 := hs.2
  rw [invMgfPlusOrigin_eq_one_add hs_p, invMgfPlusOrigin_eq_one_add hs_m]
  set u := Real.sqrt (s + αPlus ^ 2)
  set v := Real.sqrt (s + αMinus ^ 2)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hv_lt_u : v < u := Real.sqrt_lt_sqrt (by linarith) (by nlinarith only [hαMinus, hα])
  have hu_pos : 0 < u := lt_trans hv_pos hv_lt_u
  have hf1 : (Real.cosh v - 1) / v ^ 2 < (Real.cosh u - 1) / u ^ 2 :=
    strictMonoOn_cosh_sub_one_div_sq hv_pos hu_pos hv_lt_u
  have hf2 : Real.sinh v / v < Real.sinh u / u :=
    strictMonoOn_sinh_div_self' hv_pos hu_pos hv_lt_u
  have hf2v_pos : 0 < Real.sinh v / v := div_pos (Real.sinh_pos_iff.mpr hv_pos) hv_pos
  have hprod : (Real.sinh v / v) * u⁻¹ < (Real.sinh u / u) * v⁻¹ :=
    mul_lt_mul'' hf2 (inv_strictAnti₀ hv_pos hv_lt_u) hf2v_pos.le (inv_pos.mpr hu_pos).le
  have ht1 : s * ((Real.cosh u - 1) / u ^ 2) < s * ((Real.cosh v - 1) / v ^ 2) :=
    mul_lt_mul_of_neg_left hf1 hs0
  have ht2 : (s / v) * (Real.sinh u / u) < (s / u) * (Real.sinh v / v) := by
    rw [show (s / v) * (Real.sinh u / u) = s * ((Real.sinh u / u) * v⁻¹) by ring,
      show (s / u) * (Real.sinh v / v) = s * ((Real.sinh v / v) * u⁻¹) by ring]
    exact mul_lt_mul_of_neg_left hprod hs0
  linarith

/-- Continuous real-analytic continuation of $\phi_+^{-1}(s \mid 0)$ across $s = -\alpha_+^2$
onto $(-\alpha_-^2, \infty)$, removing the $0/0$ singularity at $s = -\alpha_+^2$. -/
def invMgfPlusAnalyticCont (αPlus αMinus s : ℝ) : ℝ :=
  if s = -αPlus ^ 2 then
    1 - αPlus ^ 2 / 2 - αPlus ^ 2 / Real.sqrt (αMinus ^ 2 - αPlus ^ 2)
  else invMgfPlusAnalytic αPlus αMinus s

theorem invMgfPlusAnalyticCont_def (αPlus αMinus s : ℝ) :
    invMgfPlusAnalyticCont αPlus αMinus s =
      if s = -αPlus ^ 2 then
        1 - αPlus ^ 2 / 2 - αPlus ^ 2 / Real.sqrt (αMinus ^ 2 - αPlus ^ 2)
      else invMgfPlusAnalytic αPlus αMinus s := by rfl

theorem invMgfPlusAnalyticCont_of_ne {αPlus αMinus s : ℝ} (hs : s ≠ -αPlus ^ 2) :
    invMgfPlusAnalyticCont αPlus αMinus s = invMgfPlusAnalytic αPlus αMinus s := by
  simp [invMgfPlusAnalyticCont, hs]

/-- Value of `invMgfPlusAnalyticCont αPlus αMinus` at $s = -\alpha_+^2$ (the removable singularity
when $\alpha_+ < \alpha_-$). -/
theorem invMgfPlusAnalyticCont_self (αPlus αMinus : ℝ) :
    invMgfPlusAnalyticCont αPlus αMinus (-αPlus ^ 2) =
      1 - αPlus ^ 2 / 2 - αPlus ^ 2 / Real.sqrt (αMinus ^ 2 - αPlus ^ 2) := by
  simp [invMgfPlusAnalyticCont]

@[simp]
theorem invMgfPlusAnalyticCont_zero {αPlus αMinus : ℝ} (hαPlus : αPlus ≠ 0) :
    invMgfPlusAnalyticCont αPlus αMinus 0 = 1 := by
  have hne : (0 : ℝ) ≠ -αPlus ^ 2 := by simp [hαPlus]
  rw [invMgfPlusAnalyticCont_of_ne hne, invMgfPlusAnalytic_of_nonneg (by positivity)]
  exact invMgfPlusOrigin_zero hαPlus

private lemma invMgfPlusAnalyticCont_eq_of_gt {a b s : ℝ} (hs : -a ^ 2 < s) :
    invMgfPlusAnalyticCont a b s = invMgfPlusOrigin a b s := by
  rw [invMgfPlusAnalyticCont_of_ne hs.ne', invMgfPlusAnalytic_of_nonneg (by linarith)]

private lemma invMgfPlusAnalyticCont_eq_one_add_neg {a b s : ℝ} (hs : s < -a ^ 2) :
    invMgfPlusAnalyticCont a b s =
      1 + s * ((1 - Real.cos (Real.sqrt (-s - a ^ 2))) / (Real.sqrt (-s - a ^ 2)) ^ 2) +
        (s / Real.sqrt (s + b ^ 2)) *
          (Real.sin (Real.sqrt (-s - a ^ 2)) / Real.sqrt (-s - a ^ 2)) := by
  rw [invMgfPlusAnalyticCont_of_ne hs.ne, invMgfPlusAnalytic_of_neg (by linarith)]
  have hpos : 0 < -s - a ^ 2 := by linarith
  have hne : s + a ^ 2 ≠ 0 := by linarith
  rw [Real.sq_sqrt hpos.le]; field_simp [hpos.ne', hne]; ring

private lemma invMgfPlusAnalyticCont_eq_cos_of_lt {a b s : ℝ} (hs : s < -a ^ 2) :
    invMgfPlusAnalyticCont a b s =
      Real.cos (Real.sqrt (-s - a ^ 2)) -
        a ^ 2 * ((1 - Real.cos (Real.sqrt (-s - a ^ 2))) / (Real.sqrt (-s - a ^ 2)) ^ 2) +
        (s / Real.sqrt (s + b ^ 2)) *
          (Real.sin (Real.sqrt (-s - a ^ 2)) / Real.sqrt (-s - a ^ 2)) := by
  rw [invMgfPlusAnalyticCont_eq_one_add_neg hs]
  have hpos : 0 < -s - a ^ 2 := by linarith
  rw [Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring

private lemma tendsto_sinh_div_self_nhdsNE :
    Tendsto (fun x : ℝ ↦ Real.sinh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sinh 0)
  rw [Real.cosh_zero] at h
  exact h.congr' (by filter_upwards [self_mem_nhdsWithin] with x _; simp [slope_def_field])

private lemma tendsto_sin_div_self_nhdsNE :
    Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
  rw [Real.cos_zero] at h
  exact h.congr' (by filter_upwards [self_mem_nhdsWithin] with x _; simp [slope_def_field])

private lemma tendsto_cosh_sub_one_div_sq_nhdsNE :
    Tendsto (fun x : ℝ ↦ (Real.cosh x - 1) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx; exact div_ne_zero hx two_ne_zero
  have hlim : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.sinh (x / 2) / (x / 2)) ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.mul ((tendsto_sinh_div_self_nhdsNE.comp hhalf).pow 2)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h2 := Real.cosh_two_mul (x / 2)
  have hsq := Real.cosh_sq_sub_sinh_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h2
  have hc : Real.cosh x - 1 = 2 * Real.sinh (x / 2) ^ 2 := by linarith
  rw [hc]; field_simp [hx]

private lemma tendsto_one_sub_cos_div_sq_nhdsNE :
    Tendsto (fun x : ℝ ↦ (1 - Real.cos x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx; exact div_ne_zero hx two_ne_zero
  have hlim : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.sin (x / 2) / (x / 2)) ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.mul ((tendsto_sin_div_self_nhdsNE.comp hhalf).pow 2)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h2 := Real.cos_two_mul_eq_one_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h2
  have hc : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by linarith
  rw [hc]; field_simp [hx]

/-- Continuity of `invMgfPlusAnalyticCont a b` on $(-b^2, \infty)$ for $0 < a \le b$. -/
theorem continuousOn_invMgfPlusAnalyticCont {a b : ℝ} (_ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (invMgfPlusAnalyticCont a b) (Set.Ioi (-b ^ 2)) := by
  intro s hs
  have hs_gt : -b ^ 2 < s := hs
  rcases lt_trichotomy s (-a ^ 2) with hlt | heq | hgt
  · have h1 : s + a ^ 2 ≠ 0 := by linarith
    have h2 : Real.sqrt (-s - a ^ 2) * Real.sqrt (s + b ^ 2) ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne' (Real.sqrt_pos.mpr (by linarith)).ne'
    have hcont : ContinuousAt (fun t ↦
        (a ^ 2 + t * Real.cos (Real.sqrt (-t - a ^ 2))) / (t + a ^ 2) +
          t * Real.sin (Real.sqrt (-t - a ^ 2)) /
            (Real.sqrt (-t - a ^ 2) * Real.sqrt (t + b ^ 2))) s := by fun_prop (disch := assumption)
    refine (hcont.congr ?_).continuousWithinAt
    filter_upwards [eventually_lt_nhds hlt] with t ht
    rw [invMgfPlusAnalyticCont_of_ne ht.ne, invMgfPlusAnalytic_of_neg (by linarith)]
  · subst heq
    have hab_lt : a < b := lt_of_le_of_ne hab fun h ↦ by subst h; exact lt_irrefl _ hs_gt
    have hsqrt_pos : 0 < Real.sqrt (b ^ 2 - a ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith only [_ha, hab_lt])
    have hu_gt : Tendsto (fun t ↦ Real.sqrt (t + a ^ 2)) (𝓝[>] (-a ^ 2)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := (by fun_prop : Continuous fun t ↦ Real.sqrt (t + a ^ 2)).tendsto (-a ^ 2)
        rw [neg_add_cancel, Real.sqrt_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (Real.sqrt_pos.mpr (by linarith [mem_Ioi.mp ht])).ne'
    have hw_lt : Tendsto (fun t ↦ Real.sqrt (-t - a ^ 2)) (𝓝[<] (-a ^ 2)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := (by fun_prop : Continuous fun t ↦ Real.sqrt (-t - a ^ 2)).tendsto (-a ^ 2)
        rw [neg_neg, sub_self, Real.sqrt_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (Real.sqrt_pos.mpr (by linarith [mem_Iio.mp ht])).ne'
    have hv_lim : Tendsto (fun t ↦ Real.sqrt (t + b ^ 2)) (𝓝 (-a ^ 2))
        (𝓝 (Real.sqrt (b ^ 2 - a ^ 2))) := by
      have h := (by fun_prop : Continuous fun t ↦ Real.sqrt (t + b ^ 2)).tendsto (-a ^ 2)
      simpa [sub_eq_add_neg, add_comm] using h
    have hid : Tendsto (id : ℝ → ℝ) (𝓝 (-a ^ 2)) (𝓝 (-a ^ 2)) := tendsto_id
    have hval : 1 + (-a ^ 2) * (1 / 2) + (-a ^ 2 / Real.sqrt (b ^ 2 - a ^ 2)) * 1 =
        invMgfPlusAnalyticCont a b (-a ^ 2) := by rw [invMgfPlusAnalyticCont_self]; ring
    have hlim_gt : Tendsto (invMgfPlusAnalyticCont a b) (𝓝[>] (-a ^ 2))
        (𝓝 (invMgfPlusAnalyticCont a b (-a ^ 2))) := by
      have htot := ((hid.mono_left nhdsWithin_le_nhds).mul
        (tendsto_cosh_sub_one_div_sq_nhdsNE.comp hu_gt)).const_add 1 |>.add
        (((hid.div hv_lim hsqrt_pos.ne').mono_left nhdsWithin_le_nhds).mul
          (tendsto_sinh_div_self_nhdsNE.comp hu_gt))
      rw [hval] at htot
      refine htot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [invMgfPlusAnalyticCont_eq_of_gt (mem_Ioi.mp ht),
        invMgfPlusOrigin_eq_one_add (mem_Ioi.mp ht)]
      rfl
    have hlim_lt : Tendsto (invMgfPlusAnalyticCont a b) (𝓝[<] (-a ^ 2))
        (𝓝 (invMgfPlusAnalyticCont a b (-a ^ 2))) := by
      have htot := ((hid.mono_left nhdsWithin_le_nhds).mul
        (tendsto_one_sub_cos_div_sq_nhdsNE.comp hw_lt)).const_add 1 |>.add
        (((hid.div hv_lim hsqrt_pos.ne').mono_left nhdsWithin_le_nhds).mul
          (tendsto_sin_div_self_nhdsNE.comp hw_lt))
      rw [hval] at htot
      refine htot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (invMgfPlusAnalyticCont_eq_one_add_neg (mem_Iio.mp ht)).symm
    have hleft : ContinuousWithinAt (invMgfPlusAnalyticCont a b) (Iic (-a ^ 2)) (-a ^ 2) := by
      rw [ContinuousWithinAt, show Iic (-a ^ 2) = insert (-a ^ 2) (Iio (-a ^ 2)) by
        ext x; simp [le_iff_lt_or_eq], nhdsWithin_insert]
      exact tendsto_sup.mpr ⟨tendsto_pure_nhds _ _, hlim_lt⟩
    have hright : ContinuousWithinAt (invMgfPlusAnalyticCont a b) (Ici (-a ^ 2)) (-a ^ 2) := by
      rw [ContinuousWithinAt, show Ici (-a ^ 2) = insert (-a ^ 2) (Ioi (-a ^ 2)) by
        ext x; simp [le_iff_lt_or_eq], nhdsWithin_insert]
      exact tendsto_sup.mpr ⟨tendsto_pure_nhds _ _, hlim_gt⟩
    exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩).continuousWithinAt
  · exact ((hasDerivAt_invMgfPlusOrigin hgt hs_gt).continuousAt.congr (by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      exact (invMgfPlusAnalyticCont_eq_of_gt ht).symm)).continuousWithinAt

/-- Existence of a genuine root of `invMgfPlusAnalyticCont αMinus αPlus` in $(-\alpha_+^2, 0)$
for all $0 < \alpha_- \le \alpha_+$. -/
theorem exists_root_invMgfPlusAnalyticCont_swap {αPlus αMinus : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) :
    ∃ s ∈ Set.Ioo (-αPlus ^ 2) 0, invMgfPlusAnalyticCont αMinus αPlus s = 0 := by
  have hαPlus : 0 < αPlus := lt_of_lt_of_le hαMinus hα
  rcases eq_or_lt_of_le hα with rfl | hlt
  · obtain ⟨s, hs, _⟩ := existsUnique_realPolePlus hαMinus le_rfl
    exact ⟨s, hs.1, by rw [invMgfPlusAnalyticCont_eq_of_gt hs.1.1]; exact hs.2⟩
  · have hcont := continuousOn_invMgfPlusAnalyticCont hαMinus hα
    have h0 : invMgfPlusAnalyticCont αMinus αPlus 0 = 1 :=
      invMgfPlusAnalyticCont_zero hαMinus.ne'
    have hneg : ∃ s₀ ∈ Set.Ioo (-αPlus ^ 2) 0, invMgfPlusAnalyticCont αMinus αPlus s₀ < 0 := by
      by_cases hgap : αPlus ^ 2 - αMinus ^ 2 < Real.pi ^ 2
      · set Δ := Real.sqrt (αPlus ^ 2 - αMinus ^ 2)
        have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by nlinarith only [hαMinus, hlt])
        have hsin_pos : 0 < Real.sin Δ :=
          Real.sin_pos_of_pos_of_lt_pi hΔ_pos ((Real.sqrt_lt' Real.pi_pos).mpr hgap)
        have hw : Tendsto (fun s ↦ Real.sqrt (-s - αMinus ^ 2)) (𝓝[>] (-αPlus ^ 2)) (𝓝 Δ) := by
          have h := (by fun_prop : Continuous fun s ↦ Real.sqrt (-s - αMinus ^ 2)).tendsto
            (-αPlus ^ 2)
          rw [neg_neg] at h
          exact h.mono_left nhdsWithin_le_nhds
        have hv : Tendsto (fun s ↦ Real.sqrt (s + αPlus ^ 2)) (𝓝[>] (-αPlus ^ 2)) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h := (by fun_prop : Continuous fun s ↦ Real.sqrt (s + αPlus ^ 2)).tendsto
              (-αPlus ^ 2)
            rw [neg_add_cancel, Real.sqrt_zero] at h
            exact h.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with s hs
            exact Real.sqrt_pos.mpr (by linarith [mem_Ioi.mp hs])
        have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] (-αPlus ^ 2)) (𝓝 (-αPlus ^ 2)) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        have hp1 : Tendsto (fun s ↦ 1 + s * ((1 - Real.cos (Real.sqrt (-s - αMinus ^ 2))) /
            (Real.sqrt (-s - αMinus ^ 2)) ^ 2)) (𝓝[>] (-αPlus ^ 2))
            (𝓝 (1 + (-αPlus ^ 2) * ((1 - Real.cos Δ) / Δ ^ 2))) :=
          tendsto_const_nhds.add (hid.mul
            ((tendsto_const_nhds.sub (Real.continuous_cos.tendsto _ |>.comp hw)).div
              (hw.pow 2) (pow_ne_zero 2 hΔ_pos.ne')))
        have hns : Tendsto (fun s ↦ s * (Real.sin (Real.sqrt (-s - αMinus ^ 2)) /
            Real.sqrt (-s - αMinus ^ 2))) (𝓝[>] (-αPlus ^ 2))
            (𝓝 (-αPlus ^ 2 * (Real.sin Δ / Δ))) :=
          hid.mul (((Real.continuous_sin.tendsto _).comp hw).div hw hΔ_pos.ne')
        have hneg_pos : 0 < -(-αPlus ^ 2 * (Real.sin Δ / Δ)) := by
          have : 0 < αPlus ^ 2 * (Real.sin Δ / Δ) :=
            mul_pos (sq_pos_of_pos hαPlus) (div_pos hsin_pos hΔ_pos)
          linarith
        have hbot : Tendsto (invMgfPlusAnalyticCont αMinus αPlus) (𝓝[>] (-αPlus ^ 2)) atBot := by
          have hc' := hns.neg.pos_mul_atTop hneg_pos (tendsto_inv_nhdsGT_zero.comp hv)
          have h2 : Tendsto (fun s ↦ (s * (Real.sin (Real.sqrt (-s - αMinus ^ 2)) /
              Real.sqrt (-s - αMinus ^ 2))) * (Real.sqrt (s + αPlus ^ 2))⁻¹)
              (𝓝[>] (-αPlus ^ 2)) atBot :=
            (tendsto_neg_atTop_atBot.comp hc').congr fun s ↦ by
              dsimp only [Function.comp_def]; ring
          refine (hp1.add_atBot h2).congr' ?_
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
            (eventually_lt_nhds (by nlinarith only [hαMinus, hlt] : -αPlus ^ 2 < -αMinus ^ 2))]
            with s _ hs2
          rw [invMgfPlusAnalyticCont_eq_one_add_neg hs2]; ring
        obtain ⟨s₀, h1, h2, h3⟩ := ((hbot.eventually (eventually_lt_atBot 0)).and
          (Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds
            (eventually_lt_nhds (neg_lt_zero.mpr (sq_pos_of_pos hαPlus)))))).exists
        exact ⟨s₀, ⟨mem_Ioi.mp h2, h3⟩, h1⟩
      · push Not at hgap
        set s₀ := -αMinus ^ 2 - Real.pi ^ 2 / 4
        have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
        have hm2 : 0 ≤ αMinus ^ 2 := sq_nonneg αMinus
        have hs₀_mem : s₀ ∈ Set.Ioo (-αPlus ^ 2) 0 :=
          ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
        have hs₀_lt : s₀ < -αMinus ^ 2 := by dsimp [s₀]; linarith
        have hw : Real.sqrt (-s₀ - αMinus ^ 2) = Real.pi / 2 := by
          rw [show -s₀ - αMinus ^ 2 = (Real.pi / 2) ^ 2 by dsimp [s₀]; ring,
            Real.sqrt_sq (by linarith [Real.pi_pos])]
        have hv_pos : 0 < Real.sqrt (s₀ + αPlus ^ 2) := Real.sqrt_pos.mpr (by linarith [hs₀_mem.1])
        refine ⟨s₀, hs₀_mem, ?_⟩
        rw [invMgfPlusAnalyticCont_of_ne hs₀_lt.ne, invMgfPlusAnalytic_of_neg (by linarith), hw,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        have ht1 := div_neg_of_pos_of_neg (sq_pos_of_pos hαMinus) (by linarith : s₀ +
          αMinus ^ 2 < 0)
        have ht2 := div_neg_of_neg_of_pos (by linarith [hs₀_mem.2] : s₀ * 1 < 0)
          (mul_pos (half_pos Real.pi_pos) hv_pos)
        simp only [mul_zero, add_zero, mul_one] at ht1 ht2 ⊢
        linarith
    obtain ⟨s₀, hs₀_mem, hs₀_neg⟩ := hneg
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Ioo hs₀_mem.2.le
      (hcont.mono fun t ht ↦ lt_of_lt_of_le hs₀_mem.1 ht.1) ⟨hs₀_neg, by linarith⟩
    exact ⟨s, ⟨lt_trans hs₀_mem.1 hs_mem.1, hs_mem.2⟩, hs_eq⟩

/-- Existence of a genuine root of both `invMgfPlusAnalytic αMinus αPlus` and its analytic
continuation `invMgfPlusAnalyticCont αMinus αPlus` in $(-\alpha_+^2, 0)$ for all
$0 < \alpha_- \le \alpha_+$ (Appendix D). -/
theorem exists_root_invMgfPlusAnalytic_swap {αPlus αMinus : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) :
    ∃ s ∈ Set.Ioo (-αPlus ^ 2) 0,
      invMgfPlusAnalytic αMinus αPlus s = 0 ∧
        invMgfPlusAnalyticCont αMinus αPlus s = 0 := by
  obtain ⟨s, hs, hroot⟩ := exists_root_invMgfPlusAnalyticCont_swap hαMinus hα
  refine ⟨s, hs, ?_, hroot⟩
  by_cases h : s = -αMinus ^ 2
  · rw [h, invMgfPlusAnalytic_of_nonneg (by ring_nf; exact le_rfl), invMgfPlusOrigin_eq]
    simp [add_neg_cancel, neg_add_cancel]
  · rwa [← invMgfPlusAnalyticCont_of_ne h]

/-- Largest real pole $s_-^* \in (-\alpha_+^2, 0)$ of $\phi_-(s \mid 0)$ when
$0 < \alpha_- \le \alpha_+$ (and $0$ outside that regime). -/
def realPoleMinus (αPlus αMinus : ℝ) : ℝ :=
  if 0 < αMinus ∧ αMinus ≤ αPlus then
    sSup {s ∈ Set.Ioo (-αPlus ^ 2) 0 | invMgfPlusAnalyticCont αMinus αPlus s = 0}
  else 0

private lemma realPoleMinus_eq_sSup {αPlus αMinus : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) :
    realPoleMinus αPlus αMinus =
      sSup {s ∈ Set.Ioo (-αPlus ^ 2) 0 | invMgfPlusAnalyticCont αMinus αPlus s = 0} :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hαMinus, hα⟩ h

private lemma realPoleMinus_rootSet_props {αPlus αMinus : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) :
    let S := {s ∈ Set.Ioo (-αPlus ^ 2) 0 | invMgfPlusAnalyticCont αMinus αPlus s = 0}
    S.Nonempty ∧ BddAbove S ∧ ∃ c < (0 : ℝ), ∀ s ∈ S, s ≤ c := by
  intro S
  have hαPlus : 0 < αPlus := lt_of_lt_of_le hαMinus hα
  obtain ⟨s₀, hs₀, hroot₀⟩ := exists_root_invMgfPlusAnalyticCont_swap hαMinus hα
  have hcont0 : ContinuousAt (invMgfPlusAnalyticCont αMinus αPlus) 0 :=
    (continuousOn_invMgfPlusAnalyticCont hαMinus hα).continuousAt
      (Ioi_mem_nhds (neg_lt_zero.mpr (sq_pos_of_pos hαPlus)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont0 (1 / 2) (by norm_num)
  have hc_neg : -min (δ / 2) (αPlus ^ 2 / 2) < 0 :=
    neg_lt_zero.mpr (lt_min (half_pos hδ_pos) (by positivity))
  refine ⟨⟨s₀, hs₀, hroot₀⟩, ⟨0, fun _ h ↦ h.1.2.le⟩, -min (δ / 2) (αPlus ^ 2 / 2), hc_neg,
    fun s ⟨hs_mem, hroot⟩ ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hval := hδ (show dist s 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_neg hs_mem.2]
    linarith [min_le_left (δ / 2) (αPlus ^ 2 / 2)])
  rw [invMgfPlusAnalyticCont_zero hαMinus.ne', Real.dist_eq, hroot, zero_sub, abs_neg, abs_one]
    at hval
  linarith

theorem realPoleMinus_mem_Ioo {αPlus αMinus : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) :
    realPoleMinus αPlus αMinus ∈ Set.Ioo (-αPlus ^ 2) 0 := by
  rw [realPoleMinus_eq_sSup hαMinus hα]
  obtain ⟨⟨s₀, hs₀, hroot₀⟩, hbdd, c, hc_neg, hc⟩ := realPoleMinus_rootSet_props hαMinus hα
  exact ⟨lt_of_lt_of_le hs₀.1 (le_csSup hbdd ⟨hs₀, hroot₀⟩),
    lt_of_le_of_lt (csSup_le ⟨s₀, hs₀, hroot₀⟩ hc) hc_neg⟩

theorem invMgfPlusAnalyticCont_realPoleMinus {αPlus αMinus : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) :
    invMgfPlusAnalyticCont αMinus αPlus (realPoleMinus αPlus αMinus) = 0 := by
  have hmem := realPoleMinus_mem_Ioo hαMinus hα
  rw [realPoleMinus_eq_sSup hαMinus hα] at hmem ⊢
  set S := {s ∈ Set.Ioo (-αPlus ^ 2) 0 | invMgfPlusAnalyticCont αMinus αPlus s = 0}
  obtain ⟨hne, hbdd, _⟩ := realPoleMinus_rootSet_props hαMinus hα
  have hcont : ContinuousAt (invMgfPlusAnalyticCont αMinus αPlus) (sSup S) :=
    (continuousOn_invMgfPlusAnalyticCont hαMinus hα).continuousAt (Ioi_mem_nhds hmem.1)
  by_contra hne0
  obtain ⟨t, htne, htS⟩ :=
    mem_closure_iff_nhds.mp (csSup_mem_closure hne hbdd) _ (hcont.eventually_ne hne0)
  exact htne htS.2

theorem invMgfPlusAnalytic_realPoleMinus {αPlus αMinus : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus ≤ αPlus) :
    invMgfPlusAnalytic αMinus αPlus (realPoleMinus αPlus αMinus) = 0 := by
  have hroot := invMgfPlusAnalyticCont_realPoleMinus hαMinus hα
  by_cases h : realPoleMinus αPlus αMinus = -αMinus ^ 2
  · rw [h, invMgfPlusAnalytic_of_nonneg (by ring_nf; exact le_rfl), invMgfPlusOrigin_eq]
    simp [add_neg_cancel, neg_add_cancel]
  · rwa [← invMgfPlusAnalyticCont_of_ne h]

/-- Strict pole ordering $s_-^* < s_+^*$ whenever $0 < \alpha_- < \alpha_+$ (Appendix D). -/
theorem realPoleMinus_lt_realPolePlus {αPlus αMinus : ℝ}
    (hαMinus : 0 < αMinus) (hα : αMinus < αPlus) :
    realPoleMinus αPlus αMinus < realPolePlus αPlus αMinus := by
  have hαPlus : 0 < αPlus := lt_trans hαMinus hα
  set sp := realPolePlus αPlus αMinus
  have hsp_mem := realPolePlus_mem_Ioo hαMinus hα.le
  have hsp_nonneg : ∀ s ∈ Set.Ico sp 0, 0 ≤ invMgfPlusOrigin αPlus αMinus s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · exact (invMgfPlusOrigin_realPolePlus hαMinus hα.le).ge
    · by_contra hneg; push Not at hneg
      have hcont : ContinuousOn (invMgfPlusOrigin αPlus αMinus) (Set.Icc s 0) := fun t ht ↦
        (hasDerivAt_invMgfPlusOrigin (by nlinarith only [ht.1, hs.1, hsp_mem.1, hαMinus, hα])
          (by linarith [ht.1, hs.1, hsp_mem.1])).continuousAt.continuousWithinAt
      have h0 : invMgfPlusOrigin αPlus αMinus 0 = 1 := invMgfPlusOrigin_zero hαPlus.ne'
      obtain ⟨s', hs'_mem, hs'_eq⟩ := intermediate_value_Ioo hs.2.le hcont ⟨hneg, by linarith⟩
      have heq := (eq_realPolePlus_iff hαMinus hα.le (by linarith [hsp_mem.1, hs'_mem.1])).mp hs'_eq
      linarith [hs'_mem.1]
  have hswap_pos : ∀ s ∈ Set.Ico sp 0, 0 < invMgfPlusAnalyticCont αMinus αPlus s := fun s hs ↦ by
    have hs_gt : -αMinus ^ 2 < s := lt_of_lt_of_le hsp_mem.1 hs.1
    rw [invMgfPlusAnalyticCont_eq_of_gt hs_gt]
    exact lt_of_le_of_lt (hsp_nonneg s hs)
      (invMgfPlusOrigin_lt_invMgfMinusOrigin hαMinus hα ⟨hs_gt, hs.2⟩)
  obtain ⟨hne, _, _⟩ := realPoleMinus_rootSet_props hαMinus hα.le
  have hle : realPoleMinus αPlus αMinus ≤ sp := by
    rw [realPoleMinus_eq_sSup hαMinus hα.le]
    refine csSup_le hne fun s ⟨hs_mem, hroot⟩ ↦ ?_
    by_contra hgt; push Not at hgt
    exact absurd hroot (hswap_pos s ⟨hgt.le, hs_mem.2⟩).ne'
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hroot := invMgfPlusAnalyticCont_realPoleMinus hαMinus hα.le
  rw [heq] at hroot
  exact (hswap_pos sp ⟨le_rfl, hsp_mem.2⟩).ne' hroot

/-- Merging of the two real poles $s_-^* = s_+^*$ in the symmetric case $\alpha_- = \alpha_+$. -/
theorem realPoleMinus_eq_realPolePlus_of_eq {α : ℝ} (hα : 0 < α) :
    realPoleMinus α α = realPolePlus α α := by
  rw [realPoleMinus_eq_sSup hα le_rfl]
  have heq : {s ∈ Set.Ioo (-α ^ 2) 0 | invMgfPlusAnalyticCont α α s = 0} =
      {realPolePlus α α} := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs_mem, hroot⟩
      rw [invMgfPlusAnalyticCont_eq_of_gt hs_mem.1] at hroot
      exact (eq_realPolePlus_iff hα le_rfl hs_mem.1).mp hroot
    · rintro rfl
      refine ⟨realPolePlus_mem_Ioo hα le_rfl, ?_⟩
      rw [invMgfPlusAnalyticCont_eq_of_gt (realPolePlus_mem_Ioo hα le_rfl).1]
      exact invMgfPlusOrigin_realPolePlus hα le_rfl
  rw [heq, csSup_singleton]

/-- Strict pole ordering $s_-^* < s_+^*$ at MFPT-optimal rates for $0 < p < 1/2$ (Appendix D). -/
theorem realPoleMinus_optimalMfpt_lt_realPolePlus {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    realPoleMinus (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p) <
      realPolePlus (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p) :=
  realPoleMinus_lt_realPolePlus (optimalMfptRates_spec hp0 (by linarith)).2.1
    (optimalMfptAlphaMinus_lt_optimalMfptAlphaPlus hp0 hp_half)

/-- Merging of poles $s_-^* = s_+^*$ at maximum uncertainty $p = 1/2$ (Appendix D). -/
theorem realPoleMinus_optimalMfpt_half :
    realPoleMinus (optimalMfptAlphaPlus (1 / 2)) (optimalMfptAlphaMinus (1 / 2)) =
      realPolePlus (optimalMfptAlphaPlus (1 / 2)) (optimalMfptAlphaMinus (1 / 2)) := by
  obtain ⟨h1, h2⟩ := optimalMfptRates_half
  rw [h1, h2]
  exact realPoleMinus_eq_realPolePlus_of_eq (by linarith [optimalHomogeneousRate_mem_Ioo.1])

private lemma invMgfPlusAnalyticCont_pos_lt {a b s s₂ : ℝ}
    (hs_ge : s₂ ≤ s) (hs_lt : s < -b ^ 2) (hs0 : s < 0)
    (hw₂_lt : Real.sqrt (-s₂) < Real.pi / 2) (hC_pos : 0 < Real.cos (Real.sqrt (-s₂)))
    (hv₂_pos : 0 < Real.sqrt (a ^ 2 + s₂))
    (hv₂_ge : 4 * (-s₂) / Real.cos (Real.sqrt (-s₂)) ≤ Real.sqrt (a ^ 2 + s₂))
    (hb2_lt : b ^ 2 < Real.cos (Real.sqrt (-s₂)) / 2) :
    0 < invMgfPlusAnalyticCont b a s := by
  set C := Real.cos (Real.sqrt (-s₂))
  rw [invMgfPlusAnalyticCont_eq_cos_of_lt hs_lt]
  set w := Real.sqrt (-s - b ^ 2)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hw_le : w ≤ Real.sqrt (-s₂) := Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  have hw_lt_pi : w < Real.pi := lt_of_le_of_lt hw_le (by linarith [Real.pi_pos])
  have hcos_ge : C ≤ Real.cos w :=
    Real.strictAntiOn_cos.antitoneOn ⟨hw_pos.le, hw_lt_pi.le⟩
      ⟨Real.sqrt_nonneg _, by linarith [Real.pi_pos]⟩ hw_le
  have h1cos_nn : 0 ≤ (1 - Real.cos w) / w ^ 2 := by
    have h1 := sub_nonneg.mpr (Real.cos_le_one w); positivity
  have h1cos_le : (1 - Real.cos w) / w ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hw_pos)]; linarith [Real.one_sub_sq_div_two_le_cos (x := w)]
  have ht2 : b ^ 2 * ((1 - Real.cos w) / w ^ 2) ≤ C / 4 := by
    have hmul := mul_le_mul (le_of_lt hb2_lt) h1cos_le h1cos_nn (by positivity)
    linarith
  have hv_ge : Real.sqrt (a ^ 2 + s₂) ≤ Real.sqrt (s + a ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsin_nn : 0 ≤ Real.sin w / w :=
    div_nonneg (Real.sin_pos_of_pos_of_lt_pi hw_pos hw_lt_pi).le hw_pos.le
  have hsin_le1 : Real.sin w / w ≤ 1 := (div_le_one hw_pos).mpr (Real.sin_le hw_pos.le)
  have hs2_frac : -s / Real.sqrt (s + a ^ 2) ≤ C / 4 := by
    have h1 : -s / Real.sqrt (s + a ^ 2) ≤ -s₂ / Real.sqrt (a ^ 2 + s₂) :=
      div_le_div₀ (by linarith) (by linarith) hv₂_pos hv_ge
    have h2 : -s₂ / Real.sqrt (a ^ 2 + s₂) ≤ C / 4 := by
      rw [div_le_iff₀ hv₂_pos]
      have hmul := mul_le_mul_of_nonneg_left hv₂_ge (by positivity : 0 ≤ C / 4)
      have heqC : C / 4 * (4 * (-s₂) / C) = -s₂ := by field_simp [hC_pos.ne']
      linarith
    linarith
  have ht3 : -(s / Real.sqrt (s + a ^ 2)) * (Real.sin w / w) ≤ C / 4 := by
    have hnonneg : 0 ≤ -s / Real.sqrt (s + a ^ 2) :=
      div_nonneg (by linarith) (hv₂_pos.trans_le hv_ge).le
    have hmul := mul_le_mul hs2_frac hsin_le1 hsin_nn (by positivity)
    rw [show -(s / Real.sqrt (s + a ^ 2)) = -s / Real.sqrt (s + a ^ 2) by ring]
    linarith
  rw [neg_mul] at ht3
  linarith

private lemma invMgfPlusAnalyticCont_pos_gt {a b s : ℝ}
    (hs_gt : -b ^ 2 < s) (hs0 : s < 0) (hb2 : b ^ 2 < 1 / 8) (ha4 : 4 ≤ a) :
    0 < invMgfPlusAnalyticCont b a s := by
  rw [invMgfPlusAnalyticCont_eq_of_gt hs_gt, invMgfPlusOrigin_eq_one_add (by linarith)]
  set u := Real.sqrt (s + b ^ 2); set v := Real.sqrt (s + a ^ 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu_lt1 : u < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have hv_ge : 3 ≤ v := Real.le_sqrt_of_sq_le (by nlinarith only [ha4, hs_gt, hb2])
  have hsinh_le : Real.sinh u / u ≤ 2 := by
    rw [div_le_iff₀ hu_pos]
    have h1 := sinh_le_cubic_of_le_one hu_pos.le hu_lt1.le
    have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu_pos, hu_lt1]
    have h2 : u ^ 3 ≤ u := by nlinarith only [hu_pos, hu2]
    linarith
  have hcosh_le : (Real.cosh u - 1) / u ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hu_pos)]
    have h2 := Real.cosh_two_mul (u / 2)
    have hsq := Real.cosh_sq_sub_sinh_sq (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h2
    have hc2 : Real.cosh u - 1 = 2 * Real.sinh (u / 2) ^ 2 := by linarith
    have hs2 := sinh_le_cubic_of_le_one (by linarith : 0 ≤ u / 2) (by linarith)
    have hhalf : 0 < u / 2 := by linarith
    have hu2 : (u / 2) ^ 2 ≤ 1 := by nlinarith only [hhalf, hu_lt1]
    have hu3 : (u / 2) ^ 3 ≤ u / 2 := by nlinarith only [hhalf, hu2]
    have hle : Real.sinh (u / 2) ≤ u := by linarith
    have hsq_le : Real.sinh (u / 2) ^ 2 ≤ u ^ 2 :=
      pow_le_pow_left₀ (Real.sinh_pos_iff.mpr hhalf).le hle 2
    linarith
  have ht1 : -2 * b ^ 2 ≤ s * ((Real.cosh u - 1) / u ^ 2) := by
    have := mul_le_mul_of_nonpos_left hcosh_le hs0.le; linarith
  have hsv_ge : -b ^ 2 / 3 ≤ s / v := by
    have h1 : -b ^ 2 / 3 ≤ -b ^ 2 / v := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg b) (by positivity) hv_ge
    linarith [div_le_div_of_nonneg_right hs_gt.le (by positivity : 0 ≤ v)]
  have hsin_nn : 0 ≤ Real.sinh u / u := div_nonneg (Real.sinh_pos_iff.mpr hu_pos).le hu_pos.le
  have ht2 : -b ^ 2 * (2 / 3) ≤ (s / v) * (Real.sinh u / u) := by
    have h1 := mul_le_mul_of_nonneg_right hsv_ge hsin_nn
    have h2 := mul_le_mul_of_nonpos_left hsinh_le
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg b)) (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  linarith

/-- Convergence of the subdominant pole $s_-^*(p) \to -\pi^2/4$ as $p \to 0^+$ (Appendix D). -/
theorem tendsto_realPoleMinus_optimalMfpt :
    Tendsto (fun p ↦ realPoleMinus (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p))
      (𝓝[>] 0) (𝓝 (-Real.pi ^ 2 / 4)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set δ := min (ε / 2) 1
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  set s₁ := -Real.pi ^ 2 / 4 - δ
  set s₂ := -Real.pi ^ 2 / 4 + δ
  have hpi_gt := Real.pi_gt_three
  have hs₂_neg : s₂ < 0 := by dsimp [s₂]; nlinarith only [hpi_gt, hδ_le1]
  have hw₂_lt : Real.sqrt (-s₂) < Real.pi / 2 := by
    rw [Real.sqrt_lt' (by linarith [Real.pi_pos])]; dsimp [s₂]; nlinarith only [hpi_gt, hδ_pos]
  have hcos₂_pos : 0 < Real.cos (Real.sqrt (-s₂)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.sqrt_nonneg (-s₂), Real.pi_pos], hw₂_lt⟩
  set C := Real.cos (Real.sqrt (-s₂))
  set R := max 4 (max (2 * (-s₁)) ((4 * (-s₂) / C) ^ 2 + (-s₂) + 1))
  obtain ⟨hap_top, hbm_zero⟩ := tendsto_optimalMfptRates_limits
  have hbm2 : Tendsto (fun p ↦ optimalMfptAlphaMinus p ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hbm_zero.pow 2
  have hthr_pos : 0 < min (δ / 2) (min (1 / 8) (C / 2)) :=
    lt_min (half_pos hδ_pos) (lt_min (by norm_num) (half_pos hcos₂_pos))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    hap_top.eventually_ge_atTop R, hbm2.eventually (eventually_lt_nhds hthr_pos)]
    with p hp haR hb2
  set a := optimalMfptAlphaPlus p; set b := optimalMfptAlphaMinus p
  have hb_pos : 0 < b := (optimalMfptRates_spec hp.1 (by linarith [hp.2])).2.1
  have hb_lt_a : b < a := optimalMfptAlphaMinus_lt_optimalMfptAlphaPlus hp.1 hp.2
  have ha4 : 4 ≤ a := (le_max_left _ _).trans haR
  have ha_sq_s1 : 2 * (-s₁) ≤ a ^ 2 := by
    have h := ((le_max_left _ _).trans (le_max_right _ _)).trans haR
    nlinarith only [h, ha4]
  have hv₂_ge : 4 * (-s₂) / C ≤ Real.sqrt (a ^ 2 + s₂) := by
    apply Real.le_sqrt_of_sq_le
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans haR
    nlinarith only [h, ha4, hs₂_neg]
  have hv₂_pos : 0 < Real.sqrt (a ^ 2 + s₂) :=
    lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (neg_pos.mpr hs₂_neg)) hcos₂_pos) hv₂_ge
  have hb2_lt1 : b ^ 2 < δ / 2 := lt_of_lt_of_le hb2 (min_le_left _ _)
  have hb2_lt8 : b ^ 2 < 1 / 8 := lt_of_lt_of_le hb2 ((min_le_right _ _).trans (min_le_left _ _))
  have hb2_ltC : b ^ 2 < C / 2 := lt_of_lt_of_le hb2 ((min_le_right _ _).trans (min_le_right _ _))
  have hs₁_gt_a : -a ^ 2 < s₁ := by linarith
  have hs₁_lt_b : s₁ < -b ^ 2 := by dsimp [s₁]; nlinarith only [hpi_gt, hδ_pos, hb2_lt8]
  have hs₁_neg : invMgfPlusAnalyticCont b a s₁ < 0 := by
    rw [invMgfPlusAnalyticCont_eq_cos_of_lt hs₁_lt_b]
    set w₁ := Real.sqrt (-s₁ - b ^ 2)
    have hw₁_gt : Real.pi / 2 < w₁ := Real.lt_sqrt_of_sq_lt
      (by dsimp [s₁]; linarith [hb2_lt1, show (Real.pi / 2) ^ 2 = Real.pi ^ 2 / 4 by ring])
    have hw₁_lt : w₁ < Real.pi := by
      rw [Real.sqrt_lt' Real.pi_pos]; dsimp [s₁]; nlinarith only [hpi_gt, hδ_le1, sq_nonneg b]
    have hcos_neg := Real.cos_neg_of_pi_div_two_lt_of_lt hw₁_gt (by linarith [Real.pi_pos])
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hw₁_lt
    have hv₁_pos : 0 < Real.sqrt (s₁ + a ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have ht2 : 0 ≤ b ^ 2 * ((1 - Real.cos w₁) / w₁ ^ 2) :=
      mul_nonneg (sq_nonneg b) (div_nonneg (sub_nonneg.mpr (Real.cos_le_one w₁)) (sq_nonneg w₁))
    have ht3 : (s₁ / Real.sqrt (s₁ + a ^ 2)) * (Real.sin w₁ / w₁) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by dsimp [s₁]; nlinarith only [hpi_gt, hδ_pos])
        hv₁_pos) (div_pos hsin_pos (by linarith [Real.pi_pos]))
    linarith
  have hs_ge_pos : ∀ s ∈ Set.Ico s₂ 0, 0 < invMgfPlusAnalyticCont b a s := fun s hs ↦ by
    rcases lt_trichotomy s (-b ^ 2) with hlt | heq | hgt
    · exact invMgfPlusAnalyticCont_pos_lt hs.1 hlt hs.2 hw₂_lt hcos₂_pos hv₂_pos hv₂_ge hb2_ltC
    · subst heq; rw [invMgfPlusAnalyticCont_self]
      have hrt : 3 ≤ Real.sqrt (a ^ 2 - b ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith only [ha4, hb2_lt8])
      have ht2 : b ^ 2 / Real.sqrt (a ^ 2 - b ^ 2) ≤ 1 / 24 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    · exact invMgfPlusAnalyticCont_pos_gt hgt hs.2 hb2_lt8 ha4
  have hcont : ContinuousOn (invMgfPlusAnalyticCont b a) (Set.Icc s₁ s₂) :=
    (continuousOn_invMgfPlusAnalyticCont hb_pos hb_lt_a.le).mono fun s hs ↦
      lt_of_lt_of_le hs₁_gt_a hs.1
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Ioo (by dsimp [s₁, s₂]; linarith : s₁ ≤ s₂)
    hcont ⟨hs₁_neg, hs_ge_pos s₂ ⟨le_rfl, hs₂_neg⟩⟩
  set S := {s ∈ Set.Ioo (-a ^ 2) 0 | invMgfPlusAnalyticCont b a s = 0}
  have hs₀_in : s₀ ∈ S := ⟨⟨lt_trans hs₁_gt_a hs₀_mem.1, lt_trans hs₀_mem.2 hs₂_neg⟩, hs₀_eq⟩
  obtain ⟨_, hbdd, _⟩ := realPoleMinus_rootSet_props hb_pos hb_lt_a.le
  have hrm_eq : realPoleMinus a b = sSup S := realPoleMinus_eq_sSup hb_pos hb_lt_a.le
  have hlb : s₁ < realPoleMinus a b := by
    rw [hrm_eq]; exact lt_of_lt_of_le hs₀_mem.1 (le_csSup hbdd hs₀_in)
  have hub : realPoleMinus a b ≤ s₂ := by
    rw [hrm_eq]
    refine csSup_le ⟨s₀, hs₀_in⟩ fun s ⟨hs_mem, hroot⟩ ↦ ?_
    by_contra hgt; push Not at hgt
    exact absurd hroot (hs_ge_pos s ⟨hgt.le, hs_mem.2⟩).ne'
  dsimp only [s₁, s₂] at hlb hub
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Part 2: Standard Deviation Minimisation and Regularisation (Sections 4.2–4.3) -/

/-- Optimal right resetting inverse length scale $\widehat{\alpha}_+(p)$ minimizing the
ensemble standard deviation $\sigma_\tau$ for $p \in (0, 1)$ (and $0$ outside). -/
def optimalStdAlphaPlus (p : ℝ) : ℝ :=
  if h : 0 < p ∧ p < 1 then (exists_globalMin_stdEnsemble h.1 h.2).choose else 0

/-- Optimal left resetting inverse length scale $\widehat{\alpha}_-(p)$ minimizing the
ensemble standard deviation $\sigma_\tau$ for $p \in (0, 1)$ (and $0$ outside). -/
def optimalStdAlphaMinus (p : ℝ) : ℝ :=
  if h : 0 < p ∧ p < 1 then
    (exists_globalMin_stdEnsemble h.1 h.2).choose_spec.2.choose else 0

/-- Minimum ensemble first passage time standard deviation $\widehat{\sigma}_\tau(p)$ evaluated
at $(\widehat{\alpha}_+(p), \widehat{\alpha}_-(p))$. -/
def optimalStd (p : ℝ) : ℝ :=
  stdEnsemble p (optimalStdAlphaPlus p) (optimalStdAlphaMinus p)

/-- Ensemble mean first passage time $\widehat{\tau}^{(1)}(p)$ evaluated at the standard-deviation
minimizers $(\widehat{\alpha}_+(p), \widehat{\alpha}_-(p))$. -/
def mfptAtOptimalStd (p : ℝ) : ℝ :=
  mfptEnsemble p (optimalStdAlphaPlus p) (optimalStdAlphaMinus p)

theorem optimalStd_def (p : ℝ) :
    optimalStd p = stdEnsemble p (optimalStdAlphaPlus p) (optimalStdAlphaMinus p) := by rfl

theorem mfptAtOptimalStd_def (p : ℝ) :
    mfptAtOptimalStd p = mfptEnsemble p (optimalStdAlphaPlus p) (optimalStdAlphaMinus p) := by rfl

/-- Positivity, global optimality, and first-order stationarity (`eq:STD-opt`) for
$(\widehat{\alpha}_+(p), \widehat{\alpha}_-(p))$ when $p \in (0, 1)$. -/
theorem optimalStdRates_spec {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < optimalStdAlphaPlus p ∧ 0 < optimalStdAlphaMinus p ∧
      (∀ a > 0, ∀ b > 0, optimalStd p ≤ stdEnsemble p a b) ∧
      deriv (fun x ↦ stdEnsemble p x (optimalStdAlphaMinus p)) (optimalStdAlphaPlus p) = 0 ∧
      deriv (fun y ↦ stdEnsemble p (optimalStdAlphaPlus p) y) (optimalStdAlphaMinus p) = 0 := by
  have ha : optimalStdAlphaPlus p = (exists_globalMin_stdEnsemble hp0 hp1).choose := by
    rw [optimalStdAlphaPlus]
    split_ifs with h
    · rfl
    · exact absurd ⟨hp0, hp1⟩ h
  have hb : optimalStdAlphaMinus p =
      (exists_globalMin_stdEnsemble hp0 hp1).choose_spec.2.choose := by
    rw [optimalStdAlphaMinus]
    split_ifs with h
    · rfl
    · exact absurd ⟨hp0, hp1⟩ h
  rw [optimalStd_def, ha, hb]
  exact ⟨(exists_globalMin_stdEnsemble hp0 hp1).choose_spec.1,
    (exists_globalMin_stdEnsemble hp0 hp1).choose_spec.2.choose_spec.1,
    (exists_globalMin_stdEnsemble hp0 hp1).choose_spec.2.choose_spec.2⟩

/-- Global upper bound $\widehat{\sigma}_\tau(p) \le \sigma_\tau(p; a, b)$ for all $a, b > 0$ and
$p \in (0, 1)$. -/
theorem optimalStd_le {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hb : 0 < b) :
    optimalStd p ≤ stdEnsemble p a b :=
  (optimalStdRates_spec hp0 hp1).2.2.1 a ha b hb

private lemma cosh_sinh_taylor5 {t : ℝ} (ht : |t| ≤ 1) :
    |Real.cosh t - (1 + t ^ 2 / 2 + t ^ 4 / 24)| ≤ |t| ^ 5 / 100 ∧
      |Real.sinh t - (t + t ^ 3 / 6)| ≤ |t| ^ 5 / 100 := by
  have h1 := Real.exp_bound (n := 5) ht (by norm_num)
  have h2 := Real.exp_bound (n := 5) (by rwa [abs_neg]) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ,
    Nat.factorial_zero, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, pow_zero, pow_one,
    div_one, zero_add] at h1 h2
  norm_num at h1 h2
  have hc : Real.cosh t - (1 + t ^ 2 / 2 + t ^ 4 / 24) =
      ((Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)) +
        (Real.exp (-t) - (1 + (-t) + t ^ 2 / 2 + (-t) ^ 3 / 6 + (-t) ^ 4 / 24))) / 2 := by
    rw [Real.cosh_eq]; ring
  have hs : Real.sinh t - (t + t ^ 3 / 6) =
      ((Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)) -
        (Real.exp (-t) - (1 + (-t) + t ^ 2 / 2 + (-t) ^ 3 / 6 + (-t) ^ 4 / 24))) / 2 := by
    rw [Real.sinh_eq]; ring
  refine ⟨?_, ?_⟩
  · rw [hc, abs_div, abs_two]
    linarith [abs_add_le (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24))
      (Real.exp (-t) - (1 + (-t) + t ^ 2 / 2 + (-t) ^ 3 / 6 + (-t) ^ 4 / 24))]
  · rw [hs, abs_div, abs_two]
    linarith [abs_sub (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24))
      (Real.exp (-t) - (1 + (-t) + t ^ 2 / 2 + (-t) ^ 3 / 6 + (-t) ^ 4 / 24))]

private lemma secondMomentPlus_split {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    secondMomentPlus α β =
      (Real.cosh (2 * α) - 2 * Real.cosh α + 1 - α * Real.sinh α) / α ^ 4 +
      ((2 * α * Real.sinh (2 * α) - 3 * α * Real.sinh α - α ^ 2 * Real.cosh α) / α ^ 4) / β +
      ((Real.cosh (2 * α) - 1) / α ^ 2) / β ^ 2 +
      (Real.sinh α / α) / β ^ 3 := by
  rw [secondMomentPlus_def, Real.sinh_two_mul]
  field_simp [hα, hβ]
  ring

private lemma tendsto_sm_t1 :
    Tendsto (fun x : ℝ ↦ (Real.cosh (2 * x) - 2 * Real.cosh x + 1 - x * Real.sinh x) / x ^ 4)
      (𝓝[>] 0) (𝓝 (5 / 12)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    nhdsWithin_le_nhds (eventually_lt_nhds hε)] with x hx hxε
  obtain ⟨hc1, hs1⟩ := cosh_sinh_taylor5 (show |x| ≤ 1 by rw [abs_of_pos hx.1]; linarith [hx.2])
  obtain ⟨hc2, _⟩ := cosh_sinh_taylor5 (show |2 * x| ≤ 1 by
    rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2])
  rw [abs_of_pos hx.1] at hc1 hs1
  rw [abs_of_pos (by linarith [hx.1] : 0 < 2 * x)] at hc2
  set e1 := Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24)
  set e2 := Real.cosh (2 * x) - (1 + (2 * x) ^ 2 / 2 + (2 * x) ^ 4 / 24)
  set d1 := Real.sinh x - (x + x ^ 3 / 6)
  have hid : (Real.cosh (2 * x) - 2 * Real.cosh x + 1 - x * Real.sinh x) / x ^ 4 - 5 / 12 =
      (e2 - 2 * e1 - x * d1) / x ^ 4 := by dsimp [e1, e2, d1]; field_simp [hx.1.ne']; ring
  have h5 : x ^ 6 ≤ x ^ 5 := by
    calc x ^ 6 = x ^ 5 * x := by ring
      _ ≤ x ^ 5 * 1 := mul_le_mul_of_nonneg_left (by linarith [hx.2]) (pow_nonneg hx.1.le 5)
      _ = x ^ 5 := mul_one _
  have hxd1 : x * |d1| ≤ x ^ 5 / 100 := by
    calc x * |d1| ≤ x * (x ^ 5 / 100) := mul_le_mul_of_nonneg_left hs1 hx.1.le
      _ = x ^ 6 / 100 := by ring
      _ ≤ x ^ 5 / 100 := by linarith
  have he2 : |e2| ≤ 32 * x ^ 5 / 100 := by
    linarith [hc2, show (2 * x) ^ 5 = 32 * x ^ 5 by ring]
  have ht := abs_sub (e2 - 2 * e1) (x * d1)
  have ht' := abs_sub e2 (2 * e1)
  simp only [abs_mul, abs_two, abs_of_pos hx.1] at ht ht'
  have hbd : |e2 - 2 * e1 - x * d1| ≤ x ^ 5 := by linarith [pow_nonneg hx.1.le 5]
  rw [Real.dist_eq, hid, abs_div, abs_of_pos (pow_pos hx.1 4)]
  have hdiv : |e2 - 2 * e1 - x * d1| / x ^ 4 ≤ x := by
    rw [div_le_iff₀ (pow_pos hx.1 4)]
    linarith [show x * x ^ 4 = x ^ 5 by ring]
  linarith

private lemma tendsto_sm_t2 :
    Tendsto (fun x : ℝ ↦
      (2 * x * Real.sinh (2 * x) - 3 * x * Real.sinh x - x ^ 2 * Real.cosh x) / x ^ 4)
      (𝓝[>] 0) (𝓝 (5 / 3)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
    nhdsWithin_le_nhds (eventually_lt_nhds hε)] with x hx hxε
  obtain ⟨hc1, hs1⟩ := cosh_sinh_taylor5 (show |x| ≤ 1 by rw [abs_of_pos hx.1]; linarith [hx.2])
  obtain ⟨_, hs2⟩ := cosh_sinh_taylor5 (show |2 * x| ≤ 1 by
    rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2])
  rw [abs_of_pos hx.1] at hc1 hs1
  rw [abs_of_pos (by linarith [hx.1] : 0 < 2 * x)] at hs2
  set e1 := Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24)
  set d1 := Real.sinh x - (x + x ^ 3 / 6)
  set d2 := Real.sinh (2 * x) - (2 * x + (2 * x) ^ 3 / 6)
  have hid : (2 * x * Real.sinh (2 * x) - 3 * x * Real.sinh x - x ^ 2 * Real.cosh x) / x ^ 4 -
      5 / 3 = (2 * x * d2 - 3 * x * d1 - x ^ 2 * e1 - x ^ 6 / 24) / x ^ 4 := by
    dsimp [e1, d1, d2]; field_simp [hx.1.ne']; ring
  have h6 : x ^ 6 ≤ x ^ 5 := by
    calc x ^ 6 = x ^ 5 * x := by ring
      _ ≤ x ^ 5 * 1 := mul_le_mul_of_nonneg_left (by linarith [hx.2]) (pow_nonneg hx.1.le 5)
      _ = x ^ 5 := mul_one _
  have h7 : x ^ 7 ≤ x ^ 5 := by
    calc x ^ 7 = x ^ 6 * x := by ring
      _ ≤ x ^ 6 * 1 := mul_le_mul_of_nonneg_left (by linarith [hx.2]) (pow_nonneg hx.1.le 6)
      _ = x ^ 6 := mul_one _
      _ ≤ x ^ 5 := h6
  have hd2 : |d2| ≤ 32 * x ^ 5 / 100 := by linarith [hs2, show (2 * x) ^ 5 = 32 * x ^ 5 by ring]
  have hxd2 : 2 * x * |d2| ≤ 64 * x ^ 5 / 100 := by
    calc 2 * x * |d2| ≤ 2 * x * (32 * x ^ 5 / 100) :=
      mul_le_mul_of_nonneg_left hd2 (by linarith [hx.1])
      _ = 64 * x ^ 6 / 100 := by ring
      _ ≤ 64 * x ^ 5 / 100 := by linarith
  have hxd1 : 3 * x * |d1| ≤ 3 * x ^ 5 / 100 := by
    calc 3 * x * |d1| ≤ 3 * x * (x ^ 5 / 100) := mul_le_mul_of_nonneg_left hs1 (by linarith [hx.1])
      _ = 3 * x ^ 6 / 100 := by ring
      _ ≤ 3 * x ^ 5 / 100 := by linarith
  have hxe1 : x ^ 2 * |e1| ≤ x ^ 5 / 100 := by
    calc x ^ 2 * |e1| ≤ x ^ 2 * (x ^ 5 / 100) := mul_le_mul_of_nonneg_left hc1 (sq_nonneg x)
      _ = x ^ 7 / 100 := by ring
      _ ≤ x ^ 5 / 100 := by linarith
  have ht1 := abs_sub (2 * x * d2 - 3 * x * d1 - x ^ 2 * e1) (x ^ 6 / 24)
  have ht2 := abs_sub (2 * x * d2 - 3 * x * d1) (x ^ 2 * e1)
  have ht3 := abs_sub (2 * x * d2) (3 * x * d1)
  simp only [abs_mul, abs_div, abs_pow, abs_of_pos hx.1, abs_two,
    abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 24)] at ht1 ht2 ht3
  have hbd : |2 * x * d2 - 3 * x * d1 - x ^ 2 * e1 - x ^ 6 / 24| ≤ x ^ 5 := by
    linarith [pow_nonneg hx.1.le 5, h6]
  rw [Real.dist_eq, hid, abs_div, abs_of_pos (pow_pos hx.1 4)]
  have hdiv : |2 * x * d2 - 3 * x * d1 - x ^ 2 * e1 - x ^ 6 / 24| / x ^ 4 ≤ x := by
    rw [div_le_iff₀ (pow_pos hx.1 4)]
    linarith [show x * x ^ 4 = x ^ 5 by ring]
  linarith

private lemma tendsto_mfptPlus_and_secondMomentPlus_small_large {ι : Type*} {l : Filter ι}
    {α β : ι → ℝ} (hα_pos : ∀ᶠ i in l, 0 < α i) (hβ_pos : ∀ᶠ i in l, 0 < β i)
    (hα_zero : Tendsto α l (𝓝 0)) (hβ_top : Tendsto β l atTop) :
    Tendsto (fun i ↦ mfptPlus (α i) (β i)) l (𝓝 (1 / 2)) ∧
      Tendsto (fun i ↦ secondMomentPlus (α i) (β i)) l (𝓝 (5 / 12)) := by
  have hα_gt : Tendsto α l (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα_zero hα_pos
  have hα_ne0 : Tendsto α l (𝓝[≠] 0) :=
    hα_gt.mono_right (nhdsWithin_mono 0 fun _ h ↦ h.ne')
  have h2α_ne0 : Tendsto (fun i ↦ 2 * α i) l (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hα_zero.const_mul 2) (hα_pos.mono fun _ h ↦ (mul_pos two_pos h).ne')
  have hsinh_1 : Tendsto (fun i ↦ Real.sinh (α i) / α i) l (𝓝 1) :=
    tendsto_sinh_div_self_nhdsNE.comp hα_ne0
  have hcosh_half : Tendsto (fun i ↦ (Real.cosh (α i) - 1) / α i ^ 2) l (𝓝 (1 / 2)) :=
    tendsto_cosh_sub_one_div_sq_nhdsNE.comp hα_ne0
  have hcosh2_lim : Tendsto (fun i ↦ (Real.cosh (2 * α i) - 1) / α i ^ 2) l (𝓝 2) := by
    have h := (tendsto_cosh_sub_one_div_sq_nhdsNE.comp h2α_ne0).const_mul 4
    rw [show (4 : ℝ) * (1 / 2) = 2 by norm_num] at h
    refine h.congr' (hα_pos.mono fun i hi ↦ ?_)
    dsimp only [Function.comp_apply]; field_simp [hi.ne']; ring
  have hmfpt : Tendsto (fun i ↦ mfptPlus (α i) (β i)) l (𝓝 (1 / 2)) := by
    have h := hcosh_half.add (hsinh_1.div_atTop hβ_top)
    rw [add_zero] at h
    refine h.congr' (hα_pos.mono fun i hi ↦ ?_)
    dsimp only [Function.comp_apply]; rw [mfptPlus_def]; field_simp [hi.ne']; ring
  have h2m : Tendsto (fun i ↦ secondMomentPlus (α i) (β i)) l (𝓝 (5 / 12)) := by
    have htot := (((tendsto_sm_t1.comp hα_gt).add ((tendsto_sm_t2.comp hα_gt).div_atTop hβ_top)).add
      (hcosh2_lim.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hβ_top))).add
      (hsinh_1.div_atTop ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hβ_top))
    simp only [add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [hα_pos, hβ_pos] with i h1 h2
    exact (secondMomentPlus_split h1.ne' h2.ne').symm
  exact ⟨hmfpt, h2m⟩

private lemma secondMomentPlus_upper_bound {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ1 : 1 ≤ β) :
    secondMomentPlus β α ≤ 7 * Real.exp (2 * β) / (α ^ 3 * β) := by
  have hβ : 0 < β := by linarith
  have ha2 : α ^ 2 ≤ 1 := by nlinarith only [hα, hα1]
  have hb2 : 1 ≤ β ^ 2 := by nlinarith only [hβ1]
  have hβ_le_β3 : β ≤ β ^ 3 := by
    calc β = β * 1 := (mul_one _).symm
      _ ≤ β * β ^ 2 := mul_le_mul_of_nonneg_left hb2 hβ.le
      _ = β ^ 3 := by ring
  have he1 : Real.sinh β ≤ Real.exp β := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos β, Real.exp_pos (-β)]
  have hc1 : Real.cosh β ≤ Real.exp β := by
    rw [Real.cosh_eq]; have := Real.exp_le_exp.mpr (by linarith : -β ≤ β); linarith
  have he12 : Real.sinh β ≤ Real.exp (2 * β) := he1.trans (Real.exp_le_exp.mpr (by linarith))
  have hc2 : Real.cosh (2 * β) ≤ Real.exp (2 * β) := by
    rw [Real.cosh_eq]; have := Real.exp_le_exp.mpr (by linarith : -(2 * β) ≤ 2 * β); linarith
  have hc1_nn : 0 ≤ Real.cosh β := (Real.cosh_pos _).le
  have hs1_nn : 0 ≤ Real.sinh β := (Real.sinh_pos_iff.mpr hβ).le
  have ht1 : (α ^ 2 - β ^ 2) * α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hα.le
  have ht2 : (β ^ 2 - α ^ 2 * (α + 3)) * β * Real.sinh β ≤ β ^ 3 * Real.exp (2 * β) := by
    have hcoeff : β ^ 2 - α ^ 2 * (α + 3) ≤ β ^ 2 := by
      have : 0 ≤ α ^ 2 * (α + 3) := by positivity
      linarith
    calc (β ^ 2 - α ^ 2 * (α + 3)) * β * Real.sinh β
        ≤ β ^ 2 * β * Real.sinh β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hβ.le) hs1_nn
      _ = β ^ 3 * Real.sinh β := by ring
      _ ≤ β ^ 3 * Real.exp (2 * β) := mul_le_mul_of_nonneg_left he12 (by positivity)
  have ht3 : -(β ^ 2 + 2 * α - 4 * β * Real.sinh β) * α ^ 2 * Real.cosh β ≤
      4 * β ^ 3 * Real.exp (2 * β) := by
    have hcoeff : -(β ^ 2 + 2 * α - 4 * β * Real.sinh β) ≤ 4 * β * Real.sinh β := by
      have : 0 ≤ β ^ 2 + 2 * α := by positivity
      linarith
    have hsc : Real.sinh β * Real.cosh β ≤ Real.exp (2 * β) := by
      rw [show Real.exp (2 * β) = Real.exp β * Real.exp β by rw [two_mul, Real.exp_add]]
      exact mul_le_mul he1 hc1 hc1_nn (Real.exp_pos _).le
    calc -(β ^ 2 + 2 * α - 4 * β * Real.sinh β) * α ^ 2 * Real.cosh β
        ≤ (4 * β * Real.sinh β) * α ^ 2 * Real.cosh β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg α)) hc1_nn
      _ ≤ (4 * β * Real.sinh β) * 1 * Real.cosh β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (by positivity)) hc1_nn
      _ = 4 * β * (Real.sinh β * Real.cosh β) := by ring
      _ ≤ 4 * β * Real.exp (2 * β) := mul_le_mul_of_nonneg_left hsc (by positivity)
      _ ≤ 4 * β ^ 3 * Real.exp (2 * β) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have ht4 : (α ^ 2 + β ^ 2) * α * Real.cosh (2 * β) ≤ 2 * β ^ 3 * Real.exp (2 * β) := by
    have hcoeff : (α ^ 2 + β ^ 2) * α ≤ 2 * β ^ 3 := by
      calc (α ^ 2 + β ^ 2) * α ≤ (1 + β ^ 2) * 1 :=
            mul_le_mul (by linarith) hα1 hα.le (by positivity)
        _ ≤ 2 * β ^ 2 := by linarith
        _ ≤ 2 * β ^ 3 := by nlinarith only [hβ1, hb2]
    exact mul_le_mul hcoeff hc2 (Real.cosh_pos _).le (by positivity)
  have hnum : (α ^ 2 - β ^ 2) * α + (β ^ 2 - α ^ 2 * (α + 3)) * β * Real.sinh β -
      (β ^ 2 + 2 * α - 4 * β * Real.sinh β) * α ^ 2 * Real.cosh β +
      (α ^ 2 + β ^ 2) * α * Real.cosh (2 * β) ≤ 7 * β ^ 3 * Real.exp (2 * β) := by linarith
  rw [secondMomentPlus_def]
  refine (mul_le_mul_of_nonneg_left hnum (by positivity : 0 ≤ 1 / (α ^ 3 * β ^ 4))).trans_eq ?_
  field_simp [hα.ne', hβ.ne']

private lemma tendsto_testFamily_variance :
    let a : ℝ → ℝ := fun p ↦ (Real.sqrt (Real.sqrt (Real.log p⁻¹)))⁻¹
    let b : ℝ → ℝ := fun p ↦ Real.log p⁻¹ / 4
    Tendsto (fun p ↦ varianceEnsemble p (b p) (a p)) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  intro a b
  have hlog_top : Tendsto (fun p : ℝ ↦ Real.log p⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have ha_pos : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < a p :=
    (hlog_top.eventually_gt_atTop 1).mono fun _ hp ↦
      inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
  have hb_pos : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < b p :=
    (hlog_top.eventually_gt_atTop 4).mono fun _ hp ↦ by dsimp [b]; linarith
  have ha_zero : Tendsto a (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hlog_top))
  have hb_top : Tendsto b (𝓝[>] 0) atTop := hlog_top.atTop_div_const (by norm_num)
  obtain ⟨hmfpt_ab, h2m_ab⟩ := tendsto_mfptPlus_and_secondMomentPlus_small_large
    ha_pos hb_pos ha_zero hb_top
  have hp_2m : Tendsto (fun p : ℝ ↦ p * secondMomentPlus (b p) (a p)) (𝓝[>] 0) (𝓝 0) := by
    have hdecay : Tendsto (fun p : ℝ ↦ 7 * (Real.log p⁻¹ * Real.exp (-Real.log p⁻¹ / 2)))
        (𝓝[>] 0) (𝓝 0) := by
      have hlin := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (hlog_top.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul 14
      rw [mul_zero] at hlin
      exact hlin.congr fun p ↦ by dsimp only [Function.comp_apply]; rw [pow_one, neg_div]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, ha_pos, hb_pos] with p hp hap hbp
      have := (quenched_variance_lower_bounds hbp hap).1
      exact mul_nonneg hp.le (by linarith [sq_nonneg (mfptPlus (b p) (a p))])
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
        hlog_top.eventually_ge_atTop 4, ha_pos, hb_pos] with p hp hlog4 hap hbp
      have hap1 : a p ≤ 1 := inv_le_one_of_one_le₀
        (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith)))
      have hb1 : 1 ≤ b p := by dsimp [b]; linarith
      have h2m_ub := secondMomentPlus_upper_bound hap hap1 hb1
      have ha4_le : a p ^ 4 ≤ a p ^ 3 * b p := by
        calc a p ^ 4 = a p ^ 3 * a p := by ring
          _ ≤ a p ^ 3 * b p := mul_le_mul_of_nonneg_left (hap1.trans hb1) (pow_nonneg hap.le 3)
      have ha4_eq : a p ^ 4 = (Real.log p⁻¹)⁻¹ := by
        dsimp [a]; rw [inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
          Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
      have hinv_le : (a p ^ 3 * b p)⁻¹ ≤ Real.log p⁻¹ := by
        rw [← inv_inv (Real.log p⁻¹), ← ha4_eq]; exact inv_anti₀ (pow_pos hap 4) ha4_le
      have hexp_eq : p * Real.exp (2 * b p) = Real.exp (-Real.log p⁻¹ / 2) := by
        have hp_eq : p = Real.exp (-Real.log p⁻¹) := by
          rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hp.1), inv_inv]
        rw [congrArg (· * Real.exp (2 * b p)) hp_eq, ← Real.exp_add]
        congr 1; dsimp [b]; ring
      calc p * secondMomentPlus (b p) (a p)
          ≤ p * (7 * Real.exp (2 * b p) / (a p ^ 3 * b p)) :=
            mul_le_mul_of_nonneg_left h2m_ub hp.1.le
        _ = 7 * (p * Real.exp (2 * b p)) * (a p ^ 3 * b p)⁻¹ := by ring
        _ ≤ 7 * (p * Real.exp (2 * b p)) * Real.log p⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le
              (mul_nonneg (by positivity) (mul_nonneg hp.1.le (Real.exp_pos _).le))
        _ = 7 * (Real.log p⁻¹ * Real.exp (-Real.log p⁻¹ / 2)) := by rw [hexp_eq]; ring
  have hp_mfpt : Tendsto (fun p : ℝ ↦ p * mfptPlus (b p) (a p)) (𝓝[>] 0) (𝓝 0) := by
    have hsq0 : Tendsto (fun p : ℝ ↦ (p * mfptPlus (b p) (a p)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hid0 : Tendsto (fun p : ℝ ↦ p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have hmul0 : Tendsto (fun p : ℝ ↦ p * (p * secondMomentPlus (b p) (a p))) (𝓝[>] 0) (𝓝 0) := by
        have h := hid0.mul hp_2m; rwa [zero_mul] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul0
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin, ha_pos, hb_pos] with p hp hap hbp
      calc (p * mfptPlus (b p) (a p)) ^ 2
          = p * (p * mfptPlus (b p) (a p) ^ 2) := by ring
        _ ≤ p * (p * secondMomentPlus (b p) (a p)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (secondMomentPlus_ge_sq_mfptPlus hbp hap) hp.le) hp.le
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin, ha_pos, hb_pos] with p hp hap hbp
    exact Real.sqrt_sq (mul_nonneg hp.le (mfptPlus_pos hbp hap).le)
  have hp_id : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    rwa [sub_zero] at h
  have hvar := (hp_2m.add (hp_id.mul h2m_ab)).sub ((hp_mfpt.add (hp_id.mul hmfpt_ab)).pow 2)
  norm_num at hvar
  exact hvar.congr fun p ↦ (by rw [varianceEnsemble_def, secondMomentEnsemble_apply,
    mfptEnsemble_apply])

/-- Sharp small-disorder limit $\lim_{p \to 0^+} \widehat{\sigma}_\tau(p) = 1 / \sqrt{6}$ of the
optimal standard deviation (Section 4.2–4.3). -/
theorem tendsto_optimalStd_zero :
    Tendsto optimalStd (𝓝[>] 0) (𝓝 (1 / Real.sqrt 6)) := by
  let a : ℝ → ℝ := fun p ↦ (Real.sqrt (Real.sqrt (Real.log p⁻¹)))⁻¹
  let b : ℝ → ℝ := fun p ↦ Real.log p⁻¹ / 4
  have hlb : Tendsto (fun p : ℝ ↦ Real.sqrt ((1 - p) / 6)) (𝓝[>] 0) (𝓝 (1 / Real.sqrt 6)) := by
    have h1 : Tendsto (fun p : ℝ ↦ (1 - p) / 6) (𝓝[>] 0) (𝓝 ((1 - 0) / 6)) :=
      (((continuousAt_const.sub continuousAt_id).div_const 6).tendsto).mono_left
        nhdsWithin_le_nhds
    have hs := (Real.continuous_sqrt.tendsto _).comp h1
    rwa [sub_zero, one_div, Real.sqrt_inv, ← one_div] at hs
  have hub : Tendsto (fun p : ℝ ↦ stdEnsemble p (b p) (a p)) (𝓝[>] 0) (𝓝 (1 / Real.sqrt 6)) := by
    have hs := (Real.continuous_sqrt.tendsto _).comp tendsto_testFamily_variance
    rw [one_div, Real.sqrt_inv, ← one_div] at hs
    exact hs.congr fun p ↦ (stdEnsemble_def p (b p) (a p)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb hub ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
    obtain ⟨ha, hb, _, _, _⟩ := optimalStdRates_spec hp.1 hp.2
    exact (stdEnsemble_gt_sqrt_one_sub_div_six hp.1.le hp.2 ha hb).le
  · have hlog_top : Tendsto (fun p : ℝ ↦ Real.log p⁻¹) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
      hlog_top.eventually_gt_atTop 4] with p hp hlog4
    exact optimalStd_le hp.1 hp.2 (by dsimp [b]; linarith)
      (inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))))

private lemma pos_on_Ioi_of_deriv_pos (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hcont : Continuous f) (hderiv : ∀ u, HasDerivAt f (f' u) u)
    (hpos : ∀ u > 0, 0 < f' u) : ∀ t > 0, 0 < f t := by
  have hmono : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun u hu ↦ by
      rw [interior_Ici] at hu; rw [(hderiv u).deriv]; exact hpos u hu
  intro t ht
  simpa only [hf0] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht

private lemma sinh_sub_taylor5_pos {a : ℝ} (ha : 0 < a) :
    0 < Real.sinh a - a - a ^ 3 / 6 - a ^ 5 / 120 := by
  have h1 : ∀ t > 0, 0 < Real.cosh t - 1 - t ^ 2 / 2 :=
    pos_on_Ioi_of_deriv_pos (fun t ↦ Real.cosh t - 1 - t ^ 2 / 2) (fun u ↦ Real.sinh u - u)
      (by simp) (by fun_prop)
      (fun u ↦ by
        convert ((Real.hasDerivAt_cosh u).sub_const 1).sub ((hasDerivAt_pow 2 u).div_const 2)
          using 1
        simp)
      (fun u hu ↦ sub_pos.mpr (Real.self_lt_sinh_iff.mpr hu))
  have h2 : ∀ t > 0, 0 < Real.sinh t - t - t ^ 3 / 6 :=
    pos_on_Ioi_of_deriv_pos (fun t ↦ Real.sinh t - t - t ^ 3 / 6)
      (fun u ↦ Real.cosh u - 1 - u ^ 2 / 2)
      (by simp) (by fun_prop)
      (fun u ↦ by
        convert ((Real.hasDerivAt_sinh u).sub (hasDerivAt_id' u)).sub
          ((hasDerivAt_pow 3 u).div_const 6) using 1
        simp; ring)
      h1
  have h3 : ∀ t > 0, 0 < Real.cosh t - 1 - t ^ 2 / 2 - t ^ 4 / 24 :=
    pos_on_Ioi_of_deriv_pos (fun t ↦ Real.cosh t - 1 - t ^ 2 / 2 - t ^ 4 / 24)
      (fun u ↦ Real.sinh u - u - u ^ 3 / 6)
      (by simp) (by fun_prop)
      (fun u ↦ by
        convert (((Real.hasDerivAt_cosh u).sub_const 1).sub
          ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 4 u).div_const 24) using 1
        simp; ring)
      h2
  exact pos_on_Ioi_of_deriv_pos (fun t ↦ Real.sinh t - t - t ^ 3 / 6 - t ^ 5 / 120)
    (fun u ↦ Real.cosh u - 1 - u ^ 2 / 2 - u ^ 4 / 24)
    (by simp) (by fun_prop)
    (fun u ↦ by
      convert (((Real.hasDerivAt_sinh u).sub (hasDerivAt_id' u)).sub
        ((hasDerivAt_pow 3 u).div_const 6)).sub ((hasDerivAt_pow 5 u).div_const 120) using 1
      simp; ring)
    h3 a ha

private lemma quenched_variance_sharp_lower_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 / 6 : ℝ) + (b ^ 2)⁻¹ < secondMomentPlus a b - mfptPlus a b ^ 2 ∧
      (1 / 6 : ℝ) + a ^ 2 / 120 < secondMomentPlus a b - mfptPlus a b ^ 2 := by
  have h5 := sinh_sub_taylor5_pos ha
  have hcosh1 := Real.one_lt_cosh.mpr ha.ne'
  have hsinh_gt := Real.self_lt_sinh_iff.mpr ha
  have hsinh0 : 0 < Real.sinh a := lt_trans ha hsinh_gt
  have hsc := Real.cosh_sq_sub_sinh_sq a
  have ht1_lb : (1 / 6 : ℝ) + a ^ 2 / 120 < (Real.sinh a * (Real.sinh a - a)) / a ^ 4 := by
    rw [show (1 / 6 : ℝ) + a ^ 2 / 120 = (a * (a ^ 3 / 6 + a ^ 5 / 120)) / a ^ 4 by
      field_simp [ha.ne']]
    exact div_lt_div_of_pos_right
      (mul_lt_mul hsinh_gt (by linarith) (by positivity) hsinh0.le) (pow_pos ha 4)
  have ht2_pos : 0 < (Real.sinh a * (2 * Real.cosh a - 1) - a * Real.cosh a) / (b * a ^ 3) := by
    have hp1 : 0 < (Real.sinh a - a) * Real.cosh a :=
      mul_pos (sub_pos.mpr hsinh_gt) (Real.cosh_pos a)
    have hp2 : 0 < Real.sinh a * (Real.cosh a - 1) :=
      mul_pos hsinh0 (sub_pos.mpr hcosh1)
    have hnum : 0 < Real.sinh a * (2 * Real.cosh a - 1) - a * Real.cosh a := by linarith
    positivity
  have ht3_gt : (b ^ 2)⁻¹ < Real.sinh a ^ 2 / (b ^ 2 * a ^ 2) := by
    rw [inv_eq_one_div, div_lt_div_iff₀ (sq_pos_of_pos hb) (mul_pos (sq_pos_of_pos hb)
      (sq_pos_of_pos ha)), one_mul]
    have hsq : a ^ 2 < Real.sinh a ^ 2 := pow_lt_pow_left₀ hsinh_gt ha.le (by norm_num)
    calc b ^ 2 * a ^ 2 < b ^ 2 * Real.sinh a ^ 2 := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos hb)
      _ = Real.sinh a ^ 2 * b ^ 2 := mul_comm _ _
  have ht4_pos : 0 < Real.sinh a / (b ^ 3 * a) := by positivity
  have hid : secondMomentPlus a b - mfptPlus a b ^ 2 =
      (Real.sinh a * (Real.sinh a - a)) / a ^ 4 +
        (Real.sinh a * (2 * Real.cosh a - 1) - a * Real.cosh a) / (b * a ^ 3) +
        Real.sinh a ^ 2 / (b ^ 2 * a ^ 2) +
        Real.sinh a / (b ^ 3 * a) := by
    rw [secondMomentPlus_def, mfptPlus_def, Real.cosh_two_mul]
    field_simp [ha.ne', hb.ne']; linear_combination (b * a ^ 2) * hsc
  have ha2_pos : 0 < a ^ 2 / 120 := by positivity
  have h16_pos : (0 : ℝ) < (b ^ 2)⁻¹ := by positivity
  rw [hid]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_sinh_mul_sub_div_pow_atTop :
    Tendsto (fun x : ℝ ↦ (Real.sinh x * (Real.sinh x - x)) / x ^ 4) atTop atTop := by
  have hexp_top : Tendsto (fun x : ℝ ↦ (Real.exp x / x ^ 4) / 8) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop 4).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' _ ?_ hexp_top
  filter_upwards [eventually_ge_atTop (8 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hexp_ge : x ^ 2 / 2 + x + 1 ≤ Real.exp x := by
    have hs := Real.sum_le_exp_of_nonneg hx_pos.le 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs; linarith
  have hsinh_ge : Real.exp x / 4 ≤ Real.sinh x - x := by
    rw [Real.sinh_eq]
    have hneg : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h4x : 4 * x + 2 ≤ Real.exp x := by nlinarith [hx, hexp_ge]
    linarith
  have hsinh_ge1 : 1 ≤ Real.sinh x := by linarith [Real.self_lt_sinh_iff.mpr hx_pos]
  have hprod : Real.exp x / 8 ≤ Real.sinh x * (Real.sinh x - x) := by
    calc Real.exp x / 8 ≤ (1 / 2) * (Real.exp x / 4) := by linarith
      _ ≤ 1 * (Real.exp x / 4) := by linarith [Real.exp_pos x]
      _ ≤ Real.sinh x * (Real.sinh x - x) :=
          mul_le_mul hsinh_ge1 hsinh_ge (by positivity) (by positivity)
  calc (Real.exp x / x ^ 4) / 8 = (Real.exp x / 8) / x ^ 4 := by ring
    _ ≤ (Real.sinh x * (Real.sinh x - x)) / x ^ 4 :=
        div_le_div_of_nonneg_right hprod (by positivity)

/-- Asymptotic limits of any family $(\widehat{\alpha}_+, \widehat{\alpha}_-)$ of positive
global minimizers of the ensemble standard deviation $\sigma_\tau$ as $p \to 0^+$ (Abstract,
Sections 4.2–4.3). -/
theorem tendsto_stdMinRates_limits {αHatPlus αHatMinus : ℝ → ℝ}
    (hpos : ∀ᶠ p in 𝓝[>] 0, 0 < αHatPlus p ∧ 0 < αHatMinus p)
    (hmin : ∀ᶠ p in 𝓝[>] 0, ∀ a > 0, ∀ b > 0,
      stdEnsemble p (αHatPlus p) (αHatMinus p) ≤ stdEnsemble p a b) :
    Tendsto αHatPlus (𝓝[>] 0) atTop ∧
      Tendsto αHatMinus (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun p ↦ mfptEnsemble p (αHatPlus p) (αHatMinus p)) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun p ↦ secondMomentPlus (αHatPlus p) (αHatMinus p)) (𝓝[>] 0) atTop ∧
      Tendsto (fun p ↦ p * secondMomentPlus (αHatPlus p) (αHatMinus p)) (𝓝[>] 0) (𝓝 0) := by
  let a : ℝ → ℝ := fun p ↦ (Real.sqrt (Real.sqrt (Real.log p⁻¹)))⁻¹
  let b : ℝ → ℝ := fun p ↦ Real.log p⁻¹ / 4
  have hlog_top : Tendsto (fun p : ℝ ↦ Real.log p⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hlb_lim : Tendsto (fun p : ℝ ↦ (1 - p) / 6) (𝓝[>] 0) (𝓝 (1 / 6)) := by
    have h : Tendsto (fun p : ℝ ↦ (1 - p) / 6) (𝓝[>] 0) (𝓝 ((1 - 0) / 6)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_id.mono_left nhdsWithin_le_nhds)).div_const (6 : ℝ)
    rwa [sub_zero] at h
  have hvar_lim : Tendsto (fun p ↦ varianceEnsemble p (αHatPlus p) (αHatMinus p))
      (𝓝[>] 0) (𝓝 (1 / 6)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim tendsto_testFamily_variance ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hpos] with p hp hpos_p
      have hs := stdEnsemble_gt_sqrt_one_sub_div_six hp.1.le hp.2 hpos_p.1 hpos_p.2
      rw [stdEnsemble_def] at hs
      by_contra hle; push Not at hle
      exact absurd (Real.sqrt_le_sqrt hle.le) hs.not_ge
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
        hlog_top.eventually_gt_atTop 4, hpos, hmin] with p hp hlog4 hpos_p hmin_p
      have ha_pos : 0 < a p := inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
      have hb_pos : 0 < b p := by dsimp [b]; linarith
      have hle := hmin_p (b p) hb_pos (a p) ha_pos
      rw [stdEnsemble_def, stdEnsemble_def] at hle
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
      rwa [Real.mul_self_sqrt (varianceEnsemble_nonneg hp.1.le hp.2.le hpos_p.1 hpos_p.2),
        Real.mul_self_sqrt (varianceEnsemble_nonneg hp.1.le hp.2.le hb_pos ha_pos)] at hsq
  let T1 : ℝ → ℝ := fun p ↦
    p * (secondMomentPlus (αHatPlus p) (αHatMinus p) - mfptPlus (αHatPlus p) (αHatMinus p) ^ 2)
  let T2 : ℝ → ℝ := fun p ↦
    (1 - p) * (secondMomentPlus (αHatMinus p) (αHatPlus p) -
      mfptPlus (αHatMinus p) (αHatPlus p) ^ 2)
  let T3 : ℝ → ℝ := fun p ↦
    p * (1 - p) * (mfptPlus (αHatPlus p) (αHatMinus p) - mfptPlus (αHatMinus p) (αHatPlus p)) ^ 2
  have hdecomp : ∀ p, varianceEnsemble p (αHatPlus p) (αHatMinus p) = T1 p + T2 p + T3 p := by
    intro p; dsimp only [T1, T2, T3]
    rw [varianceEnsemble_def, secondMomentEnsemble_apply, mfptEnsemble_apply]; ring
  have hres0 : Tendsto (fun p ↦ varianceEnsemble p (αHatPlus p) (αHatMinus p) - (1 - p) / 6)
      (𝓝[>] 0) (𝓝 0) := by
    have h := hvar_lim.sub hlb_lim; rwa [sub_self] at h
  have hT2_lb : ∀ᶠ p in 𝓝[>] 0, (1 - p) / 6 ≤ T2 p := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hpos] with p hp hpos_p
    dsimp [T2]
    rw [show (1 - p) / 6 = (1 - p) * (1 / 6) by ring]
    exact mul_le_mul_of_nonneg_left
      (quenched_variance_lower_bounds hpos_p.2 hpos_p.1).1.le (by linarith [hp.2])
  have hT1_zero : Tendsto T1 (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hres0 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hpos] with p hp hpos_p
      exact mul_nonneg hp.le (by linarith [(quenched_variance_lower_bounds hpos_p.1 hpos_p.2).1])
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hT2_lb] with p hp h2
      have hp0 : 0 ≤ p := hp.1.le
      have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
      have h3 : 0 ≤ T3 p := by dsimp [T3]; positivity
      linarith [hdecomp p]
  have hT3_zero : Tendsto T3 (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hres0 ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
      have hp0 : 0 ≤ p := hp.1.le
      have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
      dsimp [T3]; positivity
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hpos, hT2_lb]
        with p hp hpos_p h2
      have h1 : 0 ≤ T1 p :=
        mul_nonneg hp.1.le (by linarith [(quenched_variance_lower_bounds hpos_p.1 hpos_p.2).1])
      linarith [hdecomp p]
  have h1p : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    rwa [sub_zero] at h
  have hqM_lim : Tendsto (fun p ↦ secondMomentPlus (αHatMinus p) (αHatPlus p) -
      mfptPlus (αHatMinus p) (αHatPlus p) ^ 2 - 1 / 6) (𝓝[>] 0) (𝓝 0) := by
    have hT2_lim : Tendsto T2 (𝓝[>] 0) (𝓝 (1 / 6)) := by
      have h := (hvar_lim.sub hT1_zero).sub hT3_zero
      rw [sub_zero, sub_zero] at h
      exact h.congr fun p ↦ by linarith [hdecomp p]
    have hq := (hT2_lim.div h1p one_ne_zero).sub (tendsto_const_nhds (x := (1 / 6 : ℝ)))
    norm_num at hq
    refine hq.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
    dsimp [T2]; field_simp [(sub_pos.mpr hp.2).ne']
  have hplus_top : Tendsto αHatPlus (𝓝[>] 0) atTop := by
    have hinv2 : Tendsto (fun p ↦ (αHatPlus p ^ 2)⁻¹) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hqM_lim
        (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
      filter_upwards [hpos] with p hpos_p
      linarith [(quenched_variance_sharp_lower_bounds hpos_p.2 hpos_p.1).1]
    have hinv_pos : Tendsto (fun p ↦ (αHatPlus p ^ 2)⁻¹) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv2
        (hpos.mono fun _ h ↦ inv_pos.mpr (sq_pos_of_pos h.1))
    have hsq_top : Tendsto (fun p ↦ αHatPlus p ^ 2) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hinv_pos).congr fun _ ↦ inv_inv _
    refine (Real.tendsto_sqrt_atTop.comp hsq_top).congr' ?_
    filter_upwards [hpos] with p hpos_p; exact Real.sqrt_sq hpos_p.1.le
  have hminus_zero : Tendsto αHatMinus (𝓝[>] 0) (𝓝 0) := by
    have hq120 : Tendsto (fun p ↦ 120 * (secondMomentPlus (αHatMinus p) (αHatPlus p) -
        mfptPlus (αHatMinus p) (αHatPlus p) ^ 2 - 1 / 6)) (𝓝[>] 0) (𝓝 0) := by
      have h := hqM_lim.const_mul 120; rwa [mul_zero] at h
    have hsq0 : Tendsto (fun p ↦ αHatMinus p ^ 2) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq120
          (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
      filter_upwards [hpos] with p hpos_p
      linarith [(quenched_variance_sharp_lower_bounds hpos_p.2 hpos_p.1).2]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [hpos] with p hpos_p; exact Real.sqrt_sq hpos_p.2.le
  have hmfpt_minus : Tendsto (fun p ↦ mfptPlus (αHatMinus p) (αHatPlus p)) (𝓝[>] 0) (𝓝 (1 / 2)) :=
    (tendsto_mfptPlus_and_secondMomentPlus_small_large
      (hpos.mono fun _ h ↦ h.2) (hpos.mono fun _ h ↦ h.1) hminus_zero hplus_top).1
  have h2m_plus_top : Tendsto (fun p ↦ secondMomentPlus (αHatPlus p) (αHatMinus p))
      (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_sinh_mul_sub_div_pow_atTop.comp hplus_top)
    filter_upwards [hpos] with p hpos_p
    dsimp only [Function.comp_apply]
    linarith [(quenched_variance_lower_bounds hpos_p.1 hpos_p.2).2.2,
      sq_nonneg (mfptPlus (αHatPlus p) (αHatMinus p))]
  have hp_Msq0 : Tendsto (fun p ↦ p * mfptPlus (αHatPlus p) (αHatMinus p) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hdiff_sq : Tendsto (fun p ↦ p * (mfptPlus (αHatPlus p) (αHatMinus p) -
        mfptPlus (αHatMinus p) (αHatPlus p)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h := hT3_zero.div h1p one_ne_zero
      rw [zero_div] at h
      refine h.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
      dsimp [T3]; field_simp [(sub_pos.mpr hp.2).ne']
    have hm_sq : Tendsto (fun p ↦ p * mfptPlus (αHatMinus p) (αHatPlus p) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_id.mono_left nhdsWithin_le_nhds).mul (hmfpt_minus.pow 2)
      rwa [zero_mul] at h
    have hbound : Tendsto (fun p ↦ 2 * (p * (mfptPlus (αHatPlus p) (αHatMinus p) -
        mfptPlus (αHatMinus p) (αHatPlus p)) ^ 2) +
        2 * (p * mfptPlus (αHatMinus p) (αHatPlus p) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have h := (hdiff_sq.const_mul 2).add (hm_sq.const_mul 2)
      rwa [mul_zero, add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (by filter_upwards [self_mem_nhdsWithin] with p hp
          have hp0 := (Set.mem_Ioi.mp hp).le; positivity) ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hsq : mfptPlus (αHatPlus p) (αHatMinus p) ^ 2 ≤
        2 * (mfptPlus (αHatPlus p) (αHatMinus p) - mfptPlus (αHatMinus p) (αHatPlus p)) ^ 2 +
          2 * mfptPlus (αHatMinus p) (αHatPlus p) ^ 2 := by
      linarith [sq_nonneg (mfptPlus (αHatPlus p) (αHatMinus p) -
        2 * mfptPlus (αHatMinus p) (αHatPlus p))]
    calc p * mfptPlus (αHatPlus p) (αHatMinus p) ^ 2
        ≤ p * (2 * (mfptPlus (αHatPlus p) (αHatMinus p) -
            mfptPlus (αHatMinus p) (αHatPlus p)) ^ 2 +
            2 * mfptPlus (αHatMinus p) (αHatPlus p) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hp.le
      _ = 2 * (p * (mfptPlus (αHatPlus p) (αHatMinus p) -
            mfptPlus (αHatMinus p) (αHatPlus p)) ^ 2) +
          2 * (p * mfptPlus (αHatMinus p) (αHatPlus p) ^ 2) := by ring
  have hp_2m_zero : Tendsto (fun p ↦ p * secondMomentPlus (αHatPlus p) (αHatMinus p))
      (𝓝[>] 0) (𝓝 0) := by
    have h := hT1_zero.add hp_Msq0
    rw [add_zero] at h
    exact h.congr fun p ↦ by dsimp [T1]; ring
  have hmfpt_ens : Tendsto (fun p ↦ mfptEnsemble p (αHatPlus p) (αHatMinus p))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hp_M0 : Tendsto (fun p ↦ p * mfptPlus (αHatPlus p) (αHatMinus p)) (𝓝[>] 0) (𝓝 0) := by
      have hsq : Tendsto (fun p ↦ (p * mfptPlus (αHatPlus p) (αHatMinus p)) ^ 2)
          (𝓝[>] 0) (𝓝 0) := by
        have h := (tendsto_id.mono_left nhdsWithin_le_nhds).mul hp_Msq0
        rw [zero_mul] at h
        exact h.congr fun p ↦ by dsimp only [id_eq, Function.comp_apply]; ring
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hpos] with p hp hpos_p
      exact Real.sqrt_sq (mul_nonneg hp.le (mfptPlus_pos hpos_p.1 hpos_p.2).le)
    have h := hp_M0.add (h1p.mul hmfpt_minus)
    rw [zero_add, one_mul] at h
    exact h.congr fun p ↦ (mfptEnsemble_apply p _ _).symm
  exact ⟨hplus_top, hminus_zero, hmfpt_ens, h2m_plus_top, hp_2m_zero⟩

/-- Specialization of `tendsto_stdMinRates_limits` to the chosen global minimizers
$(\widehat{\alpha}_+, \widehat{\alpha}_-)$ (`optimalStdAlphaPlus`, `optimalStdAlphaMinus`). -/
theorem tendsto_optimalStdRates_limits :
    Tendsto optimalStdAlphaPlus (𝓝[>] 0) atTop ∧
      Tendsto optimalStdAlphaMinus (𝓝[>] 0) (𝓝 0) ∧
      Tendsto mfptAtOptimalStd (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun p ↦ secondMomentPlus (optimalStdAlphaPlus p) (optimalStdAlphaMinus p))
        (𝓝[>] 0) atTop ∧
      Tendsto (fun p ↦ p * secondMomentPlus (optimalStdAlphaPlus p) (optimalStdAlphaMinus p))
        (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_stdMinRates_limits
    (αHatPlus := optimalStdAlphaPlus) (αHatMinus := optimalStdAlphaMinus)
    (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
      have hs := optimalStdRates_spec hp.1 hp.2
      exact ⟨hs.1, hs.2.1⟩)
    (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
      exact fun a ha b hb ↦ optimalStd_le hp.1 hp.2 ha hb)
  simpa only [← mfptAtOptimalStd_def] using h

end Papers.arxiv_2305_14245
