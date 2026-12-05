module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takiko Sasaki, Shu Takamatsu, Hiroyuki
   Takamura, "The lifespan of classical solutions of one dimensional wave equations with
   semilinear terms of the spatial derivative", arXiv:2306.07070 (v1),
   https://arxiv.org/abs/2306.07070, DOI: https://doi.org/10.3934/math.20231300. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07070.DuhamelOperators

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

/-!
# Temporal-Derivative Calculus for Duhamel Wave Operators

Differentiation of the Duhamel operators `duhamelDerivOp` and `duhamelConjDerivOp` with respect to
both $t$ and $x$ assuming only continuous temporal differentiability $v_t$ on `slab T` (without
spatial differentiability of $v$), via a $C^1$-in-time linear extension off $[0, T]$ and
characteristic change of variables.

## Main declarations

- `hasDerivWithinAt_duhamelConjDerivOp_time_eq_vt`,
  `hasDerivWithinAt_duhamelConjDerivOp_time_of_time_deriv`,
  `hasDerivWithinAt_duhamelDerivOp_time_of_time_deriv`: exact temporal derivatives
  $\partial_t^{[0,T]} \overline{L'}(v)$ and $\partial_t^{[0,T]} L'(v)$ in terms of $v_t$ and the
  initial trace at $t = 0$.
- `hasDerivAt_duhamelDerivOp_space_of_time_deriv`,
  `hasDerivAt_duhamelConjDerivOp_space_of_time_deriv`: exact spatial derivatives
  $\partial_x L'(v)$ and $\partial_x \overline{L'}(v)$ in terms of $v_t$ and the initial/current
  traces.

## Source correspondence

- `\label{nonlinear_derivative}`, `\label{nonlinear_derivative_conjugate}` (eqs. 2.8, 2.11):
  spatial and temporal differentiation via $v_t$ used in Section 3 iteration bounds.

## Formalization Notes

In `arXiv:2306.07070v1`, eqs. (2.12) and (3.2) omit the initial
boundary trace $\frac{1}{2}(v(x + t, 0) - v(x - t, 0))$ and write $L'(v_t)$ in place of
$\overline{L'}(v_t)$ when differentiating $\overline{L'}(v)(x, t)$ in $t$; the exact identity is
proved in `hasDerivWithinAt_duhamelConjDerivOp_time_eq_vt` and
`hasDerivWithinAt_duhamelConjDerivOp_time_of_time_deriv`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_07070

open Set Function MeasureTheory Filter
open scoped Topology ContDiff

/-! ### Duhamel derivatives via the temporal derivative $v_t$ -/

section DuhamelTimeDerivatives

private def slabTimeExt (v vt : ℝ → ℝ → ℝ) (T y r : ℝ) : ℝ :=
  if r < 0 then v y 0 + r * vt y 0
  else if T < r then v y T + (r - T) * vt y T
  else v y r

private def slabTimeExtDeriv (vt : ℝ → ℝ → ℝ) (T y r : ℝ) : ℝ :=
  if r < 0 then vt y 0
  else if T < r then vt y T
  else vt y r

private lemma slabTimeExt_eq_on {v vt : ℝ → ℝ → ℝ} {T y r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    slabTimeExt v vt T y r = v y r := by
  simp [slabTimeExt, not_lt.mpr hr.1, not_lt.mpr hr.2]

private lemma slabTimeExtDeriv_eq_on {vt : ℝ → ℝ → ℝ} {T y r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    slabTimeExtDeriv vt T y r = vt y r := by
  simp [slabTimeExtDeriv, not_lt.mpr hr.1, not_lt.mpr hr.2]

private lemma continuous_slabTimeExtDeriv {vt : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hvt : ContinuousOn (Function.uncurry vt) (slab T)) :
    Continuous (Function.uncurry (slabTimeExtDeriv vt T)) := by
  have h_eq : Function.uncurry (slabTimeExtDeriv vt T) =
      fun p : ℝ × ℝ ↦ vt p.1 (max 0 (min p.2 T)) := by
    ext ⟨y, r⟩
    dsimp [slabTimeExtDeriv]
    split_ifs with hr0 hrT
    · rw [min_eq_left (hr0.le.trans hT.le), max_eq_left hr0.le]
    · rw [min_eq_right hrT.le, max_eq_right hT.le]
    · have hr0' : 0 ≤ r := not_lt.mp hr0
      have hrT' : r ≤ T := not_lt.mp hrT
      rw [min_eq_left hrT', max_eq_right hr0']
  rw [h_eq]
  refine continuousOn_univ.mp (hvt.comp (continuous_fst.prodMk
    (continuous_const.max (continuous_snd.min continuous_const))).continuousOn ?_)
  intro p _
  exact mem_slab.mpr ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩

private lemma continuous_slabTimeExt {v vt : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvt : ContinuousOn (Function.uncurry vt) (slab T)) :
    Continuous (Function.uncurry (slabTimeExt v vt T)) := by
  have h0_d : Continuous (fun y ↦ vt y 0) :=
    continuousOn_univ.mp (hvt.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ _ ↦ mem_slab.mpr ⟨le_rfl, hT.le⟩)
  have hT_d : Continuous (fun y ↦ vt y T) :=
    continuousOn_univ.mp (hvt.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ _ ↦ mem_slab.mpr ⟨hT.le, le_rfl⟩)
  have h_eq : Function.uncurry (slabTimeExt v vt T) =
      fun p : ℝ × ℝ ↦
        v p.1 (max 0 (min p.2 T)) + min 0 p.2 * vt p.1 0 + max 0 (p.2 - T) * vt p.1 T := by
    ext ⟨y, r⟩
    dsimp [slabTimeExt]
    split_ifs with hr0 hrT
    · rw [min_eq_left (hr0.le.trans hT.le), max_eq_left hr0.le, min_eq_right hr0.le,
        max_eq_left (by linarith : r - T ≤ 0), zero_mul, add_zero]
    · rw [min_eq_right hrT.le, max_eq_right hT.le,
        min_eq_left (by linarith : (0 : ℝ) ≤ r), max_eq_right (by linarith : 0 ≤ r - T),
        zero_mul, add_zero]
    · have hr0' : 0 ≤ r := not_lt.mp hr0
      have hrT' : r ≤ T := not_lt.mp hrT
      rw [min_eq_left hrT', max_eq_right hr0', min_eq_left hr0',
        max_eq_left (sub_nonpos.mpr hrT'), zero_mul, zero_mul, add_zero, add_zero]
  rw [h_eq]
  have hv_clamped : Continuous (fun p : ℝ × ℝ ↦ v p.1 (max 0 (min p.2 T))) :=
    continuousOn_univ.mp (hv.comp (continuous_fst.prodMk
      (continuous_const.max (continuous_snd.min continuous_const))).continuousOn
      fun _ _ ↦ mem_slab.mpr ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩)
  exact (hv_clamped.add ((continuous_const.min continuous_snd).mul
    (h0_d.comp continuous_fst))).add
    (((continuous_const.max (continuous_snd.sub continuous_const)).mul
      (hT_d.comp continuous_fst)))

private lemma hasDerivAt_slabTimeExt {v vt : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hdt : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ v y r) (vt y s) (Set.Icc 0 T) s)
    (y r : ℝ) :
    HasDerivAt (fun τ ↦ slabTimeExt v vt T y τ) (slabTimeExtDeriv vt T y r) r := by
  have hval0 : slabTimeExt v vt T y 0 = v y 0 := slabTimeExt_eq_on ⟨le_rfl, hT.le⟩
  have hvalT : slabTimeExt v vt T y T = v y T := slabTimeExt_eq_on ⟨hT.le, le_rfl⟩
  have hd_le0 : HasDerivWithinAt (fun τ ↦ slabTimeExt v vt T y τ) (vt y 0) (Set.Iic 0) 0 := by
    have hev : (fun τ ↦ slabTimeExt v vt T y τ) =ᶠ[𝓝[Set.Iic 0] 0]
        fun τ ↦ v y 0 + τ * vt y 0 := by
      filter_upwards [eventually_mem_nhdsWithin] with τ hτ
      rcases lt_or_eq_of_le (Set.mem_Iic.mp hτ) with hlt | rfl
      · simp [slabTimeExt, hlt]
      · simp [hval0]
    have hlin : HasDerivWithinAt (fun τ ↦ v y 0 + τ * vt y 0) (vt y 0) (Set.Iic 0) 0 := by
      simpa using (((hasDerivAt_id 0).mul_const (vt y 0)).const_add (v y 0)).hasDerivWithinAt
    exact hlin.congr_of_eventuallyEq hev (by simp [hval0])
  have hd_geT : HasDerivWithinAt (fun τ ↦ slabTimeExt v vt T y τ) (vt y T) (Set.Ici T) T := by
    have hev : (fun τ ↦ slabTimeExt v vt T y τ) =ᶠ[𝓝[Set.Ici T] T]
        fun τ ↦ v y T + (τ - T) * vt y T := by
      filter_upwards [eventually_mem_nhdsWithin] with τ hτ
      rcases lt_or_eq_of_le (Set.mem_Ici.mp hτ) with hlt | rfl
      · simp [slabTimeExt, (hT.trans hlt).not_gt, hlt]
      · simp [hvalT]
    have hlin : HasDerivWithinAt (fun τ ↦ v y T + (τ - T) * vt y T) (vt y T) (Set.Ici T) T := by
      simpa using ((((hasDerivAt_id T).sub_const T).mul_const (vt y T)).const_add
        (v y T)).hasDerivWithinAt
    exact hlin.congr_of_eventuallyEq hev (by simp [hvalT])
  have hd_Icc : ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ slabTimeExt v vt T y τ) (vt y s) (Set.Icc 0 T) s :=
    fun s hs ↦ (hdt y s hs).congr (fun _ hτ ↦ slabTimeExt_eq_on hτ) (slabTimeExt_eq_on hs)
  rcases lt_trichotomy r 0 with hr0 | rfl | hr0
  · have hev : (fun τ ↦ slabTimeExt v vt T y τ) =ᶠ[𝓝 r] fun τ ↦ v y 0 + τ * vt y 0 := by
      filter_upwards [Iio_mem_nhds hr0] with τ hτ
      simp [slabTimeExt, Set.mem_Iio.mp hτ]
    have hd : HasDerivAt (fun τ ↦ v y 0 + τ * vt y 0) (vt y 0) r := by
      simpa using ((hasDerivAt_id r).mul_const (vt y 0)).const_add (v y 0)
    simpa [slabTimeExtDeriv, hr0] using hd.congr_of_eventuallyEq hev
  · have hd_right : HasDerivWithinAt (fun τ ↦ slabTimeExt v vt T y τ) (vt y 0) (Set.Ici 0) 0 := by
      have hsub : Set.Icc (0 : ℝ) T ∈ 𝓝[Set.Ici 0] (0 : ℝ) := by
        rw [mem_nhdsWithin]
        exact ⟨Set.Iio T, isOpen_Iio, hT, fun τ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
      exact (hd_Icc 0 ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin hsub
    have hunion := hd_le0.union hd_right
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa [slabTimeExtDeriv, hT.not_gt] using hunion
  · rcases lt_trichotomy r T with hrT | hrT_eq | hrT
    · have hIcc : Set.Icc (0 : ℝ) T ∈ 𝓝 r := Icc_mem_nhds hr0 hrT
      simpa [slabTimeExtDeriv, hr0.not_gt, hrT.not_gt] using
        (hd_Icc r ⟨hr0.le, hrT.le⟩).hasDerivAt hIcc
    · rw [hrT_eq]
      have hd_left : HasDerivWithinAt (fun τ ↦ slabTimeExt v vt T y τ) (vt y T) (Set.Iic T) T := by
        have hsub : Set.Icc (0 : ℝ) T ∈ 𝓝[Set.Iic T] T := by
          rw [mem_nhdsWithin]
          exact ⟨Set.Ioi 0, isOpen_Ioi, hT, fun τ ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
        exact (hd_Icc T ⟨hT.le, le_rfl⟩).mono_of_mem_nhdsWithin hsub
      have hunion := hd_left.union hd_geT
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa [slabTimeExtDeriv, hT.not_gt] using hunion
    · have hev : (fun τ ↦ slabTimeExt v vt T y τ) =ᶠ[𝓝 r] fun τ ↦ v y T + (τ - T) * vt y T := by
        filter_upwards [Ioi_mem_nhds hrT] with τ hτ
        have hτT : T < τ := Set.mem_Ioi.mp hτ
        have hτ0 : ¬ τ < 0 := not_lt.mpr (hT.trans hτT).le
        dsimp [slabTimeExt]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hτ0, ite_eq_left_iff.mpr fun h ↦ absurd hτT h]
      have hd : HasDerivAt (fun τ ↦ v y T + (τ - T) * vt y T) (vt y T) r := by
        simpa using (((hasDerivAt_id r).sub_const T).mul_const (vt y T)).const_add (v y T)
      simpa [slabTimeExtDeriv, (hT.trans hrT).not_gt, hrT] using hd.congr_of_eventuallyEq hev

private lemma integral_sub_var {f : ℝ → ℝ} (r : ℝ) :
    ∫ s in (0 : ℝ)..r, f s = ∫ σ in (0 : ℝ)..r, f (r - σ) := by
  simp [intervalIntegral.integral_comp_sub_left f r]

private lemma intervalIntegrable_char_plus' {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T)) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ v (x + t - s) s) volume 0 t := by
  have hcont : ContinuousOn (fun s ↦ v (x + t - s) s) (Set.Icc 0 t) := by
    refine hv.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn ?_
    intro s hs
    exact mem_slab.mpr ⟨hs.1, hs.2.trans ht.2⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  exact hcont.integrableOn_Icc

private lemma intervalIntegrable_char_minus' {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T)) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun s ↦ v (x - t + s) s) volume 0 t := by
  have hcont : ContinuousOn (fun s ↦ v (x - t + s) s) (Set.Icc 0 t) := by
    refine hv.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn ?_
    intro s hs
    exact mem_slab.mpr ⟨hs.1, hs.2.trans ht.2⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  exact hcont.integrableOn_Icc

private lemma hasDerivWithinAt_duhamel_time_ext_aux {v vt : ℝ → ℝ → ℝ} {T x t : ℝ} (hT : 0 < T)
    (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvt : ContinuousOn (Function.uncurry vt) (slab T))
    (hdt : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ v y r) (vt y s) (Set.Icc 0 T) s)
    (ht : t ∈ Set.Icc 0 T) (sgn : ℝ) :
    HasDerivWithinAt
      (fun r ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..r, (v (x + r - s) s + sgn * v (x - r + s) s))
      ((1 / 2 : ℝ) * (v (x + t) 0 + sgn * v (x - t) 0) +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (vt (x + t - s) s + sgn * vt (x - t + s) s))
      (Set.Icc 0 T) t := by
  let V := slabTimeExt v vt T
  let Vt := slabTimeExtDeriv vt T
  have hV := continuous_slabTimeExt hT hv hvt
  have hVt := continuous_slabTimeExtDeriv hT hvt
  let F : ℝ → ℝ → ℝ := fun σ r ↦ V (x + σ) (r - σ) + sgn * V (x - σ) (r - σ)
  let Ft : ℝ → ℝ → ℝ := fun σ r ↦ Vt (x + σ) (r - σ) + sgn * Vt (x - σ) (r - σ)
  have hF : ContinuousOn (Function.uncurry F) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    ((hV.comp ((continuous_const.add continuous_fst).prodMk
      (continuous_snd.sub continuous_fst))).add
      (continuous_const.mul (hV.comp ((continuous_const.sub continuous_fst).prodMk
        (continuous_snd.sub continuous_fst))))).continuousOn
  have hFt : ContinuousOn (Function.uncurry Ft) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    ((hVt.comp ((continuous_const.add continuous_fst).prodMk
      (continuous_snd.sub continuous_fst))).add
      (continuous_const.mul (hVt.comp ((continuous_const.sub continuous_fst).prodMk
        (continuous_snd.sub continuous_fst))))).continuousOn
  have hderiv : ∀ σ ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ F σ τ) (Ft σ r) (Set.Icc 0 T) r := by
    intro σ _ r _
    have h1 : HasDerivAt (fun τ ↦ V (x + σ) (τ - σ)) (Vt (x + σ) (r - σ)) r := by
      have ha : HasDerivAt (fun τ ↦ τ - σ) 1 r := by simpa using (hasDerivAt_id r).sub_const σ
      exact ((hasDerivAt_slabTimeExt hT hdt (x + σ) (r - σ)).comp r ha).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun τ ↦ V (x - σ) (τ - σ)) (Vt (x - σ) (r - σ)) r := by
      have ha : HasDerivAt (fun τ ↦ τ - σ) 1 r := by simpa using (hasDerivAt_id r).sub_const σ
      exact ((hasDerivAt_slabTimeExt hT hdt (x - σ) (r - σ)).comp r ha).congr_deriv (mul_one _)
    exact (h1.add (h2.const_mul sgn)).hasDerivWithinAt
  have hleib := (intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn hF hFt hderiv
    ⟨le_rfl, hT.le⟩ ht eventually_mem_nhdsWithin (hasDerivWithinAt_id t (Set.Icc 0 T))).const_mul
    (1 / 2 : ℝ)
  have hcongr : ∀ r ∈ Set.Icc 0 T,
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..r, (v (x + r - s) s + sgn * v (x - r + s) s) =
      (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..r, F σ r := by
    intro r hr
    congr 1
    rw [integral_sub_var (f := fun s ↦ v (x + r - s) s + sgn * v (x - r + s) s) r]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le hr.1] at hσ
    have hrs : r - σ ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hσ.2, by linarith [hσ.1, hr.2]⟩
    dsimp [F, V]
    rw [show x + r - (r - σ) = x + σ by ring, show x - r + (r - σ) = x - σ by ring,
      slabTimeExt_eq_on hrs, slabTimeExt_eq_on hrs]
  refine (hleib.congr_of_eventuallyEq (Filter.eventually_of_mem eventually_mem_nhdsWithin hcongr)
    (hcongr t ht)).congr_deriv ?_
  have hF_tt : F t t = v (x + t) 0 + sgn * v (x - t) 0 := by
    dsimp [F, V]
    rw [sub_self, slabTimeExt_eq_on ⟨le_rfl, hT.le⟩, slabTimeExt_eq_on ⟨le_rfl, hT.le⟩]
  have hVt_int : ∫ σ in (0 : ℝ)..t, Ft σ t =
      ∫ s in (0 : ℝ)..t, (vt (x + t - s) s + sgn * vt (x - t + s) s) := by
    rw [integral_sub_var (f := fun s ↦ vt (x + t - s) s + sgn * vt (x - t + s) s) t]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le ht.1] at hσ
    have hts : t - σ ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hσ.2, by linarith [hσ.1, ht.2]⟩
    dsimp [Ft, Vt]
    rw [show x + t - (t - σ) = x + σ by ring, show x - t + (t - σ) = x - σ by ring,
      slabTimeExtDeriv_eq_on hts, slabTimeExtDeriv_eq_on hts]
  rw [hF_tt, mul_one, mul_add, hVt_int]

/-- **Exact temporal derivative of $\overline{L'}(v)$ via $v_t$** (correcting eqs. 2.12 and 3.2 of
`arXiv:2306.07070v1`, which omit the initial boundary trace $\frac{1}{2}(v(x+t, 0) - v(x-t, 0))$
and write $L'(v_t)$ instead of $\overline{L'}(v_t)$):
$\partial_t^{[0, T]} \overline{L'}(v)(x, t) =
\frac{1}{2}(v(x+t, 0) - v(x-t, 0)) + \overline{L'}(v_t)(x, t)$ on $[0, T]$. -/
theorem hasDerivWithinAt_duhamelConjDerivOp_time_eq_vt {v vt : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvt : ContinuousOn (Function.uncurry vt) (slab T))
    (hdt : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ v y r) (vt y s) (Set.Icc 0 T) s)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ duhamelConjDerivOp v x r)
      ((1 / 2 : ℝ) * (v (x + t) 0 - v (x - t) 0) + duhamelConjDerivOp vt x t)
      (Set.Icc 0 T) t := by
  have h := hasDerivWithinAt_duhamel_time_ext_aux (x := x) hT hv hvt hdt ht (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  exact h

/-- **Exact temporal derivative of $L'(v)$ via $v_t$**:
$\partial_t^{[0, T]} L'(v)(x, t) =
\frac{1}{2}(v(x+t, 0) + v(x-t, 0)) + L'(v_t)(x, t)$ on $[0, T]$. -/
theorem hasDerivWithinAt_duhamelDerivOp_time_of_time_deriv {v vt : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvt : ContinuousOn (Function.uncurry vt) (slab T))
    (hdt : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ v y r) (vt y s) (Set.Icc 0 T) s)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ duhamelDerivOp v x r)
      ((1 / 2 : ℝ) * (v (x + t) 0 + v (x - t) 0) + duhamelDerivOp vt x t)
      (Set.Icc 0 T) t := by
  have h := hasDerivWithinAt_duhamel_time_ext_aux (x := x) hT hv hvt hdt ht 1
  simp only [one_mul] at h
  exact h

/-- Alias of `hasDerivWithinAt_duhamelConjDerivOp_time_eq_vt` matching the naming convention of
the time-derivative family. -/
theorem hasDerivWithinAt_duhamelConjDerivOp_time_of_time_deriv {v vt : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvt : ContinuousOn (Function.uncurry vt) (slab T))
    (hdt : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ v y r) (vt y s) (Set.Icc 0 T) s)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ duhamelConjDerivOp v x r)
      ((1 / 2 : ℝ) * (v (x + t) 0 - v (x - t) 0) + duhamelConjDerivOp vt x t)
      (Set.Icc 0 T) t :=
  hasDerivWithinAt_duhamelConjDerivOp_time_eq_vt hT hv hvt hdt ht

private lemma hasDerivAt_duhamel_space_ext_aux {v vt : ℝ → ℝ → ℝ} {T x t : ℝ} (hT : 0 < T)
    (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvt : ContinuousOn (Function.uncurry vt) (slab T))
    (hdt : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ v y r) (vt y s) (Set.Icc 0 T) s)
    (ht : t ∈ Set.Icc 0 T) (sgn : ℝ) :
    HasDerivAt
      (fun y ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (y + t - s) s + sgn * v (y - t + s) s))
      ((1 / 2 : ℝ) * ((v (x + t) 0 - v x t) + sgn * (v x t - v (x - t) 0)) +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (vt (x + t - s) s - sgn * vt (x - t + s) s)) x := by
  let V := slabTimeExt v vt T
  let Vt := slabTimeExtDeriv vt T
  have hV := continuous_slabTimeExt hT hv hvt
  have hVt := continuous_slabTimeExtDeriv hT hvt
  let A : ℝ := x - |t| - 2
  let B : ℝ := x + |t| + 2
  let F₁ : ℝ → ℝ → ℝ := fun z y ↦ V z (y + t - z)
  let Ft₁ : ℝ → ℝ → ℝ := fun z y ↦ Vt z (y + t - z)
  have hF₁ : ContinuousOn (Function.uncurry F₁) (Set.Icc A B ×ˢ Set.Icc (x - 1) (x + 1)) :=
    (hV.comp (continuous_fst.prodMk
      ((continuous_snd.add continuous_const).sub continuous_fst))).continuousOn
  have hFt₁ : ContinuousOn (Function.uncurry Ft₁) (Set.Icc A B ×ˢ Set.Icc (x - 1) (x + 1)) :=
    (hVt.comp (continuous_fst.prodMk
      ((continuous_snd.add continuous_const).sub continuous_fst))).continuousOn
  have hd₁ : ∀ z ∈ Set.Icc A B, ∀ y ∈ Set.Icc (x - 1) (x + 1),
      HasDerivAt (fun τ ↦ F₁ z τ) (Ft₁ z y) y := fun z _ y _ ↦ by
    have ha : HasDerivAt (fun τ ↦ τ + t - z) 1 y := by
      simpa using ((hasDerivAt_id y).add_const t).sub_const z
    exact ((hasDerivAt_slabTimeExt hT hdt z (y + t - z)).comp y ha).congr_deriv (mul_one _)
  have hr_mem₁ : ∀ᶠ y in 𝓝 x, y ∈ Set.Icc A B := by
    filter_upwards [Icc_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)] with y hy
    exact ⟨by dsimp [A]; linarith [abs_nonneg t, hy.1], by dsimp [B]; linarith [abs_nonneg t, hy.2]⟩
  have hs_mem₁ : ∀ᶠ y in 𝓝 x, y + t ∈ Set.Icc A B := by
    filter_upwards [Icc_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)] with y hy
    have ht_le : |t| = t := abs_of_nonneg ht.1
    exact ⟨by dsimp [A]; linarith [hy.1, ht.1], by dsimp [B]; linarith [hy.2, ht_le]⟩
  have hI₁ := intervalIntegral.hasDerivAt_integral_of_continuousOn one_pos hF₁ hFt₁ hd₁
    hr_mem₁ hs_mem₁ (hasDerivAt_id x) ((hasDerivAt_id x).add_const t)
  let F₂ : ℝ → ℝ → ℝ := fun z y ↦ V z (z - y + t)
  let Ft₂ : ℝ → ℝ → ℝ := fun z y ↦ -Vt z (z - y + t)
  have hF₂ : ContinuousOn (Function.uncurry F₂) (Set.Icc A B ×ˢ Set.Icc (x - 1) (x + 1)) :=
    (hV.comp (continuous_fst.prodMk
      ((continuous_fst.sub continuous_snd).add continuous_const))).continuousOn
  have hFt₂ : ContinuousOn (Function.uncurry Ft₂) (Set.Icc A B ×ˢ Set.Icc (x - 1) (x + 1)) :=
    (hVt.comp (continuous_fst.prodMk
      ((continuous_fst.sub continuous_snd).add continuous_const))).neg.continuousOn
  have hd₂ : ∀ z ∈ Set.Icc A B, ∀ y ∈ Set.Icc (x - 1) (x + 1),
      HasDerivAt (fun τ ↦ F₂ z τ) (Ft₂ z y) y := fun z _ y _ ↦ by
    have harg : HasDerivAt (fun τ ↦ z - τ + t) (-1) y := by
      simpa using ((hasDerivAt_id y).const_sub z).add_const t
    exact ((hasDerivAt_slabTimeExt hT hdt z (z - y + t)).comp y harg).congr_deriv (mul_neg_one _)
  have hr_mem₂ : ∀ᶠ y in 𝓝 x, y - t ∈ Set.Icc A B := by
    filter_upwards [Icc_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)] with y hy
    have ht_le : |t| = t := abs_of_nonneg ht.1
    exact ⟨by dsimp [A]; linarith [hy.1, ht_le], by dsimp [B]; linarith [hy.2, ht.1]⟩
  have hI₂ := intervalIntegral.hasDerivAt_integral_of_continuousOn one_pos hF₂ hFt₂ hd₂
    hr_mem₂ hr_mem₁ ((hasDerivAt_id x).sub_const t) (hasDerivAt_id x)
  have hcomb : HasDerivAt
      (fun y ↦ (1 / 2 : ℝ) *
        ((∫ z in y..(y + t), F₁ z y) + sgn * ∫ z in (y - t)..y, F₂ z y))
      ((1 / 2 : ℝ) *
        ((F₁ (x + t) x * 1 - F₁ x x * 1 + ∫ z in x..(x + t), Ft₁ z x) +
          sgn * (F₂ x x * 1 - F₂ (x - t) x * 1 + ∫ z in (x - t)..x, Ft₂ z x))) x :=
    (hI₁.add (hI₂.const_mul sgn)).const_mul (1 / 2 : ℝ)
  have hcongr : ∀ y : ℝ,
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (y + t - s) s + sgn * v (y - t + s) s) =
      (1 / 2 : ℝ) * ((∫ z in y..(y + t), F₁ z y) + sgn * ∫ z in (y - t)..y, F₂ z y) := by
    intro y
    congr 1
    have h_ch1 : ∫ s in (0 : ℝ)..t, v (y + t - s) s = ∫ z in y..(y + t), F₁ z y := by
      have hs1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) (fun z ↦ F₁ z y) (y + t)
      have hs2 : ∫ z in (y + t - t)..(y + t - 0), F₁ z y = ∫ z in y..(y + t), F₁ z y := by
        simp [add_sub_cancel_right]
      rw [← hs2, ← hs1]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      dsimp [F₁, V]
      rw [show y + t - (y + t - s) = s by ring, slabTimeExt_eq_on hsT]
    have h_ch2 : ∫ s in (0 : ℝ)..t, v (y - t + s) s = ∫ z in (y - t)..y, F₂ z y := by
      have hs1 := intervalIntegral.integral_comp_add_right
        (a := 0) (b := t) (fun z ↦ F₂ z y) (y - t)
      have hs2 : ∫ z in (0 + (y - t))..(t + (y - t)), F₂ z y =
          ∫ z in (y - t)..y, F₂ z y := by
        simp [zero_add, add_sub_cancel]
      rw [← hs2, ← hs1]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      dsimp [F₂, V]
      rw [show s + (y - t) = y - t + s by ring, show y - t + s - y + t = s by ring,
        slabTimeExt_eq_on hsT]
    have hi1 := intervalIntegrable_char_plus' hv y ht
    have hi2 := (intervalIntegrable_char_minus' hv y ht).const_mul sgn
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, h_ch1, h_ch2]
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall hcongr)).congr_deriv ?_
  have hd_ch1 : ∫ z in x..(x + t), Ft₁ z x = ∫ s in (0 : ℝ)..t, vt (x + t - s) s := by
    have hs1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) (fun z ↦ Ft₁ z x) (x + t)
    have hs2 : ∫ z in (x + t - t)..(x + t - 0), Ft₁ z x = ∫ z in x..(x + t), Ft₁ z x := by
      simp [add_sub_cancel_right]
    rw [← hs2, ← hs1]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    dsimp [Ft₁, Vt]
    rw [show x + t - (x + t - s) = s by ring, slabTimeExtDeriv_eq_on hsT]
  have hd_ch2 : ∫ z in (x - t)..x, Ft₂ z x = -∫ s in (0 : ℝ)..t, vt (x - t + s) s := by
    have hs1 := intervalIntegral.integral_comp_add_right (a := 0) (b := t) (fun z ↦ Ft₂ z x) (x - t)
    have hs2 : ∫ z in (0 + (x - t))..(t + (x - t)), Ft₂ z x =
        ∫ z in (x - t)..x, Ft₂ z x := by
      simp [zero_add, add_sub_cancel]
    rw [← hs2, ← hs1, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    dsimp [Ft₂, Vt]
    rw [show s + (x - t) = x - t + s by ring, show x - t + s - x + t = s by ring,
      slabTimeExtDeriv_eq_on hsT]
  have hF₁_b : F₁ (x + t) x = v (x + t) 0 := by
    dsimp [F₁, V]; rw [sub_self, slabTimeExt_eq_on ⟨le_rfl, hT.le⟩]
  have hF₁_a : F₁ x x = v x t := by
    dsimp [F₁, V]; rw [add_sub_cancel_left, slabTimeExt_eq_on ht]
  have hF₂_b : F₂ x x = v x t := by
    dsimp [F₂, V]; rw [sub_self, zero_add, slabTimeExt_eq_on ht]
  have hF₂_a : F₂ (x - t) x = v (x - t) 0 := by
    dsimp [F₂, V]; rw [show x - t - x + t = 0 by ring, slabTimeExt_eq_on ⟨le_rfl, hT.le⟩]
  have hi1' := intervalIntegrable_char_plus' hvt x ht
  have hi2' := (intervalIntegrable_char_minus' hvt x ht).const_mul sgn
  rw [hF₁_b, hF₁_a, hF₂_b, hF₂_a, hd_ch1, hd_ch2, intervalIntegral.integral_sub hi1' hi2',
    intervalIntegral.integral_const_mul]
  ring

/-- Spatial derivative of $L'(v)$ via $v_t$:
$\partial_x L'(v)(x, t) =
\frac{1}{2}(v(x + t, 0) - v(x - t, 0)) + \overline{L'}(v_t)(x, t)$ on $[0, T]$. -/
theorem hasDerivAt_duhamelDerivOp_space_of_time_deriv {v vt : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvt : ContinuousOn (Function.uncurry vt) (slab T))
    (hdt : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ v y r) (vt y s) (Set.Icc 0 T) s)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun y ↦ duhamelDerivOp v y t)
      ((1 / 2 : ℝ) * (v (x + t) 0 - v (x - t) 0) + duhamelConjDerivOp vt x t) x := by
  have h := hasDerivAt_duhamel_space_ext_aux (x := x) hT hv hvt hdt ht 1
  simp only [one_mul, ← duhamelDerivOp_apply, ← duhamelConjDerivOp_apply] at h
  refine h.congr_deriv ?_
  ring

/-- Spatial derivative of $\overline{L'}(v)$ via $v_t$:
$\partial_x \overline{L'}(v)(x, t) =
\frac{1}{2}(v(x + t, 0) + v(x - t, 0)) - v(x, t) + L'(v_t)(x, t)$ on $[0, T]$. -/
theorem hasDerivAt_duhamelConjDerivOp_space_of_time_deriv {v vt : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvt : ContinuousOn (Function.uncurry vt) (slab T))
    (hdt : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ v y r) (vt y s) (Set.Icc 0 T) s)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun y ↦ duhamelConjDerivOp v y t)
      ((1 / 2 : ℝ) * (v (x + t) 0 + v (x - t) 0) - v x t + duhamelDerivOp vt x t) x := by
  have h := hasDerivAt_duhamel_space_ext_aux (x := x) hT hv hvt hdt ht (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add,
    ← duhamelConjDerivOp_apply, ← duhamelDerivOp_apply] at h
  refine h.congr_deriv ?_
  ring

/-- Counterexample demonstrating the omitted initial boundary trace
$\frac{1}{2}(v(x + t, 0) - v(x - t, 0))$ in eqs. (2.12) and (3.2) of `arXiv:2306.07070v1`: for
the compactly supported time-independent profile $v(y, s) = \max(0, 1 - (y - 1)^2)^2$
(supported in $[0, 2] \subseteq [-2, 2]$), $v_t \equiv 0$ so $L'(v_t)(0, 1) = 0$, whereas
$\partial_t \overline{L'}(v)(0, 1) = \frac{1}{2}(v(1, 0) - v(-1, 0)) = \frac{1}{2} \ne 0$. -/
theorem errata_duhamelConjDerivOp_time_counterexample :
    ∃ v : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry v) (slab 2) ∧
      (∀ y : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 2, 2 < |y| → v y s = 0) ∧
      (∀ y : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 2,
        HasDerivWithinAt (fun r ↦ v y r) 0 (Set.Icc (0 : ℝ) 2) s) ∧
      deriv (fun r ↦ duhamelConjDerivOp v 0 r) 1 ≠ duhamelDerivOp (fun _ _ ↦ 0) 0 1 := by
  let φ : ℝ → ℝ := fun y ↦ (max 0 (1 - (y - 1) ^ 2)) ^ 2
  refine ⟨fun y _ ↦ φ y, ?_, ?_, fun _ _ _ ↦ hasDerivWithinAt_const _ _ _, ?_⟩
  · have hφ_cont : Continuous φ :=
      (continuous_const.max
        (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))).pow 2
    exact (hφ_cont.comp continuous_fst).continuousOn
  · intro y _ _ hy
    have hle0 : 1 - (y - 1) ^ 2 ≤ 0 := by
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy
        nlinarith
      · rw [abs_of_neg hy0] at hy
        nlinarith
    simp [φ, max_eq_left hle0]
  · have hφ_cont : Continuous φ :=
      (continuous_const.max
        (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))).pow 2
    have hd := hasDerivWithinAt_duhamelConjDerivOp_time_eq_vt
      (v := fun y _ ↦ φ y) (vt := fun _ _ ↦ 0) (T := 2) (by norm_num)
      ((hφ_cont.comp continuous_fst).continuousOn) continuousOn_const
      (fun _ _ _ ↦ hasDerivWithinAt_const _ _ _) (x := 0) (t := 1) ⟨by norm_num, by norm_num⟩
    have hd_at : HasDerivAt (fun r ↦ duhamelConjDerivOp (fun y _ ↦ φ y) 0 r)
        ((1 / 2 : ℝ) * (φ (0 + 1) - φ (0 - 1)) + duhamelConjDerivOp (fun _ _ ↦ 0) 0 1) 1 :=
      hd.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))
    rw [hd_at.deriv, duhamelConjDerivOp_zero, duhamelDerivOp_zero, add_zero]
    have hφ1 : φ (0 + 1) = 1 := by dsimp [φ]; norm_num
    have hφm1 : φ (0 - 1) = 0 := by dsimp [φ]; norm_num
    rw [hφ1, hφm1]
    norm_num

end DuhamelTimeDerivatives

end Papers.arxiv_2306_07070
