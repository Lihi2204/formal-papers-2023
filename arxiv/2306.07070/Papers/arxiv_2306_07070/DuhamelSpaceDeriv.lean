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
public import Papers.arxiv_2306_07070.SlabCalculus

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

/-!
# Spatial-Derivative Calculus and Inhomogeneous Wave Equation for Duhamel Operators

First-order derivatives of `duhamelWaveOp` ($L$), second-order derivatives assuming continuous
spatial differentiability $v_x$, $C^2(\mathrm{slab}\ T)$ regularity of $L(v)$, and the
inhomogeneous 1D wave equation $\partial_t^2 L(v) - \partial_x^2 L(v) = v$, following Section 2 of
`arXiv:2306.07070v1`.

## Main declarations

- `hasDerivWithinAt_duhamelWaveOp_time`, `hasDerivAt_duhamelWaveOp_time`,
  `hasDerivAt_duhamelWaveOp_space`, `contDiffOn_one_duhamelWaveOp`: first derivatives
  $\partial_t L(v) = L'(v)$, $\partial_x L(v) = \overline{L'}(v)$, and $C^1(\mathrm{slab}\ T)$
  regularity of $L(v)$ for continuous $v$.
- `hasDerivAt_duhamelDerivOp_space_of_space_deriv`,
  `hasDerivAt_duhamelConjDerivOp_space_of_space_deriv`,
  `hasDerivWithinAt_duhamelDerivOp_time_of_space_deriv`,
  `hasDerivWithinAt_duhamelConjDerivOp_time_of_space_deriv`,
  `contDiffOn_two_duhamelWaveOp_of_c1_space`: second-order derivatives and $C^2(\mathrm{slab}\ T)$
  regularity of $L(v)$ when $v, v_x \in C(\mathrm{slab}\ T)$.
- `derivWithin_derivWithin_duhamelWaveOp_sub_deriv_deriv`,
  `deriv_deriv_duhamelWaveOp_sub_deriv_deriv`: inhomogeneous wave equation
  $\partial_t^2 L(v) - \partial_x^2 L(v) = v$.

## Source correspondence

- `\label{nonlinear}`, `\label{nonlinear_derivative_conjugate}`
  (eqs. 2.5, 2.8, 2.11) and Proposition 2.1: differentiation of $L$, $L'$,
  and $\overline{L'}$ and inhomogeneous wave equation for $L(v)$.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_07070

open Set Function MeasureTheory Filter
open scoped Topology ContDiff

/-! ### Differentiation of Duhamel operators and inhomogeneous wave equation -/

section DuhamelDifferentiation

private lemma continuousOn_char_time_plus {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hw : ContinuousOn (Function.uncurry w) (slab T)) (x : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ w (x + q.2 - q.1) q.1) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
  hw.comp ((continuous_const.add continuous_snd).sub continuous_fst |>.prodMk
    continuous_fst).continuousOn fun _ hq ↦ mem_slab.mpr hq.1

private lemma continuousOn_char_time_minus {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hw : ContinuousOn (Function.uncurry w) (slab T)) (x : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ w (x - q.2 + q.1) q.1) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
  hw.comp ((continuous_const.sub continuous_snd).add continuous_fst |>.prodMk
    continuous_fst).continuousOn fun _ hq ↦ mem_slab.mpr hq.1

private lemma continuousOn_char_space_plus {w : ℝ → ℝ → ℝ} {T A B t : ℝ}
    (hw : ContinuousOn (Function.uncurry w) (slab T)) (ht : t ∈ Set.Icc 0 T) :
    ContinuousOn (fun q : ℝ × ℝ ↦ w (q.2 + t - q.1) q.1) (Set.Icc 0 t ×ˢ Set.Icc A B) :=
  hw.comp ((continuous_snd.add continuous_const).sub continuous_fst |>.prodMk
    continuous_fst).continuousOn fun _ hq ↦ mem_slab.mpr ⟨hq.1.1, hq.1.2.trans ht.2⟩

private lemma continuousOn_char_space_minus {w : ℝ → ℝ → ℝ} {T A B t : ℝ}
    (hw : ContinuousOn (Function.uncurry w) (slab T)) (ht : t ∈ Set.Icc 0 T) :
    ContinuousOn (fun q : ℝ × ℝ ↦ w (q.2 - t + q.1) q.1) (Set.Icc 0 t ×ˢ Set.Icc A B) :=
  hw.comp ((continuous_snd.sub continuous_const).add continuous_fst |>.prodMk
    continuous_fst).continuousOn fun _ hq ↦ mem_slab.mpr ⟨hq.1.1, hq.1.2.trans ht.2⟩

private lemma continuousOn_primitive_space' {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..q.1, v y q.2) (slab T) := by
  intro q₀ hq₀
  rcases q₀ with ⟨y₀, s₀⟩
  have hs₀ : s₀ ∈ Set.Icc 0 T := mem_slab.mp hq₀
  set A : ℝ := |y₀| + 1
  have hK : IsCompact (Set.Icc (-A) A ×ˢ Set.Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  have hv_K : ContinuousOn (Function.uncurry v) (Set.Icc (-A) A ×ˢ Set.Icc 0 T) :=
    hv.mono fun _ h ↦ mem_slab.mpr h.2
  have hy₀_mem : y₀ ∈ Set.Icc (-A) A :=
    ⟨by dsimp [A]; linarith [neg_abs_le y₀], by dsimp [A]; linarith [le_abs_self y₀]⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-A) A :=
    ⟨by dsimp [A]; linarith [abs_nonneg y₀], by dsimp [A]; linarith [abs_nonneg y₀]⟩
  obtain ⟨w₀, _, hw₀⟩ := hK.exists_isMaxOn ⟨(0, s₀), ⟨h0_mem, hs₀⟩⟩
    (continuous_norm.comp_continuousOn hv_K)
  set M : ℝ := |Function.uncurry v w₀|
  have hv_le : ∀ z ∈ Set.Icc (-A) A, ∀ s ∈ Set.Icc 0 T, |v z s| ≤ M :=
    fun z hz s hs ↦ isMaxOn_iff.mp hw₀ (z, s) ⟨hz, hs⟩
  have hunif := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hv_K)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hA1 : 0 < |y₀| + 1 := by positivity
  have hM1 : 0 < M + 1 := by positivity
  obtain ⟨δ₁, hδ₁, hunif_ball⟩ := hunif (ε / (2 * (|y₀| + 1))) (div_pos hε (by positivity))
  set δ : ℝ := min 1 (min δ₁ (ε / (2 * (M + 1))))
  refine ⟨δ, lt_min one_pos (lt_min hδ₁ (div_pos hε (by positivity))), fun q hq hdist ↦ ?_⟩
  rcases q with ⟨y, s⟩
  have hs : s ∈ Set.Icc 0 T := mem_slab.mp hq
  have hy_dist : |y - y₀| < δ := (le_max_left |y - y₀| |s - s₀|).trans_lt hdist
  have hs_dist : |s - s₀| < δ := (le_max_right |y - y₀| |s - s₀|).trans_lt hdist
  have hy_mem : y ∈ Set.Icc (-A) A := by
    have hδ1 : δ ≤ 1 := min_le_left _ _
    exact ⟨by dsimp [A]; linarith [abs_lt.mp hy_dist, neg_abs_le y₀],
      by dsimp [A]; linarith [abs_lt.mp hy_dist, le_abs_self y₀]⟩
  have hi_0y₀_s := intervalIntegral.intervalIntegrable_slice_left hv_K h0_mem hy₀_mem hs
  have hi_0y₀_s₀ := intervalIntegral.intervalIntegrable_slice_left hv_K h0_mem hy₀_mem hs₀
  have hi_y₀y_s := intervalIntegral.intervalIntegrable_slice_left hv_K hy₀_mem hy_mem hs
  have hsplit : (∫ z in (0 : ℝ)..y, v z s) - (∫ z in (0 : ℝ)..y₀, v z s₀) =
      (∫ z in (0 : ℝ)..y₀, (v z s - v z s₀)) + ∫ z in y₀..y, v z s := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals hi_0y₀_s hi_y₀y_s).symm
    have hsub := (intervalIntegral.integral_sub hi_0y₀_s hi_0y₀_s₀).symm
    rw [hadj, add_sub_right_comm, hsub]
  have h1 : |∫ z in (0 : ℝ)..y₀, (v z s - v z s₀)| ≤ (ε / (2 * (|y₀| + 1))) * |y₀ - 0| := by
    change ‖∫ z in (0 : ℝ)..y₀, (v z s - v z s₀)‖ ≤ (ε / (2 * (|y₀| + 1))) * |y₀ - 0|
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
    have hz_mem : z ∈ Set.Icc (-A) A := uIcc_subset_Icc h0_mem hy₀_mem (uIoc_subset_uIcc hz)
    have hdist_z : dist (z, s) (z, s₀) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      exact hs_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hunif_ball (z, s) ⟨hz_mem, hs⟩ (z, s₀) ⟨hz_mem, hs₀⟩ hdist_z).le
  have h2 : |∫ z in y₀..y, v z s| ≤ M * |y - y₀| := by
    change ‖∫ z in y₀..y, v z s‖ ≤ M * |y - y₀|
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦
      hv_le z (uIcc_subset_Icc hy₀_mem hy_mem (uIoc_subset_uIcc hz)) s hs
  have hb1 : (ε / (2 * (|y₀| + 1))) * |y₀ - 0| < ε / 2 := by
    rw [sub_zero]
    calc (ε / (2 * (|y₀| + 1))) * |y₀|
        < (ε / (2 * (|y₀| + 1))) * (|y₀| + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp [hA1.ne']
  have hb2 : M * |y - y₀| < ε / 2 := by
    have hy_lt : |y - y₀| < ε / (2 * (M + 1)) :=
      hy_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc M * |y - y₀|
        ≤ (M + 1) * |y - y₀| := by nlinarith [abs_nonneg (y - y₀)]
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hy_lt hM1
      _ = ε / 2 := by field_simp [hM1.ne']
  rw [Real.dist_eq, hsplit]
  linarith [abs_add_le (∫ z in (0 : ℝ)..y₀, (v z s - v z s₀)) (∫ z in y₀..y, v z s)]

/-- Time derivative of $L(v)$ (eq. 2.8) within $[0, T]$ ($T > 0$):
$\partial_t^{[0, T]} L(v)(x, t) = L'(v)(x, t)$ for $v \in C(\mathrm{slab}\ T)$. -/
theorem hasDerivWithinAt_duhamelWaveOp_time {v : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hv : ContinuousOn (Function.uncurry v) (slab T)) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ duhamelWaveOp v x r) (duhamelDerivOp v x t) (Set.Icc 0 T) t := by
  let F : ℝ → ℝ → ℝ := fun s r ↦ ∫ y in (x - r + s)..(x + r - s), v y s
  let Ft : ℝ → ℝ → ℝ := fun s r ↦ v (x + r - s) s + v (x - r + s) s
  have hF_slab : ContinuousOn (Function.uncurry F) (Set.Icc 0 T ×ˢ Set.Icc 0 T) := by
    let V : ℝ → ℝ → ℝ := fun y s ↦ ∫ z in (0 : ℝ)..y, v z s
    have hV : ContinuousOn (Function.uncurry V) (slab T) := continuousOn_primitive_space' hv
    refine ((continuousOn_char_time_plus hV x).sub
      (continuousOn_char_time_minus hV x)).congr fun q hq ↦ ?_
    rcases q with ⟨s, r⟩
    have hs_slab : Continuous (fun z ↦ v z s) := continuousOn_univ.mp
      (hv.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ mem_slab.mpr hq.1)
    exact (intervalIntegral.integral_interval_sub_left (μ := volume)
      (hs_slab.intervalIntegrable 0 (x + r - s)) (hs_slab.intervalIntegrable 0 (x - r + s))).symm
  have hFt : ContinuousOn (Function.uncurry Ft) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    (continuousOn_char_time_plus hv x).add (continuousOn_char_time_minus hv x)
  have hderiv : ∀ s ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ F s τ) (Ft s r) (Set.Icc 0 T) r := by
    intro s hs r _
    have hs_cont : Continuous (fun y ↦ v y s) := continuousOn_univ.mp
      (hv.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ mem_slab.mpr hs)
    let G : ℝ → ℝ := fun u ↦ ∫ y in (0 : ℝ)..u, v y s
    have hG : ∀ u : ℝ, HasDerivAt G (v u s) u := fun u ↦
      hs_cont.integral_hasStrictDerivAt 0 u |>.hasDerivAt
    have hplus : HasDerivAt (fun τ ↦ G (x + τ - s)) (v (x + r - s) s) r := by
      have harg : HasDerivAt (fun τ ↦ x + τ - s) 1 r := by
        simpa using ((hasDerivAt_id r).const_add x).sub_const s
      exact ((hG (x + r - s)).comp r harg).congr_deriv (mul_one _)
    have hminus : HasDerivAt (fun τ ↦ G (x - τ + s)) (-v (x - r + s) s) r := by
      have harg : HasDerivAt (fun τ ↦ x - τ + s) (-1) r := by
        simpa using ((hasDerivAt_id r).const_sub x).add_const s
      exact ((hG (x - r + s)).comp r harg).congr_deriv (mul_neg_one _)
    have hF_eq : (fun τ ↦ F s τ) = fun τ ↦ G (x + τ - s) - G (x - τ + s) := by
      ext τ
      exact (intervalIntegral.integral_interval_sub_left
        (hs_cont.intervalIntegrable 0 (x + τ - s)) (hs_cont.intervalIntegrable 0 (x - τ + s))).symm
    rw [hF_eq]
    exact (hplus.sub hminus).hasDerivWithinAt.congr_deriv (by dsimp [Ft]; ring)
  have hleib := (intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn hF_slab hFt
    hderiv ⟨le_rfl, hT.le⟩ ht eventually_mem_nhdsWithin
    (hasDerivWithinAt_id t (Set.Icc 0 T))).const_mul (1 / 2 : ℝ)
  refine hleib.congr_deriv ?_
  have hF_tt : F t t = 0 := by simp [F]
  rw [hF_tt, mul_one, zero_add]
  rfl

/-- Two-sided time derivative of $L(v)$ on $(0, T)$:
$\partial_t L(v)(x, t) = L'(v)(x, t)$ for $t \in (0, T)$. -/
theorem hasDerivAt_duhamelWaveOp_time {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T)) {x t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun r ↦ duhamelWaveOp v x r) (duhamelDerivOp v x t) t :=
  (hasDerivWithinAt_duhamelWaveOp_time (ht.1.trans ht.2) hv (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Spatial derivative of $L(v)$ (eq. 2.11):
$\partial_x L(v)(x, t) = \overline{L'}(v)(x, t)$ for $v \in C(\mathrm{slab}\ T)$ and
$t \in [0, T]$. -/
theorem hasDerivAt_duhamelWaveOp_space {v : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T)) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun y ↦ duhamelWaveOp v y t) (duhamelConjDerivOp v x t) x := by
  let F : ℝ → ℝ → ℝ := fun s y ↦ ∫ z in (y - t + s)..(y + t - s), v z s
  let Fx : ℝ → ℝ → ℝ := fun s y ↦ v (y + t - s) s - v (y - t + s) s
  have hF : ContinuousOn (Function.uncurry F) (Set.Icc 0 t ×ˢ Set.Icc (x - 1) (x + 1)) := by
    let V : ℝ → ℝ → ℝ := fun z s ↦ ∫ w in (0 : ℝ)..z, v w s
    have hV : ContinuousOn (Function.uncurry V) (slab T) := continuousOn_primitive_space' hv
    refine ((continuousOn_char_space_plus hV ht).sub
      (continuousOn_char_space_minus hV ht)).congr fun q hq ↦ ?_
    rcases q with ⟨s, y⟩
    have hs_slab : Continuous (fun z ↦ v z s) := continuousOn_univ.mp
      (hv.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ ↦ mem_slab.mpr ⟨hq.1.1, hq.1.2.trans ht.2⟩)
    exact (intervalIntegral.integral_interval_sub_left (μ := volume)
      (hs_slab.intervalIntegrable 0 (y + t - s)) (hs_slab.intervalIntegrable 0 (y - t + s))).symm
  have hFx : ContinuousOn (Function.uncurry Fx) (Set.Icc 0 t ×ˢ Set.Icc (x - 1) (x + 1)) :=
    (continuousOn_char_space_plus hv ht).sub (continuousOn_char_space_minus hv ht)
  have hderiv : ∀ s ∈ Set.Icc 0 t, ∀ y ∈ Set.Icc (x - 1) (x + 1),
      HasDerivAt (fun z ↦ F s z) (Fx s y) y := by
    intro s hs y _
    have hs_cont : Continuous (fun z ↦ v z s) := continuousOn_univ.mp
      (hv.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ ↦ mem_slab.mpr ⟨hs.1, hs.2.trans ht.2⟩)
    let G : ℝ → ℝ := fun u ↦ ∫ z in (0 : ℝ)..u, v z s
    have hG : ∀ u : ℝ, HasDerivAt G (v u s) u := fun u ↦
      hs_cont.integral_hasStrictDerivAt 0 u |>.hasDerivAt
    have hplus : HasDerivAt (fun z ↦ G (z + t - s)) (v (y + t - s) s) y := by
      have harg : HasDerivAt (fun z ↦ z + t - s) 1 y := by
        simpa using ((hasDerivAt_id y).add_const t).sub_const s
      exact ((hG (y + t - s)).comp y harg).congr_deriv (mul_one _)
    have hminus : HasDerivAt (fun z ↦ G (z - t + s)) (v (y - t + s) s) y := by
      have harg : HasDerivAt (fun z ↦ z - t + s) 1 y := by
        simpa using ((hasDerivAt_id y).sub_const t).add_const s
      exact ((hG (y - t + s)).comp y harg).congr_deriv (mul_one _)
    have hF_eq : (fun z ↦ F s z) = fun z ↦ G (z + t - s) - G (z - t + s) := by
      ext z
      exact (intervalIntegral.integral_interval_sub_left
        (hs_cont.intervalIntegrable 0 (z + t - s)) (hs_cont.intervalIntegrable 0 (z - t + s))).symm
    rw [hF_eq]
    exact hplus.sub hminus
  have hleib := (intervalIntegral.hasDerivAt_integral_upper_of_continuousOn one_pos hF hFx
    hderiv ⟨le_rfl, ht.1⟩ (Eventually.of_forall fun _ ↦ ⟨ht.1, le_rfl⟩)
    (hasDerivAt_const x t)).const_mul (1 / 2 : ℝ)
  refine hleib.congr_deriv ?_
  rw [mul_zero, zero_add]
  rfl

/-- First-order $C^1$ regularity of $L(v)$ on `slab T` ($T > 0$) for
$v \in C(\mathrm{slab}\ T)$. -/
theorem contDiffOn_one_duhamelWaveOp {v : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hv : ContinuousOn (Function.uncurry v) (slab T)) :
    ContDiffOn ℝ 1 (Function.uncurry (duhamelWaveOp v)) (slab T) :=
  contDiffOn_one_slab_of_partials hT (continuousOn_duhamelConjDerivOp hv)
    (continuousOn_duhamelDerivOp hv)
    (fun _ _ ht ↦ hasDerivAt_duhamelWaveOp_space hv ht)
    (fun _ _ ht ↦ hasDerivWithinAt_duhamelWaveOp_time hT hv ht)

private lemma hasDerivAt_char_int_space_aux {v vx : ℝ → ℝ → ℝ} {T x t : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvx : ContinuousOn (Function.uncurry vx) (slab T))
    (hdx : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    (ht : t ∈ Set.Icc 0 T) (sgn : ℝ) :
    HasDerivAt (fun y ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (v (y + t - s) s + sgn * v (y - t + s) s))
      ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (vx (x + t - s) s + sgn * vx (x - t + s) s)) x := by
  let F : ℝ → ℝ → ℝ := fun s y ↦ v (y + t - s) s + sgn * v (y - t + s) s
  let Fx : ℝ → ℝ → ℝ := fun s y ↦ vx (y + t - s) s + sgn * vx (y - t + s) s
  have hF : ContinuousOn (Function.uncurry F) (Set.Icc 0 t ×ˢ Set.Icc (x - 1) (x + 1)) :=
    (continuousOn_char_space_plus hv ht).add
      (continuousOn_const.mul (continuousOn_char_space_minus hv ht))
  have hFx : ContinuousOn (Function.uncurry Fx) (Set.Icc 0 t ×ˢ Set.Icc (x - 1) (x + 1)) :=
    (continuousOn_char_space_plus hvx ht).add
      (continuousOn_const.mul (continuousOn_char_space_minus hvx ht))
  have hderiv : ∀ s ∈ Set.Icc 0 t, ∀ y ∈ Set.Icc (x - 1) (x + 1),
      HasDerivAt (fun z ↦ F s z) (Fx s y) y := by
    intro s hs y _
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have h1 : HasDerivAt (fun z ↦ v (z + t - s) s) (vx (y + t - s) s) y := by
      have ha : HasDerivAt (fun z ↦ z + t - s) 1 y := by
        simpa using ((hasDerivAt_id y).add_const t).sub_const s
      exact ((hdx (y + t - s) s hsT).comp y ha).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun z ↦ v (z - t + s) s) (vx (y - t + s) s) y := by
      have ha : HasDerivAt (fun z ↦ z - t + s) 1 y := by
        simpa using ((hasDerivAt_id y).sub_const t).add_const s
      exact ((hdx (y - t + s) s hsT).comp y ha).congr_deriv (mul_one _)
    exact h1.add (h2.const_mul sgn)
  have hleib := (intervalIntegral.hasDerivAt_integral_upper_of_continuousOn one_pos hF hFx
    hderiv ⟨le_rfl, ht.1⟩ (Eventually.of_forall fun _ ↦ ⟨ht.1, le_rfl⟩)
    (hasDerivAt_const x t)).const_mul (1 / 2 : ℝ)
  refine hleib.congr_deriv ?_
  rw [mul_zero, zero_add]

/-- Spatial derivative of $L'(v)$ assuming $v_x$ is continuous on `slab T`:
$\partial_x L'(v)(x, t) = L'(v_x)(x, t)$ for $t \in [0, T]$. -/
theorem hasDerivAt_duhamelDerivOp_space_of_space_deriv {v vx : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvx : ContinuousOn (Function.uncurry vx) (slab T))
    (hdx : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun y ↦ duhamelDerivOp v y t) (duhamelDerivOp vx x t) x := by
  have h := hasDerivAt_char_int_space_aux (x := x) hv hvx hdx ht 1
  simp only [one_mul] at h
  exact h

/-- Spatial derivative of $\overline{L'}(v)$ assuming $v_x$ is continuous on `slab T`:
$\partial_x \overline{L'}(v)(x, t) = \overline{L'}(v_x)(x, t)$ for $t \in [0, T]$. -/
theorem hasDerivAt_duhamelConjDerivOp_space_of_space_deriv {v vx : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvx : ContinuousOn (Function.uncurry vx) (slab T))
    (hdx : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun y ↦ duhamelConjDerivOp v y t) (duhamelConjDerivOp vx x t) x := by
  have h := hasDerivAt_char_int_space_aux (x := x) hv hvx hdx ht (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  exact h

private lemma hasDerivWithinAt_duhamel_space_deriv_time_aux {v vx : ℝ → ℝ → ℝ} {T x t : ℝ}
    (hT : 0 < T) (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvx : ContinuousOn (Function.uncurry vx) (slab T))
    (hdx : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    (ht : t ∈ Set.Icc 0 T) (sgn : ℝ) :
    HasDerivWithinAt
      (fun r ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..r, (v (x + r - s) s + sgn * v (x - r + s) s))
      ((1 / 2 : ℝ) * (1 + sgn) * v x t +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (vx (x + t - s) s - sgn * vx (x - t + s) s))
      (Set.Icc 0 T) t := by
  let F : ℝ → ℝ → ℝ := fun s r ↦ v (x + r - s) s + sgn * v (x - r + s) s
  let Ft : ℝ → ℝ → ℝ := fun s r ↦ vx (x + r - s) s - sgn * vx (x - r + s) s
  have hF : ContinuousOn (Function.uncurry F) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    (continuousOn_char_time_plus hv x).add
      (continuousOn_const.mul (continuousOn_char_time_minus hv x))
  have hFt : ContinuousOn (Function.uncurry Ft) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    (continuousOn_char_time_plus hvx x).sub
      (continuousOn_const.mul (continuousOn_char_time_minus hvx x))
  have hderiv : ∀ s ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ F s τ) (Ft s r) (Set.Icc 0 T) r := by
    intro s hs r _
    have h1 : HasDerivAt (fun τ ↦ v (x + τ - s) s) (vx (x + r - s) s) r := by
      have ha : HasDerivAt (fun τ ↦ x + τ - s) 1 r := by
        simpa using ((hasDerivAt_id r).const_add x).sub_const s
      exact ((hdx (x + r - s) s hs).comp r ha).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun τ ↦ v (x - τ + s) s) (-vx (x - r + s) s) r := by
      have ha : HasDerivAt (fun τ ↦ x - τ + s) (-1) r := by
        simpa using ((hasDerivAt_id r).const_sub x).add_const s
      exact ((hdx (x - r + s) s hs).comp r ha).congr_deriv (mul_neg_one _)
    exact (h1.add (h2.const_mul sgn)).hasDerivWithinAt.congr_deriv (by dsimp [Ft]; ring)
  have hleib := (intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn hF hFt hderiv
    ⟨le_rfl, hT.le⟩ ht eventually_mem_nhdsWithin (hasDerivWithinAt_id t (Set.Icc 0 T))).const_mul
    (1 / 2 : ℝ)
  refine hleib.congr_deriv ?_
  have hF_tt : F t t = (1 + sgn) * v x t := by dsimp [F]; simp; ring
  rw [hF_tt, mul_one, mul_add]
  ring

/-- Relative temporal derivative of $L'(v)$ assuming $v_x$ is continuous on `slab T` ($T > 0$):
$\partial_t^{[0, T]} L'(v)(x, t) = v(x, t) + \overline{L'}(v_x)(x, t)$ for $t \in [0, T]$. -/
theorem hasDerivWithinAt_duhamelDerivOp_time_of_space_deriv {v vx : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvx : ContinuousOn (Function.uncurry vx) (slab T))
    (hdx : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ duhamelDerivOp v x r)
      (v x t + duhamelConjDerivOp vx x t) (Set.Icc 0 T) t := by
  have h := hasDerivWithinAt_duhamel_space_deriv_time_aux (x := x) hT hv hvx hdx ht 1
  simp only [one_mul, ← duhamelDerivOp_apply, ← duhamelConjDerivOp_apply] at h
  refine h.congr_deriv ?_
  ring

/-- Relative temporal derivative of $\overline{L'}(v)$ assuming $v_x$ is continuous on `slab T`
($T > 0$): $\partial_t^{[0, T]} \overline{L'}(v)(x, t) = L'(v_x)(x, t)$ for $t \in [0, T]$. -/
theorem hasDerivWithinAt_duhamelConjDerivOp_time_of_space_deriv {v vx : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvx : ContinuousOn (Function.uncurry vx) (slab T))
    (hdx : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ duhamelConjDerivOp v x r)
      (duhamelDerivOp vx x t) (Set.Icc 0 T) t := by
  have h := hasDerivWithinAt_duhamel_space_deriv_time_aux (x := x) hT hv hvx hdx ht (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add,
    ← duhamelConjDerivOp_apply, ← duhamelDerivOp_apply] at h
  refine h.congr_deriv ?_
  ring

/-- Second-order $C^2$ regularity of $L(v)$ on `slab T` ($T > 0$) when $v$ and its spatial
derivative $v_x$ are continuous on `slab T`. -/
theorem contDiffOn_two_duhamelWaveOp_of_c1_space {v vx : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvx : ContinuousOn (Function.uncurry vx) (slab T))
    (hdx : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y) :
    ContDiffOn ℝ 2 (Function.uncurry (duhamelWaveOp v)) (slab T) := by
  have hux : ContDiffOn ℝ 1 (Function.uncurry (duhamelConjDerivOp v)) (slab T) :=
    contDiffOn_one_slab_of_partials hT (continuousOn_duhamelConjDerivOp hvx)
      (continuousOn_duhamelDerivOp hvx)
      (fun _ _ ht ↦ hasDerivAt_duhamelConjDerivOp_space_of_space_deriv hv hvx hdx ht)
      (fun _ _ ht ↦ hasDerivWithinAt_duhamelConjDerivOp_time_of_space_deriv hT hv hvx hdx ht)
  have hsum_cont : ContinuousOn (Function.uncurry fun y s ↦ v y s + duhamelConjDerivOp vx y s)
      (slab T) := hv.add (continuousOn_duhamelConjDerivOp hvx)
  have hut : ContDiffOn ℝ 1 (Function.uncurry (duhamelDerivOp v)) (slab T) :=
    contDiffOn_one_slab_of_partials hT (continuousOn_duhamelDerivOp hvx) hsum_cont
      (fun _ _ ht ↦ hasDerivAt_duhamelDerivOp_space_of_space_deriv hv hvx hdx ht)
      (fun _ _ ht ↦ hasDerivWithinAt_duhamelDerivOp_time_of_space_deriv hT hv hvx hdx ht)
  exact contDiffOn_two_slab_of_c1_partials hT hux hut
    (fun _ _ ht ↦ hasDerivAt_duhamelWaveOp_space hv ht)
    (fun _ _ ht ↦ hasDerivWithinAt_duhamelWaveOp_time hT hv ht)

/-- **Inhomogeneous wave equation for $L(v)$ on `slab T`** ($T > 0$):
$\partial_t^{[0,T]} \partial_t^{[0,T]} L(v)(x, t) - \partial_x^2 L(v)(x, t) = v(x, t)$
for every $(x, t) \in \mathrm{slab}\ T$ whenever $v, v_x \in C(\mathrm{slab}\ T)$. -/
theorem derivWithin_derivWithin_duhamelWaveOp_sub_deriv_deriv {v vx : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvx : ContinuousOn (Function.uncurry vx) (slab T))
    (hdx : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    derivWithin (fun r ↦ derivWithin (fun q ↦ duhamelWaveOp v x q) (Set.Icc 0 T) r)
        (Set.Icc 0 T) t -
      deriv (deriv fun y ↦ duhamelWaveOp v y t) x = v x t := by
  have hdt :
      (fun r ↦ derivWithin (fun q ↦ duhamelWaveOp v x q) (Set.Icc 0 T) r) =ᶠ[𝓝[Set.Icc 0 T] t]
      fun r ↦ duhamelDerivOp v x r := by
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    exact (hasDerivWithinAt_duhamelWaveOp_time hT hv hr).derivWithin (uniqueDiffOn_Icc hT r hr)
  have hdx_fn : (fun y ↦ deriv (fun z ↦ duhamelWaveOp v z t) y) =
      fun y ↦ duhamelConjDerivOp v y t := funext fun y ↦
    (hasDerivAt_duhamelWaveOp_space hv ht).deriv
  have hd_tt := hdt.derivWithin_eq (hdt.self_of_nhdsWithin ht)
  have hd_t1 : derivWithin (fun r ↦ duhamelDerivOp v x r) (Set.Icc 0 T) t =
      v x t + duhamelConjDerivOp vx x t :=
    (hasDerivWithinAt_duhamelDerivOp_time_of_space_deriv hT hv hvx hdx ht).derivWithin
      (uniqueDiffOn_Icc hT t ht)
  have hd_xx : deriv (fun y ↦ duhamelConjDerivOp v y t) x = duhamelConjDerivOp vx x t :=
    (hasDerivAt_duhamelConjDerivOp_space_of_space_deriv hv hvx hdx ht).deriv
  rw [hd_tt, hd_t1, show (deriv fun y ↦ duhamelWaveOp v y t) =
    fun y ↦ duhamelConjDerivOp v y t from hdx_fn, hd_xx]
  ring

/-- Interior two-sided inhomogeneous wave equation for $L(v)$ at $(x, t)$ with $t \in (0, T)$:
$\partial_t^2 L(v)(x, t) - \partial_x^2 L(v)(x, t) = v(x, t)$. -/
theorem deriv_deriv_duhamelWaveOp_sub_deriv_deriv {v vx : ℝ → ℝ → ℝ} {T : ℝ}
    (hv : ContinuousOn (Function.uncurry v) (slab T))
    (hvx : ContinuousOn (Function.uncurry vx) (slab T))
    (hdx : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    {x t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    deriv (fun r ↦ deriv (fun q ↦ duhamelWaveOp v x q) r) t -
      deriv (deriv fun y ↦ duhamelWaveOp v y t) x = v x t := by
  have hT : 0 < T := ht.1.trans ht.2
  have hIcc_nhds : Set.Icc (0 : ℝ) T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hev : (fun r ↦ deriv (fun q ↦ duhamelWaveOp v x q) r) =ᶠ[𝓝 t]
      fun r ↦ derivWithin (fun q ↦ duhamelWaveOp v x q) (Set.Icc 0 T) r := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)).symm
  rw [hev.deriv_eq, ← derivWithin_of_mem_nhds hIcc_nhds]
  exact derivWithin_derivWithin_duhamelWaveOp_sub_deriv_deriv hT hv hvx hdx
    (Ioo_subset_Icc_self ht)

end DuhamelDifferentiation

end Papers.arxiv_2306_07070
