module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Devine, Paschalis Karageorgis,
   "Monotonic convergence of positive radial solutions for general quasilinear elliptic
   systems", arXiv:2307.00585, https://arxiv.org/abs/2307.00585, DOI:
   https://doi.org/10.1088/1361-6544/ad2633. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00585.MonotonicityConvexity

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pointwise and Monotonic Comparison for General Quasilinear Systems

Formalization of Section 3 of Devine and Karageorgis (`arXiv:2307.00585v1`):
pointwise comparison of radial solutions and derivatives and strict
antitonicity of the solution and derivative quotients $\mathcal{U}, \mathcal{V}, \mathcal{W},
\mathcal{Y}$.

## Main declarations

- `comparison_lemma`, `comparison_lemma_Ioi`: Lemma 3.1, establishing
  $u(r) > u_0(r)$, $v(r) > v_0(r)$, $u'(r) > u_0'(r)$, and $v'(r) > v_0'(r)$ on $(0, R)$ and
  $(0, \infty)$.
- `monotonic_comparison`, `monotonic_comparison_Ioi`: Theorem 3.2, proving
  that $\mathcal{U} = u/u_0$, $\mathcal{V} = v/v_0$, $\mathcal{W} = u'/u_0'$, and
  $\mathcal{Y} = v'/v_0'$ are strictly decreasing on $(0, R)$ and $(0, \infty)$.

## Source correspondence

- `main.tex`: Section 3, Lemma 3.1, Theorem 3.2, and equations `\eqref{A0}`, `\eqref{ode1}`,
  `\eqref{ode2}`, `\eqref{arg1}`–`\eqref{arg4}` (`arXiv:2307.00585v1`).
-/

@[expose] public section

namespace Papers.arxiv_2307_00585

open Filter MeasureTheory Set Topology

private lemma hypB1_swap {f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ}
    (hb1 : HypB1 f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃) :
    HypB1 f₁ f₂ h₁ h₂ h₃ g₁ g₂ g₃ where
  f₁_cont := hb1.f₁_cont
  f₂_cont := hb1.f₂_cont
  g₁_cont := hb1.h₁_cont
  g₂_cont := hb1.h₂_cont
  g₃_cont := hb1.h₃_cont
  h₁_cont := hb1.g₁_cont
  h₂_cont := hb1.g₂_cont
  h₃_cont := hb1.g₃_cont
  f₁_mono := hb1.f₁_mono
  f₂_mono := hb1.f₂_mono
  g₁_mono := hb1.h₁_mono
  g₂_mono := hb1.h₂_mono
  g₃_mono := hb1.h₃_mono
  h₁_mono := hb1.g₁_mono
  h₂_mono := hb1.g₂_mono
  h₃_mono := hb1.g₃_mono
  f₁_pos := hb1.f₁_pos
  f₂_pos := hb1.f₂_pos
  g₁_pos := hb1.h₁_pos
  g₂_pos := hb1.h₂_pos
  g₃_pos := hb1.h₃_pos
  h₁_pos := hb1.g₁_pos
  h₂_pos := hb1.g₂_pos
  h₃_pos := hb1.g₃_pos

private lemma integral_pos_of_continuous_pos {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b)) (hpos : ∀ x ∈ Ioo a b, 0 < f x) :
    0 < ∫ x in a..b, f x :=
  intervalIntegral.integral_pos hab hcont
    (fun x hx ↦ by
      rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · have ht : Tendsto f (𝓝[<] x) (𝓝 (f x)) := by
          rw [← nhdsWithin_Ioo_eq_nhdsLT hab]
          exact (hcont.continuousWithinAt (right_mem_Icc.mpr hab.le)).mono_left
            (nhdsWithin_mono _ Ioo_subset_Icc_self)
        refine ge_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsLT hab] with y hy
        exact (hpos y hy).le
      · exact (hpos x ⟨hx.1, hxb⟩).le)
    ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hpos ((a + b) / 2) ⟨by linarith, by linarith⟩⟩

private lemma comparison_step {p α R : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ}
    {u v u₀ v₀ : ℝ → ℝ}
    (hp : 1 < p) (hn : 2 ≤ n) (hα : 0 ≤ α) (hα_lt : α < p - 1) (hR : 0 < R)
    (hb1 : HypB1 f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃)
    (hb2 : HypB2 g₁ g₂ g₃ h₁ h₂ h₃)
    (hb5 : HypB5 g₁ g₂ g₃ h₁ h₂ h₃)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ (Ioo 0 R) u v)
    (hsol₀ : IsRadialSysSolution p n α f₁ f₂ h₁ h₂ h₃ (Ioo 0 R) u₀ v₀)
    (hu0 : u₀ 0 < u 0) (hv0 : v₀ 0 < v 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 R)
    (hsub_uv : ∀ s ∈ Ioo 0 r₀, u₀ s < u s ∧ v₀ s < v s) :
    (∀ s ∈ Ioc 0 r₀, deriv u₀ s < deriv u s ∧ deriv v₀ s < deriv v s) ∧
      u₀ r₀ < u r₀ ∧ v₀ r₀ < v r₀ := by
  obtain ⟨hu_pos, hv_pos⟩ :=
    radial_solution_mono hp hn hα hb1 isRadialInterval_Ioo isOpen_Ioo hsol
  obtain ⟨hu₀_pos, hv₀_pos⟩ :=
    radial_solution_mono hp hn hα (hypB1_swap hb1) isRadialInterval_Ioo isOpen_Ioo hsol₀
  have hδ : 0 < deltaConst n p α := deltaConst_pos hn hp hα_lt
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
  have hn1_ne : n - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hn)
  have hdu_lt : ∀ s ∈ Ioc 0 r₀, deriv u₀ s < deriv u s := by
    intro s hs
    have hsI : s ∈ Ioo 0 R := ⟨hs.1, lt_of_le_of_lt hs.2 hr₀.2⟩
    have hsub_s : Icc 0 s ⊆ insert 0 (Ioo 0 R) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · exact mem_insert 0 _
      · exact mem_insert_of_mem 0 ⟨hxpos, lt_of_le_of_lt hx.2 hsI.2⟩
    let Φ : ℝ → ℝ := fun t ↦
      t ^ deltaConst n p α * (deriv u t ^ (p - 1 - α) - deriv u₀ t ^ (p - 1 - α))
    let rhs : ℝ → ℝ := fun t ↦
      (deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * t ^ deltaConst n p α * f₁ t *
        (g₁ (v t) - h₁ (v₀ t))
    have hΦ_cont : ContinuousOn Φ (Icc 0 s) :=
      (Real.continuous_rpow_const hδ.le).continuousOn.mul
        (((Real.continuous_rpow_const (sub_pos.mpr hα_lt).le).comp_continuousOn
          (hsol.u_deriv_cont.mono hsub_s)).sub
          ((Real.continuous_rpow_const (sub_pos.mpr hα_lt).le).comp_continuousOn
            (hsol₀.u_deriv_cont.mono hsub_s)))
    have hv_nonneg : ∀ t ∈ Icc 0 s, 0 ≤ v t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · have hlim : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := by
          rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
          exact (hsol.v_cont 0 (mem_insert 0 _)).mono_left (nhdsWithin_mono 0 (subset_insert 0 _))
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT hR] with y hy
        exact (hsol.v_pos y hy).le
      · exact (hsol.v_pos t ⟨htpos, lt_of_le_of_lt ht.2 hsI.2⟩).le
    have hv₀_nonneg : ∀ t ∈ Icc 0 s, 0 ≤ v₀ t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · have hlim : Tendsto v₀ (𝓝[>] 0) (𝓝 (v₀ 0)) := by
          rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
          exact (hsol₀.v_cont 0 (mem_insert 0 _)).mono_left (nhdsWithin_mono 0 (subset_insert 0 _))
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT hR] with y hy
        exact (hsol₀.v_pos y hy).le
      · exact (hsol₀.v_pos t ⟨htpos, lt_of_le_of_lt ht.2 hsI.2⟩).le
    have hrhs_cont : ContinuousOn rhs (Icc 0 s) :=
      (((continuousOn_const.mul (Real.continuous_rpow_const hδ.le).continuousOn).mul
        (hb1.f₁_cont.mono Icc_subset_Ici_self)).mul
        ((hb1.g₁_cont.comp (hsol.v_cont.mono hsub_s) hv_nonneg).sub
          (hb1.h₁_cont.comp (hsol₀.v_cont.mono hsub_s) hv₀_nonneg)))
    have hderiv : ∀ t ∈ Ioo 0 s, HasDerivAt Φ (rhs t) t := by
      intro t ht
      have htI : t ∈ Ioo 0 R := ⟨ht.1, lt_trans ht.2 hsI.2⟩
      have hd1 := hasDerivAt_rpow_delta_u_rpow hp hn hα_lt isRadialInterval_Ioo isOpen_Ioo
        hsol hu_pos hv_pos htI
      have hd0 := hasDerivAt_rpow_delta_u_rpow hp hn hα_lt isRadialInterval_Ioo isOpen_Ioo
        hsol₀ hu₀_pos hv₀_pos htI
      convert hd1.sub hd0 using 1
      · ext x
        dsimp only [Φ, Pi.sub_apply]
        ring_nf
      · dsimp only [rhs]
        ring
    have hint_eq : ∫ t in (0 : ℝ)..s, rhs t = Φ s := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hΦ_cont hderiv
        (hrhs_cont.intervalIntegrable_of_Icc hs.1.le)]
      simp [Φ, Real.zero_rpow hδ.ne']
    have hpos_int : 0 < ∫ t in (0 : ℝ)..s, rhs t := by
      refine integral_pos_of_continuous_pos hs.1 hrhs_cont fun t ht ↦ ?_
      have htI : t ∈ Ioo 0 R := ⟨ht.1, lt_trans ht.2 hsI.2⟩
      have hvt := (hsub_uv t ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩).2
      have hg1_gt : h₁ (v₀ t) < g₁ (v t) :=
        lt_of_le_of_lt (hb5.g₁_ge (v₀ t) (hsol₀.v_pos t htI))
          (hb2.g₁_strictMono (hsol₀.v_pos t htI) (hsol.v_pos t htI) hvt)
      exact mul_pos (mul_pos (mul_pos (div_pos hδ hn1_pos) (Real.rpow_pos_of_pos ht.1 _))
        (hb1.f₁_pos t ht.1)) (sub_pos.mpr hg1_gt)
    rw [hint_eq] at hpos_int
    have hdiff_pos : 0 < deriv u s ^ (p - 1 - α) - deriv u₀ s ^ (p - 1 - α) :=
      pos_of_mul_pos_right hpos_int (Real.rpow_nonneg hs.1.le _)
    have hrpow_lt : deriv u₀ s ^ (p - 1 - α) < deriv u s ^ (p - 1 - α) := sub_pos.mp hdiff_pos
    by_contra hle
    push Not at hle
    have hge := Real.rpow_le_rpow (hu_pos s hsI).le hle (sub_pos.mpr hα_lt).le
    linarith
  have hdv_lt : ∀ s ∈ Ioc 0 r₀, deriv v₀ s < deriv v s := by
    intro s hs
    have hsI : s ∈ Ioo 0 R := ⟨hs.1, lt_of_le_of_lt hs.2 hr₀.2⟩
    have hsub_s : Icc 0 s ⊆ insert 0 (Ioo 0 R) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · exact mem_insert 0 _
      · exact mem_insert_of_mem 0 ⟨hxpos, lt_of_le_of_lt hx.2 hsI.2⟩
    let Φ : ℝ → ℝ := fun t ↦
      t ^ (n - 1) * (deriv v t ^ (p - 1) - deriv v₀ t ^ (p - 1))
    let rhs : ℝ → ℝ := fun t ↦
      t ^ (n - 1) * f₂ t * (g₂ (v t) * g₃ (deriv u t) - h₂ (v₀ t) * h₃ (deriv u₀ t))
    have hΦ_cont : ContinuousOn Φ (Icc 0 s) :=
      (continuous_pow (n - 1)).continuousOn.mul
        (((Real.continuous_rpow_const (sub_pos.mpr hp).le).comp_continuousOn
          (hsol.v_deriv_cont.mono hsub_s)).sub
          ((Real.continuous_rpow_const (sub_pos.mpr hp).le).comp_continuousOn
            (hsol₀.v_deriv_cont.mono hsub_s)))
    have hv_nonneg : ∀ t ∈ Icc 0 s, 0 ≤ v t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · have hlim : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := by
          rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
          exact (hsol.v_cont 0 (mem_insert 0 _)).mono_left (nhdsWithin_mono 0 (subset_insert 0 _))
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT hR] with y hy
        exact (hsol.v_pos y hy).le
      · exact (hsol.v_pos t ⟨htpos, lt_of_le_of_lt ht.2 hsI.2⟩).le
    have hv₀_nonneg : ∀ t ∈ Icc 0 s, 0 ≤ v₀ t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · have hlim : Tendsto v₀ (𝓝[>] 0) (𝓝 (v₀ 0)) := by
          rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
          exact (hsol₀.v_cont 0 (mem_insert 0 _)).mono_left (nhdsWithin_mono 0 (subset_insert 0 _))
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT hR] with y hy
        exact (hsol₀.v_pos y hy).le
      · exact (hsol₀.v_pos t ⟨htpos, lt_of_le_of_lt ht.2 hsI.2⟩).le
    have hdu_nonneg : ∀ t ∈ Icc 0 s, 0 ≤ deriv u t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · rw [hsol.u_deriv_zero]
      · exact (hu_pos t ⟨htpos, lt_of_le_of_lt ht.2 hsI.2⟩).le
    have hdu₀_nonneg : ∀ t ∈ Icc 0 s, 0 ≤ deriv u₀ t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · rw [hsol₀.u_deriv_zero]
      · exact (hu₀_pos t ⟨htpos, lt_of_le_of_lt ht.2 hsI.2⟩).le
    have hrhs_cont : ContinuousOn rhs (Icc 0 s) :=
      (((continuous_pow (n - 1)).continuousOn.mul (hb1.f₂_cont.mono Icc_subset_Ici_self)).mul
        (((hb1.g₂_cont.comp (hsol.v_cont.mono hsub_s) hv_nonneg).mul
          (hb1.g₃_cont.comp (hsol.u_deriv_cont.mono hsub_s) hdu_nonneg)).sub
          ((hb1.h₂_cont.comp (hsol₀.v_cont.mono hsub_s) hv₀_nonneg).mul
            (hb1.h₃_cont.comp (hsol₀.u_deriv_cont.mono hsub_s) hdu₀_nonneg))))
    have hderiv : ∀ t ∈ Ioo 0 s, HasDerivAt Φ (rhs t) t := by
      intro t ht
      have htI : t ∈ Ioo 0 R := ⟨ht.1, lt_trans ht.2 hsI.2⟩
      have hd1 := hasDerivAt_rpow_v_of_pos isOpen_Ioo hsol hu_pos hv_pos htI
      have hd0 := hasDerivAt_rpow_v_of_pos isOpen_Ioo hsol₀ hu₀_pos hv₀_pos htI
      convert hd1.sub hd0 using 1
      · ext x
        dsimp only [Φ, Pi.sub_apply]
        ring_nf
      · dsimp only [rhs]
        ring
    have hint_eq : ∫ t in (0 : ℝ)..s, rhs t = Φ s := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hΦ_cont hderiv
        (hrhs_cont.intervalIntegrable_of_Icc hs.1.le)]
      simp [Φ, zero_pow hn1_ne]
    have hpos_int : 0 < ∫ t in (0 : ℝ)..s, rhs t := by
      refine integral_pos_of_continuous_pos hs.1 hrhs_cont fun t ht ↦ ?_
      have htI : t ∈ Ioo 0 R := ⟨ht.1, lt_trans ht.2 hsI.2⟩
      have hvt := (hsub_uv t ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩).2
      have hdut := hdu_lt t ⟨ht.1, le_trans ht.2.le hs.2⟩
      have hg2_gt : h₂ (v₀ t) < g₂ (v t) :=
        lt_of_le_of_lt (hb5.g₂_ge (v₀ t) (hsol₀.v_pos t htI))
          (hb2.g₂_strictMono (hsol₀.v_pos t htI) (hsol.v_pos t htI) hvt)
      have hg3_ge : h₃ (deriv u₀ t) ≤ g₃ (deriv u t) :=
        le_trans (hb5.g₃_ge (deriv u₀ t) (hu₀_pos t htI))
          (hb1.g₃_mono (hu₀_pos t htI).le (hu_pos t htI).le hdut.le)
      have hprod_gt : h₂ (v₀ t) * h₃ (deriv u₀ t) < g₂ (v t) * g₃ (deriv u t) := by
        calc h₂ (v₀ t) * h₃ (deriv u₀ t)
            ≤ h₂ (v₀ t) * g₃ (deriv u t) :=
              mul_le_mul_of_nonneg_left hg3_ge (hb1.h₂_pos (v₀ t) (hsol₀.v_pos t htI)).le
          _ < g₂ (v t) * g₃ (deriv u t) :=
              mul_lt_mul_of_pos_right hg2_gt
                (lt_of_lt_of_le (hb1.h₃_pos (deriv u₀ t) (hu₀_pos t htI)) hg3_ge)
      exact mul_pos (mul_pos (pow_pos ht.1 _) (hb1.f₂_pos t ht.1)) (sub_pos.mpr hprod_gt)
    rw [hint_eq] at hpos_int
    have hdiff_pos : 0 < deriv v s ^ (p - 1) - deriv v₀ s ^ (p - 1) :=
      pos_of_mul_pos_right hpos_int (pow_nonneg hs.1.le _)
    have hrpow_lt : deriv v₀ s ^ (p - 1) < deriv v s ^ (p - 1) := sub_pos.mp hdiff_pos
    by_contra hle
    push Not at hle
    have hge := Real.rpow_le_rpow (hv_pos s hsI).le hle (sub_pos.mpr hp).le
    linarith
  have hsub_r₀ : Icc 0 r₀ ⊆ insert 0 (Ioo 0 R) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · exact mem_insert 0 _
    · exact mem_insert_of_mem 0 ⟨hxpos, lt_of_le_of_lt hx.2 hr₀.2⟩
  have hu_r₀ : u₀ r₀ < u r₀ := by
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ u t - u₀ t)
      (fun t ↦ deriv u t - deriv u₀ t) hr₀.1
      ((hsol.u_cont.mono hsub_r₀).sub (hsol₀.u_cont.mono hsub_r₀))
      (fun x hx ↦ ((hsol.u_diff.differentiableAt
        (isOpen_Ioo.mem_nhds ⟨hx.1, lt_trans hx.2 hr₀.2⟩)).hasDerivAt).sub
        ((hsol₀.u_diff.differentiableAt
          (isOpen_Ioo.mem_nhds ⟨hx.1, lt_trans hx.2 hr₀.2⟩)).hasDerivAt))
    have hslope_pos : 0 < ((u r₀ - u₀ r₀) - (u 0 - u₀ 0)) / (r₀ - 0) := by
      rw [← heq]
      exact sub_pos.mpr (hdu_lt c ⟨hc.1, hc.2.le⟩)
    have hnum_pos : 0 < (u r₀ - u₀ r₀) - (u 0 - u₀ 0) :=
      (div_pos_iff_of_pos_right (sub_pos.mpr hr₀.1)).mp hslope_pos
    linarith
  have hv_r₀ : v₀ r₀ < v r₀ := by
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ v t - v₀ t)
      (fun t ↦ deriv v t - deriv v₀ t) hr₀.1
      ((hsol.v_cont.mono hsub_r₀).sub (hsol₀.v_cont.mono hsub_r₀))
      (fun x hx ↦ ((hsol.v_diff.differentiableAt
        (isOpen_Ioo.mem_nhds ⟨hx.1, lt_trans hx.2 hr₀.2⟩)).hasDerivAt).sub
        ((hsol₀.v_diff.differentiableAt
          (isOpen_Ioo.mem_nhds ⟨hx.1, lt_trans hx.2 hr₀.2⟩)).hasDerivAt))
    have hslope_pos : 0 < ((v r₀ - v₀ r₀) - (v 0 - v₀ 0)) / (r₀ - 0) := by
      rw [← heq]
      exact sub_pos.mpr (hdv_lt c ⟨hc.1, hc.2.le⟩)
    have hnum_pos : 0 < (v r₀ - v₀ r₀) - (v 0 - v₀ 0) :=
      (div_pos_iff_of_pos_right (sub_pos.mpr hr₀.1)).mp hslope_pos
    linarith
  exact ⟨fun s hs ↦ ⟨hdu_lt s hs, hdv_lt s hs⟩, hu_r₀, hv_r₀⟩

/-- **Lemma 3.1 (Comparison lemma)**: under `(B1)`, `(B2)`, `(B5)`, $p > 1$,
$n \ge 2$, and $\alpha \ge 0$, if $(u, v)$ and $(u_0, v_0)$ are non-constant positive radial
solutions of `\eqref{Sys1}` and `\eqref{Sys2}` in $B_R$ with $u(0) > u_0(0)$ and $v(0) > v_0(0)$,
then $u(r) > u_0(r)$, $v(r) > v_0(r)$, $u'(r) > u_0'(r)$, and $v'(r) > v_0'(r)$ for all
$r \in (0, R)$. -/
theorem comparison_lemma {p α R : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ}
    {u v u₀ v₀ : ℝ → ℝ}
    (hp : 1 < p) (hn : 2 ≤ n) (hα : 0 ≤ α) (hR : 0 < R)
    (hb1 : HypB1 f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃)
    (hb2 : HypB2 g₁ g₂ g₃ h₁ h₂ h₃)
    (hb5 : HypB5 g₁ g₂ g₃ h₁ h₂ h₃)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ (Ioo 0 R) u v)
    (hsol₀ : IsRadialSysSolution p n α f₁ f₂ h₁ h₂ h₃ (Ioo 0 R) u₀ v₀)
    (hu0 : u₀ 0 < u 0) (hv0 : v₀ 0 < v 0) :
    ∀ r ∈ Ioo 0 R,
      u₀ r < u r ∧ v₀ r < v r ∧ deriv u₀ r < deriv u r ∧ deriv v₀ r < deriv v r := by
  have hα_lt : α < p - 1 := by
    by_contra hge
    push Not at hge
    exact radial_solution_nonexistence hp hn hge hR hb1 hsol
  have huv_lt : ∀ r ∈ Ioo 0 R, u₀ r < u r ∧ v₀ r < v r := by
    intro R' hR'
    let T : Set ℝ :=
      {x | x ∈ Icc (0 : ℝ) R' ∧ ∀ s ∈ Icc (0 : ℝ) x, u₀ s < u s ∧ v₀ s < v s}
    have hsub_R' : Icc 0 R' ⊆ insert 0 (Ioo 0 R) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · exact mem_insert 0 _
      · exact mem_insert_of_mem 0 ⟨hxpos, lt_of_le_of_lt hx.2 hR'.2⟩
    have h0_mem_T : (0 : ℝ) ∈ T := ⟨left_mem_Icc.mpr hR'.1.le, fun s hs ↦ by
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      exact ⟨hu0, hv0⟩⟩
    have hT_ne : T.Nonempty := ⟨0, h0_mem_T⟩
    have hT_bdd : BddAbove T := ⟨R', fun _ hx ↦ hx.1.2⟩
    set c : ℝ := sSup T
    have hc_mem : c ∈ Icc (0 : ℝ) R' :=
      ⟨le_csSup hT_bdd h0_mem_T, csSup_le hT_ne (fun _ hx ↦ hx.1.2)⟩
    have hc_mem_T : c ∈ T := by
      refine ⟨hc_mem, fun s hs ↦ ?_⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · rcases eq_or_lt_of_le hc_mem.1 with hc0 | hcpos
        · rw [← hc0]; exact ⟨hu0, hv0⟩
        · have hsub_lt : ∀ t ∈ Ioo 0 c, u₀ t < u t ∧ v₀ t < v t := by
            intro t ht
            obtain ⟨y, hyT, hty⟩ := exists_lt_of_lt_csSup hT_ne ht.2
            exact hyT.2 t ⟨ht.1.le, hty.le⟩
          exact (comparison_step hp hn hα hα_lt hR hb1 hb2 hb5 hsol hsol₀ hu0 hv0
            ⟨hcpos, lt_of_le_of_lt hc_mem.2 hR'.2⟩ hsub_lt).2
      · obtain ⟨y, hyT, hys⟩ := exists_lt_of_lt_csSup hT_ne hs_lt
        exact hyT.2 s ⟨hs.1, hys.le⟩
    have hc_eq : c = R' := by
      by_contra hne
      have hc_lt : c < R' := lt_of_le_of_ne hc_mem.2 hne
      have hc_uv := hc_mem_T.2 c (right_mem_Icc.mpr hc_mem.1)
      have hcont_u : ContinuousWithinAt (fun t : ℝ ↦ u t - u₀ t) (Icc (0 : ℝ) R') c :=
        ((hsol.u_cont.mono hsub_R').sub (hsol₀.u_cont.mono hsub_R')).continuousWithinAt hc_mem
      have hcont_v : ContinuousWithinAt (fun t : ℝ ↦ v t - v₀ t) (Icc (0 : ℝ) R') c :=
        ((hsol.v_cont.mono hsub_R').sub (hsol₀.v_cont.mono hsub_R')).continuousWithinAt hc_mem
      have hev := (hcont_u.eventually (Ioi_mem_nhds (sub_pos.mpr hc_uv.1))).and
        (hcont_v.eventually (Ioi_mem_nhds (sub_pos.mpr hc_uv.2)))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδpos, hδ⟩ := hev
      set c' : ℝ := min R' (c + δ / 2)
      have hc_lt_c' : c < c' := lt_min hc_lt (by linarith)
      have hc'_mem : c' ∈ Icc (0 : ℝ) R' := ⟨le_trans hc_mem.1 hc_lt_c'.le, min_le_left _ _⟩
      have hc'_mem_T : c' ∈ T := by
        refine ⟨hc'_mem, fun s hs ↦ ?_⟩
        rcases le_or_gt s c with hsc | hcs
        · exact hc_mem_T.2 s ⟨hs.1, hsc⟩
        · have hs_mem : s ∈ Icc (0 : ℝ) R' := ⟨hs.1, le_trans hs.2 hc'_mem.2⟩
          have hdist : dist s c < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hcs)]
            have hs_le : s ≤ c + δ / 2 := le_trans hs.2 (min_le_right _ _)
            linarith
          have hpos_s := hδ hdist hs_mem
          exact ⟨sub_pos.mp hpos_s.1, sub_pos.mp hpos_s.2⟩
      linarith [le_csSup hT_bdd hc'_mem_T]
    have hR'_mem_T : R' ∈ T := hc_eq ▸ hc_mem_T
    exact hR'_mem_T.2 R' (right_mem_Icc.mpr hR'.1.le)
  intro r hr
  obtain ⟨r', hrr', hr'R⟩ := exists_between hr.2
  have hstep := comparison_step hp hn hα hα_lt hR hb1 hb2 hb5 hsol hsol₀ hu0 hv0
    ⟨lt_trans hr.1 hrr', hr'R⟩ (fun s hs ↦ huv_lt s ⟨hs.1, lt_trans hs.2 hr'R⟩)
  exact ⟨(huv_lt r hr).1, (huv_lt r hr).2, (hstep.1 r ⟨hr.1, hrr'.le⟩).1,
    (hstep.1 r ⟨hr.1, hrr'.le⟩).2⟩

private lemma isRadialSysSolution_Ioi_to_Ioo {p α R : ℝ} {n : ℕ}
    {f₁ f₂ g₁ g₂ g₃ : ℝ → ℝ} {u v : ℝ → ℝ}
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ (Ioi 0) u v) :
    IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ (Ioo 0 R) u v where
  u_cont := hsol.u_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
    (fun hx' ↦ mem_insert_of_mem 0 hx'.1))
  v_cont := hsol.v_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
    (fun hx' ↦ mem_insert_of_mem 0 hx'.1))
  u_deriv_cont := hsol.u_deriv_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
    (fun hx' ↦ mem_insert_of_mem 0 hx'.1))
  v_deriv_cont := hsol.v_deriv_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
    (fun hx' ↦ mem_insert_of_mem 0 hx'.1))
  u_diff := hsol.u_diff.mono Ioo_subset_Ioi_self
  v_diff := hsol.v_diff.mono Ioo_subset_Ioi_self
  u_deriv_zero := hsol.u_deriv_zero
  v_deriv_zero := hsol.v_deriv_zero
  u_pos := fun s hs ↦ hsol.u_pos s hs.1
  v_pos := fun s hs ↦ hsol.v_pos s hs.1
  u_nontriv := fun s hs ↦ hsol.u_nontriv s hs.1
  v_nontriv := fun s hs ↦ hsol.v_nontriv s hs.1
  eq₁ := fun s hs ↦ hsol.eq₁ s hs.1
  eq₂ := fun s hs ↦ hsol.eq₂ s hs.1

/-- Global version of Lemma 3.1 on $\mathbb{R}^n$ (`Ioi 0`). -/
theorem comparison_lemma_Ioi {p α : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ}
    {u v u₀ v₀ : ℝ → ℝ}
    (hp : 1 < p) (hn : 2 ≤ n) (hα : 0 ≤ α)
    (hb1 : HypB1 f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃)
    (hb2 : HypB2 g₁ g₂ g₃ h₁ h₂ h₃)
    (hb5 : HypB5 g₁ g₂ g₃ h₁ h₂ h₃)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ (Ioi 0) u v)
    (hsol₀ : IsRadialSysSolution p n α f₁ f₂ h₁ h₂ h₃ (Ioi 0) u₀ v₀)
    (hu0 : u₀ 0 < u 0) (hv0 : v₀ 0 < v 0) :
    ∀ r ∈ Ioi 0,
      u₀ r < u r ∧ v₀ r < v r ∧ deriv u₀ r < deriv u r ∧ deriv v₀ r < deriv v r := by
  intro r hr
  have hR : 0 < r + 1 := by linarith [mem_Ioi.mp hr]
  exact comparison_lemma hp hn hα hR hb1 hb2 hb5
    (isRadialSysSolution_Ioi_to_Ioo hsol)
    (isRadialSysSolution_Ioi_to_Ioo hsol₀)
    hu0 hv0 r ⟨hr, by linarith⟩

private lemma antitone_diff_of_hasDerivAt_mul {a b : ℝ} {A A' F q : ℝ → ℝ}
    (hab : a < b)
    (hA_cont : ContinuousOn A (Icc a b))
    (hA'_cont : ContinuousOn A' (Icc a b))
    (hAF_cont : ContinuousOn (fun s ↦ A s * F s) (Icc a b))
    (hq_cont : ContinuousOn q (Icc a b))
    (hA_pos : ∀ s ∈ Icc a b, 0 < A s)
    (hA'_pos : ∀ s ∈ Ioo a b, 0 < A' s)
    (hA_deriv : ∀ s ∈ Ioo a b, HasDerivAt A (A' s) s)
    (hAF_deriv : ∀ s ∈ Ioo a b, HasDerivAt (fun t ↦ A t * F t) (A' s * q s) s)
    (hq_anti : StrictAntiOn q (Icc a b)) :
    A b * q b - A b * F b < A a * q a - A a * F a := by
  have hint_AF : ∫ s in a..b, A' s * q s = A b * F b - A a * F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hAF_cont hAF_deriv
      ((hA'_cont.mul hq_cont).intervalIntegrable_of_Icc hab.le)
  have hint_A : ∫ s in a..b, A' s * q b = (A b - A a) * q b := by
    rw [intervalIntegral.integral_mul_const]
    have hA_int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hA_cont hA_deriv
      (hA'_cont.intervalIntegrable_of_Icc hab.le)
    rw [hA_int]
  have hint_pos : 0 < ∫ s in a..b, A' s * (q s - q b) := by
    refine integral_pos_of_continuous_pos hab (hA'_cont.mul (hq_cont.sub continuousOn_const))
      fun s hs ↦ ?_
    have hq_gt : q b < q s :=
      hq_anti (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr hab.le) hs.2
    exact mul_pos (hA'_pos s hs) (sub_pos.mpr hq_gt)
  have hint_sub : ∫ s in a..b, A' s * (q s - q b) =
      (∫ s in a..b, A' s * q s) - (∫ s in a..b, A' s * q b) := by
    have heq : (fun s ↦ A' s * (q s - q b)) = (fun s ↦ A' s * q s - A' s * q b) := by
      ext s
      ring
    rw [heq]
    exact intervalIntegral.integral_sub
      ((hA'_cont.mul hq_cont).intervalIntegrable_of_Icc hab.le)
      ((hA'_cont.mul continuousOn_const).intervalIntegrable_of_Icc hab.le)
  rw [hint_sub, hint_AF, hint_A] at hint_pos
  have h1 : A b * q b - A b * F b < A a * q b - A a * F a := by linarith
  have hq_ba : q b < q a := hq_anti (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have h2 : A a * q b - A a * F a < A a * q a - A a * F a := by
    nlinarith [hA_pos a (left_mem_Icc.mpr hab.le)]
  linarith

/-- **Theorem 3.2 (Monotonic comparison)**: assume `(B1)`–`(B3)`, `(B5)`, $p > 1$,
$n \ge 2$, and $\alpha \ge 0$. If $(u, v)$ and $(u_0, v_0)$ are non-constant positive radial
solutions of `\eqref{Sys1}` and `\eqref{Sys2}` in $B_R$ with $u(0) > 0$, $v(0) > 0$, and
`(u₀, v₀)` satisfying `\eqref{origin}`, then $\mathcal{U}(r) = u(r)/u_0(r)$,
$\mathcal{V}(r) = v(r)/v_0(r)$, $\mathcal{W}(r) = u'(r)/u_0'(r)$, and
$\mathcal{Y}(r) = v'(r)/v_0'(r)$ are strictly decreasing throughout $(0, R)$. -/
theorem monotonic_comparison {p α R : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ}
    {u v u₀ v₀ : ℝ → ℝ}
    (hp : 1 < p) (hn : 2 ≤ n) (hα : 0 ≤ α) (hR : 0 < R)
    (hb1 : HypB1 f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃)
    (hb2 : HypB2 g₁ g₂ g₃ h₁ h₂ h₃)
    (hb3 : HypB3 g₁ g₂ g₃ h₁ h₂ h₃)
    (hb5 : HypB5 g₁ g₂ g₃ h₁ h₂ h₃)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ (Ioo 0 R) u v)
    (hsol₀ : IsRadialSysSolution p n α f₁ f₂ h₁ h₂ h₃ (Ioo 0 R) u₀ v₀)
    (hu0 : 0 < u 0) (hv0 : 0 < v 0)
    (horig : OriginDecayCond u₀ v₀) :
    StrictAntiOn (quotientU u u₀) (Ioo 0 R) ∧
      StrictAntiOn (quotientV v v₀) (Ioo 0 R) ∧
      StrictAntiOn (quotientW u u₀) (Ioo 0 R) ∧
      StrictAntiOn (quotientY v v₀) (Ioo 0 R) := by
  have hα_lt : α < p - 1 := by
    by_contra hge
    push Not at hge
    exact radial_solution_nonexistence hp hn hge hR hb1 hsol
  have hδ : 0 < deltaConst n p α := deltaConst_pos hn hp hα_lt
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
  have hn1_ne : n - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hn)
  obtain ⟨hu_pos, hv_pos⟩ :=
    radial_solution_mono hp hn hα hb1 isRadialInterval_Ioo isOpen_Ioo hsol
  obtain ⟨hu₀_pos, hv₀_pos⟩ :=
    radial_solution_mono hp hn hα (hypB1_swap hb1) isRadialInterval_Ioo isOpen_Ioo hsol₀
  obtain ⟨hdu_diff, hdv_diff⟩ :=
    radial_solution_deriv2_diff hp isRadialInterval_Ioo isOpen_Ioo hsol hu_pos hv_pos
  obtain ⟨hdu₀_diff, hdv₀_diff⟩ :=
    radial_solution_deriv2_diff hp isRadialInterval_Ioo isOpen_Ioo hsol₀ hu₀_pos hv₀_pos
  have h_ico_eq : insert 0 (Ioo 0 R) = Ico 0 R := by
    ext x
    simp only [mem_insert_iff, mem_Ioo, mem_Ico]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hR⟩
      · exact ⟨h1.le, h2⟩
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact Or.inl rfl
      · exact Or.inr ⟨h1', h2⟩
  have hdu₀₂_pos : ∀ r ∈ Ioo 0 R, 0 < deriv (deriv u₀) r :=
    (radial_solution_convex hp hn hα hα_lt (hypB1_swap hb1) isRadialInterval_Ioo isOpen_Ioo
      (by rw [h_ico_eq]; exact convex_Ico 0 R)
      (by rw [h_ico_eq, interior_Ico]) hsol₀).2.2.1
  have hcomp := comparison_lemma hp hn hα hR hb1 hb2 hb5 hsol hsol₀
    (by rw [horig.u₀_zero]; exact hu0) (by rw [horig.v₀_zero]; exact hv0)
  have hu₀_pos_val : ∀ r ∈ Ioo 0 R, 0 < u₀ r := fun r hr ↦ by
    rw [← horig.u₀_zero]
    exact hsol₀.u_nontriv r hr
  have hv₀_pos_val : ∀ r ∈ Ioo 0 R, 0 < v₀ r := fun r hr ↦ by
    rw [← horig.v₀_zero]
    exact hsol₀.v_nontriv r hr
  have hU_gt : ∀ r ∈ Ioo 0 R, 1 < quotientU u u₀ r := fun r hr ↦ by
    rw [quotientU_def, one_lt_div (hu₀_pos_val r hr)]
    exact (hcomp r hr).1
  have hV_gt : ∀ r ∈ Ioo 0 R, 1 < quotientV v v₀ r := fun r hr ↦ by
    rw [quotientV_def, one_lt_div (hv₀_pos_val r hr)]
    exact (hcomp r hr).2.1
  have hW_gt : ∀ r ∈ Ioo 0 R, 1 < quotientW u u₀ r := fun r hr ↦ by
    rw [quotientW_def, one_lt_div (hu₀_pos r hr)]
    exact (hcomp r hr).2.2.1
  have hY_gt : ∀ r ∈ Ioo 0 R, 1 < quotientY v v₀ r := fun r hr ↦ by
    rw [quotientY_def, one_lt_div (hv₀_pos r hr)]
    exact (hcomp r hr).2.2.2
  have hU_deriv : ∀ r ∈ Ioo 0 R,
      HasDerivAt (quotientU u u₀)
        ((deriv u r * u₀ r - u r * deriv u₀ r) / u₀ r ^ 2) r := fun r hr ↦
    ((hsol.u_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt.fun_div
      (hsol₀.u_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
      (hu₀_pos_val r hr).ne')
  have hV_deriv : ∀ r ∈ Ioo 0 R,
      HasDerivAt (quotientV v v₀)
        ((deriv v r * v₀ r - v r * deriv v₀ r) / v₀ r ^ 2) r := fun r hr ↦
    ((hsol.v_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt.fun_div
      (hsol₀.v_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
      (hv₀_pos_val r hr).ne')
  have hW_deriv : ∀ r ∈ Ioo 0 R,
      HasDerivAt (quotientW u u₀)
        ((deriv (deriv u) r * deriv u₀ r - deriv u r * deriv (deriv u₀) r) /
          deriv u₀ r ^ 2) r := fun r hr ↦
    ((hdu_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt.fun_div
      (hdu₀_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
      (hu₀_pos r hr).ne')
  have hY_deriv : ∀ r ∈ Ioo 0 R,
      HasDerivAt (quotientY v v₀)
        ((deriv (deriv v) r * deriv v₀ r - deriv v r * deriv (deriv v₀) r) /
          deriv v₀ r ^ 2) r := fun r hr ↦
    ((hdv_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt.fun_div
      (hdv₀_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
      (hv₀_pos r hr).ne')
  have hU_cont : ContinuousOn (quotientU u u₀) (Ioo 0 R) :=
    fun r hr ↦ (hU_deriv r hr).continuousAt.continuousWithinAt
  have hV_cont : ContinuousOn (quotientV v v₀) (Ioo 0 R) :=
    fun r hr ↦ (hV_deriv r hr).continuousAt.continuousWithinAt
  have hW_cont : ContinuousOn (quotientW u u₀) (Ioo 0 R) :=
    fun r hr ↦ (hW_deriv r hr).continuousAt.continuousWithinAt
  have hY_cont : ContinuousOn (quotientY v v₀) (Ioo 0 R) :=
    fun r hr ↦ (hY_deriv r hr).continuousAt.continuousWithinAt
  let A : ℝ → ℝ := fun r ↦ r ^ deltaConst n p α * deriv u₀ r ^ (p - 1 - α)
  let A' : ℝ → ℝ := fun r ↦
    (deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * r ^ deltaConst n p α * f₁ r * h₁ (v₀ r)
  let B : ℝ → ℝ := fun r ↦ r ^ (n - 1) * deriv v₀ r ^ (p - 1)
  let B' : ℝ → ℝ := fun r ↦ r ^ (n - 1) * f₂ r * h₂ (v₀ r) * h₃ (deriv u₀ r)
  let q₁ : ℝ → ℝ := fun r ↦ quotientQ g₁ h₁ (quotientV v v₀ r) (v₀ r)
  let q₂₃ : ℝ → ℝ := fun r ↦
    quotientQ g₂ h₂ (quotientV v v₀ r) (v₀ r) *
      quotientQ g₃ h₃ (quotientW u u₀ r) (deriv u₀ r)
  let H₁ : ℝ → ℝ := fun r ↦ A r * q₁ r - A r * quotientW u u₀ r ^ (p - 1 - α)
  let Hu : ℝ → ℝ := fun r ↦ u₀ r * quotientW u u₀ r - u₀ r * quotientU u u₀ r
  let H₂ : ℝ → ℝ := fun r ↦ B r * q₂₃ r - B r * quotientY v v₀ r ^ (p - 1)
  let Hv : ℝ → ℝ := fun r ↦ v₀ r * quotientY v v₀ r - v₀ r * quotientV v v₀ r
  have hH₁_lim : Tendsto H₁ (𝓝[>] 0) (𝓝 0) := by
    have hterm1 : Tendsto (fun r ↦ A r * q₁ r) (𝓝[>] 0) (𝓝 0) := by
      have hbound_lim : Tendsto (fun r ↦
          (deltaConst n p α / (((n - 1 : ℕ) : ℝ) * (deltaConst n p α + 1))) *
            r ^ (deltaConst n p α + 1) * f₁ r * g₁ (v r)) (𝓝[>] 0) (𝓝 0) := by
        have h0_rpow : (0 : ℝ) ^ (deltaConst n p α + 1) = 0 :=
          Real.zero_rpow (by linarith)
        have hr_lim : Tendsto (fun r : ℝ ↦ r ^ (deltaConst n p α + 1)) (𝓝[>] 0) (𝓝 0) := by
          have h1 : Tendsto (fun r : ℝ ↦ r ^ (deltaConst n p α + 1))
              (𝓝 0) (𝓝 ((0 : ℝ) ^ (deltaConst n p α + 1))) :=
            (Real.continuous_rpow_const (by linarith : 0 ≤ deltaConst n p α + 1)).tendsto 0
          rw [h0_rpow] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        have hf1_lim : Tendsto f₁ (𝓝[>] 0) (𝓝 (f₁ 0)) :=
          (hb1.f₁_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        have hv_lim : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := by
          rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
          exact (hsol.v_cont 0 (mem_insert 0 _)).mono_left (nhdsWithin_mono 0 (subset_insert 0 _))
        have hg1_lim : Tendsto (fun r ↦ g₁ (v r)) (𝓝[>] 0) (𝓝 (g₁ (v 0))) := by
          have hv0_nonneg : 0 ≤ v 0 := by
            refine ge_of_tendsto hv_lim ?_
            filter_upwards [Ioo_mem_nhdsGT hR] with y hy
            exact (hsol.v_pos y hy).le
          exact (hb1.g₁_cont (v 0) hv0_nonneg).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv_lim
              (by
                filter_upwards [Ioo_mem_nhdsGT hR] with y hy
                exact mem_Ici.mpr (hsol.v_pos y hy).le))
        have hprod := ((hr_lim.const_mul
          (deltaConst n p α / (((n - 1 : ℕ) : ℝ) * (deltaConst n p α + 1)))).mul
            hf1_lim).mul hg1_lim
        simpa using hprod
      refine squeeze_zero' ?_ ?_ hbound_lim
      · filter_upwards [Ioo_mem_nhdsGT hR] with r hr
        dsimp only [A, q₁]
        rw [quotientQ_def, quotientV_def, div_mul_cancel₀ (v r) (hv₀_pos_val r hr).ne']
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _)
          (Real.rpow_nonneg (hu₀_pos r hr).le _))
          (div_nonneg (hb1.g₁_pos (v r) (hsol.v_pos r hr)).le
            (hb1.h₁_pos (v₀ r) (hsol₀.v_pos r hr)).le)
      · filter_upwards [Ioo_mem_nhdsGT hR] with r hr
        have hbd₀ := u_rpow_div_r_le hp hn hα hα_lt (hypB1_swap hb1) isRadialInterval_Ioo
          isOpen_Ioo hsol₀ hr
        have hAq_eq : A r * q₁ r = r ^ deltaConst n p α * deriv u₀ r ^ (p - 1 - α) *
            (g₁ (v r) / h₁ (v₀ r)) := by
          dsimp only [A, q₁]
          rw [quotientQ_def, quotientV_def, div_mul_cancel₀ (v r) (hv₀_pos_val r hr).ne']
        rw [hAq_eq]
        have hrpow_eq : r ^ (deltaConst n p α + 1) = r ^ deltaConst n p α * r :=
          Real.rpow_add_one hr.1.ne' _
        have hfac_nonneg : 0 ≤ r ^ (deltaConst n p α + 1) * (g₁ (v r) / h₁ (v₀ r)) :=
          mul_nonneg (Real.rpow_nonneg hr.1.le _)
            (div_nonneg (hb1.g₁_pos (v r) (hsol.v_pos r hr)).le
              (hb1.h₁_pos (v₀ r) (hsol₀.v_pos r hr)).le)
        have hmul := mul_le_mul_of_nonneg_right hbd₀ hfac_nonneg
        calc r ^ deltaConst n p α * deriv u₀ r ^ (p - 1 - α) * (g₁ (v r) / h₁ (v₀ r))
            = ((1 / r) * deriv u₀ r ^ (p - 1 - α)) *
                (r ^ (deltaConst n p α + 1) * (g₁ (v r) / h₁ (v₀ r))) := by
              rw [hrpow_eq]
              field_simp [hr.1.ne']
          _ ≤ ((deltaConst n p α / (((n - 1 : ℕ) : ℝ) * (deltaConst n p α + 1))) *
                f₁ r * h₁ (v₀ r)) *
                (r ^ (deltaConst n p α + 1) * (g₁ (v r) / h₁ (v₀ r))) := hmul
          _ = (deltaConst n p α / (((n - 1 : ℕ) : ℝ) * (deltaConst n p α + 1))) *
                r ^ (deltaConst n p α + 1) * f₁ r * g₁ (v r) := by
              field_simp [(hb1.h₁_pos (v₀ r) (hsol₀.v_pos r hr)).ne']
    have hterm2 : Tendsto (fun r ↦ A r * quotientW u u₀ r ^ (p - 1 - α)) (𝓝[>] 0) (𝓝 0) := by
      have h0_rpow : (0 : ℝ) ^ deltaConst n p α = 0 := Real.zero_rpow hδ.ne'
      have hr_lim : Tendsto (fun r : ℝ ↦ r ^ deltaConst n p α) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ ↦ r ^ deltaConst n p α)
            (𝓝 0) (𝓝 ((0 : ℝ) ^ deltaConst n p α)) :=
          (Real.continuous_rpow_const hδ.le).tendsto 0
        rw [h0_rpow] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have h0_sub : (0 : ℝ) ^ (p - 1 - α) = 0 := Real.zero_rpow (sub_pos.mpr hα_lt).ne'
      have hdu_lim : Tendsto (deriv u) (𝓝[>] 0) (𝓝 0) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
        have hc0 := (hsol.u_deriv_cont 0 (mem_insert 0 _)).mono_left
          (nhdsWithin_mono 0 (subset_insert 0 _))
        rwa [hsol.u_deriv_zero] at hc0
      have hdur_lim : Tendsto (fun r ↦ deriv u r ^ (p - 1 - α)) (𝓝[>] 0) (𝓝 0) := by
        have h1 := ((Real.continuous_rpow_const (sub_pos.mpr hα_lt).le).tendsto 0).comp hdu_lim
        rwa [h0_sub] at h1
      have hprod := hr_lim.mul hdur_lim
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr
      dsimp only [A]
      rw [quotientW_def, Real.div_rpow (hu_pos r hr).le (hu₀_pos r hr).le, mul_assoc,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hu₀_pos r hr) _).ne']
    simpa [H₁] using hterm1.sub hterm2
  have hHu_lim : Tendsto Hu (𝓝[>] 0) (𝓝 (-u 0)) := by
    obtain ⟨L₁, hL₁⟩ := horig.u₀_ratio_tendsto
    have hdu_lim : Tendsto (deriv u) (𝓝[>] 0) (𝓝 0) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
      have hc0 := (hsol.u_deriv_cont 0 (mem_insert 0 _)).mono_left
        (nhdsWithin_mono 0 (subset_insert 0 _))
      rwa [hsol.u_deriv_zero] at hc0
    have hu_lim : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
      exact (hsol.u_cont 0 (mem_insert 0 _)).mono_left (nhdsWithin_mono 0 (subset_insert 0 _))
    have hlim := (hL₁.mul hdu_lim).sub hu_lim
    rw [mul_zero, zero_sub] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    dsimp only [Hu]
    rw [quotientW_def, quotientU_def]
    field_simp [(hu₀_pos_val r hr).ne', (hu₀_pos r hr).ne']
  have hH₂_lim : Tendsto H₂ (𝓝[>] 0) (𝓝 0) := by
    have hterm1 : Tendsto (fun r ↦ B r * q₂₃ r) (𝓝[>] 0) (𝓝 0) := by
      have hbound_lim : Tendsto (fun r : ℝ ↦
          (r ^ n / (n : ℝ)) * f₂ r * g₂ (v r) * g₃ (deriv u r)) (𝓝[>] 0) (𝓝 0) := by
        have hn_ne : n ≠ 0 := by omega
        have hr_lim : Tendsto (fun r : ℝ ↦ r ^ n / (n : ℝ)) (𝓝[>] 0) (𝓝 0) := by
          have h1 : Tendsto (fun r : ℝ ↦ r ^ n) (𝓝 0) (𝓝 ((0 : ℝ) ^ n)) :=
            (continuous_pow n).tendsto 0
          rw [zero_pow hn_ne] at h1
          simpa using (h1.mono_left nhdsWithin_le_nhds).div_const (n : ℝ)
        have hf2_lim : Tendsto f₂ (𝓝[>] 0) (𝓝 (f₂ 0)) :=
          (hb1.f₂_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        have hv_lim : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := by
          rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
          exact (hsol.v_cont 0 (mem_insert 0 _)).mono_left (nhdsWithin_mono 0 (subset_insert 0 _))
        have hg2_lim : Tendsto (fun r ↦ g₂ (v r)) (𝓝[>] 0) (𝓝 (g₂ (v 0))) := by
          have hv0_nonneg : 0 ≤ v 0 := by
            refine ge_of_tendsto hv_lim ?_
            filter_upwards [Ioo_mem_nhdsGT hR] with y hy
            exact (hsol.v_pos y hy).le
          exact (hb1.g₂_cont (v 0) hv0_nonneg).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within v hv_lim
              (by
                filter_upwards [Ioo_mem_nhdsGT hR] with y hy
                exact mem_Ici.mpr (hsol.v_pos y hy).le))
        have hdu_lim : Tendsto (deriv u) (𝓝[>] 0) (𝓝 0) := by
          rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
          have hc0 := (hsol.u_deriv_cont 0 (mem_insert 0 _)).mono_left
            (nhdsWithin_mono 0 (subset_insert 0 _))
          rwa [hsol.u_deriv_zero] at hc0
        have hg3_lim : Tendsto (fun r ↦ g₃ (deriv u r)) (𝓝[>] 0) (𝓝 (g₃ (0 : ℝ))) :=
          (hb1.g₃_cont (0 : ℝ) self_mem_Ici).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (deriv u) hdu_lim
              (by filter_upwards [Ioo_mem_nhdsGT hR] with y hy; exact mem_Ici.mpr (hu_pos y hy).le))
        have hprod := ((hr_lim.mul hf2_lim).mul hg2_lim).mul hg3_lim
        simpa using hprod
      refine squeeze_zero' ?_ ?_ hbound_lim
      · filter_upwards [Ioo_mem_nhdsGT hR] with r hr
        dsimp only [B, q₂₃]
        rw [quotientQ_def, quotientQ_def, quotientV_def, quotientW_def,
          div_mul_cancel₀ (v r) (hv₀_pos_val r hr).ne',
          div_mul_cancel₀ (deriv u r) (hu₀_pos r hr).ne', div_mul_div_comm]
        have hh_pos : 0 < h₂ (v₀ r) * h₃ (deriv u₀ r) :=
          mul_pos (hb1.h₂_pos (v₀ r) (hsol₀.v_pos r hr)) (hb1.h₃_pos (deriv u₀ r) (hu₀_pos r hr))
        exact mul_nonneg (mul_nonneg (pow_nonneg hr.1.le _)
          (Real.rpow_nonneg (hv₀_pos r hr).le _))
          (div_nonneg (mul_nonneg (hb1.g₂_pos (v r) (hsol.v_pos r hr)).le
            (hb1.g₃_pos (deriv u r) (hu_pos r hr)).le) hh_pos.le)
      · filter_upwards [Ioo_mem_nhdsGT hR] with r hr
        have hbd₀ := v_rpow_le hp hn hα (hypB1_swap hb1) isRadialInterval_Ioo isOpen_Ioo hsol₀ hr
        have hBq_eq : B r * q₂₃ r = r ^ (n - 1) * deriv v₀ r ^ (p - 1) *
            ((g₂ (v r) * g₃ (deriv u r)) / (h₂ (v₀ r) * h₃ (deriv u₀ r))) := by
          dsimp only [B, q₂₃]
          rw [quotientQ_def, quotientQ_def, quotientV_def, quotientW_def,
            div_mul_cancel₀ (v r) (hv₀_pos_val r hr).ne',
            div_mul_cancel₀ (deriv u r) (hu₀_pos r hr).ne', div_mul_div_comm]
        have hh_pos : 0 < h₂ (v₀ r) * h₃ (deriv u₀ r) :=
          mul_pos (hb1.h₂_pos (v₀ r) (hsol₀.v_pos r hr)) (hb1.h₃_pos (deriv u₀ r) (hu₀_pos r hr))
        rw [hBq_eq]
        have hfac_nonneg : 0 ≤ r ^ (n - 1) * ((g₂ (v r) * g₃ (deriv u r)) /
            (h₂ (v₀ r) * h₃ (deriv u₀ r))) :=
          mul_nonneg (pow_nonneg hr.1.le _)
            (div_nonneg (mul_nonneg (hb1.g₂_pos (v r) (hsol.v_pos r hr)).le
              (hb1.g₃_pos (deriv u r) (hu_pos r hr)).le) hh_pos.le)
        have hmul := mul_le_mul_of_nonneg_right hbd₀ hfac_nonneg
        calc r ^ (n - 1) * deriv v₀ r ^ (p - 1) *
              ((g₂ (v r) * g₃ (deriv u r)) / (h₂ (v₀ r) * h₃ (deriv u₀ r)))
            = deriv v₀ r ^ (p - 1) *
                (r ^ (n - 1) * ((g₂ (v r) * g₃ (deriv u r)) / (h₂ (v₀ r) * h₃ (deriv u₀ r)))) := by
              ring
          _ ≤ ((r / (n : ℝ)) * f₂ r * h₂ (v₀ r) * h₃ (deriv u₀ r)) *
                (r ^ (n - 1) * ((g₂ (v r) * g₃ (deriv u r)) /
                  (h₂ (v₀ r) * h₃ (deriv u₀ r)))) := hmul
          _ = (r ^ n / (n : ℝ)) * f₂ r * g₂ (v r) * g₃ (deriv u r) := by
              have hr_pow : r ^ n = r ^ (n - 1) * r := by
                obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
                rw [hm, Nat.add_sub_cancel, pow_succ]
              rw [hr_pow]
              field_simp [(hb1.h₂_pos (v₀ r) (hsol₀.v_pos r hr)).ne',
                (hb1.h₃_pos (deriv u₀ r) (hu₀_pos r hr)).ne']
    have hterm2 : Tendsto (fun r ↦ B r * quotientY v v₀ r ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
      have hr_lim : Tendsto (fun r : ℝ ↦ r ^ (n - 1)) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_pow hn1_ne] using
          ((continuous_pow (n - 1)).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have h0_sub : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow (sub_pos.mpr hp).ne'
      have hdv_lim : Tendsto (deriv v) (𝓝[>] 0) (𝓝 0) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
        have hc0 := (hsol.v_deriv_cont 0 (mem_insert 0 _)).mono_left
          (nhdsWithin_mono 0 (subset_insert 0 _))
        rwa [hsol.v_deriv_zero] at hc0
      have hdvr_lim : Tendsto (fun r ↦ deriv v r ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
        have h1 := ((Real.continuous_rpow_const (sub_pos.mpr hp).le).tendsto 0).comp hdv_lim
        rwa [h0_sub] at h1
      have hprod := hr_lim.mul hdvr_lim
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr
      dsimp only [B]
      rw [quotientY_def, Real.div_rpow (hv_pos r hr).le (hv₀_pos r hr).le, mul_assoc,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hv₀_pos r hr) _).ne']
    simpa [H₂] using hterm1.sub hterm2
  have hHv_lim : Tendsto Hv (𝓝[>] 0) (𝓝 (-v 0)) := by
    obtain ⟨L₂, hL₂⟩ := horig.v₀_ratio_tendsto
    have hdv_lim : Tendsto (deriv v) (𝓝[>] 0) (𝓝 0) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
      have hc0 := (hsol.v_deriv_cont 0 (mem_insert 0 _)).mono_left
        (nhdsWithin_mono 0 (subset_insert 0 _))
      rwa [hsol.v_deriv_zero] at hc0
    have hv_lim : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
      exact (hsol.v_cont 0 (mem_insert 0 _)).mono_left (nhdsWithin_mono 0 (subset_insert 0 _))
    have hlim := (hL₂.mul hdv_lim).sub hv_lim
    rw [mul_zero, zero_sub] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    dsimp only [Hv]
    rw [quotientY_def, quotientV_def]
    field_simp [(hv₀_pos_val r hr).ne', (hv₀_pos r hr).ne']
  have hprop_step : ∀ r₁ ∈ Ioo 0 R, (∀ s ∈ Ioo 0 r₁, deriv (quotientV v v₀) s < 0) →
      ∀ s ∈ Ioc 0 r₁,
        deriv (quotientW u u₀) s < 0 ∧
        deriv (quotientU u u₀) s < 0 ∧
        deriv (quotientY v v₀) s < 0 ∧
        deriv (quotientV v v₀) s < 0 := by
    intro r₁ hr₁ hV_neg
    have hV_anti : StrictAntiOn (quotientV v v₀) (Ioc 0 r₁) :=
      strictAntiOn_of_deriv_neg (convex_Ioc 0 r₁)
        (hV_cont.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hr₁.2⟩)
        (fun s hs ↦ by rw [interior_Ioc] at hs; exact hV_neg s hs)
    have hq₁_anti : StrictAntiOn q₁ (Ioc 0 r₁) := by
      intro a ha b hb hab
      have haI : a ∈ Ioo 0 R := ⟨ha.1, lt_of_le_of_lt ha.2 hr₁.2⟩
      have hbI : b ∈ Ioo 0 R := ⟨hb.1, lt_of_le_of_lt hb.2 hr₁.2⟩
      have hVb_ge : 1 ≤ quotientV v v₀ b := (hV_gt b hbI).le
      have hV_ba : quotientV v v₀ b < quotientV v v₀ a := hV_anti ha hb hab
      have hv₀_ab : v₀ a < v₀ b :=
        strictMonoOn_of_deriv_pos (convex_Ioo 0 R) (hsol₀.v_cont.mono (subset_insert 0 _))
          (fun t ht ↦ by rw [interior_Ioo] at ht; exact hv₀_pos t ht) haI hbI hab
      have hstep1 : q₁ b ≤ quotientQ g₁ h₁ (quotientV v v₀ b) (v₀ a) :=
        hb3.q₁_anti (quotientV v v₀ b) hVb_ge (hv₀_pos_val a haI) (hv₀_pos_val b hbI) hv₀_ab.le
      have hstep2 : quotientQ g₁ h₁ (quotientV v v₀ b) (v₀ a) < q₁ a := by
        dsimp only [q₁]
        rw [quotientQ_def, quotientQ_def]
        refine div_lt_div_of_pos_right ?_ (hb1.h₁_pos (v₀ a) (hv₀_pos_val a haI))
        exact hb2.g₁_strictMono
          (mul_pos (lt_trans zero_lt_one (hV_gt b hbI)) (hv₀_pos_val a haI))
          (mul_pos (lt_trans zero_lt_one (hV_gt a haI)) (hv₀_pos_val a haI))
          (mul_lt_mul_of_pos_right hV_ba (hv₀_pos_val a haI))
      exact lt_of_le_of_lt hstep1 hstep2
    have hH₁_anti : ∀ u₁ ∈ Ioc 0 r₁, ∀ t ∈ Ioo 0 u₁, H₁ u₁ < H₁ t := by
      intro u₁ hu₁ t ht
      have hu₁I : u₁ ∈ Ioo 0 R := ⟨hu₁.1, lt_of_le_of_lt hu₁.2 hr₁.2⟩
      have hts_sub : Icc t u₁ ⊆ Ioo 0 R := fun x hx ↦
        ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 hu₁I.2⟩
      have hts_ioc : Icc t u₁ ⊆ Ioc 0 r₁ := fun x hx ↦
        ⟨lt_of_lt_of_le ht.1 hx.1, le_trans hx.2 hu₁.2⟩
      refine antitone_diff_of_hasDerivAt_mul
        (A := A) (A' := A') (F := fun x ↦ quotientW u u₀ x ^ (p - 1 - α)) (q := q₁)
        ht.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hq₁_anti.mono hts_ioc)
      · exact ((Real.continuous_rpow_const hδ.le).continuousOn.mono
          (fun x hx ↦ mem_Ici.mpr (hts_sub hx).1.le)).mul
          ((Real.continuous_rpow_const (sub_pos.mpr hα_lt).le).comp_continuousOn
            (hsol₀.u_deriv_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx))))
      · exact (((continuousOn_const.mul ((Real.continuous_rpow_const hδ.le).continuousOn.mono
          (fun x hx ↦ mem_Ici.mpr (hts_sub hx).1.le))).mul
          (hb1.f₁_cont.mono (fun x hx ↦ mem_Ici.mpr (hts_sub hx).1.le))).mul
          (hb1.h₁_cont.comp (hsol₀.v_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx)))
            (fun x hx ↦ mem_Ici.mpr (hv₀_pos_val x (hts_sub hx)).le)))
      · exact (((Real.continuous_rpow_const hδ.le).continuousOn.mono
          (fun x hx ↦ mem_Ici.mpr (hts_sub hx).1.le)).mul
          ((Real.continuous_rpow_const (sub_pos.mpr hα_lt).le).comp_continuousOn
            (hsol.u_deriv_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx))))).congr
          fun x hx ↦ by
            dsimp only [A]
            rw [quotientW_def, Real.div_rpow (hu_pos x (hts_sub hx)).le
              (hu₀_pos x (hts_sub hx)).le, mul_assoc,
              mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hu₀_pos x (hts_sub hx)) _).ne']
            rfl
      · exact ((hb1.g₁_cont.comp (hsol.v_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx)))
          (fun x hx ↦ mem_Ici.mpr (hsol.v_pos x (hts_sub hx)).le)).div
          (hb1.h₁_cont.comp (hsol₀.v_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx)))
            (fun x hx ↦ mem_Ici.mpr (hv₀_pos_val x (hts_sub hx)).le))
          (fun x hx ↦ (hb1.h₁_pos (v₀ x) (hv₀_pos_val x (hts_sub hx))).ne')).congr
          fun x hx ↦ by
            dsimp only [q₁]
            rw [quotientQ_def, quotientV_def,
              div_mul_cancel₀ (v x) (hv₀_pos_val x (hts_sub hx)).ne']
            rfl
      · exact fun x hx ↦ mul_pos (Real.rpow_pos_of_pos (hts_sub hx).1 _)
          (Real.rpow_pos_of_pos (hu₀_pos x (hts_sub hx)) _)
      · exact fun x hx ↦ mul_pos (mul_pos (mul_pos (div_pos hδ hn1_pos)
          (Real.rpow_pos_of_pos (hts_sub (Ioo_subset_Icc_self hx)).1 _))
          (hb1.f₁_pos x (hts_sub (Ioo_subset_Icc_self hx)).1))
          (hb1.h₁_pos (v₀ x) (hv₀_pos_val x (hts_sub (Ioo_subset_Icc_self hx))))
      · exact fun x hx ↦ hasDerivAt_rpow_delta_u_rpow hp hn hα_lt isRadialInterval_Ioo
          isOpen_Ioo hsol₀ hu₀_pos hv₀_pos (hts_sub (Ioo_subset_Icc_self hx))
      · intro x hx
        have hxI := hts_sub (Ioo_subset_Icc_self hx)
        have hd := hasDerivAt_rpow_delta_u_rpow hp hn hα_lt isRadialInterval_Ioo
          isOpen_Ioo hsol hu_pos hv_pos hxI
        have heq_nhds : (fun y ↦ A y * quotientW u u₀ y ^ (p - 1 - α)) =ᶠ[𝓝 x]
            (fun y ↦ y ^ deltaConst n p α * deriv u y ^ (p - 1 - α)) := by
          filter_upwards [isOpen_Ioo.mem_nhds hxI] with y hy
          dsimp only [A]
          rw [quotientW_def, Real.div_rpow (hu_pos y hy).le (hu₀_pos y hy).le, mul_assoc,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hu₀_pos y hy) _).ne']
        refine hd.congr_of_eventuallyEq heq_nhds |>.congr_deriv ?_
        dsimp only [A', q₁]
        rw [quotientQ_def, quotientV_def, div_mul_cancel₀ (v x) (hv₀_pos_val x hxI).ne']
        field_simp [(hb1.h₁_pos (v₀ x) (hv₀_pos_val x hxI)).ne']
    have hH₁_neg : ∀ s ∈ Ioc 0 r₁, H₁ s < 0 := by
      intro s hs
      refine lt_of_lt_of_le (hH₁_anti s hs (s / 2) ⟨half_pos hs.1, half_lt_self hs.1⟩) ?_
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hH₁_lim ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hs.1)] with t ht
      exact (hH₁_anti (s / 2) ⟨half_pos hs.1, le_trans (half_lt_self hs.1).le hs.2⟩ t ht).le
    have hW_neg : ∀ s ∈ Ioc 0 r₁, deriv (quotientW u u₀) s < 0 := by
      intro s hs
      have hsI : s ∈ Ioo 0 R := ⟨hs.1, lt_of_le_of_lt hs.2 hr₁.2⟩
      have hA_pos : 0 < A s :=
        mul_pos (Real.rpow_pos_of_pos hs.1 _) (Real.rpow_pos_of_pos (hu₀_pos s hsI) _)
      have hA'_pos : 0 < A' s :=
        mul_pos (mul_pos (mul_pos (div_pos hδ hn1_pos) (Real.rpow_pos_of_pos hs.1 _))
          (hb1.f₁_pos s hs.1)) (hb1.h₁_pos (v₀ s) (hv₀_pos_val s hsI))
      have hd1 := hasDerivAt_rpow_delta_u_rpow hp hn hα_lt isRadialInterval_Ioo isOpen_Ioo
        hsol hu_pos hv_pos hsI
      have hd0 := hasDerivAt_rpow_delta_u_rpow hp hn hα_lt isRadialInterval_Ioo isOpen_Ioo
        hsol₀ hu₀_pos hv₀_pos hsI
      have hW_pow_hd : HasDerivAt (fun t ↦ quotientW u u₀ t ^ (p - 1 - α))
          ((p - 1 - α) * quotientW u u₀ s ^ (p - 1 - α - 1) * deriv (quotientW u u₀) s) s := by
        simpa [Function.comp_def, (hW_deriv s hsI).deriv] using
          (Real.hasDerivAt_rpow_const (Or.inl (lt_trans zero_lt_one (hW_gt s hsI)).ne')
            (p := p - 1 - α)).comp s (hW_deriv s hsI)
      have hd_prod := hd0.fun_mul hW_pow_hd
      have heq_nhds : (fun t ↦ A t * quotientW u u₀ t ^ (p - 1 - α)) =ᶠ[𝓝 s]
          (fun t ↦ t ^ deltaConst n p α * deriv u t ^ (p - 1 - α)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hsI] with t ht
        dsimp only [A]
        rw [quotientW_def, Real.div_rpow (hu_pos t ht).le (hu₀_pos t ht).le, mul_assoc,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hu₀_pos t ht) _).ne']
      have hd1' : HasDerivAt (fun t ↦ A t * quotientW u u₀ t ^ (p - 1 - α))
          ((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * s ^ deltaConst n p α *
            f₁ s * g₁ (v s)) s :=
        hd1.congr_of_eventuallyEq heq_nhds
      have heq_d := hd1'.unique hd_prod
      have h_id : A s ^ 2 * deriv (fun t ↦ quotientW u u₀ t ^ (p - 1 - α)) s =
          A' s * H₁ s := by
        rw [hW_pow_hd.deriv]
        have h_rhs : (deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * s ^ deltaConst n p α *
            f₁ s * g₁ (v s) = A' s * q₁ s := by
          dsimp only [A', q₁]
          rw [quotientQ_def, quotientV_def, div_mul_cancel₀ (v s) (hv₀_pos_val s hsI).ne']
          field_simp [(hb1.h₁_pos (v₀ s) (hv₀_pos_val s hsI)).ne']
        have heq_d' : A' s * q₁ s = A' s * quotientW u u₀ s ^ (p - 1 - α) +
            A s * ((p - 1 - α) * quotientW u u₀ s ^ (p - 1 - α - 1) *
              deriv (quotientW u u₀) s) := by
          rw [← h_rhs]
          exact heq_d
        dsimp only [H₁]
        have hmul := congrArg (A s * ·) heq_d'
        calc A s ^ 2 * ((p - 1 - α) * quotientW u u₀ s ^ (p - 1 - α - 1) *
              deriv (quotientW u u₀) s)
            = A s * (A s * ((p - 1 - α) * quotientW u u₀ s ^ (p - 1 - α - 1) *
                deriv (quotientW u u₀) s)) := by ring
          _ = A s * (A' s * q₁ s - A' s * quotientW u u₀ s ^ (p - 1 - α)) := by linarith
          _ = A' s * (A s * q₁ s - A s * quotientW u u₀ s ^ (p - 1 - α)) := by ring
      have hpow_neg : deriv (fun t ↦ quotientW u u₀ t ^ (p - 1 - α)) s < 0 := by
        have hmul_neg : A s ^ 2 * deriv (fun t ↦ quotientW u u₀ t ^ (p - 1 - α)) s < 0 := by
          rw [h_id]
          exact mul_neg_of_pos_of_neg hA'_pos (hH₁_neg s hs)
        by_contra hge
        push Not at hge
        linarith [mul_nonneg (sq_nonneg (A s)) hge]
      rw [hW_pow_hd.deriv] at hpow_neg
      by_contra hge
      push Not at hge
      have hfac := mul_nonneg (sub_pos.mpr hα_lt).le
        (Real.rpow_nonneg (lt_trans zero_lt_one (hW_gt s hsI)).le (p - 1 - α - 1))
      linarith [mul_nonneg hfac hge]
    have hW_anti : StrictAntiOn (quotientW u u₀) (Ioc 0 r₁) :=
      strictAntiOn_of_deriv_neg (convex_Ioc 0 r₁)
        (hW_cont.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hr₁.2⟩)
        (fun s hs ↦ by rw [interior_Ioc] at hs; exact hW_neg s ⟨hs.1, hs.2.le⟩)
    have hHu_anti : ∀ u₁ ∈ Ioc 0 r₁, ∀ t ∈ Ioo 0 u₁, Hu u₁ < Hu t := by
      intro u₁ hu₁ t ht
      have hu₁I : u₁ ∈ Ioo 0 R := ⟨hu₁.1, lt_of_le_of_lt hu₁.2 hr₁.2⟩
      have hts_sub : Icc t u₁ ⊆ Ioo 0 R := fun x hx ↦
        ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 hu₁I.2⟩
      have hts_ioc : Icc t u₁ ⊆ Ioc 0 r₁ := fun x hx ↦
        ⟨lt_of_lt_of_le ht.1 hx.1, le_trans hx.2 hu₁.2⟩
      refine antitone_diff_of_hasDerivAt_mul
        (A := u₀) (A' := deriv u₀) (F := quotientU u u₀) (q := quotientW u u₀)
        ht.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hW_anti.mono hts_ioc)
      · exact hsol₀.u_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx))
      · exact hsol₀.u_deriv_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx))
      · exact (hsol.u_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx))).congr
          fun x hx ↦ by
            rw [quotientU_def, mul_div_cancel₀ _ (hu₀_pos_val x (hts_sub hx)).ne']
      · exact hW_cont.mono hts_sub
      · exact fun x hx ↦ hu₀_pos_val x (hts_sub hx)
      · exact fun x hx ↦ hu₀_pos x (hts_sub (Ioo_subset_Icc_self hx))
      · exact fun x hx ↦ (hsol₀.u_diff.differentiableAt
          (isOpen_Ioo.mem_nhds (hts_sub (Ioo_subset_Icc_self hx)))).hasDerivAt
      · intro x hx
        have hxI := hts_sub (Ioo_subset_Icc_self hx)
        have hd := (hsol.u_diff.differentiableAt (isOpen_Ioo.mem_nhds hxI)).hasDerivAt
        have heq_nhds : (fun y ↦ u₀ y * quotientU u u₀ y) =ᶠ[𝓝 x] u := by
          filter_upwards [isOpen_Ioo.mem_nhds hxI] with y hy
          rw [quotientU_def, mul_div_cancel₀ _ (hu₀_pos_val y hy).ne']
        refine hd.congr_of_eventuallyEq heq_nhds |>.congr_deriv ?_
        rw [quotientW_def, mul_div_cancel₀ _ (hu₀_pos x hxI).ne']
    have hHu_neg : ∀ s ∈ Ioc 0 r₁, Hu s < 0 := by
      intro s hs
      refine lt_of_lt_of_le (hHu_anti s hs (s / 2) ⟨half_pos hs.1, half_lt_self hs.1⟩) ?_
      have h_le : Hu (s / 2) ≤ -u 0 := by
        refine le_of_tendsto_of_tendsto tendsto_const_nhds hHu_lim ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos hs.1)] with t ht
        exact (hHu_anti (s / 2) ⟨half_pos hs.1, le_trans (half_lt_self hs.1).le hs.2⟩ t ht).le
      linarith
    have hU_neg : ∀ s ∈ Ioc 0 r₁, deriv (quotientU u u₀) s < 0 := by
      intro s hs
      have hsI : s ∈ Ioo 0 R := ⟨hs.1, lt_of_le_of_lt hs.2 hr₁.2⟩
      rw [(hU_deriv s hsI).deriv]
      have hHu_s := hHu_neg s hs
      dsimp only [Hu] at hHu_s
      rw [quotientW_def, quotientU_def] at hHu_s
      have hnum_neg : deriv u s * u₀ s - u s * deriv u₀ s < 0 := by
        have hmul : deriv u₀ s * (u₀ s * (deriv u s / deriv u₀ s) - u₀ s * (u s / u₀ s)) < 0 :=
          mul_neg_of_pos_of_neg (hu₀_pos s hsI) hHu_s
        have heq_n : deriv u₀ s * (u₀ s * (deriv u s / deriv u₀ s) - u₀ s * (u s / u₀ s)) =
            deriv u s * u₀ s - u s * deriv u₀ s := by
          calc deriv u₀ s * (u₀ s * (deriv u s / deriv u₀ s) - u₀ s * (u s / u₀ s))
              = u₀ s * (deriv u₀ s * (deriv u s / deriv u₀ s)) -
                  deriv u₀ s * (u₀ s * (u s / u₀ s)) := by ring
            _ = u₀ s * deriv u s - deriv u₀ s * u s := by
                  rw [mul_div_cancel₀ _ (hu₀_pos s hsI).ne',
                    mul_div_cancel₀ _ (hu₀_pos_val s hsI).ne']
            _ = deriv u s * u₀ s - u s * deriv u₀ s := by ring
        rwa [heq_n] at hmul
      exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (hu₀_pos_val s hsI))
    have hq₂₃_anti : StrictAntiOn q₂₃ (Ioc 0 r₁) := by
      intro a ha b hb hab
      have haI : a ∈ Ioo 0 R := ⟨ha.1, lt_of_le_of_lt ha.2 hr₁.2⟩
      have hbI : b ∈ Ioo 0 R := ⟨hb.1, lt_of_le_of_lt hb.2 hr₁.2⟩
      have hv₀_ab : v₀ a < v₀ b :=
        strictMonoOn_of_deriv_pos (convex_Ioo 0 R) (hsol₀.v_cont.mono (subset_insert 0 _))
          (fun t ht ↦ by rw [interior_Ioo] at ht; exact hv₀_pos t ht) haI hbI hab
      have hdu₀_ab : deriv u₀ a < deriv u₀ b :=
        strictMonoOn_of_deriv_pos (convex_Ioo 0 R) (hsol₀.u_deriv_cont.mono (subset_insert 0 _))
          (fun t ht ↦ by rw [interior_Ioo] at ht; exact hdu₀₂_pos t ht) haI hbI hab
      have h2_lt : quotientQ g₂ h₂ (quotientV v v₀ b) (v₀ b) <
          quotientQ g₂ h₂ (quotientV v v₀ a) (v₀ a) := by
        have hstep1 := hb3.q₂_anti (quotientV v v₀ b) (hV_gt b hbI).le
          (hv₀_pos_val a haI) (hv₀_pos_val b hbI) hv₀_ab.le
        have hstep2 : quotientQ g₂ h₂ (quotientV v v₀ b) (v₀ a) <
            quotientQ g₂ h₂ (quotientV v v₀ a) (v₀ a) := by
          rw [quotientQ_def, quotientQ_def]
          refine div_lt_div_of_pos_right ?_ (hb1.h₂_pos (v₀ a) (hv₀_pos_val a haI))
          exact hb2.g₂_strictMono
            (mul_pos (lt_trans zero_lt_one (hV_gt b hbI)) (hv₀_pos_val a haI))
            (mul_pos (lt_trans zero_lt_one (hV_gt a haI)) (hv₀_pos_val a haI))
            (mul_lt_mul_of_pos_right (hV_anti ha hb hab) (hv₀_pos_val a haI))
        exact lt_of_le_of_lt hstep1 hstep2
      have h3_le : quotientQ g₃ h₃ (quotientW u u₀ b) (deriv u₀ b) ≤
          quotientQ g₃ h₃ (quotientW u u₀ a) (deriv u₀ a) := by
        have hstep1 := hb3.q₃_anti (quotientW u u₀ b) (hW_gt b hbI).le
          (hu₀_pos a haI) (hu₀_pos b hbI) hdu₀_ab.le
        have hstep2 : quotientQ g₃ h₃ (quotientW u u₀ b) (deriv u₀ a) ≤
            quotientQ g₃ h₃ (quotientW u u₀ a) (deriv u₀ a) := by
          rw [quotientQ_def, quotientQ_def]
          refine div_le_div_of_nonneg_right ?_ (hb1.h₃_pos (deriv u₀ a) (hu₀_pos a haI)).le
          exact hb1.g₃_mono
            (mul_pos (lt_trans zero_lt_one (hW_gt b hbI)) (hu₀_pos a haI)).le
            (mul_pos (lt_trans zero_lt_one (hW_gt a haI)) (hu₀_pos a haI)).le
            (mul_le_mul_of_nonneg_right (hW_anti ha hb hab).le (hu₀_pos a haI).le)
        exact le_trans hstep1 hstep2
      have h2_pos : 0 < quotientQ g₂ h₂ (quotientV v v₀ b) (v₀ b) := by
        rw [quotientQ_def]
        exact div_pos (hb1.g₂_pos _ (mul_pos (lt_trans zero_lt_one (hV_gt b hbI))
          (hv₀_pos_val b hbI))) (hb1.h₂_pos _ (hv₀_pos_val b hbI))
      have h3_pos : 0 < quotientQ g₃ h₃ (quotientW u u₀ b) (deriv u₀ b) := by
        rw [quotientQ_def]
        exact div_pos (hb1.g₃_pos _ (mul_pos (lt_trans zero_lt_one (hW_gt b hbI))
          (hu₀_pos b hbI))) (hb1.h₃_pos _ (hu₀_pos b hbI))
      dsimp only [q₂₃]
      calc quotientQ g₂ h₂ (quotientV v v₀ b) (v₀ b) *
              quotientQ g₃ h₃ (quotientW u u₀ b) (deriv u₀ b)
          ≤ quotientQ g₂ h₂ (quotientV v v₀ b) (v₀ b) *
              quotientQ g₃ h₃ (quotientW u u₀ a) (deriv u₀ a) :=
            mul_le_mul_of_nonneg_left h3_le h2_pos.le
        _ < quotientQ g₂ h₂ (quotientV v v₀ a) (v₀ a) *
              quotientQ g₃ h₃ (quotientW u u₀ a) (deriv u₀ a) :=
            mul_lt_mul_of_pos_right h2_lt (lt_of_lt_of_le h3_pos h3_le)
    have hH₂_anti : ∀ u₁ ∈ Ioc 0 r₁, ∀ t ∈ Ioo 0 u₁, H₂ u₁ < H₂ t := by
      intro u₁ hu₁ t ht
      have hu₁I : u₁ ∈ Ioo 0 R := ⟨hu₁.1, lt_of_le_of_lt hu₁.2 hr₁.2⟩
      have hts_sub : Icc t u₁ ⊆ Ioo 0 R := fun x hx ↦
        ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 hu₁I.2⟩
      have hts_ioc : Icc t u₁ ⊆ Ioc 0 r₁ := fun x hx ↦
        ⟨lt_of_lt_of_le ht.1 hx.1, le_trans hx.2 hu₁.2⟩
      refine antitone_diff_of_hasDerivAt_mul
        (A := B) (A' := B') (F := fun x ↦ quotientY v v₀ x ^ (p - 1)) (q := q₂₃)
        ht.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hq₂₃_anti.mono hts_ioc)
      · exact ((continuous_pow (n - 1)).continuousOn.mul
          ((Real.continuous_rpow_const (sub_pos.mpr hp).le).comp_continuousOn
            (hsol₀.v_deriv_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx)))))
      · exact (((continuous_pow (n - 1)).continuousOn.mul
          (hb1.f₂_cont.mono (fun x hx ↦ (hts_sub hx).1.le))).mul
          (hb1.h₂_cont.comp (hsol₀.v_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx)))
            (fun x hx ↦ (hv₀_pos_val x (hts_sub hx)).le))).mul
          (hb1.h₃_cont.comp (hsol₀.u_deriv_cont.mono
            (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx)))
            (fun x hx ↦ (hu₀_pos x (hts_sub hx)).le))
      · exact (((continuous_pow (n - 1)).continuousOn.mul
          ((Real.continuous_rpow_const (sub_pos.mpr hp).le).comp_continuousOn
            (hsol.v_deriv_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx)))))).congr
          fun x hx ↦ by
            dsimp only [B]
            rw [quotientY_def, Real.div_rpow (hv_pos x (hts_sub hx)).le
              (hv₀_pos x (hts_sub hx)).le, mul_assoc,
              mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hv₀_pos x (hts_sub hx)) _).ne']
            rfl
      · exact (((hb1.g₂_cont.comp (hsol.v_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx)))
          (fun x hx ↦ (hsol.v_pos x (hts_sub hx)).le)).mul
          (hb1.g₃_cont.comp (hsol.u_deriv_cont.mono
            (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx)))
            (fun x hx ↦ (hu_pos x (hts_sub hx)).le))).div
          ((hb1.h₂_cont.comp (hsol₀.v_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx)))
            (fun x hx ↦ (hv₀_pos_val x (hts_sub hx)).le)).mul
            (hb1.h₃_cont.comp (hsol₀.u_deriv_cont.mono
              (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx)))
              (fun x hx ↦ (hu₀_pos x (hts_sub hx)).le)))
          (fun x hx ↦ mul_ne_zero (hb1.h₂_pos (v₀ x) (hv₀_pos_val x (hts_sub hx))).ne'
            (hb1.h₃_pos (deriv u₀ x) (hu₀_pos x (hts_sub hx))).ne')).congr
          fun x hx ↦ by
            dsimp only [q₂₃]
            rw [quotientQ_def, quotientQ_def, quotientV_def, quotientW_def,
              div_mul_cancel₀ (v x) (hv₀_pos_val x (hts_sub hx)).ne',
              div_mul_cancel₀ (deriv u x) (hu₀_pos x (hts_sub hx)).ne', div_mul_div_comm]
            rfl
      · exact fun x hx ↦ mul_pos (pow_pos (hts_sub hx).1 _)
          (Real.rpow_pos_of_pos (hv₀_pos x (hts_sub hx)) _)
      · exact fun x hx ↦ mul_pos (mul_pos (mul_pos (pow_pos (hts_sub (Ioo_subset_Icc_self hx)).1 _)
          (hb1.f₂_pos x (hts_sub (Ioo_subset_Icc_self hx)).1))
          (hb1.h₂_pos (v₀ x) (hv₀_pos_val x (hts_sub (Ioo_subset_Icc_self hx)))))
          (hb1.h₃_pos (deriv u₀ x) (hu₀_pos x (hts_sub (Ioo_subset_Icc_self hx))))
      · exact fun x hx ↦ hasDerivAt_rpow_v_of_pos isOpen_Ioo hsol₀ hu₀_pos hv₀_pos
          (hts_sub (Ioo_subset_Icc_self hx))
      · intro x hx
        have hxI := hts_sub (Ioo_subset_Icc_self hx)
        have hd := hasDerivAt_rpow_v_of_pos isOpen_Ioo hsol hu_pos hv_pos hxI
        have heq_nhds : (fun y ↦ B y * quotientY v v₀ y ^ (p - 1)) =ᶠ[𝓝 x]
            (fun y ↦ y ^ (n - 1) * deriv v y ^ (p - 1)) := by
          filter_upwards [isOpen_Ioo.mem_nhds hxI] with y hy
          dsimp only [B]
          rw [quotientY_def, Real.div_rpow (hv_pos y hy).le (hv₀_pos y hy).le, mul_assoc,
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hv₀_pos y hy) _).ne']
        refine hd.congr_of_eventuallyEq heq_nhds |>.congr_deriv ?_
        dsimp only [B', q₂₃]
        rw [quotientQ_def, quotientQ_def, quotientV_def, quotientW_def,
          div_mul_cancel₀ (v x) (hv₀_pos_val x hxI).ne',
          div_mul_cancel₀ (deriv u x) (hu₀_pos x hxI).ne']
        field_simp [(hb1.h₂_pos (v₀ x) (hv₀_pos_val x hxI)).ne',
          (hb1.h₃_pos (deriv u₀ x) (hu₀_pos x hxI)).ne']
    have hH₂_neg : ∀ s ∈ Ioc 0 r₁, H₂ s < 0 := by
      intro s hs
      refine lt_of_lt_of_le (hH₂_anti s hs (s / 2) ⟨half_pos hs.1, half_lt_self hs.1⟩) ?_
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hH₂_lim ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hs.1)] with t ht
      exact (hH₂_anti (s / 2) ⟨half_pos hs.1, le_trans (half_lt_self hs.1).le hs.2⟩ t ht).le
    have hY_neg : ∀ s ∈ Ioc 0 r₁, deriv (quotientY v v₀) s < 0 := by
      intro s hs
      have hsI : s ∈ Ioo 0 R := ⟨hs.1, lt_of_le_of_lt hs.2 hr₁.2⟩
      have hB_pos : 0 < B s :=
        mul_pos (pow_pos hs.1 _) (Real.rpow_pos_of_pos (hv₀_pos s hsI) _)
      have hB'_pos : 0 < B' s :=
        mul_pos (mul_pos (mul_pos (pow_pos hs.1 _) (hb1.f₂_pos s hs.1))
          (hb1.h₂_pos (v₀ s) (hv₀_pos_val s hsI))) (hb1.h₃_pos (deriv u₀ s) (hu₀_pos s hsI))
      have hd1 := hasDerivAt_rpow_v_of_pos isOpen_Ioo hsol hu_pos hv_pos hsI
      have hd0 := hasDerivAt_rpow_v_of_pos isOpen_Ioo hsol₀ hu₀_pos hv₀_pos hsI
      have hY_pow_hd : HasDerivAt (fun t ↦ quotientY v v₀ t ^ (p - 1))
          ((p - 1) * quotientY v v₀ s ^ (p - 1 - 1) * deriv (quotientY v v₀) s) s := by
        simpa [Function.comp_def, (hY_deriv s hsI).deriv] using
          (Real.hasDerivAt_rpow_const (Or.inl (lt_trans zero_lt_one (hY_gt s hsI)).ne')
            (p := p - 1)).comp s (hY_deriv s hsI)
      have hd_prod := hd0.fun_mul hY_pow_hd
      have heq_nhds : (fun t ↦ B t * quotientY v v₀ t ^ (p - 1)) =ᶠ[𝓝 s]
          (fun t ↦ t ^ (n - 1) * deriv v t ^ (p - 1)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hsI] with t ht
        dsimp only [B]
        rw [quotientY_def, Real.div_rpow (hv_pos t ht).le (hv₀_pos t ht).le, mul_assoc,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hv₀_pos t ht) _).ne']
      have hd1' : HasDerivAt (fun t ↦ B t * quotientY v v₀ t ^ (p - 1))
          (s ^ (n - 1) * f₂ s * g₂ (v s) * g₃ (deriv u s)) s :=
        hd1.congr_of_eventuallyEq heq_nhds
      have heq_d := hd1'.unique hd_prod
      have h_id : B s ^ 2 * deriv (fun t ↦ quotientY v v₀ t ^ (p - 1)) s =
          B' s * H₂ s := by
        rw [hY_pow_hd.deriv]
        have h_rhs : s ^ (n - 1) * f₂ s * g₂ (v s) * g₃ (deriv u s) =
            B' s * q₂₃ s := by
          dsimp only [B', q₂₃]
          rw [quotientQ_def, quotientQ_def, quotientV_def, quotientW_def,
            div_mul_cancel₀ (v s) (hv₀_pos_val s hsI).ne',
            div_mul_cancel₀ (deriv u s) (hu₀_pos s hsI).ne']
          field_simp [(hb1.h₂_pos (v₀ s) (hv₀_pos_val s hsI)).ne',
            (hb1.h₃_pos (deriv u₀ s) (hu₀_pos s hsI)).ne']
        have heq_d' : B' s * q₂₃ s = B' s * quotientY v v₀ s ^ (p - 1) +
            B s * ((p - 1) * quotientY v v₀ s ^ (p - 1 - 1) * deriv (quotientY v v₀) s) := by
          rw [← h_rhs]
          exact heq_d
        dsimp only [H₂]
        have hmul := congrArg (B s * ·) heq_d'
        calc B s ^ 2 * ((p - 1) * quotientY v v₀ s ^ (p - 1 - 1) * deriv (quotientY v v₀) s)
            = B s * (B s * ((p - 1) * quotientY v v₀ s ^ (p - 1 - 1) *
                deriv (quotientY v v₀) s)) := by ring
          _ = B s * (B' s * q₂₃ s - B' s * quotientY v v₀ s ^ (p - 1)) := by linarith
          _ = B' s * (B s * q₂₃ s - B s * quotientY v v₀ s ^ (p - 1)) := by ring
      have hpow_neg : deriv (fun t ↦ quotientY v v₀ t ^ (p - 1)) s < 0 := by
        have hmul_neg : B s ^ 2 * deriv (fun t ↦ quotientY v v₀ t ^ (p - 1)) s < 0 := by
          rw [h_id]
          exact mul_neg_of_pos_of_neg hB'_pos (hH₂_neg s hs)
        by_contra hge
        push Not at hge
        linarith [mul_nonneg (sq_nonneg (B s)) hge]
      rw [hY_pow_hd.deriv] at hpow_neg
      by_contra hge
      push Not at hge
      have hfac := mul_nonneg (sub_pos.mpr hp).le
        (Real.rpow_nonneg (lt_trans zero_lt_one (hY_gt s hsI)).le (p - 1 - 1))
      linarith [mul_nonneg hfac hge]
    have hY_anti : StrictAntiOn (quotientY v v₀) (Ioc 0 r₁) :=
      strictAntiOn_of_deriv_neg (convex_Ioc 0 r₁)
        (hY_cont.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hr₁.2⟩)
        (fun s hs ↦ by rw [interior_Ioc] at hs; exact hY_neg s ⟨hs.1, hs.2.le⟩)
    have hHv_anti : ∀ u₁ ∈ Ioc 0 r₁, ∀ t ∈ Ioo 0 u₁, Hv u₁ < Hv t := by
      intro u₁ hu₁ t ht
      have hu₁I : u₁ ∈ Ioo 0 R := ⟨hu₁.1, lt_of_le_of_lt hu₁.2 hr₁.2⟩
      have hts_sub : Icc t u₁ ⊆ Ioo 0 R := fun x hx ↦
        ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 hu₁I.2⟩
      have hts_ioc : Icc t u₁ ⊆ Ioc 0 r₁ := fun x hx ↦
        ⟨lt_of_lt_of_le ht.1 hx.1, le_trans hx.2 hu₁.2⟩
      refine antitone_diff_of_hasDerivAt_mul
        (A := v₀) (A' := deriv v₀) (F := quotientV v v₀) (q := quotientY v v₀)
        ht.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hY_anti.mono hts_ioc)
      · exact hsol₀.v_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx))
      · exact hsol₀.v_deriv_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx))
      · exact (hsol.v_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hts_sub hx))).congr
          fun x hx ↦ by
            rw [quotientV_def, mul_div_cancel₀ _ (hv₀_pos_val x (hts_sub hx)).ne']
      · exact hY_cont.mono hts_sub
      · exact fun x hx ↦ hv₀_pos_val x (hts_sub hx)
      · exact fun x hx ↦ hv₀_pos x (hts_sub (Ioo_subset_Icc_self hx))
      · exact fun x hx ↦ (hsol₀.v_diff.differentiableAt
          (isOpen_Ioo.mem_nhds (hts_sub (Ioo_subset_Icc_self hx)))).hasDerivAt
      · intro x hx
        have hxI := hts_sub (Ioo_subset_Icc_self hx)
        have hd := (hsol.v_diff.differentiableAt (isOpen_Ioo.mem_nhds hxI)).hasDerivAt
        have heq_nhds : (fun y ↦ v₀ y * quotientV v v₀ y) =ᶠ[𝓝 x] v := by
          filter_upwards [isOpen_Ioo.mem_nhds hxI] with y hy
          rw [quotientV_def, mul_div_cancel₀ _ (hv₀_pos_val y hy).ne']
        refine hd.congr_of_eventuallyEq heq_nhds |>.congr_deriv ?_
        rw [quotientY_def, mul_div_cancel₀ _ (hv₀_pos x hxI).ne']
    have hHv_neg : ∀ s ∈ Ioc 0 r₁, Hv s < 0 := by
      intro s hs
      refine lt_of_lt_of_le (hHv_anti s hs (s / 2) ⟨half_pos hs.1, half_lt_self hs.1⟩) ?_
      have h_le : Hv (s / 2) ≤ -v 0 := by
        refine le_of_tendsto_of_tendsto tendsto_const_nhds hHv_lim ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos hs.1)] with t ht
        exact (hHv_anti (s / 2) ⟨half_pos hs.1, le_trans (half_lt_self hs.1).le hs.2⟩ t ht).le
      linarith
    have hV_neg_end : ∀ s ∈ Ioc 0 r₁, deriv (quotientV v v₀) s < 0 := by
      intro s hs
      have hsI : s ∈ Ioo 0 R := ⟨hs.1, lt_of_le_of_lt hs.2 hr₁.2⟩
      rw [(hV_deriv s hsI).deriv]
      have hHv_s := hHv_neg s hs
      dsimp only [Hv] at hHv_s
      rw [quotientY_def, quotientV_def] at hHv_s
      have hnum_neg : deriv v s * v₀ s - v s * deriv v₀ s < 0 := by
        have hmul : deriv v₀ s * (v₀ s * (deriv v s / deriv v₀ s) - v₀ s * (v s / v₀ s)) < 0 :=
          mul_neg_of_pos_of_neg (hv₀_pos s hsI) hHv_s
        have heq_n : deriv v₀ s * (v₀ s * (deriv v s / deriv v₀ s) - v₀ s * (v s / v₀ s)) =
            deriv v s * v₀ s - v s * deriv v₀ s := by
          calc deriv v₀ s * (v₀ s * (deriv v s / deriv v₀ s) - v₀ s * (v s / v₀ s))
              = v₀ s * (deriv v₀ s * (deriv v s / deriv v₀ s)) -
                  deriv v₀ s * (v₀ s * (v s / v₀ s)) := by ring
            _ = v₀ s * deriv v s - deriv v₀ s * v s := by
                  rw [mul_div_cancel₀ _ (hv₀_pos s hsI).ne',
                    mul_div_cancel₀ _ (hv₀_pos_val s hsI).ne']
            _ = deriv v s * v₀ s - v s * deriv v₀ s := by ring
        rwa [heq_n] at hmul
      exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (hv₀_pos_val s hsI))
    exact fun s hs ↦ ⟨hW_neg s hs, hU_neg s hs, hY_neg s hs, hV_neg_end s hs⟩
  have hV_deriv_cont : ContinuousOn (deriv (quotientV v v₀)) (Ioo 0 R) := by
    have hsub : Ioo 0 R ⊆ insert 0 (Ioo 0 R) := subset_insert 0 _
    refine ((((hsol.v_deriv_cont.mono hsub).mul (hsol₀.v_cont.mono hsub)).sub
      ((hsol.v_cont.mono hsub).mul (hsol₀.v_deriv_cont.mono hsub))).div
      ((hsol₀.v_cont.mono hsub).pow 2)
      (fun r hr ↦ pow_ne_zero 2 (hv₀_pos_val r hr).ne')).congr ?_
    intro r hr
    exact (hV_deriv r hr).deriv
  have hV_all_neg : ∀ r ∈ Ioo 0 R, deriv (quotientV v v₀) r < 0 := by
    have hev_neg : ∀ᶠ s in 𝓝[>] 0, Hv s < 0 :=
      hHv_lim.eventually (Iio_mem_nhds (neg_lt_zero.mpr hv0))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
    obtain ⟨ε, hεpos, hε⟩ := hev_neg
    set r₀ : ℝ := min (ε / 2) (R / 2)
    have hr₀ : r₀ ∈ Ioo 0 R := ⟨lt_min (half_pos hεpos) (half_pos hR),
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR)⟩
    have hr₀_ioo : ∀ s ∈ Ioo 0 r₀, deriv (quotientV v v₀) s < 0 := by
      intro s hs
      have hsI : s ∈ Ioo 0 R := ⟨hs.1, lt_trans hs.2 hr₀.2⟩
      have hdist : dist s 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact lt_trans (lt_of_lt_of_le hs.2 (min_le_left _ _)) (half_lt_self hεpos)
      have hHv_s := hε hdist hs.1
      rw [(hV_deriv s hsI).deriv]
      dsimp only [Hv] at hHv_s
      rw [quotientY_def, quotientV_def] at hHv_s
      have hnum_neg : deriv v s * v₀ s - v s * deriv v₀ s < 0 := by
        have hmul : deriv v₀ s * (v₀ s * (deriv v s / deriv v₀ s) - v₀ s * (v s / v₀ s)) < 0 :=
          mul_neg_of_pos_of_neg (hv₀_pos s hsI) hHv_s
        have heq_n : deriv v₀ s * (v₀ s * (deriv v s / deriv v₀ s) - v₀ s * (v s / v₀ s)) =
            deriv v s * v₀ s - v s * deriv v₀ s := by
          calc deriv v₀ s * (v₀ s * (deriv v s / deriv v₀ s) - v₀ s * (v s / v₀ s))
              = v₀ s * (deriv v₀ s * (deriv v s / deriv v₀ s)) -
                  deriv v₀ s * (v₀ s * (v s / v₀ s)) := by ring
            _ = v₀ s * deriv v s - deriv v₀ s * v s := by
                  rw [mul_div_cancel₀ _ (hv₀_pos s hsI).ne',
                    mul_div_cancel₀ _ (hv₀_pos_val s hsI).ne']
            _ = deriv v s * v₀ s - v s * deriv v₀ s := by ring
        rwa [heq_n] at hmul
      exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (hv₀_pos_val s hsI))
    intro r hr
    rcases lt_or_ge r r₀ with hlt | hge
    · exact hr₀_ioo r ⟨hr.1, hlt⟩
    · have hr_plus : (r + R) / 2 ∈ Ioo r₀ R := ⟨by linarith [hr.2], by linarith [hr.2]⟩
      set R' : ℝ := (r + R) / 2
      let T : Set ℝ :=
        {x | x ∈ Icc r₀ R' ∧ ∀ s ∈ Ioc 0 x, deriv (quotientV v v₀) s < 0}
      have hsub_R' : Icc r₀ R' ⊆ Ioo 0 R := fun x hx ↦
        ⟨lt_of_lt_of_le hr₀.1 hx.1, lt_of_le_of_lt hx.2 hr_plus.2⟩
      have hr₀_mem_T : r₀ ∈ T := ⟨left_mem_Icc.mpr hr_plus.1.le,
        fun s hs ↦ (hprop_step r₀ hr₀ hr₀_ioo s hs).2.2.2⟩
      have hT_ne : T.Nonempty := ⟨r₀, hr₀_mem_T⟩
      have hT_bdd : BddAbove T := ⟨R', fun _ hx ↦ hx.1.2⟩
      set c : ℝ := sSup T
      have hc_mem : c ∈ Icc r₀ R' := ⟨le_csSup hT_bdd hr₀_mem_T, csSup_le hT_ne (fun _ hx ↦ hx.1.2)⟩
      have hcI : c ∈ Ioo 0 R := hsub_R' hc_mem
      have hc_sub_lt : ∀ t ∈ Ioo 0 c, deriv (quotientV v v₀) t < 0 := by
        intro t ht
        rcases lt_or_ge t r₀ with htr₀ | htr₀
        · exact hr₀_ioo t ⟨ht.1, htr₀⟩
        · obtain ⟨y, hyT, hty⟩ := exists_lt_of_lt_csSup hT_ne ht.2
          exact hyT.2 t ⟨ht.1, hty.le⟩
      have hc_mem_T : c ∈ T :=
        ⟨hc_mem, fun s hs ↦ (hprop_step c hcI hc_sub_lt s hs).2.2.2⟩
      have hc_eq : c = R' := by
        by_contra hne
        have hc_lt : c < R' := lt_of_le_of_ne hc_mem.2 hne
        have hc_neg : deriv (quotientV v v₀) c < 0 := hc_mem_T.2 c (right_mem_Ioc.mpr hcI.1)
        obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp
          ((hV_deriv_cont.continuousAt (isOpen_Ioo.mem_nhds hcI)).eventually
            (Iio_mem_nhds hc_neg))
        set c' : ℝ := min R' (c + δ / 2)
        have hc_lt_c' : c < c' := lt_min hc_lt (by linarith)
        have hc'_mem : c' ∈ Icc r₀ R' := ⟨le_trans hc_mem.1 hc_lt_c'.le, min_le_left _ _⟩
        have hc'_mem_T : c' ∈ T := by
          refine ⟨hc'_mem, fun s hs ↦ ?_⟩
          rcases le_or_gt s c with hsc | hcs
          · exact hc_mem_T.2 s ⟨hs.1, hsc⟩
          · have hdist : dist s c < δ := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hcs)]
              have hs_le : s ≤ c + δ / 2 := le_trans hs.2 (min_le_right _ _)
              linarith
            exact hδ hdist
        linarith [le_csSup hT_bdd hc'_mem_T]
      have hR'_mem_T : R' ∈ T := hc_eq ▸ hc_mem_T
      exact hR'_mem_T.2 r ⟨hr.1, by dsimp only [R']; linarith [hr.2]⟩
  have hderiv_all_neg : ∀ r ∈ Ioo 0 R,
      deriv (quotientU u u₀) r < 0 ∧
      deriv (quotientV v v₀) r < 0 ∧
      deriv (quotientW u u₀) r < 0 ∧
      deriv (quotientY v v₀) r < 0 := by
    intro r hr
    have h4 := hprop_step r hr (fun s hs ↦ hV_all_neg s ⟨hs.1, lt_trans hs.2 hr.2⟩)
      r (right_mem_Ioc.mpr hr.1)
    exact ⟨h4.2.1, h4.2.2.2, h4.1, h4.2.2.1⟩
  exact ⟨strictAntiOn_of_deriv_neg (convex_Ioo 0 R) hU_cont
      (fun r hr ↦ by rw [interior_Ioo] at hr; exact (hderiv_all_neg r hr).1),
    strictAntiOn_of_deriv_neg (convex_Ioo 0 R) hV_cont
      (fun r hr ↦ by rw [interior_Ioo] at hr; exact (hderiv_all_neg r hr).2.1),
    strictAntiOn_of_deriv_neg (convex_Ioo 0 R) hW_cont
      (fun r hr ↦ by rw [interior_Ioo] at hr; exact (hderiv_all_neg r hr).2.2.1),
    strictAntiOn_of_deriv_neg (convex_Ioo 0 R) hY_cont
      (fun r hr ↦ by rw [interior_Ioo] at hr; exact (hderiv_all_neg r hr).2.2.2)⟩

/-- Global version of Theorem 3.2 on $\mathbb{R}^n$ (`Ioi 0`). -/
theorem monotonic_comparison_Ioi {p α : ℝ} {n : ℕ} {f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ}
    {u v u₀ v₀ : ℝ → ℝ}
    (hp : 1 < p) (hn : 2 ≤ n) (hα : 0 ≤ α)
    (hb1 : HypB1 f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃)
    (hb2 : HypB2 g₁ g₂ g₃ h₁ h₂ h₃)
    (hb3 : HypB3 g₁ g₂ g₃ h₁ h₂ h₃)
    (hb5 : HypB5 g₁ g₂ g₃ h₁ h₂ h₃)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ (Ioi 0) u v)
    (hsol₀ : IsRadialSysSolution p n α f₁ f₂ h₁ h₂ h₃ (Ioi 0) u₀ v₀)
    (hu0 : 0 < u 0) (hv0 : 0 < v 0)
    (horig : OriginDecayCond u₀ v₀) :
    StrictAntiOn (quotientU u u₀) (Ioi 0) ∧
      StrictAntiOn (quotientV v v₀) (Ioi 0) ∧
      StrictAntiOn (quotientW u u₀) (Ioi 0) ∧
      StrictAntiOn (quotientY v v₀) (Ioi 0) := by
  have h_pair : ∀ a ∈ Ioi (0 : ℝ), ∀ b ∈ Ioi (0 : ℝ), a < b →
      quotientU u u₀ b < quotientU u u₀ a ∧
      quotientV v v₀ b < quotientV v v₀ a ∧
      quotientW u u₀ b < quotientW u u₀ a ∧
      quotientY v v₀ b < quotientY v v₀ a := by
    intro a ha b hb hab
    have hR : 0 < b + 1 := by linarith [mem_Ioi.mp hb]
    have hm := monotonic_comparison hp hn hα hR hb1 hb2 hb3 hb5
      (isRadialSysSolution_Ioi_to_Ioo hsol)
      (isRadialSysSolution_Ioi_to_Ioo hsol₀)
      hu0 hv0 horig
    exact ⟨hm.1 ⟨ha, by linarith⟩ ⟨hb, by linarith⟩ hab,
      hm.2.1 ⟨ha, by linarith⟩ ⟨hb, by linarith⟩ hab,
      hm.2.2.1 ⟨ha, by linarith⟩ ⟨hb, by linarith⟩ hab,
      hm.2.2.2 ⟨ha, by linarith⟩ ⟨hb, by linarith⟩ hab⟩
  exact ⟨fun a ha b hb hab ↦ (h_pair a ha b hb hab).1,
    fun a ha b hb hab ↦ (h_pair a ha b hb hab).2.1,
    fun a ha b hb hab ↦ (h_pair a ha b hb hab).2.2.1,
    fun a ha b hb hab ↦ (h_pair a ha b hb hab).2.2.2⟩

end Papers.arxiv_2307_00585

end
