module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Constantinou, C. Xenophontos, "Analytic
   regularity for a singularly perturbed fourth order reaction-diffusion boundary value
   problem", arXiv:2311.06849, https://arxiv.org/abs/2311.06849. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06849.SturmLiouvilleBounds

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.Within
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence of Analytic Sturm-Liouville BVP Solutions

This module constructs real-analytic classical solutions on $[0, 1]$ to the second-order
Sturm-Liouville boundary value problem $-(\alpha w')' + \beta w = g$, $w(0) = g^-$, $w(1) = g^+$
by patching local Picard-Lindelof solutions, establishing local real-analyticity via
Cauchy-Kovalevskaya (`PaperLib.Analysis.ODE.AnalyticSystem`), and shooting from $x = 0$.

## Main declarations

- `exists_sturmLiouville_sol`: existence of a real-analytic classical solution
  $w \in C^\omega([0, 1])$ for analytic data $(\alpha, \beta, g)$ with
  $\alpha \ge \alpha_{\min} > 0$ and $\beta \ge 0$.

## Source correspondence

- `exists_sturmLiouville_sol`: used in Section 2 (`\label{eq:Uj}`, Table 1) and Section 3.2
  (proof of Theorem `\label{thm:main0}`) to define the outer expansion sequence $\{U_j\}$.
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators ContDiff NNReal Topology
open Filter MeasureTheory Set

public section

private lemma exists_sturmLiouville_ivp {α β g : ℝ → ℝ} {Cβ Cg αmin : ℝ}
    (_hCβ : 0 < Cβ) (hCg : 0 < Cg)
    (hα : ContDiffOn ℝ ⊤ α (Icc (0 : ℝ) 1)) (hβ : ContDiffOn ℝ ⊤ β (Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ ⊤ g (Icc (0 : ℝ) 1))
    (hβ_ub : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ Cβ)
    (hg_ub : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ Cg)
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (u₀ v₀ : ℝ) :
    ∃ w : ℝ → ℝ,
      ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x) ∧
      w 0 = u₀ ∧ α 0 * derivWithin w (Icc (0 : ℝ) 1) 0 = v₀ := by
  let s := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun t y ↦ (y.2 / α t, β t * y.1 - g t)
  let K : ℝ≥0 := ⟨max (1 / αmin) Cβ, by positivity⟩
  have hK_lip : ∀ t ∈ s, LipschitzWith K (f t) := fun t ht ↦
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      have hαt := hα_lb t ht; have hαt_pos := lt_of_lt_of_le hαmin hαt
      refine max_le ?_ ?_
      · rw [← sub_div, abs_div, abs_of_pos hαt_pos]
        calc |y₁.2 - y₂.2| / α t ≤ |y₁.2 - y₂.2| / αmin :=
              div_le_div_of_nonneg_left (abs_nonneg _) hαmin hαt
          _ = (1 / αmin) * |y₁.2 - y₂.2| := by ring
          _ ≤ (K : ℝ) * max |y₁.1 - y₂.1| |y₁.2 - y₂.2| :=
              mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _) K.2
      · rw [show (β t * y₁.1 - g t) - (β t * y₂.1 - g t) = β t * (y₁.1 - y₂.1) by ring, abs_mul]
        exact mul_le_mul (le_trans (hβ_ub t ht) (le_max_right _ _))
          (le_max_left _ _) (abs_nonneg _) K.2
  have hf_cont : ∀ y : ℝ × ℝ, ContinuousOn (fun t ↦ f t y) s := fun y ↦
    (continuousOn_const.div hα.continuousOn fun t ht ↦
      (lt_of_lt_of_le hαmin (hα_lb t ht)).ne').prodMk
      ((hβ.continuousOn.mul continuousOn_const).sub hg.continuousOn)
  have hf_norm : ∀ t ∈ s, ∀ y : ℝ × ℝ, ‖f t y‖ ≤ (K : ℝ) * ‖y‖ + Cg := fun t ht y ↦ by
    have h0 := (hK_lip t ht).dist_le_mul y 0; simp only [dist_zero_right] at h0
    have hf0 : ‖f t 0‖ ≤ Cg := by
      rw [Prod.norm_def]; refine max_le ?_ ?_
      · simp only [f, Prod.snd_zero, zero_div, norm_zero]; exact hCg.le
      · simpa [f] using hg_ub t ht
    exact (norm_le_norm_sub_add _ _).trans (add_le_add h0 hf0)
  let N : ℕ := Nat.ceil (2 * (K : ℝ)) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_cast : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hKN : (K : ℝ) / (N : ℝ) ≤ 1 / 2 := by
    have hceil : 2 * (K : ℝ) ≤ (N : ℝ) := by
      dsimp [N]; push_cast; linarith [Nat.le_ceil (2 * (K : ℝ))]
    rw [div_le_div_iff₀ hN_cast zero_lt_two]; linarith
  have hglue : ∀ m : ℕ, m ≤ N →
      ∃ y : ℝ → ℝ × ℝ, y 0 = (u₀, v₀) ∧
        ∀ t ∈ Icc (0 : ℝ) ((m : ℝ) / (N : ℝ)),
          HasDerivWithinAt y (f t (y t)) (Icc (0 : ℝ) ((m : ℝ) / (N : ℝ))) t := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ ↦ (u₀, v₀), rfl, fun t ht ↦ ?_⟩
      rcases ht with ⟨ht1, ht2⟩
      have ht0 : t = 0 := le_antisymm (by simpa using ht2) ht1
      subst ht0
      have hss : Icc (0 : ℝ) (((0 : ℕ) : ℝ) / (N : ℝ)) = {0} := by simp
      rw [hss, hasDerivWithinAt_iff_tendsto]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [mem_singleton_iff.mp hy]
    | succ m ihm =>
      obtain ⟨y₁, hy₁0, hy₁_deriv⟩ := ihm (Nat.le_of_succ_le hm)
      set t₁ : ℝ := (m : ℝ) / (N : ℝ)
      set t₂ : ℝ := ((m + 1 : ℕ) : ℝ) / (N : ℝ)
      have ht₁_nn : 0 ≤ t₁ := by positivity
      have ht₁₂ : t₁ ≤ t₂ := by dsimp [t₁, t₂]; gcongr; exact_mod_cast Nat.le_succ m
      have ht₂_le1 : t₂ ≤ 1 := by dsimp [t₂]; rw [div_le_one hN_cast]; exact_mod_cast hm
      set x₁ : ℝ × ℝ := y₁ t₁
      let a : ℝ≥0 := ⟨2 * (‖x₁‖ + Cg + 1), by positivity⟩
      let L : ℝ≥0 := ⟨(K : ℝ) * (‖x₁‖ + (a : ℝ)) + Cg, by positivity⟩
      have ha_coe : (a : ℝ) = 2 * (‖x₁‖ + Cg + 1) := rfl
      have hL_coe : (L : ℝ) = (K : ℝ) * (‖x₁‖ + (a : ℝ)) + Cg := rfl
      have hpl : IsPicardLindelof f (tmin := t₁) (tmax := t₂) ⟨t₁, mem_Icc.mpr ⟨le_rfl, ht₁₂⟩⟩ x₁
          a 0 L K :=
        { lipschitzOnWith := fun t ht ↦
            (hK_lip t ⟨le_trans ht₁_nn ht.1, le_trans ht.2 ht₂_le1⟩).lipschitzOnWith
          continuousOn := fun y _ ↦
            (hf_cont y).mono fun t ht ↦ ⟨le_trans ht₁_nn ht.1, le_trans ht.2 ht₂_le1⟩
          norm_le := fun t ht y hy ↦ by
            have hdist : ‖y - x₁‖ ≤ (a : ℝ) := by simpa [dist_eq_norm] using hy
            have hy_norm : ‖y‖ ≤ ‖x₁‖ + (a : ℝ) := by
              calc ‖y‖ = ‖(y - x₁) + x₁‖ := by ring_nf
                _ ≤ ‖y - x₁‖ + ‖x₁‖ := norm_add_le _ _
                _ ≤ ‖x₁‖ + (a : ℝ) := by linarith
            exact (hf_norm t ⟨le_trans ht₁_nn ht.1, le_trans ht.2 ht₂_le1⟩ y).trans
              (by rw [hL_coe]; gcongr)
          mul_max_le := by
            have hdiff : t₂ - t₁ = 1 / (N : ℝ) := by
              dsimp [t₁, t₂]; push_cast; field_simp [hN_cast.ne']; ring
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
              dsimp [N]; push_cast
              linarith [show (0 : ℝ) ≤ (Nat.ceil (2 * (K : ℝ)) : ℝ) by positivity]
            have hCg_div : Cg * (1 / (N : ℝ)) ≤ Cg := by
              rw [mul_one_div, div_le_iff₀ hN_cast]; nlinarith
            have hmax : max (t₂ - ((⟨t₁, mem_Icc.mpr ⟨le_rfl, ht₁₂⟩⟩ : Icc t₁ t₂) : ℝ))
                (((⟨t₁, mem_Icc.mpr ⟨le_rfl, ht₁₂⟩⟩ : Icc t₁ t₂) : ℝ) - t₁) = 1 / (N : ℝ) := by
              change max (t₂ - t₁) (t₁ - t₁) = 1 / (N : ℝ)
              rw [sub_self, max_eq_left (sub_nonneg.mpr ht₁₂), hdiff]
            rw [hmax, NNReal.coe_zero, sub_zero]
            calc (L : ℝ) * (1 / (N : ℝ))
                = ((K : ℝ) / (N : ℝ)) * (‖x₁‖ + (a : ℝ)) + Cg * (1 / (N : ℝ)) := by
                    rw [hL_coe]; ring
              _ ≤ (1 / 2) * (‖x₁‖ + (a : ℝ)) + Cg := by gcongr
              _ ≤ (a : ℝ) := by rw [ha_coe]; linarith [norm_nonneg x₁] }
      obtain ⟨y₂, hy₂_t₁, hy₂_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      let y : ℝ → ℝ × ℝ := fun t ↦ if t ≤ t₁ then y₁ t else y₂ t
      have hy_eq₁ : EqOn y y₁ (Icc (0 : ℝ) t₁) :=
        fun t ht ↦ ite_eq_left_iff.mpr (fun h ↦ (h ht.2).elim)
      have hy_eq₂ : EqOn y y₂ (Icc t₁ t₂) := fun t ht ↦
        (eq_or_lt_of_le ht.1).elim (fun h ↦ by subst h; simp [y, hy₂_t₁, x₁])
          (fun hgt ↦ ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hgt h).elim)
      refine ⟨y, (hy_eq₁ ⟨le_rfl, ht₁_nn⟩).trans hy₁0, fun t ht ↦ ?_⟩
      rw [(Icc_union_Icc_eq_Icc ht₁_nn ht₁₂).symm]
      rcases lt_trichotomy t t₁ with hlt | rfl | hgt
      · have h := hy₁_deriv t ⟨ht.1, hlt.le⟩; rw [← hy_eq₁ ⟨ht.1, hlt.le⟩] at h
        refine (h.congr hy_eq₁ (hy_eq₁ ⟨ht.1, hlt.le⟩)).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Iio t₁, isOpen_Iio, hlt, fun r ⟨hr1, hr2⟩ ↦
            hr2.elim id fun h2 ↦ (not_le.mpr hr1 h2.1).elim⟩)
      · have h1 := hy₁_deriv t₁ ⟨ht₁_nn, le_rfl⟩; rw [← hy_eq₁ ⟨ht₁_nn, le_rfl⟩] at h1
        have h2 := hy₂_deriv t₁ ⟨le_rfl, ht₁₂⟩; rw [← hy_eq₂ ⟨le_rfl, ht₁₂⟩] at h2
        exact (h1.congr hy_eq₁ (hy_eq₁ ⟨ht₁_nn, le_rfl⟩)).union
          (h2.congr hy_eq₂ (hy_eq₂ ⟨le_rfl, ht₁₂⟩))
      · have h := hy₂_deriv t ⟨hgt.le, ht.2⟩; rw [← hy_eq₂ ⟨hgt.le, ht.2⟩] at h
        refine (h.congr hy_eq₂ (hy_eq₂ ⟨hgt.le, ht.2⟩)).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Ioi t₁, isOpen_Ioi, hgt, fun r ⟨hr1, hr2⟩ ↦
            hr2.elim (fun h1 ↦ (not_le.mpr hr1 h1.2).elim) id⟩)
  obtain ⟨y, hy0, hy_deriv⟩ := hglue N (le_refl N)
  rw [div_self hN_cast.ne'] at hy_deriv
  let Z : ℝ → ℝ × (ℝ × ℝ) := fun t ↦ (t, y t)
  let P : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun z ↦ (1, f z.1 z.2)
  have hZ_deriv : ∀ t ∈ s, HasDerivWithinAt Z (P (Z t)) s t := fun t ht ↦
    (hasDerivWithinAt_id t s).prodMk (hy_deriv t ht)
  have hZ_cont : ContinuousOn Z s := fun t ht ↦ (hZ_deriv t ht).continuousWithinAt
  have hZ_cd : ContDiffOn ℝ ⊤ Z s := by
    intro t₀ ht₀
    obtain ⟨α_ext, _, hα_eq, hα_an⟩ :=
      analyticWithinAt_iff_exists_analyticAt'.mp (hα.analyticOn t₀ ht₀)
    obtain ⟨β_ext, _, hβ_eq, hβ_an⟩ :=
      analyticWithinAt_iff_exists_analyticAt'.mp (hβ.analyticOn t₀ ht₀)
    obtain ⟨g_ext, _, hg_eq, hg_an⟩ :=
      analyticWithinAt_iff_exists_analyticAt'.mp (hg.analyticOn t₀ ht₀)
    rw [insert_eq_of_mem ht₀] at hα_eq hβ_eq hg_eq
    let P_loc : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
      fun z ↦ (1, (z.2.2 / α_ext z.1, β_ext z.1 * z.2.1 - g_ext z.1))
    have hP_loc_an : ∀ r ∈ s, AnalyticAt ℝ α_ext r → AnalyticAt ℝ β_ext r →
        AnalyticAt ℝ g_ext r → AnalyticAt ℝ P_loc (Z r) := fun r hr ha hb hc ↦
      analyticAt_const.prod
        (((analyticAt_snd.comp analyticAt_snd).div (ha.comp analyticAt_fst)
          (by change α_ext r ≠ 0; rw [← hα_eq hr]
              exact (lt_of_lt_of_le hαmin (hα_lb r hr)).ne')).prod
          (((hb.comp analyticAt_fst).mul (analyticAt_fst.comp analyticAt_snd)).sub
            (hc.comp analyticAt_fst)))
    have hP_an : AnalyticAt ℝ P_loc (Z t₀) := hP_loc_an t₀ ht₀ hα_an hβ_an hg_an
    obtain ⟨δ, hδ, W, hWt₀, hW_an, hW_ode⟩ :=
      ODE.exists_analyticAt_autonomous_ode_cauchy (t₀ := t₀) hP_an
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.mem_nhds_iff.mp
      (hα_an.eventually_analyticAt.and
        (hβ_an.eventually_analyticAt.and hg_an.eventually_analyticAt))
    set η : ℝ := min (δ / 2) (η₀ / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    let a' : ℝ := max 0 (t₀ - η)
    let b' : ℝ := min 1 (t₀ + η)
    have hab_s : Icc a' b' ⊆ s := fun r hr ↦
      ⟨le_trans (le_max_left _ _) hr.1, le_trans hr.2 (min_le_left _ _)⟩
    have hab_open : Icc a' b' ⊆ Ioo (t₀ - δ) (t₀ + δ) := fun r hr ↦
      ⟨by linarith [le_max_right 0 (t₀ - η), hr.1, min_le_left (δ / 2) (η₀ / 2)],
       by linarith [min_le_right 1 (t₀ + η), hr.2, min_le_left (δ / 2) (η₀ / 2)]⟩
    have heq_ab : EqOn Z W (Icc a' b') :=
      ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode
        ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩ hWt₀.symm
        (hZ_cont.mono hab_s) (fun r hr ↦ (hW_ode r (hab_open hr)).continuousAt.continuousWithinAt)
        (fun r hr ↦ by
          have hrs := hab_s hr
          have hagr : P (Z r) = P_loc (Z r) := by
            simp only [P, P_loc, f, Z, hα_eq hrs, hβ_eq hrs, hg_eq hrs]
          rw [← hagr]; exact (hZ_deriv r hrs).mono hab_s)
        (fun r hr ↦ (hW_ode r (hab_open hr)).hasDerivWithinAt)
        fun r hr ↦ by
          have hball : r ∈ Metric.ball t₀ η₀ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [le_trans (le_max_right 0 (t₀ - η)) hr.1,
              le_trans hr.2 (min_le_right 1 (t₀ + η)), min_le_right (δ / 2) (η₀ / 2)]
          obtain ⟨hαr, hβr, hgr⟩ := hη₀ hball; exact hP_loc_an r (hab_s hr) hαr hβr hgr
    have hZ_w : ContDiffWithinAt ℝ ⊤ Z (Icc a' b') t₀ :=
      ((hW_an.contDiffOn_of_completeSpace t₀ (hab_open
        ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩)).mono hab_open).congr
        heq_ab (heq_ab ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩)
    refine hZ_w.mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioo (t₀ - η) (t₀ + η), Ioo_mem_nhds (by linarith) (by linarith), fun r hr ↦
        ⟨max_le hr.2.1 hr.1.1.le, le_min hr.2.2 hr.1.2.le⟩⟩)
  let u : ℝ → ℝ := fun t ↦ (y t).1
  have hu_cd : ContDiffOn ℝ ⊤ u s := by
    have : u = Prod.fst ∘ Prod.snd ∘ Z := rfl
    rw [this]
    exact contDiffOn_fst.comp (contDiffOn_snd.comp hZ_cd (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hu_dw : ∀ t ∈ s, derivWithin u s t = (y t).2 / α t := by
    intro t ht
    have hd : HasDerivWithinAt u (f t (y t)).1 s t := (hy_deriv t ht).fst
    exact hd.derivWithin (hs t ht)
  refine ⟨u, hu_cd, ?_, ?_, ?_⟩
  · intro x hx
    rw [sturmLiouvilleOp_def]
    have heq_open : EqOn (fun t ↦ α t * deriv u t) (fun t ↦ (y t).2) (Ioo (0 : ℝ) 1) := by
      intro t ht
      have h1 : deriv u t = derivWithin u s t :=
        (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
      dsimp only
      rw [h1, hu_dw t (Ioo_subset_Icc_self ht)]
      field_simp [(lt_of_lt_of_le hαmin (hα_lb t (Ioo_subset_Icc_self ht))).ne']
    have hd_eq : deriv (fun t ↦ α t * deriv u t) x = deriv (fun t ↦ (y t).2) x :=
      Filter.EventuallyEq.deriv_eq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) heq_open)
    have hvy : deriv (fun t ↦ (y t).2) x = β x * u x - g x := by
      have hd : HasDerivWithinAt (fun r ↦ (y r).2) (f x (y x)).2 s x :=
        (hy_deriv x (Ioo_subset_Icc_self hx)).snd
      exact (hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv
    rw [hd_eq, hvy]; ring
  · change (y 0).1 = u₀; rw [hy0]
  · rw [hu_dw 0 ⟨le_rfl, zero_le_one⟩, hy0]
    have hα0 : α 0 ≠ 0 := (lt_of_lt_of_le hαmin (hα_lb 0 ⟨le_rfl, zero_le_one⟩)).ne'
    field_simp [hα0]

/-- Existence of a real-analytic classical solution $w \in C^\omega([0, 1])$ to the second-order
Sturm-Liouville boundary value problem $-(\alpha w')' + \beta w = g$ on $(0, 1)$ with
$w(0) = g^-, w(1) = g^+$. -/
theorem exists_sturmLiouville_sol {α β g : ℝ → ℝ} {Cα γα Cβ γβ Cg γg αmin : ℝ}
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hCg : 0 < Cg) (hγg : 0 < γg)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hg : IsAnalyticBoundOnI g Cg γg)
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x)
    (gm gp : ℝ) :
    ∃ w : ℝ → ℝ,
      ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x) ∧
      w 0 = gm ∧ w 1 = gp := by
  have _ := hCα; have _ := hγα; have _ := hγβ; have _ := hγg
  let s := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hβ_ub : ∀ x ∈ s, |β x| ≤ Cβ := fun x hx ↦
    le_trans (abs_le_supNormI hβ.contDiffOn.continuousOn hx) (by simpa using hβ.bound 0)
  have hg_ub : ∀ x ∈ s, |g x| ≤ Cg := fun x hx ↦
    le_trans (abs_le_supNormI hg.contDiffOn.continuousOn hx) (by simpa using hg.bound 0)
  obtain ⟨up, hup_cd, hup_ode, hup0, _⟩ := exists_sturmLiouville_ivp
    hCβ hCg hα.contDiffOn hβ.contDiffOn hg.contDiffOn hβ_ub hg_ub hαmin hα_lb gm 0
  have h0_bound : ∀ x ∈ s, |(0 : ℝ → ℝ) x| ≤ 1 := fun _ _ ↦ by simp
  obtain ⟨u1, hu1_cd, hu1_ode, hu10, hu1_slope⟩ := exists_sturmLiouville_ivp
    hCβ zero_lt_one hα.contDiffOn hβ.contDiffOn contDiffOn_const hβ_ub h0_bound hαmin hα_lb 0 1
  have hu1_1_ne : u1 1 ≠ 0 := by
    intro hu11
    have hibp := sturmLiouville_ibp hα.contDiffOn hβ.contDiffOn contDiffOn_const hu1_cd
      (hu1_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)) hu1_ode
    rw [hu10, hu11] at hibp
    simp only [mul_zero, sub_zero] at hibp
    have hcont_int : ContinuousOn
        (fun x ↦ α x * (derivWithin u1 s x) ^ 2 + β x * (u1 x) ^ 2) s :=
      (hα.contDiffOn.continuousOn.mul ((hu1_cd.continuousOn_derivWithin hs (by simp)).pow 2)).add
        (hβ.contDiffOn.continuousOn.mul (hu1_cd.continuousOn.pow 2))
    have hnonneg : ∀ x ∈ s, 0 ≤ α x * (derivWithin u1 s x) ^ 2 + β x * (u1 x) ^ 2 := by
      intro x hx
      exact add_nonneg (mul_nonneg (lt_of_lt_of_le hαmin (hα_lb x hx)).le (sq_nonneg _))
        (mul_nonneg (hβ_lb x hx) (sq_nonneg _))
    have hint0' : ∫ x in Ioc (0 : ℝ) 1,
        (α x * (derivWithin u1 s x) ^ 2 + β x * (u1 x) ^ 2) = 0 := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact (intervalIntegral.integral_congr fun x _ ↦ by
        change (β x * u1 x - 0) * u1 x + α x * derivWithin u1 s x * derivWithin u1 s x =
          α x * (derivWithin u1 s x) ^ 2 + β x * (u1 x) ^ 2
        ring).symm.trans hibp
    have hzero_ae' : (fun x ↦ α x * (derivWithin u1 s x) ^ 2 + β x * (u1 x) ^ 2)
        =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            exact hnonneg x (Ioc_subset_Icc_self hx))
        (hcont_int.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mp hint0'
    have hzero_ae : ∀ x ∈ Ioo (0 : ℝ) 1, α x * (derivWithin u1 s x) ^ 2 + β x * (u1 x) ^ 2 = 0 :=
      fun x hx ↦ Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset
        Ioo_subset_Ioc_self hzero_ae') isOpen_Ioo
        (hcont_int.mono Ioo_subset_Icc_self) continuousOn_const hx
    have h0 : α 0 * (derivWithin u1 s 0) ^ 2 + β 0 * (u1 0) ^ 2 = 0 := by
      have hle1 := le_of_Ioo_of_continuousOn hcont_int
        (fun y hy ↦ le_of_eq (hzero_ae y hy)) 0 ⟨le_rfl, zero_le_one⟩
      linarith [hnonneg 0 ⟨le_rfl, zero_le_one⟩]
    rw [hu10] at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h0
    have hα0 : 0 < α 0 := lt_of_lt_of_le hαmin (hα_lb 0 ⟨le_rfl, zero_le_one⟩)
    have hdw0 : derivWithin u1 s 0 = 0 :=
      (mul_eq_zero.mp h0).elim (fun h1 ↦ by linarith) sq_eq_zero_iff.mp
    rw [hdw0, mul_zero] at hu1_slope; exact zero_ne_one hu1_slope
  let c : ℝ := (gp - up 1) / u1 1
  let w : ℝ → ℝ := fun x ↦ up x + c * u1 x
  refine ⟨w, hup_cd.add (contDiffOn_const.mul hu1_cd), ?_, ?_, ?_⟩
  · intro x hx
    rw [sturmLiouvilleOp_def]
    have hdw_eq : deriv w =ᶠ[𝓝 x] fun t ↦ deriv up t + c * deriv u1 t := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      have hd : ∀ {v : ℝ → ℝ}, ContDiffOn ℝ ⊤ v s → DifferentiableAt ℝ v t := fun {v} hv ↦
        ((hv.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero t
          (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
      change deriv (fun r ↦ up r + c * u1 r) t = deriv up t + c * deriv u1 t
      rw [deriv_fun_add (hd hup_cd) ((hd hu1_cd).const_mul c), deriv_const_mul c (hd hu1_cd)]
    have hprod_eq : (fun t ↦ α t * deriv w t) =ᶠ[𝓝 x]
        fun t ↦ (α t * deriv up t) + c * (α t * deriv u1 t) :=
      hdw_eq.mono fun t ht ↦ by simp only; rw [ht]; ring
    have hα_d : DifferentiableAt ℝ α x :=
      ((hα.contDiffOn.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero x
        (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)
    have hd_deriv : ∀ {v : ℝ → ℝ}, ContDiffOn ℝ ⊤ v s → DifferentiableAt ℝ (deriv v) x :=
      fun {v} hv ↦ by
        have heq : deriv v =ᶠ[𝓝 x] derivWithin v s :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
            simpa [iteratedDeriv_one, iteratedDerivWithin_one] using
              (iteratedDeriv_eqOn_Ioo_and_abs_le hv 1).1 hy
        rw [heq.differentiableAt_iff, ← iteratedDerivWithin_one]
        exact (hv.differentiableOn_iteratedDerivWithin (by simp) hs x
          (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)
    have hd_prod : deriv (fun t ↦ α t * deriv w t) x =
        deriv (fun t ↦ α t * deriv up t) x + c * deriv (fun t ↦ α t * deriv u1 t) x := by
      rw [hprod_eq.deriv_eq,
        deriv_fun_add (hα_d.fun_mul (hd_deriv hup_cd))
          ((hα_d.fun_mul (hd_deriv hu1_cd)).const_mul c),
        deriv_const_mul c (hα_d.fun_mul (hd_deriv hu1_cd))]
    have h1 := hup_ode x hx; rw [sturmLiouvilleOp_def] at h1
    have h2 : -deriv (fun t ↦ α t * deriv u1 t) x + β x * u1 x = 0 := by
      have h := hu1_ode x hx
      rw [sturmLiouvilleOp_def] at h
      exact h
    rw [hd_prod]; dsimp [w]; linear_combination h1 + c * h2
  · simp [w, hup0, hu10]
  · simp only [w, c]; field_simp [hu1_1_ne]; ring

end

end Papers.arxiv_2311_06849
