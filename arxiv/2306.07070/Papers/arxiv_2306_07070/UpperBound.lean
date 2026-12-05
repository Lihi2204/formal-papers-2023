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

public import PaperLib.Analysis.ODE.KatoBlowUp
public import Papers.arxiv_2306_07070.RammahaFunctional

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lifespan Upper Bound via Kato–Rammaha Differential Inequality (Theorem 2.2 / Section 4)

Fubini geometric lower bound on $F(t)$ for $t \ge R_1 := (R - R_0) / 2$, integration by parts
and Hölder's inequality yielding $H''(t) \ge \frac{1}{2} R_1^{-2(p - 1)} t^{1 - 2p} |H(t)|^p$,
spatial shift reduction, and the blow-up lifespan upper bound $T \le C_2 \varepsilon^{-(p - 1)}$
(Theorem 2.2), completing Section 4 of `arXiv:2306.07070v1`.

## Main declarations

- `rammahaNonlinearIntegral_ge_weighted`, `rammahaFunctionalSecondDeriv_ge_weighted`: Fubini
  geometric lower bound on $F(t)$ and $H''(t)$ for $t \ge R_1$ (eqs. 4.5–4.6).
- `rammahaFunctionalSecondDeriv_ge_rpow`: Kato–Rammaha differential inequality
  $H''(t) \ge \frac{1}{2} R_1^{-2(p - 1)} t^{1 - 2p} |H(t)|^p$ on $[R_1, T]$ (eq. 4.9).
- `not_exists_classicalSolution_upper_bound`: **Theorem 2.2** (`\label{thm:upper-bound}`,
  eqs. 2.15–2.16).

## Source correspondence

- `\label{R_1}`, `\label{esti_H''}` (eqs. 4.4–4.9): `rammahaNonlinearIntegral_ge_weighted`,
  `rammahaFunctionalSecondDeriv_ge_weighted`, `rammahaFunctionalSecondDeriv_ge_rpow`.
- `\label{thm:upper-bound}` (Theorem 2.2, eqs. 2.15–2.16):
  `not_exists_classicalSolution_upper_bound`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_07070

open Set Function MeasureTheory Filter
open scoped Topology ContDiff

/-! ### 1. Fubini characteristic-cone bound and Kato–Rammaha differential inequality -/

section CharacteristicConeBound

private lemma eq_zero_on_Icc_of_integral_eq_zero {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hint : ∫ x in a..b, f x = 0) :
    ∀ x ∈ Set.Icc a b, f x = 0 := by
  rw [intervalIntegral.integral_of_le hab.le] at hint
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hnn x (Ioc_subset_Icc_self hx))
    (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mp hint
  have heq_open : Set.EqOn f (fun _ ↦ 0) (Set.Ioo a b) := by
    intro x hx
    have hmem : f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ioo a b, isOpen_Ioo.mem_nhds hx, fun z hz ↦ ?_⟩
      by_contra hne
      have hpos : 0 < f z := lt_of_le_of_ne (hnn z (Ioo_subset_Icc_self hz)) (Ne.symm hne)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
        (hcont z (Ioo_subset_Icc_self hz)) (f z / 2) (half_pos hpos)
      let U := Set.Ioo (max a (z - δ)) (min b (z + δ))
      have hU_lt : max a (z - δ) < min b (z + δ) :=
        (max_lt hz.1 (by linarith)).trans (lt_min hz.2 (by linarith))
      have hU_sub : U ⊆ Set.Ioc a b := fun q hq ↦
        ⟨(le_max_left _ _).trans_lt hq.1, hq.2.le.trans (min_le_left _ _)⟩
      have hU_meas : volume.restrict (Set.Ioc a b) U ≠ 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hU_sub,
          Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]
        linarith
      have h_all : U ⊆ {q | f q ≠ (0 : ℝ → ℝ) q} := fun q hq hq0 ↦ by
        have hq_Icc : q ∈ Set.Icc a b := Ioc_subset_Icc_self (hU_sub hq)
        have hq_dist : dist q z < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [(le_max_right _ _).trans_lt hq.1],
            by linarith [hq.2.trans_le (min_le_right _ _)]⟩
        have hd := hball hq_Icc hq_dist
        dsimp only [Pi.zero_apply] at hq0
        rw [Real.dist_eq, hq0] at hd
        linarith [abs_sub_lt_iff.mp hd]
      exact hU_meas (measure_mono_null h_all hae)
    exact hmem.self_of_nhds
  exact heq_open.of_subset_closure hcont continuousOn_const
    Ioo_subset_Icc_self (closure_Ioo hab.ne).ge

private lemma rammaha_cone_width_ge {R₀ R t s y : ℝ} (hR : R₀ < R)
    (ht : rammahaMidpoint R₀ R ≤ t) (hs : s ∈ Set.Icc 0 t)
    (hy : y ∈ Set.Icc (s + R₀) (s + R)) :
    ((t - s) / t) * (y - s - R₀) ≤
      min (t + R) (y + t - s) - max (t + R₀) (y - t + s) := by
  have hR1 : 0 < rammahaMidpoint R₀ R := by rw [rammahaMidpoint_apply]; linarith
  have ht_pos : 0 < t := hR1.trans_le ht
  have h2t_ge : R - R₀ ≤ 2 * t := by rw [rammahaMidpoint_apply] at ht; linarith
  have h_ratio_le_one : (t - s) / t ≤ 1 := div_le_one_of_le₀ (by linarith [hs.1]) ht_pos.le
  have hy_nn : 0 ≤ y - s - R₀ := by linarith [hy.1]
  have hy_le_diff : y - s - R₀ ≤ R - R₀ := by linarith [hy.2]
  have h_case1 : ((t - s) / t) * (y - s - R₀) ≤ (y + t - s) - (t + R₀) := by
    have heq : (y + t - s) - (t + R₀) = y - s - R₀ := by ring
    rw [heq]; nlinarith
  have h_case2 : ((t - s) / t) * (y - s - R₀) ≤ (t + R) - (t + R₀) := by
    have heq : (t + R) - (t + R₀) = R - R₀ := by ring
    rw [heq]
    exact (by nlinarith : ((t - s) / t) * (y - s - R₀) ≤ y - s - R₀).trans hy_le_diff
  have h_two_ts : ((t - s) / t) * (y - s - R₀) ≤ 2 * (t - s) := by
    have hmul : ((t - s) / t) * (y - s - R₀) ≤ ((t - s) / t) * (2 * t) :=
      mul_le_mul_of_nonneg_left (hy_le_diff.trans h2t_ge)
        (div_nonneg (by linarith [hs.2]) ht_pos.le)
    have hsimpl : ((t - s) / t) * (2 * t) = 2 * (t - s) := by field_simp [ht_pos.ne']
    linarith
  have h_case3 : ((t - s) / t) * (y - s - R₀) ≤ (y + t - s) - (y - t + s) := by
    have heq : (y + t - s) - (y - t + s) = 2 * (t - s) := by ring
    rw [heq]; exact h_two_ts
  have h_case4 : ((t - s) / t) * (y - s - R₀) ≤ (t + R) - (y - t + s) := by
    have heq : (t + R) - (y - t + s) = 2 * (t - s) + (s + R - y) := by ring
    rw [heq]; linarith [hy.2]
  rcases le_total (t + R) (y + t - s) with hmin | hmin <;>
    rcases le_total (t + R₀) (y - t + s) with hmax | hmax
  · rw [min_eq_left hmin, max_eq_right hmax]; exact h_case4
  · rw [min_eq_left hmin, max_eq_left hmax]; exact h_case2
  · rw [min_eq_right hmin, max_eq_right hmax]; exact h_case3
  · rw [min_eq_right hmin, max_eq_left hmax]; exact h_case1

/-- Fubini geometric lower bound on $F(t)$ for $t \ge R_1 := (R - R_0) / 2$ (eq. 4.5):
$\frac{1}{t} \int_0^t (t - s) \int_{s + R_0}^{s + R} (y - s - R_0) |u_x(y, s)|^p\,
\mathrm{d}y\,\mathrm{d}s \le F(t)$. -/
theorem rammahaNonlinearIntegral_ge_weighted {p T R₀ R t : ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hR : R₀ < R)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (slab T))
    (ht : rammahaMidpoint R₀ R ≤ t) (htT : t ≤ T) :
    (1 / t) * ∫ s in (0 : ℝ)..t, (t - s) *
        ∫ y in (s + R₀)..(s + R), (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p ≤
      rammahaNonlinearIntegral R₀ R p u t := by
  have hR1 : 0 < rammahaMidpoint R₀ R := by rw [rammahaMidpoint_apply]; linarith
  have ht_pos : 0 < t := hR1.trans_le ht
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  let g : ℝ → ℝ → ℝ := fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p
  have hg_cont : ContinuousOn (Function.uncurry g) (slab T) :=
    (Real.continuous_rpow_const hp0).comp_continuousOn
      (continuous_abs.comp_continuousOn
        (continuousOn_deriv_space_of_contDiffOn_one_slab hT (hu.of_le one_le_two)))
  have hg_nn : ∀ y s : ℝ, 0 ≤ g y s := fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  let I_x : Set ℝ := Set.Ioc (t + R₀) (t + R)
  let I_s : Set ℝ := Set.Ioc 0 t
  let φ : ℝ × ℝ → ℝ := fun p ↦ ∫ y in (p.1 - t + p.2)..(p.1 + t - p.2), g y p.2
  have hφ_cont : ContinuousOn φ (Set.Icc (t + R₀) (t + R) ×ˢ Set.Icc 0 t) := by
    let B : Set (ℝ × ℝ) := Set.Icc R₀ (2 * t + R) ×ˢ Set.Icc 0 t
    have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
    have hg_B : ContinuousOn (Function.uncurry g) B :=
      hg_cont.mono fun _ h ↦ mem_slab.mpr ⟨h.2.1, h.2.2.trans htT⟩
    obtain ⟨M₀, hM₀⟩ := hB_comp.exists_bound_of_continuousOn hg_B
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    have hunif_g := Metric.uniformContinuousOn_iff.mp
      (hB_comp.uniformContinuousOn_of_continuous hg_B)
    have hlen_pos : 0 < 2 * t + R - R₀ + 1 := by linarith
    intro q₀ hq₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hunif_ball⟩ := hunif_g (ε / (3 * (2 * t + R - R₀ + 1))) (by positivity)
    refine ⟨min δ₁ (ε / (6 * M)), lt_min hδ₁ (by positivity), fun q hq hdist ↦ ?_⟩
    have hdist1 : |q.1 - q₀.1| < min δ₁ (ε / (6 * M)) := by
      rw [← Real.dist_eq]
      exact (le_max_left (dist q.1 q₀.1) (dist q.2 q₀.2)).trans_lt hdist
    have hdist2 : |q.2 - q₀.2| < min δ₁ (ε / (6 * M)) := by
      rw [← Real.dist_eq]
      exact (le_max_right (dist q.1 q₀.1) (dist q.2 q₀.2)).trans_lt hdist
    let a : ℝ := q.1 - t + q.2
    let b : ℝ := q.1 + t - q.2
    let a₀ : ℝ := q₀.1 - t + q₀.2
    let b₀ : ℝ := q₀.1 + t - q₀.2
    have ha_mem : a ∈ Set.Icc R₀ (2 * t + R) :=
      ⟨by linarith [hq.1.1, hq.2.1], by linarith [hq.1.2, hq.2.2]⟩
    have hb_mem : b ∈ Set.Icc R₀ (2 * t + R) :=
      ⟨by linarith [hq.1.1, hq.2.1, hq.2.2], by linarith [hq.1.2, hq.2.1]⟩
    have ha₀_mem : a₀ ∈ Set.Icc R₀ (2 * t + R) :=
      ⟨by linarith [hq₀.1.1, hq₀.2.1], by linarith [hq₀.1.2, hq₀.2.2]⟩
    have hb₀_mem : b₀ ∈ Set.Icc R₀ (2 * t + R) :=
      ⟨by linarith [hq₀.1.1, hq₀.2.1, hq₀.2.2], by linarith [hq₀.1.2, hq₀.2.1]⟩
    have hg_slice : ∀ s ∈ Set.Icc 0 t, ∀ u v : ℝ,
        u ∈ Set.Icc R₀ (2 * t + R) → v ∈ Set.Icc R₀ (2 * t + R) →
        IntervalIntegrable (fun y ↦ g y s) volume u v := by
      intro s hs u v hu_m hv_m
      have hc : ContinuousOn (fun y ↦ g y s) (Set.Icc R₀ (2 * t + R)) :=
        hg_B.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, hs⟩
      exact (hc.mono (Set.uIcc_subset_Icc hu_m hv_m)).intervalIntegrable
    have hsplit : φ q = (∫ y in a..a₀, g y q.2) + (∫ y in a₀..b₀, g y q.2) +
        (∫ y in b₀..b, g y q.2) := by
      change ∫ y in a..b, g y q.2 = _
      rw [intervalIntegral.integral_add_adjacent_intervals
            (hg_slice q.2 hq.2 a a₀ ha_mem ha₀_mem) (hg_slice q.2 hq.2 a₀ b₀ ha₀_mem hb₀_mem),
          intervalIntegral.integral_add_adjacent_intervals
            (hg_slice q.2 hq.2 a b₀ ha_mem hb₀_mem) (hg_slice q.2 hq.2 b₀ b hb₀_mem hb_mem)]
    have hdiff_eq : φ q - φ q₀ = (∫ y in a..a₀, g y q.2) +
        (∫ y in a₀..b₀, (g y q.2 - g y q₀.2)) + (∫ y in b₀..b, g y q.2) := by
      dsimp [φ] at hsplit ⊢
      rw [hsplit, intervalIntegral.integral_sub
        (hg_slice q.2 hq.2 a₀ b₀ ha₀_mem hb₀_mem) (hg_slice q₀.2 hq₀.2 a₀ b₀ ha₀_mem hb₀_mem)]
      ring
    have hbnd_g : ∀ y ∈ Set.Icc R₀ (2 * t + R), ‖g y q.2‖ ≤ M := fun y hy ↦
      (hM₀ (y, q.2) ⟨hy, hq.2⟩).trans (le_max_left M₀ 1)
    have ha_diff : |a₀ - a| ≤ ε / (3 * M) := by
      have : a₀ - a = (q₀.1 - q.1) + (q₀.2 - q.2) := by dsimp [a, a₀]; ring
      rw [this]
      calc |(q₀.1 - q.1) + (q₀.2 - q.2)|
          ≤ |q₀.1 - q.1| + |q₀.2 - q.2| := abs_add_le _ _
        _ = |q.1 - q₀.1| + |q.2 - q₀.2| := by rw [abs_sub_comm q₀.1, abs_sub_comm q₀.2]
        _ ≤ ε / (6 * M) + ε / (6 * M) :=
            add_le_add (hdist1.le.trans (min_le_right _ _)) (hdist2.le.trans (min_le_right _ _))
        _ = ε / (3 * M) := by field_simp [hM_pos.ne']; ring
    have hb_diff : |b - b₀| ≤ ε / (3 * M) := by
      have : b - b₀ = (q.1 - q₀.1) - (q.2 - q₀.2) := by dsimp [b, b₀]; ring
      rw [this]
      calc |(q.1 - q₀.1) - (q.2 - q₀.2)|
          ≤ |q.1 - q₀.1| + |q.2 - q₀.2| := abs_sub _ _
        _ ≤ ε / (6 * M) + ε / (6 * M) :=
            add_le_add (hdist1.le.trans (min_le_right _ _)) (hdist2.le.trans (min_le_right _ _))
        _ = ε / (3 * M) := by field_simp [hM_pos.ne']; ring
    have ht1 : ‖∫ y in a..a₀, g y q.2‖ ≤ ε / 3 := by
      calc ‖∫ y in a..a₀, g y q.2‖
          ≤ M * |a₀ - a| := intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
            hbnd_g y (Set.uIcc_subset_Icc ha_mem ha₀_mem (Set.uIoc_subset_uIcc hy))
        _ ≤ M * (ε / (3 * M)) := mul_le_mul_of_nonneg_left ha_diff hM_pos.le
        _ = ε / 3 := by field_simp [hM_pos.ne']
    have ht3 : ‖∫ y in b₀..b, g y q.2‖ ≤ ε / 3 := by
      calc ‖∫ y in b₀..b, g y q.2‖
          ≤ M * |b - b₀| := intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
            hbnd_g y (Set.uIcc_subset_Icc hb₀_mem hb_mem (Set.uIoc_subset_uIcc hy))
        _ ≤ M * (ε / (3 * M)) := mul_le_mul_of_nonneg_left hb_diff hM_pos.le
        _ = ε / 3 := by field_simp [hM_pos.ne']
    have ht2 : ‖∫ y in a₀..b₀, (g y q.2 - g y q₀.2)‖ < ε / 3 := by
      have hab₀ : a₀ ≤ b₀ := by dsimp [a₀, b₀]; linarith [hq₀.2.2]
      have hnorm2 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a₀) (b := b₀) (f := fun y ↦ g y q.2 - g y q₀.2)
        (C := ε / (3 * (2 * t + R - R₀ + 1))) fun y hy ↦ by
          have hy_mem : y ∈ Set.Icc R₀ (2 * t + R) :=
            Set.uIcc_subset_Icc ha₀_mem hb₀_mem (Set.uIoc_subset_uIcc hy)
          have hd : dist (y, q.2) (y, q₀.2) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
            exact hdist2.trans_le (min_le_left _ _)
          exact (hunif_ball (y, q.2) ⟨hy_mem, hq.2⟩ (y, q₀.2) ⟨hy_mem, hq₀.2⟩ hd).le
      rw [abs_of_nonneg (sub_nonneg.mpr hab₀)] at hnorm2
      have hlen_le : b₀ - a₀ < 2 * t + R - R₀ + 1 := by
        linarith [hb₀_mem.2, ha₀_mem.1]
      calc ‖∫ y in a₀..b₀, (g y q.2 - g y q₀.2)‖
          ≤ (ε / (3 * (2 * t + R - R₀ + 1))) * (b₀ - a₀) := hnorm2
        _ < (ε / (3 * (2 * t + R - R₀ + 1))) * (2 * t + R - R₀ + 1) :=
            mul_lt_mul_of_pos_left hlen_le (by positivity)
        _ = ε / 3 := by field_simp [hlen_pos.ne']
    rw [Real.dist_eq, ← Real.norm_eq_abs, hdiff_eq]
    calc ‖(∫ y in a..a₀, g y q.2) + (∫ y in a₀..b₀, (g y q.2 - g y q₀.2)) +
          (∫ y in b₀..b, g y q.2)‖
        ≤ ‖(∫ y in a..a₀, g y q.2) + (∫ y in a₀..b₀, (g y q.2 - g y q₀.2))‖ +
            ‖∫ y in b₀..b, g y q.2‖ := norm_add_le _ _
      _ ≤ ‖∫ y in a..a₀, g y q.2‖ + ‖∫ y in a₀..b₀, (g y q.2 - g y q₀.2)‖ +
            ‖∫ y in b₀..b, g y q.2‖ := by
          linarith [norm_add_le (∫ y in a..a₀, g y q.2) (∫ y in a₀..b₀, (g y q.2 - g y q₀.2))]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hswap_xs : rammahaNonlinearIntegral R₀ R p u t =
      ∫ s in (0 : ℝ)..t, ∫ x in (t + R₀)..(t + R),
        ∫ y in (x - t + s)..(x + t - s), g y s := by
    rw [rammahaNonlinearIntegral_apply,
      intervalIntegral.integral_of_le (by linarith : t + R₀ ≤ t + R),
      intervalIntegral.integral_of_le ht_pos.le]
    simp_rw [intervalIntegral.integral_of_le ht_pos.le,
      intervalIntegral.integral_of_le (by linarith : t + R₀ ≤ t + R)]
    have hint_prod : Integrable φ ((volume.restrict I_x).prod (volume.restrict I_s)) := by
      rw [Measure.prod_restrict]
      exact (hφ_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint_prod
  rw [hswap_xs, ← intervalIntegral.integral_const_mul]
  have hs_lhs_cont : ContinuousOn
      (fun s ↦ (1 / t) * ((t - s) * ∫ y in (s + R₀)..(s + R), (y - s - R₀) * g y s))
      (Set.Icc 0 t) := by
    refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul ?_)
    exact continuousOn_rammahaFunctionalSecondDeriv (R₀ := R₀) (R := R)
      (u := fun y s ↦ (y - s - R₀) * g y s) ht_pos
      (((continuous_fst.sub continuous_snd).sub continuous_const).continuousOn.mul
        (hg_cont.mono fun _ h ↦
          mem_slab.mpr ⟨(mem_slab.mp h).1, (mem_slab.mp h).2.trans htT⟩))
  have hs_rhs_cont : ContinuousOn
      (fun s ↦ ∫ x in (t + R₀)..(t + R), φ (x, s)) (Set.Icc 0 t) := by
    intro s₀ hs₀
    have hunif := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hφ_cont)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hlen1 : 0 < R - R₀ + 1 := by linarith
    obtain ⟨δ, hδ, hunif_ball⟩ := hunif (ε / (R - R₀ + 1)) (div_pos hε hlen1)
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hi1 : IntervalIntegrable (fun x ↦ φ (x, s)) volume (t + R₀) (t + R) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      exact (hφ_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hs⟩).integrableOn_Icc
    have hi2 : IntervalIntegrable (fun x ↦ φ (x, s₀)) volume (t + R₀) (t + R) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      exact (hφ_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hs₀⟩).integrableOn_Icc
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t + R₀) (b := t + R)
      (f := fun x ↦ φ (x, s) - φ (x, s₀)) (C := ε / (R - R₀ + 1)) fun x hx ↦ by
        rw [uIoc_of_le (by linarith)] at hx
        have hd : dist (x, s) (x, s₀) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact hdist
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hunif_ball (x, s) ⟨Ioc_subset_Icc_self hx, hs⟩
          (x, s₀) ⟨Ioc_subset_Icc_self hx, hs₀⟩ hd).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t + R - (t + R₀))] at hnorm
    have heq_len : t + R - (t + R₀) = R - R₀ := by ring
    rw [heq_len] at hnorm
    calc |∫ x in (t + R₀)..(t + R), (φ (x, s) - φ (x, s₀))|
        ≤ (ε / (R - R₀ + 1)) * (R - R₀) := hnorm
      _ < (ε / (R - R₀ + 1)) * (R - R₀ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε hlen1)
      _ = ε := by field_simp [hlen1.ne']
  refine intervalIntegral.integral_mono_on ht_pos.le
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le).mpr hs_lhs_cont.integrableOn_Icc)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le).mpr hs_rhs_cont.integrableOn_Icc)
    fun s hs ↦ ?_
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
  have hg_s_cont : Continuous (fun y ↦ g y s) := continuousOn_univ.mp
    (hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ mem_slab.mpr hsT)
  let I_y_big : Set ℝ := Set.Ioc (s + R₀) (2 * t - s + R)
  let K_xy : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 - t + s < q.2 ∧ q.2 < q.1 + t - s}
  have hK_meas : MeasurableSet K_xy :=
    (isOpen_lt ((continuous_fst.sub continuous_const).add continuous_const)
        continuous_snd).measurableSet.inter
      (isOpen_lt continuous_snd
        ((continuous_fst.add continuous_const).sub continuous_const)).measurableSet
  have hinner_eq : ∀ x ∈ I_x,
      ∫ y in (x - t + s)..(x + t - s), g y s =
        ∫ y in I_y_big, K_xy.indicator (fun q ↦ g q.2 s) (x, y) := by
    intro x hx
    rw [intervalIntegral.integral_of_le (by linarith [hs.2] : x - t + s ≤ x + t - s),
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1
    ext y
    simp only [Set.indicator_apply, Set.mem_Ioo, Set.mem_Ioc, Set.mem_ofPred_eq, K_xy]
    by_cases hy_in : x - t + s < y ∧ y < x + t - s
    · have hy_big : s + R₀ < y ∧ y ≤ 2 * t - s + R :=
        ⟨by linarith [hx.1, hy_in.1], by linarith [hx.2, hy_in.2]⟩
      simp [hy_in, hy_big]
    · simp [hy_in]
  have h_fubini_xy :
      ∫ x in (t + R₀)..(t + R), ∫ y in (x - t + s)..(x + t - s), g y s =
        ∫ y in I_y_big, ∫ x in I_x, K_xy.indicator (fun q ↦ g q.2 s) (x, y) := by
    rw [intervalIntegral.integral_of_le (by linarith : t + R₀ ≤ t + R),
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner_eq]
    have hint_xy : Integrable (K_xy.indicator (fun q : ℝ × ℝ ↦ g q.2 s))
        ((volume.restrict I_x).prod (volume.restrict I_y_big)) := by
      rw [Measure.prod_restrict]
      have hcomp : IsCompact (Set.Icc (t + R₀) (t + R) ×ˢ Set.Icc (s + R₀) (2 * t - s + R)) :=
        isCompact_Icc.prod isCompact_Icc
      have hint_base : IntegrableOn (fun q : ℝ × ℝ ↦ g q.2 s) (I_x ×ˢ I_y_big) :=
        ((hg_s_cont.comp continuous_snd).continuousOn.integrableOn_compact hcomp).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      exact hint_base.indicator hK_meas
    exact MeasureTheory.integral_integral_swap hint_xy
  rw [h_fubini_xy]
  have hsub_y : Set.Ioc (s + R₀) (s + R) ⊆ I_y_big := fun y hy ↦ ⟨hy.1, by linarith [hy.2, hs.2]⟩
  have hint_outer_y : IntegrableOn
      (fun y ↦ ∫ x in I_x, K_xy.indicator (fun q ↦ g q.2 s) (x, y)) I_y_big := by
    have hcomp : IsCompact (Set.Icc (t + R₀) (t + R) ×ˢ Set.Icc (s + R₀) (2 * t - s + R)) :=
      isCompact_Icc.prod isCompact_Icc
    have hint_base : IntegrableOn (fun q : ℝ × ℝ ↦ g q.2 s) (I_x ×ˢ I_y_big) :=
      ((hg_s_cont.comp continuous_snd).continuousOn.integrableOn_compact hcomp).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    dsimp only [IntegrableOn] at hint_base
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_base
    exact (hint_base.indicator hK_meas).integral_prod_right
  have h_restrict_y :
      ∫ y in Set.Ioc (s + R₀) (s + R), ∫ x in I_x, K_xy.indicator (fun q ↦ g q.2 s) (x, y) ≤
        ∫ y in I_y_big, ∫ x in I_x, K_xy.indicator (fun q ↦ g q.2 s) (x, y) :=
    MeasureTheory.setIntegral_mono_set hint_outer_y
      (Filter.Eventually.of_forall fun y ↦ MeasureTheory.integral_nonneg fun x ↦
        Set.indicator_nonneg (fun _ _ ↦ hg_nn _ _) _)
      (Filter.Eventually.of_forall hsub_y)
  refine le_trans ?_ h_restrict_y
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by linarith : s + R₀ ≤ s + R),
    ← MeasureTheory.integral_const_mul]
  have hlhs_y_cont : Continuous fun y ↦ (1 / t) * ((t - s) * ((y - s - R₀) * g y s)) :=
    continuous_const.mul (continuous_const.mul
      (((continuous_id.sub continuous_const).sub continuous_const).mul hg_s_cont))
  refine MeasureTheory.setIntegral_mono_on hlhs_y_cont.integrableOn_Ioc
    (hint_outer_y.mono_set hsub_y) measurableSet_Ioc fun y hy ↦ ?_
  let a : ℝ := max (t + R₀) (y - t + s)
  let b : ℝ := min (t + R) (y + t - s)
  have hab : a ≤ b := by
    dsimp [a, b]
    exact max_le (le_min (by linarith) (by linarith [hy.1]))
      (le_min (by linarith [hy.2, hs.2]) (by linarith [hs.2]))
  have h_x_eq : ∫ x in I_x, K_xy.indicator (fun q ↦ g q.2 s) (x, y) =
      ∫ _ in Set.Ioc a b, g y s := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo]
    congr 1
    ext x
    simp only [Set.indicator_apply, Set.mem_Ioo, Set.mem_ofPred_eq, K_xy, a, b]
    by_cases h1 : t + R₀ < x ∧ x < t + R
    · by_cases h2 : x - t + s < y ∧ y < x + t - s
      · have hx_in : max (t + R₀) (y - t + s) < x ∧ x < min (t + R) (y + t - s) :=
          ⟨max_lt h1.1 (by linarith [h2.2]), lt_min h1.2 (by linarith [h2.1])⟩
        simp only [h1, h2, hx_in, and_self, ↓reduceIte]
      · have hx_out : ¬ (max (t + R₀) (y - t + s) < x ∧ x < min (t + R) (y + t - s)) := by
          rintro ⟨ha, hb⟩
          exact h2 ⟨by linarith [hb.trans_le (min_le_right _ _)],
            by linarith [(le_max_right _ _).trans_lt ha]⟩
        simp only [h1, h2, hx_out, and_self, ↓reduceIte]
    · have hx_out : ¬ (max (t + R₀) (y - t + s) < x ∧ x < min (t + R) (y + t - s)) := by
        rintro ⟨ha, hb⟩
        exact h1 ⟨(le_max_left _ _).trans_lt ha, hb.trans_le (min_le_left _ _)⟩
      simp only [h1, hx_out, ↓reduceIte]
  rw [h_x_eq, MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
  have hw := rammaha_cone_width_ge hR ht hs (Ioc_subset_Icc_self hy)
  have hmul_eq : (1 / t) * ((t - s) * ((y - s - R₀) * g y s)) =
      (((t - s) / t) * (y - s - R₀)) * g y s := by ring
  rw [hmul_eq]
  exact mul_le_mul_of_nonneg_right hw (hg_nn y s)

/-- Lower bound on $H''(t)$ for $t \ge R_1 := (R - R_0) / 2$ (eq. 4.6):
$\frac{1}{2 t} \int_0^t (t - s) \int_{s + R_0}^{s + R} (y - s - R_0) |u_x(y, s)|^p\,
\mathrm{d}y\,\mathrm{d}s \le H''(t)$. -/
theorem rammahaFunctionalSecondDeriv_ge_weighted {f g : ℝ → ℝ} {p ε T R₀ R t : ℝ}
    {u : ℝ → ℝ → ℝ} (hp : 1 < p) (hT : 0 < T) (hε : 0 ≤ ε) (hR : R₀ < R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hu : IsClassicalSolution f g p ε T u)
    (ht : rammahaMidpoint R₀ R ≤ t) (htT : t ≤ T) :
    (1 / (2 * t)) * ∫ s in (0 : ℝ)..t, (t - s) *
        ∫ y in (s + R₀)..(s + R), (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p ≤
      rammahaFunctionalSecondDeriv R₀ R u t := by
  have hR1 : 0 < rammahaMidpoint R₀ R := by rw [rammahaMidpoint_apply]; linarith
  have ht_pos : 0 < t := hR1.trans_le ht
  have ht_mem : t ∈ Set.Icc 0 T := ⟨ht_pos.le, htT⟩
  have heq := rammahaFunctionalSecondDeriv_eq (R₀ := R₀) (R := R) hp hT hf hg hu ht_mem
  have h0_nn : 0 ≤ ε * ∫ x in (t + R₀)..(t + R), freeWave f g x t := by
    refine mul_nonneg hε (intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ ?_)
    rw [freeWave_apply]
    have hg_int : 0 ≤ ∫ y in (x - t)..(x + t), g y :=
      intervalIntegral.integral_nonneg (by linarith [ht_pos]) fun y _ ↦ hg_nn y
    linarith [hf_nn (x + t), hf_nn (x - t)]
  have hF := rammahaNonlinearIntegral_ge_weighted hp hT hR hu.contDiffOn ht htT
  have hmul : (1 / 2 : ℝ) * ((1 / t) * ∫ s in (0 : ℝ)..t, (t - s) *
      ∫ y in (s + R₀)..(s + R), (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p) =
      (1 / (2 * t)) * ∫ s in (0 : ℝ)..t, (t - s) *
        ∫ y in (s + R₀)..(s + R), (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p := by ring
  linarith [mul_le_mul_of_nonneg_left hF (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma rammahaWeightIntegral_eq (R₀ R t : ℝ) :
    ∫ s in (0 : ℝ)..t, (t - s) * ∫ y in (s + R₀)..(s + R), (y - s - R₀) =
      t ^ 2 * rammahaMidpoint R₀ R ^ 2 := by
  have h_id_int : ∀ a b : ℝ, ∫ z in a..b, z = (b ^ 2 - a ^ 2) / 2 := fun a b ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z : ℝ ↦ z ^ 2 / 2)
      (fun z _ ↦ by
        have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (z + z) z := by
          have hm : HasDerivAt (fun x : ℝ ↦ x * x) (1 * z + z * 1) z :=
            (hasDerivAt_id z).mul (hasDerivAt_id z)
          simpa [sq, one_mul, mul_one] using hm
        exact (hsq.div_const (2 : ℝ)).congr_deriv (by dsimp [id]; ring))
      (continuous_id.intervalIntegrable a b)
    simpa only [id] using hftc.trans (by ring)
  have h_inner : ∀ s : ℝ,
      ∫ y in (s + R₀)..(s + R), (y - s - R₀) = 2 * rammahaMidpoint R₀ R ^ 2 := by
    intro s
    have hshift : ∫ y in (s + R₀)..(s + R), (y - s - R₀) = ∫ z in (0 : ℝ)..(R - R₀), z := by
      have h1 := intervalIntegral.integral_comp_sub_right (a := s + R₀) (b := s + R) id (s + R₀)
      have ha : s + R₀ - (s + R₀) = 0 := by ring
      have hb : s + R - (s + R₀) = R - R₀ := by ring
      rw [ha, hb] at h1
      simpa [sub_sub] using h1
    rw [hshift, h_id_int, rammahaMidpoint_apply]
    ring
  simp_rw [h_inner]
  have h_outer : ∫ s in (0 : ℝ)..t, (t - s) = (1 / 2 : ℝ) * t ^ 2 := by
    have hsub : ∫ s in (0 : ℝ)..t, (t - s) = (∫ _ in (0 : ℝ)..t, t) - ∫ s in (0 : ℝ)..t, s := by
      simpa only [id] using intervalIntegral.integral_sub
        ((continuous_const (X := ℝ) (y := t)).intervalIntegrable (μ := volume) (0 : ℝ) t)
        (continuous_id.intervalIntegrable (μ := volume) (0 : ℝ) t)
    rw [hsub, intervalIntegral.integral_const, smul_eq_mul, sub_zero, h_id_int]
    ring
  rw [intervalIntegral.integral_mul_const, h_outer, mul_assoc]
  ring

private lemma rammahaFunctional_eq_neg_deriv {f g : ℝ → ℝ} {p ε T R₀ R t : ℝ}
    {u : ℝ → ℝ → ℝ} (hp : 1 < p) (hT : 0 < T) (hR₀ : 0 ≤ R₀) (hR : R₀ ≤ R)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (hu : IsClassicalSolution f g p ε T u) (ht : t ∈ Set.Icc 0 T) :
    rammahaFunctional R₀ R u t =
      -∫ s in (0 : ℝ)..t, (t - s) *
        ∫ y in (s + R₀)..(s + R), (y - s - R₀) * deriv (fun z ↦ u z s) y := by
  rw [rammahaFunctional_apply, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have h_ibp : ∫ y in (s + R₀)..(s + R), u y s =
      -∫ y in (s + R₀)..(s + R), (y - s - R₀) * deriv (fun z ↦ u z s) y := by
    let Φ : ℝ → ℝ := fun y ↦ (y - s - R₀) * u y s
    let Φ' : ℝ → ℝ := fun y ↦ u y s + (y - s - R₀) * deriv (fun z ↦ u z s) y
    have hΦ_deriv : ∀ y ∈ uIcc (s + R₀) (s + R), HasDerivAt Φ (Φ' y) y := by
      intro y _
      have hd1 : HasDerivAt (fun z ↦ z - s - R₀) 1 y := by
        simpa using ((hasDerivAt_id y).sub_const s).sub_const R₀
      have hd2 : HasDerivAt (fun z ↦ u z s) (deriv (fun z ↦ u z s) y) y :=
        hasDerivAt_space_of_contDiffOn_one_slab (hu.contDiffOn.of_le one_le_two) hsT
      exact (hd1.mul hd2).congr_deriv (by dsimp [Φ']; ring)
    have hΦ'_cont : Continuous Φ' := by
      have hu_s : Continuous (fun y ↦ u y s) := continuousOn_univ.mp
        ((hu.contDiffOn.of_le one_le_two).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ mem_slab.mpr hsT)
      have hux_s : Continuous (fun y ↦ deriv (fun z ↦ u z s) y) := continuousOn_univ.mp
        ((continuousOn_deriv_space_of_contDiffOn_one_slab hT (hu.contDiffOn.of_le one_le_two)).comp
          (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ mem_slab.mpr hsT)
      exact hu_s.add (((continuous_id.sub continuous_const).sub continuous_const).mul hux_s)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv
      (hΦ'_cont.intervalIntegrable _ _)
    have hΦ_a : Φ (s + R₀) = 0 := by dsimp [Φ]; ring
    have hΦ_b : Φ (s + R) = 0 := by
      dsimp [Φ]
      rw [hu.eq_zero_at_cone_boundary hp hT hf_supp hg_supp hsT (hR₀.trans hR), mul_zero]
    have hu_s : Continuous (fun y ↦ u y s) := continuousOn_univ.mp
      ((hu.contDiffOn.of_le one_le_two).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ mem_slab.mpr hsT)
    have hux_s : Continuous (fun y ↦ (y - s - R₀) * deriv (fun z ↦ u z s) y) :=
      ((continuous_id.sub continuous_const).sub continuous_const).mul
        (continuousOn_univ.mp
          ((continuousOn_deriv_space_of_contDiffOn_one_slab hT
              (hu.contDiffOn.of_le one_le_two)).comp
            (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ mem_slab.mpr hsT))
    have hadd := intervalIntegral.integral_add
      (hu_s.intervalIntegrable (μ := volume) (s + R₀) (s + R))
      (hux_s.intervalIntegrable (μ := volume) (s + R₀) (s + R))
    dsimp [Φ'] at hftc
    rw [hΦ_b, hΦ_a, sub_zero, hadd] at hftc
    linarith
  rw [h_ibp]
  ring

/-- **Kato–Rammaha differential inequality for $H(t)$ (eq. 4.9)**: for $p > 1$, $0 < R_0 < R$,
and $t \in [R_1, T]$ ($R_1 := (R - R_0) / 2$),
$\frac{1}{2} R_1^{-2(p - 1)} t^{1 - 2p} |H(t)|^p \le H''(t)$. -/
theorem rammahaFunctionalSecondDeriv_ge_rpow {f g : ℝ → ℝ} {p ε T R₀ R t : ℝ}
    {u : ℝ → ℝ → ℝ} (hp : 1 < p) (hT : 0 < T) (hε : 0 ≤ ε)
    (hR₀ : 0 < R₀) (hR : R₀ < R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (hu : IsClassicalSolution f g p ε T u)
    (ht : rammahaMidpoint R₀ R ≤ t) (htT : t ≤ T) :
    (1 / 2 : ℝ) * rammahaMidpoint R₀ R ^ (-2 * (p - 1)) * t ^ (1 - 2 * p) *
        |rammahaFunctional R₀ R u t| ^ p ≤
      rammahaFunctionalSecondDeriv R₀ R u t := by
  set R₁ := rammahaMidpoint R₀ R
  have hR₁ : 0 < R₁ := by dsimp [R₁]; linarith
  have ht_pos : 0 < t := hR₁.trans_le ht
  have ht_mem : t ∈ Set.Icc 0 T := ⟨ht_pos.le, htT⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp
  let J : ℝ := ∫ s in (0 : ℝ)..t, (t - s) *
    ∫ y in (s + R₀)..(s + R), (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p
  let A : ℝ := ∫ s in (0 : ℝ)..t, (t - s) *
    ∫ y in (s + R₀)..(s + R), (y - s - R₀) * |deriv (fun z ↦ u z s) y|
  let I : ℝ := ∫ s in (0 : ℝ)..t, (t - s) *
    ∫ y in (s + R₀)..(s + R), (y - s - R₀)
  have hI_eq : I = t ^ 2 * R₁ ^ 2 := rammahaWeightIntegral_eq R₀ R t
  have hI_pos : 0 < I := by rw [hI_eq]; positivity
  have hux_cont : ContinuousOn (Function.uncurry fun y s ↦ deriv (fun z ↦ u z s) y) (slab T) :=
    continuousOn_deriv_space_of_contDiffOn_one_slab hT (hu.contDiffOn.of_le one_le_two)
  have hJ_nn : 0 ≤ J := by
    dsimp [J]
    refine intervalIntegral.integral_nonneg ht_pos.le fun s hs ↦ ?_
    refine mul_nonneg (by linarith [hs.2])
      (intervalIntegral.integral_nonneg (by linarith) fun y hy ↦ ?_)
    exact mul_nonneg (by linarith [hy.1]) (Real.rpow_nonneg (abs_nonneg _) p)
  have hA_nn : 0 ≤ A := by
    dsimp [A]
    refine intervalIntegral.integral_nonneg ht_pos.le fun s hs ↦ ?_
    refine mul_nonneg (by linarith [hs.2])
      (intervalIntegral.integral_nonneg (by linarith) fun y hy ↦ ?_)
    exact mul_nonneg (by linarith [hy.1]) (abs_nonneg _)
  have hH_le_A : |rammahaFunctional R₀ R u t| ≤ A := by
    rw [rammahaFunctional_eq_neg_deriv hp hT hR₀.le hR.le hf_supp hg_supp hu ht_mem, abs_neg]
    dsimp [A]
    refine (intervalIntegral.abs_integral_le_integral_abs ht_pos.le).trans ?_
    have hint1 : IntervalIntegrable
        (fun s ↦ |(t - s) * ∫ y in (s + R₀)..(s + R), (y - s - R₀) * deriv (fun z ↦ u z s) y|)
        volume 0 t := by
      have hc := continuousOn_rammahaFunctionalSecondDeriv (R₀ := R₀) (R := R)
        (u := fun y s ↦ (y - s - R₀) * deriv (fun z ↦ u z s) y) ht_pos
        (((continuous_fst.sub continuous_snd).sub continuous_const).continuousOn.mul
          (hux_cont.mono fun _ h ↦
            mem_slab.mpr ⟨(mem_slab.mp h).1, (mem_slab.mp h).2.trans htT⟩))
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le]
      exact ((continuousOn_const.sub continuousOn_id).mul hc).norm.integrableOn_Icc
    have hint2 : IntervalIntegrable
        (fun s ↦ (t - s) * ∫ y in (s + R₀)..(s + R), (y - s - R₀) * |deriv (fun z ↦ u z s) y|)
        volume 0 t := by
      have hc := continuousOn_rammahaFunctionalSecondDeriv (R₀ := R₀) (R := R)
        (u := fun y s ↦ (y - s - R₀) * |deriv (fun z ↦ u z s) y|) ht_pos
        (((continuous_fst.sub continuous_snd).sub continuous_const).continuousOn.mul
          (continuous_abs.comp_continuousOn
            (hux_cont.mono fun _ h ↦
              mem_slab.mpr ⟨(mem_slab.mp h).1, (mem_slab.mp h).2.trans htT⟩)))
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le]
      exact ((continuousOn_const.sub continuousOn_id).mul hc).integrableOn_Icc
    refine intervalIntegral.integral_mono_on ht_pos.le hint1 hint2 fun s hs ↦ ?_
    rw [abs_mul, abs_of_nonneg (by linarith [hs.2] : 0 ≤ t - s)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [hs.2])
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith : s + R₀ ≤ s + R)).trans ?_
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
    have hux_s : Continuous (fun y ↦ deriv (fun z ↦ u z s) y) := continuousOn_univ.mp
      (hux_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ ↦ mem_slab.mpr hsT)
    have h1 : IntervalIntegrable
        (fun y ↦ |(y - s - R₀) * deriv (fun z ↦ u z s) y|) volume (s + R₀) (s + R) :=
      (((continuous_id.sub continuous_const).sub continuous_const).mul
        hux_s).norm.intervalIntegrable _ _
    have h2 : IntervalIntegrable
        (fun y ↦ (y - s - R₀) * |deriv (fun z ↦ u z s) y|) volume (s + R₀) (s + R) :=
      (((continuous_id.sub continuous_const).sub continuous_const).mul
        hux_s.norm).intervalIntegrable _ _
    refine intervalIntegral.integral_mono_on (by linarith) h1 h2 fun y hy ↦ ?_
    rw [abs_mul, abs_of_nonneg (by linarith [hy.1])]
  have hHolder : A ^ p ≤ J * I ^ (p - 1) := by
    rcases hJ_nn.eq_or_lt with hJ0 | hJ_pos
    · have hA_eq0 : A = 0 := by
        have hc_J : ContinuousOn
            (fun s ↦ (t - s) *
              ∫ y in (s + R₀)..(s + R), (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p)
            (Set.Icc 0 t) :=
          (continuousOn_const.sub continuousOn_id).mul
            (continuousOn_rammahaFunctionalSecondDeriv (R₀ := R₀) (R := R)
              (u := fun y s ↦ (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p) ht_pos
              (((continuous_fst.sub continuous_snd).sub continuous_const).continuousOn.mul
                ((Real.continuous_rpow_const hp0.le).comp_continuousOn
                  (continuous_abs.comp_continuousOn
                    (hux_cont.mono fun _ h ↦
                      mem_slab.mpr ⟨(mem_slab.mp h).1, (mem_slab.mp h).2.trans htT⟩)))))
        have hs_zero := eq_zero_on_Icc_of_integral_eq_zero ht_pos hc_J
          (fun s hs ↦ mul_nonneg (by linarith [hs.2])
            (intervalIntegral.integral_nonneg (by linarith) fun y hy ↦
              mul_nonneg (by linarith [hy.1]) (Real.rpow_nonneg (abs_nonneg _) p)))
          hJ0.symm
        dsimp [A]
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
          intervalIntegral.integral_zero]
        rw [Set.uIcc_of_le ht_pos.le] at hs
        rcases eq_or_ne s t with rfl | hst
        · simp
        · have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
          have hts_pos : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
          have hint_y0 :
              ∫ y in (s + R₀)..(s + R), (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p = 0 :=
            (mul_eq_zero.mp (hs_zero s hs)).resolve_left hts_pos.ne'
          have hux_s : Continuous (fun y ↦ deriv (fun z ↦ u z s) y) := continuousOn_univ.mp
            (hux_cont.comp (continuous_id.prodMk continuous_const).continuousOn
              fun _ _ ↦ mem_slab.mpr hsT)
          have hc_y : Continuous (fun y ↦ (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p) :=
            ((continuous_id.sub continuous_const).sub continuous_const).mul
              ((Real.continuous_rpow_const hp0.le).comp hux_s.norm)
          have hy_zero := eq_zero_on_Icc_of_integral_eq_zero (by linarith : s + R₀ < s + R)
            hc_y.continuousOn
            (fun y hy ↦ mul_nonneg (by linarith [hy.1]) (Real.rpow_nonneg (abs_nonneg _) p))
            hint_y0
          have hint_A0 :
              ∫ y in (s + R₀)..(s + R), (y - s - R₀) * |deriv (fun z ↦ u z s) y| = 0 := by
            rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ ?_,
              intervalIntegral.integral_zero]
            rw [Set.uIcc_of_le (by linarith)] at hy
            have hy_prod := hy_zero y hy
            rcases mul_eq_zero.mp hy_prod with hlin | hpow0
            · rw [hlin, zero_mul]
            · have habs0 : |deriv (fun z ↦ u z s) y| = 0 :=
                (Real.rpow_eq_zero (abs_nonneg _) hp0.ne').mp hpow0
              rw [habs0, mul_zero]
          rw [hint_A0, mul_zero]
      rw [hA_eq0, ← hJ0, Real.zero_rpow hp0.ne', zero_mul]
    · let w₁ : ℝ := 1 / p
      let w₂ : ℝ := 1 - 1 / p
      have hw₁ : 0 ≤ w₁ := by positivity
      have hw₂ : 0 ≤ w₂ := sub_nonneg.mpr (div_le_one_of_le₀ hp.le hp0.le)
      have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; ring
      let D : ℝ := J ^ w₁ * I ^ w₂
      have hD_pos : 0 < D :=
        mul_pos (Real.rpow_pos_of_pos hJ_pos _) (Real.rpow_pos_of_pos hI_pos _)
      have hA_le : A ≤ D := by
        have h_scaled : A ≤ (w₁ * (J / J) + w₂ * (I / I)) * D := by
          dsimp [A, J, I]
          have hc_A := continuousOn_rammahaFunctionalSecondDeriv (R₀ := R₀) (R := R)
            (u := fun y s ↦ (y - s - R₀) * |deriv (fun z ↦ u z s) y|) ht_pos
            (((continuous_fst.sub continuous_snd).sub continuous_const).continuousOn.mul
              (continuous_abs.comp_continuousOn
                (hux_cont.mono fun _ h ↦
                  mem_slab.mpr ⟨(mem_slab.mp h).1, (mem_slab.mp h).2.trans htT⟩)))
          have hc_J := continuousOn_rammahaFunctionalSecondDeriv (R₀ := R₀) (R := R)
            (u := fun y s ↦ (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p) ht_pos
            (((continuous_fst.sub continuous_snd).sub continuous_const).continuousOn.mul
              ((Real.continuous_rpow_const hp0.le).comp_continuousOn
                (continuous_abs.comp_continuousOn
                  (hux_cont.mono fun _ h ↦
                    mem_slab.mpr ⟨(mem_slab.mp h).1, (mem_slab.mp h).2.trans htT⟩))))
          have hc_I := continuousOn_rammahaFunctionalSecondDeriv (R₀ := R₀) (R := R)
            (u := fun y s ↦ y - s - R₀) ht_pos
            ((continuous_fst.sub continuous_snd).sub continuous_const).continuousOn
          have hi_A : IntervalIntegrable (fun s ↦ (t - s) * ∫ y in (s + R₀)..(s + R),
              (y - s - R₀) * |deriv (fun z ↦ u z s) y|) volume 0 t :=
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le).mpr
              ((continuousOn_const.sub continuousOn_id).mul hc_A).integrableOn_Icc)
          have hi_J : IntervalIntegrable (fun s ↦ (t - s) * ∫ y in (s + R₀)..(s + R),
              (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p) volume 0 t :=
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le).mpr
              ((continuousOn_const.sub continuousOn_id).mul hc_J).integrableOn_Icc)
          have hi_I : IntervalIntegrable (fun s ↦ (t - s) * ∫ y in (s + R₀)..(s + R),
              (y - s - R₀)) volume 0 t :=
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le).mpr
              ((continuousOn_const.sub continuousOn_id).mul hc_I).integrableOn_Icc)
          have h_rhs_eq : (w₁ * ((∫ s in (0 : ℝ)..t, (t - s) * ∫ y in (s + R₀)..(s + R),
                (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p) / J) +
              w₂ * ((∫ s in (0 : ℝ)..t, (t - s) * ∫ y in (s + R₀)..(s + R),
                (y - s - R₀)) / I)) * D =
              ∫ s in (0 : ℝ)..t, ((w₁ / J) * ((t - s) * ∫ y in (s + R₀)..(s + R),
                  (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p) +
                (w₂ / I) * ((t - s) * ∫ y in (s + R₀)..(s + R), (y - s - R₀))) * D := by
            rw [intervalIntegral.integral_mul_const,
              intervalIntegral.integral_add (hi_J.const_mul (w₁ / J)) (hi_I.const_mul (w₂ / I)),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
            ring
          rw [h_rhs_eq]
          refine intervalIntegral.integral_mono_on ht_pos.le hi_A
            (((hi_J.const_mul (w₁ / J)).add (hi_I.const_mul (w₂ / I))).mul_const D) fun s hs ↦ ?_
          have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans htT⟩
          have hux_s : Continuous (fun y ↦ deriv (fun z ↦ u z s) y) := continuousOn_univ.mp
            (hux_cont.comp (continuous_id.prodMk continuous_const).continuousOn
              fun _ _ ↦ mem_slab.mpr hsT)
          have hy_A : IntervalIntegrable (fun y ↦ (y - s - R₀) * |deriv (fun z ↦ u z s) y|)
              volume (s + R₀) (s + R) :=
            (((continuous_id.sub continuous_const).sub continuous_const).mul
              hux_s.norm).intervalIntegrable _ _
          have hy_J : IntervalIntegrable (fun y ↦ (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p)
              volume (s + R₀) (s + R) :=
            (((continuous_id.sub continuous_const).sub continuous_const).mul
              ((Real.continuous_rpow_const hp0.le).comp hux_s.norm)).intervalIntegrable _ _
          have hy_I : IntervalIntegrable (fun y ↦ y - s - R₀) volume (s + R₀) (s + R) :=
            ((continuous_id.sub continuous_const).sub continuous_const).intervalIntegrable _ _
          set J_s : ℝ := ∫ y in (s + R₀)..(s + R), (y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p
          set I_s : ℝ := ∫ y in (s + R₀)..(s + R), (y - s - R₀)
          have hstep_y : ∫ y in (s + R₀)..(s + R), (y - s - R₀) * |deriv (fun z ↦ u z s) y| ≤
              ((w₁ / J) * J_s + (w₂ / I) * I_s) * D := by
            have hy_rhs : ((w₁ / J) * J_s + (w₂ / I) * I_s) * D =
                ∫ y in (s + R₀)..(s + R),
                  ((w₁ / J) * ((y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p) +
                    (w₂ / I) * (y - s - R₀)) * D := by
              rw [intervalIntegral.integral_mul_const,
                intervalIntegral.integral_add (hy_J.const_mul _) (hy_I.const_mul _),
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
            rw [hy_rhs]
            refine intervalIntegral.integral_mono_on (by linarith) hy_A
              (((hy_J.const_mul (w₁ / J)).add (hy_I.const_mul (w₂ / I))).mul_const D) fun y hy ↦ ?_
            have hy_nn : 0 ≤ y - s - R₀ := by linarith [hy.1]
            let p₁ : ℝ := |deriv (fun z ↦ u z s) y| ^ p / J
            let p₂ : ℝ := 1 / I
            have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
              (div_nonneg (Real.rpow_nonneg (abs_nonneg _) p) hJ_pos.le)
              (div_nonneg zero_le_one hI_pos.le) hw_sum (p₁ := p₁) (p₂ := p₂)
            have hp₁_rpow : p₁ ^ w₁ = |deriv (fun z ↦ u z s) y| / J ^ w₁ := by
              dsimp [p₁, w₁]
              rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) p) hJ_pos.le,
                ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
            have hp₂_rpow : p₂ ^ w₂ = 1 / I ^ w₂ := by
              dsimp [p₂]
              rw [Real.div_rpow zero_le_one hI_pos.le, Real.one_rpow]
            rw [hp₁_rpow, hp₂_rpow] at hgm
            have hmul_den := mul_le_mul_of_nonneg_right hgm hD_pos.le
            have hlhs_simpl : (|deriv (fun z ↦ u z s) y| / J ^ w₁) * (1 / I ^ w₂) * D =
                |deriv (fun z ↦ u z s) y| := by
              dsimp [D]
              have h1 : J ^ w₁ ≠ 0 := (Real.rpow_pos_of_pos hJ_pos _).ne'
              have h2 : I ^ w₂ ≠ 0 := (Real.rpow_pos_of_pos hI_pos _).ne'
              field_simp [h1, h2]
            rw [hlhs_simpl] at hmul_den
            have h_all := mul_le_mul_of_nonneg_left hmul_den hy_nn
            dsimp [p₁, p₂] at h_all
            calc (y - s - R₀) * |deriv (fun z ↦ u z s) y|
                ≤ (y - s - R₀) *
                    ((w₁ * (|deriv (fun z ↦ u z s) y| ^ p / J) + w₂ * (1 / I)) * D) := h_all
              _ = ((w₁ / J) * ((y - s - R₀) * |deriv (fun z ↦ u z s) y| ^ p) +
                    (w₂ / I) * (y - s - R₀)) * D := by ring
          have hts_nn : 0 ≤ t - s := by linarith [hs.2]
          calc (t - s) * ∫ y in (s + R₀)..(s + R), (y - s - R₀) * |deriv (fun z ↦ u z s) y|
              ≤ (t - s) * (((w₁ / J) * J_s + (w₂ / I) * I_s) * D) :=
                mul_le_mul_of_nonneg_left hstep_y hts_nn
            _ = ((w₁ / J) * ((t - s) * J_s) + (w₂ / I) * ((t - s) * I_s)) * D := by ring
        rw [div_self hJ_pos.ne', div_self hI_pos.ne', mul_one, mul_one, hw_sum, one_mul] at h_scaled
        exact h_scaled
      calc A ^ p ≤ D ^ p := Real.rpow_le_rpow hA_nn hA_le hp0.le
        _ = (J ^ w₁) ^ p * (I ^ w₂) ^ p :=
            Real.mul_rpow (Real.rpow_nonneg hJ_pos.le _) (Real.rpow_nonneg hI_pos.le _)
        _ = J ^ (w₁ * p) * I ^ (w₂ * p) := by
            rw [← Real.rpow_mul hJ_pos.le, ← Real.rpow_mul hI_pos.le]
        _ = J * I ^ (p - 1) := by
            have hw1p : w₁ * p = 1 := by dsimp [w₁]; exact one_div_mul_cancel hp0.ne'
            have hw2p : w₂ * p = p - 1 := by
              dsimp [w₂]; rw [sub_mul, one_mul, one_div_mul_cancel hp0.ne']
            rw [hw1p, hw2p, Real.rpow_one]
  have h_weighted := rammahaFunctionalSecondDeriv_ge_weighted (R₀ := R₀) (R := R) hp hT hε
    hR hf hg hf_nn hg_nn hu ht htT
  have hpow_le : |rammahaFunctional R₀ R u t| ^ p ≤ J * I ^ (p - 1) :=
    (Real.rpow_le_rpow (abs_nonneg _) hH_le_A hp0.le).trans hHolder
  rw [hI_eq, Real.mul_rpow (sq_nonneg t) (sq_nonneg R₁), ← Real.rpow_natCast t 2,
    ← Real.rpow_natCast R₁ 2, ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul hR₁.le] at hpow_le
  have h_coeff_nn : 0 ≤ (1 / 2 : ℝ) * R₁ ^ (-2 * (p - 1)) * t ^ (1 - 2 * p) := by positivity
  have h_prod_cancel : ((1 / 2 : ℝ) * R₁ ^ (-2 * (p - 1)) * t ^ (1 - 2 * p)) *
      (J * (t ^ ((2 : ℝ) * (p - 1)) * R₁ ^ ((2 : ℝ) * (p - 1)))) = (1 / (2 * t)) * J := by
    have hR₁_cancel : R₁ ^ (-2 * (p - 1)) * R₁ ^ ((2 : ℝ) * (p - 1)) = 1 := by
      rw [← Real.rpow_add hR₁]
      have hz : -2 * (p - 1) + (2 : ℝ) * (p - 1) = 0 := by ring
      rw [hz, Real.rpow_zero]
    have ht_cancel : t ^ (1 - 2 * p) * t ^ ((2 : ℝ) * (p - 1)) = t ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add ht_pos]
      have hz : 1 - 2 * p + (2 : ℝ) * (p - 1) = -(1 : ℝ) := by ring
      rw [hz]
    rw [Real.rpow_neg_one] at ht_cancel
    calc ((1 / 2 : ℝ) * R₁ ^ (-2 * (p - 1)) * t ^ (1 - 2 * p)) *
          (J * (t ^ ((2 : ℝ) * (p - 1)) * R₁ ^ ((2 : ℝ) * (p - 1))))
        = (1 / 2 : ℝ) * J * (R₁ ^ (-2 * (p - 1)) * R₁ ^ ((2 : ℝ) * (p - 1))) *
            (t ^ (1 - 2 * p) * t ^ ((2 : ℝ) * (p - 1))) := by ring
      _ = (1 / 2 : ℝ) * J * 1 * t⁻¹ := by rw [hR₁_cancel, ht_cancel]
      _ = (1 / (2 * t)) * J := by ring
  calc (1 / 2 : ℝ) * R₁ ^ (-2 * (p - 1)) * t ^ (1 - 2 * p) * |rammahaFunctional R₀ R u t| ^ p
      ≤ (1 / 2 : ℝ) * R₁ ^ (-2 * (p - 1)) * t ^ (1 - 2 * p) *
          (J * (t ^ ((2 : ℝ) * (p - 1)) * R₁ ^ ((2 : ℝ) * (p - 1)))) :=
        mul_le_mul_of_nonneg_left hpow_le h_coeff_nn
    _ = (1 / (2 * t)) * J := h_prod_cancel
    _ ≤ rammahaFunctionalSecondDeriv R₀ R u t := h_weighted

end CharacteristicConeBound

/-! ### 2. Lifespan upper bound (Theorem 2.2) -/

section LifespanUpperBound

/-- **Theorem 2.2 (`\label{thm:upper-bound}`, eqs. 2.15–2.16)**: for $p > 1$, $R \ge 1$, and
nonnegative initial data $(f, g) \in C^2(\mathbb{R}) \times C^1(\mathbb{R})$ supported in
$[-R, R]$ with $f \not\equiv 0$, there exist $\varepsilon_2 > 0$ and $C_2 > 0$ (independent of
$\varepsilon$) such that for every $0 < \varepsilon \le \varepsilon_2$ and every
$T > C_2 \varepsilon^{-(p - 1)}$, no classical solution of $u_{tt} - u_{xx} = |u_x|^p$ with
initial data $(\varepsilon f, \varepsilon g)$ exists on $\mathbb{R} \times [0, T]$. -/
theorem not_exists_classicalSolution_upper_bound {f g : ℝ → ℝ} {p R : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hf_ne : ∃ x : ℝ, f x ≠ 0) :
    ∃ ε₂ > 0, ∃ C₂ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₂ → ∀ T : ℝ,
      C₂ * ε ^ (-(p - 1)) < T → ¬ ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution f g p ε T u := by
  obtain ⟨x₀, hx₀_ne⟩ := hf_ne
  have hx₀_pos : 0 < f x₀ := lt_of_le_of_ne (hf_nn x₀) (Ne.symm hx₀_ne)
  have hx₀_le_R : |x₀| ≤ R := by
    by_contra hgt
    exact hx₀_ne ((tsupport_subset_abs_le_iff.mp hf_supp) x₀ (lt_of_not_ge hgt))
  let a : ℝ := x₀ - 1 / 2
  let f' : ℝ → ℝ := fun x ↦ f (x - (-a))
  let g' : ℝ → ℝ := fun x ↦ g (x - (-a))
  let R₀ : ℝ := 1 / 4
  let R' : ℝ := 2 * R + 1
  have hR₀ : 0 < R₀ := by dsimp [R₀]; norm_num
  have hR' : R₀ < R' := by dsimp [R₀, R']; linarith
  have hf'_c2 : ContDiff ℝ 2 f' := hf.comp (contDiff_id.sub contDiff_const)
  have hg'_c1 : ContDiff ℝ 1 g' := hg.comp (contDiff_id.sub contDiff_const)
  have hf'_nn : ∀ x : ℝ, 0 ≤ f' x := fun x ↦ hf_nn (x - (-a))
  have hg'_nn : ∀ x : ℝ, 0 ≤ g' x := fun x ↦ hg_nn (x - (-a))
  have hf'_supp : tsupport f' ⊆ {z : ℝ | |z| ≤ R'} := by
    rw [tsupport_subset_abs_le_iff]
    intro z hz
    refine (tsupport_subset_abs_le_iff.mp hf_supp) (z - (-a)) ?_
    have ha_le : |a| ≤ R + 1 / 2 := by
      dsimp [a]
      have h1 := abs_sub x₀ (1 / 2 : ℝ)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith
    have htri := abs_add_le (z - (-a)) (-a)
    have heq : z - (-a) + (-a) = z := by ring
    rw [heq, abs_neg] at htri
    dsimp [R'] at hz
    linarith
  have hg'_supp : tsupport g' ⊆ {z : ℝ | |z| ≤ R'} := by
    rw [tsupport_subset_abs_le_iff]
    intro z hz
    refine (tsupport_subset_abs_le_iff.mp hg_supp) (z - (-a)) ?_
    have ha_le : |a| ≤ R + 1 / 2 := by
      dsimp [a]
      have h1 := abs_sub x₀ (1 / 2 : ℝ)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith
    have htri := abs_add_le (z - (-a)) (-a)
    have heq : z - (-a) + (-a) = z := by ring
    rw [heq, abs_neg] at htri
    dsimp [R'] at hz
    linarith
  have hCf_pos : 0 < rammahaSeedConst R₀ R' f' := by
    rw [rammahaSeedConst_apply]
    refine mul_pos (by norm_num) ?_
    rw [intervalIntegral.integral_of_le hR'.le]
    have h_int_pos : 0 < ∫ y in Set.Ioo R₀ R', f' y := by
      refine (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall hf'_nn)
        (hf'_c2.continuous.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)).mpr ?_
      have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo R₀ R' :=
        ⟨by dsimp [R₀]; norm_num, by dsimp [R']; linarith⟩
      have hhalf_pos : 0 < f' (1 / 2 : ℝ) := by
        dsimp [f', a]
        have heq : (1 / 2 : ℝ) - -(x₀ - 1 / 2) = x₀ := by ring
        rw [heq]
        exact hx₀_pos
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
        (hf'_c2.continuous.continuousAt (x := 1 / 2))
        (f' (1 / 2 : ℝ) / 2) (half_pos hhalf_pos)
      let U := Set.Ioo (max R₀ ((1 / 2 : ℝ) - δ)) (min R' ((1 / 2 : ℝ) + δ))
      have hU_lt : max R₀ ((1 / 2 : ℝ) - δ) < min R' ((1 / 2 : ℝ) + δ) :=
        (max_lt hhalf_mem.1 (by linarith)).trans (lt_min hhalf_mem.2 (by linarith))
      have hU_sub : U ⊆ Set.Ioo R₀ R' ∩ Function.support f' := by
        intro y hy
        refine ⟨⟨(le_max_left _ _).trans_lt hy.1, hy.2.trans_le (min_le_left _ _)⟩, ?_⟩
        have hd : dist y (1 / 2 : ℝ) < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [(le_max_right _ _).trans_lt hy.1],
            by linarith [hy.2.trans_le (min_le_right _ _)]⟩
        have h1 := hball hd
        rw [Real.dist_eq] at h1
        have hy_pos : 0 < f' y := by linarith [abs_sub_lt_iff.mp h1]
        exact hy_pos.ne'
      have hU_meas : volume U ≠ 0 := by
        rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]
        linarith
      refine pos_iff_ne_zero.mpr fun hnull ↦ hU_meas ?_
      have hU_restrict : (volume.restrict (Set.Ioo R₀ R')) U = volume U := by
        rw [Measure.restrict_apply measurableSet_Ioo,
          Set.inter_eq_left.mpr (hU_sub.trans Set.inter_subset_left)]
      exact hU_restrict ▸ measure_mono_null (hU_sub.trans Set.inter_subset_right) hnull
    have hae_eq : ∫ y in Set.Ioc R₀ R', f' y = ∫ y in Set.Ioo R₀ R', f' y :=
      MeasureTheory.integral_Ioc_eq_integral_Ioo
    rw [hae_eq]
    exact h_int_pos
  set R₁ := rammahaMidpoint R₀ R'
  have hR₁ : 0 < R₁ := by dsimp [R₁]; linarith
  let K : ℝ := (1 / 2 : ℝ) * R₁ ^ (-2 * (p - 1))
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨ε₂, hε₂, C₂, hC₂, h_ode_blowup⟩ :=
    ODE.exists_rammaha_wave_blowup_thresholds hp hK hCf_pos hR₁
  refine ⟨ε₂, hε₂, C₂, hC₂, fun ε hε hε_le T hT_gt ⟨u, hu⟩ ↦ ?_⟩
  have hC₂_pow_pos : 0 < C₂ * ε ^ (-(p - 1)) := by positivity
  have hT : 0 < T := hC₂_pow_pos.trans hT_gt
  have hu' : IsClassicalSolution f' g' p ε T (fun x t ↦ u (x - (-a)) t) :=
    hu.comp_sub_space (-a)
  have hu'_cont := hu'.contDiffOn.continuousOn
  have hF_seed : ∀ t ∈ Set.Icc 0 T,
      rammahaSeedConst R₀ R' f' * ε * t ^ 2 ≤
        rammahaFunctional R₀ R' (fun x t ↦ u (x - (-a)) t) t := fun t ht ↦
    rammahaFunctional_ge_seed (R₀ := R₀) (R := R') hp hT hε.le hR'.le
      hf'_c2 hg'_c1 hf'_nn hg'_nn hu' ht
  refine h_ode_blowup ε hε hε_le T hT_gt
    ⟨rammahaFunctional R₀ R' (fun x t ↦ u (x - (-a)) t),
     rammahaFunctionalDeriv R₀ R' (fun x t ↦ u (x - (-a)) t),
     rammahaFunctionalSecondDeriv R₀ R' (fun x t ↦ u (x - (-a)) t),
     rammahaFunctional_zero _ _ _,
     (rammahaFunctionalDeriv_zero _ _ _).ge,
     fun t ht ↦ hasDerivWithinAt_rammahaFunctional hT hu'_cont ht,
     fun t ht ↦ hasDerivWithinAt_rammahaFunctionalDeriv hT hu'_cont ht,
     fun t ht ↦ (rammahaFunctionalSecondDeriv_ge_seed (R₀ := R₀) (R := R') hp hT hε.le
       hR'.le hf'_c2 hg'_c1 hf'_nn hg'_nn hu' ht).2,
     fun t ht ↦ hF_seed t ⟨hR₁.le.trans ht.1, ht.2⟩,
     fun t ht ↦ ?_⟩
  have ht0 : t ∈ Set.Icc 0 T := ⟨hR₁.le.trans ht.1, ht.2⟩
  have hF_nn : 0 ≤ rammahaFunctional R₀ R' (fun x t ↦ u (x - (-a)) t) t :=
    (mul_nonneg (mul_nonneg hCf_pos.le hε.le) (sq_nonneg t)).trans (hF_seed t ht0)
  have hode := rammahaFunctionalSecondDeriv_ge_rpow (R₀ := R₀) (R := R') hp hT hε.le hR₀ hR'
    hf'_c2 hg'_c1 hf'_nn hg'_nn hf'_supp hg'_supp hu' ht.1 ht.2
  rwa [abs_of_nonneg hF_nn] at hode

end LifespanUpperBound

end Papers.arxiv_2306_07070
