/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Generalized Fourier
   quasicrystals and almost periodic sets", arXiv:2308.07585v1,
   https://arxiv.org/abs/2308.07585. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2308_07585.Defs

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Complex-Analytic Lemmas for Entire Almost Periodic Functions of Exponential Type

Formalization of the two classical complex-analytic lemmas invoked in the proof of Theorem 3 in
Section 3 of S. Yu. Favorov, *"Generalized Fourier quasicrystals and almost
periodic sets"* (`arXiv:2308.07585v1`):

1. **Levin's zero-avoidance lower bound (`levin_zero_avoidance_lower_bound`)**:
   for any non-identically-zero entire almost periodic function `G : ℂ → ℂ`, any horizontal strip
   `{z : ℂ | |z.im| ≤ M}` (`M ≥ 0`), and any `ε > 0`, `‖G z‖` is uniformly bounded below by a
   strictly positive constant `m > 0` at all points of the strip lying at distance `≥ ε` from the
   zero set of `G` (B. Ja. Levin, *Distribution of Zeros of Entire Functions*, Chapter VI,
   Lemma 1).
2. **Hadamard order-1 quotient factorization (`hadamard_order_one_quotient`)**:
   if `G, f : ℂ → ℂ` are entire functions with `f 0 ≠ 0`, `G` of exponential type
   `‖G z‖ ≤ C₁ * exp (C₂ * ‖z‖)`, `G` and `f` sharing the exact same zeros with equal analytic
   multiplicities, and `‖f z‖ ≥ exp (-c * r)` on a sequence of circles `‖z‖ = r` in every unit
   radial interval `[R, R + 1]` (`R ≥ R₀`), then `G z = K₁ * Complex.exp (K₂ * z) * f z` for
   some `K₁, K₂ : ℂ` with `K₁ ≠ 0`.

## Main declarations

* `Papers.arxiv_2308_07585.levin_zero_avoidance_lower_bound`.
* `Papers.arxiv_2308_07585.hadamard_order_one_quotient`.

## Source correspondence

* `main.tex` (`arXiv:2308.07585v1`, `main.tex:538-546`): Levin (1980) Ch. VI Lemma 1 lower bound
  outside `ε`-neighborhoods of zeros and Hadamard's order-1 exponential quotient representation.

## Formalization Notes

None.
-/

open Filter Metric Set
open scoped Topology BoundedContinuousFunction

namespace Papers.arxiv_2308_07585

/-! ### Section 1: Equicontinuity, Normal Families, and Levin's Zero-Avoidance Lower Bound -/

private lemma isEntireAlmostPeriodic_exists_strip_bound {G : ℂ → ℂ}
    (hG : IsEntireAlmostPeriodic G) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, |z.im| ≤ R → ‖G z‖ ≤ B := by
  obtain ⟨L, _, hrel⟩ := isRelativelyDense_real_iff_Ioo.1
    (hG.2.2 (-R) R (EReal.bot_lt_coe (-R)) (EReal.coe_lt_top R) (by linarith) 1 zero_lt_one)
  let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hcomp : IsCompact ((G ∘ φ) '' (Icc (0 : ℝ) L ×ˢ Icc (-R) R)) :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := L)).prod (isCompact_Icc (a := -R) (b := R))).image
      (hG.1.continuous.comp (by fun_prop))
  obtain ⟨B₀, hB₀⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max B₀ 0 + 1, by linarith [le_max_right B₀ 0], fun z hz ↦ ?_⟩
  obtain ⟨τ, hτ, δ, hδ, hle⟩ := hrel (-z.re)
  have hy : z.im ∈ Icc (-R) R := abs_le.1 hz
  have hmem : (G ∘ φ) (z.re + τ, z.im) ∈ (G ∘ φ) '' (Icc (0 : ℝ) L ×ˢ Icc (-R) R) :=
    ⟨(z.re + τ, z.im), ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hy⟩, rfl⟩
  have hbd1 : ‖G (((z.re + τ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I)‖ ≤ B₀ := by
    simpa [φ, mem_closedBall, dist_zero_right] using hB₀ hmem
  have hzeq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  rw [hzeq]
  calc ‖G ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖
      = ‖G (((z.re + τ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) -
          (G (((z.re + τ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) -
            G ((z.re : ℂ) + (z.im : ℂ) * Complex.I))‖ := by ring_nf
    _ ≤ ‖G (((z.re + τ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I)‖ +
          ‖G (((z.re + τ : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) -
            G ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖ := norm_sub_le _ _
    _ ≤ max B₀ 0 + 1 := add_le_add (hbd1.trans (le_max_left B₀ 0)) ((hle z.re z.im hy).trans hδ.le)

private lemma isEntireAlmostPeriodic_exists_ball_lipschitz {G : ℂ → ℂ}
    (hG : IsEntireAlmostPeriodic G) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ (x : ℝ) (w : ℂ), w ∈ Metric.closedBall (0 : ℂ) R → ‖G ((x : ℂ) + w)‖ ≤ B) ∧
      (∀ (x : ℝ) (u v : ℂ), u ∈ Metric.closedBall (0 : ℂ) R → v ∈ Metric.closedBall (0 : ℂ) R →
        ‖G ((x : ℂ) + u) - G ((x : ℂ) + v)‖ ≤ B * ‖u - v‖) := by
  obtain ⟨B, hB, hstrip⟩ := isEntireAlmostPeriodic_exists_strip_bound hG (R := R + 1) (by linarith)
  have hbd_big : ∀ (x : ℝ) (ζ : ℂ), ζ ∈ Metric.closedBall (0 : ℂ) (R + 1) →
      ‖G ((x : ℂ) + ζ)‖ ≤ B := by
    intro x ζ hζ
    rw [mem_closedBall_zero_iff] at hζ
    have him : |((x : ℂ) + ζ).im| ≤ R + 1 := by
      have him_eq : ((x : ℂ) + ζ).im = ζ.im := by simp
      rw [him_eq]
      exact (Complex.abs_im_le_norm ζ).trans hζ
    exact hstrip ((x : ℂ) + ζ) him
  refine ⟨B, hB, fun x w hw ↦ hbd_big x w (Metric.closedBall_subset_closedBall (by linarith) hw),
    fun x u v hu hv ↦ ?_⟩
  let g : ℂ → ℂ := fun w ↦ G ((x : ℂ) + w)
  have hg_diff : Differentiable ℂ g := hG.1.comp (differentiable_id.const_add (x : ℂ))
  have hderiv_le : ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖deriv g w‖ ≤ B := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    have hsph : ∀ ζ ∈ Metric.sphere w 1, ‖g ζ‖ ≤ B := by
      intro ζ hζ
      rw [mem_sphere_iff_norm] at hζ
      have hζ_norm : ‖ζ‖ ≤ R + 1 := by
        calc ‖ζ‖ = ‖(ζ - w) + w‖ := by ring_nf
          _ ≤ ‖ζ - w‖ + ‖w‖ := norm_add_le _ _
          _ ≤ 1 + R := by linarith
          _ = R + 1 := add_comm _ _
      exact hbd_big x ζ (mem_closedBall_zero_iff.2 hζ_norm)
    have hcauchy :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hg_diff.diffContOnCl hsph
    rwa [div_one] at hcauchy
  exact (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun w _ ↦ hg_diff.differentiableAt) hderiv_le hv hu

private lemma exists_subseq_tendstoUniformlyOn_closedBall {G : ℂ → ℂ}
    (hG : IsEntireAlmostPeriodic G) (x : ℕ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (φ : ℕ → ℕ) (G' : ℂ → ℂ), StrictMono φ ∧
      DifferentiableOn ℂ G' (Metric.ball (0 : ℂ) (R + 1)) ∧
      TendstoUniformlyOn (fun k w ↦ G ((x (φ k) : ℂ) + w)) G' atTop
        (Metric.closedBall (0 : ℂ) R) := by
  classical
  let K : Set ℂ := Metric.closedBall (0 : ℂ) (R + 1)
  have hK_comp : IsCompact K := isCompact_closedBall (0 : ℂ) (R + 1)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  obtain ⟨B, hB, hbd, hlip⟩ :=
    isEntireAlmostPeriodic_exists_ball_lipschitz hG (R := R + 1) (by linarith)
  let seq : ℕ → (K →ᵇ ℂ) := fun k ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun w : K ↦ G ((x k : ℂ) + w.1))
      (hG.1.continuous.comp (continuous_const.add continuous_subtype_val)) B
      (fun w ↦ hbd (x k) w.1 w.2)
  have hin_s : ∀ (f : K →ᵇ ℂ) (w : K), f ∈ Set.range seq → f w ∈ Metric.closedBall (0 : ℂ) B := by
    rintro _ w ⟨k, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact hbd (x k) w.1 w.2
  have hequi : Equicontinuous ((↑) : Set.range seq → K → ℂ) := by
    intro u
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (B + 1), div_pos hε (by linarith), fun v huv ⟨_, k, rfl⟩ ↦ ?_⟩
    rw [dist_eq_norm]
    have huv_norm : ‖u.1 - v.1‖ < ε / (B + 1) := by
      rw [norm_sub_rev]
      simpa [Subtype.dist_eq, dist_eq_norm] using huv
    have hmul : B * ‖u.1 - v.1‖ < ε := by
      have h1 : B * ‖u.1 - v.1‖ ≤ B * (ε / (B + 1)) :=
        mul_le_mul_of_nonneg_left huv_norm.le hB
      have h2 : B * (ε / (B + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      exact h1.trans_lt h2
    exact (hlip (x k) u.1 v.1 u.2 v.2).trans_lt hmul
  have hcomp_cl : IsCompact (closure (Set.range seq)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) B)
      (isCompact_closedBall (0 : ℂ) B) (Set.range seq) hin_s hequi
  obtain ⟨g₀, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_cl.isSeqCompact (fun k ↦ subset_closure (mem_range_self k))
  let G' : ℂ → ℂ := fun w ↦ if hw : w ∈ K then g₀ ⟨w, hw⟩ else 0
  have hunif_K : TendstoUniformlyOn (fun k w ↦ G ((x (φ k) : ℂ) + w)) G' atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hφ_lim ε hε
    filter_upwards [eventually_ge_atTop N] with k hk w hw
    have hdist : dist (seq (φ k) ⟨w, hw⟩) (g₀ ⟨w, hw⟩) ≤ dist (seq (φ k)) g₀ :=
      BoundedContinuousFunction.dist_coe_le_dist (⟨w, hw⟩ : K)
    have hcoe_eq : seq (φ k) ⟨w, hw⟩ = G ((x (φ k) : ℂ) + w) := rfl
    have hG'_eq : G' w = g₀ ⟨w, hw⟩ := dite_eq_left hw
    rw [hG'_eq, ← hcoe_eq, dist_comm]
    exact hdist.trans_lt (hN k hk)
  have hball_sub : Metric.ball (0 : ℂ) (R + 1) ⊆ K := Metric.ball_subset_closedBall
  have hloc_ball : TendstoLocallyUniformlyOn (fun k w ↦ G ((x (φ k) : ℂ) + w)) G' atTop
      (Metric.ball (0 : ℂ) (R + 1)) :=
    (hunif_K.mono hball_sub).tendstoLocallyUniformlyOn
  have hG'_diff : DifferentiableOn ℂ G' (Metric.ball (0 : ℂ) (R + 1)) :=
    _root_.TendstoLocallyUniformlyOn.differentiableOn hloc_ball
      (Eventually.of_forall fun k ↦ (hG.1.comp (differentiable_id.const_add _)).differentiableOn)
      Metric.isOpen_ball
  have hcb_sub : Metric.closedBall (0 : ℂ) R ⊆ K :=
    Metric.closedBall_subset_closedBall (by linarith)
  exact ⟨φ, G', hφ_mono, hG'_diff, hunif_K.mono hcb_sub⟩

private lemma exists_lower_bound_on_translate_ball {G : ℂ → ℂ} (hG : IsEntireAlmostPeriodic G)
    (hne : ∃ z₀ : ℂ, G z₀ ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, ∃ w ∈ Metric.closedBall (0 : ℂ) (M + 1), c ≤ ‖G ((x : ℂ) + w)‖ := by
  by_contra hnot
  push Not at hnot
  have hex_x : ∀ k : ℕ, ∃ x : ℝ, ∀ w ∈ Metric.closedBall (0 : ℂ) (M + 1),
      ‖G ((x : ℂ) + w)‖ < 1 / ((k : ℝ) + 1) := fun k ↦
    hnot (1 / ((k : ℝ) + 1)) (by positivity)
  let x : ℕ → ℝ := fun k ↦ (hex_x k).choose
  have hx_spec : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.closedBall (0 : ℂ) (M + 1) →
      ‖G ((x k : ℂ) + w)‖ < 1 / ((k : ℝ) + 1) := fun k ↦ (hex_x k).choose_spec
  have hG_strip_zero : ∀ (s y : ℝ), y ∈ Icc (-(M + 1)) (M + 1) →
      G ((s : ℂ) + (y : ℂ) * Complex.I) = 0 := by
    intro s y hy
    rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [zero_add]
    obtain ⟨L, hL, hrel⟩ := isRelativelyDense_real_iff_Ioo.1
      (hG.2.2 (-(M + 1)) (M + 1) (EReal.bot_lt_coe (-(M + 1))) (EReal.coe_lt_top (M + 1))
        (by linarith) (η / 2) (half_pos hη))
    let R : ℝ := L + M + 1
    have hR : 0 ≤ R := by dsimp [R]; linarith
    obtain ⟨φ, G', hφ_mono, hG'_diff, hunif⟩ :=
      exists_subseq_tendstoUniformlyOn_closedBall hG x hR
    have hG'_zero_small : ∀ w ∈ Metric.ball (0 : ℂ) (M + 1), G' w = 0 := by
      intro w hw
      have hw_cb : w ∈ Metric.closedBall (0 : ℂ) (M + 1) := Metric.ball_subset_closedBall hw
      have hw_R : w ∈ Metric.closedBall (0 : ℂ) R :=
        Metric.closedBall_subset_closedBall (by dsimp [R]; linarith) hw_cb
      have hlim1 : Tendsto (fun k : ℕ ↦ G ((x (φ k) : ℂ) + w)) atTop (𝓝 (G' w)) :=
        hunif.tendsto_at hw_R
      have hlim2 : Tendsto (fun k : ℕ ↦ G ((x (φ k) : ℂ) + w)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hx_spec (φ k) w hw_cb).le) ?_
        have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
        simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using ht
      exact tendsto_nhds_unique hlim1 hlim2
    have hG'_zero_big : Set.EqOn G' (fun _ ↦ (0 : ℂ)) (Metric.ball (0 : ℂ) (R + 1)) := by
      refine (hG'_diff.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
        analyticOnNhd_const (convex_ball (0 : ℂ) (R + 1)).isPreconnected
        (Metric.mem_ball_self (by dsimp [R]; linarith)) ?_
      have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), G' w = 0 := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards
          [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith : 0 < M + 1))]
          with w hw _
        exact hG'_zero_small w hw
      exact hev.frequently
    have hunif_zero : TendstoUniformlyOn (fun k w ↦ G ((x (φ k) : ℂ) + w)) (fun _ ↦ 0) atTop
        (Metric.closedBall (0 : ℂ) R) := by
      refine hunif.congr_right fun w hw ↦ hG'_zero_big ?_
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_ball_zero_iff]
      linarith
    obtain ⟨K, hK⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 hunif_zero (η / 2) (half_pos hη))
    obtain ⟨τ, hτ, δ, hδ, hle⟩ := hrel (x (φ K) - s)
    rw [mem_Ioo] at hτ
    let w : ℂ := ((s + τ - x (φ K) : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hw_norm : ‖w‖ ≤ R := by
      have ht_abs : |s + τ - x (φ K)| ≤ L := by
        rw [abs_le]
        exact ⟨by linarith [hτ.1, hL], by linarith [hτ.2]⟩
      have hy_abs : |y| ≤ M + 1 := abs_le.2 hy
      calc ‖w‖ ≤ ‖((s + τ - x (φ K) : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |s + τ - x (φ K)| + |y| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
        _ ≤ L + (M + 1) := add_le_add ht_abs hy_abs
        _ = R := by dsimp [R]; ring
    have hw_mem : w ∈ Metric.closedBall (0 : ℂ) R := mem_closedBall_zero_iff.2 hw_norm
    have hshift_eq : ((s + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I = (x (φ K) : ℂ) + w := by
      dsimp [w]
      push_cast
      ring
    have h1 : ‖G (((s + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ < η / 2 := by
      rw [hshift_eq]
      simpa [dist_zero_left] using hK K le_rfl w hw_mem
    calc ‖G ((s : ℂ) + (y : ℂ) * Complex.I)‖
        = ‖G (((s + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
            (G (((s + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
              G ((s : ℂ) + (y : ℂ) * Complex.I))‖ := by ring_nf
      _ ≤ ‖G (((s + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ +
            ‖G (((s + τ : ℝ) : ℂ) + (y : ℂ) * Complex.I) -
              G ((s : ℂ) + (y : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add h1.le ((hle s y hy).trans hδ.le)
      _ = η := add_halves η
  have hG_all_zero : Set.EqOn G (fun _ ↦ (0 : ℂ)) Set.univ := by
    refine (hG.1.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const isPreconnected_univ (Set.mem_univ (0 : ℂ)) ?_
    have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), G z = 0 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith : 0 < M + 1))]
        with z hz _
      rw [mem_ball_zero_iff] at hz
      have hzim : z.im ∈ Icc (-(M + 1)) (M + 1) :=
        abs_le.1 ((Complex.abs_im_le_norm z).trans hz.le)
      have hzeq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
      rw [hzeq]
      exact hG_strip_zero z.re z.im hzim
    exact hev.frequently
  obtain ⟨z₀, hz₀⟩ := hne
  exact hz₀ (hG_all_zero (Set.mem_univ z₀))

public section

/-- **Levin's zero-avoidance lower bound** (B. Ja. Levin, *Distribution of Zeros of Entire
Functions*, Chapter VI, Lemma 1): for any non-identically-zero entire almost periodic function
`G : ℂ → ℂ`, any horizontal strip `{z : ℂ | |z.im| ≤ M}` (`M ≥ 0`), and any `ε > 0`, there exists
`m > 0` such that `m ≤ ‖G z‖` for all `z : ℂ` with `|z.im| ≤ M` and `∀ w, G w = 0 → ε ≤ ‖z - w‖`.
-/
theorem levin_zero_avoidance_lower_bound {G : ℂ → ℂ} (hG : IsEntireAlmostPeriodic G)
    (hne : ∃ z₀ : ℂ, G z₀ ≠ 0) {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) :
    ∃ m : ℝ, 0 < m ∧ ∀ z : ℂ, |z.im| ≤ M →
      (∀ w : ℂ, G w = 0 → ε ≤ ‖z - w‖) → m ≤ ‖G z‖ := by
  by_contra hnot
  push Not at hnot
  have hex_z : ∀ k : ℕ, ∃ z : ℂ, |z.im| ≤ M ∧ (∀ w : ℂ, G w = 0 → ε ≤ ‖z - w‖) ∧
      ‖G z‖ < 1 / ((k : ℝ) + 1) := fun k ↦
    hnot (1 / ((k : ℝ) + 1)) (by positivity)
  let z : ℕ → ℂ := fun k ↦ (hex_z k).choose
  have hz_im : ∀ k : ℕ, |(z k).im| ≤ M := fun k ↦ (hex_z k).choose_spec.1
  have hz_avoid : ∀ (k : ℕ) (w : ℂ), G w = 0 → ε ≤ ‖z k - w‖ := fun k ↦
    (hex_z k).choose_spec.2.1
  have hz_small : ∀ k : ℕ, ‖G (z k)‖ < 1 / ((k : ℝ) + 1) := fun k ↦
    (hex_z k).choose_spec.2.2
  let x : ℕ → ℝ := fun k ↦ (z k).re
  let y : ℕ → ℝ := fun k ↦ (z k).im
  obtain ⟨φ₁, G₁, hφ₁_mono, hG₁_diff, hunif₁⟩ :=
    exists_subseq_tendstoUniformlyOn_closedBall hG x (R := M + 2) (by linarith)
  have hy_mem : ∀ k : ℕ, y (φ₁ k) ∈ Icc (-M) M := fun k ↦ abs_le.1 (hz_im (φ₁ k))
  obtain ⟨y_star, hy_star_mem, ψ, hψ_mono, hy_lim⟩ :=
    isCompact_Icc.tendsto_subseq hy_mem
  let ρ : ℕ → ℕ := φ₁ ∘ ψ
  have hρ_mono : StrictMono ρ := hφ₁_mono.comp hψ_mono
  have hunif : TendstoUniformlyOn (fun k w ↦ G ((x (ρ k) : ℂ) + w)) G₁ atTop
      (Metric.closedBall (0 : ℂ) (M + 2)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif₁ ⊢
    intro η hη
    exact hψ_mono.tendsto_atTop.eventually (hunif₁ η hη)
  let w_star : ℂ := (y_star : ℂ) * Complex.I
  let w_seq : ℕ → ℂ := fun k ↦ (y (ρ k) : ℂ) * Complex.I
  have hw_star_norm : ‖w_star‖ ≤ M := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact abs_le.2 hy_star_mem
  have hw_star_ball : w_star ∈ Metric.ball (0 : ℂ) (M + 2) := by
    rw [mem_ball_zero_iff]
    linarith
  have hw_seq_cb : ∀ k : ℕ, w_seq k ∈ Metric.closedBall (0 : ℂ) (M + 2) := by
    intro k
    rw [mem_closedBall_zero_iff]
    have hnorm : ‖w_seq k‖ = |y (ρ k)| := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [hnorm]
    linarith [hz_im (ρ k)]
  have hw_seq_lim : Tendsto w_seq atTop (𝓝 w_star) :=
    (Complex.continuous_ofReal.tendsto y_star |>.comp hy_lim).mul tendsto_const_nhds
  have hG₁_cont : ContinuousOn G₁ (Metric.ball (0 : ℂ) (M + 2)) :=
    (hG₁_diff.mono (Metric.ball_subset_ball (by linarith))).continuousOn
  have hlim_G₁ : Tendsto (fun k : ℕ ↦ G ((x (ρ k) : ℂ) + w_seq k)) atTop (𝓝 (G₁ w_star)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have h1 : ∀ᶠ k : ℕ in atTop, dist (G ((x (ρ k) : ℂ) + w_seq k)) (G₁ (w_seq k)) < η / 2 := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (η / 2) (half_pos hη)] with k hk
      rw [dist_comm]
      exact hk (w_seq k) (hw_seq_cb k)
    have h2 : ∀ᶠ k : ℕ in atTop, dist (G₁ (w_seq k)) (G₁ w_star) < η / 2 := by
      have hcont_at : ContinuousAt G₁ w_star :=
        hG₁_cont.continuousAt (Metric.isOpen_ball.mem_nhds hw_star_ball)
      exact Metric.tendsto_nhds.1 (hcont_at.tendsto.comp hw_seq_lim) (η / 2) (half_pos hη)
    filter_upwards [h1, h2] with k hk1 hk2
    calc dist (G ((x (ρ k) : ℂ) + w_seq k)) (G₁ w_star)
        ≤ dist (G ((x (ρ k) : ℂ) + w_seq k)) (G₁ (w_seq k)) +
            dist (G₁ (w_seq k)) (G₁ w_star) := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add hk1 hk2
      _ = η := add_halves η
  have hlim_zero : Tendsto (fun k : ℕ ↦ G ((x (ρ k) : ℂ) + w_seq k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hzeq : ∀ k : ℕ, (x (ρ k) : ℂ) + w_seq k = z (ρ k) := fun k ↦
      Complex.re_add_im (z (ρ k))
    simp_rw [hzeq]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hz_small (ρ k)).le) ?_
    have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      ((tendsto_add_atTop_nat 1).comp hρ_mono.tendsto_atTop)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using ht
  have hG₁_wstar : G₁ w_star = 0 := tendsto_nhds_unique hlim_G₁ hlim_zero
  obtain ⟨c, hc, hlower_ball⟩ := exists_lower_bound_on_translate_ball hG hne hM
  have hG₁_not_zero : ¬ ∀ w ∈ Metric.ball (0 : ℂ) (M + 2), G₁ w = 0 := by
    intro hall
    obtain ⟨K, hK⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 hunif (c / 2) (half_pos hc))
    obtain ⟨u, hu_cb, hu_ge⟩ := hlower_ball (x (ρ K))
    have hu_cb2 : u ∈ Metric.closedBall (0 : ℂ) (M + 2) :=
      Metric.closedBall_subset_closedBall (by linarith) hu_cb
    have hu_ball2 : u ∈ Metric.ball (0 : ℂ) (M + 2) := by
      rw [mem_closedBall_zero_iff] at hu_cb
      rw [mem_ball_zero_iff]
      linarith
    have hdist : ‖G₁ u - G ((x (ρ K) : ℂ) + u)‖ < c / 2 := by
      simpa [dist_eq_norm] using hK K le_rfl u hu_cb2
    rw [hall u hu_ball2, zero_sub, norm_neg] at hdist
    linarith
  have hhurwitz := TauCeti.hurwitz_eventually_exists_eq_zero Metric.isOpen_ball
    (convex_ball (0 : ℂ) (M + 2)).isPreconnected
    (Eventually.of_forall fun k ↦ (hG.1.comp (differentiable_id.const_add _)).differentiableOn)
    (hunif.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
    hw_star_ball hG₁_wstar hG₁_not_zero (half_pos hε)
  have hclose_w : ∀ᶠ k : ℕ in atTop, ‖w_seq k - w_star‖ < ε / 2 := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.1 hw_seq_lim (ε / 2) (half_pos hε)
  obtain ⟨k, ⟨u, ⟨_, hu_ball⟩, hu_zero⟩, hw_close⟩ := (hhurwitz.and hclose_w).exists
  have hdist_zw : ‖z (ρ k) - ((x (ρ k) : ℂ) + u)‖ < ε := by
    have hzeq : z (ρ k) = (x (ρ k) : ℂ) + w_seq k := (Complex.re_add_im (z (ρ k))).symm
    rw [hzeq, add_sub_add_left_eq_sub]
    have hu_norm : ‖w_star - u‖ < ε / 2 := by
      rw [norm_sub_rev]
      simpa [dist_eq_norm] using hu_ball
    calc ‖w_seq k - u‖
        ≤ ‖w_seq k - w_star‖ + ‖w_star - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hw_close hu_norm
      _ = ε := add_halves ε
  exact not_lt.2 (hz_avoid (ρ k) ((x (ρ k) : ℂ) + u) hu_zero) hdist_zw

end

/-! ### Section 2: Removable Singularities, Logarithm Lifting, and Borel–Carathéodory Bound -/

private lemma exists_entire_nonvanishing_quotient {G f : ℂ → ℂ}
    (hG_diff : Differentiable ℂ G) (hf_diff : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hzeros : ∀ z : ℂ, G z = 0 ↔ f z = 0)
    (hord : ∀ z : ℂ, G z = 0 → analyticOrderAt G z = analyticOrderAt f z) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ z : ℂ, E z ≠ 0) ∧ ∀ z : ℂ, G z = E z * f z := by
  classical
  let E : ℂ → ℂ := fun z ↦
    if f z = 0 then limUnder (𝓝[≠] z) (fun w ↦ G w / f w) else G z / f z
  have hloc : ∀ z₀ : ℂ, DifferentiableAt ℂ E z₀ ∧ E z₀ ≠ 0 ∧ G z₀ = E z₀ * f z₀ := by
    intro z₀
    by_cases hfz₀ : f z₀ = 0
    · have hGz₀ : G z₀ = 0 := (hzeros z₀).2 hfz₀
      have hntop : analyticOrderAt f z₀ ≠ ⊤ := by
        intro htop
        rw [analyticOrderAt_eq_top] at htop
        have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = 0 := (htop.filter_mono nhdsWithin_le_nhds).frequently
        have heq0 : Set.EqOn f (fun _ ↦ (0 : ℂ)) Set.univ :=
          (hf_diff.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
            analyticOnNhd_const isPreconnected_univ (Set.mem_univ z₀) hfreq
        exact hf0 (heq0 (Set.mem_univ (0 : ℂ)))
      let n : ℕ := analyticOrderNatAt f z₀
      have hord_f : analyticOrderAt f z₀ = (n : ℕ∞) := (Nat.cast_analyticOrderNatAt hntop).symm
      have hord_G : analyticOrderAt G z₀ = (n : ℕ∞) := (hord z₀ hGz₀).trans hord_f
      obtain ⟨f₁, hf₁_an, hf₁_ne, hf_fac⟩ :=
        ((hf_diff.analyticAt z₀).analyticOrderAt_eq_natCast).1 hord_f
      obtain ⟨g₁, hg₁_an, hg₁_ne, hg_fac⟩ :=
        ((hG_diff.analyticAt z₀).analyticOrderAt_eq_natCast).1 hord_G
      let h_loc : ℂ → ℂ := fun z ↦ g₁ z / f₁ z
      have hh_an : AnalyticAt ℂ h_loc z₀ := hg₁_an.div hf₁_an hf₁_ne
      have hh_ne : h_loc z₀ ≠ 0 := div_ne_zero hg₁_ne hf₁_ne
      have hf₁_ev : ∀ᶠ z in 𝓝 z₀, f₁ z ≠ 0 := hf₁_an.continuousAt.eventually_ne hf₁_ne
      have hpunct : ∀ᶠ z in 𝓝[≠] z₀, f z ≠ 0 ∧ G z / f z = h_loc z := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [hf_fac, hg_fac, hf₁_ev] with z hfz hgz hf₁z hzne
        have hpow_ne : (z - z₀) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.2 hzne)
        rw [smul_eq_mul] at hfz hgz
        have hf_ne_z : f z ≠ 0 := by
          rw [hfz]
          exact mul_ne_zero hpow_ne hf₁z
        refine ⟨hf_ne_z, ?_⟩
        rw [hgz, hfz]
        dsimp [h_loc]
        field_simp [hpow_ne, hf₁z]
      have htend : Tendsto (fun w ↦ G w / f w) (𝓝[≠] z₀) (𝓝 (h_loc z₀)) :=
        (hh_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hpunct.mono fun _ h ↦ h.2.symm)
      have hEz₀ : E z₀ = h_loc z₀ := by
        simp only [E, hfz₀, ↓reduceIte]
        exact htend.limUnder_eq
      have hE_nhds : E =ᶠ[𝓝 z₀] h_loc := by
        have hpunct' := eventually_nhdsWithin_iff.1 hpunct
        filter_upwards [hpunct'] with z hz
        by_cases hzz₀ : z = z₀
        · subst hzz₀
          exact hEz₀
        · obtain ⟨hf_ne_z, hquot⟩ := hz hzz₀
          simp only [E, hf_ne_z, ↓reduceIte]
          exact hquot
      refine ⟨hh_an.differentiableAt.congr_of_eventuallyEq hE_nhds,
        by rwa [hEz₀], by simp [hfz₀, hGz₀]⟩
    · have hGz₀ : G z₀ ≠ 0 := mt (hzeros z₀).1 hfz₀
      have hf_ev : ∀ᶠ z in 𝓝 z₀, f z ≠ 0 :=
        (hf_diff z₀).continuousAt.eventually_ne hfz₀
      have hE_nhds : E =ᶠ[𝓝 z₀] fun z ↦ G z / f z :=
        hf_ev.mono fun z hz ↦ by simp [E, hz]
      have hEz₀ : E z₀ = G z₀ / f z₀ := by simp [E, hfz₀]
      refine ⟨((hG_diff z₀).div (hf_diff z₀) hfz₀).congr_of_eventuallyEq hE_nhds,
        by rw [hEz₀]; exact div_ne_zero hGz₀ hfz₀,
        by rw [hEz₀, div_mul_cancel₀ _ hfz₀]⟩
  exact ⟨E, fun z ↦ (hloc z).1, fun z ↦ (hloc z).2.1, fun z ↦ (hloc z).2.2⟩

private lemma exists_exp_bound_of_quotient {G f E : ℂ → ℂ}
    (hG_exp : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ z : ℂ, ‖G z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖))
    (hlower : ∃ (c : ℝ) (R₀ : ℝ), 0 < c ∧ 0 < R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∃ r : ℝ, R ≤ r ∧ r ≤ R + 1 ∧
        ∀ z : ℂ, ‖z‖ = r → Real.exp (-c * r) ≤ ‖f z‖)
    (hE_diff : Differentiable ℂ E) (hprod : ∀ z : ℂ, G z = E z * f z) :
    ∃ C₃ C₄ : ℝ, 0 < C₃ ∧ 0 ≤ C₄ ∧ ∀ z : ℂ, ‖E z‖ ≤ C₃ * Real.exp (C₄ * ‖z‖) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hG_bd⟩ := hG_exp
  obtain ⟨c, R₀, hc, hR₀, hlow⟩ := hlower
  let A : ℝ := max C₁ 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1)
  refine ⟨A * Real.exp ((C₂ + c) * (R₀ + 1)), C₂ + c, by positivity, by linarith, fun z ↦ ?_⟩
  let R : ℝ := max R₀ ‖z‖
  have hR_ge : R₀ ≤ R := le_max_left R₀ ‖z‖
  have hR_pos : 0 < R := lt_of_lt_of_le hR₀ hR_ge
  obtain ⟨r, hRr, hrR1, hr_low⟩ := hlow R hR_ge
  have hr_pos : 0 < r := lt_of_lt_of_le hR_pos hRr
  have hsph : ∀ w ∈ frontier (Metric.ball (0 : ℂ) r),
      ‖E w‖ ≤ A * Real.exp ((C₂ + c) * r) := by
    intro w hw
    have hw_sph : w ∈ Metric.sphere (0 : ℂ) r := frontier_ball_subset_sphere hw
    have hw_norm : ‖w‖ = r := mem_sphere_zero_iff_norm.1 hw_sph
    have hfw : Real.exp (-c * r) ≤ ‖f w‖ := hr_low w hw_norm
    have hGw : ‖G w‖ ≤ A * Real.exp (C₂ * r) := by
      calc ‖G w‖ ≤ C₁ * Real.exp (C₂ * ‖w‖) := hG_bd w
        _ = C₁ * Real.exp (C₂ * r) := by rw [hw_norm]
        _ ≤ A * Real.exp (C₂ * r) :=
            mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (Real.exp_pos _).le
    have hprod_w : ‖E w‖ * Real.exp (-c * r) ≤ A * Real.exp (C₂ * r) := by
      calc ‖E w‖ * Real.exp (-c * r)
          ≤ ‖E w‖ * ‖f w‖ := mul_le_mul_of_nonneg_left hfw (norm_nonneg _)
        _ = ‖G w‖ := by rw [hprod w, norm_mul]
        _ ≤ A * Real.exp (C₂ * r) := hGw
    have hmul := mul_le_mul_of_nonneg_right hprod_w (Real.exp_pos (c * r)).le
    have hexp1 : Real.exp (-c * r) * Real.exp (c * r) = 1 := by
      rw [← Real.exp_add]
      have hz : -c * r + c * r = 0 := by ring
      rw [hz, Real.exp_zero]
    have hexp2 : Real.exp (C₂ * r) * Real.exp (c * r) = Real.exp ((C₂ + c) * r) := by
      rw [← Real.exp_add]
      ring_nf
    calc ‖E w‖ = ‖E w‖ * (Real.exp (-c * r) * Real.exp (c * r)) := by rw [hexp1, mul_one]
      _ = (‖E w‖ * Real.exp (-c * r)) * Real.exp (c * r) := by ring
      _ ≤ (A * Real.exp (C₂ * r)) * Real.exp (c * r) := hmul
      _ = A * Real.exp ((C₂ + c) * r) := by rw [mul_assoc, hexp2]
  have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) r) := by
    rw [closure_ball (0 : ℂ) hr_pos.ne', mem_closedBall_zero_iff]
    exact (le_max_right R₀ ‖z‖).trans hRr
  have hmax : ‖E z‖ ≤ A * Real.exp ((C₂ + c) * r) :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hE_diff.diffContOnCl hsph hz_cl
  have hr_bound : r ≤ (R₀ + 1) + ‖z‖ := by
    have hR_le : R ≤ R₀ + ‖z‖ := max_le (le_add_of_nonneg_right (norm_nonneg z))
      (le_add_of_nonneg_left hR₀.le)
    linarith
  have hexp_le : Real.exp ((C₂ + c) * r) ≤ Real.exp ((C₂ + c) * (R₀ + 1) + (C₂ + c) * ‖z‖) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith
  calc ‖E z‖ ≤ A * Real.exp ((C₂ + c) * r) := hmax
    _ ≤ A * Real.exp ((C₂ + c) * (R₀ + 1) + (C₂ + c) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hexp_le hA.le
    _ = (A * Real.exp ((C₂ + c) * (R₀ + 1))) * Real.exp ((C₂ + c) * ‖z‖) := by
        rw [Real.exp_add, mul_assoc]

private lemma exists_entire_log_of_nonvanishing {E : ℂ → ℂ}
    (hE_diff : Differentiable ℂ E) (hE_ne : ∀ z : ℂ, E z ≠ 0) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ ∀ z : ℂ, Complex.exp (P z) = E z := by
  let g : C(ℂ, {w : ℂ // w ≠ 0}) :=
    ⟨fun z ↦ ⟨E z, hE_ne z⟩, hE_diff.continuous.subtype_mk hE_ne⟩
  have hz₀ : (⟨_, (Complex.log (E 0)).exp_ne_zero⟩ : {w : ℂ // w ≠ 0}) = g 0 :=
    Subtype.ext (Complex.exp_log (hE_ne 0))
  obtain ⟨P_cont, ⟨_, hP_lift⟩, _⟩ :=
    IsCoveringMap.existsUnique_continuousMap_lifts Complex.isCoveringMap_exp g 0
      (Complex.log (E 0)) hz₀
  let P : ℂ → ℂ := P_cont
  have hexp_P : ∀ z : ℂ, Complex.exp (P z) = E z := fun z ↦
    congrArg Subtype.val (congrFun hP_lift z)
  refine ⟨P, fun z₀ ↦ ?_, hexp_P⟩
  let hexp := Complex.hasStrictDerivAt_exp (P z₀)
  let invExp := hexp.localInverse Complex.exp (Complex.exp (P z₀)) (P z₀) (Complex.exp_ne_zero _)
  have hinv_deriv : HasDerivAt invExp (Complex.exp (P z₀))⁻¹ (E z₀) := by
    rw [← hexp_P z₀]
    exact (hexp.to_localInverse (Complex.exp_ne_zero _)).hasDerivAt
  have hcomp_deriv : DifferentiableAt ℂ (invExp ∘ E) z₀ :=
    (hinv_deriv.comp z₀ (hE_diff z₀).hasDerivAt).differentiableAt
  have hP_ev : P =ᶠ[𝓝 z₀] invExp ∘ E := by
    have hP_near : ∀ᶠ z in 𝓝 z₀, invExp (Complex.exp (P z)) = P z :=
      (P_cont.continuousAt (x := z₀)).eventually
        (hexp.eventually_left_inverse (Complex.exp_ne_zero _))
    refine hP_near.mono fun z hz ↦ ?_
    change P z = invExp (E z)
    rw [← hexp_P z]
    exact hz.symm
  exact hcomp_deriv.congr_of_eventuallyEq hP_ev

private lemma borel_caratheodory_disk_bound {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hre : ∀ w ∈ Metric.closedBall (0 : ℂ) R, (P w - P 0).re ≤ M - 1) :
    ∀ z ∈ Metric.ball (0 : ℂ) R, (R - ‖z‖) * ‖P z - P 0‖ ≤ 2 * M * ‖z‖ := by
  let Q : ℂ → ℂ := fun w ↦ P w - P 0
  let Φ : ℂ → ℂ := fun w ↦ Q w / (2 * (M : ℂ) - Q w)
  have hden_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) R, 2 * (M : ℂ) - Q w ≠ 0 := by
    intro w hw h0
    have hre_eq : (2 * (M : ℂ) - Q w).re = 0 := by rw [h0, Complex.zero_re]
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero] at hre_eq
    linarith [hre w hw]
  have hΦ_le_one : ∀ w ∈ Metric.closedBall (0 : ℂ) R, ‖Φ w‖ ≤ 1 := by
    intro w hw
    have hden_pos : 0 < ‖2 * (M : ℂ) - Q w‖ := norm_pos_iff.2 (hden_ne w hw)
    dsimp [Φ]
    rw [norm_div, div_le_one hden_pos]
    have hdiff_sq : ‖2 * (M : ℂ) - Q w‖ ^ 2 - ‖Q w‖ ^ 2 = 4 * M * (M - (Q w).re) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hnonneg : 0 ≤ 4 * M * (M - (Q w).re) := by
      have h1 : 1 ≤ M - (Q w).re := by linarith [hre w hw]
      nlinarith
    have hsq : ‖Q w‖ ^ 2 ≤ ‖2 * (M : ℂ) - Q w‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (Q w), norm_nonneg (2 * (M : ℂ) - Q w)]
  have hQ_diff : Differentiable ℂ Q := hP.sub_const (P 0)
  have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball (0 : ℂ) R) := by
    intro w hw
    exact ((hQ_diff w).div ((differentiable_const _).sub hQ_diff w)
      (hden_ne w (Metric.ball_subset_closedBall hw))).differentiableWithinAt
  have hΦ_zero : Φ 0 = 0 := by simp [Φ, Q]
  have hΦ_maps : Set.MapsTo Φ (Metric.ball (0 : ℂ) R) (Metric.closedBall (Φ 0) 1) := by
    intro w hw
    rw [hΦ_zero, mem_closedBall_zero_iff]
    exact hΦ_le_one w (Metric.ball_subset_closedBall hw)
  intro z hz
  have hschwarz : ‖Φ z‖ ≤ (1 / R) * ‖z‖ := by
    simpa [hΦ_zero, dist_zero_right] using
      Complex.dist_le_div_mul_dist_of_mapsTo_ball hΦ_diff hΦ_maps hz
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R := Metric.ball_subset_closedBall hz
  have hden_z : 2 * (M : ℂ) - Q z ≠ 0 := hden_ne z hz_cb
  have hid : (1 + Φ z) * Q z = 2 * (M : ℂ) * Φ z := by
    dsimp [Φ]
    field_simp [hden_z]
    ring
  have h1_sub : 1 - ‖Φ z‖ ≤ ‖1 + Φ z‖ := by
    calc 1 - ‖Φ z‖ = ‖(1 : ℂ)‖ - ‖-Φ z‖ := by simp
      _ ≤ ‖(1 : ℂ) - (-Φ z)‖ := norm_sub_norm_le _ _
      _ = ‖1 + Φ z‖ := by ring_nf
  have hprod_norm : (1 - ‖Φ z‖) * ‖Q z‖ ≤ 2 * M * ‖Φ z‖ := by
    calc (1 - ‖Φ z‖) * ‖Q z‖ ≤ ‖1 + Φ z‖ * ‖Q z‖ :=
          mul_le_mul_of_nonneg_right h1_sub (norm_nonneg _)
      _ = ‖(1 + Φ z) * Q z‖ := (norm_mul _ _).symm
      _ = ‖2 * (M : ℂ) * Φ z‖ := by rw [hid]
      _ = 2 * M * ‖Φ z‖ := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg hM.le]
  have hR_mul : (R - ‖z‖) * ‖Q z‖ ≤ 2 * M * ‖z‖ := by
    have h1 : 1 - (1 / R) * ‖z‖ ≤ 1 - ‖Φ z‖ := by linarith
    have h2 : (1 - (1 / R) * ‖z‖) * ‖Q z‖ ≤ 2 * M * ((1 / R) * ‖z‖) :=
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
        (hprod_norm.trans (mul_le_mul_of_nonneg_left hschwarz (by positivity)))
    have h3 := mul_le_mul_of_nonneg_left h2 hR.le
    have hR_ne : R ≠ 0 := hR.ne'
    have hR_lhs : R * ((1 - (1 / R) * ‖z‖) * ‖Q z‖) = (R - ‖z‖) * ‖Q z‖ := by
      field_simp [hR_ne]
    have hR_rhs : R * (2 * M * ((1 / R) * ‖z‖)) = 2 * M * ‖z‖ := by
      field_simp [hR_ne]
    linarith
  exact hR_mul

private lemma affine_of_entire_re_linear_upper_bound {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    (hre : ∃ A₀ A₁ : ℝ, 0 ≤ A₁ ∧ ∀ z : ℂ, (P z).re ≤ A₀ + A₁ * ‖z‖) :
    ∃ K₂ : ℂ, ∀ z : ℂ, P z = P 0 + K₂ * z := by
  obtain ⟨A₀, A₁, hA₁, hre_le⟩ := hre
  let B₀ : ℝ := max (A₀ - (P 0).re) 0 + A₁ + 1
  let B₁ : ℝ := 2 * A₁
  have hB₀ : 0 < B₀ := by
    have : 0 ≤ max (A₀ - (P 0).re) 0 := le_max_right _ _
    dsimp [B₀]
    linarith
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; linarith
  have hP_lin : ∀ z : ℂ, ‖P z - P 0‖ ≤ 2 * (B₀ + B₁ * ‖z‖) := by
    intro z
    let R : ℝ := 2 * ‖z‖ + 1
    have hR : 0 < R := by dsimp [R]; linarith [norm_nonneg z]
    let M : ℝ := B₀ + B₁ * ‖z‖
    have hM : 0 < M := by dsimp [M]; nlinarith [norm_nonneg z]
    have hre_disk : ∀ w ∈ Metric.closedBall (0 : ℂ) R, (P w - P 0).re ≤ M - 1 := by
      intro w hw
      rw [mem_closedBall_zero_iff] at hw
      have hw_re : (P w - P 0).re ≤ (A₀ - (P 0).re) + A₁ * R := by
        rw [Complex.sub_re]
        have h1 := hre_le w
        have h2 : A₁ * ‖w‖ ≤ A₁ * R := mul_le_mul_of_nonneg_left hw hA₁
        linarith
      have hmax : A₀ - (P 0).re ≤ max (A₀ - (P 0).re) 0 := le_max_left _ _
      dsimp [M, B₀, B₁, R] at *
      linarith
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      dsimp [R]
      linarith [norm_nonneg z]
    have hbc := borel_caratheodory_disk_bound hP hR hM hre_disk z hz_ball
    have hR_sub : R - ‖z‖ = ‖z‖ + 1 := by dsimp [R]; ring
    rw [hR_sub] at hbc
    have hpos1 : 0 < ‖z‖ + 1 := by linarith [norm_nonneg z]
    have hdiv : ‖P z - P 0‖ ≤ 2 * M * (‖z‖ / (‖z‖ + 1)) := by
      rw [mul_div_assoc', le_div_iff₀ hpos1]
      linarith
    have hfrac : ‖z‖ / (‖z‖ + 1) ≤ 1 := by
      rw [div_le_one hpos1]
      linarith
    calc ‖P z - P 0‖ ≤ 2 * M * (‖z‖ / (‖z‖ + 1)) := hdiv
      _ ≤ 2 * M * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 2 * (B₀ + B₁ * ‖z‖) := by dsimp [M]; ring
  let g : ℂ → ℂ := dslope P 0
  have hg_diff : Differentiable ℂ g := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 hP.differentiableOn
  let D : ℝ := 2 * B₀ + 2 * B₁
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hg_bd : ∀ z : ℂ, ‖g z‖ ≤ D := by
    intro z
    let R : ℝ := max 1 (‖z‖ + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hsph : ∀ w ∈ frontier (Metric.ball (0 : ℂ) R), ‖g w‖ ≤ D := by
      intro w hw
      have hw_sph : w ∈ Metric.sphere (0 : ℂ) R := frontier_ball_subset_sphere hw
      have hw_norm : ‖w‖ = R := mem_sphere_zero_iff_norm.1 hw_sph
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      have hgw : g w = w⁻¹ • (P w - P 0) := by
        dsimp [g]
        rw [dslope_of_ne P hw_ne, slope_def_field, sub_zero, div_eq_inv_mul]
      rw [hgw, norm_smul, norm_inv, hw_norm]
      have hPw : ‖P w - P 0‖ ≤ 2 * (B₀ + B₁ * R) := by
        have h := hP_lin w
        rwa [hw_norm] at h
      have h1 : R⁻¹ * ‖P w - P 0‖ ≤ R⁻¹ * (2 * (B₀ + B₁ * R)) :=
        mul_le_mul_of_nonneg_left hPw (inv_nonneg.2 hR_pos.le)
      have hR_ne : R ≠ 0 := hR_pos.ne'
      have h2 : R⁻¹ * (2 * (B₀ + B₁ * R)) = 2 * B₀ / R + 2 * B₁ := by
        field_simp [hR_ne]
      have h3 : 2 * B₀ / R ≤ 2 * B₀ := div_le_self (by positivity) hR1
      dsimp [D]
      linarith
    have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) R) := by
      rw [closure_ball (0 : ℂ) hR_pos.ne', mem_closedBall_zero_iff]
      have : ‖z‖ + 1 ≤ R := le_max_right _ _
      linarith
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hg_diff.diffContOnCl hsph hz_cl
  have hg_bounded_range : Bornology.IsBounded (Set.range g) := by
    refine isBounded_iff_forall_norm_le.2 ⟨D, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hg_bd z
  refine ⟨deriv P 0, fun z ↦ ?_⟩
  have hconst : g z = g 0 := hg_diff.apply_eq_apply_of_bounded hg_bounded_range z 0
  have hg0 : g 0 = deriv P 0 := dslope_same P 0
  rw [hg0] at hconst
  have hsub_eq : z * g z = P z - P 0 := by
    simpa [g, smul_eq_mul] using sub_smul_dslope P 0 z
  rw [hconst] at hsub_eq
  calc P z = P 0 + (P z - P 0) := by ring
    _ = P 0 + z * deriv P 0 := by rw [← hsub_eq]
    _ = P 0 + deriv P 0 * z := by ring

public section

/-- **Hadamard order-1 quotient factorization**: if `G, f : ℂ → ℂ` are entire functions with
`f 0 ≠ 0`, `G` of exponential type `‖G z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖)`, `G` and `f` sharing the
exact same zeros with equal analytic multiplicities, and `‖f z‖ ≥ Real.exp (-c * r)` on a circle
`‖z‖ = r` in every interval `[R, R + 1]` (`R ≥ R₀`), then `G z = K₁ * Complex.exp (K₂ * z) * f z`
for some `K₁, K₂ : ℂ` with `K₁ ≠ 0`. -/
theorem hadamard_order_one_quotient {G f : ℂ → ℂ}
    (hG_diff : Differentiable ℂ G)
    (hG_exp : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ z : ℂ, ‖G z‖ ≤ C₁ * Real.exp (C₂ * ‖z‖))
    (hf_diff : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0)
    (hzeros : ∀ z : ℂ, G z = 0 ↔ f z = 0)
    (hord : ∀ z : ℂ, G z = 0 → analyticOrderAt G z = analyticOrderAt f z)
    (hlower : ∃ (c : ℝ) (R₀ : ℝ), 0 < c ∧ 0 < R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∃ r : ℝ, R ≤ r ∧ r ≤ R + 1 ∧
        ∀ z : ℂ, ‖z‖ = r → Real.exp (-c * r) ≤ ‖f z‖) :
    ∃ K₁ K₂ : ℂ, K₁ ≠ 0 ∧ ∀ z : ℂ, G z = K₁ * Complex.exp (K₂ * z) * f z := by
  obtain ⟨E, hE_diff, hE_ne, hprod⟩ :=
    exists_entire_nonvanishing_quotient hG_diff hf_diff hf0 hzeros hord
  obtain ⟨C₃, C₄, hC₃, hC₄, hE_exp⟩ :=
    exists_exp_bound_of_quotient hG_exp hlower hE_diff hprod
  obtain ⟨P, hP_diff, hexp_P⟩ := exists_entire_log_of_nonvanishing hE_diff hE_ne
  have hP_re : ∀ z : ℂ, (P z).re ≤ Real.log C₃ + C₄ * ‖z‖ := by
    intro z
    have hnorm : Real.exp (P z).re ≤ C₃ * Real.exp (C₄ * ‖z‖) := by
      rw [← Complex.norm_exp, hexp_P z]
      exact hE_exp z
    have hlog := Real.log_le_log (Real.exp_pos _) hnorm
    rw [Real.log_exp, Real.log_mul hC₃.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    exact hlog
  obtain ⟨K₂, hP_aff⟩ :=
    affine_of_entire_re_linear_upper_bound hP_diff ⟨Real.log C₃, C₄, hC₄, hP_re⟩
  refine ⟨Complex.exp (P 0), K₂, Complex.exp_ne_zero _, fun z ↦ ?_⟩
  rw [hprod z, ← hexp_P z, hP_aff z, Complex.exp_add]

end

end Papers.arxiv_2308_07585
