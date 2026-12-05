module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexander Domoshnitsky,
   John Ioannis Stavroulakis, "Semicycles and correlated asymptotics of oscillatory solutions to
   second-order delay differential equations", arXiv:2306.13228 (v1),
   https://arxiv.org/abs/2306.13228, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127875. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2306_13228.Ascent

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Semicycle-Length Boundedness, Decay Criteria, and Constant-Delay Spectral Example

This module establishes the main boundedness and decay-to-zero criteria for oscillatory solutions
of $x''(t) + p(t) x(t - \tau(t)) = 0$ with $\mathrm{ess\,sup}_{t \in \mathbb{R}} |p(t)| \le 1$
under upper bounds on semicycle lengths, together with the constant-delay spectral illustration
$x''(t) + x(t - 4) = 0$. All declarations are proved under standard Lean axioms.

## Main declarations

- `abs_le_max_init_of_semicycle_le`, `bounded_of_semicycle_threshold`,
  `bounded_of_semicycle_le_threshold`, `bounded_of_semicycle_lt_pi_zero_delay`,
  `isBounded_of_semicycle_threshold`, `isBounded_of_semicycle_le_threshold`,
  `isBounded_of_semicycle_lt_pi_zero_delay`: zero-anchored amplitude bound and global boundedness
  when semicycle lengths satisfy $b - a \le \Psi(1, \tau_m) + \vartheta_{\tau_m}$ (for
  $\tau_m > 0$) or $b - a < \pi$ (for $\tau_m = 0$).
- `tendsto_zero_of_semicycle_lt_const`: exponential convergence $x(t) \to 0$ when semicycle
  lengths satisfy $b - a < c < \Psi(1, \tau_m) + \vartheta_{\tau_m}$.
- `ascentPsi_one_add_delayFirstZero_four`, `IsDelayFourCharRoot`,
  `isDelayFourCharRoot_iff_lambertW`, `delayFourEigenRe`, `delayFourEigenIm`,
  `two_mul_sqrt_two_lt_semicycle_of_re_pos`, `re_neg_and_tendsto_zero_of_semicycle_lt`,
  `exists_delayFourCharRoot_principal_branch`, `exists_delayFourCharRoot_stable_branch`,
  `exists_delayFourCharRoot_four_stable_branches`: spectral analysis of $x''(t) + x(t - 4) = 0$
  and existence of unstable principal-branch and stable higher-branch eigenvalues.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.13228v1`):

- `\label{Theorem10.41}`, `\label{9.46}`, `\label{10.21}` (`main.tex:1068–1152`):
  `abs_le_max_init_of_semicycle_le`, `bounded_of_semicycle_le_threshold`,
  `bounded_of_semicycle_lt_pi_zero_delay`, `bounded_of_semicycle_threshold`, and
  `tendsto_zero_of_semicycle_lt_const`.
- `\label{7.43}` (`main.tex:1456–1508`): `ascentPsi_one_add_delayFirstZero_four`,
  `IsDelayFourCharRoot`, `isDelayFourCharRoot_iff_lambertW`, `delayFourEigenRe`,
  `delayFourEigenIm`, `two_mul_sqrt_two_lt_semicycle_of_re_pos`,
  `re_neg_and_tendsto_zero_of_semicycle_lt`, `exists_delayFourCharRoot_principal_branch`,
  `exists_delayFourCharRoot_stable_branch`, and `exists_delayFourCharRoot_four_stable_branches`.
-/

public section

namespace Papers.arxiv_2306_13228

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Private semicycle-bound, descent, and breakout helpers -/

private lemma eqOn_zero_of_eqOn_init_left {p τ x : ℝ → ℝ} {s ξ : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hξ : s + delayFirstZero (maxDelay τ s) ≤ ξ)
    (hzero : ∀ t ∈ Icc (ξ - maxDelay τ s - delayFirstZero (maxDelay τ s)) ξ, x t = 0) :
    ∀ u ≥ ξ, x u = 0 := by
  set Δ := maxDelay τ s
  set θ := delayFirstZero Δ
  have hΔ : 0 ≤ Δ := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr (by norm_num)).trans_le (sqrt_two_le_delayFirstZero hΔ)
  have hsξ : s ≤ ξ := by dsimp only [θ] at hξ; linarith
  have hs0ξ : s - Δ < ξ := by linarith
  have hx_ξ : IsDelayEqSolFrom p τ x ξ := hx.mono hsξ
  have hτξ_le : maxDelay τ ξ ≤ Δ := maxDelay_anti hx.memLp_delay hx.delay_nonneg hsξ
  have hτξ_nn : 0 ≤ maxDelay τ ξ := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg ξ
  have h_init : EqOn x (fun _ ↦ 0) (Icc (ξ - maxDelay τ ξ) ξ) := fun t ht ↦
    hzero t ⟨by dsimp only [θ, Δ]; linarith [ht.1, hτξ_le], ht.2⟩
  have hd_two : HasDerivAt x (deriv x ξ) ξ :=
    (hx.hasDerivAt_of_gt hs0ξ).deriv ▸ hx.hasDerivAt_of_gt hs0ξ
  have hd_lt1 : HasDerivWithinAt x (deriv x ξ) (Iio ξ) ξ := hd_two.hasDerivWithinAt
  have hd_lt0 : HasDerivWithinAt x 0 (Iio ξ) ξ :=
    ((hasDerivAt_const ξ (0 : ℝ)).hasDerivWithinAt (s := Iio ξ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith : ξ - Δ - θ < ξ)) fun u hu ↦
        hzero u ⟨hu.1.le, hu.2.le⟩)
      (hzero ξ ⟨by dsimp only [θ, Δ]; linarith, le_rfl⟩)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : ξ ∉ Iio ξ)] at hd_lt1 hd_lt0
  have hdξ0 : deriv x ξ = 0 := tendsto_nhds_unique hd_lt1 hd_lt0
  have hdw : derivWithin x (Ici (ξ - maxDelay τ ξ)) ξ =
      derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici (ξ - maxDelay τ ξ)) ξ := by
    have h1 := (hd_two.hasDerivWithinAt (s := Ici (ξ - maxDelay τ ξ))).derivWithin
      (uniqueDiffOn_Ici _ ξ (mem_Ici.mpr (sub_le_self ξ hτξ_nn)))
    have h2 := (hasDerivWithinAt_const ξ (Ici (ξ - maxDelay τ ξ)) (0 : ℝ)).derivWithin
      (uniqueDiffOn_Ici _ ξ (mem_Ici.mpr (sub_le_self ξ hτξ_nn)))
    rw [h1, h2, hdξ0]
  have heq := hx_ξ.eqOn_of_eqOn_init
    (isDelayEqSolFrom_zero hx.memLp_p hx.memLp_delay hx.delay_nonneg ξ) h_init hdw
  intro u hu
  exact heq (mem_Ici.mpr (by linarith))

private lemma exists_breakout_semicycle {p τ x : ℝ → ℝ} {s ξ B u₀ : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hξ : s + delayFirstZero (maxDelay τ s) ≤ ξ) (hxξ : x ξ = 0)
    (hB : 0 < B) (hu₀_gt : ξ < u₀) (hu₀ : B < |x u₀|) :
    ∃ a b, ξ ≤ a ∧ IsSemicycleFrom x s a b ∧ (∀ t ∈ Ioi ξ ∩ Iic a, |x t| ≤ B) ∧
      B < sSup ((fun t ↦ |x t|) '' Icc a b) := by
  set Δ := maxDelay τ s
  set θ := delayFirstZero Δ
  have hΔ : 0 ≤ Δ := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr (by norm_num)).trans_le (sqrt_two_le_delayFirstZero hΔ)
  have hsξ : s ≤ ξ := by dsimp only [θ] at hξ; linarith
  have hs0ξ : s - Δ < ξ := by linarith
  let S : Set ℝ := {u ∈ Ioi ξ | B < |x u|}
  have hS_ne : S.Nonempty := ⟨u₀, hu₀_gt, hu₀⟩
  have hS_bdd : BddBelow S := ⟨ξ, fun _ hu ↦ hu.1.le⟩
  set ψ := sInf S
  have hξ_cont : ContinuousAt (fun t ↦ |x t|) ξ :=
    (hx.continuousOn.continuousAt (Ici_mem_nhds hs0ξ)).abs
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hξ_cont B hB
  have hξ_lt_ψ : ξ < ψ := by
    refine lt_of_lt_of_le (lt_add_of_pos_right ξ hδ₁_pos) (le_csInf hS_ne fun t ht ↦ ?_)
    by_contra! hlt
    have hdist : dist t ξ < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith
    have hlt_B := hδ₁ hdist
    rw [Real.dist_eq, hxξ, abs_zero, sub_zero, abs_of_nonneg (abs_nonneg _)] at hlt_B
    linarith [ht.2]
  have hψ_cont : ContinuousAt (fun t ↦ |x t|) ψ :=
    (hx.continuousOn.continuousAt (Ici_mem_nhds (hs0ξ.trans hξ_lt_ψ))).abs
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hψ_cont (B / 2) (half_pos hB)
  obtain ⟨u₁, hu₁, hu₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right ψ hδ₂_pos)
  have hψ_le_u₁ : ψ ≤ u₁ := csInf_le hS_bdd hu₁
  have hψ_ne : x ψ ≠ 0 := by
    have hdist : dist u₁ ψ < δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hψ_le_u₁)]; linarith
    have hlt_half := hδ₂ hdist
    rw [Real.dist_eq] at hlt_half
    have hpos : 0 < |x ψ| := by linarith [(abs_lt.mp hlt_half).2, hu₁.2]
    exact abs_pos.mp hpos
  have hx_cont_s : ContinuousOn x (Ici s) :=
    hx.continuousOn.mono (Ici_subset_Ici.mpr (sub_le_self s hΔ))
  obtain ⟨a, b, hξa, hψ_ioo, hsem⟩ :=
    exists_isSemicycleFrom_of_ne_zero hx_cont_s hosc hsξ hxξ hξ_lt_ψ hψ_ne
  obtain ⟨u₂, hu₂, hu₂_lt⟩ := exists_lt_of_csInf_lt hS_ne hψ_ioo.2
  have hu₂_mem : u₂ ∈ Icc a b := ⟨hψ_ioo.1.le.trans (csInf_le hS_bdd hu₂), hu₂_lt.le⟩
  have hbdd_ab : BddAbove ((fun t ↦ |x t|) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn
      (hx_cont_s.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hsem.le))).abs).bddAbove
  refine ⟨a, b, hξa, hsem, fun t ht ↦ ?_, hu₂.2.trans_le (le_csSup hbdd_ab ⟨u₂, hu₂_mem, rfl⟩)⟩
  by_contra! hgt
  have hle : ψ ≤ t := csInf_le hS_bdd ⟨ht.1, hgt⟩
  have hta : t ≤ a := ht.2
  have haψ : a < ψ := hψ_ioo.1
  linarith

private lemma mul_delayCos_extremum_ge {p τ x : ℝ → ℝ} {s ξ a b w M₀ M₁ : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hp : essSup (fun t ↦ |p t|) volume ≤ 1)
    (hξ : s + delayFirstZero (maxDelay τ s) ≤ ξ) (hξa : ξ ≤ a) (hxb : x b = 0)
    (hw_mem : w ∈ Ioo a b) (hw_eq : |x w| = M₁)
    (h_hist_a : ∀ t ∈ Icc (ξ - maxDelay τ s - delayFirstZero (maxDelay τ s)) a, |x t| ≤ M₀)
    (h_ab : ∀ t ∈ Icc a b, |x t| ≤ M₁) (hw_ge : b - delayFirstZero (maxDelay τ s) ≤ w) :
    M₁ ≤ max M₀ M₁ * delayCos (maxDelay τ s) (delayFirstZero (maxDelay τ s) - (b - w)) := by
  set Δ := maxDelay τ s
  set θ := delayFirstZero Δ
  have hΔ : 0 ≤ Δ := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr (by norm_num)).trans_le (sqrt_two_le_delayFirstZero hΔ)
  have hs_le : s ≤ b - θ := by dsimp only [θ, Δ] at hξ; linarith [hw_mem.1, hw_mem.2]
  have hz : IsDelayEqSolFrom (fun t ↦ p (t + (b - θ))) (fun t ↦ τ (t + (b - θ)))
      (fun t ↦ x (t + (b - θ))) 0 := by
    simpa [sub_self] using (hx.mono hs_le).shift (b - θ)
  have hmax_sh : maxDelay (fun t ↦ τ (t + (b - θ))) 0 = maxDelay τ (b - θ) := by
    simpa [zero_add] using maxDelay_shift τ (b - θ) 0
  have hτ_le : maxDelay (fun t ↦ τ (t + (b - θ))) 0 ≤ Δ := by
    rw [hmax_sh]; exact maxDelay_anti hx.memLp_delay hx.delay_nonneg hs_le
  have hτ_nn : 0 ≤ maxDelay (fun t ↦ τ (t + (b - θ))) 0 :=
    maxDelay_nonneg hz.memLp_delay hz.delay_nonneg 0
  have hz_zero : x (θ + (b - θ)) = 0 := by rwa [show θ + (b - θ) = b by ring]
  have ht_mem : w - (b - θ) ∈ Icc 0 θ := by
    dsimp only [θ] at hw_ge; exact ⟨by linarith, by linarith [hw_mem.2]⟩
  have hub := abs_le_max_mul_delayCos hΔ hz (by rwa [essSup_abs_shift]) hτ_le hz_zero
    (w - (b - θ)) ht_mem
  have hsup_le : sSup ((fun u ↦ |x (u + (b - θ))|) ''
      Icc (-maxDelay (fun t ↦ τ (t + (b - θ))) 0) 0) ≤ max M₀ M₁ := by
    refine csSup_le ((nonempty_Icc.mpr (neg_nonpos.mpr hτ_nn)).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    rcases le_or_gt (u + (b - θ)) a with hua | hua
    · have hu_mem : u + (b - θ) ∈ Icc (ξ - Δ - θ) a :=
        ⟨by linarith [hu.1, hτ_le, hw_mem.1, hw_mem.2], hua⟩
      exact (h_hist_a _ hu_mem).trans (le_max_left _ _)
    · have hu_mem : u + (b - θ) ∈ Icc a b := ⟨hua.le, by linarith [hu.2, hθ_pos]⟩
      exact (h_ab _ hu_mem).trans (le_max_right _ _)
  have hw_shift : x (w - (b - θ) + (b - θ)) = x w := by congr 1; ring
  have harg : w - (b - θ) = θ - (b - w) := by ring
  rw [hw_shift, hw_eq, harg] at hub
  exact hub.trans (mul_le_mul_of_nonneg_right hsup_le
    (delayCos_nonneg_of_le_delayFirstZero hΔ (by linarith [ht_mem.2])))

/-! ### Zero-anchored bound and global boundedness -/

/-- **Zero-anchored amplitude bound**: if $x$ is an oscillatory solution of
$x''(t) + p(t) x(t - \tau(t)) = 0$ on $[s, +\infty)$ with $\mathrm{ess\,sup} |p| \le 1$,
$x(\xi) = 0$ for some $\xi \ge s + \vartheta_{\tau_m}$, and every semicycle $[a, b]$ with
$a \ge \xi$ satisfies $b - a \le \Psi(1, \tau_m) + \vartheta_{\tau_m}$ (when $\tau_m > 0$) or
$b - a < \pi$ (when $\tau_m = 0$), then
$|x(u)| \le \max_{[\xi - \tau_m - \vartheta_{\tau_m}, \xi]} |x|$ for all $u \ge \xi$. -/
theorem abs_le_max_init_of_semicycle_le {p τ x : ℝ → ℝ} {s ξ : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1)
    (hξ : s + delayFirstZero (maxDelay τ s) ≤ ξ) (hxξ : x ξ = 0)
    (hsem : if 0 < maxDelay τ s then
      ∀ a b, ξ ≤ a → IsSemicycleFrom x s a b →
        b - a ≤ ascentPsi 1 (maxDelay τ s) + delayFirstZero (maxDelay τ s)
    else ∀ a b, ξ ≤ a → IsSemicycleFrom x s a b → b - a < Real.pi) :
    ∀ u ≥ ξ, |x u| ≤
      sSup ((fun t ↦ |x t|) '' Icc (ξ - maxDelay τ s - delayFirstZero (maxDelay τ s)) ξ) := by
  set Δ := maxDelay τ s
  set θ := delayFirstZero Δ
  set M₀ := sSup ((fun t ↦ |x t|) '' Icc (ξ - Δ - θ) ξ)
  have hΔ : 0 ≤ Δ := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr (by norm_num)).trans_le (sqrt_two_le_delayFirstZero hΔ)
  have hIcc_cont : ContinuousOn (fun t ↦ |x t|) (Icc (ξ - Δ - θ) ξ) :=
    (hx.continuousOn.mono fun _ ht ↦ mem_Ici.mpr (by dsimp only [θ, Δ] at hξ; linarith [ht.1])).abs
  have hbdd_M₀ : BddAbove ((fun t ↦ |x t|) '' Icc (ξ - Δ - θ) ξ) :=
    (isCompact_Icc.image_of_continuousOn hIcc_cont).bddAbove
  have h_init_le : ∀ t ∈ Icc (ξ - Δ - θ) ξ, |x t| ≤ M₀ := fun t ht ↦
    le_csSup hbdd_M₀ ⟨t, ht, rfl⟩
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (x ξ)).trans (h_init_le ξ ⟨by linarith, le_rfl⟩)
  rcases hM₀_nn.eq_or_lt with hM₀_zero | hM₀_pos
  · have hzero : ∀ t ∈ Icc (ξ - Δ - θ) ξ, x t = 0 := fun t ht ↦
      abs_nonpos_iff.mp ((h_init_le t ht).trans hM₀_zero.symm.le)
    intro u hu
    rw [eqOn_zero_of_eqOn_init_left hx hξ hzero u hu, abs_zero]
    exact hM₀_nn
  · intro u hu
    rcases hu.eq_or_lt with rfl | hξu
    · rw [hxξ, abs_zero]; exact hM₀_nn
    · by_contra! hgt
      obtain ⟨a, b, hξa, hsem_ab, hle_ab_init, hM₁_gt⟩ :=
        exists_breakout_semicycle hx hosc hξ hxξ hM₀_pos hξu hgt
      set M₁ := sSup ((fun t ↦ |x t|) '' Icc a b)
      have hM₁_pos : 0 < M₁ := hM₀_pos.trans hM₁_gt
      have hcont_ab : ContinuousOn x (Icc a b) :=
        hx.continuousOn.mono fun _ ht ↦ mem_Ici.mpr (by linarith [ht.1, hsem_ab.le])
      have hdiff_ab : ∀ t ∈ Ioo a b, DifferentiableAt ℝ x t := fun t ht ↦
        (hx.hasDerivAt_of_gt (by linarith [ht.1, hsem_ab.le])).differentiableAt
      obtain ⟨w, hw_ioo, hw_sup, hw_le, _, _⟩ := hsem_ab.exists_first_extremum hcont_ab hdiff_ab
      have h_hist_a : ∀ t ∈ Icc (a - Δ - θ) a, |x t| ≤ M₀ := fun t ht ↦ by
        rcases le_or_gt t ξ with htξ | htξ
        · exact h_init_le t ⟨by linarith [ht.1], htξ⟩
        · exact hle_ab_init t ⟨htξ, ht.2⟩
      have h_hist_ξa : ∀ t ∈ Icc (ξ - Δ - θ) a, |x t| ≤ M₀ := fun t ht ↦ by
        rcases le_or_gt t ξ with htξ | htξ
        · exact h_init_le t ⟨ht.1, htξ⟩
        · exact hle_ab_init t ⟨htξ, ht.2⟩
      have hasc := ascentPsi_le_sub_of_isSemicycleFrom hΔ hx
        (by dsimp only [θ, Δ] at hξ; linarith) hp le_rfl hsem_ab h_hist_a
        (Ioo_subset_Icc_self hw_ioo) hw_sup
      have hdesc : θ ≤ b - w := by
        rcases lt_or_ge w (b - θ) with hlt | hge
        · linarith
        · have hmul := mul_delayCos_extremum_ge hx hp hξ hξa hsem_ab.eq_zero_right hw_ioo hw_sup
            h_hist_ξa (fun t ht ↦ (hw_le t ht).trans_eq hw_sup) hge
          rw [max_eq_right hM₁_gt.le] at hmul
          have hcos1 : 1 ≤ delayCos Δ (θ - (b - w)) := (le_mul_iff_one_le_right hM₁_pos).mp hmul
          by_contra! hbw
          have hlt1 : delayCos Δ (θ - (b - w)) < delayCos Δ 0 :=
            (strictAntiOn_delayCos hΔ) ⟨le_rfl, hθ_pos.le⟩
              ⟨by dsimp only [θ] at hge; linarith, by linarith [hw_ioo.2]⟩ (by linarith)
          rw [delayCos_zero hΔ] at hlt1
          linarith
      rcases hΔ.eq_or_lt with hΔ0 | hΔ_pos
      · have hpsi_pi : ascentPsi (M₀ / M₁) Δ = Real.pi / 2 := by
          rw [← hΔ0]; exact ascentPsi_zero_delay (div_pos hM₀_pos hM₁_pos)
        have hθ_pi : θ = Real.pi / 2 := by dsimp only [θ]; rw [← hΔ0, delayFirstZero_zero]
        split_ifs at hsem with h_if
        · linarith
        · linarith [hsem a b hξa hsem_ab]
      · have hrho_lt : M₀ / M₁ < 1 := (div_lt_one hM₁_pos).mpr hM₁_gt
        have hpsi_strict : ascentPsi 1 Δ < ascentPsi (M₀ / M₁) Δ :=
          strictAntiOn_ascentPsi_rho hΔ_pos (div_pos hM₀_pos hM₁_pos) (mem_Ioi.mpr zero_lt_one)
            hrho_lt
        split_ifs at hsem with h_if
        · linarith [hsem a b hξa hsem_ab]
        · exact absurd hΔ_pos h_if

/-- **Global boundedness under the unified semicycle threshold**: an oscillatory solution of
$x''(t) + p(t) x(t - \tau(t)) = 0$ on $[s, +\infty)$ with $\mathrm{ess\,sup} |p| \le 1$ is
bounded on $[s - \tau_m, +\infty)$ if every semicycle $[a, b]$ from $s$ satisfies
$b - a \le \Psi(1, \tau_m) + \vartheta_{\tau_m}$ (when $\tau_m > 0$) or $b - a < \pi$ (when
$\tau_m = 0$). -/
theorem bounded_of_semicycle_threshold {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1)
    (hsem : ∀ a b, IsSemicycleFrom x s a b →
      if 0 < maxDelay τ s then
        b - a ≤ ascentPsi 1 (maxDelay τ s) + delayFirstZero (maxDelay τ s)
      else b - a < Real.pi) :
    ∃ C, ∀ t ≥ s - maxDelay τ s, |x t| ≤ C := by
  set Δ := maxDelay τ s
  set θ := delayFirstZero Δ
  have hΔ : 0 ≤ Δ := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s
  have hθ_nn : 0 ≤ θ := delayFirstZero_nonneg hΔ
  obtain ⟨ξ, hξ, hxξ⟩ := ((isOscillatoryFrom_iff x s).mp hosc) (s + θ) (by linarith)
  have hsem' : if 0 < Δ then
      ∀ a b, ξ ≤ a → IsSemicycleFrom x s a b → b - a ≤ ascentPsi 1 Δ + θ
    else ∀ a b, ξ ≤ a → IsSemicycleFrom x s a b → b - a < Real.pi := by
    split_ifs with hpos
    · intro a b _ hab; simpa [hpos] using hsem a b hab
    · intro a b _ hab; simpa [hpos] using hsem a b hab
  have htail := abs_le_max_init_of_semicycle_le hx hosc hp hξ hxξ hsem'
  have hsξ_le : s - Δ ≤ ξ := by linarith
  have hcont : ContinuousOn (fun t ↦ |x t|) (Icc (s - Δ) ξ) :=
    (hx.continuousOn.mono Icc_subset_Ici_self).abs
  have hbdd : BddAbove ((fun t ↦ |x t|) '' Icc (s - Δ) ξ) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  refine ⟨sSup ((fun t ↦ |x t|) '' Icc (s - Δ) ξ), fun t ht ↦ ?_⟩
  rcases le_or_gt t ξ with htξ | hξt
  · exact le_csSup hbdd ⟨t, ⟨ht, htξ⟩, rfl⟩
  · refine (htail t hξt.le).trans (csSup_le ((nonempty_Icc.mpr (by linarith)).image _) ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact le_csSup hbdd ⟨u, ⟨by linarith [hu.1], hu.2⟩, rfl⟩

/-- **Global boundedness for positive delay**: if $\tau_m(s) > 0$ and every semicycle $[a, b]$ from
$s$ satisfies $b - a \le \Psi(1, \tau_m) + \vartheta_{\tau_m}$, then $x$ is bounded on
$[s - \tau_m, +\infty)$. -/
theorem bounded_of_semicycle_le_threshold {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1) (hΔ : 0 < maxDelay τ s)
    (hsem : ∀ a b, IsSemicycleFrom x s a b →
      b - a ≤ ascentPsi 1 (maxDelay τ s) + delayFirstZero (maxDelay τ s)) :
    ∃ C, ∀ t ≥ s - maxDelay τ s, |x t| ≤ C :=
  bounded_of_semicycle_threshold hx hosc hp fun a b hab ↦ by
    split_ifs
    exact hsem a b hab

/-- **Global boundedness for zero tail delay**: if $\tau_m(s) = 0$ and every semicycle $[a, b]$
from $s$ satisfies $b - a < \pi$, then $x$ is bounded on $[s - \tau_m, +\infty)$. -/
theorem bounded_of_semicycle_lt_pi_zero_delay {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1) (hΔ : maxDelay τ s = 0)
    (hsem : ∀ a b, IsSemicycleFrom x s a b → b - a < Real.pi) :
    ∃ C, ∀ t ≥ s - maxDelay τ s, |x t| ≤ C :=
  bounded_of_semicycle_threshold hx hosc hp fun a b hab ↦ by
    split_ifs with hpos
    · linarith
    · exact hsem a b hab

private lemma isBounded_image_Ici_of_abs_le {x : ℝ → ℝ} {a : ℝ}
    (h : ∃ C, ∀ t ≥ a, |x t| ≤ C) : Bornology.IsBounded (x '' Ici a) := by
  obtain ⟨C, hC⟩ := h
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  simpa [Real.norm_eq_abs] using hC t ht

/-- `Bornology.IsBounded` form of `bounded_of_semicycle_threshold`. -/
theorem isBounded_of_semicycle_threshold {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1)
    (hsem : ∀ a b, IsSemicycleFrom x s a b →
      if 0 < maxDelay τ s then
        b - a ≤ ascentPsi 1 (maxDelay τ s) + delayFirstZero (maxDelay τ s)
      else b - a < Real.pi) :
    Bornology.IsBounded (x '' Ici (s - maxDelay τ s)) :=
  isBounded_image_Ici_of_abs_le (bounded_of_semicycle_threshold hx hosc hp hsem)

/-- `Bornology.IsBounded` form of `bounded_of_semicycle_le_threshold`. -/
theorem isBounded_of_semicycle_le_threshold {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1) (hΔ : 0 < maxDelay τ s)
    (hsem : ∀ a b, IsSemicycleFrom x s a b →
      b - a ≤ ascentPsi 1 (maxDelay τ s) + delayFirstZero (maxDelay τ s)) :
    Bornology.IsBounded (x '' Ici (s - maxDelay τ s)) :=
  isBounded_image_Ici_of_abs_le (bounded_of_semicycle_le_threshold hx hosc hp hΔ hsem)

/-- `Bornology.IsBounded` form of `bounded_of_semicycle_lt_pi_zero_delay`. -/
theorem isBounded_of_semicycle_lt_pi_zero_delay {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1) (hΔ : maxDelay τ s = 0)
    (hsem : ∀ a b, IsSemicycleFrom x s a b → b - a < Real.pi) :
    Bornology.IsBounded (x '' Ici (s - maxDelay τ s)) :=
  isBounded_image_Ici_of_abs_le (bounded_of_semicycle_lt_pi_zero_delay hx hosc hp hΔ hsem)

/-! ### Exponential decay to zero under strict semicycle-length gap -/

private lemma semicycle_contraction_step {p τ x : ℝ → ℝ} {s c ε ρ ξ M : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1)
    (hsem : ∀ a b, IsSemicycleFrom x s a b → b - a < c)
    (hε_pos : 0 < ε) (hε_lt : ε < delayFirstZero (maxDelay τ s))
    (hρ_gt : delayCos (maxDelay τ s) ε < ρ) (hρ_lt : ρ < 1)
    (hc_lt : c < ascentPsi (1 / ρ) (maxDelay τ s) + delayFirstZero (maxDelay τ s) - ε)
    (hξ : s + delayFirstZero (maxDelay τ s) ≤ ξ) (hxξ : x ξ = 0)
    (hM_nn : 0 ≤ M)
    (h_init : ∀ t ∈ Icc (ξ - maxDelay τ s - delayFirstZero (maxDelay τ s)) ξ, |x t| ≤ M) :
    ∀ u ≥ ξ, |x u| ≤ ρ * M := by
  set Δ := maxDelay τ s
  set θ := delayFirstZero Δ
  have hΔ : 0 ≤ Δ := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr (by norm_num)).trans_le (sqrt_two_le_delayFirstZero hΔ)
  have hcos_pos : 0 < delayCos Δ ε := delayCos_pos_of_lt_delayFirstZero hΔ hε_lt
  have hρ_pos : 0 < ρ := hcos_pos.trans hρ_gt
  rcases hM_nn.eq_or_lt with rfl | hM_pos
  · have hzero : ∀ t ∈ Icc (ξ - Δ - θ) ξ, x t = 0 := fun t ht ↦
      abs_nonpos_iff.mp (h_init t ht)
    intro u hu
    rw [eqOn_zero_of_eqOn_init_left hx hξ hzero u hu, abs_zero, mul_zero]
  · intro u hu
    rcases hu.eq_or_lt with rfl | hξu
    · rw [hxξ, abs_zero]; positivity
    · by_contra! hgt
      obtain ⟨a, b, hξa, hsem_ab, hle_ab_init, hM₁_gt⟩ :=
        exists_breakout_semicycle hx hosc hξ hxξ (mul_pos hρ_pos hM_pos) hξu hgt
      set M₁ := sSup ((fun t ↦ |x t|) '' Icc a b)
      have hM₁_pos : 0 < M₁ := (mul_pos hρ_pos hM_pos).trans hM₁_gt
      have hcont_ab : ContinuousOn x (Icc a b) :=
        hx.continuousOn.mono fun _ ht ↦ mem_Ici.mpr (by linarith [ht.1, hsem_ab.le])
      have hdiff_ab : ∀ t ∈ Ioo a b, DifferentiableAt ℝ x t := fun t ht ↦
        (hx.hasDerivAt_of_gt (by linarith [ht.1, hsem_ab.le])).differentiableAt
      obtain ⟨w, hw_ioo, hw_sup, hw_le, _, _⟩ := hsem_ab.exists_first_extremum hcont_ab hdiff_ab
      have h_hist_a : ∀ t ∈ Icc (a - Δ - θ) a, |x t| ≤ M := fun t ht ↦ by
        rcases le_or_gt t ξ with htξ | htξ
        · exact h_init t ⟨by linarith [ht.1], htξ⟩
        · exact (hle_ab_init t ⟨htξ, ht.2⟩).trans (mul_le_of_le_one_left hM_pos.le hρ_lt.le)
      have h_hist_ξa : ∀ t ∈ Icc (ξ - Δ - θ) a, |x t| ≤ M := fun t ht ↦ by
        rcases le_or_gt t ξ with htξ | htξ
        · exact h_init t ⟨ht.1, htξ⟩
        · exact (hle_ab_init t ⟨htξ, ht.2⟩).trans (mul_le_of_le_one_left hM_pos.le hρ_lt.le)
      have hasc_raw := ascentPsi_le_sub_of_isSemicycleFrom hΔ hx
        (by dsimp only [θ, Δ] at hξ; linarith) hp le_rfl hsem_ab h_hist_a
        (Ioo_subset_Icc_self hw_ioo) hw_sup
      have hratio_lt : M / M₁ < 1 / ρ := by
        rw [div_lt_div_iff₀ hM₁_pos hρ_pos, one_mul]; linarith
      have hasc : ascentPsi (1 / ρ) Δ ≤ w - a :=
        (antitoneOn_ascentPsi_rho hΔ (div_pos hM_pos hM₁_pos) (one_div_pos.mpr hρ_pos)
          hratio_lt.le).trans hasc_raw
      have hdesc : θ - ε ≤ b - w := by
        rcases lt_or_ge w (b - θ) with hlt | hge
        · linarith
        · have hmul := mul_delayCos_extremum_ge hx hp hξ hξa hsem_ab.eq_zero_right hw_ioo hw_sup
            h_hist_ξa (fun t ht ↦ (hw_le t ht).trans_eq hw_sup) hge
          have hcos_lt : ρ < delayCos Δ (θ - (b - w)) := by
            rcases le_total M M₁ with hMM₁ | hM₁M
            · rw [max_eq_right hMM₁] at hmul
              have h1 : 1 ≤ delayCos Δ (θ - (b - w)) := (le_mul_iff_one_le_right hM₁_pos).mp hmul
              exact hρ_lt.trans_le h1
            · rw [max_eq_left hM₁M] at hmul
              have h2 : ρ * M < delayCos Δ (θ - (b - w)) * M := by
                rw [mul_comm (delayCos Δ (θ - (b - w))) M]; exact hM₁_gt.trans_le hmul
              exact lt_of_mul_lt_mul_right h2 hM_pos.le
          have hcos_gt : delayCos Δ ε < delayCos Δ (θ - (b - w)) := hρ_gt.trans hcos_lt
          by_contra! hbw
          have hanti : delayCos Δ (θ - (b - w)) ≤ delayCos Δ ε :=
            (strictAntiOn_delayCos hΔ).antitoneOn ⟨hε_pos.le, hε_lt.le⟩
              ⟨by dsimp only [θ] at hge; linarith, by linarith [hw_ioo.2]⟩
              (by linarith : ε ≤ θ - (b - w))
          linarith
      linarith [hsem a b hsem_ab]

/-- **Decay to zero under a uniform semicycle-length gap**: if $x$ is an oscillatory solution of
$x''(t) + p(t) x(t - \tau(t)) = 0$ on $[s, +\infty)$ with $\mathrm{ess\,sup} |p| \le 1$ whose
semicycles satisfy $b - a < c < \Psi(1, \tau_m) + \vartheta_{\tau_m}$ for a constant $c > 0$, then
$\lim_{t \to +\infty} x(t) = 0$. -/
theorem tendsto_zero_of_semicycle_lt_const {p τ x : ℝ → ℝ} {s c : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hosc : IsOscillatoryFrom x s)
    (hp : essSup (fun t ↦ |p t|) volume ≤ 1) (hc_pos : 0 < c)
    (hc_lt : c < ascentPsi 1 (maxDelay τ s) + delayFirstZero (maxDelay τ s))
    (hsem : ∀ a b, IsSemicycleFrom x s a b → b - a < c) :
    Tendsto x atTop (𝓝 0) := by
  set Δ := maxDelay τ s
  set θ := delayFirstZero Δ
  have hΔ : 0 ≤ Δ := maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s
  have hθ_pos : 0 < θ := (Real.sqrt_pos.mpr (by norm_num)).trans_le (sqrt_two_le_delayFirstZero hΔ)
  have hbdd_sol : ∃ C, ∀ t ≥ s - Δ, |x t| ≤ C := by
    refine bounded_of_semicycle_threshold hx hosc hp fun a b hab ↦ ?_
    split_ifs with hpos
    · exact (hsem a b hab).le.trans hc_lt.le
    · have hΔ0 : Δ = 0 := le_antisymm (not_lt.mp hpos) hΔ
      have hθ_pi : θ = Real.pi / 2 := by dsimp only [θ]; rw [hΔ0, delayFirstZero_zero]
      have hpi : ascentPsi 1 Δ + θ = Real.pi := by
        rw [hΔ0, ascentPsi_zero_delay zero_lt_one, hθ_pi]; ring
      exact (hsem a b hab).trans (hc_lt.trans_eq hpi)
  obtain ⟨C₀, hC₀⟩ := hbdd_sol
  let C := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hC : ∀ t ≥ s - Δ, |x t| ≤ C := fun t ht ↦ (hC₀ t ht).trans (le_max_left _ _)
  let δ := min c (ascentPsi 1 Δ + θ - c)
  have hδ_pos : 0 < δ := lt_min hc_pos (sub_pos.mpr hc_lt)
  have hδ_le : δ ≤ ascentPsi 1 Δ + θ - c := min_le_right _ _
  let ε := min (θ / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hθ_pos) (half_pos hδ_pos)
  have hε_lt_θ : ε < θ := (min_le_left _ _).trans_lt (half_lt_self hθ_pos)
  have hε_le_δ : ε ≤ δ / 2 := min_le_right _ _
  have hcos_pos : 0 < delayCos Δ ε := delayCos_pos_of_lt_delayFirstZero hΔ hε_lt_θ
  have hcos_lt1 : delayCos Δ ε < 1 := by
    simpa [delayCos_zero hΔ] using strictAntiOn_delayCos hΔ ⟨le_rfl, hθ_pos.le⟩
      ⟨hε_pos.le, hε_lt_θ.le⟩ hε_pos
  have hcont_inv : ContinuousAt (fun r ↦ ascentPsi (1 / r) Δ) 1 := by
    have h1 : ContinuousAt (fun r ↦ ascentPsi r Δ) 1 :=
      (continuousOn_ascentPsi_rho hΔ 1 (mem_Ioi.mpr zero_lt_one)).continuousAt
        (Ioi_mem_nhds zero_lt_one)
    exact h1.comp_of_eq (continuousAt_const.div continuousAt_id one_ne_zero) (by norm_num)
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_inv (δ / 2) (half_pos hδ_pos)
  let ρ := max ((delayCos Δ ε + 1) / 2) (1 - η / 2)
  have hρ_gt : delayCos Δ ε < ρ := (by linarith : delayCos Δ ε < (delayCos Δ ε + 1) / 2).trans_le
    (le_max_left _ _)
  have hρ_lt1 : ρ < 1 := max_lt (by linarith) (by linarith)
  have hρ_pos : 0 < ρ := hcos_pos.trans hρ_gt
  have hρ_dist : dist ρ 1 < η := by
    have hge : 1 - η / 2 ≤ ρ := le_max_right _ _
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ_lt1)]
    linarith
  have hpsi_gt : ascentPsi 1 Δ - δ / 2 < ascentPsi (1 / ρ) Δ := by
    have hdist := hη hρ_dist
    rw [Real.dist_eq, div_one] at hdist
    linarith [(abs_lt.mp hdist).1]
  have hc_gap : c < ascentPsi (1 / ρ) Δ + θ - ε := by linarith
  have hosc' : ∀ T ≥ s, ∃ ζ ≥ T, x ζ = 0 := (isOscillatoryFrom_iff x s).mp hosc
  let ZeroNode := {t : ℝ // s + θ ≤ t ∧ x t = 0}
  let z₀ : ZeroNode :=
    ⟨Classical.choose (hosc' (s + θ) (by linarith)),
     Classical.choose_spec (hosc' (s + θ) (by linarith))⟩
  let zStep : ZeroNode → ZeroNode := fun prev ↦
    let hnext := hosc' (prev.1 + Δ + θ) (by linarith [prev.2.1])
    ⟨Classical.choose hnext, by
      obtain ⟨hge, hx0⟩ := Classical.choose_spec hnext
      exact ⟨by linarith [prev.2.1], hx0⟩⟩
  let ζ : ℕ → ZeroNode := Nat.rec z₀ (fun _ prev ↦ zStep prev)
  have hζ_prop : ∀ n : ℕ, s + θ + (n : ℝ) * (Δ + θ) ≤ (ζ n).1 ∧
      (∀ u ≥ (ζ n).1, |x u| ≤ ρ ^ n * C) := by
    intro n; induction n with
    | zero =>
      refine ⟨by simpa using (ζ 0).2.1, fun u hu ↦ ?_⟩
      simpa using hC u (by linarith [(ζ 0).2.1])
    | succ n ih =>
      have hspec : (ζ n).1 + Δ + θ ≤ (ζ (n + 1)).1 ∧ x (ζ (n + 1)).1 = 0 := by
        change (ζ n).1 + Δ + θ ≤ (zStep (ζ n)).1 ∧ x (zStep (ζ n)).1 = 0
        have hs := Classical.choose_spec (hosc' ((ζ n).1 + Δ + θ) (by linarith [(ζ n).2.1]))
        exact ⟨hs.1, hs.2⟩
      have hge_lin : s + θ + ((n + 1 : ℕ) : ℝ) * (Δ + θ) ≤ (ζ (n + 1)).1 := by
        push_cast; linarith [ih.1, hspec.1]
      have h_init : ∀ t ∈ Icc ((ζ (n + 1)).1 - Δ - θ) (ζ (n + 1)).1, |x t| ≤ ρ ^ n * C :=
        fun t ht ↦ ih.2 t (by linarith [ht.1, hspec.1])
      have hcontr := semicycle_contraction_step hx hosc hp hsem hε_pos hε_lt_θ hρ_gt hρ_lt1
        hc_gap (ζ (n + 1)).2.1 (ζ (n + 1)).2.2
        (mul_nonneg (pow_nonneg hρ_pos.le n) hC_nn) h_init
      refine ⟨hge_lin, fun u hu ↦ ?_⟩
      simpa [pow_succ', mul_assoc] using hcontr u hu
  rw [Metric.tendsto_atTop]
  intro γ hγ
  have hpow : Tendsto (fun n : ℕ ↦ ρ ^ n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1).mul_const C
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow γ hγ
  refine ⟨(ζ N).1, fun u hu ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hpow_lt : ρ ^ N * C < γ := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hρ_pos.le N) hC_nn)] at h1
    exact h1
  exact ((hζ_prop N).2 u hu).trans_lt hpow_lt

/-! ### Constant-delay spectral example $x''(t) + x(t - 4) = 0$ -/

/-- Critical semicycle threshold for delay $\Delta = 4$:
$\Psi(1, 4) + \vartheta_4 = 2\sqrt{2}$. -/
theorem ascentPsi_one_add_delayFirstZero_four :
    ascentPsi 1 4 + delayFirstZero 4 = 2 * Real.sqrt 2 := by
  have h2 : 2 * Real.sqrt 2 ≤ (4 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h1 : Real.sqrt 2 ≤ (4 : ℝ) := by linarith [Real.sqrt_nonneg 2]
  rw [ascentPsi_one_of_two_mul_sqrt_two_le h2, delayFirstZero_eq_sqrt_two_of_le h1]
  ring

/-- Characteristic equation $z^2 + e^{-4z} = 0$ for $x''(t) + x(t - 4) = 0$. -/
def IsDelayFourCharRoot (z : ℂ) : Prop := z ^ 2 + Complex.exp (-4 * z) = 0

/-- Explicit unfolding formula for `IsDelayFourCharRoot`. -/
theorem isDelayFourCharRoot_def (z : ℂ) :
    IsDelayFourCharRoot z = (z ^ 2 + Complex.exp (-4 * z) = 0) := by rfl

/-- Simp characterization of `IsDelayFourCharRoot`. -/
@[simp, grind =]
theorem isDelayFourCharRoot_iff (z : ℂ) :
    IsDelayFourCharRoot z ↔ z ^ 2 + Complex.exp (-4 * z) = 0 := by rfl

/-- Lambert-$W$ characterization of `IsDelayFourCharRoot`:
$z^2 + e^{-4z} = 0 \iff 2z e^{2z} = \pm 2i$. -/
theorem isDelayFourCharRoot_iff_lambertW (z : ℂ) :
    IsDelayFourCharRoot z ↔
      (2 * z) * Complex.exp (2 * z) = 2 * Complex.I ∨
        (2 * z) * Complex.exp (2 * z) = -2 * Complex.I := by
  have hne : (4 : ℂ) * Complex.exp (4 * z) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hexp_sq : Complex.exp (4 * z) = Complex.exp (2 * z) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hexp_inv : Complex.exp (-4 * z) * Complex.exp (4 * z) = 1 := by
    rw [← Complex.exp_add, show -4 * z + 4 * z = 0 by ring, Complex.exp_zero]
  have hmul : z ^ 2 + Complex.exp (-4 * z) = 0 ↔
      ((2 * z) * Complex.exp (2 * z)) ^ 2 = (2 * Complex.I) ^ 2 := by
    rw [← mul_eq_zero_iff_right hne]
    have hlhs : (z ^ 2 + Complex.exp (-4 * z)) * (4 * Complex.exp (4 * z)) =
        ((2 * z) * Complex.exp (2 * z)) ^ 2 + 4 := by
      calc
        (z ^ 2 + Complex.exp (-4 * z)) * (4 * Complex.exp (4 * z))
            = 4 * z ^ 2 * Complex.exp (4 * z) +
                4 * (Complex.exp (-4 * z) * Complex.exp (4 * z)) := by ring
        _ = 4 * z ^ 2 * Complex.exp (2 * z) ^ 2 + 4 * 1 := by rw [hexp_inv, hexp_sq]
        _ = ((2 * z) * Complex.exp (2 * z)) ^ 2 + 4 := by ring
    have hrhs : (2 * Complex.I) ^ 2 = (-4 : ℂ) := by
      rw [mul_pow, Complex.I_sq]; norm_num
    rw [hlhs, hrhs, add_eq_zero_iff_eq_neg]
  rw [isDelayFourCharRoot_iff, hmul, sq_eq_sq_iff_eq_or_eq_neg]
  exact or_congr_right ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Complex conjugation preserves `IsDelayFourCharRoot`. -/
theorem IsDelayFourCharRoot.conj {z : ℂ} (hz : IsDelayFourCharRoot z) :
    IsDelayFourCharRoot (star z) := by
  rw [isDelayFourCharRoot_iff_lambertW] at hz ⊢
  have hstar : (2 * star z) * Complex.exp (2 * star z) =
      star ((2 * z) * Complex.exp (2 * z)) := by
    change (2 * starRingEnd ℂ z) * Complex.exp (2 * starRingEnd ℂ z) =
      starRingEnd ℂ ((2 * z) * Complex.exp (2 * z))
    rw [map_mul, ← Complex.exp_conj, map_mul, map_ofNat]
  rcases hz with h | h
  · right; rw [hstar, h]; simp
  · left; rw [hstar, h]; simp

/-- Every characteristic root of $x''(t) + x(t - 4) = 0$ has nonzero imaginary part. -/
theorem IsDelayFourCharRoot.im_ne_zero {z : ℂ} (hz : IsDelayFourCharRoot z) : z.im ≠ 0 := by
  intro him
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
  rw [isDelayFourCharRoot_iff, hz_eq] at hz
  have hre := congrArg Complex.re hz
  have hexp : Complex.exp (-4 * (z.re : ℂ)) = (Real.exp (-4 * z.re) : ℂ) := by
    rw [show -4 * (z.re : ℂ) = ((-4 * z.re : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  rw [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re, hexp, Complex.ofReal_re,
    Complex.zero_re] at hre
  linarith [sq_nonneg z.re, Real.exp_pos (-4 * z.re)]

/-- Every characteristic root of $x''(t) + x(t - 4) = 0$ has nonzero real part. -/
theorem IsDelayFourCharRoot.re_ne_zero {z : ℂ} (hz : IsDelayFourCharRoot z) : z.re ≠ 0 := by
  intro hre
  have hz_eq : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
  rw [isDelayFourCharRoot_iff, hz_eq] at hz
  have hexp : Complex.exp (-4 * ((z.im : ℂ) * Complex.I)) =
      (Real.cos (-4 * z.im) : ℂ) + (Real.sin (-4 * z.im) : ℂ) * Complex.I := by
    rw [show -4 * ((z.im : ℂ) * Complex.I) = ((-4 * z.im : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
  have hsq : ((z.im : ℂ) * Complex.I) ^ 2 = -((z.im ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  rw [hsq, hexp] at hz
  have hre_eq := congrArg Complex.re hz
  have him_eq := congrArg Complex.im hz
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.I_im, mul_one, sub_zero, Complex.zero_re, Complex.add_im, Complex.neg_im,
    Complex.ofReal_im, neg_zero, Complex.mul_im, add_zero, zero_add, Complex.zero_im]
    at hre_eq him_eq
  have hcos : Real.cos (4 * z.im) = z.im ^ 2 := by
    rw [show 4 * z.im = -(-4 * z.im) by ring, Real.cos_neg]; linarith
  have hsin : Real.sin (4 * z.im) = 0 := by
    rw [show 4 * z.im = -(-4 * z.im) by ring, Real.sin_neg]; linarith
  have hsq1 : (z.im ^ 2) ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (4 * z.im), hcos, hsin]
  have him_sq : z.im ^ 2 = 1 := by nlinarith [sq_nonneg z.im]
  have hsin4 : Real.sin 4 = 0 := by
    rcases sq_eq_one_iff.mp him_sq with h1 | hm1
    · simpa [h1] using hsin
    · simpa [hm1, Real.sin_neg] using hsin
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hlt_2pi : 4 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hsin_pos : 0 < Real.sin (4 - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub_pi, hsin4, neg_zero] at hsin_pos
  linarith

/-- Real part eigensolution $t \mapsto \mathrm{Re}(\exp(z t))$ of $x''(t) + x(t - 4) = 0$. -/
noncomputable def delayFourEigenRe (z : ℂ) (t : ℝ) : ℝ := (Complex.exp (z * t)).re

/-- Imaginary part eigensolution $t \mapsto \mathrm{Im}(\exp(z t))$ of $x''(t) + x(t - 4) = 0$. -/
noncomputable def delayFourEigenIm (z : ℂ) (t : ℝ) : ℝ := (Complex.exp (z * t)).im

/-- Explicit real-trigonometric formula for `delayFourEigenRe`. -/
theorem delayFourEigenRe_eq (z : ℂ) (t : ℝ) :
    delayFourEigenRe z t = Real.exp (z.re * t) * Real.cos (z.im * t) := by
  rw [delayFourEigenRe, Complex.exp_re]; simp

/-- Explicit real-trigonometric formula for `delayFourEigenIm`. -/
theorem delayFourEigenIm_eq (z : ℂ) (t : ℝ) :
    delayFourEigenIm z t = Real.exp (z.re * t) * Real.sin (z.im * t) := by
  rw [delayFourEigenIm, Complex.exp_im]; simp

private lemma hasDerivAt_cexp_mul (z : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (z * u)) (z * Complex.exp (z * t)) t := by
  have ht : HasDerivAt (fun u : ℝ ↦ z * (u : ℂ)) z t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
  simpa [mul_comm] using ht.cexp

private lemma delayFourEigen_isDelayEqSolFrom_aux (z : ℂ) (hz : IsDelayFourCharRoot z) :
    IsDelayEqSolFrom (fun _ ↦ 1) (fun _ ↦ 4) (delayFourEigenRe z) 0 ∧
      IsDelayEqSolFrom (fun _ ↦ 1) (fun _ ↦ 4) (delayFourEigenIm z) 0 := by
  have hmax : maxDelay (fun _ : ℝ ↦ (4 : ℝ)) 0 = 4 := maxDelay_const (by norm_num) 0
  let g₁ : ℝ → ℝ := fun t ↦ (z * Complex.exp (z * t)).re
  let g₂ : ℝ → ℝ := fun t ↦ (z * Complex.exp (z * t)).im
  have hg₁_d : ∀ t : ℝ, HasDerivAt (delayFourEigenRe z) (g₁ t) t := fun t ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_cexp_mul z t)
  have hg₂_d : ∀ t : ℝ, HasDerivAt (delayFourEigenIm z) (g₂ t) t := fun t ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_cexp_mul z t)
  have hg₁_c : Continuous g₁ :=
    Complex.continuous_re.comp (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))
  have hg₂_c : Continuous g₂ :=
    Complex.continuous_im.comp (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))
  have hsec : ∀ t : ℝ, z * (z * Complex.exp (z * t)) = -Complex.exp (z * ((t - 4 : ℝ) : ℂ)) :=
    fun t ↦ by
      have hsq : z ^ 2 = -Complex.exp (-4 * z) := eq_neg_of_add_eq_zero_left hz
      calc
        z * (z * Complex.exp (z * t)) = z ^ 2 * Complex.exp (z * t) := by ring
        _ = -Complex.exp (-4 * z) * Complex.exp (z * t) := by rw [hsq]
        _ = -Complex.exp (-4 * z + z * t) := by rw [neg_mul, Complex.exp_add]
        _ = -Complex.exp (z * ((t - 4 : ℝ) : ℂ)) := by push_cast; ring_nf
  have hg₁_dd : ∀ t : ℝ, HasDerivAt g₁ (-1 * delayFourEigenRe z (t - 4)) t := fun t ↦ by
    have hd : HasDerivAt g₁ (Complex.reCLM (z * (z * Complex.exp (z * t)))) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_cexp_mul z t).const_mul z)
    refine hd.congr_deriv ?_
    change (z * (z * Complex.exp (z * t))).re = -1 * (Complex.exp (z * ↑(t - 4))).re
    rw [hsec t, Complex.neg_re, neg_one_mul]
  have hg₂_dd : ∀ t : ℝ, HasDerivAt g₂ (-1 * delayFourEigenIm z (t - 4)) t := fun t ↦ by
    have hd : HasDerivAt g₂ (Complex.imCLM (z * (z * Complex.exp (z * t)))) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_cexp_mul z t).const_mul z)
    refine hd.congr_deriv ?_
    change (z * (z * Complex.exp (z * t))).im = -1 * (Complex.exp (z * ↑(t - 4))).im
    rw [hsec t, Complex.neg_im, neg_one_mul]
  have hbuild : ∀ (x x' : ℝ → ℝ),
      (∀ t : ℝ, HasDerivAt x (x' t) t) → Continuous x' →
      (∀ t : ℝ, HasDerivAt x' (-1 * x (t - 4)) t) →
      IsDelayEqSolFrom (fun _ ↦ 1) (fun _ ↦ 4) x 0 := by
    intro x x' hdx hx'c hdx'
    have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hdx t).continuousAt
    have hdw : ∀ t ∈ Ici (0 - maxDelay (fun _ : ℝ ↦ (4 : ℝ)) 0),
        derivWithin x (Ici (0 - maxDelay (fun _ : ℝ ↦ (4 : ℝ)) 0)) t = x' t := fun t ht ↦
      (hdx t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ t ht)
    refine (isDelayEqSolFrom_iff _ _ _ _).mpr
      ⟨memLp_top_const 1, memLp_top_const 4, fun _ ↦ by norm_num, fun b hb ↦ ?_, ?_⟩
    · have hsub : uIcc (0 - maxDelay (fun _ : ℝ ↦ (4 : ℝ)) 0) b ⊆ Ici (0 - maxDelay _ 0) :=
        uIcc_of_le hb ▸ Icc_subset_Ici_self
      exact ⟨(contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hdx t).differentiableAt,
          by simpa [funext fun t ↦ (hdx t).deriv] using hx'c⟩).contDiffOn
          |>.absolutelyContinuousOnInterval,
        (contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hdx' t).differentiableAt, by
          have : deriv x' = fun t ↦ -1 * x (t - 4) := funext fun t ↦ (hdx' t).deriv
          rw [this]; exact continuous_const.mul (hxc.comp (continuous_id.sub continuous_const))⟩)
          |>.contDiffOn.absolutelyContinuousOnInterval.congr fun t ht ↦ (hdw t (hsub ht)).symm⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have hgt : 0 - maxDelay (fun _ : ℝ ↦ (4 : ℝ)) 0 < t := by
        rw [hmax]; linarith [mem_Ici.mp ht]
      exact (hdx' t).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun u hu ↦ hdw u (mem_Ioi.mp hu).le)
  exact ⟨hbuild _ _ hg₁_d hg₁_c hg₁_dd, hbuild _ _ hg₂_d hg₂_c hg₂_dd⟩

/-- Under `IsDelayFourCharRoot z`, `delayFourEigenRe z` solves $x''(t) + x(t - 4) = 0$ on
$[0, +\infty)$. -/
theorem delayFourEigenRe_isDelayEqSolFrom {z : ℂ} (hz : IsDelayFourCharRoot z) :
    IsDelayEqSolFrom (fun _ ↦ 1) (fun _ ↦ 4) (delayFourEigenRe z) 0 :=
  (delayFourEigen_isDelayEqSolFrom_aux z hz).1

/-- Under `IsDelayFourCharRoot z`, `delayFourEigenIm z` solves $x''(t) + x(t - 4) = 0$ on
$[0, +\infty)$. -/
theorem delayFourEigenIm_isDelayEqSolFrom {z : ℂ} (hz : IsDelayFourCharRoot z) :
    IsDelayEqSolFrom (fun _ ↦ 1) (fun _ ↦ 4) (delayFourEigenIm z) 0 :=
  (delayFourEigen_isDelayEqSolFrom_aux z hz).2

/-- Under `IsDelayFourCharRoot z`, `delayFourEigenRe z` is oscillatory from $0$. -/
theorem isOscillatoryFrom_delayFourEigenRe {z : ℂ} (hz : IsDelayFourCharRoot z) :
    IsOscillatoryFrom (delayFourEigenRe z) 0 := by
  have hω : 0 < |z.im| := abs_pos.mpr hz.im_ne_zero
  rw [isOscillatoryFrom_iff]
  intro T _
  obtain ⟨n, hn⟩ := exists_nat_gt (|z.im| * T / Real.pi)
  let t := ((n : ℝ) * Real.pi + Real.pi / 2) / |z.im|
  have ht_ge : T ≤ t := by
    have h1 : |z.im| * T < (n : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hn
    exact (le_div_iff₀' hω).mpr (by linarith [Real.pi_pos])
  refine ⟨t, ht_ge, ?_⟩
  rw [delayFourEigenRe_eq]
  have hcos : Real.cos (z.im * t) = 0 := by
    have habs : |z.im * t| = (n : ℝ) * Real.pi + Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (by positivity) hω.le),
        mul_div_cancel₀ _ hω.ne']
    rw [← Real.cos_abs, habs, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  rw [hcos, mul_zero]

/-- Under `IsDelayFourCharRoot z`, `delayFourEigenIm z` is oscillatory from $0$. -/
theorem isOscillatoryFrom_delayFourEigenIm {z : ℂ} (hz : IsDelayFourCharRoot z) :
    IsOscillatoryFrom (delayFourEigenIm z) 0 := by
  have hω : 0 < |z.im| := abs_pos.mpr hz.im_ne_zero
  rw [isOscillatoryFrom_iff]
  intro T _
  obtain ⟨n, hn⟩ := exists_nat_gt (|z.im| * T / Real.pi)
  let t := (n : ℝ) * Real.pi / |z.im|
  have ht_ge : T ≤ t := (le_div_iff₀' hω).mpr ((div_lt_iff₀ Real.pi_pos).mp hn).le
  refine ⟨t, ht_ge, ?_⟩
  rw [delayFourEigenIm_eq]
  have hsin : Real.sin (z.im * t) = 0 := by
    rcases lt_or_gt_of_ne hz.im_ne_zero with hzim | hzim
    · have hmul : z.im * t = -((n : ℝ) * Real.pi) := by
        dsimp [t]; rw [abs_of_neg hzim]; field_simp [hzim.ne]
      rw [hmul, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
    · have hmul : z.im * t = (n : ℝ) * Real.pi := by
        dsimp [t]; rw [abs_of_pos hzim]; field_simp [hzim.ne']
      rw [hmul, Real.sin_nat_mul_pi]
  rw [hsin, mul_zero]

private lemma semicycle_length_sin_affine {x : ℝ → ℝ} {s a b ω φ : ℝ}
    (hω : 0 < ω) (hzero : ∀ t, x t = 0 ↔ Real.sin (ω * t + φ) = 0)
    (hsem : IsSemicycleFrom x s a b) : b - a = Real.pi / ω := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp ((hzero a).mp hsem.eq_zero_left)
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp ((hzero b).mp hsem.eq_zero_right)
  have hkm : k < m := by
    have hk_lt : (k : ℝ) * Real.pi < (m : ℝ) * Real.pi := by
      rw [hk, hm]; nlinarith [hsem.lt]
    exact_mod_cast lt_of_mul_lt_mul_right hk_lt Real.pi_pos.le
  have hm_eq : m = k + 1 := by
    by_contra! hne
    have hgt : (k + 1 : ℤ) < m := lt_of_le_of_ne (Int.add_one_le_iff.mpr hkm) hne.symm
    let t₀ := (((k + 1 : ℤ) : ℝ) * Real.pi - φ) / ω
    have hgt' : ((k : ℝ) * Real.pi) < ((k + 1 : ℤ) : ℝ) * Real.pi := by
      push_cast; linarith [Real.pi_pos]
    have hlt' : ((k + 1 : ℤ) : ℝ) * Real.pi < (m : ℝ) * Real.pi :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hgt) Real.pi_pos
    have ht₀_mem : t₀ ∈ Ioo a b :=
      ⟨(lt_div_iff₀ hω).mpr (by linarith), (div_lt_iff₀ hω).mpr (by linarith)⟩
    have hxt₀ : x t₀ = 0 := (hzero t₀).mpr (Real.sin_eq_zero_iff.mpr ⟨k + 1, by
      dsimp [t₀]; rw [mul_div_cancel₀ _ hω.ne']; ring⟩)
    exact hsem.ne_zero ht₀_mem hxt₀
  have hdiff : ω * (b - a) = Real.pi := by
    calc
      ω * (b - a) = (ω * b + φ) - (ω * a + φ) := by ring
      _ = (m : ℝ) * Real.pi - (k : ℝ) * Real.pi := by rw [← hk, ← hm]
      _ = Real.pi := by rw [hm_eq]; push_cast; ring
  exact (eq_div_iff hω.ne').mpr (by linarith)

/-- Every semicycle $[a, b]$ of `delayFourEigenRe z` from $0$ has exact length
$\pi / |\mathrm{Im}\,z|$. -/
theorem semicycle_length_delayFourEigenRe {z : ℂ} (hz : IsDelayFourCharRoot z) {a b : ℝ}
    (hsem : IsSemicycleFrom (delayFourEigenRe z) 0 a b) : b - a = Real.pi / |z.im| := by
  refine semicycle_length_sin_affine (φ := Real.pi / 2) (abs_pos.mpr hz.im_ne_zero)
    (fun t ↦ ?_) hsem
  rw [delayFourEigenRe_eq, mul_eq_zero, or_iff_right (Real.exp_pos _).ne',
    Real.sin_add_pi_div_two]
  rcases le_or_gt 0 z.im with hzim | hzim
  · rw [abs_of_nonneg hzim]
  · rw [abs_of_neg hzim, neg_mul, Real.cos_neg]

/-- Every semicycle $[a, b]$ of `delayFourEigenIm z` from $0$ has exact length
$\pi / |\mathrm{Im}\,z|$. -/
theorem semicycle_length_delayFourEigenIm {z : ℂ} (hz : IsDelayFourCharRoot z) {a b : ℝ}
    (hsem : IsSemicycleFrom (delayFourEigenIm z) 0 a b) : b - a = Real.pi / |z.im| := by
  refine semicycle_length_sin_affine (φ := 0) (abs_pos.mpr hz.im_ne_zero) (fun t ↦ ?_) hsem
  rw [delayFourEigenIm_eq, mul_eq_zero, or_iff_right (Real.exp_pos _).ne', add_zero]
  rcases le_or_gt 0 z.im with hzim | hzim
  · rw [abs_of_nonneg hzim]
  · rw [abs_of_neg hzim, neg_mul, Real.sin_neg, neg_eq_zero]

/-- When $\mathrm{Re}\,z > 0$, `delayFourEigenRe z` is unbounded on $[0, +\infty)$. -/
theorem unbounded_delayFourEigenRe_of_re_pos {z : ℂ} (hz : IsDelayFourCharRoot z)
    (hre : 0 < z.re) (C : ℝ) : ∃ t ≥ 0, C < |delayFourEigenRe z t| := by
  have hω : 0 < |z.im| := abs_pos.mpr hz.im_ne_zero
  let P := 2 * Real.pi / |z.im|
  have hP : 0 < P := by positivity
  obtain ⟨n, hn⟩ := ((Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (mul_pos hre hP))).eventually_gt_atTop C).exists
  refine ⟨(n : ℝ) * P, mul_nonneg (Nat.cast_nonneg n) hP.le, ?_⟩
  rw [delayFourEigenRe_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hcos : |Real.cos (z.im * ((n : ℝ) * P))| = 1 := by
    have habs : |z.im * ((n : ℝ) * P)| = ((2 * n : ℕ) : ℝ) * Real.pi := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hP.le)]
      dsimp [P]
      field_simp [hω.ne']
      norm_cast
      ring
    rw [← Real.cos_abs, habs, Real.cos_nat_mul_pi, pow_mul]
    norm_num
  rw [hcos, mul_one]
  change C < Real.exp (z.re * P * (n : ℝ)) at hn
  rwa [show z.re * ((n : ℝ) * P) = z.re * P * (n : ℝ) by ring]

/-- When $\mathrm{Re}\,z > 0$, `delayFourEigenIm z` is unbounded on $[0, +\infty)$. -/
theorem unbounded_delayFourEigenIm_of_re_pos {z : ℂ} (hz : IsDelayFourCharRoot z)
    (hre : 0 < z.re) (C : ℝ) : ∃ t ≥ 0, C < |delayFourEigenIm z t| := by
  have hω : 0 < |z.im| := abs_pos.mpr hz.im_ne_zero
  let P := 2 * Real.pi / |z.im|
  let q := Real.pi / (2 * |z.im|)
  have hP : 0 < P := by positivity
  have hq : 0 ≤ q := by positivity
  obtain ⟨n, hn⟩ := ((Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (mul_pos hre hP))).eventually_gt_atTop C).exists
  have hpos_t : 0 ≤ (n : ℝ) * P + q :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg n) hP.le) hq
  refine ⟨(n : ℝ) * P + q, hpos_t, ?_⟩
  rw [delayFourEigenIm_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsin : |Real.sin (z.im * ((n : ℝ) * P + q))| = 1 := by
    have habs : |z.im * ((n : ℝ) * P + q)| = ((2 * n : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg hpos_t]
      dsimp [P, q]
      field_simp [hω.ne']
      norm_cast
      ring
    have hsin_abs : ∀ u : ℝ, |Real.sin u| = |Real.sin (|u|)| := by
      intro u
      rcases le_or_gt 0 u with hu | hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_neg hu, Real.sin_neg, abs_neg]
    rw [hsin_abs, habs, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, pow_mul]
    norm_num
  rw [hsin, mul_one]
  change C < Real.exp (z.re * P * (n : ℝ)) at hn
  have hn' : C < Real.exp (z.re * ((n : ℝ) * P)) := by
    rwa [show z.re * ((n : ℝ) * P) = z.re * P * (n : ℝ) by ring]
  have hexp_le : Real.exp (z.re * ((n : ℝ) * P)) ≤ Real.exp (z.re * ((n : ℝ) * P + q)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact hn'.trans_le hexp_le

/-- `Bornology.IsBounded` negation for `delayFourEigenRe z` when $\mathrm{Re}\,z > 0$. -/
theorem not_isBounded_delayFourEigenRe_of_re_pos {z : ℂ} (hz : IsDelayFourCharRoot z)
    (hre : 0 < z.re) : ¬ Bornology.IsBounded (delayFourEigenRe z '' Ici 0) := by
  rw [isBounded_iff_forall_norm_le]
  rintro ⟨C, hC⟩
  obtain ⟨t, ht, hgt⟩ := unbounded_delayFourEigenRe_of_re_pos hz hre C
  have hle := hC _ ⟨t, ht, rfl⟩
  rw [Real.norm_eq_abs] at hle
  linarith

/-- `Bornology.IsBounded` negation for `delayFourEigenIm z` when $\mathrm{Re}\,z > 0$. -/
theorem not_isBounded_delayFourEigenIm_of_re_pos {z : ℂ} (hz : IsDelayFourCharRoot z)
    (hre : 0 < z.re) : ¬ Bornology.IsBounded (delayFourEigenIm z '' Ici 0) := by
  rw [isBounded_iff_forall_norm_le]
  rintro ⟨C, hC⟩
  obtain ⟨t, ht, hgt⟩ := unbounded_delayFourEigenIm_of_re_pos hz hre C
  have hle := hC _ ⟨t, ht, rfl⟩
  rw [Real.norm_eq_abs] at hle
  linarith

/-- Any characteristic root of $x''(t) + x(t - 4) = 0$ with $\mathrm{Re}\,z > 0$ has
semicycle length strictly greater than $2\sqrt{2}$. -/
theorem two_mul_sqrt_two_lt_semicycle_of_re_pos {z : ℂ} (hz : IsDelayFourCharRoot z)
    (hre : 0 < z.re) : 2 * Real.sqrt 2 < Real.pi / |z.im| := by
  by_contra! hle
  have hmax : maxDelay (fun _ : ℝ ↦ (4 : ℝ)) 0 = 4 := maxDelay_const (by norm_num) 0
  have hp : essSup (fun _ : ℝ ↦ |(1 : ℝ)|) volume ≤ 1 := by rw [essSup_abs_const]; norm_num
  have hsem : ∀ a b, IsSemicycleFrom (delayFourEigenRe z) 0 a b →
      b - a ≤ ascentPsi 1 (maxDelay (fun _ ↦ (4 : ℝ)) 0) +
        delayFirstZero (maxDelay (fun _ ↦ (4 : ℝ)) 0) := fun a b hab ↦ by
    rw [hmax, ascentPsi_one_add_delayFirstZero_four, semicycle_length_delayFourEigenRe hz hab]
    exact hle
  obtain ⟨C, hC⟩ := bounded_of_semicycle_le_threshold (delayFourEigenRe_isDelayEqSolFrom hz)
    (isOscillatoryFrom_delayFourEigenRe hz) hp (by rw [hmax]; norm_num) hsem
  obtain ⟨t, ht, hgt⟩ := unbounded_delayFourEigenRe_of_re_pos hz hre C
  linarith [hC t (by rw [hmax]; linarith)]

/-- Any characteristic root of $x''(t) + x(t - 4) = 0$ with semicycle length
$\pi / |\mathrm{Im}\,z| < 2\sqrt{2}$ has $\mathrm{Re}\,z < 0$ and decaying real and imaginary
eigensolutions. -/
theorem re_neg_and_tendsto_zero_of_semicycle_lt {z : ℂ} (hz : IsDelayFourCharRoot z)
    (hlt : Real.pi / |z.im| < 2 * Real.sqrt 2) :
    z.re < 0 ∧ Tendsto (delayFourEigenRe z) atTop (𝓝 0) ∧
      Tendsto (delayFourEigenIm z) atTop (𝓝 0) := by
  have hω : 0 < |z.im| := abs_pos.mpr hz.im_ne_zero
  have hmax : maxDelay (fun _ : ℝ ↦ (4 : ℝ)) 0 = 4 := maxDelay_const (by norm_num) 0
  have hp : essSup (fun _ : ℝ ↦ |(1 : ℝ)|) volume ≤ 1 := by rw [essSup_abs_const]; norm_num
  let c := (Real.pi / |z.im| + 2 * Real.sqrt 2) / 2
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < ascentPsi 1 (maxDelay (fun _ ↦ (4 : ℝ)) 0) +
      delayFirstZero (maxDelay (fun _ ↦ (4 : ℝ)) 0) := by
    rw [hmax, ascentPsi_one_add_delayFirstZero_four]
    dsimp [c]; linarith
  have hre : z.re < 0 :=
    lt_of_le_of_ne (le_of_not_gt fun hpos ↦
      by linarith [two_mul_sqrt_two_lt_semicycle_of_re_pos hz hpos]) hz.re_ne_zero
  refine ⟨hre,
    tendsto_zero_of_semicycle_lt_const (delayFourEigenRe_isDelayEqSolFrom hz)
      (isOscillatoryFrom_delayFourEigenRe hz) hp hc_pos hc_lt fun a b hab ↦ ?_,
    tendsto_zero_of_semicycle_lt_const (delayFourEigenIm_isDelayEqSolFrom hz)
      (isOscillatoryFrom_delayFourEigenIm hz) hp hc_pos hc_lt fun a b hab ↦ ?_⟩
  · rw [semicycle_length_delayFourEigenRe hz hab]; dsimp [c]; linarith
  · rw [semicycle_length_delayFourEigenIm hz hab]; dsimp [c]; linarith

/-! ### Existence of principal-branch and higher-branch characteristic roots -/

private noncomputable def lambertRay (v : ℝ) : ℝ :=
  (v / Real.cos v) * Real.exp (v * Real.tan v)

private lemma continuousOn_lambertRay {s : Set ℝ} (hcos : ∀ v ∈ s, Real.cos v ≠ 0) :
    ContinuousOn lambertRay s := by
  have htan : ContinuousOn Real.tan s := fun v hv ↦
    (Real.continuousAt_tan.mpr (hcos v hv)).continuousWithinAt
  exact (continuousOn_id.div Real.continuous_cos.continuousOn hcos).mul
    (Real.continuous_exp.continuousOn.comp (continuousOn_id.mul htan) (mapsTo_univ _ _))

private lemma charRoot_of_lambertRay_eq {v : ℝ} (hcos : Real.cos v ≠ 0)
    (hr : lambertRay v = 2 ∨ lambertRay v = -2) :
    let z : ℂ := (((v * Real.tan v : ℝ) : ℂ) + (v : ℂ) * Complex.I) / 2
    IsDelayFourCharRoot z ∧
      (2 * z) * Complex.exp (2 * z) = ((lambertRay v : ℝ) : ℂ) * Complex.I := by
  let z : ℂ := (((v * Real.tan v : ℝ) : ℂ) + (v : ℂ) * Complex.I) / 2
  have h2z : 2 * z = ((v * Real.tan v : ℝ) : ℂ) + (v : ℂ) * Complex.I := by
    dsimp [z]; ring
  have hexp : Complex.exp (2 * z) =
      (Real.exp (v * Real.tan v) : ℂ) * ((Real.cos v : ℂ) + (Real.sin v : ℂ) * Complex.I) := by
    rw [h2z, Complex.exp_add, Complex.exp_ofReal_mul_I, Complex.ofReal_exp]
  have htan : v * Real.tan v * Real.cos v = v * Real.sin v := by
    rw [Real.tan_eq_sin_div_cos, mul_assoc, div_mul_cancel₀ _ hcos]
  have him : (v * Real.tan v * Real.sin v + v * Real.cos v) * Real.exp (v * Real.tan v) =
      lambertRay v := by
    dsimp [lambertRay]
    rw [Real.tan_eq_sin_div_cos]
    have hid : v * (Real.sin v / Real.cos v) * Real.sin v + v * Real.cos v =
        v * (Real.sin v ^ 2 + Real.cos v ^ 2) / Real.cos v := by
      field_simp [hcos]
    rw [hid, Real.sin_sq_add_cos_sq, mul_one]
  have hprod : (2 * z) * Complex.exp (2 * z) = ((lambertRay v : ℝ) : ℂ) * Complex.I := by
    rw [hexp, h2z]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        zero_mul, sub_zero, add_zero, zero_add]
      calc
        v * Real.tan v * (Real.exp (v * Real.tan v) * Real.cos v) -
            v * (Real.exp (v * Real.tan v) * Real.sin v)
            = Real.exp (v * Real.tan v) * (v * Real.tan v * Real.cos v - v * Real.sin v) := by
              ring
        _ = 0 := by rw [htan, sub_self, mul_zero]
    · simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        zero_mul, sub_zero, add_zero, zero_add]
      calc
        v * Real.tan v * (Real.exp (v * Real.tan v) * Real.sin v) +
            v * (Real.exp (v * Real.tan v) * Real.cos v)
            = (v * Real.tan v * Real.sin v + v * Real.cos v) * Real.exp (v * Real.tan v) := by
              ring
        _ = lambertRay v := him
  refine ⟨(isDelayFourCharRoot_iff_lambertW z).mpr ?_, hprod⟩
  rw [hprod]
  rcases hr with h | h
  · left; rw [h]; push_cast; ring
  · right; rw [h]; push_cast; ring

/-- Existence of the unstable principal-branch pair $z_1, z_2 = \frac{1}{2}W_0(\pm 2i)$ with
$\mathrm{Re}\,z_j > 0$, semicycle length $> 2\sqrt{2}$, and unbounded eigensolutions. -/
theorem exists_delayFourCharRoot_principal_branch :
    ∃ z₁ z₂ : ℂ,
      IsDelayFourCharRoot z₁ ∧ IsDelayFourCharRoot z₂ ∧
      (2 * z₁) * Complex.exp (2 * z₁) = 2 * Complex.I ∧
      (2 * z₂) * Complex.exp (2 * z₂) = -2 * Complex.I ∧
      z₂ = star z₁ ∧
      0 < z₁.re ∧ 0 < z₂.re ∧
      z₁.im ∈ Ioo 0 (Real.pi / 6) ∧
      2 * Real.sqrt 2 < Real.pi / |z₁.im| ∧
      2 * Real.sqrt 2 < Real.pi / |z₂.im| ∧
      ¬ Bornology.IsBounded (delayFourEigenRe z₁ '' Ici 0) ∧
      ¬ Bornology.IsBounded (delayFourEigenIm z₁ '' Ici 0) := by
  have hpi3 : (0 : ℝ) ≤ Real.pi / 3 := by positivity
  have hcos_mem : ∀ v ∈ Icc (0 : ℝ) (Real.pi / 3), Real.cos v ≠ 0 := fun v hv ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hv.1, Real.pi_pos],
      by linarith [hv.2, Real.pi_pos]⟩).ne'
  have hcont : ContinuousOn lambertRay (Icc 0 (Real.pi / 3)) :=
    continuousOn_lambertRay hcos_mem
  have h0 : lambertRay 0 = 0 := by simp [lambertRay]
  have hpi3_gt : 2 < lambertRay (Real.pi / 3) := by
    dsimp [lambertRay]
    rw [Real.cos_pi_div_three, Real.tan_eq_sin_div_cos, Real.sin_pi_div_three,
      Real.cos_pi_div_three]
    have h1 : 2 < Real.pi / 3 / (1 / 2) := by linarith [Real.pi_gt_three]
    have h2 : 1 < Real.exp (Real.pi / 3 * (Real.sqrt 3 / 2 / (1 / 2))) :=
      Real.one_lt_exp_iff.mpr (by positivity)
    nlinarith
  have hmem2 : (2 : ℝ) ∈ Icc (lambertRay 0) (lambertRay (Real.pi / 3)) :=
    ⟨by linarith, hpi3_gt.le⟩
  obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := intermediate_value_Icc hpi3 hcont hmem2
  have hv₀_ioo : v₀ ∈ Ioo 0 (Real.pi / 3) :=
    ⟨hv₀_mem.1.lt_of_ne' fun h ↦ by linarith [h ▸ hv₀_eq, h0],
     hv₀_mem.2.lt_of_ne fun h ↦ by linarith [h ▸ hv₀_eq, hpi3_gt]⟩
  obtain ⟨hz₁, hW₁⟩ := charRoot_of_lambertRay_eq (hcos_mem v₀ hv₀_mem) (Or.inl hv₀_eq)
  set z₁ : ℂ := (((v₀ * Real.tan v₀ : ℝ) : ℂ) + (v₀ : ℂ) * Complex.I) / 2
  set z₂ : ℂ := star z₁
  have hz₁_re : 0 < z₁.re := by
    have hre_eq : z₁.re = v₀ * Real.tan v₀ / 2 := by
      dsimp [z₁]
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    have hv₀_pos : 0 < v₀ := hv₀_ioo.1
    have hsin : 0 < Real.sin v₀ :=
      Real.sin_pos_of_pos_of_lt_pi hv₀_pos (by linarith [hv₀_ioo.2, Real.pi_pos])
    have hcos : 0 < Real.cos v₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hv₀_pos, Real.pi_pos],
        by linarith [hv₀_ioo.2, Real.pi_pos]⟩
    rw [hre_eq, Real.tan_eq_sin_div_cos]; positivity
  have hz₁_im : z₁.im ∈ Ioo 0 (Real.pi / 6) := by
    have him_eq : z₁.im = v₀ / 2 := by
      dsimp [z₁]
      simp only [Complex.div_ofNat_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    rw [him_eq]; exact ⟨by linarith [hv₀_ioo.1], by linarith [hv₀_ioo.2]⟩
  have hW₁' : (2 * z₁) * Complex.exp (2 * z₁) = 2 * Complex.I := by
    rw [hW₁, hv₀_eq]; push_cast; ring
  have hW₂ : (2 * z₂) * Complex.exp (2 * z₂) = -2 * Complex.I := by
    have hstar : (2 * z₂) * Complex.exp (2 * z₂) =
        starRingEnd ℂ ((2 * z₁) * Complex.exp (2 * z₁)) := by
      change (2 * starRingEnd ℂ z₁) * Complex.exp (2 * starRingEnd ℂ z₁) =
        starRingEnd ℂ ((2 * z₁) * Complex.exp (2 * z₁))
      rw [map_mul, ← Complex.exp_conj, map_mul, map_ofNat]
    rw [hstar, hW₁', map_mul, map_ofNat, Complex.conj_I]
    ring
  have hz₂_re : 0 < z₂.re := by simpa [z₂] using hz₁_re
  refine ⟨z₁, z₂, hz₁, hz₁.conj, hW₁', hW₂, rfl, hz₁_re, hz₂_re, hz₁_im,
    two_mul_sqrt_two_lt_semicycle_of_re_pos hz₁ hz₁_re,
    two_mul_sqrt_two_lt_semicycle_of_re_pos hz₁.conj hz₂_re,
    not_isBounded_delayFourEigenRe_of_re_pos hz₁ hz₁_re,
    not_isBounded_delayFourEigenIm_of_re_pos hz₁ hz₁_re⟩

/-- Existence of stable higher-branch characteristic roots for every $k \ge 1$ on
$\bigl((k - \tfrac{1}{4})\pi, k\pi\bigr)$ (covering $\frac{1}{2}W_1(\pm 2i)$ and
$\frac{1}{2}W_2(\pm 2i)$ for $k = 1, 2, 3, 4$), with $\mathrm{Re}\,z < 0$, semicycle length
$< 2\sqrt{2}$, and eigensolutions tending to $0$. -/
theorem exists_delayFourCharRoot_stable_branch {k : ℕ} (hk : 1 ≤ k) :
    ∃ z : ℂ,
      IsDelayFourCharRoot z ∧
      (2 * z) * Complex.exp (2 * z) = (-1 : ℂ) ^ k * (2 * Complex.I) ∧
      z.im ∈ Ioo (((k : ℝ) - 1 / 4) * Real.pi / 2) ((k : ℝ) * Real.pi / 2) ∧
      z.re < 0 ∧
      Real.pi / |z.im| < 2 * Real.sqrt 2 ∧
      Tendsto (delayFourEigenRe z) atTop (𝓝 0) ∧
      Tendsto (delayFourEigenIm z) atTop (𝓝 0) := by
  let vL := ((k : ℝ) - 1 / 4) * Real.pi
  let vR := (k : ℝ) * Real.pi
  have hvLR : vL ≤ vR := by dsimp [vL, vR]; nlinarith [Real.pi_pos]
  have hvL_pos : 0 < vL := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [vL]; nlinarith [Real.pi_pos]
  have hcos_mem : ∀ v ∈ Icc vL vR, Real.cos v ≠ 0 := fun v hv ↦ by
    let t := (k : ℝ) * Real.pi - v
    have ht_mem : t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by dsimp [t, vR] at *; linarith [hv.2, Real.pi_pos],
       by dsimp [t, vL, vR] at *; linarith [hv.1, Real.pi_pos]⟩
    have hv_eq : v = (k : ℝ) * Real.pi - t := by dsimp [t]; ring
    rw [hv_eq, Real.cos_nat_mul_pi_sub]
    exact mul_ne_zero (pow_ne_zero k (by norm_num)) (Real.cos_pos_of_mem_Ioo ht_mem).ne'
  let h : ℝ → ℝ := fun v ↦ (-1 : ℝ) ^ k * lambertRay v
  have hcont : ContinuousOn h (Icc vL vR) :=
    continuousOn_const.mul (continuousOn_lambertRay hcos_mem)
  have hvL_val : h vL < 2 := by
    have hvL_eq : vL = (k : ℝ) * Real.pi - Real.pi / 4 := by dsimp [vL]; ring
    have hcos_vL : Real.cos vL = (-1 : ℝ) ^ k * (Real.sqrt 2 / 2) := by
      rw [hvL_eq, Real.cos_nat_mul_pi_sub, Real.cos_pi_div_four]
    have hsin_vL : Real.sin vL = -((-1 : ℝ) ^ k * (Real.sqrt 2 / 2)) := by
      rw [hvL_eq, Real.sin_nat_mul_pi_sub, Real.sin_pi_div_four]
    have htan_vL : Real.tan vL = -1 := by
      rw [Real.tan_eq_sin_div_cos, hsin_vL, hcos_vL, neg_div,
        div_self (mul_ne_zero (pow_ne_zero k (by norm_num)) (by positivity))]
    have hsq1 : ((-1 : ℝ) ^ k) * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; simp
    have hh_eq : h vL = Real.sqrt 2 * vL * Real.exp (-vL) := by
      dsimp [h, lambertRay]
      rw [hcos_vL, htan_vL, mul_neg_one]
      have hrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)]
      nlinarith [hsq1, hrt2]
    rw [hh_eq]
    have hexp_ge := Real.add_one_le_exp vL
    have hrt2_lt : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos vL)]
    nlinarith
  have hvR_val : 2 < h vR := by
    have hcos_vR : Real.cos vR = (-1 : ℝ) ^ k := Real.cos_nat_mul_pi k
    have hsin_vR : Real.sin vR = 0 := Real.sin_nat_mul_pi k
    have htan_vR : Real.tan vR = 0 := by rw [Real.tan_eq_sin_div_cos, hsin_vR, zero_div]
    have hh_eq : h vR = (k : ℝ) * Real.pi := by
      dsimp [h, lambertRay, vR]
      rw [hcos_vR, htan_vR, mul_zero, Real.exp_zero, mul_one]
      field_simp [pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [hh_eq]; nlinarith [Real.pi_gt_three]
  obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc hvLR hcont ⟨hvL_val.le, hvR_val.le⟩
  have hv_ioo : v ∈ Ioo vL vR :=
    ⟨hv_mem.1.lt_of_ne' fun h0 ↦ by linarith [h0 ▸ hv_eq, hvL_val],
     hv_mem.2.lt_of_ne fun h0 ↦ by linarith [h0 ▸ hv_eq, hvR_val]⟩
  have hsq1 : ((-1 : ℝ) ^ k) * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; simp
  have hray_eq : lambertRay v = (-1 : ℝ) ^ k * 2 := by
    have := congrArg ((-1 : ℝ) ^ k * ·) hv_eq
    dsimp [h] at this
    rwa [← mul_assoc, hsq1, one_mul] at this
  have hray_or : lambertRay v = 2 ∨ lambertRay v = -2 := by
    rcases neg_one_pow_eq_or ℝ k with h1 | hm1
    · left; rw [hray_eq, h1, one_mul]
    · right; rw [hray_eq, hm1]; ring
  obtain ⟨hz, hW⟩ := charRoot_of_lambertRay_eq (hcos_mem v hv_mem) hray_or
  set z : ℂ := (((v * Real.tan v : ℝ) : ℂ) + (v : ℂ) * Complex.I) / 2
  have hW' : (2 * z) * Complex.exp (2 * z) = (-1 : ℂ) ^ k * (2 * Complex.I) := by
    rw [hW, hray_eq]; push_cast; ring
  have him_mem : z.im ∈ Ioo (vL / 2) (vR / 2) := by
    have him_eq : z.im = v / 2 := by
      dsimp [z]
      simp only [Complex.div_ofNat_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    rw [him_eq]; exact ⟨by linarith [hv_ioo.1], by linarith [hv_ioo.2]⟩
  have hre_neg : z.re < 0 := by
    have hre_eq : z.re = v * Real.tan v / 2 := by
      dsimp [z]
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    let t := (k : ℝ) * Real.pi - v
    have ht_ioo : t ∈ Ioo 0 (Real.pi / 4) :=
      ⟨by dsimp [t, vR] at *; linarith [hv_ioo.2],
       by dsimp [t, vL, vR] at *; linarith [hv_ioo.1]⟩
    have hv_eq_t : v = (k : ℝ) * Real.pi - t := by dsimp [t]; ring
    have htan_neg : Real.tan v < 0 := by
      rw [Real.tan_eq_sin_div_cos, hv_eq_t, Real.sin_nat_mul_pi_sub, Real.cos_nat_mul_pi_sub,
        neg_div, mul_div_mul_left _ _ (pow_ne_zero k (by norm_num))]
      exact neg_lt_zero.mpr (div_pos (Real.sin_pos_of_pos_of_lt_pi ht_ioo.1
          (by linarith [ht_ioo.2, Real.pi_pos]))
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht_ioo.1, Real.pi_pos],
            by linarith [ht_ioo.2, Real.pi_pos]⟩))
    rw [hre_eq]; nlinarith [hvL_pos.trans hv_ioo.1]
  have hsem_lt : Real.pi / |z.im| < 2 * Real.sqrt 2 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have him_lb : 3 * Real.pi / 8 < |z.im| := by
      have hv_lb : 3 * Real.pi / 4 ≤ vL := by dsimp [vL]; nlinarith [Real.pi_pos]
      have hpos : 0 < z.im := (by dsimp [vL]; positivity : 0 ≤ vL / 2).trans_lt him_mem.1
      rw [abs_of_pos hpos]; linarith [him_mem.1]
    have hdiv_lt : Real.pi / |z.im| < 8 / 3 := by
      rw [div_lt_iff₀ (by linarith [Real.pi_pos] : 0 < |z.im|)]
      linarith
    have h83_lt : (8 : ℝ) / 3 < 2 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    exact hdiv_lt.trans h83_lt
  obtain ⟨_, htd_re, htd_im⟩ := re_neg_and_tendsto_zero_of_semicycle_lt hz hsem_lt
  exact ⟨z, hz, hW', him_mem, hre_neg, hsem_lt, htd_re, htd_im⟩

/-- Existence of the four distinct stable higher-branch characteristic roots
$\frac{1}{2}W_1(-2i)$, $\frac{1}{2}W_1(+2i)$, $\frac{1}{2}W_2(-2i)$, and
$\frac{1}{2}W_2(+2i)$ ($k = 1, 2, 3, 4$), each satisfying $\mathrm{Re}\,z < 0$,
$\pi / |\mathrm{Im}\,z| < 2\sqrt{2}$, and $L^\infty$-decay of both eigensolutions. -/
theorem exists_delayFourCharRoot_four_stable_branches :
    ∃ z₁ z₂ z₃ z₄ : ℂ,
      IsDelayFourCharRoot z₁ ∧ (2 * z₁) * Complex.exp (2 * z₁) = -2 * Complex.I ∧
      IsDelayFourCharRoot z₂ ∧ (2 * z₂) * Complex.exp (2 * z₂) = 2 * Complex.I ∧
      IsDelayFourCharRoot z₃ ∧ (2 * z₃) * Complex.exp (2 * z₃) = -2 * Complex.I ∧
      IsDelayFourCharRoot z₄ ∧ (2 * z₄) * Complex.exp (2 * z₄) = 2 * Complex.I ∧
      z₁.im < z₂.im ∧ z₂.im < z₃.im ∧ z₃.im < z₄.im ∧
      (∀ z ∈ ({z₁, z₂, z₃, z₄} : Set ℂ),
        z.re < 0 ∧ Real.pi / |z.im| < 2 * Real.sqrt 2 ∧
        Tendsto (delayFourEigenRe z) atTop (𝓝 0) ∧
        Tendsto (delayFourEigenIm z) atTop (𝓝 0)) := by
  obtain ⟨z₁, h1, hW1, him1, hre1, hsem1, hd1r, hd1i⟩ :=
    exists_delayFourCharRoot_stable_branch (k := 1) (by decide)
  obtain ⟨z₂, h2, hW2, him2, hre2, hsem2, hd2r, hd2i⟩ :=
    exists_delayFourCharRoot_stable_branch (k := 2) (by decide)
  obtain ⟨z₃, h3, hW3, him3, hre3, hsem3, hd3r, hd3i⟩ :=
    exists_delayFourCharRoot_stable_branch (k := 3) (by decide)
  obtain ⟨z₄, h4, hW4, him4, hre4, hsem4, hd4r, hd4i⟩ :=
    exists_delayFourCharRoot_stable_branch (k := 4) (by decide)
  norm_num at hW1 hW2 hW3 hW4
  have h12 : z₁.im < z₂.im := by
    have := him1.2; have := him2.1; push_cast at *; linarith [Real.pi_pos]
  have h23 : z₂.im < z₃.im := by
    have := him2.2; have := him3.1; push_cast at *; linarith [Real.pi_pos]
  have h34 : z₃.im < z₄.im := by
    have := him3.2; have := him4.1; push_cast at *; linarith [Real.pi_pos]
  refine ⟨z₁, z₂, z₃, z₄, h1, by linear_combination hW1, h2, hW2, h3, by linear_combination hW3,
    h4, hW4, h12, h23, h34, ?_⟩
  rintro z (rfl | rfl | rfl | rfl)
  · exact ⟨hre1, hsem1, hd1r, hd1i⟩
  · exact ⟨hre2, hsem2, hd2r, hd2i⟩
  · exact ⟨hre3, hsem3, hd3r, hd3i⟩
  · exact ⟨hre4, hsem4, hd4r, hd4i⟩

end Papers.arxiv_2306_13228
