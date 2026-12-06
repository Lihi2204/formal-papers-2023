/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Teresa Chiri, Kenneth D Czuprynski,
   Ludmil T Zikatanov, "Weakly coupled systems of eikonal equations in path-planning problems"
   (arXiv metadata title: "Weakly coupled systems of eikonal equations for autonomous vehicles"),
   arXiv:2310.02966v2, https://arxiv.org/abs/2310.02966v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02966.Model
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Gradient

/-!
# Weakly Coupled Eikonal System: Comparison Principle, Uniqueness, and Lipschitz Regularity

This module proves the comparison principle, uniqueness of continuous viscosity solutions, and
global Lipschitz regularity for viscosity subsolutions of the weakly coupled eikonal system:
1. `comparison_principle`: comparison principle on bounded open domains when the speeds $f_1, f_2$
   are Lipschitz continuous on $\overline{\Omega}$ and $u \le v$ holds on
   $\mathcal{A} \cup \partial \Omega$.
2. `comparison_principle_of_pos_speeds`: comparison principle when $f_1, f_2$ are strictly positive
   on $\overline{\Omega}$, derived from the same doubling-of-variables core as
   `comparison_principle`.
3. `eq_of_isViscositySolution` and `eq_of_isViscositySolution_of_aubrySet_empty`: uniqueness of
   continuous viscosity solutions prescribed on $\mathcal{A} \cup \partial \Omega$ (or on
   $\partial \Omega$ when $\mathcal{A} = \emptyset$).
4. `lipschitz_of_isViscositySubsolution`: global Lipschitz regularity on $\Omega$ for bounded
   upper semicontinuous viscosity subsolutions on open convex domains with bounded coefficients
   and uniformly positive speeds.

## Main declarations

* `Papers.arxiv_2310_02966.comparison_principle`
* `Papers.arxiv_2310_02966.comparison_principle_of_pos_speeds`
* `Papers.arxiv_2310_02966.eq_of_isViscositySolution`
* `Papers.arxiv_2310_02966.eq_of_isViscositySolution_of_aubrySet_empty`
* `Papers.arxiv_2310_02966.lipschitz_of_isViscositySubsolution`

## Source correspondence

Corresponds to Section III (Theorem 1 and Lemma 1) of `arXiv:2310.02966v2`.

## Formalization notes

* In `comparison_principle`, the gradient-difference term $\|p_n\| |f_i(x_n) - f_i(y_n)|$ in the
  doubling-of-variables limit requires either Lipschitz continuity of $f_i$ or strict positivity
  $f_i > 0$ on $\overline{\Omega}$ (alongside strict positivity $\phi_1, \phi_2 > 0$ on
  $\overline{\Omega}$); both speed variants are formalized here.
* In `lipschitz_of_isViscositySubsolution`, global Lipschitz regularity on $\Omega$ is proved for
  bounded upper semicontinuous viscosity subsolutions (`UpperSemicontinuousOn` on $\Omega$) under
  convexity of the open domain $\Omega$, boundedness of the coefficients (including the repair
  cost $R$) on $\Omega$, and a uniform positive lower bound $c_0 > 0$ on the speeds $f_1, f_2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02966

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

/-! ### 1. Calculus, Boundedness, and Semicontinuity Helpers -/

section Helpers

private lemma posPartSq_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (max 0 s) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.Eventually.mono (Iio_mem_nhds ht) fun s hs ↦ by simp [max_eq_left (le_of_lt hs)]
    rw [max_eq_left ht.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [le_refl, max_eq_left, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ⟨ε, hε, fun s _ hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist ⊢
    simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_eq_mul]
    rcases le_or_gt s 0 with hs0 | hs0
    · simpa [max_eq_left hs0] using hε
    · rw [max_eq_right hs0.le, inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hs0.ne',
        abs_of_pos hs0]
      exact (le_abs_self s).trans_lt hdist
  · have hev : (fun s : ℝ ↦ (max 0 s) ^ 2) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 :=
      Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by simp [max_eq_right (le_of_lt hs)]
    rw [max_eq_right ht.le]
    simpa using (hasDerivAt_pow 2 t).congr_of_eventuallyEq hev

private lemma contDiff_posPartSq : ContDiff ℝ 1 (fun s : ℝ ↦ (max 0 s) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (posPartSq_hasDerivAt t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s : ℝ ↦ (max 0 s) ^ 2) = fun t ↦ 2 * max 0 t :=
    funext fun t ↦ (posPartSq_hasDerivAt t).deriv
  rw [hderiv]
  fun_prop

private lemma inner_gradient_eq_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x v : E} {d : ℝ}
    (hf : DifferentiableAt ℝ f x) (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) d 0) :
    ⟪gradient f x, v⟫_ℝ = d := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  rw [inner_gradient_left]
  exact (hfx.comp_hasDerivAt 0 hline).unique hd

private lemma exists_abs_le_of_isBounded_image {E : Type*}
    {g : E → ℝ} {s : Set E} (hbdd : Bornology.IsBounded (g '' s)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ s, |g x| ≤ B := by
  rcases isBounded_iff_forall_norm_le.mp hbdd with ⟨C, hC⟩
  exact ⟨max C 0, le_max_right C 0, fun x hx ↦
    (Real.norm_eq_abs (g x) ▸ hC (g x) (mem_image_of_mem g hx)).trans (le_max_left C 0)⟩

private lemma exists_abs_le_of_continuousOn_compact {E : Type*} [TopologicalSpace E]
    {g : E → ℝ} {K : Set E} (hK : IsCompact K) (hg : ContinuousOn g K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, |g x| ≤ B :=
  exists_abs_le_of_isBounded_image (hK.image_of_continuousOn hg).isBounded

private lemma tendsto_continuousOn_comp {E : Type*} [TopologicalSpace E] {g : E → ℝ}
    {s : Set E} {x₀ : E} (hx₀ : x₀ ∈ s) (hg : ContinuousOn g s)
    {x : ℕ → E} (hx_lim : Tendsto x atTop (𝓝 x₀)) (hx_mem : ∀ k, x k ∈ s) :
    Tendsto (fun k ↦ g (x k)) atTop (𝓝 (g x₀)) :=
  (hg x₀ hx₀).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
      (Eventually.of_forall hx_mem))

private lemma isBounded_fst_image {E : Type*} {u : E → ℝ × ℝ} {s : Set E}
    (hbdd : Bornology.IsBounded (u '' s)) :
    Bornology.IsBounded ((fun x ↦ (u x).1) '' s) := by
  rcases isBounded_iff_forall_norm_le.mp hbdd with ⟨C, hC⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, fun y ⟨x, hx, hy⟩ ↦ hy ▸ (norm_fst_le (u x)).trans (hC (u x) (mem_image_of_mem u hx))⟩

private lemma isBounded_snd_image {E : Type*} {u : E → ℝ × ℝ} {s : Set E}
    (hbdd : Bornology.IsBounded (u '' s)) :
    Bornology.IsBounded ((fun x ↦ (u x).2) '' s) := by
  rcases isBounded_iff_forall_norm_le.mp hbdd with ⟨C, hC⟩
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, fun y ⟨x, hx, hy⟩ ↦ hy ▸ (norm_snd_le (u x)).trans (hC (u x) (mem_image_of_mem u hx))⟩

private lemma upperSemicontinuousOn_comp {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : β → ℝ} {g : α → β} {s : Set α} {t : Set β}
    (hf : UpperSemicontinuousOn f t) (hg : ContinuousOn g s) (hst : MapsTo g s t) :
    UpperSemicontinuousOn (fun x ↦ f (g x)) s := fun x hx b hb ↦
  (hg x hx).tendsto_nhdsWithin hst (hf (g x) (hst hx) b hb)

private lemma lowerSemicontinuousOn_comp {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : β → ℝ} {g : α → β} {s : Set α} {t : Set β}
    (hf : LowerSemicontinuousOn f t) (hg : ContinuousOn g s) (hst : MapsTo g s t) :
    LowerSemicontinuousOn (fun x ↦ f (g x)) s := fun x hx b hb ↦
  (hg x hx).tendsto_nhdsWithin hst (hf (g x) (hst hx) b hb)

private lemma upperSemicontinuousOn_const_mul {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {s : Set α} {c : ℝ} (hc : 0 ≤ c) (hf : UpperSemicontinuousOn f s) :
    UpperSemicontinuousOn (fun x ↦ c * f x) s :=
  (continuous_const_mul c).comp_upperSemicontinuousOn hf fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc

private lemma upperSemicontinuousOn_neg_of_lsc {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {s : Set α} (hf : LowerSemicontinuousOn f s) :
    UpperSemicontinuousOn (fun x ↦ -f x) s :=
  continuous_neg.comp_lowerSemicontinuousOn_antitone hf fun _ _ h ↦ neg_le_neg h

private lemma tendsto_nat_mul_norm_sq_zero {E : Type*} [NormedAddCommGroup E]
    {x y : ℕ → E} {x₀ : E} {u v : E → ℝ} {δ M : ℝ}
    (hM : ∀ n : ℕ, M ≤ δ * u (x n) - v (y n) - (n : ℝ) / 2 * ‖x n - y n‖ ^ 2 - ‖x n - x₀‖ ^ 2)
    (hu : ∃ B₁ : ℝ, ∀ n : ℕ, δ * u (x n) ≤ B₁)
    (hv : ∃ B₂ : ℝ, ∀ n : ℕ, -v (y n) ≤ B₂) :
    Tendsto (fun n : ℕ ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  rcases hu with ⟨B₁, hB₁⟩
  rcases hv with ⟨B₂, hB₂⟩
  have hsq_le : ∀ n : ℕ, 0 < n → ‖x n - y n‖ ^ 2 ≤ 2 * (B₁ + B₂ - M) / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 := hM n
    have h2 := hB₁ n
    have h3 := hB₂ n
    have h4 : 0 ≤ ‖x n - x₀‖ ^ 2 := sq_nonneg _
    have h5 : (n : ℝ) / 2 * ‖x n - y n‖ ^ 2 ≤ B₁ + B₂ - M := by linarith
    rw [le_div_iff₀ hn_pos]
    linarith
  have hdiv_lim : Tendsto (fun n : ℕ ↦ 2 * (B₁ + B₂ - M) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsq_lim : Tendsto (fun n : ℕ ↦ ‖x n - y n‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_lim
      (Eventually.of_forall fun n ↦ sq_nonneg _) (eventually_atTop.mpr ⟨1, hsq_le⟩)
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt

end Helpers

/-! ### 2. Comparison Principle -/

section Comparison

private lemma comparison_interior_contradiction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {δ M : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    {u_a u_b v_a v_b φ_a c_a f_a : E → ℝ}
    (hφ_cont : ContinuousOn φ_a (closure Ω))
    (hc_cont : ContinuousOn c_a (closure Ω))
    (hf_cont : ContinuousOn f_a (closure Ω))
    (hφ_pos : 0 < φ_a x₀)
    (hc_nonneg : 0 ≤ c_a x₀)
    (hf_nonneg : ∀ x ∈ closure Ω, 0 ≤ f_a x)
    (hua_bdd : Bornology.IsBounded (u_a '' closure Ω))
    (hva_bdd : Bornology.IsBounded (v_a '' closure Ω))
    (hvb_bdd : Bornology.IsBounded (v_b '' closure Ω))
    (hua_usc : UpperSemicontinuousOn u_a (closure Ω))
    (hub_usc : UpperSemicontinuousOn u_b (closure Ω))
    (hva_lsc : LowerSemicontinuousOn v_a (closure Ω))
    (hvb_lsc : LowerSemicontinuousOn v_b (closure Ω))
    (hsub : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ x ∈ Ω,
      IsLocalMaxOn (fun y ↦ u_a y - φ y) Ω x →
        ‖gradient φ x‖ * f_a x + φ_a x * u_a x ≤ c_a x + φ_a x * u_b x)
    (hsup : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ x ∈ Ω,
      IsLocalMinOn (fun y ↦ v_a y - φ y) Ω x →
        c_a x + φ_a x * v_b x ≤ ‖gradient φ x‖ * f_a x + φ_a x * v_a x)
    (hmax_a : ∀ x ∈ closure Ω, δ * u_a x - v_a x ≤ M)
    (hx₀_eq : δ * u_a x₀ - v_a x₀ = M)
    (hx₀_b : δ * u_b x₀ - v_b x₀ ≤ M)
    (hstrict : δ * u_b x₀ - v_b x₀ < M ∨ 0 < c_a x₀)
    (hf_lim : ∀ (x y : ℕ → E) (m : ℕ → ℕ),
      (∀ n, x n ∈ Ω) → (∀ n, y n ∈ Ω) →
      Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 x₀) →
      Tendsto (fun n ↦ (m n : ℝ) * ‖x n - y n‖ ^ 2) atTop (𝓝 0) →
      (∃ C : ℝ, ∀ n, ‖(m n : ℝ) • (x n - y n) + (2 : ℝ) • (x n - x₀)‖ * f_a (x n) ≤ C) →
      Tendsto (fun n ↦ ‖(m n : ℝ) • (x n - y n)‖ * |f_a (x n) - f_a (y n)|) atTop (𝓝 0)) :
    False := by
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hx₀K : x₀ ∈ closure Ω := subset_closure hx₀
  let K2 : Set (E × E) := closure Ω ×ˢ closure Ω
  have hK2 : IsCompact K2 := hK.prod hK
  have hK2_ne : K2.Nonempty := ⟨(x₀, x₀), ⟨hx₀K, hx₀K⟩⟩
  let Ψ : ℕ → E × E → ℝ := fun n p ↦
    δ * u_a p.1 + -v_a p.2 + -((n : ℝ) / 2 * ‖p.1 - p.2‖ ^ 2 + ‖p.1 - x₀‖ ^ 2)
  have hΨ_usc : ∀ n : ℕ, UpperSemicontinuousOn (Ψ n) K2 := fun n ↦ by
    have h1 : UpperSemicontinuousOn (fun p : E × E ↦ δ * u_a p.1) K2 :=
      upperSemicontinuousOn_const_mul hδ_pos.le
        (upperSemicontinuousOn_comp hua_usc continuous_fst.continuousOn fun p hp ↦ hp.1)
    have h2 : UpperSemicontinuousOn (fun p : E × E ↦ -v_a p.2) K2 :=
      upperSemicontinuousOn_neg_of_lsc
        (lowerSemicontinuousOn_comp hva_lsc continuous_snd.continuousOn fun p hp ↦ hp.2)
    have h3 : UpperSemicontinuousOn
        (fun p : E × E ↦ -((n : ℝ) / 2 * ‖p.1 - p.2‖ ^ 2 + ‖p.1 - x₀‖ ^ 2)) K2 :=
      (by fun_prop : Continuous
        (fun p : E × E ↦
          -((n : ℝ) / 2 * ‖p.1 - p.2‖ ^ 2 + ‖p.1 - x₀‖ ^ 2))).continuousOn.upperSemicontinuousOn
    exact (h1.add h2).add h3
  choose z hz_mem hz_max using fun n ↦ (hΨ_usc n).exists_isMaxOn hK2_ne hK2
  let x : ℕ → E := fun n ↦ (z n).1
  let y : ℕ → E := fun n ↦ (z n).2
  have hxK : ∀ n, x n ∈ closure Ω := fun n ↦ (hz_mem n).1
  have hyK : ∀ n, y n ∈ closure Ω := fun n ↦ (hz_mem n).2
  have hM_le : ∀ n : ℕ,
      M ≤ δ * u_a (x n) - v_a (y n) - (n : ℝ) / 2 * ‖x n - y n‖ ^ 2 - ‖x n - x₀‖ ^ 2 := fun n ↦ by
    have h := hz_max n (⟨hx₀K, hx₀K⟩ : (x₀, x₀) ∈ K2)
    dsimp only [Set.mem_ofPred_eq, Ψ, x, y] at h ⊢
    rw [sub_self, norm_zero] at h
    norm_num at h
    linarith
  obtain ⟨B_ua, hB_ua_nonneg, hB_ua⟩ := exists_abs_le_of_isBounded_image hua_bdd
  obtain ⟨B_va, _, hB_va⟩ := exists_abs_le_of_isBounded_image hva_bdd
  obtain ⟨B_vb, _, hB_vb⟩ := exists_abs_le_of_isBounded_image hvb_bdd
  obtain ⟨B_φ, hB_φ_nonneg, hB_φ⟩ := exists_abs_le_of_continuousOn_compact hK hφ_cont
  obtain ⟨B_c, _, hB_c⟩ := exists_abs_le_of_continuousOn_compact hK hc_cont
  obtain ⟨B_ub_top, hB_ub_top⟩ := hub_usc.bddAbove_of_isCompact hK
  set M_ub : ℝ := max B_ub_top 0
  have hM_ub_nn : 0 ≤ M_ub := le_max_right _ _
  have hxy_diff_lim : Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) :=
    tendsto_nat_mul_norm_sq_zero hM_le
      ⟨δ * B_ua, fun n ↦ mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hB_ua _ (hxK n)))
        hδ_pos.le⟩
      ⟨B_va, fun n ↦ (neg_le_abs (v_a (y n))).trans (hB_va _ (hyK n))⟩
  obtain ⟨x_star, hx_starK, φ, hφ_mono, hx_sub⟩ := hK.tendsto_subseq hxK
  have hy_sub : Tendsto (y ∘ φ) atTop (𝓝 x_star) := by
    have hdiff0 : Tendsto (fun k ↦ x (φ k) - y (φ k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hxy_diff_lim.comp hφ_mono.tendsto_atTop)
    simpa [Function.comp_def] using hx_sub.sub hdiff0
  have hx_star_eq : x_star = x₀ := by
    by_contra hx_ne
    set η : ℝ := ‖x_star - x₀‖ ^ 2 / 4
    have hη_pos : 0 < η := div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)))
      (by norm_num)
    have hu_ev : ∀ᶠ k in atTop, δ * u_a (x (φ k)) < δ * u_a x_star + η := by
      have h1 := hua_usc x_star hx_starK (u_a x_star + η / δ)
        (lt_add_of_pos_right _ (div_pos hη_pos hδ_pos))
      have htend : Tendsto (x ∘ φ) atTop (𝓝[closure Ω] x_star) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_sub
          (Eventually.of_forall fun k ↦ hxK (φ k))
      filter_upwards [htend h1] with k hk
      have hmul := mul_lt_mul_of_pos_left hk hδ_pos
      rw [mul_add, mul_div_cancel₀ _ hδ_pos.ne'] at hmul
      exact hmul
    have hv_ev : ∀ᶠ k in atTop, -v_a (y (φ k)) < -v_a x_star + η := by
      have h1 := hva_lsc x_star hx_starK (v_a x_star - η) (sub_lt_self _ hη_pos)
      have htend : Tendsto (y ∘ φ) atTop (𝓝[closure Ω] x_star) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_sub
          (Eventually.of_forall fun k ↦ hyK (φ k))
      filter_upwards [htend h1] with k hk
      change v_a x_star - η < v_a (y (φ k)) at hk
      linarith
    have hnorm_ev : ∀ᶠ k in atTop, -‖x (φ k) - x₀‖ ^ 2 < -‖x_star - x₀‖ ^ 2 + η :=
      ((by fun_prop : Continuous (fun z : E ↦ -‖z - x₀‖ ^ 2)).tendsto x_star).comp hx_sub
        (Iio_mem_nhds (by linarith))
    obtain ⟨k, hku, hkv, hkn⟩ := (hu_ev.and (hv_ev.and hnorm_ev)).exists
    have hpen : (0 : ℝ) ≤ (φ k : ℝ) / 2 * ‖x (φ k) - y (φ k)‖ ^ 2 := by positivity
    have hM_k := hM_le (φ k)
    have hx_star_M := hmax_a x_star hx_starK
    have h4η : ‖x_star - x₀‖ ^ 2 = 4 * η := by ring
    linarith
  rw [hx_star_eq] at hx_sub hy_sub
  have hpen_lim : Tendsto (fun k ↦ (φ k : ℝ) * ‖x (φ k) - y (φ k)‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hu_ev : ∀ᶠ k in atTop, δ * u_a (x (φ k)) < δ * u_a x₀ + ε / 4 := by
      have h1 := hua_usc x₀ hx₀K (u_a x₀ + ε / (4 * δ))
        (lt_add_of_pos_right _ (div_pos hε (mul_pos (by norm_num) hδ_pos)))
      have htend : Tendsto (x ∘ φ) atTop (𝓝[closure Ω] x₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_sub
          (Eventually.of_forall fun k ↦ hxK (φ k))
      filter_upwards [htend h1] with k hk
      have hmul := mul_lt_mul_of_pos_left hk hδ_pos
      have hcancel : δ * (ε / (4 * δ)) = ε / 4 := by field_simp [hδ_pos.ne']
      change δ * u_a (x (φ k)) < δ * (u_a x₀ + ε / (4 * δ)) at hmul
      linarith
    have hv_ev : ∀ᶠ k in atTop, -v_a (y (φ k)) < -v_a x₀ + ε / 4 := by
      have h1 := hva_lsc x₀ hx₀K (v_a x₀ - ε / 4) (sub_lt_self _ (div_pos hε (by norm_num)))
      have htend : Tendsto (y ∘ φ) atTop (𝓝[closure Ω] x₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_sub
          (Eventually.of_forall fun k ↦ hyK (φ k))
      filter_upwards [htend h1] with k hk
      change v_a x₀ - ε / 4 < v_a (y (φ k)) at hk
      linarith
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hu_ev.and hv_ev)
    refine ⟨K₀, fun k hk ↦ ?_⟩
    rcases hK₀ k hk with ⟨hku, hkv⟩
    have hM_k := hM_le (φ k)
    have hnx0 : 0 ≤ ‖x (φ k) - x₀‖ ^ 2 := sq_nonneg _
    have hnonneg : 0 ≤ (φ k : ℝ) * ‖x (φ k) - y (φ k)‖ ^ 2 := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith
  have hxΩ_ev : ∀ᶠ k in atTop, x (φ k) ∈ Ω := hx_sub (hΩ_open.mem_nhds hx₀)
  have hyΩ_ev : ∀ᶠ k in atTop, y (φ k) ∈ Ω := hy_sub (hΩ_open.mem_nhds hx₀)
  have hφ_ev : ∀ᶠ k in atTop, 0 < φ_a (x (φ k)) :=
    (hφ_cont x₀ hx₀K).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hx_sub (Eventually.of_forall fun k ↦ hxK (φ k))) (Ioi_mem_nhds hφ_pos)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hxΩ_ev.and (hyΩ_ev.and hφ_ev))
  let x' : ℕ → E := fun k ↦ x (φ (k + K₀))
  let y' : ℕ → E := fun k ↦ y (φ (k + K₀))
  let m' : ℕ → ℕ := fun k ↦ φ (k + K₀)
  have hx'Ω : ∀ k, x' k ∈ Ω := fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).1
  have hy'Ω : ∀ k, y' k ∈ Ω := fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2.1
  have hφ'pos : ∀ k, 0 < φ_a (x' k) := fun k ↦ (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2.2
  have hx'K : ∀ k, x' k ∈ closure Ω := fun k ↦ subset_closure (hx'Ω k)
  have hy'K : ∀ k, y' k ∈ closure Ω := fun k ↦ subset_closure (hy'Ω k)
  have hx'_lim : Tendsto x' atTop (𝓝 x₀) := hx_sub.comp (tendsto_add_atTop_nat K₀)
  have hy'_lim : Tendsto y' atTop (𝓝 x₀) := hy_sub.comp (tendsto_add_atTop_nat K₀)
  have hpen'_lim : Tendsto (fun k ↦ (m' k : ℝ) * ‖x' k - y' k‖ ^ 2) atTop (𝓝 0) :=
    hpen_lim.comp (tendsto_add_atTop_nat K₀)
  have hsub_ineq : ∀ k : ℕ,
      ‖(m' k : ℝ) • (x' k - y' k) + (2 : ℝ) • (x' k - x₀)‖ * f_a (x' k) +
        φ_a (x' k) * (δ * u_a (x' k)) ≤
      δ * c_a (x' k) + φ_a (x' k) * (δ * u_b (x' k)) := fun k ↦ by
    let ψ : E → ℝ := fun z ↦
      δ⁻¹ * ((m' k : ℝ) / 2 * ‖z - y' k‖ ^ 2 + ‖z - x₀‖ ^ 2)
    have hψ_cd : ContDiff ℝ 1 ψ := by
      have h1 : ContDiff ℝ 1 (fun z : E ↦ ‖z - y' k‖ ^ 2) :=
        ((contDiff_id (E := E)).sub contDiff_const).norm_sq ℝ
      have h2 : ContDiff ℝ 1 (fun z : E ↦ ‖z - x₀‖ ^ 2) :=
        ((contDiff_id (E := E)).sub contDiff_const).norm_sq ℝ
      exact contDiff_const.mul ((contDiff_const.mul h1).add h2)
    have hψ_max : IsLocalMaxOn (fun z ↦ u_a z - ψ z) Ω (x' k) := by
      refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
      have hle := hz_max (m' k) (⟨subset_closure hz, hy'K k⟩ : (z, y' k) ∈ K2)
      dsimp only [Set.mem_ofPred_eq, Ψ, ψ] at hle ⊢
      have hdiff : δ * (u_a z - u_a (x' k)) ≤
          ((m' k : ℝ) / 2 * ‖z - y' k‖ ^ 2 + ‖z - x₀‖ ^ 2) -
          ((m' k : ℝ) / 2 * ‖x' k - y' k‖ ^ 2 + ‖x' k - x₀‖ ^ 2) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hδ_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul] at hmul
      linarith
    have hψ_grad : gradient ψ (x' k) =
        δ⁻¹ • ((m' k : ℝ) • (x' k - y' k) + (2 : ℝ) • (x' k - x₀)) := by
      have h1 : ψ = δ⁻¹ • ((((m' k : ℝ) / 2) • fun z : E ↦ ‖z - y' k‖ ^ 2) +
          fun z : E ↦ ‖z - x₀‖ ^ 2) := by
        ext z; simp [ψ, smul_eq_mul]
      have hd1 : DifferentiableAt ℝ (((m' k : ℝ) / 2) • fun z : E ↦ ‖z - y' k‖ ^ 2) (x' k) :=
        ((TauCeti.hasGradientAt_norm_sq_sub (y' k) (x' k)).differentiableAt).const_smul _
      have hd2 : DifferentiableAt ℝ (fun z : E ↦ ‖z - x₀‖ ^ 2) (x' k) :=
        (TauCeti.hasGradientAt_norm_sq_sub x₀ (x' k)).differentiableAt
      rw [h1, TauCeti.gradient_const_smul, TauCeti.gradient_add hd1 hd2,
        TauCeti.gradient_const_smul, TauCeti.gradient_norm_sq_sub, TauCeti.gradient_norm_sq_sub]
      simp only [conj_trivial]
      rw [smul_smul, div_mul_cancel₀ _ two_ne_zero]
    have hs := hsub ψ hψ_cd (x' k) (hx'Ω k) hψ_max
    rw [hψ_grad, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)] at hs
    have hmul := mul_le_mul_of_nonneg_left hs hδ_pos.le
    have hcancel : δ * (δ⁻¹ * ‖(m' k : ℝ) • (x' k - y' k) + (2 : ℝ) • (x' k - x₀)‖ *
        f_a (x' k)) =
        ‖(m' k : ℝ) • (x' k - y' k) + (2 : ℝ) • (x' k - x₀)‖ * f_a (x' k) := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hδ_pos.ne', one_mul]
    linarith
  have hsup_ineq : ∀ k : ℕ,
      c_a (y' k) + φ_a (y' k) * v_b (y' k) ≤
        ‖(m' k : ℝ) • (x' k - y' k)‖ * f_a (y' k) + φ_a (y' k) * v_a (y' k) := fun k ↦ by
    let χ : E → ℝ := fun z ↦ -((m' k : ℝ) / 2 * ‖z - x' k‖ ^ 2)
    have hχ_cd : ContDiff ℝ 1 χ :=
      (contDiff_const.mul (((contDiff_id (E := E)).sub contDiff_const).norm_sq ℝ)).neg
    have hχ_min : IsLocalMinOn (fun z ↦ v_a z - χ z) Ω (y' k) := by
      refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
      have hle := hz_max (m' k) (⟨hx'K k, subset_closure hz⟩ : (x' k, z) ∈ K2)
      dsimp only [Set.mem_ofPred_eq, Ψ, χ] at hle ⊢
      rw [norm_sub_rev (x' k) z, norm_sub_rev (x' k) (y' k)] at hle
      linarith
    have hχ_grad : gradient χ (y' k) = (m' k : ℝ) • (x' k - y' k) := by
      have h1 : χ = -(((m' k : ℝ) / 2) • fun z : E ↦ ‖z - x' k‖ ^ 2) := by
        ext z; simp [χ, smul_eq_mul]
      rw [h1, TauCeti.gradient_neg, TauCeti.gradient_const_smul, TauCeti.gradient_norm_sq_sub]
      rw [conj_trivial, smul_smul, div_mul_cancel₀ _ two_ne_zero]
      module
    have hs := hsup χ hχ_cd (y' k) (hy'Ω k) hχ_min
    rwa [hχ_grad] at hs
  have hgrad_bdd : ∃ C : ℝ, ∀ k : ℕ,
      ‖(m' k : ℝ) • (x' k - y' k) + (2 : ℝ) • (x' k - x₀)‖ * f_a (x' k) ≤ C := by
    refine ⟨δ * B_c + B_φ * (δ * M_ub + δ * B_ua), fun k ↦ ?_⟩
    have hs := hsub_ineq k
    have hc_le : c_a (x' k) ≤ B_c := le_trans (le_abs_self _) (hB_c _ (hx'K k))
    have hφ_le : φ_a (x' k) ≤ B_φ := le_trans (le_abs_self _) (hB_φ _ (hx'K k))
    have hub_le : u_b (x' k) ≤ M_ub :=
      (hB_ub_top (mem_image_of_mem u_b (hx'K k))).trans (le_max_left _ _)
    have hua_le : -u_a (x' k) ≤ B_ua :=
      (neg_le_abs (u_a (x' k))).trans (hB_ua _ (hx'K k))
    have hdiff_ub : δ * u_b (x' k) - δ * u_a (x' k) ≤ δ * M_ub + δ * B_ua := by
      nlinarith [hδ_pos.le]
    have hdiff_nonneg : 0 ≤ δ * M_ub + δ * B_ua := by positivity
    have hprod_le : φ_a (x' k) * (δ * u_b (x' k) - δ * u_a (x' k)) ≤
        B_φ * (δ * M_ub + δ * B_ua) :=
      (mul_le_mul_of_nonneg_left hdiff_ub (hφ'pos k).le).trans
        (mul_le_mul_of_nonneg_right hφ_le hdiff_nonneg)
    nlinarith [hδ_pos.le, hφ'pos k]
  have hspeed_lim := hf_lim x' y' m' hx'Ω hy'Ω hx'_lim hy'_lim hpen'_lim hgrad_bdd
  let rhs : ℕ → ℝ := fun k ↦
    (δ * c_a (x' k) - c_a (y' k)) -
      (φ_a (x' k) - φ_a (y' k)) * (v_a (y' k) - v_b (y' k)) +
      2 * ‖x' k - x₀‖ * f_a (x' k) +
      ‖(m' k : ℝ) • (x' k - y' k)‖ * |f_a (x' k) - f_a (y' k)|
  have hrhs_ge : ∀ k : ℕ,
      φ_a (x' k) * ((δ * u_a (x' k) - v_a (y' k)) - (δ * u_b (x' k) - v_b (y' k))) ≤
        rhs k := fun k ↦ by
    have hs1 := hsub_ineq k
    have hs2 := hsup_ineq k
    set q : ℝ := ‖(m' k : ℝ) • (x' k - y' k)‖
    set q' : ℝ := ‖(m' k : ℝ) • (x' k - y' k) + (2 : ℝ) • (x' k - x₀)‖
    have hq_diff : q - q' ≤ 2 * ‖x' k - x₀‖ := by
      have hnorm : q - q' ≤
          ‖(m' k : ℝ) • (x' k - y' k) -
            ((m' k : ℝ) • (x' k - y' k) + (2 : ℝ) • (x' k - x₀))‖ :=
        norm_sub_norm_le _ _
      have hsimp : (m' k : ℝ) • (x' k - y' k) -
          ((m' k : ℝ) • (x' k - y' k) + (2 : ℝ) • (x' k - x₀)) =
          -((2 : ℝ) • (x' k - x₀)) := by abel
      rw [hsimp, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at hnorm
      exact hnorm
    have hgrad_diff : q * f_a (y' k) - q' * f_a (x' k) ≤
        2 * ‖x' k - x₀‖ * f_a (x' k) + q * |f_a (x' k) - f_a (y' k)| := by
      have h1 : (q - q') * f_a (x' k) ≤ 2 * ‖x' k - x₀‖ * f_a (x' k) :=
        mul_le_mul_of_nonneg_right hq_diff (hf_nonneg _ (hx'K k))
      have h2 : q * (f_a (y' k) - f_a (x' k)) ≤ q * |f_a (x' k) - f_a (y' k)| := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith
    have h1 : φ_a (x' k) * (δ * u_a (x' k)) - φ_a (x' k) * (δ * u_b (x' k)) ≤
        δ * c_a (x' k) - q' * f_a (x' k) := by
      dsimp only [q']
      linarith
    have h2 : φ_a (y' k) * v_b (y' k) - φ_a (y' k) * v_a (y' k) ≤
        q * f_a (y' k) - c_a (y' k) := by
      dsimp only [q]
      linarith
    calc φ_a (x' k) * ((δ * u_a (x' k) - v_a (y' k)) - (δ * u_b (x' k) - v_b (y' k)))
        = (φ_a (x' k) * (δ * u_a (x' k)) - φ_a (x' k) * (δ * u_b (x' k))) +
            (φ_a (y' k) * v_b (y' k) - φ_a (y' k) * v_a (y' k)) -
            (φ_a (x' k) - φ_a (y' k)) * (v_a (y' k) - v_b (y' k)) := by ring
      _ ≤ (δ * c_a (x' k) - q' * f_a (x' k)) + (q * f_a (y' k) - c_a (y' k)) -
            (φ_a (x' k) - φ_a (y' k)) * (v_a (y' k) - v_b (y' k)) := by linarith
      _ = (δ * c_a (x' k) - c_a (y' k)) -
            (φ_a (x' k) - φ_a (y' k)) * (v_a (y' k) - v_b (y' k)) +
            (q * f_a (y' k) - q' * f_a (x' k)) := by ring
      _ ≤ rhs k := by
          dsimp only [rhs, q]
          linarith
  have hc_lim_x := tendsto_continuousOn_comp hx₀K hc_cont hx'_lim hx'K
  have hc_lim_y := tendsto_continuousOn_comp hx₀K hc_cont hy'_lim hy'K
  have hφ_lim_x := tendsto_continuousOn_comp hx₀K hφ_cont hx'_lim hx'K
  have hφ_lim_y := tendsto_continuousOn_comp hx₀K hφ_cont hy'_lim hy'K
  have hf_lim_x := tendsto_continuousOn_comp hx₀K hf_cont hx'_lim hx'K
  have hφ_v_lim : Tendsto (fun k ↦ (φ_a (x' k) - φ_a (y' k)) * (v_a (y' k) - v_b (y' k)))
      atTop (𝓝 0) := by
    have hdiff0 : Tendsto (fun k ↦ φ_a (x' k) - φ_a (y' k)) atTop (𝓝 0) := by
      simpa using hφ_lim_x.sub hφ_lim_y
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hbound : ∀ k, ‖(φ_a (x' k) - φ_a (y' k)) * (v_a (y' k) - v_b (y' k))‖ ≤
        |φ_a (x' k) - φ_a (y' k)| * (B_va + B_vb) := fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (abs_sub _ _).trans (add_le_add (hB_va _ (hy'K k)) (hB_vb _ (hy'K k)))
    have hlim_b : Tendsto (fun k ↦ |φ_a (x' k) - φ_a (y' k)| * (B_va + B_vb)) atTop (𝓝 0) := by
      have habs : Tendsto (fun k ↦ |φ_a (x' k) - φ_a (y' k)|) atTop (𝓝 0) := by
        simpa using hdiff0.abs
      simpa using habs.mul_const (B_va + B_vb)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_b
      (fun k ↦ norm_nonneg _) hbound
  have hnorm_f_lim : Tendsto (fun k ↦ 2 * ‖x' k - x₀‖ * f_a (x' k)) atTop (𝓝 0) := by
    have hsub0 : Tendsto (fun k ↦ x' k - x₀) atTop (𝓝 0) := by
      have h := hx'_lim.sub (tendsto_const_nhds (x := x₀))
      rwa [sub_self] at h
    have hnx0 : Tendsto (fun k ↦ ‖x' k - x₀‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero (f := fun k ↦ x' k - x₀)).mp hsub0
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hnx0).mul hf_lim_x
  have hrhs_lim : Tendsto rhs atTop (𝓝 ((δ - 1) * c_a x₀)) := by
    have h1 : Tendsto (fun k ↦ δ * c_a (x' k) - c_a (y' k)) atTop (𝓝 ((δ - 1) * c_a x₀)) := by
      have h := (hc_lim_x.const_mul δ).sub hc_lim_y
      have heq : δ * c_a x₀ - c_a x₀ = (δ - 1) * c_a x₀ := by ring
      rwa [heq] at h
    simpa [rhs] using ((h1.sub hφ_v_lim).add hnorm_f_lim).add hspeed_lim
  have hmain_ineq : φ_a x₀ * (M - (δ * u_b x₀ - v_b x₀)) ≤ (δ - 1) * c_a x₀ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set η : ℝ := ε / φ_a x₀
    have hη_pos : 0 < η := div_pos hε hφ_pos
    have hu_ev : ∀ᶠ k in atTop, δ * u_b (x' k) < δ * u_b x₀ + η / 2 := by
      have h1 := hub_usc x₀ hx₀K (u_b x₀ + η / (2 * δ))
        (lt_add_of_pos_right _ (div_pos hη_pos (mul_pos (by norm_num) hδ_pos)))
      have htend : Tendsto x' atTop (𝓝[closure Ω] x₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx'_lim
          (Eventually.of_forall hx'K)
      filter_upwards [htend h1] with k hk
      have hmul := mul_lt_mul_of_pos_left hk hδ_pos
      have hcancel : δ * (η / (2 * δ)) = η / 2 := by field_simp [hδ_pos.ne']
      linarith
    have hv_ev : ∀ᶠ k in atTop, -v_b (y' k) < -v_b x₀ + η / 2 := by
      have h1 := hvb_lsc x₀ hx₀K (v_b x₀ - η / 2) (sub_lt_self _ (div_pos hη_pos (by norm_num)))
      have htend : Tendsto y' atTop (𝓝[closure Ω] x₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy'_lim
          (Eventually.of_forall hy'K)
      filter_upwards [htend h1] with k hk
      change v_b x₀ - η / 2 < v_b (y' k) at hk
      linarith
    have hlhs_ev : ∀ᶠ k in atTop,
        φ_a (x' k) * (M - (δ * u_b x₀ - v_b x₀) - η) ≤ rhs k := by
      filter_upwards [hu_ev, hv_ev] with k hku hkv
      have hM_k := hM_le (m' k)
      have hpen_k : 0 ≤ (m' k : ℝ) / 2 * ‖x' k - y' k‖ ^ 2 + ‖x' k - x₀‖ ^ 2 := by positivity
      have ha_k : M ≤ δ * u_a (x' k) - v_a (y' k) := by linarith
      have hb_k : δ * u_b (x' k) - v_b (y' k) ≤ δ * u_b x₀ - v_b x₀ + η := by linarith
      have hdiff_k : M - (δ * u_b x₀ - v_b x₀) - η ≤
          (δ * u_a (x' k) - v_a (y' k)) - (δ * u_b (x' k) - v_b (y' k)) := by linarith
      exact (mul_le_mul_of_nonneg_left hdiff_k (hφ'pos k).le).trans (hrhs_ge k)
    have hlim_lhs : Tendsto (fun k ↦ φ_a (x' k) * (M - (δ * u_b x₀ - v_b x₀) - η))
        atTop (𝓝 (φ_a x₀ * (M - (δ * u_b x₀ - v_b x₀) - η))) :=
      hφ_lim_x.mul_const _
    have hlim_le := le_of_tendsto_of_tendsto hlim_lhs hrhs_lim hlhs_ev
    have hcancel : φ_a x₀ * (M - (δ * u_b x₀ - v_b x₀) - η) =
        φ_a x₀ * (M - (δ * u_b x₀ - v_b x₀)) - ε := by
      have hmul : φ_a x₀ * η = ε := mul_div_cancel₀ ε hφ_pos.ne'
      linarith
    linarith
  rcases hstrict with hlt | hc_pos
  · have h1 : 0 < φ_a x₀ * (M - (δ * u_b x₀ - v_b x₀)) := mul_pos hφ_pos (sub_pos.mpr hlt)
    have h2 : (δ - 1) * c_a x₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδ_lt.le)
      hc_nonneg
    linarith
  · have h1 : 0 ≤ φ_a x₀ * (M - (δ * u_b x₀ - v_b x₀)) :=
      mul_nonneg hφ_pos.le (sub_nonneg.mpr hx₀_b)
    have h2 : (δ - 1) * c_a x₀ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hδ_lt) hc_pos
    linarith

private lemma speed_limit_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} {f : E → ℝ} {L : NNReal}
    (hf_lip : LipschitzOnWith L f (closure Ω)) {x y : ℕ → E} {m : ℕ → ℕ}
    (hx : ∀ n, x n ∈ Ω) (hy : ∀ n, y n ∈ Ω)
    (hpen : Tendsto (fun n ↦ (m n : ℝ) * ‖x n - y n‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(m n : ℝ) • (x n - y n)‖ * |f (x n) - f (y n)|) atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ, ‖(m n : ℝ) • (x n - y n)‖ * |f (x n) - f (y n)| ≤
      (L : ℝ) * ((m n : ℝ) * ‖x n - y n‖ ^ 2) := fun n ↦ by
    have hdist := hf_lip.dist_le_mul (x n) (subset_closure (hx n)) (y n) (subset_closure (hy n))
    rw [Real.dist_eq, dist_eq_norm] at hdist
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc (m n : ℝ) * ‖x n - y n‖ * |f (x n) - f (y n)|
        ≤ (m n : ℝ) * ‖x n - y n‖ * ((L : ℝ) * ‖x n - y n‖) := by gcongr
      _ = (L : ℝ) * ((m n : ℝ) * ‖x n - y n‖ ^ 2) := by ring
  have hlim_rhs : Tendsto (fun n ↦ (L : ℝ) * ((m n : ℝ) * ‖x n - y n‖ ^ 2)) atTop (𝓝 0) := by
    simpa using hpen.const_mul (L : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun n ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _)) hbound

private lemma speed_limit_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hK : IsCompact (closure Ω)) {f : E → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hf_pos : ∀ x ∈ closure Ω, 0 < f x)
    (x₀ : E) (hx₀ : x₀ ∈ Ω) {x y : ℕ → E} {m : ℕ → ℕ}
    (hx : ∀ n, x n ∈ Ω) (hy : ∀ n, y n ∈ Ω)
    (hx_lim : Tendsto x atTop (𝓝 x₀)) (hy_lim : Tendsto y atTop (𝓝 x₀))
    (hgrad_bdd : ∃ C : ℝ, ∀ n,
      ‖(m n : ℝ) • (x n - y n) + (2 : ℝ) • (x n - x₀)‖ * f (x n) ≤ C) :
    Tendsto (fun n ↦ ‖(m n : ℝ) • (x n - y n)‖ * |f (x n) - f (y n)|) atTop (𝓝 0) := by
  have hx₀K : x₀ ∈ closure Ω := subset_closure hx₀
  obtain ⟨z_min, hz_minK, hz_min⟩ := hK.exists_isMinOn ⟨x₀, hx₀K⟩ hf_cont
  set c_min : ℝ := f z_min
  have hc_min_pos : 0 < c_min := hf_pos z_min hz_minK
  rcases hgrad_bdd with ⟨C, hC⟩
  have hp_bdd : ∀ n : ℕ,
      ‖(m n : ℝ) • (x n - y n)‖ ≤ C / c_min + 2 * ‖x n - x₀‖ := fun n ↦ by
    have hle1 : ‖(m n : ℝ) • (x n - y n) + (2 : ℝ) • (x n - x₀)‖ * c_min ≤ C :=
      (mul_le_mul_of_nonneg_left (hz_min (subset_closure (hx n))) (norm_nonneg _)).trans (hC n)
    have hle2 : ‖(m n : ℝ) • (x n - y n) + (2 : ℝ) • (x n - x₀)‖ ≤ C / c_min :=
      (le_div_iff₀ hc_min_pos).mpr hle1
    have htri : ‖(m n : ℝ) • (x n - y n)‖ ≤
        ‖(m n : ℝ) • (x n - y n) + (2 : ℝ) • (x n - x₀)‖ + 2 * ‖x n - x₀‖ := by
      have h := norm_sub_le ((m n : ℝ) • (x n - y n) + (2 : ℝ) • (x n - x₀))
        ((2 : ℝ) • (x n - x₀))
      have hsimp : (m n : ℝ) • (x n - y n) + (2 : ℝ) • (x n - x₀) - (2 : ℝ) • (x n - x₀) =
          (m n : ℝ) • (x n - y n) := by abel
      rw [hsimp, norm_smul (2 : ℝ), Real.norm_of_nonneg (by positivity)] at h
      exact h
    linarith
  have hfx := tendsto_continuousOn_comp hx₀K hf_cont hx_lim fun n ↦ subset_closure (hx n)
  have hfy := tendsto_continuousOn_comp hx₀K hf_cont hy_lim fun n ↦ subset_closure (hy n)
  have hf_diff : Tendsto (fun n ↦ |f (x n) - f (y n)|) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ f (x n) - f (y n)) atTop (𝓝 0) := by
      simpa using hfx.sub hfy
    simpa using hsub.abs
  have hp_lim_bdd : Tendsto (fun n ↦ C / c_min + 2 * ‖x n - x₀‖) atTop (𝓝 (C / c_min)) := by
    have hsub0 : Tendsto (fun n ↦ x n - x₀) atTop (𝓝 0) := by
      have h := hx_lim.sub (tendsto_const_nhds (x := x₀))
      rwa [sub_self] at h
    have hnx0 : Tendsto (fun n ↦ ‖x n - x₀‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero (f := fun n ↦ x n - x₀)).mp hsub0
    simpa using tendsto_const_nhds.add (hnx0.const_mul 2)
  have hrhs_lim : Tendsto (fun n ↦ (C / c_min + 2 * ‖x n - x₀‖) * |f (x n) - f (y n)|)
      atTop (𝓝 0) := by
    simpa using hp_lim_bdd.mul hf_diff
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_lim
    (fun n ↦ mul_nonneg (norm_nonneg _) (abs_nonneg _)) (fun n ↦ ?_)
  exact mul_le_mul_of_nonneg_right (hp_bdd n) (abs_nonneg _)

private lemma comparison_principle_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ}
    (hφ₁_cont : ContinuousOn φ₁ (closure Ω))
    (hφ₂_cont : ContinuousOn φ₂ (closure Ω))
    (hlam_cont : ContinuousOn lam (closure Ω))
    (hR_cont : ContinuousOn R (closure Ω))
    (hK₁_cont : ContinuousOn K₁ (closure Ω))
    (hK₂_cont : ContinuousOn K₂ (closure Ω))
    (hf₁_cont : ContinuousOn f₁ (closure Ω))
    (hf₂_cont : ContinuousOn f₂ (closure Ω))
    (hφ₁_pos : ∀ x ∈ closure Ω, 0 < φ₁ x)
    (hφ₂_pos : ∀ x ∈ closure Ω, 0 < φ₂ x)
    (hlam_nonneg : ∀ x ∈ closure Ω, 0 ≤ lam x)
    (hR_nonneg : ∀ x ∈ closure Ω, 0 ≤ R x)
    (hK₁_nonneg : ∀ x ∈ closure Ω, 0 ≤ K₁ x)
    (hK₂_nonneg : ∀ x ∈ closure Ω, 0 ≤ K₂ x)
    (hf₁_nonneg : ∀ x ∈ closure Ω, 0 ≤ f₁ x)
    (hf₂_nonneg : ∀ x ∈ closure Ω, 0 ≤ f₂ x)
    {u v : E → ℝ × ℝ}
    (hu_bdd : Bornology.IsBounded (u '' closure Ω))
    (hv_bdd : Bornology.IsBounded (v '' closure Ω))
    (hu₁_usc : UpperSemicontinuousOn (fun x ↦ (u x).1) (closure Ω))
    (hu₂_usc : UpperSemicontinuousOn (fun x ↦ (u x).2) (closure Ω))
    (hv₁_lsc : LowerSemicontinuousOn (fun x ↦ (v x).1) (closure Ω))
    (hv₂_lsc : LowerSemicontinuousOn (fun x ↦ (v x).2) (closure Ω))
    (hu_sub : IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u)
    (hv_sup : IsViscositySupersolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ v)
    (hbdry : ∀ x ∈ aubrySet Ω K₁ K₂ lam R φ₂ ∪ frontier Ω, (u x).1 ≤ (v x).1 ∧ (u x).2 ≤ (v x).2)
    (hf₁_lim : ∀ x₀ ∈ Ω, ∀ (x y : ℕ → E) (m : ℕ → ℕ),
      (∀ n, x n ∈ Ω) → (∀ n, y n ∈ Ω) →
      Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 x₀) →
      Tendsto (fun n ↦ (m n : ℝ) * ‖x n - y n‖ ^ 2) atTop (𝓝 0) →
      (∃ C : ℝ, ∀ n, ‖(m n : ℝ) • (x n - y n) + (2 : ℝ) • (x n - x₀)‖ * f₁ (x n) ≤ C) →
      Tendsto (fun n ↦ ‖(m n : ℝ) • (x n - y n)‖ * |f₁ (x n) - f₁ (y n)|) atTop (𝓝 0))
    (hf₂_lim : ∀ x₀ ∈ Ω, ∀ (x y : ℕ → E) (m : ℕ → ℕ),
      (∀ n, x n ∈ Ω) → (∀ n, y n ∈ Ω) →
      Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 x₀) →
      Tendsto (fun n ↦ (m n : ℝ) * ‖x n - y n‖ ^ 2) atTop (𝓝 0) →
      (∃ C : ℝ, ∀ n, ‖(m n : ℝ) • (x n - y n) + (2 : ℝ) • (x n - x₀)‖ * f₂ (x n) ≤ C) →
      Tendsto (fun n ↦ ‖(m n : ℝ) • (x n - y n)‖ * |f₂ (x n) - f₂ (y n)|) atTop (𝓝 0)) :
    ∀ x ∈ closure Ω, (u x).1 ≤ (v x).1 ∧ (u x).2 ≤ (v x).2 := by
  rcases eq_empty_or_nonempty (closure Ω) with h_empty | h_ne
  · intro x hx
    rw [h_empty] at hx
    exact (notMem_empty x hx).elim
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hu₁_bdd := isBounded_fst_image hu_bdd
  have hu₂_bdd := isBounded_snd_image hu_bdd
  have hv₁_bdd := isBounded_fst_image hv_bdd
  have hv₂_bdd := isBounded_snd_image hv_bdd
  obtain ⟨B_v₁, hB_v₁_nn, hB_v₁⟩ := exists_abs_le_of_isBounded_image hv₁_bdd
  obtain ⟨B_v₂, _, hB_v₂⟩ := exists_abs_le_of_isBounded_image hv₂_bdd
  set C_v : ℝ := max B_v₁ B_v₂
  have hC_v_nn : 0 ≤ C_v := le_max_of_le_left hB_v₁_nn
  have hc₁_cont : ContinuousOn (fun x ↦ K₁ x + lam x * R x) (closure Ω) :=
    hK₁_cont.add (hlam_cont.mul hR_cont)
  have hc₂_cont : ContinuousOn (fun x ↦ K₂ x + φ₂ x * R x) (closure Ω) :=
    hK₂_cont.add (hφ₂_cont.mul hR_cont)
  rw [isViscositySubsolution_def] at hu_sub
  rw [isViscositySupersolution_def] at hv_sup
  have hdelta_bound : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ x ∈ closure Ω,
        δ * (u x).1 - (v x).1 ≤ (1 - δ) * C_v ∧ δ * (u x).2 - (v x).2 ≤ (1 - δ) * C_v := by
    intro δ hδ_pos hδ_lt
    let g₁ : E → ℝ := fun x ↦ δ * (u x).1 - (v x).1
    let g₂ : E → ℝ := fun x ↦ δ * (u x).2 - (v x).2
    have hg₁_usc : UpperSemicontinuousOn g₁ (closure Ω) :=
      (upperSemicontinuousOn_const_mul hδ_pos.le hu₁_usc).add
        (upperSemicontinuousOn_neg_of_lsc hv₁_lsc)
    have hg₂_usc : UpperSemicontinuousOn g₂ (closure Ω) :=
      (upperSemicontinuousOn_const_mul hδ_pos.le hu₂_usc).add
        (upperSemicontinuousOn_neg_of_lsc hv₂_lsc)
    obtain ⟨x₀, hx₀K, hx₀_max⟩ := (hg₁_usc.sup hg₂_usc).exists_isMaxOn h_ne hK
    set M : ℝ := max (g₁ x₀) (g₂ x₀)
    have hM_ge₁ : ∀ x ∈ closure Ω, g₁ x ≤ M :=
      fun x hx ↦ (le_max_left (g₁ x) (g₂ x)).trans (hx₀_max hx)
    have hM_ge₂ : ∀ x ∈ closure Ω, g₂ x ≤ M :=
      fun x hx ↦ (le_max_right (g₁ x) (g₂ x)).trans (hx₀_max hx)
    have hM_le_Cv : M ≤ (1 - δ) * C_v := by
      by_cases hM_nonpos : M ≤ 0
      · exact hM_nonpos.trans (mul_nonneg (sub_nonneg.mpr hδ_lt.le) hC_v_nn)
      push Not at hM_nonpos
      by_cases hx₀_bdry : x₀ ∈ aubrySet Ω K₁ K₂ lam R φ₂ ∪ frontier Ω
      · obtain ⟨huv₁, huv₂⟩ := hbdry x₀ hx₀_bdry
        have hcomp_le : ∀ (ua va : ℝ), ua ≤ va → |va| ≤ C_v → δ * ua - va ≤ (1 - δ) * C_v :=
          fun ua va huv hva ↦ by
            have h1 : δ * ua - va ≤ (δ - 1) * va := by nlinarith
            have h2 : (δ - 1) * va ≤ (1 - δ) * |va| := by nlinarith [neg_le_abs va]
            have h3 : (1 - δ) * |va| ≤ (1 - δ) * C_v :=
              mul_le_mul_of_nonneg_left hva (sub_nonneg.mpr hδ_lt.le)
            exact h1.trans (h2.trans h3)
        exact max_le
          (hcomp_le (u x₀).1 (v x₀).1 huv₁ ((hB_v₁ x₀ hx₀K).trans (le_max_left _ _)))
          (hcomp_le (u x₀).2 (v x₀).2 huv₂ ((hB_v₂ x₀ hx₀K).trans (le_max_right _ _)))
      · exfalso
        rw [mem_union, not_or] at hx₀_bdry
        rcases hx₀_bdry with ⟨hx₀_not_A, hx₀_not_fr⟩
        have hx₀Ω : x₀ ∈ Ω := by
          by_contra hx₀_nΩ
          exact hx₀_not_fr
            ((frontier_eq_closure_inter_closure (s := Ω)).symm ▸ ⟨hx₀K, subset_closure hx₀_nΩ⟩)
        have hc₁_nn : 0 ≤ K₁ x₀ + lam x₀ * R x₀ :=
          add_nonneg (hK₁_nonneg x₀ hx₀K) (mul_nonneg (hlam_nonneg x₀ hx₀K) (hR_nonneg x₀ hx₀K))
        have hc₂_nn : 0 ≤ K₂ x₀ + φ₂ x₀ * R x₀ :=
          add_nonneg (hK₂_nonneg x₀ hx₀K)
            (mul_nonneg (hφ₂_pos x₀ hx₀K).le (hR_nonneg x₀ hx₀K))
        have hc_pos_or : 0 < K₁ x₀ + lam x₀ * R x₀ ∨ 0 < K₂ x₀ + φ₂ x₀ * R x₀ := by
          by_contra hneg
          push Not at hneg
          exact hx₀_not_A (mem_aubrySet_iff.mpr
            ⟨hx₀Ω, le_antisymm hneg.1 hc₁_nn, le_antisymm hneg.2 hc₂_nn⟩)
        have hrun₁ : (δ * (u x₀).1 - (v x₀).1 = M) →
            (δ * (u x₀).2 - (v x₀).2 < M ∨ 0 < K₁ x₀ + lam x₀ * R x₀) → False :=
          fun heq hst ↦ comparison_interior_contradiction hΩ_open hΩ_bdd hx₀Ω hδ_pos hδ_lt
            hφ₁_cont hc₁_cont hf₁_cont (hφ₁_pos x₀ hx₀K) hc₁_nn hf₁_nonneg
            hu₁_bdd hv₁_bdd hv₂_bdd hu₁_usc hu₂_usc hv₁_lsc hv₂_lsc
            hu_sub.1 hv_sup.1 hM_ge₁ heq (hM_ge₂ x₀ hx₀K) hst (hf₁_lim x₀ hx₀Ω)
        have hrun₂ : (δ * (u x₀).2 - (v x₀).2 = M) →
            (δ * (u x₀).1 - (v x₀).1 < M ∨ 0 < K₂ x₀ + φ₂ x₀ * R x₀) → False :=
          fun heq hst ↦ comparison_interior_contradiction hΩ_open hΩ_bdd hx₀Ω hδ_pos hδ_lt
            hφ₂_cont hc₂_cont hf₂_cont (hφ₂_pos x₀ hx₀K) hc₂_nn hf₂_nonneg
            hu₂_bdd hv₂_bdd hv₁_bdd hu₂_usc hu₁_usc hv₂_lsc hv₁_lsc
            hu_sub.2 hv_sup.2 hM_ge₂ heq (hM_ge₁ x₀ hx₀K) hst (hf₂_lim x₀ hx₀Ω)
        rcases le_total (g₁ x₀) (g₂ x₀) with hle | hle
        · have heq₂ : δ * (u x₀).2 - (v x₀).2 = M := (max_eq_right hle).symm
          rcases lt_or_eq_of_le hle with hlt | heq₁₂
          · exact hrun₂ heq₂ (Or.inl (hlt.trans_eq heq₂))
          · have heq₁ : δ * (u x₀).1 - (v x₀).1 = M := heq₁₂.trans heq₂
            rcases hc_pos_or with hc₁ | hc₂
            · exact hrun₁ heq₁ (Or.inr hc₁)
            · exact hrun₂ heq₂ (Or.inr hc₂)
        · have heq₁ : δ * (u x₀).1 - (v x₀).1 = M := (max_eq_left hle).symm
          rcases lt_or_eq_of_le hle with hlt | heq₂₁
          · exact hrun₁ heq₁ (Or.inl (hlt.trans_eq heq₁))
          · have heq₂ : δ * (u x₀).2 - (v x₀).2 = M := heq₂₁.trans heq₁
            rcases hc_pos_or with hc₁ | hc₂
            · exact hrun₁ heq₁ (Or.inr hc₁)
            · exact hrun₂ heq₂ (Or.inr hc₂)
    exact fun x hx ↦ ⟨(hM_ge₁ x hx).trans hM_le_Cv, (hM_ge₂ x hx).trans hM_le_Cv⟩
  intro x hx
  let δn : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hδn_pos : ∀ n : ℕ, 0 < δn n := fun n ↦ by
    have h : (1 : ℝ) / ((n : ℝ) + 2) < 1 := div_lt_one (by positivity) |>.mpr (by linarith)
    linarith
  have hδn_lt : ∀ n : ℕ, δn n < 1 := fun n ↦ by
    have h : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hδn_lim : Tendsto δn atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [δn] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (1 - δn n) * C_v) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hδn_lim).mul_const C_v
  have h1 : (u x).1 ≤ (v x).1 := by
    have hlim_lhs : Tendsto (fun n : ℕ ↦ δn n * (u x).1 - (v x).1)
        atTop (𝓝 ((u x).1 - (v x).1)) := by
      simpa using (hδn_lim.mul_const (u x).1).sub tendsto_const_nhds
    have hle := le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs
      fun n ↦ (hdelta_bound (δn n) (hδn_pos n) (hδn_lt n) x hx).1
    linarith
  have h2 : (u x).2 ≤ (v x).2 := by
    have hlim_lhs : Tendsto (fun n : ℕ ↦ δn n * (u x).2 - (v x).2)
        atTop (𝓝 ((u x).2 - (v x).2)) := by
      simpa using (hδn_lim.mul_const (u x).2).sub tendsto_const_nhds
    have hle := le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs
      fun n ↦ (hdelta_bound (δn n) (hδn_pos n) (hδn_lt n) x hx).2
    linarith
  exact ⟨h1, h2⟩

/-- Comparison principle for viscosity subsolutions and supersolutions of the weakly coupled
eikonal system on a bounded open set `Ω` with Lipschitz continuous speeds `f₁, f₂`. -/
theorem comparison_principle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ}
    (hφ₁_cont : ContinuousOn φ₁ (closure Ω))
    (hφ₂_cont : ContinuousOn φ₂ (closure Ω))
    (hlam_cont : ContinuousOn lam (closure Ω))
    (hR_cont : ContinuousOn R (closure Ω))
    (hK₁_cont : ContinuousOn K₁ (closure Ω))
    (hK₂_cont : ContinuousOn K₂ (closure Ω))
    (hf₁_cont : ContinuousOn f₁ (closure Ω))
    (hf₂_cont : ContinuousOn f₂ (closure Ω))
    (hφ₁_pos : ∀ x ∈ closure Ω, 0 < φ₁ x)
    (hφ₂_pos : ∀ x ∈ closure Ω, 0 < φ₂ x)
    (hlam_nonneg : ∀ x ∈ closure Ω, 0 ≤ lam x)
    (hR_nonneg : ∀ x ∈ closure Ω, 0 ≤ R x)
    (hK₁_nonneg : ∀ x ∈ closure Ω, 0 ≤ K₁ x)
    (hK₂_nonneg : ∀ x ∈ closure Ω, 0 ≤ K₂ x)
    (hf₁_nonneg : ∀ x ∈ closure Ω, 0 ≤ f₁ x)
    (hf₂_nonneg : ∀ x ∈ closure Ω, 0 ≤ f₂ x)
    (hf₁_lip : ∃ L₁ : NNReal, LipschitzOnWith L₁ f₁ (closure Ω))
    (hf₂_lip : ∃ L₂ : NNReal, LipschitzOnWith L₂ f₂ (closure Ω))
    {u v : E → ℝ × ℝ}
    (hu_bdd : Bornology.IsBounded (u '' closure Ω))
    (hv_bdd : Bornology.IsBounded (v '' closure Ω))
    (hu₁_usc : UpperSemicontinuousOn (fun x ↦ (u x).1) (closure Ω))
    (hu₂_usc : UpperSemicontinuousOn (fun x ↦ (u x).2) (closure Ω))
    (hv₁_lsc : LowerSemicontinuousOn (fun x ↦ (v x).1) (closure Ω))
    (hv₂_lsc : LowerSemicontinuousOn (fun x ↦ (v x).2) (closure Ω))
    (hu_sub : IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u)
    (hv_sup : IsViscositySupersolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ v)
    (hbdry : ∀ x ∈ aubrySet Ω K₁ K₂ lam R φ₂ ∪ frontier Ω,
      (u x).1 ≤ (v x).1 ∧ (u x).2 ≤ (v x).2) :
    ∀ x ∈ closure Ω, (u x).1 ≤ (v x).1 ∧ (u x).2 ≤ (v x).2 := by
  rcases hf₁_lip with ⟨L₁, hL₁⟩
  rcases hf₂_lip with ⟨L₂, hL₂⟩
  exact comparison_principle_aux hΩ_open hΩ_bdd hφ₁_cont hφ₂_cont hlam_cont hR_cont hK₁_cont
    hK₂_cont hf₁_cont hf₂_cont hφ₁_pos hφ₂_pos hlam_nonneg hR_nonneg hK₁_nonneg hK₂_nonneg
    hf₁_nonneg hf₂_nonneg hu_bdd hv_bdd hu₁_usc hu₂_usc hv₁_lsc hv₂_lsc hu_sub hv_sup hbdry
    (fun _ _ _ _ _ hx hy _ _ hpen _ ↦ speed_limit_of_lipschitzOnWith hL₁ hx hy hpen)
    (fun _ _ _ _ _ hx hy _ _ hpen _ ↦ speed_limit_of_lipschitzOnWith hL₂ hx hy hpen)

/-- Comparison principle for viscosity subsolutions and supersolutions of the weakly coupled
eikonal system on a bounded open set `Ω` when the speeds `f₁, f₂` are strictly positive on
`closure Ω`. -/
theorem comparison_principle_of_pos_speeds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ}
    (hφ₁_cont : ContinuousOn φ₁ (closure Ω))
    (hφ₂_cont : ContinuousOn φ₂ (closure Ω))
    (hlam_cont : ContinuousOn lam (closure Ω))
    (hR_cont : ContinuousOn R (closure Ω))
    (hK₁_cont : ContinuousOn K₁ (closure Ω))
    (hK₂_cont : ContinuousOn K₂ (closure Ω))
    (hf₁_cont : ContinuousOn f₁ (closure Ω))
    (hf₂_cont : ContinuousOn f₂ (closure Ω))
    (hφ₁_pos : ∀ x ∈ closure Ω, 0 < φ₁ x)
    (hφ₂_pos : ∀ x ∈ closure Ω, 0 < φ₂ x)
    (hlam_nonneg : ∀ x ∈ closure Ω, 0 ≤ lam x)
    (hR_nonneg : ∀ x ∈ closure Ω, 0 ≤ R x)
    (hK₁_nonneg : ∀ x ∈ closure Ω, 0 ≤ K₁ x)
    (hK₂_nonneg : ∀ x ∈ closure Ω, 0 ≤ K₂ x)
    (hf₁_pos : ∀ x ∈ closure Ω, 0 < f₁ x)
    (hf₂_pos : ∀ x ∈ closure Ω, 0 < f₂ x)
    {u v : E → ℝ × ℝ}
    (hu_bdd : Bornology.IsBounded (u '' closure Ω))
    (hv_bdd : Bornology.IsBounded (v '' closure Ω))
    (hu₁_usc : UpperSemicontinuousOn (fun x ↦ (u x).1) (closure Ω))
    (hu₂_usc : UpperSemicontinuousOn (fun x ↦ (u x).2) (closure Ω))
    (hv₁_lsc : LowerSemicontinuousOn (fun x ↦ (v x).1) (closure Ω))
    (hv₂_lsc : LowerSemicontinuousOn (fun x ↦ (v x).2) (closure Ω))
    (hu_sub : IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u)
    (hv_sup : IsViscositySupersolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ v)
    (hbdry : ∀ x ∈ aubrySet Ω K₁ K₂ lam R φ₂ ∪ frontier Ω,
      (u x).1 ≤ (v x).1 ∧ (u x).2 ≤ (v x).2) :
    ∀ x ∈ closure Ω, (u x).1 ≤ (v x).1 ∧ (u x).2 ≤ (v x).2 :=
  comparison_principle_aux hΩ_open hΩ_bdd hφ₁_cont hφ₂_cont hlam_cont hR_cont hK₁_cont hK₂_cont
    hf₁_cont hf₂_cont hφ₁_pos hφ₂_pos hlam_nonneg hR_nonneg hK₁_nonneg hK₂_nonneg
    (fun x hx ↦ (hf₁_pos x hx).le) (fun x hx ↦ (hf₂_pos x hx).le)
    hu_bdd hv_bdd hu₁_usc hu₂_usc hv₁_lsc hv₂_lsc hu_sub hv_sup hbdry
    (fun x₀ hx₀ _ _ _ hx hy hx_lim hy_lim _ hgrad ↦
      speed_limit_of_pos hΩ_bdd.isCompact_closure hf₁_cont hf₁_pos x₀ hx₀ hx hy hx_lim hy_lim hgrad)
    (fun x₀ hx₀ _ _ _ hx hy hx_lim hy_lim _ hgrad ↦
      speed_limit_of_pos hΩ_bdd.isCompact_closure hf₂_cont hf₂_pos x₀ hx₀ hx hy hx_lim hy_lim hgrad)

end Comparison

/-! ### 3. Uniqueness of Viscosity Solutions -/

section Uniqueness

/-- Uniqueness of continuous viscosity solutions of the weakly coupled eikonal system on a
bounded open set `Ω` prescribed on `aubrySet Ω K₁ K₂ lam R φ₂ ∪ frontier Ω`. -/
theorem eq_of_isViscositySolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ}
    (hφ₁_cont : ContinuousOn φ₁ (closure Ω))
    (hφ₂_cont : ContinuousOn φ₂ (closure Ω))
    (hlam_cont : ContinuousOn lam (closure Ω))
    (hR_cont : ContinuousOn R (closure Ω))
    (hK₁_cont : ContinuousOn K₁ (closure Ω))
    (hK₂_cont : ContinuousOn K₂ (closure Ω))
    (hf₁_cont : ContinuousOn f₁ (closure Ω))
    (hf₂_cont : ContinuousOn f₂ (closure Ω))
    (hφ₁_pos : ∀ x ∈ closure Ω, 0 < φ₁ x)
    (hφ₂_pos : ∀ x ∈ closure Ω, 0 < φ₂ x)
    (hlam_nonneg : ∀ x ∈ closure Ω, 0 ≤ lam x)
    (hR_nonneg : ∀ x ∈ closure Ω, 0 ≤ R x)
    (hK₁_nonneg : ∀ x ∈ closure Ω, 0 ≤ K₁ x)
    (hK₂_nonneg : ∀ x ∈ closure Ω, 0 ≤ K₂ x)
    (hf₁_nonneg : ∀ x ∈ closure Ω, 0 ≤ f₁ x)
    (hf₂_nonneg : ∀ x ∈ closure Ω, 0 ≤ f₂ x)
    (hf₁_lip : ∃ L₁ : NNReal, LipschitzOnWith L₁ f₁ (closure Ω))
    (hf₂_lip : ∃ L₂ : NNReal, LipschitzOnWith L₂ f₂ (closure Ω))
    {u v : E → ℝ × ℝ}
    (hu_cont : ContinuousOn u (closure Ω))
    (hv_cont : ContinuousOn v (closure Ω))
    (hu_sol : IsViscositySolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u)
    (hv_sol : IsViscositySolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ v)
    (hbdry : ∀ x ∈ aubrySet Ω K₁ K₂ lam R φ₂ ∪ frontier Ω, u x = v x) :
    ∀ x ∈ closure Ω, u x = v x := by
  have hK : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hu_bdd : Bornology.IsBounded (u '' closure Ω) :=
    (hK.image_of_continuousOn hu_cont).isBounded
  have hv_bdd : Bornology.IsBounded (v '' closure Ω) :=
    (hK.image_of_continuousOn hv_cont).isBounded
  have hu₁_cont : ContinuousOn (fun x ↦ (u x).1) (closure Ω) :=
    continuous_fst.comp_continuousOn hu_cont
  have hu₂_cont : ContinuousOn (fun x ↦ (u x).2) (closure Ω) :=
    continuous_snd.comp_continuousOn hu_cont
  have hv₁_cont : ContinuousOn (fun x ↦ (v x).1) (closure Ω) :=
    continuous_fst.comp_continuousOn hv_cont
  have hv₂_cont : ContinuousOn (fun x ↦ (v x).2) (closure Ω) :=
    continuous_snd.comp_continuousOn hv_cont
  rw [isViscositySolution_iff] at hu_sol hv_sol
  have huv := comparison_principle hΩ_open hΩ_bdd hφ₁_cont hφ₂_cont hlam_cont hR_cont hK₁_cont
    hK₂_cont hf₁_cont hf₂_cont hφ₁_pos hφ₂_pos hlam_nonneg hR_nonneg hK₁_nonneg hK₂_nonneg
    hf₁_nonneg hf₂_nonneg hf₁_lip hf₂_lip hu_bdd hv_bdd
    hu₁_cont.upperSemicontinuousOn hu₂_cont.upperSemicontinuousOn
    hv₁_cont.lowerSemicontinuousOn hv₂_cont.lowerSemicontinuousOn
    hu_sol.1 hv_sol.2 (fun x hx ↦ ⟨(hbdry x hx).symm ▸ le_rfl, (hbdry x hx).symm ▸ le_rfl⟩)
  have hvu := comparison_principle hΩ_open hΩ_bdd hφ₁_cont hφ₂_cont hlam_cont hR_cont hK₁_cont
    hK₂_cont hf₁_cont hf₂_cont hφ₁_pos hφ₂_pos hlam_nonneg hR_nonneg hK₁_nonneg hK₂_nonneg
    hf₁_nonneg hf₂_nonneg hf₁_lip hf₂_lip hv_bdd hu_bdd
    hv₁_cont.upperSemicontinuousOn hv₂_cont.upperSemicontinuousOn
    hu₁_cont.lowerSemicontinuousOn hu₂_cont.lowerSemicontinuousOn
    hv_sol.1 hu_sol.2 (fun x hx ↦ ⟨(hbdry x hx) ▸ le_rfl, (hbdry x hx) ▸ le_rfl⟩)
  intro x hx
  exact Prod.ext (le_antisymm (huv x hx).1 (hvu x hx).1) (le_antisymm (huv x hx).2 (hvu x hx).2)

/-- Uniqueness of continuous viscosity solutions of the weakly coupled eikonal system on a
bounded open set `Ω` with empty Aubry set `aubrySet Ω K₁ K₂ lam R φ₂ = ∅`, prescribed only on
`frontier Ω`. -/
theorem eq_of_isViscositySolution_of_aubrySet_empty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ}
    (hφ₁_cont : ContinuousOn φ₁ (closure Ω))
    (hφ₂_cont : ContinuousOn φ₂ (closure Ω))
    (hlam_cont : ContinuousOn lam (closure Ω))
    (hR_cont : ContinuousOn R (closure Ω))
    (hK₁_cont : ContinuousOn K₁ (closure Ω))
    (hK₂_cont : ContinuousOn K₂ (closure Ω))
    (hf₁_cont : ContinuousOn f₁ (closure Ω))
    (hf₂_cont : ContinuousOn f₂ (closure Ω))
    (hφ₁_pos : ∀ x ∈ closure Ω, 0 < φ₁ x)
    (hφ₂_pos : ∀ x ∈ closure Ω, 0 < φ₂ x)
    (hlam_nonneg : ∀ x ∈ closure Ω, 0 ≤ lam x)
    (hR_nonneg : ∀ x ∈ closure Ω, 0 ≤ R x)
    (hK₁_nonneg : ∀ x ∈ closure Ω, 0 ≤ K₁ x)
    (hK₂_nonneg : ∀ x ∈ closure Ω, 0 ≤ K₂ x)
    (hf₁_nonneg : ∀ x ∈ closure Ω, 0 ≤ f₁ x)
    (hf₂_nonneg : ∀ x ∈ closure Ω, 0 ≤ f₂ x)
    (hf₁_lip : ∃ L₁ : NNReal, LipschitzOnWith L₁ f₁ (closure Ω))
    (hf₂_lip : ∃ L₂ : NNReal, LipschitzOnWith L₂ f₂ (closure Ω))
    {u v : E → ℝ × ℝ}
    (hu_cont : ContinuousOn u (closure Ω))
    (hv_cont : ContinuousOn v (closure Ω))
    (hu_sol : IsViscositySolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u)
    (hv_sol : IsViscositySolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ v)
    (hA : aubrySet Ω K₁ K₂ lam R φ₂ = ∅)
    (hbdry : ∀ x ∈ frontier Ω, u x = v x) :
    ∀ x ∈ closure Ω, u x = v x :=
  eq_of_isViscositySolution hΩ_open hΩ_bdd hφ₁_cont hφ₂_cont hlam_cont hR_cont hK₁_cont hK₂_cont
    hf₁_cont hf₂_cont hφ₁_pos hφ₂_pos hlam_nonneg hR_nonneg hK₁_nonneg hK₂_nonneg
    hf₁_nonneg hf₂_nonneg hf₁_lip hf₂_lip hu_cont hv_cont hu_sol hv_sol
    (fun x hx ↦ hbdry x (by simpa [hA] using hx))

end Uniqueness

/-! ### 4. Lipschitz Regularity of Viscosity Subsolutions -/

section LipschitzRegularity

private lemma contDiff_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : E) :
    ContDiff ℝ 1 (fun z : E ↦ z - y) :=
  contDiff_id.sub contDiff_const

private lemma contDiff_inner_sub_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y e : E) :
    ContDiff ℝ 1 (fun z : E ↦ ⟪z - y, e⟫_ℝ) := by
  have h : (fun z : E ↦ ⟪z - y, e⟫_ℝ) = fun z : E ↦ (innerSL ℝ e) (z - y) :=
    funext fun z ↦ (real_inner_comm (z - y) e).symm
  rw [h]
  exact (innerSL ℝ e).contDiff.comp (contDiff_sub_const y)

private lemma lipschitzOnWith_of_viscosity_eikonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {w : E → ℝ} (hw_bdd : Bornology.IsBounded (w '' Ω)) (hw_usc : UpperSemicontinuousOn w Ω)
    {L : ℝ} (hL_nonneg : 0 ≤ L)
    (hsub : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ z ∈ Ω,
      IsLocalMaxOn (fun y ↦ w y - φ y) Ω z → ‖gradient φ z‖ ≤ L) :
    LipschitzOnWith L.toNNReal w Ω := by
  have h_one_sided : ∀ x ∈ Ω, ∀ y ∈ Ω, w x - w y ≤ L * ‖x - y‖ := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      simp
    set T : ℝ := ‖x - y‖
    have hT_pos : 0 < T := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    set e : E := (1 / T) • (x - y)
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hT_pos.ne']
    have hxy_inner : ⟪x - y, e⟫_ℝ = T := by
      simp only [e, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hT_pos.ne']
      ring
    let w_perp : E → E := fun z ↦ (z - y) - ⟪z - y, e⟫_ℝ • e
    have hw_perp_y : w_perp y = 0 := by simp [w_perp]
    have hw_perp_x : w_perp x = 0 := by
      simp only [w_perp, hxy_inner, e, smul_smul, mul_one_div_cancel hT_pos.ne', one_smul, sub_self]
    let S : Set E := (fun t : ℝ ↦ y + t • e) '' Set.Icc 0 T
    have hS_comp : IsCompact S :=
      isCompact_Icc.image (by fun_prop : Continuous (fun t : ℝ ↦ y + t • e))
    have hS_sub : S ⊆ Ω := by
      rintro p ⟨t, ht, rfl⟩
      have hcomb : y + t • e = (1 - t / T) • y + (t / T) • x := by
        dsimp only [e]
        rw [smul_smul, smul_sub, sub_smul, one_smul, show t * (1 / T) = t / T by ring]
        abel
      dsimp only
      rw [hcomb]
      exact hΩ_conv hy hx (sub_nonneg.mpr (div_le_one_of_le₀ ht.2 hT_pos.le))
        (div_nonneg ht.1 hT_pos.le) (by ring)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hS_comp.exists_thickening_subset_open hΩ_open hS_sub
    set δ : ℝ := ρ / 3
    set r : ℝ := ρ / 3
    have hδ_pos : 0 < δ := by positivity
    have hr_pos : 0 < r := by positivity
    let Q : Set E := {z : E | ⟪z - y, e⟫_ℝ ∈ Set.Icc (-δ) (T + δ) ∧ ‖w_perp z‖ ≤ r}
    have hQ_sub : Q ⊆ Ω := fun z ⟨hs_mem, hperp_le⟩ ↦ by
      set s : ℝ := ⟪z - y, e⟫_ℝ
      set t : ℝ := max 0 (min s T)
      have hp_mem : y + t • e ∈ S :=
        mem_image_of_mem _ ⟨le_max_left _ _, max_le hT_pos.le (min_le_right _ _)⟩
      have hst_abs : |s - t| ≤ δ := by
        rcases le_total s 0 with hs0 | hs0
        · have ht0 : t = 0 := by
            dsimp only [t]
            rw [min_eq_left (hs0.trans hT_pos.le), max_eq_left hs0]
          rw [ht0, sub_zero, abs_of_nonpos hs0]
          linarith [hs_mem.1]
        · rcases le_total s T with hsT | hsT
          · have hts : t = s := by
              dsimp only [t]
              rw [min_eq_left hsT, max_eq_right hs0]
            rw [hts, sub_self, abs_zero]
            exact hδ_pos.le
          · have htT : t = T := by
              dsimp only [t]
              rw [min_eq_right hsT, max_eq_right hT_pos.le]
            rw [htT, abs_of_nonneg (sub_nonneg.mpr hsT)]
            linarith [hs_mem.2]
      have hdist : dist z (y + t • e) < ρ := by
        rw [dist_eq_norm]
        have hdecomp : z - (y + t • e) = (s - t) • e + w_perp z := by
          simp only [w_perp, s, sub_smul]; abel
        rw [hdecomp]
        calc ‖(s - t) • e + w_perp z‖
            ≤ ‖(s - t) • e‖ + ‖w_perp z‖ := norm_add_le _ _
          _ = |s - t| * ‖e‖ + ‖w_perp z‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ δ * 1 + r := by rw [he_norm]; gcongr
          _ < ρ := by dsimp only [δ, r]; linarith
      exact hρ_sub (Metric.mem_thickening_iff.mpr ⟨y + t • e, hp_mem, hdist⟩)
    have hQ_closed : IsClosed Q := by
      have hQ_eq : Q =
          ({z : E | -δ ≤ ⟪z - y, e⟫_ℝ} ∩ {z : E | ⟪z - y, e⟫_ℝ ≤ T + δ}) ∩
            {z : E | ‖w_perp z‖ ≤ r} := by
        ext z
        simp only [Q, mem_inter_iff, mem_ofPred_eq, mem_Icc, and_assoc]
      rw [hQ_eq]
      exact ((isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))).inter
        (isClosed_le (by fun_prop) (by fun_prop))
    have hQ_bdd : Bornology.IsBounded Q := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨‖y‖ + (T + δ) + r, fun z ⟨hs_mem, hperp_le⟩ ↦ ?_⟩
      have hdecomp : z = y + ⟪z - y, e⟫_ℝ • e + w_perp z := by
        dsimp only [w_perp]; abel
      have hs_abs : |⟪z - y, e⟫_ℝ| ≤ T + δ := abs_le.mpr ⟨by linarith [hs_mem.1], hs_mem.2⟩
      calc ‖z‖ = ‖y + ⟪z - y, e⟫_ℝ • e + w_perp z‖ := by conv_lhs => rw [hdecomp]
        _ ≤ ‖y + ⟪z - y, e⟫_ℝ • e‖ + ‖w_perp z‖ := norm_add_le _ _
        _ ≤ ‖y‖ + ‖⟪z - y, e⟫_ℝ • e‖ + ‖w_perp z‖ := by gcongr; exact norm_add_le _ _
        _ = ‖y‖ + |⟪z - y, e⟫_ℝ| * ‖e‖ + ‖w_perp z‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖y‖ + (T + δ) * 1 + r := by rw [he_norm]; gcongr
        _ = ‖y‖ + (T + δ) + r := by ring
    have hQ_comp : IsCompact Q := isCompact_of_isClosed_isBounded hQ_closed hQ_bdd
    have hyQ : y ∈ Q := ⟨⟨by simp; linarith, by simp; linarith⟩, by simp [hw_perp_y, hr_pos.le]⟩
    have hxQ : x ∈ Q := ⟨⟨by rw [hxy_inner]; linarith, by rw [hxy_inner]; linarith⟩,
      by simp [hw_perp_x, hr_pos.le]⟩
    obtain ⟨B_w, _, hB_w⟩ := exists_abs_le_of_isBounded_image hw_bdd
    have h_eps : ∀ ε : ℝ, 0 < ε → w x ≤ w y + (L + ε) * T := by
      intro ε hε
      set M : ℝ := (2 * B_w + L + ε + 1) / r ^ 2
      set N : ℝ := (2 * B_w + L + ε + 1) / δ ^ 2
      have hM_pos : 0 < M := by positivity
      have hN_pos : 0 < N := by positivity
      let Φ : ℝ → E → ℝ := fun η z ↦
        w y + (L + ε) * Real.sqrt (‖z - y‖ ^ 2 + η ^ 2) + M * ‖w_perp z‖ ^ 2 +
          N * ((max 0 (⟪z - y, e⟫_ℝ - T)) ^ 2 + (max 0 (-⟪z - y, e⟫_ℝ)) ^ 2)
      have hΦ_cd : ∀ η : ℝ, 0 < η → ContDiff ℝ 1 (Φ η) := fun η hη ↦ by
        have hsuby := contDiff_sub_const y
        have hinner := contDiff_inner_sub_const y e
        have hsqrt : ContDiff ℝ 1 (fun z : E ↦ Real.sqrt (‖z - y‖ ^ 2 + η ^ 2)) :=
          ((hsuby.norm_sq ℝ).add contDiff_const).sqrt fun z ↦ by positivity
        have hperp : ContDiff ℝ 1 (fun z : E ↦ ‖w_perp z‖ ^ 2) :=
          (hsuby.sub (hinner.smul contDiff_const)).norm_sq ℝ
        have htop : ContDiff ℝ 1 (fun z : E ↦ (max 0 (⟪z - y, e⟫_ℝ - T)) ^ 2) :=
          contDiff_posPartSq.comp (hinner.sub contDiff_const)
        have hbot : ContDiff ℝ 1 (fun z : E ↦ (max 0 (-⟪z - y, e⟫_ℝ)) ^ 2) :=
          contDiff_posPartSq.comp hinner.neg
        exact ((contDiff_const.add (contDiff_const.mul hsqrt)).add
          (contDiff_const.mul hperp)).add (contDiff_const.mul (htop.add hbot))
      let ηseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
      have hη_pos : ∀ k : ℕ, 0 < ηseq k := fun k ↦ by positivity
      have hη_le : ∀ k : ℕ, ηseq k ≤ 1 := fun k ↦ by
        dsimp only [ηseq]
        rw [div_le_one (by positivity)]
        linarith
      have hw_usc_Q : UpperSemicontinuousOn w Q := hw_usc.mono hQ_sub
      have hobj_usc : ∀ k : ℕ, UpperSemicontinuousOn (fun p ↦ w p - Φ (ηseq k) p) Q := fun k ↦ by
        have hneg : UpperSemicontinuousOn (fun p ↦ -Φ (ηseq k) p) Q :=
          (hΦ_cd (ηseq k) (hη_pos k)).continuous.neg.continuousOn.upperSemicontinuousOn
        have hadd : UpperSemicontinuousOn (fun p ↦ w p + -Φ (ηseq k) p) Q :=
          hw_usc_Q.add hneg
        simpa only [sub_eq_add_neg] using hadd
      choose z hzQ hzMax using fun k : ℕ ↦ (hobj_usc k).exists_isMaxOn ⟨y, hyQ⟩ hQ_comp
      have hdist_bound : ∀ k : ℕ, ‖z k - y‖ ^ 2 ≤ (L ^ 2 / (ε * (2 * L + ε))) * ηseq k ^ 2 := by
        intro k
        set η : ℝ := ηseq k
        have hη : 0 < η := hη_pos k
        have hη1 : η ≤ 1 := hη_le k
        have hΦy : Φ η y = w y + (L + ε) * η := by
          have htop : max 0 (-T) = 0 := max_eq_left (neg_nonpos.mpr hT_pos.le)
          simp only [Φ, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, zero_add, Real.sqrt_sq hη.le, hw_perp_y, mul_zero, add_zero, inner_zero_left,
            zero_sub, htop, neg_zero, le_refl, max_eq_left]
        have hΦ_upper : Φ η (z k) - w y ≤ 2 * B_w + L + ε := by
          have hle := hzMax k hyQ
          simp only [Set.mem_ofPred_eq] at hle
          rw [hΦy] at hle
          have hwz : w (z k) - w y ≤ 2 * B_w := by
            have h1 := le_trans (le_abs_self _) (hB_w (z k) (hQ_sub (hzQ k)))
            have h2 := le_trans (neg_le_abs (w y)) (hB_w y hy)
            linarith
          have hLη : (L + ε) * η ≤ L + ε := mul_le_of_le_one_right (by positivity) hη1
          linarith
        have ht1_nn : 0 ≤ (L + ε) * Real.sqrt (‖z k - y‖ ^ 2 + η ^ 2) := by positivity
        have ht2_nn : 0 ≤ M * ‖w_perp (z k)‖ ^ 2 := by positivity
        have ht3_nn : 0 ≤ N * (max 0 (⟪z k - y, e⟫_ℝ - T)) ^ 2 := by positivity
        have ht4_nn : 0 ≤ N * (max 0 (-⟪z k - y, e⟫_ℝ)) ^ 2 := by positivity
        have hsq_bound : ∀ {a b : ℝ} (x : ℝ), 0 < a → 0 ≤ b → a * x ^ 2 ≤ 2 * B_w + L + ε →
            a * b ^ 2 = 2 * B_w + L + ε + 1 → x < b := fun {a b} x ha hb h1 h2 ↦
          lt_of_pow_lt_pow_left₀ 2 hb (lt_of_mul_lt_mul_left (by linarith) ha.le)
        have hperp_lt : ‖w_perp (z k)‖ < r :=
          hsq_bound ‖w_perp (z k)‖ hM_pos hr_pos.le (by dsimp only [Φ] at hΦ_upper; linarith)
            (by dsimp only [M]; field_simp [hr_pos.ne'])
        have htop_lt : ⟪z k - y, e⟫_ℝ < T + δ := by
          have hm_lt := hsq_bound (max 0 (⟪z k - y, e⟫_ℝ - T)) hN_pos hδ_pos.le
            (by dsimp only [Φ] at hΦ_upper; linarith) (by dsimp only [N]; field_simp [hδ_pos.ne'])
          linarith [le_max_right 0 (⟪z k - y, e⟫_ℝ - T)]
        have hbot_lt : -δ < ⟪z k - y, e⟫_ℝ := by
          have hm_lt := hsq_bound (max 0 (-⟪z k - y, e⟫_ℝ)) hN_pos hδ_pos.le
            (by dsimp only [Φ] at hΦ_upper; linarith) (by dsimp only [N]; field_simp [hδ_pos.ne'])
          linarith [le_max_right 0 (-⟪z k - y, e⟫_ℝ)]
        let U : Set E :=
          ({p : E | -δ < ⟪p - y, e⟫_ℝ} ∩ {p : E | ⟪p - y, e⟫_ℝ < T + δ}) ∩
            {p : E | ‖w_perp p‖ < r}
        have hU_open : IsOpen U :=
          ((isOpen_lt continuous_const (by fun_prop)).inter
            (isOpen_lt (by fun_prop) continuous_const)).inter
            (isOpen_lt (by fun_prop) continuous_const)
        have hloc_max : IsLocalMaxOn (fun p ↦ w p - Φ η p) Ω (z k) :=
          eventually_nhdsWithin_of_eventually_nhds
            (Filter.Eventually.mono (hU_open.mem_nhds ⟨⟨hbot_lt, htop_lt⟩, hperp_lt⟩)
              fun p ⟨⟨hp1, hp2⟩, hp3⟩ ↦ hzMax k ⟨⟨hp1.le, hp2.le⟩, hp3.le⟩)
        have hgrad_le := hsub (Φ η) (hΦ_cd η hη) (z k) (hQ_sub (hzQ k)) hloc_max
        set v : E := z k - y
        set s₀ : ℝ := ⟪v, e⟫_ℝ
        have hline_eq : ∀ t : ℝ, Φ η (z k + t • v) =
            w y + (L + ε) * Real.sqrt ((1 + t) ^ 2 * ‖v‖ ^ 2 + η ^ 2) +
              M * ((1 + t) ^ 2 * ‖w_perp (z k)‖ ^ 2) +
              N * ((max 0 ((1 + t) * s₀ - T)) ^ 2 + (max 0 (-((1 + t) * s₀))) ^ 2) := fun t ↦ by
          have hv_eq : (z k + t • v) - y = (1 + t) • v := by
            dsimp only [v]; rw [add_smul, one_smul]; abel
          have hnorm_eq : ‖(z k + t • v) - y‖ ^ 2 = (1 + t) ^ 2 * ‖v‖ ^ 2 := by
            rw [hv_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          have hinner_eq : ⟪(z k + t • v) - y, e⟫_ℝ = (1 + t) * s₀ := by
            rw [hv_eq, real_inner_smul_left]
          have hw_perp_eq : w_perp (z k + t • v) = (1 + t) • w_perp (z k) := by
            dsimp only [w_perp, s₀]
            rw [hv_eq, real_inner_smul_left]
            module
          have hperp_norm_eq : ‖w_perp (z k + t • v)‖ ^ 2 = (1 + t) ^ 2 * ‖w_perp (z k)‖ ^ 2 := by
            rw [hw_perp_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          dsimp only [Φ]
          rw [hnorm_eq, hinner_eq, hperp_norm_eq]
        have hd : HasDerivAt (fun t : ℝ ↦ Φ η (z k + t • v))
            ((L + ε) * (‖v‖ ^ 2 / Real.sqrt (‖v‖ ^ 2 + η ^ 2)) +
              M * (2 * ‖w_perp (z k)‖ ^ 2) +
              N * ((2 * max 0 (s₀ - T)) * s₀ + (2 * max 0 (-s₀)) * (-s₀))) 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
          have hsq : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) 2 0 := by
            have h := (hasDerivAt_pow 2 (1 + (0 : ℝ))).comp 0 h1
            simpa [Function.comp_def] using h
          have hrad : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2 * ‖v‖ ^ 2 + η ^ 2) (2 * ‖v‖ ^ 2) 0 := by
            simpa using (hsq.mul_const (‖v‖ ^ 2)).add_const (η ^ 2)
          have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((1 + t) ^ 2 * ‖v‖ ^ 2 + η ^ 2))
              (‖v‖ ^ 2 / Real.sqrt (‖v‖ ^ 2 + η ^ 2)) 0 := by
            have h := hrad.sqrt (by positivity)
            have heq : (2 * ‖v‖ ^ 2) / (2 * Real.sqrt ((1 + (0 : ℝ)) ^ 2 * ‖v‖ ^ 2 + η ^ 2)) =
                ‖v‖ ^ 2 / Real.sqrt (‖v‖ ^ 2 + η ^ 2) := by
              simp only [add_zero, one_pow, one_mul]; ring
            rwa [heq] at h
          have hperp : HasDerivAt (fun t : ℝ ↦ M * ((1 + t) ^ 2 * ‖w_perp (z k)‖ ^ 2))
              (M * (2 * ‖w_perp (z k)‖ ^ 2)) 0 :=
            (hsq.mul_const (‖w_perp (z k)‖ ^ 2)).const_mul M
          have hlin1 : HasDerivAt (fun t : ℝ ↦ (1 + t) * s₀ - T) s₀ 0 := by
            simpa using (h1.mul_const s₀).sub_const T
          have htop : HasDerivAt (fun t : ℝ ↦ (max 0 ((1 + t) * s₀ - T)) ^ 2)
              ((2 * max 0 (s₀ - T)) * s₀) 0 := by
            have h := (posPartSq_hasDerivAt ((1 + (0 : ℝ)) * s₀ - T)).comp 0 hlin1
            simpa [Function.comp_def] using h
          have hlin2 : HasDerivAt (fun t : ℝ ↦ -((1 + t) * s₀)) (-s₀) 0 := by
            have h := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).sub (h1.mul_const s₀)
            have heq : (fun t : ℝ ↦ -((1 + t) * s₀)) =ᶠ[𝓝 (0 : ℝ)]
                ((fun _ : ℝ ↦ (0 : ℝ)) - (fun t : ℝ ↦ (1 + t) * s₀)) :=
              Eventually.of_forall fun t ↦ by simp only [Pi.sub_apply]; ring
            simpa using h.congr_of_eventuallyEq heq
          have hbot : HasDerivAt (fun t : ℝ ↦ (max 0 (-((1 + t) * s₀))) ^ 2)
              ((2 * max 0 (-s₀)) * (-s₀)) 0 := by
            have h := (posPartSq_hasDerivAt (-((1 + (0 : ℝ)) * s₀))).comp 0 hlin2
            simpa [Function.comp_def] using h
          have htot := (((hasDerivAt_const (0 : ℝ) (w y)).add (hsqrt.const_mul (L + ε))).add
            hperp).add ((htop.add hbot).const_mul N)
          rw [zero_add] at htot
          exact htot.congr_of_eventuallyEq (Eventually.of_forall hline_eq)
        have hinner_eq := inner_gradient_eq_deriv
          ((hΦ_cd η hη).differentiable one_ne_zero (z k)) hd
        have ht_perp_nn : 0 ≤ M * (2 * ‖w_perp (z k)‖ ^ 2) := by positivity
        have ht_top_nn : 0 ≤ (2 * max 0 (s₀ - T)) * s₀ := by
          rcases le_total s₀ T with hsT | hsT
          · simp [max_eq_left (sub_nonpos.mpr hsT)]
          · have hs_pos : 0 ≤ s₀ := hT_pos.le.trans hsT; positivity
        have ht_bot_nn : 0 ≤ (2 * max 0 (-s₀)) * (-s₀) := by
          rcases le_total (-s₀) 0 with hs0 | hs0
          · simp [max_eq_left hs0]
          · positivity
        have hlower : (L + ε) * (‖v‖ ^ 2 / Real.sqrt (‖v‖ ^ 2 + η ^ 2)) ≤
            ⟪gradient (Φ η) (z k), v⟫_ℝ := by
          rw [hinner_eq]; nlinarith [hN_pos.le]
        have hupper : ⟪gradient (Φ η) (z k), v⟫_ℝ ≤ L * ‖v‖ :=
          (real_inner_le_norm (gradient (Φ η) (z k)) v).trans
            (mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg v))
        have hratio_le : (L + ε) * ‖v‖ ≤ L * Real.sqrt (‖v‖ ^ 2 + η ^ 2) := by
          have hsqrt_pos : 0 < Real.sqrt (‖v‖ ^ 2 + η ^ 2) := by positivity
          rcases eq_or_ne ‖v‖ 0 with hv0 | hv0
          · rw [hv0, mul_zero]; positivity
          · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
            have hmul_le : ((L + ε) * ‖v‖ / Real.sqrt (‖v‖ ^ 2 + η ^ 2)) * ‖v‖ ≤ L * ‖v‖ := by
              have heq : ((L + ε) * ‖v‖ / Real.sqrt (‖v‖ ^ 2 + η ^ 2)) * ‖v‖ =
                  (L + ε) * (‖v‖ ^ 2 / Real.sqrt (‖v‖ ^ 2 + η ^ 2)) := by ring
              linarith
            exact (div_le_iff₀ hsqrt_pos).mp (le_of_mul_le_mul_right hmul_le hv_pos)
        have hsq_le : ((L + ε) * ‖v‖) ^ 2 ≤ (L * Real.sqrt (‖v‖ ^ 2 + η ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hratio_le 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq_le
        have hcoeff_pos : 0 < ε * (2 * L + ε) := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ hcoeff_pos]
        nlinarith
      have hz_lim : Tendsto z atTop (𝓝 y) := by
        have hη_lim : Tendsto ηseq atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hsq_rhs_lim : Tendsto (fun k : ℕ ↦ (L ^ 2 / (ε * (2 * L + ε))) * ηseq k ^ 2)
            atTop (𝓝 0) := by
          simpa using (hη_lim.pow 2).const_mul (L ^ 2 / (ε * (2 * L + ε)))
        have hsq_lim : Tendsto (fun k : ℕ ↦ ‖z k - y‖ ^ 2) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_rhs_lim
            (fun k ↦ sq_nonneg _) hdist_bound
        have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖z k - y‖) atTop (𝓝 0) := by
          simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim).add_const y
      refine le_of_forall_pos_le_add fun δ' hδ' ↦ ?_
      have hw_ev : ∀ᶠ k in atTop, w (z k) < w y + δ' / 2 := by
        have h1 := hw_usc y hy (w y + δ' / 2) (lt_add_of_pos_right _ (half_pos hδ'))
        have htend : Tendsto z atTop (𝓝[Ω] y) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim
            (Eventually.of_forall fun k ↦ hQ_sub (hzQ k))
        exact htend h1
      have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (T ^ 2 + ηseq k ^ 2)) atTop (𝓝 T) := by
        have hη_lim : Tendsto ηseq atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hrad_lim : Tendsto (fun k : ℕ ↦ T ^ 2 + ηseq k ^ 2) atTop (𝓝 (T ^ 2)) := by
          simpa using tendsto_const_nhds.add (hη_lim.pow 2)
        simpa [Real.sqrt_sq hT_pos.le] using hrad_lim.sqrt
      have hsqrt_ev : ∀ᶠ k in atTop,
          (L + ε) * Real.sqrt (T ^ 2 + ηseq k ^ 2) < (L + ε) * T + δ' / 2 :=
        (hsqrt_lim.const_mul (L + ε)) (Iio_mem_nhds (by linarith))
      obtain ⟨k, hwk, hsk⟩ := (hw_ev.and hsqrt_ev).exists
      have hle := hzMax k hxQ
      simp only [Set.mem_ofPred_eq] at hle
      have hΦx : Φ (ηseq k) x = w y + (L + ε) * Real.sqrt (T ^ 2 + ηseq k ^ 2) := by
        have htop : max 0 (⟪x - y, e⟫_ℝ - T) = 0 := by rw [hxy_inner, sub_self, max_self]
        have hbot : max 0 (-⟪x - y, e⟫_ℝ) = 0 := by
          rw [hxy_inner]; exact max_eq_left (neg_nonpos.mpr hT_pos.le)
        simp [Φ, T, hw_perp_x, htop, hbot]
      have hΦz_ge : w y ≤ Φ (ηseq k) (z k) := by
        dsimp only [Φ]
        have h1 : 0 ≤ (L + ε) * Real.sqrt (‖z k - y‖ ^ 2 + ηseq k ^ 2) := by positivity
        have h2 : 0 ≤ M * ‖w_perp (z k)‖ ^ 2 := by positivity
        have h3 : 0 ≤ N * ((max 0 (⟪z k - y, e⟫_ℝ - T)) ^ 2 + (max 0 (-⟪z k - y, e⟫_ℝ)) ^ 2) := by
          positivity
        linarith
      linarith
    have heps_lim : Tendsto (fun m : ℕ ↦ w y + (L + 1 / ((m : ℝ) + 1)) * T)
        atTop (𝓝 (w y + L * T)) := by
      have hm_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun m : ℕ ↦ L + (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 L) := by
        simpa using tendsto_const_nhds.add hm_lim
      exact tendsto_const_nhds.add (h1.mul_const T)
    have hfin := le_of_tendsto_of_tendsto' tendsto_const_nhds heps_lim
      fun m ↦ h_eps (1 / ((m : ℝ) + 1)) (by positivity)
    linarith
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.coe_toNNReal L hL_nonneg, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  exact ⟨h_one_sided x hx y hy, by rw [norm_sub_rev]; exact h_one_sided y hy x hx⟩

private lemma grad_le_of_subsolution_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E}
    {w₁ w₂ φ_a c_a f_a : E → ℝ} {c₀ B_c B_φ B_u₁ B_u₂ : ℝ}
    (hc₀ : 0 < c₀) (hB_φ_nn : 0 ≤ B_φ)
    (hf : ∀ z ∈ Ω, c₀ ≤ f_a z)
    (hc : ∀ z ∈ Ω, |c_a z| ≤ B_c)
    (hφ : ∀ z ∈ Ω, |φ_a z| ≤ B_φ)
    (hu₁ : ∀ z ∈ Ω, |w₁ z| ≤ B_u₁)
    (hu₂ : ∀ z ∈ Ω, |w₂ z| ≤ B_u₂)
    (hsub : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ z ∈ Ω,
      IsLocalMaxOn (fun y ↦ w₁ y - φ y) Ω z →
        ‖gradient φ z‖ * f_a z + φ_a z * w₁ z ≤ c_a z + φ_a z * w₂ z) :
    ∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ z ∈ Ω,
      IsLocalMaxOn (fun y ↦ w₁ y - φ y) Ω z →
        ‖gradient φ z‖ ≤ (B_c + B_φ * (B_u₂ + B_u₁)) / c₀ := by
  intro φ hφ_cd z hz hmax
  have hs := hsub φ hφ_cd z hz hmax
  have hgrad_le : ‖gradient φ z‖ * c₀ ≤ ‖gradient φ z‖ * f_a z :=
    mul_le_mul_of_nonneg_left (hf z hz) (norm_nonneg _)
  have h1 : c_a z ≤ B_c := le_trans (le_abs_self _) (hc z hz)
  have h2 : φ_a z * (w₂ z - w₁ z) ≤ B_φ * (B_u₂ + B_u₁) :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (hφ z hz) ((abs_sub _ _).trans (add_le_add (hu₂ z hz) (hu₁ z hz)))
        (abs_nonneg _) hB_φ_nn)
  exact (le_div_iff₀ hc₀).mpr (by linarith)

/-- Global Lipschitz regularity on `Ω` for any bounded upper semicontinuous viscosity subsolution
of the weakly coupled eikonal system on an open convex domain `Ω` with bounded coefficients and
uniformly positive speeds. -/
theorem lipschitz_of_isViscositySubsolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ}
    (hφ₁_bdd : Bornology.IsBounded (φ₁ '' Ω))
    (hφ₂_bdd : Bornology.IsBounded (φ₂ '' Ω))
    (hlam_bdd : Bornology.IsBounded (lam '' Ω))
    (hR_bdd : Bornology.IsBounded (R '' Ω))
    (hK₁_bdd : Bornology.IsBounded (K₁ '' Ω))
    (hK₂_bdd : Bornology.IsBounded (K₂ '' Ω))
    (hf_pos : ∃ c₀ > 0, ∀ x ∈ Ω, c₀ ≤ f₁ x ∧ c₀ ≤ f₂ x)
    {u : E → ℝ × ℝ}
    (hu_bdd : Bornology.IsBounded (u '' Ω))
    (hu₁_usc : UpperSemicontinuousOn (fun x ↦ (u x).1) Ω)
    (hu₂_usc : UpperSemicontinuousOn (fun x ↦ (u x).2) Ω)
    (hu_sub : IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u) :
    ∃ L : NNReal,
      LipschitzOnWith L (fun x ↦ (u x).1) Ω ∧
      LipschitzOnWith L (fun x ↦ (u x).2) Ω := by
  rcases hf_pos with ⟨c₀, hc₀_pos, hf_ge⟩
  have hu₁_bdd : Bornology.IsBounded ((fun x ↦ (u x).1) '' Ω) := isBounded_fst_image hu_bdd
  have hu₂_bdd : Bornology.IsBounded ((fun x ↦ (u x).2) '' Ω) := isBounded_snd_image hu_bdd
  obtain ⟨B_u₁, _, hB_u₁⟩ := exists_abs_le_of_isBounded_image hu₁_bdd
  obtain ⟨B_u₂, _, hB_u₂⟩ := exists_abs_le_of_isBounded_image hu₂_bdd
  obtain ⟨B_φ₁, hB_φ₁_nn, hB_φ₁⟩ := exists_abs_le_of_isBounded_image hφ₁_bdd
  obtain ⟨B_φ₂, hB_φ₂_nn, hB_φ₂⟩ := exists_abs_le_of_isBounded_image hφ₂_bdd
  obtain ⟨B_lam, hB_lam_nn, hB_lam⟩ := exists_abs_le_of_isBounded_image hlam_bdd
  obtain ⟨B_R, hB_R_nn, hB_R⟩ := exists_abs_le_of_isBounded_image hR_bdd
  obtain ⟨B_K₁, hB_K₁_nn, hB_K₁⟩ := exists_abs_le_of_isBounded_image hK₁_bdd
  obtain ⟨B_K₂, hB_K₂_nn, hB_K₂⟩ := exists_abs_le_of_isBounded_image hK₂_bdd
  let L₁ : ℝ := ((B_K₁ + B_lam * B_R) + B_φ₁ * (B_u₂ + B_u₁)) / c₀
  let L₂ : ℝ := ((B_K₂ + B_φ₂ * B_R) + B_φ₂ * (B_u₁ + B_u₂)) / c₀
  let L : ℝ := max L₁ L₂
  have hL_nn : 0 ≤ L := le_max_of_le_left (by positivity)
  rw [isViscositySubsolution_def] at hu_sub
  have hc₁ : ∀ z ∈ Ω, |K₁ z + lam z * R z| ≤ B_K₁ + B_lam * B_R := fun z hz ↦
    (abs_add_le _ _).trans (add_le_add (hB_K₁ z hz)
      (by rw [abs_mul]; exact mul_le_mul (hB_lam z hz) (hB_R z hz) (abs_nonneg _) hB_lam_nn))
  have hc₂ : ∀ z ∈ Ω, |K₂ z + φ₂ z * R z| ≤ B_K₂ + B_φ₂ * B_R := fun z hz ↦
    (abs_add_le _ _).trans (add_le_add (hB_K₂ z hz)
      (by rw [abs_mul]; exact mul_le_mul (hB_φ₂ z hz) (hB_R z hz) (abs_nonneg _) hB_φ₂_nn))
  have hsub₁ : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ z ∈ Ω,
      IsLocalMaxOn (fun y ↦ (u y).1 - φ y) Ω z → ‖gradient φ z‖ ≤ L := fun φ hφ z hz hmax ↦
    (grad_le_of_subsolution_bound hc₀_pos hB_φ₁_nn (fun z hz ↦ (hf_ge z hz).1)
      hc₁ hB_φ₁ hB_u₁ hB_u₂ hu_sub.1 φ hφ z hz hmax).trans (le_max_left _ _)
  have hsub₂ : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ z ∈ Ω,
      IsLocalMaxOn (fun y ↦ (u y).2 - φ y) Ω z → ‖gradient φ z‖ ≤ L := fun φ hφ z hz hmax ↦
    (grad_le_of_subsolution_bound hc₀_pos hB_φ₂_nn (fun z hz ↦ (hf_ge z hz).2)
      hc₂ hB_φ₂ hB_u₂ hB_u₁ hu_sub.2 φ hφ z hz hmax).trans (le_max_right _ _)
  exact ⟨L.toNNReal,
    lipschitzOnWith_of_viscosity_eikonal hΩ_open hΩ_conv hu₁_bdd hu₁_usc hL_nn hsub₁,
    lipschitzOnWith_of_viscosity_eikonal hΩ_open hΩ_conv hu₂_bdd hu₂_usc hL_nn hsub₂⟩

end LipschitzRegularity

end Papers.arxiv_2310_02966
