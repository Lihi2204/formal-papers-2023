/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Alyaseen, Nikolay Atanasov, Jorge
   Cortes, "Continuity and Boundedness of Minimum-Norm CBF-Safe Controllers", arXiv:2306.07398v1,
   https://arxiv.org/abs/2306.07398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07398.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Continuity and Local Lipschitzness of Minimum-Norm Safe Controllers

Formalization of the continuity, boundedness, and local Lipschitzness theory of the minimum-norm
CBF-safe feedback controller $u^*(x)$ away from and across the potential discontinuity locus
$\mathcal{Z}_{h,\alpha}$, together with the strict-feasibility characterization of
$\mathcal{Z}_{h,\alpha} = \emptyset$ and the geometric obstructions to uniform relative degree 1 on
compact safe sets (`arXiv:2306.07398v1`, Section 3 and Section 4).

## Main declarations

* `Papers.arxiv_2306_07398.cbfDriftMargin_nonneg_of_gradG_eq_zero`,
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_eq_empty_iff`,
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_eq_empty_iff_strict_cbf`: nonnegativity of the
  drift margin where $\nabla h(x) G(x) = 0$, and equivalence of $\mathcal{Z}_{h,\alpha} = \emptyset$
  both with strict drift-margin positivity on $\{x \in \mathcal{C} \mid \nabla h(x) G(x) = 0\}$ and
  with pointwise strict CBF feasibility $\exists u \in \mathbb{R}^m,\; \nabla h(x) f(x) +
  \alpha(h(x)) + \nabla h(x) G(x) u > 0$ on $\mathcal{C}$.
* `Papers.arxiv_2306_07398.continuousOn_gradG`,
  `Papers.arxiv_2306_07398.continuousOn_cbfDriftMargin`,
  `Papers.arxiv_2306_07398.locallyLipschitzOn_gradG`,
  `Papers.arxiv_2306_07398.locallyLipschitzOn_cbfDriftMargin`: continuity and local Lipschitzness
  of the Lie-derivative control covector $(\nabla h(x) G(x))^T$ and drift margin
  $\nabla h(x) f(x) + \alpha(h(x))$.
* `Papers.arxiv_2306_07398.continuousOn_minNormSafeController_sdiff_discontSetAlpha`,
  `Papers.arxiv_2306_07398.locallyLipschitzOn_minNormSafeController_sdiff_discontSetAlpha`:
  continuity and local Lipschitzness of $u^*$ on $\mathcal{C} \setminus \mathcal{Z}_{h,\alpha}$.
* `Papers.arxiv_2306_07398.continuousOn_minNormSafeController_of_discontSetAlpha_empty`,
  `Papers.arxiv_2306_07398.isBounded_image_minNormSafeController_of_isCompact`,
  `Papers.arxiv_2306_07398.continuousOn_minNormSafeController_of_frontier_pos`: continuity of
  $u^*$ on $\mathcal{C}$ and boundedness on compact $\mathcal{C}$ when
  $\mathcal{Z}_{h,\alpha} = \emptyset$ (including under $\mathcal{Z}_{h,\alpha} \subseteq
  \partial \mathcal{C}$ and the boundary condition of Lemma 3.2 without Lipschitz $\nabla h$ or
  $\alpha$).
* `Papers.arxiv_2306_07398.locallyLipschitzOn_minNormSafeController_of_discontSetAlpha_empty`,
  `Papers.arxiv_2306_07398.locallyLipschitzOn_minNormSafeController_of_frontier_pos`: local
  Lipschitzness of $u^*$ on $\mathcal{C}$ when $\nabla h$ and $\alpha$ are locally Lipschitz and
  either the drift margin is strictly positive wherever $\nabla h(x) G(x) = 0$ on $\mathcal{C}$, or
  $\mathcal{Z}_{h,\alpha} \subseteq \partial \mathcal{C}$ and $\nabla h(x) f(x) > 0$ wherever
  $\nabla h(x) G(x) = 0$ on $\partial \mathcal{C}$.
* `Papers.arxiv_2306_07398.exists_mem_interior_gradG_eq_zero_of_isCompact`,
  `Papers.arxiv_2306_07398.exists_mem_frontier_gradG_eq_zero_of_isCompact`: interior critical
  points of $h$ and boundary points where $\nabla h(y) B = 0$ for rank-deficient constant input
  matrices $B$ on compact nonempty safe sets.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.07398v1`, Section 3 and
Section 4):
* `\label{lem:strongImpliesBounded}` (repaired, plus strict-feasibility equivalence to
  `[RK-ADA-SC:21, Thm. 5]`):
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_eq_empty_iff`,
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_eq_empty_iff_strict_cbf`,
  `Papers.arxiv_2306_07398.continuousOn_minNormSafeController_of_discontSetAlpha_empty`,
  `Papers.arxiv_2306_07398.isBounded_image_minNormSafeController_of_isCompact`.
* `\label{lem:LghNeq0}` (repaired and boundary-hypothesis specialization):
  `Papers.arxiv_2306_07398.continuousOn_minNormSafeController_of_frontier_pos`,
  `Papers.arxiv_2306_07398.locallyLipschitzOn_minNormSafeController_of_discontSetAlpha_empty`,
  `Papers.arxiv_2306_07398.locallyLipschitzOn_minNormSafeController_of_frontier_pos`.
* `\label{re:limiting}`:
  `Papers.arxiv_2306_07398.exists_mem_interior_gradG_eq_zero_of_isCompact`,
  `Papers.arxiv_2306_07398.exists_mem_frontier_gradG_eq_zero_of_isCompact`.
* `\label{lem:contOfMinnorm}`:
  `Papers.arxiv_2306_07398.continuousOn_gradG`,
  `Papers.arxiv_2306_07398.continuousOn_cbfDriftMargin`,
  `Papers.arxiv_2306_07398.locallyLipschitzOn_gradG`,
  `Papers.arxiv_2306_07398.locallyLipschitzOn_cbfDriftMargin`,
  `Papers.arxiv_2306_07398.continuousOn_minNormSafeController_sdiff_discontSetAlpha`,
  `Papers.arxiv_2306_07398.locallyLipschitzOn_minNormSafeController_sdiff_discontSetAlpha`.

## Formalization Notes

Two statement discrepancies in Section 3 of `arXiv:2306.07398v1` are repaired here (with
counterexamples documented in `README.md#formalization-notes`):
* `\label{lem:strongImpliesBounded}`: `\label{def:CBFs}` defines a strong CBF via the non-strict
  inequality $\ge 0$ on an open set $\mathcal{D} \supseteq \mathcal{C}$, which still permits
  boundary points in $\mathcal{Z}_{h,\alpha}$ where $u^*$ is discontinuous (unlike strict
  feasibility $> 0$ in `[RK-ADA-SC:21, Thm. 5]`, which is equivalent to
  $\mathcal{Z}_{h,\alpha} = \emptyset$ by
  `Papers.arxiv_2306_07398.cbfDiscontSetAlpha_eq_empty_iff_strict_cbf`). Continuity of $u^*$ on
  $\mathcal{C}$ holds whenever $\mathcal{Z}_{h,\alpha} = \emptyset$.
* `\label{lem:LghNeq0}`: deducing local Lipschitzness of $u^*$ on $\mathcal{C}$ from
  `\label{lem:contOfMinnorm}` requires local Lipschitzness of $\nabla h$ and $\alpha$ together with
  strict positivity of the drift margin $\nabla h(x) f(x) + \alpha(h(x)) > 0$ at every
  $x \in \mathcal{C}$ where $\nabla h(x) G(x) = 0$ (or boundary positivity $\nabla h(x) f(x) > 0$
  once interior points of $\mathcal{Z}_{h,\alpha}$ are excluded via
  $\mathcal{Z}_{h,\alpha} \subseteq \partial \mathcal{C}$).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07398

open Bornology Filter HasFDerivAt InnerProductSpace Metric Set
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Discontinuity-locus emptiness and strict CBF feasibility -/

section DiscontSetEmpty

variable {n m : ℕ}
  {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ}
  {s : Set ℝ} {α : ℝ → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}

/-- At any state `x ∈ D` where the control gain `gradG g h x` vanishes, CBF feasibility forces the
drift margin `cbfDriftMargin f h α x` to be nonnegative. -/
theorem cbfDriftMargin_nonneg_of_gradG_eq_zero (hcbf : IsCBFOn X f g h s α D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) (hzero : gradG g h x = 0) :
    0 ≤ cbfDriftMargin f h α x := by
  obtain ⟨u, hu⟩ := hcbf.nonempty_cbfInputSet hx
  rw [mem_cbfInputSet_iff, hzero, inner_zero_left, add_zero] at hu
  exact hu

/-- For a CBF on `D`, the potential discontinuity locus `cbfDiscontSetAlpha X f g h α` is empty if
and only if `0 < cbfDriftMargin f h α x` at every `x ∈ cbfSafeSet X h` where `gradG g h x = 0`. -/
theorem cbfDiscontSetAlpha_eq_empty_iff (hcbf : IsCBFOn X f g h s α D) :
    cbfDiscontSetAlpha X f g h α = ∅ ↔
      ∀ x ∈ cbfSafeSet X h, gradG g h x = 0 → 0 < cbfDriftMargin f h α x := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro hemp x hxC hzero
    have hnn := cbfDriftMargin_nonneg_of_gradG_eq_zero hcbf (hcbf.cbfSafeSet_subset hxC) hzero
    refine lt_of_le_of_ne hnn fun hEq ↦ ?_
    exact hemp x (mem_cbfDiscontSetAlpha_iff.mpr ⟨hxC, hEq.symm, hzero⟩)
  · intro hpos x hxZ
    obtain ⟨hxC, hN0, hG0⟩ := mem_cbfDiscontSetAlpha_iff.mp hxZ
    linarith [hpos x hxC hG0]

/-- For a CBF on `D`, the potential discontinuity locus `cbfDiscontSetAlpha X f g h α` is empty if
and only if every state `x ∈ cbfSafeSet X h` admits a control input `u` satisfying the strict CBF
inequality `0 < cbfDriftMargin f h α x + ⟪gradG g h x, u⟫_ℝ`. -/
theorem cbfDiscontSetAlpha_eq_empty_iff_strict_cbf (hcbf : IsCBFOn X f g h s α D) :
    cbfDiscontSetAlpha X f g h α = ∅ ↔
      ∀ x ∈ cbfSafeSet X h, ∃ u : EuclideanSpace ℝ (Fin m),
        0 < cbfDriftMargin f h α x + ⟪gradG g h x, u⟫_ℝ := by
  rw [cbfDiscontSetAlpha_eq_empty_iff hcbf]
  constructor
  · intro hpos x hxC
    by_cases hzero : gradG g h x = 0
    · refine ⟨0, ?_⟩
      rw [inner_zero_right, add_zero]
      exact hpos x hxC hzero
    · let a := gradG g h x
      let b := cbfDriftMargin f h α x
      have ha_sq : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzero)
      refine ⟨((|b| + 1) / ‖a‖ ^ 2) • a, ?_⟩
      have hinner : ⟪a, ((|b| + 1) / ‖a‖ ^ 2) • a⟫_ℝ = |b| + 1 := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ ha_sq.ne']
      change 0 < b + ⟪a, ((|b| + 1) / ‖a‖ ^ 2) • a⟫_ℝ
      rw [hinner]
      linarith [neg_abs_le b]
  · intro hstrict x hxC hzero
    obtain ⟨u, hu⟩ := hstrict x hxC
    rwa [hzero, inner_zero_left, add_zero] at hu

end DiscontSetEmpty

/-! ### 2. Continuity and local Lipschitz regularity of the Lie covector and drift margin -/

section RegularityHelpers

private lemma locallyLipschitzOn_of_contDiffOn_isOpen {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Set E} {φ : E → F} (hX : IsOpen X) (hφ : ContDiffOn ℝ 1 φ X) :
    LocallyLipschitzOn X φ := by
  intro x hx
  obtain ⟨K, t, ht, hlip⟩ := ((hφ x hx).contDiffAt (hX.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

private lemma continuousOn_gradient_of_contDiffOn_isOpen {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} {h : E → ℝ} (hX : IsOpen X) (hh : ContDiffOn ℝ 1 h X) :
    ContinuousOn (gradient h) X := by
  have hfderiv : ContinuousOn (fderiv ℝ h) X := hh.continuousOn_fderiv_of_isOpen hX le_rfl
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn hfderiv

private lemma locallyLipschitzOn_comp {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] [PseudoEMetricSpace γ] {t : Set α} {u : Set β}
    {φ : α → β} {ψ : β → γ} (hψ : LocallyLipschitzOn u ψ) (hφ : LocallyLipschitzOn t φ)
    (hm : MapsTo φ t u) : LocallyLipschitzOn t (ψ ∘ φ) := by
  intro x hx
  obtain ⟨Kφ, V, hV, hKφ⟩ := hφ hx
  obtain ⟨Kψ, W, hW, hKψ⟩ := hψ (hm hx)
  have hφW : φ ⁻¹' W ∈ 𝓝[t] x := (hφ.continuousOn x hx).tendsto_nhdsWithin hm hW
  exact ⟨Kψ * Kφ, V ∩ φ ⁻¹' W, inter_mem hV hφW,
    hKψ.comp (hKφ.mono inter_subset_left) fun _ hy ↦ hy.2⟩

private lemma locallyLipschitzOn_clm_apply2 {α E₁ E₂ F : Type*} [PseudoMetricSpace α]
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {t : Set α} {u : α → E₁} {v : α → E₂}
    (hu : LocallyLipschitzOn t u) (hv : LocallyLipschitzOn t v) :
    LocallyLipschitzOn t (fun x ↦ B (u x) (v x)) := by
  intro x₀ hx₀
  obtain ⟨Ku, U₁, hU₁, hlip_u⟩ := hu hx₀
  obtain ⟨Kv, U₂, hU₂, hlip_v⟩ := hv hx₀
  have hU₃ : u ⁻¹' Metric.closedBall (u x₀) 1 ∈ 𝓝[t] x₀ :=
    (hu.continuousOn x₀ hx₀) (Metric.closedBall_mem_nhds (u x₀) zero_lt_one)
  have hU₄ : v ⁻¹' Metric.closedBall (v x₀) 1 ∈ 𝓝[t] x₀ :=
    (hv.continuousOn x₀ hx₀) (Metric.closedBall_mem_nhds (v x₀) zero_lt_one)
  let U := U₁ ∩ U₂ ∩ (u ⁻¹' Metric.closedBall (u x₀) 1) ∩ (v ⁻¹' Metric.closedBall (v x₀) 1)
  have hU : U ∈ 𝓝[t] x₀ := inter_mem (inter_mem (inter_mem hU₁ hU₂) hU₃) hU₄
  let K : ℝ := ‖B‖ * (Ku : ℝ) * (‖v x₀‖ + 1) + ‖B‖ * (‖u x₀‖ + 1) * (Kv : ℝ)
  refine ⟨_, U, hU, LipschitzOnWith.of_dist_le' (K := K) fun x hx y hy ↦ ?_⟩
  have hx_v : ‖v x‖ ≤ ‖v x₀‖ + 1 := by
    have hd : dist (v x) (v x₀) ≤ 1 := hx.2
    rw [dist_eq_norm] at hd
    calc
      ‖v x‖ = ‖(v x - v x₀) + v x₀‖ := by abel_nf
      _ ≤ ‖v x - v x₀‖ + ‖v x₀‖ := norm_add_le _ _
      _ ≤ ‖v x₀‖ + 1 := by linarith
  have hy_u : ‖u y‖ ≤ ‖u x₀‖ + 1 := by
    have hd : dist (u y) (u x₀) ≤ 1 := hy.1.2
    rw [dist_eq_norm] at hd
    calc
      ‖u y‖ = ‖(u y - u x₀) + u x₀‖ := by abel_nf
      _ ≤ ‖u y - u x₀‖ + ‖u x₀‖ := norm_add_le _ _
      _ ≤ ‖u x₀‖ + 1 := by linarith
  have hdu : ‖u x - u y‖ ≤ (Ku : ℝ) * dist x y := by
    rw [← dist_eq_norm]
    exact hlip_u.dist_le_mul x hx.1.1.1 y hy.1.1.1
  have hdv : ‖v x - v y‖ ≤ (Kv : ℝ) * dist x y := by
    rw [← dist_eq_norm]
    exact hlip_v.dist_le_mul x hx.1.1.2 y hy.1.1.2
  have hsplit : B (u x) (v x) - B (u y) (v y) =
      B (u x - u y) (v x) + B (u y) (v x - v y) := by
    simp [map_sub]
  rw [dist_eq_norm, hsplit]
  calc
    ‖B (u x - u y) (v x) + B (u y) (v x - v y)‖
      ≤ ‖B (u x - u y) (v x)‖ + ‖B (u y) (v x - v y)‖ := norm_add_le _ _
    _ ≤ ‖B‖ * ‖u x - u y‖ * ‖v x‖ + ‖B‖ * ‖u y‖ * ‖v x - v y‖ :=
        add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)
    _ ≤ ‖B‖ * ((Ku : ℝ) * dist x y) * (‖v x₀‖ + 1) +
        ‖B‖ * (‖u x₀‖ + 1) * ((Kv : ℝ) * dist x y) := by
        gcongr
    _ = K * dist x y := by ring

private lemma locallyLipschitzOn_inner {α E : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t : Set α} {u v : α → E}
    (hu : LocallyLipschitzOn t u) (hv : LocallyLipschitzOn t v) :
    LocallyLipschitzOn t (fun x ↦ ⟪u x, v x⟫_ℝ) :=
  locallyLipschitzOn_clm_apply2 (innerSL ℝ) hu hv

private lemma locallyLipschitzOn_smul {α E : Type*} [PseudoMetricSpace α]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {t : Set α} {c : α → ℝ} {v : α → E}
    (hc : LocallyLipschitzOn t c) (hv : LocallyLipschitzOn t v) :
    LocallyLipschitzOn t (fun x ↦ c x • v x) :=
  locallyLipschitzOn_clm_apply2 (ContinuousLinearMap.lsmul ℝ ℝ) hc hv

private lemma locallyLipschitzOn_mul {α : Type*} [PseudoMetricSpace α]
    {t : Set α} {a b : α → ℝ}
    (ha : LocallyLipschitzOn t a) (hb : LocallyLipschitzOn t b) :
    LocallyLipschitzOn t (fun x ↦ a x * b x) :=
  locallyLipschitzOn_clm_apply2 (ContinuousLinearMap.mul ℝ ℝ) ha hb

private lemma locallyLipschitzOn_inv₀ {α : Type*} [PseudoMetricSpace α]
    {t : Set α} {φ : α → ℝ} (hφ : LocallyLipschitzOn t φ) (hne : ∀ x ∈ t, φ x ≠ 0) :
    LocallyLipschitzOn t (fun x ↦ (φ x)⁻¹) := by
  intro x₀ hx₀
  obtain ⟨K, U₁, hU₁, hlip⟩ := hφ hx₀
  have hpos : 0 < |φ x₀| := abs_pos.mpr (hne x₀ hx₀)
  have hhalf : 0 < |φ x₀| / 2 := half_pos hpos
  have hU₂ : φ ⁻¹' Metric.closedBall (φ x₀) (|φ x₀| / 2) ∈ 𝓝[t] x₀ :=
    (hφ.continuousOn x₀ hx₀) (Metric.closedBall_mem_nhds (φ x₀) hhalf)
  let U := U₁ ∩ φ ⁻¹' Metric.closedBall (φ x₀) (|φ x₀| / 2)
  let c : ℝ := |φ x₀| / 2
  have hc_pos : 0 < c * c := mul_pos hhalf hhalf
  refine ⟨_, U, inter_mem hU₁ hU₂,
    LipschitzOnWith.of_dist_le' (K := (K : ℝ) / (c * c)) fun x hx y hy ↦ ?_⟩
  have hlb : ∀ z ∈ U, c ≤ |φ z| := fun z hz ↦ by
    have hd : dist (φ z) (φ x₀) ≤ c := hz.2
    rw [Real.dist_eq, abs_sub_comm] at hd
    have hrev := abs_sub_abs_le_abs_sub (φ x₀) (φ z)
    dsimp only [c] at hd ⊢
    linarith
  have hx_lb : c ≤ |φ x| := hlb x hx
  have hy_lb : c ≤ |φ y| := hlb y hy
  have hφx : φ x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hhalf hx_lb)
  have hφy : φ y ≠ 0 := abs_pos.mp (lt_of_lt_of_le hhalf hy_lb)
  have hprod_le : c * c ≤ |φ x| * |φ y| :=
    mul_le_mul hx_lb hy_lb hhalf.le (abs_nonneg _)
  have hd_xy : |φ x - φ y| ≤ (K : ℝ) * dist x y := by
    rw [← Real.dist_eq]
    exact hlip.dist_le_mul x hx.1 y hy.1
  rw [Real.dist_eq, inv_sub_inv hφx hφy, abs_div, abs_mul, abs_sub_comm]
  calc
    |φ x - φ y| / (|φ x| * |φ y|)
      ≤ |φ x - φ y| / (c * c) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hc_pos hprod_le
    _ ≤ ((K : ℝ) * dist x y) / (c * c) :=
        div_le_div_of_nonneg_right hd_xy hc_pos.le
    _ = ((K : ℝ) / (c * c)) * dist x y := by ring

private lemma locallyLipschitzOn_euclidean_toLp {α : Type*} [PseudoMetricSpace α] {m : ℕ}
    {t : Set α} {φ : Fin m → α → ℝ} (hφ : ∀ i, LocallyLipschitzOn t (φ i)) :
    LocallyLipschitzOn t (fun x ↦ WithLp.toLp 2 fun i ↦ φ i x) := by
  have hsum : LocallyLipschitzOn t
      (fun x ↦ ∑ i : Fin m, φ i x • EuclideanSpace.single i (1 : ℝ)) := by
    have hind : ∀ s : Finset (Fin m), LocallyLipschitzOn t
        (fun x ↦ ∑ i ∈ s, φ i x • EuclideanSpace.single i (1 : ℝ)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simpa using
          (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin m))).locallyLipschitz.locallyLipschitzOn
      | cons i s hi ih =>
        have hterm : LocallyLipschitzOn t (fun x ↦ φ i x • EuclideanSpace.single i (1 : ℝ)) :=
          locallyLipschitzOn_smul (hφ i)
            (LipschitzWith.const _).locallyLipschitz.locallyLipschitzOn
        simpa only [Finset.sum_cons] using hterm.add ih
    exact hind Finset.univ
  have hEq : (fun x ↦ WithLp.toLp 2 fun i ↦ φ i x) =
      (fun x ↦ ∑ i : Fin m, φ i x • EuclideanSpace.single i (1 : ℝ)) := by
    ext x j
    simp [Pi.single_apply]
  rwa [hEq]

variable {n m : ℕ}
  {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ}
  {s : Set ℝ} {α : ℝ → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}

private lemma minNormSafeController_eq_max_div_norm_sq_smul (x : EuclideanSpace ℝ (Fin n)) :
    minNormSafeController f g h α x =
      (max (-cbfDriftMargin f h α x) 0 * (‖gradG g h x‖ ^ 2)⁻¹) • gradG g h x := by
  rcases le_or_gt 0 (cbfDriftMargin f h α x) with hnn | hneg
  · have hmax : max (-cbfDriftMargin f h α x) 0 = 0 :=
      max_eq_right (neg_nonpos.mpr hnn)
    rw [minNormSafeController_of_nonneg hnn, hmax, zero_mul, zero_smul]
  · have hmax : max (-cbfDriftMargin f h α x) 0 = -cbfDriftMargin f h α x :=
      max_eq_left (neg_pos.mpr hneg).le
    rw [minNormSafeController_of_neg hneg, hmax, neg_mul, ← div_eq_mul_inv]

/-- If `h` is `C¹` on an open domain `X` and each column `g i` is continuous on `X`, then
`gradG g h` is continuous on `X`. -/
theorem continuousOn_gradG (hX : IsOpen X) (hh : ContDiffOn ℝ 1 h X)
    (hg : ∀ i : Fin m, ContinuousOn (g i) X) :
    ContinuousOn (gradG g h) X := by
  have hgrad : ContinuousOn (gradient h) X := continuousOn_gradient_of_contDiffOn_isOpen hX hh
  have hcoord : ContinuousOn (fun x (i : Fin m) ↦ ⟪gradient h x, g i x⟫_ℝ) X :=
    continuousOn_pi.mpr fun i ↦ hgrad.inner (hg i)
  have hEq : gradG g h =
      fun x ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm fun i ↦ ⟪gradient h x, g i x⟫_ℝ := by
    ext x i
    exact gradG_apply g h x i
  rw [hEq]
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp_continuousOn hcoord

/-- For any CBF on `D`, the drift margin `cbfDriftMargin f h α` is continuous on `D`. -/
theorem continuousOn_cbfDriftMargin (hcbf : IsCBFOn X f g h s α D) :
    ContinuousOn (cbfDriftMargin f h α) D := by
  have hgrad : ContinuousOn (gradient h) D :=
    (continuousOn_gradient_of_contDiffOn_isOpen hcbf.isOpen_domain hcbf.contDiffOn).mono
      hcbf.subset_domain
  have hf_cont : ContinuousOn f D :=
    hcbf.locallyLipschitzOn_drift.continuousOn.mono hcbf.subset_domain
  have hh_cont : ContinuousOn h D := hcbf.contDiffOn.continuousOn.mono hcbf.subset_domain
  have hαh : ContinuousOn (fun x ↦ α (h x)) D :=
    hcbf.isExtendedClassKOn.continuousOn.comp hh_cont hcbf.mapsTo_extendedDomain
  have hEq : cbfDriftMargin f h α = fun x ↦ ⟪gradient h x, f x⟫_ℝ + α (h x) :=
    funext (cbfDriftMargin_apply f h α)
  rw [hEq]
  exact (hgrad.inner hf_cont).add hαh

/-- If `gradient h` and every column `g i` are locally Lipschitz on `X`, then `gradG g h` is locally
Lipschitz on `X`. -/
theorem locallyLipschitzOn_gradG (hgrad : LocallyLipschitzOn X (gradient h))
    (hg : ∀ i : Fin m, LocallyLipschitzOn X (g i)) :
    LocallyLipschitzOn X (gradG g h) := by
  have hEq : gradG g h = fun x ↦ WithLp.toLp 2 fun i ↦ ⟪gradient h x, g i x⟫_ℝ := by
    ext x i
    exact gradG_apply g h x i
  rw [hEq]
  exact locallyLipschitzOn_euclidean_toLp fun i ↦ locallyLipschitzOn_inner hgrad (hg i)

/-- For a CBF whose gradient `gradient h` is locally Lipschitz on `X` and whose comparison function
`α` is locally Lipschitz on `s`, the drift margin `cbfDriftMargin f h α` is locally Lipschitz on
`D`. -/
theorem locallyLipschitzOn_cbfDriftMargin (hcbf : IsCBFOn X f g h s α D)
    (hgrad : LocallyLipschitzOn X (gradient h)) (hα : LocallyLipschitzOn s α) :
    LocallyLipschitzOn D (cbfDriftMargin f h α) := by
  have hh_lip : LocallyLipschitzOn D h :=
    (locallyLipschitzOn_of_contDiffOn_isOpen hcbf.isOpen_domain hcbf.contDiffOn).mono
      hcbf.subset_domain
  have hinner : LocallyLipschitzOn D (fun x ↦ ⟪gradient h x, f x⟫_ℝ) :=
    locallyLipschitzOn_inner (hgrad.mono hcbf.subset_domain)
      (hcbf.locallyLipschitzOn_drift.mono hcbf.subset_domain)
  have hcomp : LocallyLipschitzOn D (α ∘ h) :=
    locallyLipschitzOn_comp hα hh_lip hcbf.mapsTo_extendedDomain
  have hEq : cbfDriftMargin f h α = fun x ↦ ⟪gradient h x, f x⟫_ℝ + (α ∘ h) x := by
    ext x
    exact cbfDriftMargin_apply f h α x
  rw [hEq]
  exact hinner.add hcomp

end RegularityHelpers

/-! ### 3. Continuity and local Lipschitzness away from the discontinuity locus -/

section DiscontinuityCharacterization

variable {n m : ℕ}
  {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ}
  {s : Set ℝ} {α : ℝ → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}

private lemma gradG_ne_zero_of_sdiff_discontSetAlpha (hcbf : IsCBFOn X f g h s α D)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ cbfSafeSet X h \ cbfDiscontSetAlpha X f g h α)
    (hle : cbfDriftMargin f h α x ≤ 0) :
    gradG g h x ≠ 0 := by
  rcases eq_or_lt_of_le hle with hEq | hlt
  · intro hG0
    exact hx.2 (mem_cbfDiscontSetAlpha_iff.mpr ⟨hx.1, hEq, hG0⟩)
  · exact gradG_ne_zero_of_mem_nonzeroControlSet hcbf
      (mem_nonzeroControlSet_iff.mpr ⟨hcbf.cbfSafeSet_subset hx.1, hlt⟩)

/-- For any CBF `h`, the minimum-norm safe controller `minNormSafeController f g h α` is continuous
on `cbfSafeSet X h \ cbfDiscontSetAlpha X f g h α` (without requiring local Lipschitzness of
`gradient h` or `α`). -/
theorem continuousOn_minNormSafeController_sdiff_discontSetAlpha
    (hcbf : IsCBFOn X f g h s α D) :
    ContinuousOn (minNormSafeController f g h α)
      (cbfSafeSet X h \ cbfDiscontSetAlpha X f g h α) := by
  let S := cbfSafeSet X h \ cbfDiscontSetAlpha X f g h α
  have hSD : S ⊆ D := sdiff_subset.trans hcbf.cbfSafeSet_subset
  have hSX : S ⊆ X := hSD.trans hcbf.subset_domain
  have hN_cont : ContinuousOn (cbfDriftMargin f h α) S :=
    (continuousOn_cbfDriftMargin hcbf).mono hSD
  have ha_cont : ContinuousOn (gradG g h) S :=
    (continuousOn_gradG hcbf.isOpen_domain hcbf.contDiffOn
      fun i ↦ (hcbf.locallyLipschitzOn_input i).continuousOn).mono hSX
  intro x₀ hx₀
  rcases lt_or_ge 0 (cbfDriftMargin f h α x₀) with hpos | hle
  · have hev : ∀ᶠ x in 𝓝[S] x₀, minNormSafeController f g h α x = 0 := by
      filter_upwards [(hN_cont x₀ hx₀) (Ioi_mem_nhds hpos)] with x hx
      exact minNormSafeController_of_nonneg (le_of_lt hx)
    have hx₀_eq : minNormSafeController f g h α x₀ = 0 :=
      minNormSafeController_of_nonneg hpos.le
    exact (continuousWithinAt_const (b := (0 : EuclideanSpace ℝ (Fin m)))).congr_of_eventuallyEq
      hev hx₀_eq
  · have ha₀ : gradG g h x₀ ≠ 0 := gradG_ne_zero_of_sdiff_discontSetAlpha hcbf hx₀ hle
    have hna₀ : ‖gradG g h x₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha₀)
    have hmax_cont : ContinuousWithinAt (fun x ↦ max (-cbfDriftMargin f h α x) 0) S x₀ :=
      (hN_cont x₀ hx₀).neg.max continuousWithinAt_const
    have hden_cont : ContinuousWithinAt (fun x ↦ ‖gradG g h x‖ ^ 2) S x₀ :=
      (ha_cont x₀ hx₀).norm.pow 2
    have hcoeff_cont : ContinuousWithinAt
        (fun x ↦ max (-cbfDriftMargin f h α x) 0 * (‖gradG g h x‖ ^ 2)⁻¹) S x₀ :=
      hmax_cont.mul (hden_cont.inv₀ hna₀)
    have hsmul_cont : ContinuousWithinAt
        (fun x ↦ (max (-cbfDriftMargin f h α x) 0 * (‖gradG g h x‖ ^ 2)⁻¹) • gradG g h x)
        S x₀ :=
      hcoeff_cont.smul (ha_cont x₀ hx₀)
    have hEq : minNormSafeController f g h α =
        fun x ↦ (max (-cbfDriftMargin f h α x) 0 * (‖gradG g h x‖ ^ 2)⁻¹) • gradG g h x :=
      funext minNormSafeController_eq_max_div_norm_sq_smul
    rwa [hEq]

/-- If `h` is a CBF whose gradient `gradient h` is locally Lipschitz on `X` and whose extended
class-$\kappa$ function `α` is locally Lipschitz on `s`, then the minimum-norm safe controller
`minNormSafeController f g h α` is locally Lipschitz on
`cbfSafeSet X h \ cbfDiscontSetAlpha X f g h α`. -/
theorem locallyLipschitzOn_minNormSafeController_sdiff_discontSetAlpha
    (hcbf : IsCBFOn X f g h s α D)
    (hgrad : LocallyLipschitzOn X (gradient h))
    (hα : LocallyLipschitzOn s α) :
    LocallyLipschitzOn (cbfSafeSet X h \ cbfDiscontSetAlpha X f g h α)
      (minNormSafeController f g h α) := by
  let S := cbfSafeSet X h \ cbfDiscontSetAlpha X f g h α
  have hSD : S ⊆ D := sdiff_subset.trans hcbf.cbfSafeSet_subset
  have hSX : S ⊆ X := hSD.trans hcbf.subset_domain
  have hN_lip : LocallyLipschitzOn S (cbfDriftMargin f h α) :=
    (locallyLipschitzOn_cbfDriftMargin hcbf hgrad hα).mono hSD
  have ha_lip : LocallyLipschitzOn S (gradG g h) :=
    (locallyLipschitzOn_gradG hgrad hcbf.locallyLipschitzOn_input).mono hSX
  intro x₀ hx₀
  rcases lt_or_ge 0 (cbfDriftMargin f h α x₀) with hpos | hle
  · have hU : (cbfDriftMargin f h α) ⁻¹' Ioi 0 ∈ 𝓝[S] x₀ :=
      (hN_lip.continuousOn x₀ hx₀) (Ioi_mem_nhds hpos)
    refine ⟨0, S ∩ (cbfDriftMargin f h α) ⁻¹' Ioi 0, inter_mem self_mem_nhdsWithin hU,
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [minNormSafeController_of_nonneg (le_of_lt hx.2),
      minNormSafeController_of_nonneg (le_of_lt hy.2), dist_self, NNReal.coe_zero, zero_mul]
  · have ha₀ : gradG g h x₀ ≠ 0 := gradG_ne_zero_of_sdiff_discontSetAlpha hcbf hx₀ hle
    let S' : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ S | gradG g h x ≠ 0}
    have hx₀' : x₀ ∈ S' := ⟨hx₀, ha₀⟩
    have hS'S : S' ⊆ S := fun _ hx ↦ hx.1
    have hmax_lip : LocallyLipschitzOn S' (fun x ↦ max (-cbfDriftMargin f h α x) 0) :=
      locallyLipschitzOn_comp
        (LipschitzWith.id.max_const 0).locallyLipschitz.locallyLipschitzOn
        (hN_lip.neg.mono hS'S) (mapsTo_univ _ _)
    have hsq_lip : LocallyLipschitzOn S' (fun x ↦ ‖gradG g h x‖ ^ 2) := by
      have hEq_sq : (fun x ↦ ‖gradG g h x‖ ^ 2) = fun x ↦ ⟪gradG g h x, gradG g h x⟫_ℝ := by
        ext x
        exact (real_inner_self_eq_norm_sq (gradG g h x)).symm
      rw [hEq_sq]
      exact locallyLipschitzOn_inner (ha_lip.mono hS'S) (ha_lip.mono hS'S)
    have hinv_lip : LocallyLipschitzOn S' (fun x ↦ (‖gradG g h x‖ ^ 2)⁻¹) :=
      locallyLipschitzOn_inv₀ hsq_lip fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hx.2)
    have hformula_lip : LocallyLipschitzOn S'
        (fun x ↦ (max (-cbfDriftMargin f h α x) 0 * (‖gradG g h x‖ ^ 2)⁻¹) • gradG g h x) :=
      locallyLipschitzOn_smul (locallyLipschitzOn_mul hmax_lip hinv_lip) (ha_lip.mono hS'S)
    have hEq : minNormSafeController f g h α =
        fun x ↦ (max (-cbfDriftMargin f h α x) 0 * (‖gradG g h x‖ ^ 2)⁻¹) • gradG g h x :=
      funext minNormSafeController_eq_max_div_norm_sq_smul
    rw [hEq]
    obtain ⟨K, V, hV, hlipV⟩ := hformula_lip hx₀'
    have hopen_ne : (gradG g h) ⁻¹' ({0}ᶜ : Set (EuclideanSpace ℝ (Fin m))) ∈ 𝓝[S] x₀ :=
      (ha_lip.continuousOn x₀ hx₀) (isOpen_compl_singleton.mem_nhds ha₀)
    have hS'_mem : S' ∈ 𝓝[S] x₀ := by
      have hS'_eq : S' = S ∩ (gradG g h) ⁻¹' ({0}ᶜ : Set (EuclideanSpace ℝ (Fin m))) := rfl
      rw [hS'_eq]
      exact inter_mem self_mem_nhdsWithin hopen_ne
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hV hS'_mem
    obtain ⟨W₁, hW₁, hW₁_sub⟩ := hV
    obtain ⟨W₂, hW₂, hW₂_sub⟩ := hS'_mem
    refine ⟨K, V, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨W₁ ∩ W₂, inter_mem hW₁ hW₂, fun y hy ↦ ?_⟩, hlipV⟩
    exact hW₁_sub ⟨hy.1.1, hW₂_sub ⟨hy.1.2, hy.2⟩⟩

end DiscontinuityCharacterization

/-! ### 4. Safe-set continuity, Lipschitz criteria, and compact relative-degree obstructions -/

section SafeSetContinuityAndObstructions

variable {n m : ℕ}
  {X : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → ℝ}
  {s : Set ℝ} {α : ℝ → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}

/-- If `h` is a CBF whose potential discontinuity set `cbfDiscontSetAlpha X f g h α` is empty, then
`minNormSafeController f g h α` is continuous on `cbfSafeSet X h`. -/
theorem continuousOn_minNormSafeController_of_discontSetAlpha_empty
    (hcbf : IsCBFOn X f g h s α D)
    (hempty : cbfDiscontSetAlpha X f g h α = ∅) :
    ContinuousOn (minNormSafeController f g h α) (cbfSafeSet X h) := by
  have hcont := continuousOn_minNormSafeController_sdiff_discontSetAlpha hcbf
  rwa [hempty, sdiff_empty] at hcont

/-- If `h` is a CBF with compact safe set `cbfSafeSet X h` and empty potential discontinuity set
`cbfDiscontSetAlpha X f g h α`, then the image of `cbfSafeSet X h` under
`minNormSafeController f g h α` is bounded. -/
theorem isBounded_image_minNormSafeController_of_isCompact
    (hcbf : IsCBFOn X f g h s α D)
    (hcomp : IsCompact (cbfSafeSet X h))
    (hempty : cbfDiscontSetAlpha X f g h α = ∅) :
    IsBounded (minNormSafeController f g h α '' cbfSafeSet X h) :=
  (hcomp.image_of_continuousOn
    (continuousOn_minNormSafeController_of_discontSetAlpha_empty hcbf hempty)).isBounded

/-- If `h` is a CBF whose potential discontinuity set is confined to `frontier (cbfSafeSet X h)`
and `0 < ⟪gradient h x, f x⟫_ℝ` holds at every boundary state `x ∈ frontier (cbfSafeSet X h)` where
`gradG g h x = 0`, then `minNormSafeController f g h α` is continuous on `cbfSafeSet X h`. -/
theorem continuousOn_minNormSafeController_of_frontier_pos
    (hcbf : IsCBFOn X f g h s α D)
    (hsub : cbfDiscontSetAlpha X f g h α ⊆ frontier (cbfSafeSet X h))
    (hpos : ∀ x ∈ frontier (cbfSafeSet X h), gradG g h x = 0 → 0 < ⟪gradient h x, f x⟫_ℝ) :
    ContinuousOn (minNormSafeController f g h α) (cbfSafeSet X h) := by
  have hempty : cbfDiscontSetAlpha X f g h α = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hxZ
    obtain ⟨hxC, hN0, hG0⟩ := mem_cbfDiscontSetAlpha_iff.mp hxZ
    have hxX : x ∈ X := (mem_cbfSafeSet_iff.mp hxC).1
    have hcont : ContinuousAt h x :=
      hcbf.contDiffOn.continuousOn.continuousAt (hcbf.isOpen_domain.mem_nhds hxX)
    have hh0 : h x = 0 :=
      apply_eq_zero_of_mem_frontier_cbfSafeSet hcbf.isOpen_domain hxX (hsub hxZ) hcont
    rw [cbfDriftMargin_apply, hh0, hcbf.isExtendedClassKOn.map_zero, add_zero] at hN0
    linarith [hpos x (hsub hxZ) hG0]
  exact continuousOn_minNormSafeController_of_discontSetAlpha_empty hcbf hempty

/-- If `h` is a CBF with locally Lipschitz gradient on `X` and locally Lipschitz extended
class-$\kappa$ function `α` on `s`, and `0 < cbfDriftMargin f h α x` holds at every
`x ∈ cbfSafeSet X h` where `gradG g h x = 0`, then `minNormSafeController f g h α` is locally
Lipschitz on `cbfSafeSet X h`. -/
theorem locallyLipschitzOn_minNormSafeController_of_discontSetAlpha_empty
    (hcbf : IsCBFOn X f g h s α D)
    (hgrad : LocallyLipschitzOn X (gradient h))
    (hα : LocallyLipschitzOn s α)
    (hpos : ∀ x ∈ cbfSafeSet X h, gradG g h x = 0 → 0 < cbfDriftMargin f h α x) :
    LocallyLipschitzOn (cbfSafeSet X h) (minNormSafeController f g h α) := by
  have hempty : cbfDiscontSetAlpha X f g h α = ∅ :=
    (cbfDiscontSetAlpha_eq_empty_iff hcbf).mpr hpos
  have hlip := locallyLipschitzOn_minNormSafeController_sdiff_discontSetAlpha hcbf hgrad hα
  rwa [hempty, sdiff_empty] at hlip

/-- If `h` is a CBF whose potential discontinuity set is confined to `frontier (cbfSafeSet X h)`,
`gradient h` is locally Lipschitz on `X`, `α` is locally Lipschitz on `s`, and
`0 < ⟪gradient h x, f x⟫_ℝ` holds at every boundary state `x ∈ frontier (cbfSafeSet X h)` where
`gradG g h x = 0`, then `minNormSafeController f g h α` is locally Lipschitz on
`cbfSafeSet X h`. -/
theorem locallyLipschitzOn_minNormSafeController_of_frontier_pos
    (hcbf : IsCBFOn X f g h s α D)
    (hsub : cbfDiscontSetAlpha X f g h α ⊆ frontier (cbfSafeSet X h))
    (hgrad : LocallyLipschitzOn X (gradient h))
    (hα : LocallyLipschitzOn s α)
    (hpos : ∀ x ∈ frontier (cbfSafeSet X h), gradG g h x = 0 → 0 < ⟪gradient h x, f x⟫_ℝ) :
    LocallyLipschitzOn (cbfSafeSet X h) (minNormSafeController f g h α) := by
  have hempty : cbfDiscontSetAlpha X f g h α = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hxZ
    obtain ⟨hxC, hN0, hG0⟩ := mem_cbfDiscontSetAlpha_iff.mp hxZ
    have hxX : x ∈ X := (mem_cbfSafeSet_iff.mp hxC).1
    have hcont : ContinuousAt h x :=
      hcbf.contDiffOn.continuousOn.continuousAt (hcbf.isOpen_domain.mem_nhds hxX)
    have hh0 : h x = 0 :=
      apply_eq_zero_of_mem_frontier_cbfSafeSet hcbf.isOpen_domain hxX (hsub hxZ) hcont
    rw [cbfDriftMargin_apply, hh0, hcbf.isExtendedClassKOn.map_zero, add_zero] at hN0
    linarith [hpos x (hsub hxZ) hG0]
  have hlip := locallyLipschitzOn_minNormSafeController_sdiff_discontSetAlpha hcbf hgrad hα
  rwa [hempty, sdiff_empty] at hlip

/-- On a compact nonempty safe set `cbfSafeSet X h` of a `C¹` function `h` on an open set `X` whose
gradient does not vanish on `frontier (cbfSafeSet X h)`, there always exists an interior state
`y ∈ interior (cbfSafeSet X h)` where `gradient h y = 0` and `gradG g h y = 0` for every input
field `g`. -/
theorem exists_mem_interior_gradG_eq_zero_of_isCompact
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hX : IsOpen X) (hcomp : IsCompact (cbfSafeSet X h))
    (hne : (cbfSafeSet X h).Nonempty) (hh : ContDiffOn ℝ 1 h X)
    (hreg : ∀ x ∈ frontier (cbfSafeSet X h), gradient h x ≠ 0) :
    ∃ y ∈ interior (cbfSafeSet X h), gradient h y = 0 ∧ gradG g h y = 0 := by
  let C := cbfSafeSet X h
  by_cases hC_univ : C = Set.univ
  · obtain ⟨y, _⟩ := hne
    have hcomp_univ : IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := hC_univ ▸ hcomp
    have hall_zero : ∀ v : EuclideanSpace ℝ (Fin n), v = 0 := by
      intro v
      by_contra hv
      obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hcomp_univ.isBounded
      let t : ℝ := max R 0 + 1
      have ht_pos : 0 < t := by positivity
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : EuclideanSpace ℝ (Fin n) := (t / ‖v‖) • v
      have hdist : dist w 0 ≤ R := hR (mem_univ w) (mem_univ 0)
      have hnorm : dist w 0 = t := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (div_nonneg ht_pos.le hv_pos.le),
          div_mul_cancel₀ _ hv_pos.ne']
      have hRt : R < t := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
      linarith
    have hy_int : y ∈ interior C := by simp [hC_univ]
    have hgy : gradient h y = 0 := hall_zero _
    exact ⟨y, hy_int, hgy, gradG_eq_zero_iff.mpr fun i ↦ by rw [hgy, inner_zero_left]⟩
  · have hfr_ne : (frontier C).Nonempty := nonempty_frontier_iff.mpr ⟨hne, hC_univ⟩
    obtain ⟨x₁, hx₁_fr⟩ := hfr_ne
    have hx₁_C : x₁ ∈ C := hcomp.isClosed.frontier_subset hx₁_fr
    have hx₁_X : x₁ ∈ X := (mem_cbfSafeSet_iff.mp hx₁_C).1
    have hdiff₁ : DifferentiableAt ℝ h x₁ :=
      ((hh x₁ hx₁_X).contDiffAt (hX.mem_nhds hx₁_X)).differentiableAt one_ne_zero
    have hx₁_zero : h x₁ = 0 :=
      apply_eq_zero_of_mem_frontier_cbfSafeSet hX hx₁_X hx₁_fr hdiff₁.continuousAt
    let v := gradient h x₁
    have hv_ne : v ≠ 0 := hreg x₁ hx₁_fr
    have hv_sq : 0 < ⟪v, v⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₁ + t • v
    have hγ_deriv : HasDerivAt γ v 0 := by
      simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₁
    have hγ0 : γ 0 = x₁ := by simp [γ]
    have hhγ_deriv : HasDerivAt (h ∘ γ) ⟪v, v⟫_ℝ 0 := by
      have hd := (show HasFDerivAt h (fderiv ℝ h x₁) (γ 0) by
        rw [hγ0]; exact hdiff₁.hasFDerivAt).comp_hasDerivAt 0 hγ_deriv
      rwa [← inner_gradient_left] at hd
    have hslope : Tendsto (fun t : ℝ ↦ (h (γ t) - h (γ 0)) / t) (𝓝[>] 0) (𝓝 ⟪v, v⟫_ℝ) := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp hhγ_deriv).mono_left (nhdsGT_le_nhdsNE 0)
      have hfun : slope (h ∘ γ) 0 = fun t : ℝ ↦ (h (γ t) - h (γ 0)) / t := by
        ext t
        simp [slope_def_field]
      rwa [hfun] at ht
    have hγ_tend : Tendsto γ (𝓝[>] 0) (𝓝 x₁) := by
      have hc := hγ_deriv.continuousAt.tendsto
      rw [hγ0] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ γ t ∈ X ∧ 0 < (h (γ t) - h (γ 0)) / t := by
      filter_upwards [self_mem_nhdsWithin, hγ_tend.eventually (hX.mem_nhds hx₁_X),
        hslope.eventually (Ioi_mem_nhds hv_sq)] with t ht hγX hsl
      exact ⟨ht, hγX, hsl⟩
    obtain ⟨t₀, ht₀_pos, hγt₀_X, hsl_pos⟩ := hev.exists
    have hx₀_pos : 0 < h (γ t₀) := by
      have hmul : 0 < (h (γ t₀) - h (γ 0)) / t₀ * t₀ := mul_pos hsl_pos ht₀_pos
      rw [div_mul_cancel₀ _ ht₀_pos.ne', hγ0, hx₁_zero, sub_zero] at hmul
      exact hmul
    have hx₀_C : γ t₀ ∈ C := mem_cbfSafeSet_iff.mpr ⟨hγt₀_X, hx₀_pos.le⟩
    have hcontC : ContinuousOn h C := hh.continuousOn.mono fun _ hz ↦ (mem_cbfSafeSet_iff.mp hz).1
    obtain ⟨y, hyC, hymax⟩ := hcomp.exists_isMaxOn hne hcontC
    have hy_X : y ∈ X := (mem_cbfSafeSet_iff.mp hyC).1
    have hy_pos : 0 < h y := lt_of_lt_of_le hx₀_pos (hymax hx₀_C)
    have hdiff_y : DifferentiableAt ℝ h y :=
      ((hh y hy_X).contDiffAt (hX.mem_nhds hy_X)).differentiableAt one_ne_zero
    have hy_int : y ∈ interior C :=
      mem_interior_cbfSafeSet_of_pos hX hy_X hdiff_y.continuousAt hy_pos
    have hlocmax : IsLocalMax h y := by
      rw [IsLocalMax, IsMaxFilter]
      filter_upwards [mem_interior_iff_mem_nhds.mp hy_int] with z hz
      exact hymax hz
    have hfderiv_y : fderiv ℝ h y = 0 := hlocmax.hasFDerivAt_eq_zero hdiff_y.hasFDerivAt
    have hgrad_y : gradient h y = 0 := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      rw [toDual_gradient, hfderiv_y, map_zero]
    refine ⟨y, hy_int, hgrad_y, gradG_eq_zero_iff.mpr fun i ↦ ?_⟩
    rw [hgrad_y, inner_zero_left]

/-- For a constant input matrix with columns `B : Fin m → EuclideanSpace ℝ (Fin n)` that does not
have full row rank (`∃ v ≠ 0, ∀ i, ⟪v, B i⟫_ℝ = 0`), on any compact nonempty safe set
`cbfSafeSet X h` of a `C¹` function `h` on an open set `X` with nonvanishing gradient on
`frontier (cbfSafeSet X h)`, there exists a boundary state `y ∈ frontier (cbfSafeSet X h)` where
`gradG (fun i _ ↦ B i) h y = 0`. -/
theorem exists_mem_frontier_gradG_eq_zero_of_isCompact
    {B : Fin m → EuclideanSpace ℝ (Fin n)}
    (hrank : ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ ∀ i : Fin m, ⟪v, B i⟫_ℝ = 0)
    (hX : IsOpen X) (hcomp : IsCompact (cbfSafeSet X h))
    (hne : (cbfSafeSet X h).Nonempty) (hh : ContDiffOn ℝ 1 h X)
    (hreg : ∀ y ∈ frontier (cbfSafeSet X h), gradient h y ≠ 0) :
    ∃ y ∈ frontier (cbfSafeSet X h), gradG (fun i _ ↦ B i) h y = 0 := by
  let C := cbfSafeSet X h
  obtain ⟨v, hv_ne, hvB⟩ := hrank
  obtain ⟨y, hyC, hymax⟩ := hcomp.exists_isMaxOn hne (innerSL ℝ v).continuous.continuousOn
  have hy_not_int : y ∉ interior C := by
    intro hyint
    have htend : Tendsto (fun t : ℝ ↦ y + t • v) (𝓝[>] 0) (𝓝 y) := by
      have hc : ContinuousAt (fun t : ℝ ↦ y + t • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ y + t • v ∈ C := by
      filter_upwards [self_mem_nhdsWithin,
        htend.eventually (mem_interior_iff_mem_nhds.mp hyint)] with t ht hyt
      exact ⟨ht, hyt⟩
    obtain ⟨t, ht_pos, hyt_C⟩ := hev.exists
    have hle : ⟪v, y + t • v⟫_ℝ ≤ ⟪v, y⟫_ℝ := hymax hyt_C
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hvsq : 0 < t * ‖v‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))
    linarith
  have hy_fr : y ∈ frontier C := ⟨subset_closure hyC, hy_not_int⟩
  have hy_X : y ∈ X := (mem_cbfSafeSet_iff.mp hyC).1
  have hdiff : DifferentiableAt ℝ h y :=
    ((hh y hy_X).contDiffAt (hX.mem_nhds hy_X)).differentiableAt one_ne_zero
  have hy0 : h y = 0 :=
    apply_eq_zero_of_mem_frontier_cbfSafeSet hX hy_X hy_fr hdiff.continuousAt
  have hgne : gradient h y ≠ 0 := hreg y hy_fr
  have hL₁ : fderiv ℝ h y ≠ 0 := by
    intro h0
    apply hgne
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [toDual_gradient, h0, map_zero]
  let h₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪v, y - z⟫_ℝ
  have h₂0 : h₂ y = 0 := by simp [h₂]
  have hd₂ : HasFDerivAt h₂ (-(innerSL ℝ v)) y := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ y - z)
        (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y := by
      simpa [sub_eq_add_neg] using (hasFDerivAt_id y).neg.const_add y
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ v (y - z))
        ((innerSL ℝ v).comp
          (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) y :=
      (innerSL ℝ v).hasFDerivAt.comp y h1
    have hcomp_eq : (innerSL ℝ v).comp
        (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) = -(innerSL ℝ v) := by
      ext z
      simp
    simpa [h₂, innerSL_apply_apply, hcomp_eq] using h2
  have hL₂ : -(innerSL ℝ v) ≠ 0 := by
    intro h0
    have hval := congrArg (fun L ↦ L v) h0
    simp [innerSL_apply_apply, hv_ne] at hval
  have hsub : ∀ᶠ z in 𝓝 y, 0 ≤ h z → 0 ≤ h₂ z := by
    filter_upwards [hX.mem_nhds hy_X] with z hzX hz0
    have hle : ⟪v, z⟫_ℝ ≤ ⟪v, y⟫_ℝ := hymax (mem_cbfSafeSet_iff.mpr ⟨hzX, hz0⟩)
    change 0 ≤ ⟪v, y - z⟫_ℝ
    rw [inner_sub_right]
    linarith
  obtain ⟨a, _, hEq⟩ := exists_nonneg_fderiv_eq_smul_of_eventually_superlevel_subset
    hdiff.hasFDerivAt hd₂ hy0 h₂0 hL₁ hsub
  have ha_ne : a ≠ 0 := by
    intro haz
    rw [haz, zero_smul] at hEq
    exact hL₂ hEq
  have hneg_v : -v = a • gradient h y := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [map_smul, toDual_gradient]
    ext z
    have hEval := ContinuousLinearMap.ext_iff.mp hEq z
    simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, inner_neg_left] using hEval
  have hgrad_eq : gradient h y = (-a⁻¹) • v := by
    calc
      gradient h y = a⁻¹ • (a • gradient h y) := by
        rw [smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
      _ = a⁻¹ • (-v) := by rw [← hneg_v]
      _ = (-a⁻¹) • v := by rw [smul_neg, neg_smul]
  refine ⟨y, hy_fr, gradG_eq_zero_iff.mpr fun i ↦ ?_⟩
  rw [hgrad_eq, real_inner_smul_left, hvB i, mul_zero]

end SafeSetContinuityAndObstructions

end Papers.arxiv_2306_07398

end
