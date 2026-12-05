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

public import Papers.arxiv_2306_07070.SlabDomains

import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# $C^1$ and $C^2$ Partial-Derivative Calculus on Space-Time Slabs

Bidirectional $C^1$ and $C^2$ partial-derivative calculus on `slab T` ($\mathbb{R} \times [0, T]$),
Schwarz symmetry of mixed spatial-temporal partial derivatives up to the boundary $t \in \{0, T\}$,
and extension of the classical wave PDE $u_{tt} - u_{xx} = |u_x|^p$ to the closed interval $[0, T]$,
supporting `arXiv:2306.07070v1`.

## Main declarations

- `continuousOn_of_contDiffOn_one_slab`, `hasDerivAt_space_of_contDiffOn_one_slab`,
  `hasDerivWithinAt_time_of_contDiffOn_one_slab`, `hasDerivAt_time_of_contDiffOn_one_slab`,
  `continuousOn_deriv_space_of_contDiffOn_one_slab`,
  `continuousOn_derivWithin_time_of_contDiffOn_one_slab`, `contDiffOn_one_slab_of_partials`,
  `contDiffOn_one_slab_iff_partials`: characterization of $C^1(\mathbb{R} \times [0, T])$ via
  continuous spatial and relative temporal partial derivatives.
- `contDiffOn_two_slab_of_c1_partials`, `contDiffOn_one_deriv_space_of_contDiffOn_two_slab`,
  `contDiffOn_one_derivWithin_time_of_contDiffOn_two_slab`, `deriv_derivWithin_slab_comm`: $C^2$
  slab builder and boundary-inclusive Schwarz mixed-partial symmetry.
- `IsClassicalSolution.pde_eq_Icc`: extension of the PDE to $t \in [0, T]$.

## Source correspondence

- `\label{initial_value_problem}` (eq. 1.1) and Section 2–3 regularity transitions:
  `contDiffOn_one_slab_iff_partials`, `contDiffOn_two_slab_of_c1_partials`,
  `deriv_derivWithin_slab_comm`, `IsClassicalSolution.pde_eq_Icc`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_07070

open Set Function Filter
open scoped Topology ContDiff

/-! ### Slab $C^1$ and $C^2$ partial-derivative calculus -/

section SlabCalculus

private theorem continuousOn_fderivWithin_of_contDiffOn_one {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hw : ContDiffOn ℝ 1 (Function.uncurry w) (slab T)) :
    ContinuousOn (fderivWithin ℝ (Function.uncurry w) (slab T)) (slab T) :=
  hw.continuousOn_fderivWithin (uniqueDiffOn_slab hT) le_rfl

/-- A $C^1$ function on `slab T` is continuous on `slab T`. -/
theorem continuousOn_of_contDiffOn_one_slab {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hw : ContDiffOn ℝ 1 (Function.uncurry w) (slab T)) :
    ContinuousOn (Function.uncurry w) (slab T) :=
  hw.continuousOn

private theorem hasDerivAt_space_fderivWithin {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hw : ContDiffOn ℝ 1 (Function.uncurry w) (slab T)) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun y ↦ w y t) (fderivWithin ℝ (Function.uncurry w) (slab T) (x, t) (1, 0)) x := by
  have hdiff : DifferentiableWithinAt ℝ (Function.uncurry w) (slab T) (x, t) :=
    (hw.differentiableOn one_ne_zero) (x, t) (mem_slab.mpr ht)
  have hline : HasDerivWithinAt (fun y : ℝ ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) Set.univ x :=
    (hasDerivWithinAt_id x Set.univ).prodMk (hasDerivWithinAt_const x Set.univ t)
  have hcomp := hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt x hline
    (fun y _ ↦ mem_slab.mpr ht)
  rw [hasDerivWithinAt_univ] at hcomp
  exact hcomp

/-- For $w \in C^1(\mathrm{slab}\ T)$, at every point $(x, t) \in \mathrm{slab}\ T$ the spatial
slice $y \mapsto w(y, t)$ is differentiable at $x$. -/
theorem hasDerivAt_space_of_contDiffOn_one_slab {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hw : ContDiffOn ℝ 1 (Function.uncurry w) (slab T)) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun y ↦ w y t) (deriv (fun y ↦ w y t) x) x := by
  have h := hasDerivAt_space_fderivWithin (x := x) hw ht
  rwa [h.deriv]

private theorem fderivWithin_slab_apply_one_zero {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hw : ContDiffOn ℝ 1 (Function.uncurry w) (slab T)) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    fderivWithin ℝ (Function.uncurry w) (slab T) (x, t) (1, 0) = deriv (fun y ↦ w y t) x :=
  (hasDerivAt_space_fderivWithin (x := x) hw ht).deriv.symm

private theorem hasDerivWithinAt_time_fderivWithin {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hw : ContDiffOn ℝ 1 (Function.uncurry w) (slab T)) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ w x s)
      (fderivWithin ℝ (Function.uncurry w) (slab T) (x, t) (0, 1)) (Set.Icc 0 T) t := by
  have hdiff : DifferentiableWithinAt ℝ (Function.uncurry w) (slab T) (x, t) :=
    (hw.differentiableOn one_ne_zero) (x, t) (mem_slab.mpr ht)
  have hline : HasDerivWithinAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) (Set.Icc 0 T) t :=
    (hasDerivWithinAt_const t (Set.Icc 0 T) x).prodMk (hasDerivWithinAt_id t (Set.Icc 0 T))
  exact hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt t hline (fun _ hs ↦ mem_slab.mpr hs)

/-- For $w \in C^1(\mathrm{slab}\ T)$ ($T > 0$), at every point $(x, t) \in \mathrm{slab}\ T$ the
time slice $s \mapsto w(x, s)$ has derivative within $[0, T]$ equal to its `derivWithin`. -/
theorem hasDerivWithinAt_time_of_contDiffOn_one_slab {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hw : ContDiffOn ℝ 1 (Function.uncurry w) (slab T))
    {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ w x s) (derivWithin (fun s ↦ w x s) (Set.Icc 0 T) t)
      (Set.Icc 0 T) t := by
  have h := hasDerivWithinAt_time_fderivWithin (x := x) hw ht
  rwa [h.derivWithin (uniqueDiffOn_Icc hT t ht)]

private theorem fderivWithin_slab_apply_zero_one {w : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hw : ContDiffOn ℝ 1 (Function.uncurry w) (slab T)) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    fderivWithin ℝ (Function.uncurry w) (slab T) (x, t) (0, 1) =
      derivWithin (fun s ↦ w x s) (Set.Icc 0 T) t :=
  ((hasDerivWithinAt_time_fderivWithin (x := x) hw ht).derivWithin
    (uniqueDiffOn_Icc hT t ht)).symm

/-- For $w \in C^1(\mathrm{slab}\ T)$ and $t \in (0, T)$, the time slice $s \mapsto w(x, s)$ is
two-sided differentiable at $t$ with derivative equal to `derivWithin ... (Set.Icc 0 T) t`. -/
theorem hasDerivAt_time_of_contDiffOn_one_slab {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hw : ContDiffOn ℝ 1 (Function.uncurry w) (slab T)) {x t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ w x s) (derivWithin (fun s ↦ w x s) (Set.Icc 0 T) t) t := by
  have hT : 0 < T := ht.1.trans ht.2
  exact (hasDerivWithinAt_time_of_contDiffOn_one_slab hT hw (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- For $w \in C^1(\mathrm{slab}\ T)$ ($T > 0$), the spatial partial derivative
$(x, t) \mapsto \partial_x w(x, t)$ is jointly continuous on `slab T`. -/
theorem continuousOn_deriv_space_of_contDiffOn_one_slab {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hw : ContDiffOn ℝ 1 (Function.uncurry w) (slab T)) :
    ContinuousOn (Function.uncurry fun x t ↦ deriv (fun y ↦ w y t) x) (slab T) := by
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderivWithin ℝ (Function.uncurry w) (slab T) p (1, 0)) (slab T) :=
    (continuousOn_fderivWithin_of_contDiffOn_one hT hw).clm_apply continuousOn_const
  refine hcont.congr fun p hp ↦ ?_
  exact (fderivWithin_slab_apply_one_zero hw (mem_slab.mp hp)).symm

/-- For $w \in C^1(\mathrm{slab}\ T)$ ($T > 0$), the relative temporal partial derivative
$(x, t) \mapsto \partial_t^{[0, T]} w(x, t)$ is jointly continuous on `slab T`. -/
theorem continuousOn_derivWithin_time_of_contDiffOn_one_slab {w : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hw : ContDiffOn ℝ 1 (Function.uncurry w) (slab T)) :
    ContinuousOn (Function.uncurry fun x t ↦ derivWithin (fun s ↦ w x s) (Set.Icc 0 T) t)
      (slab T) := by
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ fderivWithin ℝ (Function.uncurry w) (slab T) p (0, 1)) (slab T) :=
    (continuousOn_fderivWithin_of_contDiffOn_one hT hw).clm_apply continuousOn_const
  refine hcont.congr fun p hp ↦ ?_
  exact (fderivWithin_slab_apply_zero_one hT hw (mem_slab.mp hp)).symm

/-- Converse $C^1$ slab regularity criterion: if $T > 0$ and $w$ admits jointly continuous partial
derivatives $w_x, w_t$ on `slab T` (with $w_t$ relative to $[0, T]$), then
`ContDiffOn ℝ 1 (uncurry w) (slab T)`. -/
theorem contDiffOn_one_slab_of_partials {w wx wt : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hwx : ContinuousOn (Function.uncurry wx) (slab T))
    (hwt : ContinuousOn (Function.uncurry wt) (slab T))
    (hdx : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y ↦ w y t) (wx x t) x)
    (hdt : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ w x s) (wt x t) (Set.Icc 0 T) t) :
    ContDiffOn ℝ 1 (Function.uncurry w) (slab T) := by
  let D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    wx p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + wt p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hD_cont : ContinuousOn D (slab T) :=
    (hwx.smul continuousOn_const).add (hwt.smul continuousOn_const)
  have hhas : ∀ p ∈ slab T, HasFDerivWithinAt (Function.uncurry w) (D p) (slab T) p := by
    intro p hp
    rcases p with ⟨x₀, t₀⟩
    have ht₀ : t₀ ∈ Set.Icc 0 T := mem_slab.mp hp
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hε' : 0 < ε / 2 := half_pos hε
    obtain ⟨δ₁, hδ₁, hwx_ball⟩ :=
      Metric.continuousWithinAt_iff.mp (hwx (x₀, t₀) hp) (ε / 2) hε'
    obtain ⟨δ₂, hδ₂, hwt_ball⟩ :=
      Metric.continuousWithinAt_iff.mp (hwt (x₀, t₀) hp) (ε / 2) hε'
    set δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (x₀, t₀) hδ),
      self_mem_nhdsWithin] with q hq_ball hq_slab
    rcases q with ⟨x, t⟩
    have ht : t ∈ Set.Icc 0 T := mem_slab.mp hq_slab
    have hdist_x : |x - x₀| < δ := by
      have := Metric.mem_ball.mp hq_ball
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at this
      exact lt_of_le_of_lt (le_max_left _ _) this
    have hdist_t : |t - t₀| < δ := by
      have := Metric.mem_ball.mp hq_ball
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at this
      exact lt_of_le_of_lt (le_max_right _ _) this
    have hseg1 : |w x t₀ - w x₀ t₀ - (x - x₀) * wx x₀ t₀| ≤ (ε / 2) * |x - x₀| := by
      let φ : ℝ → ℝ := fun y ↦ w y t₀ - (y - x₀) * wx x₀ t₀
      have hφ_deriv : ∀ y ∈ uIcc x₀ x, HasDerivWithinAt φ (wx y t₀ - wx x₀ t₀) (uIcc x₀ x) y :=
        fun y _ ↦ ((hdx y t₀ ht₀).hasDerivWithinAt (s := uIcc x₀ x)).sub (by
          simpa using ((hasDerivWithinAt_id y (uIcc x₀ x)).sub_const x₀).mul_const (wx x₀ t₀))
      have hφ_bound : ∀ y ∈ uIcc x₀ x, ‖wx y t₀ - wx x₀ t₀‖ ≤ ε / 2 := fun y hy ↦ by
        have hy_dist : dist (y, t₀) (x₀, t₀) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
          exact (abs_sub_left_of_mem_uIcc hy).trans_lt (hdist_x.trans_le (min_le_left _ _))
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hwx_ball (mem_slab.mpr ht₀) hy_dist).le
      have hmvt := (convex_uIcc x₀ x).norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv
        hφ_bound left_mem_uIcc right_mem_uIcc
      have hφ_eq : φ x - φ x₀ = w x t₀ - w x₀ t₀ - (x - x₀) * wx x₀ t₀ := by simp [φ]; ring
      rwa [hφ_eq, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hseg2 : |w x t - w x t₀ - (t - t₀) * wt x₀ t₀| ≤ (ε / 2) * |t - t₀| := by
      let ψ : ℝ → ℝ := fun s ↦ w x s - (s - t₀) * wt x₀ t₀
      have hJ_sub : uIcc t₀ t ⊆ Set.Icc 0 T := uIcc_subset_Icc ht₀ ht
      have hψ_deriv : ∀ s ∈ uIcc t₀ t, HasDerivWithinAt ψ (wt x s - wt x₀ t₀) (uIcc t₀ t) s :=
        fun s hs ↦ ((hdt x s (hJ_sub hs)).mono hJ_sub).sub (by
          simpa using ((hasDerivWithinAt_id s (uIcc t₀ t)).sub_const t₀).mul_const (wt x₀ t₀))
      have hψ_bound : ∀ s ∈ uIcc t₀ t, ‖wt x s - wt x₀ t₀‖ ≤ ε / 2 := fun s hs ↦ by
        have hs_dist : dist (x, s) (x₀, t₀) < δ₂ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt (hdist_x.trans_le (min_le_right _ _))
            ((abs_sub_left_of_mem_uIcc hs).trans_lt (hdist_t.trans_le (min_le_right _ _)))
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hwt_ball (mem_slab.mpr (hJ_sub hs)) hs_dist).le
      have hmvt := (convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le hψ_deriv
        hψ_bound left_mem_uIcc right_mem_uIcc
      have hψ_eq : ψ t - ψ t₀ = w x t - w x t₀ - (t - t₀) * wt x₀ t₀ := by simp [ψ]; ring
      rwa [hψ_eq, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hD_eval : D (x₀, t₀) ((x, t) - (x₀, t₀)) =
        (x - x₀) * wx x₀ t₀ + (t - t₀) * wt x₀ t₀ := by
      simp [D, smul_eq_mul, mul_comm]
    have hnorm_q : ‖(x, t) - (x₀, t₀)‖ = max |x - x₀| |t - t₀| := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; rfl
    have hx_le : |x - x₀| ≤ ‖(x, t) - (x₀, t₀)‖ := hnorm_q ▸ le_max_left _ _
    have ht_le : |t - t₀| ≤ ‖(x, t) - (x₀, t₀)‖ := hnorm_q ▸ le_max_right _ _
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hD_eval, Real.norm_eq_abs]
    have htri : |w x t - w x₀ t₀ - ((x - x₀) * wx x₀ t₀ + (t - t₀) * wt x₀ t₀)| ≤
        |w x t - w x t₀ - (t - t₀) * wt x₀ t₀| + |w x t₀ - w x₀ t₀ - (x - x₀) * wx x₀ t₀| := by
      have heq : w x t - w x₀ t₀ - ((x - x₀) * wx x₀ t₀ + (t - t₀) * wt x₀ t₀) =
          (w x t - w x t₀ - (t - t₀) * wt x₀ t₀) +
            (w x t₀ - w x₀ t₀ - (x - x₀) * wx x₀ t₀) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith [mul_le_mul_of_nonneg_left hx_le hε'.le, mul_le_mul_of_nonneg_left ht_le hε'.le]
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_slab hT)]
  refine ⟨fun p hp ↦ (hhas p hp).differentiableWithinAt, by simp, contDiffOn_zero.mpr ?_⟩
  exact hD_cont.congr fun p hp ↦ (hhas p hp).fderivWithin (uniqueDiffOn_slab hT p hp)

/-- Bidirectional characterization of $C^1(\mathrm{slab}\ T)$ ($T > 0$): `w` belongs to $C^1$ on
`slab T` if and only if its spatial and relative temporal partial derivatives exist pointwise and
are jointly continuous on `slab T`. -/
theorem contDiffOn_one_slab_iff_partials {w : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T) :
    ContDiffOn ℝ 1 (Function.uncurry w) (slab T) ↔
      ContinuousOn (Function.uncurry fun x t ↦ deriv (fun y ↦ w y t) x) (slab T) ∧
        ContinuousOn (Function.uncurry fun x t ↦ derivWithin (fun s ↦ w x s) (Set.Icc 0 T) t)
          (slab T) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y ↦ w y t) (deriv (fun y ↦ w y t) x) x) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun s ↦ w x s) (derivWithin (fun s ↦ w x s) (Set.Icc 0 T) t)
            (Set.Icc 0 T) t) :=
  ⟨fun hw ↦ ⟨continuousOn_deriv_space_of_contDiffOn_one_slab hT hw,
    continuousOn_derivWithin_time_of_contDiffOn_one_slab hT hw,
    fun _ _ ht ↦ hasDerivAt_space_of_contDiffOn_one_slab hw ht,
    fun _ _ ht ↦ hasDerivWithinAt_time_of_contDiffOn_one_slab hT hw ht⟩,
   fun ⟨hwx, hwt, hdx, hdt⟩ ↦ contDiffOn_one_slab_of_partials hT hwx hwt hdx hdt⟩

/-- $C^2$ slab builder: if $T > 0$ and the spatial and relative temporal partial derivatives $u_x$,
$u_t$ of $u$ belong to $C^1(\mathrm{slab}\ T)$, then `ContDiffOn ℝ 2 (uncurry u) (slab T)`. -/
theorem contDiffOn_two_slab_of_c1_partials {u ux ut : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hux : ContDiffOn ℝ 1 (Function.uncurry ux) (slab T))
    (hut : ContDiffOn ℝ 1 (Function.uncurry ut) (slab T))
    (hdx : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun y ↦ u y t) (ux x t) x)
    (hdt : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Set.Icc 0 T) t) :
    ContDiffOn ℝ 2 (Function.uncurry u) (slab T) := by
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (slab T) :=
    contDiffOn_one_slab_of_partials hT hux.continuousOn hut.continuousOn hdx hdt
  let D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    ux p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + ut p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hD_c1 : ContDiffOn ℝ 1 D (slab T) :=
    (hux.smul contDiffOn_const).add (hut.smul contDiffOn_const)
  have hD_eq : EqOn (fderivWithin ℝ (Function.uncurry u) (slab T)) D (slab T) := by
    intro p hp
    rcases p with ⟨x, t⟩
    have ht : t ∈ Set.Icc 0 T := mem_slab.mp hp
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, fderivWithin_slab_apply_one_zero hu1 ht,
      fderivWithin_slab_apply_zero_one hT hu1 ht, (hdx x t ht).deriv,
      (hdt x t ht).derivWithin (uniqueDiffOn_Icc hT t ht)]
    simp [D, smul_eq_mul, mul_comm]
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
    contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_slab hT)]
  exact ⟨hu1.differentiableOn one_ne_zero, by simp, hD_c1.congr hD_eq⟩

/-- For $u \in C^2(\mathrm{slab}\ T)$ ($T > 0$), its spatial partial derivative
$(x, t) \mapsto \partial_x u(x, t)$ belongs to $C^1(\mathrm{slab}\ T)$. -/
theorem contDiffOn_one_deriv_space_of_contDiffOn_two_slab {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu : ContDiffOn ℝ 2 (Function.uncurry u) (slab T)) :
    ContDiffOn ℝ 1 (Function.uncurry fun x t ↦ deriv (fun y ↦ u y t) x) (slab T) := by
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (slab T) := hu.of_le (by norm_num)
  have hf1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
      fderivWithin ℝ (Function.uncurry u) (slab T) p (1, 0)) (slab T) :=
    (hu.fderivWithin (uniqueDiffOn_slab hT) (m := 1) le_rfl).clm_apply contDiffOn_const
  exact hf1.congr fun p hp ↦ (fderivWithin_slab_apply_one_zero hu1 (mem_slab.mp hp)).symm

/-- For $u \in C^2(\mathrm{slab}\ T)$ ($T > 0$), its relative temporal partial derivative
$(x, t) \mapsto \partial_t^{[0, T]} u(x, t)$ belongs to $C^1(\mathrm{slab}\ T)$. -/
theorem contDiffOn_one_derivWithin_time_of_contDiffOn_two_slab {u : ℝ → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu : ContDiffOn ℝ 2 (Function.uncurry u) (slab T)) :
    ContDiffOn ℝ 1 (Function.uncurry fun x t ↦ derivWithin (fun s ↦ u x s) (Set.Icc 0 T) t)
      (slab T) := by
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (slab T) := hu.of_le (by norm_num)
  have hf1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
      fderivWithin ℝ (Function.uncurry u) (slab T) p (0, 1)) (slab T) :=
    (hu.fderivWithin (uniqueDiffOn_slab hT) (m := 1) le_rfl).clm_apply contDiffOn_const
  exact hf1.congr fun p hp ↦ (fderivWithin_slab_apply_zero_one hT hu1 (mem_slab.mp hp)).symm

/-- **Schwarz symmetry of mixed partials on `slab T`** ($T > 0$), up to the boundary
$t \in \{0, T\}$: for $u \in C^2(\mathrm{slab}\ T)$ and $(x, t) \in \mathrm{slab}\ T$,
$\partial_x \partial_t^{[0, T]} u(x, t) = \partial_t^{[0, T]} \partial_x u(x, t)$. -/
theorem deriv_derivWithin_slab_comm {u : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (slab T)) {x t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    deriv (fun y ↦ derivWithin (fun s ↦ u y s) (Set.Icc 0 T) t) x =
      derivWithin (fun s ↦ deriv (fun y ↦ u y s) x) (Set.Icc 0 T) t := by
  have hux := contDiffOn_one_deriv_space_of_contDiffOn_two_slab hT hu
  have hut := contDiffOn_one_derivWithin_time_of_contDiffOn_two_slab hT hu
  have hcont_lhs := continuousOn_deriv_space_of_contDiffOn_one_slab hT hut
  have hcont_rhs := continuousOn_derivWithin_time_of_contDiffOn_one_slab hT hux
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) T) := isOpen_univ.prod isOpen_Ioo
  have heq_open : Set.EqOn
      (Function.uncurry fun y s ↦ deriv (fun z ↦ derivWithin (fun r ↦ u z r) (Set.Icc 0 T) s) y)
      (Function.uncurry fun y s ↦ derivWithin (fun r ↦ deriv (fun z ↦ u z r) y) (Set.Icc 0 T) s)
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) T) := by
    rintro ⟨y, s⟩ ⟨_, hs⟩
    have hu_at : ContDiffAt ℝ 2 (Function.uncurry u) (y, s) :=
      (hu.mono (Set.prod_mono_right Ioo_subset_Icc_self)).contDiffAt
        (hopen.mem_nhds ⟨Set.mem_univ y, hs⟩)
    have hD_at : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (y, s) :=
      (hu_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hsymm := hu_at.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
    obtain ⟨v, hv, hvu⟩ := (hu_at.of_le one_le_two).contDiffOn le_rfl (by simp)
    have hv_diff : ∀ᶠ p in 𝓝 (y, s), DifferentiableAt ℝ (Function.uncurry u) p :=
      (hvu.differentiableOn one_ne_zero).eventually_differentiableAt hv
    have hd_t : (fun z ↦ derivWithin (fun r ↦ u z r) (Set.Icc 0 T) s) =ᶠ[𝓝 y]
        fun z ↦ fderiv ℝ (Function.uncurry u) (z, s) (0, 1) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hv_diff]
        with z hz
      exact ((TauCeti.hasDerivAt_slice_right hz).hasDerivWithinAt (s := Set.Icc 0 T)).derivWithin
        (uniqueDiffOn_Icc hT s (Ioo_subset_Icc_self hs))
    have hd_x : (fun r ↦ deriv (fun z ↦ u z r) y) =ᶠ[𝓝 s]
        fun r ↦ fderiv ℝ (Function.uncurry u) (y, r) (1, 0) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hv_diff]
        with r hr
      exact (TauCeti.hasDerivAt_slice_left hr).deriv
    have hL := (TauCeti.hasDerivAt_fderiv_apply_fst hD_at (0, 1)).deriv
    have hR := (TauCeti.hasDerivAt_fderiv_apply_snd hD_at (1, 0)).deriv
    have hd_t' : deriv (fun z ↦ derivWithin (fun r ↦ u z r) (Set.Icc 0 T) s) y =
        fderiv ℝ (fderiv ℝ (Function.uncurry u)) (y, s) (1, 0) (0, 1) := by
      rw [hd_t.deriv_eq, hL]
    have hd_x' : derivWithin (fun r ↦ deriv (fun z ↦ u z r) y) (Set.Icc 0 T) s =
        fderiv ℝ (fderiv ℝ (Function.uncurry u)) (y, s) (0, 1) (1, 0) := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2), hd_x.deriv_eq, hR]
    simp only [Function.uncurry_apply_pair] at *
    rw [hd_t', hd_x', hsymm]
  exact heq_open.of_subset_closure hcont_lhs hcont_rhs
    (Set.prod_mono_right Ioo_subset_Icc_self) (closure_univ_prod_Ioo_eq_slab hT).ge
    (mem_slab (T := T) (p := (x, t)) |>.mpr ht)

/-- Extension of the classical PDE $u_{tt} - u_{xx} = |u_x|^p$ from $(0, T)$ to the closed
interval $[0, T]$ using `derivWithin ... (Set.Icc 0 T)` for the second time derivative
($0 \le p$, $T > 0$). -/
theorem IsClassicalSolution.pde_eq_Icc {f g : ℝ → ℝ} {p ε T : ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 0 ≤ p) (hT : 0 < T) (hu : IsClassicalSolution f g p ε T u) {x t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    derivWithin (fun s ↦ derivWithin (fun r ↦ u x r) (Set.Icc 0 T) s) (Set.Icc 0 T) t -
        deriv (deriv (fun y ↦ u y t)) x =
      |deriv (fun y ↦ u y t) x| ^ p := by
  have hu2 := hu.contDiffOn
  have hut1 := contDiffOn_one_derivWithin_time_of_contDiffOn_two_slab hT hu2
  have hux1 := contDiffOn_one_deriv_space_of_contDiffOn_two_slab hT hu2
  have hcont_lhs : ContinuousOn
      (Function.uncurry fun y s ↦
        derivWithin (fun r ↦ derivWithin (fun q ↦ u y q) (Set.Icc 0 T) r) (Set.Icc 0 T) s -
          deriv (deriv (fun z ↦ u z s)) y) (slab T) :=
    (continuousOn_derivWithin_time_of_contDiffOn_one_slab hT hut1).sub
      (continuousOn_deriv_space_of_contDiffOn_one_slab hT hux1)
  have hcont_rhs : ContinuousOn
      (Function.uncurry fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p) (slab T) :=
    (Real.continuous_rpow_const hp).comp_continuousOn
      (continuous_abs.comp_continuousOn hux1.continuousOn)
  have heq_open : Set.EqOn
      (Function.uncurry fun y s ↦
        derivWithin (fun r ↦ derivWithin (fun q ↦ u y q) (Set.Icc 0 T) r) (Set.Icc 0 T) s -
          deriv (deriv (fun z ↦ u z s)) y)
      (Function.uncurry fun y s ↦ |deriv (fun z ↦ u z s) y| ^ p)
      (Set.univ ×ˢ Set.Ioo 0 T) := by
    rintro ⟨y, s⟩ ⟨_, hs⟩
    simp only [Function.uncurry_apply_pair]
    have hev : (fun r ↦ derivWithin (fun q ↦ u y q) (Set.Icc 0 T) r) =ᶠ[𝓝 s]
        fun r ↦ deriv (fun q ↦ u y q) r := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2), hev.deriv_eq]
    exact hu.pde_eq hs
  exact heq_open.of_subset_closure hcont_lhs hcont_rhs
    (Set.prod_mono_right Ioo_subset_Icc_self) (closure_univ_prod_Ioo_eq_slab hT).ge
    (mem_slab (T := T) (p := (x, t)) |>.mpr ht)

end SlabCalculus

end Papers.arxiv_2306_07070
