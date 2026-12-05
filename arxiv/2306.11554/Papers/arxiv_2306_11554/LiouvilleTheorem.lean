module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingwei Ma, Yahong Guo, Zhenqiu Zhang,
   "Radial symmetry and Liouville theorem for master equations", arXiv:2306.11554,
   https://arxiv.org/abs/2306.11554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11554.UnboundedMaxPrinciple
public import Papers.arxiv_2306_11554.RegularityIntegrals
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Papers.arxiv_2306_11554.MarchaudFourier

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Liouville Theorem in the Whole Space (Theorem 1.4)

Formalizes Section 4.2 (`\label{4.2}`, Theorem 1.4 `\label{Liouville}`) of Lingwei Ma, Yahong Guo,
and Zhenqiu Zhang, *Radial symmetry and Liouville theorem for master equations*
(`arXiv:2306.11554`):

## Main declarations

- `Papers.arxiv_2306_11554.holderOn_compact_of_isParabolicHolderLoc`: extraction of uniform
  temporal Hölder continuity on compact subsets from local parabolic Hölder regularity.
- `Papers.arxiv_2306_11554.liouville_depends_only_on_time`: symmetry across all hyperplanes via
  `maxPrincipleUnbounded`, showing any bounded solution of $(\partial_t - \Delta)^s u = 0$ on
  $\mathbb{R}^n \times \mathbb{R}$ depends only on $t$.
- `Papers.arxiv_2306_11554.liouville_marchaudLeftDeriv_zero`: constancy of any bounded locally
  Hölder solution of $D_{\mathrm{left}}^s g(t) = 0$ on $\mathbb{R}$ via Schwartz-space Fourier
  analysis.
- `Papers.arxiv_2306_11554.liouville_wholeSpace`: Theorem 1.4, proving
  every bounded solution $u \in C^{2s+\epsilon, s+\epsilon}_{x,t,\mathrm{loc}}(\mathbb{R}^n
  \times \mathbb{R})$ of $(\partial_t - \Delta)^s u = 0$ on $\mathbb{R}^n \times \mathbb{R}$
  is constant.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real Filter Topology
open scoped FourierTransform SchwartzMap

/-! ### Joint Continuity and Parabolic Hölder Helpers on $\mathbb{R}^n \times \mathbb{R}$ -/

private lemma continuous_of_isParabolicHolderLoc_univ {n : ℕ} {α : ℝ} (hα : 0 < α)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_loc : IsParabolicHolderLoc n α Set.univ Set.univ u) :
    Continuous (Function.uncurry u) := by
  rw [continuous_iff_continuousAt]; intro ⟨x₀, t₀⟩
  have hcont := continuousOn_closedBall_Icc_of_isParabolicHolder (Nat.floor α) hα rfl
    zero_lt_one zero_lt_one (hu_loc.1 (Metric.closedBall x₀ 1) (isCompact_closedBall x₀ 1)
      (subset_univ _) (Set.Icc (t₀ - 1) (t₀ + 1)) isCompact_Icc (subset_univ _))
  exact hcont.continuousAt (Filter.mem_of_superset ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
      ⟨Metric.mem_ball_self zero_lt_one, ⟨by linarith, by linarith⟩⟩)
    (Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self))

private lemma floor_sub_one_lt {α : ℝ} {k : ℕ} (hα : ¬ α ≤ 1) (hk : Nat.floor α = k) :
    Nat.floor (α - 1) < k := by
  rw [Nat.floor_sub_one α, ← hk]
  have hle : 1 ≤ Nat.floor α := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ α))
  omega

private lemma isParabolicHolder_mono_set {n : ℕ} {α : ℝ}
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))} (hU : U₁ ⊆ U₂)
    {I₁ I₂ : Set ℝ} (hI : I₁ ⊆ I₂)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hu : IsParabolicHolder n α U₂ I₂ u) :
    IsParabolicHolder n α U₁ I₁ u := by
  induction h_ind : Nat.floor α using Nat.strong_induction_on generalizing α u with
  | ind k ih =>
    rw [IsParabolicHolder_def] at hu ⊢
    split_ifs at hu ⊢ with hα1 hα2
    · obtain ⟨C, hC0, hC⟩ := hu
      exact ⟨C, hC0, fun x hx t ht y hy τ hτ ↦ hC x (hU hx) t (hI ht) y (hU hy) τ (hI hτ)⟩
    · obtain ⟨C, hC0, ht_b, hdx, hdt_x, hdt_t⟩ := hu
      exact ⟨C, hC0, fun x hx t ht τ hτ ↦ ht_b x (hU hx) t (hI ht) τ (hI hτ),
        fun t ht x hx ↦ hdx t (hI ht) x (hU hx),
        fun x hx y hy t ht ↦ hdt_x x (hU hx) y (hU hy) t (hI ht),
        fun x hx t ht τ hτ ↦ hdt_t x (hU hx) t (hI ht) τ (hI hτ)⟩
    · obtain ⟨hdt, hdx, hddx, hih_t, hih_x⟩ := hu
      have hk_sub := floor_sub_one_lt hα2 h_ind
      exact ⟨fun x hx t ht ↦ hdt x (hU hx) t (hI ht), fun t ht x hx ↦ hdx t (hI ht) x (hU hx),
        fun t ht v x hx ↦ hddx t (hI ht) v x (hU hx), ih _ hk_sub hih_t rfl,
        fun v₁ v₂ ↦ ih _ hk_sub (hih_x v₁ v₂) rfl⟩

private lemma isParabolicHolder_congr_open {n : ℕ} {α : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {I : Set ℝ} (hI : IsOpen I)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hu : IsParabolicHolder n α U I u)
    (heq : ∀ x ∈ U, ∀ t ∈ I, u x t = v x t) :
    IsParabolicHolder n α U I v := by
  induction h_ind : Nat.floor α using Nat.strong_induction_on generalizing α u v with
  | ind k ih =>
    rw [IsParabolicHolder_def] at hu ⊢
    have hcx : ∀ t ∈ I, ∀ x ∈ U, (fun z ↦ u z t) =ᶠ[nhds x] (fun z ↦ v z t) := fun t ht x hx ↦
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun z hz ↦ heq z hz t ht
    split_ifs at hu ⊢ with hα1 hα2
    · obtain ⟨C, hC0, hC⟩ := hu
      exact ⟨C, hC0, fun x hx t ht y hy τ hτ ↦ by
        rw [← heq x hx t ht, ← heq y hy τ hτ]; exact hC x hx t ht y hy τ hτ⟩
    · obtain ⟨C, hC0, ht_b, hdx, hdt_x, hdt_t⟩ := hu
      refine ⟨C, hC0,
        fun x hx t ht τ hτ ↦ by rw [← heq x hx t ht, ← heq x hx τ hτ]; exact ht_b x hx t ht τ hτ,
        fun t ht x hx ↦ (hdx t ht x hx).congr_of_eventuallyEq (hcx t ht x hx).symm,
        fun x hx y hy t ht ↦ by
          rw [← (hcx t ht x hx).fderiv_eq, ← (hcx t ht y hy).fderiv_eq]; exact hdt_x x hx y hy t ht,
        fun x hx t ht τ hτ ↦ by
          rw [← (hcx t ht x hx).fderiv_eq, ← (hcx τ hτ x hx).fderiv_eq]; exact hdt_t x hx t ht τ hτ⟩
    · obtain ⟨hdt, hdx, hddx, hih_t, hih_x⟩ := hu
      have hk_sub := floor_sub_one_lt hα2 h_ind
      have hct : ∀ x ∈ U, ∀ t ∈ I, (fun τ ↦ u x τ) =ᶠ[nhds t] (fun τ ↦ v x τ) := fun x hx t ht ↦
        Filter.eventuallyEq_of_mem (hI.mem_nhds ht) fun τ hτ ↦ heq x hx τ hτ
      have hcdf : ∀ t ∈ I, ∀ v₁, ∀ x ∈ U, (fun z ↦ fderiv ℝ (fun w ↦ u w t) z v₁) =ᶠ[nhds x]
          (fun z ↦ fderiv ℝ (fun w ↦ v w t) z v₁) := fun t ht v₁ x hx ↦ by
        filter_upwards [hU.mem_nhds hx] with z hz; rw [(hcx t ht z hz).fderiv_eq]
      refine ⟨fun x hx t ht ↦ (hdt x hx t ht).congr_of_eventuallyEq (hct x hx t ht).symm,
        fun t ht x hx ↦ (hdx t ht x hx).congr_of_eventuallyEq (hcx t ht x hx).symm,
        fun t ht v₁ x hx ↦ (hddx t ht v₁ x hx).congr_of_eventuallyEq (hcdf t ht v₁ x hx).symm,
        ih _ hk_sub hih_t (fun x hx t ht ↦ (hct x hx t ht).deriv_eq) rfl,
        fun v₁ v₂ ↦ ih _ hk_sub (hih_x v₁ v₂)
          (fun x hx t ht ↦ congrArg (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ f v₂)
            (hcdf t ht v₁ x hx).fderiv_eq) rfl⟩

private lemma isParabolicHolder_sub_open {n : ℕ} {α : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {I : Set ℝ} (hI : IsOpen I)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h₁ : IsParabolicHolder n α U I u₁) (h₂ : IsParabolicHolder n α U I u₂) :
    IsParabolicHolder n α U I (fun x t ↦ u₁ x t - u₂ x t) := by
  induction h_ind : Nat.floor α using Nat.strong_induction_on generalizing α u₁ u₂ with
  | ind k ih =>
    rw [IsParabolicHolder_def] at h₁ h₂ ⊢
    split_ifs at h₁ h₂ ⊢ with hα1 hα2
    · obtain ⟨C₁, hC₁, hA⟩ := h₁; obtain ⟨C₂, hC₂, hB⟩ := h₂
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x hx t ht y hy τ hτ ↦ ?_⟩
      rw [show (u₁ x t - u₂ x t) - (u₁ y τ - u₂ y τ) =
        (u₁ x t - u₁ y τ) - (u₂ x t - u₂ y τ) by ring, add_mul]
      exact (abs_sub _ _).trans (add_le_add (hA x hx t ht y hy τ hτ) (hB x hx t ht y hy τ hτ))
    · obtain ⟨C₁, hC₁, ht₁, hdx₁, hdt_x₁, hdt_t₁⟩ := h₁
      obtain ⟨C₂, hC₂, ht₂, hdx₂, hdt_x₂, hdt_t₂⟩ := h₂
      have hfd_sub : ∀ t ∈ I, ∀ x ∈ U, fderiv ℝ (fun z ↦ u₁ z t - u₂ z t) x =
          fderiv ℝ (fun z ↦ u₁ z t) x - fderiv ℝ (fun z ↦ u₂ z t) x := fun t ht x hx ↦
        fderiv_sub (hdx₁ t ht x hx) (hdx₂ t ht x hx)
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x hx t ht τ hτ ↦ ?_,
        fun t ht x hx ↦ (hdx₁ t ht x hx).sub (hdx₂ t ht x hx),
        fun x hx y hy t ht ↦ ?_, fun x hx t ht τ hτ ↦ ?_⟩
      · rw [show (u₁ x t - u₂ x t) - (u₁ x τ - u₂ x τ) =
          (u₁ x t - u₁ x τ) - (u₂ x t - u₂ x τ) by ring, add_mul]
        exact (abs_sub _ _).trans (add_le_add (ht₁ x hx t ht τ hτ) (ht₂ x hx t ht τ hτ))
      · rw [hfd_sub t ht x hx, hfd_sub t ht y hy, sub_sub_sub_comm, add_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hdt_x₁ x hx y hy t ht) (hdt_x₂ x hx y hy t ht))
      · rw [hfd_sub t ht x hx, hfd_sub τ hτ x hx, sub_sub_sub_comm, add_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hdt_t₁ x hx t ht τ hτ) (hdt_t₂ x hx t ht τ hτ))
    · obtain ⟨hdt₁, hdx₁, hddx₁, hih_t₁, hih_x₁⟩ := h₁
      obtain ⟨hdt₂, hdx₂, hddx₂, hih_t₂, hih_x₂⟩ := h₂
      have hk_sub := floor_sub_one_lt hα2 h_ind
      have hcdx : ∀ t ∈ I, ∀ v, ∀ x ∈ U,
          (fun z ↦ fderiv ℝ (fun w ↦ u₁ w t - u₂ w t) z v) =ᶠ[nhds x]
            fun z ↦ fderiv ℝ (fun w ↦ u₁ w t) z v - fderiv ℝ (fun w ↦ u₂ w t) z v := by
        intro t ht v x hx; filter_upwards [hU.mem_nhds hx] with z hz
        change fderiv ℝ ((fun w ↦ u₁ w t) - (fun w ↦ u₂ w t)) z v = _
        rw [fderiv_sub (hdx₁ t ht z hz) (hdx₂ t ht z hz), sub_apply]
      refine ⟨fun x hx t ht ↦ (hdt₁ x hx t ht).sub (hdt₂ x hx t ht),
        fun t ht x hx ↦ (hdx₁ t ht x hx).sub (hdx₂ t ht x hx),
        fun t ht v x hx ↦ ((hddx₁ t ht v x hx).sub (hddx₂ t ht v x hx)).congr_of_eventuallyEq
          (hcdx t ht v x hx),
        isParabolicHolder_congr_open hU hI (ih _ hk_sub hih_t₁ hih_t₂ rfl)
          (fun x hx t ht ↦ (deriv_sub (hdt₁ x hx t ht) (hdt₂ x hx t ht)).symm),
        fun v₁ v₂ ↦ isParabolicHolder_congr_open hU hI
          (ih _ hk_sub (hih_x₁ v₁ v₂) (hih_x₂ v₁ v₂) rfl) fun x hx t ht ↦ by
            rw [(hcdx t ht v₁ x hx).fderiv_eq]
            change (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u₁ w t) z v₁) x) v₂ -
              (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u₂ w t) z v₁) x) v₂ =
              (fderiv ℝ ((fun z ↦ fderiv ℝ (fun w ↦ u₁ w t) z v₁) -
                (fun z ↦ fderiv ℝ (fun w ↦ u₂ w t) z v₁)) x) v₂
            rw [fderiv_sub (hddx₁ t ht v₁ x hx) (hddx₂ t ht v₁ x hx), sub_apply]⟩

private lemma isParabolicHolder_reflectedFn {n : ℕ} {α : ℝ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {I : Set ℝ} (hI : IsOpen I)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsParabolicHolder n α (reflectAcross ν lam '' U) I u) :
    IsParabolicHolder n α U I (reflectedFn ν lam u) := by
  let R := reflectAcross ν lam
  let R_lin : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.id ℝ _ - (2 : ℝ) • ((innerSL ℝ ν).smulRight ν)
  have hR_eq : ∀ x, R x = R_lin x + (2 * lam) • ν := fun x ↦ by
    simp only [R, R_lin, reflectAcross_def, sub_apply, ContinuousLinearMap.id_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [real_inner_comm x ν]; module
  have hR_fd : ∀ x, HasFDerivAt R R_lin x := fun x ↦ by
    rw [show R = fun z ↦ R_lin z + (2 * lam) • ν from funext hR_eq]
    exact R_lin.hasFDerivAt.add_const _
  have h_iso : ∀ x y, ‖R x - R y‖ = ‖x - y‖ := fun x y ↦ by
    simpa [dist_eq_norm, R] using (isometry_reflectAcross hν lam).dist_eq x y
  have hR_op : ‖R_lin‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    have h1 : R v - R 0 = R_lin v := by rw [hR_eq v, hR_eq 0, map_zero, zero_add]; abel
    rw [← h1, h_iso v 0, sub_zero, one_mul]
  induction h_ind : Nat.floor α using Nat.strong_induction_on generalizing α u with
  | ind k ih =>
    rw [IsParabolicHolder_def] at hu ⊢
    split_ifs at hu ⊢ with hα1 hα2
    · obtain ⟨C, hC0, hC⟩ := hu
      refine ⟨C, hC0, fun x hx t ht y hy τ hτ ↦ ?_⟩
      simpa only [reflectedFn_def, h_iso] using hC (R x) ⟨x, hx, rfl⟩ t ht (R y) ⟨y, hy, rfl⟩ τ hτ
    · obtain ⟨C, hC0, ht_b, hdx, hdt_x, hdt_t⟩ := hu
      have hf_eq : ∀ t ∈ I, ∀ x ∈ U,
          fderiv ℝ (fun z ↦ u (R z) t) x = (fderiv ℝ (fun w ↦ u w t) (R x)).comp R_lin :=
        fun t ht x hx ↦ ((hdx t ht (R x) ⟨x, hx, rfl⟩).hasFDerivAt.comp x (hR_fd x)).fderiv
      refine ⟨C, hC0, fun x hx t ht τ hτ ↦ ht_b (R x) ⟨x, hx, rfl⟩ t ht τ hτ,
        fun t ht x hx ↦ (hdx t ht (R x) ⟨x, hx, rfl⟩).comp x (hR_fd x).differentiableAt, ?_, ?_⟩
      · intro x hx y hy t ht; simp only [reflectedFn_def]
        rw [hf_eq t ht x hx, hf_eq t ht y hy, ← ContinuousLinearMap.sub_comp, ← h_iso x y]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul (hdt_x (R x) ⟨x, hx, rfl⟩ (R y) ⟨y, hy, rfl⟩ t ht) hR_op
            (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
      · intro x hx t ht τ hτ; simp only [reflectedFn_def]
        rw [hf_eq t ht x hx, hf_eq τ hτ x hx, ← ContinuousLinearMap.sub_comp]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul (hdt_t (R x) ⟨x, hx, rfl⟩ t ht τ hτ) hR_op
            (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    · obtain ⟨hdt, hdx, hddx, hih_t, hih_x⟩ := hu
      have hk_sub := floor_sub_one_lt hα2 h_ind
      have hcdf : ∀ t ∈ I, ∀ v₁, ∀ x ∈ U,
          (fun z ↦ fderiv ℝ (fun w ↦ u (R w) t) z v₁) =ᶠ[nhds x]
            fun z ↦ fderiv ℝ (fun w ↦ u w t) (R z) (R_lin v₁) := fun t ht v₁ x hx ↦ by
        filter_upwards [hU.mem_nhds hx] with z hz
        change fderiv ℝ ((fun w ↦ u w t) ∘ R) z v₁ = _
        rw [((hdx t ht (R z) ⟨z, hz, rfl⟩).hasFDerivAt.comp z (hR_fd z)).fderiv,
          ContinuousLinearMap.comp_apply]
      have hcomp : ∀ t ∈ I, ∀ v₁, ∀ x ∈ U,
          HasFDerivAt (fun z ↦ fderiv ℝ (fun w ↦ u w t) (R z) (R_lin v₁))
            ((fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ u w t) y (R_lin v₁)) (R x)).comp R_lin) x :=
        fun t ht v₁ x hx ↦ (hddx t ht (R_lin v₁) (R x) ⟨x, hx, rfl⟩).hasFDerivAt.comp x (hR_fd x)
      refine ⟨fun x hx t ht ↦ hdt (R x) ⟨x, hx, rfl⟩ t ht,
        fun t ht x hx ↦ (hdx t ht (R x) ⟨x, hx, rfl⟩).comp x (hR_fd x).differentiableAt,
        fun t ht v₁ x hx ↦
          (hcomp t ht v₁ x hx).differentiableAt.congr_of_eventuallyEq (hcdf t ht v₁ x hx),
        ih _ hk_sub hih_t rfl, fun v₁ v₂ ↦ isParabolicHolder_congr_open hU hI
          (ih _ hk_sub (hih_x (R_lin v₁) (R_lin v₂)) rfl) fun x hx t ht ↦ ?_⟩
      simp only [reflectedFn_def]
      rw [(hcdf t ht v₁ x hx).fderiv_eq, (hcomp t ht v₁ x hx).fderiv,
        ContinuousLinearMap.comp_apply]

private lemma isParabolicHolderLoc_antisymmDiff_halfSpace {n : ℕ} {α : ℝ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_loc : IsParabolicHolderLoc n α Set.univ Set.univ u) :
    IsParabolicHolderLoc n α (leftHalfSpace ν lam) Set.univ (antisymmDiff ν lam u) := by
  refine ⟨fun Kx hKx _ Kt hKt _ ↦ ?_, fun hα t _ x _ ↦ ?_,
    fun hα x _ t _ ↦ (hu_loc.2.2 hα (reflectAcross ν lam x) trivial t trivial).sub
      (hu_loc.2.2 hα x trivial t trivial)⟩
  · obtain ⟨Rx, hKx_sub⟩ := hKx.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
    obtain ⟨Rt, hKt_sub⟩ := hKt.isBounded.subset_ball (0 : ℝ)
    let Kx' := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Rx ∪
      reflectAcross ν lam '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) Rx
    have hu_big := hu_loc.1 Kx' ((isCompact_closedBall 0 Rx).union
        ((isCompact_closedBall 0 Rx).image (isometry_reflectAcross hν lam).continuous))
      (subset_univ _) (Metric.closedBall (0 : ℝ) Rt) (isCompact_closedBall 0 Rt) (subset_univ _)
    exact isParabolicHolder_mono_set hKx_sub hKt_sub
      (isParabolicHolder_sub_open Metric.isOpen_ball Metric.isOpen_ball
        (isParabolicHolder_reflectedFn hν lam Metric.isOpen_ball Metric.isOpen_ball
          (isParabolicHolder_mono_set
            ((Set.image_mono Metric.ball_subset_closedBall).trans Set.subset_union_right)
            Metric.ball_subset_closedBall hu_big))
        (isParabolicHolder_mono_set (Metric.ball_subset_closedBall.trans Set.subset_union_left)
          Metric.ball_subset_closedBall hu_big))
  · have hrefl_diff : DifferentiableAt ℝ (reflectAcross ν lam) x := by
      rw [show reflectAcross ν lam = fun z ↦ z - (2 * (inner ℝ z ν - lam)) • ν from
        funext (reflectAcross_def ν lam)]
      exact differentiableAt_id.sub (((differentiableAt_const (2 : ℝ)).mul
        (((differentiableAt_id.inner ℝ (differentiableAt_const ν)).sub
          (differentiableAt_const lam)))).smul_const ν)
    exact ((hu_loc.2.1 hα t trivial (reflectAcross ν lam x) trivial).comp x hrefl_diff).sub
      (hu_loc.2.1 hα t trivial x trivial)

/-- Extract uniform temporal Hölder continuity on compact subsets from local parabolic Hölder
regularity `IsParabolicHolderLoc n α Set.univ Set.univ u` for any `α > 0` (with exponent
`min α 1`). -/
theorem holderOn_compact_of_isParabolicHolderLoc {n : ℕ} {α : ℝ} (_hα : 0 < α)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : IsParabolicHolderLoc n α Set.univ Set.univ u)
    (x : EuclideanSpace ℝ (Fin n)) {K : Set ℝ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ K, ∀ t₂ ∈ K, |u x t₁ - u x t₂| ≤ C * |t₁ - t₂| ^ min α 1 := by
  by_cases hα1 : α ≤ 1
  · rw [min_eq_left hα1]
    have hcyl := hu.1 {x} isCompact_singleton (subset_univ _) K hK (subset_univ _)
    rw [IsParabolicHolder_def] at hcyl
    by_cases hhalf : α ≤ 1 / 2
    · simp only [hhalf, ↓reduceIte] at hcyl; obtain ⟨C, hC0, hC⟩ := hcyl
      refine ⟨C, hC0, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      have h1 := hC x rfl t₁ ht₁ x rfl t₂ ht₂
      simp only [sub_self, norm_zero, zero_add] at h1
      rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _),
        show (1 / 2 : ℝ) * (2 * α) = α by ring] at h1
    · simp only [hhalf, hα1, ↓reduceIte] at hcyl; obtain ⟨C, hC0, ht_b, _⟩ := hcyl
      exact ⟨C, hC0, fun t₁ ht₁ t₂ ht₂ ↦ ht_b x rfl t₁ ht₁ t₂ ht₂⟩
  · push Not at hα1; rw [min_eq_right hα1.le]
    rcases K.eq_empty_or_nonempty with rfl | ⟨_, ht₀_mem⟩
    · exact ⟨0, le_rfl, by simp⟩
    · set a : ℝ := sInf K; set b : ℝ := sSup K
      have hK_sub : K ⊆ Set.Icc a b := fun t ht ↦ ⟨csInf_le hK.bddBelow ht, le_csSup hK.bddAbove ht⟩
      have hab : a ≤ b := (hK_sub ht₀_mem).1.trans (hK_sub ht₀_mem).2
      let ρ : ℝ := (b - a) / 2 + 1; let t₀ : ℝ := (a + b) / 2
      have hIcc_sub : Set.Icc a b ⊆ Set.Icc (t₀ - ρ) (t₀ + ρ) := fun t ht ↦ by
        dsimp [t₀, ρ]; constructor <;> linarith [ht.1, ht.2]
      have hcyl := hu.1 (Metric.closedBall x 1) (isCompact_closedBall x 1) (subset_univ _)
        (Set.Icc (t₀ - ρ) (t₀ + ρ)) isCompact_Icc (subset_univ _)
      rw [IsParabolicHolder_def] at hcyl
      simp only [show ¬ α ≤ 1 / 2 by linarith, not_le.mpr hα1, ↓reduceIte] at hcyl
      obtain ⟨hdt, _, _, hih_t, _⟩ := hcyl
      have hderiv_cont := continuousOn_closedBall_Icc_of_isParabolicHolder
        (Nat.floor (α - 1)) (by linarith) rfl zero_lt_one (by dsimp [ρ]; linarith) hih_t
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hderiv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun τ hτ ↦ ⟨Metric.mem_closedBall_self zero_le_one, hτ⟩))
      refine ⟨max M 0, le_max_right M 0, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun τ hτ ↦ hdt x (Metric.mem_closedBall_self zero_le_one) τ (hIcc_sub hτ))
        (fun τ hτ ↦ (hM τ (hIcc_sub hτ)).trans (le_max_left M 0))
        (convex_Icc a b) (hK_sub ht₁) (hK_sub ht₂)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_sub_comm t₂ t₁] at hmvt
      simpa only [Real.rpow_one] using hmvt

/-! ### Spatial Constancy via Moving Planes (Section 4.2, First Step) -/

/-- Any bounded solution $u \in C^{2s+\epsilon, s+\epsilon}_{x,t,\mathrm{loc}}(\mathbb{R}^n \times
\mathbb{R})$ of $(\partial_t - \Delta)^s u = 0$ is symmetric across every hyperplane in
$\mathbb{R}^n$, hence depends only on the time variable $t$. -/
theorem liouville_depends_only_on_time {n : ℕ} {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_loc : IsParabolicHolderLoc n (s + ε) Set.univ Set.univ u)
    (hu_bdd : ∃ M : ℝ, ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), |u x t| ≤ M)
    (hu_eq : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), fractionalHeatOp n s u x t = 0) :
    ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), u x t = u 0 t := by
  obtain ⟨M_raw, hM_raw⟩ := hu_bdd
  let M : ℝ := max M_raw 0
  have hM : ∀ x t, |u x t| ≤ M := fun x t ↦ (hM_raw x t).trans (le_max_left _ _)
  have hu_cont : Continuous (Function.uncurry u) :=
    continuous_of_isParabolicHolderLoc_univ (by positivity) hu_loc
  have hu_meas : AEStronglyMeasurable (Function.uncurry u) volume := hu_cont.aestronglyMeasurable
  have hu_slice : ∀ τ : ℝ, AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ u y τ) volume :=
    fun τ ↦ (hu_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have h_halfspace_le : ∀ {ν : EuclideanSpace ℝ (Fin n)}, ‖ν‖ = 1 → ∀ (lam : ℝ),
      ∀ x ∈ leftHalfSpace ν lam, ∀ t : ℝ, antisymmDiff ν lam u x t ≤ 0 := by
    intro ν hν lam
    let w := antisymmDiff ν lam u
    have hw_cont : Continuous (Function.uncurry w) :=
      (hu_cont.comp (((isometry_reflectAcross hν lam).continuous.comp continuous_fst).prodMk
        continuous_snd)).sub hu_cont
    have hw_bdd_abs : ∀ x t, |w x t| ≤ 2 * M := fun x t ↦ by
      simp only [w, antisymmDiff_def, reflectedFn_def]
      exact (abs_sub _ _).trans (by linarith [hM (reflectAcross ν lam x) t, hM x t])
    have hw_subsol : ∀ x ∈ leftHalfSpace ν lam, ∀ t : ℝ, 0 < w x t →
        fractionalHeatOp n s w x t ≤ 0 := by
      intro x _ t _
      obtain ⟨hu_y, hu_t⟩ := integrable_fractionalHeatIntegrand_of_bdd hs0 hs1 hε
        isOpen_univ (mem_univ x) hu_loc hu_meas hu_slice ⟨M, le_max_right _ _, hM⟩ t
      obtain ⟨hr_y0, hr_t0⟩ := integrable_fractionalHeatIntegrand_of_bdd hs0 hs1 hε
        isOpen_univ (mem_univ (reflectAcross ν lam x)) hu_loc hu_meas hu_slice
        ⟨M, le_max_right _ _, hM⟩ t
      have hdist : ∀ y, ‖x - y‖ = ‖reflectAcross ν lam x - reflectAcross ν lam y‖ := fun y ↦ by
        simpa [dist_eq_norm] using ((isometry_reflectAcross hν lam).dist_eq x y).symm
      have hmp := measurePreserving_reflectAcross hν lam
      have hemb := measurableEmbedding_reflectAcross hν lam
      have hr_y : ∀ τ ∈ Set.Iio t, Integrable
          (fun y ↦ (reflectedFn ν lam u x t - reflectedFn ν lam u y τ) *
            fractionalHeatKernel n s x t y τ) := fun τ hτ ↦ by
        have hcomp : (fun y ↦ (reflectedFn ν lam u x t - reflectedFn ν lam u y τ) *
              fractionalHeatKernel n s x t y τ) =
            (fun z ↦ (u (reflectAcross ν lam x) t - u z τ) *
              fractionalHeatKernel n s (reflectAcross ν lam x) t z τ) ∘ reflectAcross ν lam := by
          ext y; simp only [Function.comp_apply, reflectedFn_def, fractionalHeatKernel_def, hdist]
        rw [hcomp]; exact (hmp.integrable_comp_emb hemb).mpr (hr_y0 τ hτ)
      have hr_t : IntegrableOn
          (fun τ ↦ ∫ y, (reflectedFn ν lam u x t - reflectedFn ν lam u y τ) *
            fractionalHeatKernel n s x t y τ) (Set.Iio t) := by
        refine hr_t0.congr_fun (fun τ _ ↦ ?_) measurableSet_Iio
        dsimp only
        rw [← hmp.integral_comp hemb (fun z ↦ (u (reflectAcross ν lam x) t - u z τ) *
          fractionalHeatKernel n s (reflectAcross ν lam x) t z τ)]
        congr 1; ext y; simp only [reflectedFn_def, fractionalHeatKernel_def, hdist]
      change fractionalHeatOp n s (fun y τ ↦ reflectedFn ν lam u y τ - u y τ) x t ≤ 0
      rw [fractionalHeatOp_sub n s (reflectedFn ν lam u) u x t hr_y hu_y hr_t hu_t,
        fractionalHeatOp_reflectAcross s hν lam u x t, hu_eq (reflectAcross ν lam x) t,
        hu_eq x t, sub_self]
    exact maxPrincipleUnbounded hs0 hs1 hε hν lam
      (isParabolicHolderLoc_antisymmDiff_halfSpace hν lam hu_loc)
      (isSlowlyIncreasing_of_bounded hs0 hw_cont.aestronglyMeasurable
        ⟨2 * M, by positivity, hw_bdd_abs⟩)
      hw_cont.aestronglyMeasurable (hw_cont.upperSemicontinuous.upperSemicontinuousOn _)
      ⟨2 * M, fun x _ t ↦ (le_abs_self _).trans (hw_bdd_abs x t)⟩
      hw_subsol (antisymmDiff_reflectAcross hν lam u)
  intro x t
  rcases eq_or_ne x 0 with rfl | hx0
  · rfl
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let ν : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x; let lam : ℝ := ‖x‖ / 2
    have hν : ‖ν‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
    have hrefl_0 : reflectAcross ν lam 0 = x := by
      simp only [reflectAcross_def, inner_zero_left, zero_sub, mul_neg, ν, lam, smul_smul]
      rw [show -(2 * (‖x‖ / 2)) = -‖x‖ by ring, neg_mul, neg_smul, neg_neg,
        mul_inv_cancel₀ hnx.ne', one_smul]
    have hrefl_x : reflectAcross (-ν) (-lam) x = 0 := by
      simp only [reflectAcross_def, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
        smul_neg, sub_neg_eq_add, ν, lam, smul_smul]
      rw [show 2 * (-(‖x‖⁻¹ * ‖x‖ ^ 2) + ‖x‖ / 2) * ‖x‖⁻¹ = -1 by field_simp [hnx.ne']; ring,
        neg_smul, one_smul, add_neg_cancel]
    have hle1 : u x t ≤ u 0 t := by
      have h := h_halfspace_le hν lam 0 (by
        change inner ℝ (0 : EuclideanSpace ℝ (Fin n)) ν < lam
        rw [inner_zero_left]; dsimp [lam]; linarith) t
      simp only [antisymmDiff_def, reflectedFn_def, hrefl_0] at h; linarith
    have hle2 : u 0 t ≤ u x t := by
      have h := h_halfspace_le (by rwa [norm_neg]) (-lam) x (by
        change inner ℝ x (-ν) < -lam
        rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
          show ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ by field_simp [hnx.ne']]
        dsimp [lam]; linarith) t
      simp only [antisymmDiff_def, reflectedFn_def, hrefl_x] at h; linarith
    linarith

/-! ### One-Dimensional Liouville Theorem via Fourier Analysis (Section 4.2, Second Step) -/

private lemma integral_mul_marchaudRightDeriv_eq_zero {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε) {g : ℝ → ℝ}
    (hg_holder : ∀ K : Set ℝ, IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ K, ∀ t₂ ∈ K, |g t₁ - g t₂| ≤ C * |t₁ - t₂| ^ min (s + ε) 1)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, |g t| ≤ M)
    (hg_eq : ∀ t : ℝ, marchaudLeftDeriv s g t = 0) (ψ : 𝓢(ℝ, ℂ)) :
    ∫ t : ℝ, (g t : ℂ) * marchaudRightDeriv s ψ t = 0 := by
  have hg_cont : Continuous g :=
    continuous_of_holderOn_compact (lt_min (by positivity) zero_lt_one) hg_holder
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ici (1 : ℝ)) := by
    rw [Set.disjoint_left]; intro h h1 h2; simp only [mem_Ioo, mem_Ici] at h1 h2; linarith
  have hsβ : s < min (s + ε) 1 := lt_min (by linarith) hs1
  have hg_left_bound : ∀ {R : ℝ}, 0 < R → ∃ K : ℝ, ∀ t : ℝ, |t| ≤ R →
      IntegrableOn (fun h : ℝ ↦ ((g t - g (t - h) : ℝ) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ))
        (Set.Ioi (0 : ℝ)) ∧
      (∫ h in Set.Ioi (0 : ℝ), ‖((g t - g (t - h) : ℝ) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ)‖) ≤ K := by
    intro R _; obtain ⟨C_R, _, hC_R⟩ := hg_holder (Set.Icc (-R - 1) (R + 1)) isCompact_Icc
    refine ⟨C_R / (min (s + ε) 1 - s) + 2 * M / s, fun t htR ↦ ?_⟩
    have htabs := abs_le.mp htR
    have hmeas : AEStronglyMeasurable
        (fun h : ℝ ↦ ((g t - g (t - h) : ℝ) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ)) volume :=
      ((Complex.continuous_ofReal.comp
        (continuous_const.sub (hg_cont.comp (continuous_const.sub continuous_id)))).measurable.div
        (Complex.measurable_ofReal.comp (measurable_id.pow_const _))).aestronglyMeasurable
    have hb1 : ∀ h ∈ Set.Ioo (0 : ℝ) 1,
        ‖((g t - g (t - h) : ℝ) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ)‖ ≤
          C_R * h ^ (min (s + ε) 1 - 1 - s) := fun h hh ↦ by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.rpow_nonneg hh.1.le _)]
      have hnum := hC_R t ⟨by linarith [htabs.1], by linarith [htabs.2]⟩
        (t - h) ⟨by linarith [htabs.1, hh.2], by linarith [htabs.2, hh.1]⟩
      rw [show t - (t - h) = h by ring, abs_of_pos hh.1] at hnum
      exact (div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hh.1 _).le).trans_eq
        (by rw [mul_div_assoc, ← Real.rpow_sub hh.1,
          show min (s + ε) 1 - (1 + s) = min (s + ε) 1 - 1 - s by ring])
    have hb2 : ∀ h ∈ Set.Ici (1 : ℝ),
        ‖((g t - g (t - h) : ℝ) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ)‖ ≤ (2 * M) * h ^ (-(1 + s)) :=
      fun h hh ↦ by
        have hh0 : 0 < h := lt_of_lt_of_le zero_lt_one hh
        rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (Real.rpow_nonneg hh0.le _),
          Real.rpow_neg hh0.le, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right
          ((abs_sub _ _).trans (by linarith [hM t, hM (t - h)])) (Real.rpow_pos_of_pos hh0 _).le
    have hint := integrableOn_Ioi_split_rpow hmeas (by linarith) (by linarith) hb1 hb2
    have hi1_dom : IntegrableOn (fun h : ℝ ↦ C_R * h ^ (min (s + ε) 1 - 1 - s))
        (Set.Ioo (0 : ℝ) 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul C_R
    have hi2_dom : IntegrableOn (fun h : ℝ ↦ (2 * M) * h ^ (-(1 + s))) (Set.Ici (1 : ℝ)) :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) zero_lt_one).congr_set_ae
        Ioi_ae_eq_Ici.symm).const_mul (2 * M)
    have hi1 : (∫ h in Set.Ioo (0 : ℝ) 1, C_R * h ^ (min (s + ε) 1 - 1 - s)) =
        C_R / (min (s + ε) 1 - s) := by
      rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
        zero_rpow (by linarith : min (s + ε) 1 - 1 - s + 1 ≠ 0), one_rpow, sub_zero,
        show min (s + ε) 1 - 1 - s + 1 = min (s + ε) 1 - s by ring]; ring
    have hi2 : (∫ h in Set.Ici (1 : ℝ), (2 * M) * h ^ (-(1 + s))) = 2 * M / s := by
      rw [integral_const_mul, MeasureTheory.integral_Ici_eq_integral_Ioi,
        integral_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) zero_lt_one, one_rpow,
        show -(1 + s) + 1 = -s by ring]; field_simp
    have hint_norm : IntegrableOn
        (fun h : ℝ ↦ ‖((g t - g (t - h) : ℝ) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ)‖)
        (Set.Ioi (0 : ℝ)) := hint.norm
    refine ⟨hint, ?_⟩
    rw [Ioi_zero_eq_Ioo_union_Ici, setIntegral_union hdisj measurableSet_Ici
      (hint_norm.mono_set Set.Ioo_subset_Ioi_self)
      (hint_norm.mono_set (Set.Ici_subset_Ioi.mpr zero_lt_one))]
    exact (add_le_add (setIntegral_mono_on (hint_norm.mono_set Set.Ioo_subset_Ioi_self) hi1_dom
      measurableSet_Ioo hb1) (setIntegral_mono_on
      (hint_norm.mono_set (Set.Ici_subset_Ioi.mpr zero_lt_one)) hi2_dom
      measurableSet_Ici hb2)).trans_eq (by rw [hi1, hi2])
  have hg_left_int : ∀ t : ℝ,
      IntegrableOn (fun h : ℝ ↦ ((g t - g (t - h) : ℝ) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ))
        (Set.Ioi (0 : ℝ)) ∧
      (∫ h in Set.Ioi (0 : ℝ), ((g t - g (t - h) : ℝ) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ)) = 0 := by
    intro t; have hint := ((hg_left_bound (by positivity : 0 < |t| + 1)).choose_spec t
      (by linarith : |t| ≤ |t| + 1)).1
    have hreal_zero : (∫ h in Set.Ioi (0 : ℝ), (g t - g (t - h)) / h ^ (1 + s)) = 0 := by
      have h0 := hg_eq t; rw [marchaudLeftDeriv_def] at h0
      have hpre : (fun h : ℝ ↦ t - h) ⁻¹' Set.Iio t = Set.Ioi (0 : ℝ) := by ext h; simp
      have hmp := (Measure.measurePreserving_sub_left volume t).setIntegral_preimage_emb
        (Homeomorph.subLeft t).measurableEmbedding (fun τ ↦ (g t - g τ) / (t - τ) ^ (1 + s))
        (Set.Iio t)
      rw [hpre] at hmp; rw [← hmp] at h0
      rw [setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ by
        rw [show t - (t - h) = h by ring]] at h0
      exact (mul_eq_zero.mp h0).resolve_left (one_div_pos.mpr (abs_gamma_neg_pos hs0 hs1)).ne'
    have hcast : (fun h : ℝ ↦ ((g t - g (t - h) : ℝ) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ)) =
        fun h : ℝ ↦ Complex.ofRealCLM ((g t - g (t - h)) / h ^ (1 + s)) := by
      ext h; simp [Complex.ofRealCLM_apply]
    have hint_real : IntegrableOn (fun h : ℝ ↦ (g t - g (t - h)) / h ^ (1 + s)) (Set.Ioi (0 : ℝ)) :=
      IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hint)
        (fun h _ ↦ by simp [Complex.reCLM_apply]) measurableSet_Ioi
    refine ⟨hint, ?_⟩
    rw [hcast]; exact (Complex.ofRealCLM.integral_comp_comm hint_real).trans
      (by rw [hreal_zero, map_zero])
  have hibp_cs : ∀ {f : ℝ → ℂ}, ContDiff ℝ 1 f → HasCompactSupport f →
      ∫ t : ℝ, (g t : ℂ) * marchaudRightDeriv s f t = 0 := by
    intro f hf_diff hf_supp
    obtain ⟨R, hR_sub⟩ := hf_supp.isCompact.isBounded.subset_ball (0 : ℝ)
    set R₀ : ℝ := max R 1
    have hf_zero_out : ∀ t : ℝ, R₀ < |t| → f t = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have h1 := hR_sub hm; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h1
        linarith [le_max_left R 1]
    have hf_int : Integrable f := hf_diff.continuous.integrable_of_hasCompactSupport hf_supp
    obtain ⟨B_f, hB_f0, hB_f⟩ := exists_norm_bound_of_hasCompactSupport hf_diff.continuous hf_supp
    have htrunc_eq : ∀ {δ : ℝ}, 0 < δ →
        (∫ t : ℝ, f t * ∫ h in Set.Ioi δ, ((g t - g (t - h) : ℝ) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ)) =
        ∫ t : ℝ, (g t : ℂ) * ∫ h in Set.Ioi δ, (f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ) := by
      intro δ hδ
      have hh_int : IntegrableOn (fun h : ℝ ↦ h ^ (-(1 + s))) (Set.Ioi δ) :=
        integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + s) < -1) hδ
      let μh : Measure ℝ := volume.restrict (Set.Ioi δ)
      have hprod_gen : ∀ (c₁ c₂ : ℝ),
          Integrable (fun p : ℝ × ℝ ↦
            (g (p.1 + c₁ * p.2) : ℂ) * f (p.1 + c₂ * p.2) / ((p.2 ^ (1 + s) : ℝ) : ℂ))
            (volume.prod μh) := by
        intro c₁ c₂
        let H : ℝ × ℝ → ℂ := fun p ↦
          (g (p.1 + c₁ * p.2) : ℂ) * f (p.1 + c₂ * p.2) / ((p.2 ^ (1 + s) : ℝ) : ℂ)
        have hmeas : AEStronglyMeasurable H (volume.prod μh) :=
          ((((Complex.continuous_ofReal.comp hg_cont).comp
            (continuous_fst.add (continuous_const.mul continuous_snd))).mul
            (hf_diff.continuous.comp
              (continuous_fst.add (continuous_const.mul continuous_snd)))).measurable.div
            (Complex.measurable_ofReal.comp (measurable_snd.pow_const _))).aestronglyMeasurable
        rw [integrable_prod_iff' hmeas]
        have hslice : ∀ h : ℝ, 0 < h → Integrable (fun t : ℝ ↦ H (t, h)) volume := fun h hh0 ↦ by
          have hsm : AEStronglyMeasurable (fun t : ℝ ↦ H (t, h)) volume :=
            ((((Complex.continuous_ofReal.comp hg_cont).comp
              (continuous_id.add (continuous_const (y := c₁ * h)))).mul
              (hf_diff.continuous.comp
                (continuous_id.add (continuous_const (y := c₂ * h))))).div_const
                ((h ^ (1 + s) : ℝ) : ℂ)).aestronglyMeasurable
          refine ((hf_int.norm.comp_add_right (c₂ * h)).const_mul (M * (h ^ (1 + s))⁻¹)).mono' hsm
            (Filter.Eventually.of_forall fun t ↦ ?_)
          dsimp [H]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hh0.le _),
            norm_mul, Complex.norm_real, Real.norm_eq_abs,
            ← div_eq_mul_inv, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)) (Real.rpow_pos_of_pos hh0 _).le
        have h_ae_slice : ∀ᵐ h ∂μh, Integrable (fun t : ℝ ↦ H (t, h)) volume := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
          exact hslice h (lt_trans hδ hh)
        refine ⟨h_ae_slice, (hh_int.const_mul (M * ∫ u : ℝ, ‖f u‖)).mono'
            (hmeas.norm.prod_swap.integral_prod_right') ?_⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
        have hh0 : 0 < h := lt_trans hδ hh
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        calc (∫ t : ℝ, ‖H (t, h)‖)
            ≤ ∫ t : ℝ, (M * (h ^ (1 + s))⁻¹) * ‖f (t + c₂ * h)‖ :=
              integral_mono (hslice h hh0).norm ((hf_int.norm.comp_add_right (c₂ * h)).const_mul _)
                fun t ↦ by
                  dsimp [H]
                  rw [norm_div, Complex.norm_real,
                    Real.norm_of_nonneg (Real.rpow_nonneg hh0.le _), norm_mul, Complex.norm_real,
                    Real.norm_eq_abs, ← div_eq_mul_inv, div_mul_eq_mul_div]
                  exact div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
                    (Real.rpow_pos_of_pos hh0 _).le
          _ = (M * ∫ u : ℝ, ‖f u‖) * h ^ (-(1 + s)) := by
              rw [integral_const_mul, integral_add_right_eq_self (fun u ↦ ‖f u‖) (c₂ * h),
                Real.rpow_neg hh0.le]; ring
      have h1_int := hprod_gen 0 0; simp only [zero_mul, add_zero] at h1_int
      have h2_int : Integrable
          (fun p : ℝ × ℝ ↦ f p.1 * (g (p.1 - p.2) : ℂ) / ((p.2 ^ (1 + s) : ℝ) : ℂ))
          (volume.prod μh) := by simpa [sub_eq_add_neg, mul_comm] using hprod_gen (-1) 0
      have h3_int : Integrable
          (fun p : ℝ × ℝ ↦ (g p.1 : ℂ) * f (p.1 + p.2) / ((p.2 ^ (1 + s) : ℝ) : ℂ))
          (volume.prod μh) := by simpa using hprod_gen 0 1
      have hslice_int : ∀ {ψ_sub : ℝ → ℂ}, Continuous ψ_sub → (∀ h : ℝ, ‖ψ_sub h‖ ≤ M * B_f) →
          IntegrableOn (fun h : ℝ ↦ ψ_sub h / ((h ^ (1 + s) : ℝ) : ℂ)) (Set.Ioi δ) :=
        fun hψc hψb ↦ by
          have hm : Measurable (fun h : ℝ ↦ _ / ((h ^ (1 + s) : ℝ) : ℂ)) :=
            hψc.measurable.div (Complex.measurable_ofReal.comp (measurable_id.pow_const _))
          refine (hh_int.const_mul (M * B_f)).mono' hm.aestronglyMeasurable.restrict ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
          have hh0 : 0 < h := lt_trans hδ hh
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hh0.le _),
            Real.rpow_neg hh0.le, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right (hψb h) (Real.rpow_pos_of_pos hh0 _).le
      have h0_slice : ∀ t : ℝ, IntegrableOn
          (fun h : ℝ ↦ (g t : ℂ) * f t / ((h ^ (1 + s) : ℝ) : ℂ)) (Set.Ioi δ) := fun t ↦
        hslice_int continuous_const fun _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hM t) (hB_f t) (norm_nonneg _) hM0
      have hlhs :
          (∫ t : ℝ, f t * ∫ h in Set.Ioi δ, ((g t - g (t - h) : ℝ) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ)) =
          (∫ t : ℝ, ∫ h in Set.Ioi δ, (g t : ℂ) * f t / ((h ^ (1 + s) : ℝ) : ℂ)) -
          (∫ t : ℝ, ∫ h in Set.Ioi δ, f t * (g (t - h) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ)) := by
        rw [← integral_sub h1_int.integral_prod_left h2_int.integral_prod_left]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
        have h_sub_slice : IntegrableOn
            (fun h : ℝ ↦ (f t * (g (t - h) : ℂ)) / ((h ^ (1 + s) : ℝ) : ℂ)) (Set.Ioi δ) :=
          hslice_int (ψ_sub := fun h ↦ f t * (g (t - h) : ℂ))
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (hg_cont.comp (continuous_const.sub continuous_id))))
            fun h ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm M]
              exact mul_le_mul (hB_f t) (hM _) (abs_nonneg _) hB_f0
        rw [← integral_const_mul, ← integral_sub (h0_slice t) h_sub_slice]
        exact setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ by push_cast; ring
      have hrhs :
          (∫ t : ℝ, (g t : ℂ) * ∫ h in Set.Ioi δ, (f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)) =
          (∫ t : ℝ, ∫ h in Set.Ioi δ, (g t : ℂ) * f t / ((h ^ (1 + s) : ℝ) : ℂ)) -
          (∫ t : ℝ, ∫ h in Set.Ioi δ, (g t : ℂ) * f (t + h) / ((h ^ (1 + s) : ℝ) : ℂ)) := by
        rw [← integral_sub h1_int.integral_prod_left h3_int.integral_prod_left]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
        have h_add_slice : IntegrableOn
            (fun h : ℝ ↦ ((g t : ℂ) * f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)) (Set.Ioi δ) :=
          hslice_int (ψ_sub := fun h ↦ (g t : ℂ) * f (t + h))
            (continuous_const.mul (hf_diff.continuous.comp (continuous_const.add continuous_id)))
            fun h ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hM t) (hB_f _) (norm_nonneg _) hM0
        rw [← integral_const_mul, ← integral_sub (h0_slice t) h_add_slice]
        exact setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ by ring
      rw [hlhs, hrhs]; congr 1
      rw [MeasureTheory.integral_integral_swap
            (f := fun t h ↦ f t * (g (t - h) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ)) h2_int,
          MeasureTheory.integral_integral_swap
            (f := fun t h ↦ (g t : ℂ) * f (t + h) / ((h ^ (1 + s) : ℝ) : ℂ)) h3_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ ?_
      rw [integral_div, integral_div]; congr 1
      rw [← integral_add_right_eq_self (fun u : ℝ ↦ (g u : ℂ) * f (u + h)) (-h)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        simp [sub_eq_add_neg, mul_comm])
    let δ_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hδ_pos : ∀ n : ℕ, 0 < δ_seq n := fun n ↦ by dsimp [δ_seq]; positivity
    have hmono : Monotone (fun n : ℕ ↦ Set.Ioi (δ_seq n)) := fun m n hmn x hx ↦ by
      simp only [Set.mem_Ioi, δ_seq] at hx ⊢
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have hunion : (⋃ n : ℕ, Set.Ioi (δ_seq n)) = Set.Ioi (0 : ℝ) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_Ioi, δ_seq]
      exact ⟨fun ⟨n, hn⟩ ↦ lt_trans (by positivity) hn, fun hx ↦ exists_nat_one_div_lt hx⟩
    obtain ⟨K_dom, hK_dom⟩ := hg_left_bound (by positivity : 0 < R₀)
    have hmL : Measurable (fun p : ℝ × ℝ ↦
        ((g p.1 - g (p.1 - p.2) : ℝ) : ℂ) / ((p.2 ^ (1 + s) : ℝ) : ℂ)) :=
      ((Complex.continuous_ofReal.comp ((hg_cont.comp continuous_fst).sub
        (hg_cont.comp (continuous_fst.sub continuous_snd)))).measurable.div
        (Complex.measurable_ofReal.comp (measurable_snd.pow_const _)))
    have hlhs_lim : Tendsto
        (fun n : ℕ ↦ ∫ t : ℝ, f t *
          ∫ h in Set.Ioi (δ_seq n), ((g t - g (t - h) : ℝ) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      have hzero_eq : (0 : ℂ) = ∫ t : ℝ, f t *
          ∫ h in Set.Ioi (0 : ℝ), ((g t - g (t - h) : ℝ) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ) := by
        simp only [(hg_left_int _).2, mul_zero, integral_zero]
      rw [hzero_eq, ← hunion]
      refine tendsto_integral_of_dominated_convergence (fun t : ℝ ↦ ‖f t‖ * K_dom)
        (fun n ↦ hf_diff.continuous.aestronglyMeasurable.mul
          (hmL.stronglyMeasurable.integral_prod_right').aestronglyMeasurable)
        (hf_int.norm.mul_const K_dom) (fun n ↦ Filter.Eventually.of_forall fun t ↦ ?_)
        (Filter.Eventually.of_forall fun t ↦ tendsto_const_nhds.mul
          (tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioi) hmono
            (hunion ▸ (hg_left_int t).1)))
      rw [norm_mul]; by_cases htR : R₀ < |t|
      · simp [hf_zero_out t htR]
      · push Not at htR
        exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
          ((setIntegral_mono_set (hg_left_int t).1.norm (Filter.Eventually.of_forall fun _ ↦
            norm_nonneg _) (ae_of_all _ fun _ hx ↦ Set.Ioi_subset_Ioi (hδ_pos n).le hx)).trans
            (hK_dom t htR).2)) (norm_nonneg _)
    obtain ⟨B_df, hB_df0, hB_df⟩ :=
      exists_norm_bound_of_hasCompactSupport (hf_diff.continuous_deriv le_rfl) hf_supp.deriv
    have hR0_pos : 0 < 1 + R₀ := lt_of_lt_of_le zero_lt_one (by linarith [le_max_right R 1])
    obtain ⟨hint_f, hnorm_f, _⟩ := norm_marchaudRightDeriv_le_of_decay (B₀ := (1 + R₀) ^ 3 * B_f)
      (B₁ := (1 + R₀) ^ 2 * B_df) hs0 hs1 hf_diff (by positivity) (by positivity)
      (fun x ↦ by
        by_cases hx : R₀ < |x|
        · simp only [hf_zero_out x hx, norm_zero, mul_zero]; positivity
        · push Not at hx
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 3) (hB_f x)
            (norm_nonneg _) (by positivity))
      (fun x ↦ by
        by_cases hx : R₀ < |x|
        · have hev : f =ᶠ[nhds x] 0 := Filter.eventuallyEq_of_mem
            ((isOpen_lt continuous_const continuous_abs).mem_nhds hx) fun y hy ↦ hf_zero_out y hy
          have hd0 : deriv f x = 0 := hev.deriv_eq.trans (deriv_const x (0 : ℂ))
          rw [hd0, norm_zero, mul_zero]; positivity
        · push Not at hx
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) (hB_df x)
            (norm_nonneg _) (by positivity))
    let K_f : ℝ := |Real.Gamma (-s)| *
      marchaudDecayConst s ((1 + R₀) ^ 3 * B_f) ((1 + R₀) ^ 2 * B_df)
    have hmR : Measurable (fun p : ℝ × ℝ ↦ (f p.1 - f (p.1 + p.2)) / ((p.2 ^ (1 + s) : ℝ) : ℂ)) :=
      (((hf_diff.continuous.comp continuous_fst).sub
        (hf_diff.continuous.comp (continuous_fst.add continuous_snd))).measurable.div
        (Complex.measurable_ofReal.comp (measurable_snd.pow_const _)))
    have hrhs_lim : Tendsto
        (fun n : ℕ ↦ ∫ t : ℝ, (g t : ℂ) *
          ∫ h in Set.Ioi (δ_seq n), (f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ))
        atTop (𝓝 (((|Real.Gamma (-s)| : ℝ) : ℂ) *
          ∫ t : ℝ, (g t : ℂ) * marchaudRightDeriv s f t)) := by
      have hlim_eq : (((|Real.Gamma (-s)| : ℝ) : ℂ) *
            ∫ t : ℝ, (g t : ℂ) * marchaudRightDeriv s f t) =
          ∫ t : ℝ, (g t : ℂ) *
            ∫ h in Set.Ioi (0 : ℝ), (f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
        rw [marchaudRightDeriv_eq_integral_Ioi]
        have hne : ((|Real.Gamma (-s)| : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (abs_gamma_neg_pos hs0 hs1).ne'
        push_cast; field_simp
      rw [hlim_eq, ← hunion]
      refine tendsto_integral_of_dominated_convergence
        (fun t : ℝ ↦ (M * K_f) * (1 + |t|) ^ (-(1 + s)))
        (fun n ↦ ((Complex.continuous_ofReal.comp hg_cont).aestronglyMeasurable).mul
          (hmR.stronglyMeasurable.integral_prod_right').aestronglyMeasurable)
        ((integrable_one_add_abs_rpow_neg (by linarith : 1 < 1 + s)).const_mul (M * K_f))
        (fun n ↦ Filter.Eventually.of_forall fun t ↦ ?_)
        (Filter.Eventually.of_forall fun t ↦ tendsto_const_nhds.mul
          (tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioi) hmono (hunion ▸ hint_f t)))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul (hM t) ((norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_set (hint_f t).norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (ae_of_all _ fun _ hx ↦ Set.Ioi_subset_Ioi (hδ_pos n).le hx)).trans (hnorm_f t)))
        (norm_nonneg _) hM0
    rw [show (fun n : ℕ ↦ ∫ t : ℝ, f t *
          ∫ h in Set.Ioi (δ_seq n), ((g t - g (t - h) : ℝ) : ℂ) / ((h ^ (1 + s) : ℝ) : ℂ)) =
        (fun n : ℕ ↦ ∫ t : ℝ, (g t : ℂ) *
          ∫ h in Set.Ioi (δ_seq n), (f t - f (t + h)) / ((h ^ (1 + s) : ℝ) : ℂ)) from
      funext fun n ↦ htrunc_eq (hδ_pos n)] at hlhs_lim
    exact (mul_eq_zero.mp (tendsto_nhds_unique hrhs_lim hlhs_lim)).resolve_left
      (Complex.ofReal_ne_zero.mpr (abs_gamma_neg_pos hs0 hs1).ne')
  let r_seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hr_tendsto : Tendsto r_seq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let fn : ℕ → 𝓢(ℝ, ℂ) := fun n ↦
    SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (timeBump (r_seq n • t) : ℂ)) ψ
  have hfn_tendsto : Tendsto fn atTop (𝓝 ψ) := by
    refine ((SchwartzMap.tendsto_smulLeftCLM_comp_smul (φ := (timeBump : ℝ → ℝ))
      (timeBump.contDiff (n := (⊤ : ℕ∞))) timeBump.hasCompactSupport
      timeBump.eventuallyEq_one ψ).comp hr_tendsto).congr fun n ↦ ?_
    ext t
    have hg1 : (fun x : ℝ ↦ (timeBump (r_seq n • x) : ℝ)).HasTemperateGrowth :=
      (timeBump.hasCompactSupport.comp_smul (inv_ne_zero (by positivity))).hasTemperateGrowth
        (timeBump.contDiff.comp (contDiff_const_smul (r_seq n)))
    have hg2 : (fun x : ℝ ↦ (timeBump (r_seq n • x) : ℂ)).HasTemperateGrowth :=
      hasTemperateGrowth_ofReal_timeBump_smul (inv_ne_zero (by positivity))
    change (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ timeBump (r_seq n • x)) ψ) t = fn n t
    rw [SchwartzMap.smulLeftCLM_apply_apply hg1, SchwartzMap.smulLeftCLM_apply_apply hg2]
    exact (smul_eq_mul _ _).symm
  have hfn_zero : ∀ n : ℕ, ∫ t : ℝ, (g t : ℂ) * marchaudRightDeriv s (fn n) t = 0 := fun n ↦ by
    have hr_ne : r_seq n ≠ 0 := inv_ne_zero (by positivity)
    have heq : (fn n : ℝ → ℂ) = fun t ↦ (timeBump (r_seq n • t) : ℂ) • ψ t :=
      funext fun t ↦ congr_fun (SchwartzMap.smulLeftCLM_apply (𝕜 := ℂ)
        (g := fun t : ℝ ↦ (timeBump (r_seq n • t) : ℂ))
        (hasTemperateGrowth_ofReal_timeBump_smul hr_ne) ψ) t
    exact hibp_cs (((fn n).smooth 1).of_le le_rfl)
      (heq ▸ ((timeBump.hasCompactSupport.comp_smul hr_ne).comp_left
        Complex.ofReal_zero).smul_right)
  let C_diff : ℕ → ℝ := fun n ↦ schwartzMarchaudConst s (fn n - ψ)
  have hC_diff_tendsto : Tendsto C_diff atTop (𝓝 0) := by
    have hsem_t : ∀ (L : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (p q : ℕ),
        Tendsto (fun n : ℕ ↦ (L (fn n - ψ)).seminorm ℝ p q) atTop (𝓝 0) := fun L p q ↦ by
      have h0 := ((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (p, q)).continuousAt.tendsto
        |>.comp (L.continuous.continuousAt.tendsto.comp (by simpa using hfn_tendsto.sub_const ψ))
      simpa [Function.comp_def] using h0
    have hsem := hsem_t (ContinuousLinearMap.id ℂ _)
    have hdsem := hsem_t (SchwartzMap.derivCLM ℂ ℂ)
    dsimp only [C_diff]; simp_rw [schwartzMarchaudConst_def, marchaudDecayConst_def]
    rw [show (0 : ℝ) = (1 / |Real.Gamma (-s)|) * (4 * (2 * 0 + 2 * 0) / (1 - s) +
      (4 * 0 + 4 * 0) / s + 2 ^ (1 + s) * (4 * 0 + 4 * 0) * ∫ u : ℝ, (1 + |u|) ^ (-(2 - s)))
      by ring]
    exact tendsto_const_nhds.mul
      ((((tendsto_const_nhds.mul (hdsem 0 0)).add (tendsto_const_nhds.mul (hdsem 2 0))).const_mul
          4 |>.div_const _).add
        (((tendsto_const_nhds.mul (hsem 0 0)).add (tendsto_const_nhds.mul (hsem 3 0))).div_const
          _) |>.add
        (((tendsto_const_nhds.mul (hsem 0 0)).add (tendsto_const_nhds.mul (hsem 3 0))).const_mul
          _ |>.mul_const _))
  obtain ⟨K_unif, hK_unif⟩ := hC_diff_tendsto.isBoundedUnder_le
  obtain ⟨N_unif, hN_unif⟩ := eventually_atTop.mp hK_unif
  let K_bound : ℝ := max K_unif (∑ i ∈ Finset.range N_unif, |C_diff i|)
  have hC_le : ∀ n : ℕ, C_diff n ≤ K_bound := fun n ↦ by
    by_cases hn : N_unif ≤ n
    · exact (hN_unif n hn).trans (le_max_left _ _)
    · push Not at hn
      exact ((le_abs_self _).trans (Finset.single_le_sum (fun i _ ↦ abs_nonneg (C_diff i))
        (Finset.mem_range.mpr hn))).trans (le_max_right _ _)
  have hdiff_bound : ∀ n : ℕ, ∀ t : ℝ,
      ‖marchaudRightDeriv s (fn n) t - marchaudRightDeriv s ψ t‖ ≤
        C_diff n * (1 + |t|) ^ (-(1 + s)) := fun n t ↦ by
    have hlin : marchaudRightDeriv s (fn n) t - marchaudRightDeriv s ψ t =
        marchaudRightDeriv s (fn n - ψ) t := by
      obtain ⟨hi1, _, _⟩ := marchaudRightDeriv_schwartz_bound hs0 hs1 (fn n)
      obtain ⟨hi2, _, _⟩ := marchaudRightDeriv_schwartz_bound hs0 hs1 ψ
      simp only [marchaudRightDeriv_eq_integral_Ioi]
      rw [← mul_sub, ← integral_sub (hi1 t) (hi2 t)]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ by dsimp; ring
    rw [hlin]; exact (marchaudRightDeriv_schwartz_bound hs0 hs1 (fn n - ψ)).2.2 t
  have hψ_bound := (marchaudRightDeriv_schwartz_bound hs0 hs1 ψ).2.2
  let K_all : ℝ := M * (max K_bound 0 + schwartzMarchaudConst s ψ)
  have hlim_all : Tendsto
      (fun n : ℕ ↦ ∫ t : ℝ, (g t : ℂ) * marchaudRightDeriv s (fn n) t)
      atTop (𝓝 (∫ t : ℝ, (g t : ℂ) * marchaudRightDeriv s ψ t)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t : ℝ ↦ K_all * (1 + |t|) ^ (-(1 + s)))
      (fun n ↦ ((Complex.continuous_ofReal.comp hg_cont).mul
        (continuous_marchaudRightDeriv_schwartz hs0 hs1 (fn n))).aestronglyMeasurable)
      ((integrable_one_add_abs_rpow_neg (by linarith : 1 < 1 + s)).const_mul K_all)
      (fun n ↦ Filter.Eventually.of_forall fun t ↦ ?_)
      (Filter.Eventually.of_forall fun t ↦ tendsto_const_nhds.mul
        (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ hdiff_bound n t)
          (by simpa using hC_diff_tendsto.mul_const ((1 + |t|) ^ (-(1 + s)))))))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnorm_add : ‖marchaudRightDeriv s (fn n) t‖ ≤
        ‖marchaudRightDeriv s (fn n) t - marchaudRightDeriv s ψ t‖ +
          ‖marchaudRightDeriv s ψ t‖ := by
      simpa using norm_add_le (marchaudRightDeriv s (fn n) t - marchaudRightDeriv s ψ t)
        (marchaudRightDeriv s ψ t)
    have htri : ‖marchaudRightDeriv s (fn n) t‖ ≤
        (max K_bound 0 + schwartzMarchaudConst s ψ) * (1 + |t|) ^ (-(1 + s)) := by
      have h1 : C_diff n * (1 + |t|) ^ (-(1 + s)) ≤ max K_bound 0 * (1 + |t|) ^ (-(1 + s)) := by
        gcongr; exact (hC_le n).trans (le_max_left _ _)
      have h2 := hdiff_bound n t; have h3 := hψ_bound t
      linarith [show (max K_bound 0 + schwartzMarchaudConst s ψ) * (1 + |t|) ^ (-(1 + s)) =
        max K_bound 0 * (1 + |t|) ^ (-(1 + s)) +
          schwartzMarchaudConst s ψ * (1 + |t|) ^ (-(1 + s)) by ring]
    exact (mul_le_mul (hM t) htri (norm_nonneg _) hM0).trans_eq (by dsimp [K_all]; ring)
  rw [show (fun n : ℕ ↦ ∫ t : ℝ, (g t : ℂ) * marchaudRightDeriv s (fn n) t) = fun _ ↦ 0 from
    funext hfn_zero] at hlim_all
  exact tendsto_nhds_unique hlim_all tendsto_const_nhds

private lemma integral_fourierInv_eq_zero_of_tsupport_subset {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε) {g : ℝ → ℝ}
    (hg_holder : ∀ K : Set ℝ, IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ K, ∀ t₂ ∈ K, |g t₁ - g t₂| ≤ C * |t₁ - t₂| ^ min (s + ε) 1)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, |g t| ≤ M)
    (hg_eq : ∀ t : ℝ, marchaudLeftDeriv s g t = 0)
    (φ : 𝓢(ℝ, ℂ)) (hφ_supp : HasCompactSupport (φ : ℝ → ℂ))
    (hφ_zero : tsupport (φ : ℝ → ℂ) ⊆ ({0} : Set ℝ)ᶜ) :
    ∫ t : ℝ, (g t : ℂ) * (FourierTransform.fourierInv φ) t = 0 := by
  obtain ⟨hpos1, hpos_neg1⟩ := marchaudMultiplier_re_pos hs0 hs1
  have hm_ne : ∀ ρ : ℝ, ρ ≠ 0 → marchaudMultiplier s ρ ≠ 0 := by
    intro ρ hρ; rcases lt_or_gt_of_ne hρ with hneg | hpos
    · have hneg' : 0 < -ρ := neg_pos.mpr hneg
      have hsc := (marchaudMultiplier_scaling hs0 hs1 hneg').2; rw [neg_neg] at hsc; intro heq
      rw [hsc, mul_eq_zero, Complex.ofReal_eq_zero] at heq
      rcases heq with hr | hm
      · exact (Real.rpow_pos_of_pos hneg' s).ne' hr
      · rw [hm, Complex.zero_re] at hpos_neg1; exact lt_irrefl 0 hpos_neg1
    · have hsc := (marchaudMultiplier_scaling hs0 hs1 hpos).1
      intro heq; rw [hsc, mul_eq_zero, Complex.ofReal_eq_zero] at heq
      rcases heq with hr | hm
      · exact (Real.rpow_pos_of_pos hpos s).ne' hr
      · rw [hm, Complex.zero_re] at hpos1; exact lt_irrefl 0 hpos1
  have hm_smooth : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (marchaudMultiplier s) ({0} : Set ℝ)ᶜ := by
    intro ρ hρ; simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hρ
    rcases lt_or_gt_of_ne hρ with hneg | hpos
    · have hneg' : 0 < -ρ := neg_pos.mpr hneg
      have hev : marchaudMultiplier s =ᶠ[nhds ρ]
          fun x : ℝ ↦ (((-x) ^ s : ℝ) : ℂ) * marchaudMultiplier s (-1) := by
        filter_upwards [isOpen_Iio.mem_nhds hneg] with x hx
        have hsc := (marchaudMultiplier_scaling hs0 hs1 (neg_pos.mpr hx)).2; rwa [neg_neg] at hsc
      have hcd : ContDiffAt ℝ (↑(⊤ : ℕ∞))
          (fun x : ℝ ↦ (((-x) ^ s : ℝ) : ℂ) * marchaudMultiplier s (-1)) ρ :=
        contDiffAt_infty.mpr fun n ↦ ((Complex.ofRealCLM.contDiff.contDiffAt.comp ρ
          ((Real.contDiffAt_rpow_const (Or.inl hneg'.ne') (n := n)).comp ρ
            contDiff_neg.contDiffAt)).mul contDiffAt_const)
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hev : marchaudMultiplier s =ᶠ[nhds ρ]
          fun x : ℝ ↦ ((x ^ s : ℝ) : ℂ) * marchaudMultiplier s 1 := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with x hx
        exact (marchaudMultiplier_scaling hs0 hs1 hx).1
      have hcd : ContDiffAt ℝ (↑(⊤ : ℕ∞))
          (fun x : ℝ ↦ ((x ^ s : ℝ) : ℂ) * marchaudMultiplier s 1) ρ :=
        contDiffAt_infty.mpr fun n ↦ ((Complex.ofRealCLM.contDiff.contDiffAt.comp ρ
          (Real.contDiffAt_rpow_const (Or.inl hpos.ne') (n := n))).mul contDiffAt_const)
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  let θ_fn : ℝ → ℂ := fun ρ ↦ if ρ = 0 then 0 else φ ρ / marchaudMultiplier s ρ
  have hθ_supp : HasCompactSupport θ_fn :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun ρ hρ ↦ by
      simp only [Function.mem_support, θ_fn] at hρ
      split_ifs at hρ with h0
      · exact False.elim (hρ rfl)
      · exact subset_tsupport _ fun hφ0 ↦ hρ (by simp [hφ0])
  have hθ_diff : ContDiff ℝ (↑(⊤ : ℕ∞)) θ_fn := by
    rw [contDiff_iff_contDiffAt]; intro ρ; by_cases h0 : ρ = 0
    · subst h0
      have hnot_mem : (0 : ℝ) ∉ tsupport (φ : ℝ → ℂ) := fun hm ↦ hφ_zero hm rfl
      have hev : θ_fn =ᶠ[nhds (0 : ℝ)] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot_mem] with x hx
        simp [θ_fn, image_eq_zero_of_notMem_tsupport hx]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hev : θ_fn =ᶠ[nhds ρ] fun x : ℝ ↦ φ x * (marchaudMultiplier s x)⁻¹ := by
        filter_upwards [isOpen_compl_singleton.mem_nhds h0] with x (hx : x ≠ 0)
        simp [θ_fn, hx, div_eq_mul_inv]
      exact (((φ.smooth (↑(⊤ : ℕ∞))).contDiffAt).mul
        (((hm_smooth ρ h0).contDiffAt (isOpen_compl_singleton.mem_nhds h0)).inv
          (hm_ne ρ h0))).congr_of_eventuallyEq hev
  let θ : 𝓢(ℝ, ℂ) := hθ_supp.toSchwartzMap hθ_diff
  have hθ_mul : ∀ ρ : ℝ, marchaudMultiplier s ρ * θ ρ = φ ρ := fun ρ ↦ by
    by_cases h0 : ρ = 0
    · subst h0
      have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hφ_zero hm rfl
      have hθ0 : θ 0 = 0 := by simp [θ, θ_fn]
      rw [hφ0, hθ0, mul_zero]
    · have hθρ : θ ρ = φ ρ / marchaudMultiplier s ρ := by simp [θ, θ_fn, h0]
      rw [hθρ, mul_div_cancel₀ _ (hm_ne ρ h0)]
  let ψ : 𝓢(ℝ, ℂ) := FourierTransform.fourierInv θ
  have hmr_eq : (marchaudRightDeriv s ψ : ℝ → ℂ) = (FourierTransform.fourierInv φ : ℝ → ℂ) := by
    have hψ_f : 𝓕 (ψ : ℝ → ℂ) = (θ : ℝ → ℂ) := by
      rw [← SchwartzMap.fourier_coe]
      exact congrArg DFunLike.coe (FourierTransform.fourier_fourierInv_eq θ)
    have hf_mr : 𝓕 (marchaudRightDeriv s ψ) = (φ : ℝ → ℂ) := by
      ext ρ; rw [fourier_marchaudRightDeriv_eq hs0 hs1 ψ ρ, SchwartzMap.fourier_coe, hψ_f, hθ_mul ρ]
    have hinv := (continuous_marchaudRightDeriv_schwartz hs0 hs1 ψ).fourierInv_fourier_eq
      (integrable_marchaudRightDeriv_schwartz hs0 hs1 ψ) (hf_mr ▸ φ.integrable)
    rw [hf_mr] at hinv
    have h_eq : (marchaudRightDeriv s ψ : ℝ → ℂ) = 𝓕⁻ (φ : ℝ → ℂ) := hinv.symm
    ext t; exact (congrFun h_eq t).trans (congrFun (SchwartzMap.fourierInv_coe φ) t).symm
  change ∫ t : ℝ, (g t : ℂ) * (FourierTransform.fourierInv φ : ℝ → ℂ) t = 0
  rw [← hmr_eq]; exact integral_mul_marchaudRightDeriv_eq_zero hs0 hs1 hε hg_holder hM0 hM hg_eq ψ

private lemma integral_mul_deriv_eq_zero {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_holder : ∀ K : Set ℝ, IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ K, ∀ t₂ ∈ K, |g t₁ - g t₂| ≤ C * |t₁ - t₂| ^ min (s + ε) 1)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, |g t| ≤ M)
    (hg_eq : ∀ t : ℝ, marchaudLeftDeriv s g t = 0)
    {η : ℝ → ℝ} (hη_diff : ContDiff ℝ (↑(⊤ : ℕ∞)) η) (hη_supp : HasCompactSupport η) :
    ∫ t : ℝ, g t * deriv η t = 0 := by
  let ηC : 𝓢(ℝ, ℂ) := (hη_supp.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hη_diff)
  let dηC : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ ηC
  let Φ : 𝓢(ℝ, ℂ) := 𝓕 dηC
  have hdηC_eq : ∀ t : ℝ, dηC t = ((deriv η t : ℝ) : ℂ) := fun t ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hη_diff.differentiable (by simp) t).hasDerivAt).deriv
  have hΦ0 : Φ 0 = 0 := by
    rw [show Φ 0 = 𝓕 (dηC : ℝ → ℂ) 0 from rfl, Real.fourier_real_eq_integral_exp_smul]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, hdηC_eq]
    suffices hreal : ∫ t : ℝ, deriv η t = 0 by
      have hint_d : Integrable (deriv η) volume :=
        (hη_diff.continuous_deriv (by norm_cast)).integrable_of_hasCompactSupport hη_supp.deriv
      change ∫ t : ℝ, Complex.ofRealCLM (deriv η t) = 0
      rw [Complex.ofRealCLM.integral_comp_comm hint_d, hreal, map_zero]
    obtain ⟨R, hR⟩ := hη_supp.isCompact.isBounded.subset_ball (0 : ℝ)
    let R₀ : ℝ := max R 1
    have hR0_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hη_out : ∀ t : ℝ, R₀ ≤ |t| → η t = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have h1 := hR hm; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h1
        linarith [le_max_left R 1]
    have hd_out : ∀ t : ℝ, R₀ ≤ |t| → deriv η t = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have h1 := hR (tsupport_deriv_subset hm)
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h1; linarith [le_max_left R 1]
    have hset : (∫ t : ℝ, deriv η t) = ∫ t in Set.Ioc (-R₀) R₀, deriv η t := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with hle | hgt
      · exact hd_out t (by rw [abs_of_nonpos (by linarith)]; linarith)
      · exact hd_out t (by rw [abs_of_pos (by linarith)]; linarith)
    rw [hset, ← intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hη_diff.differentiable (by simp) t).hasDerivAt)
        ((hη_diff.continuous_deriv (by norm_cast)).intervalIntegrable _ _),
      hη_out R₀ (by rw [abs_of_pos hR0_pos]), hη_out (-R₀) (by rw [abs_neg, abs_of_pos hR0_pos]),
      sub_self]
  let cut : ℝ → 𝓢(ℝ, ℂ) := fun r ↦
    SchwartzMap.smulLeftCLM ℂ (fun ρ : ℝ ↦ (timeBump (r⁻¹ • ρ) : ℂ)) Φ
  have hcut_apply : ∀ {r : ℝ}, r ≠ 0 → ∀ x : ℝ, (cut r) x = (timeBump (r⁻¹ • x) : ℂ) • Φ x :=
    fun {r} hr x ↦ congr_fun (SchwartzMap.smulLeftCLM_apply (𝕜 := ℂ)
      (g := fun ρ : ℝ ↦ (timeBump (r⁻¹ • ρ) : ℂ))
      (hasTemperateGrowth_ofReal_timeBump_smul (inv_ne_zero hr)) Φ) x
  have hcut_eq : ∀ {δ R : ℝ}, 0 < δ → δ < 1 → 1 < R →
      ∫ t : ℝ, (g t : ℂ) * (𝓕⁻ (cut R)) t = ∫ t : ℝ, (g t : ℂ) * (𝓕⁻ (cut δ)) t := by
    intro δ R hδ _ hR1; let φ : 𝓢(ℝ, ℂ) := cut R - cut δ
    have hφ_supp : HasCompactSupport (φ : ℝ → ℂ) := by
      have heq : (φ : ℝ → ℂ) = fun ρ ↦
          (timeBump (R⁻¹ • ρ) : ℂ) • Φ ρ - (timeBump (δ⁻¹ • ρ) : ℂ) • Φ ρ :=
        funext fun ρ ↦ by simp only [φ, sub_apply, hcut_apply (by positivity : R ≠ 0),
          hcut_apply hδ.ne']
      rw [heq]
      exact ((timeBump.hasCompactSupport.comp_smul (inv_ne_zero (by positivity))).comp_left
        Complex.ofReal_zero).smul_right.sub
        (((timeBump.hasCompactSupport.comp_smul (inv_ne_zero hδ.ne')).comp_left
          Complex.ofReal_zero).smul_right)
    have hφ_zero : tsupport (φ : ℝ → ℂ) ⊆ ({0} : Set ℝ)ᶜ := by
      intro ρ hρ hρ0; simp only [Set.mem_singleton_iff] at hρ0; subst hρ0
      refine (notMem_tsupport_iff_eventuallyEq.mpr (Filter.eventuallyEq_of_mem
        (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ / 2)) fun x hx ↦ ?_)) hρ
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      have hxR : |R⁻¹ • x| ≤ 1 / 2 := by
        rw [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
        have : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1.le; nlinarith [abs_nonneg x]
      have hxδ : |δ⁻¹ • x| ≤ 1 / 2 := by
        rw [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hδ), inv_mul_le_iff₀ hδ]; linarith
      have htbR : timeBump (R⁻¹ • x) = 1 := timeCutoff_eq_one hxR
      have htbδ : timeBump (δ⁻¹ • x) = 1 := timeCutoff_eq_one hxδ
      change (cut R - cut δ) x = 0
      simp only [sub_apply, hcut_apply (by positivity : R ≠ 0), hcut_apply hδ.ne',
        htbR, htbδ, sub_self]
    have h0 := integral_fourierInv_eq_zero_of_tsupport_subset hs0 hs1 hε hg_holder hM0 hM hg_eq
      φ hφ_supp hφ_zero
    have hint_exp : ∀ (t : ℝ) (f : 𝓢(ℝ, ℂ)),
        Integrable (fun ρ : ℝ ↦ Real.fourierChar (inner ℝ ρ t) • (f : ℝ → ℂ) ρ) := fun t f ↦ by
      simp_rw [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
      exact f.integrable.norm.mono' (((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.mul continuous_id))).mul
          continuous_const)).mul f.continuous).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ρ ↦ by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hlin : (fun t : ℝ ↦ (g t : ℂ) * (FourierTransform.fourierInv φ) t) =
        fun t : ℝ ↦ (g t : ℂ) * (𝓕⁻ (cut R)) t - (g t : ℂ) * (𝓕⁻ (cut δ)) t := by
      ext t
      have hfi : ∀ s0 : 𝓢(ℝ, ℂ), (FourierTransform.fourierInv s0) t = 𝓕⁻ (s0 : ℝ → ℂ) t :=
        fun s0 ↦ congrFun (SchwartzMap.fourierInv_coe s0) t
      rw [hfi φ, hfi (cut R), hfi (cut δ), Real.fourierInv_eq, Real.fourierInv_eq,
        Real.fourierInv_eq, show (fun ρ : ℝ ↦ Real.fourierChar (inner ℝ ρ t) • (φ : ℝ → ℂ) ρ) =
          fun ρ ↦ Real.fourierChar (inner ℝ ρ t) • (cut R : ℝ → ℂ) ρ -
            Real.fourierChar (inner ℝ ρ t) • (cut δ : ℝ → ℂ) ρ from
          funext fun ρ ↦ by simp only [φ, sub_apply, smul_sub],
        integral_sub (hint_exp t (cut R)) (hint_exp t (cut δ)), mul_sub]
    rw [hlin, integral_sub (integrable_ofReal_mul_schwartz hg_cont hM _)
      (integrable_ofReal_mul_schwartz hg_cont hM _), sub_eq_zero] at h0
    exact h0
  let δ_seq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  have hδ_pos : ∀ k : ℕ, 0 < δ_seq k := fun k ↦ inv_pos.mpr (by positivity)
  have hδ_lt1 : ∀ k : ℕ, δ_seq k < 1 := fun k ↦
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hδ_tendsto : Tendsto δ_seq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Ψ : ℕ → 𝓢(ℝ, ℂ) := fun k ↦
    ((timeBump.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
      (f' := fun x : ℝ ↦ Φ (δ_seq k * x))).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp timeBump.contDiff).mul
        ((Φ.smooth ⊤).comp (contDiff_const.mul contDiff_id)))
  have hΨ_tendsto : Tendsto Ψ atTop (𝓝 0) := by
    rw [(schwartz_withSeminorms ℝ ℝ ℂ).tendsto_nhds]; rintro ⟨p, q⟩ ε₀ hε₀
    obtain ⟨A_b, hA_b0, hA_b⟩ := timeBump.hasCompactSupport.exists_bound_iteratedFDeriv
      (timeBump.contDiff (n := (⊤ : ℕ∞))) q
    let S_Φ : ℝ := ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * A_b * Φ.seminorm ℝ 0 (q - i)
    let C_0 : ℝ := A_b + 1
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.continuousAt_iff.mp Φ.continuous.continuousAt
      (ε₀ / (2 * C_0)) (by positivity)
    filter_upwards [hδ_tendsto.eventually (Iio_mem_nhds
      (lt_min (lt_min zero_lt_one hη₀_pos) (by positivity : 0 < ε₀ / (4 * (S_Φ + 1)))))]
      with k hk
    have hk1 : δ_seq k < 1 := lt_of_lt_of_le hk ((min_le_left _ _).trans (min_le_left _ _))
    have hkη : δ_seq k < η₀ := lt_of_lt_of_le hk ((min_le_left _ _).trans (min_le_right _ _))
    have hkε : δ_seq k < ε₀ / (4 * (S_Φ + 1)) := lt_of_lt_of_le hk (min_le_right _ _)
    change schwartzSeminormFamily ℝ ℝ ℂ (p, q) (Ψ k - 0) < ε₀; rw [sub_zero]
    refine lt_of_le_of_lt
      (SchwartzMap.seminorm_le_bound ℝ p q (Ψ k) (by positivity) fun u ↦ ?_)
      (by linarith : 3 * ε₀ / 4 < ε₀)
    by_cases hu : 1 < |u|
    · have hnot_supp : u ∉ tsupport (timeBump : ℝ → ℝ) := fun hm ↦ by
        have h1 : tsupport (timeBump : ℝ → ℝ) ⊆ Metric.closedBall (0 : ℝ) 1 :=
          closure_minimal (fun z hz ↦ by
            rw [Function.mem_support] at hz; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
            by_contra hgt; push Not at hgt; exact hz (timeCutoff_eq_zero hgt.le))
            Metric.isClosed_closedBall
        have hmem := h1 hm; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem; linarith
      have hev0 : (Ψ k : ℝ → ℂ) =ᶠ[nhds u] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot_supp] with x hx
        have hx0 : (timeBump x : ℝ) = 0 := image_eq_zero_of_notMem_tsupport hx
        change ((timeBump x : ℝ) : ℂ) * Φ (δ_seq k * x) = 0; rw [hx0, Complex.ofReal_zero, zero_mul]
      have h0 : iteratedFDeriv ℝ q (Ψ k) u = 0 := by
        rw [(hev0.iteratedFDeriv ℝ q).eq_of_nhds]
        by_cases hq : q = 0
        · subst hq; ext; rw [iteratedFDeriv_zero_apply]; rfl
        · exact congrFun (iteratedFDeriv_const_of_ne hq (0 : ℂ)) u
      rw [h0, norm_zero, mul_zero]; positivity
    · push Not at hu
      have hup : ‖u‖ ^ p ≤ 1 := pow_le_one₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hu)
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (g := fun x : ℝ ↦ Φ (δ_seq k * x))
        (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) (n := q) (Complex.ofRealCLM.contDiff.comp timeBump.contDiff)
        ((Φ.smooth ⊤).comp (contDiff_const.mul contDiff_id)) u (mod_cast le_top)
      have hb_cast : ∀ i ≤ q, ‖iteratedFDeriv ℝ i (fun x : ℝ ↦ (timeBump x : ℂ)) u‖ ≤ A_b :=
        fun i hi ↦ by
          have heq : (fun x : ℝ ↦ (timeBump x : ℂ)) = Complex.ofRealLI ∘ timeBump := rfl
          rw [heq, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
            (timeBump.contDiffAt (n := (⊤ : ℕ∞))) (mod_cast le_top)]
          exact hA_b i hi u
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        norm_iteratedFDeriv_zero] at hleib
      have htail_sum : (∑ i ∈ Finset.range q, (q.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun x : ℝ ↦ (timeBump x : ℂ)) u‖ *
            ‖iteratedFDeriv ℝ (q - i) (fun x : ℝ ↦ Φ (δ_seq k * x)) u‖) ≤ δ_seq k * S_Φ := by
        calc _ ≤ ∑ i ∈ Finset.range q, (q.choose i : ℝ) * A_b *
                (δ_seq k * Φ.seminorm ℝ 0 (q - i)) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hiq : i < q := Finset.mem_range.mp hi
              have hder : ‖iteratedFDeriv ℝ (q - i) (fun x : ℝ ↦ Φ (δ_seq k * x)) u‖ ≤
                  δ_seq k * Φ.seminorm ℝ 0 (q - i) := by
                have hfn : (fun x : ℝ ↦ Φ (δ_seq k * x)) = fun x : ℝ ↦ Φ (δ_seq k • x) := rfl
                rw [hfn, iteratedFDeriv_comp_const_smul (δ_seq k) (Φ.smooth (q - i)), norm_smul,
                  norm_pow, Real.norm_of_nonneg (hδ_pos k).le]
                have hsem := Φ.le_seminorm ℝ 0 (q - i) (δ_seq k • u)
                simp only [pow_zero, one_mul] at hsem
                have hpow_le : δ_seq k ^ (q - i) ≤ δ_seq k := by
                  simpa using pow_le_pow_of_le_one (hδ_pos k).le hk1.le (by omega : 1 ≤ q - i)
                exact mul_le_mul hpow_le hsem (norm_nonneg _) (hδ_pos k).le
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hb_cast i hiq.le) (by positivity))
                hder (norm_nonneg _) (by positivity)
          _ ≤ δ_seq k * S_Φ := by
              dsimp [S_Φ]; rw [Finset.mul_sum]
              exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ q))
                fun _ _ _ ↦ by positivity).trans_eq' (Finset.sum_congr rfl fun _ _ ↦ by ring)
      have hlast_term : ‖iteratedFDeriv ℝ q (fun x : ℝ ↦ (timeBump x : ℂ)) u‖ *
            ‖Φ (δ_seq k * u)‖ ≤ C_0 * (ε₀ / (2 * C_0)) := by
        have hdist : dist (δ_seq k * u) 0 < η₀ := by
          rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (hδ_pos k)]
          exact (mul_le_of_le_one_right (hδ_pos k).le hu).trans_lt hkη
        have h1 := hη₀ hdist; rw [dist_eq_norm, hΦ0, sub_zero] at h1
        exact mul_le_mul ((hb_cast q le_rfl).trans (le_add_of_nonneg_right zero_le_one))
          h1.le (norm_nonneg _) (by positivity)
      have hS_Φ : 0 ≤ S_Φ := Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hA_b0) (apply_nonneg _ _)
      have h1 : δ_seq k * S_Φ ≤ ε₀ / 4 :=
        (mul_le_mul_of_nonneg_right hkε.le hS_Φ).trans (by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [hS_Φ, hε₀])
      have h2 : C_0 * (ε₀ / (2 * C_0)) = ε₀ / 2 := by
        field_simp [(by positivity : (0 : ℝ) < C_0).ne']
      have hnorm_q : ‖iteratedFDeriv ℝ q (Ψ k) u‖ ≤ 3 * ε₀ / 4 := by
        have hcomp_eq : (fun x : ℝ ↦ (timeBump x : ℂ)) = Complex.ofRealCLM ∘ timeBump := rfl
        have hsum_le : ‖iteratedFDeriv ℝ q ((Complex.ofRealCLM ∘ timeBump) *
            fun x ↦ Φ (δ_seq k * x)) u‖ ≤ δ_seq k * S_Φ + C_0 * (ε₀ / (2 * C_0)) :=
          hleib.trans (add_le_add (by simpa only [← hcomp_eq] using htail_sum)
            (by simpa only [← hcomp_eq] using hlast_term))
        exact hsum_le.trans (by linarith)
      exact (mul_le_mul_of_nonneg_right hup (norm_nonneg _)).trans (by linarith)
  have hB_lim : Tendsto (fun k : ℕ ↦ ∫ t : ℝ, (g t : ℂ) * (𝓕⁻ (cut (δ_seq k))) t)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hL1_lim : Tendsto (fun k : ℕ ↦ ∫ y : ℝ, ‖(𝓕⁻ (Ψ k)) y‖) atTop (𝓝 0) := by
      have h0 := (continuous_norm.comp ((SchwartzMap.toLpCLM ℂ (E := ℝ) (F := ℂ) 1).continuous.comp
        ContinuousFourierInv.continuous_fourierInv)).continuousAt.tendsto.comp hΨ_tendsto
      simp only [Function.comp_def, SchwartzMap.toLpCLM_apply, SchwartzMap.norm_toLp_one] at h0
      have hzero_rhs : (∫ x : ℝ, ‖(𝓕⁻ (0 : 𝓢(ℝ, ℂ))) x‖) = 0 := by simp
      rwa [hzero_rhs] at h0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hL1_lim.const_mul M)
    set δ : ℝ := δ_seq k; have hδ : 0 < δ := hδ_pos k
    have hmp := scale_measurePreserving hδ
    have hemb : MeasurableEmbedding (fun u : ℝ ↦ δ • u) :=
      (Homeomorph.smulOfNeZero δ hδ.ne').measurableEmbedding
    have hfinv_scale : ∀ t : ℝ, (𝓕⁻ (cut δ)) t = (δ : ℂ) * (𝓕⁻ (Ψ k)) (δ * t) := fun t ↦ by
      rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
        Real.fourierInv_eq, Real.fourierInv_eq]
      simp_rw [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
      have hcomp := hmp.integral_comp hemb
        (fun ρ : ℝ ↦ Complex.exp (↑(2 * Real.pi * (t * ρ)) * Complex.I) • (cut δ : ℝ → ℂ) ρ)
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hδ.le),
        Complex.real_smul] at hcomp
      change (∫ ρ : ℝ, Complex.exp (↑(2 * Real.pi * (t * ρ)) * Complex.I) • (cut δ : ℝ → ℂ) ρ) =
        (δ : ℂ) * ∫ u : ℝ, Complex.exp (↑(2 * Real.pi * (δ * t * u)) * Complex.I) • (Ψ k : ℝ → ℂ) u
      have hcomp' : (∫ ρ : ℝ,
            Complex.exp (↑(2 * Real.pi * (t * ρ)) * Complex.I) • (cut δ : ℝ → ℂ) ρ) =
          (δ : ℂ) * ∫ u : ℝ,
            Complex.exp (↑(2 * Real.pi * (t * (δ • u))) * Complex.I) • (cut δ : ℝ → ℂ) (δ • u) := by
        rw [hcomp, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hδ.ne',
          Complex.ofReal_one, one_mul]
      rw [hcomp']; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      have hΨu : (Ψ k : ℝ → ℂ) u = (timeBump u : ℂ) * Φ (δ * u) := rfl
      dsimp only; rw [hΨu, hcut_apply hδ.ne']; simp only [smul_eq_mul, inv_mul_cancel_left₀ hδ.ne']
      congr 2; push_cast; ring
    have hint_scale : (∫ t : ℝ, (g t : ℂ) * (𝓕⁻ (cut δ)) t) =
        ∫ y : ℝ, (g (δ⁻¹ * y) : ℂ) * (𝓕⁻ (Ψ k)) y := by
      simp_rw [hfinv_scale]
      have hcomp2 := hmp.integral_comp hemb (fun y : ℝ ↦ (g (δ⁻¹ * y) : ℂ) * (𝓕⁻ (Ψ k)) y)
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hδ.le)] at hcomp2
      have hstep : (∫ y : ℝ, (g (δ⁻¹ * y) : ℂ) * (𝓕⁻ (Ψ k)) y) =
          (δ : ℂ) * ∫ u : ℝ, (g (δ⁻¹ * (δ • u)) : ℂ) * (𝓕⁻ (Ψ k)) (δ • u) := by
        calc (∫ y : ℝ, (g (δ⁻¹ * y) : ℂ) * (𝓕⁻ (Ψ k)) y)
            = (δ : ℂ) * ((δ⁻¹ : ℝ) • ∫ y : ℝ, (g (δ⁻¹ * y) : ℂ) * (𝓕⁻ (Ψ k)) y) := by
              rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hδ.ne',
                Complex.ofReal_one, one_mul]
          _ = (δ : ℂ) * ∫ u : ℝ, (g (δ⁻¹ * (δ • u)) : ℂ) * (𝓕⁻ (Ψ k)) (δ • u) := by rw [← hcomp2]
      rw [hstep, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      simp only [smul_eq_mul, inv_mul_cancel_left₀ hδ.ne']; ring
    rw [hint_scale]
    have hm : Measurable (fun y : ℝ ↦ (g (δ⁻¹ * y) : ℂ) * (𝓕⁻ (Ψ k)) y) :=
      (((Complex.continuous_ofReal.comp hg_cont).comp
        (continuous_const.mul continuous_id)).mul (𝓕⁻ (Ψ k)).continuous).measurable
    have hint_dom : Integrable (fun y : ℝ ↦ (g (δ⁻¹ * y) : ℂ) * (𝓕⁻ (Ψ k)) y) :=
      ((𝓕⁻ (Ψ k)).integrable.norm.const_mul M).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    calc ‖∫ y : ℝ, (g (δ⁻¹ * y) : ℂ) * (𝓕⁻ (Ψ k)) y‖
        ≤ ∫ y : ℝ, ‖(g (δ⁻¹ * y) : ℂ) * (𝓕⁻ (Ψ k)) y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, M * ‖(𝓕⁻ (Ψ k)) y‖ :=
          integral_mono hint_dom.norm ((𝓕⁻ (Ψ k)).integrable.norm.const_mul M) fun y ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
      _ = M * ∫ y : ℝ, ‖(𝓕⁻ (Ψ k)) y‖ := integral_const_mul _ _
  have hA_zero : ∀ {R : ℝ}, 1 < R → ∫ t : ℝ, (g t : ℂ) * (𝓕⁻ (cut R)) t = 0 := fun {R} hR1 ↦
    tendsto_nhds_unique tendsto_const_nhds
      (hB_lim.congr fun k ↦ (hcut_eq (hδ_pos k) (hδ_lt1 k) hR1).symm)
  let R_seq : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
  have hcutR_tendsto : Tendsto (fun k : ℕ ↦ cut (R_seq k)) atTop (𝓝 Φ) := by
    have hinv_tendsto : Tendsto (fun k : ℕ ↦ (R_seq k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine ((SchwartzMap.tendsto_smulLeftCLM_comp_smul (φ := (timeBump : ℝ → ℝ))
      (timeBump.contDiff (n := (⊤ : ℕ∞))) timeBump.hasCompactSupport
      timeBump.eventuallyEq_one Φ).comp hinv_tendsto).congr fun k ↦ ?_
    ext ρ
    have hg1 : (fun x : ℝ ↦ (timeBump ((R_seq k)⁻¹ • x) : ℝ)).HasTemperateGrowth :=
      (timeBump.hasCompactSupport.comp_smul (inv_ne_zero (by positivity))).hasTemperateGrowth
        (timeBump.contDiff.comp (contDiff_const_smul _))
    have hg2 : (fun x : ℝ ↦ (timeBump ((R_seq k)⁻¹ • x) : ℂ)).HasTemperateGrowth :=
      hasTemperateGrowth_ofReal_timeBump_smul (inv_ne_zero (by positivity))
    change (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ timeBump ((R_seq k)⁻¹ • x)) Φ) ρ =
      cut (R_seq k) ρ
    rw [SchwartzMap.smulLeftCLM_apply_apply hg1, SchwartzMap.smulLeftCLM_apply_apply hg2]
    exact (smul_eq_mul _ _).symm
  have hdηC_lim := integral_ofReal_mul_fourierInv_tendsto hg_cont hM hcutR_tendsto
  rw [FourierTransform.fourierInv_fourier_eq dηC] at hdηC_lim
  have hlim0 : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (𝓝 (∫ t : ℝ, (g t : ℂ) * dηC t)) :=
    hdηC_lim.congr fun k ↦ hA_zero (by dsimp [R_seq]; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hre_zero := congrArg Complex.reCLM (tendsto_nhds_unique hlim0 tendsto_const_nhds).symm
  rw [← Complex.reCLM.integral_comp_comm (integrable_ofReal_mul_schwartz hg_cont hM dηC),
    map_zero] at hre_zero
  exact (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
    simp [hdηC_eq t, Complex.reCLM_apply])).trans hre_zero.symm

/-- Liouville theorem for the one-dimensional left Marchaud fractional derivative (Section 4.2):
any bounded, locally $(s+\epsilon)$-Hölder function $g : \mathbb{R} \to \mathbb{R}$ satisfying
$D_{\mathrm{left}}^s g(t) = 0$ for all $t \in \mathbb{R}$ is constant. -/
theorem liouville_marchaudLeftDeriv_zero {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    {g : ℝ → ℝ}
    (hg_holder : ∀ K : Set ℝ, IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ K, ∀ t₂ ∈ K, |g t₁ - g t₂| ≤ C * |t₁ - t₂| ^ min (s + ε) 1)
    (hg_bdd : ∃ M : ℝ, ∀ t : ℝ, |g t| ≤ M)
    (hg_eq : ∀ t : ℝ, marchaudLeftDeriv s g t = 0) :
    ∃ C : ℝ, ∀ t : ℝ, g t = C := by
  obtain ⟨M_raw, hM_raw⟩ := hg_bdd
  let M : ℝ := max M_raw 0
  have hM : ∀ t : ℝ, |g t| ≤ M := fun t ↦ (hM_raw t).trans (le_max_left _ _)
  have hg_cont : Continuous g :=
    continuous_of_holderOn_compact (lt_min (by positivity) zero_lt_one) hg_holder
  let c_bump : ℝ := ∫ u : ℝ, (timeBump u : ℝ)
  have htb_int : Integrable (fun u : ℝ ↦ (timeBump u : ℝ)) :=
    (timeBump.contDiff (n := 0)).continuous.integrable_of_hasCompactSupport
      timeBump.hasCompactSupport
  have hc_pos : 0 < c_bump := by
    have h1 : (1 : ℝ) ≤ ∫ u in Set.Icc (-1 / 2 : ℝ) (1 / 2), (timeBump u : ℝ) := by
      have hconst : (∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ)) = 1 := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; norm_num
      conv_lhs => rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        htb_int.integrableOn measurableSet_Icc fun u hu ↦ ?_
      have hmem := Set.mem_Icc.mp hu
      have htb : timeBump u = 1 :=
        timeCutoff_eq_one (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
      rw [htb]
    dsimp [c_bump]; rw [← setIntegral_univ]
    exact lt_of_lt_of_le zero_lt_one (h1.trans (setIntegral_mono_set htb_int.integrableOn
      (Filter.Eventually.of_forall fun _ ↦ timeBump.nonneg) (ae_of_all _ (Set.subset_univ _))))
  have h_lt_eq : ∀ {a b : ℝ}, a < b → g a = g b := by
    intro a b hab
    let ρ : ℝ → ℝ → ℝ := fun r x ↦ (c_bump * r)⁻¹ * timeBump (r⁻¹ • x)
    have hρ_int : ∀ {r : ℝ}, 0 < r → ∫ x : ℝ, ρ r x = 1 := fun {r} hr ↦ by
      have hcomp := (scale_measurePreserving hr).integral_comp
        (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding
        (fun x : ℝ ↦ (timeBump (r⁻¹ • x) : ℝ))
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le), smul_eq_mul,
        show (∫ u : ℝ, (timeBump (r⁻¹ • (r • u)) : ℝ)) = c_bump from
          integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
            simp [smul_eq_mul, inv_mul_cancel_left₀ hr.ne'])] at hcomp
      dsimp [ρ]; rw [integral_const_mul]
      have htb_r : (∫ x : ℝ, (timeBump (r⁻¹ • x) : ℝ)) = r * c_bump := by
        calc ∫ x : ℝ, (timeBump (r⁻¹ • x) : ℝ)
            = r * (r⁻¹ * ∫ x : ℝ, (timeBump (r⁻¹ • x) : ℝ)) := by field_simp [hr.ne']
          _ = r * c_bump := by rw [← hcomp]
      change (c_bump * r)⁻¹ * ∫ x : ℝ, (timeBump (r⁻¹ • x) : ℝ) = 1
      rw [htb_r]; field_simp [hc_pos.ne', hr.ne']
    have hρ_out : ∀ {r x : ℝ}, 0 < r → r ≤ |x| → ρ r x = 0 := fun {r x} hr hx ↦ by
      have h1 : 1 ≤ |r⁻¹ * x| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr), one_le_inv_mul₀ hr]; exact hx
      have htb : timeBump (r⁻¹ * x) = 0 := timeCutoff_eq_zero h1
      dsimp [ρ]; rw [htb, mul_zero]
    have hρ_nonneg : ∀ {r x : ℝ}, 0 < r → 0 ≤ ρ r x := fun {r x} hr ↦
      mul_nonneg (inv_nonneg.mpr (mul_nonneg hc_pos.le hr.le)) timeBump.nonneg
    have hρ_contDiff : ∀ {r : ℝ}, 0 < r → ContDiff ℝ (↑(⊤ : ℕ∞)) (ρ r) := fun {r} _ ↦
      contDiff_const.mul ((timeBump.contDiff (n := ⊤)).comp (contDiff_const_smul r⁻¹))
    have hρ_supp : ∀ {r : ℝ}, 0 < r → HasCompactSupport (ρ r) := fun {r} hr ↦ by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r)) ?_
      intro x hx; rw [Function.mem_support] at hx; by_contra hnot
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      exact hx (hρ_out hr (by
        rcases hnot with hlt | hgt
        · exact (le_abs_self (-x)).trans' (by linarith) |>.trans (abs_neg x).le
        · exact hgt.le.trans (le_abs_self x)))
    have hρ_shift_int : ∀ {r c : ℝ}, 0 < r → ∫ t : ℝ, ρ r (t - c) = 1 := fun {r c} hr ↦ by
      rw [integral_sub_right_eq_self (fun t ↦ ρ r t) c]; exact hρ_int hr
    have hρ_mul_int : ∀ {r c : ℝ} {φ : ℝ → ℝ}, 0 < r → Continuous φ →
        Integrable (fun t : ℝ ↦ φ t * ρ r (t - c)) := fun {r c φ} hr hφ ↦
      (hφ.mul ((hρ_contDiff hr).continuous.comp
        (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
        (((hρ_supp hr).comp_homeomorph (Homeomorph.subRight c)).mul_left)
    have h_moll_eq : ∀ {r : ℝ}, 0 < r →
        ∫ t : ℝ, g t * ρ r (t - a) = ∫ t : ℝ, g t * ρ r (t - b) := by
      intro r hr; let f : ℝ → ℝ := fun x ↦ ρ r (x - a) - ρ r (x - b)
      have hf_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) f :=
        ((hρ_contDiff hr).comp (contDiff_id.sub contDiff_const)).sub
          ((hρ_contDiff hr).comp (contDiff_id.sub contDiff_const))
      have hf_supp : HasCompactSupport f :=
        ((hρ_supp hr).comp_homeomorph (Homeomorph.subRight a)).sub
          ((hρ_supp hr).comp_homeomorph (Homeomorph.subRight b))
      have hf_int_zero : ∫ x : ℝ, f x = 0 := by
        have h1 : (∫ x : ℝ, f x) = (∫ x : ℝ, (1 : ℝ) * ρ r (x - a)) -
            ∫ x : ℝ, (1 : ℝ) * ρ r (x - b) := by
          rw [← integral_sub (hρ_mul_int hr continuous_const) (hρ_mul_int hr continuous_const)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp [f]; ring
        simpa [hρ_shift_int hr] using h1
      have hf_zero_outside : ∀ {x : ℝ}, x ≤ a - r ∨ b + r ≤ x → f x = 0 := fun {x} hx ↦ by
        dsimp [f]
        have hxa : r ≤ |x - a| := by
          rcases hx with hle | hge
          · exact (by linarith : r ≤ -(x - a)).trans (neg_le_abs _)
          · exact (by linarith : r ≤ x - a).trans (le_abs_self _)
        have hxb : r ≤ |x - b| := by
          rcases hx with hle | hge
          · exact (by linarith : r ≤ -(x - b)).trans (neg_le_abs _)
          · exact (by linarith : r ≤ x - b).trans (le_abs_self _)
        rw [hρ_out hr hxa, hρ_out hr hxb, sub_self]
      let η : ℝ → ℝ := fun t ↦ ∫ x in (a - r)..t, f x
      have hη_deriv : ∀ t : ℝ, HasDerivAt η (f t) t := fun t ↦
        intervalIntegral.integral_hasDerivAt_right (hf_cd.continuous.intervalIntegrable _ _)
          (hf_cd.continuous.stronglyMeasurableAtFilter _ _) hf_cd.continuous.continuousAt
      have hderiv_eq : deriv η = f := funext fun t ↦ (hη_deriv t).deriv
      have hη_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) η :=
        contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hη_deriv t).differentiableAt, hderiv_eq ▸ hf_cd⟩
      have hη_supp : HasCompactSupport η := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := a - r) (b := b + r)) ?_
        intro t ht; rw [Function.mem_support] at ht; by_contra hnot
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot; apply ht
        rcases hnot with hlt | hgt
        · dsimp [η]
          rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
            rw [Set.uIcc_of_ge hlt.le, Set.mem_Icc] at hx; exact hf_zero_outside (Or.inl hx.2)]
          exact intervalIntegral.integral_zero
        · have hle_t : a - r ≤ t := by linarith
          have hi : Integrable f := hf_cd.continuous.integrable_of_hasCompactSupport hf_supp
          have h1 : (∫ x : ℝ, f x) = (∫ x in Set.Iic t, f x) + (∫ x in Set.Ioi t, f x) := by
            rw [← Set.compl_Iic]; exact (integral_add_compl measurableSet_Iic hi).symm
          have h2 : (∫ x in Set.Iic t, f x) =
              (∫ x in Set.Iic (a - r), f x) + (∫ x in Set.Ioc (a - r) t, f x) := by
            rw [← Set.Iic_union_Ioc_eq_Iic hle_t, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
              measurableSet_Ioc hi.integrableOn hi.integrableOn]
          have hz1 : (∫ x in Set.Iic (a - r), f x) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hf_zero_outside (Or.inl hx)
          have hz3 : (∫ x in Set.Ioi t, f x) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
              hf_zero_outside (Or.inr (hgt.le.trans (le_of_lt hx)))
          dsimp [η]; rw [intervalIntegral.integral_of_le hle_t]; linarith
      have h0 := integral_mul_deriv_eq_zero hs0 hs1 hε hg_cont hg_holder
        (le_max_right _ _) hM hg_eq hη_cd hη_supp
      rw [hderiv_eq] at h0
      have hsub_eq : (∫ t : ℝ, g t * f t) =
          (∫ t : ℝ, g t * ρ r (t - a)) - (∫ t : ℝ, g t * ρ r (t - b)) := by
        rw [← integral_sub (hρ_mul_int hr hg_cont) (hρ_mul_int hr hg_cont)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp [f]; ring)
      linarith
    have h_moll_approx : ∀ c : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 →
        |(∫ t : ℝ, g t * ρ r (t - c)) - g c| ≤ C * r ^ min (s + ε) 1 := by
      intro c; obtain ⟨C, hC0, hC⟩ := hg_holder (Set.Icc (c - 1) (c + 1)) isCompact_Icc
      refine ⟨C, hC0, fun {r} hr0 hr1 ↦ ?_⟩
      have hi1 := hρ_mul_int (c := c) hr0 hg_cont
      have hi2 := hρ_mul_int (c := c) hr0 (continuous_const (y := g c))
      rw [show g c = ∫ t : ℝ, g c * ρ r (t - c) by
        rw [integral_const_mul, hρ_shift_int hr0, mul_one], ← integral_sub hi1 hi2]
      calc ‖∫ t : ℝ, (g t * ρ r (t - c) - g c * ρ r (t - c))‖
          ≤ ∫ t : ℝ, ‖g t * ρ r (t - c) - g c * ρ r (t - c)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, (C * r ^ min (s + ε) 1) * ρ r (t - c) :=
            integral_mono (hi1.sub hi2).norm (hρ_mul_int hr0 continuous_const) fun t ↦ by
              rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg hr0)]
              by_cases htc : |t - c| ≤ r
              · have hmem1 : t ∈ Set.Icc (c - 1) (c + 1) := by
                  have := abs_le.mp (htc.trans hr1); exact ⟨by linarith, by linarith⟩
                have hpow : r ^ min (s + ε) 1 ≥ |t - c| ^ min (s + ε) 1 :=
                  Real.rpow_le_rpow (abs_nonneg _) htc (le_min (by positivity) zero_le_one)
                exact mul_le_mul_of_nonneg_right
                  ((hC t hmem1 c ⟨by linarith, by linarith⟩).trans
                    (mul_le_mul_of_nonneg_left hpow hC0)) (hρ_nonneg hr0)
              · push Not at htc; rw [hρ_out hr0 htc.le, mul_zero, mul_zero]
        _ = C * r ^ min (s + ε) 1 := by rw [integral_const_mul, hρ_shift_int hr0, mul_one]
    obtain ⟨Ca, _, hCa⟩ := h_moll_approx a; obtain ⟨Cb, _, hCb⟩ := h_moll_approx b
    have hdiff_le : ∀ {r : ℝ}, 0 < r → r ≤ 1 → |g a - g b| ≤ (Ca + Cb) * r ^ min (s + ε) 1 := by
      intro r hr0 hr1; have h1 := hCa hr0 hr1; have h2 := hCb hr0 hr1
      have hsub_eq : g a - g b =
          ((∫ t : ℝ, g t * ρ r (t - b)) - g b) - ((∫ t : ℝ, g t * ρ r (t - a)) - g a) := by
        rw [h_moll_eq hr0]; set I := ∫ t : ℝ, g t * ρ r (t - b); ring
      linarith [(congrArg abs hsub_eq).trans_le (abs_sub _ _)]
    have hβ_pos : 0 < min (s + ε) 1 := lt_min (by positivity) zero_lt_one
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (Ca + Cb) * ((1 / (k + 1 : ℝ)) ^ min (s + ε) 1))
        Filter.atTop (nhds 0) := by
      simpa [Real.zero_rpow hβ_pos.ne'] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const (Or.inr hβ_pos.le)).const_mul
          (Ca + Cb)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
      fun k ↦ hdiff_le (by positivity) (by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])))
  refine ⟨g 0, fun t ↦ ?_⟩
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · exact h_lt_eq hlt
  · rfl
  · exact (h_lt_eq hgt).symm

/-- **Theorem 1.4 (`\label{Liouville}`, Section 4.2)**: Any bounded solution
$u \in C^{2s+\epsilon, s+\epsilon}_{x,t,\mathrm{loc}}(\mathbb{R}^n \times \mathbb{R})$ of
$(\partial_t - \Delta)^s u = 0$ on $\mathbb{R}^n \times \mathbb{R}$ is constant. -/
theorem liouville_wholeSpace {n : ℕ} {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_loc : IsParabolicHolderLoc n (s + ε) Set.univ Set.univ u)
    (hu_bdd : ∃ M : ℝ, ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), |u x t| ≤ M)
    (hu_eq : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      fractionalHeatOp n s u x t = 0) :
    ∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), u x t = C := by
  have htime : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), u x t = u 0 t :=
    liouville_depends_only_on_time hs0 hs1 hε hu_loc hu_bdd hu_eq
  let g : ℝ → ℝ := fun t ↦ u 0 t
  have hg_holder : ∀ K : Set ℝ, IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t₁ ∈ K, ∀ t₂ ∈ K, |g t₁ - g t₂| ≤ C * |t₁ - t₂| ^ min (s + ε) 1 :=
    fun K hK ↦ holderOn_compact_of_isParabolicHolderLoc (by positivity) hu_loc 0 hK
  obtain ⟨M, hM⟩ := hu_bdd
  have hg_bdd : ∃ M' : ℝ, ∀ t : ℝ, |g t| ≤ M' := ⟨M, fun t ↦ hM 0 t⟩
  have hg_eq : ∀ t : ℝ, marchaudLeftDeriv s g t = 0 := by
    intro t
    have hu_fun : u = fun _ τ ↦ g τ := by ext x τ; exact htime x τ
    have h0 := hu_eq 0 t
    rw [hu_fun, fractionalHeatOp_time_only n s g 0 t] at h0
    exact h0
  obtain ⟨C, hC⟩ := liouville_marchaudLeftDeriv_zero hs0 hs1 hε hg_holder hg_bdd hg_eq
  exact ⟨C, fun x t ↦ (htime x t).trans (hC t)⟩

end Papers.arxiv_2306_11554

end
