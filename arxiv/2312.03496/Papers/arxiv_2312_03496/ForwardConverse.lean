module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kent-Andre Mardal, Jarle Sogn, Marius
   Zeinhofer, "Variational Formulations of the Strong Formulation -- Forward and Inverse
   Modeling using Isogeometric Analysis and Physics-Informed Networks", arXiv:2312.03496,
   https://arxiv.org/abs/2312.03496. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03496.ForwardProblem

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball

/-!
# Forward Variational-to-Strong Boundary Converse and Ball Witness (`arXiv:2312.03496`, §2)

This module completes the formalization of Section 2 (Theorem 1) of Mardal–Sogn–Zeinhofer
(`arXiv:2312.03496`) building on `Papers.arxiv_2312_03496.ForwardProblem` under standard Lean
axioms:

1. **Full variational-to-strong boundary converse (`\label{L1strong2Alt}`,
   Theorem 1)**:
   - Local `C²` reduced-boundary regularity predicate `HasLocalC2ReducedBoundary`.
   - Pointwise natural Laplacian boundary condition `-Δ u = f` on `∂* Ω`
     (`isForwardStrong_laplacian_bdy_of_variational`).
   - Pointwise natural Robin boundary condition `α² u - ∂_n Δ u = α² g + ∂_n f` on `∂* Ω`
     (`isForwardStrong_robin_bdy_of_variational`).
   - Full variational-to-strong converse (`isForwardStrong_of_variational`) and bidirectional
     equivalence (`isForwardVariational_iff_strong`).
2. **Non-vacuity witness on Euclidean balls**:
   - Locally finite perimeter (`hasLocallyFinitePerimeterOn_ball`), reduced-boundary
     identification `∂* B(c, R) = S(c, R)` (`reducedBoundary_ball_eq_sphere`), outward normal
     formula (`outerNormal_ball_eq_of_mem_sphere`), and local `C²` reduced-boundary regularity
     (`hasLocalC2ReducedBoundary_ball`).

## Main declarations

- `HasLocalC2ReducedBoundary`, `isForwardStrong_laplacian_bdy_of_variational`,
  `isForwardStrong_robin_bdy_of_variational`, `isForwardStrong_of_variational`,
  `isForwardVariational_iff_strong`.
- `hasLocallyFinitePerimeterOn_ball`, `reducedBoundary_ball_eq_sphere`,
  `outerNormal_ball_eq_of_mem_sphere`, `hasLocalC2ReducedBoundary_ball`.

## Source correspondence

- `main.tex` (Section 2, lines 123–164, Theorem 1):
  - Natural boundary conditions:
    `isForwardStrong_robin_bdy_of_variational`, `isForwardStrong_laplacian_bdy_of_variational`.
  - Full strong–variational equivalence (Theorem 1):
    `isForwardStrong_of_variational`, `isForwardVariational_iff_strong`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Geometry.MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Laplacian Topology

namespace Papers.arxiv_2312_03496

section ForwardConverse

variable {d : ℕ}

/-! ### 4. Full Variational-to-Strong Converse and Boundary Equivalence (`Theorem 1`) -/

/-- Local `C²` defining-function regularity of the reduced boundary `∂* s`: `outerNormal` is
continuous on `∂* s` and every `y₀ ∈ ∂* s` admits an open neighborhood `W` and a `C²` local
defining function `ρ` on `W` vanishing on `∂* s ∩ W` with strictly positive outward normal
derivative `∂_n ρ(y₀) > 0`. -/
@[expose]
def HasLocalC2ReducedBoundary (s : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ContinuousOn (outerNormal volume ⊤ s) (reducedBoundary volume ⊤ s) ∧
    ∀ y₀ ∈ reducedBoundary volume ⊤ s,
      ∃ (W : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen W ∧ y₀ ∈ W ∧ ContDiffOn ℝ 2 ρ W ∧
        (∀ y ∈ reducedBoundary volume ⊤ s ∩ W, ρ y = 0) ∧
        0 < normalDeriv s ρ y₀

private lemma normalDeriv_mul_of_eq_zero {s : Set (EuclideanSpace ℝ (Fin d))}
    {χ ρ : EuclideanSpace ℝ (Fin d) → ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hχ : DifferentiableAt ℝ χ y) (hρ : DifferentiableAt ℝ ρ y) (hρ0 : ρ y = 0) :
    normalDeriv s (fun z ↦ χ z * ρ z) y = χ y * normalDeriv s ρ y := by
  have hfd : fderiv ℝ (fun z ↦ χ z * ρ z) y = χ y • fderiv ℝ ρ y := by
    rw [fderiv_fun_mul hχ hρ, hρ0, zero_smul, add_zero]
  have hgrad : gradient (fun z ↦ χ z * ρ z) y = χ y • gradient ρ y := by
    rw [TauCeti.gradient_eq_toDual_symm_comp_fderiv, Function.comp_apply, hfd, map_smul,
      TauCeti.gradient_eq_toDual_symm_comp_fderiv, Function.comp_apply]
  rw [normalDeriv_apply, hgrad, real_inner_smul_left, normalDeriv_apply]

private lemma false_of_ae_zero_and_ne_zero_on_ball_boundaryPerimeter
    {s : Set (EuclideanSpace ℝ (Fin d))} {y₀ : EuclideanSpace ℝ (Fin d)}
    (hy₀ : y₀ ∈ reducedBoundary volume ⊤ s) {r : ℝ} (hr : 0 < r)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hae0 : ∀ᵐ y ∂(boundaryPerimeterMeasure s), φ y = 0)
    (hne : ∀ y ∈ ball y₀ r ∩ reducedBoundary volume ⊤ s, φ y ≠ 0) : False := by
  have h1 : boundaryPerimeterMeasure s (ball y₀ r ∩ reducedBoundary volume ⊤ s) = 0 :=
    measure_mono_null (fun y hy ↦ hne y hy) (ae_iff.mp hae0)
  have h2 : boundaryPerimeterMeasure s (ball y₀ r \ reducedBoundary volume ⊤ s) = 0 :=
    measure_mono_null (fun _ hz ↦ hz.2)
      (ae_iff.mp (ae_mem_reducedBoundary_boundaryPerimeterMeasure s))
  have hnull : boundaryPerimeterMeasure s (ball y₀ r) = 0 := by
    rw [← inter_union_sdiff (ball y₀ r) (reducedBoundary volume ⊤ s)]
    exact measure_union_null h1 h2
  exact (boundaryPerimeterMeasure_ball_pos hy₀ hr).ne' hnull

/-- **Variational-to-strong natural Laplacian boundary condition (`\label{L1strong3Alt}`,
Theorem 1)**: under local `C²` reduced-boundary regularity, every smooth variational solution
satisfies `-Δ u = f` pointwise everywhere on `∂* Ω`. -/
theorem isForwardStrong_laplacian_bdy_of_variational
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hs_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hbdy : HasLocalC2ReducedBoundary (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hU : IsOpen U) (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {α : ℝ} [Fact (0 < α)]
    {u f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_glob : ContDiff ℝ 2 u) (hu : ContDiffOn ℝ 4 u U) (hf : ContDiffOn ℝ 2 f U)
    (hbf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbg : MemLp g 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbu : MemLp u 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hlu : MemLp (Δ u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hvar : IsForwardVariationalSolution Ω
      (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      α (hbf.toLp f) (hbg.toLp g)
      (WeightedBoundaryH2Space.ofContDiff (Ω := Ω) (α := α) u hu_glob hbu hlu)) :
    ∀ y ∈ reducedBoundary volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))), -Δ u y = f y := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := Ω
  let μb := boundaryPerimeterMeasure s
  have : IsFiniteMeasure μb := isFiniteMeasure_boundaryPerimeterMeasure hs hs_bdd
  have hint := isForwardStrong_biharmonic_of_variational
    hs hs_bdd hU hsub hu_glob hu hf hbf hbg hbu hlu hvar
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ -Δ u z - f z
  have hw_cd : ContDiffOn ℝ 2 w U := (contDiffOn_laplacian_two' hu hU).neg.sub hf
  intro y₀ hy₀
  by_contra hne
  let c : ℝ := w y₀
  have hc_ne : c ≠ 0 := fun h0 ↦ hne (by dsimp only [c, w] at h0; linarith)
  obtain ⟨W, ρ, hW, hy₀W, hρ_cd, hρ_zero, hρ_pos⟩ := hbdy.2 y₀ hy₀
  have hy₀U : y₀ ∈ U := hsub (TauCeti.reducedBoundary_subset_frontier (μ := volume) hy₀).1
  have hcw_cont : ContinuousAt (fun y ↦ c * w y) y₀ :=
    continuousAt_const.mul (hw_cd.continuousOn.continuousAt (hU.mem_nhds hy₀U))
  have hnd_cont : ContinuousWithinAt (normalDeriv s ρ) (reducedBoundary volume ⊤ s) y₀ :=
    ((contDiffOn_gradient_one' hρ_cd hW).continuousOn.continuousAt
      (hW.mem_nhds hy₀W)).continuousWithinAt.inner (hbdy.1 y₀ hy₀)
  obtain ⟨V, hV_open, hy₀V, hV_sub⟩ :=
    mem_nhdsWithin.mp (hnd_cont.preimage_mem_nhdsWithin (Ioi_mem_nhds hρ_pos))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem
      (Filter.inter_mem (hW.mem_nhds hy₀W) (hU.mem_nhds hy₀U))
      (Filter.inter_mem (hcw_cont.preimage_mem_nhds (Ioi_mem_nhds (mul_self_pos.mpr hc_ne)))
        (hV_open.mem_nhds hy₀V))
  obtain ⟨χ, hχ_cd, hχ_rng, hχ_one, _, hχ_supp⟩ :=
    (isCompact_closedBall y₀ (δ / 2)).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (ε₁ := δ / 2) (ε₂ := δ) (by linarith))
  have hχ_suppW : tsupport χ ⊆ W := hχ_supp.trans fun _ hz ↦ (hball hz).1.1
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ χ z * ρ z
  have hv_cd : ContDiff ℝ 2 v :=
    hρ_cd.contDiff_smul_of_tsupport_subset hW
      (hχ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn hχ_suppW
  have hv_zero : ∀ y ∈ reducedBoundary volume ⊤ s, v y = 0 := by
    intro y hy
    by_cases hyW : y ∈ W
    · simp [v, hρ_zero y ⟨hy, hyW⟩]
    · simp [v, image_eq_zero_of_notMem_tsupport (fun hm ↦ hyW (hχ_suppW hm))]
  have hnd_v : ∀ y ∈ reducedBoundary volume ⊤ s,
      normalDeriv s v y = χ y * normalDeriv s ρ y := by
    intro y hy
    by_cases hyW : y ∈ W
    · exact normalDeriv_mul_of_eq_zero (hχ_cd.differentiable (by simp) y)
        ((hρ_cd.contDiffAt (hW.mem_nhds hyW)).differentiableAt (by norm_num))
        (hρ_zero y ⟨hy, hyW⟩)
    · have hχ_ev : χ =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
          (fun hm ↦ hyW (hχ_suppW hm))] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      have hv_ev : v =ᶠ[𝓝 y] 0 := hχ_ev.mono fun z hz ↦ by simp [v, hz]
      have hgrad0 : gradient v y = 0 := by
        rw [TauCeti.gradient_eq_toDual_symm_comp_fderiv, Function.comp_apply, hv_ev.fderiv_eq]; simp
      simp [normalDeriv_apply, hgrad0, hχ_ev.self_of_nhds]
  have hsum0 := variational_green_eq_zero hs hs_bdd hU hsub hu_glob hu hf hbf hbg hbu hlu hvar hv_cd
  have hi1 : (∫ x in s, (-biharmonic u x - Δ f x) * v x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hint x hx]; ring
  have hi3 : (∫ y, (normalDeriv s w y + α ^ 2 * (u y - g y)) * v y ∂μb) = 0 :=
    integral_eq_zero_of_ae <|
      (ae_mem_reducedBoundary_boundaryPerimeterMeasure s).mono fun y hy ↦ by
        dsimp only [Pi.zero_apply]; simp [hv_zero y hy]
  have hmul_zero : ∫ y, c * (w y * normalDeriv s v y) ∂μb = 0 := by
    have hb_zero : ∫ y, w y * normalDeriv s v y ∂μb = 0 := by
      change -(∫ x in s, (-biharmonic u x - Δ f x) * v x) -
        (∫ y, w y * normalDeriv s v y ∂μb) +
        (∫ y, (normalDeriv s w y + α ^ 2 * (u y - g y)) * v y ∂μb) = 0 at hsum0
      rw [hi1, hi3] at hsum0; linarith
    rw [integral_const_mul, hb_zero, mul_zero]
  have hnn : ∀ᵐ y ∂μb, 0 ≤ c * (w y * normalDeriv s v y) :=
    (ae_mem_reducedBoundary_boundaryPerimeterMeasure s).mono fun y hy ↦ by
      rw [hnd_v y hy]
      by_cases hyB : y ∈ ball y₀ δ
      · rw [show c * (w y * (χ y * normalDeriv s ρ y)) =
            (c * w y) * (χ y * normalDeriv s ρ y) by ring]
        exact mul_nonneg (hball hyB).2.1.le
          (mul_nonneg (hχ_rng (mem_range_self y)).1 (hV_sub ⟨(hball hyB).2.2, hy⟩).le)
      · simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hyB (hχ_supp hm))]
  have hint_prod : Integrable (fun y ↦ c * (w y * normalDeriv s v y)) μb :=
    (integrable_mul_normalDeriv_boundaryPerimeter hs hs_bdd (hw_cd.continuousOn.mono hsub)
      (hv_cd.gradient_right (m := 1) (by norm_num)).continuous.continuousOn).const_mul c
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint_prod).mp hmul_zero
  exact false_of_ae_zero_and_ne_zero_on_ball_boundaryPerimeter hy₀ (half_pos hδ) hae0 <| by
    rintro y ⟨hyB2, hyR⟩
    have hyB : y ∈ ball y₀ δ := ball_subset_ball (by linarith) hyB2
    have hχ1 : χ y = 1 := interior_subset (hχ_one (ball_subset_closedBall hyB2))
    rw [hnd_v y hyR, hχ1, one_mul,
      show c * (w y * normalDeriv s ρ y) = (c * w y) * normalDeriv s ρ y by ring]
    exact (mul_pos (hball hyB).2.1 (hV_sub ⟨(hball hyB).2.2, hyR⟩)).ne'

/-- **Variational-to-strong natural Robin boundary condition (`\label{L1strong2Alt}`,
Theorem 1)**: under local `C²` reduced-boundary regularity and continuity of `g` on `∂* Ω`,
every smooth variational solution satisfies `α² u - ∂_n Δ u = α² g + ∂_n f` pointwise
everywhere on `∂* Ω`. -/
theorem isForwardStrong_robin_bdy_of_variational
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hs_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hbdy : HasLocalC2ReducedBoundary (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hU : IsOpen U) (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {α : ℝ} [Fact (0 < α)]
    {u f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_glob : ContDiff ℝ 2 u) (hu : ContDiffOn ℝ 4 u U) (hf : ContDiffOn ℝ 2 f U)
    (hg_cont : ContinuousOn g (reducedBoundary volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbg : MemLp g 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbu : MemLp u 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hlu : MemLp (Δ u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hvar : IsForwardVariationalSolution Ω
      (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      α (hbf.toLp f) (hbg.toLp g)
      (WeightedBoundaryH2Space.ofContDiff (Ω := Ω) (α := α) u hu_glob hbu hlu)) :
    ∀ y ∈ reducedBoundary volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      α ^ 2 * u y - normalDeriv (Ω : Set (EuclideanSpace ℝ (Fin d))) (Δ u) y =
        α ^ 2 * g y + normalDeriv (Ω : Set (EuclideanSpace ℝ (Fin d))) f y := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := Ω
  let μb := boundaryPerimeterMeasure s
  have : IsFiniteMeasure μb := isFiniteMeasure_boundaryPerimeterMeasure hs hs_bdd
  have hint := isForwardStrong_biharmonic_of_variational
    hs hs_bdd hU hsub hu_glob hu hf hbf hbg hbu hlu hvar
  have hlap_bdy := isForwardStrong_laplacian_bdy_of_variational
    hs hs_bdd hbdy hU hsub hu_glob hu hf hbf hbg hbu hlu hvar
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ -Δ u z - f z
  have hw_cd : ContDiffOn ℝ 2 w U := (contDiffOn_laplacian_two' hu hU).neg.sub hf
  let r : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ normalDeriv s w y + α ^ 2 * (u y - g y)
  have hrb_sub_U : reducedBoundary volume ⊤ s ⊆ U :=
    fun _ hy ↦ hsub (TauCeti.reducedBoundary_subset_frontier (μ := volume) hy).1
  have hr_cont : ContinuousOn r (reducedBoundary volume ⊤ s) :=
    (((contDiffOn_gradient_one' hw_cd hU).continuousOn.mono hrb_sub_U).inner hbdy.1).add
      (continuousOn_const.mul (((hu.of_le (m := 2) (by norm_num)).continuousOn.mono hrb_sub_U).sub
        hg_cont))
  intro y₀ hy₀
  have hr0 : r y₀ = 0 := by
    by_contra hne
    let c : ℝ := r y₀
    obtain ⟨V, hV_open, hy₀V, hV_sub⟩ := mem_nhdsWithin.mp <|
      (continuousWithinAt_const.mul (hr_cont y₀ hy₀)).preimage_mem_nhdsWithin
        (Ioi_mem_nhds (mul_self_pos.mpr hne))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hV_open.mem_nhds hy₀V)
    obtain ⟨χ, hχ_cd, hχ_rng, hχ_one, _, hχ_supp⟩ :=
      (isCompact_closedBall y₀ (δ / 2)).exists_contDiff_cutoff isOpen_ball
        (closedBall_subset_ball (ε₁ := δ / 2) (ε₂ := δ) (by linarith))
    have hsum0 := variational_green_eq_zero hs hs_bdd hU hsub hu_glob hu hf hbf hbg hbu hlu hvar
      (hχ_cd.of_le (by simp))
    have hi1 : (∫ x in s, (-biharmonic u x - Δ f x) * χ x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hint x hx]; ring
    have hi2 : (∫ y, (-Δ u y - f y) * normalDeriv s χ y ∂μb) = 0 :=
      integral_eq_zero_of_ae <|
        (ae_mem_reducedBoundary_boundaryPerimeterMeasure s).mono fun y hy ↦ by
          dsimp only [Pi.zero_apply]; rw [hlap_bdy y hy, sub_self, zero_mul]
    have hmul_zero : ∫ y, c * (r y * χ y) ∂μb = 0 := by
      have hb_zero : ∫ y, r y * χ y ∂μb = 0 := by
        change -(∫ x in s, (-biharmonic u x - Δ f x) * χ x) -
          (∫ y, (-Δ u y - f y) * normalDeriv s χ y ∂μb) + (∫ y, r y * χ y ∂μb) = 0 at hsum0
        rw [hi1, hi2] at hsum0; linarith
      rw [integral_const_mul, hb_zero, mul_zero]
    have hnn : ∀ᵐ y ∂μb, 0 ≤ c * (r y * χ y) :=
      (ae_mem_reducedBoundary_boundaryPerimeterMeasure s).mono fun y hy ↦ by
        by_cases hyB : y ∈ ball y₀ δ
        · rw [show c * (r y * χ y) = (c * r y) * χ y by ring]
          exact mul_nonneg (hV_sub ⟨hball hyB, hy⟩).le (hχ_rng (mem_range_self y)).1
        · simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hyB (hχ_supp hm))]
    have hint_rχ : Integrable (fun y ↦ c * (r y * χ y)) μb := by
      have hnw_int : Integrable (fun y ↦ normalDeriv s w y * χ y) μb :=
        (integrable_mul_normalDeriv_boundaryPerimeter hs hs_bdd hχ_cd.continuous.continuousOn
          ((contDiffOn_gradient_one' hw_cd hU).continuousOn.mono hsub)).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hug_int : Integrable (fun y ↦ α ^ 2 * ((u y - g y) * χ y)) μb :=
        ((hbu.sub hbg).integrable_mul
          (memLp_boundaryPerimeter_of_continuousOn hs hs_bdd hχ_cd.continuous.continuousOn)
          ).const_mul (α ^ 2)
      have hfun : (fun y ↦ c * (r y * χ y)) =
          fun y ↦ c * (normalDeriv s w y * χ y + α ^ 2 * ((u y - g y) * χ y)) :=
        funext fun _ ↦ by dsimp only [r]; ring
      rw [hfun]
      exact (hnw_int.add hug_int).const_mul c
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint_rχ).mp hmul_zero
    exact false_of_ae_zero_and_ne_zero_on_ball_boundaryPerimeter hy₀ (half_pos hδ) hae0 <| by
      rintro y ⟨hyB2, hyR⟩
      have hχ1 : χ y = 1 := interior_subset (hχ_one (ball_subset_closedBall hyB2))
      rw [hχ1, mul_one]
      exact (hV_sub ⟨hball (ball_subset_ball (by linarith) hyB2), hyR⟩).ne'
  have hy₀U : y₀ ∈ U := hrb_sub_U hy₀
  have hneg_diff : DifferentiableAt ℝ (fun z ↦ -Δ u z) y₀ :=
    (((contDiffOn_laplacian_two' hu hU).contDiffAt (hU.mem_nhds hy₀U)).differentiableAt
      (by norm_num)).neg
  have hf_diff : DifferentiableAt ℝ f y₀ :=
    (hf.contDiffAt (hU.mem_nhds hy₀U)).differentiableAt (by norm_num)
  dsimp only [r, w] at hr0
  rw [normalDeriv_sub s hneg_diff hf_diff, normalDeriv_neg] at hr0
  linarith

/-- **Full variational-to-strong converse of Theorem 1**: under local `C²` reduced-boundary
regularity and continuity of `g` on `∂* Ω`, every smooth variational solution `u` solves all
three equations (`\label{L1strong1Alt}`–`\label{L1strong3Alt}`) of `IsForwardStrongSolution`. -/
theorem isForwardStrong_of_variational
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hs_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hbdy : HasLocalC2ReducedBoundary (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hU : IsOpen U) (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {α : ℝ} [Fact (0 < α)]
    {u f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_glob : ContDiff ℝ 2 u) (hu : ContDiffOn ℝ 4 u U) (hf : ContDiffOn ℝ 2 f U)
    (hg_cont : ContinuousOn g (reducedBoundary volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbg : MemLp g 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbu : MemLp u 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hlu : MemLp (Δ u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hvar : IsForwardVariationalSolution Ω
      (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      α (hbf.toLp f) (hbg.toLp g)
      (WeightedBoundaryH2Space.ofContDiff (Ω := Ω) (α := α) u hu_glob hbu hlu)) :
    IsForwardStrongSolution Ω α f g u :=
  ⟨isForwardStrong_biharmonic_of_variational
      hs hs_bdd hU hsub hu_glob hu hf hbf hbg hbu hlu hvar,
    isForwardStrong_robin_bdy_of_variational
      hs hs_bdd hbdy hU hsub hu_glob hu hf hg_cont hbf hbg hbu hlu hvar,
    isForwardStrong_laplacian_bdy_of_variational
      hs hs_bdd hbdy hU hsub hu_glob hu hf hbf hbg hbu hlu hvar⟩

/-- **Full Theorem 1 equivalence** (`\label{L1var}` ↔
`\label{L1strong1Alt}`–`\label{L1strong3Alt}`): for a smooth function `u` on a bounded domain `Ω`
with locally finite perimeter and local `C²` reduced boundary, `u` solves the variational problem
in `V_α` if and only if `u` solves the full fourth-order biharmonic boundary value problem
`IsForwardStrongSolution Ω α f g u`. -/
theorem isForwardVariational_iff_strong
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hs_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hbdy : HasLocalC2ReducedBoundary (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hU : IsOpen U) (hsub : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U)
    {α : ℝ} [Fact (0 < α)]
    {u f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_glob : ContDiff ℝ 2 u) (hu : ContDiffOn ℝ 4 u U) (hf : ContDiffOn ℝ 2 f U)
    (hg_cont : ContinuousOn g (reducedBoundary volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbf : MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbg : MemLp g 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hbu : MemLp u 2 (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hlu : MemLp (Δ u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsForwardVariationalSolution Ω
        (boundaryPerimeterMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
        α (hbf.toLp f) (hbg.toLp g)
        (WeightedBoundaryH2Space.ofContDiff (Ω := Ω) (α := α) u hu_glob hbu hlu) ↔
      IsForwardStrongSolution Ω α f g u :=
  ⟨isForwardStrong_of_variational hs hs_bdd hbdy hU hsub hu_glob hu hf hg_cont hbf hbg hbu hlu,
    isForwardVariational_of_strong hs hs_bdd hU hsub hu_glob hu hf hbf hbg hbu hlu⟩

/-! ### 5. Non-Vacuity Witness: Local `C²` Reduced Boundary of Euclidean Balls -/

section BallWitness

/-- Every open Euclidean ball has locally finite perimeter on `ℝ^d`. -/
theorem hasLocallyFinitePerimeterOn_ball
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Metric.ball c R)
      := by
  refine HasLocallyFinitePerimeterOn.of_perimeter_ne_top measurableSet_ball.nullMeasurableSet ?_
  rw [TauCeti.perimeter_ball hR]
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    measure_ball_lt_top.ne

private def ballSphereMap (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
  fun θ ↦ ⟨c + R • (θ : EuclideanSpace ℝ (Fin d)), trivial⟩

private lemma continuous_ballSphereMap (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Continuous (ballSphereMap c R) := by
  unfold ballSphereMap; fun_prop

private def ballSurfaceMeasure (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Measure (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
  Measure.map (ballSphereMap c R)
    (ENNReal.ofReal (R ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)) •
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)

private lemma isFiniteMeasure_ballSurfaceMeasure (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    IsFiniteMeasure (ballSurfaceMeasure c R) := by
  refine ⟨?_⟩
  rw [ballSurfaceMeasure,
    Measure.map_apply (continuous_ballSphereMap c R).measurable MeasurableSet.univ,
    preimage_univ, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private lemma integral_divergenceCLM_mul_indicator_ball
    {U : Opens (EuclideanSpace ℝ (Fin d))} (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (φ : 𝓓(U, EuclideanSpace ℝ (Fin d))) :
    (∫ x, TestFunction.divergenceCLM φ x * (Metric.ball c R).indicator 1 x) =
      R ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ⟪φ (c + R • (θ : EuclideanSpace ℝ (Fin d))), (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have hmul : (fun x ↦ TestFunction.divergenceCLM φ x * (Metric.ball c R).indicator 1 x) =
      (Metric.ball c R).indicator (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (φ : _ → _) x : _ →ₗ[ℝ] _)) := by
    ext x; by_cases hx : x ∈ Metric.ball c R <;> simp [hx, TestFunction.divergenceCLM_apply]
  rw [hmul, integral_indicator measurableSet_ball]
  exact TauCeti.setIntegral_ball_trace_fderiv c hR.le
    fun _ _ ↦ (φ.contDiff.of_le (by simp)).contDiffAt

private lemma variationMeasure_ball_eq_surfaceMeasure
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        ((Metric.ball c R).indicator 1) =
      ballSurfaceMeasure c R := by
  let μv := TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
    ((Metric.ball c R).indicator 1)
  let ν := ballSurfaceMeasure c R
  have hs := hasLocallyFinitePerimeterOn_ball c hR
  have hfin_ν : IsFiniteMeasure ν := isFiniteMeasure_ballSurfaceMeasure c R
  have hle_open : ∀ W : Set (⊤ : Opens (EuclideanSpace ℝ (Fin d))), IsOpen W → μv W ≤ ν W := by
    intro W hW
    let U : Opens (EuclideanSpace ℝ (Fin d)) :=
      ⟨((↑) : (⊤ : Opens _) → _) '' W, isOpen_univ.isOpenMap_subtype_val W hW⟩
    have hW_eq :
        ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d)) ⁻¹'
          (U : Set (EuclideanSpace ℝ (Fin d))) = W :=
      Subtype.val_injective.preimage_image W
    rw [← hW_eq, show μv (((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) →
          EuclideanSpace ℝ (Fin d)) ⁻¹' (U : Set (EuclideanSpace ℝ (Fin d)))) =
        TauCeti.totalVariationOn volume U ((Metric.ball c R).indicator 1) from
      TauCeti.variationMeasure_preimage_coe hs.locallyIntegrableOn
        (fun _ hK hKΩ ↦ hs.exists_opens_totalVariationOn_ne_top hK hKΩ) le_top,
      TauCeti.totalVariationOn_le_iff]
    intro φ hφ
    rw [integral_divergenceCLM_mul_indicator_ball c hR φ]
    let S : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ballSphereMap c R ⁻¹' (((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) →
        EuclideanSpace ℝ (Fin d)) ⁻¹' (U : Set (EuclideanSpace ℝ (Fin d))))
    have hS_meas : MeasurableSet S :=
      ((U.isOpen.preimage continuous_subtype_val).preimage
        (continuous_ballSphereMap c R)).measurableSet
    have hpt : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ⟪φ (c + R • (θ : EuclideanSpace ℝ (Fin d))), (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ ≤
          S.indicator (1 : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) θ := by
      intro θ
      by_cases hθ : θ ∈ S
      · rw [indicator_of_mem hθ, Pi.one_apply]
        calc ⟪φ (c + R • (θ : EuclideanSpace ℝ (Fin d))), (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ
            ≤ ‖φ (c + R • (θ : EuclideanSpace ℝ (Fin d)))‖ *
                ‖(θ : EuclideanSpace ℝ (Fin d))‖ := real_inner_le_norm _ _
          _ ≤ 1 * 1 := by
              gcongr
              · exact hφ _
              · exact le_of_eq (by simp)
          _ = 1 := mul_one 1
      · rw [indicator_of_notMem hθ]
        have hnotU : c + R • (θ : EuclideanSpace ℝ (Fin d)) ∉ (U : Set _) := hθ
        simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hnotU (φ.tsupport_subset hm))]
    have hint_lhs : Integrable
        (fun θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ⟪φ (c + R • (θ : EuclideanSpace ℝ (Fin d))), (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere :=
      ((φ.continuous.comp (by fun_prop)).inner continuous_subtype_val
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_le := integral_mono hint_lhs ((integrable_const (1 : ℝ)).indicator hS_meas) hpt
    rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one] at hint_le
    have hpow_nn : 0 ≤ R ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) := by positivity
    calc ENNReal.ofReal
            (R ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) *
              ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
                ⟪φ (c + R • (θ : EuclideanSpace ℝ (Fin d))), (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ
                ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)
        ≤ ENNReal.ofReal
            (R ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) *
              (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real S) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hint_le hpow_nn)
      _ = ENNReal.ofReal (R ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)) *
            (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere S := by
          rw [ENNReal.ofReal_mul hpow_nn, ofReal_measureReal (measure_ne_top _ S)]
      _ = ν (((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) →
            EuclideanSpace ℝ (Fin d)) ⁻¹' (U : Set (EuclideanSpace ℝ (Fin d)))) := by
          rw [show ν = ballSurfaceMeasure c R from rfl, ballSurfaceMeasure,
            Measure.map_apply (continuous_ballSphereMap c R).measurable
              (U.isOpen.preimage continuous_subtype_val).measurableSet, smul_apply, smul_eq_mul]
  have hle_all : μv ≤ ν := fun A ↦ by
    rw [Set.measure_eq_iInf_isOpen A ν]
    exact le_iInf fun W ↦ le_iInf fun hAW ↦ le_iInf fun hW ↦
      (measure_mono hAW).trans (hle_open W hW)
  have huniv : μv univ = ν univ := by
    rw [show μv = TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          ((Metric.ball c R).indicator 1) from rfl,
      TauCeti.variationMeasure_univ hs.locallyIntegrableOn
        (fun _ hK hKΩ ↦ hs.exists_opens_totalVariationOn_ne_top hK hKΩ),
      ← TauCeti.perimeter_def, TauCeti.perimeter_ball hR,
      show ν = ballSurfaceMeasure c R from rfl, ballSurfaceMeasure,
      Measure.map_apply (continuous_ballSphereMap c R).measurable MeasurableSet.univ,
      preimage_univ, smul_apply, smul_eq_mul, Measure.toSphere_apply_univ]
    ring
  ext A hA
  refine le_antisymm (hle_all A) ?_
  have h1 : μv A + μv Aᶜ = ν A + ν Aᶜ := by
    rw [measure_add_measure_compl hA, measure_add_measure_compl hA, huniv]
  have hfinA : ν A ≠ ⊤ := measure_ne_top ν A
  have hfinAc : ν Aᶜ ≠ ⊤ := measure_ne_top ν Aᶜ
  have hreal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hfinA (hle_all A))
      (ne_top_of_le_ne_top hfinAc (hle_all Aᶜ)),
    ENNReal.toReal_add hfinA hfinAc] at hreal
  have hle_c := ENNReal.toReal_mono hfinAc (hle_all Aᶜ)
  rw [← ENNReal.ofReal_toReal hfinA,
    ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hfinA (hle_all A))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma polarDensity_ball_ae_eq
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    TauCeti.polarDensity volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        ((Metric.ball c R).indicator 1) =ᵐ[TauCeti.variationMeasure volume
          (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ((Metric.ball c R).indicator 1)]
      fun y ↦ -(R⁻¹ • ((y : EuclideanSpace ℝ (Fin d)) - c)) := by
  have hs := hasLocallyFinitePerimeterOn_ball c hR
  have hvar := variationMeasure_ball_eq_surfaceMeasure c hR
  have hfin_ν : IsFiniteMeasure (ballSurfaceMeasure c R) :=
    isFiniteMeasure_ballSurfaceMeasure c R
  let σ : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ -(R⁻¹ • ((y : EuclideanSpace ℝ (Fin d)) - c))
  have hσ_cont : Continuous σ := by dsimp only [σ]; fun_prop
  have hσ_loc : LocallyIntegrable σ
      (TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        ((Metric.ball c R).indicator 1)) := by
    rw [hvar]; exact hσ_cont.locallyIntegrable
  refine (TauCeti.ae_eq_polarDensity hs.locallyIntegrableOn
    (fun _ hK hKΩ ↦ hs.exists_opens_totalVariationOn_ne_top hK hKΩ) hσ_loc fun φ ↦ ?_).symm
  rw [integral_divergenceCLM_mul_indicator_ball c hR φ, hvar, ballSurfaceMeasure]
  have hmeas : AEStronglyMeasurable
      (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↦ ⟪φ y, σ y⟫_ℝ)
      (ballSurfaceMeasure c R) :=
    ((φ.continuous.comp continuous_subtype_val).inner hσ_cont).aestronglyMeasurable
  rw [integral_map (continuous_ballSphereMap c R).measurable.aemeasurable hmeas,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_neg,
    ← integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  have hsub : c + R • (θ : EuclideanSpace ℝ (Fin d)) - c = R • (θ : EuclideanSpace ℝ (Fin d)) :=
    add_sub_cancel_left c _
  simp only [ballSphereMap, σ, hsub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul,
    inner_neg_right, neg_neg]

private lemma tendsto_setAverage_of_continuous
    {α E' : Type*} [MeasurableSpace α] [PseudoMetricSpace α] [BorelSpace α]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [SecondCountableTopology E']
    {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → E'} {x₀ : α} (hf : Continuous f)
    (hpos : ∀ {r : ℝ}, 0 < r → μ (closedBall x₀ r) ≠ 0) :
    Tendsto (fun r ↦ ⨍ y in closedBall x₀ r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨hr0, hrδ⟩
  have hμ0 : μ (closedBall x₀ r) ≠ 0 := hpos hr0
  have hμtop : μ (closedBall x₀ r) ≠ ⊤ := measure_ne_top μ _
  have hbd : ∀ y ∈ closedBall x₀ r, ‖f y - f x₀‖ ≤ ε / 2 := fun y hy ↦ by
    rw [← dist_eq_norm]; exact (hδ_ball (lt_of_le_of_lt hy hrδ)).le
  have hsub_int : IntegrableOn (fun y ↦ f y - f x₀) (closedBall x₀ r) μ :=
    Integrable.of_bound (hf.sub continuous_const).aestronglyMeasurable (ε / 2) <|
      (ae_restrict_mem measurableSet_closedBall).mono hbd
  have hconst_int : IntegrableOn (fun _ ↦ f x₀) (closedBall x₀ r) μ :=
    integrableOn_const (C := f x₀) hμtop
  have hfx_int : IntegrableOn f (closedBall x₀ r) μ :=
    (hsub_int.add hconst_int).congr_fun (fun y _ ↦ sub_add_cancel (f y) (f x₀))
      measurableSet_closedBall
  have havg_sub : (⨍ y in closedBall x₀ r, f y ∂μ) - f x₀ =
      ⨍ y in closedBall x₀ r, (f y - f x₀) ∂μ := by
    conv_lhs => rw [← setAverage_const hμ0 hμtop (c := f x₀)]
    rw [← average_sub hfx_int hconst_int]
    rfl
  rw [dist_eq_norm, havg_sub, setAverage_eq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  have hpos_real : 0 < μ.real (closedBall x₀ r) := ENNReal.toReal_pos hμ0 hμtop
  have hnorm_le : ‖∫ y in closedBall x₀ r, (f y - f x₀) ∂μ‖ ≤
      (ε / 2) * μ.real (closedBall x₀ r) :=
    (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on hsub_int.norm (integrableOn_const (C := ε / 2) hμtop)
        measurableSet_closedBall hbd).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  calc (μ.real (closedBall x₀ r))⁻¹ * ‖∫ y in closedBall x₀ r, (f y - f x₀) ∂μ‖
      ≤ (μ.real (closedBall x₀ r))⁻¹ * ((ε / 2) * μ.real (closedBall x₀ r)) := by gcongr
    _ = ε / 2 := by field_simp [hpos_real.ne']
    _ < ε := half_lt_self hε

private lemma tendsto_polarDensity_ball (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.sphere c R) :
    Tendsto
      (fun r ↦ ⨍ y in ((↑) : (⊤ : Opens _) → _) ⁻¹' closedBall x r,
        TauCeti.polarDensity volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          ((Metric.ball c R).indicator 1) y
        ∂TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          ((Metric.ball c R).indicator 1))
      (𝓝[>] 0) (𝓝 (-(R⁻¹ • (x - c)))) := by
  have hvar := variationMeasure_ball_eq_surfaceMeasure c hR
  have hfin_var : IsFiniteMeasure
      (TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        ((Metric.ball c R).indicator 1)) := by
    rw [hvar]; exact isFiniteMeasure_ballSurfaceMeasure c R
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
      have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ (v : Fin d → ℝ)) h) ⟨0, hd⟩
      simp at this⟩
  have hcongr : ∀ r : ℝ,
      ⨍ y in ((↑) : (⊤ : Opens _) → _) ⁻¹' closedBall x r,
        TauCeti.polarDensity volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          ((Metric.ball c R).indicator 1) y
        ∂TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          ((Metric.ball c R).indicator 1) =
      ⨍ y in ((↑) : (⊤ : Opens _) → _) ⁻¹' closedBall x r,
        -(R⁻¹ • ((y : EuclideanSpace ℝ (Fin d)) - c))
        ∂TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          ((Metric.ball c R).indicator 1) :=
    fun _ ↦ average_congr (ae_restrict_of_ae (polarDensity_ball_ae_eq c hR))
  have hpos : ∀ {r : ℝ}, 0 < r →
      TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        ((Metric.ball c R).indicator 1)
        (((↑) : (⊤ : Opens _) → _) ⁻¹' closedBall x r) ≠ 0 := by
    intro r hr
    rw [hvar, ballSurfaceMeasure,
      Measure.map_apply (continuous_ballSphereMap c R).measurable
        (measurableSet_closedBall.preimage measurable_subtype_coe),
      smul_apply, smul_eq_mul]
    refine mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' ?_
    let θ₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨R⁻¹ • (x - c), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
          ← dist_eq_norm, mem_sphere.mp hx, inv_mul_cancel₀ hR.ne']⟩
    have hU_open : IsOpen (ballSphereMap c R ⁻¹' (((↑) : (⊤ : Opens _) → _) ⁻¹' ball x r)) :=
      (isOpen_ball.preimage continuous_subtype_val).preimage (continuous_ballSphereMap c R)
    have hθ₀_mem : θ₀ ∈ ballSphereMap c R ⁻¹' (((↑) : (⊤ : Opens _) → _) ⁻¹' ball x r) := by
      simp only [mem_preimage, ballSphereMap, θ₀, smul_smul, mul_inv_cancel₀ hR.ne', one_smul,
        add_sub_cancel, mem_ball_self hr]
    exact ((hU_open.measure_pos _ ⟨θ₀, hθ₀_mem⟩).trans_le
      (measure_mono (preimage_mono (preimage_mono ball_subset_closedBall)))).ne'
  have hpre_eq : ∀ r : ℝ,
      ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) → _) ⁻¹' closedBall x r =
        closedBall (⟨x, trivial⟩ : (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) r := fun _ ↦ rfl
  simp_rw [hcongr, hpre_eq]
  exact tendsto_setAverage_of_continuous (x₀ := (⟨x, trivial⟩ : (⊤ : Opens _)))
    (by fun_prop) (fun hr ↦ by simpa only [← hpre_eq] using hpos hr)

/-- For `1 ≤ d` and `0 < R`, the reduced boundary of `Metric.ball c R` is the sphere
`sphere c R`. -/
theorem reducedBoundary_ball_eq_sphere (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Metric.ball c R) =
      Metric.sphere c R := by
  ext x
  constructor
  · intro hx
    have hfr := TauCeti.reducedBoundary_subset_frontier (μ := volume) hx
    have hcl : x ∈ closedBall c R := closure_ball_subset_closedBall hfr.1
    have hnot : x ∉ ball c R := by
      have h := hfr.2; rwa [isOpen_ball.interior_eq] at h
    exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp hcl)
      (not_lt.mp (by simpa [mem_ball] using hnot)))
  · intro hx
    rw [TauCeti.mem_reducedBoundary]
    refine ⟨trivial, -(R⁻¹ • (x - c)), ?_, tendsto_polarDensity_ball hd c hR hx⟩
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      ← dist_eq_norm, mem_sphere.mp hx, inv_mul_cancel₀ hR.ne']

/-- On the sphere `sphere c R`, the reduced-boundary outer normal of `Metric.ball c R` is
`R⁻¹ • (x - c)`. -/
theorem outerNormal_ball_eq_of_mem_sphere (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.sphere c R) :
    outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Metric.ball c R) x =
      R⁻¹ • (x - c) := by
  rw [TauCeti.outerNormal_eq_of_tendsto (tendsto_polarDensity_ball hd c hR hx), neg_neg]

/-- **Non-vacuity witness**: every Euclidean ball `Metric.ball c R` (`R > 0`, `1 ≤ d`) satisfies
`HasLocalC2ReducedBoundary` (and has nonempty reduced boundary `sphere c R`). -/
theorem hasLocalC2ReducedBoundary_ball (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    HasLocalC2ReducedBoundary (Metric.ball c R) := by
  have hrb := reducedBoundary_ball_eq_sphere hd c hR
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) ↦ R⁻¹ • (y - c))
        (reducedBoundary volume ⊤ (Metric.ball c R)) := by fun_prop
    exact hcont.congr fun y hy ↦ outerNormal_ball_eq_of_mem_sphere hd c hR (hrb ▸ hy)
  · intro y₀ hy₀
    have hy₀_sph : y₀ ∈ Metric.sphere c R := hrb ▸ hy₀
    refine ⟨univ, fun x ↦ ‖x - c‖ ^ 2 - R ^ 2, isOpen_univ, mem_univ y₀, ?_, ?_, ?_⟩
    · exact (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).contDiffOn
    · rintro y ⟨hy, _⟩
      have hnorm : ‖y - c‖ = R := by rw [← dist_eq_norm, mem_sphere.mp (hrb ▸ hy)]
      simp [hnorm]
    · have hgrad : gradient (fun x ↦ ‖x - c‖ ^ 2 - R ^ 2) y₀ = (2 : ℝ) • (y₀ - c) := by
        change gradient (fun x ↦ ‖x - c‖ ^ 2 + (-R ^ 2)) y₀ = _
        rw [TauCeti.gradient_add_const, TauCeti.gradient_norm_sq_sub]
      rw [normalDeriv_apply, hgrad, outerNormal_ball_eq_of_mem_sphere hd c hR hy₀_sph,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        ← dist_eq_norm, mem_sphere.mp hy₀_sph]
      positivity

end BallWitness

end ForwardConverse

end Papers.arxiv_2312_03496

end
