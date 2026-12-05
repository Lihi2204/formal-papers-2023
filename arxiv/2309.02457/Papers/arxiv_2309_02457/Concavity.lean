module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Rigidity of generalized
   Thurston's sphere packings on 3-dimensional manifolds with boundary", arXiv:2309.02457,
   https://arxiv.org/abs/2309.02457, DOI: https://doi.org/10.1142/s0219199724500354. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2309_02457.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Strict Concavity, Local Gradient Injectivity, and Non-Vacuity Witness

This module provides the multivariable calculus engine used in Section 3 to deduce strict
concavity and local injectivity of the gradient from strict negative definiteness of the Hessian,
together with a concrete non-vacuity witness on `boundaryFourSimplex` (`Fin 5`) showing that the
hypotheses of the local rigidity theorems are jointly inhabited on a genuine ideal triangulation.
All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_02457.IsNegDefMatrix`,
  `Papers.arxiv_2309_02457.exists_ball_isNegDefMatrix`: strict negative definiteness for real
  matrices on a finite index type and its persistence on an open ball around a point where the
  matrix-valued map is continuous.
- `Papers.arxiv_2309_02457.line_hasDerivAt_first`,
  `Papers.arxiv_2309_02457.line_hasDerivAt_second`,
  `Papers.arxiv_2309_02457.strictAntiOn_line_deriv`,
  `Papers.arxiv_2309_02457.strictConcaveOn_of_isNegDefMatrix`,
  `Papers.arxiv_2309_02457.injOn_grad_of_isNegDefMatrix`,
  `Papers.arxiv_2309_02457.exists_open_convex_nhds_injOn_grad`: directional first and second
  derivatives along line segments, strict monotonicity of the directional derivative, strict
  concavity, and local injectivity of the gradient.
- `Papers.arxiv_2309_02457.boundaryFourSimplex_isArccosOneThirdWeight`,
  `Papers.arxiv_2309_02457.boundaryFourSimplex_const_one_mem`,
  `Papers.arxiv_2309_02457.boundaryFourSimplex_ricciCurvature_gt_pi`,
  `Papers.arxiv_2309_02457.boundaryFourSimplex_ricciCurvature_pos`,
  `Papers.arxiv_2309_02457.boundaryFourSimplex_ricci_mul_sin_sq_nonneg`,
  `Papers.arxiv_2309_02457.boundaryFourSimplex_ricci_mul_sin_sq_pos`,
  `Papers.arxiv_2309_02457.boundaryFourSimplex_ricci_mul_sin_sq_pos_arccos_one_third`:
  non-vacuity witness on `boundaryFourSimplex` with constant weight in `[0, arccos (1 / 3)]`
  and constant radius `1`.

## Source correspondence

- `intersectant_sphere_packing0416.tex` (`arXiv:2309.02457`):
  - Section 3, proof of Theorem 1.6 (lines 1000--1023) and proof of Theorem 3.3 / local
    rigidity for combinatorial Ricci curvature (lines 1058--1065): `exists_ball_isNegDefMatrix`,
    `line_hasDerivAt_first`, `line_hasDerivAt_second`, `strictAntiOn_line_deriv`,
    `strictConcaveOn_of_isNegDefMatrix`, `injOn_grad_of_isNegDefMatrix`,
    `exists_open_convex_nhds_injOn_grad`.
-/

public section

namespace Papers.arxiv_2309_02457

/-! ### Strict Negative Definiteness Persistence on an Open Ball -/

/-- A real `V × V` matrix `H` is strictly negative definite if its quadratic form
`∑ i, ∑ j, v i * H i j * v j` is strictly negative for every nonzero vector `v : V → ℝ`. -/
def IsNegDefMatrix {V : Type*} [Fintype V] (H : Matrix V V ℝ) : Prop :=
  ∀ v : V → ℝ, v ≠ 0 → ∑ i : V, ∑ j : V, v i * H i j * v j < 0

/-- Definitional equation for `IsNegDefMatrix`. -/
theorem isNegDefMatrix_def {V : Type*} [Fintype V] (H : Matrix V V ℝ) :
    IsNegDefMatrix H = ∀ v : V → ℝ, v ≠ 0 → ∑ i : V, ∑ j : V, v i * H i j * v j < 0 := by
  rfl

/-- Characterization of `IsNegDefMatrix`. -/
@[simp]
theorem isNegDefMatrix_iff {V : Type*} [Fintype V] {H : Matrix V V ℝ} :
    IsNegDefMatrix H ↔ ∀ v : V → ℝ, v ≠ 0 → ∑ i : V, ∑ j : V, v i * H i j * v j < 0 := by
  rfl

private theorem norm_const_one_eq_one {V : Type*} [Fintype V] [Nonempty V] :
    ‖(fun _ : V ↦ (1 : ℝ))‖ = 1 := by
  rw [Pi.norm_def]
  have hsup : (Finset.univ.sup fun _ : V ↦ ‖(1 : ℝ)‖₊) = (1 : NNReal) := by
    apply le_antisymm
    · exact Finset.sup_le fun _ _ ↦ by simp
    · obtain ⟨i₀, hi₀⟩ := (Finset.univ_nonempty : (Finset.univ : Finset V).Nonempty)
      exact le_trans (by simp) (Finset.le_sup (f := fun _ : V ↦ ‖(1 : ℝ)‖₊) hi₀)
  rw [hsup]
  simp

private theorem continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousAt_sum_finset {X ι : Type*} [TopologicalSpace X] {x₀ : X}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Persistence of strict negative definiteness on a sufficiently small open ball: if `Ω` is an
open set containing `r₀`, `H : (V → ℝ) → Matrix V V ℝ` is continuous at `r₀`, and `H r₀` is
strictly negative definite, then there exists `δ > 0` such that `Metric.ball r₀ δ ⊆ Ω` and `H r`
is strictly negative definite for every `r ∈ Metric.ball r₀ δ`. -/
theorem exists_ball_isNegDefMatrix {V : Type*} [Fintype V] {Ω : Set (V → ℝ)} {r₀ : V → ℝ}
    {H : (V → ℝ) → Matrix V V ℝ} (hΩ : IsOpen Ω) (hr₀ : r₀ ∈ Ω) (hH : ContinuousAt H r₀)
    (hneg : IsNegDefMatrix (H r₀)) :
    ∃ δ > 0, Metric.ball r₀ δ ⊆ Ω ∧ ∀ r ∈ Metric.ball r₀ δ, IsNegDefMatrix (H r) := by
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hΩ r₀ hr₀
  by_cases hV : Nonempty V
  · let S : Set (V → ℝ) := Metric.sphere (0 : V → ℝ) 1
    have hS_compact : IsCompact S := isCompact_sphere (0 : V → ℝ) 1
    have hS_nonempty : S.Nonempty := by
      refine ⟨fun _ ↦ (1 : ℝ), ?_⟩
      simp only [S, Metric.mem_sphere, dist_zero_right]
      exact norm_const_one_eq_one
    let q : Matrix V V ℝ → (V → ℝ) → ℝ := fun A v ↦ ∑ i : V, ∑ j : V, v i * A i j * v j
    have hq_cont : Continuous (q (H r₀)) := by
      refine continuous_sum_finset _ _ fun i _ ↦ continuous_sum_finset _ _ fun j _ ↦ ?_
      exact ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
    obtain ⟨v₀, hv₀S, hv₀max⟩ := hS_compact.exists_isMaxOn hS_nonempty hq_cont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have h1 : ‖v₀‖ = 1 := by simpa [S, Metric.mem_sphere] using hv₀S
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hq_neg : q (H r₀) v₀ < 0 := hneg v₀ hv₀_ne
    let m : ℝ := -q (H r₀) v₀
    have hm : 0 < m := by linarith
    have hEntry_cont : ∀ i j : V, ContinuousAt (fun r ↦ H r i j) r₀ := fun i j ↦
      (continuous_id.matrix_elem i j).continuousAt.comp hH
    have hDiff_cont : ContinuousAt (fun r ↦ ∑ i : V, ∑ j : V, |H r i j - H r₀ i j|) r₀ := by
      refine continuousAt_sum_finset _ _ fun i _ ↦ continuousAt_sum_finset _ _ fun j _ ↦ ?_
      exact continuous_abs.continuousAt.comp ((hEntry_cont i j).sub continuousAt_const)
    have hDiff_zero : (∑ i : V, ∑ j : V, |H r₀ i j - H r₀ i j|) = 0 := by
      simp
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hDiff_cont (m / 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁, ?_⟩
    intro r hr v hv
    have hr₂ : dist r r₀ < δ₂ := lt_of_lt_of_le (Metric.mem_ball.mp hr) (min_le_right _ _)
    have hsum_lt : ∑ i : V, ∑ j : V, |H r i j - H r₀ i j| < m / 2 := by
      have hdist := hball₂ hr₂
      rw [hDiff_zero, Real.dist_eq, sub_zero, abs_of_nonneg] at hdist
      · exact hdist
      · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : V → ℝ := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
    have hwS : w ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, hw_norm]
    have hq_r₀_w : q (H r₀) w ≤ -m := by
      have hle : q (H r₀) w ≤ q (H r₀) v₀ := hv₀max hwS
      linarith
    have hw_coord : ∀ i : V, |w i| ≤ 1 := fun i ↦ by
      have hle := norm_le_pi_norm w i
      rwa [Real.norm_eq_abs, hw_norm] at hle
    have hq_diff : q (H r) w - q (H r₀) w ≤ ∑ i : V, ∑ j : V, |H r i j - H r₀ i j| := by
      have hsub : q (H r) w - q (H r₀) w =
          ∑ i : V, ∑ j : V, w i * (H r i j - H r₀ i j) * w j := by
        simp only [q, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsub]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      calc
        w i * (H r i j - H r₀ i j) * w j
            ≤ |w i * (H r i j - H r₀ i j) * w j| := le_abs_self _
        _ = |w i| * |H r i j - H r₀ i j| * |w j| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |H r i j - H r₀ i j| * 1 := by
              have h1 : |w i| * |H r i j - H r₀ i j| ≤ 1 * |H r i j - H r₀ i j| :=
                mul_le_mul_of_nonneg_right (hw_coord i) (abs_nonneg _)
              exact mul_le_mul h1 (hw_coord j) (abs_nonneg _) (by positivity)
        _ = |H r i j - H r₀ i j| := by ring
    have hq_r_w : q (H r) w < 0 := by linarith
    have hscale : q (H r) v = ‖v‖ ^ 2 * q (H r) w := by
      simp only [q, w, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : ‖v‖ ≠ 0 := hnv.ne'
      field_simp [hne]
    rw [show (∑ i : V, ∑ j : V, v i * H r i j * v j) = q (H r) v from rfl, hscale]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hnv) hq_r_w
  · refine ⟨δ₁, hδ₁, hball₁, fun r _ v hv ↦ ?_⟩
    rw [not_nonempty_iff] at hV
    exact absurd (Subsingleton.elim v 0) hv

/-! ### Directional Derivatives, Strict Concavity, and Local Gradient Injectivity -/

private theorem hasDerivAt_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r₁ r₂ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) • r₁ + s • r₂) (r₂ - r₁) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t :=
    HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id t)
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) • r₁) ((-1 : ℝ) • r₁) t :=
    h1.smul_const r₁
  have h3 : HasDerivAt (fun s : ℝ ↦ s • r₂) ((1 : ℝ) • r₂) t :=
    (hasDerivAt_id t).smul_const r₂
  convert h2.add h3 using 1
  simp [sub_eq_add_neg, add_comm]

private theorem segment_mem_convex {V : Type*} {U : Set (V → ℝ)} (hU : Convex ℝ U)
    {r₁ r₂ : V → ℝ} (hr₁ : r₁ ∈ U) (hr₂ : r₂ ∈ U) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • r₁ + t • r₂ ∈ U :=
  hU hr₁ hr₂ (by linarith [ht.2]) ht.1 (by ring)

/-- First directional derivative of `G` along the line segment `s ↦ (1 - s) • r₁ + s • r₂`
in a convex set `U`. -/
theorem line_hasDerivAt_first {V : Type*} [Fintype V] {U : Set (V → ℝ)}
    {G : (V → ℝ) → ℝ} {gradG : (V → ℝ) → (V → ℝ)}
    (hU : Convex ℝ U)
    (hG : ∀ r ∈ U, HasFDerivAt G
      (∑ i : V, gradG r i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) r)
    {r₁ r₂ : V → ℝ} (hr₁ : r₁ ∈ U) (hr₂ : r₂ ∈ U) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ G ((1 - s) • r₁ + s • r₂))
      (∑ i : V, gradG ((1 - t) • r₁ + t • r₂) i * (r₂ i - r₁ i)) t := by
  have hmem : (1 - t) • r₁ + t • r₂ ∈ U := segment_mem_convex hU hr₁ hr₂ ht
  have hcomp := (hG _ hmem).comp_hasDerivAt t (hasDerivAt_segment r₁ r₂ t)
  have hval :
      (∑ i : V, gradG ((1 - t) • r₁ + t • r₂) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) (r₂ - r₁) =
        ∑ i : V, gradG ((1 - t) • r₁ + t • r₂) i * (r₂ i - r₁ i) := by
    simp [sum_apply, smul_apply, smul_eq_mul]
  rw [hval] at hcomp
  exact hcomp

/-- Second directional derivative along the line segment `s ↦ (1 - s) • r₁ + s • r₂`: derivative
of `s ↦ ∑ i, gradG ((1 - s) • r₁ + s • r₂) i * (r₂ i - r₁ i)` in terms of the Hessian matrix `H`. -/
theorem line_hasDerivAt_second {V : Type*} [Fintype V] {U : Set (V → ℝ)}
    {gradG : (V → ℝ) → (V → ℝ)} {H : (V → ℝ) → Matrix V V ℝ}
    (hU : Convex ℝ U)
    (hgrad : ∀ r ∈ U, ∀ i : V, HasFDerivAt (fun x ↦ gradG x i)
      (∑ j : V, H r i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) r)
    {r₁ r₂ : V → ℝ} (hr₁ : r₁ ∈ U) (hr₂ : r₂ ∈ U) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ ∑ i : V, gradG ((1 - s) • r₁ + s • r₂) i * (r₂ i - r₁ i))
      (∑ i : V, ∑ j : V, (r₂ i - r₁ i) * H ((1 - t) • r₁ + t • r₂) i j * (r₂ j - r₁ j)) t := by
  have hmem : (1 - t) • r₁ + t • r₂ ∈ U := segment_mem_convex hU hr₁ hr₂ ht
  have hterm : ∀ i ∈ (Finset.univ : Finset V),
      HasDerivAt (fun s : ℝ ↦ gradG ((1 - s) • r₁ + s • r₂) i * (r₂ i - r₁ i))
        (∑ j : V, (r₂ i - r₁ i) * H ((1 - t) • r₁ + t • r₂) i j * (r₂ j - r₁ j)) t := by
    intro i _
    have hcomp := ((hgrad _ hmem i).comp_hasDerivAt t (hasDerivAt_segment r₁ r₂ t)).mul_const
      (r₂ i - r₁ i)
    have hval :
        (∑ j : V, H ((1 - t) • r₁ + t • r₂) i j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) (r₂ - r₁) * (r₂ i - r₁ i) =
        ∑ j : V, (r₂ i - r₁ i) * H ((1 - t) • r₁ + t • r₂) i j * (r₂ j - r₁ j) := by
      simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply,
        smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hval] at hcomp
    exact hcomp
  exact HasDerivAt.fun_sum hterm

/-- When the Hessian `H` is strictly negative definite on a convex set `U`, the directional
derivative `s ↦ ∑ i, gradG ((1 - s) • r₁ + s • r₂) i * (r₂ i - r₁ i)` along any non-constant
segment in `U` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_line_deriv {V : Type*} [Fintype V] {U : Set (V → ℝ)}
    {gradG : (V → ℝ) → (V → ℝ)} {H : (V → ℝ) → Matrix V V ℝ}
    (hU : Convex ℝ U)
    (hgrad : ∀ r ∈ U, ∀ i : V, HasFDerivAt (fun x ↦ gradG x i)
      (∑ j : V, H r i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) r)
    (hneg : ∀ r ∈ U, IsNegDefMatrix (H r))
    {r₁ r₂ : V → ℝ} (hr₁ : r₁ ∈ U) (hr₂ : r₂ ∈ U) (hne : r₁ ≠ r₂) :
    StrictAntiOn (fun s : ℝ ↦ ∑ i : V, gradG ((1 - s) • r₁ + s • r₂) i * (r₂ i - r₁ i))
      (Set.Icc (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1) ?_ ?_
  · intro t ht
    exact (line_hasDerivAt_second hU hgrad hr₁ hr₂ ht).continuousAt.continuousWithinAt
  · intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    have hd := line_hasDerivAt_second hU hgrad hr₁ hr₂ htIcc
    rw [hd.deriv]
    have hmem : (1 - t) • r₁ + t • r₂ ∈ U := segment_mem_convex hU hr₁ hr₂ htIcc
    have hsub : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    simpa [Pi.sub_apply] using hneg _ hmem (r₂ - r₁) hsub

/-- Strict concavity on a convex domain `U` whenever the Hessian `H` of `G` is strictly negative
definite throughout `U`. -/
theorem strictConcaveOn_of_isNegDefMatrix {V : Type*} [Fintype V] {U : Set (V → ℝ)}
    {G : (V → ℝ) → ℝ} {gradG : (V → ℝ) → (V → ℝ)} {H : (V → ℝ) → Matrix V V ℝ}
    (hU : Convex ℝ U)
    (hG : ∀ r ∈ U, HasFDerivAt G
      (∑ i : V, gradG r i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) r)
    (hgrad : ∀ r ∈ U, ∀ i : V, HasFDerivAt (fun x ↦ gradG x i)
      (∑ j : V, H r i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) r)
    (hneg : ∀ r ∈ U, IsNegDefMatrix (H r)) :
    StrictConcaveOn ℝ U G := by
  refine ⟨hU, ?_⟩
  intro r₁ hr₁ r₂ hr₂ hne a b ha hb hab
  have ha_eq : a = 1 - b := by linarith
  have hb_lt : b < 1 := by linarith
  let f : ℝ → ℝ := fun s ↦ G ((1 - s) • r₁ + s • r₂)
  let f' : ℝ → ℝ := fun s ↦ ∑ i : V, gradG ((1 - s) • r₁ + s • r₂) i * (r₂ i - r₁ i)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦
    line_hasDerivAt_first hU hG hr₁ hr₂ ht
  have hf_cont_left : ContinuousOn f (Set.Icc 0 b) := fun t ht ↦
    (hf_deriv t ⟨ht.1, ht.2.trans hb_lt.le⟩).continuousAt.continuousWithinAt
  have hf_cont_right : ContinuousOn f (Set.Icc b 1) := fun t ht ↦
    (hf_deriv t ⟨hb.le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' hb hf_cont_left
    (fun t ht ↦ hf_deriv t ⟨ht.1.le, ht.2.le.trans hb_lt.le⟩)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' hb_lt hf_cont_right
    (fun t ht ↦ hf_deriv t ⟨hb.le.trans ht.1.le, ht.2.le⟩)
  have hanti := strictAntiOn_line_deriv hU hgrad hneg hr₁ hr₂ hne
  have hc₁_mem : c₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hc₁.1.le, hc₁.2.le.trans hb_lt.le⟩
  have hc₂_mem : c₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.le.trans hc₂.1.le, hc₂.2.le⟩
  have hlt : f' c₂ < f' c₁ := hanti hc₁_mem hc₂_mem (hc₁.2.trans hc₂.1)
  rw [hslope₁, hslope₂, sub_zero] at hlt
  have hmul : b * (f 1 - f b) < (1 - b) * (f b - f 0) := by
    have h1 : (f 1 - f b) / (1 - b) * (b * (1 - b)) < (f b - f 0) / b * (b * (1 - b)) :=
      mul_lt_mul_of_pos_right hlt (mul_pos hb (by linarith))
    have h1b : (1 - b : ℝ) ≠ 0 := by linarith
    have hb0 : b ≠ 0 := hb.ne'
    have hlhs : (f 1 - f b) / (1 - b) * (b * (1 - b)) = b * (f 1 - f b) := by
      field_simp [h1b]
    have hrhs : (f b - f 0) / b * (b * (1 - b)) = (1 - b) * (f b - f 0) := by
      field_simp [hb0]
    linarith
  have hf0 : f 0 = G r₁ := by simp [f]
  have hf1 : f 1 = G r₂ := by simp [f]
  have hfb : f b = G (a • r₁ + b • r₂) := by simp [f, ha_eq]
  simp only [smul_eq_mul]
  rw [hf0, hf1, hfb] at hmul
  rw [ha_eq]
  linarith

/-- Global injectivity of the gradient `gradG` on a convex domain `U` where the Hessian `H` is
strictly negative definite (correcting the typo `f'(0) = f'(1) = 0` in the source proof to
`f'(0) = f'(1)`). -/
theorem injOn_grad_of_isNegDefMatrix {V : Type*} [Fintype V] {U : Set (V → ℝ)}
    {gradG : (V → ℝ) → (V → ℝ)} {H : (V → ℝ) → Matrix V V ℝ}
    (hU : Convex ℝ U)
    (hgrad : ∀ r ∈ U, ∀ i : V, HasFDerivAt (fun x ↦ gradG x i)
      (∑ j : V, H r i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) r)
    (hneg : ∀ r ∈ U, IsNegDefMatrix (H r)) :
    Set.InjOn gradG U := by
  intro r₁ hr₁ r₂ hr₂ heq
  by_contra hne
  have hanti := strictAntiOn_line_deriv hU hgrad hneg hr₁ hr₂ hne
  have hlt := hanti (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) zero_lt_one
  simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add, heq] at hlt
  exact lt_irrefl _ hlt

/-- Local strict concavity and local injectivity of the gradient: if `Ω` is open, `r₀ ∈ Ω`,
`H` is continuous at `r₀`, and `H r₀` is strictly negative definite, then there exists an open
convex neighborhood `U ⊆ Ω` of `r₀` on which `G` is strictly concave and `gradG` is injective. -/
theorem exists_open_convex_nhds_injOn_grad {V : Type*} [Fintype V] {Ω : Set (V → ℝ)}
    {r₀ : V → ℝ} {G : (V → ℝ) → ℝ} {gradG : (V → ℝ) → (V → ℝ)} {H : (V → ℝ) → Matrix V V ℝ}
    (hΩ : IsOpen Ω) (hr₀ : r₀ ∈ Ω)
    (hG : ∀ r ∈ Ω, HasFDerivAt G
      (∑ i : V, gradG r i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) r)
    (hgrad : ∀ r ∈ Ω, ∀ i : V, HasFDerivAt (fun x ↦ gradG x i)
      (∑ j : V, H r i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) r)
    (hH : ContinuousAt H r₀)
    (hneg : IsNegDefMatrix (H r₀)) :
    ∃ U : Set (V → ℝ), IsOpen U ∧ Convex ℝ U ∧ r₀ ∈ U ∧ U ⊆ Ω ∧
      StrictConcaveOn ℝ U G ∧ Set.InjOn gradG U := by
  obtain ⟨δ, hδ, hsub, hneg_ball⟩ := exists_ball_isNegDefMatrix hΩ hr₀ hH hneg
  refine ⟨Metric.ball r₀ δ, Metric.isOpen_ball, convex_ball r₀ δ, Metric.mem_ball_self hδ,
    hsub, ?_, ?_⟩
  · exact strictConcaveOn_of_isNegDefMatrix (convex_ball r₀ δ)
      (fun r hr ↦ hG r (hsub hr)) (fun r hr ↦ hgrad r (hsub hr)) hneg_ball
  · exact injOn_grad_of_isNegDefMatrix (convex_ball r₀ δ)
      (fun r hr ↦ hgrad r (hsub hr)) hneg_ball

/-! ### Non-Vacuity Witness on `boundaryFourSimplex` (`Fin 5`) -/

private theorem permLengths_const_eq {c : ℝ} (π : Equiv.Perm (Fin 4)) :
    HyperidealTetrahedron.permLengths π (fun _ : Fin 6 ↦ c) = fun _ : Fin 6 ↦ c := by
  funext k
  rw [HyperidealTetrahedron.permLengths_apply]
  have hne : π (HyperidealTetrahedron.edgePair k).1 ≠ π (HyperidealTetrahedron.edgePair k).2 :=
    π.injective.ne (HyperidealTetrahedron.edgePair_ne k)
  rw [HyperidealTetrahedron.edgeLen_of_ne _ hne]

private theorem dihedralAngle_const_eq {c : ℝ} {a b : Fin 4} (hab : a ≠ b) :
    HyperidealTetrahedron.dihedralAngle (fun _ : Fin 6 ↦ c) a b =
      HyperidealTetrahedron.dihedralAngle (fun _ : Fin 6 ↦ c) 0 1 := by
  let π₁ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) a
  have hπ₁_0 : π₁ 0 = a := Equiv.swap_apply_left 0 a
  let b' : Fin 4 := π₁.symm b
  have hb'_ne : b' ≠ 0 := by
    intro h0
    apply hab
    calc
      a = π₁ 0 := hπ₁_0.symm
      _ = π₁ b' := by rw [h0]
      _ = b := π₁.apply_symm_apply b
  let π₂ : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) b'
  have hπ₂_0 : π₂ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hb'_ne.symm
  have hπ₂_1 : π₂ 1 = b' := Equiv.swap_apply_left 1 b'
  let π : Equiv.Perm (Fin 4) := π₂.trans π₁
  have hπ0 : π 0 = a := by simp [π, hπ₂_0, hπ₁_0]
  have hπ1 : π 1 = b := by simp [π, hπ₂_1, b']
  have hperm := HyperidealTetrahedron.dihedralAngle_permLengths π (fun _ : Fin 6 ↦ c) 0 1
  rw [permLengths_const_eq, hπ0, hπ1] at hperm
  exact hperm.symm

private theorem dihedralAngle_const_lt_pi_div_three {c : ℝ}
    (hℓ : (fun _ : Fin 6 ↦ c) ∈ HyperidealTetrahedron.lengthSpace) {a b : Fin 4} (hab : a ≠ b) :
    HyperidealTetrahedron.dihedralAngle (fun _ : Fin 6 ↦ c) a b < Real.pi / 3 := by
  have hsum := HyperidealTetrahedron.dihedralAngle_sum_lt_pi hℓ
    (show (0 : Fin 4) ≠ 1 by decide) (show (0 : Fin 4) ≠ 2 by decide)
    (show (0 : Fin 4) ≠ 3 by decide) (show (1 : Fin 4) ≠ 2 by decide)
    (show (1 : Fin 4) ≠ 3 by decide) (show (2 : Fin 4) ≠ 3 by decide)
  have h02 : HyperidealTetrahedron.dihedralAngle (fun _ : Fin 6 ↦ c) 0 2 =
      HyperidealTetrahedron.dihedralAngle (fun _ : Fin 6 ↦ c) 0 1 :=
    dihedralAngle_const_eq (by decide)
  have h03 : HyperidealTetrahedron.dihedralAngle (fun _ : Fin 6 ↦ c) 0 3 =
      HyperidealTetrahedron.dihedralAngle (fun _ : Fin 6 ↦ c) 0 1 :=
    dihedralAngle_const_eq (by decide)
  rw [dihedralAngle_const_eq hab]
  linarith

/-- Any constant weight `Φ ≡ ϕ` with `ϕ ∈ [0, arccos (1 / 3)]` satisfies
`IsArccosOneThirdWeight` on `boundaryFourSimplex`. -/
theorem boundaryFourSimplex_isArccosOneThirdWeight {ϕ : ℝ}
    (hϕ : ϕ ∈ Set.Icc 0 (Real.arccos (1 / 3))) :
    IsArccosOneThirdWeight boundaryFourSimplex (fun _ ↦ ϕ) :=
  isArccosOneThirdWeight_iff.mpr fun _ _ ↦ hϕ

/-- For any constant weight `Φ ≡ ϕ` with `ϕ ∈ [0, arccos (1 / 3)]`, the constant radius vector
`r ≡ 1` lies in `admissibleSpace boundaryFourSimplex (fun _ ↦ ϕ)`. -/
theorem boundaryFourSimplex_const_one_mem {ϕ : ℝ}
    (hϕ : ϕ ∈ Set.Icc 0 (Real.arccos (1 / 3))) :
    (fun _ : Fin 5 ↦ (1 : ℝ)) ∈ admissibleSpace boundaryFourSimplex (fun _ ↦ ϕ) :=
  const_one_mem_admissibleSpace (boundaryFourSimplex_isArccosOneThirdWeight hϕ)

/-- On `boundaryFourSimplex` with constant weight `Φ ≡ ϕ ∈ [0, arccos (1 / 3)]` and constant
radius `r ≡ 1`, every edge has combinatorial Ricci curvature strictly exceeding `π`. -/
theorem boundaryFourSimplex_ricciCurvature_gt_pi {ϕ : ℝ}
    (hϕ : ϕ ∈ Set.Icc 0 (Real.arccos (1 / 3)))
    {e : Finset (Fin 5)} (he : e ∈ boundaryFourSimplex.edges) :
    Real.pi < ricciCurvature boundaryFourSimplex (fun _ ↦ ϕ) (fun _ ↦ (1 : ℝ)) e := by
  have hmem : (fun _ : Fin 5 ↦ (1 : ℝ)) ∈ admissibleSpace boundaryFourSimplex (fun _ ↦ ϕ) :=
    boundaryFourSimplex_const_one_mem hϕ
  have hcard3 : (boundaryFourSimplex.incidentTetrahedra e).card = 3 :=
    boundaryFourSimplex_card_incidentTetrahedra_of_edge he
  have hne : (boundaryFourSimplex.incidentTetrahedra e).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hlt :
      ∀ σ ∈ boundaryFourSimplex.incidentTetrahedra e,
        tetraDihedralAngle (fun _ ↦ ϕ) (fun _ ↦ (1 : ℝ)) σ e < Real.pi / 3 := by
    intro σ hσ_inc
    obtain ⟨hσ, heσ⟩ := boundaryFourSimplex.mem_incidentTetrahedra_iff.mp hσ_inc
    set hcard := (boundaryFourSimplex.mem_tetrahedra_iff.mp hσ).2
    have hepow : e ∈ σ.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨heσ, (boundaryFourSimplex.mem_edges_iff.mp he).2⟩
    obtain ⟨k, rfl⟩ := exists_tetraEdge_of_mem_powersetCard hcard hepow
    rw [tetraDihedralAngle_tetraEdge (fun _ ↦ ϕ) (fun _ ↦ (1 : ℝ)) hcard k,
      HyperidealTetrahedron.dihedralMap_apply]
    have hconst :
        tetraLengths hcard (fun _ ↦ ϕ) (fun _ ↦ (1 : ℝ)) =
          fun _ : Fin 6 ↦ spEdgeLength ϕ 1 1 := by
      funext j
      simp [tetraLengths_apply]
    have hℓ : (fun _ : Fin 6 ↦ spEdgeLength ϕ 1 1) ∈ HyperidealTetrahedron.lengthSpace := by
      rw [← hconst]
      exact (isSpherePackingMetric_iff.mp (mem_admissibleSpace_iff.mp hmem)).2.2 σ hσ
    rw [hconst]
    exact dihedralAngle_const_lt_pi_div_three hℓ (HyperidealTetrahedron.edgePair_ne k)
  have hsum_lt :
      ∑ σ ∈ boundaryFourSimplex.incidentTetrahedra e,
        tetraDihedralAngle (fun _ ↦ ϕ) (fun _ ↦ (1 : ℝ)) σ e <
      ∑ _σ ∈ boundaryFourSimplex.incidentTetrahedra e, (Real.pi / 3) :=
    Finset.sum_lt_sum_of_nonempty hne hlt
  have hsum_const :
      ∑ _σ ∈ boundaryFourSimplex.incidentTetrahedra e, (Real.pi / 3) = Real.pi := by
    rw [Finset.sum_const, hcard3, nsmul_eq_mul]
    ring
  rw [ricciCurvature_apply]
  linarith

/-- On `boundaryFourSimplex` with constant weight `Φ ≡ ϕ ∈ [0, arccos (1 / 3)]` and constant
radius `r ≡ 1`, every edge has strictly positive combinatorial Ricci curvature. -/
theorem boundaryFourSimplex_ricciCurvature_pos {ϕ : ℝ}
    (hϕ : ϕ ∈ Set.Icc 0 (Real.arccos (1 / 3)))
    {e : Finset (Fin 5)} (he : e ∈ boundaryFourSimplex.edges) :
    0 < ricciCurvature boundaryFourSimplex (fun _ ↦ ϕ) (fun _ ↦ (1 : ℝ)) e :=
  Real.pi_pos.trans (boundaryFourSimplex_ricciCurvature_gt_pi hϕ he)

/-- On `boundaryFourSimplex` with constant weight `Φ ≡ ϕ ∈ [0, arccos (1 / 3)]` and constant
radius `r ≡ 1`, every edge satisfies the curvature--weight sign condition
`0 ≤ K_e * sin^2 Φ_e`. -/
theorem boundaryFourSimplex_ricci_mul_sin_sq_nonneg {ϕ : ℝ}
    (hϕ : ϕ ∈ Set.Icc 0 (Real.arccos (1 / 3)))
    {e : Finset (Fin 5)} (he : e ∈ boundaryFourSimplex.edges) :
    0 ≤ ricciCurvature boundaryFourSimplex (fun _ ↦ ϕ) (fun _ ↦ (1 : ℝ)) e * Real.sin ϕ ^ 2 :=
  mul_nonneg (boundaryFourSimplex_ricciCurvature_pos hϕ he).le (sq_nonneg _)

/-- On `boundaryFourSimplex` with constant weight `Φ ≡ ϕ ∈ (0, arccos (1 / 3)]` and constant
radius `r ≡ 1`, every edge satisfies the strict curvature--weight sign condition
`0 < K_e * sin^2 Φ_e`. -/
theorem boundaryFourSimplex_ricci_mul_sin_sq_pos {ϕ : ℝ}
    (hϕ : ϕ ∈ Set.Ioc 0 (Real.arccos (1 / 3)))
    {e : Finset (Fin 5)} (he : e ∈ boundaryFourSimplex.edges) :
    0 < ricciCurvature boundaryFourSimplex (fun _ ↦ ϕ) (fun _ ↦ (1 : ℝ)) e * Real.sin ϕ ^ 2 := by
  have hK : 0 < ricciCurvature boundaryFourSimplex (fun _ ↦ ϕ) (fun _ ↦ (1 : ℝ)) e :=
    boundaryFourSimplex_ricciCurvature_pos ⟨hϕ.1.le, hϕ.2⟩ he
  have hlt_pi : ϕ < Real.pi := by
    have harc : Real.arccos (1 / 3) ≤ Real.pi / 2 := by
      rw [Real.arccos_eq_pi_div_two_sub_arcsin]
      linarith [Real.arcsin_pos.mpr (show (0 : ℝ) < 1 / 3 by norm_num)]
    linarith [hϕ.2, Real.pi_pos]
  have hsin : 0 < Real.sin ϕ := Real.sin_pos_of_pos_of_lt_pi hϕ.1 hlt_pi
  exact mul_pos hK (sq_pos_of_pos hsin)

/-- Concrete strict non-vacuity specialization at `ϕ = arccos (1 / 3)` on `boundaryFourSimplex`:
`0 < K_e * sin^2 (arccos (1 / 3))` holds on every edge `e ∈ boundaryFourSimplex.edges`. -/
theorem boundaryFourSimplex_ricci_mul_sin_sq_pos_arccos_one_third
    {e : Finset (Fin 5)} (he : e ∈ boundaryFourSimplex.edges) :
    0 < ricciCurvature boundaryFourSimplex (fun _ ↦ Real.arccos (1 / 3))
        (fun _ ↦ (1 : ℝ)) e * Real.sin (Real.arccos (1 / 3)) ^ 2 := by
  have hpos : 0 < Real.arccos (1 / 3) := by
    have h1 : Real.arccos (1 : ℝ) < Real.arccos (1 / 3) :=
      Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    simpa [Real.arccos_one] using h1
  exact boundaryFourSimplex_ricci_mul_sin_sq_pos ⟨hpos, le_rfl⟩ he

end Papers.arxiv_2309_02457
