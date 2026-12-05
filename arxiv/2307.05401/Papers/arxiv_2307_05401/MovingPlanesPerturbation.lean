module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Hyder, Quôc Anh Ngô, "On the Hang–Yang
   conjecture for GJMS equations on $${\mathbb {S}}^n$$", arXiv:2307.05401,
   https://arxiv.org/abs/2307.05401, DOI: https://doi.org/10.1007/s00208-023-02678-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05401.MovingPlanesSetup

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Moving-Plane Critical Threshold and Exterior Perturbation Lemma

This module formalizes the critical moving-plane threshold `movingPlaneLambdaBar`, shared kernel
and integrability helpers for the moving-plane argument, and the exterior positivity perturbation
lemma (Lemma 4.4), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_05401.movingPlaneLambdaBar`,
  `Papers.arxiv_2307_05401.movingPlaneLambdaBar_def`,
  `Papers.arxiv_2307_05401.movingPlaneLambdaBar_nonneg`,
  `Papers.arxiv_2307_05401.movingPlaneLambdaBar_le`,
  `Papers.arxiv_2307_05401.movingPlaneDiff_nonneg_of_ge_lambdaBar`,
  `Papers.arxiv_2307_05401.exists_lt_neg_of_lambdaBar_pos`.
* `Papers.arxiv_2307_05401.exists_radius_delta_movingPlaneDiff_pos_of_mono`,
  `Papers.arxiv_2307_05401.exists_radius_delta_movingPlaneDiff_pos`.

## Source correspondence

`main.tex` (`arXiv:2307.05401`):
* Critical plane definition (`\overline{\lambda}_\varepsilon`):
  `Papers.arxiv_2307_05401.movingPlaneLambdaBar`.
* Lemma 4.4 ((4.11), (4.12), (4.14), (4.15)):
  `Papers.arxiv_2307_05401.exists_radius_delta_movingPlaneDiff_pos`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05401

open Filter MeasureTheory Metric PaperLib Set TauCeti Topology
open scoped InnerProductSpace

/-! ### Section 1: Critical Plane `movingPlaneLambdaBar` -/

/-- The critical moving-plane threshold
`λ̄ = inf {λ > 0 | ∀ μ ≥ λ, ∀ x ∈ Σ_μ, 0 ≤ w_{μ}(x)}`. -/
def movingPlaneLambdaBar (n : ℕ) (hn : 1 ≤ n) (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ ∀ μ ≥ lam, ∀ x ∈ halfSpace n hn μ, 0 ≤ movingPlaneDiff n hn u μ x}

/-- Definitional unfolding of `movingPlaneLambdaBar`. -/
theorem movingPlaneLambdaBar_def (n : ℕ) (hn : 1 ≤ n) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    movingPlaneLambdaBar n hn u =
      sInf {lam : ℝ | 0 < lam ∧
        ∀ μ ≥ lam, ∀ x ∈ halfSpace n hn μ, 0 ≤ movingPlaneDiff n hn u μ x} := (rfl)

/-- The critical moving-plane threshold is always nonnegative. -/
theorem movingPlaneLambdaBar_nonneg (n : ℕ) (hn : 1 ≤ n) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ movingPlaneLambdaBar n hn u :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- Any valid starting plane `lam₀ > 0` upper-bounds `movingPlaneLambdaBar`. -/
theorem movingPlaneLambdaBar_le {n : ℕ} {hn : 1 ≤ n} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hnonneg : ∀ μ ≥ lam₀, ∀ x ∈ halfSpace n hn μ, 0 ≤ movingPlaneDiff n hn u μ x) :
    movingPlaneLambdaBar n hn u ≤ lam₀ :=
  csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hlam₀, hnonneg⟩

/-- Joint continuity of hyperplane reflection `(lam, x) ↦ reflectPlane n hn lam x`. -/
theorem continuous_reflectPlane_prod (n : ℕ) (hn : 1 ≤ n) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ reflectPlane n hn p.1 p.2) := by
  have hpi : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      fun i : Fin n ↦ if i = ⟨0, hn⟩ then 2 * p.1 - p.2 ⟨0, hn⟩ else p.2 i) := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = ⟨0, hn⟩
    · simp only [hi, ite_true]
      exact (continuous_const.mul continuous_fst).sub
        ((EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous.comp continuous_snd)
    · simp only [hi, ite_false]
      exact (EuclideanSpace.proj i).continuous.comp continuous_snd
  have hcomp : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ reflectPlane n hn p.1 p.2) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          fun i : Fin n ↦ if i = ⟨0, hn⟩ then 2 * p.1 - p.2 ⟨0, hn⟩ else p.2 i) := by
    ext ⟨r, y⟩ i; simp [reflectPlane_def, EuclideanSpace.equiv]
  exact hcomp ▸ (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp hpi

/-- By continuity of `u`, nonnegativity of `movingPlaneDiff` extends down to
`movingPlaneLambdaBar` whenever the starting set is nonempty. -/
theorem movingPlaneDiff_nonneg_of_ge_lambdaBar {n : ℕ} {hn : 1 ≤ n}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u)
    (hne : ∃ lam₀ > 0, ∀ μ ≥ lam₀, ∀ x ∈ halfSpace n hn μ, 0 ≤ movingPlaneDiff n hn u μ x)
    {μ : ℝ} (hμ : movingPlaneLambdaBar n hn u ≤ μ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ halfSpace n hn μ) :
    0 ≤ movingPlaneDiff n hn u μ x := by
  let S : Set ℝ := {lam : ℝ | 0 < lam ∧
    ∀ ν ≥ lam, ∀ y ∈ halfSpace n hn ν, 0 ≤ movingPlaneDiff n hn u ν y}
  have hS_ne : S.Nonempty := by rcases hne with ⟨lam₀, h0, h⟩; exact ⟨lam₀, h0, h⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.le⟩
  have hgt : ∀ t : ℝ, movingPlaneLambdaBar n hn u < t → x ∈ halfSpace n hn t →
      0 ≤ movingPlaneDiff n hn u t x := fun t ht hxt ↦ by
    rw [movingPlaneLambdaBar_def] at ht
    obtain ⟨lam, hlamS, hlam_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp ht
    exact hlamS.2 t hlam_lt.le x hxt
  rcases lt_or_eq_of_le hμ with hlt | rfl
  · exact hgt μ hlt hx
  · have htend : Tendsto (fun t : ℝ ↦ movingPlaneDiff n hn u t x)
        (𝓝[>] (movingPlaneLambdaBar n hn u))
        (𝓝 (movingPlaneDiff n hn u (movingPlaneLambdaBar n hn u) x)) := by
      have hcont : Continuous (fun t : ℝ ↦ movingPlaneDiff n hn u t x) := by
        simp only [movingPlaneDiff_def]
        exact continuous_const.sub (hu.comp
          ((continuous_reflectPlane_prod n hn).comp (continuous_id.prodMk continuous_const)))
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] (movingPlaneLambdaBar n hn u), 0 ≤ movingPlaneDiff n hn u t x := by
      filter_upwards [Ioo_mem_nhdsGT (mem_halfSpace_iff.mp hx)] with t ht
      exact hgt t ht.1 (mem_halfSpace_iff.mpr ht.2)
    exact ge_of_tendsto htend hev

/-- If `0 < movingPlaneLambdaBar n hn u` and `u` is continuous, then arbitrarily close below
`movingPlaneLambdaBar` there is a plane `μ` and a point `x ∈ halfSpace n hn μ` where
`movingPlaneDiff n hn u μ x < 0`. -/
theorem exists_lt_neg_of_lambdaBar_pos {n : ℕ} {hn : 1 ≤ n}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u)
    (hpos : 0 < movingPlaneLambdaBar n hn u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ ∈ Set.Ioo (movingPlaneLambdaBar n hn u - δ) (movingPlaneLambdaBar n hn u),
      ∃ x ∈ halfSpace n hn μ, movingPlaneDiff n hn u μ x < 0 := by
  let S : Set ℝ := {lam : ℝ | 0 < lam ∧
    ∀ ν ≥ lam, ∀ y ∈ halfSpace n hn ν, 0 ≤ movingPlaneDiff n hn u ν y}
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : movingPlaneLambdaBar n hn u = 0 := by
      rw [movingPlaneLambdaBar_def]; change sInf S = 0; rw [h, Real.sInf_empty]
    linarith
  have hne : ∃ lam₀ > 0, ∀ μ ≥ lam₀, ∀ x ∈ halfSpace n hn μ, 0 ≤ movingPlaneDiff n hn u μ x := by
    rcases hS_ne with ⟨lam₀, h0, h⟩; exact ⟨lam₀, h0, h⟩
  set lamBar : ℝ := movingPlaneLambdaBar n hn u
  set lam₁ : ℝ := max (lamBar / 2) (lamBar - δ / 2)
  have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlam₁_lt : lam₁ < lamBar := max_lt (by linarith) (by linarith)
  have hlam₁_not_mem : lam₁ ∉ S := fun hmem ↦
    not_le_of_gt hlam₁_lt (movingPlaneLambdaBar_le hmem.1 hmem.2)
  have hex : ∃ μ ≥ lam₁, ∃ x ∈ halfSpace n hn μ, movingPlaneDiff n hn u μ x < 0 := by
    by_contra h; push Not at h; exact hlam₁_not_mem ⟨hlam₁_pos, h⟩
  rcases hex with ⟨μ, hμ_ge, x, hx, hneg⟩
  have hμ_lt : μ < lamBar := by
    by_contra hle; push Not at hle
    exact not_le_of_gt hneg (movingPlaneDiff_nonneg_of_ge_lambdaBar hu hne hle hx)
  exact ⟨μ, ⟨lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hμ_ge, hμ_lt⟩,
    x, hx, hneg⟩

/-! ### Section 2: Kernel Limits, Uniform Bounds, and Integrability Helpers -/

/-- The zeroth coordinate of a vector is bounded above by its Euclidean norm. -/
theorem coord_zero_le_norm {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    x ⟨0, hn⟩ ≤ ‖x‖ :=
  (Real.le_norm_self (x ⟨0, hn⟩)).trans (PiLp.norm_apply_le x ⟨0, hn⟩)

/-- Reflection across the plane `{x₀ = 0}` preserves the Euclidean norm. -/
theorem norm_reflectPlane_zero {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖reflectPlane n hn 0 x‖ = ‖x‖ := by
  have h0 : reflectPlane n hn 0 (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
    ext i; by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp [reflectPlane_apply_zero]
    · simp [reflectPlane_apply_ne n hn 0 _ hi]
  simpa [h0] using norm_reflectPlane_sub_reflectPlane n hn 0 x 0

private theorem norm_reflectPlane_sub_reflectPlane_zero {n : ℕ} (hn : 1 ≤ n) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖reflectPlane n hn lam x - reflectPlane n hn 0 x‖ = |2 * lam| := by
  have hsq : ‖reflectPlane n hn lam x - reflectPlane n hn 0 x‖ ^ 2 = |2 * lam| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)
      (fun i _ hi ↦ by simp [PiLp.sub_apply, reflectPlane_apply_ne n hn _ x hi])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [PiLp.sub_apply, reflectPlane_apply_zero, Real.norm_eq_abs]; congr 2; ring
  nlinarith [norm_nonneg (reflectPlane n hn lam x - reflectPlane n hn 0 x), abs_nonneg (2 * lam)]

private theorem norm_reflectPlane_le_of_le {n : ℕ} {hn : 1 ≤ n} {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hlam : 0 ≤ lam) (hx : lam ≤ x ⟨0, hn⟩) :
    ‖reflectPlane n hn lam x‖ ≤ ‖x‖ := by
  have hdiff := norm_sq_sub_norm_sq_reflectPlane n hn lam x 0
  simp only [sub_zero, PiLp.zero_apply] at hdiff
  have hnn : 0 ≤ ‖x‖ ^ 2 - ‖reflectPlane n hn lam x‖ ^ 2 := by
    rw [hdiff]; have : 0 ≤ x ⟨0, hn⟩ - lam := sub_nonneg.mpr hx; positivity
  nlinarith [norm_nonneg (reflectPlane n hn lam x), norm_nonneg x]

private theorem norm_reflectPlane_ge_sub {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) : ‖y‖ - 2 * lam ≤ ‖reflectPlane n hn lam y‖ := by
  have h1 := norm_sub_norm_le (reflectPlane n hn 0 y) (reflectPlane n hn lam y)
  rw [norm_reflectPlane_zero hn y, norm_sub_rev,
    norm_reflectPlane_sub_reflectPlane_zero hn lam y, abs_of_nonneg (by linarith)] at h1
  linarith

/-- Any conformally bounded function with `1 ≤ C` is strictly positive everywhere. -/
theorem pos_of_isConformalBounded {m n : ℕ} {C : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : 1 ≤ C) (hu : IsConformalBounded m n C u) (x : EuclideanSpace ℝ (Fin n)) : 0 < u x := by
  have hC0 : 0 < C := by linarith
  have hf0 : 0 < stereoConformalFactor x := stereoConformalFactor_pos x
  exact lt_of_lt_of_le (by positivity) ((isConformalBounded_iff.mp hu) x).1

/-- Continuity of `gjmsNonlinearRHS` for a continuous positive function `u`. -/
theorem continuous_gjmsNonlinearRHS {m n : ℕ} {ε α : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u) (hu_pos : ∀ x, 0 < u x) :
    Continuous (gjmsNonlinearRHS m n ε α u) := by
  rw [show gjmsNonlinearRHS m n ε α u = fun x ↦
      ε * stereoConformalFactor x ^ (2 * m) * u x +
        stereoConformalFactor x ^ (-cAlpha m n α) * (u x) ^ (-α) from
      funext (gjmsNonlinearRHS_def m n ε α u)]
  have hcf := continuous_stereoConformalFactor (n := n)
  exact ((continuous_const.mul (hcf.pow (2 * m))).mul hu_cont).add
    ((hcf.rpow_const fun x ↦ Or.inl (stereoConformalFactor_pos x).ne').mul
      (hu_cont.rpow_const fun x ↦ Or.inl (hu_pos x).ne'))

/-- A coordinate hyperplane `{y₀ = lam}` has zero Lebesgue measure. -/
theorem volume_hyperplane_eq_zero {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    volume {y : EuclideanSpace ℝ (Fin n) | y ⟨0, hn⟩ = lam} = 0 := by
  let s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {y | y ⟨0, hn⟩ = lam}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul] at hp₁ hp₂ hp₃ ⊢
        rw [hp₁, hp₂, hp₃]; ring }
  refine Measure.addHaar_affineSubspace volume s fun htop ↦ ?_
  have hmem : WithLp.toLp 2 (fun _ : Fin n ↦ lam + 1) ∈ (⊤ : AffineSubspace ℝ _) :=
    AffineSubspace.mem_top ℝ _ _
  rw [← htop] at hmem; change (lam + 1 : ℝ) = lam at hmem; linarith

/-- The open moving-plane half-space `halfSpace n hn lam` is open. -/
theorem isOpen_halfSpace {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) : IsOpen (halfSpace n hn lam) := by
  rw [halfSpace_def]
  exact isOpen_lt continuous_const (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous

/-- The open moving-plane half-space `halfSpace n hn lam` is measurable. -/
theorem measurableSet_halfSpace {n : ℕ} (hn : 1 ≤ n) (lam : ℝ) :
    MeasurableSet (halfSpace n hn lam) := (isOpen_halfSpace hn lam).measurableSet

/-- Measurability of `y ↦ movingPlaneKernel m n hn γ lam x y`. -/
theorem measurable_movingPlaneKernel {m n : ℕ} (hn : 1 ≤ n) (γ lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun y ↦ movingPlaneKernel m n hn γ lam x y) := by
  simp only [movingPlaneKernel_def, movingPlanePolyTilde_def]
  refine (measurable_const.mul (measurable_const.div
    (((measurable_const.sub measurable_id).norm.pow_const _).add
      ((measurable_const.sub measurable_id).norm.pow_const _)))).mul ?_
  exact Finset.measurable_sum _ fun _ _ ↦
    ((measurable_const.sub measurable_id).norm.pow_const _).mul
      ((measurable_const.sub measurable_id).norm.pow_const _)

/-- Nonnegativity of `movingPlaneKernel` whenever `0 ≤ γ`. -/
theorem movingPlaneKernel_nonneg {m n : ℕ} (hn : 1 ≤ n) {γ lam : ℝ} (hγ : 0 ≤ γ)
    (x y : EuclideanSpace ℝ (Fin n)) : 0 ≤ movingPlaneKernel m n hn γ lam x y := by
  rw [movingPlaneKernel_apply, movingPlanePolyTilde_apply]
  have hpoly : 0 ≤ ∑ k ∈ Finset.range (2 * m - n),
      ‖x - y‖ ^ (2 * (2 * m - n - 1 - k)) * ‖reflectPlane n hn lam x - y‖ ^ (2 * k) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hnum : 0 ≤ ‖x‖ ^ ((2 : ℝ) + n - 2 * m) := Real.rpow_nonneg (norm_nonneg x) _
  positivity

/-- Upper bound on `movingPlaneKernel` in the critical gap `2 * m - n = 1` for arbitrary `x ≠ y`. -/
theorem movingPlaneKernel_upper_bound_one_general {m n : ℕ} (hn : 1 ≤ n)
    (hgap : 2 * m - n = 1) {γ lam : ℝ} (hγ : 0 ≤ γ) {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : x ≠ y) :
    movingPlaneKernel m n hn γ lam x y ≤ 4 * γ * (‖x‖ / ‖x - y‖) := by
  have hxy0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hexp : (2 : ℝ) + n - 2 * m = 1 := by
    have hcast : (2 * (m : ℝ)) = (n : ℝ) + 1 := by exact_mod_cast (show 2 * m = n + 1 by omega)
    linarith
  rw [movingPlaneKernel_apply, hgap, hexp, Real.rpow_one, movingPlanePolyTilde_apply, hgap]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, mul_zero, pow_zero, mul_one,
    pow_one]
  have hdiv : ‖x‖ / (‖x - y‖ + ‖reflectPlane n hn lam x - y‖) ≤ ‖x‖ / ‖x - y‖ :=
    div_le_div_of_nonneg_left (norm_nonneg x) hxy0
      (by linarith [norm_nonneg (reflectPlane n hn lam x - y)])
  nlinarith

/-- General upper bound on `movingPlaneKernel` for higher order gaps `3 ≤ 2 * m - n`. -/
theorem movingPlaneKernel_upper_bound_ge_three_general {m n : ℕ} (hn : 1 ≤ n)
    (hgap : 3 ≤ 2 * m - n) {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    {x : EuclideanSpace ℝ (Fin n)} (hx : lam ≤ x ⟨0, hn⟩) (hx0 : 0 < ‖x‖)
    (y : EuclideanSpace ℝ (Fin n)) :
    movingPlaneKernel m n hn γ lam x y ≤
      (4 * γ * (2 * m - n : ℕ) * (2 : ℝ) ^ (2 * m - n - 2 : ℕ)) *
        (1 + ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ‖y‖ ^ (2 * m - n - 2 : ℕ)) := by
  set N : ℕ := 2 * m - n; set a : ℝ := ‖x - y‖; set b : ℝ := ‖reflectPlane n hn lam x - y‖
  set M : ℝ := max a b
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left a b)
  by_cases hM0 : M = 0
  · have ha0 : a = 0 := le_antisymm ((le_max_left a b).trans hM0.le) (norm_nonneg _)
    have hb0 : b = 0 := le_antisymm ((le_max_right a b).trans hM0.le) (norm_nonneg _)
    rw [movingPlaneKernel_apply]
    change 4 * γ * (‖x‖ ^ ((2 : ℝ) + n - 2 * m) / (a ^ N + b ^ N)) * _ ≤ _
    rw [ha0, hb0, zero_pow (by omega), add_zero, div_zero, mul_zero, zero_mul]
    have hxr : 0 ≤ ‖x‖ ^ ((2 : ℝ) + n - 2 * m) := Real.rpow_nonneg hx0.le _
    positivity
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    have hpoly : movingPlanePolyTilde m n hn lam x y ≤ (N : ℝ) * M ^ (2 * (N - 1)) := by
      rw [movingPlanePolyTilde_apply]
      calc ∑ k ∈ Finset.range N, a ^ (2 * (N - 1 - k)) * b ^ (2 * k)
          ≤ ∑ _k ∈ Finset.range N, M ^ (2 * (N - 1)) := Finset.sum_le_sum fun k hk ↦ by
            have hk_lt : k < N := Finset.mem_range.mp hk
            have hexp : 2 * (N - 1 - k) + 2 * k = 2 * (N - 1) := by omega
            calc a ^ (2 * (N - 1 - k)) * b ^ (2 * k)
                ≤ M ^ (2 * (N - 1 - k)) * M ^ (2 * k) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left a b) _)
                    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right a b) _)
                    (by positivity) (by positivity)
              _ = M ^ (2 * (N - 1)) := by rw [← pow_add, hexp]
        _ = (N : ℝ) * M ^ (2 * (N - 1)) := by simp
    have hden_ge : M ^ N ≤ a ^ N + b ^ N := by
      rcases le_total a b with hab | hba
      · rw [show M = b from max_eq_right hab]; linarith [pow_nonneg (norm_nonneg (x - y)) N]
      · rw [show M = a from max_eq_left hba]
        linarith [pow_nonneg (norm_nonneg (reflectPlane n hn lam x - y)) N]
    have hquot : movingPlanePolyTilde m n hn lam x y / (a ^ N + b ^ N) ≤
        (N : ℝ) * M ^ (N - 2 : ℕ) := by
      have hMN : 0 < M ^ N := pow_pos hM_pos N
      calc movingPlanePolyTilde m n hn lam x y / (a ^ N + b ^ N)
          ≤ ((N : ℝ) * M ^ (2 * (N - 1))) / M ^ N :=
            div_le_div₀ (by positivity) hpoly hMN hden_ge
        _ = (N : ℝ) * (M ^ (2 * (N - 1)) / M ^ N) := by ring
        _ = (N : ℝ) * M ^ (N - 2 : ℕ) := by
            rw [show 2 * (N - 1) = (N - 2) + N by omega, pow_add,
              mul_div_cancel_right₀ _ hMN.ne']
    have hM_tri : M ≤ ‖x‖ + ‖y‖ := by
      have hrx : ‖reflectPlane n hn lam x‖ ≤ ‖x‖ := norm_reflectPlane_le_of_le hlam hx
      have htri_b : b ≤ ‖reflectPlane n hn lam x‖ + ‖y‖ := norm_sub_le _ y
      exact max_le (norm_sub_le x y) (by linarith)
    have hM_pow : M ^ (N - 2 : ℕ) ≤
        (2 : ℝ) ^ (N - 2 : ℕ) * (‖x‖ ^ (N - 2 : ℕ) + ‖y‖ ^ (N - 2 : ℕ)) := by
      have h1 : M ^ (N - 2 : ℕ) ≤ (2 * max ‖x‖ ‖y‖) ^ (N - 2 : ℕ) :=
        pow_le_pow_left₀ hM_nn
          (hM_tri.trans (by linarith [le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖])) _
      rw [mul_pow] at h1
      have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (N - 2 : ℕ) := pow_nonneg (by norm_num) _
      rcases le_total ‖x‖ ‖y‖ with hxy | hxy
      · rw [max_eq_right hxy] at h1
        nlinarith [pow_nonneg (norm_nonneg x) (N - 2)]
      · rw [max_eq_left hxy] at h1
        nlinarith [pow_nonneg (norm_nonneg y) (N - 2)]
    have hx_cancel : ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ‖x‖ ^ (N - 2 : ℕ) = 1 := by
      rw [← Real.rpow_natCast ‖x‖ (N - 2), ← Real.rpow_add hx0]
      have hN2 : ((N - 2 : ℕ) : ℝ) = (2 * (m : ℝ)) - n - 2 := by
        dsimp only [N]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [show (2 : ℝ) + n - 2 * m + ((N - 2 : ℕ) : ℝ) = 0 by linarith, Real.rpow_zero]
    rw [movingPlaneKernel_apply,
      show 4 * γ * (‖x‖ ^ ((2 : ℝ) + n - 2 * m) / (a ^ N + b ^ N)) *
          movingPlanePolyTilde m n hn lam x y =
        4 * γ * ‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
          (movingPlanePolyTilde m n hn lam x y / (a ^ N + b ^ N)) by ring]
    calc 4 * γ * ‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
          (movingPlanePolyTilde m n hn lam x y / (a ^ N + b ^ N))
        ≤ 4 * γ * ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ((N : ℝ) * M ^ (N - 2 : ℕ)) := by gcongr
      _ ≤ 4 * γ * ‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
            ((N : ℝ) * ((2 : ℝ) ^ (N - 2 : ℕ) * (‖x‖ ^ (N - 2 : ℕ) + ‖y‖ ^ (N - 2 : ℕ)))) := by
            gcongr
      _ = (4 * γ * (N : ℝ) * (2 : ℝ) ^ (N - 2 : ℕ)) *
            (‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ‖x‖ ^ (N - 2 : ℕ) +
              ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ‖y‖ ^ (N - 2 : ℕ)) := by ring
      _ = (4 * γ * (N : ℝ) * (2 : ℝ) ^ (N - 2 : ℕ)) *
            (1 + ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ‖y‖ ^ (N - 2 : ℕ)) := by rw [hx_cancel]

private theorem movingPlaneKernel_tendsto_uniform {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {γ lamMax R₂ η : ℝ} (hlamMax : 0 ≤ lamMax) (hR₂ : 0 ≤ R₂) (hη : 0 < η) :
    ∃ R₄ > 0, ∀ lam ∈ Set.Icc 0 lamMax,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂,
        ∀ x : EuclideanSpace ℝ (Fin n), R₄ ≤ ‖x‖ →
          |movingPlaneKernel m n hn γ lam x y - 2 * ((2 * m - n : ℕ) : ℝ) * γ| ≤ η := by
  set N : ℕ := 2 * m - n; have hN : 1 ≤ N := by omega
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    4 * γ * (∑ k ∈ Finset.range N, p.1 ^ (2 * (N - 1 - k)) * p.2 ^ (2 * k)) / (p.1 ^ N + p.2 ^ N)
  have hΦ_val : Φ (1, 1) = 2 * (N : ℝ) * γ := by
    dsimp only [Φ]
    simp only [one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hΦ_cont : ContinuousAt Φ (1, 1) :=
    (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
      (continuous_fst.pow _).mul (continuous_snd.pow _))).continuousAt.div
      ((continuous_fst.pow N).add (continuous_snd.pow N)).continuousAt (by norm_num)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hΦ_cont η hη
  let M : ℝ := 2 * lamMax + R₂
  let R₄ : ℝ := max (2 * M + 1) (M / ρ + 1)
  have hR₄_pos : 0 < R₄ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨R₄, hR₄_pos, fun lam hlam y hy x hxR₄ ↦ ?_⟩
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hR₄_pos hxR₄
  have hy_le : ‖y‖ ≤ R₂ := mem_closedBall_zero_iff.mp hy
  set a : ℝ := ‖x - y‖; set b : ℝ := ‖reflectPlane n hn lam x - y‖
  set ua : ℝ := a / ‖x‖; set ub : ℝ := b / ‖x‖
  have hua_dist : |ua - 1| ≤ M / ‖x‖ := by
    rw [show ua - 1 = (a - ‖x‖) / ‖x‖ by dsimp only [ua]; field_simp, abs_div, abs_of_pos hx0]
    refine div_le_div_of_nonneg_right ?_ hx0.le
    have h1 : |a - ‖x‖| ≤ ‖y‖ := by
      simpa only [sub_sub_cancel_left, norm_neg] using abs_norm_sub_norm_le (x - y) x
    linarith [hlam.1]
  have hub_dist : |ub - 1| ≤ M / ‖x‖ := by
    rw [show ub - 1 = (b - ‖x‖) / ‖x‖ by dsimp only [ub]; field_simp, abs_div, abs_of_pos hx0]
    refine div_le_div_of_nonneg_right ?_ hx0.le
    have h1 : |b - ‖x‖| ≤ ‖(reflectPlane n hn lam x - y) - reflectPlane n hn 0 x‖ := by
      rw [← norm_reflectPlane_zero hn x]
      exact abs_norm_sub_norm_le (reflectPlane n hn lam x - y) (reflectPlane n hn 0 x)
    have h2 : ‖(reflectPlane n hn lam x - y) - reflectPlane n hn 0 x‖ ≤ 2 * lam + ‖y‖ := by
      rw [show (reflectPlane n hn lam x - y) - reflectPlane n hn 0 x =
          (reflectPlane n hn lam x - reflectPlane n hn 0 x) - y by abel]
      calc ‖(reflectPlane n hn lam x - reflectPlane n hn 0 x) - y‖
          ≤ ‖reflectPlane n hn lam x - reflectPlane n hn 0 x‖ + ‖y‖ := norm_sub_le _ _
        _ = 2 * lam + ‖y‖ := by
            rw [norm_reflectPlane_sub_reflectPlane_zero hn lam x,
              abs_of_nonneg (by linarith [hlam.1])]
    linarith [hlam.2]
  have hM_div_lt : M / ‖x‖ < ρ := by
    have hgt : M / ρ < ‖x‖ := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hxR₄)
    rw [div_lt_iff₀ hx0]; linarith [(div_lt_iff₀ hρ_pos).mp hgt]
  have hdist_lt : dist (ua, ub) (1, 1) < ρ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (lt_of_le_of_lt hua_dist hM_div_lt) (lt_of_le_of_lt hub_dist hM_div_lt)
  have hker_eq : movingPlaneKernel m n hn γ lam x y = Φ (ua, ub) := by
    have ha_eq : a = ‖x‖ * ua := by dsimp only [ua]; field_simp
    have hb_eq : b = ‖x‖ * ub := by dsimp only [ub]; field_simp
    have hpoly_eq : movingPlanePolyTilde m n hn lam x y =
        ‖x‖ ^ (2 * (N - 1)) * ∑ k ∈ Finset.range N, ua ^ (2 * (N - 1 - k)) * ub ^ (2 * k) := by
      rw [movingPlanePolyTilde_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < N := Finset.mem_range.mp hk
      change a ^ (2 * (N - 1 - k)) * b ^ (2 * k) = _
      rw [ha_eq, hb_eq, mul_pow, mul_pow,
        show ‖x‖ ^ (2 * (N - 1)) = ‖x‖ ^ (2 * (N - 1 - k)) * ‖x‖ ^ (2 * k) by
          rw [← pow_add]; congr 1; omega]
      ring
    have hden_eq : a ^ N + b ^ N = ‖x‖ ^ N * (ua ^ N + ub ^ N) := by
      rw [ha_eq, hb_eq, mul_pow, mul_pow]; ring
    have hcancel : ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ‖x‖ ^ (2 * (N - 1)) = ‖x‖ ^ N := by
      rw [← Real.rpow_natCast ‖x‖ (2 * (N - 1)), ← Real.rpow_add hx0,
        ← Real.rpow_natCast ‖x‖ N]
      congr 1
      have hN_cast : (N : ℝ) = 2 * (m : ℝ) - n := by
        dsimp only [N]; rw [Nat.cast_sub hnm.le]; push_cast; ring
      have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN, Nat.cast_one]
      push_cast; linarith
    have hxN_ne : ‖x‖ ^ N ≠ 0 := pow_ne_zero N hx0.ne'
    have hua_pos : 0 < ua := by
      have hlt : M / ‖x‖ < 1 / 2 := by
        have hgt : 2 * M < ‖x‖ := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hxR₄)
        rw [div_lt_iff₀ hx0]; linarith
      linarith [(abs_le.mp (hua_dist.trans hlt.le)).1]
    have hden_pos : 0 < ua ^ N + ub ^ N := by
      have h1 : 0 < ua ^ N := pow_pos hua_pos N
      have h2 : 0 ≤ ub ^ N := by positivity
      linarith
    rw [movingPlaneKernel_apply]
    change 4 * γ * (‖x‖ ^ ((2 : ℝ) + n - 2 * m) / (a ^ N + b ^ N)) *
      movingPlanePolyTilde m n hn lam x y = Φ (ua, ub)
    rw [hden_eq, hpoly_eq]; dsimp only [Φ]
    calc 4 * γ * (‖x‖ ^ ((2 : ℝ) + n - 2 * m) / (‖x‖ ^ N * (ua ^ N + ub ^ N))) *
          (‖x‖ ^ (2 * (N - 1)) * ∑ k ∈ Finset.range N, ua ^ (2 * (N - 1 - k)) * ub ^ (2 * k))
        = (4 * γ * ∑ k ∈ Finset.range N, ua ^ (2 * (N - 1 - k)) * ub ^ (2 * k)) /
            (ua ^ N + ub ^ N) *
            ((‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ‖x‖ ^ (2 * (N - 1))) / ‖x‖ ^ N) := by
            field_simp [hxN_ne, hden_pos.ne']
      _ = (4 * γ * ∑ k ∈ Finset.range N, ua ^ (2 * (N - 1 - k)) * ub ^ (2 * k)) /
            (ua ^ N + ub ^ N) := by rw [hcancel, div_self hxN_ne, mul_one]
  rw [hker_eq, ← hΦ_val, ← Real.dist_eq]; exact (hρ hdist_lt).le

/-- Uniform decay bound for `F (reflectPlane n hn lam y) + F y` over `lam ∈ [0, lamMax]`. -/
theorem gjmsNonlinearRHS_sum_bound_uniform {m n : ℕ} (hn : 1 ≤ n)
    {C₁ lamMax : ℝ} (hC₁ : 0 < C₁)
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_hi : ∀ y, F y ≤ C₁ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) :
    ∃ C₃ > 0, ∀ lam ∈ Set.Icc 0 lamMax, ∀ y : EuclideanSpace ℝ (Fin n),
      F (reflectPlane n hn lam y) + F y ≤ C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ)) := by
  let R₀ : ℝ := max (4 * lamMax) 2
  let K : ℝ := max (1 + R₀ ^ (2 * m + n : ℕ)) ((2 : ℝ) ^ (2 * m + n : ℕ))
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C₁ * (K + 1), by positivity, fun lam hlam y ↦ ?_⟩
  have hFyl : F (reflectPlane n hn lam y) ≤ C₁ * K / (1 + ‖y‖ ^ (2 * m + n : ℕ)) := by
    by_cases hyR₀ : ‖y‖ ≤ R₀
    · have h1 : F (reflectPlane n hn lam y) ≤ C₁ :=
        (hF_hi _).trans (div_le_self hC₁.le
          (by linarith [pow_nonneg (norm_nonneg (reflectPlane n hn lam y)) (2 * m + n)]))
      have hden_le : 1 + ‖y‖ ^ (2 * m + n : ℕ) ≤ K :=
        (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg y) hyR₀ (2 * m + n))).trans
          (le_max_left _ _)
      have hden_pos : (0 : ℝ) < 1 + ‖y‖ ^ (2 * m + n : ℕ) := by positivity
      calc F (reflectPlane n hn lam y) ≤ C₁ := h1
        _ ≤ C₁ * (K / (1 + ‖y‖ ^ (2 * m + n : ℕ))) :=
            le_mul_of_one_le_right hC₁.le ((one_le_div hden_pos).mpr hden_le)
        _ = C₁ * K / (1 + ‖y‖ ^ (2 * m + n : ℕ)) := by ring
    · push Not at hyR₀
      have hhalf : ‖y‖ / 2 ≤ ‖reflectPlane n hn lam y‖ := by
        linarith [norm_reflectPlane_ge_sub hn hlam.1 y, le_max_left (4 * lamMax) 2, hlam.2]
      have hden_ge : 1 + ‖y‖ ^ (2 * m + n : ℕ) ≤
          (2 : ℝ) ^ (2 * m + n : ℕ) * (1 + ‖reflectPlane n hn lam y‖ ^ (2 * m + n : ℕ)) := by
        have hpow := pow_le_pow_left₀ (by positivity) hhalf (2 * m + n)
        rw [div_pow, div_le_iff₀ (by positivity)] at hpow
        have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m + n : ℕ) := one_le_pow₀ (by norm_num)
        nlinarith
      have hden1 : (0 : ℝ) < 1 + ‖reflectPlane n hn lam y‖ ^ (2 * m + n : ℕ) := by positivity
      have hden2 : (0 : ℝ) < 1 + ‖y‖ ^ (2 * m + n : ℕ) := by positivity
      calc F (reflectPlane n hn lam y)
          ≤ C₁ / (1 + ‖reflectPlane n hn lam y‖ ^ (2 * m + n : ℕ)) := hF_hi _
        _ ≤ C₁ * (2 : ℝ) ^ (2 * m + n : ℕ) / (1 + ‖y‖ ^ (2 * m + n : ℕ)) := by
            rw [div_le_div_iff₀ hden1 hden2]; nlinarith
        _ ≤ C₁ * K / (1 + ‖y‖ ^ (2 * m + n : ℕ)) := by
            have := le_max_right (1 + R₀ ^ (2 * m + n : ℕ)) ((2 : ℝ) ^ (2 * m + n : ℕ))
            gcongr
  have hsum : C₁ * K / (1 + ‖y‖ ^ (2 * m + n : ℕ)) + C₁ / (1 + ‖y‖ ^ (2 * m + n : ℕ)) =
      C₁ * (K + 1) / (1 + ‖y‖ ^ (2 * m + n : ℕ)) := by ring
  linarith [hF_hi y]

/-- Integrability of `(1 + ‖y‖^{2m - n}) / (1 + ‖y‖^{2m + n})` on `ℝⁿ`. -/
theorem integrable_ratio_of_isConformalBounded {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {ε α C c₁ : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hε : 0 ≤ ε) (hα0 : 0 < α)
    (hα : α ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)) (hC : 1 ≤ C) (hc₁ : 0 < c₁)
    (hu_cont : Continuous u) (hu_cb : IsConformalBounded m n C u)
    (hF_lo : ∀ y, c₁ / (1 + ‖y‖ ^ (2 * m + n : ℕ)) ≤ gjmsNonlinearRHS m n ε α u y) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ (2 * m - n : ℕ)) / (1 + ‖y‖ ^ (2 * m + n : ℕ))) volume := by
  have hF_int := integrable_weighted_gjmsNonlinearRHS_of_isConformalBounded hn hnm hε hα0 hα hC
    hu_cont.aestronglyMeasurable hu_cb
  have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ (2 * m - n : ℕ)) / (1 + ‖y‖ ^ (2 * m + n : ℕ))) volume :=
    ((measurable_const.add (measurable_norm.pow_const _)).div
      (measurable_const.add (measurable_norm.pow_const _))).aestronglyMeasurable
  refine (hF_int.const_mul c₁⁻¹).mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (gjmsNonlinearRHS_pos hε (pos_of_isConformalBounded hC hu_cb y)).le]
  have hinv : 1 / (1 + ‖y‖ ^ (2 * m + n : ℕ)) ≤ c₁⁻¹ * gjmsNonlinearRHS m n ε α u y := by
    rw [le_inv_mul_iff₀ hc₁, mul_one_div]; exact hF_lo y
  calc (1 + ‖y‖ ^ (2 * m - n : ℕ)) / (1 + ‖y‖ ^ (2 * m + n : ℕ))
      = (1 + ‖y‖ ^ (2 * m - n : ℕ)) * (1 / (1 + ‖y‖ ^ (2 * m + n : ℕ))) := by ring
    _ ≤ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * (c₁⁻¹ * gjmsNonlinearRHS m n ε α u y) := by gcongr
    _ = c₁⁻¹ * ((1 + ‖y‖ ^ (2 * m - n : ℕ)) * gjmsNonlinearRHS m n ε α u y) := by ring

private theorem exists_radius_setIntegral_compl_le {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hH_int : Integrable H volume)
    (hH_nn : ∀ y, 0 ≤ H y) {R_min η : ℝ} (hη : 0 < η) :
    ∃ R ≥ R_min, ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, H y ≤ η := by
  have htend : Tendsto (fun k : ℕ ↦
      ∫ y, (ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ))ᶜ.indicator H y) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence H (fun k ↦
      hH_int.aestronglyMeasurable.indicator measurableSet_ball.compl) hH_int
      (fun k ↦ Filter.Eventually.of_forall fun y ↦ ?_) (Filter.Eventually.of_forall fun y ↦ ?_)
    · by_cases hy : y ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ))ᶜ
      · rw [indicator_of_mem hy, Real.norm_of_nonneg (hH_nn y)]
      · rw [indicator_of_notMem hy, norm_zero]; exact hH_nn y
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖y‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ indicator_of_notMem ?_ H
      simp only [mem_compl_iff, mem_ball_zero_iff, not_not]
      exact lt_of_lt_of_le hN (Nat.cast_le.mpr hk)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htend η hη
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge R_min
  refine ⟨((max N₁ N₂ : ℕ) : ℝ), hN₂.trans (Nat.cast_le.mpr (le_max_right N₁ N₂)), ?_⟩
  have hlt := hN₁ (max N₁ N₂) (le_max_left N₁ N₂)
  rw [Real.dist_eq, sub_zero, integral_indicator measurableSet_ball.compl] at hlt
  exact (le_abs_self _).trans hlt.le

/-- Polynomial-weight integrability of `y ↦ ‖x - y‖ ^ k * g y`. -/
theorem integrable_norm_sub_pow_mul {k n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg : Integrable (fun y ↦ (1 + ‖y‖ ^ k) * ‖g y‖) volume)
    (x : EuclideanSpace ℝ (Fin n)) : Integrable (fun y ↦ ‖x - y‖ ^ k * g y) volume := by
  let Cₓ : ℝ := (2 : ℝ) ^ k * max 1 (‖x‖ ^ k)
  refine (hg.const_mul Cₓ).mono'
    ((((measurable_const.sub measurable_id).norm.pow_const k).aestronglyMeasurable).mul hg_meas)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  have hpow : ‖x - y‖ ^ k ≤ (2 : ℝ) ^ k * (max ‖x‖ ‖y‖) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
      (by linarith [norm_sub_le x y, le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖]) k
  have h2k : (0 : ℝ) ≤ (2 : ℝ) ^ k := pow_nonneg (by norm_num) k
  have hxy : ‖x - y‖ ^ k ≤ Cₓ * (1 + ‖y‖ ^ k) := by
    rcases le_total ‖x‖ ‖y‖ with hle | hle
    · rw [max_eq_right hle] at hpow
      have h1 : (1 : ℝ) ≤ max 1 (‖x‖ ^ k) := le_max_left _ _
      have h2 : ‖y‖ ^ k ≤ 1 + ‖y‖ ^ k := by linarith [pow_nonneg (norm_nonneg y) k]
      calc ‖x - y‖ ^ k ≤ (2 : ℝ) ^ k * 1 * (1 + ‖y‖ ^ k) := by nlinarith
        _ ≤ Cₓ * (1 + ‖y‖ ^ k) := by dsimp only [Cₓ]; gcongr
    · rw [max_eq_left hle] at hpow
      have h1 : ‖x‖ ^ k ≤ max 1 (‖x‖ ^ k) := le_max_right _ _
      have h2 : (1 : ℝ) ≤ 1 + ‖y‖ ^ k := by linarith [pow_nonneg (norm_nonneg y) k]
      calc ‖x - y‖ ^ k ≤ Cₓ * 1 := by dsimp only [Cₓ]; nlinarith
        _ ≤ Cₓ * (1 + ‖y‖ ^ k) := by gcongr
  calc ‖x - y‖ ^ k * ‖g y‖ ≤ (Cₓ * (1 + ‖y‖ ^ k)) * ‖g y‖ := by gcongr
    _ = Cₓ * ((1 + ‖y‖ ^ k) * ‖g y‖) := by ring

/-- Hyperplane reflection is a measurable embedding. -/
theorem measurableEmbedding_reflectPlane (n : ℕ) (hn : 1 ≤ n) (lam : ℝ) :
    MeasurableEmbedding (reflectPlane n hn lam) := by
  have hcont : Continuous (reflectPlane n hn lam) :=
    (continuous_reflectPlane_prod n hn).comp (continuous_const.prodMk continuous_id)
  exact (Homeomorph.mk
    { toFun := reflectPlane n hn lam, invFun := reflectPlane n hn lam,
      left_inv := reflectPlane_reflectPlane n hn lam,
      right_inv := reflectPlane_reflectPlane n hn lam } hcont hcont).measurableEmbedding

/-- Half-space integrability of the kernel-weighted combinations `F(y^λ) + s * F(y)`. -/
theorem integrableOn_movingPlaneKernel_pm {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {γ ε α lam : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (s : ℝ)
    (hF_meas : AEStronglyMeasurable (gjmsNonlinearRHS m n ε α u) volume)
    (hF_int : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) *
      ‖gjmsNonlinearRHS m n ε α u y‖) volume)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ halfSpace n hn lam) :
    IntegrableOn (fun y ↦ (y ⟨0, hn⟩ - lam) * movingPlaneKernel m n hn γ lam x y *
        (gjmsNonlinearRHS m n ε α u (reflectPlane n hn lam y) +
          s * gjmsNonlinearRHS m n ε α u y))
      (halfSpace n hn lam) volume := by
  set F := gjmsNonlinearRHS m n ε α u; set N : ℕ := 2 * m - n
  have h1 : Integrable (fun y ↦ (‖reflectPlane n hn lam x - y‖ ^ N - ‖x - y‖ ^ N) * F y) volume :=
    ((integrable_norm_sub_pow_mul hF_meas hF_int (reflectPlane n hn lam x)).sub
      (integrable_norm_sub_pow_mul hF_meas hF_int x)).congr
      (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)
  have h2 : Integrable (fun y ↦ (‖reflectPlane n hn lam x - y‖ ^ N - ‖x - y‖ ^ N) *
      F (reflectPlane n hn lam y)) volume := by
    have hcomp := (((measurePreserving_reflectPlane n hn lam).integrable_comp_emb
      (measurableEmbedding_reflectPlane n hn lam)).mpr h1).neg
    refine hcomp.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.neg_apply, Function.comp_apply]
    rw [norm_reflectPlane_sub_reflectPlane, norm_reflectPlane_sub]; ring
  have hcomb : Integrable (fun y ↦ (‖x‖ ^ ((2 : ℝ) + n - 2 * m) * γ / (x ⟨0, hn⟩ - lam)) *
      ((‖reflectPlane n hn lam x - y‖ ^ N - ‖x - y‖ ^ N) *
        (F (reflectPlane n hn lam y) + s * F y))) volume :=
    ((h2.add (h1.const_mul s)).const_mul
      (‖x‖ ^ ((2 : ℝ) + n - 2 * m) * γ / (x ⟨0, hn⟩ - lam))).congr
      (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply]; ring)
  refine hcomb.integrableOn.congr_fun (fun y _ ↦ ?_) (measurableSet_halfSpace hn lam)
  have hx_sub : x ⟨0, hn⟩ - lam ≠ 0 := (sub_pos.mpr (mem_halfSpace_iff.mp hx)).ne'
  have hne : x ≠ y ∨ reflectPlane n hn lam x ≠ y := by
    by_contra h; push Not at h; rcases h with ⟨rfl, hxly⟩
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, hn⟩) hxly
    simp only [reflectPlane_apply_zero] at h0; linarith [mem_halfSpace_iff.mp hx]
  have hfac := norm_sub_pow_sub_reflectPlane_eq hn hnm lam hne
  rw [movingPlaneKernel_apply]
  have hsub : ‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ) - ‖x - y‖ ^ (2 * m - n : ℕ) =
      -(4 * (x ⟨0, hn⟩ - lam) * (lam - y ⟨0, hn⟩) /
        (‖x - y‖ ^ (2 * m - n : ℕ) + ‖reflectPlane n hn lam x - y‖ ^ (2 * m - n : ℕ)) *
        movingPlanePolyTilde m n hn lam x y) := by linarith
  dsimp only [N]; rw [hsub]; field_simp [hx_sub]; ring

/-- A nonnegative integrable function on an open set that is continuous and strictly positive at
one point of the set has a strictly positive set integral. -/
theorem setIntegral_pos_of_continuous_on_open {n : ℕ} (hn : 1 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs_open : IsOpen s)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_int : IntegrableOn g s volume)
    (hg_nn : ∀ y ∈ s, 0 ≤ g y) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ s)
    (hg_cont : ContinuousAt g x₀) (hg_pos : 0 < g x₀) : 0 < ∫ y in s, g y := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hs_open x₀ hx₀
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hg_cont (g x₀ / 2) (by linarith)
  let r : ℝ := min r₁ r₂
  have hball_sub : ball x₀ r ⊆ s := (ball_subset_ball (min_le_left r₁ r₂)).trans hr₁_sub
  have hval_ge : ∀ y ∈ ball x₀ r, g x₀ / 2 ≤ g y := fun y hy ↦ by
    have hclose := hr₂ (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right r₁ r₂))
    rw [Real.dist_eq] at hclose; linarith [(abs_lt.mp hclose).1]
  have hball_int : ∫ y in ball x₀ r, (g x₀ / 2) ≤ ∫ y in ball x₀ r, g y :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (hg_int.mono_set hball_sub) measurableSet_ball hval_ge
  have hmono : ∫ y in ball x₀ r, g y ≤ ∫ y in s, g y :=
    setIntegral_mono_set hg_int
      ((ae_restrict_iff' hs_open.measurableSet).mpr (Filter.Eventually.of_forall hg_nn))
      hball_sub.eventuallySubset
  have hvol_pos : 0 < volume.real (ball x₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (lt_min hr₁_pos hr₂_pos)).ne'
      measure_ball_lt_top.ne
  rw [setIntegral_const, smul_eq_mul] at hball_int
  exact lt_of_lt_of_le (mul_pos hvol_pos (by linarith)) (hball_int.trans hmono)

/-! ### Section 3: Exterior Positivity Perturbation Lemma (Lemma 4.4) -/

private theorem exists_tail_bound_with_kernel {m n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {γ lamMax C₃ R₂ θ c₀ : ℝ} (hγ : 0 < γ) (hC₃ : 0 < C₃)
    (hR₂ : 2 ≤ R₂) (hθ : 0 < θ) (hc₀ : 0 < c₀)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF_cont : Continuous F) (hF_pos : ∀ y, 0 < F y)
    (hF_sum : ∀ lam ∈ Set.Icc 0 lamMax, ∀ y,
      F (reflectPlane n (by omega) lam y) + F y ≤ C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ)))
    (hH_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖y‖ ^ (2 * m - n : ℕ)) / (1 + ‖y‖ ^ (2 * m + n : ℕ))) volume)
    (hR₂_tail : ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ,
      (1 + ‖y‖ ^ (2 * m - n : ℕ)) / (1 + ‖y‖ ^ (2 * m + n : ℕ)) ≤
        min (θ * c₀ / (64 * γ * C₃))
          (θ * c₀ / (16 * (4 * γ * (2 * m - n : ℕ) * (2 : ℝ) ^ (2 * m - n - 2 : ℕ)) * C₃))) :
    ∃ R₃ ≥ max (2 * R₂) 2, ∀ lam ∈ Set.Icc 0 lamMax,
      ∀ x ∈ halfSpace n (by omega) lam, R₃ ≤ ‖x‖ →
        ∫ y in halfSpace n (by omega) lam \ ball 0 R₂,
          (y ⟨0, by omega⟩ - lam) * movingPlaneKernel m n (by omega) γ lam x y *
            (F (reflectPlane n (by omega) lam y) + F y) ≤ θ * c₀ / 4 := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  set N : ℕ := 2 * m - n; have hN : 1 ≤ N := by omega
  let H : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (1 + ‖y‖ ^ N) / (1 + ‖y‖ ^ (2 * m + n : ℕ))
  have hH_nn : ∀ y, 0 ≤ H y := fun y ↦ by dsimp only [H]; positivity
  have hgap_cases : N = 1 ∨ 3 ≤ N := by rcases hn_odd with ⟨k, rfl⟩; omega
  have hKsum_meas : ∀ (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      AEStronglyMeasurable (fun y ↦ (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y *
        (F (reflectPlane n hn1 lam y) + F y)) volume := fun lam x ↦
    ((((EuclideanSpace.proj (⟨0, hn1⟩ : Fin n)).continuous.sub continuous_const).measurable.mul
      (measurable_movingPlaneKernel hn1 γ lam x)).aestronglyMeasurable).mul
      (((hF_cont.comp ((continuous_reflectPlane_prod n hn1).comp
        (continuous_const.prodMk continuous_id))).add hF_cont).aestronglyMeasurable)
  have hKsum_nn : ∀ {lam : ℝ} {x y : EuclideanSpace ℝ (Fin n)}, y ∈ halfSpace n hn1 lam →
      0 ≤ (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y *
        (F (reflectPlane n hn1 lam y) + F y) := fun {lam x y} hy ↦
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (mem_halfSpace_iff.mp hy).le)
      (movingPlaneKernel_nonneg hn1 hγ.le x y))
      (by linarith [hF_pos y, hF_pos (reflectPlane n hn1 lam y)])
  rcases hgap_cases with hgap1 | hgap3
  · let volB1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let K_ann : ℝ :=
      8 * γ * C₃ * (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) * volB1 * (4 : ℝ) ^ (n - 1 : ℕ)
    refine ⟨max (max (2 * R₂) 2) (8 * K_ann / (θ * c₀) + 1), le_max_left _ _,
      fun lam hlam x hx hxR₃ ↦ ?_⟩
    have hx_ge2 : 2 ≤ ‖x‖ := ((le_max_right (2 * R₂) 2).trans (le_max_left _ _)).trans hxR₃
    have hx0 : 0 < ‖x‖ := by linarith
    let cLoc : ℝ := 8 * γ * C₃ * (2 : ℝ) ^ (2 * n + 1) / ‖x‖ ^ (2 * n - 1 : ℕ)
    let dom : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      (ball (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ.indicator (fun z ↦ 8 * γ * C₃ * H z) y +
      (ball x (4 * ‖x‖)).indicator (fun z ↦ cLoc * ‖x - z‖ ^ (-1 : ℝ)) y
    have hexp_loc : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (-1 : ℝ) := by
      rw [finrank_euclideanSpace_fin]; linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
    have h1_int : Integrable (fun y ↦
        (ball (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ.indicator (fun z ↦ 8 * γ * C₃ * H z) y) volume :=
      (integrable_indicator_iff measurableSet_ball.compl).mpr (hH_int.const_mul _).integrableOn
    have h2_int : Integrable (fun y ↦
        (ball x (4 * ‖x‖)).indicator (fun z ↦ cLoc * ‖x - z‖ ^ (-1 : ℝ)) y) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr
        ((TauCeti.integrableOn_norm_sub_rpow_ball hexp_loc x).const_mul cLoc)
    have hdom_int : Integrable dom volume := h1_int.add h2_int
    have hmeas_s : MeasurableSet (halfSpace n hn1 lam \ ball 0 R₂) :=
      (measurableSet_halfSpace hn1 lam).diff measurableSet_ball
    have hle_ae : ∀ᵐ y ∂volume, y ∈ halfSpace n hn1 lam \ ball 0 R₂ →
        (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y *
          (F (reflectPlane n hn1 lam y) + F y) ≤ dom y := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy_ne hy
      have hxy : x ≠ y := fun h ↦ hy_ne h.symm
      have hker := movingPlaneKernel_upper_bound_one_general hn1 hgap1 hγ.le (lam := lam) hxy
      have hker_nn := movingPlaneKernel_nonneg (m := m) hn1 hγ.le (lam := lam) x y
      have hy_le : y ⟨0, hn1⟩ - lam ≤ ‖y‖ := by linarith [coord_zero_le_norm hn1 y, hlam.1]
      have hF_nn : 0 ≤ F (reflectPlane n hn1 lam y) + F y :=
        by linarith [hF_pos y, hF_pos (reflectPlane n hn1 lam y)]
      have hstep : (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y *
          (F (reflectPlane n hn1 lam y) + F y) ≤
          ‖y‖ * (4 * γ * (‖x‖ / ‖x - y‖)) * (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) :=
        mul_le_mul (mul_le_mul hy_le hker hker_nn (norm_nonneg y)) (hF_sum lam hlam y) hF_nn
          (by positivity)
      have hdom1_nn : 0 ≤ (ball (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ.indicator
          (fun z ↦ 8 * γ * C₃ * H z) y :=
        indicator_nonneg (fun z _ ↦ mul_nonneg (by positivity) (hH_nn z)) y
      have hdom2_nn : 0 ≤ (ball x (4 * ‖x‖)).indicator
          (fun z ↦ cLoc * ‖x - z‖ ^ (-1 : ℝ)) y := indicator_nonneg (fun _ _ ↦ by positivity) y
      by_cases hnear : ‖y‖ < ‖x‖ / 2 ∨ 2 * ‖x‖ < ‖y‖
      · have hdist_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
          rcases hnear with hlt | hgt
          · linarith [norm_sub_norm_le x y]
          · have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith
        have hquot2 : ‖x‖ / ‖x - y‖ ≤ 2 := by
          rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))]; linarith
        have hle1 : ‖y‖ * (4 * γ * (‖x‖ / ‖x - y‖)) * (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) ≤
            8 * γ * C₃ * H y := by
          have hy1 : ‖y‖ ≤ 1 + ‖y‖ ^ N := by rw [hgap1, pow_one]; linarith
          have h4 : 4 * γ * (‖x‖ / ‖x - y‖) ≤ 8 * γ := by nlinarith
          calc ‖y‖ * (4 * γ * (‖x‖ / ‖x - y‖)) * (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ)))
              ≤ (1 + ‖y‖ ^ N) * (8 * γ) * (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) := by gcongr
            _ = 8 * γ * C₃ * H y := by dsimp only [H]; ring
        dsimp only [dom]; rw [indicator_of_mem hy.2]; linarith
      · push Not at hnear; rcases hnear with ⟨hy_ge, hy_le'⟩
        have hy_ball : y ∈ ball x (4 * ‖x‖) := by
          rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith [norm_sub_le x y]
        have hden_ge : (‖x‖ / 2) ^ (2 * n + 1) ≤ 1 + ‖y‖ ^ (2 * m + n : ℕ) := by
          rw [show 2 * m + n = 2 * n + 1 by omega]
          linarith [pow_le_pow_left₀ (by positivity) hy_ge (2 * n + 1)]
        have hle2 : ‖y‖ * (4 * γ * (‖x‖ / ‖x - y‖)) * (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) ≤
            cLoc * ‖x - y‖ ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]
          have hpow_simp : ‖x‖ * ‖x‖ / (‖x‖ / 2) ^ (2 * n + 1) =
              (2 : ℝ) ^ (2 * n + 1) / ‖x‖ ^ (2 * n - 1 : ℕ) := by
            rw [div_pow, div_div_eq_mul_div,
              show ‖x‖ ^ (2 * n + 1) = ‖x‖ ^ 2 * ‖x‖ ^ (2 * n - 1 : ℕ) by
                rw [← pow_add]; congr 1; omega]
            field_simp
          calc ‖y‖ * (4 * γ * (‖x‖ / ‖x - y‖)) * (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ)))
              ≤ (2 * ‖x‖) * (4 * γ * (‖x‖ / ‖x - y‖)) * (C₃ / (‖x‖ / 2) ^ (2 * n + 1)) := by
                gcongr
            _ = 8 * γ * C₃ * (‖x‖ * ‖x‖ / (‖x‖ / 2) ^ (2 * n + 1)) * ‖x - y‖⁻¹ := by ring
            _ = cLoc * ‖x - y‖⁻¹ := by rw [hpow_simp]; dsimp only [cLoc]; ring
        dsimp only [dom]; rw [indicator_of_mem hy_ball]; linarith
    have hint_lhs : IntegrableOn (fun y ↦ (y ⟨0, hn1⟩ - lam) *
        movingPlaneKernel m n hn1 γ lam x y * (F (reflectPlane n hn1 lam y) + F y))
        (halfSpace n hn1 lam \ ball 0 R₂) volume := by
      refine hdom_int.integrableOn.mono' (hKsum_meas lam x).restrict ?_
      rw [ae_restrict_iff' hmeas_s]
      filter_upwards [hle_ae] with y hy_imp hy
      rw [Real.norm_of_nonneg (hKsum_nn hy.1)]; exact hy_imp hy
    refine ((setIntegral_mono_on_ae hint_lhs hdom_int.integrableOn hmeas_s hle_ae).trans
      (setIntegral_le_integral hdom_int (Filter.Eventually.of_forall fun y ↦ add_nonneg
        (indicator_nonneg (fun z _ ↦ mul_nonneg (by positivity) (hH_nn z)) y)
        (indicator_nonneg (fun _ _ ↦ by positivity) y)))).trans ?_
    dsimp only [dom]
    rw [integral_add h1_int h2_int, integral_indicator measurableSet_ball.compl,
      integral_indicator measurableSet_ball, integral_const_mul, integral_const_mul,
      TauCeti.integral_norm_sub_rpow_ball hexp_loc (by positivity : 0 ≤ 4 * ‖x‖) x,
      finrank_euclideanSpace_fin]
    have hterm1 : 8 * γ * C₃ * ∫ z in (ball (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ, H z ≤
        θ * c₀ / 8 := by
      calc 8 * γ * C₃ * ∫ z in (ball (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ, H z
          ≤ 8 * γ * C₃ * (θ * c₀ / (64 * γ * C₃)) := by
            gcongr; exact hR₂_tail.trans (min_le_left _ _)
        _ = θ * c₀ / 8 := by field_simp; ring
    have hterm2 : cLoc * ((n : ℝ) * volB1 * ((4 * ‖x‖) ^ ((n : ℝ) + -1) / ((n : ℝ) + -1))) ≤
        θ * c₀ / 8 := by
      have hn1_cast : (n : ℝ) + -1 = ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hn1, Nat.cast_one]; ring
      have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + -1 := by
        have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hvol_nn : 0 ≤ volB1 := measureReal_nonneg
      rw [hn1_cast, Real.rpow_natCast, mul_pow, ← hn1_cast]
      have hdiv_le : (4 : ℝ) ^ (n - 1 : ℕ) * ‖x‖ ^ (n - 1 : ℕ) / ((n : ℝ) + -1) ≤
          (4 : ℝ) ^ (n - 1 : ℕ) * ‖x‖ ^ (n - 1 : ℕ) := div_le_self (by positivity) hn1_ge1
      have hx_pow_le : ‖x‖ ^ (n - 1 : ℕ) / ‖x‖ ^ (2 * n - 1 : ℕ) ≤ 1 / ‖x‖ := by
        rw [show 2 * n - 1 = (n - 1) + n by omega, pow_add, div_mul_eq_div_div,
          div_self (pow_ne_zero _ hx0.ne')]
        exact div_le_div_of_nonneg_left zero_le_one hx0
          (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ ‖x‖) hn1)
      have hR₃_bound : K_ann / ‖x‖ ≤ θ * c₀ / 8 := by
        have h1 : 8 * K_ann / (θ * c₀) ≤ ‖x‖ :=
          (by linarith : 8 * K_ann / (θ * c₀) ≤ 8 * K_ann / (θ * c₀) + 1).trans
            ((le_max_right _ _).trans hxR₃)
        rw [div_le_iff₀ (by positivity)] at h1; rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
      calc cLoc * ((n : ℝ) * volB1 * ((4 : ℝ) ^ (n - 1 : ℕ) * ‖x‖ ^ (n - 1 : ℕ) / ((n : ℝ) + -1)))
          ≤ cLoc * ((n : ℝ) * volB1 * ((4 : ℝ) ^ (n - 1 : ℕ) * ‖x‖ ^ (n - 1 : ℕ))) := by gcongr
        _ = K_ann * (‖x‖ ^ (n - 1 : ℕ) / ‖x‖ ^ (2 * n - 1 : ℕ)) := by
            dsimp only [cLoc, K_ann]; ring
        _ ≤ K_ann * (1 / ‖x‖) := by gcongr
        _ = K_ann / ‖x‖ := by ring
        _ ≤ θ * c₀ / 8 := hR₃_bound
    linarith
  · let C_P : ℝ := 4 * γ * (N : ℝ) * (2 : ℝ) ^ (N - 2 : ℕ)
    have hCP_pos : 0 < C_P := by positivity
    refine ⟨max (2 * R₂) 2, le_rfl, fun lam hlam x hx hxR₃ ↦ ?_⟩
    have hx_ge1 : 1 ≤ ‖x‖ := by linarith [le_max_right (2 * R₂) 2]
    have hx0 : 0 < ‖x‖ := by linarith
    have hnm3 : (n : ℝ) + 3 ≤ 2 * (m : ℝ) := by exact_mod_cast (show n + 3 ≤ 2 * m by omega)
    have hx_rpow_le1 : ‖x‖ ^ ((2 : ℝ) + n - 2 * m) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx_ge1 (by linarith)
    have hmeas_s : MeasurableSet (halfSpace n hn1 lam \ ball 0 R₂) :=
      (measurableSet_halfSpace hn1 lam).diff measurableSet_ball
    have hle : ∀ y ∈ halfSpace n hn1 lam \ ball 0 R₂,
        (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y *
          (F (reflectPlane n hn1 lam y) + F y) ≤ 4 * C_P * C₃ * H y := fun y hy ↦ by
      have hker := movingPlaneKernel_upper_bound_ge_three_general hn1 hgap3 hγ.le hlam.1
        (mem_halfSpace_iff.mp hx).le hx0 y
      have hmul_y : ‖x‖ ^ ((2 : ℝ) + n - 2 * m) * ‖y‖ ^ (N - 2 : ℕ) ≤ ‖y‖ ^ (N - 2 : ℕ) :=
        mul_le_of_le_one_left (pow_nonneg (norm_nonneg y) _) hx_rpow_le1
      have hker2 : movingPlaneKernel m n hn1 γ lam x y ≤ C_P * (1 + ‖y‖ ^ (N - 2 : ℕ)) :=
        hker.trans (mul_le_mul_of_nonneg_left (by linarith) hCP_pos.le)
      have hy_ge1 : 1 ≤ ‖y‖ := by
        have := hy.2; rw [mem_ball_zero_iff, not_lt] at this; linarith
      have hpow_le : ‖y‖ * (1 + ‖y‖ ^ (N - 2 : ℕ)) ≤ 4 * (1 + ‖y‖ ^ N) := by
        have h1 : ‖y‖ ≤ ‖y‖ ^ N := by
          simpa only [pow_one] using pow_le_pow_right₀ hy_ge1 hN
        have h2 : ‖y‖ * ‖y‖ ^ (N - 2 : ℕ) ≤ ‖y‖ ^ N := by
          rw [← pow_succ']; exact pow_le_pow_right₀ hy_ge1 (by omega)
        nlinarith [pow_nonneg (norm_nonneg y) N]
      calc (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y *
            (F (reflectPlane n hn1 lam y) + F y)
          ≤ (‖y‖ * (C_P * (1 + ‖y‖ ^ (N - 2 : ℕ)))) * (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) :=
            mul_le_mul (mul_le_mul (by linarith [coord_zero_le_norm hn1 y, hlam.1]) hker2
              (movingPlaneKernel_nonneg hn1 hγ.le x y) (norm_nonneg y)) (hF_sum lam hlam y)
              (by linarith [hF_pos y, hF_pos (reflectPlane n hn1 lam y)]) (by positivity)
        _ = C_P * (‖y‖ * (1 + ‖y‖ ^ (N - 2 : ℕ))) * (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) := by ring
        _ ≤ C_P * (4 * (1 + ‖y‖ ^ N)) * (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) := by gcongr
        _ = 4 * C_P * C₃ * H y := by dsimp only [H]; ring
    have hint_lhs : IntegrableOn (fun y ↦ (y ⟨0, hn1⟩ - lam) *
        movingPlaneKernel m n hn1 γ lam x y * (F (reflectPlane n hn1 lam y) + F y))
        (halfSpace n hn1 lam \ ball 0 R₂) volume := by
      refine (hH_int.const_mul (4 * C_P * C₃)).integrableOn.mono' (hKsum_meas lam x).restrict ?_
      rw [ae_restrict_iff' hmeas_s]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      rw [Real.norm_of_nonneg (hKsum_nn hy.1)]; exact hle y hy
    have hsub_compl : halfSpace n hn1 lam \ ball 0 R₂ ⊆ (ball 0 R₂)ᶜ := fun _ hy ↦ hy.2
    calc ∫ y in halfSpace n hn1 lam \ ball 0 R₂,
          (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y *
            (F (reflectPlane n hn1 lam y) + F y)
        ≤ ∫ y in halfSpace n hn1 lam \ ball 0 R₂, 4 * C_P * C₃ * H y :=
          setIntegral_mono_on hint_lhs (hH_int.const_mul _).integrableOn hmeas_s hle
      _ ≤ ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ, 4 * C_P * C₃ * H y :=
          setIntegral_mono_set (hH_int.const_mul _).integrableOn
            (Filter.Eventually.of_forall fun y ↦ mul_nonneg (by positivity) (hH_nn y))
            hsub_compl.eventuallySubset
      _ = 4 * C_P * C₃ * ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ, H y :=
          integral_const_mul _ _
      _ ≤ 4 * C_P * C₃ * (θ * c₀ / (16 * C_P * C₃)) := by
          gcongr; exact hR₂_tail.trans (min_le_right _ _)
      _ = θ * c₀ / 4 := by field_simp; ring

/-- Parameterized form of the exterior positivity perturbation lemma assuming explicit
monotonicity of `gjmsNonlinearRHS` across the plane `lamBar`. -/
theorem exists_radius_delta_movingPlaneDiff_pos_of_mono {m n : ℕ} (hn_odd : Odd n)
    (hn : 3 ≤ n) (hnm : n < 2 * m) {γ εStar C α₀ ε α : ℝ} (hγ : 0 < γ) (hεStar0 : 0 < εStar)
    (hC : 1 ≤ C) (hα₀_pos : 0 < α₀) (hε0 : 0 ≤ ε) (hεS : ε ≤ εStar)
    (hα : α ∈ Set.Icc α₀ (((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cont : Continuous u) (hu_cb : IsConformalBounded m n C u)
    (hu_eq : ∀ x, u x = γ * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u y)
    {lamBar : ℝ} (hlamBar : 0 < lamBar)
    (hF_le : ∀ x ∈ halfSpace n (by omega) lamBar,
      0 ≤ movingPlaneDiff n (by omega) u lamBar x →
        gjmsNonlinearRHS m n ε α u x ≤
          gjmsNonlinearRHS m n ε α u (reflectPlane n (by omega) lamBar x))
    (hF_lt : ∀ x ∈ halfSpace n (by omega) lamBar,
      0 < movingPlaneDiff n (by omega) u lamBar x →
        gjmsNonlinearRHS m n ε α u x <
          gjmsNonlinearRHS m n ε α u (reflectPlane n (by omega) lamBar x))
    (hw_nn : ∀ x ∈ halfSpace n (by omega) lamBar, 0 ≤ movingPlaneDiff n (by omega) u lamBar x)
    (hw_pos₀ : ∃ x₀ ∈ halfSpace n (by omega) lamBar,
      0 < movingPlaneDiff n (by omega) u lamBar x₀) :
    ∃ R > 0, ∃ δ ∈ Set.Ioo 0 lamBar,
      ∀ lam ∈ Set.Ioo (lamBar - δ) lamBar,
        ∀ x ∈ halfSpace n (by omega) lam \ Metric.ball 0 R,
          0 < movingPlaneDiff n (by omega) u lam x := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα.1
  have hu_pos : ∀ y, 0 < u y := pos_of_isConformalBounded hC hu_cb
  set F := gjmsNonlinearRHS m n ε α u; set N : ℕ := 2 * m - n; have hN : 1 ≤ N := by omega
  have hF_cont : Continuous F := continuous_gjmsNonlinearRHS hu_cont hu_pos
  have hF_pos : ∀ y, 0 < F y := fun y ↦ gjmsNonlinearRHS_pos hε0 (hu_pos y)
  obtain ⟨c₁, hc₁, C₁, hC₁, hF_bounds⟩ :=
    gjmsNonlinearRHS_bounds_of_isConformalBounded (m := m) (n := n) hnm hεStar0.le hC
  have hF_int : Integrable (fun y ↦ (1 + ‖y‖ ^ N) * ‖F y‖) volume :=
    integrable_weighted_gjmsNonlinearRHS_of_isConformalBounded hn1 hnm hε0 hα_pos hα.2 hC
      hu_cont.aestronglyMeasurable hu_cb
  let H : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 + ‖y‖ ^ N) / (1 + ‖y‖ ^ (2 * m + n : ℕ))
  have hH_nn : ∀ y, 0 ≤ H y := fun y ↦ by dsimp only [H]; positivity
  have hH_int : Integrable H volume := integrable_ratio_of_isConformalBounded hn1 hnm hε0 hα_pos
    hα.2 hC hc₁ hu_cont hu_cb fun y ↦ (hF_bounds hε0 hεS hα_pos hα.2 hu_cb y).1
  obtain ⟨C₃, hC₃, hF_sum⟩ := gjmsNonlinearRHS_sum_bound_uniform (m := m) (lamMax := lamBar + 1)
    hn1 hC₁ fun y ↦ (hF_bounds hε0 hεS hα_pos hα.2 hu_cb y).2
  have hnorm_le_one_add : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ 1 + ‖y‖ ^ N := fun y ↦ by
    by_cases h1 : ‖y‖ ≤ 1
    · linarith [pow_nonneg (norm_nonneg y) N]
    · push Not at h1
      have := pow_le_pow_right₀ h1.le hN; rw [pow_one] at this; linarith
  let g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun lam y ↦ (y ⟨0, hn1⟩ - lam) * (F (reflectPlane n hn1 lam y) - F y)
  have hg_cont : ∀ lam, Continuous (g lam) := fun lam ↦
    ((EuclideanSpace.proj (⟨0, hn1⟩ : Fin n)).continuous.sub continuous_const).mul
      ((hF_cont.comp ((continuous_reflectPlane_prod n hn1).comp
        (continuous_const.prodMk continuous_id))).sub hF_cont)
  have hg_dom : ∀ lam ∈ Set.Icc 0 (lamBar + 1), ∀ y : EuclideanSpace ℝ (Fin n),
      ‖(halfSpace n hn1 lam).indicator (g lam) y‖ ≤ (lamBar + 2) * C₃ * H y := fun lam hlam y ↦ by
    by_cases hy : y ∈ halfSpace n hn1 lam
    · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_mul,
        abs_of_pos (sub_pos.mpr (mem_halfSpace_iff.mp hy))]
      have hcoord : y ⟨0, hn1⟩ - lam ≤ (lamBar + 2) * (1 + ‖y‖ ^ N) := by
        have h1 : y ⟨0, hn1⟩ - lam ≤ ‖y‖ := by linarith [coord_zero_le_norm hn1 y, hlam.1]
        nlinarith [hnorm_le_one_add y, pow_nonneg (norm_nonneg y) N]
      have hFdiff : |F (reflectPlane n hn1 lam y) - F y| ≤ C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ)) :=
        (abs_sub _ _).trans (by
          rw [abs_of_pos (hF_pos _), abs_of_pos (hF_pos _)]; exact hF_sum lam hlam y)
      calc (y ⟨0, hn1⟩ - lam) * |F (reflectPlane n hn1 lam y) - F y|
          ≤ ((lamBar + 2) * (1 + ‖y‖ ^ N)) * (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) := by gcongr
        _ = (lamBar + 2) * C₃ * H y := by dsimp only [H]; ring
    · rw [indicator_of_notMem hy, norm_zero]; have := hH_nn y; positivity
  have hg_int : ∀ lam ∈ Set.Icc 0 (lamBar + 1),
      IntegrableOn (g lam) (halfSpace n hn1 lam) volume := fun lam hlam ↦ by
    rw [← integrable_indicator_iff (measurableSet_halfSpace hn1 lam)]
    exact (hH_int.const_mul ((lamBar + 2) * C₃)).mono'
      ((hg_cont lam).aestronglyMeasurable.indicator (measurableSet_halfSpace hn1 lam))
      (Filter.Eventually.of_forall (hg_dom lam hlam))
  obtain ⟨x₀, hx₀, hw₀⟩ := hw_pos₀
  have hI_bar_pos : 0 < ∫ y in halfSpace n hn1 lamBar, g lamBar y :=
    setIntegral_pos_of_continuous_on_open hn1 (isOpen_halfSpace hn1 lamBar)
      (hg_int lamBar ⟨hlamBar.le, by linarith⟩)
      (fun y hy ↦ mul_nonneg (sub_nonneg.mpr (mem_halfSpace_iff.mp hy).le)
        (sub_nonneg.mpr (hF_le y hy (hw_nn y hy)))) hx₀ (hg_cont lamBar).continuousAt
      (mul_pos (sub_pos.mpr (mem_halfSpace_iff.mp hx₀)) (sub_pos.mpr (hF_lt x₀ hx₀ hw₀)))
  set c₀ : ℝ := (∫ y in halfSpace n hn1 lamBar, g lamBar y) / 2
  have hc₀ : 0 < c₀ := by positivity
  have hφ_tend : Tendsto (fun lam : ℝ ↦ ∫ y in halfSpace n hn1 lam, g lam y)
      (𝓝 lamBar) (𝓝 (∫ y in halfSpace n hn1 lamBar, g lamBar y)) := by
    simp_rw [← integral_indicator (measurableSet_halfSpace hn1 _)]
    have hdom_ev : ∀ᶠ lam in 𝓝 lamBar, ∀ᵐ y ∂volume,
        ‖(halfSpace n hn1 lam).indicator (g lam) y‖ ≤ (lamBar + 2) * C₃ * H y := by
      filter_upwards [Icc_mem_nhds (by linarith : (0 : ℝ) < lamBar)
        (by linarith : lamBar < lamBar + 1)] with lam hlam
      exact Filter.Eventually.of_forall (hg_dom lam hlam)
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ (lamBar + 2) * C₃ * H y)
      (Filter.Eventually.of_forall fun lam ↦
        (hg_cont lam).aestronglyMeasurable.indicator (measurableSet_halfSpace hn1 lam))
      hdom_ev (hH_int.const_mul _) ?_
    filter_upwards [compl_mem_ae_iff.mpr (volume_hyperplane_eq_zero hn1 lamBar)] with y hy
    rcases lt_or_gt_of_ne (show y ⟨0, hn1⟩ ≠ lamBar from hy) with hlt | hgt
    · have hev : ∀ᶠ lam in 𝓝 lamBar, (halfSpace n hn1 lam).indicator (g lam) y = 0 := by
        filter_upwards [Ioi_mem_nhds hlt] with lam hlam
        exact indicator_of_notMem (by rw [mem_halfSpace_iff, not_lt]; exact hlam.le) _
      rw [indicator_of_notMem (by rw [mem_halfSpace_iff, not_lt]; exact hlt.le)]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hev : ∀ᶠ lam in 𝓝 lamBar, (halfSpace n hn1 lam).indicator (g lam) y = g lam y := by
        filter_upwards [Iio_mem_nhds hgt] with lam hlam
        exact indicator_of_mem (mem_halfSpace_iff.mpr hlam) _
      rw [indicator_of_mem (mem_halfSpace_iff.mpr hgt)]
      exact ((continuous_const.sub continuous_id).mul ((hF_cont.comp
        ((continuous_reflectPlane_prod n hn1).comp (continuous_id.prodMk continuous_const))).sub
        continuous_const)).continuousAt.tendsto.congr' (hev.mono fun _ h ↦ h.symm)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp hφ_tend c₀ hc₀
  let δ : ℝ := min (lamBar / 2) δ₁
  have hδ_pos : 0 < δ := lt_min (by linarith) hδ₁_pos
  have hc₀_bound : ∀ lam ∈ Set.Ioo (lamBar - δ) lamBar,
      c₀ ≤ ∫ y in halfSpace n hn1 lam, g lam y := fun lam hlam ↦ by
    have hclose := hδ₁ (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlam.2)]
                           linarith [hlam.1, min_le_right (lamBar / 2) δ₁])
    rw [Real.dist_eq] at hclose
    have h2c₀ : ∫ y in halfSpace n hn1 lamBar, g lamBar y = 2 * c₀ := by dsimp only [c₀]; ring
    linarith [(abs_lt.mp hclose).1]
  set θ : ℝ := 2 * (N : ℝ) * γ; have hθ : 0 < θ := by positivity
  let C_P : ℝ := 4 * γ * (N : ℝ) * (2 : ℝ) ^ (N - 2 : ℕ)
  let η_tail : ℝ := min (c₀ / (4 * C₃)) (min (θ * c₀ / (64 * γ * C₃)) (θ * c₀ / (16 * C_P * C₃)))
  obtain ⟨R₂, hR₂_ge, hR₂_tail⟩ := exists_radius_setIntegral_compl_le hH_int hH_nn (R_min := 2)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)) : 0 < η_tail)
  have hR₂_pos : 0 < R₂ := by linarith
  obtain ⟨R₃, _, htail_P⟩ := exists_tail_bound_with_kernel hn_odd hn hnm hγ hC₃ hR₂_ge hθ hc₀
    hF_cont hF_pos hF_sum hH_int (hR₂_tail.trans (min_le_right _ _))
  let M_R₂ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R₂) * (R₂ * C₃) + 1
  have hM_R₂_pos : 0 < M_R₂ :=
    add_pos_of_nonneg_of_pos (mul_nonneg measureReal_nonneg (by positivity)) zero_lt_one
  obtain ⟨R₄, hR₄_pos, hP_unif⟩ := movingPlaneKernel_tendsto_uniform (m := m) hn1 hnm
    (γ := γ) hlamBar.le hR₂_pos.le (by positivity : 0 < θ * c₀ / (4 * M_R₂))
  let R : ℝ := max R₃ R₄
  refine ⟨R, lt_of_lt_of_le hR₄_pos (le_max_right R₃ R₄), δ,
    ⟨hδ_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, fun lam hlam x hx ↦ ?_⟩
  have hlam_pos : 0 < lam := by linarith [hlam.1, min_le_left (lamBar / 2) δ₁]
  have hlam_icc : lam ∈ Set.Icc 0 (lamBar + 1) := ⟨hlam_pos.le, by linarith [hlam.2]⟩
  have hx_norm_ge : R ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx.2
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (lt_of_lt_of_le hR₄_pos (le_max_right _ _)) hx_norm_ge
  have hident := (movingPlaneDiff_mul_eq_integral hn1 hnm hε0 hu_pos hu_eq hF_int hx.1 hx0).2
  set K_intgd : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y * (F (reflectPlane n hn1 lam y) - F y)
  have hK_int : IntegrableOn K_intgd (halfSpace n hn1 lam) volume :=
    (integrableOn_movingPlaneKernel_pm hn1 hnm (-1) hF_cont.aestronglyMeasurable hF_int
      hx.1).congr_fun (fun y _ ↦ by dsimp only [K_intgd]; ring) (measurableSet_halfSpace hn1 lam)
  have hK_sum_int : IntegrableOn (fun y ↦ (y ⟨0, hn1⟩ - lam) *
      movingPlaneKernel m n hn1 γ lam x y * (F (reflectPlane n hn1 lam y) + F y))
      (halfSpace n hn1 lam) volume :=
    (integrableOn_movingPlaneKernel_pm hn1 hnm 1 hF_cont.aestronglyMeasurable hF_int hx.1).congr_fun
      (fun y _ ↦ by ring) (measurableSet_halfSpace hn1 lam)
  have hmeas_in : MeasurableSet (halfSpace n hn1 lam ∩ ball 0 R₂) :=
    (measurableSet_halfSpace hn1 lam).inter measurableSet_ball
  have hmeas_out : MeasurableSet (halfSpace n hn1 lam \ ball 0 R₂) :=
    (measurableSet_halfSpace hn1 lam).diff measurableSet_ball
  have hsplit_ball : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
      IntegrableOn f (halfSpace n hn1 lam) volume →
      ∫ y in halfSpace n hn1 lam, f y = (∫ y in halfSpace n hn1 lam ∩ ball 0 R₂, f y) +
        ∫ y in halfSpace n hn1 lam \ ball 0 R₂, f y := fun hf ↦ by
    rw [← setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right) hmeas_out
      (hf.mono_set inter_subset_left) (hf.mono_set sdiff_subset), inter_union_sdiff]
  have hsplit := hsplit_ball hK_int
  have hout_ge : -(θ * c₀ / 4) ≤ ∫ y in halfSpace n hn1 lam \ ball 0 R₂, K_intgd y := by
    have hbound := htail_P lam hlam_icc x hx.1 ((le_max_left R₃ R₄).trans hx_norm_ge)
    have hmono := setIntegral_mono_on (hK_sum_int.mono_set sdiff_subset).neg
      (hK_int.mono_set sdiff_subset) hmeas_out fun y hy ↦ by
        dsimp only [Pi.neg_apply, K_intgd]
        have h1 : 0 ≤ (y ⟨0, hn1⟩ - lam) * movingPlaneKernel m n hn1 γ lam x y :=
          mul_nonneg (sub_nonneg.mpr (mem_halfSpace_iff.mp hy.1).le)
            (movingPlaneKernel_nonneg hn1 hγ.le x y)
        nlinarith [hF_pos (reflectPlane n hn1 lam y)]
    simp only [Pi.neg_apply, integral_neg] at hmono; linarith
  have hin_ge : θ * c₀ / 2 ≤ ∫ y in halfSpace n hn1 lam ∩ ball 0 R₂, K_intgd y := by
    have hg_out_le : ∫ y in halfSpace n hn1 lam \ ball 0 R₂, g lam y ≤ c₀ / 4 := by
      have hsub_compl : halfSpace n hn1 lam \ ball 0 R₂ ⊆ (ball 0 R₂)ᶜ := fun _ hy ↦ hy.2
      have hle_out : ∀ y ∈ halfSpace n hn1 lam \ ball 0 R₂, g lam y ≤ C₃ * H y := fun y hy ↦ by
        dsimp only [g]
        have hy_le : y ⟨0, hn1⟩ - lam ≤ 1 + ‖y‖ ^ N :=
          (by linarith [coord_zero_le_norm hn1 y, hlam_pos] : y ⟨0, hn1⟩ - lam ≤ ‖y‖).trans
            (hnorm_le_one_add y)
        have hFd : F (reflectPlane n hn1 lam y) - F y ≤ C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ)) := by
          linarith [hF_sum lam hlam_icc y, hF_pos y]
        calc (y ⟨0, hn1⟩ - lam) * (F (reflectPlane n hn1 lam y) - F y)
            ≤ (y ⟨0, hn1⟩ - lam) * (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) :=
              mul_le_mul_of_nonneg_left hFd (sub_nonneg.mpr (mem_halfSpace_iff.mp hy.1).le)
          _ ≤ (1 + ‖y‖ ^ N) * (C₃ / (1 + ‖y‖ ^ (2 * m + n : ℕ))) := by gcongr
          _ = C₃ * H y := by dsimp only [H]; ring
      calc ∫ y in halfSpace n hn1 lam \ ball 0 R₂, g lam y
          ≤ ∫ y in halfSpace n hn1 lam \ ball 0 R₂, C₃ * H y :=
            setIntegral_mono_on ((hg_int lam hlam_icc).mono_set sdiff_subset)
              (hH_int.const_mul C₃).integrableOn hmeas_out hle_out
        _ ≤ ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ, C₃ * H y :=
            setIntegral_mono_set (hH_int.const_mul C₃).integrableOn
              (Filter.Eventually.of_forall fun y ↦ mul_nonneg hC₃.le (hH_nn y))
              hsub_compl.eventuallySubset
        _ = C₃ * ∫ y in (ball (0 : EuclideanSpace ℝ (Fin n)) R₂)ᶜ, H y := integral_const_mul _ _
        _ ≤ C₃ * (c₀ / (4 * C₃)) := by gcongr; exact hR₂_tail.trans (min_le_left _ _)
        _ = c₀ / 4 := by field_simp
    have hg_in_ge : 3 * c₀ / 4 ≤ ∫ y in halfSpace n hn1 lam ∩ ball 0 R₂, g lam y := by
      linarith [hsplit_ball (hg_int lam hlam_icc), hc₀_bound lam hlam]
    have h1_int :=
      ((hg_int lam hlam_icc).mono_set (inter_subset_left (t := ball 0 R₂))).const_mul θ
    have herr_int : IntegrableOn (fun y ↦ (movingPlaneKernel m n hn1 γ lam x y - θ) * g lam y)
        (halfSpace n hn1 lam ∩ ball 0 R₂) volume :=
      ((hK_int.mono_set inter_subset_left).sub h1_int).congr_fun
        (fun y _ ↦ by dsimp only [K_intgd, g, Pi.sub_apply]; ring) hmeas_in
    have herr_ge : -(θ * c₀ / 4) ≤ ∫ y in halfSpace n hn1 lam ∩ ball 0 R₂,
        (movingPlaneKernel m n hn1 γ lam x y - θ) * g lam y := by
      let c_err : ℝ := (θ * c₀ / (4 * M_R₂)) * (R₂ * C₃)
      have hmono := setIntegral_mono_on
        (integrableOn_const (C := -c_err)
          (hs := ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne))
        herr_int hmeas_in fun y hy ↦ by
        have hP := hP_unif lam ⟨hlam_pos.le, hlam.2.le⟩ y
          (ball_subset_closedBall hy.2) x ((le_max_right R₃ R₄).trans hx_norm_ge)
        have hg_abs : |g lam y| ≤ R₂ * C₃ := by
          dsimp only [g]; rw [abs_mul, abs_of_pos (sub_pos.mpr (mem_halfSpace_iff.mp hy.1))]
          have hy_lt : ‖y‖ < R₂ := mem_ball_zero_iff.mp hy.2
          have h2 : |F (reflectPlane n hn1 lam y) - F y| ≤ C₃ := (abs_sub _ _).trans (by
            rw [abs_of_pos (hF_pos _), abs_of_pos (hF_pos _)]
            exact (hF_sum lam hlam_icc y).trans
              (div_le_self hC₃.le (by linarith [pow_nonneg (norm_nonneg y) (2 * m + n)])))
          exact mul_le_mul (by linarith [coord_zero_le_norm hn1 y, hlam_pos]) h2
            (abs_nonneg _) hR₂_pos.le
        have hprod : |(movingPlaneKernel m n hn1 γ lam x y - θ) * g lam y| ≤ c_err := by
          rw [abs_mul]; exact mul_le_mul hP hg_abs (abs_nonneg _) (by positivity)
        linarith [(abs_le.mp hprod).1]
      rw [setIntegral_const, smul_eq_mul] at hmono
      have hvol_le : volume.real (halfSpace n hn1 lam ∩ ball 0 R₂) ≤
          volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R₂) :=
        measureReal_mono inter_subset_right measure_ball_lt_top.ne
      have hbound : volume.real (halfSpace n hn1 lam ∩ ball 0 R₂) * c_err ≤ θ * c₀ / 4 := by
        have hle1 : volume.real (halfSpace n hn1 lam ∩ ball 0 R₂) * (R₂ * C₃) ≤ M_R₂ := by
          have : 0 ≤ R₂ * C₃ := by positivity
          dsimp only [M_R₂]; nlinarith
        calc volume.real (halfSpace n hn1 lam ∩ ball 0 R₂) * c_err
            = (θ * c₀ / (4 * M_R₂)) *
                (volume.real (halfSpace n hn1 lam ∩ ball 0 R₂) * (R₂ * C₃)) := by
                dsimp only [c_err]; ring
          _ ≤ (θ * c₀ / (4 * M_R₂)) * M_R₂ := by gcongr
          _ = θ * c₀ / 4 := by field_simp
      linarith
    have hdecomp : ∫ y in halfSpace n hn1 lam ∩ ball 0 R₂, K_intgd y =
        θ * (∫ y in halfSpace n hn1 lam ∩ ball 0 R₂, g lam y) +
        ∫ y in halfSpace n hn1 lam ∩ ball 0 R₂,
          (movingPlaneKernel m n hn1 γ lam x y - θ) * g lam y := by
      rw [← integral_const_mul, ← integral_add h1_int herr_int]
      exact setIntegral_congr_fun hmeas_in fun y _ ↦ by dsimp only [K_intgd, g]; ring
    rw [hdecomp]; nlinarith
  have hrhs_pos : 0 < ‖x‖ ^ ((2 : ℝ) + n - 2 * m) *
      (movingPlaneDiff n hn1 u lam x / (x ⟨0, hn1⟩ - lam)) := by
    rw [hident]; change 0 < ∫ y in halfSpace n hn1 lam, K_intgd y; linarith [mul_pos hθ hc₀]
  exact (div_pos_iff_of_pos_right (sub_pos.mpr (mem_halfSpace_iff.mp hx.1))).mp
    (pos_of_mul_pos_right hrhs_pos (Real.rpow_pos_of_pos hx0 _).le)

/-- Exterior positivity perturbation lemma (Lemma 4.4): there exists `ε_star ∈ (0, εStar)`
such that whenever `ε ∈ [0, ε_star)`, `α ∈ [α₀, (n + 2m) / (2m - n)]`, `u` is a continuous
conformally bounded integral-equation solution, and `0 ≢ w_{ε, lamBar} ≥ 0` on `Σ_{lamBar}` for
some `lamBar > 0`, there exist `R > 0` and `δ ∈ (0, lamBar)` such that `w_{ε, lam} > 0` on
`Σ_lam \ ball 0 R` for every `lam ∈ (lamBar - δ, lamBar)`. -/
theorem exists_radius_delta_movingPlaneDiff_pos {m n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {γ εStar C α₀ : ℝ} (hγ : 0 < γ) (hεStar0 : 0 < εStar)
    (hεStar1 : εStar < 1) (hC : 1 ≤ C) (hα₀_pos : 0 < α₀)
    (hα₀_le : α₀ ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)) :
    ∃ ε_star ∈ Set.Ioo 0 εStar,
      ∀ ε ∈ Set.Ico 0 ε_star,
        ∀ α ∈ Set.Icc α₀ (((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)),
          ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
            Continuous u → IsConformalBounded m n C u →
            (∀ x, u x = γ * ∫ y, ‖x - y‖ ^ (2 * m - n : ℕ) * gjmsNonlinearRHS m n ε α u y) →
            ∀ lamBar : ℝ, 0 < lamBar →
              (∀ x ∈ halfSpace n (by omega) lamBar,
                0 ≤ movingPlaneDiff n (by omega) u lamBar x) →
              (∃ x₀ ∈ halfSpace n (by omega) lamBar,
                0 < movingPlaneDiff n (by omega) u lamBar x₀) →
              ∃ R > 0, ∃ δ ∈ Set.Ioo 0 lamBar,
                ∀ lam ∈ Set.Ioo (lamBar - δ) lamBar,
                  ∀ x ∈ halfSpace n (by omega) lam \ Metric.ball 0 R,
                    0 < movingPlaneDiff n (by omega) u lam x := by
  obtain ⟨ε_star, hε_star, hmono⟩ :=
    exists_epsStar_gjmsNonlinearRHS_le hn hnm hεStar0 hεStar1 hC hα₀_pos hα₀_le
  refine ⟨ε_star, hε_star, fun ε hε α hα u hu_cont hu_cb hu_eq lamBar hlamBar hw_nn hw_pos₀ ↦ ?_⟩
  obtain ⟨hF_le, hF_lt⟩ :=
    hmono ε hε α hα lamBar hlamBar u hu_cb (pos_of_isConformalBounded hC hu_cb)
  exact exists_radius_delta_movingPlaneDiff_pos_of_mono hn_odd hn hnm hγ hεStar0 hC hα₀_pos hε.1
    (hε.2.le.trans hε_star.2.le) hα hu_cont hu_cb hu_eq hlamBar hF_le hF_lt hw_nn hw_pos₀

end Papers.arxiv_2307_05401

end
