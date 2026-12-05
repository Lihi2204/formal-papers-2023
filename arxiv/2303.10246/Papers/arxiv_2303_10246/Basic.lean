module

/- Source paper attribution (adapted work):
   Adapted from: P. V. Dovbush, "Generalization of Lohwater-Pommerenke's Theorem",
   arXiv:2303.10246 (v1), https://arxiv.org/abs/2303.10246.
   Copyright (c) 2023 P. V. Dovbush, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
public import PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Normal Holomorphic Functions and Kobayashi–Spherical Rescaling Bounds

This module formalizes normal holomorphic functions on domains in complex normed spaces via the
Levi form of `log (1 + ‖f‖²)` and the infinitesimal Kobayashi–Royden metric, establishes the
boundary-distance ball inclusion helpers and Cauchy–Schwarz spherical-derivative rescaling bounds,
proves that every bounded holomorphic function on an open set is normal, and provides a concrete
non-constant normal holomorphic function witness on the unit ball of `ℂ²`.

## Main declarations

* `Papers.arxiv_2303_10246.IsNormalOn`, `Papers.arxiv_2303_10246.isNormalOn_def`,
  `Papers.arxiv_2303_10246.isNormalOn_iff`,
  `Papers.arxiv_2303_10246.isNormalOn_iff_of_differentiableOn`,
  `Papers.arxiv_2303_10246.isNormalOn_const`,
  `Papers.arxiv_2303_10246.isNormalOn_iff_spherical_ineq`: Cima–Krantz normality predicate and
  its equivalence with the directional spherical-derivative Kobayashi bound on finite-dimensional
  open domains.
* `Papers.arxiv_2303_10246.frontier_nonempty_of_isBounded_nonempty`,
  `Papers.arxiv_2303_10246.infDist_frontier_pos_of_mem`,
  `Papers.arxiv_2303_10246.ball_infDist_frontier_subset`: boundary-distance positivity and maximal
  open ball inclusion inside open domains.
* `Papers.arxiv_2303_10246.sphericalDeriv_le_of_isNormalOn_ball`,
  `Papers.arxiv_2303_10246.sphericalDeriv_rescaled_le_of_isNormalOn`,
  `Papers.arxiv_2303_10246.sphericalDeriv_rescaled_unit_le_of_isNormalOn`,
  `Papers.arxiv_2303_10246.sphericalDeriv_rescaled_le_div_of_isNormalOn`: spherical-derivative
  bounds for normal holomorphic functions on interior balls and under unit and `j`-shrunk
  complex-affine rescalings.
* `Papers.arxiv_2303_10246.isNormalOn_of_bounded`: bounded holomorphic functions on open domains
  are normal.
* `Papers.arxiv_2303_10246.isNormalOn_finTwo_proj_zero`: non-constant holomorphic normal witness
  on the open unit ball of `ℂ² = EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

In `main.tex` (`arXiv:2303.10246v1`):

* Eq. (0.1): bridged via `Complex.sphericalDeriv` and
  `Complex.sSup_sqrt_re_leviForm_log_one_add_norm_sq_eq_sphericalDeriv`
  (`PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative`).
* Definition 0.1 and Eq. (0.2): `Papers.arxiv_2303_10246.IsNormalOn`,
  `Papers.arxiv_2303_10246.isNormalOn_def`, `Papers.arxiv_2303_10246.isNormalOn_iff`,
  `Papers.arxiv_2303_10246.isNormalOn_iff_of_differentiableOn`,
  `Papers.arxiv_2303_10246.isNormalOn_const`,
  `Papers.arxiv_2303_10246.isNormalOn_iff_spherical_ineq`.
* Eq. (0.3): `Papers.arxiv_2303_10246.sphericalDeriv_le_of_isNormalOn_ball`,
  `Papers.arxiv_2303_10246.sphericalDeriv_rescaled_unit_le_of_isNormalOn`.
* Eqs. (0.4) and (0.5):
  `Papers.arxiv_2303_10246.sphericalDeriv_rescaled_le_of_isNormalOn`,
  `Papers.arxiv_2303_10246.sphericalDeriv_rescaled_le_div_of_isNormalOn` (together with
  `Complex.sphericalDeriv_comp_affine`).
-/

public section

namespace Papers.arxiv_2303_10246

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

/-! ### Normal holomorphic functions (`Cima–Krantz` definition) -/

section NormalFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A function `f : E → ℂ` is **normal on `Ω`** if it is complex differentiable on `Ω` and there
exists `C > 0` such that the real part of the Levi form of `log (1 + ‖f‖²)` at every `z ∈ Ω` and
`v ∈ E` is bounded by `C * kobayashiMetric Ω z v ^ 2`. -/
def IsNormalOn (f : E → ℂ) (Ω : Set E) : Prop :=
  DifferentiableOn ℂ f Ω ∧
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Ω, ∀ v : E,
      (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
        C * kobayashiMetric Ω z v ^ 2

/-- Definitional unfolding of `Papers.arxiv_2303_10246.IsNormalOn`. -/
theorem isNormalOn_def (f : E → ℂ) (Ω : Set E) :
    IsNormalOn f Ω =
      (DifferentiableOn ℂ f Ω ∧
        ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Ω, ∀ v : E,
          (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
            C * kobayashiMetric Ω z v ^ 2) := by
  rfl

/-- Equivalence characterization of `Papers.arxiv_2303_10246.IsNormalOn`. -/
@[simp, grind =]
theorem isNormalOn_iff {f : E → ℂ} {Ω : Set E} :
    IsNormalOn f Ω ↔
      DifferentiableOn ℂ f Ω ∧
        ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Ω, ∀ v : E,
          (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
            C * kobayashiMetric Ω z v ^ 2 := by
  rfl

/-- Characterization of `Papers.arxiv_2303_10246.IsNormalOn` when `f` is already known to be
complex differentiable on `Ω`. -/
theorem isNormalOn_iff_of_differentiableOn {f : E → ℂ} {Ω : Set E}
    (hf : DifferentiableOn ℂ f Ω) :
    IsNormalOn f Ω ↔
      ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Ω, ∀ v : E,
        (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
          C * kobayashiMetric Ω z v ^ 2 := by
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hf, h⟩⟩

/-- Every constant function is normal on any subset `Ω ⊆ E`. -/
theorem isNormalOn_const (c : ℂ) (Ω : Set E) : IsNormalOn (fun _ ↦ c) Ω := by
  refine ⟨differentiableOn_const c, 1, one_pos, fun z _ v ↦ ?_⟩
  have hf_const : fderiv ℝ (fun _ : E ↦ Real.log (1 + ‖c‖ ^ 2)) = 0 := by
    ext x w
    simp
  have hf2 : fderiv ℝ (0 : E → E →L[ℝ] ℝ) z = 0 :=
    (hasFDerivAt_const (0 : E →L[ℝ] ℝ) z).fderiv
  rw [TauCeti.re_leviForm_apply, hf_const, hf2]
  simp only [zero_apply, add_zero, zero_div]
  positivity

private lemma norm_fderiv_div_le_of_re_leviForm_le [FiniteDimensional ℂ E] {f : E → ℂ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) {C : ℝ} (hC : 0 < C) {z : E} (hz : z ∈ Ω)
    (v : E)
    (hle : (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
      C * kobayashiMetric Ω z v ^ 2) :
    ‖fderiv ℂ f z v‖ / (1 + ‖f z‖ ^ 2) ≤ Real.sqrt C * kobayashiMetric Ω z v := by
  have hlevi := re_leviForm_log_one_add_norm_sq_of_differentiableOn hΩ hf hz v
  rw [hlevi, ← div_pow] at hle
  have hK_nn : 0 ≤ Real.sqrt C * kobayashiMetric Ω z v :=
    mul_nonneg (Real.sqrt_nonneg C) (kobayashiMetric_nonneg Ω z v)
  have hrhs : C * kobayashiMetric Ω z v ^ 2 = (Real.sqrt C * kobayashiMetric Ω z v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC.le]
  rw [hrhs] at hle
  have h0 : 0 ≤ ‖fderiv ℂ f z v‖ / (1 + ‖f z‖ ^ 2) :=
    div_nonneg (norm_nonneg _) (by positivity)
  nlinarith

/-- On an open domain `Ω` in a finite-dimensional complex normed space `E`, a holomorphic function
`f : E → ℂ` is normal on `Ω` if and only if there exists `C > 0` such that
`‖fderiv ℂ f z v‖ / (1 + ‖f z‖ ^ 2) ≤ √C * kobayashiMetric Ω z v` for all `z ∈ Ω` and `v ∈ E`. -/
theorem isNormalOn_iff_spherical_ineq [FiniteDimensional ℂ E] {f : E → ℂ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    IsNormalOn f Ω ↔
      ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Ω, ∀ v : E,
        ‖fderiv ℂ f z v‖ / (1 + ‖f z‖ ^ 2) ≤ Real.sqrt C * kobayashiMetric Ω z v := by
  rw [isNormalOn_iff_of_differentiableOn hf]
  constructor
  · rintro ⟨C, hC, hle⟩
    exact ⟨C, hC, fun z hz v ↦ norm_fderiv_div_le_of_re_leviForm_le hΩ hf hC hz v (hle z hz v)⟩
  · rintro ⟨C, hC, hle⟩
    refine ⟨C, hC, fun z hz v ↦ ?_⟩
    have hlevi := re_leviForm_log_one_add_norm_sq_of_differentiableOn hΩ hf hz v
    rw [hlevi, ← div_pow]
    have h0 : 0 ≤ ‖fderiv ℂ f z v‖ / (1 + ‖f z‖ ^ 2) :=
      div_nonneg (norm_nonneg _) (by positivity)
    have hsq := pow_le_pow_left₀ h0 (hle z hz v) 2
    rwa [mul_pow, Real.sq_sqrt hC.le] at hsq

end NormalFunctions

/-! ### Boundary distance and interior ball helpers -/

section BoundaryDistance

/-- In a nontrivial complex normed space, every nonempty bounded subset has a nonempty frontier. -/
theorem frontier_nonempty_of_isBounded_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Nontrivial E] {Ω : Set E} (hΩne : Ω.Nonempty)
    (hΩbd : Bornology.IsBounded Ω) : (frontier Ω).Nonempty :=
  nonempty_frontier_iff.mpr ⟨hΩne, fun hU ↦ NormedSpace.unbounded_univ ℂ E (hU ▸ hΩbd)⟩

/-- An interior point of an open set with nonempty frontier lies at strictly positive distance
from the frontier. -/
theorem infDist_frontier_pos_of_mem {E : Type*} [PseudoMetricSpace E] {Ω : Set E}
    (hΩ : IsOpen Ω) (hfr : (frontier Ω).Nonempty) {p : E} (hp : p ∈ Ω) :
    0 < Metric.infDist p (frontier Ω) :=
  (isClosed_frontier.notMem_iff_infDist_pos hfr).mp fun hp_fr ↦
    hp_fr.2 (hΩ.interior_eq.symm ▸ hp)

/-- The open ball around any point `p ∈ Ω` of radius `Metric.infDist p (frontier Ω)` is contained
in the open domain `Ω`. -/
theorem ball_infDist_frontier_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {p : E} (hp : p ∈ Ω) :
    ball p (Metric.infDist p (frontier Ω)) ⊆ Ω := by
  rcases (frontier Ω).eq_empty_or_nonempty with hfr | hfr
  · simp [hfr]
  · have hpos : 0 < Metric.infDist p (frontier Ω) := infDist_frontier_pos_of_mem hΩ hfr hp
    have hdisj : Disjoint (ball p (Metric.infDist p (frontier Ω))) (frontier Ω) :=
      Set.disjoint_left.mpr fun x hx hx_fr ↦ by
        have hle : Metric.infDist p (frontier Ω) ≤ dist p x := Metric.infDist_le_dist_of_mem hx_fr
        rw [mem_ball, dist_comm] at hx
        linarith
    have hpre : IsPreconnected (ball p (Metric.infDist p (frontier Ω))) :=
      (convex_ball p (Metric.infDist p (frontier Ω))).isPreconnected
    refine hpre.subset_left_of_subset_union hΩ isClosed_closure.isOpen_compl
      (Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2 (subset_closure hx1)) (fun x hx ↦ ?_)
      ⟨p, mem_ball_self hpos, hp⟩
    by_cases hcl : x ∈ closure Ω
    · left
      by_contra hxΩ
      exact Set.disjoint_left.mp hdisj hx ⟨hcl, fun hi ↦ hxΩ (hΩ.interior_eq ▸ hi)⟩
    · right
      exact hcl

end BoundaryDistance

/-! ### Core normal-function spherical-derivative bounds -/

section SphericalDerivativeBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Ball spherical-derivative bound for normal functions**: if `f` is holomorphic on an open set
`Ω` satisfying the Levi–Kobayashi bound with constant `C > 0`, and `ball p δ ⊆ Ω` with `0 < δ`,
then at every `z ∈ ball p δ`, `f^♯(z) ≤ √C * δ / (δ² - ‖z - p‖²)`. -/
theorem sphericalDeriv_le_of_isNormalOn_ball {f : E → ℂ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ z ∈ Ω, ∀ v : E,
      (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
        C * kobayashiMetric Ω z v ^ 2)
    {p : E} {δ : ℝ} (hδ : 0 < δ) (hball : ball p δ ⊆ Ω) {z : E} (hz : z ∈ ball p δ) :
    sphericalDeriv f z ≤ Real.sqrt C * δ / (δ ^ 2 - ‖z - p‖ ^ 2) := by
  have hden : 0 < δ ^ 2 - ‖z - p‖ ^ 2 := by
    have hzp : ‖z - p‖ < δ := by simpa [mem_ball, dist_eq_norm] using hz
    nlinarith [norm_nonneg (z - p)]
  have hnorm_v : ∀ v : E,
      ‖fderiv ℂ f z v‖ ≤ (1 + ‖f z‖ ^ 2) * (Real.sqrt C * δ / (δ ^ 2 - ‖z - p‖ ^ 2)) * ‖v‖ := by
    intro v
    have hdir := norm_fderiv_div_le_of_re_leviForm_le hΩ hf hC (hball hz) v (hbound z (hball hz) v)
    have hmono : kobayashiMetric Ω z v ≤ kobayashiMetric (ball p δ) z v :=
      kobayashiMetric_mono (isOpen_ball.mem_nhds hz) hball v
    have hkball : kobayashiMetric (ball p δ) z v ≤ δ * ‖v‖ / (δ ^ 2 - ‖z - p‖ ^ 2) :=
      kobayashiMetric_ball_le hδ hz v
    have hcomb : ‖fderiv ℂ f z v‖ / (1 + ‖f z‖ ^ 2) ≤
        Real.sqrt C * (δ * ‖v‖ / (δ ^ 2 - ‖z - p‖ ^ 2)) :=
      hdir.trans (mul_le_mul_of_nonneg_left (hmono.trans hkball) (Real.sqrt_nonneg C))
    have hfz : (0 : ℝ) < 1 + ‖f z‖ ^ 2 := by positivity
    rw [div_le_iff₀ hfz] at hcomb
    refine hcomb.trans_eq ?_
    ring
  have hop : ‖fderiv ℂ f z‖ ≤
      (1 + ‖f z‖ ^ 2) * (Real.sqrt C * δ / (δ ^ 2 - ‖z - p‖ ^ 2)) :=
    ContinuousLinearMap.opNorm_le_bound (fderiv ℂ f z) (by positivity) hnorm_v
  rw [sphericalDeriv_def, div_le_iff₀ (by positivity : (0 : ℝ) < 1 + ‖f z‖ ^ 2)]
  rwa [mul_comm _ (1 + ‖f z‖ ^ 2)]

/-- **Rescaled spherical-derivative bound for normal functions**: for `g(ζ) = f (p + (r : ℂ) • ζ)`
with `0 < r`, `0 < δ`, `ball p δ ⊆ Ω`, and `‖ζ‖ < δ / r`,
`g^♯(ζ) ≤ √C * r * δ / (δ² - ‖(r : ℂ) • ζ‖²)`. -/
theorem sphericalDeriv_rescaled_le_of_isNormalOn {f : E → ℂ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ z ∈ Ω, ∀ v : E,
      (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
        C * kobayashiMetric Ω z v ^ 2)
    {p : E} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hball : ball p δ ⊆ Ω)
    {ζ : E} (hζ : ‖ζ‖ < δ / r) :
    sphericalDeriv (fun w ↦ f (p + (r : ℂ) • w)) ζ ≤
      Real.sqrt C * r * δ / (δ ^ 2 - ‖(r : ℂ) • ζ‖ ^ 2) := by
  have hz_ball : p + (r : ℂ) • ζ ∈ ball p δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact (lt_div_iff₀' hr).mp hζ
  have hf_at : DifferentiableAt ℂ f (p + (r : ℂ) • ζ) :=
    hf.differentiableAt (hΩ.mem_nhds (hball hz_ball))
  have hresc := sphericalDeriv_comp_affine (r : ℂ) hf_at
  have hnorm_r : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hle := sphericalDeriv_le_of_isNormalOn_ball hΩ hf hC hbound hδ hball hz_ball
  rw [add_sub_cancel_left] at hle
  rw [hresc, hnorm_r]
  calc
    r * sphericalDeriv f (p + (r : ℂ) • ζ)
        ≤ r * (Real.sqrt C * δ / (δ ^ 2 - ‖(r : ℂ) • ζ‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hle hr.le
    _ = Real.sqrt C * r * δ / (δ ^ 2 - ‖(r : ℂ) • ζ‖ ^ 2) := by ring

/-- **Unit-ball rescaled spherical-derivative bound** (`r = δ`): for `‖ζ‖ < 1`,
`(fun w ↦ f (p + (δ : ℂ) • w))^♯(ζ) ≤ √C / (1 - ‖ζ‖²)`. -/
theorem sphericalDeriv_rescaled_unit_le_of_isNormalOn {f : E → ℂ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ z ∈ Ω, ∀ v : E,
      (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
        C * kobayashiMetric Ω z v ^ 2)
    {p : E} {δ : ℝ} (hδ : 0 < δ) (hball : ball p δ ⊆ Ω) {ζ : E} (hζ : ‖ζ‖ < 1) :
    sphericalDeriv (fun w ↦ f (p + (δ : ℂ) • w)) ζ ≤ Real.sqrt C / (1 - ‖ζ‖ ^ 2) := by
  have hζ' : ‖ζ‖ < δ / δ := by simpa [div_self hδ.ne'] using hζ
  have hle := sphericalDeriv_rescaled_le_of_isNormalOn hΩ hf hC hbound hδ hδ hball hζ'
  have hnorm : ‖(δ : ℂ) • ζ‖ ^ 2 = δ ^ 2 * ‖ζ‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le, mul_pow]
  have hden1 : 1 - ‖ζ‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg ζ]
  refine hle.trans_eq ?_
  rw [hnorm]
  field_simp [hδ.ne', hden1]

/-- **Shrunk-scale spherical-derivative bound**: when `1 ≤ (j : ℝ)`, `r ≤ δ / j`, and `‖ζ‖ < j`,
`(fun w ↦ f (p + (r : ℂ) • w))^♯(ζ) ≤ (√C / j) / (1 - (1 / j)² * ‖ζ‖²)`. -/
theorem sphericalDeriv_rescaled_le_div_of_isNormalOn {f : E → ℂ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ z ∈ Ω, ∀ v : E,
      (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
        C * kobayashiMetric Ω z v ^ 2)
    {p : E} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hball : ball p δ ⊆ Ω)
    {j : ℕ} (hj : 1 ≤ (j : ℝ)) (hrj : r ≤ δ / j) {ζ : E} (hζ : ‖ζ‖ < j) :
    sphericalDeriv (fun w ↦ f (p + (r : ℂ) • w)) ζ ≤
      (Real.sqrt C / j) / (1 - (1 / (j : ℝ)) ^ 2 * ‖ζ‖ ^ 2) := by
  have hj_pos : (0 : ℝ) < j := lt_of_lt_of_le zero_lt_one hj
  have hζ_div : ‖ζ‖ < δ / r := by
    have hr_lt : r * ‖ζ‖ < δ := by
      calc
        r * ‖ζ‖ ≤ (δ / j) * ‖ζ‖ := mul_le_mul_of_nonneg_right hrj (norm_nonneg ζ)
        _ < (δ / j) * j := mul_lt_mul_of_pos_left hζ (div_pos hδ hj_pos)
        _ = δ := div_mul_cancel₀ δ hj_pos.ne'
    exact (lt_div_iff₀' hr).mpr hr_lt
  have hle := sphericalDeriv_rescaled_le_of_isNormalOn hΩ hf hC hbound hδ hr hball hζ_div
  have hnorm_rz : ‖(r : ℂ) • ζ‖ ^ 2 = r ^ 2 * ‖ζ‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow]
  have hden_left : 0 < δ ^ 2 - r ^ 2 * ‖ζ‖ ^ 2 := by
    have hlt : r * ‖ζ‖ < δ := (lt_div_iff₀' hr).mp hζ_div
    nlinarith [mul_nonneg hr.le (norm_nonneg ζ)]
  have hden_right : 0 < 1 - (1 / (j : ℝ)) ^ 2 * ‖ζ‖ ^ 2 := by
    have hsq_lt : (1 / (j : ℝ)) ^ 2 * ‖ζ‖ ^ 2 < 1 := by
      have h1 : ‖ζ‖ / j < 1 := (div_lt_one hj_pos).mpr hζ
      have h0 : 0 ≤ ‖ζ‖ / j := div_nonneg (norm_nonneg ζ) hj_pos.le
      nlinarith [show (‖ζ‖ / j) ^ 2 = (1 / (j : ℝ)) ^ 2 * ‖ζ‖ ^ 2 by ring]
    linarith
  have hr_eq : Real.sqrt C * r * δ / (δ ^ 2 - ‖(r : ℂ) • ζ‖ ^ 2) ≤
      (Real.sqrt C / j) / (1 - (1 / (j : ℝ)) ^ 2 * ‖ζ‖ ^ 2) := by
    rw [hnorm_rz, div_le_div_iff₀ hden_left hden_right]
    have hjr : (j : ℝ) * r ≤ δ := (le_div_iff₀' hj_pos).mp hrj
    have hdiff_nn : 0 ≤ Real.sqrt C * (δ - (j : ℝ) * r) * ((j : ℝ) * δ + r * ‖ζ‖ ^ 2) := by
      have h1 : 0 ≤ δ - (j : ℝ) * r := sub_nonneg.mpr hjr
      positivity
    have hid :
        (Real.sqrt C / (j : ℝ)) * (δ ^ 2 - r ^ 2 * ‖ζ‖ ^ 2) -
            Real.sqrt C * r * δ * (1 - (1 / (j : ℝ)) ^ 2 * ‖ζ‖ ^ 2) =
          (Real.sqrt C * (δ - (j : ℝ) * r) * ((j : ℝ) * δ + r * ‖ζ‖ ^ 2)) / (j : ℝ) ^ 2 := by
      field_simp [hj_pos.ne']
      ring
    have hnonneg :
        0 ≤ (Real.sqrt C / (j : ℝ)) * (δ ^ 2 - r ^ 2 * ‖ζ‖ ^ 2) -
          Real.sqrt C * r * δ * (1 - (1 / (j : ℝ)) ^ 2 * ‖ζ‖ ^ 2) := by
      rw [hid]
      exact div_nonneg hdiff_nn (sq_nonneg _)
    linarith
  exact hle.trans hr_eq

end SphericalDerivativeBounds

/-! ### Normality of bounded holomorphic functions -/

section BoundedNormal

private lemma re_leviForm_log_one_add_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) {z : E} (hz : z ∈ Ω) (v : E) :
    (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z v v).re ≤
      ‖fderiv ℂ f z v‖ ^ 2 / (1 + ‖f z‖ ^ 2) ^ 2 := by
  let φ : E → ℝ := fun w ↦ Real.log (1 + ‖f w‖ ^ 2)
  by_cases h2 : DifferentiableAt ℝ (fderiv ℝ φ) z
  · let L : ℂ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℂ).smulRight v
    let γ : ℂ → E := fun ζ ↦ z + L ζ
    have hγ_diff : ∀ ζ : ℂ, HasFDerivAt γ L ζ := fun ζ ↦ L.hasFDerivAt.const_add z
    have hγ0 : γ 0 = z := by simp [γ, L]
    have hφ_diff : ∀ w ∈ Ω, DifferentiableAt ℝ φ w := fun w hw ↦ by
      have hfw : DifferentiableAt ℝ f w := (hf.differentiableAt (hΩ.mem_nhds hw)).restrictScalars ℝ
      have hsq : DifferentiableAt ℝ (fun u ↦ 1 + ‖f u‖ ^ 2) w :=
        (differentiableAt_const (1 : ℝ)).add hfw.hasFDerivAt.norm_sq.differentiableAt
      exact hsq.log (by positivity)
    have hU_open : IsOpen (γ ⁻¹' Ω) := hΩ.preimage (by continuity)
    have h0_mem : (0 : ℂ) ∈ γ ⁻¹' Ω := by simpa [hγ0] using hz
    have hgerm : fderiv ℝ (φ ∘ γ) =ᶠ[𝓝 (0 : ℂ)] fun ζ ↦ (fderiv ℝ φ (γ ζ)).comp L := by
      filter_upwards [hU_open.mem_nhds h0_mem] with ζ hζ
      exact ((hφ_diff (γ ζ) hζ).hasFDerivAt.comp ζ (hγ_diff ζ)).fderiv
    have h2' : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) z) (γ 0) := by
      simpa [hγ0] using h2.hasFDerivAt
    have hcomp1 : HasFDerivAt (fun ζ : ℂ ↦ fderiv ℝ φ (γ ζ))
        ((fderiv ℝ (fderiv ℝ φ) z).comp L) 0 := h2'.comp 0 (hγ_diff 0)
    let preL : (E →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ ℂ E ℝ).flip L
    have hpre : HasFDerivAt (fun ζ : ℂ ↦ (fderiv ℝ φ (γ ζ)).comp L)
        (preL.comp ((fderiv ℝ (fderiv ℝ φ) z).comp L)) 0 :=
      preL.hasFDerivAt.comp 0 hcomp1
    have h2_comp : fderiv ℝ (fderiv ℝ (φ ∘ γ)) 0 =
        preL.comp ((fderiv ℝ (fderiv ℝ φ) z).comp L) := by
      rw [hgerm.fderiv_eq]
      exact hpre.fderiv
    have hlevi_eq : (TauCeti.leviForm φ z v v).re = (TauCeti.leviForm (φ ∘ γ) 0 1 1).re := by
      rw [TauCeti.re_leviForm_apply, TauCeti.re_leviForm_apply, h2_comp]
      simp [preL, L]
    have hfγ_diff : DifferentiableOn ℂ (f ∘ γ) (γ ⁻¹' Ω) := by
      have hγ_c : Differentiable ℂ γ := fun ζ ↦
        (differentiableAt_const z).add (differentiableAt_id.smul_const v)
      exact hf.comp hγ_c.differentiableOn fun ζ hζ ↦ hζ
    have hfγ_c2 : ContDiffAt ℂ 2 (f ∘ γ) 0 :=
      (hfγ_diff.contDiffOn hU_open).contDiffAt (hU_open.mem_nhds h0_mem)
    have h_1d := Complex.re_leviForm_log_one_add_norm_sq_self hfγ_c2 (1 : ℂ)
    have hfγ_deriv : deriv (fun x : ℂ ↦ f (z + x • v)) 0 = fderiv ℂ f z v := by
      have hf0' : HasFDerivAt f (fderiv ℂ f z) (γ 0) := by
        simpa [hγ0] using (hf.differentiableAt (hΩ.mem_nhds hz)).hasFDerivAt
      have hγ_d : HasDerivAt (fun x : ℂ ↦ z + x • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
      exact (hf0'.comp_hasDerivAt 0 hγ_d).deriv
    have heq_rhs : (TauCeti.leviForm (φ ∘ γ) 0 1 1).re =
        ‖fderiv ℂ f z v‖ ^ 2 / (1 + ‖f z‖ ^ 2) ^ 2 := by
      simpa [φ, γ, L, hγ0, hfγ_deriv, Function.comp_def] using h_1d
    rw [hlevi_eq, heq_rhs]
  · rw [TauCeti.re_leviForm_apply, fderiv_zero_of_not_differentiableAt h2]
    simp only [zero_apply, add_zero, zero_div]
    positivity

/-- **Bounded holomorphic functions are normal**: any bounded holomorphic function on an open
subset `Ω` of a complex normed space `E` is normal on `Ω`. -/
theorem isNormalOn_of_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {Ω : Set E} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    (hbdd : ∃ M : ℝ, ∀ z ∈ Ω, ‖f z‖ ≤ M) :
    IsNormalOn f Ω := by
  obtain ⟨M, hM⟩ := hbdd
  let B : ℝ := 2 * max M 1
  have hB_pos : 0 < B := by positivity
  refine ⟨hf, B ^ 2, by positivity, fun z hz v ↦ ?_⟩
  have hdir : ‖fderiv ℂ f z v‖ ≤ B * kobayashiMetric Ω z v := by
    rw [← div_le_iff₀' hB_pos, kobayashiMetric_def]
    refine le_csInf (kobayashiMetric_admissible_nonempty (hΩ.mem_nhds hz) v) ?_
    rintro α ⟨hα, g, hg, hgmaps, hg0, hder⟩
    have hh_diff : DifferentiableOn ℂ (f ∘ g) (ball (0 : ℂ) 1) := hf.comp hg hgmaps
    have hh_maps : MapsTo (f ∘ g) (ball (0 : ℂ) 1) (closedBall ((f ∘ g) 0) B) := by
      intro ζ hζ
      rw [mem_closedBall, dist_eq_norm, Function.comp_apply, Function.comp_apply, hg0]
      calc
        ‖f (g ζ) - f z‖ ≤ ‖f (g ζ)‖ + ‖f z‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hM _ (hgmaps hζ)) (hM _ hz)
        _ ≤ max M 1 + max M 1 := add_le_add (le_max_left M 1) (le_max_left M 1)
        _ = B := by dsimp [B]; ring
    have hschwarz : ‖deriv (f ∘ g) 0‖ ≤ B / 1 :=
      Complex.norm_deriv_le_div_of_mapsTo_ball hh_diff hh_maps zero_lt_one
    have hf0 : HasFDerivAt f (fderiv ℂ f z) (g 0) := by
      simpa [hg0] using (hf.differentiableAt (hΩ.mem_nhds hz)).hasFDerivAt
    have hg0_at : HasDerivAt g (α⁻¹ • v) 0 := by
      rw [← hder]
      exact (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hcomp_der : deriv (f ∘ g) 0 = (α⁻¹ : ℂ) • fderiv ℂ f z v := by
      simpa [map_smul] using (hf0.comp_hasDerivAt 0 hg0_at).deriv
    rw [hcomp_der, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le,
      div_one] at hschwarz
    exact (div_le_iff₀ hB_pos).mpr ((inv_mul_le_iff₀ hα).mp hschwarz)
  have hlevi := re_leviForm_log_one_add_norm_sq_le hΩ hf hz v
  have hden : 1 ≤ 1 + ‖f z‖ ^ 2 := by linarith [sq_nonneg ‖f z‖]
  have hdiv_le : ‖fderiv ℂ f z v‖ ^ 2 / (1 + ‖f z‖ ^ 2) ^ 2 ≤ ‖fderiv ℂ f z v‖ ^ 2 :=
    div_le_self (sq_nonneg _) (by nlinarith)
  have hsq_le : ‖fderiv ℂ f z v‖ ^ 2 ≤ B ^ 2 * kobayashiMetric Ω z v ^ 2 := by
    have hK := kobayashiMetric_nonneg Ω z v
    nlinarith [norm_nonneg (fderiv ℂ f z v)]
  exact hlevi.trans (hdiv_le.trans hsq_le)

end BoundedNormal

/-! ### Concrete witness in `ℂ²` -/

section Witness

/-- **Concrete witness in `ℂ²`**: on the open unit ball `ball (0 : EuclideanSpace ℂ (Fin 2)) 1`,
the first coordinate projection `z ↦ z 0` is holomorphic, non-constant, and normal. -/
theorem isNormalOn_finTwo_proj_zero :
    let Ω : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 1
    let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ z 0
    DifferentiableOn ℂ f Ω ∧
      (∃ z ∈ Ω, ∃ w ∈ Ω, f z ≠ f w) ∧
      IsNormalOn f Ω := by
  let Ω : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 1
  let L : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj 0
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ z 0
  have hf_eq : f = L := rfl
  have hf_diff : DifferentiableOn ℂ f Ω := hf_eq ▸ L.differentiable.differentiableOn
  have hw_mem : (1 / 2 : ℂ) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ Ω := by
    rw [mem_ball_zero_iff, norm_smul]
    norm_num
  have hne : f 0 ≠ f ((1 / 2 : ℂ) • EuclideanSpace.single 0 1) := by
    simp [f]
  have hbdd : ∃ M : ℝ, ∀ z ∈ Ω, ‖f z‖ ≤ M :=
    ⟨1, fun z hz ↦ (PiLp.norm_apply_le z 0).trans (mem_ball_zero_iff.mp hz).le⟩
  exact ⟨hf_diff, ⟨0, mem_ball_self zero_lt_one, _, hw_mem, hne⟩,
    isNormalOn_of_bounded isOpen_ball hf_diff hbdd⟩

end Witness

end Papers.arxiv_2303_10246
