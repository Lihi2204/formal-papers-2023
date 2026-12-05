module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuting Fang, Stuart T. Johnston, Matt
   Faria, Xinyu Huang, Andrew W. Eckford, Jamie Evans, "Molecular Communication for Quorum
   Sensing Inspired Cooperative Drug Delivery", arXiv:2303.08015 (v1),
   https://arxiv.org/abs/2303.08015. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# 3D Spherical Coordinate Integration Over Euclidean Balls

This module formalizes the three-dimensional spherical coordinate map on `EuclideanSpace ℝ (Fin 3)`,
its Euclidean norm and radial-offset distance identities, change-of-variables formulas for Bochner
and Lebesgue integrals over open balls `Metric.ball 0 R`, and orthogonal Householder rotation
alignment for integrating radial-offset functions `x ↦ g ‖v - x‖`.

## Main declarations

* `Papers.arxiv_2303_08015.sphericalPoint3D`: maps `(r, φ, θ)` to
  `(r sin φ cos θ, r sin φ sin θ, r cos φ)` in `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2303_08015.sphericalDist3D`: Euclidean distance formula
  `√(normX ^ 2 + r ^ 2 + 2 * normX * r * sin φ * cos θ)` between `(-normX, 0, 0)` and
  `sphericalPoint3D r φ θ`.
* `Papers.arxiv_2303_08015.integrableOn_ball_iff_spherical`: `IntegrableOn` equivalence between
  `Metric.ball 0 R` and `(0, R) × (0, 2π) × (0, π)` weighted by `r ^ 2 * sin φ`.
* `Papers.arxiv_2303_08015.integral_ball_eq_spherical`: Bochner integral over `Metric.ball 0 R`
  as an iterated interval integral over `r ∈ (0, R)`, `θ ∈ (0, 2π)`, `φ ∈ (0, π)`.
* `Papers.arxiv_2303_08015.integral_ball_eq_spherical_alpha_r_beta`: Fubini-swapped Bochner
  integral over `α ∈ (0, π)`, `r ∈ (0, R)`, `β ∈ (0, 2π)`.
* `Papers.arxiv_2303_08015.setLIntegral_ball_eq_spherical`: `ℝ≥0∞` Lebesgue integral over
  `Metric.ball 0 R` in spherical coordinates.
* `Papers.arxiv_2303_08015.exists_linearIsometryEquiv_apply_eq_neg_norm_single`: existence of a
  linear isometry equivalence mapping `v` to `(-‖v‖) • EuclideanSpace.single 0 1`.
* `Papers.arxiv_2303_08015.integrableOn_ball_radial_offset_iff_spherical`: `IntegrableOn`
  equivalence for radial-offset functions `x ↦ g ‖v - x‖` over `Metric.ball 0 R`.
* `Papers.arxiv_2303_08015.integral_ball_radial_offset_eq_spherical`: Bochner integral of
  `x ↦ g ‖v - x‖` over `Metric.ball 0 R` in aligned spherical coordinates.
* `Papers.arxiv_2303_08015.setLIntegral_ball_radial_offset_eq_spherical`: `ℝ≥0∞` Lebesgue
  integral of `x ↦ g ‖v - x‖` over `Metric.ball 0 R` in aligned spherical coordinates.

## Source correspondence

Supports the 3D spatial point-process Laplace transform and expected aggregate absorption rate
integrals (Lemma 1 and Theorem 4) in Yuting Fang et al., "Molecular Communication for Quorum
Sensing Inspired Cooperative Drug Delivery" (`arXiv:2303.08015v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2303_08015

/-! ### 3D Spherical Coordinate Map and Distance Formulas -/

/-- The 3D spherical coordinate map `(r, φ, θ) ↦ (r sin φ cos θ, r sin φ sin θ, r cos φ)` in
`EuclideanSpace ℝ (Fin 3)`, where `r` is the radius, `φ` is the polar angle from the positive
`z`-axis, and `θ` is the azimuthal angle in the `xy`-plane. -/
@[expose]
def sphericalPoint3D (r φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![r * Real.sin φ * Real.cos θ, r * Real.sin φ * Real.sin θ, r * Real.cos φ]

/-- Definitional unfolding equation for `sphericalPoint3D`. -/
theorem sphericalPoint3D_def (r φ θ : ℝ) :
    sphericalPoint3D r φ θ = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![r * Real.sin φ * Real.cos θ, r * Real.sin φ * Real.sin θ, r * Real.cos φ] :=
  rfl

/-- First Cartesian coordinate (`x`) of `sphericalPoint3D r φ θ`. -/
@[simp]
theorem sphericalPoint3D_zero (r φ θ : ℝ) :
    sphericalPoint3D r φ θ 0 = r * Real.sin φ * Real.cos θ :=
  rfl

/-- Second Cartesian coordinate (`y`) of `sphericalPoint3D r φ θ`. -/
@[simp]
theorem sphericalPoint3D_one (r φ θ : ℝ) :
    sphericalPoint3D r φ θ 1 = r * Real.sin φ * Real.sin θ :=
  rfl

/-- Third Cartesian coordinate (`z`) of `sphericalPoint3D r φ θ`. -/
@[simp]
theorem sphericalPoint3D_two (r φ θ : ℝ) :
    sphericalPoint3D r φ θ 2 = r * Real.cos φ :=
  rfl

/-- Continuity of the uncurried 3D spherical coordinate map. -/
@[fun_prop]
theorem continuous_sphericalPoint3D :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ sphericalPoint3D p.1 p.2.1 p.2.2) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> dsimp <;> fun_prop

/-- Composition continuity rule for `sphericalPoint3D`. -/
@[fun_prop]
theorem Continuous.sphericalPoint3D {X : Type*} [TopologicalSpace X]
    {r φ θ : X → ℝ} (hr : Continuous r) (hφ : Continuous φ) (hθ : Continuous θ) :
    Continuous (fun x ↦ sphericalPoint3D (r x) (φ x) (θ x)) :=
  continuous_sphericalPoint3D.comp (hr.prodMk (hφ.prodMk hθ))

/-- Measurability of the uncurried 3D spherical coordinate map. -/
@[fun_prop]
theorem measurable_sphericalPoint3D :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ sphericalPoint3D p.1 p.2.1 p.2.2) :=
  continuous_sphericalPoint3D.measurable

/-- Composition measurability rule for `sphericalPoint3D`. -/
@[fun_prop]
theorem Measurable.sphericalPoint3D {X : Type*} [MeasurableSpace X]
    {r φ θ : X → ℝ} (hr : Measurable r) (hφ : Measurable φ) (hθ : Measurable θ) :
    Measurable (fun x ↦ sphericalPoint3D (r x) (φ x) (θ x)) :=
  measurable_sphericalPoint3D.comp (hr.prodMk (hφ.prodMk hθ))

/-- Squared Euclidean norm of `sphericalPoint3D r φ θ`. -/
theorem norm_sq_sphericalPoint3D (r φ θ : ℝ) :
    ‖sphericalPoint3D r φ θ‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [sphericalPoint3D_zero, sphericalPoint3D_one, sphericalPoint3D_two]
  calc
    (r * Real.sin φ * Real.cos θ) ^ 2 + (r * Real.sin φ * Real.sin θ) ^ 2 +
        (r * Real.cos φ) ^ 2
      = (r * Real.sin φ) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
          (r * Real.cos φ) ^ 2 := by ring
    _ = r ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by
          rw [Real.cos_sq_add_sin_sq]; ring
    _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Euclidean norm of `sphericalPoint3D r φ θ` in terms of `|r|`. -/
theorem norm_sphericalPoint3D_eq_abs (r φ θ : ℝ) :
    ‖sphericalPoint3D r φ θ‖ = |r| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_sphericalPoint3D, Real.sqrt_sq_eq_abs]

/-- Euclidean norm of `sphericalPoint3D r φ θ` for `0 ≤ r`. -/
theorem norm_sphericalPoint3D {r : ℝ} (hr : 0 ≤ r) (φ θ : ℝ) :
    ‖sphericalPoint3D r φ θ‖ = r := by
  rw [norm_sphericalPoint3D_eq_abs, abs_of_nonneg hr]

/-- Membership of `sphericalPoint3D r φ θ` in `Metric.ball 0 R` for `0 ≤ r`. -/
theorem sphericalPoint3D_mem_ball_iff {r R : ℝ} (hr : 0 ≤ r) (φ θ : ℝ) :
    sphericalPoint3D r φ θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R ↔ r < R := by
  simp only [Metric.mem_ball, dist_zero_right, norm_sphericalPoint3D hr]

/-- Euclidean distance between `(-normX, 0, 0)` and `sphericalPoint3D r φ θ` in 3D spherical
coordinates. -/
@[expose]
def sphericalDist3D (normX r φ θ : ℝ) : ℝ :=
  Real.sqrt (normX ^ 2 + r ^ 2 + 2 * normX * r * Real.sin φ * Real.cos θ)

/-- Definitional unfolding equation for `sphericalDist3D`. -/
theorem sphericalDist3D_def (normX r φ θ : ℝ) :
    sphericalDist3D normX r φ θ =
      Real.sqrt (normX ^ 2 + r ^ 2 + 2 * normX * r * Real.sin φ * Real.cos θ) :=
  rfl

/-- Nonnegativity of `sphericalDist3D`. -/
theorem sphericalDist3D_nonneg (normX r φ θ : ℝ) :
    0 ≤ sphericalDist3D normX r φ θ :=
  Real.sqrt_nonneg _

/-- Symmetry of `sphericalDist3D` in its first two arguments `normX` and `r`. -/
theorem sphericalDist3D_comm (normX r φ θ : ℝ) :
    sphericalDist3D normX r φ θ = sphericalDist3D r normX φ θ := by
  simp only [sphericalDist3D_def]
  congr 1
  ring

/-- Composition continuity rule for `sphericalDist3D`. -/
@[fun_prop]
theorem Continuous.sphericalDist3D {X : Type*} [TopologicalSpace X]
    {normX r φ θ : X → ℝ} (hn : Continuous normX) (hr : Continuous r)
    (hφ : Continuous φ) (hθ : Continuous θ) :
    Continuous (fun x ↦ sphericalDist3D (normX x) (r x) (φ x) (θ x)) := by
  simp only [sphericalDist3D_def]
  fun_prop

/-- Composition measurability rule for `sphericalDist3D`. -/
@[fun_prop]
theorem Measurable.sphericalDist3D {X : Type*} [MeasurableSpace X]
    {normX r φ θ : X → ℝ} (hn : Measurable normX) (hr : Measurable r)
    (hφ : Measurable φ) (hθ : Measurable θ) :
    Measurable (fun x ↦ sphericalDist3D (normX x) (r x) (φ x) (θ x)) := by
  simp only [sphericalDist3D_def]
  fun_prop

/-- Distance between the negative `x`-axis point `(-normX) • EuclideanSpace.single 0 1` and
`sphericalPoint3D r φ θ` equals `sphericalDist3D normX r φ θ`. -/
theorem norm_neg_smul_single_sub_sphericalPoint3D (normX r φ θ : ℝ) :
    ‖(-normX) • EuclideanSpace.single 0 (1 : ℝ) - sphericalPoint3D r φ θ‖ =
      sphericalDist3D normX r φ θ := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
    sphericalPoint3D_zero, sphericalPoint3D_one, sphericalPoint3D_two, sphericalDist3D_def]
  norm_num
  congr 1
  calc
    (-normX - r * Real.sin φ * Real.cos θ) ^ 2 + (r * Real.sin φ * Real.sin θ) ^ 2 +
        (r * Real.cos φ) ^ 2
      = normX ^ 2 + 2 * normX * r * Real.sin φ * Real.cos θ +
          (r * Real.sin φ) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
          (r * Real.cos φ) ^ 2 := by ring
    _ = normX ^ 2 + r ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) +
          2 * normX * r * Real.sin φ * Real.cos θ := by
          rw [Real.cos_sq_add_sin_sq]; ring
    _ = normX ^ 2 + r ^ 2 + 2 * normX * r * Real.sin φ * Real.cos θ := by
          rw [Real.sin_sq_add_cos_sq, mul_one]

/-! ### 3D Spherical Integration Over Open Balls -/

private def sphericalBox (R : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Ioo 0 R ×ˢ (Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi)

private def sphericalJac (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 * Real.sin p.2.2

private def sphericalMap (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sphericalPoint3D p.1 p.2.2 p.2.1

private lemma measurableSet_sphericalBox (R : ℝ) : MeasurableSet (sphericalBox R) :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)

@[fun_prop]
private lemma measurable_sphericalJac : Measurable sphericalJac := by
  unfold sphericalJac
  fun_prop

@[fun_prop]
private lemma measurable_sphericalMap : Measurable sphericalMap := by
  unfold sphericalMap
  fun_prop

private lemma sphericalJac_nonneg_of_mem {R : ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ sphericalBox R) : 0 ≤ sphericalJac p :=
  mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.2.1.le hp.2.2.2.le)

private lemma sphericalJac_pos_of_mem {R : ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ sphericalBox R) : 0 < sphericalJac p :=
  mul_pos (sq_pos_of_pos hp.1.1) (Real.sin_pos_of_pos_of_lt_pi hp.2.2.1 hp.2.2.2)

private theorem setLIntegral_Ioo_two_pi_eq_Ioo_neg_pi_pi {f : ℝ → ℝ≥0∞}
    (hf : Function.Periodic f (2 * Real.pi)) :
    ∫⁻ θ in Set.Ioo 0 (2 * Real.pi), f θ = ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, f θ := by
  have h_ne_pi : ∀ᵐ θ : ℝ ∂volume, θ ≠ Real.pi := by
    rw [ae_iff]
    simp
  have h_ne_zero : ∀ᵐ θ : ℝ ∂volume, θ ≠ (0 : ℝ) := by
    rw [ae_iff]
    simp
  have h_ae1 : (Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi) : Set ℝ) =ᵐ[volume]
      Set.Ioo 0 (2 * Real.pi) := by
    filter_upwards [h_ne_pi] with θ (hθ : θ ≠ Real.pi)
    simp only [Set.mem_union, Set.mem_Ioo]
    rcases lt_or_gt_of_ne hθ with hlt | hgt
    · exact ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ ⟨h1, by linarith⟩) (fun ⟨h1, _⟩ ↦ by linarith),
        fun ⟨h1, _⟩ ↦ Or.inl ⟨h1, hlt⟩⟩
    · exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ by linarith) (fun ⟨_, h2⟩ ↦ ⟨by linarith, h2⟩),
        fun ⟨_, h2⟩ ↦ Or.inr ⟨hgt, h2⟩⟩
  have h_ae2 : (Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi : Set ℝ) =ᵐ[volume]
      Set.Ioo (-Real.pi) Real.pi := by
    filter_upwards [h_ne_zero] with θ (hθ : θ ≠ (0 : ℝ))
    simp only [Set.mem_union, Set.mem_Ioo]
    rcases lt_or_gt_of_ne hθ with hlt | hgt
    · exact ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ ⟨h1, by linarith⟩) (fun ⟨h1, _⟩ ↦ by linarith),
        fun ⟨h1, _⟩ ↦ Or.inl ⟨h1, hlt⟩⟩
    · exact ⟨fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ by linarith) (fun ⟨_, h2⟩ ↦ ⟨by linarith, h2⟩),
        fun ⟨_, h2⟩ ↦ Or.inr ⟨hgt, h2⟩⟩
  have h_disj1 : Disjoint (Set.Ioo (0 : ℝ) Real.pi) (Set.Ioo Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ by linarith
  have h_disj2 : Disjoint (Set.Ioo (-Real.pi) 0) (Set.Ioo (0 : ℝ) Real.pi) :=
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨h2, _⟩ ↦ by linarith
  have h_shift : ∫⁻ θ in Set.Ioo (-Real.pi) 0, f θ =
      ∫⁻ θ in Set.Ioo Real.pi (2 * Real.pi), f θ := by
    have h_mp : MeasurePreserving (fun θ : ℝ ↦ θ + 2 * Real.pi) volume volume :=
      measurePreserving_add_right volume (2 * Real.pi)
    have h_emb : MeasurableEmbedding (fun θ : ℝ ↦ θ + 2 * Real.pi) :=
      (Homeomorph.addRight (2 * Real.pi)).measurableEmbedding
    have h_pre : (fun θ : ℝ ↦ θ + 2 * Real.pi) ⁻¹' Set.Ioo Real.pi (2 * Real.pi) =
        Set.Ioo (-Real.pi) 0 := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← h_mp.setLIntegral_comp_preimage_emb h_emb f (Set.Ioo Real.pi (2 * Real.pi)), h_pre]
    have hf' : ∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ := hf
    simp_rw [hf']
  rw [← Measure.restrict_congr_set h_ae1, Measure.restrict_union h_disj1 measurableSet_Ioo,
    lintegral_add_measure, ← Measure.restrict_congr_set h_ae2,
    Measure.restrict_union h_disj2 measurableSet_Ioo, lintegral_add_measure, h_shift, add_comm]

private def cartToEuclidean3 : ℝ × (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm).trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

private lemma cartToEuclidean3_apply (z x y : ℝ) :
    cartToEuclidean3 (z, (x, y)) = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z] := by
  ext i
  fin_cases i <;> rfl

private lemma measurePreserving_cartToEuclidean3 :
    MeasurePreserving cartToEuclidean3 volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.finTwoArrow (α := ℝ)).symm)
      volume volume := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    exact MeasurePreserving.prod (MeasurePreserving.id (μ := (volume : Measure ℝ)))
      (volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  exact h3.comp (h2.comp h1)

private lemma polar_target_integrand_eq {R : ℝ} (_hR : 0 ≤ R)
    (G : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (θ' : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ polarCoord.target) :
    ENNReal.ofReal q.1 * (Set.Ioi (0 : ℝ)).indicator
      (fun ρ ↦ ENNReal.ofReal ρ * (cartToEuclidean3 ⁻¹' Metric.ball 0 R).indicator
        (fun u ↦ G (cartToEuclidean3 u)) ((polarCoord.symm q).1, polarCoord.symm (ρ, θ')))
      (polarCoord.symm q).2 =
    (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (0 : ℝ) Real.pi).indicator
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ 2 * Real.sin p.2) *
        G (sphericalPoint3D p.1 p.2 θ')) q := by
  rcases q with ⟨r, φ⟩
  simp only [polarCoord_target, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo] at hq
  rcases hq with ⟨hr, hφ_neg, hφ_lt⟩
  have h_pt : cartToEuclidean3
      ((polarCoord.symm (r, φ)).1, polarCoord.symm (r * Real.sin φ, θ')) =
      sphericalPoint3D r φ θ' := by
    simp only [polarCoord_symm_apply, cartToEuclidean3_apply, sphericalPoint3D_def]
  by_cases hφ_pos : 0 < φ
  · have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
    have hρ : 0 < r * Real.sin φ := mul_pos hr hsin
    have hρ_mem : (polarCoord.symm (r, φ)).2 ∈ Set.Ioi (0 : ℝ) := by
      simpa [polarCoord_symm_apply] using hρ
    rw [Set.indicator_of_mem hρ_mem]
    simp only [polarCoord_symm_apply] at h_pt ⊢
    have h_ball :
        ((r * Real.cos φ, (r * Real.sin φ * Real.cos θ', r * Real.sin φ * Real.sin θ')) ∈
          cartToEuclidean3 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) ↔
        (r, φ) ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (0 : ℝ) Real.pi := by
      rw [Set.mem_preimage, cartToEuclidean3_apply]
      change sphericalPoint3D r φ θ' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R ↔ _
      rw [sphericalPoint3D_mem_ball_iff hr.le φ θ']
      simp [hr, hφ_pos, hφ_lt]
    by_cases hrR : r < R
    · have hmem1 : (r * Real.cos φ,
          (r * Real.sin φ * Real.cos θ', r * Real.sin φ * Real.sin θ')) ∈
          cartToEuclidean3 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R :=
        h_ball.mpr ⟨⟨hr, hrR⟩, ⟨hφ_pos, hφ_lt⟩⟩
      have hmem2 : (r, φ) ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (0 : ℝ) Real.pi :=
        ⟨⟨hr, hrR⟩, ⟨hφ_pos, hφ_lt⟩⟩
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, h_pt, ← mul_assoc,
        ← ENNReal.ofReal_mul hr.le]
      congr 2
      ring
    · have hnmem1 : (r * Real.cos φ,
          (r * Real.sin φ * Real.cos θ', r * Real.sin φ * Real.sin θ')) ∉
          cartToEuclidean3 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R :=
        fun h ↦ hrR (h_ball.mp h).1.2
      have hnmem2 : (r, φ) ∉ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (0 : ℝ) Real.pi :=
        fun h ↦ hrR h.1.2
      rw [Set.indicator_of_notMem hnmem1, Set.indicator_of_notMem hnmem2, mul_zero, mul_zero]
  · push Not at hφ_pos
    have hsin : Real.sin φ ≤ 0 := by
      have h_neg_sin : 0 ≤ Real.sin (-φ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hφ_pos) (by linarith)
      rw [Real.sin_neg] at h_neg_sin
      linarith
    have hρ : (polarCoord.symm (r, φ)).2 ≤ 0 := by
      simpa [polarCoord_symm_apply] using mul_nonpos_of_nonneg_of_nonpos hr.le hsin
    have hnmem2 : (r, φ) ∉ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (0 : ℝ) Real.pi := by
      rintro ⟨_, hφ1, _⟩
      linarith
    rw [Set.indicator_of_notMem hnmem2]
    by_cases hρ_mem : (polarCoord.symm (r, φ)).2 ∈ Set.Ioi (0 : ℝ)
    · exfalso
      exact not_lt_of_ge hρ hρ_mem
    · rw [Set.indicator_of_notMem hρ_mem, mul_zero]

private theorem map_spherical_eq_restrict_ball {R : ℝ} (hR : 0 ≤ R) :
    Measure.map sphericalMap
      ((volume.restrict (sphericalBox R)).withDensity (fun p ↦ ENNReal.ofReal (sphericalJac p))) =
    volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) := by
  ext A hA
  rw [Measure.map_apply measurable_sphericalMap hA,
    withDensity_apply _ (measurable_sphericalMap hA), Measure.restrict_apply hA,
    ← lintegral_indicator (measurable_sphericalMap hA)]
  set G : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ := A.indicator 1
  have hG : Measurable G := measurable_one.indicator hA
  have h_lhs_eq :
      ∫⁻ p in sphericalBox R,
        (sphericalMap ⁻¹' A).indicator (fun p ↦ ENNReal.ofReal (sphericalJac p)) p =
      ∫⁻ p in sphericalBox R,
        ENNReal.ofReal (sphericalJac p) * G (sphericalMap p) := by
    refine setLIntegral_congr_fun (measurableSet_sphericalBox R) (fun p _ ↦ ?_)
    by_cases hp : sphericalMap p ∈ A
    · simp [G, hp]
    · simp [G, hp]
  rw [h_lhs_eq]
  have h_rhs_eq :
      volume (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) =
      ∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, G w := by
    rw [← Measure.restrict_apply hA, ← setLIntegral_one, ← lintegral_indicator hA]
    rfl
  rw [h_rhs_eq, ← measurePreserving_cartToEuclidean3.setLIntegral_comp_preimage_emb
    cartToEuclidean3.measurableEmbedding G (Metric.ball 0 R)]
  set B : Set (ℝ × (ℝ × ℝ)) := cartToEuclidean3 ⁻¹' Metric.ball 0 R
  have hB : MeasurableSet B := cartToEuclidean3.measurable measurableSet_ball
  have h_cart :
      ∫⁻ q in B, G (cartToEuclidean3 q) =
      ∫⁻ z : ℝ, ∫⁻ xy : ℝ × ℝ, B.indicator (fun q ↦ G (cartToEuclidean3 q)) (z, xy) := by
    rw [← lintegral_indicator hB]
    have h_meas : Measurable (B.indicator fun q ↦ G (cartToEuclidean3 q)) :=
      (hG.comp cartToEuclidean3.measurable).indicator hB
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
    exact lintegral_prod _ h_meas.aemeasurable
  rw [h_cart]
  have h_polar1 :
      (∫⁻ z : ℝ, ∫⁻ xy : ℝ × ℝ, B.indicator (fun q ↦ G (cartToEuclidean3 q)) (z, xy)) =
      ∫⁻ p in polarCoord.target, ∫⁻ z : ℝ, ENNReal.ofReal p.1 *
        B.indicator (fun q ↦ G (cartToEuclidean3 q)) (z, polarCoord.symm p) := by
    simp_rw [← lintegral_comp_polarCoord_symm]
    have h_meas : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
        ENNReal.ofReal q.2.1 * B.indicator (fun u ↦ G (cartToEuclidean3 u))
          (q.1, polarCoord.symm q.2)) := by
      refine (ENNReal.continuous_ofReal.measurable.comp measurable_snd.fst).mul ?_
      exact ((hG.comp cartToEuclidean3.measurable).indicator hB).comp
        (measurable_fst.prodMk (continuous_polarCoord_symm.measurable.comp measurable_snd))
    exact lintegral_lintegral_swap h_meas.aemeasurable
  rw [h_polar1]
  have h_split1 :
      (∫⁻ p in polarCoord.target, ∫⁻ z : ℝ, ENNReal.ofReal p.1 *
        B.indicator (fun q ↦ G (cartToEuclidean3 q)) (z, polarCoord.symm p)) =
      ∫⁻ θ' in Set.Ioo (-Real.pi) Real.pi, ∫⁻ q : ℝ × ℝ,
        (Set.Ioi (0 : ℝ)).indicator (fun ρ ↦ ENNReal.ofReal ρ *
          B.indicator (fun u ↦ G (cartToEuclidean3 u)) (q.1, polarCoord.symm (ρ, θ'))) q.2 := by
    rw [polarCoord_target, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    have h_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal q.1.1 *
        B.indicator (fun u ↦ G (cartToEuclidean3 u)) (q.2, polarCoord.symm q.1)) := by
      refine (ENNReal.continuous_ofReal.measurable.comp measurable_fst.fst).mul ?_
      exact ((hG.comp cartToEuclidean3.measurable).indicator hB).comp
        (measurable_snd.prodMk (continuous_polarCoord_symm.measurable.comp measurable_fst))
    rw [lintegral_prod_symm _ h_meas.lintegral_prod_right'.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun θ' _ ↦ ?_)
    let F2 : ℝ → ℝ → ℝ≥0∞ := fun z ρ ↦ (Set.Ioi (0 : ℝ)).indicator
      (fun ρ ↦ ENNReal.ofReal ρ * B.indicator (fun u ↦ G (cartToEuclidean3 u))
        (z, polarCoord.symm (ρ, θ'))) ρ
    have h_meas2 : Measurable (Function.uncurry F2) := by
      refine Measurable.indicator ?_ (measurable_snd measurableSet_Ioi)
      refine (ENNReal.continuous_ofReal.measurable.comp measurable_snd).mul ?_
      exact ((hG.comp cartToEuclidean3.measurable).indicator hB).comp
        (measurable_fst.prodMk (continuous_polarCoord_symm.measurable.comp
          (measurable_snd.prodMk measurable_const)))
    have h_rhs2 : (∫⁻ q : ℝ × ℝ, Function.uncurry F2 q) =
        ∫⁻ ρ : ℝ, ∫⁻ z : ℝ, F2 z ρ := by
      rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod (Function.uncurry F2) h_meas2.aemeasurable]
      dsimp only [Function.uncurry]
      rw [lintegral_lintegral_swap h_meas2.aemeasurable]
    change (∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ z : ℝ, ENNReal.ofReal a *
        B.indicator (fun u ↦ G (cartToEuclidean3 u)) (z, polarCoord.symm (a, θ'))) =
      ∫⁻ q : ℝ × ℝ, Function.uncurry F2 q
    rw [h_rhs2, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr (fun a ↦ ?_)
    by_cases ha : a ∈ Set.Ioi (0 : ℝ) <;> simp [F2, ha]
  rw [h_split1]
  have h_polar2 :
      (∫⁻ θ' in Set.Ioo (-Real.pi) Real.pi, ∫⁻ q : ℝ × ℝ,
        (Set.Ioi (0 : ℝ)).indicator (fun ρ ↦ ENNReal.ofReal ρ *
          B.indicator (fun u ↦ G (cartToEuclidean3 u)) (q.1, polarCoord.symm (ρ, θ'))) q.2) =
      ∫⁻ θ' in Set.Ioo (-Real.pi) Real.pi, ∫⁻ r in Set.Ioo (0 : ℝ) R,
        ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (r ^ 2 * Real.sin φ) * G (sphericalPoint3D r φ θ') := by
    refine setLIntegral_congr_fun measurableSet_Ioo (fun θ' _ ↦ ?_)
    rw [← lintegral_comp_polarCoord_symm]
    simp only [smul_eq_mul]
    have h_congr :
        (∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 * (Set.Ioi (0 : ℝ)).indicator
          (fun ρ ↦ ENNReal.ofReal ρ *
            B.indicator (fun u ↦ G (cartToEuclidean3 u))
              ((polarCoord.symm q).1, polarCoord.symm (ρ, θ')))
          (polarCoord.symm q).2) =
        ∫⁻ q in polarCoord.target, (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (0 : ℝ) Real.pi).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ 2 * Real.sin p.2) *
            G (sphericalPoint3D p.1 p.2 θ')) q :=
      setLIntegral_congr_fun polarCoord.open_target.measurableSet
        (fun q hq ↦ polar_target_integrand_eq hR G θ' hq)
    rw [h_congr]
    have h_sub : Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (0 : ℝ) Real.pi ⊆ polarCoord.target := by
      rintro ⟨r, φ⟩ ⟨⟨hr1, _⟩, ⟨_, hφ2⟩⟩
      exact ⟨hr1, ⟨by linarith [Real.pi_pos], hφ2⟩⟩
    rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo),
      Set.inter_eq_self_of_subset_left h_sub, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    have h_meas : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.1 ^ 2 * Real.sin p.2) * G (sphericalPoint3D p.1 p.2 θ')) := by
      refine (ENNReal.continuous_ofReal.measurable.comp (by fun_prop)).mul ?_
      exact hG.comp (by fun_prop)
    exact lintegral_prod _ h_meas.aemeasurable
  rw [h_polar2]
  have h_swap_r :
      (∫⁻ θ' in Set.Ioo (-Real.pi) Real.pi, ∫⁻ r in Set.Ioo (0 : ℝ) R,
        ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (r ^ 2 * Real.sin φ) * G (sphericalPoint3D r φ θ')) =
      ∫⁻ r in Set.Ioo (0 : ℝ) R, ∫⁻ θ' in Set.Ioo (-Real.pi) Real.pi,
        ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (r ^ 2 * Real.sin φ) * G (sphericalPoint3D r φ θ') := by
    have h_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        ENNReal.ofReal (q.1.2 ^ 2 * Real.sin q.2) * G (sphericalPoint3D q.1.2 q.2 q.1.1)) := by
      refine (ENNReal.continuous_ofReal.measurable.comp (by fun_prop)).mul ?_
      exact hG.comp (by fun_prop)
    exact lintegral_lintegral_swap h_meas.lintegral_prod_right'.aemeasurable
  rw [h_swap_r]
  have h_shift_θ :
      (∫⁻ r in Set.Ioo (0 : ℝ) R, ∫⁻ θ' in Set.Ioo (-Real.pi) Real.pi,
        ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (r ^ 2 * Real.sin φ) * G (sphericalPoint3D r φ θ')) =
      ∫⁻ r in Set.Ioo (0 : ℝ) R, ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (r ^ 2 * Real.sin φ) * G (sphericalPoint3D r φ θ) := by
    refine setLIntegral_congr_fun measurableSet_Ioo (fun r _ ↦ ?_)
    have h_meas : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (r ^ 2 * Real.sin p.2) * G (sphericalPoint3D r p.2 p.1)) := by
      refine (ENNReal.continuous_ofReal.measurable.comp (by fun_prop)).mul ?_
      exact hG.comp (by fun_prop)
    rw [lintegral_lintegral_swap h_meas.aemeasurable]
    have h_per : ∀ φ : ℝ, ∫⁻ θ' in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (r ^ 2 * Real.sin φ) * G (sphericalPoint3D r φ θ') =
        ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (r ^ 2 * Real.sin φ) * G (sphericalPoint3D r φ θ) := by
      intro φ
      refine (setLIntegral_Ioo_two_pi_eq_Ioo_neg_pi_pi (fun θ ↦ ?_)).symm
      simp [sphericalPoint3D_def]
    simp_rw [h_per]
    have h_meas' : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (r ^ 2 * Real.sin p.1) * G (sphericalPoint3D r p.1 p.2)) := by
      refine (ENNReal.continuous_ofReal.measurable.comp (by fun_prop)).mul ?_
      exact hG.comp (by fun_prop)
    exact lintegral_lintegral_swap h_meas'.aemeasurable
  rw [h_shift_θ]
  have h_recombine :
      (∫⁻ p in sphericalBox R, ENNReal.ofReal (sphericalJac p) * G (sphericalMap p)) =
      ∫⁻ r in Set.Ioo (0 : ℝ) R, ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (r ^ 2 * Real.sin φ) * G (sphericalPoint3D r φ θ) := by
    have h_meas1 : Measurable (fun p : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (sphericalJac p) * G (sphericalMap p)) :=
      (ENNReal.continuous_ofReal.measurable.comp measurable_sphericalJac).mul
        (hG.comp measurable_sphericalMap)
    rw [sphericalBox, Measure.volume_eq_prod ℝ (ℝ × ℝ), ← Measure.prod_restrict,
      lintegral_prod _ h_meas1.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun r _ ↦ ?_)
    have h_meas2 : Measurable (fun q : ℝ × ℝ ↦
        ENNReal.ofReal (r ^ 2 * Real.sin q.2) * G (sphericalPoint3D r q.2 q.1)) := by
      refine (ENNReal.continuous_ofReal.measurable.comp (by fun_prop)).mul ?_
      exact hG.comp (by fun_prop)
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact lintegral_prod _ h_meas2.aemeasurable
  exact h_recombine

/-- `ℝ≥0∞` Lebesgue integral over `Metric.ball 0 R` in 3D spherical coordinates
`(r, θ, φ) ∈ (0, R) × (0, 2π) × (0, π)`. -/
theorem setLIntegral_ball_eq_spherical {R : ℝ} (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞}
    (hf : AEMeasurable f (MeasureTheory.volume.restrict (Metric.ball 0 R))) :
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, f x =
      ∫⁻ r in Set.Ioo (0 : ℝ) R, ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (r ^ 2 * Real.sin φ) * f (sphericalPoint3D r φ θ) := by
  let μS : Measure (ℝ × ℝ × ℝ) := volume.restrict (sphericalBox R)
  let w : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (sphericalJac p)
  have hw : Measurable w := ENNReal.continuous_ofReal.measurable.comp measurable_sphericalJac
  have h_map : Measure.map sphericalMap (μS.withDensity w) =
      volume.restrict (Metric.ball 0 R) :=
    map_spherical_eq_restrict_ball hR
  rw [← h_map] at hf ⊢
  have hw_pos : ∀ᵐ p ∂μS, w p ≠ 0 := by
    rw [ae_restrict_iff' (measurableSet_sphericalBox R)]
    exact Filter.Eventually.of_forall fun p hp ↦
      ENNReal.ofReal_ne_zero_iff.mpr (sphericalJac_pos_of_mem hp)
  have h_ac : μS ≪ μS.withDensity w := withDensity_absolutelyContinuous' hw.aemeasurable hw_pos
  have hf_comp : AEMeasurable (fun p ↦ f (sphericalMap p)) μS :=
    AEMeasurable.mono_ac (AEMeasurable.comp_aemeasurable' hf measurable_sphericalMap.aemeasurable)
      h_ac
  rw [lintegral_map' hf measurable_sphericalMap.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hf_comp]
  have h_prod1 : AEMeasurable (fun p : ℝ × ℝ × ℝ ↦ w p * f (sphericalMap p)) μS :=
    hw.aemeasurable.mul hf_comp
  have h_μS_eq : μS = (volume.restrict (Set.Ioo (0 : ℝ) R)).prod
      ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
        (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) := by
    simp only [μS, sphericalBox, Measure.volume_eq_prod, Measure.prod_restrict]
  rw [h_μS_eq] at h_prod1 ⊢
  let g₀ : ℝ × ℝ × ℝ → ℝ≥0∞ := h_prod1.mk _
  have hg₀_meas : Measurable g₀ := h_prod1.measurable_mk
  have hg₀_ae : (fun p : ℝ × ℝ × ℝ ↦ w p * f (sphericalMap p)) =ᵐ[
      (volume.restrict (Set.Ioo (0 : ℝ) R)).prod
        ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)))] g₀ :=
    h_prod1.ae_eq_mk
  calc
    ∫⁻ p : ℝ × ℝ × ℝ, w p * f (sphericalMap p) ∂
        ((volume.restrict (Set.Ioo (0 : ℝ) R)).prod
          ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
            (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))))
      = ∫⁻ p : ℝ × ℝ × ℝ, g₀ p ∂
          ((volume.restrict (Set.Ioo (0 : ℝ) R)).prod
            ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
              (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)))) :=
          lintegral_congr_ae hg₀_ae
    _ = ∫⁻ r in Set.Ioo (0 : ℝ) R,
          ∫⁻ q : ℝ × ℝ, g₀ (r, q) ∂
            ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
              (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) :=
          lintegral_prod g₀ hg₀_meas.aemeasurable
    _ = ∫⁻ r in Set.Ioo (0 : ℝ) R,
          ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi, g₀ (r, θ, φ) := by
          refine setLIntegral_congr_fun measurableSet_Ioo (fun r _ ↦ ?_)
          exact lintegral_prod (fun q : ℝ × ℝ ↦ g₀ (r, q))
            (hg₀_meas.comp measurable_prodMk_left).aemeasurable
    _ = ∫⁻ r in Set.Ioo (0 : ℝ) R,
          ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
              ENNReal.ofReal (r ^ 2 * Real.sin φ) * f (sphericalPoint3D r φ θ) := by
          refine lintegral_congr_ae ?_
          filter_upwards [Measure.ae_ae_of_ae_prod hg₀_ae.symm] with r hr
          refine lintegral_congr_ae ?_
          filter_upwards [Measure.ae_ae_of_ae_prod hr] with θ hθ
          exact lintegral_congr_ae hθ

/-- Equivalence of `IntegrableOn` on `Metric.ball 0 R` and on `(0, R) × (0, 2π) × (0, π)`
weighted by `r ^ 2 * sin φ`. -/
theorem integrableOn_ball_iff_spherical {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℝ} (hR : 0 ≤ R) {f : EuclideanSpace ℝ (Fin 3) → F}
    (hf : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Metric.ball 0 R))) :
    MeasureTheory.IntegrableOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)
      MeasureTheory.volume ↔
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ × ℝ ↦ (p.1 ^ 2 * Real.sin p.2.2) • f (sphericalPoint3D p.1 p.2.2 p.2.1))
      (Set.Ioo 0 R ×ˢ (Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi)) := by
  let μS : Measure (ℝ × ℝ × ℝ) := volume.restrict (sphericalBox R)
  let w : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (sphericalJac p)
  have hw : Measurable w := ENNReal.continuous_ofReal.measurable.comp measurable_sphericalJac
  change Integrable f (volume.restrict (Metric.ball 0 R)) ↔
    Integrable (fun p : ℝ × ℝ × ℝ ↦ sphericalJac p • f (sphericalMap p)) μS
  rw [← map_spherical_eq_restrict_ball hR] at hf ⊢
  rw [integrable_map_measure hf measurable_sphericalMap.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hw
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  change ∀ᵐ p ∂(volume.restrict (sphericalBox R)),
    (w p).toReal • f (sphericalMap p) = sphericalJac p • f (sphericalMap p)
  rw [ae_restrict_iff' (measurableSet_sphericalBox R)]
  refine Filter.Eventually.of_forall fun p hp ↦ ?_
  rw [ENNReal.toReal_ofReal (sphericalJac_nonneg_of_mem hp)]

private theorem setIntegral_ball_eq_spherical_set {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {R : ℝ} (hR : 0 ≤ R) {f : EuclideanSpace ℝ (Fin 3) → F}
    (hf : MeasureTheory.IntegrableOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)
      MeasureTheory.volume) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, f x =
      ∫ r in Set.Ioo (0 : ℝ) R, ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ φ in Set.Ioo (0 : ℝ) Real.pi,
          (r ^ 2 * Real.sin φ) • f (sphericalPoint3D r φ θ) := by
  have hf_sph : IntegrableOn
      (fun p : ℝ × ℝ × ℝ ↦ sphericalJac p • f (sphericalMap p)) (sphericalBox R) :=
    (integrableOn_ball_iff_spherical hR hf.aestronglyMeasurable).mp hf
  let μS : Measure (ℝ × ℝ × ℝ) := volume.restrict (sphericalBox R)
  let w : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (sphericalJac p)
  have hw : Measurable w := ENNReal.continuous_ofReal.measurable.comp measurable_sphericalJac
  have hf_map : AEStronglyMeasurable f (Measure.map sphericalMap (μS.withDensity w)) := by
    rw [map_spherical_eq_restrict_ball hR]
    exact hf.aestronglyMeasurable
  have h1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, f x =
      ∫ p in sphericalBox R, sphericalJac p • f (sphericalMap p) := by
    rw [← map_spherical_eq_restrict_ball hR,
      integral_map measurable_sphericalMap.aemeasurable hf_map,
      integral_withDensity_eq_integral_toReal_smul hw
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun (measurableSet_sphericalBox R) (fun p hp ↦ ?_)
    rw [ENNReal.toReal_ofReal (sphericalJac_nonneg_of_mem hp)]
  have hf_sph' : Integrable
      (fun p : ℝ × ℝ × ℝ ↦ sphericalJac p • f (sphericalMap p))
      ((volume.restrict (Set.Ioo (0 : ℝ) R)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) Real.pi))) := by
    have h_tmp : Integrable (fun p : ℝ × ℝ × ℝ ↦ sphericalJac p • f (sphericalMap p))
        (volume.restrict (sphericalBox R)) := hf_sph
    rwa [sphericalBox, Measure.volume_eq_prod ℝ (ℝ × ℝ), ← Measure.prod_restrict] at h_tmp
  rw [h1, sphericalBox, Measure.volume_eq_prod ℝ (ℝ × ℝ), setIntegral_prod _ hf_sph]
  refine integral_congr_ae ?_
  filter_upwards [hf_sph'.prod_right_ae] with r hr
  have hr' : IntegrableOn (fun y : ℝ × ℝ ↦ sphericalJac (r, y) • f (sphericalMap (r, y)))
      (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) Real.pi) volume := hr
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact setIntegral_prod _ hr'

/-- Bochner integral over `Metric.ball 0 R` expressed as an iterated interval integral over
`r ∈ (0, R)`, `θ ∈ (0, 2π)`, `φ ∈ (0, π)`. -/
theorem integral_ball_eq_spherical {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℝ} (hR : 0 ≤ R) {f : EuclideanSpace ℝ (Fin 3) → F}
    (hf : MeasureTheory.IntegrableOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)
      MeasureTheory.volume) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, f x =
      ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi,
        (r ^ 2 * Real.sin φ) • f (sphericalPoint3D r φ θ) := by
  rw [setIntegral_ball_eq_spherical_set hR hf]
  simp_rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]

/-- Fubini-swapped Bochner integral over `Metric.ball 0 R` expressed as an iterated interval
integral over `α ∈ (0, π)`, `r ∈ (0, R)`, `β ∈ (0, 2π)`. -/
theorem integral_ball_eq_spherical_alpha_r_beta {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {R : ℝ} (hR : 0 ≤ R) {f : EuclideanSpace ℝ (Fin 3) → F}
    (hf : MeasureTheory.IntegrableOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R)
      MeasureTheory.volume) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, f x =
      ∫ α in (0 : ℝ)..Real.pi, ∫ r in (0 : ℝ)..R, ∫ β in (0 : ℝ)..(2 * Real.pi),
        (r ^ 2 * Real.sin α) • f (sphericalPoint3D r α β) := by
  have hf_sph : IntegrableOn
      (fun p : ℝ × ℝ × ℝ ↦ (p.1 ^ 2 * Real.sin p.2.2) • f (sphericalPoint3D p.1 p.2.2 p.2.1))
      (Set.Ioo 0 R ×ˢ (Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi)) :=
    (integrableOn_ball_iff_spherical hR hf.aestronglyMeasurable).mp hf
  have hf_prod1 : Integrable
      (fun p : ℝ × ℝ × ℝ ↦ (p.1 ^ 2 * Real.sin p.2.2) • f (sphericalPoint3D p.1 p.2.2 p.2.1))
      ((volume.restrict (Set.Ioo (0 : ℝ) R)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) Real.pi))) := by
    have h_tmp : Integrable
        (fun p : ℝ × ℝ × ℝ ↦ (p.1 ^ 2 * Real.sin p.2.2) • f (sphericalPoint3D p.1 p.2.2 p.2.1))
        (volume.restrict (Set.Ioo 0 R ×ˢ (Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi))) :=
      hf_sph
    rwa [Measure.volume_eq_prod ℝ (ℝ × ℝ), ← Measure.prod_restrict] at h_tmp
  have h_swap1 :
      (∫ r in Set.Ioo (0 : ℝ) R, ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ φ in Set.Ioo (0 : ℝ) Real.pi,
          (r ^ 2 * Real.sin φ) • f (sphericalPoint3D r φ θ)) =
      ∫ r in Set.Ioo (0 : ℝ) R, ∫ α in Set.Ioo (0 : ℝ) Real.pi,
        ∫ β in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (r ^ 2 * Real.sin α) • f (sphericalPoint3D r α β) := by
    refine integral_congr_ae ?_
    filter_upwards [hf_prod1.prod_right_ae] with r hr
    have hr' : Integrable
        (fun q : ℝ × ℝ ↦ (r ^ 2 * Real.sin q.2) • f (sphericalPoint3D r q.2 q.1))
        ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))) := by
      rwa [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hr
    exact integral_integral_swap hr'
  let e_reassoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) :=
    MeasurableEquiv.prodAssoc.trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)))
  have h_mp_reassoc : MeasurePreserving e_reassoc volume volume := by
    have h_swap_mp : MeasurePreserving
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)))
        volume volume := by
      rw [Measure.volume_eq_prod ℝ (ℝ × ℝ)]
      exact MeasurePreserving.prod (MeasurePreserving.id (μ := (volume : Measure ℝ)))
        Measure.measurePreserving_swap
    exact h_swap_mp.comp volume_preserving_prodAssoc
  have hf_reassoc : Integrable
      (fun p : (ℝ × ℝ) × ℝ ↦
        (p.1.1 ^ 2 * Real.sin p.1.2) • f (sphericalPoint3D p.1.1 p.1.2 p.2))
      (((volume.restrict (Set.Ioo (0 : ℝ) R)).prod (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))).prod
        (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi)))) := by
    have hf_prod : Integrable
        (fun p : ℝ × ℝ × ℝ ↦ (p.1 ^ 2 * Real.sin p.2.2) • f (sphericalPoint3D p.1 p.2.2 p.2.1))
        ((volume.restrict (Set.Ioo (0 : ℝ) R)).prod
          ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
            (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)))) := by
      have h_tmp : Integrable
          (fun p : ℝ × ℝ × ℝ ↦ (p.1 ^ 2 * Real.sin p.2.2) • f (sphericalPoint3D p.1 p.2.2 p.2.1))
          (volume.restrict (Set.Ioo 0 R ×ˢ (Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi))) :=
        hf_sph
      rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ,
        ← Measure.prod_restrict, ← Measure.prod_restrict] at h_tmp
      exact h_tmp
    have h_pre : e_reassoc ⁻¹' (Set.Ioo (0 : ℝ) R ×ˢ
        (Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioo (0 : ℝ) Real.pi)) =
        (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (0 : ℝ) Real.pi) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
      ext ⟨⟨r, α⟩, β⟩
      simp [e_reassoc, MeasurableEquiv.prodCongr]
      tauto
    have h_res_mp : MeasurePreserving e_reassoc
        (((volume.restrict (Set.Ioo (0 : ℝ) R)).prod
            (volume.restrict (Set.Ioo (0 : ℝ) Real.pi))).prod
          (volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))))
        ((volume.restrict (Set.Ioo (0 : ℝ) R)).prod
          ((volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))).prod
            (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)))) := by
      rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ,
        ← Measure.volume_eq_prod (ℝ × ℝ) ℝ, Measure.prod_restrict, Measure.prod_restrict,
        ← Measure.volume_eq_prod ℝ ℝ, ← Measure.volume_eq_prod ℝ (ℝ × ℝ), ← h_pre]
      exact h_mp_reassoc.restrict_preimage
        (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
    exact (h_res_mp.integrable_comp_emb e_reassoc.measurableEmbedding
      (g := fun p : ℝ × ℝ × ℝ ↦
        (p.1 ^ 2 * Real.sin p.2.2) • f (sphericalPoint3D p.1 p.2.2 p.2.1))).mpr hf_prod
  have h_swap2 :
      (∫ r in Set.Ioo (0 : ℝ) R, ∫ α in Set.Ioo (0 : ℝ) Real.pi,
        ∫ β in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (r ^ 2 * Real.sin α) • f (sphericalPoint3D r α β)) =
      ∫ α in Set.Ioo (0 : ℝ) Real.pi, ∫ r in Set.Ioo (0 : ℝ) R,
        ∫ β in Set.Ioo (0 : ℝ) (2 * Real.pi),
          (r ^ 2 * Real.sin α) • f (sphericalPoint3D r α β) :=
    integral_integral_swap hf_reassoc.integral_prod_left
  rw [setIntegral_ball_eq_spherical_set hR hf, h_swap1, h_swap2]
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]

/-! ### Orthogonal Rotation Alignment and Radial-Offset Ball Integrals -/

/-- For any vector `v : EuclideanSpace ℝ (Fin 3)`, there exists a linear isometry equivalence
`U` mapping `v` to `(-‖v‖) • EuclideanSpace.single 0 1` on the negative `x`-axis. -/
theorem exists_linearIsometryEquiv_apply_eq_neg_norm_single
    (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      U v = (-‖v‖) • EuclideanSpace.single 0 (1 : ℝ) := by
  let w : EuclideanSpace ℝ (Fin 3) := (-‖v‖) • EuclideanSpace.single 0 (1 : ℝ)
  have hw_norm : ‖w‖ = ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (norm_nonneg v)]
    have h_single : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
      simp
    rw [h_single, mul_one]
  exact ⟨Submodule.reflection (ℝ ∙ (v - w))ᗮ, Submodule.reflection_sub hw_norm.symm⟩

private lemma measurePreserving_restrict_ball
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    MeasurePreserving U (volume.restrict (Metric.ball 0 R))
      (volume.restrict (Metric.ball 0 R)) := by
  have h_pre : U ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
    rw [U.preimage_ball, map_zero]
  have h_eq : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) =
      volume.restrict (U ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) := by
    rw [h_pre]
  conv_lhs => rw [h_eq]
  exact U.measurePreserving.restrict_preimage measurableSet_ball

/-- Equivalence of `IntegrableOn` for a radial-offset function `x ↦ g ‖v - x‖` on
`Metric.ball 0 R` and on `(0, R) × (0, 2π) × (0, π)` weighted by `r ^ 2 * sin φ`. -/
theorem integrableOn_ball_radial_offset_iff_spherical {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {R : ℝ} (hR : 0 ≤ R) (v : EuclideanSpace ℝ (Fin 3)) {g : ℝ → F}
    (hg : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖v - x‖)
      (MeasureTheory.volume.restrict (Metric.ball 0 R))) :
    MeasureTheory.IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖v - x‖)
      (Metric.ball 0 R) MeasureTheory.volume ↔
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ × ℝ ↦
        (p.1 ^ 2 * Real.sin p.2.2) • g (sphericalDist3D ‖v‖ p.1 p.2.2 p.2.1))
      (Set.Ioo 0 R ×ˢ (Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi)) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_eq_neg_norm_single v
  let h : EuclideanSpace ℝ (Fin 3) → F :=
    fun y ↦ g ‖(-‖v‖) • EuclideanSpace.single 0 (1 : ℝ) - y‖
  have h_comp : (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖v - x‖) = h ∘ U := by
    ext x
    simp only [Function.comp_apply, h, ← hU, ← map_sub, U.norm_map]
  have h_mp := measurePreserving_restrict_ball U R
  have h_mp_symm := measurePreserving_restrict_ball U.symm R
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Metric.ball 0 R)) := by
    have hh_eq : h = (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖v - x‖) ∘ U.symm := by
      ext y
      simp [h_comp]
    rw [hh_eq]
    exact hg.comp_quasiMeasurePreserving h_mp_symm.quasiMeasurePreserving
  have h_int_iff : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖v - x‖)
      (Metric.ball 0 R) volume ↔ IntegrableOn h (Metric.ball 0 R) volume := by
    change Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖v - x‖)
        (volume.restrict (Metric.ball 0 R)) ↔
      Integrable h (volume.restrict (Metric.ball 0 R))
    rw [h_comp]
    exact h_mp.integrable_comp_emb U.toMeasurableEquiv.measurableEmbedding
  rw [h_int_iff, integrableOn_ball_iff_spherical hR hh_meas]
  simp_rw [h, norm_neg_smul_single_sub_sphericalPoint3D]

/-- Bochner integral of a radial-offset function `x ↦ g ‖v - x‖` over `Metric.ball 0 R` expressed
in aligned 3D spherical coordinates. -/
theorem integral_ball_radial_offset_eq_spherical {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {R : ℝ} (hR : 0 ≤ R) (v : EuclideanSpace ℝ (Fin 3)) {g : ℝ → F}
    (hg : MeasureTheory.IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖v - x‖)
      (Metric.ball 0 R) MeasureTheory.volume) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, g ‖v - x‖ =
      ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..Real.pi,
        (r ^ 2 * Real.sin φ) • g (sphericalDist3D ‖v‖ r φ θ) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_eq_neg_norm_single v
  let h : EuclideanSpace ℝ (Fin 3) → F :=
    fun y ↦ g ‖(-‖v‖) • EuclideanSpace.single 0 (1 : ℝ) - y‖
  have h_comp : (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖v - x‖) = h ∘ U := by
    ext x
    simp only [Function.comp_apply, h, ← hU, ← map_sub, U.norm_map]
  have h_pre : U ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
    rw [U.preimage_ball, map_zero]
  have hh_int : IntegrableOn h (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R) volume := by
    have h_mp := measurePreserving_restrict_ball U R
    have hh_comp : Integrable (h ∘ U) (volume.restrict (Metric.ball 0 R)) := by
      simpa [IntegrableOn, h_comp] using hg
    exact (h_mp.integrable_comp_emb U.toMeasurableEquiv.measurableEmbedding).mp hh_comp
  have h_int_eq : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, g ‖v - x‖ =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, h y := by
    rw [h_comp]
    have h_emb : MeasurableEmbedding U := U.toMeasurableEquiv.measurableEmbedding
    have h_map := h_emb.setIntegral_map (μ := volume) h (Metric.ball 0 R)
    rw [U.measurePreserving.map_eq, h_pre] at h_map
    exact h_map.symm
  rw [h_int_eq, integral_ball_eq_spherical hR hh_int]
  simp_rw [h, norm_neg_smul_single_sub_sphericalPoint3D]

/-- `ℝ≥0∞` Lebesgue integral of a radial-offset function `x ↦ g ‖v - x‖` over `Metric.ball 0 R`
expressed in aligned 3D spherical coordinates. -/
theorem setLIntegral_ball_radial_offset_eq_spherical {R : ℝ} (hR : 0 ≤ R)
    (v : EuclideanSpace ℝ (Fin 3)) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖v - x‖)
      (MeasureTheory.volume.restrict (Metric.ball 0 R))) :
    ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, g ‖v - x‖ =
      ∫⁻ r in Set.Ioo (0 : ℝ) R, ∫⁻ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (r ^ 2 * Real.sin φ) * g (sphericalDist3D ‖v‖ r φ θ) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_eq_neg_norm_single v
  let h : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    fun y ↦ g ‖(-‖v‖) • EuclideanSpace.single 0 (1 : ℝ) - y‖
  have h_comp : (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖v - x‖) = h ∘ U := by
    ext x
    simp only [Function.comp_apply, h, ← hU, ← map_sub, U.norm_map]
  have h_pre : U ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
    rw [U.preimage_ball, map_zero]
  have hh_meas : AEMeasurable h (volume.restrict (Metric.ball 0 R)) := by
    have h_mp := measurePreserving_restrict_ball U.symm R
    have hh_eq : h = (fun x : EuclideanSpace ℝ (Fin 3) ↦ g ‖v - x‖) ∘ U.symm := by
      ext y
      simp [h_comp]
    rw [hh_eq]
    exact hg.comp_quasiMeasurePreserving h_mp.quasiMeasurePreserving
  have h_lint_eq : ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, g ‖v - x‖ =
      ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R, h y := by
    rw [h_comp]
    have h_emb : MeasurableEmbedding U := U.toMeasurableEquiv.measurableEmbedding
    have h_map := U.measurePreserving.setLIntegral_comp_preimage_emb h_emb h (Metric.ball 0 R)
    rwa [h_pre] at h_map
  rw [h_lint_eq, setLIntegral_ball_eq_spherical hR hh_meas]
  simp_rw [h, norm_neg_smul_single_sub_sphericalPoint3D]

end Papers.arxiv_2303_08015

end
