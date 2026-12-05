module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper, "Global
   Positioning: the Uniqueness Question and a New Solution Method", arXiv:2310.09261 (v1),
   https://arxiv.org/abs/2310.09261v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09261.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Section 2: Quadrics with a Focus

This module formalizes Section 2 of Mireille Boutin and Gregor Kemper, *Global Positioning: the
Uniqueness Question and a New Solution Method* (`arXiv:2310.09261v1`), together with the algebraic
distance-sum/difference identities and sheet separation
used in Section 3, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09261.directrixHyperplane`, `infDist_directrixHyperplane`,
  `mem_focusQuadricSet_iff_infDist`, `focusQuadricSet_zero`: equivalence between
  and , including spheres.
* `Papers.arxiv_2310_09261.semilatus_slice_eq`: slice by the affine plane through `F` normal
  to `ũ`, yielding the semilatus rectum `|l|`.
* `Papers.arxiv_2310_09261.mem_focusQuadricSet_iff_sq` through `table_case4_iff`: standard
  equations – and Table 1.
* `Papers.arxiv_2310_09261.collinear_of_eccentricity_le_one_of_semilatus_zero`,
  `not_collinear_focusQuadricSet_iff`, `focusQuadric_cases`, `focusQuadric_classification`:
  exhaustive and mutually exclusive classification into five geometric classes.
* `Papers.arxiv_2310_09261.setDistance_hyperboloid_sheets`, `otherFocus`,
  `focusQuadricSet_otherFocus`, `dist_add_otherFocus_of_lt_one`,
  `dist_otherFocus_of_one_lt_posSheet`: sheet counts, sheet distance `2a`, second focus `F'`, and
   / .
* `Papers.arxiv_2310_09261.focusQuadricPoly`, `focusQuadric_eq_zero_quadric`: quadratic
  polynomial realization for Section 6.

## Source correspondence

* `unknown_emission.tex`, Section 2 (`sQuadric`): –,
  , , .
* `unknown_emission.tex`, Section 3 (`sGeometry`): , , and
  hyperboloid sheet distance `2a` in .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_09261

open scoped RealInnerProductSpace
open Finset

noncomputable section

/-! ### Focus-directrix equivalence and directrix hyperplane -/

/-- Directrix hyperplane `H = {P ∈ ℝ^n | ⟪u, P⟫ = α}` from Section 2. -/
def directrixHyperplane {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {P | ⟪u, P⟫ = α}

theorem directrixHyperplane_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    directrixHyperplane u α = {P | ⟪u, P⟫ = α} := rfl

@[simp]
theorem mem_directrixHyperplane {n : ℕ} {u P : EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    P ∈ directrixHyperplane u α ↔ ⟪u, P⟫ = α := Iff.rfl

@[simp]
theorem directrixHyperplane_neg {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    directrixHyperplane (-u) (-α) = directrixHyperplane u α := by
  ext P
  simp only [mem_directrixHyperplane, inner_neg_left]
  constructor <;> intro h <;> linarith

/-- Directrix hyperplane as an `AffineSubspace` when `u ≠ 0`. -/
def directrixAffineSubspace {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
  AffineSubspace.mk' ((α / ‖u‖ ^ 2) • u) (innerSL ℝ u).toLinearMap.ker

theorem coe_directrixAffineSubspace {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (α : ℝ) :
    (directrixAffineSubspace u α : Set (EuclideanSpace ℝ (Fin n))) =
      directrixHyperplane u α := by
  ext P
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  simp only [directrixAffineSubspace, SetLike.mem_coe, AffineSubspace.mem_mk',
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, mem_directrixHyperplane]
  rw [vsub_eq_sub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hu2, sub_eq_zero]

theorem isAffineHyperplane_directrixAffineSubspace {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ≠ 0) (α : ℝ) :
    IsAffineHyperplane (directrixAffineSubspace u α) := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  refine ⟨⟨(α / ‖u‖ ^ 2) • u, ?_⟩, ?_⟩
  · rw [coe_directrixAffineSubspace hu α, mem_directrixHyperplane,
      real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2]
  · set φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := (innerSL ℝ u).toLinearMap
    have htop : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun r _ ↦
      ⟨(r / ‖u‖ ^ 2) • u, by simp [φ, div_mul_cancel₀ _ hu2]⟩
    have hrank := LinearMap.finrank_range_add_finrank_ker φ
    rw [htop, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrank
    have hdir : (directrixAffineSubspace u α).direction = φ.ker := by
      simp [directrixAffineSubspace, φ]
    rw [hdir]; omega

/-- Distance from a point `P` to the hyperplane `{Q | ⟪u, Q⟫ = α}` when `u ≠ 0`
( ↔ ). -/
theorem infDist_directrixHyperplane {n : ℕ} (P : EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (α : ℝ) :
    Metric.infDist P (directrixHyperplane u α) = |⟪u, P⟫ - α| / ‖u‖ := by
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm
  let Q : EuclideanSpace ℝ (Fin n) := P - ((⟪u, P⟫ - α) / ‖u‖ ^ 2) • u
  have hQ : Q ∈ directrixHyperplane u α := by
    simp only [Q, mem_directrixHyperplane, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2]
    ring
  have hdistQ : dist P Q = |⟪u, P⟫ - α| / ‖u‖ := by
    rw [dist_eq_norm, show P - Q = ((⟪u, P⟫ - α) / ‖u‖ ^ 2) • u by simp [Q],
      norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖u‖)]
    field_simp [hnorm]
  refine le_antisymm (hdistQ ▸ Metric.infDist_le_dist_of_mem hQ) ?_
  rw [Metric.le_infDist ⟨Q, hQ⟩]; intro R hR; rw [mem_directrixHyperplane] at hR
  have hcs : |⟪u, P⟫ - α| ≤ ‖u‖ * dist P R := by
    rw [← hR, ← inner_sub_right, dist_eq_norm]; exact abs_real_inner_le_norm u (P - R)
  exact (div_le_iff₀ hnorm_pos).mpr (by linarith)

/-- Equivalence between  and  when `u ≠ 0`. -/
theorem mem_focusQuadricSet_iff_infDist {n : ℕ} {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hu : u ≠ 0) :
    P ∈ focusQuadricSet F u α ↔
      ‖P - F‖ = ‖u‖ * Metric.infDist P (directrixHyperplane u α) := by
  rw [mem_focusQuadricSet, infDist_directrixHyperplane P hu α,
    mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hu)]

/-- When `u = 0`, `focusQuadricSet F 0 α` is the sphere of radius `|α|` centered at `F`. -/
@[simp]
theorem focusQuadricSet_zero {n : ℕ} (F : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    focusQuadricSet F 0 α = Metric.sphere F |α| := by
  ext P
  simp [mem_focusQuadricSet]

/-! ### Unit directions, orthonormal extensions, and semilatus rectum slice -/

private theorem inner_add_smul_sub_const {n : ℕ} {F u v : EuclideanSpace ℝ (Fin n)}
    (α t : ℝ) :
    ⟪u, F + t • v⟫ - α = (⟪u, F⟫ - α) + t * ⟪u, v⟫ := by
  rw [inner_add_right, real_inner_smul_right]
  ring

private theorem norm_add_smul_sub {n : ℕ} (F v : EuclideanSpace ℝ (Fin n))
    (hv : ‖v‖ = 1) (t : ℝ) :
    ‖(F + t • v) - F‖ = |t| := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hv, mul_one]

private theorem inner_smul_unit {n : ℕ} {u uTilde : EuclideanSpace ℝ (Fin n)}
    (hu : u = ‖u‖ • uTilde) (huT : ‖uTilde‖ = 1) :
    ⟪u, uTilde⟫ = ‖u‖ := by
  conv_lhs => rw [hu]
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, huT, one_pow, mul_one]

private theorem exists_unit_smul_of_norm_pos {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : 0 < ‖u‖) :
    ∃ uTilde : EuclideanSpace ℝ (Fin n), ‖uTilde‖ = 1 ∧ u = ‖u‖ • uTilde := by
  have hne : ‖u‖ ≠ 0 := ne_of_gt hu
  refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ hne]
  · rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- When `1 ≤ n`, any vector `u ∈ ℝ^n` can be written as `‖u‖ • uTilde` for a unit vector
`uTilde`. -/
theorem exists_unit_smul {n : ℕ} (hn : 1 ≤ n) (u : EuclideanSpace ℝ (Fin n)) :
    ∃ uTilde : EuclideanSpace ℝ (Fin n), ‖uTilde‖ = 1 ∧ u = ‖u‖ • uTilde := by
  by_cases hu : u = 0
  · refine ⟨EuclideanSpace.single ⟨0, hn⟩ 1, ?_, ?_⟩ <;> simp [hu]
  · exact exists_unit_smul_of_norm_pos (norm_pos_iff.mpr hu)

/-- Any unit vector `uTilde` in `ℝ^n` (`1 ≤ n`) extends to an orthonormal basis with `uTilde` at
index `⟨0, hn⟩`. -/
theorem exists_orthonormalBasis_first {n : ℕ} (hn : 1 ≤ n) {uTilde : EuclideanSpace ℝ (Fin n)}
    (huT : ‖uTilde‖ = 1) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), b ⟨0, hn⟩ = uTilde := by
  let i₀ : Fin n := ⟨0, hn⟩
  let s : Set (Fin n) := {i₀}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun _ ↦ uTilde
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : i = j := by
      simp only [s, Set.mem_singleton_iff] at hi hj
      exact hi.trans hj.symm
    have hsub : (⟨i, hi⟩ : s) = ⟨j, hj⟩ := Subtype.ext hij
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsub h)]
    simp [v, huT]
  obtain ⟨b, hb⟩ :=
    hv.exists_orthonormalBasis_extension_of_card_eq
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  exact ⟨b, hb i₀ (Set.mem_singleton i₀)⟩

/-- When `2 ≤ n`, any unit vector `uTilde` has an orthogonal unit vector `v`. -/
theorem exists_unit_orthogonal {n : ℕ} (hn : 2 ≤ n) {uTilde : EuclideanSpace ℝ (Fin n)}
    (huT : ‖uTilde‖ = 1) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ ⟪uTilde, v⟫ = 0 := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_first (by omega : 1 ≤ n) huT
  refine ⟨b ⟨1, hn⟩, b.orthonormal.1 ⟨1, hn⟩, ?_⟩
  rw [← hb]
  exact b.orthonormal.2 (by simp [Fin.ext_iff])

/-- Slice of `focusQuadricSet F u α` by the affine hyperplane through `F` orthogonal to `ũ`. -/
theorem semilatus_slice_eq {n : ℕ} (F u uTilde : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hu : u = ‖u‖ • uTilde) :
    {P ∈ focusQuadricSet F u α | ⟪uTilde, P - F⟫ = 0} =
      {P | ⟪uTilde, P - F⟫ = 0 ∧ ‖P - F‖ = |⟪u, F⟫ - α|} := by
  ext P
  simp only [mem_focusQuadricSet, Set.mem_ofPred_eq]
  have h_imp : ⟪uTilde, P - F⟫ = 0 → ⟪u, P⟫ = ⟪u, F⟫ := fun h0 ↦ by
    have hsub : ⟪u, P - F⟫ = 0 := by conv_lhs => rw [hu]; rw [real_inner_smul_left, h0, mul_zero]
    rwa [inner_sub_right, sub_eq_zero] at hsub
  constructor
  · rintro ⟨hQ, h0⟩; exact ⟨h0, by rwa [h_imp h0] at hQ⟩
  · rintro ⟨h0, hnorm⟩; exact ⟨by rwa [h_imp h0], h0⟩

/-! ### Standard quadratic equations (–) and Table 1 -/

/-- Squared defining equation  for a focus quadric. -/
theorem mem_focusQuadricSet_iff_sq {n : ℕ} {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    P ∈ focusQuadricSet F u α ↔
      ‖P - F‖ ^ 2 - ⟪u, P - F⟫ ^ 2 - 2 * (⟪u, F⟫ - α) * ⟪u, P - F⟫ -
          (⟪u, F⟫ - α) ^ 2 = 0 := by
  rw [mem_focusQuadricSet, ← sq_eq_sq₀ (norm_nonneg (P - F)) (abs_nonneg _), sq_abs]
  have hid : ⟪u, P⟫ - α = ⟪u, P - F⟫ + (⟪u, F⟫ - α) := by rw [inner_sub_right]; ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Orthogonal-decomposition equation  relative to `u = ‖u‖ • uTilde`. -/
theorem mem_focusQuadricSet_iff_perp {n : ℕ} {F u uTilde P : EuclideanSpace ℝ (Fin n)}
    {α : ℝ} (hu : u = ‖u‖ • uTilde) (huT : ‖uTilde‖ = 1) :
    P ∈ focusQuadricSet F u α ↔
      (1 - ‖u‖ ^ 2) * ⟪uTilde, P - F⟫ ^ 2 +
          ‖(P - F) - ⟪uTilde, P - F⟫ • uTilde‖ ^ 2 -
          2 * ‖u‖ * (⟪u, F⟫ - α) * ⟪uTilde, P - F⟫ - (⟪u, F⟫ - α) ^ 2 = 0 := by
  rw [mem_focusQuadricSet_iff_sq]
  have hperp :
      ‖(P - F) - ⟪uTilde, P - F⟫ • uTilde‖ ^ 2 = ‖P - F‖ ^ 2 - ⟪uTilde, P - F⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, huT, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm (P - F) uTilde]
    ring
  have hinner : ⟪u, P - F⟫ = ‖u‖ * ⟪uTilde, P - F⟫ := by
    conv_lhs => rw [hu]; rw [real_inner_smul_left]
  rw [hperp, hinner]; constructor <;> intro h <;> linarith

private theorem sign_mul_sqrt_abs_sq (r x : ℝ) :
    Real.sign r * (Real.sqrt |r| * x) ^ 2 = r * x ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (abs_nonneg r)]
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr]; ring
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr]; ring

/-- Centered equation  when `‖u‖ ≠ 1`. -/
theorem mem_focusQuadricSet_iff_centered_ne_one {n : ℕ}
    {F u uTilde P : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hu : u = ‖u‖ • uTilde) (huT : ‖uTilde‖ = 1) (he : ‖u‖ ≠ 1) :
    let e := ‖u‖
    let l := ⟪u, F⟫ - α
    let P'' := (P - F) - (e * l / (1 - e ^ 2)) • uTilde
    P ∈ focusQuadricSet F u α ↔
      ((1 - e ^ 2) * ⟪uTilde, P''⟫) ^ 2 +
          Real.sign (1 - e ^ 2) *
            (Real.sqrt |1 - e ^ 2| * ‖P'' - ⟪uTilde, P''⟫ • uTilde‖) ^ 2 -
          l ^ 2 = 0 := by
  intro e l P''
  have hne : 1 - e ^ 2 ≠ 0 := fun h0 ↦ he (by nlinarith [norm_nonneg u])
  have hP''_inner : ⟪uTilde, P''⟫ = ⟪uTilde, P - F⟫ - e * l / (1 - e ^ 2) := by
    simp only [P'', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, huT,
      one_pow, mul_one]
  have hP''_perp : P'' - ⟪uTilde, P''⟫ • uTilde = (P - F) - ⟪uTilde, P - F⟫ • uTilde := by
    rw [hP''_inner]; simp only [P'', sub_smul]; abel
  rw [mem_focusQuadricSet_iff_perp hu huT, hP''_perp, hP''_inner, sign_mul_sqrt_abs_sq]
  have hid :
      ((1 - e ^ 2) * (⟪uTilde, P - F⟫ - e * l / (1 - e ^ 2))) ^ 2 +
          (1 - e ^ 2) * ‖(P - F) - ⟪uTilde, P - F⟫ • uTilde‖ ^ 2 - l ^ 2 =
        (1 - e ^ 2) *
          ((1 - e ^ 2) * ⟪uTilde, P - F⟫ ^ 2 +
            ‖(P - F) - ⟪uTilde, P - F⟫ • uTilde‖ ^ 2 -
            2 * e * l * ⟪uTilde, P - F⟫ - l ^ 2) := by
    field_simp [hne]; ring
  rw [hid, mul_eq_zero, or_iff_right hne]

private theorem norm_sq_perp_eq_sum_coords {n : ℕ} (hn : 1 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖w - ⟪b ⟨0, hn⟩, w⟫ • b ⟨0, hn⟩‖ ^ 2 =
      ∑ i : Fin (n - 1), ⟪b ⟨i.1 + 1, by omega⟩, w⟫ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let wperp := w - ⟪b 0, w⟫ • b 0
  have hw0 : ⟪b 0, wperp⟫ = 0 := by
    simp [wperp, inner_sub_right, real_inner_smul_right, b.orthonormal.1 0]
  have hw_sq : ‖wperp‖ ^ 2 = ∑ k : Fin (m + 1), ⟪b k, wperp⟫ ^ 2 := by
    simpa [sq] using (b.sum_sq_norm_inner_right wperp).symm
  change ‖wperp‖ ^ 2 = ∑ i : Fin m, ⟪b i.succ, w⟫ ^ 2
  rw [hw_sq, Fin.sum_univ_succ, hw0, sq, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have horth : ⟪b i.succ, b 0⟫ = 0 := b.orthonormal.2 (Fin.succ_ne_zero i)
  simp [wperp, inner_sub_right, real_inner_smul_right, horth]

/-- Coordinate equation  in an orthonormal basis extending `ũ` when `‖u‖ ≠ 1`. -/
theorem mem_focusQuadricSet_iff_coords_ne_one {n : ℕ} (hn : 1 ≤ n)
    {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hu : u = ‖u‖ • b ⟨0, hn⟩) (he : ‖u‖ ≠ 1) :
    let e := ‖u‖
    let l := ⟪u, F⟫ - α
    let P'' := (P - F) - (e * l / (1 - e ^ 2)) • b ⟨0, hn⟩
    let z := ⟪b ⟨0, hn⟩, P''⟫
    let x : Fin (n - 1) → ℝ := fun i ↦ ⟪b ⟨i.1 + 1, by omega⟩, P''⟫
    P ∈ focusQuadricSet F u α ↔
      ((1 - e ^ 2) * z) ^ 2 +
          Real.sign (1 - e ^ 2) * ∑ i : Fin (n - 1), (Real.sqrt |1 - e ^ 2| * x i) ^ 2 -
          l ^ 2 = 0 := by
  intro e l P'' z x
  have hb0 : ‖b ⟨0, hn⟩‖ = 1 := b.orthonormal.1 ⟨0, hn⟩
  have hq := mem_focusQuadricSet_iff_centered_ne_one (F := F) (P := P) (α := α) hu hb0 he
  dsimp only at hq; rw [hq]
  have hmul :
      (Real.sqrt |1 - e ^ 2| * ‖P'' - ⟪b ⟨0, hn⟩, P''⟫ • b ⟨0, hn⟩‖) ^ 2 =
        ∑ i : Fin (n - 1), (Real.sqrt |1 - e ^ 2| * x i) ^ 2 := by
    rw [mul_pow, norm_sq_perp_eq_sum_coords hn b P'', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_pow (Real.sqrt |1 - e ^ 2|) (x i) 2).symm
  dsimp only [e, l, P'', z]; rw [hmul]

/-- Standard equation  for the paraboloid case `‖u‖ = 1` with `l ≠ 0`. -/
theorem mem_focusQuadricSet_iff_paraboloid {n : ℕ}
    {F u uTilde P : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hu : u = ‖u‖ • uTilde) (huT : ‖uTilde‖ = 1) (he : ‖u‖ = 1)
    (hl : ⟪u, F⟫ - α ≠ 0) :
    let l := ⟪u, F⟫ - α
    let P'' := Real.sign l • (P - F + (l / 2) • uTilde)
    P ∈ focusQuadricSet F u α ↔
      ‖P'' - ⟪uTilde, P''⟫ • uTilde‖ ^ 2 - 2 * |l| * ⟪uTilde, P''⟫ = 0 := by
  intro l P''
  have hs2 : Real.sign l ^ 2 = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero l hl with h | h <;> simp [h]
  have hsl : |l| * Real.sign l = l := by
    rcases lt_or_gt_of_ne hl with hlt | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  have hP''_inner : ⟪uTilde, P''⟫ = Real.sign l * (⟪uTilde, P - F⟫ + l / 2) := by
    simp only [P'', real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, huT,
      one_pow, mul_one]
  have hP''_perp :
      P'' - ⟪uTilde, P''⟫ • uTilde = Real.sign l • ((P - F) - ⟪uTilde, P - F⟫ • uTilde) := by
    rw [hP''_inner]; dsimp only [P'']; module
  have hnorm_perp :
      ‖P'' - ⟪uTilde, P''⟫ • uTilde‖ ^ 2 = ‖(P - F) - ⟪uTilde, P - F⟫ • uTilde‖ ^ 2 := by
    rw [hP''_perp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs2, one_mul]
  have hlin : 2 * |l| * ⟪uTilde, P''⟫ = 2 * l * ⟪uTilde, P - F⟫ + l ^ 2 := by
    rw [hP''_inner]
    calc
      2 * |l| * (Real.sign l * (⟪uTilde, P - F⟫ + l / 2))
          = 2 * (|l| * Real.sign l) * (⟪uTilde, P - F⟫ + l / 2) := by ring
      _ = 2 * l * (⟪uTilde, P - F⟫ + l / 2) := by rw [hsl]
      _ = 2 * l * ⟪uTilde, P - F⟫ + l ^ 2 := by ring
  rw [mem_focusQuadricSet_iff_perp hu huT, he, one_pow, sub_self, zero_mul, zero_add, hnorm_perp]
  change ‖(P - F) - ⟪uTilde, P - F⟫ • uTilde‖ ^ 2 - 2 * 1 * l * ⟪uTilde, P - F⟫ - l ^ 2 = 0 ↔ _
  rw [hlin]
  constructor <;> intro h <;> linarith

/-- Coordinate form of  in an orthonormal basis extending `ũ`. -/
theorem mem_focusQuadricSet_iff_coords_paraboloid {n : ℕ} (hn : 1 ≤ n)
    {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hu : u = ‖u‖ • b ⟨0, hn⟩) (he : ‖u‖ = 1) (hl : ⟪u, F⟫ - α ≠ 0) :
    let l := ⟪u, F⟫ - α
    let P'' := Real.sign l • (P - F + (l / 2) • b ⟨0, hn⟩)
    let z := ⟪b ⟨0, hn⟩, P''⟫
    let x : Fin (n - 1) → ℝ := fun i ↦ ⟪b ⟨i.1 + 1, by omega⟩, P''⟫
    P ∈ focusQuadricSet F u α ↔ -2 * |l| * z + ∑ i : Fin (n - 1), x i ^ 2 = 0 := by
  intro l P'' z x
  have hb0 : ‖b ⟨0, hn⟩‖ = 1 := b.orthonormal.1 ⟨0, hn⟩
  have hq := mem_focusQuadricSet_iff_paraboloid (F := F) (P := P) (α := α) hu hb0 he hl
  dsimp only at hq
  rw [hq, norm_sq_perp_eq_sum_coords hn b P'']
  constructor <;> intro h <;> linarith

private theorem sum_sqrt_mul_sq {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : Fin m → ℝ) :
    ∑ i : Fin m, (Real.sqrt c * x i) ^ 2 = c * ∑ i : Fin m, x i ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt hc]

private theorem sum_sq_div_sq {m : ℕ} {c b : ℝ} (hb : b ^ 2 = c) (x : Fin m → ℝ) :
    ∑ i : Fin m, x i ^ 2 / b ^ 2 = (∑ i : Fin m, x i ^ 2) / c := by
  rw [hb, ← Finset.sum_div]

/-- Table 1, Case 1: sphere or prolate spheroid (`e < 1`, `l ≠ 0`). -/
theorem table_case1_iff {n : ℕ} (hn : 1 ≤ n) {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hu : u = ‖u‖ • b ⟨0, hn⟩) (he : ‖u‖ < 1) (hl : ⟪u, F⟫ - α ≠ 0) :
    let e := ‖u‖
    let l := ⟪u, F⟫ - α
    let a := |l| / (1 - e ^ 2)
    let bSemi := |l| / Real.sqrt (1 - e ^ 2)
    let P'' := (P - F) - (e * l / (1 - e ^ 2)) • b ⟨0, hn⟩
    let z := ⟪b ⟨0, hn⟩, P''⟫
    let x : Fin (n - 1) → ℝ := fun i ↦ ⟪b ⟨i.1 + 1, by omega⟩, P''⟫
    P ∈ focusQuadricSet F u α ↔
      z ^ 2 / a ^ 2 + ∑ i : Fin (n - 1), x i ^ 2 / bSemi ^ 2 = 1 := by
  intro e l a bSemi P'' z x
  have h1e : 0 < 1 - e ^ 2 := by nlinarith [norm_nonneg u]
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  have h1e_ne : 1 - e ^ 2 ≠ 0 := ne_of_gt h1e
  have hq := mem_focusQuadricSet_iff_coords_ne_one hn (F := F) (P := P) (α := α) b hu (ne_of_lt he)
  dsimp only at hq
  rw [hq, Real.sign_of_pos h1e, one_mul, abs_of_pos h1e, sum_sqrt_mul_sq h1e.le]
  have ha2 : a ^ 2 = l ^ 2 / (1 - e ^ 2) ^ 2 := by simp only [a, div_pow, sq_abs]
  have hb2 : bSemi ^ 2 = l ^ 2 / (1 - e ^ 2) := by
    simp only [bSemi, div_pow, sq_abs, Real.sq_sqrt h1e.le]
  rw [ha2, sum_sq_div_sq hb2, sub_eq_zero, ← div_eq_one_iff_eq hl2]
  rw [show (((1 - e ^ 2) * z) ^ 2 + (1 - e ^ 2) * ∑ i : Fin (n - 1), x i ^ 2) / l ^ 2 =
      z ^ 2 / (l ^ 2 / (1 - e ^ 2) ^ 2) +
        (∑ i : Fin (n - 1), x i ^ 2) / (l ^ 2 / (1 - e ^ 2)) by field_simp [hl2, h1e_ne]]

/-- Table 1, Case 2: hyperboloid of revolution (`e > 1`, `l ≠ 0`). -/
theorem table_case2_iff {n : ℕ} (hn : 1 ≤ n) {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hu : u = ‖u‖ • b ⟨0, hn⟩) (he : 1 < ‖u‖) (hl : ⟪u, F⟫ - α ≠ 0) :
    let e := ‖u‖
    let l := ⟪u, F⟫ - α
    let a := |l| / (e ^ 2 - 1)
    let bSemi := |l| / Real.sqrt (e ^ 2 - 1)
    let P'' := (P - F) - (e * l / (1 - e ^ 2)) • b ⟨0, hn⟩
    let z := ⟪b ⟨0, hn⟩, P''⟫
    let x : Fin (n - 1) → ℝ := fun i ↦ ⟪b ⟨i.1 + 1, by omega⟩, P''⟫
    P ∈ focusQuadricSet F u α ↔
      z ^ 2 / a ^ 2 - ∑ i : Fin (n - 1), x i ^ 2 / bSemi ^ 2 = 1 := by
  intro e l a bSemi P'' z x
  have he1 : 0 < e ^ 2 - 1 := by nlinarith
  have h1e_neg : 1 - e ^ 2 < 0 := by linarith
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  have he1_ne : e ^ 2 - 1 ≠ 0 := ne_of_gt he1
  have hq := mem_focusQuadricSet_iff_coords_ne_one hn (F := F) (P := P) (α := α) b hu (ne_of_gt he)
  dsimp only at hq
  rw [hq, Real.sign_of_neg h1e_neg, abs_of_neg h1e_neg, show -(1 - e ^ 2) = e ^ 2 - 1 by ring,
    sum_sqrt_mul_sq he1.le]
  have ha2 : a ^ 2 = l ^ 2 / (e ^ 2 - 1) ^ 2 := by simp only [a, div_pow, sq_abs]
  have hb2 : bSemi ^ 2 = l ^ 2 / (e ^ 2 - 1) := by
    simp only [bSemi, div_pow, sq_abs, Real.sq_sqrt he1.le]
  rw [ha2, sum_sq_div_sq hb2]
  have hsq : ((1 - e ^ 2) * z) ^ 2 = ((e ^ 2 - 1) * z) ^ 2 := by ring
  rw [hsq, show ((e ^ 2 - 1) * z) ^ 2 + (-1) * ((e ^ 2 - 1) * ∑ i : Fin (n - 1), x i ^ 2) -
      l ^ 2 = (((e ^ 2 - 1) * z) ^ 2 - (e ^ 2 - 1) * ∑ i : Fin (n - 1), x i ^ 2) - l ^ 2 by ring,
    sub_eq_zero, ← div_eq_one_iff_eq hl2]
  rw [show (((e ^ 2 - 1) * z) ^ 2 - (e ^ 2 - 1) * ∑ i : Fin (n - 1), x i ^ 2) / l ^ 2 =
      z ^ 2 / (l ^ 2 / (e ^ 2 - 1) ^ 2) -
        (∑ i : Fin (n - 1), x i ^ 2) / (l ^ 2 / (e ^ 2 - 1)) by field_simp [hl2, he1_ne]]

/-- Table 1, Case 3: cone of revolution (`e > 1`, `l = 0`). -/
theorem table_case3_iff {n : ℕ} (hn : 1 ≤ n) {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hu : u = ‖u‖ • b ⟨0, hn⟩) (he : 1 < ‖u‖) (hl : ⟪u, F⟫ - α = 0) :
    let e := ‖u‖
    let a := Real.sqrt (e ^ 2 - 1)
    let z := ⟪b ⟨0, hn⟩, P - F⟫
    let x : Fin (n - 1) → ℝ := fun i ↦ ⟪b ⟨i.1 + 1, by omega⟩, P - F⟫
    P ∈ focusQuadricSet F u α ↔ z ^ 2 = ∑ i : Fin (n - 1), x i ^ 2 / a ^ 2 := by
  intro e a z x
  have he1 : 0 < e ^ 2 - 1 := by nlinarith
  have h1e_neg : 1 - e ^ 2 < 0 := by linarith
  have he1_ne : e ^ 2 - 1 ≠ 0 := ne_of_gt he1
  have hq := mem_focusQuadricSet_iff_coords_ne_one hn (F := F) (P := P) (α := α) b hu (ne_of_gt he)
  dsimp only at hq
  have hP'' : (P - F) - (‖u‖ * (⟪u, F⟫ - α) / (1 - ‖u‖ ^ 2)) • b ⟨0, hn⟩ = P - F := by simp [hl]
  rw [hq, hP'', hl]
  change ((1 - e ^ 2) * z) ^ 2 + Real.sign (1 - e ^ 2) *
      ∑ i : Fin (n - 1), (Real.sqrt |1 - e ^ 2| * x i) ^ 2 - 0 ^ 2 = 0 ↔ _
  rw [Real.sign_of_neg h1e_neg, abs_of_neg h1e_neg, show -(1 - e ^ 2) = e ^ 2 - 1 by ring,
    sum_sqrt_mul_sq he1.le, sum_sq_div_sq (Real.sq_sqrt he1.le)]
  have hsq : ((1 - e ^ 2) * z) ^ 2 = (e ^ 2 - 1) ^ 2 * z ^ 2 := by ring
  rw [hsq, eq_div_iff he1_ne]
  exact ⟨fun h ↦ mul_left_cancel₀ he1_ne (by linarith),
    fun h ↦ by linear_combination (e ^ 2 - 1) * h⟩

/-- Table 1, Case 4: paraboloid of revolution (`e = 1`, `l ≠ 0`). -/
theorem table_case4_iff {n : ℕ} (hn : 1 ≤ n) {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hu : u = ‖u‖ • b ⟨0, hn⟩) (he : ‖u‖ = 1) (hl : ⟪u, F⟫ - α ≠ 0) :
    let l := ⟪u, F⟫ - α
    let a := Real.sqrt |l|
    let P'' := Real.sign l • (P - F + (l / 2) • b ⟨0, hn⟩)
    let z := ⟪b ⟨0, hn⟩, P''⟫
    let x : Fin (n - 1) → ℝ := fun i ↦ ⟪b ⟨i.1 + 1, by omega⟩, P''⟫
    P ∈ focusQuadricSet F u α ↔ 2 * z = ∑ i : Fin (n - 1), x i ^ 2 / a ^ 2 := by
  intro l a P'' z x
  have hl_abs_ne : |l| ≠ 0 := abs_ne_zero.mpr hl
  have hq := mem_focusQuadricSet_iff_coords_paraboloid hn (F := F) (P := P) (α := α) b hu he hl
  dsimp only at hq
  rw [hq, sum_sq_div_sq (Real.sq_sqrt (abs_nonneg l)), eq_div_iff hl_abs_ne]
  constructor <;> intro h <;> linarith

/-! ### Collinearity, non-collinearity, and five-class classification -/

/-- When `‖u‖ ≤ 1` and `l = ⟪u, F⟫ - α = 0`, `focusQuadricSet F u α` is collinear. -/
theorem collinear_of_eccentricity_le_one_of_semilatus_zero {n : ℕ}
    {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ} (hu : ‖u‖ ≤ 1) (hl : ⟪u, F⟫ - α = 0) :
    Collinear ℝ (focusQuadricSet F u α) := by
  rcases lt_or_eq_of_le hu with hlt | heq
  · have hsub : focusQuadricSet F u α ⊆ {F} := by
      intro P hP
      rw [mem_focusQuadricSet_iff_sq, hl] at hP
      have hsq : ‖P - F‖ ^ 2 = ⟪u, P - F⟫ ^ 2 := by linarith
      have hcs : ⟪u, P - F⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖P - F‖ ^ 2 := by
        have h := abs_real_inner_le_norm u (P - F)
        nlinarith [abs_nonneg ⟪u, P - F⟫, sq_abs ⟪u, P - F⟫]
      have h1u : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      have hPF0 : ‖P - F‖ = 0 := by
        by_contra hne
        have hpos : 0 < (1 - ‖u‖ ^ 2) * ‖P - F‖ ^ 2 :=
          mul_pos h1u (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)))
        linarith
      rw [Set.mem_singleton_iff, ← sub_eq_zero]; exact norm_eq_zero.mp hPF0
    exact (collinear_singleton ℝ F).subset hsub
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨F, u, fun P hP ↦ ?_⟩
    rw [mem_focusQuadricSet_iff_sq, hl] at hP
    have hsq : ‖P - F‖ ^ 2 = ⟪u, P - F⟫ ^ 2 := by linarith
    have hw : ‖(P - F) - ⟪u, P - F⟫ • u‖ ^ 2 = 0 := by
      have hcomm : ⟪P - F, u⟫ = ⟪u, P - F⟫ := real_inner_comm _ _
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, heq, mul_one, sq_abs,
        real_inner_smul_right, hcomm]
      linarith
    have h0 : (P - F) - ⟪u, P - F⟫ • u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw)
    refine ⟨⟪u, P - F⟫, ?_⟩
    rw [vadd_eq_add, ← sub_eq_zero.mp h0]; abel

private theorem not_collinear_of_three_mem {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {P₁ P₂ P₃ uTilde v : EuclideanSpace ℝ (Fin n)}
    (h1 : P₁ ∈ S) (h2 : P₂ ∈ S) (h3 : P₃ ∈ S)
    (hdet :
      ⟪uTilde, P₂ - P₁⟫ * ⟪v, P₃ - P₁⟫ - ⟪v, P₂ - P₁⟫ * ⟪uTilde, P₃ - P₁⟫ ≠ 0) :
    ¬ Collinear ℝ S := by
  intro hcol
  rw [collinear_iff_of_mem h1] at hcol
  rcases hcol with ⟨w, hw⟩
  rcases hw P₂ h2 with ⟨r₂, hr₂⟩
  rcases hw P₃ h3 with ⟨r₃, hr₃⟩
  have h2' : P₂ - P₁ = r₂ • w := by rw [hr₂, vadd_eq_add, add_sub_cancel_right]
  have h3' : P₃ - P₁ = r₃ • w := by rw [hr₃, vadd_eq_add, add_sub_cancel_right]
  apply hdet
  rw [h2', h3', real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right]
  ring

/-- Non-collinearity of `focusQuadricSet F u α` whenever `2 ≤ n` and `⟪u, F⟫ - α ≠ 0`. -/
theorem not_collinear_focusQuadricSet_of_pos {n : ℕ} (hn : 2 ≤ n)
    {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ} (hl : ⟪u, F⟫ - α ≠ 0) :
    ¬ Collinear ℝ (focusQuadricSet F u α) := by
  obtain ⟨uTilde, huT, hu⟩ := exists_unit_smul (by omega : 1 ≤ n) u
  obtain ⟨v, hv, huv⟩ := exists_unit_orthogonal hn huT
  let l := ⟪u, F⟫ - α
  let e := ‖u‖
  have he1_pos : 0 < e + 1 := by linarith [norm_nonneg u]
  let P₁ : EuclideanSpace ℝ (Fin n) := F + (-|l|) • v
  let P₂ : EuclideanSpace ℝ (Fin n) := F + |l| • v
  let P₃ : EuclideanSpace ℝ (Fin n) := F + (-l / (e + 1)) • uTilde
  have huv_u : ⟪u, v⟫ = 0 := by rw [hu, real_inner_smul_left, huv, mul_zero]
  have huu : ⟪u, uTilde⟫ = e := inner_smul_unit hu huT
  have h1 : P₁ ∈ focusQuadricSet F u α := by
    rw [mem_focusQuadricSet, norm_add_smul_sub F v hv, abs_neg, abs_abs,
      inner_add_smul_sub_const, huv_u, mul_zero, add_zero]
  have h2 : P₂ ∈ focusQuadricSet F u α := by
    rw [mem_focusQuadricSet, norm_add_smul_sub F v hv, abs_abs,
      inner_add_smul_sub_const, huv_u, mul_zero, add_zero]
  have h3 : P₃ ∈ focusQuadricSet F u α := by
    rw [mem_focusQuadricSet, norm_add_smul_sub F uTilde huT, inner_add_smul_sub_const, huu]
    have hin : (l : ℝ) + -l / (e + 1) * e = l / (e + 1) := by
      field_simp [ne_of_gt he1_pos]; ring
    rw [hin, neg_div, abs_neg]
  refine not_collinear_of_three_mem (uTilde := uTilde) (v := v) h1 h2 h3 ?_
  have h21 : P₂ - P₁ = (2 * |l|) • v := by dsimp only [P₁, P₂]; module
  have h31 : P₃ - P₁ = (-l / (e + 1)) • uTilde + |l| • v := by dsimp only [P₁, P₃]; module
  have hvu : ⟪v, uTilde⟫ = 0 := by rw [real_inner_comm, huv]
  rw [h21, h31]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    huT, hv, huv, hvu, one_pow, mul_one, mul_zero, add_zero, zero_mul, zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hl))
    (div_ne_zero (neg_ne_zero.mpr hl) (ne_of_gt he1_pos)))

/-- Non-collinearity of the cone of revolution (`2 ≤ n`, `1 < ‖u‖`, `⟪u, F⟫ - α = 0`). -/
theorem not_collinear_focusQuadricSet_cone {n : ℕ} (hn : 2 ≤ n)
    {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ} (he : 1 < ‖u‖) (hl : ⟪u, F⟫ - α = 0) :
    ¬ Collinear ℝ (focusQuadricSet F u α) := by
  obtain ⟨uTilde, huT, hu⟩ := exists_unit_smul (by omega : 1 ≤ n) u
  obtain ⟨v, hv, huv⟩ := exists_unit_orthogonal hn huT
  let e := ‖u‖
  have he1_pos : 0 < e ^ 2 - 1 := by nlinarith
  let a := Real.sqrt (e ^ 2 - 1)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr he1_pos
  have ha2 : a ^ 2 = e ^ 2 - 1 := Real.sq_sqrt he1_pos.le
  let P₁ : EuclideanSpace ℝ (Fin n) := F
  let P₂ : EuclideanSpace ℝ (Fin n) := F + (uTilde + a • v)
  let P₃ : EuclideanSpace ℝ (Fin n) := F + (uTilde - a • v)
  have huv_u : ⟪u, v⟫ = 0 := by rw [hu, real_inner_smul_left, huv, mul_zero]
  have hvu : ⟪v, uTilde⟫ = 0 := by rw [real_inner_comm, huv]
  have huu : ⟪u, uTilde⟫ = e := inner_smul_unit hu huT
  have h1 : P₁ ∈ focusQuadricSet F u α := by
    rw [mem_focusQuadricSet, sub_self, norm_zero, hl, abs_zero]
  have h2 : P₂ ∈ focusQuadricSet F u α := by
    rw [mem_focusQuadricSet_iff_sq, hl, add_sub_cancel_left]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos, hv, mul_one,
      real_inner_smul_right, huv, mul_zero, huT, inner_add_right, real_inner_smul_right,
      huv_u, mul_zero, add_zero, huu]
    linarith
  have h3 : P₃ ∈ focusQuadricSet F u α := by
    rw [mem_focusQuadricSet_iff_sq, hl, add_sub_cancel_left]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos, hv, mul_one,
      real_inner_smul_right, huv, mul_zero, huT, inner_sub_right, real_inner_smul_right,
      huv_u, mul_zero, sub_zero, huu]
    linarith
  refine not_collinear_of_three_mem (uTilde := uTilde) (v := v) h1 h2 h3 ?_
  rw [show P₂ - P₁ = uTilde + a • v from add_sub_cancel_left _ _,
    show P₃ - P₁ = uTilde - a • v from add_sub_cancel_left _ _]
  simp_rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    huT, hv, huv, hvu]
  have hne : -2 * a ≠ 0 := by linarith
  rwa [show (1 ^ 2 + a * 0) * (0 - a * 1 ^ 2) - (0 + a * 1 ^ 2) * (1 ^ 2 - a * 0) = -2 * a by ring]

/-- Characterization of non-collinearity of `focusQuadricSet F u α` for `2 ≤ n`. -/
theorem not_collinear_focusQuadricSet_iff {n : ℕ} (hn : 2 ≤ n)
    {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    ¬ Collinear ℝ (focusQuadricSet F u α) ↔ ⟪u, F⟫ - α ≠ 0 ∨ 1 < ‖u‖ := by
  constructor
  · intro hnc
    by_contra hcon; push Not at hcon
    exact hnc (collinear_of_eccentricity_le_one_of_semilatus_zero hcon.2 hcon.1)
  · rintro (hl | he)
    · exact not_collinear_focusQuadricSet_of_pos hn hl
    · by_cases hl : ⟪u, F⟫ - α = 0
      · exact not_collinear_focusQuadricSet_cone hn he hl
      · exact not_collinear_focusQuadricSet_of_pos hn hl

/-- Any non-collinear subset of `EuclideanSpace ℝ (Fin n)` forces `2 ≤ n`. -/
theorem two_le_of_not_collinear {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hnc : ¬ Collinear ℝ S) : 2 ≤ n := by
  by_contra hlt
  have hn : n ≤ 1 := by omega
  apply hnc
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    exact ⟨0, 0, fun P _ ↦ ⟨0, by ext i; exact Fin.elim0 i⟩⟩
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨0, EuclideanSpace.single 0 1, fun P _ ↦ ⟨P 0, ?_⟩⟩
    ext i; have hi : i = 0 := Fin.eq_zero i; subst hi; simp

/-- Induction principle for `FocusQuadric n` exposing `FocusQuadric.mk F u α hnc`. -/
theorem FocusQuadric.ind {n : ℕ} {motive : FocusQuadric n → Prop}
    (h : ∀ F u α (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)),
      motive (FocusQuadric.mk F u α hnc))
    (Q : FocusQuadric n) : motive Q :=
  Quotient.inductionOn Q fun p ↦ h p.focus p.vec p.offset p.not_collinear

theorem FocusQuadric.two_le_dim {n : ℕ} (Q : FocusQuadric n) : 2 ≤ n :=
  two_le_of_not_collinear Q.not_collinear

theorem FocusQuadric.pointSet_nonempty {n : ℕ} (Q : FocusQuadric n) :
    Q.pointSet.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  exact Q.not_collinear (h ▸ collinear_empty ℝ _)

/-- When `Q.eccentricity ≤ 1`, non-collinearity forces `0 < Q.semilatusRectum`. -/
theorem FocusQuadric.semilatusRectum_pos_of_eccentricity_le_one {n : ℕ} (Q : FocusQuadric n)
    (he : Q.eccentricity ≤ 1) : 0 < Q.semilatusRectum := by
  refine lt_of_le_of_ne Q.semilatusRectum_nonneg ?_
  intro h0
  induction Q using FocusQuadric.ind with
  | h F u α hnc =>
    simp only [FocusQuadric.eccentricity_mk, FocusQuadric.semilatusRectum_mk] at he h0
    exact hnc (collinear_of_eccentricity_le_one_of_semilatus_zero he (abs_eq_zero.mp h0.symm))

theorem FocusQuadric.semilatusRectum_eq_zero_iff_isConeOfRevolution {n : ℕ}
    (Q : FocusQuadric n) :
    Q.semilatusRectum = 0 ↔ Q.IsConeOfRevolution := by
  rw [FocusQuadric.isConeOfRevolution_iff]
  refine ⟨fun h0 ↦ ⟨?_, h0⟩, fun h ↦ h.2⟩
  by_contra hle; push Not at hle
  exact (ne_of_gt (Q.semilatusRectum_pos_of_eccentricity_le_one hle)) h0

/-- Exhaustive five-class disjunction for any `Q : FocusQuadric n`. -/
theorem focusQuadric_cases {n : ℕ} (Q : FocusQuadric n) :
    Q.IsSphere ∨ Q.IsProlateSpheroid ∨ Q.IsHyperboloidOfRevolution ∨
      Q.IsConeOfRevolution ∨ Q.IsParaboloidOfRevolution := by
  rcases lt_trichotomy Q.eccentricity 1 with he_lt | he_eq | he_gt
  · have hl := Q.semilatusRectum_pos_of_eccentricity_le_one he_lt.le
    rcases lt_or_eq_of_le Q.eccentricity_nonneg with he_pos | he_zero
    · exact Or.inr (Or.inl ⟨he_pos, he_lt, hl⟩)
    · exact Or.inl ⟨he_zero.symm, hl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨he_eq,
      Q.semilatusRectum_pos_of_eccentricity_le_one he_eq.le⟩)))
  · rcases lt_or_eq_of_le Q.semilatusRectum_nonneg with hl_pos | hl_zero
    · exact Or.inr (Or.inr (Or.inl ⟨he_gt, hl_pos⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨he_gt, hl_zero.symm⟩)))

theorem FocusQuadric.isSphere_not_isProlateSpheroid {n : ℕ} {Q : FocusQuadric n} :
    Q.IsSphere → ¬ Q.IsProlateSpheroid := fun h1 h2 ↦ by linarith [h1.1, h2.1]

theorem FocusQuadric.isSphere_not_isHyperboloidOfRevolution {n : ℕ} {Q : FocusQuadric n} :
    Q.IsSphere → ¬ Q.IsHyperboloidOfRevolution := fun h1 h2 ↦ by linarith [h1.1, h2.1]

theorem FocusQuadric.isSphere_not_isConeOfRevolution {n : ℕ} {Q : FocusQuadric n} :
    Q.IsSphere → ¬ Q.IsConeOfRevolution := fun h1 h2 ↦ by linarith [h1.1, h2.1]

theorem FocusQuadric.isSphere_not_isParaboloidOfRevolution {n : ℕ} {Q : FocusQuadric n} :
    Q.IsSphere → ¬ Q.IsParaboloidOfRevolution := fun h1 h2 ↦ by linarith [h1.1, h2.1]

theorem FocusQuadric.isProlateSpheroid_not_isHyperboloidOfRevolution {n : ℕ}
    {Q : FocusQuadric n} : Q.IsProlateSpheroid → ¬ Q.IsHyperboloidOfRevolution :=
  fun h1 h2 ↦ by linarith [h1.2.1, h2.1]

theorem FocusQuadric.isProlateSpheroid_not_isConeOfRevolution {n : ℕ} {Q : FocusQuadric n} :
    Q.IsProlateSpheroid → ¬ Q.IsConeOfRevolution := fun h1 h2 ↦ by linarith [h1.2.1, h2.1]

theorem FocusQuadric.isProlateSpheroid_not_isParaboloidOfRevolution {n : ℕ}
    {Q : FocusQuadric n} : Q.IsProlateSpheroid → ¬ Q.IsParaboloidOfRevolution :=
  fun h1 h2 ↦ by linarith [h1.2.1, h2.1]

theorem FocusQuadric.isHyperboloidOfRevolution_not_isConeOfRevolution {n : ℕ}
    {Q : FocusQuadric n} : Q.IsHyperboloidOfRevolution → ¬ Q.IsConeOfRevolution :=
  fun h1 h2 ↦ by linarith [h1.2, h2.2]

theorem FocusQuadric.isHyperboloidOfRevolution_not_isParaboloidOfRevolution {n : ℕ}
    {Q : FocusQuadric n} : Q.IsHyperboloidOfRevolution → ¬ Q.IsParaboloidOfRevolution :=
  fun h1 h2 ↦ by linarith [h1.1, h2.1]

theorem FocusQuadric.isConeOfRevolution_not_isParaboloidOfRevolution {n : ℕ}
    {Q : FocusQuadric n} : Q.IsConeOfRevolution → ¬ Q.IsParaboloidOfRevolution :=
  fun h1 h2 ↦ by linarith [h1.1, h2.1]

/-- Exhaustive and mutually exclusive classification of `FocusQuadric n` into the five geometric
classes of Table 1. -/
theorem focusQuadric_classification {n : ℕ} (Q : FocusQuadric n) :
    (Q.IsSphere ∧ ¬ Q.IsProlateSpheroid ∧ ¬ Q.IsHyperboloidOfRevolution ∧
        ¬ Q.IsConeOfRevolution ∧ ¬ Q.IsParaboloidOfRevolution) ∨
      (¬ Q.IsSphere ∧ Q.IsProlateSpheroid ∧ ¬ Q.IsHyperboloidOfRevolution ∧
        ¬ Q.IsConeOfRevolution ∧ ¬ Q.IsParaboloidOfRevolution) ∨
      (¬ Q.IsSphere ∧ ¬ Q.IsProlateSpheroid ∧ Q.IsHyperboloidOfRevolution ∧
        ¬ Q.IsConeOfRevolution ∧ ¬ Q.IsParaboloidOfRevolution) ∨
      (¬ Q.IsSphere ∧ ¬ Q.IsProlateSpheroid ∧ ¬ Q.IsHyperboloidOfRevolution ∧
        Q.IsConeOfRevolution ∧ ¬ Q.IsParaboloidOfRevolution) ∨
      (¬ Q.IsSphere ∧ ¬ Q.IsProlateSpheroid ∧ ¬ Q.IsHyperboloidOfRevolution ∧
        ¬ Q.IsConeOfRevolution ∧ Q.IsParaboloidOfRevolution) := by
  rcases focusQuadric_cases Q with h | h | h | h | h <;>
    simp only [FocusQuadric.isSphere_iff, FocusQuadric.isProlateSpheroid_iff,
      FocusQuadric.isHyperboloidOfRevolution_iff, FocusQuadric.isConeOfRevolution_iff,
      FocusQuadric.isParaboloidOfRevolution_iff] at h ⊢
  · exact Or.inl ⟨h, by rintro ⟨h0, _⟩; linarith, by rintro ⟨h0, _⟩; linarith,
      by rintro ⟨h0, _⟩; linarith, by rintro ⟨h0, _⟩; linarith⟩
  · exact Or.inr (Or.inl ⟨by rintro ⟨h0, _⟩; linarith, h, by rintro ⟨h0, _⟩; linarith,
      by rintro ⟨h0, _⟩; linarith, by rintro ⟨h0, _⟩; linarith⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by rintro ⟨h0, _⟩; linarith,
      by rintro ⟨_, h0, _⟩; linarith, h, by rintro ⟨_, h0⟩; linarith,
      by rintro ⟨h0, _⟩; linarith⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rintro ⟨h0, _⟩; linarith,
      by rintro ⟨_, h0, _⟩; linarith, by rintro ⟨_, h0⟩; linarith, h,
      by rintro ⟨h0, _⟩; linarith⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by rintro ⟨h0, _⟩; linarith,
      by rintro ⟨_, h0, _⟩; linarith, by rintro ⟨h0, _⟩; linarith,
      by rintro ⟨h0, _⟩; linarith, h⟩)))

/-! ### Focus membership, sheet structure, and hyperboloid sheet distance -/

theorem focus_mem_focusQuadricSet_iff {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    F ∈ focusQuadricSet F u α ↔ ⟪u, F⟫ - α = 0 := by
  rw [mem_focusQuadricSet, sub_self, norm_zero, eq_comm, abs_eq_zero]

theorem FocusQuadric.focus_mem_pointSet_iff {n : ℕ} (Q : FocusQuadric n) :
    Q.focus ∈ Q.pointSet ↔ Q.semilatusRectum = 0 := by
  induction Q using FocusQuadric.ind with
  | h F u α hnc =>
    simp only [FocusQuadric.focus_mk, FocusQuadric.pointSet_mk, FocusQuadric.semilatusRectum_mk,
      focus_mem_focusQuadricSet_iff, abs_eq_zero]

theorem FocusQuadric.focus_mem_pointSet_iff_isConeOfRevolution {n : ℕ} (Q : FocusQuadric n) :
    Q.focus ∈ Q.pointSet ↔ Q.IsConeOfRevolution :=
  Q.focus_mem_pointSet_iff.trans Q.semilatusRectum_eq_zero_iff_isConeOfRevolution

theorem negSheet_eq_empty_of_le_one_of_pos {n : ℕ} {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hu : ‖u‖ ≤ 1) (hl : 0 < ⟪u, F⟫ - α) : negSheet F u α = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro P hP; rw [mem_negSheet] at hP
  have h1 : ⟪u, P - F⟫ = -‖P - F‖ - (⟪u, F⟫ - α) := by rw [inner_sub_right]; linarith
  have h3 : -⟪u, P - F⟫ ≤ ‖u‖ * ‖P - F‖ :=
    le_trans (neg_le_abs _) (abs_real_inner_le_norm u (P - F))
  have h4 : ‖u‖ * ‖P - F‖ ≤ ‖P - F‖ := mul_le_of_le_one_left (norm_nonneg (P - F)) hu
  linarith

theorem posSheet_eq_self_of_le_one_of_pos {n : ℕ} {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hu : ‖u‖ ≤ 1) (hl : 0 < ⟪u, F⟫ - α) : posSheet F u α = focusQuadricSet F u α := by
  rw [focusQuadricSet_eq_union_sheets, negSheet_eq_empty_of_le_one_of_pos hu hl, Set.union_empty]

theorem posSheet_eq_empty_of_le_one_of_neg {n : ℕ} {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hu : ‖u‖ ≤ 1) (hl : ⟪u, F⟫ - α < 0) : posSheet F u α = ∅ := by
  simpa using negSheet_eq_empty_of_le_one_of_pos (F := F) (u := -u) (α := -α)
    (by simpa using hu) (by simp only [inner_neg_left]; linarith)

theorem negSheet_eq_self_of_le_one_of_neg {n : ℕ} {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hu : ‖u‖ ≤ 1) (hl : ⟪u, F⟫ - α < 0) : negSheet F u α = focusQuadricSet F u α := by
  rw [focusQuadricSet_eq_union_sheets, posSheet_eq_empty_of_le_one_of_neg hu hl, Set.empty_union]

theorem disjoint_posSheet_negSheet {n : ℕ} {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hl : ⟪u, F⟫ - α ≠ 0) : Disjoint (posSheet F u α) (negSheet F u α) := by
  rw [Set.disjoint_left]
  intro P hp hn; rw [mem_posSheet] at hp; rw [mem_negSheet] at hn
  have hPF : P = F := sub_eq_zero.mp (norm_eq_zero.mp (by linarith))
  subst hPF; exact hl (by linarith)

theorem posSheet_inter_negSheet_cone {n : ℕ} {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hl : ⟪u, F⟫ - α = 0) : posSheet F u α ∩ negSheet F u α = {F} := by
  ext P; simp only [Set.mem_inter_iff, mem_posSheet, mem_negSheet, Set.mem_singleton_iff]
  exact ⟨fun ⟨hp, hn⟩ ↦ sub_eq_zero.mp (norm_eq_zero.mp (by linarith)), by rintro rfl; simp [hl]⟩

theorem posSheet_nonempty_of_one_lt {n : ℕ} {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (he : 1 < ‖u‖) (hl : ⟪u, F⟫ - α ≠ 0) : (posSheet F u α).Nonempty := by
  obtain ⟨uTilde, huT, hu⟩ := exists_unit_smul_of_norm_pos (by linarith : 0 < ‖u‖)
  let e := ‖u‖; let l := ⟪u, F⟫ - α
  have huu : ⟪u, uTilde⟫ = e := inner_smul_unit hu huT
  have he1 : 0 < e - 1 := by linarith
  have he2 : 0 < e + 1 := by linarith
  rcases lt_or_gt_of_ne hl with hlt | hgt
  · refine ⟨F + (-l / (e - 1)) • uTilde, ?_⟩
    rw [mem_posSheet, norm_add_smul_sub F uTilde huT, abs_of_pos (div_pos (by linarith) he1),
      inner_add_smul_sub_const, huu]
    change -l / (e - 1) = l + -l / (e - 1) * e; field_simp [ne_of_gt he1]; ring
  · refine ⟨F + (-l / (e + 1)) • uTilde, ?_⟩
    rw [mem_posSheet, norm_add_smul_sub F uTilde huT, abs_div, abs_neg, abs_of_pos hgt,
      abs_of_pos he2, inner_add_smul_sub_const, huu]
    change l / (e + 1) = l + -l / (e + 1) * e; field_simp [ne_of_gt he2]; ring

theorem negSheet_nonempty_of_one_lt {n : ℕ} {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (he : 1 < ‖u‖) (hl : ⟪u, F⟫ - α ≠ 0) : (negSheet F u α).Nonempty := by
  simpa using posSheet_nonempty_of_one_lt (F := F) (u := -u) (α := -α)
    (by simpa using he) (by simp only [inner_neg_left]; intro h0; apply hl; linarith)

theorem posSheet_nonempty_cone {n : ℕ} {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hl : ⟪u, F⟫ - α = 0) : (posSheet F u α).Nonempty :=
  ⟨F, by simp [mem_posSheet, hl]⟩

theorem negSheet_nonempty_cone {n : ℕ} {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hl : ⟪u, F⟫ - α = 0) : (negSheet F u α).Nonempty :=
  ⟨F, by simp [mem_negSheet, hl]⟩

theorem posSheet_ne_negSheet_cone {n : ℕ} (hn : 2 ≤ n) {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (he : 1 < ‖u‖) (hl : ⟪u, F⟫ - α = 0) : posSheet F u α ≠ negSheet F u α := by
  obtain ⟨uTilde, huT, hu⟩ := exists_unit_smul (by omega : 1 ≤ n) u
  obtain ⟨v, hv, huv⟩ := exists_unit_orthogonal hn huT
  let e := ‖u‖
  have he1 : 0 < e ^ 2 - 1 := by nlinarith
  let a := Real.sqrt (e ^ 2 - 1)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr he1
  have ha2 : a ^ 2 = e ^ 2 - 1 := Real.sq_sqrt he1.le
  let P : EuclideanSpace ℝ (Fin n) := F + (uTilde + a • v)
  have huv_u : ⟪u, v⟫ = 0 := by rw [hu, real_inner_smul_left, huv, mul_zero]
  have huu : ⟪u, uTilde⟫ = e := inner_smul_unit hu huT
  have hnorm : ‖P - F‖ = e := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by linarith), show P - F = uTilde + a • v by simp [P],
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos, hv, mul_one,
      real_inner_smul_right, huv, mul_zero, huT]
    linarith
  have hin : ⟪u, P⟫ - α = e := by
    simp only [P, inner_add_right, real_inner_smul_right, huu, huv_u, mul_zero, add_zero]; linarith
  have hP_pos : P ∈ posSheet F u α := by rw [mem_posSheet, hnorm, hin]
  intro heq
  have hmem : P ∈ posSheet F u α ∩ negSheet F u α := ⟨hP_pos, heq ▸ hP_pos⟩
  rw [posSheet_inter_negSheet_cone hl, Set.mem_singleton_iff] at hmem
  rw [hmem, sub_self, norm_zero] at hnorm; linarith

/-- When `Q.eccentricity ≤ 1` (sphere, prolate spheroid, or paraboloid), `Q` has a unique sheet,
equal to `Q.pointSet`. -/
theorem FocusQuadric.existsUnique_isSheet_of_eccentricity_le_one {n : ℕ} (Q : FocusQuadric n)
    (he : Q.eccentricity ≤ 1) : ∃! S : Set (EuclideanSpace ℝ (Fin n)), Q.IsSheet S := by
  have hlpos := Q.semilatusRectum_pos_of_eccentricity_le_one he
  have hne := Q.pointSet_nonempty
  induction Q using FocusQuadric.ind with
  | h F u α hnc =>
    simp only [FocusQuadric.eccentricity_mk, FocusQuadric.semilatusRectum_mk,
      FocusQuadric.pointSet_mk] at he hlpos hne
    have hl : ⟪u, F⟫ - α ≠ 0 := abs_pos.mp hlpos
    refine ⟨focusQuadricSet F u α, ?_, ?_⟩
    · simp only [FocusQuadric.isSheet_mk]
      rcases lt_or_gt_of_ne hl with hlt | hgt
      · exact ⟨hne, Or.inr (negSheet_eq_self_of_le_one_of_neg he hlt).symm⟩
      · exact ⟨hne, Or.inl (posSheet_eq_self_of_le_one_of_pos he hgt).symm⟩
    · rintro S hS; rw [FocusQuadric.isSheet_mk] at hS
      rcases hS with ⟨hS_ne, rfl | rfl⟩ <;> rcases lt_or_gt_of_ne hl with hlt | hgt
      · exact absurd (posSheet_eq_empty_of_le_one_of_neg he hlt ▸ hS_ne) Set.not_nonempty_empty
      · exact posSheet_eq_self_of_le_one_of_pos he hgt
      · exact negSheet_eq_self_of_le_one_of_neg he hlt
      · exact absurd (negSheet_eq_empty_of_le_one_of_pos he hgt ▸ hS_ne) Set.not_nonempty_empty

theorem FocusQuadric.existsUnique_isSheet_of_sphere_or_spheroid {n : ℕ} (Q : FocusQuadric n)
    (h : Q.IsSphere ∨ Q.IsProlateSpheroid) :
    ∃! S : Set (EuclideanSpace ℝ (Fin n)), Q.IsSheet S :=
  Q.existsUnique_isSheet_of_eccentricity_le_one (h.elim (fun hs ↦ by linarith [hs.1]) (·.2.1.le))

theorem FocusQuadric.existsUnique_isSheet_of_paraboloid {n : ℕ} (Q : FocusQuadric n)
    (h : Q.IsParaboloidOfRevolution) :
    ∃! S : Set (EuclideanSpace ℝ (Fin n)), Q.IsSheet S :=
  Q.existsUnique_isSheet_of_eccentricity_le_one h.1.le

/-- A hyperboloid of revolution has two distinct disjoint sheets whose union is `Q.pointSet`. -/
theorem FocusQuadric.sheets_hyperboloid {n : ℕ} (Q : FocusQuadric n)
    (h : Q.IsHyperboloidOfRevolution) :
    ∃ S₁ S₂ : Set (EuclideanSpace ℝ (Fin n)),
      Q.IsSheet S₁ ∧ Q.IsSheet S₂ ∧ S₁ ≠ S₂ ∧ Disjoint S₁ S₂ ∧
        Q.pointSet = S₁ ∪ S₂ ∧ ∀ S, Q.IsSheet S ↔ S = S₁ ∨ S = S₂ := by
  induction Q using FocusQuadric.ind with
  | h F u α hnc =>
    simp only [FocusQuadric.isHyperboloidOfRevolution_iff, FocusQuadric.eccentricity_mk,
      FocusQuadric.semilatusRectum_mk] at h
    have hl : ⟪u, F⟫ - α ≠ 0 := abs_pos.mp h.2
    have hpos_ne := posSheet_nonempty_of_one_lt h.1 hl
    have hneg_ne := negSheet_nonempty_of_one_lt h.1 hl
    have hdisj := disjoint_posSheet_negSheet hl
    have hne : posSheet F u α ≠ negSheet F u α := fun heq ↦
      Set.not_nonempty_empty ((heq ▸ hdisj).eq_bot_of_le (le_refl _) ▸ hneg_ne)
    refine ⟨posSheet F u α, negSheet F u α,
      (FocusQuadric.isSheet_mk F u α hnc _).mpr ⟨hpos_ne, Or.inl rfl⟩,
      (FocusQuadric.isSheet_mk F u α hnc _).mpr ⟨hneg_ne, Or.inr rfl⟩, hne, hdisj,
      focusQuadricSet_eq_union_sheets _ _ _, fun S ↦ ?_⟩
    rw [FocusQuadric.isSheet_mk]
    exact ⟨fun hs ↦ hs.2, fun hs ↦ ⟨hs.elim (fun h ↦ h ▸ hpos_ne) (fun h ↦ h ▸ hneg_ne), hs⟩⟩

/-- A cone of revolution has two distinct sheets meeting precisely at `{Q.focus}`. -/
theorem FocusQuadric.sheets_cone {n : ℕ} (Q : FocusQuadric n)
    (h : Q.IsConeOfRevolution) :
    ∃ S₁ S₂ : Set (EuclideanSpace ℝ (Fin n)),
      Q.IsSheet S₁ ∧ Q.IsSheet S₂ ∧ S₁ ≠ S₂ ∧ S₁ ∩ S₂ = {Q.focus} ∧
        Q.pointSet = S₁ ∪ S₂ ∧ ∀ S, Q.IsSheet S ↔ S = S₁ ∨ S = S₂ := by
  have hn : 2 ≤ n := Q.two_le_dim
  induction Q using FocusQuadric.ind with
  | h F u α hnc =>
    simp only [FocusQuadric.isConeOfRevolution_iff, FocusQuadric.eccentricity_mk,
      FocusQuadric.semilatusRectum_mk] at h
    have hl : ⟪u, F⟫ - α = 0 := abs_eq_zero.mp h.2
    have hpos_ne := posSheet_nonempty_cone hl
    have hneg_ne := negSheet_nonempty_cone hl
    refine ⟨posSheet F u α, negSheet F u α,
      (FocusQuadric.isSheet_mk F u α hnc _).mpr ⟨hpos_ne, Or.inl rfl⟩,
      (FocusQuadric.isSheet_mk F u α hnc _).mpr ⟨hneg_ne, Or.inr rfl⟩,
      posSheet_ne_negSheet_cone hn h.1 hl,
      posSheet_inter_negSheet_cone hl, focusQuadricSet_eq_union_sheets _ _ _, fun S ↦ ?_⟩
    rw [FocusQuadric.isSheet_mk]
    exact ⟨fun hs ↦ hs.2, fun hs ↦ ⟨hs.elim (fun h ↦ h ▸ hpos_ne) (fun h ↦ h ▸ hneg_ne), hs⟩⟩

/-- Euclidean distance between the two sheets of a hyperboloid equals `2 * |l| / (e ^ 2 - 1)`
(`= 2 * a`). -/
theorem setDistance_hyperboloid_sheets {n : ℕ} {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (he : 1 < ‖u‖) (hl : ⟪u, F⟫ - α ≠ 0) :
    setDistance (posSheet F u α) (negSheet F u α) =
      2 * |⟪u, F⟫ - α| / (‖u‖ ^ 2 - 1) := by
  obtain ⟨uTilde, huT, hu⟩ := exists_unit_smul_of_norm_pos (by linarith : 0 < ‖u‖)
  let e := ‖u‖; let l := ⟪u, F⟫ - α
  have huu : ⟪u, uTilde⟫ = e := inner_smul_unit hu huT
  have he1 : 0 < e ^ 2 - 1 := by nlinarith
  have he_sub : 0 < e - 1 := by linarith
  have he_add : 0 < e + 1 := by linarith
  let C : EuclideanSpace ℝ (Fin n) := F + (e * l / (1 - e ^ 2)) • uTilde
  have hz_abs_ge : ∀ P ∈ focusQuadricSet F u α, |l| / (e ^ 2 - 1) ≤ |⟪uTilde, P - C⟫| := by
    intro P hP
    have hq4 := mem_focusQuadricSet_iff_centered_ne_one (F := F) (P := P) (α := α) hu huT
      (ne_of_gt he)
    dsimp only at hq4
    have h1e_neg : 1 - e ^ 2 < 0 := by linarith
    have hP'' : (P - F) - (e * l / (1 - e ^ 2)) • uTilde = P - C := by simp only [C]; abel
    have hq := hq4.mp hP
    rw [hP'', Real.sign_of_neg h1e_neg, abs_of_neg h1e_neg,
      show -(1 - e ^ 2) = e ^ 2 - 1 by ring] at hq
    have hsq_ge : |l| ^ 2 ≤ ((e ^ 2 - 1) * |⟪uTilde, P - C⟫|) ^ 2 := by
      rw [sq_abs, mul_pow, sq_abs, show (e ^ 2 - 1) ^ 2 = (1 - e ^ 2) ^ 2 by ring, ← mul_pow]
      nlinarith [sq_nonneg (Real.sqrt (e ^ 2 - 1) * ‖(P - C) - ⟪uTilde, P - C⟫ • uTilde‖)]
    exact (div_le_iff₀ he1).mpr (by
      rw [mul_comm]
      exact (sq_le_sq₀ (abs_nonneg l) (mul_nonneg he1.le (abs_nonneg _))).mp hsq_ge)
  have hinner_eq : ∀ P, ⟪u, P⟫ - α = e * ⟪uTilde, P - C⟫ - l / (e ^ 2 - 1) := by
    intro P
    have hC : P - F = (P - C) + (e * l / (1 - e ^ 2)) • uTilde := by simp only [C]; abel
    have h1 : ⟪u, P⟫ - α = ⟪u, P - F⟫ + l := by rw [inner_sub_right]; ring
    have huPC : ⟪u, P - C⟫ = e * ⟪uTilde, P - C⟫ := by
      conv_lhs => rw [hu]; rw [real_inner_smul_left]
    rw [h1, hC, inner_add_right, real_inner_smul_right, huPC, huu]
    field_simp [ne_of_gt he1, show (1 - e ^ 2 : ℝ) ≠ 0 by linarith]; ring
  have hz_pos : ∀ P ∈ posSheet F u α, |l| / (e ^ 2 - 1) ≤ ⟪uTilde, P - C⟫ := by
    intro P hP
    have hge := hz_abs_ge P (by rw [focusQuadricSet_eq_union_sheets]; exact Or.inl hP)
    have h0 : 0 ≤ e * ⟪uTilde, P - C⟫ - l / (e ^ 2 - 1) := by
      rw [← hinner_eq, ← mem_posSheet.mp hP]; exact norm_nonneg (P - F)
    rcases le_or_gt 0 ⟪uTilde, P - C⟫ with hsign | hsign
    · rwa [abs_of_nonneg hsign] at hge
    · rw [abs_of_neg hsign] at hge
      have hdiv : -(|l| / (e ^ 2 - 1)) ≤ l / (e ^ 2 - 1) := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le l) he1.le
      nlinarith [div_pos (abs_pos.mpr hl) he1]
  have hz_neg : ∀ P ∈ negSheet F u α, ⟪uTilde, P - C⟫ ≤ -|l| / (e ^ 2 - 1) := by
    intro P hP
    have hge := hz_abs_ge P (by rw [focusQuadricSet_eq_union_sheets]; exact Or.inr hP)
    have h0 : e * ⟪uTilde, P - C⟫ - l / (e ^ 2 - 1) ≤ 0 := by
      rw [← hinner_eq]; have hn := mem_negSheet.mp hP; linarith [norm_nonneg (P - F)]
    rcases lt_or_ge 0 ⟪uTilde, P - C⟫ with hsign | hsign
    · rw [abs_of_pos hsign] at hge
      have hdiv : l / (e ^ 2 - 1) ≤ |l| / (e ^ 2 - 1) :=
        div_le_div_of_nonneg_right (le_abs_self l) he1.le
      nlinarith [div_pos (abs_pos.mpr hl) he1]
    · rw [abs_of_nonpos hsign] at hge; rw [neg_div]; linarith
  let V₁ : EuclideanSpace ℝ (Fin n) := F + (-l / (e + 1)) • uTilde
  let V₂ : EuclideanSpace ℝ (Fin n) := F + (-l / (e - 1)) • uTilde
  have hV₁_in : ⟪u, V₁⟫ - α = l / (e + 1) := by
    simp only [V₁, inner_add_smul_sub_const, huu]
    change l + -l / (e + 1) * e = l / (e + 1); field_simp [ne_of_gt he_add]; ring
  have hV₂_in : ⟪u, V₂⟫ - α = -l / (e - 1) := by
    simp only [V₂, inner_add_smul_sub_const, huu]
    change l + -l / (e - 1) * e = -l / (e - 1); field_simp [ne_of_gt he_sub]; ring
  have hV₁_n : ‖V₁ - F‖ = |l| / (e + 1) := by
    rw [norm_add_smul_sub F uTilde huT, abs_div, abs_neg, abs_of_pos he_add]
  have hV₂_n : ‖V₂ - F‖ = |l| / (e - 1) := by
    rw [norm_add_smul_sub F uTilde huT, abs_div, abs_neg, abs_of_pos he_sub]
  have hV_dist : dist V₁ V₂ = 2 * |l| / (e ^ 2 - 1) := by
    rw [dist_eq_norm, show V₁ - V₂ = (2 * l / (e ^ 2 - 1)) • uTilde by
      dsimp only [V₁, V₂]
      rw [show F + (-l / (e + 1)) • uTilde - (F + (-l / (e - 1)) • uTilde) =
          (-l / (e + 1) - -l / (e - 1)) • uTilde by module]
      congr 1; field_simp [ne_of_gt he_add, ne_of_gt he_sub, ne_of_gt he1]; ring,
      norm_smul, Real.norm_eq_abs, huT, mul_one, abs_div, abs_mul, abs_two, abs_of_pos he1]
  have hmem_im : 2 * |l| / (e ^ 2 - 1) ∈ Set.image2 dist (posSheet F u α) (negSheet F u α) := by
    rcases lt_or_gt_of_ne hl with hlt | hgt
    · refine ⟨V₂, ?_, V₁, ?_, by rw [dist_comm, hV_dist]⟩
      · rw [mem_posSheet, hV₂_n, hV₂_in, abs_of_neg hlt]
      · rw [mem_negSheet, hV₁_n, hV₁_in, abs_of_neg hlt]; ring
    · refine ⟨V₁, ?_, V₂, ?_, hV_dist⟩
      · rw [mem_posSheet, hV₁_n, hV₁_in, abs_of_pos hgt]
      · rw [mem_negSheet, hV₂_n, hV₂_in, abs_of_pos hgt]; ring
  rw [setDistance_def]
  refine le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, _, _, hd⟩ ↦ hd ▸ dist_nonneg⟩ hmem_im) ?_
  refine le_csInf ⟨_, hmem_im⟩ fun d ⟨P₁, hP₁, P₂, hP₂, hd⟩ ↦ ?_
  have hcs : |⟪uTilde, P₁ - P₂⟫| ≤ dist P₁ P₂ := by
    have := abs_real_inner_le_norm uTilde (P₁ - P₂)
    rwa [huT, one_mul, ← dist_eq_norm] at this
  have hdiff : ⟪uTilde, P₁ - P₂⟫ = ⟪uTilde, P₁ - C⟫ - ⟪uTilde, P₂ - C⟫ := by
    rw [show P₁ - P₂ = (P₁ - C) - (P₂ - C) by abel, inner_sub_right]
  have hz1 := hz_pos P₁ hP₁
  have hz2 := hz_neg P₂ hP₂
  rw [neg_div] at hz2
  dsimp only [e, l] at hz1 hz2
  rw [← hd]
  exact le_trans (by rw [hdiff, mul_div_assoc]; linarith) (le_trans (le_abs_self _) hcs)

theorem FocusQuadric.setDistance_sheets_hyperboloid {n : ℕ} (Q : FocusQuadric n)
    (h : Q.IsHyperboloidOfRevolution) {S₁ S₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h1 : Q.IsSheet S₁) (h2 : Q.IsSheet S₂) (hne : S₁ ≠ S₂) :
    setDistance S₁ S₂ = 2 * Q.semilatusRectum / (Q.eccentricity ^ 2 - 1) := by
  induction Q using FocusQuadric.ind with
  | h F u α hnc =>
    simp only [FocusQuadric.isHyperboloidOfRevolution_iff, FocusQuadric.eccentricity_mk,
      FocusQuadric.semilatusRectum_mk, FocusQuadric.isSheet_mk] at h h1 h2 ⊢
    have hl : ⟪u, F⟫ - α ≠ 0 := abs_pos.mp h.2
    rcases h1.2 with rfl | rfl <;> rcases h2.2 with h2' | h2'
    · exact absurd h2'.symm hne
    · rw [h2']; exact setDistance_hyperboloid_sheets h.1 hl
    · rw [h2']
      have hcomm : setDistance (negSheet F u α) (posSheet F u α) =
          setDistance (posSheet F u α) (negSheet F u α) := by
        simp only [setDistance_def]
        congr 1; ext d; simp only [Set.mem_image2]
        exact ⟨fun ⟨x, hx, y, hy, hd⟩ ↦ ⟨y, hy, x, hx, (dist_comm y x).trans hd⟩,
          fun ⟨x, hx, y, hy, hd⟩ ↦ ⟨y, hy, x, hx, (dist_comm y x).trans hd⟩⟩
      rw [hcomm]; exact setDistance_hyperboloid_sheets h.1 hl
    · exact absurd h2'.symm hne

/-! ### Second focus `F'`, invariance, and distance identities
-/

/-- Second focus `F' = F + (2 (⟪u, F⟫ - α) / (1 - ‖u‖^2)) • u` when `‖u‖ ≠ 1`. -/
def otherFocus {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  F + (2 * (⟪u, F⟫ - α) / (1 - ‖u‖ ^ 2)) • u

theorem otherFocus_def {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    otherFocus F u α = F + (2 * (⟪u, F⟫ - α) / (1 - ‖u‖ ^ 2)) • u := rfl

@[simp]
theorem otherFocus_neg {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    otherFocus F (-u) (-α) = otherFocus F u α := by
  simp only [otherFocus, inner_neg_left, norm_neg, smul_neg]
  rw [show 2 * (-⟪u, F⟫ - -α) / (1 - ‖u‖ ^ 2) = -(2 * (⟪u, F⟫ - α) / (1 - ‖u‖ ^ 2)) by ring,
    neg_smul, neg_neg]

/-- Offset `α' = α + 2 (⟪u, F⟫ - α) / (1 - ‖u‖^2)` corresponding to `otherFocus`. -/
def otherOffset {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) : ℝ :=
  α + 2 * (⟪u, F⟫ - α) / (1 - ‖u‖ ^ 2)

theorem otherOffset_def {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    otherOffset F u α = α + 2 * (⟪u, F⟫ - α) / (1 - ‖u‖ ^ 2) := rfl

theorem otherFocus_semilatus {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (he : ‖u‖ ≠ 1) :
    ⟪u, otherFocus F u α⟫ - otherOffset F u α = -(⟪u, F⟫ - α) := by
  have hne : 1 - ‖u‖ ^ 2 ≠ 0 := fun h0 ↦ he (by nlinarith [norm_nonneg u])
  simp only [otherFocus, otherOffset, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hne]; ring

/-- The quadric defined by `(otherFocus F u α, u, otherOffset F u α)` coincides with
`focusQuadricSet F u α` whenever `‖u‖ ≠ 1`. -/
theorem focusQuadricSet_otherFocus {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (he : ‖u‖ ≠ 1) :
    focusQuadricSet (otherFocus F u α) u (otherOffset F u α) = focusQuadricSet F u α := by
  have hne : 1 - ‖u‖ ^ 2 ≠ 0 := fun h0 ↦ he (by nlinarith [norm_nonneg u])
  let t := 2 * (⟪u, F⟫ - α) / (1 - ‖u‖ ^ 2)
  ext P
  rw [mem_focusQuadricSet, mem_focusQuadricSet,
    ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),
    ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  have hPF' : P - otherFocus F u α = (P - F) - t • u := by simp only [otherFocus, t]; abel
  have hin' : ⟪u, P⟫ - otherOffset F u α = (⟪u, P⟫ - α) - t := by simp only [otherOffset, t]; ring
  have hsub : ⟪u, P - F⟫ = (⟪u, P⟫ - α) - (⟪u, F⟫ - α) := by rw [inner_sub_right]; ring
  have hnorm :
      ‖P - otherFocus F u α‖ ^ 2 = ‖P - F‖ ^ 2 - 2 * t * ⟪u, P - F⟫ + t ^ 2 * ‖u‖ ^ 2 := by
    rw [hPF', norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm (P - F) u]
    ring
  have hzero : 2 * (⟪u, F⟫ - α) - t * (1 - ‖u‖ ^ 2) = 0 := by
    simp only [t]; field_simp [hne]; ring
  have hid :
      (‖P - otherFocus F u α‖ ^ 2 - (⟪u, P⟫ - otherOffset F u α) ^ 2) =
        (‖P - F‖ ^ 2 - (⟪u, P⟫ - α) ^ 2) := by
    rw [hnorm, hin', hsub]
    linear_combination t * hzero
  rw [← sub_eq_zero, hid, sub_eq_zero]

theorem isFocusOfQuadricSet_otherFocus {n : ℕ} {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (he : ‖u‖ ≠ 1) (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) :
    IsFocusOfQuadricSet (focusQuadricSet F u α) (otherFocus F u α) :=
  ⟨FocusQuadric.mk (otherFocus F u α) u (otherOffset F u α)
      (by rwa [focusQuadricSet_otherFocus F u α he]),
    by simp [focusQuadricSet_otherFocus F u α he], rfl⟩

theorem otherFocus_eq_self_iff {n : ℕ} {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (he : ‖u‖ ≠ 1) (hl : ⟪u, F⟫ - α ≠ 0) : otherFocus F u α = F ↔ u = 0 := by
  have hne : 1 - ‖u‖ ^ 2 ≠ 0 := fun h0 ↦ he (by nlinarith [norm_nonneg u])
  rw [otherFocus_def, add_eq_left, smul_eq_zero]
  exact or_iff_right (div_ne_zero (mul_ne_zero two_ne_zero hl) hne)

theorem otherFocus_not_mem_focusQuadricSet {n : ℕ} {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (he : ‖u‖ ≠ 1) (hl : ⟪u, F⟫ - α ≠ 0) :
    otherFocus F u α ∉ focusQuadricSet F u α := by
  rw [← focusQuadricSet_otherFocus F u α he, focus_mem_focusQuadricSet_iff,
    otherFocus_semilatus F u α he]
  exact neg_ne_zero.mpr hl

/-- Second focus of `Q : FocusQuadric n` (meaningful when `Q.eccentricity ≠ 1`). -/
def FocusQuadric.otherFocus {n : ℕ} (Q : FocusQuadric n) : EuclideanSpace ℝ (Fin n) :=
  Quotient.liftOn Q (fun p ↦ Papers.arxiv_2310_09261.otherFocus p.focus p.vec p.offset) <| by
    rintro p q ⟨hf, ⟨hv, ho⟩ | ⟨hv, ho⟩⟩ <;> simp [hf, hv, ho]

@[simp]
theorem FocusQuadric.otherFocus_mk {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) :
    (FocusQuadric.mk F u α hnc).otherFocus = Papers.arxiv_2310_09261.otherFocus F u α := rfl

theorem FocusQuadric.isFocusOfQuadricSet_otherFocus {n : ℕ} (Q : FocusQuadric n)
    (he : Q.eccentricity ≠ 1) : IsFocusOfQuadricSet Q.pointSet Q.otherFocus := by
  induction Q using FocusQuadric.ind with
  | h F u α hnc =>
    exact Papers.arxiv_2310_09261.isFocusOfQuadricSet_otherFocus (by simpa using he) hnc

theorem FocusQuadric.otherFocus_eq_focus_iff {n : ℕ} (Q : FocusQuadric n)
    (he : Q.eccentricity ≠ 1) (hl : 0 < Q.semilatusRectum) :
    Q.otherFocus = Q.focus ↔ Q.IsSphere := by
  induction Q using FocusQuadric.ind with
  | h F u α hnc =>
    simp only [FocusQuadric.eccentricity_mk, FocusQuadric.semilatusRectum_mk,
      FocusQuadric.otherFocus_mk, FocusQuadric.focus_mk, FocusQuadric.isSphere_iff] at he hl ⊢
    rw [otherFocus_eq_self_iff he (abs_pos.mp hl), norm_eq_zero]
    exact ⟨fun h0 ↦ ⟨h0, hl⟩, fun h0 ↦ h0.1⟩

theorem FocusQuadric.otherFocus_not_mem_pointSet {n : ℕ} (Q : FocusQuadric n)
    (he : Q.eccentricity ≠ 1) (hl : 0 < Q.semilatusRectum) : Q.otherFocus ∉ Q.pointSet := by
  induction Q using FocusQuadric.ind with
  | h F u α hnc =>
    simp only [FocusQuadric.eccentricity_mk, FocusQuadric.semilatusRectum_mk,
      FocusQuadric.otherFocus_mk, FocusQuadric.pointSet_mk] at he hl ⊢
    exact otherFocus_not_mem_focusQuadricSet he (abs_pos.mp hl)

private theorem norm_sub_otherFocus_eq_abs {n : ℕ} {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (he : ‖u‖ ≠ 1) (hP : P ∈ posSheet F u α) :
    ‖P - otherFocus F u α‖ = |‖P - F‖ - 2 * (⟪u, F⟫ - α) / (1 - ‖u‖ ^ 2)| := by
  have hQ : P ∈ focusQuadricSet F u α := by rw [focusQuadricSet_eq_union_sheets]; exact Or.inl hP
  rw [← focusQuadricSet_otherFocus F u α he, mem_focusQuadricSet] at hQ
  have hin : ⟪u, P⟫ - otherOffset F u α = ‖P - F‖ - 2 * (⟪u, F⟫ - α) / (1 - ‖u‖ ^ 2) := by
    rw [mem_posSheet] at hP; simp only [otherOffset, hP]; ring
  rwa [hin] at hQ

/-- Distance-sum identity  for a sphere or prolate spheroid (`‖u‖ < 1`). -/
theorem dist_add_otherFocus_of_lt_one {n : ℕ} {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (he : ‖u‖ < 1) (hP : P ∈ posSheet F u α) :
    ‖P - F‖ + ‖P - otherFocus F u α‖ = 2 * (⟪u, F⟫ - α) / (1 - ‖u‖ ^ 2) := by
  have hcs : (1 - ‖u‖) * ‖P - F‖ ≤ ⟪u, F⟫ - α := by
    have hPF : ‖P - F‖ = ⟪u, P - F⟫ + (⟪u, F⟫ - α) := by
      rw [mem_posSheet.mp hP, inner_sub_right]; ring
    linarith [le_trans (le_abs_self _) (abs_real_inner_le_norm u (P - F))]
  have hl0 : 0 ≤ ⟪u, F⟫ - α := by nlinarith [norm_nonneg (P - F)]
  have h1e : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hle : ‖P - F‖ ≤ 2 * (⟪u, F⟫ - α) / (1 - ‖u‖ ^ 2) := by
    rw [le_div_iff₀ h1e]
    have hfac : (1 - ‖u‖ ^ 2) * ‖P - F‖ = (1 + ‖u‖) * ((1 - ‖u‖) * ‖P - F‖) := by ring
    nlinarith [norm_nonneg u]
  rw [norm_sub_otherFocus_eq_abs (ne_of_lt he) hP, abs_of_nonpos (by linarith)]; linarith

/-- Alternate form of  matching  for spheroids and spheres. -/
theorem dist_otherFocus_of_lt_one_posSheet {n : ℕ} {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (he : ‖u‖ < 1) (hP : P ∈ posSheet F u α) :
    ‖P - otherFocus F u α‖ = -(‖P - F‖ - 2 * (⟪u, F⟫ - α) / (1 - ‖u‖ ^ 2)) := by
  linarith [dist_add_otherFocus_of_lt_one he hP]

/-- Distance-difference identity  for a hyperboloid (`1 < ‖u‖`) on `posSheet`. -/
theorem dist_otherFocus_of_one_lt_posSheet {n : ℕ} {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (he : 1 < ‖u‖) (hP : P ∈ posSheet F u α) :
    ‖P - otherFocus F u α‖ = ‖P - F‖ - 2 * (⟪u, F⟫ - α) / (1 - ‖u‖ ^ 2) := by
  let l := ⟪u, F⟫ - α
  have h1e_neg : 1 - ‖u‖ ^ 2 < 0 := by nlinarith
  have hge : 2 * l / (1 - ‖u‖ ^ 2) ≤ ‖P - F‖ := by
    rcases le_or_gt 0 l with hl | hl
    · exact le_trans (div_nonpos_of_nonneg_of_nonpos (by linarith) h1e_neg.le) (norm_nonneg _)
    · have hcs : -l ≤ (‖u‖ - 1) * ‖P - F‖ := by
        have hPF : ‖P - F‖ = ⟪u, P - F⟫ + l := by rw [mem_posSheet.mp hP, inner_sub_right]; ring
        linarith [le_trans (le_abs_self _) (abs_real_inner_le_norm u (P - F))]
      have hhe1 : 0 < ‖u‖ ^ 2 - 1 := by linarith
      have h1 : 2 * (-l) ≤ (‖u‖ ^ 2 - 1) * ‖P - F‖ := by
        have hfac : (‖u‖ ^ 2 - 1) * ‖P - F‖ = (‖u‖ + 1) * ((‖u‖ - 1) * ‖P - F‖) := by ring
        nlinarith [norm_nonneg (P - F)]
      have h2 : 2 * (-l) / (‖u‖ ^ 2 - 1) ≤ ‖P - F‖ :=
        (div_le_iff₀ hhe1).mpr (by linarith [mul_comm (‖u‖ ^ 2 - 1) ‖P - F‖])
      rwa [show 2 * (-l) / (‖u‖ ^ 2 - 1) = 2 * l / (1 - ‖u‖ ^ 2) by
        field_simp [ne_of_gt hhe1, ne_of_lt h1e_neg]; ring] at h2
  rw [norm_sub_otherFocus_eq_abs (ne_of_gt he) hP, abs_of_nonneg (by linarith)]

/-- Distance-difference identity  on `negSheet` for a hyperboloid (`1 < ‖u‖`). -/
theorem dist_otherFocus_of_one_lt_negSheet {n : ℕ} {F u P : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (he : 1 < ‖u‖) (hP : P ∈ negSheet F u α) :
    ‖P - otherFocus F u α‖ = ‖P - F‖ + 2 * (⟪u, F⟫ - α) / (1 - ‖u‖ ^ 2) := by
  have hP' : P ∈ posSheet F (-u) (-α) := by simpa using hP
  have h := dist_otherFocus_of_one_lt_posSheet (F := F) (u := -u) (α := -α) (by simpa using he) hP'
  rw [otherFocus_neg, norm_neg, inner_neg_left] at h; rw [h]; ring

/-! ### Polynomial equation of a focus quadric (`focusQuadric_eq_zero_quadric`) -/

/-- Multivariate polynomial `∑ j, (X_j - F_j)^2 - (∑ j, u_j X_j - α)^2` whose zero locus is
`focusQuadricSet F u α`. -/
def focusQuadricPoly {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    MvPolynomial (Fin n) ℝ :=
  (∑ j : Fin n, (MvPolynomial.X j - MvPolynomial.C (F j)) ^ 2) -
    (∑ j : Fin n, MvPolynomial.C (u j) * MvPolynomial.X j - MvPolynomial.C α) ^ 2

theorem focusQuadricPoly_def {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    focusQuadricPoly F u α =
      (∑ j : Fin n, (MvPolynomial.X j - MvPolynomial.C (F j)) ^ 2) -
        (∑ j : Fin n, MvPolynomial.C (u j) * MvPolynomial.X j - MvPolynomial.C α) ^ 2 := rfl

@[simp]
theorem evalPoint_focusQuadricPoly {n : ℕ} (F u P : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    evalPoint P (focusQuadricPoly F u α) = ‖P - F‖ ^ 2 - (⟪u, P⟫ - α) ^ 2 := by
  simp only [focusQuadricPoly, evalPoint_def, map_sub, map_sum, map_pow, map_mul,
    MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hnorm : ‖P - F‖ ^ 2 = ∑ j : Fin n, (P j - F j) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hinner : ⟪u, P⟫ = ∑ j : Fin n, u j * P j := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [hnorm, hinner]

theorem evalPoint_focusQuadricPoly_eq_zero_iff {n : ℕ} (F u P : EuclideanSpace ℝ (Fin n))
    (α : ℝ) : evalPoint P (focusQuadricPoly F u α) = 0 ↔ P ∈ focusQuadricSet F u α := by
  rw [evalPoint_focusQuadricPoly, sub_eq_zero, mem_focusQuadricSet,
    ← sq_eq_sq₀ (norm_nonneg (P - F)) (abs_nonneg _), sq_abs]

theorem focusQuadricPoly_zero_locus {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    {P | evalPoint P (focusQuadricPoly F u α) = 0} = focusQuadricSet F u α := by
  ext P; exact evalPoint_focusQuadricPoly_eq_zero_iff F u P α

private theorem linearForm_totalDegree_le_one {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin n, MvPolynomial.C (u j) * MvPolynomial.X j).totalDegree ≤ 1 :=
  MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem focusQuadricPoly_totalDegree_le {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    (focusQuadricPoly F u α).totalDegree ≤ 2 := by
  rw [focusQuadricPoly]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have h := (MvPolynomial.totalDegree_sub (MvPolynomial.X j : MvPolynomial (Fin n) ℝ)
      (MvPolynomial.C (F j))).trans (max_le (MvPolynomial.totalDegree_X j).le (by simp))
    omega
  · refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
    have h1 := (MvPolynomial.totalDegree_sub
      (∑ j : Fin n, MvPolynomial.C (u j) * MvPolynomial.X j) (MvPolynomial.C α)).trans
      (max_le (linearForm_totalDegree_le_one u) (by simp))
    omega

private theorem coeff_sq_sub_C_of_deg_two {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ 1) (c : ℝ) {m : Fin n →₀ ℕ} (hm : ∑ i ∈ m.support, m i = 2) :
    ((p - MvPolynomial.C c) ^ 2).coeff m = (p ^ 2).coeff m := by
  have hexp : ((p - MvPolynomial.C c) ^ 2).coeff m =
      (p ^ 2).coeff m - (2 * p * MvPolynomial.C c).coeff m +
        (MvPolynomial.C c ^ 2).coeff m := by simp [sub_sq]
  have h1 : (2 * p * MvPolynomial.C c).totalDegree < 2 := by
    have h2p : (2 * p).totalDegree ≤ 1 := by
      rw [(map_ofNat MvPolynomial.C 2).symm]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]; exact hp
    have h2pc : (2 * p * MvPolynomial.C c).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, add_zero]; exact h2p
    omega
  have h2 : (MvPolynomial.C c ^ 2 : MvPolynomial (Fin n) ℝ).totalDegree < 2 :=
    (MvPolynomial.totalDegree_pow _ 2).trans_lt (by simp)
  have hc1 : (2 * p * MvPolynomial.C c).coeff m = 0 :=
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by rw [hm]; exact h1)
  have hc2 : (MvPolynomial.C c ^ 2 : MvPolynomial (Fin n) ℝ).coeff m = 0 :=
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by rw [hm]; exact h2)
  rw [hexp, hc1, hc2, sub_zero, add_zero]

private theorem coeff_focusQuadricPoly_degree_two {n : ℕ} (F u : EuclideanSpace ℝ (Fin n))
    (α : ℝ) {m : Fin n →₀ ℕ} (hm : ∑ i ∈ m.support, m i = 2) :
    (focusQuadricPoly F u α).coeff m =
      (∑ j : Fin n, (MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) ℝ).coeff m) -
        ∑ j : Fin n, ∑ k : Fin n,
          u j * u k * ((MvPolynomial.X j * MvPolynomial.X k : MvPolynomial (Fin n) ℝ).coeff m) := by
  rw [focusQuadricPoly, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦
      coeff_sq_sub_C_of_deg_two (MvPolynomial.X j) (MvPolynomial.totalDegree_X j).le (F j) hm
  · rw [coeff_sq_sub_C_of_deg_two _ (linearForm_totalDegree_le_one u) α hm, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (MvPolynomial.C (u j) * MvPolynomial.X j) *
        (MvPolynomial.C (u k) * MvPolynomial.X k) =
        MvPolynomial.C (u j * u k) * (MvPolynomial.X j * MvPolynomial.X k) by
      rw [map_mul]; ring, MvPolynomial.coeff_C_mul]

private theorem coeff_X_mul_X {n : ℕ} (j k : Fin n) (m : Fin n →₀ ℕ) :
    (MvPolynomial.X j * MvPolynomial.X k : MvPolynomial (Fin n) ℝ).coeff m =
      if Finsupp.single j 1 + Finsupp.single k 1 = m then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.coeff_monomial]

private theorem support_single_add_single {n : ℕ} {j₀ k₀ : Fin n} :
    (Finsupp.single j₀ 1 + Finsupp.single k₀ 1).support = {j₀, k₀} := by
  ext i
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : j₀ = i <;> by_cases h2 : k₀ = i <;> simp [h1, h2, eq_comm]

theorem focusQuadricPoly_coeff_single_two {n : ℕ} (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (j₀ : Fin n) :
    (focusQuadricPoly F u α).coeff (Finsupp.single j₀ 2) = 1 - u j₀ ^ 2 := by
  have hm : ∑ i ∈ (Finsupp.single j₀ 2).support, (Finsupp.single j₀ 2) i = 2 := by
    rw [Finsupp.support_single j₀ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
  rw [coeff_focusQuadricPoly_degree_two F u α hm]
  have h1 :
      ∑ j : Fin n, (MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) ℝ).coeff (Finsupp.single j₀ 2) =
        1 := by simp [MvPolynomial.coeff_X_pow, Finsupp.single_eq_single_iff]
  have hterm : ∀ j k : Fin n,
      Finsupp.single j 1 + Finsupp.single k 1 = Finsupp.single j₀ 2 ↔ j = j₀ ∧ k = j₀ := by
    refine fun j k ↦ ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rw [← Finsupp.single_add]⟩
    have hj := congrArg (fun f : Fin n →₀ ℕ ↦ f j) heq
    have hk := congrArg (fun f : Fin n →₀ ℕ ↦ f k) heq
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hj hk
    by_cases hjj : j₀ = j <;> by_cases hkk : j₀ = k <;> simp_all
  have h2 :
      ∑ j : Fin n, ∑ k : Fin n, u j * u k *
          ((MvPolynomial.X j * MvPolynomial.X k : MvPolynomial (Fin n) ℝ).coeff
            (Finsupp.single j₀ 2)) = u j₀ ^ 2 := by
    simp_rw [coeff_X_mul_X, hterm, mul_ite, mul_one, mul_zero, ite_and]; simp [sq]
  rw [h1, h2]

theorem focusQuadricPoly_coeff_single_add_single {n : ℕ} (F u : EuclideanSpace ℝ (Fin n))
    (α : ℝ) {j₀ k₀ : Fin n} (hjk : j₀ ≠ k₀) :
    (focusQuadricPoly F u α).coeff (Finsupp.single j₀ 1 + Finsupp.single k₀ 1) =
      -2 * u j₀ * u k₀ := by
  let m := Finsupp.single j₀ 1 + Finsupp.single k₀ 1
  have hm_deg : ∑ i ∈ m.support, m i = 2 := by
    rw [support_single_add_single, Finset.sum_pair hjk]; simp [m, hjk.symm]
  rw [coeff_focusQuadricPoly_degree_two F u α hm_deg]
  have h1 : ∑ j : Fin n, (MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) ℝ).coeff m = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [MvPolynomial.coeff_X_pow, ite_eq_right_iff]; intro heq
    have hval := congrArg (fun f : Fin n →₀ ℕ ↦ f j₀) heq
    simp only [m, Finsupp.add_apply, Finsupp.single_apply] at hval
    by_cases hj : j = j₀ <;> simp [hj, hjk.symm] at hval
  have hterm : ∀ j k : Fin n,
      Finsupp.single j 1 + Finsupp.single k 1 = m ↔
        (j = j₀ ∧ k = k₀) ∨ (j = k₀ ∧ k = j₀) := by
    refine fun j k ↦ ⟨fun heq ↦ ?_,
      fun h ↦ h.elim (by rintro ⟨rfl, rfl⟩; rfl) (by rintro ⟨rfl, rfl⟩; exact add_comm _ _)⟩
    have hj := congrArg (fun f : Fin n →₀ ℕ ↦ f j) heq
    have hk := congrArg (fun f : Fin n →₀ ℕ ↦ f k) heq
    simp only [m, Finsupp.add_apply, Finsupp.single_apply] at hj hk
    by_cases h1j : j₀ = j <;> by_cases h2j : k₀ = j <;>
      by_cases h1k : j₀ = k <;> by_cases h2k : k₀ = k <;> simp_all [eq_comm]
  have hinner : ∀ j : Fin n,
      ∑ k : Fin n, u j * u k * (if (j = j₀ ∧ k = k₀) ∨ (j = k₀ ∧ k = j₀) then 1 else 0) =
        (if j = j₀ then u j₀ * u k₀ else 0) + (if j = k₀ then u k₀ * u j₀ else 0) := by
    intro j
    by_cases hj1 : j = j₀
    · subst hj1; simp [hjk]
    · by_cases hj2 : j = k₀
      · subst hj2; simp [hj1]
      · simp [hj1, hj2]
  have h2 :
      ∑ j : Fin n, ∑ k : Fin n, u j * u k *
          ((MvPolynomial.X j * MvPolynomial.X k : MvPolynomial (Fin n) ℝ).coeff m) =
        2 * u j₀ * u k₀ := by
    simp_rw [coeff_X_mul_X, hterm, hinner, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rw [h1, h2]; ring

/-- For `2 ≤ n`, `focusQuadricPoly F u α` always has total degree `2`. -/
theorem focusQuadricPoly_totalDegree {n : ℕ} (hn : 2 ≤ n)
    (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) : (focusQuadricPoly F u α).totalDegree = 2 := by
  refine le_antisymm (focusQuadricPoly_totalDegree_le F u α) ?_
  have hsq2 : ∀ i : Fin n, 1 - u i ^ 2 ≠ 0 → 2 ≤ (focusQuadricPoly F u α).totalDegree := by
    intro i hi
    have hmem : Finsupp.single i 2 ∈ (focusQuadricPoly F u α).support := by
      rw [MvPolynomial.mem_support_iff, focusQuadricPoly_coeff_single_two]; exact hi
    simpa [Finsupp.sum_single_index] using MvPolynomial.le_totalDegree hmem
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, hn⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases hu0 : 1 - u i₀ ^ 2 ≠ 0
  · exact hsq2 i₀ hu0
  · by_cases hu1 : 1 - u i₁ ^ 2 ≠ 0
    · exact hsq2 i₁ hu1
    · push Not at hu0 hu1
      have h0_sq : u i₀ ^ 2 = 1 := by linarith
      have h1_sq : u i₁ ^ 2 = 1 := by linarith
      let m := Finsupp.single i₀ 1 + Finsupp.single i₁ 1
      have hmem : m ∈ (focusQuadricPoly F u α).support := by
        rw [MvPolynomial.mem_support_iff, focusQuadricPoly_coeff_single_add_single F u α h01]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (fun h ↦ by simp [h] at h0_sq))
          (fun h ↦ by simp [h] at h1_sq)
      have hle := MvPolynomial.le_totalDegree hmem
      have hsum : (m.sum fun _ e ↦ e) = 2 := by
        rw [Finsupp.sum, support_single_add_single, Finset.sum_pair h01]; simp [m, h01.symm]
      omega

/-- Every `focusQuadricSet F u α` in dimension `n ≥ 2` is an algebraic quadric of degree `2`. -/
theorem focusQuadric_eq_zero_quadric {n : ℕ} (hn : 2 ≤ n)
    (F u : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    IsAlgebraicQuadric (focusQuadricSet F u α) :=
  ⟨focusQuadricPoly F u α, focusQuadricPoly_totalDegree hn F u α,
    (focusQuadricPoly_zero_locus F u α).symm⟩

/-- Every `FocusQuadric n` has point set defined by a degree-`2` polynomial. -/
theorem FocusQuadric.isAlgebraicQuadric {n : ℕ} (Q : FocusQuadric n) :
    IsAlgebraicQuadric Q.pointSet := by
  have hn : 2 ≤ n := Q.two_le_dim
  induction Q using FocusQuadric.ind with
  | h F u α hnc => exact focusQuadric_eq_zero_quadric hn F u α

end

end Papers.arxiv_2310_09261
