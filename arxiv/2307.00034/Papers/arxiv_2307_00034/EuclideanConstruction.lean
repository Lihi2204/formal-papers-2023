module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios N. Zachos, "A fundamental
   property of the Fermat-Torricelli point for tetrahedra in the three dimensional Euclidean
   Space", arXiv:2307.00034 (arXiv:2307.00034v1), https://arxiv.org/abs/2307.00034. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_00034.FermatPoint
public import PaperLib.FieldTheory.Galois.TranscendentalBaseChange
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Three-Dimensional Euclidean Constructions and Wantzel's Quadratic-Tower Obstruction

This module formalizes genuine three-dimensional straightedge-and-compass (Euclidean)
constructions in $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), establishes coordinate-free
rigid-motion invariance and a positive benchmark construction for edge midpoints of arbitrary
tetrahedra, and proves the 3D Wantzel quadratic-tower obstruction theorem bounding coordinate
extension degrees over $\mathbb{Q}$ by powers of $2$.

## Main declarations

* `Papers.arxiv_2307_00034.rulerLine3`, `Papers.arxiv_2307_00034.rulerPlane3`,
  `Papers.arxiv_2307_00034.compassSphere3`, `Papers.arxiv_2307_00034.compassCircle3`,
  `Papers.arxiv_2307_00034.IsEuclideanLocus`,
  `Papers.arxiv_2307_00034.ConstructibleInSteps`,
  `Papers.arxiv_2307_00034.IsEuclideanConstructible`:
  lines, planes, spheres, circles, finite-intersection construction steps, and constructibility in
  $\mathbb{R}^3$.
* `Papers.arxiv_2307_00034.isEuclideanConstructible_image_iff`:
  coordinate-free invariance of 3D Euclidean constructibility under global affine isometries.
* `Papers.arxiv_2307_00034.isEuclideanConstructible_midpoint_tetrahedron`:
  every edge midpoint of every tetrahedron in $\mathbb{R}^3$ is Euclidean constructible from its
  vertices in three steps.
* `Papers.arxiv_2307_00034.CoordsInField`,
  `Papers.arxiv_2307_00034.exists_sq_mem_coordsInField_of_step`,
  `Papers.arxiv_2307_00034.exists_isQuadraticTower_of_isEuclideanConstructible`,
  `Papers.arxiv_2307_00034.isQuadraticallySolvable_coord_of_isEuclideanConstructible`,
  `Papers.arxiv_2307_00034.exists_finrank_dvd_two_pow_of_isEuclideanConstructible`:
  one-step quadratic field extension lemma, quadratic tower theorem, and $2$-power degree
  obstruction for coordinates of Euclidean constructible points in $\mathbb{R}^3$.

## Source correspondence

* `main.tex` (`arXiv:2307.00034v1`), Section 3:
  - Underlying framework for Euclidean constructions in $\mathbb{R}^3$ and degree-of-extension
    obstructions cited for `\label{unsolvabilityFTtetrahedron}`.

## Formalization Notes

None.
-/

@[expose] public section

open Metric Set
open scoped Affine IntermediateField RealInnerProductSpace

namespace Papers.arxiv_2307_00034

/-! ### 1. Loci and Inductive Euclidean Constructibility in $\mathbb{R}^3$ -/

/-- The 3D straightedge line through `p` and `q`, defined as `affineSpan ℝ {p, q}` in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def rulerLine3 (p q : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 3)))

/-- Definitional unfolding of `rulerLine3`. -/
theorem rulerLine3_def (p q : EuclideanSpace ℝ (Fin 3)) :
    rulerLine3 p q = affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 3))) := rfl

/-- The first defining point lies on `rulerLine3 p q`. -/
@[simp] theorem left_mem_rulerLine3 (p q : EuclideanSpace ℝ (Fin 3)) : p ∈ rulerLine3 p q :=
  left_mem_affineSpan_pair ℝ p q

/-- The second defining point lies on `rulerLine3 p q`. -/
@[simp] theorem right_mem_rulerLine3 (p q : EuclideanSpace ℝ (Fin 3)) : q ∈ rulerLine3 p q :=
  right_mem_affineSpan_pair ℝ p q

/-- Symmetry of `rulerLine3` in its two defining points. -/
theorem rulerLine3_symm (p q : EuclideanSpace ℝ (Fin 3)) : rulerLine3 p q = rulerLine3 q p := by
  rw [rulerLine3_def, rulerLine3_def, Set.pair_comm]

/-- Parametric characterization of `rulerLine3 p q`. -/
theorem mem_rulerLine3_iff (p q x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ rulerLine3 p q ↔ ∃ t : ℝ, x = AffineMap.lineMap p q t := by
  simpa [rulerLine3_def, eq_comm] using
    (mem_affineSpan_pair_iff_exists_lineMap_eq (k := ℝ) (p := x) (p₁ := p) (p₂ := q))

/-- The 3D plane spanned by `p`, `q`, `r`, defined as `affineSpan ℝ {p, q, r}` in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def rulerPlane3 (p q r : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  affineSpan ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3)))

/-- Definitional unfolding of `rulerPlane3`. -/
theorem rulerPlane3_def (p q r : EuclideanSpace ℝ (Fin 3)) :
    rulerPlane3 p q r = affineSpan ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3))) := rfl

/-- The first defining point lies on `rulerPlane3 p q r`. -/
@[simp] theorem left_mem_rulerPlane3 (p q r : EuclideanSpace ℝ (Fin 3)) : p ∈ rulerPlane3 p q r :=
  subset_affineSpan ℝ _ (Set.mem_insert p _)

/-- The second defining point lies on `rulerPlane3 p q r`. -/
@[simp] theorem mid_mem_rulerPlane3 (p q r : EuclideanSpace ℝ (Fin 3)) : q ∈ rulerPlane3 p q r :=
  subset_affineSpan ℝ _ (Set.mem_insert_of_mem p (Set.mem_insert q _))

/-- The third defining point lies on `rulerPlane3 p q r`. -/
@[simp] theorem right_mem_rulerPlane3 (p q r : EuclideanSpace ℝ (Fin 3)) : r ∈ rulerPlane3 p q r :=
  subset_affineSpan ℝ _ (Set.mem_insert_of_mem p (Set.mem_insert_of_mem q (Set.mem_singleton r)))

/-- The 3D compass sphere centered at `c` with radius `dist a b`. -/
noncomputable def compassSphere3 (c a b : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere c (dist a b)

/-- Definitional unfolding of `compassSphere3`. -/
theorem compassSphere3_def (c a b : EuclideanSpace ℝ (Fin 3)) :
    compassSphere3 c a b = Metric.sphere c (dist a b) := rfl

/-- Distance characterization of membership in `compassSphere3`. -/
@[simp, grind =] theorem mem_compassSphere3_iff {c a b x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ compassSphere3 c a b ↔ dist x c = dist a b := Metric.mem_sphere

/-- Squared-distance characterization of membership in `compassSphere3`. -/
theorem mem_compassSphere3_iff_dist_sq {c a b x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ compassSphere3 c a b ↔ dist x c ^ 2 = dist a b ^ 2 := by
  rw [mem_compassSphere3_iff, sq_eq_sq₀ dist_nonneg dist_nonneg]

/-- The 3D compass circle obtained by intersecting `rulerPlane3 p q r` with
`compassSphere3 c a b`. -/
noncomputable def compassCircle3 (p q r c a b : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) := rulerPlane3 p q r ∩ compassSphere3 c a b

/-- Definitional unfolding of `compassCircle3`. -/
theorem compassCircle3_def (p q r c a b : EuclideanSpace ℝ (Fin 3)) :
    compassCircle3 p q r c a b = rulerPlane3 p q r ∩ compassSphere3 c a b := rfl

/-- Characterization of membership in `compassCircle3`. -/
@[simp, grind =] theorem mem_compassCircle3_iff {p q r c a b x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ compassCircle3 p q r c a b ↔ x ∈ rulerPlane3 p q r ∧ dist x c = dist a b := by
  simp [compassCircle3_def]

/-- Admissible 3D straightedge-and-compass loci generated by a point set `S`: non-degenerate
lines, planes, spheres, and coplanar circles. -/
def IsEuclideanLocus (S L : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L = rulerLine3 p q) ∨
    (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
      ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3))) ∧ L = rulerPlane3 p q r) ∨
    (∃ c ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ L = compassSphere3 c a b) ∨
    (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, ∃ c ∈ S, ∃ a ∈ S, ∃ b ∈ S,
      ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        a ≠ b ∧ L = compassCircle3 p q r c a b)

/-- Definitional unfolding of `IsEuclideanLocus`. -/
theorem isEuclideanLocus_def (S L : Set (EuclideanSpace ℝ (Fin 3))) :
    IsEuclideanLocus S L =
      ((∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L = rulerLine3 p q) ∨
        (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
          ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3))) ∧ L = rulerPlane3 p q r) ∨
        (∃ c ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ L = compassSphere3 c a b) ∨
        (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, ∃ c ∈ S, ∃ a ∈ S, ∃ b ∈ S,
          ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3))) ∧
            a ≠ b ∧ L = compassCircle3 p q r c a b)) := rfl

/-- Characterization of `IsEuclideanLocus`. -/
@[simp, grind =] theorem isEuclideanLocus_iff (S L : Set (EuclideanSpace ℝ (Fin 3))) :
    IsEuclideanLocus S L ↔
      (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L = rulerLine3 p q) ∨
        (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S,
          ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3))) ∧ L = rulerPlane3 p q r) ∨
        (∃ c ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ L = compassSphere3 c a b) ∨
        (∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, ∃ c ∈ S, ∃ a ∈ S, ∃ b ∈ S,
          ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3))) ∧
            a ≠ b ∧ L = compassCircle3 p q r c a b) := Iff.rfl

/-- Enlarging the base point set preserves `IsEuclideanLocus`. -/
theorem IsEuclideanLocus.mono {S₁ S₂ L : Set (EuclideanSpace ℝ (Fin 3))} (hS : S₁ ⊆ S₂)
    (hL : IsEuclideanLocus S₁ L) : IsEuclideanLocus S₂ L := by
  rcases hL with ⟨p, hp, q, hq, hpq, rfl⟩ | ⟨p, hp, q, hq, r, hr, hnc, rfl⟩ |
    ⟨c, hc, a, ha, b, hb, hab, rfl⟩ |
    ⟨p, hp, q, hq, r, hr, c, hc, a, ha, b, hb, hnc, hab, rfl⟩
  · exact Or.inl ⟨p, hS hp, q, hS hq, hpq, rfl⟩
  · exact Or.inr (Or.inl ⟨p, hS hp, q, hS hq, r, hS hr, hnc, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hS hc, a, hS ha, b, hS hb, hab, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨p, hS hp, q, hS hq, r, hS hr, c, hS hc, a, hS ha, b, hS hb, hnc, hab, rfl⟩))

/-- `ConstructibleInSteps S₀ k S` holds when `S` is obtained from `S₀` in `k` steps, each step
adjoining one point `x` lying in a finite intersection `⋂ L ∈ F, L` of admissible loci from the
current point set. -/
inductive ConstructibleInSteps (S₀ : Set (EuclideanSpace ℝ (Fin 3))) :
    ℕ → Set (EuclideanSpace ℝ (Fin 3)) → Prop
  | zero : ConstructibleInSteps S₀ 0 S₀
  | step {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin 3))}
      (hS : ConstructibleInSteps S₀ k S) (F : Finset (Set (EuclideanSpace ℝ (Fin 3))))
      (hFn : F.Nonempty) (hFl : ∀ L ∈ F, IsEuclideanLocus S L) (hFf : (⋂ L ∈ F, L).Finite)
      {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ⋂ L ∈ F, L) :
      ConstructibleInSteps S₀ (k + 1) (insert x S)

/-- Every intermediate point set reachable via `ConstructibleInSteps S₀ k S` contains `S₀`. -/
theorem subset_of_constructibleInSteps {S₀ : Set (EuclideanSpace ℝ (Fin 3))} {k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin 3))} (h : ConstructibleInSteps S₀ k S) : S₀ ⊆ S := by
  induction h with
  | zero => exact Subset.rfl
  | step _ _ _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

private lemma constructibleInSteps_mono_base {S₀ S₁ : Set (EuclideanSpace ℝ (Fin 3))} {k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hSub : S₀ ⊆ S₁) (h : ConstructibleInSteps S₀ k S) :
    ∃ T : Set (EuclideanSpace ℝ (Fin 3)), ConstructibleInSteps S₁ k T ∧ S ⊆ T := by
  induction h with
  | zero => exact ⟨S₁, .zero, hSub⟩
  | @step m Sm hSm F hFn hFl hFf x hx ih =>
    obtain ⟨Tm, hTm, hST⟩ := ih
    exact ⟨insert x Tm, .step hTm F hFn (fun L hL ↦ (hFl L hL).mono hST) hFf hx,
      Set.insert_subset_insert hST⟩

/-- A point `x ∈ ℝ³` is Euclidean constructible from `S₀` if it lies in some point set reachable
from `S₀` in finitely many 3D ruler-and-compass steps. -/
def IsEuclideanConstructible (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ k : ℕ, ∃ S : Set (EuclideanSpace ℝ (Fin 3)), ConstructibleInSteps S₀ k S ∧ x ∈ S

/-- Definitional unfolding of `IsEuclideanConstructible`. -/
theorem isEuclideanConstructible_def (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : IsEuclideanConstructible S₀ x =
      (∃ k : ℕ, ∃ S : Set (EuclideanSpace ℝ (Fin 3)), ConstructibleInSteps S₀ k S ∧ x ∈ S) := rfl

/-- Characterization of `IsEuclideanConstructible`. -/
@[simp, grind =] theorem isEuclideanConstructible_iff (S₀ : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : IsEuclideanConstructible S₀ x ↔
      ∃ k : ℕ, ∃ S : Set (EuclideanSpace ℝ (Fin 3)), ConstructibleInSteps S₀ k S ∧ x ∈ S := Iff.rfl

/-- Every point already in `S₀` is Euclidean constructible from `S₀`. -/
theorem isEuclideanConstructible_of_mem {S₀ : Set (EuclideanSpace ℝ (Fin 3))}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ S₀) : IsEuclideanConstructible S₀ x :=
  ⟨0, S₀, .zero, hx⟩

/-- Monotonicity of `IsEuclideanConstructible` in the base set `S₀`. -/
theorem IsEuclideanConstructible.mono {S₀ S₁ : Set (EuclideanSpace ℝ (Fin 3))}
    {x : EuclideanSpace ℝ (Fin 3)} (hS : S₀ ⊆ S₁) (hx : IsEuclideanConstructible S₀ x) :
    IsEuclideanConstructible S₁ x := by
  obtain ⟨k, S, hk, hxS⟩ := hx; obtain ⟨T, hT, hST⟩ := constructibleInSteps_mono_base hS hk
  exact ⟨k, T, hT, hST hxS⟩

/-! ### 2. Coordinate-Free Euclidean Rigid-Motion Invariance -/

private lemma rulerLine3_image (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p q : EuclideanSpace ℝ (Fin 3)) : f '' rulerLine3 p q = rulerLine3 (f p) (f q) := by
  rw [rulerLine3_def, rulerLine3_def]
  change (f.toAffineMap '' (affineSpan ℝ ({p, q} : Set _))) = affineSpan ℝ ({f p, f q} : Set _)
  rw [← AffineSubspace.coe_map, AffineSubspace.map_span]; congr 1; ext y; simp

private lemma rulerPlane3_image (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p q r : EuclideanSpace ℝ (Fin 3)) :
    f '' rulerPlane3 p q r = rulerPlane3 (f p) (f q) (f r) := by
  rw [rulerPlane3_def, rulerPlane3_def]
  change (f.toAffineMap '' (affineSpan ℝ ({p, q, r} : Set _))) =
    affineSpan ℝ ({f p, f q, f r} : Set _)
  rw [← AffineSubspace.coe_map, AffineSubspace.map_span]; congr 1; ext y; simp

private lemma compassSphere3_image (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    (c a b : EuclideanSpace ℝ (Fin 3)) :
    f '' compassSphere3 c a b = compassSphere3 (f c) (f a) (f b) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; rw [mem_compassSphere3_iff] at hx ⊢; simpa [f.dist_map] using hx
  · intro hy; refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    rw [mem_compassSphere3_iff] at hy ⊢; rw [← f.dist_map (f.symm y) c, f.apply_symm_apply]
    simpa [f.dist_map] using hy

private lemma collinear_image (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hs ⊢
  obtain ⟨p₀, v, hv⟩ := hs
  refine ⟨f p₀, f.linearIsometryEquiv v, ?_⟩
  rintro y ⟨x, hx, rfl⟩; obtain ⟨t, rfl⟩ := hv x hx
  exact ⟨t, by change f (t • v +ᵥ p₀) = _; rw [f.map_vadd, map_smul]⟩

private lemma not_collinear_triple_image
    (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    {p q r : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ¬ Collinear ℝ ({f p, f q, f r} : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hcol; apply hnc
  have him : f.symm '' ({f p, f q, f r} : Set (EuclideanSpace ℝ (Fin 3))) = {p, q, r} := by
    ext x; simp
  simpa [him] using collinear_image f.symm hcol

private lemma isEuclideanLocus_image
    (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    {S L : Set (EuclideanSpace ℝ (Fin 3))} (hL : IsEuclideanLocus S L) :
    IsEuclideanLocus (f '' S) (f '' L) := by
  rcases hL with ⟨p, hp, q, hq, hpq, rfl⟩ | ⟨p, hp, q, hq, r, hr, hnc, rfl⟩ |
    ⟨c, hc, a, ha, b, hb, hab, rfl⟩ |
    ⟨p, hp, q, hq, r, hr, c, hc, a, ha, b, hb, hnc, hab, rfl⟩
  · exact Or.inl ⟨f p, Set.mem_image_of_mem f hp, f q, Set.mem_image_of_mem f hq,
      f.injective.ne hpq, rulerLine3_image f p q⟩
  · exact Or.inr (Or.inl ⟨f p, Set.mem_image_of_mem f hp, f q, Set.mem_image_of_mem f hq,
      f r, Set.mem_image_of_mem f hr, not_collinear_triple_image f hnc, rulerPlane3_image f p q r⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨f c, Set.mem_image_of_mem f hc, f a, Set.mem_image_of_mem f ha,
      f b, Set.mem_image_of_mem f hb, f.injective.ne hab, compassSphere3_image f c a b⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨f p, Set.mem_image_of_mem f hp, f q, Set.mem_image_of_mem f hq,
        f r, Set.mem_image_of_mem f hr, f c, Set.mem_image_of_mem f hc,
        f a, Set.mem_image_of_mem f ha, f b, Set.mem_image_of_mem f hb,
        not_collinear_triple_image f hnc, f.injective.ne hab,
        by rw [compassCircle3_def, compassCircle3_def, Set.image_inter f.injective,
          rulerPlane3_image, compassSphere3_image]⟩))

private lemma constructibleInSteps_image
    (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    {S₀ : Set (EuclideanSpace ℝ (Fin 3))} {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ConstructibleInSteps S₀ k S) : ConstructibleInSteps (f '' S₀) k (f '' S) := by
  classical
  induction h with
  | zero => exact .zero
  | @step m Sm hSm F hFn hFl hFf x hx ih =>
    let F' : Finset (Set (EuclideanSpace ℝ (Fin 3))) := F.image (fun L ↦ f '' L)
    have hFl' : ∀ L' ∈ F', IsEuclideanLocus (f '' Sm) L' := by
      intro L' hL'; obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
      exact isEuclideanLocus_image f (hFl L hL)
    have hinter : (⋂ L' ∈ F', L') = f '' (⋂ L ∈ F, L) := by
      ext y; rw [Set.mem_iInter₂, Set.mem_image]; constructor
      · intro hy; refine ⟨f.symm y, Set.mem_iInter₂.mpr fun L hL ↦ ?_, f.apply_symm_apply y⟩
        obtain ⟨z, hz, hzy⟩ := hy (f '' L) (Finset.mem_image_of_mem _ hL)
        have hzx : z = f.symm y := f.injective (by rw [hzy, f.apply_symm_apply])
        rwa [← hzx]
      · rintro ⟨z, hz, rfl⟩ L' hL'
        obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
        exact Set.mem_image_of_mem f (Set.mem_iInter₂.mp hz L hL)
    rw [Set.image_insert_eq]
    exact .step ih F' (hFn.image _) hFl' (hinter ▸ hFf.image f)
      (hinter ▸ Set.mem_image_of_mem f hx)

/-- **Euclidean rigid-motion invariance**: constructibility in $\mathbb{R}^3$ is preserved and
reflected by every global affine isometry equivalence. -/
theorem isEuclideanConstructible_image_iff
    (f : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    (S₀ : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)) :
    IsEuclideanConstructible (f '' S₀) (f x) ↔ IsEuclideanConstructible S₀ x := by
  constructor
  · rintro ⟨k, S, hS, hx⟩
    have hsym := constructibleInSteps_image f.symm hS
    have him : f.symm '' (f '' S₀) = S₀ := by ext y; simp
    exact ⟨k, f.symm '' S, him ▸ hsym, ⟨f x, hx, f.symm_apply_apply x⟩⟩
  · rintro ⟨k, S, hS, hx⟩
    exact ⟨k, f '' S, constructibleInSteps_image f hS, Set.mem_image_of_mem f hx⟩

/-! ### 3. Positive Benchmark: Midpoints of Tetrahedron Edges -/

private lemma norm_add_sq_of_inner_eq_zero {a b : EuclideanSpace ℝ (Fin 3)} (hab : ⟪a, b⟫ = 0) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, hab, hba,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring

private lemma exists_third_index_fin4 {i j : Fin 4} (hij : i ≠ j) :
    ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by revert i j hij; decide

private lemma vectorSpan_triple_eq_span_pair (p q r : EuclideanSpace ℝ (Fin 3)) :
    vectorSpan ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3))) =
      Submodule.span ℝ ({q - p, r - p} : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def]; refine Submodule.span_le.mpr ?_
    rintro v ⟨x, hx, y, hy, rfl⟩
    change x - y ∈ Submodule.span ℝ ({q - p, r - p} : Set _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    have hqp : q - p ∈ Submodule.span ℝ ({q - p, r - p} : Set _) :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hrp : r - p ∈ Submodule.span ℝ ({q - p, r - p} : Set _) :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rcases hx with hxp | hxq | hxr <;> rcases hy with hyp | hyq | hyr
    · rw [hxp, hyp, sub_self]; exact Submodule.zero_mem _
    · rw [hxp, hyq, show p - q = -(q - p) by abel]; exact Submodule.neg_mem _ hqp
    · rw [hxp, hyr, show p - r = -(r - p) by abel]; exact Submodule.neg_mem _ hrp
    · rw [hxq, hyp]; exact hqp
    · rw [hxq, hyq, sub_self]; exact Submodule.zero_mem _
    · rw [hxq, hyr, show q - r = (q - p) - (r - p) by abel]; exact Submodule.sub_mem _ hqp hrp
    · rw [hxr, hyp]; exact hrp
    · rw [hxr, hyq, show r - q = (r - p) - (q - p) by abel]; exact Submodule.sub_mem _ hrp hqp
    · rw [hxr, hyr, sub_self]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]; rintro v (rfl | rfl)
    · exact vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert _ _)
    · exact vsub_mem_vectorSpan ℝ
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Set.mem_insert _ _)

private lemma ne_of_not_collinear_triple {p q r : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3)))) : p ≠ q := by
  intro hpq; rw [hpq] at hnc; apply hnc
  have hpair : ({q, q, r} : Set (EuclideanSpace ℝ (Fin 3))) = {q, r} := by ext x; simp
  rw [hpair]; exact collinear_pair ℝ q r

private lemma perp_component_ne_zero_of_not_collinear {p q r : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3)))) :
    (r - p) - ⟪(dist p q)⁻¹ • (q - p), r - p⟫ • ((dist p q)⁻¹ • (q - p)) ≠ 0 := by
  intro hw; apply hnc; rw [collinear_iff_exists_forall_eq_smul_vadd]; refine ⟨p, q - p, ?_⟩
  let c : ℝ := ⟪(dist p q)⁻¹ • (q - p), r - p⟫ * (dist p q)⁻¹
  have hw' : r - p = c • (q - p) := by
    simpa [c, smul_smul, mul_comm] using sub_eq_zero.mp hw
  rintro x (rfl | rfl | hxr)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨c, by rw [hxr, vadd_eq_add, ← hw']; abel⟩

private lemma constructible_midpoint_of_not_collinear
    {S₀ : Set (EuclideanSpace ℝ (Fin 3))} {p q r : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ S₀) (hq : q ∈ S₀) (hr : r ∈ S₀)
    (hnc : ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3)))) :
    IsEuclideanConstructible S₀ (midpoint ℝ p q) := by
  have hpq : p ≠ q := ne_of_not_collinear_triple hnc
  have hd_pos : 0 < dist p q := dist_pos.mpr hpq
  let d : ℝ := dist p q
  let e₁ : EuclideanSpace ℝ (Fin 3) := d⁻¹ • (q - p)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), norm_sub_rev, ← dist_eq_norm,
      inv_mul_cancel₀ hd_pos.ne']
  have hqp : q - p = d • e₁ := by
    dsimp [e₁]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
  let w : EuclideanSpace ℝ (Fin 3) := (r - p) - ⟪e₁, r - p⟫ • e₁
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (perp_component_ne_zero_of_not_collinear hnc)
  let e₂ : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have he₁₂ : ⟪e₁, e₂⟫ = 0 := by
    have hew : ⟪e₁, w⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm, one_pow,
        mul_one, sub_self]
    rw [real_inner_smul_right, hew, mul_zero]
  have hpl_eq : ∀ y : EuclideanSpace ℝ (Fin 3),
      y ∈ rulerPlane3 p q r ↔ ∃ a b : ℝ, y - p = a • e₁ + b • e₂ := by
    intro y; constructor
    · intro hy
      have hv : y -ᵥ p ∈ vectorSpan ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [← direction_affineSpan]
        exact AffineSubspace.vsub_mem_direction hy (left_mem_rulerPlane3 p q r)
      rw [vectorSpan_triple_eq_span_pair, Submodule.mem_span_pair] at hv
      obtain ⟨c₁, c₂, hc⟩ := hv
      refine ⟨c₁ * d + c₂ * ⟪e₁, r - p⟫, c₂ * ‖w‖, ?_⟩
      have hrp : r - p = ‖w‖ • e₂ + ⟪e₁, r - p⟫ • e₁ := by
        have hwe : ‖w‖ • e₂ = w := by
          dsimp [e₂]; rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
        rw [hwe]; simp [w]
      rw [← vsub_eq_sub, ← hc, hqp]
      conv_lhs => rw [hrp]
      module
    · rintro ⟨a, b, hab⟩
      have hmem₁ : e₁ ∈ vectorSpan ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [vectorSpan_triple_eq_span_pair]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
      have hmem₂ : e₂ ∈ vectorSpan ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [vectorSpan_triple_eq_span_pair]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
            (Submodule.subset_span (Set.mem_insert _ _)))))
      have hdir : y -ᵥ p ∈
          (affineSpan ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3)))).direction := by
        rw [direction_affineSpan, vsub_eq_sub, hab]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmem₁) (Submodule.smul_mem _ _ hmem₂)
      simpa [rulerPlane3_def] using
        AffineSubspace.vadd_mem_of_mem_direction hdir (left_mem_rulerPlane3 p q r)
  have hnorm_ab : ∀ a b : ℝ, ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    have h0 : ⟪a • e₁, b • e₂⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, he₁₂, mul_zero, mul_zero]
    rw [norm_add_sq_of_inner_eq_zero h0, norm_smul a e₁, norm_smul b e₂, he₁_norm, he₂_norm,
      mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  let m : EuclideanSpace ℝ (Fin 3) := midpoint ℝ p q
  have hm_sub : m - p = (d / 2) • e₁ := by
    have hmid : m - p = (2⁻¹ : ℝ) • (q - p) := by simp [m, midpoint_eq_smul_add]; module
    rw [hmid, hqp, smul_smul]; ring_nf
  have h_sphere_mem : ∀ s' : ℝ, s' ^ 2 = 3 / 4 * d ^ 2 →
      m + s' • e₂ ∈ rulerPlane3 p q r ∩ compassSphere3 p p q ∩ compassSphere3 q p q := by
    intro s' hs'
    have hsubp : (m + s' • e₂) - p = (d / 2) • e₁ + s' • e₂ := by
      calc (m + s' • e₂) - p = (m - p) + s' • e₂ := by abel
        _ = (d / 2) • e₁ + s' • e₂ := by rw [hm_sub]
    have hsubq : (m + s' • e₂) - q = (d / 2 - d) • e₁ + s' • e₂ := by
      calc (m + s' • e₂) - q = ((m + s' • e₂) - p) - (q - p) := by abel
        _ = ((d / 2) • e₁ + s' • e₂) - d • e₁ := by rw [hsubp, hqp]
        _ = (d / 2 - d) • e₁ + s' • e₂ := by module
    refine ⟨⟨(hpl_eq _).mpr ⟨d / 2, s', hsubp⟩, ?_⟩, ?_⟩
    · rw [mem_compassSphere3_iff_dist_sq, dist_eq_norm, dist_eq_norm, hsubp, hnorm_ab, hs',
        ← dist_eq_norm]; change (d / 2) ^ 2 + 3 / 4 * d ^ 2 = d ^ 2; ring
    · rw [mem_compassSphere3_iff_dist_sq, dist_eq_norm, dist_eq_norm, hsubq, hnorm_ab, hs',
        ← dist_eq_norm]; change (d / 2 - d) ^ 2 + 3 / 4 * d ^ 2 = d ^ 2; ring
  let h : ℝ := Real.sqrt 3 / 2 * d
  have hh_sq : h ^ 2 = 3 / 4 * d ^ 2 := by
    dsimp [h]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  let u₁ : EuclideanSpace ℝ (Fin 3) := m + h • e₂
  let u₂ : EuclideanSpace ℝ (Fin 3) := m + (-h) • e₂
  have hinter_sub :
      rulerPlane3 p q r ∩ compassSphere3 p p q ∩ compassSphere3 q p q ⊆ ({u₁, u₂} : Set _) := by
    intro y hy; obtain ⟨⟨hyP, hyp⟩, hyq⟩ := hy; obtain ⟨a, b, hyab⟩ := (hpl_eq y).mp hyP
    rw [mem_compassSphere3_iff_dist_sq, dist_eq_norm, dist_eq_norm, hyab, hnorm_ab,
      ← dist_eq_norm] at hyp
    rw [mem_compassSphere3_iff_dist_sq, dist_eq_norm, dist_eq_norm] at hyq
    have hyq_eq : y - q = (a - d) • e₁ + b • e₂ := by
      calc y - q = (y - p) - (q - p) := by abel
        _ = (a • e₁ + b • e₂) - d • e₁ := by rw [hyab, hqp]
        _ = (a - d) • e₁ + b • e₂ := by module
    rw [hyq_eq, hnorm_ab, ← dist_eq_norm] at hyq
    have ha_eq : a = d / 2 := by
      have hdiff : d * (2 * a - d) = 0 := by
        change a ^ 2 + b ^ 2 = d ^ 2 at hyp; change (a - d) ^ 2 + b ^ 2 = d ^ 2 at hyq
        linear_combination hyp - hyq
      linarith [(mul_eq_zero.mp hdiff).resolve_left hd_pos.ne']
    have hb_sq : b ^ 2 = h ^ 2 := by
      change a ^ 2 + b ^ 2 = d ^ 2 at hyp; have ha2 : a ^ 2 = (d / 2) ^ 2 := by rw [ha_eq]
      rw [hh_sq]; linear_combination hyp - ha2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb_sq with hbh | hbh
    · left; rw [← sub_eq_zero]
      calc y - u₁ = (y - p) - ((m - p) + h • e₂) := by simp only [u₁]; abel
        _ = (a • e₁ + b • e₂) - ((d / 2) • e₁ + h • e₂) := by rw [hyab, hm_sub]
        _ = 0 := by rw [ha_eq, hbh]; abel
    · right; rw [← sub_eq_zero]
      calc y - u₂ = (y - p) - ((m - p) + (-h) • e₂) := by simp only [u₂]; abel
        _ = (a • e₁ + b • e₂) - ((d / 2) • e₁ + (-h) • e₂) := by rw [hyab, hm_sub]
        _ = 0 := by rw [ha_eq, hbh]; abel
  let F₁ : Finset (Set (EuclideanSpace ℝ (Fin 3))) :=
    {rulerPlane3 p q r, compassSphere3 p p q, compassSphere3 q p q}
  have hF₁_l : ∀ L ∈ F₁, IsEuclideanLocus S₀ L := by
    intro L hL; simp only [F₁, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨p, hp, q, hq, r, hr, hnc, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, hp, p, hp, q, hq, hpq, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨q, hq, p, hp, q, hq, hpq, rfl⟩))
  have hF₁_eq :
      (⋂ L ∈ F₁, L) = rulerPlane3 p q r ∩ compassSphere3 p p q ∩ compassSphere3 q p q := by
    ext y
    simp only [F₁, Set.mem_iInter₂, Finset.mem_insert, Finset.mem_singleton, Set.mem_inter_iff]
    exact ⟨fun hy ↦ ⟨⟨hy _ (Or.inl rfl), hy _ (Or.inr (Or.inl rfl))⟩, hy _ (Or.inr (Or.inr rfl))⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ L hL ↦ by rcases hL with rfl | rfl | rfl <;> assumption⟩
  have hF₁_fin : (⋂ L ∈ F₁, L).Finite :=
    hF₁_eq ▸ ((Set.finite_singleton u₂).insert u₁).subset hinter_sub
  have hstep1 : ConstructibleInSteps S₀ 1 (insert u₁ S₀) :=
    .step .zero F₁ ⟨rulerPlane3 p q r, Finset.mem_insert_self _ _⟩ hF₁_l hF₁_fin
      (hF₁_eq ▸ h_sphere_mem h hh_sq)
  have hstep2 : ConstructibleInSteps S₀ 2 (insert u₂ (insert u₁ S₀)) :=
    .step hstep1 F₁ ⟨rulerPlane3 p q r, Finset.mem_insert_self _ _⟩
      (fun L hL ↦ (hF₁_l L hL).mono (Set.subset_insert _ _))
      hF₁_fin (hF₁_eq ▸ h_sphere_mem (-h) (by rw [neg_sq, hh_sq]))
  have hu₁₂ : u₁ ≠ u₂ := by
    intro heq
    have hdiff : u₁ - u₂ = (2 * h) • e₂ := by simp only [u₁, u₂]; module
    have hnorm0 : ‖(2 * h) • e₂‖ = 0 := by rw [← hdiff, heq, sub_self, norm_zero]
    rw [norm_smul, he₂_norm, mul_one, Real.norm_eq_abs, abs_eq_zero] at hnorm0
    have hh_pos : 0 < h := mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)) hd_pos
    linarith
  let F₂ : Finset (Set (EuclideanSpace ℝ (Fin 3))) := {rulerLine3 p q, rulerLine3 u₁ u₂}
  have hF₂_l : ∀ L ∈ F₂, IsEuclideanLocus (insert u₂ (insert u₁ S₀)) L := by
    intro L hL; simp only [F₂, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl
    · exact Or.inl ⟨p, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hp),
        q, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hq), hpq, rfl⟩
    · exact Or.inl ⟨u₁, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
        u₂, Set.mem_insert _ _, hu₁₂, rfl⟩
  have hF₂_eq : (⋂ L ∈ F₂, L) = ({m} : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext z; simp only [F₂, Set.mem_iInter₂, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      obtain ⟨t, rfl⟩ := (mem_rulerLine3_iff p q z).mp (hz _ (Or.inl rfl))
      obtain ⟨s', hs'⟩ := (mem_rulerLine3_iff u₁ u₂ _).mp (hz _ (Or.inr rfl))
      have hline1 : AffineMap.lineMap p q t - p = (t * d) • e₁ := by
        simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hqp, smul_smul]
      have hline2 : AffineMap.lineMap u₁ u₂ s' - p = (d / 2) • e₁ + ((1 - 2 * s') * h) • e₂ := by
        have hu₁p : u₁ - p = (d / 2) • e₁ + h • e₂ := by
          calc u₁ - p = (m - p) + h • e₂ := by simp only [u₁]; abel
            _ = (d / 2) • e₁ + h • e₂ := by rw [hm_sub]
        have hu₂₁ : u₂ - u₁ = (-2 * h) • e₂ := by simp only [u₁, u₂]; module
        calc AffineMap.lineMap u₁ u₂ s' - p = (u₁ - p) + s' • (u₂ - u₁) := by
              simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; abel
          _ = ((d / 2) • e₁ + h • e₂) + s' • ((-2 * h) • e₂) := by rw [hu₁p, hu₂₁]
          _ = (d / 2) • e₁ + ((1 - 2 * s') * h) • e₂ := by module
      have hinner : ⟪e₁, AffineMap.lineMap p q t - p⟫ = ⟪e₁, AffineMap.lineMap u₁ u₂ s' - p⟫ := by
        rw [← hs']
      rw [hline1, hline2, real_inner_smul_right e₁ e₁ (t * d), inner_add_right,
        real_inner_smul_right e₁ e₁ (d / 2), real_inner_smul_right e₁ e₂ ((1 - 2 * s') * h),
        real_inner_self_eq_norm_sq, he₁_norm, he₁₂] at hinner
      have htd : t * d = d / 2 := by linarith
      rw [Set.mem_singleton_iff, ← sub_eq_zero]
      calc AffineMap.lineMap p q t - m = (AffineMap.lineMap p q t - p) - (m - p) := by abel
        _ = (t * d) • e₁ - (d / 2) • e₁ := by rw [hline1, hm_sub]
        _ = 0 := by rw [htd, sub_self]
    · rintro rfl L (rfl | rfl)
      · rw [mem_rulerLine3_iff]; refine ⟨1 / 2, ?_⟩
        simp only [m, midpoint_eq_smul_add, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          invOf_eq_inv]; module
      · rw [mem_rulerLine3_iff]; refine ⟨1 / 2, ?_⟩
        simp only [u₁, u₂, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
  exact ⟨3, insert m (insert u₂ (insert u₁ S₀)),
    .step hstep2 F₂ ⟨rulerLine3 p q, Finset.mem_insert_self _ _⟩ hF₂_l
      (hF₂_eq ▸ Set.finite_singleton m) (hF₂_eq ▸ Set.mem_singleton m), Set.mem_insert _ _⟩

/-- **Positive construction benchmark**: for every tetrahedron `s` in $\mathbb{R}^3$ and every
pair of distinct vertices `i ≠ j`, the edge midpoint `midpoint ℝ (s.points i) (s.points j)` is
Euclidean constructible from the vertex set `Set.range s.points`. -/
theorem isEuclideanConstructible_midpoint_tetrahedron
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {i j : Fin 4} (hij : i ≠ j) :
    IsEuclideanConstructible (Set.range s.points) (midpoint ℝ (s.points i) (s.points j)) := by
  obtain ⟨k, hki, hkj⟩ := exists_third_index_fin4 hij
  exact constructible_midpoint_of_not_collinear ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩
    (not_collinear_tetrahedron_triple s hij hki.symm hkj.symm)

/-! ### 4. Coordinates in Subfields, Cross Product, and Hyperplane/Sphere Reduction -/

/-- Predicate stating that all three Cartesian coordinates of `p ∈ ℝ³` belong to the
intermediate field `K : IntermediateField ℚ ℝ`. -/
def CoordsInField (K : IntermediateField ℚ ℝ) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i : Fin 3, p i ∈ K

/-- Definitional unfolding of `CoordsInField`. -/
theorem coordsInField_def (K : IntermediateField ℚ ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    CoordsInField K p = (∀ i : Fin 3, p i ∈ K) := rfl

/-- Characterization of `CoordsInField`. -/
@[simp, grind =]
theorem coordsInField_iff (K : IntermediateField ℚ ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    CoordsInField K p ↔ ∀ i : Fin 3, p i ∈ K := Iff.rfl

/-- Monotonicity of `CoordsInField` under intermediate-field inclusions. -/
theorem coordsInField_mono {K L : IntermediateField ℚ ℝ} (hKL : K ≤ L)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : CoordsInField K p) : CoordsInField L p :=
  fun i ↦ hKL (hp i)

private lemma coordsInField_add {K : IntermediateField ℚ ℝ} {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : CoordsInField K u) (hv : CoordsInField K v) : CoordsInField K (u + v) :=
  fun i ↦ K.add_mem (hu i) (hv i)

private lemma coordsInField_sub {K : IntermediateField ℚ ℝ} {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : CoordsInField K u) (hv : CoordsInField K v) : CoordsInField K (u - v) :=
  fun i ↦ K.sub_mem (hu i) (hv i)

private lemma coordsInField_smul {K : IntermediateField ℚ ℝ} {c : ℝ} (hc : c ∈ K)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : CoordsInField K u) : CoordsInField K (c • u) :=
  fun i ↦ K.mul_mem hc (hu i)

private lemma inner_eq_sum_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = ∑ i : Fin 3, u i * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

private lemma inner_eq_sum_three (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [inner_eq_sum_fin3, Fin.sum_univ_three]

private lemma inner_mem_of_coordsInField {K : IntermediateField ℚ ℝ}
    {u v : EuclideanSpace ℝ (Fin 3)} (hu : CoordsInField K u) (hv : CoordsInField K v) :
    ⟪u, v⟫ ∈ K := by
  rw [inner_eq_sum_fin3]
  exact K.sum_mem fun i _ ↦ K.mul_mem (hu i) (hv i)

private lemma norm_sq_mem_of_coordsInField {K : IntermediateField ℚ ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} (hu : CoordsInField K u) : ‖u‖ ^ 2 ∈ K := by
  rw [← real_inner_self_eq_norm_sq]
  exact inner_mem_of_coordsInField hu hu

private lemma dist_sq_mem_of_coordsInField {K : IntermediateField ℚ ℝ}
    {a b : EuclideanSpace ℝ (Fin 3)} (ha : CoordsInField K a) (hb : CoordsInField K b) :
    dist a b ^ 2 ∈ K := by
  rw [dist_eq_norm]
  exact norm_sq_mem_of_coordsInField (coordsInField_sub ha hb)

private noncomputable def ofFieldVec (K : IntermediateField ℚ ℝ) (w : Fin 3 → K) :
    EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ (w i : ℝ))

private lemma ofFieldVec_apply (K : IntermediateField ℚ ℝ) (w : Fin 3 → K) (i : Fin 3) :
    ofFieldVec K w i = (w i : ℝ) := rfl

private lemma coordsInField_ofFieldVec (K : IntermediateField ℚ ℝ) (w : Fin 3 → K) :
    CoordsInField K (ofFieldVec K w) := fun i ↦ (w i).2

private lemma ofFieldVec_ne_zero {K : IntermediateField ℚ ℝ} {w : Fin 3 → K} (hw : w ≠ 0) :
    ofFieldVec K w ≠ 0 := by
  intro h0; apply hw; ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h0
  rw [ofFieldVec_apply, PiLp.zero_apply] at hi
  simpa using hi

private noncomputable def toFieldVec (K : IntermediateField ℚ ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : CoordsInField K p) : Fin 3 → K := fun i ↦ ⟨p i, hp i⟩

private lemma ofFieldVec_toFieldVec (K : IntermediateField ℚ ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : CoordsInField K p) : ofFieldVec K (toFieldVec K hp) = p := rfl

private def cross3K {K : Type*} [Field K] (u v : Fin 3 → K) : Fin 3 → K :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma cross3K_dot_left {K : Type*} [Field K] (u v : Fin 3 → K) :
    ∑ i : Fin 3, cross3K u v i * u i = 0 := by
  rw [Fin.sum_univ_three]
  change (u 1 * v 2 - u 2 * v 1) * u 0 + (u 2 * v 0 - u 0 * v 2) * u 1 +
    (u 0 * v 1 - u 1 * v 0) * u 2 = 0
  ring

private lemma cross3K_dot_right {K : Type*} [Field K] (u v : Fin 3 → K) :
    ∑ i : Fin 3, cross3K u v i * v i = 0 := by
  rw [Fin.sum_univ_three]
  change (u 1 * v 2 - u 2 * v 1) * v 0 + (u 2 * v 0 - u 0 * v 2) * v 1 +
    (u 0 * v 1 - u 1 * v 0) * v 2 = 0
  ring

private lemma cross3K_smul_of_eq_zero {K : Type*} [Field K] {u v : Fin 3 → K}
    (hc : cross3K u v = 0) (hu : u ≠ 0) : ∃ t : K, v = t • u := by
  have h0 : u 1 * v 2 = u 2 * v 1 := sub_eq_zero.mp (congrFun hc 0)
  have h1 : u 2 * v 0 = u 0 * v 2 := sub_eq_zero.mp (congrFun hc 1)
  have h2 : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp (congrFun hc 2)
  have hex : ∃ i₀ : Fin 3, u i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨v i₀ / u i₀, funext fun j ↦ ?_⟩
  change v j = (v i₀ / u i₀) * u j
  have hcross : u i₀ * v j = v i₀ * u j := by
    rcases (by omega : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact mul_comm _ _
    · exact h2.trans (mul_comm _ _)
    · exact h1.symm.trans (mul_comm _ _)
    · exact h2.symm.trans (mul_comm _ _)
    · exact mul_comm _ _
    · exact h0.trans (mul_comm _ _)
    · exact h1.trans (mul_comm _ _)
    · exact h0.symm.trans (mul_comm _ _)
    · exact mul_comm _ _
  rw [div_mul_eq_mul_div, eq_div_iff hi₀, mul_comm (v j), hcross]

private lemma cross3K_ne_zero_of_linearIndependent {K : Type*} [Field K] {u v : Fin 3 → K}
    (hli : LinearIndependent K ![u, v]) : cross3K u v ≠ 0 := by
  intro hc; obtain ⟨t, ht⟩ := cross3K_smul_of_eq_zero hc (hli.ne_zero 0)
  have hsum : ∑ i : Fin 2, (![t, (-1 : K)] i) • ![u, v] i = 0 := by
    rw [Fin.sum_univ_two]; change t • u + (-1 : K) • v = 0; rw [ht, neg_one_smul, add_neg_cancel]
  have h1 := Fintype.linearIndependent_iff.mp hli ![t, -1] hsum 1; simp at h1

private lemma exists_dot_pair_eq {K : Type*} [Field K] {u₁ u₂ : Fin 3 → K}
    (hli : LinearIndependent K ![u₁, u₂]) (d₁ d₂ : K) :
    ∃ p : Fin 3 → K, (∑ i : Fin 3, u₁ i * p i = d₁) ∧ (∑ i : Fin 3, u₂ i * p i = d₂) := by
  let v := cross3K u₁ u₂; have hv_ne : v ≠ 0 := cross3K_ne_zero_of_linearIndependent hli
  have hv_cases : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h; push Not at h; exact hv_ne (funext fun i ↦ by fin_cases i <;> tauto)
  rcases hv_cases with h0 | h1 | h2
  · refine ⟨![0, (d₁ * u₂ 2 - d₂ * u₁ 2) / v 0, (d₂ * u₁ 1 - d₁ * u₂ 1) / v 0], ?_, ?_⟩
    · rw [Fin.sum_univ_three]; dsimp; field_simp [h0]; dsimp [v, cross3K]; ring
    · rw [Fin.sum_univ_three]; dsimp; field_simp [h0]; dsimp [v, cross3K]; ring
  · refine ⟨![(d₂ * u₁ 2 - d₁ * u₂ 2) / v 1, 0, (d₁ * u₂ 0 - d₂ * u₁ 0) / v 1], ?_, ?_⟩
    · rw [Fin.sum_univ_three]; dsimp; field_simp [h1]; dsimp [v, cross3K]; ring
    · rw [Fin.sum_univ_three]; dsimp; field_simp [h1]; dsimp [v, cross3K]; ring
  · refine ⟨![(d₁ * u₂ 1 - d₂ * u₁ 1) / v 2, (d₂ * u₁ 0 - d₁ * u₂ 0) / v 2, 0], ?_, ?_⟩
    · rw [Fin.sum_univ_three]; dsimp; field_simp [h2]; dsimp [v, cross3K]; ring
    · rw [Fin.sum_univ_three]; dsimp; field_simp [h2]; dsimp [v, cross3K]; ring

private noncomputable def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (cross3K u.ofLp v.ofLp)

private lemma coordsInField_cross3 {K : IntermediateField ℚ ℝ} {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : CoordsInField K u) (hv : CoordsInField K v) : CoordsInField K (cross3 u v) := fun i ↦ by
  fin_cases i
  · exact K.sub_mem (K.mul_mem (hu 1) (hv 2)) (K.mul_mem (hu 2) (hv 1))
  · exact K.sub_mem (K.mul_mem (hu 2) (hv 0)) (K.mul_mem (hu 0) (hv 2))
  · exact K.sub_mem (K.mul_mem (hu 0) (hv 1)) (K.mul_mem (hu 1) (hv 0))

private lemma inner_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) : ⟪cross3 u v, u⟫ = 0 := by
  rw [inner_eq_sum_fin3]; exact cross3K_dot_left u.ofLp v.ofLp

private lemma inner_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) : ⟪cross3 u v, v⟫ = 0 := by
  rw [inner_eq_sum_fin3]; exact cross3K_dot_right u.ofLp v.ofLp

private lemma norm_sq_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ^ 2 + ⟪u, v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_eq_sum_three, inner_eq_sum_three, inner_eq_sum_three, inner_eq_sum_three]
  change (u 1 * v 2 - u 2 * v 1) * (u 1 * v 2 - u 2 * v 1) +
      (u 2 * v 0 - u 0 * v 2) * (u 2 * v 0 - u 0 * v 2) +
      (u 0 * v 1 - u 1 * v 0) * (u 0 * v 1 - u 1 * v 0) +
      (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 =
    (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2)
  ring

private lemma linearIndependent_triple_of_cross3_ne_zero {u v : EuclideanSpace ℝ (Fin 3)}
    (hne : cross3 u v ≠ 0) : LinearIndependent ℝ ![u, v, cross3 u v] := by
  let n := cross3 u v; have hn2 : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hu_ne : u ≠ 0 := by intro hu0; apply hne; ext i; fin_cases i <;> simp [cross3, cross3K, hu0]
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc_sum : c 0 • u + c 1 • v + c 2 • n = 0 := by rw [← hc, Fin.sum_univ_three]; rfl
  have hdot : c 2 * ‖n‖ ^ 2 = 0 := by
    have h0 : ⟪n, c 0 • u + c 1 • v + c 2 • n⟫ = 0 := by rw [hc_sum, inner_zero_right]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, inner_cross3_left, inner_cross3_right, real_inner_self_eq_norm_sq,
      mul_zero, mul_zero, zero_add, zero_add] at h0; exact h0
  have hc2 : c 2 = 0 := (mul_eq_zero.mp hdot).resolve_right hn2
  have hc01 : c 0 • u + c 1 • v = 0 := by simpa [hc2] using hc_sum
  have hc1 : c 1 = 0 := by
    by_contra h1
    have hv_eq : v = (-c 0 / c 1) • u := by
      ext i; have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z i) hc01
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi
      rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h1]; linarith
    apply hne; ext i; fin_cases i <;> simp [cross3, cross3K, hv_eq] <;> ring
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero] at hc01; exact (smul_eq_zero.mp hc01).resolve_right hu_ne
  intro j; fin_cases j <;> assumption

private lemma cross3_ne_zero_of_not_collinear {p q r : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3)))) :
    cross3 (q - p) (r - p) ≠ 0 := by
  intro hc
  have hcK : cross3K (q - p).ofLp (r - p).ofLp = 0 :=
    funext fun i ↦ congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z i) hc
  have hu : (q - p).ofLp ≠ 0 := fun hu0 ↦ ne_of_not_collinear_triple hnc
    (sub_eq_zero.mp (WithLp.ofLp_injective 2 (by simpa using hu0))).symm
  obtain ⟨t, ht⟩ := cross3K_smul_of_eq_zero hcK hu
  apply hnc; rw [collinear_iff_exists_forall_eq_smul_vadd]; refine ⟨p, q - p, ?_⟩
  rintro x (rfl | rfl | hxr)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨t, by
      have hv : r - p = t • (q - p) := by ext i; exact congrFun ht i
      rw [hxr, vadd_eq_add, ← hv]; abel⟩

private lemma mem_rulerPlane3_iff_inner_cross3 {p q r y : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3)))) :
    y ∈ rulerPlane3 p q r ↔ ⟪cross3 (q - p) (r - p), y⟫ = ⟪cross3 (q - p) (r - p), p⟫ := by
  let u := q - p; let v := r - p; let n := cross3 u v
  have hn_ne : n ≠ 0 := cross3_ne_zero_of_not_collinear hnc
  constructor
  · intro hy
    have hv : y -ᵥ p ∈ vectorSpan ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hy (left_mem_rulerPlane3 p q r)
    rw [vectorSpan_triple_eq_span_pair, Submodule.mem_span_pair] at hv; obtain ⟨c₁, c₂, hc⟩ := hv
    have hdiff : ⟪n, y - p⟫ = 0 := by
      rw [← vsub_eq_sub, ← hc, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have h1 : ⟪n, u⟫ = 0 := inner_cross3_left u v
      have h2 : ⟪n, v⟫ = 0 := inner_cross3_right u v
      change c₁ * ⟪n, u⟫ + c₂ * ⟪n, v⟫ = 0; rw [h1, h2, mul_zero, mul_zero, add_zero]
    exact sub_eq_zero.mp (by rwa [inner_sub_right] at hdiff)
  · intro hy
    have hdiff : ⟪n, y - p⟫ = 0 := by rw [inner_sub_right, hy, sub_self]
    have hspan_top : Submodule.span ℝ (Set.range ![u, v, n]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card (linearIndependent_triple_of_cross3_ne_zero hn_ne),
        Fintype.card_fin, finrank_euclideanSpace_fin]
    have hmem_top : y - p ∈ Submodule.span ℝ (Set.range ![u, v, n]) := hspan_top ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hmem_top; obtain ⟨c, hc⟩ := hmem_top
    have hc_sum : c 0 • u + c 1 • v + c 2 • n = y - p := by rw [← hc, Fin.sum_univ_three]; rfl
    have hdot : ⟪n, y - p⟫ = c 2 * ‖n‖ ^ 2 := by
      rw [← hc_sum, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]
      have h1 : ⟪n, u⟫ = 0 := inner_cross3_left u v
      have h2 : ⟪n, v⟫ = 0 := inner_cross3_right u v
      rw [h1, h2, real_inner_self_eq_norm_sq, mul_zero, mul_zero, zero_add, zero_add]
    have hc2 : c 2 = 0 := (mul_eq_zero.mp (hdiff ▸ hdot).symm).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn_ne))
    have hyp : y - p = c 0 • u + c 1 • v := by rw [← hc_sum, hc2, zero_smul, add_zero]
    have hdir :
        y -ᵥ p ∈ (affineSpan ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 3)))).direction := by
      rw [direction_affineSpan, vectorSpan_triple_eq_span_pair, vsub_eq_sub, hyp]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
        (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    simpa [rulerPlane3_def] using
      AffineSubspace.vadd_mem_of_mem_direction hdir (left_mem_rulerPlane3 p q r)

private noncomputable def lineNormal (p q : EuclideanSpace ℝ (Fin 3)) (i₀ j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    (fun k ↦ (if k = j then q i₀ - p i₀ else 0) - (if k = i₀ then q j - p j else 0))

private lemma lineNormal_apply (p q : EuclideanSpace ℝ (Fin 3)) (i₀ j k : Fin 3) :
    lineNormal p q i₀ j k =
      (if k = j then q i₀ - p i₀ else 0) - (if k = i₀ then q j - p j else 0) := rfl

private lemma coordsInField_lineNormal {K : IntermediateField ℚ ℝ}
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : CoordsInField K p) (hq : CoordsInField K q)
    (i₀ j : Fin 3) : CoordsInField K (lineNormal p q i₀ j) := fun k ↦ by
  rw [lineNormal_apply]; refine K.sub_mem ?_ ?_
  · split_ifs
    · exact K.sub_mem (hq i₀) (hp i₀)
    · exact K.zero_mem
  · split_ifs
    · exact K.sub_mem (hq j) (hp j)
    · exact K.zero_mem

private lemma mem_rulerLine3_iff_inner_lineNormal {p q y : EuclideanSpace ℝ (Fin 3)}
    {i₀ : Fin 3} (hi₀ : q i₀ - p i₀ ≠ 0) :
    y ∈ rulerLine3 p q ↔ ∀ j : Fin 3, ⟪lineNormal p q i₀ j, y⟫ = ⟪lineNormal p q i₀ j, p⟫ := by
  have hinner : ∀ j : Fin 3, ∀ z : EuclideanSpace ℝ (Fin 3),
      ⟪lineNormal p q i₀ j, z⟫ = (q i₀ - p i₀) * z j - (q j - p j) * z i₀ := fun j z ↦ by
    rw [inner_eq_sum_three]; fin_cases i₀ <;> fin_cases j <;> simp [lineNormal_apply] <;> ring
  rw [mem_rulerLine3_iff]; constructor
  · rintro ⟨t, rfl⟩ j; rw [hinner, hinner]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  · intro hy; refine ⟨(y i₀ - p i₀) / (q i₀ - p i₀), ?_⟩; ext j
    have hj := hy j; rw [hinner, hinner] at hj
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hmul : (q i₀ - p i₀) * (y j - p j) = (q j - p j) * (y i₀ - p i₀) := by linarith
    have hdiv : (y i₀ - p i₀) / (q i₀ - p i₀) * (q j - p j) = y j - p j := by
      rw [div_mul_eq_mul_div, mul_comm (y i₀ - p i₀), ← hmul, mul_div_cancel_left₀ _ hi₀]
    linarith

private noncomputable def affineSet
    (H : Finset (EuclideanSpace ℝ (Fin 3) × ℝ)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y : EuclideanSpace ℝ (Fin 3) | ∀ h ∈ H, ⟪h.1, y⟫ = h.2}

private lemma mem_affineSet_iff {H : Finset (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {y : EuclideanSpace ℝ (Fin 3)} : y ∈ affineSet H ↔ ∀ h ∈ H, ⟪h.1, y⟫ = h.2 := Iff.rfl

private lemma dot_mem_of_mem_span {K : IntermediateField ℚ ℝ}
    {H : Finset (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hH : ∀ h ∈ H, CoordsInField K h.1 ∧ h.2 ∈ K)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ affineSet H) {u : Fin 3 → K}
    (hu : u ∈ Submodule.span K (Set.range (fun h : H ↦ toFieldVec K (hH h.1 h.2).1))) :
    ⟪ofFieldVec K u, x⟫ ∈ K := by
  classical
  rw [Submodule.mem_span_range_iff_exists_fun K] at hu; obtain ⟨c, hc⟩ := hu
  have hval : ⟪ofFieldVec K u, x⟫ = ∑ h : H, (c h : ℝ) * h.1.2 := by
    have hcoord : ∀ j : Fin 3, (u j : ℝ) = ∑ h : H, (c h : ℝ) * h.1.1 j := fun j ↦ by
      have hcval := congrArg Subtype.val (congrFun hc j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcval
      push_cast at hcval; exact hcval.symm
    calc ⟪ofFieldVec K u, x⟫ = ∑ j : Fin 3, ofFieldVec K u j * x j := inner_eq_sum_fin3 _ _
      _ = ∑ j : Fin 3, (∑ h : H, (c h : ℝ) * h.1.1 j) * x j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [ofFieldVec_apply, hcoord j]
      _ = ∑ h : H, (c h : ℝ) * (∑ j : Fin 3, h.1.1 j * x j) := by
          simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun h _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ h : H, (c h : ℝ) * h.1.2 :=
          Finset.sum_congr rfl fun h _ ↦ by rw [← inner_eq_sum_fin3, hx h.1 h.2]
  rw [hval]; exact K.sum_mem fun h _ ↦ K.mul_mem (c h).2 (hH h.1 h.2).2

private lemma coordsInField_of_finrank_eq_three {K : IntermediateField ℚ ℝ}
    {H : Finset (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hH : ∀ h ∈ H, CoordsInField K h.1 ∧ h.2 ∈ K)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ affineSet H)
    (hrank : Module.finrank K
      (Submodule.span K (Set.range (fun h : H ↦ toFieldVec K (hH h.1 h.2).1))) = 3) :
    CoordsInField K x := by
  let U := Submodule.span K (Set.range (fun h : H ↦ toFieldVec K (hH h.1 h.2).1))
  have htop : U = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrank.trans (Module.finrank_fin_fun (R := K) (n := 3)).symm)
  intro i; let ei : Fin 3 → K := Pi.single i (1 : K)
  have hdot := dot_mem_of_mem_span hH hx (htop ▸ Submodule.mem_top : ei ∈ U)
  have heq : ⟪ofFieldVec K ei, x⟫ = x i := by
    rw [inner_eq_sum_three]; fin_cases i <;> simp [ei, ofFieldVec_apply]
  rwa [heq] at hdot

private lemma coordsInField_of_affineSet_finite {K : IntermediateField ℚ ℝ}
    {H : Finset (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hH : ∀ h ∈ H, CoordsInField K h.1 ∧ h.2 ∈ K) (hfin : (affineSet H).Finite)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ affineSet H) : CoordsInField K x := by
  classical
  let toV : ∀ h : H, Fin 3 → K := fun h ↦ toFieldVec K (hH h.1 h.2).1
  let U : Submodule K (Fin 3 → K) := Submodule.span K (Set.range toV)
  by_cases hrank : Module.finrank K U = 3
  · exact coordsInField_of_finrank_eq_three hH hx hrank
  · have hlt : Module.finrank K U < 3 :=
      lt_of_le_of_ne (by simpa [Module.finrank_fin_fun] using U.finrank_le) hrank
    let r := Module.finrank K U; let b : Module.Basis (Fin r) K U := Module.finBasis K U
    let Φ : (Fin 3 → K) →ₗ[K] (Fin r → K) :=
      { toFun := fun w k ↦ ∑ i : Fin 3, (b k).1 i * w i
        map_add' := fun w₁ w₂ ↦ by ext k; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a w ↦ by ext k; simp [Finset.mul_sum, mul_left_comm] }
    have hnot_inj : ¬ Function.Injective Φ := fun hinj ↦ by
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_fin_fun] at hle; omega
    obtain ⟨w, hw_ker, hw_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (fun hbot ↦ hnot_inj (LinearMap.ker_eq_bot.mp hbot))
    let wR : EuclideanSpace ℝ (Fin 3) := ofFieldVec K w
    have hwR_ne : wR ≠ 0 := ofFieldVec_ne_zero hw_ne
    have horth_U : ∀ u ∈ U, ∑ i : Fin 3, (u i : ℝ) * wR i = 0 := by
      intro u hu
      have hb : ∑ k : Fin r, (b.repr ⟨u, hu⟩ k) • (b k).1 = u := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
      rw [← hb]; simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; push_cast
      have hcomm : ∑ i : Fin 3, (∑ k : Fin r, (b.repr ⟨u, hu⟩ k : ℝ) * ((b k).1 i : ℝ)) * wR i =
          ∑ k : Fin r, (b.repr ⟨u, hu⟩ k : ℝ) * (∑ i : Fin 3, ((b k).1 i : ℝ) * wR i) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      rw [hcomm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : ∑ i : Fin 3, (b k).1 i * w i = 0 := by
        simpa [Φ] using congrFun (LinearMap.mem_ker.mp hw_ker) k
      have hkR := congrArg Subtype.val hk0; push_cast at hkR
      rw [show (∑ i : Fin 3, ((b k).1 i : ℝ) * wR i) = 0 from hkR, mul_zero]
    have hline : Set.range (fun t : ℝ ↦ x + t • wR) ⊆ affineSet H := by
      rintro _ ⟨t, rfl⟩ h hh
      have hdot : ⟪h.1, wR⟫ = 0 := by
        rw [inner_eq_sum_fin3]
        exact horth_U (toV ⟨h, hh⟩) (Submodule.subset_span ⟨⟨h, hh⟩, rfl⟩)
      rw [inner_add_right, real_inner_smul_right, hdot, mul_zero, add_zero]; exact hx h hh
    have hinj_line : Function.Injective (fun t : ℝ ↦ x + t • wR) := fun t₁ t₂ ht ↦ by
      have hsub : (t₁ - t₂) • wR = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel ht
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hwR_ne)
    exact False.elim ((Set.infinite_range_of_injective hinj_line).not_finite (hfin.subset hline))

private lemma sphere_circle_contradiction {c₀ q₀ e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    {ρ r₀ : ℝ} (hρ : 0 < ρ) (hr₀_pos : 0 < r₀) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫ = 0) (hqe₁ : ⟪q₀ - c₀, e₁⟫ = 0) (hqe₂ : ⟪q₀ - c₀, e₂⟫ = 0)
    (hr₀ : ‖q₀ - c₀‖ ^ 2 + ρ ^ 2 = r₀ ^ 2) {A : Set (EuclideanSpace ℝ (Fin 3))}
    (hfin : (Metric.sphere c₀ r₀ ∩ A).Finite)
    (hmem : ∀ θ : ℝ, q₀ + (ρ * Real.cos θ) • e₁ + (ρ * Real.sin θ) • e₂ ∈ A) : False := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ ↦
    q₀ + (ρ * Real.cos θ) • e₁ + (ρ * Real.sin θ) • e₂
  have hsub : γ '' Set.Icc (0 : ℝ) 1 ⊆ Metric.sphere c₀ r₀ ∩ A := by
    rintro _ ⟨θ, _, rfl⟩; refine ⟨?_, hmem θ⟩; rw [Metric.mem_sphere, dist_eq_norm]
    have h0 : ⟪(ρ * Real.cos θ) • e₁, (ρ * Real.sin θ) • e₂⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, he₁₂, mul_zero, mul_zero]
    have h1 : ⟪q₀ - c₀, (ρ * Real.cos θ) • e₁ + (ρ * Real.sin θ) • e₂⟫ = 0 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hqe₁, hqe₂,
        mul_zero, mul_zero, add_zero]
    have hsq : ‖γ θ - c₀‖ ^ 2 = r₀ ^ 2 := by
      rw [show γ θ - c₀ = (q₀ - c₀) + ((ρ * Real.cos θ) • e₁ + (ρ * Real.sin θ) • e₂) by
        simp only [γ]; abel]
      rw [norm_add_sq_of_inner_eq_zero h1, norm_add_sq_of_inner_eq_zero h0, norm_smul, norm_smul,
        he₁, he₂, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      linear_combination hr₀ + ρ ^ 2 * Real.cos_sq_add_sin_sq θ
    exact (sq_eq_sq₀ (norm_nonneg _) hr₀_pos.le).mp hsq
  have hinj : Set.InjOn γ (Set.Icc (0 : ℝ) 1) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hγ
    have hdot : ∀ θ : ℝ, ⟪e₁, γ θ - q₀⟫ = ρ * Real.cos θ := fun θ ↦ by
      rw [show γ θ - q₀ = (ρ * Real.cos θ) • e₁ + (ρ * Real.sin θ) • e₂ by simp only [γ]; abel,
        inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he₁, he₁₂]; ring
    have hcos : Real.cos θ₁ = Real.cos θ₂ :=
      mul_left_cancel₀ hρ.ne' (by rw [← hdot θ₁, ← hdot θ₂, hγ])
    have hpi : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
    exact Real.strictAntiOn_cos.injOn ⟨hθ₁.1, hθ₁.2.trans hpi⟩ ⟨hθ₂.1, hθ₂.2.trans hpi⟩ hcos
  exact ((Set.Icc_infinite zero_lt_one).image hinj).not_finite (hfin.subset hsub)

private lemma exists_sq_mem_coordsInField_of_finrank_one {K : IntermediateField ℚ ℝ}
    {c₀ : EuclideanSpace ℝ (Fin 3)} {r₀ : ℝ} (hc₀ : CoordsInField K c₀) (hr₀_pos : 0 < r₀)
    {H : Finset (EuclideanSpace ℝ (Fin 3) × ℝ)} (hH : ∀ h ∈ H, CoordsInField K h.1 ∧ h.2 ∈ K)
    (hfin : (Metric.sphere c₀ r₀ ∩ affineSet H).Finite)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.sphere c₀ r₀ ∩ affineSet H)
    (hr : Module.finrank K
      (Submodule.span K (Set.range (fun h : H ↦ toFieldVec K (hH h.1 h.2).1))) = 1) :
    ∃ α : ℝ, α ^ 2 ∈ K ∧ CoordsInField (K ⊔ ℚ⟮α⟯) x := by
  classical
  let toV : ∀ h : H, Fin 3 → K := fun h ↦ toFieldVec K (hH h.1 h.2).1
  let U : Submodule K (Fin 3 → K) := Submodule.span K (Set.range toV)
  let b : Module.Basis (Fin 1) K U := (Module.finBasis K U).reindex (finCongr hr)
  let uK : Fin 3 → K := (b 0).1; let u : EuclideanSpace ℝ (Fin 3) := ofFieldVec K uK
  have hu_coord : CoordsInField K u := coordsInField_ofFieldVec K uK
  have hu_ne : u ≠ 0 := ofFieldVec_ne_zero fun h0 ↦ b.ne_zero 0 (Subtype.ext h0)
  have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu_ne)
  let d : ℝ := ⟪u, x⟫; have hd_K : d ∈ K := dot_mem_of_mem_span hH hx.2 (b 0).2
  have hA_of_dot : ∀ y : EuclideanSpace ℝ (Fin 3), ⟪u, y⟫ = d → y ∈ affineSet H := by
    intro y hy h hh
    have hmem : toV ⟨h, hh⟩ ∈ U := Submodule.subset_span ⟨⟨h, hh⟩, rfl⟩
    have hc : toV ⟨h, hh⟩ = (b.repr ⟨toV ⟨h, hh⟩, hmem⟩ 0) • uK := by
      have hb := b.sum_repr ⟨toV ⟨h, hh⟩, hmem⟩; rw [Fin.sum_univ_one] at hb
      exact congrArg Subtype.val hb.symm
    let a : K := b.repr ⟨toV ⟨h, hh⟩, hmem⟩ 0
    have ha : h.1 = (a : ℝ) • u := by
      rw [← ofFieldVec_toFieldVec K (hH h hh).1]
      change ofFieldVec K (toV ⟨h, hh⟩) = (a : ℝ) • ofFieldVec K uK; rw [hc]; ext i; rfl
    have hax := hx.2 h hh; rw [ha, real_inner_smul_left] at hax ⊢; rw [hy, ← hax]
  let q₀ : EuclideanSpace ℝ (Fin 3) := c₀ + ((d - ⟪u, c₀⟫) / ‖u‖ ^ 2) • u
  have hq₀_dot : ⟪u, q₀⟫ = d := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hu_sq_pos.ne']; ring
  by_cases hxq : x = q₀
  · have hq₀_K : CoordsInField K q₀ :=
      coordsInField_add hc₀ (coordsInField_smul
        (K.div_mem (K.sub_mem hd_K (inner_mem_of_coordsInField hu_coord hc₀))
          (norm_sq_mem_of_coordsInField hu_coord)) hu_coord)
    exact ⟨0, by simp [K.zero_mem], coordsInField_mono le_sup_left (hxq ▸ hq₀_K)⟩
  · let ρ : ℝ := ‖x - q₀‖; have hρ_pos : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr hxq)
    let e₁ : EuclideanSpace ℝ (Fin 3) := ρ⁻¹ • (x - q₀)
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), inv_mul_cancel₀ hρ_pos.ne']
    have hue₁ : ⟪u, e₁⟫ = 0 := by
      have huxq : ⟪u, x - q₀⟫ = 0 := by rw [inner_sub_right, hq₀_dot, sub_self]
      rw [real_inner_smul_right, huxq, mul_zero]
    let w : EuclideanSpace ℝ (Fin 3) := cross3 u e₁
    have hw_sq : ‖w‖ ^ 2 = ‖u‖ ^ 2 := by
      have hl := norm_sq_cross3 u e₁; rw [hue₁, he₁_norm] at hl; linarith
    have hw_pos : 0 < ‖w‖ := (norm_nonneg w).lt_of_ne' fun h0 ↦
      hu_sq_pos.ne' (by rw [← hw_sq, h0, zero_pow two_ne_zero])
    let e₂ : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hue₂ : ⟪u, e₂⟫ = 0 := by
      rw [real_inner_smul_right, real_inner_comm, inner_cross3_left, mul_zero]
    have he₁₂ : ⟪e₁, e₂⟫ = 0 := by
      rw [real_inner_smul_right, real_inner_comm, inner_cross3_right, mul_zero]
    have hqc : q₀ - c₀ = ((d - ⟪u, c₀⟫) / ‖u‖ ^ 2) • u := by simp only [q₀]; abel
    have hqe₁ : ⟪q₀ - c₀, e₁⟫ = 0 := by rw [hqc, real_inner_smul_left, hue₁, mul_zero]
    have hqe₂ : ⟪q₀ - c₀, e₂⟫ = 0 := by rw [hqc, real_inner_smul_left, hue₂, mul_zero]
    have hpyth : ‖q₀ - c₀‖ ^ 2 + ρ ^ 2 = r₀ ^ 2 := by
      have hqx : ⟪q₀ - c₀, x - q₀⟫ = 0 := by
        have huxq : ⟪u, x - q₀⟫ = 0 := by rw [inner_sub_right, hq₀_dot, sub_self]
        rw [hqc, real_inner_smul_left, huxq, mul_zero]
      have hx_sq : ‖x - c₀‖ ^ 2 = r₀ ^ 2 := by
        have hx_sp := Metric.mem_sphere.mp hx.1; rw [dist_eq_norm] at hx_sp; rw [hx_sp]
      rw [← hx_sq, show x - c₀ = (q₀ - c₀) + (x - q₀) by abel, norm_add_sq_of_inner_eq_zero hqx]
    exfalso
    refine sphere_circle_contradiction hρ_pos hr₀_pos he₁_norm he₂_norm he₁₂ hqe₁ hqe₂ hpyth hfin
      fun θ ↦ hA_of_dot _ ?_
    have hd1 : ⟪u, (ρ * Real.cos θ) • e₁⟫ = 0 := by
      rw [real_inner_smul_right u e₁, hue₁, mul_zero]
    have hd2 : ⟪u, (ρ * Real.sin θ) • e₂⟫ = 0 := by
      rw [real_inner_smul_right u e₂, hue₂, mul_zero]
    rw [inner_add_right, inner_add_right, hq₀_dot, hd1, hd2, add_zero, add_zero]

private lemma quadratic_step_of_two_normals {K : IntermediateField ℚ ℝ}
    {c₀ x : EuclideanSpace ℝ (Fin 3)} {r₀ : ℝ} (hc₀ : CoordsInField K c₀) (hr₀_sq : r₀ ^ 2 ∈ K)
    {u₁K u₂K : Fin 3 → K} (hli : LinearIndependent K ![u₁K, u₂K])
    (hd₁ : ⟪ofFieldVec K u₁K, x⟫ ∈ K) (hd₂ : ⟪ofFieldVec K u₂K, x⟫ ∈ K)
    (hx_sp : x ∈ Metric.sphere c₀ r₀) : ∃ α : ℝ, α ^ 2 ∈ K ∧ CoordsInField (K ⊔ ℚ⟮α⟯) x := by
  let u₁ : EuclideanSpace ℝ (Fin 3) := ofFieldVec K u₁K
  let u₂ : EuclideanSpace ℝ (Fin 3) := ofFieldVec K u₂K
  let vK : Fin 3 → K := cross3K u₁K u₂K
  let v : EuclideanSpace ℝ (Fin 3) := ofFieldVec K vK
  have hv_K : CoordsInField K v := coordsInField_ofFieldVec K vK
  have hv_ne : v ≠ 0 := ofFieldVec_ne_zero (cross3K_ne_zero_of_linearIndependent hli)
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne)
  obtain ⟨p₀K, hp₀_1, hp₀_2⟩ := exists_dot_pair_eq hli ⟨⟪u₁, x⟫, hd₁⟩ ⟨⟪u₂, x⟫, hd₂⟩
  let p₀ : EuclideanSpace ℝ (Fin 3) := ofFieldVec K p₀K
  have hp₀_K : CoordsInField K p₀ := coordsInField_ofFieldVec K p₀K
  have hp₀_u₁ : ⟪u₁, p₀⟫ = ⟪u₁, x⟫ := by
    have h0 := congrArg Subtype.val hp₀_1; push_cast at h0; rw [inner_eq_sum_fin3]; exact h0
  have hp₀_u₂ : ⟪u₂, p₀⟫ = ⟪u₂, x⟫ := by
    have h1 := congrArg Subtype.val hp₀_2; push_cast at h1; rw [inner_eq_sum_fin3]; exact h1
  have huv₁ : ⟪u₁, v⟫ = 0 := by
    have hc := congrArg Subtype.val (cross3K_dot_left u₁K u₂K); push_cast at hc
    rw [real_inner_comm, inner_eq_sum_fin3]; exact hc
  have huv₂ : ⟪u₂, v⟫ = 0 := by
    have hc := congrArg Subtype.val (cross3K_dot_right u₁K u₂K); push_cast at hc
    rw [real_inner_comm, inner_eq_sum_fin3]; exact hc
  let t : ℝ := ⟪v, x - p₀⟫ / ‖v‖ ^ 2
  have hx_line : x = p₀ + t • v := by
    let wR : EuclideanSpace ℝ (Fin 3) := (x - p₀) - t • v
    have hwu₁ : ⟪u₁, wR⟫ = 0 := by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right u₁ v, huv₁, mul_zero, sub_zero,
        hp₀_u₁, sub_self]
    have hwu₂ : ⟪u₂, wR⟫ = 0 := by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right u₂ v, huv₂, mul_zero, sub_zero,
        hp₀_u₂, sub_self]
    have hwv : ⟪v, wR⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right v v, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hv_sq_pos.ne', sub_self]
    have hv_cross : v = cross3 u₁ u₂ := by ext i; fin_cases i <;> rfl
    have hliR : LinearIndependent ℝ ![u₁, u₂, v] :=
      hv_cross ▸ linearIndependent_triple_of_cross3_ne_zero (hv_cross ▸ hv_ne)
    have hspanR : Submodule.span ℝ (Set.range ![u₁, u₂, v]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hliR, Fintype.card_fin, finrank_euclideanSpace_fin])
    have hw_mem : wR ∈ Submodule.span ℝ (Set.range ![u₁, u₂, v]) := hspanR ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hw_mem; obtain ⟨c, hc⟩ := hw_mem
    have hc_sum : c 0 • u₁ + c 1 • u₂ + c 2 • v = wR := by rw [← hc, Fin.sum_univ_three]; rfl
    have hw_norm : ‖wR‖ ^ 2 = 0 := by
      have hwr : ⟪wR, wR⟫ = ⟪c 0 • u₁ + c 1 • u₂ + c 2 • v, wR⟫ := by rw [hc_sum]
      rw [← real_inner_self_eq_norm_sq, hwr, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        hwu₁, hwu₂, hwv, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    have hxp : x - p₀ = t • v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw_norm))
    calc x = p₀ + (x - p₀) := by abel
      _ = p₀ + t • v := by rw [hxp]
  have hquad : ‖v‖ ^ 2 * t ^ 2 + 2 * ⟪p₀ - c₀, v⟫ * t + (‖p₀ - c₀‖ ^ 2 - r₀ ^ 2) = 0 := by
    have hx_sq : ‖x - c₀‖ ^ 2 = r₀ ^ 2 := by
      have hx_m := Metric.mem_sphere.mp hx_sp; rw [dist_eq_norm] at hx_m; rw [hx_m]
    have hcomm : ⟪v, p₀ - c₀⟫ = ⟪p₀ - c₀, v⟫ := real_inner_comm _ _
    rw [hx_line, show p₀ + t • v - c₀ = (p₀ - c₀) + t • v by abel,
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hcomm, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hx_sq; linarith
  have h2K : (2 : ℝ) ∈ K := by rw [← one_add_one_eq_two]; exact K.add_mem K.one_mem K.one_mem
  have h4K : (4 : ℝ) ∈ K := by rw [show (4 : ℝ) = 2 * 2 by norm_num]; exact K.mul_mem h2K h2K
  let α : ℝ := 2 * ‖v‖ ^ 2 * t + 2 * ⟪p₀ - c₀, v⟫
  have hα_sq : α ^ 2 = (2 * ⟪p₀ - c₀, v⟫) ^ 2 - 4 * ‖v‖ ^ 2 * (‖p₀ - c₀‖ ^ 2 - r₀ ^ 2) := by
    dsimp [α]; linear_combination 4 * ‖v‖ ^ 2 * hquad
  have hα_mem : α ^ 2 ∈ K := by
    rw [hα_sq]
    exact K.sub_mem (K.pow_mem (K.mul_mem h2K
        (inner_mem_of_coordsInField (coordsInField_sub hp₀_K hc₀) hv_K)) 2)
      (K.mul_mem (K.mul_mem h4K (norm_sq_mem_of_coordsInField hv_K))
        (K.sub_mem (norm_sq_mem_of_coordsInField (coordsInField_sub hp₀_K hc₀)) hr₀_sq))
  have ht_mem : t ∈ K ⊔ ℚ⟮α⟯ := by
    have ht_eq : t = (α - 2 * ⟪p₀ - c₀, v⟫) / (2 * ‖v‖ ^ 2) := by
      have h2v : 2 * ‖v‖ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero hv_sq_pos.ne'
      dsimp [α]; field_simp [h2v]; ring
    rw [ht_eq]
    have hαM : α ∈ K ⊔ ℚ⟮α⟯ :=
      (le_sup_right : ℚ⟮α⟯ ≤ K ⊔ ℚ⟮α⟯) (IntermediateField.mem_adjoin_simple_self ℚ α)
    have hdM : 2 * ⟪p₀ - c₀, v⟫ ∈ K ⊔ ℚ⟮α⟯ := (le_sup_left : K ≤ K ⊔ ℚ⟮α⟯)
      (K.mul_mem h2K (inner_mem_of_coordsInField (coordsInField_sub hp₀_K hc₀) hv_K))
    have hvM : 2 * ‖v‖ ^ 2 ∈ K ⊔ ℚ⟮α⟯ :=
      (le_sup_left : K ≤ K ⊔ ℚ⟮α⟯) (K.mul_mem h2K (norm_sq_mem_of_coordsInField hv_K))
    exact (K ⊔ ℚ⟮α⟯).div_mem ((K ⊔ ℚ⟮α⟯).sub_mem hαM hdM) hvM
  exact ⟨α, hα_mem, hx_line ▸ coordsInField_add (coordsInField_mono le_sup_left hp₀_K)
    (coordsInField_smul ht_mem (coordsInField_mono le_sup_left hv_K))⟩

private lemma exists_sq_mem_coordsInField_of_finrank_two {K : IntermediateField ℚ ℝ}
    {c₀ : EuclideanSpace ℝ (Fin 3)} {r₀ : ℝ} (hc₀ : CoordsInField K c₀) (hr₀_sq : r₀ ^ 2 ∈ K)
    {H : Finset (EuclideanSpace ℝ (Fin 3) × ℝ)} (hH : ∀ h ∈ H, CoordsInField K h.1 ∧ h.2 ∈ K)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.sphere c₀ r₀ ∩ affineSet H)
    (hr : Module.finrank K
      (Submodule.span K (Set.range (fun h : H ↦ toFieldVec K (hH h.1 h.2).1))) = 2) :
    ∃ α : ℝ, α ^ 2 ∈ K ∧ CoordsInField (K ⊔ ℚ⟮α⟯) x := by
  classical
  let toV : ∀ h : H, Fin 3 → K := fun h ↦ toFieldVec K (hH h.1 h.2).1
  let U : Submodule K (Fin 3 → K) := Submodule.span K (Set.range toV)
  let b : Module.Basis (Fin 2) K U := (Module.finBasis K U).reindex (finCongr hr)
  have hli : LinearIndependent K ![(b 0).1, (b 1).1] := by
    have hb_li := b.linearIndependent; rw [Fintype.linearIndependent_iff] at hb_li ⊢
    intro c hc j; apply hb_li c; apply Subtype.ext; rw [Fin.sum_univ_two] at hc
    simpa [Submodule.coe_sum, SetLike.val_smul, Fin.sum_univ_two] using hc
  exact quadratic_step_of_two_normals hc₀ hr₀_sq hli
    (dot_mem_of_mem_span hH hx.2 (b 0).2) (dot_mem_of_mem_span hH hx.2 (b 1).2) hx.1

private lemma exists_sq_mem_coordsInField_of_sphere_affineSet {K : IntermediateField ℚ ℝ}
    {c₀ : EuclideanSpace ℝ (Fin 3)} {r₀ : ℝ}
    (hc₀ : CoordsInField K c₀) (hr₀_pos : 0 < r₀) (hr₀_sq : r₀ ^ 2 ∈ K)
    {H : Finset (EuclideanSpace ℝ (Fin 3) × ℝ)}
    (hH : ∀ h ∈ H, CoordsInField K h.1 ∧ h.2 ∈ K)
    (hfin : (Metric.sphere c₀ r₀ ∩ affineSet H).Finite)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.sphere c₀ r₀ ∩ affineSet H) :
    ∃ α : ℝ, α ^ 2 ∈ K ∧ CoordsInField (K ⊔ ℚ⟮α⟯) x := by
  let toV : ∀ h : H, Fin 3 → K := fun h ↦ toFieldVec K (hH h.1 h.2).1
  let U : Submodule K (Fin 3 → K) := Submodule.span K (Set.range toV)
  have hle3 : Module.finrank K U ≤ 3 := by simpa [Module.finrank_fin_fun] using U.finrank_le
  rcases Nat.lt_or_eq_of_le hle3 with hlt | heq3
  · interval_cases hr : Module.finrank K U
    · have hU_bot : U = ⊥ := Submodule.finrank_eq_zero.mp hr
      have hA_univ : affineSet H = Set.univ := by
        ext y; simp only [Set.mem_univ, iff_true, mem_affineSet_iff]; intro h hh
        have hu0 : toV ⟨h, hh⟩ = 0 :=
          (Submodule.mem_bot K).mp (hU_bot ▸ Submodule.subset_span ⟨⟨h, hh⟩, rfl⟩)
        have hh0 : h.1 = 0 := by
          rw [← ofFieldVec_toFieldVec K (hH h hh).1]
          change ofFieldVec K (toV ⟨h, hh⟩) = 0; rw [hu0]; ext i; rfl
        have hx0 := hx.2 h hh; rw [hh0, inner_zero_left] at hx0; rw [hh0, inner_zero_left, hx0]
      rw [hA_univ] at hfin; exfalso
      exact sphere_circle_contradiction (c₀ := c₀) (q₀ := c₀) (e₁ := !₂[1, 0, 0])
        (e₂ := !₂[0, 1, 0]) hr₀_pos hr₀_pos
        (by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp)
        (by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp)
        (by rw [inner_eq_sum_three]; simp) (by simp) (by simp) (by simp) hfin
        (fun _ ↦ Set.mem_univ _)
    · exact exists_sq_mem_coordsInField_of_finrank_one hc₀ hr₀_pos hH hfin hx hr
    · exact exists_sq_mem_coordsInField_of_finrank_two hc₀ hr₀_sq hH hx hr
  · exact ⟨0, by simp [K.zero_mem],
      coordsInField_mono le_sup_left (coordsInField_of_finrank_eq_three hH hx.2 heq3)⟩

private lemma exists_hyperplanes_of_locus {K : IntermediateField ℚ ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : ∀ p ∈ S, CoordsInField K p)
    {L : Set (EuclideanSpace ℝ (Fin 3))} (hL : IsEuclideanLocus S L) :
    ∃ (H : Finset (EuclideanSpace ℝ (Fin 3) × ℝ)) (sp : Option (EuclideanSpace ℝ (Fin 3) × ℝ)),
      (∀ h ∈ H, CoordsInField K h.1 ∧ h.2 ∈ K) ∧
        (∀ c r, sp = some (c, r) → CoordsInField K c ∧ 0 < r ∧ r ^ 2 ∈ K) ∧
        L = match sp with
          | none => affineSet H
          | some (c, r) => Metric.sphere c r ∩ affineSet H := by
  classical
  rcases hL with ⟨p, hp, q, hq, hpq, rfl⟩ | ⟨p, hp, q, hq, r, hr, hnc, rfl⟩ |
    ⟨c, hc, a, ha, b, hb, hab, rfl⟩ |
    ⟨p, hp, q, hq, r, hr, c, hc, a, ha, b, hb, hnc, hab, rfl⟩
  · have hne : ∃ i₀ : Fin 3, q i₀ - p i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hpq (by ext i; exact (sub_eq_zero.mp (h i)).symm)
    obtain ⟨i₀, hi₀⟩ := hne
    let H : Finset (EuclideanSpace ℝ (Fin 3) × ℝ) :=
      Finset.univ.image fun j : Fin 3 ↦ (lineNormal p q i₀ j, ⟪lineNormal p q i₀ j, p⟫)
    refine ⟨H, none, ?_, fun _ _ h ↦ by simp at h, ?_⟩
    · intro h hh; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hh
      have hn := coordsInField_lineNormal (hS p hp) (hS q hq) i₀ j
      exact ⟨hn, inner_mem_of_coordsInField hn (hS p hp)⟩
    · ext y; rw [mem_rulerLine3_iff_inner_lineNormal hi₀, mem_affineSet_iff]; simp [H]
  · let n := cross3 (q - p) (r - p)
    have hn_K : CoordsInField K n := coordsInField_cross3
      (coordsInField_sub (hS q hq) (hS p hp)) (coordsInField_sub (hS r hr) (hS p hp))
    refine ⟨{(n, ⟪n, p⟫)}, none, ?_, fun _ _ h ↦ by simp at h, ?_⟩
    · intro h hh; rw [Finset.mem_singleton] at hh; subst hh
      exact ⟨hn_K, inner_mem_of_coordsInField hn_K (hS p hp)⟩
    · ext y; rw [mem_rulerPlane3_iff_inner_cross3 hnc, mem_affineSet_iff]; simp [n]
  · refine ⟨∅, some (c, dist a b), fun _ h ↦ by simp at h, ?_, ?_⟩
    · intro c' r' h; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
      exact ⟨hS c hc, dist_pos.mpr hab, dist_sq_mem_of_coordsInField (hS a ha) (hS b hb)⟩
    · ext y; simp [compassSphere3_def, affineSet]
  · let n := cross3 (q - p) (r - p)
    have hn_K : CoordsInField K n := coordsInField_cross3
      (coordsInField_sub (hS q hq) (hS p hp)) (coordsInField_sub (hS r hr) (hS p hp))
    refine ⟨{(n, ⟪n, p⟫)}, some (c, dist a b), ?_, ?_, ?_⟩
    · intro h hh; rw [Finset.mem_singleton] at hh; subst hh
      exact ⟨hn_K, inner_mem_of_coordsInField hn_K (hS p hp)⟩
    · intro c' r' h; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj h)
      exact ⟨hS c hc, dist_pos.mpr hab, dist_sq_mem_of_coordsInField (hS a ha) (hS b hb)⟩
    · ext y; rw [compassCircle3_def, Set.mem_inter_iff, mem_rulerPlane3_iff_inner_cross3 hnc,
        compassSphere3_def]; simp [affineSet, n, and_comm]

private lemma sphere_inter_sphere_eq {c₀ c₁ y : EuclideanSpace ℝ (Fin 3)} {r₀ r₁ : ℝ}
    (hr₁ : 0 < r₁) :
    y ∈ Metric.sphere c₀ r₀ ∧ y ∈ Metric.sphere c₁ r₁ ↔
      y ∈ Metric.sphere c₀ r₀ ∧
        ⟪(2 : ℝ) • (c₀ - c₁), y⟫ = ‖c₀‖ ^ 2 - ‖c₁‖ ^ 2 - r₀ ^ 2 + r₁ ^ 2 := by
  have hnorm_sub : ∀ c : EuclideanSpace ℝ (Fin 3),
      ‖y - c‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪c, y⟫ + ‖c‖ ^ 2 := fun c ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm y c, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  have hrad : ‖y - c₀‖ ^ 2 - ‖y - c₁‖ ^ 2 =
      -⟪(2 : ℝ) • (c₀ - c₁), y⟫ + (‖c₀‖ ^ 2 - ‖c₁‖ ^ 2) := by
    rw [hnorm_sub c₀, hnorm_sub c₁, real_inner_smul_left, inner_sub_left]; ring
  rw [Metric.mem_sphere, Metric.mem_sphere, dist_eq_norm, dist_eq_norm]; constructor
  · rintro ⟨h0, h1⟩; refine ⟨h0, ?_⟩
    have h0sq : ‖y - c₀‖ ^ 2 = r₀ ^ 2 := by rw [h0]
    have h1sq : ‖y - c₁‖ ^ 2 = r₁ ^ 2 := by rw [h1]
    linarith [hrad]
  · rintro ⟨h0, hlin⟩; refine ⟨h0, ?_⟩
    have h0sq : ‖y - c₀‖ ^ 2 = r₀ ^ 2 := by rw [h0]
    have h1sq : ‖y - c₁‖ ^ 2 = r₁ ^ 2 := by linarith [hrad]
    exact (sq_eq_sq₀ (norm_nonneg _) hr₁.le).mp h1sq

private lemma exists_hyperplanes_of_finset_loci {K : IntermediateField ℚ ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : ∀ p ∈ S, CoordsInField K p)
    (F : Finset (Set (EuclideanSpace ℝ (Fin 3)))) (hFl : ∀ L ∈ F, IsEuclideanLocus S L) :
    ∃ (H : Finset (EuclideanSpace ℝ (Fin 3) × ℝ)) (sp : Option (EuclideanSpace ℝ (Fin 3) × ℝ)),
      (∀ h ∈ H, CoordsInField K h.1 ∧ h.2 ∈ K) ∧
        (∀ c r, sp = some (c, r) → CoordsInField K c ∧ 0 < r ∧ r ^ 2 ∈ K) ∧
        (⋂ L ∈ F, L) = match sp with
          | none => affineSet H
          | some (c, r) => Metric.sphere c r ∩ affineSet H := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨∅, none, fun _ h ↦ by simp at h, fun _ _ h ↦ by simp at h, ?_⟩
    ext y; simp [affineSet]
  | @insert L F' _ ih =>
    obtain ⟨H₁, sp₁, hH₁, hsp₁, heq₁⟩ :=
      exists_hyperplanes_of_locus hS (hFl L (Finset.mem_insert_self L F'))
    obtain ⟨H₂, sp₂, hH₂, hsp₂, heq₂⟩ := ih fun M hM ↦ hFl M (Finset.mem_insert_of_mem hM)
    have hinter : (⋂ M ∈ insert L F', M) = L ∩ ⋂ M ∈ F', M := by
      ext y; simp only [Set.mem_iInter₂, Finset.mem_insert, Set.mem_inter_iff]
      exact ⟨fun hy ↦ ⟨hy L (Or.inl rfl), fun M hM ↦ hy M (Or.inr hM)⟩,
        fun ⟨hyL, hyF'⟩ M hM ↦ hM.elim (fun hML ↦ hML ▸ hyL) (hyF' M)⟩
    have hunion_H : ∀ h ∈ H₁ ∪ H₂, CoordsInField K h.1 ∧ h.2 ∈ K := fun h hh ↦
      (Finset.mem_union.mp hh).elim (hH₁ h) (hH₂ h)
    have haff_union : ∀ y : EuclideanSpace ℝ (Fin 3),
        y ∈ affineSet (H₁ ∪ H₂) ↔ y ∈ affineSet H₁ ∧ y ∈ affineSet H₂ := fun y ↦ by
      simp only [mem_affineSet_iff, Finset.mem_union]
      exact ⟨fun hy ↦ ⟨fun h hh ↦ hy h (Or.inl hh), fun h hh ↦ hy h (Or.inr hh)⟩,
        fun ⟨hy1, hy2⟩ h hh ↦ hh.elim (hy1 h) (hy2 h)⟩
    rcases sp₁ with _ | ⟨c₁, r₁⟩ <;> rcases sp₂ with _ | ⟨c₂, r₂⟩
    · refine ⟨H₁ ∪ H₂, none, hunion_H, fun _ _ h ↦ by simp at h, ?_⟩
      ext y; rw [hinter, Set.mem_inter_iff, heq₁, heq₂, haff_union]
    · refine ⟨H₁ ∪ H₂, some (c₂, r₂), hunion_H, hsp₂, ?_⟩
      ext y; rw [hinter, Set.mem_inter_iff, heq₁, heq₂, Set.mem_inter_iff, Set.mem_inter_iff,
        haff_union]; tauto
    · refine ⟨H₁ ∪ H₂, some (c₁, r₁), hunion_H, hsp₁, ?_⟩
      ext y; rw [hinter, Set.mem_inter_iff, heq₁, heq₂, Set.mem_inter_iff, Set.mem_inter_iff,
        haff_union]; tauto
    · obtain ⟨hc₁, _, hr₁_sq⟩ := hsp₁ c₁ r₁ rfl
      obtain ⟨hc₂, hr₂_pos, hr₂_sq⟩ := hsp₂ c₂ r₂ rfl
      let hn : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • (c₁ - c₂)
      let hd : ℝ := ‖c₁‖ ^ 2 - ‖c₂‖ ^ 2 - r₁ ^ 2 + r₂ ^ 2
      refine ⟨insert (hn, hd) (H₁ ∪ H₂), some (c₁, r₁), ?_, hsp₁, ?_⟩
      · intro h hh; rcases Finset.mem_insert.mp hh with rfl | hh'
        · refine ⟨?_, K.add_mem (K.sub_mem (K.sub_mem (norm_sq_mem_of_coordsInField hc₁)
              (norm_sq_mem_of_coordsInField hc₂)) hr₁_sq) hr₂_sq⟩
          change CoordsInField K ((2 : ℝ) • (c₁ - c₂))
          have h2K : (2 : ℝ) ∈ K := by
            rw [← one_add_one_eq_two]; exact K.add_mem K.one_mem K.one_mem
          exact coordsInField_smul h2K (coordsInField_sub hc₁ hc₂)
        · exact hunion_H h hh'
      · ext y; rw [hinter, Set.mem_inter_iff, heq₁, heq₂, Set.mem_inter_iff, Set.mem_inter_iff,
          Set.mem_inter_iff]
        have haff_ins : y ∈ affineSet (insert (hn, hd) (H₁ ∪ H₂)) ↔
            ⟪hn, y⟫ = hd ∧ y ∈ affineSet H₁ ∧ y ∈ affineSet H₂ := by
          rw [mem_affineSet_iff]; constructor
          · intro hy; refine ⟨hy (hn, hd) (Finset.mem_insert_self _ _), ?_⟩
            rw [← haff_union]; intro h hh; exact hy h (Finset.mem_insert_of_mem hh)
          · rintro ⟨hlin, hy12⟩ h hh; rcases Finset.mem_insert.mp hh with rfl | hh'
            · exact hlin
            · exact ((haff_union y).mpr hy12) h hh'
        rw [haff_ins]
        have hsp := sphere_inter_sphere_eq (c₀ := c₁) (c₁ := c₂) (y := y) (r₀ := r₁) hr₂_pos
        tauto

/-! ### 5. One-Step Quadratic Extension and Wantzel Quadratic-Tower Theorems -/

/-- **One-step Wantzel field extension lemma**: if every point of `S` has coordinates in `K`,
and `x` lies in a finite intersection `⋂ L ∈ F, L` of admissible 3D loci generated by `S`, then
there exists `α : ℝ` with `α ^ 2 ∈ K` such that `x` has coordinates in `K ⊔ ℚ⟮α⟯`. -/
theorem exists_sq_mem_coordsInField_of_step {K : IntermediateField ℚ ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : ∀ p ∈ S, CoordsInField K p)
    {F : Finset (Set (EuclideanSpace ℝ (Fin 3)))}
    (hFn : F.Nonempty) (hFl : ∀ L ∈ F, IsEuclideanLocus S L)
    (hFf : (⋂ L ∈ F, L).Finite) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ⋂ L ∈ F, L) :
    ∃ α : ℝ, α ^ 2 ∈ K ∧ CoordsInField (K ⊔ ℚ⟮α⟯) x := by
  classical
  obtain ⟨L₀, hL₀⟩ := hFn
  have hF_eq : F = insert L₀ (F.erase L₀) := (Finset.insert_erase hL₀).symm
  have hFl' : ∀ L ∈ insert L₀ (F.erase L₀), IsEuclideanLocus S L := fun L hL ↦
    hFl L (hF_eq ▸ hL)
  obtain ⟨H, sp, hH, hsp, heq⟩ :=
    exists_hyperplanes_of_finset_loci hS (insert L₀ (F.erase L₀)) hFl'
  rw [hF_eq, heq] at hFf hx
  cases sp with
  | none =>
    have hxK := coordsInField_of_affineSet_finite hH hFf hx
    exact ⟨0, by simp [K.zero_mem], coordsInField_mono le_sup_left hxK⟩
  | some cr =>
    rcases cr with ⟨c₀, r₀⟩
    obtain ⟨hc₀, hr₀_pos, hr₀_sq⟩ := hsp c₀ r₀ rfl
    exact exists_sq_mem_coordsInField_of_sphere_affineSet hc₀ hr₀_pos hr₀_sq hH hFf hx

private lemma exists_isQuadraticTower_of_constructibleInSteps {K : IntermediateField ℚ ℝ}
    {S₀ : Set (EuclideanSpace ℝ (Fin 3))} (hS₀ : ∀ p ∈ S₀, CoordsInField K p)
    {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin 3))} (h : ConstructibleInSteps S₀ k S) :
    ∃ M : IntermediateField ℚ ℝ,
      IntermediateField.IsQuadraticTower K M ∧ ∀ p ∈ S, CoordsInField M p := by
  induction h with
  | zero => exact ⟨K, .self K, hS₀⟩
  | @step m Sm hSm F hFn hFl hFf x hx ih =>
    obtain ⟨M, hM_tower, hM_coords⟩ := ih
    obtain ⟨α, hα_sq, hx_coords⟩ :=
      exists_sq_mem_coordsInField_of_step hM_coords hFn hFl hFf hx
    refine ⟨M ⊔ ℚ⟮α⟯, .step α hα_sq hM_tower, ?_⟩
    intro p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hpSm
    · exact hx_coords
    · exact coordsInField_mono le_sup_left (hM_coords p hpSm)

/-- **3D Wantzel quadratic-tower theorem**: if all initial points in `S₀` have coordinates in `K`
and `x` is Euclidean constructible from `S₀`, then there is a quadratic tower `M` over `K`
containing all three coordinates of `x`. -/
theorem exists_isQuadraticTower_of_isEuclideanConstructible {K : IntermediateField ℚ ℝ}
    {S₀ : Set (EuclideanSpace ℝ (Fin 3))} (hS₀ : ∀ p ∈ S₀, CoordsInField K p)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : IsEuclideanConstructible S₀ x) :
    ∃ M : IntermediateField ℚ ℝ, IntermediateField.IsQuadraticTower K M ∧ CoordsInField M x := by
  obtain ⟨k, S, hSk, hxS⟩ := hx
  obtain ⟨M, hM_tower, hM_coords⟩ := exists_isQuadraticTower_of_constructibleInSteps hS₀ hSk
  exact ⟨M, hM_tower, hM_coords x hxS⟩

/-- Every coordinate `x i` of a point Euclidean constructible from rational-coordinate base points
generates a quadratically solvable field `ℚ⟮x i⟯` over `⊥ : IntermediateField ℚ ℝ`. -/
theorem isQuadraticallySolvable_coord_of_isEuclideanConstructible
    {S₀ : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₀ : ∀ p ∈ S₀, CoordsInField (⊥ : IntermediateField ℚ ℝ) p)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : IsEuclideanConstructible S₀ x) :
    ∀ i : Fin 3, IntermediateField.IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮x i⟯ := by
  obtain ⟨M, hM_tower, hM_coords⟩ :=
    exists_isQuadraticTower_of_isEuclideanConstructible hS₀ hx
  intro i
  exact ⟨M, IntermediateField.adjoin_simple_le_iff.mpr (hM_coords i), hM_tower⟩

/-- **3D Wantzel degree-divisibility obstruction**: every coordinate `x i` of a point Euclidean
constructible from rational-coordinate base points satisfies `[ℚ⟮x i⟯ : ℚ] ∣ 2 ^ m` for some
`m : ℕ`. -/
theorem exists_finrank_dvd_two_pow_of_isEuclideanConstructible
    {S₀ : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₀ : ∀ p ∈ S₀, CoordsInField (⊥ : IntermediateField ℚ ℝ) p)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : IsEuclideanConstructible S₀ x) :
    ∀ i : Fin 3, ∃ m : ℕ, Module.finrank ℚ ℚ⟮x i⟯ ∣ 2 ^ m := by
  intro i
  obtain ⟨m, hm⟩ :=
    (isQuadraticallySolvable_coord_of_isEuclideanConstructible hS₀ hx i).exists_finrank_dvd_two_pow
      bot_le
  refine ⟨m, ?_⟩
  have hmul := Module.finrank_mul_finrank ℚ ↥(⊥ : IntermediateField ℚ ℝ)
    ↥(IntermediateField.extendScalars (bot_le (a := ℚ⟮x i⟯)))
  rw [IntermediateField.finrank_bot, one_mul] at hmul
  have heq : Module.finrank ℚ ↥(IntermediateField.extendScalars (bot_le (a := ℚ⟮x i⟯))) =
      Module.finrank ℚ ↥ℚ⟮x i⟯ := by
    have hr := IntermediateField.extendScalars_restrictScalars (bot_le (a := ℚ⟮x i⟯))
    exact (IntermediateField.equivOfEq hr).toLinearEquiv.finrank_eq
  rw [hmul, heq] at hm
  exact hm

end Papers.arxiv_2307_00034

end
