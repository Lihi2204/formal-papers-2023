module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Jan Draisma, Oskar
   Henriksson, Annachiara Korchmaros, Kaie Kubjas, "3D genome reconstruction from partially
   phased Hi-C data", arXiv:2301.11764 (v2), https://arxiv.org/abs/2301.11764v2, DOI:
   https://doi.org/10.1007/s11538-024-01263-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Ambiguous Contact System, Rigid Symmetry Orbits, and 66-Dimensional Gauge Slice

This module formalizes the geometric carriers, rigid-motion equivalence relations, and linear gauge
slice for diploid 3D genome reconstruction from purely unphased (ambiguous) Hi-C contact counts on
`12` homologous bead pairs at conversion exponent `α = -2`, proved under standard Lean axioms.

For `12` ambiguous homologous bead pairs `(x_i, y_i) ∈ ℝ³ × ℝ³` (`24` beads in `72` real
coordinates), the `66` strict upper-triangular contact equations
`‖x_i - x_j‖ ^ (-2 : ℝ) + ‖x_i - y_j‖ ^ (-2 : ℝ) + ‖y_i - x_j‖ ^ (-2 : ℝ) + ‖y_i - y_j‖ ^ (-2 : ℝ)`
`= c_{ij}` (`0 ≤ i < j < 12`) are invariant under Euclidean rigid transformations. We construct an
explicit `66`-dimensional linear gauge slice fixing `x₀ = 0`, `y₀ ∈ ℝ e₀`, and
`x₁ ∈ span {e₀, e₁}`, prove that every `12`-locus configuration is rigid-equivalent to a point in
this slice, and show that finiteness of solution fibers modulo arbitrary Euclidean rigid
transformations (`EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)`) is equivalent to
finiteness modulo orientation-preserving rigid motions (`SO(3, ℝ) ⋉ ℝ³`).

## Main declarations

* `Papers.arxiv_2301_11764.UpperPair12`, `Papers.arxiv_2301_11764.card_upperPair12`: the `66`
  strict upper-triangular locus pairs `{(i, j) ∈ Fin 12 × Fin 12 | i < j}`.
* `Papers.arxiv_2301_11764.Config12`, `Papers.arxiv_2301_11764.IsNonCoincident12`,
  `Papers.arxiv_2301_11764.ambiguousContactMap12`, `Papers.arxiv_2301_11764.ambiguousSolSet12`:
  `12`-locus diploid configurations in `EuclideanSpace ℝ (Fin 3)`, the inter-locus non-coincidence
  domain, the `α = -2` ambiguous contact map, and its fiber solution sets.
* `Papers.arxiv_2301_11764.RigidEquiv12`, `Papers.arxiv_2301_11764.rigidSetoid12`,
  `Papers.arxiv_2301_11764.ProperRigidEquiv12`, `Papers.arxiv_2301_11764.properRigidSetoid12`,
  `Papers.arxiv_2301_11764.finite_quotient_rigidSetoid12_iff_properRigidSetoid12`: equivalence up
  to arbitrary Euclidean isometries and up to `SO(3, ℝ) ⋉ ℝ³`, together with equivalence of orbit
  finiteness under both symmetry groups.
* `Papers.arxiv_2301_11764.sliceVarIdx`, `Papers.arxiv_2301_11764.sliceBeadCoord`,
  `Papers.arxiv_2301_11764.sliceEmbed`, `Papers.arxiv_2301_11764.sliceProject`,
  `Papers.arxiv_2301_11764.exists_rigidEquiv12_sliceEmbed`: the `66`-dimensional linear gauge
  slice and universal orbit-slice intersection.

## Source correspondence

* , ,
  : `UpperPair12`, `Config12`, `IsNonCoincident12`,
  `ambiguousContactMap12`, `ambiguousSolSet12`, `RigidEquiv12`, `ProperRigidEquiv12`.
* :
  `finite_quotient_rigidSetoid12_iff_properRigidSetoid12`, `sliceEmbed`,
  `exists_rigidEquiv12_sliceEmbed`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11764

open Set
open scoped Matrix

/-! ### Carriers, Non-Coincidence Domain, Ambiguous Contact Map & Rigid Equivalence -/

/-- Strict upper-triangular pairs `(i, j)` of `12` diploid genomic loci with `i < j`. -/
abbrev UpperPair12 : Type := {p : Fin 12 × Fin 12 // p.1 < p.2}

/-- There are exactly `66` strict upper-triangular pairs among `12` loci. -/
theorem card_upperPair12 : Fintype.card UpperPair12 = 66 := by
  decide

/-- Spatial configuration of `12` diploid homologous bead pairs `(x_i, y_i)` in `ℝ³`. -/
abbrev Config12 : Type :=
  Fin 12 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)

/-- Inter-locus non-coincidence condition ensuring all four pairwise distances between distinct
diploid loci `i < j` are strictly nonzero (guarding `0 ^ (-2 : ℝ)`). -/
def IsNonCoincident12 (q : Config12) : Prop :=
  ∀ p : UpperPair12,
    (q p.1.1).1 ≠ (q p.1.2).1 ∧
    (q p.1.1).1 ≠ (q p.1.2).2 ∧
    (q p.1.1).2 ≠ (q p.1.2).1 ∧
    (q p.1.1).2 ≠ (q p.1.2).2

/-- Definitional unfolding of `IsNonCoincident12`. -/
theorem isNonCoincident12_def (q : Config12) :
    IsNonCoincident12 q ↔
      ∀ p : UpperPair12,
        (q p.1.1).1 ≠ (q p.1.2).1 ∧
        (q p.1.1).1 ≠ (q p.1.2).2 ∧
        (q p.1.1).2 ≠ (q p.1.2).1 ∧
        (q p.1.1).2 ≠ (q p.1.2).2 := by
  rfl

/-- The unphased (ambiguous) Hi-C power-law contact map at conversion exponent `α = -2`, assigning
to each strict upper-triangular locus pair `i < j` the sum of the four inverse-square distances
between `{x_i, y_i}` and `{x_j, y_j}`. -/
noncomputable def ambiguousContactMap12 (q : Config12) (p : UpperPair12) : ℝ :=
  ‖(q p.1.1).1 - (q p.1.2).1‖ ^ (-2 : ℝ) +
  ‖(q p.1.1).1 - (q p.1.2).2‖ ^ (-2 : ℝ) +
  ‖(q p.1.1).2 - (q p.1.2).1‖ ^ (-2 : ℝ) +
  ‖(q p.1.1).2 - (q p.1.2).2‖ ^ (-2 : ℝ)

/-- Definitional unfolding of `ambiguousContactMap12`. -/
theorem ambiguousContactMap12_def (q : Config12) (p : UpperPair12) :
    ambiguousContactMap12 q p =
      ‖(q p.1.1).1 - (q p.1.2).1‖ ^ (-2 : ℝ) +
      ‖(q p.1.1).1 - (q p.1.2).2‖ ^ (-2 : ℝ) +
      ‖(q p.1.1).2 - (q p.1.2).1‖ ^ (-2 : ℝ) +
      ‖(q p.1.1).2 - (q p.1.2).2‖ ^ (-2 : ℝ) := by
  rfl

/-- Inverse-square-norm rewrite for `ambiguousContactMap12`. -/
@[simp, grind =]
theorem ambiguousContactMap12_eq_inv_sq (q : Config12) (p : UpperPair12) :
    ambiguousContactMap12 q p =
      (‖(q p.1.1).1 - (q p.1.2).1‖ ^ 2)⁻¹ +
      (‖(q p.1.1).1 - (q p.1.2).2‖ ^ 2)⁻¹ +
      (‖(q p.1.1).2 - (q p.1.2).1‖ ^ 2)⁻¹ +
      (‖(q p.1.1).2 - (q p.1.2).2‖ ^ 2)⁻¹ := by
  have hpow (r : ℝ) : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, _root_.zpow_neg]
    simp [sq]
  simp only [ambiguousContactMap12, hpow]

/-- The set of non-coincident `12`-locus diploid configurations realizing a prescribed vector
`c : UpperPair12 → ℝ` of `66` ambiguous contact counts for `α = -2`. -/
def ambiguousSolSet12 (c : UpperPair12 → ℝ) : Set Config12 :=
  {q : Config12 | IsNonCoincident12 q ∧ ambiguousContactMap12 q = c}

/-- Definitional unfolding of `ambiguousSolSet12`. -/
theorem ambiguousSolSet12_def (c : UpperPair12 → ℝ) :
    ambiguousSolSet12 c = {q : Config12 | IsNonCoincident12 q ∧ ambiguousContactMap12 q = c} := by
  rfl

/-- Membership characterization for `ambiguousSolSet12`. -/
@[simp, grind =]
theorem mem_ambiguousSolSet12_iff {c : UpperPair12 → ℝ} {q : Config12} :
    q ∈ ambiguousSolSet12 c ↔ IsNonCoincident12 q ∧ ambiguousContactMap12 q = c := by
  rfl

/-- Equivalence of `12`-locus configurations up to a global rigid transformation (translation,
rotation, and reflection), modeled by an isometric bijection of `EuclideanSpace ℝ (Fin 3)`. -/
def RigidEquiv12 (q₁ q₂ : Config12) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3),
    ∀ i : Fin 12, q₂ i = (g (q₁ i).1, g (q₁ i).2)

/-- Definitional unfolding of `RigidEquiv12`. -/
theorem rigidEquiv12_def (q₁ q₂ : Config12) :
    RigidEquiv12 q₁ q₂ ↔
      ∃ g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3),
        ∀ i : Fin 12, q₂ i = (g (q₁ i).1, g (q₁ i).2) := by
  rfl

/-- `RigidEquiv12` is reflexive. -/
theorem RigidEquiv12.refl (q : Config12) : RigidEquiv12 q q :=
  ⟨IsometryEquiv.refl _, fun _ ↦ rfl⟩

/-- `RigidEquiv12` is symmetric. -/
theorem RigidEquiv12.symm {q₁ q₂ : Config12} (h : RigidEquiv12 q₁ q₂) : RigidEquiv12 q₂ q₁ := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g.symm, fun i ↦ ?_⟩
  have hi := hg i
  exact Prod.ext (by simp [hi]) (by simp [hi])

/-- `RigidEquiv12` is transitive. -/
theorem RigidEquiv12.trans {q₁ q₂ q₃ : Config12}
    (h₁₂ : RigidEquiv12 q₁ q₂) (h₂₃ : RigidEquiv12 q₂ q₃) : RigidEquiv12 q₁ q₃ := by
  obtain ⟨g₁, hg₁⟩ := h₁₂
  obtain ⟨g₂, hg₂⟩ := h₂₃
  refine ⟨g₁.trans g₂, fun i ↦ ?_⟩
  rw [hg₂ i, hg₁ i]
  rfl

/-- Equivalence relation (`Setoid`) on `Config12` induced by global rigid transformations. -/
def rigidSetoid12 : Setoid Config12 where
  r := RigidEquiv12
  iseqv := ⟨RigidEquiv12.refl, RigidEquiv12.symm, RigidEquiv12.trans⟩

/-- Relation rewrite for `rigidSetoid12`. -/
@[simp]
theorem rigidSetoid12_rel (q₁ q₂ : Config12) : rigidSetoid12.r q₁ q₂ ↔ RigidEquiv12 q₁ q₂ := by
  rfl

/-- Global rigid transformations preserve the inter-locus non-coincidence domain. -/
theorem RigidEquiv12.isNonCoincident12_iff {q₁ q₂ : Config12} (h : RigidEquiv12 q₁ q₂) :
    IsNonCoincident12 q₁ ↔ IsNonCoincident12 q₂ := by
  obtain ⟨g, hg⟩ := h
  simp only [IsNonCoincident12, hg, ne_eq, g.injective.eq_iff]

/-- Global rigid transformations preserve the `α = -2` ambiguous contact map. -/
theorem RigidEquiv12.ambiguousContactMap12_eq {q₁ q₂ : Config12} (h : RigidEquiv12 q₁ q₂) :
    ambiguousContactMap12 q₁ = ambiguousContactMap12 q₂ := by
  obtain ⟨g, hg⟩ := h
  have hnorm (x y : EuclideanSpace ℝ (Fin 3)) : ‖g x - g y‖ = ‖x - y‖ := by
    simpa only [dist_eq_norm] using g.dist_eq x y
  ext p
  simp only [ambiguousContactMap12, hg, hnorm]

/-- Global rigid transformations preserve membership in every ambiguous contact solution fiber. -/
theorem RigidEquiv12.mem_ambiguousSolSet12_iff_of_equiv {c : UpperPair12 → ℝ} {q₁ q₂ : Config12}
    (h : RigidEquiv12 q₁ q₂) :
    q₁ ∈ ambiguousSolSet12 c ↔ q₂ ∈ ambiguousSolSet12 c := by
  rw [mem_ambiguousSolSet12_iff, mem_ambiguousSolSet12_iff, h.isNonCoincident12_iff,
    h.ambiguousContactMap12_eq]

/-- Orientation-preserving (proper) rigid equivalence of `12`-locus configurations under the
action of `SO(3, ℝ) ⋉ ℝ³`: `z ↦ R z + b` with `R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
def ProperRigidEquiv12 (q₁ q₂ : Config12) : Prop :=
  ∃ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3)),
    ∀ i : Fin 12,
      q₂ i = (Matrix.toEuclideanLin R.1 (q₁ i).1 + b, Matrix.toEuclideanLin R.1 (q₁ i).2 + b)

/-- Definitional unfolding of `ProperRigidEquiv12`. -/
theorem properRigidEquiv12_def (q₁ q₂ : Config12) :
    ProperRigidEquiv12 q₁ q₂ ↔
      ∃ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : EuclideanSpace ℝ (Fin 3)),
        ∀ i : Fin 12,
          q₂ i = (Matrix.toEuclideanLin R.1 (q₁ i).1 + b, Matrix.toEuclideanLin R.1 (q₁ i).2 + b) :=
  by rfl

/-- Orthogonal `3 × 3` real matrices act norm-preservingly on `EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_toEuclideanLin_orthogonal (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖Matrix.toEuclideanLin A x‖ = ‖x‖ := by
  have hAT : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hA
  have hsq : ‖Matrix.toEuclideanLin A x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ∑ i : Fin 3, (A *ᵥ x.ofLp) i * (A *ᵥ x.ofLp) i = ∑ i : Fin 3, x.ofLp i * x.ofLp i
    have hdot : dotProduct (A *ᵥ x.ofLp) (A *ᵥ x.ofLp) = dotProduct x.ofLp x.ofLp := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hAT, Matrix.vecMul_one]
    simpa only [dotProduct, mul_comm] using hdot
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Every proper rigid equivalence (`SO(3, ℝ) ⋉ ℝ³`) is a Euclidean rigid equivalence. -/
theorem ProperRigidEquiv12.toRigidEquiv12 {q₁ q₂ : Config12} (h : ProperRigidEquiv12 q₁ q₂) :
    RigidEquiv12 q₁ q₂ := by
  obtain ⟨R, b, hRb⟩ := h
  have hR_orth : R.1 ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.1 R.2).1
  have hR_inv : R.1ᵀ * R.1 = 1 ∧ R.1 * R.1ᵀ = 1 :=
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hR_orth,
      (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hR_orth⟩
  let eLin : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := Matrix.toEuclideanLin R.1
      invFun := Matrix.toEuclideanLin R.1ᵀ
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x ↦ by
        change (Matrix.toLpLin 2 2 R.1ᵀ ∘ₗ Matrix.toLpLin 2 2 R.1) x = x
        rw [← Matrix.toLpLin_mul_same, hR_inv.1, Matrix.toLpLin_one, LinearMap.id_apply]
      right_inv := fun x ↦ by
        change (Matrix.toLpLin 2 2 R.1 ∘ₗ Matrix.toLpLin 2 2 R.1ᵀ) x = x
        rw [← Matrix.toLpLin_mul_same, hR_inv.2, Matrix.toLpLin_one, LinearMap.id_apply]
      norm_map' := norm_toEuclideanLin_orthogonal R.1 hR_orth }
  refine ⟨eLin.toIsometryEquiv.trans (IsometryEquiv.addRight b), fun i ↦ ?_⟩
  exact hRb i

/-- `ProperRigidEquiv12` is an equivalence relation on `Config12`. -/
def properRigidSetoid12 : Setoid Config12 where
  r := ProperRigidEquiv12
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro q
      refine ⟨1, 0, fun i ↦ ?_⟩
      change q i = (Matrix.toLpLin 2 2 (1 : Matrix (Fin 3) (Fin 3) ℝ) (q i).1 + 0,
        Matrix.toLpLin 2 2 (1 : Matrix (Fin 3) (Fin 3) ℝ) (q i).2 + 0)
      simp
    · rintro q₁ q₂ ⟨R, b, h⟩
      refine ⟨R⁻¹, -(Matrix.toEuclideanLin (R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 b),
        fun i ↦ ?_⟩
      have hmul : (R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 * R.1 = 1 :=
        congrArg Subtype.val (inv_mul_cancel R)
      have hact (v : EuclideanSpace ℝ (Fin 3)) :
          Matrix.toEuclideanLin (R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1
            (Matrix.toEuclideanLin R.1 v + b) +
            -(Matrix.toEuclideanLin (R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 b) = v := by
        rw [map_add, add_neg_cancel_right]
        change (Matrix.toLpLin 2 2 (R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 ∘ₗ
          Matrix.toLpLin 2 2 R.1) v = v
        rw [← Matrix.toLpLin_mul_same, hmul, Matrix.toLpLin_one, LinearMap.id_apply]
      rw [h i]
      exact Prod.ext (hact (q₁ i).1).symm (hact (q₁ i).2).symm
    · rintro q₁ q₂ q₃ ⟨R₁, b₁, h₁⟩ ⟨R₂, b₂, h₂⟩
      refine ⟨R₂ * R₁, Matrix.toEuclideanLin R₂.1 b₁ + b₂, fun i ↦ ?_⟩
      have hact (v : EuclideanSpace ℝ (Fin 3)) :
          Matrix.toEuclideanLin R₂.1 (Matrix.toEuclideanLin R₁.1 v + b₁) + b₂ =
            Matrix.toEuclideanLin (R₂ * R₁).1 v + (Matrix.toEuclideanLin R₂.1 b₁ + b₂) := by
        rw [map_add, add_assoc]
        congr 1
        change (Matrix.toLpLin 2 2 R₂.1 ∘ₗ Matrix.toLpLin 2 2 R₁.1) v =
          Matrix.toLpLin 2 2 (R₂.1 * R₁.1) v
        rw [Matrix.toLpLin_mul_same]
      rw [h₂ i, h₁ i]
      exact Prod.ext (hact (q₁ i).1) (hact (q₁ i).2)

/-- Relation rewrite for `properRigidSetoid12`. -/
@[simp]
theorem properRigidSetoid12_rel (q₁ q₂ : Config12) :
    properRigidSetoid12.r q₁ q₂ ↔ ProperRigidEquiv12 q₁ q₂ := by
  rfl

/-- Mirror reflection across the `(x, y)`-plane in `ℝ³` (`diag(1, 1, -1)`). -/
private def mirrorMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, -1]

private lemma mirrorMatrix3_mul_self : mirrorMatrix3 * mirrorMatrix3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mirrorMatrix3]

private lemma mirrorMatrix3_transpose : mirrorMatrix3ᵀ = mirrorMatrix3 := by
  simp [mirrorMatrix3]

private lemma mirrorMatrix3_mem_orthogonalGroup :
    mirrorMatrix3 ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, mirrorMatrix3_transpose, mirrorMatrix3_mul_self]

private lemma mirrorMatrix3_det : mirrorMatrix3.det = -1 := by
  simp [mirrorMatrix3, Matrix.det_diagonal, Fin.prod_univ_three]

/-- Mirror reflection `z ↦ diag(1, 1, -1) z` applied beadwise to a `12`-locus configuration. -/
private noncomputable def mirrorConfig12 (q : Config12) : Config12 :=
  fun i ↦ (Matrix.toEuclideanLin mirrorMatrix3 (q i).1, Matrix.toEuclideanLin mirrorMatrix3 (q i).2)

/-- Every Euclidean rigid equivalence between `q₁` and `q₂` either is a proper (`SO(3, ℝ) ⋉ ℝ³`)
rigid equivalence or becomes one after reflecting `q₁` by `diag(1, 1, -1)`. -/
private lemma properRigidEquiv12_or_mirror_of_rigidEquiv12 {q₁ q₂ : Config12}
    (h : RigidEquiv12 q₁ q₂) :
    ProperRigidEquiv12 q₁ q₂ ∨ ProperRigidEquiv12 (mirrorConfig12 q₁) q₂ := by
  obtain ⟨g, hg⟩ := h
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := g.toRealLinearIsometryEquiv
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.toEuclideanLin.symm L.toLinearEquiv.toLinearMap
  have hA_apply (v : EuclideanSpace ℝ (Fin 3)) : Matrix.toEuclideanLin A v = g v - g 0 := by
    have hL : Matrix.toEuclideanLin A v = L v := by
      simp [A]
    rw [hL, IsometryEquiv.toRealLinearIsometryEquiv_apply]
  have hA_orth : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    have hij : inner ℝ (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1)) =
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) :=
      L.inner_map_map _ _
    have hLi (k : Fin 3) : L (EuclideanSpace.single k 1) =
        WithLp.toLp 2 (fun r ↦ A r k) := by
      have h1 : L (EuclideanSpace.single k 1) = Matrix.toEuclideanLin A (EuclideanSpace.single k 1)
        := by simp [A]
      rw [h1]
      ext r
      change Matrix.mulVec A (Pi.single k (1 : ℝ)) r = A r k
      simp
    rw [hLi i, hLi j] at hij
    have hsingle : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
      simp [Matrix.one_apply]
    rw [hsingle] at hij
    simpa [PiLp.inner_apply, Matrix.mul_apply, mul_comm] using hij
  have hdet_sq : A.det ^ 2 = 1 := by
    have hmul := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hA_orth)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hmul
    exact hmul
  rcases sq_eq_one_iff.1 hdet_sq with hdet1 | hdet_neg1
  · refine Or.inl ⟨⟨A, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨hA_orth, hdet1⟩⟩, g 0, fun i ↦ ?_⟩
    rw [hg i]
    exact Prod.ext (by simp [hA_apply]) (by simp [hA_apply])
  · let A' : Matrix (Fin 3) (Fin 3) ℝ := A * mirrorMatrix3
    have hA'_orth : A' ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      Submonoid.mul_mem _ hA_orth mirrorMatrix3_mem_orthogonalGroup
    have hA'_det : A'.det = 1 := by
      rw [Matrix.det_mul, hdet_neg1, mirrorMatrix3_det]
      norm_num
    refine Or.inr ⟨⟨A', Matrix.mem_specialOrthogonalGroup_iff.2 ⟨hA'_orth, hA'_det⟩⟩, g 0,
      fun i ↦ ?_⟩
    have hcomp (v : EuclideanSpace ℝ (Fin 3)) :
        Matrix.toEuclideanLin A' (Matrix.toEuclideanLin mirrorMatrix3 v) + g 0 = g v := by
      have hmul : Matrix.toEuclideanLin A' (Matrix.toEuclideanLin mirrorMatrix3 v) =
          Matrix.toEuclideanLin A v := by
        change (Matrix.toLpLin 2 2 A' ∘ₗ Matrix.toLpLin 2 2 mirrorMatrix3) v =
          Matrix.toLpLin 2 2 A v
        rw [← Matrix.toLpLin_mul_same]
        have hAm : A' * mirrorMatrix3 = A := by
          simp [A', mul_assoc, mirrorMatrix3_mul_self]
        rw [hAm]
      rw [hmul, hA_apply, sub_add_cancel]
    rw [hg i]
    exact Prod.ext (hcomp (q₁ i).1).symm (hcomp (q₁ i).2).symm

/-- A subset `S ⊆ Config12` meets only finitely many full Euclidean rigid equivalence classes if and
only if it meets only finitely many proper (`SO(3, ℝ) ⋉ ℝ³`) rigid equivalence classes (each full
`O(3) ⋉ ℝ³` orbit splits into at most two `SO(3) ⋉ ℝ³` orbits). -/
theorem finite_quotient_rigidSetoid12_iff_properRigidSetoid12 (S : Set Config12) :
    (Quotient.mk rigidSetoid12 '' S).Finite ↔
      (Quotient.mk properRigidSetoid12 '' S).Finite := by
  constructor
  · intro hfin
    classical
    let πFull : Config12 → Quotient rigidSetoid12 := Quotient.mk rigidSetoid12
    let πProp : Config12 → Quotient properRigidSetoid12 := Quotient.mk properRigidSetoid12
    have hne : ∀ c : πFull '' S, ∃ q ∈ S, πFull q = c.1 := fun c ↦ c.2
    choose rep hrepS hrep_eq using hne
    let T : Set (Quotient properRigidSetoid12) :=
      (fun c : πFull '' S ↦ πProp (rep c)) '' Set.univ ∪
      (fun c : πFull '' S ↦ πProp (mirrorConfig12 (rep c))) '' Set.univ
    have : Finite (πFull '' S) := hfin.to_subtype
    have hT_fin : T.Finite :=
      (Set.toFinite _).union (Set.toFinite _)
    refine hT_fin.subset ?_
    rintro _ ⟨q, hqS, rfl⟩
    let c : πFull '' S := ⟨πFull q, ⟨q, hqS, rfl⟩⟩
    have hrel : RigidEquiv12 (rep c) q := Quotient.exact (hrep_eq c)
    rcases properRigidEquiv12_or_mirror_of_rigidEquiv12 hrel with hp | hm
    · exact Or.inl ⟨c, Set.mem_univ c, Quotient.sound hp⟩
    · exact Or.inr ⟨c, Set.mem_univ c, Quotient.sound hm⟩
  · intro hfin
    let desc : Quotient properRigidSetoid12 → Quotient rigidSetoid12 :=
      Quotient.lift (Quotient.mk rigidSetoid12) fun _ _ h ↦ Quotient.sound h.toRigidEquiv12
    have himg : Quotient.mk rigidSetoid12 '' S = desc '' (Quotient.mk properRigidSetoid12 '' S) :=
      (Set.image_image desc (Quotient.mk properRigidSetoid12) S).symm
    rw [himg]
    exact hfin.image desc

/-! ### 66-Dimensional Gauge Slice and Universal Orbit-Slice Intersection -/

/-- Optional `Fin 66` coordinate index associated to the `c`-th spatial coordinate (`c ∈ Fin 3`) of
the `k`-th bead (`k ∈ Fin 24`, where `2 * i` indexes `x_i` and `2 * i + 1` indexes `y_i`):
* bead `0` (`x_0`) is fixed at `(0, 0, 0)`,
* bead `1` (`y_0`) lies on the first axis `(u_0, 0, 0)`,
* bead `2` (`x_1`) lies in the first two axes `(u_1, u_2, 0)`,
* beads `3 .. 23` carry unconstrained coordinates `u_3 .. u_65`. -/
@[expose] def sliceVarIdx (k : Fin 24) (c : Fin 3) : Option (Fin 66) :=
  if k.1 = 0 then none
  else if k.1 = 1 then
    if c.1 = 0 then some ⟨0, by omega⟩ else none
  else if k.1 = 2 then
    if c.1 < 2 then some ⟨1 + c.1, by omega⟩ else none
  else
    some ⟨3 * k.1 - 6 + c.1, by omega⟩

/-- Definitional unfolding of `sliceVarIdx`. -/
theorem sliceVarIdx_def (k : Fin 24) (c : Fin 3) :
    sliceVarIdx k c =
      if k.1 = 0 then none
      else if k.1 = 1 then
        if c.1 = 0 then some ⟨0, by omega⟩ else none
      else if k.1 = 2 then
        if c.1 < 2 then some ⟨1 + c.1, by omega⟩ else none
      else
        some ⟨3 * k.1 - 6 + c.1, by omega⟩ := by
  rfl

/-- Coordinate value at bead `k : Fin 24` and axis `c : Fin 3` of a `66`-parameter slice point
over an arbitrary type `R` with zero. -/
@[expose] def sliceBeadCoord {R : Type*} [Zero R] (u : Fin 66 → R) (k : Fin 24) (c : Fin 3) : R :=
  match sliceVarIdx k c with
  | none => 0
  | some idx => u idx

/-- Definitional unfolding of `sliceBeadCoord`. -/
theorem sliceBeadCoord_def {R : Type*} [Zero R] (u : Fin 66 → R) (k : Fin 24) (c : Fin 3) :
    sliceBeadCoord u k c =
      match sliceVarIdx k c with
      | none => 0
      | some idx => u idx := by
  rfl

/-- Zero-preserving maps commute with `sliceBeadCoord`. -/
@[simp]
theorem sliceBeadCoord_map {R S : Type*} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (u : Fin 66 → R) (k : Fin 24) (c : Fin 3) :
    sliceBeadCoord (fun idx ↦ f (u idx)) k c = f (sliceBeadCoord u k c) := by
  cases h : sliceVarIdx k c <;> simp [sliceBeadCoord, h, hf]

/-- The `66`-dimensional linear gauge slice embedding `(Fin 66 → ℝ) → Config12` fixing
`x_0 = (0, 0, 0)`, `(y_0)_1 = (y_0)_2 = 0`, and `(x_1)_2 = 0`. -/
def sliceEmbed (u : Fin 66 → ℝ) : Config12 :=
  fun i ↦
    (WithLp.toLp 2 (fun c : Fin 3 ↦ sliceBeadCoord u ⟨2 * i.1, by omega⟩ c),
     WithLp.toLp 2 (fun c : Fin 3 ↦ sliceBeadCoord u ⟨2 * i.1 + 1, by omega⟩ c))

/-- Definitional unfolding of `sliceEmbed`. -/
theorem sliceEmbed_def (u : Fin 66 → ℝ) :
    sliceEmbed u = fun i ↦
      (WithLp.toLp 2 (fun c : Fin 3 ↦ sliceBeadCoord u ⟨2 * i.1, by omega⟩ c),
       WithLp.toLp 2 (fun c : Fin 3 ↦ sliceBeadCoord u ⟨2 * i.1 + 1, by omega⟩ c)) := by
  rfl

/-- First-homolog coordinate of `sliceEmbed u` at locus `i` and axis `c`. -/
@[simp]
theorem sliceEmbed_apply_fst (u : Fin 66 → ℝ) (i : Fin 12) (c : Fin 3) :
    ((sliceEmbed u i).1).ofLp c = sliceBeadCoord u ⟨2 * i.1, by omega⟩ c := by
  rfl

/-- Second-homolog coordinate of `sliceEmbed u` at locus `i` and axis `c`. -/
@[simp]
theorem sliceEmbed_apply_snd (u : Fin 66 → ℝ) (i : Fin 12) (c : Fin 3) :
    ((sliceEmbed u i).2).ofLp c = sliceBeadCoord u ⟨2 * i.1 + 1, by omega⟩ c := by
  rfl

/-- Inverse coordinate extraction on the `66`-dimensional gauge slice. -/
def sliceProject (q : Config12) (idx : Fin 66) : ℝ :=
  if idx.1 = 0 then ((q 0).2).ofLp 0
  else if idx.1 = 1 then ((q 1).1).ofLp 0
  else if idx.1 = 2 then ((q 1).1).ofLp 1
  else
    let k : ℕ := (idx.1 - 3) / 3 + 3
    let c : Fin 3 := ⟨(idx.1 - 3) % 3, by omega⟩
    let i : Fin 12 := ⟨k / 2, by omega⟩
    if k % 2 = 0 then ((q i).1).ofLp c else ((q i).2).ofLp c

/-- Explicit variable index formula on unconstrained beads `k ≥ 3`. -/
theorem sliceVarIdx_of_ge_three {k : Fin 24} (hk : 3 ≤ k.1) (c : Fin 3) :
    sliceVarIdx k c = some ⟨3 * k.1 - 6 + c.1, by omega⟩ := by
  have h0 : k.1 ≠ 0 := by omega
  have h1 : k.1 ≠ 1 := by omega
  have h2 : k.1 ≠ 2 := by omega
  simp [sliceVarIdx, h0, h1, h2]

private lemma sliceBeadCoord_of_ge_three {R : Type*} [Zero R] (u : Fin 66 → R) {k : Fin 24}
    (hk : 3 ≤ k.1) (c : Fin 3) :
    sliceBeadCoord u k c = u ⟨3 * k.1 - 6 + c.1, by omega⟩ := by
  simp [sliceBeadCoord, sliceVarIdx_of_ge_three hk c]

/-- `sliceProject` is a left inverse to `sliceEmbed`. -/
@[simp]
theorem sliceProject_sliceEmbed (u : Fin 66 → ℝ) :
    sliceProject (sliceEmbed u) = u := by
  ext idx
  rcases idx with ⟨m, hm⟩
  by_cases hm0 : m = 0
  · subst hm0; rfl
  by_cases hm1 : m = 1
  · subst hm1; rfl
  by_cases hm2 : m = 2
  · subst hm2; rfl
  have hm3 : 3 ≤ m := by omega
  simp only [sliceProject, hm0, hm1, hm2, ite_false]
  by_cases heven : ((m - 3) / 3 + 3) % 2 = 0
  · simp only [heven, ite_true, sliceEmbed]
    change sliceBeadCoord u ⟨2 * (((m - 3) / 3 + 3) / 2), by omega⟩
      ⟨(m - 3) % 3, by omega⟩ = u ⟨m, hm⟩
    rw [sliceBeadCoord_of_ge_three u (by dsimp; omega)]
    congr 1
    exact Fin.ext (by dsimp; omega)
  · simp only [heven, ite_false, sliceEmbed]
    change sliceBeadCoord u ⟨2 * (((m - 3) / 3 + 3) / 2) + 1, by omega⟩
      ⟨(m - 3) % 3, by omega⟩ = u ⟨m, hm⟩
    rw [sliceBeadCoord_of_ge_three u (by dsimp; omega)]
    congr 1
    exact Fin.ext (by dsimp; omega)

/-- `sliceEmbed` is injective on `Fin 66 → ℝ`. -/
theorem sliceEmbed_injective : Function.Injective sliceEmbed :=
  Function.LeftInverse.injective sliceProject_sliceEmbed

/-- Given any unit vector `u₀ ∈ ℝ³`, there exists a unit vector `z ∈ ℝ³` orthogonal to `u₀`. -/
private lemma exists_unit_orthogonal_fin3 (u₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ z : EuclideanSpace ℝ (Fin 3), ‖z‖ = 1 ∧ inner ℝ u₀ z = 0 := by
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(u₀.ofLp 1), u₀.ofLp 0, 0]
  by_cases hw : w = 0
  · have h0 : u₀.ofLp 0 = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 1) hw
      simpa [w] using this
    refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
    · simp
    · rw [EuclideanSpace.inner_single_right]
      simp [h0]
  · refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
    · rw [inner_smul_right]
      have horth : inner ℝ u₀ w = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecTail, Matrix.vecHead, Function.comp_apply, Fin.succ_zero_eq_one,
          RCLike.inner_apply, conj_trivial]
        ring
      rw [horth, mul_zero]

/-- Given any two vectors `v₁, v₂ ∈ ℝ³`, there exists a linear isometry equivalence of `ℝ³` sending
`v₁` onto the first coordinate axis (`(e v₁)_1 = (e v₁)_2 = 0`) and `v₂` into the plane spanned by
the first two coordinate axes (`(e v₂)_2 = 0`). -/
private lemma exists_linearIsometryEquiv_align_two
    (v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    ∃ e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (e v₁).ofLp 1 = 0 ∧ (e v₁).ofLp 2 = 0 ∧ (e v₂).ofLp 2 = 0 := by
  have hu₀_ex : ∃ u₀ : EuclideanSpace ℝ (Fin 3), ‖u₀‖ = 1 ∧ ∃ r₁ : ℝ, v₁ = r₁ • u₀ := by
    by_cases hv₁ : v₁ = 0
    · refine ⟨EuclideanSpace.single 0 1, by simp, 0, by simp [hv₁]⟩
    · refine ⟨‖v₁‖⁻¹ • v₁, ?_, ‖v₁‖, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₁)]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv₁), one_smul]
  obtain ⟨u₀, hu₀_norm, r₁, hr₁⟩ := hu₀_ex
  let w : EuclideanSpace ℝ (Fin 3) := v₂ - inner ℝ u₀ v₂ • u₀
  have hw_orth : inner ℝ u₀ w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm, one_pow,
      mul_one, sub_self]
  have hu₁_ex : ∃ u₁ : EuclideanSpace ℝ (Fin 3),
      ‖u₁‖ = 1 ∧ inner ℝ u₀ u₁ = 0 ∧ ∃ a b : ℝ, v₂ = a • u₀ + b • u₁ := by
    by_cases hw : w = 0
    · obtain ⟨u₁, hu₁_norm, hu₁_orth⟩ := exists_unit_orthogonal_fin3 u₀
      refine ⟨u₁, hu₁_norm, hu₁_orth, inner ℝ u₀ v₂, 0, ?_⟩
      rw [zero_smul, add_zero]
      exact sub_eq_zero.1 hw
    · refine ⟨‖w‖⁻¹ • w, ?_, ?_, inner ℝ u₀ v₂, ‖w‖, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
      · rw [inner_smul_right, hw_orth, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]
        simp [w]
  obtain ⟨u₁, hu₁_norm, hu₀₁_orth, a₂, b₂, hv₂_eq⟩ := hu₁_ex
  let s : Set (Fin 3) := {0, 1}
  let vFam : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![u₀, u₁, 0]
  have hv_on : Orthonormal ℝ (s.domRestrict vFam) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [vFam, hu₀_norm]
    · have hne : (⟨0, by decide⟩ : s) ≠ ⟨1, by decide⟩ := by decide
      simp [vFam, hu₀₁_orth, hne]
    · have hne : (⟨1, by decide⟩ : s) ≠ ⟨0, by decide⟩ := by decide
      simp [vFam, real_inner_comm, hu₀₁_orth, hne]
    · simp [vFam, hu₁_norm]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Fintype.card (Fin 3) := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := hv_on.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = u₀ := hb 0 (by simp [s])
  have hb1 : b 1 = u₁ := hb 1 (by simp [s])
  refine ⟨b.repr, ?_, ?_, ?_⟩
  · rw [hr₁, map_smul, ← hb0, b.repr_self]
    simp
  · rw [hr₁, map_smul, ← hb0, b.repr_self]
    simp
  · rw [hv₂_eq, map_add, map_smul, map_smul, ← hb0, ← hb1, b.repr_self, b.repr_self]
    simp

/-- Every `12`-locus diploid configuration `q : Config12` (without any non-degeneracy hypothesis)
is rigid-equivalent to a point in the `66`-dimensional linear gauge slice `sliceEmbed`. -/
theorem exists_rigidEquiv12_sliceEmbed (q : Config12) :
    ∃ u : Fin 66 → ℝ, RigidEquiv12 q (sliceEmbed u) := by
  obtain ⟨e, he1_1, he1_2, he2_2⟩ :=
    exists_linearIsometryEquiv_align_two ((q 0).2 - (q 0).1) ((q 1).1 - (q 0).1)
  let g : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) :=
    (IsometryEquiv.addRight (-(q 0).1)).trans e.toIsometryEquiv
  let q' : Config12 := fun i ↦ (g (q i).1, g (q i).2)
  have hrel : RigidEquiv12 q q' := ⟨g, fun _ ↦ rfl⟩
  have hq'0_1 : (q' 0).1 = 0 := by simp [q', g]
  have hq'0_2_1 : ((q' 0).2).ofLp 1 = 0 := by simpa [q', g, sub_eq_add_neg] using he1_1
  have hq'0_2_2 : ((q' 0).2).ofLp 2 = 0 := by simpa [q', g, sub_eq_add_neg] using he1_2
  have hq'1_1_2 : ((q' 1).1).ofLp 2 = 0 := by simpa [q', g, sub_eq_add_neg] using he2_2
  refine ⟨sliceProject q', ?_⟩
  have hslice_eq : sliceEmbed (sliceProject q') = q' := by
    ext i : 1
    refine Prod.ext (WithLp.ofLp_injective 2 (funext fun c ↦ ?_))
      (WithLp.ofLp_injective 2 (funext fun c ↦ ?_))
    · change sliceBeadCoord (sliceProject q') ⟨2 * i.1, by omega⟩ c = ((q' i).1).ofLp c
      by_cases hi0 : i.1 = 0
      · have hi : i = 0 := Fin.ext hi0
        subst hi
        rw [hq'0_1]
        rfl
      · by_cases hi1 : i.1 = 1
        · have hi : i = 1 := Fin.ext hi1
          subst hi
          fin_cases c
          · rfl
          · rfl
          · simpa [sliceBeadCoord, sliceVarIdx] using hq'1_1_2.symm
        · rw [sliceBeadCoord_of_ge_three _ (by dsimp; omega)]
          have hm0 : 3 * (2 * i.1) - 6 + c.1 ≠ 0 := by omega
          have hm1 : 3 * (2 * i.1) - 6 + c.1 ≠ 1 := by omega
          have hm2 : 3 * (2 * i.1) - 6 + c.1 ≠ 2 := by omega
          simp only [sliceProject, hm0, hm1, hm2, ite_false]
          have heven : ((3 * (2 * i.1) - 6 + c.1 - 3) / 3 + 3) % 2 = 0 := by omega
          simp only [heven, ite_true]
          have hi_eq : (⟨((3 * (2 * i.1) - 6 + c.1 - 3) / 3 + 3) / 2, by omega⟩ : Fin 12) = i :=
            Fin.ext (by dsimp; omega)
          have hc_eq : (⟨(3 * (2 * i.1) - 6 + c.1 - 3) % 3, by omega⟩ : Fin 3) = c :=
            Fin.ext (by dsimp; omega)
          rw [hi_eq, hc_eq]
    · change sliceBeadCoord (sliceProject q') ⟨2 * i.1 + 1, by omega⟩ c = ((q' i).2).ofLp c
      by_cases hi0 : i.1 = 0
      · have hi : i = 0 := Fin.ext hi0
        subst hi
        fin_cases c
        · rfl
        · simpa [sliceBeadCoord, sliceVarIdx] using hq'0_2_1.symm
        · simpa [sliceBeadCoord, sliceVarIdx] using hq'0_2_2.symm
      · rw [sliceBeadCoord_of_ge_three _ (by dsimp; omega)]
        have hm0 : 3 * (2 * i.1 + 1) - 6 + c.1 ≠ 0 := by omega
        have hm1 : 3 * (2 * i.1 + 1) - 6 + c.1 ≠ 1 := by omega
        have hm2 : 3 * (2 * i.1 + 1) - 6 + c.1 ≠ 2 := by omega
        simp only [sliceProject, hm0, hm1, hm2, ite_false]
        have hodd : ¬ (((3 * (2 * i.1 + 1) - 6 + c.1 - 3) / 3 + 3) % 2 = 0) := by omega
        simp only [hodd, ite_false]
        have hi_eq : (⟨((3 * (2 * i.1 + 1) - 6 + c.1 - 3) / 3 + 3) / 2, by omega⟩ : Fin 12) = i :=
          Fin.ext (by dsimp; omega)
        have hc_eq : (⟨(3 * (2 * i.1 + 1) - 6 + c.1 - 3) % 3, by omega⟩ : Fin 3) = c :=
          Fin.ext (by dsimp; omega)
        rw [hi_eq, hc_eq]
  rwa [hslice_eq]

end Papers.arxiv_2301_11764
