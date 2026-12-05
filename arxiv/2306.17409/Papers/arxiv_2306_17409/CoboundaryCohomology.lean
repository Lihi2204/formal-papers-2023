module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Poisson-like cohomologies associated with some Lie superalgebras",
   arXiv:2306.17409 (v1), https://arxiv.org/abs/2306.17409v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.DifferentialGraded.Lie
public import PaperLib.Algebra.LieSuperalgebra.ExteriorSchouten
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Ring.NegOnePow

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Generalized Poisson-Like Coboundary Operators and Cohomology of Lie Superalgebras

This module formalizes Section 1 and Section 2 (up to generalized Poisson-like cohomology and its
Betti number formula) of Kentaro Mikami, Tadayoshi Mizutani, and Hajime Sato,
*Poisson-like cohomologies associated with some Lie superalgebras* (`arXiv:2306.17409v1`), under
standard Lean axioms:

1. **`ℤ`-graded Lie superalgebra identities and grading reindexings**: characterizes
   `TauCeti.IsGradedLieAlgebra ℒ 0 bracket` via the cyclic left-nested graded Jacobi identity and
   proves the pairwise equivalences between the cyclic, left-nested, and right-nested graded
   Jacobi identities, together with grading negation (`i ↦ ℒ (-i)`), unit shift (`i ↦ 𝒜 (i + 1)`),
   and direct-sum decomposition reindexing along equivalences `ℤ ≃ ℤ`.
2. **Poisson-like coboundary operators and multivector specialization**: defines
   `coboundaryOp bracket π := bracket π`, proves that odd-degree homogeneous elements `π ∈ ℒ p`
   with `bracket π π = 0` over torsion-free modules give degree-`p` square-zero operators,
   specializes to even `p`-multivectors `P ∈ ⋀[R]^p L` under `ExteriorAlgebra.schoutenBracket`,
   and proves that even-degree elements `P ∈ ℒ p` automatically satisfy `bracket P P = 0` while
   exhibiting an explicit Lie superalgebra over any field `K` with nonzero `P ∈ ℒ 2` where
   `coboundaryOp bracket P ∘ₗ coboundaryOp bracket P ≠ 0`.
3. **Generalized Poisson-like cohomology and rank-nullity Betti formula**: defines
   `IsCoboundaryOp ℒ p Φ`, `gradedPieceHom`, `gradedCoboundaryImage`, and
   `GeneralizedPoissonCohomology ℒ p Φ hΦ i`, constructs linear cohomology transfer equivalences,
   and proves the dimension identity `finrank_generalizedPoissonCohomology` over any field.

## Main declarations

- `Papers.arxiv_2306_17409.jacobi_cyclic_leftNested`,
  `Papers.arxiv_2306_17409.isGradedLieAlgebra_iff_paperJacobi`,
  `Papers.arxiv_2306_17409.paperJacobi_iff_leftNested`,
  `Papers.arxiv_2306_17409.paperJacobi_iff_rightNested`,
  `Papers.arxiv_2306_17409.isGradedLieAlgebra_neg_iff`,
  `Papers.arxiv_2306_17409.isGradedLieAlgebra_shift_one_iff`,
  `Papers.arxiv_2306_17409.decompositionReindex`.
- `Papers.arxiv_2306_17409.coboundaryOp`, `Papers.arxiv_2306_17409.coboundaryOp_mem`,
  `Papers.arxiv_2306_17409.two_nsmul_coboundaryOp_sq`,
  `Papers.arxiv_2306_17409.coboundaryOp_sq_eq_zero`,
  `Papers.arxiv_2306_17409.coboundaryOp_comp_self`,
  `Papers.arxiv_2306_17409.multivector_coboundaryOp_mem`,
  `Papers.arxiv_2306_17409.multivector_coboundaryOp_comp_self`,
  `Papers.arxiv_2306_17409.bracket_self_eq_zero_of_even`,
  `Papers.arxiv_2306_17409.exists_even_grade_coboundaryOp_sq_ne_zero`.
- `Papers.arxiv_2306_17409.IsCoboundaryOp`, `Papers.arxiv_2306_17409.gradedPieceHom`,
  `Papers.arxiv_2306_17409.gradedCoboundaryImage`,
  `Papers.arxiv_2306_17409.GeneralizedPoissonCohomology`,
  `Papers.arxiv_2306_17409.generalizedPoissonCohomologyStepEquiv`,
  `Papers.arxiv_2306_17409.generalizedPoissonCohomologyEquiv`,
  `Papers.arxiv_2306_17409.finrank_generalizedPoissonCohomology`.

## Source correspondence

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`):
  - Section 1 (`lines 219–225`, even `p`-multivector coboundary `d_Π`):
    `multivector_coboundaryOp_mem`, `multivector_coboundaryOp_comp_self`,
    `multivector_isCoboundaryOp_posGrading`.
  - , ,  (`lines 237–255`):
    `skew_add_eq_zero`, `jacobi_cyclic_leftNested`, `isGradedLieAlgebra_iff_paperJacobi`.
  - Section 2 Remark on equivalent super Jacobi identities (`lines 257–266`):
    `jacobi_leftNested`, `jacobi_rightNested`, `paperJacobi_iff_leftNested`,
    `paperJacobi_iff_rightNested`, `leftNested_iff_rightNested`.
  - ,  (`lines 272–300`):
    `coboundaryOp`, `coboundaryOp_mem`, `two_nsmul_coboundaryOp_sq`, `coboundaryOp_sq_eq_zero`,
    `coboundaryOp_comp_self`.
  - Section 2 Remark on even-grade brackets (`lines 301–317`):
    `bracket_self_eq_zero_of_even`, `exists_even_grade_coboundaryOp_sq_ne_zero`.
  - ,  (`lines 322–347`):
    `IsCoboundaryOp`, `gradedPieceHom`, `gradedCoboundaryImage`, `GeneralizedPoissonCohomology`,
    `finrank_generalizedPoissonCohomology`.

## Formalization Notes

None.
-/

public section

open scoped DirectSum ExteriorAlgebra

namespace Papers.arxiv_2306_17409

/-! ### 1. `ℤ`-graded Lie superalgebra identities and grading reindexings -/

section SuperJacobi

variable {R L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L]

private lemma lof_eq_of_val_eq {ℳ : ℤ → Submodule R L} {k i : ℤ} (hk : k = i)
    (w : ℳ k) (y : ℳ i) (hw : (w : L) = (y : L)) :
    DirectSum.lof R ℤ (fun m ↦ ↥(ℳ m)) k w = DirectSum.lof R ℤ (fun m ↦ ↥(ℳ m)) i y := by
  subst hk
  congr
  exact Subtype.ext hw

/-- Reindexing an internal `ℤ`-graded direct-sum decomposition `ℒ` along an equivalence
`e : ℤ ≃ ℤ` produces a direct-sum decomposition of `fun i ↦ ℒ (e i)`. -/
@[instance_reducible]
def decompositionReindex (ℒ : ℤ → Submodule R L) [DirectSum.Decomposition ℒ] (e : ℤ ≃ ℤ) :
    DirectSum.Decomposition (fun i : ℤ ↦ ℒ (e i)) :=
  let ℒ' : ℤ → Submodule R L := fun i ↦ ℒ (e i)
  let fwd : (⨁ j : ℤ, ↥(ℒ j)) →ₗ[R] ⨁ i : ℤ, ↥(ℒ' i) :=
    DirectSum.toModule R ℤ (⨁ i : ℤ, ↥(ℒ' i)) fun j ↦
      (DirectSum.lof R ℤ (fun i ↦ ↥(ℒ' i)) (e.symm j)).comp
        (LinearEquiv.ofEq (ℒ j) (ℒ (e (e.symm j)))
          (congrArg ℒ (e.apply_symm_apply j).symm)).toLinearMap
  DirectSum.Decomposition.ofLinearMap ℒ'
    (fwd.comp (DirectSum.decomposeLinearEquiv ℒ).toLinearMap)
    (LinearMap.ext fun x ↦ by
      induction x using DirectSum.Decomposition.inductionOn ℒ with
      | zero => simp
      | add u v hu hv => simp only [map_add, LinearMap.id_apply] at hu hv ⊢; rw [hu, hv]
      | @homogeneous j u =>
        simp [fwd])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      have hy : (y : L) ∈ ℒ (e i) := y.2
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearEquiv.coe_toLinearMap,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem ℒ hy,
        ← DirectSum.lof_eq_of R, fwd, DirectSum.toModule_lof, LinearMap.id_apply]
      exact lof_eq_of_val_eq (e.symm_apply_apply i) _ y rfl)

/-- Additive graded skew-symmetry `[X, Y] + (-1)^(x * y) • [Y, X] = 0` for homogeneous elements
`X ∈ ℒ x` and `Y ∈ ℒ y` in a degree-`0` graded Lie superalgebra. -/
theorem skew_add_eq_zero {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    (hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket) {x y : ℤ} {X Y : L}
    (hX : X ∈ ℒ x) (hY : Y ∈ ℒ y) :
    bracket X Y + (x * y).negOnePow • bracket Y X = 0 := by
  have hs := hL.skew hX hY
  simp only [add_zero] at hs
  rw [hs, smul_neg, smul_smul, Int.units_mul_self, one_smul, add_neg_cancel]

private lemma skew_eq_neg_of_add_eq_zero {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    (hskew : ∀ ⦃x y : ℤ⦄ ⦃X Y : L⦄, X ∈ ℒ x → Y ∈ ℒ y →
      bracket X Y + (x * y).negOnePow • bracket Y X = 0)
    {x y : ℤ} {X Y : L} (hX : X ∈ ℒ x) (hY : Y ∈ ℒ y) :
    bracket Y X = -((x * y).negOnePow • bracket X Y) := by
  have h := congrArg ((x * y).negOnePow • ·) (hskew hX hY)
  simp only [smul_add, smul_smul, Int.units_mul_self, one_smul, smul_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Right-nested graded Jacobi identity
`[X, [Y, Z]] = [[X, Y], Z] + (-1)^(x * y) • [Y, [X, Z]]` for homogeneous elements in a degree-`0`
graded Lie superalgebra. -/
theorem jacobi_rightNested {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    (hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket) {x y z : ℤ} {X Y Z : L}
    (hX : X ∈ ℒ x) (hY : Y ∈ ℒ y) (hZ : Z ∈ ℒ z) :
    bracket X (bracket Y Z) =
      bracket (bracket X Y) Z + (x * y).negOnePow • bracket Y (bracket X Z) := by
  simpa only [add_zero] using hL.jacobi hX hY hZ

/-- Left-nested graded Jacobi identity
`[[X, Y], Z] = [X, [Y, Z]] + (-1)^(y * z) • [[X, Z], Y]` for homogeneous elements in a degree-`0`
graded Lie superalgebra. -/
theorem jacobi_leftNested {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    (hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket) {x y z : ℤ} {X Y Z : L}
    (hX : X ∈ ℒ x) (hY : Y ∈ ℒ y) (hZ : Z ∈ ℒ z) :
    bracket (bracket X Y) Z =
      bracket X (bracket Y Z) + (y * z).negOnePow • bracket (bracket X Z) Y := by
  have hj := jacobi_rightNested hL hX hY hZ
  have hs := hL.skew (hL.bracket_mem hX hZ) hY
  simp only [add_zero] at hs
  rw [hs, smul_neg, smul_smul, ← Int.negOnePow_add] at hj
  have hexp : (x * y + (x + z) * y).negOnePow = (y * z).negOnePow := by
    rw [Int.negOnePow_eq_iff]
    exact ⟨x * y, by ring⟩
  rw [hexp] at hj
  calc
    bracket (bracket X Y) Z
      = (bracket (bracket X Y) Z + -((y * z).negOnePow • bracket (bracket X Z) Y)) +
          (y * z).negOnePow • bracket (bracket X Z) Y := by abel
    _ = bracket X (bracket Y Z) + (y * z).negOnePow • bracket (bracket X Z) Y := by rw [← hj]

/-- Cyclic left-nested graded Jacobi identity
`(-1)^(x * z) • [[X, Y], Z] + (-1)^(y * x) • [[Y, Z], X] + (-1)^(z * y) • [[Z, X], Y] = 0`
for homogeneous elements `X ∈ ℒ x`, `Y ∈ ℒ y`, `Z ∈ ℒ z` in a degree-`0` graded Lie
superalgebra. -/
theorem jacobi_cyclic_leftNested {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    (hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket) {x y z : ℤ} {X Y Z : L}
    (hX : X ∈ ℒ x) (hY : Y ∈ ℒ y) (hZ : Z ∈ ℒ z) :
    (x * z).negOnePow • bracket (bracket X Y) Z +
      (y * x).negOnePow • bracket (bracket Y Z) X +
      (z * y).negOnePow • bracket (bracket Z X) Y = 0 := by
  have hcyc := hL.jacobi_cyclic hX hY hZ
  simp only [add_zero] at hcyc
  have s1 := hL.skew (hL.bracket_mem hY hZ) hX
  have s2 := hL.skew (hL.bracket_mem hZ hX) hY
  have s3 := hL.skew (hL.bracket_mem hX hY) hZ
  simp only [add_zero] at s1 s2 s3
  rw [s1, s2, s3] at hcyc
  simp only [smul_neg, smul_smul, ← Int.negOnePow_add] at hcyc
  have p1 : (x * z + (y + z) * x).negOnePow = (y * x).negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨x * z, by ring⟩
  have p2 : (y * x + (z + x) * y).negOnePow = (z * y).negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨y * x, by ring⟩
  have p3 : (z * y + (x + y) * z).negOnePow = (x * z).negOnePow := by
    rw [Int.negOnePow_eq_iff]; exact ⟨z * y, by ring⟩
  rw [p1, p2, p3] at hcyc
  have hneg := congrArg Neg.neg hcyc
  simp only [neg_add, neg_neg, neg_zero] at hneg
  rw [← hneg]
  abel

/-- Under homogeneous degree additivity and additive graded skew-symmetry, the left-nested and
right-nested graded Jacobi identities are equivalent. -/
theorem leftNested_iff_rightNested {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    (hmem : ∀ ⦃i j : ℤ⦄ ⦃X Y : L⦄, X ∈ ℒ i → Y ∈ ℒ j → bracket X Y ∈ ℒ (i + j))
    (hskew : ∀ ⦃x y : ℤ⦄ ⦃X Y : L⦄, X ∈ ℒ x → Y ∈ ℒ y →
      bracket X Y + (x * y).negOnePow • bracket Y X = 0) :
    (∀ ⦃x y z : ℤ⦄ ⦃X Y Z : L⦄, X ∈ ℒ x → Y ∈ ℒ y → Z ∈ ℒ z →
      bracket (bracket X Y) Z =
        bracket X (bracket Y Z) + (y * z).negOnePow • bracket (bracket X Z) Y) ↔
      (∀ ⦃x y z : ℤ⦄ ⦃X Y Z : L⦄, X ∈ ℒ x → Y ∈ ℒ y → Z ∈ ℒ z →
        bracket X (bracket Y Z) =
          bracket (bracket X Y) Z + (x * y).negOnePow • bracket Y (bracket X Z)) := by
  refine ⟨fun hL x y z X Y Z hX hY hZ ↦ ?_, fun hR x y z X Y Z hX hY hZ ↦ ?_⟩
  · have h1 := hL hX hZ hY
    rw [skew_eq_neg_of_add_eq_zero hskew hY hZ, map_neg, LinearMap.map_smul_of_tower,
      skew_eq_neg_of_add_eq_zero hskew hY (hmem hX hZ)] at h1
    have h2 := congrArg ((y * z).negOnePow • ·) h1
    simp only [smul_add, smul_neg, smul_smul, Int.units_mul_self, one_smul] at h2
    have hpow1 : (y * z).negOnePow * (y * (x + z)).negOnePow = (x * y).negOnePow := by
      rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨y * z, by ring⟩
    have hpow2 : (y * z).negOnePow * (z * y).negOnePow = 1 := by
      rw [mul_comm z y, Int.units_mul_self]
    rw [hpow1, hpow2, one_smul] at h2
    have h3 := congrArg Neg.neg h2
    simp only [neg_add, neg_neg] at h3
    rw [h3]
    abel
  · have hAlg : TauCeti.IsGradedLieAlgebra ℒ 0 bracket :=
      { bracket_mem := fun _ _ _ _ h1 h2 ↦ by simpa only [add_zero] using hmem h1 h2
        skew := fun _ _ _ _ h1 h2 ↦ by
          simpa only [add_zero] using skew_eq_neg_of_add_eq_zero hskew h1 h2
        jacobi := fun _ _ _ _ _ _ h1 h2 h3 ↦ by simpa only [add_zero] using hR h1 h2 h3 }
    exact jacobi_leftNested hAlg hX hY hZ

/-- Under homogeneous degree additivity and additive graded skew-symmetry, the cyclic left-nested
graded Jacobi identity is equivalent to the right-nested graded Jacobi identity. -/
theorem paperJacobi_iff_rightNested {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    (hmem : ∀ ⦃i j : ℤ⦄ ⦃X Y : L⦄, X ∈ ℒ i → Y ∈ ℒ j → bracket X Y ∈ ℒ (i + j))
    (hskew : ∀ ⦃x y : ℤ⦄ ⦃X Y : L⦄, X ∈ ℒ x → Y ∈ ℒ y →
      bracket X Y + (x * y).negOnePow • bracket Y X = 0) :
    (∀ ⦃x y z : ℤ⦄ ⦃X Y Z : L⦄, X ∈ ℒ x → Y ∈ ℒ y → Z ∈ ℒ z →
      (x * z).negOnePow • bracket (bracket X Y) Z +
        (y * x).negOnePow • bracket (bracket Y Z) X +
        (z * y).negOnePow • bracket (bracket Z X) Y = 0) ↔
      (∀ ⦃x y z : ℤ⦄ ⦃X Y Z : L⦄, X ∈ ℒ x → Y ∈ ℒ y → Z ∈ ℒ z →
        bracket X (bracket Y Z) =
          bracket (bracket X Y) Z + (x * y).negOnePow • bracket Y (bracket X Z)) := by
  refine ⟨fun hcyc x y z X Y Z hX hY hZ ↦ ?_, fun hR x y z X Y Z hX hY hZ ↦ ?_⟩
  · have hc := hcyc hX hY hZ
    rw [skew_eq_neg_of_add_eq_zero hskew hZ (hmem hX hY),
      skew_eq_neg_of_add_eq_zero hskew hX (hmem hY hZ),
      skew_eq_neg_of_add_eq_zero hskew hY (hmem hZ hX)] at hc
    simp only [smul_neg, smul_smul, ← Int.negOnePow_add] at hc
    have p1 : (x * z + z * (x + y)).negOnePow = (y * z).negOnePow := by
      rw [Int.negOnePow_eq_iff]; exact ⟨x * z, by ring⟩
    have p2 : (y * x + x * (y + z)).negOnePow = (z * x).negOnePow := by
      rw [Int.negOnePow_eq_iff]; exact ⟨y * x, by ring⟩
    have p3 : (z * y + y * (z + x)).negOnePow = (x * y).negOnePow := by
      rw [Int.negOnePow_eq_iff]; exact ⟨z * y, by ring⟩
    rw [p1, p2, p3] at hc
    have hc' := congrArg Neg.neg hc
    simp only [neg_add, neg_neg, neg_zero] at hc'
    have hsc := congrArg ((z * x).negOnePow • ·) hc'
    simp only [smul_add, smul_zero, smul_smul, Int.units_mul_self, one_smul, ← Int.negOnePow_add]
      at hsc
    have q1 : (z * x + y * z).negOnePow = ((x + y) * z).negOnePow := by
      rw [Int.negOnePow_eq_iff]; exact ⟨0, by ring⟩
    rw [q1, skew_eq_neg_of_add_eq_zero hskew (hmem hX hY) hZ, smul_neg, smul_smul,
      Int.units_mul_self, one_smul, skew_eq_neg_of_add_eq_zero hskew hX hZ, map_neg,
      LinearMap.map_smul_of_tower, smul_neg, smul_smul, ← Int.negOnePow_add] at hsc
    have q2 : (z * x + x * y + x * z).negOnePow = (x * y).negOnePow := by
      rw [Int.negOnePow_eq_iff]; exact ⟨z * x, by ring⟩
    rw [q2] at hsc
    calc
      bracket X (bracket Y Z)
        = (-(bracket (bracket X Y) Z) + bracket X (bracket Y Z) +
            -((x * y).negOnePow • bracket Y (bracket X Z))) +
            (bracket (bracket X Y) Z + (x * y).negOnePow • bracket Y (bracket X Z)) := by abel
      _ = 0 + (bracket (bracket X Y) Z + (x * y).negOnePow • bracket Y (bracket X Z)) := by
          rw [hsc]
      _ = bracket (bracket X Y) Z + (x * y).negOnePow • bracket Y (bracket X Z) := zero_add _
  · have hAlg : TauCeti.IsGradedLieAlgebra ℒ 0 bracket :=
      { bracket_mem := fun _ _ _ _ h1 h2 ↦ by simpa only [add_zero] using hmem h1 h2
        skew := fun _ _ _ _ h1 h2 ↦ by
          simpa only [add_zero] using skew_eq_neg_of_add_eq_zero hskew h1 h2
        jacobi := fun _ _ _ _ _ _ h1 h2 h3 ↦ by simpa only [add_zero] using hR h1 h2 h3 }
    exact jacobi_cyclic_leftNested hAlg hX hY hZ

/-- Under homogeneous degree additivity and additive graded skew-symmetry, the cyclic left-nested
graded Jacobi identity is equivalent to the left-nested graded Jacobi identity. -/
theorem paperJacobi_iff_leftNested {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    (hmem : ∀ ⦃i j : ℤ⦄ ⦃X Y : L⦄, X ∈ ℒ i → Y ∈ ℒ j → bracket X Y ∈ ℒ (i + j))
    (hskew : ∀ ⦃x y : ℤ⦄ ⦃X Y : L⦄, X ∈ ℒ x → Y ∈ ℒ y →
      bracket X Y + (x * y).negOnePow • bracket Y X = 0) :
    (∀ ⦃x y z : ℤ⦄ ⦃X Y Z : L⦄, X ∈ ℒ x → Y ∈ ℒ y → Z ∈ ℒ z →
      (x * z).negOnePow • bracket (bracket X Y) Z +
        (y * x).negOnePow • bracket (bracket Y Z) X +
        (z * y).negOnePow • bracket (bracket Z X) Y = 0) ↔
      (∀ ⦃x y z : ℤ⦄ ⦃X Y Z : L⦄, X ∈ ℒ x → Y ∈ ℒ y → Z ∈ ℒ z →
        bracket (bracket X Y) Z =
          bracket X (bracket Y Z) + (y * z).negOnePow • bracket (bracket X Z) Y) :=
  (paperJacobi_iff_rightNested hmem hskew).trans (leftNested_iff_rightNested hmem hskew).symm

/-- Equivalence between `TauCeti.IsGradedLieAlgebra ℒ 0 bracket` and the three axioms of a
`ℤ`-graded Lie superalgebra: homogeneous degree additivity, additive Koszul skew-symmetry, and
the cyclic left-nested graded Jacobi identity. -/
theorem isGradedLieAlgebra_iff_paperJacobi {ℒ : ℤ → Submodule R L}
    {bracket : L →ₗ[R] L →ₗ[R] L} :
    TauCeti.IsGradedLieAlgebra ℒ 0 bracket ↔
      (∀ ⦃i j : ℤ⦄ ⦃X Y : L⦄, X ∈ ℒ i → Y ∈ ℒ j → bracket X Y ∈ ℒ (i + j)) ∧
      (∀ ⦃x y : ℤ⦄ ⦃X Y : L⦄, X ∈ ℒ x → Y ∈ ℒ y →
        bracket X Y + (x * y).negOnePow • bracket Y X = 0) ∧
      (∀ ⦃x y z : ℤ⦄ ⦃X Y Z : L⦄, X ∈ ℒ x → Y ∈ ℒ y → Z ∈ ℒ z →
        (x * z).negOnePow • bracket (bracket X Y) Z +
          (y * x).negOnePow • bracket (bracket Y Z) X +
          (z * y).negOnePow • bracket (bracket Z X) Y = 0) := by
  refine ⟨fun hL ↦ ⟨fun _ _ _ _ h1 h2 ↦ by simpa only [add_zero] using hL.bracket_mem h1 h2,
      fun _ _ _ _ h1 h2 ↦ skew_add_eq_zero hL h1 h2,
      fun _ _ _ _ _ _ h1 h2 h3 ↦ jacobi_cyclic_leftNested hL h1 h2 h3⟩, ?_⟩
  rintro ⟨hmem, hskew, hcyc⟩
  have hR := (paperJacobi_iff_rightNested hmem hskew).mp hcyc
  exact
    { bracket_mem := fun _ _ _ _ h1 h2 ↦ by simpa only [add_zero] using hmem h1 h2
      skew := fun _ _ _ _ h1 h2 ↦ by
        simpa only [add_zero] using skew_eq_neg_of_add_eq_zero hskew h1 h2
      jacobi := fun _ _ _ _ _ _ h1 h2 h3 ↦ by simpa only [add_zero] using hR h1 h2 h3 }

/-- Negating the `ℤ`-grading of a degree-`0` Lie superalgebra preserves the graded Lie
superalgebra axioms: `(fun i ↦ ℒ (-i))` is a degree-`0` Lie superalgebra if and only if `ℒ` is. -/
theorem isGradedLieAlgebra_neg_iff (ℒ : ℤ → Submodule R L) (bracket : L →ₗ[R] L →ₗ[R] L) :
    TauCeti.IsGradedLieAlgebra (fun i : ℤ ↦ ℒ (-i)) 0 bracket ↔
      TauCeti.IsGradedLieAlgebra ℒ 0 bracket := by
  have helper : ∀ (ℳ : ℤ → Submodule R L),
      TauCeti.IsGradedLieAlgebra ℳ 0 bracket →
        TauCeti.IsGradedLieAlgebra (fun i : ℤ ↦ ℳ (-i)) 0 bracket := by
    intro ℳ hM
    refine
      { bracket_mem := fun {p q X Y} hX hY ↦ by
          have hm := hM.bracket_mem hX hY
          rwa [show -p + -q + 0 = -(p + q + 0) by ring] at hm
        skew := fun {p q X Y} hX hY ↦ by
          have hs := hM.skew hX hY
          rwa [show (-p + 0) * (-q + 0) = (p + 0) * (q + 0) by ring] at hs
        jacobi := fun {p q r X Y Z} hX hY hZ ↦ by
          have hj := hM.jacobi hX hY hZ
          rwa [show (-p + 0) * (-q + 0) = (p + 0) * (q + 0) by ring] at hj }
  refine ⟨fun h ↦ ?_, helper ℒ⟩
  simpa only [neg_neg] using helper (fun i : ℤ ↦ ℒ (-i)) h

/-- Shifting a degree-`-1` graded Lie algebra `(𝒜, -1, bracket)` by `+1` to `i ↦ 𝒜 (i + 1)`
is equivalent to a degree-`0` graded Lie superalgebra structure on `fun i ↦ 𝒜 (i + 1)`. -/
theorem isGradedLieAlgebra_shift_one_iff (𝒜 : ℤ → Submodule R L)
    (bracket : L →ₗ[R] L →ₗ[R] L) :
    TauCeti.IsGradedLieAlgebra (fun i : ℤ ↦ 𝒜 (i + 1)) 0 bracket ↔
      TauCeti.IsGradedLieAlgebra 𝒜 (-1) bracket := by
  refine
    ⟨fun h ↦
      { bracket_mem := fun {p q X Y} hX hY ↦ by
          have hm := h.bracket_mem (p := p - 1) (q := q - 1)
            (by rwa [sub_add_cancel]) (by rwa [sub_add_cancel])
          rwa [show p - 1 + (q - 1) + 0 + 1 = p + q + -1 by ring] at hm
        skew := fun {p q X Y} hX hY ↦ by
          have hs := h.skew (p := p - 1) (q := q - 1)
            (by rwa [sub_add_cancel]) (by rwa [sub_add_cancel])
          simpa only [add_zero, sub_eq_add_neg] using hs
        jacobi := fun {p q r X Y Z} hX hY hZ ↦ by
          have hj := h.jacobi (p := p - 1) (q := q - 1) (r := r - 1)
            (by rwa [sub_add_cancel]) (by rwa [sub_add_cancel]) (by rwa [sub_add_cancel])
          simpa only [add_zero, sub_eq_add_neg] using hj },
      fun h ↦
      { bracket_mem := fun {p q X Y} hX hY ↦ by
          have hm := h.bracket_mem hX hY
          rwa [show p + 1 + (q + 1) + -1 = p + q + 0 + 1 by ring] at hm
        skew := fun {p q X Y} hX hY ↦ by
          have hs := h.skew hX hY
          simpa only [add_neg_cancel_right, add_zero] using hs
        jacobi := fun {p q r X Y Z} hX hY hZ ↦ by
          have hj := h.jacobi hX hY hZ
          simpa only [add_neg_cancel_right, add_zero] using hj }⟩

end SuperJacobi

/-! ### 2. Poisson-like coboundary operators, multivectors, and even-degree contrast -/

section CoboundaryOp

variable {R L : Type*} [CommSemiring R] [AddCommGroup L] [Module R L]

/-- The Poisson-like coboundary operator `d_π(U) = [π, U]` associated with an element `π : L` in a
`ℤ`-graded Lie superalgebra `(L, bracket)`. -/
def coboundaryOp (bracket : L →ₗ[R] L →ₗ[R] L) (π : L) : L →ₗ[R] L :=
  bracket π

/-- Definitional unfolding of `coboundaryOp`. -/
theorem coboundaryOp_def (bracket : L →ₗ[R] L →ₗ[R] L) (π : L) :
    coboundaryOp bracket π = bracket π := by rfl

@[simp, grind =]
theorem coboundaryOp_apply (bracket : L →ₗ[R] L →ₗ[R] L) (π U : L) :
    coboundaryOp bracket π U = bracket π U := by rfl

@[simp, grind =]
theorem coboundaryOp_zero (bracket : L →ₗ[R] L →ₗ[R] L) :
    coboundaryOp bracket (0 : L) = 0 := by
  ext U
  simp

/-- If `π ∈ ℒ p` in a degree-`0` graded Lie superalgebra, then `coboundaryOp bracket π` maps
`ℒ i` into `ℒ (i + p)`. -/
theorem coboundaryOp_mem {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    (hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket) {p i : ℤ} {π U : L}
    (hπ : π ∈ ℒ p) (hU : U ∈ ℒ i) :
    coboundaryOp bracket π U ∈ ℒ (i + p) := by
  have hm := hL.bracket_mem hπ hU
  rwa [add_zero, add_comm] at hm

/-- For odd `p : ℤ`, `π ∈ ℒ p`, and homogeneous `U ∈ ℒ i`,
`2 • d_π(d_π(U)) = [[π, π], U]`. -/
theorem two_nsmul_coboundaryOp_apply_of_mem {ℒ : ℤ → Submodule R L}
    {bracket : L →ₗ[R] L →ₗ[R] L} (hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket)
    {p i : ℤ} (hp : Odd p) {π U : L} (hπ : π ∈ ℒ p) (hU : U ∈ ℒ i) :
    (2 : ℕ) • coboundaryOp bracket π (coboundaryOp bracket π U) =
      bracket (bracket π π) U := by
  have hj := hL.jacobi hπ hπ hU
  simp only [add_zero, coboundaryOp_apply] at hj ⊢
  rw [Int.negOnePow_odd _ (hp.mul hp), Units.neg_smul, one_smul] at hj
  calc
    (2 : ℕ) • bracket π (bracket π U)
      = bracket π (bracket π U) + bracket π (bracket π U) := two_nsmul _
    _ = (bracket (bracket π π) U + -(bracket π (bracket π U))) +
          bracket π (bracket π U) := by nth_rw 1 [hj]
    _ = bracket (bracket π π) U := by abel

/-- For odd `p : ℤ` and homogeneous `π ∈ ℒ p` satisfying `[π, π] = 0` in an internally decomposed
`ℤ`-graded Lie superalgebra, `2 • d_π(d_π(U)) = 0` for all `U : L`. -/
theorem two_nsmul_coboundaryOp_sq {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ]
    {bracket : L →ₗ[R] L →ₗ[R] L} (hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket)
    {p : ℤ} (hp : Odd p) {π : L} (hπ : π ∈ ℒ p) (hππ : bracket π π = 0) (U : L) :
    (2 : ℕ) • coboundaryOp bracket π (coboundaryOp bracket π U) = 0 := by
  have hj := hL.jacobi_of_decomposition hπ hπ U
  simp only [add_zero, coboundaryOp_apply] at hj ⊢
  rw [Int.negOnePow_odd _ (hp.mul hp), Units.neg_smul, one_smul, hππ, map_zero,
    LinearMap.zero_apply, zero_add] at hj
  rw [two_nsmul]
  nth_rw 1 [hj]
  exact neg_add_cancel _

/-- In an internally decomposed `ℤ`-graded Lie superalgebra without additive torsion, if `p : ℤ`
is odd and `π ∈ ℒ p` satisfies `[π, π] = 0`, then `d_π(d_π(U)) = 0` for every `U : L`. -/
theorem coboundaryOp_sq_eq_zero {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ]
    {bracket : L →ₗ[R] L →ₗ[R] L} (hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket)
    [IsAddTorsionFree L] {p : ℤ} (hp : Odd p) {π : L} (hπ : π ∈ ℒ p)
    (hππ : bracket π π = 0) (U : L) :
    coboundaryOp bracket π (coboundaryOp bracket π U) = 0 :=
  (nsmul_eq_zero_iff.mp (two_nsmul_coboundaryOp_sq hL hp hπ hππ U)).resolve_right (by decide)

/-- Operator composition form `d_π ∘ₗ d_π = 0` for an odd-degree homogeneous element `π ∈ ℒ p`
satisfying `[π, π] = 0` in a torsion-free internally decomposed `ℤ`-graded Lie superalgebra. -/
theorem coboundaryOp_comp_self {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ]
    {bracket : L →ₗ[R] L →ₗ[R] L} (hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket)
    [IsAddTorsionFree L] {p : ℤ} (hp : Odd p) {π : L} (hπ : π ∈ ℒ p)
    (hππ : bracket π π = 0) :
    coboundaryOp bracket π ∘ₗ coboundaryOp bracket π = 0 :=
  LinearMap.ext (coboundaryOp_sq_eq_zero hL hp hπ hππ)

/-- In a `ℤ`-graded Lie superalgebra without additive torsion, every homogeneous element `P ∈ ℒ p`
of even degree `p` automatically satisfies `[P, P] = 0`. -/
theorem bracket_self_eq_zero_of_even {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    (hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket) [IsAddTorsionFree L]
    {p : ℤ} (hp : Even p) {P : L} (hP : P ∈ ℒ p) :
    bracket P P = 0 := by
  have hs := hL.skew hP hP
  simp only [add_zero] at hs
  rw [Int.negOnePow_even _ (hp.mul_right p), one_smul] at hs
  have h2 : (2 : ℕ) • bracket P P = 0 := by
    rw [two_nsmul]
    nth_rw 1 [hs]
    exact neg_add_cancel _
  exact (nsmul_eq_zero_iff.mp h2).resolve_right (by decide)

end CoboundaryOp

section MultivectorCoboundary

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private lemma odd_intCast_sub_one_of_even {p : ℕ} (hp : Even p) : Odd ((p : ℤ) - 1) := by
  obtain ⟨k, rfl⟩ := hp
  exact ⟨(k : ℤ) - 1, by push_cast; ring⟩

/-- For any positive multivector degree `p > 0` and `P ∈ ⋀[R]^p L` over a Lie `R`-algebra `L`,
the Schouten coboundary operator `d_P = coboundaryOp (ExteriorAlgebra.schoutenBracket R L) P` maps
`⋀[R]^j L` into `⋀[R]^(j + p - 1) L`. -/
theorem multivector_coboundaryOp_mem {p j : ℕ} (hp_pos : 0 < p)
    {P U : ExteriorAlgebra R L} (hP : P ∈ ⋀[R]^p L) (hU : U ∈ ⋀[R]^j L) :
    coboundaryOp (ExteriorAlgebra.schoutenBracket R L) P U ∈ ⋀[R]^(j + p - 1) L := by
  let ℒS : ℤ → Submodule R (ExteriorAlgebra R L) :=
    fun i ↦ TauCeti.ExteriorAlgebra.integerGrading R L (i + 1)
  have hS := ExteriorAlgebra.isGradedLieAlgebra_schoutenBracket R L
  have hP' : P ∈ ℒS ((p : ℤ) - 1) := by
    dsimp [ℒS]
    rwa [sub_add_cancel, TauCeti.ExteriorAlgebra.integerGrading_natCast]
  have hU' : U ∈ ℒS ((j : ℤ) - 1) := by
    dsimp [ℒS]
    rwa [sub_add_cancel, TauCeti.ExteriorAlgebra.integerGrading_natCast]
  have hm := coboundaryOp_mem hS hP' hU'
  have hdeg : ((j : ℤ) - 1) + ((p : ℤ) - 1) + 1 = ((j + p - 1 : ℕ) : ℤ) := by omega
  rwa [hdeg, TauCeti.ExteriorAlgebra.integerGrading_natCast] at hm

/-- For any even `p : ℕ` and `P ∈ ⋀[R]^p L` satisfying `[P, P]_S = 0` over a Lie `R`-algebra `L`
with torsion-free exterior algebra, the Schouten coboundary operator `d_P` satisfies
`d_P ∘ₗ d_P = 0`. -/
theorem multivector_coboundaryOp_comp_self [IsAddTorsionFree (ExteriorAlgebra R L)]
    {p : ℕ} (hp : Even p) {P : ExteriorAlgebra R L} (hP : P ∈ ⋀[R]^p L)
    (hPP : ExteriorAlgebra.schoutenBracket R L P P = 0) :
    coboundaryOp (ExteriorAlgebra.schoutenBracket R L) P ∘ₗ
      coboundaryOp (ExteriorAlgebra.schoutenBracket R L) P = 0 := by
  let _ : GradedAlgebra (TauCeti.ExteriorAlgebra.integerGrading R L) :=
    TauCeti.ExteriorAlgebra.integerGradedAlgebra R L
  let _ : DirectSum.Decomposition
      (fun i : ℤ ↦ TauCeti.ExteriorAlgebra.integerGrading R L (i + 1)) :=
    decompositionReindex (TauCeti.ExteriorAlgebra.integerGrading R L) (Equiv.addRight (1 : ℤ))
  have hP' : P ∈ TauCeti.ExteriorAlgebra.integerGrading R L (((p : ℤ) - 1) + 1) := by
    rwa [sub_add_cancel, TauCeti.ExteriorAlgebra.integerGrading_natCast]
  exact coboundaryOp_comp_self (ExteriorAlgebra.isGradedLieAlgebra_schoutenBracket R L)
    (odd_intCast_sub_one_of_even hp) hP' hPP

/-- Pointwise form `d_P(d_P(U)) = 0` for an even `p`-multivector `P ∈ ⋀[R]^p L` with
`[P, P]_S = 0`. -/
theorem multivector_coboundaryOp_sq_eq_zero [IsAddTorsionFree (ExteriorAlgebra R L)]
    {p : ℕ} (hp : Even p) {P : ExteriorAlgebra R L} (hP : P ∈ ⋀[R]^p L)
    (hPP : ExteriorAlgebra.schoutenBracket R L P P = 0) (U : ExteriorAlgebra R L) :
    coboundaryOp (ExteriorAlgebra.schoutenBracket R L) P
      (coboundaryOp (ExteriorAlgebra.schoutenBracket R L) P U) = 0 := by
  simpa using LinearMap.congr_fun (multivector_coboundaryOp_comp_self hp hP hPP) U

end MultivectorCoboundary

section EvenWitness

universe u

private def evenWitnessGrading (K : Type u) [Field K] (i : ℤ) : Submodule K (Fin 4 → K) where
  carrier :=
    {v | (i ≠ 1 → v 0 = 0) ∧ (i ≠ 2 → v 1 = 0) ∧ (i ≠ 3 → v 2 = 0) ∧ (i ≠ 5 → v 3 = 0)}
  add_mem' ha hb :=
    ⟨fun h ↦ by simp [ha.1 h, hb.1 h], fun h ↦ by simp [ha.2.1 h, hb.2.1 h],
      fun h ↦ by simp [ha.2.2.1 h, hb.2.2.1 h], fun h ↦ by simp [ha.2.2.2 h, hb.2.2.2 h]⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  smul_mem' _ _ hx :=
    ⟨fun h ↦ by simp [hx.1 h], fun h ↦ by simp [hx.2.1 h],
      fun h ↦ by simp [hx.2.2.1 h], fun h ↦ by simp [hx.2.2.2 h]⟩

private def evenWitnessProj1 (K : Type u) [Field K] :
    (Fin 4 → K) →ₗ[K] evenWitnessGrading K 1 where
  toFun x := ⟨![x 0, 0, 0, 0], ⟨fun h ↦ absurd rfl h, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  map_add' x y := Subtype.ext <| by ext j; fin_cases j <;> simp
  map_smul' r x := Subtype.ext <| by ext j; fin_cases j <;> simp [smul_eq_mul]

private def evenWitnessProj2 (K : Type u) [Field K] :
    (Fin 4 → K) →ₗ[K] evenWitnessGrading K 2 where
  toFun x := ⟨![0, x 1, 0, 0], ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  map_add' x y := Subtype.ext <| by ext j; fin_cases j <;> simp
  map_smul' r x := Subtype.ext <| by ext j; fin_cases j <;> simp [smul_eq_mul]

private def evenWitnessProj3 (K : Type u) [Field K] :
    (Fin 4 → K) →ₗ[K] evenWitnessGrading K 3 where
  toFun x := ⟨![0, 0, x 2, 0], ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ absurd rfl h, fun _ ↦ rfl⟩⟩
  map_add' x y := Subtype.ext <| by ext j; fin_cases j <;> simp
  map_smul' r x := Subtype.ext <| by ext j; fin_cases j <;> simp [smul_eq_mul]

private def evenWitnessProj5 (K : Type u) [Field K] :
    (Fin 4 → K) →ₗ[K] evenWitnessGrading K 5 where
  toFun x := ⟨![0, 0, 0, x 3], ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ absurd rfl h⟩⟩
  map_add' x y := Subtype.ext <| by ext j; fin_cases j <;> simp
  map_smul' r x := Subtype.ext <| by ext j; fin_cases j <;> simp [smul_eq_mul]

private def evenWitnessDecompMap (K : Type u) [Field K] :
    (Fin 4 → K) →ₗ[K] ⨁ k : ℤ, ↥(evenWitnessGrading K k) :=
  (DirectSum.lof K ℤ (fun k ↦ ↥(evenWitnessGrading K k)) 1).comp (evenWitnessProj1 K) +
    (DirectSum.lof K ℤ (fun k ↦ ↥(evenWitnessGrading K k)) 2).comp (evenWitnessProj2 K) +
    (DirectSum.lof K ℤ (fun k ↦ ↥(evenWitnessGrading K k)) 3).comp (evenWitnessProj3 K) +
    (DirectSum.lof K ℤ (fun k ↦ ↥(evenWitnessGrading K k)) 5).comp (evenWitnessProj5 K)

private lemma evenWitness_coe_comp_decomp (K : Type u) [Field K] :
    (DirectSum.coeLinearMap (evenWitnessGrading K)).comp (evenWitnessDecompMap K) =
      LinearMap.id := by
  ext x j
  simp only [evenWitnessDecompMap, LinearMap.comp_apply, LinearMap.add_apply, map_add,
    DirectSum.coeLinearMap_lof, LinearMap.id_apply]
  fin_cases j <;> simp [evenWitnessProj1, evenWitnessProj2, evenWitnessProj3, evenWitnessProj5]

private lemma evenWitness_decomp_comp_coe (K : Type u) [Field K] :
    (evenWitnessDecompMap K).comp (DirectSum.coeLinearMap (evenWitnessGrading K)) =
      LinearMap.id := by
  refine DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun ⟨y, hy⟩ ↦ ?_
  have hy0 := hy.1
  have hy1 := hy.2.1
  have hy2 := hy.2.2.1
  have hy3 := hy.2.2.2
  simp only [evenWitnessDecompMap, LinearMap.comp_apply, LinearMap.add_apply,
    DirectSum.coeLinearMap_lof, LinearMap.id_apply]
  rcases eq_or_ne i 1 with rfl | hi1
  · have hp1 : evenWitnessProj1 K y = ⟨y, hy⟩ := Subtype.ext <| by
      ext j; fin_cases j <;>
        simp [evenWitnessProj1, hy1 (by decide), hy2 (by decide), hy3 (by decide)]
    have hp2 : evenWitnessProj2 K y = 0 := Subtype.ext <| by
      ext j; fin_cases j <;> simp [evenWitnessProj2, hy1 (by decide)]
    have hp3 : evenWitnessProj3 K y = 0 := Subtype.ext <| by
      ext j; fin_cases j <;> simp [evenWitnessProj3, hy2 (by decide)]
    have hp5 : evenWitnessProj5 K y = 0 := Subtype.ext <| by
      ext j; fin_cases j <;> simp [evenWitnessProj5, hy3 (by decide)]
    simp only [hp1, hp2, hp3, hp5, map_zero, add_zero]
  · rcases eq_or_ne i 2 with rfl | hi2
    · have hp1 : evenWitnessProj1 K y = 0 := Subtype.ext <| by
        ext j; fin_cases j <;> simp [evenWitnessProj1, hy0 (by decide)]
      have hp2 : evenWitnessProj2 K y = ⟨y, hy⟩ := Subtype.ext <| by
        ext j; fin_cases j <;>
          simp [evenWitnessProj2, hy0 (by decide), hy2 (by decide), hy3 (by decide)]
      have hp3 : evenWitnessProj3 K y = 0 := Subtype.ext <| by
        ext j; fin_cases j <;> simp [evenWitnessProj3, hy2 (by decide)]
      have hp5 : evenWitnessProj5 K y = 0 := Subtype.ext <| by
        ext j; fin_cases j <;> simp [evenWitnessProj5, hy3 (by decide)]
      simp only [hp1, hp2, hp3, hp5, map_zero, zero_add, add_zero]
    · rcases eq_or_ne i 3 with rfl | hi3
      · have hp1 : evenWitnessProj1 K y = 0 := Subtype.ext <| by
          ext j; fin_cases j <;> simp [evenWitnessProj1, hy0 (by decide)]
        have hp2 : evenWitnessProj2 K y = 0 := Subtype.ext <| by
          ext j; fin_cases j <;> simp [evenWitnessProj2, hy1 (by decide)]
        have hp3 : evenWitnessProj3 K y = ⟨y, hy⟩ := Subtype.ext <| by
          ext j; fin_cases j <;>
            simp [evenWitnessProj3, hy0 (by decide), hy1 (by decide), hy3 (by decide)]
        have hp5 : evenWitnessProj5 K y = 0 := Subtype.ext <| by
          ext j; fin_cases j <;> simp [evenWitnessProj5, hy3 (by decide)]
        simp only [hp1, hp2, hp3, hp5, map_zero, zero_add, add_zero]
      · rcases eq_or_ne i 5 with rfl | hi5
        · have hp1 : evenWitnessProj1 K y = 0 := Subtype.ext <| by
            ext j; fin_cases j <;> simp [evenWitnessProj1, hy0 (by decide)]
          have hp2 : evenWitnessProj2 K y = 0 := Subtype.ext <| by
            ext j; fin_cases j <;> simp [evenWitnessProj2, hy1 (by decide)]
          have hp3 : evenWitnessProj3 K y = 0 := Subtype.ext <| by
            ext j; fin_cases j <;> simp [evenWitnessProj3, hy2 (by decide)]
          have hp5 : evenWitnessProj5 K y = ⟨y, hy⟩ := Subtype.ext <| by
            ext j; fin_cases j <;>
              simp [evenWitnessProj5, hy0 (by decide), hy1 (by decide), hy2 (by decide)]
          simp only [hp1, hp2, hp3, hp5, map_zero, zero_add]
        · have hyz : y = 0 := by
            ext j; fin_cases j <;> simp [hy0 hi1, hy1 hi2, hy2 hi3, hy3 hi5]
          subst hyz
          have hz : (⟨0, hy⟩ : evenWitnessGrading K i) = 0 := rfl
          simp only [hz, map_zero, add_zero]

@[instance_reducible]
private def evenWitnessDecomp (K : Type u) [Field K] :
    DirectSum.Decomposition (evenWitnessGrading K) :=
  DirectSum.Decomposition.ofLinearMap (evenWitnessGrading K) (evenWitnessDecompMap K)
    (evenWitness_coe_comp_decomp K) (evenWitness_decomp_comp_coe K)

private def evenWitnessBracket (K : Type u) [Field K] :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  LinearMap.mk₂ K
    (fun x y : Fin 4 → K ↦
      ![0, 0, x 1 * y 0 - x 0 * y 1, x 1 * y 2 - x 2 * y 1])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun r x y ↦ by ext i; fin_cases i <;> simp <;> ring)

private lemma evenWitnessBracket_isGradedLieAlgebra (K : Type u) [Field K] :
    TauCeti.IsGradedLieAlgebra (evenWitnessGrading K) 0 (evenWitnessBracket K) where
  bracket_mem {p q x y} hx hy := by
    obtain ⟨hx0, hx1, hx2, _⟩ := hx
    obtain ⟨hy0, hy1, hy2, _⟩ := hy
    refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun h3 ↦ ?_, fun h5 ↦ ?_⟩
    · change x 1 * y 0 - x 0 * y 1 = 0
      rcases eq_or_ne p 2 with rfl | hp2
      · have hq1 : q ≠ 1 := by omega
        simp [hx0 (by decide), hy0 hq1]
      · rcases eq_or_ne q 2 with rfl | hq2
        · have hp1 : p ≠ 1 := by omega
          simp [hx0 hp1, hy0 (by decide)]
        · simp [hx1 hp2, hy1 hq2]
    · change x 1 * y 2 - x 2 * y 1 = 0
      rcases eq_or_ne p 2 with rfl | hp2
      · have hq3 : q ≠ 3 := by omega
        simp [hx2 (by decide), hy2 hq3]
      · rcases eq_or_ne q 2 with rfl | hq2
        · have hp3 : p ≠ 3 := by omega
          simp [hx2 hp3, hy2 (by decide)]
        · simp [hx1 hp2, hy1 hq2]
  skew {p q x y} hx hy := by
    obtain ⟨_, hx1, _, _⟩ := hx
    obtain ⟨_, hy1, _, _⟩ := hy
    simp only [add_zero]
    rcases Int.even_or_odd p with hp | hp <;> rcases Int.even_or_odd q with hq | hq
    · rw [Int.negOnePow_even _ (hp.mul_right q), one_smul]
      ext i; fin_cases i <;> simp [evenWitnessBracket] <;> ring
    · rw [Int.negOnePow_even _ (hp.mul_right q), one_smul]
      ext i; fin_cases i <;> simp [evenWitnessBracket] <;> ring
    · rw [Int.negOnePow_even _ (hq.mul_left p), one_smul]
      ext i; fin_cases i <;> simp [evenWitnessBracket] <;> ring
    · have hp2 : p ≠ 2 := fun h ↦ by subst h; exact (by decide : ¬ Odd (2 : ℤ)) hp
      have hq2 : q ≠ 2 := fun h ↦ by subst h; exact (by decide : ¬ Odd (2 : ℤ)) hq
      ext i; fin_cases i <;> simp [evenWitnessBracket, hx1 hp2, hy1 hq2]
  jacobi {p q _ x y z} hx hy _ := by
    obtain ⟨_, hx1, _, _⟩ := hx
    obtain ⟨_, hy1, _, _⟩ := hy
    simp only [add_zero]
    rcases Int.even_or_odd p with hp | hp <;> rcases Int.even_or_odd q with hq | hq
    · rw [Int.negOnePow_even _ (hp.mul_right q), one_smul]
      ext i; fin_cases i <;> simp [evenWitnessBracket]; ring
    · rw [Int.negOnePow_even _ (hp.mul_right q), one_smul]
      ext i; fin_cases i <;> simp [evenWitnessBracket]; ring
    · rw [Int.negOnePow_even _ (hq.mul_left p), one_smul]
      ext i; fin_cases i <;> simp [evenWitnessBracket]; ring
    · have hp2 : p ≠ 2 := fun h ↦ by subst h; exact (by decide : ¬ Odd (2 : ℤ)) hp
      have hq2 : q ≠ 2 := fun h ↦ by subst h; exact (by decide : ¬ Odd (2 : ℤ)) hq
      ext i; fin_cases i <;> simp [evenWitnessBracket, hx1 hp2, hy1 hq2]

/-- Over any field `K : Type u`, there exists a finite-dimensional internally decomposed
`ℤ`-graded Lie superalgebra `(L, ℒ, bracket)` and a nonzero even-degree element `P ∈ ℒ 2` such
that `[P, P] = 0`, yet `coboundaryOp bracket P ∘ₗ coboundaryOp bracket P ≠ 0`. -/
theorem exists_even_grade_coboundaryOp_sq_ne_zero (K : Type u) [Field K] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L)
      (ℒ : ℤ → Submodule K L) (_ : DirectSum.Decomposition ℒ)
      (bracket : L →ₗ[K] L →ₗ[K] L) (P : L),
      TauCeti.IsGradedLieAlgebra ℒ 0 bracket ∧
      P ∈ ℒ 2 ∧
      P ≠ 0 ∧
      bracket P P = 0 ∧
      coboundaryOp bracket P ∘ₗ coboundaryOp bracket P ≠ 0 := by
  let P : Fin 4 → K := ![0, 1, 0, 0]
  have hP : P ∈ evenWitnessGrading K 2 :=
    ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨Fin 4 → K, inferInstance, inferInstance, evenWitnessGrading K, evenWitnessDecomp K,
    evenWitnessBracket K, P, evenWitnessBracket_isGradedLieAlgebra K, hP, ?_, ?_, ?_⟩
  · intro h0
    have hval := congrFun h0 1
    simp [P] at hval
  · ext i; fin_cases i <;> simp [evenWitnessBracket, P]
  · intro h0
    have hval := congrArg (fun f : (Fin 4 → K) →ₗ[K] (Fin 4 → K) ↦ f ![1, 0, 0, 0] 3) h0
    simp [coboundaryOp_apply, evenWitnessBracket, P] at hval

end EvenWitness

/-! ### 3. Generalized Poisson-like cohomology, transfers, and rank-nullity Betti formula -/

section GeneralizedCohomology

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A generalized Poisson-like coboundary operator of integer degree `p` on an internally
`ℤ`-graded `R`-module `(L, ℒ)`: an `R`-linear operator `Φ : L →ₗ[R] L` mapping `ℒ i` into
`ℒ (i + p)` and satisfying `Φ ∘ₗ Φ = 0`. -/
structure IsCoboundaryOp (ℒ : ℤ → Submodule R L) (p : ℤ) (Φ : L →ₗ[R] L) : Prop where
  /-- Homogeneous degree shift `Φ (ℒ i) ⊆ ℒ (i + p)`. -/
  map_mem : ∀ ⦃i : ℤ⦄ ⦃x : L⦄, x ∈ ℒ i → Φ x ∈ ℒ (i + p)
  /-- Square-zero condition `Φ ∘ₗ Φ = 0`. -/
  comp_self : Φ ∘ₗ Φ = 0

@[simp, grind =]
theorem isCoboundaryOp_iff {ℒ : ℤ → Submodule R L} {p : ℤ} {Φ : L →ₗ[R] L} :
    IsCoboundaryOp ℒ p Φ ↔
      (∀ ⦃i : ℤ⦄ ⦃x : L⦄, x ∈ ℒ i → Φ x ∈ ℒ (i + p)) ∧ Φ ∘ₗ Φ = 0 :=
  ⟨fun h ↦ ⟨h.map_mem, h.comp_self⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Pointwise evaluation `Φ (Φ x) = 0` for a generalized coboundary operator `Φ`. -/
theorem IsCoboundaryOp.apply_apply_eq_zero {ℒ : ℤ → Submodule R L} {p : ℤ} {Φ : L →ₗ[R] L}
    (hΦ : IsCoboundaryOp ℒ p Φ) (x : L) :
    Φ (Φ x) = 0 := by
  simpa using LinearMap.congr_fun hΦ.comp_self x

/-- The zero endomorphism is a generalized coboundary operator of any degree `p : ℤ`. -/
theorem IsCoboundaryOp.zero (ℒ : ℤ → Submodule R L) (p : ℤ) :
    IsCoboundaryOp ℒ p (0 : L →ₗ[R] L) where
  map_mem {_ _} _ := zero_mem _
  comp_self := by ext; simp

/-- Scalar multiples of a degree-`p` coboundary operator remain degree-`p` coboundary operators. -/
theorem IsCoboundaryOp.smul {ℒ : ℤ → Submodule R L} {p : ℤ} {Φ : L →ₗ[R] L}
    (hΦ : IsCoboundaryOp ℒ p Φ) (c : R) :
    IsCoboundaryOp ℒ p (c • Φ) where
  map_mem {_ _} hx := Submodule.smul_mem _ c (hΦ.map_mem hx)
  comp_self := by
    ext x
    simp [hΦ.apply_apply_eq_zero]

/-- Every odd-degree homogeneous element `π ∈ ℒ p` satisfying `[π, π] = 0` in a torsion-free
internally decomposed `ℤ`-graded Lie superalgebra defines a degree-`p` generalized coboundary
operator `coboundaryOp bracket π`. -/
theorem IsCoboundaryOp.ofOddBracket {ℒ : ℤ → Submodule R L} [DirectSum.Decomposition ℒ]
    {bracket : L →ₗ[R] L →ₗ[R] L} (hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket)
    [IsAddTorsionFree L] {p : ℤ} (hp : Odd p) {π : L} (hπ : π ∈ ℒ p)
    (hππ : bracket π π = 0) :
    IsCoboundaryOp ℒ p (coboundaryOp bracket π) where
  map_mem {_ _} hx := coboundaryOp_mem hL hπ hx
  comp_self := coboundaryOp_comp_self hL hp hπ hππ

/-- An even positive-degree multivector `P ∈ ⋀[R]^p L` (`p > 0`) satisfying `[P, P]_S = 0`
defines a generalized coboundary operator of superalgebra degree `(p : ℤ) - 1` on the positive
multivector grading `ExteriorAlgebra.posGrading R L`. -/
theorem multivector_isCoboundaryOp_posGrading {L' : Type*} [LieRing L'] [LieAlgebra R L']
    [IsAddTorsionFree (ExteriorAlgebra R L')] {p : ℕ} (hp : Even p) (hp_pos : 0 < p)
    {P : ExteriorAlgebra R L'} (hP : P ∈ ⋀[R]^p L')
    (hPP : ExteriorAlgebra.schoutenBracket R L' P P = 0) :
    IsCoboundaryOp (ExteriorAlgebra.posGrading R L') ((p : ℤ) - 1)
      (coboundaryOp (ExteriorAlgebra.schoutenBracket R L') P) where
  map_mem {_ U} hU := by
    have hPpos : P ∈ ExteriorAlgebra.posGrading R L' ((p : ℤ) - 1) := by
      rw [ExteriorAlgebra.posGrading_of_nonneg (by omega), sub_add_cancel,
        TauCeti.ExteriorAlgebra.integerGrading_natCast]
      exact hP
    exact coboundaryOp_mem (ExteriorAlgebra.isGradedLieAlgebra_posGrading R L') hPpos hU
  comp_self := multivector_coboundaryOp_comp_self hp hP hPP

/-- Restriction of a degree-`p` homogeneous operator `Φ` to the `i`-th homogeneous piece
`ℒ i →ₗ[R] ℒ (i + p)`. -/
def gradedPieceHom (ℒ : ℤ → Submodule R L) (p : ℤ) (Φ : L →ₗ[R] L)
    (hmem : ∀ ⦃i : ℤ⦄ ⦃x : L⦄, x ∈ ℒ i → Φ x ∈ ℒ (i + p)) (i : ℤ) :
    ℒ i →ₗ[R] ℒ (i + p) :=
  (Φ.comp (ℒ i).subtype).codRestrict (ℒ (i + p)) fun x ↦ hmem x.2

/-- Definitional formula for `gradedPieceHom` via `LinearMap.codRestrict`. -/
theorem gradedPieceHom_def (ℒ : ℤ → Submodule R L) (p : ℤ) (Φ : L →ₗ[R] L)
    (hmem : ∀ ⦃i : ℤ⦄ ⦃x : L⦄, x ∈ ℒ i → Φ x ∈ ℒ (i + p)) (i : ℤ) :
    gradedPieceHom ℒ p Φ hmem i =
      (Φ.comp (ℒ i).subtype).codRestrict (ℒ (i + p)) fun x ↦ hmem x.2 := by rfl

theorem gradedPieceHom_apply (ℒ : ℤ → Submodule R L) (p : ℤ) (Φ : L →ₗ[R] L)
    (hmem : ∀ ⦃i : ℤ⦄ ⦃x : L⦄, x ∈ ℒ i → Φ x ∈ ℒ (i + p)) (i : ℤ) (x : ℒ i) :
    gradedPieceHom ℒ p Φ hmem i x = ⟨Φ x.1, hmem x.2⟩ := by rfl

@[simp, grind =]
theorem coe_gradedPieceHom_apply (ℒ : ℤ → Submodule R L) (p : ℤ) (Φ : L →ₗ[R] L)
    (hmem : ∀ ⦃i : ℤ⦄ ⦃x : L⦄, x ∈ ℒ i → Φ x ∈ ℒ (i + p)) (i : ℤ) (x : ℒ i) :
    (gradedPieceHom ℒ p Φ hmem i x : L) = Φ x.1 := by rfl

@[simp, grind =]
theorem gradedPieceHom_eq_zero_iff (ℒ : ℤ → Submodule R L) (p : ℤ) (Φ : L →ₗ[R] L)
    (hmem : ∀ ⦃i : ℤ⦄ ⦃x : L⦄, x ∈ ℒ i → Φ x ∈ ℒ (i + p)) (i : ℤ) (x : ℒ i) :
    gradedPieceHom ℒ p Φ hmem i x = 0 ↔ Φ (x : L) = 0 := by
  rw [Subtype.ext_iff, coe_gradedPieceHom_apply, Submodule.coe_zero]

/-- Characterization of the kernel of `gradedPieceHom ℒ p Φ hmem i`. -/
theorem mem_ker_gradedPieceHom_iff (ℒ : ℤ → Submodule R L) (p : ℤ) (Φ : L →ₗ[R] L)
    (hmem : ∀ ⦃i : ℤ⦄ ⦃x : L⦄, x ∈ ℒ i → Φ x ∈ ℒ (i + p)) (i : ℤ) (x : ℒ i) :
    x ∈ LinearMap.ker (gradedPieceHom ℒ p Φ hmem i) ↔ Φ (x : L) = 0 := by
  rw [LinearMap.mem_ker, gradedPieceHom_eq_zero_iff]

/-- Characterization of the range of `gradedPieceHom ℒ p Φ hmem i`. -/
theorem mem_range_gradedPieceHom_iff (ℒ : ℤ → Submodule R L) (p : ℤ) (Φ : L →ₗ[R] L)
    (hmem : ∀ ⦃i : ℤ⦄ ⦃x : L⦄, x ∈ ℒ i → Φ x ∈ ℒ (i + p)) (i : ℤ) (y : ℒ (i + p)) :
    y ∈ LinearMap.range (gradedPieceHom ℒ p Φ hmem i) ↔ ∃ x ∈ ℒ i, Φ x = (y : L) := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hy⟩

@[simp]
theorem gradedPieceHom_zero (ℒ : ℤ → Submodule R L) (p : ℤ)
    (hmem : ∀ ⦃i : ℤ⦄ ⦃x : L⦄, x ∈ ℒ i → (0 : L →ₗ[R] L) x ∈ ℒ (i + p)) (i : ℤ) :
    gradedPieceHom ℒ p (0 : L →ₗ[R] L) hmem i = 0 := by
  ext x
  simp

/-- The coboundary image submodule `Φ (ℒ (i - p)) ⊆ ℒ i`, transported into `ℒ i` along
`(i - p) + p = i`. -/
def gradedCoboundaryImage (ℒ : ℤ → Submodule R L) (p : ℤ) (Φ : L →ₗ[R] L)
    (hmem : ∀ ⦃i : ℤ⦄ ⦃x : L⦄, x ∈ ℒ i → Φ x ∈ ℒ (i + p)) (i : ℤ) :
    Submodule R (ℒ i) :=
  (LinearMap.range (gradedPieceHom ℒ p Φ hmem (i - p))).map
    (LinearEquiv.ofEq (ℒ (i - p + p)) (ℒ i) (congrArg ℒ (sub_add_cancel i p))).toLinearMap

/-- Definitional formula for `gradedCoboundaryImage`. -/
theorem gradedCoboundaryImage_def (ℒ : ℤ → Submodule R L) (p : ℤ) (Φ : L →ₗ[R] L)
    (hmem : ∀ ⦃i : ℤ⦄ ⦃x : L⦄, x ∈ ℒ i → Φ x ∈ ℒ (i + p)) (i : ℤ) :
    gradedCoboundaryImage ℒ p Φ hmem i =
      (LinearMap.range (gradedPieceHom ℒ p Φ hmem (i - p))).map
        (LinearEquiv.ofEq (ℒ (i - p + p)) (ℒ i)
          (congrArg ℒ (sub_add_cancel i p))).toLinearMap := by rfl

@[simp, grind =]
theorem mem_gradedCoboundaryImage_iff (ℒ : ℤ → Submodule R L) (p : ℤ) (Φ : L →ₗ[R] L)
    (hmem : ∀ ⦃i : ℤ⦄ ⦃x : L⦄, x ∈ ℒ i → Φ x ∈ ℒ (i + p)) (i : ℤ) (y : ℒ i) :
    y ∈ gradedCoboundaryImage ℒ p Φ hmem i ↔ ∃ x ∈ ℒ (i - p), Φ x = (y : L) := by
  rw [gradedCoboundaryImage, Submodule.mem_map]
  simp only [LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨w, ⟨⟨x, hx⟩, rfl⟩, hy⟩
    exact ⟨x, hx, Subtype.ext_iff.mp hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨⟨Φ x, hmem hx⟩, ⟨⟨x, hx⟩, rfl⟩, Subtype.ext hy⟩

/-- Every degree-`i` coboundary in `Φ (ℒ (i - p))` lies in the cocycle submodule
`ker (Φ : ℒ i → ℒ (i + p))`. -/
theorem gradedCoboundaryImage_le_ker {ℒ : ℤ → Submodule R L} {p : ℤ} {Φ : L →ₗ[R] L}
    (hΦ : IsCoboundaryOp ℒ p Φ) (i : ℤ) :
    gradedCoboundaryImage ℒ p Φ hΦ.map_mem i ≤
      LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i) := by
  intro y hy
  rw [mem_gradedCoboundaryImage_iff] at hy
  obtain ⟨x, _, hx⟩ := hy
  rw [mem_ker_gradedPieceHom_iff, ← hx]
  exact hΦ.apply_apply_eq_zero x

/-- The **degree-`p` generalized Poisson-like cohomology module** in grade `i : ℤ`:
`ker (Φ : ℒ i → ℒ (i + p)) ⧸ Φ (ℒ (i - p))`. -/
abbrev GeneralizedPoissonCohomology (ℒ : ℤ → Submodule R L) (p : ℤ) (Φ : L →ₗ[R] L)
    (hΦ : IsCoboundaryOp ℒ p Φ) (i : ℤ) : Type _ :=
  LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i) ⧸
    (gradedCoboundaryImage ℒ p Φ hΦ.map_mem i).comap
      (LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i)).subtype

/-- Definitional quotient presentation of `GeneralizedPoissonCohomology`. -/
theorem GeneralizedPoissonCohomology_def (ℒ : ℤ → Submodule R L) (p : ℤ) (Φ : L →ₗ[R] L)
    (hΦ : IsCoboundaryOp ℒ p Φ) (i : ℤ) :
    GeneralizedPoissonCohomology ℒ p Φ hΦ i =
      (LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i) ⧸
        (gradedCoboundaryImage ℒ p Φ hΦ.map_mem i).comap
          (LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i)).subtype) := by rfl

namespace GeneralizedPoissonCohomology

variable {ℒ : ℤ → Submodule R L} {p : ℤ} {Φ : L →ₗ[R] L} {hΦ : IsCoboundaryOp ℒ p Φ}
  {i : ℤ}

/-- Canonical `R`-linear projection sending a degree-`i` cocycle to its cohomology class. -/
def mk : LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i) →ₗ[R]
    GeneralizedPoissonCohomology ℒ p Φ hΦ i :=
  Submodule.mkQ
    ((gradedCoboundaryImage ℒ p Φ hΦ.map_mem i).comap
      (LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i)).subtype)

/-- Definitional formula for `GeneralizedPoissonCohomology.mk`. -/
theorem mk_def :
    mk (hΦ := hΦ) (i := i) =
      Submodule.mkQ
        ((gradedCoboundaryImage ℒ p Φ hΦ.map_mem i).comap
          (LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i)).subtype) := by rfl

/-- Surjectivity of the quotient map `GeneralizedPoissonCohomology.mk`. -/
theorem mk_surjective : Function.Surjective (mk (hΦ := hΦ) (i := i)) :=
  Submodule.mkQ_surjective _

/-- Kernel of `GeneralizedPoissonCohomology.mk`. -/
theorem ker_mk :
    LinearMap.ker (mk (hΦ := hΦ) (i := i)) =
      (gradedCoboundaryImage ℒ p Φ hΦ.map_mem i).comap
        (LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i)).subtype :=
  Submodule.ker_mkQ _

/-- A cocycle represents the zero cohomology class if and only if it belongs to
`gradedCoboundaryImage ℒ p Φ hΦ.map_mem i`. -/
theorem mk_eq_zero_iff_mem (z : LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i)) :
    mk (hΦ := hΦ) z = 0 ↔ (z : ℒ i) ∈ gradedCoboundaryImage ℒ p Φ hΦ.map_mem i :=
  Submodule.Quotient.mk_eq_zero _

@[simp, grind =]
theorem mk_eq_zero_iff (z : LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i)) :
    mk (hΦ := hΦ) z = 0 ↔ ∃ x ∈ ℒ (i - p), Φ x = ((z : ℒ i) : L) :=
  (mk_eq_zero_iff_mem z).trans (mem_gradedCoboundaryImage_iff ℒ p Φ hΦ.map_mem i z.1)

/-- When the homogeneous piece `ℒ i` is subsingleton (for example `ℒ i = ⊥`), the cohomology
group `GeneralizedPoissonCohomology ℒ p Φ hΦ i` is subsingleton. -/
theorem subsingleton_of_subsingleton [Subsingleton (ℒ i)] :
    Subsingleton (GeneralizedPoissonCohomology ℒ p Φ hΦ i) :=
  inferInstance

end GeneralizedPoissonCohomology

/-- Linear equivalence identifying `GeneralizedPoissonCohomology ℒ p Φ hΦ i` with the cohomology
`ker d₁ ⧸ range d₀` of an intertwined 3-term cochain slice `M₀ --d₀--> M₁ --d₁--> M₂` along
piecewise linear equivalences `e₀ : ℒ (i - p) ≃ₗ[R] M₀`, `e₁ : ℒ i ≃ₗ[R] M₁`, and
`e₂ : ℒ (i + p) ≃ₗ[R] M₂`. -/
def generalizedPoissonCohomologyStepEquiv {M₀ M₁ M₂ : Type*}
    [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    {ℒ : ℤ → Submodule R L} {p : ℤ} {Φ : L →ₗ[R] L} (hΦ : IsCoboundaryOp ℒ p Φ) (i : ℤ)
    (d₀ : M₀ →ₗ[R] M₁) (d₁ : M₁ →ₗ[R] M₂)
    (e₀ : ℒ (i - p) ≃ₗ[R] M₀) (e₁ : ℒ i ≃ₗ[R] M₁) (e₂ : ℒ (i + p) ≃ₗ[R] M₂)
    (hd₀ : ∀ x : ℒ (i - p),
      e₁ ⟨Φ x.1, by simpa only [sub_add_cancel] using hΦ.map_mem x.2⟩ = d₀ (e₀ x))
    (hd₁ : ∀ y : ℒ i, e₂ (gradedPieceHom ℒ p Φ hΦ.map_mem i y) = d₁ (e₁ y)) :
    GeneralizedPoissonCohomology ℒ p Φ hΦ i ≃ₗ[R]
      LinearMap.ker d₁ ⧸ (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype :=
  let eKer : LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i) ≃ₗ[R] LinearMap.ker d₁ :=
    { toFun := fun z ↦ ⟨e₁ z.1, by
        rw [LinearMap.mem_ker, ← hd₁ z.1, LinearMap.mem_ker.mp z.2, map_zero]⟩
      invFun := fun w ↦ ⟨e₁.symm w.1, by
        apply e₂.injective
        rw [map_zero, hd₁, e₁.apply_symm_apply, LinearMap.mem_ker.mp w.2]⟩
      left_inv := fun z ↦ Subtype.ext (e₁.symm_apply_apply z.1)
      right_inv := fun w ↦ Subtype.ext (e₁.apply_symm_apply w.1)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (e₁.map_add z₁.1 z₂.1)
      map_smul' := fun r z ↦ Subtype.ext (e₁.map_smul r z.1) }
  Submodule.Quotient.equiv
    ((gradedCoboundaryImage ℒ p Φ hΦ.map_mem i).comap
      (LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i)).subtype)
    ((LinearMap.range d₀).comap (LinearMap.ker d₁).subtype) eKer
    (by
      ext w
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
        mem_gradedCoboundaryImage_iff, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨z, ⟨x, hx, hzx⟩, rfl⟩
        refine ⟨e₀ ⟨x, hx⟩, ?_⟩
        rw [← hd₀ ⟨x, hx⟩]
        exact congrArg e₁ (Subtype.ext hzx)
      · rintro ⟨m₀, hm₀⟩
        let x : ℒ (i - p) := e₀.symm m₀
        have hmem_i : Φ x.1 ∈ ℒ i := by simpa only [sub_add_cancel] using hΦ.map_mem x.2
        have hker :
            (⟨Φ x.1, hmem_i⟩ : ℒ i) ∈ LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i) := by
          rw [mem_ker_gradedPieceHom_iff]
          exact hΦ.apply_apply_eq_zero x.1
        refine ⟨⟨⟨Φ x.1, hmem_i⟩, hker⟩, ⟨x.1, x.2, rfl⟩, Subtype.ext ?_⟩
        change e₁ ⟨Φ x.1, hmem_i⟩ = w.1
        rw [hd₀ x, e₀.apply_symm_apply, hm₀])

@[simp]
theorem generalizedPoissonCohomologyStepEquiv_mk {M₀ M₁ M₂ : Type*}
    [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    {ℒ : ℤ → Submodule R L} {p : ℤ} {Φ : L →ₗ[R] L} (hΦ : IsCoboundaryOp ℒ p Φ) (i : ℤ)
    (d₀ : M₀ →ₗ[R] M₁) (d₁ : M₁ →ₗ[R] M₂)
    (e₀ : ℒ (i - p) ≃ₗ[R] M₀) (e₁ : ℒ i ≃ₗ[R] M₁) (e₂ : ℒ (i + p) ≃ₗ[R] M₂)
    (hd₀ : ∀ x : ℒ (i - p),
      e₁ ⟨Φ x.1, by simpa only [sub_add_cancel] using hΦ.map_mem x.2⟩ = d₀ (e₀ x))
    (hd₁ : ∀ y : ℒ i, e₂ (gradedPieceHom ℒ p Φ hΦ.map_mem i y) = d₁ (e₁ y))
    (z : LinearMap.ker (gradedPieceHom ℒ p Φ hΦ.map_mem i)) :
    generalizedPoissonCohomologyStepEquiv hΦ i d₀ d₁ e₀ e₁ e₂ hd₀ hd₁
        (GeneralizedPoissonCohomology.mk z) =
      Submodule.Quotient.mk ⟨e₁ z.1, by
        rw [LinearMap.mem_ker, ← hd₁ z.1, LinearMap.mem_ker.mp z.2, map_zero]⟩ := by rfl

/-- Linear isomorphism between two generalized Poisson-like cohomology groups induced by
intertwining linear equivalences on the three relevant graded pieces
`(i₁ - p₁, i₁, i₁ + p₁)` and `(i₂ - p₂, i₂, i₂ + p₂)`. -/
def generalizedPoissonCohomologyEquiv {L₂ : Type*} [AddCommGroup L₂] [Module R L₂]
    {ℒ₁ : ℤ → Submodule R L} {p₁ : ℤ} {Φ₁ : L →ₗ[R] L} (hΦ₁ : IsCoboundaryOp ℒ₁ p₁ Φ₁) (i₁ : ℤ)
    {ℒ₂ : ℤ → Submodule R L₂} {p₂ : ℤ} {Φ₂ : L₂ →ₗ[R] L₂} (hΦ₂ : IsCoboundaryOp ℒ₂ p₂ Φ₂)
    (i₂ : ℤ)
    (e₀ : ℒ₁ (i₁ - p₁) ≃ₗ[R] ℒ₂ (i₂ - p₂))
    (e₁ : ℒ₁ i₁ ≃ₗ[R] ℒ₂ i₂)
    (e₂ : ℒ₁ (i₁ + p₁) ≃ₗ[R] ℒ₂ (i₂ + p₂))
    (h₀ : ∀ x : ℒ₁ (i₁ - p₁),
      (e₁ ⟨Φ₁ x.1, by simpa only [sub_add_cancel] using hΦ₁.map_mem x.2⟩ : L₂) = Φ₂ (e₀ x : L₂))
    (h₁ : ∀ y : ℒ₁ i₁,
      (e₂ (gradedPieceHom ℒ₁ p₁ Φ₁ hΦ₁.map_mem i₁ y) : L₂) = Φ₂ (e₁ y : L₂)) :
    GeneralizedPoissonCohomology ℒ₁ p₁ Φ₁ hΦ₁ i₁ ≃ₗ[R]
      GeneralizedPoissonCohomology ℒ₂ p₂ Φ₂ hΦ₂ i₂ :=
  let d₀ : ℒ₂ (i₂ - p₂) →ₗ[R] ℒ₂ i₂ :=
    (LinearEquiv.ofEq (ℒ₂ (i₂ - p₂ + p₂)) (ℒ₂ i₂)
      (congrArg ℒ₂ (sub_add_cancel i₂ p₂))).toLinearMap ∘ₗ
      gradedPieceHom ℒ₂ p₂ Φ₂ hΦ₂.map_mem (i₂ - p₂)
  have hd₀_range : LinearMap.range d₀ = gradedCoboundaryImage ℒ₂ p₂ Φ₂ hΦ₂.map_mem i₂ := by
    rw [gradedCoboundaryImage_def, LinearMap.range_comp]
  have hd₀ : ∀ x : ℒ₁ (i₁ - p₁),
      e₁ ⟨Φ₁ x.1, by simpa only [sub_add_cancel] using hΦ₁.map_mem x.2⟩ = d₀ (e₀ x) :=
    fun x ↦ Subtype.ext (h₀ x)
  have hd₁ : ∀ y : ℒ₁ i₁,
      e₂ (gradedPieceHom ℒ₁ p₁ Φ₁ hΦ₁.map_mem i₁ y) =
        gradedPieceHom ℒ₂ p₂ Φ₂ hΦ₂.map_mem i₂ (e₁ y) :=
    fun y ↦ Subtype.ext (h₁ y)
  (generalizedPoissonCohomologyStepEquiv hΦ₁ i₁ d₀
    (gradedPieceHom ℒ₂ p₂ Φ₂ hΦ₂.map_mem i₂) e₀ e₁ e₂ hd₀ hd₁).trans
    (Submodule.Quotient.equiv _ _ (LinearEquiv.refl R _) (by
      ext w
      simp [hd₀_range]))

@[simp]
theorem generalizedPoissonCohomologyEquiv_mk {L₂ : Type*} [AddCommGroup L₂] [Module R L₂]
    {ℒ₁ : ℤ → Submodule R L} {p₁ : ℤ} {Φ₁ : L →ₗ[R] L} (hΦ₁ : IsCoboundaryOp ℒ₁ p₁ Φ₁) (i₁ : ℤ)
    {ℒ₂ : ℤ → Submodule R L₂} {p₂ : ℤ} {Φ₂ : L₂ →ₗ[R] L₂} (hΦ₂ : IsCoboundaryOp ℒ₂ p₂ Φ₂)
    (i₂ : ℤ)
    (e₀ : ℒ₁ (i₁ - p₁) ≃ₗ[R] ℒ₂ (i₂ - p₂))
    (e₁ : ℒ₁ i₁ ≃ₗ[R] ℒ₂ i₂)
    (e₂ : ℒ₁ (i₁ + p₁) ≃ₗ[R] ℒ₂ (i₂ + p₂))
    (h₀ : ∀ x : ℒ₁ (i₁ - p₁),
      (e₁ ⟨Φ₁ x.1, by simpa only [sub_add_cancel] using hΦ₁.map_mem x.2⟩ : L₂) = Φ₂ (e₀ x : L₂))
    (h₁ : ∀ y : ℒ₁ i₁,
      (e₂ (gradedPieceHom ℒ₁ p₁ Φ₁ hΦ₁.map_mem i₁ y) : L₂) = Φ₂ (e₁ y : L₂))
    (z : LinearMap.ker (gradedPieceHom ℒ₁ p₁ Φ₁ hΦ₁.map_mem i₁)) :
    generalizedPoissonCohomologyEquiv hΦ₁ i₁ hΦ₂ i₂ e₀ e₁ e₂ h₀ h₁
        (GeneralizedPoissonCohomology.mk z) =
      GeneralizedPoissonCohomology.mk ⟨e₁ z.1, by
        rw [mem_ker_gradedPieceHom_iff, ← h₁ z.1, LinearMap.mem_ker.mp z.2, map_zero,
          Submodule.coe_zero]⟩ := by rfl

/-- Global linear equivalence transfer: if `e : L ≃ₗ[R] L₂` maps each graded piece `ℒ₁ j` onto
`ℒ₂ (σ j)` with `σ (i - p₁) = σ i - p₂`, `σ (i + p₁) = σ i + p₂`, and `e ∘ Φ₁ = Φ₂ ∘ e`, then it
induces a linear isomorphism `H^{i, p₁}(Φ₁) ≃ₗ[R] H^{σ i, p₂}(Φ₂)`. -/
def generalizedPoissonCohomologyEquivOfLinearEquiv {L₂ : Type*} [AddCommGroup L₂] [Module R L₂]
    {ℒ₁ : ℤ → Submodule R L} {p₁ : ℤ} {Φ₁ : L →ₗ[R] L} (hΦ₁ : IsCoboundaryOp ℒ₁ p₁ Φ₁)
    {ℒ₂ : ℤ → Submodule R L₂} {p₂ : ℤ} {Φ₂ : L₂ →ₗ[R] L₂} (hΦ₂ : IsCoboundaryOp ℒ₂ p₂ Φ₂)
    (e : L ≃ₗ[R] L₂) (σ : ℤ → ℤ)
    (hmem : ∀ j : ℤ, ∀ x : L, x ∈ ℒ₁ j ↔ e x ∈ ℒ₂ (σ j))
    (hcomm : ∀ x : L, Φ₂ (e x) = e (Φ₁ x))
    (i : ℤ) (hsub : σ (i - p₁) = σ i - p₂) (hadd : σ (i + p₁) = σ i + p₂) :
    GeneralizedPoissonCohomology ℒ₁ p₁ Φ₁ hΦ₁ i ≃ₗ[R]
      GeneralizedPoissonCohomology ℒ₂ p₂ Φ₂ hΦ₂ (σ i) :=
  let pieceEquiv : ∀ (j k : ℤ), σ j = k → (ℒ₁ j ≃ₗ[R] ℒ₂ k) := fun j k hjk ↦
    { toFun := fun x ↦ ⟨e x.1, hjk ▸ (hmem j x.1).mp x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, (hmem j (e.symm y.1)).mpr (by
        rw [e.apply_symm_apply, hjk]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (e.map_smul r x.1) }
  generalizedPoissonCohomologyEquiv hΦ₁ i hΦ₂ (σ i)
    (pieceEquiv (i - p₁) (σ i - p₂) hsub)
    (pieceEquiv i (σ i) rfl)
    (pieceEquiv (i + p₁) (σ i + p₂) hadd)
    (fun x ↦ (hcomm x.1).symm)
    (fun y ↦ (hcomm y.1).symm)

end GeneralizedCohomology

section BettiRankNullity

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- Natural-number rank-nullity identity for generalized Poisson-like cohomology over a field `K`:
`finrank H^{i, p}(Φ) + rank (Φ|_{ℒ i}) + rank (Φ|_{ℒ (i - p)}) = finrank (ℒ i)`. -/
theorem finrank_generalizedPoissonCohomology_add_ranges {ℒ : ℤ → Submodule K L} {p : ℤ}
    {Φ : L →ₗ[K] L} (hΦ : IsCoboundaryOp ℒ p Φ) (i : ℤ) [Module.Finite K (ℒ i)] :
    Module.finrank K (GeneralizedPoissonCohomology ℒ p Φ hΦ i) +
      Module.finrank K (LinearMap.range (gradedPieceHom ℒ p Φ hΦ.map_mem i)) +
      Module.finrank K (LinearMap.range (gradedPieceHom ℒ p Φ hΦ.map_mem (i - p))) =
      Module.finrank K (ℒ i) := by
  let f := gradedPieceHom ℒ p Φ hΦ.map_mem i
  let g := gradedPieceHom ℒ p Φ hΦ.map_mem (i - p)
  let imSub := gradedCoboundaryImage ℒ p Φ hΦ.map_mem i
  let e : ℒ (i - p + p) ≃ₗ[K] ℒ i :=
    LinearEquiv.ofEq (ℒ (i - p + p)) (ℒ i) (congrArg ℒ (sub_add_cancel i p))
  have him : Module.finrank K imSub = Module.finrank K (LinearMap.range g) :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective (LinearMap.range g)).symm.finrank_eq
  have hle : imSub ≤ LinearMap.ker f := gradedCoboundaryImage_le_ker hΦ i
  have hsub : Module.finrank K (imSub.comap (LinearMap.ker f).subtype) =
      Module.finrank K imSub := by
    have hmap : (imSub.comap (LinearMap.ker f).subtype).map (LinearMap.ker f).subtype = imSub := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
    have heq := (Submodule.equivMapOfInjective (LinearMap.ker f).subtype
      Subtype.val_injective (imSub.comap (LinearMap.ker f).subtype)).finrank_eq
    rwa [hmap] at heq
  have hq : Module.finrank K (GeneralizedPoissonCohomology ℒ p Φ hΦ i) +
      Module.finrank K imSub = Module.finrank K (LinearMap.ker f) := by
    have h := Submodule.finrank_quotient_add_finrank (imSub.comap (LinearMap.ker f).subtype)
    rw [hsub] at h
    exact h
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  change Module.finrank K (GeneralizedPoissonCohomology ℒ p Φ hΦ i) +
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.range g) =
    Module.finrank K (ℒ i)
  omega

/-- Integer Betti number formula for generalized Poisson-like cohomology over a field `K`:
`dim_K H^{i, p}(Φ) = dim_K (ℒ i) - rank (Φ|_{ℒ i}) - rank (Φ|_{ℒ (i - p)})`. -/
theorem finrank_generalizedPoissonCohomology {ℒ : ℤ → Submodule K L} {p : ℤ} {Φ : L →ₗ[K] L}
    (hΦ : IsCoboundaryOp ℒ p Φ) (i : ℤ) [Module.Finite K (ℒ i)] :
    (Module.finrank K (GeneralizedPoissonCohomology ℒ p Φ hΦ i) : ℤ) =
      (Module.finrank K (ℒ i) : ℤ) -
        (Module.finrank K (LinearMap.range (gradedPieceHom ℒ p Φ hΦ.map_mem i)) : ℤ) -
        (Module.finrank K (LinearMap.range (gradedPieceHom ℒ p Φ hΦ.map_mem (i - p))) : ℤ) := by
  have h := finrank_generalizedPoissonCohomology_add_ranges hΦ i
  omega

end BettiRankNullity

end Papers.arxiv_2306_17409
