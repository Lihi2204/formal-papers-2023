module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, Pete
   Casazza, Sigrid Heineken, Clara Hollomey, Patricia Morillas, Mitra Shamsabadi, "A Survey of
   Fusion Frames in Hilbert Spaces", arXiv:2303.01202 (v1), https://arxiv.org/abs/2303.01202,
   DOI: https://doi.org/10.1007/978-3-031-41130-4_11. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01202.Defs
public import PaperLib.Analysis.InnerProductSpace.BesselCharacterization
public import PaperLib.Analysis.InnerProductSpace.ExactSystem
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Preliminaries: Operator Theory and Classical Frame Theory

Formalization of all preliminary operator-theoretic and classical Hilbert-space frame-theoretic
results from Section 2 (`Preliminaries`) of *A Survey of Fusion Frames in Hilbert Spaces*
(`arXiv:2303.01202v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- Moore–Penrose pseudoinverse properties (`ker_moorePenrose_eq`, `range_moorePenrose_eq`,
  `apply_moorePenrose_eq_self`, `eq_moorePenrose_of_relations`,
  `existsUnique_moorePenrose_of_relations`, `comp_moorePenrose_eq_starProjection`,
  `moorePenrose_comp_eq_starProjection_ker_orth`, `moorePenrose_comp_eq_starProjection_range`,
  `moorePenrose_adjoint_eq`, `compAdjointOnRangeEquiv`,
  `moorePenrose_apply_mem_range_eq_adjoint_inv`,
  `moorePenrose_eq_adjoint_comp_inv_of_surjective`, `moorePenrose_of_bijective`,
  `moorePenrose_coe_equiv`).
- General Banach space theorems (`density_principle`, `neumann_isUnit`, `boundedInverseEquiv`,
  `bounded_inverse_theorem`, `uniform_boundedness_principle`).
- Classical frame operator bridges (`IsVectorSynthesisOp.unique`, `IsVectorAnalysisOp.unique`,
  `IsVectorFrameOp.unique`, `isBesselFamily_of_isVectorAnalysisOp`,
  `isVectorAnalysisOp_adjoint_of_isVectorSynthesisOp`,
  `isVectorSynthesisOp_adjoint_of_isVectorAnalysisOp`,
  `isBesselFamily_iff_exists_isVectorSynthesisOp_norm_le`, `isTightFrame_iff_frameCLM_eq_smul_id`,
  `IsTightFrame.reconstruction_hasSum`).
- Classical frame operator characterizations (`bessel_char_tfae`,
  `exists_isBesselFamily_iff_exists_isVectorSynthesisOp`,
  `exists_isBesselFamily_iff_exists_isVectorAnalysisOp`, `frame_char_tfae`,
  `exists_isHilbertFrame_iff_exists_surjective_synthesisOp`,
  `exists_isHilbertFrame_iff_exists_injective_closedRange_analysisOp`, `rieszBasis_char_tfae`,
  `exists_isRieszBasis_iff_exists_bijective_synthesisOp`,
  `exists_isRieszBasis_iff_exists_bijective_analysisOp`).

## Source correspondence

Corresponds to the first half of Section 2 (`Preliminaries`, `Main.tex:167-268`) of
`Main.tex` (`arXiv:2303.01202v1`), including:
- Eq. `\eqref{pseudoinverse2}` and surrounding pseudoinverse identities (`Main.tex:170-173`)
- Density Principle, Neumann's Theorem, Bounded Inverse Theorem, Uniform Boundedness Principle
  (`Main.tex:179-194`)
- Subsection 2.1 operator identities (`\eqref{framerec}`, `\eqref{dualframedef}`,
  `Main.tex:224-242`)
- Theorems `\ref{Besselchar}` and `\ref{framechar}`, plus the synthesis/analysis operator clauses
  of Theorem `\ref{rieszbasischar}`

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2303_01202

/-! ### Moore–Penrose Pseudoinverse Properties -/

section MoorePenroseProperties

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The kernel of the Moore–Penrose pseudoinverse `A.moorePenrose hA` is `A.rangeᗮ`. -/
theorem ker_moorePenrose_eq (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    (A.moorePenrose hA).ker = A.rangeᗮ :=
  A.ker_moorePenrose hA

/-- The range of the Moore–Penrose pseudoinverse `A.moorePenrose hA` is `A.kerᗮ`. -/
theorem range_moorePenrose_eq (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    (A.moorePenrose hA).range = A.kerᗮ :=
  A.range_moorePenrose hA

/-- On `A.range`, the Moore–Penrose pseudoinverse acts as a right inverse of `A`. -/
theorem apply_moorePenrose_eq_self (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    {x : H₂} (hx : x ∈ A.range) : A (A.moorePenrose hA x) = x :=
  A.apply_moorePenrose_of_mem_range hA hx

/-- Any bounded linear operator `B : H₂ →L[𝕜] H₁` satisfying `B.ker = A.rangeᗮ`,
`B.range = A.kerᗮ`, and `A (B x) = x` on `A.range` coincides with `A.moorePenrose hA`. -/
theorem eq_moorePenrose_of_relations (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    (B : H₂ →L[𝕜] H₁) (hker : B.ker = A.rangeᗮ) (hrng : B.range = A.kerᗮ)
    (hright : ∀ x ∈ A.range, A (B x) = x) : B = A.moorePenrose hA := by
  have : CompleteSpace A.range := hA.completeSpace_coe
  ext y
  have hy_split : y = (A.range.starProjection y : H₂) + (y - A.range.starProjection y) := by
    abel
  have hp_mem : A.range.starProjection y ∈ A.range := A.range.starProjection_apply_mem y
  have hq_mem : y - A.range.starProjection y ∈ A.rangeᗮ :=
    Submodule.sub_starProjection_mem_orthogonal y
  have hBq : B (y - A.range.starProjection y) = 0 := by
    change (B : H₂ →ₗ[𝕜] H₁) (y - A.range.starProjection y) = 0
    rw [← LinearMap.mem_ker, hker]
    exact hq_mem
  have hMq : A.moorePenrose hA (y - A.range.starProjection y) = 0 :=
    A.moorePenrose_apply_of_mem_orthogonal_range hA hq_mem
  have hBy : B y = B (A.range.starProjection y) := by
    conv_lhs => rw [hy_split]
    rw [map_add, hBq, add_zero]
  have hMy : A.moorePenrose hA y = A.moorePenrose hA (A.range.starProjection y) := by
    conv_lhs => rw [hy_split]
    rw [map_add, hMq, add_zero]
  have hdiff_ker : B y - A.moorePenrose hA y ∈ A.ker := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, hBy, hMy, hright _ hp_mem,
      A.apply_moorePenrose_of_mem_range hA hp_mem, sub_self]
  have hdiff_orth : B y - A.moorePenrose hA y ∈ A.kerᗮ := by
    refine A.kerᗮ.sub_mem ?_ (A.moorePenrose_apply_mem_ker_orthogonal hA y)
    rw [← hrng]
    exact ⟨y, rfl⟩
  have hzero : B y - A.moorePenrose hA y ∈ (⊥ : Submodule 𝕜 H₁) := by
    rw [← Submodule.inf_orthogonal_eq_bot A.ker]
    exact ⟨hdiff_ker, hdiff_orth⟩
  exact sub_eq_zero.mp ((Submodule.mem_bot 𝕜).mp hzero)

/-- Uniqueness characterization of the Moore–Penrose pseudoinverse via its three defining
kernel, range, and right-inverse relations. -/
theorem existsUnique_moorePenrose_of_relations (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    ∃! B : H₂ →L[𝕜] H₁, B.ker = A.rangeᗮ ∧ B.range = A.kerᗮ ∧
      ∀ x ∈ A.range, A (B x) = x :=
  ⟨A.moorePenrose hA, ⟨A.ker_moorePenrose hA, A.range_moorePenrose hA,
    fun _ hx ↦ A.apply_moorePenrose_of_mem_range hA hx⟩,
    fun B ⟨hker, hrng, hright⟩ ↦ eq_moorePenrose_of_relations A hA B hker hrng hright⟩

/-- `A ∘L A.moorePenrose hA` is the orthogonal projection onto `A.range`. -/
theorem comp_moorePenrose_eq_starProjection (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) [A.range.HasOrthogonalProjection] :
    A ∘L A.moorePenrose hA = A.range.starProjection :=
  A.comp_moorePenrose_eq_starProjection_range hA

/-- `A.moorePenrose hA ∘L A` is the orthogonal projection onto `A.kerᗮ`. -/
theorem moorePenrose_comp_eq_starProjection_ker_orth (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) :
    A.moorePenrose hA ∘L A = A.kerᗮ.starProjection :=
  A.moorePenrose_comp_eq_starProjection_ker_orthogonal hA

/-- `A.moorePenrose hA ∘L A` is the orthogonal projection onto `(A.moorePenrose hA).range`. -/
theorem moorePenrose_comp_eq_starProjection_range (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) [(A.moorePenrose hA).range.HasOrthogonalProjection] :
    A.moorePenrose hA ∘L A = (A.moorePenrose hA).range.starProjection := by
  have hsub : (A.moorePenrose hA).range = A.kerᗮ := A.range_moorePenrose hA
  rw [A.moorePenrose_comp_eq_starProjection_ker_orthogonal hA]
  ext x
  have heq : A.kerᗮ.starProjection = (A.moorePenrose hA).range.starProjection := by
    congr 1; exact hsub.symm
  exact DFunLike.congr_fun heq x

/-- If `A` has closed range, then `A.adjoint` has closed range and its Moore–Penrose
pseudoinverse equals `(A.moorePenrose hA).adjoint`. -/
theorem moorePenrose_adjoint_eq (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    A.adjoint.moorePenrose (A.isClosed_range_adjoint_of_isClosed_range hA) =
      (A.moorePenrose hA).adjoint :=
  A.moorePenrose_adjoint hA

/-- For a closed-range operator `A : H₁ →L[𝕜] H₂`, `A ∘L A.adjoint` has range equal to
`A.range`. -/
theorem range_comp_adjoint_eq (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    (A ∘L A.adjoint).range = A.range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    exact ⟨A.adjoint y, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have : CompleteSpace A.range := hA.completeSpace_coe
    have hsplit : x = (A.kerᗮ.starProjection x : H₁) + A.ker.starProjection x := by
      rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
    have hAx : A x = A (A.kerᗮ.starProjection x : H₁) := by
      conv_lhs => rw [hsplit]
      have hker : A (A.ker.starProjection x) = 0 := by
        have hm : A.ker.starProjection x ∈ A.ker := A.ker.starProjection_apply_mem x
        rwa [LinearMap.mem_ker, coe_coe] at hm
      rw [map_add, hker, add_zero]
    have hmem_adj : (A.kerᗮ.starProjection x : H₁) ∈ A.adjoint.range := by
      rw [A.range_adjoint_eq_orthogonal_ker_of_isClosed_range hA]
      exact A.kerᗮ.starProjection_apply_mem x
    obtain ⟨y, hy⟩ := hmem_adj
    refine ⟨y, ?_⟩
    change A (A.adjoint y) = A x
    have hy' : A.adjoint y = A.kerᗮ.starProjection x := hy
    rw [hy', ← hAx]

/-- For any bounded operator `A : H₁ →L[𝕜] H₂`, the kernel of `A ∘L A.adjoint` equals `A.rangeᗮ`. -/
theorem ker_comp_adjoint_eq (A : H₁ →L[𝕜] H₂) :
    (A ∘L A.adjoint).ker = A.rangeᗮ := by
  rw [A.orthogonal_range]
  ext y
  simp only [LinearMap.mem_ker, coe_coe, comp_apply]
  refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [hy, map_zero]⟩
  have hnorm : ‖A.adjoint y‖ ^ 2 = 0 := by
    have hre : RCLike.re ⟪A.adjoint y, A.adjoint y⟫_𝕜 = 0 := by
      rw [A.adjoint_inner_left, hy, inner_zero_right, map_zero]
    rwa [inner_self_eq_norm_sq] at hre
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- Continuous linear automorphism of `A.range` induced by `A ∘L A.adjoint` when `A` has
closed range. -/
def compAdjointOnRangeEquiv (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂)) :
    A.range ≃L[𝕜] A.range :=
  have : CompleteSpace A.range := hA.completeSpace_coe
  let T : A.range →L[𝕜] A.range :=
    ((A ∘L A.adjoint).domRestrict A.range).codRestrict A.range fun y ↦
      ⟨A.adjoint y.1, rfl⟩
  have hT_inj : Function.Injective T := by
    intro y₁ y₂ hyeq
    rw [← sub_eq_zero]
    have hker : ((y₁ - y₂ : A.range) : H₂) ∈ (A ∘L A.adjoint).ker := by
      rw [LinearMap.mem_ker, coe_coe]
      have h0 : T (y₁ - y₂) = 0 := by rw [map_sub, hyeq, sub_self]
      exact congrArg Subtype.val h0
    rw [ker_comp_adjoint_eq] at hker
    have hmem : ((y₁ - y₂ : A.range) : H₂) ∈ A.range ⊓ A.rangeᗮ :=
      ⟨(y₁ - y₂).2, hker⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hmem
    exact Subtype.ext ((Submodule.mem_bot 𝕜).mp hmem)
  have hT_surj : Function.Surjective T := by
    intro ⟨z, hz⟩
    rw [← range_comp_adjoint_eq A hA] at hz
    obtain ⟨y, rfl⟩ := hz
    let yr : A.range := A.range.orthogonalProjectionOnto y
    have hy_orth : y - (yr : H₂) ∈ A.rangeᗮ := Submodule.sub_starProjection_mem_orthogonal y
    have hAA : (A ∘L A.adjoint) (yr : H₂) = (A ∘L A.adjoint) y := by
      have hsub : y - (yr : H₂) ∈ (A ∘L A.adjoint).ker := by
        rw [ker_comp_adjoint_eq]; exact hy_orth
      rw [LinearMap.mem_ker, coe_coe, map_sub, sub_eq_zero] at hsub
      exact hsub.symm
    exact ⟨yr, Subtype.ext hAA⟩
  ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT_inj)
    (LinearMap.range_eq_top.mpr hT_surj)

/-- Evaluation of `compAdjointOnRangeEquiv`. -/
@[simp]
theorem compAdjointOnRangeEquiv_apply (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    (y : A.range) : ((compAdjointOnRangeEquiv A hA y : A.range) : H₂) = A (A.adjoint y.1) := by
  rw [compAdjointOnRangeEquiv]
  rfl

/-- On `A.range`, the Moore–Penrose pseudoinverse satisfies the explicit formula
`A† y = A^* ((A ∘ A^*)|_{range A})⁻¹ y`. -/
theorem moorePenrose_apply_mem_range_eq_adjoint_inv (A : H₁ →L[𝕜] H₂)
    (hA : IsClosed (A.range : Set H₂)) {y : H₂} (hy : y ∈ A.range) :
    A.moorePenrose hA y = A.adjoint ((compAdjointOnRangeEquiv A hA).symm ⟨y, hy⟩ : H₂) := by
  let z : H₂ := ((compAdjointOnRangeEquiv A hA).symm ⟨y, hy⟩ : H₂)
  have hAz : A (A.adjoint z) = y := by
    have h := congrArg Subtype.val ((compAdjointOnRangeEquiv A hA).apply_symm_apply ⟨y, hy⟩)
    rw [compAdjointOnRangeEquiv_apply] at h
    exact h
  have hmem1 : A.adjoint z ∈ A.kerᗮ := by
    rw [← A.range_adjoint_eq_orthogonal_ker_of_isClosed_range hA]
    exact ⟨z, rfl⟩
  have hmem2 : A.moorePenrose hA y ∈ A.kerᗮ := A.moorePenrose_apply_mem_ker_orthogonal hA y
  have hker : A.moorePenrose hA y - A.adjoint z ∈ A.ker := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, A.apply_moorePenrose_of_mem_range hA hy, hAz,
      sub_self]
  have horth : A.moorePenrose hA y - A.adjoint z ∈ A.kerᗮ := A.kerᗮ.sub_mem hmem2 hmem1
  have hbot : A.moorePenrose hA y - A.adjoint z ∈ (⊥ : Submodule 𝕜 H₁) := by
    rw [← Submodule.inf_orthogonal_eq_bot A.ker]
    exact ⟨hker, horth⟩
  exact sub_eq_zero.mp ((Submodule.mem_bot 𝕜).mp hbot)

/-- When `A` is surjective, `A ∘L A.adjoint` is bijective and `A.moorePenrose` equals
`A.adjoint ∘L (A ∘L A.adjoint)⁻¹`. -/
theorem moorePenrose_eq_adjoint_comp_inv_of_surjective (A : H₁ →L[𝕜] H₂)
    (hsurj : Function.Surjective A) :
    ∃ (e : H₂ ≃L[𝕜] H₂), (e : H₂ →L[𝕜] H₂) = A ∘L A.adjoint ∧
      A.moorePenrose (by rw [LinearMap.range_eq_top.mpr hsurj]; exact isClosed_univ) =
        A.adjoint ∘L (e.symm : H₂ →L[𝕜] H₂) := by
  have hrng_top : A.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hA : IsClosed (A.range : Set H₂) := by rw [hrng_top]; exact isClosed_univ
  have hker : (A ∘L A.adjoint).ker = ⊥ := by
    rw [ker_comp_adjoint_eq, hrng_top, Submodule.top_orthogonal_eq_bot]
  have hrng : (A ∘L A.adjoint).range = ⊤ := by
    rw [range_comp_adjoint_eq A hA, hrng_top]
  let e := ContinuousLinearEquiv.ofBijective (A ∘L A.adjoint) hker hrng
  refine ⟨e, ContinuousLinearEquiv.coe_ofBijective _ hker hrng, ?_⟩
  ext y
  have hy : y ∈ A.range := hrng_top ▸ Submodule.mem_top
  rw [moorePenrose_apply_mem_range_eq_adjoint_inv A hA hy, comp_apply]
  congr 1
  apply e.injective
  have h1 : A (A.adjoint ((compAdjointOnRangeEquiv A hA).symm ⟨y, hy⟩ : H₂)) = y := by
    have h := congrArg Subtype.val ((compAdjointOnRangeEquiv A hA).apply_symm_apply ⟨y, hy⟩)
    rw [compAdjointOnRangeEquiv_apply] at h
    exact h
  change A (A.adjoint ((compAdjointOnRangeEquiv A hA).symm ⟨y, hy⟩ : H₂)) = e (e.symm y)
  rw [h1]
  exact (e.apply_symm_apply y).symm

/-- If `A : H₁ →L[𝕜] H₂` is bounded and bijective, its Moore–Penrose pseudoinverse coincides with
its two-sided bounded inverse. -/
theorem moorePenrose_of_bijective (A : H₁ →L[𝕜] H₂) (hA : IsClosed (A.range : Set H₂))
    (hbij : Function.Bijective A) :
    A.moorePenrose hA =
      ((ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hbij.1)
        (LinearMap.range_eq_top.mpr hbij.2)).symm : H₂ →L[𝕜] H₁) := by
  let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2)
  ext y
  apply hbij.1
  have hy : y ∈ A.range := by
    rw [LinearMap.range_eq_top.mpr hbij.2]
    exact Submodule.mem_top
  rw [A.apply_moorePenrose_of_mem_range hA hy]
  exact (e.apply_symm_apply y).symm

/-- For a continuous linear equivalence `e : H₁ ≃L[𝕜] H₂`, the Moore–Penrose pseudoinverse of
`(e : H₁ →L[𝕜] H₂)` equals `(e.symm : H₂ →L[𝕜] H₁)`. -/
theorem moorePenrose_coe_equiv (e : H₁ ≃L[𝕜] H₂)
    (hA : IsClosed ((e : H₁ →L[𝕜] H₂).range : Set H₂)) :
    (e : H₁ →L[𝕜] H₂).moorePenrose hA = (e.symm : H₂ →L[𝕜] H₁) := by
  ext y
  apply e.injective
  have hy : y ∈ (e : H₁ →L[𝕜] H₂).range := ⟨e.symm y, e.apply_symm_apply y⟩
  have happ : (e : H₁ →L[𝕜] H₂) ((e : H₁ →L[𝕜] H₂).moorePenrose hA y) = y :=
    (e : H₁ →L[𝕜] H₂).apply_moorePenrose_of_mem_range hA hy
  exact happ.trans (e.apply_symm_apply y).symm

end MoorePenroseProperties

/-! ### General Banach Space Preliminaries -/

section BanachPreliminaries

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **Density Principle**: a bounded linear map `T : ↥V →L[𝕜] Y` on a dense subspace `V` of a
normed space `X` into a Banach space `Y` admits a unique bounded linear extension
`Ttilde : X →L[𝕜] Y` with `‖Ttilde‖ = ‖T‖`. -/
theorem density_principle [CompleteSpace Y] (V : Submodule 𝕜 X)
    (hV : Dense (V : Set X)) (T : ↥V →L[𝕜] Y) :
    ∃! Ttilde : X →L[𝕜] Y, (∀ x : ↥V, Ttilde x = T x) ∧ ‖Ttilde‖ = ‖T‖ := by
  have hdense : DenseRange (V.subtypeL : ↥V →ₗ[𝕜] X) := by
    simpa [DenseRange] using hV
  have hbound : ∀ x : ↥V, ‖T x‖ ≤ ‖T‖ * ‖(V.subtypeL : ↥V →ₗ[𝕜] X) x‖ := fun x ↦ by
    simpa using T.le_opNorm x
  let Ttilde : X →L[𝕜] Y := T.toLinearMap.extendOfNorm (V.subtypeL : ↥V →ₗ[𝕜] X)
  have hext : ∀ x : ↥V, Ttilde x = T x := fun x ↦
    T.toLinearMap.extendOfNorm_eq hdense ⟨‖T‖, hbound⟩ x
  have hle : ‖Ttilde‖ ≤ ‖T‖ :=
    LinearMap.opNorm_extendOfNorm_le hdense (norm_nonneg T) hbound
  have hge : ‖T‖ ≤ ‖Ttilde‖ := by
    refine T.opNorm_le_bound (norm_nonneg Ttilde) fun x ↦ ?_
    rw [← hext x]
    simpa using Ttilde.le_opNorm (x : X)
  refine ⟨Ttilde, ⟨hext, le_antisymm hle hge⟩, fun S ⟨hS, _⟩ ↦ ?_⟩
  refine (LinearMap.extendOfNorm_unique hdense ‖T‖ hbound S ?_).symm
  ext x
  exact hS x

/-- **Neumann's Theorem**: if `T : X →L[𝕜] X` on a Banach space `X` satisfies `‖1 - T‖ < 1`,
then `T` is invertible (`IsUnit T`). -/
theorem neumann_isUnit [CompleteSpace X] {T : X →L[𝕜] X} (hT : ‖1 - T‖ < 1) : IsUnit T := by
  have hu : IsUnit (1 - (1 - T)) := isUnit_one_sub_of_norm_lt_one hT
  simpa only [sub_sub_cancel] using hu

/-- Bundled continuous linear equivalence `X ≃L[𝕜] Y` induced by a bijective bounded linear map
`T : X →L[𝕜] Y` between Banach spaces. -/
def boundedInverseEquiv [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y)
    (hT : Function.Bijective T) : X ≃L[𝕜] Y :=
  ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT.1)
    (LinearMap.range_eq_top.mpr hT.2)

/-- Evaluation of `boundedInverseEquiv`. -/
@[simp]
theorem boundedInverseEquiv_apply [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y)
    (hT : Function.Bijective T) (x : X) : boundedInverseEquiv T hT x = T x := by
  rw [boundedInverseEquiv]
  rfl

/-- **Bounded Inverse Theorem**: any bounded bijective linear operator `T : X →L[𝕜] Y` between
Banach spaces admits a bounded two-sided inverse `S : Y →L[𝕜] X`. -/
theorem bounded_inverse_theorem [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y)
    (hT : Function.Bijective T) :
    ∃ S : Y →L[𝕜] X, S ∘L T = 1 ∧ T ∘L S = 1 := by
  let e := boundedInverseEquiv T hT
  refine ⟨(e.symm : Y →L[𝕜] X), ?_, ?_⟩
  · ext x; exact e.symm_apply_apply x
  · ext y; exact e.apply_symm_apply y

/-- **Uniform Boundedness Principle** for pointwise convergent sequences of bounded linear
operators from a Banach space `X` to a normed space `Y`. -/
theorem uniform_boundedness_principle [CompleteSpace X] (T : ℕ → X →L[𝕜] Y) (L : X → Y)
    (hlim : ∀ x : X, Tendsto (fun n ↦ T n x) atTop (𝓝 (L x))) :
    ∃ Tlim : X →L[𝕜] Y,
      (∀ x : X, Tlim x = L x) ∧
      ‖Tlim‖ ≤ Filter.liminf (fun n ↦ ‖T n‖) atTop ∧
      Filter.liminf (fun n ↦ ‖T n‖) atTop ≤ ⨆ n, ‖T n‖ ∧
      BddAbove (Set.range (fun n ↦ ‖T n‖)) := by
  have hpt : ∀ x : X, ∃ C : ℝ, ∀ n : ℕ, ‖T n x‖ ≤ C := fun x ↦ by
    obtain ⟨C, hC⟩ := ((hlim x).norm.bddAbove_range)
    exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  have hbdd : BddAbove (Set.range (fun n : ℕ ↦ ‖T n‖)) := ⟨C', by rintro _ ⟨n, rfl⟩; exact hC' n⟩
  have hnonneg : ∀ n : ℕ, 0 ≤ ‖T n‖ := fun n ↦ norm_nonneg _
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ ‖T n‖) := by
    refine ⟨C', fun a ha ↦ ?_⟩
    obtain ⟨n, hn⟩ := (eventually_map.mp ha).exists
    exact hn.trans (hC' n)
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ ‖T n‖) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hnonneg)⟩
  set M : ℝ := Filter.liminf (fun n ↦ ‖T n‖) atTop
  have hM_nonneg : 0 ≤ M := Filter.le_liminf_of_le hcobdd (Eventually.of_forall hnonneg)
  have hL_add : ∀ x y : X, L (x + y) = L x + L y := fun x y ↦ by
    have h1 := hlim (x + y)
    have h2 : Tendsto (fun n ↦ T n (x + y)) atTop (𝓝 (L x + L y)) := by
      simpa only [map_add] using (hlim x).add (hlim y)
    exact tendsto_nhds_unique h1 h2
  have hL_smul : ∀ (c : 𝕜) (x : X), L (c • x) = c • L x := fun c x ↦ by
    have h1 := hlim (c • x)
    have h2 : Tendsto (fun n ↦ T n (c • x)) atTop (𝓝 (c • L x)) := by
      simpa only [map_smul] using (hlim x).const_smul c
    exact tendsto_nhds_unique h1 h2
  let Llin : X →ₗ[𝕜] Y :=
    { toFun := L
      map_add' := hL_add
      map_smul' := hL_smul }
  have hbound : ∀ x : X, ‖Llin x‖ ≤ M * ‖x‖ := fun x ↦ by
    change ‖L x‖ ≤ M * ‖x‖
    by_contra hlt
    push Not at hlt
    have hx_pos : 0 < ‖x‖ := by
      by_contra hx0
      have hx0' : x = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hx0) (norm_nonneg x))
      have hL0 : L 0 = 0 := by simpa using hL_smul 0 0
      rw [hx0', hL0, norm_zero, norm_zero, mul_zero] at hlt
      exact lt_irrefl _ hlt
    have hdiv : M < ‖L x‖ / ‖x‖ := (lt_div_iff₀ hx_pos).mpr hlt
    obtain ⟨r, hMr, hrL⟩ := exists_between hdiv
    have hfreq : ∃ᶠ n in atTop, ‖T n‖ < r := Filter.frequently_lt_of_liminf_lt hcobdd hMr
    have hfreq_norm : ∃ᶠ n in atTop, ‖T n x‖ ≤ r * ‖x‖ :=
      hfreq.mono fun n hn ↦ ((T n).le_opNorm x).trans (mul_le_mul_of_nonneg_right hn.le hx_pos.le)
    have hrL' : r * ‖x‖ < ‖L x‖ := (lt_div_iff₀ hx_pos).mp hrL
    have hev_gt : ∀ᶠ n in atTop, r * ‖x‖ < ‖T n x‖ :=
      (hlim x).norm.eventually (eventually_gt_nhds hrL')
    obtain ⟨n, hn1, hn2⟩ := (hfreq_norm.and_eventually hev_gt).exists
    exact (not_le_of_gt hn2) hn1
  let Tlim : X →L[𝕜] Y := Llin.mkContinuous M hbound
  have hTlim_norm : ‖Tlim‖ ≤ M := LinearMap.mkContinuous_norm_le Llin hM_nonneg hbound
  have hM_le_sup : M ≤ ⨆ n : ℕ, ‖T n‖ :=
    Filter.liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n ↦
      le_ciSup hbdd n)) hbdd_ge
  exact ⟨Tlim, fun _ ↦ rfl, hTlim_norm, hM_le_sup, hbdd⟩

end BanachPreliminaries

/-! ### Classical Frame Operator Bridges -/

section VectorOperatorBridges

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Uniqueness of the vector synthesis operator. -/
theorem IsVectorSynthesisOp.unique {φ : I → H} {D₁ D₂ : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H}
    (h₁ : IsVectorSynthesisOp 𝕜 φ D₁) (h₂ : IsVectorSynthesisOp 𝕜 φ D₂) : D₁ = D₂ := by
  rw [isVectorSynthesisOp_iff] at h₁ h₂
  ext1 c
  exact (h₁ c).unique (h₂ c)

/-- Uniqueness of the vector analysis operator. -/
theorem IsVectorAnalysisOp.unique {φ : I → H} {C₁ C₂ : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2}
    (h₁ : IsVectorAnalysisOp 𝕜 φ C₁) (h₂ : IsVectorAnalysisOp 𝕜 φ C₂) : C₁ = C₂ := by
  rw [isVectorAnalysisOp_iff] at h₁ h₂
  ext x i
  rw [h₁ x i, h₂ x i]

/-- Uniqueness of the vector frame operator. -/
theorem IsVectorFrameOp.unique {φ : I → H} {S₁ S₂ : H →L[𝕜] H}
    (h₁ : IsVectorFrameOp 𝕜 φ S₁) (h₂ : IsVectorFrameOp 𝕜 φ S₂) : S₁ = S₂ := by
  rw [isVectorFrameOp_iff] at h₁ h₂
  ext1 x
  exact (h₁ x).unique (h₂ x)

/-- For a `B`-Bessel family `φ`, `hv.analysisCLM` is its analysis operator. -/
theorem isVectorAnalysisOp_analysisCLM {φ : I → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily 𝕜 φ B) :
    IsVectorAnalysisOp 𝕜 φ hv.analysisCLM :=
  isVectorAnalysisOp_iff.mpr hv.analysisCLM_apply

/-- Every bounded vector analysis operator `C` for `φ` witnesses that `φ` is `‖C‖ ^ 2`-Bessel. -/
theorem isBesselFamily_of_isVectorAnalysisOp {φ : I → H} {C : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2}
    (hC : IsVectorAnalysisOp 𝕜 φ C) :
    InnerProductSpace.IsBesselFamily 𝕜 φ (‖C‖ ^ 2) := by
  rw [isVectorAnalysisOp_iff] at hC
  refine InnerProductSpace.isBesselFamily_iff.mpr ⟨sq_nonneg _, fun x ↦ ?_⟩
  have hmem : Memℓp (fun i ↦ ⟪φ i, x⟫_𝕜) 2 := by
    have hfun : (fun i ↦ ⟪φ i, x⟫_𝕜) = (C x : I → 𝕜) := funext fun i ↦ (hC x i).symm
    rw [hfun]
    exact lp.memℓp (C x)
  have hsum : Summable (fun i ↦ ‖⟪φ i, x⟫_𝕜‖ ^ 2) :=
    InnerProductSpace.memℓp_two_iff_summable_norm_sq.mp hmem
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hnorm_sq : ‖C x‖ ^ 2 = ∑' i, ‖⟪φ i, x⟫_𝕜‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (C x)
    rw [h2] at hn
    simp only [Real.rpow_two] at hn
    rw [hn]
    exact tsum_congr fun i ↦ by rw [hC x i]
  have hle : ∑' i, ‖⟪φ i, x⟫_𝕜‖ ^ 2 ≤ ‖C‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← hnorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm x) 2
  exact ⟨hsum, hle⟩

/-- If `C` is the vector analysis operator of `φ` and `hv` is any Bessel witness for `φ`, then
`C = hv.analysisCLM`. -/
theorem IsVectorAnalysisOp.eq_analysisCLM {φ : I → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily 𝕜 φ B) {C : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2}
    (hC : IsVectorAnalysisOp 𝕜 φ C) : C = hv.analysisCLM :=
  hC.unique (isVectorAnalysisOp_analysisCLM hv)

section CompleteBridges

variable [CompleteSpace H]

/-- For a `B`-Bessel family `φ`, `hv.synthesisCLM` is its synthesis operator. -/
theorem isVectorSynthesisOp_synthesisCLM {φ : I → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily 𝕜 φ B) :
    IsVectorSynthesisOp 𝕜 φ hv.synthesisCLM :=
  isVectorSynthesisOp_iff.mpr hv.hasSum_synthesisCLM

/-- For a `B`-Bessel family `φ`, `hv.frameCLM` is its frame operator. -/
theorem isVectorFrameOp_frameCLM {φ : I → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily 𝕜 φ B) :
    IsVectorFrameOp 𝕜 φ hv.frameCLM :=
  isVectorFrameOp_iff.mpr fun x ↦ by
    simpa only [InnerProductSpace.IsBesselFamily.frameCLM_apply,
      InnerProductSpace.IsBesselFamily.analysisCLM_apply] using
      hv.hasSum_synthesisCLM (hv.analysisCLM x)

/-- If `D` is a bounded vector synthesis operator for `φ`, then `D.adjoint` is a bounded vector
analysis operator for `φ`. -/
theorem isVectorAnalysisOp_adjoint_of_isVectorSynthesisOp {φ : I → H}
    {D : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H} (hD : IsVectorSynthesisOp 𝕜 φ D) :
    IsVectorAnalysisOp 𝕜 φ D.adjoint := by
  classical
  rw [isVectorSynthesisOp_iff] at hD
  rw [isVectorAnalysisOp_iff]
  intro x i
  have hsingle : D (lp.single 2 i (1 : 𝕜)) = φ i := by
    have hs : HasSum (fun j : I ↦ (lp.single 2 i (1 : 𝕜) : I → 𝕜) j • φ j)
        (D (lp.single 2 i (1 : 𝕜))) := hD (lp.single 2 i (1 : 𝕜))
    have hfun : (fun j : I ↦ (lp.single 2 i (1 : 𝕜) : I → 𝕜) j • φ j) =
        fun j : I ↦ if j = i then φ i else 0 := by
      funext j
      simp only [lp.single_apply, Pi.single_apply]
      split_ifs with hji
      · subst hji; simp
      · simp
    rw [hfun] at hs
    exact hs.unique (hasSum_ite_eq i (φ i))
  have hinner : ⟪lp.single (E := fun _ : I ↦ 𝕜) 2 i (1 : 𝕜), D.adjoint x⟫_𝕜 =
      (D.adjoint x : I → 𝕜) i := by
    rw [lp.inner_single_left]
    simp
  rw [← hinner, D.adjoint_inner_right, hsingle]

/-- Every bounded vector synthesis operator `D` for `φ` witnesses that `φ` is `‖D‖ ^ 2`-Bessel. -/
theorem isBesselFamily_of_isVectorSynthesisOp {φ : I → H}
    {D : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H} (hD : IsVectorSynthesisOp 𝕜 φ D) :
    InnerProductSpace.IsBesselFamily 𝕜 φ (‖D‖ ^ 2) := by
  have hb := isBesselFamily_of_isVectorAnalysisOp
    (isVectorAnalysisOp_adjoint_of_isVectorSynthesisOp hD)
  simpa only [LinearIsometryEquiv.norm_map] using hb

/-- If `D` is the vector synthesis operator of `φ` and `hv` is any Bessel witness for `φ`, then
`D = hv.synthesisCLM`. -/
theorem IsVectorSynthesisOp.eq_synthesisCLM {φ : I → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily 𝕜 φ B) {D : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H}
    (hD : IsVectorSynthesisOp 𝕜 φ D) : D = hv.synthesisCLM :=
  hD.unique (isVectorSynthesisOp_synthesisCLM hv)

/-- If `C` is a bounded vector analysis operator for `φ`, then `C.adjoint` is a bounded vector
synthesis operator for `φ`. -/
theorem isVectorSynthesisOp_adjoint_of_isVectorAnalysisOp {φ : I → H}
    {C : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2} (hC : IsVectorAnalysisOp 𝕜 φ C) :
    IsVectorSynthesisOp 𝕜 φ C.adjoint := by
  have hv := isBesselFamily_of_isVectorAnalysisOp hC
  have hC_eq : C = hv.analysisCLM := hC.eq_analysisCLM hv
  rw [hC_eq, ← InnerProductSpace.IsBesselFamily.synthesisCLM_def]
  exact isVectorSynthesisOp_synthesisCLM hv

/-- For a synthesis operator `D` and analysis operator `C` of `φ`, `D.adjoint = C`. -/
theorem IsVectorSynthesisOp.adjoint_eq_of_isVectorAnalysisOp {φ : I → H}
    {D : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H} {C : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2}
    (hD : IsVectorSynthesisOp 𝕜 φ D) (hC : IsVectorAnalysisOp 𝕜 φ C) : D.adjoint = C :=
  (isVectorAnalysisOp_adjoint_of_isVectorSynthesisOp hD).unique hC

/-- For an analysis operator `C` and synthesis operator `D` of `φ`, `C.adjoint = D`. -/
theorem IsVectorAnalysisOp.adjoint_eq_of_isVectorSynthesisOp {φ : I → H}
    {C : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2} {D : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H}
    (hC : IsVectorAnalysisOp 𝕜 φ C) (hD : IsVectorSynthesisOp 𝕜 φ D) : C.adjoint = D :=
  (isVectorSynthesisOp_adjoint_of_isVectorAnalysisOp hC).unique hD

/-- `φ` is a `B`-Bessel sequence iff `0 ≤ B` and its synthesis operator `D` is well-defined on
`ℓ²(I)` and satisfies `‖D‖ ≤ √B`. -/
theorem isBesselFamily_iff_exists_isVectorSynthesisOp_norm_le {φ : I → H} {B : ℝ} :
    InnerProductSpace.IsBesselFamily 𝕜 φ B ↔
      0 ≤ B ∧ ∃ D : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H,
        IsVectorSynthesisOp 𝕜 φ D ∧ ‖D‖ ≤ √B := by
  refine ⟨fun hv ↦ ⟨hv.nonneg, hv.synthesisCLM, isVectorSynthesisOp_synthesisCLM hv,
    hv.norm_synthesisCLM_le⟩, fun ⟨hB, D, hD, hnorm⟩ ↦ ?_⟩
  have hD_bessel := isBesselFamily_of_isVectorSynthesisOp hD
  have hsq : ‖D‖ ^ 2 ≤ B := by
    calc ‖D‖ ^ 2 ≤ (√B) ^ 2 := pow_le_pow_left₀ (norm_nonneg D) hnorm 2
      _ = B := Real.sq_sqrt hB
  exact hD_bessel.mono hsq

/-- The frame operator of a Hilbert frame is self-adjoint, positive, and invertible, and agrees
with `IsVectorFrameOp`. -/
theorem isVectorFrameOp_properties_of_frame {φ : I → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 φ A B) :
    IsVectorFrameOp 𝕜 φ hf.isBesselFamily.frameCLM ∧
      IsSelfAdjoint hf.isBesselFamily.frameCLM ∧
      ContinuousLinearMap.IsPositive hf.isBesselFamily.frameCLM ∧
      IsUnit hf.isBesselFamily.frameCLM := by
  refine ⟨isVectorFrameOp_frameCLM hf.isBesselFamily, hf.isBesselFamily.isSelfAdjoint_frameCLM,
    hf.isBesselFamily.isPositive_frameCLM, ?_⟩
  rw [← hf.coe_frameEquiv]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr hf.frameEquiv.bijective

/-- Unconditional frame reconstruction formulas with the canonical dual family
`hf.dualFamily`. -/
theorem frame_reconstruction_hasSum {φ : I → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 φ A B) (f : H) :
    HasSum (fun i ↦ ⟪hf.dualFamily i, f⟫_𝕜 • φ i) f ∧
      HasSum (fun i ↦ ⟪φ i, f⟫_𝕜 • hf.dualFamily i) f :=
  ⟨hf.hasSum_dualFamily_inner f, hf.hasSum_inner_dualFamily f⟩

/-- A Bessel family `φ` with `0 < A` is an `A`-tight frame if and only if its frame operator
equals `A • 1`. -/
theorem isTightFrame_iff_frameCLM_eq_smul_id_of_pos {φ : I → H} {A B : ℝ} (hA : 0 < A)
    (hb : InnerProductSpace.IsBesselFamily 𝕜 φ B) :
    InnerProductSpace.IsTightFrame 𝕜 φ A ↔
      hb.frameCLM = (A : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  refine ⟨fun ht ↦ ?_, fun heq ↦ ?_⟩
  · have hEq := ht.frameCLM_eq_smul_id
    have hS : (InnerProductSpace.isTightFrame_iff.mp ht).isBesselFamily.frameCLM = hb.frameCLM :=
      (isVectorFrameOp_frameCLM
        (InnerProductSpace.isTightFrame_iff.mp ht).isBesselFamily).unique
        (isVectorFrameOp_frameCLM hb)
    rwa [← hS]
  · refine InnerProductSpace.isTightFrame_iff.mpr
      (InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA, le_rfl, fun x ↦ ?_⟩)
    have hsum : Summable (fun i ↦ ‖⟪φ i, x⟫_𝕜‖ ^ 2) := hb.summable x
    have htsum : (∑' i, ‖⟪φ i, x⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2 := by
      rw [← hb.re_inner_frameCLM_self x, heq]
      simp [inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.conj_ofReal]
    exact ⟨hsum, htsum.symm.le, htsum.le⟩

/-- On a nontrivial Hilbert space, a frame `φ` is `A`-tight if and only if its frame operator
equals `A • 1`. -/
theorem isTightFrame_iff_frameCLM_eq_smul_id [Nontrivial H] {φ : I → H} {A₀ B₀ : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 φ A₀ B₀) (A : ℝ) :
    InnerProductSpace.IsTightFrame 𝕜 φ A ↔
      hf.isBesselFamily.frameCLM = (A : 𝕜) • ContinuousLinearMap.id 𝕜 H := by
  refine ⟨fun ht ↦ (isTightFrame_iff_frameCLM_eq_smul_id_of_pos
      (InnerProductSpace.isHilbertFrame_iff.mp (InnerProductSpace.isTightFrame_iff.mp ht)).1
      hf.isBesselFamily).mp ht, fun heq ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hlow := (InnerProductSpace.isHilbertFrame_iff.mp hf).2.2 x |>.2.1
  have hA0 := (InnerProductSpace.isHilbertFrame_iff.mp hf).1
  have htsum : (∑' i, ‖⟪φ i, x⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2 := by
    rw [← hf.isBesselFamily.re_inner_frameCLM_self x, heq]
    simp [inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.conj_ofReal]
  have hA_pos : 0 < A := by
    have hle : A₀ * ‖x‖ ^ 2 ≤ A * ‖x‖ ^ 2 := by linarith
    have hlt : 0 < A * ‖x‖ ^ 2 := lt_of_lt_of_le (mul_pos hA0 hx_pos) hle
    exact pos_of_mul_pos_left hlt hx_pos.le
  exact (isTightFrame_iff_frameCLM_eq_smul_id_of_pos hA_pos hf.isBesselFamily).mpr heq

/-- For an `A`-tight frame `φ`, reconstruction simplifies to
`f = A⁻¹ • ∑' i, ⟪φ i, f⟫_𝕜 • φ i`. -/
theorem IsTightFrame.reconstruction_hasSum {φ : I → H} {A : ℝ}
    (ht : InnerProductSpace.IsTightFrame 𝕜 φ A) (f : H) :
    HasSum (fun i ↦ ((A⁻¹ : 𝕜) * ⟪φ i, f⟫_𝕜) • φ i) f := by
  have hA : (A : 𝕜) ≠ 0 := by
    exact_mod_cast (InnerProductSpace.isHilbertFrame_iff.mp
      (InnerProductSpace.isTightFrame_iff.mp ht)).1.ne'
  have hf := InnerProductSpace.isTightFrame_iff.mp ht
  have hsum : HasSum (fun i ↦ ⟪φ i, f⟫_𝕜 • φ i) ((A : 𝕜) • f) := by
    have h := isVectorFrameOp_iff.mp (isVectorFrameOp_frameCLM hf.isBesselFamily) f
    rwa [ht.frameCLM_eq_smul_id, smul_apply, id_apply] at h
  have hscaled := hsum.const_smul (A⁻¹ : 𝕜)
  simpa only [smul_smul, inv_mul_cancel₀ hA, one_smul] using hscaled

end CompleteBridges

end VectorOperatorBridges

/-! ### Characterizations of Bessel Sequences, Frames, and Riesz Bases -/

section Characterizations

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Bessel Sequence Characterization**: `φ : I → H` is a Bessel sequence if and only if its
synthesis operator is well-defined on `ℓ²(I)` and bounded, if and only if its analysis operator
is well-defined on `H` and bounded. -/
theorem bessel_char_tfae (φ : I → H) :
    List.TFAE
      [∃ B : ℝ, InnerProductSpace.IsBesselFamily 𝕜 φ B,
       ∃ D : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H, IsVectorSynthesisOp 𝕜 φ D,
       ∃ C : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2, IsVectorAnalysisOp 𝕜 φ C] := by
  tfae_have 1 → 2 := fun ⟨_, hv⟩ ↦ ⟨hv.synthesisCLM, isVectorSynthesisOp_synthesisCLM hv⟩
  tfae_have 2 → 3 := fun ⟨D, hD⟩ ↦ ⟨D.adjoint, isVectorAnalysisOp_adjoint_of_isVectorSynthesisOp hD⟩
  tfae_have 3 → 1 := fun ⟨C, hC⟩ ↦ ⟨‖C‖ ^ 2, isBesselFamily_of_isVectorAnalysisOp hC⟩
  tfae_finish

/-- Equivalence between being a Bessel sequence and admitting a bounded synthesis operator. -/
theorem exists_isBesselFamily_iff_exists_isVectorSynthesisOp (φ : I → H) :
    (∃ B : ℝ, InnerProductSpace.IsBesselFamily 𝕜 φ B) ↔
      ∃ D : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H, IsVectorSynthesisOp 𝕜 φ D :=
  (bessel_char_tfae φ).out 1 2

/-- Equivalence between being a Bessel sequence and admitting a bounded analysis operator. -/
theorem exists_isBesselFamily_iff_exists_isVectorAnalysisOp (φ : I → H) :
    (∃ B : ℝ, InnerProductSpace.IsBesselFamily 𝕜 φ B) ↔
      ∃ C : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2, IsVectorAnalysisOp 𝕜 φ C :=
  (bessel_char_tfae φ).out 1 3

/-- **Frame Characterization**: `φ : I → H` is a frame for `H` if and only if its synthesis
operator `D_φ : ℓ²(I) →L[𝕜] H` is well-defined, bounded, and surjective, if and only if its
analysis operator `C_φ : H →L[𝕜] ℓ²(I)` is well-defined, bounded, injective, and has closed
range. -/
theorem frame_char_tfae (φ : I → H) :
    List.TFAE
      [∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 φ A B,
       ∃ D : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H,
         IsVectorSynthesisOp 𝕜 φ D ∧ Function.Surjective D,
       ∃ C : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2,
         IsVectorAnalysisOp 𝕜 φ C ∧ Function.Injective C ∧ IsClosed (Set.range C)] := by
  tfae_have 1 → 2 := fun ⟨A, B, hf⟩ ↦ by
    refine ⟨hf.isBesselFamily.synthesisCLM, isVectorSynthesisOp_synthesisCLM hf.isBesselFamily, ?_⟩
    exact hf.isBesselFamily.exists_isHilbertFrame_iff_surjective_synthesisCLM.mp ⟨A, B, hf⟩
  tfae_have 2 → 1 := fun ⟨D, hD, hsurj⟩ ↦ by
    have hv := isBesselFamily_of_isVectorSynthesisOp hD
    rw [hD.eq_synthesisCLM hv] at hsurj
    exact hv.exists_isHilbertFrame_iff_surjective_synthesisCLM.mpr hsurj
  tfae_have 2 → 3 := fun ⟨D, hD, hsurj⟩ ↦ by
    refine ⟨D.adjoint, isVectorAnalysisOp_adjoint_of_isVectorSynthesisOp hD, ?_, ?_⟩
    · change Function.Injective (D.adjoint : H →ₗ[𝕜] lp (fun _ : I ↦ 𝕜) 2)
      rw [← LinearMap.ker_eq_bot, ← D.orthogonal_range, LinearMap.range_eq_top.mpr hsurj,
        Submodule.top_orthogonal_eq_bot]
    · have hcl : IsClosed (LinearMap.range (D : lp (fun _ : I ↦ 𝕜) 2 →ₗ[𝕜] H) : Set H) := by
        rw [LinearMap.range_eq_top.mpr hsurj]
        exact isClosed_univ
      simpa only [LinearMap.coe_range, coe_coe] using
        D.isClosed_range_adjoint_of_isClosed_range hcl
  tfae_have 3 → 2 := fun ⟨C, hC, hinj, hcl⟩ ↦ by
    refine ⟨C.adjoint, isVectorSynthesisOp_adjoint_of_isVectorAnalysisOp hC, ?_⟩
    have hcl' : IsClosed (LinearMap.range (C : H →ₗ[𝕜] lp (fun _ : I ↦ 𝕜) 2) :
        Set (lp (fun _ : I ↦ 𝕜) 2)) := by
      simpa only [LinearMap.coe_range, coe_coe] using hcl
    change Function.Surjective (C.adjoint : lp (fun _ : I ↦ 𝕜) 2 →ₗ[𝕜] H)
    rw [← LinearMap.range_eq_top,
      C.range_adjoint_eq_orthogonal_ker_of_isClosed_range hcl',
      LinearMap.ker_eq_bot.mpr hinj, Submodule.bot_orthogonal_eq_top]
  tfae_finish

/-- Equivalence between `φ` being a frame and `D_φ` being bounded and surjective. -/
theorem exists_isHilbertFrame_iff_exists_surjective_synthesisOp (φ : I → H) :
    (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 φ A B) ↔
      ∃ D : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H,
        IsVectorSynthesisOp 𝕜 φ D ∧ Function.Surjective D :=
  (frame_char_tfae φ).out 1 2

/-- Equivalence between `φ` being a frame and `C_φ` being bounded, injective, with closed range. -/
theorem exists_isHilbertFrame_iff_exists_injective_closedRange_analysisOp (φ : I → H) :
    (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 φ A B) ↔
      ∃ C : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2,
        IsVectorAnalysisOp 𝕜 φ C ∧ Function.Injective C ∧ IsClosed (Set.range C) :=
  (frame_char_tfae φ).out 1 3

/-- **Riesz Basis Operator Characterization**: `φ : I → H` is a Riesz basis if and only if its
synthesis operator `D_φ : ℓ²(I) →L[𝕜] H` is well-defined, bounded, and bijective, if and only if
its analysis operator `C_φ : H →L[𝕜] ℓ²(I)` is well-defined, bounded, and bijective. -/
theorem rieszBasis_char_tfae (φ : I → H) :
    List.TFAE
      [∃ A B : ℝ, InnerProductSpace.IsRieszBasis 𝕜 φ A B,
       ∃ D : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H,
         IsVectorSynthesisOp 𝕜 φ D ∧ Function.Bijective D,
       ∃ C : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2,
         IsVectorAnalysisOp 𝕜 φ C ∧ Function.Bijective C] := by
  tfae_have 1 → 2 := fun ⟨A, B, hb⟩ ↦ by
    have hf := hb.isHilbertFrame
    refine ⟨hf.isBesselFamily.synthesisCLM, isVectorSynthesisOp_synthesisCLM hf.isBesselFamily,
      ?_, ?_⟩
    · exact hf.injective_synthesisCLM_of_isMinimalFamily
        ((InnerProductSpace.isRieszBasis_iff_isHilbertFrame_and_isMinimalFamily.mp hb).2)
    · exact hf.isBesselFamily.exists_isHilbertFrame_iff_surjective_synthesisCLM.mp ⟨A, B, hf⟩
  tfae_have 2 → 1 := fun ⟨D, hD, hbij⟩ ↦ by
    obtain ⟨A, B, hf⟩ := (exists_isHilbertFrame_iff_exists_surjective_synthesisOp φ).mpr
      ⟨D, hD, hbij.2⟩
    have hD_eq := hD.eq_synthesisCLM hf.isBesselFamily
    rw [hD_eq] at hbij
    exact ⟨A, B, hf.isRieszBasis_of_injective_synthesisCLM hbij.1⟩
  tfae_have 2 → 3 := fun ⟨D, hD, hbij⟩ ↦ by
    let e := boundedInverseEquiv D hbij
    refine ⟨D.adjoint, isVectorAnalysisOp_adjoint_of_isVectorSynthesisOp hD, ?_⟩
    have he : (e : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H) = D := rfl
    rw [← he]
    exact e.adjoint_bijective
  tfae_have 3 → 2 := fun ⟨C, hC, hbij⟩ ↦ by
    let e := boundedInverseEquiv C hbij
    refine ⟨C.adjoint, isVectorSynthesisOp_adjoint_of_isVectorAnalysisOp hC, ?_⟩
    have he : (e : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2) = C := rfl
    rw [← he]
    exact e.adjoint_bijective
  tfae_finish

/-- Equivalence between `φ` being a Riesz basis and `D_φ` being bounded and bijective. -/
theorem exists_isRieszBasis_iff_exists_bijective_synthesisOp (φ : I → H) :
    (∃ A B : ℝ, InnerProductSpace.IsRieszBasis 𝕜 φ A B) ↔
      ∃ D : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H,
        IsVectorSynthesisOp 𝕜 φ D ∧ Function.Bijective D :=
  (rieszBasis_char_tfae φ).out 1 2

/-- Equivalence between `φ` being a Riesz basis and `C_φ` being bounded and bijective. -/
theorem exists_isRieszBasis_iff_exists_bijective_analysisOp (φ : I → H) :
    (∃ A B : ℝ, InnerProductSpace.IsRieszBasis 𝕜 φ A B) ↔
      ∃ C : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2,
        IsVectorAnalysisOp 𝕜 φ C ∧ Function.Bijective C :=
  (rieszBasis_char_tfae φ).out 1 3


end Characterizations

end Papers.arxiv_2303_01202
