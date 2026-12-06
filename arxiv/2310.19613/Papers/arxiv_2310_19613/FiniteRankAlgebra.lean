module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P G Romeo, A Anju, "Normal categories of
   normed algebra of finite rank bounded operators", arXiv:2310.19613,
   https://arxiv.org/abs/2310.19613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.FiniteRank
public import PaperLib.GroupTheory.Semigroup.LeftIdealCategory
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Normed Involution Algebra and Regular Semigroup of Finite-Rank Bounded Operators

This module formalizes the operator-theoretic foundations from Section 3 of Romeo and Anju
(`arXiv:2310.19613`):

1. **Finite-rank bounded operator algebra $\mathcal{S}$** (`FiniteRankOp`): bounded finite-rank
   operators on a Hilbert space $H$ over $\mathbf{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`RCLike 𝕜`),
   equipped with diagrammatic composition $(T_1 T_2)(x) = T_2(T_1(x))$, operator norm,
   Hilbert-space adjoint involution $T \mapsto T^*$, and von Neumann regularity
   (`instIsRegularSemigroupFiniteRankOp`), together with the canonical isometric embedding into
   `H →L[𝕜] H` onto `ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 H`.
2. **Orthogonal projections $P_M$** (`projOp`): orthogonal projections onto finite-dimensional
   subspaces $M \le H$ built on `Submodule.starProjection`, with norm, kernel, range, and ideal
   membership characterizations.
3. **Principal ideal order and projection representation** (`leftPrincipalIdeal_subset_iff`,
   `rightPrincipalIdeal_subset_iff`, `isSelfAdjoint_iff_ker_eq_orthogonal_range`,
   `exists_projOp_greenL`, `exists_projOp_greenR`): Lemma 3.1 of the paper and the identification
   of principal left and right ideals with orthogonal projections onto finite-dimensional subspaces.

## Main declarations

- `Papers.arxiv_2310_19613.FiniteRankOp`
- `Papers.arxiv_2310_19613.instNonUnitalNormedRingFiniteRankOp`
- `Papers.arxiv_2310_19613.instNormedSpaceFiniteRankOp`
- `Papers.arxiv_2310_19613.instStarRingFiniteRankOp`
- `Papers.arxiv_2310_19613.instIsRegularSemigroupFiniteRankOp`
- `Papers.arxiv_2310_19613.projOp`
- `Papers.arxiv_2310_19613.leftPrincipalIdeal_subset_iff`
- `Papers.arxiv_2310_19613.rightPrincipalIdeal_subset_iff`
- `Papers.arxiv_2310_19613.isSelfAdjoint_iff_ker_eq_orthogonal_range`
- `Papers.arxiv_2310_19613.exists_projOp_greenL`
- `Papers.arxiv_2310_19613.exists_projOp_greenR`

## Source correspondence

- `main.tex` (Section 3, lines 130–160):
  - Regular semigroup $\mathcal{S}$ under $(T_1 T_2)(x) = T_2(T_1(x))$: `FiniteRankOp`,
    `instIsRegularSemigroupFiniteRankOp`
  - Lemma 3.1 (lines 139–145): `leftPrincipalIdeal_subset_iff`, `rightPrincipalIdeal_subset_iff`,
    `leftPrincipalIdeal_eq_iff`, `rightPrincipalIdeal_eq_iff`
  - Involution and projection identification (lines 150–159): `instStarRingFiniteRankOp`,
    `isSelfAdjoint_iff_ker_eq_orthogonal_range`, `projOp`, `exists_projOp_greenL`,
    `exists_projOp_greenR`, `mem_leftPrincipalIdeal_projOp_iff`,
    `mem_rightPrincipalIdeal_projOp_iff`, `mem_sandwich_projOp_iff`
-/

public section

namespace Papers.arxiv_2310_19613

open Semigroup

section FiniteRankOpDef

variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The normed algebra and regular semigroup $\mathcal{S}$ of bounded finite-rank operators on a
Hilbert space $H$ over $\mathbf{K} \in \{\mathbb{R}, \mathbb{C}\}$, equipped with diagrammatic
multiplication $(T_1 T_2)(x) = T_2(T_1(x))$. -/
@[ext]
structure FiniteRankOp where
  /-- Underlying continuous linear operator on $H$. -/
  toOp : H →L[𝕜] H
  /-- Proof that `toOp` has finite-dimensional range. -/
  hasFiniteRange' : (toOp : H →ₗ[𝕜] H).HasFiniteRange

attribute [nolint defsWithUnderscore] FiniteRankOp.toOp

end FiniteRankOpDef

section BasicAlgebra

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every `T : FiniteRankOp 𝕜 H` has finite-dimensional range. -/
theorem FiniteRankOp.hasFiniteRange (T : FiniteRankOp 𝕜 H) :
    (T.toOp : H →ₗ[𝕜] H).HasFiniteRange :=
  T.hasFiniteRange'

/-- Membership of `T.toOp` in `ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 H`. -/
theorem FiniteRankOp.toOp_mem_ideal (T : FiniteRankOp 𝕜 H) :
    T.toOp ∈ ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 H :=
  ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff.mpr T.hasFiniteRange

/-- Construct a `FiniteRankOp 𝕜 H` from an element of `ContinuousLinearMap.finiteRankTwoSidedIdeal`.
-/
@[nolint defsWithUnderscore]
def FiniteRankOp.ofIdeal (T : ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 H) :
    FiniteRankOp 𝕜 H where
  toOp := T.1
  hasFiniteRange' := ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff.mp T.2

/-- The range subspace $R(T) \le H$ of a finite-rank bounded operator. -/
@[expose, nolint defsWithUnderscore]
def FiniteRankOp.range (T : FiniteRankOp 𝕜 H) : Submodule 𝕜 H :=
  LinearMap.range (T.toOp : H →ₗ[𝕜] H)

/-- The range of `T : FiniteRankOp 𝕜 H` is finite-dimensional over `𝕜`. -/
instance FiniteRankOp.instFiniteDimensionalRange (T : FiniteRankOp 𝕜 H) :
    FiniteDimensional 𝕜 T.range :=
  Module.Finite.iff_fg.mpr T.hasFiniteRange

/-- The kernel (zero space) $Z(T) \le H$ of a finite-rank bounded operator. -/
@[expose, nolint defsWithUnderscore]
def FiniteRankOp.ker (T : FiniteRankOp 𝕜 H) : Submodule 𝕜 H :=
  LinearMap.ker (T.toOp : H →ₗ[𝕜] H)

@[simp, grind =]
theorem FiniteRankOp.mem_range_iff {T : FiniteRankOp 𝕜 H} {y : H} :
    y ∈ T.range ↔ ∃ x : H, T.toOp x = y :=
  Iff.rfl

@[simp, grind =]
theorem FiniteRankOp.mem_ker_iff {T : FiniteRankOp 𝕜 H} {x : H} :
    x ∈ T.ker ↔ T.toOp x = 0 :=
  Iff.rfl

@[nolint defsWithUnderscore]
instance instZeroFiniteRankOp : Zero (FiniteRankOp 𝕜 H) where
  zero := ⟨0, by simp [ContinuousLinearMap.toLinearMap_zero]⟩

@[nolint defsWithUnderscore]
instance instAddFiniteRankOp : Add (FiniteRankOp 𝕜 H) where
  add A B := ⟨A.toOp + B.toOp, by
    simpa [ContinuousLinearMap.toLinearMap_add] using A.hasFiniteRange.add B.hasFiniteRange⟩

@[nolint defsWithUnderscore]
instance instNegFiniteRankOp : Neg (FiniteRankOp 𝕜 H) where
  neg A := ⟨-A.toOp, by
    simpa [ContinuousLinearMap.toLinearMap_neg] using A.hasFiniteRange.neg⟩

@[nolint defsWithUnderscore]
instance instSubFiniteRankOp : Sub (FiniteRankOp 𝕜 H) where
  sub A B := ⟨A.toOp - B.toOp, by
    simpa [ContinuousLinearMap.toLinearMap_sub] using A.hasFiniteRange.sub B.hasFiniteRange⟩

/-- Diagrammatic multiplication $(T_1 T_2)(x) = T_2(T_1(x))$ on `FiniteRankOp 𝕜 H`. -/
@[nolint defsWithUnderscore]
instance instMulFiniteRankOp : Mul (FiniteRankOp 𝕜 H) where
  mul A B := ⟨B.toOp.comp A.toOp, by
    simpa [ContinuousLinearMap.toLinearMap_comp] using B.hasFiniteRange.comp_right _⟩

@[nolint defsWithUnderscore]
instance instSMulFiniteRankOp : SMul 𝕜 (FiniteRankOp 𝕜 H) where
  smul c A := ⟨c • A.toOp, by
    simpa [ContinuousLinearMap.toLinearMap_smul] using A.hasFiniteRange.smul c⟩

@[nolint defsWithUnderscore]
noncomputable instance instNormFiniteRankOp : Norm (FiniteRankOp 𝕜 H) where
  norm A := ‖A.toOp‖

@[simp, grind =] theorem FiniteRankOp.toOp_zero : (0 : FiniteRankOp 𝕜 H).toOp = 0 := rfl
@[simp, grind =] theorem FiniteRankOp.toOp_add (A B : FiniteRankOp 𝕜 H) :
    (A + B).toOp = A.toOp + B.toOp := rfl
@[simp, grind =] theorem FiniteRankOp.toOp_neg (A : FiniteRankOp 𝕜 H) :
    (-A).toOp = -A.toOp := rfl
@[simp, grind =] theorem FiniteRankOp.toOp_sub (A B : FiniteRankOp 𝕜 H) :
    (A - B).toOp = A.toOp - B.toOp := rfl
@[simp, grind =] theorem FiniteRankOp.toOp_mul (A B : FiniteRankOp 𝕜 H) :
    (A * B).toOp = B.toOp.comp A.toOp := rfl
@[simp, grind =] theorem FiniteRankOp.toOp_smul (c : 𝕜) (A : FiniteRankOp 𝕜 H) :
    (c • A).toOp = c • A.toOp := rfl
@[simp, grind =] theorem FiniteRankOp.norm_def (A : FiniteRankOp 𝕜 H) :
    ‖A‖ = ‖A.toOp‖ := rfl

@[simp, grind =]
theorem FiniteRankOp.mul_apply (A B : FiniteRankOp 𝕜 H) (x : H) :
    (A * B).toOp x = B.toOp (A.toOp x) := rfl

@[nolint defsWithUnderscore]
instance instNonUnitalRingFiniteRankOp : NonUnitalRing (FiniteRankOp 𝕜 H) where
  add_assoc a b c := FiniteRankOp.ext (add_assoc a.toOp b.toOp c.toOp)
  zero_add a := FiniteRankOp.ext (zero_add a.toOp)
  add_zero a := FiniteRankOp.ext (add_zero a.toOp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := FiniteRankOp.ext (neg_add_cancel a.toOp)
  sub_eq_add_neg a b := FiniteRankOp.ext (sub_eq_add_neg a.toOp b.toOp)
  add_comm a b := FiniteRankOp.ext (add_comm a.toOp b.toOp)
  left_distrib a b c := FiniteRankOp.ext (ContinuousLinearMap.add_comp b.toOp c.toOp a.toOp)
  right_distrib a b c := FiniteRankOp.ext (ContinuousLinearMap.comp_add c.toOp a.toOp b.toOp)
  zero_mul a := FiniteRankOp.ext (ContinuousLinearMap.comp_zero a.toOp)
  mul_zero a := FiniteRankOp.ext (ContinuousLinearMap.zero_comp a.toOp)
  mul_assoc a b c := FiniteRankOp.ext (ContinuousLinearMap.comp_assoc c.toOp b.toOp a.toOp)

@[nolint defsWithUnderscore]
noncomputable instance instNormedAddCommGroupFiniteRankOp :
    NormedAddCommGroup (FiniteRankOp 𝕜 H) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun A ↦ ‖A.toOp‖
      map_zero' := norm_zero
      add_le' := fun A B ↦ norm_add_le A.toOp B.toOp
      neg' := fun A ↦ norm_neg A.toOp
      eq_zero_of_map_eq_zero' := fun _ h ↦ FiniteRankOp.ext (norm_eq_zero.mp h) }

@[nolint defsWithUnderscore]
noncomputable instance instNonUnitalNormedRingFiniteRankOp :
    NonUnitalNormedRing (FiniteRankOp 𝕜 H) where
  dist_eq _ _ := rfl
  norm_mul_le a b := by
    change ‖b.toOp.comp a.toOp‖ ≤ ‖a.toOp‖ * ‖b.toOp‖
    rw [mul_comm]
    exact ContinuousLinearMap.opNorm_comp_le b.toOp a.toOp

@[nolint defsWithUnderscore]
noncomputable instance instNormedSpaceFiniteRankOp : NormedSpace 𝕜 (FiniteRankOp 𝕜 H) where
  one_smul a := FiniteRankOp.ext (one_smul 𝕜 a.toOp)
  mul_smul c₁ c₂ a := FiniteRankOp.ext (mul_smul c₁ c₂ a.toOp)
  smul_zero c := FiniteRankOp.ext (smul_zero c)
  smul_add c a b := FiniteRankOp.ext (smul_add c a.toOp b.toOp)
  add_smul c₁ c₂ a := FiniteRankOp.ext (add_smul c₁ c₂ a.toOp)
  zero_smul a := FiniteRankOp.ext (zero_smul 𝕜 a.toOp)
  norm_smul_le c a := norm_smul_le c a.toOp

/-- Canonical `𝕜`-linear isometric embedding of `FiniteRankOp 𝕜 H` into `H →L[𝕜] H`, whose
range is `ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 H`. -/
@[nolint defsWithUnderscore]
noncomputable def FiniteRankOp.toOpLinearIsometry :
    FiniteRankOp 𝕜 H →ₗᵢ[𝕜] (H →L[𝕜] H) where
  toFun T := T.toOp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem FiniteRankOp.range_toOpLinearIsometry :
    Set.range (FiniteRankOp.toOpLinearIsometry (𝕜 := 𝕜) (H := H)) =
      (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 H : Set (H →L[𝕜] H)) := by
  ext T
  simp only [Set.mem_range, FiniteRankOp.toOpLinearIsometry, LinearIsometry.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, SetLike.mem_coe,
    ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff]
  exact ⟨fun ⟨A, hA⟩ ↦ hA ▸ A.hasFiniteRange, fun hT ↦ ⟨⟨T, hT⟩, rfl⟩⟩

end BasicAlgebra

section AdjointAndProjections

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

theorem hasFiniteRange_adjoint [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : (T : H →ₗ[𝕜] H).HasFiniteRange) :
    ((ContinuousLinearMap.adjoint T : H →L[𝕜] H) : H →ₗ[𝕜] H).HasFiniteRange := by
  obtain ⟨k, v, f, -, -, hsum⟩ :=
    ContinuousLinearMap.exists_eq_sum_smulRight_of_hasFiniteRange hT
  have hadj : ContinuousLinearMap.adjoint T =
      ∑ i : Fin k, ContinuousLinearMap.adjoint ((f i).smulRight (v i)) := by
    rw [hsum, map_sum]
  rw [hadj]
  have hsum_lin :
      ((∑ i : Fin k, ContinuousLinearMap.adjoint ((f i).smulRight (v i)) : H →L[𝕜] H) :
        H →ₗ[𝕜] H) =
      ∑ i : Fin k, ((ContinuousLinearMap.adjoint ((f i).smulRight (v i)) : H →L[𝕜] H) :
        H →ₗ[𝕜] H) := by
    ext x
    simp
  rw [hsum_lin]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact LinearMap.HasFiniteRange.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine LinearMap.HasFiniteRange.add ?_ ih
    have hadj_rank1 : ContinuousLinearMap.adjoint ((f a).smulRight (v a)) =
        (InnerProductSpace.toDual 𝕜 H (v a)).smulRight
          ((InnerProductSpace.toDual 𝕜 H).symm (f a)) := by
      ext y
      apply ext_inner_right 𝕜
      intro x
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp only [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
        inner_smul_left, inner_smul_right, InnerProductSpace.toDual_symm_apply, mul_comm,
        inner_conj_symm]
    rw [hadj_rank1]
    exact ContinuousLinearMap.hasFiniteRange_smulRight _ _

/-- Hilbert-space adjoint involution $T \mapsto T^*$ on `FiniteRankOp 𝕜 H`. -/
@[nolint defsWithUnderscore]
noncomputable instance instStarRingFiniteRankOp [CompleteSpace H] :
    StarRing (FiniteRankOp 𝕜 H) where
  star A := ⟨ContinuousLinearMap.adjoint A.toOp, hasFiniteRange_adjoint A.hasFiniteRange⟩
  star_involutive A := FiniteRankOp.ext (ContinuousLinearMap.adjoint_adjoint A.toOp)
  star_mul A B := FiniteRankOp.ext (ContinuousLinearMap.adjoint_comp B.toOp A.toOp)
  star_add A B := FiniteRankOp.ext (map_add ContinuousLinearMap.adjoint A.toOp B.toOp)

@[simp, grind =]
theorem FiniteRankOp.toOp_star [CompleteSpace H] (A : FiniteRankOp 𝕜 H) :
    (star A).toOp = ContinuousLinearMap.adjoint A.toOp := rfl

@[grind =]
theorem FiniteRankOp.norm_star [CompleteSpace H] (A : FiniteRankOp 𝕜 H) :
    ‖star A‖ = ‖A‖ :=
  ContinuousLinearMap.adjoint.norm_map A.toOp

/-- Orthogonal projection $P_M \in \mathcal{S}$ onto a finite-dimensional subspace $M \le H$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def projOp (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    FiniteRankOp 𝕜 H where
  toOp := M.starProjection
  hasFiniteRange' := by
    rw [LinearMap.hasFiniteRange_iff_range, M.range_starProjection]
    exact Module.Finite.iff_fg.mp inferInstance

@[simp, grind =]
theorem projOp_toOp (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    (projOp M).toOp = M.starProjection := rfl

@[simp, grind =]
theorem projOp_range (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    (projOp M).range = M :=
  M.range_starProjection

@[simp, grind =]
theorem projOp_ker (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    (projOp M).ker = Mᗮ :=
  M.ker_starProjection

@[simp]
theorem projOp_bot : projOp (⊥ : Submodule 𝕜 H) = 0 :=
  FiniteRankOp.ext Submodule.starProjection_bot

@[simp]
theorem isIdempotentElem_projOp (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    IsIdempotentElem (projOp M) := by
  apply FiniteRankOp.ext
  ext x
  exact M.starProjection_eq_self_iff.mpr (M.starProjection_apply_mem x)

@[simp]
theorem star_projOp [CompleteSpace H] (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    star (projOp M) = projOp M := by
  apply FiniteRankOp.ext
  ext y
  apply ext_inner_right 𝕜
  intro x
  rw [projOp_toOp, FiniteRankOp.toOp_star, ContinuousLinearMap.adjoint_inner_left]
  exact (M.starProjection_isSymmetric y x).symm

theorem norm_projOp_le_one (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    ‖projOp M‖ ≤ 1 :=
  M.starProjection_norm_le

theorem norm_projOp_of_ne_bot {M : Submodule 𝕜 H} [FiniteDimensional 𝕜 M] (hM : M ≠ ⊥) :
    ‖projOp M‖ = 1 :=
  M.norm_starProjection hM

theorem norm_projOp_eq_ite (M : Submodule 𝕜 H) [FiniteDimensional 𝕜 M] :
    ‖projOp M‖ = if M = ⊥ then 0 else 1 := by
  split_ifs with hM
  · subst hM
    rw [projOp_bot, norm_zero]
  · exact norm_projOp_of_ne_bot hM

theorem projOp_inj {M N : Submodule 𝕜 H} [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] :
    projOp M = projOp N ↔ M = N :=
  ⟨fun h ↦ Submodule.starProjection_inj.mp (congrArg FiniteRankOp.toOp h),
   fun h ↦ by subst h; rfl⟩

theorem projOp_mul_projOp_of_le {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] (hMN : M ≤ N) :
    projOp M * projOp N = projOp M := by
  apply FiniteRankOp.ext
  ext x
  exact N.starProjection_eq_self_iff.mpr (hMN (M.starProjection_apply_mem x))

theorem projOp_mul_projOp_of_le' [CompleteSpace H] {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] (hMN : M ≤ N) :
    projOp N * projOp M = projOp M := by
  have hstar := congrArg star (projOp_mul_projOp_of_le hMN)
  simpa only [star_mul, star_projOp] using hstar

/-- Left multiplication by `projOp M` fixes `T` iff `Mᗮ ≤ T.ker` (i.e. $M^\perp \subseteq Z(T)$).
-/
theorem projOp_mul_eq_self_iff {M : Submodule 𝕜 H} [FiniteDimensional 𝕜 M]
    (T : FiniteRankOp 𝕜 H) :
    projOp M * T = T ↔ Mᗮ ≤ T.ker := by
  constructor
  · intro h x hx
    have h0 : M.starProjection x = 0 := M.starProjection_apply_eq_zero_iff.mpr hx
    have hev := congrArg (fun A : FiniteRankOp 𝕜 H ↦ A.toOp x) h
    simp only [FiniteRankOp.mul_apply, projOp_toOp, h0, map_zero] at hev
    exact hev.symm
  · intro hker
    apply FiniteRankOp.ext
    ext x
    have horth : x - M.starProjection x ∈ Mᗮ := by
      rw [← Submodule.starProjection_orthogonal_val]
      exact Mᗮ.starProjection_apply_mem x
    have hzero : T.toOp (x - M.starProjection x) = 0 := hker horth
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero.symm

/-- Right multiplication by `projOp N` fixes `T` iff `T.range ≤ N` (i.e. $R(T) \subseteq N$). -/
theorem mul_projOp_eq_self_iff {N : Submodule 𝕜 H} [FiniteDimensional 𝕜 N]
    (T : FiniteRankOp 𝕜 H) :
    T * projOp N = T ↔ T.range ≤ N := by
  constructor
  · rintro h _ ⟨x, rfl⟩
    have hev : N.starProjection (T.toOp x) = T.toOp x :=
      congrArg (fun A : FiniteRankOp 𝕜 H ↦ A.toOp x) h
    have hmem : N.starProjection (T.toOp x) ∈ N := N.starProjection_apply_mem (T.toOp x)
    rwa [hev] at hmem
  · intro hrng
    apply FiniteRankOp.ext
    ext x
    exact N.starProjection_eq_self_iff.mpr (hrng ⟨x, rfl⟩)

/-- Sandwich characterization: $T \in P_M \mathcal{S} P_N \iff M^\perp \subseteq Z(T) \land
R(T) \subseteq N$. -/
theorem mem_sandwich_projOp_iff {M N : Submodule 𝕜 H}
    [FiniteDimensional 𝕜 M] [FiniteDimensional 𝕜 N] (T : FiniteRankOp 𝕜 H) :
    (∃ S₀ : FiniteRankOp 𝕜 H, projOp M * S₀ * projOp N = T) ↔
      Mᗮ ≤ T.ker ∧ T.range ≤ N := by
  rw [exists_idem_mul_mul_idem_iff (isIdempotentElem_projOp M) (isIdempotentElem_projOp N)]
  constructor
  · intro h
    have hL : projOp M * T = T := by
      calc projOp M * T = projOp M * (projOp M * T * projOp N) := by rw [h]
        _ = (projOp M * projOp M) * T * projOp N := by simp only [mul_assoc]
        _ = T := by rw [(isIdempotentElem_projOp M).eq, h]
    have hR : T * projOp N = T := by
      calc T * projOp N = (projOp M * T * projOp N) * projOp N := by rw [h]
        _ = projOp M * T * (projOp N * projOp N) := by simp only [mul_assoc]
        _ = T := by rw [(isIdempotentElem_projOp N).eq, h]
    exact ⟨(projOp_mul_eq_self_iff T).mp hL, (mul_projOp_eq_self_iff T).mp hR⟩
  · rintro ⟨hker, hrng⟩
    rw [(projOp_mul_eq_self_iff T).mpr hker, (mul_projOp_eq_self_iff T).mpr hrng]

end AdjointAndProjections

section CompleteHilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Constructive generalized inverse $W \in \mathcal{S}$ of $T \in \mathcal{S}$ satisfying
$W T = P_{R(T)}$, $T W = P_{Z(T)^\perp}$, and $T W T = T$, $W T W = W$. -/
private theorem exists_generalizedInverse_finiteRankOp (T : FiniteRankOp 𝕜 H) :
    ∃ (hU : FiniteDimensional 𝕜 T.kerᗮ) (W : FiniteRankOp 𝕜 H),
      W * T = projOp T.range ∧
        T * W = @projOp 𝕜 H _ _ _ T.kerᗮ hU ∧
        T * W * T = T := by
  have hker_closed : IsClosed (T.ker : Set H) := T.toOp.isClosed_ker
  have : CompleteSpace T.ker := hker_closed.completeSpace_coe
  let U : Submodule 𝕜 H := T.kerᗮ
  let fU : U →ₗ[𝕜] T.range :=
    ((T.toOp : H →ₗ[𝕜] H).domRestrict U).codRestrict T.range fun u ↦ ⟨u.1, rfl⟩
  have hfU_inj : Function.Injective fU := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨u, huU⟩ hmem
    rw [LinearMap.mem_ker, Subtype.ext_iff] at hmem
    exact Subtype.ext (Submodule.disjoint_def.mp T.ker.orthogonal_disjoint u hmem huU)
  have hfU_surj : Function.Surjective fU := by
    rintro ⟨_, x, rfl⟩
    have horth : x - U.starProjection x ∈ T.ker := by
      have h1 : x - U.starProjection x ∈ Uᗮ := by
        rw [← Submodule.starProjection_orthogonal_val]
        exact Uᗮ.starProjection_apply_mem x
      rwa [Submodule.orthogonal_orthogonal] at h1
    refine ⟨⟨U.starProjection x, U.starProjection_apply_mem x⟩, Subtype.ext ?_⟩
    change T.toOp (U.starProjection x) = T.toOp x
    exact (sub_eq_zero.mp (by rw [← map_sub]; exact horth)).symm
  let eU : U ≃ₗ[𝕜] T.range := LinearEquiv.ofBijective fU ⟨hfU_inj, hfU_surj⟩
  have hU : FiniteDimensional 𝕜 U := eU.symm.finiteDimensional
  let eU_cont : T.range ≃L[𝕜] U := eU.symm.toContinuousLinearEquiv
  let W_op : H →L[𝕜] H :=
    U.subtypeL.comp (eU_cont.toContinuousLinearMap.comp T.range.orthogonalProjectionOnto)
  have hW_rng : ((W_op : H →L[𝕜] H) : H →ₗ[𝕜] H).HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range]
    have hle : LinearMap.range ((W_op : H →L[𝕜] H) : H →ₗ[𝕜] H) ≤ U := by
      rintro _ ⟨x, rfl⟩
      exact (eU_cont (T.range.orthogonalProjectionOnto x)).2
    exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hle)
  let W : FiniteRankOp 𝕜 H := ⟨W_op, hW_rng⟩
  have hWT : W * T = projOp T.range := by
    apply FiniteRankOp.ext
    ext x
    change T.toOp (eU_cont (T.range.orthogonalProjectionOnto x)).1 = T.range.starProjection x
    have happ : T.toOp (eU_cont (T.range.orthogonalProjectionOnto x)).1 =
        (T.range.orthogonalProjectionOnto x).1 :=
      congrArg Subtype.val (eU.apply_symm_apply (T.range.orthogonalProjectionOnto x))
    exact happ.trans (Submodule.coe_orthogonalProjectionOnto_apply T.range x)
  have hTW : T * W = @projOp 𝕜 H _ _ _ U hU := by
    apply FiniteRankOp.ext
    ext x
    let y : T.range := ⟨T.toOp x, ⟨x, rfl⟩⟩
    have hproj : T.range.orthogonalProjectionOnto (T.toOp x) = y :=
      T.range.orthogonalProjectionOnto_mem_subspace_eq_self y
    have hfu : T.toOp (eU_cont y).1 = T.toOp x :=
      congrArg Subtype.val (eU.apply_symm_apply y)
    have hdiff_ker : x - (eU_cont y).1 ∈ T.ker := by
      rw [FiniteRankOp.mem_ker_iff, map_sub, hfu, sub_self]
    have hdiff_orth : x - (eU_cont y).1 ∈ Uᗮ := by
      rwa [Submodule.orthogonal_orthogonal]
    have hprojU : U.starProjection (x - (eU_cont y).1) = 0 :=
      U.starProjection_apply_eq_zero_iff.mpr hdiff_orth
    rw [map_sub, sub_eq_zero] at hprojU
    have hself : U.starProjection (eU_cont y).1 = (eU_cont y).1 :=
      U.starProjection_eq_self_iff.mpr (eU_cont y).2
    change (eU_cont (T.range.orthogonalProjectionOnto (T.toOp x))).1 = U.starProjection x
    rw [hproj, ← hself, ← hprojU]
  have hTWT : T * W * T = T := by
    rw [mul_assoc, hWT, (mul_projOp_eq_self_iff T).mpr le_rfl]
  exact ⟨hU, W, hWT, hTW, hTWT⟩

/-- The semigroup `FiniteRankOp 𝕜 H` of bounded finite-rank operators on a Hilbert space is
von Neumann regular. -/
noncomputable instance instIsRegularSemigroupFiniteRankOp :
    IsRegularSemigroup (FiniteRankOp 𝕜 H) where
  isRegular T :=
    let ⟨_, W, _, _, hTWT⟩ := exists_generalizedInverse_finiteRankOp T
    ⟨W, hTWT⟩

/-- **Lemma 3.1(i)**: For $T_1, T_2 \in \mathcal{S}$, $\mathcal{S} T_1 \subseteq \mathcal{S} T_2$
if and only if $R(T_1) \subseteq R(T_2)$. -/
theorem leftPrincipalIdeal_subset_iff (T₁ T₂ : FiniteRankOp 𝕜 H) :
    leftPrincipalIdeal T₁ ⊆ leftPrincipalIdeal T₂ ↔ T₁.range ≤ T₂.range := by
  constructor
  · intro hsub
    have hmem : T₁ ∈ leftPrincipalIdeal T₂ :=
      hsub (mem_leftPrincipalIdeal_iff.mpr (GreenLLE.refl T₁))
    rcases greenLLE_iff.mp (mem_leftPrincipalIdeal_iff.mp hmem) with ⟨_ | A, hA⟩
    · have heq : T₁ = T₂ := (WithOne.coe_inj.mp ((one_mul _).symm.trans hA)).symm
      rw [heq]
    · have heq : A * T₂ = T₁ := WithOne.coe_inj.mp ((WithOne.coe_mul A T₂).trans hA)
      rintro _ ⟨x, rfl⟩
      rw [← heq]
      exact ⟨A.toOp x, rfl⟩
  · intro hrng
    obtain ⟨_, W₂, hW₂T₂, -, -⟩ := exists_generalizedInverse_finiteRankOp T₂
    have hT₁_fac : (T₁ * W₂) * T₂ = T₁ := by
      rw [mul_assoc, hW₂T₂, (mul_projOp_eq_self_iff T₁).mpr hrng]
    intro X hX
    rw [mem_leftPrincipalIdeal_iff] at hX ⊢
    exact hX.trans (hT₁_fac ▸ greenLLE_mul_left (T₁ * W₂) T₂)

/-- Equality of principal left ideals in $\mathcal{S}$: $\mathcal{S} T_1 = \mathcal{S} T_2 \iff
R(T_1) = R(T_2)$. -/
theorem leftPrincipalIdeal_eq_iff (T₁ T₂ : FiniteRankOp 𝕜 H) :
    leftPrincipalIdeal T₁ = leftPrincipalIdeal T₂ ↔ T₁.range = T₂.range :=
  ⟨fun h ↦ le_antisymm ((leftPrincipalIdeal_subset_iff T₁ T₂).mp h.subset)
    ((leftPrincipalIdeal_subset_iff T₂ T₁).mp h.superset),
   fun h ↦ Set.Subset.antisymm ((leftPrincipalIdeal_subset_iff T₁ T₂).mpr h.le)
    ((leftPrincipalIdeal_subset_iff T₂ T₁).mpr h.ge)⟩

/-- **Lemma 3.1(ii)**: For $T_1, T_2 \in \mathcal{S}$, $T_1 \mathcal{S} \subseteq T_2 \mathcal{S}$
if and only if $Z(T_2) \subseteq Z(T_1)$. -/
theorem rightPrincipalIdeal_subset_iff (T₁ T₂ : FiniteRankOp 𝕜 H) :
    rightPrincipalIdeal T₁ ⊆ rightPrincipalIdeal T₂ ↔ T₂.ker ≤ T₁.ker := by
  constructor
  · intro hsub
    have hmem : T₁ ∈ rightPrincipalIdeal T₂ :=
      hsub (mem_rightPrincipalIdeal_iff.mpr (GreenRLE.refl T₁))
    rcases greenRLE_iff.mp (mem_rightPrincipalIdeal_iff.mp hmem) with ⟨_ | A, hA⟩
    · have heq : T₁ = T₂ := (WithOne.coe_inj.mp ((mul_one _).symm.trans hA)).symm
      rw [heq]
    · have heq : T₂ * A = T₁ := WithOne.coe_inj.mp ((WithOne.coe_mul T₂ A).trans hA)
      intro x hx
      have hx0 : T₂.toOp x = 0 := hx
      rw [← heq, FiniteRankOp.mem_ker_iff, FiniteRankOp.mul_apply, hx0, map_zero]
  · intro hker
    obtain ⟨hU, W₂, -, hT₂W₂, -⟩ := exists_generalizedInverse_finiteRankOp T₂
    have hker_closed : IsClosed (T₂.ker : Set H) := T₂.toOp.isClosed_ker
    have : CompleteSpace T₂.ker := hker_closed.completeSpace_coe
    have : T₂.ker.HasOrthogonalProjection := inferInstance
    have hU_orth : T₂.kerᗮᗮ ≤ T₁.ker := by rwa [Submodule.orthogonal_orthogonal]
    have hproj_T₁ : @projOp 𝕜 H _ _ _ T₂.kerᗮ hU * T₁ = T₁ :=
      (@projOp_mul_eq_self_iff 𝕜 H _ _ _ T₂.kerᗮ hU T₁).mpr hU_orth
    have hT₁_fac : T₂ * (W₂ * T₁) = T₁ := by
      rw [← mul_assoc, hT₂W₂, hproj_T₁]
    intro X hX
    rw [mem_rightPrincipalIdeal_iff] at hX ⊢
    exact hX.trans (hT₁_fac ▸ greenRLE_mul_right T₂ (W₂ * T₁))

/-- Equality of principal right ideals in $\mathcal{S}$: $T_1 \mathcal{S} = T_2 \mathcal{S} \iff
Z(T_1) = Z(T_2)$. -/
theorem rightPrincipalIdeal_eq_iff (T₁ T₂ : FiniteRankOp 𝕜 H) :
    rightPrincipalIdeal T₁ = rightPrincipalIdeal T₂ ↔ T₁.ker = T₂.ker :=
  ⟨fun h ↦ le_antisymm ((rightPrincipalIdeal_subset_iff T₂ T₁).mp h.superset)
    ((rightPrincipalIdeal_subset_iff T₁ T₂).mp h.subset),
   fun h ↦ Set.Subset.antisymm ((rightPrincipalIdeal_subset_iff T₁ T₂).mpr h.ge)
    ((rightPrincipalIdeal_subset_iff T₂ T₁).mpr h.le)⟩

/-- An idempotent $P \in E(\mathcal{S})$ is a self-adjoint projection ($P^* = P$) if and only if
$Z(P) = R(P)^\perp$. -/
theorem isSelfAdjoint_iff_ker_eq_orthogonal_range {P : FiniteRankOp 𝕜 H}
    (hP : IsIdempotentElem P) :
    IsSelfAdjoint P ↔ P.ker = P.rangeᗮ := by
  constructor
  · intro hsa
    have hsa_op : ContinuousLinearMap.adjoint P.toOp = P.toOp :=
      congrArg FiniteRankOp.toOp hsa
    ext x
    rw [FiniteRankOp.mem_ker_iff, Submodule.mem_orthogonal]
    constructor
    · rintro hx _ ⟨y, rfl⟩
      change inner 𝕜 (P.toOp y) x = 0
      rw [← ContinuousLinearMap.adjoint_inner_right, hsa_op, hx, inner_zero_right]
    · intro horth
      have hidem_val : P.toOp (P.toOp x) = P.toOp x :=
        congrArg (fun A : FiniteRankOp 𝕜 H ↦ A.toOp x) hP.eq
      have hself : inner 𝕜 (P.toOp x) (P.toOp x) = 0 := by
        have h1 : inner 𝕜 (P.toOp x) (P.toOp x) = inner 𝕜 (P.toOp x) x := by
          simpa only [hidem_val, hsa_op] using
            ContinuousLinearMap.adjoint_inner_right P.toOp (P.toOp x) x
        exact h1.trans (horth (P.toOp x) ⟨x, rfl⟩)
      exact inner_self_eq_zero.mp hself
  · intro hker
    have hP_eq : P = projOp P.range := by
      apply FiniteRankOp.ext
      ext x
      have hidem_val : P.toOp (P.toOp x) = P.toOp x :=
        congrArg (fun A : FiniteRankOp 𝕜 H ↦ A.toOp x) hP.eq
      have hdiff_ker : x - P.toOp x ∈ P.ker := by
        rw [FiniteRankOp.mem_ker_iff, map_sub, hidem_val, sub_self]
      have hdiff_orth : x - P.toOp x ∈ P.rangeᗮ := hker ▸ hdiff_ker
      have hproj_diff : P.range.starProjection (x - P.toOp x) = 0 :=
        P.range.starProjection_apply_eq_zero_iff.mpr hdiff_orth
      rw [map_sub, sub_eq_zero] at hproj_diff
      have hproj_rng : P.range.starProjection (P.toOp x) = P.toOp x :=
        P.range.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
      exact hproj_rng.symm.trans hproj_diff.symm
    rw [hP_eq]
    exact star_projOp P.range

/-- Every operator $T \in \mathcal{S}$ is $\mathcal{L}$-equivalent to the orthogonal projection
$P_{R(T)}$ onto its finite-dimensional range. -/
theorem exists_projOp_greenL (T : FiniteRankOp 𝕜 H) :
    ∃ (M : Submodule 𝕜 H) (_ : FiniteDimensional 𝕜 M), GreenL T (projOp M) := by
  refine ⟨T.range, inferInstance, greenL_iff_leftPrincipalIdeal_eq.mpr ?_⟩
  rw [leftPrincipalIdeal_eq_iff, projOp_range]

/-- Every operator $T \in \mathcal{S}$ is $\mathcal{R}$-equivalent to the orthogonal projection
$P_{Z(T)^\perp}$. -/
theorem exists_projOp_greenR (T : FiniteRankOp 𝕜 H) :
    ∃ (M : Submodule 𝕜 H) (_ : FiniteDimensional 𝕜 M), GreenR T (projOp M) := by
  obtain ⟨hU, _, _, _, _⟩ := exists_generalizedInverse_finiteRankOp T
  have hker_closed : IsClosed (T.ker : Set H) := T.toOp.isClosed_ker
  have : CompleteSpace T.ker := hker_closed.completeSpace_coe
  have : T.ker.HasOrthogonalProjection := inferInstance
  refine ⟨T.kerᗮ, hU, greenR_iff_rightPrincipalIdeal_eq.mpr ?_⟩
  rw [rightPrincipalIdeal_eq_iff, projOp_ker, Submodule.orthogonal_orthogonal]

end CompleteHilbert

end Papers.arxiv_2310_19613
