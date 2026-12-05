module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Głowacki, Leon Loveridge, James
   Waldron, "Quantum Reference Frames on Finite Homogeneous Spaces", arXiv:2302.05354 (v1),
   https://arxiv.org/abs/2302.05354. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05354.States
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Slice
public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Relativisation Map on a Finite Homogeneous Space

This module formalizes Section 3, Subsection 3.1 (*The $\yen$ map on a homogeneous space*,
Proposition 2) of *Quantum Reference Frames on Finite Homogeneous Spaces* (`arXiv:2302.05354v1`)
by Jan Głowacki, Leon Loveridge, and James Waldron, under standard Lean axioms. Remarks 2 and 3 of
Subsection 3.1 are formalized in `Papers.arxiv_2302_05354.CovariantRelativisation`.

## Main declarations

* `diagTensorRep`, `conjAction_diagTensorRepGen_mapL`:
  the diagonal unitary representation $U_{\mathcal{S}} \otimes U_R$ on
  $\mathcal{H}_{\mathcal{S}} \otimes L^2(X)$ and its conjugation action on pure tensor operators.
* `hilbertTensorOpEquivCStarMatrix`, `tensorOpStarAlgEquiv`:
  the unital $\star$-algebra isomorphisms
  $B(\mathcal{H}_{\mathcal{S}} \otimes L^2(X)) \simeq_{\star}
  \mathrm{M}_X(B(\mathcal{H}_{\mathcal{S}}))$ and
  $B(\mathcal{H}_{\mathcal{S}}) \otimes_{\mathbb{C}} B(L^2(X)) \simeq_{\star}
  B(\mathcal{H}_{\mathcal{S}} \otimes L^2(X))$ for finite $X$.
* `yenOp`, `yen`, `yenOp_eq_sum_transversal`, `yenOp_eq_sum_orbit`, `yenOp_eq_smul_sum_group`:
  the relativisation map $\yen_x : B(\mathcal{H}_{\mathcal{S}})^{G_x} \to
  (B(\mathcal{H}_{\mathcal{S}}) \otimes B(L^2(X)))^G$, well-definedness on cosets $G / G_x$,
  and equivalent sums over transversals, the orbit $X$, and the group $G$.
* `yen_injective`, `yen_isometry`, `yen_le_iff`, `hilbertTensorOpEquivCStarMatrix_yenOp`,
  `yenOp_matrix_entry`:
  **Proposition 2 (`prop:props`)** showing that $\yen_x$ is a unit-preserving, injective
  (hence isometric and order-embedding) $C^*$-algebra homomorphism, together with its diagonal
  block-matrix representation in an ordered basis $\delta_{g_i \cdot x}$.
* `IsCovariantPOVM`, `isCovariantPOVM_canonicalProj`, `conjUnitaryEquivInvariant`:
  $G$-covariant POVMs and unitary conjugation isomorphisms between invariant operator subalgebras.

## Source correspondence

* `file.tex` (`arXiv:2302.05354v1`), Section 3.1 (*The $\yen$ map on
  a homogeneous space*):
  - Eq. `\eqref{eqn: yen}` & Proposition 2 (`\label{prop:props}`): `yenOp`, `yen`, `yen_injective`,
    `yen_isometry`, `yen_le_iff`, `hilbertTensorOpEquivCStarMatrix_yenOp`, `yenOp_matrix_entry`.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder CStarAlgebra InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2302_05354

/-! ### Quotient Fintype and StarOrderedRing Instances -/

section Instances

/-- `StarOrderedRing` structure on the closed invariant `C*`-subalgebra `B(K)^H`. -/
noncomputable instance instStarOrderedRingInvariantSubalgebra
    {G K : Type*} [Group G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : G →* unitary (K →L[ℂ] K)) (H : Subgroup G) :
    StarOrderedRing (invariantSubalgebra U H) :=
  Subtype.starOrderedRing (𝕜 := ℂ) (invariantSubalgebra U H)

/-- Scoped `Fintype` instance on the coset space `G ⧸ G_x` transferred along `cosetEquiv`. -/
noncomputable scoped instance fintypeQuotientStabilizer {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X) :
    Fintype (G ⧸ MulAction.stabilizer G x) :=
  Fintype.ofEquiv X (cosetEquiv G x).symm

end Instances

/-! ### Diagonal Tensor Representation and Block-Matrix Identification -/

section DiagTensorRep

variable {G H_S H_R : Type*} [Group G]
  [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [CompleteSpace H_S]
  [NormedAddCommGroup H_R] [InnerProductSpace ℂ H_R] [CompleteSpace H_R]

/-- The diagonal unitary tensor-product representation `U_S ⊗ U_R` on `H_S ⊗ H_R`. -/
noncomputable def diagTensorRepGen
    (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (U_R : G →* unitary (H_R →L[ℂ] H_R)) :
    G →* unitary (HilbertTensor ℂ H_S H_R →L[ℂ] HilbertTensor ℂ H_S H_R) where
  toFun g :=
    ⟨HilbertTensor.mapL (U_S g).1 (U_R g).1,
      Unitary.mem_iff.mpr
        ⟨by
          have hS : star (U_S g).1 * (U_S g).1 = 1 :=
            congrArg Subtype.val (Unitary.star_mul_self (U_S g))
          have hR : star (U_R g).1 * (U_R g).1 = 1 :=
            congrArg Subtype.val (Unitary.star_mul_self (U_R g))
          rw [HilbertTensor.star_mapL, ← HilbertTensor.mapL_mul, hS, hR,
            HilbertTensor.mapL_one_one],
         by
          have hS : (U_S g).1 * star (U_S g).1 = 1 :=
            congrArg Subtype.val (Unitary.mul_star_self (U_S g))
          have hR : (U_R g).1 * star (U_R g).1 = 1 :=
            congrArg Subtype.val (Unitary.mul_star_self (U_R g))
          rw [HilbertTensor.star_mapL, ← HilbertTensor.mapL_mul, hS, hR,
            HilbertTensor.mapL_one_one]⟩⟩
  map_one' := by
    refine Subtype.ext ?_
    change HilbertTensor.mapL (U_S 1).1 (U_R 1).1 = 1
    rw [map_one, map_one, OneMemClass.coe_one, OneMemClass.coe_one, HilbertTensor.mapL_one_one]
  map_mul' g k := by
    refine Subtype.ext ?_
    change HilbertTensor.mapL (U_S (g * k)).1 (U_R (g * k)).1 =
      HilbertTensor.mapL (U_S g).1 (U_R g).1 * HilbertTensor.mapL (U_S k).1 (U_R k).1
    rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, HilbertTensor.mapL_mul]

@[simp]
theorem diagTensorRepGen_apply
    (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (U_R : G →* unitary (H_R →L[ℂ] H_R)) (g : G) :
    (diagTensorRepGen U_S U_R g).1 = HilbertTensor.mapL (U_S g).1 (U_R g).1 := by
  unfold diagTensorRepGen; rfl

theorem star_diagTensorRepGen
    (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (U_R : G →* unitary (H_R →L[ℂ] H_R)) (g : G) :
    star (diagTensorRepGen U_S U_R g).1 =
      HilbertTensor.mapL (star (U_S g).1) (star (U_R g).1) := by
  rw [diagTensorRepGen_apply, HilbertTensor.star_mapL]

theorem conjAction_diagTensorRepGen_mapL
    (U_S : G →* unitary (H_S →L[ℂ] H_S))
    (U_R : G →* unitary (H_R →L[ℂ] H_R)) (g : G)
    (A : H_S →L[ℂ] H_S) (B : H_R →L[ℂ] H_R) :
    conjAction (diagTensorRepGen U_S U_R) g (HilbertTensor.mapL A B) =
      HilbertTensor.mapL (conjAction U_S g A) (conjAction U_R g B) := by
  rw [conjAction_apply_comp, diagTensorRepGen_apply, HilbertTensor.star_mapL,
    ← HilbertTensor.mapL_comp, ← HilbertTensor.mapL_comp]
  rfl

/-- The diagonal unitary representation `U_S ⊗ U_R` on `H_S ⊗ L²(X)`. -/
noncomputable abbrev diagTensorRep {X : Type*} [MulAction G X] [Fintype X]
    (U_S : G →* unitary (H_S →L[ℂ] H_S)) :
    G →* unitary (HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) :=
  diagTensorRepGen U_S (frameRep (G := G) (X := X))

end DiagTensorRep

section MatrixIdentification

variable {H_S X : Type*} [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [CompleteSpace H_S]
  [Fintype X]

theorem rightSlice_sum {ι : Type*} (s : Finset ι) (u v : l2Space X)
    (T : ι → (HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X))) :
    HilbertTensor.rightSlice u v (∑ i ∈ s, T i) =
      ∑ i ∈ s, HilbertTensor.rightSlice u v (T i) := by
  ext w
  simp [HilbertTensor.rightSlice_def, map_sum]

private lemma tmul_sum_right {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (η : E) (s : Finset ι) (g : ι → F) :
    (∑ i ∈ s, HilbertTensor.tmul ℂ η (g i)) = HilbertTensor.tmul ℂ η (∑ i ∈ s, g i) := by
  simp_rw [← HilbertTensor.tmulRight_apply]
  exact (map_sum (HilbertTensor.tmulRight ℂ η) g s).symm

private lemma sum_rightSlice_basisVec_right
    (u : l2Space X) (f : l2Space X) [DecidableEq X]
    (T : HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) :
    ∑ z : X, f z • HilbertTensor.rightSlice u (basisVec z) T =
      HilbertTensor.rightSlice u f T := by
  rw [HilbertTensor.eq_rightSlice_iff]
  intro ξ η
  simp only [sum_apply, smul_apply, inner_sum, inner_smul_right,
    HilbertTensor.inner_rightSlice_apply]
  have h1 : ∀ z : X,
      f z * inner ℂ (HilbertTensor.tmul ℂ ξ u) (T (HilbertTensor.tmul ℂ η (basisVec z))) =
      inner ℂ (HilbertTensor.tmul ℂ ξ u) (T (HilbertTensor.tmul ℂ η (f z • basisVec z))) := by
    intro z
    rw [HilbertTensor.tmul_smul, map_smul, inner_smul_right]
  simp_rw [h1, ← inner_sum, ← map_sum, tmul_sum_right, sum_smul_basisVec]

theorem hilbertTensorOp_eq_sum_mapL [DecidableEq X]
    (T : HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) :
    ∑ y : X, ∑ z : X,
      HilbertTensor.mapL (HilbertTensor.rightSlice (basisVec y) (basisVec z) T)
        (ketBra (basisVec y) (basisVec z)) = T := by
  refine HilbertTensor.hom_ext fun η f => HilbertTensor.ext_inner_tmul_left fun ξ g => ?_
  simp only [sum_apply, HilbertTensor.mapL_tmul, ketBra_apply, inner_basisVec_left]
  have hrow : ∀ y : X,
      (∑ z : X, HilbertTensor.tmul ℂ
        (HilbertTensor.rightSlice (basisVec y) (basisVec z) T η) (f z • basisVec y)) =
      HilbertTensor.tmul ℂ (HilbertTensor.rightSlice (basisVec y) f T η) (basisVec y) := by
    intro y
    have hterm : ∀ z : X,
        HilbertTensor.tmul ℂ
          (HilbertTensor.rightSlice (basisVec y) (basisVec z) T η) (f z • basisVec y) =
        HilbertTensor.tmul ℂ
          ((f z • HilbertTensor.rightSlice (basisVec y) (basisVec z) T) η) (basisVec y) := by
      intro z
      rw [HilbertTensor.tmul_smul, ← HilbertTensor.smul_tmul', smul_apply]
    simp_rw [hterm]
    have hlin : (∑ z : X,
        HilbertTensor.tmul ℂ
          ((f z • HilbertTensor.rightSlice (basisVec y) (basisVec z) T) η) (basisVec y)) =
        HilbertTensor.tmul ℂ
          (∑ z : X, (f z • HilbertTensor.rightSlice (basisVec y) (basisVec z) T) η)
          (basisVec y) := by
      simp_rw [← HilbertTensor.tmulLeft_apply]
      exact (map_sum (HilbertTensor.tmulLeft ℂ (basisVec y)) _ _).symm
    rw [hlin, ← sum_apply, sum_rightSlice_basisVec_right]
  simp_rw [hrow, inner_sum, HilbertTensor.inner_tmul, inner_basisVec_right,
    HilbertTensor.inner_rightSlice_apply]
  have hterm2 : ∀ y : X,
      inner ℂ (HilbertTensor.tmul ℂ ξ (basisVec y)) (T (HilbertTensor.tmul ℂ η f)) *
        conj (g y) =
      inner ℂ (HilbertTensor.tmul ℂ ξ (g y • basisVec y)) (T (HilbertTensor.tmul ℂ η f)) := by
    intro y
    rw [HilbertTensor.tmul_smul, inner_smul_left, mul_comm]
  simp_rw [hterm2, ← sum_inner, tmul_sum_right, sum_smul_basisVec]

theorem rightSlice_sum_mapL_ketBra [DecidableEq X]
    (M : X → X → (H_S →L[ℂ] H_S)) (y z : X) :
    HilbertTensor.rightSlice (basisVec y) (basisVec z)
      (∑ y' : X, ∑ z' : X, HilbertTensor.mapL (M y' z') (ketBra (basisVec y') (basisVec z'))) =
      M y z := by
  rw [rightSlice_sum]
  simp_rw [rightSlice_sum, HilbertTensor.rightSlice_mapL, ketBra_apply, inner_basisVec_left]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single z]
    · simp
    · intro z' _ hz'
      simp [basisVec_apply, hz']
    · intro hz; exact absurd (Finset.mem_univ z) hz
  · intro y' _ hy'
    refine Finset.sum_eq_zero fun z' _ => ?_
    by_cases hz' : z' = z
    · subst hz'
      simp [Ne.symm hy']
    · simp [basisVec_apply, hz']
  · intro hy; exact absurd (Finset.mem_univ y) hy

omit [CompleteSpace H_S] in
private lemma sum_mapL_ketBra_mul [DecidableEq X]
    (M N : X → X → (H_S →L[ℂ] H_S)) :
    (∑ y₁ : X, ∑ z₁ : X,
        HilbertTensor.mapL (M y₁ z₁) (ketBra (basisVec y₁) (basisVec z₁))) *
      (∑ y₂ : X, ∑ z₂ : X,
        HilbertTensor.mapL (N y₂ z₂) (ketBra (basisVec y₂) (basisVec z₂))) =
    ∑ y₁ : X, ∑ z₂ : X,
      HilbertTensor.mapL (∑ z₁ : X, M y₁ z₁ * N z₁ z₂) (ketBra (basisVec y₁) (basisVec z₂)) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← HilbertTensor.mapL_mul, ketBra_mul_ketBra,
    inner_basisVec_left, basisVec_apply, HilbertTensor.mapL_smul_right]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  have hswap : ∀ z₁ : X,
      (∑ y₂ : X, ∑ z₂ : X,
        (if z₁ = y₂ then (1 : ℂ) else 0) •
          HilbertTensor.mapL (M y₁ z₁ * N y₂ z₂) (ketBra (basisVec y₁) (basisVec z₂))) =
      ∑ z₂ : X, ∑ y₂ : X,
        (if z₁ = y₂ then (1 : ℂ) else 0) •
          HilbertTensor.mapL (M y₁ z₁ * N y₂ z₂) (ketBra (basisVec y₁) (basisVec z₂)) :=
    fun _ => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₂ _ => ?_
  have hcol : ∀ z₁ : X,
      (∑ y₂ : X,
        (if z₁ = y₂ then (1 : ℂ) else 0) •
          HilbertTensor.mapL (M y₁ z₁ * N y₂ z₂)
            (ketBra (basisVec y₁) (basisVec z₂))) =
      HilbertTensor.mapL (M y₁ z₁ * N z₁ z₂) (ketBra (basisVec y₁) (basisVec z₂)) := by
    intro z₁
    rw [Finset.sum_eq_single z₁]
    · simp
    · intro y₂ _ hy₂
      simp [Ne.symm hy₂]
    · intro hz; exact absurd (Finset.mem_univ z₁) hz
  simp_rw [hcol]
  induction (Finset.univ : Finset X) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, HilbertTensor.mapL_add_left, ih]

/-- The unital `⋆`-algebra isomorphism
`B(H_S ⊗ L²(X)) ≃⋆ₐ[ℂ] CStarMatrix X X B(H_S)` sending an operator `T` to its block matrix
`(rightSlice δ_y δ_z T)_{y, z ∈ X}`. -/
noncomputable def hilbertTensorOpEquivCStarMatrix [DecidableEq X] :
    (HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) ≃⋆ₐ[ℂ]
      CStarMatrix X X (H_S →L[ℂ] H_S) where
  toFun T := CStarMatrix.ofMatrix (Matrix.of fun y z =>
    HilbertTensor.rightSlice (basisVec y) (basisVec z) T)
  invFun M := ∑ y : X, ∑ z : X,
    HilbertTensor.mapL (M y z) (ketBra (basisVec y) (basisVec z))
  left_inv T := hilbertTensorOp_eq_sum_mapL T
  right_inv M := by
    apply CStarMatrix.ext; intro y z
    exact rightSlice_sum_mapL_ketBra (fun y' z' => M y' z') y z
  map_mul' S T := by
    apply CStarMatrix.ext; intro y z
    rw [CStarMatrix.mul_apply]
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    have hmul := sum_mapL_ketBra_mul
      (fun a b => HilbertTensor.rightSlice (basisVec a) (basisVec b) S)
      (fun a b => HilbertTensor.rightSlice (basisVec a) (basisVec b) T)
    rw [hilbertTensorOp_eq_sum_mapL S, hilbertTensorOp_eq_sum_mapL T] at hmul
    rw [hmul, rightSlice_sum_mapL_ketBra]
  map_add' S T := by
    apply CStarMatrix.ext; intro y z
    exact HilbertTensor.rightSlice_add (basisVec y) (basisVec z) S T
  map_smul' c T := by
    apply CStarMatrix.ext; intro y z
    exact HilbertTensor.rightSlice_smul c (basisVec y) (basisVec z) T
  map_star' T := by
    apply CStarMatrix.ext; intro y z
    exact (HilbertTensor.star_rightSlice (basisVec z) (basisVec y) T).symm

@[simp]
theorem hilbertTensorOpEquivCStarMatrix_apply [DecidableEq X]
    (T : HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) (y z : X) :
    hilbertTensorOpEquivCStarMatrix T y z =
      HilbertTensor.rightSlice (basisVec y) (basisVec z) T := by
  unfold hilbertTensorOpEquivCStarMatrix; rfl

@[simp]
theorem hilbertTensorOpEquivCStarMatrix_symm_apply [DecidableEq X]
    (M : CStarMatrix X X (H_S →L[ℂ] H_S)) :
    hilbertTensorOpEquivCStarMatrix.symm M =
      ∑ y : X, ∑ z : X,
        HilbertTensor.mapL (M y z) (ketBra (basisVec y) (basisVec z)) := by
  unfold hilbertTensorOpEquivCStarMatrix; rfl

@[simp]
theorem hilbertTensorOpEquivCStarMatrix_mapL [DecidableEq X]
    (A : H_S →L[ℂ] H_S) (B : l2Space X →L[ℂ] l2Space X) :
    hilbertTensorOpEquivCStarMatrix (HilbertTensor.mapL A B) =
      CStarMatrix.ofMatrix (Matrix.of fun y z => ⟪basisVec y, B (basisVec z)⟫_ℂ • A) := by
  apply CStarMatrix.ext; intro y z
  rw [hilbertTensorOpEquivCStarMatrix_apply]
  exact HilbertTensor.rightSlice_mapL (basisVec y) (basisVec z) A B

/-- Underlying `ℂ`-linear map of `tensorOpStarAlgHom`. -/
noncomputable def tensorOpLinearMap :
    (H_S →L[ℂ] H_S) ⊗[ℂ] (l2Space X →L[ℂ] l2Space X) →ₗ[ℂ]
      (HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) :=
  TensorProduct.lift
    { toFun := fun A =>
        { toFun := fun B => HilbertTensor.mapL A B
          map_add' := fun B₁ B₂ => HilbertTensor.mapL_add_right A B₁ B₂
          map_smul' := fun c B => HilbertTensor.mapL_smul_right c A B }
      map_add' := fun A₁ A₂ => by ext B v; simp [HilbertTensor.mapL_add_left]
      map_smul' := fun c A => by ext B v; simp [HilbertTensor.mapL_smul_left] }

omit [CompleteSpace H_S] in
private lemma tensorOpLinearMap_tmul (A : H_S →L[ℂ] H_S) (B : l2Space X →L[ℂ] l2Space X) :
    tensorOpLinearMap (A ⊗ₜ[ℂ] B) = HilbertTensor.mapL A B := rfl

omit [CompleteSpace H_S] in
/-- `tensorOpLinearMap` preserves multiplication on `B(H_S) ⊗[ℂ] B(L²(X))`. -/
theorem tensorOpLinearMap_mul
    (u v : (H_S →L[ℂ] H_S) ⊗[ℂ] (l2Space X →L[ℂ] l2Space X)) :
    tensorOpLinearMap (u * v) = tensorOpLinearMap u * tensorOpLinearMap v := by
  induction u using TensorProduct.inductionOn with
  | tmul A₁ B₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul A₂ B₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, tensorOpLinearMap_tmul,
        tensorOpLinearMap_tmul, tensorOpLinearMap_tmul]
      exact HilbertTensor.mapL_mul A₁ A₂ B₁ B₂
    | add v₁ v₂ ih₁ ih₂ => rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]

/-- `tensorOpLinearMap` preserves the `⋆`-involution on `B(H_S) ⊗[ℂ] B(L²(X))`. -/
theorem tensorOpLinearMap_star
    (u : (H_S →L[ℂ] H_S) ⊗[ℂ] (l2Space X →L[ℂ] l2Space X)) :
    tensorOpLinearMap (star u) = star (tensorOpLinearMap u) := by
  induction u using TensorProduct.inductionOn with
  | tmul A B =>
    rw [TensorProduct.star_tmul, tensorOpLinearMap_tmul, tensorOpLinearMap_tmul]
    exact (HilbertTensor.star_mapL A B).symm
  | add u₁ u₂ ih₁ ih₂ => rw [star_add, map_add, map_add, star_add, ih₁, ih₂]

/-- Unital `⋆`-algebra homomorphism from the algebraic tensor product
`B(H_S) ⊗[ℂ] B(L²(X))` to `B(H_S ⊗ L²(X))` sending `A ⊗ₜ B` to `HilbertTensor.mapL A B`. -/
noncomputable def tensorOpStarAlgHom :
    (H_S →L[ℂ] H_S) ⊗[ℂ] (l2Space X →L[ℂ] l2Space X) →⋆ₐ[ℂ]
      (HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) where
  toFun := tensorOpLinearMap
  map_one' := HilbertTensor.mapL_one_one
  map_mul' := tensorOpLinearMap_mul
  map_zero' := map_zero tensorOpLinearMap
  map_add' := map_add tensorOpLinearMap
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      map_smul, Algebra.TensorProduct.one_def, tensorOpLinearMap_tmul, HilbertTensor.mapL_one_one]
  map_star' := tensorOpLinearMap_star

@[simp]
theorem tensorOpStarAlgHom_tmul (A : H_S →L[ℂ] H_S) (B : l2Space X →L[ℂ] l2Space X) :
    tensorOpStarAlgHom (A ⊗ₜ[ℂ] B) = HilbertTensor.mapL A B := by
  unfold tensorOpStarAlgHom; rfl

/-- When `X` is finite, `tensorOpStarAlgHom : B(H_S) ⊗[ℂ] B(L²(X)) ≃⋆ₐ[ℂ] B(H_S ⊗ L²(X))` is a
unital `⋆`-algebra isomorphism. -/
noncomputable def tensorOpStarAlgEquiv [DecidableEq X] :
    (H_S →L[ℂ] H_S) ⊗[ℂ] (l2Space X →L[ℂ] l2Space X) ≃⋆ₐ[ℂ]
      (HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)) where
  toFun := tensorOpStarAlgHom
  invFun T := ∑ y : X, ∑ z : X,
    (hilbertTensorOpEquivCStarMatrix T y z) ⊗ₜ[ℂ] ketBra (basisVec y) (basisVec z)
  left_inv u := by
    induction u using TensorProduct.inductionOn with
    | tmul A B =>
      simp only [tensorOpStarAlgHom_tmul, hilbertTensorOpEquivCStarMatrix_apply,
        HilbertTensor.rightSlice_mapL, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
      congr 1
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [sum_apply, smul_apply, ketBra_apply]
      have hw : w = ∑ z : X, ⟪basisVec z, w⟫_ℂ • basisVec z := by
        simpa only [inner_basisVec_left] using (sum_smul_basisVec w).symm
      have hcol : ∀ y : X,
          (∑ z : X, ⟪basisVec y, B (basisVec z)⟫_ℂ • ⟪basisVec z, w⟫_ℂ • basisVec y) =
          ⟪basisVec y, B w⟫_ℂ • basisVec y := by
        intro y
        simp_rw [smul_smul, ← Finset.sum_smul]
        congr 1
        conv_rhs => rw [hw]
        simp only [map_sum, map_smul, inner_sum, inner_smul_right]
        exact Finset.sum_congr rfl fun z _ => mul_comm _ _
      calc
        (∑ y : X, ∑ z : X, ⟪basisVec y, B (basisVec z)⟫_ℂ • ⟪basisVec z, w⟫_ℂ • basisVec y)
            = ∑ y : X, ⟪basisVec y, B w⟫_ℂ • basisVec y :=
              Finset.sum_congr rfl fun y _ => hcol y
        _ = B w := by
              simpa only [inner_basisVec_left] using sum_smul_basisVec (B w)
    | add u₁ u₂ ih₁ ih₂ =>
      dsimp only at ih₁ ih₂ ⊢
      simp only [map_add, hilbertTensorOpEquivCStarMatrix_apply, HilbertTensor.rightSlice_add,
        TensorProduct.add_tmul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) ih₁ ih₂
  right_inv T := by
    simp only [hilbertTensorOpEquivCStarMatrix_apply]
    have hsum : ∀ (s : Finset (X × X)),
        tensorOpStarAlgHom
          (∑ p ∈ s, HilbertTensor.rightSlice (basisVec p.1) (basisVec p.2) T ⊗ₜ[ℂ]
            ketBra (basisVec p.1) (basisVec p.2)) =
        ∑ p ∈ s, HilbertTensor.mapL (HilbertTensor.rightSlice (basisVec p.1) (basisVec p.2) T)
          (ketBra (basisVec p.1) (basisVec p.2)) := by
      intro s
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => tensorOpStarAlgHom_tmul _ _
    rw [← Fintype.sum_prod_type', hsum, Fintype.sum_prod_type]
    exact hilbertTensorOp_eq_sum_mapL T
  map_mul' u v := map_mul tensorOpStarAlgHom u v
  map_add' u v := map_add tensorOpStarAlgHom u v
  map_smul' c u := map_smul tensorOpStarAlgHom c u
  map_star' u := map_star tensorOpStarAlgHom u

@[simp]
theorem tensorOpStarAlgEquiv_tmul [DecidableEq X] (A : H_S →L[ℂ] H_S)
    (B : l2Space X →L[ℂ] l2Space X) :
    tensorOpStarAlgEquiv (A ⊗ₜ[ℂ] B) = HilbertTensor.mapL A B := by
  unfold tensorOpStarAlgEquiv; exact tensorOpStarAlgHom_tmul A B

end MatrixIdentification

/-! ### The Relativisation Map `yen_x` and Proposition 2 (`prop:props`) -/

section RelativisationMap

variable {G H_S X : Type*} [Group G] [MulAction G X]
  [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] [CompleteSpace H_S]

/-- If `A ∈ B(H_S)^{G_x}` is `G_x`-invariant, then `g ↦ U_S(g) A U_S(g)*` depends only on the
orbit point `g • x`. -/
theorem conjAction_eq_of_smul_eq (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    {A : H_S →L[ℂ] H_S} (hA : A ∈ invariantSubalgebra U_S (MulAction.stabilizer G x))
    {g₁ g₂ : G} (h : g₁ • x = g₂ • x) :
    conjAction U_S g₁ A = conjAction U_S g₂ A := by
  have hstab : g₂⁻¹ * g₁ ∈ MulAction.stabilizer G x := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
  have hinv := hA (g₂⁻¹ * g₁) hstab
  calc
    conjAction U_S g₁ A = conjAction U_S (g₂ * (g₂⁻¹ * g₁)) A := by simp
    _ = conjAction U_S g₂ (conjAction U_S (g₂⁻¹ * g₁) A) := by rw [map_mul]; rfl
    _ = conjAction U_S g₂ A := by rw [hinv]

variable [MulAction.IsPretransitive G X] [Fintype X] [DecidableEq X]

/-- The raw operator `yenOp U_S x A ∈ B(H_S ⊗ L²(X))` defined by summing
`U_S(g) A U_S(g)* ⊗ P_{g • x}` over left cosets `g G_x ∈ G / G_x`. -/
noncomputable def yenOp (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X) :=
  ∑ q : G ⧸ MulAction.stabilizer G x,
    Quotient.liftOn' q
      (fun g => HilbertTensor.mapL (conjAction U_S g A.1) (canonicalProj (g • x)))
      (fun g₁ g₂ hrel => by
        have hmem : g₁⁻¹ * g₂ ∈ MulAction.stabilizer G x := QuotientGroup.leftRel_apply.mp hrel
        have hsmul : g₁ • x = g₂ • x := by
          have h1 : (g₁⁻¹ * g₂) • x = x := hmem
          rw [mul_smul, inv_smul_eq_iff] at h1
          exact h1.symm
        rw [conjAction_eq_of_smul_eq U_S x A.2 hsmul, hsmul])

theorem yenOp_def (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    yenOp U_S x A =
      ∑ q : G ⧸ MulAction.stabilizer G x,
        Quotient.liftOn' q
          (fun g => HilbertTensor.mapL (conjAction U_S g A.1) (canonicalProj (g • x)))
          (fun g₁ g₂ hrel => by
            have hmem : g₁⁻¹ * g₂ ∈ MulAction.stabilizer G x :=
              QuotientGroup.leftRel_apply.mp hrel
            have hsmul : g₁ • x = g₂ • x := by
              have h1 : (g₁⁻¹ * g₂) • x = x := hmem
              rw [mul_smul, inv_smul_eq_iff] at h1
              exact h1.symm
            rw [conjAction_eq_of_smul_eq U_S x A.2 hsmul, hsmul]) := by
  unfold yenOp; rfl

/-- Expression for `yenOp U_S x A` using any coset representative section `s : G / G_x → G`. -/
theorem yenOp_eq_sum_transversal (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x))
    (s : (G ⧸ MulAction.stabilizer G x) → G)
    (hs : ∀ q, QuotientGroup.mk (s q) = q) :
    yenOp U_S x A =
      ∑ q : G ⧸ MulAction.stabilizer G x,
        HilbertTensor.mapL (conjAction U_S (s q) A.1) (canonicalProj (s q • x)) := by
  rw [yenOp_def]
  refine Finset.sum_congr rfl fun q _ => ?_
  nth_rw 1 [← hs q]
  rfl

/-- Expression for `yenOp U_S x A` as a sum over the orbit `y ∈ X` using any section `s : X → G`
with `s y • x = y`. -/
theorem yenOp_eq_sum_orbit (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x))
    (s : X → G) (hs : ∀ y : X, s y • x = y) :
    yenOp U_S x A =
      ∑ y : X, HilbertTensor.mapL (conjAction U_S (s y) A.1) (canonicalProj y) := by
  rw [yenOp_def]
  refine Fintype.sum_equiv (cosetEquiv G x) _ _ fun q => ?_
  induction q using Quotient.inductionOn' with
  | h g =>
    change HilbertTensor.mapL (conjAction U_S g A.1) (canonicalProj (g • x)) =
      HilbertTensor.mapL (conjAction U_S (s (g • x)) A.1) (canonicalProj (g • x))
    rw [conjAction_eq_of_smul_eq U_S x A.2 (hs (g • x)).symm]

/-- Expression for `yenOp U_S x A` as a normalized group sum over `g ∈ G` when `G` is finite. -/
theorem yenOp_eq_smul_sum_group [Fintype G] (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    yenOp U_S x A =
      ((Fintype.card (MulAction.stabilizer G x) : ℝ)⁻¹ : ℂ) •
        ∑ g : G, HilbertTensor.mapL (conjAction U_S g A.1) (canonicalProj (g • x)) := by
  let H := MulAction.stabilizer G x
  have hsum : (∑ g : G, HilbertTensor.mapL (conjAction U_S g A.1) (canonicalProj (g • x))) =
      ∑ q : G ⧸ H, ∑ h : H,
        HilbertTensor.mapL (conjAction U_S (q.out * h.1) A.1)
          (canonicalProj ((q.out * h.1) • x)) := by
    let e : (G ⧸ H) × H ≃ G :=
      { toFun := fun p => p.1.out * p.2.1
        invFun := fun g =>
          ⟨QuotientGroup.mk g,
            ⟨(QuotientGroup.mk (s := H) g).out⁻¹ * g,
              QuotientGroup.leftRel_apply.mp
                (Quotient.exact (Quotient.out_eq' (QuotientGroup.mk (s := H) g)))⟩⟩
        left_inv := fun ⟨q, h⟩ => by
          have hq : QuotientGroup.mk (s := H) (q.out * h.1) = q := by
            conv_rhs => rw [← Quotient.out_eq' q]
            exact Quotient.sound (QuotientGroup.leftRel_apply.mpr (by simp [inv_mem h.2]))
          refine Prod.ext hq (Subtype.ext ?_)
          dsimp only
          rw [hq, inv_mul_cancel_left]
        right_inv := fun g => mul_inv_cancel_left _ g }
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  rw [hsum]
  have hinner : ∀ q : G ⧸ H,
      (∑ h : H,
        HilbertTensor.mapL (conjAction U_S (q.out * h.1) A.1)
          (canonicalProj ((q.out * h.1) • x))) =
      (Fintype.card H : ℂ) •
        HilbertTensor.mapL (conjAction U_S q.out A.1) (canonicalProj (q.out • x)) := by
    intro q
    have hconst : ∀ h : H,
        HilbertTensor.mapL (conjAction U_S (q.out * h.1) A.1)
          (canonicalProj ((q.out * h.1) • x)) =
        HilbertTensor.mapL (conjAction U_S q.out A.1) (canonicalProj (q.out • x)) := by
      intro h
      have hsmul : (q.out * h.1) • x = q.out • x := by
        rw [mul_smul, MulAction.mem_stabilizer_iff.mp h.2]
      rw [hsmul, conjAction_eq_of_smul_eq U_S x A.2 hsmul]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  simp_rw [hinner, ← Finset.smul_sum, smul_smul]
  have hcard : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv : ((Fintype.card H : ℝ)⁻¹ : ℂ) * (Fintype.card H : ℂ) = 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hcard, Complex.ofReal_one]
  rw [hinv, one_smul]
  exact yenOp_eq_sum_transversal U_S x A Quotient.out (fun q => Quotient.out_eq' q)

/-- `yenOp U_S x A` is `G`-invariant under the diagonal conjugation action of `U_S ⊗ U_R`. -/
theorem yenOp_mem_invariantSubalgebra (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    yenOp U_S x A ∈ invariantSubalgebra (diagTensorRep (X := X) U_S) ⊤ := by
  rw [mem_invariantSubalgebra_iff]
  intro k _
  let s : X → G := fun y => (MulAction.exists_smul_eq G x y).choose
  have hs : ∀ y : X, s y • x = y := fun y => (MulAction.exists_smul_eq G x y).choose_spec
  rw [yenOp_eq_sum_orbit U_S x A s hs, map_sum]
  have hterm : ∀ y : X,
      conjAction (diagTensorRep (X := X) U_S) k
        (HilbertTensor.mapL (conjAction U_S (s y) A.1) (canonicalProj y)) =
      HilbertTensor.mapL (conjAction U_S (s (k • y)) A.1) (canonicalProj (k • y)) := by
    intro y
    rw [conjAction_diagTensorRepGen_mapL]
    have hcov : conjAction frameRep k (canonicalProj y) = canonicalProj (k • y) := by
      rw [conjAction_apply_comp, covariant_canonicalProj]
    rw [hcov]
    congr 1
    have hsmul : (k * s y) • x = s (k • y) • x := by rw [mul_smul, hs y, hs (k • y)]
    rw [← conjAction_eq_of_smul_eq U_S x A.2 hsmul]
    change (conjAction U_S k) ((conjAction U_S (s y)) A.1) = (conjAction U_S (k * s y)) A.1
    rw [map_mul]
    rfl
  simp_rw [hterm]
  exact Equiv.sum_comp (MulAction.toPerm k)
    (fun y => HilbertTensor.mapL (conjAction U_S (s y) A.1) (canonicalProj y))

/-- Under `hilbertTensorOpEquivCStarMatrix`, `yenOp U_S x A` is the diagonal block matrix
with `(y, y)` entry `U_S(s(y)) A U_S(s(y))*` for any section `s(y) • x = y`. -/
theorem hilbertTensorOpEquivCStarMatrix_yenOp (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x))
    (s : X → G) (hs : ∀ y : X, s y • x = y) :
    hilbertTensorOpEquivCStarMatrix (yenOp U_S x A) =
      CStarMatrix.ofMatrix
        (Matrix.diagonal fun y : X => conjAction U_S (s y) A.1) := by
  rw [yenOp_eq_sum_orbit U_S x A s hs]
  apply CStarMatrix.ext; intro y z
  rw [hilbertTensorOpEquivCStarMatrix_apply, rightSlice_sum, CStarMatrix.ofMatrix_apply,
    Matrix.diagonal_apply]
  have hproj : ∀ w : X,
      ⟪basisVec y, canonicalProj w (basisVec z)⟫_ℂ = if w = z ∧ y = z then 1 else 0 := by
    intro w
    rw [canonicalProj_apply, inner_smul_right, inner_basisVec_left, basisVec_apply, basisVec_apply]
    by_cases hwz : w = z <;> by_cases hyz : y = z <;> simp [hwz, hyz]
  simp_rw [HilbertTensor.rightSlice_mapL, hproj]
  rw [Finset.sum_eq_single z]
  · by_cases hyz : y = z <;> simp [hyz]
  · intro w _ hwz
    simp [hwz]
  · intro hz; exact absurd (Finset.mem_univ z) hz

/-- Ordered-basis diagonal matrix entry of `yenOp U_S x A` for an indexed family of coset
representatives `g : Fin (Fintype.card X) ↪ G` with `g 0 = 1`. -/
theorem yenOp_matrix_entry {n : ℕ} [NeZero n]
    (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x))
    (g : Fin n ↪ G) (hg_bij : Function.Bijective (fun i : Fin n => g i • x))
    (hg0 : g 0 = 1) (i j : Fin n) :
    HilbertTensor.rightSlice (basisVec (g i • x)) (basisVec (g j • x)) (yenOp U_S x A) =
      if i = j then (if i = 0 then A.1 else conjAction U_S (g i) A.1) else 0 := by
  let e : Fin n ≃ X := Equiv.ofBijective (fun k => g k • x) hg_bij
  have hs : ∀ y : X, g (e.symm y) • x = y := fun y => e.apply_symm_apply y
  have hmat := congr_fun (congr_fun
    (hilbertTensorOpEquivCStarMatrix_yenOp U_S x A (fun y => g (e.symm y)) hs)
    (g i • x)) (g j • x)
  rw [hilbertTensorOpEquivCStarMatrix_apply] at hmat
  change HilbertTensor.rightSlice (basisVec (g i • x)) (basisVec (g j • x)) (yenOp U_S x A) =
    (Matrix.diagonal fun y : X => conjAction U_S (g (e.symm y)) A.1) (g i • x) (g j • x) at hmat
  rw [hmat]
  have heq : (g i • x = g j • x) ↔ i = j := e.injective.eq_iff
  by_cases hij : i = j
  · subst hij
    have hsymm : e.symm (g i • x) = i := e.symm_apply_apply i
    simp only [Matrix.diagonal_apply_eq, hsymm, ↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0; simp [hg0]
    · simp [hi0]
  · have hne : g i • x ≠ g j • x := fun h => hij (heq.mp h)
    simp [Matrix.diagonal_apply_ne _ hne, hij]

private lemma sum_mapL_canonicalProj {K Y : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [Fintype Y] [DecidableEq Y] (A : K →L[ℂ] K) :
    (∑ y : Y, HilbertTensor.mapL A (canonicalProj y)) =
      HilbertTensor.mapL A (1 : l2Space Y →L[ℂ] l2Space Y) := by
  have hsum : (∑ y : Y, HilbertTensor.mapL A (canonicalProj y)) =
      HilbertTensor.mapL A (∑ y : Y, canonicalProj y) := by
    induction (Finset.univ : Finset Y) using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, HilbertTensor.mapL_add_right, ih]
  rw [hsum, sum_canonicalProj]

/-- The relativisation map `yen U_S x : B(H_S)^{G_x} →⋆ₐ[ℂ] (B(H_S) ⊗ B(L²(X)))^G` as a
unit-preserving `⋆`-algebra homomorphism. -/
noncomputable def yen (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X) :
    invariantSubalgebra U_S (MulAction.stabilizer G x) →⋆ₐ[ℂ]
      invariantSubalgebra (diagTensorRep (X := X) U_S) ⊤ where
  toFun A := ⟨yenOp U_S x A, yenOp_mem_invariantSubalgebra U_S x A⟩
  map_one' := by
    apply Subtype.ext
    let s : X → G := fun y => (MulAction.exists_smul_eq G x y).choose
    have hs : ∀ y : X, s y • x = y := fun y => (MulAction.exists_smul_eq G x y).choose_spec
    change yenOp U_S x 1 = 1
    rw [yenOp_eq_sum_orbit U_S x 1 s hs]
    have h1 : ∀ y : X,
        HilbertTensor.mapL (conjAction U_S (s y)
          (1 : invariantSubalgebra U_S (MulAction.stabilizer G x)).1) (canonicalProj y) =
          HilbertTensor.mapL 1 (canonicalProj y) := by
      intro y
      have h1' : (1 : invariantSubalgebra U_S (MulAction.stabilizer G x)).1 = 1 := rfl
      rw [h1', map_one]
    simp_rw [h1]
    rw [sum_mapL_canonicalProj, HilbertTensor.mapL_one_one]
  map_mul' A B := by
    apply Subtype.ext
    let s : X → G := fun y => (MulAction.exists_smul_eq G x y).choose
    have hs : ∀ y : X, s y • x = y := fun y => (MulAction.exists_smul_eq G x y).choose_spec
    change yenOp U_S x (A * B) = yenOp U_S x A * yenOp U_S x B
    rw [yenOp_eq_sum_orbit U_S x (A * B) s hs,
      yenOp_eq_sum_orbit U_S x A s hs, yenOp_eq_sum_orbit U_S x B s hs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single y]
    · rw [← HilbertTensor.mapL_mul, canonicalProj_idem]
      congr 1
      exact map_mul (conjAction U_S (s y)) A.1 B.1
    · intro z _ hzy
      rw [← HilbertTensor.mapL_mul, canonicalProj_mul_of_ne (Ne.symm hzy),
        HilbertTensor.mapL_zero_right]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  map_zero' := by
    apply Subtype.ext
    let s : X → G := fun y => (MulAction.exists_smul_eq G x y).choose
    have hs : ∀ y : X, s y • x = y := fun y => (MulAction.exists_smul_eq G x y).choose_spec
    change yenOp U_S x 0 = 0
    rw [yenOp_eq_sum_orbit U_S x 0 s hs]
    have h0 : ∀ y : X,
        HilbertTensor.mapL (conjAction U_S (s y)
          (0 : invariantSubalgebra U_S (MulAction.stabilizer G x)).1) (canonicalProj y) = 0 := by
      intro y
      have h0' : (0 : invariantSubalgebra U_S (MulAction.stabilizer G x)).1 = 0 := rfl
      rw [h0', map_zero, HilbertTensor.mapL_zero_left]
    simp_rw [h0, Finset.sum_const_zero]
  map_add' A B := by
    apply Subtype.ext
    let s : X → G := fun y => (MulAction.exists_smul_eq G x y).choose
    have hs : ∀ y : X, s y • x = y := fun y => (MulAction.exists_smul_eq G x y).choose_spec
    change yenOp U_S x (A + B) = yenOp U_S x A + yenOp U_S x B
    rw [yenOp_eq_sum_orbit U_S x (A + B) s hs,
      yenOp_eq_sum_orbit U_S x A s hs, yenOp_eq_sum_orbit U_S x B s hs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hadd : (A + B).1 = A.1 + B.1 := rfl
    rw [hadd, map_add, HilbertTensor.mapL_add_left]
  commutes' c := by
    apply Subtype.ext
    let s : X → G := fun y => (MulAction.exists_smul_eq G x y).choose
    have hs : ∀ y : X, s y • x = y := fun y => (MulAction.exists_smul_eq G x y).choose_spec
    let S_dom := invariantSubalgebra U_S (MulAction.stabilizer G x)
    let B_cod := HilbertTensor ℂ H_S (l2Space X) →L[ℂ] HilbertTensor ℂ H_S (l2Space X)
    change yenOp U_S x (algebraMap ℂ S_dom c) = algebraMap ℂ B_cod c
    rw [yenOp_eq_sum_orbit U_S x (algebraMap ℂ S_dom c) s hs]
    have h1 : ∀ y : X,
        HilbertTensor.mapL (conjAction U_S (s y) (algebraMap ℂ S_dom c).1) (canonicalProj y) =
          c • HilbertTensor.mapL 1 (canonicalProj y) := by
      intro y
      have halg : (algebraMap ℂ S_dom c).1 = c • (1 : H_S →L[ℂ] H_S) := by
        rw [Algebra.algebraMap_eq_smul_one]; rfl
      rw [halg, map_smul, map_one, HilbertTensor.mapL_smul_left]
    simp_rw [h1, ← Finset.smul_sum]
    rw [sum_mapL_canonicalProj, HilbertTensor.mapL_one_one, Algebra.algebraMap_eq_smul_one]
  map_star' A := by
    apply Subtype.ext
    let s : X → G := fun y => (MulAction.exists_smul_eq G x y).choose
    have hs : ∀ y : X, s y • x = y := fun y => (MulAction.exists_smul_eq G x y).choose_spec
    change yenOp U_S x (star A) = star (yenOp U_S x A)
    rw [yenOp_eq_sum_orbit U_S x (star A) s hs,
      yenOp_eq_sum_orbit U_S x A s hs, star_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hproj_sa : star (canonicalProj y) = canonicalProj y :=
      (isSelfAdjoint_pureProj (basisVec y)).star_eq
    have hstar : (star A).1 = star A.1 := rfl
    rw [hstar, HilbertTensor.star_mapL, hproj_sa, map_star]

@[simp]
theorem yen_coe (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    (yen U_S x A).1 = yenOp U_S x A := rfl

/-- Left-inverse property of `rightSlice δ_x δ_x` on `yenOp U_S x A`:
`(id ⊗ ω_{δ_x, δ_x})(yen_x(A)) = A`. -/
@[simp]
theorem rightSlice_basisVec_yenOp (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    HilbertTensor.rightSlice (basisVec x) (basisVec x) (yenOp U_S x A) = A.1 := by
  let s : X → G := fun y => if y = x then 1 else (MulAction.exists_smul_eq G x y).choose
  have hs : ∀ y : X, s y • x = y := fun y => by
    dsimp only [s]
    split_ifs with hy
    · subst hy; simp
    · exact (MulAction.exists_smul_eq G x y).choose_spec
  have hmat := congr_fun (congr_fun
    (hilbertTensorOpEquivCStarMatrix_yenOp U_S x A s hs) x) x
  rw [hilbertTensorOpEquivCStarMatrix_apply] at hmat
  change HilbertTensor.rightSlice (basisVec x) (basisVec x) (yenOp U_S x A) =
    (Matrix.diagonal fun y : X => conjAction U_S (s y) A.1) x x at hmat
  rw [hmat]
  simp [s]

/-- The relativisation map `yen U_S x` is injective. -/
theorem yen_injective (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X) :
    Function.Injective (yen U_S x) := by
  intro A B hAB
  apply Subtype.ext
  have h1 := rightSlice_basisVec_yenOp U_S x A
  have h2 := rightSlice_basisVec_yenOp U_S x B
  rw [← h1, ← h2]
  have hAB' : (yen U_S x A).1 = (yen U_S x B).1 := congr_arg Subtype.val hAB
  rw [yen_coe, yen_coe] at hAB'
  rw [hAB']

/-- The relativisation map `yen U_S x` is an isometric `C*`-algebra homomorphism. -/
theorem yen_isometry (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    ‖yen U_S x A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (yen U_S x) (yen_injective U_S x) A

/-- The relativisation map `yen U_S x` preserves and reflects the `C*`-algebra order. -/
theorem yen_le_iff (U_S : G →* unitary (H_S →L[ℂ] H_S)) (x : X)
    (A B : invariantSubalgebra U_S (MulAction.stabilizer G x)) :
    yen U_S x A ≤ yen U_S x B ↔ A ≤ B :=
  NonUnitalStarAlgHom.map_le_map_iff (yen U_S x) (yen_injective U_S x)

end RelativisationMap

/-! ### Covariant POVMs and Unitary Conjugation of Invariant Subalgebras -/

section CovariantPOVMRelativisation

/-- A POVM `E : X → B(H_R)` is `G`-covariant with respect to `U_R : G →* U(B(H_R))` if
`U_R(g) E(y) U_R(g)* = E(g • y)` for all `g ∈ G` and `y ∈ X`. -/
def IsCovariantPOVM {G X H_R : Type*} [Group G] [MulAction G X] [Fintype X]
    [NormedAddCommGroup H_R] [InnerProductSpace ℂ H_R] [CompleteSpace H_R]
    (U_R : G →* unitary (H_R →L[ℂ] H_R)) (E : X → (H_R →L[ℂ] H_R)) : Prop :=
  IsPOVM E ∧ ∀ (g : G) (y : X), conjAction U_R g (E y) = E (g • y)

theorem isCovariantPOVM_def {G X H_R : Type*} [Group G] [MulAction G X] [Fintype X]
    [NormedAddCommGroup H_R] [InnerProductSpace ℂ H_R] [CompleteSpace H_R]
    (U_R : G →* unitary (H_R →L[ℂ] H_R)) (E : X → (H_R →L[ℂ] H_R)) :
    IsCovariantPOVM U_R E ↔
      IsPOVM E ∧ ∀ (g : G) (y : X), conjAction U_R g (E y) = E (g • y) := Iff.rfl

/-- The canonical PVM `P` on `L²(X)` is a `G`-covariant POVM with respect to `frameRep`. -/
theorem isCovariantPOVM_canonicalProj {G X : Type*} [Group G] [MulAction G X]
    [Fintype X] [DecidableEq X] :
    IsCovariantPOVM (frameRep (G := G) (X := X)) canonicalProj :=
  ⟨isPVM_canonicalProj.isPOVM, fun g y => covariant_canonicalProj g y⟩

end CovariantPOVMRelativisation

/-- Unitary conjugation by `W` induces a unital `⋆`-algebra isomorphism `B(K)^{H₁} ≃⋆ₐ[ℂ] B(K)^{H₂}`
whenever `W U₁(H₁) W* = U₂(H₂)` as sets of unitaries. -/
noncomputable def conjUnitaryEquivInvariant {G K : Type*} [Group G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U₁ U₂ : G →* unitary (K →L[ℂ] K)) (H₁ H₂ : Subgroup G) (W : unitary (K →L[ℂ] K))
    (h₁₂ : ∀ h₂ ∈ H₂, ∃ h₁ ∈ H₁, W.1 * (U₁ h₁).1 * star W.1 = (U₂ h₂).1)
    (h₂₁ : ∀ h₁ ∈ H₁, ∃ h₂ ∈ H₂, W.1 * (U₁ h₁).1 * star W.1 = (U₂ h₂).1) :
    invariantSubalgebra U₁ H₁ ≃⋆ₐ[ℂ] invariantSubalgebra U₂ H₂ :=
  let φ := Unitary.conjStarAlgAut ℂ (K →L[ℂ] K) W
  { toFun := fun T => ⟨φ T.1, by
      rw [mem_invariantSubalgebra_iff]
      intro h₂ hh₂
      obtain ⟨h₁, hh₁, hW⟩ := h₁₂ h₂ hh₂
      have hT : (U₁ h₁).1 * T.1 * star (U₁ h₁).1 = T.1 := T.2 h₁ hh₁
      have h1 : (U₂ h₂).1 = φ (U₁ h₁).1 := by
        change (U₂ h₂).1 = W.1 * (U₁ h₁).1 * star W.1; exact hW.symm
      rw [conjAction_apply, h1, ← map_star φ, ← map_mul φ, ← map_mul φ, hT]⟩
    invFun := fun S => ⟨φ.symm S.1, by
      rw [mem_invariantSubalgebra_iff]
      intro h₁ hh₁
      obtain ⟨h₂, hh₂, hW⟩ := h₂₁ h₁ hh₁
      have hS : (U₂ h₂).1 * S.1 * star (U₂ h₂).1 = S.1 := S.2 h₂ hh₂
      have h1 : (U₁ h₁).1 = φ.symm (U₂ h₂).1 := by
        have hW' : φ (U₁ h₁).1 = (U₂ h₂).1 := by
          change W.1 * (U₁ h₁).1 * star W.1 = (U₂ h₂).1; exact hW
        rw [← hW', φ.symm_apply_apply]
      rw [conjAction_apply, h1, ← map_star φ.symm, ← map_mul φ.symm, ← map_mul φ.symm, hS]⟩
    left_inv := fun T => Subtype.ext (φ.symm_apply_apply T.1)
    right_inv := fun S => Subtype.ext (φ.apply_symm_apply S.1)
    map_mul' := fun T₁ T₂ => Subtype.ext (map_mul φ T₁.1 T₂.1)
    map_add' := fun T₁ T₂ => Subtype.ext (map_add φ T₁.1 T₂.1)
    map_smul' := fun c T => Subtype.ext (map_smul φ c T.1)
    map_star' := fun T => Subtype.ext (map_star φ T.1) }

@[simp]
theorem conjUnitaryEquivInvariant_apply {G K : Type*} [Group G]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U₁ U₂ : G →* unitary (K →L[ℂ] K)) (H₁ H₂ : Subgroup G) (W : unitary (K →L[ℂ] K))
    (h₁₂ : ∀ h₂ ∈ H₂, ∃ h₁ ∈ H₁, W.1 * (U₁ h₁).1 * star W.1 = (U₂ h₂).1)
    (h₂₁ : ∀ h₁ ∈ H₁, ∃ h₂ ∈ H₂, W.1 * (U₁ h₁).1 * star W.1 = (U₂ h₂).1)
    (T : invariantSubalgebra U₁ H₁) :
    (conjUnitaryEquivInvariant U₁ U₂ H₁ H₂ W h₁₂ h₂₁ T).1 = W.1 * T.1 * star W.1 := by
  unfold conjUnitaryEquivInvariant; rfl

end Papers.arxiv_2302_05354
