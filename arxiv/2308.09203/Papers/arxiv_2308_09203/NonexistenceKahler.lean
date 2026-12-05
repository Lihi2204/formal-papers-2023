module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhirayr Avetisyan, Abigail Brauer,
   Oderico-Benjamin Buran, Jimmy Morentin, Tianyi Wang, "Invariant Geometric Structures on
   Almost Abelian Lie Groups", arXiv:2308.09203, https://arxiv.org/abs/2308.09203. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09203.ExponentialAndCenter
public import Papers.arxiv_2308_09203.InvariantHermitian
public import Papers.arxiv_2308_09203.NonexistenceKahlerProofI

import TauCeti.Geometry.Lie.Tangent.RestrictScalars

/-!
# Nonexistence of Invariant Kähler Metrics on Simply Connected Complex Almost Abelian Lie Groups

Formalization under standard Lean axioms of the second proof (complexified Lie algebra and
Chevalley–Eilenberg cocycle) of the nonexistence of left-invariant Kähler metrics on simply
connected complex almost Abelian Lie groups (supplementing Proof I in
`Papers.«arxiv-2308.09203».NonexistenceKahlerProofI`), the general Abelianity theorem for
arbitrary complex Lie groups admitting a left- or right-invariant Kähler metric, the nonexistence
of right-invariant Kähler metrics via group inversion pullback, and the Abelian sharpness witness
at $\aleph = 0$.

## Main declarations

* **Proof II (complexified Lie algebra and Chevalley–Eilenberg cocycle)**:
  `Papers.«arxiv-2308.09203».lie_ofComplexManifold_right`,
  `Papers.«arxiv-2308.09203».lie_ofComplexManifold_left`,
  `Papers.«arxiv-2308.09203».lie_holomorphicPart_antiholomorphicPart`,
  `Papers.«arxiv-2308.09203».lie_holomorphicPart_holomorphicPart`,
  `Papers.«arxiv-2308.09203».lie_antiholomorphicPart_antiholomorphicPart`,
  `Papers.«arxiv-2308.09203».baseChange_bilinFormAt_lie_holomorphicPart_eq_zero`,
  `Papers.«arxiv-2308.09203».baseChange_bilinFormAt_lie_antiholomorphicPart_eq_zero`,
  `Papers.«arxiv-2308.09203».isLieAbelian_groupLieAlgebra_of_isLeftInvariant_isKahler`,
  `Papers.«arxiv-2308.09203».isLieAbelian_complexGroupLieAlgebra_of_isLeftInvariant_isKahler`,
  `Papers.«arxiv-2308.09203».isLieAbelian_leftInvariantDerivation_of_isLeftInvariant_isKahler`,
  `Papers.«arxiv-2308.09203».not_exists_isLeftInvariant_isKahler_proofII`,
  `Papers.«arxiv-2308.09203».not_exists_isLeftInvariant_isKahler`.
* **Right-invariant nonexistence and Abelian sharpness**:
  `Papers.«arxiv-2308.09203».HermitianMetric.IsRightInvariant.isLeftInvariant_mpullback_inv`,
  `Papers.«arxiv-2308.09203».HermitianMetric.IsKahler.mpullback`,
  `Papers.«arxiv-2308.09203».isLieAbelian_groupLieAlgebra_of_isRightInvariant_isKahler`,
  `Papers.«arxiv-2308.09203».not_exists_isRightInvariant_isKahler`,
  `Papers.«arxiv-2308.09203».not_isAlmostAbelianMult_zero`,
  `Papers.«arxiv-2308.09203».isRightInvariant_hermitianMetricOfConstPosDef_zero`,
  `Papers.«arxiv-2308.09203».isKahler_hermitianMetricOfConstPosDef_zero`,
  `Papers.«arxiv-2308.09203».exists_isLeftInvariant_isKahler_iff`,
  `Papers.«arxiv-2308.09203».exists_isRightInvariant_isKahler_iff`.

## Source correspondence

Corresponds to `arXiv:2308.09203v1`, Section 1 (lines 179–181) and Section 4 (lines 555–800):
* Theorem 1.1 (lines 179–181 and 556–558): nonexistence of
  left-invariant Kähler metrics on simply connected complex almost Abelian Lie groups (Proof I in
  `Papers.«arxiv-2308.09203».NonexistenceKahlerProofI`, Proof II here).
* Proof II of Theorem 1.1 (lines 727–786): complexified frame brackets, Chevalley–Eilenberg
  `2`-cocycle bidegree vanishing, and specialization to $\{V_1, \dots, V_d, e_0\}$.
* Theorem 4.2 (lines 793–799): nonexistence of right-invariant Kähler metrics on simply connected
  complex almost Abelian Lie groups.

## Formalization notes

See `README.md#formalization-notes` for details on the Proof I skew-Hermitian sign discrepancy
and wedge-factor typo in `arXiv:2308.09203v1`, formalized in
`Papers.«arxiv-2308.09203».NonexistenceKahlerProofI`.
-/

public section

open Bundle ContinuousLinearMap Function Manifold
open scoped ComplexConjugate ComplexOrder ContDiff Manifold Matrix Matrix.Norms.Operator
open scoped TensorProduct Topology TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2308_09203

/-! ### 2. Proof II: Complexified Lie Algebra and Chevalley–Eilenberg Cocycle -/

section GeneralComplexLieGroup

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℂ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private theorem transport_restrictScalarsLieEquiv_eq_ofComplexManifold
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
    (TauCeti.AlmostComplexStructure.ofRestrictScalars (GroupLieAlgebra 𝓘(ℂ, E) G)).transport
        (TauCeti.Lie.restrictScalarsLieEquiv ℝ (A := ℂ) (E := E) (G := G)).toRealLinearEquiv X =
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G 1 X := by
  rw [TauCeti.AlmostComplexStructure.transport_apply,
    LieEquiv.toRealLinearEquiv_symm_apply, LieEquiv.toRealLinearEquiv_apply,
    TauCeti.Lie.restrictScalarsLieEquiv_symm_apply,
    TauCeti.Lie.restrictScalarsLieEquiv_apply,
    TauCeti.AlmostComplexStructure.ofRestrictScalars_apply]
  dsimp only
  rw [TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]
  simp [TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_apply,
    TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_symm_apply]
  rfl

/-- On the real Lie algebra `GroupLieAlgebra 𝓘(ℝ, E) G` of any complex Lie group `G`, the Lie
bracket is `J₁`-linear in its second argument under standard Lean axioms. -/
theorem lie_ofComplexManifold_right (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) :
    ⁅X, TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G 1 Y⁆ =
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G 1 ⁅X, Y⁆ := by
  rw [← transport_restrictScalarsLieEquiv_eq_ofComplexManifold Y,
    ← transport_restrictScalarsLieEquiv_eq_ofComplexManifold ⁅X, Y⁆]
  exact LieEquiv.transport_ofRestrictScalars_lie_right
    (TauCeti.Lie.restrictScalarsLieEquiv ℝ (A := ℂ) (E := E) (G := G)) X Y

/-- On the real Lie algebra `GroupLieAlgebra 𝓘(ℝ, E) G` of any complex Lie group `G`, the Lie
bracket is `J₁`-linear in its first argument under standard Lean axioms. -/
theorem lie_ofComplexManifold_left (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) :
    ⁅TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G 1 X, Y⁆ =
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G 1 ⁅X, Y⁆ := by
  rw [← transport_restrictScalarsLieEquiv_eq_ofComplexManifold X,
    ← transport_restrictScalarsLieEquiv_eq_ofComplexManifold ⁅X, Y⁆]
  exact LieEquiv.transport_ofRestrictScalars_lie_left
    (TauCeti.Lie.restrictScalarsLieEquiv ℝ (A := ℂ) (E := E) (G := G)) X Y

/-- In the complexified Lie algebra `ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G`, the `(1, 0)`-part of any
`X` commutes with the `(0, 1)`-part of any `Y` (`[X^{(1,0)}, Y^{(0,1)}] = 0`) under standard Lean
axioms. -/
theorem lie_holomorphicPart_antiholomorphicPart (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) :
    let J₁ := (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt
      (1 : G)
    ⁅J₁.holomorphicPart X, J₁.antiholomorphicPart Y⁆ = 0 := by
  intro J₁
  have hJ : ∀ Z : GroupLieAlgebra 𝓘(ℝ, E) G,
      J₁ Z = TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G 1 Z :=
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt_apply 1
  rw [TauCeti.AlmostComplexStructure.holomorphicPart_apply,
    TauCeti.AlmostComplexStructure.antiholomorphicPart_apply, smul_lie, lie_smul, sub_lie,
    lie_add, lie_add, smul_lie, lie_smul, lie_smul, smul_lie]
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hJ, lie_ofComplexManifold_left,
    lie_ofComplexManifold_right]
  simp only [← hJ, J₁.apply_apply, TensorProduct.tmul_neg, smul_neg,
    smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  abel_nf
  simp

/-- In `ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G`, `[X^{(0,1)}, Y^{(1,0)}] = 0` under standard Lean
axioms. -/
theorem lie_antiholomorphicPart_holomorphicPart (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) :
    let J₁ := (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt
      (1 : G)
    ⁅J₁.antiholomorphicPart X, J₁.holomorphicPart Y⁆ = 0 := by
  intro J₁
  rw [← lie_skew (J₁.antiholomorphicPart X) (J₁.holomorphicPart Y),
    lie_holomorphicPart_antiholomorphicPart, neg_zero]

/-- In `ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G`, `[X^{(1,0)}, Y^{(1,0)}] = [X, Y]^{(1,0)}` under
standard Lean axioms. -/
theorem lie_holomorphicPart_holomorphicPart (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) :
    let J₁ := (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt
      (1 : G)
    ⁅J₁.holomorphicPart X, J₁.holomorphicPart Y⁆ = J₁.holomorphicPart ⁅X, Y⁆ := by
  intro J₁
  have hJ : ∀ Z : GroupLieAlgebra 𝓘(ℝ, E) G,
      J₁ Z = TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G 1 Z :=
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt_apply 1
  rw [TauCeti.AlmostComplexStructure.holomorphicPart_apply,
    TauCeti.AlmostComplexStructure.holomorphicPart_apply,
    TauCeti.AlmostComplexStructure.holomorphicPart_apply, smul_lie, lie_smul, sub_lie, lie_sub,
    lie_sub, smul_lie, lie_smul, lie_smul, smul_lie]
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hJ, lie_ofComplexManifold_left,
    lie_ofComplexManifold_right]
  simp only [← hJ, J₁.apply_apply, TensorProduct.tmul_neg, smul_neg,
    smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  module

/-- In `ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G`, `[X^{(0,1)}, Y^{(0,1)}] = [X, Y]^{(0,1)}` under
standard Lean axioms. -/
theorem lie_antiholomorphicPart_antiholomorphicPart (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) :
    let J₁ := (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt
      (1 : G)
    ⁅J₁.antiholomorphicPart X, J₁.antiholomorphicPart Y⁆ = J₁.antiholomorphicPart ⁅X, Y⁆ := by
  intro J₁
  have hJ : ∀ Z : GroupLieAlgebra 𝓘(ℝ, E) G,
      J₁ Z = TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G 1 Z :=
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt_apply 1
  rw [TauCeti.AlmostComplexStructure.antiholomorphicPart_apply,
    TauCeti.AlmostComplexStructure.antiholomorphicPart_apply,
    TauCeti.AlmostComplexStructure.antiholomorphicPart_apply, smul_lie, lie_smul, add_lie,
    lie_add, lie_add, smul_lie, lie_smul, lie_smul, smul_lie]
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hJ, lie_ofComplexManifold_left,
    lie_ofComplexManifold_right]
  simp only [← hJ, J₁.apply_apply, TensorProduct.tmul_neg, smul_neg,
    smul_smul, Complex.I_mul_I, neg_one_smul]
  module

omit [CompleteSpace E] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- Bidegree `(2, 0)` vanishing $\omega_{\mathbb{C}}(X^{(1,0)}, Y^{(1,0)}) = 0$ of the complexified
fundamental `2`-form at the identity under standard Lean axioms. -/
theorem baseChange_bilinFormAt_holomorphicPart_holomorphicPart (h : HermitianMetric E G)
    (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) :
    let J₁ := (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt
      (1 : G)
    (h.fundamentalForm.bilinFormAt 1).baseChange ℂ
      (J₁.holomorphicPart X) (J₁.holomorphicPart Y) = 0 := by
  intro J₁
  have hJ : ∀ Z : GroupLieAlgebra 𝓘(ℝ, E) G,
      J₁ Z = TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G 1 Z :=
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt_apply 1
  have hinv := TauCeti.SmoothTwoForm.invariant_iff.mp
    (TauCeti.SmoothTwoForm.isRealOneOne_iff.mp h.isHermitian_fundamentalForm.isRealOneOne) (1 : G)
  have hJJ : h.fundamentalForm.bilinFormAt 1 (J₁ X) (J₁ Y) =
      h.fundamentalForm.bilinFormAt 1 X Y := by
    simp only [TauCeti.SmoothForm.bilinFormAt_apply, hJ, hinv X Y]
  have hskewJ : h.fundamentalForm.bilinFormAt 1 (J₁ X) Y =
      -h.fundamentalForm.bilinFormAt 1 X (J₁ Y) := by
    have h1 := hinv X (J₁ Y)
    rw [← hJ, ← hJ, J₁.apply_apply, TauCeti.SmoothBundleForm.eval₂_neg_right] at h1
    simp only [TauCeti.SmoothForm.bilinFormAt_apply]
    linarith
  rw [TauCeti.AlmostComplexStructure.holomorphicPart_apply,
    TauCeti.AlmostComplexStructure.holomorphicPart_apply]
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.BilinForm.baseChange_tmul, one_mul, Algebra.smul_def, Algebra.algebraMap_self,
    RingHom.id_apply, Complex.coe_algebraMap, hJJ, hskewJ, Complex.ofReal_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

omit [CompleteSpace E] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- Bidegree `(0, 2)` vanishing $\omega_{\mathbb{C}}(X^{(0,1)}, Y^{(0,1)}) = 0$ of the complexified
fundamental `2`-form at the identity under standard Lean axioms. -/
theorem baseChange_bilinFormAt_antiholomorphicPart_antiholomorphicPart (h : HermitianMetric E G)
    (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) :
    let J₁ := (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt
      (1 : G)
    (h.fundamentalForm.bilinFormAt 1).baseChange ℂ
      (J₁.antiholomorphicPart X) (J₁.antiholomorphicPart Y) = 0 := by
  intro J₁
  have hJ : ∀ Z : GroupLieAlgebra 𝓘(ℝ, E) G,
      J₁ Z = TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G 1 Z :=
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt_apply 1
  have hinv := TauCeti.SmoothTwoForm.invariant_iff.mp
    (TauCeti.SmoothTwoForm.isRealOneOne_iff.mp h.isHermitian_fundamentalForm.isRealOneOne) (1 : G)
  have hJJ : h.fundamentalForm.bilinFormAt 1 (J₁ X) (J₁ Y) =
      h.fundamentalForm.bilinFormAt 1 X Y := by
    simp only [TauCeti.SmoothForm.bilinFormAt_apply, hJ, hinv X Y]
  have hskewJ : h.fundamentalForm.bilinFormAt 1 (J₁ X) Y =
      -h.fundamentalForm.bilinFormAt 1 X (J₁ Y) := by
    have h1 := hinv X (J₁ Y)
    rw [← hJ, ← hJ, J₁.apply_apply, TauCeti.SmoothBundleForm.eval₂_neg_right] at h1
    simp only [TauCeti.SmoothForm.bilinFormAt_apply]
    linarith
  rw [TauCeti.AlmostComplexStructure.antiholomorphicPart_apply,
    TauCeti.AlmostComplexStructure.antiholomorphicPart_apply]
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.BilinForm.baseChange_tmul, one_mul, Algebra.smul_def, Algebra.algebraMap_self,
    RingHom.id_apply, Complex.coe_algebraMap, hJJ, hskewJ, Complex.ofReal_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem isLieTwoCocycle_bilinFormAt_of_isLeftInvariant_isKahler
    {h : HermitianMetric E G} (hinv : h.IsLeftInvariant) (hk : h.IsKahler) :
    (h.fundamentalForm.bilinFormAt 1).IsLieTwoCocycle := by
  rw [LinearMap.BilinForm.isLieTwoCocycle_iff]
  intro X Y Z
  have hL : h.fundamentalForm.IsLeftInvariant :=
    (h.isLeftInvariant_iff_fundamentalForm).mp hinv
  have hclosed : TauCeti.mextDeriv h.fundamentalForm.1 1
      ![mulInvariantVectorField X 1, mulInvariantVectorField Y 1,
        mulInvariantVectorField Z 1] = 0 := by
    rw [(TauCeti.SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).mp
      (h.isKahler_iff.mp hk) 1]
    rfl
  have hmdiff : ∀ W : GroupLieAlgebra 𝓘(ℝ, E) G,
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
        (fun y : G ↦ (mulInvariantVectorField W y : TangentBundle 𝓘(ℝ, E) G)) 1 :=
    fun W ↦ mdifferentiableAt_mulInvariantVectorField W
  rw [TauCeti.SmoothForm.mextDeriv_apply_two (hmdiff X) (hmdiff Y) (hmdiff Z)] at hclosed
  have hconst : ∀ A B : GroupLieAlgebra 𝓘(ℝ, E) G,
      (fun y : G ↦ h.fundamentalForm.1 y
        ![mulInvariantVectorField A y, mulInvariantVectorField B y]) =
        fun _ : G ↦ h.fundamentalForm.bilinFormAt 1 A B := fun A B ↦ by
    funext y
    rw [← TauCeti.SmoothBundleForm.eval₂_apply, hL.eval₂_mulInvariantVectorField]
  have hbr : ∀ A B : GroupLieAlgebra 𝓘(ℝ, E) G,
      VectorField.mlieBracket 𝓘(ℝ, E) (mulInvariantVectorField A) (mulInvariantVectorField B) 1 =
        mulInvariantVectorField ⁅A, B⁆ 1 := fun A B ↦ by
    rw [GroupLieAlgebra.bracket_def, mulInvariantVectorField_one]
  rw [hconst Y Z, hconst X Z, hconst X Y, mvfderiv_const, mvfderiv_const, mvfderiv_const,
    zero_apply, zero_apply, zero_apply, hbr X Y, hbr X Z, hbr Y Z, congrFun (hconst ⁅X, Y⁆ Z) 1,
    congrFun (hconst ⁅X, Z⁆ Y) 1, congrFun (hconst ⁅Y, Z⁆ X) 1, ← lie_skew X Z, map_neg,
    LinearMap.neg_apply] at hclosed
  linarith

/-- Complexified Chevalley–Eilenberg `2`-cocycle property on
`ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G` for a left-invariant Kähler metric under standard Lean
axioms. -/
theorem isLieTwoCocycle_baseChange_bilinFormAt {h : HermitianMetric E G}
    (hinv : h.IsLeftInvariant) (hk : h.IsKahler) :
    ((h.fundamentalForm.bilinFormAt 1).baseChange ℂ).IsLieTwoCocycle := by
  have hcocycle := LinearMap.BilinForm.isLieTwoCocycle_iff.mp
    (isLieTwoCocycle_bilinFormAt_of_isLeftInvariant_isKahler hinv hk)
  rw [LinearMap.BilinForm.isLieTwoCocycle_iff]
  intro U V W
  refine TensorProduct.inductionOn U ?_ ?_
  · intro a X
    refine TensorProduct.inductionOn V ?_ ?_
    · intro b Y
      refine TensorProduct.inductionOn W ?_ ?_
      · intro c Z
        simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.BilinForm.baseChange_tmul,
          Algebra.smul_def, Complex.coe_algebraMap]
        have hR : ((h.fundamentalForm.bilinFormAt 1 ⁅X, Y⁆ Z +
            h.fundamentalForm.bilinFormAt 1 ⁅Y, Z⁆ X +
            h.fundamentalForm.bilinFormAt 1 ⁅Z, X⁆ Y : ℝ) : ℂ) = 0 := by
          exact_mod_cast hcocycle X Y Z
        push_cast at hR
        linear_combination (a * b * c) * hR
      · intro w₁ w₂ hw₁ hw₂
        simp only [lie_add, add_lie, map_add, LinearMap.add_apply]
        linear_combination hw₁ + hw₂
    · intro v₁ v₂ hv₁ hv₂
      simp only [lie_add, add_lie, map_add, LinearMap.add_apply]
      linear_combination hv₁ + hv₂
  · intro u₁ u₂ hu₁ hu₂
    simp only [lie_add, add_lie, map_add, LinearMap.add_apply]
    linear_combination hu₁ + hu₂

/-- Bidegree `(3, 0)` Chevalley–Eilenberg vanishing:
$\sum_{\mathrm{cyc}} \omega_{\mathbb{C}}([X^{(1,0)}, Y^{(1,0)}], Z^{(1,0)}) = 0$ for every
`HermitianMetric` under standard Lean axioms. -/
theorem baseChange_bilinFormAt_three_zero_eq_zero (h : HermitianMetric E G)
    (X Y Z : GroupLieAlgebra 𝓘(ℝ, E) G) :
    let J₁ := (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt
      (1 : G)
    let ωC := (h.fundamentalForm.bilinFormAt 1).baseChange ℂ
    ωC ⁅J₁.holomorphicPart X, J₁.holomorphicPart Y⁆ (J₁.holomorphicPart Z) +
      ωC ⁅J₁.holomorphicPart Y, J₁.holomorphicPart Z⁆ (J₁.holomorphicPart X) +
      ωC ⁅J₁.holomorphicPart Z, J₁.holomorphicPart X⁆ (J₁.holomorphicPart Y) = 0 := by
  intro J₁ ωC
  dsimp only [ωC]
  rw [lie_holomorphicPart_holomorphicPart, lie_holomorphicPart_holomorphicPart,
    lie_holomorphicPart_holomorphicPart, baseChange_bilinFormAt_holomorphicPart_holomorphicPart,
    baseChange_bilinFormAt_holomorphicPart_holomorphicPart,
    baseChange_bilinFormAt_holomorphicPart_holomorphicPart, add_zero, add_zero]

/-- Bidegree `(0, 3)` Chevalley–Eilenberg vanishing:
$\sum_{\mathrm{cyc}} \omega_{\mathbb{C}}([X^{(0,1)}, Y^{(0,1)}], Z^{(0,1)}) = 0$ for every
`HermitianMetric` under standard Lean axioms. -/
theorem baseChange_bilinFormAt_zero_three_eq_zero (h : HermitianMetric E G)
    (X Y Z : GroupLieAlgebra 𝓘(ℝ, E) G) :
    let J₁ := (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt
      (1 : G)
    let ωC := (h.fundamentalForm.bilinFormAt 1).baseChange ℂ
    ωC ⁅J₁.antiholomorphicPart X, J₁.antiholomorphicPart Y⁆ (J₁.antiholomorphicPart Z) +
      ωC ⁅J₁.antiholomorphicPart Y, J₁.antiholomorphicPart Z⁆ (J₁.antiholomorphicPart X) +
      ωC ⁅J₁.antiholomorphicPart Z, J₁.antiholomorphicPart X⁆ (J₁.antiholomorphicPart Y) = 0 := by
  intro J₁ ωC
  dsimp only [ωC]
  rw [lie_antiholomorphicPart_antiholomorphicPart, lie_antiholomorphicPart_antiholomorphicPart,
    lie_antiholomorphicPart_antiholomorphicPart,
    baseChange_bilinFormAt_antiholomorphicPart_antiholomorphicPart,
    baseChange_bilinFormAt_antiholomorphicPart_antiholomorphicPart,
    baseChange_bilinFormAt_antiholomorphicPart_antiholomorphicPart, add_zero, add_zero]

/-- Bidegree `(2, 1)` Chevalley–Eilenberg reduction
$\omega_{\mathbb{C}}([X^{(1,0)}, Y^{(1,0)}], Z^{(0,1)}) = 0$ for a left-invariant Kähler metric
under standard Lean axioms. -/
theorem baseChange_bilinFormAt_lie_holomorphicPart_eq_zero {h : HermitianMetric E G}
    (hinv : h.IsLeftInvariant) (hk : h.IsKahler) (X Y Z : GroupLieAlgebra 𝓘(ℝ, E) G) :
    let J₁ := (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt
      (1 : G)
    (h.fundamentalForm.bilinFormAt 1).baseChange ℂ
      ⁅J₁.holomorphicPart X, J₁.holomorphicPart Y⁆ (J₁.antiholomorphicPart Z) = 0 := by
  intro J₁
  have hcoc := LinearMap.BilinForm.isLieTwoCocycle_iff.mp
    (isLieTwoCocycle_baseChange_bilinFormAt hinv hk)
    (J₁.antiholomorphicPart Z) (J₁.holomorphicPart X) (J₁.holomorphicPart Y)
  rw [lie_antiholomorphicPart_holomorphicPart, lie_holomorphicPart_antiholomorphicPart] at hcoc
  simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero] at hcoc
  exact hcoc

/-- Bidegree `(1, 2)` Chevalley–Eilenberg reduction
$\omega_{\mathbb{C}}([X^{(0,1)}, Y^{(0,1)}], Z^{(1,0)}) = 0$ for a left-invariant Kähler metric
under standard Lean axioms. -/
theorem baseChange_bilinFormAt_lie_antiholomorphicPart_eq_zero {h : HermitianMetric E G}
    (hinv : h.IsLeftInvariant) (hk : h.IsKahler) (X Y Z : GroupLieAlgebra 𝓘(ℝ, E) G) :
    let J₁ := (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt
      (1 : G)
    (h.fundamentalForm.bilinFormAt 1).baseChange ℂ
      ⁅J₁.antiholomorphicPart X, J₁.antiholomorphicPart Y⁆ (J₁.holomorphicPart Z) = 0 := by
  intro J₁
  have hcoc := LinearMap.BilinForm.isLieTwoCocycle_iff.mp
    (isLieTwoCocycle_baseChange_bilinFormAt hinv hk)
    (J₁.antiholomorphicPart X) (J₁.antiholomorphicPart Y) (J₁.holomorphicPart Z)
  rw [lie_antiholomorphicPart_holomorphicPart, lie_holomorphicPart_antiholomorphicPart] at hcoc
  simp only [map_zero, LinearMap.zero_apply, add_zero] at hcoc
  exact hcoc

/-- Any complex Lie group `G` admitting a left-invariant Kähler metric has Lie-Abelian real tangent
Lie algebra `GroupLieAlgebra 𝓘(ℝ, E) G` under standard Lean axioms. -/
theorem isLieAbelian_groupLieAlgebra_of_isLeftInvariant_isKahler {h : HermitianMetric E G}
    (hinv : h.IsLeftInvariant) (hk : h.IsKahler) :
    IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, E) G) := by
  refine ⟨fun X Y ↦ ?_⟩
  let J₁ := (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G).almostComplexStructureAt
    (1 : G)
  let ωC := (h.fundamentalForm.bilinFormAt 1).baseChange ℂ
  have hpair_zero : ∀ Z : GroupLieAlgebra 𝓘(ℝ, E) G,
      h.fundamentalForm.bilinFormAt 1 ⁅X, Y⁆ Z = 0 := fun Z ↦ by
    have h1 : ωC (J₁.holomorphicPart ⁅X, Y⁆) ((1 : ℂ) ⊗ₜ[ℝ] Z) = 0 := by
      rw [← J₁.holomorphicPart_add_antiholomorphicPart Z, map_add]
      have h10 := baseChange_bilinFormAt_holomorphicPart_holomorphicPart h ⁅X, Y⁆ Z
      have h01 := baseChange_bilinFormAt_lie_holomorphicPart_eq_zero hinv hk X Y Z
      dsimp only at h10 h01
      rw [lie_holomorphicPart_holomorphicPart] at h01
      change ωC (J₁.holomorphicPart ⁅X, Y⁆) (J₁.holomorphicPart Z) +
        ωC (J₁.holomorphicPart ⁅X, Y⁆) (J₁.antiholomorphicPart Z) = 0
      rw [h10, h01, add_zero]
    have h2 : ωC (J₁.antiholomorphicPart ⁅X, Y⁆) ((1 : ℂ) ⊗ₜ[ℝ] Z) = 0 := by
      rw [← J₁.holomorphicPart_add_antiholomorphicPart Z, map_add]
      have h10 := baseChange_bilinFormAt_lie_antiholomorphicPart_eq_zero hinv hk X Y Z
      have h01 := baseChange_bilinFormAt_antiholomorphicPart_antiholomorphicPart h ⁅X, Y⁆ Z
      dsimp only at h10 h01
      rw [lie_antiholomorphicPart_antiholomorphicPart] at h10
      change ωC (J₁.antiholomorphicPart ⁅X, Y⁆) (J₁.holomorphicPart Z) +
        ωC (J₁.antiholomorphicPart ⁅X, Y⁆) (J₁.antiholomorphicPart Z) = 0
      rw [h10, h01, add_zero]
    have hsum : ωC ((1 : ℂ) ⊗ₜ[ℝ] ⁅X, Y⁆) ((1 : ℂ) ⊗ₜ[ℝ] Z) = 0 := by
      rw [← J₁.holomorphicPart_add_antiholomorphicPart ⁅X, Y⁆, map_add, LinearMap.add_apply,
        h1, h2, add_zero]
    simp only [ωC, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def,
      Complex.coe_algebraMap, mul_one, Complex.ofReal_eq_zero] at hsum
    exact hsum
  by_contra hne
  have htame := TauCeti.SmoothTwoForm.tames_iff.mp
    h.isHermitian_fundamentalForm.tames (1 : G) ⁅X, Y⁆ hne
  rw [← TauCeti.SmoothForm.bilinFormAt_apply,
    hpair_zero (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E G 1 ⁅X, Y⁆)] at htame
  exact lt_irrefl 0 htame

/-- Any complex Lie group `G` admitting a left-invariant Kähler metric has Lie-Abelian complex
tangent Lie algebra `GroupLieAlgebra 𝓘(ℂ, E) G` under standard Lean axioms. -/
theorem isLieAbelian_complexGroupLieAlgebra_of_isLeftInvariant_isKahler {h : HermitianMetric E G}
    (hinv : h.IsLeftInvariant) (hk : h.IsKahler) :
    IsLieAbelian (GroupLieAlgebra 𝓘(ℂ, E) G) := by
  have hab := isLieAbelian_groupLieAlgebra_of_isLeftInvariant_isKahler hinv hk
  let e := TauCeti.Lie.restrictScalarsLieEquiv ℝ (A := ℂ) (E := E) (G := G)
  refine ⟨fun X Y ↦ ?_⟩
  let a := (RestrictScalars.addEquiv ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)).symm X
  let b := (RestrictScalars.addEquiv ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)).symm Y
  have hxy : ⁅a, b⁆ = (RestrictScalars.addEquiv ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)).symm ⁅X, Y⁆ := by
    apply (RestrictScalars.addEquiv ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)).injective
    rw [RestrictScalars.addEquiv_lie, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]
  have hab0 : e ⁅a, b⁆ = 0 := by
    rw [LieEquiv.map_lie]
    exact hab.trivial _ _
  have h0 : ⁅a, b⁆ = 0 :=
    e.injective (hab0.trans (show (0 : GroupLieAlgebra 𝓘(ℝ, E) G) = e 0 from
      e.toLinearEquiv.map_zero.symm))
  exact (RestrictScalars.addEquiv ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)).symm.injective
    (hxy.symm.trans (h0.trans (map_zero _).symm))

end GeneralComplexLieGroup

section LeftInvariantDerivationAbelian

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- On any finite-dimensional complex Lie group `G` admitting a left-invariant Kähler metric, the
real Lie algebra `LeftInvariantDerivation 𝓘(ℝ, E) G` of left-invariant derivations is Lie-Abelian
under standard Lean axioms. -/
theorem isLieAbelian_leftInvariantDerivation_of_isLeftInvariant_isKahler
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {h : HermitianMetric E G} (hinv : h.IsLeftInvariant) (hk : h.IsKahler) :
    IsLieAbelian (LeftInvariantDerivation 𝓘(ℝ, E) G) := by
  have hab := isLieAbelian_groupLieAlgebra_of_isLeftInvariant_isKahler hinv hk
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
    (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, E)) (n := ∞) (by simp) (1 : G))
  refine ⟨fun D₁ D₂ ↦ e.injective ?_⟩
  rw [map_zero, LieHom.map_lie]
  exact hab.trivial _ _

end LeftInvariantDerivationAbelian

section ProofIISpecialization

/-- Horizontal basis elements $V_i = \mathrm{stdTangentBasis}\ \aleph\ (\mathrm{Sum.inl}\ i)$
commute pairwise in `GroupLieAlgebra 𝓘(ℝ, ...) (SimpConnAlmostAbelian ℵ)` under standard Lean
axioms. -/
theorem lie_stdTangentBasis_inl_inl (ℵ : MultFunc) (i j : Fin (multDim ℵ)) :
    ⁅(modelToTangent 1 (stdTangentBasis ℵ (Sum.inl i)) :
        GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)),
      modelToTangent 1 (stdTangentBasis ℵ (Sum.inl j))⁆ = 0 := by
  apply (realGroupLieAlgebraEquiv ℵ).injective
  rw [map_zero, LieHom.map_lie, LieEquiv.coe_toLieHom, realGroupLieAlgebraEquiv_apply,
    realGroupLieAlgebraEquiv_apply]
  have hi : (AlmostAbelianLieAlg.ofProd
      (modelToTangent 1 (stdTangentBasis ℵ (Sum.inl i)) :
        GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))).vert =
      0 := by
    change (stdTangentBasis ℵ (Sum.inl i)).2 = 0
    simpa [Pi.single_apply] using
      congrFun (modelToFrameVec_stdTangentBasis ℵ (Sum.inl i)) (Sum.inr ())
  have hj : (AlmostAbelianLieAlg.ofProd
      (modelToTangent 1 (stdTangentBasis ℵ (Sum.inl j)) :
        GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))).vert =
      0 := by
    change (stdTangentBasis ℵ (Sum.inl j)).2 = 0
    simpa [Pi.single_apply] using
      congrFun (modelToFrameVec_stdTangentBasis ℵ (Sum.inl j)) (Sum.inr ())
  ext k
  · simp [hi, hj]
  · simp

/-- Specialization of the `(2, 1)` cocycle condition to the vertical generator
$e_0 = \mathrm{stdTangentBasis}\ \aleph\ (\mathrm{Sum.inr}\ ())$:
$\omega_{\mathbb{C}}([e_0^{(1,0)}, V_a^{(1,0)}], V_b^{(0,1)}) = 0$ and hence
$\omega_1(\mathrm{ad}_{e_0}(u), w) = 0$ for all tangent vectors $u, w$ at `1` under standard Lean
axioms. -/
theorem bilinFormAt_ad_e0_eq_zero_of_isLeftInvariant_isKahler (ℵ : MultFunc)
    {h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)}
    (hinv : h.IsLeftInvariant) (hk : h.IsKahler)
    (u w : GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    h.fundamentalForm.bilinFormAt 1
      ⁅(modelToTangent 1 (stdTangentBasis ℵ (Sum.inr ())) :
          GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)), u⁆ w = 0 := by
  let E := (Fin (multDim ℵ) → ℂ) × ℂ
  let e₀ : GroupLieAlgebra 𝓘(ℝ, E) (SimpConnAlmostAbelian ℵ) :=
    modelToTangent 1 (stdTangentBasis ℵ (Sum.inr ()))
  let J₁ := (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E
    (SimpConnAlmostAbelian ℵ)).almostComplexStructureAt (1 : SimpConnAlmostAbelian ℵ)
  let ωC := (h.fundamentalForm.bilinFormAt 1).baseChange ℂ
  have henot1 : ωC (J₁.holomorphicPart ⁅e₀, u⁆) ((1 : ℂ) ⊗ₜ[ℝ] w) = 0 := by
    rw [← J₁.holomorphicPart_add_antiholomorphicPart w, map_add]
    have h10 := baseChange_bilinFormAt_holomorphicPart_holomorphicPart h ⁅e₀, u⁆ w
    have h01 := baseChange_bilinFormAt_lie_holomorphicPart_eq_zero hinv hk e₀ u w
    dsimp only at h10 h01
    rw [lie_holomorphicPart_holomorphicPart] at h01
    change ωC (J₁.holomorphicPart ⁅e₀, u⁆) (J₁.holomorphicPart w) +
      ωC (J₁.holomorphicPart ⁅e₀, u⁆) (J₁.antiholomorphicPart w) = 0
    rw [h10, h01, add_zero]
  have henot2 : ωC (J₁.antiholomorphicPart ⁅e₀, u⁆) ((1 : ℂ) ⊗ₜ[ℝ] w) = 0 := by
    rw [← J₁.holomorphicPart_add_antiholomorphicPart w, map_add]
    have h10 := baseChange_bilinFormAt_lie_antiholomorphicPart_eq_zero hinv hk e₀ u w
    have h01 := baseChange_bilinFormAt_antiholomorphicPart_antiholomorphicPart h ⁅e₀, u⁆ w
    dsimp only at h10 h01
    rw [lie_antiholomorphicPart_antiholomorphicPart] at h10
    change ωC (J₁.antiholomorphicPart ⁅e₀, u⁆) (J₁.holomorphicPart w) +
      ωC (J₁.antiholomorphicPart ⁅e₀, u⁆) (J₁.antiholomorphicPart w) = 0
    rw [h10, h01, add_zero]
  have hsum : ωC ((1 : ℂ) ⊗ₜ[ℝ] ⁅e₀, u⁆) ((1 : ℂ) ⊗ₜ[ℝ] w) = 0 := by
    rw [← J₁.holomorphicPart_add_antiholomorphicPart ⁅e₀, u⁆, map_add, LinearMap.add_apply,
      henot1, henot2, add_zero]
  simpa only [ωC, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def,
    Complex.coe_algebraMap, mul_one, Complex.ofReal_eq_zero] using hsum

/-- Second proof (complexified frame and Chevalley–Eilenberg cocycle) of the nonexistence of
left-invariant Kähler metrics on `SimpConnAlmostAbelian ℵ` for any non-Abelian multiplicity
function `ℵ` under standard Lean axioms. -/
theorem not_exists_isLeftInvariant_isKahler_proofII {ℵ : MultFunc}
    (hℵ : IsAlmostAbelianMult ℵ) :
    ¬ ∃ h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ),
      h.IsLeftInvariant ∧ h.IsKahler := by
  rintro ⟨h, hinv, hk⟩
  have hnd := (h.isHermitian_fundamentalForm.isNondegenerate).nondegenerate_bilinFormAt 1
  let e₀ : GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) :=
    modelToTangent 1 (stdTangentBasis ℵ (Sum.inr ()))
  have had0 : ∀ u : GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ),
      ⁅e₀, u⁆ = 0 := fun u ↦
    hnd.1 ⁅e₀, u⁆ (bilinFormAt_ad_e0_eq_zero_of_isLeftInvariant_isKahler ℵ hinv hk u)
  have hj0 : jordanMatrix ℵ = 0 := by
    ext i j
    have he0_eq : realGroupLieAlgebraEquiv ℵ e₀ = AlmostAbelianLieAlg.e0 ℵ := by
      dsimp only [e₀]
      rw [realGroupLieAlgebraEquiv_apply]
      ext k
      · have hk0 := congrFun (modelToFrameVec_stdTangentBasis ℵ (Sum.inr ())) (Sum.inl k)
        change (stdTangentBasis ℵ (Sum.inr ())).1 k = 0
        simpa [Pi.single_apply] using hk0
      · have hv0 := congrFun (modelToFrameVec_stdTangentBasis ℵ (Sum.inr ())) (Sum.inr ())
        change (stdTangentBasis ℵ (Sum.inr ())).2 = 1
        simpa [Pi.single_apply] using hv0
    let uj : GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) :=
      (realGroupLieAlgebraEquiv ℵ).symm (AlmostAbelianLieAlg.ofProd (Pi.single j 1, 0))
    have hbr := congrArg (realGroupLieAlgebraEquiv ℵ) (had0 uj)
    rw [map_zero, LieEquiv.map_lie, he0_eq, LieEquiv.apply_symm_apply,
      AlmostAbelianLieAlg.bracket_e0_horiz] at hbr
    have hi := congrFun (congrArg AlmostAbelianLieAlg.horiz hbr) i
    simpa using hi
  exact isAlmostAbelianMult_iff.mp hℵ hj0

/-- Nonexistence of left-invariant Kähler metrics on any simply connected complex almost Abelian
Lie group `SimpConnAlmostAbelian ℵ` (`IsAlmostAbelianMult ℵ`) under standard Lean axioms. -/
theorem not_exists_isLeftInvariant_isKahler {ℵ : MultFunc}
    (hℵ : IsAlmostAbelianMult ℵ) :
    ¬ ∃ h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ),
      h.IsLeftInvariant ∧ h.IsKahler :=
  not_exists_isLeftInvariant_isKahler_proofII hℵ

end ProofIISpecialization

/-! ### 3. Right-Invariant Kähler Nonexistence via Group Inversion -/

section RightInvariant

/-- Pulling back a `HermitianMetric` along a smooth local biholomorphism preserves `IsKahler`
under standard Lean axioms. -/
theorem HermitianMetric.IsKahler.mpullback
    {E M E' N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]
    {h : HermitianMetric E' N} (hk : h.IsKahler)
    (f : M → N) (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) :
    (h.mpullback f hf).IsKahler := by
  rw [HermitianMetric.isKahler_iff_isKahler_fundamentalForm,
    HermitianMetric.fundamentalForm_mpullback]
  exact (h.isKahler_iff_isKahler_fundamentalForm.mp hk).mpullback_of_isLocalDiffeomorph hf

/-- On any complex Lie group `G`, pulling back a right-invariant `HermitianMetric` along group
inversion `Inv.inv : G → G` yields a left-invariant `HermitianMetric` under standard Lean
axioms. -/
theorem HermitianMetric.IsRightInvariant.isLeftInvariant_mpullback_inv
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {h : HermitianMetric E G} (hr : h.IsRightInvariant) :
    (h.mpullback (Inv.inv : G → G) isLocalDiffeomorph_inv).IsLeftInvariant := by
  rw [HermitianMetric.isLeftInvariant_iff]
  intro g
  apply HermitianMetric.ext_eval
  intro x u w
  rw [HermitianMetric.mpullback_eval, HermitianMetric.mpullback_eval,
    HermitianMetric.mpullback_eval]
  have hcomp_eq : ((Inv.inv : G → G) ∘ (g * ·)) = ((· * g⁻¹) ∘ (Inv.inv : G → G)) := by
    funext y
    exact mul_inv_rev g y
  have hmfd : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) (g * x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x v) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g⁻¹) x⁻¹
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) x v) := fun v ↦ by
    have hd_inv_gx : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) (g * x) :=
      ((contMDiff_inv (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiable (by simp)) (g * x)
    have hd_mulL : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x :=
      (contMDiff_mul_left (I := 𝓘(ℝ, E)) (G := G) (n := ∞) (a := g)).mdifferentiable (by simp) x
    have hd_mulR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g⁻¹) x⁻¹ :=
      (contMDiff_mul_right (I := 𝓘(ℝ, E)) (G := G) (n := ∞) (a := g⁻¹)).mdifferentiable
        (by simp) x⁻¹
    have hd_inv_x : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) x :=
      ((contMDiff_inv (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiable (by simp)) x
    have h1 := DFunLike.congr_fun (mfderiv_comp x hd_inv_gx hd_mulL) v
    have h2 := DFunLike.congr_fun (mfderiv_comp x hd_mulR hd_inv_x) v
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    have hcomp_mfd :
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((Inv.inv : G → G) ∘ (g * ·)) x =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((· * g⁻¹) ∘ (Inv.inv : G → G)) x := by
      rw [hcomp_eq]
    exact h1.symm.trans ((DFunLike.congr_fun hcomp_mfd v).trans h2)
  have hgx : (g * x)⁻¹ = x⁻¹ * g⁻¹ := mul_inv_rev g x
  have hpull := congrArg
    (fun m : HermitianMetric E G ↦ m.eval x⁻¹
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) x u)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) x w))
    (HermitianMetric.isRightInvariant_iff.mp hr g⁻¹)
  rw [HermitianMetric.mpullback_eval] at hpull
  -- Transport tangent evaluations across `(g * x)⁻¹ = x⁻¹ * g⁻¹` using `hr` directly at `1`
  have hfun : h.eval (g * x)⁻¹
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) (g * x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x u))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) (g * x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x w)) =
      h.eval (x⁻¹ * g⁻¹)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g⁻¹) x⁻¹
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) x u))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g⁻¹) x⁻¹
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) x w)) := by
    have hd_inv_gx : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) (g * x) :=
      ((contMDiff_inv (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiable (by simp)) (g * x)
    have hd_mulL : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x :=
      (contMDiff_mul_left (I := 𝓘(ℝ, E)) (G := G) (n := ∞) (a := g)).mdifferentiable (by simp) x
    have hd_mulR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g⁻¹) x⁻¹ :=
      (contMDiff_mul_right (I := 𝓘(ℝ, E)) (G := G) (n := ∞) (a := g⁻¹)).mdifferentiable
        (by simp) x⁻¹
    have hd_inv_x : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) x :=
      ((contMDiff_inv (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiable (by simp)) x
    let F₁ : G → G := (Inv.inv : G → G) ∘ (g * ·)
    let F₂ : G → G := (· * g⁻¹) ∘ (Inv.inv : G → G)
    have hF : F₁ = F₂ := hcomp_eq
    have hLHS : h.eval (g * x)⁻¹
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) (g * x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x u))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) (g * x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x w)) =
        (h.toSesquilinearFormSection.mpullback F₁
          ((isLocalDiffeomorph_inv (E := E) (G := G)).contMDiff.comp
            (isLocalDiffeomorph_mulLeft (E := E) (G := G) g).contMDiff)).eval x u w := by
      rw [SesquilinearFormSection.mpullback_eval, HermitianMetric.toSesquilinear_eval]
      change h.eval (F₁ x) _ _ = _
      congr 1 <;> exact (DFunLike.congr_fun (mfderiv_comp x hd_inv_gx hd_mulL) _).symm
    have hRHS : h.eval (x⁻¹ * g⁻¹)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g⁻¹) x⁻¹
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) x u))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g⁻¹) x⁻¹
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Inv.inv : G → G) x w)) =
        (h.toSesquilinearFormSection.mpullback F₂
          ((isLocalDiffeomorph_mulRight (E := E) (G := G) g⁻¹).contMDiff.comp
            (isLocalDiffeomorph_inv (E := E) (G := G)).contMDiff)).eval x u w := by
      rw [SesquilinearFormSection.mpullback_eval, HermitianMetric.toSesquilinear_eval]
      change h.eval (F₂ x) _ _ = _
      congr 1 <;> exact (DFunLike.congr_fun (mfderiv_comp x hd_mulR hd_inv_x) _).symm
    rw [hLHS, hRHS]
    have hcongr (f₁ f₂ : G → G) (hc₁ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f₁)
        (hc₂ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f₂) (hf : f₁ = f₂) :
        (h.toSesquilinearFormSection.mpullback f₁ hc₁).eval x u w =
          (h.toSesquilinearFormSection.mpullback f₂ hc₂).eval x u w := by
      cases hf
      rfl
    exact hcongr F₁ F₂ _ _ hF
  exact hfun.trans hpull

/-- Any complex Lie group `G` admitting a right-invariant Kähler metric has Lie-Abelian real
tangent Lie algebra `GroupLieAlgebra 𝓘(ℝ, E) G` under standard Lean axioms. -/
theorem isLieAbelian_groupLieAlgebra_of_isRightInvariant_isKahler
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {h : HermitianMetric E G} (hr : h.IsRightInvariant) (hk : h.IsKahler) :
    IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  isLieAbelian_groupLieAlgebra_of_isLeftInvariant_isKahler
    hr.isLeftInvariant_mpullback_inv (hk.mpullback (Inv.inv : G → G) isLocalDiffeomorph_inv)

/-- Nonexistence of right-invariant Kähler metrics on any simply connected complex almost Abelian
Lie group `SimpConnAlmostAbelian ℵ` (`IsAlmostAbelianMult ℵ`) under standard Lean axioms. -/
theorem not_exists_isRightInvariant_isKahler {ℵ : MultFunc}
    (hℵ : IsAlmostAbelianMult ℵ) :
    ¬ ∃ h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ),
      h.IsRightInvariant ∧ h.IsKahler := by
  rintro ⟨h, hr, hk⟩
  exact not_exists_isLeftInvariant_isKahler hℵ
    ⟨h.mpullback Inv.inv isLocalDiffeomorph_inv, hr.isLeftInvariant_mpullback_inv,
      hk.mpullback Inv.inv isLocalDiffeomorph_inv⟩

end RightInvariant

/-! ### 4. Abelian Sharpness Witness (`ℵ = 0`) and Complete Characterization -/

section AbelianSharpness

/-- The zero multiplicity function `0 : MultFunc` is not almost Abelian (`jordanMatrix 0 = 0`)
under standard Lean axioms. -/
theorem not_isAlmostAbelianMult_zero : ¬ IsAlmostAbelianMult (0 : MultFunc) := by
  simp

/-- When `jordanMatrix ℵ = 0`, every constant positive-definite Hermitian matrix `H` induces a
right-invariant `HermitianMetric` `hermitianMetricOfConstPosDef ℵ hH` on
`SimpConnAlmostAbelian ℵ` under standard Lean axioms. -/
theorem isRightInvariant_hermitianMetricOfConstPosDef_of_jordanMatrix_eq_zero {ℵ : MultFunc}
    (hj : jordanMatrix ℵ = 0) {H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ} (hH : H.PosDef) :
    (hermitianMetricOfConstPosDef ℵ hH).IsRightInvariant := by
  have hmul_comm : ∀ p q : SimpConnAlmostAbelian ℵ, p * q = q * p := fun p q ↦ by
    ext i
    · simp [expJ_eq_one_of_jordanMatrix_eq_zero hj, add_comm]
    · simp [add_comm]
  rw [HermitianMetric.isRightInvariant_iff]
  intro g
  have hfun : (· * g : SimpConnAlmostAbelian ℵ → SimpConnAlmostAbelian ℵ) = (g * ·) :=
    funext fun p ↦ hmul_comm p g
  have hL := HermitianMetric.isLeftInvariant_iff.mp
    (isLeftInvariant_hermitianMetricOfConstPosDef ℵ hH) g
  have hcongr (f₁ f₂ : SimpConnAlmostAbelian ℵ → SimpConnAlmostAbelian ℵ)
      (hf₁ : IsLocalDiffeomorph 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ)
        𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) ∞ f₁)
      (hf₂ : IsLocalDiffeomorph 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ)
        𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) ∞ f₂) (hf : f₁ = f₂) :
      (hermitianMetricOfConstPosDef ℵ hH).mpullback f₁ hf₁ =
        (hermitianMetricOfConstPosDef ℵ hH).mpullback f₂ hf₂ := by
    cases hf
    rfl
  exact (hcongr _ _ (isLocalDiffeomorph_mulRight g) (isLocalDiffeomorph_mulLeft g) hfun).trans hL

/-- When `jordanMatrix ℵ = 0`, every `hermitianMetricOfConstPosDef ℵ hH` is Kähler under standard
Lean axioms. -/
theorem isKahler_hermitianMetricOfConstPosDef_of_jordanMatrix_eq_zero {ℵ : MultFunc}
    (hj : jordanMatrix ℵ = 0) {H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ} (hH : H.PosDef) :
    (hermitianMetricOfConstPosDef ℵ hH).IsKahler := by
  let m := hermitianMetricOfConstPosDef ℵ hH
  have hL : m.fundamentalForm.IsLeftInvariant :=
    m.isLeftInvariant_iff_fundamentalForm.mp (isLeftInvariant_hermitianMetricOfConstPosDef ℵ hH)
  rw [HermitianMetric.isKahler_iff, hL.isClosed_iff_isLieTwoCocycle,
    LinearMap.BilinForm.isLieTwoCocycle_iff]
  have hab := (isLieAbelian_almostAbelianLieAlg_iff ℵ).mpr hj
  have htriv : ∀ X Y : GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ),
      ⁅X, Y⁆ = 0 := fun X Y ↦ by
    apply (realGroupLieAlgebraEquiv ℵ).injective
    rw [map_zero, LieHom.map_lie]
    exact hab.trivial _ _
  intro X Y Z
  simp [htriv]

/-- On the Abelian group `SimpConnAlmostAbelian 0` (`ℵ = 0`), the standard constant metric
`hermitianMetricOfConstPosDef 0 Matrix.PosDef.one` is right-invariant under standard Lean
axioms. -/
theorem isRightInvariant_hermitianMetricOfConstPosDef_zero :
    (hermitianMetricOfConstPosDef 0
      (Matrix.PosDef.one : (1 : Matrix (FrameIdx 0) (FrameIdx 0) ℂ).PosDef)).IsRightInvariant :=
  isRightInvariant_hermitianMetricOfConstPosDef_of_jordanMatrix_eq_zero jordanMatrix_zero
    Matrix.PosDef.one

/-- On the Abelian group `SimpConnAlmostAbelian 0` (`ℵ = 0`), the standard constant metric
`hermitianMetricOfConstPosDef 0 Matrix.PosDef.one` is Kähler (in addition to being both left- and
right-invariant) under standard Lean axioms. -/
theorem isKahler_hermitianMetricOfConstPosDef_zero :
    (hermitianMetricOfConstPosDef 0
      (Matrix.PosDef.one : (1 : Matrix (FrameIdx 0) (FrameIdx 0) ℂ).PosDef)).IsKahler :=
  isKahler_hermitianMetricOfConstPosDef_of_jordanMatrix_eq_zero jordanMatrix_zero
    Matrix.PosDef.one

/-- Sharp characterization: `SimpConnAlmostAbelian ℵ` admits a left-invariant Kähler metric if and
only if `¬ IsAlmostAbelianMult ℵ` (`jordanMatrix ℵ = 0`) under standard Lean axioms. -/
theorem exists_isLeftInvariant_isKahler_iff (ℵ : MultFunc) :
    (∃ h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ),
      h.IsLeftInvariant ∧ h.IsKahler) ↔ ¬ IsAlmostAbelianMult ℵ := by
  classical
  refine ⟨fun hex hℵ ↦ not_exists_isLeftInvariant_isKahler hℵ hex, fun hn ↦ ?_⟩
  have hj : jordanMatrix ℵ = 0 := not_ne_iff.mp (mt isAlmostAbelianMult_iff.mpr hn)
  exact ⟨hermitianMetricOfConstPosDef ℵ Matrix.PosDef.one,
    isLeftInvariant_hermitianMetricOfConstPosDef ℵ Matrix.PosDef.one,
    isKahler_hermitianMetricOfConstPosDef_of_jordanMatrix_eq_zero hj Matrix.PosDef.one⟩

/-- Sharp characterization: `SimpConnAlmostAbelian ℵ` admits a right-invariant Kähler metric if and
only if `¬ IsAlmostAbelianMult ℵ` (`jordanMatrix ℵ = 0`) under standard Lean axioms. -/
theorem exists_isRightInvariant_isKahler_iff (ℵ : MultFunc) :
    (∃ h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ),
      h.IsRightInvariant ∧ h.IsKahler) ↔ ¬ IsAlmostAbelianMult ℵ := by
  classical
  refine ⟨fun hex hℵ ↦ not_exists_isRightInvariant_isKahler hℵ hex, fun hn ↦ ?_⟩
  have hj : jordanMatrix ℵ = 0 := not_ne_iff.mp (mt isAlmostAbelianMult_iff.mpr hn)
  exact ⟨hermitianMetricOfConstPosDef ℵ Matrix.PosDef.one,
    isRightInvariant_hermitianMetricOfConstPosDef_of_jordanMatrix_eq_zero hj Matrix.PosDef.one,
    isKahler_hermitianMetricOfConstPosDef_of_jordanMatrix_eq_zero hj Matrix.PosDef.one⟩

end AbelianSharpness

end Papers.arxiv_2308_09203

end
