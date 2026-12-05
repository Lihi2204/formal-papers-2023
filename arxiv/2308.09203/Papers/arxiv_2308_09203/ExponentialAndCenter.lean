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

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2308_09203.Preliminaries
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.Subgroup.Center

import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Matrix Representation, Exponential Map, and Center of Complex Almost Abelian Lie Groups

Formalization in Lean with standard axioms of the faithful $(d+2) \times (d+2)$ matrix
representation of the simply connected complex Lie group
$G = \mathbb{C}^d \rtimes_{e^{\cdot J(\aleph)}} \mathbb{C}$, the isomorphism of its tangent Lie
algebra with $\mathfrak{aA}(\aleph)$, the Lie group exponential map on the Abelian Lie subalgebra
$\ker(J(\aleph)) \oplus \mathbb{C}$, the inclusion $\exp_G(Z(\mathfrak{g})) \subseteq Z(G)$, and
the structure and identity component of the center $Z(G)$.

## Main declarations

* `Papers.«arxiv-2308.09203».RepIdx`, `Papers.«arxiv-2308.09203».repMatrix`,
  `Papers.«arxiv-2308.09203».repMatrix_one`, `Papers.«arxiv-2308.09203».repMatrix_mul`,
  `Papers.«arxiv-2308.09203».repMatrix_mul_inv`, `Papers.«arxiv-2308.09203».repMatrix_inv_mul`,
  `Papers.«arxiv-2308.09203».repMatrix_inv`, `Papers.«arxiv-2308.09203».repMatrix_injective`,
  `Papers.«arxiv-2308.09203».repMonoidHom`, `Papers.«arxiv-2308.09203».repMonoidHom_injective`,
  `Papers.«arxiv-2308.09203».image_coe_range_repMonoidHom`.
* `Papers.«arxiv-2308.09203».groupLieAlgebra_bracket_complex_apply`,
  `Papers.«arxiv-2308.09203».lieAlgebraEquiv`,
  `Papers.«arxiv-2308.09203».realGroupLieAlgebraEquiv`,
  `Papers.«arxiv-2308.09203».leftInvariantDerivationEquivAlmostAbelianLieAlg`.
* `Papers.«arxiv-2308.09203».expG`, `Papers.«arxiv-2308.09203».lieExp_eq_expG`,
  `Papers.«arxiv-2308.09203».vert_expG`, `Papers.«arxiv-2308.09203».expG_horiz_zero`,
  `Papers.«arxiv-2308.09203».expG_eq_mk_of_mem_ker`,
  `Papers.«arxiv-2308.09203».kerPlusVertSubalgebra`,
  `Papers.«arxiv-2308.09203».expG_of_mem_kerPlusVertSubalgebra`,
  `Papers.«arxiv-2308.09203».lieRepMatrix`, `Papers.«arxiv-2308.09203».lieRepMatrix_bracket`,
  `Papers.«arxiv-2308.09203».exp_lieRepMatrix_of_mem_ker`.
* `Papers.«arxiv-2308.09203».lieExp_mem_center_of_mem_center`,
  `Papers.«arxiv-2308.09203».lieExp_image_center_subset`,
  `Papers.«arxiv-2308.09203».expG_image_center_subset`.
* `Papers.«arxiv-2308.09203».mem_center_iff`,
  `Papers.«arxiv-2308.09203».centralTorusSubgroup`,
  `Papers.«arxiv-2308.09203».centralTorusLieAddSubgroup`,
  `Papers.«arxiv-2308.09203».centralTorusSubgroup_le_center`,
  `Papers.«arxiv-2308.09203».discreteTopology_centralTorusSubgroup`,
  `Papers.«arxiv-2308.09203».center_eq_image_expG_mul_centralTorus`,
  `Papers.«arxiv-2308.09203».centerMulEquiv`,
  `Papers.«arxiv-2308.09203».center_eq_image_expG_add_centralTorus`,
  `Papers.«arxiv-2308.09203».image_connectedComponent_center`,
  `Papers.«arxiv-2308.09203».preimage_expG_center_connectedComponent`.

## Source correspondence

Corresponds to `arXiv:2308.09203v1`, Section 2 (lines 203–254):
* Proposition 2.1 (lines 203–225): faithful $(d+2) \times (d+2)$ matrix
  representation of $G$ and complex Lie algebra isomorphism
  $\mathrm{Lie}(G) \cong \mathfrak{aA}(\aleph)$.
* Remark 2.2 (lines 227–232): formula $\exp_G((v, t)) = [v, t]$ on the Abelian
  Lie subalgebra $\ker(J(\aleph)) \oplus \mathbb{C}$.
* Lemma 2.3 (lines 236–238): $\exp_G(Z(\mathfrak{g})) \subseteq Z(G)$ for
  connected Lie groups.
* Proposition 2.4 (lines 242–254): explicit description of $Z(G)$, its
  factorizations via $T_\aleph$, its identity component $Z(G)_0$, and
  $\exp_G^{-1}(Z(G)_0) = Z(\mathfrak{aA}(\aleph))$.
-/

public section

open Bundle Function Manifold
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Pointwise Topology

noncomputable section

namespace Papers.arxiv_2308_09203

/-! ### 1. Faithful $(d+2) \times (d+2)$ matrix representation and Lie algebra isomorphism -/

/-- Index type `Unit ⊕ Fin (multDim ℵ) ⊕ Unit` for the $(d+2) \times (d+2)$ block-matrix
representation of `SimpConnAlmostAbelian ℵ`. -/
abbrev RepIdx (ℵ : MultFunc) : Type :=
  Unit ⊕ Fin (multDim ℵ) ⊕ Unit

/-- Faithful $(d+2) \times (d+2)$ complex matrix representation
$\begin{pmatrix} 1 & 0 & 0 \\ v & e^{t J(\aleph)} & 0 \\ t & 0 & 1 \end{pmatrix}$ of
`p = [v, t] ∈ SimpConnAlmostAbelian ℵ`. -/
def repMatrix (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) :
    Matrix (RepIdx ℵ) (RepIdx ℵ) ℂ
  | Sum.inl (), Sum.inl () => 1
  | Sum.inl (), Sum.inr _ => 0
  | Sum.inr (Sum.inl i), Sum.inl () => p.horiz i
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => expJ ℵ p.vert i j
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ()) => 0
  | Sum.inr (Sum.inr ()), Sum.inl () => p.vert
  | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => 1

@[simp, grind =]
theorem repMatrix_inl_inl (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) (u v : Unit) :
    repMatrix ℵ p (Sum.inl u) (Sum.inl v) = 1 := by
  rfl

@[simp, grind =]
theorem repMatrix_inl_inr (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) (u : Unit)
    (b : Fin (multDim ℵ) ⊕ Unit) :
    repMatrix ℵ p (Sum.inl u) (Sum.inr b) = 0 := by
  rfl

@[simp, grind =]
theorem repMatrix_inr_inl_inl (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (i : Fin (multDim ℵ)) (u : Unit) :
    repMatrix ℵ p (Sum.inr (Sum.inl i)) (Sum.inl u) = p.horiz i := by
  rfl

@[simp, grind =]
theorem repMatrix_inr_inl_inr_inl (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (i j : Fin (multDim ℵ)) :
    repMatrix ℵ p (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = expJ ℵ p.vert i j := by
  rfl

@[simp, grind =]
theorem repMatrix_inr_inl_inr_inr (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ)
    (i : Fin (multDim ℵ)) (u : Unit) :
    repMatrix ℵ p (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr u)) = 0 := by
  rfl

@[simp, grind =]
theorem repMatrix_inr_inr_inl (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) (u v : Unit) :
    repMatrix ℵ p (Sum.inr (Sum.inr u)) (Sum.inl v) = p.vert := by
  rfl

@[simp, grind =]
theorem repMatrix_inr_inr_inr_inl (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) (u : Unit)
    (j : Fin (multDim ℵ)) :
    repMatrix ℵ p (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inl j)) = 0 := by
  rfl

@[simp, grind =]
theorem repMatrix_inr_inr_inr_inr (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) (u v : Unit) :
    repMatrix ℵ p (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inr v)) = 1 := by
  rfl

/-- `repMatrix ℵ` sends `1` to the identity matrix. -/
@[simp]
theorem repMatrix_one (ℵ : MultFunc) : repMatrix ℵ 1 = 1 := by
  ext a b
  rcases a with u | i | u <;> rcases b with v | j | v <;>
    simp [Matrix.one_apply]

/-- `repMatrix ℵ` preserves multiplication: `repMatrix ℵ (p * q) = repMatrix ℵ p * repMatrix ℵ q`.
-/
@[simp]
theorem repMatrix_mul (ℵ : MultFunc) (p q : SimpConnAlmostAbelian ℵ) :
    repMatrix ℵ (p * q) = repMatrix ℵ p * repMatrix ℵ q := by
  ext a b
  rcases a with u | i | u <;> rcases b with v | j | v
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
  · simp only [repMatrix_inr_inl_inr_inl, SimpConnAlmostAbelian.vert_mul, expJ_add,
      Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, repMatrix_inl_inr, repMatrix_inr_inl_inr_inr,
      repMatrix_inr_inr_inr_inl, mul_zero, zero_add, add_zero]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- `repMatrix ℵ` intertwines right group inversion with matrix multiplication. -/
@[simp]
theorem repMatrix_mul_inv (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) :
    repMatrix ℵ p * repMatrix ℵ p⁻¹ = 1 := by
  rw [← repMatrix_mul, mul_inv_cancel, repMatrix_one]

/-- `repMatrix ℵ` intertwines left group inversion with matrix multiplication. -/
@[simp]
theorem repMatrix_inv_mul (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) :
    repMatrix ℵ p⁻¹ * repMatrix ℵ p = 1 := by
  rw [← repMatrix_mul, inv_mul_cancel, repMatrix_one]

/-- `repMatrix ℵ p⁻¹` equals the matrix inverse `(repMatrix ℵ p)⁻¹`. -/
theorem repMatrix_inv (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) :
    repMatrix ℵ p⁻¹ = (repMatrix ℵ p)⁻¹ :=
  (Matrix.inv_eq_right_inv (repMatrix_mul_inv ℵ p)).symm

/-- `repMatrix ℵ` is injective (hence a faithful linear representation). -/
theorem repMatrix_injective (ℵ : MultFunc) : Function.Injective (repMatrix ℵ) := by
  intro p q hpq
  apply SimpConnAlmostAbelian.ext
  · ext i
    exact congrFun (congrFun hpq (Sum.inr (Sum.inl i))) (Sum.inl ())
  · exact congrFun (congrFun hpq (Sum.inr (Sum.inr ()))) (Sum.inl ())

/-- Bundled faithful group homomorphism from `SimpConnAlmostAbelian ℵ` into
$\mathrm{GL}_{d+2}(\mathbb{C})$. -/
def repMonoidHom (ℵ : MultFunc) :
    SimpConnAlmostAbelian ℵ →* (Matrix (RepIdx ℵ) (RepIdx ℵ) ℂ)ˣ where
  toFun p := ⟨repMatrix ℵ p, repMatrix ℵ p⁻¹, repMatrix_mul_inv ℵ p, repMatrix_inv_mul ℵ p⟩
  map_one' := Units.ext (repMatrix_one ℵ)
  map_mul' p q := Units.ext (repMatrix_mul ℵ p q)

@[simp, grind =]
theorem coe_repMonoidHom (ℵ : MultFunc) (p : SimpConnAlmostAbelian ℵ) :
    ((repMonoidHom ℵ p : (Matrix (RepIdx ℵ) (RepIdx ℵ) ℂ)ˣ) :
      Matrix (RepIdx ℵ) (RepIdx ℵ) ℂ) = repMatrix ℵ p := by
  rfl

/-- `repMonoidHom ℵ` is injective. -/
theorem repMonoidHom_injective (ℵ : MultFunc) : Function.Injective (repMonoidHom ℵ) :=
  fun _ _ h ↦ repMatrix_injective ℵ (congrArg Units.val h)

/-- Image of `repMonoidHom ℵ` inside $M_{d+2}(\mathbb{C})$ is the exact set of block matrices
$\{[v, t] \mid (v, t) \in \mathbb{C}^d \oplus \mathbb{C}\}$. -/
theorem image_coe_range_repMonoidHom (ℵ : MultFunc) :
    (Units.val : (Matrix (RepIdx ℵ) (RepIdx ℵ) ℂ)ˣ → Matrix (RepIdx ℵ) (RepIdx ℵ) ℂ) ''
        (repMonoidHom ℵ).range =
      {M | ∃ v : Fin (multDim ℵ) → ℂ, ∃ t : ℂ,
        M = repMatrix ℵ (SimpConnAlmostAbelian.mk v t)} := by
  ext M
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p.horiz, p.vert, by simp⟩
  · rintro ⟨v, t, rfl⟩
    exact ⟨repMonoidHom ℵ (SimpConnAlmostAbelian.mk v t), ⟨_, rfl⟩, rfl⟩

section LieAlgebraIso

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private theorem hasFDerivAt_mulInvariantVectorField_complex_zero (ℵ : MultFunc)
    (v : GroupLieAlgebra 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    let E := (Fin (multDim ℵ) → ℂ) × ℂ
    let v0 : E := v
    HasFDerivAt
      (fun p : E ↦ (mulInvariantVectorField
        (I := 𝓘(ℂ, E)) (G := SimpConnAlmostAbelian ℵ) v
        ((SimpConnAlmostAbelian.toProd ℵ).symm p) : E))
      ((ContinuousLinearMap.inl ℂ (Fin (multDim ℵ) → ℂ) ℂ).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            (jordanMatrix ℵ *ᵥ v0.1)).comp
          (ContinuousLinearMap.snd ℂ (Fin (multDim ℵ) → ℂ) ℂ))) 0 := by
  intro E v0
  have hfun : (fun p : E ↦ (mulInvariantVectorField
        (I := 𝓘(ℂ, E)) (G := SimpConnAlmostAbelian ℵ) v
        ((SimpConnAlmostAbelian.toProd ℵ).symm p) : E)) =
      fun p : E ↦ (expJ ℵ p.2 *ᵥ v0.1, v0.2) := by
    funext p
    rw [GroupLieAlgebra.mulInvariantVectorField_apply,
      SimpConnAlmostAbelian.mfderiv_mul_left_complex_apply,
      SimpConnAlmostAbelian.vert_toProd_symm]
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℂ ↦ expJ ℵ s *ᵥ v0.1) (jordanMatrix ℵ *ᵥ v0.1) 0 := by
    simpa using hasDerivAt_expJ_mulVec ℵ v0.1 0
  have h2 := h1.hasFDerivAt
  rw [← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] at h2
  have hpair := (h2.comp (0 : E)
    (ContinuousLinearMap.snd ℂ (Fin (multDim ℵ) → ℂ) ℂ).hasFDerivAt).prodMk
    (hasFDerivAt_const v0.2 (0 : E))
  have heq : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (jordanMatrix ℵ *ᵥ v0.1)).comp
        (ContinuousLinearMap.snd ℂ (Fin (multDim ℵ) → ℂ) ℂ)).prod (0 : E →L[ℂ] ℂ) =
      (ContinuousLinearMap.inl ℂ (Fin (multDim ℵ) → ℂ) ℂ).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (jordanMatrix ℵ *ᵥ v0.1)).comp
          (ContinuousLinearMap.snd ℂ (Fin (multDim ℵ) → ℂ) ℂ)) := by
    ext x <;> simp
  rwa [heq] at hpair

/-- Explicit formula for the Lie bracket on the complex tangent Lie algebra
`GroupLieAlgebra 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)`. -/
theorem groupLieAlgebra_bracket_complex_apply (ℵ : MultFunc)
    (v w : GroupLieAlgebra 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    @Eq ((Fin (multDim ℵ) → ℂ) × ℂ)
      (⁅v, w⁆ : GroupLieAlgebra 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
      ((v : (Fin (multDim ℵ) → ℂ) × ℂ).2 •
          (jordanMatrix ℵ *ᵥ (w : (Fin (multDim ℵ) → ℂ) × ℂ).1) -
        (w : (Fin (multDim ℵ) → ℂ) × ℂ).2 •
          (jordanMatrix ℵ *ᵥ (v : (Fin (multDim ℵ) → ℂ) × ℂ).1), 0) := by
  let E := (Fin (multDim ℵ) → ℂ) × ℂ
  let v0 : E := v
  let w0 : E := w
  let I := 𝓘(ℂ, E)
  let f : E ≃ₘ⟮I, I⟯ SimpConnAlmostAbelian ℵ :=
    { toEquiv := (SimpConnAlmostAbelian.toProd ℵ).symm
      contMDiff_toFun := contMDiff_id
      contMDiff_invFun := contMDiff_id }
  let V : E → E := fun p ↦
    (mulInvariantVectorField (I := I) (G := SimpConnAlmostAbelian ℵ) v (f p) : E)
  let W : E → E := fun p ↦
    (mulInvariantVectorField (I := I) (G := SimpConnAlmostAbelian ℵ) w (f p) : E)
  have hpull := VectorField.mpullback_mlieBracket (I := I) (I' := I) (n := ∞) (f := f)
    (V := mulInvariantVectorField (I := I) v)
    (W := mulInvariantVectorField (I := I) w) (x₀ := (0 : E))
    (mdifferentiableAt_mulInvariantVectorField v)
    (mdifferentiableAt_mulInvariantVectorField w)
    f.contMDiff.contMDiffAt (by simp)
  have hmf_inv : ∀ (x : E) (u : TangentSpace I (f x)),
      (mfderiv I I f x).inverse u = (u : E) := fun x u ↦ by
    have hf_mf : HasMFDerivAt I I f x (ContinuousLinearMap.id ℂ E) :=
      (ContinuousLinearMap.id ℂ E).hasFDerivAt.hasMFDerivAt
    have hsymm : HasMFDerivAt I I f.symm (f x) (ContinuousLinearMap.id ℂ E) :=
      (ContinuousLinearMap.id ℂ E).hasFDerivAt.hasMFDerivAt
    have hleft : (mfderiv I I f.symm (f x)).comp (mfderiv I I f x) =
        ContinuousLinearMap.id ℂ _ := by
      rw [hsymm.mfderiv, hf_mf.mfderiv]
      ext1
      rfl
    have hright : (mfderiv I I f x).comp (mfderiv I I f.symm (f x)) =
        ContinuousLinearMap.id ℂ _ := by
      rw [hf_mf.mfderiv, hsymm.mfderiv]
      ext1
      rfl
    rw [ContinuousLinearMap.inverse_eq hright hleft, hsymm.mfderiv]
    rfl
  have hV : VectorField.mpullback I I f (mulInvariantVectorField (I := I) v) = V :=
    funext fun x ↦ hmf_inv x _
  have hW : VectorField.mpullback I I f (mulInvariantVectorField (I := I) w) = W :=
    funext fun x ↦ hmf_inv x _
  have hL : VectorField.mpullback I I f
      (VectorField.mlieBracket I (mulInvariantVectorField (I := I) v)
        (mulInvariantVectorField (I := I) w)) 0 =
        (id (α := E) (⁅v, w⁆ : GroupLieAlgebra I (SimpConnAlmostAbelian ℵ))) :=
    hmf_inv 0 _
  rw [hL, hV, hW] at hpull
  have hE : VectorField.mlieBracket I V W (0 : E) = VectorField.lieBracket ℂ V W (0 : E) := by
    let V' : Π x : E, TangentSpace I x := V
    let W' : Π x : E, TangentSpace I x := W
    have h := VectorField.mlieBracketWithin_eq_lieBracketWithin
      (𝕜 := ℂ) (E := E) (s := Set.univ) (V := V') (W := W')
    rw [VectorField.mlieBracketWithin_univ] at h
    change VectorField.mlieBracket I V W = VectorField.lieBracketWithin ℂ V W Set.univ at h
    rw [VectorField.lieBracketWithin_univ] at h
    exact congrFun h (0 : E)
  have hbr : @Eq E (⁅v, w⁆ : GroupLieAlgebra I (SimpConnAlmostAbelian ℵ))
      (VectorField.lieBracket ℂ V W 0) :=
    hpull.trans hE
  change @Eq E (⁅v, w⁆ : GroupLieAlgebra I (SimpConnAlmostAbelian ℵ))
    (v0.2 • (jordanMatrix ℵ *ᵥ w0.1) - w0.2 • (jordanMatrix ℵ *ᵥ v0.1), 0)
  rw [hbr, VectorField.lieBracket]
  have hdV := (hasFDerivAt_mulInvariantVectorField_complex_zero ℵ v).fderiv
  have hdW := (hasFDerivAt_mulInvariantVectorField_complex_zero ℵ w).fderiv
  change fderiv ℂ V 0 = _ at hdV
  change fderiv ℂ W 0 = _ at hdW
  rw [hdV, hdW]
  have hV0 : V 0 = v0 := by
    change (mulInvariantVectorField (I := I) (G := SimpConnAlmostAbelian ℵ) v 1 : E) = v0
    rw [mulInvariantVectorField_one]
  have hW0 : W 0 = w0 := by
    change (mulInvariantVectorField (I := I) (G := SimpConnAlmostAbelian ℵ) w 1 : E) = w0
    rw [mulInvariantVectorField_one]
  rw [hV0, hW0]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, ContinuousLinearMap.inl_apply]
  exact Prod.ext rfl (sub_zero 0)

/-- Complex Lie algebra isomorphism between the tangent Lie algebra of `SimpConnAlmostAbelian ℵ`
and `AlmostAbelianLieAlg ℵ`. -/
def lieAlgebraEquiv (ℵ : MultFunc) :
    GroupLieAlgebra 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) ≃ₗ⁅ℂ⁆
      AlmostAbelianLieAlg ℵ where
  toFun v := AlmostAbelianLieAlg.ofProd (v : (Fin (multDim ℵ) → ℂ) × ℂ)
  invFun x := (AlmostAbelianLieAlg.toProd ℵ x :
    GroupLieAlgebra 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {v w} := by
    apply (AlmostAbelianLieAlg.toProd ℵ).injective
    exact groupLieAlgebra_bracket_complex_apply ℵ v w

@[simp, grind =]
theorem lieAlgebraEquiv_apply (ℵ : MultFunc)
    (v : GroupLieAlgebra 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    lieAlgebraEquiv ℵ v = AlmostAbelianLieAlg.ofProd (v : (Fin (multDim ℵ) → ℂ) × ℂ) := by
  rfl

/-- Inverse evaluation of `lieAlgebraEquiv ℵ` via `AlmostAbelianLieAlg.toProd ℵ`. -/
theorem lieAlgebraEquiv_symm_apply (ℵ : MultFunc) (x : AlmostAbelianLieAlg ℵ) :
    (lieAlgebraEquiv ℵ).symm x =
      (AlmostAbelianLieAlg.toProd ℵ x :
        GroupLieAlgebra 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) := by
  rfl

end LieAlgebraIso

/-! ### 2. Exponential map on $\ker(J(\aleph)) \oplus \mathbb{C}$ -/

section ExponentialMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- Real Lie algebra isomorphism between `GroupLieAlgebra 𝓘(ℝ, ...)` of `SimpConnAlmostAbelian ℵ`
and `AlmostAbelianLieAlg ℵ` (viewed as a real Lie algebra). -/
def realGroupLieAlgebraEquiv (ℵ : MultFunc) :
    GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) ≃ₗ⁅ℝ⁆
      AlmostAbelianLieAlg ℵ where
  toFun v := AlmostAbelianLieAlg.ofProd (v : (Fin (multDim ℵ) → ℂ) × ℂ)
  invFun x := (AlmostAbelianLieAlg.toProd ℵ x :
    GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {v w} := by
    let E := (Fin (multDim ℵ) → ℂ) × ℂ
    let I := 𝓘(ℝ, E)
    let IC := 𝓘(ℂ, E)
    let vC : GroupLieAlgebra IC (SimpConnAlmostAbelian ℵ) := (v : E)
    let wC : GroupLieAlgebra IC (SimpConnAlmostAbelian ℵ) := (w : E)
    have hV : (fun p : E ↦ (mulInvariantVectorField (I := I) (G := SimpConnAlmostAbelian ℵ) v
        ((SimpConnAlmostAbelian.toProd ℵ).symm p) : E)) =
      fun p : E ↦ (mulInvariantVectorField (I := IC) (G := SimpConnAlmostAbelian ℵ) vC
        ((SimpConnAlmostAbelian.toProd ℵ).symm p) : E) := by
      funext p
      rw [GroupLieAlgebra.mulInvariantVectorField_apply,
        GroupLieAlgebra.mulInvariantVectorField_apply,
        SimpConnAlmostAbelian.mfderiv_mul_left_real_apply,
        SimpConnAlmostAbelian.mfderiv_mul_left_complex_apply]
    have hW : (fun p : E ↦ (mulInvariantVectorField (I := I) (G := SimpConnAlmostAbelian ℵ) w
        ((SimpConnAlmostAbelian.toProd ℵ).symm p) : E)) =
      fun p : E ↦ (mulInvariantVectorField (I := IC) (G := SimpConnAlmostAbelian ℵ) wC
        ((SimpConnAlmostAbelian.toProd ℵ).symm p) : E) := by
      funext p
      rw [GroupLieAlgebra.mulInvariantVectorField_apply,
        GroupLieAlgebra.mulInvariantVectorField_apply,
        SimpConnAlmostAbelian.mfderiv_mul_left_real_apply,
        SimpConnAlmostAbelian.mfderiv_mul_left_complex_apply]
    let f : E ≃ₘ⟮I, I⟯ SimpConnAlmostAbelian ℵ :=
      { toEquiv := (SimpConnAlmostAbelian.toProd ℵ).symm
        contMDiff_toFun := contMDiff_id
        contMDiff_invFun := contMDiff_id }
    let V : E → E := fun p ↦
      (mulInvariantVectorField (I := I) (G := SimpConnAlmostAbelian ℵ) v (f p) : E)
    let W : E → E := fun p ↦
      (mulInvariantVectorField (I := I) (G := SimpConnAlmostAbelian ℵ) w (f p) : E)
    have hpull := VectorField.mpullback_mlieBracket (I := I) (I' := I) (n := ∞) (f := f)
      (V := mulInvariantVectorField (I := I) v)
      (W := mulInvariantVectorField (I := I) w) (x₀ := (0 : E))
      (mdifferentiableAt_mulInvariantVectorField v)
      (mdifferentiableAt_mulInvariantVectorField w)
      f.contMDiff.contMDiffAt (by simp)
    have hmf_inv : ∀ (x : E) (u : TangentSpace I (f x)),
        (mfderiv I I f x).inverse u = (u : E) := fun x u ↦ by
      have hf_mf : HasMFDerivAt I I f x (ContinuousLinearMap.id ℝ E) :=
        (ContinuousLinearMap.id ℝ E).hasFDerivAt.hasMFDerivAt
      have hsymm : HasMFDerivAt I I f.symm (f x) (ContinuousLinearMap.id ℝ E) :=
        (ContinuousLinearMap.id ℝ E).hasFDerivAt.hasMFDerivAt
      have hleft : (mfderiv I I f.symm (f x)).comp (mfderiv I I f x) =
          ContinuousLinearMap.id ℝ _ := by
        rw [hsymm.mfderiv, hf_mf.mfderiv]
        ext1
        rfl
      have hright : (mfderiv I I f x).comp (mfderiv I I f.symm (f x)) =
          ContinuousLinearMap.id ℝ _ := by
        rw [hf_mf.mfderiv, hsymm.mfderiv]
        ext1
        rfl
      rw [ContinuousLinearMap.inverse_eq hright hleft, hsymm.mfderiv]
      rfl
    have hVp : VectorField.mpullback I I f (mulInvariantVectorField (I := I) v) = V :=
      funext fun x ↦ hmf_inv x _
    have hWp : VectorField.mpullback I I f (mulInvariantVectorField (I := I) w) = W :=
      funext fun x ↦ hmf_inv x _
    have hL : VectorField.mpullback I I f
        (VectorField.mlieBracket I (mulInvariantVectorField (I := I) v)
          (mulInvariantVectorField (I := I) w)) 0 =
          (id (α := E) (⁅v, w⁆ : GroupLieAlgebra I (SimpConnAlmostAbelian ℵ))) :=
      hmf_inv 0 _
    rw [hL, hVp, hWp] at hpull
    have hE : VectorField.mlieBracket I V W (0 : E) = VectorField.lieBracket ℝ V W (0 : E) := by
      let V' : Π x : E, TangentSpace I x := V
      let W' : Π x : E, TangentSpace I x := W
      have h := VectorField.mlieBracketWithin_eq_lieBracketWithin
        (𝕜 := ℝ) (E := E) (s := Set.univ) (V := V') (W := W')
      rw [VectorField.mlieBracketWithin_univ] at h
      change VectorField.mlieBracket I V W = VectorField.lieBracketWithin ℝ V W Set.univ at h
      rw [VectorField.lieBracketWithin_univ] at h
      exact congrFun h (0 : E)
    have hbr : @Eq E (⁅v, w⁆ : GroupLieAlgebra I (SimpConnAlmostAbelian ℵ))
        (VectorField.lieBracket ℝ V W 0) :=
      hpull.trans hE
    have hdV : HasFDerivAt V
        (((ContinuousLinearMap.inl ℂ (Fin (multDim ℵ) → ℂ) ℂ).comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            (jordanMatrix ℵ *ᵥ (v : E).1)).comp
            (ContinuousLinearMap.snd ℂ (Fin (multDim ℵ) → ℂ) ℂ))).restrictScalars ℝ) 0 := by
      change HasFDerivAt (fun p : E ↦ (mulInvariantVectorField (I := I) v
        ((SimpConnAlmostAbelian.toProd ℵ).symm p) : E)) _ 0
      rw [hV]
      exact (hasFDerivAt_mulInvariantVectorField_complex_zero ℵ vC).restrictScalars ℝ
    have hdW : HasFDerivAt W
        (((ContinuousLinearMap.inl ℂ (Fin (multDim ℵ) → ℂ) ℂ).comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            (jordanMatrix ℵ *ᵥ (w : E).1)).comp
            (ContinuousLinearMap.snd ℂ (Fin (multDim ℵ) → ℂ) ℂ))).restrictScalars ℝ) 0 := by
      change HasFDerivAt (fun p : E ↦ (mulInvariantVectorField (I := I) w
        ((SimpConnAlmostAbelian.toProd ℵ).symm p) : E)) _ 0
      rw [hW]
      exact (hasFDerivAt_mulInvariantVectorField_complex_zero ℵ wC).restrictScalars ℝ
    apply (AlmostAbelianLieAlg.toProd ℵ).injective
    let v0 : E := v
    let w0 : E := w
    change @Eq E (⁅v, w⁆ : GroupLieAlgebra I (SimpConnAlmostAbelian ℵ))
      (v0.2 • (jordanMatrix ℵ *ᵥ w0.1) - w0.2 • (jordanMatrix ℵ *ᵥ v0.1), 0)
    rw [hbr, VectorField.lieBracket, hdV.fderiv, hdW.fderiv]
    have hV0 : V 0 = v0 := by
      change (mulInvariantVectorField (I := I) (G := SimpConnAlmostAbelian ℵ) v 1 : E) = v0
      rw [mulInvariantVectorField_one]
    have hW0 : W 0 = w0 := by
      change (mulInvariantVectorField (I := I) (G := SimpConnAlmostAbelian ℵ) w 1 : E) = w0
      rw [mulInvariantVectorField_one]
    rw [hV0, hW0]
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      ContinuousLinearMap.inl_apply]
    exact Prod.ext rfl (sub_zero 0)

@[simp, grind =]
theorem realGroupLieAlgebraEquiv_apply (ℵ : MultFunc)
    (v : GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    realGroupLieAlgebraEquiv ℵ v = AlmostAbelianLieAlg.ofProd (v : (Fin (multDim ℵ) → ℂ) × ℂ) := by
  rfl

/-- Inverse evaluation of `realGroupLieAlgebraEquiv ℵ` via `AlmostAbelianLieAlg.toProd ℵ`. -/
theorem realGroupLieAlgebraEquiv_symm_apply (ℵ : MultFunc) (x : AlmostAbelianLieAlg ℵ) :
    (realGroupLieAlgebraEquiv ℵ).symm x =
      (AlmostAbelianLieAlg.toProd ℵ x :
        GroupLieAlgebra 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) := by
  rfl

/-- Real Lie algebra isomorphism between `LeftInvariantDerivation` on `SimpConnAlmostAbelian ℵ` and
`AlmostAbelianLieAlg ℵ`. -/
def leftInvariantDerivationEquivAlmostAbelianLieAlg (ℵ : MultFunc) :
    LeftInvariantDerivation 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) ≃ₗ⁅ℝ⁆
      AlmostAbelianLieAlg ℵ :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) (G := SimpConnAlmostAbelian ℵ)
    BoundarylessManifold.isInteriorPoint).trans (realGroupLieAlgebraEquiv ℵ)

/-- The Lie group exponential map $\exp_G : \mathfrak{aA}(\aleph) \to G$ from
`AlmostAbelianLieAlg ℵ` to `SimpConnAlmostAbelian ℵ`. -/
def expG (ℵ : MultFunc) (X : AlmostAbelianLieAlg ℵ) : SimpConnAlmostAbelian ℵ :=
  mulInvariantExp (I := 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) (G := SimpConnAlmostAbelian ℵ)
    ((realGroupLieAlgebraEquiv ℵ).symm X)

/-- Definitional unfolding of `expG`. -/
theorem expG_def (ℵ : MultFunc) (X : AlmostAbelianLieAlg ℵ) :
    expG ℵ X =
      mulInvariantExp (I := 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)) (G := SimpConnAlmostAbelian ℵ)
        ((realGroupLieAlgebraEquiv ℵ).symm X) := by
  rfl

/-- Compatibility between `expG ℵ` and `lieExp` on `LeftInvariantDerivation`. -/
theorem lieExp_eq_expG (ℵ : MultFunc)
    (D : LeftInvariantDerivation 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) :
    lieExp D = expG ℵ (leftInvariantDerivationEquivAlmostAbelianLieAlg ℵ D) := by
  rw [lieExp_eq_mulInvariantExp, expG_def]
  congr 1
  simp only [leftInvariantDerivationEquivAlmostAbelianLieAlg, LieEquiv.trans_apply,
    LieEquiv.symm_apply_apply, leftInvariantDerivationLieEquivGroupLieAlgebra_apply]

@[simp]
theorem expG_zero (ℵ : MultFunc) : expG ℵ 0 = 1 := by
  rw [expG_def, map_zero, mulInvariantExp_zero]

@[simp]
theorem expG_neg (ℵ : MultFunc) (X : AlmostAbelianLieAlg ℵ) :
    expG ℵ (-X) = (expG ℵ X)⁻¹ := by
  rw [expG_def, expG_def, map_neg, mulInvariantExp_neg]

/-- One-parameter subgroup law for `expG ℵ` along real scalar multiples. -/
theorem expG_add_real_smul (ℵ : MultFunc) (X : AlmostAbelianLieAlg ℵ) (s t : ℝ) :
    expG ℵ ((s + t) • X) = expG ℵ (s • X) * expG ℵ (t • X) := by
  rw [expG_def, expG_def, expG_def, map_smul, map_smul, map_smul, mulInvariantExp_add_smul]

/-- The vertical coordinate of `expG ℵ X` equals `X.vert` for every `X : AlmostAbelianLieAlg ℵ`. -/
@[simp]
theorem vert_expG (ℵ : MultFunc) (X : AlmostAbelianLieAlg ℵ) :
    (expG ℵ X).vert = X.vert := by
  let E := (Fin (multDim ℵ) → ℂ) × ℂ
  let I := 𝓘(ℝ, E)
  let v : GroupLieAlgebra I (SimpConnAlmostAbelian ℵ) := (realGroupLieAlgebraEquiv ℵ).symm X
  let γ : ℝ → SimpConnAlmostAbelian ℵ := mulInvariantIntegralCurve (I := I) v 1
  have h0 : HasDerivAt
      ((extChartAt I (1 : SimpConnAlmostAbelian ℵ)) ∘ γ) (AlmostAbelianLieAlg.toProd ℵ X) 0 := by
    have h := hasDerivAt_extChartAt_mulInvariantIntegralCurve_zero
      (I := I) (G := SimpConnAlmostAbelian ℵ) (AlmostAbelianLieAlg.toProd ℵ X)
    rwa [← realGroupLieAlgebraEquiv_symm_apply] at h
  have hlin_proj : ∀ ℓ : ℂ →L[ℝ] ℝ, ℓ (γ 1).vert = ℓ X.vert := fun ℓ ↦ by
    have hf0 : HasDerivAt (fun s : ℝ ↦ ℓ (γ s).vert) (ℓ X.vert) 0 := by
      have hcomp := (ℓ.comp (ContinuousLinearMap.snd ℝ (Fin (multDim ℵ) → ℂ) ℂ)).hasFDerivAt
        |>.comp_hasDerivAt 0 h0
      exact hcomp
    have hf : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ ℓ (γ s).vert) (ℓ X.vert) τ := fun τ ↦ by
      have hshift :
          (fun s : ℝ ↦ ℓ (γ s).vert) = fun s : ℝ ↦ ℓ (γ τ).vert + ℓ (γ (s - τ)).vert := by
        funext s
        rw [← map_add, ← SimpConnAlmostAbelian.vert_mul, ← mulInvariantIntegralCurve_add,
          add_sub_cancel]
      rw [hshift]
      have hsub : HasDerivAt (fun s : ℝ ↦ ℓ (γ (s - τ)).vert) (ℓ X.vert) τ := by
        simpa [Function.comp_def] using
          hf0.scomp_of_eq τ ((hasDerivAt_id τ).sub_const τ) (sub_self τ).symm
      simpa using hsub.const_add (ℓ (γ τ).vert)
    let g : ℝ → ℝ := (fun s : ℝ ↦ ℓ (γ s).vert) - fun s : ℝ ↦ s * ℓ X.vert
    have hg := fun τ : ℝ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ s * ℓ X.vert) (ℓ X.vert) τ := by
        simpa using (hasDerivAt_id τ).mul_const (ℓ X.vert)
      have hd := (hf τ).sub hlin
      rw [sub_self] at hd
      exact hd
    have hconst := is_const_of_deriv_eq_zero
      (fun τ ↦ (hg τ).differentiableAt) (fun τ ↦ (hg τ).deriv) 1 0
    simp only [Pi.sub_apply, γ, mulInvariantIntegralCurve_zero, SimpConnAlmostAbelian.vert_one,
      map_zero, zero_mul, sub_zero, one_mul, sub_eq_zero] at hconst
    exact hconst
  rw [expG_def, mulInvariantExp_eq_mulInvariantIntegralCurve]
  exact Complex.ext (hlin_proj Complex.reCLM) (hlin_proj Complex.imCLM)

/-- On $\ker(J(\aleph)) \oplus \mathbb{C}$, the Lie group exponential map is the coordinate
identity: `expG ℵ (ofProd (v, t)) = mk v t` whenever `jordanMatrix ℵ *ᵥ v = 0`. -/
theorem expG_eq_mk_of_mem_ker (ℵ : MultFunc) {v : Fin (multDim ℵ) → ℂ}
    (hv : jordanMatrix ℵ *ᵥ v = 0) (t : ℂ) :
    expG ℵ (AlmostAbelianLieAlg.ofProd (v, t)) = SimpConnAlmostAbelian.mk v t := by
  let E := (Fin (multDim ℵ) → ℂ) × ℂ
  let I := 𝓘(ℝ, E)
  let X : AlmostAbelianLieAlg ℵ := AlmostAbelianLieAlg.ofProd (v, t)
  let u : GroupLieAlgebra I (SimpConnAlmostAbelian ℵ) := (realGroupLieAlgebraEquiv ℵ).symm X
  let δ : ℝ → SimpConnAlmostAbelian ℵ := fun τ ↦ SimpConnAlmostAbelian.mk (τ • v) (τ • t)
  have hδ0 : δ 0 = 1 := by
    apply SimpConnAlmostAbelian.ext <;> simp [δ]
  have hδ_curve : IsMIntegralCurve δ (mulInvariantVectorField (I := I) u) := by
    intro τ
    have hd1 : HasDerivAt (fun s : ℝ ↦ s • v) v τ := by
      simpa using (hasDerivAt_id τ).smul_const v
    have hd2 : HasDerivAt (fun s : ℝ ↦ s • t) t τ := by
      simpa using (hasDerivAt_id τ).smul_const t
    have hpair : HasFDerivAt (fun s : ℝ ↦ (s • v, s • t))
        (ContinuousLinearMap.toSpanSingleton ℝ (v, t)) τ := by
      have hp := hd1.hasFDerivAt.prodMk hd2.hasFDerivAt
      have heq : (ContinuousLinearMap.toSpanSingleton ℝ v).prod
          (ContinuousLinearMap.toSpanSingleton ℝ t) =
          ContinuousLinearMap.toSpanSingleton ℝ (v, t) := by
        ext1
        simp
      rwa [heq] at hp
    have hmf : HasMFDerivAt 𝓘(ℝ, ℝ) I δ τ
        (ContinuousLinearMap.toSpanSingleton ℝ (v, t)) :=
      hpair.hasMFDerivAt
    have hvel : (mulInvariantVectorField (I := I) u (δ τ) : E) = (v, t) := by
      rw [GroupLieAlgebra.mulInvariantVectorField_apply,
        SimpConnAlmostAbelian.mfderiv_mul_left_real_apply]
      have hu : (u : E) = (v, t) := rfl
      rw [hu]
      exact Prod.ext (expJ_mulVec_of_mem_ker ℵ hv (τ • t)) rfl
    have hL : (ContinuousLinearMap.toSpanSingleton ℝ (v, t) :
          TangentSpace 𝓘(ℝ, ℝ) τ →L[ℝ] TangentSpace I (δ τ)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (I := I) u (δ τ)) := by
      ext1
      change ((1 : ℝ) • (v, t) : E) =
        ((1 : ℝ) • (mulInvariantVectorField (I := I) u (δ τ) : E) : E)
      rw [hvel]
      rfl
    exact hL ▸ hmf
  have heq := eq_mulInvariantIntegralCurve (I := I) (G := SimpConnAlmostAbelian ℵ) u 1 hδ0 hδ_curve
  rw [expG_def, mulInvariantExp_eq_mulInvariantIntegralCurve, ← heq]
  apply SimpConnAlmostAbelian.ext <;> simp [δ]

/-- The complex Lie subalgebra $\ker(J(\aleph)) \oplus \mathbb{C}$ of `AlmostAbelianLieAlg ℵ`. -/
def kerPlusVertSubalgebra (ℵ : MultFunc) : LieSubalgebra ℂ (AlmostAbelianLieAlg ℵ) where
  carrier := {X | jordanMatrix ℵ *ᵥ X.horiz = 0}
  add_mem' {X Y} hX hY := by
    change jordanMatrix ℵ *ᵥ (X.horiz + Y.horiz) = 0
    rw [Matrix.mulVec_add, hX, hY, add_zero]
  zero_mem' := by
    change jordanMatrix ℵ *ᵥ 0 = 0
    exact Matrix.mulVec_zero _
  smul_mem' c {X} hX := by
    change jordanMatrix ℵ *ᵥ (c • X.horiz) = 0
    rw [Matrix.mulVec_smul, hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    change jordanMatrix ℵ *ᵥ ⁅X, Y⁆.horiz = 0
    rw [AlmostAbelianLieAlg.horiz_bracket, hX, hY, smul_zero, smul_zero, sub_zero,
      Matrix.mulVec_zero]

@[simp, grind =]
theorem mem_kerPlusVertSubalgebra_iff {ℵ : MultFunc} {X : AlmostAbelianLieAlg ℵ} :
    X ∈ kerPlusVertSubalgebra ℵ ↔ jordanMatrix ℵ *ᵥ X.horiz = 0 :=
  Iff.rfl

/-- The Lie subalgebra $\ker(J(\aleph)) \oplus \mathbb{C}$ is Abelian. -/
instance instIsLieAbelianKerPlusVertSubalgebra (ℵ : MultFunc) :
    IsLieAbelian (kerPlusVertSubalgebra ℵ) where
  trivial x y := by
    apply Subtype.ext
    have hx : jordanMatrix ℵ *ᵥ (x : AlmostAbelianLieAlg ℵ).horiz = 0 := x.2
    have hy : jordanMatrix ℵ *ᵥ (y : AlmostAbelianLieAlg ℵ).horiz = 0 := y.2
    change ⁅(x : AlmostAbelianLieAlg ℵ), (y : AlmostAbelianLieAlg ℵ)⁆ = 0
    ext <;> simp [hx, hy]

/-- For every element `X` of the Abelian Lie subalgebra `kerPlusVertSubalgebra ℵ`,
`expG ℵ X = SimpConnAlmostAbelian.mk X.horiz X.vert`. -/
theorem expG_of_mem_kerPlusVertSubalgebra {ℵ : MultFunc} {X : AlmostAbelianLieAlg ℵ}
    (hX : X ∈ kerPlusVertSubalgebra ℵ) :
    expG ℵ X = SimpConnAlmostAbelian.mk X.horiz X.vert := by
  conv_lhs => rw [← AlmostAbelianLieAlg.ofProd_horiz_vert X]
  exact expG_eq_mk_of_mem_ker ℵ hX X.vert

/-- On the horizontal Abelian ideal $(v, 0)$, the exponential map is the coordinate identity
`expG ℵ (ofProd (v, 0)) = mk v 0` for all $v \in \mathbb{C}^d$. -/
@[simp]
theorem expG_horiz_zero (ℵ : MultFunc) (v : Fin (multDim ℵ) → ℂ) :
    expG ℵ (AlmostAbelianLieAlg.ofProd (v, 0)) = SimpConnAlmostAbelian.mk v 0 := by
  let E := (Fin (multDim ℵ) → ℂ) × ℂ
  let I := 𝓘(ℝ, E)
  let X : AlmostAbelianLieAlg ℵ := AlmostAbelianLieAlg.ofProd (v, 0)
  let u : GroupLieAlgebra I (SimpConnAlmostAbelian ℵ) := (realGroupLieAlgebraEquiv ℵ).symm X
  let δ : ℝ → SimpConnAlmostAbelian ℵ := fun τ ↦ SimpConnAlmostAbelian.mk (τ • v) 0
  have hδ0 : δ 0 = 1 := by
    apply SimpConnAlmostAbelian.ext <;> simp [δ]
  have hδ_curve : IsMIntegralCurve δ (mulInvariantVectorField (I := I) u) := by
    intro τ
    have hd1 : HasDerivAt (fun s : ℝ ↦ s • v) v τ := by
      simpa using (hasDerivAt_id τ).smul_const v
    have hpair : HasFDerivAt (fun s : ℝ ↦ (s • v, (0 : ℂ)))
        (ContinuousLinearMap.toSpanSingleton ℝ (v, (0 : ℂ))) τ := by
      have hp := hd1.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℂ) τ)
      have heq : (ContinuousLinearMap.toSpanSingleton ℝ v).prod (0 : ℝ →L[ℝ] ℂ) =
          ContinuousLinearMap.toSpanSingleton ℝ (v, (0 : ℂ)) := by
        ext1
        simp
      rwa [heq] at hp
    have hmf : HasMFDerivAt 𝓘(ℝ, ℝ) I δ τ
        (ContinuousLinearMap.toSpanSingleton ℝ (v, (0 : ℂ))) :=
      hpair.hasMFDerivAt
    have hvel : (mulInvariantVectorField (I := I) u (δ τ) : E) = (v, 0) := by
      rw [GroupLieAlgebra.mulInvariantVectorField_apply,
        SimpConnAlmostAbelian.mfderiv_mul_left_real_apply]
      have hu : (u : E) = (v, 0) := rfl
      rw [hu]
      simp only [δ, SimpConnAlmostAbelian.vert_mk, expJ_zero, Matrix.one_mulVec]
      rfl
    have hL : (ContinuousLinearMap.toSpanSingleton ℝ (v, (0 : ℂ)) :
          TangentSpace 𝓘(ℝ, ℝ) τ →L[ℝ] TangentSpace I (δ τ)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField (I := I) u (δ τ)) := by
      ext1
      change ((1 : ℝ) • (v, (0 : ℂ)) : E) =
        ((1 : ℝ) • (mulInvariantVectorField (I := I) u (δ τ) : E) : E)
      rw [hvel]
      rfl
    exact hL ▸ hmf
  have heq := eq_mulInvariantIntegralCurve (I := I) (G := SimpConnAlmostAbelian ℵ) u 1 hδ0 hδ_curve
  rw [expG_def, mulInvariantExp_eq_mulInvariantIntegralCurve, ← heq]
  apply SimpConnAlmostAbelian.ext <;> simp [δ]

/-- Lie algebra $(d+2) \times (d+2)$ matrix representation
$\begin{pmatrix} 0 & 0 & 0 \\ v & t J(\aleph) & 0 \\ t & 0 & 0 \end{pmatrix}$ of
`X = (v, t) ∈ AlmostAbelianLieAlg ℵ`. -/
def lieRepMatrix (ℵ : MultFunc) (X : AlmostAbelianLieAlg ℵ) :
    Matrix (RepIdx ℵ) (RepIdx ℵ) ℂ
  | Sum.inl (), Sum.inl () => 0
  | Sum.inl (), Sum.inr _ => 0
  | Sum.inr (Sum.inl i), Sum.inl () => X.horiz i
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => (X.vert • jordanMatrix ℵ) i j
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ()) => 0
  | Sum.inr (Sum.inr ()), Sum.inl () => X.vert
  | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => 0

/-- `lieRepMatrix ℵ` intertwines the Lie bracket of `AlmostAbelianLieAlg ℵ` with the matrix
commutator. -/
theorem lieRepMatrix_bracket (ℵ : MultFunc) (X Y : AlmostAbelianLieAlg ℵ) :
    lieRepMatrix ℵ ⁅X, Y⁆ =
      lieRepMatrix ℵ X * lieRepMatrix ℵ Y - lieRepMatrix ℵ Y * lieRepMatrix ℵ X := by
  ext a b
  rcases a with ⟨⟩ | i | ⟨⟩ <;> rcases b with ⟨⟩ | j | ⟨⟩
  · simp [lieRepMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [lieRepMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [lieRepMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp only [lieRepMatrix, AlmostAbelianLieAlg.horiz_bracket, Pi.sub_apply, Pi.smul_apply,
      Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc, mul_zero, zero_mul, zero_add, add_zero]
  · have hcomm : (X.vert • jordanMatrix ℵ) * (Y.vert • jordanMatrix ℵ) =
        (Y.vert • jordanMatrix ℵ) * (X.vert • jordanMatrix ℵ) :=
      (((Commute.refl (jordanMatrix ℵ)).smul_left X.vert).smul_right Y.vert).eq
    have hij := congrFun (congrFun hcomm i) j
    simp only [Matrix.mul_apply] at hij
    simp only [lieRepMatrix, AlmostAbelianLieAlg.vert_bracket, zero_smul, Matrix.zero_apply,
      Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, mul_zero, zero_add, add_zero, hij,
      sub_self]
  · simp [lieRepMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [lieRepMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [lieRepMatrix, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [lieRepMatrix, Matrix.mul_apply, Fintype.sum_sum_type]

@[simp, grind =]
theorem lieRepMatrix_inl (ℵ : MultFunc) (X : AlmostAbelianLieAlg ℵ) (u : Unit) (b : RepIdx ℵ) :
    lieRepMatrix ℵ X (Sum.inl u) b = 0 := by
  rcases b with _ | _ | _ <;> rfl

@[simp, grind =]
theorem lieRepMatrix_inr_inl_inl (ℵ : MultFunc) (X : AlmostAbelianLieAlg ℵ)
    (i : Fin (multDim ℵ)) (u : Unit) :
    lieRepMatrix ℵ X (Sum.inr (Sum.inl i)) (Sum.inl u) = X.horiz i := by
  rfl

@[simp, grind =]
theorem lieRepMatrix_inr_inl_inr_inl (ℵ : MultFunc) (X : AlmostAbelianLieAlg ℵ)
    (i j : Fin (multDim ℵ)) :
    lieRepMatrix ℵ X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) =
      (X.vert • jordanMatrix ℵ) i j := by
  rfl

@[simp, grind =]
theorem lieRepMatrix_inr_inl_inr_inr (ℵ : MultFunc) (X : AlmostAbelianLieAlg ℵ)
    (i : Fin (multDim ℵ)) (u : Unit) :
    lieRepMatrix ℵ X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr u)) = 0 := by
  rfl

@[simp, grind =]
theorem lieRepMatrix_inr_inr_inl (ℵ : MultFunc) (X : AlmostAbelianLieAlg ℵ) (u v : Unit) :
    lieRepMatrix ℵ X (Sum.inr (Sum.inr u)) (Sum.inl v) = X.vert := by
  rfl

@[simp, grind =]
theorem lieRepMatrix_inr_inr_inr_inl (ℵ : MultFunc) (X : AlmostAbelianLieAlg ℵ) (u : Unit)
    (j : Fin (multDim ℵ)) :
    lieRepMatrix ℵ X (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inl j)) = 0 := by
  rfl

@[simp, grind =]
theorem lieRepMatrix_inr_inr_inr_inr (ℵ : MultFunc) (X : AlmostAbelianLieAlg ℵ) (u v : Unit) :
    lieRepMatrix ℵ X (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inr v)) = 0 := by
  rfl

/-- Matrix exponential companion to `expG_eq_mk_of_mem_ker`: when `jordanMatrix ℵ *ᵥ v = 0`,
exponentiating `lieRepMatrix ℵ (ofProd (v, t))` produces `repMatrix ℵ (mk v t)`. -/
theorem exp_lieRepMatrix_of_mem_ker (ℵ : MultFunc) {v : Fin (multDim ℵ) → ℂ}
    (hv : jordanMatrix ℵ *ᵥ v = 0) (t : ℂ) :
    NormedSpace.exp (lieRepMatrix ℵ (AlmostAbelianLieAlg.ofProd (v, t))) =
      repMatrix ℵ (SimpConnAlmostAbelian.mk v t) := by
  let A := lieRepMatrix ℵ (AlmostAbelianLieAlg.ofProd (v, t))
  have htop : ∀ (k : ℕ) (u : Unit) (b : RepIdx ℵ), (A ^ (k + 1)) (Sum.inl u) b = 0 := by
    intro k u b
    rw [pow_succ', Matrix.mul_apply]
    simp [A]
  have hright : ∀ (k : ℕ) (a : RepIdx ℵ) (w : Unit),
      (A ^ (k + 1)) a (Sum.inr (Sum.inr w)) = 0 := by
    intro k a w
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type]
    simp [A]
  have hmid : ∀ (k : ℕ) (i j : Fin (multDim ℵ)),
      (A ^ k) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) =
        ((t • jordanMatrix ℵ) ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      simp [Matrix.one_apply]
    | succ k ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
      simp [A, ih]
  have hbot_mid : ∀ (k : ℕ) (u : Unit) (j : Fin (multDim ℵ)),
      (A ^ k) (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inl j)) = 0 := by
    intro k u j
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ', Matrix.mul_apply, Fintype.sum_sum_type]
      cases k with
      | zero => simp [A, Matrix.one_apply]
      | succ m => simp [A, htop]
  have hbot_left : ∀ (m : ℕ) (u w : Unit),
      (A ^ (m + 2)) (Sum.inr (Sum.inr u)) (Sum.inl w) = 0 := by
    intro m u w
    rw [pow_succ' A (m + 1), Matrix.mul_apply, Fintype.sum_sum_type]
    simp [A, htop]
  have hmid_left : ∀ (m : ℕ) (i : Fin (multDim ℵ)) (w : Unit),
      (A ^ (m + 2)) (Sum.inr (Sum.inl i)) (Sum.inl w) = 0 := by
    intro m i w
    rw [pow_succ A (m + 1), Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, A,
      lieRepMatrix_inl, mul_zero, zero_add, hright, zero_mul, add_zero,
      lieRepMatrix_inr_inl_inl, AlmostAbelianLieAlg.horiz_ofProd, hmid]
    have hzero : ((t • jordanMatrix ℵ) ^ (m + 1)) *ᵥ v = 0 := by
      rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hv, smul_zero, Matrix.mulVec_zero]
    simpa [Matrix.mulVec, dotProduct] using congrFun hzero i
  ext a b
  rcases a with u | i | u <;> rcases b with w | j | w
  · simp only [repMatrix_inl_inl]
    have hsum := Matrix.exp_series_hasSum_exp_apply A (Sum.inl u) (Sum.inl w)
    have hterm : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A ^ k) (Sum.inl u) (Sum.inl w)) =
        fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0 := by
      funext k
      cases k with
      | zero => simp
      | succ m => simp [htop]
    rw [hterm] at hsum
    exact hsum.unique (hasSum_ite_eq 0 (1 : ℂ))
  · simp only [repMatrix_inl_inr]
    have hsum := Matrix.exp_series_hasSum_exp_apply A (Sum.inl u) (Sum.inr (Sum.inl j))
    have hterm : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
          (A ^ k) (Sum.inl u) (Sum.inr (Sum.inl j))) = 0 := by
      funext k
      cases k with
      | zero => simp
      | succ m => simp [htop]
    rw [hterm] at hsum
    exact hsum.unique hasSum_zero
  · simp only [repMatrix_inl_inr]
    have hsum := Matrix.exp_series_hasSum_exp_apply A (Sum.inl u) (Sum.inr (Sum.inr w))
    have hterm : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
          (A ^ k) (Sum.inl u) (Sum.inr (Sum.inr w))) = 0 := by
      funext k
      cases k with
      | zero => simp
      | succ m => simp [htop]
    rw [hterm] at hsum
    exact hsum.unique hasSum_zero
  · simp only [repMatrix_inr_inl_inl, SimpConnAlmostAbelian.horiz_mk]
    have hsum := Matrix.exp_series_hasSum_exp_apply A (Sum.inr (Sum.inl i)) (Sum.inl w)
    have hterm : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
          (A ^ k) (Sum.inr (Sum.inl i)) (Sum.inl w)) =
        fun k : ℕ ↦ if k = 1 then v i else 0 := by
      funext k
      rcases k with _ | _ | m
      · simp
      · simp [A]
      · simp [hmid_left]
    rw [hterm] at hsum
    exact hsum.unique (hasSum_ite_eq 1 (v i))
  · simp only [repMatrix_inr_inl_inr_inl, SimpConnAlmostAbelian.vert_mk, expJ_def]
    exact Matrix.exp_apply_eq_of_forall_pow_apply_eq A (t • jordanMatrix ℵ)
      (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) i j (fun k ↦ hmid k i j)
  · simp only [repMatrix_inr_inl_inr_inr]
    have hsum := Matrix.exp_series_hasSum_exp_apply A
      (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr w))
    have hterm : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
          (A ^ k) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr w))) = 0 := by
      funext k
      cases k with
      | zero => simp
      | succ m => simp [hright]
    rw [hterm] at hsum
    exact hsum.unique hasSum_zero
  · simp only [repMatrix_inr_inr_inl, SimpConnAlmostAbelian.vert_mk]
    have hsum := Matrix.exp_series_hasSum_exp_apply A (Sum.inr (Sum.inr u)) (Sum.inl w)
    have hterm : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
          (A ^ k) (Sum.inr (Sum.inr u)) (Sum.inl w)) =
        fun k : ℕ ↦ if k = 1 then t else 0 := by
      funext k
      rcases k with _ | _ | m
      · simp
      · simp [A]
      · simp [hbot_left]
    rw [hterm] at hsum
    exact hsum.unique (hasSum_ite_eq 1 t)
  · simp only [repMatrix_inr_inr_inr_inl]
    have hsum := Matrix.exp_series_hasSum_exp_apply A
      (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inl j))
    have hterm : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
          (A ^ k) (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inl j))) = 0 := by
      funext k
      simp [hbot_mid]
    rw [hterm] at hsum
    exact hsum.unique hasSum_zero
  · simp only [repMatrix_inr_inr_inr_inr]
    have hsum := Matrix.exp_series_hasSum_exp_apply A
      (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inr w))
    have hterm : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) •
          (A ^ k) (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inr w))) =
        fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0 := by
      funext k
      cases k with
      | zero => simp
      | succ m => simp [hright]
    rw [hterm] at hsum
    exact hsum.unique (hasSum_ite_eq 0 (1 : ℂ))

end ExponentialMap

/-! ### 3. Exponential of the Lie algebra center -/

section CenterExp

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- On any finite-dimensional Hausdorff connected smooth Lie group $G$, the exponential of any
central element $X \in Z(\mathfrak{g})$ lies in the group center $Z(G)$. -/
theorem lieExp_mem_center_of_mem_center
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [PreconnectedSpace G]
    {X : LeftInvariantDerivation I G}
    (hX : X ∈ LieAlgebra.center ℝ (LeftInvariantDerivation I G)) :
    lieExp X ∈ Subgroup.center G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hmem : X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) (Subgroup.center G) := by
    rw [TauCeti.Lie.lieSubalgebraOfSubgroup_center]
    exact hX
  exact TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup Subgroup.isClosed_center hmem

/-- Image formulation of `lieExp_mem_center_of_mem_center`:
$\exp_G(Z(\mathfrak{g})) \subseteq Z(G)$ for any connected finite-dimensional smooth Lie group. -/
theorem lieExp_image_center_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [PreconnectedSpace G] :
    lieExp (I := I) '' (LieAlgebra.center ℝ (LeftInvariantDerivation I G) : Set _) ⊆
      (Subgroup.center G : Set G) := by
  rintro _ ⟨X, hX, rfl⟩
  exact lieExp_mem_center_of_mem_center hX

/-- Specialization to `SimpConnAlmostAbelian ℵ`:
$\exp_G(Z(\mathfrak{aA}(\aleph))) \subseteq Z(G)$. -/
theorem expG_image_center_subset (ℵ : MultFunc) :
    expG ℵ '' (LieAlgebra.center ℂ (AlmostAbelianLieAlg ℵ) : Set _) ⊆
      (Subgroup.center (SimpConnAlmostAbelian ℵ) : Set _) := by
  rintro _ ⟨X, hX, rfl⟩
  rw [SetLike.mem_coe, LieModule.mem_maxTrivSubmodule] at hX
  let D := (leftInvariantDerivationEquivAlmostAbelianLieAlg ℵ).symm X
  have hD : D ∈ LieAlgebra.center ℝ
      (LeftInvariantDerivation 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ)) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro Y
    apply (leftInvariantDerivationEquivAlmostAbelianLieAlg ℵ).injective
    simp only [D, LieEquiv.coe_toLieHom, LieEquiv.map_lie, map_zero, LieEquiv.apply_symm_apply]
    exact hX _
  have hexp := lieExp_mem_center_of_mem_center hD
  rwa [lieExp_eq_expG, LieEquiv.apply_symm_apply] at hexp

end CenterExp

/-! ### 4. Structure and identity component of the center -/

/-- Explicit characterization of the center of `SimpConnAlmostAbelian ℵ` for all `ℵ`:
`[u, s] ∈ Z(G) ↔ J(ℵ) *ᵥ u = 0 ∧ expJ ℵ s = 1`. -/
theorem mem_center_iff (ℵ : MultFunc) (u : Fin (multDim ℵ) → ℂ) (s : ℂ) :
    SimpConnAlmostAbelian.mk u s ∈ Subgroup.center (SimpConnAlmostAbelian ℵ) ↔
      jordanMatrix ℵ *ᵥ u = 0 ∧ expJ ℵ s = 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hc
    have hexp : expJ ℵ s = 1 := by
      ext i j
      have hj := congrFun (congrArg SimpConnAlmostAbelian.horiz
        (hc (SimpConnAlmostAbelian.mk (Pi.single j 1) 0))) i
      simp only [SimpConnAlmostAbelian.mk_mul_mk, SimpConnAlmostAbelian.horiz_mk,
        Pi.add_apply, Matrix.mulVec_single_one, Matrix.col_apply, expJ_zero,
        Matrix.one_mulVec] at hj
      have hij : expJ ℵ s i j = (Pi.single j (1 : ℂ) : Fin (multDim ℵ) → ℂ) i := by
        linear_combination -hj
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hij
    refine ⟨?_, hexp⟩
    have hcurve : ∀ τ : ℝ, expJ ℵ (Complex.ofRealCLM τ) *ᵥ u = u := by
      intro τ
      have hτ := congrArg SimpConnAlmostAbelian.horiz
        (hc (SimpConnAlmostAbelian.mk 0 (Complex.ofRealCLM τ)))
      simpa [SimpConnAlmostAbelian.mk_mul_mk] using hτ
    have hd1 : HasDerivAt (fun τ : ℝ ↦ expJ ℵ (Complex.ofRealCLM τ) *ᵥ u)
        (jordanMatrix ℵ *ᵥ u) 0 := by
      have hc1 : HasDerivAt (fun t : ℂ ↦ expJ ℵ t *ᵥ u) (jordanMatrix ℵ *ᵥ u) 0 := by
        simpa using hasDerivAt_expJ_mulVec ℵ u 0
      have hc2 := hc1.scomp_of_eq (0 : ℝ) (Complex.ofRealCLM.hasDerivAt (x := 0))
        (map_zero Complex.ofRealCLM).symm
      simpa [Function.comp_def] using hc2
    have hd0 : HasDerivAt (fun _ : ℝ ↦ u) 0 0 := hasDerivAt_const 0 u
    simp_rw [hcurve] at hd1
    exact hd1.unique hd0
  · rintro ⟨hu, hs⟩ g
    apply SimpConnAlmostAbelian.ext
    · have hg : expJ ℵ g.vert *ᵥ u = u := expJ_mulVec_of_mem_ker ℵ hu g.vert
      simp [hg, hs, add_comm]
    · simp [add_comm]

/-- Coordinate characterization of membership in `Subgroup.center (SimpConnAlmostAbelian ℵ)`. -/
theorem mem_center_simpConnAlmostAbelian_iff {ℵ : MultFunc} {g : SimpConnAlmostAbelian ℵ} :
    g ∈ Subgroup.center (SimpConnAlmostAbelian ℵ) ↔
      jordanMatrix ℵ *ᵥ g.horiz = 0 ∧ expJ ℵ g.vert = 1 := by
  conv_lhs => rw [← SimpConnAlmostAbelian.mk_horiz_vert g]
  exact mem_center_iff ℵ g.horiz g.vert

/-- Central vertical subgroup $T_\aleph = \{[0, s] \mid e^{s J(\aleph)} = I\}$ inside
`SimpConnAlmostAbelian ℵ`. -/
def centralTorusSubgroup (ℵ : MultFunc) : Subgroup (SimpConnAlmostAbelian ℵ) where
  carrier := {g | g.horiz = 0 ∧ expJ ℵ g.vert = 1}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · simp [ha.1, hb.1]
    · simp [expJ_add, ha.2, hb.2]
  one_mem' := by simp
  inv_mem' {a} ha := by
    refine ⟨?_, ?_⟩
    · simp [ha.1]
    · have h := expJ_neg_mul ℵ a.vert
      rw [ha.2, mul_one] at h
      exact h

@[simp, grind =]
theorem mem_centralTorusSubgroup_iff {ℵ : MultFunc} {g : SimpConnAlmostAbelian ℵ} :
    g ∈ centralTorusSubgroup ℵ ↔ g.horiz = 0 ∧ expJ ℵ g.vert = 1 :=
  Iff.rfl

/-- Additive subgroup $\widetilde{T}_\aleph = \{(0, s) \in \mathfrak{aA}(\aleph) \mid
e^{s J(\aleph)} = I\}$ of the Lie algebra lifting `centralTorusSubgroup ℵ` along `expG ℵ`. -/
def centralTorusLieAddSubgroup (ℵ : MultFunc) : AddSubgroup (AlmostAbelianLieAlg ℵ) where
  carrier := {X | X.horiz = 0 ∧ expJ ℵ X.vert = 1}
  add_mem' {X Y} hX hY := ⟨by simp [hX.1, hY.1], by simp [expJ_add, hX.2, hY.2]⟩
  zero_mem' := by simp
  neg_mem' {X} hX := by
    refine ⟨by simp [hX.1], ?_⟩
    have h := expJ_neg_mul ℵ X.vert
    rw [hX.2, mul_one] at h
    exact h

@[simp, grind =]
theorem mem_centralTorusLieAddSubgroup_iff {ℵ : MultFunc} {X : AlmostAbelianLieAlg ℵ} :
    X ∈ centralTorusLieAddSubgroup ℵ ↔ X.horiz = 0 ∧ expJ ℵ X.vert = 1 :=
  Iff.rfl

/-- Every element of `centralTorusSubgroup ℵ` lies in `Subgroup.center (SimpConnAlmostAbelian ℵ)`.
-/
theorem centralTorusSubgroup_le_center (ℵ : MultFunc) :
    centralTorusSubgroup ℵ ≤ Subgroup.center (SimpConnAlmostAbelian ℵ) := by
  intro g hg
  rw [mem_center_simpConnAlmostAbelian_iff]
  exact ⟨by simp [hg.1], hg.2⟩

private theorem nhds_zero_expJ_eq_one {ℵ : MultFunc} (hℵ : IsAlmostAbelianMult ℵ) :
    ∃ r > 0, ∀ s : ℂ, ‖s‖ < r → expJ ℵ s = 1 → s = 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin (multDim ℵ), jordanMatrix ℵ i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact (isAlmostAbelianMult_iff.mp hℵ) (Matrix.ext hall)
  have hd : HasDerivAt (fun s : ℂ ↦ expJ ℵ s i j) (jordanMatrix ℵ i j) 0 := by
    simpa using hasDerivAt_expJ_apply ℵ i j 0
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hd
  have hbound := hd.def (half_pos (norm_pos_iff.mpr hij))
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨r, hr, hball⟩ := hbound
  refine ⟨r, hr, fun s hs hexp ↦ ?_⟩
  by_contra hs0
  have hdist : dist s 0 < r := by simpa using hs
  have hineq := hball hdist
  simp only [zero_add, hexp, expJ_zero, sub_self, zero_sub, norm_neg, smul_eq_mul,
    norm_mul] at hineq
  have hpos : 0 < ‖s‖ * ‖jordanMatrix ℵ i j‖ :=
    mul_pos (norm_pos_iff.mpr hs0) (norm_pos_iff.mpr hij)
  linarith

/-- When `IsAlmostAbelianMult ℵ` holds ($J(\aleph) \neq 0$), the central subgroup
`centralTorusSubgroup ℵ` is discrete. -/
theorem discreteTopology_centralTorusSubgroup {ℵ : MultFunc} (hℵ : IsAlmostAbelianMult ℵ) :
    DiscreteTopology (centralTorusSubgroup ℵ) := by
  obtain ⟨r, hr, hiso⟩ := nhds_zero_expJ_eq_one hℵ
  rw [discreteTopology_iff_isOpen_singleton_one]
  let U : Set (SimpConnAlmostAbelian ℵ) := {g | ‖g.vert‖ < r}
  have hUopen : IsOpen U :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hinter : ((↑) ⁻¹' U : Set (centralTorusSubgroup ℵ)) = {1} := by
    ext ⟨g, hg⟩
    simp only [Set.mem_preimage, U, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff,
      Subgroup.coe_one]
    constructor
    · intro hnorm
      have hs0 : g.vert = 0 := hiso g.vert hnorm hg.2
      apply SimpConnAlmostAbelian.ext
      · exact hg.1
      · exact hs0
    · rintro rfl
      simpa using hr
  rw [← hinter]
  exact hUopen.preimage continuous_subtype_val

/-- Multiplicative factorization of the center of `SimpConnAlmostAbelian ℵ` for an almost Abelian
multiplicity function `ℵ`: $Z(G) = \exp_G(Z(\mathfrak{aA}(\aleph))) \cdot T_\aleph$. -/
theorem center_eq_image_expG_mul_centralTorus {ℵ : MultFunc} (hℵ : IsAlmostAbelianMult ℵ) :
    (Subgroup.center (SimpConnAlmostAbelian ℵ) : Set (SimpConnAlmostAbelian ℵ)) =
      (expG ℵ '' (LieAlgebra.center ℂ (AlmostAbelianLieAlg ℵ) : Set _)) *
        (centralTorusSubgroup ℵ : Set (SimpConnAlmostAbelian ℵ)) := by
  ext g
  constructor
  · intro hg
    rw [SetLike.mem_coe, mem_center_simpConnAlmostAbelian_iff] at hg
    refine ⟨SimpConnAlmostAbelian.mk g.horiz 0, ?_, SimpConnAlmostAbelian.mk 0 g.vert, ?_, ?_⟩
    · refine ⟨AlmostAbelianLieAlg.ofProd (g.horiz, 0), ?_, expG_horiz_zero ℵ g.horiz⟩
      rw [SetLike.mem_coe, mem_center_almostAbelianLieAlg_iff hℵ]
      exact ⟨hg.1, rfl⟩
    · exact ⟨rfl, hg.2⟩
    · apply SimpConnAlmostAbelian.ext <;> simp
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact (Subgroup.center (SimpConnAlmostAbelian ℵ)).mul_mem
      (expG_image_center_subset ℵ ha) (centralTorusSubgroup_le_center ℵ hb)

/-- Internal direct-product isomorphism $Z(G) \simeq \ker J(\aleph) \times T_\aleph$. -/
def centerMulEquiv (ℵ : MultFunc) :
    Subgroup.center (SimpConnAlmostAbelian ℵ) ≃*
      Multiplicative (LinearMap.ker (Matrix.mulVecLin (jordanMatrix ℵ))) ×
        centralTorusSubgroup ℵ where
  toFun z :=
    (Multiplicative.ofAdd ⟨z.1.horiz, (mem_center_simpConnAlmostAbelian_iff.mp z.2).1⟩,
     ⟨SimpConnAlmostAbelian.mk 0 z.1.vert, rfl, (mem_center_simpConnAlmostAbelian_iff.mp z.2).2⟩)
  invFun p :=
    ⟨SimpConnAlmostAbelian.mk (Multiplicative.toAdd p.1).1 p.2.1.vert, by
      rw [mem_center_iff]
      exact ⟨(Multiplicative.toAdd p.1).2, p.2.2.2⟩⟩
  left_inv z := by
    apply Subtype.ext
    exact SimpConnAlmostAbelian.mk_horiz_vert z.1
  right_inv p := by
    rcases p with ⟨u, ⟨t, ht⟩⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    apply SimpConnAlmostAbelian.ext
    · exact ht.1.symm
    · rfl
  map_mul' z₁ z₂ := by
    have hz₁ := mem_center_simpConnAlmostAbelian_iff.mp z₁.2
    refine Prod.ext ?_ (Subtype.ext ?_)
    · apply Multiplicative.toAdd.injective
      apply Subtype.ext
      simp [hz₁.2]
    · apply SimpConnAlmostAbelian.ext <;> simp

@[simp]
theorem centerMulEquiv_symm_apply_coe (ℵ : MultFunc)
    (u : Multiplicative (LinearMap.ker (Matrix.mulVecLin (jordanMatrix ℵ))))
    (t : centralTorusSubgroup ℵ) :
    (((centerMulEquiv ℵ).symm (u, t) : Subgroup.center (SimpConnAlmostAbelian ℵ)) :
      SimpConnAlmostAbelian ℵ) =
      SimpConnAlmostAbelian.mk (Multiplicative.toAdd u).1 t.1.vert := by
  rfl

/-- Exponential-sum description of the center of `SimpConnAlmostAbelian ℵ` for an almost Abelian
multiplicity function `ℵ`: $Z(G) = \exp_G(Z(\mathfrak{aA}(\aleph)) + \widetilde{T}_\aleph)$. -/
theorem center_eq_image_expG_add_centralTorus {ℵ : MultFunc} (hℵ : IsAlmostAbelianMult ℵ) :
    (Subgroup.center (SimpConnAlmostAbelian ℵ) : Set (SimpConnAlmostAbelian ℵ)) =
      expG ℵ ''
        ((LieAlgebra.center ℂ (AlmostAbelianLieAlg ℵ) : Set (AlmostAbelianLieAlg ℵ)) +
          (centralTorusLieAddSubgroup ℵ : Set (AlmostAbelianLieAlg ℵ))) := by
  ext g
  constructor
  · intro hg
    rw [SetLike.mem_coe, mem_center_simpConnAlmostAbelian_iff] at hg
    refine ⟨AlmostAbelianLieAlg.ofProd (g.horiz, g.vert), ?_, ?_⟩
    · refine ⟨AlmostAbelianLieAlg.ofProd (g.horiz, 0), ?_,
        AlmostAbelianLieAlg.ofProd (0, g.vert), ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_center_almostAbelianLieAlg_iff hℵ]
        exact ⟨hg.1, rfl⟩
      · exact ⟨rfl, hg.2⟩
      · ext <;> simp
    · rw [expG_eq_mk_of_mem_ker ℵ hg.1 g.vert, SimpConnAlmostAbelian.mk_horiz_vert]
  · rintro ⟨_, ⟨X, hX, Y, hY, rfl⟩, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, mem_center_almostAbelianLieAlg_iff hℵ] at hX
    have hsum : X + Y = AlmostAbelianLieAlg.ofProd (X.horiz, Y.vert) := by
      ext
      · simp [hY.1]
      · simp [hX.2]
    rw [SetLike.mem_coe, hsum, expG_eq_mk_of_mem_ker ℵ hX.1 Y.vert, mem_center_iff]
    exact ⟨hX.1, hY.2⟩

/-- Identity component of the center of `SimpConnAlmostAbelian ℵ` when `IsAlmostAbelianMult ℵ`:
$Z(G)_0 = \{[u, 0] \mid J(\aleph) u = 0\}$. -/
theorem image_connectedComponent_center {ℵ : MultFunc} (hℵ : IsAlmostAbelianMult ℵ) :
    Subtype.val '' connectedComponent (1 : Subgroup.center (SimpConnAlmostAbelian ℵ)) =
      {g : SimpConnAlmostAbelian ℵ | jordanMatrix ℵ *ᵥ g.horiz = 0 ∧ g.vert = 0} := by
  have : DiscreteTopology (centralTorusSubgroup ℵ) := discreteTopology_centralTorusSubgroup hℵ
  let projT : Subgroup.center (SimpConnAlmostAbelian ℵ) → centralTorusSubgroup ℵ :=
    fun z ↦ ⟨SimpConnAlmostAbelian.mk 0 z.1.vert, rfl,
      (mem_center_simpConnAlmostAbelian_iff.mp z.2).2⟩
  have hproj_cont : Continuous projT := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)
  ext g
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz_center := mem_center_simpConnAlmostAbelian_iff.mp z.2
    refine ⟨hz_center.1, ?_⟩
    have himg : IsPreconnected (projT '' connectedComponent 1) :=
      isPreconnected_connectedComponent.image projT hproj_cont.continuousOn
    have h1mem : projT 1 ∈ projT '' connectedComponent 1 :=
      ⟨1, mem_connectedComponent, rfl⟩
    have hzmem : projT z ∈ projT '' connectedComponent 1 := ⟨z, hz, rfl⟩
    have heq := himg.subsingleton hzmem h1mem
    simpa [projT, Subtype.ext_iff] using heq
  · rintro ⟨hu, ht⟩
    have hg : g ∈ Subgroup.center (SimpConnAlmostAbelian ℵ) := by
      rw [mem_center_simpConnAlmostAbelian_iff, ht]
      exact ⟨hu, expJ_zero ℵ⟩
    refine ⟨⟨g, hg⟩, ?_, rfl⟩
    let γ : ℝ → Subgroup.center (SimpConnAlmostAbelian ℵ) := fun τ ↦
      ⟨SimpConnAlmostAbelian.mk (τ • g.horiz) 0, by
        rw [mem_center_iff]
        exact ⟨by simp [Matrix.mulVec_smul, hu], expJ_zero ℵ⟩⟩
    have hγ_cont : Continuous γ :=
      Continuous.subtype_mk
        ((continuous_id.smul continuous_const).prodMk continuous_const) _
    have hγ0 : γ 0 = 1 := by
      apply Subtype.ext
      apply SimpConnAlmostAbelian.ext <;> simp [γ]
    have hγ1 : γ 1 = ⟨g, hg⟩ := by
      apply Subtype.ext
      apply SimpConnAlmostAbelian.ext <;> simp [γ, ht]
    rw [← hγ0, ← hγ1]
    exact isPreconnected_univ.image γ hγ_cont.continuousOn |>.subset_connectedComponent
      ⟨0, trivial, rfl⟩ ⟨1, trivial, rfl⟩

/-- Preimage of the identity component $Z(G)_0$ of the center under the exponential map:
$\exp_G^{-1}(Z(G)_0) = Z(\mathfrak{aA}(\aleph))$ for every multiplicity function $\aleph$. -/
theorem preimage_expG_center_connectedComponent (ℵ : MultFunc) :
    expG ℵ ⁻¹'
        (Subtype.val '' connectedComponent (1 : Subgroup.center (SimpConnAlmostAbelian ℵ))) =
      (LieAlgebra.center ℂ (AlmostAbelianLieAlg ℵ) : Set (AlmostAbelianLieAlg ℵ)) := by
  by_cases hℵ : IsAlmostAbelianMult ℵ
  · rw [image_connectedComponent_center hℵ]
    ext X
    rw [Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe,
      mem_center_almostAbelianLieAlg_iff hℵ]
    constructor
    · rintro ⟨hu, ht⟩
      rw [vert_expG] at ht
      have hX : X = AlmostAbelianLieAlg.ofProd (X.horiz, 0) := by
        ext
        · rfl
        · exact ht
      rw [hX, expG_horiz_zero, SimpConnAlmostAbelian.horiz_mk] at hu
      exact ⟨hu, ht⟩
    · rintro ⟨hu, ht⟩
      have hX : X = AlmostAbelianLieAlg.ofProd (X.horiz, 0) := by
        ext
        · rfl
        · exact ht
      rw [hX, expG_horiz_zero]
      exact ⟨hu, rfl⟩
  · have hJ0 : jordanMatrix ℵ = 0 := not_not.mp (isAlmostAbelianMult_iff.not.mp hℵ)
    have hcenterG : Subgroup.center (SimpConnAlmostAbelian ℵ) = ⊤ := by
      ext g
      simp only [Subgroup.mem_top, iff_true, mem_center_simpConnAlmostAbelian_iff]
      exact ⟨by simp [hJ0], expJ_eq_one_of_jordanMatrix_eq_zero hJ0 g.vert⟩
    have hconn :
        Subtype.val '' connectedComponent (1 : Subgroup.center (SimpConnAlmostAbelian ℵ)) =
          Set.univ := by
      ext g
      simp only [Set.mem_univ, iff_true]
      have hg : g ∈ Subgroup.center (SimpConnAlmostAbelian ℵ) := by simp [hcenterG]
      refine ⟨⟨g, hg⟩, ?_, rfl⟩
      let γ : ℝ → Subgroup.center (SimpConnAlmostAbelian ℵ) := fun τ ↦
        ⟨SimpConnAlmostAbelian.mk (τ • g.horiz) (τ • g.vert), by simp [hcenterG]⟩
      have hγ_cont : Continuous γ :=
        Continuous.subtype_mk
          ((continuous_id.smul continuous_const).prodMk
            (continuous_id.smul continuous_const)) _
      have hγ0 : γ 0 = 1 := by
        apply Subtype.ext
        apply SimpConnAlmostAbelian.ext <;> simp [γ]
      have hγ1 : γ 1 = ⟨g, hg⟩ := by
        apply Subtype.ext
        apply SimpConnAlmostAbelian.ext <;> simp [γ]
      rw [← hγ0, ← hγ1]
      exact isPreconnected_univ.image γ hγ_cont.continuousOn |>.subset_connectedComponent
        ⟨0, trivial, rfl⟩ ⟨1, trivial, rfl⟩
    have hcenterLie : LieAlgebra.center ℂ (AlmostAbelianLieAlg ℵ) = ⊤ := by
      ext X
      simp only [LieSubmodule.mem_top, iff_true, LieModule.mem_maxTrivSubmodule]
      intro Y
      ext <;> simp [hJ0]
    rw [hconn, Set.preimage_univ, hcenterLie]
    ext X
    simp

end Papers.arxiv_2308_09203

end
