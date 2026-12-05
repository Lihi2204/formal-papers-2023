module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Fang, Xiaolei Li, Lihua Xie,
   "Angle-Displacement Rigidity Theory with Application to Distributed Network Localization",
   arXiv:2312.11888 (v1), https://arxiv.org/abs/2312.11888, DOI:
   https://doi.org/10.1109/TAC.2020.3012630. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11888.RigidityFunctions

import PaperLib.Geometry.Euclidean.CayleyTransform
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Angle-Displacement Rigidity Matrix and Trivial Motions

This module formalizes the angle-displacement rigidity operator and matrix $R(p)$, direct
similarity invariance of the rigidity kernel and rank, the 7-dimensional trivial motion subspace
$S = S_t + S_r + S_s$, and Lemma 2 under standard Lean axioms.

## Main declarations

- **Rigidity operators and matrices**: `rigidityMapOn`, `rigidityMatrixOn`,
  `rigidityMatrixOn_mulVec_eq`, `rigidityMap`, `rigidityMatrix`, `anchorRigidityMap`,
  `anchorRigidityMatrix`, `anchorRigidityMap_inl_eq_zero_of_anchor_zero`,
  `anchorRigidityMap_eq_of_eqOn_anchors`, `anchorRigidityMatrix_eq_of_eqOn_anchors`.
- **Direct similarity invariance**: `kerRigidityMapOnEquivOfAreDirectlySimilar`,
  `finrank_ker_rigidityMapOn_of_areDirectlySimilar`,
  `finrank_range_rigidityMapOn_of_areDirectlySimilar`.
- **Trivial motion subspaces (Lemma 2)**: `transMotionSubspace`, `rotMotionSubspace`,
  `scaleMotionSubspace`, `trivialMotionSubspace`, `mem_trivialMotionSubspace_iff`,
  `trivialMotionSubspace_le_ker_rigidityMapOn`, `trivialMotionLinearEquivOfNotCollinear`,
  `finrank_trivialMotionSubspace_eq_seven_of_not_collinear`,
  `exists_not_collinear_of_finrank_trivialMotionSubspace_eq_seven`.

## Source correspondence

Formalized from `bare_jrnl.tex` (`arXiv:2312.11888v1`):
- Section III.A: rigidity matrix Eq. (12).
- Section III.B: Lemma 2 and Eqs. (14)–(15).
- Section III.C: anchor-only angle constraints and independence of free-node positions.
-/

@[expose] public section

open scoped InnerProductSpace EuclideanGeometry Matrix

namespace Papers.arxiv_2312_11888

/-! ### Section III.A & III.C: Rigidity Operators and Matrices -/

section RigidityOperator

variable {V : Type*}

section OnFinsetsMap

variable (S_r : Finset (V × V × V)) (S_d : Finset (V × V × V × V × V))
  (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)

/-- Generalized angle-displacement rigidity linear operator on `(S_r, S_d)`. -/
noncomputable def rigidityMapOn (p : V → EuclideanSpace ℝ (Fin 3)) :
    (V → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] EuclideanSpace ℝ (↥S_r ⊕ ↥S_d × Fin 3) :=
  (angleDispDerivCLM S_r S_d w μ p).toLinearMap

/-- Definitional unfolding of `rigidityMapOn`. -/
theorem rigidityMapOn_def (p dq : V → EuclideanSpace ℝ (Fin 3)) :
    rigidityMapOn S_r S_d w μ p dq = angleDispDerivCLM S_r S_d w μ p dq :=
  rfl

/-- `rigidityMapOn` on `p` in angle coordinates equals `2 * angleDispFunOn`. -/
@[simp, grind =]
theorem rigidityMapOn_self_inl (p : V → EuclideanSpace ℝ (Fin 3)) (t : ↥S_r) :
    rigidityMapOn S_r S_d w μ p p (Sum.inl t) =
      2 * angleDispFunOn S_r S_d w μ p (Sum.inl t) :=
  anglePairDeriv_self (w t.1) p t.1

/-- `rigidityMapOn` on `p` in displacement coordinates equals `angleDispFunOn`. -/
@[simp, grind =]
theorem rigidityMapOn_self_inr (p : V → EuclideanSpace ℝ (Fin 3))
    (ta : ↥S_d × Fin 3) :
    rigidityMapOn S_r S_d w μ p p (Sum.inr ta) = angleDispFunOn S_r S_d w μ p (Sum.inr ta) :=
  rfl

/-- `rigidityMapOn` vanishes on `p` if and only if `angleDispFunOn` vanishes on `p`. -/
theorem rigidityMapOn_self_eq_zero_iff (p : V → EuclideanSpace ℝ (Fin 3)) :
    rigidityMapOn S_r S_d w μ p p = 0 ↔ angleDispFunOn S_r S_d w μ p = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> ext x <;> rcases x with t | ta
  · have ht := congrArg (· (Sum.inl t)) h
    rw [rigidityMapOn_self_inl] at ht
    change 2 * angleDispFunOn S_r S_d w μ p (Sum.inl t) = 0 at ht
    rw [PiLp.zero_apply]
    linarith
  · simpa using congrArg (· (Sum.inr ta)) h
  · have ht := congrArg (· (Sum.inl t)) h
    change angleDispFunOn S_r S_d w μ p (Sum.inl t) = 0 at ht
    simp [ht]
  · simpa using congrArg (· (Sum.inr ta)) h

/-- Generalized angle-displacement rigidity matrix $R(p)$ on `(S_r, S_d)`. -/
def rigidityMatrixOn [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 3)) :
    Matrix (↥S_r ⊕ ↥S_d × Fin 3) (V × Fin 3) ℝ :=
  Matrix.of fun row va => match row with
    | Sum.inl t =>
      let (i, j, k) := t.1
      let w1 := (w t.1).1
      let w2 := (w t.1).2
      let a := va.2
      (if va.1 = i then (2 * w1) * p i a + (w2 - w1) * p j a - (w1 + w2) * p k a else 0) +
        (if va.1 = j then (w2 - w1) * p i a + (w1 - w2) * p k a else 0) +
        (if va.1 = k then -(w1 + w2) * p i a + (w1 - w2) * p j a + (2 * w2) * p k a else 0)
    | Sum.inr ⟨t, b⟩ =>
      let (i, j, k, h, l) := t.1
      let μt := μ t.1
      if b = va.2 then (if va.1 = i then -(μt 0 + μt 1 + μt 2 + μt 3) else 0) +
        (if va.1 = j then μt 0 else 0) + (if va.1 = k then μt 1 else 0) +
        (if va.1 = h then μt 2 else 0) + (if va.1 = l then μt 3 else 0) else 0

/-- Definitional unfolding of `rigidityMatrixOn`. -/
theorem rigidityMatrixOn_def [DecidableEq V] (p : V → EuclideanSpace ℝ (Fin 3)) :
    rigidityMatrixOn S_r S_d w μ p =
      Matrix.of fun row va => match row with
        | Sum.inl t =>
          let (i, j, k) := t.1
          let w1 := (w t.1).1
          let w2 := (w t.1).2
          let a := va.2
          (if va.1 = i then (2 * w1) * p i a + (w2 - w1) * p j a - (w1 + w2) * p k a else 0) +
            (if va.1 = j then (w2 - w1) * p i a + (w1 - w2) * p k a else 0) +
            (if va.1 = k then -(w1 + w2) * p i a + (w1 - w2) * p j a + (2 * w2) * p k a else 0)
        | Sum.inr ⟨t, b⟩ =>
          let (i, j, k, h, l) := t.1
          let μt := μ t.1
          if b = va.2 then (if va.1 = i then -(μt 0 + μt 1 + μt 2 + μt 3) else 0) +
            (if va.1 = j then μt 0 else 0) + (if va.1 = k then μt 1 else 0) +
            (if va.1 = h then μt 2 else 0) + (if va.1 = l then μt 3 else 0) else 0 :=
  rfl

/-- Matrix-vector multiplication by `rigidityMatrixOn` on `configToVec dq` equals
`rigidityMapOn` applied to `dq`. -/
theorem rigidityMatrixOn_mulVec_eq [Fintype V] [DecidableEq V]
    (p dq : V → EuclideanSpace ℝ (Fin 3)) :
    rigidityMatrixOn S_r S_d w μ p *ᵥ configToVec dq = (rigidityMapOn S_r S_d w μ p dq).ofLp := by
  ext row
  simp only [Matrix.mulVec, dotProduct, rigidityMatrixOn, Matrix.of_apply, configToVec_apply]
  rw [Fintype.sum_prod_type]
  rcases row with ⟨⟨i, j, k⟩, ht⟩ | ⟨⟨⟨i, j, k, h, l⟩, ht⟩, b⟩
  · dsimp only
    rw [Finset.sum_comm]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, rigidityMapOn_def, angleDispDerivCLM_apply_inl,
      anglePairDeriv_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  · dsimp only
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', rigidityMapOn_def, angleDispDerivCLM_apply_inr,
      dispVecEval_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring

/-- Linear equivalence between the kernels of `rigidityMapOn` at directly similar points. -/
noncomputable def kerRigidityMapOnEquivOfAreDirectlySimilar {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hpq : AreDirectlySimilar p q) :
    LinearMap.ker (rigidityMapOn S_r S_d w μ q) ≃ₗ[ℝ]
      LinearMap.ker (rigidityMapOn S_r S_d w μ p) := by
  choose s Q v_t hs hQ hq using hpq
  have hmul : Qᵀ * Q = 1 := by
    simpa using mul_transpose_self_of_mem_SO (transpose_mem_specialOrthogonalGroup hQ)
  let T : (V → EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] (V → EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun dq v => Qᵀ.toEuclideanLin (dq v)
      invFun := fun dq v => Q.toEuclideanLin (dq v)
      left_inv := fun dq => funext fun v => by
        simpa [mul_transpose_self_of_mem_SO hQ, Matrix.toLpLin_one] using
          (LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 Q Qᵀ) (dq v)).symm
      right_inv := fun dq => funext fun v => by
        simpa [hmul, Matrix.toLpLin_one] using
          (LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 Qᵀ Q) (dq v)).symm
      map_add' := fun _ _ => funext fun _ => by simp
      map_smul' := fun _ _ => funext fun _ => by simp }
  have hQinj : Function.Injective Q.toEuclideanLin := fun x y hxy => sub_eq_zero.mp <|
    norm_eq_zero.mp (by rw [← norm_toEuclideanLin_of_mem_specialOrthogonalGroup hQ,
      map_sub, hxy, sub_self, norm_zero])
  have hmem : ∀ dq, dq ∈ LinearMap.ker (rigidityMapOn S_r S_d w μ q) ↔
      T dq ∈ LinearMap.ker (rigidityMapOn S_r S_d w μ p) := fun dq => by
    simp only [LinearMap.mem_ker, PiLp.ext_iff, Sum.forall, Prod.forall, rigidityMapOn_def,
      angleDispDerivCLM_apply_inl, angleDispDerivCLM_apply_inr, PiLp.zero_apply]
    refine and_congr (forall_congr' fun t => ?_) (forall_congr' fun t => ?_)
    · rw [anglePairDeriv_affine_transform (w t.1) dq t.1 s hQ v_t hq]
      change s * anglePairDeriv (w t.1) p (T dq) t.1 = 0 ↔ _
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hs, fun h => by rw [h, mul_zero]⟩
    · have hrel : dispVecEval (μ t.1) dq t.1 =
          Q.toEuclideanLin (dispVecEval (μ t.1) (T dq) t.1) := by
        have hid : ∀ v, dq v = Q.toEuclideanLin (T dq v) := fun v =>
          congrArg (· v) (T.left_inv dq).symm
        simp only [dispVecEval_def, hid, ← map_sub, ← map_smul, ← map_add]
      exact ⟨fun h b => by
          have h0 : dispVecEval (μ t.1) dq t.1 = 0 := by ext a; exact h a
          have h1 : dispVecEval (μ t.1) (T dq) t.1 = 0 := hQinj (by simpa [hrel] using h0)
          rw [h1]; rfl,
        fun h b => by
          have h0 : dispVecEval (μ t.1) (T dq) t.1 = 0 := by ext a; exact h a
          rw [hrel, h0, map_zero]; rfl⟩
  exact
    { toFun := fun dq => ⟨T dq.1, (hmem dq.1).mp dq.2⟩
      invFun := fun dq' => ⟨T.symm dq'.1, (hmem (T.symm dq'.1)).mpr (by simp)⟩
      left_inv := fun dq => Subtype.ext (T.left_inv dq.1)
      right_inv := fun dq' => Subtype.ext (T.right_inv dq'.1)
      map_add' := fun x y => Subtype.ext (T.map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext (T.map_smul c x.1) }

/-- Direct similarity preserves the kernel dimension of `rigidityMapOn`. -/
theorem finrank_ker_rigidityMapOn_of_areDirectlySimilar {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hpq : AreDirectlySimilar p q) :
    Module.finrank ℝ (LinearMap.ker (rigidityMapOn S_r S_d w μ q)) =
      Module.finrank ℝ (LinearMap.ker (rigidityMapOn S_r S_d w μ p)) :=
  (kerRigidityMapOnEquivOfAreDirectlySimilar S_r S_d w μ hpq).finrank_eq

/-- Direct similarity preserves the range dimension of `rigidityMapOn`. -/
theorem finrank_range_rigidityMapOn_of_areDirectlySimilar [Finite V]
    {p q : V → EuclideanSpace ℝ (Fin 3)} (hpq : AreDirectlySimilar p q) :
    Module.finrank ℝ (LinearMap.range (rigidityMapOn S_r S_d w μ q)) =
      Module.finrank ℝ (LinearMap.range (rigidityMapOn S_r S_d w μ p)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (rigidityMapOn S_r S_d w μ q)
  have h2 := LinearMap.finrank_range_add_finrank_ker (rigidityMapOn S_r S_d w μ p)
  rw [finrank_ker_rigidityMapOn_of_areDirectlySimilar S_r S_d w μ hpq] at h1
  omega

end OnFinsetsMap

section GraphRigidityMaps

variable [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)

/-- Graph-level rigidity operator $R(p)$ for `(G, w, μ, p)`. -/
noncomputable def rigidityMap (p : V → EuclideanSpace ℝ (Fin 3)) :
    (V → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
      EuclideanSpace ℝ (↥(angleTripleFinset G) ⊕ ↥(dispTupleFinset G) × Fin 3) :=
  rigidityMapOn (angleTripleFinset G) (dispTupleFinset G) w μ p

/-- Definitional unfolding of `rigidityMap`. -/
theorem rigidityMap_def (p : V → EuclideanSpace ℝ (Fin 3)) :
    rigidityMap G w μ p = rigidityMapOn (angleTripleFinset G) (dispTupleFinset G) w μ p :=
  rfl

/-- Graph-level angle-displacement rigidity matrix $R(p)$. -/
noncomputable def rigidityMatrix (p : V → EuclideanSpace ℝ (Fin 3)) :
    Matrix (↥(angleTripleFinset G) ⊕ ↥(dispTupleFinset G) × Fin 3) (V × Fin 3) ℝ :=
  rigidityMatrixOn (angleTripleFinset G) (dispTupleFinset G) w μ p

/-- Definitional unfolding of `rigidityMatrix`. -/
theorem rigidityMatrix_def (p : V → EuclideanSpace ℝ (Fin 3)) :
    rigidityMatrix G w μ p = rigidityMatrixOn (angleTripleFinset G) (dispTupleFinset G) w μ p :=
  rfl

/-- Anchor-only rigidity operator using `anchorAngleTripleFinset G isAnchor`. -/
noncomputable def anchorRigidityMap (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) : (V → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
      EuclideanSpace ℝ (↥(anchorAngleTripleFinset G isAnchor) ⊕ ↥(dispTupleFinset G) × Fin 3) :=
  rigidityMapOn (anchorAngleTripleFinset G isAnchor) (dispTupleFinset G) w μ p

/-- Definitional unfolding of `anchorRigidityMap`. -/
theorem anchorRigidityMap_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    anchorRigidityMap G w μ isAnchor p =
      rigidityMapOn (anchorAngleTripleFinset G isAnchor) (dispTupleFinset G) w μ p :=
  rfl

/-- Anchor-only rigidity matrix. -/
noncomputable def anchorRigidityMatrix (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    Matrix (↥(anchorAngleTripleFinset G isAnchor) ⊕ ↥(dispTupleFinset G) × Fin 3) (V × Fin 3) ℝ :=
  rigidityMatrixOn (anchorAngleTripleFinset G isAnchor) (dispTupleFinset G) w μ p

/-- Definitional unfolding of `anchorRigidityMatrix`. -/
theorem anchorRigidityMatrix_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    anchorRigidityMatrix G w μ isAnchor p =
      rigidityMatrixOn (anchorAngleTripleFinset G isAnchor) (dispTupleFinset G) w μ p :=
  rfl

/-- Angle coordinates of `anchorRigidityMap` vanish on perturbations supported on free nodes. -/
theorem anchorRigidityMap_inl_eq_zero_of_anchor_zero (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p dq : V → EuclideanSpace ℝ (Fin 3)) (hdq : ∀ v, isAnchor v → dq v = 0)
    (t : ↥(anchorAngleTripleFinset G isAnchor)) :
    anchorRigidityMap G w μ isAnchor p dq (Sum.inl t) = 0 := by
  rcases t with ⟨⟨i, j, k⟩, ht⟩
  rcases (mem_anchorAngleTripleFinset G isAnchor i j k).mp ht with ⟨_, hi, hj, hk⟩
  simp only [anchorRigidityMap, rigidityMapOn_def, angleDispDerivCLM_apply_inl,
    anglePairDeriv_def, hdq i hi, hdq j hj, hdq k hk, inner_zero_right, add_zero]

/-- Anchor-only rigidity operator `anchorRigidityMap` is independent of free-node positions. -/
theorem anchorRigidityMap_eq_of_eqOn_anchors (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p p' : V → EuclideanSpace ℝ (Fin 3)} (hanchor : ∀ v, isAnchor v → p' v = p v) :
    anchorRigidityMap G w μ isAnchor p' = anchorRigidityMap G w μ isAnchor p := by
  refine LinearMap.ext fun dq => PiLp.ext fun x => ?_
  rcases x with ⟨⟨i, j, k⟩, ht⟩ | ta
  · rcases (mem_anchorAngleTripleFinset G isAnchor i j k).mp ht with ⟨_, hi, hj, hk⟩
    simp only [anchorRigidityMap, rigidityMapOn_def, angleDispDerivCLM_apply_inl,
      anglePairDeriv_def, hanchor i hi, hanchor j hj, hanchor k hk]
  · rfl

/-- Anchor-only rigidity matrix `anchorRigidityMatrix` is independent of free-node positions. -/
theorem anchorRigidityMatrix_eq_of_eqOn_anchors (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p p' : V → EuclideanSpace ℝ (Fin 3)} (hanchor : ∀ v, isAnchor v → p' v = p v) :
    anchorRigidityMatrix G w μ isAnchor p' = anchorRigidityMatrix G w μ isAnchor p := by
  ext row va
  rcases row with ⟨⟨i, j, k⟩, ht⟩ | ⟨⟨⟨i, j, k, h, l⟩, _⟩, b⟩
  · rcases (mem_anchorAngleTripleFinset G isAnchor i j k).mp ht with ⟨_, hi, hj, hk⟩
    simp only [anchorRigidityMatrix, rigidityMatrixOn_def, Matrix.of_apply,
      hanchor i hi, hanchor j hj, hanchor k hk]
  · rfl

end GraphRigidityMaps
end RigidityOperator

/-! ### Section III.B: Infinitesimal Motions and Trivial-Motion Invariance (Lemma 2) -/

section InfinitesimalMotions

variable {V : Type*}

/-- Subspace of translational infinitesimal motions $\{\mathbf{1}_n \otimes t\}$. -/
def transMotionSubspace (V : Type*) : Submodule ℝ (V → EuclideanSpace ℝ (Fin 3)) where
  carrier := { dq | ∃ t : EuclideanSpace ℝ (Fin 3), ∀ v, dq v = t }
  add_mem' := fun ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ => ⟨t₁ + t₂, fun v => by simp [h₁ v, h₂ v]⟩
  zero_mem' := ⟨0, fun _ => rfl⟩
  smul_mem' := fun c _ ⟨t, h⟩ => ⟨c • t, fun v => by simp [h v]⟩

/-- Membership characterization for `transMotionSubspace`. -/
@[simp, grind =]
theorem mem_transMotionSubspace_iff (dq : V → EuclideanSpace ℝ (Fin 3)) :
    dq ∈ transMotionSubspace V ↔ ∃ t : EuclideanSpace ℝ (Fin 3), ∀ v, dq v = t :=
  Iff.rfl

/-- Subspace of rotational infinitesimal motions $\{(I_n \otimes A) p \mid A + A^T = 0\}$. -/
def rotMotionSubspace (p : V → EuclideanSpace ℝ (Fin 3)) :
    Submodule ℝ (V → EuclideanSpace ℝ (Fin 3)) where
  carrier := { dq | ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
    A ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) ∧ ∀ v, dq v = A.toEuclideanLin (p v) }
  add_mem' := fun ⟨A₁, hA₁, h₁⟩ ⟨A₂, hA₂, h₂⟩ =>
    ⟨A₁ + A₂, add_mem hA₁ hA₂, fun v => by simp [h₁ v, h₂ v, map_add]⟩
  zero_mem' := ⟨0, zero_mem _, fun v => by simp⟩
  smul_mem' := fun c _ ⟨A, hA, h⟩ => ⟨c • A,
    (skewAdjoint.submodule ℝ _).smul_mem c hA, fun v => by simp [h v, map_smul]⟩

/-- Membership characterization for `rotMotionSubspace`. -/
@[simp, grind =]
theorem mem_rotMotionSubspace_iff (p dq : V → EuclideanSpace ℝ (Fin 3)) :
    dq ∈ rotMotionSubspace p ↔ ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) ∧ ∀ v, dq v = A.toEuclideanLin (p v) :=
  Iff.rfl

/-- Subspace of scaling infinitesimal motions $\mathrm{Span}\{p\}$. -/
def scaleMotionSubspace (p : V → EuclideanSpace ℝ (Fin 3)) :
    Submodule ℝ (V → EuclideanSpace ℝ (Fin 3)) :=
  ℝ ∙ p

/-- Definitional unfolding of `scaleMotionSubspace`. -/
theorem scaleMotionSubspace_def (p : V → EuclideanSpace ℝ (Fin 3)) :
    scaleMotionSubspace p = ℝ ∙ p :=
  rfl

/-- Membership characterization for `scaleMotionSubspace`. -/
@[simp, grind =]
theorem mem_scaleMotionSubspace_iff (p dq : V → EuclideanSpace ℝ (Fin 3)) :
    dq ∈ scaleMotionSubspace p ↔ ∃ s : ℝ, dq = s • p :=
  Submodule.mem_span_singleton.trans (by simp [eq_comm])

/-- The trivial motion subspace $S = S_t + S_r + S_s$. -/
def trivialMotionSubspace (p : V → EuclideanSpace ℝ (Fin 3)) :
    Submodule ℝ (V → EuclideanSpace ℝ (Fin 3)) :=
  transMotionSubspace V ⊔ rotMotionSubspace p ⊔ scaleMotionSubspace p

/-- Definitional unfolding of `trivialMotionSubspace`. -/
theorem trivialMotionSubspace_def (p : V → EuclideanSpace ℝ (Fin 3)) :
    trivialMotionSubspace p =
      transMotionSubspace V ⊔ rotMotionSubspace p ⊔ scaleMotionSubspace p :=
  rfl

/-- Membership characterization for `trivialMotionSubspace`. -/
theorem mem_trivialMotionSubspace_iff (p dq : V → EuclideanSpace ℝ (Fin 3)) :
    dq ∈ trivialMotionSubspace p ↔ ∃ (s : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
      (t : EuclideanSpace ℝ (Fin 3)), A ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) ∧
        ∀ v, dq v = s • p v + A.toEuclideanLin (p v) + t := by
  constructor
  · intro hdq
    rw [trivialMotionSubspace, Submodule.mem_sup] at hdq
    rcases hdq with ⟨x, hx, z, hz, rfl⟩
    rw [Submodule.mem_sup] at hx
    rcases hx with ⟨u, hu, y, hy, rfl⟩
    rcases (mem_transMotionSubspace_iff u).mp hu with ⟨t, ht⟩
    rcases (mem_rotMotionSubspace_iff p y).mp hy with ⟨A, hA, hA'⟩
    rcases (mem_scaleMotionSubspace_iff p z).mp hz with ⟨s, rfl⟩
    exact ⟨s, A, t, hA, fun v => by simp only [Pi.add_apply, Pi.smul_apply, ht v, hA' v]; abel⟩
  · rintro ⟨s, A, t, hA, h⟩
    have hdq : dq = (fun _ => t) + (fun v => A.toEuclideanLin (p v)) + s • p :=
      funext fun v => by simp only [Pi.add_apply, Pi.smul_apply, h v]; abel
    rw [hdq, trivialMotionSubspace]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨t, fun _ => rfl⟩))
      (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨A, hA, fun _ => rfl⟩)))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨s, rfl⟩))

/-- Skew-adjoint matrices satisfy $\langle A x, y \rangle + \langle x, A y \rangle = 0$. -/
theorem inner_skewAdjoint_left_add_right {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ)) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ + ⟪x, A.toEuclideanLin y⟫_ℝ = 0 := by
  have hAt : Aᵀ = -A := Matrix.mem_skewAdjoint_matrix_iff.mp hA
  have h0 : Aᵀ = Aᴴ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [show ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ by
    rw [h0, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left],
    hAt, map_neg Matrix.toEuclideanLin, LinearMap.neg_apply, inner_neg_left, add_neg_cancel]

/-- Every trivial infinitesimal motion lies in the kernel of `rigidityMapOn` whenever
`angleDispFunOn S_r S_d w μ p = 0`. -/
theorem trivialMotionSubspace_le_ker_rigidityMapOn
    (S_r : Finset (V × V × V)) (S_d : Finset (V × V × V × V × V))
    (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : angleDispFunOn S_r S_d w μ p = 0) :
    trivialMotionSubspace p ≤ LinearMap.ker (rigidityMapOn S_r S_d w μ p) := by
  have hd0 : ∀ t ∈ S_d, dispVecEval (μ t) p t = 0 :=
    (dispFunOn_eq_zero_iff S_d μ p).mp ((angleDispFunOn_eq_zero_iff S_r S_d w μ p).mp hp).2
  rw [trivialMotionSubspace, sup_le_iff, sup_le_iff]
  refine ⟨⟨fun dq hdq => ?_, fun dq hdq => ?_⟩, ?_⟩
  · obtain ⟨t, ht⟩ := (mem_transMotionSubspace_iff dq).mp hdq
    rw [LinearMap.mem_ker]
    ext x
    rcases x with r | ⟨r, b⟩ <;>
      simp [rigidityMapOn, anglePairDeriv_eq_inner_diff, dispVecEval_def, ht]
  · obtain ⟨A, hA, hA'⟩ := (mem_rotMotionSubspace_iff p dq).mp hdq
    rw [LinearMap.mem_ker]
    ext x
    rcases x with r | ⟨r, b⟩
    · simp only [rigidityMapOn_def, angleDispDerivCLM_apply_inl, anglePairDeriv_eq_inner_diff,
        hA', ← map_sub, inner_skewAdjoint_left_add_right hA, mul_zero, add_zero, PiLp.zero_apply]
    · have hvec : dispVecEval (μ r.1) dq r.1 = A.toEuclideanLin (dispVecEval (μ r.1) p r.1) := by
        simp only [dispVecEval_def, hA', ← map_sub, ← map_smul, ← map_add]
      change ((rigidityMapOn S_r S_d w μ p) dq).ofLp (Sum.inr (r, b)) = 0
      rw [rigidityMapOn_def, angleDispDerivCLM_apply_inr, hvec, hd0 r.1 r.2, map_zero]
      rfl
  · rw [scaleMotionSubspace, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
      rigidityMapOn_self_eq_zero_iff]
    exact hp

/-- A $3 \times 3$ skew-symmetric matrix vanishing on two linearly independent vectors is zero. -/
theorem skewAdjoint_eq_zero_of_apply_two_noncollinear
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ))
    {u v : EuclideanSpace ℝ (Fin 3)} (hlin : LinearIndependent ℝ ![u, v])
    (hu : A.toEuclideanLin u = 0) (hv : A.toEuclideanLin v = 0) : A = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ (Set.range ![u, v])
  have hS_orth : Sᗮ ≠ ⊥ := fun hbot => by
    have hS_le : Module.finrank ℝ S ≤ 2 := (finrank_span_le_card (R := ℝ) (Set.range ![u, v])).trans
      (by simpa using Fintype.card_range_le ![u, v])
    have := S.finrank_add_finrank_orthogonal
    rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_orth
  rw [Submodule.mem_orthogonal] at hw_mem
  have hwu := hw_mem u (Submodule.subset_span ⟨0, rfl⟩)
  have hwv := hw_mem v (Submodule.subset_span ⟨1, rfl⟩)
  have hAwu : ⟪A.toEuclideanLin w, u⟫_ℝ = 0 := by
    have := inner_skewAdjoint_left_add_right hA w u
    rwa [hu, inner_zero_right, add_zero] at this
  have hAwv : ⟪A.toEuclideanLin w, v⟫_ℝ = 0 := by
    have := inner_skewAdjoint_left_add_right hA w v
    rwa [hv, inner_zero_right, add_zero] at this
  have hAww : ⟪A.toEuclideanLin w, w⟫_ℝ = 0 := by
    have := inner_skewAdjoint_left_add_right hA w w
    have h' : ⟪w, A.toEuclideanLin w⟫_ℝ = ⟪A.toEuclideanLin w, w⟫_ℝ := real_inner_comm _ _
    linarith
  have hlin3 : LinearIndependent ℝ ![u, v, w] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcw : ⟪∑ i : Fin 3, c i • ![u, v, w] i, w⟫_ℝ = 0 := by rw [hc, inner_zero_left]
    rw [Fin.sum_univ_three] at hcw hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcw hc
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hwu, hwv, mul_zero, mul_zero, zero_add, zero_add,
      real_inner_self_eq_norm_sq] at hcw
    have hc2 : c 2 = 0 := (mul_eq_zero.mp hcw).resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne))
    simp only [hc2, zero_smul, add_zero] at hc
    have h12 := (Fintype.linearIndependent_iff.mp hlin) ![c 0, c 1]
      (by simpa [Fin.sum_univ_two] using hc)
    intro idx
    fin_cases idx <;> [exact h12 0; exact h12 1; exact hc2]
  have hspan_top : Submodule.span ℝ (Set.range ![u, v, w]) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hlin3, Fintype.card_fin, finrank_euclideanSpace_fin])
  have hAw0 : A.toEuclideanLin w = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    have hmem : ∀ z ∈ Submodule.span ℝ (Set.range ![u, v, w]), ⟪A.toEuclideanLin w, z⟫_ℝ = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
        (fun r _ _ hx => by rw [inner_smul_right, hx, mul_zero]) hz
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> assumption
    rw [← real_inner_self_eq_norm_sq]
    exact hmem (A.toEuclideanLin w) (hspan_top ▸ Submodule.mem_top)
  apply Matrix.toEuclideanLin.injective
  rw [map_zero]
  apply LinearMap.ext
  intro x
  rw [LinearMap.zero_apply]
  have hx : x ∈ Submodule.span ℝ (Set.range ![u, v, w]) := hspan_top ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx' hy' => by simp [map_add, hx', hy'])
    (fun r _ _ hx' => by simp [map_smul, hx']) hx
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> assumption

/-- Linear parameterization of `trivialMotionSubspace p` by
`ℝ × ↥(skewAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ)) × EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def trivialMotionLinearEquivOfNotCollinear {p : V → EuclideanSpace ℝ (Fin 3)}
    {i j k : V} (hnc : ¬ Collinear ℝ ({p i, p j, p k} : Set (EuclideanSpace ℝ (Fin 3)))) :
    (ℝ × ↥(skewAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ)) × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ]
      trivialMotionSubspace p := by
  let S := skewAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ)
  let φ : (ℝ × ↥S × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] trivialMotionSubspace p :=
    { toFun := fun ⟨s, A, t⟩ => ⟨fun v => s • p v + ((-2 : ℝ) • A.1).toEuclideanLin (p v) + t,
        (mem_trivialMotionSubspace_iff p _).mpr ⟨s, (-2 : ℝ) • A.1, t, S.smul_mem _ A.2,
          fun _ => rfl⟩⟩
      map_add' := fun ⟨s₁, A₁, t₁⟩ ⟨s₂, A₂, t₂⟩ => Subtype.ext <| funext fun v => by
        change (s₁ + s₂) • p v + ((-2 : ℝ) • (A₁.1 + A₂.1)).toEuclideanLin (p v) + (t₁ + t₂) =
          (s₁ • p v + ((-2 : ℝ) • A₁.1).toEuclideanLin (p v) + t₁) +
          (s₂ • p v + ((-2 : ℝ) • A₂.1).toEuclideanLin (p v) + t₂)
        rw [smul_add (-2 : ℝ) A₁.1 A₂.1, map_add Matrix.toEuclideanLin]
        simp only [LinearMap.add_apply, add_smul]
        abel
      map_smul' := fun c ⟨s, A, t⟩ => Subtype.ext <| funext fun v => by
        change (c * s) • p v + ((-2 : ℝ) • (c • A.1)).toEuclideanLin (p v) + c • t =
          c • (s • p v + ((-2 : ℝ) • A.1).toEuclideanLin (p v) + t)
        rw [smul_comm (-2 : ℝ) c A.1, map_smul Matrix.toEuclideanLin]
        simp only [LinearMap.smul_apply, smul_add, smul_smul] }
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨s, A, t⟩ hφ
    have heval : ∀ v, s • p v + ((-2 : ℝ) • A.1).toEuclideanLin (p v) + t = 0 :=
      fun v => congrArg (fun f : trivialMotionSubspace p => f.1 v) hφ
    have hdiff : ∀ x, s • (p x - p i) + ((-2 : ℝ) • A.1).toEuclideanLin (p x - p i) = 0 :=
      fun x => by
        have hsub0 : (s • p x + ((-2 : ℝ) • A.1).toEuclideanLin (p x) + t) -
            (s • p i + ((-2 : ℝ) • A.1).toEuclideanLin (p i) + t) = 0 := by
          rw [heval x, heval i, sub_self]
        rw [smul_sub, map_sub, ← hsub0]
        abel
    have hA2 : (-2 : ℝ) • A.1 ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) := S.smul_mem _ A.2
    have hs0 : s = 0 := by
      have h0 := congrArg (fun x => ⟪x, p j - p i⟫_ℝ) (hdiff j)
      have hsk := inner_skewAdjoint_left_add_right hA2 (p j - p i) (p j - p i)
      have hsk' : ⟪p j - p i, ((-2 : ℝ) • A.1).toEuclideanLin (p j - p i)⟫_ℝ =
          ⟪((-2 : ℝ) • A.1).toEuclideanLin (p j - p i), p j - p i⟫_ℝ := real_inner_comm _ _
      have hsk0 : ⟪((-2 : ℝ) • A.1).toEuclideanLin (p j - p i), p j - p i⟫_ℝ = 0 := by linarith
      rw [inner_zero_left, inner_add_left, real_inner_smul_left, hsk0, add_zero,
        real_inner_self_eq_norm_sq] at h0
      exact (mul_eq_zero.mp h0).resolve_right
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne₁₂_of_not_collinear hnc).symm)))
    have hd_ij := hdiff j
    have hd_ik := hdiff k
    rw [hs0, zero_smul, zero_add] at hd_ij hd_ik
    have hlin : LinearIndependent ℝ ![p j - p i, p k - p i] := by
      have haff := (affineIndependent_iff_linearIndependent_vsub ℝ ![p i, p j, p k] 0).mp
        (affineIndependent_iff_not_collinear_set.mpr hnc)
      convert haff.comp (fun m : Fin 2 => (⟨m.succ, Fin.succ_ne_zero m⟩ : {x : Fin 3 // x ≠ 0}))
        (fun _ _ h => Fin.succ_inj.mp (congrArg Subtype.val h)) using 1
      ext m
      fin_cases m <;> rfl
    have hA0 : A = 0 := Subtype.ext ((smul_eq_zero.mp
      (skewAdjoint_eq_zero_of_apply_two_noncollinear hA2 hlin hd_ij hd_ik)).resolve_left
      (by norm_num))
    have ht0 : t = 0 := by
      have hi := heval i
      rw [hs0, zero_smul, hA0, ZeroMemClass.coe_zero, smul_zero, map_zero,
        LinearMap.zero_apply, zero_add, zero_add] at hi
      exact hi
    exact Prod.ext hs0 (Prod.ext hA0 ht0)
  · rintro ⟨dq, hdq⟩
    obtain ⟨s, A, t, hA, h⟩ := (mem_trivialMotionSubspace_iff p dq).mp hdq
    refine ⟨(s, ⟨(-2⁻¹ : ℝ) • A, S.smul_mem _ hA⟩, t), Subtype.ext <| funext fun v => ?_⟩
    change s • p v + ((-2 : ℝ) • ((-2⁻¹ : ℝ) • A)).toEuclideanLin (p v) + t = dq v
    rw [smul_smul]
    norm_num
    exact (h v).symm

/-- When `p` has three non-collinear vertices, `trivialMotionSubspace p` has dimension `7`. -/
theorem finrank_trivialMotionSubspace_eq_seven_of_not_collinear
    {p : V → EuclideanSpace ℝ (Fin 3)} {i j k : V}
    (hnc : ¬ Collinear ℝ ({p i, p j, p k} : Set (EuclideanSpace ℝ (Fin 3)))) :
    Module.finrank ℝ (trivialMotionSubspace p) = 7 := by
  let e : ↥(skewAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ)) ≃ₗ[ℝ]
      skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) :=
    { toFun := fun A => ⟨A.1, A.2⟩, invFun := fun A => ⟨A.1, A.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hskew : Module.finrank ℝ ↥(skewAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ)) = 3 := by
    rw [e.finrank_eq, Matrix.finrank_skewAdjoint_matrix_fin 3]
  rw [← (trivialMotionLinearEquivOfNotCollinear hnc).finrank_eq, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, hskew]

/-- If `trivialMotionSubspace p` has dimension `7`, then `p` has three non-collinear vertices. -/
theorem exists_not_collinear_of_finrank_trivialMotionSubspace_eq_seven
    {p : V → EuclideanSpace ℝ (Fin 3)} (hdim : Module.finrank ℝ (trivialMotionSubspace p) = 7) :
    ∃ i j k : V, ¬ Collinear ℝ ({p i, p j, p k} : Set (EuclideanSpace ℝ (Fin 3))) := by
  by_contra hcol
  push Not at hcol
  have hle : Module.finrank ℝ (trivialMotionSubspace p) ≤ 6 := by
    by_cases hconst : ∃ i₀ : V, ∀ v : V, p v = p i₀
    · obtain ⟨i₀, hi₀⟩ := hconst
      let φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (V → EuclideanSpace ℝ (Fin 3)) :=
        { toFun := fun u _ => u, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hsub : trivialMotionSubspace p ≤ LinearMap.range φ := fun dq hdq => by
        obtain ⟨s, A, t, _, h⟩ := (mem_trivialMotionSubspace_iff p dq).mp hdq
        exact ⟨s • p i₀ + A.toEuclideanLin (p i₀) + t, funext fun v => by
          change s • p i₀ + A.toEuclideanLin (p i₀) + t = dq v; rw [h v, hi₀ v]⟩
      exact (Submodule.finrank_mono hsub).trans ((LinearMap.finrank_range_le φ).trans
        (by rw [finrank_euclideanSpace_fin]; norm_num))
    · push Not at hconst
      rcases isEmpty_or_nonempty V with hV | ⟨⟨i₀⟩⟩
      · have h0 : trivialMotionSubspace p = ⊥ := by ext dq; simp [Subsingleton.elim dq 0]
        rw [h0, finrank_bot] at hdim
        omega
      · obtain ⟨j₀, hj₀⟩ := hconst i₀
        have hc : ∀ v : V, ∃ c : ℝ, p v = c • (p j₀ - p i₀) + p i₀ := fun v => by
          obtain ⟨d, hd⟩ := (collinear_iff_of_mem (Set.mem_insert (p i₀) _)).mp (hcol i₀ j₀ v)
          obtain ⟨rj, hrj⟩ := hd (p j₀) (by simp)
          obtain ⟨rv, hrv⟩ := hd (p v) (by simp)
          have hrj0 : rj ≠ 0 := by
            rintro rfl
            simp only [zero_smul, vadd_eq_add, zero_add] at hrj
            exact hj₀ hrj
          exact ⟨rv / rj, by
            have hd_eq : p j₀ - p i₀ = rj • d := by rw [hrj, vadd_eq_add, add_sub_cancel_right]
            rw [hrv, vadd_eq_add, hd_eq, smul_smul, div_mul_cancel₀ _ hrj0]⟩
        choose c hc using hc
        let φ : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
            (V → EuclideanSpace ℝ (Fin 3)) :=
          { toFun := fun ⟨u, w⟩ v => u + c v • w
            map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => funext fun _ => by simp [smul_add]; abel
            map_smul' := fun _ ⟨_, _⟩ => funext fun _ => by simp [smul_add, smul_smul, mul_comm] }
        have hsub : trivialMotionSubspace p ≤ LinearMap.range φ := fun dq hdq => by
          obtain ⟨s, A, t, _, h⟩ := (mem_trivialMotionSubspace_iff p dq).mp hdq
          refine ⟨(s • p i₀ + A.toEuclideanLin (p i₀) + t,
            s • (p j₀ - p i₀) + A.toEuclideanLin (p j₀ - p i₀)), funext fun v => ?_⟩
          have hv := h v
          rw [hc v, smul_add, map_add, smul_smul, LinearMap.map_smul] at hv
          change (s • p i₀ + A.toEuclideanLin (p i₀) + t) +
              c v • (s • (p j₀ - p i₀) + A.toEuclideanLin (p j₀ - p i₀)) = dq v
          rw [hv]
          module
        exact (Submodule.finrank_mono hsub).trans ((LinearMap.finrank_range_le φ).trans
          (by rw [Module.finrank_prod, finrank_euclideanSpace_fin]))
  omega

/-- For a non-collinear configuration satisfying `angleDispFunOn S_r S_d w μ p = 0`,
`ker (rigidityMapOn) = trivialMotionSubspace p` is equivalent to `finrank ker = 7`. -/
theorem ker_rigidityMapOn_eq_trivialMotionSubspace_iff_finrank_eq_seven [Finite V]
    (S_r : Finset (V × V × V)) (S_d : Finset (V × V × V × V × V))
    (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : angleDispFunOn S_r S_d w μ p = 0)
    {i j k : V} (hnc : ¬ Collinear ℝ ({p i, p j, p k} : Set (EuclideanSpace ℝ (Fin 3)))) :
    (LinearMap.ker (rigidityMapOn S_r S_d w μ p) = trivialMotionSubspace p ∧
      Module.finrank ℝ (LinearMap.ker (rigidityMapOn S_r S_d w μ p)) = 7) ↔
      Module.finrank ℝ (LinearMap.ker (rigidityMapOn S_r S_d w μ p)) = 7 := by
  have htriv_dim := finrank_trivialMotionSubspace_eq_seven_of_not_collinear hnc
  have hle := trivialMotionSubspace_le_ker_rigidityMapOn S_r S_d w μ hp
  refine ⟨And.right, fun h7 => ⟨(Submodule.eq_of_le_of_finrank_eq hle ?_).symm, h7⟩⟩
  rw [htriv_dim, h7]

end InfinitesimalMotions

end Papers.arxiv_2312_11888
