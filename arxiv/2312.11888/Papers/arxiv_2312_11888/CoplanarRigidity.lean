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

public import Papers.arxiv_2312_11888.NonCoplanarLocalizability

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coplanar / 2-D Network Localization and Rigidity Criteria

This module formalizes Section IV.B's coplanar / 2-D network localization problem in
$\mathbb{R}^3$, Assumption 3 (`\label{as31}`), the coplanar anchor-only angle-displacement
rigidity operator and matrix, the coplanar information matrix $D = R(p)^T R(p)$ and its
free-free block $D_{ff}$, and algebraic and rigidity localizability criteria in Lean with
standard Lean axioms.

## Main declarations

- **Coplanar network assumptions and operators**: `IsCoplanarLocNetworkAssump`,
  `exists_coplanarDispTuple_of_isCoplanarLocNetworkAssump`, `coplanarDispVecEval`,
  `coplanarDispFunOn`, `coplanarDispFun`, `coplanarAnchorAngleDispFun`,
  `coplanarAnchorRigidityMap`, `trivialMotionSubspace_le_ker_coplanarAnchorRigidityMap`.
- **Coplanar information matrix and localizability**: `coplanarAnchorRigidityMatrix`,
  `coplanarAnchorRigidityMatrix_mulVec_eq`, `coplanarInfoMatrix`, `coplanarInfoFF`,
  `coplanarInfoMatrix_posSemidef`, `coplanarInfoFF_posSemidef`, `IsCoplanarProblem1Sol`,
  `IsCoplanarLocalizable`, `IsInfinitesimallyCoplanarAnchorAngleDispRigid`,
  `isCoplanarLocalizable_iff_isUnit_coplanarInfoFF`, `coplanarInfoFF_posDef_of_isUnit`,
  `isCoplanarLocalizable_iff_forall_anchor_ne_zero`,
  `isCoplanarLocalizable_iff_forall_anchor_ne_zero_rigidityMap`.

## Source correspondence

Formalized from `bare_jrnl.tex` (`arXiv:2312.11888v1`):
- Section IV.B: Assumption 3, coplanar displacement constraint,
  coplanar anchor-only angle-displacement rigidity matrix, and algebraic/rigidity localizability
  conditions.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2312_11888

/-! ### Section IV.B: Coplanar / 2-D Network Localization -/

section CoplanarLocalizabilityDefs

/-- Assumption 3 (`\label{as31}`): no two nodes are collocated, each anchor node has at least two
anchor neighbors, and each free node has degree at least 3 in `G`. -/
def IsCoplanarLocNetworkAssump {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (isAnchor : V → Prop) [DecidablePred isAnchor] (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Function.Injective p ∧
    (∀ i, isAnchor i → 2 ≤ ((G.neighborFinset i).filter isAnchor).card) ∧
    (∀ i, ¬ isAnchor i → 3 ≤ G.degree i)

/-- Definitional unfolding of `IsCoplanarLocNetworkAssump`. -/
theorem isCoplanarLocNetworkAssump_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsCoplanarLocNetworkAssump G isAnchor p ↔
      Function.Injective p ∧
        (∀ i, isAnchor i → 2 ≤ ((G.neighborFinset i).filter isAnchor).card) ∧
        (∀ i, ¬ isAnchor i → 3 ≤ G.degree i) :=
  Iff.rfl

/-- Characterization of `IsCoplanarLocNetworkAssump`. -/
@[simp, grind =]
theorem isCoplanarLocNetworkAssump_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsCoplanarLocNetworkAssump G isAnchor p ↔
      Function.Injective p ∧
        (∀ i, isAnchor i → 2 ≤ ((G.neighborFinset i).filter isAnchor).card) ∧
        (∀ i, ¬ isAnchor i → 3 ≤ G.degree i) :=
  Iff.rfl

/-- Under `IsCoplanarLocNetworkAssump` and coplanarity of `p`, every free node belongs to a tuple
in `coplanarDispTuples G` admitting a nontrivial 4-node coplanar displacement constraint
`\eqref{hy11}`. -/
theorem exists_coplanarDispTuple_of_isCoplanarLocNetworkAssump {V : Type*} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (isAnchor : V → Prop)
    [DecidablePred isAnchor] (p : V → EuclideanSpace ℝ (Fin 3))
    (hassump : IsCoplanarLocNetworkAssump G isAnchor p)
    (hcopl : IsCoplanarSet (Set.range p)) {i : V} (hi : ¬ isAnchor i) :
    ∃ j k h : V, (i, j, k, h) ∈ coplanarDispTuples G ∧
      ∃ μ : Fin 3 → ℝ, IsCoplanarDispConstraint p i j k h μ := by
  obtain ⟨j, k, h, hmem⟩ :=
    exists_mem_coplanarDispTuples_of_three_le_degree G i (hassump.2.2 i hi)
  obtain ⟨b, hb, c, hplane⟩ := hcopl
  obtain ⟨μ, hμ⟩ := exists_isCoplanarDispConstraint_of_coplanar hb (p := p) (i := i)
    (j := j) (k := k) (h := h) fun v _ => hplane ⟨v, rfl⟩
  exact ⟨j, k, h, hmem, μ, hμ⟩

variable {V : Type*}

/-- Coplanar 4-node displacement residual $\mu_0 (p_j - p_i) + \mu_1 (p_k - p_i) +
\mu_2 (p_h - p_i)$. -/
def coplanarDispVecEval (μ : Fin 3 → ℝ) (p : V → EuclideanSpace ℝ (Fin 3))
    (t : V × V × V × V) : EuclideanSpace ℝ (Fin 3) :=
  μ 0 • (p t.2.1 - p t.1) + μ 1 • (p t.2.2.1 - p t.1) + μ 2 • (p t.2.2.2 - p t.1)

/-- Definitional unfolding of `coplanarDispVecEval`. -/
theorem coplanarDispVecEval_def (μ : Fin 3 → ℝ) (p : V → EuclideanSpace ℝ (Fin 3))
    (t : V × V × V × V) :
    coplanarDispVecEval μ p t =
      μ 0 • (p t.2.1 - p t.1) + μ 1 • (p t.2.2.1 - p t.1) + μ 2 • (p t.2.2.2 - p t.1) :=
  rfl

/-- Generalized coplanar displacement function on `S_d`. -/
noncomputable def coplanarDispFunOn (S_d : Finset (V × V × V × V))
    (μ : V × V × V × V → Fin 3 → ℝ) (p : V → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (↥S_d × Fin 3) :=
  WithLp.toLp 2 fun ta => coplanarDispVecEval (μ ta.1.1) p ta.1.1 ta.2

/-- Coordinate evaluation of `coplanarDispFunOn`. -/
@[simp, grind =]
theorem coplanarDispFunOn_apply (S_d : Finset (V × V × V × V)) (μ : V × V × V × V → Fin 3 → ℝ)
    (p : V → EuclideanSpace ℝ (Fin 3)) (ta : ↥S_d × Fin 3) :
    coplanarDispFunOn S_d μ p ta = coplanarDispVecEval (μ ta.1.1) p ta.1.1 ta.2 :=
  rfl

/-- Zero characterization for `coplanarDispFunOn`. -/
theorem coplanarDispFunOn_eq_zero_iff (S_d : Finset (V × V × V × V))
    (μ : V × V × V × V → Fin 3 → ℝ) (p : V → EuclideanSpace ℝ (Fin 3)) :
    coplanarDispFunOn S_d μ p = 0 ↔ ∀ t ∈ S_d, coplanarDispVecEval (μ t) p t = 0 :=
  ⟨fun h t ht => by ext a; simpa [coplanarDispFunOn] using congrArg (· (⟨t, ht⟩, a)) h,
   fun h => by ext ⟨t, a⟩; exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v a) (h t.1 t.2)⟩

section CoplanarGraphMaps

variable [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V → Fin 3 → ℝ)

/-- Graph-level coplanar displacement function on `coplanarDispTupleFinset G`. -/
noncomputable def coplanarDispFun (p : V → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (↥(coplanarDispTupleFinset G) × Fin 3) :=
  coplanarDispFunOn (coplanarDispTupleFinset G) μ p

/-- Definitional unfolding of `coplanarDispFun`. -/
theorem coplanarDispFun_def (p : V → EuclideanSpace ℝ (Fin 3)) :
    coplanarDispFun G μ p = coplanarDispFunOn (coplanarDispTupleFinset G) μ p :=
  rfl

/-- Zero characterization for `coplanarDispFun`. -/
theorem coplanarDispFun_eq_zero_iff (p : V → EuclideanSpace ℝ (Fin 3)) :
    coplanarDispFun G μ p = 0 ↔
      ∀ t ∈ coplanarDispTupleFinset G, coplanarDispVecEval (μ t) p t = 0 :=
  coplanarDispFunOn_eq_zero_iff (coplanarDispTupleFinset G) μ p

/-- Combined anchor-only angle and coplanar displacement function. -/
noncomputable def coplanarAnchorAngleDispFun (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ
      (↥(anchorAngleTripleFinset G isAnchor) ⊕ ↥(coplanarDispTupleFinset G) × Fin 3) :=
  WithLp.toLp 2 (Sum.elim
    (fun t => anglePairEval (w t.1) p t.1)
    (fun ta => coplanarDispVecEval (μ ta.1.1) p ta.1.1 ta.2))

/-- Definitional unfolding of `coplanarAnchorAngleDispFun`. -/
theorem coplanarAnchorAngleDispFun_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    coplanarAnchorAngleDispFun G w μ isAnchor p =
      WithLp.toLp 2 (Sum.elim
        (fun t => anglePairEval (w t.1) p t.1)
        (fun ta => coplanarDispVecEval (μ ta.1.1) p ta.1.1 ta.2)) :=
  rfl

/-- Left (anchor angle) coordinate evaluation of `coplanarAnchorAngleDispFun`. -/
@[simp, grind =]
theorem coplanarAnchorAngleDispFun_apply_inl (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (t : ↥(anchorAngleTripleFinset G isAnchor)) :
    coplanarAnchorAngleDispFun G w μ isAnchor p (Sum.inl t) = anglePairEval (w t.1) p t.1 :=
  rfl

/-- Right (coplanar displacement) coordinate evaluation of `coplanarAnchorAngleDispFun`. -/
@[simp, grind =]
theorem coplanarAnchorAngleDispFun_apply_inr (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (ta : ↥(coplanarDispTupleFinset G) × Fin 3) :
    coplanarAnchorAngleDispFun G w μ isAnchor p (Sum.inr ta) =
      coplanarDispVecEval (μ ta.1.1) p ta.1.1 ta.2 :=
  rfl

/-- Zero characterization for `coplanarAnchorAngleDispFun`. -/
theorem coplanarAnchorAngleDispFun_eq_zero_iff (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    coplanarAnchorAngleDispFun G w μ isAnchor p = 0 ↔
      anchorAngleFun G w isAnchor p = 0 ∧ coplanarDispFun G μ p = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [anchorAngleFun_def, angleFunOn_eq_zero_iff]
      intro t ht
      simpa using congrArg (· (Sum.inl ⟨t, ht⟩)) h
    · rw [coplanarDispFun_eq_zero_iff]
      intro t ht
      ext a
      simpa using congrArg (· (Sum.inr (⟨t, ht⟩, a))) h
  · rintro ⟨ha, hd⟩
    rw [anchorAngleFun_def, angleFunOn_eq_zero_iff] at ha
    rw [coplanarDispFun_eq_zero_iff] at hd
    ext x
    rcases x with t | ⟨t, a⟩
    · exact ha t.1 t.2
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v a) (hd t.1 t.2)

/-- Coplanar anchor-only angle-displacement rigidity operator. -/
noncomputable def coplanarAnchorRigidityMap (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    (V → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
      EuclideanSpace ℝ
        (↥(anchorAngleTripleFinset G isAnchor) ⊕ ↥(coplanarDispTupleFinset G) × Fin 3) where
  toFun dq := WithLp.toLp 2 (Sum.elim
    (fun t => anglePairDeriv (w t.1) p dq t.1)
    (fun ta => coplanarDispVecEval (μ ta.1.1) dq ta.1.1 ta.2))
  map_add' x y := by
    ext row
    rcases row with t | ⟨t, a⟩
    · simp only [PiLp.add_apply, Sum.elim_inl, anglePairDeriv_def, Pi.add_apply, inner_add_right]
      ring
    · simp only [PiLp.add_apply, Sum.elim_inr, coplanarDispVecEval_def, Pi.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  map_smul' c x := by
    ext row
    rcases row with t | ⟨t, a⟩
    · simp only [RingHom.id_apply, PiLp.smul_apply, Sum.elim_inl, anglePairDeriv_def,
        Pi.smul_apply, real_inner_smul_right, smul_eq_mul]
      ring
    · simp only [RingHom.id_apply, PiLp.smul_apply, Sum.elim_inr, coplanarDispVecEval_def,
        Pi.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
      ring

/-- Definitional unfolding of `coplanarAnchorRigidityMap`. -/
theorem coplanarAnchorRigidityMap_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p dq : V → EuclideanSpace ℝ (Fin 3)) :
    coplanarAnchorRigidityMap G w μ isAnchor p dq = WithLp.toLp 2 (Sum.elim
      (fun t => anglePairDeriv (w t.1) p dq t.1)
      (fun ta => coplanarDispVecEval (μ ta.1.1) dq ta.1.1 ta.2)) :=
  rfl

/-- Left (angle) coordinate evaluation of `coplanarAnchorRigidityMap`. -/
@[simp, grind =]
theorem coplanarAnchorRigidityMap_apply_inl (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p dq : V → EuclideanSpace ℝ (Fin 3)) (t : ↥(anchorAngleTripleFinset G isAnchor)) :
    coplanarAnchorRigidityMap G w μ isAnchor p dq (Sum.inl t) =
      anglePairDeriv (w t.1) p dq t.1 :=
  rfl

/-- Right (coplanar displacement) coordinate evaluation of `coplanarAnchorRigidityMap`. -/
@[simp, grind =]
theorem coplanarAnchorRigidityMap_apply_inr (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p dq : V → EuclideanSpace ℝ (Fin 3)) (ta : ↥(coplanarDispTupleFinset G) × Fin 3) :
    coplanarAnchorRigidityMap G w μ isAnchor p dq (Sum.inr ta) =
      coplanarDispVecEval (μ ta.1.1) dq ta.1.1 ta.2 :=
  rfl

/-- Angle coordinates of `coplanarAnchorRigidityMap` vanish on anchor-zero perturbations. -/
theorem coplanarAnchorRigidityMap_inl_eq_zero_of_anchor_zero (isAnchor : V → Prop)
    [DecidablePred isAnchor] (p dq : V → EuclideanSpace ℝ (Fin 3))
    (hdq : ∀ v, isAnchor v → dq v = 0) (t : ↥(anchorAngleTripleFinset G isAnchor)) :
    coplanarAnchorRigidityMap G w μ isAnchor p dq (Sum.inl t) = 0 := by
  rcases t with ⟨⟨i, j, k⟩, ht⟩
  rcases (mem_anchorAngleTripleFinset G isAnchor i j k).mp ht with ⟨_, hi, hj, hk⟩
  simp only [coplanarAnchorRigidityMap_apply_inl, anglePairDeriv_def, hdq i hi, hdq j hj,
    hdq k hk, inner_zero_right, add_zero]

/-- `coplanarAnchorRigidityMap` vanishes on `p` iff `coplanarAnchorAngleDispFun` vanishes. -/
theorem coplanarAnchorRigidityMap_self_eq_zero_iff (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    coplanarAnchorRigidityMap G w μ isAnchor p p = 0 ↔
      coplanarAnchorAngleDispFun G w μ isAnchor p = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> ext x <;> rcases x with t | ta
  · have ht := congrArg (· (Sum.inl t)) h
    rw [coplanarAnchorRigidityMap_apply_inl, anglePairDeriv_self] at ht
    change 2 * anglePairEval (w t.1) p t.1 = 0 at ht
    change anglePairEval (w t.1) p t.1 = 0
    linarith
  · simpa using congrArg (· (Sum.inr ta)) h
  · have ht := congrArg (· (Sum.inl t)) h
    change anglePairEval (w t.1) p t.1 = 0 at ht
    simp [ht, anglePairDeriv_self]
  · simpa using congrArg (· (Sum.inr ta)) h

/-- Every trivial infinitesimal motion lies in `ker (coplanarAnchorRigidityMap)` when
`coplanarAnchorAngleDispFun G w μ isAnchor p = 0`. -/
theorem trivialMotionSubspace_le_ker_coplanarAnchorRigidityMap (isAnchor : V → Prop)
    [DecidablePred isAnchor] {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : coplanarAnchorAngleDispFun G w μ isAnchor p = 0) :
    trivialMotionSubspace p ≤ LinearMap.ker (coplanarAnchorRigidityMap G w μ isAnchor p) := by
  have hd0 := (coplanarDispFun_eq_zero_iff G μ p).mp
    ((coplanarAnchorAngleDispFun_eq_zero_iff G w μ isAnchor p).mp hp).2
  rw [trivialMotionSubspace_def, sup_le_iff, sup_le_iff]
  refine ⟨⟨fun dq hdq => ?_, fun dq hdq => ?_⟩, ?_⟩
  · obtain ⟨t, ht⟩ := (mem_transMotionSubspace_iff dq).mp hdq
    rw [LinearMap.mem_ker]
    ext x
    rcases x with r | ⟨r, b⟩ <;>
      simp [coplanarAnchorRigidityMap_apply_inl, coplanarAnchorRigidityMap_apply_inr,
        anglePairDeriv_eq_inner_diff, coplanarDispVecEval_def, ht]
  · obtain ⟨A, hA, hA'⟩ := (mem_rotMotionSubspace_iff p dq).mp hdq
    rw [LinearMap.mem_ker]
    ext x
    rcases x with r | ⟨r, b⟩
    · simp only [coplanarAnchorRigidityMap_apply_inl, anglePairDeriv_eq_inner_diff, hA',
        ← map_sub, inner_skewAdjoint_left_add_right hA, mul_zero, add_zero, PiLp.zero_apply]
    · have hvec : coplanarDispVecEval (μ r.1) dq r.1 =
          A.toEuclideanLin (coplanarDispVecEval (μ r.1) p r.1) := by
        simp only [coplanarDispVecEval_def, hA', ← map_sub, ← map_smul, ← map_add]
      change coplanarDispVecEval (μ r.1) dq r.1 b = 0
      rw [hvec, hd0 r.1 r.2, map_zero]
      rfl
  · rw [scaleMotionSubspace_def, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
      coplanarAnchorRigidityMap_self_eq_zero_iff]
    exact hp

/-- Coplanar anchor-only angle-displacement rigidity matrix. -/
def coplanarAnchorRigidityMatrix (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    Matrix (↥(anchorAngleTripleFinset G isAnchor) ⊕ ↥(coplanarDispTupleFinset G) × Fin 3)
      (V × Fin 3) ℝ :=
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
      let (i, j, k, h) := t.1
      let μt := μ t.1
      if b = va.2 then (if va.1 = i then -(μt 0 + μt 1 + μt 2) else 0) +
        (if va.1 = j then μt 0 else 0) + (if va.1 = k then μt 1 else 0) +
        (if va.1 = h then μt 2 else 0) else 0

/-- Definitional unfolding of `coplanarAnchorRigidityMatrix`. -/
theorem coplanarAnchorRigidityMatrix_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    coplanarAnchorRigidityMatrix G w μ isAnchor p =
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
          let (i, j, k, h) := t.1
          let μt := μ t.1
          if b = va.2 then (if va.1 = i then -(μt 0 + μt 1 + μt 2) else 0) +
            (if va.1 = j then μt 0 else 0) + (if va.1 = k then μt 1 else 0) +
            (if va.1 = h then μt 2 else 0) else 0 :=
  rfl

/-- Matrix-vector product by `coplanarAnchorRigidityMatrix` equals `coplanarAnchorRigidityMap`. -/
theorem coplanarAnchorRigidityMatrix_mulVec_eq (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p dq : V → EuclideanSpace ℝ (Fin 3)) :
    coplanarAnchorRigidityMatrix G w μ isAnchor p *ᵥ configToVec dq =
      (coplanarAnchorRigidityMap G w μ isAnchor p dq).ofLp := by
  ext row
  simp only [Matrix.mulVec, dotProduct, coplanarAnchorRigidityMatrix, Matrix.of_apply,
    configToVec_apply]
  rw [Fintype.sum_prod_type]
  rcases row with ⟨⟨i, j, k⟩, ht⟩ | ⟨⟨⟨i, j, k, h⟩, ht⟩, b⟩
  · dsimp only
    rw [Finset.sum_comm]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, coplanarAnchorRigidityMap_def, WithLp.ofLp_toLp,
      Sum.elim_inl, anglePairDeriv_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  · dsimp only
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', coplanarAnchorRigidityMap_def, WithLp.ofLp_toLp,
      Sum.elim_inr, coplanarDispVecEval_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    ring

/-- Coplanar angle-displacement information matrix $D = R(p)^T R(p)$. -/
noncomputable def coplanarInfoMatrix (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) : Matrix (V × Fin 3) (V × Fin 3) ℝ :=
  let R := coplanarAnchorRigidityMatrix G w μ isAnchor p
  Rᵀ * R

/-- Definitional unfolding of `coplanarInfoMatrix`. -/
theorem coplanarInfoMatrix_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    coplanarInfoMatrix G w μ isAnchor p =
      (coplanarAnchorRigidityMatrix G w μ isAnchor p)ᵀ *
        coplanarAnchorRigidityMatrix G w μ isAnchor p :=
  rfl

/-- Free-free block $D_{ff}$ of `coplanarInfoMatrix`. -/
noncomputable def coplanarInfoFF (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    Matrix (FreeIdx V isAnchor) (FreeIdx V isAnchor) ℝ :=
  (coplanarInfoMatrix G w μ isAnchor p).submatrix
    (fun vf => (vf.1.1, vf.2)) (fun vf => (vf.1.1, vf.2))

/-- Definitional unfolding of `coplanarInfoFF`. -/
theorem coplanarInfoFF_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    coplanarInfoFF G w μ isAnchor p =
      (coplanarInfoMatrix G w μ isAnchor p).submatrix
        (fun vf => (vf.1.1, vf.2)) (fun vf => (vf.1.1, vf.2)) :=
  rfl

/-- `coplanarInfoMatrix` is symmetric (Hermitian over $\mathbb{R}$). -/
theorem coplanarInfoMatrix_isHermitian (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    (coplanarInfoMatrix G w μ isAnchor p).IsHermitian := by
  ext i j
  simp only [coplanarInfoMatrix_def, Matrix.conjTranspose_apply, Matrix.mul_apply,
    Matrix.transpose_apply, star_trivial, mul_comm]

/-- `coplanarInfoMatrix` is positive semidefinite. -/
theorem coplanarInfoMatrix_posSemidef (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    (coplanarInfoMatrix G w μ isAnchor p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (coplanarInfoMatrix_isHermitian G w μ isAnchor p) fun x => ?_
  let R := coplanarAnchorRigidityMatrix G w μ isAnchor p
  have h1 : star x ⬝ᵥ coplanarInfoMatrix G w μ isAnchor p *ᵥ x = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
    rw [coplanarInfoMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    rfl
  rw [h1]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- `coplanarInfoFF` is positive semidefinite. -/
theorem coplanarInfoFF_posSemidef (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) : (coplanarInfoFF G w μ isAnchor p).PosSemidef :=
  (coplanarInfoMatrix_posSemidef G w μ isAnchor p).submatrix _

/-- Quadratic form of `coplanarInfoMatrix` equals `‖coplanarAnchorRigidityMap ... q‖ ^ 2`. -/
theorem dotProduct_coplanarInfoMatrix_eq_norm_sq (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p q : V → EuclideanSpace ℝ (Fin 3)) :
    configToVec q ⬝ᵥ coplanarInfoMatrix G w μ isAnchor p *ᵥ configToVec q =
      ‖coplanarAnchorRigidityMap G w μ isAnchor p q‖ ^ 2 := by
  have hmul : coplanarAnchorRigidityMatrix G w μ isAnchor p *ᵥ configToVec q =
      (coplanarAnchorRigidityMap G w μ isAnchor p q).ofLp :=
    coplanarAnchorRigidityMatrix_mulVec_eq G w μ isAnchor p q
  calc
    configToVec q ⬝ᵥ coplanarInfoMatrix G w μ isAnchor p *ᵥ configToVec q
      = configToVec q ⬝ᵥ ((coplanarAnchorRigidityMatrix G w μ isAnchor p)ᵀ *ᵥ
          (coplanarAnchorRigidityMatrix G w μ isAnchor p *ᵥ configToVec q)) := by
        rw [coplanarInfoMatrix_def, Matrix.mulVec_mulVec]
    _ = (coplanarAnchorRigidityMatrix G w μ isAnchor p *ᵥ configToVec q) ⬝ᵥ
          (coplanarAnchorRigidityMatrix G w μ isAnchor p *ᵥ configToVec q) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = ‖coplanarAnchorRigidityMap G w μ isAnchor p q‖ ^ 2 := by
        rw [hmul, ← real_inner_self_eq_norm_sq]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rfl

/-- Free-coordinate quadratic form of `coplanarInfoFF` for anchor-zero perturbations. -/
theorem dotProduct_coplanarInfoFF_of_anchor_zero (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p x : V → EuclideanSpace ℝ (Fin 3)) (hx : ∀ v, isAnchor v → x v = 0) :
    freeVec isAnchor x ⬝ᵥ coplanarInfoFF G w μ isAnchor p *ᵥ freeVec isAnchor x =
      configToVec x ⬝ᵥ coplanarInfoMatrix G w μ isAnchor p *ᵥ configToVec x := by
  let D := coplanarInfoMatrix G w μ isAnchor p
  have hu : ∀ v : V, isAnchor v → ∀ a : Fin 3, configToVec x (v, a) = 0 := fun v hv a => by
    simp [configToVec_apply, hx v hv]
  have hrow : ∀ i : V × Fin 3, (D *ᵥ configToVec x) i =
      ∑ vf : FreeIdx V isAnchor, D i (vf.1.1, vf.2) * freeVec isAnchor x vf := fun i => by
    rw [Matrix.mulVec, dotProduct, sum_prod_anchor_free isAnchor fun j => D i j * configToVec x j]
    have h0 : ∑ va : AnchorIdx V isAnchor, D i (va.1.1, va.2) * configToVec x (va.1.1, va.2) = 0 :=
      Finset.sum_eq_zero fun va _ => by rw [hu va.1.1 va.1.2 va.2, mul_zero]
    rw [h0, zero_add]
    rfl
  rw [dotProduct, dotProduct,
    sum_prod_anchor_free isAnchor fun i => configToVec x i * (D *ᵥ configToVec x) i]
  have h0 : ∑ va : AnchorIdx V isAnchor,
      configToVec x (va.1.1, va.2) * (D *ᵥ configToVec x) (va.1.1, va.2) = 0 :=
    Finset.sum_eq_zero fun va _ => by rw [hu va.1.1 va.1.2 va.2, zero_mul]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun vf _ => ?_
  rw [hrow (vf.1.1, vf.2)]
  rfl

/-- Block form of `coplanarInfoMatrix *ᵥ x` at free coordinates when `x` vanishes on anchors. -/
theorem coplanarInfoMatrix_mulVec_free_of_anchor_zero (isAnchor : V → Prop)
    [DecidablePred isAnchor] (p x : V → EuclideanSpace ℝ (Fin 3))
    (hx : ∀ v, isAnchor v → x v = 0) (vf : FreeIdx V isAnchor) :
    (coplanarInfoMatrix G w μ isAnchor p *ᵥ configToVec x) (vf.1.1, vf.2) =
      (coplanarInfoFF G w μ isAnchor p *ᵥ freeVec isAnchor x) vf := by
  rw [Matrix.mulVec, dotProduct, sum_prod_anchor_free isAnchor fun j =>
    coplanarInfoMatrix G w μ isAnchor p (vf.1.1, vf.2) j * configToVec x j]
  have h0 : ∑ va : AnchorIdx V isAnchor,
      coplanarInfoMatrix G w μ isAnchor p (vf.1.1, vf.2) (va.1.1, va.2) *
        configToVec x (va.1.1, va.2) = 0 :=
    Finset.sum_eq_zero fun va _ => by simp [configToVec_apply, hx va.1.1 va.1.2]
  rw [h0, zero_add]
  rfl

/-- Kernel equivalence: `configToVec δp ∈ ker (coplanarInfoMatrix)` iff
`δp ∈ ker (coplanarAnchorRigidityMap)`. -/
theorem ker_coplanarInfoMatrix_eq_ker_coplanarAnchorRigidityMap (isAnchor : V → Prop)
    [DecidablePred isAnchor] (p δp : V → EuclideanSpace ℝ (Fin 3)) :
    configToVec δp ∈ LinearMap.ker (coplanarInfoMatrix G w μ isAnchor p).mulVecLin ↔
      δp ∈ LinearMap.ker (coplanarAnchorRigidityMap G w μ isAnchor p) := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    ← posSemidef_dotProduct_mulVec_eq_zero_iff (coplanarInfoMatrix_posSemidef G w μ isAnchor p),
    dotProduct_coplanarInfoMatrix_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]

/-- Solution predicate for coplanar Problem 1: `pHat` satisfies `coplanarDispFun G μ pHat = 0` and
matches `p` on all anchor nodes. -/
def IsCoplanarProblem1Sol (isAnchor : V → Prop) (p pHat : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  coplanarDispFun G μ pHat = 0 ∧ ∀ v, isAnchor v → pHat v = p v

/-- Definitional unfolding of `IsCoplanarProblem1Sol`. -/
theorem isCoplanarProblem1Sol_def (isAnchor : V → Prop)
    (p pHat : V → EuclideanSpace ℝ (Fin 3)) :
    IsCoplanarProblem1Sol G μ isAnchor p pHat ↔
      coplanarDispFun G μ pHat = 0 ∧ ∀ v, isAnchor v → pHat v = p v :=
  Iff.rfl

/-- Characterization of `IsCoplanarProblem1Sol`. -/
@[simp, grind =]
theorem isCoplanarProblem1Sol_iff (isAnchor : V → Prop)
    (p pHat : V → EuclideanSpace ℝ (Fin 3)) :
    IsCoplanarProblem1Sol G μ isAnchor p pHat ↔
      coplanarDispFun G μ pHat = 0 ∧ ∀ v, isAnchor v → pHat v = p v :=
  Iff.rfl

/-- Coplanar localizability: the solution `p` to the coplanar localization problem is unique. -/
def IsCoplanarLocalizable (isAnchor : V → Prop) (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃! pHat : V → EuclideanSpace ℝ (Fin 3), IsCoplanarProblem1Sol G μ isAnchor p pHat

/-- Definitional unfolding of `IsCoplanarLocalizable`. -/
theorem isCoplanarLocalizable_def (isAnchor : V → Prop) (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsCoplanarLocalizable G μ isAnchor p ↔
      ∃! pHat : V → EuclideanSpace ℝ (Fin 3), IsCoplanarProblem1Sol G μ isAnchor p pHat :=
  Iff.rfl

/-- Characterization of `IsCoplanarLocalizable`. -/
@[simp, grind =]
theorem isCoplanarLocalizable_iff (isAnchor : V → Prop) (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsCoplanarLocalizable G μ isAnchor p ↔
      ∃! pHat : V → EuclideanSpace ℝ (Fin 3), IsCoplanarProblem1Sol G μ isAnchor p pHat :=
  Iff.rfl

/-- Under `coplanarDispFun G μ p = 0`, `(G, p)` is coplanarly localizable if and only if every
`IsCoplanarProblem1Sol` equals `p`. -/
theorem isCoplanarLocalizable_iff_eq_of_sol {isAnchor : V → Prop}
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : coplanarDispFun G μ p = 0) :
    IsCoplanarLocalizable G μ isAnchor p ↔
      ∀ pHat : V → EuclideanSpace ℝ (Fin 3), IsCoplanarProblem1Sol G μ isAnchor p pHat →
        pHat = p :=
  ⟨fun ⟨_, _, huniq⟩ pHat hpHat =>
     (huniq pHat hpHat).trans (huniq p ⟨hp, fun _ _ => rfl⟩).symm,
   fun h => ⟨p, ⟨hp, fun _ _ => rfl⟩, h⟩⟩

/-- Coplanar anchor-only infinitesimal angle-displacement rigidity in $\mathbb{R}^3$. -/
def IsInfinitesimallyCoplanarAnchorAngleDispRigid (isAnchor : V → Prop)
    [DecidablePred isAnchor] (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  LinearMap.ker (coplanarAnchorRigidityMap G w μ isAnchor p) = trivialMotionSubspace p ∧
    Module.finrank ℝ (LinearMap.ker (coplanarAnchorRigidityMap G w μ isAnchor p)) = 7

/-- Definitional unfolding of `IsInfinitesimallyCoplanarAnchorAngleDispRigid`. -/
theorem isInfinitesimallyCoplanarAnchorAngleDispRigid_def (isAnchor : V → Prop)
    [DecidablePred isAnchor] (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsInfinitesimallyCoplanarAnchorAngleDispRigid G w μ isAnchor p ↔
      LinearMap.ker (coplanarAnchorRigidityMap G w μ isAnchor p) = trivialMotionSubspace p ∧
        Module.finrank ℝ (LinearMap.ker (coplanarAnchorRigidityMap G w μ isAnchor p)) = 7 :=
  Iff.rfl

/-- Characterization of `IsInfinitesimallyCoplanarAnchorAngleDispRigid`. -/
@[simp, grind =]
theorem isInfinitesimallyCoplanarAnchorAngleDispRigid_iff (isAnchor : V → Prop)
    [DecidablePred isAnchor] (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsInfinitesimallyCoplanarAnchorAngleDispRigid G w μ isAnchor p ↔
      LinearMap.ker (coplanarAnchorRigidityMap G w μ isAnchor p) = trivialMotionSubspace p ∧
        Module.finrank ℝ (LinearMap.ker (coplanarAnchorRigidityMap G w μ isAnchor p)) = 7 :=
  Iff.rfl

/-- Coplanar infinitesimal rigidity automatically forces `coplanarAnchorAngleDispFun = 0`. -/
theorem coplanarAnchorAngleDispFun_eq_zero_of_isInfinitesimallyCoplanarAnchorAngleDispRigid
    {isAnchor : V → Prop} [DecidablePred isAnchor] {w} {μ} {p : V → EuclideanSpace ℝ (Fin 3)}
    (hrig : IsInfinitesimallyCoplanarAnchorAngleDispRigid G w μ isAnchor p) :
    coplanarAnchorAngleDispFun G w μ isAnchor p = 0 := by
  have hp_mem : p ∈ LinearMap.ker (coplanarAnchorRigidityMap G w μ isAnchor p) := by
    rw [hrig.1]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton p))
  exact (coplanarAnchorRigidityMap_self_eq_zero_iff G w μ isAnchor p).mp
    (LinearMap.mem_ker.mp hp_mem)

private lemma mulVec_inj_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hunit : IsUnit M) : Function.Injective M.mulVec := by
  obtain ⟨U, hU⟩ := hunit
  intro x y hxy
  calc
    x = (1 : Matrix n n ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = ((↑U⁻¹ : Matrix n n ℝ) * M) *ᵥ x := by
        rw [← hU, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    _ = (↑U⁻¹ : Matrix n n ℝ) *ᵥ (M *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (↑U⁻¹ : Matrix n n ℝ) *ᵥ (M *ᵥ y) := by rw [hxy]
    _ = ((↑U⁻¹ : Matrix n n ℝ) * M) *ᵥ y := Matrix.mulVec_mulVec _ _ _
    _ = (1 : Matrix n n ℝ) *ᵥ y := by
        rw [← hU, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    _ = y := Matrix.one_mulVec y

/-- Under `coplanarDispFun G μ p = 0`, `q` solves coplanar Problem 1 iff `q` matches `p` on
anchors and `freeVec q - freeVec p` lies in `ker (coplanarInfoFF)`. -/
theorem isCoplanarProblem1Sol_iff_coplanarInfoFF_mulVec_eq_zero (isAnchor : V → Prop)
    [DecidablePred isAnchor] {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hp : coplanarDispFun G μ p = 0) :
    IsCoplanarProblem1Sol G μ isAnchor p q ↔
      (∀ v, isAnchor v → q v = p v) ∧
        coplanarInfoFF G w μ isAnchor p *ᵥ (freeVec isAnchor q - freeVec isAnchor p) = 0 := by
  rw [isCoplanarProblem1Sol_iff]
  constructor
  · rintro ⟨hq_disp, hq_a⟩
    refine ⟨hq_a, ?_⟩
    rw [← posSemidef_dotProduct_mulVec_eq_zero_iff (coplanarInfoFF_posSemidef G w μ isAnchor p)]
    have hdisp_sub : coplanarDispFun G μ (q - p) = 0 := by
      ext ⟨t, a⟩
      have hq0 := congrArg (· (t, a)) hq_disp
      have hp0 := congrArg (· (t, a)) hp
      simp only [coplanarDispFun_def, coplanarDispFunOn_apply, coplanarDispVecEval_def,
        PiLp.zero_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Pi.sub_apply] at hq0 hp0 ⊢
      linarith
    have hR0 : coplanarAnchorRigidityMap G w μ isAnchor p (q - p) = 0 := by
      ext row
      rcases row with t | ⟨t, a⟩
      · exact coplanarAnchorRigidityMap_inl_eq_zero_of_anchor_zero G w μ isAnchor p (q - p)
          (fun v hv => by simp [hq_a v hv]) t
      · change (coplanarDispVecEval (μ t.1) (q - p) t.1).ofLp a = 0
        have := congrArg (· (t, a)) hdisp_sub
        simpa [coplanarDispFun_def, coplanarDispFunOn_apply] using this
    have hquad := dotProduct_coplanarInfoMatrix_eq_norm_sq G w μ isAnchor p (q - p)
    rw [hR0, norm_zero, sq, mul_zero] at hquad
    have hf := dotProduct_coplanarInfoFF_of_anchor_zero G w μ isAnchor p (q - p)
      (fun v hv => by simp [hq_a v hv])
    have hfree_sub : freeVec isAnchor (q - p) = freeVec isAnchor q - freeVec isAnchor p := rfl
    rw [hfree_sub] at hf
    rw [hf, hquad]
  · rintro ⟨hq_a, hff0⟩
    refine ⟨?_, hq_a⟩
    have hquad : configToVec (q - p) ⬝ᵥ coplanarInfoMatrix G w μ isAnchor p *ᵥ
        configToVec (q - p) = 0 := by
      rw [← dotProduct_coplanarInfoFF_of_anchor_zero G w μ isAnchor p (q - p)
        (fun v hv => by simp [hq_a v hv])]
      change (freeVec isAnchor q - freeVec isAnchor p) ⬝ᵥ
        coplanarInfoFF G w μ isAnchor p *ᵥ (freeVec isAnchor q - freeVec isAnchor p) = 0
      rw [hff0, dotProduct_zero]
    rw [dotProduct_coplanarInfoMatrix_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hquad
    ext ⟨t, a⟩
    have hta := congrArg (· (Sum.inr (t, a))) hquad
    have hp0 := congrArg (· (t, a)) hp
    simp only [coplanarAnchorRigidityMap_apply_inr, coplanarDispVecEval_def, PiLp.zero_apply,
      Pi.sub_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hta
    simp only [coplanarDispFun_def, coplanarDispFunOn_apply, coplanarDispVecEval_def,
      PiLp.zero_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp0 ⊢
    linarith

/-- Algebraic localizability condition for coplanar networks: under `coplanarDispFun G μ p = 0`,
`(G, p)` is coplanarly localizable if and only if `coplanarInfoFF` is nonsingular (`IsUnit`). -/
theorem isCoplanarLocalizable_iff_isUnit_coplanarInfoFF (isAnchor : V → Prop)
    [DecidablePred isAnchor] {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : coplanarDispFun G μ p = 0) :
    IsCoplanarLocalizable G μ isAnchor p ↔ IsUnit (coplanarInfoFF G w μ isAnchor p) := by
  rw [isCoplanarLocalizable_iff_eq_of_sol G μ hp]
  constructor
  · intro huniq
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ne_eq,
      ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨x, hx0, hmul⟩
    let q : V → EuclideanSpace ℝ (Fin 3) := p + freeVecExtend isAnchor x
    have hqa : ∀ v, isAnchor v → q v = p v := fun v hv => by
      simp [q, freeVecExtend_of_isAnchor _ _ hv]
    have hfq : freeVec isAnchor q - freeVec isAnchor p = x := by
      ext ⟨⟨v, hv⟩, a⟩
      simp only [Pi.sub_apply, freeVec_apply, q, Pi.add_apply, PiLp.add_apply]
      rw [freeVecExtend_of_not_isAnchor isAnchor x hv a]
      ring
    have hq_sol : IsCoplanarProblem1Sol G μ isAnchor p q :=
      (isCoplanarProblem1Sol_iff_coplanarInfoFF_mulVec_eq_zero G w μ isAnchor hp).mpr
        ⟨hqa, by rwa [hfq]⟩
    have hqp_sub : q - p = 0 := sub_eq_zero.mpr (huniq q hq_sol)
    apply hx0
    rw [← hfq]
    ext ⟨⟨v, hv⟩, a⟩
    simpa [freeVec_apply] using congrArg (fun f => f v a) hqp_sub
  · intro hunit q hq
    obtain ⟨hqa, hmul⟩ :=
      (isCoplanarProblem1Sol_iff_coplanarInfoFF_mulVec_eq_zero G w μ isAnchor hp).mp hq
    have hdiff0 : freeVec isAnchor q - freeVec isAnchor p = 0 :=
      mulVec_inj_of_isUnit hunit (by simpa using hmul)
    ext v a
    by_cases hv : isAnchor v
    · simp [hqa v hv]
    · have := congrFun hdiff0 (⟨v, hv⟩, a)
      simp only [Pi.sub_apply, freeVec_apply, Pi.zero_apply, sub_eq_zero] at this
      exact this

/-- If `coplanarInfoFF` is nonsingular (`IsUnit`), then it is positive definite. -/
theorem coplanarInfoFF_posDef_of_isUnit (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (hunit : IsUnit (coplanarInfoFF G w μ isAnchor p)) :
    (coplanarInfoFF G w μ isAnchor p).PosDef := by
  have hpsd := coplanarInfoFF_posSemidef G w μ isAnchor p
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx => ?_
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) fun h0 => ?_
  have hx0 := (posSemidef_dotProduct_mulVec_eq_zero_iff hpsd x).mp (by simpa using h0.symm)
  exact hx (mulVec_inj_of_isUnit hunit (by simpa using hx0))

/-- Rigidity localizability condition for coplanar networks: under `coplanarDispFun G μ p = 0`,
`(G, p)` is coplanarly localizable if and only if every nonzero infinitesimal motion in
`ker (coplanarInfoMatrix)` is nonzero at some anchor node. -/
theorem isCoplanarLocalizable_iff_forall_anchor_ne_zero (isAnchor : V → Prop)
    [DecidablePred isAnchor] {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : coplanarDispFun G μ p = 0) :
    IsCoplanarLocalizable G μ isAnchor p ↔
      ∀ δp : V → EuclideanSpace ℝ (Fin 3),
        configToVec δp ∈ LinearMap.ker (coplanarInfoMatrix G w μ isAnchor p).mulVecLin →
        δp ≠ 0 → ∃ v, isAnchor v ∧ δp v ≠ 0 := by
  rw [isCoplanarLocalizable_iff_isUnit_coplanarInfoFF G w μ isAnchor hp,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro hnonsing δp hker hne
    by_contra hanch
    push Not at hanch
    have hfree_ne : freeVec isAnchor δp ≠ 0 := fun hf0 => hne <| by
      ext v a
      by_cases hv : isAnchor v
      · simp [hanch v hv]
      · exact congrFun hf0 (⟨v, hv⟩, a)
    apply hnonsing
    refine ⟨freeVec isAnchor δp, hfree_ne, ?_⟩
    have hD0 : coplanarInfoMatrix G w μ isAnchor p *ᵥ configToVec δp = 0 := by
      simpa [LinearMap.mem_ker] using hker
    ext vf
    have hrow := congrFun hD0 (vf.1.1, vf.2)
    rwa [coplanarInfoMatrix_mulVec_free_of_anchor_zero G w μ isAnchor p δp hanch vf] at hrow
  · intro hall ⟨x, hx0, hmul⟩
    let δp := freeVecExtend isAnchor x
    have hδp_ne : δp ≠ 0 := fun h0 => hx0 <| by
      ext vf
      have harg := congrArg (fun f : V → EuclideanSpace ℝ (Fin 3) => f vf.1.1 vf.2) h0
      simpa [δp, freeVecExtend_of_not_isAnchor _ _ vf.1.2] using harg
    have hδp_ker :
        configToVec δp ∈ LinearMap.ker (coplanarInfoMatrix G w μ isAnchor p).mulVecLin := by
      rw [ker_coplanarInfoMatrix_eq_ker_coplanarAnchorRigidityMap, LinearMap.mem_ker]
      have hquad :
          configToVec δp ⬝ᵥ coplanarInfoMatrix G w μ isAnchor p *ᵥ configToVec δp = 0 := by
        rw [← dotProduct_coplanarInfoFF_of_anchor_zero G w μ isAnchor p δp
          (fun v hv => freeVecExtend_of_isAnchor isAnchor x hv)]
        have hf : freeVec isAnchor δp = x := freeVec_freeVecExtend isAnchor x
        rw [hf, hmul, dotProduct_zero]
      rw [dotProduct_coplanarInfoMatrix_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hquad
      exact hquad
    obtain ⟨v, hv, hne⟩ := hall δp hδp_ker hδp_ne
    exact hne (freeVecExtend_of_isAnchor isAnchor x hv)

/-- Coplanar rigidity localizability criterion directly in terms of `coplanarAnchorRigidityMap`. -/
theorem isCoplanarLocalizable_iff_forall_anchor_ne_zero_rigidityMap (isAnchor : V → Prop)
    [DecidablePred isAnchor] {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : coplanarDispFun G μ p = 0) :
    IsCoplanarLocalizable G μ isAnchor p ↔
      ∀ δp : V → EuclideanSpace ℝ (Fin 3),
        δp ∈ LinearMap.ker (coplanarAnchorRigidityMap G w μ isAnchor p) →
        δp ≠ 0 → ∃ v, isAnchor v ∧ δp v ≠ 0 := by
  rw [isCoplanarLocalizable_iff_forall_anchor_ne_zero G w μ isAnchor hp]
  simp only [ker_coplanarInfoMatrix_eq_ker_coplanarAnchorRigidityMap]

end CoplanarGraphMaps
end CoplanarLocalizabilityDefs

end Papers.arxiv_2312_11888
