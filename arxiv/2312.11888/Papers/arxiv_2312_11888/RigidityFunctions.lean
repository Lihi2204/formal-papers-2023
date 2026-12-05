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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2312_11888.DirectSimilarity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Angle-Displacement Functions and Smoothness

This module formalizes coordinate bridges between 3-D vertex configurations and Euclidean vectors,
graph triangle and anchor-triangle index sets, the angle function $B_{\Upsilon_{\mathcal{G}}}$,
displacement function $L_{\mathcal{X}_{\mathcal{G}}}$, combined angle-displacement function
$f_{\mathcal{T}_{\mathcal{G}}}$, direct similarity invariance, and Fréchet differentiability and
smoothness under standard Lean axioms.

## Main declarations

- **Coordinate bridges**: `configToVec`, `configToLp`, `inner_configToLp`,
  `norm_configToLp_sq`, `finrank_configSpace`.
- **Tuple sets**: `angleTriples`, `angleTripleFinset`, `anchorAngleTriples`,
  `anchorAngleTripleFinset`, `angleTripleFinset_subset_top`, `dispTupleFinset_subset_top`.
- **Angle-displacement functions**: `anglePairEval`, `dispVecEval`, `angleFunOn`, `dispFunOn`,
  `angleDispFunOn`, `angleFun`, `dispFun`, `angleDispFun`, `anchorAngleFun`,
  `anchorAngleDispFun`, `angleDispFun_eq_zero_of_areDirectlySimilar`.
- **Fréchet derivatives**: `anglePairDeriv`, `anglePairDeriv_eq_inner_diff`,
  `anglePairDeriv_affine_transform`, `angleDispDerivCLM`, `hasFDerivAt_angleDispFunOn`,
  `contDiff_angleDispFunOn`.

## Source correspondence

Formalized from `bare_jrnl.tex` (`arXiv:2312.11888v1`):
- Section III.A: `\eqref{funa}`–`\eqref{cust}`, Remark 2, and smoothness/Jacobian of
  `f_{\mathcal{T}_{\mathcal{G}}}`.

## Formalization notes

None.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace EuclideanGeometry Matrix

namespace Papers.arxiv_2312_11888

/-! ### Configuration Coordinate Bridges -/

section ConfigBridges

variable {V : Type*}

/-- Linear equivalence flattening a 3-D network configuration into `V × Fin 3 → ℝ`. -/
def configToVec : (V → EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] (V × Fin 3 → ℝ) where
  toFun p va := p va.1 va.2
  invFun x v := WithLp.toLp 2 fun a => x (v, a)
  left_inv _ := by ext v a; rfl
  right_inv _ := by ext ⟨v, a⟩; rfl
  map_add' _ _ := by ext ⟨v, a⟩; rfl
  map_smul' _ _ := by ext ⟨v, a⟩; rfl

/-- Coordinate evaluation of `configToVec`. -/
@[simp, grind =]
theorem configToVec_apply (p : V → EuclideanSpace ℝ (Fin 3)) (va : V × Fin 3) :
    configToVec p va = p va.1 va.2 :=
  rfl

/-- Inverse coordinate evaluation of `configToVec`. -/
@[simp, grind =]
theorem configToVec_symm_apply (x : V × Fin 3 → ℝ) (v : V) (a : Fin 3) :
    configToVec.symm x v a = x (v, a) :=
  rfl

/-- Continuous linear equivalence from 3-D configurations to `EuclideanSpace ℝ (V × Fin 3)`. -/
noncomputable def configToLp :
    (V → EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] EuclideanSpace ℝ (V × Fin 3) where
  toLinearEquiv := configToVec.trans (WithLp.linearEquiv 2 ℝ (V × Fin 3 → ℝ)).symm
  continuous_toFun :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V × Fin 3 => ℝ)).symm.continuous.comp <|
      continuous_pi fun va => (PiLp.continuous_apply 2 _ va.2).comp (continuous_apply va.1)
  continuous_invFun := continuous_pi fun v =>
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp <|
      continuous_pi fun a => PiLp.continuous_apply 2 (fun _ => ℝ) (v, a)

/-- Coordinate evaluation of `configToLp`. -/
@[simp, grind =]
theorem configToLp_apply (p : V → EuclideanSpace ℝ (Fin 3))
    (va : V × Fin 3) : configToLp p va = p va.1 va.2 :=
  rfl

/-- Inverse coordinate evaluation of `configToLp`. -/
@[simp, grind =]
theorem configToLp_symm_apply
    (x : EuclideanSpace ℝ (V × Fin 3)) (v : V) (a : Fin 3) : configToLp.symm x v a = x (v, a) :=
  rfl

/-- Inner product identity `⟪configToLp p, configToLp q⟫_ℝ = ∑ v, ⟪p v, q v⟫_ℝ`. -/
theorem inner_configToLp [Fintype V] (p q : V → EuclideanSpace ℝ (Fin 3)) :
    ⟪configToLp p, configToLp q⟫_ℝ = ∑ v : V, ⟪p v, q v⟫_ℝ := by
  simp only [PiLp.inner_apply, configToLp_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type]

/-- Squared Euclidean norm identity `‖configToLp p‖ ^ 2 = ∑ v, ‖p v‖ ^ 2`. -/
theorem norm_configToLp_sq [Fintype V] (p : V → EuclideanSpace ℝ (Fin 3)) :
    ‖configToLp p‖ ^ 2 = ∑ v : V, ‖p v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_configToLp]
  exact Finset.sum_congr rfl fun v _ => real_inner_self_eq_norm_sq (p v)

/-- Product sup-norm bound `‖x‖ ≤ ‖configToLp x‖`. -/
theorem pi_norm_le_configToLp_norm [Fintype V] (x : V → EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ≤ ‖configToLp x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro v
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_configToLp_sq]
  exact Finset.single_le_sum (fun w _ => sq_nonneg (‖x w‖)) (Finset.mem_univ v)

/-- Euclidean `L²` norm bound `‖configToLp x‖ ≤ √|V| * ‖x‖`. -/
theorem configToLp_norm_le_sqrt_mul_pi_norm [Fintype V]
    (x : V → EuclideanSpace ℝ (Fin 3)) : ‖configToLp x‖ ≤ Real.sqrt (Fintype.card V) * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_configToLp_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    ∑ v : V, ‖x v‖ ^ 2 ≤ ∑ _ : V, ‖x‖ ^ 2 :=
      Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x v) 2
    _ = (Fintype.card V : ℝ) * ‖x‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Dimension of the 3-D network configuration space over a finite vertex type `V`. -/
theorem finrank_configSpace (V : Type*) [Fintype V] :
    Module.finrank ℝ (V → EuclideanSpace ℝ (Fin 3)) = 3 * Fintype.card V := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, finrank_euclideanSpace_fin,
    smul_eq_mul, mul_comm]

end ConfigBridges

/-! ### Tuple Sets and Angle-Displacement Functions -/

section AngleDispFunctions

variable {V : Type*}

/-- Ordered triangles `(i, j, k)` in `G` with `i < j < k`. -/
def angleTriples [LinearOrder V] (G : SimpleGraph V) : Set (V × V × V) :=
  { t | G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

/-- Membership characterization for `angleTriples`. -/
@[simp, grind =]
theorem mem_angleTriples [LinearOrder V] (G : SimpleGraph V) (i j k : V) :
    (i, j, k) ∈ angleTriples G ↔ G.Adj i j ∧ G.Adj i k ∧ G.Adj j k ∧ i < j ∧ j < k :=
  Iff.rfl

/-- Finite set of ordered triangles for a finite graph. -/
noncomputable def angleTripleFinset [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (V × V × V) :=
  (Finset.univ : Finset (V × V × V)).filter fun t =>
    G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2

/-- Membership characterization for `angleTripleFinset`. -/
@[simp, grind =]
theorem mem_angleTripleFinset [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j k : V) :
    (i, j, k) ∈ angleTripleFinset G ↔ G.Adj i j ∧ G.Adj i k ∧ G.Adj j k ∧ i < j ∧ j < k := by
  simp [angleTripleFinset]

/-- Coercion of `angleTripleFinset G` to `Set` equals `angleTriples G`. -/
@[simp, norm_cast]
theorem coe_angleTripleFinset [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (angleTripleFinset G : Set (V × V × V)) = angleTriples G := by
  ext ⟨i, j, k⟩
  simp

/-- Every graph's `angleTripleFinset` is contained in that of `⊤`. -/
theorem angleTripleFinset_subset_top [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    angleTripleFinset G ⊆ angleTripleFinset (⊤ : SimpleGraph V) := by
  intro ⟨i, j, k⟩ ht
  rw [mem_angleTripleFinset] at ht ⊢
  exact ⟨ht.1.ne, ht.2.1.ne, ht.2.2.1.ne, ht.2.2.2.1, ht.2.2.2.2⟩

/-- Every graph's `dispTupleFinset` is contained in that of `⊤`. -/
theorem dispTupleFinset_subset_top [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (⊤ : SimpleGraph V).Adj] :
    dispTupleFinset G ⊆ dispTupleFinset (⊤ : SimpleGraph V) := by
  intro ⟨i, j, k, h, l⟩ ht
  rw [mem_dispTupleFinset] at ht ⊢
  exact ⟨ht.1.ne, ht.2.1.ne, ht.2.2.1.ne, ht.2.2.2.1.ne, ht.2.2.2.2.1, ht.2.2.2.2.2.1,
    ht.2.2.2.2.2.2⟩

/-- Ordered triangles `(i, j, k)` in `G` whose vertices are all anchor nodes. -/
def anchorAngleTriples [LinearOrder V] (G : SimpleGraph V) (isAnchor : V → Prop) :
    Set (V × V × V) :=
  { t | t ∈ angleTriples G ∧ isAnchor t.1 ∧ isAnchor t.2.1 ∧ isAnchor t.2.2 }

/-- Membership characterization for `anchorAngleTriples`. -/
@[simp, grind =]
theorem mem_anchorAngleTriples [LinearOrder V] (G : SimpleGraph V)
    (isAnchor : V → Prop) (i j k : V) :
    (i, j, k) ∈ anchorAngleTriples G isAnchor ↔
      (i, j, k) ∈ angleTriples G ∧ isAnchor i ∧ isAnchor j ∧ isAnchor k :=
  Iff.rfl

/-- Finite set of ordered triangles in `G` whose vertices are all anchor nodes. -/
noncomputable def anchorAngleTripleFinset [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (isAnchor : V → Prop) [DecidablePred isAnchor] : Finset (V × V × V) :=
  (angleTripleFinset G).filter fun t => isAnchor t.1 ∧ isAnchor t.2.1 ∧ isAnchor t.2.2

/-- Membership characterization for `anchorAngleTripleFinset`. -/
@[simp, grind =]
theorem mem_anchorAngleTripleFinset [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (isAnchor : V → Prop) [DecidablePred isAnchor]
    (i j k : V) :
    (i, j, k) ∈ anchorAngleTripleFinset G isAnchor ↔
      (i, j, k) ∈ angleTripleFinset G ∧ isAnchor i ∧ isAnchor j ∧ isAnchor k := by
  simp [anchorAngleTripleFinset]

/-- Coercion of `anchorAngleTripleFinset` to `Set` equals `anchorAngleTriples`. -/
@[simp, norm_cast]
theorem coe_anchorAngleTripleFinset [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (isAnchor : V → Prop) [DecidablePred isAnchor] :
    (anchorAngleTripleFinset G isAnchor : Set (V × V × V)) = anchorAngleTriples G isAnchor := by
  ext ⟨i, j, k⟩
  simp

/-- Anchor-only triangles form a subset of all graph triangles. -/
theorem anchorAngleTripleFinset_subset [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (isAnchor : V → Prop) [DecidablePred isAnchor] :
    anchorAngleTripleFinset G isAnchor ⊆ angleTripleFinset G :=
  Finset.filter_subset _ _

/-- Pairwise angle residual $w_{ik} \langle e_{ik}, e_{ij} \rangle +
w_{ki} \langle e_{ki}, e_{kj} \rangle$ on `t = (i, j, k)`. -/
noncomputable def anglePairEval (w : ℝ × ℝ) (p : V → EuclideanSpace ℝ (Fin 3)) (t : V × V × V) :
    ℝ :=
  w.1 * ⟪p t.2.2 - p t.1, p t.2.1 - p t.1⟫_ℝ + w.2 * ⟪p t.1 - p t.2.2, p t.2.1 - p t.2.2⟫_ℝ

/-- Definitional unfolding of `anglePairEval`. -/
theorem anglePairEval_def (w : ℝ × ℝ) (p : V → EuclideanSpace ℝ (Fin 3)) (t : V × V × V) :
    anglePairEval w p t =
      w.1 * ⟪p t.2.2 - p t.1, p t.2.1 - p t.1⟫_ℝ + w.2 * ⟪p t.1 - p t.2.2, p t.2.1 - p t.2.2⟫_ℝ :=
  rfl

/-- Direct similarity scales `anglePairEval` by `s ^ 2`. -/
theorem anglePairEval_affine_transform (w : ℝ × ℝ) {p q : V → EuclideanSpace ℝ (Fin 3)}
    (t : V × V × V) {s : ℝ} {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v_t : EuclideanSpace ℝ (Fin 3))
    (hq : ∀ v, q v = s • Q.toEuclideanLin (p v) + v_t) :
    anglePairEval w q t = s ^ 2 * anglePairEval w p t := by
  have hsub : ∀ a b : V, q a - q b = s • Q.toEuclideanLin (p a - p b) := fun a b => by
    rw [hq a, hq b, map_sub, smul_sub]
    abel
  simp only [anglePairEval, hsub, real_inner_smul_left, real_inner_smul_right,
    inner_toEuclideanLin_of_mem_specialOrthogonalGroup hQ]
  ring

/-- 3-D displacement residual $\mu_0 e_{ij} + \mu_1 e_{ik} + \mu_2 e_{ih} + \mu_3 e_{il}$. -/
def dispVecEval (μ : Fin 4 → ℝ) (p : V → EuclideanSpace ℝ (Fin 3)) (t : V × V × V × V × V) :
    EuclideanSpace ℝ (Fin 3) :=
  μ 0 • (p t.2.1 - p t.1) + μ 1 • (p t.2.2.1 - p t.1) +
    μ 2 • (p t.2.2.2.1 - p t.1) + μ 3 • (p t.2.2.2.2 - p t.1)

/-- Definitional unfolding of `dispVecEval`. -/
theorem dispVecEval_def (μ : Fin 4 → ℝ) (p : V → EuclideanSpace ℝ (Fin 3))
    (t : V × V × V × V × V) :
    dispVecEval μ p t =
      μ 0 • (p t.2.1 - p t.1) + μ 1 • (p t.2.2.1 - p t.1) +
        μ 2 • (p t.2.2.2.1 - p t.1) + μ 3 • (p t.2.2.2.2 - p t.1) :=
  rfl

/-- Direct similarity transforms `dispVecEval` by `s • Q`. -/
theorem dispVecEval_affine_transform (μ : Fin 4 → ℝ) {p q : V → EuclideanSpace ℝ (Fin 3)}
    (t : V × V × V × V × V) (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (v_t : EuclideanSpace ℝ (Fin 3)) (hq : ∀ v, q v = s • Q.toEuclideanLin (p v) + v_t) :
    dispVecEval μ q t = s • Q.toEuclideanLin (dispVecEval μ p t) := by
  have hsub : ∀ a : V, q a - q t.1 = s • Q.toEuclideanLin (p a - p t.1) := fun a => by
    rw [hq a, hq t.1, map_sub, smul_sub]
    abel
  simp only [dispVecEval, hsub, map_add, map_smul, smul_add, smul_smul, mul_comm]

section OnFinsets

variable (S_r : Finset (V × V × V)) (S_d : Finset (V × V × V × V × V))
  (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)

/-- Generalized angle function on `S_r`. -/
noncomputable def angleFunOn (p : V → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ ↥S_r :=
  WithLp.toLp 2 fun t => anglePairEval (w t.1) p t.1

/-- Coordinate evaluation of `angleFunOn`. -/
@[simp, grind =]
theorem angleFunOn_apply (p : V → EuclideanSpace ℝ (Fin 3)) (t : ↥S_r) :
    angleFunOn S_r w p t = anglePairEval (w t.1) p t.1 :=
  rfl

/-- Zero characterization for `angleFunOn`. -/
theorem angleFunOn_eq_zero_iff (p : V → EuclideanSpace ℝ (Fin 3)) :
    angleFunOn S_r w p = 0 ↔ ∀ t ∈ S_r, anglePairEval (w t) p t = 0 :=
  ⟨fun h t ht => by simpa [angleFunOn] using congrArg (· ⟨t, ht⟩) h,
   fun h => by ext t; exact h t.1 t.2⟩

/-- Direct similarity scales `angleFunOn` by `s ^ 2`. -/
theorem angleFunOn_affine_transform {p q : V → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v_t : EuclideanSpace ℝ (Fin 3)) (hq : ∀ v, q v = s • Q.toEuclideanLin (p v) + v_t) :
    angleFunOn S_r w q = s ^ 2 • angleFunOn S_r w p := by
  ext t
  simpa using anglePairEval_affine_transform (w t.1) t.1 hQ v_t hq

/-- Generalized displacement function on `S_d`. -/
noncomputable def dispFunOn (p : V → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (↥S_d × Fin 3) :=
  WithLp.toLp 2 fun ta => dispVecEval (μ ta.1.1) p ta.1.1 ta.2

/-- Coordinate evaluation of `dispFunOn`. -/
@[simp, grind =]
theorem dispFunOn_apply (p : V → EuclideanSpace ℝ (Fin 3)) (ta : ↥S_d × Fin 3) :
    dispFunOn S_d μ p ta = dispVecEval (μ ta.1.1) p ta.1.1 ta.2 :=
  rfl

/-- Zero characterization for `dispFunOn`. -/
theorem dispFunOn_eq_zero_iff (p : V → EuclideanSpace ℝ (Fin 3)) :
    dispFunOn S_d μ p = 0 ↔ ∀ t ∈ S_d, dispVecEval (μ t) p t = 0 :=
  ⟨fun h t ht => by ext a; simpa [dispFunOn] using congrArg (· (⟨t, ht⟩, a)) h,
   fun h => by ext ⟨t, a⟩; exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v a) (h t.1 t.2)⟩

/-- Squared Euclidean norm of `dispFunOn`. -/
theorem norm_sq_dispFunOn (p : V → EuclideanSpace ℝ (Fin 3)) :
    ‖dispFunOn S_d μ p‖ ^ 2 = ∑ t : ↥S_d, ‖dispVecEval (μ t.1) p t.1‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, dispFunOn_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← real_inner_self_eq_norm_sq (dispVecEval (μ t.1) p t.1)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

/-- Combined generalized angle-displacement function on `(S_r, S_d)`. -/
noncomputable def angleDispFunOn (p : V → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (↥S_r ⊕ ↥S_d × Fin 3) :=
  WithLp.toLp 2 (Sum.elim
    (fun t => anglePairEval (w t.1) p t.1)
    (fun ta => dispVecEval (μ ta.1.1) p ta.1.1 ta.2))

/-- Left (angle) coordinate evaluation of `angleDispFunOn`. -/
@[simp, grind =]
theorem angleDispFunOn_apply_inl (p : V → EuclideanSpace ℝ (Fin 3))
    (t : ↥S_r) : angleDispFunOn S_r S_d w μ p (Sum.inl t) = anglePairEval (w t.1) p t.1 :=
  rfl

/-- Right (displacement) coordinate evaluation of `angleDispFunOn`. -/
@[simp, grind =]
theorem angleDispFunOn_apply_inr (p : V → EuclideanSpace ℝ (Fin 3))
    (ta : ↥S_d × Fin 3) :
    angleDispFunOn S_r S_d w μ p (Sum.inr ta) = dispVecEval (μ ta.1.1) p ta.1.1 ta.2 :=
  rfl

/-- Zero characterization for `angleDispFunOn`. -/
theorem angleDispFunOn_eq_zero_iff (p : V → EuclideanSpace ℝ (Fin 3)) :
    angleDispFunOn S_r S_d w μ p = 0 ↔ angleFunOn S_r w p = 0 ∧ dispFunOn S_d μ p = 0 :=
  ⟨fun h => ⟨by ext t; simpa using congrArg (· (Sum.inl t)) h,
    by ext ta; simpa using congrArg (· (Sum.inr ta)) h⟩,
   fun ⟨ha, hd⟩ => by
     ext x
     rcases x with t | ta
     · exact congrArg (· t) ha
     · exact congrArg (· ta) hd⟩

/-- Squared Euclidean norm decomposition for `angleDispFunOn`. -/
theorem norm_sq_angleDispFunOn (p : V → EuclideanSpace ℝ (Fin 3)) :
    ‖angleDispFunOn S_r S_d w μ p‖ ^ 2 = ‖angleFunOn S_r w p‖ ^ 2 + ‖dispFunOn S_d μ p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (angleFunOn S_r w p),
    ← real_inner_self_eq_norm_sq (dispFunOn S_d μ p)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_sum_type]
  rfl

/-- Direct similarity with nonzero scale preserves the zero set of `angleDispFunOn`. -/
theorem angleDispFunOn_affine_transform_eq_zero_iff {p q : V → EuclideanSpace ℝ (Fin 3)}
    {s : ℝ} (hs : s ≠ 0) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v_t : EuclideanSpace ℝ (Fin 3))
    (hq : ∀ v, q v = s • Q.toEuclideanLin (p v) + v_t) :
    angleDispFunOn S_r S_d w μ q = 0 ↔ angleDispFunOn S_r S_d w μ p = 0 := by
  rw [angleDispFunOn_eq_zero_iff, angleDispFunOn_eq_zero_iff,
    angleFunOn_affine_transform S_r w hQ v_t hq, dispFunOn_eq_zero_iff, dispFunOn_eq_zero_iff]
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hQinj : Function.Injective Q.toEuclideanLin := fun x y hxy => sub_eq_zero.mp <|
    norm_eq_zero.mp (by rw [← norm_toEuclideanLin_of_mem_specialOrthogonalGroup hQ,
      map_sub, hxy, sub_self, norm_zero])
  refine and_congr ⟨fun h => (smul_eq_zero.mp h).resolve_left hs2, fun h => by simp [h]⟩
    (forall₂_congr fun t _ => ?_)
  rw [dispVecEval_affine_transform (μ t) t s Q v_t hq, smul_eq_zero]
  exact ⟨fun h => h.elim (fun h0 => absurd h0 hs) (fun h0 => hQinj (by simpa using h0)),
    fun h => Or.inr (by simp [h])⟩

/-- Invariance of the zero locus of `angleDispFunOn` under `AreDirectlySimilar`. -/
theorem angleDispFunOn_eq_zero_of_areDirectlySimilar {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hp : angleDispFunOn S_r S_d w μ p = 0) (hpq : AreDirectlySimilar p q) :
    angleDispFunOn S_r S_d w μ q = 0 := by
  obtain ⟨s, Q, t, hs, hQ, hq⟩ := hpq
  exact (angleDispFunOn_affine_transform_eq_zero_iff S_r S_d w μ hs hQ t hq).mpr hp

/-- Constant configurations vanish under `angleDispFunOn`. -/
theorem angleDispFunOn_const (c : EuclideanSpace ℝ (Fin 3)) :
    angleDispFunOn S_r S_d w μ (fun _ => c) = 0 := by
  rw [angleDispFunOn_eq_zero_iff, angleFunOn_eq_zero_iff, dispFunOn_eq_zero_iff]
  exact ⟨fun _ _ => by simp [anglePairEval], fun _ _ => by simp [dispVecEval]⟩

end OnFinsets

section GraphSpecializations

variable [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)

/-- The graph-level angle function $B_{\Upsilon_{\mathcal{G}}}(p)$. -/
noncomputable def angleFun (p : V → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ ↥(angleTripleFinset G) :=
  angleFunOn (angleTripleFinset G) w p

/-- Definitional unfolding of `angleFun`. -/
theorem angleFun_def (p : V → EuclideanSpace ℝ (Fin 3)) :
    angleFun G w p = angleFunOn (angleTripleFinset G) w p :=
  rfl

/-- The graph-level displacement function $L_{\mathcal{X}_{\mathcal{G}}}(p)$. -/
noncomputable def dispFun (p : V → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (↥(dispTupleFinset G) × Fin 3) :=
  dispFunOn (dispTupleFinset G) μ p

/-- Definitional unfolding of `dispFun`. -/
theorem dispFun_def (p : V → EuclideanSpace ℝ (Fin 3)) :
    dispFun G μ p = dispFunOn (dispTupleFinset G) μ p :=
  rfl

/-- The graph-level angle-displacement function $f_{\mathcal{T}_{\mathcal{G}}}(p)$. -/
noncomputable def angleDispFun (p : V → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (↥(angleTripleFinset G) ⊕ ↥(dispTupleFinset G) × Fin 3) :=
  angleDispFunOn (angleTripleFinset G) (dispTupleFinset G) w μ p

/-- Definitional unfolding of `angleDispFun`. -/
theorem angleDispFun_def (p : V → EuclideanSpace ℝ (Fin 3)) :
    angleDispFun G w μ p = angleDispFunOn (angleTripleFinset G) (dispTupleFinset G) w μ p :=
  rfl

/-- Zero characterization for `angleDispFun`. -/
theorem angleDispFun_eq_zero_iff (p : V → EuclideanSpace ℝ (Fin 3)) :
    angleDispFun G w μ p = 0 ↔ angleFun G w p = 0 ∧ dispFun G μ p = 0 :=
  angleDispFunOn_eq_zero_iff (angleTripleFinset G) (dispTupleFinset G) w μ p

/-- Direct similarity preserves the zero locus of `angleDispFun`. -/
theorem angleDispFun_eq_zero_of_areDirectlySimilar {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hp : angleDispFun G w μ p = 0) (hpq : AreDirectlySimilar p q) :
    angleDispFun G w μ q = 0 :=
  angleDispFunOn_eq_zero_of_areDirectlySimilar _ _ w μ hp hpq

omit w μ in
/-- Canonical angle and displacement weights satisfy `angleDispFun G _ _ p = 0`. -/
theorem angleDispFun_canonical_eq_zero (p : V → EuclideanSpace ℝ (Fin 3)) :
    angleDispFun G (fun t => canonicalAnglePairWeights p t.1 t.2.1 t.2.2)
      (fun t => canonicalDispWeights p t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) p = 0 := by
  rw [angleDispFun_eq_zero_iff, angleFun, dispFun, angleFunOn_eq_zero_iff, dispFunOn_eq_zero_iff]
  exact ⟨fun ⟨i, j, k⟩ _ => (isAnglePairConstraint_canonicalAnglePairWeights p i j k).1,
    fun ⟨i, j, k, h, l⟩ _ => (isDispConstraint_canonicalDispWeights p i j k h l).1⟩

omit μ in
/-- Anchor-only angle function restricted to `anchorAngleTripleFinset G isAnchor`. -/
noncomputable def anchorAngleFun (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ ↥(anchorAngleTripleFinset G isAnchor) :=
  angleFunOn (anchorAngleTripleFinset G isAnchor) w p

omit μ in
/-- Definitional unfolding of `anchorAngleFun`. -/
theorem anchorAngleFun_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    anchorAngleFun G w isAnchor p = angleFunOn (anchorAngleTripleFinset G isAnchor) w p :=
  rfl

/-- Anchor-only angle-displacement function. -/
noncomputable def anchorAngleDispFun (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (↥(anchorAngleTripleFinset G isAnchor) ⊕ ↥(dispTupleFinset G) × Fin 3) :=
  angleDispFunOn (anchorAngleTripleFinset G isAnchor) (dispTupleFinset G) w μ p

/-- Definitional unfolding of `anchorAngleDispFun`. -/
theorem anchorAngleDispFun_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    anchorAngleDispFun G w μ isAnchor p =
      angleDispFunOn (anchorAngleTripleFinset G isAnchor) (dispTupleFinset G) w μ p :=
  rfl

/-- Direct similarity preserves the zero locus of `anchorAngleDispFun`. -/
theorem anchorAngleDispFun_eq_zero_of_areDirectlySimilar (isAnchor : V → Prop)
    [DecidablePred isAnchor] {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hp : anchorAngleDispFun G w μ isAnchor p = 0) (hpq : AreDirectlySimilar p q) :
    anchorAngleDispFun G w μ isAnchor q = 0 :=
  angleDispFunOn_eq_zero_of_areDirectlySimilar _ _ w μ hp hpq

end GraphSpecializations
end AngleDispFunctions

/-! ### Fréchet Derivatives and Smoothness of `angleDispFunOn` -/

section Derivatives

variable {V : Type*}

/-- Directional derivative of `anglePairEval w · t` at `p` in direction `dq`. -/
noncomputable def anglePairDeriv (w : ℝ × ℝ) (p dq : V → EuclideanSpace ℝ (Fin 3))
    (t : V × V × V) : ℝ :=
  let (i, j, k) := t
  ⟪(2 * w.1) • p i + (w.2 - w.1) • p j - (w.1 + w.2) • p k, dq i⟫_ℝ +
    ⟪(w.2 - w.1) • p i + (w.1 - w.2) • p k, dq j⟫_ℝ +
    ⟪-(w.1 + w.2) • p i + (w.1 - w.2) • p j + (2 * w.2) • p k, dq k⟫_ℝ

/-- Definitional unfolding of `anglePairDeriv`. -/
theorem anglePairDeriv_def (w : ℝ × ℝ) (p dq : V → EuclideanSpace ℝ (Fin 3))
    (t : V × V × V) :
    anglePairDeriv w p dq t =
      let (i, j, k) := t
      ⟪(2 * w.1) • p i + (w.2 - w.1) • p j - (w.1 + w.2) • p k, dq i⟫_ℝ +
        ⟪(w.2 - w.1) • p i + (w.1 - w.2) • p k, dq j⟫_ℝ +
        ⟪-(w.1 + w.2) • p i + (w.1 - w.2) • p j + (2 * w.2) • p k, dq k⟫_ℝ :=
  rfl

/-- Equivalence between `anglePairDeriv` and the Leibniz rule expansion of `anglePairEval`. -/
theorem anglePairDeriv_eq_inner_diff (w : ℝ × ℝ) (p dq : V → EuclideanSpace ℝ (Fin 3))
    (t : V × V × V) :
    anglePairDeriv w p dq t =
      w.1 * (⟪dq t.2.2 - dq t.1, p t.2.1 - p t.1⟫_ℝ + ⟪p t.2.2 - p t.1, dq t.2.1 - dq t.1⟫_ℝ) +
        w.2 * (⟪dq t.1 - dq t.2.2, p t.2.1 - p t.2.2⟫_ℝ +
          ⟪p t.1 - p t.2.2, dq t.2.1 - dq t.2.2⟫_ℝ) := by
  rcases t with ⟨i, j, k⟩
  simp only [anglePairDeriv, inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left]
  rw [real_inner_comm (dq k) (p j), real_inner_comm (dq k) (p i), real_inner_comm (dq i) (p j),
    real_inner_comm (dq i) (p i), real_inner_comm (dq i) (p k), real_inner_comm (dq k) (p k)]
  ring

/-- Evaluation of `anglePairDeriv w p p t` equals `2 * anglePairEval w p t`. -/
theorem anglePairDeriv_self (w : ℝ × ℝ) (p : V → EuclideanSpace ℝ (Fin 3)) (t : V × V × V) :
    anglePairDeriv w p p t = 2 * anglePairEval w p t := by
  rw [anglePairDeriv_eq_inner_diff, anglePairEval]
  ring

/-- Helper showing $Q Q^T = I_3$ for $Q \in \mathrm{SO}(3)$. -/
theorem mul_transpose_self_of_mem_SO {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Q * Qᵀ = 1 := by
  have hQt := transpose_mem_specialOrthogonalGroup hQ
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hQt
  simpa using hQt.1

/-- Direct similarity transforms `anglePairDeriv` by `s` times rotation pullback `Qᵀ`. -/
theorem anglePairDeriv_affine_transform (w : ℝ × ℝ) {p q : V → EuclideanSpace ℝ (Fin 3)}
    (dq : V → EuclideanSpace ℝ (Fin 3)) (t : V × V × V) (s : ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v_t : EuclideanSpace ℝ (Fin 3)) (hq : ∀ v, q v = s • Q.toEuclideanLin (p v) + v_t) :
    anglePairDeriv w q dq t = s * anglePairDeriv w p (fun v => Qᵀ.toEuclideanLin (dq v)) t := by
  have hsub : ∀ a b : V, q a - q b = s • Q.toEuclideanLin (p a - p b) := fun a b => by
    rw [hq a, hq b, map_sub, smul_sub]
    abel
  have hlin : ∀ a b : V, Q.toEuclideanLin (Qᵀ.toEuclideanLin (dq a - dq b)) = dq a - dq b :=
      fun a b => (LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 Q Qᵀ) (dq a - dq b)).symm.trans
        (by rw [mul_transpose_self_of_mem_SO hQ, Matrix.toLpLin_one, LinearMap.id_apply])
  have hinner : ∀ a b c d : V, ⟪dq a - dq b, q c - q d⟫_ℝ =
      s * ⟪Qᵀ.toEuclideanLin (dq a) - Qᵀ.toEuclideanLin (dq b), p c - p d⟫_ℝ := fun a b c d => by
    rw [hsub c d, ← hlin a b, ← map_sub, real_inner_smul_right,
      inner_toEuclideanLin_of_mem_specialOrthogonalGroup hQ]
  have hinner' : ∀ a b c d : V, ⟪q a - q b, dq c - dq d⟫_ℝ =
      s * ⟪p a - p b, Qᵀ.toEuclideanLin (dq c) - Qᵀ.toEuclideanLin (dq d)⟫_ℝ := fun a b c d => by
    rw [real_inner_comm, hinner c d a b, real_inner_comm]
  rw [anglePairDeriv_eq_inner_diff, anglePairDeriv_eq_inner_diff]
  simp only [hinner, hinner']
  ring

/-- Continuous linear map computing `anglePairDeriv w p · t`. -/
noncomputable def anglePairDerivCLM (w : ℝ × ℝ) (p : V → EuclideanSpace ℝ (Fin 3))
    (t : V × V × V) : (V → EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => EuclideanSpace ℝ (Fin 3))
  ((innerSL ℝ ((2 * w.1) • p t.1 + (w.2 - w.1) • p t.2.1 - (w.1 + w.2) • p t.2.2)).comp
    (proj t.1)) + ((innerSL ℝ ((w.2 - w.1) • p t.1 + (w.1 - w.2) • p t.2.2)).comp (proj t.2.1)) +
    ((innerSL ℝ (-(w.1 + w.2) • p t.1 + (w.1 - w.2) • p t.2.1 + (2 * w.2) • p t.2.2)).comp
      (proj t.2.2))

/-- Continuous linear map computing `dispVecEval μ · t`. -/
noncomputable def dispVecEvalCLM (μ : Fin 4 → ℝ) (t : V × V × V × V × V) :
    (V → EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => EuclideanSpace ℝ (Fin 3))
  μ 0 • (proj t.2.1 - proj t.1) + μ 1 • (proj t.2.2.1 - proj t.1) +
    μ 2 • (proj t.2.2.2.1 - proj t.1) + μ 3 • (proj t.2.2.2.2 - proj t.1)

/-- Coordinate projection on `EuclideanSpace ℝ (Fin 3)` as a continuous linear map. -/
noncomputable def fin3CoordCLM (a : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap


section OnFinsetsDeriv

variable (S_r : Finset (V × V × V)) (S_d : Finset (V × V × V × V × V))
  (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)

/-- Continuous linear map giving the Fréchet derivative of `angleDispFunOn S_r S_d w μ` at `p`. -/
noncomputable def angleDispDerivCLM (p : V → EuclideanSpace ℝ (Fin 3)) :
    (V → EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (↥S_r ⊕ ↥S_d × Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : ↥S_r ⊕ ↥S_d × Fin 3 => ℝ)).symm.toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi <| Sum.elim (fun t : ↥S_r => anglePairDerivCLM (w t.1) p t.1)
      (fun ta : ↥S_d × Fin 3 => (fin3CoordCLM ta.2).comp (dispVecEvalCLM (μ ta.1.1) ta.1.1))

/-- Left (angle) coordinate evaluation of `angleDispDerivCLM`. -/
@[simp, grind =]
theorem angleDispDerivCLM_apply_inl (p dq : V → EuclideanSpace ℝ (Fin 3))
    (t : ↥S_r) :
    angleDispDerivCLM S_r S_d w μ p dq (Sum.inl t) = anglePairDeriv (w t.1) p dq t.1 :=
  rfl

/-- Right (displacement) coordinate evaluation of `angleDispDerivCLM`. -/
@[simp, grind =]
theorem angleDispDerivCLM_apply_inr (p dq : V → EuclideanSpace ℝ (Fin 3))
    (ta : ↥S_d × Fin 3) :
    angleDispDerivCLM S_r S_d w μ p dq (Sum.inr ta) = dispVecEval (μ ta.1.1) dq ta.1.1 ta.2 :=
  rfl

private lemma hasFDerivAt_anglePairEval [Finite V] (w0 : ℝ × ℝ) (t : V × V × V)
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q => anglePairEval w0 q t) (anglePairDerivCLM w0 p t) p := by
  have : Fintype V := Fintype.ofFinite V
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => EuclideanSpace ℝ (Fin 3))
  have hs : ∀ a b : V, HasFDerivAt (fun q : V → EuclideanSpace ℝ (Fin 3) => q a - q b)
      (pr a - pr b) p := fun a b => (pr a).hasFDerivAt.sub (pr b).hasFDerivAt
  refine (((((hs t.2.2 t.1).inner ℝ (hs t.2.1 t.1)).const_smul w0.1).add
    (((hs t.1 t.2.2).inner ℝ (hs t.2.1 t.2.2)).const_smul w0.2))).congr_fderiv ?_
  ext dq
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, ContinuousLinearMap.prod_apply,
    sub_apply, ContinuousLinearMap.proj_apply, Function.comp_apply, fderivInnerCLM_apply,
    smul_eq_mul, pr]
  change _ = anglePairDeriv w0 p dq t
  rw [anglePairDeriv_eq_inner_diff]
  simp only [real_inner_comm]
  ring

private lemma contDiff_anglePairEval [Fintype V] (w0 : ℝ × ℝ) (t : V × V × V) :
    ContDiff ℝ ⊤ (fun q : V → EuclideanSpace ℝ (Fin 3) => anglePairEval w0 q t) :=
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => EuclideanSpace ℝ (Fin 3))
  have hs : ∀ a b : V, ContDiff ℝ ⊤ (fun q : V → EuclideanSpace ℝ (Fin 3) => q a - q b) :=
    fun a b => (pr a).contDiff.sub (pr b).contDiff
  (contDiff_const.mul ((hs t.2.2 t.1).inner ℝ (hs t.2.1 t.1))).add
    (contDiff_const.mul ((hs t.1 t.2.2).inner ℝ (hs t.2.1 t.2.2)))

/-- Fréchet differentiability of `angleDispFunOn S_r S_d w μ`. -/
theorem hasFDerivAt_angleDispFunOn [Finite V] (p : V → EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (angleDispFunOn S_r S_d w μ) (angleDispDerivCLM S_r S_d w μ p) p := by
  have : Fintype V := Fintype.ofFinite V
  refine ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : ↥S_r ⊕ ↥S_d × Fin 3 => ℝ)).symm.toContinuousLinearMap).hasFDerivAt.comp p
      (hasFDerivAt_pi.mpr ?_)
  rintro (t | ⟨t, a⟩)
  · exact hasFDerivAt_anglePairEval (w t.1) t.1 p
  · exact ((fin3CoordCLM a).comp (dispVecEvalCLM (μ t.1) t.1)).hasFDerivAt

/-- Smoothness (`ContDiff ℝ ⊤`) of `angleDispFunOn S_r S_d w μ`. -/
theorem contDiff_angleDispFunOn [Fintype V] : ContDiff ℝ ⊤ (angleDispFunOn S_r S_d w μ) := by
  refine ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : ↥S_r ⊕ ↥S_d × Fin 3 => ℝ)).symm.toContinuousLinearMap).contDiff.comp (contDiff_pi' ?_)
  rintro (t | ⟨t, a⟩)
  · exact contDiff_anglePairEval (w t.1) t.1
  · exact ((fin3CoordCLM a).comp (dispVecEvalCLM (μ t.1) t.1)).contDiff

end OnFinsetsDeriv
end Derivatives

end Papers.arxiv_2312_11888
