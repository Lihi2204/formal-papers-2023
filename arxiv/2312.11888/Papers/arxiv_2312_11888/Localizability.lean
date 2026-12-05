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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2312_11888.RigidityProperties

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Network Localizability via Angle-Displacement Rigidity

This module formalizes Problem 1 (3-D network localization), the anchor/free vertex partition,
the angle-displacement information matrix $D = R(p)^T R(p)$ and its block decomposition
$(D_{aa}, D_{af}, D_{fa}, D_{ff})$, Lemma 4, Theorem 4 (algebraic localizability condition),
Remark 6 (`PosDef`), and Theorem 5 (rigidity localizability condition) in Lean with standard
axioms.

## Main declarations

- **Anchor/free partition & Problem 1**: `AnchorIdx`, `FreeIdx`, `anchorPart`, `freePart`,
  `combineParts`, `anchorVec`, `freeVec`, `freeVecExtend`, `IsThreeDimLocNetworkAssump`,
  `exists_dispTuple_of_isThreeDimLocNetworkAssump`, `IsProblem1Sol`, `IsLocalizable`.
- **Information matrix and blocks**: `infoMatrix`, `infoAA`, `infoAF`, `infoFA`, `infoFF`,
  `dispMatrix`, `infoFF_eq_dispInfoFF`, `infoFA_eq_dispInfoFA`, `infoAF_eq_dispInfoAF`,
  `infoMatrix_posSemidef`, `infoFF_posSemidef`, `infoMatrix_eq_of_eqOn_anchors`.
- **Cost & main theorems**: `locCost`, `locCostFree`, `locCost_eq_locCostFree`,
  `locCostFree_eq_diff`, `minimizer_locCostFree_eq` (Lemma 4), `isLocalizable_iff_isUnit_infoFF`
  (Theorem 4), `freeVec_eq_neg_inv_mulVec_of_isUnit_infoFF`, `infoFF_posDef_of_isUnit`,
  `ker_infoMatrix_eq_ker_anchorRigidityMap`, `isLocalizable_iff_forall_anchor_ne_zero` (Theorem 5).

## Source correspondence

Formalized from `bare_jrnl.tex` (`arXiv:2312.11888v1`):
- Section IV (opening): anchor/free sets, Assumption 2.
- Section IV.A: Problem 1 (Eq. (18)), Definition 8 (localizable), cost Eqs. (19)–(23),
  $D$ partition (Eq. (24)), Remark 7, Lemma 4 (Eqs. (25)–(26)), Theorem 4, Remark 9, Theorem 5.

## Formalization notes

Assumption 2's non-collocation and degree bounds imply existence of displacement constraints and
are proved as explicit lemmas; once `(w, μ)` satisfies `anchorAngleDispFun = 0`, Lemma 4 and
Theorems 4–5 hold without extra unused hypotheses.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2312_11888

/-! ### Anchor/Free Partition and Network Localization Problem -/

section AnchorFreePartition

variable {V : Type*}

/-- Flattened coordinate index for anchor nodes $\{v \in V \mid \mathrm{isAnchor}\ v\} \times
\mathrm{Fin}\ 3$. -/
abbrev AnchorIdx (V : Type*) (isAnchor : V → Prop) :=
  { v : V // isAnchor v } × Fin 3

/-- Flattened coordinate index for free nodes $\{v \in V \mid \neg\,\mathrm{isAnchor}\ v\} \times
\mathrm{Fin}\ 3$. -/
abbrev FreeIdx (V : Type*) (isAnchor : V → Prop) :=
  { v : V // ¬ isAnchor v } × Fin 3

/-- Restriction of a 3-D configuration `p` to anchor nodes. -/
def anchorPart (isAnchor : V → Prop) (p : V → EuclideanSpace ℝ (Fin 3)) :
    { v : V // isAnchor v } → EuclideanSpace ℝ (Fin 3) :=
  fun v => p v.1

/-- Evaluation of `anchorPart`. -/
@[simp, grind =]
theorem anchorPart_apply (isAnchor : V → Prop) (p : V → EuclideanSpace ℝ (Fin 3))
    (v : { v : V // isAnchor v }) : anchorPart isAnchor p v = p v.1 :=
  rfl

/-- Restriction of a 3-D configuration `p` to free nodes. -/
def freePart (isAnchor : V → Prop) (p : V → EuclideanSpace ℝ (Fin 3)) :
    { v : V // ¬ isAnchor v } → EuclideanSpace ℝ (Fin 3) :=
  fun v => p v.1

/-- Evaluation of `freePart`. -/
@[simp, grind =]
theorem freePart_apply (isAnchor : V → Prop) (p : V → EuclideanSpace ℝ (Fin 3))
    (v : { v : V // ¬ isAnchor v }) : freePart isAnchor p v = p v.1 :=
  rfl

/-- Reconstructs a full 3-D configuration from anchor and free parts. -/
def combineParts (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p_a : { v : V // isAnchor v } → EuclideanSpace ℝ (Fin 3))
    (p_f : { v : V // ¬ isAnchor v } → EuclideanSpace ℝ (Fin 3)) :
    V → EuclideanSpace ℝ (Fin 3) :=
  fun v => if hv : isAnchor v then p_a ⟨v, hv⟩ else p_f ⟨v, hv⟩

/-- Evaluation of `combineParts` at an anchor node. -/
@[simp, grind =]
theorem combineParts_of_isAnchor (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p_a : { v : V // isAnchor v } → EuclideanSpace ℝ (Fin 3))
    (p_f : { v : V // ¬ isAnchor v } → EuclideanSpace ℝ (Fin 3))
    {v : V} (hv : isAnchor v) : combineParts isAnchor p_a p_f v = p_a ⟨v, hv⟩ := by
  simp [combineParts, hv]

/-- Evaluation of `combineParts` at a free node. -/
@[simp, grind =]
theorem combineParts_of_not_isAnchor (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p_a : { v : V // isAnchor v } → EuclideanSpace ℝ (Fin 3))
    (p_f : { v : V // ¬ isAnchor v } → EuclideanSpace ℝ (Fin 3))
    {v : V} (hv : ¬ isAnchor v) : combineParts isAnchor p_a p_f v = p_f ⟨v, hv⟩ := by
  simp [combineParts, hv]

/-- Recombining `anchorPart` and `freePart` recovers the original configuration. -/
@[simp]
theorem combineParts_anchorPart_freePart (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    combineParts isAnchor (anchorPart isAnchor p) (freePart isAnchor p) = p := by
  ext v a
  by_cases hv : isAnchor v <;> simp [hv]

/-- Flattened coordinate vector $p_a \in \mathbb{R}^{3 n_a}$ of anchor node positions. -/
def anchorVec (isAnchor : V → Prop) (p : V → EuclideanSpace ℝ (Fin 3)) :
    AnchorIdx V isAnchor → ℝ :=
  configToVec (anchorPart isAnchor p)

/-- Evaluation of `anchorVec`. -/
@[simp, grind =]
theorem anchorVec_apply (isAnchor : V → Prop) (p : V → EuclideanSpace ℝ (Fin 3))
    (va : AnchorIdx V isAnchor) : anchorVec isAnchor p va = p va.1.1 va.2 :=
  rfl

/-- Flattened coordinate vector $p_f \in \mathbb{R}^{3 n_f}$ of free node positions. -/
def freeVec (isAnchor : V → Prop) (p : V → EuclideanSpace ℝ (Fin 3)) :
    FreeIdx V isAnchor → ℝ :=
  configToVec (freePart isAnchor p)

/-- Evaluation of `freeVec`. -/
@[simp, grind =]
theorem freeVec_apply (isAnchor : V → Prop) (p : V → EuclideanSpace ℝ (Fin 3))
    (vf : FreeIdx V isAnchor) : freeVec isAnchor p vf = p vf.1.1 vf.2 :=
  rfl

/-- Lifts a flattened free-node coordinate vector `x : FreeIdx V isAnchor → ℝ` to a full
configuration vanishing on all anchor nodes. -/
def freeVecExtend (isAnchor : V → Prop) [DecidablePred isAnchor] (x : FreeIdx V isAnchor → ℝ) :
    V → EuclideanSpace ℝ (Fin 3) :=
  fun v => if hv : isAnchor v then 0 else WithLp.toLp 2 fun a => x (⟨v, hv⟩, a)

/-- `freeVecExtend` vanishes at every anchor node. -/
@[simp, grind =]
theorem freeVecExtend_of_isAnchor (isAnchor : V → Prop) [DecidablePred isAnchor]
    (x : FreeIdx V isAnchor → ℝ) {v : V} (hv : isAnchor v) :
    freeVecExtend isAnchor x v = 0 := by
  simp [freeVecExtend, hv]

/-- `freeVecExtend` agrees with `x` on every free node coordinate. -/
@[simp, grind =]
theorem freeVecExtend_of_not_isAnchor (isAnchor : V → Prop) [DecidablePred isAnchor]
    (x : FreeIdx V isAnchor → ℝ) {v : V} (hv : ¬ isAnchor v) (a : Fin 3) :
    freeVecExtend isAnchor x v a = x (⟨v, hv⟩, a) := by
  simp [freeVecExtend, hv]

/-- `freeVec` of `freeVecExtend` recovers `x`. -/
@[simp, grind =]
theorem freeVec_freeVecExtend (isAnchor : V → Prop) [DecidablePred isAnchor]
    (x : FreeIdx V isAnchor → ℝ) : freeVec isAnchor (freeVecExtend isAnchor x) = x := by
  ext ⟨⟨v, hv⟩, a⟩
  change freeVecExtend isAnchor x v a = x (⟨v, hv⟩, a)
  exact freeVecExtend_of_not_isAnchor isAnchor x hv a

/-- If `q` agrees with `p` on anchors, then
`q - p = freeVecExtend isAnchor (freeVec q - freeVec p)`. -/
theorem sub_eq_freeVecExtend_of_eqOn_anchors (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p q : V → EuclideanSpace ℝ (Fin 3)} (hanchor : ∀ v, isAnchor v → q v = p v) :
    q - p = freeVecExtend isAnchor (freeVec isAnchor q - freeVec isAnchor p) := by
  ext v a
  by_cases hv : isAnchor v
  · simp [hanchor v hv, freeVecExtend_of_isAnchor _ _ hv]
  · rw [freeVecExtend_of_not_isAnchor isAnchor _ hv a]
    rfl

/-- Linear combination of `anchorVec` and `freeVec` over `V × Fin 3` splits into anchor and free
sums. -/
theorem sum_prod_anchor_free [Fintype V] (isAnchor : V → Prop) [DecidablePred isAnchor]
    (f : V × Fin 3 → ℝ) :
    ∑ va : V × Fin 3, f va =
      (∑ va : AnchorIdx V isAnchor, f (va.1.1, va.2)) +
        (∑ vf : FreeIdx V isAnchor, f (vf.1.1, vf.2)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← (Equiv.sumCompl isAnchor).sum_comp (fun v => ∑ a : Fin 3, f (v, a)),
    Fintype.sum_sum_type]
  rfl

end AnchorFreePartition

section LocalizationAssumptions

variable {V : Type*}

/-- Assumption 2 (`\label{ass3}`): distinct nodes are non-collocated, each anchor node has at
least two anchor neighbors, and each free node has degree at least 4 in `G`. -/
def IsThreeDimLocNetworkAssump [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (isAnchor : V → Prop) [DecidablePred isAnchor] (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Function.Injective p ∧
    (∀ i, isAnchor i → 2 ≤ ((G.neighborFinset i).filter isAnchor).card) ∧
    (∀ i, ¬ isAnchor i → 4 ≤ G.degree i)

/-- Characterization of `IsThreeDimLocNetworkAssump`. -/
@[simp, grind =]
theorem isThreeDimLocNetworkAssump_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (isAnchor : V → Prop) [DecidablePred isAnchor] (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsThreeDimLocNetworkAssump G isAnchor p ↔
      Function.Injective p ∧
        (∀ i, isAnchor i → 2 ≤ ((G.neighborFinset i).filter isAnchor).card) ∧
        (∀ i, ¬ isAnchor i → 4 ≤ G.degree i) :=
  Iff.rfl

/-- Under `IsThreeDimLocNetworkAssump`, every free node belongs to a tuple in `dispTuples G`
admitting a nontrivial 3-D displacement constraint. -/
theorem exists_dispTuple_of_isThreeDimLocNetworkAssump [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (hassump : IsThreeDimLocNetworkAssump G isAnchor p)
    {i : V} (hi : ¬ isAnchor i) :
    ∃ j k h l : V, (i, j, k, h, l) ∈ dispTuples G ∧
      ∃ μ : Fin 4 → ℝ, IsDispConstraint p i j k h l μ := by
  obtain ⟨j, k, h, l, hmem⟩ := exists_mem_dispTuples_of_four_le_degree G i (hassump.2.2 i hi)
  obtain ⟨μ, hμ⟩ := exists_isDispConstraint p i j k h l
  exact ⟨j, k, h, l, hmem, μ, hμ⟩

end LocalizationAssumptions

section LocalizabilityDefs

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (μ : V × V × V × V × V → Fin 4 → ℝ)

/-- Solution predicate for Problem 1 (`\eqref{pro}`): `pHat` satisfies all displacement
constraints in `dispTupleFinset G` and matches `p` on all anchor nodes. -/
def IsProblem1Sol (isAnchor : V → Prop) (p pHat : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  dispFun G μ pHat = 0 ∧ ∀ v, isAnchor v → pHat v = p v

/-- Definitional unfolding of `IsProblem1Sol`. -/
theorem isProblem1Sol_def (isAnchor : V → Prop) (p pHat : V → EuclideanSpace ℝ (Fin 3)) :
    IsProblem1Sol G μ isAnchor p pHat ↔ dispFun G μ pHat = 0 ∧ ∀ v, isAnchor v → pHat v = p v :=
  Iff.rfl

/-- Characterization of `IsProblem1Sol`. -/
@[simp, grind =]
theorem isProblem1Sol_iff (isAnchor : V → Prop) (p pHat : V → EuclideanSpace ℝ (Fin 3)) :
    IsProblem1Sol G μ isAnchor p pHat ↔ dispFun G μ pHat = 0 ∧ ∀ v, isAnchor v → pHat v = p v :=
  Iff.rfl

/-- Localizability: the solution `p` to Problem 1 is unique. -/
def IsLocalizable (isAnchor : V → Prop) (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃! pHat : V → EuclideanSpace ℝ (Fin 3), IsProblem1Sol G μ isAnchor p pHat

/-- Definitional unfolding of `IsLocalizable`. -/
theorem isLocalizable_def (isAnchor : V → Prop) (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsLocalizable G μ isAnchor p ↔
      ∃! pHat : V → EuclideanSpace ℝ (Fin 3), IsProblem1Sol G μ isAnchor p pHat :=
  Iff.rfl

/-- Characterization of `IsLocalizable`. -/
@[simp, grind =]
theorem isLocalizable_iff (isAnchor : V → Prop) (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsLocalizable G μ isAnchor p ↔
      ∃! pHat : V → EuclideanSpace ℝ (Fin 3), IsProblem1Sol G μ isAnchor p pHat :=
  Iff.rfl

/-- Under `dispFun G μ p = 0`, `(G, p)` is localizable if and only if every configuration `pHat`
satisfying `dispFun G μ pHat = 0` and agreeing with `p` on anchors equals `p`. -/
theorem isLocalizable_iff_eq_of_sol {isAnchor : V → Prop} {p : V → EuclideanSpace ℝ (Fin 3)}
    (hp : dispFun G μ p = 0) :
    IsLocalizable G μ isAnchor p ↔
      ∀ pHat : V → EuclideanSpace ℝ (Fin 3), IsProblem1Sol G μ isAnchor p pHat → pHat = p := by
  refine ⟨fun ⟨p₀, hp₀, huniq⟩ pHat hpHat =>
      (huniq pHat hpHat).trans (huniq p ⟨hp, fun _ _ => rfl⟩).symm,
    fun h => ⟨p, ⟨hp, fun _ _ => rfl⟩, h⟩⟩

end LocalizabilityDefs

/-! ### Angle-Displacement Information Matrix $D = R(p)^T R(p)$ and Block Structure -/

section InformationMatrix

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)

/-- Angle-displacement information matrix $D = R(p)^T R(p)$ built from the anchor-only rigidity
matrix `anchorRigidityMatrix G w μ isAnchor p`. -/
noncomputable def infoMatrix (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) : Matrix (V × Fin 3) (V × Fin 3) ℝ :=
  let R := anchorRigidityMatrix G w μ isAnchor p
  Rᵀ * R

/-- Definitional unfolding of `infoMatrix`. -/
theorem infoMatrix_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    infoMatrix G w μ isAnchor p =
      (anchorRigidityMatrix G w μ isAnchor p)ᵀ * anchorRigidityMatrix G w μ isAnchor p :=
  rfl

/-- Anchor-anchor block $D_{aa}$ of the information matrix. -/
noncomputable def infoAA (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    Matrix (AnchorIdx V isAnchor) (AnchorIdx V isAnchor) ℝ :=
  (infoMatrix G w μ isAnchor p).submatrix (fun va => (va.1.1, va.2)) (fun va => (va.1.1, va.2))

/-- Definitional unfolding of `infoAA`. -/
theorem infoAA_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    infoAA G w μ isAnchor p =
      (infoMatrix G w μ isAnchor p).submatrix
        (fun va => (va.1.1, va.2)) (fun va => (va.1.1, va.2)) :=
  rfl

/-- Anchor-free block $D_{af}$ of the information matrix. -/
noncomputable def infoAF (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    Matrix (AnchorIdx V isAnchor) (FreeIdx V isAnchor) ℝ :=
  (infoMatrix G w μ isAnchor p).submatrix (fun va => (va.1.1, va.2)) (fun vf => (vf.1.1, vf.2))

/-- Definitional unfolding of `infoAF`. -/
theorem infoAF_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    infoAF G w μ isAnchor p =
      (infoMatrix G w μ isAnchor p).submatrix
        (fun va => (va.1.1, va.2)) (fun vf => (vf.1.1, vf.2)) :=
  rfl

/-- Free-anchor block $D_{fa}$ of the information matrix. -/
noncomputable def infoFA (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    Matrix (FreeIdx V isAnchor) (AnchorIdx V isAnchor) ℝ :=
  (infoMatrix G w μ isAnchor p).submatrix (fun vf => (vf.1.1, vf.2)) (fun va => (va.1.1, va.2))

/-- Definitional unfolding of `infoFA`. -/
theorem infoFA_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    infoFA G w μ isAnchor p =
      (infoMatrix G w μ isAnchor p).submatrix
        (fun vf => (vf.1.1, vf.2)) (fun va => (va.1.1, va.2)) :=
  rfl

/-- Free-free block $D_{ff}$ of the information matrix. -/
noncomputable def infoFF (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    Matrix (FreeIdx V isAnchor) (FreeIdx V isAnchor) ℝ :=
  (infoMatrix G w μ isAnchor p).submatrix (fun vf => (vf.1.1, vf.2)) (fun vf => (vf.1.1, vf.2))

/-- Definitional unfolding of `infoFF`. -/
theorem infoFF_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    infoFF G w μ isAnchor p =
      (infoMatrix G w μ isAnchor p).submatrix
        (fun vf => (vf.1.1, vf.2)) (fun vf => (vf.1.1, vf.2)) :=
  rfl

/-- The information matrix $D$ is symmetric (Hermitian over $\mathbb{R}$). -/
theorem infoMatrix_isHermitian (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) : (infoMatrix G w μ isAnchor p).IsHermitian := by
  ext i j
  simp only [infoMatrix_def, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.transpose_apply,
    star_trivial, mul_comm]

/-- The information matrix $D = R(p)^T R(p)$ is positive semidefinite. -/
theorem infoMatrix_posSemidef (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) : (infoMatrix G w μ isAnchor p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (infoMatrix_isHermitian G w μ isAnchor p) fun x => ?_
  let R := anchorRigidityMatrix G w μ isAnchor p
  have h1 : star x ⬝ᵥ infoMatrix G w μ isAnchor p *ᵥ x = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
    rw [infoMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rfl
  rw [h1]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The free-free block $D_{ff}$ is symmetric (Hermitian over $\mathbb{R}$). -/
theorem infoFF_isHermitian (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) : (infoFF G w μ isAnchor p).IsHermitian :=
  ((infoMatrix_posSemidef G w μ isAnchor p).submatrix _).isHermitian

/-- The free-free block $D_{ff}$ is positive semidefinite (Remark `\ref{rr2}`). -/
theorem infoFF_posSemidef (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) : (infoFF G w μ isAnchor p).PosSemidef :=
  (infoMatrix_posSemidef G w μ isAnchor p).submatrix _

/-- The anchor-anchor block $D_{aa}$ is positive semidefinite. -/
theorem infoAA_posSemidef (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) : (infoAA G w μ isAnchor p).PosSemidef :=
  (infoMatrix_posSemidef G w μ isAnchor p).submatrix _

/-- $D_{fa} = D_{af}^T$. -/
theorem infoFA_eq_infoAF_transpose (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) : infoFA G w μ isAnchor p = (infoAF G w μ isAnchor p)ᵀ := by
  ext vf va
  have h := congrFun (congrFun (infoMatrix_isHermitian G w μ isAnchor p).eq (va.1.1, va.2))
    (vf.1.1, vf.2)
  simpa [infoFA_def, infoAF_def] using h

/-- $D$ depends only on anchor node positions $p_a$. -/
theorem infoMatrix_eq_of_eqOn_anchors (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p p' : V → EuclideanSpace ℝ (Fin 3)} (hanchor : ∀ v, isAnchor v → p' v = p v) :
    infoMatrix G w μ isAnchor p' = infoMatrix G w μ isAnchor p := by
  rw [infoMatrix_def, infoMatrix_def,
    anchorRigidityMatrix_eq_of_eqOn_anchors G w μ isAnchor hanchor]

/-- Displacement-only matrix $R_d$ whose rows encode the constraints in `dispTupleFinset G`. -/
def dispMatrix : Matrix (↥(dispTupleFinset G) × Fin 3) (V × Fin 3) ℝ :=
  Matrix.of fun ⟨t, b⟩ va =>
    let (i, j, k, h, l) := t.1
    let μt := μ t.1
    if b = va.2 then (if va.1 = i then -(μt 0 + μt 1 + μt 2 + μt 3) else 0) +
      (if va.1 = j then μt 0 else 0) + (if va.1 = k then μt 1 else 0) +
      (if va.1 = h then μt 2 else 0) + (if va.1 = l then μt 3 else 0) else 0

/-- Definitional unfolding of `dispMatrix`. -/
theorem dispMatrix_def :
    dispMatrix G μ = Matrix.of fun ⟨t, b⟩ va =>
      let (i, j, k, h, l) := t.1
      let μt := μ t.1
      if b = va.2 then (if va.1 = i then -(μt 0 + μt 1 + μt 2 + μt 3) else 0) +
        (if va.1 = j then μt 0 else 0) + (if va.1 = k then μt 1 else 0) +
        (if va.1 = h then μt 2 else 0) + (if va.1 = l then μt 3 else 0) else 0 :=
  rfl

/-- Evaluation of `dispMatrix` equals the `inr` rows of `anchorRigidityMatrix`. -/
theorem anchorRigidityMatrix_inr_eq_dispMatrix (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (row : ↥(dispTupleFinset G) × Fin 3) (va : V × Fin 3) :
    anchorRigidityMatrix G w μ isAnchor p (Sum.inr row) va = dispMatrix G μ row va :=
  rfl

/-- Anchor-triangle rows of `anchorRigidityMatrix` vanish at free-node columns. -/
theorem anchorRigidityMatrix_inl_eq_zero_of_not_isAnchor (isAnchor : V → Prop)
    [DecidablePred isAnchor] (p : V → EuclideanSpace ℝ (Fin 3))
    (t : ↥(anchorAngleTripleFinset G isAnchor)) {v : V} (hv : ¬ isAnchor v) (a : Fin 3) :
    anchorRigidityMatrix G w μ isAnchor p (Sum.inl t) (v, a) = 0 := by
  rcases t with ⟨⟨i, j, k⟩, ht⟩
  rcases (mem_anchorAngleTripleFinset G isAnchor i j k).mp ht with ⟨_, hi, hj, hk⟩
  have hvi : v ≠ i := fun h => hv (h ▸ hi)
  have hvj : v ≠ j := fun h => hv (h ▸ hj)
  have hvk : v ≠ k := fun h => hv (h ▸ hk)
  simp [anchorRigidityMatrix_def, rigidityMatrixOn_def, hvi, hvj, hvk]

/-- Remark `\ref{ra1}`: $D_{ff}$ depends only on the displacement matrix $R_d$ and is unaffected by
the anchor angle constraints `w` and configuration `p`. -/
theorem infoFF_eq_dispInfoFF (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    infoFF G w μ isAnchor p =
      ((dispMatrix G μ)ᵀ * dispMatrix G μ).submatrix
        (fun vf : FreeIdx V isAnchor => (vf.1.1, vf.2))
        (fun vf : FreeIdx V isAnchor => (vf.1.1, vf.2)) := by
  ext vf₁ vf₂
  simp only [infoFF_def, infoMatrix_def, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_sum_type]
  have hzero : ∑ t : ↥(anchorAngleTripleFinset G isAnchor),
      anchorRigidityMatrix G w μ isAnchor p (Sum.inl t) (vf₁.1.1, vf₁.2) *
        anchorRigidityMatrix G w μ isAnchor p (Sum.inl t) (vf₂.1.1, vf₂.2) = 0 :=
    Finset.sum_eq_zero fun t _ => by
      rw [anchorRigidityMatrix_inl_eq_zero_of_not_isAnchor G w μ isAnchor p t vf₁.1.2, zero_mul]
  rw [hzero, zero_add]
  rfl

/-- Remark `\ref{ra1}`: $D_{fa}$ depends only on the displacement matrix $R_d$ and is unaffected by
anchor angle constraints `w` and configuration `p`. -/
theorem infoFA_eq_dispInfoFA (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    infoFA G w μ isAnchor p =
      ((dispMatrix G μ)ᵀ * dispMatrix G μ).submatrix
        (fun vf : FreeIdx V isAnchor => (vf.1.1, vf.2))
        (fun va : AnchorIdx V isAnchor => (va.1.1, va.2)) := by
  ext vf va
  simp only [infoFA_def, infoMatrix_def, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_sum_type]
  have hzero : ∑ t : ↥(anchorAngleTripleFinset G isAnchor),
      anchorRigidityMatrix G w μ isAnchor p (Sum.inl t) (vf.1.1, vf.2) *
        anchorRigidityMatrix G w μ isAnchor p (Sum.inl t) (va.1.1, va.2) = 0 :=
    Finset.sum_eq_zero fun t _ => by
      rw [anchorRigidityMatrix_inl_eq_zero_of_not_isAnchor G w μ isAnchor p t vf.1.2, zero_mul]
  rw [hzero, zero_add]
  rfl

/-- Remark `\ref{ra1}`: $D_{af}$ depends only on the displacement matrix $R_d$ and is unaffected by
anchor angle constraints `w` and configuration `p`. -/
theorem infoAF_eq_dispInfoAF (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    infoAF G w μ isAnchor p =
      ((dispMatrix G μ)ᵀ * dispMatrix G μ).submatrix
        (fun va : AnchorIdx V isAnchor => (va.1.1, va.2))
        (fun vf : FreeIdx V isAnchor => (vf.1.1, vf.2)) := by
  have h1 := congrArg Matrix.transpose (infoFA_eq_dispInfoFA G w μ isAnchor p)
  rw [infoFA_eq_infoAF_transpose, Matrix.transpose_transpose] at h1
  rw [h1]
  ext va vf
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.mul_apply, mul_comm]

/-- In particular, `infoFF` is independent of `(w, p)`. -/
theorem infoFF_eq_of_config (isAnchor : V → Prop) [DecidablePred isAnchor]
    (w₁ w₂ : V × V × V → ℝ × ℝ) (p₁ p₂ : V → EuclideanSpace ℝ (Fin 3)) :
    infoFF G w₁ μ isAnchor p₁ = infoFF G w₂ μ isAnchor p₂ := by
  rw [infoFF_eq_dispInfoFF, infoFF_eq_dispInfoFF]

/-- Quadratic form of $D$ equals `‖anchorRigidityMap G w μ isAnchor p q‖ ^ 2`. -/
theorem dotProduct_infoMatrix_eq_norm_sq (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p q : V → EuclideanSpace ℝ (Fin 3)) :
    configToVec q ⬝ᵥ infoMatrix G w μ isAnchor p *ᵥ configToVec q =
      ‖anchorRigidityMap G w μ isAnchor p q‖ ^ 2 := by
  have hmul : anchorRigidityMatrix G w μ isAnchor p *ᵥ configToVec q =
      (anchorRigidityMap G w μ isAnchor p q).ofLp := by
    rw [anchorRigidityMatrix_def, anchorRigidityMap_def, rigidityMatrixOn_mulVec_eq]
  calc
    configToVec q ⬝ᵥ infoMatrix G w μ isAnchor p *ᵥ configToVec q
      = configToVec q ⬝ᵥ ((anchorRigidityMatrix G w μ isAnchor p)ᵀ *ᵥ
          (anchorRigidityMatrix G w μ isAnchor p *ᵥ configToVec q)) := by
        rw [infoMatrix_def, Matrix.mulVec_mulVec]
    _ = (anchorRigidityMatrix G w μ isAnchor p *ᵥ configToVec q) ⬝ᵥ
          (anchorRigidityMatrix G w μ isAnchor p *ᵥ configToVec q) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = ‖anchorRigidityMap G w μ isAnchor p q‖ ^ 2 := by
        rw [hmul, ← real_inner_self_eq_norm_sq]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rfl

/-- Equation `\eqref{anre1}`: for any `q` matching `p` on anchors,
`qᵀ D q = 4 ‖B(q)‖² + ‖L(q)‖²`. -/
theorem dotProduct_infoMatrix_eq_four_angle_add_disp (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p q : V → EuclideanSpace ℝ (Fin 3)} (hanchor : ∀ v, isAnchor v → q v = p v) :
    configToVec q ⬝ᵥ infoMatrix G w μ isAnchor p *ᵥ configToVec q =
      4 * ‖anchorAngleFun G w isAnchor q‖ ^ 2 + ‖dispFun G μ q‖ ^ 2 := by
  rw [dotProduct_infoMatrix_eq_norm_sq,
    ← anchorRigidityMap_eq_of_eqOn_anchors G w μ isAnchor hanchor]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (anchorAngleFun G w isAnchor q),
    ← real_inner_self_eq_norm_sq (dispFun G μ q)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    anchorRigidityMap_def, rigidityMapOn_self_inl, rigidityMapOn_self_inr]
  have h1 : ∀ t : ↥(anchorAngleTripleFinset G isAnchor),
      (2 * angleDispFunOn (anchorAngleTripleFinset G isAnchor) (dispTupleFinset G) w μ q
        (Sum.inl t)) *
        (2 * angleDispFunOn (anchorAngleTripleFinset G isAnchor) (dispTupleFinset G) w μ q
          (Sum.inl t)) =
      4 * (anchorAngleFun G w isAnchor q t * anchorAngleFun G w isAnchor q t) := fun t => by
    change (2 * anglePairEval (w t.1) q t.1) * (2 * anglePairEval (w t.1) q t.1) =
      4 * (anglePairEval (w t.1) q t.1 * anglePairEval (w t.1) q t.1)
    ring
  have h2 : ∑ ta : ↥(dispTupleFinset G) × Fin 3,
      angleDispFunOn (anchorAngleTripleFinset G isAnchor) (dispTupleFinset G) w μ q (Sum.inr ta) *
        angleDispFunOn (anchorAngleTripleFinset G isAnchor) (dispTupleFinset G) w μ q
          (Sum.inr ta) =
      ∑ ta : ↥(dispTupleFinset G) × Fin 3, dispFun G μ q ta * dispFun G μ q ta := rfl
  simp_rw [h1, ← Finset.mul_sum, h2]

/-- Block quadratic expansion of `xᵀ D x` into `(D_aa, D_af, D_ff)`. -/
theorem dotProduct_infoMatrix_eq_blocks (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p x : V → EuclideanSpace ℝ (Fin 3)) :
    configToVec x ⬝ᵥ infoMatrix G w μ isAnchor p *ᵥ configToVec x =
      freeVec isAnchor x ⬝ᵥ infoFF G w μ isAnchor p *ᵥ freeVec isAnchor x +
        2 * (anchorVec isAnchor x ⬝ᵥ infoAF G w μ isAnchor p *ᵥ freeVec isAnchor x) +
        anchorVec isAnchor x ⬝ᵥ infoAA G w μ isAnchor p *ᵥ anchorVec isAnchor x := by
  let D := infoMatrix G w μ isAnchor p
  let u := configToVec x
  have hsym : ∀ i j, D i j = D j i := fun i j =>
    congrFun (congrFun (infoMatrix_isHermitian G w μ isAnchor p).eq j) i
  have hmul : ∀ i : V × Fin 3, (D *ᵥ u) i =
      (∑ va : AnchorIdx V isAnchor, D i (va.1.1, va.2) * anchorVec isAnchor x va) +
        (∑ vf : FreeIdx V isAnchor, D i (vf.1.1, vf.2) * freeVec isAnchor x vf) := fun i => by
    exact sum_prod_anchor_free isAnchor fun j => D i j * u j
  have hq : u ⬝ᵥ (D *ᵥ u) =
      (∑ va : AnchorIdx V isAnchor, anchorVec isAnchor x va * (D *ᵥ u) (va.1.1, va.2)) +
        (∑ vf : FreeIdx V isAnchor, freeVec isAnchor x vf * (D *ᵥ u) (vf.1.1, vf.2)) :=
    sum_prod_anchor_free isAnchor fun i => u i * (D *ᵥ u) i
  rw [hq]
  simp_rw [hmul, mul_add, Finset.sum_add_distrib]
  have hcross : ∑ vf : FreeIdx V isAnchor, freeVec isAnchor x vf *
        ∑ va : AnchorIdx V isAnchor, D (vf.1.1, vf.2) (va.1.1, va.2) * anchorVec isAnchor x va =
      ∑ va : AnchorIdx V isAnchor, anchorVec isAnchor x va *
        ∑ vf : FreeIdx V isAnchor, D (va.1.1, va.2) (vf.1.1, vf.2) * freeVec isAnchor x vf := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun va _ => Finset.sum_congr rfl fun vf _ => ?_
    rw [hsym (vf.1.1, vf.2) (va.1.1, va.2)]
    ring
  rw [hcross]
  change (∑ va, anchorVec isAnchor x va * ∑ va', D (va.1.1, va.2) (va'.1.1, va'.2) *
        anchorVec isAnchor x va') +
      (∑ va, anchorVec isAnchor x va * ∑ vf, D (va.1.1, va.2) (vf.1.1, vf.2) *
        freeVec isAnchor x vf) +
      ((∑ va, anchorVec isAnchor x va * ∑ vf, D (va.1.1, va.2) (vf.1.1, vf.2) *
        freeVec isAnchor x vf) +
      (∑ vf, freeVec isAnchor x vf * ∑ vf', D (vf.1.1, vf.2) (vf'.1.1, vf'.2) *
        freeVec isAnchor x vf')) =
    (∑ vf, freeVec isAnchor x vf * ∑ vf', infoFF G w μ isAnchor p vf vf' *
      freeVec isAnchor x vf') +
    2 * (∑ va, anchorVec isAnchor x va * ∑ vf, infoAF G w μ isAnchor p va vf *
      freeVec isAnchor x vf) +
    (∑ va, anchorVec isAnchor x va * ∑ va', infoAA G w μ isAnchor p va va' *
      anchorVec isAnchor x va')
  simp only [infoFF_def, infoAF_def, infoAA_def, Matrix.submatrix_apply]
  ring

/-- Block form of `D *ᵥ x` at free coordinates:
`(D *ᵥ x)_f = D_ff x_f + D_fa x_a`. -/
theorem infoMatrix_mulVec_free (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p x : V → EuclideanSpace ℝ (Fin 3)) (vf : FreeIdx V isAnchor) :
    (infoMatrix G w μ isAnchor p *ᵥ configToVec x) (vf.1.1, vf.2) =
      (infoFF G w μ isAnchor p *ᵥ freeVec isAnchor x) vf +
        (infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor x) vf := by
  simpa [Matrix.mulVec, dotProduct, infoFF_def, infoFA_def, add_comm] using
    sum_prod_anchor_free isAnchor fun j =>
      infoMatrix G w μ isAnchor p (vf.1.1, vf.2) j * configToVec x j

/-- When `anchorAngleDispFun G w μ isAnchor p = 0`, we have $D_{ff} p_f + D_{fa} p_a = 0$. -/
theorem infoFF_mulVec_add_infoFA_mulVec_eq_zero (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : anchorAngleDispFun G w μ isAnchor p = 0) :
    infoFF G w μ isAnchor p *ᵥ freeVec isAnchor p +
      infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p = 0 := by
  have hRp : anchorRigidityMap G w μ isAnchor p p = 0 := by
    rw [anchorRigidityMap_def, rigidityMapOn_self_eq_zero_iff]
    exact hp
  have hmat : anchorRigidityMatrix G w μ isAnchor p *ᵥ configToVec p = 0 := by
    rw [anchorRigidityMatrix_def, rigidityMatrixOn_mulVec_eq, ← anchorRigidityMap_def, hRp]
    rfl
  have hDp : infoMatrix G w μ isAnchor p *ᵥ configToVec p = 0 := by
    rw [infoMatrix_def, ← Matrix.mulVec_mulVec, hmat, Matrix.mulVec_zero]
  ext vf
  rw [Pi.add_apply, Pi.zero_apply, ← infoMatrix_mulVec_free]
  exact congrFun hDp (vf.1.1, vf.2)

end InformationMatrix

/-! ### Cost Functions, Lemma 4, Theorem 4, Remark 6, and Theorem 5 -/

section LocalizabilityTheorems

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)

/-- Localization cost function $J(\hat p) = \|L_{\mathcal{X}_{\mathcal{G}}}(\hat p)\|^2$. -/
noncomputable def locCost (pHat : V → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖dispFun G μ pHat‖ ^ 2

/-- Definitional unfolding of `locCost`. -/
theorem locCost_def (pHat : V → EuclideanSpace ℝ (Fin 3)) :
    locCost G μ pHat = ‖dispFun G μ pHat‖ ^ 2 :=
  rfl

/-- Expansion of `locCost` as the sum of squared displacement residuals. -/
theorem locCost_eq_sum (pHat : V → EuclideanSpace ℝ (Fin 3)) :
    locCost G μ pHat = ∑ t : ↥(dispTupleFinset G), ‖dispVecEval (μ t.1) pHat t.1‖ ^ 2 :=
  norm_sq_dispFunOn (dispTupleFinset G) μ pHat

/-- Free-coordinate quadratic cost function
$\tilde J(\hat p_f) = \hat p_f^T D_{ff} \hat p_f + 2 p_a^T D_{af} \hat p_f + p_a^T D_{aa} p_a$.
-/
noncomputable def locCostFree (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (pHat_f : FreeIdx V isAnchor → ℝ) : ℝ :=
  pHat_f ⬝ᵥ infoFF G w μ isAnchor p *ᵥ pHat_f +
    2 * (anchorVec isAnchor p ⬝ᵥ infoAF G w μ isAnchor p *ᵥ pHat_f) +
    anchorVec isAnchor p ⬝ᵥ infoAA G w μ isAnchor p *ᵥ anchorVec isAnchor p

/-- Definitional unfolding of `locCostFree`. -/
theorem locCostFree_def (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (pHat_f : FreeIdx V isAnchor → ℝ) :
    locCostFree G w μ isAnchor p pHat_f =
      pHat_f ⬝ᵥ infoFF G w μ isAnchor p *ᵥ pHat_f +
        2 * (anchorVec isAnchor p ⬝ᵥ infoAF G w μ isAnchor p *ᵥ pHat_f) +
        anchorVec isAnchor p ⬝ᵥ infoAA G w μ isAnchor p *ᵥ anchorVec isAnchor p :=
  rfl

/-- Under `anchorAngleFun G w isAnchor p = 0`, for any `pHat` matching `p` on anchors,
$J(\hat p) = \tilde J(\hat p_f)$ (`\eqref{cost1}`). -/
theorem locCost_eq_locCostFree (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p pHat : V → EuclideanSpace ℝ (Fin 3)} (hp_ang : anchorAngleFun G w isAnchor p = 0)
    (hanchor : ∀ v, isAnchor v → pHat v = p v) :
    locCost G μ pHat = locCostFree G w μ isAnchor p (freeVec isAnchor pHat) := by
  have hpHat_ang : anchorAngleFun G w isAnchor pHat = 0 := by
    rw [anchorAngleFun_def, angleFunOn_eq_zero_iff] at hp_ang ⊢
    intro ⟨i, j, k⟩ ht
    rcases (mem_anchorAngleTripleFinset G isAnchor i j k).mp ht with ⟨_, hi, hj, hk⟩
    simpa [anglePairEval_def, hanchor i hi, hanchor j hj, hanchor k hk] using hp_ang (i, j, k) ht
  have ha_eq : anchorVec isAnchor pHat = anchorVec isAnchor p := by
    ext ⟨⟨v, hv⟩, a⟩
    simp [anchorVec_apply, hanchor v hv]
  rw [locCost_def]
  have h1 := dotProduct_infoMatrix_eq_four_angle_add_disp G w μ isAnchor hanchor
  have h2 := dotProduct_infoMatrix_eq_blocks G w μ isAnchor p pHat
  rw [hpHat_ang, norm_zero, sq, mul_zero, mul_zero, zero_add] at h1
  rw [h1, ha_eq] at h2
  exact h2

/-- Under `anchorAngleDispFun G w μ isAnchor p = 0`,
$\tilde J(\hat p_f) = (\hat p_f - p_f)^T D_{ff} (\hat p_f - p_f)$. -/
theorem locCostFree_eq_diff (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : anchorAngleDispFun G w μ isAnchor p = 0)
    (pHat_f : FreeIdx V isAnchor → ℝ) :
    locCostFree G w μ isAnchor p pHat_f =
      (pHat_f - freeVec isAnchor p) ⬝ᵥ infoFF G w μ isAnchor p *ᵥ (pHat_f - freeVec isAnchor p) :=
  by
  have hp0 := infoFF_mulVec_add_infoFA_mulVec_eq_zero G w μ isAnchor hp
  have hp0' : infoFF G w μ isAnchor p *ᵥ freeVec isAnchor p =
      -(infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p) := eq_neg_of_add_eq_zero_left hp0
  have hJ0 : locCostFree G w μ isAnchor p (freeVec isAnchor p) = 0 := by
    rw [← locCost_eq_locCostFree G w μ isAnchor
      ((angleDispFunOn_eq_zero_iff _ _ w μ p).mp hp).1 (fun _ _ => rfl), locCost_def]
    have hdisp : dispFun G μ p = 0 := ((angleDispFunOn_eq_zero_iff _ _ w μ p).mp hp).2
    simp [hdisp]
  have hFF_sym : (infoFF G w μ isAnchor p)ᵀ = infoFF G w μ isAnchor p := by
    simpa using (infoFF_isHermitian G w μ isAnchor p).eq
  have hAF : infoAF G w μ isAnchor p = (infoFA G w μ isAnchor p)ᵀ := by
    rw [infoFA_eq_infoAF_transpose, Matrix.transpose_transpose]
  have hsym : ∀ x y : FreeIdx V isAnchor → ℝ,
      x ⬝ᵥ infoFF G w μ isAnchor p *ᵥ y = y ⬝ᵥ infoFF G w μ isAnchor p *ᵥ x := by
    intro x y
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hFF_sym, dotProduct_comm]
  have hcross : ∀ z : FreeIdx V isAnchor → ℝ,
      anchorVec isAnchor p ⬝ᵥ infoAF G w μ isAnchor p *ᵥ z =
        -(z ⬝ᵥ infoFF G w μ isAnchor p *ᵥ freeVec isAnchor p) := fun z => by
    rw [Matrix.dotProduct_mulVec, hAF, Matrix.vecMul_transpose, dotProduct_comm,
      ← neg_neg (infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p), ← hp0',
      dotProduct_neg]
  have hdiff : (pHat_f - freeVec isAnchor p) ⬝ᵥ infoFF G w μ isAnchor p *ᵥ
        (pHat_f - freeVec isAnchor p) =
      pHat_f ⬝ᵥ infoFF G w μ isAnchor p *ᵥ pHat_f -
        2 * (freeVec isAnchor p ⬝ᵥ infoFF G w μ isAnchor p *ᵥ pHat_f) +
        freeVec isAnchor p ⬝ᵥ infoFF G w μ isAnchor p *ᵥ freeVec isAnchor p := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      hsym pHat_f (freeVec isAnchor p)]
    ring
  have hlin : anchorVec isAnchor p ⬝ᵥ infoAF G w μ isAnchor p *ᵥ pHat_f =
      -(freeVec isAnchor p ⬝ᵥ infoFF G w μ isAnchor p *ᵥ pHat_f) := by
    rw [hcross pHat_f, hsym]
  have hconst : anchorVec isAnchor p ⬝ᵥ infoAA G w μ isAnchor p *ᵥ anchorVec isAnchor p =
      freeVec isAnchor p ⬝ᵥ infoFF G w μ isAnchor p *ᵥ freeVec isAnchor p := by
    rw [locCostFree_def, hcross (freeVec isAnchor p)] at hJ0
    linarith
  rw [locCostFree_def, hdiff, hlin, hconst]
  ring

/-- Helper: for a real symmetric positive semidefinite matrix `M`,
`v ⬝ᵥ M *ᵥ v = 0 ↔ M *ᵥ v = 0`. -/
theorem posSemidef_dotProduct_mulVec_eq_zero_iff {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (v : n → ℝ) : v ⬝ᵥ M *ᵥ v = 0 ↔ M *ᵥ v = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, dotProduct_zero]⟩
  ext i
  have hnonneg : ∀ t : ℝ, 0 ≤ (v + t • (M *ᵥ v)) ⬝ᵥ M *ᵥ (v + t • (M *ᵥ v)) := fun t => by
    simpa using hM.dotProduct_mulVec_nonneg (v + t • (M *ᵥ v))
  have hM_sym : Mᵀ = M := by simpa using hM.isHermitian.eq
  have hsym : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ (M *ᵥ v)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_sym, dotProduct_comm]
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) +
      t ^ 2 * ((M *ᵥ v) ⬝ᵥ M *ᵥ (M *ᵥ v)) := fun t => by
    have ht := hnonneg t
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, h] at ht
    rw [← hsym] at ht
    linarith
  have hnorm0 : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = 0 := by
    by_contra hne
    have hpos : 0 < (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := lt_of_le_of_ne
      (Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Ne.symm hne)
    let c : ℝ := (M *ᵥ v) ⬝ᵥ M *ᵥ (M *ᵥ v)
    have hc : 0 ≤ c := by simpa [c] using hM.dotProduct_mulVec_nonneg (M *ᵥ v)
    let s : ℝ := ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) / (c + 1)
    have hs_pos : 0 < s := div_pos hpos (by positivity)
    have ht_bound := hquad (-s)
    have hcalc : (-s) ^ 2 * c < s * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) := by
      have h1 : (-s) ^ 2 * c = s * (((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) * (c / (c + 1))) := by
        dsimp [s]; ring
      have hc1 : c / (c + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      rw [h1]
      exact mul_lt_mul_of_pos_left ((mul_lt_iff_lt_one_right hpos).mpr hc1) hs_pos
    have hlt : 2 * (-s) * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) + (-s) ^ 2 * c < 0 := by
      have : 2 * (-s) * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) = -(2 * (s * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)))) := by ring
      have hpos2 : 0 < s * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) := mul_pos hs_pos hpos
      linarith
    linarith
  have hsq : ∀ j, (M *ᵥ v) j * (M *ᵥ v) j = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg ((M *ᵥ v) k))).mp hnorm0 j
      (Finset.mem_univ j)
  exact mul_self_eq_zero.mp (hsq i)

/-- Lemma 4 (`\label{ls4}`): any local minimizer `pHat_f` of `locCostFree` is a global minimizer
achieving cost `0` and satisfies `D_ff pHat_f + D_fa p_a = 0`. -/
theorem minimizer_locCostFree_eq (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : anchorAngleDispFun G w μ isAnchor p = 0)
    {pHat_f : FreeIdx V isAnchor → ℝ} (hmin : IsLocalMin (locCostFree G w μ isAnchor p) pHat_f) :
    IsMinOn (locCostFree G w μ isAnchor p) Set.univ pHat_f ∧
      infoFF G w μ isAnchor p *ᵥ pHat_f + infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p = 0 ∧
      locCostFree G w μ isAnchor p pHat_f = 0 := by
  have hpsd := infoFF_posSemidef G w μ isAnchor p
  have hp0 := infoFF_mulVec_add_infoFA_mulVec_eq_zero G w μ isAnchor hp
  have hp0' : infoFF G w μ isAnchor p *ᵥ freeVec isAnchor p =
      -(infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p) := eq_neg_of_add_eq_zero_left hp0
  let r : FreeIdx V isAnchor → ℝ :=
    infoFF G w μ isAnchor p *ᵥ pHat_f + infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p
  have hr_eq : r = infoFF G w μ isAnchor p *ᵥ (pHat_f - freeVec isAnchor p) := by
    dsimp [r]
    rw [Matrix.mulVec_sub, hp0', sub_neg_eq_add]
  have hr0 : r = 0 := by
    by_contra hne
    have hpos : 0 < r ⬝ᵥ r := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
      (fun h => hne <| funext fun i => mul_self_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (r k)).mp h.symm i
          (Finset.mem_univ i))
    have ht_ev : ∀ᶠ t : ℝ in nhds 0,
        locCostFree G w μ isAnchor p pHat_f ≤ locCostFree G w μ isAnchor p (pHat_f + t • r) := by
      have hcont : Continuous (fun t : ℝ => pHat_f + t • r) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have htd : Filter.Tendsto (fun t : ℝ => pHat_f + t • r) (nhds 0) (nhds pHat_f) := by
        simpa using (hcont.continuousAt (x := 0)).tendsto
      exact htd.eventually hmin
    rw [Metric.eventually_nhds_iff] at ht_ev
    obtain ⟨δ, hδ, ht_ev⟩ := ht_ev
    let c : ℝ := r ⬝ᵥ infoFF G w μ isAnchor p *ᵥ r
    have hc : 0 ≤ c := by simpa [c] using hpsd.dotProduct_mulVec_nonneg r
    let s : ℝ := min (δ / 2) ((r ⬝ᵥ r) / (c + 1))
    have hs_pos : 0 < s := lt_min (half_pos hδ) (div_pos hpos (by positivity))
    have ht_abs : dist (-s) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hle := ht_ev ht_abs
    rw [locCostFree_eq_diff G w μ isAnchor hp, locCostFree_eq_diff G w μ isAnchor hp] at hle
    have hFF_sym : (infoFF G w μ isAnchor p)ᵀ = infoFF G w μ isAnchor p := by
      simpa using (infoFF_isHermitian G w μ isAnchor p).eq
    have hsym : (pHat_f - freeVec isAnchor p) ⬝ᵥ infoFF G w μ isAnchor p *ᵥ r = r ⬝ᵥ r := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hFF_sym, dotProduct_comm, ← hr_eq]
    have h_exp : (pHat_f + (-s) • r - freeVec isAnchor p) ⬝ᵥ infoFF G w μ isAnchor p *ᵥ
          (pHat_f + (-s) • r - freeVec isAnchor p) -
        (pHat_f - freeVec isAnchor p) ⬝ᵥ infoFF G w μ isAnchor p *ᵥ
          (pHat_f - freeVec isAnchor p) =
        2 * (-s) * (r ⬝ᵥ r) + (-s) ^ 2 * c := by
      have hsub : pHat_f + (-s) • r - freeVec isAnchor p =
          (pHat_f - freeVec isAnchor p) + (-s) • r := by
        abel
      rw [hsub, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        add_dotProduct, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        show r ⬝ᵥ infoFF G w μ isAnchor p *ᵥ (pHat_f - freeVec isAnchor p) = r ⬝ᵥ r by
          rw [← hr_eq], hsym]
      dsimp [c]
      ring
    have hmul : s * c ≤ (r ⬝ᵥ r) * (c / (c + 1)) := by
      calc
        s * c ≤ ((r ⬝ᵥ r) / (c + 1)) * c := mul_le_mul_of_nonneg_right (min_le_right _ _) hc
        _ = (r ⬝ᵥ r) * (c / (c + 1)) := by ring
    have hc1 : c / (c + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hcmp : (-s) ^ 2 * c < s * (r ⬝ᵥ r) := by
      have hsq : (-s) ^ 2 * c = s * (s * c) := by ring
      rw [hsq]
      exact mul_lt_mul_of_pos_left (hmul.trans_lt ((mul_lt_iff_lt_one_right hpos).mpr hc1)) hs_pos
    have hpos2 : 0 < s * (r ⬝ᵥ r) := mul_pos hs_pos hpos
    linarith
  have hJ_val : locCostFree G w μ isAnchor p pHat_f = 0 := by
    rw [locCostFree_eq_diff G w μ isAnchor hp, ← hr_eq, hr0, dotProduct_zero]
  refine ⟨fun q_f _ => ?_, hr0, hJ_val⟩
  change locCostFree G w μ isAnchor p pHat_f ≤ locCostFree G w μ isAnchor p q_f
  rw [hJ_val, locCostFree_eq_diff G w μ isAnchor hp]
  simpa using hpsd.dotProduct_mulVec_nonneg (q_f - freeVec isAnchor p)

private lemma mulVec_injective_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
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

/-- Remark `\ref{rr2}`: if $D_{ff}$ is nonsingular (`IsUnit`), then $D_{ff}$ is positive definite.
-/
theorem infoFF_posDef_of_isUnit (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) (hunit : IsUnit (infoFF G w μ isAnchor p)) :
    (infoFF G w μ isAnchor p).PosDef := by
  have hpsd := infoFF_posSemidef G w μ isAnchor p
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx => ?_
  have hnonneg : 0 ≤ star x ⬝ᵥ infoFF G w μ isAnchor p *ᵥ x := hpsd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnonneg ?_
  intro h0
  have hx0 := (posSemidef_dotProduct_mulVec_eq_zero_iff hpsd x).mp (by simpa using h0.symm)
  exact hx (mulVec_injective_of_isUnit hunit (by simpa using hx0))

/-- Under `dispFun G μ p = 0`, `q` solves Problem 1 if and only if `q` matches `p` on anchors and
`freeVec q - freeVec p` lies in `ker D_ff`. -/
theorem isProblem1Sol_iff_infoFF_mulVec_eq_zero (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p q : V → EuclideanSpace ℝ (Fin 3)} (hp : dispFun G μ p = 0) :
    IsProblem1Sol G μ isAnchor p q ↔
      (∀ v, isAnchor v → q v = p v) ∧
        infoFF G w μ isAnchor p *ᵥ (freeVec isAnchor q - freeVec isAnchor p) = 0 := by
  rw [isProblem1Sol_iff]
  constructor
  · rintro ⟨hq_disp, hq_a⟩
    refine ⟨hq_a, ?_⟩
    rw [← posSemidef_dotProduct_mulVec_eq_zero_iff (infoFF_posSemidef G w μ isAnchor p)]
    have hdisp_sub : dispFun G μ (q - p) = 0 := by
      ext ⟨t, a⟩
      have hq0 := congrArg (· (t, a)) hq_disp
      have hp0 := congrArg (· (t, a)) hp
      simp only [dispFun_def, dispFunOn_apply, dispVecEval_def, PiLp.zero_apply,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply] at hq0 hp0 ⊢
      linarith
    have hR0 : anchorRigidityMap G w μ isAnchor p (q - p) = 0 := by
      ext row
      rcases row with t | ⟨t, a⟩
      · exact anchorRigidityMap_inl_eq_zero_of_anchor_zero G w μ isAnchor p (q - p)
          (fun v hv => by simp [hq_a v hv]) t
      · change (dispVecEval (μ t.1) (q - p) t.1).ofLp a = 0
        have := congrArg (· (t, a)) hdisp_sub
        simpa [dispFun_def, dispFunOn_apply] using this
    have hquad := dotProduct_infoMatrix_eq_norm_sq G w μ isAnchor p (q - p)
    rw [hR0, norm_zero, sq, mul_zero] at hquad
    have hblocks := dotProduct_infoMatrix_eq_blocks G w μ isAnchor p (q - p)
    have ha0 : anchorVec isAnchor (q - p) = 0 := by
      ext ⟨⟨v, hv⟩, a⟩
      simp [anchorVec_apply, hq_a v hv]
    have hf_eq : freeVec isAnchor (q - p) = freeVec isAnchor q - freeVec isAnchor p := rfl
    rw [ha0, hf_eq] at hblocks
    simp only [zero_dotProduct, mul_zero, add_zero] at hblocks
    rw [← hblocks, hquad]
  · rintro ⟨hq_a, hff0⟩
    refine ⟨?_, hq_a⟩
    have hquad : configToVec (q - p) ⬝ᵥ infoMatrix G w μ isAnchor p *ᵥ configToVec (q - p) = 0 := by
      have ha0 : anchorVec isAnchor (q - p) = 0 := by
        ext ⟨⟨v, hv⟩, a⟩
        simp [anchorVec_apply, hq_a v hv]
      have hf_eq : freeVec isAnchor (q - p) = freeVec isAnchor q - freeVec isAnchor p := rfl
      rw [dotProduct_infoMatrix_eq_blocks, ha0, hf_eq, hff0]
      simp
    rw [dotProduct_infoMatrix_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hquad
    ext ⟨t, a⟩
    have hta := congrArg (· (Sum.inr (t, a))) hquad
    have hp0 := congrArg (· (t, a)) hp
    simp only [anchorRigidityMap_def, rigidityMapOn_def, angleDispDerivCLM_apply_inr,
      dispVecEval_def, PiLp.zero_apply, Pi.sub_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] at hta
    simp only [dispFun_def, dispFunOn_apply, dispVecEval_def, PiLp.zero_apply,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp0 ⊢
    linarith

/-- Theorem 4 (`\label{the3}` — Algebraic Condition for Localizability): under `dispFun G μ p = 0`,
`(G, p)` is localizable if and only if $D_{ff}$ is nonsingular (`IsUnit`). -/
theorem isLocalizable_iff_isUnit_infoFF (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : dispFun G μ p = 0) :
    IsLocalizable G μ isAnchor p ↔ IsUnit (infoFF G w μ isAnchor p) := by
  rw [isLocalizable_iff_eq_of_sol G μ hp]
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
    have hq_sol : IsProblem1Sol G μ isAnchor p q :=
      (isProblem1Sol_iff_infoFF_mulVec_eq_zero G w μ isAnchor hp).mpr ⟨hqa, by rwa [hfq]⟩
    have hqp := huniq q hq_sol
    have hqp_sub : q - p = 0 := sub_eq_zero.mpr hqp
    apply hx0
    rw [← hfq]
    ext ⟨⟨v, hv⟩, a⟩
    have := congrArg (fun f => f v a) hqp_sub
    simpa [freeVec_apply] using this
  · intro hunit q hq
    obtain ⟨hqa, hmul⟩ := (isProblem1Sol_iff_infoFF_mulVec_eq_zero G w μ isAnchor hp).mp hq
    have hdiff0 : freeVec isAnchor q - freeVec isAnchor p = 0 :=
      mulVec_injective_of_isUnit hunit (by simpa using hmul)
    ext v a
    by_cases hv : isAnchor v
    · simp [hqa v hv]
    · have := congrFun hdiff0 (⟨v, hv⟩, a)
      simp only [Pi.sub_apply, freeVec_apply, Pi.zero_apply, sub_eq_zero] at this
      exact this

/-- Closed-form anchor recovery in Theorem 4 (`\label{the3}`): when `D_ff` is nonsingular and
`anchorAngleDispFun G w μ isAnchor p = 0`, we have $p_f = -D_{ff}^{-1} D_{fa} p_a$. -/
theorem freeVec_eq_neg_inv_mulVec_of_isUnit_infoFF (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : anchorAngleDispFun G w μ isAnchor p = 0)
    (hunit : IsUnit (infoFF G w μ isAnchor p)) :
    freeVec isAnchor p =
      -(infoFF G w μ isAnchor p)⁻¹ *ᵥ (infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p) := by
  have hp0 := infoFF_mulVec_add_infoFA_mulVec_eq_zero G w μ isAnchor hp
  have h1 : infoFF G w μ isAnchor p *ᵥ freeVec isAnchor p =
      -(infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p) := eq_neg_of_add_eq_zero_left hp0
  have hdet : IsUnit (infoFF G w μ isAnchor p).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinv : (infoFF G w μ isAnchor p)⁻¹ * infoFF G w μ isAnchor p = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  calc
    freeVec isAnchor p = ((infoFF G w μ isAnchor p)⁻¹ * infoFF G w μ isAnchor p) *ᵥ
        freeVec isAnchor p := by rw [hinv, Matrix.one_mulVec]
    _ = (infoFF G w μ isAnchor p)⁻¹ *ᵥ (infoFF G w μ isAnchor p *ᵥ freeVec isAnchor p) := by
        rw [Matrix.mulVec_mulVec]
    _ = -(infoFF G w μ isAnchor p)⁻¹ *ᵥ (infoFA G w μ isAnchor p *ᵥ anchorVec isAnchor p) := by
        rw [h1, Matrix.mulVec_neg, Matrix.neg_mulVec]

/-- Characterization of `Null(D)` = `Null(R)`: `configToVec δp ∈ ker D ↔ δp ∈ ker R`. -/
theorem ker_infoMatrix_eq_ker_anchorRigidityMap (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p δp : V → EuclideanSpace ℝ (Fin 3)) :
    configToVec δp ∈ LinearMap.ker (infoMatrix G w μ isAnchor p).mulVecLin ↔
      δp ∈ LinearMap.ker (anchorRigidityMap G w μ isAnchor p) := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    ← posSemidef_dotProduct_mulVec_eq_zero_iff (infoMatrix_posSemidef G w μ isAnchor p),
    dotProduct_infoMatrix_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]

/-- Theorem 5 (`\label{the4}` — Rigidity Condition for Localizability): under `dispFun G μ p = 0`,
`(G, p)` is localizable if and only if every nonzero infinitesimal motion in `Null(D)` is nonzero on
at least one anchor node. -/
theorem isLocalizable_iff_forall_anchor_ne_zero (isAnchor : V → Prop) [DecidablePred isAnchor]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : dispFun G μ p = 0) :
    IsLocalizable G μ isAnchor p ↔
      ∀ δp : V → EuclideanSpace ℝ (Fin 3),
        configToVec δp ∈ LinearMap.ker (infoMatrix G w μ isAnchor p).mulVecLin →
        δp ≠ 0 → ∃ v, isAnchor v ∧ δp v ≠ 0 := by
  rw [isLocalizable_iff_isUnit_infoFF G w μ isAnchor hp, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro hnonsing δp hker hne
    by_contra hanch
    push Not at hanch
    have ha0 : anchorVec isAnchor δp = 0 := by
      ext ⟨⟨v, hv⟩, a⟩
      simp [anchorVec_apply, hanch v hv]
    have hfree_ne : freeVec isAnchor δp ≠ 0 := fun hf0 => hne <| by
      ext v a
      by_cases hv : isAnchor v
      · simp [hanch v hv]
      · exact congrFun hf0 (⟨v, hv⟩, a)
    apply hnonsing
    refine ⟨freeVec isAnchor δp, hfree_ne, ?_⟩
    have hD0 : infoMatrix G w μ isAnchor p *ᵥ configToVec δp = 0 := by
      simpa [LinearMap.mem_ker] using hker
    ext vf
    have hrow := congrFun hD0 (vf.1.1, vf.2)
    rw [infoMatrix_mulVec_free, ha0, Matrix.mulVec_zero] at hrow
    simp only [Pi.zero_apply, add_zero] at hrow
    exact hrow
  · intro hall ⟨x, hx0, hmul⟩
    let δp := freeVecExtend isAnchor x
    have hδp_ne : δp ≠ 0 := fun h0 => hx0 <| by
      ext vf
      have harg := congrArg (fun f : V → EuclideanSpace ℝ (Fin 3) => f vf.1.1 vf.2) h0
      simpa [δp, freeVecExtend_of_not_isAnchor _ _ vf.1.2] using harg
    have hδp_ker : configToVec δp ∈ LinearMap.ker (infoMatrix G w μ isAnchor p).mulVecLin := by
      rw [ker_infoMatrix_eq_ker_anchorRigidityMap, LinearMap.mem_ker]
      have hquad : configToVec δp ⬝ᵥ infoMatrix G w μ isAnchor p *ᵥ configToVec δp = 0 := by
        have ha0 : anchorVec isAnchor δp = 0 := by
          ext ⟨⟨v, hv⟩, a⟩
          simp [δp, anchorVec_apply, freeVecExtend_of_isAnchor _ _ hv]
        have hf : freeVec isAnchor δp = x := freeVec_freeVecExtend isAnchor x
        rw [dotProduct_infoMatrix_eq_blocks, ha0, hf, hmul]
        simp
      rw [dotProduct_infoMatrix_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hquad
      exact hquad
    obtain ⟨v, hv, hne⟩ := hall δp hδp_ker hδp_ne
    exact hne (freeVecExtend_of_isAnchor isAnchor x hv)

/-- Reformulation of Theorem 5 (`\label{the4}`) directly in terms of `anchorRigidityMap`. -/
theorem isLocalizable_iff_forall_anchor_ne_zero_rigidityMap (isAnchor : V → Prop)
    [DecidablePred isAnchor] {p : V → EuclideanSpace ℝ (Fin 3)} (hp : dispFun G μ p = 0) :
    IsLocalizable G μ isAnchor p ↔
      ∀ δp : V → EuclideanSpace ℝ (Fin 3),
        δp ∈ LinearMap.ker (anchorRigidityMap G w μ isAnchor p) →
        δp ≠ 0 → ∃ v, isAnchor v ∧ δp v ≠ 0 := by
  rw [isLocalizable_iff_forall_anchor_ne_zero G w μ isAnchor hp]
  simp only [ker_infoMatrix_eq_ker_anchorRigidityMap]

end LocalizabilityTheorems

end Papers.arxiv_2312_11888
