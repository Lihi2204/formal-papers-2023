module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Ohsaki, Saku Aoyagi, Kazuki Hayashi,
   "Multiobjective optimization approach to shape and topology optimization of plane trusses
   with various aspect ratios", arXiv:2307.16473, https://arxiv.org/abs/2307.16473v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Force Density Method and Partitioned Truss Equilibrium

Matrix-level formulation of the Force Density Method (FDM) for pin-jointed trusses with free
nodes `V_free`, fixed support/loaded nodes `V_fix`, and truss members `E`.

## Main declarations

- `Papers.arxiv_2307_16473.TrussTopology`, `TrussTopology.IsPhysical`,
  `TrussTopology.HasDistinctEndpoints`: directed truss connectivity and material parameters.
- `Papers.arxiv_2307_16473.forceDensity`, `Papers.arxiv_2307_16473.incidenceMatrix`,
  `Papers.arxiv_2307_16473.forceDensityMatrix`: member force densities `q = N / L`, directed
  node-member incidence matrix, and symmetric positive-semidefinite force density matrix
  `Q = A * diag(q) * Aᵀ`.
- `Papers.arxiv_2307_16473.Q_free`, `Papers.arxiv_2307_16473.Q_link`,
  `Papers.arxiv_2307_16473.Q_fix`: block partition of `Q` over free and fixed nodes.
- `Papers.arxiv_2307_16473.activeMemberGraph`, `Papers.arxiv_2307_16473.IsGrounded`,
  `Papers.arxiv_2307_16473.posDef_Q_free_of_isGrounded`,
  `Papers.arxiv_2307_16473.isUnit_Q_free_of_isGrounded`: positive definiteness and invertibility
  of `Q_free` when all force densities are nonnegative and every free node reaches a fixed node
  along positive-density members.
- `Papers.arxiv_2307_16473.IsFullEquilibrium`,
  `Papers.arxiv_2307_16473.IsPartitionedEquilibrium`,
  `Papers.arxiv_2307_16473.freeCoords`, `Papers.arxiv_2307_16473.reactionLoads`,
  `Papers.arxiv_2307_16473.isPartitionedEquilibrium_affine`,
  `Papers.arxiv_2307_16473.freeCoords_affine`: full and partitioned nodal equilibrium, unique
  free-node coordinate recovery, and invariance under scaling and affine coordinate transformations.

## Source correspondence

Formalizes Section 2 (FDM for simultaneous shape and topology optimization of trusses; labels
`fd`, `equiv`, `equiv2` and affine scaling invariance) of `FDM.tex`
(`arXiv:2307.16473`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_16473

open Matrix

/-! ### 1. Truss Topology and Member Force Densities -/

/-- Directed connectivity and material parameters of a truss with free nodes `V_free`, fixed
nodes `V_fix`, and members `E`. -/
@[ext]
structure TrussTopology (V_free V_fix E : Type*) where
  /-- Starting node of each truss member. -/
  startNode : E → V_free ⊕ V_fix
  /-- Ending node of each truss member. -/
  endNode : E → V_free ⊕ V_fix
  /-- Young's modulus of the truss material. -/
  youngModulus : ℝ
  /-- Reference fully-stressed axial stress level. -/
  refStress : ℝ

/-- Projection of `startNode` from `TrussTopology.mk`. -/
@[simp]
theorem TrussTopology.startNode_mk {V_free V_fix E : Type*}
    (s t : E → V_free ⊕ V_fix) (E_mod σ : ℝ) :
    (TrussTopology.mk s t E_mod σ).startNode = s := rfl

/-- Projection of `endNode` from `TrussTopology.mk`. -/
@[simp]
theorem TrussTopology.endNode_mk {V_free V_fix E : Type*}
    (s t : E → V_free ⊕ V_fix) (E_mod σ : ℝ) :
    (TrussTopology.mk s t E_mod σ).endNode = t := rfl

/-- Projection of `youngModulus` from `TrussTopology.mk`. -/
@[simp]
theorem TrussTopology.youngModulus_mk {V_free V_fix E : Type*}
    (s t : E → V_free ⊕ V_fix) (E_mod σ : ℝ) :
    (TrussTopology.mk s t E_mod σ).youngModulus = E_mod := rfl

/-- Projection of `refStress` from `TrussTopology.mk`. -/
@[simp]
theorem TrussTopology.refStress_mk {V_free V_fix E : Type*}
    (s t : E → V_free ⊕ V_fix) (E_mod σ : ℝ) :
    (TrussTopology.mk s t E_mod σ).refStress = σ := rfl

/-- A truss topology has physical material parameters when both Young's modulus and the reference
stress level are strictly positive. -/
def TrussTopology.IsPhysical {V_free V_fix E : Type*}
    (T : TrussTopology V_free V_fix E) : Prop :=
  0 < T.youngModulus ∧ 0 < T.refStress

/-- Definitional characterization of `TrussTopology.IsPhysical`. -/
theorem TrussTopology.isPhysical_def {V_free V_fix E : Type*}
    (T : TrussTopology V_free V_fix E) :
    T.IsPhysical ↔ 0 < T.youngModulus ∧ 0 < T.refStress := Iff.rfl

/-- Characterization of `TrussTopology.IsPhysical` as positivity of Young's modulus and reference
stress. -/
@[simp, grind =]
theorem TrussTopology.isPhysical_iff {V_free V_fix E : Type*}
    (T : TrussTopology V_free V_fix E) :
    T.IsPhysical ↔ 0 < T.youngModulus ∧ 0 < T.refStress := Iff.rfl

/-- A truss topology has distinct endpoints when no member is a self-loop. -/
def TrussTopology.HasDistinctEndpoints {V_free V_fix E : Type*}
    (T : TrussTopology V_free V_fix E) : Prop :=
  ∀ e, T.startNode e ≠ T.endNode e

/-- Definitional characterization of `TrussTopology.HasDistinctEndpoints`. -/
theorem TrussTopology.hasDistinctEndpoints_def {V_free V_fix E : Type*}
    (T : TrussTopology V_free V_fix E) :
    T.HasDistinctEndpoints ↔ ∀ e, T.startNode e ≠ T.endNode e := Iff.rfl

/-- Characterization of `TrussTopology.HasDistinctEndpoints` as non-coincidence of endpoints. -/
@[simp, grind =]
theorem TrussTopology.hasDistinctEndpoints_iff {V_free V_fix E : Type*}
    (T : TrussTopology V_free V_fix E) :
    T.HasDistinctEndpoints ↔ ∀ e, T.startNode e ≠ T.endNode e := Iff.rfl

/-- Force density `q e = N e / L e` of member `e`, defined as axial force divided by member
length. -/
noncomputable def forceDensity {E : Type*} (N L : E → ℝ) (e : E) : ℝ := N e / L e

/-- Definitional equation for `forceDensity`. -/
theorem forceDensity_def {E : Type*} (N L : E → ℝ) (e : E) :
    forceDensity N L e = N e / L e := rfl

/-- Evaluation of `forceDensity` as axial force divided by member length. -/
@[simp, grind =]
theorem forceDensity_apply {E : Type*} (N L : E → ℝ) (e : E) :
    forceDensity N L e = N e / L e := rfl

/-- Multiplying force density `N e / L e` by nonzero member length `L e` recovers axial force
`N e`. -/
theorem forceDensity_mul_length {E : Type*} (N : E → ℝ) {L : E → ℝ} {e : E} (hL : L e ≠ 0) :
    forceDensity N L e * L e = N e := by
  rw [forceDensity_apply, div_mul_cancel₀ _ hL]

/-! ### 2. Directed Incidence Matrix and Force Density Matrix -/

section Incidence

variable {V_free V_fix E : Type*} [DecidableEq V_free] [DecidableEq V_fix]

/-- Directed node-member incidence matrix `A` with entry `+1` at `T.endNode e`, `-1` at
`T.startNode e`, and `0` elsewhere. -/
def incidenceMatrix (T : TrussTopology V_free V_fix E) : Matrix (V_free ⊕ V_fix) E ℝ :=
  ElectricalNetwork.directedIncidenceMatrix T.startNode T.endNode

/-- Definitional equation for `incidenceMatrix`. -/
theorem incidenceMatrix_def (T : TrussTopology V_free V_fix E) :
    incidenceMatrix T = ElectricalNetwork.directedIncidenceMatrix T.startNode T.endNode := rfl

/-- Entrywise formula for the directed truss incidence matrix `incidenceMatrix T`. -/
@[simp, grind =]
theorem incidenceMatrix_apply (T : TrussTopology V_free V_fix E)
    (n : V_free ⊕ V_fix) (e : E) :
    incidenceMatrix T n e =
      (if n = T.endNode e then (1 : ℝ) else 0) - (if n = T.startNode e then 1 else 0) :=
  ElectricalNetwork.directedIncidenceMatrix_apply T.startNode T.endNode n e

/-- Applying `(incidenceMatrix T)ᵀ` to a nodal coordinate vector `x` computes the member
coordinate differences `x (T.endNode e) - x (T.startNode e)`. -/
theorem transpose_incidenceMatrix_mulVec [Fintype V_free] [Fintype V_fix]
    (T : TrussTopology V_free V_fix E) (x : V_free ⊕ V_fix → ℝ) (e : E) :
    ((incidenceMatrix T)ᵀ *ᵥ x) e = x (T.endNode e) - x (T.startNode e) :=
  ElectricalNetwork.directedIncidenceMatrix_transpose_mulVec_apply T.startNode T.endNode x e

end Incidence

section ForceDensityMatrix

variable {V_free V_fix E : Type*} [Fintype E]
  [DecidableEq V_free] [DecidableEq V_fix] [DecidableEq E]

/-- Force density matrix `Q = A * diag(q) * Aᵀ` on `V_free ⊕ V_fix` associated with member force
densities `q`. -/
def forceDensityMatrix (T : TrussTopology V_free V_fix E) (q : E → ℝ) :
    Matrix (V_free ⊕ V_fix) (V_free ⊕ V_fix) ℝ :=
  incidenceMatrix T * Matrix.diagonal q * (incidenceMatrix T)ᵀ

/-- Definitional equation for `forceDensityMatrix`. -/
theorem forceDensityMatrix_def (T : TrussTopology V_free V_fix E) (q : E → ℝ) :
    forceDensityMatrix T q =
      incidenceMatrix T * Matrix.diagonal q * (incidenceMatrix T)ᵀ := rfl

private lemma forceDensityMatrix_eq_busSusceptanceMatrix
    (T : TrussTopology V_free V_fix E) (q : E → ℝ) :
    forceDensityMatrix T q =
      ElectricalNetwork.busSusceptanceMatrix T.startNode T.endNode q :=
  (ElectricalNetwork.busSusceptanceMatrix_eq_incidence_mul T.startNode T.endNode q).symm

/-- The force density matrix `forceDensityMatrix T q` is symmetric. -/
theorem isSymm_forceDensityMatrix (T : TrussTopology V_free V_fix E) (q : E → ℝ) :
    (forceDensityMatrix T q).IsSymm := by
  rw [forceDensityMatrix_eq_busSusceptanceMatrix]
  exact ElectricalNetwork.isSymm_busSusceptanceMatrix T.startNode T.endNode q

/-- The force density matrix `forceDensityMatrix T q` is Hermitian. -/
theorem isHermitian_forceDensityMatrix (T : TrussTopology V_free V_fix E) (q : E → ℝ) :
    (forceDensityMatrix T q).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_forceDensityMatrix T q)

/-- Scaling force densities scales the force density matrix linearly. -/
theorem forceDensityMatrix_smul (T : TrussTopology V_free V_fix E) (c : ℝ) (q : E → ℝ) :
    forceDensityMatrix T (c • q) = c • forceDensityMatrix T q := by
  rw [forceDensityMatrix_def, forceDensityMatrix_def, Matrix.diagonal_smul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- The force density matrix is additive in the force density vector `q`. -/
theorem forceDensityMatrix_add (T : TrussTopology V_free V_fix E) (q₁ q₂ : E → ℝ) :
    forceDensityMatrix T (q₁ + q₂) = forceDensityMatrix T q₁ + forceDensityMatrix T q₂ := by
  rw [forceDensityMatrix_def, forceDensityMatrix_def, forceDensityMatrix_def,
    show q₁ + q₂ = fun i ↦ q₁ i + q₂ i from rfl, ← Matrix.diagonal_add,
    Matrix.mul_add, Matrix.add_mul]

/-- When all member force densities are nonnegative, `forceDensityMatrix T q` is positive
semidefinite. -/
theorem posSemidef_forceDensityMatrix [Finite V_free] [Finite V_fix]
    {T : TrussTopology V_free V_fix E} {q : E → ℝ} (hq : ∀ e, 0 ≤ q e) :
    (forceDensityMatrix T q).PosSemidef := by
  have := Fintype.ofFinite V_free
  have := Fintype.ofFinite V_fix
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_forceDensityMatrix T q) fun x ↦ ?_
  rw [star_trivial, forceDensityMatrix_eq_busSusceptanceMatrix]
  exact ElectricalNetwork.dotProduct_busSusceptanceMatrix_mulVec_nonneg hq x

variable [Fintype V_free] [Fintype V_fix]

/-- Coordinatewise action of `forceDensityMatrix T q` on a nodal coordinate vector `x`. -/
theorem forceDensityMatrix_mulVec_apply (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (x : V_free ⊕ V_fix → ℝ) (n : V_free ⊕ V_fix) :
    (forceDensityMatrix T q *ᵥ x) n =
      ∑ e : E,
        ((if n = T.endNode e then (1 : ℝ) else 0) - (if n = T.startNode e then 1 else 0)) *
          (q e * (x (T.endNode e) - x (T.startNode e))) := by
  rw [forceDensityMatrix_eq_busSusceptanceMatrix,
    ElectricalNetwork.busSusceptanceMatrix_mulVec_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- Quadratic energy identity: `x ⬝ᵥ (forceDensityMatrix T q *ᵥ x)` equals the weighted sum of
squared nodal coordinate differences `∑ e, q e * (x (T.endNode e) - x (T.startNode e)) ^ 2`. -/
theorem dotProduct_forceDensityMatrix_mulVec (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (x : V_free ⊕ V_fix → ℝ) :
    x ⬝ᵥ (forceDensityMatrix T q *ᵥ x) =
      ∑ e : E, q e * (x (T.endNode e) - x (T.startNode e)) ^ 2 := by
  rw [forceDensityMatrix_eq_busSusceptanceMatrix,
    ElectricalNetwork.dotProduct_busSusceptanceMatrix_mulVec]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- Constant nodal coordinate vectors lie in the kernel of `forceDensityMatrix T q`. -/
theorem forceDensityMatrix_mulVec_const (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (c : ℝ) : forceDensityMatrix T q *ᵥ (fun _ ↦ c) = 0 := by
  rw [forceDensityMatrix_eq_busSusceptanceMatrix]
  exact ElectricalNetwork.busSusceptanceMatrix_mulVec_const T.startNode T.endNode q c

/-- Translating all nodal coordinates by a uniform constant `c` leaves `forceDensityMatrix T q *ᵥ x`
unchanged. -/
theorem forceDensityMatrix_mulVec_add_const (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (x : V_free ⊕ V_fix → ℝ) (c : ℝ) :
    forceDensityMatrix T q *ᵥ (fun n ↦ x n + c) = forceDensityMatrix T q *ᵥ x := by
  rw [forceDensityMatrix_eq_busSusceptanceMatrix]
  exact ElectricalNetwork.busSusceptanceMatrix_mulVec_add_const T.startNode T.endNode q x c

/-- Nodal loads `forceDensityMatrix T q *ᵥ x` sum to zero across all free and fixed nodes. -/
theorem sum_forceDensityMatrix_mulVec (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (x : V_free ⊕ V_fix → ℝ) :
    ∑ n : V_free ⊕ V_fix, (forceDensityMatrix T q *ᵥ x) n = 0 := by
  rw [forceDensityMatrix_eq_busSusceptanceMatrix]
  exact ElectricalNetwork.sum_busSusceptanceMatrix_mulVec T.startNode T.endNode q x

end ForceDensityMatrix

/-! ### 3. Block Partition Over Free and Fixed Nodes -/

section Blocks

variable {V_free V_fix E : Type*} [Fintype E]
  [DecidableEq V_free] [DecidableEq V_fix] [DecidableEq E]

/-- Free-node principal submatrix `Q_free` of `forceDensityMatrix T q`. -/
def Q_free (T : TrussTopology V_free V_fix E) (q : E → ℝ) : Matrix V_free V_free ℝ :=
  (forceDensityMatrix T q).toBlocks₁₁

/-- Definitional equation for `Q_free`. -/
theorem Q_free_def (T : TrussTopology V_free V_fix E) (q : E → ℝ) :
    Q_free T q = (forceDensityMatrix T q).toBlocks₁₁ := rfl

/-- Entrywise evaluation of `Q_free T q`. -/
@[simp, grind =]
theorem Q_free_apply (T : TrussTopology V_free V_fix E) (q : E → ℝ) (i j : V_free) :
    Q_free T q i j = forceDensityMatrix T q (Sum.inl i) (Sum.inl j) := rfl

/-- Free-to-fixed coupling block `Q_link` of `forceDensityMatrix T q`. -/
def Q_link (T : TrussTopology V_free V_fix E) (q : E → ℝ) : Matrix V_free V_fix ℝ :=
  (forceDensityMatrix T q).toBlocks₁₂

/-- Definitional equation for `Q_link`. -/
theorem Q_link_def (T : TrussTopology V_free V_fix E) (q : E → ℝ) :
    Q_link T q = (forceDensityMatrix T q).toBlocks₁₂ := rfl

/-- Entrywise evaluation of `Q_link T q`. -/
@[simp, grind =]
theorem Q_link_apply (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (i : V_free) (j : V_fix) :
    Q_link T q i j = forceDensityMatrix T q (Sum.inl i) (Sum.inr j) := rfl

/-- Fixed-node principal submatrix `Q_fix` of `forceDensityMatrix T q`. -/
def Q_fix (T : TrussTopology V_free V_fix E) (q : E → ℝ) : Matrix V_fix V_fix ℝ :=
  (forceDensityMatrix T q).toBlocks₂₂

/-- Definitional equation for `Q_fix`. -/
theorem Q_fix_def (T : TrussTopology V_free V_fix E) (q : E → ℝ) :
    Q_fix T q = (forceDensityMatrix T q).toBlocks₂₂ := rfl

/-- Entrywise evaluation of `Q_fix T q`. -/
@[simp, grind =]
theorem Q_fix_apply (T : TrussTopology V_free V_fix E) (q : E → ℝ) (i j : V_fix) :
    Q_fix T q i j = forceDensityMatrix T q (Sum.inr i) (Sum.inr j) := rfl

/-- By symmetry of `forceDensityMatrix T q`, its lower-left block equals `(Q_link T q)ᵀ`. -/
theorem toBlocks₂₁_forceDensityMatrix_eq_transpose
    (T : TrussTopology V_free V_fix E) (q : E → ℝ) :
    (forceDensityMatrix T q).toBlocks₂₁ = (Q_link T q)ᵀ := by
  ext i j
  exact ((isSymm_forceDensityMatrix T q).apply (Sum.inr i) (Sum.inl j)).symm

/-- Block decomposition of `forceDensityMatrix T q` into `Q_free`, `Q_link`, `(Q_link)ᵀ`, and
`Q_fix`. -/
theorem forceDensityMatrix_eq_fromBlocks (T : TrussTopology V_free V_fix E) (q : E → ℝ) :
    forceDensityMatrix T q =
      Matrix.fromBlocks (Q_free T q) (Q_link T q) (Q_link T q)ᵀ (Q_fix T q) := by
  rw [← toBlocks₂₁_forceDensityMatrix_eq_transpose, Q_free_def, Q_link_def, Q_fix_def,
    Matrix.fromBlocks_toBlocks]

/-- The free-node submatrix `Q_free T q` is symmetric. -/
theorem isSymm_Q_free (T : TrussTopology V_free V_fix E) (q : E → ℝ) :
    (Q_free T q).IsSymm := by
  ext i j
  exact (isSymm_forceDensityMatrix T q).apply (Sum.inl i) (Sum.inl j)

/-- The free-node submatrix `Q_free T q` is Hermitian. -/
theorem isHermitian_Q_free (T : TrussTopology V_free V_fix E) (q : E → ℝ) :
    (Q_free T q).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_Q_free T q)

/-- The fixed-node submatrix `Q_fix T q` is symmetric. -/
theorem isSymm_Q_fix (T : TrussTopology V_free V_fix E) (q : E → ℝ) :
    (Q_fix T q).IsSymm := by
  ext i j
  exact (isSymm_forceDensityMatrix T q).apply (Sum.inr i) (Sum.inr j)

/-- Scaling force densities scales `Q_free T q` linearly. -/
theorem Q_free_smul (T : TrussTopology V_free V_fix E) (c : ℝ) (q : E → ℝ) :
    Q_free T (c • q) = c • Q_free T q := by
  ext i j
  simp [forceDensityMatrix_smul]

/-- Scaling force densities scales `Q_link T q` linearly. -/
theorem Q_link_smul (T : TrussTopology V_free V_fix E) (c : ℝ) (q : E → ℝ) :
    Q_link T (c • q) = c • Q_link T q := by
  ext i j
  simp [forceDensityMatrix_smul]

/-- Scaling force densities scales `Q_fix T q` linearly. -/
theorem Q_fix_smul (T : TrussTopology V_free V_fix E) (c : ℝ) (q : E → ℝ) :
    Q_fix T (c • q) = c • Q_fix T q := by
  ext i j
  simp [forceDensityMatrix_smul]

/-- Quadratic form of `Q_free T q` evaluated by zero-padding `x_free` with `0` on `V_fix`. -/
theorem dotProduct_Q_free_mulVec [Fintype V_free] [Finite V_fix]
    (T : TrussTopology V_free V_fix E) (q : E → ℝ) (x_free : V_free → ℝ) :
    x_free ⬝ᵥ (Q_free T q *ᵥ x_free) =
      ∑ e : E,
        q e * (Sum.elim x_free 0 (T.endNode e) - Sum.elim x_free 0 (T.startNode e)) ^ 2 := by
  have := Fintype.ofFinite V_fix
  have hquad := dotProduct_forceDensityMatrix_mulVec T q (Sum.elim x_free 0)
  have hinl : Sum.elim x_free (0 : V_fix → ℝ) ∘ Sum.inl = x_free := rfl
  have hinr : Sum.elim x_free (0 : V_fix → ℝ) ∘ Sum.inr = 0 := rfl
  rw [forceDensityMatrix_eq_fromBlocks, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block,
    hinl, hinr, Matrix.mulVec_zero, add_zero, zero_dotProduct] at hquad
  have hinl2 :
      Sum.elim (Q_free T q *ᵥ x_free) ((Q_link T q)ᵀ *ᵥ x_free + Q_fix T q *ᵥ 0) ∘ Sum.inl =
        Q_free T q *ᵥ x_free := rfl
  rw [hinl2, add_zero] at hquad
  exact hquad

/-- When all member force densities are nonnegative, `Q_free T q` is positive semidefinite. -/
theorem posSemidef_Q_free [Finite V_free] [Finite V_fix]
    {T : TrussTopology V_free V_fix E} {q : E → ℝ} (hq : ∀ e, 0 ≤ q e) :
    (Q_free T q).PosSemidef :=
  (posSemidef_forceDensityMatrix hq).submatrix Sum.inl

end Blocks

/-! ### 4. Groundedness and Positive Definiteness of `Q_free` -/

section Grounded

/-- Simple graph on `V_free ⊕ V_fix` whose edges join distinct nodes connected by at least one
truss member of strictly positive force density. -/
def activeMemberGraph {V_free V_fix E : Type*} (T : TrussTopology V_free V_fix E)
    (q : E → ℝ) : SimpleGraph (V_free ⊕ V_fix) where
  Adj u v :=
    u ≠ v ∧ ∃ e, 0 < q e ∧
      ((T.startNode e = u ∧ T.endNode e = v) ∨ (T.startNode e = v ∧ T.endNode e = u))
  symm := ⟨by
    rintro u v ⟨hne, e, hq, h | h⟩
    · exact ⟨hne.symm, e, hq, Or.inr h⟩
    · exact ⟨hne.symm, e, hq, Or.inl h⟩⟩
  loopless := ⟨fun u ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `activeMemberGraph T q`. -/
@[simp, grind =]
theorem activeMemberGraph_adj {V_free V_fix E : Type*} (T : TrussTopology V_free V_fix E)
    (q : E → ℝ) (u v : V_free ⊕ V_fix) :
    (activeMemberGraph T q).Adj u v ↔
      u ≠ v ∧ ∃ e, 0 < q e ∧
        ((T.startNode e = u ∧ T.endNode e = v) ∨ (T.startNode e = v ∧ T.endNode e = u)) :=
  Iff.rfl

/-- A truss with force densities `q` is grounded if every free node is reachable in
`activeMemberGraph T q` from at least one fixed node. -/
def IsGrounded {V_free V_fix E : Type*} (T : TrussTopology V_free V_fix E)
    (q : E → ℝ) : Prop :=
  ∀ v : V_free, ∃ w : V_fix, (activeMemberGraph T q).Reachable (Sum.inl v) (Sum.inr w)

/-- Definitional characterization of `IsGrounded`. -/
theorem isGrounded_def {V_free V_fix E : Type*} (T : TrussTopology V_free V_fix E)
    (q : E → ℝ) :
    IsGrounded T q ↔
      ∀ v : V_free, ∃ w : V_fix, (activeMemberGraph T q).Reachable (Sum.inl v) (Sum.inr w) :=
  Iff.rfl

/-- Characterization of `IsGrounded` via reachability to fixed nodes in `activeMemberGraph T q`. -/
@[simp, grind =]
theorem isGrounded_iff {V_free V_fix E : Type*} (T : TrussTopology V_free V_fix E)
    (q : E → ℝ) :
    IsGrounded T q ↔
      ∀ v : V_free, ∃ w : V_fix, (activeMemberGraph T q).Reachable (Sum.inl v) (Sum.inr w) :=
  Iff.rfl

private lemma walk_const_of_adj_const {V : Type*} {G : SimpleGraph V} {y : V → ℝ}
    (hadj : ∀ u v, G.Adj u v → y u = y v) {u v : V} (p : G.Walk u v) : y u = y v := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

/-- When all member force densities are nonnegative and every free node is connected to a fixed
node via positive-density members, `Q_free T q` is positive definite. -/
theorem posDef_Q_free_of_isGrounded {V_free V_fix E : Type*}
    [Finite V_free] [Finite V_fix] [Fintype E]
    [DecidableEq V_free] [DecidableEq V_fix] [DecidableEq E]
    {T : TrussTopology V_free V_fix E} {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e) (hg : IsGrounded T q) :
    (Q_free T q).PosDef := by
  have := Fintype.ofFinite V_free
  have := Fintype.ofFinite V_fix
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_Q_free T q) fun x hx ↦ ?_
  rw [star_trivial]
  set y : V_free ⊕ V_fix → ℝ := Sum.elim x 0
  have hnonneg : ∀ e : E, 0 ≤ q e * (y (T.endNode e) - y (T.startNode e)) ^ 2 :=
    fun e ↦ mul_nonneg (hq e) (sq_nonneg _)
  have hle : 0 ≤ x ⬝ᵥ (Q_free T q *ᵥ x) := by
    rw [dotProduct_Q_free_mulVec]
    exact Finset.sum_nonneg fun e _ ↦ hnonneg e
  refine lt_of_le_of_ne hle (fun hzero ↦ hx ?_)
  have hsum : ∑ e : E, q e * (y (T.endNode e) - y (T.startNode e)) ^ 2 = 0 := by
    rw [← dotProduct_Q_free_mulVec, ← hzero]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ hnonneg e)] at hsum
  have hadj : ∀ u v, (activeMemberGraph T q).Adj u v → y u = y v := by
    rintro u v ⟨_, e, hqe, h⟩
    have hterm := mul_eq_zero.mp (hsum e (Finset.mem_univ e))
    have hsq : (y (T.endNode e) - y (T.startNode e)) ^ 2 = 0 :=
      hterm.resolve_left hqe.ne'
    have heq : y (T.endNode e) = y (T.startNode e) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact heq.symm
    · exact heq
  ext v
  obtain ⟨w, ⟨p⟩⟩ := hg v
  have hvw := walk_const_of_adj_const hadj p
  simpa [y] using hvw

/-- When all member force densities are nonnegative and every free node is connected to a fixed
node via positive-density members, `Q_free T q` is invertible. -/
theorem isUnit_Q_free_of_isGrounded {V_free V_fix E : Type*}
    [Fintype V_free] [Finite V_fix] [Fintype E]
    [DecidableEq V_free] [DecidableEq V_fix] [DecidableEq E]
    {T : TrussTopology V_free V_fix E} {q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e) (hg : IsGrounded T q) :
    IsUnit (Q_free T q) :=
  (posDef_Q_free_of_isGrounded hq hg).isUnit

end Grounded

/-! ### 5. Equilibrium, Free-Node Coordinate Recovery, and Affine Scaling Invariance -/

section Equilibrium

variable {V_free V_fix E : Type*} [Fintype V_free] [Fintype V_fix] [Fintype E]
  [DecidableEq V_free] [DecidableEq V_fix] [DecidableEq E]

/-- Full nodal equilibrium `forceDensityMatrix T q *ᵥ c = p` for nodal coordinates `c` and nodal
loads `p` (including support reactions). -/
def IsFullEquilibrium (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (c p : V_free ⊕ V_fix → ℝ) : Prop :=
  forceDensityMatrix T q *ᵥ c = p

/-- Definitional characterization of `IsFullEquilibrium`. -/
theorem isFullEquilibrium_def (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (c p : V_free ⊕ V_fix → ℝ) :
    IsFullEquilibrium T q c p ↔ forceDensityMatrix T q *ᵥ c = p := Iff.rfl

/-- Characterization of `IsFullEquilibrium` via matrix-vector multiplication. -/
@[simp, grind =]
theorem isFullEquilibrium_iff (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (c p : V_free ⊕ V_fix → ℝ) :
    IsFullEquilibrium T q c p ↔ forceDensityMatrix T q *ᵥ c = p := Iff.rfl

/-- Partitioned nodal equilibrium separating unloaded free nodes and reaction-loaded fixed nodes:
`Q_free T q *ᵥ c_free + Q_link T q *ᵥ c_fix = 0` and
`(Q_link T q)ᵀ *ᵥ c_free + Q_fix T q *ᵥ c_fix = p_fix`. -/
def IsPartitionedEquilibrium (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (c_free : V_free → ℝ) (c_fix p_fix : V_fix → ℝ) : Prop :=
  Q_free T q *ᵥ c_free + Q_link T q *ᵥ c_fix = 0 ∧
    (Q_link T q)ᵀ *ᵥ c_free + Q_fix T q *ᵥ c_fix = p_fix

/-- Definitional characterization of `IsPartitionedEquilibrium`. -/
theorem isPartitionedEquilibrium_def (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (c_free : V_free → ℝ) (c_fix p_fix : V_fix → ℝ) :
    IsPartitionedEquilibrium T q c_free c_fix p_fix ↔
      Q_free T q *ᵥ c_free + Q_link T q *ᵥ c_fix = 0 ∧
        (Q_link T q)ᵀ *ᵥ c_free + Q_fix T q *ᵥ c_fix = p_fix :=
  Iff.rfl

/-- Characterization of `IsPartitionedEquilibrium` via the two coupled block equations. -/
@[simp, grind =]
theorem isPartitionedEquilibrium_iff (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (c_free : V_free → ℝ) (c_fix p_fix : V_fix → ℝ) :
    IsPartitionedEquilibrium T q c_free c_fix p_fix ↔
      Q_free T q *ᵥ c_free + Q_link T q *ᵥ c_fix = 0 ∧
        (Q_link T q)ᵀ *ᵥ c_free + Q_fix T q *ᵥ c_fix = p_fix :=
  Iff.rfl

/-- Full nodal equilibrium on `Sum.elim c_free c_fix` with zero free-node load `Sum.elim 0 p_fix`
holds if and only if `IsPartitionedEquilibrium T q c_free c_fix p_fix` holds. -/
theorem isFullEquilibrium_sumElim_iff_isPartitionedEquilibrium
    (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (c_free : V_free → ℝ) (c_fix p_fix : V_fix → ℝ) :
    IsFullEquilibrium T q (Sum.elim c_free c_fix) (Sum.elim 0 p_fix) ↔
      IsPartitionedEquilibrium T q c_free c_fix p_fix := by
  rw [isFullEquilibrium_iff, isPartitionedEquilibrium_iff,
    forceDensityMatrix_eq_fromBlocks, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    refine ⟨funext fun v ↦ ?_, funext fun w ↦ ?_⟩
    · simpa using congrFun h (Sum.inl v)
    · simpa using congrFun h (Sum.inr w)
  · rintro ⟨h1, h2⟩
    ext (v | w) <;> simp [h1, h2]

/-- Unique equilibrium free-node coordinates `-(Q_free T q)⁻¹ *ᵥ (Q_link T q *ᵥ c_fix)` induced
by fixed-node coordinates `c_fix` and force densities `q`. -/
noncomputable def freeCoords (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (c_fix : V_fix → ℝ) : V_free → ℝ :=
  -(Q_free T q)⁻¹ *ᵥ (Q_link T q *ᵥ c_fix)

/-- Definitional equation for `freeCoords`. -/
theorem freeCoords_def (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (c_fix : V_fix → ℝ) :
    freeCoords T q c_fix = -(Q_free T q)⁻¹ *ᵥ (Q_link T q *ᵥ c_fix) := rfl

/-- Fixed-node reaction loads `(Q_link T q)ᵀ *ᵥ c_free + Q_fix T q *ᵥ c_fix` induced by free- and
fixed-node coordinates. -/
def reactionLoads (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (c_free : V_free → ℝ) (c_fix : V_fix → ℝ) : V_fix → ℝ :=
  (Q_link T q)ᵀ *ᵥ c_free + Q_fix T q *ᵥ c_fix

/-- Definitional equation for `reactionLoads`. -/
theorem reactionLoads_def (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (c_free : V_free → ℝ) (c_fix : V_fix → ℝ) :
    reactionLoads T q c_free c_fix = (Q_link T q)ᵀ *ᵥ c_free + Q_fix T q *ᵥ c_fix := rfl

/-- When `Q_free T q` is invertible, `freeCoords T q c_fix` solves the free-node equilibrium
equation `Q_free T q *ᵥ c_free + Q_link T q *ᵥ c_fix = 0`. -/
theorem freeCoords_spec {T : TrussTopology V_free V_fix E} {q : E → ℝ}
    (hQ : IsUnit (Q_free T q)) (c_fix : V_fix → ℝ) :
    Q_free T q *ᵥ freeCoords T q c_fix + Q_link T q *ᵥ c_fix = 0 := by
  rw [freeCoords_def, Matrix.neg_mulVec, Matrix.mulVec_neg, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (Q_free T q)).mp hQ),
    one_mulVec, neg_add_cancel]

/-- Uniqueness of equilibrium free-node coordinates: when `Q_free T q` is invertible, any
`c_free` solving `Q_free T q *ᵥ c_free + Q_link T q *ᵥ c_fix = 0` equals `freeCoords T q c_fix`. -/
theorem freeCoords_eq_of_mulVec_add_eq_zero {T : TrussTopology V_free V_fix E} {q : E → ℝ}
    (hQ : IsUnit (Q_free T q)) {c_free : V_free → ℝ} {c_fix : V_fix → ℝ}
    (h : Q_free T q *ᵥ c_free + Q_link T q *ᵥ c_fix = 0) :
    c_free = freeCoords T q c_fix := by
  have hmul : Q_free T q *ᵥ c_free = -(Q_link T q *ᵥ c_fix) := eq_neg_of_add_eq_zero_left h
  calc
    c_free = 1 *ᵥ c_free := (one_mulVec c_free).symm
    _ = ((Q_free T q)⁻¹ * Q_free T q) *ᵥ c_free := by
      rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det (Q_free T q)).mp hQ)]
    _ = (Q_free T q)⁻¹ *ᵥ (Q_free T q *ᵥ c_free) := (mulVec_mulVec _ _ _).symm
    _ = freeCoords T q c_fix := by
      rw [hmul, freeCoords_def, Matrix.mulVec_neg, Matrix.neg_mulVec]

/-- When `Q_free T q` is invertible, `freeCoords T q c_fix` and `reactionLoads` satisfy
partitioned nodal equilibrium. -/
theorem isPartitionedEquilibrium_freeCoords {T : TrussTopology V_free V_fix E} {q : E → ℝ}
    (hQ : IsUnit (Q_free T q)) (c_fix : V_fix → ℝ) :
    IsPartitionedEquilibrium T q (freeCoords T q c_fix) c_fix
      (reactionLoads T q (freeCoords T q c_fix) c_fix) :=
  ⟨freeCoords_spec hQ c_fix, rfl⟩

private lemma inv_smul_eq_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {α : ℝ} (hα : α ≠ 0) :
    (α • A)⁻¹ = α⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · let _ : Invertible α := invertibleOfNonzero hα
    simpa [invOf_eq_inv] using Matrix.inv_smul A α hA
  · have hαA : ¬ IsUnit (α • A).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff]
      rintro ⟨_, hdet⟩
      exact hA hdet
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hαA,
      Matrix.nonsing_inv_apply_not_isUnit _ hA, smul_zero]

/-- Scaling all member force densities by a nonzero factor `α` leaves the equilibrium free-node
coordinates `freeCoords` unchanged. -/
theorem freeCoords_smul_q (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (c_fix : V_fix → ℝ) {α : ℝ} (hα : α ≠ 0) :
    freeCoords T (α • q) c_fix = freeCoords T q c_fix := by
  rw [freeCoords_def, freeCoords_def, Q_free_smul, Q_link_smul,
    inv_smul_eq_of_ne_zero (Q_free T q) hα, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hα, one_smul,
    Matrix.neg_mulVec]

/-- Partitioned nodal equilibrium is invariant under uniform scaling of nodal coordinates and
reaction loads by `α` without changing member force densities. -/
theorem isPartitionedEquilibrium_scale {T : TrussTopology V_free V_fix E} {q : E → ℝ}
    {c_free : V_free → ℝ} {c_fix p_fix : V_fix → ℝ}
    (h : IsPartitionedEquilibrium T q c_free c_fix p_fix) (α : ℝ) :
    IsPartitionedEquilibrium T q (α • c_free) (α • c_fix) (α • p_fix) := by
  rw [isPartitionedEquilibrium_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · rw [mulVec_smul, mulVec_smul, ← smul_add, h.1, smul_zero]
  · rw [mulVec_smul, mulVec_smul, ← smul_add, h.2]

/-- Partitioned nodal equilibrium is invariant under affine coordinate transformations
`c ↦ α * c + β` (scaling by `α` and translating by `β`), scaling reaction loads by `α`
without changing member force densities. -/
theorem isPartitionedEquilibrium_affine {T : TrussTopology V_free V_fix E} {q : E → ℝ}
    {c_free : V_free → ℝ} {c_fix p_fix : V_fix → ℝ}
    (h : IsPartitionedEquilibrium T q c_free c_fix p_fix) (α β : ℝ) :
    IsPartitionedEquilibrium T q (fun v ↦ α * c_free v + β) (fun w ↦ α * c_fix w + β)
      (α • p_fix) := by
  rw [← isFullEquilibrium_sumElim_iff_isPartitionedEquilibrium, isFullEquilibrium_iff] at h ⊢
  have helim :
      Sum.elim (fun v ↦ α * c_free v + β) (fun w ↦ α * c_fix w + β) =
        fun n ↦ (α • Sum.elim c_free c_fix) n + β := by
    ext (v | w) <;> rfl
  rw [helim, forceDensityMatrix_mulVec_add_const, mulVec_smul, h]
  ext (v | w) <;> simp

/-- Scaling fixed-node coordinates by `α` scales the equilibrium free-node coordinates `freeCoords`
by `α`. -/
theorem freeCoords_scale (T : TrussTopology V_free V_fix E) (q : E → ℝ)
    (c_fix : V_fix → ℝ) (α : ℝ) :
    freeCoords T q (α • c_fix) = α • freeCoords T q c_fix := by
  rw [freeCoords_def, freeCoords_def, mulVec_smul, mulVec_smul]

/-- When `Q_free T q` is invertible, transforming fixed-node coordinates by an affine map
`w ↦ α * c_fix w + β` transforms the equilibrium free-node coordinates by `v ↦ α * c_free v + β`.
-/
theorem freeCoords_affine {T : TrussTopology V_free V_fix E} {q : E → ℝ}
    (hQ : IsUnit (Q_free T q)) (c_fix : V_fix → ℝ) (α β : ℝ) :
    freeCoords T q (fun w ↦ α * c_fix w + β) = fun v ↦ α * freeCoords T q c_fix v + β :=
  (freeCoords_eq_of_mulVec_add_eq_zero hQ
    (isPartitionedEquilibrium_affine (isPartitionedEquilibrium_freeCoords hQ c_fix) α β).1).symm

/-- When `Q_free T q` is invertible, transforming fixed-node coordinates by an affine map
`w ↦ α * c_fix w + β` scales the equilibrium fixed-node reaction loads by `α` (and leaves them
invariant under uniform translation `β`). -/
theorem reactionLoads_affine {T : TrussTopology V_free V_fix E} {q : E → ℝ}
    (hQ : IsUnit (Q_free T q)) (c_fix : V_fix → ℝ) (α β : ℝ) :
    reactionLoads T q (freeCoords T q (fun w ↦ α * c_fix w + β)) (fun w ↦ α * c_fix w + β) =
      α • reactionLoads T q (freeCoords T q c_fix) c_fix := by
  rw [freeCoords_affine hQ c_fix α β]
  exact (isPartitionedEquilibrium_affine (isPartitionedEquilibrium_freeCoords hQ c_fix) α β).2

end Equilibrium

/-! ### 6. Concrete Grounded V-Truss Witness -/

section Witness

/-- Concrete symmetric two-member V-truss with one free node and two fixed support nodes,
verifying joint satisfiability of physicality, distinct endpoints, groundedness, positive
definiteness of `Q_free`, and midpoint equilibrium recovery under equal force densities. -/
theorem twoMemberVTruss_grounded_witness (c_fix : Fin 2 → ℝ) :
    let T : TrussTopology Unit (Fin 2) (Fin 2) :=
      { startNode := fun _ ↦ Sum.inl ()
        endNode := fun e ↦ Sum.inr e
        youngModulus := 210
        refStress := 1 }
    let q : Fin 2 → ℝ := fun _ ↦ 1
    T.IsPhysical ∧ T.HasDistinctEndpoints ∧ IsGrounded T q ∧
      (Q_free T q).PosDef ∧ IsUnit (Q_free T q) ∧
      freeCoords T q c_fix () = (c_fix 0 + c_fix 1) / 2 := by
  intro T q
  have hphys : T.IsPhysical := by simp [T]
  have hdist : T.HasDistinctEndpoints := by intro e; simp [T]
  have hground : IsGrounded T q := by
    intro v
    refine ⟨0, SimpleGraph.Adj.reachable ?_⟩
    simp [activeMemberGraph_adj, T, q]
  have hq : ∀ e : Fin 2, 0 ≤ q e := fun _ ↦ zero_le_one
  have hpos : (Q_free T q).PosDef := posDef_Q_free_of_isGrounded hq hground
  have hunit : IsUnit (Q_free T q) := isUnit_Q_free_of_isGrounded hq hground
  have hQfree : Q_free T q = Matrix.of fun _ _ : Unit ↦ (2 : ℝ) := by
    ext i j
    simp [Q_free_apply, forceDensityMatrix_def, incidenceMatrix_apply, T, q, Matrix.mul_apply]
  have hQlink : Q_link T q = Matrix.of fun (_ : Unit) (_ : Fin 2) ↦ (-1 : ℝ) := by
    ext i j
    fin_cases j <;>
      simp [Q_link_apply, forceDensityMatrix_def, incidenceMatrix_apply, T, q, Matrix.mul_apply]
  have hinv : (Q_free T q)⁻¹ = Matrix.of fun _ _ : Unit ↦ (2 : ℝ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rw [hQfree, Matrix.mul_apply, Fintype.sum_unique]
    simp
  have hfree : freeCoords T q c_fix () = (c_fix 0 + c_fix 1) / 2 := by
    rw [freeCoords_def, Matrix.neg_mulVec, hinv, hQlink]
    simp [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  exact ⟨hphys, hdist, hground, hpos, hunit, hfree⟩

end Witness

end Papers.arxiv_2307_16473
