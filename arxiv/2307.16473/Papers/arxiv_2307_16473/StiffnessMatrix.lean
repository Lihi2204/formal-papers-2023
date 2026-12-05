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

public import Papers.arxiv_2307_16473.ComplianceAndEnergy

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Way Node Partition, Kinematic Compatibility, and Global Stiffness Matrix

Formalization of the 2D linear-elastic pin-jointed truss stiffness formulation from Section 3
(Step 3) of `FDM.tex` (`arXiv:2307.16473`).

## Main declarations

- `Papers.arxiv_2307_16473.kinToNode`, `Papers.arxiv_2307_16473.kinToNode_injective`,
  `Papers.arxiv_2307_16473.extendDisp`: embedding of unconstrained kinematic nodes
  `V_free ⊕ V_load` (unloaded free nodes plus loaded nodes whose locations are fixed during
  optimization) into `V_free ⊕ (V_load ⊕ V_supp)`, and zero-extension of nodal displacements across
  fixed supports `V_supp`.
- `Papers.arxiv_2307_16473.memberDirCos`, `Papers.arxiv_2307_16473.memberDirCos_sq_add_sq`:
  member direction cosines `(cos θ, sin θ)` and unit-norm identity.
- `Papers.arxiv_2307_16473.compatMatrix`, `Papers.arxiv_2307_16473.compatMatrix_mulVec_apply`:
  kinematic compatibility matrix `B` mapping 2D kinematic nodal displacements to member axial
  elongations.
- `Papers.arxiv_2307_16473.axialStiffness`, `Papers.arxiv_2307_16473.stiffnessMatrix`,
  `Papers.arxiv_2307_16473.isSymm_stiffnessMatrix`,
  `Papers.arxiv_2307_16473.dotProduct_stiffnessMatrix_mulVec`,
  `Papers.arxiv_2307_16473.posSemidef_stiffnessMatrix`,
  `Papers.arxiv_2307_16473.posDef_stiffnessMatrix`,
  `Papers.arxiv_2307_16473.isUnit_stiffnessMatrix`: linear-elastic member axial stiffnesses,
  symmetric positive-semidefinite global stiffness matrix `K = Bᵀ * diag(k) * B`, and positive
  definiteness / invertibility under kinematic stability (`Function.Injective compatMatrix.mulVec`).

## Source correspondence

Formalizes Step 3 of the four-step recalculation procedure in Section 3 of
`FDM.tex` (`arXiv:2307.16473`).

## Formalization Notes

None in this module (see `Papers.arxiv_2307_16473.StiffnessRecalculation` and
`Papers.arxiv_2307_16473.DeterminateScalingAndWitnesses` for Step 4 and scaling discrepancies).
-/

@[expose] public section

namespace Papers.arxiv_2307_16473

open Matrix

/-! ### 1. Three-Way Node Partition and Displacement Extension -/

section NodePartition

variable {V_free V_load V_supp : Type*}

/-- Canonical embedding of kinematic nodes `V_free ⊕ V_load` (where nodal displacements are
unconstrained) into the full node set `V_free ⊕ (V_load ⊕ V_supp)`. -/
def kinToNode : V_free ⊕ V_load → V_free ⊕ (V_load ⊕ V_supp)
  | Sum.inl v => Sum.inl v
  | Sum.inr w => Sum.inr (Sum.inl w)

/-- Definitional equation for `kinToNode`. -/
theorem kinToNode_def (vk : V_free ⊕ V_load) :
    (kinToNode vk : V_free ⊕ (V_load ⊕ V_supp)) = match vk with
      | Sum.inl v => Sum.inl v
      | Sum.inr w => Sum.inr (Sum.inl w) := rfl

/-- Evaluation of `kinToNode` on a free node `Sum.inl v`. -/
@[simp, grind =]
theorem kinToNode_inl (v : V_free) :
    (kinToNode (Sum.inl v) : V_free ⊕ (V_load ⊕ V_supp)) = Sum.inl v := rfl

/-- Evaluation of `kinToNode` on a loaded fixed-location node `Sum.inr w`. -/
@[simp, grind =]
theorem kinToNode_inr (w : V_load) :
    (kinToNode (Sum.inr w) : V_free ⊕ (V_load ⊕ V_supp)) = Sum.inr (Sum.inl w) := rfl

/-- The kinematic-node embedding `kinToNode` is injective. -/
theorem kinToNode_injective :
    Function.Injective (kinToNode : V_free ⊕ V_load → V_free ⊕ (V_load ⊕ V_supp)) := by
  rintro (v₁ | w₁) (v₂ | w₂) h <;> simp_all

/-- Zero-extension of a 2D kinematic nodal displacement vector `u : (V_free ⊕ V_load) × Fin 2 → ℝ`
to all nodes `V_free ⊕ (V_load ⊕ V_supp)`, vanishing on the fixed supports `V_supp`. -/
def extendDisp (u : (V_free ⊕ V_load) × Fin 2 → ℝ) :
    (V_free ⊕ (V_load ⊕ V_supp)) × Fin 2 → ℝ
  | (Sum.inl v, d) => u (Sum.inl v, d)
  | (Sum.inr (Sum.inl w), d) => u (Sum.inr w, d)
  | (Sum.inr (Sum.inr _), _) => 0

/-- Definitional equation for `extendDisp`. -/
theorem extendDisp_def (u : (V_free ⊕ V_load) × Fin 2 → ℝ) :
    (extendDisp (V_supp := V_supp) u) = fun p ↦ match p with
      | (Sum.inl v, d) => u (Sum.inl v, d)
      | (Sum.inr (Sum.inl w), d) => u (Sum.inr w, d)
      | (Sum.inr (Sum.inr _), _) => 0 := rfl

/-- Evaluation of `extendDisp` at a free node `Sum.inl v`. -/
@[simp, grind =]
theorem extendDisp_inl (u : (V_free ⊕ V_load) × Fin 2 → ℝ) (v : V_free) (d : Fin 2) :
    (extendDisp (V_supp := V_supp) u) (Sum.inl v, d) = u (Sum.inl v, d) := rfl

/-- Evaluation of `extendDisp` at a loaded node `Sum.inr (Sum.inl w)`. -/
@[simp, grind =]
theorem extendDisp_inr_inl (u : (V_free ⊕ V_load) × Fin 2 → ℝ) (w : V_load) (d : Fin 2) :
    (extendDisp (V_supp := V_supp) u) (Sum.inr (Sum.inl w), d) = u (Sum.inr w, d) := rfl

/-- Evaluation of `extendDisp` at a supported node `Sum.inr (Sum.inr s)`, which vanishes. -/
@[simp, grind =]
theorem extendDisp_inr_inr (u : (V_free ⊕ V_load) × Fin 2 → ℝ) (s : V_supp) (d : Fin 2) :
    (extendDisp (V_supp := V_supp) u) (Sum.inr (Sum.inr s), d) = 0 := rfl

/-- Evaluation of `extendDisp u` along `kinToNode vk`. -/
@[simp, grind =]
theorem extendDisp_kinToNode (u : (V_free ⊕ V_load) × Fin 2 → ℝ)
    (vk : V_free ⊕ V_load) (d : Fin 2) :
    (extendDisp (V_supp := V_supp) u) (kinToNode vk, d) = u (vk, d) := by
  rcases vk with v | w <;> rfl

/-- Scalar multiplication commutes with `extendDisp`. -/
theorem extendDisp_smul (c : ℝ) (u : (V_free ⊕ V_load) × Fin 2 → ℝ) :
    (extendDisp (V_supp := V_supp) (c • u)) = c • extendDisp u := by
  ext ⟨v | (w | s), d⟩ <;> simp

end NodePartition

/-! ### 2. 2D Truss Kinematic Compatibility and Global Stiffness Matrix -/

section StiffnessMatrix

variable {V_free V_load V_supp E : Type*}

/-- Direction cosine of member `e` along coordinate axis `d : Fin 2` (`d = 0` for `x`, `d = 1` for
`y`). -/
noncomputable def memberDirCos (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (e : E) (d : Fin 2) : ℝ :=
  if d = 0 then memberDx T x e / memberLength T x y e
  else memberDy T y e / memberLength T x y e

/-- Definitional equation for `memberDirCos`. -/
theorem memberDirCos_def (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (e : E) (d : Fin 2) :
    memberDirCos T x y e d =
      if d = 0 then memberDx T x e / memberLength T x y e
      else memberDy T y e / memberLength T x y e := rfl

/-- Evaluation of `memberDirCos` for the horizontal (`x`) coordinate `d = 0`. -/
@[simp, grind =]
theorem memberDirCos_zero (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (e : E) :
    memberDirCos T x y e 0 = memberDx T x e / memberLength T x y e := rfl

/-- Evaluation of `memberDirCos` for the vertical (`y`) coordinate `d = 1`. -/
@[simp, grind =]
theorem memberDirCos_one (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (e : E) :
    memberDirCos T x y e 1 = memberDy T y e / memberLength T x y e := rfl

/-- The direction cosines of any positive-length member satisfy `cos² θ + sin² θ = 1`. -/
theorem memberDirCos_sq_add_sq {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {e : E} (hL : 0 < memberLength T x y e) :
    memberDirCos T x y e 0 ^ 2 + memberDirCos T x y e 1 ^ 2 = 1 := by
  simp only [memberDirCos_zero, memberDirCos_one]
  have hsq : memberDx T x e ^ 2 + memberDy T y e ^ 2 = memberLength T x y e ^ 2 := by
    rw [memberLength_sq, memberLengthSq_apply]
  have hLne : memberLength T x y e ≠ 0 := hL.ne'
  calc
    (memberDx T x e / memberLength T x y e) ^ 2 + (memberDy T y e / memberLength T x y e) ^ 2
        = (memberDx T x e ^ 2 + memberDy T y e ^ 2) / memberLength T x y e ^ 2 := by ring
    _ = memberLength T x y e ^ 2 / memberLength T x y e ^ 2 := by rw [hsq]
    _ = 1 := div_self (pow_ne_zero 2 hLne)

/-- Kinematic compatibility matrix `B` mapping 2D kinematic nodal displacements `u` to member
axial elongations `(B *ᵥ u) e`. -/
noncomputable def compatMatrix [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) :
    Matrix E ((V_free ⊕ V_load) × Fin 2) ℝ :=
  Matrix.of fun e (vk, d) ↦
    ((if T.endNode e = kinToNode vk then (1 : ℝ) else 0) -
      (if T.startNode e = kinToNode vk then 1 else 0)) * memberDirCos T x y e d

/-- Definitional equation for `compatMatrix`. -/
theorem compatMatrix_def [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) :
    compatMatrix T x y =
      Matrix.of fun e (vk, d) ↦
        ((if T.endNode e = kinToNode vk then (1 : ℝ) else 0) -
          (if T.startNode e = kinToNode vk then 1 else 0)) * memberDirCos T x y e d := rfl

/-- Entrywise evaluation of `compatMatrix`. -/
@[simp, grind =]
theorem compatMatrix_apply [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (e : E) (vk : V_free ⊕ V_load) (d : Fin 2) :
    compatMatrix T x y e (vk, d) =
      ((if T.endNode e = kinToNode vk then (1 : ℝ) else 0) -
        (if T.startNode e = kinToNode vk then 1 else 0)) * memberDirCos T x y e d := rfl

private lemma sum_kinToNode_ite_mul [Fintype V_free] [Fintype V_load]
    [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp]
    (n : V_free ⊕ (V_load ⊕ V_supp)) (u : (V_free ⊕ V_load) × Fin 2 → ℝ) (d : Fin 2) :
    (∑ vk : V_free ⊕ V_load,
      (if n = (kinToNode vk : V_free ⊕ (V_load ⊕ V_supp)) then (1 : ℝ) else 0) * u (vk, d)) =
      (extendDisp (V_supp := V_supp) u) (n, d) := by
  rcases n with v | (w | s)
  · simp [Fintype.sum_sum_type]
  · simp [Fintype.sum_sum_type]
  · simp [Fintype.sum_sum_type]

private lemma compatMatrix_mulVec_coord [Fintype V_free] [Fintype V_load]
    [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ)
    (u : (V_free ⊕ V_load) × Fin 2 → ℝ) (e : E) (d : Fin 2) :
    (∑ vk : V_free ⊕ V_load, compatMatrix T x y e (vk, d) * u (vk, d)) =
      memberDirCos T x y e d *
        ((extendDisp (V_supp := V_supp) u) (T.endNode e, d) -
          (extendDisp (V_supp := V_supp) u) (T.startNode e, d)) := by
  simp only [compatMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 :
      (∑ vk : V_free ⊕ V_load,
        ((if T.endNode e = kinToNode vk then (1 : ℝ) else 0) * memberDirCos T x y e d) *
          u (vk, d)) =
        memberDirCos T x y e d * (extendDisp (V_supp := V_supp) u) (T.endNode e, d) := by
    rw [← sum_kinToNode_ite_mul (V_supp := V_supp) (T.endNode e) u d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun vk _ ↦ ?_
    ring
  have h2 :
      (∑ vk : V_free ⊕ V_load,
        ((if T.startNode e = kinToNode vk then (1 : ℝ) else 0) * memberDirCos T x y e d) *
          u (vk, d)) =
        memberDirCos T x y e d * (extendDisp (V_supp := V_supp) u) (T.startNode e, d) := by
    rw [← sum_kinToNode_ite_mul (V_supp := V_supp) (T.startNode e) u d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun vk _ ↦ ?_
    ring
  rw [h1, h2, mul_sub]

/-- Action of `compatMatrix T x y` on a kinematic displacement vector `u`, computing the axial
elongation of member `e` via direction cosines and endpoint displacement differences. -/
theorem compatMatrix_mulVec_apply [Fintype V_free] [Fintype V_load]
    [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ)
    (u : (V_free ⊕ V_load) × Fin 2 → ℝ) (e : E) :
    (compatMatrix T x y *ᵥ u) e =
      memberDirCos T x y e 0 *
        ((extendDisp (V_supp := V_supp) u) (T.endNode e, 0) -
          (extendDisp (V_supp := V_supp) u) (T.startNode e, 0)) +
      memberDirCos T x y e 1 *
        ((extendDisp (V_supp := V_supp) u) (T.endNode e, 1) -
          (extendDisp (V_supp := V_supp) u) (T.startNode e, 1)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Fin.sum_univ_two,
    compatMatrix_mulVec_coord, compatMatrix_mulVec_coord]

/-- Linear-elastic axial stiffness `E * A_e / L_e` of member `e`. -/
noncomputable def axialStiffness (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ) (e : E) : ℝ :=
  T.youngModulus * memberArea T x y q e / memberLength T x y e

/-- Definitional equation for `axialStiffness`. -/
theorem axialStiffness_def (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ) (e : E) :
    axialStiffness T x y q e = T.youngModulus * memberArea T x y q e / memberLength T x y e := rfl

/-- Evaluation of `axialStiffness`. -/
@[simp, grind =]
theorem axialStiffness_apply (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ) (e : E) :
    axialStiffness T x y q e = T.youngModulus * memberArea T x y q e / memberLength T x y e := rfl

/-- Nonnegativity of `axialStiffness` for nonnegative Young's modulus and reference stress. -/
theorem axialStiffness_nonneg {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ) (e : E)
    (hE : 0 ≤ T.youngModulus) (hσ : 0 ≤ T.refStress) :
    0 ≤ axialStiffness T x y q e := by
  rw [axialStiffness_apply]
  exact div_nonneg (mul_nonneg hE (memberArea_nonneg x y q e hσ)) (memberLength_nonneg T x y e)

/-- For any positive-length member, `axialStiffness` simplifies to `E * |q e| / refStress`. -/
theorem axialStiffness_eq_of_length_pos {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} (q : E → ℝ) {e : E}
    (hL : 0 < memberLength T x y e) :
    axialStiffness T x y q e = T.youngModulus * |q e| / T.refStress := by
  rw [axialStiffness_apply, memberArea_apply]
  have hLne : memberLength T x y e ≠ 0 := hL.ne'
  field_simp [hLne]

/-- Scaling force densities by `c ≥ 0` scales `axialStiffness` by `c`. -/
theorem axialStiffness_smul_q (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ) {c : ℝ} (hc : 0 ≤ c) (e : E) :
    axialStiffness T x y (c • q) e = c * axialStiffness T x y q e := by
  simp only [axialStiffness_apply, memberArea_apply, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg hc]
  ring

/-- Global 2D truss stiffness matrix `K = Bᵀ * diag(k) * B` in global coordinates after
incorporating fixed-support boundary conditions on `V_supp`. -/
noncomputable def stiffnessMatrix [Fintype E]
    [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp] [DecidableEq E]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ) :
    Matrix ((V_free ⊕ V_load) × Fin 2) ((V_free ⊕ V_load) × Fin 2) ℝ :=
  (compatMatrix T x y)ᵀ * Matrix.diagonal (axialStiffness T x y q) * compatMatrix T x y

/-- Definitional equation for `stiffnessMatrix`. -/
theorem stiffnessMatrix_def [Fintype E]
    [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp] [DecidableEq E]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ) :
    stiffnessMatrix T x y q =
      (compatMatrix T x y)ᵀ * Matrix.diagonal (axialStiffness T x y q) * compatMatrix T x y := rfl

/-- Factoring `stiffnessMatrix T x y q *ᵥ u` as `(compatMatrix T x y)ᵀ *ᵥ (k * (B *ᵥ u))`. -/
theorem stiffnessMatrix_mulVec_eq_compat_mulVec [Fintype V_free] [Fintype V_load] [Fintype E]
    [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp] [DecidableEq E]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (u : (V_free ⊕ V_load) × Fin 2 → ℝ) :
    stiffnessMatrix T x y q *ᵥ u =
      (compatMatrix T x y)ᵀ *ᵥ
        (fun e ↦ axialStiffness T x y q e * (compatMatrix T x y *ᵥ u) e) := by
  have hdiag : (fun e ↦ axialStiffness T x y q e * (compatMatrix T x y *ᵥ u) e) =
      Matrix.diagonal (axialStiffness T x y q) *ᵥ (compatMatrix T x y *ᵥ u) := by
    ext e
    rw [Matrix.mulVec_diagonal]
  rw [hdiag, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, stiffnessMatrix_def]

/-- Scaling force densities by `c ≥ 0` scales `stiffnessMatrix T x y q` by `c`. -/
theorem stiffnessMatrix_smul_q [Fintype E]
    [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp] [DecidableEq E]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    stiffnessMatrix T x y (c • q) = c • stiffnessMatrix T x y q := by
  have hdiag : Matrix.diagonal (axialStiffness T x y (c • q)) =
      c • Matrix.diagonal (axialStiffness T x y q) := by
    rw [← Matrix.diagonal_smul]
    congr 1
    ext e
    exact axialStiffness_smul_q T x y q hc e
  rw [stiffnessMatrix_def, stiffnessMatrix_def, hdiag, Matrix.mul_smul, Matrix.smul_mul]

/-- The global stiffness matrix `stiffnessMatrix T x y q` is symmetric. -/
theorem isSymm_stiffnessMatrix [Fintype E]
    [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp] [DecidableEq E]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ) :
    (stiffnessMatrix T x y q).IsSymm := by
  rw [stiffnessMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The global stiffness matrix `stiffnessMatrix T x y q` is Hermitian. -/
theorem isHermitian_stiffnessMatrix [Fintype E]
    [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp] [DecidableEq E]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ) :
    (stiffnessMatrix T x y q).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_stiffnessMatrix T x y q)

/-- Quadratic elastic strain energy identity: `u ⬝ᵥ (stiffnessMatrix T x y q *ᵥ u)` equals
`∑ e, axialStiffness T x y q e * (compatMatrix T x y *ᵥ u) e ^ 2`. -/
theorem dotProduct_stiffnessMatrix_mulVec [Fintype V_free] [Fintype V_load] [Fintype E]
    [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp] [DecidableEq E]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (u : (V_free ⊕ V_load) × Fin 2 → ℝ) :
    u ⬝ᵥ (stiffnessMatrix T x y q *ᵥ u) =
      ∑ e : E, axialStiffness T x y q e * (compatMatrix T x y *ᵥ u) e ^ 2 := by
  rw [stiffnessMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- When Young's modulus and reference stress are nonnegative, `stiffnessMatrix T x y q` is
positive semidefinite. -/
theorem posSemidef_stiffnessMatrix [Finite V_free] [Finite V_load] [Fintype E]
    [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp] [DecidableEq E]
    {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (hE : 0 ≤ T.youngModulus) (hσ : 0 ≤ T.refStress) :
    (stiffnessMatrix T x y q).PosSemidef := by
  let _ := Fintype.ofFinite V_free
  let _ := Fintype.ofFinite V_load
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_stiffnessMatrix T x y q) fun u ↦ ?_
  rw [star_trivial, dotProduct_stiffnessMatrix_mulVec]
  exact Finset.sum_nonneg fun e _ ↦
    mul_nonneg (axialStiffness_nonneg x y q e hE hσ) (sq_nonneg _)

/-- When `T.IsPhysical`, all members have nonzero force density `q e ≠ 0` and positive length,
and `compatMatrix T x y` has trivial kernel (kinematic stability), `stiffnessMatrix T x y q` is
positive definite. -/
theorem posDef_stiffnessMatrix [Fintype V_free] [Fintype V_load] [Fintype E]
    [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp] [DecidableEq E]
    {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {q : E → ℝ}
    (hT : T.IsPhysical) (hq : ∀ e, q e ≠ 0) (hL : ∀ e, 0 < memberLength T x y e)
    (hinj : Function.Injective (compatMatrix T x y).mulVec) :
    (stiffnessMatrix T x y q).PosDef := by
  rw [TrussTopology.isPhysical_iff] at hT
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_stiffnessMatrix T x y q) fun u hu ↦ ?_
  rw [star_trivial, dotProduct_stiffnessMatrix_mulVec]
  have hBu_ne : compatMatrix T x y *ᵥ u ≠ 0 := by
    intro hzero
    exact hu (hinj (hzero.trans (Matrix.mulVec_zero (compatMatrix T x y)).symm))
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E, (compatMatrix T x y *ᵥ u) e₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hBu_ne (funext hall)
  refine Finset.sum_pos' (fun e _ ↦
    mul_nonneg (axialStiffness_nonneg x y q e hT.1.le hT.2.le) (sq_nonneg _))
    ⟨e₀, Finset.mem_univ e₀, ?_⟩
  rw [axialStiffness_eq_of_length_pos q (hL e₀)]
  have hE : 0 < T.youngModulus := hT.1
  have hσ : 0 < T.refStress := hT.2
  have hq0 : 0 < |q e₀| := abs_pos.mpr (hq e₀)
  have hsq : 0 < (compatMatrix T x y *ᵥ u) e₀ ^ 2 := sq_pos_of_ne_zero he₀
  positivity

/-- Under physicality, nonzero force densities, positive member lengths, and kinematic stability,
`stiffnessMatrix T x y q` is invertible. -/
theorem isUnit_stiffnessMatrix [Fintype V_free] [Fintype V_load] [Fintype E]
    [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp] [DecidableEq E]
    {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {q : E → ℝ}
    (hT : T.IsPhysical) (hq : ∀ e, q e ≠ 0) (hL : ∀ e, 0 < memberLength T x y e)
    (hinj : Function.Injective (compatMatrix T x y).mulVec) :
    IsUnit (stiffnessMatrix T x y q) :=
  (posDef_stiffnessMatrix hT hq hL hinj).isUnit

end StiffnessMatrix

end Papers.arxiv_2307_16473
