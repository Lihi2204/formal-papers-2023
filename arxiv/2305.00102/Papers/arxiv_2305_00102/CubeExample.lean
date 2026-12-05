module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Pirnes, "Minimal relations for the
   balanced algebra", arXiv:2305.00102v1, https://arxiv.org/abs/2305.00102v1. Original paper
   copyright (c) 2023 Erika Pirnes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SubconstituentAlgebra.HypercubeThinness
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2305_00102.SubconstituentBridge

import Mathlib.Tactic.FinCases

/-!
# The 3-Cube Running Example in Section 2

This module formalizes the $3$-dimensional cube graph $Q_3$ running example from Section 2,
including its diameter, bipartiteness, distance-regularity, 15-entry intersection number table,
subconstituent partition, raising and lowering actions on standard basis vectors, explicit
$8 \times 8$ matrices, and concrete specialization of `balancedAlgebraToSubconstituent` under
standard Lean axioms.

## Main declarations

* `cubeGraph`, `cubeAlpha`, `cubeBeta1`, `cubeBeta2`, `cubeBeta3`, `cubeGamma1`, `cubeGamma2`,
  `cubeGamma3`, `cubeDelta`, `cubeVertex`: $Q_3$ on `Fin 3 → Bool`, its $8$ named vertices, and
  the canonical equivalence `Fin 8 ≃ (Fin 3 → Bool)`.
* `cubeGraph_diam`, `cubeGraph_isBipartite`, `cubeGraph_isDistanceRegular`,
  `cube_intersectionNumber_formula`, `cube_intersectionNumbers`: diameter $3$, bipartiteness,
  distance-regularity (`cubeGraph.IsDistanceRegularGraph`), closed-form intersection numbers, and
  the 15 table entries from Section 2.
* `cube_subconstituent_0`, `cube_subconstituent_1`, `cube_subconstituent_2`,
  `cube_subconstituent_3`, `cube_subconstituent_cards`: explicit subconstituent sets and
  cardinalities $(1, 3, 3, 1)$.
* `cube_raising_alpha` .. `cube_lowering_delta`: raising and lowering ladder actions on all $8$
  standard basis vectors.
* `cubeAdjMatrix8`, `cubeRaisingMatrix8`, `cubeLoweringMatrix8`, `cubeProj0Matrix8` ..
  `cubeProj3Matrix8`, `cube_adjMatrix8_eq_raising_add_lowering`, `cube_one_eq_sum_proj8`:
  explicit $8 \times 8$ matrices and matrix decompositions $A = R + L$ and
  $I = E_0^* + E_1^* + E_2^* + E_3^*$.
* `cubeBalancedAlgebraHom`, `cubeBalancedAlgebraHom_genL_add_genR`: canonical $\mathbb{C}$-algebra
  homomorphism from `BalancedAlgebra` to `cubeGraph.subconstituentAlgebra cubeAlpha`.

## Source correspondence

Formalizes the $Q_3$ running example throughout Section 2 ("Motivation") of Erika Pirnes,
"Minimal relations for the balanced algebra" (`arXiv:2305.00102v1`), including Figures
`figuresimplecube` and `figurecube`, the intersection-number and ladder tables, and the
$8 \times 8$ matrix decompositions.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2305_00102

/-! ### Running example: the 3-cube graph `Q_3` -/

/-- The $3$-dimensional cube graph $Q_3$ on `Fin 3 → Bool`. -/
abbrev cubeGraph : SimpleGraph (Fin 3 → Bool) := SimpleGraph.hypercubeGraph 3

/-- Unfolding lemma for `cubeGraph`. -/
theorem cubeGraph_def : cubeGraph = SimpleGraph.hypercubeGraph 3 := rfl

/-- Base vertex `α = (0, 0, 0)` of `Q_3`. -/
def cubeAlpha : Fin 3 → Bool := ![false, false, false]

/-- First-subconstituent vertex `β₁ = (0, 1, 0)` of `Q_3`. -/
def cubeBeta1 : Fin 3 → Bool := ![false, true, false]

/-- First-subconstituent vertex `β₂ = (0, 0, 1)` of `Q_3`. -/
def cubeBeta2 : Fin 3 → Bool := ![false, false, true]

/-- First-subconstituent vertex `β₃ = (1, 0, 0)` of `Q_3`. -/
def cubeBeta3 : Fin 3 → Bool := ![true, false, false]

/-- Second-subconstituent vertex `γ₁ = (0, 1, 1)` of `Q_3`. -/
def cubeGamma1 : Fin 3 → Bool := ![false, true, true]

/-- Second-subconstituent vertex `γ₂ = (1, 1, 0)` of `Q_3`. -/
def cubeGamma2 : Fin 3 → Bool := ![true, true, false]

/-- Second-subconstituent vertex `γ₃ = (1, 0, 1)` of `Q_3`. -/
def cubeGamma3 : Fin 3 → Bool := ![true, false, true]

/-- Third-subconstituent vertex `δ = (1, 1, 1)` of `Q_3`. -/
def cubeDelta : Fin 3 → Bool := ![true, true, true]

/-- Canonical vertex ordering `(α, β₁, β₂, β₃, γ₁, γ₂, γ₃, δ)` of `Q_3`. -/
def cubeVertexFun : Fin 8 → (Fin 3 → Bool)
  | 0 => cubeAlpha
  | 1 => cubeBeta1
  | 2 => cubeBeta2
  | 3 => cubeBeta3
  | 4 => cubeGamma1
  | 5 => cubeGamma2
  | 6 => cubeGamma3
  | 7 => cubeDelta

/-- Inverse map from `Fin 3 → Bool` to `Fin 8` for the canonical vertex ordering of `Q_3`. -/
def cubeVertexInv (v : Fin 3 → Bool) : Fin 8 :=
  match v 0, v 1, v 2 with
  | false, false, false => 0
  | false, true, false => 1
  | false, false, true => 2
  | true, false, false => 3
  | false, true, true => 4
  | true, true, false => 5
  | true, false, true => 6
  | true, true, true => 7

/-- Canonical equivalence `Fin 8 ≃ (Fin 3 → Bool)` indexing `Q_3` as
`α, β₁, β₂, β₃, γ₁, γ₂, γ₃, δ`. -/
def cubeVertex : Fin 8 ≃ (Fin 3 → Bool) where
  toFun := cubeVertexFun
  invFun := cubeVertexInv
  left_inv k := by fin_cases k <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;>
      cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2 <;>
      simp [cubeVertexFun, cubeVertexInv, cubeAlpha, cubeBeta1, cubeBeta2, cubeBeta3,
        cubeGamma1, cubeGamma2, cubeGamma3, cubeDelta, hv0, hv1, hv2]

private lemma forall_cubeVertex_iff (P : (Fin 3 → Bool) → Prop) :
    (∀ v : Fin 3 → Bool, P v) ↔ ∀ k : Fin 8, P (cubeVertex k) :=
  Equiv.forall_congr_left cubeVertex.symm

private lemma cube_vec_ext_iff (f g : (Fin 3 → Bool) → ℂ) :
    f = g ↔ ∀ k : Fin 8, f (cubeVertex k) = g (cubeVertex k) := by
  rw [funext_iff, forall_cubeVertex_iff]

/-- The diameter of `Q_3` is `3`. -/
theorem cubeGraph_diam : cubeGraph.diam = 3 := by
  have hle : cubeGraph.ediam ≤ 3 := by
    refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    rw [cubeGraph_def, SimpleGraph.edist_hypercubeGraph]
    exact Nat.cast_le.mpr (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin 3))
  have hge : (3 : ℕ∞) ≤ cubeGraph.ediam := by
    have h3 : cubeGraph.edist cubeAlpha cubeDelta = 3 := by
      rw [cubeGraph_def, SimpleGraph.edist_hypercubeGraph]
      decide
    exact h3 ▸ SimpleGraph.edist_le_ediam
  have hed : cubeGraph.ediam = 3 := le_antisymm hle hge
  rw [SimpleGraph.diam, hed]
  rfl

/-- `Q_3` is bipartite. -/
theorem cubeGraph_isBipartite : cubeGraph.IsBipartite :=
  SimpleGraph.isBipartite_hypercubeGraph 3

/-- `Q_3` is distance-regular (`SimpleGraph.IsDistanceRegularGraph`). -/
theorem cubeGraph_isDistanceRegular : cubeGraph.IsDistanceRegularGraph :=
  hypercubeGraph_isDistanceRegular 3

/-- Closed-form formula for the intersection numbers of `Q_3`. -/
theorem cube_intersectionNumber_formula {h i j : ℕ} (hh : h ≤ 3) :
    intersectionNumber cubeGraph h i j =
      if i + j < h ∨ h + i < j ∨ j + h < i ∨ ¬ Even (h + i + j) then 0
      else Nat.choose h ((h + i - j) / 2) * Nat.choose (3 - h) ((i + j - h) / 2) := by
  let x : Fin 3 → Bool := fun _ ↦ false
  let y : Fin 3 → Bool := fun k ↦ decide (k.val < h)
  have hxy : cubeGraph.dist x y = h := by
    rw [cubeGraph_def, SimpleGraph.dist_hypercubeGraph, hammingDist]
    have hfilt : (Finset.univ.filter fun k : Fin 3 ↦ x k ≠ y k) =
        Finset.univ.filter fun k : Fin 3 ↦ k.val < h := by
      ext k
      simp [x, y]
    rw [hfilt]
    interval_cases h <;> decide
  rw [intersectionNumber_eq_card cubeGraph_isDistanceRegular hxy,
    card_commonDistSet_hypercubeGraph]
  have hham : hammingDist x y = h := by
    simpa [cubeGraph_def, SimpleGraph.dist_hypercubeGraph] using hxy
  rw [hham]

/-- Verification of the 15 intersection number table entries for `Q_3`. -/
theorem cube_intersectionNumbers :
    intersectionNumber cubeGraph 0 1 1 = 3 ∧
    intersectionNumber cubeGraph 0 2 2 = 3 ∧
    intersectionNumber cubeGraph 0 3 3 = 1 ∧
    intersectionNumber cubeGraph 0 0 0 = 1 ∧
    intersectionNumber cubeGraph 1 1 0 = 1 ∧
    intersectionNumber cubeGraph 1 2 1 = 2 ∧
    intersectionNumber cubeGraph 1 3 2 = 1 ∧
    intersectionNumber cubeGraph 2 1 1 = 2 ∧
    intersectionNumber cubeGraph 2 2 0 = 1 ∧
    intersectionNumber cubeGraph 2 2 2 = 2 ∧
    intersectionNumber cubeGraph 2 3 1 = 1 ∧
    intersectionNumber cubeGraph 2 3 3 = 0 ∧
    intersectionNumber cubeGraph 3 2 1 = 3 ∧
    intersectionNumber cubeGraph 3 3 0 = 1 ∧
    intersectionNumber cubeGraph 3 3 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [cube_intersectionNumber_formula (by decide)]
    decide

/-- Explicit membership of the 0th subconstituent `{α}` of `Q_3`. -/
theorem cube_subconstituent_0 : subconstituent cubeGraph cubeAlpha 0 = {cubeAlpha} :=
  subconstituent_zero (@SimpleGraph.connected_hypercubeGraph 3) cubeAlpha

/-- Explicit membership of the 1st subconstituent `{β₁, β₂, β₃}` of `Q_3`. -/
theorem cube_subconstituent_1 :
    subconstituent cubeGraph cubeAlpha 1 = {cubeBeta1, cubeBeta2, cubeBeta3} := by
  ext v
  rw [mem_subconstituent, cubeGraph_def, SimpleGraph.dist_hypercubeGraph]
  revert v
  rw [forall_cubeVertex_iff]
  intro k
  fin_cases k <;> decide

/-- Explicit membership of the 2nd subconstituent `{γ₁, γ₂, γ₃}` of `Q_3`. -/
theorem cube_subconstituent_2 :
    subconstituent cubeGraph cubeAlpha 2 = {cubeGamma1, cubeGamma2, cubeGamma3} := by
  ext v
  rw [mem_subconstituent, cubeGraph_def, SimpleGraph.dist_hypercubeGraph]
  revert v
  rw [forall_cubeVertex_iff]
  intro k
  fin_cases k <;> decide

/-- Explicit membership of the 3rd subconstituent `{δ}` of `Q_3`. -/
theorem cube_subconstituent_3 : subconstituent cubeGraph cubeAlpha 3 = {cubeDelta} := by
  ext v
  rw [mem_subconstituent, cubeGraph_def, SimpleGraph.dist_hypercubeGraph]
  revert v
  rw [forall_cubeVertex_iff]
  intro k
  fin_cases k <;> decide

/-- Cardinalities of the four subconstituents of `Q_3` (`1, 3, 3, 1`). -/
theorem cube_subconstituent_cards :
    (subconstituent cubeGraph cubeAlpha 0).card = 1 ∧
    (subconstituent cubeGraph cubeAlpha 1).card = 3 ∧
    (subconstituent cubeGraph cubeAlpha 2).card = 3 ∧
    (subconstituent cubeGraph cubeAlpha 3).card = 1 := by
  rw [cube_subconstituent_0, cube_subconstituent_1, cube_subconstituent_2, cube_subconstituent_3]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Standard basis vector of the standard module `ℂ⁸` indexed by `v : Fin 3 → Bool`. -/
def cubeBasis (v : Fin 3 → Bool) : (Fin 3 → Bool) → ℂ := Pi.single v (1 : ℂ)

private lemma cube_raising_eq_natCast (w v : Fin 3 → Bool) :
    SimpleGraph.raisingMatrix cubeGraph cubeAlpha w v =
      ((if hammingDist v w = 1 ∧ hammingDist cubeAlpha w = hammingDist cubeAlpha v + 1
        then (1 : ℕ) else 0 : ℕ) : ℂ) := by
  classical
  rw [SimpleGraph.raisingMatrix_apply]
  simp only [cubeGraph_def, SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one,
    SimpleGraph.dist_hypercubeGraph]
  split_ifs <;> simp

private lemma cube_lowering_eq_natCast (w v : Fin 3 → Bool) :
    SimpleGraph.loweringMatrix cubeGraph cubeAlpha w v =
      ((if hammingDist v w = 1 ∧ hammingDist cubeAlpha w + 1 = hammingDist cubeAlpha v
        then (1 : ℕ) else 0 : ℕ) : ℂ) := by
  classical
  rw [SimpleGraph.loweringMatrix_apply]
  simp only [cubeGraph_def, SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one,
    SimpleGraph.dist_hypercubeGraph]
  split_ifs <;> simp

private lemma cube_proj_eq_natCast (i : ℕ) (w v : Fin 3 → Bool) :
    SimpleGraph.subconstituentProj cubeGraph cubeAlpha i w v =
      ((if w = v ∧ hammingDist cubeAlpha v = i then (1 : ℕ) else 0 : ℕ) : ℂ) := by
  classical
  rw [SimpleGraph.subconstituentProj_apply]
  simp only [cubeGraph_def, SimpleGraph.dist_hypercubeGraph]
  split_ifs <;> simp_all

private lemma cube_adj_eq_natCast (w v : Fin 3 → Bool) :
    cubeGraph.adjMatrix ℂ w v = ((if hammingDist w v = 1 then (1 : ℕ) else 0 : ℕ) : ℂ) := by
  classical
  rw [SimpleGraph.adjMatrix_apply]
  simp only [cubeGraph_def, SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one]
  split_ifs <;> simp

private lemma cubeBasis_apply (v w : Fin 3 → Bool) :
    cubeBasis v w = ((if w = v then (1 : ℕ) else 0 : ℕ) : ℂ) := by
  rw [cubeBasis, Pi.single_apply]
  split_ifs <;> simp

private lemma cube_raising_single_eq (v w : Fin 3 → Bool) :
    (SimpleGraph.raisingMatrix cubeGraph cubeAlpha *ᵥ cubeBasis v) w =
      ((if hammingDist v w = 1 ∧ hammingDist cubeAlpha w = hammingDist cubeAlpha v + 1
        then (1 : ℕ) else 0 : ℕ) : ℂ) := by
  rw [cubeBasis, Matrix.mulVec_single_one, Matrix.col_apply, cube_raising_eq_natCast]

private lemma cube_lowering_single_eq (v w : Fin 3 → Bool) :
    (SimpleGraph.loweringMatrix cubeGraph cubeAlpha *ᵥ cubeBasis v) w =
      ((if hammingDist v w = 1 ∧ hammingDist cubeAlpha w + 1 = hammingDist cubeAlpha v
        then (1 : ℕ) else 0 : ℕ) : ℂ) := by
  rw [cubeBasis, Matrix.mulVec_single_one, Matrix.col_apply, cube_lowering_eq_natCast]

/-- Raising action on `α`: `R α = β₁ + β₂ + β₃`. -/
theorem cube_raising_alpha :
    SimpleGraph.raisingMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeAlpha =
      cubeBasis cubeBeta1 + cubeBasis cubeBeta2 + cubeBasis cubeBeta3 := by
  rw [cube_vec_ext_iff]; intro k
  rw [cube_raising_single_eq, Pi.add_apply, Pi.add_apply, cubeBasis_apply, cubeBasis_apply,
    cubeBasis_apply]
  norm_cast; fin_cases k <;> decide

/-- Lowering action on `α`: `L α = 0`. -/
theorem cube_lowering_alpha :
    SimpleGraph.loweringMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeAlpha = 0 := by
  rw [cube_vec_ext_iff]; intro k; rw [cube_lowering_single_eq, Pi.zero_apply]
  norm_cast; fin_cases k <;> decide

/-- Raising action on `β₁`: `R β₁ = γ₁ + γ₂`. -/
theorem cube_raising_beta1 :
    SimpleGraph.raisingMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeBeta1 =
      cubeBasis cubeGamma1 + cubeBasis cubeGamma2 := by
  rw [cube_vec_ext_iff]; intro k
  rw [cube_raising_single_eq, Pi.add_apply, cubeBasis_apply, cubeBasis_apply]
  norm_cast; fin_cases k <;> decide

/-- Lowering action on `β₁`: `L β₁ = α`. -/
theorem cube_lowering_beta1 :
    SimpleGraph.loweringMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeBeta1 =
      cubeBasis cubeAlpha := by
  rw [cube_vec_ext_iff]; intro k; rw [cube_lowering_single_eq, cubeBasis_apply]
  norm_cast; fin_cases k <;> decide

/-- Raising action on `β₂`: `R β₂ = γ₁ + γ₃`. -/
theorem cube_raising_beta2 :
    SimpleGraph.raisingMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeBeta2 =
      cubeBasis cubeGamma1 + cubeBasis cubeGamma3 := by
  rw [cube_vec_ext_iff]; intro k
  rw [cube_raising_single_eq, Pi.add_apply, cubeBasis_apply, cubeBasis_apply]
  norm_cast; fin_cases k <;> decide

/-- Lowering action on `β₂`: `L β₂ = α`. -/
theorem cube_lowering_beta2 :
    SimpleGraph.loweringMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeBeta2 =
      cubeBasis cubeAlpha := by
  rw [cube_vec_ext_iff]; intro k; rw [cube_lowering_single_eq, cubeBasis_apply]
  norm_cast; fin_cases k <;> decide

/-- Raising action on `β₃`: `R β₃ = γ₂ + γ₃`. -/
theorem cube_raising_beta3 :
    SimpleGraph.raisingMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeBeta3 =
      cubeBasis cubeGamma2 + cubeBasis cubeGamma3 := by
  rw [cube_vec_ext_iff]; intro k
  rw [cube_raising_single_eq, Pi.add_apply, cubeBasis_apply, cubeBasis_apply]
  norm_cast; fin_cases k <;> decide

/-- Lowering action on `β₃`: `L β₃ = α`. -/
theorem cube_lowering_beta3 :
    SimpleGraph.loweringMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeBeta3 =
      cubeBasis cubeAlpha := by
  rw [cube_vec_ext_iff]; intro k; rw [cube_lowering_single_eq, cubeBasis_apply]
  norm_cast; fin_cases k <;> decide

/-- Raising action on `γ₁`: `R γ₁ = δ`. -/
theorem cube_raising_gamma1 :
    SimpleGraph.raisingMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeGamma1 =
      cubeBasis cubeDelta := by
  rw [cube_vec_ext_iff]; intro k; rw [cube_raising_single_eq, cubeBasis_apply]
  norm_cast; fin_cases k <;> decide

/-- Lowering action on `γ₁`: `L γ₁ = β₁ + β₂`. -/
theorem cube_lowering_gamma1 :
    SimpleGraph.loweringMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeGamma1 =
      cubeBasis cubeBeta1 + cubeBasis cubeBeta2 := by
  rw [cube_vec_ext_iff]; intro k
  rw [cube_lowering_single_eq, Pi.add_apply, cubeBasis_apply, cubeBasis_apply]
  norm_cast; fin_cases k <;> decide

/-- Raising action on `γ₂`: `R γ₂ = δ`. -/
theorem cube_raising_gamma2 :
    SimpleGraph.raisingMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeGamma2 =
      cubeBasis cubeDelta := by
  rw [cube_vec_ext_iff]; intro k; rw [cube_raising_single_eq, cubeBasis_apply]
  norm_cast; fin_cases k <;> decide

/-- Lowering action on `γ₂`: `L γ₂ = β₁ + β₃`. -/
theorem cube_lowering_gamma2 :
    SimpleGraph.loweringMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeGamma2 =
      cubeBasis cubeBeta1 + cubeBasis cubeBeta3 := by
  rw [cube_vec_ext_iff]; intro k
  rw [cube_lowering_single_eq, Pi.add_apply, cubeBasis_apply, cubeBasis_apply]
  norm_cast; fin_cases k <;> decide

/-- Raising action on `γ₃`: `R γ₃ = δ`. -/
theorem cube_raising_gamma3 :
    SimpleGraph.raisingMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeGamma3 =
      cubeBasis cubeDelta := by
  rw [cube_vec_ext_iff]; intro k; rw [cube_raising_single_eq, cubeBasis_apply]
  norm_cast; fin_cases k <;> decide

/-- Lowering action on `γ₃`: `L γ₃ = β₂ + β₃`. -/
theorem cube_lowering_gamma3 :
    SimpleGraph.loweringMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeGamma3 =
      cubeBasis cubeBeta2 + cubeBasis cubeBeta3 := by
  rw [cube_vec_ext_iff]; intro k
  rw [cube_lowering_single_eq, Pi.add_apply, cubeBasis_apply, cubeBasis_apply]
  norm_cast; fin_cases k <;> decide

/-- Raising action on `δ`: `R δ = 0`. -/
theorem cube_raising_delta :
    SimpleGraph.raisingMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeDelta = 0 := by
  rw [cube_vec_ext_iff]; intro k; rw [cube_raising_single_eq, Pi.zero_apply]
  norm_cast; fin_cases k <;> decide

/-- Lowering action on `δ`: `L δ = γ₁ + γ₂ + γ₃`. -/
theorem cube_lowering_delta :
    SimpleGraph.loweringMatrix cubeGraph cubeAlpha *ᵥ cubeBasis cubeDelta =
      cubeBasis cubeGamma1 + cubeBasis cubeGamma2 + cubeBasis cubeGamma3 := by
  rw [cube_vec_ext_iff]; intro k
  rw [cube_lowering_single_eq, Pi.add_apply, Pi.add_apply, cubeBasis_apply, cubeBasis_apply,
    cubeBasis_apply]
  norm_cast; fin_cases k <;> decide

/-- Integer `8 × 8` adjacency matrix of `Q_3`. -/
def cubeAdjNat8 : Matrix (Fin 8) (Fin 8) ℕ :=
  Matrix.of
    ![![0, 1, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 1, 1, 0, 0], ![1, 0, 0, 0, 1, 0, 1, 0],
      ![1, 0, 0, 0, 0, 1, 1, 0], ![0, 1, 1, 0, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 0, 0, 1],
      ![0, 0, 1, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 1, 1, 0]]

/-- Integer `8 × 8` raising matrix of `Q_3`. -/
def cubeRaisingNat8 : Matrix (Fin 8) (Fin 8) ℕ :=
  Matrix.of
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 0],
      ![0, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 1, 0]]

/-- Integer `8 × 8` lowering matrix of `Q_3`. -/
def cubeLoweringNat8 : Matrix (Fin 8) (Fin 8) ℕ :=
  Matrix.of
    ![![0, 1, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0]]

/-- Integer `8 × 8` dual idempotent `E₀*` of `Q_3`. -/
def cubeProj0Nat8 : Matrix (Fin 8) (Fin 8) ℕ :=
  Matrix.of
    ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]

/-- Integer `8 × 8` dual idempotent `E₁*` of `Q_3`. -/
def cubeProj1Nat8 : Matrix (Fin 8) (Fin 8) ℕ :=
  Matrix.of
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]

/-- Integer `8 × 8` dual idempotent `E₂*` of `Q_3`. -/
def cubeProj2Nat8 : Matrix (Fin 8) (Fin 8) ℕ :=
  Matrix.of
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]

/-- Integer `8 × 8` dual idempotent `E₃*` of `Q_3`. -/
def cubeProj3Nat8 : Matrix (Fin 8) (Fin 8) ℕ :=
  Matrix.of
    ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]

/-- Explicit `8 × 8` adjacency matrix `A` of `Q_3` in the basis `(α, β₁, β₂, β₃, γ₁, γ₂, γ₃, δ)`. -/
def cubeAdjMatrix8 : Matrix (Fin 8) (Fin 8) ℂ := cubeAdjNat8.map Nat.cast

/-- Explicit `8 × 8` raising matrix `R` of `Q_3` in the basis `(α, β₁, β₂, β₃, γ₁, γ₂, γ₃, δ)`. -/
def cubeRaisingMatrix8 : Matrix (Fin 8) (Fin 8) ℂ := cubeRaisingNat8.map Nat.cast

/-- Explicit `8 × 8` lowering matrix `L` of `Q_3` in the basis `(α, β₁, β₂, β₃, γ₁, γ₂, γ₃, δ)`. -/
def cubeLoweringMatrix8 : Matrix (Fin 8) (Fin 8) ℂ := cubeLoweringNat8.map Nat.cast

/-- Explicit `8 × 8` dual idempotent `E₀*` of `Q_3`. -/
def cubeProj0Matrix8 : Matrix (Fin 8) (Fin 8) ℂ := cubeProj0Nat8.map Nat.cast

/-- Explicit `8 × 8` dual idempotent `E₁*` of `Q_3`. -/
def cubeProj1Matrix8 : Matrix (Fin 8) (Fin 8) ℂ := cubeProj1Nat8.map Nat.cast

/-- Explicit `8 × 8` dual idempotent `E₂*` of `Q_3`. -/
def cubeProj2Matrix8 : Matrix (Fin 8) (Fin 8) ℂ := cubeProj2Nat8.map Nat.cast

/-- Explicit `8 × 8` dual idempotent `E₃*` of `Q_3`. -/
def cubeProj3Matrix8 : Matrix (Fin 8) (Fin 8) ℂ := cubeProj3Nat8.map Nat.cast

private lemma reindex_cube_eq_map (M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
    (f : (Fin 3 → Bool) → (Fin 3 → Bool) → ℕ)
    (hf : ∀ w v, M w v = ((f w v : ℕ) : ℂ))
    (N : Matrix (Fin 8) (Fin 8) ℕ)
    (hN : ∀ i : Fin 8, ∀ j : Fin 8, f (cubeVertex i) (cubeVertex j) = N i j := by
      intro i j; fin_cases i <;> fin_cases j <;> decide) :
    Matrix.reindex cubeVertex.symm cubeVertex.symm M = N.map Nat.cast := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hf,
    Matrix.map_apply, Nat.cast_inj]
  exact hN i j

/-- Reindexing `cubeGraph.adjMatrix ℂ` along `cubeVertex` produces `cubeAdjMatrix8`. -/
theorem cube_adjMatrix_reindex :
    Matrix.reindex cubeVertex.symm cubeVertex.symm (cubeGraph.adjMatrix ℂ) = cubeAdjMatrix8 :=
  reindex_cube_eq_map _ _ cube_adj_eq_natCast cubeAdjNat8

/-- Reindexing `raisingMatrix cubeGraph cubeAlpha` along `cubeVertex` produces
`cubeRaisingMatrix8`. -/
theorem cube_raisingMatrix_reindex :
    Matrix.reindex cubeVertex.symm cubeVertex.symm
      (SimpleGraph.raisingMatrix cubeGraph cubeAlpha) = cubeRaisingMatrix8 :=
  reindex_cube_eq_map _ _ cube_raising_eq_natCast cubeRaisingNat8

/-- Reindexing `loweringMatrix cubeGraph cubeAlpha` along `cubeVertex` produces
`cubeLoweringMatrix8`. -/
theorem cube_loweringMatrix_reindex :
    Matrix.reindex cubeVertex.symm cubeVertex.symm
      (SimpleGraph.loweringMatrix cubeGraph cubeAlpha) = cubeLoweringMatrix8 :=
  reindex_cube_eq_map _ _ cube_lowering_eq_natCast cubeLoweringNat8

/-- Explicit `8 × 8` matrix identity `A = R + L` for `Q_3`. -/
theorem cube_adjMatrix8_eq_raising_add_lowering :
    cubeAdjMatrix8 = cubeRaisingMatrix8 + cubeLoweringMatrix8 := by
  rw [cubeAdjMatrix8, cubeRaisingMatrix8, cubeLoweringMatrix8]
  ext i j
  simp only [Matrix.add_apply, Matrix.map_apply]
  norm_cast
  fin_cases i <;> fin_cases j <;> decide

/-- Matrix equation `A = R + L` for `Q_3`. -/
theorem cube_adjMatrix_eq_raising_add_lowering :
    cubeGraph.adjMatrix ℂ =
      SimpleGraph.raisingMatrix cubeGraph cubeAlpha +
        SimpleGraph.loweringMatrix cubeGraph cubeAlpha :=
  SimpleGraph.adjMatrix_eq_raising_add_lowering
    (@SimpleGraph.connected_hypercubeGraph 3) cubeGraph_isBipartite cubeAlpha

/-- Reindexing `subconstituentProj cubeGraph cubeAlpha 0` yields `cubeProj0Matrix8`. -/
theorem cube_subconstituentProj0_reindex :
    Matrix.reindex cubeVertex.symm cubeVertex.symm
      (SimpleGraph.subconstituentProj cubeGraph cubeAlpha 0) = cubeProj0Matrix8 :=
  reindex_cube_eq_map _ _ (cube_proj_eq_natCast 0) cubeProj0Nat8

/-- Reindexing `subconstituentProj cubeGraph cubeAlpha 1` yields `cubeProj1Matrix8`. -/
theorem cube_subconstituentProj1_reindex :
    Matrix.reindex cubeVertex.symm cubeVertex.symm
      (SimpleGraph.subconstituentProj cubeGraph cubeAlpha 1) = cubeProj1Matrix8 :=
  reindex_cube_eq_map _ _ (cube_proj_eq_natCast 1) cubeProj1Nat8

/-- Reindexing `subconstituentProj cubeGraph cubeAlpha 2` yields `cubeProj2Matrix8`. -/
theorem cube_subconstituentProj2_reindex :
    Matrix.reindex cubeVertex.symm cubeVertex.symm
      (SimpleGraph.subconstituentProj cubeGraph cubeAlpha 2) = cubeProj2Matrix8 :=
  reindex_cube_eq_map _ _ (cube_proj_eq_natCast 2) cubeProj2Nat8

/-- Reindexing `subconstituentProj cubeGraph cubeAlpha 3` yields `cubeProj3Matrix8`. -/
theorem cube_subconstituentProj3_reindex :
    Matrix.reindex cubeVertex.symm cubeVertex.symm
      (SimpleGraph.subconstituentProj cubeGraph cubeAlpha 3) = cubeProj3Matrix8 :=
  reindex_cube_eq_map _ _ (cube_proj_eq_natCast 3) cubeProj3Nat8

/-- Explicit `8 × 8` partition of unity `I = E₀* + E₁* + E₂* + E₃*` for `Q_3`. -/
theorem cube_one_eq_sum_proj8 :
    (1 : Matrix (Fin 8) (Fin 8) ℂ) =
      cubeProj0Matrix8 + cubeProj1Matrix8 + cubeProj2Matrix8 + cubeProj3Matrix8 := by
  rw [cubeProj0Matrix8, cubeProj1Matrix8, cubeProj2Matrix8, cubeProj3Matrix8]
  ext i j
  simp only [Matrix.one_apply, Matrix.add_apply, Matrix.map_apply]
  have h1 : ∀ P : Prop, [Decidable P] → (if P then (1 : ℂ) else 0) =
      ((if P then (1 : ℕ) else 0 : ℕ) : ℂ) := fun P _ ↦ by split_ifs <;> simp
  rw [h1 (i = j)]
  norm_cast
  fin_cases i <;> fin_cases j <;> decide

/-- Partition of unity `I = E₀* + E₁* + E₂* + E₃*` for `Q_3`. -/
theorem cube_one_eq_sum_subconstituentProj :
    (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      SimpleGraph.subconstituentProj cubeGraph cubeAlpha 0 +
        SimpleGraph.subconstituentProj cubeGraph cubeAlpha 1 +
        SimpleGraph.subconstituentProj cubeGraph cubeAlpha 2 +
        SimpleGraph.subconstituentProj cubeGraph cubeAlpha 3 := by
  have hsum := (SimpleGraph.sum_subconstituentProj_eq_one
    (@SimpleGraph.connected_hypercubeGraph 3) cubeAlpha).symm
  rw [cubeGraph_diam] at hsum
  simpa [Finset.sum_range_succ, add_assoc] using hsum

/-- Canonical `ℂ`-algebra homomorphism from `BalancedAlgebra` to the subconstituent algebra of the
$3$-cube `Q_3` with respect to `α = (0, 0, 0)`. -/
noncomputable def cubeBalancedAlgebraHom :
    BalancedAlgebra →ₐ[ℂ] cubeGraph.subconstituentAlgebra cubeAlpha :=
  balancedAlgebraToSubconstituent cubeGraph (@SimpleGraph.connected_hypercubeGraph 3) cubeAlpha
    (SimpleGraph.isThinAt_hypercubeGraph_three cubeAlpha)

/-- Under `cubeBalancedAlgebraHom`, the element `L + R` maps to the adjacency matrix of `Q_3`. -/
theorem cubeBalancedAlgebraHom_genL_add_genR :
    (cubeBalancedAlgebraHom (TwoSidedIdeal.Quotient.mk balancedIdeal (genL + genR)) :
      Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) = cubeGraph.adjMatrix ℂ := by
  dsimp only [cubeBalancedAlgebraHom]
  rw [balancedAlgebraToSubconstituent_mk, map_add, freeAlgEval_genL, freeAlgEval_genR,
    add_comm, ← cube_adjMatrix_eq_raising_add_lowering]

end Papers.arxiv_2305_00102
