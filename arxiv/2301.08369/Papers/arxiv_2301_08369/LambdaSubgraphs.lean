module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -G. Caputo, A. Knippel, "Eigenvectors of
   graph Laplacians: a landscape", arXiv:2301.08369 (v1), https://arxiv.org/abs/2301.08369.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08369.PreservingTransforms
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# `λ`-Subgraphs, Schur Complement Reduction, and Concrete Examples (Sections 6.2 & 6.3)

Formalizes Sections 6.2 and 6.3 (`ck.tex:1051-1347`) of Caputo and
Knippel, *Eigenvectors of graph Laplacians: a landscape* (`arXiv:2301.08369v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Cross-coupling & Thm. 6.4 (`ck.tex:1055-1090`)**: `subJoinGraph`, `crossDegLeft`,
  `crossDegRight`, `crossAdjMatrix`, `crossLapBlock`, `crossSchurMatrix`, `crossSchurExt`,
  `crossBipartiteGraph`, `schurInducedGraph`, `lapMatrix_subJoinGraph_eq_fromBlocks`,
  `crossLapBlock_eq_lapMatrix`, `isGeneralizedLaplacian_crossLapBlock`, `posSemidef_crossLapBlock`.
- **Thm. 6.5 (repaired, `ck.tex:1095-1101`)**: `crossCoupling_dotProduct_eq_zero`,
  `exists_smul_eq_of_card_eq_one_eigenspace`, `eq_of_card_eq_one_eigenspace`,
  `exists_smul_eq_of_card_eq_one_finrank`, `thm65_counterexample_soft`,
  `thm65_counterexample_multi`.
- **Thm. 6.6 (`ck.tex:1129-1163`)**: `schurReduction_of_isLapEigenvector`,
  `crossSchurMatrix_eq_map_rat`, `isGeneralizedLaplacian_crossSchurMatrix`,
  `posSemidef_crossSchurMatrix`, `denominatorCleared_eigenvalue_int_or_irrational`,
  `crossSchurMatrix_rational_noninteger_eigenvalue`.
- **Cases (i)-(iv) & Thm. 6.7 (`ck.tex:1166-1232`)**: `subJoinGraph_eigenvector_const_of_zero`,
  `dotProduct_crossSchurMatrix_mulVec`, `eq_of_rel_of_isLapEigenvector`,
  `eq_zero_of_rel_of_articulation`, `surjection_of_crossSchurMatrix_eq_zero`,
  `bijection_of_crossSchurMatrix_eq_zero`, `case_iii_eigenvector_add`, `case_iii_soft_nodes_shift`,
  `case_iv_orthogonal_projection`, `exists_orthonormal_eigenbasis_lapMatrix_and_crossSchurExt`.
- **Section 6.3 (`ck.tex:1236-1347`)**: `fig13Left_example`, `fig13Right_example`, `fig14_example`.
-/

public section

namespace Papers.arxiv_2301_08369

open scoped Matrix BigOperators SimpleGraph

/-! ### Cross-Coupling Constructions and Schur Complement Matrices -/

section CrossConstructions

variable {A B₁ B₂ C : Type*}

/-- Graph formed by joining `G : SimpleGraph (A ⊕ B₁)` and `G' : SimpleGraph (B₂ ⊕ C)` along
cross-edges `R : B₁ → B₂ → Prop` between boundary vertex blocks `B₁` and `B₂`. -/
def subJoinGraph (G : SimpleGraph (A ⊕ B₁)) (G' : SimpleGraph (B₂ ⊕ C)) (R : B₁ → B₂ → Prop) :
    SimpleGraph ((A ⊕ B₁) ⊕ (B₂ ⊕ C)) :=
  articulateJoinGraph G G'
    (fun u v ↦ match u, v with | Sum.inr i, Sum.inl j => R i j | _, _ => False)

theorem subJoinGraph_def (G : SimpleGraph (A ⊕ B₁)) (G' : SimpleGraph (B₂ ⊕ C))
    (R : B₁ → B₂ → Prop) (u v : (A ⊕ B₁) ⊕ (B₂ ⊕ C)) :
    (subJoinGraph G G' R).Adj u v = (articulateJoinGraph G G'
      (fun u' v' ↦ match u', v' with | Sum.inr i, Sum.inl j => R i j | _, _ => False)).Adj
      u v := by unfold subJoinGraph; rfl

@[simp] theorem subJoinGraph_adj_inl_inl (G : SimpleGraph (A ⊕ B₁)) (G' : SimpleGraph (B₂ ⊕ C))
    (R : B₁ → B₂ → Prop) (u v : A ⊕ B₁) :
    (subJoinGraph G G' R).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := by
  rw [subJoinGraph_def, articulateJoinGraph_adj_inl_inl]

@[simp] theorem subJoinGraph_adj_inr_inr (G : SimpleGraph (A ⊕ B₁)) (G' : SimpleGraph (B₂ ⊕ C))
    (R : B₁ → B₂ → Prop) (u v : B₂ ⊕ C) :
    (subJoinGraph G G' R).Adj (Sum.inr u) (Sum.inr v) ↔ G'.Adj u v := by
  rw [subJoinGraph_def, articulateJoinGraph_adj_inr_inr]

@[simp] theorem subJoinGraph_adj_inl_inl_inr (G : SimpleGraph (A ⊕ B₁))
    (G' : SimpleGraph (B₂ ⊕ C)) (R : B₁ → B₂ → Prop) (a : A) (v : B₂ ⊕ C) :
    ¬ (subJoinGraph G G' R).Adj (Sum.inl (Sum.inl a)) (Sum.inr v) := by
  rw [subJoinGraph_def, articulateJoinGraph_adj_inl_inr]; exact id

@[simp] theorem subJoinGraph_adj_inr_inl_inl (G : SimpleGraph (A ⊕ B₁))
    (G' : SimpleGraph (B₂ ⊕ C)) (R : B₁ → B₂ → Prop) (v : B₂ ⊕ C) (a : A) :
    ¬ (subJoinGraph G G' R).Adj (Sum.inr v) (Sum.inl (Sum.inl a)) := by
  rw [subJoinGraph_def, articulateJoinGraph_adj_inr_inl]; exact id

@[simp] theorem subJoinGraph_adj_inl_inr_inr_inl (G : SimpleGraph (A ⊕ B₁))
    (G' : SimpleGraph (B₂ ⊕ C)) (R : B₁ → B₂ → Prop) (i : B₁) (j : B₂) :
    (subJoinGraph G G' R).Adj (Sum.inl (Sum.inr i)) (Sum.inr (Sum.inl j)) ↔ R i j := by
  rw [subJoinGraph_def, articulateJoinGraph_adj_inl_inr]

@[simp] theorem subJoinGraph_adj_inr_inl_inl_inr (G : SimpleGraph (A ⊕ B₁))
    (G' : SimpleGraph (B₂ ⊕ C)) (R : B₁ → B₂ → Prop) (j : B₂) (i : B₁) :
    (subJoinGraph G G' R).Adj (Sum.inr (Sum.inl j)) (Sum.inl (Sum.inr i)) ↔ R i j := by
  rw [subJoinGraph_def, articulateJoinGraph_adj_inr_inl]

@[simp] theorem subJoinGraph_adj_inl_inr_inr_inr (G : SimpleGraph (A ⊕ B₁))
    (G' : SimpleGraph (B₂ ⊕ C)) (R : B₁ → B₂ → Prop) (i : B₁) (c : C) :
    ¬ (subJoinGraph G G' R).Adj (Sum.inl (Sum.inr i)) (Sum.inr (Sum.inr c)) := by
  rw [subJoinGraph_def, articulateJoinGraph_adj_inl_inr]; exact id

@[simp] theorem subJoinGraph_adj_inr_inr_inl_inr (G : SimpleGraph (A ⊕ B₁))
    (G' : SimpleGraph (B₂ ⊕ C)) (R : B₁ → B₂ → Prop) (c : C) (i : B₁) :
    ¬ (subJoinGraph G G' R).Adj (Sum.inr (Sum.inr c)) (Sum.inl (Sum.inr i)) := by
  rw [subJoinGraph_def, articulateJoinGraph_adj_inr_inl]; exact id

/-- Decidable adjacency instance for `subJoinGraph G G' R`. -/
instance instDecidableRelSubJoinGraph (G : SimpleGraph (A ⊕ B₁)) (G' : SimpleGraph (B₂ ⊕ C))
    (R : B₁ → B₂ → Prop) [DecidableRel G.Adj] [DecidableRel G'.Adj] [∀ i j, Decidable (R i j)] :
    DecidableRel (subJoinGraph G G' R).Adj
  | Sum.inl u, Sum.inl v => decidable_of_iff' _ (subJoinGraph_adj_inl_inl G G' R u v)
  | Sum.inr u, Sum.inr v => decidable_of_iff' _ (subJoinGraph_adj_inr_inr G G' R u v)
  | Sum.inl (Sum.inl a), Sum.inr v => isFalse (subJoinGraph_adj_inl_inl_inr G G' R a v)
  | Sum.inr v, Sum.inl (Sum.inl a) => isFalse (subJoinGraph_adj_inr_inl_inl G G' R v a)
  | Sum.inl (Sum.inr i), Sum.inr (Sum.inl j) =>
      decidable_of_iff' _ (subJoinGraph_adj_inl_inr_inr_inl G G' R i j)
  | Sum.inr (Sum.inl j), Sum.inl (Sum.inr i) =>
      decidable_of_iff' _ (subJoinGraph_adj_inr_inl_inl_inr G G' R j i)
  | Sum.inl (Sum.inr i), Sum.inr (Sum.inr c) =>
      isFalse (subJoinGraph_adj_inl_inr_inr_inr G G' R i c)
  | Sum.inr (Sum.inr c), Sum.inl (Sum.inr i) =>
      isFalse (subJoinGraph_adj_inr_inr_inl_inr G G' R c i)

/-- Diagonal cross-degree matrix `a` on `B₁` counting `R`-neighbors in `B₂` (`ck.tex:1074`). -/
noncomputable def crossDegLeft [Fintype B₂] (R : B₁ → B₂ → Prop) : Matrix B₁ B₁ ℝ :=
  let _ := Classical.decEq B₁
  let _ : ∀ i j, Decidable (R i j) := fun i j ↦ Classical.propDecidable (R i j)
  Matrix.diagonal (fun i ↦ ∑ j : B₂, if R i j then (1 : ℝ) else 0)

theorem crossDegLeft_def [Fintype B₂] [DecidableEq B₁] (R : B₁ → B₂ → Prop)
    [∀ i j, Decidable (R i j)] :
    crossDegLeft R = Matrix.diagonal (fun i ↦ ∑ j : B₂, if R i j then (1 : ℝ) else 0) := by
  unfold crossDegLeft; congr!

@[simp] theorem crossDegLeft_apply_same [Fintype B₂] (R : B₁ → B₂ → Prop)
    [∀ i j, Decidable (R i j)] (i : B₁) :
    crossDegLeft R i i = ∑ j : B₂, if R i j then (1 : ℝ) else 0 := by
  let _ := Classical.decEq B₁; rw [crossDegLeft_def, Matrix.diagonal_apply_eq]

@[simp] theorem crossDegLeft_apply_ne [Fintype B₂] (R : B₁ → B₂ → Prop)
    {i i' : B₁} (hne : i ≠ i') : crossDegLeft R i i' = 0 := by
  classical
  rw [crossDegLeft_def, Matrix.diagonal_apply_ne _ hne]

theorem crossDegLeft_apply [Fintype B₂] [DecidableEq B₁] (R : B₁ → B₂ → Prop)
    [∀ i j, Decidable (R i j)] (i i' : B₁) :
    crossDegLeft R i i' = if i = i' then ∑ j : B₂, if R i j then (1 : ℝ) else 0 else 0 := by
  rw [crossDegLeft_def, Matrix.diagonal_apply]

theorem isSymm_crossDegLeft [Fintype B₂] (R : B₁ → B₂ → Prop) : (crossDegLeft R).IsSymm := by
  classical
  rw [crossDegLeft_def]; exact Matrix.isSymm_diagonal _

/-- Diagonal cross-degree matrix `c` on `B₂` counting `R`-neighbors in `B₁` (`ck.tex:1075`). -/
noncomputable def crossDegRight [Fintype B₁] (R : B₁ → B₂ → Prop) : Matrix B₂ B₂ ℝ :=
  let _ := Classical.decEq B₂
  let _ : ∀ i j, Decidable (R i j) := fun i j ↦ Classical.propDecidable (R i j)
  Matrix.diagonal (fun j ↦ ∑ i : B₁, if R i j then (1 : ℝ) else 0)

theorem crossDegRight_def [Fintype B₁] [DecidableEq B₂] (R : B₁ → B₂ → Prop)
    [∀ i j, Decidable (R i j)] :
    crossDegRight R = Matrix.diagonal (fun j ↦ ∑ i : B₁, if R i j then (1 : ℝ) else 0) := by
  unfold crossDegRight; congr!

@[simp] theorem crossDegRight_apply_same [Fintype B₁] (R : B₁ → B₂ → Prop)
    [∀ i j, Decidable (R i j)] (j : B₂) :
    crossDegRight R j j = ∑ i : B₁, if R i j then (1 : ℝ) else 0 := by
  let _ := Classical.decEq B₂; rw [crossDegRight_def, Matrix.diagonal_apply_eq]

@[simp] theorem crossDegRight_apply_ne [Fintype B₁] (R : B₁ → B₂ → Prop)
    {j j' : B₂} (hne : j ≠ j') : crossDegRight R j j' = 0 := by
  classical
  rw [crossDegRight_def, Matrix.diagonal_apply_ne _ hne]

theorem crossDegRight_apply [Fintype B₁] [DecidableEq B₂] (R : B₁ → B₂ → Prop)
    [∀ i j, Decidable (R i j)] (j j' : B₂) :
    crossDegRight R j j' = if j = j' then ∑ i : B₁, if R i j then (1 : ℝ) else 0 else 0 := by
  rw [crossDegRight_def, Matrix.diagonal_apply]

theorem isSymm_crossDegRight [Fintype B₁] (R : B₁ → B₂ → Prop) : (crossDegRight R).IsSymm := by
  classical
  rw [crossDegRight_def]; exact Matrix.isSymm_diagonal _

/-- Cross-adjacency matrix `b : Matrix B₁ B₂ ℝ` with `(i, j)` entry `1` if `R i j` else `0`. -/
noncomputable def crossAdjMatrix (R : B₁ → B₂ → Prop) : Matrix B₁ B₂ ℝ :=
  let _ : ∀ i j, Decidable (R i j) := fun i j ↦ Classical.propDecidable (R i j)
  Matrix.of (fun i j ↦ if R i j then (1 : ℝ) else 0)

theorem crossAdjMatrix_def (R : B₁ → B₂ → Prop) [∀ i j, Decidable (R i j)] :
    crossAdjMatrix R = Matrix.of (fun i j ↦ if R i j then (1 : ℝ) else 0) := by
  unfold crossAdjMatrix; congr!

@[simp] theorem crossAdjMatrix_apply (R : B₁ → B₂ → Prop) [∀ i j, Decidable (R i j)]
    (i : B₁) (j : B₂) : crossAdjMatrix R i j = if R i j then (1 : ℝ) else 0 := by
  rw [crossAdjMatrix_def, Matrix.of_apply]

/-- Boundary coupling Laplacian block `δ = [[a, -b], [-bᵀ, c]]` on `B₁ ⊕ B₂` (`ck.tex:1078`). -/
noncomputable def crossLapBlock [Fintype B₁] [Fintype B₂] (R : B₁ → B₂ → Prop) :
    Matrix (B₁ ⊕ B₂) (B₁ ⊕ B₂) ℝ :=
  Matrix.fromBlocks (crossDegLeft R) (-crossAdjMatrix R) (-(crossAdjMatrix R)ᵀ) (crossDegRight R)

theorem crossLapBlock_def [Fintype B₁] [Fintype B₂] (R : B₁ → B₂ → Prop) :
    crossLapBlock R = Matrix.fromBlocks (crossDegLeft R) (-crossAdjMatrix R)
      (-(crossAdjMatrix R)ᵀ) (crossDegRight R) := by unfold crossLapBlock; rfl

@[simp] theorem crossLapBlock_apply_inl_inl [Fintype B₁] [Fintype B₂] (R : B₁ → B₂ → Prop)
    (i i' : B₁) : crossLapBlock R (Sum.inl i) (Sum.inl i') = crossDegLeft R i i' := by
  rw [crossLapBlock_def, Matrix.fromBlocks_apply₁₁]

@[simp] theorem crossLapBlock_apply_inl_inr [Fintype B₁] [Fintype B₂] (R : B₁ → B₂ → Prop)
    (i : B₁) (j : B₂) : crossLapBlock R (Sum.inl i) (Sum.inr j) = -crossAdjMatrix R i j := by
  rw [crossLapBlock_def, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply]

@[simp] theorem crossLapBlock_apply_inr_inl [Fintype B₁] [Fintype B₂] (R : B₁ → B₂ → Prop)
    (j : B₂) (i : B₁) : crossLapBlock R (Sum.inr j) (Sum.inl i) = -crossAdjMatrix R i j := by
  rw [crossLapBlock_def, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply]

@[simp] theorem crossLapBlock_apply_inr_inr [Fintype B₁] [Fintype B₂] (R : B₁ → B₂ → Prop)
    (j j' : B₂) : crossLapBlock R (Sum.inr j) (Sum.inr j') = crossDegRight R j j' := by
  rw [crossLapBlock_def, Matrix.fromBlocks_apply₂₂]

theorem crossDegLeft_diag_pos [Fintype B₂] {R : B₁ → B₂ → Prop}
    (hL : ∀ i : B₁, ∃ j : B₂, R i j) (i : B₁) : 0 < crossDegLeft R i i := by
  classical
  obtain ⟨j₀, hj₀⟩ := hL i; rw [crossDegLeft_apply_same]
  exact Finset.sum_pos' (fun j _ ↦ by split_ifs <;> positivity)
    ⟨j₀, Finset.mem_univ j₀, by rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj₀ h)]; exact one_pos⟩

private lemma crossDegLeft_inv_eq [Fintype B₁] [Fintype B₂] [DecidableEq B₁]
    {R : B₁ → B₂ → Prop} (hL : ∀ i : B₁, ∃ j : B₂, R i j) :
    (crossDegLeft R)⁻¹ = Matrix.diagonal (fun i ↦ (crossDegLeft R i i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  have hdiag : crossDegLeft R = Matrix.diagonal (fun i ↦ crossDegLeft R i i) := by
    let _ : ∀ i j, Decidable (R i j) := fun i j ↦ Classical.propDecidable (R i j)
    nth_rw 1 [crossDegLeft_def]
    exact congrArg Matrix.diagonal (funext fun i ↦ (crossDegLeft_apply_same R i).symm)
  nth_rw 1 [hdiag]; rw [Matrix.diagonal_mul_diagonal]; ext i i'
  by_cases hii' : i = i'
  · subst hii'; simp [mul_inv_cancel₀ (crossDegLeft_diag_pos hL i).ne']
  · simp [hii']

/-- Schur complement matrix `Δ = c - bᵀ * a⁻¹ * b` on `B₂` (`ck.tex:1142`). -/
noncomputable def crossSchurMatrix [Fintype B₁] [Fintype B₂] (R : B₁ → B₂ → Prop) :
    Matrix B₂ B₂ ℝ :=
  let _ := Classical.decEq B₁
  crossDegRight R - (crossAdjMatrix R)ᵀ * (crossDegLeft R)⁻¹ * crossAdjMatrix R

theorem crossSchurMatrix_def [Fintype B₁] [Fintype B₂] [DecidableEq B₁] (R : B₁ → B₂ → Prop) :
    crossSchurMatrix R =
      crossDegRight R - (crossAdjMatrix R)ᵀ * (crossDegLeft R)⁻¹ * crossAdjMatrix R := by
  unfold crossSchurMatrix
  rcases Subsingleton.elim (Classical.decEq B₁) ‹DecidableEq B₁› with ⟨⟩; rfl

theorem crossSchurMatrix_apply [Fintype B₁] [Fintype B₂] [DecidableEq B₂]
    {R : B₁ → B₂ → Prop} [∀ i j, Decidable (R i j)]
    (hL : ∀ i : B₁, ∃ j : B₂, R i j) (j₁ j₂ : B₂) :
    crossSchurMatrix R j₁ j₂ =
      (if j₁ = j₂ then ∑ i : B₁, if R i j₁ then (1 : ℝ) else 0 else 0) -
        ∑ i : B₁, if R i j₁ ∧ R i j₂ then (crossDegLeft R i i)⁻¹ else 0 := by
  let _ := Classical.decEq B₁
  rw [crossSchurMatrix_def, Matrix.sub_apply, crossDegRight_apply, crossDegLeft_inv_eq hL,
    Matrix.mul_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : ((crossAdjMatrix R)ᵀ * Matrix.diagonal fun k ↦ (crossDegLeft R k k)⁻¹) j₁ i =
      crossAdjMatrix R i j₁ * (crossDegLeft R i i)⁻¹ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i
      (fun x _ hx ↦ by simp [Matrix.diagonal_apply_ne _ hx])
      (fun h ↦ absurd (Finset.mem_univ i) h), Matrix.transpose_apply, Matrix.diagonal_apply_eq]
  rw [hmul, crossAdjMatrix_apply, crossAdjMatrix_apply]
  by_cases h1 : R i j₁ <;> by_cases h2 : R i j₂ <;> simp [h1, h2]

/-- Zero-padded Schur complement `bar{Δ} = [[Δ, 0], [0, 0]]` on `B₂ ⊕ C` (`ck.tex:1163`). -/
noncomputable def crossSchurExt [Fintype B₁] [Fintype B₂] (R : B₁ → B₂ → Prop) :
    Matrix (B₂ ⊕ C) (B₂ ⊕ C) ℝ := Matrix.fromBlocks (crossSchurMatrix R) 0 0 0

theorem crossSchurExt_def [Fintype B₁] [Fintype B₂] (R : B₁ → B₂ → Prop) :
    (crossSchurExt R : Matrix (B₂ ⊕ C) (B₂ ⊕ C) ℝ) =
      Matrix.fromBlocks (crossSchurMatrix R) 0 (0 : Matrix C B₂ ℝ) 0 := by unfold crossSchurExt; rfl

@[simp] theorem crossSchurExt_apply_inl_inl [Fintype B₁] [Fintype B₂] (R : B₁ → B₂ → Prop)
    (j₁ j₂ : B₂) : (crossSchurExt R : Matrix (B₂ ⊕ C) (B₂ ⊕ C) ℝ) (Sum.inl j₁) (Sum.inl j₂) =
      crossSchurMatrix R j₁ j₂ := by rw [crossSchurExt_def, Matrix.fromBlocks_apply₁₁]

@[simp] theorem crossSchurExt_apply_inl_inr [Fintype B₁] [Fintype B₂] (R : B₁ → B₂ → Prop)
    (j : B₂) (k : C) : (crossSchurExt R : Matrix (B₂ ⊕ C) (B₂ ⊕ C) ℝ) (Sum.inl j) (Sum.inr k) =
      0 := by rw [crossSchurExt_def, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

@[simp] theorem crossSchurExt_apply_inr_inl [Fintype B₁] [Fintype B₂] (R : B₁ → B₂ → Prop)
    (k : C) (j : B₂) : (crossSchurExt R : Matrix (B₂ ⊕ C) (B₂ ⊕ C) ℝ) (Sum.inr k) (Sum.inl j) =
      0 := by rw [crossSchurExt_def, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

@[simp] theorem crossSchurExt_apply_inr_inr [Fintype B₁] [Fintype B₂] (R : B₁ → B₂ → Prop)
    (k₁ k₂ : C) : (crossSchurExt R : Matrix (B₂ ⊕ C) (B₂ ⊕ C) ℝ) (Sum.inr k₁) (Sum.inr k₂) =
      0 := by rw [crossSchurExt_def, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

/-- Bipartite cross-graph between `B₁` and `B₂` induced by `R` (`ck.tex:1078-1090`). -/
def crossBipartiteGraph (R : B₁ → B₂ → Prop) : SimpleGraph (B₁ ⊕ B₂) :=
  articulateJoinGraph (⊥ : SimpleGraph B₁) (⊥ : SimpleGraph B₂) R

theorem crossBipartiteGraph_def (R : B₁ → B₂ → Prop) (u v : B₁ ⊕ B₂) :
    (crossBipartiteGraph R).Adj u v =
      (articulateJoinGraph (⊥ : SimpleGraph B₁) (⊥ : SimpleGraph B₂) R).Adj u v := by
  unfold crossBipartiteGraph; rfl

@[simp] theorem crossBipartiteGraph_adj_inl_inl (R : B₁ → B₂ → Prop) (i i' : B₁) :
    ¬ (crossBipartiteGraph R).Adj (Sum.inl i) (Sum.inl i') := by
  rw [crossBipartiteGraph_def, articulateJoinGraph_adj_inl_inl]; exact id

@[simp] theorem crossBipartiteGraph_adj_inr_inr (R : B₁ → B₂ → Prop) (j j' : B₂) :
    ¬ (crossBipartiteGraph R).Adj (Sum.inr j) (Sum.inr j') := by
  rw [crossBipartiteGraph_def, articulateJoinGraph_adj_inr_inr]; exact id

@[simp] theorem crossBipartiteGraph_adj_inl_inr (R : B₁ → B₂ → Prop) (i : B₁) (j : B₂) :
    (crossBipartiteGraph R).Adj (Sum.inl i) (Sum.inr j) ↔ R i j := by
  rw [crossBipartiteGraph_def, articulateJoinGraph_adj_inl_inr]

@[simp] theorem crossBipartiteGraph_adj_inr_inl (R : B₁ → B₂ → Prop) (j : B₂) (i : B₁) :
    (crossBipartiteGraph R).Adj (Sum.inr j) (Sum.inl i) ↔ R i j := by
  rw [crossBipartiteGraph_def, articulateJoinGraph_adj_inr_inl]

/-- Induced graph on `B₂` connecting distinct `j₁ ≠ j₂` sharing a `B₁`-neighbor under `R`. -/
def schurInducedGraph (R : B₁ → B₂ → Prop) : SimpleGraph B₂ where
  Adj j₁ j₂ := j₁ ≠ j₂ ∧ ∃ i : B₁, R i j₁ ∧ R i j₂
  symm := ⟨fun _ _ ⟨hne, i, h1, h2⟩ ↦ ⟨hne.symm, i, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem schurInducedGraph_def (R : B₁ → B₂ → Prop) (j₁ j₂ : B₂) :
    (schurInducedGraph R).Adj j₁ j₂ = (j₁ ≠ j₂ ∧ ∃ i : B₁, R i j₁ ∧ R i j₂) := by
  unfold schurInducedGraph; rfl

@[simp] theorem schurInducedGraph_adj (R : B₁ → B₂ → Prop) (j₁ j₂ : B₂) :
    (schurInducedGraph R).Adj j₁ j₂ ↔ j₁ ≠ j₂ ∧ ∃ i : B₁, R i j₁ ∧ R i j₂ := by
  rw [schurInducedGraph_def]

end CrossConstructions

/-! ### Block Laplacian Decomposition and Theorem 6.4 -/

section BlockLaplacian

private lemma lapMatrix_apply_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.lapMatrix ℝ u v = (if u = v then ∑ w : V, if G.Adj u w then (1 : ℝ) else 0 else 0) -
      if G.Adj u v then (1 : ℝ) else 0 := by
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.diagonal_apply, SimpleGraph.degree_eq_sum_if_adj]

private lemma lapMatrix_mulVec_ite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (v : V) :
    (G.lapMatrix ℝ *ᵥ x) v = ∑ u : V, if G.Adj v u then x v - x u else 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply', ← Finset.sum_filter]
  exact Finset.sum_congr (by ext u; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl

private lemma isLapEigenvector_iff_ite {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} {x : V → ℝ} :
    IsLapEigenvector G lam x ↔
      x ≠ 0 ∧ ∀ v : V, (∑ u : V, if G.Adj v u then x v - x u else 0) = lam * x v := by
  classical
  rw [isLapEigenvector_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h v ↦ by simpa [lapMatrix_mulVec_ite] using congr_fun h v,
     fun h ↦ by ext v; simpa [lapMatrix_mulVec_ite] using h v⟩

private lemma ne_zero_at {α : Type*} {f : α → ℝ} (a : α) (h : f a ≠ 0) : f ≠ 0 :=
  fun h0 ↦ h (congr_fun h0 a)

private lemma isLapEigenvector_of_forall {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} {x : V → ℝ}
    (v₀ : V) (hv₀ : x v₀ ≠ 0)
    (h : ∀ v : V, (∑ u : V, if G.Adj v u then x v - x u else 0) = lam * x v) :
    IsLapEigenvector G lam x :=
  (isLapEigenvector_iff_ite G).mpr ⟨ne_zero_at v₀ hv₀, h⟩

private lemma fromBlocks_mulVec_elim {m n o p R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (M₁₁ : Matrix o m R) (M₁₂ : Matrix o n R) (M₂₁ : Matrix p m R) (M₂₂ : Matrix p n R)
    (x : m → R) (y : n → R) :
    Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ Sum.elim x y =
      Sum.elim (M₁₁ *ᵥ x + M₁₂ *ᵥ y) (M₂₁ *ᵥ x + M₂₂ *ᵥ y) := by
  ext (u | v) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

@[simp] theorem crossSchurExt_mulVec {B₁ B₂ C : Type*} [Fintype B₁] [Fintype B₂] [Fintype C]
    (R : B₁ → B₂ → Prop) (xB2 : B₂ → ℝ) (xC : C → ℝ) :
    crossSchurExt R *ᵥ Sum.elim xB2 xC = Sum.elim (crossSchurMatrix R *ᵥ xB2) 0 := by
  rw [crossSchurExt_def, fromBlocks_mulVec_elim, Matrix.zero_mulVec, add_zero, Matrix.zero_mulVec,
    Matrix.zero_mulVec, add_zero]

private lemma sum_elim_eq_self {α β γ : Type*} (f : α ⊕ β → γ) :
    Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by ext (a | b) <;> rfl

/-- Block Laplacian decomposition `L'' = diag(L, L') + [[0,0,0,0],[0,a,-b,0],[0,-bᵀ,c,0],[0,0,0,0]]`
(`ck.tex:1071-1076`). -/
theorem lapMatrix_subJoinGraph_eq_fromBlocks
    {A B₁ B₂ C : Type*} [Fintype A] [Fintype B₁] [Fintype B₂] [Fintype C]
    [DecidableEq A] [DecidableEq B₁] [DecidableEq B₂] [DecidableEq C]
    (G : SimpleGraph (A ⊕ B₁)) (G' : SimpleGraph (B₂ ⊕ C)) (R : B₁ → B₂ → Prop)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] [DecidableRel (subJoinGraph G G' R).Adj] :
    (subJoinGraph G G' R).lapMatrix ℝ =
      Matrix.fromBlocks (G.lapMatrix ℝ) 0 0 (G'.lapMatrix ℝ) +
        Matrix.fromBlocks (Matrix.fromBlocks 0 0 0 (crossDegLeft R))
          (Matrix.fromBlocks 0 0 (-crossAdjMatrix R) 0)
          (Matrix.fromBlocks 0 (-(crossAdjMatrix R)ᵀ) 0 0)
          (Matrix.fromBlocks (crossDegRight R) 0 0 0) := by
  classical
  ext u v; rcases u with (a | i) | (j | c) <;> rcases v with (a' | i') | (j' | c') <;>
    simp only [lapMatrix_apply_eq, Matrix.add_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.transpose_apply, crossDegLeft_apply,
      crossDegRight_apply, crossAdjMatrix_apply, subJoinGraph_adj_inl_inl,
      subJoinGraph_adj_inr_inr, subJoinGraph_adj_inl_inl_inr, subJoinGraph_adj_inr_inl_inl,
      subJoinGraph_adj_inl_inr_inr_inl, subJoinGraph_adj_inr_inl_inl_inr,
      subJoinGraph_adj_inl_inr_inr_inr, subJoinGraph_adj_inr_inr_inl_inr, Fintype.sum_sum_type,
      Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, ↓reduceIte,
      Finset.sum_const_zero, add_zero, zero_add, sub_zero, zero_sub] <;> (split_ifs <;> ring)

theorem subJoinGraph_lapMatrix_mulVec_elim
    {A B₁ B₂ C : Type*} [Fintype A] [Fintype B₁] [Fintype B₂] [Fintype C]
    [DecidableEq A] [DecidableEq B₁] [DecidableEq B₂] [DecidableEq C]
    (G : SimpleGraph (A ⊕ B₁)) (G' : SimpleGraph (B₂ ⊕ C)) (R : B₁ → B₂ → Prop)
    [DecidableRel G.Adj] [DecidableRel G'.Adj] [DecidableRel (subJoinGraph G G' R).Adj]
    (xA : A → ℝ) (xB1 : B₁ → ℝ) (xB2 : B₂ → ℝ) (xC : C → ℝ) :
    (subJoinGraph G G' R).lapMatrix ℝ *ᵥ Sum.elim (Sum.elim xA xB1) (Sum.elim xB2 xC) =
      Sum.elim
        (G.lapMatrix ℝ *ᵥ Sum.elim xA xB1 +
          Sum.elim (0 : A → ℝ) (crossDegLeft R *ᵥ xB1 - crossAdjMatrix R *ᵥ xB2))
        (G'.lapMatrix ℝ *ᵥ Sum.elim xB2 xC +
          Sum.elim (-(crossAdjMatrix R)ᵀ *ᵥ xB1 + crossDegRight R *ᵥ xB2) (0 : C → ℝ)) := by
  rw [lapMatrix_subJoinGraph_eq_fromBlocks, Matrix.add_mulVec, fromBlocks_mulVec_elim,
    Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  ext ((a | i) | (j | c)) <;> simp [fromBlocks_mulVec_elim, Matrix.neg_mulVec, sub_eq_add_neg]

theorem crossDegLeft_mulVec_one {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (R : B₁ → B₂ → Prop) : crossDegLeft R *ᵥ (1 : B₁ → ℝ) = crossAdjMatrix R *ᵥ (1 : B₂ → ℝ) := by
  classical
  ext i; simp [Matrix.mulVec, dotProduct, crossDegLeft_apply]

theorem crossDegRight_mulVec_one {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (R : B₁ → B₂ → Prop) :
    crossDegRight R *ᵥ (1 : B₂ → ℝ) = (crossAdjMatrix R)ᵀ *ᵥ (1 : B₁ → ℝ) := by
  classical
  ext j; simp [Matrix.mulVec, dotProduct, crossDegRight_apply]

/-- **Theorem 6.4 (`ck.tex:1078-1090`)**: `crossLapBlock R = (crossBipartiteGraph R).lapMatrix ℝ`.
-/
theorem crossLapBlock_eq_lapMatrix {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    [DecidableEq B₁] [DecidableEq B₂] (R : B₁ → B₂ → Prop)
    [DecidableRel (crossBipartiteGraph R).Adj] :
    crossLapBlock R = (crossBipartiteGraph R).lapMatrix ℝ := by
  classical
  ext u v; rcases u with i | j <;> rcases v with i' | j' <;>
    simp only [lapMatrix_apply_eq, crossLapBlock_apply_inl_inl, crossLapBlock_apply_inl_inr,
      crossLapBlock_apply_inr_inl, crossLapBlock_apply_inr_inr, crossDegLeft_apply,
      crossDegRight_apply, crossAdjMatrix_apply, crossBipartiteGraph_adj_inl_inl,
      crossBipartiteGraph_adj_inr_inr, crossBipartiteGraph_adj_inl_inr,
      crossBipartiteGraph_adj_inr_inl, Fintype.sum_sum_type, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero,
      sub_zero, zero_sub]

/-- **Theorem 6.4 (`ck.tex:1078-1090`)**: `crossLapBlock R` is a generalized Laplacian of
`crossBipartiteGraph R`, annihilates `1`, and is positive semidefinite. -/
theorem isGeneralizedLaplacian_crossLapBlock {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (R : B₁ → B₂ → Prop) : (crossBipartiteGraph R).IsGeneralizedLaplacian (crossLapBlock R) := by
  classical
  rw [crossLapBlock_eq_lapMatrix]; exact SimpleGraph.isGeneralizedLaplacian_lapMatrix _

theorem crossLapBlock_mulVec_one {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (R : B₁ → B₂ → Prop) : crossLapBlock R *ᵥ (1 : B₁ ⊕ B₂ → ℝ) = 0 := by
  classical
  rw [crossLapBlock_eq_lapMatrix]; exact SimpleGraph.lapMatrix_mulVec_one_eq_zero ℝ _

theorem posSemidef_crossLapBlock {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (R : B₁ → B₂ → Prop) : (crossLapBlock R).PosSemidef :=
  (isGeneralizedLaplacian_crossLapBlock R).posSemidef_of_mulVec_one_eq_zero
    (crossLapBlock_mulVec_one R)

end BlockLaplacian

/-! ### Theorem 6.5 (Repaired): Boundary Orthogonality and `|B₁| = 1` Rigidity -/

section Theorem65

variable {A B₁ B₂ C : Type*}

/-- General `B₁` cross-coupling orthogonality identity (`ck.tex:1095-1101`). -/
theorem crossCoupling_dotProduct_eq_zero [Fintype A] [Fintype B₁] [Fintype B₂] [Fintype C]
    [DecidableEq A] [DecidableEq B₁] [DecidableEq B₂] [DecidableEq C]
    {G : SimpleGraph (A ⊕ B₁)} [DecidableRel G.Adj] {G' : SimpleGraph (B₂ ⊕ C)}
    {R : B₁ → B₂ → Prop} [DecidableRel (subJoinGraph G G' R).Adj]
    {lam : ℝ} {X X₁ : A ⊕ B₁ → ℝ} {X₂ : B₂ ⊕ C → ℝ} (hGX : G.lapMatrix ℝ *ᵥ X = lam • X)
    (hG'' : (subJoinGraph G G' R).lapMatrix ℝ *ᵥ Sum.elim X₁ X₂ = lam • Sum.elim X₁ X₂) :
    (X ∘ Sum.inr) ⬝ᵥ
      (crossDegLeft R *ᵥ (X₁ ∘ Sum.inr) - crossAdjMatrix R *ᵥ (X₂ ∘ Sum.inl)) = 0 := by
  classical
  let r : A ⊕ B₁ → ℝ :=
    Sum.elim 0 (crossDegLeft R *ᵥ (X₁ ∘ Sum.inr) - crossAdjMatrix R *ᵥ (X₂ ∘ Sum.inl))
  have htop : G.lapMatrix ℝ *ᵥ X₁ + r = lam • X₁ := by
    have hm := subJoinGraph_lapMatrix_mulVec_elim G G' R
      (X₁ ∘ Sum.inl) (X₁ ∘ Sum.inr) (X₂ ∘ Sum.inl) (X₂ ∘ Sum.inr)
    rw [sum_elim_eq_self, sum_elim_eq_self, hG''] at hm
    ext u; exact (congr_fun hm (Sum.inl u)).symm
  have hdot := congr_arg (X ⬝ᵥ ·) htop
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
  have hsym : X ⬝ᵥ (G.lapMatrix ℝ *ᵥ X₁) = lam * (X ⬝ᵥ X₁) := by
    nth_rw 1 [← (G.isSymm_lapMatrix ℝ).eq]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hGX, smul_dotProduct, smul_eq_mul]
  rw [hsym] at hdot
  simpa [dotProduct, r, Fintype.sum_sum_type] using (show X ⬝ᵥ r = 0 by linarith)

/-- **Theorem 6.5 (repaired, `ck.tex:1095-1101`)**: when `|B₁| = 1` (unique `v₀`), `lam` has a
1-dimensional eigenspace spanned by `X`, and `X (Sum.inr v₀) ≠ 0`, any eigenvector `Sum.elim X₁ X₂`
of `subJoinGraph G G' R` for `lam` satisfies `∃ α : ℝ, X₁ = α • X`. -/
theorem exists_smul_eq_of_card_eq_one_eigenspace [Fintype A] [Fintype B₁] [Fintype B₂] [Fintype C]
    [DecidableEq A] [DecidableEq B₁] [DecidableEq B₂] [DecidableEq C]
    {G : SimpleGraph (A ⊕ B₁)} [DecidableRel G.Adj] {G' : SimpleGraph (B₂ ⊕ C)}
    {R : B₁ → B₂ → Prop} [DecidableRel (subJoinGraph G G' R).Adj]
    (hcard : Fintype.card B₁ = 1) (v₀ : B₁) {lam : ℝ} {X X₁ : A ⊕ B₁ → ℝ} {X₂ : B₂ ⊕ C → ℝ}
    (hGX : G.lapMatrix ℝ *ᵥ X = lam • X)
    (huniq : ∀ y : A ⊕ B₁ → ℝ, G.lapMatrix ℝ *ᵥ y = lam • y → ∃ α : ℝ, y = α • X)
    (hv₀ : X (Sum.inr v₀) ≠ 0)
    (hG'' : (subJoinGraph G G' R).lapMatrix ℝ *ᵥ Sum.elim X₁ X₂ = lam • Sum.elim X₁ X₂) :
    ∃ α : ℝ, X₁ = α • X := by
  classical
  have hsub : Subsingleton B₁ := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hsingle : X (Sum.inr v₀) *
      (crossDegLeft R *ᵥ (X₁ ∘ Sum.inr) - crossAdjMatrix R *ᵥ (X₂ ∘ Sum.inl)) v₀ = 0 := by
    simpa [dotProduct, Finset.sum_eq_single v₀
      (fun i _ hi ↦ absurd (hsub.elim i v₀) hi) (fun h ↦ absurd (Finset.mem_univ v₀) h)]
      using crossCoupling_dotProduct_eq_zero hGX hG''
  have hdefect : (crossDegLeft R *ᵥ (X₁ ∘ Sum.inr) - crossAdjMatrix R *ᵥ (X₂ ∘ Sum.inl)) v₀ = 0 :=
    (mul_eq_zero.mp hsingle).resolve_left hv₀
  have hm := subJoinGraph_lapMatrix_mulVec_elim G G' R
    (X₁ ∘ Sum.inl) (X₁ ∘ Sum.inr) (X₂ ∘ Sum.inl) (X₂ ∘ Sum.inr)
  rw [sum_elim_eq_self, sum_elim_eq_self, hG''] at hm
  refine huniq X₁ (by
    ext (a | i)
    · simpa using (congr_fun hm (Sum.inl (Sum.inl a))).symm
    · have hi := congr_fun hm (Sum.inl (Sum.inr i)); cases hsub.elim i v₀
      simpa [hdefect] using hi.symm)

theorem eq_of_card_eq_one_eigenspace [Fintype A] [Fintype B₁] [Fintype B₂] [Fintype C]
    [DecidableEq A] [DecidableEq B₁] [DecidableEq B₂] [DecidableEq C]
    {G : SimpleGraph (A ⊕ B₁)} [DecidableRel G.Adj] {G' : SimpleGraph (B₂ ⊕ C)}
    {R : B₁ → B₂ → Prop} [DecidableRel (subJoinGraph G G' R).Adj]
    (hcard : Fintype.card B₁ = 1) (v₀ : B₁) {lam : ℝ} {X X₁ : A ⊕ B₁ → ℝ} {X₂ : B₂ ⊕ C → ℝ}
    (hGX : G.lapMatrix ℝ *ᵥ X = lam • X)
    (huniq : ∀ y : A ⊕ B₁ → ℝ, G.lapMatrix ℝ *ᵥ y = lam • y → ∃ α : ℝ, y = α • X)
    (hv₀ : X (Sum.inr v₀) ≠ 0) (hmatch : X₁ (Sum.inr v₀) = X (Sum.inr v₀))
    (hG'' : (subJoinGraph G G' R).lapMatrix ℝ *ᵥ Sum.elim X₁ X₂ = lam • Sum.elim X₁ X₂) :
    X₁ = X := by
  obtain ⟨α, rfl⟩ := exists_smul_eq_of_card_eq_one_eigenspace hcard v₀ hGX huniq hv₀ hG''
  have hα : α * X (Sum.inr v₀) = 1 * X (Sum.inr v₀) := by simpa using hmatch
  simp [mul_right_cancel₀ hv₀ hα]

/-- **Theorem 6.5 (`finrank = 1` formulation)**: `dim ker(G.lapMatrix ℝ - lam • 1) = 1`
together with `|B₁| = 1` and `X (Sum.inr v₀) ≠ 0` forces `∃ α : ℝ, X₁ = α • X`. -/
theorem exists_smul_eq_of_card_eq_one_finrank [Fintype A] [Fintype B₁] [Fintype B₂] [Fintype C]
    [DecidableEq A] [DecidableEq B₁] [DecidableEq B₂] [DecidableEq C]
    {G : SimpleGraph (A ⊕ B₁)} [DecidableRel G.Adj] {G' : SimpleGraph (B₂ ⊕ C)}
    {R : B₁ → B₂ → Prop} [DecidableRel (subJoinGraph G G' R).Adj]
    (hcard : Fintype.card B₁ = 1) (v₀ : B₁) {lam : ℝ} {X X₁ : A ⊕ B₁ → ℝ} {X₂ : B₂ ⊕ C → ℝ}
    (hGX : G.lapMatrix ℝ *ᵥ X = lam • X)
    (hdim : Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ - lam • (1 : Matrix (A ⊕ B₁)
      (A ⊕ B₁) ℝ)).toLin') = 1) (hv₀ : X (Sum.inr v₀) ≠ 0)
    (hG'' : (subJoinGraph G G' R).lapMatrix ℝ *ᵥ Sum.elim X₁ X₂ = lam • Sum.elim X₁ X₂) :
    ∃ α : ℝ, X₁ = α • X := by
  refine exists_smul_eq_of_card_eq_one_eigenspace hcard v₀ hGX (fun y hy ↦ ?_) hv₀ hG''
  let K := LinearMap.ker (G.lapMatrix ℝ - lam • (1 : Matrix (A ⊕ B₁) (A ⊕ B₁) ℝ)).toLin'
  have memK : ∀ z, G.lapMatrix ℝ *ᵥ z = lam • z → z ∈ K := fun z hz ↦ by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hz, sub_self]
  have hX0 : (⟨X, memK X hGX⟩ : K) ≠ 0 :=
    fun h0 ↦ hv₀ (by simpa using congr_fun (congr_arg Subtype.val h0) (Sum.inr v₀))
  obtain ⟨α, hα⟩ := finrank_eq_one_iff_of_ne_zero' ⟨X, memK X hGX⟩ hX0 |>.mp hdim ⟨y, memK y hy⟩
  exact ⟨α, (congr_arg Subtype.val hα).symm⟩

end Theorem65

/-! ### Theorem 6.6: Schur Complement Reduction, Generalized Laplacian, and Spectrum -/

section Theorem66

theorem isUnit_crossDegLeft {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂] [DecidableEq B₁]
    {R : B₁ → B₂ → Prop} (hR : ∀ i : B₁, ∃ j : B₂, R i j) : IsUnit (crossDegLeft R) := by
  classical
  rw [crossDegLeft_def, Matrix.isUnit_diagonal]
  exact Pi.isUnit_iff.mpr fun i ↦ by
    simpa [crossDegLeft_apply_same] using (crossDegLeft_diag_pos hR i).ne'

theorem crossDegLeft_inv_mulVec_cancel {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂] [DecidableEq B₁]
    {R : B₁ → B₂ → Prop} (hR : ∀ i : B₁, ∃ j : B₂, R i j) (v : B₁ → ℝ) :
    (crossDegLeft R)⁻¹ *ᵥ (crossDegLeft R *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_crossDegLeft hR)),
    Matrix.one_mulVec]

theorem crossDegLeft_mulVec_inv_cancel {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂] [DecidableEq B₁]
    {R : B₁ → B₂ → Prop} (hR : ∀ i : B₁, ∃ j : B₂, R i j) (v : B₁ → ℝ) :
    crossDegLeft R *ᵥ ((crossDegLeft R)⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_crossDegLeft hR)),
    Matrix.one_mulVec]

/-- **Theorem 6.6, Schur reduction (`\label{gpg1}`, `\label{eigy}`, `ck.tex:1129-1163`)**:
under `∀ i, ∃ j, R i j`, if `Sum.elim (Sum.elim xA xB1) (Sum.elim xB2 xC)` and
`Sum.elim xA xB1` are `lam`-eigenvectors of `G''` and `G`, then `xB1 = a⁻¹ *ᵥ (b *ᵥ xB2)` and
`(bar{Δ} + L') *ᵥ Sum.elim xB2 xC = lam • Sum.elim xB2 xC`. -/
theorem schurReduction_of_isLapEigenvector
    {A B₁ B₂ C : Type*} [Fintype A] [Fintype B₁] [Fintype B₂] [Fintype C]
    [DecidableEq A] [DecidableEq B₁] [DecidableEq B₂] [DecidableEq C]
    {G : SimpleGraph (A ⊕ B₁)} [DecidableRel G.Adj]
    {G' : SimpleGraph (B₂ ⊕ C)} [DecidableRel G'.Adj]
    {R : B₁ → B₂ → Prop} [DecidableRel (subJoinGraph G G' R).Adj]
    (hR : ∀ i : B₁, ∃ j : B₂, R i j)
    {lam : ℝ} {xA : A → ℝ} {xB1 : B₁ → ℝ} {xB2 : B₂ → ℝ} {xC : C → ℝ}
    (hGX : G.lapMatrix ℝ *ᵥ Sum.elim xA xB1 = lam • Sum.elim xA xB1)
    (hG'' : (subJoinGraph G G' R).lapMatrix ℝ *ᵥ Sum.elim (Sum.elim xA xB1) (Sum.elim xB2 xC) =
      lam • Sum.elim (Sum.elim xA xB1) (Sum.elim xB2 xC)) :
    xB1 = (crossDegLeft R)⁻¹ *ᵥ (crossAdjMatrix R *ᵥ xB2) ∧
      (crossSchurExt R + G'.lapMatrix ℝ) *ᵥ Sum.elim xB2 xC = lam • Sum.elim xB2 xC := by
  classical
  have hm := subJoinGraph_lapMatrix_mulVec_elim G G' R xA xB1 xB2 xC
  rw [hG'', hGX] at hm
  have htop : crossDegLeft R *ᵥ xB1 = crossAdjMatrix R *ᵥ xB2 := by
    ext i; have hi := congr_fun hm (Sum.inl (Sum.inr i)); simp at hi; linarith
  have hxB1 : xB1 = (crossDegLeft R)⁻¹ *ᵥ (crossAdjMatrix R *ᵥ xB2) := by
    simpa [crossDegLeft_inv_mulVec_cancel hR] using congr_arg ((crossDegLeft R)⁻¹ *ᵥ ·) htop
  refine ⟨hxB1, ?_⟩
  ext (j | c)
  · have hj := congr_fun hm (Sum.inr (Sum.inl j))
    simp only [Sum.elim_inr, Pi.add_apply, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
      Matrix.neg_mulVec, Pi.neg_apply] at hj
    rw [Matrix.add_mulVec, crossSchurExt_mulVec, crossSchurMatrix_def, Matrix.mul_assoc,
      Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hxB1]
    simp only [Pi.add_apply, Sum.elim_inl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · have hc := congr_fun hm (Sum.inr (Sum.inr c))
    simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply, add_zero, Pi.smul_apply,
      smul_eq_mul] at hc
    rw [Matrix.add_mulVec, crossSchurExt_mulVec, Pi.add_apply, Sum.elim_inr, Pi.zero_apply,
      zero_add]; exact hc.symm

/-- Rational-valued Schur complement matrix `Δ_ℚ = c_ℚ - b_ℚᵀ * a_ℚ⁻¹ * b_ℚ`. -/
noncomputable def crossSchurMatrixRat {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (R : B₁ → B₂ → Prop) : Matrix B₂ B₂ ℚ :=
  let _ := Classical.decEq B₁; let _ := Classical.decEq B₂
  let _ : ∀ i j, Decidable (R i j) := fun i j ↦ Classical.propDecidable (R i j)
  let aQ : Matrix B₁ B₁ ℚ := Matrix.diagonal (fun i ↦ ∑ j : B₂, if R i j then (1 : ℚ) else 0)
  let cQ : Matrix B₂ B₂ ℚ := Matrix.diagonal (fun j ↦ ∑ i : B₁, if R i j then (1 : ℚ) else 0)
  let bQ : Matrix B₁ B₂ ℚ := Matrix.of (fun i j ↦ if R i j then (1 : ℚ) else 0)
  cQ - bQᵀ * aQ⁻¹ * bQ

theorem crossSchurMatrix_eq_map_rat {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (R : B₁ → B₂ → Prop) : crossSchurMatrix R = (crossSchurMatrixRat R).map (algebraMap ℚ ℝ) := by
  classical
  let aQ : Matrix B₁ B₁ ℚ := Matrix.diagonal (fun i ↦ ∑ j : B₂, if R i j then (1 : ℚ) else 0)
  let cQ : Matrix B₂ B₂ ℚ := Matrix.diagonal (fun j ↦ ∑ i : B₁, if R i j then (1 : ℚ) else 0)
  let bQ : Matrix B₁ B₂ ℚ := Matrix.of (fun i j ↦ if R i j then (1 : ℚ) else 0)
  have hc_map : crossDegRight R = cQ.map (algebraMap ℚ ℝ) := by
    ext j j'; by_cases h : j = j' <;> simp [cQ, h]
  have hb_map : crossAdjMatrix R = bQ.map (algebraMap ℚ ℝ) := by ext i j; simp [bQ]
  have hainv : (crossDegLeft R)⁻¹ = aQ⁻¹.map (algebraMap ℚ ℝ) := by
    by_cases hL : ∀ i : B₁, ∃ j : B₂, R i j
    · have haQ_pos : ∀ i : B₁, aQ i i ≠ 0 := fun i ↦ by
        obtain ⟨j₀, hj₀⟩ := hL i; dsimp only [aQ]; rw [Matrix.diagonal_apply_eq]
        exact (Finset.sum_pos' (fun j _ ↦ by split_ifs <;> positivity) ⟨j₀, Finset.mem_univ j₀,
          by rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj₀ h)]; exact one_pos⟩).ne'
      have haQ_inv : aQ⁻¹ = Matrix.diagonal (fun i ↦ (aQ i i)⁻¹) := by
        apply Matrix.inv_eq_right_inv
        nth_rw 1 [show aQ = Matrix.diagonal (fun i ↦ aQ i i) from by simp [aQ]]
        rw [Matrix.diagonal_mul_diagonal]; ext i i'
        by_cases h : i = i'
        · subst h; simp [mul_inv_cancel₀ (haQ_pos i)]
        · simp [h]
      rw [crossDegLeft_inv_eq hL, haQ_inv]
      ext i i'; by_cases h : i = i' <;> simp [h, aQ, crossDegLeft_apply_same]
    · push Not at hL; obtain ⟨i₀, hi₀⟩ := hL
      have hdetQ : ¬ IsUnit aQ.det := by
        rw [Matrix.det_diagonal, isUnit_iff_ne_zero, not_not]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      have hdetR : ¬ IsUnit (crossDegLeft R).det := by
        rw [crossDegLeft_def, Matrix.det_diagonal, isUnit_iff_ne_zero, not_not]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdetQ,
        Matrix.nonsing_inv_apply_not_isUnit _ hdetR, Matrix.map_zero _ (map_zero _)]
  rw [crossSchurMatrix_def, hc_map, hb_map, hainv]
  change cQ.map (algebraMap ℚ ℝ) -
      (bQ.map (algebraMap ℚ ℝ))ᵀ * aQ⁻¹.map (algebraMap ℚ ℝ) * bQ.map (algebraMap ℚ ℝ) =
    (cQ - bQᵀ * aQ⁻¹ * bQ).map (algebraMap ℚ ℝ)
  ext j₁ j₂; simp [Matrix.sub_apply, Matrix.mul_apply]

theorem isSymm_crossSchurMatrix {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (R : B₁ → B₂ → Prop) : (crossSchurMatrix R).IsSymm := by
  classical
  rw [crossSchurMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, (isSymm_crossDegRight R).eq,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, (isSymm_crossDegLeft R).eq, Matrix.mul_assoc]

theorem crossSchurMatrix_mulVec_one {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {R : B₁ → B₂ → Prop} (hL : ∀ i : B₁, ∃ j : B₂, R i j) :
    crossSchurMatrix R *ᵥ (1 : B₂ → ℝ) = 0 := by classical
  ext j₁
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply,
    crossSchurMatrix_apply hL, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [Finset.sum_comm, sub_eq_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : R i j₁
  · simp only [hi, true_and, ↓reduceIte]
    have hinv : (1 : ℝ) = (∑ j₂ : B₂, if R i j₂ then (1 : ℝ) else 0) * (crossDegLeft R i i)⁻¹ := by
      rw [← crossDegLeft_apply_same]; exact (mul_inv_cancel₀ (crossDegLeft_diag_pos hL i).ne').symm
    rw [hinv, Finset.sum_mul]; exact Finset.sum_congr rfl fun j₂ _ ↦ by split_ifs <;> simp
  · simp [hi]

theorem crossSchurMatrix_nonpos_of_ne {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {R : B₁ → B₂ → Prop} (hL : ∀ i : B₁, ∃ j : B₂, R i j) {j₁ j₂ : B₂} (hne : j₁ ≠ j₂) :
    crossSchurMatrix R j₁ j₂ ≤ 0 := by classical
  rw [crossSchurMatrix_apply hL, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_sub,
    neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦ by
    split_ifs; exacts [inv_nonneg.mpr (crossDegLeft_diag_pos hL i).le, le_rfl]

/-- **Theorem 6.6 (`ck.tex:1141-1153`)**: under `∀ i, ∃ j, R i j`, `crossSchurMatrix R` is a
generalized Laplacian of `schurInducedGraph R`, hence positive semidefinite. -/
theorem isGeneralizedLaplacian_crossSchurMatrix {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {R : B₁ → B₂ → Prop} (hL : ∀ i : B₁, ∃ j : B₂, R i j) :
    (schurInducedGraph R).IsGeneralizedLaplacian (crossSchurMatrix R) := by classical
  rw [SimpleGraph.isGeneralizedLaplacian_iff]
  refine ⟨isSymm_crossSchurMatrix R, fun j₁ j₂ hne hnadj ↦ ?_, fun j₁ j₂ hne hadj ↦ ?_⟩
  · rw [schurInducedGraph_adj, not_and, not_exists] at hnadj
    rw [crossSchurMatrix_apply hL, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_sub,
      neg_eq_zero]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hnadj hne i]
  · rw [schurInducedGraph_adj] at hadj; obtain ⟨i₀, hi₀1, hi₀2⟩ := hadj.2
    rw [crossSchurMatrix_apply hL, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_sub,
      neg_lt_zero]; exact Finset.sum_pos'
      (fun i _ ↦ by split_ifs; exacts [inv_nonneg.mpr (crossDegLeft_diag_pos hL i).le, le_rfl])
      ⟨i₀, Finset.mem_univ i₀, by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi₀1, hi₀2⟩ h), inv_pos]
        exact crossDegLeft_diag_pos hL i₀⟩

theorem posSemidef_crossSchurMatrix {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {R : B₁ → B₂ → Prop} (hL : ∀ i : B₁, ∃ j : B₂, R i j) : (crossSchurMatrix R).PosSemidef :=
  (isGeneralizedLaplacian_crossSchurMatrix hL).posSemidef_of_mulVec_one_eq_zero
    (crossSchurMatrix_mulVec_one hL)

theorem exists_denominator_clear_crossSchurMatrix {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (R : B₁ → B₂ → Prop) :
    ∃ D : ℕ, 0 < D ∧ ∀ j₁ j₂ : B₂, ∃ z : ℤ, (D : ℝ) * crossSchurMatrix R j₁ j₂ = z := by
  classical
  let denom : B₂ × B₂ → ℕ := fun p ↦ (crossSchurMatrixRat R p.1 p.2).den
  refine ⟨∏ p : B₂ × B₂, denom p, Finset.prod_pos fun p _ ↦ (crossSchurMatrixRat R p.1 p.2).pos,
    fun j₁ j₂ ↦ ?_⟩
  obtain ⟨k, hk⟩ : denom (j₁, j₂) ∣ ∏ p : B₂ × B₂, denom p :=
    Finset.dvd_prod_of_mem denom (Finset.mem_univ (j₁, j₂))
  dsimp only [denom] at hk
  refine ⟨(k : ℤ) * (crossSchurMatrixRat R j₁ j₂).num, ?_⟩
  have hq : crossSchurMatrix R j₁ j₂ =
      ((crossSchurMatrixRat R j₁ j₂).num : ℝ) / ((crossSchurMatrixRat R j₁ j₂).den : ℝ) := by
    rw [crossSchurMatrix_eq_map_rat, Matrix.map_apply, eq_ratCast]
    exact_mod_cast (Rat.num_div_den (crossSchurMatrixRat R j₁ j₂)).symm
  have hden_ne : ((crossSchurMatrixRat R j₁ j₂).den : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (crossSchurMatrixRat R j₁ j₂).den_nz
  rw [hq, hk]; push_cast; field_simp [hden_ne]

/-- **Theorem 6.6, repaired spectrum (`ck.tex:1154-1156`)**: if `0 < D` clears denominators of
`crossSchurMatrix R` to integers, then every eigenvalue `μ` of `crossSchurMatrix R` satisfies
`∃ m : ℤ, (D : ℝ) * μ = m` or `Irrational μ`. -/
theorem denominatorCleared_eigenvalue_int_or_irrational {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (R : B₁ → B₂ → Prop) {D : ℕ} (_hD : 0 < D)
    (hZ : ∀ j₁ j₂ : B₂, ∃ z : ℤ, (D : ℝ) * crossSchurMatrix R j₁ j₂ = z)
    {μ : ℝ} (hμ : ∃ v : B₂ → ℝ, v ≠ 0 ∧ crossSchurMatrix R *ᵥ v = μ • v) :
    (∃ m : ℤ, (D : ℝ) * μ = m) ∨ Irrational μ := by classical
  by_cases hirr : Irrational μ
  · exact Or.inr hirr
  · left; rw [irrational_iff_ne_rational] at hirr; push Not at hirr
    obtain ⟨a, b, _hb, rfl⟩ := hirr
    let r : ℚ := (D : ℚ) * ((a : ℚ) / (b : ℚ))
    have hDμ : (D : ℝ) * ((a : ℝ) / (b : ℝ)) = (r : ℝ) := by simp [r]
    let Z : Matrix B₂ B₂ ℤ := Matrix.of fun j₁ j₂ ↦ Classical.choose (hZ j₁ j₂)
    have hmap : Z.map (Int.castRingHom ℝ) = (D : ℝ) • crossSchurMatrix R := by
      ext j₁ j₂; simpa [Z] using (Classical.choose_spec (hZ j₁ j₂)).symm
    obtain ⟨v, hv0, hv⟩ := hμ
    have hv_Z : (Z.map (Int.castRingHom ℝ)) *ᵥ v = (r : ℝ) • v := by
      rw [hmap, Matrix.smul_mulVec, hv, smul_smul, hDμ]
    have hdet : (Matrix.scalar B₂ (r : ℝ) - Z.map (Int.castRingHom ℝ)).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, ?_⟩
      rw [Matrix.sub_mulVec, hv_Z, Matrix.scalar_apply]; ext j; simp
    have hrootR : (Z.charpoly.map (Int.castRingHom ℝ)).IsRoot (r : ℝ) := by
      rw [← Matrix.charpoly_map, Polynomial.IsRoot.def, Matrix.eval_charpoly]; exact hdet
    have haevalQ : Polynomial.aeval ((r.num : ℚ) / (r.den : ℚ)) Z.charpoly = 0 := by
      rw [Rat.num_div_den]
      have hcast : ((Polynomial.aeval r Z.charpoly : ℚ) : ℝ) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        rw [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range] at hrootR
        push_cast; simpa using hrootR
      exact Rat.cast_eq_zero.mp hcast
    have hdvd : (r.den : ℤ) ∣ Z.charpoly.leadingCoeff :=
      (rational_root_dvd_coeff_zero_and_leadingCoeff Z.charpoly
        (Nat.cast_ne_zero.mpr r.den_nz) (Int.isCoprime_iff_gcd_eq_one.mpr r.reduced) haevalQ).2
    rw [(Matrix.charpoly_monic Z).leadingCoeff] at hdvd
    have hden_one : r.den = 1 := Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hdvd)
    refine ⟨r.num, ?_⟩
    have hr_int : r = (r.num : ℚ) := by simpa [hden_one] using (Rat.num_div_den r).symm
    rw [hDμ]; exact_mod_cast hr_int

/-- Counterexample to `ck.tex:1154-1156`: `crossSchurMatrix R` has rational non-integer
eigenvalue `2 / 3` on `Fin 2 → Fin 4 → Prop` (`0 ~ {0, 1, 2}`, `1 ~ {0, 1, 3}`). -/
theorem crossSchurMatrix_rational_noninteger_eigenvalue :
    let R : Fin 2 → Fin 4 → Prop := fun i j ↦
      (i = 0 ∧ j.val < 3) ∨ (i = 1 ∧ (j.val < 2 ∨ j.val = 3))
    let v : Fin 4 → ℝ := ![0, 0, 1, -1]
    v ≠ 0 ∧ crossSchurMatrix R *ᵥ v = ((2 : ℝ) / 3) • v ∧
      ¬ (∃ m : ℤ, (2 : ℝ) / 3 = m) ∧ ¬ Irrational ((2 : ℝ) / 3) := by
  intro R v
  have hL : ∀ i : Fin 2, ∃ j : Fin 4, R i j := fun i ↦ by
    fin_cases i; exacts [⟨0, Or.inl ⟨rfl, by omega⟩⟩, ⟨0, Or.inr ⟨rfl, Or.inl (by omega)⟩⟩]
  have hd0 : crossDegLeft R 0 0 = 3 := by
    rw [crossDegLeft_apply_same, Fin.sum_univ_four]; simp [R]; norm_num
  have hd1 : crossDegLeft R 1 1 = 3 := by
    rw [crossDegLeft_apply_same, Fin.sum_univ_four]; simp [R]; norm_num
  refine ⟨ne_zero_at (f := v) 2 (by simp [v]), ?_, ?_, ?_⟩
  · ext j; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [crossSchurMatrix_apply hL, Fin.sum_univ_two, hd0, hd1, Pi.smul_apply, smul_eq_mul]
    fin_cases j <;> simp [v, R] <;> norm_num
  · rintro ⟨m, hm⟩
    have hq : (2 : ℤ) = 3 * m := by exact_mod_cast (by push_cast; linarith : (2 : ℝ) = (3 * m : ℤ))
    omega
  · rw [irrational_iff_ne_rational]; push Not; exact ⟨2, 3, by norm_num, rfl⟩

end Theorem66

/-! ### Four Cases, Schur Quadratic Form, and Theorem 6.7 (Repaired) -/

section CasesAndTheorem67

variable {A B₁ B₂ C : Type*}

/-- **Case (i) (`ck.tex:1167`)**: when `subJoinGraph G G' R` is connected and `lam = 0`, any
`0`-eigenvector `X''` is constant across both `G` and `G'`. -/
theorem subJoinGraph_eigenvector_const_of_zero [Fintype A] [Fintype B₁] [Fintype B₂] [Fintype C]
    [DecidableEq ((A ⊕ B₁) ⊕ (B₂ ⊕ C))]
    {G : SimpleGraph (A ⊕ B₁)} {G' : SimpleGraph (B₂ ⊕ C)} {R : B₁ → B₂ → Prop}
    [DecidableRel (subJoinGraph G G' R).Adj]
    (hconn : (subJoinGraph G G' R).Connected) {X'' : (A ⊕ B₁) ⊕ (B₂ ⊕ C) → ℝ}
    (hzero : (subJoinGraph G G' R).lapMatrix ℝ *ᵥ X'' = (0 : ℝ) • X'') :
    ∀ u v : (A ⊕ B₁) ⊕ (B₂ ⊕ C), X'' u = X'' v := by
  rw [zero_smul, SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable] at hzero
  exact fun u v ↦ hzero u v (hconn u v)

/-- **Schur quadratic form identity**: under `∀ i, ∃ j, R i j`, if `xB1 = a⁻¹ *ᵥ (b *ᵥ xB2)`,
then `xB2 ⬝ᵥ (Δ *ᵥ xB2) = ∑ i j, if R i j then (xB2 j - xB1 i)^2 else 0`. -/
theorem dotProduct_crossSchurMatrix_mulVec_of_eq [Fintype B₁] [Fintype B₂]
    {R : B₁ → B₂ → Prop} [∀ i j, Decidable (R i j)] (hL : ∀ i : B₁, ∃ j : B₂, R i j)
    (xB1 : B₁ → ℝ) (xB2 : B₂ → ℝ)
    (hxB1 : ∀ i : B₁, xB1 i = (∑ j : B₂, if R i j then xB2 j else 0) / crossDegLeft R i i) :
    xB2 ⬝ᵥ (crossSchurMatrix R *ᵥ xB2) =
      ∑ i : B₁, ∑ j : B₂, if R i j then (xB2 j - xB1 i) ^ 2 else 0 := by
  let _ := Classical.decEq B₁; let _ := Classical.decEq B₂
  have hrow : ∀ i : B₁, ∑ j : B₂, (if R i j then (xB2 j - xB1 i) ^ 2 else 0) =
      (∑ j : B₂, if R i j then xB2 j ^ 2 else 0) -
        (crossDegLeft R i i)⁻¹ * (∑ j : B₂, if R i j then xB2 j else 0) ^ 2 := fun i ↦ by
    have h1 : ∀ j : B₂, (if R i j then (xB2 j - xB1 i) ^ 2 else 0) =
        (if R i j then xB2 j ^ 2 else 0) - 2 * xB1 i * (if R i j then xB2 j else 0) +
          xB1 i ^ 2 * (if R i j then (1 : ℝ) else 0) := fun j ↦ by split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← crossDegLeft_apply_same R i, hxB1 i]
    field_simp [(crossDegLeft_diag_pos hL i).ne']; ring
  have hc : (∑ i : B₁, ∑ j : B₂, if R i j then xB2 j ^ 2 else 0) =
      xB2 ⬝ᵥ (crossDegRight R *ᵥ xB2) := by
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, crossDegRight_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have hb : (∑ i : B₁, (crossDegLeft R i i)⁻¹ * (∑ j : B₂, if R i j then xB2 j else 0) ^ 2) =
      xB2 ⬝ᵥ (((crossAdjMatrix R)ᵀ * (crossDegLeft R)⁻¹ * crossAdjMatrix R) *ᵥ xB2) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, crossDegLeft_inv_eq hL]
    simp only [dotProduct, Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (crossAdjMatrix R *ᵥ xB2) i = ∑ j : B₂, if R i j then xB2 j else 0 by
      simp [Matrix.mulVec, dotProduct]]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_sub_distrib, hc, hb,
    crossSchurMatrix_def, Matrix.sub_mulVec, dotProduct_sub]

theorem dotProduct_crossSchurMatrix_mulVec [Fintype B₁] [Fintype B₂] [DecidableEq B₁]
    {R : B₁ → B₂ → Prop} [∀ i j, Decidable (R i j)] (hL : ∀ i : B₁, ∃ j : B₂, R i j)
    (xB2 : B₂ → ℝ) :
    let xB1 := (crossDegLeft R)⁻¹ *ᵥ (crossAdjMatrix R *ᵥ xB2)
    xB2 ⬝ᵥ (crossSchurMatrix R *ᵥ xB2) =
      ∑ i : B₁, ∑ j : B₂, if R i j then (xB2 j - xB1 i) ^ 2 else 0 := by
  refine dotProduct_crossSchurMatrix_mulVec_of_eq hL _ xB2 fun i ↦ ?_
  rw [crossDegLeft_inv_eq hL, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, crossAdjMatrix_apply, ite_mul, one_mul, zero_mul]; ring

/-- **Theorem 6.7, Part A (repaired, `\label{sliart}`, `ck.tex:1170-1197`)**: under
`∀ i, ∃ j, R i j`, from `L X = lam • X`, `L' X' = lam • X'`, and `L'' (Sum.elim X X')`,
`Δ *ᵥ X'_{B₂} = 0` and every `R i j` connects equal values `X (Sum.inr i) = X' (Sum.inl j)`. -/
theorem eq_of_rel_of_isLapEigenvector [Fintype A] [Fintype B₁] [Fintype B₂] [Fintype C]
    [DecidableEq A] [DecidableEq B₁] [DecidableEq B₂] [DecidableEq C]
    {G : SimpleGraph (A ⊕ B₁)} [DecidableRel G.Adj]
    {G' : SimpleGraph (B₂ ⊕ C)} [DecidableRel G'.Adj]
    {R : B₁ → B₂ → Prop} [DecidableRel (subJoinGraph G G' R).Adj]
    (hL : ∀ i : B₁, ∃ j : B₂, R i j) {lam : ℝ} {X : A ⊕ B₁ → ℝ} {X' : B₂ ⊕ C → ℝ}
    (hGX : G.lapMatrix ℝ *ᵥ X = lam • X) (hG'X' : G'.lapMatrix ℝ *ᵥ X' = lam • X')
    (hG'' : (subJoinGraph G G' R).lapMatrix ℝ *ᵥ Sum.elim X X' = lam • Sum.elim X X') :
    crossSchurMatrix R *ᵥ (X' ∘ Sum.inl) = 0 ∧
      ∀ (i : B₁) (j : B₂), R i j → X (Sum.inr i) = X' (Sum.inl j) := by classical
  have hGX' : G.lapMatrix ℝ *ᵥ Sum.elim (X ∘ Sum.inl) (X ∘ Sum.inr) =
      lam • Sum.elim (X ∘ Sum.inl) (X ∘ Sum.inr) := by rwa [sum_elim_eq_self]
  have hG''_e : (subJoinGraph G G' R).lapMatrix ℝ *ᵥ
      Sum.elim (Sum.elim (X ∘ Sum.inl) (X ∘ Sum.inr)) (Sum.elim (X' ∘ Sum.inl) (X' ∘ Sum.inr)) =
      lam • Sum.elim (Sum.elim (X ∘ Sum.inl) (X ∘ Sum.inr))
        (Sum.elim (X' ∘ Sum.inl) (X' ∘ Sum.inr)) := by rwa [sum_elim_eq_self, sum_elim_eq_self]
  obtain ⟨hxB1, hEig⟩ := schurReduction_of_isLapEigenvector hL hGX' hG''_e
  rw [sum_elim_eq_self, Matrix.add_mulVec, hG'X'] at hEig
  have hΔext : crossSchurExt R *ᵥ X' = 0 :=
    add_right_cancel (b := lam • X') (by simpa using hEig)
  have hbot : crossSchurMatrix R *ᵥ (X' ∘ Sum.inl) = 0 := by
    ext j; have hj := congr_fun hΔext (Sum.inl j)
    rw [← sum_elim_eq_self X', crossSchurExt_mulVec] at hj; exact hj
  refine ⟨hbot, fun i j hij ↦ ?_⟩
  have hquad := dotProduct_crossSchurMatrix_mulVec hL (X' ∘ Sum.inl)
  rw [← hxB1, hbot, dotProduct_zero] at hquad
  have hnn : ∀ a ∈ (Finset.univ : Finset B₁),
      0 ≤ ∑ b : B₂, if R a b then (X' (Sum.inl b) - X (Sum.inr a)) ^ 2 else 0 := fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hquad.symm i (Finset.mem_univ i)
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by split_ifs <;> positivity).mp hi0
    j (Finset.mem_univ j)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h), sq_eq_zero_iff, sub_eq_zero] at hj0
  exact hj0.symm

theorem eq_zero_of_rel_of_articulation [Fintype A] [Fintype B₁] [Fintype B₂] [Fintype C]
    [DecidableEq A] [DecidableEq B₁] [DecidableEq B₂] [DecidableEq C]
    {G : SimpleGraph (A ⊕ B₁)} [DecidableRel G.Adj] {G' : SimpleGraph (B₂ ⊕ C)}
    {R : B₁ → B₂ → Prop} [DecidableRel (subJoinGraph G G' R).Adj]
    (hL : ∀ i : B₁, ∃ j : B₂, R i j) {lam : ℝ} {X : A ⊕ B₁ → ℝ}
    (hGX : G.lapMatrix ℝ *ᵥ X = lam • X)
    (hG'' : (subJoinGraph G G' R).lapMatrix ℝ *ᵥ Sum.elim X 0 = lam • Sum.elim X 0)
    {i : B₁} {j : B₂} (hij : R i j) : X (Sum.inr i) = 0 :=
  let _ := Classical.decRel G'.Adj
  (eq_of_rel_of_isLapEigenvector hL hGX (by simp) hG'').2 i j hij

/-- Unconditional Theorem 6.7 under `crossSchurMatrix R = 0` and no isolated vertices in
`B₁, B₂`: `crossDegLeft R = 1`, `|B₂| ≤ |B₁|`, and `R` is the graph of a surjection `B₁ → B₂`. -/
theorem surjection_of_crossSchurMatrix_eq_zero [Fintype B₁] [Fintype B₂] [DecidableEq B₁]
    {R : B₁ → B₂ → Prop} (hΔ : crossSchurMatrix R = 0)
    (hL : ∀ i : B₁, ∃ j : B₂, R i j) (hR : ∀ j : B₂, ∃ i : B₁, R i j) :
    crossDegLeft R = 1 ∧ Fintype.card B₂ ≤ Fintype.card B₁ ∧
      ∃ f : B₁ → B₂, Function.Surjective f ∧ ∀ i j, R i j ↔ f i = j := by classical
  have huniq : ∀ i : B₁, ∃! j : B₂, R i j := by
    intro i; obtain ⟨j₀, hj₀⟩ := hL i; refine ⟨j₀, hj₀, fun j hj ↦ ?_⟩; by_contra hne
    have h0 : crossSchurMatrix R j j₀ = 0 := by rw [hΔ]; rfl
    rw [crossSchurMatrix_apply hL, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_sub,
      neg_eq_zero] at h0
    have hpos : 0 < ∑ k : B₁, if R k j ∧ R k j₀ then (crossDegLeft R k k)⁻¹ else 0 :=
      Finset.sum_pos'
        (fun k _ ↦ by split_ifs; exacts [inv_nonneg.mpr (crossDegLeft_diag_pos hL k).le, le_rfl])
        ⟨i, Finset.mem_univ i, by
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hj, hj₀⟩ h), inv_pos]
          exact crossDegLeft_diag_pos hL i⟩
    linarith
  let f : B₁ → B₂ := fun i ↦ (huniq i).choose
  have hf_rel : ∀ i j, R i j ↔ f i = j := fun i j ↦
    ⟨fun h ↦ ((huniq i).choose_spec.2 j h).symm, fun h ↦ h ▸ (huniq i).choose_spec.1⟩
  have hf_surj : Function.Surjective f := fun j ↦ by
    obtain ⟨i, hi⟩ := hR j; exact ⟨i, (hf_rel i j).mp hi⟩
  have ha : crossDegLeft R = 1 := by
    ext i i'; by_cases hii' : i = i'
    · subst hii'
      rw [crossDegLeft_apply_same, Matrix.one_apply_eq, Finset.sum_eq_single (f i)
        (fun j _ hj ↦ by simp [hf_rel, hj.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [(hf_rel i (f i)).mpr rfl]
    · rw [crossDegLeft_apply_ne R hii', Matrix.one_apply_ne hii']
  exact ⟨ha, Fintype.card_le_of_surjective f hf_surj, f, hf_surj, hf_rel⟩

/-- **Theorem 6.7, Part B (repaired, `\label{sliart}`, `ck.tex:1170-1197`)**: under
`crossSchurMatrix R = 0`, no isolated vertices in `B₁, B₂`, and `Fintype.card B₁ ≤ Fintype.card B₂`,
`R` is the graph of a bijection `e : B₁ ≃ B₂`, `crossDegLeft R = 1`, `crossDegRight R = 1`, and
matched boundary vertices carry equal eigenvector entries. -/
theorem bijection_of_crossSchurMatrix_eq_zero [Fintype A] [Fintype B₁] [Fintype B₂] [Fintype C]
    [DecidableEq A] [DecidableEq B₁] [DecidableEq B₂] [DecidableEq C]
    {G : SimpleGraph (A ⊕ B₁)} [DecidableRel G.Adj]
    {G' : SimpleGraph (B₂ ⊕ C)} [DecidableRel G'.Adj]
    {R : B₁ → B₂ → Prop} [DecidableRel (subJoinGraph G G' R).Adj]
    (hΔ : crossSchurMatrix R = 0)
    (hL : ∀ i : B₁, ∃ j : B₂, R i j) (hR : ∀ j : B₂, ∃ i : B₁, R i j)
    (hcard : Fintype.card B₁ ≤ Fintype.card B₂) {lam : ℝ} {X : A ⊕ B₁ → ℝ} {X' : B₂ ⊕ C → ℝ}
    (hGX : G.lapMatrix ℝ *ᵥ X = lam • X) (hG'X' : G'.lapMatrix ℝ *ᵥ X' = lam • X')
    (hG'' : (subJoinGraph G G' R).lapMatrix ℝ *ᵥ Sum.elim X X' = lam • Sum.elim X X') :
    Fintype.card B₁ = Fintype.card B₂ ∧ crossDegLeft R = 1 ∧ crossDegRight R = 1 ∧
      ∃ e : B₁ ≃ B₂, (∀ i j, R i j ↔ e i = j) ∧
        (∀ i : B₁, X (Sum.inr i) = X' (Sum.inl (e i))) := by classical
  obtain ⟨ha, hle, f, hsurj, hrel⟩ := surjection_of_crossSchurMatrix_eq_zero hΔ hL hR
  have hcard_eq : Fintype.card B₁ = Fintype.card B₂ := le_antisymm hcard hle
  let e : B₁ ≃ B₂ := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hsurj, hcard_eq⟩)
  have hc : crossDegRight R = 1 := by
    ext j j'; by_cases hjj' : j = j'
    · subst hjj'
      rw [crossDegRight_apply_same, Matrix.one_apply_eq, Finset.sum_eq_single (e.symm j)
        (fun i _ hi ↦ by rw [ite_eq_right_iff.mpr fun h ↦
          absurd (e.symm_apply_eq.mpr ((hrel i j).mp h).symm) hi.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hrel (e.symm j) j).mpr (e.apply_symm_apply j)) h]
    · rw [crossDegRight_apply_ne R hjj', Matrix.one_apply_ne hjj']
  have heq := (eq_of_rel_of_isLapEigenvector hL hGX hG'X' hG'').2
  exact ⟨hcard_eq, ha, hc, e, hrel, fun i ↦ heq i (e i) ((hrel i (e i)).mpr rfl)⟩

/-- **Case (iii), linear step (`ck.tex:1199-1205`)**: common eigenvector of `L'` and `bar{Δ}`. -/
theorem case_iii_eigenvector_add [Fintype B₁] [Fintype B₂] [Fintype C]
    [DecidableEq B₂] [DecidableEq C] (G' : SimpleGraph (B₂ ⊕ C)) [DecidableRel G'.Adj]
    (R : B₁ → B₂ → Prop) {lam lam' : ℝ} {X' : B₂ ⊕ C → ℝ}
    (hG' : G'.lapMatrix ℝ *ᵥ X' = lam' • X') (hΔ : crossSchurExt R *ᵥ X' = (lam - lam') • X') :
    (crossSchurExt R + G'.lapMatrix ℝ) *ᵥ X' = lam • X' := by
  rw [Matrix.add_mulVec, hΔ, hG', ← add_smul, sub_add_cancel]

/-- **Case (iii), `p`-soft-nodes shift (`ck.tex:1202-1205`)**: connecting all `p = |B₁|` soft
nodes of `G` completely to `B₂` (where `X'` sums to `0` on `B₂` and vanishes on `C`) shifts
`lam'` to `lam' + p`. -/
theorem case_iii_soft_nodes_shift [Fintype A] [Fintype B₁] [Fintype B₂] [Fintype C]
    [DecidableEq A] [DecidableEq B₁] [DecidableEq B₂] [DecidableEq C]
    {G : SimpleGraph (A ⊕ B₁)} [DecidableRel G.Adj]
    {G' : SimpleGraph (B₂ ⊕ C)} [DecidableRel G'.Adj]
    {lam' : ℝ} {X : A ⊕ B₁ → ℝ} {X' : B₂ ⊕ C → ℝ}
    (hGX : G.lapMatrix ℝ *ᵥ X = (lam' + (Fintype.card B₁ : ℝ)) • X)
    (hsoft : ∀ i : B₁, X (Sum.inr i) = 0) (hG' : G'.lapMatrix ℝ *ᵥ X' = lam' • X')
    (hsum : ∑ j : B₂, X' (Sum.inl j) = 0) (hC : ∀ k : C, X' (Sum.inr k) = 0) :
    let R : B₁ → B₂ → Prop := fun _ _ ↦ True
    let _ := Classical.decRel (subJoinGraph G G' R).Adj
    crossSchurExt R *ᵥ X' = (Fintype.card B₁ : ℝ) • X' ∧
      (crossSchurExt R + G'.lapMatrix ℝ) *ᵥ X' = (lam' + (Fintype.card B₁ : ℝ)) • X' ∧
      (subJoinGraph G G' R).lapMatrix ℝ *ᵥ Sum.elim X X' =
        (lam' + (Fintype.card B₁ : ℝ)) • Sum.elim X X' := by classical
  intro R; let _ := Classical.decRel (subJoinGraph G G' R).Adj
  have hbx : crossAdjMatrix R *ᵥ (X' ∘ Sum.inl) = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, R] using hsum
  have hcx : crossDegRight R *ᵥ (X' ∘ Sum.inl) = (Fintype.card B₁ : ℝ) • (X' ∘ Sum.inl) := by
    ext j; simp [Matrix.mulVec, dotProduct, R, crossDegRight_apply]
  have hΔX' : crossSchurMatrix R *ᵥ (X' ∘ Sum.inl) = (Fintype.card B₁ : ℝ) • (X' ∘ Sum.inl) := by
    rw [crossSchurMatrix_def, Matrix.mul_assoc, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hbx, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero, hcx]
  have hbarΔ : crossSchurExt R *ᵥ X' = (Fintype.card B₁ : ℝ) • X' := by
    rw [← sum_elim_eq_self X', crossSchurExt_mulVec, hΔX']; ext (j | k) <;> simp [hC]
  refine ⟨hbarΔ, case_iii_eigenvector_add G' R hG' (by simpa [add_sub_cancel_left] using hbarΔ), ?_⟩
  have hm := subJoinGraph_lapMatrix_mulVec_elim G G' R
    (X ∘ Sum.inl) (X ∘ Sum.inr) (X' ∘ Sum.inl) (X' ∘ Sum.inr)
  rw [sum_elim_eq_self, sum_elim_eq_self, hGX, hG'] at hm
  have hXinr : (X ∘ Sum.inr) = 0 := funext hsoft
  rw [hm, show crossDegLeft R *ᵥ (X ∘ Sum.inr) - crossAdjMatrix R *ᵥ (X' ∘ Sum.inl) = 0 by
    rw [hXinr, Matrix.mulVec_zero, hbx, sub_zero],
    show -(crossAdjMatrix R)ᵀ *ᵥ (X ∘ Sum.inr) + crossDegRight R *ᵥ (X' ∘ Sum.inl) =
      (Fintype.card B₁ : ℝ) • (X' ∘ Sum.inl) by rw [hXinr, Matrix.mulVec_zero, zero_add, hcx]]
  ext ((a | i) | (j | k)) <;> simp [hsoft, hC]; ring

/-- **Case (iv), orthogonal-projection identity (repaired, `ck.tex:1221-1228`)**:
projecting `(bar{Δ} + L') (∑ i, α i • V_eig i) = lam • (∑ i, α i • V_eig i)` onto `V_eig m`
yields `α m * ν m + ∑ i, α i * ∑ j, q i j * μ j * q m j = lam * α m`. -/
theorem case_iv_orthogonal_projection {ι : Type*} [Fintype B₁] [Fintype B₂] [Fintype C]
    [Fintype ι] [DecidableEq ι] [DecidableEq B₂] [DecidableEq C]
    (G' : SimpleGraph (B₂ ⊕ C)) [DecidableRel G'.Adj] (R : B₁ → B₂ → Prop)
    (V_eig W_eig : ι → (B₂ ⊕ C → ℝ)) (ν μ : ι → ℝ)
    (hV_orth : ∀ i k : ι, V_eig i ⬝ᵥ V_eig k = if i = k then 1 else 0)
    (hW_comp : ∀ x : B₂ ⊕ C → ℝ, x = ∑ j : ι, (x ⬝ᵥ W_eig j) • W_eig j)
    (hV_eig : ∀ i : ι, G'.lapMatrix ℝ *ᵥ V_eig i = ν i • V_eig i)
    (hW_eig : ∀ j : ι, crossSchurExt R *ᵥ W_eig j = μ j • W_eig j)
    {lam : ℝ} {α : ι → ℝ}
    (heq : (crossSchurExt R + G'.lapMatrix ℝ) *ᵥ (∑ i : ι, α i • V_eig i) =
      lam • (∑ i : ι, α i • V_eig i)) (m : ι) :
    let q : ι → ι → ℝ := fun k j ↦ V_eig k ⬝ᵥ W_eig j
    α m * ν m + ∑ i : ι, α i * ∑ j : ι, q i j * μ j * q m j = lam * α m := by
  intro q; have hproj_lhs := congr_arg (V_eig m ⬝ᵥ ·) heq
  have hV_sum : V_eig m ⬝ᵥ (lam • ∑ i : ι, α i • V_eig i) = lam * α m := by
    rw [dotProduct_smul, dotProduct_sum]
    simp [dotProduct_smul, smul_eq_mul, hV_orth m, mul_ite]
  have hL'_proj : V_eig m ⬝ᵥ (G'.lapMatrix ℝ *ᵥ ∑ i : ι, α i • V_eig i) = α m * ν m := by
    rw [Matrix.mulVec_sum, dotProduct_sum]
    have hterm : ∀ i : ι, V_eig m ⬝ᵥ (G'.lapMatrix ℝ *ᵥ (α i • V_eig i)) =
        if m = i then α m * ν m else 0 := fun i ↦ by
      rw [Matrix.mulVec_smul, hV_eig i, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hV_orth m i]
      split_ifs with h <;> [subst h; simp]; ring
    simp [hterm]
  have hΔ_proj : V_eig m ⬝ᵥ (crossSchurExt R *ᵥ ∑ i : ι, α i • V_eig i) =
      ∑ i : ι, α i * ∑ j : ι, q i j * μ j * q m j := by
    rw [Matrix.mulVec_sum, dotProduct_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; congr 1
    conv_lhs => rw [hW_comp (V_eig i), Matrix.mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, hW_eig j, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [q]; ring
  rw [Matrix.add_mulVec, dotProduct_add, hΔ_proj, hL'_proj, hV_sum] at hproj_lhs; linarith

/-- Existence of orthonormal eigenbases for `G'.lapMatrix ℝ` and `crossSchurExt R` via the
spectral theorem (`Matrix.IsHermitian.eigenvectorBasis`). -/
theorem exists_orthonormal_eigenbasis_lapMatrix_and_crossSchurExt [Fintype B₁] [Fintype B₂]
    [Fintype C] [DecidableEq B₂] [DecidableEq C]
    (G' : SimpleGraph (B₂ ⊕ C)) [DecidableRel G'.Adj] (R : B₁ → B₂ → Prop) :
    ∃ (V_eig W_eig : (B₂ ⊕ C) → (B₂ ⊕ C → ℝ)) (ν μ : (B₂ ⊕ C) → ℝ),
      (∀ i k, V_eig i ⬝ᵥ V_eig k = if i = k then 1 else 0) ∧
      (∀ x, x = ∑ j, (x ⬝ᵥ W_eig j) • W_eig j) ∧
      (∀ i, G'.lapMatrix ℝ *ᵥ V_eig i = ν i • V_eig i) ∧
      (∀ j, crossSchurExt R *ᵥ W_eig j = μ j • W_eig j) := by
  have hL'_herm : (G'.lapMatrix ℝ).IsHermitian := G'.isHermitian_lapMatrix ℝ
  have hΔ_herm : (crossSchurExt R (C := C)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext (a | b) (c | d) <;> simp [(isSymm_crossSchurMatrix R).apply]
  let bV := hL'_herm.eigenvectorBasis; let bW := hΔ_herm.eigenvectorBasis
  refine ⟨fun i ↦ ⇑(bV i), fun j ↦ ⇑(bW j), hL'_herm.eigenvalues, hΔ_herm.eigenvalues,
    fun i k ↦ ?_, fun x ↦ ?_, fun i ↦ hL'_herm.mulVec_eigenvectorBasis i,
    fun j ↦ hΔ_herm.mulVec_eigenvectorBasis j⟩
  · by_cases hik : i = k
    · subst hik; have hsq : ‖bV i‖ ^ 2 = 1 := by rw [bV.orthonormal.1 i, one_pow]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        at hsq; simpa using hsq
    · have h2 := bV.orthonormal.2 hik; dsimp only at h2
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h2
      simpa [hik] using h2
  · have hx := congr_arg WithLp.ofLp (bW.sum_repr' (WithLp.toLp 2 x))
    rw [WithLp.ofLp_sum, WithLp.ofLp_toLp] at hx; nth_rw 1 [← hx]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [EuclideanSpace.inner_eq_star_dotProduct]

/-- Counterexample to `ck.tex:1095-1101` when `X (Sum.inr v₀) = 0`: `G = P₃` with soft middle
vertex `v₀` joined to `K₁` gives `S₄`, where `X₁ = (1, 0, 0)` is neither `α • X` nor `0` on `A`. -/
theorem thm65_counterexample_soft :
    let G : SimpleGraph (Fin 2 ⊕ Fin 1) :=
      SimpleGraph.fromRel fun u v ↦ match u, v with | Sum.inl _, Sum.inr _ => True | _, _ => False
    let G' : SimpleGraph (Fin 1 ⊕ Empty) := ⊥
    let R : Fin 1 → Fin 1 → Prop := fun _ _ ↦ True
    let X : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![1, -1] ![0]
    let X₁ : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![1, 0] ![0]
    let X₂ : Fin 1 ⊕ Empty → ℝ := Sum.elim ![-1] Empty.elim
    IsLapEigenvector G 1 X ∧ (∀ y, IsLapEigenvector G 1 y → ∃ α : ℝ, y = α • X) ∧
      IsLapEigenvector (subJoinGraph G G' R) 1 (Sum.elim X₁ X₂) ∧
      ¬ (∃ α : ℝ, X₁ = α • X) ∧ ¬ (∀ a : Fin 2, X₁ (Sum.inl a) = 0) := by classical
  intro G G' R x x₁ x₂
  refine ⟨?_, ?_, ?_, ?_, fun h0 ↦ by have := h0 0; simp [x₁] at this⟩
  · refine isLapEigenvector_of_forall G (Sum.inl 0) (by simp [x]) fun v ↦ ?_
    rcases v with a | i <;> [fin_cases a; fin_cases i] <;> simp [G, x, Fintype.sum_sum_type]
  · intro y hy; rw [isLapEigenvector_iff_ite] at hy
    have h0 := hy.2 (Sum.inl 0); have h1 := hy.2 (Sum.inl 1); have h2 := hy.2 (Sum.inr 0)
    simp [G, Fintype.sum_sum_type] at h0 h1 h2
    have hy2 : y (Sum.inr 0) = 0 := by linarith
    have hy1 : y (Sum.inl 1) = -y (Sum.inl 0) := by linarith
    exact ⟨y (Sum.inl 0), by ext (a | i) <;> [fin_cases a; fin_cases i] <;> simp [x, hy1, hy2]⟩
  · refine isLapEigenvector_of_forall _ (Sum.inl (Sum.inl 0)) (by simp [x₁]) fun v ↦ ?_
    rcases v with (a | i) | (j | k)
    · fin_cases a <;> simp [G, x₁, Fintype.sum_sum_type]
    · fin_cases i; simp [G, R, x₁, x₂, Fintype.sum_sum_type]
    · fin_cases j; simp [G', R, x₁, x₂, Fintype.sum_sum_type]
    · exact k.elim
  · rintro ⟨α, hα⟩; have h0 := congr_fun hα (Sum.inl 0); have h1 := congr_fun hα (Sum.inl 1)
    simp [x, x₁] at h0 h1; linarith

/-- Counterexample to `ck.tex:1095-1101` for `|B₁| > 1` (with `X ≠ 0` everywhere on `B₁`):
`G = P₃` joined along `B₁ = {0, 2}` to `G' = P₃` gives `C₆` with `X₁ = (2; 1, 1)`. -/
theorem thm65_counterexample_multi :
    let G : SimpleGraph (Fin 1 ⊕ Fin 2) :=
      SimpleGraph.fromRel fun u v ↦ match u, v with | Sum.inl _, Sum.inr _ => True | _, _ => False
    let G' : SimpleGraph (Fin 2 ⊕ Fin 1) :=
      SimpleGraph.fromRel fun u v ↦ match u, v with | Sum.inl _, Sum.inr _ => True | _, _ => False
    let R : Fin 2 → Fin 2 → Prop := (· = ·)
    let X : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim ![0] ![1, -1]
    let X₁ : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim ![2] ![1, 1]
    let X₂ : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![-1, -1] ![-2]
    IsLapEigenvector G 1 X ∧ (∀ i : Fin 2, X (Sum.inr i) ≠ 0) ∧
      IsLapEigenvector (subJoinGraph G G' R) 1 (Sum.elim X₁ X₂) ∧
      ¬ (∃ α : ℝ, X₁ = α • X) ∧ ¬ (∀ a : Fin 1, X₁ (Sum.inl a) = 0) := by classical
  intro G G' R x x₁ x₂
  refine ⟨?_, (fun i ↦ by fin_cases i <;> simp [x]), ?_, ?_,
    fun h0 ↦ by have := h0 0; simp [x₁] at this⟩
  · refine isLapEigenvector_of_forall G (Sum.inr 0) (by simp [x]) fun v ↦ ?_
    rcases v with a | i <;> [fin_cases a; fin_cases i] <;> simp [G, x, Fintype.sum_sum_type]
  · refine isLapEigenvector_of_forall _ (Sum.inl (Sum.inl 0)) (by simp [x₁]) fun v ↦ ?_
    rcases v with (a | i) | (j | c)
    · fin_cases a; simp [G, x₁, Fintype.sum_sum_type]; norm_num
    · fin_cases i <;> simp [G, R, x₁, x₂, Fintype.sum_sum_type] <;> norm_num
    · fin_cases j <;> simp [G', R, x₁, x₂, Fintype.sum_sum_type] <;> norm_num
    · fin_cases c; simp [G', x₂, Fintype.sum_sum_type]; norm_num
  · rintro ⟨α, hα⟩; have ha0 := congr_fun hα (Sum.inl 0); simp [x, x₁] at ha0

/-- Counterexample to `ck.tex:1185-1186`: `X' ≠ 0` can satisfy `Δ *ᵥ X'_{B₂} = 0` with `Δ ≠ 0`. -/
theorem thm67_counterexample_nonzero_schur :
    let G : SimpleGraph (Fin 2 ⊕ Fin 1) := SimpleGraph.fromRel fun u v ↦
      match u, v with | Sum.inl 0, Sum.inl 1 => True | Sum.inl 1, Sum.inr 0 => True | _, _ => False
    let G' : SimpleGraph (Fin 2 ⊕ Fin 2) := SimpleGraph.fromRel fun u v ↦
      match u, v with | Sum.inl _, Sum.inr 0 => True | Sum.inr 0, Sum.inr 1 => True | _, _ => False
    let R : Fin 1 → Fin 2 → Prop := fun _ _ ↦ True
    let X : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![-1, 0] ![1]
    let X' : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 1] ![0, -2]
    IsLapEigenvector G 1 X ∧ IsLapEigenvector G' 1 X' ∧
      IsLapEigenvector (subJoinGraph G G' R) 1 (Sum.elim X X') ∧
      X' ≠ 0 ∧ crossSchurMatrix R ≠ 0 := by classical
  intro G G' R x x'
  refine ⟨?_, ?_, ?_, ne_zero_at (Sum.inl 0) (by simp [x']), ?_⟩
  · refine isLapEigenvector_of_forall G (Sum.inl 0) (by simp [x]) fun v ↦ ?_
    rcases v with a | i <;> [fin_cases a; fin_cases i] <;> simp [G, x, Fintype.sum_sum_type]
  · refine isLapEigenvector_of_forall G' (Sum.inl 0) (by simp [x']) fun v ↦ ?_
    rcases v with j | c <;> [fin_cases j; fin_cases c] <;> simp [G', x', Fintype.sum_sum_type]; ring
  · refine isLapEigenvector_of_forall _ (Sum.inl (Sum.inl 0)) (by simp [x]) fun v ↦ ?_
    rcases v with (a | i) | (j | c)
    · fin_cases a <;> simp [G, x, Fintype.sum_sum_type]
    · fin_cases i; simp [G, R, x, x', Fintype.sum_sum_type]; norm_num
    · fin_cases j <;> simp [G', R, x, x', Fintype.sum_sum_type]
    · fin_cases c <;> simp [G', x', Fintype.sum_sum_type]; ring
  · intro h0; have hL : ∀ i : Fin 1, ∃ j : Fin 2, R i j := fun _ ↦ ⟨0, trivial⟩
    have h00 : crossSchurMatrix R 0 0 = 0 := by rw [h0]; rfl
    simp [R, crossSchurMatrix_apply hL, crossDegLeft_apply_same] at h00; norm_num at h00

/-- Counterexample to `ck.tex:1193`: `Δ = 0` with no isolated boundary vertices in `B₁, B₂`
does not force `|B₁| = |B₂|` (`|B₁| = 2`, `|B₂| = 1`, `c = (2) ≠ 1`). -/
theorem thm67_counterexample_surj :
    let R : Fin 2 → Fin 1 → Prop := fun _ _ ↦ True
    crossSchurMatrix R = 0 ∧ (∀ i, ∃ j, R i j) ∧ (∀ j, ∃ i, R i j) ∧
      Fintype.card (Fin 2) ≠ Fintype.card (Fin 1) ∧ crossDegRight R ≠ 1 := by classical
  intro R; have hL : ∀ i : Fin 2, ∃ j : Fin 1, R i j := fun _ ↦ ⟨0, trivial⟩
  refine ⟨?_, hL, (fun _ ↦ ⟨0, trivial⟩), by decide, ?_⟩
  · ext j₁ j₂; fin_cases j₁; fin_cases j₂
    simp [R, crossSchurMatrix_apply hL, crossDegLeft_apply_same]
  · intro h1; have h00 : crossDegRight R 0 0 = 1 := by rw [h1]; rfl
    rw [crossDegRight_apply_same] at h00; simp [R] at h00

end CasesAndTheorem67

/-! ### Section 6.3: Concrete Examples (Fig. 13 Left/Right and Fig. 14) -/

section ConcreteExamples

/-- `P₃` on `Fin 2 ⊕ Fin 1` with middle soft vertex `Sum.inr 0` (`ck.tex:1250-1254` repaired). -/
def fig13LeftG : SimpleGraph (Fin 2 ⊕ Fin 1) :=
  SimpleGraph.fromRel fun u v ↦ match u, v with | Sum.inl _, Sum.inr _ => True | _, _ => False

/-- Four-vertex star `S₄` on `Fin 3 ⊕ Fin 1` with center `Sum.inl 1` (`ck.tex:1255-1260`). -/
def fig13G' : SimpleGraph (Fin 3 ⊕ Fin 1) :=
  SimpleGraph.fromRel fun u v ↦ match u, v with
    | Sum.inl 0, Sum.inl 1 => True | Sum.inl 1, Sum.inl 2 => True
    | Sum.inl 1, Sum.inr 0 => True | _, _ => False

/-- Cross-coupling relation joining `fig13LeftG` to `fig13G'` in Fig. 13 left. -/
def fig13LeftR : Fin 1 → Fin 3 → Prop := fun _ _ ↦ True
/-- Laplacian `1`-eigenvector on `fig13LeftG` for Fig. 13 left. -/
def fig13LeftX : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![1, -1] ![0]

/-- `fig13LeftG` is isomorphic to `SimpleGraph.pathGraph 3`. -/
def fig13LeftG_iso_pathGraph : fig13LeftG ≃g SimpleGraph.pathGraph 3 :=
  SimpleGraph.Iso.symm
    { toFun := ![Sum.inl 0, Sum.inr 0, Sum.inl 1]
      invFun := fun u ↦ match u with | Sum.inl 0 => 0 | Sum.inr 0 => 1 | Sum.inl 1 => 2
      left_inv := fun v ↦ by fin_cases v <;> rfl
      right_inv := fun u ↦ by rcases u with a | i <;> [fin_cases a; fin_cases i] <;> rfl
      map_rel_iff' := fun {u v} ↦ by
        fin_cases u <;> fin_cases v <;> simp [fig13LeftG, SimpleGraph.pathGraph_adj] }

theorem fig13LeftG_lapMatrix_eq :
    let e : Fin 3 ≃ (Fin 2 ⊕ Fin 1) := fig13LeftG_iso_pathGraph.symm.toEquiv
    (let _ := Classical.decRel fig13LeftG.Adj; (fig13LeftG.lapMatrix ℝ).submatrix e e) =
      Matrix.of ![![1, -1, 0], ![-1, 2, -1], ![0, -1, 1]] := by
  intro e; ext i j; dsimp only [e, fig13LeftG_iso_pathGraph]; rw [Matrix.submatrix_apply,
    lapMatrix_apply_eq]; fin_cases i <;> fin_cases j <;> simp [fig13LeftG, Fintype.sum_sum_type]

/-- `fig13G'` is isomorphic to `SimpleGraph.starGraph (1 : Fin 4)`. -/
def fig13G'_iso_starGraph : fig13G' ≃g SimpleGraph.starGraph (1 : Fin 4) :=
  SimpleGraph.Iso.symm
    { toFun := ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0]
      invFun := fun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inl 2 => 2 | Sum.inr 0 => 3
      left_inv := fun v ↦ by fin_cases v <;> rfl
      right_inv := fun u ↦ by rcases u with a | i <;> [fin_cases a; fin_cases i] <;> rfl
      map_rel_iff' := fun {u v} ↦ by
        fin_cases u <;> fin_cases v <;> simp [fig13G', SimpleGraph.starGraph_adj] }

theorem fig13G'_lapMatrix_eq :
    let e : Fin 4 ≃ (Fin 3 ⊕ Fin 1) := fig13G'_iso_starGraph.symm.toEquiv
    (let _ := Classical.decRel fig13G'.Adj; (fig13G'.lapMatrix ℝ).submatrix e e) =
      Matrix.of ![![1, -1, 0, 0], ![-1, 3, -1, -1], ![0, -1, 1, 0], ![0, -1, 0, 1]] := by
  intro e; ext i j; dsimp only [e, fig13G'_iso_starGraph]; rw [Matrix.submatrix_apply,
    lapMatrix_apply_eq]; fin_cases i <;> fin_cases j <;>
    simp [fig13G', Fintype.sum_sum_type, Fin.sum_univ_three]; norm_num

/-- **Section 6.3, Fig. 13 left (`ck.tex:1250-1277`)**: `p = 1`, `p' = 3`, `a = 3`,
`Δ = (1/3) L(K₃)`, `λ = 1`, and the only common `1`-eigenvector of `L'` and `L' + bar{Δ}` is
`X' = 0` (articulation). -/
theorem fig13Left_example :
    crossDegLeft fig13LeftR = (3 : ℝ) • 1 ∧ crossDegRight fig13LeftR = 1 ∧
      crossSchurMatrix fig13LeftR = (1 / 3 : ℝ) • (⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ ∧
      IsLapEigenvector fig13LeftG 1 fig13LeftX ∧
      IsLapEigenvector (subJoinGraph fig13LeftG fig13G' fig13LeftR) 1 (Sum.elim fig13LeftX 0) ∧
      (∀ X' : Fin 3 ⊕ Fin 1 → ℝ,
        (let _ := Classical.decRel fig13G'.Adj; fig13G'.lapMatrix ℝ *ᵥ X' = (1 : ℝ) • X') →
        (let _ := Classical.decRel fig13G'.Adj;
          (crossSchurExt fig13LeftR + fig13G'.lapMatrix ℝ) *ᵥ X' = (1 : ℝ) • X') → X' = 0) := by
  have hL : ∀ i : Fin 1, ∃ j : Fin 3, fig13LeftR i j := fun _ ↦ ⟨0, trivial⟩
  let _ : ∀ i j, Decidable (fig13LeftR i j) := fun _ _ ↦ Classical.propDecidable _
  let _ := Classical.decRel fig13LeftG.Adj; let _ := Classical.decRel fig13G'.Adj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i i'; fin_cases i; fin_cases i'; simp [fig13LeftR, crossDegLeft_apply_same]
  · ext j j'; fin_cases j <;> fin_cases j' <;> simp [fig13LeftR]
  · ext j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> simp [fig13LeftR, crossSchurMatrix_apply hL,
      crossDegLeft_apply_same, -Nat.cast_ofNat, Matrix.natCast_apply] <;> norm_num
  · refine isLapEigenvector_of_forall fig13LeftG (Sum.inl 0) (by simp [fig13LeftX]) fun v ↦ ?_
    rcases v with a | i <;> [fin_cases a; fin_cases i] <;>
      simp [fig13LeftG, fig13LeftX, Fintype.sum_sum_type]
  · refine isLapEigenvector_of_forall _ (Sum.inl (Sum.inl 0)) (by simp [fig13LeftX]) fun v ↦ ?_
    rcases v with (a | i) | (j | c)
    · fin_cases a <;> simp [fig13LeftG, fig13LeftX, Fintype.sum_sum_type]
    · fin_cases i; simp [fig13LeftG, fig13LeftR, fig13LeftX, Fintype.sum_sum_type]
    · fin_cases j <;> simp [fig13G', fig13LeftR, fig13LeftX, Fintype.sum_sum_type,
        Fin.sum_univ_three]
    · fin_cases c; simp [fig13G', Fintype.sum_sum_type, Fin.sum_univ_three]
  · intro X' hL' hsum; dsimp only at hL' hsum
    have hΔ : crossSchurMatrix fig13LeftR *ᵥ (X' ∘ Sum.inl) = 0 := by
      have h0 : crossSchurExt fig13LeftR *ᵥ X' = 0 :=
        add_right_cancel (b := (1 : ℝ) • X') (by simpa [Matrix.add_mulVec, hL'] using hsum)
      ext j; have hj := congr_fun h0 (Sum.inl j)
      rw [← sum_elim_eq_self X', crossSchurExt_mulVec] at hj; exact hj
    have h0 := congr_fun hΔ 0; have h1 := congr_fun hΔ 1; have h2 := congr_fun hΔ 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, crossSchurMatrix_apply hL,
      crossDegLeft_apply_same, fig13LeftR, Pi.zero_apply] at h0 h1 h2; norm_num at h0 h1 h2
    have hL1 : (∑ u : Fin 3 ⊕ Fin 1, if fig13G'.Adj (Sum.inl 1) u then
        X' (Sum.inl 1) - X' u else 0) = X' (Sum.inl 1) := by
      simpa [lapMatrix_mulVec_ite] using congr_fun hL' (Sum.inl 1)
    have hL3 : (∑ u : Fin 3 ⊕ Fin 1, if fig13G'.Adj (Sum.inr 0) u then
        X' (Sum.inr 0) - X' u else 0) = X' (Sum.inr 0) := by
      simpa [lapMatrix_mulVec_ite] using congr_fun hL' (Sum.inr 0)
    simp [fig13G', Fintype.sum_sum_type, Fin.sum_univ_three] at hL1 hL3
    ext (j | c) <;> [fin_cases j; fin_cases c] <;> (simp; linarith)

/-- `P₃` on `Empty ⊕ Fin 3` for Fig. 13 right (`ck.tex:1281-1315`). -/
def fig13RightG : SimpleGraph (Empty ⊕ Fin 3) := (⊥ : SimpleGraph Empty) ⊕g SimpleGraph.pathGraph 3
/-- Cross-coupling matching relation joining `fig13RightG` to `fig13G'` in Fig. 13 right. -/
def fig13RightR : Fin 3 → Fin 3 → Prop := (· = ·)
/-- Laplacian `1`-eigenvector on `fig13RightG` for Fig. 13 right. -/
def fig13RightX : Empty ⊕ Fin 3 → ℝ := Sum.elim Empty.elim ![1, 0, -1]
/-- Laplacian `1`-eigenvector on `fig13G'` for Fig. 13 right. -/
def fig13RightX' : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim ![1, 0, -1] ![0]

/-- **Section 6.3, Fig. 13 right (`ck.tex:1281-1315`)**: `p = p' = 3`, `a = b = c = I₃`, `Δ = 0`,
and `Sum.elim X X'` is a `1`-eigenvector linked across all three boundary pairs. -/
theorem fig13Right_example :
    crossDegLeft fig13RightR = 1 ∧ crossDegRight fig13RightR = 1 ∧
      crossAdjMatrix fig13RightR = 1 ∧ crossSchurMatrix fig13RightR = 0 ∧
      IsLapEigenvector fig13RightG 1 fig13RightX ∧ IsLapEigenvector fig13G' 1 fig13RightX' ∧
      IsLapEigenvector (subJoinGraph fig13RightG fig13G' fig13RightR) 1
        (Sum.elim fig13RightX fig13RightX') := by
  classical
  have hL : ∀ i : Fin 3, ∃ j : Fin 3, fig13RightR i j := fun i ↦ ⟨i, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i i'; fin_cases i <;> fin_cases i' <;> simp [fig13RightR, Fin.sum_univ_three]
  · ext j j'; fin_cases j <;> fin_cases j' <;> simp [fig13RightR, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [fig13RightR]
  · ext j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;>
      simp [fig13RightR, crossSchurMatrix_apply hL, crossDegLeft_apply_same, Fin.sum_univ_three]
  · refine isLapEigenvector_of_forall fig13RightG (Sum.inr 0) (by simp [fig13RightX]) fun v ↦ ?_
    rcases v with e | i
    · exact e.elim
    · fin_cases i <;> simp [fig13RightG, fig13RightX, Fintype.sum_sum_type, Fin.sum_univ_three,
        SimpleGraph.pathGraph_adj]
  · refine isLapEigenvector_of_forall fig13G' (Sum.inl 0) (by simp [fig13RightX']) fun v ↦ ?_
    rcases v with j | c <;> [fin_cases j; fin_cases c] <;>
      simp [fig13G', fig13RightX', Fintype.sum_sum_type, Fin.sum_univ_three]
  · refine isLapEigenvector_of_forall _ (Sum.inl (Sum.inr 0)) (by simp [fig13RightX]) fun v ↦ ?_
    rcases v with (e | i) | (j | c)
    · exact e.elim
    · fin_cases i <;> simp [fig13RightG, fig13RightR, fig13RightX, fig13RightX',
        Fintype.sum_sum_type, Fin.sum_univ_three, SimpleGraph.pathGraph_adj]
    · fin_cases j <;> simp [fig13G', fig13RightR, fig13RightX, fig13RightX',
        Fintype.sum_sum_type, Fin.sum_univ_three]
    · fin_cases c; simp [fig13G', fig13RightX', Fintype.sum_sum_type, Fin.sum_univ_three]

/-- `C₄` on `Fin 3 ⊕ Fin 1` with soft node `Sum.inr 0` mapped to vertex `1` of `cycleGraph 4`
(`ck.tex:1328-1333`). -/
def fig14G : SimpleGraph (Fin 3 ⊕ Fin 1) :=
  SimpleGraph.fromRel fun u v ↦ match u, v with
    | Sum.inl 0, Sum.inr 0 => True | Sum.inl 0, Sum.inl 2 => True
    | Sum.inl 1, Sum.inr 0 => True | Sum.inl 1, Sum.inl 2 => True | _, _ => False

/-- Four-vertex star `S₄` on `Fin 2 ⊕ Fin 2` with center `Sum.inr 0` (`ck.tex:1334-1338`). -/
def fig14G' : SimpleGraph (Fin 2 ⊕ Fin 2) :=
  SimpleGraph.fromRel fun u v ↦
    match u, v with | Sum.inl _, Sum.inr 0 => True | Sum.inr 0, Sum.inr 1 => True | _, _ => False

/-- Cross-coupling relation joining soft node of `fig14G` to two leaves of `fig14G'` (Fig. 14). -/
def fig14R : Fin 1 → Fin 2 → Prop := fun _ _ ↦ True
/-- Laplacian `2`-eigenvector on `fig14G` for Fig. 14. -/
def fig14X : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim ![1, -1, 0] ![0]
/-- Laplacian `1`-eigenvector on `fig14G'` for Fig. 14. -/
def fig14X' : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, -1] ![0, 0]

/-- `fig14G` is isomorphic to `SimpleGraph.cycleGraph 4`. -/
def fig14G_iso_cycleGraph : fig14G ≃g SimpleGraph.cycleGraph 4 :=
  SimpleGraph.Iso.symm
    { toFun := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inl 2]
      invFun := fun | Sum.inl 0 => 0 | Sum.inr 0 => 1 | Sum.inl 1 => 2 | Sum.inl 2 => 3
      left_inv := fun v ↦ by fin_cases v <;> rfl
      right_inv := fun u ↦ by rcases u with a | i <;> [fin_cases a; fin_cases i] <;> rfl
      map_rel_iff' := fun {u v} ↦ by
        have h2 : (-2 : Fin 4) ≠ 1 := (by decide); have h3 : (-3 : Fin 4) = 1 := (by decide)
        fin_cases u <;> fin_cases v <;> simp [fig14G, SimpleGraph.cycleGraph_adj, h2, h3] }

theorem fig14G_lapMatrix_eq :
    let e : Fin 4 ≃ (Fin 3 ⊕ Fin 1) := fig14G_iso_cycleGraph.symm.toEquiv
    (let _ := Classical.decRel fig14G.Adj; (fig14G.lapMatrix ℝ).submatrix e e) =
      Matrix.of ![![2, -1, 0, -1], ![-1, 2, -1, 0], ![0, -1, 2, -1], ![-1, 0, -1, 2]] := by
  intro e; ext i j; dsimp only [e, fig14G_iso_cycleGraph]; rw [Matrix.submatrix_apply,
    lapMatrix_apply_eq]; fin_cases i <;> fin_cases j <;>
    simp [fig14G, Fintype.sum_sum_type, Fin.sum_univ_three] <;> norm_num

/-- `fig14G'` is isomorphic to `SimpleGraph.starGraph (2 : Fin 4)`. -/
def fig14G'_iso_starGraph : fig14G' ≃g SimpleGraph.starGraph (2 : Fin 4) :=
  SimpleGraph.Iso.symm
    { toFun := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]
      invFun := fun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
      left_inv := fun v ↦ by fin_cases v <;> rfl
      right_inv := fun u ↦ by rcases u with a | i <;> [fin_cases a; fin_cases i] <;> rfl
      map_rel_iff' := fun {u v} ↦ by
        fin_cases u <;> fin_cases v <;> simp [fig14G', SimpleGraph.starGraph_adj] }

theorem fig14G'_lapMatrix_eq :
    let e : Fin 4 ≃ (Fin 2 ⊕ Fin 2) := fig14G'_iso_starGraph.symm.toEquiv
    (let _ := Classical.decRel fig14G'.Adj; (fig14G'.lapMatrix ℝ).submatrix e e) =
      Matrix.of ![![1, 0, -1, 0], ![0, 1, -1, 0], ![-1, -1, 3, -1], ![0, 0, -1, 1]] := by
  intro e; ext i j; dsimp only [e, fig14G'_iso_starGraph]; rw [Matrix.submatrix_apply,
    lapMatrix_apply_eq]; fin_cases i <;> fin_cases j <;> simp [fig14G', Fintype.sum_sum_type]
  norm_num

/-- **Section 6.3, Fig. 14 (`ck.tex:1320-1347`)**: `p = 1`, `p' = 2`, `a = 2`,
`Δ = [[1/2, -1/2], [-1/2, 1/2]]`, `bar{Δ}` is the `4 × 4` block extension on `Fin 2 ⊕ Fin 2`,
`X' = (1, -1, 0, 0)` satisfies `(bar{Δ} + L') X' = 2 X'`, and `Sum.elim X X'` is a `2`-eigenvector
of `subJoinGraph fig14G fig14G' fig14R`. -/
theorem fig14_example :
    crossDegLeft fig14R = (2 : ℝ) • 1 ∧ crossDegRight fig14R = 1 ∧
      crossSchurMatrix fig14R = Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]] ∧
      (let e : Fin 4 ≃ (Fin 2 ⊕ Fin 2) := fig14G'_iso_starGraph.symm.toEquiv;
        (crossSchurExt fig14R : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).submatrix e e =
          Matrix.of ![![1 / 2, -1 / 2, 0, 0], ![-1 / 2, 1 / 2, 0, 0],
            ![0, 0, 0, 0], ![0, 0, 0, 0]]) ∧
      IsLapEigenvector fig14G' 1 fig14X' ∧
      crossSchurExt fig14R *ᵥ fig14X' = (1 : ℝ) • fig14X' ∧
      (let _ := Classical.decRel fig14G'.Adj;
        (crossSchurExt fig14R + fig14G'.lapMatrix ℝ) *ᵥ fig14X' = (2 : ℝ) • fig14X') ∧
      IsLapEigenvector fig14G 2 fig14X ∧
      IsLapEigenvector (subJoinGraph fig14G fig14G' fig14R) 2 (Sum.elim fig14X fig14X') := by
  have hL : ∀ i : Fin 1, ∃ j : Fin 2, fig14R i j := fun _ ↦ ⟨0, trivial⟩
  let _ : ∀ i j, Decidable (fig14R i j) := fun _ _ ↦ Classical.propDecidable _
  let _ := Classical.decRel fig14G.Adj; let _ := Classical.decRel fig14G'.Adj
  have hΔ : crossSchurMatrix fig14R = Matrix.of ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]] := by
    ext j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;>
      simp [fig14R, crossSchurMatrix_apply hL, crossDegLeft_apply_same] <;> norm_num
  have hbarΔ : crossSchurExt fig14R *ᵥ fig14X' = (1 : ℝ) • fig14X' := by
    dsimp only [fig14X']; rw [crossSchurExt_mulVec, hΔ]
    ext (j | c) <;> [fin_cases j; fin_cases c] <;> simp <;> norm_num
  have hL' : IsLapEigenvector fig14G' 1 fig14X' := by
    refine isLapEigenvector_of_forall fig14G' (Sum.inl 0) (by simp [fig14X']) fun v ↦ ?_
    rcases v with j | c <;> [fin_cases j; fin_cases c] <;>
      simp [fig14G', fig14X', Fintype.sum_sum_type]
  have hG : IsLapEigenvector fig14G 2 fig14X := by
    refine isLapEigenvector_of_forall fig14G (Sum.inl 0) (by simp [fig14X]) fun v ↦ ?_
    rcases v with a | i <;> [fin_cases a; fin_cases i] <;>
      simp [fig14G, fig14X, Fintype.sum_sum_type, Fin.sum_univ_three] <;> ring
  refine ⟨?_, ?_, hΔ, ?_, hL', hbarΔ, ?_, hG, ?_⟩
  · ext i i'; fin_cases i; fin_cases i'; simp [fig14R, crossDegLeft_apply_same]
  · ext j j'; fin_cases j <;> fin_cases j' <;> simp [fig14R]
  · intro e; ext i j; fin_cases i <;> fin_cases j <;> simp [e, fig14G'_iso_starGraph, hΔ]
  · dsimp only; rw [Matrix.add_mulVec, hbarΔ, hL'.mulVec_eq, ← add_smul]; norm_num
  · have hshift := case_iii_soft_nodes_shift (A := Fin 3) (B₁ := Fin 1) (B₂ := Fin 2) (C := Fin 2)
      (G := fig14G) (G' := fig14G') (lam' := 1)
      (by simpa [one_add_one_eq_two] using hG.mulVec_eq) (fun i ↦ by fin_cases i; rfl)
      hL'.mulVec_eq (by simp [fig14X']) (fun k ↦ by fin_cases k <;> rfl)
    rw [isLapEigenvector_iff]; refine ⟨ne_zero_at (Sum.inl (Sum.inl 0)) (by simp [fig14X]), ?_⟩
    convert hshift.2.2 <;> simp [fig14R]; norm_num

end ConcreteExamples

end Papers.arxiv_2301_08369
