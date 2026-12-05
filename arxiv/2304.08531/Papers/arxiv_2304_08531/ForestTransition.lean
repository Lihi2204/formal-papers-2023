module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Trevyn Larson, Sarah Jones,
   Ray W. Simmonds, András Gyenis, Andrew Lucas, "Symplectic geometry and circuit quantization",
   arXiv:2304.08531 (v1), https://arxiv.org/abs/2304.08531, DOI:
   https://doi.org/10.1103/PRXQuantum.5.020309. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08531.CanonicalReduction
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Basic

import PaperLib.Combinatorics.Matroid.BasisExchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spanning-Forest Transition Matrices, Symplectomorphism Invariance, and Single-Edge Exchanges

This module formalizes Theorem 10 (`\label{thm330}`, Eqs. (A21)–(A30)) of Andrew Osborne, Trevyn
Larson, Sarah Jones, Ray W. Simmonds, András Gyenis, and Andrew Lucas, *"Symplectic geometry and
circuit quantization"* (`arXiv:2304.08531v1`), under standard Lean axioms.

## Main declarations

* Spanning-forest transition matrices $\Sigma_{\mathbb{Z}}(F, F')$ and $\Sigma(F, F')$, cocycle
  identities, inverses, and unimodularity (Eq. (A23)):
  `Papers.«arxiv-2304.08531».forestTransitionMatrixInt`,
  `Papers.«arxiv-2304.08531».forestTransitionMatrix`,
  `Papers.«arxiv-2304.08531».forestTransitionMatrixInt_mem_neg_one_zero_one`,
  `Papers.«arxiv-2304.08531».fundPathMatrix_mul_forestTransitionMatrixInt`,
  `Papers.«arxiv-2304.08531».forestTransitionMatrixInt_mul_cocycle`,
  `Papers.«arxiv-2304.08531».forestTransitionMatrixInt_self`,
  `Papers.«arxiv-2304.08531».forestTransitionMatrixInt_mul_symm`,
  `Papers.«arxiv-2304.08531».forestTransitionMatrix_mul_symm`,
  `Papers.«arxiv-2304.08531».invertibleForestTransitionMatrix`,
  `Papers.«arxiv-2304.08531».det_forestTransitionMatrixInt_eq_one_or_neg_one`,
  `Papers.«arxiv-2304.08531».isUnit_forestTransitionMatrix`.
* Canonical coordinate transformations and symplectomorphism invariance (Eqs. (A23), (A28)–(A30)):
  `Papers.«arxiv-2304.08531».forestFluxes_eq_transition_mulVec`,
  `Papers.«arxiv-2304.08531».forestFluxes_symm_eq_inv_mulVec`,
  `Papers.«arxiv-2304.08531».forestCharges_symm_eq_transpose_mulVec`,
  `Papers.«arxiv-2304.08531».forestPhaseEquiv`,
  `Papers.«arxiv-2304.08531».isSymplectomorphism_forestPhaseEquiv`,
  `Papers.«arxiv-2304.08531».forestCotangentEquiv`,
  `Papers.«arxiv-2304.08531».isSymplectomorphism_forestCotangentEquiv`.
* Single-edge exchange block factorization $\Sigma = \mathbf{D}(\mathbb{I} + \mathbf{N})$,
  exchange connectivity of spanning forests, and concrete triangle circuit witness
  (Eqs. (A21)–(A27)):
  `Papers.«arxiv-2304.08531».forestTransitionMatrixInt_of_mem_inter`,
  `Papers.«arxiv-2304.08531».fundPathMatrix_exchange_pivot_sq`,
  `Papers.«arxiv-2304.08531».forestTransitionMatrixInt_exchange_pivot_row`,
  `Papers.«arxiv-2304.08531».forestTransitionMatrix_singleEdge_factorization`,
  `Papers.«arxiv-2304.08531».IsSingleEdgeExchange`,
  `Papers.«arxiv-2304.08531».exists_single_edge_exchange_chain`,
  `Papers.«arxiv-2304.08531».triangleCircuit`,
  `Papers.«arxiv-2304.08531».triangleSingleEdgeWitness`.

## Source correspondence

* Appendix A.2, Theorem 10 (`\label{thm330}`), Eq. (A23):
  `forestTransitionMatrixInt`, `forestTransitionMatrix`,
  `forestTransitionMatrixInt_mem_neg_one_zero_one`,
  `fundPathMatrix_mul_forestTransitionMatrixInt`,
  `forestTransitionMatrixInt_mul_cocycle`, `forestTransitionMatrixInt_self`,
  `forestTransitionMatrixInt_mul_symm`, `forestTransitionMatrix_mul_symm`,
  `invertibleForestTransitionMatrix`, `det_forestTransitionMatrixInt_eq_one_or_neg_one`,
  `isUnit_forestTransitionMatrix`, `forestFluxes_eq_transition_mulVec`,
  `forestFluxes_symm_eq_inv_mulVec`.
* Appendix A.2, Theorem 10 (`\label{thm330}`), Eqs. (A21)–(A27):
  `forestTransitionMatrixInt_of_mem_inter`, `fundPathMatrix_exchange_pivot_sq`,
  `forestTransitionMatrixInt_exchange_pivot_row`,
  `forestTransitionMatrix_singleEdge_factorization`, `triangleSingleEdgeWitness`.
* Appendix A.2, Theorem 10 (`\label{thm330}`), Eqs. (A28)–(A30) and exchange chain:
  `forestCharges_symm_eq_transpose_mulVec`, `forestPhaseEquiv`,
  `isSymplectomorphism_forestPhaseEquiv`, `forestCotangentEquiv`,
  `isSymplectomorphism_forestCotangentEquiv`, `IsSingleEdgeExchange`,
  `exists_single_edge_exchange_chain`.
-/

public section

open Set Function Matrix
open scoped Graph

namespace Papers.arxiv_2304_08531

/-! ### 1. Spanning-Forest Transition Matrices, Cocycle Laws, and Unimodularity -/

section TransitionMatrices

variable {α β : Type*}

private theorem vecMul_fullIncidenceMatrix_int_eq_zero_of_forest {F : Graph α β}
    [Finite V(F)] [Fintype E(F)] (hF : F.IsForest) (oF : F.Orientation)
    (y : E(F) → ℤ) (hker : y ᵥ* fullIncidenceMatrix oF ℤ = 0) : y = 0 := by
  classical
  have _ : Fintype V(F) := Fintype.ofFinite V(F)
  let yR : E(F) → ℝ := fun e ↦ (y e : ℝ)
  have hkerR : yR ᵥ* fullIncidenceMatrix oF ℝ = 0 := by
    ext v
    have hv := congrFun hker v
    have hmap : ((y ᵥ* fullIncidenceMatrix oF ℤ) v : ℝ) = (yR ᵥ* fullIncidenceMatrix oF ℝ) v := by
      simp [yR, vecMul, dotProduct, fullIncidenceMatrix_apply]
    rw [← hmap, hv, Pi.zero_apply, Int.cast_zero, Pi.zero_apply]
  obtain ⟨φ, hφ⟩ := exists_nodeFlux_of_kvl oF yR
    fun _ p hp ↦ False.elim (Graph.isForest_def.mp hF p hp)
  have hmul : yR = fullIncidenceMatrix oF ℝ *ᵥ φ := by
    rw [hφ, branchFluxOfNodeFlux_def]
  have hdot : yR ⬝ᵥ yR = 0 := by
    calc yR ⬝ᵥ yR = yR ⬝ᵥ (fullIncidenceMatrix oF ℝ *ᵥ φ) := by nth_rw 2 [hmul]
      _ = (yR ᵥ* fullIncidenceMatrix oF ℝ) ⬝ᵥ φ := Matrix.dotProduct_mulVec yR _ φ
      _ = 0 := by rw [hkerR, zero_dotProduct]
  have hyR0 : yR = 0 := dotProduct_self_eq_zero.mp hdot
  ext e
  exact Int.cast_eq_zero.mp (congrFun hyR0 e)

/-- Integer spanning-forest transition matrix `Σ_ℤ(F, F')_{f, f'} = K_{f, f'}(F') ∈ {-1, 0, 1}`
expressing branches of `F` in terms of branches of `F'`. -/
@[expose] noncomputable def forestTransitionMatrixInt (C : Circuit α β) [DecidableEq β]
    {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph) : Matrix E(F) E(F') ℤ :=
  fun f f' ↦ fundPathMatrix C hF' ⟨f.1, hF.le.edgeSet_mono f.2⟩ f'

theorem forestTransitionMatrixInt_def (C : Circuit α β) [DecidableEq β]
    {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph) :
    forestTransitionMatrixInt C hF hF' =
      fun f f' ↦ fundPathMatrix C hF' ⟨f.1, hF.le.edgeSet_mono f.2⟩ f' := rfl

@[simp, grind =]
theorem forestTransitionMatrixInt_apply (C : Circuit α β) [DecidableEq β]
    {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph) (f : E(F)) (f' : E(F')) :
    forestTransitionMatrixInt C hF hF' f f' =
      fundPathMatrix C hF' ⟨f.1, hF.le.edgeSet_mono f.2⟩ f' := rfl

/-- Real spanning-forest transition matrix `Σ(F, F')` obtained by casting `Σ_ℤ(F, F')` to `ℝ`. -/
@[expose] noncomputable def forestTransitionMatrix (C : Circuit α β) [DecidableEq β]
    {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph) : Matrix E(F) E(F') ℝ :=
  (forestTransitionMatrixInt C hF hF').map Int.cast

theorem forestTransitionMatrix_def (C : Circuit α β) [DecidableEq β]
    {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph) :
    forestTransitionMatrix C hF hF' = (forestTransitionMatrixInt C hF hF').map Int.cast := rfl

@[simp, grind =]
theorem forestTransitionMatrix_apply (C : Circuit α β) [DecidableEq β]
    {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph) (f : E(F)) (f' : E(F')) :
    forestTransitionMatrix C hF hF' f f' = (forestTransitionMatrixInt C hF hF' f f' : ℝ) := rfl

/-- Every entry of `Σ_ℤ(F, F')` lies in `{-1, 0, 1}`. -/
theorem forestTransitionMatrixInt_mem_neg_one_zero_one (C : Circuit α β) [DecidableEq β]
    {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph) (f : E(F)) (f' : E(F')) :
    forestTransitionMatrixInt C hF hF' f f' = 1 ∨
      forestTransitionMatrixInt C hF hF' f f' = 0 ∨
      forestTransitionMatrixInt C hF hF' f f' = -1 :=
  fundPathMatrix_mem_neg_one_zero_one C hF' ⟨f.1, hF.le.edgeSet_mono f.2⟩ f'

/-- Fundamental path matrix transition identity `K(F) * Σ_ℤ(F, F') = K(F')`. -/
theorem fundPathMatrix_mul_forestTransitionMatrixInt (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} [Fintype E(F)]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph) :
    fundPathMatrix C hF * forestTransitionMatrixInt C hF hF' = fundPathMatrix C hF' := by
  classical
  have _ : Finite V(C.capSubgraph) := C.instFiniteVertexSetCapSubgraph
  have _ : Fintype E(F') := hF'.finite_edgeSet.fintype
  have _ : Finite V(F') := by
    rw [hF'.vertexSet_eq, C.vertexSet_capSubgraph]; infer_instance
  have _ : Fintype V(F') := Fintype.ofFinite V(F')
  let eVV' : V(F) ≃ V(F') := (forestVertexEquiv C hF).trans (forestVertexEquiv C hF').symm
  let oF := C.capOrientation.restrict hF.le
  let oF' := C.capOrientation.restrict hF'.le
  have hstep : forestTransitionMatrixInt C hF hF' * (fullIncidenceMatrix oF' ℤ).submatrix id eVV' =
      fullIncidenceMatrix oF ℤ := by
    ext f v
    have hmul := congrFun (congrFun (capIncidenceMatrix_submatrix_vertexEquiv_eq C hF')
      ⟨f.1, hF.le.edgeSet_mono f.2⟩) (eVV' v)
    have hres : fullIncidenceMatrix oF ℤ f v =
        C.capIncidenceMatrix ℤ ⟨f.1, hF.le.edgeSet_mono f.2⟩ (forestVertexEquiv C hF v) := by
      rw [C.capIncidenceMatrix_def, fullIncidenceMatrix_restrict_apply C.capOrientation hF.le f v]
      rfl
    have heq : forestVertexEquiv C hF' (eVV' v) = forestVertexEquiv C hF v := by
      simp [eVV']
    rw [hres, ← heq]
    simpa [Matrix.mul_apply, forestTransitionMatrixInt_apply] using hmul.symm
  have hprod : (fundPathMatrix C hF * forestTransitionMatrixInt C hF hF') *
      (fullIncidenceMatrix oF' ℤ).submatrix id eVV' =
      fundPathMatrix C hF' * (fullIncidenceMatrix oF' ℤ).submatrix id eVV' := by
    rw [Matrix.mul_assoc, hstep, ← capIncidenceMatrix_submatrix_vertexEquiv_eq C hF]
    ext e v
    have hmul' := congrFun (congrFun (capIncidenceMatrix_submatrix_vertexEquiv_eq C hF') e)
      (eVV' v)
    have heq : forestVertexEquiv C hF' (eVV' v) = forestVertexEquiv C hF v := by
      simp [eVV']
    simpa [Matrix.mul_apply, heq] using hmul'
  ext e f'
  have hrow : ((fundPathMatrix C hF * forestTransitionMatrixInt C hF hF') e -
      fundPathMatrix C hF' e) ᵥ* fullIncidenceMatrix oF' ℤ = 0 := by
    ext v'
    have hv := congrFun (congrFun hprod e) (eVV'.symm v')
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply] at hv
    simp only [vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    exact sub_eq_zero.mpr hv
  have hzero := vecMul_fullIncidenceMatrix_int_eq_zero_of_forest hF'.isForest oF' _ hrow
  exact congrFun (sub_eq_zero.mp hzero) f'

/-- Real fundamental path matrix transition identity `K(F) * Σ(F, F') = K(F')`. -/
theorem fundPathMatrix_real_mul_forestTransitionMatrix (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} [Fintype E(F)]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph) :
    (fundPathMatrix C hF).map Int.cast * forestTransitionMatrix C hF hF' =
      (fundPathMatrix C hF').map Int.cast := by
  ext e f'
  have h := congrFun (congrFun (fundPathMatrix_mul_forestTransitionMatrixInt C hF hF') e) f'
  have hcast : ((fundPathMatrix C hF * forestTransitionMatrixInt C hF hF') e f' : ℝ) =
      (fundPathMatrix C hF' e f' : ℝ) := congrArg Int.cast h
  simpa [Matrix.mul_apply, forestTransitionMatrix_apply] using hcast

/-- Cocycle identity `Σ_ℤ(F₀, F) * Σ_ℤ(F, F') = Σ_ℤ(F₀, F')` over `ℤ`. -/
theorem forestTransitionMatrixInt_mul_cocycle (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F₀ F F' : Graph α β} [Fintype E(F)]
    (hF₀ : F₀.IsSpanningForest C.capSubgraph) (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph) :
    forestTransitionMatrixInt C hF₀ hF * forestTransitionMatrixInt C hF hF' =
      forestTransitionMatrixInt C hF₀ hF' := by
  ext f₀ f'
  have h := congrFun (congrFun (fundPathMatrix_mul_forestTransitionMatrixInt C hF hF')
    ⟨f₀.1, hF₀.le.edgeSet_mono f₀.2⟩) f'
  simpa [Matrix.mul_apply, forestTransitionMatrixInt_apply] using h

/-- Cocycle identity `Σ(F₀, F) * Σ(F, F') = Σ(F₀, F')` over `ℝ`. -/
theorem forestTransitionMatrix_mul_cocycle (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F₀ F F' : Graph α β} [Fintype E(F)]
    (hF₀ : F₀.IsSpanningForest C.capSubgraph) (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph) :
    forestTransitionMatrix C hF₀ hF * forestTransitionMatrix C hF hF' =
      forestTransitionMatrix C hF₀ hF' := by
  ext f₀ f'
  have h := congrFun (congrFun (forestTransitionMatrixInt_mul_cocycle C hF₀ hF hF') f₀) f'
  have hcast : ((forestTransitionMatrixInt C hF₀ hF *
      forestTransitionMatrixInt C hF hF') f₀ f' : ℝ) =
      (forestTransitionMatrixInt C hF₀ hF' f₀ f' : ℝ) := congrArg Int.cast h
  simpa [Matrix.mul_apply, forestTransitionMatrix_apply] using hcast

/-- Self-transition identity `Σ_ℤ(F, F) = 1`. -/
@[simp]
theorem forestTransitionMatrixInt_self (C : Circuit α β) [DecidableEq β] {F : Graph α β}
    (hF : F.IsSpanningForest C.capSubgraph) :
    forestTransitionMatrixInt C hF hF = 1 := by
  ext f f'
  rw [forestTransitionMatrixInt_apply, fundPathMatrix_of_mem_forest, Matrix.one_apply]

/-- Self-transition identity `Σ(F, F) = 1`. -/
@[simp]
theorem forestTransitionMatrix_self (C : Circuit α β) [DecidableEq β] {F : Graph α β}
    (hF : F.IsSpanningForest C.capSubgraph) :
    forestTransitionMatrix C hF hF = 1 := by
  ext f f'
  rw [forestTransitionMatrix_apply, forestTransitionMatrixInt_self]
  simp [Matrix.one_apply]

/-- Mutual inverse law `Σ_ℤ(F, F') * Σ_ℤ(F', F) = 1` over `ℤ`. -/
theorem forestTransitionMatrixInt_mul_symm (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph) :
    forestTransitionMatrixInt C hF hF' * forestTransitionMatrixInt C hF' hF = 1 :=
  (forestTransitionMatrixInt_mul_cocycle C hF hF' hF).trans (forestTransitionMatrixInt_self C hF)

/-- Mutual inverse law `Σ(F, F') * Σ(F', F) = 1` over `ℝ`. -/
theorem forestTransitionMatrix_mul_symm (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph) :
    forestTransitionMatrix C hF hF' * forestTransitionMatrix C hF' hF = 1 :=
  (forestTransitionMatrix_mul_cocycle C hF hF' hF).trans (forestTransitionMatrix_self C hF)

/-- All spanning forests of `C.capSubgraph` have the same edge cardinality. -/
theorem card_edgeSet_spanningForest_eq (C : Circuit α β) [Finite V(C.graph)]
    {F F' : Graph α β} [Fintype E(F)] [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph) :
    Fintype.card E(F) = Fintype.card E(F') := by
  have _ : Finite V(C.capSubgraph) := C.instFiniteVertexSetCapSubgraph
  have h1 := hF.ncard_edgeSet_add_componentCount
  have h2 := hF'.ncard_edgeSet_add_componentCount
  have hc1 : E(F).ncard = Fintype.card E(F) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hc2 : E(F').ncard = Fintype.card E(F') := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  omega

/-- Invertibility witness for `(forestTransitionMatrix C hF hF').submatrix id e.symm` along an
index equivalence `e : E(F') ≃ E(F)`. -/
@[expose, instance_reducible]
noncomputable def invertibleForestTransitionMatrix (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} [Fintype E(F)] [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph)
    (e : E(F') ≃ E(F)) :
    Invertible ((forestTransitionMatrix C hF hF').submatrix id e.symm) where
  invOf := (forestTransitionMatrix C hF' hF).submatrix e.symm id
  invOf_mul_self := by
    ext f₁ f₂
    have hmul := congrFun (congrFun (forestTransitionMatrix_mul_symm C hF' hF)
      (e.symm f₁)) (e.symm f₂)
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      e.symm.apply_eq_iff_eq] at hmul ⊢
    exact hmul
  mul_invOf_self := by
    ext f₁ f₂
    have hmul := congrFun (congrFun (forestTransitionMatrix_mul_symm C hF hF') f₁) f₂
    change (∑ j : E(F'), forestTransitionMatrix C hF hF' f₁ j *
      forestTransitionMatrix C hF' hF j f₂) = (1 : Matrix E(F) E(F) ℝ) f₁ f₂ at hmul
    change (∑ f : E(F), forestTransitionMatrix C hF hF' f₁ (e.symm f) *
      forestTransitionMatrix C hF' hF (e.symm f) f₂) = (1 : Matrix E(F) E(F) ℝ) f₁ f₂
    rw [← hmul]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Unimodularity `det = ±1` of `Σ_ℤ(F, F')` along any index equivalence `e : E(F') ≃ E(F)`. -/
theorem det_forestTransitionMatrixInt_submatrix_eq_one_or_neg_one (C : Circuit α β)
    [Finite V(C.graph)] [DecidableEq β] {F F' : Graph α β} [Fintype E(F)]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph)
    (e : E(F') ≃ E(F)) :
    ((forestTransitionMatrixInt C hF hF').submatrix id e.symm).det = 1 ∨
      ((forestTransitionMatrixInt C hF hF').submatrix id e.symm).det = -1 := by
  have _ : Finite V(C.capSubgraph) := C.instFiniteVertexSetCapSubgraph
  have _ : Fintype E(F') := hF'.finite_edgeSet.fintype
  let A : Matrix E(F) E(F) ℤ := (forestTransitionMatrixInt C hF hF').submatrix id e.symm
  let B : Matrix E(F) E(F) ℤ := (forestTransitionMatrixInt C hF' hF).submatrix e.symm id
  have hAB : A * B = 1 := by
    ext f₁ f₂
    have hmul := congrFun (congrFun (forestTransitionMatrixInt_mul_symm C hF hF') f₁) f₂
    change (∑ j : E(F'), forestTransitionMatrixInt C hF hF' f₁ j *
      forestTransitionMatrixInt C hF' hF j f₂) = (1 : Matrix E(F) E(F) ℤ) f₁ f₂ at hmul
    change (∑ f : E(F), forestTransitionMatrixInt C hF hF' f₁ (e.symm f) *
      forestTransitionMatrixInt C hF' hF (e.symm f) f₂) = (1 : Matrix E(F) E(F) ℤ) f₁ f₂
    rw [← hmul]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  exact Int.eq_one_or_neg_one_of_mul_eq_one hdet

/-- Unimodularity `det = ±1` of `Σ_ℤ(F, F')` along the canonical cardinality equivalence
`Fintype.equivOfCardEq`. -/
theorem det_forestTransitionMatrixInt_eq_one_or_neg_one (C : Circuit α β)
    [Finite V(C.graph)] [DecidableEq β] {F F' : Graph α β} [Fintype E(F)] [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph) :
    let e : E(F') ≃ E(F) := Fintype.equivOfCardEq (card_edgeSet_spanningForest_eq C hF' hF)
    ((forestTransitionMatrixInt C hF hF').submatrix id e.symm).det = 1 ∨
      ((forestTransitionMatrixInt C hF hF').submatrix id e.symm).det = -1 :=
  det_forestTransitionMatrixInt_submatrix_eq_one_or_neg_one C hF hF' _

/-- Invertibility in `Matrix E(F) E(F) ℝ` of `Σ(F, F')` along any index equivalence
`e : E(F') ≃ E(F)`. -/
theorem isUnit_forestTransitionMatrix_submatrix (C : Circuit α β)
    [Finite V(C.graph)] [DecidableEq β] {F F' : Graph α β} [Fintype E(F)]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph)
    (e : E(F') ≃ E(F)) :
    IsUnit ((forestTransitionMatrix C hF hF').submatrix id e.symm) := by
  have _ : Finite V(C.capSubgraph) := C.instFiniteVertexSetCapSubgraph
  have _ : Fintype E(F') := hF'.finite_edgeSet.fintype
  let _ := invertibleForestTransitionMatrix C hF hF' e
  exact isUnit_of_invertible _

/-- Invertibility in `Matrix E(F) E(F) ℝ` of `Σ(F, F')` along the canonical cardinality
equivalence `Fintype.equivOfCardEq`. -/
theorem isUnit_forestTransitionMatrix (C : Circuit α β)
    [Finite V(C.graph)] [DecidableEq β] {F F' : Graph α β} [Fintype E(F)] [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph) :
    let e : E(F') ≃ E(F) := Fintype.equivOfCardEq (card_edgeSet_spanningForest_eq C hF' hF)
    IsUnit ((forestTransitionMatrix C hF hF').submatrix id e.symm) :=
  isUnit_forestTransitionMatrix_submatrix C hF hF' _

end TransitionMatrices

/-! ### 2. Canonical Coordinate Transformations and Symplectomorphism Invariance -/

section CoordinateTransformations

variable {α β : Type*}

/-- Branch-flux transformation law `Φ(F) = Σ(F, F') *ᵥ Φ(F')`. -/
theorem forestFluxes_eq_transition_mulVec (C : Circuit α β) [Finite V(C.graph)] [DecidableEq β]
    {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    [Fintype E(F')] (hF' : F'.IsSpanningForest C.capSubgraph) (φ : V(C.capSubgraph) → ℝ) :
    forestFluxes C hF φ = forestTransitionMatrix C hF hF' *ᵥ forestFluxes C hF' φ := by
  have _ : Fintype V(C.graph) := Fintype.ofFinite V(C.graph)
  ext f
  have hbr := congrFun (branchFluxOfNodeFlux_cap_eq_fundPathMatrix_mulVec C hF' φ)
    ⟨f.1, hF.le.edgeSet_mono f.2⟩
  rw [branchFluxOfNodeFlux_apply, ← forestFluxes_apply C hF φ f] at hbr
  exact hbr

/-- Inverse branch-flux transformation law `Φ(F') = Σ(F', F) *ᵥ Φ(F)`. -/
theorem forestFluxes_symm_eq_inv_mulVec (C : Circuit α β) [Finite V(C.graph)] [DecidableEq β]
    {F F' : Graph α β} [Fintype E(F)] (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph) (φ : V(C.capSubgraph) → ℝ) :
    forestFluxes C hF' φ = forestTransitionMatrix C hF' hF *ᵥ forestFluxes C hF φ :=
  forestFluxes_eq_transition_mulVec C hF' hF φ

/-- Reindexed matrix-inverse branch-flux transformation law `Φ(F') ∘ e⁻¹ = Σ_reidx⁻¹ *ᵥ Φ(F)`. -/
theorem forestFluxes_submatrix_eq_inv_mulVec (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} [Fintype E(F)]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph)
    (e : E(F') ≃ E(F)) (φ : V(C.capSubgraph) → ℝ) :
    forestFluxes C hF' φ ∘ e.symm =
      ((forestTransitionMatrix C hF hF').submatrix id e.symm)⁻¹ *ᵥ forestFluxes C hF φ := by
  have _ : Finite V(C.capSubgraph) := C.instFiniteVertexSetCapSubgraph
  have _ : Fintype E(F') := hF'.finite_edgeSet.fintype
  let _ := invertibleForestTransitionMatrix C hF hF' e
  have hinv : ((forestTransitionMatrix C hF hF').submatrix id e.symm)⁻¹ =
      (forestTransitionMatrix C hF' hF).submatrix e.symm id := (invOf_eq_nonsing_inv _).symm
  rw [hinv, forestFluxes_symm_eq_inv_mulVec C hF hF' φ]
  ext f
  simp [Matrix.mulVec, dotProduct]

/-- Charge transformation law `Q(F') = Σ(F, F')ᵀ *ᵥ Q(F)`. -/
theorem forestCharges_symm_eq_transpose_mulVec (C : Circuit α β) [Finite V(C.graph)]
    [Fintype E(C.graph)] [DecidableEq β] {F F' : Graph α β} [Fintype E(F)]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph)
    (q : E(C.capSubgraph) → ℝ) :
    forestCharges C hF' q = (forestTransitionMatrix C hF hF')ᵀ *ᵥ forestCharges C hF q := by
  ext f'
  rw [forestCharges_apply, Matrix.mulVec, dotProduct]
  have hK := fundPathMatrix_real_mul_forestTransitionMatrix C hF hF'
  have hsum : ∑ f : E(F), (forestTransitionMatrix C hF hF')ᵀ f' f * forestCharges C hF q f =
      ∑ e : E(C.capSubgraph), ((fundPathMatrix C hF').map Int.cast) e f' * q e := by
    simp only [Matrix.transpose_apply, forestCharges_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← hK, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [forestTransitionMatrix_apply, Matrix.map_apply]
    ring
  rw [hsum]
  simp

/-- Inverse charge transformation law `Q(F) = Σ(F', F)ᵀ *ᵥ Q(F')`. -/
theorem forestCharges_eq_transpose_mulVec (C : Circuit α β) [Finite V(C.graph)]
    [Fintype E(C.graph)] [DecidableEq β] {F F' : Graph α β} [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph)
    (q : E(C.capSubgraph) → ℝ) :
    forestCharges C hF q = (forestTransitionMatrix C hF' hF)ᵀ *ᵥ forestCharges C hF' q :=
  forestCharges_symm_eq_transpose_mulVec C hF' hF q

/-- Linear phase-space equivalence `(Φ, Q) ↦ (Σ(F', F) *ᵥ Φ, Σ(F, F')ᵀ *ᵥ Q)` between canonical
spanning-forest coordinates of `F` and `F'`. -/
@[expose] noncomputable def forestPhaseEquiv (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} [Fintype E(F)] [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph) :
    ((E(F) → ℝ) × (E(F) → ℝ)) ≃ₗ[ℝ] ((E(F') → ℝ) × (E(F') → ℝ)) where
  toFun z := (forestTransitionMatrix C hF' hF *ᵥ z.1,
    (forestTransitionMatrix C hF hF')ᵀ *ᵥ z.2)
  invFun w := (forestTransitionMatrix C hF hF' *ᵥ w.1,
    (forestTransitionMatrix C hF' hF)ᵀ *ᵥ w.2)
  map_add' z₁ z₂ := by
    ext f' <;> simp [Matrix.mulVec_add]
  map_smul' c z := by
    ext f' <;> simp [Matrix.mulVec_smul]
  left_inv z := by
    ext f
    · simp [Matrix.mulVec_mulVec, forestTransitionMatrix_mul_symm C hF hF']
    · simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        forestTransitionMatrix_mul_symm C hF hF']
  right_inv w := by
    ext f'
    · simp [Matrix.mulVec_mulVec, forestTransitionMatrix_mul_symm C hF' hF]
    · simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        forestTransitionMatrix_mul_symm C hF' hF]

@[simp]
theorem forestPhaseEquiv_apply (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} [Fintype E(F)] [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph)
    (z : (E(F) → ℝ) × (E(F) → ℝ)) :
    forestPhaseEquiv C hF hF' z =
      (forestTransitionMatrix C hF' hF *ᵥ z.1, (forestTransitionMatrix C hF hF')ᵀ *ᵥ z.2) := rfl

@[simp]
theorem forestPhaseEquiv_symm (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} [Fintype E(F)] [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph) :
    (forestPhaseEquiv C hF hF').symm = forestPhaseEquiv C hF' hF := rfl

/-- `forestPhaseEquiv` carries `(forestFluxes C hF φ, forestCharges C hF q)` directly to
`(forestFluxes C hF' φ, forestCharges C hF' q)`. -/
theorem forestPhaseEquiv_forestFluxes_forestCharges (C : Circuit α β) [Finite V(C.graph)]
    [Fintype E(C.graph)] [DecidableEq β] {F F' : Graph α β} [Fintype E(F)] [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph)
    (φ : V(C.capSubgraph) → ℝ) (q : E(C.capSubgraph) → ℝ) :
    forestPhaseEquiv C hF hF' (forestFluxes C hF φ, forestCharges C hF q) =
      (forestFluxes C hF' φ, forestCharges C hF' q) := by
  ext f'
  · exact congrFun (forestFluxes_symm_eq_inv_mulVec C hF hF' φ).symm f'
  · exact congrFun (forestCharges_symm_eq_transpose_mulVec C hF hF' q).symm f'

/-- `forestPhaseEquiv C hF hF'` is a linear symplectomorphism for the canonical symplectic form
`noncanonicalSymplecticForm 1`. -/
theorem isSymplectomorphism_forestPhaseEquiv (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} [Fintype E(F)] [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph) :
    (@noncanonicalSymplecticForm E(F) _ _ 1 invertibleOne).IsSymplectomorphism
      (@noncanonicalSymplecticForm E(F') _ _ 1 invertibleOne)
      (forestPhaseEquiv C hF hF') := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro u v
  have hterm : ∀ a b : E(F) → ℝ,
      ((forestTransitionMatrix C hF hF')ᵀ *ᵥ b) ⬝ᵥ
        ((1 : Matrix E(F') E(F') ℝ) *ᵥ (forestTransitionMatrix C hF' hF *ᵥ a)) =
        b ⬝ᵥ ((1 : Matrix E(F) E(F) ℝ) *ᵥ a) := by
    intro a b
    rw [Matrix.one_mulVec, Matrix.one_mulVec, ← Matrix.vecMul_transpose,
      Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      forestTransitionMatrix_mul_symm C hF hF', Matrix.one_mulVec]
  simp only [forestPhaseEquiv_apply, noncanonicalSymplecticForm_apply, hterm]

/-- Cotangent-space equivalence `((E(F) → ℝ) × Dual) ≃ₗ[ℝ] ((E(F') → ℝ) × Dual)` induced by
spanning-forest change. -/
@[expose] noncomputable def forestCotangentEquiv (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} [Fintype E(F)] [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph) :
    ((E(F) → ℝ) × Module.Dual ℝ (E(F) → ℝ)) ≃ₗ[ℝ]
      ((E(F') → ℝ) × Module.Dual ℝ (E(F') → ℝ)) where
  toFun z := (forestTransitionMatrix C hF' hF *ᵥ z.1,
    z.2.comp (Matrix.mulVecLin (forestTransitionMatrix C hF hF')))
  invFun w := (forestTransitionMatrix C hF hF' *ᵥ w.1,
    w.2.comp (Matrix.mulVecLin (forestTransitionMatrix C hF' hF)))
  map_add' z₁ z₂ := by
    ext x
    · simp [Matrix.mulVec_add]
    · simp
  map_smul' c z := by
    ext x
    · simp [Matrix.mulVec_smul]
    · simp
  left_inv z := by
    refine Prod.ext ?_ (LinearMap.ext fun Φ ↦ ?_)
    · ext x
      simp [Matrix.mulVec_mulVec, forestTransitionMatrix_mul_symm C hF hF']
    · simp [Matrix.mulVec_mulVec, forestTransitionMatrix_mul_symm C hF hF']
  right_inv w := by
    refine Prod.ext ?_ (LinearMap.ext fun Φ' ↦ ?_)
    · ext x
      simp [Matrix.mulVec_mulVec, forestTransitionMatrix_mul_symm C hF' hF]
    · simp [Matrix.mulVec_mulVec, forestTransitionMatrix_mul_symm C hF' hF]

@[simp]
theorem forestCotangentEquiv_apply (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} [Fintype E(F)] [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph)
    (z : (E(F) → ℝ) × Module.Dual ℝ (E(F) → ℝ)) :
    forestCotangentEquiv C hF hF' z =
      (forestTransitionMatrix C hF' hF *ᵥ z.1,
        z.2.comp (Matrix.mulVecLin (forestTransitionMatrix C hF hF'))) := rfl

@[simp]
theorem forestCotangentEquiv_symm (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} [Fintype E(F)] [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph) :
    (forestCotangentEquiv C hF hF').symm = forestCotangentEquiv C hF' hF := rfl

/-- `forestCotangentEquiv C hF hF'` is a linear symplectomorphism with respect to
`TauCeti.cotangentSymplecticForm`. -/
theorem isSymplectomorphism_forestCotangentEquiv (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} [Fintype E(F)] [Fintype E(F')]
    (hF : F.IsSpanningForest C.capSubgraph) (hF' : F'.IsSpanningForest C.capSubgraph) :
    (TauCeti.cotangentSymplecticForm (V := E(F) → ℝ)).IsSymplectomorphism
      (TauCeti.cotangentSymplecticForm (V := E(F') → ℝ))
      (forestCotangentEquiv C hF hF') := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro u v
  simp [forestCotangentEquiv_apply, TauCeti.cotangentSymplecticForm_apply,
    Matrix.mulVec_mulVec, forestTransitionMatrix_mul_symm C hF hF']

end CoordinateTransformations

/-! ### 3. Single-Edge Exchange Factorization and Exchange Connectivity -/

section SingleEdgeExchange

variable {α β : Type*}

/-- On edges common to `F` and `F'`, the transition matrix `Σ_ℤ(F, F')` restricts to the
identity. -/
theorem forestTransitionMatrixInt_of_mem_inter (C : Circuit α β) [DecidableEq β]
    {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph) {f₁ : β} {A : Set β}
    (hEF' : E(F') = insert f₁ A) (f : E(F)) (hfA : f.1 ∈ A) (f' : E(F')) :
    forestTransitionMatrixInt C hF hF' f f' = if f'.1 = f.1 then 1 else 0 := by
  have hf' : f.1 ∈ E(F') := hEF' ▸ Set.mem_insert_of_mem f₁ hfA
  rw [forestTransitionMatrixInt_apply]
  have h := fundPathMatrix_of_mem_forest C hF' ⟨f.1, hf'⟩ f'
  simpa [Subtype.ext_iff, eq_comm] using h

/-- For a single-edge exchange `E(F) = insert f₀ A`, `E(F') = insert f₁ A`, the pivot entries
satisfy `K_{f₁, f₀}(F) * K_{f₀, f₁}(F') = 1`. -/
theorem fundPathMatrix_exchange_pivot_sq (C : Circuit α β) [Finite V(C.graph)] [DecidableEq β]
    {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph)
    {f₀ f₁ : β} {A : Set β} (hf₀A : f₀ ∉ A)
    (hEF : E(F) = insert f₀ A) (hEF' : E(F') = insert f₁ A) :
    fundPathMatrix C hF ⟨f₁, hF'.le.edgeSet_mono (hEF' ▸ Set.mem_insert f₁ A)⟩
        ⟨f₀, hEF ▸ Set.mem_insert f₀ A⟩ *
      fundPathMatrix C hF' ⟨f₀, hF.le.edgeSet_mono (hEF ▸ Set.mem_insert f₀ A)⟩
        ⟨f₁, hEF' ▸ Set.mem_insert f₁ A⟩ = 1 := by
  have _ : Finite V(C.capSubgraph) := C.instFiniteVertexSetCapSubgraph
  have _ : Fintype E(F') := hF'.finite_edgeSet.fintype
  let e₀ : E(F) := ⟨f₀, hEF ▸ Set.mem_insert f₀ A⟩
  let e₁ : E(F') := ⟨f₁, hEF' ▸ Set.mem_insert f₁ A⟩
  have hmul := congrFun (congrFun (forestTransitionMatrixInt_mul_symm C hF hF') e₀) e₀
  rw [Matrix.mul_apply, Matrix.one_apply_eq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ e₁)] at hmul
  have herase : ∑ f' ∈ Finset.univ.erase e₁,
      forestTransitionMatrixInt C hF hF' e₀ f' *
        forestTransitionMatrixInt C hF' hF f' e₀ = 0 := by
    refine Finset.sum_eq_zero fun f' hf' ↦ ?_
    have hne : f'.1 ≠ f₁ := fun hEq ↦ (Finset.ne_of_mem_erase hf') (Subtype.ext hEq)
    have hf'A : f'.1 ∈ A := ((by simpa [hEF'] using f'.2 : f'.1 = f₁ ∨ f'.1 ∈ A)).resolve_left hne
    have hrow := forestTransitionMatrixInt_of_mem_inter C hF' hF hEF f' hf'A e₀
    have hf₀_ne : e₀.1 ≠ f'.1 := fun hEq ↦ hf₀A (by change e₀.1 ∈ A; rw [hEq]; exact hf'A)
    rw [hrow]
    simp [hf₀_ne]
  rw [herase, add_zero, mul_comm] at hmul
  exact hmul

/-- Nonvanishing of the exchange pivot entry `K_{f₁, f₀}(F) ≠ 0`. -/
theorem fundPathMatrix_exchange_pivot_ne_zero (C : Circuit α β) [Finite V(C.graph)] [DecidableEq β]
    {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph)
    {f₀ f₁ : β} {A : Set β} (hf₀A : f₀ ∉ A)
    (hEF : E(F) = insert f₀ A) (hEF' : E(F') = insert f₁ A) :
    fundPathMatrix C hF ⟨f₁, hF'.le.edgeSet_mono (hEF' ▸ Set.mem_insert f₁ A)⟩
      ⟨f₀, hEF ▸ Set.mem_insert f₀ A⟩ ≠ 0 :=
  left_ne_zero_of_mul_eq_one (fundPathMatrix_exchange_pivot_sq C hF hF' hf₀A hEF hEF')

/-- The exchange pivot entry `K_{f₁, f₀}(F)` belongs to `{1, -1}`. -/
theorem fundPathMatrix_exchange_pivot_mem_neg_one_one (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph)
    {f₀ f₁ : β} {A : Set β} (hf₀A : f₀ ∉ A)
    (hEF : E(F) = insert f₀ A) (hEF' : E(F') = insert f₁ A) :
    fundPathMatrix C hF ⟨f₁, hF'.le.edgeSet_mono (hEF' ▸ Set.mem_insert f₁ A)⟩
        ⟨f₀, hEF ▸ Set.mem_insert f₀ A⟩ = 1 ∨
      fundPathMatrix C hF ⟨f₁, hF'.le.edgeSet_mono (hEF' ▸ Set.mem_insert f₁ A)⟩
        ⟨f₀, hEF ▸ Set.mem_insert f₀ A⟩ = -1 :=
  Int.eq_one_or_neg_one_of_mul_eq_one (fundPathMatrix_exchange_pivot_sq C hF hF' hf₀A hEF hEF')

/-- Symmetry of the exchange pivot entry: `K_{f₀, f₁}(F') = K_{f₁, f₀}(F)`. -/
theorem fundPathMatrix_exchange_pivot_symm (C : Circuit α β) [Finite V(C.graph)] [DecidableEq β]
    {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph)
    {f₀ f₁ : β} {A : Set β} (hf₀A : f₀ ∉ A)
    (hEF : E(F) = insert f₀ A) (hEF' : E(F') = insert f₁ A) :
    fundPathMatrix C hF' ⟨f₀, hF.le.edgeSet_mono (hEF ▸ Set.mem_insert f₀ A)⟩
        ⟨f₁, hEF' ▸ Set.mem_insert f₁ A⟩ =
      fundPathMatrix C hF ⟨f₁, hF'.le.edgeSet_mono (hEF' ▸ Set.mem_insert f₁ A)⟩
        ⟨f₀, hEF ▸ Set.mem_insert f₀ A⟩ := by
  have hsq := fundPathMatrix_exchange_pivot_sq C hF hF' hf₀A hEF hEF'
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hsq with h1 | hm1
  · rw [h1, one_mul] at hsq
    exact hsq.trans h1.symm
  · rw [hm1] at hsq ⊢
    linarith

/-- Pivot-row formula for a single-edge exchange: for `f' ∈ E(F')` with `f'.1 ≠ f₁`,
`Σ_ℤ(F, F')_{f₀, f'} = - (K_{f₁, f₀}(F) * K_{f₁, f'}(F))`. -/
theorem forestTransitionMatrixInt_exchange_pivot_row (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph)
    {f₀ f₁ : β} {A : Set β} (hf₀A : f₀ ∉ A)
    (hEF : E(F) = insert f₀ A) (hEF' : E(F') = insert f₁ A)
    (f' : E(F')) (hf'₁ : f'.1 ≠ f₁) :
    forestTransitionMatrixInt C hF hF' ⟨f₀, hEF ▸ Set.mem_insert f₀ A⟩ f' =
      -(fundPathMatrix C hF ⟨f₁, hF'.le.edgeSet_mono (hEF' ▸ Set.mem_insert f₁ A)⟩
          ⟨f₀, hEF ▸ Set.mem_insert f₀ A⟩ *
        fundPathMatrix C hF ⟨f₁, hF'.le.edgeSet_mono (hEF' ▸ Set.mem_insert f₁ A)⟩
          ⟨f'.1, hEF ▸ Set.mem_insert_of_mem f₀
            ((Set.mem_insert_iff.mp (hEF' ▸ f'.2)).resolve_left hf'₁)⟩) := by
  have _ : Finite V(C.capSubgraph) := C.instFiniteVertexSetCapSubgraph
  have _ : Fintype E(F') := hF'.finite_edgeSet.fintype
  have hf'A : f'.1 ∈ A := ((by simpa [hEF'] using f'.2 : f'.1 = f₁ ∨ f'.1 ∈ A)).resolve_left hf'₁
  let e₀ : E(F) := ⟨f₀, hEF ▸ Set.mem_insert f₀ A⟩
  let e₁ : E(F') := ⟨f₁, hEF' ▸ Set.mem_insert f₁ A⟩
  let f'_in_F : E(F) := ⟨f'.1, hEF ▸ Set.mem_insert_of_mem f₀ hf'A⟩
  have hne₀ : e₀ ≠ f'_in_F := fun hEq ↦
    hf₀A (by change e₀.1 ∈ A; rw [congrArg Subtype.val hEq]; exact hf'A)
  have hmul := congrFun (congrFun (forestTransitionMatrixInt_mul_symm C hF hF') e₀) f'_in_F
  rw [Matrix.mul_apply, Matrix.one_apply_ne hne₀,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ e₁)] at hmul
  have hf'_mem : f' ∈ Finset.univ.erase e₁ :=
    Finset.mem_erase.mpr ⟨fun hEq ↦ hf'₁ (congrArg Subtype.val hEq), Finset.mem_univ f'⟩
  have herase : ∑ g' ∈ Finset.univ.erase e₁,
      forestTransitionMatrixInt C hF hF' e₀ g' *
        forestTransitionMatrixInt C hF' hF g' f'_in_F =
      forestTransitionMatrixInt C hF hF' e₀ f' := by
    rw [Finset.sum_eq_single f']
    · have hrow := forestTransitionMatrixInt_of_mem_inter C hF' hF hEF f' hf'A f'_in_F
      have hite : (if f'_in_F.1 = f'.1 then (1 : ℤ) else 0) = 1 := by
        split_ifs with h
        · rfl
        · exact absurd rfl h
      rw [hrow, hite, mul_one]
    · intro g' hg' hne
      have hg'₁ : g'.1 ≠ f₁ := fun hEq ↦ (Finset.ne_of_mem_erase hg') (Subtype.ext hEq)
      have hg'A : g'.1 ∈ A :=
        ((by simpa [hEF'] using g'.2 : g'.1 = f₁ ∨ g'.1 ∈ A)).resolve_left hg'₁
      have hrow := forestTransitionMatrixInt_of_mem_inter C hF' hF hEF g' hg'A f'_in_F
      have hne_val : f'_in_F.1 ≠ g'.1 := fun hEq ↦ hne (Subtype.ext hEq.symm)
      rw [hrow]
      simp [hne_val]
    · intro hnot; exact (hnot hf'_mem).elim
  rw [herase] at hmul
  have hpiv : forestTransitionMatrixInt C hF hF' e₀ e₁ =
      fundPathMatrix C hF ⟨f₁, hF'.le.edgeSet_mono (hEF' ▸ Set.mem_insert f₁ A)⟩ e₀ :=
    fundPathMatrix_exchange_pivot_symm C hF hF' hf₀A hEF hEF'
  rw [hpiv, forestTransitionMatrixInt_apply] at hmul
  change _ * _ + forestTransitionMatrixInt C hF hF' ⟨f₀, hEF ▸ Set.mem_insert f₀ A⟩ f' = 0 at hmul
  linarith

/-- Canonical equivalence `(↑A) ⊕ Unit ≃ E` for `E = insert f₀ A` with `f₀ ∉ A`. -/
@[expose] noncomputable def insertEdgeEquiv {f₀ : β} {A : Set β}
    (hf₀A : f₀ ∉ A) {E : Set β} (hE : E = insert f₀ A) : (↑A) ⊕ Unit ≃ E where
  toFun
    | Sum.inl a => ⟨a.1, hE ▸ Set.mem_insert_of_mem f₀ a.2⟩
    | Sum.inr () => ⟨f₀, hE ▸ Set.mem_insert f₀ A⟩
  invFun e := by
    classical
    exact if h : e.1 ∈ A then Sum.inl ⟨e.1, h⟩ else Sum.inr ()
  left_inv
    | Sum.inl a => by
      classical
      simp [a.2]
    | Sum.inr () => by
      classical
      simp [hf₀A]
  right_inv e := by
    classical
    dsimp only
    split_ifs with h
    · rfl
    · have he : e.1 = f₀ ∨ e.1 ∈ A := by simpa [hE] using e.2
      exact Subtype.ext (he.resolve_right h).symm

@[simp]
theorem insertEdgeEquiv_inl {f₀ : β} {A : Set β}
    (hf₀A : f₀ ∉ A) {E : Set β} (hE : E = insert f₀ A) (a : ↑A) :
    insertEdgeEquiv hf₀A hE (Sum.inl a) = ⟨a.1, hE ▸ Set.mem_insert_of_mem f₀ a.2⟩ := rfl

@[simp]
theorem insertEdgeEquiv_inr {f₀ : β} {A : Set β}
    (hf₀A : f₀ ∉ A) {E : Set β} (hE : E = insert f₀ A) :
    insertEdgeEquiv hf₀A hE (Sum.inr ()) = ⟨f₀, hE ▸ Set.mem_insert f₀ A⟩ := rfl

/-- Block factorization `S_block = D * (1 + N)` with `D * D = 1`, `N * N = 0`, and
`S_block⁻¹ = (1 - N) * D` for a single-edge exchange `E(F) = insert f₀ A`,
`E(F') = insert f₁ A`. -/
theorem forestTransitionMatrix_singleEdge_factorization (C : Circuit α β) [Finite V(C.graph)]
    [DecidableEq β] {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph)
    {f₀ f₁ : β} {A : Set β} [Fintype A] (hf₀A : f₀ ∉ A) (hf₁A : f₁ ∉ A)
    (hEF : E(F) = insert f₀ A) (hEF' : E(F') = insert f₁ A) :
    let eF : (↑A) ⊕ Unit ≃ E(F) := insertEdgeEquiv hf₀A hEF
    let eF' : (↑A) ⊕ Unit ≃ E(F') := insertEdgeEquiv hf₁A hEF'
    let S_block : Matrix ((↑A) ⊕ Unit) ((↑A) ⊕ Unit) ℝ :=
      (forestTransitionMatrix C hF hF').submatrix eF eF'
    let p : ℝ := (fundPathMatrix C hF
      ⟨f₁, hF'.le.edgeSet_mono (hEF' ▸ Set.mem_insert f₁ A)⟩
      ⟨f₀, hEF ▸ Set.mem_insert f₀ A⟩ : ℝ)
    let D : Matrix ((↑A) ⊕ Unit) ((↑A) ⊕ Unit) ℝ :=
      Matrix.fromBlocks 1 0 0 (Matrix.of fun _ _ ↦ p)
    let N : Matrix ((↑A) ⊕ Unit) ((↑A) ⊕ Unit) ℝ :=
      Matrix.fromBlocks 0 0
        (Matrix.of fun (_ : Unit) (a : ↑A) ↦ -(fundPathMatrix C hF
          ⟨f₁, hF'.le.edgeSet_mono (hEF' ▸ Set.mem_insert f₁ A)⟩
          ⟨a.1, hEF ▸ Set.mem_insert_of_mem f₀ a.2⟩ : ℝ)) 0
    S_block = D * (1 + N) ∧
      D * D = 1 ∧
      N * N = 0 ∧
      (1 - N) * D * S_block = 1 ∧
      S_block * ((1 - N) * D) = 1 ∧
      S_block⁻¹ = (1 - N) * D := by
  intro eF eF' S_block p D N
  have hp_sq : p * p = 1 := by
    rcases fundPathMatrix_exchange_pivot_mem_neg_one_one C hF hF' hf₀A hEF hEF' with h1 | hm1
    · simp [p, h1]
    · simp [p, hm1]
  have hDD : D * D = 1 := by
    rw [← Matrix.fromBlocks_one]
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases i with a | ⟨⟩ <;> rcases j with b | ⟨⟩
    · simp [D, Matrix.one_apply]
    · simp [D]
    · simp [D]
    · simp [D, hp_sq]
  have hNN : N * N = 0 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases i with a | ⟨⟩ <;> rcases j with b | ⟨⟩ <;> simp [N]
  have hfac : S_block = D * (1 + N) := by
    have h1N : (1 : Matrix ((↑A) ⊕ Unit) ((↑A) ⊕ Unit) ℝ) + N =
        Matrix.fromBlocks 1 0
          (Matrix.of fun (_ : Unit) (a : ↑A) ↦ -(fundPathMatrix C hF
            ⟨f₁, hF'.le.edgeSet_mono (hEF' ▸ Set.mem_insert f₁ A)⟩
            ⟨a.1, hEF ▸ Set.mem_insert_of_mem f₀ a.2⟩ : ℝ)) 1 := by
      rw [← Matrix.fromBlocks_one]
      ext i j
      rcases i with a | ⟨⟩ <;> rcases j with b | ⟨⟩ <;> simp [N, Matrix.one_apply]
    ext i j
    rw [h1N, Matrix.mul_apply, Fintype.sum_sum_type]
    dsimp only [S_block, eF, eF', D, p]
    rcases i with a | ⟨⟩ <;> rcases j with b | ⟨⟩
    · have hrow := forestTransitionMatrixInt_of_mem_inter C hF hF' hEF'
        (insertEdgeEquiv hf₀A hEF (Sum.inl a)) a.2 (insertEdgeEquiv hf₁A hEF' (Sum.inl b))
      rw [Matrix.submatrix_apply, forestTransitionMatrix_apply, hrow]
      by_cases hab : b.1 = a.1
      · have hab' : a = b := Subtype.ext hab.symm
        have hite : (if (insertEdgeEquiv hf₁A hEF' (Sum.inl b)).1 =
            (insertEdgeEquiv hf₀A hEF (Sum.inl a)).1 then (1 : ℤ) else 0) = 1 := by
          split_ifs with h
          · rfl
          · exact absurd hab h
        rw [hite]
        simp [hab', Matrix.one_apply]
      · have hab' : a ≠ b := fun h ↦ hab (congrArg Subtype.val h.symm)
        have hite : (if (insertEdgeEquiv hf₁A hEF' (Sum.inl b)).1 =
            (insertEdgeEquiv hf₀A hEF (Sum.inl a)).1 then (1 : ℤ) else 0) = 0 := by
          split_ifs with h
          · exact absurd h hab
          · rfl
        rw [hite]
        simp [hab', Matrix.one_apply]
    · have hrow := forestTransitionMatrixInt_of_mem_inter C hF hF' hEF'
        (insertEdgeEquiv hf₀A hEF (Sum.inl a)) a.2 (insertEdgeEquiv hf₁A hEF' (Sum.inr ()))
      have hne : f₁ ≠ a.1 := fun hEq ↦ hf₁A (hEq ▸ a.2)
      have hite : (if (insertEdgeEquiv hf₁A hEF' (Sum.inr ())).1 =
          (insertEdgeEquiv hf₀A hEF (Sum.inl a)).1 then (1 : ℤ) else 0) = 0 := by
        split_ifs with h
        · exact absurd h hne
        · rfl
      rw [Matrix.submatrix_apply, forestTransitionMatrix_apply, hrow, hite]
      simp
    · have hne : (insertEdgeEquiv hf₁A hEF' (Sum.inl b)).1 ≠ f₁ := fun hEq ↦ hf₁A (hEq ▸ b.2)
      have hrow := forestTransitionMatrixInt_exchange_pivot_row C hF hF' hf₀A hEF hEF'
        (insertEdgeEquiv hf₁A hEF' (Sum.inl b)) hne
      rw [Matrix.submatrix_apply, forestTransitionMatrix_apply, insertEdgeEquiv_inr, hrow]
      simp
    · have hpiv := fundPathMatrix_exchange_pivot_symm C hF hF' hf₀A hEF hEF'
      rw [Matrix.submatrix_apply, forestTransitionMatrix_apply, insertEdgeEquiv_inr,
        insertEdgeEquiv_inr, forestTransitionMatrixInt_apply, hpiv]
      simp
  have hleft : (1 - N) * D * S_block = 1 := by
    calc (1 - N) * D * S_block
      _ = (1 - N) * D * (D * (1 + N)) := by rw [hfac]
      _ = (1 - N) * (D * D) * (1 + N) := by simp [Matrix.mul_assoc]
      _ = (1 - N) * (1 + N) := by rw [hDD, Matrix.mul_one]
      _ = 1 - N * N := by noncomm_ring
      _ = 1 := by rw [hNN, sub_zero]
  have hright : S_block * ((1 - N) * D) = 1 := by
    calc S_block * ((1 - N) * D)
      _ = (D * (1 + N)) * ((1 - N) * D) := by rw [hfac]
      _ = D * ((1 + N) * (1 - N)) * D := by simp [Matrix.mul_assoc]
      _ = D * (1 - N * N) * D := by noncomm_ring
      _ = D * D := by rw [hNN, sub_zero, Matrix.mul_one]
      _ = 1 := hDD
  exact ⟨hfac, hDD, hNN, hleft, hright, Matrix.inv_eq_left_inv hleft⟩

/-- Two graphs `F₁` and `F₂` differ by a single edge exchange if `E(F₁) = insert f₀ A` and
`E(F₂) = insert f₁ A` for some `f₀ ≠ f₁` with `f₀ ∉ A` and `f₁ ∉ A`. -/
@[expose] def IsSingleEdgeExchange (F₁ F₂ : Graph α β) : Prop :=
  ∃ (f₀ f₁ : β) (A : Set β), f₀ ≠ f₁ ∧ f₀ ∉ A ∧ f₁ ∉ A ∧ E(F₁) = insert f₀ A ∧ E(F₂) = insert f₁ A

theorem isSingleEdgeExchange_def (F₁ F₂ : Graph α β) :
    IsSingleEdgeExchange F₁ F₂ ↔
      ∃ (f₀ f₁ : β) (A : Set β),
        f₀ ≠ f₁ ∧ f₀ ∉ A ∧ f₁ ∉ A ∧ E(F₁) = insert f₀ A ∧ E(F₂) = insert f₁ A := Iff.rfl

/-- Symmetry of single-edge exchange between graphs. -/
theorem IsSingleEdgeExchange.symm {F₁ F₂ : Graph α β} (h : IsSingleEdgeExchange F₁ F₂) :
    IsSingleEdgeExchange F₂ F₁ := by
  obtain ⟨f₀, f₁, A, hne, hf₀, hf₁, hE₁, hE₂⟩ := h
  exact ⟨f₁, f₀, A, hne.symm, hf₁, hf₀, hE₂, hE₁⟩

private theorem restrict_edgeSet_eq_of_isSpanningSubgraph {G F : Graph α β} (hF : F ≤s G) :
    G.restrict E(F) = F := by
  refine Graph.ext (by rw [G.vertexSet_restrict, hF.vertexSet_eq]) fun e x y ↦ ?_
  rw [G.restrict_isLink]
  refine ⟨fun ⟨heF, heG⟩ ↦ ?_, fun heF ↦ ⟨heF.edge_mem, heF.mono hF.le⟩⟩
  obtain ⟨x', y', he'⟩ := F.exists_isLink_of_mem_edgeSet heF
  rcases (he'.mono hF.le).eq_and_eq_or_eq_and_eq heG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [he', he'.symm]

private theorem exists_base_exchange_chain {M : Matroid β} :
    ∀ (n : ℕ) {B₁ B₂ : Set β},
      M.IsBase B₁ → M.IsBase B₂ → B₁.Finite → (B₁ \ B₂).ncard = n →
      ∃ L : List (Set β),
        L.head? = some B₁ ∧
        L.getLast? = some B₂ ∧
        (∀ B ∈ L, M.IsBase B) ∧
        List.IsChain
          (fun X Y ↦ ∃ f₀ f₁ A, f₀ ≠ f₁ ∧ f₀ ∉ A ∧ f₁ ∉ A ∧ X = insert f₀ A ∧ Y = insert f₁ A) L
  | 0, B₁, B₂, hB₁, hB₂, hB₁fin, hcard => by
    have hdiff0 : B₁ \ B₂ = ∅ := (Set.ncard_eq_zero (hB₁fin.sdiff)).mp hcard
    have hsub : B₁ ⊆ B₂ := Set.sdiff_eq_empty.mp hdiff0
    have hEq : B₁ = B₂ := hB₁.eq_of_subset_isBase hB₂ hsub
    refine ⟨[B₁], rfl, ?_, fun B hB ↦ ?_, List.isChain_singleton _⟩
    · simp [hEq]
    · simp only [List.mem_singleton] at hB
      exact hB ▸ hB₁
  | n + 1, B₁, B₂, hB₁, hB₂, hB₁fin, hcard => by
    have hne : (B₁ \ B₂).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨f₀, hf₀⟩ := hne
    obtain ⟨f₁, hf₁, hB₁', -⟩ := hB₁.symmetric_exchange hB₂ hf₀
    let A : Set β := B₁ \ {f₀}
    let B₁' : Set β := insert f₁ A
    have hAfin : A.Finite := hB₁fin.sdiff
    have hB₁'fin : B₁'.Finite := hAfin.insert f₁
    have hdiff_eq : B₁' \ B₂ = (B₁ \ B₂) \ {f₀} := by
      ext x
      simp only [B₁', A, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | ⟨hxB₁, hxf₀⟩, hxB₂⟩
        · exact (hxB₂ hf₁.1).elim
        · exact ⟨⟨hxB₁, hxB₂⟩, hxf₀⟩
      · rintro ⟨⟨hxB₁, hxB₂⟩, hxf₀⟩
        exact ⟨Or.inr ⟨hxB₁, hxf₀⟩, hxB₂⟩
    have hcard' : (B₁' \ B₂).ncard = n := by
      have hstep := Set.ncard_sdiff_singleton_of_mem hf₀
      rw [hdiff_eq]
      omega
    obtain ⟨L', hhead', hlast', hbase', hchain'⟩ :=
      exists_base_exchange_chain n hB₁' hB₂ hB₁'fin hcard'
    cases L' with
    | nil => simp at hhead'
    | cons B_next tail =>
      simp only [List.head?_cons, Option.some.injEq] at hhead'
      subst hhead'
      have hf₀₁ : f₀ ≠ f₁ := fun hEq ↦ hf₁.2 (hEq ▸ hf₀.1)
      have hf₀A : f₀ ∉ A := fun h ↦ h.2 rfl
      have hf₁A : f₁ ∉ A := fun h ↦ hf₁.2 h.1
      have hB₁_ins : B₁ = insert f₀ A := (Set.insert_sdiff_singleton.trans
        (Set.insert_eq_of_mem hf₀.1)).symm
      refine ⟨B₁ :: B₁' :: tail, rfl, hlast', fun B hB ↦ ?_,
        List.isChain_cons_cons.mpr ⟨⟨f₀, f₁, A, hf₀₁, hf₀A, hf₁A, hB₁_ins, rfl⟩, hchain'⟩⟩
      rcases List.mem_cons.mp hB with rfl | hB
      · exact hB₁
      · exact hbase' B hB

/-- Any two spanning forests `F` and `F'` of `C.capSubgraph` (with finite vertex set) are
connected by a finite sequence of spanning forests in which each consecutive pair differs by a
single edge exchange. -/
theorem exists_single_edge_exchange_chain (C : Circuit α β) [Finite V(C.graph)]
    {F F' : Graph α β} (hF : F.IsSpanningForest C.capSubgraph)
    (hF' : F'.IsSpanningForest C.capSubgraph) :
    ∃ L : List (Graph α β),
      L.head? = some F ∧
      L.getLast? = some F' ∧
      (∀ H ∈ L, H.IsSpanningForest C.capSubgraph) ∧
      List.IsChain IsSingleEdgeExchange L := by
  have _ : Finite V(C.capSubgraph) := C.instFiniteVertexSetCapSubgraph
  have hB₁ : C.capSubgraph.cycleMatroid.IsBase E(F) :=
    Graph.cycleMatroid_isBase_iff.mpr
      ⟨hF.le.edgeSet_mono,
        (restrict_edgeSet_eq_of_isSpanningSubgraph hF.isSpanningSubgraph).symm ▸ hF⟩
  have hB₂ : C.capSubgraph.cycleMatroid.IsBase E(F') :=
    Graph.cycleMatroid_isBase_iff.mpr
      ⟨hF'.le.edgeSet_mono,
        (restrict_edgeSet_eq_of_isSpanningSubgraph hF'.isSpanningSubgraph).symm ▸ hF'⟩
  obtain ⟨L_B, hhead, hlast, hbase, hchain⟩ :=
    exists_base_exchange_chain (E(F) \ E(F')).ncard hB₁ hB₂ hF.finite_edgeSet rfl
  let L : List (Graph α β) := L_B.map (fun B ↦ C.capSubgraph.restrict B)
  have hL_head : L.head? = some F := by
    cases L_B with
    | nil => simp at hhead
    | cons B₀ tail =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp [L, restrict_edgeSet_eq_of_isSpanningSubgraph hF.isSpanningSubgraph]
  have hL_last : L.getLast? = some F' := by
    rw [List.getLast?_map, hlast, Option.map_some,
      restrict_edgeSet_eq_of_isSpanningSubgraph hF'.isSpanningSubgraph]
  have hL_sf : ∀ H ∈ L, H.IsSpanningForest C.capSubgraph := by
    intro H hH
    obtain ⟨B, hBL, rfl⟩ := List.mem_map.mp hH
    exact (Graph.cycleMatroid_isBase_iff.mp (hbase B hBL)).2
  have hL_chain : List.IsChain IsSingleEdgeExchange L := by
    have hmap : ∀ (L₀ : List (Set β)),
        (∀ B ∈ L₀, B ⊆ E(C.capSubgraph)) →
        List.IsChain
          (fun X Y ↦ ∃ f₀ f₁ A, f₀ ≠ f₁ ∧ f₀ ∉ A ∧ f₁ ∉ A ∧ X = insert f₀ A ∧ Y = insert f₁ A) L₀ →
        List.IsChain IsSingleEdgeExchange (L₀.map (fun B ↦ C.capSubgraph.restrict B)) := by
      intro L₀
      induction L₀ with
      | nil => intro _ _; simp
      | cons X tail ih =>
        cases tail with
        | nil => intro _ _; simp
        | cons Y tail' =>
          intro hsub hc
          simp only [List.map_cons]
          rw [List.isChain_cons_cons] at hc ⊢
          refine ⟨?_, ih (fun B hB ↦ hsub B (List.mem_cons_of_mem X hB)) hc.2⟩
          obtain ⟨f₀, f₁, A, hne, hf₀, hf₁, hX, hY⟩ := hc.1
          have hEX : E(C.capSubgraph.restrict X) = X := by
            rw [C.capSubgraph.edgeSet_restrict,
              Set.inter_eq_right.mpr (hsub X (List.mem_cons_self))]
          have hEY : E(C.capSubgraph.restrict Y) = Y := by
            rw [C.capSubgraph.edgeSet_restrict,
              Set.inter_eq_right.mpr (hsub Y (List.mem_cons_of_mem X (List.mem_cons_self)))]
          exact ⟨f₀, f₁, A, hne, hf₀, hf₁, hEX.trans hX, hEY.trans hY⟩
    exact hmap L_B (fun B hB ↦ by simpa using (hbase B hB).subset_ground) hchain
  exact ⟨L, hL_head, hL_last, hL_sf, hL_chain⟩

end SingleEdgeExchange

/-! ### 4. Concrete Single-Edge Exchange Witness on a 3-Node Triangle Circuit -/

section TriangleWitness

/-- Tail incidence map for the 3-node capacitive triangle circuit (`0 → 1`, `1 → 2`, `0 → 2`). -/
@[expose] def triangleTail : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 0

/-- Head incidence map for the 3-node capacitive triangle circuit (`0 → 1`, `1 → 2`, `0 → 2`). -/
@[expose] def triangleHead : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 2

/-- Three-node, three-branch triangle multigraph. -/
@[expose] def triangleGraph : Graph (Fin 3) (Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = triangleTail e ∧ y = triangleHead e) ∨
    (x = triangleHead e ∧ y = triangleTail e)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)
    (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨triangleTail e, triangleHead e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- `Fintype` instance on vertices of `triangleGraph`. -/
instance instFintypeVertexTriangleGraph : Fintype V(triangleGraph) :=
  Fintype.ofEquiv (Fin 3) ⟨fun x ↦ ⟨x, trivial⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Fintype` instance on edges of `triangleGraph`. -/
instance instFintypeEdgeTriangleGraph : Fintype E(triangleGraph) :=
  Fintype.ofEquiv (Fin 3) ⟨fun x ↦ ⟨x, trivial⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Reference orientation for `triangleGraph`. -/
@[expose] def triangleOrientation : triangleGraph.Orientation where
  tail e := ⟨triangleTail e, trivial⟩
  head e := ⟨triangleHead e, trivial⟩
  isLink _ := Or.inl ⟨rfl, rfl⟩

/-- Connectedness of `triangleGraph`. -/
theorem triangleGraph_connected : triangleGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, Set.mem_univ 0⟩, fun x y _ _ ↦ ?_⟩
  have hlink : ∀ e : Fin 3, triangleGraph.Reachable (triangleTail e) (triangleHead e) :=
    fun e ↦ Graph.IsLink.reachable (G := triangleGraph) (Or.inl ⟨rfl, rfl⟩)
  have h0 : ∀ z : Fin 3, triangleGraph.Reachable 0 z := fun z ↦ match z with
    | ⟨0, _⟩ => Graph.Reachable.refl (Set.mem_univ 0)
    | ⟨1, _⟩ => hlink 0
    | ⟨2, _⟩ => hlink 2
  exact (h0 x).symm.trans (h0 y)

/-- Purely capacitive 3-node triangle circuit. -/
@[expose] def triangleCircuit : Circuit (Fin 3) (Fin 3) where
  graph := triangleGraph
  orientation := triangleOrientation
  capEdges := Set.univ
  capEdges_subset _ _ := trivial
  connected := triangleGraph_connected

/-- `Fintype` instance on vertices of `triangleCircuit.graph`. -/
instance instFintypeVertexTriangleCircuit : Fintype V(triangleCircuit.graph) :=
  inferInstanceAs (Fintype V(triangleGraph))

/-- `Fintype` instance on edges of `triangleCircuit.graph`. -/
instance instFintypeEdgeTriangleCircuit : Fintype E(triangleCircuit.graph) :=
  inferInstanceAs (Fintype E(triangleGraph))

/-- First spanning tree `F₀₁` of `triangleCircuit.capSubgraph` with edge set `{0, 1}`. -/
@[expose] def triangleTree01 : Graph (Fin 3) (Fin 3) :=
  triangleCircuit.capSubgraph.restrict ({0, 1} : Set (Fin 3))

/-- Second spanning tree `F₁₂` of `triangleCircuit.capSubgraph` with edge set `{1, 2}`. -/
@[expose] def triangleTree12 : Graph (Fin 3) (Fin 3) :=
  triangleCircuit.capSubgraph.restrict ({1, 2} : Set (Fin 3))

theorem triangleTree01_edgeSet : E(triangleTree01) = ({0, 1} : Set (Fin 3)) := by
  ext e
  simp [triangleTree01, Circuit.capSubgraph_def, triangleCircuit, triangleGraph]

theorem triangleTree12_edgeSet : E(triangleTree12) = ({1, 2} : Set (Fin 3)) := by
  ext e
  simp [triangleTree12, Circuit.capSubgraph_def, triangleCircuit, triangleGraph]

/-- `triangleTree01` is a spanning forest of `triangleCircuit.capSubgraph`. -/
theorem triangleTree01_isSpanningForest :
    triangleTree01.IsSpanningForest triangleCircuit.capSubgraph := by
  have hV : V(triangleTree01) = Set.univ := by
    simp [triangleTree01, Circuit.capSubgraph_def, triangleCircuit, triangleGraph]
  have hfinV : Finite V(triangleTree01) := by rw [hV]; infer_instance
  have hfinE : Finite E(triangleTree01) := by rw [triangleTree01_edgeSet]; infer_instance
  have hconn : triangleTree01.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, by simp [hV]⟩, fun x y _ _ ↦ ?_⟩
    have hr01 : triangleTree01.Reachable 0 1 := Graph.IsLink.reachable (e := 0) (by
      simp [triangleTree01, Circuit.capSubgraph_def, triangleCircuit, triangleGraph,
        triangleTail, triangleHead])
    have hr12 : triangleTree01.Reachable 1 2 := Graph.IsLink.reachable (e := 1) (by
      simp [triangleTree01, Circuit.capSubgraph_def, triangleCircuit, triangleGraph,
        triangleTail, triangleHead])
    have h0 : ∀ z : Fin 3, triangleTree01.Reachable 0 z := fun z ↦ match z with
      | ⟨0, _⟩ => Graph.Reachable.refl (by simp [hV])
      | ⟨1, _⟩ => hr01
      | ⟨2, _⟩ => hr01.trans hr12
    exact (h0 x).symm.trans (h0 y)
  have hcard : V(triangleTree01).ncard = E(triangleTree01).ncard + 1 := by
    rw [hV, triangleTree01_edgeSet, Set.ncard_univ, Nat.card_fin,
      Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
  have htree : triangleTree01.IsTree :=
    (Graph.isTree_iff_connected_and_ncard_vertexSet_eq).mpr ⟨hconn, hcard⟩
  exact Graph.IsSpanningTree.isSpanningForest
    ((Graph.isSpanningTree_def _ _).mpr
      ⟨triangleCircuit.capSubgraph.restrict_isSpanningSubgraph _, htree⟩)

/-- `triangleTree12` is a spanning forest of `triangleCircuit.capSubgraph`. -/
theorem triangleTree12_isSpanningForest :
    triangleTree12.IsSpanningForest triangleCircuit.capSubgraph := by
  have hV : V(triangleTree12) = Set.univ := by
    simp [triangleTree12, Circuit.capSubgraph_def, triangleCircuit, triangleGraph]
  have hfinV : Finite V(triangleTree12) := by rw [hV]; infer_instance
  have hfinE : Finite E(triangleTree12) := by rw [triangleTree12_edgeSet]; infer_instance
  have hconn : triangleTree12.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨2, by simp [hV]⟩, fun x y _ _ ↦ ?_⟩
    have hr12 : triangleTree12.Reachable 1 2 := Graph.IsLink.reachable (e := 1) (by
      simp [triangleTree12, Circuit.capSubgraph_def, triangleCircuit, triangleGraph,
        triangleTail, triangleHead])
    have hr02 : triangleTree12.Reachable 0 2 := Graph.IsLink.reachable (e := 2) (by
      simp [triangleTree12, Circuit.capSubgraph_def, triangleCircuit, triangleGraph,
        triangleTail, triangleHead])
    have h2 : ∀ z : Fin 3, triangleTree12.Reachable 2 z := fun z ↦ match z with
      | ⟨0, _⟩ => hr02.symm
      | ⟨1, _⟩ => hr12.symm
      | ⟨2, _⟩ => Graph.Reachable.refl (by simp [hV])
    exact (h2 x).symm.trans (h2 y)
  have hcard : V(triangleTree12).ncard = E(triangleTree12).ncard + 1 := by
    rw [hV, triangleTree12_edgeSet, Set.ncard_univ, Nat.card_fin,
      Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)]
  have htree : triangleTree12.IsTree :=
    (Graph.isTree_iff_connected_and_ncard_vertexSet_eq).mpr ⟨hconn, hcard⟩
  exact Graph.IsSpanningTree.isSpanningForest
    ((Graph.isSpanningTree_def _ _).mpr
      ⟨triangleCircuit.capSubgraph.restrict_isSpanningSubgraph _, htree⟩)

private theorem walkChain_cast {α β : Type*} {G : Graph α β} [DecidableEq β] (o : G.Orientation)
    {u v u' v' : α} (hu : u = u') (hv : v = v') (p : G.Walk u v) :
    walkChain o (hu ▸ hv ▸ p) = walkChain o p := by
  subst hu; subst hv; rfl

private theorem isPath_cast {α β : Type*} {G : Graph α β} {u v u' v' : α}
    (hu : u = u') (hv : v = v') {p : G.Walk u v} (hp : p.IsPath) :
    (hu ▸ hv ▸ p).IsPath := by
  subst hu; subst hv; exact hp

private theorem capOrientation_tail_val {α β : Type*} (C : Circuit α β) (e : E(C.capSubgraph)) :
    (C.capOrientation.tail e).1 =
      (C.orientation.tail ⟨e.1, C.graph.restrict_le.edgeSet_mono e.2⟩).1 := by
  let e' : E(C.graph.restrict C.capEdges) := ⟨e.1, C.capSubgraph_def ▸ e.2⟩
  change ((C.orientation.restrict C.graph.restrict_le).tail e' : α) = _
  rw [Graph.Orientation.coe_restrict_tail]

private theorem capOrientation_head_val {α β : Type*} (C : Circuit α β) (e : E(C.capSubgraph)) :
    (C.capOrientation.head e).1 =
      (C.orientation.head ⟨e.1, C.graph.restrict_le.edgeSet_mono e.2⟩).1 := by
  let e' : E(C.graph.restrict C.capEdges) := ⟨e.1, C.capSubgraph_def ▸ e.2⟩
  change ((C.orientation.restrict C.graph.restrict_le).head e' : α) = _
  rw [Graph.Orientation.coe_restrict_head]

private theorem capOrientation_restrict_tail_val {α β : Type*} (C : Circuit α β) {F : Graph α β}
    (hF : F ≤ C.capSubgraph) (e : E(F)) :
    ((C.capOrientation.restrict hF).tail e).1 =
      (C.orientation.tail
        ⟨e.1, C.graph.restrict_le.edgeSet_mono (hF.edgeSet_mono e.2)⟩).1 := by
  rw [Graph.Orientation.coe_restrict_tail]
  exact capOrientation_tail_val C (Set.inclusion hF.edgeSet_mono e)

private theorem capOrientation_restrict_head_val {α β : Type*} (C : Circuit α β) {F : Graph α β}
    (hF : F ≤ C.capSubgraph) (e : E(F)) :
    ((C.capOrientation.restrict hF).head e).1 =
      (C.orientation.head
        ⟨e.1, C.graph.restrict_le.edgeSet_mono (hF.edgeSet_mono e.2)⟩).1 := by
  rw [Graph.Orientation.coe_restrict_head]
  exact capOrientation_head_val C (Set.inclusion hF.edgeSet_mono e)

/-- Concrete single-edge exchange witness on `triangleCircuit` (`F₀₁ = {0, 1}` to `F₁₂ = {1, 2}`
with `A = {1}`), verifying `K_{2, 0}(F₀₁) = 1`, `K_{2, 1}(F₀₁) = 1`, the `-K` pivot-row entry
`Σ_ℤ(F₀₁, F₁₂)_{0, 1} = -1`, and the block factorization `S_block = D * (1 + N)` with `D = 1`
and `N_{(), 1} = -1`. -/
theorem triangleSingleEdgeWitness :
    let hF01 := triangleTree01_isSpanningForest
    let hF12 := triangleTree12_isSpanningForest
    let A : Set (Fin 3) := {1}
    have hf₀A : (0 : Fin 3) ∉ A := by simp [A]
    have hf₁A : (2 : Fin 3) ∉ A := by simp [A]
    have hEF01 : E(triangleTree01) = insert 0 A := triangleTree01_edgeSet
    have hEF12 : E(triangleTree12) = insert 2 A := by
      rw [triangleTree12_edgeSet]; ext x; simp [A]; tauto
    let e2 : E(triangleCircuit.capSubgraph) :=
      ⟨2, by simp [Circuit.capSubgraph_def, triangleCircuit, triangleGraph]⟩
    let e0_01 : E(triangleTree01) := ⟨0, by rw [triangleTree01_edgeSet]; simp⟩
    let e1_01 : E(triangleTree01) := ⟨1, by rw [triangleTree01_edgeSet]; simp⟩
    let e1_12 : E(triangleTree12) := ⟨1, by rw [triangleTree12_edgeSet]; simp⟩
    let eF := insertEdgeEquiv hf₀A hEF01
    let eF' := insertEdgeEquiv hf₁A hEF12
    let S_block := (forestTransitionMatrix triangleCircuit hF01 hF12).submatrix eF eF'
    IsSingleEdgeExchange triangleTree01 triangleTree12 ∧
      fundPathMatrix triangleCircuit hF01 e2 e0_01 = 1 ∧
      fundPathMatrix triangleCircuit hF01 e2 e1_01 = 1 ∧
      forestTransitionMatrixInt triangleCircuit hF01 hF12 e0_01 e1_12 = -1 ∧
      S_block (Sum.inr ()) (Sum.inl ⟨1, by simp [A]⟩) = -1 := by
  intro hF01 hF12 A hf₀A hf₁A hEF01 hEF12 e2 e0_01 e1_01 e1_12 eF eF' S_block
  have hlink0 : triangleTree01.IsLink 0 0 1 := by
    simp [triangleTree01, Circuit.capSubgraph_def, triangleCircuit, triangleGraph,
      triangleTail, triangleHead]
  have hlink1 : triangleTree01.IsLink 1 1 2 := by
    simp [triangleTree01, Circuit.capSubgraph_def, triangleCircuit, triangleGraph,
      triangleTail, triangleHead]
  let p : triangleTree01.Walk 0 2 := Graph.Walk.cons 0 hlink0 (Graph.Walk.cons 1 hlink1 .nil)
  have hp : p.IsPath := by
    rw [Graph.Walk.isPath_def]
    simp [p]
  have htail : (0 : Fin 3) = (triangleCircuit.capOrientation.tail e2).1 := by
    rw [capOrientation_tail_val]
    rfl
  have hhead : (2 : Fin 3) = (triangleCircuit.capOrientation.head e2).1 := by
    rw [capOrientation_head_val]
    rfl
  let p' : triangleTree01.Walk (triangleCircuit.capOrientation.tail e2).1
      (triangleCircuit.capOrientation.head e2).1 := htail ▸ hhead ▸ p
  have hp' : p'.IsPath := isPath_cast htail hhead hp
  have hfund : fundPath triangleCircuit hF01 e2 = p' :=
    fundPath_eq_of_isPath triangleCircuit hF01 e2 hp'
  have hwalk_eq : walkChain (triangleCircuit.capOrientation.restrict hF01.le) p' =
      walkChain (triangleCircuit.capOrientation.restrict hF01.le) p :=
    walkChain_cast _ htail hhead p
  have hK20 : fundPathMatrix triangleCircuit hF01 e2 e0_01 = 1 := by
    rw [fundPathMatrix_def]
    dsimp only
    rw [hfund, hwalk_eq]
    simp only [p, walkChain_cons, walkChain_nil, capOrientation_restrict_tail_val,
      capOrientation_restrict_head_val]
    simp [e0_01, triangleCircuit, triangleOrientation, triangleTail, triangleHead]
  have hK21 : fundPathMatrix triangleCircuit hF01 e2 e1_01 = 1 := by
    rw [fundPathMatrix_def]
    dsimp only
    rw [hfund, hwalk_eq]
    simp only [p, walkChain_cons, walkChain_nil, capOrientation_restrict_tail_val,
      capOrientation_restrict_head_val]
    simp [e1_01, triangleCircuit, triangleOrientation, triangleTail, triangleHead]
  have hrow := forestTransitionMatrixInt_exchange_pivot_row triangleCircuit hF01 hF12
    hf₀A hEF01 hEF12 e1_12 (by decide : e1_12.1 ≠ (2 : Fin 3))
  have hS01 : forestTransitionMatrixInt triangleCircuit hF01 hF12 e0_01 e1_12 = -1 := by
    have he0_eq : (⟨0, hEF01 ▸ Set.mem_insert 0 A⟩ : E(triangleTree01)) = e0_01 := rfl
    have he2_eq : (⟨2, hF12.le.edgeSet_mono (hEF12 ▸ Set.mem_insert 2 A)⟩ :
        E(triangleCircuit.capSubgraph)) = e2 := rfl
    have he1_eq : (⟨e1_12.1, hEF01 ▸ Set.mem_insert_of_mem 0
        ((Set.mem_insert_iff.mp (hEF12 ▸ e1_12.2)).resolve_left
          (by decide : e1_12.1 ≠ (2 : Fin 3)))⟩ : E(triangleTree01)) = e1_01 := rfl
    rw [he0_eq, he2_eq, he1_eq] at hrow
    rw [hrow, hK20, hK21]
    norm_num
  have hblock_val : S_block (Sum.inr ()) (Sum.inl ⟨1, by simp [A]⟩) = -1 := by
    dsimp only [S_block, eF, eF']
    rw [Matrix.submatrix_apply, forestTransitionMatrix_apply,
      insertEdgeEquiv_inr, insertEdgeEquiv_inl]
    have he0_eq : (⟨0, hEF01 ▸ Set.mem_insert 0 A⟩ : E(triangleTree01)) = e0_01 := rfl
    have he1'_eq : (⟨1, hEF12 ▸ Set.mem_insert_of_mem 2 (by simp [A])⟩ :
        E(triangleTree12)) = e1_12 := rfl
    rw [he0_eq, he1'_eq, hS01]
    norm_num
  exact ⟨⟨0, 2, A, by decide, hf₀A, hf₁A, hEF01, hEF12⟩, hK20, hK21, hS01, hblock_val⟩

end TriangleWitness

end Papers.arxiv_2304_08531
