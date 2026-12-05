module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Santa Cruz Baur, Vladimir Itskov,
   "On the spectrum of the Hodge Laplacian on sequences", arXiv:2310.10969,
   https://arxiv.org/abs/2310.10969. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2310_10969.SimplicialComplex

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix Representations and Simplicial Independent Vertices Characterization

Matrix representations of `L_n^up` and `L_n^down`, identification with the weighted graph
combinatorial Laplacian on 1-dimensional simplicial complexes, the main characterization of
simplicial independent vertices models via scalar-multiple Hodge Laplacians (`prop:IndSimpLap`),
its corollary for moment-map and distribution weights (`cor:simplicial`), and counterexamples to
compiled-source discrepancies in `prop:IndSimpLap`.

## Main declarations

- `Papers.arxiv_2310_10969.toMatrix_upLaplacian`,
  `Papers.arxiv_2310_10969.toMatrix_downLaplacian`,
  `Papers.arxiv_2310_10969.graphCombinatorialLaplacian_eq`: matrix and graph Laplacian formulas.
- `Papers.arxiv_2310_10969.isSimplicialIndModel_iff_hodgeLaplacian_smul_id`,
  `Papers.arxiv_2310_10969.hodgeLaplacian_eq_sum_vertex_weights_smul_id`,
  `Papers.arxiv_2310_10969.hodgeLaplacian_smul_id_eq_sum_vertex_weights`,
  `Papers.arxiv_2310_10969.cor_simplicial_momentMap`,
  `Papers.arxiv_2310_10969.cor_simplicial_dist`: main characterization and corollary.
- `Papers.arxiv_2310_10969.erratum_propIndSimpLap_unit_counterexample`,
  `Papers.arxiv_2310_10969.erratum_propIndSimpLap_high_deg_counterexample`: errata.

## Source correspondence

- `main.tex` (`arXiv:2310.10969`):
  - Section 5.1 (L2453–2462): `toMatrix_upLaplacian`, `toMatrix_downLaplacian`,
    `graphCombinatorialLaplacian_eq`.
  - Sections 3 & 5.2:
    `isSimplicialIndModel_iff_hodgeLaplacian_smul_id`,
    `hodgeLaplacian_eq_sum_vertex_weights_smul_id`,
    `hodgeLaplacian_smul_id_eq_sum_vertex_weights`, `cor_simplicial_momentMap`,
    `cor_simplicial_dist`.

## Formalization Notes

See `README.md#formalization-notes` for details on the `(0, ∞)^m` vertex-weight repair and the
`-1 ≤ n ≤ |V| - 1` scalar-uniqueness bound in `prop:IndSimpLap`.
-/

open scoped Matrix

universe u

namespace Papers.arxiv_2310_10969

public section

/-! ### 4. Matrix formulas and weighted graph combinatorial Laplacian (`main.tex:2453-2462`) -/

section MatrixAndGraphLaplacian

/-- The matrix `D_n` of `δ_{n, n+1}` in the indicator basis `{e_σ}`. -/
noncomputable def coboundaryMatrix (X : AbstractCellComplex.{u}) (w : PositiveCellWeight X)
    (n : ℤ) [DecidableEq (X.CellAt n)] : Matrix (X.CellAt (n + 1)) (X.CellAt n) ℝ :=
  LinearMap.toMatrix (WeightedCochain.cochainBasis X w n)
    (WeightedCochain.cochainBasis X w (n + 1)) (coboundaryOp X w n (n + 1)).toLinearMap

/-- The diagonal inner-product weight matrix `W_n = diag(w(ξ))` on `C^n(X)`. -/
noncomputable def weightDiagMatrix (X : AbstractCellComplex.{u}) (w : PositiveCellWeight X)
    (n : ℤ) [DecidableEq (X.CellAt n)] : Matrix (X.CellAt n) (X.CellAt n) ℝ :=
  Matrix.diagonal (fun ξ : X.CellAt n ↦ w.weight ξ.val)

private lemma cochainBasis_repr_apply (X : AbstractCellComplex.{u}) (w : PositiveCellWeight X)
    (n : ℤ) (f : WeightedCochain X w n) (ξ : X.CellAt n) :
    (WeightedCochain.cochainBasis X w n).repr f ξ = f ξ := by
  have h := congrArg (fun g ↦ (WeightedCochain.cochainBasis X w n).repr g ξ)
    (WeightedCochain.eq_sum_smul_basisVec f)
  rw [map_sum, Finsupp.finsetSum_apply] at h
  rw [h, Finset.sum_eq_single ξ
    (fun σ _ hσ ↦ by
      rw [map_smul, ← WeightedCochain.cochainBasis_apply, Module.Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_eq_of_ne hσ.symm, smul_eq_mul, mul_zero])
    (fun hmem ↦ absurd (Finset.mem_univ ξ) hmem),
    map_smul, ← WeightedCochain.cochainBasis_apply, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

private lemma coboundaryOp_basisVec_eval (X : AbstractCellComplex.{u}) (w : PositiveCellWeight X)
    (n m : ℤ) (a : X.CellAt m) (b : X.CellAt n) :
    coboundaryOp X w n m (WeightedCochain.basisVec (w := w) b) a = (X.kappa a.val b.val : ℝ) := by
  rw [coboundaryOp_apply, Finset.sum_eq_single b
    (fun _ _ hc ↦ by simp [WeightedCochain.basisVec_apply_of_ne hc.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Entries of `coboundaryMatrix`: `(D_n)_{σ, τ} = κ(σ, τ)`. -/
theorem coboundaryMatrix_apply (X : AbstractCellComplex.{u}) (w : PositiveCellWeight X) (n : ℤ)
    [DecidableEq (X.CellAt n)] (σ : X.CellAt (n + 1)) (τ : X.CellAt n) :
    coboundaryMatrix X w n σ τ = (X.kappa σ.val τ.val : ℝ) := by
  rw [coboundaryMatrix, LinearMap.toMatrix_apply, cochainBasis_repr_apply,
    WeightedCochain.cochainBasis_apply]
  exact coboundaryOp_basisVec_eval X w n (n + 1) σ τ

private lemma inv_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ (1 : ℝ) from
      funext fun i ↦ mul_inv_cancel₀ (hd i), Matrix.diagonal_one])

private lemma inv_weightDiagMatrix (X : AbstractCellComplex.{u}) (w : PositiveCellWeight X)
    (n : ℤ) [DecidableEq (X.CellAt n)] :
    (weightDiagMatrix X w n)⁻¹ = Matrix.diagonal (fun ξ : X.CellAt n ↦ (w.weight ξ.val)⁻¹) :=
  inv_diagonal_eq _ fun ξ ↦ ne_of_gt (w.pos ξ.val)

/-- Matrix representation of the up-Laplacian (`main.tex:2455`):
`[L_n^up] = W_n⁻¹ D_nᵀ W_{n+1} D_n`. -/
theorem toMatrix_upLaplacian (X : AbstractCellComplex.{u}) (w : PositiveCellWeight X) (n : ℤ)
    [DecidableEq (X.CellAt n)] [DecidableEq (X.CellAt (n + 1))] :
    LinearMap.toMatrix (WeightedCochain.cochainBasis X w n) (WeightedCochain.cochainBasis X w n)
        (upLaplacian X w n).toLinearMap =
      (weightDiagMatrix X w n)⁻¹ * (coboundaryMatrix X w n)ᵀ *
        weightDiagMatrix X w (n + 1) * coboundaryMatrix X w n := by
  ext η τ
  rw [LinearMap.toMatrix_apply, cochainBasis_repr_apply, WeightedCochain.cochainBasis_apply]
  change upLaplacian X w n (WeightedCochain.basisVec (w := w) τ) η = _
  rw [upLaplacian_def, ContinuousLinearMap.comp_apply, coboundaryOp_adjoint_apply,
    inv_weightDiagMatrix, weightDiagMatrix, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [coboundaryOp_basisVec_eval, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    coboundaryMatrix_apply, coboundaryMatrix_apply, div_eq_mul_inv]; ring

/-- Matrix representation of the down-Laplacian (`main.tex:2456`):
`[L_n^down] = D_{n-1} W_{n-1}⁻¹ D_{n-1}ᵀ W_n`. -/
theorem toMatrix_downLaplacian (X : AbstractCellComplex.{u}) (w : PositiveCellWeight X) (n : ℤ)
    [DecidableEq (X.CellAt n)] [DecidableEq (X.CellAt (n - 1))] :
    LinearMap.toMatrix (WeightedCochain.cochainBasis X w n) (WeightedCochain.cochainBasis X w n)
        (downLaplacian X w n).toLinearMap =
      LinearMap.toMatrix (WeightedCochain.cochainBasis X w (n - 1))
          (WeightedCochain.cochainBasis X w n) (coboundaryOp X w (n - 1) n).toLinearMap *
        (weightDiagMatrix X w (n - 1))⁻¹ *
        (LinearMap.toMatrix (WeightedCochain.cochainBasis X w (n - 1))
          (WeightedCochain.cochainBasis X w n) (coboundaryOp X w (n - 1) n).toLinearMap)ᵀ *
        weightDiagMatrix X w n := by
  ext ξ σ
  rw [LinearMap.toMatrix_apply, cochainBasis_repr_apply, WeightedCochain.cochainBasis_apply]
  change downLaplacian X w n (WeightedCochain.basisVec (w := w) σ) ξ = _
  rw [downLaplacian_def, ContinuousLinearMap.comp_apply, coboundaryOp_apply,
    inv_weightDiagMatrix, weightDiagMatrix, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [coboundaryOp_adjoint_apply, Finset.sum_eq_single σ
      (fun _ _ hc ↦ by simp [WeightedCochain.basisVec_apply_of_ne hc.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    WeightedCochain.basisVec_apply_self, mul_one, Matrix.mul_diagonal, Matrix.transpose_apply,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, cochainBasis_repr_apply,
    cochainBasis_repr_apply, WeightedCochain.cochainBasis_apply,
    show (coboundaryOp X w (n - 1) n).toLinearMap (WeightedCochain.basisVec (w := w) τ) ξ =
      (X.kappa ξ.val τ.val : ℝ) from coboundaryOp_basisVec_eval X w (n - 1) n ξ τ,
    show (coboundaryOp X w (n - 1) n).toLinearMap (WeightedCochain.basisVec (w := w) τ) σ =
      (X.kappa σ.val τ.val : ℝ) from coboundaryOp_basisVec_eval X w (n - 1) n σ τ,
    div_eq_mul_inv]; ring

/-- The 1-dimensional simplicial complex of vertices and edges of a simple graph `G`. -/
def graphSimplicialComplex {V : Type u} [DecidableEq V] (G : SimpleGraph V) :
    PreAbstractSimplicialComplex V where
  faces := {s : Finset V | (∃ v : V, s = {v}) ∨ (∃ u v : V, G.Adj u v ∧ s = {u, v})}
  isRelLowerSet_faces := by
    rintro s (⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩)
    · exact ⟨Finset.singleton_nonempty v, fun t hts ht ↦
        Or.inl ⟨v, (Finset.subset_singleton_iff.mp hts).resolve_left ht.ne_empty⟩⟩
    · refine ⟨Finset.insert_nonempty u {v}, fun t hts ⟨w, hw⟩ ↦ ?_⟩
      by_cases hu : u ∈ t <;> by_cases hv : v ∈ t
      · exact Or.inr ⟨u, v, huv, Finset.Subset.antisymm hts fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu
          · rw [Finset.mem_singleton.mp hx']; exact hv⟩
      · exact Or.inl ⟨u, Finset.Subset.antisymm (fun x hx ↦ Finset.mem_singleton.mpr
          ((Finset.mem_insert.mp (hts hx)).resolve_right fun h ↦
            hv (Finset.mem_singleton.mp h ▸ hx)))
          (Finset.singleton_subset_iff.mpr hu)⟩
      · exact Or.inl ⟨v, Finset.Subset.antisymm (fun x hx ↦
          (Finset.mem_insert.mp (hts hx)).resolve_left fun h ↦ hu (h ▸ hx))
          (Finset.singleton_subset_iff.mpr hv)⟩
      · exfalso
        rcases Finset.mem_insert.mp (hts hw) with rfl | hw'
        · exact hu hw
        · exact hv (Finset.mem_singleton.mp hw' ▸ hw)

/-- Weighted adjacency matrix `W_{ij} = wE(s(i, j))` if `G.Adj i j` and `0` otherwise. -/
noncomputable def graphWeightedAdj {V : Type u} (G : SimpleGraph V) (wE : Sym2 V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ by classical exact if G.Adj i j then wE s(i, j) else 0

/-- Weighted degree matrix `D_{ii} = ∑_{j ≠ i} W_{ij}`. -/
noncomputable def graphWeightedDeg {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (wE : Sym2 V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ ∑ j : V, graphWeightedAdj G wE i j

private noncomputable def graphCellFinset {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {n : ℤ}
    (c : (augmentedSimplicialCellComplex (graphSimplicialComplex G)).CellAt n) : Finset V :=
  (augmentedSimplicialCellEquiv (graphSimplicialComplex G) c.val).1

private lemma graphCellFinset_injective {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {n : ℤ} :
    Function.Injective (graphCellFinset (G := G) (n := n)) := fun _ _ h ↦
  AbstractCellComplex.CellAt.ext
    ((augmentedSimplicialCellEquiv (graphSimplicialComplex G)).injective (Subtype.ext h))

private lemma graphCellFinset_card_of_dim0 {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (c : (augmentedSimplicialCellComplex (graphSimplicialComplex G)).CellAt 0) :
    (graphCellFinset c).card = 1 := by
  have h := c.dim_eq; rw [augmentedSimplicialCellComplex_dim] at h
  change ((graphCellFinset c).card : ℤ) - 1 = 0 at h; omega

/-- Equivalence between vertices `V` and `0`-cells of
`augmentedSimplicialCellComplex (graphSimplicialComplex G)`. -/
noncomputable def graphVertexEquivCell0 {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) :
    V ≃ (augmentedSimplicialCellComplex (graphSimplicialComplex G)).CellAt 0 where
  toFun v := ⟨(augmentedSimplicialCellEquiv (graphSimplicialComplex G)).symm
      ⟨{v}, Or.inr (Or.inl ⟨v, rfl⟩)⟩, by
    rw [augmentedSimplicialCellComplex_dim, Equiv.apply_symm_apply]; simp⟩
  invFun c := (Finset.card_pos.mp (by rw [graphCellFinset_card_of_dim0 c]; omega)).choose
  left_inv v := by
    simpa [graphCellFinset] using
      Exists.choose_spec (Finset.card_pos.mp (show 0 < ({v} : Finset V).card by simp))
  right_inv c := by
    rcases Finset.card_eq_one.mp (graphCellFinset_card_of_dim0 c) with ⟨v, hv⟩
    have hm := Exists.choose_spec
      (Finset.card_pos.mp (by rw [graphCellFinset_card_of_dim0 c]; omega))
    have hveq :
        (Finset.card_pos.mp (by rw [graphCellFinset_card_of_dim0 c]; omega)).choose = v := by
      simpa [hv] using hm
    exact graphCellFinset_injective (by
      have hl : graphCellFinset
          (⟨(augmentedSimplicialCellEquiv (graphSimplicialComplex G)).symm
            ⟨{(Finset.card_pos.mp (by rw [graphCellFinset_card_of_dim0 c]; omega)).choose},
              Or.inr (Or.inl ⟨_, rfl⟩)⟩,
            by rw [augmentedSimplicialCellComplex_dim, Equiv.apply_symm_apply]; simp⟩ :
            (augmentedSimplicialCellComplex (graphSimplicialComplex G)).CellAt 0) =
          {(Finset.card_pos.mp (by rw [graphCellFinset_card_of_dim0 c]; omega)).choose} := by
        simp [graphCellFinset]
      exact hl.trans (by rw [hveq, hv]))

private lemma pair_eq_cases {V : Type u} [DecidableEq V] {a b u v : V}
    (hab : a ≠ b) (heq : ({a, b} : Finset V) = {u, v}) : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have ha : a ∈ ({u, v} : Finset V) := heq ▸ by simp
  have hb : b ∈ ({u, v} : Finset V) := heq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hab

private lemma pair_erase_right {V : Type u} [DecidableEq V] {u v : V} (huv : u ≠ v) :
    ({u, v} : Finset V).erase v = {u} := by
  ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hxv, hx⟩ ↦ hx.resolve_right hxv, fun h ↦ by subst h; exact ⟨huv, Or.inl rfl⟩⟩

private lemma graph_kappa_pair {V : Type u} [LinearOrder V] {u v : V} (huv : u ≠ v) :
    simpKappa ({u, v} : Finset V) {u} * simpKappa ({u, v} : Finset V) {v} = -1 := by
  have heL : ({u, v} : Finset V).erase u = {v} := by
    rw [Finset.pair_comm]; exact pair_erase_right huv.symm
  have hk1 := simpKappa_erase (ξ := ({u, v} : Finset V)) (u := v) (by simp)
  have hk2 := simpKappa_erase (ξ := ({u, v} : Finset V)) (u := u) (by simp)
  rw [pair_erase_right huv] at hk1; rw [heL] at hk2; rw [hk1, hk2]
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · have h1 : ({u, v} : Finset V).filter (· < v) = {u} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxv⟩ ↦ hx.resolve_right (ne_of_lt hxv),
        fun h ↦ by subst h; exact ⟨Or.inl rfl, hlt⟩⟩
    have h2 : ({u, v} : Finset V).filter (· < u) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and, not_lt]
      rintro (rfl | rfl)
      · exact le_rfl
      · exact le_of_lt hlt
    rw [h1, h2]; norm_num
  · have h1 : ({u, v} : Finset V).filter (· < v) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and, not_lt]
      rintro (rfl | rfl)
      · exact le_of_lt hgt
      · exact le_rfl
    have h2 : ({u, v} : Finset V).filter (· < u) = {v} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxu⟩ ↦ hx.resolve_left (ne_of_lt hxu),
        fun h ↦ by subst h; exact ⟨Or.inr rfl, hgt⟩⟩
    rw [h1, h2]; norm_num

/-- Positive cell weight on `augmentedSimplicialCellComplex (graphSimplicialComplex G)` assigning
vertex weights `wV`, edge weights `wE`, and weight `1` on `∅`. -/
noncomputable def graphCellWeight {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (wV : V → ℝ) (hwV : ∀ v, 0 < wV v)
    (wE : Sym2 V → ℝ) (hwE : ∀ u v, G.Adj u v → 0 < wE s(u, v)) :
    PositiveCellWeight (augmentedSimplicialCellComplex (graphSimplicialComplex G)) where
  weight ξ := by
    classical
    let s := (augmentedSimplicialCellEquiv (graphSimplicialComplex G) ξ).1
    exact if h1 : s.card = 1 then
      wV (Finset.card_pos.mp (by rw [h1]; exact Nat.zero_lt_one)).choose
    else if h2 : ∃ u v, G.Adj u v ∧ s = {u, v} then
      wE s(h2.choose, h2.choose_spec.choose)
    else 1
  pos ξ := by
    classical dsimp only; split_ifs with h1 h2
    · exact hwV _
    · exact hwE _ _ h2.choose_spec.choose_spec.1
    · exact zero_lt_one

private lemma graphCellFinset_graphVertexEquivCell0 {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (v : V) :
    graphCellFinset (graphVertexEquivCell0 G v) = {v} := by
  simp [graphCellFinset, graphVertexEquivCell0]

private noncomputable def mkGraphEdgeCell {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    (augmentedSimplicialCellComplex (graphSimplicialComplex G)).CellAt (0 + 1) :=
  ⟨(augmentedSimplicialCellEquiv (graphSimplicialComplex G)).symm
    ⟨{u, v}, Or.inr (Or.inr ⟨u, v, huv, rfl⟩)⟩, by
    rw [augmentedSimplicialCellComplex_dim, Equiv.apply_symm_apply]
    simp [Finset.card_pair huv.ne]⟩

private lemma graphCellFinset_mkGraphEdgeCell {V : Type u} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    graphCellFinset (mkGraphEdgeCell huv) = {u, v} := by
  simp [graphCellFinset, mkGraphEdgeCell]

private lemma graphCell_eq_pair {V : Type u} [DecidableEq V] {s : Finset V} {i j : V}
    (hij : i ≠ j) (hi : ({i} : Finset V) ⊆ s) (hj : ({j} : Finset V) ⊆ s) (hc : s.card = 2) :
    s = {i, j} := by
  have hsub : ({i, j} : Finset V) ⊆ s := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hi (Finset.mem_singleton_self _)
    · rw [Finset.mem_singleton.mp hx']; exact hj (Finset.mem_singleton_self _)
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc, Finset.card_pair hij])).symm

private lemma graphCell_adj_of_pair {V : Type u} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {σ : (augmentedSimplicialCellComplex (graphSimplicialComplex G)).CellAt (0 + 1)}
    {i j : V} (hij : i ≠ j) (hσ : graphCellFinset σ = {i, j}) : G.Adj i j := by
  have hc : (graphCellFinset σ).card = 2 := by rw [hσ, Finset.card_pair hij]
  rcases (augmentedSimplicialCellEquiv (graphSimplicialComplex G) σ.val).2 with
      h0 | (⟨v, hv⟩ | ⟨a, b, hab, hpair⟩)
  · change graphCellFinset σ = ∅ at h0; rw [h0] at hc; simp at hc
  · change graphCellFinset σ = {v} at hv; rw [hv] at hc; simp at hc
  · rcases pair_eq_cases hab.ne (hpair.symm.trans hσ) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm

/-- Weighted graph combinatorial Laplacian identity (`main.tex:2459-2461`): on the 1-dimensional
simplicial complex of a weighted simple graph `G`, `D_0ᵀ W_1 D_0 = D - W` and
`[L_0^up] = A⁻¹ (D - W)`. -/
theorem graphCombinatorialLaplacian_eq {V : Type u} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (wV : V → ℝ) (hwV : ∀ v, 0 < wV v)
    (wE : Sym2 V → ℝ) (hwE : ∀ u v, G.Adj u v → 0 < wE s(u, v))
    [DecidableEq ((augmentedSimplicialCellComplex (graphSimplicialComplex G)).CellAt 0)]
    [DecidableEq ((augmentedSimplicialCellComplex (graphSimplicialComplex G)).CellAt (0 + 1))] :
    let X := augmentedSimplicialCellComplex (graphSimplicialComplex G)
    let w := graphCellWeight G wV hwV wE hwE
    let e := graphVertexEquivCell0 G
    let D0 := coboundaryMatrix X w 0
    let W1 := weightDiagMatrix X w (0 + 1)
    let A : Matrix V V ℝ := Matrix.diagonal wV
    Matrix.reindex e.symm e.symm (D0ᵀ * W1 * D0) =
      graphWeightedDeg G wE - graphWeightedAdj G wE ∧
    Matrix.reindex e.symm e.symm
      (LinearMap.toMatrix (WeightedCochain.cochainBasis X w 0)
        (WeightedCochain.cochainBasis X w 0) (upLaplacian X w 0).toLinearMap) =
      A⁻¹ * (graphWeightedDeg G wE - graphWeightedAdj G wE) := by
  classical
  intro X w e D0 W1 A
  have hw_vert : ∀ v : V, w.weight (e v).val = wV v := fun v ↦ by
    simp only [w, graphCellWeight, e, graphVertexEquivCell0, Equiv.coe_fn_mk,
      Equiv.apply_symm_apply]
    split_ifs with h1 _
    · rw [Finset.mem_singleton.mp (Exists.choose_spec
        (Finset.card_pos.mp (show 0 < ({v} : Finset V).card by simp)))]
    · exact absurd (Finset.card_singleton v) h1
    · exact absurd (Finset.card_singleton v) h1
  have hw_edge : ∀ (σ : X.CellAt (0 + 1)) (u v : V), G.Adj u v → graphCellFinset σ = {u, v} →
      w.weight σ.val = wE s(u, v) := fun σ u v huv hσ ↦ by
    have hc : (graphCellFinset σ).card = 2 := by rw [hσ, Finset.card_pair huv.ne]
    simp only [w, graphCellWeight]; split_ifs with h1 h2
    · change (graphCellFinset σ).card = 1 at h1; omega
    · have hpair := pair_eq_cases h2.choose_spec.choose_spec.1.ne
        (h2.choose_spec.choose_spec.2.symm.trans hσ)
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact congrArg wE (congrArg₂ (fun x y ↦ s(x, y)) ha hb)
      · exact (congrArg wE (congrArg₂ (fun x y ↦ s(x, y)) ha hb)).trans (congrArg wE Sym2.eq_swap)
    · exact absurd ⟨u, v, huv, hσ⟩ h2
  have hDW : Matrix.reindex e.symm e.symm (D0ᵀ * W1 * D0) =
      graphWeightedDeg G wE - graphWeightedAdj G wE := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.sub_apply, graphWeightedDeg, Matrix.diagonal_apply, graphWeightedAdj, Matrix.of_apply]
    rw [Matrix.mul_apply]
    have hterm : ∀ σ : X.CellAt (0 + 1),
        (D0ᵀ * W1) (e i) σ * D0 σ (e j) =
          (simpKappa (graphCellFinset σ) {i} : ℝ) * w.weight σ.val *
            (simpKappa (graphCellFinset σ) {j} : ℝ) := fun σ ↦ by
      simp only [D0, W1, weightDiagMatrix, Matrix.mul_diagonal, Matrix.transpose_apply,
        coboundaryMatrix_apply, X, augmentedSimplicialCellComplex_kappa]
      change (simpKappa (graphCellFinset σ) (graphCellFinset (e i)) : ℝ) * w.weight σ.val *
        (simpKappa (graphCellFinset σ) (graphCellFinset (e j)) : ℝ) = _
      rw [graphCellFinset_graphVertexEquivCell0, graphCellFinset_graphVertexEquivCell0]
    simp_rw [hterm]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero]; symm
      refine Finset.sum_bij_ne_zero
        (fun k _ hnz ↦ mkGraphEdgeCell (by_contra fun h ↦ hnz (by simp [h]) : G.Adj i k))
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun k₁ _ hnz₁ k₂ _ _ heq ↦ by
          have hadj₁ : G.Adj i k₁ := by_contra fun h ↦ hnz₁ (by simp [h])
          have h1 : ({i, k₁} : Finset V) = {i, k₂} := by
            have := congrArg graphCellFinset heq
            rwa [graphCellFinset_mkGraphEdgeCell, graphCellFinset_mkGraphEdgeCell] at this
          exact Finset.mem_singleton.mp ((Finset.mem_insert.mp
            (h1 ▸ by simp : k₁ ∈ ({i, k₂} : Finset V))).resolve_left hadj₁.ne.symm))
        (fun σ _ hnz ↦ by
          have h1 := simpKappa_ne_zero_of_cast (right_ne_zero_of_mul hnz)
          rcases Finset.card_eq_one.mp (show (graphCellFinset σ \ {i}).card = 1 by
            rw [Finset.card_sdiff_of_subset h1.1]; omega) with ⟨k, hk⟩
          have hki : k ≠ i := fun h ↦
            (Finset.mem_sdiff.mp (hk.symm ▸ Finset.mem_singleton_self k)).2 (by simp [h])
          have hσ_ik : graphCellFinset σ = {i, k} := by
            rw [← Finset.union_sdiff_of_subset h1.1, hk, Finset.singleton_union, Finset.pair_comm]
          have hadj := graphCell_adj_of_pair hki.symm hσ_ik
          exact ⟨k, Finset.mem_univ _, by simp [hadj, ne_of_gt (hwE i k hadj)],
            graphCellFinset_injective (by rw [graphCellFinset_mkGraphEdgeCell, hσ_ik])⟩)
        (fun k _ hnz ↦ by
          have hadj : G.Adj i k := by_contra fun h ↦ hnz (by simp [h])
          have hsq : (simpKappa ({i, k} : Finset V) {i} : ℝ) *
              (simpKappa ({i, k} : Finset V) {i} : ℝ) = 1 :=
            pair_erase_right hadj.ne ▸ simpKappa_sq_of_erase (by simp : k ∈ ({i, k} : Finset V))
          have hwσ : w.weight (mkGraphEdgeCell hadj).val = wE s(i, k) :=
            hw_edge (mkGraphEdgeCell hadj) i k hadj (graphCellFinset_mkGraphEdgeCell hadj)
          simp only [hadj, ↓reduceIte, graphCellFinset_mkGraphEdgeCell, hwσ]
          linear_combination -wE s(i, k) * hsq)
    · simp only [hij, ↓reduceIte, zero_sub]
      by_cases hadj : G.Adj i j
      · simp only [hadj, ↓reduceIte]
        rw [Finset.sum_eq_single (mkGraphEdgeCell hadj)
          (fun τ _ hτne ↦ by_contra fun hnz ↦ by
            have h1 := simpKappa_ne_zero_of_cast (left_ne_zero_of_mul (left_ne_zero_of_mul hnz))
            have h2 := simpKappa_ne_zero_of_cast (right_ne_zero_of_mul hnz)
            exact hτne (graphCellFinset_injective (by
              rw [graphCellFinset_mkGraphEdgeCell]
              exact graphCell_eq_pair hij h1.1 h2.1 (by simpa using h1.2))))
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        have hkp : (simpKappa ({i, j} : Finset V) {i} : ℝ) *
            (simpKappa ({i, j} : Finset V) {j} : ℝ) = -1 := by
          exact_mod_cast graph_kappa_pair hij
        rw [graphCellFinset_mkGraphEdgeCell,
          hw_edge (mkGraphEdgeCell hadj) i j hadj (graphCellFinset_mkGraphEdgeCell hadj)]
        linear_combination wE s(i, j) * hkp
      · simp only [hadj, ↓reduceIte, neg_zero]
        refine Finset.sum_eq_zero fun τ _ ↦ by_contra fun hnz ↦ ?_
        have h1 := simpKappa_ne_zero_of_cast (left_ne_zero_of_mul (left_ne_zero_of_mul hnz))
        have h2 := simpKappa_ne_zero_of_cast (right_ne_zero_of_mul hnz)
        exact hadj (graphCell_adj_of_pair hij
          (graphCell_eq_pair hij h1.1 h2.1 (by simpa using h1.2)))
  refine ⟨hDW, ?_⟩
  rw [toMatrix_upLaplacian X w 0, show Matrix.reindex e.symm e.symm
      ((weightDiagMatrix X w 0)⁻¹ * D0ᵀ * W1 * D0) =
      Matrix.reindex e.symm e.symm (weightDiagMatrix X w 0)⁻¹ *
        Matrix.reindex e.symm e.symm (D0ᵀ * W1 * D0) by
    rw [Matrix.mul_assoc, Matrix.mul_assoc]; ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.mul_apply]
    exact (Fintype.sum_equiv e (fun k ↦ (weightDiagMatrix X w 0)⁻¹ (e i) (e k) *
        (D0ᵀ * W1 * D0) (e k) (e j))
      (fun c ↦ (weightDiagMatrix X w 0)⁻¹ (e i) c * (D0ᵀ * (W1 * D0)) c (e j))
      fun k ↦ by rw [Matrix.mul_assoc]).symm, hDW]
  congr 1; rw [inv_weightDiagMatrix, inv_diagonal_eq _ fun v ↦ ne_of_gt (hwV v)]
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp [hw_vert i]
  · simp [hij]

end MatrixAndGraphLaplacian

/-! ### 5. Characterization of independent vertices models (`prop:IndSimpLap`, `cor:simplicial`) -/

section MainSimplicialTheorems

variable {V : Type u} [Fintype V] [LinearOrder V]

/-- Theorem `prop:IndSimpLap` (reverse direction & eigenvalue value): if `(2^V, w)` is a
positive-weight simplicial independent vertices model, then `L_n = (∑ i, w {i}) • id`. -/
theorem hodgeLaplacian_eq_sum_vertex_weights_smul_id
    (w : PositiveCellWeight (fullSimplexCellComplex V))
    (hind : IsSimplicialIndModel (fullWeightVal w)) (n : ℤ) :
    hodgeLaplacian (fullSimplexCellComplex V) w n =
      (∑ i : V, fullWeightVal w {i}) • ContinuousLinearMap.id ℝ _ := by
  rw [isSimplicialIndModel_def] at hind
  rcases hind with ⟨v, _, hw⟩
  have hw_sing : ∀ i : V, fullWeightVal w {i} = v i := fun i ↦ by rw [hw {i}, Finset.prod_singleton]
  have hrat : ∀ (s : Finset V) (u : V), u ∈ s →
      fullWeightVal w s / fullWeightVal w (s.erase u) = v u := fun s u hu ↦ by
    rw [hw s, ← Finset.mul_prod_erase s v hu, ← hw (s.erase u),
      mul_div_cancel_right₀ _ (ne_of_gt (fullWeightVal_pos w _))]
  ext f ξ
  rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, WeightedCochain.smul_apply]
  conv_lhs => rw [WeightedCochain.eq_sum_smul_basisVec f]
  rw [map_sum, WeightedCochain.sum_apply]
  have hbasis : ∀ τ : (fullSimplexCellComplex V).CellAt n,
      hodgeLaplacian (fullSimplexCellComplex V) w n (WeightedCochain.basisVec (w := w) τ) =
        (∑ i : V, v i) • WeightedCochain.basisVec (w := w) τ := fun τ ↦ by
    rw [hodgeLaplacian_fullSimplex_basisVec w n τ]
    have hdiag : ∑ i ∈ Finset.univ \ fullCellFinset τ,
          fullWeightVal w (insert i (fullCellFinset τ)) / fullWeightVal w (fullCellFinset τ) +
        ∑ u ∈ fullCellFinset τ,
          fullWeightVal w (fullCellFinset τ) / fullWeightVal w ((fullCellFinset τ).erase u) =
        ∑ i : V, v i := by
      have h1 : ∑ i ∈ Finset.univ \ fullCellFinset τ,
            fullWeightVal w (insert i (fullCellFinset τ)) / fullWeightVal w (fullCellFinset τ) =
          ∑ i ∈ Finset.univ \ fullCellFinset τ, v i := Finset.sum_congr rfl fun i hi ↦ by
        rw [hw (insert i (fullCellFinset τ)), Finset.prod_insert (Finset.mem_sdiff.mp hi).2,
          ← hw (fullCellFinset τ), mul_div_cancel_right₀ _ (ne_of_gt (fullWeightVal_pos w _))]
      have h2 : ∑ u ∈ fullCellFinset τ,
            fullWeightVal w (fullCellFinset τ) / fullWeightVal w ((fullCellFinset τ).erase u) =
          ∑ u ∈ fullCellFinset τ, v u := Finset.sum_congr rfl fun u hu ↦ hrat _ u hu
      rw [h1, h2, add_comm, ← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl]
    rw [hdiag, Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun u _ ↦ by
        rw [hrat _ u.1 u.2, hrat _ u.1 (Finset.mem_insert_of_mem u.2), sub_self, mul_zero,
          zero_smul], add_zero]
  simp_rw [map_smul, hbasis, WeightedCochain.smul_apply]
  rw [Finset.sum_eq_single ξ
    (fun _ _ hτ ↦ by simp [WeightedCochain.basisVec_apply_of_ne hτ])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [hw_sing, mul_comm]

/-- Theorem `prop:IndSimpLap` (repaired `main.tex:547-561, 2468-2544`): for a positive cell weight
`w` on `2^V` with `w(∅) = 1`, `w` is a positive-weight simplicial independent vertices model iff
every Hodge Laplacian `L_n` (`n ≥ -1`) is a scalar multiple of the identity. -/
theorem isSimplicialIndModel_iff_hodgeLaplacian_smul_id
    (w : PositiveCellWeight (fullSimplexCellComplex V)) (hw0 : fullWeightVal w ∅ = 1) :
    IsSimplicialIndModel (fullWeightVal w) ↔
      ∀ n : ℤ, -1 ≤ n → ∃ α : ℝ,
        hodgeLaplacian (fullSimplexCellComplex V) w n = α • ContinuousLinearMap.id ℝ _ := by
  constructor
  · exact fun hind n _ ↦
      ⟨∑ i : V, fullWeightVal w {i}, hodgeLaplacian_eq_sum_vertex_weights_smul_id w hind n⟩
  · intro hscalar
    have hratio : ∀ (ξ : Finset V) (i u : V), i ∉ ξ → u ∈ ξ →
        fullWeightVal w (insert i ξ) / fullWeightVal w ((insert i ξ).erase u) =
          fullWeightVal w ξ / fullWeightVal w (ξ.erase u) := fun ξ i u hi hu ↦ by
      let n : ℤ := (ξ.card : ℤ) - 1
      rcases hscalar n (by omega) with ⟨α, hα⟩
      let ξc : (fullSimplexCellComplex V).CellAt n := mkFullSimplexCell ξ rfl
      have hξc : fullCellFinset ξc = ξ := fullCellFinset_mkFullSimplexCell ξ rfl
      have hi' : i ∉ fullCellFinset ξc := hξc.symm ▸ hi
      have hu' : u ∈ fullCellFinset ξc := hξc.symm ▸ hu
      have hi_sd : i ∈ Finset.univ \ fullCellFinset ξc :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi'⟩
      let τc := mkFullSimplexCell (insert i ((fullCellFinset ξc).erase u))
        (dim_insert_erase hi' hu')
      have hne : τc ≠ ξc := insert_erase_ne_self hi' hu'
      have heval : hodgeLaplacian (fullSimplexCellComplex V) w n
          (WeightedCochain.basisVec (w := w) ξc) τc = 0 := by
        rw [hα, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
          WeightedCochain.smul_apply, WeightedCochain.basisVec_apply_of_ne hne.symm, mul_zero]
      rw [hodgeLaplacian_fullSimplex_basisVec w n ξc, WeightedCochain.add_apply,
        WeightedCochain.smul_apply, WeightedCochain.basisVec_apply_of_ne hne.symm, mul_zero,
        zero_add, swap_sum_eval w n ξc (fun a _ b _ ↦
          ((-1 : ℝ) ^ ((fullCellFinset ξc).filter (· < b)).card) *
            (simpKappa (insert a ((fullCellFinset ξc).erase b))
              ((fullCellFinset ξc).erase b) : ℝ) *
            (fullWeightVal w (fullCellFinset ξc) / fullWeightVal w ((fullCellFinset ξc).erase b) -
              fullWeightVal w (insert a (fullCellFinset ξc)) /
                fullWeightVal w ((insert a (fullCellFinset ξc)).erase b))) hi_sd hu', hξc] at heval
      have hs2 : (simpKappa (insert i (ξ.erase u)) (ξ.erase u) : ℝ) ≠ 0 := by
        rw [simpKappa_insert fun h ↦ hi (Finset.mem_of_mem_erase h)]
        push_cast; exact pow_ne_zero _ (by norm_num)
      have hsub0 : fullWeightVal w ξ / fullWeightVal w (ξ.erase u) -
          fullWeightVal w (insert i ξ) / fullWeightVal w ((insert i ξ).erase u) = 0 :=
        (mul_eq_zero.mp heval).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) hs2)
      linarith
    rw [isSimplicialIndModel_def]
    refine ⟨fun i ↦ fullWeightVal w {i}, fun i ↦ fullWeightVal_pos w {i}, fun ξ ↦ ?_⟩
    suffices hcard_ind : ∀ k : ℕ, ∀ s : Finset V, s.card = k →
        fullWeightVal w s = ∏ i ∈ s, fullWeightVal w {i} from hcard_ind ξ.card ξ rfl
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s hs
      rcases k with _ | _ | k2
      · rw [Finset.card_eq_zero.mp hs, hw0, Finset.prod_empty]
      · rcases Finset.card_eq_one.mp hs with ⟨a, rfl⟩; rw [Finset.prod_singleton]
      · rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨a, ha⟩
        rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega) with ⟨b, hb⟩
        have hb_s : b ∈ s := Finset.mem_of_mem_erase hb
        have hr := hratio (s.erase a) a b (Finset.notMem_erase a s) hb
        rw [Finset.insert_erase ha] at hr
        have hw1 := ih (k2 + 1) (by omega) (s.erase b)
          (by rw [Finset.card_erase_of_mem hb_s]; omega)
        have hw2 := ih (k2 + 1) (by omega) (s.erase a) (by rw [Finset.card_erase_of_mem ha]; omega)
        have hw3 := ih k2 (by omega) ((s.erase a).erase b)
          (by rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega)
        have hrb : fullWeightVal w (s.erase a) / fullWeightVal w ((s.erase a).erase b) =
            fullWeightVal w {b} := by
          rw [hw2, ← Finset.mul_prod_erase (s.erase a) (fun i ↦ fullWeightVal w {i}) hb,
            ← hw3, mul_div_cancel_right₀ _ (ne_of_gt (fullWeightVal_pos w _))]
        rw [← mul_div_cancel₀ (fullWeightVal w s) (ne_of_gt (fullWeightVal_pos w (s.erase b))),
          hr, hrb, hw1, mul_comm, Finset.mul_prod_erase s (fun i ↦ fullWeightVal w {i}) hb_s]

/-- Theorem `prop:IndSimpLap` (sharp scalar uniqueness): when `-1 ≤ n ≤ |V| - 1` and `(2^V, w)` is
a positive-weight independent vertices model, `L_n = α • id` forces `α = ∑ i, w {i}`. -/
theorem hodgeLaplacian_smul_id_eq_sum_vertex_weights
    (w : PositiveCellWeight (fullSimplexCellComplex V))
    (hind : IsSimplicialIndModel (fullWeightVal w)) {n : ℤ} {α : ℝ}
    (hn_lo : -1 ≤ n) (hn_hi : n ≤ (Fintype.card V : ℤ) - 1)
    (hα : hodgeLaplacian (fullSimplexCellComplex V) w n = α • ContinuousLinearMap.id ℝ _) :
    α = ∑ i : V, fullWeightVal w {i} := by
  rcases Finset.exists_subset_card_eq (show (n + 1).toNat ≤ (Finset.univ : Finset V).card by
    rw [Finset.card_univ]; omega) with ⟨ξ, _, hξcard⟩
  let ξc : (fullSimplexCellComplex V).CellAt n := mkFullSimplexCell ξ (by rw [hξcard]; omega)
  have h1 := hodgeLaplacian_eq_sum_vertex_weights_smul_id w hind n; rw [hα] at h1
  have heval := congrArg (fun (T : WeightedCochain (fullSimplexCellComplex V) w n →L[ℝ]
      WeightedCochain (fullSimplexCellComplex V) w n) ↦
    T (WeightedCochain.basisVec (w := w) ξc) ξc) h1
  simpa only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    WeightedCochain.smul_apply, WeightedCochain.basisVec_apply_self, mul_one] using heval

/-- Erratum #2b counterexample (`prop:IndSimpLap`): for `V = Fin 2` and `w(ξ) = 2^{|ξ|}`,
`L_n = 4 • id` for all `n ≥ -1`, yet `w` is not a strict `(0, 1)^2` independent vertices model. -/
theorem erratum_propIndSimpLap_unit_counterexample :
    ∃ w : PositiveCellWeight (fullSimplexCellComplex (Fin 2)),
      fullWeightVal w ∅ = 1 ∧
      (∀ n : ℤ, -1 ≤ n →
        hodgeLaplacian (fullSimplexCellComplex (Fin 2)) w n =
          (4 : ℝ) • ContinuousLinearMap.id ℝ _) ∧
      ¬ IsStrictUnitSimplicialIndModel (fullWeightVal w) := by
  let v : Fin 2 → ℝ := fun _ ↦ 2
  have hv : ∀ i : Fin 2, 0 < v i := fun _ ↦ by norm_num [v]
  refine ⟨simplicialProductWeight v hv, by simp [v], fun n _ ↦ ?_, fun hstrict ↦ ?_⟩
  · have hind : IsSimplicialIndModel (fullWeightVal (simplicialProductWeight v hv)) :=
      (isSimplicialIndModel_def _).mpr ⟨v, hv, simplicialProductWeight_val v hv⟩
    rw [hodgeLaplacian_eq_sum_vertex_weights_smul_id _ hind n,
      show ∑ i : Fin 2, fullWeightVal (simplicialProductWeight v hv) {i} = (4 : ℝ) by
        simp [v]; norm_num]
  · rcases (isStrictUnitSimplicialIndModel_def _).mp hstrict with ⟨u, hu, hEq⟩
    have h0 := hEq {0}; simp only [simplicialProductWeight_val, Finset.prod_singleton, v] at h0
    linarith [(hu 0).2]

/-- Erratum #3 counterexample (`prop:IndSimpLap`): for `V = Fin 2` and `w(ξ) = (1/2)^{|ξ|}`, at
degree `n = 2` we have `L_2 = 0 • id` even though `0 ≠ ∑ w_i = 1`. -/
theorem erratum_propIndSimpLap_high_deg_counterexample :
    ∃ w : PositiveCellWeight (fullSimplexCellComplex (Fin 2)),
      fullWeightVal w ∅ = 1 ∧
      IsStrictUnitSimplicialIndModel (fullWeightVal w) ∧
      hodgeLaplacian (fullSimplexCellComplex (Fin 2)) w 2 =
        (0 : ℝ) • ContinuousLinearMap.id ℝ _ ∧
      (0 : ℝ) ≠ ∑ i : Fin 2, fullWeightVal w {i} := by
  let v : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hv : ∀ i : Fin 2, 0 < v i := fun _ ↦ by norm_num [v]
  refine ⟨simplicialProductWeight v hv, by simp [v],
    (isStrictUnitSimplicialIndModel_def _).mpr
      ⟨v, fun _ ↦ by norm_num [v], simplicialProductWeight_val v hv⟩,
    ?_, by simp [v]⟩
  ext _ ξ; exfalso
  have hcard : (fullCellFinset ξ).card ≤ 2 := by simpa using Finset.card_le_univ (fullCellFinset ξ)
  have hdim := ξ.dim_eq; rw [fullSimplexCellComplex_dim, ← fullCellFinset_def] at hdim
  omega

/-- Corollary `cor:simplicial` (i) (`main.tex:565-575`): for `p : V → (0, 1)`, the moment-map
weighted full simplex `(2^V, m_p)` has `L_n = (∑_i p_i) • id` for all `n ≥ -1`. -/
theorem cor_simplicial_momentMap {p : V → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) :
    let w : PositiveCellWeight (fullSimplexCellComplex V) :=
      mkFullSimplexWeight (momentMap (indSimplicialDist p)) fun ξ ↦ by
        rw [momentMap_indSimplicialDist]; exact Finset.prod_pos fun i _ ↦ (hp i).1
    ∀ n : ℤ, -1 ≤ n →
      hodgeLaplacian (fullSimplexCellComplex V) w n =
        (∑ i : V, p i) • ContinuousLinearMap.id ℝ _ := by
  intro w n _
  have hind : IsSimplicialIndModel (fullWeightVal w) :=
    (isSimplicialIndModel_def _).mpr ⟨p, fun i ↦ (hp i).1, fun ξ ↦ by
      rw [fullWeightVal_mkFullSimplexWeight, momentMap_indSimplicialDist]⟩
  rw [hodgeLaplacian_eq_sum_vertex_weights_smul_id w hind n]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fullWeightVal_mkFullSimplexWeight, momentMap_indSimplicialDist, Finset.prod_singleton]

/-- Corollary `cor:simplicial` (ii) (`main.tex:565-583`): for `p : V → (0, 1)`, the
distribution-weighted full simplex `(2^V, p)` has `L_n = (∑_i p_i / (1 - p_i)) • id` for all
`n ≥ -1`. -/
theorem cor_simplicial_dist {p : V → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) :
    let w : PositiveCellWeight (fullSimplexCellComplex V) :=
      mkFullSimplexWeight (indSimplicialDist p) fun ξ ↦ by
        rw [indSimplicialDist_def]
        exact mul_pos (Finset.prod_pos fun i _ ↦ (hp i).1)
          (Finset.prod_pos fun j _ ↦ sub_pos.mpr (hp j).2)
    ∀ n : ℤ, -1 ≤ n →
      hodgeLaplacian (fullSimplexCellComplex V) w n =
        (∑ i : V, p i / (1 - p i)) • ContinuousLinearMap.id ℝ _ := by
  intro w n _
  have hα : 0 < (indSimplicialDist p ∅)⁻¹ := by
    have hpos := fullWeightVal_pos w ∅
    rw [fullWeightVal_mkFullSimplexWeight] at hpos
    exact inv_pos.mpr hpos
  let wNorm := w.scale (indSimplicialDist p ∅)⁻¹ hα
  have hwNorm_eq : ∀ ξ : Finset V, fullWeightVal wNorm ξ = normSimplicialDist p ξ := fun ξ ↦ by
    rw [fullWeightVal_scale, fullWeightVal_mkFullSimplexWeight, normSimplicialDist_def,
      div_eq_inv_mul]
  have hLapNorm : hodgeLaplacian (fullSimplexCellComplex V) wNorm n =
      (∑ i : V, p i / (1 - p i)) • ContinuousLinearMap.id ℝ _ := by
    have hind : IsSimplicialIndModel (fullWeightVal wNorm) :=
      (isSimplicialIndModel_def _).mpr
        ⟨fun i ↦ p i / (1 - p i), fun i ↦ div_pos (hp i).1 (sub_pos.mpr (hp i).2), fun ξ ↦ by
          rw [hwNorm_eq, normSimplicialDist_eq_prod hp]⟩
    rw [hodgeLaplacian_eq_sum_vertex_weights_smul_id wNorm hind n]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hwNorm_eq, normSimplicialDist_eq_prod hp, Finset.prod_singleton]
  ext f ξ
  have h1 := congrArg (fun g ↦ g ξ) (hodgeLaplacian_fullSimplex_scale w hα n f)
  simp only [WeightedCochain.changeWeightEquiv_apply] at h1
  rw [h1, hLapNorm]
  change ((∑ i : V, p i / (1 - p i)) •
      WeightedCochain.changeWeightEquiv (fullSimplexCellComplex V) w wNorm n f) ξ =
    ((∑ i : V, p i / (1 - p i)) • f) ξ
  simp only [WeightedCochain.smul_apply, WeightedCochain.changeWeightEquiv_apply]

end MainSimplicialTheorems

end

end Papers.arxiv_2310_10969
