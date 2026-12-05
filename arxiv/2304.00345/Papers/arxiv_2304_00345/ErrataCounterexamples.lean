module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Chen, Jian Liu, Jie Wu, Guo-Wei Wei,
   "Persistent hyperdigraph homology and persistent hyperdigraph Laplacians", arXiv:2304.00345,
   https://arxiv.org/abs/2304.00345v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00345.FiltrationExamples
public import Papers.arxiv_2304_00345.ShuffleHyperdigraphExample

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Source Discrepancy Counterexamples for arXiv:2304.00345

Genuine-carrier Lean 4 counterexamples witnessing the minor mathematical discrepancies and
typographical slips documented under `## Formalization Notes` in `Papers/arxiv_2304_00345/README.md`
for `DiHyper_script_v16.tex` under standard Lean axioms:

1. Swapped differential indices in the hypergraph and hyperdigraph Hodge decomposition propositions.
2. Missing injectivity and order-preservation requirements for hyperdigraph morphisms, homology
   functoriality, and naturality of `H_*(π)`.
3. Misprinted `(p, q)`-shuffle index bound `σ(p) < ... < σ(p + q)` forcing `σ = 1` for `p ≥ 1`.
4. Missing `|E⃗⁰| ≥ 2`, undirected `1`-hyperedge path, and `V`-valued indicator hypotheses in the
   degree-`0` algebraic connectivity characterization (`λ_0(2) > 0`).
5. Misprinted `(2, 1)` row `![1, 1, 0, 0, 0]` of `d_1` in `example:hyperdigraph2`.
6. Omitted `0`-hyperedges in the first worked hyperdigraph Laplacian example of Section 3.4.
7. Textual `β_1 = 6` vs `1` misprint in the 6-vertex distance filtration and `6 × 0` vs `0 × 1`
   matrix-dimension misprint in `table:shuffle`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_00345

open scoped Hypergraph InnerProductSpace Matrix

local notation "HypCplx" => hypergraphHilbertComplex
local notation "hypLap" => hypergraphLaplacian
local notation "AmbDi" => ambientHyperdigraphHilbertComplex
local notation "DiCplx" => hyperdigraphHilbertComplex
local notation "DiInf" => hyperdigraphRealInfSubmodule
local notation "DiLap" => hyperdigraphLaplacian
local notation "isSymDiLap" => isSymmetric_hyperdigraphLaplacian
local notation "ascEig" => AlgebraicTopology.ascEigenvalue
local notation "leftBMat" => AlgebraicTopology.leftBoundaryMatrix
local notation "eSingle" => EuclideanSpace.single

/-! ### 1. Hodge decomposition subspace index swap -/

section Erratum1

/-- On `hypergraphEx1` in degree `0`, `ker Δ_0 ⊔ Im (d_0)^* < ⊤` (`finrank = 1 < 2`), while
`d_1({0, 1})` is a nonzero element of `Im d_1` outside `ker Δ_0`. -/
theorem erratum1_hypergraphEx1_degree_zero :
    LinearMap.ker (hypLap hypergraphEx1 0).toLinearMap ⊔
        LinearMap.range
          (ContinuousLinearMap.adjoint ((HypCplx hypergraphEx1).outBoundary 0)).toLinearMap <
      ⊤ ∧
    ((HypCplx hypergraphEx1).d 0) (ex1Basis1 0) ∈
      LinearMap.range ((HypCplx hypergraphEx1).d 0).toLinearMap ∧
    ((HypCplx hypergraphEx1).d 0) (ex1Basis1 0) ∉
      LinearMap.ker (hypLap hypergraphEx1 0).toLinearMap := by
  have hout : LinearMap.range (ContinuousLinearMap.adjoint
      ((HypCplx hypergraphEx1).outBoundary 0)).toLinearMap = ⊥ := by
    rw [AlgebraicTopology.FiniteHilbertComplex.outBoundary_zero, map_zero]
    exact LinearMap.range_zero
  have hker_dim : Module.finrank ℝ (LinearMap.ker (hypLap hypergraphEx1 0).toLinearMap) = 1 := by
    rw [finrank_ker_hypergraphLaplacian_eq_betti, hypergraphEx1_spectrum_zero.2.2.1]
  have hlt : LinearMap.ker (hypLap hypergraphEx1 0).toLinearMap ⊔
      LinearMap.range (ContinuousLinearMap.adjoint
        ((HypCplx hypergraphEx1).outBoundary 0)).toLinearMap < ⊤ := by
    rw [hout, sup_bot_eq]
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have hfr := congrArg (fun T : Submodule ℝ _ ↦ Module.finrank ℝ T) htop
    rw [finrank_top, hker_dim, hypergraphEx1_finrank_chain 0] at hfr
    change 1 = 2 at hfr
    omega
  have hmem : ((HypCplx hypergraphEx1).d 0) (ex1Basis1 0) ∈
      LinearMap.range ((HypCplx hypergraphEx1).d 0).toLinearMap := ⟨ex1Basis1 0, rfl⟩
  have hnot : ((HypCplx hypergraphEx1).d 0) (ex1Basis1 0) ∉
      LinearMap.ker (hypLap hypergraphEx1 0).toLinearMap := by
    intro hk
    have horth := isOrtho_range_d_ker_hypergraphLaplacian hypergraphEx1 0 hmem _ hk
    have hzero : ((HypCplx hypergraphEx1).d 0) (ex1Basis1 0) = 0 :=
      inner_self_eq_zero.mp horth
    have h00 := leftBoundaryMatrix_hypergraphEx1_d_zero
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h00
    rw [AlgebraicTopology.leftBoundaryMatrix_apply] at he
    change ⟪(HypCplx hypergraphEx1).d 0 (ex1Basis1 0), ex1Basis0 0⟫_ℝ =
      ex1BoundaryMatrix1 0 0 at he
    rw [hzero, inner_zero_left] at he
    change (0 : ℝ) = -1 at he
    norm_num at he
  exact ⟨hlt, hmem, hnot⟩

/-- On `hypergraphEx1` in degree `1`, `ker Δ_1 ⊔ Im d_2 < ⊤` (`finrank ≤ 1 < 2`, missing
`Im (d_1)^*`). -/
theorem erratum1_hypergraphEx1_degree_one :
    LinearMap.ker (hypLap hypergraphEx1 1).toLinearMap ⊔
        LinearMap.range ((HypCplx hypergraphEx1).d 1).toLinearMap < ⊤ := by
  have hker_dim : Module.finrank ℝ (LinearMap.ker (hypLap hypergraphEx1 1).toLinearMap) = 0 := by
    rw [finrank_ker_hypergraphLaplacian_eq_betti, hypergraphEx1_spectrum_one.2.2.1]
  have hker_bot : LinearMap.ker (hypLap hypergraphEx1 1).toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.mp hker_dim
  rw [hker_bot, bot_sup_eq]
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  have hfr := congrArg (fun T : Submodule ℝ _ ↦ Module.finrank ℝ T) htop
  rw [finrank_top, hypergraphEx1_finrank_chain 1] at hfr
  have hr : Module.finrank ℝ (LinearMap.range ((HypCplx hypergraphEx1).d 1).toLinearMap) ≤
      Module.finrank ℝ ((HypCplx hypergraphEx1).chain 2) := LinearMap.finrank_range_le _
  rw [hypergraphEx1_finrank_chain 2] at hr
  change Module.finrank ℝ _ = 2 at hfr
  change Module.finrank ℝ _ ≤ 1 at hr
  omega

/-- On `hyperdigraphEx1` in degree `0`, `ker Δ_0 ⊔ Im (d_0)^* < ⊤` (`finrank = 1 < 2`), while
`d_1((0, 1))` lies in `Im d_1 \ ker Δ_0`. -/
theorem erratum1_hyperdigraphEx1_degree_zero :
    LinearMap.ker (DiLap hyperdigraphEx1 0).toLinearMap ⊔
        LinearMap.range
          (ContinuousLinearMap.adjoint ((DiCplx hyperdigraphEx1).outBoundary 0)).toLinearMap <
      ⊤ ∧
    ((DiCplx hyperdigraphEx1).d 0) (ex1DigBasis1 0) ∈
      LinearMap.range ((DiCplx hyperdigraphEx1).d 0).toLinearMap ∧
    ((DiCplx hyperdigraphEx1).d 0) (ex1DigBasis1 0) ∉
      LinearMap.ker (DiLap hyperdigraphEx1 0).toLinearMap := by
  have hout : LinearMap.range (ContinuousLinearMap.adjoint
      ((DiCplx hyperdigraphEx1).outBoundary 0)).toLinearMap = ⊥ := by
    rw [AlgebraicTopology.FiniteHilbertComplex.outBoundary_zero, map_zero]
    exact LinearMap.range_zero
  have hker_dim : Module.finrank ℝ (LinearMap.ker (DiLap hyperdigraphEx1 0).toLinearMap) = 1 := by
    rw [finrank_ker_hyperdigraphLaplacian_eq_betti, hyperdigraphEx1_spectrum_zero.2.2.2.1]
  have hlt : LinearMap.ker (DiLap hyperdigraphEx1 0).toLinearMap ⊔
      LinearMap.range (ContinuousLinearMap.adjoint
        ((DiCplx hyperdigraphEx1).outBoundary 0)).toLinearMap < ⊤ := by
    rw [hout, sup_bot_eq]
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have hfr := congrArg (fun T : Submodule ℝ _ ↦ Module.finrank ℝ T) htop
    rw [finrank_top, hker_dim, hyperdigraphEx1_finrank_chain 0] at hfr
    change 1 = 2 at hfr
    omega
  have hmem : ((DiCplx hyperdigraphEx1).d 0) (ex1DigBasis1 0) ∈
      LinearMap.range ((DiCplx hyperdigraphEx1).d 0).toLinearMap := ⟨ex1DigBasis1 0, rfl⟩
  have hnot : ((DiCplx hyperdigraphEx1).d 0) (ex1DigBasis1 0) ∉
      LinearMap.ker (DiLap hyperdigraphEx1 0).toLinearMap := by
    intro hk
    have horth := isOrtho_range_d_ker_hyperdigraphLaplacian hyperdigraphEx1 0 hmem _ hk
    have hzero : ((DiCplx hyperdigraphEx1).d 0) (ex1DigBasis1 0) = 0 :=
      inner_self_eq_zero.mp horth
    have h00 := leftBoundaryMatrix_hyperdigraphEx1_d_zero
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h00
    rw [AlgebraicTopology.leftBoundaryMatrix_apply] at he
    change ⟪(DiCplx hyperdigraphEx1).d 0 (ex1DigBasis1 0), ex1DigBasis0 0⟫_ℝ =
      ex1DigBoundaryMatrix1 0 0 at he
    rw [hzero, inner_zero_left] at he
    change (0 : ℝ) = -1 at he
    norm_num at he
  exact ⟨hlt, hmem, hnot⟩

/-- On `calcEx1` in degree `1`, `ker Δ_1 ⊔ Im d_2 < ⊤` (`finrank ≤ 2 < 6`, missing
`Im (d_1)^*`). -/
theorem erratum1_calcEx1_degree_one :
    LinearMap.ker (DiLap calcEx1 1).toLinearMap ⊔
        LinearMap.range ((DiCplx calcEx1).d 1).toLinearMap < ⊤ := by
  have hker_dim : Module.finrank ℝ (LinearMap.ker (DiLap calcEx1 1).toLinearMap) = 0 := by
    rw [finrank_ker_hyperdigraphLaplacian_eq_betti, calcEx1_spectrum_one.2.2.1]
  have hker_bot : LinearMap.ker (DiLap calcEx1 1).toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.mp hker_dim
  rw [hker_bot, bot_sup_eq]
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  have hfr := congrArg (fun T : Submodule ℝ _ ↦ Module.finrank ℝ T) htop
  rw [finrank_top, calcEx1_finrank_chain 1] at hfr
  have hr : Module.finrank ℝ (LinearMap.range ((DiCplx calcEx1).d 1).toLinearMap) ≤
      Module.finrank ℝ ((DiCplx calcEx1).chain 2) := LinearMap.finrank_range_le _
  rw [calcEx1_finrank_chain 2] at hr
  change Module.finrank ℝ _ = 6 at hfr
  change Module.finrank ℝ _ ≤ 2 at hr
  omega

end Erratum1

/-! ### 2. Hyperdigraph morphisms, functoriality, and `H_*(π)` naturality -/

section Erratum2

private theorem fin2_vertexEmbedding_eq (c : AmbientHyperedge (Fin 2) 1) (i : Fin 2) :
    c.vertexEmbedding i = i := by
  have hlt := Fin.lt_def.mp (c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1))
  have h0 := (c.vertexEmbedding 0).isLt
  have h1 := (c.vertexEmbedding 1).isLt
  match i with
  | 0 => exact Fin.ext (by omega)
  | 1 => exact Fin.ext (by omega)

/-- A non-injective map `Fin 2 → Fin 1` collapses the `2`-element vertex subset `{0, 1}` onto a
singleton of cardinality `1 ≠ 2`, and `DirectedHyperedge (Fin 1) 1` is empty. -/
theorem erratum2_nonInjective_collapse :
    (Finset.image (fun _ : Fin 2 ↦ (0 : Fin 1)) ({0, 1} : Finset (Fin 2))).card = 1 ∧
      IsEmpty (DirectedHyperedge (Fin 1) 1) := by
  refine ⟨by decide, ⟨fun e ↦ ?_⟩⟩
  have hcard := Fintype.card_le_of_injective _ (permCellEquivEmbedding (Fin 1) 1 e).injective
  simp only [Fintype.card_fin] at hcard
  omega

/-- The non-monotone bijection `Equiv.swap 0 1 : Fin 2 ≃ Fin 2` preserves edge sets when holding
the permutation component fixed (`(σ, c) ↦ (σ, f(c))`) on `hyperdigraphOfSeqs {[0], [1], [0, 1]}`,
yet fails to commute with `seqBoundary` (hence cannot induce a functorial chain map on `F_*` or
`Ω_*`). -/
theorem erratum2_nonMono_fixedPerm_breaks_boundary :
    let H : Hyperdigraph (Fin 2) := hyperdigraphOfSeqs {[0], [1], [0, 1]}
    let f : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let mapFixed1 : DirectedHyperedge (Fin 2) 1 → DirectedHyperedge (Fin 2) 1 :=
      fun d ↦ (d.1, d.2.map (topSimplicialMap f)
        (fun _ _ _ _ h ↦ f.injective (by simpa using h)))
    let mapFixed0 : DirectedHyperedge (Fin 2) 0 → DirectedHyperedge (Fin 2) 0 :=
      fun d ↦ (d.1, d.2.map (topSimplicialMap f)
        (fun _ _ _ _ h ↦ f.injective (by simpa using h)))
    let e : DirectedHyperedge (Fin 2) 1 := dirEdge1 0 1 (by decide)
    e ∈ H.edgesInDegree 1 ∧ mapFixed1 e ∈ H.edgesInDegree 1 ∧
      Finsupp.lmapDomain ℤ ℤ mapFixed0 (seqBoundary (Fin 2) ℤ 0 (Finsupp.single e 1)) ≠
        seqBoundary (Fin 2) ℤ 0 (Finsupp.single (mapFixed1 e) 1) := by
  intro H f mapFixed1 mapFixed0 e
  have he_mem : e ∈ H.edgesInDegree 1 := by
    rw [mem_hyperdigraphOfSeqs_edgesInDegree, edgeSeq_dirEdge1]; decide
  have hc : (e.1, e.2) = (1, ⟨⟨{0, 1}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
      (by decide)⟩, by decide⟩) := by
    refine Prod.ext ?_ (AbstractSimplicialComplex.RealizationCell.ext ?_)
    · have h0 : permCellEquivEmbedding (Fin 2) 1 e 0 = 0 := by
        simpa [e] using permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (0 : Fin 2) ≠ 1) 0
      have h1 : permCellEquivEmbedding (Fin 2) 1 e 1 = 1 := by
        simpa [e] using permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (0 : Fin 2) ≠ 1) 1
      refine Equiv.ext fun i ↦ e.2.vertexEmbedding.injective ?_
      rw [← permCellEquivEmbedding_apply, fin2_vertexEmbedding_eq]
      fin_cases i <;> simp [h0, h1]
    · apply Finset.ext; intro v
      rw [← e.2.image_vertexEmbedding, Finset.mem_image]
      refine ⟨fun _ ↦ by fin_cases v <;> decide, fun _ ↦ ?_⟩
      fin_cases v
      · exact ⟨e.1 0, Finset.mem_univ _, by
          simpa [e, permCellEquivEmbedding_apply] using
            permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (0 : Fin 2) ≠ 1) 0⟩
      · exact ⟨e.1 1, Finset.mem_univ _, by
          simpa [e, permCellEquivEmbedding_apply] using
            permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (0 : Fin 2) ≠ 1) 1⟩
  have hmap_e : mapFixed1 e = e := by
    refine Prod.ext rfl (AbstractSimplicialComplex.RealizationCell.ext ?_)
    have h1 := congrArg Subtype.val
      (AbstractSimplicialComplex.RealizationCell.map_face e.2 (topSimplicialMap ⇑f)
        (fun _ _ _ _ h ↦ f.injective (by simpa using h)))
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply] at h1
    have hfn : ⇑(topSimplicialMap ⇑f) = ⇑f := funext (topSimplicialMap_apply ⇑f)
    have hval : e.2.1.1 = {0, 1} := congrArg (fun p : DirectedHyperedge (Fin 2) 1 ↦ p.2.1.1) hc
    rw [h1, hfn, hval]; decide
  have hface0 : seqFace 0 0 e = dirEdge0 (1 : Fin 2) := directedHyperedge_zero_ext <| by
    rw [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply, Fin.succAboveEmb_apply,
      permCellEquivEmbedding_dirEdge0, show (0 : Fin 2).succAbove 0 = 1 by decide]
    exact permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (0 : Fin 2) ≠ 1) 1
  have hface1 : seqFace 0 1 e = dirEdge0 (0 : Fin 2) := directedHyperedge_zero_ext <| by
    rw [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply, Fin.succAboveEmb_apply,
      permCellEquivEmbedding_dirEdge0, show (1 : Fin 2).succAbove 0 = 0 by decide]
    exact permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (0 : Fin 2) ≠ 1) 0
  have hm0 : mapFixed0 (dirEdge0 (0 : Fin 2)) = dirEdge0 (1 : Fin 2) := by
    refine Prod.ext rfl (AbstractSimplicialComplex.RealizationCell.ext ?_)
    have h1 := congrArg Subtype.val
      (AbstractSimplicialComplex.RealizationCell.map_face (dirEdge0 (0 : Fin 2)).2
        (topSimplicialMap ⇑f) (fun _ _ _ _ h ↦ f.injective (by simpa using h)))
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply] at h1
    have hfn : ⇑(topSimplicialMap ⇑f) = ⇑f := funext (topSimplicialMap_apply ⇑f)
    have hv0 : (dirEdge0 (0 : Fin 2)).2.1.1 = {0} :=
      AbstractSimplicialComplex.RealizationCell.vertex_val _ _
    have hv1 : (dirEdge0 (1 : Fin 2)).2.1.1 = {1} :=
      AbstractSimplicialComplex.RealizationCell.vertex_val _ _
    change ((dirEdge0 (0 : Fin 2)).2.map (topSimplicialMap ⇑f) _).1.1 = _
    rw [h1, hfn, hv0, hv1]; decide
  have hm1 : mapFixed0 (dirEdge0 (1 : Fin 2)) = dirEdge0 (0 : Fin 2) := by
    refine Prod.ext rfl (AbstractSimplicialComplex.RealizationCell.ext ?_)
    have h1 := congrArg Subtype.val
      (AbstractSimplicialComplex.RealizationCell.map_face (dirEdge0 (1 : Fin 2)).2
        (topSimplicialMap ⇑f) (fun _ _ _ _ h ↦ f.injective (by simpa using h)))
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply] at h1
    have hfn : ⇑(topSimplicialMap ⇑f) = ⇑f := funext (topSimplicialMap_apply ⇑f)
    have hv0 : (dirEdge0 (0 : Fin 2)).2.1.1 = {0} :=
      AbstractSimplicialComplex.RealizationCell.vertex_val _ _
    have hv1 : (dirEdge0 (1 : Fin 2)).2.1.1 = {1} :=
      AbstractSimplicialComplex.RealizationCell.vertex_val _ _
    change ((dirEdge0 (1 : Fin 2)).2.map (topSimplicialMap ⇑f) _).1.1 = _
    rw [h1, hfn, hv1, hv0]; decide
  refine ⟨he_mem, by rw [hmap_e]; exact he_mem, fun hEq ↦ ?_⟩
  have h0 := congrArg (fun g : SeqChain (Fin 2) ℤ 0 ↦ g (dirEdge0 0)) hEq
  rw [hmap_e, seqBoundary_single, Fin.sum_univ_two, hface0, hface1] at h0
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, map_add, map_neg,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hm1, hm0] at h0
  have hne : dirEdge0 (0 : Fin 2) ≠ dirEdge0 (1 : Fin 2) := fun h ↦ by
    have := dirEdge0_eq_iff.mp h; revert this; decide
  simp [hne] at h0

/-- Under sequence-preserving transport `e ↦ f ∘ e` for the non-monotone bijection
`f = Equiv.swap 0 1 : Fin 2 ≃ Fin 2`, the signless set-image formula `C_1(\overline{f})(e) = f(e)`
from `L596` fails to satisfy `C_1(\overline{f}) ∘ π = π ∘ F_1(f)` on `(0, 1)`. -/
theorem erratum2_nonMono_seqMap_breaks_printed_pi :
    let H : Hyperdigraph (Fin 2) := hyperdigraphOfSeqs {[0], [1], [0, 1], [1, 0]}
    let f : SeqHyperdigraphHom H H :=
      ⟨Equiv.swap 0 1, (Equiv.swap (0 : Fin 2) 1).injective, fun {n} e _ ↦ by
        have hseq : ∀ {k} (x : DirectedHyperedge (Fin 2) k),
            edgeSeq x = List.ofFn (permCellEquivEmbedding (Fin 2) k x) := fun _ ↦ rfl
        rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
        · obtain rfl : n = 0 := by omega
          change (permCellEquivEmbedding (Fin 2) 0).symm _ ∈ H.edgesInDegree 0
          rw [mem_hyperdigraphOfSeqs_edgesInDegree, hseq, Equiv.apply_symm_apply,
            List.ofFn_succ, List.ofFn_zero]
          simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
          generalize (Equiv.swap (0 : Fin 2) 1) (permCellEquivEmbedding (Fin 2) 0 e 0) = v
          fin_cases v <;> decide
        · change (permCellEquivEmbedding (Fin 2) 1).symm _ ∈ H.edgesInDegree 1
          rw [mem_hyperdigraphOfSeqs_edgesInDegree, hseq, Equiv.apply_symm_apply,
            List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
          rcases eq_dirEdge1 e with ⟨a, b, hab, rfl⟩
          simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
            permCellEquivEmbedding_dirEdge1, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
        · exfalso
          have hcard :=
            Fintype.card_le_of_injective _ (permCellEquivEmbedding (Fin 2) n e).injective
          simp only [Fintype.card_fin] at hcard
          omega⟩
    let cBar : TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex (Fin 2)) ℤ 1 →ₗ[ℤ]
        TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex (Fin 2)) ℤ 1 :=
      Finsupp.lmapDomain ℤ ℤ (fun c ↦ c.map (topSimplicialMap f.toFun)
        (fun _ _ _ _ h ↦ f.injective (by simpa using h)))
    let e01 : DirectedHyperedge (Fin 2) 1 := dirEdge1 0 1 (by decide)
    cBar (seqProjChainMap (Fin 2) ℤ 1 (Finsupp.single e01 1)) ≠
      seqProjChainMap (Fin 2) ℤ 1 (seqHyperdigraphChainMap f ℤ 1 (Finsupp.single e01 1)) := by
  intro H f cBar e01
  have h1 : f.mapEdge e01 = dirEdge1 1 0 (by decide) := by
    apply (permCellEquivEmbedding (Fin 2) 1).injective; ext i
    rw [SeqHyperdigraphHom.permCellEquivEmbedding_mapEdge, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk]
    dsimp only [f]
    rw [permCellEquivEmbedding_dirEdge1, permCellEquivEmbedding_dirEdge1]
    fin_cases i <;> decide
  have hc : e01.2.map (topSimplicialMap f.toFun)
      (fun _ _ _ _ h ↦ f.injective (by simpa using h)) = e01.2 := by
    apply AbstractSimplicialComplex.RealizationCell.ext
    have h1' := congrArg Subtype.val (AbstractSimplicialComplex.RealizationCell.map_face e01.2
      (topSimplicialMap f.toFun) (fun _ _ _ _ h ↦ f.injective (by simpa using h)))
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply] at h1'
    have hfn : ⇑(topSimplicialMap f.toFun) = f.toFun := funext (topSimplicialMap_apply f.toFun)
    have hval : e01.2.1.1 = {0, 1} := by
      rw [← e01.2.image_vertexEmbedding]; ext v
      refine ⟨fun _ ↦ by fin_cases v <;> decide, fun _ ↦ ?_⟩
      rw [Finset.mem_image]; fin_cases v
      · exact ⟨e01.1 0, Finset.mem_univ _, by
          simpa [e01, permCellEquivEmbedding_apply] using
            permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (0 : Fin 2) ≠ 1) 0⟩
      · exact ⟨e01.1 1, Finset.mem_univ _, by
          simpa [e01, permCellEquivEmbedding_apply] using
            permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (0 : Fin 2) ≠ 1) 1⟩
    rw [h1', hfn, hval]; dsimp only [f]; decide
  have hs01 : e01.1 = 1 := by
    refine Equiv.ext fun i ↦ e01.2.vertexEmbedding.injective ?_
    rw [← permCellEquivEmbedding_apply, fin2_vertexEmbedding_eq]
    have h0 := permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (0 : Fin 2) ≠ 1) 0
    have h1'' := permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (0 : Fin 2) ≠ 1) 1
    fin_cases i <;> simp [e01, h0, h1'']
  have hs10 : (dirEdge1 (1 : Fin 2) 0 (by decide)).1 = Equiv.swap 0 1 := by
    let e10 := dirEdge1 (1 : Fin 2) 0 (by decide)
    refine Equiv.ext fun i ↦ e10.2.vertexEmbedding.injective ?_
    rw [← permCellEquivEmbedding_apply, fin2_vertexEmbedding_eq]
    have h0 := permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (1 : Fin 2) ≠ 0) 0
    have h1'' := permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (1 : Fin 2) ≠ 0) 1
    fin_cases i <;> simp [e10, h0, h1'']
  have hcell : (dirEdge1 (1 : Fin 2) 0 (by decide)).2 = e01.2 := by
    apply AbstractSimplicialComplex.RealizationCell.ext
    rw [← (dirEdge1 (1 : Fin 2) 0 (by decide)).2.image_vertexEmbedding,
      ← e01.2.image_vertexEmbedding]
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨i, rfl⟩
    · rw [fin2_vertexEmbedding_eq]; fin_cases i
      · exact ⟨e01.1 0, by
          simpa [e01, permCellEquivEmbedding_apply] using
            permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (0 : Fin 2) ≠ 1) 0⟩
      · exact ⟨e01.1 1, by
          simpa [e01, permCellEquivEmbedding_apply] using
            permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (0 : Fin 2) ≠ 1) 1⟩
    · rw [fin2_vertexEmbedding_eq]; fin_cases i
      · exact ⟨(dirEdge1 (1 : Fin 2) 0 (by decide)).1 1, by
          simpa [permCellEquivEmbedding_apply] using
            permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (1 : Fin 2) ≠ 0) 1⟩
      · exact ⟨(dirEdge1 (1 : Fin 2) 0 (by decide)).1 0, by
          simpa [permCellEquivEmbedding_apply] using
            permCellEquivEmbedding_dirEdge1 (V := Fin 2) (by decide : (1 : Fin 2) ≠ 0) 0⟩
  intro hEq
  have hmap : seqHyperdigraphChainMap f ℤ 1 (Finsupp.single e01 1) =
      Finsupp.single (f.mapEdge e01) 1 := by
    change Finsupp.lmapDomain ℤ ℤ f.mapEdge (Finsupp.single e01 1) = _
    simp
  have hval := congrArg (fun g ↦ g e01.2) hEq
  rw [hmap] at hval
  simp only [h1, seqProjChainMap_single, hs01, hs10, hcell, Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), cBar,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hval
  rw [hc, Finsupp.single_eq_same] at hval
  norm_num at hval

end Erratum2

/-! ### 3. `(p, q)`-shuffle index misprint -/

section Erratum3

/-- Literal printed `(p, q)`-shuffle condition from `L471–474`, using `p - 1` (`p` in 1-based
indexing) as the start of the second strictly increasing block. -/
def PrintedPQShuffle (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) : Prop :=
  (∀ i j : Fin (p + q), i < j → (j : ℕ) < p → σ i < σ j) ∧
    (∀ i j : Fin (p + q), p - 1 ≤ (i : ℕ) → i < j → σ i < σ j)

/-- Whenever `1 ≤ p`, the literal printed condition `PrintedPQShuffle p q σ` forces `σ` to be
strictly monotone and therefore equal to the identity permutation `1`. -/
theorem eq_one_of_printedPQShuffle {p q : ℕ} (hp : 1 ≤ p)
    {σ : Equiv.Perm (Fin (p + q))} (h : PrintedPQShuffle p q σ) : σ = 1 := by
  have hmono : StrictMono σ := fun i j hij ↦ by
    by_cases hjp : (j : ℕ) < p
    · exact h.1 i j hij hjp
    · by_cases hip : p - 1 ≤ (i : ℕ)
      · exact h.2 i j hip hij
      · let m : Fin (p + q) := ⟨p - 1, by omega⟩
        have him : i < m := Fin.mk_lt_mk.mpr (by omega)
        have hmj : m < j := Fin.mk_lt_mk.mpr (by omega)
        exact (h.1 i m him (by dsimp [m]; omega)).trans (h.2 m j (by dsimp [m]; omega) hmj)
  exact Equiv.ext fun i ↦ congrFun ((hmono.range_inj_of_wellFoundedLT strictMono_id).mp
    (by rw [σ.surjective.range_eq, Set.range_id])) i

/-- Both `(2)(1)` (`Equiv.swap 0 1` in `Σ_2`) and `(34)(2)` from `example:example4` are valid
`(p, q)`-shuffles that violate the printed condition `PrintedPQShuffle`. -/
theorem erratum3_shuffle_counterexamples :
    (IsPQShuffle 1 1 (Equiv.swap (0 : Fin 2) 1) ∧
      ¬ PrintedPQShuffle 1 1 (Equiv.swap (0 : Fin 2) 1)) ∧
    let e342 := dirEdge2 (2 : Fin 5) 3 1 (by decide) (by decide) (by decide)
    IsPQShuffle 2 1 e342.1 ∧ ¬ PrintedPQShuffle 2 1 e342.1 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [isPQShuffle_iff]; exact ⟨fun _ _ _ _ ↦ by omega, fun _ _ _ _ ↦ by omega⟩
  · intro h; exact absurd (eq_one_of_printedPQShuffle (by omega) h) (by decide)
  · rw [isPQShuffle_iff]
    refine ⟨fun i j hij hj ↦ ?_, fun _ _ _ _ ↦ by omega⟩
    have hi : i = 0 := Fin.ext (by
      have := Fin.lt_def.mp hij; change (i : ℕ) = 0; omega)
    have hj1 : j = 1 := Fin.ext (by
      have := Fin.lt_def.mp hij; change (j : ℕ) = 1; omega)
    subst hi; subst hj1
    let e := dirEdge2 (2 : Fin 5) 3 1 (by decide) (by decide) (by decide)
    have h0 := permCellEquivEmbedding_dirEdge2 (V := Fin 5) (a := 2) (b := 3) (c := 1)
      (by decide) (by decide) (by decide) 0
    have h1 := permCellEquivEmbedding_dirEdge2 (V := Fin 5) (a := 2) (b := 3) (c := 1)
      (by decide) (by decide) (by decide) 1
    change e.2.vertexEmbedding (e.1 0) = 2 at h0
    change e.2.vertexEmbedding (e.1 1) = 3 at h1
    exact e.2.strictMono_vertexEmbedding.lt_iff_lt.mp (by rw [h0, h1]; decide)
  · intro h
    let e := dirEdge2 (2 : Fin 5) 3 1 (by decide) (by decide) (by decide)
    have he1 : e.1 = 1 := eq_one_of_printedPQShuffle (by omega) h
    have hv0 := permCellEquivEmbedding_dirEdge2 (V := Fin 5) (a := 2) (b := 3) (c := 1)
      (by decide) (by decide) (by decide) 0
    have hv2 := permCellEquivEmbedding_dirEdge2 (V := Fin 5) (a := 2) (b := 3) (c := 1)
      (by decide) (by decide) (by decide) 2
    rw [permCellEquivEmbedding_apply, he1, Equiv.Perm.one_apply] at hv0 hv2
    have hlt := e.2.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 2)
    rw [hv0, hv2] at hlt; revert hlt; decide

end Erratum3

/-! ### 4. Algebraic connectivity `λ_0(2) > 0` counterexamples -/

section Erratum4

/-- Directed reachability along directed `1`-hyperedges `(x, y)` of `H`. -/
def DirectedOneEdgePath {V : Type*} [LinearOrder V] (H : Hyperdigraph V) : V → V → Prop :=
  Relation.ReflTransGen fun u v ↦
    ∃ e ∈ H.edgesInDegree 1,
      permCellEquivEmbedding V 1 e 0 = u ∧ permCellEquivEmbedding V 1 e 1 = v

/-- Single-vertex hyperdigraph `{ (0) }` on `Fin 1`, showing `(H.edgesInDegree 0).Nonempty` does not
ensure the existence of a second eigenvalue `λ_0(2)`. -/
def connSingleVertex : Hyperdigraph (Fin 1) := hyperdigraphOfSeqSet {[0]}

/-- On `connSingleVertex`, `E⃗_0` is nonempty, yet `dim Ω_0 = 1` so `1 < dim Ω_0` fails and
`λ_0(2)` does not exist. -/
theorem erratum4_single_vertex :
    (connSingleVertex.edgesInDegree 0).Nonempty ∧
      Module.finrank ℝ ((DiCplx connSingleVertex).chain 0) = 1 ∧
      ¬ 1 < Module.finrank ℝ ((DiCplx connSingleVertex).chain 0) := by
  have hed : connSingleVertex.edgesInDegree 0 = {vertexCell 0} := by
    ext e
    change List.ofFn (permCellEquivEmbedding (Fin 1) 0 e) ∈ ({[0]} : Finset (List (Fin 1))) ↔ _
    rw [eq_vertexCell e, ofFn_vertexCell, Set.mem_singleton_iff, vertexCell_injective.eq_iff]
    generalize permCellEquivEmbedding (Fin 1) 0 e 0 = v; fin_cases v; decide
  have hdim : Module.finrank ℝ ((DiCplx connSingleVertex).chain 0) = 1 := by
    rw [finrank_hyperdigraphHilbertComplex_chain_zero, hed, Set.ncard_singleton]
  exact ⟨hed ▸ Set.singleton_nonempty _, hdim, by omega⟩

/-- Two-vertex directed hyperdigraph `{ (0), (1), (0, 1) }` on `Fin 2`. -/
def connTwoDirected : Hyperdigraph (Fin 2) := hyperdigraphOfSeqSet {[0], [1], [0, 1]}

/-- On `connTwoDirected`, `2 ≤ |E⃗_0|` and `λ_0(2) = 2 > 0`, yet there is no directed `1`-edge
path from `(1)` to `(0)`. -/
theorem erratum4_directed_path_failure :
    2 ≤ (connTwoDirected.edgesInDegree 0).ncard ∧
      (∃ hdim : 1 < Module.finrank ℝ ((DiCplx connTwoDirected).chain 0),
        ascEig (DiLap connTwoDirected 0) (isSymDiLap connTwoDirected 0) ⟨1, hdim⟩ = 2 ∧
        0 < ascEig (DiLap connTwoDirected 0) (isSymDiLap connTwoDirected 0) ⟨1, hdim⟩) ∧
      ¬ DirectedOneEdgePath connTwoDirected 1 0 := by
  let S : Finset (List (Fin 2)) := {[0], [1], [0, 1]}
  have hc0 : connTwoDirected.edgesInDegree 0 = Set.range (vertexCell (V := Fin 2)) := by
    ext e; change List.ofFn (permCellEquivEmbedding (Fin 2) 0 e) ∈ S ↔ _
    rw [eq_vertexCell e, ofFn_vertexCell]
    refine ⟨fun _ ↦ ⟨permCellEquivEmbedding (Fin 2) 0 e 0, rfl⟩, fun ⟨v, hv⟩ ↦ ?_⟩
    have hv' := vertexCell_injective hv
    rw [← hv']
    fin_cases v <;> decide
  have hcard : (connTwoDirected.edgesInDegree 0).ncard = 2 := by
    rw [hc0, Set.ncard_range_of_injective vertexCell_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  let cells0 : Fin 2 → DirectedHyperedge (Fin 2) 0 := ![vertexCell 0, vertexCell 1]
  have h0inj : ∀ i j, cells0 i = cells0 j → i = j := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [cells0, vertexCell_injective.eq_iff]
  have h0iff (x : (AmbDi (Fin 2)).chain 0) :
      x ∈ DiInf connTwoDirected 0 ↔ ∀ a ∉ Set.range cells0, x a = 0 := by
    change x ∈ DiInf (hyperdigraphOfSeqSet S) 0 ↔ _; rw [mem_digInfSub_zero_iff]
    refine ⟨fun h a ha ↦ h a ?_, fun h a haS ↦ h a ?_⟩
    · rw [eq_vertexCell a, ofFn_vertexCell]
      intro hS; apply ha
      have : permCellEquivEmbedding (Fin 2) 0 a 0 = 0 ∨
          permCellEquivEmbedding (Fin 2) 0 a 0 = 1 := by
        generalize permCellEquivEmbedding (Fin 2) 0 a 0 = v; fin_cases v <;> simp
      rcases this with hv | hv
      · exact ⟨0, by rw [eq_vertexCell a, hv]; simp [cells0]⟩
      · exact ⟨1, by rw [eq_vertexCell a, hv]; simp [cells0]⟩
    · rintro ⟨i, hi⟩; rw [← hi] at haS
      fin_cases i <;> exact haS (by simp [cells0, S])
  let b0 := stdDigSubmoduleOrthonormalBasis connTwoDirected 0 cells0 h0inj h0iff
  let e01 := dirPair (0 : Fin 2) 1 (by decide)
  let cells1 : Fin 1 → DirectedHyperedge (Fin 2) 1 := ![e01]
  have h1iff (x : (AmbDi (Fin 2)).chain 1) :
      x ∈ DiInf connTwoDirected 1 ↔ ∀ a ∉ Set.range cells1, x a = 0 := by
    change x ∈ DiInf (hyperdigraphOfSeqSet S) 1 ↔ _; rw [mem_digInfSub_succ_iff]
    refine ⟨fun ⟨hx, _⟩ a ha ↦ hx a ?_, fun hx ↦ ⟨fun a ha ↦ hx a ?_, fun d hd ↦ ?_⟩⟩
    · rcases eq_dirPair_ex a with ⟨u, v, huv, rfl⟩
      rw [ofFn_dirPair]; fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact absurd ⟨0, rfl⟩ ha
      · decide
      · exact absurd rfl huv
    · rintro ⟨i, hi⟩; rw [Fin.eq_zero i] at hi; rw [← hi] at ha
      exact ha (by dsimp [cells1, e01]; rw [ofFn_dirPair]; decide)
    · exfalso; rw [eq_vertexCell d, ofFn_vertexCell] at hd
      generalize permCellEquivEmbedding (Fin 2) 0 d 0 = v at hd
      fin_cases v <;> exact hd (by decide)
  let b1 := stdDigSubmoduleOrthonormalBasis connTwoDirected 1 cells1
    (fun i j _ ↦ Subsingleton.elim i j) h1iff
  have hB1 : leftBMat ((DiCplx connTwoDirected).d 0) b1 b0 = !![(-1 : ℝ), 1] := by
    ext i k; rw [Fin.eq_zero i, AlgebraicTopology.leftBoundaryMatrix_apply]
    change ⟪(AmbDi (Fin 2)).d 0 (b1 0).1, (b0 k).1⟫_ℝ = _
    dsimp only [b1, b0]
    rw [coe_stdDigSubmoduleOrthonormalBasis, coe_stdDigSubmoduleOrthonormalBasis]
    fin_cases k <;>
    · dsimp only [cells1, cells0, Matrix.cons_val_zero, Matrix.cons_val_one, e01]
      rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
      change ((AmbDi (Fin 2)).d 0 (eSingle (dirPair 0 1 (by decide)) 1)) (vertexCell _) = _
      rw [ambientDig_d_zero_apply]; simp
  have hL0 : (DiLap connTwoDirected 0).toLinearMap.toMatrix b0.toBasis b0.toBasis =
      !![1, -1; -1, 1] := by
    rw [toMatrix_hyperdigraphLaplacian_zero connTwoDirected b0 b1, hB1]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_one]; fin_cases i <;> fin_cases j <;> simp
  have hM : (!![(1 : ℝ), -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian :=
    hL0 ▸ AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 0 b0
  have hspec := digSpectral_betti_of_orthogonal_eigs connTwoDirected 0 2 b0 hL0 hM
    ![![1, -1], ![1, 1]]
    (fun i ↦ by fin_cases i <;> exact finVec_ne_zero (k := 0) (by norm_num))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | omega | simp [dotProduct, Fin.sum_univ_two])
    (μd := ![2, 0]) (μa := ![0, 2])
    (antitone_finSucc fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by
      ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> fin_cases k <;>
        simp <;> linarith)
    1 (by rw [show (Finset.univ.filter fun i : Fin 2 ↦ (![0, 2] : Fin 2 → ℝ) i = 0) = {0} from by
      ext i; fin_cases i <;> simp, Finset.card_singleton])
  have hdim : 1 < Module.finrank ℝ ((DiCplx connTwoDirected).chain 0) :=
    one_lt_finrank_hyperdigraphHilbertComplex_chain_zero connTwoDirected (by omega)
  have heig : ascEig (DiLap connTwoDirected 0) (isSymDiLap connTwoDirected 0) ⟨1, hdim⟩ = 2 := by
    rw [hspec.2.1]; rfl
  have hnpath : ¬ DirectedOneEdgePath connTwoDirected 1 0 := by
    intro hp
    have hstay : ∀ x y : Fin 2, DirectedOneEdgePath connTwoDirected x y → x = 1 → y = 1 := by
      intro x y h hx
      induction h with
      | refl => exact hx
      | tail _ hstep ih =>
        subst hx
        obtain ⟨e, he, he0, _⟩ := hstep
        change List.ofFn (permCellEquivEmbedding (Fin 2) 1 e) ∈ S at he
        rcases eq_dirPair_ex e with ⟨a, b, hab, rfl⟩
        rw [ofFn_dirPair] at he
        have ha0 : a = 0 := by
          dsimp only [S] at he
          exact (by decide : ∀ a b : Fin 2,
            [a, b] ∈ ({[0], [1], [0, 1]} : Finset (List (Fin 2))) → a = 0) a b he
        rw [permCell_dirPair, Matrix.cons_val_zero] at he0
        exact absurd (ha0.symm.trans (he0.trans ih)) (by decide)
    exact absurd (hstay 1 0 hp rfl) (by decide)
  exact ⟨by omega, ⟨hdim, heig, by linarith⟩, hnpath⟩

/-- Three-vertex hyperdigraph `{ (0), (2), (0, 1), (1, 2) }` on `Fin 3` lacking `(1) ∈ E⃗_0`. -/
def connMissingMid : Hyperdigraph (Fin 3) := hyperdigraphOfSeqSet {[0], [2], [0, 1], [1, 2]}

/-- On `connMissingMid`, `2 ≤ |E⃗_0|` and `λ_0(2) = 1 > 0`, and `(0)` and `(2)` are reachable in
`hyperdigraphOneEdgeGraph connMissingMid`, yet `(1) ∉ E⃗_0` and every `1`-edge walk from `0` to `2`
passes through `1` (explaining why `f` in `L720` must be defined on `V` rather than `Ω_0`). -/
theorem erratum4_missing_intermediate_vertex :
    2 ≤ (connMissingMid.edgesInDegree 0).ncard ∧
      (∃ hdim : 1 < Module.finrank ℝ ((DiCplx connMissingMid).chain 0),
        ascEig (DiLap connMissingMid 0) (isSymDiLap connMissingMid 0) ⟨1, hdim⟩ = 1 ∧
        0 < ascEig (DiLap connMissingMid 0) (isSymDiLap connMissingMid 0) ⟨1, hdim⟩) ∧
      (hyperdigraphOneEdgeGraph connMissingMid).Reachable 0 2 ∧
      vertexCell (1 : Fin 3) ∉ connMissingMid.edgesInDegree 0 ∧
      ∀ w : (hyperdigraphOneEdgeGraph connMissingMid).Walk 0 2, (1 : Fin 3) ∈ w.support := by
  let S : Finset (List (Fin 3)) := {[0], [2], [0, 1], [1, 2]}
  have h1not : vertexCell (1 : Fin 3) ∉ connMissingMid.edgesInDegree 0 := by
    change List.ofFn (permCellEquivEmbedding (Fin 3) 0 (vertexCell 1)) ∉ S
    rw [ofFn_vertexCell]; decide
  have hc0 : connMissingMid.edgesInDegree 0 = {vertexCell 0, vertexCell 2} := by
    ext e; change List.ofFn (permCellEquivEmbedding (Fin 3) 0 e) ∈ S ↔ _
    rw [eq_vertexCell e, ofFn_vertexCell, Set.mem_insert_iff, Set.mem_singleton_iff,
      vertexCell_injective.eq_iff, vertexCell_injective.eq_iff]
    generalize permCellEquivEmbedding (Fin 3) 0 e 0 = v; fin_cases v <;> decide
  have hcard : (connMissingMid.edgesInDegree 0).ncard = 2 := by
    rw [hc0, Set.ncard_pair (fun h ↦ absurd (vertexCell_injective h) (by decide))]
  let cells0 : Fin 2 → DirectedHyperedge (Fin 3) 0 := ![vertexCell 0, vertexCell 2]
  have h0inj : ∀ i j, cells0 i = cells0 j → i = j := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [cells0, vertexCell_injective.eq_iff]
  have h0iff (x : (AmbDi (Fin 3)).chain 0) :
      x ∈ DiInf connMissingMid 0 ↔ ∀ a ∉ Set.range cells0, x a = 0 := by
    change x ∈ DiInf (hyperdigraphOfSeqSet S) 0 ↔ _; rw [mem_digInfSub_zero_iff]
    refine ⟨fun h a ha ↦ h a ?_, fun h a hS ↦ h a ?_⟩
    · rw [eq_vertexCell a, ofFn_vertexCell]
      generalize hve : permCellEquivEmbedding (Fin 3) 0 a 0 = v
      fin_cases v
      · exact absurd ⟨0, by rw [eq_vertexCell a, hve]; simp [cells0]⟩ ha
      · decide
      · exact absurd ⟨1, by rw [eq_vertexCell a, hve]; simp [cells0]⟩ ha
    · rintro ⟨i, hi⟩; rw [← hi] at hS
      fin_cases i <;> exact hS (by simp [cells0, S])
  let b0 := stdDigSubmoduleOrthonormalBasis connMissingMid 0 cells0 h0inj h0iff
  let e01 := dirPair (0 : Fin 3) 1 (by decide)
  let e12 := dirPair (1 : Fin 3) 2 (by decide)
  have hne01 : e01 ≠ e12 := by simp [e01, e12]
  have hne12 : e12 ≠ e01 := hne01.symm
  have h1char (x : (AmbDi (Fin 3)).chain 1) :
      x ∈ DiInf connMissingMid 1 ↔ (∀ e, e ≠ e01 → e ≠ e12 → x e = 0) ∧ x e01 = x e12 := by
    change x ∈ DiInf (hyperdigraphOfSeqSet S) 1 ↔ _; rw [mem_digInfSub_succ_iff]
    have hnot : ∀ e : DirectedHyperedge (Fin 3) 1,
        List.ofFn (permCellEquivEmbedding (Fin 3) 1 e) ∉ S ↔ e ≠ e01 ∧ e ≠ e12 := by
      intro e; rcases eq_dirPair_ex e with ⟨a, b, hab, rfl⟩
      rw [ofFn_dirPair]; fin_cases a <;> fin_cases b <;> simp [S, e01, e12, dirPair_inj]
    have hd1 : (∀ e, e ≠ e01 → e ≠ e12 → x e = 0) →
        ((AmbDi (Fin 3)).d 0 x) (vertexCell 1) = x e01 - x e12 := fun hx ↦ by
      have hx_eq : x = x e01 • eSingle e01 1 + x e12 • eSingle e12 1 := by
        ext e
        by_cases h1 : e = e01
        · subst h1; simp [PiLp.add_apply, PiLp.smul_apply, hne01]
        · by_cases h2 : e = e12
          · subst h2; simp [PiLp.add_apply, PiLp.smul_apply, hne12]
          · simp [hx e h1 h2, h1, h2, PiLp.add_apply, PiLp.smul_apply]
      conv_lhs => rw [hx_eq]
      rw [map_add, map_smul, map_smul]
      change (x e01 • ((AmbDi (Fin 3)).d 0 (eSingle e01 1)) +
        x e12 • ((AmbDi (Fin 3)).d 0 (eSingle e12 1))).ofLp (vertexCell 1) = _
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      dsimp only [e01, e12]; rw [ambientDig_d_zero_apply, ambientDig_d_zero_apply]
      norm_num [Fin.ext_iff]; ring
    refine ⟨fun ⟨hx, hd⟩ ↦ ?_, fun ⟨hx, heq⟩ ↦ ⟨fun e hm ↦ ?_, fun d hm ↦ ?_⟩⟩
    · have h0 : ∀ e, e ≠ e01 → e ≠ e12 → x e = 0 := fun e h1 h2 ↦ hx e ((hnot e).mpr ⟨h1, h2⟩)
      have hv1 := hd (vertexCell 1) (by rw [ofFn_vertexCell]; decide)
      rw [hd1 h0] at hv1; exact ⟨h0, sub_eq_zero.mp hv1⟩
    · exact hx e ((hnot e).mp hm).1 ((hnot e).mp hm).2
    · rw [eq_vertexCell d] at hm ⊢; rw [ofFn_vertexCell] at hm
      have hv_cases : permCellEquivEmbedding (Fin 3) 0 d 0 = 0 ∨
          permCellEquivEmbedding (Fin 3) 0 d 0 = 1 ∨
          permCellEquivEmbedding (Fin 3) 0 d 0 = 2 := by
        generalize permCellEquivEmbedding (Fin 3) 0 d 0 = v; fin_cases v <;> simp
      rcases hv_cases with h | h | h <;> rw [h] at hm ⊢
      · exact absurd (by decide) hm
      · rw [hd1 hx, heq, sub_self]
      · exact absurd (by decide) hm
  let v1Val : (AmbDi (Fin 3)).chain 1 := (1 / √2) • (eSingle e01 1 + eSingle e12 1)
  let v1 : (DiCplx connMissingMid).chain 1 :=
    ⟨v1Val, (h1char v1Val).mpr ⟨fun e h1 h2 ↦ by
        simp [v1Val, PiLp.smul_apply, PiLp.add_apply, h1, h2],
      by simp [v1Val, PiLp.smul_apply, PiLp.add_apply, hne01, hne12]⟩⟩
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2nz : √2 ≠ 0 := by positivity
  let b1 : OrthonormalBasis (Fin 1) ℝ ((DiCplx connMissingMid).chain 1) :=
    OrthonormalBasis.mk (v := fun _ : Fin 1 ↦ v1)
      (orthonormal_iff_ite.mpr fun i j ↦ by
        fin_cases i; fin_cases j; change ⟪v1Val, v1Val⟫_ℝ = 1
        simp only [v1Val, real_inner_smul_left, real_inner_smul_right, inner_add_left,
          inner_add_right, inner_euclidSingle, hne01, hne12, ↓reduceIte]
        field_simp; linarith [hsq, hsq2])
      (fun x _ ↦ by
        have hx : x = (√2 * x.1 e01) • v1 := Subtype.ext <| by
          obtain ⟨h0, heq⟩ := (h1char x.1).mp x.2
          ext e; change x.1.ofLp e = ((√2 * x.1 e01) • v1Val).ofLp e
          by_cases h1 : e = e01
          · subst h1; simp [v1Val, PiLp.smul_apply, PiLp.add_apply, hne01]
            field_simp
          · by_cases h2 : e = e12
            · subst h2; simp [v1Val, PiLp.smul_apply, PiLp.add_apply, hne12, heq]
              field_simp
            · simp [h0 e h1 h2, v1Val, PiLp.smul_apply, PiLp.add_apply, h1, h2]
        rw [hx]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  have hb1_coe : ((b1 0).1 : (AmbDi (Fin 3)).chain 1) = v1Val := by
    have h : b1 0 = v1 := congrFun (OrthonormalBasis.coe_mk (v := fun _ : Fin 1 ↦ v1) _ _) 0
    rw [h]
  have hB1 : leftBMat ((DiCplx connMissingMid).d 0) b1 b0 = !![-(1 / √2), 1 / √2] := by
    ext i k; rw [Fin.eq_zero i, AlgebraicTopology.leftBoundaryMatrix_apply]
    change ⟪(AmbDi (Fin 3)).d 0 (b1 0).1, (b0 k).1⟫_ℝ = _
    rw [hb1_coe]; dsimp only [b0]; rw [coe_stdDigSubmoduleOrthonormalBasis]
    dsimp only [v1Val, e01, e12]
    rw [map_smul, map_add, real_inner_smul_left, inner_add_left,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right, one_mul, one_mul,
      starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial]
    fin_cases k <;>
    · dsimp only [cells0, Matrix.cons_val_zero, Matrix.cons_val_one]
      change 1 / √2 * ((((AmbDi (Fin 3)).d 0 (eSingle (dirPair 0 1 (by decide)) 1))
          (vertexCell _)) +
        (((AmbDi (Fin 3)).d 0 (eSingle (dirPair 1 2 (by decide)) 1)) (vertexCell _))) = _
      rw [ambientDig_d_zero_apply, ambientDig_d_zero_apply]
      simp
  have hL0 : (DiLap connMissingMid 0).toLinearMap.toMatrix b0.toBasis b0.toBasis =
      !![1 / 2, -(1 / 2); -(1 / 2), 1 / 2] := by
    rw [toMatrix_hyperdigraphLaplacian_zero connMissingMid b0 b1, hB1]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_one]; fin_cases i <;> fin_cases j <;>
      (simp; field_simp; linarith [hsq])
  have hM : (!![(1 / 2 : ℝ), -(1 / 2); -(1 / 2), 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian :=
    hL0 ▸ AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 0 b0
  have hspec := digSpectral_betti_of_orthogonal_eigs connMissingMid 0 2 b0 hL0 hM
    ![![1, -1], ![1, 1]]
    (fun i ↦ by fin_cases i <;> exact finVec_ne_zero (k := 0) (by norm_num))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | omega | simp [dotProduct, Fin.sum_univ_two])
    (μd := ![1, 0]) (μa := ![0, 1])
    (antitone_finSucc fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by
      ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> fin_cases k <;>
        simp <;> norm_num)
    1 (by rw [show (Finset.univ.filter fun i : Fin 2 ↦ (![0, 1] : Fin 2 → ℝ) i = 0) = {0} from by
      ext i; fin_cases i <;> simp, Finset.card_singleton])
  have hdim : 1 < Module.finrank ℝ ((DiCplx connMissingMid).chain 0) :=
    one_lt_finrank_hyperdigraphHilbertComplex_chain_zero connMissingMid (by omega)
  have heig : ascEig (DiLap connMissingMid 0) (isSymDiLap connMissingMid 0) ⟨1, hdim⟩ = 1 := by
    rw [hspec.2.1]; rfl
  have hadj01 : (hyperdigraphOneEdgeGraph connMissingMid).Adj 0 1 := by
    refine ⟨by decide, e01, ?_, ?_⟩
    · change List.ofFn (permCellEquivEmbedding (Fin 3) 1 e01) ∈ S
      rw [ofFn_dirPair]; decide
    · ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
        ← e01.2.image_vertexEmbedding, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨e01.1 0, by
            simpa [e01, permCellEquivEmbedding_apply] using
              permCell_dirPair (V := Fin 3) (by decide : (0 : Fin 3) ≠ 1) 0⟩
        · exact ⟨e01.1 1, by
            simpa [e01, permCellEquivEmbedding_apply] using
              permCell_dirPair (V := Fin 3) (by decide : (0 : Fin 3) ≠ 1) 1⟩
      · rintro ⟨j, rfl⟩; have hj : j = e01.1 0 ∨ j = e01.1 1 := by
          have := e01.1.surjective j; obtain ⟨k, hk⟩ := this; fin_cases k <;> simp [← hk]
        rcases hj with rfl | rfl
        · left; simpa [e01, permCellEquivEmbedding_apply] using
            permCell_dirPair (V := Fin 3) (by decide : (0 : Fin 3) ≠ 1) 0
        · right; simpa [e01, permCellEquivEmbedding_apply] using
            permCell_dirPair (V := Fin 3) (by decide : (0 : Fin 3) ≠ 1) 1
  have hadj12 : (hyperdigraphOneEdgeGraph connMissingMid).Adj 1 2 := by
    refine ⟨by decide, e12, ?_, ?_⟩
    · change List.ofFn (permCellEquivEmbedding (Fin 3) 1 e12) ∈ S
      rw [ofFn_dirPair]; decide
    · ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
        ← e12.2.image_vertexEmbedding, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨e12.1 0, by
            simpa [e12, permCellEquivEmbedding_apply] using
              permCell_dirPair (V := Fin 3) (by decide : (1 : Fin 3) ≠ 2) 0⟩
        · exact ⟨e12.1 1, by
            simpa [e12, permCellEquivEmbedding_apply] using
              permCell_dirPair (V := Fin 3) (by decide : (1 : Fin 3) ≠ 2) 1⟩
      · rintro ⟨j, rfl⟩; have hj : j = e12.1 0 ∨ j = e12.1 1 := by
          have := e12.1.surjective j; obtain ⟨k, hk⟩ := this; fin_cases k <;> simp [← hk]
        rcases hj with rfl | rfl
        · left; simpa [e12, permCellEquivEmbedding_apply] using
            permCell_dirPair (V := Fin 3) (by decide : (1 : Fin 3) ≠ 2) 0
        · right; simpa [e12, permCellEquivEmbedding_apply] using
            permCell_dirPair (V := Fin 3) (by decide : (1 : Fin 3) ≠ 2) 1
  have hwalk1 : ∀ w : (hyperdigraphOneEdgeGraph connMissingMid).Walk 0 2,
      (1 : Fin 3) ∈ w.support := fun w ↦ by
    cases w with
    | cons hadj w' =>
      rename_i y
      rcases (hyperdigraphOneEdgeGraph_adj connMissingMid 0 y).mp hadj with ⟨hne, e, he, hset⟩
      change List.ofFn (permCellEquivEmbedding (Fin 3) 1 e) ∈ S at he
      rcases eq_dirPair_ex e with ⟨a, b, hab, rfl⟩
      rw [ofFn_dirPair] at he
      have hab01 : a = 0 ∧ b = 1 := by
        have h0mem : (0 : Fin 3) ∈ (dirPair a b hab).2.1.1 := by
          have := hset ▸ (Set.mem_insert (0 : Fin 3) {y})
          exact this
        rw [← (dirPair a b hab).2.image_vertexEmbedding, Finset.mem_image] at h0mem
        obtain ⟨j, _, hj⟩ := h0mem
        have hj' : permCellEquivEmbedding (Fin 3) 1 (dirPair a b hab) ((dirPair a b hab).1.symm j) =
            0 := by simpa [permCellEquivEmbedding_apply] using hj
        rw [permCell_dirPair] at hj'
        dsimp only [S] at he
        exact (by decide : ∀ a b : Fin 3, ∀ k : Fin 2,
          [a, b] ∈ ({[0], [2], [0, 1], [1, 2]} : Finset (List (Fin 3))) →
            ![a, b] k = 0 → a = 0 ∧ b = 1) a b ((dirPair a b hab).1.symm j) he hj'
      have h1mem : (1 : Fin 3) ∈ ({0, y} : Set (Fin 3)) := by
        rw [hset, Finset.mem_coe, ← (dirPair a b hab).2.image_vertexEmbedding, Finset.mem_image]
        exact ⟨(dirPair a b hab).1 1, Finset.mem_univ _, by
          have h1e := permCell_dirPair hab 1
          rw [permCellEquivEmbedding_apply] at h1e
          exact h1e.trans (by simp [hab01.2])⟩
      rcases h1mem with h | h
      · exact absurd h (by decide)
      · rw [Set.mem_singleton_iff] at h; subst h; simp
  exact ⟨by omega, ⟨hdim, heig, by linarith⟩, hadj01.reachable.trans hadj12.reachable, h1not,
    hwalk1⟩

end Erratum4

/-! ### 5. `example:hyperdigraph2` `d_1` row misprint for `(2, 1)` -/

section Erratum5

/-- Literal `7 × 5` integer matrix printed for `d_1` in `example:hyperdigraph2` (`L892–900`),
having `![1, 1, 0, 0, 0]` in row `1` for `(2, 1)`. -/
def ex2DigB1PrintedInt : Matrix (Fin 7) (Fin 5) ℤ :=
  !![-1, 1, 0, 0, 0; 1, 1, 0, 0, 0; 0, -1, 1, 0, 0; 0, -1, 0, 1, 0;
     0, -1, 0, 0, 1; 0, 0, -1, 1, 0; 1, 0, 0, -1, 0]

/-- Real cast of `ex2DigB1PrintedInt`. -/
def ex2DigB1Printed : Matrix (Fin 7) (Fin 5) ℝ := ex2DigB1PrintedInt.map (Int.castRingHom ℝ)

/-- The printed `d_1` matrix `ex2DigB1Printed` differs from the true boundary matrix of
`hyperdigraphEx2` at entry `(1, 1)`, breaks `d_1 ∘ d_2 = 0` (`(B_2 * B_1) 1 1 = -2 ≠ 0`), and
fails to reproduce `L_0` (`L923`) and `L_1` (`L932`). -/
theorem erratum5_ex2DigB1Printed_counterexample :
    ex2DigB1Printed ≠ leftBMat ((DiCplx hyperdigraphEx2).d 0) ex2DigBasis1 ex2DigBasis0 ∧
      (ex2DigBoundaryMatrix2 * ex2DigB1Printed) 1 1 = -2 ∧
      ex2DigBoundaryMatrix2 * ex2DigB1Printed ≠ 0 ∧
      ex2DigBoundaryMatrix2 * ex2DigBoundaryMatrix1 = 0 ∧
      ex2DigB1Printedᵀ * ex2DigB1Printed ≠ ex2DigLaplacianMatrix0 ∧
      ex2DigBoundaryMatrix2ᵀ * ex2DigBoundaryMatrix2 + ex2DigB1Printed * ex2DigB1Printedᵀ ≠
        ex2DigLaplacianMatrix1 := by
  have h1 : ex2DigB1Printed ≠ ex2DigBoundaryMatrix1 := fun h ↦ by
    have he := congrArg (fun M : Matrix (Fin 7) (Fin 5) ℝ ↦ M 1 1) h
    change (ex2DigB1PrintedInt.map (Int.castRingHom ℝ)) 1 1 =
      (ex2DigB1Int.map (Int.castRingHom ℝ)) 1 1 at he
    rw [Matrix.map_apply, Matrix.map_apply] at he
    change ((1 : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) at he
    norm_num at he
  have hmul_int : ex2DigB2Int * ex2DigB1PrintedInt =
      !![0, 0, 0, 0, 0; 0, -2, 0, 0, 0] := by decide
  have hmul_re : ex2DigBoundaryMatrix2 * ex2DigB1Printed =
      (ex2DigB2Int * ex2DigB1PrintedInt).map (Int.castRingHom ℝ) := by
    rw [Matrix.map_mul]; rfl
  have h11 : (ex2DigBoundaryMatrix2 * ex2DigB1Printed) 1 1 = -2 := by
    rw [hmul_re, hmul_int]; simp
  have htrue : ex2DigBoundaryMatrix2 * ex2DigBoundaryMatrix1 = 0 := by
    have hz : ex2DigB2Int * ex2DigB1Int = 0 := by decide
    change ex2DigB2Int.map (Int.castRingHom ℝ) * ex2DigB1Int.map (Int.castRingHom ℝ) = 0
    rw [← Matrix.map_mul, hz, Matrix.map_zero _ (map_zero _)]
  have hL0_ne : ex2DigB1Printedᵀ * ex2DigB1Printed ≠ ex2DigLaplacianMatrix0 := fun h ↦ by
    have he := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M 0 1) h
    have hmul0 : ex2DigB1Printedᵀ * ex2DigB1Printed =
        (ex2DigB1PrintedIntᵀ * ex2DigB1PrintedInt).map (Int.castRingHom ℝ) := by
      rw [ex2DigB1Printed, ← Matrix.transpose_map, ← Matrix.map_mul]
    have hint01 : (ex2DigB1PrintedIntᵀ * ex2DigB1PrintedInt) 0 1 = 0 := by decide
    rw [hmul0, Matrix.map_apply, hint01] at he
    simp only [map_zero] at he
    change (0 : ℝ) = -2 at he
    norm_num at he
  have hL1_ne : ex2DigBoundaryMatrix2ᵀ * ex2DigBoundaryMatrix2 +
      ex2DigB1Printed * ex2DigB1Printedᵀ ≠ ex2DigLaplacianMatrix1 := fun h ↦ by
    have he := congrArg (fun M : Matrix (Fin 7) (Fin 7) ℝ ↦ M 0 1) h
    have hmul1 : ex2DigBoundaryMatrix2ᵀ * ex2DigBoundaryMatrix2 +
        ex2DigB1Printed * ex2DigB1Printedᵀ =
        (ex2DigB2Intᵀ * ex2DigB2Int + ex2DigB1PrintedInt * ex2DigB1PrintedIntᵀ).map
          (Int.castRingHom ℝ) := by
      change (ex2DigB2Int.map (Int.castRingHom ℝ))ᵀ * ex2DigB2Int.map (Int.castRingHom ℝ) +
          ex2DigB1PrintedInt.map (Int.castRingHom ℝ) *
            (ex2DigB1PrintedInt.map (Int.castRingHom ℝ))ᵀ = _
      rw [← Matrix.transpose_map, ← Matrix.transpose_map,
        ← Matrix.map_mul, ← Matrix.map_mul,
        ← Matrix.map_add (⇑(Int.castRingHom ℝ)) (map_add (Int.castRingHom ℝ))]
    have hint01 : (ex2DigB2Intᵀ * ex2DigB2Int +
        ex2DigB1PrintedInt * ex2DigB1PrintedIntᵀ) 0 1 = 0 := by decide
    rw [hmul1, Matrix.map_apply, hint01] at he
    simp only [map_zero] at he
    change (0 : ℝ) = -2 at he
    norm_num at he
  exact ⟨leftBoundaryMatrix_hyperdigraphEx2_d_zero ▸ h1, h11, fun h ↦ by simp [h] at h11,
    htrue, hL0_ne, hL1_ne⟩

end Erratum5

/-! ### 6. Section 3.4 Example 1 omitting `0`-hyperedges (`L985`) -/

section Erratum6

/-- Literal hyperedge set from `L985` omitting the five `0`-hyperedges `(1)..(5)` (shifted to
`0..4` on `Fin 5`). -/
def calcEx1NoZeroSeqs : Finset (List (Fin 5)) :=
  {[0, 1], [1, 4], [0, 2], [2, 4], [0, 3], [3, 4], [0, 1, 4], [0, 2, 4], [0, 3, 4]}

/-- Hyperdigraph on `Fin 5` built strictly from `calcEx1NoZeroSeqs` without `0`-hyperedges. -/
def calcEx1NoZero : Hyperdigraph (Fin 5) := hyperdigraphOfSeqSet calcEx1NoZeroSeqs

/-- Without the `0`-hyperedges `(0)..(4)`, `Ω_0(calcEx1NoZero; ℝ) = ⊥` (`dim 0 ≠ 5`),
`(0, 1)` fails to lie in `Ω_1(calcEx1NoZero; ℝ)`, and `dim Ω_1(calcEx1NoZero; ℝ) = 2 ≠ 6`. -/
theorem erratum6_calcEx1NoZero_counterexample :
    DiInf calcEx1NoZero 0 = ⊥ ∧
      Module.finrank ℝ ((DiCplx calcEx1NoZero).chain 0) = 0 ∧
      eSingle (dirPair (0 : Fin 5) 1 (by decide)) (1 : ℝ) ∉ DiInf calcEx1NoZero 1 ∧
      Module.finrank ℝ ((DiCplx calcEx1NoZero).chain 1) = 2 := by
  have hbot0 : DiInf calcEx1NoZero 0 = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; ext e
    change x ∈ DiInf (hyperdigraphOfSeqSet calcEx1NoZeroSeqs) 0 at hx
    rw [mem_digInfSub_zero_iff] at hx
    refine hx e ?_
    rw [eq_vertexCell e, ofFn_vertexCell]
    generalize permCellEquivEmbedding (Fin 5) 0 e 0 = v; fin_cases v <;> decide
  have hdim0 : Module.finrank ℝ ((DiCplx calcEx1NoZero).chain 0) = 0 :=
    Submodule.finrank_eq_zero.mpr (by change DiInf calcEx1NoZero 0 = ⊥; exact hbot0)
  have hnot1 : eSingle (dirPair (0 : Fin 5) 1 (by decide)) (1 : ℝ) ∉ DiInf calcEx1NoZero 1 := by
    change _ ∉ DiInf (hyperdigraphOfSeqSet calcEx1NoZeroSeqs) 1
    rw [mem_digInfSub_succ_iff]
    rintro ⟨_, hdx⟩
    have h0 := hdx (vertexCell 0) (by rw [ofFn_vertexCell]; decide)
    rw [ambientDig_d_zero_apply] at h0
    norm_num [Fin.ext_iff] at h0
  let p1 : Fin 6 → Fin 5 × Fin 5 := ![(0, 1), (1, 4), (0, 2), (2, 4), (0, 3), (3, 4)]
  let c1 : Fin 6 → DirectedHyperedge (Fin 5) 1 := fun i ↦
    dirPair (p1 i).1 (p1 i).2 (by fin_cases i <;> decide)
  have hc1_inj : ∀ i j, c1 i = c1 j → i = j := fun i j h ↦ by
    have hs := congrArg (fun e ↦ List.ofFn (permCellEquivEmbedding (Fin 5) 1 e)) h
    dsimp only [c1] at hs; rw [ofFn_dirPair, ofFn_dirPair] at hs
    clear h; revert i j hs; decide
  have hc1_eq : ∀ i j : Fin 6, c1 i = c1 j ↔ i = j :=
    fun i j ↦ ⟨hc1_inj i j, fun h ↦ h ▸ rfl⟩
  have h1iff (x : (AmbDi (Fin 5)).chain 1) :
      x ∈ DiInf calcEx1NoZero 1 ↔
        (∀ e ∉ Set.range c1, x e = 0) ∧
        x (c1 1) = x (c1 0) ∧ x (c1 3) = x (c1 2) ∧
        x (c1 4) = -(x (c1 0) + x (c1 2)) ∧ x (c1 5) = -(x (c1 0) + x (c1 2)) := by
    change x ∈ DiInf (hyperdigraphOfSeqSet calcEx1NoZeroSeqs) 1 ↔ _
    rw [mem_digInfSub_succ_iff]
    have hmem1 : ∀ e : DirectedHyperedge (Fin 5) 1,
        List.ofFn (permCellEquivEmbedding (Fin 5) 1 e) ∈ calcEx1NoZeroSeqs ↔
          e ∈ Set.range c1 := by
      intro e; rcases eq_dirPair_ex e with ⟨a, b, hab, rfl⟩; rw [ofFn_dirPair]
      constructor
      · intro he
        obtain ⟨i, hi⟩ : ∃ i : Fin 6, p1 i = (a, b) := by
          revert he hab; fin_cases a <;> fin_cases b <;> decide
        exact ⟨i, dirPair_inj.mpr ⟨congrArg Prod.fst hi, congrArg Prod.snd hi⟩⟩
      · rintro ⟨i, hi⟩
        have hl := congrArg (fun d ↦ List.ofFn (permCellEquivEmbedding (Fin 5) 1 d)) hi
        dsimp only [c1] at hl
        rw [ofFn_dirPair, ofFn_dirPair] at hl
        rw [← hl]; fin_cases i <;> decide
    have hno0 : ∀ d : DirectedHyperedge (Fin 5) 0,
        List.ofFn (permCellEquivEmbedding (Fin 5) 0 d) ∉ calcEx1NoZeroSeqs := fun d ↦ by
      rw [eq_vertexCell d, ofFn_vertexCell]
      generalize permCellEquivEmbedding (Fin 5) 0 d 0 = v; fin_cases v <;> decide
    have hdx_val (hx : ∀ e ∉ Set.range c1, x e = 0) (v : Fin 5) :
        ((AmbDi (Fin 5)).d 0 x) (vertexCell v) =
          ∑ i : Fin 6, x (c1 i) *
            ((if (p1 i).2 = v then 1 else 0) - if (p1 i).1 = v then 1 else 0) := by
      have hx_sum : x = ∑ i : Fin 6, x (c1 i) • eSingle (c1 i) (1 : ℝ) := by
        ext e; change x.ofLp e = (∑ i, x (c1 i) • eSingle (c1 i) (1 : ℝ)).ofLp e
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        by_cases he : e ∈ Set.range c1
        · obtain ⟨i, rfl⟩ := he; rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [show c1 i ≠ c1 j from fun h ↦ hji (hc1_inj j i h.symm)]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [hx e he]; symm
          exact Finset.sum_eq_zero fun j _ ↦ by simp [show e ≠ c1 j from fun h ↦ he ⟨j, h.symm⟩]
      conv_lhs => rw [hx_sum]
      rw [map_sum]; change (∑ i : Fin 6, (AmbDi (Fin 5)).d 0 _).ofLp _ = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, ambientDig_d_zero_apply]
    refine ⟨fun ⟨hx, hd⟩ ↦ ?_, fun ⟨hx, h1, h3, h4, h5⟩ ↦ ?_⟩
    · have hsup : ∀ e ∉ Set.range c1, x e = 0 := fun e he ↦ hx e (mt (hmem1 e).mp he)
      have hv0 := hd (vertexCell 0) (hno0 _); have hv1 := hd (vertexCell 1) (hno0 _)
      have hv2 := hd (vertexCell 2) (hno0 _); have hv3 := hd (vertexCell 3) (hno0 _)
      rw [hdx_val hsup, Fin.sum_univ_six] at hv0 hv1 hv2 hv3
      simp only [p1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte] at hv0 hv1 hv2 hv3
      exact ⟨hsup, by linarith, by linarith, by linarith, by linarith⟩
    · refine ⟨fun e he ↦ hx e (mt (hmem1 e).mpr he), fun d _ ↦ ?_⟩
      rw [eq_vertexCell d, hdx_val hx, Fin.sum_univ_six]
      have hv_cases : permCellEquivEmbedding (Fin 5) 0 d 0 = 0 ∨
          permCellEquivEmbedding (Fin 5) 0 d 0 = 1 ∨
          permCellEquivEmbedding (Fin 5) 0 d 0 = 2 ∨
          permCellEquivEmbedding (Fin 5) 0 d 0 = 3 ∨
          permCellEquivEmbedding (Fin 5) 0 d 0 = 4 := by
        generalize permCellEquivEmbedding (Fin 5) 0 d 0 = v; fin_cases v <;> simp
      rcases hv_cases with h | h | h | h | h <;>
        (rw [h]; simp only [p1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.reduceEq, ↓reduceIte]; linarith)
  let v0 : (AmbDi (Fin 5)).chain 1 :=
    eSingle (c1 0) 1 + eSingle (c1 1) 1 - eSingle (c1 4) 1 - eSingle (c1 5) 1
  let v1 : (AmbDi (Fin 5)).chain 1 :=
    eSingle (c1 2) 1 + eSingle (c1 3) 1 - eSingle (c1 4) 1 - eSingle (c1 5) 1
  let φ : (DiCplx calcEx1NoZero).chain 1 →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i ↦ match i with | 0 => x.1 (c1 0) | 1 => x.1 (c1 2)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> rfl }
  let ψ : (Fin 2 → ℝ) →ₗ[ℝ] (DiCplx calcEx1NoZero).chain 1 :=
    { toFun := fun u ↦ ⟨u 0 • v0 + u 1 • v1, (h1iff _).mpr
        ⟨fun e he ↦ by simp [v0, v1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            show ∀ k, e ≠ c1 k from fun k h ↦ he ⟨k, h.symm⟩],
          by simp [v0, v1, hc1_eq], by simp [v0, v1, hc1_eq],
          by simp [v0, v1, hc1_eq]; ring, by simp [v0, v1, hc1_eq]; ring⟩⟩
      map_add' := fun u w ↦ Subtype.ext <| by
        change (u + w) 0 • v0 + (u + w) 1 • v1 = (u 0 • v0 + u 1 • v1) + (w 0 • v0 + w 1 • v1)
        simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun r u ↦ Subtype.ext <| by
        change (r • u) 0 • v0 + (r • u) 1 • v1 = r • (u 0 • v0 + u 1 • v1)
        simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul] }
  let equiv2 : (DiCplx calcEx1NoZero).chain 1 ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearEquiv.ofLinearMap φ ψ
      (LinearMap.ext fun u ↦ by
        ext i; fin_cases i
        · change (u 0 • v0 + u 1 • v1).ofLp (c1 0) = u 0
          simp [v0, v1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hc1_eq]
        · change (u 0 • v0 + u 1 • v1).ofLp (c1 2) = u 1
          simp [v0, v1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hc1_eq])
      (LinearMap.ext fun x ↦ Subtype.ext <| by
        obtain ⟨hsup, h1, h3, h4, h5⟩ := (h1iff x.1).mp x.2
        ext e; change ((x.1 (c1 0) • v0 + x.1 (c1 2) • v1) : (AmbDi (Fin 5)).chain 1).ofLp e = _
        by_cases he : e ∈ Set.range c1
        · obtain ⟨i, rfl⟩ := he
          fin_cases i <;>
            simp [v0, v1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hc1_eq,
              h1, h3, h4, h5] <;> ring
        · change _ = x.1.ofLp e
          rw [hsup e he]
          simp [v0, v1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            show ∀ k, e ≠ c1 k from fun k h ↦ he ⟨k, h.symm⟩])
  have hdim1 : Module.finrank ℝ ((DiCplx calcEx1NoZero).chain 1) = 2 := by
    rw [equiv2.finrank_eq, Module.finrank_fin_fun]
  exact ⟨hbot0, hdim0, hnot1, hdim1⟩

end Erratum6

/-! ### 7. Distance filtration `β_1` typo (`L1500`) and `table:shuffle` dimension typo (`L1268`) -/

section Erratum7

/-- At stages `t = 6` and `t = √53`, and for the `(6, √53)`-persistent Betti number of the
six-vertex distance filtration, `β_1 = 1 ≠ 6` (repairing `L1500`). -/
theorem erratum7_distEx_betti_one :
    hyperdigraphBetti (distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords 6) ℝ 1 = 1 ∧
      hyperdigraphBetti (distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords √53) ℝ 1 =
        1 ∧
      persistentHyperdigraphBetti (distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords)
        (Real.lt_sqrt_of_sq_lt (by norm_num : (6 : ℝ) ^ 2 < 53)).le ℝ 1 = 1 :=
  ⟨distEx_dig_stage_six_betti_spectrum.2.2.2.2.1,
   by simpa using distEx_stage_sqrt53_betti_compare.2.2.2.1 1,
   distEx_persistentBetti_six_sqrt53.2.1⟩

/-- In `shuffleEx4` (`example:example4`), `dim Ω_3 = 0` and `dim Ω_2 = 1`, so `B_3` is a `0 × 1`
empty matrix rather than `6 × 0` as printed in `table:shuffle` (`L1268`). -/
theorem erratum7_table_shuffle_b3_shape :
    Module.finrank ℝ ((DiCplx shuffleEx4).chain 3) = 0 ∧
      Module.finrank ℝ ((DiCplx shuffleEx4).chain 2) = 1 :=
  ⟨shuffleEx4_finrank_chain 3, shuffleEx4_finrank_chain 2⟩

end Erratum7

end Papers.arxiv_2304_00345
