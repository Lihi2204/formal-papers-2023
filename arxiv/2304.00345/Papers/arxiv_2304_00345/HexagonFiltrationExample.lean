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

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2304_00345.FiltrationExamples

import all Papers.arxiv_2304_00345.HyperdigraphMatrixExamples
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Regular Hexagon Distance Filtration Example (`figure:persistence_both_compare`)

Formalization of the second Section 4.3 distance-filtration comparison example from
`arXiv:2304.00345` (`DiHyper_script_v16.tex:1503-1518`, `figure:persistence_both_compare`) under
standard Lean axioms:

1. Regular hexagon coordinates `hexExCoords` of side length `2` in `ℝ²`, realizing pairwise
   distances `2`, `2√3`, and `4`.
2. Filtration stages at `t ∈ {0, 2, 2√3, 4}` (and confirming `t = 2√2` remains at stage `2`) for
   both `distancePersistenceHypergraph hypergraphEx2 hexExCoords` and
   `distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords`.
3. Betti numbers, exact spectra / characteristic polynomials, and smallest positive eigenvalues
   across all four stages (`H_4 = hypergraphEx2`, `H⃗_4 = hyperdigraphEx2`).
4. Undirected and directed spectral comparison theorems between stages `t = 2` and `t = 2√3`,
   showing identical Betti numbers `(2, 0, 0)` / `(2, 1, 0)` while `λ_0, λ_1` (and `dim Ω_2, λ_2`)
   strictly distinguish the two stages.
-/

public section
noncomputable section
namespace Papers.arxiv_2304_00345
open Polynomial
open scoped Hypergraph InnerProductSpace Matrix

local notation "HypCplx" => hypergraphHilbertComplex
local notation "AmbDigCplx" => ambientHyperdigraphHilbertComplex
local notation "DigCplx" => hyperdigraphHilbertComplex
local notation "DigInfSub" => hyperdigraphRealInfSubmodule
local notation "eSingle" => EuclideanSpace.single
local notation "ascEig" => AlgebraicTopology.ascEigenvalue
local notation "leftBMat" => AlgebraicTopology.leftBoundaryMatrix
local notation "hypLap" => hypergraphLaplacian
local notation "isSymHypLap" => isSymmetric_hypergraphLaplacian
local notation "digLap" => hyperdigraphLaplacian
local notation "isSymDigLap" => isSymmetric_hyperdigraphLaplacian
local notation "iCast" => (Int.castRingHom ℝ)
local notation "dEdge" => DirectedHyperedge
local notation "pCell" => permCellEquivEmbedding

/-! ### 1. Local finite-complex and spectral helpers -/

section LocalHelpers
private theorem hx_mem_cell_ofFn {V : Type*} [LinearOrder V] {p : ℕ} (e : dEdge V p) (v : V) :
    v ∈ e.2.1.1 ↔ v ∈ List.ofFn (pCell V p e) := by
  rw [← e.2.image_vertexEmbedding, Finset.mem_image, List.mem_ofFn]
  exact ⟨fun ⟨j, _, hj⟩ ↦ ⟨e.1.symm j, by simpa [permCellEquivEmbedding_apply] using hj⟩,
    fun ⟨i, hi⟩ ↦ ⟨e.1 i, Finset.mem_univ _, hi⟩⟩

private theorem hx_ofFn_cast {m n : ℕ} (h : m = n) {f : Fin m → ℝ} {g : Fin n → ℝ}
    (hf : ∀ k, f k = g (Fin.cast h k)) : List.ofFn f = List.ofFn g :=
  h ▸ congrArg List.ofFn (funext hf)

private theorem hx_eig_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →L[ℝ] E} {hT : T.toLinearMap.IsSymmetric} {l : List ℝ}
    (h : List.ofFn (ascEig T hT) = l) (idx : ℕ) (hk : idx < l.length) :
    ∃ hfin : idx < Module.finrank ℝ E, ascEig T hT ⟨idx, hfin⟩ = l[idx] := by
  have hlen : Module.finrank ℝ E = l.length := by rw [← List.length_ofFn (f := ascEig T hT), h]
  have hg := congrArg (fun m : List ℝ ↦ m[idx]?) h
  rw [List.getElem?_ofFn, dite_eq_left (hlen ▸ hk), List.getElem?_eq_getElem hk] at hg
  exact ⟨hlen ▸ hk, Option.some.inj hg⟩

section FintypeLocalHelpers
variable {V : Type*} [Fintype V] [LinearOrder V]
private abbrev HxDigBasis (H : Hyperdigraph V) (p n : ℕ) (c : Fin n → dEdge V p) :=
  { b : OrthonormalBasis (Fin n) ℝ ((DigCplx H).chain p) //
    ∀ i, ((b i).1 : (AmbDigCplx V).chain p) = eSingle (c i) 1 }

private theorem hx_bot_of_len (S : Finset (List V)) {k m : ℕ} (hlen : ∀ l ∈ S, l.length ≤ k)
    (hm : k < m + 1) : DigInfSub (hyperdigraphOfSeqSet S) m = ⊥ := by
  rw [hyperdigraphRealInfSubmodule_def,
    hyperdigraphInfSubmodule_eq_bot_of_empty _ ℝ (edgesInDegree_empty_of_len S hlen hm),
    Submodule.map_bot]

private theorem hx_betti_bot {H : Hyperdigraph V} {p : ℕ} (hbot : DigInfSub H p = ⊥) :
    hyperdigraphBetti H ℝ p = 0 := by
  have hb : hyperdigraphInfSubmodule H ℝ p = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    have hx' : (AlgebraicTopology.finsuppEquivEuclideanSpace (dEdge V p)) x ∈ DigInfSub H p :=
      Submodule.mem_map_of_mem hx
    rw [hbot, Submodule.mem_bot] at hx'
    exact (AlgebraicTopology.finsuppEquivEuclideanSpace (dEdge V p)).injective
      (hx'.trans (map_zero _).symm)
  have : Subsingleton (HyperdigraphEmbeddedHomology H ℝ p) :=
    subsingleton_infHomology_of_bot _ (seqBoundary V ℝ) (seqBoundary_comp_seqBoundary V ℝ) hb
  exact Module.finrank_zero_of_subsingleton

private theorem hx_spec_real (H : Hyperdigraph V) (p n : ℕ)
    (b : OrthonormalBasis (Fin n) ℝ ((DigCplx H).chain p)) {M : Matrix (Fin n) (Fin n) ℝ}
    (hMat : (digLap H p).toLinearMap.toMatrix b.toBasis b.toBasis = M) (v : Fin n → Fin n → ℝ)
    (hv_nz : ∀ i, ∃ k, v i k ≠ 0) (hv_orth : ∀ i j, i < j → dotProduct (v i) (v j) = 0)
    {μd μa : Fin n → ℝ} (hμ : ∀ i : Fin (n - 1), μd ⟨i.1 + 1, by omega⟩ ≤ μd ⟨i.1, by omega⟩)
    (hrev : ∀ i, μa i = μd i.rev) (heig : ∀ i, M *ᵥ v i = μd i • v i) (c : ℕ)
    (hcard : Finset.card (Finset.univ.filter fun i : Fin n ↦ μa i = 0) = c) :
    List.ofFn (ascEig (digLap H p) (isSymDigLap H p)) = List.ofFn μa ∧
      hyperdigraphBetti H ℝ p = c :=
  have hM : M.IsHermitian := (show (AlgebraicTopology.persistentLaplacian
      (AlgebraicTopology.IsometricChainHom.id (DigCplx H)) p).toLinearMap.toMatrix b.toBasis
      b.toBasis = M by rw [← AlgebraicTopology.FiniteHilbertComplex.hodgeLaplacian_def,
      ← hyperdigraphLaplacian_def]; exact hMat) ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ p b
  have hanti : Antitone μd := match n with | 0 => fun i ↦ Fin.elim0 i | _ + 1 => antitone_finSucc hμ
  have h := digSpectral_betti_of_orthogonal_eigs H p n b hMat hM v
    (fun i h0 ↦ let ⟨k, hk⟩ := hv_nz i; hk (congrFun h0 k)) hv_orth hanti hrev heig c hcard
  ⟨hx_ofFn_cast ((Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin n)) h.2.1,
    h.2.2.1⟩

private def hx_seq_b0 (S : Finset (List V)) {n0 : ℕ} (verts : Fin n0 → V)
    (hinj : Function.Injective verts) (hmem : ∀ v : V, [v] ∈ S ↔ v ∈ Set.range verts) :
    HxDigBasis (hyperdigraphOfSeqSet S) 0 n0 (fun i ↦ vertexCell (verts i)) :=
  ⟨stdDigSubmoduleOrthonormalBasis (hyperdigraphOfSeqSet S) 0 (fun i ↦ vertexCell (verts i))
    (fun _ _ h ↦ hinj (vertexCell_injective h)) fun x ↦ (mem_digInfSub_zero_iff S x).trans <| by
      have hm (e : dEdge V 0) : List.ofFn (pCell V 0 e) ∈ S ↔ e ∈ Set.range (vertexCell ∘ verts) :=
        by rw [eq_vertexCell e, ofFn_vertexCell, hmem]
           exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg vertexCell hi⟩,
             fun ⟨i, h⟩ ↦ ⟨i, vertexCell_injective h⟩⟩
      exact ⟨fun h e he ↦ h e (mt (hm e).mp he), fun h e he ↦ h e (mt (hm e).mpr he)⟩,
   fun _ ↦ coe_stdDigSubmoduleOrthonormalBasis _⟩

private def hx_seq_b1 (S : Finset (List V)) {n1 : ℕ} (pairs : Fin n1 → V × V)
    (hp : ∀ i, (pairs i).1 ≠ (pairs i).2) (hinj : Function.Injective pairs)
    (h0 : ∀ i, [(pairs i).1] ∈ S ∧ [(pairs i).2] ∈ S) (hE : ∀ i, [(pairs i).1, (pairs i).2] ∈ S)
    (hdrop : ∀ x ∈ DigInfSub (hyperdigraphOfSeqSet S) 1, ∀ e : dEdge V 1,
      List.ofFn (pCell V 1 e) ∈ S → e ∉ Set.range (fun i ↦ dirPair (pairs i).1 (pairs i).2 (hp i)) →
      x e = 0) :
    HxDigBasis (hyperdigraphOfSeqSet S) 1 n1 (fun i ↦ dirPair (pairs i).1 (pairs i).2 (hp i)) :=
  let c1 : Fin n1 → dEdge V 1 := fun i ↦ dirPair (pairs i).1 (pairs i).2 (hp i)
  have hj1 : ∀ i j, c1 i = c1 j → i = j :=
    fun _ _ h ↦ let ⟨h1, h2⟩ := dirPair_inj.mp h; hinj (Prod.ext h1 h2)
  ⟨stdDigSubmoduleOrthonormalBasis (hyperdigraphOfSeqSet S) 1 c1 hj1 fun x ↦
    ⟨fun hx e he ↦ if hm : List.ofFn (pCell V 1 e) ∈ S
        then hdrop x hx e hm he else ((mem_digInfSub_succ_iff S 0 x).mp hx).1 e hm,
     fun hx ↦ mem_digInfSub_of_faces c1 hj1
       (fun i ↦ by dsimp only [c1]; rw [ofFn_dirPair]; exact hE i)
       (fun i j ↦ by
         rw [eq_vertexCell (seqFace 0 j _), ofFn_vertexCell, permCellEquivEmbedding_seqFace,
           Function.Embedding.trans_apply, Fin.succAboveEmb_apply, permCell_dirPair]
         fin_cases j; exacts [(h0 i).2, (h0 i).1]) hx⟩,
   fun _ ↦ coe_stdDigSubmoduleOrthonormalBasis _⟩

private theorem hx_bmat_int {H : Hyperdigraph V} {p n0 n1 : ℕ}
    {c0 : Fin n0 → dEdge V p} {c1 : Fin n1 → dEdge V (p + 1)}
    (b0 : HxDigBasis H p n0 c0) (b1 : HxDigBasis H (p + 1) n1 c1) (B : Matrix (Fin n1) (Fin n0) ℤ)
    (hE : ∀ i k, ((AmbDigCplx V).d p (eSingle (c1 i) 1)) (c0 k) = (B i k : ℝ)) :
    leftBMat ((DigCplx H).d p) b1.1 b0.1 = B.map iCast := by
  ext i k; rw [AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbDigCplx V).d p (b1.1 i).1, (b0.1 k).1⟫_ℝ = _
  rw [b1.2 i, b0.2 k, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
  simpa only [Matrix.map_apply, Int.coe_castRingHom] using hE i k

private theorem hx_laps01_of_int {H : Hyperdigraph V} {n0 n1 : ℕ} {verts : Fin n0 → V}
    {pairs : Fin n1 → V × V} {hp : ∀ i, (pairs i).1 ≠ (pairs i).2}
    (b0 : HxDigBasis H 0 n0 (fun i ↦ vertexCell (verts i)))
    (b1 : HxDigBasis H 1 n1 (fun i ↦ dirPair (pairs i).1 (pairs i).2 (hp i)))
    (hbot2 : DigInfSub H 2 = ⊥) (B1 : Matrix (Fin n1) (Fin n0) ℤ)
    (hE1 : ∀ i k, (if (pairs i).2 = verts k then (1 : ℤ) else 0) -
      (if (pairs i).1 = verts k then 1 else 0) = B1 i k) :
    (digLap H 0).toLinearMap.toMatrix b0.1.toBasis b0.1.toBasis = (B1ᵀ * B1).map iCast ∧
    (digLap H 1).toLinearMap.toMatrix b1.1.toBasis b1.1.toBasis = (B1 * B1ᵀ).map iCast := by
  have hB1 := hx_bmat_int b0 b1 B1 fun i k ↦ by
    rw [ambientDig_d_zero_apply]; simpa using congrArg (Int.cast : ℤ → ℝ) (hE1 i k)
  have he : leftBMat ((DigCplx H).d 1) (emptyDigBasis H 2 hbot2) b1.1 = 0 :=
    by ext i; exact Fin.elim0 i
  exact ⟨by rw [toMatrix_hyperdigraphLaplacian_zero H b0.1 b1.1, hB1, ← Matrix.transpose_map,
      ← Matrix.map_mul],
    by rw [toMatrix_hyperdigraphLaplacian_succ H 0 b0.1 b1.1 (emptyDigBasis H 2 hbot2),
      hB1, he, Matrix.transpose_zero, Matrix.mul_zero, zero_add, ← Matrix.transpose_map,
      ← Matrix.map_mul]⟩

private theorem hx_hyp_eq_dig_of_sorted {E : Finset (Finset V)} {S : Finset (List V)}
    (h : (∀ l ∈ S, l.Pairwise (· < ·)) ∧ (∀ l ∈ S, l ≠ [] ∧ l.Nodup) ∧
      (∀ l ∈ S, l.toFinset ∈ E) ∧ (∀ t ∈ E, ∃ l ∈ S, l.toFinset = t)) :
    (∀ p, List.ofFn (ascEig (hypLap (hypOfFinsets E) p) (isSymHypLap _ p)) =
      List.ofFn (ascEig (digLap (hyperdigraphOfSeqSet S) p) (isSymDigLap _ p))) ∧
    (∀ p, hypergraphBetti (hypOfFinsets E) ℝ p =
      hyperdigraphBetti (hyperdigraphOfSeqSet S) ℝ p) := by
  let H := hyperdigraphOfSeqSet S
  have hU : H.IsUndirected := fun _ e he ↦ by
    have hsm : StrictMono e.1 := fun i j hij ↦ e.2.strictMono_vertexEmbedding.lt_iff_lt.mp <| by
      have hp := List.pairwise_iff_getElem.mp (h.1 _ he) (i := i.1) (j := j.1)
        (by rw [List.length_ofFn]; exact i.isLt) (by rw [List.length_ofFn]; exact j.isLt) hij
      rw [List.getElem_ofFn, List.getElem_ofFn] at hp
      simpa only [permCellEquivEmbedding_apply] using hp
    exact Equiv.ext <| congrFun <| (hsm.range_inj_of_wellFoundedLT strictMono_id).mp <|
      Set.ext fun x ↦ ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ ⟨e.1.symm x, e.1.apply_symm_apply x⟩⟩
  have hred : reducedHypergraph H = hypOfFinsets E := by
    ext s; · rw [reducedHypergraph_vertexSet]; rfl
    rw [mem_reducedHypergraph_edgeSet_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨n, σ, c, hc, rfl⟩
      have hcs : c.1.1 = (List.ofFn (pCell V n (σ, c))).toFinset :=
        Finset.ext fun v ↦ (hx_mem_cell_ofFn (σ, c) v).trans List.mem_toFinset.symm
      exact hcs ▸ (mem_hypOfFinsets_edgeSet E _).mpr (h.2.2.1 _ hc)
    · rintro ⟨t, htE, rfl⟩; obtain ⟨l, hlS, rfl⟩ := h.2.2.2 t htE
      obtain ⟨hne, hnd⟩ := h.2.1 l hlS
      let pe := (directedHyperedgeEquivSeq V).symm ⟨l, hne, hnd⟩
      have hl : List.ofFn (pCell V pe.1 pe.2) = l :=
        (directedHyperedgeEquivSeq_apply_val pe.2).symm.trans
          (congrArg Subtype.val ((directedHyperedgeEquivSeq V).apply_symm_apply ⟨l, hne, hnd⟩))
      refine ⟨pe.1, pe.2.1, pe.2.2, ?_, ?_⟩
      · change List.ofFn (pCell V pe.1 pe.2) ∈ S; rwa [hl]
      · congr 1; ext v; exact (hx_mem_cell_ofFn pe.2 v).trans (by rw [hl, List.mem_toFinset])
  have hS : ∀ p, List.ofFn (ascEig (hypLap (hypOfFinsets E) p) (isSymHypLap _ p)) =
      List.ofFn (ascEig (digLap H p) (isSymDigLap H p)) := fun p ↦ by
    let P : PersistenceHyperdigraph V := ⟨fun _ ↦ H, fun _ _ _ ↦ le_rfl⟩
    have hP : P.IsUndirected := fun _ ↦ hU
    have hfin : Module.finrank ℝ ((DigCplx H).chain p) =
        Module.finrank ℝ ((HypCplx (hypOfFinsets E)).chain p) := by
      rw [← hred]; exact (undirectedHyperdigraphHilbertChainEquiv (hP 0) p).toLinearEquiv.finrank_eq
    refine (hx_ofFn_cast hfin fun k ↦ ?_).symm
    have heig (E' : Type _) [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
        [FiniteDimensional ℝ E'] {T₁ T₂ : E' →L[ℝ] E'} (h₁ : T₁.toLinearMap.IsSymmetric)
        (h₂ : T₂.toLinearMap.IsSymmetric) (he : T₁ = T₂) : ascEig T₁ h₁ = ascEig T₂ h₂ :=
      by subst he; rfl
    have h1 : ascEig (digLap H p) (isSymDigLap H p) k =
        ascEig (persistentHyperdigraphLaplacian P (le_refl (0 : ℝ)) p)
          (isSymmetric_persistentHyperdigraphLaplacian P (le_refl (0 : ℝ)) p) k :=
      congrFun (heig ((DigCplx H).chain p) (isSymDigLap H p)
        (isSymmetric_persistentHyperdigraphLaplacian P (le_refl (0 : ℝ)) p)
        (persistentHyperdigraphLaplacian_refl P 0 p).symm) k
    have h2 : ∀ hfin' : Module.finrank ℝ ((DigCplx H).chain p) =
          Module.finrank ℝ ((HypCplx (reducedHypergraph H)).chain p),
        ascEig (persistentHypergraphLaplacian P.toPersistenceHypergraph (le_refl (0 : ℝ)) p)
          (isSymmetric_persistentHypergraphLaplacian P.toPersistenceHypergraph
            (le_refl (0 : ℝ)) p) (k.cast hfin') =
        ascEig (hypLap (hypOfFinsets E) p) (isSymHypLap (hypOfFinsets E) p) (k.cast hfin) := by
      intro hfin'
      have hconst : P.toPersistenceHypergraph =
          ⟨fun _ ↦ hypOfFinsets E, fun _ _ _ ↦ (_root_.Hypergraph.isSubhypergraph_iff).mpr
            ⟨Set.Subset.rfl, Set.Subset.rfl⟩⟩ :=
        PersistenceHypergraph.ext (funext fun _ ↦ hred)
      have hid : (⟨fun _ ↦ hypOfFinsets E, fun _ _ _ ↦ (_root_.Hypergraph.isSubhypergraph_iff).mpr
            ⟨Set.Subset.rfl, Set.Subset.rfl⟩⟩ :
          PersistenceHypergraph V).inclusionChainHom (le_refl (0 : ℝ)) =
          AlgebraicTopology.IsometricChainHom.id _ := by ext n x; exact Subtype.ext rfl
      have hcast : ∀ {Q₁ Q₂ : PersistenceHypergraph V} (hQ : Q₁ = Q₂)
          (hm₁ : Module.finrank ℝ ((DigCplx H).chain p) =
            Module.finrank ℝ ((HypCplx (Q₁ 0)).chain p))
          (hm₂ : Module.finrank ℝ ((DigCplx H).chain p) =
            Module.finrank ℝ ((HypCplx (Q₂ 0)).chain p)),
          ascEig (persistentHypergraphLaplacian Q₁ (le_refl (0 : ℝ)) p)
            (isSymmetric_persistentHypergraphLaplacian Q₁ (le_refl (0 : ℝ)) p) (k.cast hm₁) =
          ascEig (persistentHypergraphLaplacian Q₂ (le_refl (0 : ℝ)) p)
            (isSymmetric_persistentHypergraphLaplacian Q₂ (le_refl (0 : ℝ)) p) (k.cast hm₂) :=
        fun hQ _ _ ↦ by subst hQ; rfl
      refine (hcast hconst hfin' hfin).trans (congrFun (heig _ _ _ ?_) _)
      change AlgebraicTopology.persistentLaplacian _ p = (HypCplx _).hodgeLaplacian p
      rw [hid, ← AlgebraicTopology.FiniteHilbertComplex.hodgeLaplacian_def]
    exact h1.trans ((ascEigenvalue_persistentHyperdigraphLaplacian_eq_reduced_of_isUndirected
      hP (le_refl (0 : ℝ)) p k).trans (h2 _))
  exact ⟨hS, fun p ↦ hred ▸ (hyperdigraphBetti_eq_reducedHypergraph_of_isUndirected hU ℝ p).symm⟩
end FintypeLocalHelpers
end LocalHelpers

/-! ### 2. Regular hexagon coordinates, distances, and filtration stages -/

section HexagonGeometry
/-- Regular hexagon coordinates `v₀, …, v₅ ∈ ℝ²` of side length `2`
(`figure:persistence_both_compare`). -/
@[expose] def hexExCoords : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 2]
  | 1 => WithLp.toLp 2 ![√3, 1]
  | 2 => WithLp.toLp 2 ![√3, -1]
  | 3 => WithLp.toLp 2 ![0, -2]
  | 4 => WithLp.toLp 2 ![-√3, -1]
  | 5 => WithLp.toLp 2 ![-√3, 1]

/-- Undirected hyperedges of stage `H_2` (`t = 2`). -/
@[expose] def hexHypStage1Edges : Finset (Finset (Fin 6)) :=
  {{1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {3, 4}}

/-- Directed sequences of stage `H⃗_2` (`t = 2`). -/
@[expose] def hexDigStage1Seqs : Finset (List (Fin 6)) :=
  {[1], [2], [3], [4], [5], [0, 1], [1, 2], [2, 1], [2, 3], [3, 4]}

/-- Exact Euclidean pairwise distances realized by the regular hexagon `hexExCoords`:
side length `2`, next-nearest `2√3`, and opposite diameter `4`. -/
theorem hexEx_distances :
    (dist (hexExCoords 0) (hexExCoords 1) = 2 ∧ dist (hexExCoords 1) (hexExCoords 2) = 2 ∧
      dist (hexExCoords 2) (hexExCoords 3) = 2 ∧ dist (hexExCoords 3) (hexExCoords 4) = 2 ∧
      dist (hexExCoords 4) (hexExCoords 5) = 2 ∧ dist (hexExCoords 0) (hexExCoords 5) = 2) ∧
    (dist (hexExCoords 0) (hexExCoords 2) = 2 * √3 ∧
      dist (hexExCoords 2) (hexExCoords 4) = 2 * √3 ∧
      dist (hexExCoords 0) (hexExCoords 4) = 2 * √3 ∧
      dist (hexExCoords 1) (hexExCoords 3) = 2 * √3 ∧
      dist (hexExCoords 3) (hexExCoords 5) = 2 * √3 ∧
      dist (hexExCoords 1) (hexExCoords 5) = 2 * √3) ∧
    (dist (hexExCoords 0) (hexExCoords 3) = 4 ∧ dist (hexExCoords 1) (hexExCoords 4) = 4 ∧
      dist (hexExCoords 2) (hexExCoords 5) = 4) := by
  have hs3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdsq (i j : Fin 6) : dist (hexExCoords i) (hexExCoords j) ^ 2 =
      (hexExCoords i 0 - hexExCoords j 0) ^ 2 + (hexExCoords i 1 - hexExCoords j 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]
  have hd_eq {i j : Fin 6} {r : ℝ} (hr : 0 ≤ r)
      (h : (hexExCoords i 0 - hexExCoords j 0) ^ 2 +
        (hexExCoords i 1 - hexExCoords j 1) ^ 2 = r ^ 2) :
      dist (hexExCoords i) (hexExCoords j) = r := by
    rw [← Real.sqrt_sq dist_nonneg, hdsq, h, Real.sqrt_sq hr]
  have hr2 : (2 * √3) ^ 2 = 12 := by ring_nf; linarith [hs3]
  refine ⟨⟨hd_eq (by positivity) ?_, hd_eq (by positivity) ?_, hd_eq (by positivity) ?_,
      hd_eq (by positivity) ?_, hd_eq (by positivity) ?_, hd_eq (by positivity) ?_⟩,
    ⟨hd_eq (by positivity) ?_, hd_eq (by positivity) ?_, hd_eq (by positivity) ?_,
      hd_eq (by positivity) ?_, hd_eq (by positivity) ?_, hd_eq (by positivity) ?_⟩,
    ⟨hd_eq (by positivity) ?_, hd_eq (by positivity) ?_, hd_eq (by positivity) ?_⟩⟩ <;>
    first | (simp [hexExCoords]; ring_nf; done)
          | (simp [hexExCoords]; ring_nf; linarith [hs3, hr2])

private def hexExThresh : Fin 5 → ℝ := ![0, 2, 2 * √2, 2 * √3, 4]
private def hexHypStageEdges : Fin 5 → Finset (Finset (Fin 6)) :=
  ![distHypStage0Edges, hexHypStage1Edges, hexHypStage1Edges, distHypStage3Edges, ex2Edges]
private def hexDigStageSeqs : Fin 5 → Finset (List (Fin 6)) :=
  ![distDigStage0Seqs, hexDigStage1Seqs, hexDigStage1Seqs, distDigStage3Seqs, ex2DigSeqs]

private theorem hexEx_finset_le_iff (k : Fin 5) {s : Finset (Fin 6)} (hs : s ∈ ex2Edges) :
    (∀ u ∈ s, ∀ v ∈ s, dist (hexExCoords u) (hexExCoords v) ≤ hexExThresh k) ↔
      s ∈ hexHypStageEdges k := by
  obtain ⟨⟨d01, d12, d23, d34, _, d05⟩, ⟨d02, d24, _, _, _, d15⟩, ⟨_, d14, d25⟩⟩ :=
    hexEx_distances
  have h2_22 : (2 : ℝ) < 2 * √2 := by
    have : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  have h22_23 : (2 * √2 : ℝ) < 2 * √3 := by
    have : √2 < √3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num); linarith
  have h23_4 : (2 * √3 : ℝ) < 4 := by
    have : √3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); linarith
  have ht0 : 0 ≤ hexExThresh k := by fin_cases k <;> dsimp [hexExThresh] <;> positivity
  have hs223 := (h2_22.trans h22_23).le
  have hs24 := hs223.trans h23_4.le
  have dt {a b c : Fin 6} {r : ℝ} (hab : dist (hexExCoords a) (hexExCoords b) ≤ r)
      (hac : dist (hexExCoords a) (hexExCoords c) ≤ r)
      (hbc : dist (hexExCoords b) (hexExCoords c) ≤ r)
      (hm : dist (hexExCoords a) (hexExCoords c) = r ∨
        dist (hexExCoords b) (hexExCoords c) = r) :
      (∀ u ∈ ({a, b, c} : Finset (Fin 6)), ∀ v ∈ ({a, b, c} : Finset (Fin 6)),
        dist (hexExCoords u) (hexExCoords v) ≤ hexExThresh k) ↔ r ≤ hexExThresh k :=
    ⟨fun h ↦ hm.elim (fun e ↦ e ▸ h a (by simp) c (by simp))
        (fun e ↦ e ▸ h b (by simp) c (by simp)), fun h u hu v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | simp [ht0] | exact hab.trans h | exact hac.trans h | exact hbc.trans h |
          (rw [dist_comm]; exact hab.trans h) | (rw [dist_comm]; exact hac.trans h) |
          (rw [dist_comm]; exact hbc.trans h)⟩
  have dp {a b : Fin 6} {r : ℝ} (hd : dist (hexExCoords a) (hexExCoords b) = r) :
      (∀ u ∈ ({a, b} : Finset (Fin 6)), ∀ v ∈ ({a, b} : Finset (Fin 6)),
        dist (hexExCoords u) (hexExCoords v) ≤ hexExThresh k) ↔ r ≤ hexExThresh k := by
    simpa [Finset.pair_comm, Finset.insert_eq_self] using
      dt (a := a) (b := a) (c := b) (by simp [← hd]) hd.le hd.le (Or.inl hd)
  have sg {v : Fin 6} (hv : ({v} : Finset (Fin 6)) ∈ hexHypStageEdges k) :
      (∀ x ∈ ({v} : Finset (Fin 6)), ∀ y ∈ ({v} : Finset (Fin 6)),
        dist (hexExCoords x) (hexExCoords y) ≤ hexExThresh k) ↔
        ({v} : Finset (Fin 6)) ∈ hexHypStageEdges k :=
    ⟨fun _ ↦ hv, fun _ x hx y hy ↦ by
      simp only [Finset.mem_singleton] at hx hy; subst hx; subst hy; simp [ht0]⟩
  have hb2 : (2 : ℝ) ≤ hexExThresh k ↔ 1 ≤ k.1 := by
    fin_cases k <;> simp [hexExThresh, h2_22.le, hs223, hs24]
  have hb23 : (2 * √3 : ℝ) ≤ hexExThresh k ↔ 3 ≤ k.1 := by
    fin_cases k <;> simp [hexExThresh, h22_23.not_ge, h23_4.le]
  have hb4 : (4 : ℝ) ≤ hexExThresh k ↔ 4 ≤ k.1 := by
    fin_cases k
    · simp [hexExThresh]
    · simp only [hexExThresh, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero, Nat.reduceLeDiff, iff_false, not_le]; norm_num
    · simp only [hexExThresh, Fin.reduceFinMk, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Nat.reduceLeDiff, iff_false, not_le]
      exact h22_23.trans h23_4
    · simp [hexExThresh, h23_4.not_ge]
    · simp [hexExThresh]
  fin_cases hs
  · exact sg (by fin_cases k <;> decide)
  · exact sg (by fin_cases k <;> decide)
  · exact sg (by fin_cases k <;> decide)
  · exact sg (by fin_cases k <;> decide)
  · exact sg (by fin_cases k <;> decide)
  · exact (dp d01).trans (hb2.trans (by fin_cases k <;> decide))
  · exact (dp d12).trans (hb2.trans (by fin_cases k <;> decide))
  · exact (dp d14).trans (hb4.trans (by fin_cases k <;> decide))
  · exact (dp d23).trans (hb2.trans (by fin_cases k <;> decide))
  · exact (dp d24).trans (hb23.trans (by fin_cases k <;> decide))
  · exact (dp d25).trans (hb4.trans (by fin_cases k <;> decide))
  · exact (dp d34).trans (hb2.trans (by fin_cases k <;> decide))
  · exact (dt (d01.le.trans hs223) d02.le (d12.le.trans hs223) (Or.inl d02)).trans
      (hb23.trans (by fin_cases k <;> decide))
  · exact (dt (d01.le.trans hs223) (d05.le.trans hs223) d15.le (Or.inr d15)).trans
      (hb23.trans (by fin_cases k <;> decide))
  · exact (dt (d12.le.trans hs24) d14.le (d24.le.trans h23_4.le) (Or.inl d14)).trans
      (hb4.trans (by fin_cases k <;> decide))
  · exact (dt (d23.le.trans hs223) d24.le (d34.le.trans hs223) (Or.inl d24)).trans
      (hb23.trans (by fin_cases k <;> decide))

private theorem hexHypStage_of_fin5 (k : Fin 5) :
    distancePersistenceHypergraph hypergraphEx2 hexExCoords (hexExThresh k) =
      hypOfFinsets (hexHypStageEdges k) := by
  have hsub : hexHypStageEdges k ⊆ ex2Edges := by fin_cases k <;> decide
  ext s; · rw [distancePersistenceHypergraph_apply, distanceHypergraph_vertexSet,
    hypergraphEx2_vertexSet]; rfl
  rw [distancePersistenceHypergraph_apply, mem_distanceHypergraph_edgeSet,
    ← (Set.finite_univ.subset (Set.subset_univ s)).coe_toFinset, mem_hypergraphEx2_edgeSet,
    mem_hypOfFinsets_edgeSet]
  exact ⟨fun ⟨hs, hle⟩ ↦ (hexEx_finset_le_iff k hs).mp hle,
    fun hsE ↦ ⟨hsub hsE, (hexEx_finset_le_iff k (hsub hsE)).mpr hsE⟩⟩

private theorem hexDigStage_of_fin5 (k : Fin 5) :
    distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords (hexExThresh k) =
      hyperdigraphOfSeqSet (hexDigStageSeqs k) := by
  have hsub : hexDigStageSeqs k ⊆ ex2DigSeqs := by fin_cases k <;> decide
  have hSE : ∀ l ∈ ex2DigSeqs, l ∈ hexDigStageSeqs k ↔ l.toFinset ∈ hexHypStageEdges k :=
    by fin_cases k <;> decide
  ext ⟨p, e⟩; rw [distancePersistenceHyperdigraph_apply, mem_sublevelHyperdigraph_edgeSet]
  change (List.ofFn (pCell (Fin 6) p e) ∈ ex2DigSeqs ∧
    edgeMaxPairwiseDist hexExCoords ⟨p, e⟩ ≤ hexExThresh k) ↔
    List.ofFn (pCell (Fin 6) p e) ∈ hexDigStageSeqs k
  have hcs : e.2.1.1 = (List.ofFn (pCell (Fin 6) p e)).toFinset :=
    Finset.ext fun v ↦ (hx_mem_cell_ofFn e v).trans List.mem_toFinset.symm
  have hle (hm : List.ofFn (pCell (Fin 6) p e) ∈ ex2DigSeqs) :
      edgeMaxPairwiseDist hexExCoords ⟨p, e⟩ ≤ hexExThresh k ↔
        List.ofFn (pCell (Fin 6) p e) ∈ hexDigStageSeqs k := by
    have hsE : e.2.1.1 ∈ ex2Edges :=
      hcs ▸ (by decide : ∀ l ∈ ex2DigSeqs, l.toFinset ∈ ex2Edges) _ hm
    rw [edgeMaxPairwiseDist_le_iff_mem_cell, hSE _ hm, ← hcs]; exact hexEx_finset_le_iff k hsE
  exact ⟨fun ⟨hm, hle'⟩ ↦ (hle hm).mp hle', fun hmS ↦ ⟨hsub hmS, (hle (hsub hmS)).mpr hmS⟩⟩

/-- Stage `H_1` (`t = 0`) of `distancePersistenceHypergraph hypergraphEx2 hexExCoords`. -/
theorem hexEx_hyp_stage_zero : distancePersistenceHypergraph hypergraphEx2 hexExCoords 0 =
    hypOfFinsets distHypStage0Edges := hexHypStage_of_fin5 0
/-- Stage `H_2` (`t = 2`) of `distancePersistenceHypergraph hypergraphEx2 hexExCoords`. -/
theorem hexEx_hyp_stage_two : distancePersistenceHypergraph hypergraphEx2 hexExCoords 2 =
    hypOfFinsets hexHypStage1Edges := hexHypStage_of_fin5 1
/-- At `t = 2√2` (`< 2√3`), the undirected hexagon filtration is still at stage `H_2`. -/
theorem hexEx_hyp_stage_twoSqrt2 :
    distancePersistenceHypergraph hypergraphEx2 hexExCoords (2 * √2) =
      hypOfFinsets hexHypStage1Edges := hexHypStage_of_fin5 2
/-- Stage `H_3` (`t = 2√3`) of `distancePersistenceHypergraph hypergraphEx2 hexExCoords`. -/
theorem hexEx_hyp_stage_twoSqrt3 :
    distancePersistenceHypergraph hypergraphEx2 hexExCoords (2 * √3) =
      hypOfFinsets distHypStage3Edges := hexHypStage_of_fin5 3
/-- Stage `H_4` (`t = 4`) of `distancePersistenceHypergraph hypergraphEx2 hexExCoords` equals
`hypergraphEx2`. -/
theorem hexEx_hyp_stage_four :
    distancePersistenceHypergraph hypergraphEx2 hexExCoords 4 = hypergraphEx2 := by
  rw [show distancePersistenceHypergraph hypergraphEx2 hexExCoords 4 = hypOfFinsets ex2Edges
    from hexHypStage_of_fin5 4]
  ext s; · rw [hypergraphEx2_vertexSet]; rfl
  rw [← (Set.finite_univ.subset (Set.subset_univ s)).coe_toFinset, mem_hypOfFinsets_edgeSet,
    mem_hypergraphEx2_edgeSet]

/-- Stage `H⃗_1` (`t = 0`) of `distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords`. -/
theorem hexEx_dig_stage_zero : distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords 0 =
    hyperdigraphOfSeqSet distDigStage0Seqs := hexDigStage_of_fin5 0
/-- Stage `H⃗_2` (`t = 2`) of `distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords`. -/
theorem hexEx_dig_stage_two : distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords 2 =
    hyperdigraphOfSeqSet hexDigStage1Seqs := hexDigStage_of_fin5 1
/-- At `t = 2√2` (`< 2√3`), the directed hexagon filtration is still at stage `H⃗_2`. -/
theorem hexEx_dig_stage_twoSqrt2 :
    distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords (2 * √2) =
      hyperdigraphOfSeqSet hexDigStage1Seqs := hexDigStage_of_fin5 2
/-- Stage `H⃗_3` (`t = 2√3`) of `distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords`. -/
theorem hexEx_dig_stage_twoSqrt3 :
    distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords (2 * √3) =
      hyperdigraphOfSeqSet distDigStage3Seqs := hexDigStage_of_fin5 3
/-- Stage `H⃗_4` (`t = 4`) of `distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords` equals
`hyperdigraphEx2`. -/
theorem hexEx_dig_stage_four :
    distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords 4 = hyperdigraphEx2 :=
  hexDigStage_of_fin5 4
end HexagonGeometry

/-! ### 3. Betti numbers and Laplacian spectra across all 4 stages -/

section HexagonBettiSpectra
private def hxV : Fin 5 → Fin 6 := ![1, 2, 3, 4, 5]
private theorem hxV_inj : Function.Injective hxV :=
  fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [hxV]
private theorem hxV_mem {S : Finset (List (Fin 6))} (h0 : ∀ v : Fin 6, [v] ∈ S ↔ v ≠ 0)
    (v : Fin 6) : [v] ∈ S ↔ v ∈ Set.range hxV :=
  (h0 v).trans <| by fin_cases v <;> simp [hxV]

private theorem hx_drop01 {S : Finset (List (Fin 6))} {n1 : ℕ} (pairs : Fin n1 → Fin 6 × Fin 6)
    (hp : ∀ i, (pairs i).1 ≠ (pairs i).2) (h0 : [0] ∉ S)
    (hno0 : ∀ i, (pairs i).1 ≠ 0 ∧ (pairs i).2 ≠ 0)
    (hmem1 : ∀ l ∈ S, l.length = 2 →
      l = [0, 1] ∨ l ∈ List.ofFn fun i ↦ [(pairs i).1, (pairs i).2])
    {x : (AmbDigCplx (Fin 6)).chain 1} (hx : x ∈ DigInfSub (hyperdigraphOfSeqSet S) 1)
    {e : dEdge (Fin 6) 1} (hm : List.ofFn (pCell (Fin 6) 1 e) ∈ S)
    (he : e ∉ Set.range (fun i ↦ dirPair (pairs i).1 (pairs i).2 (hp i))) : x e = 0 := by
  rcases hmem1 _ hm (by simp) with h01 | hl
  · refine (dirPair_eq_of_ofFn (by decide) h01) ▸ dirCoord_eq_zero_of_unique_coboundary hx
      (dirPair 0 1 (by decide)) (vertexCell 0) (by rw [ofFn_vertexCell]; exact h0)
      (fun e' he'E ⟨j, hj⟩ ↦ ?_) (by rw [ambientDig_d_zero_apply]; norm_num [Fin.ext_iff])
    refine dirPair_eq_of_ofFn (by decide) ((hmem1 _ he'E (by simp)).resolve_right fun hm' ↦ ?_)
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm'
    have hc := congrArg (fun d ↦ pCell (Fin 6) 0 d 0) hj
    rw [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply, Fin.succAboveEmb_apply,
      permCellEquivEmbedding_vertexCell] at hc
    have hm0 : (0 : Fin 6) ∈ List.ofFn (pCell (Fin 6) 1 e') :=
      hc ▸ List.mem_ofFn.mpr ⟨j.succAbove 0, rfl⟩
    rw [← hi] at hm0; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm0
    exact hm0.elim (fun h ↦ (hno0 i).1 h.symm) (fun h ↦ (hno0 i).2 h.symm)
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hl
    exact absurd ⟨i, (dirPair_eq_of_ofFn (hp i) hi.symm).symm⟩ he

/-- Stage `H_1` (`t = 0`) Betti numbers `(5, 0, 0)` and `Spec(L_0) = {0, 0, 0, 0, 0}`. -/
theorem hexEx_hyp_stage_zero_betti_spectrum :
    let H := distancePersistenceHypergraph hypergraphEx2 hexExCoords 0
    List.ofFn (ascEig (hypLap H 0) (isSymHypLap H 0)) = [0, 0, 0, 0, 0] ∧
      hypergraphBetti H ℝ 0 = 5 ∧ (∀ p ≥ 1, hypergraphBetti H ℝ p = 0) := by
  have h0 := distEx_hyp_stage_zero_betti_spectrum
  dsimp only at h0 ⊢
  rw [hexEx_hyp_stage_zero]
  rw [distEx_hyp_stage_zero] at h0
  exact h0

/-- Stage `H⃗_1` (`t = 0`) Betti numbers `(5, 0, 0)` and `Spec(L_0) = {0, 0, 0, 0, 0}`. -/
theorem hexEx_dig_stage_zero_betti_spectrum :
    let H := distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords 0
    List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 0, 0, 0, 0] ∧
      hyperdigraphBetti H ℝ 0 = 5 ∧ (∀ p ≥ 1, hyperdigraphBetti H ℝ p = 0) := by
  have h0 := distEx_dig_stage_zero_betti_spectrum
  dsimp only at h0 ⊢
  rw [hexEx_dig_stage_zero]
  rw [distEx_dig_stage_zero] at h0
  exact h0

private def hexHypStage1USeqs : Finset (List (Fin 6)) :=
  {[1], [2], [3], [4], [5], [0, 1], [1, 2], [2, 3], [3, 4]}

/-- Stage `H_2` (`t = 2`) Betti numbers `(2, 0, 0)`, exact spectra `{0, 0, 2 - √2, 2, 2 + √2}`
and `{2 - √2, 2, 2 + √2}`, smallest positive eigenvalues `λ_0 = λ_1 = 2 - √2`, and
`dim Ω_2 = 0`. -/
theorem hexEx_hyp_stage_two_betti_spectrum :
    let H := distancePersistenceHypergraph hypergraphEx2 hexExCoords 2
    List.ofFn (ascEig (hypLap H 0) (isSymHypLap H 0)) = [0, 0, 2 - √2, 2, 2 + √2] ∧
      List.ofFn (ascEig (hypLap H 1) (isSymHypLap H 1)) = [2 - √2, 2, 2 + √2] ∧
      Module.finrank ℝ ((HypCplx H).chain 2) = 0 ∧
      hypergraphBetti H ℝ 0 = 2 ∧ (∀ p ≥ 1, hypergraphBetti H ℝ p = 0) ∧
      (∃ h0 : 2 < Module.finrank ℝ ((HypCplx H).chain 0),
        ascEig (hypLap H 0) (isSymHypLap H 0) ⟨2, h0⟩ = 2 - √2) ∧
      (∃ h1 : 0 < Module.finrank ℝ ((HypCplx H).chain 1),
        ascEig (hypLap H 1) (isSymHypLap H 1) ⟨0, h1⟩ = 2 - √2) := by
  rw [hexEx_hyp_stage_two]
  obtain ⟨hS, hB⟩ := hx_hyp_eq_dig_of_sorted
    (E := hexHypStage1Edges) (S := hexHypStage1USeqs) (by decide)
  let H' := hyperdigraphOfSeqSet hexHypStage1USeqs
  let p1 : Fin 3 → Fin 6 × Fin 6 := ![(1, 2), (2, 3), (3, 4)]
  let b0 := hx_seq_b0 hexHypStage1USeqs hxV hxV_inj (hxV_mem (fun v ↦ by fin_cases v <;> decide))
  let b1 := hx_seq_b1 hexHypStage1USeqs p1 (fun i ↦ by fin_cases i <;> decide)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [p1])
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    fun _ hx _ hm he ↦ hx_drop01 p1 (fun i ↦ by fin_cases i <;> decide) (by decide)
      (fun i ↦ by fin_cases i <;> decide) (by decide) hx hm he
  have hbot2 := hx_bot_of_len hexHypStage1USeqs (k := 2) (by decide) (by omega : 2 < 2 + 1)
  obtain ⟨hL0, hL1⟩ := hx_laps01_of_int b0 b1 hbot2
    !![-1, 1, 0, 0, 0; 0, -1, 1, 0, 0; 0, 0, -1, 1, 0]
    (fun i k ↦ by fin_cases i <;> fin_cases k <;> decide)
  let s := √2
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : (1 : ℝ) < s := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2b : s < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  let M0 : Matrix (Fin 5) (Fin 5) ℤ :=
    !![1, -1, 0, 0, 0; -1, 2, -1, 0, 0; 0, -1, 2, -1, 0; 0, 0, -1, 1, 0; 0, 0, 0, 0, 0]
  let M1 : Matrix (Fin 3) (Fin 3) ℤ := !![2, -1, 0; -1, 2, -1; 0, -1, 2]
  have hEq0 : (!![-1, 1, 0, 0, 0; 0, -1, 1, 0, 0; 0, 0, -1, 1, 0] : Matrix (Fin 3) (Fin 5) ℤ)ᵀ *
      !![-1, 1, 0, 0, 0; 0, -1, 1, 0, 0; 0, 0, -1, 1, 0] = M0 := by decide
  have hEq1 : (!![-1, 1, 0, 0, 0; 0, -1, 1, 0, 0; 0, 0, -1, 1, 0] : Matrix (Fin 3) (Fin 5) ℤ) *
      (!![-1, 1, 0, 0, 0; 0, -1, 1, 0, 0; 0, 0, -1, 1, 0] : Matrix (Fin 3) (Fin 5) ℤ)ᵀ = M1 := by
    decide
  let v0 : Fin 5 → Fin 5 → ℝ :=
    ![![-1, 1 + s, -s - 1, 1, 0], ![-1, 1, 1, -1, 0], ![-1, 1 - s, s - 1, 1, 0],
      ![1, 1, 1, 1, 0], ![0, 0, 0, 0, 1]]
  let v1 : Fin 3 → Fin 3 → ℝ := ![![1, -s, 1], ![1, 0, -1], ![1, s, 1]]
  have hs0 := hx_spec_real H' 0 5 b0.1 (hEq0 ▸ hL0) v0
    (fun i ↦ ⟨(![0, 0, 0, 0, 4] : Fin 5 → Fin 5) i, by fin_cases i <;> norm_num [v0]⟩)
    (fun i j hij ↦ by rw [dotProduct, Fin.sum_univ_five]; (fin_cases i <;> fin_cases j <;>
      first | omega | simp [v0]) <;> ring_nf <;> linarith [hs2])
    (μd := ![2 + s, 2, 2 - s, 0, 0]) (μa := ![0, 0, 2 - s, 2, 2 + s])
    (fun i ↦ by fin_cases i <;> dsimp <;> linarith [hs1, hs2b])
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ funext fun k ↦ by rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; (fin_cases i <;>
      fin_cases k <;> simp [M0, v0]) <;> ring_nf <;> linarith [hs2])
    2 (Finset.card_eq_two.mpr ⟨0, 1, by decide, by
      ext i; fin_cases i <;> simp [s] <;> linarith [hs1, hs2b]⟩)
  have hs1 := hx_spec_real H' 1 3 b1.1 (hEq1 ▸ hL1) v1
    (fun i ↦ ⟨0, by fin_cases i <;> norm_num [v1]⟩)
    (fun i j hij ↦ by rw [dotProduct, Fin.sum_univ_three]; (fin_cases i <;> fin_cases j <;>
      first | omega | simp [v1]) <;> ring_nf <;> linarith [hs2])
    (μd := ![2 + s, 2, 2 - s]) (μa := ![2 - s, 2, 2 + s])
    (fun i ↦ by fin_cases i <;> dsimp <;> linarith [hs1, hs2b])
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ funext fun k ↦ by rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; (fin_cases i <;>
      fin_cases k <;> simp [M1, v1]) <;> ring_nf <;> linarith [hs2])
    0 (Finset.card_eq_zero.mpr <| Finset.eq_empty_of_forall_notMem fun i hi ↦ by
      fin_cases i <;> simp [s] at hi <;> linarith [hs1, hs2b])
  have hl0 : List.ofFn (ascEig (hypLap (hypOfFinsets hexHypStage1Edges) 0) (isSymHypLap _ 0)) =
      [0, 0, 2 - √2, 2, 2 + √2] :=
    (hS 0).trans (by simpa [List.ofFn_succ, s] using hs0.1)
  have hl1 : List.ofFn (ascEig (hypLap (hypOfFinsets hexHypStage1Edges) 1) (isSymHypLap _ 1)) =
      [2 - √2, 2, 2 + √2] :=
    (hS 1).trans (by simpa [List.ofFn_succ, s] using hs1.1)
  have hdim2 : Module.finrank ℝ ((HypCplx (hypOfFinsets hexHypStage1Edges)).chain 2) = 0 := by
    have hlen : (List.ofFn (ascEig (hypLap (hypOfFinsets hexHypStage1Edges) 2)
        (isSymHypLap _ 2))).length = 0 := by
      rw [hS 2, List.length_ofFn]
      exact Submodule.finrank_eq_zero.mpr (show DigInfSub H' 2 = ⊥ from hbot2)
    simpa [List.length_ofFn] using hlen
  refine ⟨hl0, hl1, hdim2, (hB 0).trans hs0.2, fun p hp ↦ (hB p).trans ?_,
    hx_eig_at hl0 2 (by decide), hx_eig_at hl1 0 (by decide)⟩
  rcases p with _ | _ | n
  exacts [by omega, hs1.2, hx_betti_bot (hx_bot_of_len hexHypStage1USeqs (k := 2) (by decide)
    (by omega))]

/-- Cubic factor `X³ - 8X² + 17X - 8` of `L_0` and `L_1` at stage `H⃗_2` (`t = 2`). -/
@[expose] def hexDigCubic : ℝ[X] := X ^ 3 - C 8 * X ^ 2 + C 17 * X - C 8

/-- Explicit `5 × 5` matrix `L_0` of `hyperdigraphLaplacian H⃗_2 0`. -/
@[expose] def hexDigStage1L0Matrix : Matrix (Fin 5) (Fin 5) ℝ :=
  (!![2, -2, 0, 0, 0; -2, 3, -1, 0, 0; 0, -1, 2, -1, 0; 0, 0, -1, 1, 0; 0, 0, 0, 0, 0] :
    Matrix (Fin 5) (Fin 5) ℤ).map iCast

/-- Explicit `4 × 4` matrix `L_1` of `hyperdigraphLaplacian H⃗_2 1`. -/
@[expose] def hexDigStage1L1Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (!![2, -2, -1, 0; -2, 2, 1, 0; -1, 1, 2, -1; 0, 0, -1, 2] : Matrix (Fin 4) (Fin 4) ℤ).map iCast

private theorem hx_charpoly_int_conj_eq {n : ℕ} {A B P Q : Matrix (Fin n) (Fin n) ℤ} {c : ℤ}
    (hc : c ≠ 0) (hpq : P * Q = c • (1 : Matrix (Fin n) (Fin n) ℤ)) (hconj : A * P = P * B) :
    (A.map iCast).charpoly = (B.map iCast).charpoly := by
  let f := iCast
  have hmul : P.map f * Q.map f = (c : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hm := congrArg (Matrix.map · f) hpq
    rw [Matrix.map_mul, Matrix.map_smul f c (fun a ↦ by simp [f]),
      Matrix.map_one f (map_zero f) (map_one f)] at hm
    simpa [f, Int.cast_smul_eq_zsmul] using hm
  have hdet : (P.map f).det * (Q.map f).det = (c : ℝ) ^ n := by
    have hd := congrArg Matrix.det hmul
    rwa [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd
  have hP : (P.map f).det ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hdet; exact pow_ne_zero n (Int.cast_ne_zero.mpr hc) hdet.symm
  exact Matrix.charpoly_eq_of_mul_eq_mul hP <| by
    have hm := congrArg (Matrix.map · f) hconj; rwa [Matrix.map_mul, Matrix.map_mul] at hm

/-- Exact factored characteristic polynomial of `L_0(H⃗_2)`: `X² * (X³ - 8X² + 17X - 8)`. -/
theorem charpoly_hexDigStage1L0Matrix : hexDigStage1L0Matrix.charpoly = X ^ 2 * hexDigCubic := by
  let L0 : Matrix (Fin 5) (Fin 5) ℤ :=
    !![2, -2, 0, 0, 0; -2, 3, -1, 0, 0; 0, -1, 2, -1, 0; 0, 0, -1, 1, 0; 0, 0, 0, 0, 0]
  let U : Matrix (Fin 5) (Fin 5) ℤ :=
    !![1, 0, 0, 1, 0; 0, 1, 0, 1, 0; 0, 0, 1, 1, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
  let Uinv : Matrix (Fin 5) (Fin 5) ℤ :=
    !![1, 0, 0, -1, 0; 0, 1, 0, -1, 0; 0, 0, 1, -1, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
  let N0 : Matrix (Fin 5) (Fin 5) ℤ :=
    !![2, -2, 1, 0, 0; -2, 3, 0, 0, 0; 0, -1, 3, 0, 0; 0, 0, -1, 0, 0; 0, 0, 0, 0, 0]
  let C3 : Matrix (Fin 3) (Fin 3) ℤ := !![2, -2, 1; -2, 3, 0; 0, -1, 3]
  have hUU : U * Uinv = (1 : ℤ) • 1 := by simp only [one_smul]; decide
  have hconj : L0 * U = U * N0 := by decide
  have hC3 : (C3.map iCast).charpoly = hexDigCubic := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    have hc : ∀ i j : Fin 3,
        Matrix.charmatrix (C3.map iCast) i j =
          !![X - 2, 2, -1; 2, X - 3, 0; 0, 1, X - 3] i j := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.charmatrix, C3, C_ofNat]
    simp only [hc, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hexDigCubic, C_ofNat]; ring
  have hblk : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm N0 =
      Matrix.fromBlocks C3 0 !![0, 0, -1; 0, 0, 0] (0 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext (i | i) (j | j) <;> (fin_cases i <;> fin_cases j <;> rfl)
  change (L0.map iCast).charpoly = _
  rw [hx_charpoly_int_conj_eq one_ne_zero hUU hconj,
    ← Matrix.charpoly_reindex (finSumFinEquiv (m := 3) (n := 2)).symm (N0.map iCast),
    show Matrix.reindex (finSumFinEquiv (m := 3) (n := 2)).symm
      (finSumFinEquiv (m := 3) (n := 2)).symm (N0.map iCast) =
      (Matrix.reindex (finSumFinEquiv (m := 3) (n := 2)).symm
        (finSumFinEquiv (m := 3) (n := 2)).symm N0).map iCast from rfl,
    hblk, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
    Matrix.charpoly_fromBlocks_zero₁₂, hC3, Matrix.charpoly_zero, Fintype.card_fin, mul_comm]

/-- Exact factored characteristic polynomial of `L_1(H⃗_2)`: `X * (X³ - 8X² + 17X - 8)`. -/
theorem charpoly_hexDigStage1L1Matrix : hexDigStage1L1Matrix.charpoly = X * hexDigCubic := by
  let L1 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![2, -2, -1, 0; -2, 2, 1, 0; -1, 1, 2, -1; 0, 0, -1, 2]
  let P : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 1; 1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0]
  let Q : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0]
  let N1 : Matrix (Fin 4) (Fin 4) ℤ := !![4, 2, 0, 0; 1, 2, -1, 0; 0, -1, 2, 0; -2, -1, 0, 0]
  let D3 : Matrix (Fin 3) (Fin 3) ℤ := !![4, 2, 0; 1, 2, -1; 0, -1, 2]
  have hPQ : P * Q = (1 : ℤ) • 1 := by simp only [one_smul]; decide
  have hconj : L1 * P = P * N1 := by decide
  have hD3 : (D3.map iCast).charpoly = hexDigCubic := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    have hc : ∀ i j : Fin 3,
        Matrix.charmatrix (D3.map iCast) i j =
          !![X - 4, -2, 0; -1, X - 2, 1; 0, 1, X - 2] i j := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.charmatrix, D3, C_ofNat]
    simp only [hc, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hexDigCubic, C_ofNat]; ring
  have hblk : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm N1 =
      Matrix.fromBlocks D3 0 !![-2, -1, 0] (0 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext (i | i) (j | j) <;> (fin_cases i <;> fin_cases j <;> rfl)
  change (L1.map iCast).charpoly = _
  rw [hx_charpoly_int_conj_eq one_ne_zero hPQ hconj,
    ← Matrix.charpoly_reindex (finSumFinEquiv (m := 3) (n := 1)).symm (N1.map iCast),
    show Matrix.reindex (finSumFinEquiv (m := 3) (n := 1)).symm
      (finSumFinEquiv (m := 3) (n := 1)).symm (N1.map iCast) =
      (Matrix.reindex (finSumFinEquiv (m := 3) (n := 1)).symm
        (finSumFinEquiv (m := 3) (n := 1)).symm N1).map iCast from rfl,
    hblk, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
    Matrix.charpoly_fromBlocks_zero₁₂, hD3, Matrix.charpoly_zero, Fintype.card_fin, pow_one,
    mul_comm]

private theorem hx_ivt_root {a b : ℝ} (hab : a < b)
    (hdiff : hexDigCubic.eval a * hexDigCubic.eval b < 0) :
    ∃ r ∈ Set.Ioo a b, hexDigCubic.eval r = 0 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ hexDigCubic.eval x) (Set.Icc a b) :=
    hexDigCubic.continuousOn
  rcases mul_neg_iff.mp hdiff with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Ioo' hab.le hcont ⟨hb, ha⟩
  · exact intermediate_value_Ioo hab.le hcont ⟨ha, hb⟩

private theorem hx_eigs_of_toMatrix {V : Type*} [Fintype V] [LinearOrder V]
    (H : Hyperdigraph V) (p n : ℕ) (b : OrthonormalBasis (Fin n) ℝ ((DigCplx H).chain p))
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hMat : (digLap H p).toLinearMap.toMatrix b.toBasis b.toBasis = M)
    (hM : M.IsHermitian) {μd μa : Fin n → ℝ} (hanti : Antitone μd) (hrev : ∀ i, μa i = μd i.rev)
    (hroots : M.charpoly.roots = ↑(List.ofFn μd)) :
    (∀ i : Fin (Fintype.card (Fin n)),
        hM.eigenvalues₀ i = μd (Fin.cast (Fintype.card_fin n) i)) ∧
      List.ofFn (ascEig (digLap H p) (isSymDigLap H p)) = List.ofFn μa := by
  have hsort : List.ofFn hM.eigenvalues₀ = List.ofFn μd := by
    rw [← hM.sort_roots_charpoly_eq_eigenvalues₀, hroots]
    simp only [RCLike.re_to_real, Multiset.map_coe, List.map_id', Multiset.coe_sort]
    exact List.mergeSort_of_pairwise <| by
      rw [List.pairwise_iff_getElem]; intro i j _ hj hij
      simp only [List.getElem_ofFn, decide_eq_true_eq]; exact hanti (Fin.mk_le_mk.mpr hij.le)
  have h1 : ∀ i : Fin (Fintype.card (Fin n)),
      hM.eigenvalues₀ i = μd (Fin.cast (Fintype.card_fin n) i) := fun i ↦ by
    have hget := congrArg (fun l : List ℝ ↦ l[i.1]?) hsort
    rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left i.isLt,
      dite_eq_left (show i.1 < n by simpa [Fintype.card_fin] using i.isLt)] at hget
    exact Option.some.inj hget
  have hdim : Module.finrank ℝ ((DigCplx H).chain p) = n :=
    (Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin n)
  have hsymSort : List.ofFn ((isSymDigLap H p).eigenvalues hdim) = List.ofFn hM.eigenvalues₀ := by
    rw [← (isSymDigLap H p).sort_roots_charpoly_eq_eigenvalues hdim,
      ← hM.sort_roots_charpoly_eq_eigenvalues₀, ← hMat, LinearMap.charpoly_toMatrix]
  refine ⟨h1, hx_ofFn_cast hdim fun k ↦ ?_⟩
  let j : Fin n := Fin.cast hdim k.rev
  have hget := congrArg (fun l : List ℝ ↦ l[j.1]?) hsymSort
  rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left j.isLt,
    dite_eq_left (show j.1 < Fintype.card (Fin n) by simp)] at hget
  have hev := Option.some.inj hget
  rw [AlgebraicTopology.ascEigenvalue_def,
    (isSymDigLap H p).eigenvalues_cast rfl hdim hdim k.rev]
  change (isSymDigLap H p).eigenvalues hdim j = _
  rw [hev, h1, hrev]
  congr 1; ext; simp [j, Fin.rev, hdim]

/-- Stage `H⃗_2` (`t = 2`) Betti numbers `(2, 1, 0)`, `dim Ω_2 = 0`, exact cubic roots
`r1 ∈ (0.65, 0.66)`, `r2 ∈ (2.52, 2.54)`, `r3 ∈ (4.81, 4.82)` giving
`Spec(L_0) = [0, 0, r1, r2, r3]` and `Spec(L_1) = [0, r1, r2, r3]`, and smallest positive
eigenvalues `λ_0 = λ_1 = r1`. -/
theorem hexEx_dig_stage_two_betti_spectrum :
    let H := distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords 2
    hyperdigraphBetti H ℝ 0 = 2 ∧ hyperdigraphBetti H ℝ 1 = 1 ∧
      (∀ p ≥ 2, hyperdigraphBetti H ℝ p = 0) ∧
      Module.finrank ℝ ((DigCplx H).chain 2) = 0 ∧
      (∃ r1 r2 r3 : ℝ, r1 ∈ Set.Ioo (0.65 : ℝ) 0.66 ∧ r2 ∈ Set.Ioo (2.52 : ℝ) 2.54 ∧
        r3 ∈ Set.Ioo (4.81 : ℝ) 4.82 ∧
        List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 0, r1, r2, r3] ∧
        List.ofFn (ascEig (digLap H 1) (isSymDigLap H 1)) = [0, r1, r2, r3] ∧
        (∃ h0 : 2 < Module.finrank ℝ ((DigCplx H).chain 0),
          ascEig (digLap H 0) (isSymDigLap H 0) ⟨2, h0⟩ = r1) ∧
        (∃ h1 : 1 < Module.finrank ℝ ((DigCplx H).chain 1),
          ascEig (digLap H 1) (isSymDigLap H 1) ⟨1, h1⟩ = r1)) := by
  dsimp only
  rw [hexEx_dig_stage_two]
  let p1 : Fin 4 → Fin 6 × Fin 6 := ![(1, 2), (2, 1), (2, 3), (3, 4)]
  let b0 := hx_seq_b0 hexDigStage1Seqs hxV hxV_inj (hxV_mem (fun v ↦ by fin_cases v <;> decide))
  let b1 := hx_seq_b1 hexDigStage1Seqs p1 (fun i ↦ by fin_cases i <;> decide)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [p1])
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    fun _ hx _ hm he ↦ hx_drop01 p1 (fun i ↦ by fin_cases i <;> decide) (by decide)
      (fun i ↦ by fin_cases i <;> decide) (by decide) hx hm he
  have hbot2 := hx_bot_of_len hexDigStage1Seqs (k := 2) (by decide) (by omega : 2 < 2 + 1)
  let B1 : Matrix (Fin 4) (Fin 5) ℤ :=
    !![-1, 1, 0, 0, 0; 1, -1, 0, 0, 0; 0, -1, 1, 0, 0; 0, 0, -1, 1, 0]
  obtain ⟨hL0', hL1'⟩ := hx_laps01_of_int b0 b1 hbot2 B1
    (fun i k ↦ by fin_cases i <;> fin_cases k <;> decide)
  have hEq0 : B1ᵀ * B1 =
      !![2, -2, 0, 0, 0; -2, 3, -1, 0, 0; 0, -1, 2, -1, 0; 0, 0, -1, 1, 0; 0, 0, 0, 0, 0] := by
    decide
  have hEq1 : B1 * B1ᵀ = !![2, -2, -1, 0; -2, 2, 1, 0; -1, 1, 2, -1; 0, 0, -1, 2] := by decide
  have hMat0 : (digLap _ 0).toLinearMap.toMatrix b0.1.toBasis b0.1.toBasis = hexDigStage1L0Matrix :=
    by rw [hL0', hEq0]; rfl
  have hMat1 : (digLap _ 1).toLinearMap.toMatrix b1.1.toBasis b1.1.toBasis = hexDigStage1L1Matrix :=
    by rw [hL1', hEq1]; rfl
  have hHerm0 : hexDigStage1L0Matrix.IsHermitian :=
    hMat0 ▸ AlgebraicTopology.isHermitian_persistentLaplacianMatrix
      (AlgebraicTopology.IsometricChainHom.id (DigCplx (hyperdigraphOfSeqSet hexDigStage1Seqs)))
      0 b0.1
  have hHerm1 : hexDigStage1L1Matrix.IsHermitian :=
    hMat1 ▸ AlgebraicTopology.isHermitian_persistentLaplacianMatrix
      (AlgebraicTopology.IsometricChainHom.id (DigCplx (hyperdigraphOfSeqSet hexDigStage1Seqs)))
      1 b1.1
  have hsplits : hexDigCubic.Splits :=
    hHerm1.splits_charpoly.of_dvd (Matrix.charpoly_monic _).ne_zero
      ⟨X, by rw [charpoly_hexDigStage1L1Matrix, mul_comm]⟩
  obtain ⟨r1, hr1, hr1_eval⟩ := hx_ivt_root (a := 0.65) (b := 0.66) (by norm_num)
    (by simp [hexDigCubic]; norm_num)
  obtain ⟨r2, hr2, hr2_eval⟩ := hx_ivt_root (a := 2.52) (b := 2.54) (by norm_num)
    (by simp [hexDigCubic]; norm_num)
  obtain ⟨r3, hr3, hr3_eval⟩ := hx_ivt_root (a := 4.81) (b := 4.82) (by norm_num)
    (by simp [hexDigCubic]; norm_num)
  have hdeg3 : hexDigCubic.natDegree = 3 := by
    have hq : hexDigCubic = X ^ 3 + (-C 8 * X ^ 2 + C 17 * X - C 8) := by
      simp [hexDigCubic]; ring
    have hlt : (-C 8 * X ^ 2 + C 17 * X - C 8 : ℝ[X]).natDegree < 3 := by compute_degree!
    rw [hq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt),
      Polynomial.natDegree_X_pow]
  have hc0 : hexDigCubic ≠ 0 := fun h ↦ by simp [h] at hdeg3
  have h12 : r1 ≠ r2 := by linarith [hr1.2, hr2.1]
  have h13 : r1 ≠ r3 := by linarith [hr1.2, hr3.1]
  have h23 : r2 ≠ r3 := by linarith [hr2.2, hr3.1]
  have hnodup : ({r1, r2, r3} : Multiset ℝ).Nodup := by
    change ([r1, r2, r3] : List ℝ).Nodup; simp [List.nodup_cons, h12, h13, h23]
  have hrootsC : hexDigCubic.roots = {r1, r2, r3} := by
    refine (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnodup).mpr fun a ha ↦ ?_)
      ?_).symm
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      exacts [(Polynomial.mem_roots hc0).mpr hr1_eval, (Polynomial.mem_roots hc0).mpr hr2_eval,
        (Polynomial.mem_roots hc0).mpr hr3_eval]
    · rw [← hsplits.natDegree_eq_card_roots, hdeg3]; rfl
  have hr_sort0 : hexDigStage1L0Matrix.charpoly.roots =
      ↑(List.ofFn (![r3, r2, r1, 0, 0] : Fin 5 → ℝ)) := by
    rw [charpoly_hexDigStage1L0Matrix, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 2 X_ne_zero)
      hc0), Polynomial.roots_pow, Polynomial.roots_X, hrootsC]
    have h0 : 2 • ({0} : Multiset ℝ) + {r1, r2, r3} = ↑([r3, r2, r1, 0, 0] : List ℝ) := by
      rw [two_smul]
      simp only [Multiset.insert_eq_cons, ← Multiset.coe_singleton, Multiset.cons_coe,
        Multiset.coe_add, Multiset.coe_eq_coe, List.singleton_append]
      exact (List.perm_append_comm).trans (List.Perm.append_right [0, 0]
        (List.reverse_perm [r1, r2, r3]).symm)
    simpa [List.ofFn_succ] using h0
  have hr_sort1 : hexDigStage1L1Matrix.charpoly.roots =
      ↑(List.ofFn (![r3, r2, r1, 0] : Fin 4 → ℝ)) := by
    rw [charpoly_hexDigStage1L1Matrix, Polynomial.roots_mul (mul_ne_zero X_ne_zero hc0),
      Polynomial.roots_X, hrootsC]
    have h1 : ({0} : Multiset ℝ) + {r1, r2, r3} = ↑([r3, r2, r1, 0] : List ℝ) := by
      simp only [Multiset.insert_eq_cons, ← Multiset.coe_singleton, Multiset.cons_coe,
        Multiset.coe_add, Multiset.coe_eq_coe, List.singleton_append]
      exact (List.perm_append_singleton (0 : ℝ) [r1, r2, r3]).symm.trans
        (List.Perm.append_right [0] (List.reverse_perm [r1, r2, r3]).symm)
    simpa [List.ofFn_succ] using h1
  obtain ⟨hE0, hL0_list⟩ := hx_eigs_of_toMatrix (hyperdigraphOfSeqSet hexDigStage1Seqs)
    0 5 b0.1 hMat0 hHerm0 (μd := ![r3, r2, r1, 0, 0]) (μa := ![0, 0, r1, r2, r3])
    (antitone_finSucc fun i ↦ by fin_cases i <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      linarith [hr1.1, hr1.2, hr2.1, hr2.2, hr3.1, hr3.2])
    (fun i ↦ by fin_cases i <;> rfl) hr_sort0
  obtain ⟨hE1, hL1_list⟩ := hx_eigs_of_toMatrix (hyperdigraphOfSeqSet hexDigStage1Seqs)
    1 4 b1.1 hMat1 hHerm1 (μd := ![r3, r2, r1, 0]) (μa := ![0, r1, r2, r3])
    (antitone_finSucc fun i ↦ by fin_cases i <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      linarith [hr1.1, hr1.2, hr2.1, hr2.2, hr3.1, hr3.2])
    (fun i ↦ by fin_cases i <;> rfl) hr_sort1
  have hb0 : hyperdigraphBetti (hyperdigraphOfSeqSet hexDigStage1Seqs) ℝ 0 = 2 := by
    let j := AlgebraicTopology.IsometricChainHom.id
      (DigCplx (hyperdigraphOfSeqSet hexDigStage1Seqs))
    have hcard :=
      AlgebraicTopology.card_zero_eigenvalues₀_persistentLaplacianMatrix_eq_persistentBetti
        j 0 b0.1
    rw [AlgebraicTopology.IsometricChainHom.persistentBetti_id,
      bettiNumber_hyperdigraphHilbertComplex_eq] at hcard
    have hMat0' : (AlgebraicTopology.persistentLaplacian j 0).toLinearMap.toMatrix
        b0.1.toBasis b0.1.toBasis = hexDigStage1L0Matrix := by
      change (digLap _ 0).toLinearMap.toMatrix b0.1.toBasis b0.1.toBasis = hexDigStage1L0Matrix
      exact hMat0
    have heq : (AlgebraicTopology.isHermitian_persistentLaplacianMatrix j 0 b0.1).eigenvalues₀ =
        hHerm0.eigenvalues₀ := List.ofFn_inj.mp (by
      rw [← (AlgebraicTopology.isHermitian_persistentLaplacianMatrix j 0
          b0.1).sort_roots_charpoly_eq_eigenvalues₀, ← hHerm0.sort_roots_charpoly_eq_eigenvalues₀,
        hMat0'])
    rw [← hcard, heq, show Finset.univ.filter (fun i : Fin (Fintype.card (Fin 5)) ↦
        hHerm0.eigenvalues₀ i = 0) = {⟨3, by decide⟩, ⟨4, by decide⟩} from by
      ext i; fin_cases i <;> simp [hE0, Fin.cast, Fin.ext_iff] <;>
        linarith [hr1.1, hr2.1, hr3.1],
      Finset.card_pair (by decide)]
  have hb1 : hyperdigraphBetti (hyperdigraphOfSeqSet hexDigStage1Seqs) ℝ 1 = 1 := by
    let j := AlgebraicTopology.IsometricChainHom.id
      (DigCplx (hyperdigraphOfSeqSet hexDigStage1Seqs))
    have hcard :=
      AlgebraicTopology.card_zero_eigenvalues₀_persistentLaplacianMatrix_eq_persistentBetti
        j 1 b1.1
    rw [AlgebraicTopology.IsometricChainHom.persistentBetti_id,
      bettiNumber_hyperdigraphHilbertComplex_eq] at hcard
    have hMat1' : (AlgebraicTopology.persistentLaplacian j 1).toLinearMap.toMatrix
        b1.1.toBasis b1.1.toBasis = hexDigStage1L1Matrix := by
      change (digLap _ 1).toLinearMap.toMatrix b1.1.toBasis b1.1.toBasis = hexDigStage1L1Matrix
      exact hMat1
    have heq : (AlgebraicTopology.isHermitian_persistentLaplacianMatrix j 1 b1.1).eigenvalues₀ =
        hHerm1.eigenvalues₀ := List.ofFn_inj.mp (by
      rw [← (AlgebraicTopology.isHermitian_persistentLaplacianMatrix j 1
          b1.1).sort_roots_charpoly_eq_eigenvalues₀, ← hHerm1.sort_roots_charpoly_eq_eigenvalues₀,
        hMat1'])
    rw [← hcard, heq, show Finset.univ.filter (fun i : Fin (Fintype.card (Fin 4)) ↦
        hHerm1.eigenvalues₀ i = 0) = {⟨3, by decide⟩} from by
      ext i; fin_cases i <;> simp [hE1, Fin.cast, Fin.ext_iff] <;>
        linarith [hr1.1, hr2.1, hr3.1],
      Finset.card_singleton]
  have hl0 : List.ofFn (ascEig (digLap (hyperdigraphOfSeqSet hexDigStage1Seqs) 0)
      (isSymDigLap _ 0)) = [0, 0, r1, r2, r3] := by
    simpa [List.ofFn_succ] using hL0_list
  have hl1 : List.ofFn (ascEig (digLap (hyperdigraphOfSeqSet hexDigStage1Seqs) 1)
      (isSymDigLap _ 1)) = [0, r1, r2, r3] := by
    simpa [List.ofFn_succ] using hL1_list
  refine ⟨hb0, hb1, fun p hp ↦ hx_betti_bot (hx_bot_of_len hexDigStage1Seqs (k := 2) (by decide)
    (by omega)), Submodule.finrank_eq_zero.mpr (show DigInfSub _ 2 = ⊥ from hbot2),
    ⟨r1, r2, r3, hr1, hr2, hr3, hl0, hl1, hx_eig_at hl0 2 (by simp),
      hx_eig_at hl1 1 (by simp)⟩⟩

/-- Stage `H_3` (`t = 2√3`) Betti numbers `(2, 0, 0)`, exact spectra `{0, 0, 1, 3, 4}`,
`{1, 3, 3, 4}`, `{3}`, `dim Ω_2 = 1`, and smallest positive eigenvalues `λ_0 = 1`, `λ_1 = 1`,
`λ_2 = 3`. -/
theorem hexEx_hyp_stage_twoSqrt3_betti_spectrum :
    let H := distancePersistenceHypergraph hypergraphEx2 hexExCoords (2 * √3)
    List.ofFn (ascEig (hypLap H 0) (isSymHypLap H 0)) = [0, 0, 1, 3, 4] ∧
      List.ofFn (ascEig (hypLap H 1) (isSymHypLap H 1)) = [1, 3, 3, 4] ∧
      List.ofFn (ascEig (hypLap H 2) (isSymHypLap H 2)) = [3] ∧
      Module.finrank ℝ ((HypCplx H).chain 2) = 1 ∧
      hypergraphBetti H ℝ 0 = 2 ∧ (∀ p ≥ 1, hypergraphBetti H ℝ p = 0) ∧
      (∃ h0 : 2 < Module.finrank ℝ ((HypCplx H).chain 0),
        ascEig (hypLap H 0) (isSymHypLap H 0) ⟨2, h0⟩ = 1) ∧
      (∃ h1 : 0 < Module.finrank ℝ ((HypCplx H).chain 1),
        ascEig (hypLap H 1) (isSymHypLap H 1) ⟨0, h1⟩ = 1) ∧
      (∃ h2 : 0 < Module.finrank ℝ ((HypCplx H).chain 2),
        ascEig (hypLap H 2) (isSymHypLap H 2) ⟨0, h2⟩ = 3) := by
  have h := distEx_hyp_stage_six_betti_spectrum
  rw [distEx_hyp_stage_six] at h
  rw [hexEx_hyp_stage_twoSqrt3]
  have hdim2 : Module.finrank ℝ ((HypCplx (hypOfFinsets distHypStage3Edges)).chain 2) = 1 := by
    have := congrArg List.length h.2.2.1; simpa [List.length_ofFn] using this
  exact ⟨h.1, h.2.1, h.2.2.1, hdim2, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2⟩

/-- Stage `H⃗_3` (`t = 2√3`) Betti numbers `(2, 1, 0)`, `dim Ω_2 = 1`, exact spectra
`{0, 0, (7-√17)/2, 3, (7+√17)/2}`, `{0, (7-√17)/2, 3, 3, (7+√17)/2}`, `{3}`, and smallest
positive eigenvalues `λ_0 = λ_1 = (7-√17)/2 ∈ (1.43, 1.44)` and `λ_2 = 3`. -/
theorem hexEx_dig_stage_twoSqrt3_betti_spectrum :
    let H := distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords (2 * √3)
    let rMinus := (7 - √17) / 2
    let rPlus := (7 + √17) / 2
    List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 0, rMinus, 3, rPlus] ∧
      List.ofFn (ascEig (digLap H 1) (isSymDigLap H 1)) = [0, rMinus, 3, 3, rPlus] ∧
      List.ofFn (ascEig (digLap H 2) (isSymDigLap H 2)) = [3] ∧
      Module.finrank ℝ ((DigCplx H).chain 2) = 1 ∧
      hyperdigraphBetti H ℝ 0 = 2 ∧ hyperdigraphBetti H ℝ 1 = 1 ∧
      (∀ p ≥ 2, hyperdigraphBetti H ℝ p = 0) ∧
      rMinus ∈ Set.Ioo (1.43 : ℝ) 1.44 ∧
      (∃ h0 : 2 < Module.finrank ℝ ((DigCplx H).chain 0),
        ascEig (digLap H 0) (isSymDigLap H 0) ⟨2, h0⟩ = rMinus) ∧
      (∃ h1 : 1 < Module.finrank ℝ ((DigCplx H).chain 1),
        ascEig (digLap H 1) (isSymDigLap H 1) ⟨1, h1⟩ = rMinus) ∧
      (∃ h2 : 0 < Module.finrank ℝ ((DigCplx H).chain 2),
        ascEig (digLap H 2) (isSymDigLap H 2) ⟨0, h2⟩ = 3) := by
  have h := distEx_dig_stage_six_betti_spectrum
  rw [distEx_dig_stage_six] at h
  rw [hexEx_dig_stage_twoSqrt3]
  have hdim2 : Module.finrank ℝ ((DigCplx (hyperdigraphOfSeqSet distDigStage3Seqs)).chain 2) = 1 :=
    by have := congrArg List.length h.2.2.1; simpa [List.length_ofFn] using this
  have hs17_lo : (4.12 : ℝ) < √17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs17_hi : √17 < (4.14 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨h.1, h.2.1, h.2.2.1, hdim2, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    ⟨by linarith, by linarith⟩, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- Stage `H_4` (`t = 4`) Betti numbers `(1, 0, 0)`, exact spectra `{0, 1, 2, 4, 5}`,
`{1, 2, 2, 4, 4, 5}`, `{2, 4}`, and smallest positive eigenvalues `λ_0 = 1`, `λ_1 = 1`, `λ_2 = 2`.
-/
theorem hexEx_hyp_stage_four_betti_spectrum :
    let H := distancePersistenceHypergraph hypergraphEx2 hexExCoords 4
    List.ofFn (ascEig (hypLap H 0) (isSymHypLap H 0)) = [0, 1, 2, 4, 5] ∧
      List.ofFn (ascEig (hypLap H 1) (isSymHypLap H 1)) = [1, 2, 2, 4, 4, 5] ∧
      List.ofFn (ascEig (hypLap H 2) (isSymHypLap H 2)) = [2, 4] ∧
      hypergraphBetti H ℝ 0 = 1 ∧ hypergraphBetti H ℝ 1 = 0 ∧ hypergraphBetti H ℝ 2 = 0 ∧
      (∀ p ≥ 3, hypergraphBetti H ℝ p = 0) ∧
      (∃ h0 : 1 < Module.finrank ℝ ((HypCplx H).chain 0),
        ascEig (hypLap H 0) (isSymHypLap H 0) ⟨1, h0⟩ = 1) ∧
      (∃ h1 : 0 < Module.finrank ℝ ((HypCplx H).chain 1),
        ascEig (hypLap H 1) (isSymHypLap H 1) ⟨0, h1⟩ = 1) ∧
      (∃ h2 : 0 < Module.finrank ℝ ((HypCplx H).chain 2),
        ascEig (hypLap H 2) (isSymHypLap H 2) ⟨0, h2⟩ = 2) := by
  rw [hexEx_hyp_stage_four]
  have hs0 : List.ofFn (ascEig (hypLap hypergraphEx2 0) (isSymHypLap hypergraphEx2 0)) =
      [0, 1, 2, 4, 5] :=
    (hx_ofFn_cast (hypergraphEx2_finrank_chain 0) hypergraphEx2_spectrum_zero.2.1).trans
      (by simp [List.ofFn_succ])
  have hs1 : List.ofFn (ascEig (hypLap hypergraphEx2 1) (isSymHypLap hypergraphEx2 1)) =
      [1, 2, 2, 4, 4, 5] :=
    (hx_ofFn_cast (hypergraphEx2_finrank_chain 1) hypergraphEx2_spectrum_one.2.1).trans
      (by simp [List.ofFn_succ])
  have hs2 : List.ofFn (ascEig (hypLap hypergraphEx2 2) (isSymHypLap hypergraphEx2 2)) =
      [2, 4] :=
    (hx_ofFn_cast (hypergraphEx2_finrank_chain 2) hypergraphEx2_spectrum_two.2.1).trans
      (by simp [List.ofFn_succ])
  refine ⟨hs0, hs1, hs2, hypergraphEx2_spectrum_zero.2.2.1, hypergraphEx2_spectrum_one.2.2.1,
    hypergraphEx2_spectrum_two.2.2.1, fun p hp ↦ ?_,
    ⟨_, hypergraphEx2_minPosEigenvalues.1⟩, ⟨_, hypergraphEx2_minPosEigenvalues.2.1⟩,
    ⟨_, hypergraphEx2_minPosEigenvalues.2.2⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 3 := ⟨p - 3, by omega⟩
  have hbot : hypergraphInfSubmodule hypergraphEx2 ℝ (n + 3) = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    have hx' : (AlgebraicTopology.finsuppEquivEuclideanSpace
        (AmbientHyperedge (Fin 6) (n + 3))) x ∈ hypergraphRealInfSubmodule hypergraphEx2 (n + 3) :=
      Submodule.mem_map_of_mem hx
    rw [hypergraphEx2_chain_ge_three_eq_bot n, Submodule.mem_bot] at hx'
    exact (AlgebraicTopology.finsuppEquivEuclideanSpace _).injective
      (hx'.trans (map_zero _).symm)
  have : Subsingleton (HypergraphEmbeddedHomology hypergraphEx2 ℝ (n + 3)) :=
    subsingleton_infHomology_of_bot _ (TauCeti.OrderedSimplicialChain.boundary ℝ)
      (TauCeti.OrderedSimplicialChain.boundary_boundary ℝ) hbot
  exact Module.finrank_zero_of_subsingleton

/-- Stage `H⃗_4` (`t = 4`) Betti numbers `(1, 1, 0)`, `Spec(L_2) = {2, 4}` (`λ_2 = 2`), and
quartic eigenvalue bounds for `L_0` and `L_1`. -/
theorem hexEx_dig_stage_four_betti_spectrum :
    let H := distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords 4
    (∀ p, hyperdigraphBetti H ℝ p = if p = 0 ∨ p = 1 then 1 else 0) ∧
      List.ofFn (ascEig (digLap H 2) (isSymDigLap H 2)) = [2, 4] ∧
      (∃ h2 : 0 < Module.finrank ℝ ((DigCplx H).chain 2),
        ascEig (digLap H 2) (isSymDigLap H 2) ⟨0, h2⟩ = 2) ∧
      (∃ r1 r2 r3 r4 : ℝ, r1 ∈ Set.Ioo (1.043 : ℝ) 1.045 ∧ r2 ∈ Set.Ioo (2.331 : ℝ) 2.333 ∧
        r3 ∈ Set.Ioo (4.079 : ℝ) 4.081 ∧ r4 ∈ Set.Ioo (6.543 : ℝ) 6.545 ∧
        List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, r1, r2, r3, r4] ∧
        List.ofFn (ascEig (digLap H 1) (isSymDigLap H 1)) = [0, r1, 2, r2, 4, r3, r4]) := by
  rw [hexEx_dig_stage_four]
  obtain ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, _, h0, _, h1, hlam2⟩ :=
    hyperdigraphEx2_spectrum_zero_one
  exact ⟨hyperdigraphEx2_betti,
    by simpa [List.ofFn_succ] using
      hx_ofFn_cast (hyperdigraphEx2_finrank_chain 2) hyperdigraphEx2_spectrum_two.2.1,
    ⟨_, hlam2⟩,
    ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4,
      by simpa [List.ofFn_succ] using hx_ofFn_cast (hyperdigraphEx2_finrank_chain 0) h0,
      by simpa [List.ofFn_succ] using hx_ofFn_cast (hyperdigraphEx2_finrank_chain 1) h1⟩⟩
end HexagonBettiSpectra

/-! ### 4. Undirected & directed comparison theorems (`t = 2` vs `t = 2√3`) -/

section HexagonComparison
/-- **Undirected comparison theorem (`figure:persistence_both_compare`, panels a–b)**:
Betti numbers coincide identically at `t = 2` (`H_2`) and `t = 2√3` (`H_3`), whereas the
smallest positive Laplacian eigenvalues `λ_0 = 2 - √2 < 1`, `λ_1 = 2 - √2 < 1`, and `dim Ω_2`
(`0` vs `1` with `λ_2 = 3`) strictly distinguish `H_2` from `H_3`. -/
theorem hexEx_hyp_compare_two_twoSqrt3 :
    let H2 := distancePersistenceHypergraph hypergraphEx2 hexExCoords 2
    let H3 := distancePersistenceHypergraph hypergraphEx2 hexExCoords (2 * √3)
    (∀ p, hypergraphBetti H2 ℝ p = hypergraphBetti H3 ℝ p) ∧
      (∃ (h20 : 2 < Module.finrank ℝ ((HypCplx H2).chain 0))
         (h30 : 2 < Module.finrank ℝ ((HypCplx H3).chain 0)),
        ascEig (hypLap H2 0) (isSymHypLap H2 0) ⟨2, h20⟩ = 2 - √2 ∧
        ascEig (hypLap H3 0) (isSymHypLap H3 0) ⟨2, h30⟩ = 1 ∧
        ascEig (hypLap H2 0) (isSymHypLap H2 0) ⟨2, h20⟩ <
          ascEig (hypLap H3 0) (isSymHypLap H3 0) ⟨2, h30⟩) ∧
      (∃ (h21 : 0 < Module.finrank ℝ ((HypCplx H2).chain 1))
         (h31 : 0 < Module.finrank ℝ ((HypCplx H3).chain 1)),
        ascEig (hypLap H2 1) (isSymHypLap H2 1) ⟨0, h21⟩ = 2 - √2 ∧
        ascEig (hypLap H3 1) (isSymHypLap H3 1) ⟨0, h31⟩ = 1 ∧
        ascEig (hypLap H2 1) (isSymHypLap H2 1) ⟨0, h21⟩ <
          ascEig (hypLap H3 1) (isSymHypLap H3 1) ⟨0, h31⟩) ∧
      (Module.finrank ℝ ((HypCplx H2).chain 2) = 0 ∧
        Module.finrank ℝ ((HypCplx H3).chain 2) = 1 ∧
        ∃ h32 : 0 < Module.finrank ℝ ((HypCplx H3).chain 2),
          ascEig (hypLap H3 2) (isSymHypLap H3 2) ⟨0, h32⟩ = 3) := by
  intro H2 H3
  have hs2 := hexEx_hyp_stage_two_betti_spectrum
  have hs3 := hexEx_hyp_stage_twoSqrt3_betti_spectrum
  have h12 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨h20, h20_eq⟩ := hs2.2.2.2.2.2.1
  obtain ⟨h21, h21_eq⟩ := hs2.2.2.2.2.2.2
  obtain ⟨h30, h30_eq⟩ := hs3.2.2.2.2.2.2.1
  obtain ⟨h31, h31_eq⟩ := hs3.2.2.2.2.2.2.2.1
  obtain ⟨h32, h32_eq⟩ := hs3.2.2.2.2.2.2.2.2
  refine ⟨fun p ↦ ?_, ⟨h20, h30, h20_eq, h30_eq, by linarith⟩,
    ⟨h21, h31, h21_eq, h31_eq, by linarith⟩, hs2.2.2.1, hs3.2.2.2.1, h32, h32_eq⟩
  rcases p with _ | n
  · exact hs2.2.2.2.1.trans hs3.2.2.2.2.1.symm
  · exact (hs2.2.2.2.2.1 (n + 1) (by omega)).trans (hs3.2.2.2.2.2.1 (n + 1) (by omega)).symm

/-- **Directed comparison theorem (`figure:persistence_both_compare`, panels c–d)**:
Betti numbers coincide identically at `t = 2` (`H⃗_2`) and `t = 2√3` (`H⃗_3`), whereas the
smallest positive Laplacian eigenvalues satisfy `λ_0(H⃗_2) < 0.66 < 1.43 < λ_0(H⃗_3)`,
`λ_1(H⃗_2) < 0.66 < 1.43 < λ_1(H⃗_3)`, and `dim Ω_2` (`0` vs `1` with `λ_2 = 3`) strictly
distinguish `H⃗_2` from `H⃗_3`. -/
theorem hexEx_dig_compare_two_twoSqrt3 :
    let H2 := distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords 2
    let H3 := distancePersistenceHyperdigraph hyperdigraphEx2 hexExCoords (2 * √3)
    (∀ p, hyperdigraphBetti H2 ℝ p = hyperdigraphBetti H3 ℝ p) ∧
      (∃ (h20 : 2 < Module.finrank ℝ ((DigCplx H2).chain 0))
         (h30 : 2 < Module.finrank ℝ ((DigCplx H3).chain 0)),
        ascEig (digLap H2 0) (isSymDigLap H2 0) ⟨2, h20⟩ < 0.66 ∧
        (1.43 : ℝ) < ascEig (digLap H3 0) (isSymDigLap H3 0) ⟨2, h30⟩ ∧
        ascEig (digLap H2 0) (isSymDigLap H2 0) ⟨2, h20⟩ <
          ascEig (digLap H3 0) (isSymDigLap H3 0) ⟨2, h30⟩) ∧
      (∃ (h21 : 1 < Module.finrank ℝ ((DigCplx H2).chain 1))
         (h31 : 1 < Module.finrank ℝ ((DigCplx H3).chain 1)),
        ascEig (digLap H2 1) (isSymDigLap H2 1) ⟨1, h21⟩ < 0.66 ∧
        (1.43 : ℝ) < ascEig (digLap H3 1) (isSymDigLap H3 1) ⟨1, h31⟩ ∧
        ascEig (digLap H2 1) (isSymDigLap H2 1) ⟨1, h21⟩ <
          ascEig (digLap H3 1) (isSymDigLap H3 1) ⟨1, h31⟩) ∧
      (Module.finrank ℝ ((DigCplx H2).chain 2) = 0 ∧
        Module.finrank ℝ ((DigCplx H3).chain 2) = 1 ∧
        ∃ h32 : 0 < Module.finrank ℝ ((DigCplx H3).chain 2),
          ascEig (digLap H3 2) (isSymDigLap H3 2) ⟨0, h32⟩ = 3) := by
  intro H2 H3
  have hs2 := hexEx_dig_stage_two_betti_spectrum
  have hs3 := hexEx_dig_stage_twoSqrt3_betti_spectrum
  obtain ⟨r1, r2, r3, hr1, _, _, _, _, ⟨h20, h20_eq⟩, ⟨h21, h21_eq⟩⟩ := hs2.2.2.2.2
  obtain ⟨hrM, ⟨h30, h30_eq⟩, ⟨h31, h31_eq⟩, ⟨h32, h32_eq⟩⟩ := hs3.2.2.2.2.2.2.2
  refine ⟨fun p ↦ ?_, ⟨h20, h30, h20_eq ▸ hr1.2, h30_eq ▸ hrM.1, by linarith [hr1.2, hrM.1]⟩,
    ⟨h21, h31, h21_eq ▸ hr1.2, h31_eq ▸ hrM.1, by linarith [hr1.2, hrM.1]⟩,
    hs2.2.2.2.1, hs3.2.2.2.1, h32, h32_eq⟩
  rcases p with _ | _ | n
  · exact hs2.1.trans hs3.2.2.2.2.1.symm
  · exact hs2.2.1.trans hs3.2.2.2.2.2.1.symm
  · exact (hs2.2.2.1 (n + 2) (by omega)).trans (hs3.2.2.2.2.2.2.1 (n + 2) (by omega)).symm
end HexagonComparison

end Papers.arxiv_2304_00345
