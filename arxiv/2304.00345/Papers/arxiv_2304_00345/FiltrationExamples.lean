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

public import Papers.arxiv_2304_00345.HyperdigraphMatrixExamples
public import Papers.arxiv_2304_00345.HypergraphExamples
public import Papers.arxiv_2304_00345.PersistenceFiltration

import all Papers.arxiv_2304_00345.HyperdigraphMatrixExamples
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Worked Volume-Based and Distance-Based Filtration Examples

Formalization of Sections 4.2 and 4.3 of `arXiv:2304.00345` under standard Lean axioms:
1. Three-vertex Euclidean volume-based filtration (`example:volume`, `Table 4`): exact filtration
   values `(√2, √3, √5)`, stages at `t ∈ {0, √2, √3, √5}`, Betti numbers, and Laplacian spectra.
2. Six-vertex distance filtration on `hypergraphEx2` and `hyperdigraphEx2`: planar coordinates,
   stages `t ∈ {0, √5, 4, 6, √53}`, undirected/directed Betti numbers (repaired `β_1 = 1` vs `6`
   at `t = 6, √53`), spectral comparison at `t = 6`, and persistent Betti `β_1^{6, √53} = 1`.
-/

public section
noncomputable section
namespace Papers.arxiv_2304_00345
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

/-! ### 1. Shared finite-complex, boundary-matrix, and spectral helpers -/

section Helpers
/-- Hypergraph on `V` with vertex set `Set.univ` and edge set given by `edges`. -/
@[expose] def hypOfFinsets {V : Type*} (edges : Finset (Finset V)) : _root_.Hypergraph V :=
  ⟨Set.univ, (fun s : Finset V ↦ (s : Set V)) '' (edges : Set (Finset V)),
    fun _ _ ↦ Set.subset_univ _⟩
/-- Edge membership characterization for `hypOfFinsets`. -/
@[simp] theorem mem_hypOfFinsets_edgeSet {V : Type*} (edges : Finset (Finset V)) (s : Finset V) :
    (s : Set V) ∈ E(hypOfFinsets edges) ↔ s ∈ edges :=
  ⟨fun ⟨_, ht, hts⟩ ↦ (Finset.coe_injective hts) ▸ ht, fun hs ↦ ⟨s, hs, rfl⟩⟩

section LinearHelpers
variable {V : Type*} [LinearOrder V]
private theorem mem_cell_ofFn {p : ℕ} (e : dEdge V p) (v : V) :
    v ∈ e.2.1.1 ↔ v ∈ List.ofFn (pCell V p e) := by
  rw [← e.2.image_vertexEmbedding, Finset.mem_image, List.mem_ofFn]
  exact ⟨fun ⟨j, _, hj⟩ ↦ ⟨e.1.symm j, by simpa [permCellEquivEmbedding_apply] using hj⟩,
    fun ⟨i, hi⟩ ↦ ⟨e.1 i, Finset.mem_univ _, hi⟩⟩
private theorem mk_sf1 (a b c : V) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) (j : Fin 3) {u v : V} (huv : u ≠ v)
    (hj : ∀ k : Fin 2, ![a, b, c] (j.succAbove k) = ![u, v] k) :
    seqFace 1 j (dirTriple a b c h) = dirPair u v huv := (pCell V 1).injective <| by
  ext k; rw [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply,
    Fin.succAboveEmb_apply, permCell_dirPair, permCell_dirTriple]; exact hj k
private theorem ofFn_seqFace_two (e : dEdge V 2) (j : Fin 3) :
    List.ofFn (pCell V 1 (seqFace 1 j e)) = (List.ofFn (pCell V 2 e)).eraseIdx j := by
  rcases eq_dirTriple_ex e with ⟨a, b, c, h, rfl⟩; rw [ofFn_dirTriple]
  match j with
  | 0 => rw [mk_sf1 a b c h 0 h.2.2 (fun k ↦ by fin_cases k <;> rfl), ofFn_dirPair]; rfl
  | 1 => rw [mk_sf1 a b c h 1 h.2.1 (fun k ↦ by fin_cases k <;> rfl), ofFn_dirPair]; rfl
  | 2 => rw [mk_sf1 a b c h 2 h.1 (fun k ↦ by fin_cases k <;> rfl), ofFn_dirPair]; rfl
private theorem sbd1_tri (a b c u v : V) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) (huv : u ≠ v) :
    (seqBoundary V ℝ 1 (Finsupp.single (dirTriple a b c h) 1)) (dirPair u v huv) =
      (if b = u ∧ c = v then (1 : ℝ) else 0) - (if a = u ∧ c = v then 1 else 0) +
        (if a = u ∧ b = v then 1 else 0) := by
  rw [seqBoundary_single, Fin.sum_univ_three,
    mk_sf1 a b c h 0 h.2.2 (fun k ↦ by fin_cases k <;> rfl),
    mk_sf1 a b c h 1 h.2.1 (fun k ↦ by fin_cases k <;> rfl),
    mk_sf1 a b c h 2 h.1 (fun k ↦ by fin_cases k <;> rfl)]
  simp [Finsupp.single_apply, dirPair_inj, sub_eq_add_neg]
private theorem ofFn_cast {m n : ℕ} (h : m = n) {f : Fin m → ℝ} {g : Fin n → ℝ}
    (hf : ∀ k, f k = g (Fin.cast h k)) : List.ofFn f = List.ofFn g :=
  h ▸ congrArg List.ofFn (funext hf)
private theorem eig_at {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →L[ℝ] E} {hT : T.toLinearMap.IsSymmetric} {l : List ℝ}
    (h : List.ofFn (ascEig T hT) = l) (idx : ℕ) (hk : idx < l.length) :
    ∃ hfin : idx < Module.finrank ℝ E, ascEig T hT ⟨idx, hfin⟩ = l[idx] := by
  have hlen : Module.finrank ℝ E = l.length := by rw [← List.length_ofFn (f := ascEig T hT), h]
  have hg := congrArg (fun m : List ℝ ↦ m[idx]?) h
  rw [List.getElem?_ofFn, dite_eq_left (hlen ▸ hk), List.getElem?_eq_getElem hk] at hg
  exact ⟨hlen ▸ hk, Option.some.inj hg⟩
private theorem pos_pbetti [Finite V] (P : PersistenceHyperdigraph V) {a b : ℝ} (hab : a ≤ b)
    (p : ℕ) (x : SeqChain V ℝ p) (hx : x ∈ hyperdigraphInfSubmodule (P a) ℝ p)
    (hx_ker : ⟨x, hx⟩ ∈ LinearMap.ker (AlgebraicTopology.infOutBoundary
      (hyperdigraphChainSubmodule (P a) ℝ) (seqBoundary V ℝ) (seqBoundary_comp_seqBoundary V ℝ) p))
    (hne : ∀ w ∈ hyperdigraphInfSubmodule (P b) ℝ (p + 1), seqBoundary V ℝ p w ≠ x) :
    1 ≤ persistentHyperdigraphBetti P hab ℝ p := by
  let : Fintype V := Fintype.ofFinite V
  rw [← persistentBetti_inclusionChainHom_eq P hab p]
  have hxH : (hyperdigraphRealToInfChainEquiv (P a) p).symm ⟨x, hx⟩ ∈
      LinearMap.ker ((DigCplx (P a)).outBoundary p).toLinearMap := by
    cases p with
    | zero => simp
    | succ m =>
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        AlgebraicTopology.FiniteHilbertComplex.outBoundary_succ]
      apply (hyperdigraphRealToInfChainEquiv (P a) m).injective
      rw [map_zero, hyperdigraphRealToInfChainEquiv_d, LinearEquiv.apply_symm_apply]
      exact (AlgebraicTopology.mem_ker_infOutBoundary_succ _ _ _ m _).mp hx_ker
  let xH : (DigCplx (P a)).chain p := (hyperdigraphRealToInfChainEquiv (P a) p).symm ⟨x, hx⟩
  let z : LinearMap.ker ((DigCplx (P a)).outBoundary p).toLinearMap := ⟨xH, hxH⟩
  let q : (DigCplx (P a)).Homology p := Submodule.Quotient.mk z
  let y : (DigCplx (P b)).Homology p := (P.inclusionChainHom hab).homologyMap p q
  have hy : y ≠ 0 := fun h0 ↦ by
    dsimp only [y, q] at h0
    rw [AlgebraicTopology.IsometricChainHom.homologyMap_mk, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, LinearMap.mem_range] at h0
    obtain ⟨w, hw⟩ := h0
    have hw1 : ((AmbDigCplx V).d p) w.1 = xH.1 := congrArg Subtype.val hw
    let wF : SeqChain V ℝ (p + 1) :=
      (AlgebraicTopology.finsuppEquivEuclideanSpace (dEdge V (p + 1))).symm w.1
    have hwF : wF ∈ hyperdigraphInfSubmodule (P b) ℝ (p + 1) :=
      (mem_hyperdigraphRealInfSubmodule_iff (P b) (p + 1)).mp w.2
    have hbd : seqBoundary V ℝ p wF = x := by
      have hsym := congrArg (AlgebraicTopology.finsuppEquivEuclideanSpace (dEdge V p)).symm hw1
      rw [ambientHyperdigraphHilbertComplex_d_symm] at hsym
      exact hsym.trans (LinearEquiv.symm_apply_apply _ x)
    exact hne wF hwF hbd
  have : Nontrivial ((P.inclusionChainHom hab).persistentHomology p) :=
    ⟨⟨⟨y, ⟨q, rfl⟩⟩, 0, fun h ↦ hy (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

section FintypeHelpers
variable [Fintype V]
private abbrev DigBasis (H : Hyperdigraph V) (p n : ℕ) (c : Fin n → dEdge V p) :=
  { b : OrthonormalBasis (Fin n) ℝ ((DigCplx H).chain p) //
    ∀ i, ((b i).1 : (AmbDigCplx V).chain p) = eSingle (c i) 1 }
private theorem bot_of_len (S : Finset (List V)) {k m : ℕ} (hlen : ∀ l ∈ S, l.length ≤ k)
    (hm : k < m + 1) : DigInfSub (hyperdigraphOfSeqSet S) m = ⊥ := by
  rw [hyperdigraphRealInfSubmodule_def,
    hyperdigraphInfSubmodule_eq_bot_of_empty _ ℝ (edgesInDegree_empty_of_len S hlen hm),
    Submodule.map_bot]
private theorem spec_real (H : Hyperdigraph V) (p n : ℕ)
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
  ⟨ofFn_cast ((Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin n)) h.2.1, h.2.2.1⟩
private theorem spec_int (H : Hyperdigraph V) (p n : ℕ)
    (b : OrthonormalBasis (Fin n) ℝ ((DigCplx H).chain p)) {MInt : Matrix (Fin n) (Fin n) ℤ}
    (hMat : (digLap H p).toLinearMap.toMatrix b.toBasis b.toBasis = MInt.map iCast)
    (vInt : Fin n → Fin n → ℤ) (μdInt μaInt : Fin n → ℤ) (c : ℕ)
    (hchk : (∀ i, ∃ k, vInt i k ≠ 0) ∧ (∀ i j, i < j → dotProduct (vInt i) (vInt j) = 0) ∧
      (∀ i : Fin (n - 1), μdInt ⟨i.1 + 1, by omega⟩ ≤ μdInt ⟨i.1, by omega⟩) ∧
      (∀ i, μaInt i = μdInt i.rev) ∧ (∀ i k, (MInt *ᵥ vInt i) k = (μdInt i • vInt i) k) ∧
      Finset.card (Finset.univ.filter fun i : Fin n ↦ μaInt i = 0) = c) :
    List.ofFn (ascEig (digLap H p) (isSymDigLap H p)) = List.ofFn (fun i ↦ (μaInt i : ℝ)) ∧
      hyperdigraphBetti H ℝ p = c :=
  spec_real H p n b hMat (fun i k ↦ (vInt i k : ℝ))
    (fun i ↦ let ⟨k, hk⟩ := hchk.1 i; ⟨k, Int.cast_ne_zero.mpr hk⟩)
    (fun i j hij ↦ by simpa [dotProduct] using congrArg (Int.cast : ℤ → ℝ) (hchk.2.1 i j hij))
    (fun i ↦ Int.cast_le.mpr (hchk.2.2.1 i)) (fun i ↦ congrArg (Int.cast : ℤ → ℝ) (hchk.2.2.2.1 i))
    (fun i ↦ funext fun k ↦ by
      simpa [Matrix.mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℝ) (hchk.2.2.2.2.1 i k))
    c (by simpa using hchk.2.2.2.2.2)
private def seq_b0 (S : Finset (List V)) {n0 : ℕ} (verts : Fin n0 → V)
    (hinj : Function.Injective verts) (hmem : ∀ v : V, [v] ∈ S ↔ v ∈ Set.range verts) :
    DigBasis (hyperdigraphOfSeqSet S) 0 n0 (fun i ↦ vertexCell (verts i)) :=
  ⟨stdDigSubmoduleOrthonormalBasis (hyperdigraphOfSeqSet S) 0 (fun i ↦ vertexCell (verts i))
    (fun _ _ h ↦ hinj (vertexCell_injective h)) fun x ↦ (mem_digInfSub_zero_iff S x).trans <| by
      have hm (e : dEdge V 0) : List.ofFn (pCell V 0 e) ∈ S ↔ e ∈ Set.range (vertexCell ∘ verts) :=
        by rw [eq_vertexCell e, ofFn_vertexCell, hmem]
           exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg vertexCell hi⟩,
             fun ⟨i, h⟩ ↦ ⟨i, vertexCell_injective h⟩⟩
      exact ⟨fun h e he ↦ h e (mt (hm e).mp he), fun h e he ↦ h e (mt (hm e).mpr he)⟩,
   fun _ ↦ coe_stdDigSubmoduleOrthonormalBasis _⟩
private def seq_b1 (S : Finset (List V)) {n1 : ℕ} (pairs : Fin n1 → V × V)
    (hp : ∀ i, (pairs i).1 ≠ (pairs i).2) (hinj : Function.Injective pairs)
    (h0 : ∀ i, [(pairs i).1] ∈ S ∧ [(pairs i).2] ∈ S) (hE : ∀ i, [(pairs i).1, (pairs i).2] ∈ S)
    (hdrop : ∀ x ∈ DigInfSub (hyperdigraphOfSeqSet S) 1, ∀ e : dEdge V 1,
      List.ofFn (pCell V 1 e) ∈ S → e ∉ Set.range (fun i ↦ dirPair (pairs i).1 (pairs i).2 (hp i)) →
      x e = 0) :
    DigBasis (hyperdigraphOfSeqSet S) 1 n1 (fun i ↦ dirPair (pairs i).1 (pairs i).2 (hp i)) :=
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
private def seq_b2_one (S : Finset (List V)) (a b c : V) (habc : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hE : [a, b, c] ∈ S) (hbc : [b, c] ∈ S) (hac : [a, c] ∈ S) (hab : [a, b] ∈ S)
    (hdrop : ∀ x ∈ DigInfSub (hyperdigraphOfSeqSet S) 2, ∀ e : dEdge V 2,
      List.ofFn (pCell V 2 e) ∈ S → e ≠ dirTriple a b c habc → x e = 0) :
    DigBasis (hyperdigraphOfSeqSet S) 2 1 (fun _ ↦ dirTriple a b c habc) :=
  let c2 : Fin 1 → dEdge V 2 := fun _ ↦ dirTriple a b c habc
  ⟨stdDigSubmoduleOrthonormalBasis (hyperdigraphOfSeqSet S) 2 c2 (fun i j _ ↦ Fin.ext (by omega))
    fun x ↦ ⟨fun hx e he ↦ if hm : List.ofFn (pCell V 2 e) ∈ S
        then hdrop x hx e hm (fun h ↦ he ⟨0, h.symm⟩)
        else ((mem_digInfSub_succ_iff S 1 x).mp hx).1 e hm,
      fun hx ↦ mem_digInfSub_of_faces c2 (fun i j _ ↦ Fin.ext (by omega))
        (fun _ ↦ by dsimp only [c2]; rw [ofFn_dirTriple]; exact hE)
        (fun _ j ↦ by rw [ofFn_seqFace_two, ofFn_dirTriple]; fin_cases j <;> assumption) hx⟩,
   fun _ ↦ coe_stdDigSubmoduleOrthonormalBasis _⟩
private theorem bmat_int {H : Hyperdigraph V} {p n0 n1 : ℕ}
    {c0 : Fin n0 → dEdge V p} {c1 : Fin n1 → dEdge V (p + 1)}
    (b0 : DigBasis H p n0 c0) (b1 : DigBasis H (p + 1) n1 c1) (B : Matrix (Fin n1) (Fin n0) ℤ)
    (hE : ∀ i k, ((AmbDigCplx V).d p (eSingle (c1 i) 1)) (c0 k) = (B i k : ℝ)) :
    leftBMat ((DigCplx H).d p) b1.1 b0.1 = B.map iCast := by
  ext i k; rw [AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbDigCplx V).d p (b1.1 i).1, (b0.1 k).1⟫_ℝ = _
  rw [b1.2 i, b0.2 k, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
  simpa only [Matrix.map_apply, Int.coe_castRingHom] using hE i k
private theorem laps01_of_int {H : Hyperdigraph V} {n0 n1 : ℕ} {verts : Fin n0 → V}
    {pairs : Fin n1 → V × V} {hp : ∀ i, (pairs i).1 ≠ (pairs i).2}
    (b0 : DigBasis H 0 n0 (fun i ↦ vertexCell (verts i)))
    (b1 : DigBasis H 1 n1 (fun i ↦ dirPair (pairs i).1 (pairs i).2 (hp i)))
    (hbot2 : DigInfSub H 2 = ⊥) (B1 : Matrix (Fin n1) (Fin n0) ℤ)
    (hE1 : ∀ i k, (if (pairs i).2 = verts k then (1 : ℤ) else 0) -
      (if (pairs i).1 = verts k then 1 else 0) = B1 i k) :
    (digLap H 0).toLinearMap.toMatrix b0.1.toBasis b0.1.toBasis = (B1ᵀ * B1).map iCast ∧
    (digLap H 1).toLinearMap.toMatrix b1.1.toBasis b1.1.toBasis = (B1 * B1ᵀ).map iCast := by
  have hB1 := bmat_int b0 b1 B1 fun i k ↦ by
    rw [ambientDig_d_zero_apply]; simpa using congrArg (Int.cast : ℤ → ℝ) (hE1 i k)
  have he : leftBMat ((DigCplx H).d 1) (emptyDigBasis H 2 hbot2) b1.1 = 0 :=
    by ext i; exact Fin.elim0 i
  exact ⟨by rw [toMatrix_hyperdigraphLaplacian_zero H b0.1 b1.1, hB1, ← Matrix.transpose_map,
      ← Matrix.map_mul],
    by rw [toMatrix_hyperdigraphLaplacian_succ H 0 b0.1 b1.1 (emptyDigBasis H 2 hbot2),
      hB1, he, Matrix.transpose_zero, Matrix.mul_zero, zero_add, ← Matrix.transpose_map,
      ← Matrix.map_mul]⟩
private theorem laps_of_int {H : Hyperdigraph V} {n0 n1 n2 : ℕ} {verts : Fin n0 → V}
    {pairs : Fin n1 → V × V} (triples : Fin n2 → V × V × V) {hp : ∀ i, (pairs i).1 ≠ (pairs i).2}
    {ht : ∀ i, (triples i).1 ≠ (triples i).2.1 ∧ (triples i).1 ≠ (triples i).2.2 ∧
      (triples i).2.1 ≠ (triples i).2.2}
    (b0 : DigBasis H 0 n0 (fun i ↦ vertexCell (verts i)))
    (b1 : DigBasis H 1 n1 (fun i ↦ dirPair (pairs i).1 (pairs i).2 (hp i)))
    (b2 : DigBasis H 2 n2 (fun i ↦ dirTriple (triples i).1 (triples i).2.1 (triples i).2.2 (ht i)))
    (hbot3 : DigInfSub H 3 = ⊥) (B1 : Matrix (Fin n1) (Fin n0) ℤ) (B2 : Matrix (Fin n2) (Fin n1) ℤ)
    (hE1 : ∀ i k, (if (pairs i).2 = verts k then (1 : ℤ) else 0) -
      (if (pairs i).1 = verts k then 1 else 0) = B1 i k)
    (hE2 : ∀ i k, (if (triples i).2.1 = (pairs k).1 ∧ (triples i).2.2 = (pairs k).2
        then (1 : ℤ) else 0) -
      (if (triples i).1 = (pairs k).1 ∧ (triples i).2.2 = (pairs k).2 then 1 else 0) +
      (if (triples i).1 = (pairs k).1 ∧ (triples i).2.1 = (pairs k).2 then 1 else 0) = B2 i k) :
    (digLap H 0).toLinearMap.toMatrix b0.1.toBasis b0.1.toBasis = (B1ᵀ * B1).map iCast ∧
    (digLap H 1).toLinearMap.toMatrix b1.1.toBasis b1.1.toBasis = (B2ᵀ * B2 + B1 * B1ᵀ).map iCast ∧
    (digLap H 2).toLinearMap.toMatrix b2.1.toBasis b2.1.toBasis = (B2 * B2ᵀ).map iCast :=
  have hB1 := bmat_int b0 b1 B1 fun i k ↦ by
    rw [ambientDig_d_zero_apply]; simpa using congrArg (Int.cast : ℤ → ℝ) (hE1 i k)
  have hB2 := bmat_int b1 b2 B2 fun i k ↦ by
    rw [ambientDig_d_one_apply]; simpa using congrArg (Int.cast : ℤ → ℝ) (hE2 i k)
  have he : leftBMat ((DigCplx H).d 2) (emptyDigBasis H 3 hbot3) b2.1 = 0 :=
    by ext i; exact Fin.elim0 i
  ⟨by rw [toMatrix_hyperdigraphLaplacian_zero H b0.1 b1.1, hB1, ← Matrix.transpose_map,
      ← Matrix.map_mul],
    by rw [toMatrix_hyperdigraphLaplacian_succ H 0 b0.1 b1.1 b2.1, hB1, hB2, ← Matrix.transpose_map,
      ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
      ← Matrix.map_add (⇑iCast) (map_add iCast)],
    by rw [toMatrix_hyperdigraphLaplacian_succ H 1 b1.1 b2.1 (emptyDigBasis H 3 hbot3), hB2, he,
      Matrix.transpose_zero, Matrix.mul_zero, zero_add, ← Matrix.transpose_map, ← Matrix.map_mul]⟩
private theorem lap0_bot_int (H : Hyperdigraph V) {n0 : ℕ}
    (b0 : OrthonormalBasis (Fin n0) ℝ ((DigCplx H).chain 0)) (hbot1 : DigInfSub H 1 = ⊥) :
    (digLap H 0).toLinearMap.toMatrix b0.toBasis b0.toBasis =
      (0 : Matrix (Fin n0) (Fin n0) ℤ).map iCast := by
  have he : leftBMat ((DigCplx H).d 0) (emptyDigBasis H 1 hbot1) b0 = 0 :=
    by ext i; exact Fin.elim0 i
  rw [toMatrix_hyperdigraphLaplacian_zero H b0 (emptyDigBasis H 1 hbot1), he, Matrix.transpose_zero,
    Matrix.mul_zero]; ext i j; simp
private theorem betti_bot {H : Hyperdigraph V} {p : ℕ} (hbot : DigInfSub H p = ⊥) :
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
private theorem hyp_eq_dig_of_sorted {E : Finset (Finset V)} {S : Finset (List V)}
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
        Finset.ext fun v ↦ (mem_cell_ofFn (σ, c) v).trans List.mem_toFinset.symm
      exact hcs ▸ (mem_hypOfFinsets_edgeSet E _).mpr (h.2.2.1 _ hc)
    · rintro ⟨t, htE, rfl⟩; obtain ⟨l, hlS, rfl⟩ := h.2.2.2 t htE
      obtain ⟨hne, hnd⟩ := h.2.1 l hlS
      let pe := (directedHyperedgeEquivSeq V).symm ⟨l, hne, hnd⟩
      have hl : List.ofFn (pCell V pe.1 pe.2) = l :=
        (directedHyperedgeEquivSeq_apply_val pe.2).symm.trans
          (congrArg Subtype.val ((directedHyperedgeEquivSeq V).apply_symm_apply ⟨l, hne, hnd⟩))
      refine ⟨pe.1, pe.2.1, pe.2.2, ?_, ?_⟩
      · change List.ofFn (pCell V pe.1 pe.2) ∈ S; rwa [hl]
      · congr 1; ext v; exact (mem_cell_ofFn pe.2 v).trans (by rw [hl, List.mem_toFinset])
  have hS : ∀ p, List.ofFn (ascEig (hypLap (hypOfFinsets E) p) (isSymHypLap _ p)) =
      List.ofFn (ascEig (digLap H p) (isSymDigLap H p)) := fun p ↦ by
    let P : PersistenceHyperdigraph V := ⟨fun _ ↦ H, fun _ _ _ ↦ le_rfl⟩
    have hP : P.IsUndirected := fun _ ↦ hU
    have hfin : Module.finrank ℝ ((DigCplx H).chain p) =
        Module.finrank ℝ ((HypCplx (hypOfFinsets E)).chain p) := by
      rw [← hred]; exact (undirectedHyperdigraphHilbertChainEquiv (hP 0) p).toLinearEquiv.finrank_eq
    refine (ofFn_cast hfin fun k ↦ ?_).symm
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
end FintypeHelpers
end LinearHelpers
end Helpers

/-! ### 2. Volume-based filtration example (Section 4.2, `example:volume`, `Table 4`) -/

section VolumeExample
/-- Vertex coordinates `v₀ = (0, 0)`, `v₁ = (1, 2)`, `v₂ = (2, 1)` in `ℝ²` (`example:volume`). -/
@[expose] def volExCoords : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0] | 1 => WithLp.toLp 2 ![1, 2] | 2 => WithLp.toLp 2 ![2, 1]
/-- Directed hyperedge sequences `{(0), (1), (2), (0, 1), (1, 2), (0, 2), (0, 1, 2)}` on `Fin 3`.
-/
@[expose] def volExSeqs : Finset (List (Fin 3)) :=
  {[0], [1], [2], [0, 1], [1, 2], [0, 2], [0, 1, 2]}
/-- Three-vertex hyperdigraph for the volume-based filtration example (`example:volume`). -/
@[expose] def volEx : Hyperdigraph (Fin 3) := hyperdigraphOfSeqSet volExSeqs
/-- Directed sequences at stage `t = 0`: `{(0), (1), (2)}`. -/
@[expose] def volStage0Seqs : Finset (List (Fin 3)) := {[0], [1], [2]}
/-- Directed sequences at stage `t = √2`: `{(0), (1), (2), (1, 2)}`. -/
@[expose] def volStage1Seqs : Finset (List (Fin 3)) := {[0], [1], [2], [1, 2]}
/-- Directed sequences at stage `t = √3`: `{(0), (1), (2), (1, 2), (0, 1, 2)}`. -/
@[expose] def volStage2Seqs : Finset (List (Fin 3)) := {[0], [1], [2], [1, 2], [0, 1, 2]}
private theorem volFun_dirPair_eq (a b : Fin 3) (hab : a ≠ b) :
    volumeFiltrationFun volExCoords ⟨1, dirPair a b hab⟩ =
      √((volExCoords b 0 - volExCoords a 0) ^ 2 + (volExCoords b 1 - volExCoords a 1) ^ 2) := by
  rw [volumeFiltrationFun_succ_eq, abs_det_edgeDiffGram, edgeDiffGram_eq_transpose_mul,
    Matrix.det_fin_one, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.succ_zero_eq_one, PiLp.sub_apply,
    permCell_dirPair hab 0, permCell_dirPair hab 1, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← sq, ← sq, Real.sqrt_eq_rpow]; congr 1; norm_num
/-- Volume-based filtration value `f(v) = 0` on every `0`-hyperedge. -/
theorem volEx_volumeFun_zero (v : Fin 3) :
    volumeFiltrationFun volExCoords ⟨0, vertexCell v⟩ = 0 := volumeFiltrationFun_zero volExCoords _
/-- Exact filtration value `f(0, 1) = √5`. -/
theorem volEx_volumeFun_01 : volumeFiltrationFun volExCoords ⟨1, dirPair 0 1 (by decide)⟩ = √5 :=
  by rw [volFun_dirPair_eq]; norm_num [volExCoords]
/-- Exact filtration value `f(0, 2) = √5`. -/
theorem volEx_volumeFun_02 : volumeFiltrationFun volExCoords ⟨1, dirPair 0 2 (by decide)⟩ = √5 :=
  by rw [volFun_dirPair_eq]; norm_num [volExCoords]
/-- Exact filtration value `f(1, 2) = √2`. -/
theorem volEx_volumeFun_12 : volumeFiltrationFun volExCoords ⟨1, dirPair 1 2 (by decide)⟩ = √2 :=
  by rw [volFun_dirPair_eq]; norm_num [volExCoords]
/-- Exact filtration value `f(0, 1, 2) = √3` from `det(Aᵀ A) = 9` and `9^(1/4) = √3`. -/
theorem volEx_volumeFun_012 :
    volumeFiltrationFun volExCoords ⟨2, dirTriple 0 1 2 (by decide)⟩ = √3 := by
  rw [volumeFiltrationFun_succ_eq, abs_det_edgeDiffGram, edgeDiffGram_eq_transpose_mul,
    Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, PiLp.sub_apply,
    permCell_dirTriple (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num [volExCoords]; rw [Real.sqrt_eq_rpow, show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num,
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; norm_num
private def volThresh : Fin 4 → ℝ := ![0, √2, √3, √5]
private def volStageSeqs : Fin 4 → Finset (List (Fin 3)) :=
  ![volStage0Seqs, volStage1Seqs, volStage2Seqs, volExSeqs]
private theorem volExStage_eq (k : Fin 4) :
    volumePersistenceHyperdigraph volEx volExCoords (volThresh k) =
      hyperdigraphOfSeqSet (volStageSeqs k) := by
  have ht0 : 0 ≤ volThresh k := by fin_cases k <;> dsimp [volThresh] <;> positivity
  have h23 : √2 < √3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h35 : √3 < √5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmem {p : ℕ} (e : dEdge (Fin 3) p) (hm : List.ofFn (pCell (Fin 3) p e) ∈ volExSeqs) :
      volumeFiltrationFun volExCoords ⟨p, e⟩ ≤ volThresh k ↔
        List.ofFn (pCell (Fin 3) p e) ∈ volStageSeqs k := by
    have h12 {a b : Fin 3} (hab : a ≠ b) {r : ℝ}
        (hf : volumeFiltrationFun volExCoords ⟨1, dirPair a b hab⟩ = r)
        (ht : r ≤ volThresh k ↔ [a, b] ∈ volStageSeqs k) {e' : dEdge (Fin 3) 1}
        (hl : List.ofFn (pCell (Fin 3) 1 e') = [a, b]) :
        volumeFiltrationFun volExCoords ⟨1, e'⟩ ≤ volThresh k ↔
          List.ofFn (pCell (Fin 3) 1 e') ∈ volStageSeqs k := by
      rw [hl, dirPair_eq_of_ofFn hab hl, hf]; exact ht
    rcases p with _ | _ | _ | n
    · rw [eq_vertexCell e, ofFn_vertexCell, volumeFiltrationFun_zero]
      exact ⟨fun _ ↦ by
        generalize pCell (Fin 3) 0 e 0 = v; fin_cases k <;> fin_cases v <;> decide, fun _ ↦ ht0⟩
    · have h5 {a b : Fin 3} (hab : a ≠ b) (hl : List.ofFn (pCell (Fin 3) 1 e) = [a, b])
          (hf : volumeFiltrationFun volExCoords ⟨1, dirPair a b hab⟩ = √5)
          (hc : √5 ≤ volThresh k ↔ [a, b] ∈ volStageSeqs k) := h12 hab hf hc hl
      rcases (by decide : ∀ l ∈ volExSeqs, l.length = 2 → l = [0, 1] ∨ l = [1, 2] ∨ l = [0, 2])
        _ hm (by simp) with hl | hl | hl
      · exact h5 (by decide) hl volEx_volumeFun_01 (by fin_cases k <;> simp [volThresh,
          volStageSeqs, volStage0Seqs, volStage1Seqs, volStage2Seqs, volExSeqs] <;> linarith)
      · exact h12 (by decide) volEx_volumeFun_12 (by fin_cases k <;> simp [volThresh,
          volStageSeqs, volStage0Seqs, volStage1Seqs, volStage2Seqs, volExSeqs,
          (by positivity : (0 : ℝ) < √2).not_ge, h23.le, (h23.trans h35).le]) hl
      · exact h5 (by decide) hl volEx_volumeFun_02 (by fin_cases k <;> simp [volThresh,
          volStageSeqs, volStage0Seqs, volStage1Seqs, volStage2Seqs, volExSeqs] <;> linarith)
    · have hl := (by decide : ∀ l ∈ volExSeqs, l.length = 3 → l = [0, 1, 2]) _ hm (by simp)
      rw [hl, dirTriple_eq_of_ofFn (by decide) hl, volEx_volumeFun_012]
      fin_cases k <;> simp [volThresh, volStageSeqs, volStage0Seqs, volStage1Seqs, volStage2Seqs,
        volExSeqs, (by positivity : (0 : ℝ) < √3).not_ge, h23.not_ge, h35.le]
    · exact absurd ((by decide : ∀ l ∈ volExSeqs, l.length ≤ 3) _ hm)
        (by rw [List.length_ofFn]; omega)
  ext ⟨p, e⟩; rw [volumePersistenceHyperdigraph_apply, mem_sublevelHyperdigraph_edgeSet]
  change (List.ofFn (pCell (Fin 3) p e) ∈ volExSeqs ∧ _) ↔ _
  have hsub : volStageSeqs k ⊆ volExSeqs := by fin_cases k <;> decide
  exact ⟨fun ⟨hm, hle⟩ ↦ (hmem e hm).mp hle, fun hmS ↦ ⟨hsub hmS, (hmem e (hsub hmS)).mpr hmS⟩⟩
/-- Stage `t = 0` of `volumePersistenceHyperdigraph volEx volExCoords`. -/
theorem volEx_stage_zero : volumePersistenceHyperdigraph volEx volExCoords 0 =
    hyperdigraphOfSeqSet volStage0Seqs := volExStage_eq 0
/-- Stage `t = √2` of `volumePersistenceHyperdigraph volEx volExCoords`. -/
theorem volEx_stage_sqrt2 : volumePersistenceHyperdigraph volEx volExCoords √2 =
    hyperdigraphOfSeqSet volStage1Seqs := volExStage_eq 1
/-- Stage `t = √3` of `volumePersistenceHyperdigraph volEx volExCoords`. -/
theorem volEx_stage_sqrt3 : volumePersistenceHyperdigraph volEx volExCoords √3 =
    hyperdigraphOfSeqSet volStage2Seqs := volExStage_eq 2
/-- Stage `t = √5` of `volumePersistenceHyperdigraph volEx volExCoords` equals `volEx`. -/
theorem volEx_stage_sqrt5 : volumePersistenceHyperdigraph volEx volExCoords √5 = volEx :=
  volExStage_eq 3
private def vol_b0 (S : Finset (List (Fin 3))) (h0 : ∀ v : Fin 3, [v] ∈ S) :=
  seq_b0 S id Function.injective_id (fun v ↦ ⟨fun _ ↦ ⟨v, rfl⟩, fun _ ↦ h0 v⟩)
/-- Volume-based filtration Betti numbers and Laplacian spectra at `t = 0`: `β = (3, 0, 0)` (and
`β_p = 0` for `p ≥ 3`) and `Spec(L_0) = {0, 0, 0}`. -/
theorem volEx_stage_zero_betti_spectrum :
    let H := volumePersistenceHyperdigraph volEx volExCoords 0
    List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 0, 0] ∧
      hyperdigraphBetti H ℝ 0 = 3 ∧ (∀ p ≥ 1, hyperdigraphBetti H ℝ p = 0) := by
  rw [volEx_stage_zero]; let b0 := vol_b0 volStage0Seqs (fun v ↦ by fin_cases v <;> decide)
  have hs0 := spec_int _ 0 3 b0.1 (lap0_bot_int _ b0.1
    (bot_of_len volStage0Seqs (k := 1) (m := 1) (by decide) (by omega)))
    ![![1,0,0], ![0,1,0], ![0,0,1]] ![0,0,0] ![0,0,0] 3 (by decide)
  exact ⟨by simpa [List.ofFn_succ] using hs0.1, hs0.2,
    fun p hp ↦ betti_bot (bot_of_len volStage0Seqs (k := 1) (by decide) (by omega))⟩
private theorem volStage12_betti_spectrum (S : Finset (List (Fin 3)))
    (hchk : S ⊆ volExSeqs ∧ (∀ v : Fin 3, [v] ∈ S) ∧ [1, 2] ∈ S ∧
      (∀ l ∈ S, l.length = 2 → l = [1, 2])) (hbot2 : DigInfSub (hyperdigraphOfSeqSet S) 2 = ⊥) :
    let H := hyperdigraphOfSeqSet S
    List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 0, 2] ∧
      List.ofFn (ascEig (digLap H 1) (isSymDigLap H 1)) = [2] ∧
      hyperdigraphBetti H ℝ 0 = 2 ∧ (∀ p ≥ 1, hyperdigraphBetti H ℝ p = 0) := by
  rcases hchk with ⟨hS, h0, h12, h1⟩; intro H; let b0 := vol_b0 S h0
  let b1 := seq_b1 S ![(1, 2)] (fun i ↦ by fin_cases i; decide) (fun i j _ ↦ Fin.ext (by omega))
    (fun _ ↦ ⟨h0 _, h0 _⟩) (fun i ↦ by fin_cases i; exact h12)
    (fun _ _ _ hm he ↦ absurd ⟨0, (dirPair_eq_of_ofFn (by decide) (h1 _ hm (by simp))).symm⟩ he)
  obtain ⟨hL0, hL1⟩ := laps01_of_int b0 b1 hbot2 !![0, -1, 1]
    (fun i k ↦ by fin_cases i; fin_cases k <;> decide)
  have hs0 := spec_int H 0 3 b0.1 hL0 ![![0,-1,1], ![1,0,0], ![0,1,1]]
    ![2,0,0] ![0,0,2] 2 (by decide)
  have hs1 := spec_int H 1 1 b1.1 hL1 ![![1]] ![2] ![2] 0 (by decide)
  refine ⟨by simpa [List.ofFn_succ] using hs0.1, by simpa [List.ofFn_succ] using hs1.1, hs0.2,
    fun p hp ↦ ?_⟩
  rcases p with _ | _ | _ | n; exacts [by omega, hs1.2, betti_bot hbot2,
    betti_bot (bot_of_len S (k := 3) (fun l hl ↦ (by decide : ∀ t ∈ volExSeqs, t.length ≤ 3) l
      (hS hl)) (by omega))]
/-- Volume-based filtration Betti numbers and Laplacian spectra at `t = √2`: `β = (2, 0, 0)`,
`Spec(L_0) = {0, 0, 2}`, and `Spec(L_1) = {2}`. -/
theorem volEx_stage_sqrt2_betti_spectrum :
    let H := volumePersistenceHyperdigraph volEx volExCoords √2
    List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 0, 2] ∧
      List.ofFn (ascEig (digLap H 1) (isSymDigLap H 1)) = [2] ∧
      hyperdigraphBetti H ℝ 0 = 2 ∧ (∀ p ≥ 1, hyperdigraphBetti H ℝ p = 0) :=
  volEx_stage_sqrt2 ▸ volStage12_betti_spectrum volStage1Seqs (by decide)
    (bot_of_len volStage1Seqs (k := 2) (by decide) (by omega))
/-- At `t = √3`, the directed `2`-hyperedge `(0, 1, 2)` drops out of `Ω_2` because its face
`(0, 2)` is absent at `t = √3`. -/
theorem volEx_stage_sqrt3_chain_two_drop :
    DigInfSub (volumePersistenceHyperdigraph volEx volExCoords √3) 2 = ⊥ := by
  rw [volEx_stage_sqrt3, eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; ext e
  rcases eq_dirTriple_ex e with ⟨a, b, c, habc, rfl⟩
  by_cases he : List.ofFn (pCell (Fin 3) 2 (dirTriple a b c habc)) ∈ volStage2Seqs
  · rw [ofFn_dirTriple] at he
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 1 ∧ c = 2 := by
      revert he; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    exact dirCoord_eq_zero_of_unique_coboundary hx (dirTriple 0 1 2 habc) (dirPair 0 2 (by decide))
      (by rw [ofFn_dirPair]; decide) (fun _ he'E _ ↦ dirTriple_eq_of_ofFn habc
        ((by decide : ∀ l ∈ volStage2Seqs, l.length = 3 → l = [0, 1, 2]) _ he'E (by simp)))
      (by rw [ambientDig_d_one_apply]; simp [Fin.ext_iff])
  · exact ((mem_digInfSub_succ_iff volStage2Seqs 1 x).mp hx).1 _ he
/-- Volume-based filtration Betti numbers and Laplacian spectra at `t = √3`: `β = (2, 0, 0)`,
`Spec(L_0) = {0, 0, 2}`, and `Spec(L_1) = {2}` (identical to `t = √2` since `(0, 1, 2)` drops out of
`Ω_2`). -/
theorem volEx_stage_sqrt3_betti_spectrum :
    let H := volumePersistenceHyperdigraph volEx volExCoords √3
    List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 0, 2] ∧
      List.ofFn (ascEig (digLap H 1) (isSymDigLap H 1)) = [2] ∧
      hyperdigraphBetti H ℝ 0 = 2 ∧ (∀ p ≥ 1, hyperdigraphBetti H ℝ p = 0) :=
  volEx_stage_sqrt3 ▸ volStage12_betti_spectrum volStage2Seqs (by decide)
    (volEx_stage_sqrt3 ▸ volEx_stage_sqrt3_chain_two_drop)
/-- Volume-based filtration Betti numbers and Laplacian spectra at `t = √5`: `β = (1, 0, 0)`,
`Spec(L_0) = {0, 3, 3}`, `Spec(L_1) = {3, 3, 3}`, and `Spec(L_2) = {3}`. -/
theorem volEx_stage_sqrt5_betti_spectrum :
    let H := volumePersistenceHyperdigraph volEx volExCoords √5
    List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 3, 3] ∧
      List.ofFn (ascEig (digLap H 1) (isSymDigLap H 1)) = [3, 3, 3] ∧
      List.ofFn (ascEig (digLap H 2) (isSymDigLap H 2)) = [3] ∧
      hyperdigraphBetti H ℝ 0 = 1 ∧ (∀ p ≥ 1, hyperdigraphBetti H ℝ p = 0) := by
  rw [volEx_stage_sqrt5]; let b0 := vol_b0 volExSeqs (fun v ↦ by fin_cases v <;> decide)
  let p1 : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (1, 2), (0, 2)]
  let b1 := seq_b1 volExSeqs p1 (fun i ↦ by fin_cases i <;> decide)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [p1])
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun _ _ _ hm he ↦ by
      rcases (by decide : ∀ l ∈ volExSeqs, l.length = 2 →
          l = [0, 1] ∨ l = [1, 2] ∨ l = [0, 2]) _ hm (by simp) with h | h | h
      exacts [absurd ⟨0, (dirPair_eq_of_ofFn (by decide) h).symm⟩ he,
        absurd ⟨1, (dirPair_eq_of_ofFn (by decide) h).symm⟩ he,
        absurd ⟨2, (dirPair_eq_of_ofFn (by decide) h).symm⟩ he])
  let b2 := seq_b2_one volExSeqs 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    fun _ _ _ hm hne ↦ absurd (dirTriple_eq_of_ofFn (by decide)
      ((by decide : ∀ l ∈ volExSeqs, l.length = 3 → l = [0, 1, 2]) _ hm (by simp))) hne
  obtain ⟨hL0, hL1, hL2⟩ := laps_of_int (fun _ ↦ (0, 1, 2)) b0 b1 b2
    (bot_of_len volExSeqs (k := 3) (by decide) (by omega)) !![-1, 1, 0; 0, -1, 1; -1, 0, 1]
    !![1, 1, -1] (fun i k ↦ by fin_cases i <;> fin_cases k <;> decide)
    (fun i k ↦ by fin_cases i; fin_cases k <;> decide)
  have hs0 := spec_int volEx 0 3 b0.1 hL0 ![![1,-2,1], ![1,0,-1], ![1,1,1]] ![3,3,0] ![0,3,3] 1
    (by decide)
  have hs1 := spec_int volEx 1 3 b1.1 hL1 ![![1,0,0], ![0,1,0], ![0,0,1]] ![3,3,3] ![3,3,3] 0
    (by decide)
  have hs2 := spec_int volEx 2 1 b2.1 hL2 ![![1]] ![3] ![3] 0 (by decide)
  refine ⟨by simpa [List.ofFn_succ] using hs0.1, by simpa [List.ofFn_succ] using hs1.1,
    by simpa [List.ofFn_succ] using hs2.1, hs0.2, fun p hp ↦ ?_⟩
  rcases p with _ | _ | _ | n
  exacts [by omega, hs1.2, hs2.2, betti_bot (bot_of_len volExSeqs (k := 3) (by decide) (by omega))]
end VolumeExample

/-! ### 3. Six-vertex distance filtration example (Section 4.3, `figure:persistence_example`) -/

section DistanceExample
/-- Auxiliary radical `√2303 / 12` appearing in the explicit planar coordinates of Section 4.3. -/
@[expose] def distExSq : ℝ := Real.sqrt 2303 / 12
/-- Explicit planar coordinates `v₀, …, v₅ ∈ ℝ²` realizing the Section 4.3 distances (`D_{45} =
D_{12} = 6`, `D_{05} = D_{01} = D_{23} = D_{34} = √5`, `D_{24} = D_{15} = 4`, `D_{25} = √51`,
`D_{14} = √53`, and `4 < D_{02} ≤ 6`). -/
@[expose] def distExCoords : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1 / 24 + distExSq / 4, 2 - distExSq / 2 + 1 / 48]
  | 1 => WithLp.toLp 2 ![0, 2] | 2 => WithLp.toLp 2 ![6, 2]
  | 3 => WithLp.toLp 2 ![6 + 1 / 24 + distExSq / 4, 2 - distExSq / 2 + 1 / 48]
  | 4 => WithLp.toLp 2 ![6 + 1 / 12, 2 - distExSq] | 5 => WithLp.toLp 2 ![1 / 12, 2 - distExSq]
/-- Undirected hyperedges of stage `H_1` (`t = 0`). -/
@[expose] def distHypStage0Edges : Finset (Finset (Fin 6)) := {{1}, {2}, {3}, {4}, {5}}
/-- Undirected hyperedges of stage `H_2` (`t = √5`). -/
@[expose] def distHypStage1Edges : Finset (Finset (Fin 6)) :=
  {{1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {3, 4}}
/-- Undirected hyperedges of stage `H_3` (`t = 4`). -/
@[expose] def distHypStage2Edges : Finset (Finset (Fin 6)) :=
  {{1}, {2}, {3}, {4}, {5}, {0, 1}, {2, 3}, {2, 4}, {3, 4}, {0, 1, 5}, {2, 3, 4}}
/-- Undirected hyperedges of stage `H_4` (`t = 6`). -/
@[expose] def distHypStage3Edges : Finset (Finset (Fin 6)) :=
  {{1}, {2}, {3}, {4}, {5}, {0, 1}, {1, 2}, {2, 3}, {2, 4}, {3, 4}, {0, 1, 2}, {0, 1, 5}, {2, 3, 4}}
/-- Directed sequences of stage `H⃗_1` (`t = 0`). -/
@[expose] def distDigStage0Seqs : Finset (List (Fin 6)) := {[1], [2], [3], [4], [5]}
/-- Directed sequences of stage `H⃗_2` (`t = √5`). -/
@[expose] def distDigStage1Seqs : Finset (List (Fin 6)) :=
  {[1], [2], [3], [4], [5], [0, 1], [2, 3], [3, 4]}
/-- Directed sequences of stage `H⃗_3` (`t = 4`). -/
@[expose] def distDigStage2Seqs : Finset (List (Fin 6)) :=
  {[1], [2], [3], [4], [5], [0, 1], [2, 3], [2, 4], [3, 4], [0, 5, 1], [2, 3, 4]}
/-- Directed sequences of stage `H⃗_4` (`t = 6`). -/
@[expose] def distDigStage3Seqs : Finset (List (Fin 6)) :=
  {[1], [2], [3], [4], [5], [0, 1], [1, 2], [2, 1], [2, 3], [2, 4], [3, 4],
   [0, 1, 2], [0, 5, 1], [2, 3, 4]}
/-- Exact Euclidean distances realized by `distExCoords`. -/
theorem distEx_distances :
    dist (distExCoords 0) (distExCoords 1) = √5 ∧ dist (distExCoords 0) (distExCoords 5) = √5 ∧
      dist (distExCoords 2) (distExCoords 3) = √5 ∧ dist (distExCoords 3) (distExCoords 4) = √5 ∧
      dist (distExCoords 1) (distExCoords 5) = 4 ∧ dist (distExCoords 2) (distExCoords 4) = 4 ∧
      dist (distExCoords 1) (distExCoords 2) = 6 ∧ dist (distExCoords 4) (distExCoords 5) = 6 ∧
      dist (distExCoords 2) (distExCoords 5) = √51 ∧ dist (distExCoords 1) (distExCoords 4) = √53 ∧
      (4 < dist (distExCoords 0) (distExCoords 2) ∧
        dist (distExCoords 0) (distExCoords 2) ≤ 6) := by
  have hsq : distExSq ^ 2 = 2303 / 144 := by
    rw [distExSq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hb1 : (7 / 2 : ℝ) < distExSq := by
    have : (42 : ℝ) < √2303 := Real.lt_sqrt_of_sq_lt (by norm_num); dsimp [distExSq]; linarith
  have hb2 : distExSq < 4 := by
    have : √2303 < 48 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); dsimp [distExSq]; linarith
  have hdsq (i j : Fin 6) : dist (distExCoords i) (distExCoords j) ^ 2 =
      (distExCoords i 0 - distExCoords j 0) ^ 2 + (distExCoords i 1 - distExCoords j 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]
  have hd {i j : Fin 6} {r : ℝ} (h : (distExCoords i 0 - distExCoords j 0) ^ 2 +
      (distExCoords i 1 - distExCoords j 1) ^ 2 = r) :
      dist (distExCoords i) (distExCoords j) = √r :=
    by rw [← (hdsq _ _).trans h, Real.sqrt_sq dist_nonneg]
  have h02sq : dist (distExCoords 0) (distExCoords 2) ^ 2 = 81 / 2 - 3 * distExSq := by
    rw [hdsq]; simp [distExCoords]; ring_nf; linarith [hsq]
  have hs4 : Real.sqrt 16 = 4 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hs6 : Real.sqrt 36 = 6 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
  refine ⟨hd ?_, hd ?_, hd ?_, hd ?_, (hd ?_).trans hs4, (hd ?_).trans hs4, (hd ?_).trans hs6,
    (hd ?_).trans hs6, hd ?_, hd ?_,
    ⟨by nlinarith [dist_nonneg (x := distExCoords 0) (y := distExCoords 2), h02sq, hb2],
     by nlinarith [dist_nonneg (x := distExCoords 0) (y := distExCoords 2), h02sq, hb1]⟩⟩ <;>
    simp [distExCoords] <;> ring_nf <;> linarith [hsq]
private def distExThresh : Fin 5 → ℝ := ![0, √5, 4, 6, √53]
private def distHypStageEdges : Fin 5 → Finset (Finset (Fin 6)) :=
  ![distHypStage0Edges, distHypStage1Edges, distHypStage2Edges, distHypStage3Edges, ex2Edges]
private def distDigStageSeqs : Fin 5 → Finset (List (Fin 6)) :=
  ![distDigStage0Seqs, distDigStage1Seqs, distDigStage2Seqs, distDigStage3Seqs, ex2DigSeqs]
private theorem distEx_finset_le_iff (k : Fin 5) {s : Finset (Fin 6)} (hs : s ∈ ex2Edges) :
    (∀ u ∈ s, ∀ v ∈ s, dist (distExCoords u) (distExCoords v) ≤ distExThresh k) ↔
      s ∈ distHypStageEdges k := by
  obtain ⟨d01, d05, d23, d34, d15, d24, d12, _, d25, d14, _, hd02⟩ := distEx_distances
  have h54 : √5 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h651 : (6 : ℝ) < √51 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h5153 : √51 < √53 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht0 : 0 ≤ distExThresh k := by fin_cases k <;> dsimp [distExThresh] <;> positivity
  have hs54 := h54.le; have hs56 := h54.le.trans (by norm_num : (4 : ℝ) ≤ 6)
  have hs653 := (h651.trans h5153).le
  have hs453 : (4 : ℝ) ≤ √53 := (by norm_num : (4 : ℝ) ≤ 6).trans hs653
  have dt {a b c : Fin 6} {r : ℝ} (hab : dist (distExCoords a) (distExCoords b) ≤ r)
      (hac : dist (distExCoords a) (distExCoords c) ≤ r)
      (hbc : dist (distExCoords b) (distExCoords c) ≤ r)
      (hm : dist (distExCoords a) (distExCoords c) = r ∨
        dist (distExCoords b) (distExCoords c) = r) :
      (∀ u ∈ ({a, b, c} : Finset (Fin 6)), ∀ v ∈ ({a, b, c} : Finset (Fin 6)),
        dist (distExCoords u) (distExCoords v) ≤ distExThresh k) ↔ r ≤ distExThresh k :=
    ⟨fun h ↦ hm.elim (fun e ↦ e ▸ h a (by simp) c (by simp))
        (fun e ↦ e ▸ h b (by simp) c (by simp)), fun h u hu v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | simp [ht0] | exact hab.trans h | exact hac.trans h | exact hbc.trans h |
          (rw [dist_comm]; exact hab.trans h) | (rw [dist_comm]; exact hac.trans h) |
          (rw [dist_comm]; exact hbc.trans h)⟩
  have dp {a b : Fin 6} {r : ℝ} (hd : dist (distExCoords a) (distExCoords b) = r) :
      (∀ u ∈ ({a, b} : Finset (Fin 6)), ∀ v ∈ ({a, b} : Finset (Fin 6)),
        dist (distExCoords u) (distExCoords v) ≤ distExThresh k) ↔ r ≤ distExThresh k := by
    simpa [Finset.pair_comm, Finset.insert_eq_self] using
      dt (a := a) (b := a) (c := b) (by simp [← hd]) hd.le hd.le (Or.inl hd)
  have sg {v : Fin 6} (hv : ({v} : Finset (Fin 6)) ∈ distHypStageEdges k) :
      (∀ x ∈ ({v} : Finset (Fin 6)), ∀ y ∈ ({v} : Finset (Fin 6)),
        dist (distExCoords x) (distExCoords y) ≤ distExThresh k) ↔
        ({v} : Finset (Fin 6)) ∈ distHypStageEdges k :=
    ⟨fun _ ↦ hv, fun _ x hx y hy ↦ by
      simp only [Finset.mem_singleton] at hx hy; subst hx; subst hy; simp [ht0]⟩
  have hb5 : √5 ≤ distExThresh k ↔ 1 ≤ k.1 := by fin_cases k <;>
    simp [distExThresh, (by positivity : (0 : ℝ) < √5).not_ge, hs54, hs56, hs56.trans hs653]
  have hb4 : 4 ≤ distExThresh k ↔ 2 ≤ k.1 :=
    by fin_cases k <;> simp [distExThresh, h54.not_ge, (by norm_num : (4 : ℝ) ≤ 6), hs453]
  have hb6 : 6 ≤ distExThresh k ↔ 3 ≤ k.1 :=
    by fin_cases k <;> simp [distExThresh, (by norm_num : ¬ (6 : ℝ) ≤ 4), hs653]; linarith
  have hb51 : √51 ≤ distExThresh k ↔ 4 ≤ k.1 :=
    by fin_cases k <;> simp [distExThresh, h5153.le] <;> linarith
  have hb53 : √53 ≤ distExThresh k ↔ 4 ≤ k.1 := by fin_cases k <;> simp [distExThresh] <;> linarith
  fin_cases hs
  · exact sg (by fin_cases k <;> decide)
  · exact sg (by fin_cases k <;> decide)
  · exact sg (by fin_cases k <;> decide)
  · exact sg (by fin_cases k <;> decide)
  · exact sg (by fin_cases k <;> decide)
  · exact (dp d01).trans (hb5.trans (by fin_cases k <;> decide))
  · exact (dp d12).trans (hb6.trans (by fin_cases k <;> decide))
  · exact (dp d14).trans (hb53.trans (by fin_cases k <;> decide))
  · exact (dp d23).trans (hb5.trans (by fin_cases k <;> decide))
  · exact (dp d24).trans (hb4.trans (by fin_cases k <;> decide))
  · exact (dp d25).trans (hb51.trans (by fin_cases k <;> decide))
  · exact (dp d34).trans (hb5.trans (by fin_cases k <;> decide))
  · exact (dt (d01.le.trans hs56) hd02 d12.le (Or.inr d12)).trans
      (hb6.trans (by fin_cases k <;> decide))
  · exact (dt (d01.le.trans hs54) (d05.le.trans hs54) d15.le (Or.inr d15)).trans
      (hb4.trans (by fin_cases k <;> decide))
  · exact (dt (d12.le.trans hs653) d14.le (d24.le.trans hs453) (Or.inl d14)).trans
      (hb53.trans (by fin_cases k <;> decide))
  · exact (dt (d23.le.trans hs54) d24.le (d34.le.trans hs54) (Or.inl d24)).trans
      (hb4.trans (by fin_cases k <;> decide))
private theorem distHypStage_of_fin5 (k : Fin 5) :
    distancePersistenceHypergraph hypergraphEx2 distExCoords (distExThresh k) =
      hypOfFinsets (distHypStageEdges k) := by
  have hsub : distHypStageEdges k ⊆ ex2Edges := by fin_cases k <;> decide
  ext s; · rw [distancePersistenceHypergraph_apply, distanceHypergraph_vertexSet,
    hypergraphEx2_vertexSet]; rfl
  rw [distancePersistenceHypergraph_apply, mem_distanceHypergraph_edgeSet,
    ← (Set.finite_univ.subset (Set.subset_univ s)).coe_toFinset, mem_hypergraphEx2_edgeSet,
    mem_hypOfFinsets_edgeSet]
  exact ⟨fun ⟨hs, hle⟩ ↦ (distEx_finset_le_iff k hs).mp hle,
    fun hsE ↦ ⟨hsub hsE, (distEx_finset_le_iff k (hsub hsE)).mpr hsE⟩⟩
private theorem distDigStage_of_fin5 (k : Fin 5) :
    distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords (distExThresh k) =
      hyperdigraphOfSeqSet (distDigStageSeqs k) := by
  have hsub : distDigStageSeqs k ⊆ ex2DigSeqs := by fin_cases k <;> decide
  have hSE : ∀ l ∈ ex2DigSeqs, l ∈ distDigStageSeqs k ↔ l.toFinset ∈ distHypStageEdges k :=
    by fin_cases k <;> decide
  ext ⟨p, e⟩; rw [distancePersistenceHyperdigraph_apply, mem_sublevelHyperdigraph_edgeSet]
  change (List.ofFn (pCell (Fin 6) p e) ∈ ex2DigSeqs ∧
    edgeMaxPairwiseDist distExCoords ⟨p, e⟩ ≤ distExThresh k) ↔
    List.ofFn (pCell (Fin 6) p e) ∈ distDigStageSeqs k
  have hcs : e.2.1.1 = (List.ofFn (pCell (Fin 6) p e)).toFinset :=
    Finset.ext fun v ↦ (mem_cell_ofFn e v).trans List.mem_toFinset.symm
  have hle (hm : List.ofFn (pCell (Fin 6) p e) ∈ ex2DigSeqs) :
      edgeMaxPairwiseDist distExCoords ⟨p, e⟩ ≤ distExThresh k ↔
        List.ofFn (pCell (Fin 6) p e) ∈ distDigStageSeqs k := by
    have hsE : e.2.1.1 ∈ ex2Edges :=
      hcs ▸ (by decide : ∀ l ∈ ex2DigSeqs, l.toFinset ∈ ex2Edges) _ hm
    rw [edgeMaxPairwiseDist_le_iff_mem_cell, hSE _ hm, ← hcs]; exact distEx_finset_le_iff k hsE
  exact ⟨fun ⟨hm, hle'⟩ ↦ (hle hm).mp hle', fun hmS ↦ ⟨hsub hmS, (hle (hsub hmS)).mpr hmS⟩⟩
/-- Stage `H_1` (`t = 0`) of `distancePersistenceHypergraph hypergraphEx2 distExCoords`. -/
theorem distEx_hyp_stage_zero : distancePersistenceHypergraph hypergraphEx2 distExCoords 0 =
    hypOfFinsets distHypStage0Edges := distHypStage_of_fin5 0
/-- Stage `H_2` (`t = √5`) of `distancePersistenceHypergraph hypergraphEx2 distExCoords`. -/
theorem distEx_hyp_stage_sqrt5 : distancePersistenceHypergraph hypergraphEx2 distExCoords √5 =
    hypOfFinsets distHypStage1Edges := distHypStage_of_fin5 1
/-- Stage `H_3` (`t = 4`) of `distancePersistenceHypergraph hypergraphEx2 distExCoords`. -/
theorem distEx_hyp_stage_four : distancePersistenceHypergraph hypergraphEx2 distExCoords 4 =
    hypOfFinsets distHypStage2Edges := distHypStage_of_fin5 2
/-- Stage `H_4` (`t = 6`) of `distancePersistenceHypergraph hypergraphEx2 distExCoords`. -/
theorem distEx_hyp_stage_six : distancePersistenceHypergraph hypergraphEx2 distExCoords 6 =
    hypOfFinsets distHypStage3Edges := distHypStage_of_fin5 3
/-- Stage `H_5` (`t = √53`) of `distancePersistenceHypergraph hypergraphEx2 distExCoords` equals
`hypergraphEx2`. -/
theorem distEx_hyp_stage_sqrt53 :
    distancePersistenceHypergraph hypergraphEx2 distExCoords √53 = hypergraphEx2 := by
  rw [show distancePersistenceHypergraph hypergraphEx2 distExCoords √53 = hypOfFinsets ex2Edges
    from distHypStage_of_fin5 4]
  ext s; · rw [hypergraphEx2_vertexSet]; rfl
  rw [← (Set.finite_univ.subset (Set.subset_univ s)).coe_toFinset, mem_hypOfFinsets_edgeSet,
    mem_hypergraphEx2_edgeSet]
/-- Stage `H⃗_1` (`t = 0`) of `distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords`. -/
theorem distEx_dig_stage_zero : distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords 0 =
    hyperdigraphOfSeqSet distDigStage0Seqs := distDigStage_of_fin5 0
/-- Stage `H⃗_2` (`t = √5`) of `distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords`. -/
theorem distEx_dig_stage_sqrt5 : distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords √5 =
    hyperdigraphOfSeqSet distDigStage1Seqs := distDigStage_of_fin5 1
/-- Stage `H⃗_3` (`t = 4`) of `distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords`. -/
theorem distEx_dig_stage_four : distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords 4 =
    hyperdigraphOfSeqSet distDigStage2Seqs := distDigStage_of_fin5 2
/-- Stage `H⃗_4` (`t = 6`) of `distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords`. -/
theorem distEx_dig_stage_six : distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords 6 =
    hyperdigraphOfSeqSet distDigStage3Seqs := distDigStage_of_fin5 3
/-- Stage `H⃗_5` (`t = √53`) of `distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords`
equals `hyperdigraphEx2`. -/
theorem distEx_dig_stage_sqrt53 :
    distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords √53 = hyperdigraphEx2 :=
  distDigStage_of_fin5 4
end DistanceExample

/-! ### 4. Betti numbers, spectral comparison at `t = 6`, and persistent Betti numbers -/

section DistanceBettiSpectra
private def d6S2U : Finset (List (Fin 6)) :=
  {[1], [2], [3], [4], [5], [0, 1], [2, 3], [2, 4], [3, 4], [0, 1, 5], [2, 3, 4]}
private def d6S3U : Finset (List (Fin 6)) :=
  {[1], [2], [3], [4], [5], [0, 1], [1, 2], [2, 3], [2, 4], [3, 4], [0, 1, 2], [0, 1, 5], [2, 3, 4]}
private def f6V : Fin 5 → Fin 6 := ![1, 2, 3, 4, 5]
private theorem f6V_inj : Function.Injective f6V :=
  fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [f6V]
private theorem f6V_mem {S : Finset (List (Fin 6))} (h0 : ∀ v : Fin 6, [v] ∈ S ↔ v ≠ 0)
    (v : Fin 6) : [v] ∈ S ↔ v ∈ Set.range f6V :=
  (h0 v).trans <| by fin_cases v <;> simp [f6V]
private theorem f6_drop01 {S : Finset (List (Fin 6))} {n1 : ℕ} (pairs : Fin n1 → Fin 6 × Fin 6)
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
private theorem f6Setup (S : Finset (List (Fin 6))) {n1 : ℕ} (pairs : Fin n1 → Fin 6 × Fin 6)
    (B1 : Matrix (Fin n1) (Fin 5) ℤ) (B2 : Matrix (Fin 1) (Fin n1) ℤ)
    (hinj : Function.Injective pairs)
    (hmem1 : ∀ l ∈ S, l.length = 2 →
      l = [0, 1] ∨ l ∈ List.ofFn fun i ↦ [(pairs i).1, (pairs i).2])
    (hpE : ∀ i, (pairs i).1 ≠ (pairs i).2 ∧ ((pairs i).1 ≠ 0 ∧ (pairs i).2 ≠ 0) ∧
      [(pairs i).1, (pairs i).2] ∈ S)
    (hS : (∀ v : Fin 6, [v] ∈ S ↔ v ≠ 0) ∧
      (∀ l ∈ S, l.length = 3 → l = [0, 1, 2] ∨ l = [0, 5, 1] ∨ l = [0, 1, 5] ∨ l = [2, 3, 4]) ∧
      ([0, 2] ∉ S ∧ [5, 1] ∉ S ∧ [1, 5] ∉ S ∧ [2, 3, 4] ∈ S ∧ [3, 4] ∈ S ∧
        [2, 4] ∈ S ∧ [2, 3] ∈ S) ∧ (∀ l ∈ S, l.length ≤ 3) ∧ B2 * B2ᵀ = !![3])
    (hBe : (∀ i k, (if (pairs i).2 = f6V k then (1 : ℤ) else 0) -
        (if (pairs i).1 = f6V k then 1 else 0) = B1 i k) ∧
      (∀ i k, (if (3 : Fin 6) = (pairs k).1 ∧ (4 : Fin 6) = (pairs k).2 then (1 : ℤ) else 0) -
        (if (2 : Fin 6) = (pairs k).1 ∧ (4 : Fin 6) = (pairs k).2 then 1 else 0) +
        (if (2 : Fin 6) = (pairs k).1 ∧ (3 : Fin 6) = (pairs k).2 then 1 else 0) = B2 i k)) :
    let H := hyperdigraphOfSeqSet S
    ∃ (b0 : OrthonormalBasis (Fin 5) ℝ ((DigCplx H).chain 0))
      (b1 : OrthonormalBasis (Fin n1) ℝ ((DigCplx H).chain 1)),
      (digLap H 0).toLinearMap.toMatrix b0.toBasis b0.toBasis = (B1ᵀ * B1).map iCast ∧
      (digLap H 1).toLinearMap.toMatrix b1.toBasis b1.toBasis = (B2ᵀ * B2 + B1 * B1ᵀ).map iCast ∧
      List.ofFn (ascEig (digLap H 2) (isSymDigLap H 2)) = [3] ∧
      hyperdigraphBetti H ℝ 2 = 0 ∧ (∀ p ≥ 3, hyperdigraphBetti H ℝ p = 0) := by
  intro H; let b0 := seq_b0 S f6V f6V_inj (f6V_mem hS.1)
  let b1 := seq_b1 S pairs (fun i ↦ (hpE i).1) hinj
    (fun i ↦ ⟨(hS.1 _).mpr (hpE i).2.1.1, (hS.1 _).mpr (hpE i).2.1.2⟩) (fun i ↦ (hpE i).2.2)
    fun _ hx _ hm he ↦ f6_drop01 pairs (fun i ↦ (hpE i).1) (fun h ↦ (hS.1 0).mp h rfl)
      (fun i ↦ (hpE i).2.1) hmem1 hx hm he
  let b2 := seq_b2_one S 2 3 4 (by decide) hS.2.2.1.2.2.2.1 hS.2.2.1.2.2.2.2.1
    hS.2.2.1.2.2.2.2.2.1 hS.2.2.1.2.2.2.2.2.2 fun x hx e hm hne ↦ by
      have drop {a b c u v : Fin 6} (habc : a ≠ b ∧ a ≠ c ∧ b ≠ c) (huv : u ≠ v) (hnot : [u, v] ∉ S)
          (huniq : ∀ l ∈ ({[0, 1, 2], [0, 5, 1], [0, 1, 5], [2, 3, 4]} : Finset (List (Fin 6))),
            ∀ j : Fin 3, l.eraseIdx j = [u, v] → l = [a, b, c])
          (hnz : ((AmbDigCplx (Fin 6)).d 1 (eSingle (dirTriple a b c habc) 1))
            (dirPair u v huv) ≠ 0) (hm' : List.ofFn (pCell (Fin 6) 2 e) = [a, b, c]) : x e = 0 :=
        (dirTriple_eq_of_ofFn habc hm').symm ▸ dirCoord_eq_zero_of_unique_coboundary hx
          (dirTriple a b c habc) (dirPair u v huv) (by rw [ofFn_dirPair]; exact hnot)
          (fun e' he'E ⟨j, hj⟩ ↦ dirTriple_eq_of_ofFn habc <|
            huniq _ (by rcases hS.2.1 _ he'E (by simp) with h | h | h | h <;> rw [h] <;> decide)
              j (by rw [← ofFn_seqFace_two, hj, ofFn_dirPair])) hnz
      rcases hS.2.1 _ hm (by simp) with h | h | h | h
      · exact drop (by decide) (by decide) hS.2.2.1.1 (by decide)
          (by rw [ambientDig_d_one_apply]; simp [Fin.ext_iff]) h
      · exact drop (by decide) (by decide) hS.2.2.1.2.1 (by decide)
          (by rw [ambientDig_d_one_apply]; simp [Fin.ext_iff]) h
      · exact drop (by decide) (by decide) hS.2.2.1.2.2.1 (by decide)
          (by rw [ambientDig_d_one_apply]; simp [Fin.ext_iff]) h
      · exact absurd (dirTriple_eq_of_ofFn (by decide) h) hne
  obtain ⟨hL0, hL1, hL2⟩ := laps_of_int (fun _ ↦ (2, 3, 4)) b0 b1 b2
    (bot_of_len S (k := 3) hS.2.2.2.1 (by omega)) B1 B2 hBe.1 hBe.2
  have hs2 := spec_int H 2 1 b2.1 (hS.2.2.2.2 ▸ hL2) ![![1]] ![3] ![3] 0 (by decide)
  exact ⟨b0.1, b1.1, hL0, hL1, by simpa [List.ofFn_succ] using hs2.1, hs2.2,
    fun p hp ↦ betti_bot (bot_of_len S (k := 3) hS.2.2.2.1 (by omega))⟩
private theorem f6_s0 :
    let H := hyperdigraphOfSeqSet distDigStage0Seqs
    List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 0, 0, 0, 0] ∧
      hyperdigraphBetti H ℝ 0 = 5 ∧ (∀ p ≥ 1, hyperdigraphBetti H ℝ p = 0) := by
  intro H; let b0 := seq_b0 distDigStage0Seqs f6V f6V_inj
    (f6V_mem (by intro v; fin_cases v <;> decide))
  have hs0 := spec_int H 0 5 b0.1
    (lap0_bot_int H b0.1 (bot_of_len distDigStage0Seqs (k := 1) (by decide) (by omega)))
    ![![1,0,0,0,0], ![0,1,0,0,0], ![0,0,1,0,0], ![0,0,0,1,0], ![0,0,0,0,1]]
    ![0,0,0,0,0] ![0,0,0,0,0] 5 (by decide)
  exact ⟨by simpa [List.ofFn_succ] using hs0.1, hs0.2,
    fun p hp ↦ betti_bot (bot_of_len distDigStage0Seqs (k := 1) (by decide) (by omega))⟩
/-- Stage `H_1` (`t = 0`) Betti numbers `(5, 0, 0)` and `Spec(L_0) = {0, 0, 0, 0, 0}`. -/
theorem distEx_hyp_stage_zero_betti_spectrum :
    let H := distancePersistenceHypergraph hypergraphEx2 distExCoords 0
    List.ofFn (ascEig (hypLap H 0) (isSymHypLap H 0)) = [0, 0, 0, 0, 0] ∧
      hypergraphBetti H ℝ 0 = 5 ∧ (∀ p ≥ 1, hypergraphBetti H ℝ p = 0) := by
  rw [distEx_hyp_stage_zero]
  obtain ⟨hS, hB⟩ := hyp_eq_dig_of_sorted
    (E := distHypStage0Edges) (S := distDigStage0Seqs) (by decide)
  exact ⟨(hS 0).trans f6_s0.1, (hB 0).trans f6_s0.2.1, fun p hp ↦ (hB p).trans (f6_s0.2.2 p hp)⟩
/-- Stage `H⃗_1` (`t = 0`) Betti numbers `(5, 0, 0)` and `Spec(L_0) = {0, 0, 0, 0, 0}`. -/
theorem distEx_dig_stage_zero_betti_spectrum :
    let H := distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords 0
    List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 0, 0, 0, 0] ∧
      hyperdigraphBetti H ℝ 0 = 5 ∧ (∀ p ≥ 1, hyperdigraphBetti H ℝ p = 0) :=
  distEx_dig_stage_zero ▸ f6_s0
private theorem f6_s1 :
    let H := hyperdigraphOfSeqSet distDigStage1Seqs
    List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 0, 0, 1, 3] ∧
      List.ofFn (ascEig (digLap H 1) (isSymDigLap H 1)) = [1, 3] ∧
      hyperdigraphBetti H ℝ 0 = 3 ∧ (∀ p ≥ 1, hyperdigraphBetti H ℝ p = 0) := by
  intro H; let p1 : Fin 2 → Fin 6 × Fin 6 := ![(2, 3), (3, 4)]
  let b0 := seq_b0 distDigStage1Seqs f6V f6V_inj (f6V_mem (fun v ↦ by fin_cases v <;> decide))
  let b1 := seq_b1 distDigStage1Seqs p1 (fun i ↦ by fin_cases i <;> decide)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [p1])
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    fun _ hx _ hm he ↦ f6_drop01 p1 (fun i ↦ by fin_cases i <;> decide) (by decide)
      (fun i ↦ by fin_cases i <;> decide) (by decide) hx hm he
  obtain ⟨hL0, hL1⟩ := laps01_of_int b0 b1
    (bot_of_len distDigStage1Seqs (k := 2) (by decide) (by omega))
    !![0, -1, 1, 0, 0; 0, 0, -1, 1, 0] (fun i k ↦ by fin_cases i <;> fin_cases k <;> decide)
  have hs0 := spec_int H 0 5 b0.1 hL0
    ![![0,1,-2,1,0], ![0,1,0,-1,0], ![0,1,1,1,0], ![1,0,0,0,0], ![0,0,0,0,1]]
    ![3,1,0,0,0] ![0,0,0,1,3] 3 (by decide)
  have hs1 := spec_int H 1 2 b1.1 hL1 ![![1,-1], ![1,1]] ![3,1] ![1,3] 0 (by decide)
  refine ⟨by simpa [List.ofFn_succ] using hs0.1, by simpa [List.ofFn_succ] using hs1.1, hs0.2,
    fun p hp ↦ ?_⟩
  rcases p with _ | _ | n
  exacts [by omega, hs1.2, betti_bot (bot_of_len distDigStage1Seqs (k := 2) (by decide) (by omega))]
/-- Stage `H_2` (`t = √5`) Betti numbers `(3, 0, 0)` and spectra `L_0: {0,0,0,1,3}`, `L_1: {1,3}`.
-/
theorem distEx_hyp_stage_sqrt5_betti_spectrum :
    let H := distancePersistenceHypergraph hypergraphEx2 distExCoords √5
    List.ofFn (ascEig (hypLap H 0) (isSymHypLap H 0)) = [0, 0, 0, 1, 3] ∧
      List.ofFn (ascEig (hypLap H 1) (isSymHypLap H 1)) = [1, 3] ∧
      hypergraphBetti H ℝ 0 = 3 ∧ (∀ p ≥ 1, hypergraphBetti H ℝ p = 0) := by
  rw [distEx_hyp_stage_sqrt5]
  obtain ⟨hS, hB⟩ := hyp_eq_dig_of_sorted
    (E := distHypStage1Edges) (S := distDigStage1Seqs) (by decide)
  exact ⟨(hS 0).trans f6_s1.1, (hS 1).trans f6_s1.2.1, (hB 0).trans f6_s1.2.2.1,
    fun p hp ↦ (hB p).trans (f6_s1.2.2.2 p hp)⟩
/-- Stage `H⃗_2` (`t = √5`) Betti numbers `(3, 0, 0)` and spectra `L_0: {0,0,0,1,3}`, `L_1: {1,3}`.
-/
theorem distEx_dig_stage_sqrt5_betti_spectrum :
    let H := distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords √5
    List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 0, 0, 1, 3] ∧
      List.ofFn (ascEig (digLap H 1) (isSymDigLap H 1)) = [1, 3] ∧
      hyperdigraphBetti H ℝ 0 = 3 ∧ (∀ p ≥ 1, hyperdigraphBetti H ℝ p = 0) :=
  distEx_dig_stage_sqrt5 ▸ f6_s1
private theorem f6_s2 (S : Finset (List (Fin 6)))
    (hchk : (∀ v : Fin 6, [v] ∈ S ↔ v ≠ 0) ∧
      (∀ l ∈ S, l.length = 2 → l = [0, 1] ∨ l = [2, 3] ∨ l = [2, 4] ∨ l = [3, 4]) ∧
      ([2, 3] ∈ S ∧ [2, 4] ∈ S ∧ [3, 4] ∈ S) ∧
      (∀ l ∈ S, l.length = 3 → l = [0, 1, 2] ∨ l = [0, 5, 1] ∨ l = [0, 1, 5] ∨ l = [2, 3, 4]) ∧
      ([0, 2] ∉ S ∧ [5, 1] ∉ S ∧ [1, 5] ∉ S ∧ [2, 3, 4] ∈ S) ∧ (∀ l ∈ S, l.length ≤ 3)) :
    let H := hyperdigraphOfSeqSet S
    List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 0, 0, 3, 3] ∧
      List.ofFn (ascEig (digLap H 1) (isSymDigLap H 1)) = [3, 3, 3] ∧
      List.ofFn (ascEig (digLap H 2) (isSymDigLap H 2)) = [3] ∧
      hyperdigraphBetti H ℝ 0 = 3 ∧ (∀ p ≥ 1, hyperdigraphBetti H ℝ p = 0) := by
  rcases hchk with ⟨h0, hmem1, h12, hmem2, hf2, hlen⟩; intro H
  let p1 : Fin 3 → Fin 6 × Fin 6 := ![(2, 3), (2, 4), (3, 4)]
  obtain ⟨b0, b1, hL0, hL1, hl2, hb2, hb3⟩ := f6Setup S p1
    !![0, -1, 1, 0, 0; 0, -1, 0, 1, 0; 0, 0, -1, 1, 0] !![1, -1, 1]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [p1])
    (fun l hl h' ↦ (hmem1 l hl h').imp id fun h ↦ by rcases h with rfl | rfl | rfl <;> decide)
    (fun i ↦ by fin_cases i; exacts [⟨by decide, by decide, h12.1⟩,
      ⟨by decide, by decide, h12.2.1⟩, ⟨by decide, by decide, h12.2.2⟩])
    ⟨h0, hmem2, ⟨hf2.1, hf2.2.1, hf2.2.2.1, hf2.2.2.2, h12.2.2, h12.2.1, h12.1⟩, hlen, by decide⟩
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> decide,
      fun i k ↦ by fin_cases i; fin_cases k <;> decide⟩
  have hs0 := spec_int H 0 5 b0 hL0
    ![![0,1,-1,0,0], ![0,1,1,-2,0], ![0,1,1,1,0], ![1,0,0,0,0], ![0,0,0,0,1]]
    ![3,3,0,0,0] ![0,0,0,3,3] 3 (by decide)
  have hs1 := spec_int H 1 3 b1 hL1 ![![1,0,0], ![0,1,0], ![0,0,1]] ![3,3,3] ![3,3,3] 0 (by decide)
  refine ⟨by simpa [List.ofFn_succ] using hs0.1, by simpa [List.ofFn_succ] using hs1.1, hl2, hs0.2,
    fun p hp ↦ ?_⟩
  rcases p with _ | _ | _ | n; exacts [by omega, hs1.2, hb2, hb3 _ (by omega)]
/-- Stage `H_3` (`t = 4`) Betti numbers `(3, 0, 0)` and spectra `L_0: {0,0,0,3,3}`, `L_1: {3,3,3}`,
`L_2: {3}`. -/
theorem distEx_hyp_stage_four_betti_spectrum :
    let H := distancePersistenceHypergraph hypergraphEx2 distExCoords 4
    List.ofFn (ascEig (hypLap H 0) (isSymHypLap H 0)) = [0, 0, 0, 3, 3] ∧
      List.ofFn (ascEig (hypLap H 1) (isSymHypLap H 1)) = [3, 3, 3] ∧
      List.ofFn (ascEig (hypLap H 2) (isSymHypLap H 2)) = [3] ∧
      hypergraphBetti H ℝ 0 = 3 ∧ (∀ p ≥ 1, hypergraphBetti H ℝ p = 0) := by
  rw [distEx_hyp_stage_four]
  obtain ⟨hS, hB⟩ := hyp_eq_dig_of_sorted (E := distHypStage2Edges) (S := d6S2U) (by decide)
  have hs := f6_s2 d6S2U (by decide)
  exact ⟨(hS 0).trans hs.1, (hS 1).trans hs.2.1, (hS 2).trans hs.2.2.1, (hB 0).trans hs.2.2.2.1,
    fun p hp ↦ (hB p).trans (hs.2.2.2.2 p hp)⟩
/-- Stage `H⃗_3` (`t = 4`) Betti numbers `(3, 0, 0)` and spectra `L_0: {0,0,0,3,3}`, `L_1: {3,3,3}`,
`L_2: {3}`. -/
theorem distEx_dig_stage_four_betti_spectrum :
    let H := distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords 4
    List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 0, 0, 3, 3] ∧
      List.ofFn (ascEig (digLap H 1) (isSymDigLap H 1)) = [3, 3, 3] ∧
      List.ofFn (ascEig (digLap H 2) (isSymDigLap H 2)) = [3] ∧
      hyperdigraphBetti H ℝ 0 = 3 ∧ (∀ p ≥ 1, hyperdigraphBetti H ℝ p = 0) :=
  distEx_dig_stage_four ▸ f6_s2 distDigStage2Seqs (by decide)
/-- Stage `H_4` (`t = 6`) Betti numbers `(2, 0, 0)`, exact spectra `{0,0,1,3,4}`, `{1,3,3,4}`,
`{3}`, and smallest positive eigenvalues `λ_0 = 1`, `λ_1 = 1`, `λ_2 = 3`. -/
theorem distEx_hyp_stage_six_betti_spectrum :
    let H := distancePersistenceHypergraph hypergraphEx2 distExCoords 6
    List.ofFn (ascEig (hypLap H 0) (isSymHypLap H 0)) = [0, 0, 1, 3, 4] ∧
      List.ofFn (ascEig (hypLap H 1) (isSymHypLap H 1)) = [1, 3, 3, 4] ∧
      List.ofFn (ascEig (hypLap H 2) (isSymHypLap H 2)) = [3] ∧
      hypergraphBetti H ℝ 0 = 2 ∧ (∀ p ≥ 1, hypergraphBetti H ℝ p = 0) ∧
      (∃ h0 : 2 < Module.finrank ℝ ((HypCplx H).chain 0),
        ascEig (hypLap H 0) (isSymHypLap H 0) ⟨2, h0⟩ = 1) ∧
      (∃ h1 : 0 < Module.finrank ℝ ((HypCplx H).chain 1),
        ascEig (hypLap H 1) (isSymHypLap H 1) ⟨0, h1⟩ = 1) ∧
      (∃ h2 : 0 < Module.finrank ℝ ((HypCplx H).chain 2),
        ascEig (hypLap H 2) (isSymHypLap H 2) ⟨0, h2⟩ = 3) := by
  rw [distEx_hyp_stage_six]
  obtain ⟨hS, hB⟩ := hyp_eq_dig_of_sorted (E := distHypStage3Edges) (S := d6S3U) (by decide)
  let H' := hyperdigraphOfSeqSet d6S3U
  let p1 : Fin 4 → Fin 6 × Fin 6 := ![(1, 2), (2, 3), (2, 4), (3, 4)]
  obtain ⟨b0, b1, hL0, hL1, hl2', hb2, hb3⟩ := f6Setup d6S3U p1
    !![-1,1,0,0,0; 0,-1,1,0,0; 0,-1,0,1,0; 0,0,-1,1,0] !![0, 1, -1, 1]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [p1]) (by decide)
    (fun i ↦ by fin_cases i <;> decide) (by decide)
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> decide,
      fun i k ↦ by fin_cases i; fin_cases k <;> decide⟩
  have hs0 := spec_int H' 0 5 b0 hL0
    ![![1,-3,1,1,0], ![0,0,-1,1,0], ![-2,0,1,1,0], ![1,1,1,1,0], ![0,0,0,0,1]]
    ![4,3,1,0,0] ![0,0,1,3,4] 2 (by decide)
  have hs1 := spec_int H' 1 4 b1 hL1
    ![![-1,1,1,0], ![0,-1,1,0], ![0,0,0,1], ![2,1,1,0]] ![4,3,3,1] ![1,3,3,4] 0 (by decide)
  have hl0 := (hS 0).trans (by simpa [List.ofFn_succ] using hs0.1)
  have hl1 := (hS 1).trans (by simpa [List.ofFn_succ] using hs1.1)
  have hl2 := (hS 2).trans hl2'
  refine ⟨hl0, hl1, hl2, (hB 0).trans hs0.2, fun p hp ↦ (hB p).trans ?_,
    eig_at hl0 2 (by decide), eig_at hl1 0 (by decide), eig_at hl2 0 (by decide)⟩
  rcases p with _ | _ | _ | n; exacts [by omega, hs1.2, hb2, hb3 _ (by omega)]
private theorem f6_sqrt17_spec {H : Hyperdigraph (Fin 6)} {p : ℕ}
    (b : OrthonormalBasis (Fin 5) ℝ ((DigCplx H).chain p)) {M M0 : Matrix (Fin 5) (Fin 5) ℤ}
    (hM : (digLap H p).toLinearMap.toMatrix b.toBasis b.toBasis = M.map iCast) (hEq : M = M0)
    (v : Fin 5 → Fin 5 → ℝ) (nzIdx : Fin 5 → Fin 5) (hnz : ∀ i, v i (nzIdx i) ≠ 0)
    (horth : ∀ i j, i < j → dotProduct (v i) (v j) = 0) (μd μa : Fin 5 → ℝ)
    (hμ : ∀ i : Fin 4, μd ⟨i.1 + 1, by omega⟩ ≤ μd ⟨i.1, by omega⟩) (hrev : ∀ i, μa i = μd i.rev)
    (heig : ∀ i k, (M0.map iCast *ᵥ v i) k = (μd i • v i) k) (c : ℕ)
    (hc : Finset.card (Finset.univ.filter fun i : Fin 5 ↦ μa i = 0) = c) :
    List.ofFn (ascEig (digLap H p) (isSymDigLap H p)) = List.ofFn μa ∧
      hyperdigraphBetti H ℝ p = c :=
  spec_real H p 5 b (hEq ▸ hM) v (fun i ↦ ⟨nzIdx i, hnz i⟩) horth hμ hrev
    (fun i ↦ funext (heig i)) c hc
/-- Stage `H⃗_4` (`t = 6`) Betti numbers `(2, 1, 0)` (repaired `β_1 = 1` vs `6`), exact spectra
`{0,0,(7-√17)/2,3,(7+√17)/2}`, `{0,(7-√17)/2,3,3,(7+√17)/2}`, `{3}`, and smallest positive
eigenvalues `λ_0 = λ_1 = (7-√17)/2 ≠ 1` and `λ_2 = 3`. -/
theorem distEx_dig_stage_six_betti_spectrum :
    let H := distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords 6
    let rMinus := (7 - √17) / 2
    let rPlus := (7 + √17) / 2
    List.ofFn (ascEig (digLap H 0) (isSymDigLap H 0)) = [0, 0, rMinus, 3, rPlus] ∧
      List.ofFn (ascEig (digLap H 1) (isSymDigLap H 1)) = [0, rMinus, 3, 3, rPlus] ∧
      List.ofFn (ascEig (digLap H 2) (isSymDigLap H 2)) = [3] ∧
      hyperdigraphBetti H ℝ 0 = 2 ∧ hyperdigraphBetti H ℝ 1 = 1 ∧
      (∀ p ≥ 2, hyperdigraphBetti H ℝ p = 0) ∧ rMinus ≠ 1 ∧
      (∃ h0 : 2 < Module.finrank ℝ ((DigCplx H).chain 0),
        ascEig (digLap H 0) (isSymDigLap H 0) ⟨2, h0⟩ = rMinus) ∧
      (∃ h1 : 1 < Module.finrank ℝ ((DigCplx H).chain 1),
        ascEig (digLap H 1) (isSymDigLap H 1) ⟨1, h1⟩ = rMinus) ∧
      (∃ h2 : 0 < Module.finrank ℝ ((DigCplx H).chain 2),
        ascEig (digLap H 2) (isSymDigLap H 2) ⟨0, h2⟩ = 3) := by
  intro H rMinus rPlus
  rw [show H = hyperdigraphOfSeqSet distDigStage3Seqs from distEx_dig_stage_six]
  let H0 := hyperdigraphOfSeqSet distDigStage3Seqs
  let p1 : Fin 5 → Fin 6 × Fin 6 := ![(1, 2), (2, 1), (2, 3), (2, 4), (3, 4)]
  obtain ⟨b0, b1, hL0', hL1', hl2, hb2, hb3⟩ := f6Setup distDigStage3Seqs p1
    !![-1,1,0,0,0; 1,-1,0,0,0; 0,-1,1,0,0; 0,-1,0,1,0; 0,0,-1,1,0] !![0, 0, 1, -1, 1]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [p1]) (by decide)
    (fun i ↦ by fin_cases i <;> decide) (by decide)
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> decide,
      fun i k ↦ by fin_cases i; fin_cases k <;> decide⟩
  let s := √17; have hs2 : s ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs4 : (4 : ℝ) < s := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs5 : s < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  let v0 : Fin 5 → Fin 5 → ℝ := ![![8, -6 - 2 * s, -1 + s, -1 + s, 0], ![0, 0, -1, 1, 0],
    ![8, -6 + 2 * s, -1 - s, -1 - s, 0], ![1, 1, 1, 1, 0], ![0, 0, 0, 0, 1]]
  let v1 : Fin 5 → Fin 5 → ℝ := ![![4, -4, 1 - s, 1 - s, 0], ![0, 0, -1, 1, 0],
    ![0, 0, 0, 0, 1], ![4, -4, 1 + s, 1 + s, 0], ![1, 1, 0, 0, 0]]
  let M0 : Matrix (Fin 5) (Fin 5) ℤ :=
    !![2,-2,0,0,0; -2,4,-1,-1,0; 0,-1,2,-1,0; 0,-1,-1,2,0; 0,0,0,0,0]
  let M1 : Matrix (Fin 5) (Fin 5) ℤ :=
    !![2,-2,-1,-1,0; -2,2,1,1,0; -1,1,3,0,0; -1,1,0,3,0; 0,0,0,0,3]
  have hs0 := f6_sqrt17_spec b0 hL0' (M0 := M0) (by decide) v0 ![0, 2, 0, 0, 4]
    (fun i ↦ by fin_cases i <;> norm_num [v0])
    (fun i j hij ↦ by rw [dotProduct, Fin.sum_univ_five]; (fin_cases i <;> fin_cases j <;>
      first | omega | simp [v0]) <;> ring_nf <;> linarith [hs2])
    ![rPlus, 3, rMinus, 0, 0] ![0, 0, rMinus, 3, rPlus]
    (fun i ↦ by fin_cases i <;> dsimp [rPlus, rMinus] <;> linarith [hs4, hs5])
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i k ↦ by rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; (fin_cases i <;>
      fin_cases k <;> simp [M0, v0, rPlus, rMinus]) <;> ring_nf <;> linarith [hs2])
    2 (Finset.card_eq_two.mpr ⟨0, 1, by decide, by
      ext i; fin_cases i <;> simp [rMinus, rPlus] <;> linarith [hs4, hs5]⟩)
  have hs1 := f6_sqrt17_spec b1 hL1' (M0 := M1) (by decide) v1 ![0, 2, 4, 0, 0]
    (fun i ↦ by fin_cases i <;> norm_num [v1])
    (fun i j hij ↦ by rw [dotProduct, Fin.sum_univ_five]; (fin_cases i <;> fin_cases j <;>
      first | omega | simp [v1]) <;> ring_nf <;> linarith [hs2])
    ![rPlus, 3, 3, rMinus, 0] ![0, rMinus, 3, 3, rPlus]
    (fun i ↦ by fin_cases i <;> dsimp [rPlus, rMinus] <;> linarith [hs4, hs5])
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i k ↦ by rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]; (fin_cases i <;>
      fin_cases k <;> simp [M1, v1, rPlus, rMinus]) <;> ring_nf <;> linarith [hs2])
    1 (Finset.card_eq_one.mpr ⟨0, by
      ext i; fin_cases i <;> simp [rMinus, rPlus] <;> linarith [hs4, hs5]⟩)
  have hl0 : List.ofFn (ascEig (digLap H0 0) (isSymDigLap H0 0)) = [0, 0, rMinus, 3, rPlus] :=
    by simpa [List.ofFn_succ] using hs0.1
  have hl1 : List.ofFn (ascEig (digLap H0 1) (isSymDigLap H0 1)) = [0, rMinus, 3, 3, rPlus] :=
    by simpa [List.ofFn_succ] using hs1.1
  refine ⟨hl0, hl1, hl2, hs0.2, hs1.2, fun p hp ↦ ?_,
    fun h ↦ by dsimp only [rMinus, s] at h; linarith [hs5],
    eig_at hl0 2 (by decide), eig_at hl1 1 (by decide), eig_at hl2 0 (by decide)⟩
  rcases p with _ | _ | _ | n; exacts [by omega, by omega, hb2, hb3 _ (by omega)]
/-- Stage `H_5` vs `H⃗_5` (`t = √53`): undirected Betti numbers `(1, 0, 0)` vs directed Betti
numbers `(1, 1, 0)` (repaired `β_1 = 1` vs `6`), `L_2` spectrum `{2, 4}`, and quartic eigenvalue
bounds for `L_0` and `L_1`. -/
theorem distEx_stage_sqrt53_betti_compare :
    let Hu := distancePersistenceHypergraph hypergraphEx2 distExCoords √53
    let Hd := distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords √53
    hypergraphBetti Hu ℝ 0 = 1 ∧ hypergraphBetti Hu ℝ 1 = 0 ∧ hypergraphBetti Hu ℝ 2 = 0 ∧
      (∀ p, hyperdigraphBetti Hd ℝ p = if p = 0 ∨ p = 1 then 1 else 0) ∧
      List.ofFn (ascEig (digLap Hd 2) (isSymDigLap Hd 2)) = [2, 4] ∧
      (∃ r1 r2 r3 r4 : ℝ, r1 ∈ Set.Ioo (1.043 : ℝ) 1.045 ∧ r2 ∈ Set.Ioo (2.331 : ℝ) 2.333 ∧
        r3 ∈ Set.Ioo (4.079 : ℝ) 4.081 ∧ r4 ∈ Set.Ioo (6.543 : ℝ) 6.545 ∧
        List.ofFn (ascEig (digLap Hd 0) (isSymDigLap Hd 0)) = [0, r1, r2, r3, r4] ∧
        List.ofFn (ascEig (digLap Hd 1) (isSymDigLap Hd 1)) = [0, r1, 2, r2, 4, r3, r4]) := by
  rw [distEx_hyp_stage_sqrt53, distEx_dig_stage_sqrt53]
  obtain ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, _, h0, _, h1, _⟩ := hyperdigraphEx2_spectrum_zero_one
  exact ⟨hypergraphEx2_spectrum_zero.2.2.1, hypergraphEx2_spectrum_one.2.2.1,
    hypergraphEx2_spectrum_two.2.2.1, hyperdigraphEx2_betti,
    by simpa [List.ofFn_succ] using
      ofFn_cast (hyperdigraphEx2_finrank_chain 2) hyperdigraphEx2_spectrum_two.2.1,
    ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4,
      by simpa [List.ofFn_succ] using ofFn_cast (hyperdigraphEx2_finrank_chain 0) h0,
      by simpa [List.ofFn_succ] using ofFn_cast (hyperdigraphEx2_finrank_chain 1) h1⟩⟩
/-- Persistent Betti numbers from `t = 6` to `t = √53` on the six-vertex distance filtration:
`β_0^{6, √53} = 1`, `β_1^{6, √53} = 1` (the directed `1`-cycle `(1, 2) + (2, 1)` persists), and
`β_p^{6, √53} = 0` for `p ≥ 2`. -/
theorem distEx_persistentBetti_six_sqrt53 :
    persistentHyperdigraphBetti (distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords)
      (Real.lt_sqrt_of_sq_lt (by norm_num : (6 : ℝ) ^ 2 < 53)).le ℝ 0 = 1 ∧
    persistentHyperdigraphBetti (distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords)
      (Real.lt_sqrt_of_sq_lt (by norm_num : (6 : ℝ) ^ 2 < 53)).le ℝ 1 = 1 ∧
    ∀ p ≥ 2, persistentHyperdigraphBetti
      (distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords)
      (Real.lt_sqrt_of_sq_lt (by norm_num : (6 : ℝ) ^ 2 < 53)).le ℝ p = 0 := by
  let P := distancePersistenceHyperdigraph hyperdigraphEx2 distExCoords
  let h653 : (6 : ℝ) ≤ √53 := (Real.lt_sqrt_of_sq_lt (by norm_num : (6 : ℝ) ^ 2 < 53)).le
  have hle (p : ℕ) : persistentHyperdigraphBetti P h653 ℝ p ≤
      hyperdigraphBetti hyperdigraphEx2 ℝ p := by
    rw [persistentHyperdigraphBetti_def, hyperdigraphBetti_def, ← distEx_dig_stage_sqrt53]
    exact Submodule.finrank_le _
  have hm {p : ℕ} (e : DirectedHyperedge (Fin 6) p)
      (h : List.ofFn (permCellEquivEmbedding (Fin 6) p e) ∈ distDigStage3Seqs) :
      Finsupp.single e (1 : ℝ) ∈
        hyperdigraphChainSubmodule (hyperdigraphOfSeqSet distDigStage3Seqs) ℝ p := by
    rw [mem_hyperdigraphChainSubmodule_iff]; intro e' he'
    rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset he')]
  have hb0_ge : 1 ≤ persistentHyperdigraphBetti P h653 ℝ 0 := by
    let x0 : SeqChain (Fin 6) ℝ 0 := Finsupp.single (vertexCell 1) 1
    refine pos_pbetti P h653 0 x0 (by
        rw [mem_hyperdigraphInfSubmodule_zero, distEx_dig_stage_six]
        exact hm (vertexCell 1) (by rw [ofFn_vertexCell]; decide)) (LinearMap.mem_ker.mpr rfl)
      fun w _ hw ↦ ?_
    let sv : SeqChain (Fin 6) ℝ 0 →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun _ ↦ (1 : ℝ)
    have hcomp : sv.comp (seqBoundary (Fin 6) ℝ 0) = 0 := Finsupp.lhom_ext' fun e ↦
      LinearMap.ext_ring <| by rcases eq_dirPair_ex e with ⟨a, b, hab, rfl⟩; simp [sv]
    have hz : sv x0 = 0 := by rw [← hw, ← LinearMap.comp_apply, hcomp, LinearMap.zero_apply]
    have h1 : sv x0 = 1 := by simp [sv, x0]
    linarith
  have hb1_ge : 1 ≤ persistentHyperdigraphBetti P h653 ℝ 1 := by
    let e12 := dirPair (1 : Fin 6) 2 (by decide)
    let x1 : SeqChain (Fin 6) ℝ 1 :=
      Finsupp.single e12 1 + Finsupp.single (dirPair 2 1 (by decide)) 1
    have hbd : seqBoundary (Fin 6) ℝ 0 x1 = 0 := by
      simp only [x1, e12, map_add, seqBoundary_zero_single, permCell_dirPair,
        Matrix.cons_val_zero, Matrix.cons_val_one]; abel
    refine pos_pbetti P h653 1 x1 (by
        rw [mem_hyperdigraphInfSubmodule_succ, hbd, distEx_dig_stage_six]
        exact ⟨Submodule.add_mem _ (hm _ (by rw [ofFn_dirPair]; decide))
          (hm _ (by rw [ofFn_dirPair]; decide)), Submodule.zero_mem _⟩)
      ((AlgebraicTopology.mem_ker_infOutBoundary_succ _ _ _ 0 _).mpr (Subtype.ext hbd))
      fun w hw hw' ↦ ?_
    have hw0 : w ∈ hyperdigraphInfSubmodule hyperdigraphEx2 ℝ 2 :=
      by rwa [← distEx_dig_stage_sqrt53]
    have hw012 : w (dirTriple 0 1 2 (by decide)) = 0 := by
      simpa using (hyperdigraphEx2_chain_two_drop
        (AlgebraicTopology.finsuppEquivEuclideanSpace (DirectedHyperedge (Fin 6) 2) w)
        ((mem_hyperdigraphRealInfSubmodule_iff hyperdigraphEx2 2).mpr
          (by rw [LinearEquiv.symm_apply_apply]; exact hw0))).1
    have hcoord : x1 e12 = 0 := by
      change (Finsupp.lapply (R := ℝ) e12) x1 = 0
      rw [← hw', ← Finsupp.sum_single w, Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have heE := (mem_hyperdigraphChainSubmodule_iff hyperdigraphEx2 ℝ 2).mp
        ((mem_hyperdigraphInfSubmodule_succ hyperdigraphEx2 ℝ).mp hw0).1 e he
      rw [show Finsupp.single e (w e) = w e • Finsupp.single e (1 : ℝ) by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, map_smul,
        Finsupp.lapply_apply, smul_eq_mul]
      rcases (by decide : ∀ l ∈ ex2DigSeqs, l.length = 3 →
          l = [0, 1, 2] ∨ l = [0, 5, 1] ∨ l = [2, 3, 4] ∨ l = [2, 4, 1]) _ heE (by simp) with
        hl | hl | hl | hl
      · rw [dirTriple_eq_of_ofFn (e := e) (by decide) hl, hw012, zero_mul]
      all_goals
        rw [dirTriple_eq_of_ofFn (e := e) (by decide) hl]; dsimp only [e12]; rw [sbd1_tri]; simp
    have h1 : x1 e12 = 1 := by simp [x1, e12, dirPair_inj]
    linarith
  refine ⟨le_antisymm ((hle 0).trans (by rw [hyperdigraphEx2_betti]; simp)) hb0_ge,
    le_antisymm ((hle 1).trans (by rw [hyperdigraphEx2_betti]; simp)) hb1_ge, fun p hp ↦
    Nat.eq_zero_of_le_zero ((hle p).trans (by
      rw [hyperdigraphEx2_betti, ite_eq_right_iff.mpr fun h ↦ by omega]))⟩
end DistanceBettiSpectra

end Papers.arxiv_2304_00345
