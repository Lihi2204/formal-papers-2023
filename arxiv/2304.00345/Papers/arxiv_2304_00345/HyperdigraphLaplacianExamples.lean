module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Chen, Jian Liu, Jie Wu, Guo-Wei Wei,
   "Persistent hyperdigraph homology and persistent hyperdigraph Laplacians", arXiv:2304.00345,
   https://arxiv.org/abs/2304.00345v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2304_00345.HyperdigraphLaplacian
public import TauCeti.Analysis.InnerProductSpace.CourantFischer

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Worked Topological Hyperdigraph Laplacian Examples

This module formalizes the first two worked topological hyperdigraph Laplacian examples from
Section 3.4 of arXiv:2304.00345 under standard Lean axioms (the shuffle-hyperdigraph example
appears in `ShuffleHyperdigraphExample`):

1. Five-vertex hyperdigraph (`calcEx1` on `Fin 5`, shifting `1..5` to `0..4`, including the
   intended `0`-hyperedges `(0)..(4)`), its orthonormal bases, boundary matrices, Laplacian
   matrices, Betti numbers, exact spectra, and the non-orthonormal basis adjoint failure
   counterexample (`1 ≠ 3`).
2. Complete hyperdigraph on three vertices (`completeHyperdigraph3 : Hyperdigraph (Fin 3) := ⊤`),
   its boundary and Laplacian matrices, Betti numbers `(1, 0, 2)`, and exact spectra
   `{0, 6, 6}`, `{1, 4, 4, 6, 6, 9}`, and `{0, 0, 1, 4, 4, 9}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2304_00345

open scoped InnerProductSpace Matrix

local notation "AmbDi" => ambientHyperdigraphHilbertComplex
local notation "DiCplx" => hyperdigraphHilbertComplex
local notation "DiInf" => hyperdigraphRealInfSubmodule
local notation "DiLap" => hyperdigraphLaplacian
local notation "isSymDiLap" => isSymmetric_hyperdigraphLaplacian
local notation "ascEig" => AlgebraicTopology.ascEigenvalue
local notation "leftBMat" => AlgebraicTopology.leftBoundaryMatrix
local notation "eSingle" => EuclideanSpace.single

/-! ### 1. Shared helpers for finite directed hyperedges, chains, and spectral verification -/

section Helpers
/-- Directed `0`-hyperedge `(a)` on a vertex type. -/
@[expose] def dirEdge0 {V : Type*} (a : V) : DirectedHyperedge V 0 := vertexCell a
/-- Directed `1`-hyperedge `(a, b)` for `a ≠ b`. -/
@[expose] def dirEdge1 {V : Type*} [LinearOrder V] (a b : V) (hab : a ≠ b) :
    DirectedHyperedge V 1 :=
  (permCellEquivEmbedding V 1).symm
    ⟨![a, b], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [hab.symm]⟩
/-- Directed `2`-hyperedge `(a, b, c)` for pairwise distinct `a, b, c`. -/
@[expose] def dirEdge2 {V : Type*} [LinearOrder V] (a b c : V) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    DirectedHyperedge V 2 :=
  (permCellEquivEmbedding V 2).symm ⟨![a, b, c], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [hab.symm, hac.symm, hbc.symm]⟩
/-- Coordinate evaluation of `dirEdge0`. -/
theorem permCellEquivEmbedding_dirEdge0 {V : Type*} [LinearOrder V] (a : V) (i : Fin 1) :
    permCellEquivEmbedding V 0 (dirEdge0 a) i = a := permCellEquivEmbedding_vertexCell a i
/-- Coordinate evaluation of `dirEdge1`. -/
theorem permCellEquivEmbedding_dirEdge1 {V : Type*} [LinearOrder V] {a b : V}
    (hab : a ≠ b) (i : Fin 2) : permCellEquivEmbedding V 1 (dirEdge1 a b hab) i = ![a, b] i := by
  dsimp only [dirEdge1]; rw [Equiv.apply_symm_apply]; rfl
/-- Coordinate evaluation of `dirEdge2`. -/
theorem permCellEquivEmbedding_dirEdge2 {V : Type*} [LinearOrder V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i : Fin 3) :
    permCellEquivEmbedding V 2 (dirEdge2 a b c hab hac hbc) i = ![a, b, c] i := by
  dsimp only [dirEdge2]; rw [Equiv.apply_symm_apply]; rfl
/-- Sequence representation of a directed `n`-hyperedge as a list of length `n + 1`. -/
@[expose] def edgeSeq {V : Type*} [LinearOrder V] {n : ℕ} (e : DirectedHyperedge V n) : List V :=
  List.ofFn (permCellEquivEmbedding V n e)
/-- Length of the sequence representation of a directed `n`-hyperedge. -/
@[simp] theorem edgeSeq_length {V : Type*} [LinearOrder V] {n : ℕ} (e : DirectedHyperedge V n) :
    (edgeSeq e).length = n + 1 := by
  dsimp only [edgeSeq]; simp
/-- Sequence list of `dirEdge0 a` is `[a]`. -/
@[simp] theorem edgeSeq_dirEdge0 {V : Type*} [LinearOrder V] (a : V) :
    edgeSeq (dirEdge0 a) = [a] := by
  rw [edgeSeq, List.ofFn_succ, List.ofFn_zero, permCellEquivEmbedding_dirEdge0]
/-- Sequence list of `dirEdge1 a b` is `[a, b]`. -/
@[simp] theorem edgeSeq_dirEdge1 {V : Type*} [LinearOrder V] {a b : V} (hab : a ≠ b) :
    edgeSeq (dirEdge1 a b hab) = [a, b] := by
  rw [edgeSeq, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [permCellEquivEmbedding_dirEdge1, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
/-- Sequence list of `dirEdge2 a b c` is `[a, b, c]`. -/
@[simp] theorem edgeSeq_dirEdge2 {V : Type*} [LinearOrder V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    edgeSeq (dirEdge2 a b c hab hac hbc) = [a, b, c] := by
  rw [edgeSeq, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [permCellEquivEmbedding_dirEdge2, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
/-- Equality criterion for directed `0`-hyperedges. -/
theorem dirEdge0_eq_iff {V : Type*} [LinearOrder V] {a b : V} :
    dirEdge0 a = dirEdge0 b ↔ a = b :=
  ⟨fun h ↦ by
    have h0 := congrArg (fun e ↦ permCellEquivEmbedding V 0 e 0) h
    rwa [permCellEquivEmbedding_dirEdge0, permCellEquivEmbedding_dirEdge0] at h0,
   fun h ↦ h ▸ rfl⟩
/-- Equality criterion for directed `1`-hyperedges. -/
theorem dirEdge1_eq_iff {V : Type*} [LinearOrder V] {a b c d : V}
    {hab : a ≠ b} {hcd : c ≠ d} : dirEdge1 a b hab = dirEdge1 c d hcd ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨by
      have h0 := congrArg (fun e ↦ permCellEquivEmbedding V 1 e 0) h
      simpa only [permCellEquivEmbedding_dirEdge1, Matrix.cons_val_zero] using h0,
    by
      have h1 := congrArg (fun e ↦ permCellEquivEmbedding V 1 e 1) h
      simpa only [permCellEquivEmbedding_dirEdge1, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using h1⟩,
   fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩
/-- Canonical decomposition of any directed `1`-hyperedge into `dirEdge1 a b hab`. -/
theorem eq_dirEdge1 {V : Type*} [LinearOrder V] (e : DirectedHyperedge V 1) :
    ∃ (a b : V) (hab : a ≠ b), e = dirEdge1 a b hab :=
  let g := permCellEquivEmbedding V 1 e
  ⟨g 0, g 1, fun h ↦ absurd (g.injective h) (by decide), by
    apply (permCellEquivEmbedding V 1).injective; ext i
    rw [permCellEquivEmbedding_dirEdge1]; fin_cases i <;> rfl⟩
/-- Canonical decomposition of any directed `2`-hyperedge into `dirEdge2 a b c`. -/
theorem eq_dirEdge2 {V : Type*} [LinearOrder V] (e : DirectedHyperedge V 2) :
    ∃ (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c), e = dirEdge2 a b c hab hac hbc :=
  let g := permCellEquivEmbedding V 2 e
  ⟨g 0, g 1, g 2, fun h ↦ absurd (g.injective h) (by decide),
    fun h ↦ absurd (g.injective h) (by decide), fun h ↦ absurd (g.injective h) (by decide), by
    apply (permCellEquivEmbedding V 2).injective; ext i
    rw [permCellEquivEmbedding_dirEdge2]; fin_cases i <;> rfl⟩
/-- Hyperdigraph specified by a finite set of vertex sequences. -/
@[expose] def hyperdigraphOfSeqs {V : Type*} [LinearOrder V] (seqs : Finset (List V)) :
    Hyperdigraph V where
  edgeSet := {p | edgeSeq p.2 ∈ seqs}
/-- Edge-degree membership in `hyperdigraphOfSeqs`. -/
theorem mem_hyperdigraphOfSeqs_edgesInDegree {V : Type*} [LinearOrder V]
    (seqs : Finset (List V)) (n : ℕ) (e : DirectedHyperedge V n) :
    e ∈ (hyperdigraphOfSeqs seqs).edgesInDegree n ↔ edgeSeq e ∈ seqs := Iff.rfl
/-- Membership in `1`-hyperedges of `hyperdigraphOfSeqs` via an indexed pair array. -/
theorem mem_edges1_range_iff {V : Type*} [LinearOrder V] {seqs : Finset (List V)} {m : ℕ}
    (pairs : Fin m → V × V) (hp : ∀ i, (pairs i).1 ≠ (pairs i).2)
    (cells : Fin m → DirectedHyperedge V 1)
    (hcells : ∀ i, cells i = dirEdge1 (pairs i).1 (pairs i).2 (hp i))
    (hmem : ∀ a b : V, [a, b] ∈ seqs ↔ ∃ i, pairs i = (a, b)) (e : DirectedHyperedge V 1) :
    e ∈ (hyperdigraphOfSeqs seqs).edgesInDegree 1 ↔ e ∈ Set.range cells := by
  rcases eq_dirEdge1 e with ⟨a, b, hab, rfl⟩; constructor
  · intro h; rw [mem_hyperdigraphOfSeqs_edgesInDegree, edgeSeq_dirEdge1, hmem] at h
    obtain ⟨i, hi⟩ := h; exact ⟨i, by rw [hcells i, dirEdge1_eq_iff]; exact Prod.ext_iff.mp hi⟩
  · rintro ⟨i, hi⟩; rw [← hi, hcells i, mem_hyperdigraphOfSeqs_edgesInDegree, edgeSeq_dirEdge1,
      hmem]; exact ⟨i, rfl⟩
/-- Membership in `2`-hyperedges of `hyperdigraphOfSeqs` via an indexed triple array. -/
theorem mem_edges2_range_iff {V : Type*} [LinearOrder V] {seqs : Finset (List V)} {m : ℕ}
    (triples : Fin m → V × V × V)
    (hp : ∀ i, (triples i).1 ≠ (triples i).2.1 ∧ (triples i).1 ≠ (triples i).2.2 ∧
      (triples i).2.1 ≠ (triples i).2.2) (cells : Fin m → DirectedHyperedge V 2)
    (hcells : ∀ i, cells i = dirEdge2 (triples i).1 (triples i).2.1 (triples i).2.2
      (hp i).1 (hp i).2.1 (hp i).2.2)
    (hmem : ∀ a b c : V, [a, b, c] ∈ seqs ↔ ∃ i, triples i = (a, b, c))
    (e : DirectedHyperedge V 2) :
    e ∈ (hyperdigraphOfSeqs seqs).edgesInDegree 2 ↔ e ∈ Set.range cells := by
  rcases eq_dirEdge2 e with ⟨a, b, c, hab, hac, hbc, rfl⟩; constructor
  · intro h; rw [mem_hyperdigraphOfSeqs_edgesInDegree, edgeSeq_dirEdge2, hmem] at h
    obtain ⟨i, hi⟩ := h; refine ⟨i, ?_⟩
    rw [hcells i]; apply (permCellEquivEmbedding V 2).injective; ext k
    rw [permCellEquivEmbedding_dirEdge2, permCellEquivEmbedding_dirEdge2]
    rcases Prod.ext_iff.mp hi with ⟨h1, h2⟩; rcases Prod.ext_iff.mp h2 with ⟨h2, h3⟩
    fin_cases k <;> simp [h1, h2, h3]
  · rintro ⟨i, hi⟩; rw [← hi, hcells i, mem_hyperdigraphOfSeqs_edgesInDegree, edgeSeq_dirEdge2,
      hmem]; exact ⟨i, rfl⟩
private theorem mem_diChain_euclid_iff {V : Type*} [Fintype V] [LinearOrder V]
    (H : Hyperdigraph V) (p : ℕ) (x : (AmbDi V).chain p) :
    (AlgebraicTopology.finsuppEquivEuclideanSpace (DirectedHyperedge V p)).symm x ∈
        hyperdigraphChainSubmodule H ℝ p ↔ ∀ e, e ∉ H.edgesInDegree p → x e = 0 := by
  rw [mem_hyperdigraphChainSubmodule_iff]
  simp only [Finsupp.mem_support_iff, ne_eq,
    AlgebraicTopology.finsuppEquivEuclideanSpace_symm_apply]
  exact ⟨fun h e he ↦ by_contra fun hxe ↦ he (h e hxe),
    fun h e hxe ↦ by_contra fun he ↦ hxe (h e he)⟩
private theorem mem_diInf_zero_iff {V : Type*} [Fintype V] [LinearOrder V]
    (H : Hyperdigraph V) (x : (AmbDi V).chain 0) :
    x ∈ DiInf H 0 ↔ ∀ e, e ∉ H.edgesInDegree 0 → x e = 0 := by
  rw [mem_hyperdigraphRealInfSubmodule_iff, mem_hyperdigraphInfSubmodule_zero,
    mem_diChain_euclid_iff]
/-- Membership criterion for `Ω_{p+1}(H; ℝ)` in Euclidean coordinates. -/
theorem mem_diInf_succ_iff {V : Type*} [Fintype V] [LinearOrder V]
    (H : Hyperdigraph V) (p : ℕ) (x : (AmbDi V).chain (p + 1)) :
    x ∈ DiInf H (p + 1) ↔ (∀ e, e ∉ H.edgesInDegree (p + 1) → x e = 0) ∧
      (∀ d, d ∉ H.edgesInDegree p → ((AmbDi V).d p x) d = 0) := by
  rw [mem_hyperdigraphRealInfSubmodule_iff, mem_hyperdigraphInfSubmodule_succ,
    mem_diChain_euclid_iff, ← ambientHyperdigraphHilbertComplex_d_symm, mem_diChain_euclid_iff]
/-- Vanishing of `Ω_p(H; ℝ)` when `H.edgesInDegree p = ∅`. -/
theorem diInf_eq_bot_of_edges_empty {V : Type*} [Fintype V] [LinearOrder V]
    (H : Hyperdigraph V) {p : ℕ} (h : H.edgesInDegree p = ∅) : DiInf H p = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; ext e
  have hmem := hyperdigraphInfSubmodule_le H ℝ p ((mem_hyperdigraphRealInfSubmodule_iff H p).mp hx)
  exact (mem_diChain_euclid_iff H p x).mp hmem e (h ▸ Set.notMem_empty e)
/-- Vanishing of `n`-hyperedges when all sequences have length `≤ n`. -/
theorem edgesInDegree_empty_of_length_le {V : Type*} [LinearOrder V]
    (seqs : Finset (List V)) {n : ℕ} (hlen : ∀ l ∈ seqs, l.length ≤ n) :
    (hyperdigraphOfSeqs seqs).edgesInDegree n = ∅ := by
  ext e; simp only [mem_hyperdigraphOfSeqs_edgesInDegree, Set.mem_empty_iff_false, iff_false]
  intro he; have := hlen (edgeSeq e) he; have : (edgeSeq e).length = n + 1 := by simp [edgeSeq]
  omega
/-- Empty orthonormal basis for a trivial hyperdigraph chain space. -/
@[expose] def emptyDiBasis {V : Type*} [Fintype V] [LinearOrder V] (H : Hyperdigraph V) (p : ℕ)
    (hbot : DiInf H p = ⊥) : OrthonormalBasis (Fin 0) ℝ ((DiCplx H).chain p) :=
  OrthonormalBasis.mk (v := Fin.elim0) (orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i) (fun x _ ↦ by
    rw [show x = 0 from Subtype.ext <| (Submodule.mem_bot ℝ).mp (hbot ▸ x.2)]
    exact (Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → _))).zero_mem)
private theorem ambientDi_d_single {V : Type*} [Fintype V] [LinearOrder V] (n : ℕ)
    (e : DirectedHyperedge V (n + 1)) : (AmbDi V).d n (eSingle e (1 : ℝ)) =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) • eSingle (seqFace n i e) (1 : ℝ) := by
  have hsingle : ∀ {m : ℕ} (d : DirectedHyperedge V m), eSingle d (1 : ℝ) =
      AlgebraicTopology.finsuppEquivEuclideanSpace (DirectedHyperedge V m) (Finsupp.single d 1) :=
    fun d ↦ by ext i; rw [AlgebraicTopology.finsuppEquivEuclideanSpace_apply, PiLp.single_apply,
      Finsupp.single_apply]; by_cases hid : i = d <;> simp [hid, Ne.symm]
  rw [hsingle e, ambientHyperdigraphHilbertComplex_d_finsupp, seqBoundary_single, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, ← hsingle (seqFace n i e)]
private theorem seqFace_dirEdge1 {V : Type*} [LinearOrder V] {a b : V} (hab : a ≠ b) :
    seqFace 0 0 (dirEdge1 a b hab) = dirEdge0 b ∧
      seqFace 0 1 (dirEdge1 a b hab) = dirEdge0 a := by
  constructor <;> apply directedHyperedge_zero_ext <;>
    (rw [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply,
      Fin.succAboveEmb_apply, permCellEquivEmbedding_dirEdge0, Fin.succAbove]
     simp only [Fin.castSucc_zero, lt_self_iff_false, zero_lt_one, ↓reduceIte,
       Fin.succ_zero_eq_one]
     change (permCellEquivEmbedding V 1 (dirEdge1 a b hab)) _ = _
     rw [permCellEquivEmbedding_dirEdge1]; rfl)
private theorem seqFace_dirEdge2 {V : Type*} [LinearOrder V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    seqFace 1 0 (dirEdge2 a b c hab hac hbc) = dirEdge1 b c hbc ∧
      seqFace 1 1 (dirEdge2 a b c hab hac hbc) = dirEdge1 a c hac ∧
      seqFace 1 2 (dirEdge2 a b c hab hac hbc) = dirEdge1 a b hab := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply (permCellEquivEmbedding V 1).injective; ext i
     rw [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply, Fin.succAboveEmb_apply,
       permCellEquivEmbedding_dirEdge1, permCellEquivEmbedding_dirEdge2]
     fin_cases i <;> rfl)
private theorem ambientDi_d_zero_dirEdge1 {V : Type*} [Fintype V] [LinearOrder V]
    {a b : V} (hab : a ≠ b) : (AmbDi V).d 0 (eSingle (dirEdge1 a b hab) (1 : ℝ)) =
      eSingle (dirEdge0 b) (1 : ℝ) - eSingle (dirEdge0 a) (1 : ℝ) := by
  rw [ambientDi_d_single, Fin.sum_univ_two, (seqFace_dirEdge1 hab).1, (seqFace_dirEdge1 hab).2]
  simp [sub_eq_add_neg]
private theorem ambientDi_d_one_dirEdge2 {V : Type*} [Fintype V] [LinearOrder V]
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (AmbDi V).d 1 (eSingle (dirEdge2 a b c hab hac hbc) (1 : ℝ)) =
      eSingle (dirEdge1 b c hbc) (1 : ℝ) - eSingle (dirEdge1 a c hac) (1 : ℝ) +
        eSingle (dirEdge1 a b hab) (1 : ℝ) := by
  rw [ambientDi_d_single, Fin.sum_univ_three, (seqFace_dirEdge2 hab hac hbc).1,
    (seqFace_dirEdge2 hab hac hbc).2.1, (seqFace_dirEdge2 hab hac hbc).2.2]
  norm_num; rw [sub_eq_add_neg]
private theorem inner_eSingle {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    ⟪eSingle a (1 : ℝ), eSingle b (1 : ℝ)⟫_ℝ = if a = b then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
  change (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) b (1 : ℝ))).ofLp a = if a = b then 1 else 0
  rw [WithLp.ofLp_toLp, Pi.single_apply]
private theorem inner_eSingle_dirEdge0 {V : Type*} [Fintype V] [LinearOrder V] (a b : V) :
    ⟪eSingle (dirEdge0 a) (1 : ℝ), eSingle (dirEdge0 b) (1 : ℝ)⟫_ℝ = if a = b then 1 else 0 := by
  rw [inner_eSingle]; simp only [dirEdge0_eq_iff]
private theorem inner_eSingle_dirEdge1 {V : Type*} [Fintype V] [LinearOrder V]
    {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) :
    ⟪eSingle (dirEdge1 a b hab) (1 : ℝ), eSingle (dirEdge1 c d hcd) (1 : ℝ)⟫_ℝ =
      if a = c ∧ b = d then 1 else 0 := by
  rw [inner_eSingle]; simp only [dirEdge1_eq_iff]
private theorem inner_ambientDi_d_zero {V : Type*} [Fintype V] [LinearOrder V]
    {a b v : V} (hab : a ≠ b) :
    ⟪(AmbDi V).d 0 (eSingle (dirEdge1 a b hab) (1 : ℝ)), eSingle (dirEdge0 v) (1 : ℝ)⟫_ℝ =
      (if b = v then 1 else 0) - (if a = v then 1 else 0) := by
  rw [ambientDi_d_zero_dirEdge1, inner_sub_left, inner_eSingle_dirEdge0, inner_eSingle_dirEdge0]
private theorem ambientDi_d_zero_apply {V : Type*} [Fintype V] [LinearOrder V]
    {a b v : V} (hab : a ≠ b) :
    ((AmbDi V).d 0 (eSingle (dirEdge1 a b hab) (1 : ℝ))) (dirEdge0 v) =
      (if b = v then 1 else 0) - (if a = v then 1 else 0) := by
  have h := inner_ambientDi_d_zero hab (v := v)
  rwa [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h
/-- Inner product of ambient `d_1` on `dirEdge2` against `dirEdge1`. -/
theorem inner_ambientDi_d_one {V : Type*} [Fintype V] [LinearOrder V]
    {a b c u v : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (huv : u ≠ v) :
    ⟪(AmbDi V).d 1 (eSingle (dirEdge2 a b c hab hac hbc) (1 : ℝ)),
      eSingle (dirEdge1 u v huv) (1 : ℝ)⟫_ℝ = (if b = u ∧ c = v then 1 else 0) -
        (if a = u ∧ c = v then 1 else 0) + (if a = u ∧ b = v then 1 else 0) := by
  rw [ambientDi_d_one_dirEdge2, inner_add_left, inner_sub_left, inner_eSingle_dirEdge1,
    inner_eSingle_dirEdge1, inner_eSingle_dirEdge1]
private theorem ambientDi_d_one_apply {V : Type*} [Fintype V] [LinearOrder V]
    {a b c u v : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (huv : u ≠ v) :
    ((AmbDi V).d 1 (eSingle (dirEdge2 a b c hab hac hbc) (1 : ℝ))) (dirEdge1 u v huv) =
      (if b = u ∧ c = v then 1 else 0) - (if a = u ∧ c = v then 1 else 0) +
        (if a = u ∧ b = v then 1 else 0) := by
  have h := inner_ambientDi_d_one hab hac hbc huv
  rwa [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h
/-- Equality criterion along an injective cell indexing. -/
theorem cells_eq_iff {α : Type*} {m : ℕ} {cells : Fin m → α}
    (hinj : ∀ i j, cells i = cells j → i = j) {i j : Fin m} : cells i = cells j ↔ i = j :=
  ⟨hinj i j, congrArg cells⟩
/-- Non-equality to every element in the range of an indexed family. -/
theorem ne_of_notMem_range {α : Type*} {m : ℕ} {cells : Fin m → α} {e : α}
    (he : e ∉ Set.range cells) (k : Fin m) : e ≠ cells k := fun h ↦ he ⟨k, h.symm⟩
/-- Coordinate evaluation of `EuclideanSpace.single` along an injective family. -/
theorem single_apply_of_inj {α : Type*} [DecidableEq α] {m : ℕ} {cells : Fin m → α}
    (hinj : ∀ i j, cells i = cells j → i = j) (i j : Fin m) :
    (eSingle (cells i) (1 : ℝ)).ofLp (cells j) = if i = j then 1 else 0 := by
  change (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) (cells i) (1 : ℝ))).ofLp (cells j) = _
  rw [WithLp.ofLp_toLp, Pi.single_apply]; simp only [cells_eq_iff hinj, eq_comm]
/-- Inner product of unit directed hyperedge vectors along an injective family. -/
theorem inner_eSingle_of_inj {V : Type*} [Fintype V] [LinearOrder V] {p m : ℕ}
    {cells : Fin m → DirectedHyperedge V p} (hinj : ∀ i j, cells i = cells j → i = j)
    (i j : Fin m) :
    ⟪eSingle (cells i) (1 : ℝ), eSingle (cells j) (1 : ℝ)⟫_ℝ = if i = j then 1 else 0 := by
  rw [inner_eSingle]; simp only [cells_eq_iff hinj]
private theorem sum_single_eq_of_outside {α : Type*} [DecidableEq α]
    (x : EuclideanSpace ℝ α) {m : ℕ} (cells : Fin m → α) (hinj : ∀ i j, cells i = cells j → i = j)
    (hx : ∀ a ∉ Set.range cells, x a = 0) :
    x = ∑ i : Fin m, x (cells i) • eSingle (cells i) (1 : ℝ) := by
  ext a; change x.ofLp a = (∑ i, x (cells i) • eSingle (cells i) (1 : ℝ)).ofLp a
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases ha : a ∈ Set.range cells
  · obtain ⟨i, rfl⟩ := ha; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [show cells i ≠ cells j from fun h ↦ hji (hinj j i h.symm)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [hx a ha]; symm; exact Finset.sum_eq_zero fun j _ ↦ by simp [ne_of_notMem_range ha j]
/-- Coordinate formula for ambient `d_0` on chains supported on `cells`. -/
theorem d_zero_of_outside {V : Type*} [Fintype V] [LinearOrder V]
    {m : ℕ} {pairs : Fin m → V × V} {hp : ∀ i, (pairs i).1 ≠ (pairs i).2}
    {cells : Fin m → DirectedHyperedge V 1}
    (hcells : ∀ i, cells i = dirEdge1 (pairs i).1 (pairs i).2 (hp i))
    (hinj : ∀ i j, cells i = cells j → i = j)
    {x : (AmbDi V).chain 1} (hx : ∀ e ∉ Set.range cells, x e = 0) (v : V) :
    ((AmbDi V).d 0 x) (dirEdge0 v) = ∑ i : Fin m, x (cells i) *
      ((if (pairs i).2 = v then 1 else 0) - if (pairs i).1 = v then 1 else 0) := by
  conv_lhs => rw [sum_single_eq_of_outside x cells hinj hx]
  rw [map_sum]; change (∑ i : Fin m, (AmbDi V).d 0 _).ofLp _ = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, hcells i, ambientDi_d_zero_apply]
/-- Coordinate formula for ambient `d_1` on chains supported on `cells`. -/
theorem d_one_of_outside {V : Type*} [Fintype V] [LinearOrder V]
    {m : ℕ} {triples : Fin m → V × V × V}
    {hp : ∀ i, (triples i).1 ≠ (triples i).2.1 ∧ (triples i).1 ≠ (triples i).2.2 ∧
      (triples i).2.1 ≠ (triples i).2.2}
    {cells : Fin m → DirectedHyperedge V 2}
    (hcells : ∀ i, cells i = dirEdge2 (triples i).1 (triples i).2.1 (triples i).2.2
      (hp i).1 (hp i).2.1 (hp i).2.2) (hinj : ∀ i j, cells i = cells j → i = j)
    {x : (AmbDi V).chain 2} (hx : ∀ e ∉ Set.range cells, x e = 0) {u v : V} (huv : u ≠ v) :
    ((AmbDi V).d 1 x) (dirEdge1 u v huv) = ∑ i : Fin m, x (cells i) *
      ((if (triples i).2.1 = u ∧ (triples i).2.2 = v then 1 else 0) -
        (if (triples i).1 = u ∧ (triples i).2.2 = v then 1 else 0) +
        (if (triples i).1 = u ∧ (triples i).2.1 = v then 1 else 0)) := by
  conv_lhs => rw [sum_single_eq_of_outside x cells hinj hx]
  rw [map_sum]; change (∑ i : Fin m, (AmbDi V).d 1 _).ofLp _ = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, hcells i, ambientDi_d_one_apply]
private def stdDiSubmoduleVec {V : Type*} [Fintype V] [LinearOrder V] (H : Hyperdigraph V)
    (p : ℕ) {m : ℕ} (cells : Fin m → DirectedHyperedge V p)
    (hiff : ∀ x : (AmbDi V).chain p, x ∈ DiInf H p ↔ ∀ a ∉ Set.range cells, x a = 0)
    (i : Fin m) : (DiCplx H).chain p :=
  ⟨eSingle (cells i) (1 : ℝ), (hiff _).mpr fun a ha ↦ by
    rw [PiLp.single_apply]; simp [ne_of_notMem_range ha i]⟩
private def stdDiOrthonormalBasis {V : Type*} [Fintype V] [LinearOrder V] (H : Hyperdigraph V)
    (p : ℕ) {m : ℕ} (cells : Fin m → DirectedHyperedge V p)
    (hinj : ∀ i j, cells i = cells j → i = j)
    (hiff : ∀ x : (AmbDi V).chain p, x ∈ DiInf H p ↔ ∀ a ∉ Set.range cells, x a = 0) :
    OrthonormalBasis (Fin m) ℝ ((DiCplx H).chain p) :=
  OrthonormalBasis.mk (v := stdDiSubmoduleVec H p cells hiff)
    (orthonormal_iff_ite.mpr fun i j ↦ by
      change ⟪(stdDiSubmoduleVec H p cells hiff i).1,
        (stdDiSubmoduleVec H p cells hiff j).1⟫_ℝ = if i = j then 1 else 0
      dsimp only [stdDiSubmoduleVec]; exact inner_eSingle_of_inj hinj i j)
    (fun x _ ↦ by
      have hx : x = ∑ i : Fin m, x.1 (cells i) • stdDiSubmoduleVec H p cells hiff i :=
        Subtype.ext <| (sum_single_eq_of_outside x.1 cells hinj ((hiff x.1).mp x.2)).trans
          (map_sum (DiInf H p).subtype (fun i : Fin m ↦ x.1 (cells i) •
            (stdDiSubmoduleVec H p cells hiff i : DiInf H p)) Finset.univ).symm
      rw [hx]; exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
private theorem coe_stdDiOrthonormalBasis {V : Type*} [Fintype V] [LinearOrder V]
    {H : Hyperdigraph V} {p m : ℕ} {cells : Fin m → DirectedHyperedge V p}
    {hinj : ∀ i j, cells i = cells j → i = j}
    {hiff : ∀ x : (AmbDi V).chain p, x ∈ DiInf H p ↔ ∀ a ∉ Set.range cells, x a = 0}
    (i : Fin m) : ((stdDiOrthonormalBasis H p cells hinj hiff i).1 : (AmbDi V).chain p) =
      eSingle (cells i) (1 : ℝ) := by
  have h : stdDiOrthonormalBasis H p cells hinj hiff i = stdDiSubmoduleVec H p cells hiff i :=
    congrFun (OrthonormalBasis.coe_mk (v := stdDiSubmoduleVec H p cells hiff) _ _) i
  rw [h]; rfl
/-- Antitonicity on `Fin (n + 1)` from adjacent step inequalities. -/
theorem antitone_fin_succ {n : ℕ} {f : Fin (n + 1) → ℝ}
    (h : ∀ i : Fin n, f i.succ ≤ f i.castSucc) : Antitone f := by
  have hnat : ∀ b a : ℕ, (ha : a < n + 1) → (hb : b < n + 1) → a ≤ b → f ⟨b, hb⟩ ≤ f ⟨a, ha⟩ := by
    intro b; induction b with
    | zero => intro a ha _ hab; obtain rfl := Nat.eq_zero_of_le_zero hab; exact le_rfl
    | succ k ih =>
      intro a ha _ hab; rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (h ⟨k, by omega⟩).trans (ih a ha (by omega) (Nat.lt_succ_iff.mp hlt))
  exact fun a b hab ↦ hnat b.1 a.1 a.2 b.2 hab
/-- Nonvanishing of a `Fin (n + 1)` vector from one nonzero entry. -/
theorem vec_ne_zero {n : ℕ} {v : Fin (n + 1) → ℝ} {k : Fin (n + 1)} (hk : v k ≠ 0) :
    v ≠ 0 := fun h ↦ hk (congrFun h k)
/-- Spectral and Betti certification for `hyperdigraphLaplacian` from orthogonal eigenvectors. -/
theorem spectral_betti_of_orthogonal_eigs {V : Type*} [Fintype V] [LinearOrder V]
    (H : Hyperdigraph V) (p n : ℕ) (b : OrthonormalBasis (Fin n) ℝ ((DiCplx H).chain p))
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hMat : (DiLap H p).toLinearMap.toMatrix b.toBasis b.toBasis = M)
    (hM : M.IsHermitian) (v : Fin n → Fin n → ℝ) (hv_nz : ∀ i, v i ≠ 0)
    (hv_orth : ∀ i j, i < j → dotProduct (v i) (v j) = 0) {μd μa : Fin n → ℝ} (hμ : Antitone μd)
    (hrev : ∀ i, μa i = μd i.rev) (heig : ∀ i, M *ᵥ v i = μd i • v i)
    (c : ℕ) (hcard : Finset.card (Finset.univ.filter fun i : Fin n ↦ μa i = 0) = c) :
    (∀ i : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ i = μd (Fin.cast (Fintype.card_fin n) i)) ∧
      (∀ k : Fin (Module.finrank ℝ ((DiCplx H).chain p)), ascEig (DiLap H p) (isSymDiLap H p) k =
          μa (Fin.cast ((Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin n)) k)) ∧
      (hyperdigraphBetti H ℝ p = c ∧ (DiCplx H).bettiNumber p = c) := by
  let T := DiLap H p; have hT := isSymDiLap H p
  let x : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (v i)
  have hx_nz : ∀ i, x i ≠ 0 := fun i h ↦ hv_nz i (congrArg WithLp.ofLp h)
  let u : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ (‖x i‖⁻¹) • x i
  have hu_orth : Orthonormal ℝ u := orthonormal_iff_ite.mpr fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [u, hij.ne, ite_false, real_inner_smul_left, real_inner_smul_right, mul_eq_zero]
      exact Or.inr (Or.inr <| by
        rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; exact hv_orth i j hij)
    · simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx_nz i))]
    · simp only [u, hij.ne', ite_false, real_inner_smul_left, real_inner_smul_right, mul_eq_zero]
      exact Or.inr (Or.inr <| by rw [EuclideanSpace.inner_toLp_toLp]; exact hv_orth j i hij)
  let w₀ : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hu_orth (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hu_orth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).ge
  have hw₀_eig : ∀ i, M.toEuclideanLin (w₀ i) = μd i • w₀ i := fun i ↦ by
    rw [OrthonormalBasis.coe_mk]; apply WithLp.ofLp_injective
    change M *ᵥ ((‖x i‖⁻¹) • v i) = μd i • ((‖x i‖⁻¹) • v i)
    rw [Matrix.mulVec_smul, heig i, smul_comm]
  have hSymM : M.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have heigM := hSymM.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin w₀ hμ hw₀_eig
  have hM₀ : ∀ i : Fin (Fintype.card (Fin n)),
      hM.eigenvalues₀ i = μd (Fin.cast (Fintype.card_fin n) i) := fun i ↦ by
    change hSymM.eigenvalues finrank_euclideanSpace i = _
    rw [hSymM.eigenvalues_cast finrank_euclideanSpace finrank_euclideanSpace_fin
      (Fintype.card_fin n) i, heigM]
  let w := w₀.map b.repr.symm
  have hInter : ∀ y, T (b.repr.symm y) = b.repr.symm (M.toEuclideanLin y) := fun y ↦ by
    apply b.repr.injective; rw [LinearIsometryEquiv.apply_symm_apply]
    apply WithLp.ofLp_injective; ext i
    have hEntry : ∀ j, b.repr (T (b j)) i = M i j := fun j ↦ by
      rw [← hMat, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis]; rfl
    change (b.repr (T (b.repr.symm y))).ofLp i = (M *ᵥ y.ofLp) i
    rw [← b.sum_repr_symm y, map_sum, map_sum]; simp_rw [map_smul]
    change (∑ j : Fin n, y.ofLp j • b.repr (T (b j))).ofLp i = ∑ j : Fin n, M i j * y.ofLp j
    rw [WithLp.ofLp_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
      change y.ofLp j * (b.repr (T (b j))).ofLp i = M i j * y.ofLp j; rw [hEntry j, mul_comm]
  have hdim : Module.finrank ℝ ((DiCplx H).chain p) = n :=
    (Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin n)
  have heigT := hT.eigenvalues_eq_of_eigenbasis hdim w hμ fun i ↦ by
    change T (b.repr.symm (w₀ i)) = μd i • b.repr.symm (w₀ i); rw [hInter, hw₀_eig, map_smul]
  have hasc : ∀ k : Fin (Module.finrank ℝ ((DiCplx H).chain p)),
      ascEig T hT k = μa (Fin.cast hdim k) := fun k ↦ by
    rw [AlgebraicTopology.ascEigenvalue_def, hT.eigenvalues_cast rfl hdim hdim k.rev, heigT, hrev]
    congr 1; ext; simp [Fin.rev, hdim]
  have hzero : AlgebraicTopology.zeroEigenvalueCount T hT = c := by
    rw [AlgebraicTopology.zeroEigenvalueCount_def, ← hcard]
    refine Finset.card_equiv (Fin.revPerm.trans (finCongr hdim)) fun i ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply, Fin.revPerm_apply,
      finCongr_apply]
    have h1 := hasc i.rev; rw [AlgebraicTopology.ascEigenvalue_def, Fin.rev_rev] at h1; rw [h1]
  refine ⟨hM₀, hasc, ?_⟩
  rw [bettiNumber_hyperdigraphHilbertComplex_eq,
    ← zeroEigenvalueCount_hyperdigraphLaplacian_eq_betti, hzero]; exact ⟨rfl, rfl⟩
/-- Top-degree Laplacian matrix formula when `Ω_{p+2}(H; ℝ) = ⊥`. -/
theorem toMatrix_laplacian_top_eq_zero {V : Type*} [Fintype V] [LinearOrder V]
    {H : Hyperdigraph V} {p m₀ m₁ : ℕ} (b₀ : OrthonormalBasis (Fin m₀) ℝ ((DiCplx H).chain p))
    (b₁ : OrthonormalBasis (Fin m₁) ℝ ((DiCplx H).chain (p + 1))) (hbot : DiInf H (p + 2) = ⊥) :
    (DiLap H (p + 1)).toLinearMap.toMatrix b₁.toBasis b₁.toBasis =
      leftBMat ((DiCplx H).d p) b₁ b₀ * (leftBMat ((DiCplx H).d p) b₁ b₀)ᵀ := by
  let b₂ := emptyDiBasis H (p + 2) hbot
  rw [toMatrix_hyperdigraphLaplacian_succ H p b₀ b₁ b₂]
  have hz : leftBMat ((DiCplx H).d (p + 1)) b₂ b₁ = 0 := by ext i; exact Fin.elim0 i
  rw [hz, Matrix.transpose_zero, Matrix.mul_zero, zero_add]
private theorem mul_transpose_eq_of_int {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (BR : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℤ)
    (LR : Matrix (Fin n) (Fin n) ℝ) (hB : ∀ i j, BR i j = (B i j : ℝ))
    (hL : ∀ i j, LR i j = (L i j : ℝ)) (h : Bᵀ * B = L) : BRᵀ * BR = LR := by
  have hBR : BR = B.map (Int.castRingHom ℝ) := Matrix.ext hB
  have hLR : LR = L.map (Int.castRingHom ℝ) := Matrix.ext hL
  rw [hBR, hLR, ← Matrix.transpose_map, ← Matrix.map_mul, h]
private theorem succ_laplacian_eq_of_int {m₀ m₁ m₂ : ℕ} (B1 : Matrix (Fin m₁) (Fin m₀) ℤ)
    (B1R : Matrix (Fin m₁) (Fin m₀) ℝ) (B2 : Matrix (Fin m₂) (Fin m₁) ℤ)
    (B2R : Matrix (Fin m₂) (Fin m₁) ℝ) (L : Matrix (Fin m₁) (Fin m₁) ℤ)
    (LR : Matrix (Fin m₁) (Fin m₁) ℝ) (hB1 : ∀ i j, B1R i j = (B1 i j : ℝ))
    (hB2 : ∀ i j, B2R i j = (B2 i j : ℝ)) (hL : ∀ i j, LR i j = (L i j : ℝ))
    (h : B2ᵀ * B2 + B1 * B1ᵀ = L) : B2Rᵀ * B2R + B1R * B1Rᵀ = LR := by
  have hB1R : B1R = B1.map (Int.castRingHom ℝ) := Matrix.ext hB1
  have hB2R : B2R = B2.map (Int.castRingHom ℝ) := Matrix.ext hB2
  have hLR : LR = L.map (Int.castRingHom ℝ) := Matrix.ext hL
  rw [hB1R, hB2R, hLR, ← Matrix.transpose_map, ← Matrix.transpose_map,
    ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _), h]
private theorem mul_self_transpose_eq_of_int {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (BR : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin m) (Fin m) ℤ)
    (LR : Matrix (Fin m) (Fin m) ℝ) (hB : ∀ i j, BR i j = (B i j : ℝ))
    (hL : ∀ i j, LR i j = (L i j : ℝ)) (h : B * Bᵀ = L) : BR * BRᵀ = LR := by
  have hBR : BR = B.map (Int.castRingHom ℝ) := Matrix.ext hB
  have hLR : LR = L.map (Int.castRingHom ℝ) := Matrix.ext hL
  rw [hBR, hLR, ← Matrix.transpose_map, ← Matrix.map_mul, h]
private theorem spectral_betti_of_int {V : Type*} [Fintype V] [LinearOrder V]
    (H : Hyperdigraph V) (p n : ℕ) (b : OrthonormalBasis (Fin (n + 1)) ℝ ((DiCplx H).chain p))
    {MR : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hMat : (DiLap H p).toLinearMap.toMatrix b.toBasis b.toBasis = MR) (hMR : MR.IsHermitian)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (cDen : ℤ) (hcDen : 0 < cDen)
    (hM : ∀ i j, MR i j = (M i j : ℝ) / (cDen : ℝ)) (v : Fin (n + 1) → Fin (n + 1) → ℤ)
    (hv_nz : ∀ i : Fin (n + 1), ∃ k, v i k ≠ 0)
    (hv_orth : ∀ i j, i < j → (Finset.univ.sum fun k : Fin (n + 1) ↦ v i k * v j k) = 0)
    (μdZ μaZ : Fin (n + 1) → ℤ) {μd μa : Fin (n + 1) → ℝ}
    (hμd : ∀ i, μd i = (μdZ i : ℝ) / (cDen : ℝ)) (hμa : ∀ i, μa i = (μaZ i : ℝ) / (cDen : ℝ))
    (hanti : ∀ i : Fin n, μdZ i.succ ≤ μdZ i.castSucc) (hrevZ : ∀ i, μaZ i = μdZ i.rev)
    (heig : ∀ i k, (Finset.univ.sum fun j : Fin (n + 1) ↦ M k j * v i j) = μdZ i * v i k)
    (c : ℕ) (hcard : Finset.card (Finset.univ.filter fun i : Fin (n + 1) ↦ μaZ i = 0) = c) :
    (∀ i : Fin (Fintype.card (Fin (n + 1))),
        hMR.eigenvalues₀ i = μd (Fin.cast (Fintype.card_fin (n + 1)) i)) ∧
      (∀ k : Fin (Module.finrank ℝ ((DiCplx H).chain p)),
        ascEig (DiLap H p) (isSymDiLap H p) k = μa (Fin.cast
          ((Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin (n + 1))) k)) ∧
      (hyperdigraphBetti H ℝ p = c ∧ (DiCplx H).bettiNumber p = c) := by
  have hcR : (cDen : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hcDen.ne'
  refine spectral_betti_of_orthogonal_eigs H p (n + 1) b hMat hMR
    (fun i k ↦ (v i k : ℝ))
    (fun i ↦ let ⟨k, hk⟩ := hv_nz i; vec_ne_zero (k := k) (Int.cast_ne_zero.mpr hk))
    (fun i j hij ↦ by
      simpa [dotProduct, Int.cast_sum, Int.cast_mul] using
        congrArg (Int.cast : ℤ → ℝ) (hv_orth i j hij))
    (μd := μd) (μa := μa)
    (antitone_fin_succ fun i ↦ by
      rw [hμd i.succ, hμd i.castSucc]
      exact div_le_div_of_nonneg_right (Int.cast_le.mpr (hanti i)) (by positivity))
    (fun i ↦ by rw [hμa i, hμd i.rev, hrevZ i])
    (fun i ↦ by
      ext k; rw [hμd i]
      have h := congrArg (Int.cast : ℤ → ℝ) (heig i k); simp only [Int.cast_sum, Int.cast_mul] at h
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hM, div_mul_eq_mul_div,
        ← Finset.sum_div]
      rw [h, mul_div_assoc])
    c ?_
  rw [← hcard]; congr 1; ext i; simp [Finset.mem_filter, hμa i, hcR]
end Helpers

/-! ### 2. Sec. 3.4 Example 1 (`Fin 5`) and non-orthonormal adjoint counterexample -/

section CalcEx1
/-- Directed hyperedge sequence list of `calcEx1` on `Fin 5` (including `[0]..[4]`). -/
@[expose] def calcEx1Seqs : Finset (List (Fin 5)) :=
  {[0], [1], [2], [3], [4], [0, 1], [1, 4], [0, 2], [2, 4], [0, 3], [3, 4],
   [0, 1, 4], [0, 2, 4], [0, 3, 4]}
/-- The five-vertex hyperdigraph from Section 3.4 Example 1 on `Fin 5` (`0..4` shifting `1..5`),
including the intended `0`-hyperedges `(0)..(4)`. -/
def calcEx1 : Hyperdigraph (Fin 5) := hyperdigraphOfSeqs calcEx1Seqs
/-- Edge-degree membership in `calcEx1`. -/
theorem mem_calcEx1_edgesInDegree (n : ℕ) (e : DirectedHyperedge (Fin 5) n) :
    e ∈ calcEx1.edgesInDegree n ↔ edgeSeq e ∈ calcEx1Seqs := Iff.rfl
private def calcEx1Pairs : Fin 6 → Fin 5 × Fin 5 :=
  ![(0, 1), (1, 4), (0, 2), (2, 4), (0, 3), (3, 4)]
/-- Indexed family of the six directed `1`-hyperedges of `calcEx1`. -/
def calcEx1Cells1 : Fin 6 → DirectedHyperedge (Fin 5) 1 := fun i ↦
  dirEdge1 (calcEx1Pairs i).1 (calcEx1Pairs i).2 (by fin_cases i <;> decide)
private def calcEx1Triples : Fin 3 → Fin 5 × Fin 5 × Fin 5 := ![(0, 1, 4), (0, 2, 4), (0, 3, 4)]
/-- Indexed family of the three directed `2`-hyperedges of `calcEx1`. -/
def calcEx1Cells2 : Fin 3 → DirectedHyperedge (Fin 5) 2 := fun i ↦
  dirEdge2 (calcEx1Triples i).1 (calcEx1Triples i).2.1 (calcEx1Triples i).2.2
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
private theorem calcEx1Cells1_inj : ∀ i j, calcEx1Cells1 i = calcEx1Cells1 j → i = j :=
  fun i j h ↦ by
    have hs := congrArg edgeSeq h
    dsimp only [calcEx1Cells1] at hs; rw [edgeSeq_dirEdge1, edgeSeq_dirEdge1] at hs
    clear h; revert i j hs; decide
private theorem calcEx1Cells2_inj : ∀ i j, calcEx1Cells2 i = calcEx1Cells2 j → i = j :=
  fun i j h ↦ by
    have hs := congrArg edgeSeq h
    dsimp only [calcEx1Cells2] at hs; rw [edgeSeq_dirEdge2, edgeSeq_dirEdge2] at hs
    clear h; revert i j hs; decide
private theorem calcEx1_edges0_all (e : DirectedHyperedge (Fin 5) 0) :
    e ∈ calcEx1.edgesInDegree 0 := by
  rw [eq_vertexCell e, mem_calcEx1_edgesInDegree, show vertexCell _ = dirEdge0 _ from rfl,
    edgeSeq_dirEdge0]
  generalize permCellEquivEmbedding (Fin 5) 0 e 0 = a; fin_cases a <;> decide
private theorem calcEx1_edges1_iff (e : DirectedHyperedge (Fin 5) 1) :
    e ∈ calcEx1.edgesInDegree 1 ↔ e ∈ Set.range calcEx1Cells1 :=
  mem_edges1_range_iff calcEx1Pairs (fun i ↦ by fin_cases i <;> decide) calcEx1Cells1
    (fun _ ↦ rfl) (by decide) e
private theorem calcEx1_edges2_iff (e : DirectedHyperedge (Fin 5) 2) :
    e ∈ calcEx1.edgesInDegree 2 ↔ e ∈ Set.range calcEx1Cells2 :=
  mem_edges2_range_iff calcEx1Triples (fun i ↦ by fin_cases i <;> decide) calcEx1Cells2
    (fun _ ↦ rfl) (by decide) e
/-- Every ambient `0`-chain on `Fin 5` lies in `Ω_0(calcEx1; ℝ)`. -/
theorem calcEx1_chain_zero_iff (x : (AmbDi (Fin 5)).chain 0) : x ∈ DiInf calcEx1 0 := by
  rw [mem_diInf_zero_iff]; exact fun e he ↦ absurd (calcEx1_edges0_all e) he
/-- `Ω_1(calcEx1; ℝ)` consists of chains supported on the six `1`-hyperedges of `calcEx1`. -/
theorem calcEx1_chain_one_iff (x : (AmbDi (Fin 5)).chain 1) :
    x ∈ DiInf calcEx1 1 ↔ ∀ e ∉ Set.range calcEx1Cells1, x e = 0 := by
  rw [mem_diInf_succ_iff]
  exact ⟨fun ⟨h1, _⟩ e he ↦ h1 e (mt (calcEx1_edges1_iff e).mp he), fun hx ↦
    ⟨fun e he ↦ hx e (mt (calcEx1_edges1_iff e).mpr he),
     fun d hd ↦ absurd (calcEx1_edges0_all d) hd⟩⟩
/-- `Ω_2(calcEx1; ℝ)` consists of chains supported on `(0,1,4),(0,2,4),(0,3,4)` summing to `0`. -/
theorem calcEx1_chain_two_iff (x : (AmbDi (Fin 5)).chain 2) :
    x ∈ DiInf calcEx1 2 ↔ (∀ e ∉ Set.range calcEx1Cells2, x e = 0) ∧
      x (calcEx1Cells2 0) + x (calcEx1Cells2 1) + x (calcEx1Cells2 2) = 0 := by
  rw [mem_diInf_succ_iff, show (∀ e, e ∉ calcEx1.edgesInDegree 2 → x e = 0) ↔
      ∀ e ∉ Set.range calcEx1Cells2, x e = 0 from
    ⟨fun h e he ↦ h e (mt (calcEx1_edges2_iff e).mp he),
     fun h e he ↦ h e (mt (calcEx1_edges2_iff e).mpr he)⟩]
  refine ⟨fun ⟨hx, hdx⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hsum⟩ ↦ ⟨hx, ?_⟩⟩
  · have h0 := hdx (dirEdge1 0 4 (by decide))
      (by rw [mem_calcEx1_edgesInDegree, edgeSeq_dirEdge1]; decide)
    rw [d_one_of_outside (hp := fun i ↦ by fin_cases i <;> decide) (fun _ ↦ rfl)
      calcEx1Cells2_inj hx, Fin.sum_univ_three] at h0
    simp only [calcEx1Triples, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, and_false, and_self, and_true, ↓reduceIte] at h0
    simp only [calcEx1Cells2, calcEx1Triples, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; linarith
  · intro d hd; rcases eq_dirEdge1 d with ⟨u, v, huv, rfl⟩
    rw [mem_calcEx1_edgesInDegree, edgeSeq_dirEdge1] at hd
    rw [d_one_of_outside (hp := fun i ↦ by fin_cases i <;> decide) (fun _ ↦ rfl)
      calcEx1Cells2_inj hx, Fin.sum_univ_three]
    by_cases h04 : (0 : Fin 5) = u ∧ (4 : Fin 5) = v
    · rcases h04 with ⟨rfl, rfl⟩
      simp only [calcEx1Triples, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, and_false, and_self, and_true, ↓reduceIte]
      simp only [calcEx1Cells2, calcEx1Triples, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hsum; linarith
    · have hne : ¬((1 : Fin 5) = u ∧ (4 : Fin 5) = v) ∧ ¬((0 : Fin 5) = u ∧ (1 : Fin 5) = v) ∧
          ¬((2 : Fin 5) = u ∧ (4 : Fin 5) = v) ∧ ¬((0 : Fin 5) = u ∧ (2 : Fin 5) = v) ∧
          ¬((3 : Fin 5) = u ∧ (4 : Fin 5) = v) ∧ ¬((0 : Fin 5) = u ∧ (3 : Fin 5) = v) := by
        revert hd; fin_cases u <;> fin_cases v <;> decide
      simp [calcEx1Triples, h04, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1,
        hne.2.2.2.2.2]
/-- In degrees `p ≥ 3`, `Ω_p(calcEx1; ℝ) = ⊥`. -/
theorem calcEx1_chain_ge_three_eq_bot (n : ℕ) : DiInf calcEx1 (n + 3) = ⊥ :=
  diInf_eq_bot_of_edges_empty calcEx1 <| edgesInDegree_empty_of_length_le calcEx1Seqs fun l hl ↦
    ((by decide : ∀ s ∈ calcEx1Seqs, s.length ≤ 3) l hl).trans (by omega)
/-- Standard orthonormal basis `(0), (1), (2), (3), (4)` of `Ω_0(calcEx1; ℝ)`. -/
def calcEx1Basis0 : OrthonormalBasis (Fin 5) ℝ ((DiCplx calcEx1).chain 0) :=
  stdDiOrthonormalBasis calcEx1 0 dirEdge0 (fun _ _ h ↦ dirEdge0_eq_iff.mp h)
    (fun x ↦ ⟨fun _ e he ↦ absurd ⟨permCellEquivEmbedding (Fin 5) 0 e 0,
      (eq_vertexCell e).symm⟩ he, fun _ ↦ calcEx1_chain_zero_iff x⟩)
/-- Standard orthonormal basis `(0,1),(1,4),(0,2),(2,4),(0,3),(3,4)` of `Ω_1(calcEx1; ℝ)`. -/
def calcEx1Basis1 : OrthonormalBasis (Fin 6) ℝ ((DiCplx calcEx1).chain 1) :=
  stdDiOrthonormalBasis calcEx1 1 calcEx1Cells1 calcEx1Cells1_inj calcEx1_chain_one_iff
/-- Ambient value of `calcEx1Basis0 i`. -/
@[simp] theorem coe_calcEx1Basis0_apply (i : Fin 5) :
    ((calcEx1Basis0 i).1 : (AmbDi (Fin 5)).chain 0) = eSingle (dirEdge0 i) (1 : ℝ) := by
  dsimp only [calcEx1Basis0]; rw [coe_stdDiOrthonormalBasis]
/-- Ambient value of `calcEx1Basis1 i`. -/
@[simp] theorem coe_calcEx1Basis1_apply (i : Fin 6) :
    ((calcEx1Basis1 i).1 : (AmbDi (Fin 5)).chain 1) = eSingle (calcEx1Cells1 i) (1 : ℝ) := by
  dsimp only [calcEx1Basis1]; rw [coe_stdDiOrthonormalBasis]
/-- Ambient `2`-chain values of the orthonormal basis `(x), (y)` of `Ω_2(calcEx1; ℝ)`. -/
def calcEx1Vec2Val : Fin 2 → (AmbDi (Fin 5)).chain 2
  | 0 => (1 / √2) • eSingle (calcEx1Cells2 0) 1 - (1 / √2) • eSingle (calcEx1Cells2 1) 1
  | 1 => -(1 / √6) • eSingle (calcEx1Cells2 0) 1 - (1 / √6) • eSingle (calcEx1Cells2 1) 1 +
      (2 / √6) • eSingle (calcEx1Cells2 2) 1
private def calcEx1Vec2 : Fin 2 → (DiCplx calcEx1).chain 2
  | 0 => ⟨calcEx1Vec2Val 0, (calcEx1_chain_two_iff _).mpr
      ⟨fun e he ↦ by simp [calcEx1Vec2Val, ne_of_notMem_range he],
       by simp [calcEx1Vec2Val, cells_eq_iff calcEx1Cells2_inj]⟩⟩
  | 1 => ⟨calcEx1Vec2Val 1, (calcEx1_chain_two_iff _).mpr
      ⟨fun e he ↦ by simp [calcEx1Vec2Val, ne_of_notMem_range he],
       by simp [calcEx1Vec2Val, cells_eq_iff calcEx1Cells2_inj]; ring⟩⟩
/-- Orthonormal basis `(x), (y)` of `Ω_2(calcEx1; ℝ)`. -/
def calcEx1Basis2 : OrthonormalBasis (Fin 2) ℝ ((DiCplx calcEx1).chain 2) :=
  OrthonormalBasis.mk (v := calcEx1Vec2)
    (orthonormal_iff_ite.mpr fun i j ↦ by
      have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have h2nz : √2 ≠ 0 := by positivity
      have h6nz : √6 ≠ 0 := by positivity
      change ⟪(calcEx1Vec2 i).1, (calcEx1Vec2 j).1⟫_ℝ = if i = j then 1 else 0
      fin_cases i <;> fin_cases j <;>
        (simp only [calcEx1Vec2, calcEx1Vec2Val, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          inner_eSingle_of_inj calcEx1Cells2_inj, Fin.reduceEq, ↓reduceIte]
         field_simp; ring_nf; simp [h2, h6]))
    (fun x _ ↦ by
      set y : (AmbDi (Fin 5)).chain 2 := x.1
      obtain ⟨hsup, hsum⟩ := (calcEx1_chain_two_iff y).mp x.2
      have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2nz : √2 ≠ 0 := by positivity
      have h6nz : √6 ≠ 0 := by positivity
      let a0 := y (calcEx1Cells2 0); let a1 := y (calcEx1Cells2 1); let a2 := y (calcEx1Cells2 2)
      have hx_eq : x = ((a0 - a1) / √2) • calcEx1Vec2 0 + (√6 * a2 / 2) • calcEx1Vec2 1 := by
        apply Subtype.ext; ext e
        change y.ofLp e = (((a0 - a1) / √2) • (calcEx1Vec2 0).1 +
          (√6 * a2 / 2) • (calcEx1Vec2 1).1).ofLp e
        by_cases he : e ∈ Set.range calcEx1Cells2
        · obtain ⟨i, rfl⟩ := he; fin_cases i <;>
            simp only [calcEx1Vec2, calcEx1Vec2Val, a0, a1, a2, PiLp.add_apply, PiLp.sub_apply,
              PiLp.smul_apply, smul_eq_mul, single_apply_of_inj calcEx1Cells2_inj]
          · norm_num; field_simp; ring_nf; simp [h2]; linarith
          · norm_num; field_simp; ring_nf; simp [h2]; linarith
          · norm_num; field_simp
        · rw [hsup e he]; simp [calcEx1Vec2, calcEx1Vec2Val, ne_of_notMem_range he]
      rw [hx_eq]; exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
/-- Ambient value of `calcEx1Basis2 i`. -/
@[simp] theorem coe_calcEx1Basis2_apply (i : Fin 2) :
    ((calcEx1Basis2 i).1 : (AmbDi (Fin 5)).chain 2) = calcEx1Vec2Val i := by
  have h : calcEx1Basis2 i = calcEx1Vec2 i :=
    congrFun (OrthonormalBasis.coe_mk (v := calcEx1Vec2) _ _) i
  rw [h]; fin_cases i <;> rfl
/-- Chain-space dimensions of `calcEx1`: `5, 6, 2`, and `0` in degrees `≥ 3`. -/
theorem calcEx1_finrank_chain :
    ∀ p : ℕ, Module.finrank ℝ ((DiCplx calcEx1).chain p) =
      match p with | 0 => 5 | 1 => 6 | 2 => 2 | _ + 3 => 0
  | 0 => (Module.finrank_eq_card_basis calcEx1Basis0.toBasis).trans (Fintype.card_fin 5)
  | 1 => (Module.finrank_eq_card_basis calcEx1Basis1.toBasis).trans (Fintype.card_fin 6)
  | 2 => (Module.finrank_eq_card_basis calcEx1Basis2.toBasis).trans (Fintype.card_fin 2)
  | n + 3 => (Module.finrank_eq_card_basis
      (emptyDiBasis calcEx1 (n + 3) (calcEx1_chain_ge_three_eq_bot n)).toBasis).trans
      (Fintype.card_fin 0)
private def calcEx1IntB1 : Matrix (Fin 6) (Fin 5) ℤ :=
  !![-1, 1, 0, 0, 0; 0, -1, 0, 0, 1; -1, 0, 1, 0, 0;
     0, 0, -1, 0, 1; -1, 0, 0, 1, 0; 0, 0, 0, -1, 1]
/-- Explicit `6 × 5` boundary matrix `B_1` of `calcEx1`. -/
@[expose] def calcEx1BoundaryMatrix1 : Matrix (Fin 6) (Fin 5) ℝ :=
  !![-1, 1, 0, 0, 0; 0, -1, 0, 0, 1; -1, 0, 1, 0, 0;
     0, 0, -1, 0, 1; -1, 0, 0, 1, 0; 0, 0, 0, -1, 1]
/-- Explicit `2 × 6` boundary matrix `B_2` of `calcEx1`. -/
@[expose] def calcEx1BoundaryMatrix2 : Matrix (Fin 2) (Fin 6) ℝ :=
  !![1 / √2, 1 / √2, -(1 / √2), -(1 / √2), 0, 0;
     -(1 / √6), -(1 / √6), -(1 / √6), -(1 / √6), 2 / √6, 2 / √6]
/-- `B_1` agrees with `leftBoundaryMatrix ((hyperdigraphHilbertComplex calcEx1).d 0)`. -/
theorem leftBoundaryMatrix_calcEx1_d_zero :
    leftBMat ((DiCplx calcEx1).d 0) calcEx1Basis1 calcEx1Basis0 = calcEx1BoundaryMatrix1 := by
  ext i k; rw [AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbDi (Fin 5)).d 0 (calcEx1Basis1 i).1, (calcEx1Basis0 k).1⟫_ℝ = _
  rw [coe_calcEx1Basis1_apply, coe_calcEx1Basis0_apply, calcEx1Cells1, inner_ambientDi_d_zero]
  fin_cases i <;> fin_cases k <;> simp [calcEx1Pairs, calcEx1BoundaryMatrix1]
private theorem inner_calcEx1Cells2_d_one (j : Fin 3) (k : Fin 6) :
    ⟪(AmbDi (Fin 5)).d 1 (eSingle (calcEx1Cells2 j) (1 : ℝ)),
      eSingle (calcEx1Cells1 k) (1 : ℝ)⟫_ℝ =
      (!![(1 : ℤ), 1, 0, 0, 0, 0; 0, 0, 1, 1, 0, 0; 0, 0, 0, 0, 1, 1] :
        Matrix (Fin 3) (Fin 6) ℤ) j k := by
  rw [show calcEx1Cells2 j = dirEdge2 _ _ _ _ _ _ from rfl,
    show calcEx1Cells1 k = dirEdge1 _ _ _ from rfl, inner_ambientDi_d_one]
  fin_cases j <;> fin_cases k <;> simp [calcEx1Triples, calcEx1Pairs]
/-- `B_2` agrees with `leftBoundaryMatrix ((hyperdigraphHilbertComplex calcEx1).d 1)`. -/
theorem leftBoundaryMatrix_calcEx1_d_one :
    leftBMat ((DiCplx calcEx1).d 1) calcEx1Basis2 calcEx1Basis1 = calcEx1BoundaryMatrix2 := by
  ext i k; rw [AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbDi (Fin 5)).d 1 (calcEx1Basis2 i).1, (calcEx1Basis1 k).1⟫_ℝ = _
  rw [coe_calcEx1Basis2_apply, coe_calcEx1Basis1_apply]; fin_cases i
  · dsimp only [calcEx1Vec2Val]
    rw [map_sub, map_smul, map_smul, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_calcEx1Cells2_d_one, inner_calcEx1Cells2_d_one]
    fin_cases k <;> simp [calcEx1BoundaryMatrix2]
  · dsimp only [calcEx1Vec2Val]
    rw [map_add, map_sub, map_smul, map_smul, map_smul, inner_add_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_calcEx1Cells2_d_one, inner_calcEx1Cells2_d_one, inner_calcEx1Cells2_d_one]
    fin_cases k <;> simp [calcEx1BoundaryMatrix2]
private def calcEx1IntL0 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![3, -1, -1, -1, 0; -1, 2, 0, 0, -1; -1, 0, 2, 0, -1; -1, 0, 0, 2, -1; 0, -1, -1, -1, 3]
/-- Explicit `5 × 5` Laplacian matrix `L_0` of `calcEx1`. -/
@[expose] def calcEx1LaplacianMatrix0 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![3, -1, -1, -1, 0; -1, 2, 0, 0, -1; -1, 0, 2, 0, -1; -1, 0, 0, 2, -1; 0, -1, -1, -1, 3]
/-- Explicit `6 × 6` Laplacian matrix `L_1` of `calcEx1`. -/
@[expose] def calcEx1LaplacianMatrix1 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![8 / 3, -(1 / 3), 2 / 3, -(1 / 3), 2 / 3, -(1 / 3);
     -(1 / 3), 8 / 3, -(1 / 3), 2 / 3, -(1 / 3), 2 / 3;
     2 / 3, -(1 / 3), 8 / 3, -(1 / 3), 2 / 3, -(1 / 3);
     -(1 / 3), 2 / 3, -(1 / 3), 8 / 3, -(1 / 3), 2 / 3;
     2 / 3, -(1 / 3), 2 / 3, -(1 / 3), 8 / 3, -(1 / 3);
     -(1 / 3), 2 / 3, -(1 / 3), 2 / 3, -(1 / 3), 8 / 3]
/-- Explicit `2 × 2` Laplacian matrix `L_2` of `calcEx1`. -/
@[expose] def calcEx1LaplacianMatrix2 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 2]
/-- Orthonormal-basis matrix of `hyperdigraphLaplacian calcEx1 0` is `calcEx1LaplacianMatrix0`. -/
theorem toMatrix_calcEx1_laplacian_zero :
    (DiLap calcEx1 0).toLinearMap.toMatrix calcEx1Basis0.toBasis calcEx1Basis0.toBasis =
      calcEx1LaplacianMatrix0 := by
  rw [toMatrix_hyperdigraphLaplacian_zero calcEx1 calcEx1Basis0 calcEx1Basis1,
    leftBoundaryMatrix_calcEx1_d_zero]
  exact mul_transpose_eq_of_int calcEx1IntB1 calcEx1BoundaryMatrix1 calcEx1IntL0
    calcEx1LaplacianMatrix0
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [calcEx1IntB1, calcEx1BoundaryMatrix1])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [calcEx1IntL0, calcEx1LaplacianMatrix0])
    (by decide)
/-- Orthonormal-basis matrix of `hyperdigraphLaplacian calcEx1 1` is `calcEx1LaplacianMatrix1`. -/
theorem toMatrix_calcEx1_laplacian_one :
    (DiLap calcEx1 1).toLinearMap.toMatrix calcEx1Basis1.toBasis calcEx1Basis1.toBasis =
      calcEx1LaplacianMatrix1 := by
  have h2i : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have h6i : (√6)⁻¹ ^ 2 = (6 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [toMatrix_hyperdigraphLaplacian_succ calcEx1 0 calcEx1Basis0 calcEx1Basis1 calcEx1Basis2,
    leftBoundaryMatrix_calcEx1_d_zero, leftBoundaryMatrix_calcEx1_d_one]
  ext i j; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    (simp [calcEx1BoundaryMatrix1, calcEx1BoundaryMatrix2, calcEx1LaplacianMatrix1, one_div]
     ring_nf; simp [h2i, h6i]; norm_num)
/-- Orthonormal-basis matrix of `hyperdigraphLaplacian calcEx1 2` is `calcEx1LaplacianMatrix2`. -/
theorem toMatrix_calcEx1_laplacian_two :
    (DiLap calcEx1 2).toLinearMap.toMatrix calcEx1Basis2.toBasis calcEx1Basis2.toBasis =
      calcEx1LaplacianMatrix2 := by
  have h2i : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have h6i : (√6)⁻¹ ^ 2 = (6 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [toMatrix_laplacian_top_eq_zero calcEx1Basis1 calcEx1Basis2
      (calcEx1_chain_ge_three_eq_bot 0), leftBoundaryMatrix_calcEx1_d_one]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]; fin_cases i <;> fin_cases j
  · simp [calcEx1BoundaryMatrix2, calcEx1LaplacianMatrix2, one_div]; ring_nf; rw [h2i]; norm_num
  · simp [calcEx1BoundaryMatrix2, calcEx1LaplacianMatrix2, one_div]
  · simp [calcEx1BoundaryMatrix2, calcEx1LaplacianMatrix2, one_div]
  · simp [calcEx1BoundaryMatrix2, calcEx1LaplacianMatrix2, one_div]; ring_nf; rw [h6i]; norm_num
/-- `calcEx1LaplacianMatrix0` is Hermitian. -/
theorem isHermitian_calcEx1LaplacianMatrix0 : calcEx1LaplacianMatrix0.IsHermitian :=
  toMatrix_calcEx1_laplacian_zero ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 0 calcEx1Basis0
/-- `calcEx1LaplacianMatrix1` is Hermitian. -/
theorem isHermitian_calcEx1LaplacianMatrix1 : calcEx1LaplacianMatrix1.IsHermitian :=
  toMatrix_calcEx1_laplacian_one ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 1 calcEx1Basis1
/-- `calcEx1LaplacianMatrix2` is Hermitian. -/
theorem isHermitian_calcEx1LaplacianMatrix2 : calcEx1LaplacianMatrix2.IsHermitian :=
  toMatrix_calcEx1_laplacian_two ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 2 calcEx1Basis2
/-- Degree-`0` spectrum `{0, 2, 2, 3, 5}` and Betti number `β_0 = 1` of `calcEx1`. -/
theorem calcEx1_spectrum_zero :
    (∀ i, isHermitian_calcEx1LaplacianMatrix0.eigenvalues₀ i =
        ![5, 3, 2, 2, 0] (Fin.cast (Fintype.card_fin 5) i)) ∧
      (∀ k, ascEig (DiLap calcEx1 0) (isSymDiLap calcEx1 0) k =
        ![0, 2, 2, 3, 5] (Fin.cast (calcEx1_finrank_chain 0) k)) ∧
      (hyperdigraphBetti calcEx1 ℝ 0 = 1 ∧ (DiCplx calcEx1).bettiNumber 0 = 1) :=
  spectral_betti_of_int calcEx1 0 4 calcEx1Basis0 toMatrix_calcEx1_laplacian_zero
    isHermitian_calcEx1LaplacianMatrix0 calcEx1IntL0 1 (by decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [calcEx1IntL0, calcEx1LaplacianMatrix0])
    ![![3, -2, -2, -2, 3], ![1, 0, 0, 0, -1], ![0, 1, -1, 0, 0],
      ![0, 1, 1, -2, 0], ![1, 1, 1, 1, 1]]
    (by decide) (by decide) ![5, 3, 2, 2, 0] ![0, 2, 2, 3, 5]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (by decide) (by decide) (by decide) 1 (by decide)
private def calcEx1IntL1 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![8, -1, 2, -1, 2, -1; -1, 8, -1, 2, -1, 2; 2, -1, 8, -1, 2, -1;
     -1, 2, -1, 8, -1, 2; 2, -1, 2, -1, 8, -1; -1, 2, -1, 2, -1, 8]
/-- Degree-`1` spectrum `{2, 2, 2, 2, 3, 5}` and Betti number `β_1 = 0` of `calcEx1`. -/
theorem calcEx1_spectrum_one :
    (∀ i, isHermitian_calcEx1LaplacianMatrix1.eigenvalues₀ i =
        ![5, 3, 2, 2, 2, 2] (Fin.cast (Fintype.card_fin 6) i)) ∧
      (∀ k, ascEig (DiLap calcEx1 1) (isSymDiLap calcEx1 1) k =
        ![2, 2, 2, 2, 3, 5] (Fin.cast (calcEx1_finrank_chain 1) k)) ∧
      (hyperdigraphBetti calcEx1 ℝ 1 = 0 ∧ (DiCplx calcEx1).bettiNumber 1 = 0) :=
  spectral_betti_of_int calcEx1 1 5 calcEx1Basis1 toMatrix_calcEx1_laplacian_one
    isHermitian_calcEx1LaplacianMatrix1 calcEx1IntL1 3 (by decide)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [calcEx1IntL1, calcEx1LaplacianMatrix1] <;> norm_num)
    ![![1, -1, 1, -1, 1, -1], ![1, 1, 1, 1, 1, 1], ![1, 0, -1, 0, 0, 0],
      ![0, 1, 0, -1, 0, 0], ![1, 0, 1, 0, -2, 0], ![0, 1, 0, 1, 0, -2]]
    (by decide) (by decide) ![15, 9, 6, 6, 6, 6] ![6, 6, 6, 6, 9, 15]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (by decide) (by decide) (by decide) 0 (by decide)
/-- Degree-`2` spectrum `{2, 2}` and Betti number `β_2 = 0` of `calcEx1`. -/
theorem calcEx1_spectrum_two :
    (∀ i, isHermitian_calcEx1LaplacianMatrix2.eigenvalues₀ i =
        ![2, 2] (Fin.cast (Fintype.card_fin 2) i)) ∧
      (∀ k, ascEig (DiLap calcEx1 2) (isSymDiLap calcEx1 2) k =
        ![2, 2] (Fin.cast (calcEx1_finrank_chain 2) k)) ∧
      (hyperdigraphBetti calcEx1 ℝ 2 = 0 ∧ (DiCplx calcEx1).bettiNumber 2 = 0) :=
  spectral_betti_of_int calcEx1 2 1 calcEx1Basis2 toMatrix_calcEx1_laplacian_two
    isHermitian_calcEx1LaplacianMatrix2 !![2, 0; 0, 2] 1 (by decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [calcEx1LaplacianMatrix2])
    ![![1, 0], ![0, 1]] (by decide) (by decide) ![2, 2] ![2, 2]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (by decide) (by decide) (by decide) 0 (by decide)
/-- Non-orthonormal basis vectors `v₁ = (0,1,4) - (0,2,4)` and `v₂ = (0,1,4) - (0,3,4)` of
`Ω_2(calcEx1; ℝ)`. -/
def calcEx1NonOrthoVec : Fin 2 → (DiCplx calcEx1).chain 2
  | 0 => ⟨eSingle (calcEx1Cells2 0) 1 - eSingle (calcEx1Cells2 1) 1,
      (calcEx1_chain_two_iff _).mpr ⟨fun e he ↦ by simp [ne_of_notMem_range he],
       by simp [cells_eq_iff calcEx1Cells2_inj]⟩⟩
  | 1 => ⟨eSingle (calcEx1Cells2 0) 1 - eSingle (calcEx1Cells2 2) 1,
      (calcEx1_chain_two_iff _).mpr ⟨fun e he ↦ by simp [ne_of_notMem_range he],
       by simp [cells_eq_iff calcEx1Cells2_inj]⟩⟩
/-- Non-orthonormal basis `{v₁, v₂}` of `Ω_2(calcEx1; ℝ)`. -/
def calcEx1NonOrthoBasis2 : Module.Basis (Fin 2) ℝ ((DiCplx calcEx1).chain 2) :=
  Module.Basis.mk
    (linearIndependent_iff.mpr fun l hl ↦ by
      have hsub := congrArg (fun z : (DiCplx calcEx1).chain 2 ↦ z.1) hl
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
        at hsub
      change (l 0 • (calcEx1NonOrthoVec 0).1 + l 1 • (calcEx1NonOrthoVec 1).1) = 0 at hsub
      have h1 := congrArg (fun z : (AmbDi (Fin 5)).chain 2 ↦ z (calcEx1Cells2 1)) hsub
      have h2 := congrArg (fun z : (AmbDi (Fin 5)).chain 2 ↦ z (calcEx1Cells2 2)) hsub
      simp only [calcEx1NonOrthoVec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, single_apply_of_inj calcEx1Cells2_inj] at h1 h2
      norm_num at h1 h2; ext i; fin_cases i <;> assumption)
    (fun x _ ↦ by
      set y : (AmbDi (Fin 5)).chain 2 := x.1
      obtain ⟨hsup, hsum⟩ := (calcEx1_chain_two_iff y).mp x.2
      have hx : x = (-y (calcEx1Cells2 1)) • calcEx1NonOrthoVec 0 +
          (-y (calcEx1Cells2 2)) • calcEx1NonOrthoVec 1 := by
        apply Subtype.ext; ext e
        change y.ofLp e = ((-y (calcEx1Cells2 1)) • (calcEx1NonOrthoVec 0).1 +
          (-y (calcEx1Cells2 2)) • (calcEx1NonOrthoVec 1).1).ofLp e
        by_cases he : e ∈ Set.range calcEx1Cells2
        · obtain ⟨i, rfl⟩ := he; fin_cases i <;>
            simp only [calcEx1NonOrthoVec, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
              smul_eq_mul, single_apply_of_inj calcEx1Cells2_inj]
          · norm_num; linarith
          · norm_num
          · norm_num
        · rw [hsup e he]; simp [calcEx1NonOrthoVec, ne_of_notMem_range he]
      rw [hx]; exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
/-- Non-orthonormal boundary matrix `B̃_2` of `d_2` with respect to `{v₁, v₂}` and
`calcEx1Basis1`. -/
@[expose] def calcEx1NonOrthoB2 : Matrix (Fin 2) (Fin 6) ℝ :=
  !![1, 1, -1, -1, 0, 0; 1, 1, 0, 0, -1, -1]
/-- With respect to `calcEx1NonOrthoBasis2` and `calcEx1Basis1`, the representation matrix of
`d_2` is `calcEx1NonOrthoB2ᵀ` (left-action matrix `calcEx1NonOrthoB2`). -/
theorem toMatrix_calcEx1_d_one_nonOrtho :
    LinearMap.toMatrix calcEx1NonOrthoBasis2 calcEx1Basis1.toBasis ((DiCplx calcEx1).d 1) =
      calcEx1NonOrthoB2ᵀ := by
  ext k i
  rw [LinearMap.toMatrix_apply, Matrix.transpose_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  have hbi : calcEx1NonOrthoBasis2 i = calcEx1NonOrthoVec i := by simp [calcEx1NonOrthoBasis2]
  rw [hbi]; change ⟪(calcEx1Basis1 k).1, (AmbDi (Fin 5)).d 1 (calcEx1NonOrthoVec i).1⟫_ℝ = _
  rw [real_inner_comm, coe_calcEx1Basis1_apply]; fin_cases i <;>
    (dsimp only [calcEx1NonOrthoVec]
     rw [map_sub, inner_sub_left, inner_calcEx1Cells2_d_one, inner_calcEx1Cells2_d_one]
     fin_cases k <;> simp [calcEx1NonOrthoB2])
/-- Non-orthonormal basis adjoint failure counterexample: the linear map `T` with matrix
`calcEx1NonOrthoB2` sends `(0,1)` to `v₁ + v₂`, giving
`⟪d_2 v₁, (0,1)⟫_ℝ = 1 ≠ 3 = ⟪v₁, T (0,1)⟫_ℝ`, so `T` is not `(d_2)^*`. -/
theorem calcEx1_nonOrtho_transpose_ne_adjoint :
    let T : (DiCplx calcEx1).chain 1 →ₗ[ℝ] (DiCplx calcEx1).chain 2 :=
      (LinearMap.toMatrix calcEx1Basis1.toBasis calcEx1NonOrthoBasis2).symm calcEx1NonOrthoB2
    T (calcEx1Basis1 0) = calcEx1NonOrthoVec 0 + calcEx1NonOrthoVec 1 ∧
      ⟪(DiCplx calcEx1).d 1 (calcEx1NonOrthoVec 0), calcEx1Basis1 0⟫_ℝ = 1 ∧
      ⟪calcEx1NonOrthoVec 0, T (calcEx1Basis1 0)⟫_ℝ = 3 ∧
      T ≠ (ContinuousLinearMap.adjoint ((DiCplx calcEx1).d 1)).toLinearMap := by
  intro T
  have hmat : LinearMap.toMatrix calcEx1Basis1.toBasis calcEx1NonOrthoBasis2 T =
      calcEx1NonOrthoB2 := LinearEquiv.apply_symm_apply _ _
  have hrepr : ∀ i : Fin 2, calcEx1NonOrthoBasis2.repr (T (calcEx1Basis1 0)) i = 1 := fun i ↦ by
    have := congrFun (congrFun hmat i) 0
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis] at this
    rw [this]; fin_cases i <;> simp [calcEx1NonOrthoB2]
  have hT0 : T (calcEx1Basis1 0) = calcEx1NonOrthoVec 0 + calcEx1NonOrthoVec 1 := by
    rw [← calcEx1NonOrthoBasis2.sum_repr (T (calcEx1Basis1 0)), Fin.sum_univ_two, hrepr 0, hrepr 1]
    simp [calcEx1NonOrthoBasis2]
  have hL : ⟪(DiCplx calcEx1).d 1 (calcEx1NonOrthoVec 0), calcEx1Basis1 0⟫_ℝ = 1 := by
    change ⟪(AmbDi (Fin 5)).d 1 (calcEx1NonOrthoVec 0).1, (calcEx1Basis1 0).1⟫_ℝ = 1
    rw [coe_calcEx1Basis1_apply]; dsimp only [calcEx1NonOrthoVec]
    rw [map_sub, inner_sub_left, inner_calcEx1Cells2_d_one, inner_calcEx1Cells2_d_one]; norm_num
  have hR : ⟪calcEx1NonOrthoVec 0, T (calcEx1Basis1 0)⟫_ℝ = 3 := by
    rw [hT0]
    change ⟪(calcEx1NonOrthoVec 0).1, (calcEx1NonOrthoVec 0).1 + (calcEx1NonOrthoVec 1).1⟫_ℝ = 3
    simp only [calcEx1NonOrthoVec, inner_add_right, inner_sub_left, inner_sub_right,
      inner_eSingle_of_inj calcEx1Cells2_inj, Fin.reduceEq, ↓reduceIte]; norm_num
  refine ⟨hT0, hL, hR, fun hEq ↦ ?_⟩
  have hadj := ContinuousLinearMap.adjoint_inner_right ((DiCplx calcEx1).d 1)
    (calcEx1NonOrthoVec 0) (calcEx1Basis1 0)
  have h2 : T (calcEx1Basis1 0) =
      ContinuousLinearMap.adjoint ((DiCplx calcEx1).d 1) (calcEx1Basis1 0) :=
    congrArg (fun f ↦ f (calcEx1Basis1 0)) hEq
  rw [← h2] at hadj; linarith
end CalcEx1

/-! ### 3. Complete hyperdigraph on three vertices (`Fin 3`, `example:three_combination`) -/

section CompleteHyperdigraph3
/-- Complete hyperdigraph on `Fin 3`, containing all `15` directed hyperedges. -/
def completeHyperdigraph3 : Hyperdigraph (Fin 3) := ⊤
/-- Every directed hyperedge lies in `completeHyperdigraph3`. -/
theorem mem_completeHyperdigraph3_edgesInDegree (n : ℕ) (e : DirectedHyperedge (Fin 3) n) :
    e ∈ completeHyperdigraph3.edgesInDegree n := Set.mem_univ _
private def comp3Pairs : Fin 6 → Fin 3 × Fin 3 :=
  ![(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
/-- Indexed family of the six directed `1`-hyperedges on `Fin 3`. -/
def comp3Cells1 : Fin 6 → DirectedHyperedge (Fin 3) 1 := fun i ↦
  dirEdge1 (comp3Pairs i).1 (comp3Pairs i).2 (by fin_cases i <;> decide)
private def comp3Triples : Fin 6 → Fin 3 × Fin 3 × Fin 3 :=
  ![(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
/-- Indexed family of the six directed `2`-hyperedges on `Fin 3`. -/
def comp3Cells2 : Fin 6 → DirectedHyperedge (Fin 3) 2 := fun i ↦
  dirEdge2 (comp3Triples i).1 (comp3Triples i).2.1 (comp3Triples i).2.2
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
private theorem comp3Cells1_inj : ∀ i j, comp3Cells1 i = comp3Cells1 j → i = j :=
  fun i j h ↦ by
    have hs := congrArg edgeSeq h
    dsimp only [comp3Cells1] at hs; rw [edgeSeq_dirEdge1, edgeSeq_dirEdge1] at hs
    clear h; revert i j hs; decide
private theorem comp3Cells2_inj : ∀ i j, comp3Cells2 i = comp3Cells2 j → i = j :=
  fun i j h ↦ by
    have hs := congrArg edgeSeq h
    dsimp only [comp3Cells2] at hs; rw [edgeSeq_dirEdge2, edgeSeq_dirEdge2] at hs
    clear h; revert i j hs; decide
private theorem comp3_mem_range1 (e : DirectedHyperedge (Fin 3) 1) :
    e ∈ Set.range comp3Cells1 := by
  rcases eq_dirEdge1 e with ⟨a, b, hab, rfl⟩
  obtain ⟨k, hk⟩ := (by decide : ∀ a b : Fin 3, a ≠ b → ∃ k, comp3Pairs k = (a, b)) a b hab
  exact ⟨k, by rw [comp3Cells1, dirEdge1_eq_iff]; exact Prod.ext_iff.mp hk⟩
private theorem comp3_mem_range2 (e : DirectedHyperedge (Fin 3) 2) :
    e ∈ Set.range comp3Cells2 := by
  rcases eq_dirEdge2 e with ⟨a, b, c, hab, hac, hbc, rfl⟩
  obtain ⟨k, hk⟩ := (by decide : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ∃ k, comp3Triples k = (a, b, c)) a b c hab hac hbc
  refine ⟨k, ?_⟩; rw [comp3Cells2]; apply (permCellEquivEmbedding (Fin 3) 2).injective; ext m
  rw [permCellEquivEmbedding_dirEdge2, permCellEquivEmbedding_dirEdge2]
  rcases Prod.ext_iff.mp hk with ⟨h1, h2⟩; rcases Prod.ext_iff.mp h2 with ⟨h2, h3⟩
  fin_cases m <;> simp [h1, h2, h3]
/-- Every ambient `p`-chain on `Fin 3` lies in `Ω_p(completeHyperdigraph3; ℝ)`. -/
theorem completeHyperdigraph3_chain_mem (p : ℕ) (x : (AmbDi (Fin 3)).chain p) :
    x ∈ DiInf completeHyperdigraph3 p := by
  cases p with
  | zero => rw [mem_diInf_zero_iff]; exact fun e he ↦ absurd (Set.mem_univ _) he
  | succ _ => rw [mem_diInf_succ_iff]; exact ⟨fun _ h ↦ absurd (Set.mem_univ _) h,
      fun _ h ↦ absurd (Set.mem_univ _) h⟩
/-- In degrees `p ≥ 3`, `DirectedHyperedge (Fin 3) p` is empty and `Ω_p = ⊥`. -/
theorem completeHyperdigraph3_chain_ge_three_eq_bot (n : ℕ) :
    DiInf completeHyperdigraph3 (n + 3) = ⊥ := by
  rw [eq_bot_iff]; intro x _; rw [Submodule.mem_bot]; ext e
  have hcard :=
    Fintype.card_le_of_injective _ (permCellEquivEmbedding (Fin 3) (n + 3) e).injective
  simp only [Fintype.card_fin] at hcard; omega
/-- Standard orthonormal basis `(0), (1), (2)` of `Ω_0(completeHyperdigraph3; ℝ)`. -/
def comp3Basis0 : OrthonormalBasis (Fin 3) ℝ ((DiCplx completeHyperdigraph3).chain 0) :=
  stdDiOrthonormalBasis completeHyperdigraph3 0 dirEdge0 (fun _ _ h ↦ dirEdge0_eq_iff.mp h)
    (fun x ↦ ⟨fun _ e he ↦ absurd ⟨permCellEquivEmbedding (Fin 3) 0 e 0,
      (eq_vertexCell e).symm⟩ he, fun _ ↦ completeHyperdigraph3_chain_mem 0 x⟩)
/-- Standard orthonormal basis `(01),(02),(10),(12),(20),(21)` of `Ω_1`. -/
def comp3Basis1 : OrthonormalBasis (Fin 6) ℝ ((DiCplx completeHyperdigraph3).chain 1) :=
  stdDiOrthonormalBasis completeHyperdigraph3 1 comp3Cells1 comp3Cells1_inj
    (fun x ↦ ⟨fun _ e he ↦ absurd (comp3_mem_range1 e) he,
      fun _ ↦ completeHyperdigraph3_chain_mem 1 x⟩)
/-- Standard orthonormal basis `(012),(021),(102),(120),(201),(210)` of `Ω_2`. -/
def comp3Basis2 : OrthonormalBasis (Fin 6) ℝ ((DiCplx completeHyperdigraph3).chain 2) :=
  stdDiOrthonormalBasis completeHyperdigraph3 2 comp3Cells2 comp3Cells2_inj
    (fun x ↦ ⟨fun _ e he ↦ absurd (comp3_mem_range2 e) he,
      fun _ ↦ completeHyperdigraph3_chain_mem 2 x⟩)
/-- Ambient value of `comp3Basis0 i`. -/
@[simp] theorem coe_comp3Basis0_apply (i : Fin 3) :
    ((comp3Basis0 i).1 : (AmbDi (Fin 3)).chain 0) = eSingle (dirEdge0 i) (1 : ℝ) := by
  dsimp only [comp3Basis0]; rw [coe_stdDiOrthonormalBasis]
/-- Ambient value of `comp3Basis1 i`. -/
@[simp] theorem coe_comp3Basis1_apply (i : Fin 6) :
    ((comp3Basis1 i).1 : (AmbDi (Fin 3)).chain 1) = eSingle (comp3Cells1 i) (1 : ℝ) := by
  dsimp only [comp3Basis1]; rw [coe_stdDiOrthonormalBasis]
/-- Ambient value of `comp3Basis2 i`. -/
@[simp] theorem coe_comp3Basis2_apply (i : Fin 6) :
    ((comp3Basis2 i).1 : (AmbDi (Fin 3)).chain 2) = eSingle (comp3Cells2 i) (1 : ℝ) := by
  dsimp only [comp3Basis2]; rw [coe_stdDiOrthonormalBasis]
/-- Chain-space dimensions of `completeHyperdigraph3`: `3, 6, 6`, and `0` in degrees `≥ 3`. -/
theorem completeHyperdigraph3_finrank_chain :
    ∀ p : ℕ, Module.finrank ℝ ((DiCplx completeHyperdigraph3).chain p) =
      match p with | 0 => 3 | 1 => 6 | 2 => 6 | _ + 3 => 0
  | 0 => (Module.finrank_eq_card_basis comp3Basis0.toBasis).trans (Fintype.card_fin 3)
  | 1 => (Module.finrank_eq_card_basis comp3Basis1.toBasis).trans (Fintype.card_fin 6)
  | 2 => (Module.finrank_eq_card_basis comp3Basis2.toBasis).trans (Fintype.card_fin 6)
  | n + 3 => (Module.finrank_eq_card_basis (emptyDiBasis completeHyperdigraph3 (n + 3)
      (completeHyperdigraph3_chain_ge_three_eq_bot n)).toBasis).trans (Fintype.card_fin 0)
private def comp3IntB1 : Matrix (Fin 6) (Fin 3) ℤ :=
  !![-1, 1, 0; -1, 0, 1; 1, -1, 0; 0, -1, 1; 1, 0, -1; 0, 1, -1]
private def comp3IntB2 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, -1, 0, 1, 0, 0; -1, 1, 0, 0, 0, 1; 0, 1, 1, -1, 0, 0;
     0, 0, -1, 1, 1, 0; 1, 0, 0, 0, 1, -1; 0, 0, 1, 0, -1, 1]
/-- Explicit `6 × 3` boundary matrix `B_1` of `completeHyperdigraph3`. -/
@[expose] def comp3BoundaryMatrix1 : Matrix (Fin 6) (Fin 3) ℝ :=
  !![-1, 1, 0; -1, 0, 1; 1, -1, 0; 0, -1, 1; 1, 0, -1; 0, 1, -1]
/-- Explicit `6 × 6` boundary matrix `B_2` of `completeHyperdigraph3`. -/
@[expose] def comp3BoundaryMatrix2 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, -1, 0, 1, 0, 0; -1, 1, 0, 0, 0, 1; 0, 1, 1, -1, 0, 0;
     0, 0, -1, 1, 1, 0; 1, 0, 0, 0, 1, -1; 0, 0, 1, 0, -1, 1]
/-- `B_1` agrees with `leftBoundaryMatrix ((DiCplx completeHyperdigraph3).d 0)`. -/
theorem leftBoundaryMatrix_comp3_d_zero :
    leftBMat ((DiCplx completeHyperdigraph3).d 0) comp3Basis1 comp3Basis0 =
      comp3BoundaryMatrix1 := by
  ext i k; rw [AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbDi (Fin 3)).d 0 (comp3Basis1 i).1, (comp3Basis0 k).1⟫_ℝ = _
  rw [coe_comp3Basis1_apply, coe_comp3Basis0_apply, comp3Cells1, inner_ambientDi_d_zero]
  fin_cases i <;> fin_cases k <;> simp [comp3Pairs, comp3BoundaryMatrix1]
/-- `B_2` agrees with `leftBoundaryMatrix ((DiCplx completeHyperdigraph3).d 1)`. -/
theorem leftBoundaryMatrix_comp3_d_one :
    leftBMat ((DiCplx completeHyperdigraph3).d 1) comp3Basis2 comp3Basis1 =
      comp3BoundaryMatrix2 := by
  ext i k; rw [AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbDi (Fin 3)).d 1 (comp3Basis2 i).1, (comp3Basis1 k).1⟫_ℝ = _
  rw [coe_comp3Basis2_apply, coe_comp3Basis1_apply, comp3Cells2, comp3Cells1, inner_ambientDi_d_one]
  fin_cases i <;> fin_cases k <;> simp [comp3Triples, comp3Pairs, comp3BoundaryMatrix2]
private def comp3IntL0 : Matrix (Fin 3) (Fin 3) ℤ := !![4, -2, -2; -2, 4, -2; -2, -2, 4]
private def comp3IntL1 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![5, -1, -2, 0, 0, -1; -1, 5, 0, -1, -2, 0; -2, 0, 5, -1, -1, 0;
     0, -1, -1, 5, 0, -2; 0, -2, -1, 0, 5, -1; -1, 0, 0, -2, -1, 5]
private def comp3IntL2 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![3, -2, -2, 1, 1, 0; -2, 3, 1, 0, -2, 1; -2, 1, 3, -2, 0, 1;
     1, 0, -2, 3, 1, -2; 1, -2, 0, 1, 3, -2; 0, 1, 1, -2, -2, 3]
/-- Explicit `3 × 3` Laplacian matrix `L_0` of `completeHyperdigraph3`. -/
@[expose] def comp3LaplacianMatrix0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4, -2, -2; -2, 4, -2; -2, -2, 4]
/-- Explicit `6 × 6` Laplacian matrix `L_1` of `completeHyperdigraph3`. -/
@[expose] def comp3LaplacianMatrix1 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![5, -1, -2, 0, 0, -1; -1, 5, 0, -1, -2, 0; -2, 0, 5, -1, -1, 0;
     0, -1, -1, 5, 0, -2; 0, -2, -1, 0, 5, -1; -1, 0, 0, -2, -1, 5]
/-- Explicit `6 × 6` Laplacian matrix `L_2` of `completeHyperdigraph3`. -/
@[expose] def comp3LaplacianMatrix2 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![3, -2, -2, 1, 1, 0; -2, 3, 1, 0, -2, 1; -2, 1, 3, -2, 0, 1;
     1, 0, -2, 3, 1, -2; 1, -2, 0, 1, 3, -2; 0, 1, 1, -2, -2, 3]
/-- Orthonormal-basis matrix of `hyperdigraphLaplacian completeHyperdigraph3 0`. -/
theorem toMatrix_comp3_laplacian_zero :
    (DiLap completeHyperdigraph3 0).toLinearMap.toMatrix comp3Basis0.toBasis comp3Basis0.toBasis =
      comp3LaplacianMatrix0 := by
  rw [toMatrix_hyperdigraphLaplacian_zero completeHyperdigraph3 comp3Basis0 comp3Basis1,
    leftBoundaryMatrix_comp3_d_zero]
  exact mul_transpose_eq_of_int comp3IntB1 comp3BoundaryMatrix1 comp3IntL0 comp3LaplacianMatrix0
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [comp3IntB1, comp3BoundaryMatrix1])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [comp3IntL0, comp3LaplacianMatrix0])
    (by decide)
/-- Orthonormal-basis matrix of `hyperdigraphLaplacian completeHyperdigraph3 1`. -/
theorem toMatrix_comp3_laplacian_one :
    (DiLap completeHyperdigraph3 1).toLinearMap.toMatrix comp3Basis1.toBasis comp3Basis1.toBasis =
      comp3LaplacianMatrix1 := by
  rw [toMatrix_hyperdigraphLaplacian_succ completeHyperdigraph3 0 comp3Basis0 comp3Basis1
      comp3Basis2, leftBoundaryMatrix_comp3_d_zero, leftBoundaryMatrix_comp3_d_one]
  exact succ_laplacian_eq_of_int comp3IntB1 comp3BoundaryMatrix1 comp3IntB2 comp3BoundaryMatrix2
    comp3IntL1 comp3LaplacianMatrix1
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [comp3IntB1, comp3BoundaryMatrix1])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [comp3IntB2, comp3BoundaryMatrix2])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [comp3IntL1, comp3LaplacianMatrix1])
    (by decide)
/-- Orthonormal-basis matrix of `hyperdigraphLaplacian completeHyperdigraph3 2`. -/
theorem toMatrix_comp3_laplacian_two :
    (DiLap completeHyperdigraph3 2).toLinearMap.toMatrix comp3Basis2.toBasis comp3Basis2.toBasis =
      comp3LaplacianMatrix2 := by
  rw [toMatrix_laplacian_top_eq_zero comp3Basis1 comp3Basis2
      (completeHyperdigraph3_chain_ge_three_eq_bot 0), leftBoundaryMatrix_comp3_d_one]
  exact mul_self_transpose_eq_of_int comp3IntB2 comp3BoundaryMatrix2 comp3IntL2
    comp3LaplacianMatrix2
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [comp3IntB2, comp3BoundaryMatrix2])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [comp3IntL2, comp3LaplacianMatrix2])
    (by decide)
/-- `comp3LaplacianMatrix0` is Hermitian. -/
theorem isHermitian_comp3LaplacianMatrix0 : comp3LaplacianMatrix0.IsHermitian :=
  toMatrix_comp3_laplacian_zero ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 0 comp3Basis0
/-- `comp3LaplacianMatrix1` is Hermitian. -/
theorem isHermitian_comp3LaplacianMatrix1 : comp3LaplacianMatrix1.IsHermitian :=
  toMatrix_comp3_laplacian_one ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 1 comp3Basis1
/-- `comp3LaplacianMatrix2` is Hermitian. -/
theorem isHermitian_comp3LaplacianMatrix2 : comp3LaplacianMatrix2.IsHermitian :=
  toMatrix_comp3_laplacian_two ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 2 comp3Basis2
/-- Degree-`0` spectrum `{0, 6, 6}` and Betti number `β_0 = 1` of `completeHyperdigraph3`. -/
theorem completeHyperdigraph3_spectrum_zero :
    (∀ i, isHermitian_comp3LaplacianMatrix0.eigenvalues₀ i =
        ![6, 6, 0] (Fin.cast (Fintype.card_fin 3) i)) ∧
      (∀ k, ascEig (DiLap completeHyperdigraph3 0) (isSymDiLap completeHyperdigraph3 0) k =
        ![0, 6, 6] (Fin.cast (completeHyperdigraph3_finrank_chain 0) k)) ∧
      (hyperdigraphBetti completeHyperdigraph3 ℝ 0 = 1 ∧
        (DiCplx completeHyperdigraph3).bettiNumber 0 = 1) :=
  spectral_betti_of_int completeHyperdigraph3 0 2 comp3Basis0 toMatrix_comp3_laplacian_zero
    isHermitian_comp3LaplacianMatrix0 comp3IntL0 1 (by decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [comp3IntL0, comp3LaplacianMatrix0])
    ![![1, -1, 0], ![1, 1, -2], ![1, 1, 1]] (by decide) (by decide) ![6, 6, 0] ![0, 6, 6]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (by decide) (by decide) (by decide) 1 (by decide)
/-- Degree-`1` spectrum `{1, 4, 4, 6, 6, 9}` and Betti number `β_1 = 0` of
`completeHyperdigraph3`. -/
theorem completeHyperdigraph3_spectrum_one :
    (∀ i, isHermitian_comp3LaplacianMatrix1.eigenvalues₀ i =
        ![9, 6, 6, 4, 4, 1] (Fin.cast (Fintype.card_fin 6) i)) ∧
      (∀ k, ascEig (DiLap completeHyperdigraph3 1) (isSymDiLap completeHyperdigraph3 1) k =
        ![1, 4, 4, 6, 6, 9] (Fin.cast (completeHyperdigraph3_finrank_chain 1) k)) ∧
      (hyperdigraphBetti completeHyperdigraph3 ℝ 1 = 0 ∧
        (DiCplx completeHyperdigraph3).bettiNumber 1 = 0) :=
  spectral_betti_of_int completeHyperdigraph3 1 5 comp3Basis1 toMatrix_comp3_laplacian_one
    isHermitian_comp3LaplacianMatrix1 comp3IntL1 1 (by decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [comp3IntL1, comp3LaplacianMatrix1])
    ![![1, -1, -1, 1, 1, -1], ![2, 1, -2, -1, -1, 1], ![0, 1, 0, 1, -1, -1],
      ![0, 1, 0, -1, 1, -1], ![2, -1, 2, -1, -1, -1], ![1, 1, 1, 1, 1, 1]]
    (by decide) (by decide) ![9, 6, 6, 4, 4, 1] ![1, 4, 4, 6, 6, 9]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (by decide) (by decide) (by decide) 0 (by decide)
/-- Degree-`2` spectrum `{0, 0, 1, 4, 4, 9}` and Betti number `β_2 = 2` of
`completeHyperdigraph3`. -/
theorem completeHyperdigraph3_spectrum_two :
    (∀ i, isHermitian_comp3LaplacianMatrix2.eigenvalues₀ i =
        ![9, 4, 4, 1, 0, 0] (Fin.cast (Fintype.card_fin 6) i)) ∧
      (∀ k, ascEig (DiLap completeHyperdigraph3 2) (isSymDiLap completeHyperdigraph3 2) k =
        ![0, 0, 1, 4, 4, 9] (Fin.cast (completeHyperdigraph3_finrank_chain 2) k)) ∧
      (hyperdigraphBetti completeHyperdigraph3 ℝ 2 = 2 ∧
        (DiCplx completeHyperdigraph3).bettiNumber 2 = 2) :=
  spectral_betti_of_int completeHyperdigraph3 2 5 comp3Basis2 toMatrix_comp3_laplacian_two
    isHermitian_comp3LaplacianMatrix2 comp3IntL2 1 (by decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [comp3IntL2, comp3LaplacianMatrix2])
    ![![-1, 1, 1, -1, -1, 1], ![0, -1, 1, -1, 1, 0], ![2, -1, -1, -1, -1, 2],
      ![1, 1, 1, 1, 1, 1], ![0, 1, -1, -1, 1, 0], ![-2, -1, -1, 1, 1, 2]]
    (by decide) (by decide) ![9, 4, 4, 1, 0, 0] ![0, 0, 1, 4, 4, 9]
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (by decide) (by decide) (by decide) 2 (by decide)
end CompleteHyperdigraph3


end Papers.arxiv_2304_00345
