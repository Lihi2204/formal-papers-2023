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
public import Papers.arxiv_2304_00345.HyperdigraphPathComplex
public import Papers.arxiv_2304_00345.HyperdigraphProjection
public import TauCeti.Analysis.InnerProductSpace.CourantFischer

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Concrete Hyperdigraph Homology and Laplacian Examples

This module formalizes the Sections 3.1–3.2 hyperdigraph examples from arXiv:2304.00345
under standard Lean axioms (the Sections 3.3 matrix/spectral examples appear in
`HyperdigraphMatrixExamples`):

1. A non-DAG nodup path complex on `Fin 3` whose embedded homology equals its GLMY path homology.
2. The `Fin 2` directed loop `{(0, 1), (1, 0)}` with `H_1 ≃ R`, contrasted with `H_1 = 0` for
   every topological hypergraph on `Fin 2`.
3. Hyperdigraphs `projEx1` on `Fin 3` and `projEx2` on `Fin 4` witnessing that `H_*(π)` is
   neither injective nor surjective in general.
-/

public section
noncomputable section
namespace Papers.arxiv_2304_00345
open Polynomial
open scoped Hypergraph InnerProductSpace Matrix

local notation "AmbDigCplx" => ambientHyperdigraphHilbertComplex
local notation "DigCplx" => hyperdigraphHilbertComplex
local notation "DigInfSub" => hyperdigraphRealInfSubmodule
local notation "cellOf" => ambientHyperedgeOfFinset
local notation "eSingle" => EuclideanSpace.single
local notation "ascEig" => AlgebraicTopology.ascEigenvalue
local notation "leftBMat" => AlgebraicTopology.leftBoundaryMatrix
local notation "digLap" => hyperdigraphLaplacian
local notation "isSymDigLap" => isSymmetric_hyperdigraphLaplacian

/-! ### 1. Shared helpers for finite hyperdigraphs, infimum homology, and spectra -/

section Helpers
private theorem cell_ext {V : Type*} {p : ℕ} {c d : AmbientHyperedge V p}
    (h : c.1.1 = d.1.1) : c = d := AbstractSimplicialComplex.RealizationCell.ext h
@[simp] private theorem cellOf_inj {V : Type*} {p : ℕ} {s t : Finset V}
    {hs : s.card = p + 1} {ht : t.card = p + 1} : cellOf s hs = cellOf t ht ↔ s = t :=
  ⟨fun h ↦ congrArg (fun d : AmbientHyperedge V p ↦ d.1.1) h, fun h ↦ cell_ext h⟩
private theorem cell_ne {V : Type*} {p : ℕ} {s t : Finset V}
    {hs : s.card = p + 1} {ht : t.card = p + 1} (hne : s ≠ t) : cellOf s hs ≠ cellOf t ht :=
  fun h ↦ hne (cellOf_inj.mp h)

/-- Directed `1`-hyperedge `(a, b)` on an ordered vertex type `V` for `a ≠ b`. -/
@[expose] def dirPair {V : Type*} [LinearOrder V] (a b : V) (hab : a ≠ b) : DirectedHyperedge V 1 :=
  (permCellEquivEmbedding V 1).symm ⟨![a, b], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [hab.symm]⟩
/-- Directed `2`-hyperedge `(a, b, c)` for pairwise distinct vertices. -/
@[expose] def dirTriple {V : Type*} [LinearOrder V] (a b c : V) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    DirectedHyperedge V 2 :=
  (permCellEquivEmbedding V 2).symm ⟨![a, b, c], fun i j hij ↦ by
    rcases h with ⟨hab, hac, hbc⟩
    fin_cases i <;> fin_cases j <;> simp_all [hab.symm, hac.symm, hbc.symm]⟩
/-- Coordinate evaluation of `dirPair`. -/
theorem permCell_dirPair {V : Type*} [LinearOrder V] {a b : V} (hab : a ≠ b)
    (i : Fin 2) : permCellEquivEmbedding V 1 (dirPair a b hab) i = ![a, b] i := by
  dsimp only [dirPair]; rw [Equiv.apply_symm_apply]; rfl
/-- Coordinate evaluation of `dirTriple`. -/
theorem permCell_dirTriple {V : Type*} [LinearOrder V] {a b c : V}
    (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) (i : Fin 3) :
    permCellEquivEmbedding V 2 (dirTriple a b c h) i = ![a, b, c] i := by
  dsimp only [dirTriple]; rw [Equiv.apply_symm_apply]; rfl
/-- Sequence list of `vertexCell a` is `[a]`. -/
theorem ofFn_vertexCell {V : Type*} [LinearOrder V] (a : V) :
    List.ofFn (permCellEquivEmbedding V 0 (vertexCell a)) = [a] := by
  rw [List.ofFn_succ, List.ofFn_zero, permCellEquivEmbedding_vertexCell]
/-- Sequence list of `dirPair a b` is `[a, b]`. -/
theorem ofFn_dirPair {V : Type*} [LinearOrder V] (a b : V) (hab : a ≠ b) :
    List.ofFn (permCellEquivEmbedding V 1 (dirPair a b hab)) = [a, b] := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [permCell_dirPair, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
/-- Sequence list of `dirTriple a b c` is `[a, b, c]`. -/
theorem ofFn_dirTriple {V : Type*} [LinearOrder V] (a b c : V)
    (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    List.ofFn (permCellEquivEmbedding V 2 (dirTriple a b c h)) = [a, b, c] := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [permCell_dirTriple, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
private theorem dirEdge_ext_ofFn {V : Type*} [LinearOrder V] {p : ℕ}
    {e₁ e₂ : DirectedHyperedge V p} (h : List.ofFn (permCellEquivEmbedding V p e₁) =
      List.ofFn (permCellEquivEmbedding V p e₂)) : e₁ = e₂ :=
  (permCellEquivEmbedding V p).injective <| DFunLike.coe_injective <| List.ofFn_injective h
/-- Recovering `dirPair` from its vertex sequence list. -/
theorem dirPair_eq_of_ofFn {V : Type*} [LinearOrder V] {e : DirectedHyperedge V 1}
    {a b : V} (hab : a ≠ b) (h : List.ofFn (permCellEquivEmbedding V 1 e) = [a, b]) :
    e = dirPair a b hab := dirEdge_ext_ofFn (h.trans (ofFn_dirPair a b hab).symm)
/-- Recovering `dirTriple` from its vertex sequence list. -/
theorem dirTriple_eq_of_ofFn {V : Type*} [LinearOrder V] {e : DirectedHyperedge V 2}
    {a b c : V} (habc : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (h : List.ofFn (permCellEquivEmbedding V 2 e) = [a, b, c]) :
    e = dirTriple a b c habc := dirEdge_ext_ofFn (h.trans (ofFn_dirTriple a b c habc).symm)
/-- Two directed `1`-hyperedges `dirPair a b _` and `dirPair c d _` are equal iff `a = c ∧ b = d`.
-/
@[simp] theorem dirPair_inj {V : Type*} [LinearOrder V] {a b c d : V} {hab : a ≠ b}
    {hcd : c ≠ d} : dirPair a b hab = dirPair c d hcd ↔ a = c ∧ b = d :=
  ⟨fun h ↦ by
    have hl := (ofFn_dirPair a b hab).symm.trans ((congrArg
      (fun e ↦ List.ofFn (permCellEquivEmbedding V 1 e)) h).trans (ofFn_dirPair c d hcd))
    simpa using hl, fun ⟨hac, hbd⟩ ↦ by subst hac; subst hbd; rfl⟩
/-- Two directed `2`-hyperedges `dirTriple` are equal iff all three vertices match in order. -/
@[simp] theorem dirTriple_inj {V : Type*} [LinearOrder V] {a₁ b₁ c₁ a₂ b₂ c₂ : V}
    {h₁ : a₁ ≠ b₁ ∧ a₁ ≠ c₁ ∧ b₁ ≠ c₁} {h₂ : a₂ ≠ b₂ ∧ a₂ ≠ c₂ ∧ b₂ ≠ c₂} :
    dirTriple a₁ b₁ c₁ h₁ = dirTriple a₂ b₂ c₂ h₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ by
    have hl := (ofFn_dirTriple a₁ b₁ c₁ h₁).symm.trans ((congrArg
      (fun e ↦ List.ofFn (permCellEquivEmbedding V 2 e)) h).trans (ofFn_dirTriple a₂ b₂ c₂ h₂))
    simpa using hl, fun ⟨ha, hb, hc⟩ ↦ by subst ha; subst hb; subst hc; rfl⟩
/-- Canonical decomposition of a directed `1`-hyperedge into `dirPair`. -/
theorem eq_dirPair {V : Type*} [LinearOrder V] (e : DirectedHyperedge V 1) :
    e = dirPair (permCellEquivEmbedding V 1 e 0) (permCellEquivEmbedding V 1 e 1)
      (fun h ↦ absurd ((permCellEquivEmbedding V 1 e).injective h) (by decide)) := by
  apply (permCellEquivEmbedding V 1).injective; ext i; rw [permCell_dirPair]; fin_cases i <;> rfl
/-- Existential decomposition of a directed `1`-hyperedge into `dirPair`. -/
theorem eq_dirPair_ex {V : Type*} [LinearOrder V] (e : DirectedHyperedge V 1) :
    ∃ a b hab, e = dirPair a b hab := ⟨_, _, _, eq_dirPair e⟩
/-- Existential decomposition of a directed `2`-hyperedge into `dirTriple`. -/
theorem eq_dirTriple_ex {V : Type*} [LinearOrder V] (e : DirectedHyperedge V 2) :
    ∃ a b c h, e = dirTriple a b c h := by
  let g := permCellEquivEmbedding V 2 e
  refine ⟨g 0, g 1, g 2, ⟨fun h ↦ absurd (g.injective h) (by decide),
    fun h ↦ absurd (g.injective h) (by decide), fun h ↦ absurd (g.injective h) (by decide)⟩, ?_⟩
  apply (permCellEquivEmbedding V 2).injective; ext i; rw [permCell_dirTriple]; fin_cases i <;> rfl
private theorem seqFace_dirPair {V : Type*} [LinearOrder V] (a b : V) (hab : a ≠ b) :
    seqFace 0 0 (dirPair a b hab) = vertexCell b ∧
      seqFace 0 1 (dirPair a b hab) = vertexCell a := by
  constructor <;> apply directedHyperedge_zero_ext <;>
    (rw [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply,
       Fin.succAboveEmb_apply, permCellEquivEmbedding_vertexCell, Fin.succAbove]
     simp only [Fin.castSucc_zero, lt_self_iff_false, zero_lt_one, ↓reduceIte,
       Fin.succ_zero_eq_one]
     change permCellEquivEmbedding V 1 (dirPair a b hab) _ = _
     rw [permCell_dirPair]; rfl)
private theorem seqFace_dirTriple {V : Type*} [LinearOrder V] (a b c : V)
    (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    seqFace 1 0 (dirTriple a b c h) = dirPair b c h.2.2 ∧
      seqFace 1 1 (dirTriple a b c h) = dirPair a c h.2.1 ∧
      seqFace 1 2 (dirTriple a b c h) = dirPair a b h.1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply (permCellEquivEmbedding V 1).injective; ext k
     rw [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply,
       Fin.succAboveEmb_apply, permCell_dirPair, permCell_dirTriple]
     fin_cases k <;> rfl)
private theorem dirEdge_snd_val {V : Type*} [LinearOrder V] {p : ℕ}
    (e : DirectedHyperedge V p) (s : Finset V)
    (hs : ∀ v, v ∈ s ↔ ∃ j : Fin (p + 1), permCellEquivEmbedding V p e j = v) :
    e.2.1.1 = s := by
  classical
  rw [← e.2.image_vertexEmbedding]; ext v; rw [Finset.mem_image, hs v]
  refine ⟨fun ⟨j, _, hj⟩ ↦ ⟨e.1.symm j, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨e.1 j, Finset.mem_univ _, hj⟩⟩
  simpa [permCellEquivEmbedding_apply] using hj

/-- Hyperdigraph specified by a finset of vertex sequences. -/
@[expose] def hyperdigraphOfSeqSet {V : Type*} [LinearOrder V] (seqs : Finset (List V)) :
    Hyperdigraph V where
  edgeSet := {p | List.ofFn (permCellEquivEmbedding V p.1 p.2) ∈ seqs}
/-- Edge-degree membership in `hyperdigraphOfSeqSet`. -/
theorem mem_edgesInDegree_seqSet {V : Type*} [LinearOrder V] (seqs : Finset (List V))
    (p : ℕ) (e : DirectedHyperedge V p) :
    e ∈ (hyperdigraphOfSeqSet seqs).edgesInDegree p ↔
      List.ofFn (permCellEquivEmbedding V p e) ∈ seqs := Iff.rfl
/-- Vanishing of `p`-hyperedges when all sequences have length `≤ k < p + 1`. -/
theorem edgesInDegree_empty_of_len {V : Type*} [LinearOrder V] (seqs : Finset (List V))
    {k p : ℕ} (hlen : ∀ l ∈ seqs, l.length ≤ k) (hp : k < p + 1) :
    (hyperdigraphOfSeqSet seqs).edgesInDegree p = ∅ := by
  ext e; simp only [mem_edgesInDegree_seqSet, Set.mem_empty_iff_false, iff_false]
  intro hm; have := hlen _ hm; rw [List.length_ofFn] at this; omega
/-- Vanishing of `Inf_p(H; R)` when `H.edgesInDegree p = ∅`. -/
theorem hyperdigraphInfSubmodule_eq_bot_of_empty {V : Type*} [LinearOrder V]
    (H : Hyperdigraph V) (R : Type*) [Ring R] {p : ℕ} (hemp : H.edgesInDegree p = ∅) :
    hyperdigraphInfSubmodule H R p = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
  have hxF := hyperdigraphInfSubmodule_le H R p hx
  rw [mem_hyperdigraphChainSubmodule_iff, hemp] at hxF
  ext e; by_contra hne; exact hxF e (Finsupp.mem_support_iff.mpr hne)
private theorem seqBoundary_zero_dirPair {V : Type*} [LinearOrder V] (R : Type*) [Ring R]
    (a b : V) (hab : a ≠ b) (r : R) :
    seqBoundary V R 0 (Finsupp.single (dirPair a b hab) r) =
      Finsupp.single (vertexCell b) r - Finsupp.single (vertexCell a) r := by
  simp only [seqBoundary_zero_single, permCell_dirPair, Matrix.cons_val_zero, Matrix.cons_val_one]
private theorem seqBoundary_one_dirTriple {V : Type*} [LinearOrder V] (R : Type*) [Ring R]
    (a b c : V) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) (r : R) :
    seqBoundary V R 1 (Finsupp.single (dirTriple a b c h) r) =
      Finsupp.single (dirPair b c h.2.2) r - Finsupp.single (dirPair a c h.2.1) r +
        Finsupp.single (dirPair a b h.1) r := by
  rw [seqBoundary_single, Fin.sum_univ_three, (seqFace_dirTriple a b c h).1,
    (seqFace_dirTriple a b c h).2.1, (seqFace_dirTriple a b c h).2.2]
  simp [sub_eq_add_neg]

private theorem finsupp_eq_sum_of_outside_zero {α R : Type*} [Ring R] (x : α →₀ R) {m : ℕ}
    (cells : Fin m → α) (hinj : ∀ i j, cells i = cells j → i = j)
    (hx : ∀ a ∉ Set.range cells, x a = 0) :
    x = ∑ i : Fin m, Finsupp.single (cells i) (x (cells i)) := by
  classical
  ext a; change x a = (Finsupp.lapply (R := R) a) (∑ i, Finsupp.single (cells i) (x (cells i)))
  rw [map_sum]; simp only [Finsupp.lapply_apply]
  by_cases ha : a ∈ Set.range cells
  · obtain ⟨i, rfl⟩ := ha; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; exact Finsupp.single_eq_of_ne fun h ↦ hji (hinj j i h.symm)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [hx a ha]; symm
    exact Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne fun h ↦ ha ⟨j, h.symm⟩
/-- Triviality of infimum homology when `Inf_p = ⊥`. -/
theorem subsingleton_infHomology_of_bot {R : Type*} [Ring R] {X : ℕ → Type*}
    [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)] (F : ∀ n, Submodule R (X n))
    (d : ∀ n, X (n + 1) →ₗ[R] X n) (hd : ∀ n, (d n).comp (d (n + 1)) = 0) {p : ℕ}
    (hbot : AlgebraicTopology.infSubmodule F d p = ⊥) :
    Subsingleton (AlgebraicTopology.InfHomology F d hd p) := by
  have : Subsingleton (AlgebraicTopology.infSubmodule F d p) :=
    ⟨fun x y ↦ Subtype.ext <| ((Submodule.mem_bot R).mp (hbot ▸ x.2)).trans
      ((Submodule.mem_bot R).mp (hbot ▸ y.2)).symm⟩
  infer_instance
private theorem subsingleton_infHomology_succ_of_exact {R : Type*} [Ring R] {X : ℕ → Type*}
    [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)] (F : ∀ n, Submodule R (X n))
    (d : ∀ n, X (n + 1) →ₗ[R] X n) (hd : ∀ n, (d n).comp (d (n + 1)) = 0) (m : ℕ)
    (hex : ∀ x ∈ AlgebraicTopology.infSubmodule F d (m + 1), d m x = 0 →
      ∃ w ∈ AlgebraicTopology.infSubmodule F d (m + 2), d (m + 1) w = x) :
    Subsingleton (AlgebraicTopology.InfHomology F d hd (m + 1)) := by
  refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_)
  have hdz : d m z.1.1 = 0 :=
    congrArg Subtype.val ((AlgebraicTopology.mem_ker_infOutBoundary_succ F d hd m z.1).mp z.2)
  obtain ⟨w, hw, hdw⟩ := hex z.1.1 z.1.2 hdz; exact ⟨⟨w, hw⟩, Subtype.ext hdw⟩
private def infHomologySuccEquivSelf {R : Type*} [Ring R] {X : ℕ → Type*}
    [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)] (F : ∀ n, Submodule R (X n))
    (d : ∀ n, X (n + 1) →ₗ[R] X n) (hd : ∀ n, (d n).comp (d (n + 1)) = 0) (m : ℕ)
    (hbot : AlgebraicTopology.infSubmodule F d (m + 2) = ⊥)
    (z₀ : X (m + 1)) (hz₀ : z₀ ∈ AlgebraicTopology.infSubmodule F d (m + 1)) (hdz₀ : d m z₀ = 0)
    (φ : X (m + 1) →ₗ[R] R) (hφ₀ : φ z₀ = 1)
    (hspan : ∀ x ∈ AlgebraicTopology.infSubmodule F d (m + 1), d m x = 0 → x = φ x • z₀) :
    AlgebraicTopology.InfHomology F d hd (m + 1) ≃ₗ[R] R := by
  let K := LinearMap.ker (AlgebraicTopology.infOutBoundary F d hd (m + 1))
  let B := (LinearMap.range (AlgebraicTopology.infBoundary F d hd (m + 1))).comap K.subtype
  have hB : B = ⊥ := by
    rw [eq_bot_iff]; rintro z ⟨w, hw⟩; rw [Submodule.mem_bot]
    have hw' : w = 0 := Subtype.ext ((Submodule.mem_bot R).mp (hbot ▸ w.2))
    exact K.injective_subtype (hw.symm.trans (by rw [hw', map_zero]; rfl))
  let zK : K := ⟨⟨z₀, hz₀⟩,
    (AlgebraicTopology.mem_ker_infOutBoundary_succ F d hd m _).mpr (Subtype.ext hdz₀)⟩
  let toR : K →ₗ[R] R :=
    φ.comp ((AlgebraicTopology.infSubmodule F d (m + 1)).subtype.comp K.subtype)
  exact LinearEquiv.ofLinearMap (Submodule.liftQ B toR (by rw [hB]; exact bot_le))
    ((Submodule.mkQ B).comp (LinearMap.toSpanSingleton R K zK))
    (LinearMap.ext fun r ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
        Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, toR, zK]
      change φ (r • z₀) = r; rw [map_smul, hφ₀, smul_eq_mul, mul_one])
    (by
      apply Submodule.linearMap_qext; ext z
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
        Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]
      refine congrArg (Submodule.Quotient.mk (p := B)) (Subtype.ext <| Subtype.ext ?_)
      have hdz : d m z.1.1 = 0 :=
        congrArg Subtype.val ((AlgebraicTopology.mem_ker_infOutBoundary_succ F d hd m z.1).mp z.2)
      exact (hspan z.1.1 z.1.2 hdz).symm)

private theorem cell_vertexEmbedding_eq {V : Type*} [LinearOrder V] {n : ℕ}
    (c : AmbientHyperedge V n) (g : Fin (n + 1) → V) (hg : StrictMono g)
    (himg : Finset.univ.image g = c.1.1) : ∀ i, c.vertexEmbedding i = g i := by
  have hc := congrArg (fun s : Finset V ↦ (s : Set V)) c.image_vertexEmbedding
  have hg' := congrArg (fun s : Finset V ↦ (s : Set V)) himg
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hc hg'
  exact congrFun
    ((c.strictMono_vertexEmbedding.range_inj_of_wellFoundedLT hg).mp (hc.trans hg'.symm))
private theorem face_eq_of_erase {V : Type*} [LinearOrder V] {n : ℕ}
    (c : AmbientHyperedge V (n + 1)) (j : Fin (n + 2)) {s : Finset V} (hs : s.card = n + 1)
    (h : c.1.1.erase (c.vertexEmbedding j) = s) : c.face j = cellOf s hs :=
  cell_ext (c.face_val j ▸ h)
private theorem fin_cell_bd1 {n : ℕ} {R : Type*} [Ring R] (a b : Fin n) (hab : a < b) (r : R) :
    TauCeti.OrderedSimplicialChain.boundary R 0
      (Finsupp.single (cellOf {a, b} (Finset.card_pair hab.ne)) r) =
      Finsupp.single (cellOf {b} (Finset.card_singleton b)) r -
        Finsupp.single (cellOf {a} (Finset.card_singleton a)) r := by
  let c : AmbientHyperedge (Fin n) 1 := cellOf {a, b} (Finset.card_pair hab.ne)
  have hv := cell_vertexEmbedding_eq c ![a, b]
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hab)
    (by ext x; simp [c, Fin.exists_fin_two, eq_comm])
  have hf0 := face_eq_of_erase c 0 (Finset.card_singleton b)
    (by rw [hv 0]; simp [c, Finset.erase_insert (mt Finset.mem_singleton.mp hab.ne)])
  have hf1 := face_eq_of_erase c 1 (Finset.card_singleton a) (by
    rw [hv 1]; simp [c, Finset.pair_comm,
      Finset.erase_insert (mt Finset.mem_singleton.mp hab.ne.symm)])
  rw [show cellOf {a, b} _ = c from rfl, TauCeti.OrderedSimplicialChain.boundary_single,
    Fin.sum_univ_two, hf0, hf1]; simp [sub_eq_add_neg]
private theorem fin_cell_bd2 {n : ℕ} {R : Type*} [Ring R] (a b d : Fin n) (hab : a < b)
    (hbd : b < d) (hc : ({a, b, d} : Finset (Fin n)).card = 3) (r : R) :
    TauCeti.OrderedSimplicialChain.boundary R 1 (Finsupp.single (cellOf {a, b, d} hc) r) =
      Finsupp.single (cellOf {b, d} (Finset.card_pair hbd.ne)) r -
        Finsupp.single (cellOf {a, d} (Finset.card_pair (hab.trans hbd).ne)) r +
        Finsupp.single (cellOf {a, b} (Finset.card_pair hab.ne)) r := by
  let c := cellOf {a, b, d} hc; have had := hab.trans hbd
  have hv := cell_vertexEmbedding_eq c ![a, b, d]
    (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> assumption)
    (by ext x; simp [c, Fin.exists_fin_succ, eq_comm])
  have hf0 := face_eq_of_erase c 0 (Finset.card_pair hbd.ne) (by
    rw [hv 0]; ext x; by_cases hx : x = a <;> simp [c, hx, hab.ne, had.ne])
  have hf1 := face_eq_of_erase c 1 (Finset.card_pair had.ne) (by
    rw [hv 1]; ext x; by_cases hx : x = b <;> simp [c, hx, hab.ne.symm, hbd.ne])
  have hf2 := face_eq_of_erase c 2 (Finset.card_pair hab.ne) (by
    rw [hv 2]; ext x; by_cases hx : x = d <;> simp [c, hx, had.ne.symm, hbd.ne.symm])
  rw [show cellOf {a, b, d} hc = c from rfl, TauCeti.OrderedSimplicialChain.boundary_single,
    Fin.sum_univ_three, hf0, hf1, hf2]; simp [sub_eq_add_neg]

/-! #### Hilbert-complex and spectral helpers for hyperdigraph Laplacians -/

private theorem mem_digChain_euclid_iff {V : Type*} [Fintype V] [LinearOrder V]
    (seqs : Finset (List V)) (p : ℕ) (x : (AmbDigCplx V).chain p) :
    (AlgebraicTopology.finsuppEquivEuclideanSpace (DirectedHyperedge V p)).symm x ∈
        hyperdigraphChainSubmodule (hyperdigraphOfSeqSet seqs) ℝ p ↔
      ∀ e : DirectedHyperedge V p,
        List.ofFn (permCellEquivEmbedding V p e) ∉ seqs → x e = 0 := by
  rw [mem_hyperdigraphChainSubmodule_iff]; simp only [Finsupp.mem_support_iff, ne_eq,
    AlgebraicTopology.finsuppEquivEuclideanSpace_symm_apply, mem_edgesInDegree_seqSet]
  exact ⟨fun h e he ↦ by_contra fun hxe ↦ he (h e hxe),
    fun h e hxe ↦ by_contra fun he ↦ hxe (h e he)⟩
/-- Membership in `Ω_0(hyperdigraphOfSeqSet seqs; ℝ)`. -/
theorem mem_digInfSub_zero_iff {V : Type*} [Fintype V] [LinearOrder V]
    (seqs : Finset (List V)) (x : (AmbDigCplx V).chain 0) :
    x ∈ DigInfSub (hyperdigraphOfSeqSet seqs) 0 ↔
      ∀ e, List.ofFn (permCellEquivEmbedding V 0 e) ∉ seqs → x e = 0 := by
  rw [mem_hyperdigraphRealInfSubmodule_iff, mem_hyperdigraphInfSubmodule_zero,
    mem_digChain_euclid_iff]
/-- Membership in `Ω_{p+1}(hyperdigraphOfSeqSet seqs; ℝ)`. -/
theorem mem_digInfSub_succ_iff {V : Type*} [Fintype V] [LinearOrder V]
    (seqs : Finset (List V)) (p : ℕ) (x : (AmbDigCplx V).chain (p + 1)) :
    x ∈ DigInfSub (hyperdigraphOfSeqSet seqs) (p + 1) ↔
      (∀ e, List.ofFn (permCellEquivEmbedding V (p + 1) e) ∉ seqs → x e = 0) ∧
        (∀ d, List.ofFn (permCellEquivEmbedding V p d) ∉ seqs →
          ((AmbDigCplx V).d p x) d = 0) := by
  rw [mem_hyperdigraphRealInfSubmodule_iff, mem_hyperdigraphInfSubmodule_succ,
    mem_digChain_euclid_iff, ← ambientHyperdigraphHilbertComplex_d_symm, mem_digChain_euclid_iff]
/-- Empty orthonormal basis for a trivial hyperdigraph chain space. -/
@[expose] def emptyDigBasis {V : Type*} [Fintype V] [LinearOrder V] (H : Hyperdigraph V) (p : ℕ)
    (hbot : DigInfSub H p = ⊥) : OrthonormalBasis (Fin 0) ℝ ((DigCplx H).chain p) :=
  OrthonormalBasis.mk (v := Fin.elim0) (orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i)
    (fun x _ ↦ by
      rw [show x = 0 from Subtype.ext <| (Submodule.mem_bot ℝ).mp (hbot ▸ x.2)]
      exact (Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → _))).zero_mem)
private theorem eSingle_eq_finsupp {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    eSingle a (1 : ℝ) = AlgebraicTopology.finsuppEquivEuclideanSpace α (Finsupp.single a 1) := by
  ext b; rw [AlgebraicTopology.finsuppEquivEuclideanSpace_apply, PiLp.single_apply,
    Finsupp.single_apply]; by_cases h : b = a <;> simp [h, Ne.symm]
/-- Inner product of unit vectors in `EuclideanSpace`. -/
@[simp] theorem inner_euclidSingle {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    ⟪eSingle a (1 : ℝ), eSingle b (1 : ℝ)⟫_ℝ = if a = b then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
    PiLp.single_apply, eq_comm]
private theorem sum_eSingle_eq_of_outside_zero {α : Type*} [DecidableEq α]
    (x : EuclideanSpace ℝ α) {m : ℕ} (cells : Fin m → α) (hinj : ∀ i j, cells i = cells j → i = j)
    (hx : ∀ a ∉ Set.range cells, x a = 0) :
    x = ∑ i : Fin m, x (cells i) • eSingle (cells i) 1 := by
  ext a; change x.ofLp a = (∑ i, x (cells i) • eSingle (cells i) (1 : ℝ)).ofLp a
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases ha : a ∈ Set.range cells
  · obtain ⟨i, rfl⟩ := ha; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [show cells i ≠ cells j from fun h ↦ hji (hinj j i h.symm)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [hx a ha]; symm
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show a ≠ cells j from fun h ↦ ha ⟨j, h.symm⟩]
/-- Canonical unit basis vector inside `Ω_p(H; ℝ)`. -/
@[expose] def stdDigSubmoduleVec {V : Type*} [Fintype V] [LinearOrder V] (H : Hyperdigraph V)
    (p : ℕ) {m : ℕ} (cells : Fin m → DirectedHyperedge V p)
    (hiff : ∀ x : (AmbDigCplx V).chain p, x ∈ DigInfSub H p ↔ ∀ a ∉ Set.range cells, x a = 0)
    (i : Fin m) : (DigCplx H).chain p :=
  ⟨eSingle (cells i) (1 : ℝ), (hiff _).mpr fun a ha ↦ by
    rw [PiLp.single_apply]; simp [show a ≠ cells i from fun heq ↦ ha ⟨i, heq.symm⟩]⟩
/-- Standard orthonormal basis of `Ω_p(H; ℝ)` supported on an indexed cell family. -/
@[expose] def stdDigSubmoduleOrthonormalBasis {V : Type*} [Fintype V] [LinearOrder V]
    (H : Hyperdigraph V) (p : ℕ) {m : ℕ} (cells : Fin m → DirectedHyperedge V p)
    (hinj : ∀ i j, cells i = cells j → i = j)
    (hiff : ∀ x : (AmbDigCplx V).chain p, x ∈ DigInfSub H p ↔ ∀ a ∉ Set.range cells, x a = 0) :
    OrthonormalBasis (Fin m) ℝ ((DigCplx H).chain p) :=
  OrthonormalBasis.mk (v := stdDigSubmoduleVec H p cells hiff)
    (orthonormal_iff_ite.mpr fun i j ↦ by
      change ⟪(stdDigSubmoduleVec H p cells hiff i).1,
        (stdDigSubmoduleVec H p cells hiff j).1⟫_ℝ = if i = j then 1 else 0
      dsimp only [stdDigSubmoduleVec]; rw [inner_euclidSingle]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show cells i ≠ cells j from fun h ↦ hij (hinj i j h)])
    (fun x _ ↦ by
      have hx : x = ∑ i : Fin m, x.1 (cells i) • stdDigSubmoduleVec H p cells hiff i :=
        Subtype.ext <| (sum_eSingle_eq_of_outside_zero x.1 cells hinj ((hiff x.1).mp x.2)).trans
          (map_sum (DigInfSub H p).subtype (fun i : Fin m ↦ x.1 (cells i) •
            (stdDigSubmoduleVec H p cells hiff i : DigInfSub H p)) Finset.univ).symm
      rw [hx]; exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
/-- Ambient value of `stdDigSubmoduleOrthonormalBasis`. -/
theorem coe_stdDigSubmoduleOrthonormalBasis {V : Type*} [Fintype V] [LinearOrder V]
    {H : Hyperdigraph V} {p m : ℕ} {cells : Fin m → DirectedHyperedge V p}
    {hinj : ∀ i j, cells i = cells j → i = j}
    {hiff : ∀ x : (AmbDigCplx V).chain p, x ∈ DigInfSub H p ↔ ∀ a ∉ Set.range cells, x a = 0}
    (i : Fin m) : ((stdDigSubmoduleOrthonormalBasis H p cells hinj hiff i).1 :
      (AmbDigCplx V).chain p) = eSingle (cells i) (1 : ℝ) := by
  have h : stdDigSubmoduleOrthonormalBasis H p cells hinj hiff i =
      stdDigSubmoduleVec H p cells hiff i :=
    congrFun (OrthonormalBasis.coe_mk (v := stdDigSubmoduleVec H p cells hiff) _ _) i
  rw [h]; rfl
/-- Explicit `Fin 2` orthonormal basis from two orthonormal vectors spanning the space. -/
@[expose] def onb2OfOrthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 2 → E) (h00 : ⟪v 0, v 0⟫_ℝ = 1) (h11 : ⟪v 1, v 1⟫_ℝ = 1) (h01 : ⟪v 0, v 1⟫_ℝ = 0)
    (hspan : ∀ x : E, ∃ a b : ℝ, x = a • v 0 + b • v 1) : OrthonormalBasis (Fin 2) ℝ E :=
  OrthonormalBasis.mk (v := v)
    (orthonormal_iff_ite.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; exact h00
      · rw [ite_eq_right_iff.mpr (by decide)]; exact h01
      · rw [ite_eq_right_iff.mpr (by decide), real_inner_comm]; exact h01
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; exact h11)
    (fun x _ ↦ by
      obtain ⟨a, b, rfl⟩ := hspan x
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
/-- Evaluation of `onb2OfOrthogonal` at index `i`. -/
@[simp] theorem onb2OfOrthogonal_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 2 → E) (h00 : ⟪v 0, v 0⟫_ℝ = 1) (h11 : ⟪v 1, v 1⟫_ℝ = 1) (h01 : ⟪v 0, v 1⟫_ℝ = 0)
    (hspan : ∀ x : E, ∃ a b : ℝ, x = a • v 0 + b • v 1) (i : Fin 2) :
    onb2OfOrthogonal v h00 h11 h01 hspan i = v i := by
  dsimp only [onb2OfOrthogonal]; simp
/-- Ambient `d_0` on a directed `1`-hyperedge `dirPair a b`. -/
theorem ambientDig_d_zero_dirPair {V : Type*} [Fintype V] [LinearOrder V]
    {a b : V} (hab : a ≠ b) :
    (AmbDigCplx V).d 0 (eSingle (dirPair a b hab) 1) =
      eSingle (vertexCell b) 1 - eSingle (vertexCell a) 1 := by
  rw [eSingle_eq_finsupp, ambientHyperdigraphHilbertComplex_d_finsupp,
    seqBoundary_zero_dirPair, map_sub, ← eSingle_eq_finsupp, ← eSingle_eq_finsupp]
private theorem ambientDig_d_one_dirTriple {V : Type*} [Fintype V] [LinearOrder V]
    {a b c : V} (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    (AmbDigCplx V).d 1 (eSingle (dirTriple a b c h) 1) =
      eSingle (dirPair b c h.2.2) 1 - eSingle (dirPair a c h.2.1) 1 +
        eSingle (dirPair a b h.1) 1 := by
  rw [eSingle_eq_finsupp, ambientHyperdigraphHilbertComplex_d_finsupp,
    seqBoundary_one_dirTriple, map_add, map_sub,
    ← eSingle_eq_finsupp, ← eSingle_eq_finsupp, ← eSingle_eq_finsupp]
/-- Coordinate of ambient `d_0 (dirPair a b)` at `vertexCell v`. -/
theorem ambientDig_d_zero_apply {V : Type*} [Fintype V] [LinearOrder V]
    {a b v : V} (hab : a ≠ b) :
    ((AmbDigCplx V).d 0 (eSingle (dirPair a b hab) 1)) (vertexCell v) =
      (if b = v then 1 else 0) - (if a = v then 1 else 0) := by
  rw [ambientDig_d_zero_dirPair]
  simp [PiLp.sub_apply, PiLp.single_apply, vertexCell_injective.eq_iff, eq_comm]
/-- Coordinate of ambient `d_1 (dirTriple a b c)` at `dirPair u v`. -/
theorem ambientDig_d_one_apply {V : Type*} [Fintype V] [LinearOrder V]
    {a b c u v : V} (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) (huv : u ≠ v) :
    ((AmbDigCplx V).d 1 (eSingle (dirTriple a b c h) 1)) (dirPair u v huv) =
      (if b = u ∧ c = v then 1 else 0) - (if a = u ∧ c = v then 1 else 0) +
        (if a = u ∧ b = v then 1 else 0) := by
  rw [ambientDig_d_one_dirTriple]
  simp [PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply, eq_comm]
private theorem ambientDig_d_apply_coord {V : Type*} [Fintype V] [LinearOrder V] (n : ℕ)
    (x : (AmbDigCplx V).chain (n + 1)) (d : DirectedHyperedge V n) : ((AmbDigCplx V).d n x) d =
      ∑ e : DirectedHyperedge V (n + 1), x e * ((AmbDigCplx V).d n (eSingle e 1)) d := by
  have hx : x = ∑ e : DirectedHyperedge V (n + 1), x e • eSingle e (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (DirectedHyperedge V (n + 1)) ℝ).sum_repr x).symm
  have hdx : (AmbDigCplx V).d n x = ∑ e, x e • (AmbDigCplx V).d n (eSingle e (1 : ℝ)) := by
    conv_lhs => rw [hx]
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
  rw [hdx]; change (∑ e, x e • ((AmbDigCplx V).d n (eSingle e (1 : ℝ)))).ofLp d = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.smul_apply, smul_eq_mul]
private theorem ambientDig_d_single_apply_eq_zero_of_not_face {V : Type*} [Fintype V]
    [LinearOrder V] {n : ℕ} (e : DirectedHyperedge V (n + 1)) (d : DirectedHyperedge V n)
    (h : ∀ j : Fin (n + 2), seqFace n j e ≠ d) :
    ((AmbDigCplx V).d n (eSingle e (1 : ℝ))) d = 0 := by
  rw [eSingle_eq_finsupp, ambientHyperdigraphHilbertComplex_d_finsupp, seqBoundary_single, map_sum]
  change (∑ j : Fin (n + 2), AlgebraicTopology.finsuppEquivEuclideanSpace (DirectedHyperedge V n)
    ((-1 : ℝ) ^ (j : ℕ) • Finsupp.single (seqFace n j e) (1 : ℝ))).ofLp d = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ by
    rw [AlgebraicTopology.finsuppEquivEuclideanSpace_apply, Finsupp.smul_single,
      Finsupp.single_eq_of_ne (h j).symm]
/-- Vanishing criterion for a hyperedge with a unique coboundary outside the hyperdigraph. -/
theorem dirCoord_eq_zero_of_unique_coboundary {V : Type*} [Fintype V] [LinearOrder V]
    {seqs : Finset (List V)} {p : ℕ} {x : (AmbDigCplx V).chain (p + 1)}
    (hx : x ∈ DigInfSub (hyperdigraphOfSeqSet seqs) (p + 1))
    (e₀ : DirectedHyperedge V (p + 1)) (d₀ : DirectedHyperedge V p)
    (hd₀ : List.ofFn (permCellEquivEmbedding V p d₀) ∉ seqs)
    (huniq : ∀ e : DirectedHyperedge V (p + 1),
      List.ofFn (permCellEquivEmbedding V (p + 1) e) ∈ seqs →
      (∃ j : Fin (p + 2), seqFace p j e = d₀) → e = e₀)
    (hnz : ((AmbDigCplx V).d p (eSingle e₀ (1 : ℝ))) d₀ ≠ 0) : x e₀ = 0 := by
  obtain ⟨hx_sup, hdx⟩ := (mem_digInfSub_succ_iff seqs p x).mp hx
  have hzero := hdx d₀ hd₀
  rw [ambientDig_d_apply_coord p x d₀, Finset.sum_eq_single e₀] at hzero
  · exact (mul_eq_zero.mp hzero).resolve_right hnz
  · intro e _ hee₀; by_cases heS : List.ofFn (permCellEquivEmbedding V (p + 1) e) ∈ seqs
    · rw [ambientDig_d_single_apply_eq_zero_of_not_face e d₀
        fun j hj ↦ hee₀ (huniq e heS ⟨j, hj⟩), mul_zero]
    · rw [hx_sup e heS, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ e₀) hmem
/-- Membership criterion when all faces of supported `(p+1)`-cells lie in the hyperdigraph. -/
theorem mem_digInfSub_of_faces {V : Type*} [Fintype V] [LinearOrder V]
    {seqs : Finset (List V)} {p m : ℕ} (cells : Fin m → DirectedHyperedge V (p + 1))
    (hinj : ∀ i j, cells i = cells j → i = j)
    (hE : ∀ i, List.ofFn (permCellEquivEmbedding V (p + 1) (cells i)) ∈ seqs)
    (hfaces : ∀ (i : Fin m) (j : Fin (p + 2)),
      List.ofFn (permCellEquivEmbedding V p (seqFace p j (cells i))) ∈ seqs)
    {x : (AmbDigCplx V).chain (p + 1)} (hx : ∀ e ∉ Set.range cells, x e = 0) :
    x ∈ DigInfSub (hyperdigraphOfSeqSet seqs) (p + 1) := by
  rw [mem_digInfSub_succ_iff]; refine ⟨fun e he ↦ hx e fun ⟨i, hi⟩ ↦ he (hi ▸ hE i), fun d hd ↦ ?_⟩
  rw [sum_eSingle_eq_of_outside_zero x cells hinj hx, map_sum]
  change (∑ i : Fin m, (AmbDigCplx V).d p (x (cells i) • eSingle (cells i) (1 : ℝ))).ofLp d = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, ambientDig_d_single_apply_eq_zero_of_not_face
      (cells i) d (fun j hjd ↦ hd (hjd ▸ hfaces i j)), mul_zero]

/-- Antitonicity on `Fin (n + 1)` from adjacent inequalities. -/
theorem antitone_finSucc {n : ℕ} {f : Fin (n + 1) → ℝ}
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
theorem finVec_ne_zero {n : ℕ} {v : Fin (n + 1) → ℝ} {k : Fin (n + 1)} (hk : v k ≠ 0) :
    v ≠ 0 := fun h ↦ hk (congrFun h k)
/-- Spectral and Betti certification for `hyperdigraphLaplacian` via orthogonal eigenvectors. -/
theorem digSpectral_betti_of_orthogonal_eigs {V : Type*} [Fintype V] [LinearOrder V]
    (H : Hyperdigraph V) (p n : ℕ) (b : OrthonormalBasis (Fin n) ℝ ((DigCplx H).chain p))
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hMat : (digLap H p).toLinearMap.toMatrix b.toBasis b.toBasis = M)
    (hM : M.IsHermitian) (v : Fin n → Fin n → ℝ) (hv_nz : ∀ i, v i ≠ 0)
    (hv_orth : ∀ i j, i < j → dotProduct (v i) (v j) = 0) {μd μa : Fin n → ℝ} (hμ : Antitone μd)
    (hrev : ∀ i, μa i = μd i.rev) (heig : ∀ i, M *ᵥ v i = μd i • v i)
    (c : ℕ) (hcard : Finset.card (Finset.univ.filter fun i : Fin n ↦ μa i = 0) = c) :
    (∀ i : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ i = μd (Fin.cast (Fintype.card_fin n) i)) ∧
      (∀ k : Fin (Module.finrank ℝ ((DigCplx H).chain p)),
        ascEig (digLap H p) (isSymDigLap H p) k =
          μa (Fin.cast ((Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin n)) k)) ∧
      (hyperdigraphBetti H ℝ p = c ∧ (DigCplx H).bettiNumber p = c) := by
  let T := digLap H p; have hT := isSymDigLap H p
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
    apply b.repr.injective; rw [LinearIsometryEquiv.apply_symm_apply]; apply WithLp.ofLp_injective
    ext i
    have hEntry : ∀ j, b.repr (T (b j)) i = M i j := fun j ↦ by
      rw [← hMat, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis]; rfl
    change (b.repr (T (b.repr.symm y))).ofLp i = (M *ᵥ y.ofLp) i
    rw [← b.sum_repr_symm y, map_sum, map_sum]; simp_rw [map_smul]
    change (∑ j : Fin n, y.ofLp j • b.repr (T (b j))).ofLp i = ∑ j : Fin n, M i j * y.ofLp j
    rw [WithLp.ofLp_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
      change y.ofLp j * (b.repr (T (b j))).ofLp i = M i j * y.ofLp j; rw [hEntry j, mul_comm]
  have hdim : Module.finrank ℝ ((DigCplx H).chain p) = n :=
    (Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin n)
  have heigT := hT.eigenvalues_eq_of_eigenbasis hdim w hμ fun i ↦ by
    change T (b.repr.symm (w₀ i)) = μd i • b.repr.symm (w₀ i); rw [hInter, hw₀_eig, map_smul]
  have hasc : ∀ k : Fin (Module.finrank ℝ ((DigCplx H).chain p)),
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
    ← zeroEigenvalueCount_hyperdigraphLaplacian_eq_betti, hzero]
  exact ⟨rfl, rfl⟩
end Helpers

/-! ### 2. Nodup cycle path complex and two-vertex directed loop (Section 3.1) -/

section PathAndLoopExamples
/-- Elementary paths of the three-vertex non-acyclic nodup path complex on `Fin 3`. -/
@[expose] def acyclicExPaths : Finset (List (Fin 3)) :=
  {[0], [1], [2], [0, 1], [1, 2], [2, 0], [0, 1, 2]}
/-- Path complex on `Fin 3` with paths `{[0], [1], [2], [0,1], [1,2], [2,0], [0,1,2]}`. -/
def acyclicExPathComplex : PathComplex (Fin 3) where
  paths := (acyclicExPaths : Set (List (Fin 3)))
  nonempty' := by decide
  tail_mem' := by decide
  dropLast_mem' := by decide
/-- Path membership characterization for `acyclicExPathComplex`. -/
@[simp] theorem mem_acyclicExPathComplex_paths (l : List (Fin 3)) :
    l ∈ acyclicExPathComplex.paths ↔ l ∈ acyclicExPaths := Iff.rfl
/-- Every path in `acyclicExPathComplex` has pairwise distinct vertices. -/
theorem nodup_acyclicExPathComplex : ∀ l ∈ acyclicExPathComplex.paths, l.Nodup :=
  fun l hl ↦ (by decide : ∀ l ∈ acyclicExPaths, l.Nodup) l hl
/-- `acyclicExPathComplex` is not the walk complex `Digraph.toPathComplex D` of any digraph `D`.
-/
theorem ne_toPathComplex_acyclicExPathComplex (D : _root_.Digraph (Fin 3)) :
    Digraph.toPathComplex D ≠ acyclicExPathComplex := by
  intro heq
  have hmem (l : List (Fin 3)) : (l ≠ [] ∧ l.IsChain D.Adj) ↔ l ∈ acyclicExPaths := by
    change l ∈ (Digraph.toPathComplex D).paths ↔ l ∈ acyclicExPathComplex.paths; rw [heq]
  have h01 : D.Adj 0 1 := ((hmem [0, 1]).mpr (by decide)).2.rel
  have h12 : D.Adj 1 2 := ((hmem [1, 2]).mpr (by decide)).2.rel
  have h20 : D.Adj 2 0 := ((hmem [2, 0]).mpr (by decide)).2.rel
  exact absurd ((hmem [0, 1, 2, 0]).mp ⟨by decide, List.IsChain.cons_cons h01
    (List.IsChain.cons_cons h12 (List.IsChain.cons_cons h20 (List.isChain_singleton 0)))⟩)
    (by decide)
/-- Hyperdigraph on `Fin 3` with directed edges `{(0), (1), (2), (0,1), (1,2), (2,0), (0,1,2)}`.
-/
def acyclicExHyperdigraph : Hyperdigraph (Fin 3) := hyperdigraphOfSeqSet acyclicExPaths
/-- Embedding `acyclicExPathComplex` as a hyperdigraph yields `acyclicExHyperdigraph`. -/
theorem acyclicExPathComplex_toHyperdigraph_eq :
    acyclicExPathComplex.toHyperdigraph nodup_acyclicExPathComplex = acyclicExHyperdigraph := by
  ext ⟨p, e⟩; exact PathComplex.mem_edgeSet_toHyperdigraph _ _ p e
/-- Canonical `R`-linear isomorphism between `H_p^{emb}(acyclicExHyperdigraph)` and
`PathHomology acyclicExPathComplex`. -/
def acyclicExPathHomologyEquiv (R : Type*) [Ring R] (p : ℕ) :
    HyperdigraphEmbeddedHomology acyclicExHyperdigraph R p ≃ₗ[R]
      PathHomology acyclicExPathComplex R p :=
  acyclicExPathComplex_toHyperdigraph_eq ▸
    hyperdigraphPathHomologyEquiv acyclicExPathComplex nodup_acyclicExPathComplex R p

/-- Directed hyperedge sequences `{(0, 1), (1, 0)}` of the two-vertex directed loop. -/
@[expose] def finTwoLoopSeqs : Finset (List (Fin 2)) := {[0, 1], [1, 0]}
/-- Two-vertex directed loop hyperdigraph on `Fin 2` with `E⃗ = {(0, 1), (1, 0)}`. -/
def finTwoLoopHyperdigraph : Hyperdigraph (Fin 2) := hyperdigraphOfSeqSet finTwoLoopSeqs
private theorem fin2_dirEdge1_eq (e : DirectedHyperedge (Fin 2) 1) :
    e = dirPair 0 1 (by decide) ∨ e = dirPair 1 0 (by decide) := by
  rcases eq_dirPair_ex e with ⟨a, b, hab, rfl⟩
  rcases (by decide : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) a b hab with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
private theorem finTwoLoop_inf_zero_eq_bot (R : Type*) [Ring R] :
    hyperdigraphInfSubmodule finTwoLoopHyperdigraph R 0 = ⊥ :=
  hyperdigraphInfSubmodule_eq_bot_of_empty _ R <| by
    ext e; rw [finTwoLoopHyperdigraph, mem_edgesInDegree_seqSet, eq_vertexCell e, ofFn_vertexCell]
    simp [finTwoLoopSeqs]
private theorem finTwoLoop_inf_ge_two_eq_bot (R : Type*) [Ring R] (n : ℕ) :
    hyperdigraphInfSubmodule finTwoLoopHyperdigraph R (n + 2) = ⊥ :=
  hyperdigraphInfSubmodule_eq_bot_of_empty _ R
    (edgesInDegree_empty_of_len (k := 2) finTwoLoopSeqs (by decide) (by omega))
/-- Degree-`1` infimum chains of `finTwoLoopHyperdigraph` are generated by `(0, 1) + (1, 0)`. -/
theorem mem_finTwoLoop_inf_one_iff (R : Type*) [Ring R] (x : SeqChain (Fin 2) R 1) :
    x ∈ hyperdigraphInfSubmodule finTwoLoopHyperdigraph R 1 ↔
      x = x (dirPair 0 1 (by decide)) •
        (Finsupp.single (dirPair 0 1 (by decide)) 1 +
          Finsupp.single (dirPair 1 0 (by decide)) 1) := by
  let e01 := dirPair (0 : Fin 2) 1 (by decide); let e10 := dirPair (1 : Fin 2) 0 (by decide)
  have hx_decomp : x = Finsupp.single e01 (x e01) + Finsupp.single e10 (x e10) := by
    ext e; rcases fin2_dirEdge1_eq e with rfl | rfl <;> simp [e01, e10]
  rw [mem_hyperdigraphInfSubmodule_succ,
    show hyperdigraphChainSubmodule finTwoLoopHyperdigraph R 0 = ⊥ from
      finTwoLoop_inf_zero_eq_bot R, Submodule.mem_bot]
  have hxF1 : x ∈ hyperdigraphChainSubmodule finTwoLoopHyperdigraph R 1 :=
    (mem_hyperdigraphChainSubmodule_iff _ R 1).mpr fun e _ ↦ by
      rcases fin2_dirEdge1_eq e with rfl | rfl <;>
        (rw [finTwoLoopHyperdigraph, mem_edgesInDegree_seqSet, ofFn_dirPair]; decide)
  have hbd : seqBoundary (Fin 2) R 0 x =
      Finsupp.single (vertexCell 1) (x e01 - x e10) +
        Finsupp.single (vertexCell 0) (x e10 - x e01) := by
    conv_lhs => rw [hx_decomp]
    rw [map_add, seqBoundary_zero_dirPair, seqBoundary_zero_dirPair]
    ext d; rw [eq_vertexCell d]
    rcases (by decide : ∀ v : Fin 2, v = 0 ∨ v = 1)
        (permCellEquivEmbedding (Fin 2) 0 d 0) with hv | hv <;>
      (rw [hv]; simp [sub_eq_add_neg]; abel)
  refine ⟨fun ⟨_, h0⟩ ↦ ?_, fun hspan ↦ ⟨hxF1, ?_⟩⟩
  · have heq : x e10 = x e01 := by
      have hc := congrArg (fun y : SeqChain (Fin 2) R 0 ↦ y (vertexCell 1)) (hbd ▸ h0)
      simp only [Finsupp.add_apply, Finsupp.single_apply, vertexCell_injective.eq_iff,
        Fin.reduceEq, ↓reduceIte, add_zero, Finsupp.zero_apply] at hc
      exact (sub_eq_zero.mp hc).symm
    conv_lhs => rw [hx_decomp, heq]
    simp [e01, e10, smul_add, Finsupp.smul_single]
  · have heq : x e10 = x e01 := by
      simpa [e01, e10, Finsupp.smul_single] using
        congrArg (fun y : SeqChain (Fin 2) R 1 ↦ y e10) hspan
    rw [hbd, heq, sub_self, Finsupp.single_zero, Finsupp.single_zero, add_zero]
/-- `H_1(finTwoLoopHyperdigraph; R) ≃ₗ[R] R` for every ring `R`. -/
def finTwoLoopHomologyOneEquiv (R : Type*) [Ring R] :
    HyperdigraphEmbeddedHomology finTwoLoopHyperdigraph R 1 ≃ₗ[R] R := by
  let e01 := dirPair (0 : Fin 2) 1 (by decide)
  let e10 := dirPair (1 : Fin 2) 0 (by decide)
  let z₀ : SeqChain (Fin 2) R 1 := Finsupp.single e01 1 + Finsupp.single e10 1
  have hz₀_e01 : z₀ e01 = 1 := by simp [z₀, e01, e10]
  have hz₀_mem : z₀ ∈ hyperdigraphInfSubmodule finTwoLoopHyperdigraph R 1 :=
    (mem_finTwoLoop_inf_one_iff R z₀).mpr (by rw [hz₀_e01, one_smul])
  have hdz₀ : seqBoundary (Fin 2) R 0 z₀ = 0 := by
    have h := ((mem_hyperdigraphInfSubmodule_succ finTwoLoopHyperdigraph R).mp hz₀_mem).2
    change _ ∈ hyperdigraphInfSubmodule finTwoLoopHyperdigraph R 0 at h
    rwa [finTwoLoop_inf_zero_eq_bot R, Submodule.mem_bot] at h
  exact infHomologySuccEquivSelf (hyperdigraphChainSubmodule finTwoLoopHyperdigraph R)
    (seqBoundary (Fin 2) R) (seqBoundary_comp_seqBoundary (Fin 2) R) 0
    (finTwoLoop_inf_ge_two_eq_bot R 0) z₀ hz₀_mem hdz₀ (Finsupp.lapply e01) hz₀_e01
    (fun x hx _ ↦ (mem_finTwoLoop_inf_one_iff R x).mp hx)
/-- `H_p(finTwoLoopHyperdigraph; R)` is trivial in every degree `p ≠ 1`. -/
theorem subsingleton_finTwoLoopHomology_of_ne_one (R : Type*) [Ring R] {p : ℕ} (hp : p ≠ 1) :
    Subsingleton (HyperdigraphEmbeddedHomology finTwoLoopHyperdigraph R p) := by
  rcases p with _ | _ | n
  exacts [subsingleton_infHomology_of_bot _ _ _ (finTwoLoop_inf_zero_eq_bot R), absurd rfl hp,
    subsingleton_infHomology_of_bot _ _ _ (finTwoLoop_inf_ge_two_eq_bot R n)]
/-- Betti numbers of `finTwoLoopHyperdigraph`: `β_1 = 1` and `β_p = 0` for `p ≠ 1`. -/
theorem finTwoLoop_betti (K : Type*) [DivisionRing K] (p : ℕ) :
    hyperdigraphBetti finTwoLoopHyperdigraph K p = if p = 1 then 1 else 0 := by
  by_cases hp : p = 1
  · subst hp; simp only [ite_true, hyperdigraphBetti_def]
    rw [(finTwoLoopHomologyOneEquiv K).finrank_eq, Module.finrank_self]
  · simp only [hp, ite_false, hyperdigraphBetti_def]
    have := subsingleton_finTwoLoopHomology_of_ne_one K hp
    exact Module.finrank_zero_of_subsingleton
/-- Every topological hypergraph `H` on `Fin 2` has trivial `1`-st embedded homology. -/
theorem subsingleton_hypergraphEmbeddedHomology_finTwo_one (H : _root_.Hypergraph (Fin 2))
    (R : Type*) [Ring R] : Subsingleton (HypergraphEmbeddedHomology H R 1) := by
  refine subsingleton_infHomology_succ_of_exact (hypergraphChainSubmodule H R)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary R n)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n) 0 fun x _ hdx ↦
      ⟨0, Submodule.zero_mem _, ?_⟩
  rw [map_zero]; symm
  let c01 : AmbientHyperedge (Fin 2) 1 := cellOf {0, 1} (by decide)
  have hx_eq : x = Finsupp.single c01 (x c01) := by
    ext c; rw [show c = c01 from
      cell_ext ((by decide : ∀ s : Finset (Fin 2), s.card = 2 → s = {0, 1}) c.1.1 c.2)]; simp
  rw [hx_eq, fin_cell_bd1 0 1 (by decide)] at hdx
  have heval : x c01 = 0 := by
    simpa using congrArg (fun z : TauCeti.OrderedSimplicialChain ⊤ R 0 ↦
      z (cellOf {1} (by decide))) hdx
  rw [hx_eq, heval, Finsupp.single_zero]
/-- For every topological hypergraph `H` on `Fin 2`, `hypergraphBetti H K 1 = 0`. -/
theorem hypergraphBetti_finTwo_one_eq_zero (H : _root_.Hypergraph (Fin 2))
    (K : Type*) [DivisionRing K] : hypergraphBetti H K 1 = 0 := by
  have := subsingleton_hypergraphEmbeddedHomology_finTwo_one H K
  exact Module.finrank_zero_of_subsingleton
end PathAndLoopExamples

/-! ### 3. Non-injectivity and non-surjectivity of `H_*(π)` (Section 3.2) -/

section ProjectionCounterexamples
/-- Directed hyperedge sequences `{(0, 1), (0, 2), (2, 1), (0, 1, 2)}` on `Fin 3`. -/
@[expose] def projEx1Seqs : Finset (List (Fin 3)) := {[0, 1], [0, 2], [2, 1], [0, 1, 2]}
/-- Three-vertex hyperdigraph witnessing non-injectivity of `H_1(π)`. -/
def projEx1 : Hyperdigraph (Fin 3) := hyperdigraphOfSeqSet projEx1Seqs
/-- Directed hyperedge sequences `{(0,1,2), (1,2,3), (2,3,0), (3,0,1)}` on `Fin 4`. -/
@[expose] def projEx2Seqs : Finset (List (Fin 4)) := {[0, 1, 2], [1, 2, 3], [2, 3, 0], [3, 0, 1]}
/-- Four-vertex hyperdigraph witnessing non-surjectivity of `H_2(π)`. -/
def projEx2 : Hyperdigraph (Fin 4) := hyperdigraphOfSeqSet projEx2Seqs

/-- Vanishing of `Inf_2` when `(0,1,2)` is the sole `2`-hyperedge and `(1,2)` is absent. -/
theorem inf_two_eq_bot_of_012 (seqs : Finset (List (Fin 3)))
    (h2 : ∀ l ∈ seqs, l.length = 3 → l = [0, 1, 2]) (h12 : [1, 2] ∉ seqs)
    (R : Type*) [Ring R] : hyperdigraphInfSubmodule (hyperdigraphOfSeqSet seqs) R 2 = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
  rcases (mem_hyperdigraphInfSubmodule_succ (hyperdigraphOfSeqSet seqs) R).mp hx with ⟨hxF, hdx⟩
  let e012 := dirTriple (0 : Fin 3) 1 2 (by decide)
  have hx_eq : x = Finsupp.single e012 (x e012) := by
    simpa using finsupp_eq_sum_of_outside_zero x ![e012] (fun i j _ ↦ Subsingleton.elim i j)
      fun e he ↦ by
        by_contra hne
        have hl := h2 _ ((mem_hyperdigraphChainSubmodule_iff _ R 2).mp hxF e
          (Finsupp.mem_support_iff.mpr hne)) (by simp)
        exact he ⟨0, (dirTriple_eq_of_ofFn (by decide) hl).symm⟩
  rw [hx_eq, seqBoundary_one_dirTriple] at hdx
  have h0 : x e012 = 0 := by
    by_contra hne
    have hm := (mem_hyperdigraphChainSubmodule_iff _ R 1).mp hdx (dirPair 1 2 (by decide))
      (Finsupp.mem_support_iff.mpr (by simpa using hne))
    rw [mem_edgesInDegree_seqSet, ofFn_dirPair] at hm; exact h12 hm
  rw [hx_eq, h0, Finsupp.single_zero]
private theorem projEx1_inf_zero_eq_bot (R : Type*) [Ring R] :
    hyperdigraphInfSubmodule projEx1 R 0 = ⊥ :=
  hyperdigraphInfSubmodule_eq_bot_of_empty _ R <| by
    ext e; rw [projEx1, mem_edgesInDegree_seqSet, eq_vertexCell e, ofFn_vertexCell]
    simp [projEx1Seqs]
private theorem projEx1_inf_two_eq_bot (R : Type*) [Ring R] :
    hyperdigraphInfSubmodule projEx1 R 2 = ⊥ :=
  inf_two_eq_bot_of_012 projEx1Seqs (by decide) (by decide) R
private theorem projEx1_inf_ge_three_eq_bot (R : Type*) [Ring R] (n : ℕ) :
    hyperdigraphInfSubmodule projEx1 R (n + 3) = ⊥ :=
  hyperdigraphInfSubmodule_eq_bot_of_empty _ R
    (edgesInDegree_empty_of_len (k := 3) projEx1Seqs (by decide) (by omega))
/-- `H_1(projEx1; R) ≃ₗ[R] R` for every ring `R`. -/
def projEx1HomologyOneEquiv (R : Type*) [Ring R] :
    HyperdigraphEmbeddedHomology projEx1 R 1 ≃ₗ[R] R := by
  let e01 := dirPair (0 : Fin 3) 1 (by decide)
  let e02 := dirPair (0 : Fin 3) 2 (by decide)
  let e21 := dirPair (2 : Fin 3) 1 (by decide)
  let z₀ : SeqChain (Fin 3) R 1 :=
    -Finsupp.single e01 1 + Finsupp.single e02 1 + Finsupp.single e21 1
  have hm (e : DirectedHyperedge (Fin 3) 1)
      (he : List.ofFn (permCellEquivEmbedding (Fin 3) 1 e) ∈ projEx1Seqs) :
      Finsupp.single e (1 : R) ∈ hyperdigraphChainSubmodule projEx1 R 1 :=
    (mem_hyperdigraphChainSubmodule_iff _ R 1).mpr fun d hd ↦
      (Finset.mem_singleton.mp (Finsupp.support_single_subset hd)).symm ▸ he
  have hz₀_F : z₀ ∈ hyperdigraphChainSubmodule projEx1 R 1 :=
    Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.neg_mem _ (hm e01 (by rw [ofFn_dirPair]; decide)))
      (hm e02 (by rw [ofFn_dirPair]; decide))) (hm e21 (by rw [ofFn_dirPair]; decide))
  have hdz₀ : seqBoundary (Fin 3) R 0 z₀ = 0 := by
    simp only [z₀, map_add, map_neg, e01, e02, e21, seqBoundary_zero_dirPair]; abel
  refine infHomologySuccEquivSelf (hyperdigraphChainSubmodule projEx1 R)
    (seqBoundary (Fin 3) R) (seqBoundary_comp_seqBoundary (Fin 3) R) 0 (projEx1_inf_two_eq_bot R)
    z₀ ((mem_hyperdigraphInfSubmodule_succ projEx1 R).mpr ⟨hz₀_F, by rw [hdz₀]; exact zero_mem _⟩)
    hdz₀ (Finsupp.lapply e21) (by simp [z₀, e01, e02, e21]) fun x hx hdx ↦ ?_
  have hx_supp : x = Finsupp.single e01 (x e01) + Finsupp.single e02 (x e02) +
      Finsupp.single e21 (x e21) := by
    have hs := finsupp_eq_sum_of_outside_zero x ![e01, e02, e21]
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [e01, e02, e21]) fun e he ↦ by
        by_contra hne
        have hm := (mem_hyperdigraphChainSubmodule_iff projEx1 R 1).mp hx.1 e
          (Finsupp.mem_support_iff.mpr hne)
        rcases (by decide : ∀ l ∈ projEx1Seqs, l.length = 2 →
            l = [0, 1] ∨ l = [0, 2] ∨ l = [2, 1]) _ hm (by simp) with hl | hl | hl
        exacts [he ⟨0, (dirPair_eq_of_ofFn (by decide) hl).symm⟩,
          he ⟨1, (dirPair_eq_of_ofFn (by decide) hl).symm⟩,
          he ⟨2, (dirPair_eq_of_ofFn (by decide) hl).symm⟩]
    simpa [Fin.sum_univ_three, add_assoc] using hs
  have hdx' := hdx; rw [hx_supp, map_add, map_add, seqBoundary_zero_dirPair,
    seqBoundary_zero_dirPair, seqBoundary_zero_dirPair] at hdx'
  have ha : x e01 = -x e21 := eq_neg_of_add_eq_zero_left <| by
    simpa [vertexCell_injective.eq_iff] using
      congrArg (fun y : SeqChain (Fin 3) R 0 ↦ y (vertexCell 1)) hdx'
  have hb : x e02 = x e21 := eq_of_sub_eq_zero <| by
    have hv2 : x e02 + -x e21 = 0 := by
      simpa [vertexCell_injective.eq_iff] using
        congrArg (fun y : SeqChain (Fin 3) R 0 ↦ y (vertexCell 2)) hdx'
    rwa [sub_eq_add_neg]
  conv_lhs => rw [hx_supp, ha, hb]
  simp only [z₀, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, mul_neg_one,
    Finsupp.lapply_apply, ← Finsupp.single_neg]
/-- `H_p(projEx1; R)` is trivial for every `p ≠ 1`. -/
theorem subsingleton_projEx1Homology_of_ne_one (R : Type*) [Ring R] {p : ℕ} (hp : p ≠ 1) :
    Subsingleton (HyperdigraphEmbeddedHomology projEx1 R p) := by
  rcases p with _ | _ | _ | n
  exacts [subsingleton_infHomology_of_bot _ _ _ (projEx1_inf_zero_eq_bot R), absurd rfl hp,
    subsingleton_infHomology_of_bot _ _ _ (projEx1_inf_two_eq_bot R),
    subsingleton_infHomology_of_bot _ _ _ (projEx1_inf_ge_three_eq_bot R n)]
/-- Betti numbers of `projEx1`: `β_1 = 1` and `β_p = 0` for `p ≠ 1`. -/
theorem projEx1_betti (K : Type*) [DivisionRing K] (p : ℕ) :
    hyperdigraphBetti projEx1 K p = if p = 1 then 1 else 0 := by
  by_cases hp : p = 1
  · subst hp; simp only [ite_true, hyperdigraphBetti_def]
    rw [(projEx1HomologyOneEquiv K).finrank_eq, Module.finrank_self]
  · simp only [hp, ite_false, hyperdigraphBetti_def]
    have := subsingleton_projEx1Homology_of_ne_one K hp; exact Module.finrank_zero_of_subsingleton
private theorem mem_reduced_of_dirEdge {V : Type*} {H : Hyperdigraph V} {p : ℕ}
    (e : DirectedHyperedge V p) (he : e ∈ H.edgesInDegree p) {s : Finset V} (hs : e.2.1.1 = s) :
    (s : Set V) ∈ E(reducedHypergraph H) :=
  (mem_reducedHypergraph_edgeSet_iff H).mpr ⟨p, e.1, e.2, he,
    congrArg (fun t : Finset V ↦ (t : Set V)) hs⟩
private theorem mem_reducedProjEx1_edgeSet (s : Finset (Fin 3)) (hs : 2 ≤ s.card) :
    (s : Set (Fin 3)) ∈ E(reducedHypergraph projEx1) := by
  have hd (a b : Fin 3) (hab : a ≠ b) (hl : [a, b] ∈ projEx1Seqs) (hset : {a, b} = s) :
      (s : Set (Fin 3)) ∈ E(reducedHypergraph projEx1) :=
    mem_reduced_of_dirEdge (dirPair a b hab)
      (by rw [projEx1, mem_edgesInDegree_seqSet, ofFn_dirPair]; exact hl)
      (dirEdge_snd_val _ _ fun v ↦ by
        rw [← hset, Fin.exists_fin_two]
        change v ∈ ({a, b} : Finset (Fin 3)) ↔
          permCellEquivEmbedding (Fin 3) 1 (dirPair a b hab) 0 = v ∨
          permCellEquivEmbedding (Fin 3) 1 (dirPair a b hab) 1 = v
        simp_rw [permCell_dirPair]; simp [eq_comm])
  rcases (by decide : ∀ t : Finset (Fin 3), 2 ≤ t.card →
      t = {0, 1} ∨ t = {0, 2} ∨ t = {1, 2} ∨ t = {0, 1, 2}) s hs with rfl | rfl | rfl | rfl
  · exact hd 0 1 (by decide) (by decide) rfl
  · exact hd 0 2 (by decide) (by decide) rfl
  · exact hd 2 1 (by decide) (by decide) (Finset.pair_comm 2 1)
  · exact mem_reduced_of_dirEdge (dirTriple (0 : Fin 3) 1 2 (by decide))
      (by rw [projEx1, mem_edgesInDegree_seqSet, ofFn_dirTriple]; decide)
      (dirEdge_snd_val _ _ fun v ↦ by
        rw [Fin.exists_fin_succ, Fin.exists_fin_two]
        change v ∈ ({0, 1, 2} : Finset (Fin 3)) ↔
          permCellEquivEmbedding (Fin 3) 2 (dirTriple 0 1 2 (by decide)) 0 = v ∨
          permCellEquivEmbedding (Fin 3) 2 (dirTriple 0 1 2 (by decide)) 1 = v ∨
          permCellEquivEmbedding (Fin 3) 2 (dirTriple 0 1 2 (by decide)) 2 = v
        simp_rw [permCell_dirTriple]; simp [eq_comm])
/-- Every embedded homology group of `reducedHypergraph projEx1` vanishes (`Subsingleton`). -/
theorem subsingleton_reducedProjEx1_homology (R : Type*) [Ring R] (p : ℕ) :
    Subsingleton (HypergraphEmbeddedHomology (reducedHypergraph projEx1) R p) := by
  let Hbar := reducedHypergraph projEx1
  have hInf2 : hypergraphInfSubmodule Hbar R 2 = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [mem_hypergraphInfSubmodule_succ]
    exact ⟨(mem_hypergraphChainSubmodule_iff _ R 2).mpr fun c _ ↦
        mem_reducedProjEx1_edgeSet c.1.1 (by rw [c.2]; omega),
      (mem_hypergraphChainSubmodule_iff _ R 1).mpr fun c _ ↦
        mem_reducedProjEx1_edgeSet c.1.1 (by rw [c.2])⟩
  rcases p with _ | _ | _ | n
  · refine subsingleton_infHomology_of_bot _ _ _ ?_
    rw [← hypergraphInfSubmodule_def, eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
    rw [mem_hypergraphInfSubmodule_zero, mem_hypergraphChainSubmodule_iff] at hx
    ext c; by_contra hne
    rcases (mem_hypergraphEdgeSet_reducedHypergraph_iff projEx1 0).mp
        (hx c (Finsupp.mem_support_iff.mpr hne)) with ⟨σ, hσ⟩
    have hm : List.ofFn (permCellEquivEmbedding (Fin 3) 0 (σ, c)) ∈ projEx1Seqs := hσ
    rw [eq_vertexCell (σ, c), ofFn_vertexCell] at hm
    exact (by decide : ∀ v : Fin 3, [v] ∉ projEx1Seqs) _ hm
  · refine subsingleton_infHomology_succ_of_exact _ _ _ 0 fun x _ hdx ↦ ?_
    let c01 : AmbientHyperedge (Fin 3) 1 := cellOf {0, 1} (by decide)
    let c02 : AmbientHyperedge (Fin 3) 1 := cellOf {0, 2} (by decide)
    let c12 : AmbientHyperedge (Fin 3) 1 := cellOf {1, 2} (by decide)
    refine ⟨Finsupp.single (cellOf {0, 1, 2} (by decide)) (x c01),
      by rw [← hypergraphInfSubmodule_def, hInf2]; trivial, ?_⟩
    have hx_eq : x = Finsupp.single c01 (x c01) + Finsupp.single c02 (x c02) +
        Finsupp.single c12 (x c12) := by
      have hs := finsupp_eq_sum_of_outside_zero x ![c01, c02, c12]
        (fun i j h ↦ by
          fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (cell_ne (by decide)))
        fun c hc ↦ False.elim <| by
          rcases (by decide : ∀ s : Finset (Fin 3), s.card = 2 →
              s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2}) c.1.1 c.2 with h | h | h
          exacts [hc ⟨0, (cell_ext h).symm⟩, hc ⟨1, (cell_ext h).symm⟩, hc ⟨2, (cell_ext h).symm⟩]
      simpa [Fin.sum_univ_three, add_assoc] using hs
    have hdx' := hdx; rw [hx_eq, map_add, map_add] at hdx'; dsimp only [c01, c02, c12] at hdx'
    rw [fin_cell_bd1 0 1 (by decide), fin_cell_bd1 0 2 (by decide),
      fin_cell_bd1 1 2 (by decide)] at hdx'
    have h12 : x c12 = x c01 := (eq_of_sub_eq_zero <| by
      have hv1 : x c01 + -x c12 = 0 := by
        simpa [c01, c12] using congrArg (fun z : TauCeti.OrderedSimplicialChain ⊤ R 0 ↦
          z (cellOf {1} (by decide))) hdx'
      rwa [sub_eq_add_neg]).symm
    have h02 : x c02 = -x c01 := by
      have hv0 : -x c01 + -x c02 = 0 := by
        simpa [c01, c02] using congrArg (fun z : TauCeti.OrderedSimplicialChain ⊤ R 0 ↦
          z (cellOf {0} (by decide))) hdx'
      rw [← neg_add] at hv0; exact eq_neg_of_add_eq_zero_right (neg_eq_zero.mp hv0)
    rw [fin_cell_bd2 0 1 2 (by decide) (by decide)]; conv_rhs => rw [hx_eq, h12, h02]
    dsimp only [c01, c02, c12]; rw [Finsupp.single_neg, sub_eq_add_neg]; abel
  · refine subsingleton_infHomology_succ_of_exact _ _ _ 1 fun x _ hdx ↦
      ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]; symm
    let c012 : AmbientHyperedge (Fin 3) 2 := cellOf {0, 1, 2} (by decide)
    have hx_eq : x = Finsupp.single c012 (x c012) := by
      ext c; rw [show c = c012 from
        cell_ext ((by decide : ∀ s : Finset (Fin 3), s.card = 3 → s = {0, 1, 2}) c.1.1 c.2)]; simp
    rw [hx_eq, fin_cell_bd2 0 1 2 (by decide) (by decide)] at hdx
    have hev : x c012 = 0 := by
      have h := congrArg (fun z : TauCeti.OrderedSimplicialChain ⊤ R 1 ↦
        z (cellOf {0, 1} (by decide))) hdx
      simpa +decide only [c012, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply,
        Finsupp.zero_apply, cellOf_inj, ite_true, ite_false, sub_self, zero_add] using h
    rw [hx_eq, hev, Finsupp.single_zero]
  · refine subsingleton_infHomology_of_bot _ _ _ ?_
    rw [eq_bot_iff]; intro x _; rw [Submodule.mem_bot]
    ext c; exact absurd c.2 (by have := c.1.1.card_le_univ; simp at this; omega)
/-- Betti numbers of `reducedHypergraph projEx1` vanish in all degrees. -/
theorem reducedProjEx1_betti_eq_zero (K : Type*) [DivisionRing K] (p : ℕ) :
    hypergraphBetti (reducedHypergraph projEx1) K p = 0 := by
  have := subsingleton_reducedProjEx1_homology K p; exact Module.finrank_zero_of_subsingleton
/-- `hyperdigraphProjHomologyMap projEx1 R 1` is not injective over any nontrivial ring `R`. -/
theorem not_injective_hyperdigraphProjHomologyMap_projEx1 (R : Type*) [Ring R] [Nontrivial R] :
    ¬ Function.Injective (hyperdigraphProjHomologyMap projEx1 R 1) := fun hinj ↦ by
  have := subsingleton_reducedProjEx1_homology R 1
  exact zero_ne_one (α := R) <| (projEx1HomologyOneEquiv R).symm.injective <|
    hinj (Subsingleton.elim _ _)
/-- Every embedded hyperdigraph homology group of `projEx2` vanishes (`Subsingleton`). -/
theorem subsingleton_projEx2_homology (R : Type*) [Ring R] (p : ℕ) :
    Subsingleton (HyperdigraphEmbeddedHomology projEx2 R p) := by
  rcases p with _ | _ | _ | n
  · exact subsingleton_infHomology_of_bot _ _ _ <|
      hyperdigraphInfSubmodule_eq_bot_of_empty _ R <| by
        ext e; rw [projEx2, mem_edgesInDegree_seqSet, eq_vertexCell e, ofFn_vertexCell]
        simp [projEx2Seqs]
  · exact subsingleton_infHomology_of_bot _ _ _ <|
      hyperdigraphInfSubmodule_eq_bot_of_empty _ R <| by
        ext e; rw [projEx2, mem_edgesInDegree_seqSet, eq_dirPair e, ofFn_dirPair]
        simp [projEx2Seqs]
  · refine subsingleton_infHomology_of_bot _ _ _ ?_
    rw [← hyperdigraphInfSubmodule_def, eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
    rcases (mem_hyperdigraphInfSubmodule_succ projEx2 R).mp hx with ⟨hxF, hdx⟩
    have hF1 : hyperdigraphChainSubmodule projEx2 R 1 = ⊥ := by
      rw [eq_bot_iff]; intro y hy; rw [Submodule.mem_bot]; ext e; by_contra hne
      have hm := (mem_hyperdigraphChainSubmodule_iff projEx2 R 1).mp hy e
        (Finsupp.mem_support_iff.mpr hne)
      rw [projEx2, mem_edgesInDegree_seqSet, eq_dirPair e, ofFn_dirPair] at hm
      simp [projEx2Seqs] at hm
    rw [hF1, Submodule.mem_bot] at hdx
    let e0 := dirTriple (0 : Fin 4) 1 2 (by decide); let e1 := dirTriple (1 : Fin 4) 2 3 (by decide)
    let e2 := dirTriple (2 : Fin 4) 3 0 (by decide); let e3 := dirTriple (3 : Fin 4) 0 1 (by decide)
    have hx_eq : x = Finsupp.single e0 (x e0) + Finsupp.single e1 (x e1) +
        Finsupp.single e2 (x e2) + Finsupp.single e3 (x e3) := by
      have hs := finsupp_eq_sum_of_outside_zero x ![e0, e1, e2, e3]
        (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [e0, e1, e2, e3]) fun e he ↦ by
          by_contra hne
          have hm := (mem_hyperdigraphChainSubmodule_iff projEx2 R 2).mp hxF e
            (Finsupp.mem_support_iff.mpr hne)
          rcases (by decide : ∀ l ∈ projEx2Seqs, l = [0, 1, 2] ∨ l = [1, 2, 3] ∨
              l = [2, 3, 0] ∨ l = [3, 0, 1]) _ hm with hl | hl | hl | hl
          exacts [he ⟨0, (dirTriple_eq_of_ofFn (by decide) hl).symm⟩,
            he ⟨1, (dirTriple_eq_of_ofFn (by decide) hl).symm⟩,
            he ⟨2, (dirTriple_eq_of_ofFn (by decide) hl).symm⟩,
            he ⟨3, (dirTriple_eq_of_ofFn (by decide) hl).symm⟩]
      simpa [Fin.sum_univ_four, add_assoc] using hs
    rw [hx_eq, map_add, map_add, map_add] at hdx; dsimp only [e0, e1, e2, e3] at hdx
    rw [seqBoundary_one_dirTriple, seqBoundary_one_dirTriple, seqBoundary_one_dirTriple,
      seqBoundary_one_dirTriple] at hdx
    have h0 : x e0 = 0 := neg_eq_zero.mp <| by
      simpa using congrArg (fun y : SeqChain (Fin 4) R 1 ↦ y (dirPair 0 2 (by decide))) hdx
    have h1 : x e1 = 0 := neg_eq_zero.mp <| by
      simpa using congrArg (fun y : SeqChain (Fin 4) R 1 ↦ y (dirPair 1 3 (by decide))) hdx
    have h2 : x e2 = 0 := neg_eq_zero.mp <| by
      simpa using congrArg (fun y : SeqChain (Fin 4) R 1 ↦ y (dirPair 2 0 (by decide))) hdx
    have h3 : x e3 = 0 := neg_eq_zero.mp <| by
      simpa using congrArg (fun y : SeqChain (Fin 4) R 1 ↦ y (dirPair 3 1 (by decide))) hdx
    rw [hx_eq, h0, h1, h2, h3]; simp
  · exact subsingleton_infHomology_of_bot _ _ _ (hyperdigraphInfSubmodule_eq_bot_of_empty _ R
      (edgesInDegree_empty_of_len (k := 3) projEx2Seqs (by decide) (by omega)))
/-- Betti numbers of `projEx2` vanish in all degrees. -/
theorem projEx2_betti_eq_zero (K : Type*) [DivisionRing K] (p : ℕ) :
    hyperdigraphBetti projEx2 K p = 0 := by
  have := subsingleton_projEx2_homology K p; exact Module.finrank_zero_of_subsingleton
private theorem mem_reducedProjEx2_edgeSet_iff_card (s : Finset (Fin 4)) :
    (s : Set (Fin 4)) ∈ E(reducedHypergraph projEx2) ↔ s.card = 3 := by
  refine ⟨?_, fun hs ↦ ?_⟩
  · rw [mem_reducedHypergraph_edgeSet_iff]; rintro ⟨n, σ, c, hmem, hset⟩
    rw [← Finset.coe_injective hset, c.2]
    have hlen := (by decide : ∀ l ∈ projEx2Seqs, l.length = 3) _ hmem
    rwa [List.length_ofFn] at hlen
  · have ht (a b c : Fin 4) (habc : a ≠ b ∧ a ≠ c ∧ b ≠ c) (hl : [a, b, c] ∈ projEx2Seqs)
        (hset : {a, b, c} = s) : (s : Set (Fin 4)) ∈ E(reducedHypergraph projEx2) :=
      mem_reduced_of_dirEdge (dirTriple a b c habc)
        (by rw [projEx2, mem_edgesInDegree_seqSet, ofFn_dirTriple]; exact hl)
        (dirEdge_snd_val _ _ fun v ↦ by
          rw [← hset, Fin.exists_fin_succ, Fin.exists_fin_two]
          change v ∈ ({a, b, c} : Finset (Fin 4)) ↔
            permCellEquivEmbedding (Fin 4) 2 (dirTriple a b c habc) 0 = v ∨
            permCellEquivEmbedding (Fin 4) 2 (dirTriple a b c habc) 1 = v ∨
            permCellEquivEmbedding (Fin 4) 2 (dirTriple a b c habc) 2 = v
          simp_rw [permCell_dirTriple]; simp [eq_comm])
    rcases (by decide : ∀ t : Finset (Fin 4), t.card = 3 →
        t = {0, 1, 2} ∨ t = {1, 2, 3} ∨ t = {0, 2, 3} ∨ t = {0, 1, 3}) s hs with
      rfl | rfl | rfl | rfl
    · exact ht 0 1 2 (by decide) (by decide) rfl
    · exact ht 1 2 3 (by decide) (by decide) rfl
    · exact ht 2 3 0 (by decide) (by decide) (by ext v; simp; tauto)
    · exact ht 3 0 1 (by decide) (by decide) (by ext v; simp; tauto)
private theorem reducedProjEx2_inf_eq_bot_of_ne_two (R : Type*) [Ring R] {p : ℕ} (hp : p ≠ 2) :
    hypergraphInfSubmodule (reducedHypergraph projEx2) R p = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
  have hxC := hypergraphInfSubmodule_le (reducedHypergraph projEx2) R p hx
  rw [mem_hypergraphChainSubmodule_iff] at hxC; ext c; by_contra hne
  have hcard := (mem_reducedProjEx2_edgeSet_iff_card c.1.1).mp
    (hxC c (Finsupp.mem_support_iff.mpr hne))
  have hc := c.2; omega
/-- `H_2(reducedHypergraph projEx2; R) ≃ₗ[R] R` for every ring `R`. -/
def reducedProjEx2HomologyTwoEquiv (R : Type*) [Ring R] :
    HypergraphEmbeddedHomology (reducedHypergraph projEx2) R 2 ≃ₗ[R] R := by
  let Hbar := reducedHypergraph projEx2
  let t123 : AmbientHyperedge (Fin 4) 2 := cellOf {1, 2, 3} (by decide)
  let t023 : AmbientHyperedge (Fin 4) 2 := cellOf {0, 2, 3} (by decide)
  let t013 : AmbientHyperedge (Fin 4) 2 := cellOf {0, 1, 3} (by decide)
  let t012 : AmbientHyperedge (Fin 4) 2 := cellOf {0, 1, 2} (by decide)
  have hC2 : hypergraphChainSubmodule Hbar R 2 = ⊤ := eq_top_iff.mpr fun _ _ ↦
    (mem_hypergraphChainSubmodule_iff _ R 2).mpr fun c _ ↦
      (mem_reducedProjEx2_edgeSet_iff_card c.1.1).mpr c.2
  let z₀ : TauCeti.OrderedSimplicialChain ⊤ R 2 :=
    Finsupp.single t123 1 - Finsupp.single t023 1 + Finsupp.single t013 1 - Finsupp.single t012 1
  have hdz₀ : TauCeti.OrderedSimplicialChain.boundary R 1 z₀ = 0 := by
    simp only [z₀, t123, t023, t013, t012, map_sub, map_add]
    rw [fin_cell_bd2 1 2 3 (by decide) (by decide) (by decide) 1,
      fin_cell_bd2 0 2 3 (by decide) (by decide) (by decide) 1,
      fin_cell_bd2 0 1 3 (by decide) (by decide) (by decide) 1,
      fin_cell_bd2 0 1 2 (by decide) (by decide) (by decide) 1]; abel
  refine infHomologySuccEquivSelf (hypergraphChainSubmodule Hbar R)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary R n)
    (fun n ↦ TauCeti.OrderedSimplicialChain.boundary_boundary R n) 1
    (reducedProjEx2_inf_eq_bot_of_ne_two R (by decide)) z₀
    ((mem_hypergraphInfSubmodule_succ Hbar R).mpr ⟨hC2 ▸ trivial, by rw [hdz₀]; exact zero_mem _⟩)
    hdz₀ (Finsupp.lapply (R := R) t123)
    (by simp +decide only [z₀, t123, t023, t013, t012, Finsupp.lapply_apply, Finsupp.sub_apply,
      Finsupp.add_apply, Finsupp.single_apply, ite_true, ite_false, add_zero, sub_zero])
    fun x _ hdx ↦ ?_
  have hx_eq : x = Finsupp.single t123 (x t123) + Finsupp.single t023 (x t023) +
      Finsupp.single t013 (x t013) + Finsupp.single t012 (x t012) := by
    have hs := finsupp_eq_sum_of_outside_zero x ![t123, t023, t013, t012]
      (fun i j h ↦ by
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (cell_ne (by decide)))
      fun c hc ↦ False.elim <| by
        rcases (by decide : ∀ s : Finset (Fin 4), s.card = 3 → s = {1, 2, 3} ∨
            s = {0, 2, 3} ∨ s = {0, 1, 3} ∨ s = {0, 1, 2}) c.1.1 c.2 with h | h | h | h
        exacts [hc ⟨0, (cell_ext h).symm⟩, hc ⟨1, (cell_ext h).symm⟩,
          hc ⟨2, (cell_ext h).symm⟩, hc ⟨3, (cell_ext h).symm⟩]
    simpa [Fin.sum_univ_four, add_assoc] using hs
  have hdx' := hdx; rw [hx_eq, map_add, map_add, map_add] at hdx'
  dsimp only [t123, t023, t013, t012] at hdx'
  rw [fin_cell_bd2 1 2 3 (by decide) (by decide), fin_cell_bd2 0 2 3 (by decide) (by decide),
    fin_cell_bd2 0 1 3 (by decide) (by decide), fin_cell_bd2 0 1 2 (by decide) (by decide)] at hdx'
  have e023 : x t023 = -x t123 := eq_neg_of_add_eq_zero_right <| by
    simpa +decide only [t123, t023, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply,
      Finsupp.zero_apply, cellOf_inj, ite_true, ite_false, add_zero, zero_add, sub_zero,
      zero_sub] using congrArg (fun y : TauCeti.OrderedSimplicialChain ⊤ R 1 ↦
        y (cellOf {2, 3} (by decide))) hdx'
  have e013 : x t013 = x t123 := eq_of_sub_eq_zero <| by
    have h : -x t123 + x t013 = 0 := by
      simpa +decide only [t123, t013, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply,
        Finsupp.zero_apply, cellOf_inj, ite_true, ite_false, add_zero, zero_add, sub_zero,
        zero_sub] using congrArg (fun y : TauCeti.OrderedSimplicialChain ⊤ R 1 ↦
          y (cellOf {1, 3} (by decide))) hdx'
    rwa [neg_add_eq_sub] at h
  have e012 : x t012 = -x t123 := eq_neg_of_add_eq_zero_right <| by
    simpa +decide only [t123, t012, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply,
      Finsupp.zero_apply, cellOf_inj, ite_true, ite_false, add_zero, zero_add, sub_zero,
      zero_sub] using congrArg (fun y : TauCeti.OrderedSimplicialChain ⊤ R 1 ↦
        y (cellOf {1, 2} (by decide))) hdx'
  conv_lhs => rw [hx_eq, e023, e013, e012]
  simp only [z₀, sub_eq_add_neg, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one,
    mul_neg_one, Finsupp.lapply_apply, ← Finsupp.single_neg]
/-- `H_p(reducedHypergraph projEx2; R)` is trivial for every `p ≠ 2`. -/
theorem subsingleton_reducedProjEx2_homology_of_ne_two (R : Type*) [Ring R] {p : ℕ} (hp : p ≠ 2) :
    Subsingleton (HypergraphEmbeddedHomology (reducedHypergraph projEx2) R p) :=
  subsingleton_infHomology_of_bot _ _ _ (reducedProjEx2_inf_eq_bot_of_ne_two R hp)
/-- Betti numbers of `reducedHypergraph projEx2`: `β_2 = 1` and `β_p = 0` for `p ≠ 2`. -/
theorem reducedProjEx2_betti (K : Type*) [DivisionRing K] (p : ℕ) :
    hypergraphBetti (reducedHypergraph projEx2) K p = if p = 2 then 1 else 0 := by
  by_cases hp : p = 2
  · subst hp; simp only [ite_true, hypergraphBetti_def]
    rw [(reducedProjEx2HomologyTwoEquiv K).finrank_eq, Module.finrank_self]
  · simp only [hp, ite_false, hypergraphBetti_def]
    have := subsingleton_reducedProjEx2_homology_of_ne_two K hp
    exact Module.finrank_zero_of_subsingleton
/-- `hyperdigraphProjHomologyMap projEx2 R 2` is not surjective over any nontrivial ring `R`. -/
theorem not_surjective_hyperdigraphProjHomologyMap_projEx2 (R : Type*) [Ring R] [Nontrivial R] :
    ¬ Function.Surjective (hyperdigraphProjHomologyMap projEx2 R 2) := fun hsurj ↦ by
  have := subsingleton_projEx2_homology R 2
  obtain ⟨z, hz⟩ := hsurj ((reducedProjEx2HomologyTwoEquiv R).symm (1 : R))
  rw [Subsingleton.elim z 0, map_zero] at hz
  exact zero_ne_one (α := R) <| (reducedProjEx2HomologyTwoEquiv R).symm.injective
    (by rw [← hz, map_zero])
end ProjectionCounterexamples


end Papers.arxiv_2304_00345
