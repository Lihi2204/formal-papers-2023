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

public import Papers.arxiv_2304_00345.HyperdigraphLaplacianExamples

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Worked Shuffle-Hyperdigraph Laplacian Example (`example:example4`)

This module formalizes the five-vertex shuffle-hyperdigraph (`shuffleEx4` on `Fin 5`, shifting
`1..5` to `0..4`) from Section 3.4 of arXiv:2304.00345 under standard Lean axioms, proving:
- `IsShuffleHyperdigraph` membership (`1`-hyperedges are `(1,1)`-shuffles, `2`-hyperedges are
  `(2,1)`-shuffles),
- `Ω_0(shuffleEx4; ℝ) = ⊥` and `Ω_p = ⊥` for `p ≥ 3`,
- the explicit `3`-dimensional cycle subspace `Ω_1(shuffleEx4; ℝ)` and its Gram-Schmidt
  orthonormal basis,
- the `1`-dimensional space `Ω_2(shuffleEx4; ℝ)`,
- exact `1 × 3` boundary matrix `B_2` and Laplacian matrices `L_1` (`3 × 3`) and `L_2` (`1 × 1`),
- exact Betti numbers `(0, 2, 0)` and spectra `{0, 0, 2}` and `{2}`.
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

section ShuffleEx4
/-- Directed hyperedge sequence list of `shuffleEx4` on `Fin 5` (`0..4` shifting `1..5`). -/
@[expose] def shuffleEx4Seqs : Finset (List (Fin 5)) :=
  {[0, 1], [1, 0], [0, 2], [2, 1], [3, 1], [3, 2], [4, 1],
   [0, 3, 1], [0, 3, 2], [0, 4, 1], [2, 3, 1]}
/-- The five-vertex shuffle-hyperdigraph from `example:example4` on `Fin 5` (`0..4` shifting
`1..5`), with `11` hyperedges and no `0`-hyperedges. -/
def shuffleEx4 : Hyperdigraph (Fin 5) := hyperdigraphOfSeqs shuffleEx4Seqs
/-- Edge-degree membership in `shuffleEx4`. -/
theorem mem_shuffleEx4_edgesInDegree (n : ℕ) (e : DirectedHyperedge (Fin 5) n) :
    e ∈ shuffleEx4.edgesInDegree n ↔ edgeSeq e ∈ shuffleEx4Seqs := Iff.rfl
private theorem isShuffle_of_dirEdge1 {V : Type*} [LinearOrder V] {a b : V} (hab : a ≠ b) :
    ∃ p ≤ 2, Equiv.Perm.IsShuffle 2 p (dirEdge1 a b hab).1 :=
  ⟨1, by omega, Equiv.Perm.isShuffle_iff.mpr ⟨fun _ _ _ _ ↦ by omega, fun _ _ _ _ ↦ by omega⟩⟩
private theorem isShuffle_of_dirEdge2_lt {V : Type*} [LinearOrder V] {a b c : V}
    (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.Perm.IsShuffle 3 2 (dirEdge2 a b c hab.ne hac hbc).1 := by
  rw [Equiv.Perm.isShuffle_iff]; refine ⟨fun i j hij hj ↦ ?_, fun i j hi hij ↦ by omega⟩
  have hi0 : i = 0 := by omega
  have hj1 : j = 1 := by omega
  subst hi0; subst hj1
  have h0 := permCellEquivEmbedding_dirEdge2 hab.ne hac hbc 0
  have h1 := permCellEquivEmbedding_dirEdge2 hab.ne hac hbc 1
  rw [permCellEquivEmbedding_apply] at h0 h1
  exact (dirEdge2 a b c hab.ne hac hbc).2.strictMono_vertexEmbedding.lt_iff_lt.mp
    (by rw [h0, h1]; exact hab)
/-- `shuffleEx4` is a shuffle-hyperdigraph (every `1`-hyperedge is a `(1,1)`-shuffle and every
`2`-hyperedge is a `(2,1)`-shuffle). -/
theorem shuffleEx4_isShuffleHyperdigraph : shuffleEx4.IsShuffleHyperdigraph := by
  intro n e he; rw [mem_shuffleEx4_edgesInDegree] at he
  have hlen : (edgeSeq e).length = n + 1 := edgeSeq_length e
  rcases (by decide : ∀ l ∈ shuffleEx4Seqs, l.length = 2 ∨ l.length = 3)
      (edgeSeq e) he with h2 | h3
  · have hn : n = 1 := by omega
    subst hn; rcases eq_dirEdge1 e with ⟨a, b, hab, rfl⟩; exact isShuffle_of_dirEdge1 hab
  · have hn : n = 2 := by omega
    subst hn; rcases eq_dirEdge2 e with ⟨a, b, c, hab, hac, hbc, rfl⟩; rw [edgeSeq_dirEdge2] at he
    have hlt : a < b := by revert he; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    exact ⟨2, by omega, isShuffle_of_dirEdge2_lt hlt hac hbc⟩
private def shufPairs : Fin 7 → Fin 5 × Fin 5 :=
  ![(0, 1), (1, 0), (0, 2), (2, 1), (3, 1), (3, 2), (4, 1)]
/-- Indexed family of the seven directed `1`-hyperedges of `shuffleEx4`. -/
def shufCells1 : Fin 7 → DirectedHyperedge (Fin 5) 1 := fun i ↦
  dirEdge1 (shufPairs i).1 (shufPairs i).2 (by fin_cases i <;> decide)
private def shufTriples : Fin 4 → Fin 5 × Fin 5 × Fin 5 :=
  ![(0, 3, 1), (0, 3, 2), (0, 4, 1), (2, 3, 1)]
/-- Indexed family of the four directed `2`-hyperedges of `shuffleEx4`. -/
def shufCells2 : Fin 4 → DirectedHyperedge (Fin 5) 2 := fun i ↦
  dirEdge2 (shufTriples i).1 (shufTriples i).2.1 (shufTriples i).2.2
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
private theorem shufCells1_inj : ∀ i j, shufCells1 i = shufCells1 j → i = j :=
  fun i j h ↦ by
    have hs := congrArg edgeSeq h
    dsimp only [shufCells1] at hs; rw [edgeSeq_dirEdge1, edgeSeq_dirEdge1] at hs
    clear h; revert i j hs; decide
private theorem shufCells2_inj : ∀ i j, shufCells2 i = shufCells2 j → i = j :=
  fun i j h ↦ by
    have hs := congrArg edgeSeq h
    dsimp only [shufCells2] at hs; rw [edgeSeq_dirEdge2, edgeSeq_dirEdge2] at hs
    clear h; revert i j hs; decide
private theorem shuf_edges1_iff (e : DirectedHyperedge (Fin 5) 1) :
    e ∈ shuffleEx4.edgesInDegree 1 ↔ e ∈ Set.range shufCells1 :=
  mem_edges1_range_iff shufPairs (fun i ↦ by fin_cases i <;> decide) shufCells1
    (fun _ ↦ rfl) (by decide) e
private theorem shuf_edges2_iff (e : DirectedHyperedge (Fin 5) 2) :
    e ∈ shuffleEx4.edgesInDegree 2 ↔ e ∈ Set.range shufCells2 :=
  mem_edges2_range_iff shufTriples (fun i ↦ by fin_cases i <;> decide) shufCells2
    (fun _ ↦ rfl) (by decide) e
/-- `shuffleEx4` has no `0`-hyperedges, so `Ω_0(shuffleEx4; ℝ) = ⊥`. -/
theorem shuffleEx4_chain_zero_eq_bot : DiInf shuffleEx4 0 = ⊥ :=
  diInf_eq_bot_of_edges_empty shuffleEx4 <| by
    ext e; simp only [mem_shuffleEx4_edgesInDegree, Set.mem_empty_iff_false, iff_false]
    intro he; have := (by decide : ∀ l ∈ shuffleEx4Seqs, 2 ≤ l.length) (edgeSeq e) he
    have : (edgeSeq e).length = 1 := edgeSeq_length e
    omega
/-- In degrees `p ≥ 3`, `Ω_p(shuffleEx4; ℝ) = ⊥`. -/
theorem shuffleEx4_chain_ge_three_eq_bot (n : ℕ) : DiInf shuffleEx4 (n + 3) = ⊥ :=
  diInf_eq_bot_of_edges_empty shuffleEx4 <| edgesInDegree_empty_of_length_le shuffleEx4Seqs
    fun l hl ↦ ((by decide : ∀ s ∈ shuffleEx4Seqs, s.length ≤ 3) l hl).trans (by omega)
/-- Characterization of `Ω_1(shuffleEx4; ℝ)` (3-dimensional cycle subspace in `F_1`). -/
theorem shuffleEx4_chain_one_iff (x : (AmbDi (Fin 5)).chain 1) :
    x ∈ DiInf shuffleEx4 1 ↔ (∀ e ∉ Set.range shufCells1, x e = 0) ∧
      x (shufCells1 0) = x (shufCells1 1) - x (shufCells1 2) ∧
      x (shufCells1 3) = x (shufCells1 2) + x (shufCells1 5) ∧
      x (shufCells1 4) = -x (shufCells1 5) ∧ x (shufCells1 6) = 0 := by
  rw [mem_diInf_succ_iff, show (∀ e, e ∉ shuffleEx4.edgesInDegree 1 → x e = 0) ↔
      ∀ e ∉ Set.range shufCells1, x e = 0 from
    ⟨fun h e he ↦ h e (mt (shuf_edges1_iff e).mp he),
     fun h e he ↦ h e (mt (shuf_edges1_iff e).mpr he)⟩]
  have hno0 : ∀ d : DirectedHyperedge (Fin 5) 0, d ∉ shuffleEx4.edgesInDegree 0 := fun d hd ↦ by
    have := (by decide : ∀ l ∈ shuffleEx4Seqs, 2 ≤ l.length) (edgeSeq d) hd
    have : (edgeSeq d).length = 1 := edgeSeq_length d
    omega
  constructor
  · rintro ⟨hx, hdx⟩
    have hv0 := hdx (dirEdge0 0) (hno0 _); have hv2 := hdx (dirEdge0 2) (hno0 _)
    have hv3 := hdx (dirEdge0 3) (hno0 _); have hv4 := hdx (dirEdge0 4) (hno0 _)
    rw [d_zero_of_outside (fun _ ↦ rfl) shufCells1_inj hx, Fin.sum_univ_seven] at hv0 hv2 hv3 hv4
    simp only [shufPairs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte] at hv0 hv2 hv3 hv4
    simp only [shufCells1, shufPairs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨hx, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx, h0, h3, h4, h6⟩; refine ⟨hx, fun d _ ↦ ?_⟩
    simp only [shufCells1, shufPairs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h3 h4 h6
    rw [eq_vertexCell d, show vertexCell _ = dirEdge0 _ from rfl,
      d_zero_of_outside (fun _ ↦ rfl) shufCells1_inj hx, Fin.sum_univ_seven]
    rcases (by decide : ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)
        (permCellEquivEmbedding (Fin 5) 0 d 0) with hv | hv | hv | hv | hv <;>
      (rw [hv]; simp only [shufPairs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte]; linarith)
/-- Characterization of `Ω_2(shuffleEx4; ℝ)`: spanned by `(0,3,1) - (0,3,2)`. -/
theorem shuffleEx4_chain_two_iff (x : (AmbDi (Fin 5)).chain 2) :
    x ∈ DiInf shuffleEx4 2 ↔ (∀ e ∉ Set.range shufCells2, x e = 0) ∧
      x (shufCells2 1) = -x (shufCells2 0) ∧ x (shufCells2 2) = 0 ∧ x (shufCells2 3) = 0 := by
  rw [mem_diInf_succ_iff, show (∀ e, e ∉ shuffleEx4.edgesInDegree 2 → x e = 0) ↔
      ∀ e ∉ Set.range shufCells2, x e = 0 from
    ⟨fun h e he ↦ h e (mt (shuf_edges2_iff e).mp he),
     fun h e he ↦ h e (mt (shuf_edges2_iff e).mpr he)⟩]
  constructor
  · rintro ⟨hx, hdx⟩
    have e03 := hdx (dirEdge1 0 3 (by decide))
      (by rw [mem_shuffleEx4_edgesInDegree, edgeSeq_dirEdge1]; decide)
    have e04 := hdx (dirEdge1 0 4 (by decide))
      (by rw [mem_shuffleEx4_edgesInDegree, edgeSeq_dirEdge1]; decide)
    have e23 := hdx (dirEdge1 2 3 (by decide))
      (by rw [mem_shuffleEx4_edgesInDegree, edgeSeq_dirEdge1]; decide)
    rw [d_one_of_outside (hp := fun i ↦ by fin_cases i <;> decide) (fun _ ↦ rfl)
      shufCells2_inj hx, Fin.sum_univ_four] at e03 e04 e23
    simp only [shufTriples, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, and_false, and_self, and_true, ↓reduceIte] at e03 e04 e23
    simp only [shufCells2, shufTriples, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨hx, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx, h1, h2, h3⟩; refine ⟨hx, fun d hd ↦ ?_⟩
    rcases eq_dirEdge1 d with ⟨u, v, huv, rfl⟩
    rw [mem_shuffleEx4_edgesInDegree, edgeSeq_dirEdge1] at hd
    simp only [shufCells2, shufTriples, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h1 h2 h3
    rw [d_one_of_outside (hp := fun i ↦ by fin_cases i <;> decide) (fun _ ↦ rfl)
      shufCells2_inj hx, Fin.sum_univ_four]
    simp only [shufTriples, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h1, h2, h3]
    have hnot : ¬((3 : Fin 5) = u ∧ (1 : Fin 5) = v) ∧ ¬((0 : Fin 5) = u ∧ (1 : Fin 5) = v) ∧
        ¬((3 : Fin 5) = u ∧ (2 : Fin 5) = v) ∧ ¬((0 : Fin 5) = u ∧ (2 : Fin 5) = v) := by
      revert hd; fin_cases u <;> fin_cases v <;> decide
    simp only [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, ↓reduceIte, zero_sub, zero_mul, add_zero]
    ring_nf; exact sub_self _
/-- Empty orthonormal basis of `Ω_0(shuffleEx4; ℝ) = ⊥`. -/
def shufBasis0 : OrthonormalBasis (Fin 0) ℝ ((DiCplx shuffleEx4).chain 0) :=
  emptyDiBasis shuffleEx4 0 shuffleEx4_chain_zero_eq_bot
/-- Ambient `1`-chain values of the Gram-Schmidt orthonormal basis of `Ω_1(shuffleEx4; ℝ)`. -/
def shufVec1Val : Fin 3 → (AmbDi (Fin 5)).chain 1
  | 0 => (1 / √2) • eSingle (shufCells1 0) 1 + (1 / √2) • eSingle (shufCells1 1) 1
  | 1 => -(1 / √10) • eSingle (shufCells1 0) 1 + (1 / √10) • eSingle (shufCells1 1) 1 +
      (2 / √10) • eSingle (shufCells1 2) 1 + (2 / √10) • eSingle (shufCells1 3) 1
  | 2 => (1 / √65) • eSingle (shufCells1 0) 1 - (1 / √65) • eSingle (shufCells1 1) 1 -
      (2 / √65) • eSingle (shufCells1 2) 1 + (3 / √65) • eSingle (shufCells1 3) 1 -
      (5 / √65) • eSingle (shufCells1 4) 1 + (5 / √65) • eSingle (shufCells1 5) 1
private def shufVec1 : Fin 3 → (DiCplx shuffleEx4).chain 1
  | 0 => ⟨shufVec1Val 0, (shuffleEx4_chain_one_iff _).mpr
      ⟨fun e he ↦ by simp [shufVec1Val, ne_of_notMem_range he],
       by simp [shufVec1Val, cells_eq_iff shufCells1_inj],
       by simp [shufVec1Val, cells_eq_iff shufCells1_inj],
       by simp [shufVec1Val, cells_eq_iff shufCells1_inj],
       by simp [shufVec1Val, cells_eq_iff shufCells1_inj]⟩⟩
  | 1 => ⟨shufVec1Val 1, (shuffleEx4_chain_one_iff _).mpr
      ⟨fun e he ↦ by simp [shufVec1Val, ne_of_notMem_range he],
       by simp [shufVec1Val, cells_eq_iff shufCells1_inj]; ring,
       by simp [shufVec1Val, cells_eq_iff shufCells1_inj],
       by simp [shufVec1Val, cells_eq_iff shufCells1_inj],
       by simp [shufVec1Val, cells_eq_iff shufCells1_inj]⟩⟩
  | 2 => ⟨shufVec1Val 2, (shuffleEx4_chain_one_iff _).mpr
      ⟨fun e he ↦ by simp [shufVec1Val, ne_of_notMem_range he],
       by simp [shufVec1Val, cells_eq_iff shufCells1_inj]; ring,
       by simp [shufVec1Val, cells_eq_iff shufCells1_inj]; ring,
       by simp [shufVec1Val, cells_eq_iff shufCells1_inj],
       by simp [shufVec1Val, cells_eq_iff shufCells1_inj]⟩⟩
private theorem shuf_inv_sq_ids :
    (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ ∧ (√5)⁻¹ ^ 2 = (5 : ℝ)⁻¹ ∧ (√10)⁻¹ ^ 2 = (10 : ℝ)⁻¹ ∧
      (√13)⁻¹ ^ 2 = (13 : ℝ)⁻¹ ∧ (√65)⁻¹ ^ 2 = (65 : ℝ)⁻¹ ∧
      √10 = √2 * √5 ∧ √65 = √5 * √13 ∧ √2 ^ 2 = 2 ∧ √5 ^ 2 = 5 ∧ √13 ^ 2 = 13 :=
  ⟨by rw [inv_pow, Real.sq_sqrt (by norm_num)], by rw [inv_pow, Real.sq_sqrt (by norm_num)],
   by rw [inv_pow, Real.sq_sqrt (by norm_num)], by rw [inv_pow, Real.sq_sqrt (by norm_num)],
   by rw [inv_pow, Real.sq_sqrt (by norm_num)], by rw [← Real.sqrt_mul (by norm_num)]; norm_num,
   by rw [← Real.sqrt_mul (by norm_num)]; norm_num,
   Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)⟩
/-- Gram-Schmidt orthonormal basis of `Ω_1(shuffleEx4; ℝ)`. -/
def shufBasis1 : OrthonormalBasis (Fin 3) ℝ ((DiCplx shuffleEx4).chain 1) :=
  OrthonormalBasis.mk (v := shufVec1)
    (orthonormal_iff_ite.mpr fun i j ↦ by
      obtain ⟨h2i, _, h10i, _, h65i, _, _, _, _, _⟩ := shuf_inv_sq_ids
      change ⟪(shufVec1 i).1, (shufVec1 j).1⟫_ℝ = if i = j then 1 else 0
      fin_cases i <;> fin_cases j <;>
        (simp only [shufVec1, shufVec1Val, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          inner_eSingle_of_inj shufCells1_inj, Fin.reduceEq, ↓reduceIte, one_div]
         ring_nf; simp [h2i, h10i, h65i]))
    (fun x _ ↦ by
      set y : (AmbDi (Fin 5)).chain 1 := x.1
      obtain ⟨hsup, hx0, hx3, hx4, hx6⟩ := (shuffleEx4_chain_one_iff y).mp x.2
      have h2nz : √2 ≠ 0 := by positivity
      have h10nz : √10 ≠ 0 := by positivity
      have h65nz : √65 ≠ 0 := by positivity
      let b := y (shufCells1 1); let c := y (shufCells1 2); let f := y (shufCells1 5)
      let α0 : ℝ := √2 * (b - c / 2); let α1 : ℝ := √10 * (c / 2 + f / 5)
      let α2 : ℝ := √65 * (f / 5)
      have hx_eq : x = α0 • shufVec1 0 + α1 • shufVec1 1 + α2 • shufVec1 2 := by
        apply Subtype.ext; ext e
        change y.ofLp e = (α0 • (shufVec1 0).1 + α1 • (shufVec1 1).1 + α2 • (shufVec1 2).1).ofLp e
        by_cases he : e ∈ Set.range shufCells1
        · obtain ⟨i, rfl⟩ := he
          fin_cases i; all_goals simp only [shufVec1, shufVec1Val, α0, α1, α2, b, c, f,
            PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            single_apply_of_inj shufCells1_inj, one_div]
          all_goals norm_num
          · field_simp; linarith
          · field_simp; ring_nf
          · field_simp; ring_nf
          · field_simp; ring_nf; linarith
          · field_simp; linarith
          · field_simp
          · exact hx6
        · rw [hsup e he]; simp [shufVec1, shufVec1Val, ne_of_notMem_range he]
      rw [hx_eq]; exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
/-- Ambient value of `shufBasis1 i`. -/
@[simp] theorem coe_shufBasis1_apply (i : Fin 3) :
    ((shufBasis1 i).1 : (AmbDi (Fin 5)).chain 1) = shufVec1Val i := by
  have h : shufBasis1 i = shufVec1 i := congrFun (OrthonormalBasis.coe_mk (v := shufVec1) _ _) i
  rw [h]; fin_cases i <;> rfl
/-- Ambient `2`-chain value `(1/√2)((0,3,1) - (0,3,2))` of the basis of `Ω_2(shuffleEx4; ℝ)`. -/
def shufVec2Val : (AmbDi (Fin 5)).chain 2 :=
  (1 / √2) • eSingle (shufCells2 0) 1 - (1 / √2) • eSingle (shufCells2 1) 1
private def shufVec2 : Fin 1 → (DiCplx shuffleEx4).chain 2 := fun _ ↦
  ⟨shufVec2Val, (shuffleEx4_chain_two_iff _).mpr
    ⟨fun e he ↦ by simp [shufVec2Val, ne_of_notMem_range he],
     by simp [shufVec2Val, cells_eq_iff shufCells2_inj],
     by simp [shufVec2Val, cells_eq_iff shufCells2_inj],
     by simp [shufVec2Val, cells_eq_iff shufCells2_inj]⟩⟩
/-- Orthonormal basis `(1/√2)((0,3,1) - (0,3,2))` of `Ω_2(shuffleEx4; ℝ)`. -/
def shufBasis2 : OrthonormalBasis (Fin 1) ℝ ((DiCplx shuffleEx4).chain 2) :=
  OrthonormalBasis.mk (v := shufVec2)
    (orthonormal_iff_ite.mpr fun i j ↦ by
      have h2i : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
      fin_cases i; fin_cases j; change ⟪(shufVec2 0).1, (shufVec2 0).1⟫_ℝ = 1
      simp only [shufVec2, shufVec2Val, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, inner_eSingle_of_inj shufCells2_inj, Fin.reduceEq, ↓reduceIte,
        one_div]; ring_nf; simp [h2i])
    (fun x _ ↦ by
      set y : (AmbDi (Fin 5)).chain 2 := x.1
      obtain ⟨hsup, h1, h2', h3⟩ := (shuffleEx4_chain_two_iff y).mp x.2
      have h2nz : √2 ≠ 0 := by positivity
      have hx_eq : x = (√2 * y (shufCells2 0)) • shufVec2 0 := by
        apply Subtype.ext; ext e
        change y.ofLp e = ((√2 * y (shufCells2 0)) • (shufVec2 0).1).ofLp e
        by_cases he : e ∈ Set.range shufCells2
        · obtain ⟨i, rfl⟩ := he
          fin_cases i; all_goals simp only [shufVec2, shufVec2Val, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul, single_apply_of_inj shufCells2_inj, one_div]
          all_goals norm_num
          · field_simp
          · field_simp; linarith [h1]
          · exact h2'
          · exact h3
        · rw [hsup e he]; simp [shufVec2, shufVec2Val, ne_of_notMem_range he]
      rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
/-- Ambient value of `shufBasis2 i`. -/
@[simp] theorem coe_shufBasis2_apply (i : Fin 1) :
    ((shufBasis2 i).1 : (AmbDi (Fin 5)).chain 2) = shufVec2Val := by
  have h : shufBasis2 i = shufVec2 i := congrFun (OrthonormalBasis.coe_mk (v := shufVec2) _ _) i
  rw [h]; fin_cases i; rfl
/-- Chain-space dimensions of `shuffleEx4`: `0, 3, 1`, and `0` in degrees `≥ 3`. -/
theorem shuffleEx4_finrank_chain :
    ∀ p : ℕ, Module.finrank ℝ ((DiCplx shuffleEx4).chain p) =
      match p with | 0 => 0 | 1 => 3 | 2 => 1 | _ + 3 => 0
  | 0 => (Module.finrank_eq_card_basis shufBasis0.toBasis).trans (Fintype.card_fin 0)
  | 1 => (Module.finrank_eq_card_basis shufBasis1.toBasis).trans (Fintype.card_fin 3)
  | 2 => (Module.finrank_eq_card_basis shufBasis2.toBasis).trans (Fintype.card_fin 1)
  | n + 3 => (Module.finrank_eq_card_basis
      (emptyDiBasis shuffleEx4 (n + 3) (shuffleEx4_chain_ge_three_eq_bot n)).toBasis).trans
      (Fintype.card_fin 0)
/-- `0`-th Betti number of `shuffleEx4` is `0` (since `Ω_0 = ⊥`). -/
theorem shuffleEx4_betti_zero :
    hyperdigraphBetti shuffleEx4 ℝ 0 = 0 ∧ (DiCplx shuffleEx4).bettiNumber 0 = 0 := by
  rw [bettiNumber_hyperdigraphHilbertComplex_eq,
    ← zeroEigenvalueCount_hyperdigraphLaplacian_eq_betti,
    AlgebraicTopology.zeroEigenvalueCount_def]
  have h0 : Module.finrank ℝ ((DiCplx shuffleEx4).chain 0) = 0 := shuffleEx4_finrank_chain 0
  have hcard : Finset.card (Finset.univ.filter fun i : Fin (Module.finrank ℝ
      ((DiCplx shuffleEx4).chain 0)) ↦ (isSymDiLap shuffleEx4 0).eigenvalues rfl i = 0) = 0 := by
    have hempty : (Finset.univ : Finset (Fin (Module.finrank ℝ
        ((DiCplx shuffleEx4).chain 0)))) = ∅ := by ext i; exact absurd i.2 (by omega)
    simp [hempty]
  exact ⟨hcard, hcard⟩
/-- Explicit `1 × 3` boundary matrix `B_2` of `shuffleEx4`. -/
@[expose] def shufBoundaryMatrix2 : Matrix (Fin 1) (Fin 3) ℝ :=
  !![-(1 / 2), 3 / (2 * √5), -(√13 / √10)]
private theorem inner_shufCells2_d_one (j : Fin 2) (k : Fin 7) :
    ⟪(AmbDi (Fin 5)).d 1 (eSingle (shufCells2 (Fin.castLE (by decide : 2 ≤ 4) j)) (1 : ℝ)),
      eSingle (shufCells1 k) (1 : ℝ)⟫_ℝ =
      (!![(-1 : ℤ), 0, 0, 0, 1, 0, 0; 0, 0, -1, 0, 0, 1, 0] : Matrix (Fin 2) (Fin 7) ℤ) j k := by
  rw [show shufCells2 (Fin.castLE (by decide : 2 ≤ 4) j) = dirEdge2 _ _ _ _ _ _ from rfl,
    show shufCells1 k = dirEdge1 _ _ _ from rfl, inner_ambientDi_d_one]
  fin_cases j <;> fin_cases k <;> simp [shufTriples, shufPairs]
/-- `B_2` agrees with `leftBoundaryMatrix ((hyperdigraphHilbertComplex shuffleEx4).d 1)`. -/
theorem leftBoundaryMatrix_shuffleEx4_d_one :
    leftBMat ((DiCplx shuffleEx4).d 1) shufBasis2 shufBasis1 = shufBoundaryMatrix2 := by
  obtain ⟨h2i, _, _, _, _, h10, h65, _, _, h13s⟩ := shuf_inv_sq_ids
  have hshuf (m : Fin 7) :
      ⟪(AmbDi (Fin 5)).d 1 shufVec2Val, eSingle (shufCells1 m) (1 : ℝ)⟫_ℝ =
        (1 / √2) * (![(-1 : ℝ), 0, 1, 0, 1, -1, 0] m) := by
    dsimp only [shufVec2Val]
    rw [map_sub, map_smul, map_smul, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    change (1 / √2) * ⟪(AmbDi (Fin 5)).d 1
        (eSingle (shufCells2 (Fin.castLE (by decide : 2 ≤ 4) 0)) (1 : ℝ)),
        eSingle (shufCells1 m) (1 : ℝ)⟫_ℝ - (1 / √2) * ⟪(AmbDi (Fin 5)).d 1
        (eSingle (shufCells2 (Fin.castLE (by decide : 2 ≤ 4) 1)) (1 : ℝ)),
        eSingle (shufCells1 m) (1 : ℝ)⟫_ℝ = _
    rw [inner_shufCells2_d_one 0 m, inner_shufCells2_d_one 1 m]; fin_cases m <;> norm_num
  ext i k; rw [Fin.eq_zero i, AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbDi (Fin 5)).d 1 (shufBasis2 0).1, (shufBasis1 k).1⟫_ℝ = shufBoundaryMatrix2 0 k
  rw [coe_shufBasis2_apply, coe_shufBasis1_apply]; fin_cases k
  · simp only [shufVec1Val, inner_add_right, real_inner_smul_right, hshuf]
    simp [shufBoundaryMatrix2]; ring_nf; simp [h2i]
  · simp only [shufVec1Val, inner_add_right, real_inner_smul_right, hshuf]
    simp [shufBoundaryMatrix2, h10]; ring_nf; simp [h2i]; ring
  · simp only [shufVec1Val, inner_add_right, inner_sub_right, real_inner_smul_right, hshuf]
    simp [shufBoundaryMatrix2, h10, h65]; ring_nf; field_simp; rw [h13s]
/-- Explicit `3 × 3` Laplacian matrix `L_1` of `shuffleEx4`. -/
@[expose] def shufLaplacianMatrix1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 4, -(3 / (4 * √5)), √13 / (2 * √10);
     -(3 / (4 * √5)), 9 / 20, -(3 * √13 / (10 * √2));
     √13 / (2 * √10), -(3 * √13 / (10 * √2)), 13 / 10]
/-- Explicit `1 × 1` Laplacian matrix `L_2` of `shuffleEx4`. -/
@[expose] def shufLaplacianMatrix2 : Matrix (Fin 1) (Fin 1) ℝ := !![2]
/-- Orthonormal-basis matrix of `hyperdigraphLaplacian shuffleEx4 1` is `shufLaplacianMatrix1`. -/
theorem toMatrix_shuffleEx4_laplacian_one :
    (DiLap shuffleEx4 1).toLinearMap.toMatrix shufBasis1.toBasis shufBasis1.toBasis =
      shufLaplacianMatrix1 := by
  obtain ⟨_, h5i, _, _, _, h10, _, _, _, _⟩ := shuf_inv_sq_ids
  rw [toMatrix_hyperdigraphLaplacian_succ shuffleEx4 0 shufBasis0 shufBasis1 shufBasis2,
    leftBoundaryMatrix_shuffleEx4_d_one]
  have hz : leftBMat ((DiCplx shuffleEx4).d 0) shufBasis1 shufBasis0 = 0 := by
    ext i j; exact Fin.elim0 j
  rw [hz, Matrix.zero_mul, add_zero]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_one]; fin_cases i <;> fin_cases j <;>
    (simp [shufBoundaryMatrix2, shufLaplacianMatrix1, h10]; ring_nf)
  · rw [h5i]; norm_num
  · rw [h5i]; ring
  · rw [h5i]; ring
  · rw [h5i]; norm_num
/-- Orthonormal-basis matrix of `hyperdigraphLaplacian shuffleEx4 2` is `shufLaplacianMatrix2`. -/
theorem toMatrix_shuffleEx4_laplacian_two :
    (DiLap shuffleEx4 2).toLinearMap.toMatrix shufBasis2.toBasis shufBasis2.toBasis =
      shufLaplacianMatrix2 := by
  obtain ⟨h2i, h5i, _, _, _, h10, _, _, _, h13s⟩ := shuf_inv_sq_ids
  rw [toMatrix_laplacian_top_eq_zero shufBasis1 shufBasis2 (shuffleEx4_chain_ge_three_eq_bot 0),
    leftBoundaryMatrix_shuffleEx4_d_one]
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fin.sum_univ_three]
  simp [shufBoundaryMatrix2, shufLaplacianMatrix2, h10]; ring_nf; simp [h2i, h5i, h13s]; norm_num
/-- `shufLaplacianMatrix1` is Hermitian. -/
theorem isHermitian_shufLaplacianMatrix1 : shufLaplacianMatrix1.IsHermitian :=
  toMatrix_shuffleEx4_laplacian_one ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 1 shufBasis1
/-- `shufLaplacianMatrix2` is Hermitian. -/
theorem isHermitian_shufLaplacianMatrix2 : shufLaplacianMatrix2.IsHermitian :=
  toMatrix_shuffleEx4_laplacian_two ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 2 shufBasis2
/-- Degree-`1` spectrum `{0, 0, 2}` and Betti number `β_1 = 2` of `shuffleEx4`. -/
theorem shuffleEx4_spectrum_one :
    (∀ i, isHermitian_shufLaplacianMatrix1.eigenvalues₀ i =
        ![2, 0, 0] (Fin.cast (Fintype.card_fin 3) i)) ∧
      (∀ k, ascEig (DiLap shuffleEx4 1) (isSymDiLap shuffleEx4 1) k =
        ![0, 0, 2] (Fin.cast (shuffleEx4_finrank_chain 1) k)) ∧
      (hyperdigraphBetti shuffleEx4 ℝ 1 = 2 ∧ (DiCplx shuffleEx4).bettiNumber 1 = 2) := by
  obtain ⟨h2i, h5i, _, _, _, h10, _, _, h5s, h13s⟩ := shuf_inv_sq_ids
  exact spectral_betti_of_orthogonal_eigs shuffleEx4 1 3 shufBasis1
    toMatrix_shuffleEx4_laplacian_one isHermitian_shufLaplacianMatrix1
    ![![-(1 / 2), 3 / (2 * √5), -(√13 / √10)], ![3 / √5, 1, 0],
      ![-(√13 / √10), 3 * √13 / (5 * √2), 7 / 5]]
    (fun i ↦ by fin_cases i
                exacts [vec_ne_zero (k := 0) (by norm_num), vec_ne_zero (k := 1) (by norm_num),
                  vec_ne_zero (k := 2) (by norm_num)])
    (fun i j hij ↦ by
      rw [dotProduct, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide)
              | (simp [h10]; field_simp; ring_nf; done)
              | (simp [h10]; field_simp; ring_nf; rw [h5s]; ring))
    (μd := ![2, 0, 0]) (μa := ![0, 0, 2])
    (antitone_fin_succ fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by
      ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      fin_cases i <;> fin_cases k <;>
        (simp [shufLaplacianMatrix1, h10]; ring_nf
         first | done | (simp [h2i, h5i, h13s]; norm_num; done) | (simp [h2i, h5i, h13s]; ring)))
    2 (by rw [show (Finset.univ.filter fun i : Fin 3 ↦ (![0, 0, 2] : Fin 3 → ℝ) i = 0) = {0, 1}
      from by ext i; fin_cases i <;> simp, Finset.card_pair (by decide)])
/-- Degree-`2` spectrum `{2}` and Betti number `β_2 = 0` of `shuffleEx4`. -/
theorem shuffleEx4_spectrum_two :
    (∀ i, isHermitian_shufLaplacianMatrix2.eigenvalues₀ i =
        ![2] (Fin.cast (Fintype.card_fin 1) i)) ∧
      (∀ k, ascEig (DiLap shuffleEx4 2) (isSymDiLap shuffleEx4 2) k =
        ![2] (Fin.cast (shuffleEx4_finrank_chain 2) k)) ∧
      (hyperdigraphBetti shuffleEx4 ℝ 2 = 0 ∧ (DiCplx shuffleEx4).bettiNumber 2 = 0) :=
  spectral_betti_of_orthogonal_eigs shuffleEx4 2 1 shufBasis2
    toMatrix_shuffleEx4_laplacian_two isHermitian_shufLaplacianMatrix2 ![![1]]
    (fun i ↦ by fin_cases i; exact vec_ne_zero (k := 0) (by norm_num))
    (fun i j hij ↦ by fin_cases i; fin_cases j; omega)
    (μd := ![2]) (μa := ![2]) (antitone_fin_succ fun i ↦ Fin.elim0 i)
    (fun i ↦ by fin_cases i; rfl)
    (fun i ↦ by ext k; fin_cases i; fin_cases k; simp [shufLaplacianMatrix2, Matrix.mulVec,
      dotProduct])
    0 (by rw [show (Finset.univ.filter fun i : Fin 1 ↦ (![2] : Fin 1 → ℝ) i = 0) = ∅ from by
      ext i; fin_cases i; simp, Finset.card_empty])
end ShuffleEx4

end Papers.arxiv_2304_00345
