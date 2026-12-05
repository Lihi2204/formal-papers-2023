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
public import Papers.arxiv_2304_00345.HyperdigraphExamples

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Hyperdigraph Laplacian Matrix & Spectral Examples (`Fin 3` and `Fin 6`)

This module formalizes the two Section 3.3 hyperdigraph Laplacian examples from arXiv:2304.00345
under standard Lean axioms:

1. The three-vertex (`Fin 3`) hyperdigraph Laplacian example (`hyperdigraphEx1`) under both
   orthonormal bases with spectrum `{0, 3}` in degrees `0` and `1` and Betti numbers `(1, 1, 0)`.
2. The six-vertex (`Fin 6`) hyperdigraph Laplacian example (`example:hyperdigraph2`), including
   infimum chain spaces, orthonormal bases, repaired `7 × 5` and `2 × 7` boundary matrices,
   `5 × 5`, `7 × 7`, and `2 × 2` Laplacian matrices, Betti numbers `(1, 1, 0)`, `L_2` spectrum
   `{2, 4}`, exact factored characteristic polynomials of `L_0` and `L_1`, zero multiplicity `1`,
   and tight IVT interval enclosures for the four positive quartic eigenvalues.
-/

public section
noncomputable section
namespace Papers.arxiv_2304_00345
open Polynomial
open scoped Hypergraph InnerProductSpace Matrix

local notation "AmbDigCplx" => ambientHyperdigraphHilbertComplex
local notation "DigCplx" => hyperdigraphHilbertComplex
local notation "DigInfSub" => hyperdigraphRealInfSubmodule
local notation "eSingle" => EuclideanSpace.single
local notation "ascEig" => AlgebraicTopology.ascEigenvalue
local notation "leftBMat" => AlgebraicTopology.leftBoundaryMatrix
local notation "digLap" => hyperdigraphLaplacian
local notation "isSymDigLap" => isSymmetric_hyperdigraphLaplacian

/-! ### 4. First worked hyperdigraph Laplacian example (`Fin 3`, L735–849) -/

section HyperdigraphExample1
/-- Directed hyperedge sequences `{(0), (1), (0, 1), (0, 2), (2, 1), (0, 1, 2)}` on `Fin 3`. -/
@[expose] def ex1DigSeqs : Finset (List (Fin 3)) := {[0], [1], [0, 1], [0, 2], [2, 1], [0, 1, 2]}
/-- Three-vertex worked hyperdigraph example on `Fin 3` (`0, 1, 2` shifting `1, 2, 3`). -/
def hyperdigraphEx1 : Hyperdigraph (Fin 3) := hyperdigraphOfSeqSet ex1DigSeqs
private theorem fin3_dirEdge0_eq (e : DirectedHyperedge (Fin 3) 0) :
    e = vertexCell 0 ∨ e = vertexCell 1 ∨ e = vertexCell 2 := by
  have he := eq_vertexCell e
  rcases (by decide : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2)
      (permCellEquivEmbedding (Fin 3) 0 e 0) with h | h | h
  exacts [Or.inl (he.trans (by rw [h])), Or.inr (Or.inl (he.trans (by rw [h]))),
    Or.inr (Or.inr (he.trans (by rw [h])))]
private theorem fin3_dirEdge1_eq (e : DirectedHyperedge (Fin 3) 1) :
    e = dirPair 0 1 (by decide) ∨ e = dirPair 1 0 (by decide) ∨
      e = dirPair 0 2 (by decide) ∨ e = dirPair 2 0 (by decide) ∨
      e = dirPair 1 2 (by decide) ∨ e = dirPair 2 1 (by decide) := by
  rcases eq_dirPair_ex e with ⟨a, b, hab, rfl⟩
  rcases (by decide : ∀ a b : Fin 3, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) a b hab with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
/-- Characterization of `Ω_0(hyperdigraphEx1; ℝ)`: coordinate `(2)` vanishes. -/
theorem hyperdigraphEx1_chain_zero_iff (x : (AmbDigCplx (Fin 3)).chain 0) :
    x ∈ DigInfSub hyperdigraphEx1 0 ↔ x (vertexCell 2) = 0 := by
  change x ∈ DigInfSub (hyperdigraphOfSeqSet ex1DigSeqs) 0 ↔ _; rw [mem_digInfSub_zero_iff]
  refine ⟨fun h ↦ h _ (by rw [ofFn_vertexCell]; decide), fun hx e he ↦ ?_⟩
  rcases fin3_dirEdge0_eq e with rfl | rfl | rfl
  exacts [absurd (by rw [ofFn_vertexCell]; decide) he,
    absurd (by rw [ofFn_vertexCell]; decide) he, hx]
/-- Explicit span `Ω_0(hyperdigraphEx1; ℝ) = span{(0), (1)}`. -/
theorem hyperdigraphEx1_infSub_zero_eq_span :
    DigInfSub hyperdigraphEx1 0 =
      Submodule.span ℝ {eSingle (vertexCell 0) 1, eSingle (vertexCell 1) 1} := by
  apply le_antisymm
  · intro x hx; have h2 := (hyperdigraphEx1_chain_zero_iff x).mp hx
    have hx_eq : x = x (vertexCell 0) • eSingle (vertexCell 0) 1 +
        x (vertexCell 1) • eSingle (vertexCell 1) 1 := by
      ext e; rcases fin3_dirEdge0_eq e with rfl | rfl | rfl <;>
        simp [PiLp.add_apply, PiLp.smul_apply, vertexCell_injective.eq_iff, h2]
    rw [hx_eq]; exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]; rintro x (rfl | rfl) <;>
      · rw [SetLike.mem_coe, hyperdigraphEx1_chain_zero_iff]
        simp [vertexCell_injective.eq_iff]
/-- Characterization of `Ω_1(hyperdigraphEx1; ℝ)`: non-edges vanish and `x (0, 2) = x (2, 1)`. -/
theorem hyperdigraphEx1_chain_one_iff (x : (AmbDigCplx (Fin 3)).chain 1) :
    x ∈ DigInfSub hyperdigraphEx1 1 ↔
      x (dirPair 1 0 (by decide)) = 0 ∧ x (dirPair 2 0 (by decide)) = 0 ∧
        x (dirPair 1 2 (by decide)) = 0 ∧
        x (dirPair 0 2 (by decide)) = x (dirPair 2 1 (by decide)) := by
  change x ∈ DigInfSub (hyperdigraphOfSeqSet ex1DigSeqs) 1 ↔ _; rw [mem_digInfSub_succ_iff]
  let e01 := dirPair (0 : Fin 3) 1 (by decide); let e10 := dirPair (1 : Fin 3) 0 (by decide)
  let e02 := dirPair (0 : Fin 3) 2 (by decide); let e20 := dirPair (2 : Fin 3) 0 (by decide)
  let e12 := dirPair (1 : Fin 3) 2 (by decide); let e21 := dirPair (2 : Fin 3) 1 (by decide)
  have hnot (e : DirectedHyperedge (Fin 3) 1) :
      List.ofFn (permCellEquivEmbedding (Fin 3) 1 e) ∉ ex1DigSeqs ↔
        e = e10 ∨ e = e20 ∨ e = e12 := by
    rcases fin3_dirEdge1_eq e with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [ofFn_dirPair]; simp [e10, e20, e12, ex1DigSeqs])
  have hd2 (h0 : x e10 = 0 ∧ x e20 = 0 ∧ x e12 = 0) :
      ((AmbDigCplx (Fin 3)).d 0 x) (vertexCell 2) = x e02 - x e21 := by
    have hx_eq : x = x e01 • eSingle e01 1 + x e02 • eSingle e02 1 + x e21 • eSingle e21 1 := by
      ext e; rcases fin3_dirEdge1_eq e with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [e01, e10, e02, e20, e12, e21, h0.1, h0.2.1, h0.2.2, PiLp.add_apply, PiLp.smul_apply]
    conv_lhs => rw [hx_eq]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    change (x e01 • ((AmbDigCplx (Fin 3)).d 0 (eSingle e01 1)) +
        x e02 • ((AmbDigCplx (Fin 3)).d 0 (eSingle e02 1)) +
        x e21 • ((AmbDigCplx (Fin 3)).d 0 (eSingle e21 1))).ofLp (vertexCell 2) = _
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply]
    simp only [smul_eq_mul]
    rw [ambientDig_d_zero_apply, ambientDig_d_zero_apply, ambientDig_d_zero_apply]
    norm_num [Fin.ext_iff]; ring
  refine ⟨fun ⟨he, hd⟩ ↦ ?_, fun ⟨h10, h20, h12, heq⟩ ↦ ⟨fun e hm ↦ ?_, fun d hm ↦ ?_⟩⟩
  · have h0 : x e10 = 0 ∧ x e20 = 0 ∧ x e12 = 0 :=
      ⟨he e10 ((hnot e10).mpr (Or.inl rfl)), he e20 ((hnot e20).mpr (Or.inr (Or.inl rfl))),
        he e12 ((hnot e12).mpr (Or.inr (Or.inr rfl)))⟩
    have hv := hd (vertexCell 2) (by rw [ofFn_vertexCell]; decide)
    rw [hd2 h0] at hv; exact ⟨h0.1, h0.2.1, h0.2.2, sub_eq_zero.mp hv⟩
  · rcases (hnot e).mp hm with rfl | rfl | rfl; exacts [h10, h20, h12]
  · rcases fin3_dirEdge0_eq d with rfl | rfl | rfl
    exacts [absurd (by rw [ofFn_vertexCell]; decide) hm,
      absurd (by rw [ofFn_vertexCell]; decide) hm, by rw [hd2 ⟨h10, h20, h12⟩, heq, sub_self]]
/-- Explicit span `Ω_1(hyperdigraphEx1; ℝ) = span{(0, 1), (0, 2) + (2, 1)}`. -/
theorem hyperdigraphEx1_infSub_one_eq_span :
    DigInfSub hyperdigraphEx1 1 = Submodule.span ℝ
      {eSingle (dirPair 0 1 (by decide)) 1,
        eSingle (dirPair 0 2 (by decide)) 1 + eSingle (dirPair 2 1 (by decide)) 1} := by
  let e01 := dirPair (0 : Fin 3) 1 (by decide)
  let e02 := dirPair (0 : Fin 3) 2 (by decide)
  let e21 := dirPair (2 : Fin 3) 1 (by decide)
  apply le_antisymm
  · intro x hx; rcases (hyperdigraphEx1_chain_one_iff x).mp hx with ⟨h10, h20, h12, heq⟩
    have hx_eq : x = x e01 • eSingle e01 1 + x e02 • (eSingle e02 1 + eSingle e21 1) := by
      ext e; rcases fin3_dirEdge1_eq e with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [e01, e02, e21, h10, h20, h12, ← heq, PiLp.add_apply, PiLp.smul_apply]
    rw [hx_eq]; exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [e01])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [e02, e21])))
  · rw [Submodule.span_le]; rintro x (rfl | rfl) <;>
      · rw [SetLike.mem_coe, hyperdigraphEx1_chain_one_iff]; simp [PiLp.add_apply]
/-- `Ω_2(hyperdigraphEx1; ℝ) = ⊥`. -/
theorem hyperdigraphEx1_chain_two_eq_bot : DigInfSub hyperdigraphEx1 2 = ⊥ := by
  change DigInfSub (hyperdigraphOfSeqSet ex1DigSeqs) 2 = ⊥
  rw [hyperdigraphRealInfSubmodule_def,
    inf_two_eq_bot_of_012 ex1DigSeqs (by decide) (by decide) ℝ, Submodule.map_bot]
/-- In degrees `p ≥ 3`, `Ω_p(hyperdigraphEx1; ℝ) = ⊥`. -/
theorem hyperdigraphEx1_chain_ge_three_eq_bot (n : ℕ) :
    DigInfSub hyperdigraphEx1 (n + 3) = ⊥ := by
  change DigInfSub (hyperdigraphOfSeqSet ex1DigSeqs) (n + 3) = ⊥
  rw [hyperdigraphRealInfSubmodule_def,
    hyperdigraphInfSubmodule_eq_bot_of_empty _ ℝ
      (edgesInDegree_empty_of_len (k := 3) ex1DigSeqs (by decide) (by omega)), Submodule.map_bot]
/-- First orthonormal basis `{(0), (1)}` of `Ω_0(hyperdigraphEx1; ℝ)`. -/
def ex1DigBasis0 : OrthonormalBasis (Fin 2) ℝ ((DigCplx hyperdigraphEx1).chain 0) :=
  stdDigSubmoduleOrthonormalBasis hyperdigraphEx1 0 ![vertexCell 0, vertexCell 1]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [vertexCell_injective.eq_iff])
    (fun x ↦ (hyperdigraphEx1_chain_zero_iff x).trans ⟨fun h e he ↦ by
      rcases fin3_dirEdge0_eq e with rfl | rfl | rfl
      exacts [absurd ⟨0, rfl⟩ he, absurd ⟨1, rfl⟩ he, h],
      fun h ↦ h _ fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [vertexCell_injective.eq_iff] at hi⟩)
@[simp] theorem coe_ex1DigBasis0_apply (i : Fin 2) :
    ((ex1DigBasis0 i).1 : (AmbDigCplx (Fin 3)).chain 0) =
      match i with | 0 => eSingle (vertexCell 0) 1 | 1 => eSingle (vertexCell 1) 1 := by
  dsimp only [ex1DigBasis0]; rw [coe_stdDigSubmoduleOrthonormalBasis]; fin_cases i <;> rfl
private def ex1DigVec1Val : Fin 2 → (AmbDigCplx (Fin 3)).chain 1
  | 0 => eSingle (dirPair 0 1 (by decide)) 1
  | 1 => (1 / √2) • (eSingle (dirPair 0 2 (by decide)) 1 + eSingle (dirPair 2 1 (by decide)) 1)
private def ex1DigVec1 : Fin 2 → (DigCplx hyperdigraphEx1).chain 1
  | 0 => ⟨ex1DigVec1Val 0, (hyperdigraphEx1_chain_one_iff _).mpr (by simp [ex1DigVec1Val])⟩
  | 1 => ⟨ex1DigVec1Val 1, (hyperdigraphEx1_chain_one_iff _).mpr
      (by simp [ex1DigVec1Val, PiLp.smul_apply, PiLp.add_apply])⟩
/-- Orthonormal basis `{(0, 1), (1/√2)((0, 2) + (2, 1))}` of `Ω_1(hyperdigraphEx1; ℝ)`. -/
def ex1DigBasis1 : OrthonormalBasis (Fin 2) ℝ ((DigCplx hyperdigraphEx1).chain 1) := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h00 : ⟪ex1DigVec1 0, ex1DigVec1 0⟫_ℝ = 1 := by
    change ⟪ex1DigVec1Val 0, ex1DigVec1Val 0⟫_ℝ = 1; simp [ex1DigVec1Val]
  have h11 : ⟪ex1DigVec1 1, ex1DigVec1 1⟫_ℝ = 1 := by
    change ⟪ex1DigVec1Val 1, ex1DigVec1Val 1⟫_ℝ = 1
    simp only [ex1DigVec1Val, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_add_right, inner_euclidSingle, dirPair_inj, Fin.reduceEq]
    norm_num; field_simp; linarith [hsq]
  have h01 : ⟪ex1DigVec1 0, ex1DigVec1 1⟫_ℝ = 0 := by
    change ⟪ex1DigVec1Val 0, ex1DigVec1Val 1⟫_ℝ = 0
    simp [ex1DigVec1Val, real_inner_smul_right, inner_add_right]
  refine onb2OfOrthogonal ex1DigVec1 h00 h11 h01 fun x ↦
    ⟨x.1 (dirPair 0 1 (by decide)), √2 * x.1 (dirPair 0 2 (by decide)), Subtype.ext <| by
      ext e; rcases (hyperdigraphEx1_chain_one_iff x.1).mp x.2 with ⟨h10, h20, h12, heq⟩
      change x.1.ofLp e = (x.1 _ • ex1DigVec1Val 0 + (√2 * x.1 _) • ex1DigVec1Val 1).ofLp e
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      have hnz : √2 ≠ 0 := by positivity
      rcases fin3_dirEdge1_eq e with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Fin.isValue, ex1DigVec1Val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply, dirPair_inj, Fin.reduceEq, and_self, and_false, and_true, ↓reduceIte,
          mul_one, mul_zero, add_zero, zero_add, h10, h20, h12, ← heq, one_div] <;>
        field_simp⟩
@[simp] theorem coe_ex1DigBasis1_apply (i : Fin 2) :
    ((ex1DigBasis1 i).1 : (AmbDigCplx (Fin 3)).chain 1) =
      match i with
      | 0 => eSingle (dirPair 0 1 (by decide)) 1
      | 1 => (1 / √2) • (eSingle (dirPair 0 2 (by decide)) 1 +
          eSingle (dirPair 2 1 (by decide)) 1) := by
  have hm : ex1DigBasis1 i = ex1DigVec1 i := by
    dsimp only [ex1DigBasis1]; rw [onb2OfOrthogonal_apply]
  rw [hm]; fin_cases i <;> rfl
/-- Empty orthonormal basis of `Ω_2(hyperdigraphEx1; ℝ)`. -/
def ex1DigBasis2 : OrthonormalBasis (Fin 0) ℝ ((DigCplx hyperdigraphEx1).chain 2) :=
  emptyDigBasis hyperdigraphEx1 2 hyperdigraphEx1_chain_two_eq_bot
/-- Chain-space dimensions of `hyperdigraphEx1`: `2, 2, 0` and `0` for `p ≥ 3`. -/
theorem hyperdigraphEx1_finrank_chain :
    ∀ p : ℕ, Module.finrank ℝ ((DigCplx hyperdigraphEx1).chain p) =
      match p with | 0 => 2 | 1 => 2 | 2 => 0 | _ + 3 => 0
  | 0 => (Module.finrank_eq_card_basis ex1DigBasis0.toBasis).trans (Fintype.card_fin 2)
  | 1 => (Module.finrank_eq_card_basis ex1DigBasis1.toBasis).trans (Fintype.card_fin 2)
  | 2 => (Module.finrank_eq_card_basis ex1DigBasis2.toBasis).trans (Fintype.card_fin 0)
  | n + 3 => (Module.finrank_eq_card_basis
      (emptyDigBasis hyperdigraphEx1 (n + 3) (hyperdigraphEx1_chain_ge_three_eq_bot n)).toBasis
      ).trans (Fintype.card_fin 0)
private def ex1DigAltVec0Val : Fin 2 → (AmbDigCplx (Fin 3)).chain 0
  | 0 => (1 / √2) • (eSingle (vertexCell 0) 1 + eSingle (vertexCell 1) 1)
  | 1 => (1 / √2) • (eSingle (vertexCell 0) 1 - eSingle (vertexCell 1) 1)
private def ex1DigAltVec0 : Fin 2 → (DigCplx hyperdigraphEx1).chain 0
  | 0 => ⟨ex1DigAltVec0Val 0, (hyperdigraphEx1_chain_zero_iff _).mpr
      (by simp [ex1DigAltVec0Val, PiLp.smul_apply, PiLp.add_apply, vertexCell_injective.eq_iff])⟩
  | 1 => ⟨ex1DigAltVec0Val 1, (hyperdigraphEx1_chain_zero_iff _).mpr
      (by simp [ex1DigAltVec0Val, PiLp.smul_apply, PiLp.sub_apply, vertexCell_injective.eq_iff])⟩
/-- Second orthonormal basis `{((0)+(1))/√2, ((0)-(1))/√2}` of `Ω_0(hyperdigraphEx1; ℝ)`. -/
def ex1DigAltBasis0 : OrthonormalBasis (Fin 2) ℝ ((DigCplx hyperdigraphEx1).chain 0) := by
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); have hnz : √2 ≠ 0 := by positivity
  have hsqi : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, hsq]
  have h00 : ⟪ex1DigAltVec0 0, ex1DigAltVec0 0⟫_ℝ = 1 := by
    change ⟪ex1DigAltVec0Val 0, ex1DigAltVec0Val 0⟫_ℝ = 1
    simp only [ex1DigAltVec0Val, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_add_right, inner_euclidSingle, vertexCell_injective.eq_iff, Fin.reduceEq, ↓reduceIte]
    field_simp; linarith [hsq]
  have h11 : ⟪ex1DigAltVec0 1, ex1DigAltVec0 1⟫_ℝ = 1 := by
    change ⟪ex1DigAltVec0Val 1, ex1DigAltVec0Val 1⟫_ℝ = 1
    simp only [ex1DigAltVec0Val, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, inner_euclidSingle, vertexCell_injective.eq_iff, Fin.reduceEq, ↓reduceIte]
    field_simp; linarith [hsq]
  have h01 : ⟪ex1DigAltVec0 0, ex1DigAltVec0 1⟫_ℝ = 0 := by
    change ⟪ex1DigAltVec0Val 0, ex1DigAltVec0Val 1⟫_ℝ = 0
    simp only [ex1DigAltVec0Val, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_sub_right, inner_euclidSingle, vertexCell_injective.eq_iff, Fin.reduceEq, ↓reduceIte]
    ring
  refine onb2OfOrthogonal ex1DigAltVec0 h00 h11 h01 fun x ↦
    ⟨(x.1 (vertexCell 0) + x.1 (vertexCell 1)) / √2,
     (x.1 (vertexCell 0) - x.1 (vertexCell 1)) / √2, Subtype.ext <| by
      ext e; have h2 := (hyperdigraphEx1_chain_zero_iff x.1).mp x.2
      change x.1.ofLp e = (_ • ex1DigAltVec0Val 0 + _ • ex1DigAltVec0Val 1).ofLp e
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      rcases fin3_dirEdge0_eq e with rfl | rfl | rfl
      · simp only [ex1DigAltVec0Val, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, vertexCell_injective.eq_iff, Fin.reduceEq, ↓reduceIte, add_zero,
          sub_zero, mul_one, one_div]
        ring_nf; simp only [hsqi]; ring
      · simp only [ex1DigAltVec0Val, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul,
          PiLp.single_apply, vertexCell_injective.eq_iff, Fin.reduceEq, ↓reduceIte, zero_add,
          zero_sub, mul_one, one_div]
        ring_nf; simp only [hsqi]; ring
      · simp [ex1DigAltVec0Val, vertexCell_injective.eq_iff, h2]⟩
@[simp] theorem coe_ex1DigAltBasis0_apply (i : Fin 2) :
    ((ex1DigAltBasis0 i).1 : (AmbDigCplx (Fin 3)).chain 0) =
      match i with
      | 0 => (1 / √2) • (eSingle (vertexCell 0) 1 + eSingle (vertexCell 1) 1)
      | 1 => (1 / √2) • (eSingle (vertexCell 0) 1 - eSingle (vertexCell 1) 1) := by
  have h : ex1DigAltBasis0 i = ex1DigAltVec0 i := by
    dsimp only [ex1DigAltBasis0]; rw [onb2OfOrthogonal_apply]
  rw [h]; fin_cases i <;> rfl
/-- Explicit `2 × 2` boundary matrix `B_1` of `hyperdigraphEx1` in the first basis. -/
@[expose] def ex1DigBoundaryMatrix1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, 1; -(1 / √2), 1 / √2]
/-- Explicit `2 × 2` boundary matrix `B̃_1` of `hyperdigraphEx1` in the second basis. -/
@[expose] def ex1DigAltBoundaryMatrix1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -√2; 0, -1]
/-- `B_1` agrees with `leftBoundaryMatrix ((hyperdigraphHilbertComplex hyperdigraphEx1).d 0)`. -/
theorem leftBoundaryMatrix_hyperdigraphEx1_d_zero :
    leftBMat ((DigCplx hyperdigraphEx1).d 0) ex1DigBasis1 ex1DigBasis0 =
      ex1DigBoundaryMatrix1 := by
  ext i k; rw [AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbDigCplx (Fin 3)).d 0 (ex1DigBasis1 i).1, (ex1DigBasis0 k).1⟫_ℝ = _
  rw [coe_ex1DigBasis1_apply, coe_ex1DigBasis0_apply]
  fin_cases i <;> fin_cases k <;>
    (dsimp only; try rw [map_smul, map_add, real_inner_smul_left, inner_add_left]) <;>
    rw [ambientDig_d_zero_dirPair] <;> (try rw [ambientDig_d_zero_dirPair]) <;>
    simp [inner_sub_left, vertexCell_injective.eq_iff, ex1DigBoundaryMatrix1]
/-- `B̃_1` agrees with `leftBoundaryMatrix` of `d_0` in the rotated degree-`0` basis. -/
theorem leftBoundaryMatrix_hyperdigraphEx1_alt_d_zero :
    leftBMat ((DigCplx hyperdigraphEx1).d 0) ex1DigBasis1 ex1DigAltBasis0 =
      ex1DigAltBoundaryMatrix1 := by
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqi : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, hsq]
  have hmul : (√2)⁻¹ * 2 = √2 := by
    calc (√2)⁻¹ * 2 = (√2)⁻¹ * (√2 ^ 2) := by rw [hsq]
      _ = √2 := by field_simp [show √2 ≠ 0 by positivity]
  ext i k; rw [AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbDigCplx (Fin 3)).d 0 (ex1DigBasis1 i).1, (ex1DigAltBasis0 k).1⟫_ℝ = _
  rw [coe_ex1DigBasis1_apply, coe_ex1DigAltBasis0_apply]
  fin_cases i <;> fin_cases k <;>
    (dsimp only; try rw [map_smul, map_add, real_inner_smul_left, inner_add_left]) <;>
    rw [ambientDig_d_zero_dirPair] <;> (try rw [ambientDig_d_zero_dirPair]) <;>
    (simp only [real_inner_smul_right, inner_add_right, inner_sub_right, inner_sub_left,
       inner_euclidSingle, vertexCell_injective.eq_iff, ex1DigAltBoundaryMatrix1, Matrix.of_apply,
       Fin.isValue, Fin.reduceEq, ↓reduceIte, one_ne_zero, zero_ne_one, one_div]
     ring_nf; simp [hmul, hsqi])
/-- Explicit `2 × 2` matrix `L_0` of `hyperdigraphLaplacian hyperdigraphEx1 0`. -/
@[expose] def ex1DigLaplacianMatrix0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3 / 2, -(3 / 2); -(3 / 2), 3 / 2]
/-- Explicit `2 × 2` matrix `L_1` of `hyperdigraphLaplacian hyperdigraphEx1 1`. -/
@[expose] def ex1DigLaplacianMatrix1 : Matrix (Fin 2) (Fin 2) ℝ := !![2, √2; √2, 1]
/-- Explicit `2 × 2` matrix `L̃_0` of `hyperdigraphLaplacian hyperdigraphEx1 0` in the second
orthonormal basis. -/
@[expose] def ex1DigAltLaplacianMatrix0 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 3]
/-- First-basis matrix of `hyperdigraphLaplacian hyperdigraphEx1 0` is `ex1DigLaplacianMatrix0`.
-/
theorem toMatrix_hyperdigraphEx1_laplacian_zero :
    (digLap hyperdigraphEx1 0).toLinearMap.toMatrix ex1DigBasis0.toBasis ex1DigBasis0.toBasis =
      ex1DigLaplacianMatrix0 := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num); have hnz : √2 ≠ 0 := by positivity
  rw [toMatrix_hyperdigraphLaplacian_zero hyperdigraphEx1 ex1DigBasis0 ex1DigBasis1,
    leftBoundaryMatrix_hyperdigraphEx1_d_zero]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
    (simp [ex1DigBoundaryMatrix1, ex1DigLaplacianMatrix0]; field_simp; norm_num [hsq])
/-- Matrix of `hyperdigraphLaplacian hyperdigraphEx1 1` is `ex1DigLaplacianMatrix1`. -/
theorem toMatrix_hyperdigraphEx1_laplacian_one :
    (digLap hyperdigraphEx1 1).toLinearMap.toMatrix ex1DigBasis1.toBasis ex1DigBasis1.toBasis =
      ex1DigLaplacianMatrix1 := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num); have hnz : √2 ≠ 0 := by positivity
  rw [toMatrix_hyperdigraphLaplacian_succ hyperdigraphEx1 0 ex1DigBasis0 ex1DigBasis1 ex1DigBasis2,
    leftBoundaryMatrix_hyperdigraphEx1_d_zero]
  have hz : leftBMat ((DigCplx hyperdigraphEx1).d 1) ex1DigBasis2 ex1DigBasis1 = 0 := by
    ext i; exact Fin.elim0 i
  rw [hz, Matrix.transpose_zero, Matrix.mul_zero, zero_add]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
    first | (simp [ex1DigBoundaryMatrix1, ex1DigLaplacianMatrix1]; norm_num; done)
          | (simp [ex1DigBoundaryMatrix1, ex1DigLaplacianMatrix1]; field_simp; linarith [hsq])
/-- Second-basis matrix of `hyperdigraphLaplacian hyperdigraphEx1 0` is `!![0, 0; 0, 3]`, and
`B̃_1 * B̃_1ᵀ` equals `L_1`. -/
theorem toMatrix_hyperdigraphEx1_alt_laplacian_zero :
    (digLap hyperdigraphEx1 0).toLinearMap.toMatrix
        ex1DigAltBasis0.toBasis ex1DigAltBasis0.toBasis = ex1DigAltLaplacianMatrix0 ∧
      ex1DigAltBoundaryMatrix1 * ex1DigAltBoundaryMatrix1ᵀ = ex1DigLaplacianMatrix1 := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [toMatrix_hyperdigraphLaplacian_zero hyperdigraphEx1 ex1DigAltBasis0 ex1DigBasis1,
      leftBoundaryMatrix_hyperdigraphEx1_alt_d_zero]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
      first | (simp [ex1DigAltBoundaryMatrix1, ex1DigAltLaplacianMatrix0]; done)
            | (simp [ex1DigAltBoundaryMatrix1, ex1DigAltLaplacianMatrix0]; linarith [hsq])
  · ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
      simp [ex1DigAltBoundaryMatrix1, ex1DigLaplacianMatrix1]
/-- `ex1DigLaplacianMatrix0` is Hermitian. -/
theorem isHermitian_ex1DigLaplacianMatrix0 : ex1DigLaplacianMatrix0.IsHermitian :=
  toMatrix_hyperdigraphEx1_laplacian_zero ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 0 ex1DigBasis0
/-- `ex1DigLaplacianMatrix1` is Hermitian. -/
theorem isHermitian_ex1DigLaplacianMatrix1 : ex1DigLaplacianMatrix1.IsHermitian :=
  toMatrix_hyperdigraphEx1_laplacian_one ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 1 ex1DigBasis1
/-- `ex1DigAltLaplacianMatrix0` is Hermitian. -/
theorem isHermitian_ex1DigAltLaplacianMatrix0 : ex1DigAltLaplacianMatrix0.IsHermitian :=
  toMatrix_hyperdigraphEx1_alt_laplacian_zero.1 ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 0 ex1DigAltBasis0
/-- Degree-`0` Laplacian spectrum `{0, 3}` (for both `L_0` and `L̃_0`) and `β_0 = 1`. -/
theorem hyperdigraphEx1_spectrum_zero :
    (∀ i, isHermitian_ex1DigLaplacianMatrix0.eigenvalues₀ i =
        ![3, 0] (Fin.cast (Fintype.card_fin 2) i)) ∧
      (∀ i, isHermitian_ex1DigAltLaplacianMatrix0.eigenvalues₀ i =
        ![3, 0] (Fin.cast (Fintype.card_fin 2) i)) ∧
      (∀ k, ascEig (digLap hyperdigraphEx1 0) (isSymDigLap hyperdigraphEx1 0) k =
        ![0, 3] (Fin.cast (hyperdigraphEx1_finrank_chain 0) k)) ∧
      (hyperdigraphBetti hyperdigraphEx1 ℝ 0 = 1 ∧
        (DigCplx hyperdigraphEx1).bettiNumber 0 = 1) := by
  have hs1 := digSpectral_betti_of_orthogonal_eigs hyperdigraphEx1 0 2 ex1DigBasis0
    toMatrix_hyperdigraphEx1_laplacian_zero isHermitian_ex1DigLaplacianMatrix0 ![![1, -1], ![1, 1]]
    (fun i ↦ by fin_cases i <;> exact finVec_ne_zero (k := 0) (by norm_num))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | omega | simp [dotProduct, Fin.sum_univ_two])
    (μd := ![3, 0]) (μa := ![0, 3])
    (antitone_finSucc fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by
      ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> fin_cases k <;>
        first | (simp [ex1DigLaplacianMatrix0]; done) | (simp [ex1DigLaplacianMatrix0]; linarith))
    1 (by rw [show (Finset.univ.filter fun i : Fin 2 ↦ (![0, 3] : Fin 2 → ℝ) i = 0) = {0} from by
      ext i; fin_cases i <;> simp, Finset.card_singleton])
  have hs2 := digSpectral_betti_of_orthogonal_eigs hyperdigraphEx1 0 2 ex1DigAltBasis0
    toMatrix_hyperdigraphEx1_alt_laplacian_zero.1 isHermitian_ex1DigAltLaplacianMatrix0
    ![![0, 1], ![1, 0]]
    (fun i ↦ by fin_cases i; exacts [finVec_ne_zero (k := 1) (by norm_num),
      finVec_ne_zero (k := 0) (by norm_num)])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | omega | simp [dotProduct, Fin.sum_univ_two])
    (μd := ![3, 0]) (μa := ![0, 3])
    (antitone_finSucc fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by ext k; fin_cases i <;> fin_cases k <;>
      simp [ex1DigAltLaplacianMatrix0, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    1 (by rw [show (Finset.univ.filter fun i : Fin 2 ↦ (![0, 3] : Fin 2 → ℝ) i = 0) = {0} from by
      ext i; fin_cases i <;> simp, Finset.card_singleton])
  exact ⟨hs1.1, hs2.1, hs1.2.1, hs1.2.2⟩
/-- Degree-`1` Laplacian spectrum `{0, 3}` and `β_1 = 1` of `hyperdigraphEx1`. -/
theorem hyperdigraphEx1_spectrum_one :
    (∀ i, isHermitian_ex1DigLaplacianMatrix1.eigenvalues₀ i =
        ![3, 0] (Fin.cast (Fintype.card_fin 2) i)) ∧
      (∀ k, ascEig (digLap hyperdigraphEx1 1) (isSymDigLap hyperdigraphEx1 1) k =
        ![0, 3] (Fin.cast (hyperdigraphEx1_finrank_chain 1) k)) ∧
      (hyperdigraphBetti hyperdigraphEx1 ℝ 1 = 1 ∧
        (DigCplx hyperdigraphEx1).bettiNumber 1 = 1) := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  exact digSpectral_betti_of_orthogonal_eigs hyperdigraphEx1 1 2 ex1DigBasis1
    toMatrix_hyperdigraphEx1_laplacian_one isHermitian_ex1DigLaplacianMatrix1 ![![√2, 1], ![1, -√2]]
    (fun i ↦ by fin_cases i; exacts [finVec_ne_zero (k := 1) (by norm_num),
      finVec_ne_zero (k := 0) (by norm_num)])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | omega | simp [dotProduct, Fin.sum_univ_two])
    (μd := ![3, 0]) (μa := ![0, 3])
    (antitone_finSucc fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by
      ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> fin_cases k <;>
        first | (simp [ex1DigLaplacianMatrix1]; done)
              | (simp [ex1DigLaplacianMatrix1]; linarith [hsq]))
    1 (by rw [show (Finset.univ.filter fun i : Fin 2 ↦ (![0, 3] : Fin 2 → ℝ) i = 0) = {0} from by
      ext i; fin_cases i <;> simp, Finset.card_singleton])
/-- Rank of the boundary operator `d_0` (matrix `B_1`) on `hyperdigraphEx1` is `1`. -/
theorem finrank_range_hyperdigraphEx1_d_zero :
    Module.finrank ℝ (LinearMap.range ((DigCplx hyperdigraphEx1).d 0).toLinearMap) = 1 := by
  have hker : Module.finrank ℝ (LinearMap.ker ((DigCplx hyperdigraphEx1).d 0).toLinearMap) = 1 := by
    have hkeq : LinearMap.ker (digLap hyperdigraphEx1 1).toLinearMap =
        LinearMap.ker ((DigCplx hyperdigraphEx1).d 0).toLinearMap := by
      rw [ker_hyperdigraphLaplacian_eq_inf_ker,
        AlgebraicTopology.FiniteHilbertComplex.outBoundary_succ]
      have htop : LinearMap.ker (ContinuousLinearMap.adjoint
          ((DigCplx hyperdigraphEx1).d 1)).toLinearMap = ⊤ := by
        rw [eq_top_iff]; intro x _; rw [LinearMap.mem_ker]
        have : Subsingleton ((DigCplx hyperdigraphEx1).chain 2) :=
          (Module.finrank_eq_zero_iff_of_free ℝ _).mp (hyperdigraphEx1_finrank_chain 2)
        exact Subsingleton.elim _ _
      rw [htop, inf_top_eq]
    rw [← hkeq, finrank_ker_hyperdigraphLaplacian_eq_betti, hyperdigraphEx1_spectrum_one.2.2.1]
  have hrn := LinearMap.finrank_range_add_finrank_ker ((DigCplx hyperdigraphEx1).d 0).toLinearMap
  rw [hker, hyperdigraphEx1_finrank_chain 1] at hrn; exact Nat.add_right_cancel hrn
/-- Betti numbers of `hyperdigraphEx1` across all degrees `p : ℕ`. -/
theorem hyperdigraphEx1_betti (p : ℕ) :
    hyperdigraphBetti hyperdigraphEx1 ℝ p = if p = 0 ∨ p = 1 then 1 else 0 := by
  rcases p with _ | _ | _ | n
  · simpa using hyperdigraphEx1_spectrum_zero.2.2.2.1
  · simpa using hyperdigraphEx1_spectrum_one.2.2.1
  · simp only [show ¬(2 = 0 ∨ 2 = 1) by decide, ite_false]
    have : Subsingleton (HyperdigraphEmbeddedHomology hyperdigraphEx1 ℝ 2) :=
      subsingleton_infHomology_of_bot _ (seqBoundary (Fin 3) ℝ)
        (seqBoundary_comp_seqBoundary (Fin 3) ℝ)
        (inf_two_eq_bot_of_012 ex1DigSeqs (by decide) (by decide) ℝ)
    exact Module.finrank_zero_of_subsingleton
  · simp only [show ¬(n + 3 = 0 ∨ n + 3 = 1) by omega, ite_false]
    have : Subsingleton (HyperdigraphEmbeddedHomology hyperdigraphEx1 ℝ (n + 3)) :=
      subsingleton_infHomology_of_bot _ (seqBoundary (Fin 3) ℝ)
        (seqBoundary_comp_seqBoundary (Fin 3) ℝ)
        (hyperdigraphInfSubmodule_eq_bot_of_empty hyperdigraphEx1 ℝ
          (edgesInDegree_empty_of_len (k := 3) ex1DigSeqs (by decide) (by omega)))
    exact Module.finrank_zero_of_subsingleton
end HyperdigraphExample1

/-! ### 5. Six-vertex hyperdigraph Laplacian example (`example:hyperdigraph2`, L862–953) -/

section HyperdigraphExample2
/-- Directed hyperedge sequence list of `hyperdigraphEx2` on `Fin 6`. -/
@[expose] def ex2DigSeqs : Finset (List (Fin 6)) :=
  {[1], [2], [3], [4], [5],
   [0, 1], [1, 2], [2, 1], [2, 3], [2, 4], [2, 5], [3, 4], [4, 1],
   [0, 1, 2], [0, 5, 1], [2, 3, 4], [2, 4, 1]}
/-- Six-vertex hyperdigraph from `example:hyperdigraph2` (`Fin 6`). -/
def hyperdigraphEx2 : Hyperdigraph (Fin 6) := hyperdigraphOfSeqSet ex2DigSeqs

/-- Basis vertex labels of `Ω_0(hyperdigraphEx2; ℝ)`. -/
@[expose] def ex2DigInf0Verts : Fin 5 → Fin 6 := ![1, 2, 3, 4, 5]
/-- Basis directed `1`-hyperedge pairs of `Ω_1(hyperdigraphEx2; ℝ)`. -/
@[expose] def ex2DigInf1Pairs : Fin 7 → Fin 6 × Fin 6 :=
  ![(1, 2), (2, 1), (2, 3), (2, 4), (2, 5), (3, 4), (4, 1)]
/-- Basis directed `2`-hyperedge triples of `Ω_2(hyperdigraphEx2; ℝ)`. -/
@[expose] def ex2DigInf2Triples : Fin 2 → Fin 6 × Fin 6 × Fin 6 := ![(2, 3, 4), (2, 4, 1)]
/-- Basis directed `0`-hyperedges `(1), (2), (3), (4), (5)` of `Ω_0(hyperdigraphEx2; ℝ)`. -/
@[expose] def ex2DigInf0Cells : Fin 5 → DirectedHyperedge (Fin 6) 0 := fun i ↦
  vertexCell (ex2DigInf0Verts i)
/-- Basis directed `1`-hyperedges of `Ω_1(hyperdigraphEx2; ℝ)`. -/
@[expose] def ex2DigInf1Cells : Fin 7 → DirectedHyperedge (Fin 6) 1 := fun i ↦
  dirPair (ex2DigInf1Pairs i).1 (ex2DigInf1Pairs i).2 (by fin_cases i <;> decide)
/-- Basis directed `2`-hyperedges `{(2, 3, 4), (2, 4, 1)}` of `Ω_2(hyperdigraphEx2; ℝ)`. -/
@[expose] def ex2DigInf2Cells : Fin 2 → DirectedHyperedge (Fin 6) 2 := fun i ↦
  dirTriple (ex2DigInf2Triples i).1 (ex2DigInf2Triples i).2.1 (ex2DigInf2Triples i).2.2
    (by fin_cases i <;> decide)
private theorem ex2DigInf0Cells_inj : ∀ i j, ex2DigInf0Cells i = ex2DigInf0Cells j → i = j := by
  intro i j h; have hs := congrArg (fun e ↦ List.ofFn (permCellEquivEmbedding (Fin 6) 0 e)) h
  dsimp only [ex2DigInf0Cells] at hs; rw [ofFn_vertexCell, ofFn_vertexCell] at hs
  clear h; revert i j hs; decide
private theorem ex2DigInf1Cells_inj : ∀ i j, ex2DigInf1Cells i = ex2DigInf1Cells j → i = j := by
  intro i j h; have hs := congrArg (fun e ↦ List.ofFn (permCellEquivEmbedding (Fin 6) 1 e)) h
  dsimp only [ex2DigInf1Cells] at hs; rw [ofFn_dirPair, ofFn_dirPair] at hs
  clear h; revert i j hs; decide
private theorem ex2DigInf2Cells_inj : ∀ i j, ex2DigInf2Cells i = ex2DigInf2Cells j → i = j := by
  intro i j h; have hs := congrArg (fun e ↦ List.ofFn (permCellEquivEmbedding (Fin 6) 2 e)) h
  dsimp only [ex2DigInf2Cells] at hs; rw [ofFn_dirTriple, ofFn_dirTriple] at hs
  clear h; revert i j hs; decide
private theorem ex2Dig_seq1_range (e : DirectedHyperedge (Fin 6) 1) :
    List.ofFn (permCellEquivEmbedding (Fin 6) 1 e) ∈
        ({[1, 2], [2, 1], [2, 3], [2, 4], [2, 5], [3, 4], [4, 1]} : Finset (List (Fin 6))) ↔
      e ∈ Set.range ex2DigInf1Cells := by
  rcases eq_dirPair_ex e with ⟨a, b, hab, rfl⟩
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · rw [ofFn_dirPair] at h
    have hm : ∃ i : Fin 7, ex2DigInf1Pairs i = (a, b) := by
      revert h; fin_cases a <;> fin_cases b <;> decide
    obtain ⟨i, hi⟩ := hm
    refine ⟨i, (dirPair_inj.mpr ⟨congrArg Prod.fst hi, congrArg Prod.snd hi⟩)⟩
  · rw [← hi]; dsimp only [ex2DigInf1Cells]; rw [ofFn_dirPair]; fin_cases i <;> decide
private theorem ex2Dig_seq2_range (e : DirectedHyperedge (Fin 6) 2) :
    List.ofFn (permCellEquivEmbedding (Fin 6) 2 e) ∈
        ({[2, 3, 4], [2, 4, 1]} : Finset (List (Fin 6))) ↔ e ∈ Set.range ex2DigInf2Cells := by
  rcases eq_dirTriple_ex e with ⟨a, b, c, habc, rfl⟩
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · rw [ofFn_dirTriple] at h
    have hm : ∃ i : Fin 2, ex2DigInf2Triples i = (a, b, c) := by
      revert h; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    obtain ⟨i, hi⟩ := hm
    refine ⟨i, (dirTriple_inj.mpr
      ⟨congrArg Prod.fst hi, congrArg (fun p ↦ p.2.1) hi, congrArg (fun p ↦ p.2.2) hi⟩)⟩
  · rw [← hi]; dsimp only [ex2DigInf2Cells]; rw [ofFn_dirTriple]; fin_cases i <;> decide

/-- Characterization of `Ω_0(hyperdigraphEx2; ℝ)`: `(0)` vanishes. -/
theorem hyperdigraphEx2_chain_zero_iff (x : (AmbDigCplx (Fin 6)).chain 0) :
    x ∈ DigInfSub hyperdigraphEx2 0 ↔ ∀ e ∉ Set.range ex2DigInf0Cells, x e = 0 := by
  change x ∈ DigInfSub (hyperdigraphOfSeqSet ex2DigSeqs) 0 ↔ _; rw [mem_digInfSub_zero_iff]
  have hmem (e : DirectedHyperedge (Fin 6) 0) :
      List.ofFn (permCellEquivEmbedding (Fin 6) 0 e) ∈ ex2DigSeqs ↔
        e ∈ Set.range ex2DigInf0Cells := by
    rw [eq_vertexCell e, ofFn_vertexCell]
    generalize permCellEquivEmbedding (Fin 6) 0 e 0 = v
    fin_cases v
    · exact ⟨fun h ↦ False.elim ((by decide : [0] ∉ ex2DigSeqs) h),
        fun ⟨i, hi⟩ ↦ by fin_cases i <;> exact absurd (vertexCell_injective hi) (by decide)⟩
    · exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ by decide⟩
    · exact ⟨fun _ ↦ ⟨1, rfl⟩, fun _ ↦ by decide⟩
    · exact ⟨fun _ ↦ ⟨2, rfl⟩, fun _ ↦ by decide⟩
    · exact ⟨fun _ ↦ ⟨3, rfl⟩, fun _ ↦ by decide⟩
    · exact ⟨fun _ ↦ ⟨4, rfl⟩, fun _ ↦ by decide⟩
  exact ⟨fun h e he ↦ h e (mt (hmem e).mp he), fun h e he ↦ h e (mt (hmem e).mpr he)⟩
/-- Characterization of `Ω_1(hyperdigraphEx2; ℝ)`: `(0, 1)` drops out, dimension `7`. -/
theorem hyperdigraphEx2_chain_one_iff (x : (AmbDigCplx (Fin 6)).chain 1) :
    x ∈ DigInfSub hyperdigraphEx2 1 ↔ ∀ e ∉ Set.range ex2DigInf1Cells, x e = 0 := by
  change x ∈ DigInfSub (hyperdigraphOfSeqSet ex2DigSeqs) 1 ↔ _
  let S1 : Finset (List (Fin 6)) := {[1, 2], [2, 1], [2, 3], [2, 4], [2, 5], [3, 4], [4, 1]}
  let e01 := dirPair (0 : Fin 6) 1 (by decide)
  have hmem1 : ∀ l ∈ ex2DigSeqs, l.length = 2 → l = [0, 1] ∨ l ∈ S1 := by decide
  refine ⟨fun hx e he ↦ ?_, fun hx ↦ mem_digInfSub_of_faces ex2DigInf1Cells ex2DigInf1Cells_inj
    (fun i ↦ by fin_cases i <;> (dsimp only [ex2DigInf1Cells]; rw [ofFn_dirPair]; decide))
    (fun i j ↦ by
      rw [eq_vertexCell (seqFace 0 j _), ofFn_vertexCell, permCellEquivEmbedding_seqFace,
        Function.Embedding.trans_apply, Fin.succAboveEmb_apply]
      fin_cases i <;> fin_cases j <;>
        (dsimp only [ex2DigInf1Cells]; rw [permCell_dirPair]; decide)) hx⟩
  by_cases heE : List.ofFn (permCellEquivEmbedding (Fin 6) 1 e) ∈ ex2DigSeqs
  · have h01 : e = e01 := dirPair_eq_of_ofFn (by decide)
      ((hmem1 _ heE (by simp)).resolve_right fun hS ↦ he ((ex2Dig_seq1_range e).mp hS))
    rw [h01]; refine dirCoord_eq_zero_of_unique_coboundary hx e01 (vertexCell 0)
      (by rw [ofFn_vertexCell]; decide) (fun e' he'E ⟨j, hj⟩ ↦ ?_) ?_
    · refine dirPair_eq_of_ofFn (by decide)
        ((hmem1 _ he'E (by simp)).resolve_right fun hS ↦ ?_)
      have hjv : permCellEquivEmbedding (Fin 6) 1 e' (j.succAbove 0) = 0 := by
        have hc := congrArg (fun d ↦ permCellEquivEmbedding (Fin 6) 0 d 0) hj
        rwa [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply,
          Fin.succAboveEmb_apply, permCellEquivEmbedding_vertexCell] at hc
      have hmem0 : (0 : Fin 6) ∈ List.ofFn (permCellEquivEmbedding (Fin 6) 1 e') :=
        hjv ▸ List.mem_ofFn.mpr ⟨j.succAbove 0, rfl⟩
      exact (by decide : ∀ l ∈ S1, (0 : Fin 6) ∉ l) _ hS hmem0
    · rw [ambientDig_d_zero_apply]; norm_num [Fin.ext_iff]
  · exact ((mem_digInfSub_succ_iff ex2DigSeqs 0 x).mp hx).1 e heE
/-- In `hyperdigraphEx2`, `(0, 1)` drops out of `Ω_1(hyperdigraphEx2; ℝ)`. -/
theorem hyperdigraphEx2_chain_one_drop (x : (AmbDigCplx (Fin 6)).chain 1)
    (hx : x ∈ DigInfSub hyperdigraphEx2 1) : x (dirPair 0 1 (by decide)) = 0 :=
  (hyperdigraphEx2_chain_one_iff x).mp hx _ fun h ↦ by
    have hs := (ex2Dig_seq1_range _).mpr h; rw [ofFn_dirPair] at hs; revert hs; decide
/-- Characterization of `Ω_2(hyperdigraphEx2; ℝ)`: `(0, 1, 2)` and `(0, 5, 1)` drop out. -/
theorem hyperdigraphEx2_chain_two_iff (x : (AmbDigCplx (Fin 6)).chain 2) :
    x ∈ DigInfSub hyperdigraphEx2 2 ↔ ∀ e ∉ Set.range ex2DigInf2Cells, x e = 0 := by
  change x ∈ DigInfSub (hyperdigraphOfSeqSet ex2DigSeqs) 2 ↔ _
  let S2 : Finset (List (Fin 6)) := {[2, 3, 4], [2, 4, 1]}
  let e012 := dirTriple (0 : Fin 6) 1 2 (by decide)
  let e051 := dirTriple (0 : Fin 6) 5 1 (by decide)
  have hmem2 : ∀ l ∈ ex2DigSeqs, l.length = 3 →
      l = [0, 1, 2] ∨ l = [0, 5, 1] ∨ l ∈ S2 := by decide
  have hseq_sub (e : DirectedHyperedge (Fin 6) 2) (j : Fin 3) {u v : Fin 6} (huv : u ≠ v)
      (hj : seqFace 1 j e = dirPair u v huv) :
      u ∈ List.ofFn (permCellEquivEmbedding (Fin 6) 2 e) ∧
        v ∈ List.ofFn (permCellEquivEmbedding (Fin 6) 2 e) := by
    have h0 := congrArg (fun d ↦ permCellEquivEmbedding (Fin 6) 1 d 0) hj
    have h1 := congrArg (fun d ↦ permCellEquivEmbedding (Fin 6) 1 d 1) hj
    rw [permCellEquivEmbedding_seqFace, Function.Embedding.trans_apply, Fin.succAboveEmb_apply,
      permCell_dirPair] at h0 h1
    exact ⟨List.mem_ofFn.mpr ⟨_, h0⟩, List.mem_ofFn.mpr ⟨_, h1⟩⟩
  refine ⟨fun hx e he ↦ ?_, fun hx ↦ mem_digInfSub_of_faces ex2DigInf2Cells ex2DigInf2Cells_inj
    (fun i ↦ by fin_cases i <;> (dsimp only [ex2DigInf2Cells]; rw [ofFn_dirTriple]; decide))
    (fun i j ↦ by
      rw [eq_dirPair (seqFace 1 j _), ofFn_dirPair, permCellEquivEmbedding_seqFace,
        Function.Embedding.trans_apply, Function.Embedding.trans_apply, Fin.succAboveEmb_apply,
        Fin.succAboveEmb_apply]
      fin_cases i <;> fin_cases j <;>
        (dsimp only [ex2DigInf2Cells]; simp only [Nat.reduceAdd, permCell_dirTriple]; decide))
    hx⟩
  by_cases heE : List.ofFn (permCellEquivEmbedding (Fin 6) 2 e) ∈ ex2DigSeqs
  · rcases hmem2 _ heE (by simp) with h012 | h051 | hS
    · rw [dirTriple_eq_of_ofFn (by decide) h012]
      refine dirCoord_eq_zero_of_unique_coboundary hx e012 (dirPair 0 2 (by decide))
        (by rw [ofFn_dirPair]; decide) ?_ ?_
      · rintro e' he'E ⟨j, hj⟩; obtain ⟨hu, hv⟩ := hseq_sub e' j (by decide) hj
        refine dirTriple_eq_of_ofFn (by decide)
          ((by decide : ∀ l ∈ ex2DigSeqs, l.length = 3 → (0 : Fin 6) ∈ l → (2 : Fin 6) ∈ l →
            l = [0, 1, 2]) _ he'E (by simp) hu hv)
      · rw [ambientDig_d_one_apply]; simp [Fin.ext_iff]
    · rw [dirTriple_eq_of_ofFn (by decide) h051]
      refine dirCoord_eq_zero_of_unique_coboundary hx e051 (dirPair 5 1 (by decide))
        (by rw [ofFn_dirPair]; decide) ?_ ?_
      · rintro e' he'E ⟨j, hj⟩; obtain ⟨hu, hv⟩ := hseq_sub e' j (by decide) hj
        refine dirTriple_eq_of_ofFn (by decide)
          ((by decide : ∀ l ∈ ex2DigSeqs, l.length = 3 → (5 : Fin 6) ∈ l → (1 : Fin 6) ∈ l →
            l = [0, 5, 1]) _ he'E (by simp) hu hv)
      · rw [ambientDig_d_one_apply]; simp [Fin.ext_iff]
    · exact absurd ((ex2Dig_seq2_range e).mp hS) he
  · exact ((mem_digInfSub_succ_iff ex2DigSeqs 1 x).mp hx).1 e heE
/-- In `hyperdigraphEx2`, `(0, 1, 2)` and `(0, 5, 1)` drop out of `Ω_2(hyperdigraphEx2; ℝ)`. -/
theorem hyperdigraphEx2_chain_two_drop (x : (AmbDigCplx (Fin 6)).chain 2)
    (hx : x ∈ DigInfSub hyperdigraphEx2 2) :
    x (dirTriple 0 1 2 (by decide)) = 0 ∧ x (dirTriple 0 5 1 (by decide)) = 0 := by
  have hc := (hyperdigraphEx2_chain_two_iff x).mp hx
  exact ⟨hc _ fun h ↦ by
      have hs := (ex2Dig_seq2_range _).mpr h; rw [ofFn_dirTriple] at hs; revert hs; decide,
    hc _ fun h ↦ by
      have hs := (ex2Dig_seq2_range _).mpr h; rw [ofFn_dirTriple] at hs; revert hs; decide⟩
/-- In degrees `p ≥ 3`, `Ω_p(hyperdigraphEx2; ℝ) = ⊥`. -/
theorem hyperdigraphEx2_chain_ge_three_eq_bot (n : ℕ) :
    DigInfSub hyperdigraphEx2 (n + 3) = ⊥ := by
  change DigInfSub (hyperdigraphOfSeqSet ex2DigSeqs) (n + 3) = ⊥
  rw [hyperdigraphRealInfSubmodule_def,
    hyperdigraphInfSubmodule_eq_bot_of_empty _ ℝ
      (edgesInDegree_empty_of_len (k := 3) ex2DigSeqs (by decide) (by omega)), Submodule.map_bot]

/-- Orthonormal basis `{(1), (2), (3), (4), (5)}` of `Ω_0(hyperdigraphEx2; ℝ)`. -/
def ex2DigBasis0 : OrthonormalBasis (Fin 5) ℝ ((DigCplx hyperdigraphEx2).chain 0) :=
  stdDigSubmoduleOrthonormalBasis hyperdigraphEx2 0 ex2DigInf0Cells ex2DigInf0Cells_inj
    hyperdigraphEx2_chain_zero_iff
/-- Orthonormal basis `{(1,2), (2,1), (2,3), (2,4), (2,5), (3,4), (4,1)}` of `Ω_1`. -/
def ex2DigBasis1 : OrthonormalBasis (Fin 7) ℝ ((DigCplx hyperdigraphEx2).chain 1) :=
  stdDigSubmoduleOrthonormalBasis hyperdigraphEx2 1 ex2DigInf1Cells ex2DigInf1Cells_inj
    hyperdigraphEx2_chain_one_iff
/-- Orthonormal basis `{(2,3,4), (2,4,1)}` of `Ω_2(hyperdigraphEx2; ℝ)`. -/
def ex2DigBasis2 : OrthonormalBasis (Fin 2) ℝ ((DigCplx hyperdigraphEx2).chain 2) :=
  stdDigSubmoduleOrthonormalBasis hyperdigraphEx2 2 ex2DigInf2Cells ex2DigInf2Cells_inj
    hyperdigraphEx2_chain_two_iff
@[simp] theorem coe_ex2DigBasis0_apply (i : Fin 5) :
    ((ex2DigBasis0 i).1 : (AmbDigCplx (Fin 6)).chain 0) = eSingle (ex2DigInf0Cells i) 1 := by
  dsimp only [ex2DigBasis0]; rw [coe_stdDigSubmoduleOrthonormalBasis]
@[simp] theorem coe_ex2DigBasis1_apply (i : Fin 7) :
    ((ex2DigBasis1 i).1 : (AmbDigCplx (Fin 6)).chain 1) = eSingle (ex2DigInf1Cells i) 1 := by
  dsimp only [ex2DigBasis1]; rw [coe_stdDigSubmoduleOrthonormalBasis]
@[simp] theorem coe_ex2DigBasis2_apply (i : Fin 2) :
    ((ex2DigBasis2 i).1 : (AmbDigCplx (Fin 6)).chain 2) = eSingle (ex2DigInf2Cells i) 1 := by
  dsimp only [ex2DigBasis2]; rw [coe_stdDigSubmoduleOrthonormalBasis]
/-- Chain-space dimensions of `hyperdigraphEx2`: `5, 7, 2` and `0` for `p ≥ 3`. -/
theorem hyperdigraphEx2_finrank_chain :
    ∀ p : ℕ, Module.finrank ℝ ((DigCplx hyperdigraphEx2).chain p) =
      match p with | 0 => 5 | 1 => 7 | 2 => 2 | _ + 3 => 0
  | 0 => (Module.finrank_eq_card_basis ex2DigBasis0.toBasis).trans (Fintype.card_fin 5)
  | 1 => (Module.finrank_eq_card_basis ex2DigBasis1.toBasis).trans (Fintype.card_fin 7)
  | 2 => (Module.finrank_eq_card_basis ex2DigBasis2.toBasis).trans (Fintype.card_fin 2)
  | n + 3 => (Module.finrank_eq_card_basis
      (emptyDigBasis hyperdigraphEx2 (n + 3) (hyperdigraphEx2_chain_ge_three_eq_bot n)).toBasis
      ).trans (Fintype.card_fin 0)

/-- Repaired `7 × 5` integer boundary matrix `B_1` (with `(2, 1)` row `![1, -1, 0, 0, 0]`). -/
@[expose] def ex2DigB1Int : Matrix (Fin 7) (Fin 5) ℤ :=
  !![-1, 1, 0, 0, 0; 1, -1, 0, 0, 0; 0, -1, 1, 0, 0; 0, -1, 0, 1, 0;
     0, -1, 0, 0, 1; 0, 0, -1, 1, 0; 1, 0, 0, -1, 0]
/-- Repaired `7 × 5` boundary matrix `B_1` of `hyperdigraphEx2`. -/
@[expose] def ex2DigBoundaryMatrix1 : Matrix (Fin 7) (Fin 5) ℝ :=
  ex2DigB1Int.map (Int.castRingHom ℝ)
/-- Exact `2 × 7` integer boundary matrix `B_2`. -/
@[expose] def ex2DigB2Int : Matrix (Fin 2) (Fin 7) ℤ :=
  !![0, 0, 1, -1, 0, 1, 0; 0, -1, 0, 1, 0, 0, 1]
/-- Exact `2 × 7` boundary matrix `B_2` of `hyperdigraphEx2`. -/
@[expose] def ex2DigBoundaryMatrix2 : Matrix (Fin 2) (Fin 7) ℝ :=
  ex2DigB2Int.map (Int.castRingHom ℝ)
/-- `B_1` agrees with `leftBoundaryMatrix ((hyperdigraphHilbertComplex hyperdigraphEx2).d 0)`. -/
theorem leftBoundaryMatrix_hyperdigraphEx2_d_zero :
    leftBMat ((DigCplx hyperdigraphEx2).d 0) ex2DigBasis1 ex2DigBasis0 =
      ex2DigBoundaryMatrix1 := by
  have hentry : ∀ (i : Fin 7) (k : Fin 5),
      (if (ex2DigInf1Pairs i).2 = ex2DigInf0Verts k then (1 : ℤ) else 0) -
        (if (ex2DigInf1Pairs i).1 = ex2DigInf0Verts k then 1 else 0) = ex2DigB1Int i k := by
    intro i k; fin_cases i <;> fin_cases k <;> decide
  ext i k; rw [AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbDigCplx (Fin 6)).d 0 (ex2DigBasis1 i).1, (ex2DigBasis0 k).1⟫_ℝ = _
  rw [coe_ex2DigBasis1_apply, coe_ex2DigBasis0_apply, ex2DigInf1Cells, ex2DigInf0Cells,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
    ambientDig_d_zero_apply]
  simpa only [ex2DigBoundaryMatrix1, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sub,
    Int.cast_ite, Int.cast_one, Int.cast_zero] using congrArg (Int.cast : ℤ → ℝ) (hentry i k)
/-- `B_2` agrees with `leftBoundaryMatrix ((hyperdigraphHilbertComplex hyperdigraphEx2).d 1)`. -/
theorem leftBoundaryMatrix_hyperdigraphEx2_d_one :
    leftBMat ((DigCplx hyperdigraphEx2).d 1) ex2DigBasis2 ex2DigBasis1 =
      ex2DigBoundaryMatrix2 := by
  have hentry : ∀ (i : Fin 2) (k : Fin 7),
      (if (ex2DigInf2Triples i).2.1 = (ex2DigInf1Pairs k).1 ∧
          (ex2DigInf2Triples i).2.2 = (ex2DigInf1Pairs k).2 then (1 : ℤ) else 0) -
        (if (ex2DigInf2Triples i).1 = (ex2DigInf1Pairs k).1 ∧
          (ex2DigInf2Triples i).2.2 = (ex2DigInf1Pairs k).2 then 1 else 0) +
        (if (ex2DigInf2Triples i).1 = (ex2DigInf1Pairs k).1 ∧
          (ex2DigInf2Triples i).2.1 = (ex2DigInf1Pairs k).2 then 1 else 0) =
      ex2DigB2Int i k := by
    intro i k; fin_cases i <;> fin_cases k <;> decide
  ext i k; rw [AlgebraicTopology.leftBoundaryMatrix_apply]
  change ⟪(AmbDigCplx (Fin 6)).d 1 (ex2DigBasis2 i).1, (ex2DigBasis1 k).1⟫_ℝ = _
  rw [coe_ex2DigBasis2_apply, coe_ex2DigBasis1_apply, ex2DigInf2Cells, ex2DigInf1Cells,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
    ambientDig_d_one_apply]
  simpa only [ex2DigBoundaryMatrix2, Matrix.map_apply, Int.coe_castRingHom, Int.cast_add,
    Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero] using
      congrArg (Int.cast : ℤ → ℝ) (hentry i k)

private def ex2DigL0Int : Matrix (Fin 5) (Fin 5) ℤ := ex2DigB1Intᵀ * ex2DigB1Int
private def ex2DigL1Int : Matrix (Fin 7) (Fin 7) ℤ :=
  ex2DigB2Intᵀ * ex2DigB2Int + ex2DigB1Int * ex2DigB1Intᵀ
private def ex2DigL2Int : Matrix (Fin 2) (Fin 2) ℤ := ex2DigB2Int * ex2DigB2Intᵀ
/-- Explicit `5 × 5` matrix `L_0` of `hyperdigraphLaplacian hyperdigraphEx2 0`. -/
@[expose] def ex2DigLaplacianMatrix0 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![3, -2, 0, -1, 0; -2, 5, -1, -1, -1; 0, -1, 2, -1, 0; -1, -1, -1, 3, 0; 0, -1, 0, 0, 1]
/-- Explicit `7 × 7` matrix `L_1` of `hyperdigraphLaplacian hyperdigraphEx2 1`. -/
@[expose] def ex2DigLaplacianMatrix1 : Matrix (Fin 7) (Fin 7) ℝ :=
  !![2, -2, -1, -1, -1, 0, -1; -2, 3, 1, 0, 1, 0, 0; -1, 1, 3, 0, 1, 0, 0;
     -1, 0, 0, 4, 1, 0, 0; -1, 1, 1, 1, 2, 0, 0; 0, 0, 0, 0, 0, 3, -1; -1, 0, 0, 0, 0, -1, 3]
/-- Explicit `2 × 2` matrix `L_2` of `hyperdigraphLaplacian hyperdigraphEx2 2`. -/
@[expose] def ex2DigLaplacianMatrix2 : Matrix (Fin 2) (Fin 2) ℝ := !![3, -1; -1, 3]
private theorem ex2DigL0Int_eq : ex2DigLaplacianMatrix0 = ex2DigL0Int.map (Int.castRingHom ℝ) := by
  have h : ex2DigL0Int =
      !![3, -2, 0, -1, 0; -2, 5, -1, -1, -1; 0, -1, 2, -1, 0; -1, -1, -1, 3, 0; 0, -1, 0, 0, 1] :=
    by decide
  rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [ex2DigLaplacianMatrix0]
private theorem ex2DigL1Int_eq : ex2DigLaplacianMatrix1 = ex2DigL1Int.map (Int.castRingHom ℝ) := by
  have h : ex2DigL1Int =
      !![2, -2, -1, -1, -1, 0, -1; -2, 3, 1, 0, 1, 0, 0; -1, 1, 3, 0, 1, 0, 0;
         -1, 0, 0, 4, 1, 0, 0; -1, 1, 1, 1, 2, 0, 0; 0, 0, 0, 0, 0, 3, -1;
         -1, 0, 0, 0, 0, -1, 3] := by decide
  rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [ex2DigLaplacianMatrix1]
private theorem ex2DigL2Int_eq : ex2DigLaplacianMatrix2 = ex2DigL2Int.map (Int.castRingHom ℝ) := by
  have h : ex2DigL2Int = !![3, -1; -1, 3] := by decide
  rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [ex2DigLaplacianMatrix2]
/-- Orthonormal-basis matrix of `hyperdigraphLaplacian hyperdigraphEx2 0` is
`ex2DigLaplacianMatrix0`. -/
theorem toMatrix_hyperdigraphEx2_laplacian_zero :
    (digLap hyperdigraphEx2 0).toLinearMap.toMatrix ex2DigBasis0.toBasis ex2DigBasis0.toBasis =
      ex2DigLaplacianMatrix0 := by
  rw [toMatrix_hyperdigraphLaplacian_zero hyperdigraphEx2 ex2DigBasis0 ex2DigBasis1,
    leftBoundaryMatrix_hyperdigraphEx2_d_zero, ex2DigBoundaryMatrix1, ex2DigL0Int_eq,
    ex2DigL0Int, ← Matrix.transpose_map, ← Matrix.map_mul]
/-- Orthonormal-basis matrix of `hyperdigraphLaplacian hyperdigraphEx2 1` is
`ex2DigLaplacianMatrix1`. -/
theorem toMatrix_hyperdigraphEx2_laplacian_one :
    (digLap hyperdigraphEx2 1).toLinearMap.toMatrix ex2DigBasis1.toBasis ex2DigBasis1.toBasis =
      ex2DigLaplacianMatrix1 := by
  rw [toMatrix_hyperdigraphLaplacian_succ hyperdigraphEx2 0 ex2DigBasis0 ex2DigBasis1 ex2DigBasis2,
    leftBoundaryMatrix_hyperdigraphEx2_d_zero, leftBoundaryMatrix_hyperdigraphEx2_d_one,
    ex2DigBoundaryMatrix1, ex2DigBoundaryMatrix2, ex2DigL1Int_eq, ex2DigL1Int,
    ← Matrix.transpose_map, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_add (⇑(Int.castRingHom ℝ)) (map_add (Int.castRingHom ℝ))]
/-- Orthonormal-basis matrix of `hyperdigraphLaplacian hyperdigraphEx2 2` is
`ex2DigLaplacianMatrix2`. -/
theorem toMatrix_hyperdigraphEx2_laplacian_two :
    (digLap hyperdigraphEx2 2).toLinearMap.toMatrix ex2DigBasis2.toBasis ex2DigBasis2.toBasis =
      ex2DigLaplacianMatrix2 := by
  let b3 := emptyDigBasis hyperdigraphEx2 3 (hyperdigraphEx2_chain_ge_three_eq_bot 0)
  rw [toMatrix_hyperdigraphLaplacian_succ hyperdigraphEx2 1 ex2DigBasis1 ex2DigBasis2 b3,
    leftBoundaryMatrix_hyperdigraphEx2_d_one, ex2DigBoundaryMatrix2, ex2DigL2Int_eq, ex2DigL2Int]
  have hz : leftBMat ((DigCplx hyperdigraphEx2).d 2) b3 ex2DigBasis2 = 0 := by
    ext i; exact Fin.elim0 i
  rw [hz, Matrix.transpose_zero, Matrix.mul_zero, zero_add,
    ← Matrix.transpose_map, ← Matrix.map_mul]
/-- `ex2DigLaplacianMatrix0` is Hermitian. -/
theorem isHermitian_ex2DigLaplacianMatrix0 : ex2DigLaplacianMatrix0.IsHermitian :=
  toMatrix_hyperdigraphEx2_laplacian_zero ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 0 ex2DigBasis0
/-- `ex2DigLaplacianMatrix1` is Hermitian. -/
theorem isHermitian_ex2DigLaplacianMatrix1 : ex2DigLaplacianMatrix1.IsHermitian :=
  toMatrix_hyperdigraphEx2_laplacian_one ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 1 ex2DigBasis1
/-- `ex2DigLaplacianMatrix2` is Hermitian. -/
theorem isHermitian_ex2DigLaplacianMatrix2 : ex2DigLaplacianMatrix2.IsHermitian :=
  toMatrix_hyperdigraphEx2_laplacian_two ▸
    AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ 2 ex2DigBasis2

/-- Degree-`2` spectrum `{2, 4}` and Betti number `β_2 = 0` of `hyperdigraphEx2`. -/
theorem hyperdigraphEx2_spectrum_two :
    (∀ i, isHermitian_ex2DigLaplacianMatrix2.eigenvalues₀ i =
        ![4, 2] (Fin.cast (Fintype.card_fin 2) i)) ∧
      (∀ k, ascEig (digLap hyperdigraphEx2 2) (isSymDigLap hyperdigraphEx2 2) k =
        ![2, 4] (Fin.cast (hyperdigraphEx2_finrank_chain 2) k)) ∧
      (hyperdigraphBetti hyperdigraphEx2 ℝ 2 = 0 ∧
        (DigCplx hyperdigraphEx2).bettiNumber 2 = 0) :=
  digSpectral_betti_of_orthogonal_eigs hyperdigraphEx2 2 2 ex2DigBasis2
    toMatrix_hyperdigraphEx2_laplacian_two isHermitian_ex2DigLaplacianMatrix2 ![![1, -1], ![1, 1]]
    (fun i ↦ by fin_cases i <;> exact finVec_ne_zero (k := 0) (by norm_num))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | omega | simp [dotProduct, Fin.sum_univ_two])
    (μd := ![4, 2]) (μa := ![2, 4])
    (antitone_finSucc fun i ↦ by fin_cases i; norm_num) (fun i ↦ by fin_cases i <;> rfl)
    (fun i ↦ by
      ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;> fin_cases k <;>
        (simp [ex2DigLaplacianMatrix2]; linarith))
    0 (by rw [show (Finset.univ.filter fun i : Fin 2 ↦ (![2, 4] : Fin 2 → ℝ) i = 0) = ∅ from by
      ext i; fin_cases i <;> simp, Finset.card_empty])

/-- Quartic factor `X⁴ - 14X³ + 65X² - 116X + 65` of `L_0` and `L_1`. -/
@[expose] def ex2DigQuartic : ℝ[X] :=
  X ^ 4 - C 14 * X ^ 3 + C 65 * X ^ 2 - C 116 * X + C 65

private def ex2DigA4Int : Matrix (Fin 4) (Fin 4) ℤ :=
  !![3, -1, 0, -1; -2, 6, -1, -1; 0, 0, 2, -1; -1, 0, -1, 3]
private theorem charpoly_ex2DigA4 :
    (ex2DigA4Int.map (Int.castRingHom ℝ)).charpoly = ex2DigQuartic := by
  rw [Matrix.charpoly, Matrix.det_fin_four]
  have hc : ∀ (i j : Fin 4),
      ((Matrix.charmatrix (ex2DigA4Int.map (Int.castRingHom ℝ))) i j) =
        !![X - 3, 1, 0, 1; 2, X - 6, 1, 1; 0, 0, X - 2, 1; 1, 0, 1, X - 3] i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.charmatrix, ex2DigA4Int, C_ofNat]
  simp only [hc, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ex2DigQuartic, C_ofNat]; ring
private theorem charpoly_int_conj_eq {n : ℕ} {A B P Q : Matrix (Fin n) (Fin n) ℤ} {c : ℤ}
    (hc : c ≠ 0) (hpq : P * Q = c • (1 : Matrix (Fin n) (Fin n) ℤ)) (hconj : A * P = P * B) :
    (A.map (Int.castRingHom ℝ)).charpoly = (B.map (Int.castRingHom ℝ)).charpoly := by
  let f := Int.castRingHom ℝ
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
/-- Exact factored characteristic polynomial of `L_0`: `X * (X⁴ - 14X³ + 65X² - 116X + 65)`. -/
theorem charpoly_ex2DigLaplacianMatrix0 :
    ex2DigLaplacianMatrix0.charpoly = X * ex2DigQuartic := by
  let U : Matrix (Fin 5) (Fin 5) ℤ :=
    !![1, 0, 0, 0, 1; 0, 1, 0, 0, 1; 0, 0, 1, 0, 1; 0, 0, 0, 1, 1; 0, 0, 0, 0, 1]
  let Uinv : Matrix (Fin 5) (Fin 5) ℤ :=
    !![1, 0, 0, 0, -1; 0, 1, 0, 0, -1; 0, 0, 1, 0, -1; 0, 0, 0, 1, -1; 0, 0, 0, 0, 1]
  let M0 : Matrix (Fin 5) (Fin 5) ℤ :=
    !![3, -1, 0, -1, 0; -2, 6, -1, -1, 0; 0, 0, 2, -1, 0; -1, 0, -1, 3, 0; 0, -1, 0, 0, 0]
  have hL0 : ex2DigL0Int =
      !![3, -2, 0, -1, 0; -2, 5, -1, -1, -1; 0, -1, 2, -1, 0; -1, -1, -1, 3, 0;
         0, -1, 0, 0, 1] := by decide
  have hUU : U * Uinv = (1 : ℤ) • 1 := by simp only [one_smul]; decide
  have hconj : ex2DigL0Int * U = U * M0 := by rw [hL0]; decide
  have hblk : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M0 =
      Matrix.fromBlocks ex2DigA4Int 0 !![0, -1, 0, 0] (0 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext (i | i) (j | j) <;> (fin_cases i <;> fin_cases j <;> rfl)
  rw [ex2DigL0Int_eq, charpoly_int_conj_eq one_ne_zero hUU hconj]
  rw [← Matrix.charpoly_reindex (finSumFinEquiv (m := 4) (n := 1)).symm
      (M0.map (Int.castRingHom ℝ)),
    show Matrix.reindex (finSumFinEquiv (m := 4) (n := 1)).symm
      (finSumFinEquiv (m := 4) (n := 1)).symm (M0.map (Int.castRingHom ℝ)) =
      (Matrix.reindex (finSumFinEquiv (m := 4) (n := 1)).symm
        (finSumFinEquiv (m := 4) (n := 1)).symm M0).map (Int.castRingHom ℝ) from rfl,
    hblk, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _),
    Matrix.charpoly_fromBlocks_zero₁₂, charpoly_ex2DigA4, Matrix.charpoly_zero, Fintype.card_fin,
    pow_one, mul_comm]
/-- Exact factored characteristic polynomial of `L_1`: `(X - 2) * (X - 4) * L_0.charpoly`. -/
theorem charpoly_ex2DigLaplacianMatrix1 :
    ex2DigLaplacianMatrix1.charpoly = (X - C 2) * (X - C 4) * ex2DigLaplacianMatrix0.charpoly := by
  let P : Matrix (Fin 7) (Fin 7) ℤ :=
    !![-1, 1, 0, 0, 0, 0, 8; 1, -1, 0, 0, -1, -1, 5; 0, -1, 1, 0, -1, 1, 1;
       0, -1, 0, 1, 2, 0, 2; 0, -1, 0, 0, 0, 0, 0; 0, 0, -1, 1, -1, 1, 1; 1, 0, 0, -1, 1, 1, 3]
  let Q : Matrix (Fin 7) (Fin 7) ℤ :=
    !![-80, 80, 16, 32, -208, 16, 48; 0, 0, 0, 0, -208, 0, 0;
       -16, 16, 128, 48, -208, -80, -32; -32, 32, 48, 96, -208, 48, -64;
       0, -26, -26, 52, 0, -26, 26; 0, -52, 52, 0, 0, 52, 52; 16, 10, 2, 4, 0, 2, 6]
  let D : Matrix (Fin 7) (Fin 7) ℤ :=
    !![3, -1, 0, -1, 0, 0, 0; -2, 6, -1, -1, 0, 0, 0; 0, 0, 2, -1, 0, 0, 0;
       -1, 0, -1, 3, 0, 0, 0; 0, 0, 0, 0, 4, 0, 0; 0, 0, 0, 0, 0, 2, 0; 0, 0, 0, 0, 0, 0, 0]
  have hL1 : ex2DigL1Int =
      !![2, -2, -1, -1, -1, 0, -1; -2, 3, 1, 0, 1, 0, 0; -1, 1, 3, 0, 1, 0, 0;
         -1, 0, 0, 4, 1, 0, 0; -1, 1, 1, 1, 2, 0, 0; 0, 0, 0, 0, 0, 3, -1;
         -1, 0, 0, 0, 0, -1, 3] := by decide
  have hPQ : P * Q = (208 : ℤ) • 1 := by decide
  have hconj : ex2DigL1Int * P = P * D := by rw [hL1]; decide
  have hblk : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm D =
      Matrix.fromBlocks ex2DigA4Int 0 0 (Matrix.diagonal ![4, 2, 0]) := by
    ext (i | i) (j | j) <;> (fin_cases i <;> fin_cases j <;> rfl)
  rw [ex2DigL1Int_eq, charpoly_int_conj_eq (by norm_num) hPQ hconj, charpoly_ex2DigLaplacianMatrix0]
  rw [← Matrix.charpoly_reindex (finSumFinEquiv (m := 4) (n := 3)).symm
      (D.map (Int.castRingHom ℝ)),
    show Matrix.reindex (finSumFinEquiv (m := 4) (n := 3)).symm
      (finSumFinEquiv (m := 4) (n := 3)).symm (D.map (Int.castRingHom ℝ)) =
      (Matrix.reindex (finSumFinEquiv (m := 4) (n := 3)).symm
        (finSumFinEquiv (m := 4) (n := 3)).symm D).map (Int.castRingHom ℝ) from rfl,
    hblk, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.charpoly_fromBlocks_zero₁₂, charpoly_ex2DigA4, Matrix.diagonal_map (map_zero _),
    Matrix.charpoly_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.coe_castRingHom]
  norm_num; ring

private theorem eigenvalues_eq_eigenvalues₀_of_toMatrix {V : Type*} [Fintype V] [LinearOrder V]
    (H : Hyperdigraph V) (p n : ℕ) (b : OrthonormalBasis (Fin n) ℝ ((DigCplx H).chain p))
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hMat : (digLap H p).toLinearMap.toMatrix b.toBasis b.toBasis = M)
    (hM : M.IsHermitian) (hdim : Module.finrank ℝ ((DigCplx H).chain p) = n) :
    (∀ i : Fin n, (isSymDigLap H p).eigenvalues hdim i =
        hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)) ∧
      (∀ k : Fin (Module.finrank ℝ ((DigCplx H).chain p)),
        ascEig (digLap H p) (isSymDigLap H p) k =
          hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm (Fin.cast hdim k).rev)) := by
  have hchar : (digLap H p).toLinearMap.charpoly = M.charpoly := by
    rw [← hMat, LinearMap.charpoly_toMatrix]
  have hsort : List.ofFn ((isSymDigLap H p).eigenvalues hdim) = List.ofFn hM.eigenvalues₀ := by
    rw [← (isSymDigLap H p).sort_roots_charpoly_eq_eigenvalues hdim,
      ← hM.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  have h1 : ∀ i : Fin n, (isSymDigLap H p).eigenvalues hdim i =
      hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := fun i ↦ by
    have hget := congrArg (fun l : List ℝ ↦ l[i.1]?) hsort
    rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left i.isLt,
      dite_eq_left (show i.1 < Fintype.card (Fin n) by simp [Fintype.card_fin])] at hget
    exact Option.some.inj hget
  refine ⟨h1, fun k ↦ ?_⟩
  rw [AlgebraicTopology.ascEigenvalue_def,
    (isSymDigLap H p).eigenvalues_cast rfl hdim hdim k.rev, h1]
  congr 1; ext; simp [Fin.rev, hdim]

private theorem ex2Dig_ivt_root {a b : ℝ} (hab : a < b)
    (hdiff : ex2DigQuartic.eval a * ex2DigQuartic.eval b < 0) :
    ∃ r ∈ Set.Ioo a b, ex2DigQuartic.eval r = 0 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ ex2DigQuartic.eval x) (Set.Icc a b) :=
    ex2DigQuartic.continuousOn
  rcases mul_neg_iff.mp hdiff with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Ioo' hab.le hcont ⟨hb, ha⟩
  · exact intermediate_value_Ioo hab.le hcont ⟨ha, hb⟩
private theorem ex2DigQuartic_roots_spec :
    ∃ r1 r2 r3 r4 : ℝ,
      r1 ∈ Set.Ioo (1.043 : ℝ) 1.045 ∧ r2 ∈ Set.Ioo (2.331 : ℝ) 2.333 ∧
      r3 ∈ Set.Ioo (4.079 : ℝ) 4.081 ∧ r4 ∈ Set.Ioo (6.543 : ℝ) 6.545 ∧
      ex2DigQuartic.roots = {r1, r2, r3, r4} := by
  have hsplits : ex2DigQuartic.Splits :=
    isHermitian_ex2DigLaplacianMatrix0.splits_charpoly.of_dvd (Matrix.charpoly_monic _).ne_zero
      ⟨X, by rw [charpoly_ex2DigLaplacianMatrix0, mul_comm]⟩
  obtain ⟨r1, hr1, hr1_eval⟩ := ex2Dig_ivt_root (a := 1.043) (b := 1.045) (by norm_num)
    (by simp [ex2DigQuartic]; norm_num)
  obtain ⟨r2, hr2, hr2_eval⟩ := ex2Dig_ivt_root (a := 2.331) (b := 2.333) (by norm_num)
    (by simp [ex2DigQuartic]; norm_num)
  obtain ⟨r3, hr3, hr3_eval⟩ := ex2Dig_ivt_root (a := 4.079) (b := 4.081) (by norm_num)
    (by simp [ex2DigQuartic]; norm_num)
  obtain ⟨r4, hr4, hr4_eval⟩ := ex2Dig_ivt_root (a := 6.543) (b := 6.545) (by norm_num)
    (by simp [ex2DigQuartic]; norm_num)
  have hdeg4 : ex2DigQuartic.natDegree = 4 := by
    have hq : ex2DigQuartic =
        X ^ 4 + (-C 14 * X ^ 3 + C 65 * X ^ 2 - C 116 * X + C 65) := by
      simp [ex2DigQuartic]; ring
    have hlt : (-C 14 * X ^ 3 + C 65 * X ^ 2 - C 116 * X + C 65 : ℝ[X]).natDegree < 4 := by
      compute_degree!
    rw [hq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt),
      Polynomial.natDegree_X_pow]
  have hq0 : ex2DigQuartic ≠ 0 := fun h ↦ by simp [h] at hdeg4
  have h12 : r1 ≠ r2 := by linarith [hr1.2, hr2.1]
  have h13 : r1 ≠ r3 := by linarith [hr1.2, hr3.1]
  have h14 : r1 ≠ r4 := by linarith [hr1.2, hr4.1]
  have h23 : r2 ≠ r3 := by linarith [hr2.2, hr3.1]
  have h24 : r2 ≠ r4 := by linarith [hr2.2, hr4.1]
  have h34 : r3 ≠ r4 := by linarith [hr3.2, hr4.1]
  have hnodup : ({r1, r2, r3, r4} : Multiset ℝ).Nodup := by
    change ([r1, r2, r3, r4] : List ℝ).Nodup
    simp [List.nodup_cons, h12, h13, h14, h23, h24, h34]
  have hm_le : ({r1, r2, r3, r4} : Multiset ℝ) ≤ ex2DigQuartic.roots := by
    rw [Multiset.le_iff_subset hnodup]; intro a ha
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    exacts [(Polynomial.mem_roots hq0).mpr hr1_eval, (Polynomial.mem_roots hq0).mpr hr2_eval,
      (Polynomial.mem_roots hq0).mpr hr3_eval, (Polynomial.mem_roots hq0).mpr hr4_eval]
  have hcard : ex2DigQuartic.roots.card ≤ ({r1, r2, r3, r4} : Multiset ℝ).card := by
    rw [← hsplits.natDegree_eq_card_roots, hdeg4]; rfl
  exact ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, (Multiset.eq_of_le_of_card_le hm_le hcard).symm⟩
private theorem eigenvalues₀_eq_vec_of_sort {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {μd : Fin n → ℝ} (hanti : Antitone μd)
    (hroots : M.charpoly.roots = ↑(List.ofFn μd)) :
    ∀ i : Fin (Fintype.card (Fin n)), hM.eigenvalues₀ i = μd (Fin.cast (Fintype.card_fin n) i) := by
  have hsort : List.ofFn hM.eigenvalues₀ = List.ofFn μd := by
    rw [← hM.sort_roots_charpoly_eq_eigenvalues₀, hroots]
    simp only [RCLike.re_to_real, Multiset.map_coe, List.map_id', Multiset.coe_sort]
    exact List.mergeSort_of_pairwise <| by
      rw [List.pairwise_iff_getElem]; intro i j _ hj hij
      simp only [List.getElem_ofFn, decide_eq_true_eq]; exact hanti (Fin.mk_le_mk.mpr hij.le)
  intro i
  have hget := congrArg (fun l : List ℝ ↦ l[i.1]?) hsort
  rw [List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left i.isLt,
    dite_eq_left (show i.1 < n by simpa [Fintype.card_fin] using i.isLt)] at hget
  exact Option.some.inj hget
private theorem eigenvalues₀_eq_of_matrix_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ :=
  List.ofFn_inj.mp (by rw [← hA.sort_roots_charpoly_eq_eigenvalues₀,
    ← hB.sort_roots_charpoly_eq_eigenvalues₀, hAB])
private theorem ex2Dig_eigs_sorted :
    ∃ r1 r2 r3 r4 : ℝ,
      r1 ∈ Set.Ioo (1.043 : ℝ) 1.045 ∧ r2 ∈ Set.Ioo (2.331 : ℝ) 2.333 ∧
      r3 ∈ Set.Ioo (4.079 : ℝ) 4.081 ∧ r4 ∈ Set.Ioo (6.543 : ℝ) 6.545 ∧
      (∀ i, isHermitian_ex2DigLaplacianMatrix0.eigenvalues₀ i =
        ![r4, r3, r2, r1, 0] (Fin.cast (Fintype.card_fin 5) i)) ∧
      (∀ i, isHermitian_ex2DigLaplacianMatrix1.eigenvalues₀ i =
        ![r4, r3, 4, r2, 2, r1, 0] (Fin.cast (Fintype.card_fin 7) i)) := by
  obtain ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, hq⟩ := ex2DigQuartic_roots_spec
  have hq0 : ex2DigQuartic ≠ 0 := fun h ↦ by simp [h] at hq
  have hr_sort0 : ex2DigLaplacianMatrix0.charpoly.roots =
      ↑(List.ofFn (![r4, r3, r2, r1, 0] : Fin 5 → ℝ)) := by
    rw [charpoly_ex2DigLaplacianMatrix0, Polynomial.roots_mul
      (mul_ne_zero Polynomial.X_ne_zero hq0), Polynomial.roots_X, hq]
    have h0 : ({0} : Multiset ℝ) + {r1, r2, r3, r4} = ↑[r4, r3, r2, r1, 0] := by
      simp only [Multiset.insert_eq_cons, ← Multiset.coe_singleton, Multiset.cons_coe,
        Multiset.coe_add, Multiset.coe_eq_coe, List.singleton_append]
      have hrev : List.Perm [r1, r2, r3, r4] [r4, r3, r2, r1] := by
        simpa [List.reverse_cons] using (List.reverse_perm [r1, r2, r3, r4]).symm
      exact (List.perm_append_singleton (0 : ℝ) [r1, r2, r3, r4]).symm.trans
        (List.Perm.append_right [0] hrev)
    simpa [List.ofFn_succ] using h0
  have hr_sort1 : ex2DigLaplacianMatrix1.charpoly.roots =
      ↑(List.ofFn (![r4, r3, 4, r2, 2, r1, 0] : Fin 7 → ℝ)) := by
    have hL0_ne : ex2DigLaplacianMatrix0.charpoly ≠ 0 := by
      rw [charpoly_ex2DigLaplacianMatrix0]; exact mul_ne_zero Polynomial.X_ne_zero hq0
    rw [charpoly_ex2DigLaplacianMatrix1,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)) hL0_ne),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, hr_sort0]
    have h1 : ({(2 : ℝ)} + {(4 : ℝ)} : Multiset ℝ) + ↑[r4, r3, r2, r1, 0] =
        ↑[r4, r3, 4, r2, 2, r1, 0] := by
      simp only [← Multiset.coe_singleton, Multiset.coe_add, Multiset.coe_eq_coe]
      exact (List.Perm.cons 2
        (List.perm_middle (a := (4 : ℝ)) (l₁ := [r4, r3]) (l₂ := [r2, r1, 0])).symm).trans
        (List.perm_middle (a := (2 : ℝ)) (l₁ := [r4, r3, 4, r2]) (l₂ := [r1, 0])).symm
    simpa [List.ofFn_succ] using h1
  have hL0 := eigenvalues₀_eq_vec_of_sort isHermitian_ex2DigLaplacianMatrix0
    (antitone_finSucc fun i ↦ by fin_cases i <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      linarith [hr1.1, hr1.2, hr2.1, hr2.2, hr3.1, hr3.2, hr4.1, hr4.2]) hr_sort0
  have hL1 := eigenvalues₀_eq_vec_of_sort isHermitian_ex2DigLaplacianMatrix1
    (antitone_finSucc fun i ↦ by fin_cases i <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      linarith [hr1.1, hr1.2, hr2.1, hr2.2, hr3.1, hr3.2, hr4.1, hr4.2]) hr_sort1
  exact ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, hL0, hL1⟩
private theorem ex2_betti_eq_one_of_last_zero {p n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ ((DigCplx hyperdigraphEx2).chain p))
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hMat : (digLap hyperdigraphEx2 p).toLinearMap.toMatrix b.toBasis b.toBasis = M)
    (hM : M.IsHermitian) {μ : Fin (n + 1) → ℝ}
    (hEig : ∀ i, hM.eigenvalues₀ i = μ (Fin.cast (Fintype.card_fin _) i))
    (hpos : ∀ i : Fin (n + 1), i ≠ Fin.last n → μ i ≠ 0) (hlast : μ (Fin.last n) = 0) :
    hyperdigraphBetti hyperdigraphEx2 ℝ p = 1 := by
  have hcard :=
    AlgebraicTopology.card_zero_eigenvalues₀_persistentLaplacianMatrix_eq_persistentBetti
      (AlgebraicTopology.IsometricChainHom.id (DigCplx hyperdigraphEx2)) p b
  have heq := eigenvalues₀_eq_of_matrix_eq
    (AlgebraicTopology.isHermitian_persistentLaplacianMatrix _ p b) hM hMat
  rw [AlgebraicTopology.IsometricChainHom.persistentBetti_id,
    bettiNumber_hyperdigraphHilbertComplex_eq] at hcard
  rw [← hcard, heq, show Finset.univ.filter (fun i : Fin (Fintype.card (Fin (n + 1))) ↦
      hM.eigenvalues₀ i = 0) = {Fin.cast (Fintype.card_fin _).symm (Fin.last n)} from by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hEig]
    exact ⟨fun hi ↦ Fin.ext <| by
      by_contra hne
      exact hpos _ (fun h ↦ hne (by simpa [Fin.val_last] using congrArg Fin.val h)) hi,
      fun hi ↦ by rw [hi]; exact hlast⟩,
    Finset.card_singleton]

/-- Betti numbers `β_0 = 1, β_1 = 1, β_2 = 0` and `β_p = 0` (`p ≥ 3`) of `hyperdigraphEx2`. -/
theorem hyperdigraphEx2_betti (p : ℕ) :
    hyperdigraphBetti hyperdigraphEx2 ℝ p = if p = 0 ∨ p = 1 then 1 else 0 := by
  obtain ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, hL0, hL1⟩ := ex2Dig_eigs_sorted
  rcases p with _ | _ | _ | n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]
    exact ex2_betti_eq_one_of_last_zero ex2DigBasis0 toMatrix_hyperdigraphEx2_laplacian_zero
      isHermitian_ex2DigLaplacianMatrix0 hL0
      (fun i hi ↦ by
        fin_cases i
        exacts [by dsimp; linarith [hr1.1, hr2.1, hr3.1, hr4.1],
          by dsimp; linarith [hr1.1, hr2.1, hr3.1, hr4.1],
          by dsimp; linarith [hr1.1, hr2.1, hr3.1, hr4.1],
          by dsimp; linarith [hr1.1, hr2.1, hr3.1, hr4.1], absurd rfl hi])
      rfl
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h]
    exact ex2_betti_eq_one_of_last_zero ex2DigBasis1 toMatrix_hyperdigraphEx2_laplacian_one
      isHermitian_ex2DigLaplacianMatrix1 hL1
      (fun i hi ↦ by
        fin_cases i
        exacts [by dsimp; linarith [hr1.1, hr2.1, hr3.1, hr4.1],
          by dsimp; linarith [hr1.1, hr2.1, hr3.1, hr4.1], by norm_num,
          by dsimp; linarith [hr1.1, hr2.1, hr3.1, hr4.1], by norm_num,
          by dsimp; linarith [hr1.1, hr2.1, hr3.1, hr4.1], absurd rfl hi])
      rfl
  · simp only [show ¬(2 = 0 ∨ 2 = 1) by decide, ite_false]
    exact hyperdigraphEx2_spectrum_two.2.2.1
  · simp only [show ¬(n + 3 = 0 ∨ n + 3 = 1) by omega, ite_false]
    have : Subsingleton (HyperdigraphEmbeddedHomology hyperdigraphEx2 ℝ (n + 3)) :=
      subsingleton_infHomology_of_bot _ (seqBoundary (Fin 6) ℝ)
        (seqBoundary_comp_seqBoundary (Fin 6) ℝ)
        (hyperdigraphInfSubmodule_eq_bot_of_empty hyperdigraphEx2 ℝ
          (edgesInDegree_empty_of_len (k := 3) ex2DigSeqs (by decide) (by omega)))
    exact Module.finrank_zero_of_subsingleton

/-- Tight spectral characterization of `L_0` and `L_1` on `hyperdigraphEx2`:
exact quartic roots `0 < r₁ < 2 < r₂ < 4 < r₃ < r₄` in `(1.043, 1.045)`, `(2.331, 2.333)`,
`(4.079, 4.081)`, `(6.543, 6.545)`, giving `eigenvalues₀`, ascending `ascEigenvalue`, zero
multiplicity `1` (matching `β_0 = β_1 = 1`), eigenvalues `2` and `4` in `L_1`, and smallest
positive eigenvalues `λ_0 = λ_1 = r₁ ∈ (1.043, 1.045)` and `λ_2 = 2`. -/
theorem hyperdigraphEx2_spectrum_zero_one :
    ∃ r1 r2 r3 r4 : ℝ,
      r1 ∈ Set.Ioo (1.043 : ℝ) 1.045 ∧ r2 ∈ Set.Ioo (2.331 : ℝ) 2.333 ∧
      r3 ∈ Set.Ioo (4.079 : ℝ) 4.081 ∧ r4 ∈ Set.Ioo (6.543 : ℝ) 6.545 ∧
      (∀ i, isHermitian_ex2DigLaplacianMatrix0.eigenvalues₀ i =
        ![r4, r3, r2, r1, 0] (Fin.cast (Fintype.card_fin 5) i)) ∧
      (∀ k, ascEig (digLap hyperdigraphEx2 0) (isSymDigLap hyperdigraphEx2 0) k =
        ![0, r1, r2, r3, r4] (Fin.cast (hyperdigraphEx2_finrank_chain 0) k)) ∧
      (∀ i, isHermitian_ex2DigLaplacianMatrix1.eigenvalues₀ i =
        ![r4, r3, 4, r2, 2, r1, 0] (Fin.cast (Fintype.card_fin 7) i)) ∧
      (∀ k, ascEig (digLap hyperdigraphEx2 1) (isSymDigLap hyperdigraphEx2 1) k =
        ![0, r1, 2, r2, 4, r3, r4] (Fin.cast (hyperdigraphEx2_finrank_chain 1) k)) ∧
      (ascEig (digLap hyperdigraphEx2 2) (isSymDigLap hyperdigraphEx2 2)
        ⟨0, by rw [hyperdigraphEx2_finrank_chain 2]; decide⟩ = 2) := by
  obtain ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, hL0, hL1⟩ := ex2Dig_eigs_sorted
  have hT0 := (eigenvalues_eq_eigenvalues₀_of_toMatrix hyperdigraphEx2 0 5 ex2DigBasis0
    toMatrix_hyperdigraphEx2_laplacian_zero isHermitian_ex2DigLaplacianMatrix0
    (hyperdigraphEx2_finrank_chain 0)).2
  have hT1 := (eigenvalues_eq_eigenvalues₀_of_toMatrix hyperdigraphEx2 1 7 ex2DigBasis1
    toMatrix_hyperdigraphEx2_laplacian_one isHermitian_ex2DigLaplacianMatrix1
    (hyperdigraphEx2_finrank_chain 1)).2
  refine ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, hL0, fun k ↦ ?_, hL1, fun k ↦ ?_, ?_⟩
  · rw [hT0, hL0]
    have hrev : ∀ i : Fin 5, ![r4, r3, r2, r1, 0] i.rev = ![0, r1, r2, r3, r4] i :=
      fun i ↦ by fin_cases i <;> rfl
    have hk : Fin.cast (Fintype.card_fin 5)
        (Fin.cast (Fintype.card_fin 5).symm (Fin.cast (hyperdigraphEx2_finrank_chain 0) k).rev) =
        (Fin.cast (hyperdigraphEx2_finrank_chain 0) k).rev := Fin.ext rfl
    rw [hk, hrev]
  · rw [hT1, hL1]
    have hrev : ∀ i : Fin 7, ![r4, r3, 4, r2, 2, r1, 0] i.rev = ![0, r1, 2, r2, 4, r3, r4] i :=
      fun i ↦ by fin_cases i <;> rfl
    have hk : Fin.cast (Fintype.card_fin 7)
        (Fin.cast (Fintype.card_fin 7).symm (Fin.cast (hyperdigraphEx2_finrank_chain 1) k).rev) =
        (Fin.cast (hyperdigraphEx2_finrank_chain 1) k).rev := Fin.ext rfl
    rw [hk, hrev]
  · rw [hyperdigraphEx2_spectrum_two.2.1]; rfl
end HyperdigraphExample2

end Papers.arxiv_2304_00345
