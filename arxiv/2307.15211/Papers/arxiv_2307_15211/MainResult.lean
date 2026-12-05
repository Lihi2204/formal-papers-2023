/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Chmutov, "Partial-dual genus
   polynomial as a weight system", arXiv:2307.15211, https://arxiv.org/abs/2307.15211, DOI:
   https://doi.org/10.46298/cm.11709. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15211/README.md.
-/

public import PaperLib.Combinatorics.ChordDiagram.WeightSystem
public import PaperLib.Combinatorics.RibbonGraph.Surgery
public import Mathlib.Algebra.Field.Rat

import PaperLib.Combinatorics.RibbonGraph.ComputableGenus
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Partial-Dual Genus Polynomial as a Weight System

This module formalizes Sergei Chmutov's proof that the partial-dual genus polynomial
`Combinatorics.ChordDiagram.partialDualGenusPoly` satisfies the four-term relation on unoriented
chord diagrams of any order `k`, and therefore defines a weight system and a linear map on the
Vassiliev quotient module `VassilievModule k ℚ`.

The proof works under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using
edge-sliding invariance of surface genus (`TauCeti.RibbonGraph.surfaceGenus_slideEdge`) and the
commutation of `slideEdge` with partial duality on disjoint edge subsets across the 16 partial-dual
ribbon graphs of a four-term configuration.

## Main declarations

* `Papers.arxiv_2307_15211.slideEdge_partialDual`: commutation of `slideEdge` and `partialDual`
  when neither the slid dart nor its rotation successor lies in the dualized edge subset.
* `Papers.arxiv_2307_15211.partialDual_partialDual_of_disjoint`: composition of partial duality
  over disjoint edge subsets.
* `Papers.arxiv_2307_15211.partialDualGenusPoly_fourTerm`: exact alternating cancellation of the
  partial-dual genus polynomial across the four diagrams of a `Combinatorics.FourTermConfig n`.
* `Papers.arxiv_2307_15211.satisfiesFourTerm_partialDualGenusPoly`: the partial-dual genus
  polynomial satisfies the four-term relation at every order `k : ℕ`.
* `Papers.arxiv_2307_15211.partialDualGenusPolyWeightSystem`: weight-system packaging of
  `partialDualGenusPoly` over `Polynomial ℤ`.
* `Papers.arxiv_2307_15211.partialDualGenusPolyVassilievMap`: induced `ℚ`-linear map
  `VassilievModule k ℚ →ₗ[ℚ] Polynomial ℚ` constructed via `VassilievModule.liftEquiv`.
* `Papers.arxiv_2307_15211.nontrivialFourTermConfig`,
  `Papers.arxiv_2307_15211.exists_fourTermConfig_ne`,
  `Papers.arxiv_2307_15211.partialDualGenusPolyWeightSystem_two_distinguishes`,
  `Papers.arxiv_2307_15211.partialDualGenusPolyWeightSystem_three_distinguishes`,
  `Papers.arxiv_2307_15211.partialDualGenusPolyVassilievMap_two_ne_zero`,
  `Papers.arxiv_2307_15211.partialDualGenusPolyVassilievMap_three_ne_zero`:
  joint non-triviality and non-vacuity witnesses at orders `2` and `3`.
-/

public section

open PaperLib PaperLib.RibbonGraph Equiv Equiv.Perm Finset Polynomial TauCeti

universe u

namespace Papers.arxiv_2307_15211

open Combinatorics
open Combinatorics.FourTermConfig

/-! ### 1. Commutation of edge sliding and partial duality -/

private theorem perm_comm_swap_of_fix {α : Type*} [DecidableEq α] (f : Perm α) {a b : α}
    (ha : f a = a) (hb : f b = b) :
    f * Equiv.swap a b = Equiv.swap a b * f := by
  ext w
  simp only [Perm.mul_apply]
  by_cases hwa : w = a
  · rw [hwa, Equiv.swap_apply_left, ha, Equiv.swap_apply_left, hb]
  · by_cases hwb : w = b
    · rw [hwb, Equiv.swap_apply_right, hb, Equiv.swap_apply_right, ha]
    · have hfa : f w ≠ a := fun h ↦ hwa (f.injective (h.trans ha.symm))
      have hfb : f w ≠ b := fun h ↦ hwb (f.injective (h.trans hb.symm))
      rw [Equiv.swap_apply_of_ne_of_ne hwa hwb, Equiv.swap_apply_of_ne_of_ne hfa hfb]

/-- Edge sliding commutes with partial duality whenever neither the slid dart `d` nor its vertex
rotation successor `M.rot d` belongs to an edge in `A`. -/
theorem slideEdge_partialDual (M : RibbonGraph.{u}) (A : Finset M.Edge) (d : M.D)
    (hd : M.edgeOf d ∉ A) (hrot : M.edgeOf (M.rot d) ∉ A) :
    (M.partialDual A).slideEdge d =
      (M.slideEdge d).partialDual (A : Finset (M.slideEdge d).Edge) := by
  have hfix1 : M.edgeSubsetInv A d = d := by
    rw [M.edgeSubsetInv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hd]
  have hfix2 : M.edgeSubsetInv A (M.rot d) = M.rot d := by
    rw [M.edgeSubsetInv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hrot]
  have hcomm : M.edgeSubsetInv A * Equiv.swap d (M.rot d) =
      Equiv.swap d (M.rot d) * M.edgeSubsetInv A :=
    perm_comm_swap_of_fix (M.edgeSubsetInv A) hfix1 hfix2
  have hpd_rot : (M.partialDual A).rot d = M.rot d := by
    change (M.edgeSubsetInv A * M.rot) d = M.rot d
    rw [Perm.mul_apply, hfix2]
  have hrot_eq : ((M.partialDual A).slideEdge d).rot =
      ((M.slideEdge d).partialDual (A : Finset (M.slideEdge d).Edge)).rot := by
    ext w
    have hinv_eq :
        ((M.slideEdge d).edgeSubsetInv (A : Finset (M.slideEdge d).Edge) : Perm M.D) =
          M.edgeSubsetInv A := rfl
    change (Equiv.swap d ((M.partialDual A).rot d) * (M.edgeSubsetInv A * M.rot) *
        Equiv.swap d (M.edgeRev ((M.partialDual A).rot d))) w =
      ((M.slideEdge d).edgeSubsetInv (A : Finset (M.slideEdge d).Edge) : Perm M.D)
        ((Equiv.swap d (M.rot d) * M.rot * Equiv.swap d (M.edgeRev (M.rot d))) w)
    rw [hpd_rot, hinv_eq]
    simp only [← Perm.mul_apply, ← mul_assoc]
    exact DFunLike.congr_fun
      (congrArg (· * M.rot * Equiv.swap d (M.edgeRev (M.rot d))) hcomm.symm) w
  rcases M with ⟨D, fintypeD, decidableEqD, rot, edgeRev, hpm⟩
  exact congrArg (fun r ↦ RibbonGraph.mk D fintypeD decidableEqD r edgeRev hpm) hrot_eq

/-- Iterated partial duality over disjoint edge subsets equals partial duality over their union. -/
theorem partialDual_partialDual_of_disjoint (M : RibbonGraph.{u}) {A B : Finset M.Edge}
    (hAB : Disjoint A B) :
    (M.partialDual A).partialDual (B : Finset (M.partialDual A).Edge) =
      M.partialDual (A ∪ B) := by
  rw [M.partialDual_partialDual A B]
  refine congrArg M.partialDual ?_
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_union]
  have hx : ∀ ⦃y⦄, y ∈ A → y ∉ B := Finset.disjoint_left.mp hAB
  by_cases hA : x ∈ A
  · have hB := hx hA
    simp [hA, hB]
  · simp [hA]

/-! ### 2. Model ribbon graphs of a four-term configuration -/

private abbrev dartX {n : ℕ} : ModelDart n := none
private abbrev dartR {n : ℕ} : ModelDart n := some (Sum.inl 0)
private abbrev dartP {n : ℕ} : ModelDart n := some (Sum.inl 1)
private abbrev dartQ {n : ℕ} : ModelDart n := some (Sum.inl 2)

private noncomputable def modelGraph {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    RibbonGraph.{0} where
  D := ModelDart n
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := (cfg.dartEquiv idx).permCongr (finRotate (2 * (n + 2)))
  edgeRev := (modelMatching cfg.matching).val
  isPerfectMatching_edgeRev := (modelMatching cfg.matching).prop

private noncomputable def modelGraphIso {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    (cfg.diagram idx).toRibbonGraph.Iso (modelGraph cfg idx) where
  dart := cfg.dartEquiv idx
  map_rot d := by
    let d' : Fin (2 * (n + 2)) := d
    change cfg.dartEquiv idx (finRotate (2 * (n + 2)) d') =
      ((cfg.dartEquiv idx).permCongr (finRotate (2 * (n + 2)))) (cfg.dartEquiv idx d')
    rw [Equiv.permCongr_apply, (cfg.dartEquiv idx).symm_apply_apply]
  map_edgeRev d := by
    let d' : Fin (2 * (n + 2)) := d
    change cfg.dartEquiv idx ((cfg.diagram idx).val d') =
      (modelMatching cfg.matching).val (cfg.dartEquiv idx d')
    rw [diagram_def, PerfectMatching.congr_val_apply, Equiv.symm_symm,
      (cfg.dartEquiv idx).apply_symm_apply]

private theorem partialDualGenusPoly_modelGraph {n : ℕ} (cfg : FourTermConfig n)
    (idx : Fin 4) :
    (modelGraph cfg idx).partialDualGenusPoly = (cfg.chordDiagram idx).partialDualGenusPoly := by
  rw [chordDiagram_def, ChordDiagram.partialDualGenusPoly_mk]
  exact (modelGraphIso cfg idx).partialDualGenusPoly_eq.symm

private def segA {n : ℕ} (cfg : FourTermConfig n) : List (ModelDart n) :=
  (List.finRange cfg.a).map fun i ↦ some (Sum.inr ⟨i.1, by have := cfg.sum_eq; omega⟩)

private def segB {n : ℕ} (cfg : FourTermConfig n) : List (ModelDart n) :=
  (List.finRange cfg.b).map fun i ↦ some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)

private def segC {n : ℕ} (cfg : FourTermConfig n) : List (ModelDart n) :=
  (List.finRange cfg.c).map fun i ↦
    some (Sum.inr ⟨cfg.a + cfg.b + i.1, by have := cfg.sum_eq; omega⟩)

private theorem segA_length {n : ℕ} (cfg : FourTermConfig n) : (segA cfg).length = cfg.a := by
  simp [segA]

private theorem segB_length {n : ℕ} (cfg : FourTermConfig n) : (segB cfg).length = cfg.b := by
  simp [segB]

private theorem segC_length {n : ℕ} (cfg : FourTermConfig n) : (segC cfg).length = cfg.c := by
  simp [segC]

private def midList {n : ℕ} (cfg : FourTermConfig n) : Fin 4 → List (ModelDart n)
  | ⟨0, _⟩ => [dartX, dartP] ++ segB cfg ++ [dartQ]
  | ⟨1, _⟩ => [dartP, dartX] ++ segB cfg ++ [dartQ]
  | ⟨2, _⟩ => [dartP] ++ segB cfg ++ [dartX, dartQ]
  | ⟨3, _⟩ => [dartP] ++ segB cfg ++ [dartQ, dartX]

private theorem midList_length {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    (midList cfg idx).length = cfg.b + 3 := by
  fin_cases idx <;> simp [midList, segB_length]

private theorem dartList_eq_append {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    cfg.dartList idx = [dartR] ++ segA cfg ++ midList cfg idx ++ segC cfg := by
  fin_cases idx <;> rfl

private theorem dartList_getElem?_zero {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    (cfg.dartList idx)[0]? = some dartR := by
  rw [dartList_eq_append,
    List.getElem?_append_left (by simp [segA_length, midList_length]),
    List.getElem?_append_left (by simp [segA_length]),
    List.getElem?_append_left (by simp)]
  rfl

private theorem dartList_getElem?_segA {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (k : ℕ) (hk : k < cfg.a) :
    (cfg.dartList idx)[1 + k]? = some (some (Sum.inr ⟨k, by have := cfg.sum_eq; omega⟩)) := by
  rw [dartList_eq_append,
    List.getElem?_append_left (by simp [segA_length, midList_length]; omega),
    List.getElem?_append_left (by simp [segA_length]; omega),
    List.getElem?_append_right (by simp)]
  simp [segA, hk]

private theorem dartList_getElem?_mid {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (k : ℕ) (hk : k < cfg.b + 3) :
    (cfg.dartList idx)[1 + cfg.a + k]? = (midList cfg idx)[k]? := by
  rw [dartList_eq_append,
    List.getElem?_append_left (by simp [segA_length, midList_length]; omega),
    List.getElem?_append_right (by simp [segA_length]; omega)]
  simp only [List.length_append, List.length_singleton, segA_length,
    show 1 + cfg.a + k - (1 + cfg.a) = k by omega]

private theorem dartList_getElem?_segC {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (k : ℕ) (hk : k < cfg.c) :
    (cfg.dartList idx)[4 + cfg.a + cfg.b + k]? =
      some (some (Sum.inr ⟨cfg.a + cfg.b + k, by have := cfg.sum_eq; omega⟩)) := by
  rw [dartList_eq_append,
    List.getElem?_append_right (by simp [segA_length, midList_length]; omega)]
  simp only [List.length_append, List.length_singleton, segA_length, midList_length,
    show 4 + cfg.a + cfg.b + k - (1 + cfg.a + (cfg.b + 3)) = k by omega]
  simp [segC, hk]

private theorem dartList_getElem?_mid1 {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    (cfg.dartList idx)[1 + cfg.a]? = some (if idx.1 = 0 then dartX else dartP) := by
  rw [show 1 + cfg.a = 1 + cfg.a + 0 by omega, dartList_getElem?_mid cfg idx 0 (by omega)]
  fin_cases idx <;> simp [midList]

private theorem dartList_getElem?_mid2_01 {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (hidx : idx = 0 ∨ idx = 1) :
    (cfg.dartList idx)[2 + cfg.a]? = some (if idx.1 = 0 then dartP else dartX) := by
  rw [show 2 + cfg.a = 1 + cfg.a + 1 by omega, dartList_getElem?_mid cfg idx 1 (by omega)]
  rcases hidx with rfl | rfl <;> simp [midList]

private def segBOff (idx : Fin 4) : ℕ := if idx.1 < 2 then 3 else 2

private theorem dartList_getElem?_segB {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (k : ℕ) (hk : k < cfg.b) :
    (cfg.dartList idx)[segBOff idx + cfg.a + k]? =
      some (some (Sum.inr ⟨cfg.a + k, by have := cfg.sum_eq; omega⟩)) := by
  have hk' : (if idx.1 < 2 then 2 else 1) + k < cfg.b + 3 := by split_ifs <;> omega
  have heq : segBOff idx + cfg.a + k = 1 + cfg.a + ((if idx.1 < 2 then 2 else 1) + k) := by
    fin_cases idx <;> simp [segBOff] <;> omega
  rw [heq, dartList_getElem?_mid cfg idx _ hk']
  fin_cases idx <;> dsimp only [midList] <;>
  · rw [List.getElem?_append_left (by simp [segB_length]; omega),
      List.getElem?_append_right (by simp)]
    simp [segB, hk]

private theorem dartList_getElem?_midB_23 {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (hidx : idx = 2 ∨ idx = 3) :
    (cfg.dartList idx)[2 + cfg.a + cfg.b]? = some (if idx.1 = 2 then dartX else dartQ) := by
  rw [show 2 + cfg.a + cfg.b = 1 + cfg.a + (1 + cfg.b) by omega,
    dartList_getElem?_mid cfg idx _ (by omega)]
  rcases hidx with rfl | rfl <;>
  · dsimp only [midList]
    rw [List.getElem?_append_right (by simp [segB_length])]
    simp [segB_length, show 1 + cfg.b - (cfg.b + 1) = 0 by omega]

private theorem dartList_getElem?_midEnd {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    (cfg.dartList idx)[3 + cfg.a + cfg.b]? = some (if idx.1 = 3 then dartX else dartQ) := by
  rw [show 3 + cfg.a + cfg.b = 1 + cfg.a + (2 + cfg.b) by omega,
    dartList_getElem?_mid cfg idx _ (by omega)]
  fin_cases idx <;> dsimp only [midList]
  · rw [List.getElem?_append_right (by simp [segB_length]; omega)]
    simp [segB_length, show 2 + cfg.b - (cfg.b + 1 + 1) = 0 by omega]
  · rw [List.getElem?_append_right (by simp [segB_length]; omega)]
    simp [segB_length, show 2 + cfg.b - (cfg.b + 1 + 1) = 0 by omega]
  · rw [List.getElem?_append_right (by simp [segB_length])]
    simp [segB_length, show 2 + cfg.b - (cfg.b + 1) = 1 by omega]
  · rw [List.getElem?_append_right (by simp [segB_length])]
    simp [segB_length, show 2 + cfg.b - (cfg.b + 1) = 1 by omega]

private theorem rot_idx_eq {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) (i j : ℕ)
    (hi : i < 2 * (n + 2)) (hj : j = (i + 1) % (2 * (n + 2))) {u v : ModelDart n}
    (hu : (cfg.dartList idx)[i]? = some u) (hv : (cfg.dartList idx)[j]? = some v) :
    (modelGraph cfg idx).rot u = v := by
  subst hj
  let i' : Fin (2 * (n + 2)) := ⟨i, hi⟩
  let j' : Fin (2 * (n + 2)) := ⟨(i + 1) % (2 * (n + 2)), Nat.mod_lt _ (by omega)⟩
  have hlen := cfg.length_dartList idx
  have hi_eq : cfg.dartEquiv idx i' = u := (cfg.dartEquiv_apply idx i').trans <|
    Option.some.inj <| by rw [← List.getElem?_eq_getElem, hu]
  have hj_eq : cfg.dartEquiv idx j' = v := (cfg.dartEquiv_apply idx j').trans <|
    Option.some.inj <| by rw [← List.getElem?_eq_getElem, hv]
  have hfr : finRotate (2 * (n + 2)) i' = j' := by
    apply Fin.ext
    rw [finRotate_apply, Fin.val_add]
    simp [i', j', Nat.mod_eq_of_lt (show 1 < 2 * (n + 2) by omega)]
  have hrot : (modelGraph cfg idx).rot (cfg.dartEquiv idx i') =
      cfg.dartEquiv idx (finRotate (2 * (n + 2)) i') := by
    change ((cfg.dartEquiv idx).permCongr (finRotate (2 * (n + 2)))) (cfg.dartEquiv idx i') = _
    rw [Equiv.permCongr_apply, (cfg.dartEquiv idx).symm_apply_apply]
  rw [← hi_eq, hrot, hfr, hj_eq]

private def rotFun {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    ModelDart n → ModelDart n
  | none =>
    match idx.1 with
    | 0 => dartP
    | 1 => if _ : 0 < cfg.b then some (Sum.inr ⟨cfg.a, by have := cfg.sum_eq; omega⟩)
      else dartQ
    | 2 => dartQ
    | _ => if _ : 0 < cfg.c then
        some (Sum.inr ⟨cfg.a + cfg.b, by have := cfg.sum_eq; omega⟩)
      else dartR
  | some (Sum.inl ⟨0, _⟩) =>
    if _ : 0 < cfg.a then some (Sum.inr ⟨0, by have := cfg.sum_eq; omega⟩)
    else if idx.1 = 0 then dartX else dartP
  | some (Sum.inl ⟨1, _⟩) =>
    match idx.1 with
    | 1 => dartX
    | _ => if _ : 0 < cfg.b then some (Sum.inr ⟨cfg.a, by have := cfg.sum_eq; omega⟩)
      else if idx.1 = 2 then dartX else dartQ
  | some (Sum.inl ⟨2, _⟩) =>
    match idx.1 with
    | 3 => dartX
    | _ => if _ : 0 < cfg.c then
        some (Sum.inr ⟨cfg.a + cfg.b, by have := cfg.sum_eq; omega⟩)
      else dartR
  | some (Sum.inr j) =>
    if _ : j.1 + 1 < cfg.a then some (Sum.inr ⟨j.1 + 1, by have := cfg.sum_eq; omega⟩)
    else if _ : j.1 + 1 = cfg.a then if idx.1 = 0 then dartX else dartP
    else if _ : j.1 + 1 < cfg.a + cfg.b then
      some (Sum.inr ⟨j.1 + 1, by have := cfg.sum_eq; omega⟩)
    else if _ : j.1 + 1 = cfg.a + cfg.b then if idx.1 = 2 then dartX else dartQ
    else if _ : j.1 + 1 < 2 * n then some (Sum.inr ⟨j.1 + 1, by omega⟩)
    else dartR

private theorem rot_modelGraph_apply {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (w : ModelDart n) :
    (modelGraph cfg idx).rot w = rotFun cfg idx w := by
  have hsum := cfg.sum_eq
  rcases w with _ | (k | j)
  · fin_cases idx
    · exact rot_idx_eq cfg 0 (1 + cfg.a) (2 + cfg.a) (by omega)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (dartList_getElem?_mid1 cfg 0) (dartList_getElem?_mid2_01 cfg 0 (Or.inl rfl))
    · by_cases hb : 0 < cfg.b
      · simp only [rotFun, hb, ↓reduceDIte]
        exact rot_idx_eq cfg 1 (2 + cfg.a) (3 + cfg.a) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (dartList_getElem?_mid2_01 cfg 1 (Or.inr rfl))
          (by simpa [segBOff] using dartList_getElem?_segB cfg 1 0 hb)
      · have hb0 : cfg.b = 0 := by omega
        simp only [rotFun, hb, ↓reduceDIte]
        exact rot_idx_eq cfg 1 (2 + cfg.a) (3 + cfg.a + cfg.b) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (dartList_getElem?_mid2_01 cfg 1 (Or.inr rfl))
          (by simpa using dartList_getElem?_midEnd cfg 1)
    · exact rot_idx_eq cfg 2 (2 + cfg.a + cfg.b) (3 + cfg.a + cfg.b) (by omega)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (dartList_getElem?_midB_23 cfg 2 (Or.inl rfl)) (dartList_getElem?_midEnd cfg 2)
    · by_cases hc : 0 < cfg.c
      · simp only [rotFun, hc, ↓reduceDIte]
        exact rot_idx_eq cfg 3 (3 + cfg.a + cfg.b) (4 + cfg.a + cfg.b + 0) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (dartList_getElem?_midEnd cfg 3) (dartList_getElem?_segC cfg 3 0 hc)
      · simp only [rotFun, hc, ↓reduceDIte]
        exact rot_idx_eq cfg 3 (3 + cfg.a + cfg.b) 0 (by omega)
          (by rw [show 3 + cfg.a + cfg.b + 1 = 2 * (n + 2) by omega, Nat.mod_self])
          (dartList_getElem?_midEnd cfg 3) (dartList_getElem?_zero cfg 3)
  · fin_cases k
    · by_cases ha : 0 < cfg.a
      · simp only [rotFun, ha, ↓reduceDIte]
        exact rot_idx_eq cfg idx 0 1 (by omega) (by rw [Nat.mod_eq_of_lt (by omega)])
          (dartList_getElem?_zero cfg idx) (dartList_getElem?_segA cfg idx 0 ha)
      · have ha0 : cfg.a = 0 := by omega
        simp only [rotFun, ha, ↓reduceDIte]
        exact rot_idx_eq cfg idx 0 (1 + cfg.a) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (dartList_getElem?_zero cfg idx) (dartList_getElem?_mid1 cfg idx)
    · have h23 {i : Fin 4} (hi : i = 2 ∨ i = 3) :
          (modelGraph cfg i).rot dartP = rotFun cfg i dartP := by
        have hbo : segBOff i = 2 := by rcases hi with rfl | rfl <;> rfl
        have hmid1 : (cfg.dartList i)[1 + cfg.a]? = some dartP := by
          rcases hi with rfl | rfl <;> exact dartList_getElem?_mid1 cfg _
        by_cases hb : 0 < cfg.b
        · have hrf : rotFun cfg i dartP = some (Sum.inr ⟨cfg.a, by omega⟩) := by
            rcases hi with rfl | rfl <;> simp [rotFun, hb]
          rw [hrf]
          exact rot_idx_eq cfg i (1 + cfg.a) (2 + cfg.a) (by omega)
            (by rw [Nat.mod_eq_of_lt (by omega)]; omega) hmid1
            (by simpa [hbo] using dartList_getElem?_segB cfg i 0 hb)
        · have hb0 : cfg.b = 0 := by omega
          have hrf : rotFun cfg i dartP = if i = 2 then dartX else dartQ := by
            rcases hi with rfl | rfl <;> simp [rotFun, hb]
          have hii : (i.1 = 2) ↔ i = 2 := by rcases hi with rfl | rfl <;> decide
          rw [hrf]
          exact rot_idx_eq cfg i (1 + cfg.a) (2 + cfg.a + cfg.b) (by omega)
            (by rw [Nat.mod_eq_of_lt (by omega)]; omega) hmid1
            (by simpa [hii] using dartList_getElem?_midB_23 cfg i hi)
      fin_cases idx
      · by_cases hb : 0 < cfg.b
        · simp only [rotFun, hb, ↓reduceDIte]
          exact rot_idx_eq cfg 0 (2 + cfg.a) (3 + cfg.a) (by omega)
            (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
            (dartList_getElem?_mid2_01 cfg 0 (Or.inl rfl))
            (by simpa [segBOff] using dartList_getElem?_segB cfg 0 0 hb)
        · have hb0 : cfg.b = 0 := by omega
          simp only [rotFun, hb, ↓reduceDIte]
          exact rot_idx_eq cfg 0 (2 + cfg.a) (3 + cfg.a + cfg.b) (by omega)
            (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
            (dartList_getElem?_mid2_01 cfg 0 (Or.inl rfl))
            (by simpa using dartList_getElem?_midEnd cfg 0)
      · exact rot_idx_eq cfg 1 (1 + cfg.a) (2 + cfg.a) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (dartList_getElem?_mid1 cfg 1) (dartList_getElem?_mid2_01 cfg 1 (Or.inr rfl))
      · exact h23 (Or.inl rfl)
      · exact h23 (Or.inr rfl)
    · have h012 {i : Fin 4} (hi : i ≠ 3) :
          (modelGraph cfg i).rot dartQ = rotFun cfg i dartQ := by
        have hi' : i.1 ≠ 3 := fun h ↦ hi (Fin.ext h)
        by_cases hc : 0 < cfg.c
        · have hrf : rotFun cfg i dartQ = some (Sum.inr ⟨cfg.a + cfg.b, by omega⟩) := by
            fin_cases i <;> simp_all [rotFun]
          rw [hrf]
          exact rot_idx_eq cfg i (3 + cfg.a + cfg.b) (4 + cfg.a + cfg.b + 0) (by omega)
            (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
            (by simpa [hi'] using dartList_getElem?_midEnd cfg i)
            (dartList_getElem?_segC cfg i 0 hc)
        · have hrf : rotFun cfg i dartQ = dartR := by
            fin_cases i <;> simp_all [rotFun]
          rw [hrf]
          exact rot_idx_eq cfg i (3 + cfg.a + cfg.b) 0 (by omega)
            (by rw [show 3 + cfg.a + cfg.b + 1 = 2 * (n + 2) by omega, Nat.mod_self])
            (by simpa [hi'] using dartList_getElem?_midEnd cfg i) (dartList_getElem?_zero cfg i)
      fin_cases idx
      · exact h012 (by decide)
      · exact h012 (by decide)
      · exact h012 (by decide)
      · exact rot_idx_eq cfg 3 (2 + cfg.a + cfg.b) (3 + cfg.a + cfg.b) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (dartList_getElem?_midB_23 cfg 3 (Or.inr rfl)) (dartList_getElem?_midEnd cfg 3)
  · dsimp only [rotFun]
    by_cases h1 : j.1 + 1 < cfg.a
    · simp only [h1, ↓reduceDIte]
      exact rot_idx_eq cfg idx (1 + j.1) (1 + (j.1 + 1)) (by omega)
        (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (dartList_getElem?_segA cfg idx j.1 (by omega))
        (dartList_getElem?_segA cfg idx (j.1 + 1) h1)
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.1 + 1 = cfg.a
      · simp only [h2, ↓reduceDIte]
        exact rot_idx_eq cfg idx (1 + j.1) (1 + cfg.a) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          (dartList_getElem?_segA cfg idx j.1 (by omega)) (dartList_getElem?_mid1 cfg idx)
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : j.1 + 1 < cfg.a + cfg.b
        · simp only [h3, ↓reduceDIte]
          have hja : cfg.a ≤ j.1 := by omega
          exact rot_idx_eq cfg idx (segBOff idx + j.1) (segBOff idx + j.1 + 1)
            (by fin_cases idx <;> simp [segBOff] <;> omega)
            (by rw [Nat.mod_eq_of_lt (by fin_cases idx <;> simp [segBOff] <;> omega)])
            (by simpa [show segBOff idx + cfg.a + (j.1 - cfg.a) = segBOff idx + j.1 by omega,
              show cfg.a + (j.1 - cfg.a) = j.1 by omega] using
              dartList_getElem?_segB cfg idx (j.1 - cfg.a) (by omega))
            (by simpa [show segBOff idx + cfg.a + (j.1 + 1 - cfg.a) =
                  segBOff idx + j.1 + 1 by omega,
                show cfg.a + (j.1 + 1 - cfg.a) = j.1 + 1 by omega] using
              dartList_getElem?_segB cfg idx (j.1 + 1 - cfg.a) (by omega))
        · simp only [h3, ↓reduceDIte]
          by_cases h4 : j.1 + 1 = cfg.a + cfg.b
          · simp only [h4, ↓reduceDIte]
            have hja : cfg.a ≤ j.1 := by omega
            have hu : (cfg.dartList idx)[segBOff idx + j.1]? = some (some (Sum.inr j)) := by
              simpa [show segBOff idx + cfg.a + (j.1 - cfg.a) = segBOff idx + j.1 by omega,
                show cfg.a + (j.1 - cfg.a) = j.1 by omega] using
                dartList_getElem?_segB cfg idx (j.1 - cfg.a) (by omega)
            have hlt (i : Fin 4) : segBOff i + j.1 + 1 < 2 * (n + 2) := by
              fin_cases i <;> simp [segBOff] <;> omega
            fin_cases idx
            · exact rot_idx_eq cfg 0 (segBOff 0 + j.1) (3 + cfg.a + cfg.b)
                (Nat.lt_of_succ_lt (hlt 0))
                (by rw [Nat.mod_eq_of_lt (hlt 0)]; simp [segBOff]; omega)
                hu (dartList_getElem?_midEnd cfg 0)
            · exact rot_idx_eq cfg 1 (segBOff 1 + j.1) (3 + cfg.a + cfg.b)
                (Nat.lt_of_succ_lt (hlt 1))
                (by rw [Nat.mod_eq_of_lt (hlt 1)]; simp [segBOff]; omega)
                hu (dartList_getElem?_midEnd cfg 1)
            · exact rot_idx_eq cfg 2 (segBOff 2 + j.1) (2 + cfg.a + cfg.b)
                (Nat.lt_of_succ_lt (hlt 2))
                (by rw [Nat.mod_eq_of_lt (hlt 2)]; simp [segBOff]; omega)
                hu (dartList_getElem?_midB_23 cfg 2 (Or.inl rfl))
            · exact rot_idx_eq cfg 3 (segBOff 3 + j.1) (2 + cfg.a + cfg.b)
                (Nat.lt_of_succ_lt (hlt 3))
                (by rw [Nat.mod_eq_of_lt (hlt 3)]; simp [segBOff]; omega)
                hu (dartList_getElem?_midB_23 cfg 3 (Or.inr rfl))
          · simp only [h4, ↓reduceDIte]
            have hjab : cfg.a + cfg.b ≤ j.1 := by omega
            have hu : (cfg.dartList idx)[4 + j.1]? = some (some (Sum.inr j)) := by
              simpa [show 4 + cfg.a + cfg.b + (j.1 - (cfg.a + cfg.b)) = 4 + j.1 by omega,
                show cfg.a + cfg.b + (j.1 - (cfg.a + cfg.b)) = j.1 by omega] using
                dartList_getElem?_segC cfg idx (j.1 - (cfg.a + cfg.b)) (by omega)
            by_cases h5 : j.1 + 1 < 2 * n
            · simp only [h5, ↓reduceDIte]
              exact rot_idx_eq cfg idx (4 + j.1) (4 + j.1 + 1) (by omega)
                (by rw [Nat.mod_eq_of_lt (by omega)]) hu
                (by simpa [show 4 + cfg.a + cfg.b + (j.1 + 1 - (cfg.a + cfg.b)) =
                      4 + j.1 + 1 by omega,
                    show cfg.a + cfg.b + (j.1 + 1 - (cfg.a + cfg.b)) = j.1 + 1 by omega] using
                    dartList_getElem?_segC cfg idx (j.1 + 1 - (cfg.a + cfg.b)) (by omega))
            · simp only [h5, ↓reduceDIte]
              have hj2n : j.1 + 1 = 2 * n := by have := j.isLt; omega
              exact rot_idx_eq cfg idx (4 + j.1) 0 (by omega)
                (by rw [show 4 + j.1 + 1 = 2 * (n + 2) by omega, Nat.mod_self])
                hu (dartList_getElem?_zero cfg idx)

/-! ### 3. The 16 partial duals and 8 edge-sliding pairs -/

private abbrev ModelEdge {n : ℕ} (cfg : FourTermConfig n) : Type :=
  (modelGraph cfg 0).Edge

private noncomputable def modelEdgeOf {n : ℕ} (cfg : FourTermConfig n) (d : ModelDart n) :
    ModelEdge cfg :=
  (modelGraph cfg 0).edgeOf d

private theorem modelEdgeOf_eq_iff {n : ℕ} (cfg : FourTermConfig n) {d d' : ModelDart n} :
    modelEdgeOf cfg d = modelEdgeOf cfg d' ↔
      d = d' ∨ d = (modelMatching cfg.matching).val d' :=
  (modelGraph cfg 0).edgeOf_eq_edgeOf_iff (d := d) (d' := d')

private noncomputable def edgeOne {n : ℕ} (cfg : FourTermConfig n) : ModelEdge cfg :=
  modelEdgeOf cfg dartX

private noncomputable def edgeTwo {n : ℕ} (cfg : FourTermConfig n) : ModelEdge cfg :=
  modelEdgeOf cfg dartP

private theorem edgeOf_dartX {n : ℕ} (cfg : FourTermConfig n) :
    modelEdgeOf cfg dartX = edgeOne cfg := rfl

private theorem edgeOf_dartR {n : ℕ} (cfg : FourTermConfig n) :
    modelEdgeOf cfg dartR = edgeOne cfg := by
  change modelEdgeOf cfg dartR = modelEdgeOf cfg dartX
  rw [modelEdgeOf_eq_iff, modelMatching_none]
  exact Or.inr rfl

private theorem edgeOf_dartP {n : ℕ} (cfg : FourTermConfig n) :
    modelEdgeOf cfg dartP = edgeTwo cfg := rfl

private theorem edgeOf_dartQ {n : ℕ} (cfg : FourTermConfig n) :
    modelEdgeOf cfg dartQ = edgeTwo cfg := by
  change modelEdgeOf cfg dartQ = modelEdgeOf cfg dartP
  rw [modelEdgeOf_eq_iff, modelMatching_inl_one]
  exact Or.inr rfl

private theorem edgeOne_ne_edgeTwo {n : ℕ} (cfg : FourTermConfig n) :
    edgeOne cfg ≠ edgeTwo cfg := by
  intro h
  rw [edgeOne, edgeTwo, modelEdgeOf_eq_iff, modelMatching_inl_one] at h
  rcases h with h | h <;> simp at h

private theorem edgeOf_inr_ne_edgeOne {n : ℕ} (cfg : FourTermConfig n) (j : Fin (2 * n)) :
    modelEdgeOf cfg (some (Sum.inr j)) ≠ edgeOne cfg := by
  intro h
  rw [edgeOne, modelEdgeOf_eq_iff, modelMatching_none] at h
  rcases h with h | h <;> simp at h

private theorem edgeOf_inr_ne_edgeTwo {n : ℕ} (cfg : FourTermConfig n) (j : Fin (2 * n)) :
    modelEdgeOf cfg (some (Sum.inr j)) ≠ edgeTwo cfg := by
  intro h
  rw [edgeTwo, modelEdgeOf_eq_iff, modelMatching_inl_one] at h
  rcases h with h | h <;> simp at h

private noncomputable def toggleEdges {n : ℕ} (cfg : FourTermConfig n) (b₁ b₂ : Bool) :
    Finset (ModelEdge cfg) :=
  (if b₁ then {edgeOne cfg} else ∅) ∪ (if b₂ then {edgeTwo cfg} else ∅)

private theorem mem_toggleEdges_iff {n : ℕ} (cfg : FourTermConfig n) (b₁ b₂ : Bool)
    {e : ModelEdge cfg} :
    e ∈ toggleEdges cfg b₁ b₂ ↔
      (b₁ = true ∧ e = edgeOne cfg) ∨ (b₂ = true ∧ e = edgeTwo cfg) := by
  cases b₁ <;> cases b₂ <;> simp [toggleEdges]

private theorem mem_toggleEdges_edgeOne {n : ℕ} (cfg : FourTermConfig n) (b₁ b₂ : Bool) :
    edgeOne cfg ∈ toggleEdges cfg b₁ b₂ ↔ b₁ = true := by
  simp [mem_toggleEdges_iff, edgeOne_ne_edgeTwo]

private theorem mem_toggleEdges_edgeTwo {n : ℕ} (cfg : FourTermConfig n) (b₁ b₂ : Bool) :
    edgeTwo cfg ∈ toggleEdges cfg b₁ b₂ ↔ b₂ = true := by
  simp [mem_toggleEdges_iff, (edgeOne_ne_edgeTwo cfg).symm]

private def toggleInv {n : ℕ} (b₁ b₂ : Bool) : ModelDart n → ModelDart n
  | none => if b₁ then dartR else dartX
  | some (Sum.inl ⟨0, _⟩) => if b₁ then dartX else dartR
  | some (Sum.inl ⟨1, _⟩) => if b₂ then dartQ else dartP
  | some (Sum.inl ⟨2, _⟩) => if b₂ then dartP else dartQ
  | some (Sum.inr j) => some (Sum.inr j)

private theorem edgeSubsetInv_toggleEdges {n : ℕ} (cfg : FourTermConfig n)
    (b₁ b₂ : Bool) (u : ModelDart n) :
    (modelGraph cfg 0).edgeSubsetInv (toggleEdges cfg b₁ b₂) u = toggleInv b₁ b₂ u := by
  change (if modelEdgeOf cfg u ∈ toggleEdges cfg b₁ b₂ then
      (modelMatching cfg.matching).val u else u) = toggleInv b₁ b₂ u
  rcases u with _ | (k | j)
  · change (if edgeOne cfg ∈ toggleEdges cfg b₁ b₂ then
        (modelMatching cfg.matching).val dartX else dartX) = _
    simp only [mem_toggleEdges_edgeOne, modelMatching_none]
    cases b₁ <;> rfl
  · fin_cases k
    · change (if modelEdgeOf cfg dartR ∈ toggleEdges cfg b₁ b₂ then
          (modelMatching cfg.matching).val dartR else dartR) = _
      simp only [edgeOf_dartR, mem_toggleEdges_edgeOne, modelMatching_inl_zero]
      cases b₁ <;> rfl
    · change (if modelEdgeOf cfg dartP ∈ toggleEdges cfg b₁ b₂ then
          (modelMatching cfg.matching).val dartP else dartP) = _
      simp only [edgeOf_dartP, mem_toggleEdges_edgeTwo, modelMatching_inl_one]
      cases b₂ <;> rfl
    · change (if modelEdgeOf cfg dartQ ∈ toggleEdges cfg b₁ b₂ then
          (modelMatching cfg.matching).val dartQ else dartQ) = _
      simp only [edgeOf_dartQ, mem_toggleEdges_edgeTwo, modelMatching_inl_two]
      cases b₂ <;> rfl
  · have hnot : modelEdgeOf cfg (some (Sum.inr j)) ∉ toggleEdges cfg b₁ b₂ := by
      rw [mem_toggleEdges_iff]
      rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact edgeOf_inr_ne_edgeOne cfg j h
      · exact edgeOf_inr_ne_edgeTwo cfg j h
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    rfl

private noncomputable def modelPD {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (b₁ b₂ : Bool) : RibbonGraph.{0} :=
  (modelGraph cfg idx).partialDual (toggleEdges cfg b₁ b₂)

private theorem rot_modelPD_apply {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (b₁ b₂ : Bool) (w : ModelDart n) :
    (modelPD cfg idx b₁ b₂).rot w = toggleInv b₁ b₂ (rotFun cfg idx w) := by
  have h1 : (modelPD cfg idx b₁ b₂).rot w =
      (modelGraph cfg 0).edgeSubsetInv (toggleEdges cfg b₁ b₂) ((modelGraph cfg idx).rot w) := rfl
  exact h1.trans ((congrArg ((modelGraph cfg 0).edgeSubsetInv (toggleEdges cfg b₁ b₂))
    (rot_modelGraph_apply cfg idx w)).trans
    (edgeSubsetInv_toggleEdges cfg b₁ b₂ (rotFun cfg idx w)))

private theorem modelPD_slideEdge_eq {n : ℕ} (cfg : FourTermConfig n)
    {i j : Fin 4} {b₁ b₂ : Bool} {d y z : ModelDart n}
    (hy : (modelPD cfg i b₁ b₂).rot d = y)
    (hz : (modelMatching cfg.matching).val y = z)
    (h : ∀ w : ModelDart n,
      Equiv.swap d y ((modelPD cfg i b₁ b₂).rot (Equiv.swap d z w)) =
        (modelPD cfg j b₁ b₂).rot w) :
    (modelPD cfg i b₁ b₂).slideEdge d = modelPD cfg j b₁ b₂ := by
  have hrot_eq : ((modelPD cfg i b₁ b₂).slideEdge d).rot = (modelPD cfg j b₁ b₂).rot := by
    ext w
    change Equiv.swap d ((modelPD cfg i b₁ b₂).rot d)
        ((modelPD cfg i b₁ b₂).rot (Equiv.swap d ((modelPD cfg i b₁ b₂).edgeRev
          ((modelPD cfg i b₁ b₂).rot d)) w)) =
      (modelPD cfg j b₁ b₂).rot w
    have hev : (modelPD cfg i b₁ b₂).edgeRev y = z := hz
    rw [hy, hev]
    exact h w
  exact congrArg (fun r ↦ RibbonGraph.mk (ModelDart n) inferInstance inferInstance r
    (modelMatching cfg.matching).val (modelMatching cfg.matching).prop) hrot_eq

private abbrev SpecDart : Type := Fin 4 ⊕ Fin 3

private def toModelDart {n : ℕ} : Fin 4 → ModelDart n
  | ⟨0, _⟩ => dartX
  | ⟨1, _⟩ => dartR
  | ⟨2, _⟩ => dartP
  | ⟨3, _⟩ => dartQ

private theorem toModelDart_injective {n : ℕ} : Function.Injective (@toModelDart n) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | simp [toModelDart] at h

private theorem toModelDart_ne_inr {n : ℕ} (s : Fin 4) (u : Fin (2 * n)) :
    toModelDart s ≠ some (Sum.inr u) := by
  fin_cases s <;> simp [toModelDart]

private def toSpecModel {n : ℕ} (cfg : FourTermConfig n) : SpecDart → ModelDart n
  | Sum.inl x => toModelDart x
  | Sum.inr ⟨0, _⟩ =>
    if _ : 0 < cfg.a then some (Sum.inr ⟨0, by have := cfg.sum_eq; omega⟩) else dartX
  | Sum.inr ⟨1, _⟩ =>
    if _ : 0 < cfg.b then some (Sum.inr ⟨cfg.a, by have := cfg.sum_eq; omega⟩) else dartX
  | Sum.inr ⟨2, _⟩ =>
    if _ : 0 < cfg.c then some (Sum.inr ⟨cfg.a + cfg.b, by have := cfg.sum_eq; omega⟩) else dartX

private def specToggle (b₁ b₂ : Bool) : SpecDart → SpecDart
  | Sum.inl ⟨0, _⟩ => Sum.inl (if b₁ then 1 else 0)
  | Sum.inl ⟨1, _⟩ => Sum.inl (if b₁ then 0 else 1)
  | Sum.inl ⟨2, _⟩ => Sum.inl (if b₂ then 3 else 2)
  | Sum.inl ⟨3, _⟩ => Sum.inl (if b₂ then 2 else 3)
  | Sum.inr k => Sum.inr k

private def specRot (idx : Fin 4) (ha hb hc : Bool) : Fin 4 → SpecDart
  | ⟨0, _⟩ =>
    match idx.1 with
    | 0 => Sum.inl 2
    | 1 => if hb then Sum.inr 1 else Sum.inl 3
    | 2 => Sum.inl 3
    | _ => if hc then Sum.inr 2 else Sum.inl 1
  | ⟨1, _⟩ => if ha then Sum.inr 0 else if idx.1 = 0 then Sum.inl 0 else Sum.inl 2
  | ⟨2, _⟩ =>
    match idx.1 with
    | 1 => Sum.inl 0
    | _ => if hb then Sum.inr 1 else if idx.1 = 2 then Sum.inl 0 else Sum.inl 3
  | ⟨3, _⟩ =>
    match idx.1 with
    | 3 => Sum.inl 0
    | _ => if hc then Sum.inr 2 else Sum.inl 1

private def specValid (ha hb hc : Bool) : SpecDart → Bool
  | Sum.inl _ => true
  | Sum.inr ⟨0, _⟩ => ha
  | Sum.inr ⟨1, _⟩ => hb
  | Sum.inr ⟨2, _⟩ => hc

private theorem specRot_valid (idx : Fin 4) (ha hb hc : Bool) (w : Fin 4) :
    specValid ha hb hc (specRot idx ha hb hc w) = true := by
  revert idx ha hb hc w
  decide

private theorem specToggle_valid (ha hb hc b₁ b₂ : Bool) (s : SpecDart)
    (hs : specValid ha hb hc s = true) :
    specValid ha hb hc (specToggle b₁ b₂ s) = true := by
  revert ha hb hc b₁ b₂ s hs
  decide

private theorem toSpecModel_specToggle {n : ℕ} (cfg : FourTermConfig n) (b₁ b₂ : Bool)
    {s : SpecDart}
    (hs : specValid (decide (0 < cfg.a)) (decide (0 < cfg.b)) (decide (0 < cfg.c)) s = true) :
    toSpecModel cfg (specToggle b₁ b₂ s) = toggleInv b₁ b₂ (toSpecModel cfg s) := by
  rcases s with x | k
  · fin_cases x <;> cases b₁ <;> cases b₂ <;> rfl
  · fin_cases k <;> simp only [specValid, decide_eq_true_eq] at hs <;>
      simp [specToggle, toSpecModel, hs, toggleInv]

private theorem toSpecModel_swap {n : ℕ} (cfg : FourTermConfig n) (d y : Fin 4) {s : SpecDart}
    (hs : specValid (decide (0 < cfg.a)) (decide (0 < cfg.b)) (decide (0 < cfg.c)) s = true) :
    toSpecModel cfg (Equiv.swap (Sum.inl d) (Sum.inl y) s) =
      Equiv.swap (toModelDart d) (toModelDart y) (toSpecModel cfg s) := by
  rcases s with x | k
  · by_cases hxd : x = d
    · subst hxd; simp [toSpecModel]
    · by_cases hxy : x = y
      · subst hxy; simp [toSpecModel]
      · have hne : Equiv.swap (Sum.inl d) (Sum.inl y) (Sum.inl x : SpecDart) = Sum.inl x :=
          Equiv.swap_apply_of_ne_of_ne (by simp [hxd]) (by simp [hxy])
        rw [hne]
        exact (Equiv.swap_apply_of_ne_of_ne (toModelDart_injective.ne hxd)
          (toModelDart_injective.ne hxy)).symm
  · have hne : Equiv.swap (Sum.inl d) (Sum.inl y) (Sum.inr k : SpecDart) = Sum.inr k :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    rw [hne]
    fin_cases k <;> simp only [specValid, decide_eq_true_eq] at hs <;>
      simp only [toSpecModel, hs, ↓reduceDIte] <;>
      exact (Equiv.swap_apply_of_ne_of_ne (toModelDart_ne_inr d _).symm
        (toModelDart_ne_inr y _).symm).symm

private theorem rotFun_toModelDart {n : ℕ} (cfg : FourTermConfig n) (idx w : Fin 4) :
    rotFun cfg idx (toModelDart w) =
      toSpecModel cfg (specRot idx (decide (0 < cfg.a)) (decide (0 < cfg.b))
        (decide (0 < cfg.c)) w) := by
  fin_cases w
  · fin_cases idx
    · rfl
    · by_cases hb : 0 < cfg.b <;> simp [toModelDart, rotFun, specRot, toSpecModel, hb]
    · rfl
    · by_cases hc : 0 < cfg.c <;> simp [toModelDart, rotFun, specRot, toSpecModel, hc]
  · by_cases ha : 0 < cfg.a <;> fin_cases idx <;>
      simp [toModelDart, rotFun, specRot, toSpecModel, ha]
  · by_cases hb : 0 < cfg.b <;> fin_cases idx <;>
      simp [toModelDart, rotFun, specRot, toSpecModel, hb]
  · by_cases hc : 0 < cfg.c <;> fin_cases idx <;>
      simp [toModelDart, rotFun, specRot, toSpecModel, hc]

private theorem swap_toggleInv_inr {n : ℕ} {d y : ModelDart n}
    (hd : ∀ u, d ≠ some (Sum.inr u)) (hy : ∀ u, y ≠ some (Sum.inr u))
    (b₁ b₂ : Bool) (u : Fin (2 * n)) :
    Equiv.swap d y (toggleInv b₁ b₂ (some (Sum.inr u))) = toggleInv b₁ b₂ (some (Sum.inr u)) := by
  simp only [toggleInv]
  exact Equiv.swap_apply_of_ne_of_ne (hd u).symm (hy u).symm

private theorem modelPD_pair_of_spec {n : ℕ} (cfg : FourTermConfig n)
    {i j : Fin 4} {b₁ b₂ : Bool} {d y z : Fin 4}
    (hz : (modelMatching cfg.matching).val (toModelDart y) = toModelDart z)
    (hok :
      (∀ ha hb hc : Bool, specToggle b₁ b₂ (specRot i ha hb hc d) = Sum.inl y) ∧
      (∀ (ha hb hc : Bool) (w : Fin 4),
        Equiv.swap (Sum.inl d) (Sum.inl y)
          (specToggle b₁ b₂ (specRot i ha hb hc (Equiv.swap d z w))) =
        specToggle b₁ b₂ (specRot j ha hb hc w)) ∧
      (Equiv.swap (Sum.inl d) (Sum.inl y)
        (specToggle b₁ b₂ (Sum.inl (if i = 0 then 0 else 2))) =
        specToggle b₁ b₂ (Sum.inl (if j = 0 then 0 else 2))) ∧
      (Equiv.swap (Sum.inl d) (Sum.inl y)
        (specToggle b₁ b₂ (Sum.inl (if i = 2 then 0 else 3))) =
        specToggle b₁ b₂ (Sum.inl (if j = 2 then 0 else 3))) ∧
      (Equiv.swap (Sum.inl d) (Sum.inl y) (specToggle b₁ b₂ (Sum.inl 1)) =
        specToggle b₁ b₂ (Sum.inl 1))) :
    (modelPD cfg i b₁ b₂).slideEdge (toModelDart d) = modelPD cfg j b₁ b₂ ∧
      (modelPD cfg i b₁ b₂).rot (toModelDart d) = toModelDart y := by
  let ha := decide (0 < cfg.a)
  let hb := decide (0 < cfg.b)
  let hc := decide (0 < cfg.c)
  have hrot : (modelPD cfg i b₁ b₂).rot (toModelDart d) = toModelDart y := by
    rw [rot_modelPD_apply, rotFun_toModelDart,
      ← toSpecModel_specToggle cfg b₁ b₂ (specRot_valid i ha hb hc d), hok.1 ha hb hc]
    rfl
  refine ⟨modelPD_slideEdge_eq cfg hrot hz fun w ↦ ?_, hrot⟩
  have hfin (s : Fin 4) :
      Equiv.swap (toModelDart (n := n) d) (toModelDart (n := n) y)
          ((modelPD cfg i b₁ b₂).rot
            (Equiv.swap (toModelDart (n := n) d) (toModelDart (n := n) z)
              (toModelDart (n := n) s))) =
        (modelPD cfg j b₁ b₂).rot (toModelDart (n := n) s) := by
    have hsw : (Equiv.swap (Sum.inl d) (Sum.inl z) (Sum.inl s) : SpecDart) =
        Sum.inl (Equiv.swap d z s) :=
      (by decide : ∀ a b c : Fin 4,
        (Equiv.swap (Sum.inl a) (Sum.inl b) (Sum.inl c) : SpecDart) =
          Sum.inl (Equiv.swap a b c)) d z s
    have hswap :
        Equiv.swap (toModelDart (n := n) d) (toModelDart (n := n) z) (toModelDart (n := n) s) =
          toModelDart (n := n) (Equiv.swap d z s) := by
      have h := (toSpecModel_swap cfg d z (s := Sum.inl s) rfl).symm
      rwa [hsw] at h
    rw [hswap, rot_modelPD_apply, rot_modelPD_apply, rotFun_toModelDart, rotFun_toModelDart,
      ← toSpecModel_specToggle cfg b₁ b₂ (specRot_valid i ha hb hc _),
      ← toSpecModel_specToggle cfg b₁ b₂ (specRot_valid j ha hb hc _),
      ← toSpecModel_swap cfg d y (specToggle_valid ha hb hc b₁ b₂ _ (specRot_valid i ha hb hc _)),
      hok.2.1 ha hb hc s]
  rcases w with _ | (k | u)
  · exact hfin 0
  · have hwk : (some (Sum.inl k) : ModelDart n) =
        toModelDart (n := n) ⟨k.1 + 1, by omega⟩ := by fin_cases k <;> rfl
    rw [hwk]
    exact hfin _
  · have hd := toModelDart_ne_inr (n := n) d
    have hy' := toModelDart_ne_inr (n := n) y
    have hz' := toModelDart_ne_inr (n := n) z
    have hconst {a₁ a₂ : Fin 4}
        (heq : Equiv.swap (Sum.inl d) (Sum.inl y) (specToggle b₁ b₂ (Sum.inl a₁)) =
          specToggle b₁ b₂ (Sum.inl a₂)) :
        Equiv.swap (toModelDart (n := n) d) (toModelDart (n := n) y)
            (toggleInv b₁ b₂ (toSpecModel cfg (Sum.inl a₁))) =
          toggleInv b₁ b₂ (toSpecModel cfg (Sum.inl a₂)) := by
      have hstep := congrArg (toSpecModel cfg) heq
      rw [toSpecModel_swap cfg d y (specToggle_valid ha hb hc b₁ b₂ _ rfl),
        toSpecModel_specToggle cfg b₁ b₂ rfl, toSpecModel_specToggle cfg b₁ b₂ rfl] at hstep
      exact hstep
    rw [Equiv.swap_apply_of_ne_of_ne (hd u).symm (hz' u).symm]
    simp only [rot_modelPD_apply, rotFun]
    by_cases h1 : u.1 + 1 < cfg.a
    · simp only [h1, ↓reduceDIte]; exact swap_toggleInv_inr hd hy' b₁ b₂ _
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : u.1 + 1 = cfg.a
      · simp only [h2, ↓reduceDIte]
        have hc := hconst hok.2.2.1
        rw [toSpecModel, toSpecModel, apply_ite toModelDart, apply_ite toModelDart] at hc
        simpa [toModelDart] using hc
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : u.1 + 1 < cfg.a + cfg.b
        · simp only [h3, ↓reduceDIte]; exact swap_toggleInv_inr hd hy' b₁ b₂ _
        · simp only [h3, ↓reduceDIte]
          by_cases h4 : u.1 + 1 = cfg.a + cfg.b
          · simp only [h4, ↓reduceDIte]
            have hc := hconst hok.2.2.2.1
            rw [toSpecModel, toSpecModel, apply_ite toModelDart, apply_ite toModelDart] at hc
            simpa [toModelDart, Fin.ext_iff] using hc
          · simp only [h4, ↓reduceDIte]
            by_cases h5 : u.1 + 1 < 2 * n
            · simp only [h5, ↓reduceDIte]; exact swap_toggleInv_inr hd hy' b₁ b₂ _
            · simp only [h5, ↓reduceDIte]
              simpa [toSpecModel, toModelDart] using hconst hok.2.2.2.2

private theorem modelPD_pair00_a {n : ℕ} (cfg : FourTermConfig n) :
    (modelPD cfg 0 false false).slideEdge dartX = modelPD cfg 3 false false ∧
      (modelPD cfg 0 false false).rot dartX = dartP :=
  modelPD_pair_of_spec cfg (i := 0) (j := 3) (b₁ := false) (b₂ := false) (d := 0) (y := 2)
    (z := 3) (modelMatching_inl_one cfg.matching) (by decide)

private theorem modelPD_pair00_b {n : ℕ} (cfg : FourTermConfig n) :
    (modelPD cfg 2 false false).slideEdge dartX = modelPD cfg 1 false false ∧
      (modelPD cfg 2 false false).rot dartX = dartQ :=
  modelPD_pair_of_spec cfg (i := 2) (j := 1) (b₁ := false) (b₂ := false) (d := 0) (y := 3)
    (z := 2) (modelMatching_inl_two cfg.matching) (by decide)

private theorem modelPD_pair10_a {n : ℕ} (cfg : FourTermConfig n) :
    (modelPD cfg 1 true false).slideEdge dartP = modelPD cfg 0 true false ∧
      (modelPD cfg 1 true false).rot dartP = dartR :=
  modelPD_pair_of_spec cfg (i := 1) (j := 0) (b₁ := true) (b₂ := false) (d := 2) (y := 1)
    (z := 0) (modelMatching_inl_zero cfg.matching) (by decide)

private theorem modelPD_pair10_b {n : ℕ} (cfg : FourTermConfig n) :
    (modelPD cfg 3 true false).slideEdge dartQ = modelPD cfg 2 true false ∧
      (modelPD cfg 3 true false).rot dartQ = dartR :=
  modelPD_pair_of_spec cfg (i := 3) (j := 2) (b₁ := true) (b₂ := false) (d := 3) (y := 1)
    (z := 0) (modelMatching_inl_zero cfg.matching) (by decide)

private theorem modelPD_pair01_a {n : ℕ} (cfg : FourTermConfig n) :
    (modelPD cfg 0 false true).slideEdge dartX = modelPD cfg 1 false true ∧
      (modelPD cfg 0 false true).rot dartX = dartQ :=
  modelPD_pair_of_spec cfg (i := 0) (j := 1) (b₁ := false) (b₂ := true) (d := 0) (y := 3)
    (z := 2) (modelMatching_inl_two cfg.matching) (by decide)

private theorem modelPD_pair01_b {n : ℕ} (cfg : FourTermConfig n) :
    (modelPD cfg 2 false true).slideEdge dartX = modelPD cfg 3 false true ∧
      (modelPD cfg 2 false true).rot dartX = dartP :=
  modelPD_pair_of_spec cfg (i := 2) (j := 3) (b₁ := false) (b₂ := true) (d := 0) (y := 2)
    (z := 3) (modelMatching_inl_one cfg.matching) (by decide)

private theorem modelPD_pair11_a {n : ℕ} (cfg : FourTermConfig n) :
    (modelPD cfg 3 true true).slideEdge dartQ = modelPD cfg 0 true true ∧
      (modelPD cfg 3 true true).rot dartQ = dartR :=
  modelPD_pair_of_spec cfg (i := 3) (j := 0) (b₁ := true) (b₂ := true) (d := 3) (y := 1)
    (z := 0) (modelMatching_inl_zero cfg.matching) (by decide)

private theorem modelPD_pair11_b {n : ℕ} (cfg : FourTermConfig n) :
    (modelPD cfg 1 true true).slideEdge dartP = modelPD cfg 2 true true ∧
      (modelPD cfg 1 true true).rot dartP = dartR :=
  modelPD_pair_of_spec cfg (i := 1) (j := 2) (b₁ := true) (b₂ := true) (d := 2) (y := 1)
    (z := 0) (modelMatching_inl_zero cfg.matching) (by decide)

/-! ### 4. Four-term cancellation and main theorem -/

private noncomputable def edgeSubsetEquiv {n : ℕ} (cfg : FourTermConfig n) :
    Finset {e : ModelEdge cfg // e ≠ edgeOne cfg ∧ e ≠ edgeTwo cfg} × Bool × Bool ≃
      Finset (ModelEdge cfg) where
  toFun p := p.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ toggleEdges cfg p.2.1 p.2.2
  invFun B :=
    (B.subtype fun e ↦ e ≠ edgeOne cfg ∧ e ≠ edgeTwo cfg,
      decide (edgeOne cfg ∈ B), decide (edgeTwo cfg ∈ B))
  left_inv p := by
    rcases p with ⟨A, b₁, b₂⟩
    have hsub :
        (A.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ toggleEdges cfg b₁ b₂).subtype
            (fun e ↦ e ≠ edgeOne cfg ∧ e ≠ edgeTwo cfg) = A := by
      ext ⟨e, he⟩
      simp only [Finset.mem_subtype, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro (⟨⟨x, hx⟩, hxA, hxe⟩ | htoggle)
        · cases hxe; exact hxA
        · rw [mem_toggleEdges_iff] at htoggle
          rcases htoggle with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact False.elim (he.1 rfl)
          · exact False.elim (he.2 rfl)
      · intro heA
        exact Or.inl ⟨⟨e, he⟩, heA, rfl⟩
    have hnot_map {e₀ : ModelEdge cfg} (he₀ : e₀ = edgeOne cfg ∨ e₀ = edgeTwo cfg) :
        e₀ ∉ A.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨⟨e, he⟩, _, rfl⟩
      rcases he₀ with h | h <;> [exact he.1 h; exact he.2 h]
    have h1 : decide (edgeOne cfg ∈
        A.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ toggleEdges cfg b₁ b₂) = b₁ := by
      simp [hnot_map (Or.inl rfl), mem_toggleEdges_edgeOne]
    have h2 : decide (edgeTwo cfg ∈
        A.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ toggleEdges cfg b₁ b₂) = b₂ := by
      simp [hnot_map (Or.inr rfl), mem_toggleEdges_edgeTwo]
    exact Prod.ext hsub (Prod.ext h1 h2)
  right_inv B := by
    ext e
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_subtype,
      Function.Embedding.coeFn_mk]
    by_cases h1 : e = edgeOne cfg
    · subst h1; simp [mem_toggleEdges_edgeOne]
    · by_cases h2 : e = edgeTwo cfg
      · subst h2; simp [mem_toggleEdges_edgeTwo]
      · have hnot : e ∉ toggleEdges cfg (decide (edgeOne cfg ∈ B))
            (decide (edgeTwo cfg ∈ B)) := by
          simp [mem_toggleEdges_iff, h1, h2]
        simp [h1, h2, hnot]

private theorem partialDual_surfaceGenus_heq {M₁ M₂ : RibbonGraph.{0}} (hM : M₁ = M₂)
    {A₁ : Finset M₁.Edge} {A₂ : Finset M₂.Edge} (hA : HEq A₁ A₂) :
    (M₁.partialDual A₁).surfaceGenus = (M₂.partialDual A₂).surfaceGenus := by
  subst hM
  cases eq_of_heq hA
  rfl

private theorem surfaceGenus_partialDual_eq_of_slideEdge {n : ℕ} (cfg : FourTermConfig n)
    {i j : Fin 4} {b₁ b₂ : Bool} {d : ModelDart n}
    (hslide : (modelPD cfg i b₁ b₂).slideEdge d = modelPD cfg j b₁ b₂)
    (hd : modelEdgeOf cfg d = edgeOne cfg ∨ modelEdgeOf cfg d = edgeTwo cfg)
    (hrot : modelEdgeOf cfg ((modelPD cfg i b₁ b₂).rot d) = edgeOne cfg ∨
            modelEdgeOf cfg ((modelPD cfg i b₁ b₂).rot d) = edgeTwo cfg)
    (A_rest : Finset {e : ModelEdge cfg // e ≠ edgeOne cfg ∧ e ≠ edgeTwo cfg}) :
    ((modelPD cfg i b₁ b₂).partialDual
        (A_rest.map ⟨Subtype.val, Subtype.val_injective⟩)).surfaceGenus =
      ((modelPD cfg j b₁ b₂).partialDual
        (A_rest.map ⟨Subtype.val, Subtype.val_injective⟩)).surfaceGenus := by
  let A' : Finset (ModelEdge cfg) := A_rest.map ⟨Subtype.val, Subtype.val_injective⟩
  have hnotA : ∀ e : ModelEdge cfg, e = edgeOne cfg ∨ e = edgeTwo cfg → e ∉ A' := by
    intro e he hmem
    simp only [A', Finset.mem_map, Function.Embedding.coeFn_mk] at hmem
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := hmem
    rcases he with rfl | rfl
    · exact hx.1 rfl
    · exact hx.2 rfl
  have hd_not : (modelPD cfg i b₁ b₂).edgeOf d ∉ (A' : Finset (modelPD cfg i b₁ b₂).Edge) :=
    hnotA _ hd
  have hrot_not : (modelPD cfg i b₁ b₂).edgeOf ((modelPD cfg i b₁ b₂).rot d) ∉
      (A' : Finset (modelPD cfg i b₁ b₂).Edge) :=
    hnotA _ hrot
  have hcomm := slideEdge_partialDual (modelPD cfg i b₁ b₂) A' d hd_not hrot_not
  have hsg := ((modelPD cfg i b₁ b₂).partialDual A').surfaceGenus_slideEdge d
  have hpd_sg := partialDual_surfaceGenus_heq hslide
    (A₁ := (A' : Finset ((modelPD cfg i b₁ b₂).slideEdge d).Edge))
    (A₂ := (A' : Finset (modelPD cfg j b₁ b₂).Edge)) HEq.rfl
  exact hsg.symm.trans ((congrArg RibbonGraph.surfaceGenus hcomm).trans hpd_sg)

/-- Alternating four-term cancellation of the partial-dual genus polynomial on every four-term
configuration `cfg : Combinatorics.FourTermConfig n`. -/
theorem partialDualGenusPoly_fourTerm {n : ℕ} (cfg : FourTermConfig n) :
    (cfg.chordDiagram 0).partialDualGenusPoly - (cfg.chordDiagram 1).partialDualGenusPoly +
      (cfg.chordDiagram 2).partialDualGenusPoly - (cfg.chordDiagram 3).partialDualGenusPoly =
      0 := by
  rw [← partialDualGenusPoly_modelGraph cfg 0, ← partialDualGenusPoly_modelGraph cfg 1,
      ← partialDualGenusPoly_modelGraph cfg 2, ← partialDualGenusPoly_modelGraph cfg 3]
  let Rest := Finset {e : ModelEdge cfg // e ≠ edgeOne cfg ∧ e ≠ edgeTwo cfg}
  let term : Fin 4 → Rest → Bool → Bool → Polynomial ℤ := fun idx A_rest b₁ b₂ ↦
    (Polynomial.X : Polynomial ℤ) ^
      ((modelPD cfg idx b₁ b₂).partialDual
        (A_rest.map ⟨Subtype.val, Subtype.val_injective⟩)).surfaceGenus
  have hsum (idx : Fin 4) :
      (modelGraph cfg idx).partialDualGenusPoly =
        ∑ A_rest : Rest, ∑ b₁ : Bool, ∑ b₂ : Bool, term idx A_rest b₁ b₂ := by
    rw [RibbonGraph.partialDualGenusPoly_def]
    let eIdx : Finset (ModelEdge cfg) ≃ Finset (modelGraph cfg idx).Edge := Equiv.refl _
    let eAll := (edgeSubsetEquiv cfg).trans eIdx
    rw [← Fintype.sum_equiv eAll
      (fun p ↦ (Polynomial.X : Polynomial ℤ) ^
        ((modelGraph cfg idx).partialDual (eAll p)).surfaceGenus)
      (fun A : Finset (modelGraph cfg idx).Edge ↦
        (Polynomial.X : Polynomial ℤ) ^ ((modelGraph cfg idx).partialDual A).surfaceGenus)
      (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A_rest _ ↦
      Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    let T : Finset (modelGraph cfg idx).Edge := toggleEdges cfg b₁ b₂
    let A' : Finset (modelGraph cfg idx).Edge := A_rest.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj0 : Disjoint (toggleEdges cfg b₁ b₂)
        (A_rest.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      rw [Finset.disjoint_left]
      intro e he hmem
      rw [mem_toggleEdges_iff] at he
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hmem
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := hmem
      rcases he with ⟨_, h1⟩ | ⟨_, h2⟩ <;> [exact hx.1 h1; exact hx.2 h2]
    have hdisj : Disjoint T A' := hdisj0
    rw [show eAll (A_rest, b₁, b₂) = T ∪ A' from Finset.union_comm _ _,
      ← partialDual_partialDual_of_disjoint (modelGraph cfg idx) hdisj]
    rfl
  rw [hsum 0, hsum 1, hsum 2, hsum 3]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun A_rest _ ↦ ?_
  have hterm {i j : Fin 4} {b₁ b₂ : Bool} {d : ModelDart n}
      (hpair : (modelPD cfg i b₁ b₂).slideEdge d = modelPD cfg j b₁ b₂)
      (hd : modelEdgeOf cfg d = edgeOne cfg ∨ modelEdgeOf cfg d = edgeTwo cfg)
      (hr : modelEdgeOf cfg ((modelPD cfg i b₁ b₂).rot d) = edgeOne cfg ∨
            modelEdgeOf cfg ((modelPD cfg i b₁ b₂).rot d) = edgeTwo cfg) :
      term i A_rest b₁ b₂ = term j A_rest b₁ b₂ :=
    congrArg (fun g : ℕ ↦ (Polynomial.X : Polynomial ℤ) ^ g)
      (surfaceGenus_partialDual_eq_of_slideEdge cfg hpair hd hr A_rest)
  have h00_a := hterm (modelPD_pair00_a cfg).1 (Or.inl (edgeOf_dartX cfg))
    (by rw [(modelPD_pair00_a cfg).2, edgeOf_dartP]; exact Or.inr rfl)
  have h00_b := hterm (modelPD_pair00_b cfg).1 (Or.inl (edgeOf_dartX cfg))
    (by rw [(modelPD_pair00_b cfg).2, edgeOf_dartQ]; exact Or.inr rfl)
  have h10_a := hterm (modelPD_pair10_a cfg).1 (Or.inr (edgeOf_dartP cfg))
    (by rw [(modelPD_pair10_a cfg).2, edgeOf_dartR]; exact Or.inl rfl)
  have h10_b := hterm (modelPD_pair10_b cfg).1 (Or.inr (edgeOf_dartQ cfg))
    (by rw [(modelPD_pair10_b cfg).2, edgeOf_dartR]; exact Or.inl rfl)
  have h01_a := hterm (modelPD_pair01_a cfg).1 (Or.inl (edgeOf_dartX cfg))
    (by rw [(modelPD_pair01_a cfg).2, edgeOf_dartQ]; exact Or.inr rfl)
  have h01_b := hterm (modelPD_pair01_b cfg).1 (Or.inl (edgeOf_dartX cfg))
    (by rw [(modelPD_pair01_b cfg).2, edgeOf_dartP]; exact Or.inr rfl)
  have h11_a := hterm (modelPD_pair11_a cfg).1 (Or.inr (edgeOf_dartQ cfg))
    (by rw [(modelPD_pair11_a cfg).2, edgeOf_dartR]; exact Or.inl rfl)
  have h11_b := hterm (modelPD_pair11_b cfg).1 (Or.inr (edgeOf_dartP cfg))
    (by rw [(modelPD_pair11_b cfg).2, edgeOf_dartR]; exact Or.inl rfl)
  simp only [Fintype.sum_bool, h00_a, h00_b, h10_a, h10_b, h01_a, h01_b, h11_a, h11_b]
  ring

/-- **Main Theorem:** The partial-dual genus polynomial satisfies the four-term relation on
unoriented chord diagrams of every order `k`. -/
theorem satisfiesFourTerm_partialDualGenusPoly (k : ℕ) :
    SatisfiesFourTerm (@ChordDiagram.partialDualGenusPoly k) := by
  intro c₁ c₂ c₃ c₄ h
  obtain ⟨n, hk, cfg, rfl, rfl, rfl, rfl⟩ := h
  subst hk
  exact partialDualGenusPoly_fourTerm cfg

/-- The partial-dual genus polynomial packaged as a `Polynomial ℤ`-valued weight system of
order `k`. -/
noncomputable def partialDualGenusPolyWeightSystem (k : ℕ) :
    WeightSystem k (Polynomial ℤ) :=
  ⟨@ChordDiagram.partialDualGenusPoly k, satisfiesFourTerm_partialDualGenusPoly k⟩

/-- Evaluation of `partialDualGenusPolyWeightSystem k` on a chord diagram `c`. -/
@[simp]
theorem partialDualGenusPolyWeightSystem_apply (k : ℕ) (c : ChordDiagram k) :
    (partialDualGenusPolyWeightSystem k).1 c = c.partialDualGenusPoly :=
  (rfl)

/-! ### 5. Induced linear map on the Vassiliev module -/

private theorem componentOf_facePerm (M : RibbonGraph.{u}) (d : M.D) :
    M.componentOf (M.facePerm d) = M.componentOf d := by
  have hrot_symm (x : M.D) : M.componentOf (M.rot.symm x) = M.componentOf x := by
    conv_rhs => rw [← M.rot.apply_symm_apply x]
    exact (M.componentOf_rot (M.rot.symm x)).symm
  rw [M.facePerm_eq_rot_inv_mul_edgeRev]
  exact (hrot_symm (M.edgeRev d)).trans (M.componentOf_edgeRev d)

private theorem componentOf_zpow_of_step (M : RibbonGraph.{u}) (σ : Perm M.D)
    (hstep : ∀ d, M.componentOf (σ d) = M.componentOf d) (t : ℤ) (d : M.D) :
    M.componentOf ((σ ^ t) d) = M.componentOf d := by
  have hsymm (x : M.D) : M.componentOf (σ.symm x) = M.componentOf x := by
    conv_rhs => rw [← σ.apply_symm_apply x]
    exact (hstep (σ.symm x)).symm
  induction t using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, hstep, ih]
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply,
      Perm.inv_def, hsymm, ih]

private theorem componentCount_le_vertexCount (M : RibbonGraph.{u}) :
    M.componentCount ≤ M.vertexCount := by
  let f : M.Vertex → M.ConnectedComponent :=
    Quotient.lift M.componentOf fun d₁ d₂ h ↦ by
      obtain ⟨t, rfl⟩ := (h : M.rot.SameCycle d₁ d₂)
      exact (componentOf_zpow_of_step M M.rot M.componentOf_rot t d₁).symm
  have hf : Function.Surjective f := fun c ↦ by
    induction c using Quotient.inductionOn with | _ d =>
    exact ⟨M.vertexOf d, rfl⟩
  rw [M.componentCount_def, M.vertexCount_def]
  exact Fintype.card_le_of_surjective f hf

private theorem componentCount_le_faceCount (M : RibbonGraph.{u}) :
    M.componentCount ≤ M.faceCount := by
  let f : M.Face → M.ConnectedComponent :=
    Quotient.lift M.componentOf fun d₁ d₂ h ↦ by
      obtain ⟨t, rfl⟩ := (h : M.facePerm.SameCycle d₁ d₂)
      exact (componentOf_zpow_of_step M M.facePerm (componentOf_facePerm M) t d₁).symm
  have hf : Function.Surjective f := fun c ↦ by
    induction c using Quotient.inductionOn with | _ d =>
    exact ⟨M.faceOf d, rfl⟩
  rw [M.componentCount_def, M.faceCount_def]
  exact Fintype.card_le_of_surjective f hf

private theorem surfaceGenus_le_edgeCount (M : RibbonGraph.{u}) :
    M.surfaceGenus ≤ M.edgeCount := by
  have h1 := M.two_mul_surfaceGenus_add_eulerChar
  have hV := componentCount_le_vertexCount M
  have hF := componentCount_le_faceCount M
  rw [M.eulerChar_def] at h1
  omega

private theorem coeff_partialDualGenusPoly_eq_zero_of_lt {k g : ℕ} (hk : k < g)
    (c : ChordDiagram k) :
    c.partialDualGenusPoly.coeff g = 0 := by
  induction c using Quotient.inductionOn with | _ p =>
  rw [← ChordDiagram.mk_def, ChordDiagram.partialDualGenusPoly_mk,
    p.toRibbonGraph.coeff_partialDualGenusPoly_eq_card g]
  have hemp : (Finset.univ.filter fun A : Finset p.toRibbonGraph.Edge ↦
      (p.toRibbonGraph.partialDual A).surfaceGenus = g) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro A _
    have hle := surfaceGenus_le_edgeCount (p.toRibbonGraph.partialDual A)
    have hE : (p.toRibbonGraph.partialDual A).edgeCount = p.toRibbonGraph.edgeCount :=
      Fintype.card_congr (Equiv.refl _)
    rw [hE, p.toRibbonGraph_edgeCount] at hle
    omega
  rw [hemp, Finset.card_empty, Nat.cast_zero]

private noncomputable def coeffWeightSystem (k g : ℕ) : WeightSystem k ℚ where
  val c := (c.partialDualGenusPoly.coeff g : ℚ)
  property c₁ c₂ c₃ c₄ h := by
    have h4 := (partialDualGenusPolyWeightSystem k).map_fourTerm h
    have hcoeff := congrArg (fun p : Polynomial ℤ ↦ (p.coeff g : ℚ)) h4
    simpa [Polynomial.coeff_sub, Polynomial.coeff_add] using hcoeff

/-- The `ℚ`-linear map on the Vassiliev quotient module `VassilievModule k ℚ →ₗ[ℚ] Polynomial ℚ`
induced by the partial-dual genus polynomial, constructed from `VassilievModule.liftEquiv`
applied to each genus coefficient. -/
noncomputable def partialDualGenusPolyVassilievMap (k : ℕ) :
    VassilievModule k ℚ →ₗ[ℚ] Polynomial ℚ :=
  ∑ g ∈ Finset.range (k + 1),
    (VassilievModule.liftEquiv k ℚ (coeffWeightSystem k g)).smulRight
      ((Polynomial.X : Polynomial ℚ) ^ g)

/-- Evaluation of `partialDualGenusPolyVassilievMap k` on a generator
`VassilievModule.of k ℚ c`. -/
@[simp]
theorem partialDualGenusPolyVassilievMap_of (k : ℕ) (c : ChordDiagram k) :
    partialDualGenusPolyVassilievMap k (VassilievModule.of k ℚ c) =
      c.partialDualGenusPoly.map (Int.castRingHom ℚ) := by
  simp only [partialDualGenusPolyVassilievMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
    VassilievModule.liftEquiv_of]
  ext m
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one,
    mul_zero]
  by_cases hm : m < k + 1
  · simp [hm, coeffWeightSystem]
  · have hzero := coeff_partialDualGenusPoly_eq_zero_of_lt (by omega : k < m) c
    simp [hm, hzero]

/-! ### 6. Concrete non-triviality and non-vacuity witnesses -/

private def witnessBouquet (k : ℕ) (f : Equiv.Perm (Fin (2 * k)))
    (hf : IsPerfectMatching f) : RibbonGraph.{0} where
  D := Fin (2 * k)
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := finRotate (2 * k)
  edgeRev := f
  isPerfectMatching_edgeRev := hf

private theorem partialDualGenusPoly_mk_eq_witnessBouquet (k : ℕ)
    (p : PerfectMatching (Fin (2 * k))) (f : Equiv.Perm (Fin (2 * k))) (hf : p.val = f)
    (N : ℕ)
    (hN : ∀ g ∈ (witnessBouquet k f (hf ▸ p.prop)).computableGenusList (Equiv.refl _), g ≤ N) :
    (ChordDiagram.mk p).partialDualGenusPoly =
      ∑ g ∈ Finset.range (N + 1),
        ((((witnessBouquet k f (hf ▸ p.prop)).computableGenusList
          (Equiv.refl _)).count g : ℕ) : ℤ) • (Polynomial.X : Polynomial ℤ) ^ g := by
  rw [ChordDiagram.partialDualGenusPoly_mk]
  have hpoly : p.toRibbonGraph.partialDualGenusPoly =
      (witnessBouquet k f (hf ▸ p.prop)).partialDualGenusPoly :=
    RibbonGraph.partialDualGenusPoly_eq_of_equiv (Equiv.refl (Fin (2 * k)))
      (Equiv.ext fun _ ↦ rfl)
      (Equiv.ext fun x ↦ by
        dsimp only [witnessBouquet]
        rw [PerfectMatching.toRibbonGraph_edgeRev]
        exact congrArg (fun (g : Equiv.Perm (Fin (2 * k))) ↦ g x) hf)
  rw [hpoly]
  exact (witnessBouquet k f (hf ▸ p.prop)).partialDualGenusPoly_eq_sum_range_count
    (Equiv.refl _) N hN

private def witnessCd21Matching : PerfectMatching (Fin (2 * 2)) :=
  PerfectMatching.mk (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)

private def witnessCd22Matching : PerfectMatching (Fin (2 * 2)) :=
  PerfectMatching.mk (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)

private def witnessCd34Matching : PerfectMatching (Fin (2 * 3)) :=
  PerfectMatching.mk (Equiv.swap 0 3 * Equiv.swap 1 5 * Equiv.swap 2 4) (by decide) (by decide)

private def witnessCd35Matching : PerfectMatching (Fin (2 * 3)) :=
  PerfectMatching.mk (Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5) (by decide) (by decide)

private theorem witnessCd21Matching_val :
    witnessCd21Matching.val = Equiv.swap 0 1 * Equiv.swap 2 3 := by simp [witnessCd21Matching]

private theorem witnessCd22Matching_val :
    witnessCd22Matching.val = Equiv.swap 0 2 * Equiv.swap 1 3 := by simp [witnessCd22Matching]

private theorem witnessCd34Matching_val :
    witnessCd34Matching.val = Equiv.swap 0 3 * Equiv.swap 1 5 * Equiv.swap 2 4 := by
  simp [witnessCd34Matching]

private theorem witnessCd35Matching_val :
    witnessCd35Matching.val = Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5 := by
  simp [witnessCd35Matching]

private def witnessCd21 : ChordDiagram 2 := ChordDiagram.mk witnessCd21Matching
private def witnessCd22 : ChordDiagram 2 := ChordDiagram.mk witnessCd22Matching
private def witnessCd34 : ChordDiagram 3 := ChordDiagram.mk witnessCd34Matching
private def witnessCd35 : ChordDiagram 3 := ChordDiagram.mk witnessCd35Matching

private theorem witnessBouquet_poly_zero {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    {f : Equiv.Perm (Fin (2 * k))} (hf : p.val = f) (c₀ : ℕ)
    (hN : ∀ g ∈ (witnessBouquet k f (hf ▸ p.prop)).computableGenusList (Equiv.refl _), g ≤ 0)
    (h0 : ((witnessBouquet k f (hf ▸ p.prop)).computableGenusList (Equiv.refl _)).count 0 = c₀) :
    (ChordDiagram.mk p).partialDualGenusPoly = (c₀ : ℤ) := by
  rw [partialDualGenusPoly_mk_eq_witnessBouquet k p f hf 0 hN, Finset.sum_range_one, h0]
  simp

private theorem witnessBouquet_poly_one {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    {f : Equiv.Perm (Fin (2 * k))} (hf : p.val = f) (c₀ c₁ : ℕ)
    (hN : ∀ g ∈ (witnessBouquet k f (hf ▸ p.prop)).computableGenusList (Equiv.refl _), g ≤ 1)
    (h0 : ((witnessBouquet k f (hf ▸ p.prop)).computableGenusList (Equiv.refl _)).count 0 = c₀)
    (h1 : ((witnessBouquet k f (hf ▸ p.prop)).computableGenusList (Equiv.refl _)).count 1 = c₁) :
    (ChordDiagram.mk p).partialDualGenusPoly =
      (c₀ : ℤ) + (c₁ : ℤ) * (Polynomial.X : Polynomial ℤ) := by
  rw [partialDualGenusPoly_mk_eq_witnessBouquet k p f hf 1 hN, Finset.sum_range_succ,
    Finset.sum_range_one, h0, h1]
  simp

private theorem partialDualGenusPoly_witnessCd21 : witnessCd21.partialDualGenusPoly = 4 :=
  witnessBouquet_poly_zero witnessCd21Matching witnessCd21Matching_val 4 (by decide) (by decide)

private theorem partialDualGenusPoly_witnessCd22 :
    witnessCd22.partialDualGenusPoly = 2 + 2 * Polynomial.X :=
  witnessBouquet_poly_one witnessCd22Matching witnessCd22Matching_val 2 2
    (by decide) (by decide) (by decide)

private theorem partialDualGenusPoly_witnessCd34 :
    witnessCd34.partialDualGenusPoly = 2 + 6 * Polynomial.X :=
  witnessBouquet_poly_one witnessCd34Matching witnessCd34Matching_val 2 6
    (by decide) (by decide) (by decide)

private theorem partialDualGenusPoly_witnessCd35 :
    witnessCd35.partialDualGenusPoly = 8 * Polynomial.X := by
  change (ChordDiagram.mk witnessCd35Matching).partialDualGenusPoly = _
  rw [witnessBouquet_poly_one witnessCd35Matching witnessCd35Matching_val 0 8
    (by decide) (by decide) (by decide)]
  simp

/-- Explicit four-term configuration of order `3` (`n = 1`) with `a = 1`, `b = 1`, `c = 0` whose
first two terms are distinct. -/
def nontrivialFourTermConfig : FourTermConfig 1 where
  a := 1
  b := 1
  c := 0
  sum_eq := rfl
  matching := PerfectMatching.mk (Equiv.swap 0 1) (by decide) (by decide)

private def listEquiv34 : Fin 6 ≃ ModelDart 1 where
  toFun
    | 0 => some (Sum.inr 1)
    | 1 => dartQ
    | 2 => dartR
    | 3 => some (Sum.inr 0)
    | 4 => dartX
    | 5 => dartP
  invFun
    | some (Sum.inr ⟨1, _⟩) => 0
    | some (Sum.inl ⟨2, _⟩) => 1
    | some (Sum.inl ⟨0, _⟩) => 2
    | some (Sum.inr ⟨0, _⟩) => 3
    | none => 4
    | some (Sum.inl ⟨1, _⟩) => 5
  left_inv i := by fin_cases i <;> rfl
  right_inv d := by rcases d with _ | (k | j) <;> [rfl; fin_cases k <;> rfl; fin_cases j <;> rfl]

private def listEquiv35 : Fin 6 ≃ ModelDart 1 where
  toFun
    | 0 => dartR
    | 1 => some (Sum.inr 0)
    | 2 => dartP
    | 3 => dartX
    | 4 => some (Sum.inr 1)
    | 5 => dartQ
  invFun
    | some (Sum.inl ⟨0, _⟩) => 0
    | some (Sum.inr ⟨0, _⟩) => 1
    | some (Sum.inl ⟨1, _⟩) => 2
    | none => 3
    | some (Sum.inr ⟨1, _⟩) => 4
    | some (Sum.inl ⟨2, _⟩) => 5
  left_inv i := by fin_cases i <;> rfl
  right_inv d := by rcases d with _ | (k | j) <;> [rfl; fin_cases k <;> rfl; fin_cases j <;> rfl]

private theorem witness_model_poly_eq (idx : Fin 4) (m : PerfectMatching (Fin (2 * 3)))
    (e : Fin 6 ≃ ModelDart 1)
    (hrot : ∀ i : Fin 6, e (finRotate 6 i) = (modelGraph nontrivialFourTermConfig idx).rot (e i))
    (hed : ∀ i : Fin 6, e (m.val i) = (modelMatching nontrivialFourTermConfig.matching).val (e i)) :
    (nontrivialFourTermConfig.chordDiagram idx).partialDualGenusPoly =
      (ChordDiagram.mk m).partialDualGenusPoly := by
  rw [← partialDualGenusPoly_modelGraph, ChordDiagram.partialDualGenusPoly_mk]
  let e' : m.toRibbonGraph.D ≃ (modelGraph nontrivialFourTermConfig idx).D := e
  refine (RibbonGraph.partialDualGenusPoly_eq_of_equiv e' ?_ ?_).symm
  · ext d
    let d' : ModelDart 1 := d
    obtain ⟨i, hi⟩ := e.surjective d'
    change e (m.toRibbonGraph.rot (e.symm d')) = (modelGraph nontrivialFourTermConfig idx).rot d'
    rw [← hi, e.symm_apply_apply]
    exact hrot i
  · ext d
    let d' : ModelDart 1 := d
    obtain ⟨i, hi⟩ := e.surjective d'
    change e (m.toRibbonGraph.edgeRev (e.symm d')) =
      (modelMatching nontrivialFourTermConfig.matching).val d'
    rw [← hi, e.symm_apply_apply, PerfectMatching.toRibbonGraph_edgeRev]
    exact hed i

private theorem poly_ne_of_coeff0 {R : Type*} [Semiring R] {p q : Polynomial R}
    (h : p.coeff 0 ≠ q.coeff 0) : p ≠ q :=
  fun hpq ↦ h (congrArg (·.coeff 0) hpq)

/-- Joint non-triviality of `Combinatorics.FourTermConfig`: there exists a four-term configuration
of order `3` whose first two chord diagrams are distinct. -/
theorem exists_fourTermConfig_ne :
    ∃ cfg : FourTermConfig 1, cfg.chordDiagram 0 ≠ cfg.chordDiagram 1 := by
  refine ⟨nontrivialFourTermConfig, fun h ↦ ?_⟩
  have hpoly0 : (nontrivialFourTermConfig.chordDiagram 0).partialDualGenusPoly =
      witnessCd34.partialDualGenusPoly := by
    refine witness_model_poly_eq 0 witnessCd34Matching listEquiv34 (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [rot_modelGraph_apply]
      fin_cases i <;> simp [listEquiv34, rotFun, nontrivialFourTermConfig]
    · fin_cases i <;>
        simp only [listEquiv34, witnessCd34Matching_val, Equiv.coe_fn_mk, nontrivialFourTermConfig,
          modelMatching_none, modelMatching_inl_zero, modelMatching_inl_one, modelMatching_inl_two]
      all_goals (try rw [modelMatching_inr, PerfectMatching.val_mk])
      all_goals decide
  have hpoly1 : (nontrivialFourTermConfig.chordDiagram 1).partialDualGenusPoly =
      witnessCd35.partialDualGenusPoly := by
    refine witness_model_poly_eq 1 witnessCd35Matching listEquiv35 (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [rot_modelGraph_apply]
      fin_cases i <;> simp [listEquiv35, rotFun, nontrivialFourTermConfig]
    · fin_cases i <;>
        simp only [listEquiv35, witnessCd35Matching_val, Equiv.coe_fn_mk, nontrivialFourTermConfig,
          modelMatching_none, modelMatching_inl_zero, modelMatching_inl_one, modelMatching_inl_two]
      all_goals (try rw [modelMatching_inr, PerfectMatching.val_mk])
      all_goals decide
  have h01 := congrArg ChordDiagram.partialDualGenusPoly h
  rw [hpoly0, hpoly1, partialDualGenusPoly_witnessCd34, partialDualGenusPoly_witnessCd35] at h01
  exact poly_ne_of_coeff0 (by simp : ((2 + 6 * Polynomial.X : Polynomial ℤ).coeff 0 ≠
    (8 * Polynomial.X : Polynomial ℤ).coeff 0)) h01

/-- The weight system `partialDualGenusPolyWeightSystem 2` is non-zero and separates two
order-`2` chord diagrams. -/
theorem partialDualGenusPolyWeightSystem_two_distinguishes :
    ∃ c₁ c₂ : ChordDiagram 2,
      (partialDualGenusPolyWeightSystem 2).1 c₁ ≠
        (partialDualGenusPolyWeightSystem 2).1 c₂ ∧
      (partialDualGenusPolyWeightSystem 2).1 c₁ ≠ 0 := by
  refine ⟨witnessCd21, witnessCd22, ?_, ?_⟩
  · simp only [partialDualGenusPolyWeightSystem_apply, partialDualGenusPoly_witnessCd21,
      partialDualGenusPoly_witnessCd22]
    exact poly_ne_of_coeff0 (by simp)
  · simp [partialDualGenusPolyWeightSystem_apply, partialDualGenusPoly_witnessCd21]

/-- The weight system `partialDualGenusPolyWeightSystem 3` separates two order-`3` chord
diagrams. -/
theorem partialDualGenusPolyWeightSystem_three_distinguishes :
    ∃ c₁ c₂ : ChordDiagram 3,
      (partialDualGenusPolyWeightSystem 3).1 c₁ ≠
        (partialDualGenusPolyWeightSystem 3).1 c₂ := by
  refine ⟨witnessCd34, witnessCd35, ?_⟩
  simp only [partialDualGenusPolyWeightSystem_apply, partialDualGenusPoly_witnessCd34,
    partialDualGenusPoly_witnessCd35]
  exact poly_ne_of_coeff0 (by simp)

private theorem vassilievMap_witness_ne {k : ℕ} {c₁ c₂ : ChordDiagram k}
    {p₁ p₂ : Polynomial ℤ}
    (h₁ : c₁.partialDualGenusPoly = p₁) (h₂ : c₂.partialDualGenusPoly = p₂)
    (hp₁ : p₁.coeff 0 ≠ 0) (hp₁₂ : p₁.coeff 0 ≠ p₂.coeff 0) :
    partialDualGenusPolyVassilievMap k ≠ 0 ∧
      ∃ x y : VassilievModule k ℚ,
        partialDualGenusPolyVassilievMap k x ≠ partialDualGenusPolyVassilievMap k y := by
  have hm₁ : partialDualGenusPolyVassilievMap k (VassilievModule.of k ℚ c₁) =
      p₁.map (Int.castRingHom ℚ) := by rw [partialDualGenusPolyVassilievMap_of, h₁]
  have hm₂ : partialDualGenusPolyVassilievMap k (VassilievModule.of k ℚ c₂) =
      p₂.map (Int.castRingHom ℚ) := by rw [partialDualGenusPolyVassilievMap_of, h₂]
  refine ⟨fun h ↦ hp₁ ?_, VassilievModule.of k ℚ c₁, VassilievModule.of k ℚ c₂, ?_⟩
  · have h0 := congrArg (fun φ : VassilievModule k ℚ →ₗ[ℚ] Polynomial ℚ ↦
      φ (VassilievModule.of k ℚ c₁)) h
    rw [hm₁, LinearMap.zero_apply] at h0
    simpa [Polynomial.coeff_map] using congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) h0
  · rw [hm₁, hm₂]
    exact poly_ne_of_coeff0 (by simpa [Polynomial.coeff_map] using hp₁₂)

/-- The induced Vassiliev linear map at order `2` is non-zero and separates two classes. -/
theorem partialDualGenusPolyVassilievMap_two_ne_zero :
    partialDualGenusPolyVassilievMap 2 ≠ 0 ∧
      ∃ x y : VassilievModule 2 ℚ,
        partialDualGenusPolyVassilievMap 2 x ≠ partialDualGenusPolyVassilievMap 2 y :=
  vassilievMap_witness_ne partialDualGenusPoly_witnessCd21 partialDualGenusPoly_witnessCd22
    (by simp) (by simp)

/-- The induced Vassiliev linear map at order `3` is non-zero and separates two classes. -/
theorem partialDualGenusPolyVassilievMap_three_ne_zero :
    partialDualGenusPolyVassilievMap 3 ≠ 0 ∧
      ∃ x y : VassilievModule 3 ℚ,
        partialDualGenusPolyVassilievMap 3 x ≠ partialDualGenusPolyVassilievMap 3 y :=
  vassilievMap_witness_ne partialDualGenusPoly_witnessCd34 partialDualGenusPoly_witnessCd35
    (by simp) (by simp)

end Papers.arxiv_2307_15211
