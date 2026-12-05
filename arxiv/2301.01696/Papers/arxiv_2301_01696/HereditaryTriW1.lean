module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.HereditaryTri

import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith

/-!
# Section 3.1 (`⊕W[1]`-Hardness for Triangle Packings)

This module establishes `⊕W[1]`-hardness of `ParitySub ℋ` whenever `trianglePackingClass ⊆ ℋ`
(`lem:trianglepackings`):

1. `lineHexWallCert`: explicit polynomial-time family of `k × k` grid-minor certificates inside
   `lineGraph (hexWall k)` for all `k ≥ 2`, yielding `ParityW1Hard (ParityCpHom 𝒬_tri)`.
2. `parityW1Hard_paritySub_trianglePackings`: combines
   `parityCpHom_fptQueryList_paritySub_of_oddTopCoeff`
   with `odd_fractureCoeff_lineGraph_trianglePacking` on `hexWall k` (3-regular and bipartite).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Edge Lookup and Polynomial-Time Line Graph -/

/-- Lookup index of undirected edge `{u, v}` inside an edge list `es`. -/
@[expose]
def edgeListIdx (es : List (ℕ × ℕ)) (u v : ℕ) : ℕ :=
  if (u, v) ∈ es then es.idxOf (u, v) else es.idxOf (v, u)

theorem edgeListIdx_spec {H : Graph} {u v : {w // w ∈ H.vertices}}
    (hadj : H.induced.Adj u v) :
    edgeListIdx H.edgeList u.1 v.1 < H.edgeList.length ∧
      (H.edgeList.getD (edgeListIdx H.edgeList u.1 v.1) (0, 0) = (u.1, v.1) ∨
       H.edgeList.getD (edgeListIdx H.edgeList u.1 v.1) (0, 0) = (v.1, u.1)) := by
  unfold edgeListIdx
  rcases H.exists_mem_edgeList hadj with h1 | h2
  · simp only [h1, ↓reduceIte]
    have hlt : H.edgeList.idxOf (u.1, v.1) < H.edgeList.length := List.idxOf_lt_length_of_mem h1
    refine ⟨hlt, Or.inl ?_⟩
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
  · split_ifs with h1
    · have hlt : H.edgeList.idxOf (u.1, v.1) < H.edgeList.length := List.idxOf_lt_length_of_mem h1
      refine ⟨hlt, Or.inl ?_⟩
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
    · have hlt : H.edgeList.idxOf (v.1, u.1) < H.edgeList.length := List.idxOf_lt_length_of_mem h2
      refine ⟨hlt, Or.inr ?_⟩
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]

theorem computableInPolyTime_edgeListIdx :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => edgeListIdx p.1 p.2.1 p.2.2)
      (encPair (encList (encPair encNat encNat)) (encPair encNat encNat)) encNat := by
  unfold edgeListIdx
  let encE := encPair encNat encNat
  let encL := encList encE
  have hes := ComputableInPolyTime.fst encL encE
  have hp := ComputableInPolyTime.snd encL encE
  have hu := (ComputableInPolyTime.fst encNat encNat).comp hp
  have hv := (ComputableInPolyTime.snd encNat encNat).comp hp
  have hidx1 := ComputableInPolyTime.idxOfWithInput hes hp
  have hidx2 := ComputableInPolyTime.idxOfWithInput hes (hv.prod hu)
  have hlen := (ComputableInPolyTime.length (enc := encE)).comp hes
  have hmem := ComputableInPolyTime.unary_lt' hidx1 hlen
  have hite := ComputableInPolyTime.ite hmem
    (ComputableInPolyTime.unary_to_binary.comp hidx1)
    (ComputableInPolyTime.unary_to_binary.comp hidx2)
  exact ComputableInPolyTime.of_enc_eq hite fun ⟨es, u, v⟩ => by
    congr 1
    by_cases hm : (u, v) ∈ es
    · have hlt : es.idxOf (u, v) < es.length := List.idxOf_lt_length_of_mem hm
      simp [hm, hlt]
    · have hlt : ¬(es.idxOf (u, v) < es.length) := by
        rw [List.idxOf_lt_length_iff]; exact hm
      simp [hm]

theorem computableInPolyTime_lineGraph :
    ComputableInPolyTime lineGraph encGraph encGraph := by
  rw [lineGraph_eq_fun]
  have hes := Graph.computableInPolyTime_edgeList
  have hm := (ComputableInPolyTime.length (enc := encPair encNat encNat)).comp hes
  have hverts := computableInPolyTime_range_nat.comp hm
  have hedges : ComputableInPolyTime
      (fun H : Graph =>
        let es := H.edgeList
        let m := es.length
        (List.range m).flatMap fun i =>
          let e₁ := es.getD i (0, 0)
          (List.range m).filterMap fun j =>
            let e₂ := es.getD j (0, 0)
            if i < j && (e₁.1 == e₂.1 || e₁.1 == e₂.2 || e₁.2 == e₂.1 || e₁.2 == e₂.2) then
              some (i, j)
            else none)
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) ?_
    let encA := encPair encGraph encUnary
    have hH := ComputableInPolyTime.fst encGraph encUnary
    have hiU := ComputableInPolyTime.snd encGraph encUnary
    have hinner : ComputableInPolyTime
        (fun a : Graph × ℕ =>
          let es := a.1.edgeList
          let e₁ := es.getD a.2 (0, 0)
          ((List.range es.length).filter fun j =>
            decide (a.2 < j) &&
              (e₁.1 == (es.getD j (0, 0)).1 || e₁.1 == (es.getD j (0, 0)).2 ||
               e₁.2 == (es.getD j (0, 0)).1 || e₁.2 == (es.getD j (0, 0)).2)).map
            fun j => (a.2, j))
        encA (encList (encPair encNat encNat)) := by
      have hfilt : ComputableInPolyTime
          (fun a : Graph × ℕ =>
            let es := a.1.edgeList
            let e₁ := es.getD a.2 (0, 0)
            (List.range es.length).filter fun j =>
              decide (a.2 < j) &&
                (e₁.1 == (es.getD j (0, 0)).1 || e₁.1 == (es.getD j (0, 0)).2 ||
                 e₁.2 == (es.getD j (0, 0)).1 || e₁.2 == (es.getD j (0, 0)).2))
          encA (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput
          (ComputableInPolyTime.range.comp (hm.comp hH)) ?_
        have ha := ComputableInPolyTime.fst encA encUnary
        have hjU := ComputableInPolyTime.snd encA encUnary
        have hesB := hes.comp (hH.comp ha)
        have hiB := ComputableInPolyTime.unary_to_binary.comp (hiU.comp ha)
        have hjB := ComputableInPolyTime.unary_to_binary.comp hjU
        have he1 := (ComputableInPolyTime.listGetD (encA := encPair encNat encNat)
          (encL := encList (encPair encNat encNat)) (0, 0)).comp (hesB.prod (hiU.comp ha))
        have he2 := (ComputableInPolyTime.listGetD (encA := encPair encNat encNat)
          (encL := encList (encPair encNat encNat)) (0, 0)).comp (hesB.prod hjU)
        have e11 := (ComputableInPolyTime.fst encNat encNat).comp he1
        have e12 := (ComputableInPolyTime.snd encNat encNat).comp he1
        have e21 := (ComputableInPolyTime.fst encNat encNat).comp he2
        have e22 := (ComputableInPolyTime.snd encNat encNat).comp he2
        have hlt := ComputableInPolyTime.binary_lt' hiB hjB
        have h11 := ComputableInPolyTime.decide_eq' e11 e21
        have h12 := ComputableInPolyTime.decide_eq' e11 e22
        have h21 := ComputableInPolyTime.decide_eq' e12 e21
        have h22 := ComputableInPolyTime.decide_eq' e12 e22
        have hor := ComputableInPolyTime.bool_or'
          (ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' h11 h12) h21) h22
        have hand := ComputableInPolyTime.bool_and' hlt hor
        exact ComputableInPolyTime.of_enc_eq hand fun _ => rfl
      refine ComputableInPolyTime.mapWithInput hfilt ?_
      have ha := ComputableInPolyTime.fst encA encUnary
      have hjU := ComputableInPolyTime.snd encA encUnary
      exact (ComputableInPolyTime.unary_to_binary.comp (hiU.comp ha)).prod
        (ComputableInPolyTime.unary_to_binary.comp hjU)
    have hfeq : (fun a : Graph × ℕ =>
          let es := a.1.edgeList
          let e₁ := es.getD a.2 (0, 0)
          (List.range es.length).filterMap fun j =>
            let e₂ := es.getD j (0, 0)
            if a.2 < j && (e₁.1 == e₂.1 || e₁.1 == e₂.2 || e₁.2 == e₂.1 || e₁.2 == e₂.2) then
              some (a.2, j)
            else none) =
        fun a =>
          let es := a.1.edgeList
          let e₁ := es.getD a.2 (0, 0)
          ((List.range es.length).filter fun j =>
            decide (a.2 < j) &&
              (e₁.1 == (es.getD j (0, 0)).1 || e₁.1 == (es.getD j (0, 0)).2 ||
               e₁.2 == (es.getD j (0, 0)).1 || e₁.2 == (es.getD j (0, 0)).2)).map
            fun j => (a.2, j) := by
      funext a
      have hgen : ∀ (l : List ℕ) (p : ℕ → Bool),
          (l.filterMap fun j => if p j then some (a.2, j) else none) =
          (l.filter p).map fun j => (a.2, j) := by
        intro l p
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          cases p x <;> simp [ih]
      exact hgen _ _
    rw [hfeq]; exact hinner
  exact encGraph_mk_polyTime hverts hedges

/-! ### 2. `k × k` Grid-Minor Certificate inside `lineGraph (hexWall k)` -/

/-- Explicit `k × k` grid-minor certificate inside `lineGraph (hexWall k)` (`k ≥ 2`). -/
@[expose]
def lineHexWallCert (k : ℕ) : GridMinorCert :=
  let H := hexWall k
  let es := H.edgeList
  let m := 2 * k
  ⟨lineGraph H, k,
    (List.range k).flatMap fun i =>
      (List.range k).flatMap fun j =>
        let u := i * m + 2 * j
        let v := i * m + (2 * j + 1)
        let eInt := edgeListIdx es u v
        let rightList :=
          if j + 1 < k then [(edgeListIdx es v (i * m + 2 * (j + 1)), (i, j))] else []
        let wCol := if i % 2 = 0 then 2 * j + 1 else 2 * j
        let downList :=
          if i + 1 < k then
            [(edgeListIdx es (i * m + wCol) ((i + 1) * m + wCol), (i, j))]
          else []
        [(eInt, (i, j))] ++ rightList ++ downList⟩

private theorem hexWall_int_adj {k : ℕ} (hk : 2 ≤ k) {i j : ℕ} (hi : i < k) (hj : j < k) :
    (hexWall k).induced.Adj
      ⟨i * (2 * k) + 2 * j, by simp only [hexWall, List.mem_range]; nlinarith⟩
      ⟨i * (2 * k) + (2 * j + 1), by simp only [hexWall, List.mem_range]; nlinarith⟩ := by
  rw [Graph.induced_adj, hexWall_adj_iff hk]
  have h1 : 2 * j < 2 * k := by omega
  have h2 : 2 * j + 1 < 2 * k := by omega
  refine ⟨pair_coord_lt_sq (by omega) h1, pair_coord_lt_sq (by omega) h2, Or.inl ?_⟩
  rw [coord_div h1, coord_div h2, coord_mod h1, coord_mod h2]
  exact ⟨rfl, Or.inl (Nat.mod_eq_of_lt h2)⟩

private theorem hexWall_right_adj {k : ℕ} (hk : 2 ≤ k) {i j : ℕ} (hi : i < k) (hj : j + 1 < k) :
    (hexWall k).induced.Adj
      ⟨i * (2 * k) + (2 * j + 1), by simp only [hexWall, List.mem_range]; nlinarith⟩
      ⟨i * (2 * k) + 2 * (j + 1), by simp only [hexWall, List.mem_range]; nlinarith⟩ := by
  rw [Graph.induced_adj, hexWall_adj_iff hk]
  have h1 : 2 * j + 1 < 2 * k := by omega
  have h2 : 2 * (j + 1) < 2 * k := by omega
  refine ⟨pair_coord_lt_sq (by omega) h1, pair_coord_lt_sq (by omega) h2, Or.inl ?_⟩
  rw [coord_div h1, coord_div h2, coord_mod h1, coord_mod h2]
  exact ⟨rfl, Or.inl (by rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, Nat.mod_eq_of_lt h2])⟩

private theorem hexWall_down_adj {k : ℕ} (hk : 2 ≤ k) {i j : ℕ} (hi : i + 1 < k) (hj : j < k) :
    let wCol := if i % 2 = 0 then 2 * j + 1 else 2 * j
    (hexWall k).induced.Adj
      ⟨i * (2 * k) + wCol, by
        simp only [hexWall_def, List.mem_range]; dsimp only [wCol]; split_ifs <;> nlinarith⟩
      ⟨(i + 1) * (2 * k) + wCol, by
        simp only [hexWall_def, List.mem_range]; dsimp only [wCol]; split_ifs <;> nlinarith⟩ := by
  intro wCol
  rw [Graph.induced_adj, hexWall_adj_iff hk]
  have hc : wCol < 2 * k := by dsimp only [wCol]; split_ifs <;> omega
  have hodd : (i + wCol) % 2 = 1 := by dsimp only [wCol]; split_ifs <;> omega
  refine ⟨pair_coord_lt_sq (by omega) hc, pair_coord_lt_sq (by omega) hc, Or.inr ?_⟩
  rw [coord_div hc, coord_div hc, coord_mod hc, coord_mod hc]
  exact ⟨rfl, Or.inl ⟨hodd, Nat.mod_eq_of_lt (by omega)⟩⟩

theorem lineHexWallCert_isValid {k : ℕ} (hk : 2 ≤ k) : (lineHexWallCert k).IsValid := by
  set H := hexWall k
  set es := H.edgeList
  set m := 2 * k
  let bag (i j : ℕ) : List (ℕ × (ℕ × ℕ)) :=
    let wCol := if i % 2 = 0 then 2 * j + 1 else 2 * j
    [(edgeListIdx es (i * m + 2 * j) (i * m + (2 * j + 1)), (i, j))] ++
    (if j + 1 < k then [(edgeListIdx es (i * m + (2 * j + 1)) (i * m + 2 * (j + 1)), (i, j))]
      else []) ++
    (if i + 1 < k then [(edgeListIdx es (i * m + wCol) ((i + 1) * m + wCol), (i, j))] else [])
  have hmem_bag : ∀ i j q p, (q, p) ∈ bag i j ↔
      p = (i, j) ∧
        (q = edgeListIdx es (i * m + 2 * j) (i * m + (2 * j + 1)) ∨
         (j + 1 < k ∧ q = edgeListIdx es (i * m + (2 * j + 1)) (i * m + 2 * (j + 1))) ∨
         (i + 1 < k ∧
           let wCol := if i % 2 = 0 then 2 * j + 1 else 2 * j
           q = edgeListIdx es (i * m + wCol) ((i + 1) * m + wCol))) := by
    intro i j q p
    simp only [bag, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ((⟨rfl, rfl⟩ | hR) | hD)
      · exact ⟨rfl, Or.inl rfl⟩
      · split_ifs at hR with hlt
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hR
          exact ⟨hR.2, Or.inr (Or.inl ⟨hlt, hR.1⟩)⟩
        · cases hR
      · by_cases hlt : i + 1 < k
        · simp only [hlt, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at hD
          exact ⟨hD.2, Or.inr (Or.inr ⟨hlt, hD.1⟩)⟩
        · simp only [hlt, ↓reduceIte, List.not_mem_nil] at hD
    · rintro ⟨rfl, hq | ⟨hlt, hq⟩ | ⟨hlt, hq⟩⟩
      · exact Or.inl (Or.inl ⟨hq, rfl⟩)
      · exact Or.inl (Or.inr (by simp [hlt, hq]))
      · exact Or.inr (by simp [hlt, hq])
  have hmem_cell : ∀ q p, (q, p) ∈ (lineHexWallCert k).cell ↔
      p.1 < k ∧ p.2 < k ∧ (q, p) ∈ bag p.1 p.2 := by
    intro q ⟨i, j⟩
    change (q, (i, j)) ∈ ((List.range k).flatMap fun i' => (List.range k).flatMap fun j' =>
      bag i' j') ↔ _
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨i', hi', j', hj', hm⟩
      have hp := ((hmem_bag i' j' q (i, j)).mp hm).1
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact ⟨hi', hj', hm⟩
    · rintro ⟨hi, hj, hm⟩
      exact ⟨i, hi, j, hj, hm⟩
  have hdecode : ∀ {i j q : ℕ}, i < k → j < k → (q, (i, j)) ∈ bag i j →
      q < es.length ∧
      let e := es.getD q (0, 0)
      (min e.1 e.2) / m = i ∧ (min e.1 e.2) % m / 2 = j := by
    intro i j q hi hj hmem
    rcases ((hmem_bag i j q (i, j)).mp hmem).2 with rfl | ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
    · have hsp := edgeListIdx_spec (hexWall_int_adj hk hi hj)
      refine ⟨hsp.1, ?_⟩
      dsimp only
      have h1 : 2 * j < m := by omega
      have hle : i * m + 2 * j ≤ i * m + (2 * j + 1) := by omega
      rcases hsp.2 with h | h
      · rw [h, min_eq_left hle, coord_div h1, coord_mod h1]; exact ⟨rfl, by omega⟩
      · rw [h, min_eq_right hle, coord_div h1, coord_mod h1]; exact ⟨rfl, by omega⟩
    · have hsp := edgeListIdx_spec (hexWall_right_adj hk hi hlt)
      refine ⟨hsp.1, ?_⟩
      dsimp only
      have h1 : 2 * j + 1 < m := by omega
      have hle : i * m + (2 * j + 1) ≤ i * m + 2 * (j + 1) := by omega
      rcases hsp.2 with h | h
      · rw [h, min_eq_left hle, coord_div h1, coord_mod h1]; exact ⟨rfl, by omega⟩
      · rw [h, min_eq_right hle, coord_div h1, coord_mod h1]; exact ⟨rfl, by omega⟩
    · have hsp := edgeListIdx_spec (hexWall_down_adj hk hlt hj)
      refine ⟨hsp.1, ?_⟩
      dsimp only
      set wCol := if i % 2 = 0 then 2 * j + 1 else 2 * j
      have hc : wCol < m := by dsimp only [wCol]; split_ifs <;> omega
      have hle : i * m + wCol ≤ (i + 1) * m + wCol := by nlinarith
      rcases hsp.2 with h | h
      · rw [h, min_eq_left hle, coord_div hc, coord_mod hc]
        refine ⟨rfl, ?_⟩; dsimp only [wCol]; split_ifs <;> omega
      · rw [h, min_eq_right hle, coord_div hc, coord_mod hc]
        refine ⟨rfl, ?_⟩; dsimp only [wCol]; split_ifs <;> omega
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Nodup` of `cell.map Prod.fst`
    change (((List.range k).flatMap fun i => (List.range k).flatMap fun j => bag i j).map
      Prod.fst).Nodup
    rw [List.map_flatMap, List.nodup_flatMap]
    have hbag_nd : ∀ i < k, ∀ j < k, ((bag i j).map Prod.fst).Nodup := fun i hi j hj => by
      dsimp only [bag]
      have hspI := edgeListIdx_spec (hexWall_int_adj hk hi hj)
      have hne_IR : j + 1 < k →
          edgeListIdx es (i * m + 2 * j) (i * m + (2 * j + 1)) ≠
          edgeListIdx es (i * m + (2 * j + 1)) (i * m + 2 * (j + 1)) := fun hlt heq => by
        have hspR := edgeListIdx_spec (hexWall_right_adj hk hi hlt)
        rw [heq] at hspI
        rcases hspI.2 with h1 | h1 <;> rcases hspR.2 with h2 | h2 <;>
          (have := h1.symm.trans h2; simp only [Prod.mk.injEq] at this; omega)
      have hne_ID : i + 1 < k →
          edgeListIdx es (i * m + 2 * j) (i * m + (2 * j + 1)) ≠
          edgeListIdx es (i * m + (if i % 2 = 0 then 2 * j + 1 else 2 * j))
            ((i + 1) * m + (if i % 2 = 0 then 2 * j + 1 else 2 * j)) := fun hlt heq => by
        have hspD := edgeListIdx_spec (hexWall_down_adj hk hlt hj)
        rw [heq] at hspI
        rcases hspI.2 with h1 | h1 <;> rcases hspD.2 with h2 | h2 <;>
          (have := h1.symm.trans h2; simp only [Prod.mk.injEq, Nat.add_mul, one_mul] at this;
            split_ifs at this <;> omega)
      have hne_RD : j + 1 < k → i + 1 < k →
          edgeListIdx es (i * m + (2 * j + 1)) (i * m + 2 * (j + 1)) ≠
          edgeListIdx es (i * m + (if i % 2 = 0 then 2 * j + 1 else 2 * j))
            ((i + 1) * m + (if i % 2 = 0 then 2 * j + 1 else 2 * j)) := fun hltR hltD heq => by
        have hspR := edgeListIdx_spec (hexWall_right_adj hk hi hltR)
        have hspD := edgeListIdx_spec (hexWall_down_adj hk hltD hj)
        rw [heq] at hspR
        rcases hspR.2 with h1 | h1 <;> rcases hspD.2 with h2 | h2 <;>
          (have := h1.symm.trans h2; simp only [Prod.mk.injEq, Nat.add_mul, one_mul] at this;
            split_ifs at this <;> omega)
      by_cases hR : j + 1 < k <;> by_cases hD : i + 1 < k
      · simp [hR, hD, hne_IR hR, hne_ID hD, hne_RD hR hD]
      · simp [hR, hD, hne_IR hR]
      · simp [hR, hD, hne_ID hD]
      · simp [hR, hD]
    constructor
    · intro i hi
      rw [List.mem_range] at hi
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun j hj => hbag_nd i hi j (List.mem_range.mp hj), ?_⟩
      refine (List.nodup_range (n := k)).imp_of_mem fun {j₁ j₂} hj1 hj2 hne => ?_
      rw [List.mem_range] at hj1 hj2
      intro q hq1 hq2
      rw [List.mem_map] at hq1 hq2
      rcases hq1 with ⟨⟨q₁, p₁⟩, hm1, rfl⟩
      rcases hq2 with ⟨⟨q₂, p₂⟩, hm2, heq⟩
      have hp1 := ((hmem_bag i j₁ q₁ p₁).mp hm1).1
      have hp2 := ((hmem_bag i j₂ q₂ p₂).mp hm2).1
      subst hp1; subst hp2; subst heq
      have d1 := hdecode hi hj1 hm1
      have d2 := hdecode hi hj2 hm2
      exact hne (d1.2.2.symm.trans d2.2.2)
    · refine (List.nodup_range (n := k)).imp_of_mem fun {i₁ i₂} hi1 hi2 hne => ?_
      rw [List.mem_range] at hi1 hi2
      intro q hq1 hq2
      simp only [List.mem_map, List.mem_flatMap, List.mem_range] at hq1 hq2
      rcases hq1 with ⟨⟨q₁, p₁⟩, ⟨j₁, hj1, hm1⟩, rfl⟩
      rcases hq2 with ⟨⟨q₂, p₂⟩, ⟨j₂, hj2, hm2⟩, heq⟩
      have hp1 := ((hmem_bag i₁ j₁ q₁ p₁).mp hm1).1
      have hp2 := ((hmem_bag i₂ j₂ q₂ p₂).mp hm2).1
      subst hp1; subst hp2; subst heq
      have d1 := hdecode hi1 hj1 hm1
      have d2 := hdecode hi2 hj2 hm2
      exact hne (d1.2.1.symm.trans d2.2.1)
  · -- Vertices valid and coords `< k`
    intro ⟨q, i, j⟩ hmem
    rcases (hmem_cell q (i, j)).mp hmem with ⟨hi, hj, hm⟩
    have hd := hdecode hi hj hm
    refine ⟨?_, hi, hj⟩
    change q ∈ (lineGraph H).vertices
    simp only [lineGraph_def, List.mem_range]; exact hd.1
  · -- Nonempty bags
    intro i j hi hj
    exact ⟨edgeListIdx es (i * m + 2 * j) (i * m + (2 * j + 1)),
      (hmem_cell _ (i, j)).mpr ⟨hi, hj, (hmem_bag ..).mpr ⟨rfl, Or.inl rfl⟩⟩⟩
  · -- Connected bags
    intro i j q₁ q₂ h₁ h₂ hv₁ hv₂
    rcases (hmem_cell q₁ (i, j)).mp h₁ with ⟨hi, hj, _⟩
    set q0 := edgeListIdx es (i * m + 2 * j) (i * m + (2 * j + 1))
    have h0_mem : (q0, (i, j)) ∈ (lineHexWallCert k).cell :=
      (hmem_cell q0 (i, j)).mpr ⟨hi, hj, (hmem_bag ..).mpr ⟨rfl, Or.inl rfl⟩⟩
    have h0_v : q0 ∈ (lineGraph H).vertices := by
      simp only [lineGraph_def, List.mem_range]
      exact (edgeListIdx_spec (hexWall_int_adj hk hi hj)).1
    have hreach0 : ∀ q (hq : (q, (i, j)) ∈ (lineHexWallCert k).cell)
        (hv : q ∈ (lineGraph H).vertices),
        ((lineGraph H).induced.induce {v | (v.1, (i, j)) ∈ (lineHexWallCert k).cell}).Reachable
          ⟨⟨q, hv⟩, hq⟩ ⟨⟨q0, h0_v⟩, h0_mem⟩ := fun q hq hv => by
      rcases ((hmem_bag i j q (i, j)).mp ((hmem_cell q (i, j)).mp hq).2.2).2 with
        rfl | ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
      · exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable ?_
        change (lineGraph H).toSimpleGraph.Adj
          (edgeListIdx es (i * m + (2 * j + 1)) (i * m + 2 * (j + 1))) q0
        rw [lineGraph_adj_iff]
        have hspR := edgeListIdx_spec (hexWall_right_adj hk hi hlt)
        have hspI := edgeListIdx_spec (hexWall_int_adj hk hi hj)
        refine ⟨hspR.1, hspI.1, ?_, ?_⟩
        · intro heq
          change edgeListIdx H.edgeList _ _ = edgeListIdx H.edgeList _ _ at heq
          rw [heq] at hspR
          rcases hspR.2 with h1 | h1 <;> rcases hspI.2 with h2 | h2 <;>
            (have := h1.symm.trans h2; simp only [Prod.mk.injEq] at this; omega)
        · change let e₁ := H.edgeList.getD (edgeListIdx H.edgeList _ _) (0, 0)
            let e₂ := H.edgeList.getD (edgeListIdx H.edgeList _ _) (0, 0)
            e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2
          dsimp only
          rcases hspR.2 with h1 | h1 <;> rcases hspI.2 with h2 | h2 <;> rw [h1, h2] <;> simp
      · refine SimpleGraph.Adj.reachable ?_
        change (lineGraph H).toSimpleGraph.Adj
          (edgeListIdx es (i * m + if i % 2 = 0 then 2 * j + 1 else 2 * j)
            ((i + 1) * m + if i % 2 = 0 then 2 * j + 1 else 2 * j)) q0
        rw [lineGraph_adj_iff]
        have hspD := edgeListIdx_spec (hexWall_down_adj hk hlt hj)
        have hspI := edgeListIdx_spec (hexWall_int_adj hk hi hj)
        refine ⟨hspD.1, hspI.1, ?_, ?_⟩
        · intro heq
          change edgeListIdx H.edgeList _ _ = edgeListIdx H.edgeList _ _ at heq
          rw [heq] at hspD
          rcases hspD.2 with h1 | h1 <;> rcases hspI.2 with h2 | h2 <;>
            (have := h1.symm.trans h2; simp only [Prod.mk.injEq, Nat.add_mul, one_mul] at this;
              split_ifs at this <;> omega)
        · change let e₁ := H.edgeList.getD (edgeListIdx H.edgeList _ _) (0, 0)
            let e₂ := H.edgeList.getD (edgeListIdx H.edgeList _ _) (0, 0)
            e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 ∨ e₁.2 = e₂.1 ∨ e₁.2 = e₂.2
          dsimp only
          rcases hspD.2 with h1 | h1 <;> rcases hspI.2 with h2 | h2 <;>
            rw [h1, h2] <;> split_ifs <;> simp
    exact (hreach0 q₁ h₁ hv₁).trans (hreach0 q₂ h₂ hv₂).symm
  · -- Horizontal adjacency
    intro i j hi hj
    dsimp only [lineHexWallCert] at hi hj
    let q₁ := edgeListIdx es (i * m + (2 * j + 1)) (i * m + 2 * (j + 1))
    let q₂ := edgeListIdx es (i * m + 2 * (j + 1)) (i * m + (2 * (j + 1) + 1))
    have hj_lt : j < k := by omega
    refine ⟨q₁, q₂,
      (hmem_cell q₁ (i, j)).mpr ⟨hi, hj_lt, (hmem_bag ..).mpr ⟨rfl, Or.inr (Or.inl ⟨hj, rfl⟩)⟩⟩,
      (hmem_cell q₂ (i, j + 1)).mpr ⟨hi, hj, (hmem_bag ..).mpr ⟨rfl, Or.inl rfl⟩⟩, ?_⟩
    change (lineGraph H).toSimpleGraph.Adj q₁ q₂
    rw [lineGraph_adj_iff]
    have hsp1 := edgeListIdx_spec (hexWall_right_adj hk hi hj)
    have hsp2 := edgeListIdx_spec (hexWall_int_adj hk hi hj)
    change q₁ < es.length ∧ (es.getD q₁ (0, 0) = _ ∨ es.getD q₁ (0, 0) = _) at hsp1
    change q₂ < es.length ∧ (es.getD q₂ (0, 0) = _ ∨ es.getD q₂ (0, 0) = _) at hsp2
    refine ⟨hsp1.1, hsp2.1, ?_, ?_⟩
    · intro heq; rw [heq] at hsp1
      rcases hsp1.2 with h1 | h1 <;> rcases hsp2.2 with h2 | h2 <;>
        (have := h1.symm.trans h2; simp only [Prod.mk.injEq] at this; omega)
    · rcases hsp1.2 with h1 | h1 <;> rcases hsp2.2 with h2 | h2 <;> rw [h1, h2] <;> simp
  · -- Vertical adjacency
    intro i j hi hj
    dsimp only [lineHexWallCert] at hi hj
    set wCol := if i % 2 = 0 then 2 * j + 1 else 2 * j
    let q₁ := edgeListIdx es (i * m + wCol) ((i + 1) * m + wCol)
    let q₂ := edgeListIdx es ((i + 1) * m + 2 * j) ((i + 1) * m + (2 * j + 1))
    have hi_lt : i < k := by omega
    refine ⟨q₁, q₂,
      (hmem_cell q₁ (i, j)).mpr ⟨hi_lt, hj, (hmem_bag ..).mpr ⟨rfl, Or.inr (Or.inr ⟨hi, rfl⟩)⟩⟩,
      (hmem_cell q₂ (i + 1, j)).mpr ⟨hi, hj, (hmem_bag ..).mpr ⟨rfl, Or.inl rfl⟩⟩, ?_⟩
    change (lineGraph H).toSimpleGraph.Adj q₁ q₂
    rw [lineGraph_adj_iff]
    have hsp1 := edgeListIdx_spec (hexWall_down_adj hk hi hj)
    have hsp2 := edgeListIdx_spec (hexWall_int_adj hk hi hj)
    change q₁ < es.length ∧ (es.getD q₁ (0, 0) = _ ∨ es.getD q₁ (0, 0) = _) at hsp1
    change q₂ < es.length ∧ (es.getD q₂ (0, 0) = _ ∨ es.getD q₂ (0, 0) = _) at hsp2
    refine ⟨hsp1.1, hsp2.1, ?_, ?_⟩
    · intro heq; rw [heq] at hsp1
      rcases hsp1.2 with h1 | h1 <;> rcases hsp2.2 with h2 | h2 <;>
        (have := h1.symm.trans h2; simp only [Prod.mk.injEq, Nat.add_mul, one_mul] at this;
          split_ifs at this <;> omega)
    · rcases hsp1.2 with h1 | h1 <;> rcases hsp2.2 with h2 | h2 <;>
        rw [h1, h2] <;> split_ifs <;> simp

theorem computableInPolyTime_lineHexWallCert :
    ComputableInPolyTime lineHexWallCert encUnary encGridMinorCert := by
  unfold lineHexWallCert
  have hH := computableInPolyTime_hexWall
  have hL := computableInPolyTime_lineGraph.comp hH
  have hes := Graph.computableInPolyTime_edgeList.comp hH
  have hkBin := ComputableInPolyTime.unary_to_binary
  have hcell : ComputableInPolyTime
      (fun k : ℕ =>
        let es := (hexWall k).edgeList
        let m := 2 * k
        (List.range k).flatMap fun i =>
          (List.range k).flatMap fun j =>
            let u := i * m + 2 * j
            let v := i * m + (2 * j + 1)
            let eInt := edgeListIdx es u v
            let rightList :=
              if j + 1 < k then [(edgeListIdx es v (i * m + 2 * (j + 1)), (i, j))] else []
            let wCol := if i % 2 = 0 then 2 * j + 1 else 2 * j
            let downList :=
              if i + 1 < k then
                [(edgeListIdx es (i * m + wCol) ((i + 1) * m + wCol), (i, j))]
              else []
            [(eInt, (i, j))] ++ rightList ++ downList)
      encUnary (encList (encPair encNat (encPair encNat encNat))) := by
    refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range ?_
    let encA := encPair encUnary encUnary
    have hkA := ComputableInPolyTime.fst encUnary encUnary
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hkA) ?_
    let encB := encPair encA encUnary
    have haB := ComputableInPolyTime.fst encA encUnary
    have hkU := hkA.comp haB
    have hiU := (ComputableInPolyTime.snd encUnary encUnary).comp haB
    have hjU := ComputableInPolyTime.snd encA encUnary
    have hkB := ComputableInPolyTime.unary_to_binary.comp hkU
    have hiB := ComputableInPolyTime.unary_to_binary.comp hiU
    have hjB := ComputableInPolyTime.unary_to_binary.comp hjU
    have hesB := hes.comp hkU
    have hmB := ComputableInPolyTime.binary_add' hkB hkB
    have h2j := ComputableInPolyTime.binary_add' hjB hjB
    have h2j1 := ComputableInPolyTime.binary_add' h2j (ComputableInPolyTime.const 1)
    have him := ComputableInPolyTime.binary_mul' hiB hmB
    have hu := ComputableInPolyTime.binary_add' him h2j
    have hv := ComputableInPolyTime.binary_add' him h2j1
    have hij := hiB.prod hjB
    have heInt := computableInPolyTime_edgeListIdx.comp (hesB.prod (hu.prod hv))
    have hI := heInt.prod hij
    -- `rightList`
    have hj1 := ComputableInPolyTime.binary_add' hjB (ComputableInPolyTime.const 1)
    have h2j2 := ComputableInPolyTime.binary_add' hj1 hj1
    have hvRight := ComputableInPolyTime.binary_add' him h2j2
    have heRight := computableInPolyTime_edgeListIdx.comp (hesB.prod (hv.prod hvRight))
    have hR := heRight.prod hij
    have hRcond := ComputableInPolyTime.binary_lt' hj1 hkB
    -- `wCol` (using `i % 2 = 0` via unary filter `∃ q ≤ i, q + q = i`)
    have hiEven : ComputableInPolyTime (fun b : (ℕ × ℕ) × ℕ => decide (b.1.2 % 2 = 0))
        encB encBool := by
      have hevenU : ComputableInPolyTime (fun n : ℕ => decide (n % 2 = 0)) encUnary encBool := by
        have hfilt : ComputableInPolyTime
            (fun n : ℕ => (List.range (n + 1)).filter fun q => decide (q + q = n))
            encUnary (encList encUnary) := by
          refine ComputableInPolyTime.filterWithInput
            (ComputableInPolyTime.range.comp
              (ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
                (ComputableInPolyTime.const 1))) ?_
          have hn := ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.fst encUnary encUnary)
          have hq := ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.snd encUnary encUnary)
          exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_add' hq hq) hn
        have hpos := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0)
          ((ComputableInPolyTime.length (enc := encUnary)).comp hfilt)
        refine ComputableInPolyTime.of_enc_eq hpos fun n => congrArg encBool ?_
        apply Bool.eq_iff_iff.mpr
        simp only [Function.comp_apply, decide_eq_true_eq, List.length_pos_iff_exists_mem,
          List.mem_filter, List.mem_range]
        constructor
        · intro hev
          exact ⟨n / 2, by omega, by omega⟩
        · rintro ⟨q, _, hq⟩; omega
      exact hevenU.comp hiU
    have hwCol := ComputableInPolyTime.ite hiEven h2j1 h2j
    have hi1 := ComputableInPolyTime.binary_add' hiB (ComputableInPolyTime.const 1)
    have hD1 := ComputableInPolyTime.binary_add' him hwCol
    have hD2 := ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hi1 hmB) hwCol
    have heDown := computableInPolyTime_edgeListIdx.comp (hesB.prod (hD1.prod hD2))
    have hD := heDown.prod hij
    have hDcond := ComputableInPolyTime.binary_lt' hi1 hkB
    have htailD := ComputableInPolyTime.ite hDcond
      (ComputableInPolyTime.cons' hD (ComputableInPolyTime.const []))
      (ComputableInPolyTime.const [])
    have htailRD := ComputableInPolyTime.ite hRcond
      (ComputableInPolyTime.cons' hR htailD) htailD
    have hcomb := ComputableInPolyTime.cons' hI htailRD
    refine ComputableInPolyTime.of_enc_eq hcomb fun ⟨⟨k, i⟩, j⟩ => congrArg _ ?_
    dsimp only [Function.comp_apply]
    by_cases hR : j + 1 < k <;> by_cases hD : i + 1 < k <;> by_cases hE : i % 2 = 0 <;>
      simp [hR, hD, hE, Nat.two_mul]
  exact encGridMinorCert_mk_polyTime hL hkBin hcell

/-! ### 3. Polynomial-Time `trianglePacking` Builder and `⊕W[1]`-Hardness -/

/-- Unary-to-unary `n ↦ 2 * n / 3` in polynomial time (shared by §3.1 and §3.2). -/
theorem computableInPolyTime_twoMulDivThree :
    ComputableInPolyTime (fun n : ℕ => 2 * n / 3) encUnary encUnary := by
  have h2n := ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
    (ComputableInPolyTime.id' (encIn := encUnary))
  have hfilt : ComputableInPolyTime
      (fun n : ℕ => (List.range (n + n)).filter fun i => decide (3 * (i + 1) ≤ n + n))
      encUnary (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp h2n) ?_
    have hn := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.fst encUnary encUnary)
    have hi := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd encUnary encUnary)
    have h2nB := ComputableInPolyTime.binary_add' hn hn
    have hi1 := ComputableInPolyTime.binary_add' hi (ComputableInPolyTime.const 1)
    have h3i1 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hi1
    have hlt := ComputableInPolyTime.binary_lt' h2nB h3i1
    exact ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.bool_not.comp hlt) fun ⟨n, i⟩ => by
      congr 1
      have hiff : n + n < 3 * (i + 1) ↔ ¬(3 * (i + 1) ≤ n + n) := by omega
      by_cases h : 3 * (i + 1) ≤ n + n <;> simp [hiff, h]
  have hlen := (ComputableInPolyTime.length (enc := encUnary)).comp hfilt
  refine ComputableInPolyTime.of_enc_eq hlen fun n => congrArg encUnary ?_
  have hgen : ∀ m, ((List.range m).filter fun i => decide (3 * (i + 1) ≤ m)) =
      List.range (m / 3) := by
    intro m
    have haux : ∀ r ≤ m, ((List.range r).filter fun i => decide (3 * (i + 1) ≤ m)) =
        List.range (min r (m / 3)) := by
      intro r hr
      induction r with
      | zero => simp
      | succ s ih =>
        rw [List.range_succ, List.filter_append, ih (by omega), List.filter_cons, List.filter_nil]
        by_cases h : 3 * (s + 1) ≤ m
        · have hs : s < m / 3 := by omega
          have h1 : min (s + 1) (m / 3) = s + 1 := by omega
          have h2 : min s (m / 3) = s := by omega
          simp [h, h1, h2, List.range_succ]
        · have hs : m / 3 ≤ s := by omega
          have h1 : min (s + 1) (m / 3) = m / 3 := by omega
          have h2 : min s (m / 3) = m / 3 := by omega
          simp [h, h1, h2]
    simpa [Nat.min_eq_right (Nat.div_le_self m 3)] using haux m le_rfl
  change 2 * n / 3 = ((List.range (n + n)).filter fun i => decide (3 * (i + 1) ≤ n + n)).length
  rw [hgen (n + n), List.length_range, Nat.two_mul]

theorem computableInPolyTime_trianglePacking :
    ComputableInPolyTime trianglePacking encUnary encGraph := by
  rw [trianglePacking_eq_fun]
  have h3k := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
      (ComputableInPolyTime.id' (encIn := encUnary)))
    (ComputableInPolyTime.id' (encIn := encUnary))
  have hverts : ComputableInPolyTime (fun k : ℕ => List.range (3 * k)) encUnary (encList encNat) :=
    ComputableInPolyTime.of_enc_eq (computableInPolyTime_range_nat.comp h3k) fun k => by
      congr 2; dsimp only [Function.comp_apply]; omega
  have hedges : ComputableInPolyTime
      (fun k : ℕ => (List.range k).flatMap fun i =>
        [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2), (3 * i, 3 * i + 2)])
      encUnary (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range ?_
    have hi := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd encUnary encUnary)
    have h3i := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hi
    have h3i1 := ComputableInPolyTime.binary_add' h3i (ComputableInPolyTime.const 1)
    have h3i2 := ComputableInPolyTime.binary_add' h3i (ComputableInPolyTime.const 2)
    have hlist := ComputableInPolyTime.cons' (h3i.prod h3i1)
      (ComputableInPolyTime.cons' (h3i1.prod h3i2)
        (ComputableInPolyTime.cons' (h3i.prod h3i2) (ComputableInPolyTime.const [])))
    exact ComputableInPolyTime.of_enc_eq hlist fun _ => rfl
  exact encGraph_mk_polyTime hverts hedges

/-- Every vertex of `hexWall k` (`k ≥ 2`) has degree `3`. -/
theorem hexWall_degree {k : ℕ} (hk : 2 ≤ k) (v : {u // u ∈ (hexWall k).vertices}) :
    (hexWall k).induced.degree v = 3 := by
  classical
  have hv : v.1 < 2 * k * (2 * k) := by simpa [hexWall_def] using v.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbi : {w : {u // u ∈ (hexWall k).vertices} // (hexWall k).induced.Adj v w} ≃ Fin 3 :=
    { toFun := fun ⟨w, hw⟩ => ((hexWall_adj_iff_exists_nbr hk hv).mp hw).choose
      invFun := fun i =>
        ⟨⟨hexWallNbr k v.1 i, by
          simp only [hexWall_def, List.mem_range]
          exact ((hexWall_adj_iff hk).mp (hexWallNbr_adj hk hv i)).2.1⟩,
          hexWallNbr_adj hk hv i⟩
      left_inv := fun ⟨w, hw⟩ => Subtype.ext (Subtype.ext
        ((hexWall_adj_iff_exists_nbr hk hv).mp hw).choose_spec.1)
      right_inv := fun i =>
        (((hexWall_adj_iff_exists_nbr hk hv).mp
          (hexWallNbr_adj hk hv i)).choose_spec.2 i rfl).symm }
  have hcard : ((hexWall k).induced.neighborFinset v).card =
      Fintype.card {w : {u // u ∈ (hexWall k).vertices} // (hexWall k).induced.Adj v w} := by
    rw [Fintype.card_subtype]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [hcard, Fintype.card_congr hbi, Fintype.card_fin]

/-- **Section 3.1 `⊕W[1]`-Hardness (`lem:trianglepackings`)**:
if `ℋ` contains all triangle packings (`trianglePackingClass ⊆ ℋ`), then `ParitySub ℋ` is
`⊕W[1]`-hard. -/
theorem parityW1Hard_paritySub_trianglePackings
    {ℋ : Set Graph} (hTri : trianglePackingClass ⊆ ℋ) :
    ParityW1Hard (encSubInstanceOn ℋ) (paramSub ℋ) (ParitySub ℋ) := by
  let 𝒬 : Set Graph := {Q | ∃ k, 2 ≤ k ∧ Q = lineGraph (hexWall k)}
  have hW1_Q : FPTQueryListReduction encCliqueInstance (encCpHomInstanceOn 𝒬)
      CliqueInstance.m (paramCpHom 𝒬) ParityClique (ParityCpHom 𝒬) :=
    parityClique_fptQueryList_parityCpHom_of_gridMinorFamily
      computableInPolyTime_lineHexWallCert.isComputable
      fun k hk => ⟨lineHexWallCert_isValid hk, rfl, ⟨k, hk, rfl⟩⟩
  let patternOf (Q : Graph) : Graph := trianglePacking (2 * Q.distinctVertices.length / 3)
  have hpat_poly : ComputableInPolyTime patternOf encGraph encGraph :=
    computableInPolyTime_trianglePacking.comp
      (computableInPolyTime_twoMulDivThree.comp
        ((ComputableInPolyTime.length (enc :=
          encNat)).comp Graph.computableInPolyTime_distinctVertices))
  have hpat_eq : ∀ {k : ℕ} (hk : 2 ≤ k),
      patternOf (lineGraph (hexWall k)) = trianglePacking (hexWall k).distinctVertices.length := by
    intro k hk
    dsimp only [patternOf]
    congr 1
    have hV : (lineGraph (hexWall k)).distinctVertices.length = (hexWall k).edgeList.length := by
      rw [Graph.length_distinctVertices, lineGraph_def,
        List.toFinset_card_of_nodup List.nodup_range,
        List.length_range]
    have h2e := two_mul_edgeList_length_of_regular (hexWall k) 3 (hexWall_degree hk)
    rw [hV, h2e]
    omega
  have hred : FPTQueryListReduction (encCpHomInstanceOn 𝒬) (encSubInstanceOn ℋ)
      (paramCpHom 𝒬) (paramSub ℋ) (ParityCpHom 𝒬) (ParitySub ℋ) :=
    parityCpHom_fptQueryList_paritySub_of_oddTopCoeff
      (fun Q ⟨k, hk, hQ⟩ => hQ ▸ lineGraph_noIsolated_of_regular (r := 3) (by decide)
        (hexWall_degree hk))
      patternOf hpat_poly
      (fun m => 6 * m)
      (isComputable_nat_of_computable
        (Primrec.nat_mul.comp (Primrec.const 6) Primrec.id).to_comp)
      (fun Q _ => hTri (trianglePacking_mem_trianglePackingClass _))
      (fun Q _ => by
        refine (graphSize_le_vertices_add_edges _).trans ?_
        dsimp only [patternOf, trianglePacking_def, graphSize_def]
        rw [List.length_range]
        have hflat : ((List.range (2 * Q.distinctVertices.length / 3)).flatMap fun i =>
            [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2), (3 * i, 3 * i + 2)]).length =
            3 * (2 * Q.distinctVertices.length / 3) := by
          generalize 2 * Q.distinctVertices.length / 3 = r
          induction r with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.flatMap_append, List.length_append, ih,
              List.flatMap_singleton]; simp; omega
        rw [hflat]
        omega)
      (fun Q ⟨k, hk, hQ⟩ => by
        subst hQ
        rw [hpat_eq hk]
        exact odd_fractureCoeff_lineGraph_trianglePacking (hexWall_degree hk)
          (triangleFree_of_bipartite (hexWallBipart k) (hexWall_bipartite hk)))
  exact (hW1_Q.trans hred).toFPTTuringReducible

end Papers.arxiv_2301_01696
