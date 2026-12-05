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

public import Papers.arxiv_2301_01696.GridMinor
public import Papers.arxiv_2301_01696.GridMinorPoly

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith

/-!
# Explicit Constant-Degree Grid-Minor Families

This module provides concrete, polynomial-time constructible graph families and valid `k × k`
grid-minor certificates used throughout Sections 3 and 4 of Goldberg and Roth (`arXiv:2301.01696`):

## Main definitions

* `Papers.arxiv_2301_01696.rectGrid`, `rectGridCert`: the `k × k` rectangular grid with its
  trivial `k × k` grid-minor certificate (`k ≥ 2`).
* `Papers.arxiv_2301_01696.hexWall`, `hexWallCert`: the `(2k) × (2k)` toroidal brick wall
  (`k ≥ 2`), which is simultaneously 3-regular (`hexWallNbr`), bipartite (`hexWallBipart`),
  properly 3-edge-colourable (`hexWallNbr_invol`), Hamiltonian (`hexWallHamVert`), and equipped
  with a valid `k × k` grid-minor certificate (`2`-vertex bags in rows `0..k-1`).
* `Papers.arxiv_2301_01696.torusGrid`, `torusGridCert`: the `k × k` torus grid (`k ≥ 3`), which
  is 4-regular (`torusGridNbr`) with a valid `k × k` grid-minor certificate.
* Shared row-major coordinate helpers `coord_div` and `coord_mod` used across the grid and
  hereditary/tree host constructions.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Shared Arithmetic and Polynomial-Time Helpers -/

section Helpers

theorem coord_div {m a b : ℕ} (hb : b < m) : (a * m + b) / m = a := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]

theorem coord_mod {m a b : ℕ} (hb : b < m) : (a * m + b) % m = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

theorem pair_coord_inj {k i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ < k) (hj₂ : j₂ < k)
    (heq : i₁ * k + j₁ = i₂ * k + j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hdiv : (i₁ * k + j₁) / k = (i₂ * k + j₂) / k := congrArg (· / k) heq
  have hmod : (i₁ * k + j₁) % k = (i₂ * k + j₂) % k := congrArg (· % k) heq
  rw [coord_div hj₁, coord_div hj₂] at hdiv
  rw [coord_mod hj₁, coord_mod hj₂] at hmod
  exact ⟨hdiv, hmod⟩

theorem pair_coord_lt_sq {k i j : ℕ} (hi : i < k) (hj : j < k) : i * k + j < k * k := by
  have h1 : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi
  linarith

private theorem succ_mod_eq_ite {a m : ℕ} (ha : a < m) :
    (a + 1) % m = if a + 1 < m then a + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : a + 1 = m := by omega
    rw [heq, Nat.mod_self]

private theorem pred_succ_mod {a m : ℕ} (ha : a < m) :
    ((a + m - 1) % m + 1) % m = a := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel (by omega),
      Nat.mod_self]
  · have h1 : (a + m - 1) % m = a - 1 := by
      have : a + m - 1 = (a - 1) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ha]

private theorem succ_pred_mod {a m : ℕ} (ha : a < m) :
    ((a + 1) % m + m - 1) % m = a := by
  rw [succ_mod_eq_ite ha]
  split_ifs with hlt
  · have : a + 1 + m - 1 = a + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have : a = m - 1 := by omega
    rw [zero_add, Nat.mod_eq_of_lt (by omega), this]

private theorem inv_succ_mod {a b m : ℕ} (hb : b < m) (h : (b + 1) % m = a) :
    b = (a + m - 1) % m := by
  rw [← h, succ_pred_mod hb]

theorem computableInPolyTime_range_nat :
    ComputableInPolyTime List.range encUnary (encList encNat) := by
  have h := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
    ComputableInPolyTime.range
  refine ComputableInPolyTime.of_enc_eq h fun n => ?_
  have heq : (List.range n).map id = List.range n := List.map_id _
  change encList encNat (List.range n) = encList encNat ((List.range n).map id)
  rw [heq]

private theorem computableInPolyTime_unary_mod_const (c : ℕ) (hc : 0 < c) :
    ComputableInPolyTime (fun n : ℕ => n % c) encUnary encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => if p.1 + 1 < c then p.1 + 1 else 0)
      (encPair encUnary encUnary) encUnary := by
    have hp1 := ComputableInPolyTime.fst encUnary encUnary
    have hsucc := ComputableInPolyTime.unary_add' hp1 (ComputableInPolyTime.const 1)
    have hlt := ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp hsucc)
      (ComputableInPolyTime.const c)
    have hite : ComputableInPolyTime
        (fun p : ℕ × ℕ => if decide (p.1 + 1 < c) = true then p.1 + 1 else 0)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.ite hlt hsucc (ComputableInPolyTime.const 0)
    have heq : (fun p : ℕ × ℕ => if p.1 + 1 < c then p.1 + 1 else 0) =
        fun p => if decide (p.1 + 1 < c) = true then p.1 + 1 else 0 := by
      funext p; simp
    rw [heq]; exact hite
  have hfold : ComputableInPolyTime
      (fun n : ℕ => (List.range n).foldl (fun acc _ => if acc + 1 < c then acc + 1 else 0) 0)
      encUnary encUnary := by
    refine ComputableInPolyTime.foldl' (encA := encUnary) (encL := encList encUnary)
      (encB := encUnary) (list := List.range) (init := fun _ => 0)
      ComputableInPolyTime.range (ComputableInPolyTime.const 0) hstep
      (B := fun _ => c) (PolyBounded.const c) fun n i _ => ?_
    have hle : ∀ (l : List ℕ) (acc : ℕ), acc ≤ c →
        (l.foldl (fun a _ => if a + 1 < c then a + 1 else 0) acc) ≤ c := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons _ xs ih =>
        intro acc _
        simp only [List.foldl_cons]
        refine ih _ ?_
        split_ifs <;> omega
    change (List.replicate
      (((List.range n).take i).foldl (fun a _ => if a + 1 < c then a + 1 else 0) 0) true).length ≤ c
    rw [List.length_replicate]
    exact hle ((List.range n).take i) 0 (Nat.zero_le c)
  have heq : (fun n : ℕ => (List.range n).foldl
        (fun acc _ => if acc + 1 < c then acc + 1 else 0) 0) = fun n => n % c := by
    funext n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      have hmod : n % c < c := Nat.mod_lt n hc
      have h1 : (n + 1) % c = (n % c + 1) % c := by
        rw [Nat.add_mod n 1 c, Nat.add_mod (n % c) 1 c, Nat.mod_mod]
      split_ifs with hlt
      · rw [h1, Nat.mod_eq_of_lt hlt]
      · have heqc : n % c + 1 = c := by omega
        rw [h1, heqc, Nat.mod_self]
  rw [← heq]; exact hfold

private theorem computableInPolyTime_unary_mod_succ {α : Type} {encA : α ↪ List Bool}
    {f g : α → ℕ}
    (hf : ComputableInPolyTime f encA encUnary)
    (hg : ComputableInPolyTime g encA encUnary) :
    ComputableInPolyTime (fun x => if f x + 1 < g x then f x + 1 else 0) encA encUnary := by
  have hsucc := ComputableInPolyTime.unary_add' hf (ComputableInPolyTime.const 1)
  have hlt := ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.unary_to_binary.comp hsucc)
    (ComputableInPolyTime.unary_to_binary.comp hg)
  have hite : ComputableInPolyTime
      (fun x => if decide (f x + 1 < g x) = true then f x + 1 else 0) encA encUnary :=
    ComputableInPolyTime.ite hlt hsucc (ComputableInPolyTime.const 0)
  have heq : (fun x => if f x + 1 < g x then f x + 1 else 0) =
      fun x => if decide (f x + 1 < g x) = true then f x + 1 else 0 := by
    funext x; simp
  rw [heq]; exact hite

end Helpers

/-! ### 1. Rectangular Grid `rectGrid k` -/

section RectGrid

/-- The `k × k` rectangular grid with vertex IDs `i * k + j` (`0 ≤ i, j < k`). -/
@[expose]
def rectGrid (k : ℕ) : Graph :=
  let verts := List.range (k * k)
  let hEdges := (List.range k).flatMap fun i =>
    (List.range (k - 1)).map fun j => (i * k + j, i * k + (j + 1))
  let vEdges := (List.range (k - 1)).flatMap fun i =>
    (List.range k).map fun j => (i * k + j, (i + 1) * k + j)
  ⟨verts, hEdges ++ vEdges⟩

/-- The canonical 1-vertex-bag `k × k` grid-minor certificate for `rectGrid k`. -/
@[expose]
def rectGridCert (k : ℕ) : GridMinorCert :=
  ⟨rectGrid k, k,
    (List.range k).flatMap fun i => (List.range k).map fun j => (i * k + j, (i, j))⟩

theorem rectGridCert_valid {k : ℕ} (hk : 2 ≤ k) : (rectGridCert k).IsValid := by
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (((List.range k).flatMap fun i =>
      (List.range k).map fun j => (i * k + j, (i, j))).map Prod.fst).Nodup
    rw [List.map_flatMap]
    simp only [List.map_map, Function.comp_def]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_range (n := k)).map fun j₁ j₂ heq => by omega, ?_⟩
    exact (List.nodup_range (n := k)).imp fun {i₁ i₂} hne => by
      intro x hx₁ hx₂
      rw [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨j₁, hj₁, rfl⟩
      rcases hx₂ with ⟨j₂, hj₂, heq⟩
      rw [List.mem_range] at hj₁ hj₂
      exact hne (pair_coord_inj hj₂ hj₁ heq).1.symm
  · intro e he
    simp only [rectGridCert, List.mem_flatMap, List.mem_map, List.mem_range] at he
    rcases he with ⟨i, hi, j, hj, rfl⟩
    refine ⟨?_, hi, hj⟩
    simp only [rectGridCert, rectGrid, List.mem_range]
    exact pair_coord_lt_sq hi hj
  · intro i j hi hj
    change i < k at hi; change j < k at hj
    refine ⟨i * k + j, ?_⟩
    simp only [rectGridCert, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨i, hi, j, hj, rfl⟩
  · intro i j q₁ q₂ h₁ h₂ _ _
    simp only [rectGridCert, List.mem_flatMap, List.mem_map, List.mem_range] at h₁ h₂
    rcases h₁ with ⟨i₁, _, j₁, _, heq₁⟩; rcases h₂ with ⟨i₂, _, j₂, _, heq₂⟩
    rcases Prod.mk.inj heq₁ with ⟨rfl, hij₁⟩; rcases Prod.mk.inj heq₂ with ⟨rfl, hij₂⟩
    rcases Prod.mk.inj hij₁ with ⟨rfl, rfl⟩; rcases Prod.mk.inj hij₂ with ⟨rfl, rfl⟩
    exact SimpleGraph.Reachable.refl _
  · intro i j hi hj
    change i < k at hi; change j + 1 < k at hj
    refine ⟨i * k + j, i * k + (j + 1), ?_, ?_, ?_⟩
    · simp only [rectGridCert, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, hi, j, by omega, rfl⟩
    · simp only [rectGridCert, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, hi, j + 1, hj, rfl⟩
    · refine ⟨by omega, Or.inl ?_⟩
      simp only [rectGridCert, rectGrid, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range]
      exact Or.inl ⟨i, hi, j, by omega, rfl⟩
  · intro i j hi hj
    change i + 1 < k at hi; change j < k at hj
    refine ⟨i * k + j, (i + 1) * k + j, ?_, ?_, ?_⟩
    · simp only [rectGridCert, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, by omega, j, hj, rfl⟩
    · simp only [rectGridCert, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i + 1, hi, j, hj, rfl⟩
    · refine ⟨by nlinarith, Or.inl ?_⟩
      simp only [rectGridCert, rectGrid, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range]
      exact Or.inr ⟨i, by omega, j, hj, rfl⟩

private theorem computableInPolyTime_flatMap_range_pair {β : Type} {encB : β ↪ List Bool}
    {f₁ : ℕ → ℕ} {f₂ : ℕ × ℕ → ℕ} {g : (ℕ × ℕ) × ℕ → β}
    (hf₁ : ComputableInPolyTime f₁ encUnary encUnary)
    (hf₂ : ComputableInPolyTime f₂ (encPair encUnary encUnary) encUnary)
    (hg : ComputableInPolyTime g (encPair (encPair encUnary encUnary) encUnary) encB) :
    ComputableInPolyTime
      (fun k : ℕ => (List.range (f₁ k)).flatMap fun i => (List.range (f₂ (k, i))).map fun j =>
        g ((k, i), j))
      encUnary (encList encB) :=
  ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hf₁)
    (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hf₂) hg)

private theorem gridCoord_proj_k :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => t.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
  (ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)

private theorem gridCoord_proj_i :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => t.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
  (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)

private theorem gridCoord_proj_j :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => t.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
  ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary

private theorem computableInPolyTime_gridCoord :
    ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ => t.1.2 * t.1.1 + t.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' gridCoord_proj_i gridCoord_proj_k) gridCoord_proj_j)

theorem computableInPolyTime_rectGrid :
    ComputableInPolyTime rectGrid encUnary encGraph := by
  unfold rectGrid
  have hk := ComputableInPolyTime.id' (encIn := encUnary)
  have hkk := ComputableInPolyTime.unary_mul' hk hk
  have hverts := computableInPolyTime_range_nat.comp hkk
  have hkm1 := ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 1)
  have hkB := gridCoord_proj_k
  have hiB := gridCoord_proj_i
  have hjB := gridCoord_proj_j
  have hH : ComputableInPolyTime
      (fun k : ℕ => (List.range k).flatMap fun i =>
        (List.range (k - 1)).map fun j => (i * k + j, i * k + (j + 1)))
      encUnary (encList (encPair encNat encNat)) :=
    computableInPolyTime_flatMap_range_pair hk
      (hkm1.comp (ComputableInPolyTime.fst encUnary encUnary))
      (computableInPolyTime_gridCoord.prod
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hiB hkB)
            (ComputableInPolyTime.unary_add' hjB (ComputableInPolyTime.const 1)))))
  have hV : ComputableInPolyTime
      (fun k : ℕ => (List.range (k - 1)).flatMap fun i =>
        (List.range k).map fun j => (i * k + j, (i + 1) * k + j))
      encUnary (encList (encPair encNat encNat)) :=
    computableInPolyTime_flatMap_range_pair hkm1 (ComputableInPolyTime.fst encUnary encUnary)
      (computableInPolyTime_gridCoord.prod
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul'
              (ComputableInPolyTime.unary_add' hiB (ComputableInPolyTime.const 1)) hkB)
            hjB)))
  exact encGraph_mk_polyTime hverts (ComputableInPolyTime.listAppend' hH hV)

theorem computableInPolyTime_rectGridCert :
    ComputableInPolyTime rectGridCert encUnary encGridMinorCert := by
  unfold rectGridCert
  let encA := encPair encUnary encUnary
  have hiB := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst encA encUnary)
  have hjB := ComputableInPolyTime.snd encA encUnary
  have hcell : ComputableInPolyTime
      (fun k : ℕ => (List.range k).flatMap fun i =>
        (List.range k).map fun j => (i * k + j, (i, j)))
      encUnary (encList (encPair encNat (encPair encNat encNat))) :=
    computableInPolyTime_flatMap_range_pair (ComputableInPolyTime.id' (encIn := encUnary))
      (ComputableInPolyTime.fst encUnary encUnary)
      (computableInPolyTime_gridCoord.prod
        ((ComputableInPolyTime.unary_to_binary.comp hiB).prod
          (ComputableInPolyTime.unary_to_binary.comp hjB)))
  exact encGridMinorCert_mk_polyTime computableInPolyTime_rectGrid
    ComputableInPolyTime.unary_to_binary hcell

end RectGrid

/-! ### 2. Toroidal Brick Wall `hexWall k` (3-Regular, Bipartite, 3-Edge-Coloured, Hamiltonian) -/

section HexWall

/-- The `(2k) × (2k)` toroidal brick wall (`k ≥ 2`) with vertex IDs `r * (2k) + c`
(`0 ≤ r, c < 2k`): horizontal cycle edges `(r, c) — (r, (c + 1) % 2k)` and staggered vertical
edges `(r, c) — ((r + 1) % 2k, c)` whenever `(r + c) % 2 = 1`. -/
@[expose]
def hexWall (k : ℕ) : Graph :=
  let m := 2 * k
  let verts := List.range (m * m)
  let hEdges := (List.range m).flatMap fun r =>
    (List.range m).map fun c => (r * m + c, r * m + (if c + 1 < m then c + 1 else 0))
  let vEdges := (List.range m).flatMap fun r =>
    ((List.range m).filter fun c => decide ((r + c) % 2 = 1)).map fun c =>
      (r * m + c, (if r + 1 < m then r + 1 else 0) * m + c)
  ⟨verts, hEdges ++ vEdges⟩

theorem hexWall_def (k : ℕ) :
    hexWall k = (
      let m := 2 * k
      let verts := List.range (m * m)
      let hEdges := (List.range m).flatMap fun r =>
        (List.range m).map fun c => (r * m + c, r * m + (if c + 1 < m then c + 1 else 0))
      let vEdges := (List.range m).flatMap fun r =>
        ((List.range m).filter fun c => decide ((r + c) % 2 = 1)).map fun c =>
          (r * m + c, (if r + 1 < m then r + 1 else 0) * m + c)
      ⟨verts, hEdges ++ vEdges⟩) := rfl

/-- Canonical `k × k` grid-minor certificate inside `hexWall k` with `2`-vertex bags
`B(i, j) = {(i, 2j), (i, 2j + 1)}` (`0 ≤ i, j < k`). -/
@[expose]
def hexWallCert (k : ℕ) : GridMinorCert :=
  let m := 2 * k
  ⟨hexWall k, k,
    (List.range k).flatMap fun i =>
      (List.range k).flatMap fun j =>
        [(i * m + 2 * j, (i, j)), (i * m + (2 * j + 1), (i, j))]⟩

theorem hexWallCert_def (k : ℕ) :
    hexWallCert k = (
      let m := 2 * k
      ⟨hexWall k, k,
        (List.range k).flatMap fun i =>
          (List.range k).flatMap fun j =>
            [(i * m + 2 * j, (i, j)), (i * m + (2 * j + 1), (i, j))]⟩) := rfl

/-- Adjacency characterization for `hexWall k` (`k ≥ 2`). -/
theorem hexWall_adj_iff {k : ℕ} (hk : 2 ≤ k) {u v : ℕ} :
    (hexWall k).toSimpleGraph.Adj u v ↔
      u < 2 * k * (2 * k) ∧ v < 2 * k * (2 * k) ∧
      ((u / (2 * k) = v / (2 * k) ∧
          ((u % (2 * k) + 1) % (2 * k) = v % (2 * k) ∨
           (v % (2 * k) + 1) % (2 * k) = u % (2 * k))) ∨
       (u % (2 * k) = v % (2 * k) ∧
         (((u / (2 * k) + u % (2 * k)) % 2 = 1 ∧ (u / (2 * k) + 1) % (2 * k) = v / (2 * k)) ∨
          ((v / (2 * k) + v % (2 * k)) % 2 = 1 ∧ (v / (2 * k) + 1) % (2 * k) = u / (2 * k))))) := by
  set m := 2 * k
  have hm0 : 0 < m := by omega
  have hmemE : ∀ a b, (a, b) ∈ (hexWall k).edges ↔
      (∃ r < m, ∃ c < m, a = r * m + c ∧ b = r * m + (c + 1) % m) ∨
      (∃ r < m, ∃ c < m, (r + c) % 2 = 1 ∧ a = r * m + c ∧ b = (r + 1) % m * m + c) := by
    intro a b
    simp only [hexWall, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨r, hr, c, hc, ha, hb⟩ | ⟨r, hr, c, ⟨hc, hodd⟩, ha, hb⟩)
      · exact Or.inl ⟨r, hr, c, hc, ha.symm, by rw [← hb, succ_mod_eq_ite hc]⟩
      · exact Or.inr ⟨r, hr, c, hc, hodd, ha.symm, by rw [← hb, succ_mod_eq_ite hr]⟩
    · rintro (⟨r, hr, c, hc, ha, hb⟩ | ⟨r, hr, c, hc, hodd, ha, hb⟩)
      · exact Or.inl ⟨r, hr, c, hc, ha.symm, by rw [hb, succ_mod_eq_ite hc]⟩
      · exact Or.inr ⟨r, hr, c, ⟨hc, hodd⟩, ha.symm, by rw [hb, succ_mod_eq_ite hr]⟩
  constructor
  · rintro ⟨_, hdir | hdir⟩
    · rcases (hmemE u v).mp hdir with
        ⟨r, hr, c, hc, rfl, rfl⟩ | ⟨r, hr, c, hc, hodd, rfl, rfl⟩
      · have hc' : (c + 1) % m < m := Nat.mod_lt _ hm0
        refine ⟨pair_coord_lt_sq hr hc, pair_coord_lt_sq hr hc', Or.inl ?_⟩
        rw [coord_div hc, coord_div hc', coord_mod hc, coord_mod hc']
        exact ⟨rfl, Or.inl rfl⟩
      · have hr' : (r + 1) % m < m := Nat.mod_lt _ hm0
        refine ⟨pair_coord_lt_sq hr hc, pair_coord_lt_sq hr' hc, Or.inr ?_⟩
        rw [coord_div hc, coord_div hc, coord_mod hc, coord_mod hc]
        exact ⟨rfl, Or.inl ⟨hodd, rfl⟩⟩
    · rcases (hmemE v u).mp hdir with
        ⟨r, hr, c, hc, rfl, rfl⟩ | ⟨r, hr, c, hc, hodd, rfl, rfl⟩
      · have hc' : (c + 1) % m < m := Nat.mod_lt _ hm0
        refine ⟨pair_coord_lt_sq hr hc', pair_coord_lt_sq hr hc, Or.inl ?_⟩
        rw [coord_div hc, coord_div hc', coord_mod hc, coord_mod hc']
        exact ⟨rfl, Or.inr rfl⟩
      · have hr' : (r + 1) % m < m := Nat.mod_lt _ hm0
        refine ⟨pair_coord_lt_sq hr' hc, pair_coord_lt_sq hr hc, Or.inr ?_⟩
        rw [coord_div hc, coord_div hc, coord_mod hc, coord_mod hc]
        exact ⟨rfl, Or.inr ⟨hodd, rfl⟩⟩
  · rintro ⟨hu, hv, hcond⟩
    have hru : u / m < m := Nat.div_lt_of_lt_mul hu
    have hcu : u % m < m := Nat.mod_lt u hm0
    have hrv : v / m < m := Nat.div_lt_of_lt_mul hv
    have hcv : v % m < m := Nat.mod_lt v hm0
    have hu_eq : u = u / m * m + u % m := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hv_eq : v = v / m * m + v % m := by rw [Nat.mul_comm, Nat.div_add_mod]
    rcases hcond with ⟨hreq, hc1 | hc2⟩ | ⟨hceq, ⟨hodd, hr1⟩ | ⟨hodd, hr2⟩⟩
    · have hne : u ≠ v := by
        intro heq; subst heq
        have : (u % m + 1) % m ≠ u % m := by rw [succ_mod_eq_ite hcu]; split_ifs <;> omega
        exact this hc1
      refine ⟨hne, Or.inl ((hmemE u v).mpr (Or.inl ⟨u / m, hru, u % m, hcu, hu_eq, ?_⟩))⟩
      rw [hreq, hc1]; exact hv_eq
    · have hne : u ≠ v := by
        intro heq; subst heq
        have : (u % m + 1) % m ≠ u % m := by rw [succ_mod_eq_ite hcu]; split_ifs <;> omega
        exact this hc2
      refine ⟨hne, Or.inr ((hmemE v u).mpr (Or.inl ⟨v / m, hrv, v % m, hcv, hv_eq, ?_⟩))⟩
      rw [← hreq, hc2]; exact hu_eq
    · have hne : u ≠ v := by
        intro heq; subst heq
        have : (u / m + 1) % m ≠ u / m := by rw [succ_mod_eq_ite hru]; split_ifs <;> omega
        exact this hr1
      refine ⟨hne, Or.inl ((hmemE u v).mpr (Or.inr ⟨u / m, hru, u % m, hcu, hodd, hu_eq, ?_⟩))⟩
      rw [hr1, hceq]; exact hv_eq
    · have hne : u ≠ v := by
        intro heq; subst heq
        have : (u / m + 1) % m ≠ u / m := by rw [succ_mod_eq_ite hru]; split_ifs <;> omega
        exact this hr2
      refine ⟨hne, Or.inr ((hmemE v u).mpr (Or.inr ⟨v / m, hrv, v % m, hcv, hodd, hv_eq, ?_⟩))⟩
      rw [hr2, ← hceq]; exact hu_eq

/-- Explicit bipartition of `hexWall k`: parity `(u / (2k) + u % (2k)) % 2`. -/
@[expose]
def hexWallBipart (k u : ℕ) : Bool :=
  decide ((u / (2 * k) + u % (2 * k)) % 2 = 1)

theorem hexWall_bipartite {k : ℕ} (hk : 2 ≤ k) {u v : ℕ}
    (hadj : (hexWall k).toSimpleGraph.Adj u v) :
    hexWallBipart k u ≠ hexWallBipart k v := by
  rw [hexWall_adj_iff hk] at hadj
  rcases hadj with ⟨hu, hv, hcond⟩
  set m := 2 * k with hm
  have hm0 : 0 < m := by omega
  have hru : u / m < m := Nat.div_lt_of_lt_mul hu
  have hcu : u % m < m := Nat.mod_lt u hm0
  have hrv : v / m < m := Nat.div_lt_of_lt_mul hv
  have hcv : v % m < m := Nat.mod_lt v hm0
  have hmod2 : ∀ a < m, (a + 1) % m % 2 = (a + 1) % 2 := fun a ha => by
    rw [succ_mod_eq_ite ha]; split_ifs <;> omega
  change decide ((u / m + u % m) % 2 = 1) ≠ decide ((v / m + v % m) % 2 = 1)
  rcases hcond with ⟨hreq, hc1 | hc2⟩ | ⟨hceq, ⟨_, hr1⟩ | ⟨_, hr2⟩⟩
  · have h1 : (v % m) % 2 = (u % m + 1) % 2 := by rw [← hc1]; exact hmod2 _ hcu
    rw [← hreq]; intro heq; simp only [decide_eq_decide] at heq; omega
  · have h1 : (u % m) % 2 = (v % m + 1) % 2 := by rw [← hc2]; exact hmod2 _ hcv
    rw [hreq]; intro heq; simp only [decide_eq_decide] at heq; omega
  · have h1 : (v / m) % 2 = (u / m + 1) % 2 := by rw [← hr1]; exact hmod2 _ hru
    rw [← hceq]; intro heq; simp only [decide_eq_decide] at heq; omega
  · have h1 : (u / m) % 2 = (v / m + 1) % 2 := by rw [← hr2]; exact hmod2 _ hrv
    rw [hceq]; intro heq; simp only [decide_eq_decide] at heq; omega

/-- The three distinct neighbours of vertex `u < (2k)^2` in `hexWall k`, indexed by edge colour
`Fin 3`: colour `0` (horizontal even-start edge), colour `1` (horizontal odd-start edge),
colour `2` (vertical edge). -/
@[expose]
def hexWallNbr (k u : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ =>
    if u % (2 * k) % 2 = 0 then u / (2 * k) * (2 * k) + (u % (2 * k) + 1) % (2 * k)
    else u / (2 * k) * (2 * k) + (u % (2 * k) + 2 * k - 1) % (2 * k)
  | ⟨1, _⟩ =>
    if u % (2 * k) % 2 = 1 then u / (2 * k) * (2 * k) + (u % (2 * k) + 1) % (2 * k)
    else u / (2 * k) * (2 * k) + (u % (2 * k) + 2 * k - 1) % (2 * k)
  | ⟨2, _⟩ =>
    if (u / (2 * k) + u % (2 * k)) % 2 = 1 then
      (u / (2 * k) + 1) % (2 * k) * (2 * k) + u % (2 * k)
    else (u / (2 * k) + 2 * k - 1) % (2 * k) * (2 * k) + u % (2 * k)

theorem hexWallNbr_0 (k u : ℕ) :
    hexWallNbr k u 0 =
      (if u % (2 * k) % 2 = 0 then u / (2 * k) * (2 * k) + (u % (2 * k) + 1) % (2 * k)
       else u / (2 * k) * (2 * k) + (u % (2 * k) + 2 * k - 1) % (2 * k)) := rfl

theorem hexWallNbr_1 (k u : ℕ) :
    hexWallNbr k u 1 =
      (if u % (2 * k) % 2 = 1 then u / (2 * k) * (2 * k) + (u % (2 * k) + 1) % (2 * k)
       else u / (2 * k) * (2 * k) + (u % (2 * k) + 2 * k - 1) % (2 * k)) := rfl

theorem hexWallNbr_2 (k u : ℕ) :
    hexWallNbr k u 2 =
      (if (u / (2 * k) + u % (2 * k)) % 2 = 1 then
        (u / (2 * k) + 1) % (2 * k) * (2 * k) + u % (2 * k)
       else (u / (2 * k) + 2 * k - 1) % (2 * k) * (2 * k) + u % (2 * k)) := rfl

theorem hexWallNbr_def (k u : ℕ) (i : Fin 3) :
    hexWallNbr k u i =
      match i with
      | ⟨0, _⟩ =>
        if u % (2 * k) % 2 = 0 then u / (2 * k) * (2 * k) + (u % (2 * k) + 1) % (2 * k)
        else u / (2 * k) * (2 * k) + (u % (2 * k) + 2 * k - 1) % (2 * k)
      | ⟨1, _⟩ =>
        if u % (2 * k) % 2 = 1 then u / (2 * k) * (2 * k) + (u % (2 * k) + 1) % (2 * k)
        else u / (2 * k) * (2 * k) + (u % (2 * k) + 2 * k - 1) % (2 * k)
      | ⟨2, _⟩ =>
        if (u / (2 * k) + u % (2 * k)) % 2 = 1 then
          (u / (2 * k) + 1) % (2 * k) * (2 * k) + u % (2 * k)
        else (u / (2 * k) + 2 * k - 1) % (2 * k) * (2 * k) + u % (2 * k) := by
  fin_cases i <;> rfl

theorem hexWallNbr_adj {k : ℕ} (hk : 2 ≤ k) {u : ℕ} (hu : u < 2 * k * (2 * k)) (i : Fin 3) :
    (hexWall k).toSimpleGraph.Adj u (hexWallNbr k u i) := by
  set m := 2 * k with hm
  have hm0 : 0 < m := by omega
  have hru : u / m < m := Nat.div_lt_of_lt_mul hu
  have hcu : u % m < m := Nat.mod_lt u hm0
  rw [hexWall_adj_iff hk]
  fin_cases i
  · dsimp only [hexWallNbr]; rw [← hm]
    split_ifs with hc
    · have hc' : (u % m + 1) % m < m := Nat.mod_lt _ hm0
      refine ⟨hu, pair_coord_lt_sq hru hc', Or.inl ?_⟩
      rw [coord_div hc', coord_mod hc']; exact ⟨rfl, Or.inl rfl⟩
    · have hc' : (u % m + m - 1) % m < m := Nat.mod_lt _ hm0
      refine ⟨hu, pair_coord_lt_sq hru hc', Or.inl ?_⟩
      rw [coord_div hc', coord_mod hc']; exact ⟨rfl, Or.inr (pred_succ_mod hcu)⟩
  · dsimp only [hexWallNbr]; rw [← hm]
    split_ifs with hc
    · have hc' : (u % m + 1) % m < m := Nat.mod_lt _ hm0
      refine ⟨hu, pair_coord_lt_sq hru hc', Or.inl ?_⟩
      rw [coord_div hc', coord_mod hc']; exact ⟨rfl, Or.inl rfl⟩
    · have hc' : (u % m + m - 1) % m < m := Nat.mod_lt _ hm0
      refine ⟨hu, pair_coord_lt_sq hru hc', Or.inl ?_⟩
      rw [coord_div hc', coord_mod hc']; exact ⟨rfl, Or.inr (pred_succ_mod hcu)⟩
  · dsimp only [hexWallNbr]; rw [← hm]
    split_ifs with hodd
    · have hr' : (u / m + 1) % m < m := Nat.mod_lt _ hm0
      refine ⟨hu, pair_coord_lt_sq hr' hcu, Or.inr ?_⟩
      rw [coord_div hcu, coord_mod hcu]; exact ⟨rfl, Or.inl ⟨hodd, rfl⟩⟩
    · have hr' : (u / m + m - 1) % m < m := Nat.mod_lt _ hm0
      refine ⟨hu, pair_coord_lt_sq hr' hcu, Or.inr ?_⟩
      rw [coord_div hcu, coord_mod hcu]
      have hodd' : ((u / m + m - 1) % m + u % m) % 2 = 1 := by
        have hsum_even : (u / m + u % m) % 2 = 0 := by omega
        by_cases hr0 : u / m = 0
        · rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
          have hcm : (u % m) % 2 = 0 := by rw [hr0, zero_add] at hsum_even; exact hsum_even
          omega
        · have hge1 : 1 ≤ u / m := Nat.pos_of_ne_zero hr0
          have hsub : (u / m + m - 1) % m = u / m - 1 := by
            have h1 : u / m + m - 1 = u / m - 1 + m := Nat.sub_add_comm hge1
            have hlt : u / m - 1 < m := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          rw [hsub]
          omega
      exact ⟨rfl, Or.inr ⟨hodd', pred_succ_mod hru⟩⟩

/-- `hexWallNbr k` is an involution on each colour class `i : Fin 3`, giving a proper
3-edge-colouring AND exact 3-regularity of `hexWall k` (`k ≥ 2`). -/
theorem hexWallNbr_invol {k : ℕ} (hk : 2 ≤ k) {u : ℕ} (hu : u < 2 * k * (2 * k)) (i : Fin 3) :
    hexWallNbr k (hexWallNbr k u i) i = u := by
  set m := 2 * k with hm
  have hm0 : 0 < m := by omega
  have hru : u / m < m := Nat.div_lt_of_lt_mul hu
  have hcu : u % m < m := Nat.mod_lt u hm0
  have hu_eq : u / m * m + u % m = u := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hs_par : ∀ a < m, (a + 1) % m % 2 = (a + 1) % 2 := fun a ha => by
    rw [succ_mod_eq_ite ha]; split_ifs <;> omega
  have hp_par : ∀ a < m, (a + m - 1) % m % 2 = (a + 1) % 2 := fun a ha => by
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
    · have : (a + m - 1) % m = a - 1 := by
        have h1 : a + m - 1 = (a - 1) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this]; omega
  fin_cases i
  · dsimp only
    by_cases hc : u % m % 2 = 0
    · have hinner : hexWallNbr k u ⟨0, by omega⟩ = u / m * m + (u % m + 1) % m := by
        change (if u % m % 2 = 0 then u / m * m + (u % m + 1) % m
          else u / m * m + (u % m + m - 1) % m) = _
        simp only [hc, ↓reduceIte]
      rw [hinner]
      have hc' : (u % m + 1) % m < m := Nat.mod_lt _ hm0
      change (if (u / m * m + (u % m + 1) % m) % m % 2 = 0 then
          (u / m * m + (u % m + 1) % m) / m * m + ((u / m * m + (u % m + 1) % m) % m + 1) % m
        else (u / m * m + (u % m + 1) % m) / m * m +
          ((u / m * m + (u % m + 1) % m) % m + m - 1) % m) = u
      rw [coord_div hc', coord_mod hc']
      have hne : ¬((u % m + 1) % m % 2 = 0) := by rw [hs_par _ hcu]; omega
      simp only [hne, ↓reduceIte, succ_pred_mod hcu, hu_eq]
    · have hinner : hexWallNbr k u ⟨0, by omega⟩ = u / m * m + (u % m + m - 1) % m := by
        change (if u % m % 2 = 0 then u / m * m + (u % m + 1) % m
          else u / m * m + (u % m + m - 1) % m) = _
        simp only [hc, ↓reduceIte]
      rw [hinner]
      have hc' : (u % m + m - 1) % m < m := Nat.mod_lt _ hm0
      change (if (u / m * m + (u % m + m - 1) % m) % m % 2 = 0 then
          (u / m * m + (u % m + m - 1) % m) / m * m +
            ((u / m * m + (u % m + m - 1) % m) % m + 1) % m
        else (u / m * m + (u % m + m - 1) % m) / m * m +
          ((u / m * m + (u % m + m - 1) % m) % m + m - 1) % m) = u
      rw [coord_div hc', coord_mod hc']
      have h0 : (u % m + m - 1) % m % 2 = 0 := by rw [hp_par _ hcu]; omega
      simp only [h0, ↓reduceIte, pred_succ_mod hcu, hu_eq]
  · dsimp only
    by_cases hc : u % m % 2 = 1
    · have hinner : hexWallNbr k u ⟨1, by omega⟩ = u / m * m + (u % m + 1) % m := by
        change (if u % m % 2 = 1 then u / m * m + (u % m + 1) % m
          else u / m * m + (u % m + m - 1) % m) = _
        simp only [hc, ↓reduceIte]
      rw [hinner]
      have hc' : (u % m + 1) % m < m := Nat.mod_lt _ hm0
      change (if (u / m * m + (u % m + 1) % m) % m % 2 = 1 then
          (u / m * m + (u % m + 1) % m) / m * m + ((u / m * m + (u % m + 1) % m) % m + 1) % m
        else (u / m * m + (u % m + 1) % m) / m * m +
          ((u / m * m + (u % m + 1) % m) % m + m - 1) % m) = u
      rw [coord_div hc', coord_mod hc']
      have hne : ¬((u % m + 1) % m % 2 = 1) := by rw [hs_par _ hcu]; omega
      simp only [hne, ↓reduceIte, succ_pred_mod hcu, hu_eq]
    · have hinner : hexWallNbr k u ⟨1, by omega⟩ = u / m * m + (u % m + m - 1) % m := by
        change (if u % m % 2 = 1 then u / m * m + (u % m + 1) % m
          else u / m * m + (u % m + m - 1) % m) = _
        simp only [hc, ↓reduceIte]
      rw [hinner]
      have hc' : (u % m + m - 1) % m < m := Nat.mod_lt _ hm0
      change (if (u / m * m + (u % m + m - 1) % m) % m % 2 = 1 then
          (u / m * m + (u % m + m - 1) % m) / m * m +
            ((u / m * m + (u % m + m - 1) % m) % m + 1) % m
        else (u / m * m + (u % m + m - 1) % m) / m * m +
          ((u / m * m + (u % m + m - 1) % m) % m + m - 1) % m) = u
      rw [coord_div hc', coord_mod hc']
      have h1 : (u % m + m - 1) % m % 2 = 1 := by rw [hp_par _ hcu]; omega
      simp only [h1, ↓reduceIte, pred_succ_mod hcu, hu_eq]
  · dsimp only
    by_cases hodd : (u / m + u % m) % 2 = 1
    · have hinner : hexWallNbr k u ⟨2, by omega⟩ = (u / m + 1) % m * m + u % m := by
        change (if (u / m + u % m) % 2 = 1 then (u / m + 1) % m * m + u % m
          else (u / m + m - 1) % m * m + u % m) = _
        simp only [hodd, ↓reduceIte]
      rw [hinner]
      change (if (((u / m + 1) % m * m + u % m) / m +
          ((u / m + 1) % m * m + u % m) % m) % 2 = 1
        then (((u / m + 1) % m * m + u % m) / m + 1) % m * m +
          ((u / m + 1) % m * m + u % m) % m
        else (((u / m + 1) % m * m + u % m) / m + m - 1) % m * m +
          ((u / m + 1) % m * m + u % m) % m) = u
      rw [coord_div hcu, coord_mod hcu]
      have hne : ¬(((u / m + 1) % m + u % m) % 2 = 1) := by have := hs_par _ hru; omega
      simp only [hne, ↓reduceIte, succ_pred_mod hru, hu_eq]
    · have hinner : hexWallNbr k u ⟨2, by omega⟩ = (u / m + m - 1) % m * m + u % m := by
        change (if (u / m + u % m) % 2 = 1 then (u / m + 1) % m * m + u % m
          else (u / m + m - 1) % m * m + u % m) = _
        simp only [hodd, ↓reduceIte]
      rw [hinner]
      change (if (((u / m + m - 1) % m * m + u % m) / m +
          ((u / m + m - 1) % m * m + u % m) % m) % 2 = 1
        then (((u / m + m - 1) % m * m + u % m) / m + 1) % m * m +
          ((u / m + m - 1) % m * m + u % m) % m
        else (((u / m + m - 1) % m * m + u % m) / m + m - 1) % m * m +
          ((u / m + m - 1) % m * m + u % m) % m) = u
      rw [coord_div hcu, coord_mod hcu]
      have h1 : ((u / m + m - 1) % m + u % m) % 2 = 1 := by have := hp_par _ hru; omega
      simp only [h1, ↓reduceIte, pred_succ_mod hru, hu_eq]

/-- Every neighbour of `u` in `hexWall k` (`k ≥ 2`) is `hexWallNbr k u i` for a unique
`i : Fin 3`. -/
theorem hexWall_adj_iff_exists_nbr {k : ℕ} (hk : 2 ≤ k) {u v : ℕ} (hu : u < 2 * k * (2 * k)) :
    (hexWall k).toSimpleGraph.Adj u v ↔ ∃! i : Fin 3, hexWallNbr k u i = v := by
  set m := 2 * k with hm
  have hm0 : 0 < m := by omega
  have hru : u / m < m := Nat.div_lt_of_lt_mul hu
  have hcu : u % m < m := Nat.mod_lt u hm0
  have hinj : Function.Injective (hexWallNbr k u) := by
    intro i j hij
    have hsp_ne : ∀ a < m, (a + 1) % m ≠ (a + m - 1) % m := fun a ha => by
      rw [succ_mod_eq_ite ha]
      by_cases ha0 : a = 0
      · subst ha0
        rw [Nat.zero_add m, Nat.mod_eq_of_lt (by omega : m - 1 < m)]; split_ifs <;> omega
      · have h1 : (a + m - 1) % m = a - 1 := by
          have : a + m - 1 = (a - 1) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]; split_ifs <;> omega
    have hru_ne_s : (u / m + 1) % m ≠ u / m := by rw [succ_mod_eq_ite hru]; split_ifs <;> omega
    have hru_ne_p : (u / m + m - 1) % m ≠ u / m := by
      by_cases h0 : u / m = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
      · have hpos : 1 ≤ u / m := Nat.pos_of_ne_zero h0
        have h1 : u / m + m - 1 = u / m - 1 + m := Nat.sub_add_comm hpos
        have hlt : u / m - 1 < m := by omega
        have hmod : (u / m + m - 1) % m = u / m - 1 := by
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        rw [hmod]; omega
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      dsimp only [hexWallNbr] at hij
      rw [← hm] at hij
      split_ifs at hij
      all_goals
        first
        | exact hsp_ne _ hcu (pair_coord_inj (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) hij).2
        | exact hsp_ne _ hcu (pair_coord_inj (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) hij).2.symm
        | exact hru_ne_s (pair_coord_inj (Nat.mod_lt _ hm0) hcu hij).1.symm
        | exact hru_ne_s (pair_coord_inj hcu (Nat.mod_lt _ hm0) hij).1
        | exact hru_ne_p (pair_coord_inj (Nat.mod_lt _ hm0) hcu hij).1.symm
        | exact hru_ne_p (pair_coord_inj hcu (Nat.mod_lt _ hm0) hij).1
        | omega
  constructor
  · intro hadj
    rw [hexWall_adj_iff hk, ← hm] at hadj
    rcases hadj with ⟨_, hv, hcond⟩
    have hrv : v / m < m := Nat.div_lt_of_lt_mul hv
    have hcv : v % m < m := Nat.mod_lt v hm0
    have hv_eq : v = v / m * m + v % m := by rw [Nat.mul_comm, Nat.div_add_mod]
    suffices ∃ i : Fin 3, hexWallNbr k u i = v by
      rcases this with ⟨i, hi⟩
      exact ⟨i, hi, fun j hj => hinj (hj.trans hi.symm)⟩
    rcases hcond with ⟨hreq, hc1 | hc2⟩ | ⟨hceq, ⟨hodd, hr1⟩ | ⟨_, hr2⟩⟩
    · by_cases hp : u % m % 2 = 0
      · refine ⟨⟨0, by omega⟩, ?_⟩
        change (if u % m % 2 = 0 then u / m * m + (u % m + 1) % m
          else u / m * m + (u % m + m - 1) % m) = v
        simp only [hp, ↓reduceIte]; rw [hreq, hc1, ← hv_eq]
      · have hp1 : u % m % 2 = 1 := by omega
        refine ⟨⟨1, by omega⟩, ?_⟩
        change (if u % m % 2 = 1 then u / m * m + (u % m + 1) % m
          else u / m * m + (u % m + m - 1) % m) = v
        simp only [hp1, ↓reduceIte]; rw [hreq, hc1, ← hv_eq]
    · have hcv_eq := inv_succ_mod hcv hc2
      by_cases hp : u % m % 2 = 0
      · have hne : ¬(u % m % 2 = 1) := by omega
        refine ⟨⟨1, by omega⟩, ?_⟩
        change (if u % m % 2 = 1 then u / m * m + (u % m + 1) % m
          else u / m * m + (u % m + m - 1) % m) = v
        simp only [hne, ↓reduceIte]; rw [hreq, ← hcv_eq, ← hv_eq]
      · refine ⟨⟨0, by omega⟩, ?_⟩
        change (if u % m % 2 = 0 then u / m * m + (u % m + 1) % m
          else u / m * m + (u % m + m - 1) % m) = v
        simp only [hp, ↓reduceIte]; rw [hreq, ← hcv_eq, ← hv_eq]
    · refine ⟨⟨2, by omega⟩, ?_⟩
      change (if (u / m + u % m) % 2 = 1 then (u / m + 1) % m * m + u % m
        else (u / m + m - 1) % m * m + u % m) = v
      simp only [hodd, ↓reduceIte]; rw [hr1, hceq, ← hv_eq]
    · have hrv_eq := inv_succ_mod hrv hr2
      have hne : ¬((u / m + u % m) % 2 = 1) := by
        rw [hceq, ← hr2, succ_mod_eq_ite hrv]; split_ifs <;> omega
      refine ⟨⟨2, by omega⟩, ?_⟩
      change (if (u / m + u % m) % 2 = 1 then (u / m + 1) % m * m + u % m
        else (u / m + m - 1) % m * m + u % m) = v
      simp only [hne, ↓reduceIte]; rw [← hrv_eq, hceq, ← hv_eq]
  · rintro ⟨i, rfl, _⟩
    exact hexWallNbr_adj hk hu i

/-- Explicit snake Hamiltonian cycle ordering of `hexWall k` (`0 ≤ t < (2k)^2`). -/
@[expose]
def hexWallHamVert (k t : ℕ) : ℕ :=
  if t / (2 * k) % 2 = 0 then t / (2 * k) * (2 * k) + t % (2 * k)
  else t / (2 * k) * (2 * k) + (2 * k - 1 - t % (2 * k))

theorem hexWallHamVert_def (k t : ℕ) :
    hexWallHamVert k t = (
      if t / (2 * k) % 2 = 0 then t / (2 * k) * (2 * k) + t % (2 * k)
      else t / (2 * k) * (2 * k) + (2 * k - 1 - t % (2 * k))) := rfl

theorem hexWallHamVert_lt {k t : ℕ} (hk : 2 ≤ k) (ht : t < 2 * k * (2 * k)) :
    hexWallHamVert k t < 2 * k * (2 * k) := by
  set m := 2 * k with hm
  have hm0 : 0 < m := by omega
  have hr : t / m < m := Nat.div_lt_of_lt_mul ht
  have hs : t % m < m := Nat.mod_lt t hm0
  unfold hexWallHamVert
  rw [← hm]
  split_ifs
  · exact pair_coord_lt_sq hr hs
  · exact pair_coord_lt_sq hr (by omega)

theorem hexWallHamVert_bij {k : ℕ} (hk : 2 ≤ k) :
    Function.Bijective (fun t : Fin (2 * k * (2 * k)) =>
      (⟨hexWallHamVert k t.1, hexWallHamVert_lt hk t.2⟩ : Fin (2 * k * (2 * k)))) := by
  set m := 2 * k with hm
  have hm0 : 0 < m := by omega
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  intro t₁ t₂ heq
  have hval : hexWallHamVert k t₁.1 = hexWallHamVert k t₂.1 := congrArg Fin.val heq
  have hs₁ : t₁.1 % m < m := Nat.mod_lt t₁.1 hm0
  have hs₂ : t₂.1 % m < m := Nat.mod_lt t₂.1 hm0
  change (if t₁.1 / m % 2 = 0 then t₁.1 / m * m + t₁.1 % m
      else t₁.1 / m * m + (m - 1 - t₁.1 % m)) =
    (if t₂.1 / m % 2 = 0 then t₂.1 / m * m + t₂.1 % m
      else t₂.1 / m * m + (m - 1 - t₂.1 % m)) at hval
  apply Fin.ext
  have ht₁_eq : t₁.1 = t₁.1 / m * m + t₁.1 % m := by
    have := Nat.div_add_mod t₁.1 m; linarith
  have ht₂_eq : t₂.1 = t₂.1 / m * m + t₂.1 % m := by
    have := Nat.div_add_mod t₂.1 m; linarith
  split_ifs at hval with h1 h2 h2
  · have h := pair_coord_inj hs₁ hs₂ hval
    rw [ht₁_eq, ht₂_eq, h.1, h.2]
  · have h := pair_coord_inj hs₁ (by omega : m - 1 - t₂.1 % m < m) hval
    rw [h.1] at h1; exact absurd h1 h2
  · have h := pair_coord_inj (by omega : m - 1 - t₁.1 % m < m) hs₂ hval
    rw [h.1] at h1; exact absurd h2 h1
  · have h := pair_coord_inj (by omega : m - 1 - t₁.1 % m < m)
      (by omega : m - 1 - t₂.1 % m < m) hval
    have hs_eq : t₁.1 % m = t₂.1 % m := by omega
    rw [ht₁_eq, ht₂_eq, h.1, hs_eq]

/-- Consecutive vertices along `hexWallHamVert k` form a Hamiltonian cycle in `hexWall k`. -/
theorem hexWallHamVert_cycle {k : ℕ} (hk : 2 ≤ k) {t : ℕ} (ht : t < 2 * k * (2 * k)) :
    (hexWall k).toSimpleGraph.Adj
      (hexWallHamVert k t) (hexWallHamVert k ((t + 1) % (2 * k * (2 * k)))) := by
  set m := 2 * k with hm
  have hm0 : 0 < m := by omega
  have hm2 : 0 < m * m := by nlinarith
  have hs : t % m < m := Nat.mod_lt t hm0
  rw [hexWall_adj_iff hk]
  refine ⟨hexWallHamVert_lt hk ht, hexWallHamVert_lt hk (Nat.mod_lt _ hm2), ?_⟩
  by_cases hlast : t + 1 = m * m
  · have hmod : (t + 1) % (m * m) = 0 := by rw [hlast, Nat.mod_self]
    rw [hmod]
    have ht_eq : t = (m - 1) * m + (m - 1) := by
      have h1 : (m - 1) * m + m = m * m := by
        have : m - 1 + 1 = m := by omega
        calc (m - 1) * m + m = (m - 1 + 1) * m := by ring
        _ = m * m := by rw [this]
      omega
    have hrm : t / m = m - 1 := by rw [ht_eq, coord_div (by omega : m - 1 < m)]
    have hsm : t % m = m - 1 := by rw [ht_eq, coord_mod (by omega : m - 1 < m)]
    have hne : ¬((m - 1) % 2 = 0) := by omega
    have hu_val : hexWallHamVert k t = (m - 1) * m + 0 := by
      simp only [hexWallHamVert, ← hm, hrm, hsm, hne, ↓reduceIte, Nat.sub_self]
    have hv_val : hexWallHamVert k 0 = 0 * m + 0 := by
      simp [hexWallHamVert]
    rw [hu_val, hv_val, coord_div hm0, coord_mod hm0, coord_div hm0, coord_mod hm0]
    refine Or.inr ⟨rfl, Or.inl ⟨by omega, ?_⟩⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
  · have ht1 : t + 1 < m * m := by omega
    rw [Nat.mod_eq_of_lt ht1]
    by_cases hs1 : t % m + 1 < m
    · have ht_next : t + 1 = t / m * m + (t % m + 1) := by
        have := Nat.div_add_mod t m; linarith
      have hdiv1 : (t + 1) / m = t / m := by rw [ht_next, coord_div hs1]
      have hmod1 : (t + 1) % m = t % m + 1 := by rw [ht_next, coord_mod hs1]
      by_cases hev : t / m % 2 = 0
      · have hu_val : hexWallHamVert k t = t / m * m + t % m := by
          simp only [hexWallHamVert, ← hm, hev, ↓reduceIte]
        have hv_val : hexWallHamVert k (t + 1) = t / m * m + (t % m + 1) := by
          simp only [hexWallHamVert, ← hm, hdiv1, hmod1, hev, ↓reduceIte]
        rw [hu_val, hv_val, coord_div hs, coord_mod hs, coord_div hs1, coord_mod hs1]
        exact Or.inl ⟨rfl, Or.inl (Nat.mod_eq_of_lt hs1)⟩
      · have hlt1 : m - 1 - t % m < m := by omega
        have hlt2 : m - 1 - (t % m + 1) < m := by omega
        have hu_val : hexWallHamVert k t = t / m * m + (m - 1 - t % m) := by
          simp only [hexWallHamVert, ← hm, hev, ↓reduceIte]
        have hv_val : hexWallHamVert k (t + 1) = t / m * m + (m - 1 - (t % m + 1)) := by
          simp only [hexWallHamVert, ← hm, hdiv1, hmod1, hev, ↓reduceIte]
        rw [hu_val, hv_val, coord_div hlt1, coord_mod hlt1, coord_div hlt2, coord_mod hlt2]
        refine Or.inl ⟨rfl, Or.inr ?_⟩
        have heq : m - 1 - (t % m + 1) + 1 = m - 1 - t % m := by omega
        rw [heq, Nat.mod_eq_of_lt hlt1]
    · have hsm : t % m = m - 1 := by omega
      have hr1 : t / m + 1 < m := by
        have h1 : t = t / m * m + (m - 1) := by
          have := Nat.div_add_mod t m; linarith
        have h2 : t + 1 = (t / m + 1) * m := by linarith
        by_contra hge
        have : m * m ≤ (t / m + 1) * m := Nat.mul_le_mul_right m (by omega)
        omega
      have ht_next : t + 1 = (t / m + 1) * m + 0 := by
        have := Nat.div_add_mod t m; linarith
      have hdiv1 : (t + 1) / m = t / m + 1 := by rw [ht_next, coord_div hm0]
      have hmod1 : (t + 1) % m = 0 := by rw [ht_next, coord_mod hm0]
      by_cases hev : t / m % 2 = 0
      · have hodd1 : ¬((t / m + 1) % 2 = 0) := by omega
        have hlt : m - 1 < m := by omega
        have hu_val : hexWallHamVert k t = t / m * m + (m - 1) := by
          simp only [hexWallHamVert, ← hm, hsm, hev, ↓reduceIte]
        have hv_val : hexWallHamVert k (t + 1) = (t / m + 1) * m + (m - 1) := by
          simp only [hexWallHamVert, ← hm, hdiv1, hmod1, hodd1, ↓reduceIte, Nat.sub_zero]
        rw [hu_val, hv_val, coord_div hlt, coord_mod hlt, coord_div hlt, coord_mod hlt]
        exact Or.inr ⟨rfl, Or.inl ⟨by omega, Nat.mod_eq_of_lt hr1⟩⟩
      · have hev1 : (t / m + 1) % 2 = 0 := by omega
        have hu_val : hexWallHamVert k t = t / m * m + 0 := by
          simp only [hexWallHamVert, ← hm, hsm, hev, ↓reduceIte, Nat.sub_self]
        have hv_val : hexWallHamVert k (t + 1) = (t / m + 1) * m + 0 := by
          simp only [hexWallHamVert, ← hm, hdiv1, hmod1, hev1, ↓reduceIte]
        rw [hu_val, hv_val, coord_div hm0, coord_mod hm0, coord_div hm0, coord_mod hm0]
        exact Or.inr ⟨rfl, Or.inl ⟨by omega, Nat.mod_eq_of_lt hr1⟩⟩

/-- `hexWallCert k` is a valid `k × k` grid-minor certificate for every `k ≥ 2`. -/
theorem hexWallCert_valid {k : ℕ} (hk : 2 ≤ k) : (hexWallCert k).IsValid := by
  set m := 2 * k with hm
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (((List.range k).flatMap fun i =>
      (List.range k).flatMap fun j =>
        [(i * m + 2 * j, (i, j)), (i * m + (2 * j + 1), (i, j))]).map Prod.fst).Nodup
    rw [List.map_flatMap]
    simp only [List.map_flatMap, List.map_cons, List.map_nil]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ => ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_false_eq_true, List.nodup_nil, and_true]; omega
      · exact (List.nodup_range (n := k)).imp fun {j₁ j₂} hne => by
          intro x hx₁ hx₂
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx₁ hx₂
          omega
    · exact (List.nodup_range (n := k)).imp fun {i₁ i₂} hne => by
        intro x hx₁ hx₂
        rw [List.mem_flatMap] at hx₁ hx₂
        rcases hx₁ with ⟨j₁, hj₁, hx₁⟩
        rcases hx₂ with ⟨j₂, hj₂, hx₂⟩
        rw [List.mem_range] at hj₁ hj₂
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with heq | heq
        · exact hne (pair_coord_inj (by omega) (by omega) heq).1
        · exact hne (pair_coord_inj (by omega) (by omega) heq).1
        · exact hne (pair_coord_inj (by omega) (by omega) heq).1
        · exact hne (pair_coord_inj (by omega) (by omega) heq).1
  · intro e he
    simp only [hexWallCert, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.mem_nil_iff, or_false] at he
    rcases he with ⟨i, hi, j, hj, rfl | rfl⟩
    · refine ⟨?_, hi, hj⟩
      simp only [hexWallCert, hexWall, List.mem_range]
      exact pair_coord_lt_sq (by omega) (by omega)
    · refine ⟨?_, hi, hj⟩
      simp only [hexWallCert, hexWall, List.mem_range]
      exact pair_coord_lt_sq (by omega) (by omega)
  · intro i j hi hj
    change i < k at hi; change j < k at hj
    refine ⟨i * m + 2 * j, ?_⟩
    simp only [hexWallCert, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.mem_nil_iff, or_false]
    exact ⟨i, hi, j, hj, Or.inl rfl⟩
  · intro i j q₁ q₂ h₁ h₂ _ _
    have hadj_bag : ∀ a b, a < k → b < k →
        (hexWall k).toSimpleGraph.Adj (a * m + 2 * b) (a * m + (2 * b + 1)) := fun a b ha hb => by
      rw [hexWall_adj_iff hk]
      refine ⟨pair_coord_lt_sq (by omega) (by omega), pair_coord_lt_sq (by omega) (by omega),
        Or.inl ?_⟩
      rw [coord_div (by omega : 2 * b < m), coord_div (by omega : 2 * b + 1 < m),
        coord_mod (by omega : 2 * b < m), coord_mod (by omega : 2 * b + 1 < m)]
      exact ⟨rfl, Or.inl (Nat.mod_eq_of_lt (by omega))⟩
    simp only [hexWallCert, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.mem_nil_iff, or_false] at h₁ h₂
    rcases h₁ with ⟨i₁, hi₁, j₁, hj₁, heq₁ | heq₁⟩ <;>
      rcases h₂ with ⟨i₂, _, j₂, _, heq₂ | heq₂⟩
    · rcases Prod.mk.inj heq₁ with ⟨rfl, hij₁⟩; rcases Prod.mk.inj heq₂ with ⟨rfl, hij₂⟩
      rcases Prod.mk.inj hij₁ with ⟨rfl, rfl⟩; rcases Prod.mk.inj hij₂ with ⟨rfl, rfl⟩
      exact SimpleGraph.Reachable.refl _
    · rcases Prod.mk.inj heq₁ with ⟨rfl, hij₁⟩; rcases Prod.mk.inj heq₂ with ⟨rfl, hij₂⟩
      rcases Prod.mk.inj hij₁ with ⟨rfl, rfl⟩; rcases Prod.mk.inj hij₂ with ⟨rfl, rfl⟩
      exact SimpleGraph.Adj.reachable (hadj_bag i j hi₁ hj₁)
    · rcases Prod.mk.inj heq₁ with ⟨rfl, hij₁⟩; rcases Prod.mk.inj heq₂ with ⟨rfl, hij₂⟩
      rcases Prod.mk.inj hij₁ with ⟨rfl, rfl⟩; rcases Prod.mk.inj hij₂ with ⟨rfl, rfl⟩
      exact SimpleGraph.Adj.reachable (hadj_bag i j hi₁ hj₁).symm
    · rcases Prod.mk.inj heq₁ with ⟨rfl, hij₁⟩; rcases Prod.mk.inj heq₂ with ⟨rfl, hij₂⟩
      rcases Prod.mk.inj hij₁ with ⟨rfl, rfl⟩; rcases Prod.mk.inj hij₂ with ⟨rfl, rfl⟩
      exact SimpleGraph.Reachable.refl _
  · intro i j hi hj
    change i < k at hi; change j + 1 < k at hj
    refine ⟨i * m + (2 * j + 1), i * m + 2 * (j + 1), ?_, ?_, ?_⟩
    · simp only [hexWallCert, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.mem_nil_iff, or_false]
      exact ⟨i, hi, j, by omega, Or.inr rfl⟩
    · simp only [hexWallCert, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.mem_nil_iff, or_false]
      exact ⟨i, hi, j + 1, hj, Or.inl rfl⟩
    · change (hexWall k).toSimpleGraph.Adj _ _
      rw [hexWall_adj_iff hk]
      refine ⟨pair_coord_lt_sq (by omega) (by omega), pair_coord_lt_sq (by omega) (by omega),
        Or.inl ?_⟩
      rw [coord_div (by omega : 2 * j + 1 < m), coord_div (by omega : 2 * (j + 1) < m),
        coord_mod (by omega : 2 * j + 1 < m), coord_mod (by omega : 2 * (j + 1) < m)]
      refine ⟨rfl, Or.inl ?_⟩
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
      exact Nat.mod_eq_of_lt (by omega)
  · intro i j hi hj
    change i + 1 < k at hi; change j < k at hj
    by_cases hpar : i % 2 = 1
    · refine ⟨i * m + 2 * j, (i + 1) * m + 2 * j, ?_, ?_, ?_⟩
      · simp only [hexWallCert, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.mem_nil_iff, or_false]
        exact ⟨i, by omega, j, hj, Or.inl rfl⟩
      · simp only [hexWallCert, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.mem_nil_iff, or_false]
        exact ⟨i + 1, hi, j, hj, Or.inl rfl⟩
      · change (hexWall k).toSimpleGraph.Adj _ _
        rw [hexWall_adj_iff hk]
        refine ⟨pair_coord_lt_sq (by omega) (by omega), pair_coord_lt_sq (by omega) (by omega),
          Or.inr ?_⟩
        rw [coord_div (by omega : 2 * j < m), coord_div (by omega : 2 * j < m),
          coord_mod (by omega : 2 * j < m), coord_mod (by omega : 2 * j < m)]
        exact ⟨rfl, Or.inl ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩⟩
    · refine ⟨i * m + (2 * j + 1), (i + 1) * m + (2 * j + 1), ?_, ?_, ?_⟩
      · simp only [hexWallCert, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.mem_nil_iff, or_false]
        exact ⟨i, by omega, j, hj, Or.inr rfl⟩
      · simp only [hexWallCert, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.mem_nil_iff, or_false]
        exact ⟨i + 1, hi, j, hj, Or.inr rfl⟩
      · change (hexWall k).toSimpleGraph.Adj _ _
        rw [hexWall_adj_iff hk]
        refine ⟨pair_coord_lt_sq (by omega) (by omega), pair_coord_lt_sq (by omega) (by omega),
          Or.inr ?_⟩
        rw [coord_div (by omega : 2 * j + 1 < m), coord_div (by omega : 2 * j + 1 < m),
          coord_mod (by omega : 2 * j + 1 < m), coord_mod (by omega : 2 * j + 1 < m)]
        exact ⟨rfl, Or.inl ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩⟩

theorem computableInPolyTime_hexWall :
    ComputableInPolyTime hexWall encUnary encGraph := by
  unfold hexWall
  have hk := ComputableInPolyTime.id' (encIn := encUnary)
  have hm := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk
  have hmm := ComputableInPolyTime.unary_mul' hm hm
  have hverts := computableInPolyTime_range_nat.comp hmm
  have hH : ComputableInPolyTime
      (fun k : ℕ => (List.range (2 * k)).flatMap fun r =>
        (List.range (2 * k)).map fun c =>
          (r * (2 * k) + c, r * (2 * k) + if c + 1 < 2 * k then c + 1 else 0))
      encUnary (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) ?_
    let encA := encPair encUnary encUnary
    have hmA := hm.comp (ComputableInPolyTime.fst encUnary encUnary)
    have hrA := ComputableInPolyTime.snd encUnary encUnary
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hmA) ?_
    have hmB := hmA.comp (ComputableInPolyTime.fst encA encUnary)
    have hrB := hrA.comp (ComputableInPolyTime.fst encA encUnary)
    have hcB := ComputableInPolyTime.snd encA encUnary
    have hrm := ComputableInPolyTime.unary_mul' hrB hmB
    have hu := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hrm hcB)
    have hc' := computableInPolyTime_unary_mod_succ hcB hmB
    have hv := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hrm hc')
    exact hu.prod hv
  have hV : ComputableInPolyTime
      (fun k : ℕ => (List.range (2 * k)).flatMap fun r =>
        ((List.range (2 * k)).filter fun c => decide ((r + c) % 2 = 1)).map fun c =>
          (r * (2 * k) + c, (if r + 1 < 2 * k then r + 1 else 0) * (2 * k) + c))
      encUnary (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) ?_
    let encA := encPair encUnary encUnary
    have hmA := hm.comp (ComputableInPolyTime.fst encUnary encUnary)
    have hrA := ComputableInPolyTime.snd encUnary encUnary
    have hfilt : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range (2 * p.1)).filter fun c => decide ((p.2 + c) % 2 = 1))
        encA (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hmA) ?_
      have hrB := hrA.comp (ComputableInPolyTime.fst encA encUnary)
      have hcB := ComputableInPolyTime.snd encA encUnary
      have hmod2 := (computableInPolyTime_unary_mod_const 2 (by omega)).comp
        (ComputableInPolyTime.unary_add' hrB hcB)
      exact ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_to_binary.comp hmod2)
        (ComputableInPolyTime.const 1)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hmB := hmA.comp (ComputableInPolyTime.fst encA encUnary)
    have hrB := hrA.comp (ComputableInPolyTime.fst encA encUnary)
    have hcB := ComputableInPolyTime.snd encA encUnary
    have hu := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hrB hmB) hcB)
    have hr' := computableInPolyTime_unary_mod_succ hrB hmB
    have hv := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hr' hmB) hcB)
    exact hu.prod hv
  exact encGraph_mk_polyTime hverts (ComputableInPolyTime.listAppend' hH hV)

theorem computableInPolyTime_hexWallCert :
    ComputableInPolyTime hexWallCert encUnary encGridMinorCert := by
  unfold hexWallCert
  have hcell : ComputableInPolyTime
      (fun k : ℕ => (List.range k).flatMap fun i =>
        (List.range k).flatMap fun j =>
          [(i * (2 * k) + 2 * j, (i, j)), (i * (2 * k) + (2 * j + 1), (i, j))])
      encUnary (encList (encPair encNat (encPair encNat encNat))) := by
    refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.range ?_
    let encA := encPair encUnary encUnary
    have hkA := ComputableInPolyTime.fst encUnary encUnary
    have hiA := ComputableInPolyTime.snd encUnary encUnary
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hkA) ?_
    have hkB := hkA.comp (ComputableInPolyTime.fst encA encUnary)
    have hiB := hiA.comp (ComputableInPolyTime.fst encA encUnary)
    have hjB := ComputableInPolyTime.snd encA encUnary
    have hmB := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hkB
    have him := ComputableInPolyTime.unary_mul' hiB hmB
    have h2j := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hjB
    have hu1 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' him h2j)
    have hu2 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' him
        (ComputableInPolyTime.unary_add' h2j (ComputableInPolyTime.const 1)))
    have hij := (ComputableInPolyTime.unary_to_binary.comp hiB).prod
      (ComputableInPolyTime.unary_to_binary.comp hjB)
    exact ComputableInPolyTime.cons' (hu1.prod hij)
      (ComputableInPolyTime.cons' (hu2.prod hij) (ComputableInPolyTime.const []))
  exact encGridMinorCert_mk_polyTime computableInPolyTime_hexWall
    ComputableInPolyTime.unary_to_binary hcell

end HexWall

/-! ### 3. Torus Grid `torusGrid k` (4-Regular) -/

section TorusGrid

/-- The `k × k` toroidal grid (`k ≥ 3`), which is 4-regular and contains a `k × k` grid minor. -/
@[expose]
def torusGrid (k : ℕ) : Graph :=
  let verts := List.range (k * k)
  let hEdges := (List.range k).flatMap fun i =>
    (List.range k).map fun j => (i * k + j, i * k + (if j + 1 < k then j + 1 else 0))
  let vEdges := (List.range k).flatMap fun i =>
    (List.range k).map fun j => (i * k + j, (if i + 1 < k then i + 1 else 0) * k + j)
  ⟨verts, hEdges ++ vEdges⟩

theorem torusGrid_def (k : ℕ) :
    torusGrid k = (
      let verts := List.range (k * k)
      let hEdges := (List.range k).flatMap fun i =>
        (List.range k).map fun j => (i * k + j, i * k + (if j + 1 < k then j + 1 else 0))
      let vEdges := (List.range k).flatMap fun i =>
        (List.range k).map fun j => (i * k + j, (if i + 1 < k then i + 1 else 0) * k + j)
      ⟨verts, hEdges ++ vEdges⟩) := rfl

/-- Canonical `k × k` grid-minor certificate inside `torusGrid k` (`k ≥ 3`). -/
@[expose]
def torusGridCert (k : ℕ) : GridMinorCert :=
  ⟨torusGrid k, k,
    (List.range k).flatMap fun i => (List.range k).map fun j => (i * k + j, (i, j))⟩

theorem torusGrid_adj_iff {k : ℕ} (hk : 3 ≤ k) {u v : ℕ} :
    (torusGrid k).toSimpleGraph.Adj u v ↔
      u < k * k ∧ v < k * k ∧
      ((u / k = v / k ∧ ((u % k + 1) % k = v % k ∨ (v % k + 1) % k = u % k)) ∨
       (u % k = v % k ∧ ((u / k + 1) % k = v / k ∨ (v / k + 1) % k = u / k))) := by
  have hk0 : 0 < k := by omega
  have hmemE : ∀ a b, (a, b) ∈ (torusGrid k).edges ↔
      (∃ i < k, ∃ j < k, a = i * k + j ∧ b = i * k + (j + 1) % k) ∨
      (∃ i < k, ∃ j < k, a = i * k + j ∧ b = (i + 1) % k * k + j) := by
    intro a b
    simp only [torusGrid, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro (⟨i, hi, j, hj, ha, hb⟩ | ⟨i, hi, j, hj, ha, hb⟩)
      · exact Or.inl ⟨i, hi, j, hj, ha.symm, by rw [← hb, succ_mod_eq_ite hj]⟩
      · exact Or.inr ⟨i, hi, j, hj, ha.symm, by rw [← hb, succ_mod_eq_ite hi]⟩
    · rintro (⟨i, hi, j, hj, ha, hb⟩ | ⟨i, hi, j, hj, ha, hb⟩)
      · exact Or.inl ⟨i, hi, j, hj, ha.symm, by rw [hb, succ_mod_eq_ite hj]⟩
      · exact Or.inr ⟨i, hi, j, hj, ha.symm, by rw [hb, succ_mod_eq_ite hi]⟩
  constructor
  · rintro ⟨_, hdir | hdir⟩
    · rcases (hmemE u v).mp hdir with ⟨i, hi, j, hj, rfl, rfl⟩ | ⟨i, hi, j, hj, rfl, rfl⟩
      · have hj' : (j + 1) % k < k := Nat.mod_lt _ hk0
        refine ⟨pair_coord_lt_sq hi hj, pair_coord_lt_sq hi hj', Or.inl ?_⟩
        rw [coord_div hj, coord_div hj', coord_mod hj, coord_mod hj']
        exact ⟨rfl, Or.inl rfl⟩
      · have hi' : (i + 1) % k < k := Nat.mod_lt _ hk0
        refine ⟨pair_coord_lt_sq hi hj, pair_coord_lt_sq hi' hj, Or.inr ?_⟩
        rw [coord_div hj, coord_div hj, coord_mod hj, coord_mod hj]
        exact ⟨rfl, Or.inl rfl⟩
    · rcases (hmemE v u).mp hdir with ⟨i, hi, j, hj, rfl, rfl⟩ | ⟨i, hi, j, hj, rfl, rfl⟩
      · have hj' : (j + 1) % k < k := Nat.mod_lt _ hk0
        refine ⟨pair_coord_lt_sq hi hj', pair_coord_lt_sq hi hj, Or.inl ?_⟩
        rw [coord_div hj, coord_div hj', coord_mod hj, coord_mod hj']
        exact ⟨rfl, Or.inr rfl⟩
      · have hi' : (i + 1) % k < k := Nat.mod_lt _ hk0
        refine ⟨pair_coord_lt_sq hi' hj, pair_coord_lt_sq hi hj, Or.inr ?_⟩
        rw [coord_div hj, coord_div hj, coord_mod hj, coord_mod hj]
        exact ⟨rfl, Or.inr rfl⟩
  · rintro ⟨hu, hv, hcond⟩
    have hru : u / k < k := Nat.div_lt_of_lt_mul hu
    have hcu : u % k < k := Nat.mod_lt u hk0
    have hrv : v / k < k := Nat.div_lt_of_lt_mul hv
    have hcv : v % k < k := Nat.mod_lt v hk0
    have hu_eq : u = u / k * k + u % k := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hv_eq : v = v / k * k + v % k := by rw [Nat.mul_comm, Nat.div_add_mod]
    rcases hcond with ⟨hreq, hc1 | hc2⟩ | ⟨hceq, hr1 | hr2⟩
    · have hne : u ≠ v := by
        intro heq; subst heq
        have : (u % k + 1) % k ≠ u % k := by rw [succ_mod_eq_ite hcu]; split_ifs <;> omega
        exact this hc1
      refine ⟨hne, Or.inl ((hmemE u v).mpr (Or.inl ⟨u / k, hru, u % k, hcu, hu_eq, ?_⟩))⟩
      rw [hreq, hc1]; exact hv_eq
    · have hne : u ≠ v := by
        intro heq; subst heq
        have : (u % k + 1) % k ≠ u % k := by rw [succ_mod_eq_ite hcu]; split_ifs <;> omega
        exact this hc2
      refine ⟨hne, Or.inr ((hmemE v u).mpr (Or.inl ⟨v / k, hrv, v % k, hcv, hv_eq, ?_⟩))⟩
      rw [← hreq, hc2]; exact hu_eq
    · have hne : u ≠ v := by
        intro heq; subst heq
        have : (u / k + 1) % k ≠ u / k := by rw [succ_mod_eq_ite hru]; split_ifs <;> omega
        exact this hr1
      refine ⟨hne, Or.inl ((hmemE u v).mpr (Or.inr ⟨u / k, hru, u % k, hcu, hu_eq, ?_⟩))⟩
      rw [hr1, hceq]; exact hv_eq
    · have hne : u ≠ v := by
        intro heq; subst heq
        have : (u / k + 1) % k ≠ u / k := by rw [succ_mod_eq_ite hru]; split_ifs <;> omega
        exact this hr2
      refine ⟨hne, Or.inr ((hmemE v u).mpr (Or.inr ⟨v / k, hrv, v % k, hcv, hv_eq, ?_⟩))⟩
      rw [hr2, ← hceq]; exact hu_eq

/-- The four distinct neighbours of vertex `u < k^2` in `torusGrid k` (`k ≥ 3`). -/
@[expose]
def torusGridNbr (k u : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => u / k * k + (u % k + 1) % k
  | ⟨1, _⟩ => u / k * k + (u % k + k - 1) % k
  | ⟨2, _⟩ => (u / k + 1) % k * k + u % k
  | ⟨3, _⟩ => (u / k + k - 1) % k * k + u % k

theorem torusGridNbr_0 (k u : ℕ) :
    torusGridNbr k u 0 = u / k * k + (u % k + 1) % k := rfl

theorem torusGridNbr_1 (k u : ℕ) :
    torusGridNbr k u 1 = u / k * k + (u % k + k - 1) % k := rfl

theorem torusGridNbr_2 (k u : ℕ) :
    torusGridNbr k u 2 = (u / k + 1) % k * k + u % k := rfl

theorem torusGridNbr_3 (k u : ℕ) :
    torusGridNbr k u 3 = (u / k + k - 1) % k * k + u % k := rfl

theorem torusGrid_adj_iff_exists_nbr {k : ℕ} (hk : 3 ≤ k) {u v : ℕ} (hu : u < k * k) :
    (torusGrid k).toSimpleGraph.Adj u v ↔ ∃! i : Fin 4, torusGridNbr k u i = v := by
  have hk0 : 0 < k := by omega
  have hru : u / k < k := Nat.div_lt_of_lt_mul hu
  have hcu : u % k < k := Nat.mod_lt u hk0
  have hsp_ne : ∀ a < k, (a + 1) % k ≠ (a + k - 1) % k := fun a ha => by
    rw [succ_mod_eq_ite ha]
    by_cases ha0 : a = 0
    · subst ha0
      rw [Nat.zero_add k, Nat.mod_eq_of_lt (by omega : k - 1 < k)]; split_ifs <;> omega
    · have h1 : (a + k - 1) % k = a - 1 := by
        have : a + k - 1 = (a - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]; split_ifs <;> omega
  have hne_s : ∀ a < k, (a + 1) % k ≠ a := fun a ha => by
    rw [succ_mod_eq_ite ha]; split_ifs <;> omega
  have hne_p : ∀ a < k, (a + k - 1) % k ≠ a := fun a ha => by
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]; omega
    · have : (a + k - 1) % k = a - 1 := by
        have h1 : a + k - 1 = (a - 1) + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this]; omega
  have hinj : Function.Injective (torusGridNbr k u) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      dsimp only [torusGridNbr] at hij
      first
      | exact hsp_ne _ hcu (pair_coord_inj (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) hij).2
      | exact hsp_ne _ hcu (pair_coord_inj (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) hij).2.symm
      | exact hsp_ne _ hru (pair_coord_inj hcu hcu hij).1
      | exact hsp_ne _ hru (pair_coord_inj hcu hcu hij).1.symm
      | exact hne_s _ hru (pair_coord_inj (Nat.mod_lt _ hk0) hcu hij).1.symm
      | exact hne_s _ hru (pair_coord_inj hcu (Nat.mod_lt _ hk0) hij).1
      | exact hne_p _ hru (pair_coord_inj (Nat.mod_lt _ hk0) hcu hij).1.symm
      | exact hne_p _ hru (pair_coord_inj hcu (Nat.mod_lt _ hk0) hij).1
  constructor
  · intro hadj
    rw [torusGrid_adj_iff hk] at hadj
    rcases hadj with ⟨_, hv, hcond⟩
    have hrv : v / k < k := Nat.div_lt_of_lt_mul hv
    have hcv : v % k < k := Nat.mod_lt v hk0
    have hv_eq : v = v / k * k + v % k := by rw [Nat.mul_comm, Nat.div_add_mod]
    suffices ∃ i : Fin 4, torusGridNbr k u i = v by
      rcases this with ⟨i, hi⟩
      exact ⟨i, hi, fun j hj => hinj (hj.trans hi.symm)⟩
    rcases hcond with ⟨hreq, hc1 | hc2⟩ | ⟨hceq, hr1 | hr2⟩
    · exact ⟨0, by dsimp [torusGridNbr]; rw [hreq, hc1, ← hv_eq]⟩
    · exact ⟨1, by dsimp [torusGridNbr]; rw [hreq, ← inv_succ_mod hcv hc2, ← hv_eq]⟩
    · exact ⟨2, by dsimp [torusGridNbr]; rw [hr1, hceq, ← hv_eq]⟩
    · exact ⟨3, by dsimp [torusGridNbr]; rw [← inv_succ_mod hrv hr2, hceq, ← hv_eq]⟩
  · rintro ⟨i, rfl, _⟩
    rw [torusGrid_adj_iff hk]
    fin_cases i <;> dsimp only [torusGridNbr]
    · have hc' : (u % k + 1) % k < k := Nat.mod_lt _ hk0
      refine ⟨hu, pair_coord_lt_sq hru hc', Or.inl ?_⟩
      rw [coord_div hc', coord_mod hc']; exact ⟨rfl, Or.inl rfl⟩
    · have hc' : (u % k + k - 1) % k < k := Nat.mod_lt _ hk0
      refine ⟨hu, pair_coord_lt_sq hru hc', Or.inl ?_⟩
      rw [coord_div hc', coord_mod hc']; exact ⟨rfl, Or.inr (pred_succ_mod hcu)⟩
    · have hr' : (u / k + 1) % k < k := Nat.mod_lt _ hk0
      refine ⟨hu, pair_coord_lt_sq hr' hcu, Or.inr ?_⟩
      rw [coord_div hcu, coord_mod hcu]; exact ⟨rfl, Or.inl rfl⟩
    · have hr' : (u / k + k - 1) % k < k := Nat.mod_lt _ hk0
      refine ⟨hu, pair_coord_lt_sq hr' hcu, Or.inr ?_⟩
      rw [coord_div hcu, coord_mod hcu]; exact ⟨rfl, Or.inr (pred_succ_mod hru)⟩

theorem torusGridCert_valid {k : ℕ} (hk : 3 ≤ k) : (torusGridCert k).IsValid := by
  refine ⟨show 2 ≤ k by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (((List.range k).flatMap fun i =>
      (List.range k).map fun j => (i * k + j, (i, j))).map Prod.fst).Nodup
    rw [List.map_flatMap]
    simp only [List.map_map, Function.comp_def]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_range (n := k)).map fun j₁ j₂ heq => by omega, ?_⟩
    exact (List.nodup_range (n := k)).imp fun {i₁ i₂} hne => by
      intro x hx₁ hx₂
      rw [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨j₁, hj₁, rfl⟩
      rcases hx₂ with ⟨j₂, hj₂, heq⟩
      rw [List.mem_range] at hj₁ hj₂
      exact hne (pair_coord_inj hj₂ hj₁ heq).1.symm
  · intro e he
    simp only [torusGridCert, List.mem_flatMap, List.mem_map, List.mem_range] at he
    rcases he with ⟨i, hi, j, hj, rfl⟩
    refine ⟨?_, hi, hj⟩
    simp only [torusGridCert, torusGrid, List.mem_range]
    exact pair_coord_lt_sq hi hj
  · intro i j hi hj
    change i < k at hi; change j < k at hj
    refine ⟨i * k + j, ?_⟩
    simp only [torusGridCert, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨i, hi, j, hj, rfl⟩
  · intro i j q₁ q₂ h₁ h₂ _ _
    simp only [torusGridCert, List.mem_flatMap, List.mem_map, List.mem_range] at h₁ h₂
    rcases h₁ with ⟨i₁, _, j₁, _, heq₁⟩; rcases h₂ with ⟨i₂, _, j₂, _, heq₂⟩
    rcases Prod.mk.inj heq₁ with ⟨rfl, hij₁⟩; rcases Prod.mk.inj heq₂ with ⟨rfl, hij₂⟩
    rcases Prod.mk.inj hij₁ with ⟨rfl, rfl⟩; rcases Prod.mk.inj hij₂ with ⟨rfl, rfl⟩
    exact SimpleGraph.Reachable.refl _
  · intro i j hi hj
    change i < k at hi; change j + 1 < k at hj
    refine ⟨i * k + j, i * k + (j + 1), ?_, ?_, ?_⟩
    · simp only [torusGridCert, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, hi, j, by omega, rfl⟩
    · simp only [torusGridCert, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, hi, j + 1, hj, rfl⟩
    · change (torusGrid k).toSimpleGraph.Adj _ _
      rw [torusGrid_adj_iff hk]
      refine ⟨pair_coord_lt_sq hi (by omega), pair_coord_lt_sq hi hj, Or.inl ?_⟩
      rw [coord_div (by omega : j < k), coord_div hj, coord_mod (by omega : j < k), coord_mod hj]
      exact ⟨rfl, Or.inl (Nat.mod_eq_of_lt hj)⟩
  · intro i j hi hj
    change i + 1 < k at hi; change j < k at hj
    refine ⟨i * k + j, (i + 1) * k + j, ?_, ?_, ?_⟩
    · simp only [torusGridCert, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, by omega, j, hj, rfl⟩
    · simp only [torusGridCert, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i + 1, hi, j, hj, rfl⟩
    · change (torusGrid k).toSimpleGraph.Adj _ _
      rw [torusGrid_adj_iff hk]
      refine ⟨pair_coord_lt_sq (by omega) hj, pair_coord_lt_sq hi hj, Or.inr ?_⟩
      rw [coord_div hj, coord_div hj, coord_mod hj, coord_mod hj]
      exact ⟨rfl, Or.inl (Nat.mod_eq_of_lt hi)⟩

theorem computableInPolyTime_torusGrid :
    ComputableInPolyTime torusGrid encUnary encGraph := by
  unfold torusGrid
  have hk := ComputableInPolyTime.id' (encIn := encUnary)
  have hkk := ComputableInPolyTime.unary_mul' hk hk
  have hverts := computableInPolyTime_range_nat.comp hkk
  have hkB := gridCoord_proj_k
  have hiB := gridCoord_proj_i
  have hjB := gridCoord_proj_j
  have hH : ComputableInPolyTime
      (fun k : ℕ => (List.range k).flatMap fun i =>
        (List.range k).map fun j => (i * k + j, i * k + if j + 1 < k then j + 1 else 0))
      encUnary (encList (encPair encNat encNat)) :=
    computableInPolyTime_flatMap_range_pair hk (ComputableInPolyTime.fst encUnary encUnary)
      (computableInPolyTime_gridCoord.prod
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hiB hkB)
            (computableInPolyTime_unary_mod_succ hjB hkB))))
  have hV : ComputableInPolyTime
      (fun k : ℕ => (List.range k).flatMap fun i =>
        (List.range k).map fun j => (i * k + j, (if i + 1 < k then i + 1 else 0) * k + j))
      encUnary (encList (encPair encNat encNat)) :=
    computableInPolyTime_flatMap_range_pair hk (ComputableInPolyTime.fst encUnary encUnary)
      (computableInPolyTime_gridCoord.prod
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (computableInPolyTime_unary_mod_succ hiB hkB) hkB)
            hjB)))
  exact encGraph_mk_polyTime hverts (ComputableInPolyTime.listAppend' hH hV)

theorem computableInPolyTime_torusGridCert :
    ComputableInPolyTime torusGridCert encUnary encGridMinorCert := by
  unfold torusGridCert
  let encA := encPair encUnary encUnary
  have hiB := (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst encA encUnary)
  have hjB := ComputableInPolyTime.snd encA encUnary
  have hcell : ComputableInPolyTime
      (fun k : ℕ => (List.range k).flatMap fun i =>
        (List.range k).map fun j => (i * k + j, (i, j)))
      encUnary (encList (encPair encNat (encPair encNat encNat))) :=
    computableInPolyTime_flatMap_range_pair (ComputableInPolyTime.id' (encIn := encUnary))
      (ComputableInPolyTime.fst encUnary encUnary)
      (computableInPolyTime_gridCoord.prod
        ((ComputableInPolyTime.unary_to_binary.comp hiB).prod
          (ComputableInPolyTime.unary_to_binary.comp hjB)))
  exact encGridMinorCert_mk_polyTime computableInPolyTime_torusGrid
    ComputableInPolyTime.unary_to_binary hcell

end TorusGrid

end Papers.arxiv_2301_01696
