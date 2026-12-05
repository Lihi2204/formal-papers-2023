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

public import PaperLib.Combinatorics.ChordDiagram.ConnectedSum
public import PaperLib.Combinatorics.RibbonGraph.ComputableGenus
public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Chmutov's Caravan Theorem and Surface Classification via Edge Sliding

This module formalizes Section 3.2 (`commat.tex:261-267`, citing Chmutov 2020) of Sergei
Chmutov's *Partial-dual genus polynomial as a weight system* (`arXiv:2307.15211`):

1. **Caravan matchings and chord diagrams**: `oneHumpMatching` (`(0, 1)` on `Fin 2`),
   `twoHumpMatching` (`(0, 2)(1, 3)` on `Fin 4`), `caravanMatching k g`, and `caravanDiagram k g`,
   connected-sum decompositions, the partial-dual genus polynomial
   `2 ^ k * (2 + 2 * Polynomial.X) ^ g`, and topological invariants (`vertexCount = 1`,
   `edgeCount = k + 2 * g`, `faceCount = k + 1`, `genus = g`, `eulerChar = 2 - 2 * g`).
2. **Edge-sliding equivalence and constructive reduction**: `SlideEquiv`, `SlideIsoEquiv`, a
   `List.formPerm` bridge lemma via `slideInsert`, and a constructive `done ++ todo` sliding
   algorithm reducing any connected one-vertex ribbon graph (and hence any chord diagram
   `p : PerfectMatching (Fin (2 * m))` with `0 < m`) to a caravan diagram
   (`chordDiagram_slideIsoEquiv_caravan`).
-/

public section

namespace Papers.arxiv_2307_15211

open PaperLib PaperLib.RibbonGraph TauCeti Equiv Equiv.Perm Finset Polynomial

universe u

/-! ### 1. Caravan matchings, chord diagrams, and invariants -/

/-- The single-chord "one-hump camel" perfect matching `(0, 1)` on `Fin (2 * 1)`. -/
def oneHumpMatching : PerfectMatching (Fin (2 * 1)) :=
  ⟨Equiv.swap 0 1, by rw [isPerfectMatching_iff]; decide⟩

/-- The crossing two-chord "two-hump camel" perfect matching `(0, 2)(1, 3)` on `Fin (2 * 2)`. -/
def twoHumpMatching : PerfectMatching (Fin (2 * 2)) :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by rw [isPerfectMatching_iff]; decide⟩

/-- Evaluation of `oneHumpMatching` on `i : Fin (2 * 1)`. -/
@[simp]
theorem oneHumpMatching_val_apply (i : Fin (2 * 1)) :
    (oneHumpMatching.val i).1 = if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1 := by
  fin_cases i <;> decide

/-- Evaluation of `twoHumpMatching` on `i : Fin (2 * 2)`. -/
@[simp]
theorem twoHumpMatching_val_apply (i : Fin (2 * 2)) :
    (twoHumpMatching.val i).1 = if i.1 % 4 < 2 then i.1 + 2 else i.1 - 2 := by
  fin_cases i <;> decide

/-- `twoHumpMatching.toRibbonGraph` coincides with `torusBouquet`. -/
theorem twoHumpMatching_toRibbonGraph_eq : twoHumpMatching.toRibbonGraph = torusBouquet := by
  rfl

/-- The partial-dual genus polynomial of `oneHumpMatching` is `2`. -/
@[simp]
theorem partialDualGenusPoly_oneHump :
    oneHumpMatching.toRibbonGraph.partialDualGenusPoly = 2 := by
  have hlist :
      oneHumpMatching.toRibbonGraph.computableGenusList (Equiv.refl (Fin 2)) = [0, 0] := by
    decide
  rw [oneHumpMatching.toRibbonGraph.partialDualGenusPoly_eq_sum_computableGenusList
    (Equiv.refl (Fin 2)), hlist]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero]
  norm_num

/-- The partial-dual genus polynomial of `twoHumpMatching` is `2 + 2 * X`. -/
@[simp]
theorem partialDualGenusPoly_twoHump :
    twoHumpMatching.toRibbonGraph.partialDualGenusPoly = 2 + 2 * Polynomial.X := by
  have hlist :
      twoHumpMatching.toRibbonGraph.computableGenusList (Equiv.refl (Fin 4)) = [1, 0, 0, 1] := by
    decide
  rw [twoHumpMatching.toRibbonGraph.partialDualGenusPoly_eq_sum_computableGenusList
    (Equiv.refl (Fin 4)), hlist]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, pow_one]
  ring

/-- `oneHumpMatching.toRibbonGraph` has `2` faces. -/
@[simp]
theorem faceCount_oneHump : oneHumpMatching.toRibbonGraph.faceCount = 2 := by
  rw [oneHumpMatching.toRibbonGraph.faceCount_eq_orbitCount_mul]
  let α : Perm (Fin 2) := Equiv.swap 0 1
  change orbitCount (α * finRotate 2) = 2
  have hprod : α * finRotate 2 = 1 := by decide
  rw [hprod, orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `twoHumpMatching.toRibbonGraph` has `1` face. -/
@[simp]
theorem faceCount_twoHump : twoHumpMatching.toRibbonGraph.faceCount = 1 :=
  faceCount_torusBouquet

private def caravanFunVal (k n : ℕ) : ℕ :=
  if n < 2 * k then (if n % 2 = 0 then n + 1 else n - 1)
  else (if (n - 2 * k) % 4 < 2 then n + 2 else n - 2)

private def caravanFun (k g : ℕ) (i : Fin (2 * (k + 2 * g))) : Fin (2 * (k + 2 * g)) :=
  ⟨caravanFunVal k i.1, by have := i.2; dsimp only [caravanFunVal]; split_ifs <;> omega⟩

private theorem caravanFun_involutive (k g : ℕ) : Function.Involutive (caravanFun k g) :=
  fun i ↦ Fin.ext <| by dsimp only [caravanFun, caravanFunVal]; split_ifs <;> omega

private theorem caravanFun_ne (k g : ℕ) (i : Fin (2 * (k + 2 * g))) : caravanFun k g i ≠ i :=
  fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp only [caravanFun, caravanFunVal] at hv; split_ifs at hv <;> omega

/-- The **caravan matching** of `k` one-humped camels and `g` two-humped camels on
`Fin (2 * (k + 2 * g))`. -/
def caravanMatching (k g : ℕ) : PerfectMatching (Fin (2 * (k + 2 * g))) :=
  PerfectMatching.ofInvolutive (caravanFun_involutive k g) (caravanFun_ne k g)

/-- Evaluation of `caravanMatching k g` on the one-hump prefix `i.1 < 2 * k`. -/
@[simp]
theorem caravanMatching_val_lt (k g : ℕ) (i : Fin (2 * (k + 2 * g))) (hi : i.1 < 2 * k) :
    ((caravanMatching k g).val i).1 = if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1 := by
  rw [caravanMatching, PerfectMatching.ofInvolutive_apply]
  change caravanFunVal k i.1 = _; simp [caravanFunVal, hi]

/-- Evaluation of `caravanMatching k g` on the two-hump suffix `2 * k ≤ i.1`. -/
@[simp]
theorem caravanMatching_val_ge (k g : ℕ) (i : Fin (2 * (k + 2 * g))) (hi : 2 * k ≤ i.1) :
    ((caravanMatching k g).val i).1 =
      if (i.1 - 2 * k) % 4 < 2 then i.1 + 2 else i.1 - 2 := by
  rw [caravanMatching, PerfectMatching.ofInvolutive_apply]
  change caravanFunVal k i.1 = _; simp [caravanFunVal, show ¬ i.1 < 2 * k by omega]

/-- The unoriented **caravan chord diagram** with `k` one-humped camels and `g` two-humped
camels. -/
def caravanDiagram (k g : ℕ) : Combinatorics.ChordDiagram (k + 2 * g) :=
  Combinatorics.ChordDiagram.mk (caravanMatching k g)

/-- Defining equation for `caravanDiagram`. -/
theorem caravanDiagram_def (k g : ℕ) :
    caravanDiagram k g = Combinatorics.ChordDiagram.mk (caravanMatching k g) := (rfl)

/-- On `(k, g) = (0, 0)`, `caravanMatching 0 0` is the trivial matching on `Fin 0`. -/
theorem caravanMatching_zero_zero : (caravanMatching 0 0).val = 1 := by
  ext i; exact Fin.elim0 i

private def finIsoOfValEq {m n : ℕ} (hm : m = n)
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    (hval : ∀ i : Fin (2 * m), (p.val i).1 = (q.val ⟨i.1, by omega⟩).1) :
    p.toRibbonGraph.Iso q.toRibbonGraph where
  dart := finCongr (by omega)
  map_rot d := by
    let d' : Fin (2 * m) := d
    apply Fin.ext
    change ((finRotate (2 * m) d' : Fin (2 * m)).1) = (finRotate (2 * n) ⟨d'.1, by omega⟩).1
    rw [finRotate_apply, finRotate_apply, Fin.val_add, Fin.val_add]; simp [hm]
  map_edgeRev d := Fin.ext (hval d)

/-- `caravanMatching 1 0` is ribbon-graph isomorphic to `oneHumpMatching`. -/
def caravanMatching_one_zero_iso :
    (caravanMatching 1 0).toRibbonGraph.Iso oneHumpMatching.toRibbonGraph :=
  finIsoOfValEq (by omega) (caravanMatching 1 0) oneHumpMatching fun i ↦ by
    rw [caravanMatching_val_lt 1 0 i (by omega), oneHumpMatching_val_apply]

/-- `caravanMatching 0 1` is ribbon-graph isomorphic to `twoHumpMatching`. -/
def caravanMatching_zero_one_iso :
    (caravanMatching 0 1).toRibbonGraph.Iso twoHumpMatching.toRibbonGraph :=
  finIsoOfValEq (by omega) (caravanMatching 0 1) twoHumpMatching fun i ↦ by
    rw [caravanMatching_val_ge 0 1 i (by omega), twoHumpMatching_val_apply]; simp

/-- Prepending a one-humped camel matches `oneHumpMatching.connectedSum (caravanMatching k g)`. -/
def caravanMatching_succ_left_iso (k g : ℕ) :
    (caravanMatching (k + 1) g).toRibbonGraph.Iso
      (oneHumpMatching.connectedSum (caravanMatching k g)).toRibbonGraph :=
  finIsoOfValEq (by omega) (caravanMatching (k + 1) g)
    (oneHumpMatching.connectedSum (caravanMatching k g)) fun i ↦ by
    by_cases hi2 : i.1 < 2
    · rw [caravanMatching_val_lt (k + 1) g i (by omega),
        PerfectMatching.connectedSum_val_lt (m := 1) (n := k + 2 * g)
          oneHumpMatching (caravanMatching k g) ⟨i.1, by omega⟩ (by dsimp only; omega),
        oneHumpMatching_val_apply]
    · rw [PerfectMatching.connectedSum_val_ge (m := 1) (n := k + 2 * g)
          oneHumpMatching (caravanMatching k g) ⟨i.1, by omega⟩ (by dsimp only; omega)]
      by_cases hik : i.1 < 2 * (k + 1)
      · rw [caravanMatching_val_lt (k + 1) g i hik,
          caravanMatching_val_lt k g ⟨i.1 - 2, by omega⟩ (by dsimp only; omega)]
        dsimp only; rw [show (i.1 - 2) % 2 = i.1 % 2 by omega]; split_ifs <;> omega
      · rw [caravanMatching_val_ge (k + 1) g i (by omega),
          caravanMatching_val_ge k g ⟨i.1 - 2, by omega⟩ (by dsimp only; omega)]
        dsimp only; rw [show i.1 - 2 - 2 * k = i.1 - 2 * (k + 1) by omega]; split_ifs <;> omega

/-- Appending a two-humped camel matches `(caravanMatching k g).connectedSum twoHumpMatching`. -/
def caravanMatching_succ_right_iso (k g : ℕ) :
    (caravanMatching k (g + 1)).toRibbonGraph.Iso
      ((caravanMatching k g).connectedSum twoHumpMatching).toRibbonGraph :=
  finIsoOfValEq (by omega) (caravanMatching k (g + 1))
    ((caravanMatching k g).connectedSum twoHumpMatching) fun i ↦ by
    by_cases hi : i.1 < 2 * (k + 2 * g)
    · rw [PerfectMatching.connectedSum_val_lt (m := k + 2 * g) (n := 2)
          (caravanMatching k g) twoHumpMatching ⟨i.1, by omega⟩ (by dsimp only; omega)]
      by_cases hik : i.1 < 2 * k
      · rw [caravanMatching_val_lt k (g + 1) i hik,
          caravanMatching_val_lt k g ⟨i.1, hi⟩ (by dsimp only; omega)]
      · rw [caravanMatching_val_ge k (g + 1) i (by omega),
          caravanMatching_val_ge k g ⟨i.1, hi⟩ (by dsimp only; omega)]
    · rw [caravanMatching_val_ge k (g + 1) i (by omega),
        PerfectMatching.connectedSum_val_ge (m := k + 2 * g) (n := 2)
          (caravanMatching k g) twoHumpMatching ⟨i.1, by omega⟩ (by dsimp only; omega),
        twoHumpMatching_val_apply]
      dsimp only
      have hmod : (i.1 - 2 * k) % 4 = (i.1 - 2 * (k + 2 * g)) % 4 := by
        rw [show i.1 - 2 * k = (i.1 - 2 * (k + 2 * g)) + 4 * g by omega,
          Nat.add_mul_mod_self_left]
      rw [hmod]; split_ifs <;> omega

/-- The partial-dual genus polynomial of `caravanDiagram k g` equals
`2 ^ k * (2 + 2 * X) ^ g`. -/
theorem caravanDiagram_partialDualGenusPoly (k g : ℕ) :
    (caravanDiagram k g).partialDualGenusPoly =
      (2 : Polynomial ℤ) ^ k * (2 + 2 * Polynomial.X) ^ g := by
  rw [caravanDiagram_def, Combinatorics.ChordDiagram.partialDualGenusPoly_mk]
  induction k generalizing g with
  | zero =>
    induction g with
    | zero =>
      have : IsEmpty (caravanMatching 0 0).toRibbonGraph.D := ⟨fun d ↦ Fin.elim0 d⟩
      rw [RibbonGraph.partialDualGenusPoly_of_isEmpty]; simp
    | succ g ih =>
      rw [(caravanMatching_succ_right_iso 0 g).partialDualGenusPoly_eq,
        PerfectMatching.partialDualGenusPoly_connectedSum, ih, partialDualGenusPoly_twoHump]
      simp [pow_succ]
  | succ k ih =>
    rw [(caravanMatching_succ_left_iso k g).partialDualGenusPoly_eq,
      PerfectMatching.partialDualGenusPoly_connectedSum, partialDualGenusPoly_oneHump, ih g]
    ring

/-- The face count of `(caravanMatching k g).toRibbonGraph` for `0 < k + 2 * g` is `k + 1`. -/
theorem faceCount_caravan (k g : ℕ) (hkg : 0 < k + 2 * g) :
    (caravanMatching k g).toRibbonGraph.faceCount = k + 1 := by
  induction k generalizing g with
  | zero =>
    induction g with
    | zero => omega
    | succ g ih =>
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · exact caravanMatching_zero_one_iso.faceCount_eq.trans faceCount_twoHump
      · have hF := ((caravanMatching_succ_right_iso 0 g).trans
          (PerfectMatching.toRibbonGraphConnectedSumIso (m := 0 + 2 * g) (n := 2)
            (by omega) (by omega) (caravanMatching 0 g) twoHumpMatching)).faceCount_eq
        have hJ := RibbonGraph.faceCount_ribbonJoin (caravanMatching 0 g).toRibbonGraph
          twoHumpMatching.toRibbonGraph ⟨0, by omega⟩ ⟨0, by omega⟩
        rw [ih (by omega), faceCount_twoHump] at hJ; omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos (k + 2 * g) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : k = 0 ∧ g = 0 := ⟨by omega, by omega⟩
      exact caravanMatching_one_zero_iso.faceCount_eq.trans faceCount_oneHump
    · have hF := ((caravanMatching_succ_left_iso k g).trans
        (PerfectMatching.toRibbonGraphConnectedSumIso (m := 1) (n := k + 2 * g)
          (by omega) hpos oneHumpMatching (caravanMatching k g))).faceCount_eq
      have hJ := RibbonGraph.faceCount_ribbonJoin oneHumpMatching.toRibbonGraph
        (caravanMatching k g).toRibbonGraph ⟨0, by omega⟩ ⟨0, by omega⟩
      rw [faceCount_oneHump, ih g hpos] at hJ; omega

/-- Exact topological invariants of the caravan ribbon graph `(caravanMatching k g).toRibbonGraph`
for `0 < k + 2 * g`: connected, `1` vertex, `k + 2 * g` edges, `k + 1` faces, genus `g`, closed
Euler characteristic `2 - 2 * g`, and punctured surface Euler characteristic
`2 - 2 * g - (k + 1)`. -/
theorem caravan_invariants (k g : ℕ) (hkg : 0 < k + 2 * g) :
    let M := (caravanMatching k g).toRibbonGraph
    M.IsConnected ∧ M.vertexCount = 1 ∧ M.edgeCount = k + 2 * g ∧ M.faceCount = k + 1 ∧
      M.genus = g ∧ M.surfaceGenus = g ∧ M.eulerChar = 2 - 2 * (g : ℤ) ∧
      (M.vertexCount : ℤ) - M.edgeCount = 2 - 2 * (g : ℤ) - (k + 1) := by
  intro M
  have hconn := (caravanMatching k g).toRibbonGraph_isConnected hkg
  have hV := (caravanMatching k g).toRibbonGraph_vertexCount hkg
  have hE := (caravanMatching k g).toRibbonGraph_edgeCount
  have hF := faceCount_caravan k g hkg
  have hχ : M.eulerChar = 2 - 2 * (g : ℤ) := by rw [M.eulerChar_def, hV, hE, hF]; push_cast; ring
  have hg : M.genus = g := by
    rw [M.genus_def, hχ, show (2 - (2 - 2 * (g : ℤ))) / 2 = (g : ℤ) by omega, Int.toNat_natCast]
  have hsg : M.surfaceGenus = g := by rw [M.surfaceGenus_eq_genus_of_isConnected hconn, hg]
  have hpunc : (M.vertexCount : ℤ) - M.edgeCount = 2 - 2 * (g : ℤ) - (k + 1) := by
    rw [hV, hE]; push_cast; ring
  exact ⟨hconn, hV, hE, hF, hg, hsg, hχ, hpunc⟩

/-! ### 2. Edge-sliding equivalence and list-cycle bridge -/

/-- Reflexive-transitive closure of single-dart edge slides on `RibbonGraph.{0}`. -/
def SlideEquiv : RibbonGraph.{0} → RibbonGraph.{0} → Prop :=
  Relation.ReflTransGen (fun M N ↦ ∃ x : M.D, N = M.slideEdge x)

/-- Edge-sliding equivalence up to ribbon-graph isomorphism. -/
def SlideIsoEquiv (M N : RibbonGraph.{0}) : Prop :=
  ∃ M', SlideEquiv M M' ∧ Nonempty (M'.Iso N)

/-- Reflexivity of `SlideEquiv`. -/
@[refl]
theorem SlideEquiv.refl (M : RibbonGraph.{0}) : SlideEquiv M M := Relation.ReflTransGen.refl

/-- Transitivity of `SlideEquiv`. -/
theorem SlideEquiv.trans {M N P : RibbonGraph.{0}}
    (h1 : SlideEquiv M N) (h2 : SlideEquiv N P) : SlideEquiv M P :=
  Relation.ReflTransGen.trans h1 h2

/-- A single `slideEdge` step gives `SlideEquiv`. -/
theorem SlideEquiv.single {M : RibbonGraph.{0}} (x : M.D) : SlideEquiv M (M.slideEdge x) :=
  Relation.ReflTransGen.single ⟨x, rfl⟩

private theorem SlideEquiv.eq_invariant {α : Type*} (f : RibbonGraph.{0} → α)
    (hstep : ∀ (M : RibbonGraph.{0}) (x : M.D), f (M.slideEdge x) = f M)
    {M N : RibbonGraph.{0}} (h : SlideEquiv M N) : f M = f N := by
  induction h with
  | refl => rfl
  | tail _ hstep' ih => obtain ⟨x, rfl⟩ := hstep'; exact ih.trans (hstep _ x).symm

/-- `SlideEquiv` preserves connectedness. -/
theorem SlideEquiv.isConnected_iff {M N : RibbonGraph.{0}} (h : SlideEquiv M N) :
    M.IsConnected ↔ N.IsConnected :=
  iff_of_eq (h.eq_invariant RibbonGraph.IsConnected
    fun M x ↦ propext (RibbonGraph.isConnected_slideEdge_iff M x))

/-- `SlideEquiv` preserves edge count. -/
theorem SlideEquiv.edgeCount_eq {M N : RibbonGraph.{0}} (h : SlideEquiv M N) :
    M.edgeCount = N.edgeCount :=
  h.eq_invariant RibbonGraph.edgeCount fun _ _ ↦ Fintype.card_congr (Equiv.refl _)

/-- `SlideEquiv` preserves component count. -/
theorem SlideEquiv.componentCount_eq {M N : RibbonGraph.{0}} (h : SlideEquiv M N) :
    M.componentCount = N.componentCount :=
  h.eq_invariant RibbonGraph.componentCount RibbonGraph.componentCount_slideEdge

/-- `SlideEquiv` preserves Euler characteristic. -/
theorem SlideEquiv.eulerChar_eq {M N : RibbonGraph.{0}} (h : SlideEquiv M N) :
    M.eulerChar = N.eulerChar :=
  h.eq_invariant RibbonGraph.eulerChar RibbonGraph.eulerChar_slideEdge

/-- `SlideEquiv` preserves combinatorial genus. -/
theorem SlideEquiv.genus_eq {M N : RibbonGraph.{0}} (h : SlideEquiv M N) :
    M.genus = N.genus := by
  rw [M.genus_def, N.genus_def, h.eulerChar_eq]

/-- `SlideEquiv` preserves total surface genus. -/
theorem SlideEquiv.surfaceGenus_eq {M N : RibbonGraph.{0}} (h : SlideEquiv M N) :
    M.surfaceGenus = N.surfaceGenus :=
  h.eq_invariant RibbonGraph.surfaceGenus RibbonGraph.surfaceGenus_slideEdge

/-- `SlideEquiv` preserves face count whenever endpoints have equal vertex counts. -/
theorem SlideEquiv.faceCount_eq_of_vertexCount_eq {M N : RibbonGraph.{0}}
    (h : SlideEquiv M N) (hV : M.vertexCount = N.vertexCount) :
    M.faceCount = N.faceCount := by
  have hE := h.edgeCount_eq; have hχ := h.eulerChar_eq
  rw [M.eulerChar_def, N.eulerChar_def] at hχ; omega

/-- Functoriality of `slideEdge` under ribbon-graph isomorphisms. -/
def isoSlideEdge {M N : RibbonGraph.{u}} (e : M.Iso N) (x : M.D) :
    (M.slideEdge x).Iso (N.slideEdge (e.dart x)) where
  dart := e.dart
  map_rot d := by
    let d' : M.D := d
    have hrot (z : M.D) : N.rot (e.dart z) = e.dart (M.rot z) := (e.map_rot z).symm
    have hev (z : M.D) : N.edgeRev (e.dart z) = e.dart (M.edgeRev z) := (e.map_edgeRev z).symm
    have hswap (a b c : M.D) :
        Equiv.swap (e.dart a) (e.dart b) (e.dart c) = e.dart (Equiv.swap a b c) := by
      by_cases hca : c = a
      · simp [hca]
      · by_cases hcb : c = b
        · simp [hcb]
        · simp [Equiv.swap_apply_of_ne_of_ne, hca, hcb, e.dart.injective.ne]
    change e.dart (Equiv.swap x (M.rot x) (M.rot (Equiv.swap x (M.edgeRev (M.rot x)) d'))) =
      Equiv.swap (e.dart x) (N.rot (e.dart x))
        (N.rot (Equiv.swap (e.dart x) (N.edgeRev (N.rot (e.dart x))) (e.dart d')))
    rw [hrot x, hev (M.rot x), hswap, hrot, hswap]
  map_edgeRev d := e.map_edgeRev d

/-- Reflexivity of `SlideIsoEquiv`. -/
@[refl]
theorem SlideIsoEquiv.refl (M : RibbonGraph.{0}) : SlideIsoEquiv M M :=
  ⟨M, SlideEquiv.refl M, ⟨RibbonGraph.Iso.refl M⟩⟩

/-- Transitivity of `SlideIsoEquiv`. -/
theorem SlideIsoEquiv.trans {M N P : RibbonGraph.{0}}
    (h1 : SlideIsoEquiv M N) (h2 : SlideIsoEquiv N P) : SlideIsoEquiv M P := by
  obtain ⟨M', hMM', ⟨e1⟩⟩ := h1; obtain ⟨N', hNN', ⟨e2⟩⟩ := h2
  have push : ∀ {A B : RibbonGraph.{0}}, SlideEquiv A B →
      ∀ {A₀ : RibbonGraph.{0}}, A₀.Iso A → ∃ B₀, SlideEquiv A₀ B₀ ∧ Nonempty (B₀.Iso B) := by
    intro A B hAB
    induction hAB with
    | refl => intro A₀ e; exact ⟨A₀, SlideEquiv.refl A₀, ⟨e⟩⟩
    | tail _ hstep ih =>
      intro A₀ e; obtain ⟨B₀, hA₀B₀, ⟨eB⟩⟩ := ih e; obtain ⟨x, rfl⟩ := hstep
      refine ⟨B₀.slideEdge (eB.dart.symm x), hA₀B₀.trans (SlideEquiv.single _), ⟨?_⟩⟩
      simpa [eB.dart.apply_symm_apply] using isoSlideEdge eB (eB.dart.symm x)
  obtain ⟨P₀, hM'P₀, ⟨e3⟩⟩ := push hNN' e1
  exact ⟨P₀, hMM'.trans hM'P₀, ⟨e3.trans e2⟩⟩

/-- `SlideIsoEquiv` preserves connectedness. -/
theorem SlideIsoEquiv.isConnected_iff {M N : RibbonGraph.{0}} (h : SlideIsoEquiv M N) :
    M.IsConnected ↔ N.IsConnected :=
  let ⟨_, hMM', ⟨e⟩⟩ := h; hMM'.isConnected_iff.trans e.isConnected_iff

/-- `SlideIsoEquiv` preserves Euler characteristic. -/
theorem SlideIsoEquiv.eulerChar_eq {M N : RibbonGraph.{0}} (h : SlideIsoEquiv M N) :
    M.eulerChar = N.eulerChar :=
  let ⟨_, hMM', ⟨e⟩⟩ := h; hMM'.eulerChar_eq.trans e.eulerChar_eq

/-- `SlideIsoEquiv` preserves combinatorial genus. -/
theorem SlideIsoEquiv.genus_eq {M N : RibbonGraph.{0}} (h : SlideIsoEquiv M N) :
    M.genus = N.genus :=
  let ⟨_, hMM', ⟨e⟩⟩ := h; hMM'.genus_eq.trans e.genus_eq

/-- `SlideIsoEquiv` preserves total surface genus. -/
theorem SlideIsoEquiv.surfaceGenus_eq {M N : RibbonGraph.{0}} (h : SlideIsoEquiv M N) :
    M.surfaceGenus = N.surfaceGenus :=
  let ⟨_, hMM', ⟨e⟩⟩ := h; hMM'.surfaceGenus_eq.trans e.surfaceGenus_eq

/-- `SlideIsoEquiv` preserves face count whenever endpoints have equal vertex counts. -/
theorem SlideIsoEquiv.faceCount_eq_of_vertexCount_eq {M N : RibbonGraph.{0}}
    (h : SlideIsoEquiv M N) (hV : M.vertexCount = N.vertexCount) :
    M.faceCount = N.faceCount :=
  let ⟨_, hMM', ⟨e⟩⟩ := h
  (hMM'.faceCount_eq_of_vertexCount_eq (hV.trans e.vertexCount_eq.symm)).trans e.faceCount_eq

/-- Insert `x` immediately after `z` in a list. -/
def insertAfter {D : Type*} [DecidableEq D] (z x : D) : List D → List D
  | [] => []
  | a :: t => if a = z then a :: x :: t else a :: insertAfter z x t

/-- Erase `x` from `L` and insert `x` immediately after `z`. -/
def slideInsert {D : Type*} [DecidableEq D] (L : List D) (x z : D) : List D :=
  insertAfter z x (L.erase x)

private theorem perm_slide_swap_eq {D : Type*} [DecidableEq D] (τ : Perm D)
    {x y z v : D} (hxz : x ≠ z) (hx : τ x = x) (hv : τ v = y) :
    Equiv.swap x y * (τ * Equiv.swap v x) * Equiv.swap x z = τ * Equiv.swap z x := by
  ext w; simp only [Perm.mul_apply]
  by_cases hwx : w = x
  · rw [hwx, Equiv.swap_apply_left, Equiv.swap_apply_right]
    by_cases hvz : v = z
    · rw [← hvz, Equiv.swap_apply_left, hx, Equiv.swap_apply_left, hv]
    · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hvz) hxz.symm,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxz (τ.injective (h.trans hx.symm)).symm)
          (fun h ↦ hvz (τ.injective (h.trans hv.symm)).symm)]
  · by_cases hwz : w = z
    · rw [hwz, Equiv.swap_apply_right, Equiv.swap_apply_right, hv, Equiv.swap_apply_right,
        Equiv.swap_apply_left, hx]
    · rw [Equiv.swap_apply_of_ne_of_ne hwx hwz, Equiv.swap_apply_of_ne_of_ne hwz hwx]
      by_cases hwv : w = v
      · rw [hwv, Equiv.swap_apply_left, hx, Equiv.swap_apply_left, hv]
      · rw [Equiv.swap_apply_of_ne_of_ne hwv hwx,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hwx (τ.injective (h.trans hx.symm)))
            (fun h ↦ hwv (τ.injective (h.trans hv.symm)))]

private theorem insertAfter_append_of_notMem {D : Type*} [DecidableEq D] (z x : D) :
    ∀ {A B : List D}, z ∉ A → insertAfter z x (A ++ B) = A ++ insertAfter z x B
  | [], _, _ => rfl
  | a :: t, B, h => by
    simp only [List.mem_cons, not_or] at h
    simp [insertAfter, Ne.symm h.1, insertAfter_append_of_notMem z x h.2]

private theorem erase_append_notMem_left {D : Type*} [DecidableEq D] {x : D} :
    ∀ {A : List D} (B : List D), x ∉ A → (A ++ B).erase x = A ++ B.erase x
  | [], _, _ => rfl
  | a :: t, B, hx => by
    simp only [List.mem_cons, not_or] at hx
    change (a :: (t ++ B)).erase x = _
    rw [List.erase_cons, beq_false_of_ne (Ne.symm hx.1)]
    simpa using congrArg (a :: ·) (erase_append_notMem_left B hx.2)

private theorem list_isRotated_append {α : Type*} (A B : List α) : (A ++ B) ~r (B ++ A) :=
  ⟨A.length, by simp⟩

private theorem insertAfter_isRotated_append_left {D : Type*} [DecidableEq D]
    {A B : List D} {z x : D} (hnod : (A ++ B).Nodup) (hzA : z ∈ A) :
    insertAfter z x (A ++ B) ~r insertAfter z x (B ++ A) := by
  obtain ⟨U₁, U₂, rfl⟩ := List.append_of_mem hzA
  rw [List.nodup_append] at hnod
  have hzU1 : z ∉ U₁ := fun h ↦ (List.nodup_append.mp hnod.1).2.2 z h z List.mem_cons_self rfl
  have hzB : z ∉ B := fun h ↦ hnod.2.2 z (by simp) z h rfl
  rw [show (U₁ ++ z :: U₂) ++ B = U₁ ++ z :: (U₂ ++ B) by simp,
    insertAfter_append_of_notMem z x hzU1,
    show B ++ (U₁ ++ z :: U₂) = (B ++ U₁) ++ z :: U₂ by simp,
    insertAfter_append_of_notMem z x (by simp [hzB, hzU1])]
  simp only [insertAfter, ↓reduceIte]
  have h1 := list_isRotated_append (U₁ ++ [z, x]) (U₂ ++ B)
  have h2 : (U₂ ++ B) ++ (U₁ ++ [z, x]) ~r B ++ (U₁ ++ [z, x]) ++ U₂ := by
    simpa [List.append_assoc] using list_isRotated_append U₂ (B ++ U₁ ++ [z, x])
  simpa [List.append_assoc] using h1.trans h2

private theorem insertAfter_isRotated_append {D : Type*} [DecidableEq D]
    {A B : List D} {z x : D} (hnod : (A ++ B).Nodup) (hz : z ∈ A ++ B) :
    insertAfter z x (A ++ B) ~r insertAfter z x (B ++ A) :=
  (List.mem_append.mp hz).elim (insertAfter_isRotated_append_left hnod) fun hzB ↦
    (insertAfter_isRotated_append_left (List.perm_append_comm.nodup_iff.mp hnod) hzB).symm

private theorem slideInsert_decomp {D : Type*} [DecidableEq D] {L : List D} (hl : L.Nodup)
    {x y z : D} (hx : x ∈ L) (hz : z ∈ L) (hy : y = L.formPerm x) (_ : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ (C V : List D),
      let P := [y] ++ C ++ [z]
      (P ++ V).Nodup ∧ x ∉ P ++ V ∧ L ~r P ++ V ++ [x] ∧ slideInsert L x z ~r V ++ P ++ [x] := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hx
  have hx1 : x ∉ L₁ := fun h ↦
    (List.nodup_append.mp hl).2.2 x h x List.mem_cons_self rfl
  have hrotX : L₁ ++ x :: L₂ ~r x :: (L₂ ++ L₁) := by
    simpa [List.append_assoc] using list_isRotated_append L₁ (x :: L₂)
  have hnodX := hrotX.nodup_iff.mp hl
  have hzR : z ∈ L₂ ++ L₁ :=
    (List.mem_cons.mp (hrotX.perm.mem_iff.mp hz)).resolve_left hxz.symm
  have herase : (L₁ ++ x :: L₂).erase x = L₁ ++ L₂ := by
    rw [erase_append_notMem_left _ hx1]; simp
  have hS_rot : slideInsert (L₁ ++ x :: L₂) x z ~r insertAfter z x (L₂ ++ L₁) := by
    rw [slideInsert, herase]
    exact insertAfter_isRotated_append (herase ▸ hl.erase x)
      (List.perm_append_comm.mem_iff.mpr hzR)
  obtain ⟨U₁, U₂, hR⟩ := List.append_of_mem hzR
  have hfx := List.formPerm_eq_of_isRotated hl hrotX
  have hU1_ne : U₁ ≠ [] := by
    rintro rfl; rw [hR, List.nil_append] at hfx hnodX
    rw [hy, hfx, List.formPerm_apply_head _ _ _ hnodX] at hyz; exact hyz rfl
  obtain ⟨u, C, rfl⟩ := List.exists_cons_of_ne_nil hU1_ne
  rw [hR] at hfx hnodX
  obtain rfl : y = u := by rw [hy, hfx]; exact List.formPerm_apply_head x u (C ++ z :: U₂) hnodX
  refine ⟨C, U₂, ?_, ?_, ?_, ?_⟩
  · simpa [List.append_assoc] using hnodX.of_cons
  · simpa [List.append_assoc] using (List.nodup_cons.mp hnodX).1
  · rw [hR] at hrotX
    exact hrotX.trans (by
      simpa [List.append_assoc] using list_isRotated_append [x] (y :: C ++ z :: U₂))
  · have hnodU : (y :: C ++ z :: U₂).Nodup := hR ▸ hnodX.of_cons
    have hzC : z ∉ y :: C := fun h ↦
      (List.nodup_append.mp hnodU).2.2 z h z List.mem_cons_self rfl
    have hins : insertAfter z x (y :: C ++ z :: U₂) = (([y] ++ C ++ [z]) ++ [x]) ++ U₂ := by
      rw [insertAfter_append_of_notMem z x hzC]; simp [insertAfter, List.append_assoc]
    rw [hR, hins] at hS_rot
    exact hS_rot.trans (by
      simpa [List.append_assoc] using list_isRotated_append (([y] ++ C ++ [z]) ++ [x]) U₂)

private theorem formPerm_append_singleton {D : Type*} [DecidableEq D]
    {L : List D} (hne : L ≠ []) {x : D} :
    (L ++ [x]).formPerm = L.formPerm * Equiv.swap (L.getLast hne) x := by
  induction L using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton L₀ a _ => simpa [List.append_assoc] using List.formPerm_append_pair L₀ a x

/-- **List-cycle sliding bridge lemma**: if `M.rot = L.formPerm` with `L.Nodup` covering `M.D`,
and `x` slides along `y = L.formPerm x` to `z = M.edgeRev y` with `x ≠ y ∧ x ≠ z`, then
`(M.slideEdge x).rot = (slideInsert L x z).formPerm` and `slideInsert L x z` remains a `Nodup`
complete list of `M.D`. -/
theorem slideEdge_rot_eq_slideInsert (M : RibbonGraph.{0}) (L : List M.D)
    (hrot : M.rot = L.formPerm) (hnodup : L.Nodup) (hmem : ∀ d : M.D, d ∈ L)
    (x : M.D) (hxy : x ≠ L.formPerm x) (hxz : x ≠ M.edgeRev (L.formPerm x)) :
    let y := L.formPerm x
    let z := M.edgeRev y
    (M.slideEdge x).rot = (slideInsert L x z).formPerm ∧
      (slideInsert L x z).Nodup ∧
      (∀ d : M.D, d ∈ slideInsert L x z) ∧
      M.edgeOf x ≠ M.edgeOf (M.rot x) := by
  dsimp only
  set y := L.formPerm x; set z := M.edgeRev y
  obtain ⟨C, V, hnodPV, hxPV, hrotL, hrotS⟩ :=
    slideInsert_decomp hnodup (hmem x) (hmem z) rfl hxy hxz (M.edgeRev_ne y).symm
  set P := [y] ++ C ++ [z]
  have hPV_ne : P ++ V ≠ [] := by simp [P]
  have hVP_ne : V ++ P ≠ [] := by simp [P]
  have hnodVP : (V ++ P).Nodup := ((list_isRotated_append P V).nodup_iff).mp hnodPV
  have hnodS : (slideInsert L x z).Nodup := by
    rw [hrotS.nodup_iff, List.nodup_append]
    refine ⟨hnodVP, List.nodup_singleton x, fun a ha b hb hab ↦ ?_⟩
    rcases List.mem_singleton.mp hb with rfl; subst hab
    exact hxPV ((list_isRotated_append P V).perm.mem_iff.mpr ha)
  have hmemS : ∀ d : M.D, d ∈ slideInsert L x z := fun d ↦ by
    rw [hrotS.perm.mem_iff]; have hd := hrotL.perm.mem_iff.mp (hmem d)
    simp only [List.mem_append] at hd ⊢; tauto
  have hL_form :=
    (List.formPerm_eq_of_isRotated hnodup hrotL).trans (formPerm_append_singleton hPV_ne)
  have hS_form :=
    (List.formPerm_eq_of_isRotated hnodS hrotS).trans (formPerm_append_singleton hVP_ne)
  have hVP_form := List.formPerm_eq_of_isRotated hnodVP (list_isRotated_append V P)
  have hlastVP : (V ++ P).getLast hVP_ne = z := by
    rw [List.getLast_append_of_right_ne_nil V P (by simp [P])]; simp [P]
  have hPV_last : (P ++ V).formPerm ((P ++ V).getLast hPV_ne) = y := by
    have ht : P ++ V = y :: (C ++ [z] ++ V) := by simp [P]
    simp only [ht]; exact List.formPerm_apply_getLast y (C ++ [z] ++ V)
  have hy_eq : M.rot x = y := by rw [hrot]
  have hrot_eq : (M.slideEdge x).rot = (slideInsert L x z).formPerm := by
    rw [M.rot_slideEdge]
    change Equiv.swap x (M.rot x) * M.rot * Equiv.swap x (M.edgeRev (M.rot x)) = _
    rw [hy_eq, hrot, hL_form, hS_form, hVP_form, hlastVP]
    exact perm_slide_swap_eq (P ++ V).formPerm hxz (List.formPerm_apply_of_notMem hxPV) hPV_last
  have hedge_ne : M.edgeOf x ≠ M.edgeOf (M.rot x) := fun h ↦ by
    rw [M.edgeOf_eq_edgeOf_iff] at h
    exact h.elim (fun h1 ↦ hxy (h1.trans hy_eq))
      (fun h1 ↦ hxz (h1.trans (congrArg M.edgeRev hy_eq)))
  exact ⟨hrot_eq, hnodS, hmemS, hedge_ne⟩

/-! ### 3. Constructive sliding reduction of one-vertex ribbon graphs and chord diagrams -/

private def NondegSlideStep (M N : RibbonGraph.{0}) : Prop :=
  ∃ x : M.D, M.edgeOf x ≠ M.edgeOf (M.rot x) ∧ N = M.slideEdge x

private def NondegSlideEquiv : RibbonGraph.{0} → RibbonGraph.{0} → Prop :=
  Relation.ReflTransGen NondegSlideStep

private def NondegSlideIsoEquiv (M N : RibbonGraph.{0}) : Prop :=
  ∃ M', NondegSlideEquiv M M' ∧ Nonempty (M'.Iso N)

private theorem NondegSlideEquiv.toSlideEquiv {M N : RibbonGraph.{0}}
    (h : NondegSlideEquiv M N) : SlideEquiv M N := by
  induction h with
  | refl => exact SlideEquiv.refl _
  | tail _ hstep ih => obtain ⟨x, _, rfl⟩ := hstep; exact ih.trans (SlideEquiv.single x)

private theorem NondegSlideIsoEquiv.toSlideIsoEquiv {M N : RibbonGraph.{0}}
    (h : NondegSlideIsoEquiv M N) : SlideIsoEquiv M N :=
  ⟨h.choose, h.choose_spec.1.toSlideEquiv, h.choose_spec.2⟩

private inductive ListSlideStep {D : Type*} [DecidableEq D] (rev : Perm D) :
    List D → List D → Prop
  | mk {L : List D} {x : D} (hx : x ∈ L) (hxy : x ≠ L.formPerm x)
      (hxz : x ≠ rev (L.formPerm x)) :
      ListSlideStep rev L (slideInsert L x (rev (L.formPerm x)))

private theorem listSlideStep_head {D : Type*} [DecidableEq D] (rev : Perm D)
    {A B : List D} {x y : D} (hnod : (A ++ [x, y] ++ B).Nodup)
    (hxz : x ≠ rev y) :
    Relation.ReflTransGen (ListSlideStep rev)
      (A ++ [x, y] ++ B) (slideInsert (A ++ [x, y] ++ B) x (rev y)) := by
  set L := A ++ [x, y] ++ B
  have hrotL : L ~r x :: y :: (B ++ A) := by
    simpa [L, List.append_assoc] using list_isRotated_append A ([x, y] ++ B)
  have hnodX := (hrotL.nodup_iff).mp hnod
  have hy_perm : L.formPerm x = y := by
    rw [List.formPerm_eq_of_isRotated hnod hrotL]
    exact List.formPerm_apply_head x y _ hnodX
  have hxy : x ≠ L.formPerm x := by
    rw [hy_perm]; exact fun h ↦ (List.nodup_cons.mp hnodX).1 (by simp [h])
  have hxz' : x ≠ rev (L.formPerm x) := by rw [hy_perm]; exact hxz
  rw [← hy_perm]
  exact Relation.ReflTransGen.single (ListSlideStep.mk (by simp [L]) hxy hxz')

private theorem listSlideStep_forward {D : Type*} [DecidableEq D] (rev : Perm D)
    {A B₁ B₂ : List D} {x y z : D} (hz : z = rev y)
    (hnod : (A ++ [x, y] ++ B₁ ++ [z] ++ B₂).Nodup) :
    Relation.ReflTransGen (ListSlideStep rev)
      (A ++ [x, y] ++ B₁ ++ [z] ++ B₂) (A ++ [y] ++ B₁ ++ [z, x] ++ B₂) := by
  have hnod1 : (A ++ [x, y] ++ (B₁ ++ [z] ++ B₂)).Nodup := by simpa [List.append_assoc] using hnod
  have hrot : A ++ [x, y] ++ (B₁ ++ [z] ++ B₂) ~r x :: y :: (B₁ ++ [z] ++ B₂ ++ A) := by
    simpa [List.append_assoc] using list_isRotated_append A ([x, y] ++ (B₁ ++ [z] ++ B₂))
  have hxz : x ≠ rev y := fun h ↦ by
    rw [← hz] at h
    exact (List.nodup_cons.mp (hrot.nodup_iff.mp hnod1)).1
      (List.mem_cons_of_mem y (h ▸ (by simp : z ∈ B₁ ++ [z] ++ B₂ ++ A)))
  have hL : A ++ [x, y] ++ (B₁ ++ [z] ++ B₂) = A ++ x :: (y :: B₁ ++ [z] ++ B₂) := by
    simp [List.append_assoc]
  have hxA : x ∉ A := fun h ↦
    (List.nodup_append.mp (hL ▸ hnod1)).2.2 x h x List.mem_cons_self rfl
  have hzAB : z ∉ A ++ [y] ++ B₁ := fun h ↦
    (List.nodup_append.mp (by simpa [List.append_assoc] using hnod :
      ((A ++ [x, y] ++ B₁) ++ z :: B₂).Nodup)).2.2 z
      (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)
      z List.mem_cons_self rfl
  have hres : slideInsert (A ++ [x, y] ++ (B₁ ++ [z] ++ B₂)) x (rev y) =
      A ++ [y] ++ B₁ ++ [z, x] ++ B₂ := by
    rw [← hz, slideInsert, hL, erase_append_notMem_left _ hxA]
    simp only [List.erase_cons_head]
    rw [show A ++ (y :: B₁ ++ [z] ++ B₂) = (A ++ [y] ++ B₁) ++ z :: B₂ by
        simp [List.append_assoc],
      insertAfter_append_of_notMem z x hzAB]
    simp [insertAfter, List.append_assoc]
  have hstep := listSlideStep_head rev hnod1 hxz
  rw [hres] at hstep
  simpa [List.append_assoc] using hstep

private theorem listSlideStep_backward {D : Type*} [DecidableEq D] (rev : Perm D)
    {A₁ A₂ B : List D} {x y z : D} (hz : z = rev y)
    (hnod : (A₁ ++ [z] ++ A₂ ++ [x, y] ++ B).Nodup) :
    Relation.ReflTransGen (ListSlideStep rev)
      (A₁ ++ [z] ++ A₂ ++ [x, y] ++ B) (A₁ ++ [z, x] ++ A₂ ++ [y] ++ B) := by
  have hnod1 : ((A₁ ++ [z] ++ A₂) ++ [x, y] ++ B).Nodup := by simpa [List.append_assoc] using hnod
  have hrot : (A₁ ++ [z] ++ A₂) ++ [x, y] ++ B ~r x :: y :: (B ++ A₁ ++ [z] ++ A₂) := by
    simpa [List.append_assoc] using list_isRotated_append (A₁ ++ [z] ++ A₂) ([x, y] ++ B)
  have hxz : x ≠ rev y := fun h ↦ by
    rw [← hz] at h
    exact (List.nodup_cons.mp (hrot.nodup_iff.mp hnod1)).1
      (List.mem_cons_of_mem y (h ▸ (by simp : z ∈ B ++ A₁ ++ [z] ++ A₂)))
  have hL : (A₁ ++ [z] ++ A₂) ++ [x, y] ++ B = (A₁ ++ [z] ++ A₂) ++ x :: y :: B := by
    simp [List.append_assoc]
  have hxA : x ∉ A₁ ++ [z] ++ A₂ := fun h ↦
    (List.nodup_append.mp (hL ▸ hnod1)).2.2 x h x List.mem_cons_self rfl
  have hzA1 : z ∉ A₁ := fun h ↦
    (List.nodup_append.mp (by simpa [List.append_assoc] using hnod :
      (A₁ ++ z :: (A₂ ++ [x, y] ++ B)).Nodup)).2.2 z h z List.mem_cons_self rfl
  have hres : slideInsert ((A₁ ++ [z] ++ A₂) ++ [x, y] ++ B) x (rev y) =
      A₁ ++ [z, x] ++ A₂ ++ [y] ++ B := by
    rw [← hz, slideInsert, hL, erase_append_notMem_left _ hxA]
    simp only [List.erase_cons_head]
    rw [show (A₁ ++ [z] ++ A₂) ++ y :: B = A₁ ++ z :: (A₂ ++ y :: B) by
        simp [List.append_assoc],
      insertAfter_append_of_notMem z x hzA1]
    simp [insertAfter, List.append_assoc]
  have hstep := listSlideStep_head rev hnod1 hxz
  rw [hres] at hstep
  simpa [List.append_assoc] using hstep

private theorem nondegSlideEquiv_of_listSlideEquiv {D : Type} [hf : Fintype D] [hd : DecidableEq D]
    {rev : Perm D} (hpm : IsPerfectMatching rev) :
    ∀ {L L' : List D}, Relation.ReflTransGen (ListSlideStep rev) L L' →
      L.Nodup → (∀ d : D, d ∈ L) →
      L'.Nodup ∧ (∀ d : D, d ∈ L') ∧
        NondegSlideEquiv (RibbonGraph.mk D hf hd L.formPerm rev hpm)
          (RibbonGraph.mk D hf hd L'.formPerm rev hpm) := by
  intro L L' hLL'
  induction hLL' with
  | refl => intro hnod hmem; exact ⟨hnod, hmem, Relation.ReflTransGen.refl⟩
  | @tail B C _ hstep ih =>
    intro hnod hmem
    obtain ⟨hnodB, hmemB, hMB⟩ := ih hnod hmem
    rcases hstep with ⟨hx, hxy, hxz⟩
    let M₁ : RibbonGraph.{0} := RibbonGraph.mk D hf hd B.formPerm rev hpm
    obtain ⟨hrot_eq, hnodC, hmemC, hedge_ne⟩ :=
      slideEdge_rot_eq_slideInsert M₁ B rfl hnodB hmemB _ hxy hxz
    refine ⟨hnodC, hmemC, hMB.trans (Relation.ReflTransGen.single ⟨_, hedge_ne, ?_⟩)⟩
    exact (congrArg (fun r ↦ RibbonGraph.mk D hf hd r rev hpm) hrot_eq).symm

private theorem list_snoc_of_ne_nil {α : Type*} {L : List α} (h : L ≠ []) :
    ∃ L₀ x, L = L₀ ++ [x] :=
  ⟨L.dropLast, L.getLast h, (List.dropLast_append_getLast h).symm⟩

private theorem uncross {D : Type*} [DecidableEq D] (rev : Perm D)
    (hinv : ∀ d, rev (rev d) = d) :
    ∀ (n : ℕ) (Pref P U V W Q : List D) (a b : D),
      4 * W.length + 2 * V.length + U.length ≤ n →
      (Pref ++ P ++ [a] ++ U ++ [b] ++ V ++ [rev a] ++ W ++ [rev b] ++ Q).Nodup →
      ∃ Q', Q'.Perm (U ++ V ++ W ++ Q) ∧
        Relation.ReflTransGen (ListSlideStep rev)
          (Pref ++ P ++ [a] ++ U ++ [b] ++ V ++ [rev a] ++ W ++ [rev b] ++ Q)
          (Pref ++ P ++ [a, b, rev a, rev b] ++ Q')
  | 0, _, _, U, V, W, Q, _, _, hle, _ => by
    obtain rfl : U = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : V = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : W = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨Q, List.Perm.refl _, ?_⟩
    simp only [List.append_assoc, List.append_nil, List.cons_append, List.nil_append]; exact .refl
  | n + 1, Pref, P, U, V, W, Q, a, b, hle, hnod => by
    by_cases hW : W = []
    · subst hW
      by_cases hV : V = []
      · subst hV
        by_cases hU : U = []
        · subst hU; refine ⟨Q, List.Perm.refl _, ?_⟩
          simp only [List.append_assoc, List.append_nil, List.cons_append, List.nil_append]
          exact .refl
        · obtain ⟨U₀, x, rfl⟩ := list_snoc_of_ne_nil hU
          have hstep : Relation.ReflTransGen (ListSlideStep rev)
              (Pref ++ P ++ [a] ++ (U₀ ++ [x]) ++ [b] ++ [] ++ [rev a] ++ [] ++ [rev b] ++ Q)
              (Pref ++ P ++ [a] ++ U₀ ++ [b] ++ [] ++ [rev a] ++ [] ++ [rev b] ++ (x :: Q)) := by
            simpa [List.append_assoc] using listSlideStep_forward rev
              (A := Pref ++ P ++ [a] ++ U₀) (B₁ := [rev a]) (B₂ := Q)
              (x := x) (y := b) (z := rev b) rfl (by simpa [List.append_assoc] using hnod)
          have hnod' : (Pref ++ P ++ [a] ++ U₀ ++ [b] ++ [] ++ [rev a] ++ [] ++ [rev b] ++
              (x :: Q)).Nodup := (by
            simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
            intro _; omega : (Pref ++ P ++ [a] ++ U₀ ++ [b] ++ [] ++ [rev a] ++ [] ++ [rev b] ++
              (x :: Q)).Perm (Pref ++ P ++ [a] ++ (U₀ ++ [x]) ++ [b] ++ [] ++ [rev a] ++ [] ++
              [rev b] ++ Q)).nodup_iff.mpr hnod
          obtain ⟨Q', hQ', hrest⟩ := uncross rev hinv n Pref P U₀ [] [] (x :: Q) a b
            (by simp at hle ⊢; omega) hnod'
          exact ⟨Q', hQ'.trans (by
            simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
            intro _; omega), hstep.trans hrest⟩
      · obtain ⟨V₀, x, rfl⟩ := list_snoc_of_ne_nil hV
        have hstep : Relation.ReflTransGen (ListSlideStep rev)
            (Pref ++ P ++ [a] ++ U ++ [b] ++ (V₀ ++ [x]) ++ [rev a] ++ [] ++ [rev b] ++ Q)
            (Pref ++ P ++ [a] ++ (x :: U) ++ [b] ++ V₀ ++ [rev a] ++ [] ++ [rev b] ++ Q) := by
          simpa [List.append_assoc] using listSlideStep_backward rev (A₁ := Pref ++ P)
            (A₂ := U ++ [b] ++ V₀) (B := [rev b] ++ Q) (x := x) (y := rev a) (z := a)
            (hinv a).symm (by simpa [List.append_assoc] using hnod)
        have hnod' : (Pref ++ P ++ [a] ++ (x :: U) ++ [b] ++ V₀ ++ [rev a] ++ [] ++ [rev b] ++
            Q).Nodup := (by
          simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
          intro _; omega : (Pref ++ P ++ [a] ++ (x :: U) ++ [b] ++ V₀ ++ [rev a] ++ [] ++
            [rev b] ++ Q).Perm (Pref ++ P ++ [a] ++ U ++ [b] ++ (V₀ ++ [x]) ++ [rev a] ++ [] ++
            [rev b] ++ Q)).nodup_iff.mpr hnod
        obtain ⟨Q', hQ', hrest⟩ := uncross rev hinv n Pref P (x :: U) V₀ [] Q a b
          (by simp at hle ⊢; omega) hnod'
        exact ⟨Q', hQ'.trans (by
          simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
          intro _; omega), hstep.trans hrest⟩
    · obtain ⟨W₀, x, rfl⟩ := list_snoc_of_ne_nil hW
      have hstep : Relation.ReflTransGen (ListSlideStep rev)
          (Pref ++ P ++ [a] ++ U ++ [b] ++ V ++ [rev a] ++ (W₀ ++ [x]) ++ [rev b] ++ Q)
          (Pref ++ P ++ [a] ++ U ++ [b] ++ (x :: V) ++ [rev a] ++ W₀ ++ [rev b] ++ Q) := by
        simpa [List.append_assoc] using listSlideStep_backward rev (A₁ := Pref ++ P ++ [a] ++ U)
          (A₂ := V ++ [rev a] ++ W₀) (B := Q) (x := x) (y := rev b) (z := b) (hinv b).symm
          (by simpa [List.append_assoc] using hnod)
      have hnod' : (Pref ++ P ++ [a] ++ U ++ [b] ++ (x :: V) ++ [rev a] ++ W₀ ++ [rev b] ++
          Q).Nodup := (by
        simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
        intro _; omega : (Pref ++ P ++ [a] ++ U ++ [b] ++ (x :: V) ++ [rev a] ++ W₀ ++ [rev b] ++
          Q).Perm (Pref ++ P ++ [a] ++ U ++ [b] ++ V ++ [rev a] ++ (W₀ ++ [x]) ++ [rev b] ++
          Q)).nodup_iff.mpr hnod
      obtain ⟨Q', hQ', hrest⟩ := uncross rev hinv n Pref P U (x :: V) W₀ Q a b
        (by simp at hle ⊢; omega) hnod'
      exact ⟨Q', hQ'.trans (by
        simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
        intro _; omega), hstep.trans hrest⟩

private theorem shiftOneLeft {D : Type*} [DecidableEq D] (rev : Perm D) :
    ∀ (P Pref Q : List D) (a : D), (Pref ++ P ++ [a, rev a] ++ Q).Nodup →
      Relation.ReflTransGen (ListSlideStep rev)
        (Pref ++ P ++ [a, rev a] ++ Q) (Pref ++ [a, rev a] ++ P ++ Q) := by
  intro P
  induction P using List.reverseRecOn with
  | nil => intro Pref Q a _; simp only [List.append_nil, List.append_assoc]; exact .refl
  | append_singleton P₀ x ih =>
    intro Pref Q a hnod
    have hstep : Relation.ReflTransGen (ListSlideStep rev)
        (Pref ++ (P₀ ++ [x]) ++ [a, rev a] ++ Q) (Pref ++ P₀ ++ [a, rev a] ++ (x :: Q)) := by
      simpa [List.append_assoc] using listSlideStep_forward rev (A := Pref ++ P₀) (B₁ := [])
        (B₂ := Q) (x := x) (y := a) (z := rev a) rfl (by simpa [List.append_assoc] using hnod)
    have hnod' : (Pref ++ P₀ ++ [a, rev a] ++ (x :: Q)).Nodup := (by
      simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
      intro _; omega : (Pref ++ P₀ ++ [a, rev a] ++ (x :: Q)).Perm
        (Pref ++ (P₀ ++ [x]) ++ [a, rev a] ++ Q)).nodup_iff.mpr hnod
    simpa [List.append_assoc] using hstep.trans (ih Pref (x :: Q) a hnod')

private theorem shiftTwoStep {D : Type*} [DecidableEq D] (rev : Perm D)
    (hinv : ∀ d, rev (rev d) = d) (A B : List D) (x a b : D)
    (hnod : (A ++ [x, a, b, rev a, rev b] ++ B).Nodup) :
    Relation.ReflTransGen (ListSlideStep rev)
      (A ++ [x, a, b, rev a, rev b] ++ B) (A ++ [a, b, rev a, rev b, x] ++ B) := by
  have h1 : Relation.ReflTransGen (ListSlideStep rev)
      (A ++ [x, a, b, rev a, rev b] ++ B) (A ++ [a, b, rev a, x, rev b] ++ B) := by
    simpa [List.append_assoc] using listSlideStep_forward rev (A := A) (B₁ := [b])
      (B₂ := rev b :: B) (x := x) (y := a) (z := rev a) rfl
      (by simpa [List.append_assoc] using hnod)
  have hp2 : (A ++ [a, b, rev a, x, rev b] ++ B).Nodup := (by
    simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
    intro _; omega : (A ++ [a, b, rev a, x, rev b] ++ B).Perm
      (A ++ [x, a, b, rev a, rev b] ++ B)).nodup_iff.mpr hnod
  have h2 : Relation.ReflTransGen (ListSlideStep rev)
      (A ++ [a, b, rev a, x, rev b] ++ B) (A ++ [a, b, x, rev a, rev b] ++ B) := by
    simpa [List.append_assoc] using listSlideStep_backward rev (A₁ := A ++ [a])
      (A₂ := [rev a]) (B := B) (x := x) (y := rev b) (z := b) (hinv b).symm
      (by simpa [List.append_assoc] using hp2)
  have hp3 : (A ++ [a, b, x, rev a, rev b] ++ B).Nodup := (by
    simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
    intro _; omega : (A ++ [a, b, x, rev a, rev b] ++ B).Perm
      (A ++ [x, a, b, rev a, rev b] ++ B)).nodup_iff.mpr hnod
  have h3 : Relation.ReflTransGen (ListSlideStep rev)
      (A ++ [a, b, x, rev a, rev b] ++ B) (A ++ [a, x, b, rev a, rev b] ++ B) := by
    simpa [List.append_assoc] using listSlideStep_backward rev (A₁ := A) (A₂ := [b])
      (B := rev b :: B) (x := x) (y := rev a) (z := a) (hinv a).symm
      (by simpa [List.append_assoc] using hp3)
  have hp4 : (A ++ [a, x, b, rev a, rev b] ++ B).Nodup := (by
    simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
    intro _; omega : (A ++ [a, x, b, rev a, rev b] ++ B).Perm
      (A ++ [x, a, b, rev a, rev b] ++ B)).nodup_iff.mpr hnod
  have h4 : Relation.ReflTransGen (ListSlideStep rev)
      (A ++ [a, x, b, rev a, rev b] ++ B) (A ++ [a, b, rev a, rev b, x] ++ B) := by
    simpa [List.append_assoc] using listSlideStep_forward rev (A := A ++ [a]) (B₁ := [rev a])
      (B₂ := B) (x := x) (y := b) (z := rev b) rfl (by simpa [List.append_assoc] using hp4)
  exact h1.trans (h2.trans (h3.trans h4))

private theorem shiftTwoLeft {D : Type*} [DecidableEq D] (rev : Perm D)
    (hinv : ∀ d, rev (rev d) = d) :
    ∀ (P Pref Q : List D) (a b : D), (Pref ++ P ++ [a, b, rev a, rev b] ++ Q).Nodup →
      Relation.ReflTransGen (ListSlideStep rev)
        (Pref ++ P ++ [a, b, rev a, rev b] ++ Q) (Pref ++ [a, b, rev a, rev b] ++ P ++ Q) := by
  intro P
  induction P using List.reverseRecOn with
  | nil => intro Pref Q a b _; simp only [List.append_nil, List.append_assoc]; exact .refl
  | append_singleton P₀ x ih =>
    intro Pref Q a b hnod
    have hstep := shiftTwoStep rev hinv (Pref ++ P₀) Q x a b
      (by simpa [List.append_assoc] using hnod)
    have hnod' : (Pref ++ P₀ ++ [a, b, rev a, rev b] ++ (x :: Q)).Nodup := (by
      simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
      intro _; omega : (Pref ++ P₀ ++ [a, b, rev a, rev b] ++ (x :: Q)).Perm
        (Pref ++ (P₀ ++ [x]) ++ [a, b, rev a, rev b] ++ Q)).nodup_iff.mpr hnod
    rw [show Pref ++ (P₀ ++ [x]) ++ [a, b, rev a, rev b] ++ Q =
      (Pref ++ P₀) ++ [x, a, b, rev a, rev b] ++ Q by simp [List.append_assoc]]
    exact hstep.trans (by
      rw [show (Pref ++ P₀) ++ [a, b, rev a, rev b, x] ++ Q =
        Pref ++ P₀ ++ [a, b, rev a, rev b] ++ (x :: Q) by simp [List.append_assoc]]
      simpa [List.append_assoc] using ih Pref (x :: Q) a b hnod')

private theorem list_drop_split {α : Type*} (L : List α) {i j : ℕ}
    (hij : i ≤ j) (hj : j < L.length) :
    L.drop i = (L.drop i).take (j - i) ++ [L[j]] ++ L.drop (j + 1) := by
  have hj' : j - i < (L.drop i).length := by rw [List.length_drop]; omega
  calc L.drop i = (L.drop i).take (j - i) ++ (L.drop i).drop (j - i) :=
        (List.take_append_drop _ _).symm
    _ = (L.drop i).take (j - i) ++ ((L.drop i)[j - i] :: (L.drop i).drop (j - i + 1)) := by
        rw [List.drop_eq_getElem_cons hj']
    _ = (L.drop i).take (j - i) ++ [L[j]] ++ L.drop (j + 1) := by
        simp [List.getElem_drop, List.drop_drop, show i + (j - i) = j by omega,
          show i + (j - i + 1) = j + 1 by omega]

private theorem list_split_four {α : Type*} {L : List α} {p q r s : ℕ}
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hs : s < L.length) :
    ∃ A B C D E : List α,
      L = A ++ [L[p]] ++ B ++ [L[q]] ++ C ++ [L[r]] ++ D ++ [L[s]] ++ E := by
  refine ⟨L.take p, (L.drop (p + 1)).take (q - (p + 1)),
    (L.drop (q + 1)).take (r - (q + 1)), (L.drop (r + 1)).take (s - (r + 1)), L.drop (s + 1), ?_⟩
  have h0 := list_drop_split L (Nat.zero_le p) (by omega)
  have h1 := list_drop_split L (by omega : p + 1 ≤ q) (by omega)
  have h2 := list_drop_split L (by omega : q + 1 ≤ r) (by omega)
  have h3 := list_drop_split L (by omega : r + 1 ≤ s) hs
  simp only [List.drop_zero, Nat.sub_zero] at h0
  conv_lhs => rw [h0]; rw [h1]; rw [h2]; rw [h3]
  simp [List.append_assoc]

private theorem findSplit {D : Type*} {rev : Perm D}
    (hinv : ∀ d, rev (rev d) = d) (hne : ∀ d, rev d ≠ d)
    {todo : List D} (htodo : todo ≠ []) (hnod : todo.Nodup)
    (hclosed : ∀ d ∈ todo, rev d ∈ todo) :
    (∃ P a U b V W Q, todo = P ++ [a] ++ U ++ [b] ++ V ++ [rev a] ++ W ++ [rev b] ++ Q) ∨
      (∃ P a Q, todo = P ++ [a, rev a] ++ Q) := by
  classical
  let HasPair (n : ℕ) : Prop :=
    ∃ i j : ℕ, ∃ (_ : i < j) (_ : j < todo.length),
      j - i = n ∧ todo[j] = rev (todo[i]'(by omega))
  have hex : ∃ n, HasPair n := by
    have hpos : 0 < todo.length := List.length_pos_of_ne_nil htodo
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (hclosed _ (List.getElem_mem hpos))
    have hj_ne : j ≠ 0 := by rintro rfl; exact hne todo[0] hj_eq.symm
    exact ⟨j, 0, j, Nat.pos_of_ne_zero hj_ne, hj, rfl, hj_eq⟩
  let n := Nat.find hex
  obtain ⟨i₀, j₀, hij, hj₀, _, hpair⟩ := Nat.find_spec hex
  by_cases hadj : j₀ = i₀ + 1
  · right
    refine ⟨todo.take i₀, todo[i₀]'(by omega), todo.drop (i₀ + 2), ?_⟩
    have hj_eq : todo[i₀ + 1]'(by omega) = rev (todo[i₀]'(by omega)) := by
      convert hpair using 2; exact hadj.symm
    calc todo = todo.take i₀ ++ todo.drop i₀ := (List.take_append_drop i₀ todo).symm
      _ = todo.take i₀ ++ (todo[i₀] :: todo.drop (i₀ + 1)) := by
        rw [List.drop_eq_getElem_cons (by omega)]
      _ = todo.take i₀ ++ (todo[i₀] :: todo[i₀ + 1] :: todo.drop (i₀ + 2)) := by
        rw [List.drop_eq_getElem_cons (by omega)]
      _ = todo.take i₀ ++ [todo[i₀], rev (todo[i₀]'(by omega))] ++ todo.drop (i₀ + 2) := by
        rw [hj_eq]; simp
  · left
    have hlt : i₀ + 1 < j₀ := by omega
    set b := todo[i₀ + 1]'(by omega)
    obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp (hclosed b (List.getElem_mem (by omega)))
    have hinj := List.nodup_iff_injective_getElem.mp hnod
    have hk_ne1 : k ≠ i₀ + 1 := by rintro rfl; exact hne b hk_eq.symm
    have hk_ne0 : k ≠ i₀ := fun hki ↦ by
      have hk' : todo[i₀]'(by omega) = rev b := by simpa [hki] using hk_eq
      have h2 : todo[i₀ + 1]'(by omega) = todo[j₀] := by
        calc b = rev (rev b) := (hinv b).symm
          _ = rev (todo[i₀]'(by omega)) := by rw [← hk']
          _ = todo[j₀] := hpair.symm
      have hval : i₀ + 1 = j₀ := congrArg Fin.val (@hinj ⟨i₀ + 1, by omega⟩ ⟨j₀, hj₀⟩ h2)
      omega
    have hk_nej : k ≠ j₀ := fun hkj ↦ by
      have hk' : todo[j₀] = rev b := by simpa [hkj] using hk_eq
      have h2 : todo[i₀]'(by omega) = todo[i₀ + 1]'(by omega) := rev.injective (by
        calc rev (todo[i₀]'(by omega)) = todo[j₀] := hpair.symm
          _ = rev b := hk')
      have hval : i₀ = i₀ + 1 := congrArg Fin.val (@hinj ⟨i₀, by omega⟩ ⟨i₀ + 1, by omega⟩ h2)
      omega
    have hk_nout : ¬ (i₀ + 1 < k ∧ k < j₀) := fun ⟨h1, h2⟩ ↦
      Nat.find_min hex (show k - (i₀ + 1) < n by omega) ⟨i₀ + 1, k, h1, hk, rfl, hk_eq⟩
    rcases show j₀ < k ∨ k < i₀ by omega with hgt | hlt_k
    · obtain ⟨P, U, V, W, Q, hsp⟩ := list_split_four (by omega : i₀ < i₀ + 1) hlt hgt hk
      refine ⟨P, todo[i₀]'(by omega), U, b, V, W, Q, by simpa [b, hpair, hk_eq] using hsp⟩
    · obtain ⟨P, U, V, W, Q, hsp⟩ := list_split_four hlt_k (by omega : i₀ < i₀ + 1) hlt hj₀
      have hrb : rev (todo[k]) = b := by rw [hk_eq, hinv]
      refine ⟨P, todo[k], U, todo[i₀]'(by omega), V, W, Q, by simpa [b, hrb, hpair] using hsp⟩

private inductive CamelBlock (D : Type*)
  | one (a : D)
  | two (a b : D)

private def oneDarts {D : Type*} (rev : Perm D) (a : D) : List D := [a, rev a]

private def twoDarts {D : Type*} (rev : Perm D) (p : D × D) : List D :=
  [p.1, p.2, rev p.1, rev p.2]

private def blockDarts {D : Type*} (rev : Perm D) : CamelBlock D → List D
  | .one a => oneDarts rev a
  | .two a b => twoDarts rev (a, b)

private theorem rev_closed_diff {D : Type*} (rev : Perm D) (hinv : ∀ d, rev (rev d) = d)
    {B todo' todo : List D} (hnod : (B ++ todo').Nodup) (hperm : (B ++ todo').Perm todo)
    (hclosed : ∀ x ∈ todo, rev x ∈ todo) (hB : ∀ x ∈ B, rev x ∈ B) :
    ∀ x ∈ todo', rev x ∈ todo' := fun x hx ↦ by
  have hrx := hperm.mem_iff.mpr (hclosed x (hperm.mem_iff.mp (List.mem_append_right B hx)))
  rcases List.mem_append.mp hrx with hrxB | hrx'
  · exact absurd rfl ((List.nodup_append.mp hnod).2.2 x (by rw [← hinv x]; exact hB _ hrxB) x hx)
  · exact hrx'

private theorem reduceToBlocks_step {D : Type*} [DecidableEq D] (rev : Perm D)
    (hinv : ∀ d, rev (rev d) = d) {n : ℕ} {Pref todo B rest : List D}
    (ih : ∀ Pref' todo', todo'.length ≤ n → (Pref' ++ todo').Nodup →
      (∀ d ∈ todo', rev d ∈ todo') → ∃ blocks : List (CamelBlock D),
        (blocks.flatMap (blockDarts rev)).Perm todo' ∧
        Relation.ReflTransGen (ListSlideStep rev)
          (Pref' ++ todo') (Pref' ++ blocks.flatMap (blockDarts rev)))
    (hnod : (Pref ++ todo).Nodup) (hclosed : ∀ d ∈ todo, rev d ∈ todo)
    (hB_pos : 0 < B.length) (hB_closed : ∀ x ∈ B, rev x ∈ B)
    (hle : todo.length ≤ n + 1) (hperm : (B ++ rest).Perm todo)
    (hstep : Relation.ReflTransGen (ListSlideStep rev) (Pref ++ todo) ((Pref ++ B) ++ rest))
    (b : CamelBlock D) (hb : blockDarts rev b = B) :
    ∃ blocks : List (CamelBlock D),
      (blocks.flatMap (blockDarts rev)).Perm todo ∧
      Relation.ReflTransGen (ListSlideStep rev)
        (Pref ++ todo) (Pref ++ blocks.flatMap (blockDarts rev)) := by
  have hnod_sub : (Pref ++ (B ++ rest)).Nodup :=
    ((List.Perm.refl Pref).append hperm).nodup_iff.mpr hnod
  have hclosed_sub := rev_closed_diff rev hinv hnod_sub.of_append_right hperm hclosed hB_closed
  have hlen_sub : rest.length ≤ n := by
    have := hperm.length_eq; rw [List.length_append] at this; omega
  obtain ⟨blocks, hbp, hrest⟩ := ih (Pref ++ B) rest hlen_sub
    (by simpa [List.append_assoc] using hnod_sub) hclosed_sub
  refine ⟨b :: blocks, ?_, ?_⟩
  · simpa [List.flatMap_cons, hb] using ((List.Perm.refl B).append hbp).trans hperm
  · simpa [List.flatMap_cons, hb, List.append_assoc] using hstep.trans hrest

private theorem reduceToBlocks {D : Type*} [DecidableEq D] (rev : Perm D)
    (hinv : ∀ d, rev (rev d) = d) (hne : ∀ d, rev d ≠ d) :
    ∀ (n : ℕ) (Pref todo : List D), todo.length ≤ n →
      (Pref ++ todo).Nodup → (∀ d ∈ todo, rev d ∈ todo) →
      ∃ blocks : List (CamelBlock D),
        (blocks.flatMap (blockDarts rev)).Perm todo ∧
        Relation.ReflTransGen (ListSlideStep rev)
          (Pref ++ todo) (Pref ++ blocks.flatMap (blockDarts rev))
  | 0, _, todo, hle, _, _ => by
    obtain rfl : todo = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], List.Perm.refl _, Relation.ReflTransGen.refl⟩
  | n + 1, Pref, todo, hle, hnod, hclosed => by
    by_cases ht : todo = []
    · subst ht; exact ⟨[], List.Perm.refl _, Relation.ReflTransGen.refl⟩
    · rcases findSplit hinv hne ht (List.nodup_append.mp hnod).2.1 hclosed with
          ⟨P, a, U, b, V, W, Q, htodo⟩ | ⟨P, a, Q, htodo⟩
      · have hnod_sp : (Pref ++ P ++ [a] ++ U ++ [b] ++ V ++ [rev a] ++ W ++ [rev b] ++
            Q).Nodup := by simpa [htodo, List.append_assoc] using hnod
        obtain ⟨Q', hQ', hunc⟩ := uncross rev hinv (4 * W.length + 2 * V.length + U.length)
          Pref P U V W Q a b le_rfl hnod_sp
        have hperm_u : (Pref ++ P ++ [a, b, rev a, rev b] ++ Q').Perm (Pref ++ todo) := by
          rw [htodo]
          simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
            at hQ' ⊢
          intro z; have := hQ' z; omega
        have hsh := shiftTwoLeft rev hinv P Pref Q' a b (hperm_u.nodup_iff.mpr hnod)
        have hperm_sub : ([a, b, rev a, rev b] ++ (P ++ Q')).Perm todo := by
          rw [htodo]
          simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
            at hQ' ⊢
          intro z; have := hQ' z; omega
        have hstep : Relation.ReflTransGen (ListSlideStep rev) (Pref ++ todo)
            ((Pref ++ [a, b, rev a, rev b]) ++ (P ++ Q')) := by
          rw [show Pref ++ todo =
            Pref ++ P ++ [a] ++ U ++ [b] ++ V ++ [rev a] ++ W ++ [rev b] ++ Q by
              rw [htodo]; simp [List.append_assoc]]
          exact hunc.trans (by simpa [List.append_assoc] using hsh)
        exact reduceToBlocks_step rev hinv (reduceToBlocks rev hinv hne n) hnod hclosed (by simp)
          (fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> simp [hinv])
          hle hperm_sub hstep (.two a b) rfl
      · have hsh := shiftOneLeft rev P Pref Q a (by simpa [htodo, List.append_assoc] using hnod)
        have hperm_sub : ([a, rev a] ++ (P ++ Q)).Perm todo := by
          rw [htodo]
          simp only [List.perm_iff_count, List.count_append, List.count_cons, List.count_nil]
          intro _; omega
        have hstep : Relation.ReflTransGen (ListSlideStep rev) (Pref ++ todo)
            ((Pref ++ [a, rev a]) ++ (P ++ Q)) := by
          rw [show Pref ++ todo = Pref ++ P ++ [a, rev a] ++ Q by
            rw [htodo]; simp [List.append_assoc]]
          simpa [List.append_assoc] using hsh
        exact reduceToBlocks_step rev hinv (reduceToBlocks rev hinv hne n) hnod hclosed (by simp)
          (fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> simp [hinv])
          hle hperm_sub hstep (.one a) rfl

private theorem bubbleOnesPastTwo {D : Type*} [DecidableEq D] (rev : Perm D) :
    ∀ (ones : List D) (Pref : List D) (p : D × D) (suff : List D),
      (Pref ++ twoDarts rev p ++ ones.flatMap (oneDarts rev) ++ suff).Nodup →
      Relation.ReflTransGen (ListSlideStep rev)
        (Pref ++ twoDarts rev p ++ ones.flatMap (oneDarts rev) ++ suff)
        (Pref ++ ones.flatMap (oneDarts rev) ++ twoDarts rev p ++ suff)
  | [], _, _, _, _ => by
    simp only [List.flatMap_nil, List.append_nil, List.append_assoc]; exact .refl
  | u :: rest, Pref, p, suff, hnod => by
    have hsh : Relation.ReflTransGen (ListSlideStep rev)
        (Pref ++ twoDarts rev p ++ (u :: rest).flatMap (oneDarts rev) ++ suff)
        ((Pref ++ [u, rev u]) ++ twoDarts rev p ++ rest.flatMap (oneDarts rev) ++ suff) := by
      simpa [oneDarts, List.append_assoc] using shiftOneLeft rev (twoDarts rev p) Pref
        (rest.flatMap (oneDarts rev) ++ suff) u (by simpa [oneDarts, List.append_assoc] using hnod)
    have hnod' : ((Pref ++ [u, rev u]) ++ twoDarts rev p ++ rest.flatMap (oneDarts rev) ++
        suff).Nodup := (by
      simp only [List.flatMap_cons, oneDarts, List.perm_iff_count, List.count_append,
        List.count_cons, List.count_nil]; intro _; omega :
      ((Pref ++ [u, rev u]) ++ twoDarts rev p ++ rest.flatMap (oneDarts rev) ++ suff).Perm
        (Pref ++ twoDarts rev p ++ (u :: rest).flatMap (oneDarts rev) ++ suff)).nodup_iff.mpr hnod
    simpa [oneDarts, List.append_assoc] using
      hsh.trans (bubbleOnesPastTwo rev rest (Pref ++ [u, rev u]) p suff hnod')

private theorem sortBlocks {D : Type*} [DecidableEq D] (rev : Perm D) :
    ∀ (blocks : List (CamelBlock D)) (Pref suff : List D),
      (Pref ++ blocks.flatMap (blockDarts rev) ++ suff).Nodup →
      ∃ (ones : List D) (twos : List (D × D)),
        (ones.flatMap (oneDarts rev) ++ twos.flatMap (twoDarts rev)).Perm
          (blocks.flatMap (blockDarts rev)) ∧
        Relation.ReflTransGen (ListSlideStep rev)
          (Pref ++ blocks.flatMap (blockDarts rev) ++ suff)
          (Pref ++ ones.flatMap (oneDarts rev) ++ twos.flatMap (twoDarts rev) ++ suff)
  | [], _, _, _ => ⟨[], [], List.Perm.refl _, by
      simp only [List.flatMap_nil, List.append_nil]; exact .refl⟩
  | b :: rest, Pref, suff, hnod => by
    obtain ⟨ones, twos, hperm, hrest⟩ := sortBlocks rev rest (Pref ++ blockDarts rev b) suff
      (by simpa [List.append_assoc] using hnod)
    have hp : (Pref ++ blockDarts rev b ++ ones.flatMap (oneDarts rev) ++
        twos.flatMap (twoDarts rev) ++ suff).Perm
        (Pref ++ (b :: rest).flatMap (blockDarts rev) ++ suff) := by
      simpa [List.flatMap_cons, List.append_assoc] using
        (List.Perm.refl (Pref ++ blockDarts rev b)).append (hperm.append (List.Perm.refl suff))
    cases b with
    | one a =>
      refine ⟨a :: ones, twos, ?_, ?_⟩
      · simpa [List.flatMap_cons, blockDarts, oneDarts, List.append_assoc] using
          (List.Perm.refl [a, rev a]).append hperm
      · simpa [blockDarts, oneDarts, List.append_assoc] using hrest
    | two a b =>
      refine ⟨ones, (a, b) :: twos, ?_, ?_⟩
      · have h1 := (List.Perm.refl (twoDarts rev (a, b))).append hperm
        have h2 : (ones.flatMap (oneDarts rev) ++
            (twoDarts rev (a, b) ++ twos.flatMap (twoDarts rev))).Perm
            (twoDarts rev (a, b) ++
              (ones.flatMap (oneDarts rev) ++ twos.flatMap (twoDarts rev))) := by
          simp only [List.perm_iff_count, List.count_append]; intro _; omega
        simpa [List.flatMap_cons, blockDarts, List.append_assoc] using h2.trans h1
      · have hbub := bubbleOnesPastTwo rev ones Pref (a, b) (twos.flatMap (twoDarts rev) ++ suff)
          (by simpa [blockDarts, List.append_assoc] using hp.nodup_iff.mpr hnod)
        have hrest' : Relation.ReflTransGen (ListSlideStep rev)
            (Pref ++ (CamelBlock.two a b :: rest).flatMap (blockDarts rev) ++ suff)
            (Pref ++ twoDarts rev (a, b) ++ ones.flatMap (oneDarts rev) ++
              (twos.flatMap (twoDarts rev) ++ suff)) := by
          simpa [List.flatMap_cons, blockDarts, List.append_assoc] using hrest
        simpa [List.flatMap_cons, List.append_assoc] using hrest'.trans hbub

private theorem oneDarts_flatMap_length {D : Type*} (rev : Perm D) (ones : List D) :
    (ones.flatMap (oneDarts rev)).length = 2 * ones.length := by
  induction ones with | nil => rfl | cons _ t ih => simp [oneDarts, ih]; omega

private theorem twoDarts_flatMap_length {D : Type*} (rev : Perm D) (twos : List (D × D)) :
    (twos.flatMap (twoDarts rev)).length = 4 * twos.length := by
  induction twos with | nil => rfl | cons _ t ih => simp [twoDarts, ih]; omega

private theorem oneDarts_flatMap_rev_getElem {D : Type*} (rev : Perm D)
    (hinv : ∀ d, rev (rev d) = d) :
    ∀ (ones : List D) (i : ℕ) (hi : i < 2 * ones.length),
      rev ((ones.flatMap (oneDarts rev))[i]'(by rw [oneDarts_flatMap_length]; exact hi)) =
        (ones.flatMap (oneDarts rev))[if i % 2 = 0 then i + 1 else i - 1]'
          (by rw [oneDarts_flatMap_length]; split_ifs <;> omega)
  | [], _, hi => by simp only [List.length_nil, mul_zero] at hi; omega
  | _ :: _, 0, _ => by simp [oneDarts]
  | _ :: _, 1, _ => by simp [oneDarts, hinv]
  | a :: t, i + 2, hi => by
    have hi' : i < 2 * t.length := by simp only [List.length_cons] at hi; omega
    have hk : (if (i + 2) % 2 = 0 then i + 2 + 1 else i + 2 - 1) =
        (if i % 2 = 0 then i + 1 else i - 1) + 2 := by
      have : (i + 2) % 2 = i % 2 := by omega
      rw [this]; split_ifs <;> omega
    have h2 : ((a :: t).flatMap (oneDarts rev))[if (i + 2) % 2 = 0 then i + 2 + 1
          else i + 2 - 1]'(by rw [oneDarts_flatMap_length]; split_ifs <;> omega) =
        (t.flatMap (oneDarts rev))[if i % 2 = 0 then i + 1 else i - 1]'
          (by rw [oneDarts_flatMap_length]; split_ifs <;> omega) := by simp only [hk]; rfl
    exact (oneDarts_flatMap_rev_getElem rev hinv t i hi').trans h2.symm

private theorem twoDarts_flatMap_rev_getElem {D : Type*} (rev : Perm D)
    (hinv : ∀ d, rev (rev d) = d) :
    ∀ (twos : List (D × D)) (i : ℕ) (hi : i < 4 * twos.length),
      rev ((twos.flatMap (twoDarts rev))[i]'(by rw [twoDarts_flatMap_length]; exact hi)) =
        (twos.flatMap (twoDarts rev))[if i % 4 < 2 then i + 2 else i - 2]'
          (by rw [twoDarts_flatMap_length]; split_ifs <;> omega)
  | [], _, hi => by simp only [List.length_nil, mul_zero] at hi; omega
  | _ :: _, 0, _ => by simp [twoDarts]
  | _ :: _, 1, _ => by simp [twoDarts]
  | _ :: _, 2, _ => by simp [twoDarts, hinv]
  | _ :: _, 3, _ => by simp [twoDarts, hinv]
  | p :: t, i + 4, hi => by
    have hi' : i < 4 * t.length := by simp only [List.length_cons] at hi; omega
    have hk : (if (i + 4) % 4 < 2 then i + 4 + 2 else i + 4 - 2) =
        (if i % 4 < 2 then i + 2 else i - 2) + 4 := by
      have : (i + 4) % 4 = i % 4 := by omega
      rw [this]; split_ifs <;> omega
    have h2 : ((p :: t).flatMap (twoDarts rev))[if (i + 4) % 4 < 2 then i + 4 + 2
          else i + 4 - 2]'(by rw [twoDarts_flatMap_length]; split_ifs <;> omega) =
        (t.flatMap (twoDarts rev))[if i % 4 < 2 then i + 2 else i - 2]'
          (by rw [twoDarts_flatMap_length]; split_ifs <;> omega) := by simp only [hk]; rfl
    exact (twoDarts_flatMap_rev_getElem rev hinv t i hi').trans h2.symm

private noncomputable def iso_caravan_of_blocks {D : Type} [hf : Fintype D] [hd : DecidableEq D]
    {rev : Perm D} (hpm : IsPerfectMatching rev) (ones : List D) (twos : List (D × D))
    (hnod : (ones.flatMap (oneDarts rev) ++ twos.flatMap (twoDarts rev)).Nodup)
    (hmem : ∀ d : D, d ∈ ones.flatMap (oneDarts rev) ++ twos.flatMap (twoDarts rev)) :
    (RibbonGraph.mk D hf hd
      (ones.flatMap (oneDarts rev) ++ twos.flatMap (twoDarts rev)).formPerm rev hpm).Iso
      (caravanMatching ones.length twos.length).toRibbonGraph :=
  let k := ones.length; let g := twos.length
  let L := ones.flatMap (oneDarts rev) ++ twos.flatMap (twoDarts rev)
  have hlen : L.length = 2 * (k + 2 * g) := by
    simp only [L, List.length_append, oneDarts_flatMap_length, twoDarts_flatMap_length, k, g]
    omega
  let f : Fin (2 * (k + 2 * g)) → D := fun i ↦ L[i.1]'(by omega)
  have hinj : Function.Injective f := fun i j hij ↦ Fin.ext (congrArg (@Fin.val L.length)
    (List.nodup_iff_injective_getElem.mp hnod
      (a₁ := ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen.symm⟩)
      (a₂ := ⟨j.1, Nat.lt_of_lt_of_eq j.2 hlen.symm⟩) hij))
  have hsurj : Function.Surjective f := fun d ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hmem d); exact ⟨⟨j, hlen ▸ hj⟩, rfl⟩
  let e : Fin (2 * (k + 2 * g)) ≃ D := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hinv : ∀ d : D, rev (rev d) = d := (isPerfectMatching_iff.mp hpm).1
  have hget : ∀ {M : List D} {a b : ℕ} (ha : a < M.length) (hb : b < M.length),
      a = b → M[a]'ha = M[b]'hb := fun _ _ h ↦ by subst h; rfl
  { dart := e.symm
    map_rot := fun d ↦ by
      let d' : D := d; let i : Fin (2 * (k + 2 * g)) := e.symm d'
      have hi_lt : i.1 < 2 * (k + 2 * g) := i.2
      have hd : d' = L[i.1]'(by omega) := (e.apply_symm_apply d').symm
      let _ : NeZero (2 * (k + 2 * g)) := ⟨by omega⟩
      change e.symm (L.formPerm d') = finRotate (2 * (k + 2 * g)) i
      rw [e.symm_apply_eq, hd]
      have hidx : (i.1 + 1) % L.length = (finRotate (2 * (k + 2 * g)) i).1 := by
        have hkg : 0 < k + 2 * g := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi_lt
        have hk2 : 1 < 2 * (k + 2 * g) :=
          Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.le_mul_of_pos_right 2 hkg)
        have h1val : (1 : Fin (2 * (k + 2 * g))).1 = 1 := Nat.mod_eq_of_lt hk2
        rw [finRotate_apply, Fin.val_add, h1val, hlen]
      exact (List.formPerm_apply_getElem L hnod i.1 (by omega)).trans (hget _ _ hidx)
    map_edgeRev := fun d ↦ by
      let d' : D := d; let i : Fin (2 * (k + 2 * g)) := e.symm d'
      have hi_lt : i.1 < 2 * (k + 2 * g) := i.2
      have hd : d' = L[i.1]'(by omega) := (e.apply_symm_apply d').symm
      change e.symm (rev d') = (caravanMatching k g).val i
      rw [e.symm_apply_eq, hd]
      have hk1 : (ones.flatMap (oneDarts rev)).length = 2 * k := oneDarts_flatMap_length rev ones
      by_cases hi : i.1 < 2 * k
      · have hlt2 : (if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1) <
            (ones.flatMap (oneDarts rev)).length := by rw [hk1]; split_ifs <;> omega
        have h1 : rev (L[i.1]'(by omega)) =
            L[if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1]'(by omega) := by
          dsimp only [L]; rw [List.getElem_append_left (by omega), List.getElem_append_left hlt2]
          exact oneDarts_flatMap_rev_getElem rev hinv ones i.1 hi
        exact h1.trans (hget _ _ (caravanMatching_val_lt k g i hi).symm)
      · have hge : 2 * k ≤ i.1 := by omega
        have hge2 : (ones.flatMap (oneDarts rev)).length ≤
            if (i.1 - 2 * k) % 4 < 2 then i.1 + 2 else i.1 - 2 := by
          rw [hk1]; split_ifs <;> omega
        have h1 : rev (L[i.1]'(by omega)) =
            L[if (i.1 - 2 * k) % 4 < 2 then i.1 + 2 else i.1 - 2]'(by split_ifs <;> omega) := by
          dsimp only [L]; rw [List.getElem_append_right (by omega), List.getElem_append_right hge2]
          exact (congrArg rev (hget _ _ (by rw [hk1]))).trans
            ((twoDarts_flatMap_rev_getElem rev hinv twos (i.1 - 2 * k) (by omega)).trans
              (hget _ _ (by rw [hk1]; split_ifs <;> omega)))
        exact h1.trans (hget _ _ (caravanMatching_val_ge k g i hge).symm) }

private theorem ribbonGraph_eq_of_rot_eq (M : RibbonGraph.{0}) {r : Perm M.D} (hr : M.rot = r) :
    M = RibbonGraph.mk M.D M.fintypeD M.decidableEqD r M.edgeRev M.isPerfectMatching_edgeRev := by
  cases M; cases hr; rfl

private theorem oneVertex_nondegSlideIsoEquiv_caravan {M : RibbonGraph.{0}}
    (hV : M.vertexCount = 1) (hne : Nonempty M.D) :
    NondegSlideIsoEquiv M (caravanMatching (M.faceCount - 1) M.genus).toRibbonGraph := by
  obtain ⟨d₀⟩ := hne
  have hsame : ∀ x y : M.D, M.rot.SameCycle x y :=
    orbitCount_le_one_iff.mp (by rw [← M.vertexCount_eq_orbitCount, hV])
  have hne_d₀ : M.rot d₀ ≠ d₀ := fun hfix ↦ by
    have hpow : ∀ m : ℤ, (M.rot ^ m) d₀ = d₀ := fun m ↦ by
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add, zpow_one, Perm.mul_apply, hfix, ih]
      | pred k ih =>
        rw [zpow_sub, zpow_one, Perm.mul_apply, Perm.inv_def, M.rot.symm_apply_eq.mpr hfix.symm, ih]
    obtain ⟨m, hm⟩ := hsame d₀ (M.edgeRev d₀)
    exact M.edgeRev_ne d₀ (hm.symm.trans (hpow m))
  have hcyc : M.rot.IsCycle := ⟨d₀, hne_d₀, fun {y} _ ↦ hsame d₀ y⟩
  let L := M.rot.toList d₀
  have hrotL : M.rot = L.formPerm :=
    ((Equiv.Perm.formPerm_toList M.rot d₀).trans (hcyc.cycleOf_eq hne_d₀)).symm
  have hnodL : L.Nodup := Equiv.Perm.nodup_toList M.rot d₀
  have hmemL : ∀ d : M.D, d ∈ L := fun d ↦
    Equiv.Perm.mem_toList_iff.mpr ⟨hsame d₀ d, Equiv.Perm.mem_support.mpr hne_d₀⟩
  obtain ⟨blocks, _, hred⟩ := reduceToBlocks M.edgeRev M.edgeRev_apply_apply M.edgeRev_ne
    L.length [] L le_rfl hnodL (fun d _ ↦ hmemL (M.edgeRev d))
  have hred' : Relation.ReflTransGen (ListSlideStep M.edgeRev) L
      (blocks.flatMap (blockDarts M.edgeRev)) := hred
  have hnod_bl : ([] ++ blocks.flatMap (blockDarts M.edgeRev) ++ []).Nodup := by
    simpa using (nondegSlideEquiv_of_listSlideEquiv M.isPerfectMatching_edgeRev hred' hnodL hmemL).1
  obtain ⟨ones, twos, _, hsort⟩ := sortBlocks M.edgeRev blocks [] [] hnod_bl
  have hLL' : Relation.ReflTransGen (ListSlideStep M.edgeRev) L
      (ones.flatMap (oneDarts M.edgeRev) ++ twos.flatMap (twoDarts M.edgeRev)) :=
    hred'.trans (by simpa using hsort)
  obtain ⟨hnodF, hmemF, hslide⟩ :=
    nondegSlideEquiv_of_listSlideEquiv M.isPerfectMatching_edgeRev hLL' hnodL hmemL
  let k := ones.length; let g := twos.length
  let L_fin := ones.flatMap (oneDarts M.edgeRev) ++ twos.flatMap (twoDarts M.edgeRev)
  let M_fin := RibbonGraph.mk M.D M.fintypeD M.decidableEqD L_fin.formPerm M.edgeRev
    M.isPerfectMatching_edgeRev
  have hkg : 0 < k + 2 * g := by
    have hlen : L_fin.length = 2 * (k + 2 * g) := by
      simp only [L_fin, List.length_append, oneDarts_flatMap_length, twoDarts_flatMap_length,
        k, g]; omega
    have hpos : 0 < L_fin.length := List.length_pos_iff_exists_mem.mpr ⟨d₀, hmemF d₀⟩
    omega
  have hnsi : NondegSlideIsoEquiv M (caravanMatching k g).toRibbonGraph :=
    ⟨M_fin, (ribbonGraph_eq_of_rot_eq M hrotL) ▸ hslide,
      ⟨iso_caravan_of_blocks M.isPerfectMatching_edgeRev ones twos hnodF hmemF⟩⟩
  obtain ⟨_, hVc, _, _, _, _, _, _⟩ := caravan_invariants k g hkg
  have hk_eq : k = M.faceCount - 1 := by
    have := hnsi.toSlideIsoEquiv.faceCount_eq_of_vertexCount_eq (hV.trans hVc.symm); omega
  have hg_eq : g = M.genus := by have := hnsi.toSlideIsoEquiv.genus_eq; omega
  rw [← hk_eq, ← hg_eq]; exact hnsi

/-- Every connected one-vertex ribbon graph `M` (`M.vertexCount = 1` with `Nonempty M.D`) is
edge-sliding equivalent up to isomorphism to the caravan diagram with `M.faceCount - 1`
one-humped camels and `M.genus` two-humped camels. -/
theorem oneVertex_slideIsoEquiv_caravan {M : RibbonGraph.{0}}
    (hV : M.vertexCount = 1) (hne : Nonempty M.D) :
    SlideIsoEquiv M (caravanMatching (M.faceCount - 1) M.genus).toRibbonGraph :=
  (oneVertex_nondegSlideIsoEquiv_caravan hV hne).toSlideIsoEquiv

/-- **Chmutov's Caravan Theorem (chord-diagram version)**: every chord diagram on `2 * m`
half-chords (`0 < m`) is edge-sliding equivalent up to ribbon-graph isomorphism to
`caravanMatching k g` with `k = p.toRibbonGraph.faceCount - 1` and `g = p.toRibbonGraph.genus`. -/
theorem chordDiagram_slideIsoEquiv_caravan {m : ℕ} (hm : 0 < m)
    (p : PerfectMatching (Fin (2 * m))) :
    SlideIsoEquiv p.toRibbonGraph
      (caravanMatching
        (p.toRibbonGraph.faceCount - 1) p.toRibbonGraph.genus).toRibbonGraph :=
  oneVertex_slideIsoEquiv_caravan (p.toRibbonGraph_vertexCount hm)
    ⟨cast p.toRibbonGraph_D.symm ⟨0, by omega⟩⟩

end Papers.arxiv_2307_15211
