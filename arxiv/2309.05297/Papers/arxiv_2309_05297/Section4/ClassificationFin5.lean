module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kajal Das, "On Ahn-Hendrey-Kim-Oum question
   for twin-width of graphs with 6 vertices", arXiv:2309.05297,
   https://arxiv.org/abs/2309.05297. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Classification of Simple Graphs on Three, Four, and Five Vertices

Enumerates the canonical isomorphism classes of simple graphs on `Fin 3` (`4` graphs), `Fin 4`
(`11` graphs), and `Fin 5` (`34` graphs), and proves via verified inductive extension
certificates that every simple graph on `Fin 3`, `Fin 4`, or `Fin 5` is isomorphic to one of the
canonical representatives under standard Lean axioms.

## Main declarations

- `graphOfEdges`, `adjOfEdgeList`: simple graph builder on `Fin n` from an edge list.
- `canon3`, `canon4`, `canon5`: canonical simple graphs on `Fin 3`, `Fin 4`, and `Fin 5`.
- `isPermFin`, `preservesAdjFin`, `iso_of_permCheck`: verified isomorphism certificate checker.
- `extendGraph`, `extendFin3`, `extendFin4`, `extendFin5`, `extendIsoOfRestricted`: one-vertex
  extension machinery linking restricted subgraphs on `Fin n` to `Fin (n + 1)`.
- `fin3_iso_canon3`, `fin4_iso_canon4`, `fin5_iso_canon5`: exhaustive isomorphism theorems.

## Source correspondence

- Section 4 (`arXiv:2309.05297`): inductive enumeration of `5`-vertex graphs used to classify all
  connected `6`-vertex graphs.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_05297

/-- Symmetric irreflexive boolean adjacency predicate induced by an edge list on `Fin n`. -/
def adjOfEdgeList (n : ℕ) (es : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  u != v && es.any fun e ↦ (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private lemma adjOfEdgeList_comm (n : ℕ) (es : List (Fin n × Fin n)) (u v : Fin n) :
    adjOfEdgeList n es u v = adjOfEdgeList n es v u := by
  rw [Bool.eq_iff_iff]
  simp only [adjOfEdgeList, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  rw [ne_comm]
  simp only [or_comm]

/-- Simple graph on `Fin n` induced by an undirected edge list. -/
def graphOfEdges (n : ℕ) (es : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := adjOfEdgeList n es u v = true
  symm := ⟨fun _ _ h ↦ by rwa [adjOfEdgeList_comm]⟩
  loopless := ⟨fun _ h ↦ by simp [adjOfEdgeList] at h⟩

/-- Decidable adjacency instance for `graphOfEdges n es`. -/
instance instDecidableRelGraphOfEdgesAdj (n : ℕ) (es : List (Fin n × Fin n)) :
    DecidableRel (graphOfEdges n es).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adjOfEdgeList n es u v = true))

@[simp, grind =]
theorem graphOfEdges_adj (n : ℕ) (es : List (Fin n × Fin n)) (u v : Fin n) :
    (graphOfEdges n es).Adj u v ↔ adjOfEdgeList n es u v = true :=
  Iff.rfl

/-- Canonical edge lists for the `4` isomorphism classes of simple graphs on `Fin 3`. -/
def canon3Edges (i : Fin 4) : List (Fin 3 × Fin 3) :=
  match i.1 with
  | 0 => []
  | 1 => [(0, 1)]
  | 2 => [(0, 1), (0, 2)]
  | 3 => [(0, 1), (0, 2), (1, 2)]
  | _ => []

/-- Boolean adjacency predicate for `canon3 i`. -/
def canon3Adj (i : Fin 4) (u v : Fin 3) : Bool :=
  adjOfEdgeList 3 (canon3Edges i) u v

/-- The `4` canonical simple graphs on `Fin 3`. -/
def canon3 (i : Fin 4) : SimpleGraph (Fin 3) :=
  graphOfEdges 3 (canon3Edges i)

/-- Decidable adjacency instance for `canon3 i`. -/
instance instDecidableRelCanon3Adj (i : Fin 4) : DecidableRel (canon3 i).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (canon3Adj i u v = true))

@[simp, grind =]
theorem canon3_adj (i : Fin 4) (u v : Fin 3) :
    (canon3 i).Adj u v ↔ canon3Adj i u v = true :=
  Iff.rfl

/-- Canonical edge lists for the `11` isomorphism classes of simple graphs on `Fin 4`. -/
def canon4Edges (i : Fin 11) : List (Fin 4 × Fin 4) :=
  match i.1 with
  | 0 => []
  | 1 => [(0, 1)]
  | 2 => [(0, 1), (0, 2)]
  | 3 => [(0, 1), (0, 2), (0, 3)]
  | 4 => [(0, 1), (0, 2), (1, 2)]
  | 5 => [(0, 1), (2, 3)]
  | 6 => [(0, 1), (0, 2), (1, 3)]
  | 7 => [(0, 1), (0, 2), (0, 3), (1, 2)]
  | 8 => [(0, 1), (0, 2), (1, 3), (2, 3)]
  | 9 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
  | 10 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  | _ => []

/-- Boolean adjacency predicate for `canon4 i`. -/
def canon4Adj (i : Fin 11) (u v : Fin 4) : Bool :=
  adjOfEdgeList 4 (canon4Edges i) u v

/-- The `11` canonical simple graphs on `Fin 4`. -/
def canon4 (i : Fin 11) : SimpleGraph (Fin 4) :=
  graphOfEdges 4 (canon4Edges i)

/-- Decidable adjacency instance for `canon4 i`. -/
instance instDecidableRelCanon4Adj (i : Fin 11) : DecidableRel (canon4 i).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (canon4Adj i u v = true))

@[simp, grind =]
theorem canon4_adj (i : Fin 11) (u v : Fin 4) :
    (canon4 i).Adj u v ↔ canon4Adj i u v = true :=
  Iff.rfl

/-- Canonical edge lists for the `34` isomorphism classes of simple graphs on `Fin 5`. -/
def canon5Edges (i : Fin 34) : List (Fin 5 × Fin 5) :=
  match i.1 with
  | 0 => []
  | 1 => [(0, 1)]
  | 2 => [(0, 1), (0, 2)]
  | 3 => [(0, 1), (0, 2), (0, 3)]
  | 4 => [(0, 1), (0, 2), (0, 3), (0, 4)]
  | 5 => [(0, 1), (0, 2), (1, 2)]
  | 6 => [(0, 1), (2, 3)]
  | 7 => [(0, 1), (0, 2), (1, 3)]
  | 8 => [(0, 1), (0, 2), (0, 3), (1, 2)]
  | 9 => [(0, 1), (0, 2), (3, 4)]
  | 10 => [(0, 1), (0, 2), (0, 3), (1, 4)]
  | 11 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2)]
  | 12 => [(0, 1), (0, 2), (1, 3), (2, 3)]
  | 13 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
  | 14 => [(0, 1), (0, 2), (1, 3), (2, 4)]
  | 15 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)]
  | 16 => [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4)]
  | 17 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3)]
  | 18 => [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4)]
  | 19 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
  | 20 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  | 21 => [(0, 1), (0, 2), (1, 2), (3, 4)]
  | 22 => [(0, 1), (0, 2), (0, 3), (1, 2), (3, 4)]
  | 23 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4)]
  | 24 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 3)]
  | 25 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4)]
  | 26 => [(0, 1), (0, 2), (1, 3), (2, 4), (3, 4)]
  | 27 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (3, 4)]
  | 28 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 4)]
  | 29 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)]
  | 30 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3)]
  | 31 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 4), (3, 4)]
  | 32 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)]
  | 33 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
  | _ => []

/-- Boolean adjacency predicate for `canon5 i`. -/
def canon5Adj (i : Fin 34) (u v : Fin 5) : Bool :=
  adjOfEdgeList 5 (canon5Edges i) u v

/-- The `34` canonical simple graphs on `Fin 5`. -/
def canon5 (i : Fin 34) : SimpleGraph (Fin 5) :=
  graphOfEdges 5 (canon5Edges i)

/-- Decidable adjacency instance for `canon5 i`. -/
instance instDecidableRelCanon5Adj (i : Fin 34) : DecidableRel (canon5 i).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (canon5Adj i u v = true))

@[simp, grind =]
theorem canon5_adj (i : Fin 34) (u v : Fin 5) :
    (canon5 i).Adj u v ↔ canon5Adj i u v = true :=
  Iff.rfl

/-- Boolean check that `f : Fin n → Fin n` is surjective (hence bijective). -/
def isPermFin (n : ℕ) (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun y ↦ (List.finRange n).any fun x ↦ f x == y

/-- Boolean check that `f : Fin n → Fin n` preserves adjacency on upper-triangular pairs
`i < j`. -/
def preservesAdjFin (n : ℕ) (a1 a2 : Fin n → Fin n → Bool) (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun i ↦
    (List.finRange n).all fun j ↦
      if i.1 < j.1 then a1 i j == a2 (f i) (f j) else true

/-- Decodes a base-`n` packed permutation `Fin n → Fin n` (`n > 0`). -/
def decodePerm (n : ℕ) [NeZero n] (code : ℕ) (x : Fin n) : Fin n :=
  ⟨(code / n ^ x.1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

/-- Soundness of permutation-certificate verification for `SimpleGraph (Fin n)` isomorphism. -/
theorem iso_of_permCheck {n : ℕ} (G H : SimpleGraph (Fin n))
    (a1 a2 : Fin n → Fin n → Bool)
    (hG : ∀ u v, G.Adj u v ↔ a1 u v = true)
    (hH : ∀ u v, H.Adj u v ↔ a2 u v = true)
    (f : Fin n → Fin n)
    (hperm : isPermFin n f = true)
    (hpres : preservesAdjFin n a1 a2 f = true) :
    Nonempty (G ≃g H) := by
  have hsurj : Function.Surjective f := by
    intro y
    have hy := List.all_eq_true.mp hperm y (List.mem_finRange y)
    obtain ⟨x, _, hxy⟩ := List.any_eq_true.mp hy
    exact ⟨x, beq_iff_eq.mp hxy⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩
  have hlt : ∀ u v : Fin n, u.1 < v.1 → a1 u v = a2 (f u) (f v) := by
    intro u v huv
    have hu := List.all_eq_true.mp hpres u (List.mem_finRange u)
    have hv := List.all_eq_true.mp hu v (List.mem_finRange v)
    simpa [huv] using hv
  let e : Fin n ≃ Fin n := Equiv.ofBijective f hbij
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  rcases Nat.lt_trichotomy u.1 v.1 with huv | heq | hvu
  · have hf : e u = f u ∧ e v = f v := ⟨rfl, rfl⟩
    rw [hf.1, hf.2, hG, hH, hlt u v huv]
  · have huv_eq : u = v := Fin.ext heq
    subst huv_eq
    simp
  · have hf : e u = f u ∧ e v = f v := ⟨rfl, rfl⟩
    rw [G.adj_comm, H.adj_comm, hf.1, hf.2, hG, hH, hlt v u hvu]

/-- Packs a boolean tuple `Fin n → Bool` into a natural number bitmask `< 2 ^ n`. -/
def bitsToNat : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, p => (if p 0 then 1 else 0) + 2 * bitsToNat (fun i ↦ p i.succ)

theorem bitsToNat_lt : ∀ {n : ℕ} (p : Fin n → Bool), bitsToNat p < 2 ^ n
  | 0, _ => by simp [bitsToNat]
  | n + 1, p => by
    have ih := bitsToNat_lt (fun i : Fin n ↦ p i.succ)
    simp only [bitsToNat, Nat.pow_succ]
    split_ifs <;> omega

theorem bitsToNat_testBit :
    ∀ {n : ℕ} (p : Fin n → Bool) (i : Fin n), (bitsToNat p).testBit i.1 = p i
  | 0, _, i => Fin.elim0 i
  | n + 1, p, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [bitsToNat, Fin.val_zero, Nat.testBit_zero]
      cases p 0 <;> simp
    · intro j
      have ih := bitsToNat_testBit (fun k : Fin n ↦ p k.succ) j
      simp only [bitsToNat, Fin.val_succ, Nat.testBit_succ]
      cases hp : p 0
      · simpa [hp] using ih
      · have hdiv : (1 + 2 * bitsToNat fun k ↦ p k.succ) / 2 = bitsToNat fun k ↦ p k.succ := by
          omega
        simpa [hp, hdiv] using ih

private def extendLastFun {n : ℕ} (f : Fin n → Fin n) (x : Fin (n + 1)) : Fin (n + 1) :=
  if h : x.1 < n then (f ⟨x.1, h⟩).castSucc else Fin.last n

@[simp]
private lemma extendLastFun_castSucc {n : ℕ} (f : Fin n → Fin n) (i : Fin n) :
    extendLastFun f i.castSucc = (f i).castSucc := by
  simp [extendLastFun, i.isLt]

@[simp]
private lemma extendLastFun_last {n : ℕ} (f : Fin n → Fin n) :
    extendLastFun f (Fin.last n) = Fin.last n := by
  simp [extendLastFun]

private def extendLastEquiv {n : ℕ} (σ : Fin n ≃ Fin n) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := extendLastFun σ
  invFun := extendLastFun σ.symm
  left_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp
  right_inv x := by
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro i; simp

@[simp]
private lemma extendLastEquiv_castSucc {n : ℕ} (σ : Fin n ≃ Fin n) (i : Fin n) :
    extendLastEquiv σ i.castSucc = (σ i).castSucc :=
  extendLastFun_castSucc σ i

@[simp]
private lemma extendLastEquiv_last {n : ℕ} (σ : Fin n ≃ Fin n) :
    extendLastEquiv σ (Fin.last n) = Fin.last n :=
  extendLastFun_last σ

/-- Boolean adjacency predicate for extending `a : Fin n → Fin n → Bool` by vertex `n`
whose neighborhood in `Fin n` is encoded by `mask`. -/
def extendAdj (n : ℕ) (a : Fin n → Fin n → Bool) (mask : ℕ) (u v : Fin (n + 1)) : Bool :=
  if hu : u.1 < n then
    if hv : v.1 < n then a ⟨u.1, hu⟩ ⟨v.1, hv⟩
    else mask.testBit u.1
  else
    if _hv : v.1 < n then mask.testBit v.1
    else false

/-- One-vertex extension of a simple graph `H` on `Fin n` to `Fin (n + 1)`, connecting vertex
`Fin.last n` to those `i : Fin n` with `mask.testBit i.1 = true`. -/
def extendGraph {n : ℕ} (H : SimpleGraph (Fin n)) (mask : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj u v :=
    if hu : u.1 < n then
      if hv : v.1 < n then H.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
      else mask.testBit u.1 = true
    else
      if _hv : v.1 < n then mask.testBit v.1 = true
      else False
  symm := ⟨fun u v h ↦ by
    by_cases hu : u.1 < n <;> by_cases hv : v.1 < n <;> simp only [hu, hv, ↓reduceDIte] at h ⊢
    · exact (H.adj_comm _ _).mp h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h ↦ by
    by_cases hu : u.1 < n <;> simp only [hu, ↓reduceDIte] at h
    exact H.loopless.irrefl _ h⟩

@[simp]
theorem extendGraph_adj_castSucc_castSucc {n : ℕ} (H : SimpleGraph (Fin n)) (mask : ℕ)
    (i j : Fin n) :
    (extendGraph H mask).Adj i.castSucc j.castSucc ↔ H.Adj i j := by
  simp [extendGraph, i.isLt, j.isLt]

@[simp]
theorem extendGraph_adj_castSucc_last {n : ℕ} (H : SimpleGraph (Fin n)) (mask : ℕ)
    (i : Fin n) :
    (extendGraph H mask).Adj i.castSucc (Fin.last n) ↔ mask.testBit i.1 = true := by
  simp [extendGraph, i.isLt]

@[simp]
theorem extendGraph_adj_last_castSucc {n : ℕ} (H : SimpleGraph (Fin n)) (mask : ℕ)
    (j : Fin n) :
    (extendGraph H mask).Adj (Fin.last n) j.castSucc ↔ mask.testBit j.1 = true := by
  simp [extendGraph, j.isLt]

theorem extendGraph_adj_last_last {n : ℕ} (H : SimpleGraph (Fin n)) (mask : ℕ) :
    ¬ (extendGraph H mask).Adj (Fin.last n) (Fin.last n) := by
  simp [extendGraph]

/-- Adjacency bridge for `extendGraph` relative to a boolean adjacency predicate `a`. -/
theorem extendGraph_adj_of {n : ℕ} {H : SimpleGraph (Fin n)} {a : Fin n → Fin n → Bool}
    (hH : ∀ u v, H.Adj u v ↔ a u v = true) (mask : ℕ) (u v : Fin (n + 1)) :
    (extendGraph H mask).Adj u v ↔ extendAdj n a mask u v = true := by
  by_cases hu : u.1 < n <;> by_cases hv : v.1 < n <;>
    simp [extendGraph, extendAdj, hu, hv, hH]

/-- Specialization of `extendGraph` from `Fin 3` to `Fin 4`. -/
def extendFin3 (H : SimpleGraph (Fin 3)) (mask : Fin 8) : SimpleGraph (Fin 4) :=
  extendGraph H mask.1

/-- Specialization of `extendGraph` from `Fin 4` to `Fin 5`. -/
def extendFin4 (H : SimpleGraph (Fin 4)) (mask : Fin 16) : SimpleGraph (Fin 5) :=
  extendGraph H mask.1

/-- Specialization of `extendGraph` from `Fin 5` to `Fin 6`. -/
def extendFin5 (H : SimpleGraph (Fin 5)) (mask : Fin 32) : SimpleGraph (Fin 6) :=
  extendGraph H mask.1

theorem extendFin3_adj_of {H : SimpleGraph (Fin 3)} {a : Fin 3 → Fin 3 → Bool}
    (hH : ∀ u v, H.Adj u v ↔ a u v = true) (mask : Fin 8) (u v : Fin 4) :
    (extendFin3 H mask).Adj u v ↔ extendAdj 3 a mask.1 u v = true :=
  extendGraph_adj_of hH mask.1 u v

theorem extendFin4_adj_of {H : SimpleGraph (Fin 4)} {a : Fin 4 → Fin 4 → Bool}
    (hH : ∀ u v, H.Adj u v ↔ a u v = true) (mask : Fin 16) (u v : Fin 5) :
    (extendFin4 H mask).Adj u v ↔ extendAdj 4 a mask.1 u v = true :=
  extendGraph_adj_of hH mask.1 u v

theorem extendFin5_adj_of {H : SimpleGraph (Fin 5)} {a : Fin 5 → Fin 5 → Bool}
    (hH : ∀ u v, H.Adj u v ↔ a u v = true) (mask : Fin 32) (u v : Fin 6) :
    (extendFin5 H mask).Adj u v ↔ extendAdj 5 a mask.1 u v = true :=
  extendGraph_adj_of hH mask.1 u v

/-- Extends an isomorphism `e : G.comap Fin.castSucc ≃g H` to an isomorphism from `G` to
`extendGraph H mask.1` for an explicit bitmask `mask : Fin (2 ^ n)`. -/
theorem extendIsoOfRestricted {n : ℕ} {G : SimpleGraph (Fin (n + 1))} {H : SimpleGraph (Fin n)}
    (e : G.comap Fin.castSucc ≃g H) :
    ∃ mask : Fin (2 ^ n), Nonempty (G ≃g extendGraph H mask.1) := by
  classical
  let p : Fin n → Bool := fun i ↦ decide (G.Adj (Fin.last n) (Fin.castSucc (e.symm i)))
  let mask : Fin (2 ^ n) := ⟨bitsToNat p, bitsToNat_lt p⟩
  refine ⟨mask, ⟨{ toEquiv := extendLastEquiv e.toEquiv, map_rel_iff' := ?_ }⟩⟩
  intro u v
  refine Fin.lastCases ?_ (fun i ↦ ?_) u
  · refine Fin.lastCases ?_ (fun j ↦ ?_) v
    · simp [SimpleGraph.irrefl]
    · simp only [extendLastEquiv_last, extendLastEquiv_castSucc, extendGraph_adj_last_castSucc]
      change (bitsToNat p).testBit (e j).1 = true ↔ G.Adj (Fin.last n) j.castSucc
      rw [bitsToNat_testBit]
      simp [p]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) v
    · simp only [extendLastEquiv_last, extendLastEquiv_castSucc, extendGraph_adj_castSucc_last]
      change (bitsToNat p).testBit (e i).1 = true ↔ G.Adj i.castSucc (Fin.last n)
      rw [bitsToNat_testBit]
      simp [p, G.adj_comm]
    · simp only [extendLastEquiv_castSucc, extendGraph_adj_castSucc_castSucc]
      exact e.map_adj_iff

/-- Specialization of `extendIsoOfRestricted` from `Fin 5` to `Fin 6`. -/
theorem extendFin5_iso_of_restricted {G : SimpleGraph (Fin 6)} {H : SimpleGraph (Fin 5)}
    (e : G.comap Fin.castSucc ≃g H) :
    ∃ mask : Fin 32, Nonempty (G ≃g extendFin5 H mask) :=
  extendIsoOfRestricted e

/-- Boolean adjacency predicate on `Fin 3` encoded by a `3`-bit mask `mask : Fin 8`. -/
def adjOfBitmask3 (mask : Fin 8) (u v : Fin 3) : Bool :=
  if (u.1 == 0 && v.1 == 1) || (u.1 == 1 && v.1 == 0) then mask.1.testBit 0
  else if (u.1 == 0 && v.1 == 2) || (u.1 == 2 && v.1 == 0) then mask.1.testBit 1
  else if (u.1 == 1 && v.1 == 2) || (u.1 == 2 && v.1 == 1) then mask.1.testBit 2
  else false

private lemma adjOfBitmask3_comm (mask : Fin 8) (u v : Fin 3) :
    adjOfBitmask3 mask u v = adjOfBitmask3 mask v u := by
  fin_cases u <;> fin_cases v <;> simp [adjOfBitmask3]

/-- Simple graph on `Fin 3` determined by edge bitmask `mask : Fin 8`. -/
def graphOfBitmask3 (mask : Fin 8) : SimpleGraph (Fin 3) where
  Adj u v := adjOfBitmask3 mask u v = true
  symm := ⟨fun _ _ h ↦ by rwa [adjOfBitmask3_comm]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [adjOfBitmask3] at h⟩

private def cert0to3 : List ℕ :=
  [84, 85, 61, 86, 45, 78, 30, 87]

private def checkExt3 (mask : Fin 8) : Bool :=
  let entry := cert0to3.getD mask.1 0
  let j : Fin 4 := ⟨entry % 4, Nat.mod_lt _ (by decide)⟩
  let f := decodePerm 3 (entry / 4)
  isPermFin 3 f && preservesAdjFin 3 (adjOfBitmask3 mask) (canon3Adj j) f

private lemma checkExt3_sound (mask : Fin 8) (h : checkExt3 mask = true) :
    ∃ i : Fin 4, Nonempty (graphOfBitmask3 mask ≃g canon3 i) := by
  simp only [checkExt3, Bool.and_eq_true] at h
  let entry := cert0to3.getD mask.1 0
  let j : Fin 4 := ⟨entry % 4, Nat.mod_lt _ (by decide)⟩
  refine ⟨j, iso_of_permCheck (graphOfBitmask3 mask) (canon3 j)
    (adjOfBitmask3 mask) (canon3Adj j) (fun _ _ ↦ Iff.rfl) (canon3_adj j)
    (decodePerm 3 (entry / 4)) h.1 h.2⟩

/-- Every simple graph on `Fin 3` is isomorphic to one of the `4` canonical representatives. -/
theorem fin3_iso_canon3 (G : SimpleGraph (Fin 3)) :
    ∃ i : Fin 4, Nonempty (G ≃g canon3 i) := by
  classical
  let p : Fin 3 → Bool := fun k ↦
    if k.1 = 0 then decide (G.Adj 0 1)
    else if k.1 = 1 then decide (G.Adj 0 2)
    else decide (G.Adj 1 2)
  let m : Fin 8 := ⟨bitsToNat p, bitsToNat_lt p⟩
  have hb0 : m.1.testBit 0 = decide (G.Adj 0 1) := by
    simpa [m, p] using bitsToNat_testBit p 0
  have hb1 : m.1.testBit 1 = decide (G.Adj 0 2) := by
    simpa [m, p] using bitsToNat_testBit p 1
  have hb2 : m.1.testBit 2 = decide (G.Adj 1 2) := by
    simpa [m, p] using bitsToNat_testBit p 2
  have hEq : G = graphOfBitmask3 m := by
    ext u v
    fin_cases u <;> fin_cases v
    · simp [graphOfBitmask3, adjOfBitmask3]
    · simp [graphOfBitmask3, adjOfBitmask3, hb0]
    · simp [graphOfBitmask3, adjOfBitmask3, hb1]
    · rw [G.adj_comm]; simp [graphOfBitmask3, adjOfBitmask3, hb0]
    · simp [graphOfBitmask3, adjOfBitmask3]
    · simp [graphOfBitmask3, adjOfBitmask3, hb2]
    · rw [G.adj_comm]; simp [graphOfBitmask3, adjOfBitmask3, hb1]
    · rw [G.adj_comm]; simp [graphOfBitmask3, adjOfBitmask3, hb2]
    · simp [graphOfBitmask3, adjOfBitmask3]
  have hcheck : ∀ mask : Fin 8, checkExt3 mask = true := by decide
  rw [hEq]
  exact checkExt3_sound m (hcheck m)

private def cert3to4Row (i : Fin 4) : List ℕ :=
  match i.1 with
  | 0 => [2508, 1321, 1255, 629, 859, 497, 431, 630]
  | 1 => [2509, 1982, 1949, 1984, 2513, 1326, 1260, 634]
  | 2 => [2510, 2511, 2514, 1987, 2382, 1723, 2516, 1329]
  | 3 => [2512, 2515, 2482, 2517, 2218, 2385, 2319, 2518]
  | _ => []

private def checkExt4 (i : Fin 4) (mask : Fin 8) : Bool :=
  let entry := (cert3to4Row i).getD mask.1 0
  let j : Fin 11 := ⟨entry % 11, Nat.mod_lt _ (by decide)⟩
  let f := decodePerm 4 (entry / 11)
  isPermFin 4 f && preservesAdjFin 4 (extendAdj 3 (canon3Adj i) mask.1) (canon4Adj j) f

private lemma checkExt4_sound (i : Fin 4) (mask : Fin 8) (h : checkExt4 i mask = true) :
    ∃ j : Fin 11, Nonempty (extendFin3 (canon3 i) mask ≃g canon4 j) := by
  simp only [checkExt4, Bool.and_eq_true] at h
  let entry := (cert3to4Row i).getD mask.1 0
  let j : Fin 11 := ⟨entry % 11, Nat.mod_lt _ (by decide)⟩
  refine ⟨j, iso_of_permCheck (extendFin3 (canon3 i) mask) (canon4 j)
    (extendAdj 3 (canon3Adj i) mask.1) (canon4Adj j)
    (extendFin3_adj_of (canon3_adj i) mask) (canon4_adj j)
    (decodePerm 4 (entry / 11)) h.1 h.2⟩

/-- Every simple graph on `Fin 4` is isomorphic to one of the `11` canonical representatives. -/
theorem fin4_iso_canon4 (G : SimpleGraph (Fin 4)) :
    ∃ i : Fin 11, Nonempty (G ≃g canon4 i) := by
  obtain ⟨i, ⟨e3⟩⟩ := fin3_iso_canon3 (G.comap Fin.castSucc)
  obtain ⟨mask, ⟨e4⟩⟩ := extendIsoOfRestricted e3
  have hcheck : ∀ i : Fin 4, ∀ mask : Fin 8, checkExt4 i mask = true := by decide
  obtain ⟨j, ⟨ej⟩⟩ := checkExt4_sound i mask (hcheck i mask)
  exact ⟨j, ⟨ej.comp e4⟩⟩

private def cert4to5Row (i : Fin 11) : List ℕ :=
  match i.1 with
  | 0 => [99620, 41141, 40869, 19926, 38829, 19246, 18974, 19927, 25229, 12446, 12174, 16527, 10134,
    15167, 14759, 19928]
  | 1 => [99621, 62222, 62086, 62225, 82626, 41147, 40875, 19932, 75826, 37747, 37475, 16532, 10141,
    15174, 14766, 19935]
  | 2 => [99622, 82623, 82627, 62228, 81947, 60868, 82632, 41153, 99629, 41150, 62098, 41155, 60058,
    40475, 14772, 19941]
  | 3 => [99623, 99624, 99630, 62231, 98950, 60871, 99636, 41157, 92150, 50671, 96236, 37757, 94876,
    36397, 99638, 41159]
  | 4 => [99625, 82628, 82492, 82633, 81132, 81953, 81681, 82640, 99641, 82642, 82506, 62243, 81146,
    60883, 60475, 19948]
  | 5 => [99626, 62229, 62093, 62241, 47541, 19258, 18986, 19946, 44141, 12458, 12186, 16546, 47553,
    10154, 10018, 19949]
  | 6 => [99627, 82630, 75694, 62235, 99634, 60882, 58700, 41163, 96098, 62236, 50274, 37491, 99646,
    40487, 33279, 19952]
  | 7 => [99628, 99631, 99635, 82637, 98955, 81957, 81691, 82644, 99642, 99645, 99647, 62248, 98967,
    60888, 81697, 41170]
  | 8 => [99632, 82636, 75700, 62247, 72980, 60887, 75702, 41169, 65772, 82638, 50279, 37497, 47559,
    34777, 24305, 19955]
  | 9 => [99633, 99637, 99501, 99639, 99643, 99648, 99512, 82650, 96243, 96248, 96112, 75850, 99649,
    99651, 99515, 62252]
  | 10 => [99640, 99644, 99508, 99650, 98148, 98970, 98698, 99652, 87948, 92170, 91898, 96252,
    89858, 94892, 94484, 99653]
  | _ => []

private def checkExt5 (i : Fin 11) (mask : Fin 16) : Bool :=
  let entry := (cert4to5Row i).getD mask.1 0
  let j : Fin 34 := ⟨entry % 34, Nat.mod_lt _ (by decide)⟩
  let f := decodePerm 5 (entry / 34)
  isPermFin 5 f && preservesAdjFin 5 (extendAdj 4 (canon4Adj i) mask.1) (canon5Adj j) f

private lemma checkExt5_sound (i : Fin 11) (mask : Fin 16) (h : checkExt5 i mask = true) :
    ∃ j : Fin 34, Nonempty (extendFin4 (canon4 i) mask ≃g canon5 j) := by
  simp only [checkExt5, Bool.and_eq_true] at h
  let entry := (cert4to5Row i).getD mask.1 0
  let j : Fin 34 := ⟨entry % 34, Nat.mod_lt _ (by decide)⟩
  refine ⟨j, iso_of_permCheck (extendFin4 (canon4 i) mask) (canon5 j)
    (extendAdj 4 (canon4Adj i) mask.1) (canon5Adj j)
    (extendFin4_adj_of (canon4_adj i) mask) (canon5_adj j)
    (decodePerm 5 (entry / 34)) h.1 h.2⟩

/-- Every simple graph on `Fin 5` is isomorphic to one of the `34` canonical representatives. -/
theorem fin5_iso_canon5 (G : SimpleGraph (Fin 5)) :
    ∃ i : Fin 34, Nonempty (G ≃g canon5 i) := by
  obtain ⟨i, ⟨e4⟩⟩ := fin4_iso_canon4 (G.comap Fin.castSucc)
  obtain ⟨mask, ⟨e5⟩⟩ := extendIsoOfRestricted e4
  have hcheck : ∀ i : Fin 11, ∀ mask : Fin 16, checkExt5 i mask = true := by decide
  obtain ⟨j, ⟨ej⟩⟩ := checkExt5_sound i mask (hcheck i mask)
  exact ⟨j, ⟨ej.comp e5⟩⟩

end Papers.arxiv_2309_05297
