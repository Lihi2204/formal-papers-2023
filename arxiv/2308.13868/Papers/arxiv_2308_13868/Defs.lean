module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suresh Manjanath Hegde, Shashanka
   Kulamarva, "A Graph-Theoretic Model for a Generic Three-Jug Puzzle", arXiv:2308.13868 (v4),
   https://arxiv.org/abs/2308.13868. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Generic Three-Jug Puzzle and Graph Model Definitions

This module defines the core objects of Hegde and Kulamarva (`arXiv:2308.13868v4`, Sections 1--2):

1. **Jugs, admissible quadruples, and vertices**: `Jug`, `JugQuadruple`,
   `JugQuadruple.IsAdmissible`, and finite coordinate vertices `GridVertex b c` representing
   integer pairs `(i, j)` with `0 ≤ i ≤ b` and `0 ≤ j ≤ c`.
2. **The independent directed graph model `G_Q`** (`jugGraph Q` on `GridVertex Q.b Q.c`):
   directed edges between distinct feasible vertices under the three pour-target rules of
   Section 2, evaluated in `ℤ` to match integer subtraction faithfully, with decidable adjacency
   and looplessness (`jugGraph_isLoopless`).
3. **Wine distributions, measurable pours, and puzzles**: `JugVolumes`,
   `JugQuadruple.IsDistribution`, operational pouring `pourStep`, the measurable-pour relation
   `IsMeasurablePour` (together with its declarative characterization
   `isMeasurablePour_iff_declarative`), `pourDigraph`, and `ThreeJugPuzzle`.

## Main declarations

- `Papers.arxiv_2308_13868.Jug`, `Papers.arxiv_2308_13868.JugQuadruple`,
  `Papers.arxiv_2308_13868.JugQuadruple.IsAdmissible`
- `Papers.arxiv_2308_13868.GridVertex`, `Papers.arxiv_2308_13868.allGridVertices`,
  `Papers.arxiv_2308_13868.jugGraph`, `Papers.arxiv_2308_13868.jugGraph_isLoopless`
- `Papers.arxiv_2308_13868.JugVolumes`, `Papers.arxiv_2308_13868.JugQuadruple.IsDistribution`,
  `Papers.arxiv_2308_13868.pourStep`, `Papers.arxiv_2308_13868.IsMeasurablePour`,
  `Papers.arxiv_2308_13868.pourDigraph`, `Papers.arxiv_2308_13868.ThreeJugPuzzle`

## Source correspondence

- `ThreeJug.tex` (`arXiv:2308.13868v4`):
  - Section 1 (Definition 1.2 of *measurable pour* and Puzzle 1.3 *Generic Three-Jug Puzzle*):
    `Jug`, `JugVolumes`, `pourStep`, `IsMeasurablePour`, `ThreeJugPuzzle`,
    `ThreeJugPuzzle.IsGeneric`.
  - Section 2 (Definition 2.1, ordered quadruple `Q = (a, b, c, d)` and graph `G_Q`):
    `JugQuadruple`, `JugQuadruple.IsAdmissible`, `GridVertex`, `jugGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2308_13868

/-! ### 1. Jugs and Quadruples -/

/-- The three jugs `A`, `B`, and `C` of the three-jug puzzle. -/
inductive Jug : Type
  | A
  | B
  | C
  deriving DecidableEq, Repr

/-- Equivalence between `Jug` and `Fin 3`. -/
def Jug.equivFinThree : Jug ≃ Fin 3 where
  toFun
    | .A => 0
    | .B => 1
    | .C => 2
  invFun
    | 0 => .A
    | 1 => .B
    | 2 => .C
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype Jug := Fintype.ofEquiv (Fin 3) Jug.equivFinThree.symm

/-- Case analysis principle for `Jug`. -/
theorem Jug.cases_eq (X : Jug) : X = .A ∨ X = .B ∨ X = .C := by
  cases X <;> simp

/-- An ordered quadruple `Q = (a, b, c, d)` of jug capacities and total wine volume. -/
@[ext]
structure JugQuadruple : Type where
  /-- Capacity of jug `A`. -/
  a : ℕ
  /-- Capacity of jug `B`. -/
  b : ℕ
  /-- Capacity of jug `C`. -/
  c : ℕ
  /-- Total volume of wine `d`. -/
  d : ℕ
  deriving DecidableEq, Repr

namespace JugQuadruple

/-- The capacity of jug `X` under the quadruple `Q`. -/
def capacity (Q : JugQuadruple) : Jug → ℕ
  | .A => Q.a
  | .B => Q.b
  | .C => Q.c

/-- Definitional unfolding of `JugQuadruple.capacity`. -/
lemma capacity_def (Q : JugQuadruple) (X : Jug) :
    Q.capacity X = match X with | .A => Q.a | .B => Q.b | .C => Q.c := rfl

@[simp] theorem capacity_A (Q : JugQuadruple) : Q.capacity .A = Q.a := rfl
@[simp] theorem capacity_B (Q : JugQuadruple) : Q.capacity .B = Q.b := rfl
@[simp] theorem capacity_C (Q : JugQuadruple) : Q.capacity .C = Q.c := rfl

/-- Admissibility of an ordered quadruple `Q = (a, b, c, d)` for the graph model (`0 < c < b < a`,
`d = 2k` for a positive integer `k`, and `d / 2 ≤ b`). -/
def IsAdmissible (Q : JugQuadruple) : Prop :=
  0 < Q.c ∧ Q.c < Q.b ∧ Q.b < Q.a ∧ Even Q.d ∧ 0 < Q.d ∧ Q.d / 2 ≤ Q.b

/-- Definitional unfolding of `JugQuadruple.IsAdmissible`. -/
lemma isAdmissible_def (Q : JugQuadruple) :
    Q.IsAdmissible = (0 < Q.c ∧ Q.c < Q.b ∧ Q.b < Q.a ∧ Even Q.d ∧ 0 < Q.d ∧ Q.d / 2 ≤ Q.b) :=
  rfl

/-- Characterization of `JugQuadruple.IsAdmissible`. -/
@[simp, grind =] theorem isAdmissible_iff {Q : JugQuadruple} :
    Q.IsAdmissible ↔ 0 < Q.c ∧ Q.c < Q.b ∧ Q.b < Q.a ∧ Even Q.d ∧ 0 < Q.d ∧ Q.d / 2 ≤ Q.b :=
  .rfl

theorem IsAdmissible.c_pos {Q : JugQuadruple} (h : Q.IsAdmissible) : 0 < Q.c := h.1
theorem IsAdmissible.c_lt_b {Q : JugQuadruple} (h : Q.IsAdmissible) : Q.c < Q.b := h.2.1
theorem IsAdmissible.b_lt_a {Q : JugQuadruple} (h : Q.IsAdmissible) : Q.b < Q.a := h.2.2.1
theorem IsAdmissible.even_d {Q : JugQuadruple} (h : Q.IsAdmissible) : Even Q.d := h.2.2.2.1
theorem IsAdmissible.d_pos {Q : JugQuadruple} (h : Q.IsAdmissible) : 0 < Q.d := h.2.2.2.2.1
theorem IsAdmissible.half_le_b {Q : JugQuadruple} (h : Q.IsAdmissible) : Q.d / 2 ≤ Q.b :=
  h.2.2.2.2.2

/-- In an admissible quadruple, `2 * (Q.d / 2) = Q.d`. -/
theorem IsAdmissible.two_mul_half {Q : JugQuadruple} (h : Q.IsAdmissible) :
    2 * (Q.d / 2) = Q.d := by
  obtain ⟨k, hk⟩ := h.even_d
  omega

/-- In an admissible quadruple, `0 < Q.d / 2`. -/
theorem IsAdmissible.half_pos {Q : JugQuadruple} (h : Q.IsAdmissible) : 0 < Q.d / 2 := by
  have := h.d_pos
  have := h.two_mul_half
  omega

/-- In an admissible quadruple, `Q.d / 2 < Q.a`. -/
theorem IsAdmissible.half_lt_a {Q : JugQuadruple} (h : Q.IsAdmissible) : Q.d / 2 < Q.a :=
  lt_of_le_of_lt h.half_le_b h.b_lt_a

end JugQuadruple

/-! ### 2. Grid Vertices and the Directed Graph Model `G_Q` -/

/-- A vertex `(i, j)` of the model graph `G_Q` with `0 ≤ i ≤ b` and `0 ≤ j ≤ c`. -/
@[ext]
structure GridVertex (b c : ℕ) : Type where
  /-- Coordinate representing volume in jug `B`, bounded by `b`. -/
  iFin : Fin (b + 1)
  /-- Coordinate representing volume in jug `C`, bounded by `c`. -/
  jFin : Fin (c + 1)
  deriving DecidableEq, Repr

namespace GridVertex

/-- The `ℕ`-valued volume in jug `B` represented by `v`. -/
def bVol {b c : ℕ} (v : GridVertex b c) : ℕ := v.iFin.val

/-- The `ℕ`-valued volume in jug `C` represented by `v`. -/
def cVol {b c : ℕ} (v : GridVertex b c) : ℕ := v.jFin.val

/-- Definitional unfolding of `GridVertex.bVol`. -/
lemma bVol_def {b c : ℕ} (v : GridVertex b c) : v.bVol = v.iFin.val := rfl

/-- Definitional unfolding of `GridVertex.cVol`. -/
lemma cVol_def {b c : ℕ} (v : GridVertex b c) : v.cVol = v.jFin.val := rfl

/-- Construct a `GridVertex b c` from bounded natural numbers `i ≤ b` and `j ≤ c`. -/
def mkNat {b c : ℕ} (i j : ℕ) (hi : i ≤ b) (hj : j ≤ c) : GridVertex b c :=
  ⟨⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩⟩

/-- Definitional unfolding of `GridVertex.mkNat`. -/
lemma mkNat_def {b c : ℕ} (i j : ℕ) (hi : i ≤ b) (hj : j ≤ c) :
    mkNat i j hi hj = ⟨⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩⟩ := rfl

@[simp] theorem bVol_mkNat {b c : ℕ} (i j : ℕ) (hi : i ≤ b) (hj : j ≤ c) :
    (mkNat i j hi hj).bVol = i := rfl

@[simp] theorem cVol_mkNat {b c : ℕ} (i j : ℕ) (hi : i ≤ b) (hj : j ≤ c) :
    (mkNat i j hi hj).cVol = j := rfl

theorem bVol_le {b c : ℕ} (v : GridVertex b c) : v.bVol ≤ b :=
  Nat.lt_succ_iff.mp v.iFin.isLt

theorem cVol_le {b c : ℕ} (v : GridVertex b c) : v.cVol ≤ c :=
  Nat.lt_succ_iff.mp v.jFin.isLt

/-- Two `GridVertex b c` values are equal if and only if their `bVol` and `cVol` coordinates
agree. -/
theorem ext_vols {b c : ℕ} {u v : GridVertex b c} (hi : u.bVol = v.bVol) (hj : u.cVol = v.cVol) :
    u = v := by
  ext <;> assumption

/-- Characterization of equality of `GridVertex b c` in terms of `bVol` and `cVol`. -/
theorem eq_iff_vols {b c : ℕ} {u v : GridVertex b c} :
    u = v ↔ u.bVol = v.bVol ∧ u.cVol = v.cVol :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hi, hj⟩ ↦ ext_vols hi hj⟩

/-- Equivalence between `GridVertex b c` and `Fin (b + 1) × Fin (c + 1)`. -/
def equivFinProd (b c : ℕ) : GridVertex b c ≃ Fin (b + 1) × Fin (c + 1) where
  toFun v := (v.iFin, v.jFin)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (b c : ℕ) : Fintype (GridVertex b c) :=
  Fintype.ofEquiv (Fin (b + 1) × Fin (c + 1)) (equivFinProd b c).symm

/-- The vertex set of `G_Q` has cardinality `(b + 1) * (c + 1)`. -/
theorem card_eq (b c : ℕ) : Fintype.card (GridVertex b c) = (b + 1) * (c + 1) := by
  rw [Fintype.card_congr (equivFinProd b c), Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end GridVertex

/-- Explicit duplicate-free enumeration of all vertices in `GridVertex b c`. -/
def allGridVertices (b c : ℕ) : List (GridVertex b c) :=
  (List.finRange (b + 1)).flatMap fun i ↦
    (List.finRange (c + 1)).map fun j ↦ ⟨i, j⟩

/-- Definitional unfolding of `allGridVertices`. -/
lemma allGridVertices_def (b c : ℕ) :
    allGridVertices b c =
      (List.finRange (b + 1)).flatMap fun i ↦
        (List.finRange (c + 1)).map fun j ↦ ⟨i, j⟩ := rfl

/-- Every vertex `v : GridVertex b c` belongs to `allGridVertices b c`. -/
@[simp] theorem mem_allGridVertices {b c : ℕ} (v : GridVertex b c) :
    v ∈ allGridVertices b c := by
  rw [allGridVertices_def, List.mem_flatMap]
  exact ⟨v.iFin, List.mem_finRange v.iFin, List.mem_map.mpr ⟨v.jFin, List.mem_finRange v.jFin, rfl⟩⟩

/-- `allGridVertices b c` contains no duplicate vertices. -/
theorem nodup_allGridVertices (b c : ℕ) : (allGridVertices b c).Nodup := by
  rw [allGridVertices_def, List.nodup_flatMap]
  refine ⟨fun i _ ↦ (List.nodup_finRange (c + 1)).map fun j₁ j₂ h ↦ by injection h, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro a b' ha hb' hab v hv₁ hv₂
  simp only [List.mem_map] at hv₁ hv₂
  obtain ⟨j₁, _, rfl⟩ := hv₁
  obtain ⟨j₂, _, h2⟩ := hv₂
  have hi := congrArg (fun x : GridVertex b c ↦ x.iFin.val) h2
  simp only [List.getElem_finRange, Fin.val_cast] at hi
  omega

/-- The length of `allGridVertices b c` is `(b + 1) * (c + 1)`. -/
theorem length_allGridVertices (b c : ℕ) : (allGridVertices b c).length = (b + 1) * (c + 1) := by
  rw [allGridVertices_def, List.length_flatMap]
  simp [List.length_finRange]

/-- A vertex `(i, j)` of `GridVertex Q.b Q.c` is feasible for total volume `Q.d` and jug `A`
capacity `Q.a` if `0 ≤ d - i - j ≤ a`. -/
def JugQuadruple.IsFeasibleVertex (Q : JugQuadruple) (u : GridVertex Q.b Q.c) : Prop :=
  0 ≤ (Q.d : ℤ) - u.bVol - u.cVol ∧ (Q.d : ℤ) - u.bVol - u.cVol ≤ Q.a

/-- Definitional unfolding of `JugQuadruple.IsFeasibleVertex`. -/
lemma JugQuadruple.isFeasibleVertex_def (Q : JugQuadruple) (u : GridVertex Q.b Q.c) :
    Q.IsFeasibleVertex u = (0 ≤ (Q.d : ℤ) - u.bVol - u.cVol ∧ (Q.d : ℤ) - u.bVol - u.cVol ≤ Q.a) :=
  rfl

/-- Natural-number characterization of `JugQuadruple.IsFeasibleVertex`. -/
@[simp, grind =] theorem JugQuadruple.isFeasibleVertex_iff_nat {Q : JugQuadruple}
    {u : GridVertex Q.b Q.c} :
    Q.IsFeasibleVertex u ↔ u.bVol + u.cVol ≤ Q.d ∧ Q.d ≤ Q.a + u.bVol + u.cVol := by
  rw [isFeasibleVertex_def]
  omega

instance (Q : JugQuadruple) : DecidablePred Q.IsFeasibleVertex :=
  fun u ↦ decidable_of_iff (u.bVol + u.cVol ≤ Q.d ∧ Q.d ≤ Q.a + u.bVol + u.cVol)
    Q.isFeasibleVertex_iff_nat.symm

/-- Adjacency predicate of the directed graph `G_Q` from Section 2 (Definition 2.1).
There is a directed edge from `u = (i, j)` to another vertex `v = (i', j')` iff
`0 ≤ d - i - j ≤ a`, `0 ≤ d - i' - j' ≤ a`, and one of the three model conditions holds:
(1) `j' = j` and `i' ∈ {0, b, d - j, d - a - j}`,
(2) `i' = i` and `j' ∈ {0, c, d - i, d - a - i}`,
(3) `i + j = i' + j'` with `i' ∈ {0, b}` or `j' ∈ {0, c}`. -/
def jugGraphAdj (Q : JugQuadruple) (u v : GridVertex Q.b Q.c) : Prop :=
  u ≠ v ∧ Q.IsFeasibleVertex u ∧ Q.IsFeasibleVertex v ∧
    ((v.cVol = u.cVol ∧
        ((v.bVol : ℤ) = 0 ∨ (v.bVol : ℤ) = Q.b ∨
          (v.bVol : ℤ) = (Q.d : ℤ) - u.cVol ∨
          (v.bVol : ℤ) = (Q.d : ℤ) - Q.a - u.cVol)) ∨
      (v.bVol = u.bVol ∧
        ((v.cVol : ℤ) = 0 ∨ (v.cVol : ℤ) = Q.c ∨
          (v.cVol : ℤ) = (Q.d : ℤ) - u.bVol ∨
          (v.cVol : ℤ) = (Q.d : ℤ) - Q.a - u.bVol)) ∨
      (u.bVol + u.cVol = v.bVol + v.cVol ∧
        (v.bVol = 0 ∨ v.bVol = Q.b ∨ v.cVol = 0 ∨ v.cVol = Q.c)))

/-- Definitional unfolding of `jugGraphAdj`. -/
lemma jugGraphAdj_def (Q : JugQuadruple) (u v : GridVertex Q.b Q.c) :
    jugGraphAdj Q u v =
      (u ≠ v ∧ Q.IsFeasibleVertex u ∧ Q.IsFeasibleVertex v ∧
        ((v.cVol = u.cVol ∧
            ((v.bVol : ℤ) = 0 ∨ (v.bVol : ℤ) = Q.b ∨
              (v.bVol : ℤ) = (Q.d : ℤ) - u.cVol ∨
              (v.bVol : ℤ) = (Q.d : ℤ) - Q.a - u.cVol)) ∨
          (v.bVol = u.bVol ∧
            ((v.cVol : ℤ) = 0 ∨ (v.cVol : ℤ) = Q.c ∨
              (v.cVol : ℤ) = (Q.d : ℤ) - u.bVol ∨
              (v.cVol : ℤ) = (Q.d : ℤ) - Q.a - u.bVol)) ∨
          (u.bVol + u.cVol = v.bVol + v.cVol ∧
            (v.bVol = 0 ∨ v.bVol = Q.b ∨ v.cVol = 0 ∨ v.cVol = Q.c)))) := rfl

/-- Set-membership reformulation matching the exact set notation of Section 2. -/
theorem jugGraphAdj_iff_mem_set {Q : JugQuadruple} {u v : GridVertex Q.b Q.c} :
    jugGraphAdj Q u v ↔
      u ≠ v ∧
      (0 ≤ (Q.d : ℤ) - u.bVol - u.cVol ∧ (Q.d : ℤ) - u.bVol - u.cVol ≤ Q.a) ∧
      (0 ≤ (Q.d : ℤ) - v.bVol - v.cVol ∧ (Q.d : ℤ) - v.bVol - v.cVol ≤ Q.a) ∧
      ((v.cVol = u.cVol ∧
          (v.bVol : ℤ) ∈ ({0, (Q.b : ℤ), (Q.d : ℤ) - u.cVol, (Q.d : ℤ) - Q.a - u.cVol} : Set ℤ)) ∨
        (v.bVol = u.bVol ∧
          (v.cVol : ℤ) ∈ ({0, (Q.c : ℤ), (Q.d : ℤ) - u.bVol, (Q.d : ℤ) - Q.a - u.bVol} : Set ℤ)) ∨
        (u.bVol + u.cVol = v.bVol + v.cVol ∧
          (v.bVol ∈ ({0, Q.b} : Set ℕ) ∨ v.cVol ∈ ({0, Q.c} : Set ℕ)))) := by
  simp only [jugGraphAdj_def, JugQuadruple.isFeasibleVertex_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- The directed graph `G_Q` associated with an ordered quadruple `Q = (a, b, c, d)`. -/
def jugGraph (Q : JugQuadruple) : Digraph (GridVertex Q.b Q.c) where
  Adj := jugGraphAdj Q

/-- Definitional unfolding of `jugGraph`. -/
lemma jugGraph_def (Q : JugQuadruple) : jugGraph Q = ⟨jugGraphAdj Q⟩ := rfl

/-- Adjacency characterization for `jugGraph Q`. -/
@[simp, grind =] theorem jugGraph_adj (Q : JugQuadruple) (u v : GridVertex Q.b Q.c) :
    (jugGraph Q).Adj u v ↔ jugGraphAdj Q u v := .rfl

/-- The model graph `G_Q` has no self-loops. -/
theorem jugGraph_isLoopless (Q : JugQuadruple) : (jugGraph Q).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- Computable Boolean decision function for adjacency in `jugGraph Q`. -/
def jugGraphAdjBool (Q : JugQuadruple) (u v : GridVertex Q.b Q.c) : Bool :=
  decide (u ≠ v) &&
    decide (u.bVol + u.cVol ≤ Q.d ∧ Q.d ≤ Q.a + u.bVol + u.cVol) &&
    decide (v.bVol + v.cVol ≤ Q.d ∧ Q.d ≤ Q.a + v.bVol + v.cVol) &&
    ((decide (v.cVol = u.cVol) &&
        (decide ((v.bVol : ℤ) = 0) || decide ((v.bVol : ℤ) = Q.b) ||
          decide ((v.bVol : ℤ) = (Q.d : ℤ) - u.cVol) ||
          decide ((v.bVol : ℤ) = (Q.d : ℤ) - Q.a - u.cVol))) ||
      (decide (v.bVol = u.bVol) &&
        (decide ((v.cVol : ℤ) = 0) || decide ((v.cVol : ℤ) = Q.c) ||
          decide ((v.cVol : ℤ) = (Q.d : ℤ) - u.bVol) ||
          decide ((v.cVol : ℤ) = (Q.d : ℤ) - Q.a - u.bVol))) ||
      (decide (u.bVol + u.cVol = v.bVol + v.cVol) &&
        (decide (v.bVol = 0) || decide (v.bVol = Q.b) ||
          decide (v.cVol = 0) || decide (v.cVol = Q.c))))

/-- `jugGraphAdjBool Q u v = true` holds if and only if `(jugGraph Q).Adj u v`. -/
@[simp] theorem jugGraphAdjBool_eq_true_iff (Q : JugQuadruple) (u v : GridVertex Q.b Q.c) :
    jugGraphAdjBool Q u v = true ↔ (jugGraph Q).Adj u v := by
  simp only [jugGraphAdjBool, jugGraph_adj, jugGraphAdj_def, JugQuadruple.isFeasibleVertex_iff_nat,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc, or_assoc]

instance (Q : JugQuadruple) : DecidableRel (jugGraph Q).Adj :=
  fun u v ↦ decidable_of_bool (jugGraphAdjBool Q u v) (jugGraphAdjBool_eq_true_iff Q u v)

/-! ### 3. Wine Distributions, Measurable Pours, and Puzzles -/

/-- A distribution `(volA, volB, volC)` of wine volumes across the three jugs `A`, `B`, `C`. -/
@[ext]
structure JugVolumes : Type where
  /-- Volume of wine in jug `A`. -/
  volA : ℕ
  /-- Volume of wine in jug `B`. -/
  volB : ℕ
  /-- Volume of wine in jug `C`. -/
  volC : ℕ
  deriving DecidableEq, Repr

namespace JugVolumes

/-- The volume of wine in jug `X` in the distribution `w`. -/
def vol (w : JugVolumes) : Jug → ℕ
  | .A => w.volA
  | .B => w.volB
  | .C => w.volC

/-- Definitional unfolding of `JugVolumes.vol`. -/
lemma vol_def (w : JugVolumes) (X : Jug) :
    w.vol X = match X with | .A => w.volA | .B => w.volB | .C => w.volC := rfl

@[simp] theorem vol_A (w : JugVolumes) : w.vol .A = w.volA := rfl
@[simp] theorem vol_B (w : JugVolumes) : w.vol .B = w.volB := rfl
@[simp] theorem vol_C (w : JugVolumes) : w.vol .C = w.volC := rfl

/-- Two `JugVolumes` distributions are equal iff they agree on every `Jug`. -/
theorem ext_vol {w₁ w₂ : JugVolumes} (h : ∀ X, w₁.vol X = w₂.vol X) : w₁ = w₂ :=
  JugVolumes.ext (h .A) (h .B) (h .C)

end JugVolumes

namespace JugQuadruple

/-- Predicate expressing that `w` is a valid distribution of `Q.d` gallons of wine across jugs
with capacities `(Q.a, Q.b, Q.c)`. -/
def IsDistribution (Q : JugQuadruple) (w : JugVolumes) : Prop :=
  w.volA ≤ Q.a ∧ w.volB ≤ Q.b ∧ w.volC ≤ Q.c ∧ w.volA + w.volB + w.volC = Q.d

/-- Definitional unfolding of `JugQuadruple.IsDistribution`. -/
lemma isDistribution_def (Q : JugQuadruple) (w : JugVolumes) :
    Q.IsDistribution w = (w.volA ≤ Q.a ∧ w.volB ≤ Q.b ∧ w.volC ≤ Q.c ∧
      w.volA + w.volB + w.volC = Q.d) := rfl

/-- Characterization of `JugQuadruple.IsDistribution`. -/
@[simp, grind =] theorem isDistribution_iff {Q : JugQuadruple} {w : JugVolumes} :
    Q.IsDistribution w ↔
      w.volA ≤ Q.a ∧ w.volB ≤ Q.b ∧ w.volC ≤ Q.c ∧ w.volA + w.volB + w.volC = Q.d := .rfl

/-- In a valid distribution, every jug's volume is bounded by its capacity. -/
theorem IsDistribution.vol_le {Q : JugQuadruple} {w : JugVolumes} (hw : Q.IsDistribution w)
    (X : Jug) : w.vol X ≤ Q.capacity X := by
  cases X
  · exact hw.1
  · exact hw.2.1
  · exact hw.2.2.1

/-- Convert a vertex `u = (i, j)` of `G_Q` to the corresponding wine volumes
`(d - i - j, i, j)`. -/
def toJugVolumes (Q : JugQuadruple) (u : GridVertex Q.b Q.c) : JugVolumes :=
  ⟨Q.d - u.bVol - u.cVol, u.bVol, u.cVol⟩

/-- Definitional unfolding of `JugQuadruple.toJugVolumes`. -/
lemma toJugVolumes_def (Q : JugQuadruple) (u : GridVertex Q.b Q.c) :
    Q.toJugVolumes u = ⟨Q.d - u.bVol - u.cVol, u.bVol, u.cVol⟩ := rfl

@[simp] theorem toJugVolumes_volA (Q : JugQuadruple) (u : GridVertex Q.b Q.c) :
    (Q.toJugVolumes u).volA = Q.d - u.bVol - u.cVol := rfl

@[simp] theorem toJugVolumes_volB (Q : JugQuadruple) (u : GridVertex Q.b Q.c) :
    (Q.toJugVolumes u).volB = u.bVol := rfl

@[simp] theorem toJugVolumes_volC (Q : JugQuadruple) (u : GridVertex Q.b Q.c) :
    (Q.toJugVolumes u).volC = u.cVol := rfl

/-- `Q.toJugVolumes u` is a valid distribution iff `u` satisfies `0 ≤ d - i - j ≤ a`. -/
theorem isDistribution_toJugVolumes_iff (Q : JugQuadruple) (u : GridVertex Q.b Q.c) :
    Q.IsDistribution (Q.toJugVolumes u) ↔ Q.IsFeasibleVertex u := by
  rw [isDistribution_def, isFeasibleVertex_iff_nat]
  simp only [toJugVolumes_volA, toJugVolumes_volB, toJugVolumes_volC]
  constructor
  · rintro ⟨ha, _, _, hsum⟩
    omega
  · rintro ⟨hle, hge⟩
    exact ⟨by omega, u.bVol_le, u.cVol_le, by omega⟩

/-- Project a valid distribution `w` to its coordinate vertex `(volB, volC)` in
`GridVertex Q.b Q.c`. -/
def toGridVertex (Q : JugQuadruple) {w : JugVolumes} (hw : Q.IsDistribution w) :
    GridVertex Q.b Q.c :=
  GridVertex.mkNat w.volB w.volC hw.2.1 hw.2.2.1

/-- Definitional unfolding of `JugQuadruple.toGridVertex`. -/
lemma toGridVertex_def (Q : JugQuadruple) {w : JugVolumes} (hw : Q.IsDistribution w) :
    Q.toGridVertex hw = GridVertex.mkNat w.volB w.volC hw.2.1 hw.2.2.1 := rfl

@[simp] theorem bVol_toGridVertex (Q : JugQuadruple) {w : JugVolumes} (hw : Q.IsDistribution w) :
    (Q.toGridVertex hw).bVol = w.volB := rfl

@[simp] theorem cVol_toGridVertex (Q : JugQuadruple) {w : JugVolumes} (hw : Q.IsDistribution w) :
    (Q.toGridVertex hw).cVol = w.volC := rfl

/-- Converting a valid distribution to a grid vertex and back recovers the original distribution. -/
@[simp] theorem toJugVolumes_toGridVertex (Q : JugQuadruple) {w : JugVolumes}
    (hw : Q.IsDistribution w) : Q.toJugVolumes (Q.toGridVertex hw) = w := by
  apply JugVolumes.ext <;> simp [toJugVolumes_def]
  have hsum := hw.2.2.2
  omega

/-- Converting a feasible vertex to volumes and back recovers the original vertex. -/
@[simp] theorem toGridVertex_toJugVolumes (Q : JugQuadruple) {u : GridVertex Q.b Q.c}
    (hu : Q.IsDistribution (Q.toJugVolumes u)) : Q.toGridVertex hu = u := by
  apply GridVertex.ext_vols <;> rfl

/-- Any two valid distributions with equal `(volB, volC)` projections are equal. -/
theorem eq_of_toGridVertex_eq {Q : JugQuadruple} {w₁ w₂ : JugVolumes}
    (hw₁ : Q.IsDistribution w₁) (hw₂ : Q.IsDistribution w₂)
    (h : Q.toGridVertex hw₁ = Q.toGridVertex hw₂) : w₁ = w₂ := by
  rw [← Q.toJugVolumes_toGridVertex hw₁, ← Q.toJugVolumes_toGridVertex hw₂, h]

end JugQuadruple

/-- Result of pouring from jug `X` to jug `Y` until `X` becomes empty or `Y` becomes full
(returning `w` unchanged when `X = Y`). -/
def pourStep (Q : JugQuadruple) (X Y : Jug) (w : JugVolumes) : JugVolumes :=
  match X, Y with
  | .A, .B => let amt := min w.volA (Q.b - w.volB); ⟨w.volA - amt, w.volB + amt, w.volC⟩
  | .B, .A => let amt := min w.volB (Q.a - w.volA); ⟨w.volA + amt, w.volB - amt, w.volC⟩
  | .A, .C => let amt := min w.volA (Q.c - w.volC); ⟨w.volA - amt, w.volB, w.volC + amt⟩
  | .C, .A => let amt := min w.volC (Q.a - w.volA); ⟨w.volA + amt, w.volB, w.volC - amt⟩
  | .B, .C => let amt := min w.volB (Q.c - w.volC); ⟨w.volA, w.volB - amt, w.volC + amt⟩
  | .C, .B => let amt := min w.volC (Q.b - w.volB); ⟨w.volA, w.volB + amt, w.volC - amt⟩
  | _, _ => w

/-- Definitional unfolding of `pourStep`. -/
lemma pourStep_def (Q : JugQuadruple) (X Y : Jug) (w : JugVolumes) :
    pourStep Q X Y w = match X, Y with
      | .A, .B => let amt := min w.volA (Q.b - w.volB); ⟨w.volA - amt, w.volB + amt, w.volC⟩
      | .B, .A => let amt := min w.volB (Q.a - w.volA); ⟨w.volA + amt, w.volB - amt, w.volC⟩
      | .A, .C => let amt := min w.volA (Q.c - w.volC); ⟨w.volA - amt, w.volB, w.volC + amt⟩
      | .C, .A => let amt := min w.volC (Q.a - w.volA); ⟨w.volA + amt, w.volB, w.volC - amt⟩
      | .B, .C => let amt := min w.volB (Q.c - w.volC); ⟨w.volA, w.volB - amt, w.volC + amt⟩
      | .C, .B => let amt := min w.volC (Q.b - w.volB); ⟨w.volA, w.volB + amt, w.volC - amt⟩
      | _, _ => w := rfl

/-- Pouring preserves valid distributions. -/
theorem isDistribution_pourStep {Q : JugQuadruple} {w : JugVolumes} (hw : Q.IsDistribution w)
    (X Y : Jug) : Q.IsDistribution (pourStep Q X Y w) := by
  rcases hw with ⟨ha, hb, hc, hsum⟩
  cases X <;> cases Y <;> simp only [pourStep_def, JugQuadruple.isDistribution_iff] <;> omega

/-- Volume in the source jug `X` after `pourStep Q X Y w` (`X ≠ Y`). -/
theorem pourStep_vol_source {Q : JugQuadruple} {X Y : Jug} (hXY : X ≠ Y) (w : JugVolumes) :
    (pourStep Q X Y w).vol X = w.vol X - min (w.vol X) (Q.capacity Y - w.vol Y) := by
  cases X <;> cases Y <;> first | exact (hXY rfl).elim | rfl

/-- Volume in the target jug `Y` after `pourStep Q X Y w` (`X ≠ Y`). -/
theorem pourStep_vol_target {Q : JugQuadruple} {X Y : Jug} (hXY : X ≠ Y) (w : JugVolumes) :
    (pourStep Q X Y w).vol Y = w.vol Y + min (w.vol X) (Q.capacity Y - w.vol Y) := by
  cases X <;> cases Y <;> first | exact (hXY rfl).elim | rfl

/-- Volume in the untouched third jug `Z` after `pourStep Q X Y w`. -/
theorem pourStep_vol_other {Q : JugQuadruple} {X Y Z : Jug} (hZX : Z ≠ X) (hZY : Z ≠ Y)
    (w : JugVolumes) : (pourStep Q X Y w).vol Z = w.vol Z := by
  cases X <;> cases Y <;> cases Z <;>
    first | exact (hZX rfl).elim | exact (hZY rfl).elim | rfl

/-- `w'` is obtained from `w` by a single measurable pour (pouring a positive amount from a jug `X`
to a distinct jug `Y` until `X` becomes empty or `Y` becomes full). -/
def IsMeasurablePour (Q : JugQuadruple) (w w' : JugVolumes) : Prop :=
  Q.IsDistribution w ∧
    ∃ X Y : Jug, X ≠ Y ∧ 0 < w.vol X ∧ w.vol Y < Q.capacity Y ∧ w' = pourStep Q X Y w

/-- Definitional unfolding of `IsMeasurablePour`. -/
lemma isMeasurablePour_def (Q : JugQuadruple) (w w' : JugVolumes) :
    IsMeasurablePour Q w w' =
      (Q.IsDistribution w ∧
        ∃ X Y : Jug, X ≠ Y ∧ 0 < w.vol X ∧ w.vol Y < Q.capacity Y ∧ w' = pourStep Q X Y w) :=
  rfl

/-- Characterization of `IsMeasurablePour`. -/
@[simp, grind =] theorem isMeasurablePour_iff {Q : JugQuadruple} {w w' : JugVolumes} :
    IsMeasurablePour Q w w' ↔
      Q.IsDistribution w ∧
        ∃ X Y : Jug, X ≠ Y ∧ 0 < w.vol X ∧ w.vol Y < Q.capacity Y ∧ w' = pourStep Q X Y w :=
  .rfl

/-- The source distribution of a measurable pour is valid. -/
theorem IsMeasurablePour.isDistribution_left {Q : JugQuadruple} {w w' : JugVolumes}
    (h : IsMeasurablePour Q w w') : Q.IsDistribution w := h.1

/-- The target distribution of a measurable pour is valid. -/
theorem IsMeasurablePour.isDistribution_right {Q : JugQuadruple} {w w' : JugVolumes}
    (h : IsMeasurablePour Q w w') : Q.IsDistribution w' := by
  obtain ⟨hw, X, Y, _, _, _, rfl⟩ := h
  exact isDistribution_pourStep hw X Y

/-- A measurable pour strictly changes the distribution. -/
theorem IsMeasurablePour.ne {Q : JugQuadruple} {w w' : JugVolumes}
    (h : IsMeasurablePour Q w w') : w ≠ w' := by
  obtain ⟨_, X, Y, hXY, hpos, hlt, rfl⟩ := h
  intro heq
  have hvol := congrArg (fun u ↦ u.vol X) heq
  rw [pourStep_vol_source hXY] at hvol
  omega

private lemma jug_sum_other {X Y : Jug} (hXY : X ≠ Y) (w w' : JugVolumes)
    (hother : ∀ Z, Z ≠ X → Z ≠ Y → w'.vol Z = w.vol Z)
    (hsum : w.volA + w.volB + w.volC = w'.volA + w'.volB + w'.volC) :
    w.vol X + w.vol Y = w'.vol X + w'.vol Y := by
  cases X <;> cases Y
  · exact (hXY rfl).elim
  · have hc := hother .C (by decide) (by decide); simp only [JugVolumes.vol_A, JugVolumes.vol_B,
      JugVolumes.vol_C] at *; omega
  · have hb := hother .B (by decide) (by decide); simp only [JugVolumes.vol_A, JugVolumes.vol_B,
      JugVolumes.vol_C] at *; omega
  · have hc := hother .C (by decide) (by decide); simp only [JugVolumes.vol_A, JugVolumes.vol_B,
      JugVolumes.vol_C] at *; omega
  · exact (hXY rfl).elim
  · have ha := hother .A (by decide) (by decide); simp only [JugVolumes.vol_A, JugVolumes.vol_B,
      JugVolumes.vol_C] at *; omega
  · have hb := hother .B (by decide) (by decide); simp only [JugVolumes.vol_A, JugVolumes.vol_B,
      JugVolumes.vol_C] at *; omega
  · have ha := hother .A (by decide) (by decide); simp only [JugVolumes.vol_A, JugVolumes.vol_B,
      JugVolumes.vol_C] at *; omega
  · exact (hXY rfl).elim

/-- Equivalence between the operational `pourStep` definition of `IsMeasurablePour` and the
declarative termination rule ("pouring from `X` to `Y` stops when `X` becomes empty or `Y` becomes
full"). -/
theorem isMeasurablePour_iff_declarative {Q : JugQuadruple} {w w' : JugVolumes} :
    IsMeasurablePour Q w w' ↔
      Q.IsDistribution w ∧ Q.IsDistribution w' ∧ w ≠ w' ∧
        ∃ X Y : Jug, X ≠ Y ∧
          (∀ Z, Z ≠ X → Z ≠ Y → w'.vol Z = w.vol Z) ∧
          w'.vol X ≤ w.vol X ∧
          (w'.vol X = 0 ∨ w'.vol Y = Q.capacity Y) := by
  constructor
  · rintro h
    refine ⟨h.isDistribution_left, h.isDistribution_right, h.ne, ?_⟩
    obtain ⟨hw, X, Y, hXY, _, _, rfl⟩ := h
    have hy : w.vol Y ≤ Q.capacity Y := hw.vol_le Y
    refine ⟨X, Y, hXY, fun Z hZX hZY ↦ pourStep_vol_other hZX hZY w, ?_, ?_⟩
    · rw [pourStep_vol_source hXY]; omega
    · rw [pourStep_vol_source hXY, pourStep_vol_target hXY]; omega
  · rintro ⟨hw, hw', hne, X, Y, hXY, hother, hle, hterm⟩
    have hsum_xy := jug_sum_other hXY w w' hother (hw.2.2.2.trans hw'.2.2.2.symm)
    have hy_cap : w.vol Y ≤ Q.capacity Y := hw.vol_le Y
    have hy'_cap : w'.vol Y ≤ Q.capacity Y := hw'.vol_le Y
    refine ⟨hw, X, Y, hXY, ?_, ?_, ?_⟩
    · by_contra h0
      have hx'0 : w'.vol X = 0 := by omega
      have hy'eq : w'.vol Y = w.vol Y := by omega
      apply hne; apply JugVolumes.ext_vol; intro Z
      rcases eq_or_ne Z X with rfl | hZX
      · omega
      · rcases eq_or_ne Z Y with rfl | hZY
        · exact hy'eq.symm
        · exact (hother Z hZX hZY).symm
    · by_contra hfull
      have hy'ge : w.vol Y ≤ w'.vol Y := by omega
      have hy'eq : w'.vol Y = w.vol Y := by omega
      have hx'eq : w'.vol X = w.vol X := by omega
      apply hne; apply JugVolumes.ext_vol; intro Z
      rcases eq_or_ne Z X with rfl | hZX
      · exact hx'eq.symm
      · rcases eq_or_ne Z Y with rfl | hZY
        · exact hy'eq.symm
        · exact (hother Z hZX hZY).symm
    · apply JugVolumes.ext_vol; intro Z
      rcases eq_or_ne Z X with rfl | hZX
      · rw [pourStep_vol_source hXY]; omega
      · rcases eq_or_ne Z Y with rfl | hZY
        · rw [pourStep_vol_target hXY]; omega
        · rw [pourStep_vol_other hZX hZY]; exact hother Z hZX hZY

/-- Directed graph of measurable pours on `JugVolumes` for the quadruple `Q`. -/
def pourDigraph (Q : JugQuadruple) : Digraph JugVolumes where
  Adj := IsMeasurablePour Q

/-- Definitional unfolding of `pourDigraph`. -/
lemma pourDigraph_def (Q : JugQuadruple) : pourDigraph Q = ⟨IsMeasurablePour Q⟩ := rfl

/-- Adjacency characterization for `pourDigraph Q`. -/
@[simp, grind =] theorem pourDigraph_adj (Q : JugQuadruple) (w w' : JugVolumes) :
    (pourDigraph Q).Adj w w' ↔ IsMeasurablePour Q w w' := .rfl

/-- `pourDigraph Q` is loopless. -/
theorem pourDigraph_isLoopless (Q : JugQuadruple) : (pourDigraph Q).IsLoopless :=
  fun _ h ↦ h.ne rfl

/-- A generic three-jug puzzle specifying capacities `(a, b, c)`, total wine `d`, and initial
distribution `(initA, initB, initC)`. -/
@[ext]
structure ThreeJugPuzzle : Type where
  /-- Capacity of jug `A`. -/
  a : ℕ
  /-- Capacity of jug `B`. -/
  b : ℕ
  /-- Capacity of jug `C`. -/
  c : ℕ
  /-- Total quantity of wine `d`. -/
  d : ℕ
  /-- Initial volume of wine in jug `A`. -/
  initA : ℕ
  /-- Initial volume of wine in jug `B`. -/
  initB : ℕ
  /-- Initial volume of wine in jug `C`. -/
  initC : ℕ
  deriving DecidableEq, Repr

namespace ThreeJugPuzzle

/-- The ordered quadruple `P = (a, b, c, d)` generated by the puzzle. -/
def quad (P : ThreeJugPuzzle) : JugQuadruple := ⟨P.a, P.b, P.c, P.d⟩

/-- Definitional unfolding of `ThreeJugPuzzle.quad`. -/
lemma quad_def (P : ThreeJugPuzzle) : P.quad = ⟨P.a, P.b, P.c, P.d⟩ := rfl

@[simp] theorem quad_a (P : ThreeJugPuzzle) : P.quad.a = P.a := rfl
@[simp] theorem quad_b (P : ThreeJugPuzzle) : P.quad.b = P.b := rfl
@[simp] theorem quad_c (P : ThreeJugPuzzle) : P.quad.c = P.c := rfl
@[simp] theorem quad_d (P : ThreeJugPuzzle) : P.quad.d = P.d := rfl

/-- The initial wine distribution `(a', b', c')` of the puzzle. -/
def initVols (P : ThreeJugPuzzle) : JugVolumes := ⟨P.initA, P.initB, P.initC⟩

/-- Definitional unfolding of `ThreeJugPuzzle.initVols`. -/
lemma initVols_def (P : ThreeJugPuzzle) : P.initVols = ⟨P.initA, P.initB, P.initC⟩ := rfl

/-- The target wine distribution `(d / 2, d / 2, 0)` representing two equal halves in jugs `A` and
`B`. -/
def targetVols (P : ThreeJugPuzzle) : JugVolumes := ⟨P.d / 2, P.d / 2, 0⟩

/-- Definitional unfolding of `ThreeJugPuzzle.targetVols`. -/
lemma targetVols_def (P : ThreeJugPuzzle) : P.targetVols = ⟨P.d / 2, P.d / 2, 0⟩ := rfl

/-- Predicate expressing that `P` satisfies the defining conditions of the Generic Three Jug Puzzle
(`a > b > c > 0`, `d = 2k > 0`, `b ≥ d / 2`, and `(initA, initB, initC)` is a valid initial
distribution). -/
def IsGeneric (P : ThreeJugPuzzle) : Prop :=
  P.quad.IsAdmissible ∧ P.quad.IsDistribution P.initVols

/-- Definitional unfolding of `ThreeJugPuzzle.IsGeneric`. -/
lemma isGeneric_def (P : ThreeJugPuzzle) :
    P.IsGeneric = (P.quad.IsAdmissible ∧ P.quad.IsDistribution P.initVols) := rfl

/-- Characterization of `ThreeJugPuzzle.IsGeneric`. -/
@[simp, grind =] theorem isGeneric_iff {P : ThreeJugPuzzle} :
    P.IsGeneric ↔ P.quad.IsAdmissible ∧ P.quad.IsDistribution P.initVols := .rfl

/-- The initial vertex `(b', c')` in `G_P`. -/
def initCoord (P : ThreeJugPuzzle) (hP : P.IsGeneric) : GridVertex P.b P.c :=
  P.quad.toGridVertex hP.2

/-- Definitional unfolding of `ThreeJugPuzzle.initCoord`. -/
lemma initCoord_def (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    P.initCoord hP = P.quad.toGridVertex hP.2 := rfl

/-- The target vertex `(d / 2, 0)` in `G_P`. -/
def targetCoord (P : ThreeJugPuzzle) (hP : P.IsGeneric) : GridVertex P.b P.c :=
  GridVertex.mkNat (P.d / 2) 0 hP.1.half_le_b (Nat.zero_le _)

/-- Definitional unfolding of `ThreeJugPuzzle.targetCoord`. -/
lemma targetCoord_def (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    P.targetCoord hP = GridVertex.mkNat (P.d / 2) 0 hP.1.half_le_b (Nat.zero_le _) := rfl

/-- In a generic three-jug puzzle, `(d / 2, d / 2, 0)` is a valid distribution. -/
theorem isDistribution_targetVols (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    P.quad.IsDistribution P.targetVols := by
  refine ⟨hP.1.half_lt_a.le, hP.1.half_le_b, Nat.zero_le _, ?_⟩
  have h2 : 2 * (P.d / 2) = P.d := hP.1.two_mul_half
  simp only [targetVols_def, quad_d]
  omega

/-- The coordinate projection of `P.targetVols` is `P.targetCoord hP`. -/
theorem toGridVertex_targetVols (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    P.quad.toGridVertex (P.isDistribution_targetVols hP) = P.targetCoord hP := by
  apply GridVertex.ext_vols <;> rfl

/-- Converting `P.initCoord hP` back to wine volumes recovers `P.initVols`. -/
@[simp] theorem toJugVolumes_initCoord (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    P.quad.toJugVolumes (P.initCoord hP) = P.initVols :=
  P.quad.toJugVolumes_toGridVertex hP.2

/-- Converting `P.targetCoord hP` back to wine volumes recovers `P.targetVols`. -/
@[simp] theorem toJugVolumes_targetCoord (P : ThreeJugPuzzle) (hP : P.IsGeneric) :
    P.quad.toJugVolumes (P.targetCoord hP) = P.targetVols := by
  rw [← P.toGridVertex_targetVols hP]
  exact P.quad.toJugVolumes_toGridVertex (P.isDistribution_targetVols hP)

end ThreeJugPuzzle

end Papers.arxiv_2308_13868
