module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Berger, Paul Seymour, "Bounded diameter
   tree-decompositions", arXiv:2306.13282, https://arxiv.org/abs/2306.13282v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.TriangularGrid
public import Papers.arxiv_2306_13282.Basic

/-!
# Triangular Lattice Grids: Metric and Short Geodesic Cycles

This module formalizes the triangular lattice counterexample graphs $T_n$ from Eli Berger and
Paul Seymour's *Bounded diameter tree-decompositions* (`arXiv:2306.13282`),
establishing the exact $L^\infty$-difference graph metric, proving by a purely combinatorial
argument (with zero planarity assumptions) that every geodesic simple cycle in $T_n$ has
length $3$, and bridging 1:1 to the canonical `Combinatorics.Grid.triangularGridGraph n`:

1. **Finite triangular lattice graph $T_n$ (`main.tex:385–387`)**:
   - `Papers.arxiv_2306_13282.TriangularGridVertex`, `Papers.arxiv_2306_13282.triA`,
     `Papers.arxiv_2306_13282.triB`, `Papers.arxiv_2306_13282.triC`, and
     `Papers.arxiv_2306_13282.triangularGridGraph` on triples $(a, b, c) \in \mathbb{N}^3$ with
     $a + b + c = n$, where adjacency is $|a - a'| + |b - b'| + |c - c'| = 2$.
   - Explicit graph isomorphism `Papers.arxiv_2306_13282.triangularGridGraphIso` onto the
     canonical `Combinatorics.Grid.triangularGridGraph n`.
2. **Exact metric, connectivity, and unique geodesic lines**:
   - `Papers.arxiv_2306_13282.triDist` ($\max(|a - a'|, |b - b'|, |c - c'|)$),
     `Papers.arxiv_2306_13282.triangularGridGraph_adj_iff_triDist_eq_one`,
     `Papers.arxiv_2306_13282.triangularGridGraph_connected`,
     `Papers.arxiv_2306_13282.triangularGridGraph_dist_eq_triDist`, and the unique geodesic
     property along constant-$c$ lines (`triC x = triC y`).
3. **Every geodesic simple cycle in $T_n$ has length $3$ (`main.tex:387–400`)**:
   - `Papers.arxiv_2306_13282.length_eq_three_of_geodesic_triangularGridGraph` and its canonical
     corollary `Papers.arxiv_2306_13282.length_eq_three_of_geodesic_canonicalTriangularGridGraph`.

## Main declarations

- `Papers.arxiv_2306_13282.TriangularGridVertex`, `Papers.arxiv_2306_13282.triA`,
  `Papers.arxiv_2306_13282.triB`, `Papers.arxiv_2306_13282.triC`,
  `Papers.arxiv_2306_13282.triMk`, `Papers.arxiv_2306_13282.triangularGridGraph`,
  `Papers.arxiv_2306_13282.triangularGridGraphIso`,
  `Papers.arxiv_2306_13282.triangularGridGraph_connected`.
- `Papers.arxiv_2306_13282.triDist`,
  `Papers.arxiv_2306_13282.triangularGridGraph_adj_iff_triDist_eq_one`,
  `Papers.arxiv_2306_13282.triangularGridGraph_dist_eq_triDist`,
  `Papers.arxiv_2306_13282.triC_eq_of_mem_support_of_length_eq`,
  `Papers.arxiv_2306_13282.mem_support_of_triC_eq_of_length_eq`.
- `Papers.arxiv_2306_13282.length_eq_three_of_geodesic_triangularGridGraph`,
  `Papers.arxiv_2306_13282.length_eq_three_of_geodesic_canonicalTriangularGridGraph`.

## Source correspondence

- `main.tex` (`\label{geodesic}`, lines 381–400):
  `Papers.arxiv_2306_13282.TriangularGridVertex`,
  `Papers.arxiv_2306_13282.triangularGridGraph`,
  `Papers.arxiv_2306_13282.triangularGridGraphIso`, `Papers.arxiv_2306_13282.triDist`,
  `Papers.arxiv_2306_13282.triangularGridGraph_dist_eq_triDist`,
  `Papers.arxiv_2306_13282.length_eq_three_of_geodesic_triangularGridGraph`,
  `Papers.arxiv_2306_13282.length_eq_three_of_geodesic_canonicalTriangularGridGraph`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_13282

open SimpleGraph

/-! ### 1. Finite Triangular Lattice Graph `triangularGridGraph n` -/

section TriangularGridDef

/-- Vertex type of the finite triangular lattice triangle $T_n$, consisting of triples
$(a, b, c) \in \mathbb{N}^3$ with $a + b + c = n$. -/
@[expose]
def TriangularGridVertex (n : ℕ) : Type :=
  {p : ℕ × ℕ × ℕ // p.1 + p.2.1 + p.2.2 = n}

/-- Definitional expansion of `Papers.arxiv_2306_13282.TriangularGridVertex`. -/
theorem triangularGridVertex_def (n : ℕ) :
    TriangularGridVertex n = {p : ℕ × ℕ × ℕ // p.1 + p.2.1 + p.2.2 = n} := rfl

/-- First barycentric coordinate $a$ of a vertex in `TriangularGridVertex n`. -/
@[expose]
def triA {n : ℕ} (x : TriangularGridVertex n) : ℕ := x.1.1

/-- Definitional expansion of `Papers.arxiv_2306_13282.triA`. -/
theorem triA_def {n : ℕ} (x : TriangularGridVertex n) : triA x = x.1.1 := rfl

/-- Second barycentric coordinate $b$ of a vertex in `TriangularGridVertex n`. -/
@[expose]
def triB {n : ℕ} (x : TriangularGridVertex n) : ℕ := x.1.2.1

/-- Definitional expansion of `Papers.arxiv_2306_13282.triB`. -/
theorem triB_def {n : ℕ} (x : TriangularGridVertex n) : triB x = x.1.2.1 := rfl

/-- Third barycentric coordinate $c$ of a vertex in `TriangularGridVertex n`. -/
@[expose]
def triC {n : ℕ} (x : TriangularGridVertex n) : ℕ := x.1.2.2

/-- Definitional expansion of `Papers.arxiv_2306_13282.triC`. -/
theorem triC_def {n : ℕ} (x : TriangularGridVertex n) : triC x = x.1.2.2 := rfl

/-- Constructor for `TriangularGridVertex n` from coordinates `(a, b, c)` summing to `n`. -/
@[expose]
def triMk {n : ℕ} (a b c : ℕ) (h : a + b + c = n) : TriangularGridVertex n :=
  ⟨(a, b, c), h⟩

/-- Definitional expansion of `Papers.arxiv_2306_13282.triMk`. -/
theorem triMk_def {n a b c : ℕ} (h : a + b + c = n) :
    triMk a b c h = ⟨(a, b, c), h⟩ := rfl

/-- First coordinate of a `TriangularGridVertex n` subtype constructor. -/
@[simp, grind =]
theorem triA_mk {n a b c : ℕ} (h : a + b + c = n) :
    triA (⟨(a, b, c), h⟩ : TriangularGridVertex n) = a := rfl

/-- Second coordinate of a `TriangularGridVertex n` subtype constructor. -/
@[simp, grind =]
theorem triB_mk {n a b c : ℕ} (h : a + b + c = n) :
    triB (⟨(a, b, c), h⟩ : TriangularGridVertex n) = b := rfl

/-- Third coordinate of a `TriangularGridVertex n` subtype constructor. -/
@[simp, grind =]
theorem triC_mk {n a b c : ℕ} (h : a + b + c = n) :
    triC (⟨(a, b, c), h⟩ : TriangularGridVertex n) = c := rfl

/-- First coordinate of `Papers.arxiv_2306_13282.triMk`. -/
@[simp, grind =]
theorem triA_triMk {n a b c : ℕ} (h : a + b + c = n) :
    triA (triMk a b c h) = a := rfl

/-- Second coordinate of `Papers.arxiv_2306_13282.triMk`. -/
@[simp, grind =]
theorem triB_triMk {n a b c : ℕ} (h : a + b + c = n) :
    triB (triMk a b c h) = b := rfl

/-- Third coordinate of `Papers.arxiv_2306_13282.triMk`. -/
@[simp, grind =]
theorem triC_triMk {n a b c : ℕ} (h : a + b + c = n) :
    triC (triMk a b c h) = c := rfl

/-- Coordinate sum identity `triA x + triB x + triC x = n` for every vertex of $T_n$. -/
theorem triA_add_triB_add_triC {n : ℕ} (x : TriangularGridVertex n) :
    triA x + triB x + triC x = n := x.2

/-- Extensionality for `TriangularGridVertex n` from equality of the first two coordinates. -/
@[ext]
theorem TriangularGridVertex.ext {n : ℕ} {x y : TriangularGridVertex n}
    (ha : triA x = triA y) (hb : triB x = triB y) : x = y := by
  apply Subtype.ext
  have hx := triA_add_triB_add_triC x
  have hy := triA_add_triB_add_triC y
  simp only [triA_def, triB_def, triC_def] at ha hb hx hy
  rcases x with ⟨⟨xa, xb, xc⟩, _⟩
  rcases y with ⟨⟨ya, yb, yc⟩, _⟩
  simp only at ha hb hx hy
  congr 1
  ext <;> dsimp <;> omega

/-- Extensionality for `TriangularGridVertex n` from equality of `triA` and `triC`. -/
theorem TriangularGridVertex.ext_ac {n : ℕ} {x y : TriangularGridVertex n}
    (ha : triA x = triA y) (hc : triC x = triC y) : x = y := by
  have hx := triA_add_triB_add_triC x
  have hy := triA_add_triB_add_triC y
  exact TriangularGridVertex.ext ha (by omega)

/-- Extensionality for `TriangularGridVertex n` from equality of `triB` and `triC`. -/
theorem TriangularGridVertex.ext_bc {n : ℕ} {x y : TriangularGridVertex n}
    (hb : triB x = triB y) (hc : triC x = triC y) : x = y := by
  have hx := triA_add_triB_add_triC x
  have hy := triA_add_triB_add_triC y
  exact TriangularGridVertex.ext (by omega) hb

/-- Characterization of equality in `TriangularGridVertex n` by all three coordinates. -/
theorem TriangularGridVertex.ext_iff_abc {n : ℕ} (x y : TriangularGridVertex n) :
    x = y ↔ triA x = triA y ∧ triB x = triB y ∧ triC x = triC y :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨ha, hb, _⟩ ↦ TriangularGridVertex.ext ha hb⟩

/-- Decidable equality on `TriangularGridVertex n`. -/
instance instDecidableEqTriangularGridVertex (n : ℕ) : DecidableEq (TriangularGridVertex n) :=
  inferInstanceAs (DecidableEq {p : ℕ × ℕ × ℕ // p.1 + p.2.1 + p.2.2 = n})

/-- Finiteness of `TriangularGridVertex n`. -/
instance instFiniteTriangularGridVertex (n : ℕ) : Finite (TriangularGridVertex n) := by
  refine Finite.of_injective
    (fun x : TriangularGridVertex n ↦
      ((⟨triA x, by have := triA_add_triB_add_triC x; omega⟩ : Fin (n + 1)),
       (⟨triB x, by have := triA_add_triB_add_triC x; omega⟩ : Fin (n + 1))))
    fun x y h ↦ ?_
  have h1 := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1.1) h
  have h2 := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.2.1) h
  exact TriangularGridVertex.ext h1 h2

/-- Nonemptiness of `TriangularGridVertex n` for every `n : ℕ`. -/
instance instNonemptyTriangularGridVertex (n : ℕ) : Nonempty (TriangularGridVertex n) :=
  ⟨⟨(n, 0, 0), by simp⟩⟩

/-- `TriangularGridVertex (n + 1)` is nontrivial for every `n : ℕ`. -/
instance instNontrivialTriangularGridVertex (n : ℕ) : Nontrivial (TriangularGridVertex (n + 1)) :=
  ⟨⟨⟨(n + 1, 0, 0), by simp⟩, ⟨(0, n + 1, 0), by simp⟩, fun h ↦ by
    have ha := congrArg triA h
    simp at ha⟩⟩

/-- The finite triangular lattice graph $T_n$ on `TriangularGridVertex n` (`main.tex:385–387`),
where vertices $(a, b, c)$ and $(a', b', c')$ are adjacent iff
$|a - a'| + |b - b'| + |c - c'| = 2$. -/
@[expose]
def triangularGridGraph (n : ℕ) : SimpleGraph (TriangularGridVertex n) where
  Adj x y :=
    Int.natAbs ((triA x : ℤ) - triA y) +
      Int.natAbs ((triB x : ℤ) - triB y) +
      Int.natAbs ((triC x : ℤ) - triC y) = 2
  symm := ⟨fun x y h ↦ by
    have ha : Int.natAbs ((triA y : ℤ) - triA x) = Int.natAbs ((triA x : ℤ) - triA y) := by omega
    have hb : Int.natAbs ((triB y : ℤ) - triB x) = Int.natAbs ((triB x : ℤ) - triB y) := by omega
    have hc : Int.natAbs ((triC y : ℤ) - triC x) = Int.natAbs ((triC x : ℤ) - triC y) := by omega
    omega⟩
  loopless := ⟨fun x h ↦ by simp at h⟩

/-- Definitional expansion of `Papers.arxiv_2306_13282.triangularGridGraph`. -/
theorem triangularGridGraph_def (n : ℕ) :
    triangularGridGraph n =
      { Adj := fun x y ↦
          Int.natAbs ((triA x : ℤ) - triA y) +
            Int.natAbs ((triB x : ℤ) - triB y) +
            Int.natAbs ((triC x : ℤ) - triC y) = 2
        symm := ⟨fun x y h ↦ by
          have ha : Int.natAbs ((triA y : ℤ) - triA x) =
            Int.natAbs ((triA x : ℤ) - triA y) := by omega
          have hb : Int.natAbs ((triB y : ℤ) - triB x) =
            Int.natAbs ((triB x : ℤ) - triB y) := by omega
          have hc : Int.natAbs ((triC y : ℤ) - triC x) =
            Int.natAbs ((triC x : ℤ) - triC y) := by omega
          omega⟩
        loopless := ⟨fun x h ↦ by simp at h⟩ } := rfl

/-- Characterization of adjacency in `triangularGridGraph n`. -/
@[simp, grind =]
theorem triangularGridGraph_adj {n : ℕ} (x y : TriangularGridVertex n) :
    (triangularGridGraph n).Adj x y ↔
      Int.natAbs ((triA x : ℤ) - triA y) +
        Int.natAbs ((triB x : ℤ) - triB y) +
        Int.natAbs ((triC x : ℤ) - triC y) = 2 := Iff.rfl

/-- Decidability of adjacency in `triangularGridGraph n`. -/
instance instDecidableRelTriangularGridGraphAdj {n : ℕ} :
    DecidableRel (triangularGridGraph n).Adj :=
  fun x y ↦ decidable_of_iff
    (Int.natAbs ((triA x : ℤ) - triA y) +
      Int.natAbs ((triB x : ℤ) - triB y) +
      Int.natAbs ((triC x : ℤ) - triC y) = 2)
    (triangularGridGraph_adj x y).symm

/-- Explicit graph isomorphism between the barycentric triangular lattice `triangularGridGraph n`
(`main.tex:385–387`) and the canonical `Combinatorics.Grid.triangularGridGraph n`, mapping
`(a, b, c)` with `a + b + c = n` to `⟨a, b, by omega⟩` and `⟨a, b, hab⟩` to
`(a, b, n - a - b)`. -/
@[expose]
def triangularGridGraphIso (n : ℕ) :
    triangularGridGraph n ≃g Combinatorics.Grid.triangularGridGraph n where
  toFun x := ⟨triA x, triB x, by have := triA_add_triB_add_triC x; omega⟩
  invFun v := ⟨(v.fst, v.snd, n - v.fst - v.snd), by dsimp only; have := v.sum_le; omega⟩
  left_inv x := by
    apply TriangularGridVertex.ext <;> rfl
  right_inv v := by
    ext <;> rfl
  map_rel_iff' {x y} := by
    have hx := triA_add_triB_add_triC x
    have hy := triA_add_triB_add_triC y
    change (Combinatorics.Grid.triangularGridGraph n).Adj
      ⟨triA x, triB x, by omega⟩ ⟨triA y, triB y, by omega⟩ ↔
      (triangularGridGraph n).Adj x y
    simp only [Combinatorics.Grid.triangularGridGraph_adj, triangularGridGraph_adj]
    omega

/-- Definitional expansion of `Papers.arxiv_2306_13282.triangularGridGraphIso`. -/
theorem triangularGridGraphIso_def (n : ℕ) :
    triangularGridGraphIso n =
      { toEquiv :=
          { toFun := fun x ↦ ⟨triA x, triB x, by have := triA_add_triB_add_triC x; omega⟩
            invFun := fun v ↦
              ⟨(v.fst, v.snd, n - v.fst - v.snd), by dsimp only; have := v.sum_le; omega⟩
            left_inv := fun x ↦ by apply TriangularGridVertex.ext <;> rfl
            right_inv := fun v ↦ by ext <;> rfl }
        map_rel_iff' := @fun x y ↦ by
          have hx := triA_add_triB_add_triC x
          have hy := triA_add_triB_add_triC y
          change (Combinatorics.Grid.triangularGridGraph n).Adj
            ⟨triA x, triB x, by omega⟩ ⟨triA y, triB y, by omega⟩ ↔
            (triangularGridGraph n).Adj x y
          simp only [Combinatorics.Grid.triangularGridGraph_adj, triangularGridGraph_adj]
          omega } := rfl

/-- Forward coordinate evaluation of `Papers.arxiv_2306_13282.triangularGridGraphIso`. -/
@[simp, grind =]
theorem triangularGridGraphIso_apply (n : ℕ) (x : TriangularGridVertex n) :
    triangularGridGraphIso n x =
      ⟨triA x, triB x, by have := triA_add_triB_add_triC x; omega⟩ := rfl

/-- Inverse coordinate evaluation of `Papers.arxiv_2306_13282.triangularGridGraphIso`. -/
@[simp, grind =]
theorem triangularGridGraphIso_symm_apply (n : ℕ) (v : Combinatorics.Grid.TriangularVertex n) :
    (triangularGridGraphIso n).symm v =
      ⟨(v.fst, v.snd, n - v.fst - v.snd), by dsimp only; have := v.sum_le; omega⟩ := rfl

end TriangularGridDef

/-! ### 2. Exact Metric, Connectivity, and Unique Geodesic Lines -/

section TriangularGridMetric

private lemma natAbs_sub_le (a b c : ℕ) :
    Int.natAbs ((a : ℤ) - c) ≤ Int.natAbs ((a : ℤ) - b) + Int.natAbs ((b : ℤ) - c) := by
  omega

/-- The $L^\infty$-difference metric
$\max(|a - a'|, |b - b'|, |c - c'|)$ on `TriangularGridVertex n`, equal to graph distance in
`triangularGridGraph n`. -/
@[expose]
def triDist {n : ℕ} (x y : TriangularGridVertex n) : ℕ :=
  max (Int.natAbs ((triA x : ℤ) - triA y))
    (max (Int.natAbs ((triB x : ℤ) - triB y)) (Int.natAbs ((triC x : ℤ) - triC y)))

/-- Definitional expansion of `Papers.arxiv_2306_13282.triDist`. -/
theorem triDist_def {n : ℕ} (x y : TriangularGridVertex n) :
    triDist x y =
      max (Int.natAbs ((triA x : ℤ) - triA y))
        (max (Int.natAbs ((triB x : ℤ) - triB y)) (Int.natAbs ((triC x : ℤ) - triC y))) := rfl

/-- `triDist` from a vertex to itself is `0`. -/
@[simp, grind =]
theorem triDist_self {n : ℕ} (x : TriangularGridVertex n) : triDist x x = 0 := by
  simp [triDist_def]

/-- Symmetry of `triDist`. -/
theorem triDist_comm {n : ℕ} (x y : TriangularGridVertex n) : triDist x y = triDist y x := by
  have ha : Int.natAbs ((triA x : ℤ) - triA y) = Int.natAbs ((triA y : ℤ) - triA x) := by omega
  have hb : Int.natAbs ((triB x : ℤ) - triB y) = Int.natAbs ((triB y : ℤ) - triB x) := by omega
  have hc : Int.natAbs ((triC x : ℤ) - triC y) = Int.natAbs ((triC y : ℤ) - triC x) := by omega
  rw [triDist_def, triDist_def, ha, hb, hc]

/-- `triDist x y = 0` iff `x = y`. -/
@[simp, grind =]
theorem triDist_eq_zero_iff {n : ℕ} {x y : TriangularGridVertex n} :
    triDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ triDist_self x⟩
  rw [triDist_def] at h
  have ha : Int.natAbs ((triA x : ℤ) - triA y) = 0 := by omega
  have hb : Int.natAbs ((triB x : ℤ) - triB y) = 0 := by omega
  exact TriangularGridVertex.ext (by omega) (by omega)

/-- Triangle inequality for `triDist`. -/
theorem triDist_triangle {n : ℕ} (x y z : TriangularGridVertex n) :
    triDist x z ≤ triDist x y + triDist y z := by
  rw [triDist_def, triDist_def, triDist_def]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (natAbs_sub_le (triA x) (triA y) (triA z)).trans
      (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (natAbs_sub_le (triB x) (triB y) (triB z)).trans
      (Nat.add_le_add ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (natAbs_sub_le (triC x) (triC y) (triC z)).trans
      (Nat.add_le_add ((le_max_right _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)))

/-- Adjacency in `triangularGridGraph n` is equivalent to `triDist x y = 1`. -/
theorem triangularGridGraph_adj_iff_triDist_eq_one {n : ℕ} (x y : TriangularGridVertex n) :
    (triangularGridGraph n).Adj x y ↔ triDist x y = 1 := by
  rw [triangularGridGraph_adj, triDist_def]
  have hx := triA_add_triB_add_triC x
  have hy := triA_add_triB_add_triC y
  omega

/-- Every walk in `triangularGridGraph n` has length at least `triDist x y`. -/
theorem triDist_le_length {n : ℕ} {x y : TriangularGridVertex n}
    (w : (triangularGridGraph n).Walk x y) : triDist x y ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u v z huv w' ih =>
    have h1 : triDist u v = 1 := (triangularGridGraph_adj_iff_triDist_eq_one u v).mp huv
    calc triDist u z ≤ triDist u v + triDist v z := triDist_triangle u v z
      _ ≤ 1 + w'.length := by omega
      _ = (Walk.cons huv w').length := by simp [Nat.add_comm]

private lemma step_max_eq {u v w : ℤ} {d : ℕ}
    (hu_le : u.natAbs ≤ d) (hv_le : v.natAbs ≤ d) (huv : u.natAbs = d ∨ v.natAbs = d)
    (hu : 0 < u) (hv : v < 0) (hw : w.natAbs < d) :
    max (u - 1).natAbs (max (v + 1).natAbs w.natAbs) = d - 1 := by
  omega

private lemma exists_int_step_dir {da db dc : ℤ} {d : ℕ} (hsum : da + db + dc = 0)
    (hpos : 0 < d) (ha : da.natAbs ≤ d) (hb : db.natAbs ≤ d) (hc : dc.natAbs ≤ d)
    (hmax : da.natAbs = d ∨ db.natAbs = d ∨ dc.natAbs = d) :
    (0 < da ∧ db < 0 ∧ dc.natAbs < d) ∨
    (0 < da ∧ dc < 0 ∧ db.natAbs < d) ∨
    (0 < db ∧ da < 0 ∧ dc.natAbs < d) ∨
    (0 < db ∧ dc < 0 ∧ da.natAbs < d) ∨
    (0 < dc ∧ da < 0 ∧ db.natAbs < d) ∨
    (0 < dc ∧ db < 0 ∧ da.natAbs < d) := by
  rcases hmax with had | hbd | hcd
  · by_cases hda : 0 < da
    · by_cases hdb : db < 0
      · by_cases hdc : dc.natAbs < d
        · exact Or.inl ⟨hda, hdb, hdc⟩
        · exact Or.inr (Or.inl ⟨hda, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨hda, by omega, by omega⟩)
    · by_cases hdb : 0 < db
      · by_cases hdc : dc.natAbs < d
        · exact Or.inr (Or.inr (Or.inl ⟨hdb, by omega, hdc⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
  · by_cases hdb : 0 < db
    · by_cases hda : da < 0
      · by_cases hdc : dc.natAbs < d
        · exact Or.inr (Or.inr (Or.inl ⟨hdb, hda, hdc⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hdb, by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hdb, by omega, by omega⟩)))
    · by_cases hda : 0 < da
      · by_cases hdc : dc.natAbs < d
        · exact Or.inl ⟨hda, by omega, hdc⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))
  · by_cases hdc : 0 < dc
    · by_cases hda : da < 0
      · by_cases hdb : db.natAbs < d
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hdc, hda, hdb⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hdc, by omega, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hdc, by omega, by omega⟩))))
    · by_cases hda : 0 < da
      · by_cases hdb : db.natAbs < d
        · exact Or.inr (Or.inl ⟨hda, by omega, hdb⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))

private lemma exists_step_triDist_sub_one {n : ℕ} {x y : TriangularGridVertex n}
    (hpos : 0 < triDist x y) :
    ∃ x' : TriangularGridVertex n,
      (triangularGridGraph n).Adj x x' ∧ triDist x' y = triDist x y - 1 := by
  have hx := triA_add_triB_add_triC x
  have hy := triA_add_triB_add_triC y
  set da : ℤ := (triA x : ℤ) - triA y
  set db : ℤ := (triB x : ℤ) - triB y
  set dc : ℤ := (triC x : ℤ) - triC y
  set d : ℕ := triDist x y
  have hd : d = max da.natAbs (max db.natAbs dc.natAbs) := rfl
  have ha : da.natAbs ≤ d := hd ▸ le_max_left _ _
  have hb : db.natAbs ≤ d := hd ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hc : dc.natAbs ≤ d := hd ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hmax : da.natAbs = d ∨ db.natAbs = d ∨ dc.natAbs = d := by omega
  rcases exists_int_step_dir (by omega) hpos ha hb hc hmax with
    ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨triMk (triA x - 1) (triB x + 1) (triC x) (by omega), ?_, ?_⟩
    · rw [triangularGridGraph_adj, triA_triMk, triB_triMk, triC_triMk]; omega
    · rw [triDist_def, triA_triMk, triB_triMk, triC_triMk]
      rw [show ((triA x - 1 : ℕ) : ℤ) - triA y = da - 1 by omega,
        show ((triB x + 1 : ℕ) : ℤ) - triB y = db + 1 by omega]
      exact step_max_eq ha hb (by omega) h1 h2 h3
  · refine ⟨triMk (triA x - 1) (triB x) (triC x + 1) (by omega), ?_, ?_⟩
    · rw [triangularGridGraph_adj, triA_triMk, triB_triMk, triC_triMk]; omega
    · rw [triDist_def, triA_triMk, triB_triMk, triC_triMk]
      rw [show ((triA x - 1 : ℕ) : ℤ) - triA y = da - 1 by omega,
        show ((triC x + 1 : ℕ) : ℤ) - triC y = dc + 1 by omega]
      have := step_max_eq ha hc (by omega) h1 h2 h3; omega
  · refine ⟨triMk (triA x + 1) (triB x - 1) (triC x) (by omega), ?_, ?_⟩
    · rw [triangularGridGraph_adj, triA_triMk, triB_triMk, triC_triMk]; omega
    · rw [triDist_def, triA_triMk, triB_triMk, triC_triMk]
      rw [show ((triA x + 1 : ℕ) : ℤ) - triA y = da + 1 by omega,
        show ((triB x - 1 : ℕ) : ℤ) - triB y = db - 1 by omega]
      have := step_max_eq hb ha (by omega) h1 h2 h3; omega
  · refine ⟨triMk (triA x) (triB x - 1) (triC x + 1) (by omega), ?_, ?_⟩
    · rw [triangularGridGraph_adj, triA_triMk, triB_triMk, triC_triMk]; omega
    · rw [triDist_def, triA_triMk, triB_triMk, triC_triMk]
      rw [show ((triB x - 1 : ℕ) : ℤ) - triB y = db - 1 by omega,
        show ((triC x + 1 : ℕ) : ℤ) - triC y = dc + 1 by omega]
      have := step_max_eq hb hc (by omega) h1 h2 h3; omega
  · refine ⟨triMk (triA x + 1) (triB x) (triC x - 1) (by omega), ?_, ?_⟩
    · rw [triangularGridGraph_adj, triA_triMk, triB_triMk, triC_triMk]; omega
    · rw [triDist_def, triA_triMk, triB_triMk, triC_triMk]
      rw [show ((triA x + 1 : ℕ) : ℤ) - triA y = da + 1 by omega,
        show ((triC x - 1 : ℕ) : ℤ) - triC y = dc - 1 by omega]
      have := step_max_eq hc ha (by omega) h1 h2 h3; omega
  · refine ⟨triMk (triA x) (triB x + 1) (triC x - 1) (by omega), ?_, ?_⟩
    · rw [triangularGridGraph_adj, triA_triMk, triB_triMk, triC_triMk]; omega
    · rw [triDist_def, triA_triMk, triB_triMk, triC_triMk]
      rw [show ((triB x + 1 : ℕ) : ℤ) - triB y = db + 1 by omega,
        show ((triC x - 1 : ℕ) : ℤ) - triC y = dc - 1 by omega]
      have := step_max_eq hc hb (by omega) h1 h2 h3; omega

/-- Every pair of vertices in `triangularGridGraph n` is joined by a walk of length `triDist x y`.
-/
theorem exists_walk_length_eq_triDist {n : ℕ} (x y : TriangularGridVertex n) :
    ∃ w : (triangularGridGraph n).Walk x y, w.length = triDist x y := by
  suffices h : ∀ d : ℕ, ∀ x y : TriangularGridVertex n,
      triDist x y = d → ∃ w : (triangularGridGraph n).Walk x y, w.length = d from
    h (triDist x y) x y rfl
  intro d
  induction d with
  | zero =>
    intro x y h0
    obtain rfl : x = y := triDist_eq_zero_iff.mp h0
    exact ⟨Walk.nil, rfl⟩
  | succ k ih =>
    intro x y hsucc
    obtain ⟨x', hadj, hdist'⟩ := exists_step_triDist_sub_one (x := x) (y := y) (by omega)
    obtain ⟨w', hw'⟩ := ih x' y (by omega)
    exact ⟨Walk.cons hadj w', by simp [hw']⟩

/-- `triangularGridGraph n` is connected for every `n : ℕ`. -/
theorem triangularGridGraph_connected (n : ℕ) : (triangularGridGraph n).Connected :=
  (connected_iff _).mpr ⟨fun x y ↦ ⟨(exists_walk_length_eq_triDist x y).choose⟩, inferInstance⟩

/-- Exact formula for graph distance in `triangularGridGraph n`. -/
theorem triangularGridGraph_dist_eq_triDist {n : ℕ} (x y : TriangularGridVertex n) :
    (triangularGridGraph n).dist x y = triDist x y := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_length_eq_triDist x y
    exact (dist_le w).trans_eq hw
  · obtain ⟨w, hw⟩ := (triangularGridGraph_connected n).exists_walk_length_eq_dist x y
    exact (triDist_le_length w).trans_eq hw

/-- Along a constant-`c` line (`triC x = triC y`), `triDist x y` equals `|triA x - triA y|`. -/
theorem triDist_eq_natAbs_triA_of_triC_eq {n : ℕ} {x y : TriangularGridVertex n}
    (hc : triC x = triC y) :
    triDist x y = Int.natAbs ((triA x : ℤ) - triA y) := by
  rw [triDist_def]
  have hx := triA_add_triB_add_triC x
  have hy := triA_add_triB_add_triC y
  omega

/-- Every vertex on a geodesic walk between endpoints with `triC x = triC y` lies on the same
constant-`c` line (`triC z = triC x`). -/
theorem triC_eq_of_mem_support_of_length_eq {n : ℕ} {x y : TriangularGridVertex n}
    (hc : triC x = triC y) {w : (triangularGridGraph n).Walk x y}
    (hw : w.length = Int.natAbs ((triA x : ℤ) - triA y))
    {z : TriangularGridVertex n} (hz : z ∈ w.support) : triC z = triC x := by
  induction w with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    rw [hz]
  | @cons u v y' huv w' ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzv
    · rfl
    · have hu := triA_add_triB_add_triC u
      have hv := triA_add_triB_add_triC v
      have hy := triA_add_triB_add_triC y'
      have hadj := (triangularGridGraph_adj u v).mp huv
      have hda : Int.natAbs ((triA v : ℤ) - triA y') ≤ w'.length := by
        have h := triDist_le_length w'; rw [triDist_def] at h; omega
      have hdb : Int.natAbs ((triB v : ℤ) - triB y') ≤ w'.length := by
        have h := triDist_le_length w'; rw [triDist_def] at h; omega
      rw [Walk.length_cons] at hw
      have hvc : triC v = triC u := by omega
      exact (ih (hvc.trans hc) (by omega) hzv).trans hvc

private lemma triA_getVert_of_triC_eq_of_le {n : ℕ} {x y : TriangularGridVertex n}
    (hc : triC x = triC y) (hle : triA x ≤ triA y) {w : (triangularGridGraph n).Walk x y}
    (hw : w.length = triA y - triA x) :
    ∀ {i : ℕ}, i ≤ w.length → triA (w.getVert i) = triA x + i := by
  induction w with
  | nil =>
    intro i hi
    simp only [Walk.length_nil, Nat.le_zero] at hi
    subst hi; simp
  | @cons u v y' huv w' ih =>
    intro i hi
    have hu := triA_add_triB_add_triC u
    have hv := triA_add_triB_add_triC v
    have hy := triA_add_triB_add_triC y'
    have hda : Int.natAbs ((triA v : ℤ) - triA y') ≤ w'.length := by
      have h := triDist_le_length w'; rw [triDist_def] at h; omega
    have hv_supp : v ∈ (Walk.cons huv w').support := by
      rw [Walk.support_cons]; exact List.mem_cons_of_mem _ w'.start_mem_support
    have hw_abs : (Walk.cons huv w').length = Int.natAbs ((triA u : ℤ) - triA y') := by
      rw [hw]; omega
    have huv_c : triC v = triC u := triC_eq_of_mem_support_of_length_eq hc hw_abs hv_supp
    have hadj := (triangularGridGraph_adj u v).mp huv
    rw [Walk.length_cons] at hw hi
    have huv_a : triA v = triA u + 1 := by omega
    cases i with
    | zero => simp
    | succ j =>
      rw [Walk.getVert_cons_succ]
      have hih := ih (huv_c.trans hc) (by omega) (by omega) (by omega : j ≤ w'.length)
      omega

/-- Unique geodesic hitting lemma along constant-`c` lines: any geodesic walk `w : Walk x y`
between endpoints with `triC x = triC y` visits every vertex `z` on the `c = triC x` line with
`triA z` between `triA x` and `triA y`. -/
theorem mem_support_of_triC_eq_of_length_eq {n : ℕ} {x y : TriangularGridVertex n}
    (hc : triC x = triC y) {w : (triangularGridGraph n).Walk x y}
    (hw : w.length = Int.natAbs ((triA x : ℤ) - triA y))
    {z : TriangularGridVertex n} (hzc : triC z = triC x)
    (ha_lo : min (triA x) (triA y) ≤ triA z) (ha_hi : triA z ≤ max (triA x) (triA y)) :
    z ∈ w.support := by
  rcases le_total (triA x) (triA y) with hxy | hyx
  · set i : ℕ := triA z - triA x
    have hget : w.getVert i = z := by
      refine TriangularGridVertex.ext_ac ?_ ?_
      · rw [triA_getVert_of_triC_eq_of_le hc hxy (by omega) (by omega)]; omega
      · rw [triC_eq_of_mem_support_of_length_eq hc hw (w.getVert_mem_support i), hzc]
    exact hget ▸ w.getVert_mem_support i
  · have hw_rev : w.reverse.length = triA x - triA y := by
      rw [Walk.length_reverse, hw]; omega
    set i : ℕ := triA z - triA y
    have hget : w.reverse.getVert i = z := by
      refine TriangularGridVertex.ext_ac ?_ ?_
      · rw [triA_getVert_of_triC_eq_of_le hc.symm hyx hw_rev (by omega)]; omega
      · have hmem : w.reverse.getVert i ∈ w.support := by
          simpa only [Walk.support_reverse, List.mem_reverse] using
            w.reverse.getVert_mem_support i
        rw [triC_eq_of_mem_support_of_length_eq hc hw hmem, hzc]
    have hmem_rev : z ∈ w.reverse.support := hget ▸ w.reverse.getVert_mem_support i
    simpa only [Walk.support_reverse, List.mem_reverse] using hmem_rev

/-- Unique geodesic walk along constant-`c` lines: if `triC x = triC y`, any two walks
`w₁, w₂ : Walk x y` of length `|triA x - triA y|` are equal. -/
theorem walk_eq_of_triC_eq_of_length_eq {n : ℕ} {x y : TriangularGridVertex n}
    (hc : triC x = triC y) {w₁ w₂ : (triangularGridGraph n).Walk x y}
    (hw₁ : w₁.length = Int.natAbs ((triA x : ℤ) - triA y))
    (hw₂ : w₂.length = Int.natAbs ((triA x : ℤ) - triA y)) : w₁ = w₂ := by
  refine Walk.ext_getVert_le_length (hw₁.trans hw₂.symm) fun k hk ↦ ?_
  have hk₂ : k ≤ w₂.length := (hw₁.trans hw₂.symm) ▸ hk
  refine TriangularGridVertex.ext_ac ?_ ?_
  · rcases le_total (triA x) (triA y) with hxy | hyx
    · rw [triA_getVert_of_triC_eq_of_le hc hxy (by omega) hk,
        triA_getVert_of_triC_eq_of_le hc hxy (by omega) hk₂]
    · have h1 := triA_getVert_of_triC_eq_of_le hc.symm hyx
        (by rw [Walk.length_reverse, hw₁]; omega) (by rw [Walk.length_reverse]; omega :
          w₁.length - k ≤ w₁.reverse.length)
      have h2 := triA_getVert_of_triC_eq_of_le hc.symm hyx
        (by rw [Walk.length_reverse, hw₂]; omega) (by rw [Walk.length_reverse]; omega :
          w₂.length - k ≤ w₂.reverse.length)
      rw [Walk.getVert_reverse] at h1 h2
      have hk_eq₁ : w₁.length - (w₁.length - k) = k := by omega
      have hk_eq₂ : w₂.length - (w₂.length - k) = k := by omega
      rw [hk_eq₁] at h1
      rw [hk_eq₂] at h2
      rw [h1, h2, hw₁, hw₂]
  · rw [triC_eq_of_mem_support_of_length_eq hc hw₁ (w₁.getVert_mem_support k),
      triC_eq_of_mem_support_of_length_eq hc hw₂ (w₂.getVert_mem_support k)]

end TriangularGridMetric

/-! ### 3. Every Geodesic Simple Cycle in `triangularGridGraph n` Has Length 3 -/

section GeodesicCyclesInGrid

private lemma length_eq_three_of_triangle_edges {V : Type*} {G : SimpleGraph V}
    {C : SimpleCycle G} {v p q : V} (hv : v ∈ cycleVerts C) (hq : q ∈ cycleVerts C)
    (hvp_e : s(v, p) ∈ C.edges) (hvq_e : s(v, q) ∈ C.edges) (hpq_e : s(p, q) ∈ C.edges) :
    C.length = 3 := by
  have hvp : G.Adj v p := C.edges_subset_edgeSet hvp_e
  have hvq : G.Adj v q := C.edges_subset_edgeSet hvq_e
  have hpq : G.Adj p q := C.edges_subset_edgeSet hpq_e
  let R₁ : G.Walk v q := Walk.cons hvp (Walk.cons hpq .nil)
  let R₂ : G.Walk v q := Walk.cons hvq .nil
  have hR₁_path : R₁.IsPath := by
    rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.of_adj hpq, by simp [hvp.ne, hvq.ne]⟩
  have hR₁_arc : IsCycleArc C R₁ := by
    rw [isCycleArc_iff]
    refine ⟨hR₁_path, hvq.ne, fun e he ↦ ?_⟩
    simp only [R₁, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl <;> assumption
  have hR₂_arc : IsCycleArc C R₂ := by
    rw [isCycleArc_iff]
    refine ⟨Walk.IsPath.of_adj hvq, hvq.ne, fun e he ↦ ?_⟩
    simp only [R₂, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      or_false] at he
    exact he ▸ hvq_e
  obtain ⟨P, Q, hP, hQ, _, hdisj, hunion, _, _, huniq⟩ := exists_compl_arc C hv hq hvq.ne
  have hneR : R₁ ≠ R₂ := fun h ↦ by have hl := congrArg Walk.length h; simp [R₁, R₂] at hl
  have hsum := add_length_of_compl_arcs C hP hQ hdisj hunion
  rcases huniq R₁ hR₁_arc with h1 | h1 <;> rcases huniq R₂ hR₂_arc with h2 | h2
  · exact (hneR (h1.trans h2.symm)).elim
  · rw [← h1, ← h2] at hsum; simp [R₁, R₂] at hsum; omega
  · rw [← h1, ← h2] at hsum; simp [R₁, R₂] at hsum; omega
  · exact (hneR (h1.trans h2.symm)).elim

private lemma tri_neighbor_above_cases {n : ℕ} {v z : TriangularGridVertex n}
    (hadj : (triangularGridGraph n).Adj v z) (hc : triC z = triC v + 1) :
    (triA z + 1 = triA v ∧ triB z = triB v) ∨ (triA z = triA v ∧ triB z + 1 = triB v) := by
  have hv := triA_add_triB_add_triC v
  have hz := triA_add_triB_add_triC z
  have hadj' := (triangularGridGraph_adj v z).mp hadj
  omega

private lemma exists_two_incident_verts {V : Type*} {G : SimpleGraph V}
    {C : SimpleCycle G} {v : V} (hv : v ∈ cycleVerts C) :
    ∃ p q : V,
      p ∈ cycleVerts C ∧ q ∈ cycleVerts C ∧ p ≠ q ∧ s(v, p) ∈ C.edges ∧ s(v, q) ∈ C.edges := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have hv_supp : v ∈ c.support := (mem_cycleVerts_ofWalk_iff c hc).mp hv
  let c' := c.rotate v hv_supp
  have hc' : c'.IsCycle := hc.rotate hv_supp
  have hc_eq : SimpleCycle.ofWalk c' hc' = SimpleCycle.ofWalk c hc :=
    SimpleCycle.ofWalk_rotate c hc hv_supp
  refine ⟨c'.snd, c'.penultimate, ?_, ?_, hc'.snd_ne_penultimate, ?_, ?_⟩
  · rw [← hc_eq, mem_cycleVerts_ofWalk_iff]; exact c'.getVert_mem_support 1
  · rw [← hc_eq, mem_cycleVerts_ofWalk_iff]; exact c'.getVert_mem_support (c'.length - 1)
  · rw [← hc_eq, SimpleCycle.mem_edges_ofWalk_iff]; exact c'.mk_start_snd_mem_edges hc'.not_nil
  · rw [← hc_eq, SimpleCycle.mem_edges_ofWalk_iff]
    simpa [Sym2.eq_swap] using c'.mk_penultimate_end_mem_edges hc'.not_nil

private lemma grid_cycle_min_arc_contradiction {n : ℕ} {C : SimpleCycle (triangularGridGraph n)}
    (hC : IsGeodesicCycle C) {c₀ : ℕ} {v_min v_max : TriangularGridVertex n}
    (hv_min_c : triC v_min = c₀) (hv_max_c : triC v_max = c₀) (ha_lt : triA v_min < triA v_max)
    {P Q : (triangularGridGraph n).Walk v_min v_max} (hP : IsCycleArc C P) (hQ : IsCycleArc C Q)
    (hP_c : ∀ z ∈ P.support, triC z = c₀) (hP_len : P.length = triA v_max - triA v_min)
    (hQ_len3 : 3 ≤ Q.length)
    (hunionE : {e | e ∈ P.edges} ∪ {e | e ∈ Q.edges} = (C.edges : Set _))
    (hp_notP : Q.snd ∉ P.support) (hq_notP : Q.penultimate ∉ P.support)
    (hp_a : triA Q.snd + 1 = triA v_min) (hq_a : triA Q.penultimate = triA v_max)
    (hpc : triC Q.snd = c₀ + 1) (hqc : triC Q.penultimate = c₀ + 1)
    (hpq_ne : Q.snd ≠ Q.penultimate)
    (hdist_pq : (triangularGridGraph n).dist Q.snd Q.penultimate =
      (triA v_max - triA v_min) + 1) : False := by
  let p := Q.snd
  let q := Q.penultimate
  set k : ℕ := triA v_max - triA v_min
  have hQ_nil : ¬ Q.Nil := hQ.not_nil
  have hpC : p ∈ cycleVerts C := hQ.support_subset_cycleVerts (Q.getVert_mem_support 1)
  have hqC : q ∈ cycleVerts C :=
    hQ.support_subset_cycleVerts (Q.getVert_mem_support (Q.length - 1))
  have hvp_adj : (triangularGridGraph n).Adj v_min p := Q.adj_snd hQ_nil
  have hqv_adj : (triangularGridGraph n).Adj q v_max := Q.adj_penultimate hQ_nil
  have hpen_tail : Q.tail.penultimate = q := Walk.penultimate_tail_eq_penultimate (by omega)
  let R₁ : (triangularGridGraph n).Walk p q := Q.tail.dropLast.copy rfl hpen_tail
  let R₂ : (triangularGridGraph n).Walk p q := Walk.cons hvp_adj.symm (P.concat hqv_adj.symm)
  have hR₁_arc : IsCycleArc C R₁ := by
    rw [isCycleArc_iff]
    refine ⟨?_, hpq_ne, fun e he ↦ ?_⟩
    · change (Q.tail.dropLast.copy rfl hpen_tail).IsPath
      rw [Walk.isPath_copy]; exact hQ.isPath.tail.dropLast
    · apply hQ.mem_edges
      rw [Walk.edges_copy, Walk.edges_dropLast, Walk.edges_tail] at he
      exact List.tail_subset _ (List.dropLast_subset _ he)
  have hR₂_arc : IsCycleArc C R₂ := by
    rw [isCycleArc_iff]
    refine ⟨?_, hpq_ne, fun e he ↦ ?_⟩
    · rw [Walk.isPath_def, Walk.support_cons, Walk.support_concat, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hpP | hpq_eq <;> [exact hp_notP hpP; exact hpq_ne hpq_eq]
      · rw [List.nodup_append]
        refine ⟨hP.isPath.support_nodup, List.nodup_singleton q, fun a ha b hb hab ↦ ?_⟩
        simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hq_notP ha
    · simp only [R₂, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append,
        List.mem_cons, List.mem_append] at he
      rcases he with rfl | heP | (rfl | hnil)
      · rw [Sym2.eq_swap]; exact hQ.mem_edges (Q.mk_start_snd_mem_edges hQ_nil)
      · exact hP.mem_edges heP
      · rw [Sym2.eq_swap]; exact hQ.mem_edges (Q.mk_penultimate_end_mem_edges hQ_nil)
      · exact (List.not_mem_nil hnil).elim
  have hR₂_len : R₂.length = k + 2 := by simp [R₂, hP_len, k]
  have hQtail_nil : ¬ Q.tail.Nil := by rw [Walk.not_nil_iff_lt_length, Walk.length_tail]; omega
  have hR₁_ne_R₂ : R₁ ≠ R₂ := fun heq ↦ by
    have hvmin_R₂ : v_min ∈ R₂.support := by simp [R₂, P.start_mem_support]
    rw [← heq] at hvmin_R₂
    have hvmin_Q_tail : v_min ∈ Q.tail.support := by
      rw [Walk.support_copy, Walk.support_dropLast hQtail_nil] at hvmin_R₂
      exact List.dropLast_subset _ hvmin_R₂
    have hQ_cons := hQ.isPath
    rw [← Q.cons_tail_eq hQ_nil, Walk.cons_isPath_iff] at hQ_cons
    exact hQ_cons.2 hvmin_Q_tail
  obtain ⟨_, _, _, _, _, _, _, _, _, huniq_pq⟩ := exists_compl_arc C hpC hqC hpq_ne
  have hcyc_pq : cycleDist C p q = min R₁.length R₂.length := by
    refine cycleDist_eq_min_of_arcs C hR₁_arc hR₂_arc fun R hR ↦ ?_
    rcases huniq_pq R₁ hR₁_arc with h1 | h1 <;> rcases huniq_pq R₂ hR₂_arc with h2 | h2
    · exact (hR₁_ne_R₂ (h1.trans h2.symm)).elim
    · rcases huniq_pq R hR with rfl | rfl <;> [exact Or.inl h1.symm; exact Or.inr h2.symm]
    · rcases huniq_pq R hR with rfl | rfl <;> [exact Or.inr h2.symm; exact Or.inl h1.symm]
    · exact (hR₁_ne_R₂ (h1.trans h2.symm)).elim
  have hR₁_len_eq : R₁.length = k + 1 := by
    have hmin : min R₁.length (k + 2) = k + 1 := by
      rw [← hR₂_len, ← hcyc_pq, ← (isGeodesicCycle_iff.mp hC) p hpC q hqC, hdist_pq]
    omega
  have hv_sum := triA_add_triB_add_triC v_min
  have hv_max := triA_add_triB_add_triC v_max
  let w : TriangularGridVertex n := triMk (triA v_min) (triB v_min - 1) (c₀ + 1) (by omega)
  have hw_supp_R₁ : w ∈ R₁.support :=
    mem_support_of_triC_eq_of_length_eq (hpc.trans hqc.symm)
      (by rw [hR₁_len_eq]; omega) (by simp [w, hpc]) (by simp [w]; omega) (by simp [w]; omega)
  have hw_supp_Q : w ∈ Q.support := by
    rw [Walk.support_copy, Walk.support_dropLast hQtail_nil] at hw_supp_R₁
    rw [← Q.cons_tail_eq hQ_nil, Walk.support_cons]
    exact List.mem_cons_of_mem _ (List.dropLast_subset _ hw_supp_R₁)
  have hvw_notE : s(v_min, w) ∉ C.edges := by
    intro hmem
    rcases (hunionE ▸ hmem : s(v_min, w) ∈ {e | e ∈ P.edges} ∪ {e | e ∈ Q.edges}) with
      hmemP | hmemQ
    · have hwc := hP_c w (P.snd_mem_support_of_mem_edges hmemP); simp [w] at hwc
    · have hwa : triA w = triA p := congrArg triA (hQ.isPath.eq_snd_of_mem_edges hmemQ)
      dsimp [p] at hwa; simp [w] at hwa; omega
  have hvw_adj : (triangularGridGraph n).Adj v_min w := by
    rw [triangularGridGraph_adj]; simp [w]; omega
  exact hvw_notE ((hC.adj_iff_mem_edges (hQ.support_subset_cycleVerts Q.start_mem_support)
    (hQ.support_subset_cycleVerts hw_supp_Q)).mp hvw_adj)

private lemma grid_cycle_min_arc_false {n : ℕ} {C : SimpleCycle (triangularGridGraph n)}
    (hC : IsGeodesicCycle C) {c₀ : ℕ} (hc₀_le : ∀ z ∈ cycleVerts C, c₀ ≤ triC z)
    {v_min v_max : TriangularGridVertex n}
    (hv_min_c : triC v_min = c₀) (hv_max_c : triC v_max = c₀)
    (ha_lt : triA v_min < triA v_max)
    {P Q : (triangularGridGraph n).Walk v_min v_max}
    (hP : IsCycleArc C P) (hQ : IsCycleArc C Q)
    (hP_len : P.length = triA v_max - triA v_min) (hQ_len3 : 3 ≤ Q.length)
    (hunionE : {e | e ∈ P.edges} ∪ {e | e ∈ Q.edges} = (C.edges : Set _))
    (hinterV : {w | w ∈ P.support} ∩ {w | w ∈ Q.support} = {v_min, v_max})
    (hS_sub_P : ∀ z ∈ cycleVerts C, triC z = c₀ → z ∈ P.support) : False := by
  set k : ℕ := triA v_max - triA v_min
  have hQ_nil : ¬ Q.Nil := hQ.not_nil
  have hP_c : ∀ z ∈ P.support, triC z = c₀ := fun z hz ↦
    (triC_eq_of_mem_support_of_length_eq (hv_min_c.trans hv_max_c.symm)
      (by rw [hP_len]; omega) hz).trans hv_min_c
  have hnotP : ∀ {z}, z ∈ Q.support → z ≠ v_min → z ≠ v_max → z ∉ P.support :=
    fun {z} hzQ h1 h2 hzP ↦ by
      rcases Set.mem_insert_iff.mp (hinterV ▸ ⟨hzP, hzQ⟩ : z ∈ ({v_min, v_max} : Set _)) with
        rfl | h
      · exact h1 rfl
      · exact h2 (Set.mem_singleton_iff.mp h)
  have hinter_Q_c : ∀ z ∈ Q.support, z ≠ v_min → z ≠ v_max → c₀ < triC z := by
    intro z hzQ h1 h2
    have hzC : z ∈ cycleVerts C := hQ.support_subset_cycleVerts hzQ
    have hle := hc₀_le z hzC
    have hne : triC z ≠ c₀ := fun hc ↦ hnotP hzQ h1 h2 (hS_sub_P z hzC hc)
    omega
  let p : TriangularGridVertex n := Q.snd
  let q : TriangularGridVertex n := Q.penultimate
  have hvp_adj : (triangularGridGraph n).Adj v_min p := Q.adj_snd hQ_nil
  have hqv_adj : (triangularGridGraph n).Adj q v_max := Q.adj_penultimate hQ_nil
  have hp_ne_min : p ≠ v_min := hvp_adj.ne.symm
  have hp_ne_max : p ≠ v_max := fun h ↦ by
    have := (hQ.isPath.getVert_eq_end_iff (by omega : 1 ≤ Q.length)).mp h; omega
  have hq_ne_min : q ≠ v_min := fun h ↦ by
    have := (hQ.isPath.getVert_eq_start_iff (by omega : Q.length - 1 ≤ Q.length)).mp h; omega
  have hq_ne_max : q ≠ v_max := hqv_adj.ne
  have hpq_ne : p ≠ q := fun h ↦ by
    have := hQ.isPath.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h
    omega
  have hp_supp : p ∈ Q.support := Q.getVert_mem_support 1
  have hq_supp : q ∈ Q.support := Q.getVert_mem_support (Q.length - 1)
  have hpC : p ∈ cycleVerts C := hQ.support_subset_cycleVerts hp_supp
  have hqC : q ∈ cycleVerts C := hQ.support_subset_cycleVerts hq_supp
  have hp_notP : p ∉ P.support := hnotP hp_supp hp_ne_min hp_ne_max
  have hq_notP : q ∉ P.support := hnotP hq_supp hq_ne_min hq_ne_max
  have hpc : triC p = c₀ + 1 := by
    have hgt := hinter_Q_c p hp_supp hp_ne_min hp_ne_max
    have hadj := (triangularGridGraph_adj v_min p).mp hvp_adj
    have hv := triA_add_triB_add_triC v_min; have hp := triA_add_triB_add_triC p; omega
  have hqc : triC q = c₀ + 1 := by
    have hgt := hinter_Q_c q hq_supp hq_ne_min hq_ne_max
    have hadj := (triangularGridGraph_adj q v_max).mp hqv_adj
    have hv := triA_add_triB_add_triC v_max; have hq := triA_add_triB_add_triC q; omega
  have hP1_a : triA (P.getVert 1) = triA v_min + 1 :=
    triA_getVert_of_triC_eq_of_le (hv_min_c.trans hv_max_c.symm) ha_lt.le
      (by rw [hP_len]) (by omega)
  have hP1_c : triC (P.getVert 1) = c₀ := hP_c _ (P.getVert_mem_support 1)
  have hP1_b : triB (P.getVert 1) + 1 = triB v_min := by
    have h1 := triA_add_triB_add_triC v_min; have h2 := triA_add_triB_add_triC (P.getVert 1); omega
  have hP1_C : P.getVert 1 ∈ cycleVerts C :=
    hP.support_subset_cycleVerts (P.getVert_mem_support 1)
  have hp_P1_notE : s(p, P.getVert 1) ∉ C.edges := by
    intro hmem
    rcases (hunionE ▸ hmem : s(p, P.getVert 1) ∈ {e | e ∈ P.edges} ∪ {e | e ∈ Q.edges}) with
      hmemP | hmemQ
    · exact hp_notP (P.fst_mem_support_of_mem_edges hmemP)
    · rcases Set.mem_insert_iff.mp (hinterV ▸ ⟨P.getVert_mem_support 1,
          Q.snd_mem_support_of_mem_edges hmemQ⟩ : P.getVert 1 ∈ ({v_min, v_max} : Set _)) with
        h0 | h1
      · rw [h0] at hP1_a; omega
      · rw [Set.mem_singleton_iff.mp h1, Sym2.eq_swap] at hmemQ
        exact hpq_ne (hQ.isPath.eq_penultimate_of_mem_edges hmemQ)
  have hp_cases := tri_neighbor_above_cases hvp_adj (by omega)
  have hp_a : triA p + 1 = triA v_min := by
    rcases hp_cases with ⟨ha, _⟩ | ⟨ha, hb⟩
    · exact ha
    · exfalso
      have hadj_P1 : (triangularGridGraph n).Adj p (P.getVert 1) := by
        rw [triangularGridGraph_adj]; omega
      exact hp_P1_notE ((hC.adj_iff_mem_edges hpC hP1_C).mp hadj_P1)
  have hPpen_a : triA P.penultimate + 1 = triA v_max := by
    have h := triA_getVert_of_triC_eq_of_le (hv_min_c.trans hv_max_c.symm) ha_lt.le
      (by rw [hP_len]) (Nat.sub_le P.length 1)
    change triA P.penultimate = triA v_min + (P.length - 1) at h
    omega
  have hPpen_supp : P.penultimate ∈ P.support := P.getVert_mem_support (P.length - 1)
  have hPpen_c : triC P.penultimate = c₀ := hP_c _ hPpen_supp
  have hPpen_b : triB P.penultimate = triB v_max + 1 := by
    have h1 := triA_add_triB_add_triC v_max; have h2 := triA_add_triB_add_triC P.penultimate; omega
  have hPpen_C : P.penultimate ∈ cycleVerts C := hP.support_subset_cycleVerts hPpen_supp
  have hq_Ppen_notE : s(q, P.penultimate) ∉ C.edges := by
    intro hmem
    rcases (hunionE ▸ hmem : s(q, P.penultimate) ∈ {e | e ∈ P.edges} ∪ {e | e ∈ Q.edges}) with
      hmemP | hmemQ
    · exact hq_notP (P.fst_mem_support_of_mem_edges hmemP)
    · rcases Set.mem_insert_iff.mp (hinterV ▸ ⟨hPpen_supp,
          Q.snd_mem_support_of_mem_edges hmemQ⟩ : P.penultimate ∈ ({v_min, v_max} : Set _)) with
        h0 | h1
      · rw [h0, Sym2.eq_swap] at hmemQ
        exact hpq_ne.symm (hQ.isPath.eq_snd_of_mem_edges hmemQ)
      · rw [Set.mem_singleton_iff.mp h1] at hPpen_a; omega
  have hq_cases := tri_neighbor_above_cases hqv_adj.symm (by omega)
  have hq_a : triA q = triA v_max := by
    rcases hq_cases with ⟨ha, _⟩ | ⟨ha, _⟩
    · exfalso
      have hadj_Ppen : (triangularGridGraph n).Adj q P.penultimate := by
        rw [triangularGridGraph_adj]; omega
      exact hq_Ppen_notE ((hC.adj_iff_mem_edges hqC hPpen_C).mp hadj_Ppen)
    · exact ha
  have hdist_pq : (triangularGridGraph n).dist p q = k + 1 := by
    rw [triangularGridGraph_dist_eq_triDist,
      triDist_eq_natAbs_triA_of_triC_eq (hpc.trans hqc.symm)]
    omega
  exact grid_cycle_min_arc_contradiction hC hv_min_c hv_max_c ha_lt hP hQ hP_c hP_len hQ_len3
    hunionE hp_notP hq_notP hp_a hq_a hpc hqc hpq_ne hdist_pq

/-- Purely combinatorial theorem (`main.tex`): every geodesic simple cycle in
`triangularGridGraph n` has length `3`. -/
theorem length_eq_three_of_geodesic_triangularGridGraph {n : ℕ}
    {C : SimpleCycle (triangularGridGraph n)} (hC : IsGeodesicCycle C) : C.length = 3 := by
  classical
  let V₀ : Finset (TriangularGridVertex n) := (cycleVerts_finite C).toFinset
  have hV₀_ne : V₀.Nonempty := by
    obtain ⟨z, hz⟩ := cycleVerts_nonempty C
    exact ⟨z, (cycleVerts_finite C).mem_toFinset.mpr hz⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := V₀.exists_min_image triC hV₀_ne
  set c₀ : ℕ := triC z₀
  have hc₀_le : ∀ z ∈ cycleVerts C, c₀ ≤ triC z := fun z hz ↦
    hz₀_min z ((cycleVerts_finite C).mem_toFinset.mpr hz)
  let S : Finset (TriangularGridVertex n) := V₀.filter fun z ↦ triC z = c₀
  have hS_ne : S.Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨hz₀_mem, rfl⟩⟩
  obtain ⟨v_min, hv_min_S, hv_min_le⟩ := S.exists_min_image triA hS_ne
  obtain ⟨v_max, hv_max_S, hv_max_le⟩ := S.exists_max_image triA hS_ne
  have hv_min_C : v_min ∈ cycleVerts C :=
    (cycleVerts_finite C).mem_toFinset.mp (Finset.mem_filter.mp hv_min_S).1
  have hv_min_c : triC v_min = c₀ := (Finset.mem_filter.mp hv_min_S).2
  have hv_max_C : v_max ∈ cycleVerts C :=
    (cycleVerts_finite C).mem_toFinset.mp (Finset.mem_filter.mp hv_max_S).1
  have hv_max_c : triC v_max = c₀ := (Finset.mem_filter.mp hv_max_S).2
  by_cases hsame : v_min = v_max
  · have hS_eq : ∀ z ∈ cycleVerts C, triC z = c₀ → z = v_min := fun z hz hzc ↦ by
      have hzS : z ∈ S :=
        Finset.mem_filter.mpr ⟨(cycleVerts_finite C).mem_toFinset.mpr hz, hzc⟩
      have hlo := hv_min_le z hzS; have hhi := hv_max_le z hzS
      rw [← hsame] at hhi
      exact TriangularGridVertex.ext_ac (by omega) (hzc.trans hv_min_c.symm)
    obtain ⟨p, q, hpC, hqC, hpq_ne, hvp_e, hvq_e⟩ := exists_two_incident_verts hv_min_C
    have hvp_adj : (triangularGridGraph n).Adj v_min p := C.edges_subset_edgeSet hvp_e
    have hvq_adj : (triangularGridGraph n).Adj v_min q := C.edges_subset_edgeSet hvq_e
    have hpc : triC p = c₀ + 1 := by
      have h1 := hc₀_le p hpC; have h3 : triC p ≠ c₀ := fun h ↦ hvp_adj.ne.symm (hS_eq p hpC h)
      have h4 := (triangularGridGraph_adj v_min p).mp hvp_adj
      have hv := triA_add_triB_add_triC v_min; have hp := triA_add_triB_add_triC p; omega
    have hqc : triC q = c₀ + 1 := by
      have h1 := hc₀_le q hqC; have h3 : triC q ≠ c₀ := fun h ↦ hvq_adj.ne.symm (hS_eq q hqC h)
      have h4 := (triangularGridGraph_adj v_min q).mp hvq_adj
      have hv := triA_add_triB_add_triC v_min; have hq := triA_add_triB_add_triC q; omega
    have hpq_adj : (triangularGridGraph n).Adj p q := by
      rcases tri_neighbor_above_cases hvp_adj (by omega) with ⟨hpa, hpb⟩ | ⟨hpa, hpb⟩ <;>
        rcases tri_neighbor_above_cases hvq_adj (by omega) with ⟨hqa, hqb⟩ | ⟨hqa, hqb⟩
      · exact False.elim (hpq_ne (TriangularGridVertex.ext (by omega) (by omega)))
      · rw [triangularGridGraph_adj]; omega
      · rw [triangularGridGraph_adj]; omega
      · exact False.elim (hpq_ne (TriangularGridVertex.ext (by omega) (by omega)))
    exact length_eq_three_of_triangle_edges hv_min_C hqC hvp_e hvq_e
      ((hC.adj_iff_mem_edges hpC hqC).mp hpq_adj)
  · by_contra hlen_ne
    have hlen4 : 4 ≤ C.length := by have := C.three_le_length; omega
    have ha_lt : triA v_min < triA v_max := by
      rcases lt_or_eq_of_le (hv_min_le v_max hv_max_S) with h | heq
      · exact h
      · exact False.elim (hsame (TriangularGridVertex.ext_ac heq (hv_min_c.trans hv_max_c.symm)))
    set k : ℕ := triA v_max - triA v_min
    have hdist_mm : (triangularGridGraph n).dist v_min v_max = k := by
      rw [triangularGridGraph_dist_eq_triDist,
        triDist_eq_natAbs_triA_of_triC_eq (hv_min_c.trans hv_max_c.symm)]
      omega
    obtain ⟨P₀, Q₀, hP₀, hQ₀, hPQ₀_ne, hdisj₀, hunion₀, hinter₀, _, huniq₀⟩ :=
      exists_compl_arc C hv_min_C hv_max_C hsame
    have hcyc_dist : cycleDist C v_min v_max = k := by
      rw [← (isGeodesicCycle_iff.mp hC) v_min hv_min_C v_max hv_max_C, hdist_mm]
    rw [cycleDist_eq_min_of_arcs C hP₀ hQ₀ huniq₀] at hcyc_dist
    have hsum0 := add_length_of_compl_arcs C hP₀ hQ₀ hdisj₀ hunion₀
    have hS_sub : ∀ (P : (triangularGridGraph n).Walk v_min v_max),
        P.length = k → ∀ z ∈ cycleVerts C, triC z = c₀ → z ∈ P.support :=
      fun P hPlen z hz hzc ↦ by
        have hzS : z ∈ S :=
          Finset.mem_filter.mpr ⟨(cycleVerts_finite C).mem_toFinset.mpr hz, hzc⟩
        have hlo := hv_min_le z hzS; have hhi := hv_max_le z hzS
        exact mem_support_of_triC_eq_of_length_eq (hv_min_c.trans hv_max_c.symm)
          (by rw [hPlen]; omega) (hzc.trans hv_min_c.symm) (by omega) (by omega)
    rcases (by omega : P₀.length = k ∨ Q₀.length = k) with hP₀_len | hQ₀_len
    · have hlt : P₀.length < Q₀.length := by
        by_contra! hle
        exact hPQ₀_ne (walk_eq_of_triC_eq_of_length_eq (hv_min_c.trans hv_max_c.symm)
          (by rw [hP₀_len]; omega) (by omega))
      exact grid_cycle_min_arc_false hC hc₀_le hv_min_c hv_max_c ha_lt hP₀ hQ₀ hP₀_len
        (by omega) hunion₀ hinter₀ (hS_sub P₀ hP₀_len)
    · have hlt : Q₀.length < P₀.length := by
        by_contra! hle
        exact hPQ₀_ne (walk_eq_of_triC_eq_of_length_eq (hv_min_c.trans hv_max_c.symm)
          (by omega) (by rw [hQ₀_len]; omega))
      exact grid_cycle_min_arc_false hC hc₀_le hv_min_c hv_max_c ha_lt hQ₀ hP₀ hQ₀_len
        (by omega) (by rw [Set.union_comm, hunion₀]) (by rw [Set.inter_comm, hinter₀])
        (hS_sub Q₀ hQ₀_len)

/-- Canonical-carrier corollary (`main.tex`): every geodesic simple cycle in
`Combinatorics.Grid.triangularGridGraph n` has length `3`. -/
theorem length_eq_three_of_geodesic_canonicalTriangularGridGraph {n : ℕ}
    {C : SimpleCycle (Combinatorics.Grid.triangularGridGraph n)} (hC : IsGeodesicCycle C) :
    C.length = 3 := by
  classical
  obtain ⟨v₀, c, hc, rfl⟩ := C.exists_ofWalk_eq
  let e := (triangularGridGraphIso n).symm
  let c' : (triangularGridGraph n).Walk (e v₀) (e v₀) := c.map e.toHom
  have hc' : c'.IsCycle := hc.map e.injective
  let C' : SimpleCycle (triangularGridGraph n) := SimpleCycle.ofWalk c' hc'
  have hlen : (SimpleCycle.ofWalk c hc).length = C'.length := by
    rw [SimpleCycle.length_ofWalk, SimpleCycle.length_ofWalk, Walk.length_map]
  rw [hlen]
  refine length_eq_three_of_geodesic_triangularGridGraph ?_
  rw [isGeodesicCycle_iff]
  intro u hu v hv
  have hu' : (triangularGridGraphIso n) u ∈ cycleVerts (SimpleCycle.ofWalk c hc) := by
    rw [mem_cycleVerts_ofWalk_iff] at hu ⊢
    rw [Walk.support_map, List.mem_map] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    rw [show (triangularGridGraphIso n) (e.toHom w) = w from
      (triangularGridGraphIso n).apply_symm_apply w]
    exact hw
  have hv' : (triangularGridGraphIso n) v ∈ cycleVerts (SimpleCycle.ofWalk c hc) := by
    rw [mem_cycleVerts_ofWalk_iff] at hv ⊢
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    rw [show (triangularGridGraphIso n) (e.toHom w) = w from
      (triangularGridGraphIso n).apply_symm_apply w]
    exact hw
  have hdist_G : (triangularGridGraph n).dist u v =
      (Combinatorics.Grid.triangularGridGraph n).dist
        ((triangularGridGraphIso n) u) ((triangularGridGraphIso n) v) :=
    ((triangularGridGraphIso n).dist_eq u v).symm
  have hcyc_dist : cycleDist C' u v =
      cycleDist (SimpleCycle.ofWalk c hc)
        ((triangularGridGraphIso n) u) ((triangularGridGraphIso n) v) := by
    rcases eq_or_ne u v with rfl | huv
    · simp
    · obtain ⟨P, Q, hP, hQ, hPQ, _, _, _, _, huniq⟩ := exists_compl_arc C' hu hv huv
      rw [cycleDist_eq_min_of_arcs C' hP hQ huniq]
      let f := triangularGridGraphIso n
      have hfe : (f : TriangularGridVertex n → Combinatorics.Grid.TriangularVertex n) ∘ e = id :=
        funext f.apply_symm_apply
      let P' := P.map f.toHom
      let Q' := Q.map f.toHom
      have hP' : IsCycleArc (SimpleCycle.ofWalk c hc) P' := by
        rw [isCycleArc_iff]
        refine ⟨hP.isPath.map f.injective, fun h ↦ huv (f.injective h), fun x hx ↦ ?_⟩
        rw [Walk.edges_map, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hyC := hP.mem_edges hy
        rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map] at hyC
        obtain ⟨z, hz, hz_eq⟩ := hyC
        have hmap_eq : Sym2.map f (Sym2.map e z) = Sym2.map f y := congrArg (Sym2.map f) hz_eq
        rw [Sym2.map_map, hfe, Sym2.map_id] at hmap_eq
        exact (SimpleCycle.mem_edges_ofWalk_iff c hc (Sym2.map f y)).mpr (hmap_eq ▸ hz)
      have hQ' : IsCycleArc (SimpleCycle.ofWalk c hc) Q' := by
        rw [isCycleArc_iff]
        refine ⟨hQ.isPath.map f.injective, fun h ↦ huv (f.injective h), fun x hx ↦ ?_⟩
        rw [Walk.edges_map, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hyC := hQ.mem_edges hy
        rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map] at hyC
        obtain ⟨z, hz, hz_eq⟩ := hyC
        have hmap_eq : Sym2.map f (Sym2.map e z) = Sym2.map f y := congrArg (Sym2.map f) hz_eq
        rw [Sym2.map_map, hfe, Sym2.map_id] at hmap_eq
        exact (SimpleCycle.mem_edges_ofWalk_iff c hc (Sym2.map f y)).mpr (hmap_eq ▸ hz)
      obtain ⟨P₀, Q₀, hP₀, hQ₀, hPQ₀, _, _, _, _, huniq₀⟩ :=
        exists_compl_arc (SimpleCycle.ofWalk c hc) hu' hv' (fun h ↦ huv (f.injective h))
      rw [cycleDist_eq_min_of_arcs (SimpleCycle.ofWalk c hc) hP₀ hQ₀ huniq₀]
      have hlenP : P'.length = P.length := Walk.length_map _ _
      have hlenQ : Q'.length = Q.length := Walk.length_map _ _
      have hnePQ' : P' ≠ Q' := fun h ↦
        hPQ (Walk.map_injective_of_injective f.injective u v h)
      rcases huniq₀ P' hP' with rfl | rfl <;> rcases huniq₀ Q' hQ' with h2 | h2
      · exact (hnePQ' h2.symm).elim
      · rw [← h2, hlenP, hlenQ]
      · rw [← h2, hlenP, hlenQ, min_comm]
      · exact (hnePQ' h2.symm).elim
  rw [hdist_G, hcyc_dist]
  exact (isGeodesicCycle_iff.mp hC) _ hu' _ hv'

end GeodesicCyclesInGrid

end Papers.arxiv_2306_13282
