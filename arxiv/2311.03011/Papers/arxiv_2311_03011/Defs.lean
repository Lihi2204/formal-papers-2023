module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Mantas Ališauskas, Giedrius
   Alkauskas, Valdas Dičiūnas, "Full Grid Lattice Polygons with Maximal Sum of Squares of
   Edge-Lengths", arXiv:2311.03011, https://arxiv.org/abs/2311.03011. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Interval
public import TauCeti.Geometry.Polygon.Simple

import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Grid Lattice Polygons: Core Definitions and Lattice Geometry

Defines the square integer grid `gridSet n` ($\mathcal{A}_n = \{1, \dots, n\}^2 \subset
\mathbb{Z}^2$), embedded simple and proper $n^2$-gons (`IsGridPolygon`, `IsProperGridPolygon`)
using Mathlib's `Polygon` and TauCeti's `Polygon.IsSimple ℝ` on `EuclideanSpace ℝ (Fin 2)`, the
squared edge-length sum `sqEdgeSum` ($s(L)$), and the extremal sequences `seqA` ($a(n)$) and
`seqA0` ($a_0(n)$).

Also establishes an integer-geometry criterion (`isSimple_gridPolygon_of_primitive`,
`isProperGridPolygon_of_primitive`) reducing `Polygon.IsSimple ℝ` and
`Polygon.HasNondegenerateVertices ℝ` for primitive lattice cycles to injectivity, `Int.gcd = 1`,
and integer cross-product (`latticeCross`) checks, plus non-vacuity via the $n = 2$ unit square.

## Main declarations

* `Papers.arxiv_2311_03011.gridPoint`: embeds `(x, y) : ℤ × ℤ` into `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2311_03011.gridFinset`: the finset `Icc 1 (n : ℤ) ×ˢ Icc 1 (n : ℤ)`.
* `Papers.arxiv_2311_03011.gridSet`: the embedded grid $\mathcal{A}_n \subset \mathbb{R}^2$.
* `Papers.arxiv_2311_03011.IsGridPolygon`: simple $n^2$-gon supported on $\mathcal{A}_n$.
* `Papers.arxiv_2311_03011.IsProperGridPolygon`: simple $n^2$-gon on $\mathcal{A}_n$ without
  straight angles.
* `Papers.arxiv_2311_03011.sqEdgeSum`: sum of squared Euclidean edge lengths $s(L)$.
* `Papers.arxiv_2311_03011.seqA` and `Papers.arxiv_2311_03011.seqA0`: sequences $a(n)$ and
  $a_0(n)$.
* `Papers.arxiv_2311_03011.isSimple_gridPolygon_of_primitive`: integer simplicity criterion for
  primitive lattice cycles.
* `Papers.arxiv_2311_03011.isProperGridPolygon_of_primitive`: integer properness criterion.

## Source correspondence

* `full-grid.tex` Section 1 (`lines 73-109`),
  Definition (`Two main sequences`), and Table 3 ($a(2) = a_0(2) = 4$).

## Formalization Notes

None in the core definitions of $\mathcal{A}_n$, $s(L)$, $a(n)$, and $a_0(n)$.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2311_03011

open Set Finset

/-! ### Grid points, grid polygons, and extremal sequences -/

/-- Embed an integer lattice point `(x, y) : ℤ × ℤ` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gridPoint (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

lemma gridPoint_def (p : ℤ × ℤ) :
    gridPoint p = WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] := by rfl

@[simp]
lemma gridPoint_apply_zero (p : ℤ × ℤ) : gridPoint p 0 = (p.1 : ℝ) := by rfl

@[simp]
lemma gridPoint_apply_one (p : ℤ × ℤ) : gridPoint p 1 = (p.2 : ℝ) := by rfl

/-- Embedding integer lattice points into `EuclideanSpace ℝ (Fin 2)` is injective. -/
lemma gridPoint_injective : Function.Injective gridPoint := by
  intro a b h
  have h0 : (a.1 : ℝ) = (b.1 : ℝ) := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  have h1 : (a.2 : ℝ) = (b.2 : ℝ) := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
  ext <;> exact Int.cast_injective ‹_›

@[simp]
lemma gridPoint_inj {a b : ℤ × ℤ} : gridPoint a = gridPoint b ↔ a = b :=
  gridPoint_injective.eq_iff

/-- Squared Euclidean distance between two embedded lattice points. -/
lemma norm_sq_gridPoint_sub (a b : ℤ × ℤ) :
    ‖gridPoint a - gridPoint b‖ ^ 2 = ((a.1 - b.1 : ℤ) : ℝ) ^ 2 + ((a.2 - b.2 : ℤ) : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, gridPoint_apply_zero, gridPoint_apply_one, Real.norm_eq_abs, sq_abs]
  push_cast
  ring

/-- The finite integer grid $\mathcal{A}_n = \{1, \dots, n\}^2 \subset \mathbb{Z}^2$. -/
def gridFinset (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ)

lemma gridFinset_def (n : ℕ) :
    gridFinset n = Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ) := by rfl

@[simp]
lemma mem_gridFinset_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ gridFinset n ↔ 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n := by
  simp [gridFinset, Finset.mem_product, Finset.mem_Icc, and_assoc]

@[simp]
lemma card_gridFinset (n : ℕ) : (gridFinset n).card = n * n := by
  rw [gridFinset, Finset.card_product, Int.card_Icc]
  have hsub : ((n : ℤ) + 1 - 1).toNat = n := by omega
  rw [hsub]

/-- The embedded square grid $\mathcal{A}_n \subset \mathbb{R}^2$. -/
noncomputable def gridSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  gridPoint '' (gridFinset n : Set (ℤ × ℤ))

lemma gridSet_def (n : ℕ) :
    gridSet n = gridPoint '' (gridFinset n : Set (ℤ × ℤ)) := by rfl

@[simp]
lemma mem_gridSet_iff {n : ℕ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ gridSet n ↔ ∃ p ∈ gridFinset n, gridPoint p = z := by
  rfl

/-- Construct a `Polygon (EuclideanSpace ℝ (Fin 2)) N` from integer vertex coordinates. -/
noncomputable def gridPolygon {N : ℕ} (v : Fin N → ℤ × ℤ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) N where
  vertices i := gridPoint (v i)

lemma gridPolygon_def {N : ℕ} (v : Fin N → ℤ × ℤ) :
    gridPolygon v = ⟨fun i ↦ gridPoint (v i)⟩ := by rfl

@[simp]
lemma gridPolygon_apply {N : ℕ} (v : Fin N → ℤ × ℤ) (i : Fin N) :
    gridPolygon v i = gridPoint (v i) := by rfl

/-- A simple $n^2$-gon supported bijectively on $\mathcal{A}_n$. -/
def IsGridPolygon (n : ℕ) (L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n)) : Prop :=
  L.IsSimple ℝ ∧ Set.range L.vertices = gridSet n

lemma isGridPolygon_def (n : ℕ) (L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n)) :
    IsGridPolygon n L ↔ L.IsSimple ℝ ∧ Set.range L.vertices = gridSet n := by rfl

/-- A proper grid polygon is a simple $n^2$-gon on $\mathcal{A}_n$ with no straight angles
(every triple of consecutive vertices is affinely independent). -/
def IsProperGridPolygon (n : ℕ) (L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n)) : Prop :=
  IsGridPolygon n L ∧
    ∀ i : Fin (n * n),
      AffineIndependent ℝ
        ![L i, L (finRotate (n * n) i), L (finRotate (n * n) (finRotate (n * n) i))]

lemma isProperGridPolygon_def (n : ℕ) (L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n)) :
    IsProperGridPolygon n L ↔
      IsGridPolygon n L ∧
        ∀ i : Fin (n * n),
          AffineIndependent ℝ
            ![L i, L (finRotate (n * n) i), L (finRotate (n * n) (finRotate (n * n) i))] := by
  rfl

lemma isProperGridPolygon_iff_hasNondegenerateVertices {n : ℕ} [NeZero (n * n)]
    {L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n)} :
    IsProperGridPolygon n L ↔ IsGridPolygon n L ∧ L.HasNondegenerateVertices ℝ := by
  rcases eq_or_ne (n * n) 1 with h1 | hne1
  · have hn1 : n = 1 := by nlinarith
    subst hn1
    constructor
    · rintro ⟨_, hind⟩
      exfalso
      have h0 : L (0 : Fin 1) = L (finRotate 1 (0 : Fin 1)) := by congr 1
      exact (hind 0).injective.ne (by decide : (0 : Fin 3) ≠ 1) (by simp [h0])
    · rintro ⟨_, hnd⟩
      exfalso
      have h0 : L (0 : Fin 1) = L ((0 : Fin 1) + 1) := by congr 1
      exact (hnd 0).injective.ne (by decide : (0 : Fin 3) ≠ 1) (by simp [h0])
  · have hrot : ∀ i : Fin (n * n), finRotate (n * n) i = i + 1 := by
      intro i
      rw [finRotate_apply]
    have h2 : ∀ i : Fin (n * n), i + 1 + 1 = i + 2 := fun i ↦ by
      have h12 : (1 : Fin (n * n)) + 1 = 2 := by
        rw [Fin.ext_iff, Fin.val_add]
        simp [Fin.coe_ofNat_eq_mod]
      rw [add_assoc, h12]
    constructor
    · rintro ⟨hgrid, hind⟩
      refine ⟨hgrid, fun i ↦ ?_⟩
      simpa [hrot, h2] using hind i
    · rintro ⟨hgrid, hnd⟩
      refine ⟨hgrid, fun i ↦ ?_⟩
      simpa [hrot, h2] using hnd i

/-- Any grid polygon visits its vertices injectively. -/
lemma IsGridPolygon.injective_vertices {n : ℕ}
    {L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n)} (hL : IsGridPolygon n L) :
    Function.Injective L.vertices := by
  classical
  have hrange : Set.range L.vertices = gridSet n := ((isGridPolygon_def n L).mp hL).2
  have hncard : (Set.range L.vertices).ncard = n * n := by
    rw [hrange, gridSet_def, Set.ncard_image_of_injective _ gridPoint_injective,
      Set.ncard_coe_finset, card_gridFinset]
  have hfin : (Finset.univ.image L.vertices).card =
      (Finset.univ : Finset (Fin (n * n))).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ, hncard,
      Finset.card_fin]
  have hinj : Set.InjOn L.vertices Set.univ := by
    simpa [Finset.coe_univ] using Finset.card_image_iff.mp hfin
  exact Set.injOn_univ.mp hinj

/-- Every vertex of a grid polygon comes from a unique point in `gridFinset n`. -/
lemma IsGridPolygon.exists_unique_coord {n : ℕ}
    {L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n)} (hL : IsGridPolygon n L) (i : Fin (n * n)) :
    ∃! p ∈ gridFinset n, gridPoint p = L i := by
  have hmem : L i ∈ gridSet n := ((isGridPolygon_def n L).mp hL).2 ▸ Set.mem_range_self i
  rcases (mem_gridSet_iff).mp hmem with ⟨p, hp, hgp⟩
  exact ⟨p, ⟨hp, hgp⟩, fun q ⟨_, hq⟩ ↦ gridPoint_injective (hq.trans hgp.symm)⟩

/-- For any grid polygon, there exists a bijection `Fin (n * n) → ℤ × ℤ` onto `gridFinset n`. -/
lemma IsGridPolygon.exists_coord_fun {n : ℕ}
    {L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n)} (hL : IsGridPolygon n L) :
    ∃ v : Fin (n * n) → ℤ × ℤ,
      Function.Injective v ∧ (∀ i, v i ∈ gridFinset n) ∧ L = gridPolygon v := by
  choose v hv using fun i ↦ (hL.exists_unique_coord i).exists
  refine ⟨v, ?_, fun i ↦ (hv i).1, ?_⟩
  · intro i j hij
    apply hL.injective_vertices
    rw [← (hv i).2, ← (hv j).2, hij]
  · cases L
    congr 1
    funext i
    exact (hv i).2.symm

/-- Integer squared edge-length sum of a lattice cycle `v : Fin N → ℤ × ℤ`. -/
def gridSqSum {N : ℕ} (v : Fin N → ℤ × ℤ) : ℕ :=
  ∑ i : Fin N, (((v (finRotate N i)).1 - (v i).1).natAbs ^ 2 +
    ((v (finRotate N i)).2 - (v i).2).natAbs ^ 2)

lemma gridSqSum_def {N : ℕ} (v : Fin N → ℤ × ℤ) :
    gridSqSum v = ∑ i : Fin N, (((v (finRotate N i)).1 - (v i).1).natAbs ^ 2 +
      ((v (finRotate N i)).2 - (v i).2).natAbs ^ 2) := by rfl

/-- Sum of squared Euclidean edge lengths $s(L) = \sum_{i=1}^{n^2} \|a_{i+1} - a_i\|^2$. -/
noncomputable def sqEdgeSum {n : ℕ} (L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n)) : ℝ :=
  ∑ i : Fin (n * n), ‖L (finRotate (n * n) i) - L i‖ ^ 2

lemma sqEdgeSum_def {n : ℕ} (L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n)) :
    sqEdgeSum L = ∑ i : Fin (n * n), ‖L (finRotate (n * n) i) - L i‖ ^ 2 := by rfl

@[simp]
lemma sqEdgeSum_gridPolygon {n : ℕ} (v : Fin (n * n) → ℤ × ℤ) :
    sqEdgeSum (gridPolygon v) = (gridSqSum v : ℝ) := by
  have hsq : ∀ x : ℤ, (x.natAbs : ℝ) ^ 2 = (x : ℝ) ^ 2 := fun x ↦ by
    rw [← Int.cast_natCast x.natAbs, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  rw [sqEdgeSum_def, gridSqSum_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gridPolygon_apply, gridPolygon_apply, norm_sq_gridPoint_sub, hsq, hsq]

/-- Every `IsGridPolygon` has an integer `sqEdgeSum` bounded by `2 * n ^ 4`. -/
lemma IsGridPolygon.exists_nat_sqEdgeSum_le {n : ℕ}
    {L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n)} (hL : IsGridPolygon n L) :
    ∃ m : ℕ, (m : ℝ) = sqEdgeSum L ∧ m ≤ 2 * (n * n) * (n * n) := by
  obtain ⟨v, _, hmem, rfl⟩ := hL.exists_coord_fun
  refine ⟨gridSqSum v, (sqEdgeSum_gridPolygon v).symm, ?_⟩
  rw [gridSqSum_def]
  have hterm : ∀ i : Fin (n * n),
      ((v (finRotate (n * n) i)).1 - (v i).1).natAbs ^ 2 +
        ((v (finRotate (n * n) i)).2 - (v i).2).natAbs ^ 2 ≤ 2 * (n * n) := by
    intro i
    have hi := mem_gridFinset_iff.mp (hmem i)
    have hj := mem_gridFinset_iff.mp (hmem (finRotate (n * n) i))
    have hdx : ((v (finRotate (n * n) i)).1 - (v i).1).natAbs ≤ n := by omega
    have hdy : ((v (finRotate (n * n) i)).2 - (v i).2).natAbs ≤ n := by omega
    have hdx2 : ((v (finRotate (n * n) i)).1 - (v i).1).natAbs ^ 2 ≤ n * n := by
      simpa [sq] using Nat.mul_le_mul hdx hdx
    have hdy2 : ((v (finRotate (n * n) i)).2 - (v i).2).natAbs ^ 2 ≤ n * n := by
      simpa [sq] using Nat.mul_le_mul hdy hdy
    omega
  calc
    ∑ i : Fin (n * n), (((v (finRotate (n * n) i)).1 - (v i).1).natAbs ^ 2 +
        ((v (finRotate (n * n) i)).2 - (v i).2).natAbs ^ 2)
      ≤ ∑ _i : Fin (n * n), (2 * (n * n)) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 * (n * n) * (n * n) := by simp [Finset.sum_const, mul_comm]

private lemma bddAbove_seqA_set (n : ℕ) :
    BddAbove { m : ℕ | ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n),
      IsGridPolygon n L ∧ (m : ℝ) = sqEdgeSum L } := by
  refine ⟨2 * (n * n) * (n * n), ?_⟩
  rintro m ⟨L, hL, hm⟩
  obtain ⟨k, hk, hle⟩ := hL.exists_nat_sqEdgeSum_le
  have : k = m := Nat.cast_injective (hk.trans hm.symm)
  omega

private lemma bddAbove_seqA0_set (n : ℕ) :
    BddAbove { m : ℕ | ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n),
      IsProperGridPolygon n L ∧ (m : ℝ) = sqEdgeSum L } := by
  refine ⟨2 * (n * n) * (n * n), ?_⟩
  rintro m ⟨L, hL, hm⟩
  have hL' : IsGridPolygon n L := ((isProperGridPolygon_def n L).mp hL).1
  obtain ⟨k, hk, hle⟩ := hL'.exists_nat_sqEdgeSum_le
  have : k = m := Nat.cast_injective (hk.trans hm.symm)
  omega

/-- The sequence $a(n)$: maximum of $s(L)$ over all simple $n^2$-gons on $\mathcal{A}_n$
(and `0` when none exist, i.e. for $n \le 1$). -/
noncomputable def seqA (n : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n),
    IsGridPolygon n L ∧ (m : ℝ) = sqEdgeSum L }

lemma seqA_def (n : ℕ) :
    seqA n = sSup { m : ℕ | ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n),
      IsGridPolygon n L ∧ (m : ℝ) = sqEdgeSum L } := by rfl

/-- The sequence $a_0(n)$: maximum of $s(L)$ over all proper simple $n^2$-gons on
$\mathcal{A}_n$ (and `0` when none exist). -/
noncomputable def seqA0 (n : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n),
    IsProperGridPolygon n L ∧ (m : ℝ) = sqEdgeSum L }

lemma seqA0_def (n : ℕ) :
    seqA0 n = sSup { m : ℕ | ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n),
      IsProperGridPolygon n L ∧ (m : ℝ) = sqEdgeSum L } := by rfl

/-- Any simple grid polygon bounds `seqA n` from below. -/
lemma sqEdgeSum_le_seqA {n : ℕ} {L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n)}
    (hL : IsGridPolygon n L) : sqEdgeSum L ≤ (seqA n : ℝ) := by
  obtain ⟨m, hm, _⟩ := hL.exists_nat_sqEdgeSum_le
  have hmem : m ∈ { k : ℕ | ∃ L', IsGridPolygon n L' ∧ (k : ℝ) = sqEdgeSum L' } := ⟨L, hL, hm⟩
  have hle : m ≤ seqA n := le_csSup (bddAbove_seqA_set n) hmem
  rw [← hm]
  exact_mod_cast hle

/-- Integer lower bound helper for `seqA n`. -/
lemma le_seqA_of_gridCycle {n : ℕ} (v : Fin (n * n) → ℤ × ℤ)
    (hL : IsGridPolygon n (gridPolygon v)) : gridSqSum v ≤ seqA n := by
  have h := sqEdgeSum_le_seqA hL
  rw [sqEdgeSum_gridPolygon] at h
  exact_mod_cast h

/-- Any proper grid polygon bounds `seqA0 n` from below. -/
lemma sqEdgeSum_le_seqA0 {n : ℕ} {L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n)}
    (hL : IsProperGridPolygon n L) : sqEdgeSum L ≤ (seqA0 n : ℝ) := by
  have hgrid : IsGridPolygon n L := ((isProperGridPolygon_def n L).mp hL).1
  obtain ⟨m, hm, _⟩ := hgrid.exists_nat_sqEdgeSum_le
  have hmem : m ∈ { k : ℕ | ∃ L', IsProperGridPolygon n L' ∧ (k : ℝ) = sqEdgeSum L' } :=
    ⟨L, hL, hm⟩
  have hle : m ≤ seqA0 n := le_csSup (bddAbove_seqA0_set n) hmem
  rw [← hm]
  exact_mod_cast hle

/-- Integer lower bound helper for `seqA0 n`. -/
lemma le_seqA0_of_gridCycle {n : ℕ} (v : Fin (n * n) → ℤ × ℤ)
    (hL : IsProperGridPolygon n (gridPolygon v)) : gridSqSum v ≤ seqA0 n := by
  have h := sqEdgeSum_le_seqA0 hL
  rw [sqEdgeSum_gridPolygon] at h
  exact_mod_cast h

/-- If any grid polygon exists, `seqA n` is attained by a grid polygon. -/
lemma exists_isGridPolygon_eq_seqA {n : ℕ}
    (hne : ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n), IsGridPolygon n L) :
    ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n),
      IsGridPolygon n L ∧ sqEdgeSum L = (seqA n : ℝ) := by
  obtain ⟨L₀, hL₀⟩ := hne
  obtain ⟨m₀, hm₀, _⟩ := hL₀.exists_nat_sqEdgeSum_le
  let S : Set ℕ := { m : ℕ | ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n),
    IsGridPolygon n L ∧ (m : ℝ) = sqEdgeSum L }
  have hSne : S.Nonempty := ⟨m₀, L₀, hL₀, hm₀⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hSne (bddAbove_seqA_set n)
  rcases hmem with ⟨L, hL, hsum⟩
  exact ⟨L, hL, hsum.symm⟩

/-- Upper bound on `sqEdgeSum` transferred to `seqA n`. -/
lemma seqA_le_of_forall {n B : ℕ}
    (h : ∀ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n),
      IsGridPolygon n L → sqEdgeSum L ≤ (B : ℝ)) : seqA n ≤ B := by
  by_cases hne : ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n), IsGridPolygon n L
  · obtain ⟨L, hL, hsum⟩ := exists_isGridPolygon_eq_seqA hne
    have := h L hL
    rw [hsum] at this
    exact_mod_cast this
  · have hS : { m : ℕ | ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n),
        IsGridPolygon n L ∧ (m : ℝ) = sqEdgeSum L } = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨L, hL, -⟩
      exact hne ⟨L, hL⟩
    rw [seqA_def, hS, csSup_empty]
    exact Nat.zero_le B

lemma seqA0_le_seqA (n : ℕ) : seqA0 n ≤ seqA n := by
  by_cases hne : ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n), IsProperGridPolygon n L
  · obtain ⟨L₀, hL₀⟩ := hne
    have hgrid₀ : IsGridPolygon n L₀ := ((isProperGridPolygon_def n L₀).mp hL₀).1
    obtain ⟨m₀, hm₀, _⟩ := hgrid₀.exists_nat_sqEdgeSum_le
    let S₀ : Set ℕ := { m : ℕ | ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n),
      IsProperGridPolygon n L ∧ (m : ℝ) = sqEdgeSum L }
    have hmem : sSup S₀ ∈ S₀ := Nat.sSup_mem ⟨m₀, L₀, hL₀, hm₀⟩ (bddAbove_seqA0_set n)
    rcases hmem with ⟨L, hL, hsum⟩
    have hL' : IsGridPolygon n L := ((isProperGridPolygon_def n L).mp hL).1
    have hle := sqEdgeSum_le_seqA hL'
    rw [← hsum] at hle
    change ((sSup S₀ : ℕ) : ℝ) ≤ (seqA n : ℝ) at hle
    exact_mod_cast hle
  · have hS₀ : { m : ℕ | ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n),
        IsProperGridPolygon n L ∧ (m : ℝ) = sqEdgeSum L } = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨L, hL, -⟩
      exact hne ⟨L, hL⟩
    rw [seqA0_def, hS₀, csSup_empty]
    exact Nat.zero_le (seqA n)

@[simp]
lemma seqA_zero : seqA 0 = 0 := by
  refine Nat.le_zero.mp (seqA_le_of_forall fun L _ ↦ ?_)
  rw [sqEdgeSum_def]
  simp

@[simp]
lemma seqA_one : seqA 1 = 0 := by
  refine Nat.le_zero.mp (seqA_le_of_forall fun L hL ↦ ?_)
  exfalso
  have hsim : L.IsSimple ℝ := ((isGridPolygon_def 1 L).mp hL).1
  have : NeZero (1 * 1) := ⟨by decide⟩
  have h3 := hsim.three_le
  omega

@[simp]
lemma seqA0_zero : seqA0 0 = 0 :=
  Nat.le_zero.mp ((seqA0_le_seqA 0).trans (by simp))

@[simp]
lemma seqA0_one : seqA0 1 = 0 :=
  Nat.le_zero.mp ((seqA0_le_seqA 1).trans (by simp))

/-! ### Integer lattice geometry, primitivity, and simplicity -/

/-- Twice the signed area (2D cross product) of `(b - a)` and `(c - a)` in `ℤ × ℤ`. -/
def latticeCross (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

lemma latticeCross_def (a b c : ℤ × ℤ) :
    latticeCross a b c = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := by rfl

lemma latticeCross_swap_right (a b c : ℤ × ℤ) :
    latticeCross a b c = -latticeCross a c b := by
  rw [latticeCross_def, latticeCross_def]
  ring

lemma latticeCross_cycle (a b c : ℤ × ℤ) :
    latticeCross a b c = latticeCross b c a := by
  rw [latticeCross_def, latticeCross_def]
  ring

lemma latticeCross_sub_eq (a b c d : ℤ × ℤ) :
    latticeCross c d b - latticeCross c d a =
      -((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) := by
  rw [latticeCross_def, latticeCross_def]
  ring

/-- A lattice step `u → w` is primitive when `gcd(|w.1 - u.1|, |w.2 - u.2|) = 1`. -/
def IsPrimitiveStep (u w : ℤ × ℤ) : Prop :=
  Int.gcd (w.1 - u.1) (w.2 - u.2) = 1

lemma isPrimitiveStep_def (u w : ℤ × ℤ) :
    IsPrimitiveStep u w ↔ Int.gcd (w.1 - u.1) (w.2 - u.2) = 1 := by rfl

lemma isPrimitiveStep_of_abs_dx_eq_one {u w : ℤ × ℤ} (h : (w.1 - u.1).natAbs = 1) :
    IsPrimitiveStep u w := by
  rw [isPrimitiveStep_def, Int.gcd_def, h, Nat.gcd_one_left]

lemma isPrimitiveStep_of_abs_dy_eq_one {u w : ℤ × ℤ} (h : (w.2 - u.2).natAbs = 1) :
    IsPrimitiveStep u w := by
  rw [isPrimitiveStep_def, Int.gcd_def, h, Nat.gcd_one_right]

lemma IsPrimitiveStep.ne {u w : ℤ × ℤ} (h : IsPrimitiveStep u w) : u ≠ w := by
  intro heq
  subst heq
  rw [isPrimitiveStep_def] at h
  simp at h

/-- Two lattice segments `[a, b]` and `[c, d]` cross strictly in their open interiors. -/
def LatticeSegmentsCross (a b c d : ℤ × ℤ) : Prop :=
  latticeCross c d a * latticeCross c d b < 0 ∧ latticeCross a b c * latticeCross a b d < 0

lemma latticeSegmentsCross_def (a b c d : ℤ × ℤ) :
    LatticeSegmentsCross a b c d ↔
      latticeCross c d a * latticeCross c d b < 0 ∧
        latticeCross a b c * latticeCross a b d < 0 := by rfl

private lemma euclid2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext k
  fin_cases k
  · exact h0
  · exact h1

private lemma lineMap_gridPoint_zero (a b : ℤ × ℤ) (t : ℝ) :
    AffineMap.lineMap (gridPoint a) (gridPoint b) t 0 = (1 - t) * a.1 + t * b.1 := by
  simp [AffineMap.lineMap_apply_module, smul_eq_mul]

private lemma lineMap_gridPoint_one (a b : ℤ × ℤ) (t : ℝ) :
    AffineMap.lineMap (gridPoint a) (gridPoint b) t 1 = (1 - t) * a.2 + t * b.2 := by
  simp [AffineMap.lineMap_apply_module, smul_eq_mul]

private lemma mem_affineSegment_coords {u w : ℤ × ℤ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ affineSegment ℝ (gridPoint u) (gridPoint w)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      x 0 = (u.1 : ℝ) + t * ((w.1 : ℝ) - (u.1 : ℝ)) ∧
      x 1 = (u.2 : ℝ) + t * ((w.2 : ℝ) - (u.2 : ℝ)) := by
  rcases hx with ⟨t, ht, hxt⟩
  refine ⟨t, ht, ?_, ?_⟩
  · have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hxt
    rw [lineMap_gridPoint_zero] at this
    linarith
  · have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hxt
    rw [lineMap_gridPoint_one] at this
    linarith

private lemma primitive_collinear_mul_eq {dx dy ax ay : ℤ} (hgcd : Int.gcd dx dy = 1)
    (hcross : ax * dy = ay * dx) : ∃ k : ℤ, ax = k * dx ∧ ay = k * dy := by
  have hcop : IsCoprime dx dy := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  have hdvd_x : dx ∣ ax := by
    have hmul : dx ∣ dy * ax := ⟨ay, by linarith⟩
    exact hcop.dvd_of_dvd_mul_left hmul
  have hdvd_y : dy ∣ ay := by
    have hmul : dy ∣ dx * ay := ⟨ax, by linarith⟩
    exact hcop.symm.dvd_of_dvd_mul_left hmul
  rcases hdvd_x with ⟨kx, hkx⟩
  rcases hdvd_y with ⟨ky, hky⟩
  by_cases hdx0 : dx = 0
  · subst hdx0
    have hax0 : ax = 0 := by simpa using hkx
    refine ⟨ky, ?_, by linarith⟩
    simp [hax0]
  · refine ⟨kx, by linarith, ?_⟩
    have hky' : kx * dy * dx = ky * dy * dx := by
      calc
        kx * dy * dx = (dx * kx) * dy := by ring
        _ = ax * dy := by rw [← hkx]
        _ = ay * dx := hcross
        _ = (dy * ky) * dx := by rw [← hky]
        _ = ky * dy * dx := by ring
    have hkxdy : kx * dy = ky * dy := mul_right_cancel₀ hdx0 hky'
    linarith

/-- On a primitive lattice segment, the only integer lattice points are its endpoints. -/
lemma mem_affineSegment_gridPoint_iff {u w z : ℤ × ℤ} (hprim : IsPrimitiveStep u w) :
    gridPoint z ∈ affineSegment ℝ (gridPoint u) (gridPoint w) ↔ z = u ∨ z = w := by
  constructor
  · intro hz
    obtain ⟨t, ht, h0, h1⟩ := mem_affineSegment_coords hz
    simp only [gridPoint_apply_zero, gridPoint_apply_one] at h0 h1
    have hcrossR : ((z.1 - u.1 : ℤ) : ℝ) * ((w.2 - u.2 : ℤ) : ℝ) =
        ((z.2 - u.2 : ℤ) : ℝ) * ((w.1 - u.1 : ℤ) : ℝ) := by
      push_cast
      rw [h0, h1]
      ring
    have hcrossZ : (z.1 - u.1) * (w.2 - u.2) = (z.2 - u.2) * (w.1 - u.1) := by
      exact_mod_cast hcrossR
    rw [isPrimitiveStep_def] at hprim
    obtain ⟨k, hkx, hky⟩ := primitive_collinear_mul_eq hprim hcrossZ
    have hk_eq_t : (k : ℝ) = t := by
      have h0' : (k : ℝ) * ((w.1 - u.1 : ℤ) : ℝ) = t * ((w.1 - u.1 : ℤ) : ℝ) := by
        have : ((z.1 - u.1 : ℤ) : ℝ) = (k : ℝ) * ((w.1 - u.1 : ℤ) : ℝ) := by
          exact_mod_cast hkx
        push_cast at this ⊢
        linarith
      have h1' : (k : ℝ) * ((w.2 - u.2 : ℤ) : ℝ) = t * ((w.2 - u.2 : ℤ) : ℝ) := by
        have : ((z.2 - u.2 : ℤ) : ℝ) = (k : ℝ) * ((w.2 - u.2 : ℤ) : ℝ) := by
          exact_mod_cast hky
        push_cast at this ⊢
        linarith
      by_cases hdx : w.1 - u.1 = 0
      · have hdy : w.2 - u.2 ≠ 0 := by
          intro h0
          rw [hdx, h0] at hprim
          simp at hprim
        have hdyR : ((w.2 - u.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdy
        exact mul_right_cancel₀ hdyR h1'
      · have hdxR : ((w.1 - u.1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdx
        exact mul_right_cancel₀ hdxR h0'
    have hk_bounds : 0 ≤ k ∧ k ≤ 1 := by
      rw [← hk_eq_t] at ht
      exact ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · left; ext <;> omega
    · right; ext <;> omega
  · rintro (rfl | rfl)
    · exact left_mem_affineSegment ℝ _ _
    · exact right_mem_affineSegment ℝ _ _

private lemma lineMap_cross_eq {a b c d : ℤ × ℤ} {t : ℝ} :
    ((d.1 - c.1 : ℤ) : ℝ) * (AffineMap.lineMap (gridPoint a) (gridPoint b) t 1 - c.2) -
      ((d.2 - c.2 : ℤ) : ℝ) * (AffineMap.lineMap (gridPoint a) (gridPoint b) t 0 - c.1) =
      (1 - t) * (latticeCross c d a : ℝ) + t * (latticeCross c d b : ℝ) := by
  rw [lineMap_gridPoint_zero, lineMap_gridPoint_one, latticeCross_def, latticeCross_def]
  push_cast
  ring

private lemma collinear_proj_eq {ux uy dx dy : ℝ} (hDpos : 0 < ux ^ 2 + uy ^ 2)
    (hcross : ux * dy = uy * dx) :
    let γ : ℝ := (ux * dx + uy * dy) / (ux ^ 2 + uy ^ 2)
    dx = γ * ux ∧ dy = γ * uy := by
  intro γ
  have hD : ux ^ 2 + uy ^ 2 ≠ 0 := hDpos.ne'
  constructor
  · dsimp [γ]
    rw [div_mul_eq_mul_div, eq_div_iff hD]
    calc
      dx * (ux ^ 2 + uy ^ 2) = ux * (ux * dx) + (uy * dx) * uy := by ring
      _ = ux * (ux * dx) + (ux * dy) * uy := by rw [← hcross]
      _ = (ux * dx + uy * dy) * ux := by ring
  · dsimp [γ]
    rw [div_mul_eq_mul_div, eq_div_iff hD]
    calc
      dy * (ux ^ 2 + uy ^ 2) = (ux * dy) * ux + uy * (uy * dy) := by ring
      _ = (uy * dx) * ux + uy * (uy * dy) := by rw [hcross]
      _ = (ux * dx + uy * dy) * uy := by ring

private lemma collinear_open_overlap_cases {a b c d : ℤ × ℤ} {t s : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hne : a ≠ b) (hneqcd : c ≠ d)
    (hpt : AffineMap.lineMap (gridPoint a) (gridPoint b) t =
      AffineMap.lineMap (gridPoint c) (gridPoint d) s)
    (hca : latticeCross a b c = 0) (hda : latticeCross a b d = 0) :
    gridPoint c ∈ affineSegment ℝ (gridPoint a) (gridPoint b) ∨
      gridPoint d ∈ affineSegment ℝ (gridPoint a) (gridPoint b) ∨
      gridPoint a ∈ affineSegment ℝ (gridPoint c) (gridPoint d) ∨
      gridPoint b ∈ affineSegment ℝ (gridPoint c) (gridPoint d) := by
  have h0 : (1 - t) * a.1 + t * b.1 = (1 - s) * c.1 + s * d.1 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hpt
    rwa [lineMap_gridPoint_zero, lineMap_gridPoint_zero] at this
  have h1 : (1 - t) * a.2 + t * b.2 = (1 - s) * c.2 + s * d.2 := by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hpt
    rwa [lineMap_gridPoint_one, lineMap_gridPoint_one] at this
  let ux : ℝ := (b.1 : ℝ) - a.1
  let uy : ℝ := (b.2 : ℝ) - a.2
  have hDpos : 0 < ux ^ 2 + uy ^ 2 := by
    have hneq : ux ≠ 0 ∨ uy ≠ 0 := by
      by_contra h
      push Not at h
      dsimp [ux, uy] at h
      exact hne (Prod.ext (Int.cast_injective (α := ℝ) (by linarith [h.1]))
        (Int.cast_injective (α := ℝ) (by linarith [h.2])))
    rcases hneq with h | h <;> positivity
  have hcaR : ux * ((c.2 : ℝ) - a.2) = uy * ((c.1 : ℝ) - a.1) := by
    have : (latticeCross a b c : ℝ) = 0 := by exact_mod_cast hca
    rw [latticeCross_def] at this; push_cast at this; dsimp [ux, uy]; linarith
  have hdaR : ux * ((d.2 : ℝ) - a.2) = uy * ((d.1 : ℝ) - a.1) := by
    have : (latticeCross a b d : ℝ) = 0 := by exact_mod_cast hda
    rw [latticeCross_def] at this; push_cast at this; dsimp [ux, uy]; linarith
  obtain ⟨hc0, hc1⟩ := collinear_proj_eq hDpos hcaR
  obtain ⟨hd0, hd1⟩ := collinear_proj_eq hDpos hdaR
  set α : ℝ := (ux * ((c.1 : ℝ) - a.1) + uy * ((c.2 : ℝ) - a.2)) / (ux ^ 2 + uy ^ 2)
  set β : ℝ := (ux * ((d.1 : ℝ) - a.1) + uy * ((d.2 : ℝ) - a.2)) / (ux ^ 2 + uy ^ 2)
  have ht_eq : t = (1 - s) * α + s * β := by
    have hx : t * ux = ((1 - s) * α + s * β) * ux := by
      calc
        t * ux = (1 - t) * a.1 + t * b.1 - a.1 := by dsimp [ux]; ring
        _ = (1 - s) * c.1 + s * d.1 - a.1 := by linarith
        _ = (1 - s) * (c.1 - a.1) + s * (d.1 - a.1) := by ring
        _ = ((1 - s) * α + s * β) * ux := by rw [hc0, hd0]; ring
    have hy : t * uy = ((1 - s) * α + s * β) * uy := by
      calc
        t * uy = (1 - t) * a.2 + t * b.2 - a.2 := by dsimp [uy]; ring
        _ = (1 - s) * c.2 + s * d.2 - a.2 := by linarith
        _ = (1 - s) * (c.2 - a.2) + s * (d.2 - a.2) := by ring
        _ = ((1 - s) * α + s * β) * uy := by rw [hc1, hd1]; ring
    by_cases hux : ux = 0
    · have huy : uy ≠ 0 := by
        intro h0'; dsimp [ux, uy] at hux h0'
        exact hne (Prod.ext (Int.cast_injective (α := ℝ) (by linarith [hux]))
          (Int.cast_injective (α := ℝ) (by linarith [h0'])))
      exact mul_right_cancel₀ huy hy
    · exact mul_right_cancel₀ hux hx
  have hαβ_ne : α ≠ β := by
    intro heq
    rw [heq] at hc0 hc1
    exact hneqcd (Prod.ext (Int.cast_injective (α := ℝ) (by linarith [hc0, hd0]))
      (Int.cast_injective (α := ℝ) (by linarith [hc1, hd1])))
  have mem_ab : ∀ {p : ℤ × ℤ} {γ : ℝ}, (p.1 : ℝ) - a.1 = γ * ux → (p.2 : ℝ) - a.2 = γ * uy →
      0 ≤ γ → γ ≤ 1 → gridPoint p ∈ affineSegment ℝ (gridPoint a) (gridPoint b) := by
    intro p γ hp0 hp1 h0' h1'
    refine ⟨γ, ⟨h0', h1'⟩, euclid2_ext ?_ ?_⟩
    · rw [lineMap_gridPoint_zero, gridPoint_apply_zero]; dsimp [ux] at hp0; linarith
    · rw [lineMap_gridPoint_one, gridPoint_apply_one]; dsimp [uy] at hp1; linarith
  have mem_cd : ∀ {p : ℤ × ℤ} {γ : ℝ}, (p.1 : ℝ) - a.1 = γ * ux → (p.2 : ℝ) - a.2 = γ * uy →
      (min α β ≤ γ ∧ γ ≤ max α β) →
      gridPoint p ∈ affineSegment ℝ (gridPoint c) (gridPoint d) := by
    intro p γ hp0 hp1 ⟨hmin, hmax⟩
    let u : ℝ := (γ - α) / (β - α)
    have hden : β - α ≠ 0 := sub_ne_zero.mpr hαβ_ne.symm
    have hu01 : 0 ≤ u ∧ u ≤ 1 := by
      rcases le_total α β with hle | hle
      · rw [min_eq_left hle] at hmin; rw [max_eq_right hle] at hmax
        have hpos : 0 < β - α := lt_of_le_of_ne (sub_nonneg.mpr hle) hden.symm
        exact ⟨div_nonneg (sub_nonneg.mpr hmin) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
      · rw [min_eq_right hle] at hmin; rw [max_eq_left hle] at hmax
        have hneg : 0 < α - β := lt_of_le_of_ne (sub_nonneg.mpr hle) (sub_ne_zero.mpr hαβ_ne).symm
        have hu_eq : u = (α - γ) / (α - β) := by dsimp [u]; field_simp; ring
        rw [hu_eq]
        exact ⟨div_nonneg (sub_nonneg.mpr hmax) hneg.le, (div_le_one hneg).mpr (by linarith)⟩
    have hγ : (1 - u) * α + u * β = γ := by dsimp [u]; field_simp [hden]; ring
    refine ⟨u, hu01, euclid2_ext ?_ ?_⟩
    · rw [lineMap_gridPoint_zero, gridPoint_apply_zero]
      have : (1 - u) * (c.1 : ℝ) + u * d.1 - a.1 = ((1 - u) * α + u * β) * ux := by
        calc
          (1 - u) * c.1 + u * d.1 - a.1 = (1 - u) * (c.1 - a.1) + u * (d.1 - a.1) := by ring
          _ = ((1 - u) * α + u * β) * ux := by rw [hc0, hd0]; ring
      rw [hγ] at this; linarith
    · rw [lineMap_gridPoint_one, gridPoint_apply_one]
      have : (1 - u) * (c.2 : ℝ) + u * d.2 - a.2 = ((1 - u) * α + u * β) * uy := by
        calc
          (1 - u) * c.2 + u * d.2 - a.2 = (1 - u) * (c.2 - a.2) + u * (d.2 - a.2) := by ring
          _ = ((1 - u) * α + u * β) * uy := by rw [hc1, hd1]; ring
      rw [hγ] at this; linarith
  by_cases hα : 0 ≤ α ∧ α ≤ 1
  · exact Or.inl (mem_ab hc0 hc1 hα.1 hα.2)
  · by_cases hβ : 0 ≤ β ∧ β ≤ 1
    · exact Or.inr (Or.inl (mem_ab hd0 hd1 hβ.1 hβ.2))
    · have hlt0_or_gt1 : ∀ x : ℝ, ¬ (0 ≤ x ∧ x ≤ 1) → x < 0 ∨ 1 < x := fun x hx ↦ by
        rcases lt_or_ge x 0 with h | h
        · exact Or.inl h
        · exact Or.inr (lt_of_not_ge fun h1' ↦ hx ⟨h, h1'⟩)
      rcases hlt0_or_gt1 α hα with hα0 | hα1 <;> rcases hlt0_or_gt1 β hβ with hβ0 | hβ1
      · exfalso; nlinarith
      · refine Or.inr (Or.inr (Or.inl (mem_cd (γ := 0) (by simp) (by simp) ⟨?_, ?_⟩)))
        · exact min_le_of_left_le hα0.le
        · exact le_max_of_le_right (by linarith)
      · refine Or.inr (Or.inr (Or.inl (mem_cd (γ := 0) (by simp) (by simp) ⟨?_, ?_⟩)))
        · exact min_le_of_right_le hβ0.le
        · exact le_max_of_le_left (by linarith)
      · exfalso; nlinarith

lemma isPrimitiveStep_symm {u w : ℤ × ℤ} (h : IsPrimitiveStep u w) : IsPrimitiveStep w u := by
  rw [isPrimitiveStep_def, Int.gcd_def] at h ⊢
  have h1 : (u.1 - w.1).natAbs = (w.1 - u.1).natAbs := by omega
  have h2 : (u.2 - w.2).natAbs = (w.2 - u.2).natAbs := by omega
  rw [h1, h2]
  exact h

private lemma primitiveStep_pos_proportional_eq {u₁ w₁ u₂ w₂ : ℤ × ℤ} {c₁ c₂ : ℝ}
    (hp₁ : IsPrimitiveStep u₁ w₁) (hp₂ : IsPrimitiveStep u₂ w₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hx : c₁ * ((w₁.1 - u₁.1 : ℤ) : ℝ) = c₂ * ((w₂.1 - u₂.1 : ℤ) : ℝ))
    (hy : c₁ * ((w₁.2 - u₁.2 : ℤ) : ℝ) = c₂ * ((w₂.2 - u₂.2 : ℤ) : ℝ)) :
    w₁.1 - u₁.1 = w₂.1 - u₂.1 ∧ w₁.2 - u₁.2 = w₂.2 - u₂.2 := by
  have hc₁₂ : 0 < c₁ * c₂ := mul_pos hc₁ hc₂
  have hcrossR : (c₁ * c₂) * ((w₁.1 - u₁.1 : ℤ) : ℝ) * ((w₂.2 - u₂.2 : ℤ) : ℝ) =
      (c₁ * c₂) * ((w₁.2 - u₁.2 : ℤ) : ℝ) * ((w₂.1 - u₂.1 : ℤ) : ℝ) := by
    calc
      (c₁ * c₂) * (w₁.1 - u₁.1 : ℤ) * (w₂.2 - u₂.2 : ℤ) =
          (c₁ * (w₁.1 - u₁.1 : ℤ)) * (c₂ * (w₂.2 - u₂.2 : ℤ)) := by ring
      _ = (c₂ * (w₂.1 - u₂.1 : ℤ)) * (c₁ * (w₁.2 - u₁.2 : ℤ)) := by rw [hx, hy]
      _ = (c₁ * c₂) * (w₁.2 - u₁.2 : ℤ) * (w₂.1 - u₂.1 : ℤ) := by ring
  have hcrossR' : ((w₁.1 - u₁.1 : ℤ) : ℝ) * ((w₂.2 - u₂.2 : ℤ) : ℝ) =
      ((w₁.2 - u₁.2 : ℤ) : ℝ) * ((w₂.1 - u₂.1 : ℤ) : ℝ) := by
    nlinarith
  have hcrossZ : (w₁.1 - u₁.1) * (w₂.2 - u₂.2) = (w₁.2 - u₁.2) * (w₂.1 - u₂.1) := by
    exact_mod_cast hcrossR'
  rw [isPrimitiveStep_def] at hp₁ hp₂
  obtain ⟨k, hk₁, hk₂⟩ := primitive_collinear_mul_eq hp₂ hcrossZ
  have hgcd1 : Int.gcd (k * (w₂.1 - u₂.1)) (k * (w₂.2 - u₂.2)) = 1 := by
    rwa [← hk₁, ← hk₂]
  have hkabs : k.natAbs = 1 := by
    have hmul : Int.gcd (k * (w₂.1 - u₂.1)) (k * (w₂.2 - u₂.2)) =
        k.natAbs * Int.gcd (w₂.1 - u₂.1) (w₂.2 - u₂.2) := by
      simp [Int.gcd_def, Int.natAbs_mul, Nat.gcd_mul_left]
    rw [hmul, hp₂, mul_one] at hgcd1
    exact hgcd1
  have hk_real : c₁ * (k : ℝ) = c₂ := by
    have hx' : (c₁ * (k : ℝ) - c₂) * ((w₂.1 - u₂.1 : ℤ) : ℝ) = 0 := by
      have : ((w₁.1 - u₁.1 : ℤ) : ℝ) = (k : ℝ) * ((w₂.1 - u₂.1 : ℤ) : ℝ) := by exact_mod_cast hk₁
      rw [this] at hx; linarith
    have hy' : (c₁ * (k : ℝ) - c₂) * ((w₂.2 - u₂.2 : ℤ) : ℝ) = 0 := by
      have : ((w₁.2 - u₁.2 : ℤ) : ℝ) = (k : ℝ) * ((w₂.2 - u₂.2 : ℤ) : ℝ) := by exact_mod_cast hk₂
      rw [this] at hy; linarith
    by_cases hdx : w₂.1 - u₂.1 = 0
    · have hdy : w₂.2 - u₂.2 ≠ 0 := by
        intro h0
        rw [hdx, h0] at hp₂
        simp at hp₂
      have hdyR : ((w₂.2 - u₂.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdy
      exact sub_eq_zero.mp ((mul_eq_zero.mp hy').resolve_right hdyR)
    · have hdxR : ((w₂.1 - u₂.1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdx
      exact sub_eq_zero.mp ((mul_eq_zero.mp hx').resolve_right hdxR)
  have hk_pos : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := by nlinarith
    exact Int.cast_pos.mp this
  have hk_one : k = 1 := by omega
  subst hk_one
  exact ⟨by linarith, by linarith⟩

/-- Integer simplicity criterion: an injective lattice cycle of length `N ≥ 3` with primitive
edges (`IsPrimitiveStep`) and no strictly crossing edge pairs (`¬ LatticeSegmentsCross`)
defines a simple `Polygon` over `ℝ`. -/
theorem isSimple_gridPolygon_of_primitive {N : ℕ} (hN : 3 ≤ N) (v : Fin N → ℤ × ℤ)
    (hinj : Function.Injective v)
    (hprim : ∀ i : Fin N, IsPrimitiveStep (v i) (v (finRotate N i)))
    (hnocross : ∀ i j : Fin N, i ≠ j →
      ¬ LatticeSegmentsCross (v i) (v (finRotate N i)) (v j) (v (finRotate N j))) :
    (gridPolygon v).IsSimple ℝ := by
  have hne : ∀ i : Fin N, gridPolygon v i ≠ gridPolygon v (finRotate N i) := fun i h ↦
    (hprim i).ne (gridPoint_injective h)
  refine ⟨hne, fun i j x hij hxi hxj ↦ ?_⟩
  rcases hxi with ⟨t, ht, hxt⟩
  rcases hxj with ⟨s, hs, hxs⟩
  have hpt : AffineMap.lineMap (gridPoint (v i)) (gridPoint (v (finRotate N i))) t =
      AffineMap.lineMap (gridPoint (v j)) (gridPoint (v (finRotate N j))) s :=
    hxt.trans hxs.symm
  have hmem_j_of_t0 (ht0 : t = 0) :
      x ∈ affineSegment ℝ (gridPoint (v j)) (gridPoint (v (finRotate N j))) ∧
        x = gridPoint (v i) := by
    refine ⟨⟨s, hs, hxs⟩, ?_⟩
    rw [← hxt, ht0, AffineMap.lineMap_apply_zero, gridPolygon_apply]
  have hmem_j_of_t1 (ht1 : t = 1) :
      x ∈ affineSegment ℝ (gridPoint (v j)) (gridPoint (v (finRotate N j))) ∧
        x = gridPoint (v (finRotate N i)) := by
    refine ⟨⟨s, hs, hxs⟩, ?_⟩
    rw [← hxt, ht1, AffineMap.lineMap_apply_one, gridPolygon_apply]
  have hmem_i_of_s0 (hs0 : s = 0) :
      x ∈ affineSegment ℝ (gridPoint (v i)) (gridPoint (v (finRotate N i))) ∧
        x = gridPoint (v j) := by
    refine ⟨⟨t, ht, hxt⟩, ?_⟩
    rw [← hxs, hs0, AffineMap.lineMap_apply_zero, gridPolygon_apply]
  have hmem_i_of_s1 (hs1 : s = 1) :
      x ∈ affineSegment ℝ (gridPoint (v i)) (gridPoint (v (finRotate N i))) ∧
        x = gridPoint (v (finRotate N j)) := by
    refine ⟨⟨t, ht, hxt⟩, ?_⟩
    rw [← hxs, hs1, AffineMap.lineMap_apply_one, gridPolygon_apply]
  by_cases ht0 : t = 0
  · obtain ⟨hxj', hxeq⟩ := hmem_j_of_t0 ht0
    rw [hxeq, mem_affineSegment_gridPoint_iff (hprim j)] at hxj'
    rcases hxj' with hvi | hvi
    · exact absurd (hinj hvi) hij
    · exact .inr ⟨hinj hvi, by simp [hxeq]⟩
  by_cases ht1 : t = 1
  · obtain ⟨hxj', hxeq⟩ := hmem_j_of_t1 ht1
    rw [hxeq, mem_affineSegment_gridPoint_iff (hprim j)] at hxj'
    rcases hxj' with hvi | hvi
    · exact .inl ⟨(hinj hvi).symm, by simp [hxeq, (hinj hvi).symm]⟩
    · exact absurd ((finRotate N).injective (hinj hvi)) hij
  by_cases hs0 : s = 0
  · obtain ⟨hxi', hxeq⟩ := hmem_i_of_s0 hs0
    rw [hxeq, mem_affineSegment_gridPoint_iff (hprim i)] at hxi'
    rcases hxi' with hvj | hvj
    · exact absurd (hinj hvj).symm hij
    · exact .inl ⟨hinj hvj, by simp [hxeq]⟩
  by_cases hs1 : s = 1
  · obtain ⟨hxi', hxeq⟩ := hmem_i_of_s1 hs1
    rw [hxeq, mem_affineSegment_gridPoint_iff (hprim i)] at hxi'
    rcases hxi' with hvj | hvj
    · exact .inr ⟨(hinj hvj).symm, by simp [hxeq, (hinj hvj).symm]⟩
    · exact absurd ((finRotate N).injective (hinj hvj)).symm hij
  have ht0' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have ht1' : t < 1 := lt_of_le_of_ne ht.2 ht1
  have hs0' : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  have hs1' : s < 1 := lt_of_le_of_ne hs.2 hs1
  let a := v i
  let b := v (finRotate N i)
  let c := v j
  let d := v (finRotate N j)
  have h1 : (1 - t) * (latticeCross c d a : ℝ) + t * (latticeCross c d b : ℝ) = 0 := by
    have := lineMap_cross_eq (a := a) (b := b) (c := c) (d := d) (t := t)
    rw [hpt] at this
    have h0' : ((d.1 - c.1 : ℤ) : ℝ) *
        (AffineMap.lineMap (gridPoint c) (gridPoint d) s 1 - c.2) -
        ((d.2 - c.2 : ℤ) : ℝ) *
        (AffineMap.lineMap (gridPoint c) (gridPoint d) s 0 - c.1) = 0 := by
      rw [lineMap_gridPoint_zero, lineMap_gridPoint_one]; push_cast; ring
    linarith
  have h2 : (1 - s) * (latticeCross a b c : ℝ) + s * (latticeCross a b d : ℝ) = 0 := by
    have := lineMap_cross_eq (a := c) (b := d) (c := a) (d := b) (t := s)
    rw [← hpt] at this
    have h0' : ((b.1 - a.1 : ℤ) : ℝ) *
        (AffineMap.lineMap (gridPoint a) (gridPoint b) t 1 - a.2) -
        ((b.2 - a.2 : ℤ) : ℝ) *
        (AffineMap.lineMap (gridPoint a) (gridPoint b) t 0 - a.1) = 0 := by
      rw [lineMap_gridPoint_zero, lineMap_gridPoint_one]; push_cast; ring
    linarith
  by_cases hD : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) = 0
  · have hsub1 : latticeCross c d b = latticeCross c d a := by
      have := latticeCross_sub_eq a b c d; linarith
    have hsub2 : latticeCross a b d = latticeCross a b c := by
      have := latticeCross_sub_eq c d a b
      have hD' : (d.1 - c.1) * (b.2 - a.2) - (d.2 - c.2) * (b.1 - a.1) = 0 := by linarith
      linarith
    have hcaZ : latticeCross a b c = 0 := by
      rw [hsub2] at h2
      have hcaR : ((latticeCross a b c : ℤ) : ℝ) = 0 := by
        calc
          ((latticeCross a b c : ℤ) : ℝ) =
              (1 - s) * (latticeCross a b c : ℝ) + s * (latticeCross a b c : ℝ) := by ring
          _ = 0 := h2
      exact Int.cast_eq_zero.mp hcaR
    have hdaZ : latticeCross a b d = 0 := by linarith
    have hcases := collinear_open_overlap_cases ht0' ht1' hs0' hs1'
      (hprim i).ne (hprim j).ne hpt hcaZ hdaZ
    exfalso
    have hrot_ne : ∀ k : Fin N, finRotate N (finRotate N k) ≠ k := by
      intro k
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
      rw [finRotate_apply, finRotate_apply, add_assoc, ne_eq, add_eq_left, Fin.ext_iff]
      simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]
    have hpt0 : (1 - t) * (a.1 : ℝ) + t * b.1 = (1 - s) * c.1 + s * d.1 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hpt
      rwa [lineMap_gridPoint_zero, lineMap_gridPoint_zero] at this
    have hpt1 : (1 - t) * (a.2 : ℝ) + t * b.2 = (1 - s) * c.2 + s * d.2 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hpt
      rwa [lineMap_gridPoint_one, lineMap_gridPoint_one] at this
    have hbc_false : b = c → False := fun hbc ↦ by
      have hj_eq : j = finRotate N i := hinj hbc.symm
      have hx_prop : (1 - t) * ((a.1 - b.1 : ℤ) : ℝ) = s * ((d.1 - c.1 : ℤ) : ℝ) := by
        have hbc1 : (b.1 : ℝ) = c.1 := by exact_mod_cast congrArg Prod.fst hbc
        push_cast; linarith
      have hy_prop : (1 - t) * ((a.2 - b.2 : ℤ) : ℝ) = s * ((d.2 - c.2 : ℤ) : ℝ) := by
        have hbc2 : (b.2 : ℝ) = c.2 := by exact_mod_cast congrArg Prod.snd hbc
        push_cast; linarith
      obtain ⟨hd1, hd2⟩ := primitiveStep_pos_proportional_eq
        (isPrimitiveStep_symm (hprim i)) (hprim j) (sub_pos.mpr ht1') hs0' hx_prop hy_prop
      have had : a = d := by
        have hbc1 : b.1 = c.1 := congrArg Prod.fst hbc
        have hbc2 : b.2 = c.2 := congrArg Prod.snd hbc
        ext <;> linarith [hd1, hd2, hbc1, hbc2]
      exact hrot_ne i (hinj (had.trans (congrArg (fun x ↦ v (finRotate N x)) hj_eq))).symm
    have hda_false : d = a → False := fun hda ↦ by
      have hx_prop : t * ((b.1 - a.1 : ℤ) : ℝ) = (1 - s) * ((c.1 - d.1 : ℤ) : ℝ) := by
        have hda1 : (d.1 : ℝ) = a.1 := by exact_mod_cast congrArg Prod.fst hda
        push_cast; linarith
      have hy_prop : t * ((b.2 - a.2 : ℤ) : ℝ) = (1 - s) * ((c.2 - d.2 : ℤ) : ℝ) := by
        have hda2 : (d.2 : ℝ) = a.2 := by exact_mod_cast congrArg Prod.snd hda
        push_cast; linarith
      obtain ⟨hc1, hc2⟩ := primitiveStep_pos_proportional_eq
        (hprim i) (isPrimitiveStep_symm (hprim j)) ht0' (sub_pos.mpr hs1') hx_prop hy_prop
      have hbc : b = c := by
        have hda1 : d.1 = a.1 := congrArg Prod.fst hda
        have hda2 : d.2 = a.2 := congrArg Prod.snd hda
        ext <;> linarith [hc1, hc2, hda1, hda2]
      exact hbc_false hbc
    rcases hcases with hmem | hmem | hmem | hmem
    · rcases (mem_affineSegment_gridPoint_iff (hprim i)).mp hmem with hc_a | hc_b
      · exact hij (hinj hc_a).symm
      · exact hbc_false hc_b.symm
    · rcases (mem_affineSegment_gridPoint_iff (hprim i)).mp hmem with hd_a | hd_b
      · exact hda_false hd_a
      · exact hij ((finRotate N).injective (hinj hd_b)).symm
    · rcases (mem_affineSegment_gridPoint_iff (hprim j)).mp hmem with ha_c | ha_d
      · exact hij (hinj ha_c)
      · exact hda_false ha_d.symm
    · rcases (mem_affineSegment_gridPoint_iff (hprim j)).mp hmem with hb_c | hb_d
      · exact hbc_false hb_c
      · exact hij ((finRotate N).injective (hinj hb_d))
  · have hccw1 : latticeCross c d a * latticeCross c d b < 0 := by
      have hne0 : latticeCross c d a ≠ 0 := by
        intro ha0
        have hb0 : latticeCross c d b = 0 := by
          have : (t : ℝ) * (latticeCross c d b : ℝ) = 0 := by
            have := h1; rw [ha0] at this; simpa using this
          rcases mul_eq_zero.mp this with ht_zero | hb0R
          · linarith
          · exact Int.cast_eq_zero.mp hb0R
        apply hD
        have := latticeCross_sub_eq a b c d
        rw [ha0, hb0] at this
        linarith
      have hprodR : (latticeCross c d a : ℝ) * (latticeCross c d b : ℝ) < 0 := by
        have h1t : 0 < 1 - t := sub_pos.mpr ht1'
        have hb_eq : (latticeCross c d b : ℝ) = -((1 - t) / t) * (latticeCross c d a : ℝ) := by
          field_simp [ht0'.ne']; linarith
        rw [hb_eq]
        have ha_sq : 0 < (latticeCross c d a : ℝ) ^ 2 :=
          sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hne0)
        nlinarith [div_pos h1t ht0']
      exact_mod_cast hprodR
    have hccw2 : latticeCross a b c * latticeCross a b d < 0 := by
      have hne0 : latticeCross a b c ≠ 0 := by
        intro hc0
        have hd0 : latticeCross a b d = 0 := by
          have := h2; rw [hc0] at this
          have : s * (latticeCross a b d : ℝ) = 0 := by simpa using this
          rcases mul_eq_zero.mp this with hs_zero | hd0R
          · linarith
          · exact Int.cast_eq_zero.mp hd0R
        apply hD
        have := latticeCross_sub_eq c d a b
        rw [hc0, hd0] at this
        linarith
      have hprodR : (latticeCross a b c : ℝ) * (latticeCross a b d : ℝ) < 0 := by
        have h1s : 0 < 1 - s := sub_pos.mpr hs1'
        have hd_eq : (latticeCross a b d : ℝ) = -((1 - s) / s) * (latticeCross a b c : ℝ) := by
          field_simp [hs0'.ne']; linarith
        rw [hd_eq]
        have hc_sq : 0 < (latticeCross a b c : ℝ) ^ 2 :=
          sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hne0)
        nlinarith [div_pos h1s hs0']
      exact_mod_cast hprodR
    exfalso
    exact hnocross i j hij ⟨hccw1, hccw2⟩

/-- Integer grid-polygon criterion: an injective lattice cycle of length `n * n ≥ 3` lying
inside `gridFinset n` with primitive edges and no strictly crossing edge pairs is an
`IsGridPolygon n`. -/
theorem isGridPolygon_of_primitive {n : ℕ} (hn : 3 ≤ n * n) (v : Fin (n * n) → ℤ × ℤ)
    (hinj : Function.Injective v)
    (hmem : ∀ i : Fin (n * n), v i ∈ gridFinset n)
    (hprim : ∀ i : Fin (n * n), IsPrimitiveStep (v i) (v (finRotate (n * n) i)))
    (hnocross : ∀ i j : Fin (n * n), i ≠ j →
      ¬ LatticeSegmentsCross (v i) (v (finRotate (n * n) i))
          (v j) (v (finRotate (n * n) j))) :
    IsGridPolygon n (gridPolygon v) := by
  refine ⟨isSimple_gridPolygon_of_primitive hn v hinj hprim hnocross, ?_⟩
  have hsub : Finset.univ.image v ⊆ gridFinset n := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact hmem i
  have hcard : (gridFinset n).card ≤ (Finset.univ.image v).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, card_gridFinset]
  have himg : Finset.univ.image v = gridFinset n :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hrange : Set.range v = (gridFinset n : Set (ℤ × ℤ)) := by
    rw [← himg]
    ext p
    simp [Set.mem_range]
  rw [gridSet_def, ← hrange]
  ext z
  simp [Set.mem_range, gridPolygon_apply]

/-- Three integer lattice points are affinely independent iff their integer cross product
is nonzero. -/
theorem affineIndependent_gridPoint_iff (a b c : ℤ × ℤ) :
    AffineIndependent ℝ ![gridPoint a, gridPoint b, gridPoint c] ↔ latticeCross a b c ≠ 0 := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![gridPoint a, gridPoint b, gridPoint c]
  let i1 : { x : Fin 3 // x ≠ 0 } := ⟨1, by decide⟩
  let i2 : { x : Fin 3 // x ≠ 0 } := ⟨2, by decide⟩
  have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) = {i1, i2} := by decide
  have hsum_eq : ∀ g : { x : Fin 3 // x ≠ 0 } → ℝ,
      (∑ i : { x : Fin 3 // x ≠ 0 }, g i • (p i -ᵥ p 0)) =
        g i1 • (gridPoint b - gridPoint a) + g i2 • (gridPoint c - gridPoint a) := by
    intro g
    rw [huniv, Finset.sum_pair (by decide)]
    simp [p, i1, i2, vsub_eq_sub]
  have hcoord0 : ∀ c₁ c₂ : ℝ,
      (c₁ • (gridPoint b - gridPoint a) + c₂ • (gridPoint c - gridPoint a)) 0 =
        c₁ * ((b.1 : ℝ) - a.1) + c₂ * ((c.1 : ℝ) - a.1) := by
    intro c₁ c₂
    simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hcoord1 : ∀ c₁ c₂ : ℝ,
      (c₁ • (gridPoint b - gridPoint a) + c₂ • (gridPoint c - gridPoint a)) 1 =
        c₁ * ((b.2 : ℝ) - a.2) + c₂ * ((c.2 : ℝ) - a.2) := by
    intro c₁ c₂
    simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0, Fintype.linearIndependent_iff]
  constructor
  · intro hlin
    by_contra hzero
    have hcrossR : ((b.1 : ℝ) - a.1) * ((c.2 : ℝ) - a.2) =
        ((b.2 : ℝ) - a.2) * ((c.1 : ℝ) - a.1) := by
      have : (latticeCross a b c : ℝ) = 0 := by exact_mod_cast hzero
      rw [latticeCross_def] at this
      push_cast at this
      linarith
    by_cases hx0 : b.1 - a.1 = 0 ∧ c.1 - a.1 = 0
    · by_cases hy0 : b.2 - a.2 = 0 ∧ c.2 - a.2 = 0
      · let g : { x : Fin 3 // x ≠ 0 } → ℝ := fun i ↦ if i.1 = 1 then 1 else 0
        have hb1 : (b.1 : ℝ) - a.1 = 0 := by exact_mod_cast hx0.1
        have hc1 : (c.1 : ℝ) - a.1 = 0 := by exact_mod_cast hx0.2
        have hb2 : (b.2 : ℝ) - a.2 = 0 := by exact_mod_cast hy0.1
        have hc2 : (c.2 : ℝ) - a.2 = 0 := by exact_mod_cast hy0.2
        have hz : ∑ i : { x : Fin 3 // x ≠ 0 }, g i • (p i -ᵥ p 0) = 0 := by
          rw [hsum_eq]
          refine euclid2_ext ?_ ?_ <;>
            simp [hcoord0, hcoord1, hb1, hc1, hb2, hc2]
        have hg1 := hlin g hz i1
        simp [g, i1] at hg1
      · let g : { x : Fin 3 // x ≠ 0 } → ℝ :=
          fun i ↦ if i.1 = 1 then -((c.2 : ℝ) - a.2) else ((b.2 : ℝ) - a.2)
        have hz : ∑ i : { x : Fin 3 // x ≠ 0 }, g i • (p i -ᵥ p 0) = 0 := by
          rw [hsum_eq]
          refine euclid2_ext ?_ ?_
          · rw [hcoord0]
            have hx1 : (b.1 : ℝ) - a.1 = 0 := by exact_mod_cast hx0.1
            have hx2 : (c.1 : ℝ) - a.1 = 0 := by exact_mod_cast hx0.2
            simp [hx1, hx2]
          · rw [hcoord1]; simp [g, i1, i2]; ring
        have hg1 : g i1 = 0 := hlin g hz i1
        have hg2 : g i2 = 0 := hlin g hz i2
        simp only [g, i1, i2, ↓reduceIte, Fin.reduceEq, neg_eq_zero] at hg1 hg2
        apply hy0
        exact ⟨Int.cast_injective (α := ℝ) (by push_cast; linarith),
          Int.cast_injective (α := ℝ) (by push_cast; linarith)⟩
    · let g : { x : Fin 3 // x ≠ 0 } → ℝ :=
        fun i ↦ if i.1 = 1 then -((c.1 : ℝ) - a.1) else ((b.1 : ℝ) - a.1)
      have hz : ∑ i : { x : Fin 3 // x ≠ 0 }, g i • (p i -ᵥ p 0) = 0 := by
        rw [hsum_eq]
        refine euclid2_ext ?_ ?_
        · rw [hcoord0]; simp [g, i1, i2]; ring
        · rw [hcoord1]
          simp only [g, i1, i2, ↓reduceIte, Fin.reduceEq, PiLp.zero_apply]
          linarith
      have hg1 : g i1 = 0 := hlin g hz i1
      have hg2 : g i2 = 0 := hlin g hz i2
      simp only [g, i1, i2, ↓reduceIte, Fin.reduceEq, neg_eq_zero] at hg1 hg2
      apply hx0
      exact ⟨Int.cast_injective (α := ℝ) (by push_cast; linarith),
        Int.cast_injective (α := ℝ) (by push_cast; linarith)⟩
  · intro hne g hsum
    rw [hsum_eq] at hsum
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hsum
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hsum
    rw [hcoord0] at h0
    rw [hcoord1] at h1
    simp only [PiLp.zero_apply] at h0 h1
    have hcrossR : (latticeCross a b c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    have hcross_eq : (latticeCross a b c : ℝ) =
        ((b.1 : ℝ) - a.1) * ((c.2 : ℝ) - a.2) - ((b.2 : ℝ) - a.2) * ((c.1 : ℝ) - a.1) := by
      rw [latticeCross_def]; push_cast; ring
    have hg1_mul : g i1 * (latticeCross a b c : ℝ) = 0 := by
      rw [hcross_eq]
      calc
        g i1 * (((b.1 : ℝ) - a.1) * ((c.2 : ℝ) - a.2) - ((b.2 : ℝ) - a.2) * ((c.1 : ℝ) - a.1))
          = ((c.2 : ℝ) - a.2) * (g i1 * ((b.1 : ℝ) - a.1) + g i2 * ((c.1 : ℝ) - a.1)) -
              ((c.1 : ℝ) - a.1) * (g i1 * ((b.2 : ℝ) - a.2) + g i2 * ((c.2 : ℝ) - a.2)) := by
            ring
        _ = 0 := by rw [h0, h1]; ring
    have hg2_mul : g i2 * (latticeCross a b c : ℝ) = 0 := by
      rw [hcross_eq]
      calc
        g i2 * (((b.1 : ℝ) - a.1) * ((c.2 : ℝ) - a.2) - ((b.2 : ℝ) - a.2) * ((c.1 : ℝ) - a.1))
          = ((b.1 : ℝ) - a.1) * (g i1 * ((b.2 : ℝ) - a.2) + g i2 * ((c.2 : ℝ) - a.2)) -
              ((b.2 : ℝ) - a.2) * (g i1 * ((b.1 : ℝ) - a.1) + g i2 * ((c.1 : ℝ) - a.1)) := by
            ring
        _ = 0 := by rw [h0, h1]; ring
    have hg1 : g i1 = 0 := (mul_eq_zero.mp hg1_mul).resolve_right hcrossR
    have hg2 : g i2 = 0 := (mul_eq_zero.mp hg2_mul).resolve_right hcrossR
    rintro ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · exact hg1
    · exact hg2

/-- Integer criterion for a proper simple grid polygon (no straight angles). -/
theorem isProperGridPolygon_of_primitive {n : ℕ} (hn : 3 ≤ n * n) (v : Fin (n * n) → ℤ × ℤ)
    (hinj : Function.Injective v)
    (hmem : ∀ i : Fin (n * n), v i ∈ gridFinset n)
    (hprim : ∀ i : Fin (n * n), IsPrimitiveStep (v i) (v (finRotate (n * n) i)))
    (hnocross : ∀ i j : Fin (n * n), i ≠ j →
      ¬ LatticeSegmentsCross (v i) (v (finRotate (n * n) i))
          (v j) (v (finRotate (n * n) j)))
    (hproper : ∀ i : Fin (n * n),
      latticeCross (v i) (v (finRotate (n * n) i))
        (v (finRotate (n * n) (finRotate (n * n) i))) ≠ 0) :
    IsProperGridPolygon n (gridPolygon v) := by
  refine ⟨isGridPolygon_of_primitive hn v hinj hmem hprim hnocross, fun i ↦ ?_⟩
  simpa [gridPolygon_apply] using (affineIndependent_gridPoint_iff _ _ _).mpr (hproper i)

/-- Explicit $n = 2$ proper simple grid polygon: the $1 \times 1$ unit square on $\mathcal{A}_2$. -/
noncomputable def squarePolygon2 : Polygon (EuclideanSpace ℝ (Fin 2)) (2 * 2) :=
  gridPolygon ![(1, 1), (2, 1), (2, 2), (1, 2)]

lemma isProperGridPolygon_squarePolygon2 : IsProperGridPolygon 2 squarePolygon2 := by
  refine isProperGridPolygon_of_primitive (n := 2) (by decide) ![(1, 1), (2, 1), (2, 2), (1, 2)]
    ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp [mem_gridFinset_iff]
  · intro i
    fin_cases i <;> simp [IsPrimitiveStep]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [LatticeSegmentsCross, latticeCross]
  · intro i
    fin_cases i <;> simp [latticeCross]

lemma sqEdgeSum_squarePolygon2 : sqEdgeSum squarePolygon2 = 4 := by
  rw [squarePolygon2, sqEdgeSum_gridPolygon]
  have h4 : gridSqSum ![(1, 1), (2, 1), (2, 2), (1, 2)] = 4 := by
    simp [gridSqSum, Fin.sum_univ_four]
  rw [h4]
  norm_num

lemma four_le_seqA0_two : 4 ≤ seqA0 2 := by
  have h := sqEdgeSum_le_seqA0 isProperGridPolygon_squarePolygon2
  rw [sqEdgeSum_squarePolygon2] at h
  exact_mod_cast h

lemma four_le_seqA_two : 4 ≤ seqA 2 :=
  four_le_seqA0_two.trans (seqA0_le_seqA 2)

end Papers.arxiv_2311_03011
