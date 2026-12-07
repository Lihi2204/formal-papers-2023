module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Dallard, Vadim Lozin, Martin
   Milanič, Kenny Štorgel, Viktor Zamaraev, "Functionality of box intersection graphs",
   arXiv:2301.09493, https://arxiv.org/abs/2301.09493v2, DOI:
   https://doi.org/10.1007/s00025-023-02075-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxIntersection.Basic
public import PaperLib.Combinatorics.SimpleGraph.BoxIntersection.Functionality
public import PaperLib.Combinatorics.SimpleGraph.BoxIntersection.IntervalGrid

/-!
# Bounded Functionality of Interval Graphs

Formalization of Section 3 for Clément Dallard, Vadim Lozin, Martin Milanič,
Kenny Štorgel, and Viktor Zamaraev, *Functionality of box intersection graphs*
(`arXiv:2301.09493v2`, `main.tex`).

Every finite interval graph on `Fin n` admits a canonical distinct-endpoint grid representation
`SimpleGraph.IntervalGridRepr` in `Fin (2 * n) × Fin (2 * n)` above the diagonal. Measuring pairs
of intervals by horizontal distance `Papers.arxiv_2301_09493.horizDist`, vertical distance
`Papers.arxiv_2301_09493.vertDist`, and Manhattan distance
`Papers.arxiv_2301_09493.manhattanDist`, we prove that distinct vertices at Manhattan distance
`k` have pairwise symmetric difference at most `k - 2`. Partitioning the `2n × 2n` endpoint grid
into width-`5` horizontal and vertical stripes yields `⌈2n / 5⌉ × ⌈2n / 5⌉` blocks; either two
vertices share a block (giving Manhattan distance at most `8`, symmetric difference at most `6`, and
vertex functionality at most `7`) or each block contains at most one vertex and at least one
nonempty block is neither top-marginal in its vertical stripe nor left-marginal in its horizontal
stripe when `n ≥ 9`, yielding a vertex of functionality at most `8`. Hereditary closure of interval
graphs then implies that every finite interval graph—equivalently, every finite one-dimensional
box intersection graph—has functionality at most `8`.

## Main declarations

- **Grid distances on `SimpleGraph.IntervalGridRepr`**:
  - `Papers.arxiv_2301_09493.horizDist`, `Papers.arxiv_2301_09493.vertDist`,
    `Papers.arxiv_2301_09493.manhattanDist`.
  - `Papers.arxiv_2301_09493.one_le_horizDist_of_ne`,
    `Papers.arxiv_2301_09493.one_le_vertDist_of_ne`,
    `Papers.arxiv_2301_09493.two_le_manhattanDist_of_ne`.
- **Symmetric difference vs. Manhattan distance**:
  - `Papers.arxiv_2301_09493.vertexSymmDiff_le_sub_two`,
    `Papers.arxiv_2301_09493.vertexSymmDiff_le_manhattanDist_sub_two`.
- **Width-`5` grid blocks, marginality, and the upper bound `8`**:
  - `Papers.arxiv_2301_09493.gridBlock`, `Papers.arxiv_2301_09493.IsTopMarginal`,
    `Papers.arxiv_2301_09493.IsLeftMarginal`, `Papers.arxiv_2301_09493.IsMarginal`.
  - `Papers.arxiv_2301_09493.vertexFunctionality_le_two_mul`,
    `Papers.arxiv_2301_09493.exists_vertexFunctionality_le_eight`.
  - `Papers.arxiv_2301_09493.isIntervalGraph_functionality_le_eight`,
    `Papers.arxiv_2301_09493.isBoxIntersectionGraph_one_functionality_le_eight`,
    `Papers.arxiv_2301_09493.hasBoundedFunctionality_intervalGraphClass`,
    `Papers.arxiv_2301_09493.hasBoundedFunctionality_boxIntersectionClass_one`.
  - `Papers.arxiv_2301_09493.isIntervalGraph_pathGraph`,
    `Papers.arxiv_2301_09493.functionality_pathGraph_ten`.

## Source correspondence

- Section 3 (, `main.tex` lines 152–236):
  - Grid coordinates and distances (`lines 155–165`):
    `Papers.arxiv_2301_09493.horizDist`, `Papers.arxiv_2301_09493.vertDist`,
    `Papers.arxiv_2301_09493.manhattanDist`,
    `Papers.arxiv_2301_09493.two_le_manhattanDist_of_ne`.
  - Lemma 3.1 (, `lines 166–171`):
    `Papers.arxiv_2301_09493.vertexSymmDiff_le_manhattanDist_sub_two`,
    `Papers.arxiv_2301_09493.vertexSymmDiff_le_sub_two`.
  - Theorem 3.2 (, `lines 173–236`):
    `Papers.arxiv_2301_09493.gridBlock`, `Papers.arxiv_2301_09493.IsTopMarginal`,
    `Papers.arxiv_2301_09493.IsLeftMarginal`, `Papers.arxiv_2301_09493.IsMarginal`,
    `Papers.arxiv_2301_09493.vertexFunctionality_le_two_mul`,
    `Papers.arxiv_2301_09493.exists_vertexFunctionality_le_eight`,
    `Papers.arxiv_2301_09493.isIntervalGraph_functionality_le_eight`,
    `Papers.arxiv_2301_09493.isBoxIntersectionGraph_one_functionality_le_eight`,
    `Papers.arxiv_2301_09493.hasBoundedFunctionality_intervalGraphClass`,
    `Papers.arxiv_2301_09493.hasBoundedFunctionality_boxIntersectionClass_one`.

## Formalization Notes

None in Section 3 under the standard `[AAL21]` definition
`SimpleGraph.IsVertexFunctionOf`; for the Section 2 (`main.tex` line 111) literal-formula
discrepancy analysis and interval-graph counterexamples, see
`Papers.arxiv_2301_09493.Line111Errata`.
-/

public section

namespace Papers.arxiv_2301_09493

open SimpleGraph PaperLib.SimpleGraph PaperLib.EuclideanSpace
open scoped Finset

/-! ### 1. Grid Distances on Distinct-Endpoint Interval Representations -/

section GridDistances

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The **horizontal distance** $|i_u - i_v|$ between the left endpoint indices of `u` and `v` in a
distinct-endpoint grid representation `R : IntervalGridRepr G`. -/
@[expose] def horizDist (R : IntervalGridRepr G) (u v : Fin n) : ℕ :=
  ((R.left u : ℤ) - (R.left v : ℤ)).natAbs

lemma horizDist_def (R : IntervalGridRepr G) (u v : Fin n) :
    horizDist R u v = ((R.left u : ℤ) - (R.left v : ℤ)).natAbs := rfl

@[simp] lemma horizDist_self (R : IntervalGridRepr G) (u : Fin n) : horizDist R u u = 0 := by
  simp [horizDist_def]

/-- Symmetry of `horizDist`. -/
lemma horizDist_comm (R : IntervalGridRepr G) (u v : Fin n) :
    horizDist R u v = horizDist R v u := by simp only [horizDist_def]; omega

/-- Distinct vertices have horizontal distance at least `1`, since left endpoints are injective. -/
theorem one_le_horizDist_of_ne (R : IntervalGridRepr G) {u v : Fin n} (huv : u ≠ v) :
    1 ≤ horizDist R u v := by
  have hne : (R.left u : ℕ) ≠ (R.left v : ℕ) := fun h ↦ huv (R.left_injective (Fin.ext h))
  rw [horizDist_def]; omega

/-- The **vertical distance** $|j_u - j_v|$ between the right endpoint indices of `u` and `v` in a
distinct-endpoint grid representation `R : IntervalGridRepr G`. -/
@[expose] def vertDist (R : IntervalGridRepr G) (u v : Fin n) : ℕ :=
  ((R.right u : ℤ) - (R.right v : ℤ)).natAbs

lemma vertDist_def (R : IntervalGridRepr G) (u v : Fin n) :
    vertDist R u v = ((R.right u : ℤ) - (R.right v : ℤ)).natAbs := rfl

@[simp] lemma vertDist_self (R : IntervalGridRepr G) (u : Fin n) : vertDist R u u = 0 := by
  simp [vertDist_def]

/-- Symmetry of `vertDist`. -/
lemma vertDist_comm (R : IntervalGridRepr G) (u v : Fin n) :
    vertDist R u v = vertDist R v u := by simp only [vertDist_def]; omega

/-- Distinct vertices have vertical distance at least `1`, since right endpoints are injective. -/
theorem one_le_vertDist_of_ne (R : IntervalGridRepr G) {u v : Fin n} (huv : u ≠ v) :
    1 ≤ vertDist R u v := by
  have hne : (R.right u : ℕ) ≠ (R.right v : ℕ) := fun h ↦ huv (R.right_injective (Fin.ext h))
  rw [vertDist_def]; omega

/-- The **Manhattan distance** $|i_u - i_v| + |j_u - j_v|$ between the grid points representing `u`
and `v` in `R : IntervalGridRepr G`. -/
@[expose] def manhattanDist (R : IntervalGridRepr G) (u v : Fin n) : ℕ :=
  horizDist R u v + vertDist R u v

lemma manhattanDist_def (R : IntervalGridRepr G) (u v : Fin n) :
    manhattanDist R u v = horizDist R u v + vertDist R u v := rfl

@[simp] lemma manhattanDist_self (R : IntervalGridRepr G) (u : Fin n) :
    manhattanDist R u u = 0 := by simp [manhattanDist_def]

/-- Symmetry of `manhattanDist`. -/
lemma manhattanDist_comm (R : IntervalGridRepr G) (u v : Fin n) :
    manhattanDist R u v = manhattanDist R v u := by
  rw [manhattanDist_def, horizDist_comm R u v, vertDist_comm R u v, ← manhattanDist_def]

/-- Distinct vertices in a distinct-endpoint grid representation lie at Manhattan distance at least
`2`, since both their left endpoints and their right endpoints are distinct. -/
theorem two_le_manhattanDist_of_ne (R : IntervalGridRepr G) {u v : Fin n} (huv : u ≠ v) :
    2 ≤ manhattanDist R u v := by
  have h1 := one_le_horizDist_of_ne R huv
  have h2 := one_le_vertDist_of_ne R huv
  rw [manhattanDist_def]; omega

end GridDistances

/-! ### 2. Symmetric Difference Upper Bound via Manhattan Distance -/

section SymmDiffBound

private lemma card_Ioo_min_max {m : ℕ} (a b : Fin m) :
    #(Finset.Ioo (min a b) (max a b)) = ((a : ℤ) - (b : ℤ)).natAbs - 1 := by
  rw [Fin.card_Ioo]
  have hmin : ((min a b : Fin m) : ℕ) = min (a : ℕ) (b : ℕ) := rfl
  have hmax : ((max a b : Fin m) : ℕ) = max (a : ℕ) (b : ℕ) := rfl
  rw [hmin, hmax]; omega

private lemma lt_iff_lt_of_notMem_Ioo_min_max {m : ℕ} {t a b : Fin m}
    (hta : t ≠ a) (htb : t ≠ b) (ht : t ∉ Finset.Ioo (min a b) (max a b)) :
    (t < a ↔ t < b) ∧ (a < t ↔ b < t) := by
  rw [Finset.mem_Ioo, Fin.lt_def, Fin.lt_def] at ht
  have hmin : ((min a b : Fin m) : ℕ) = min (a : ℕ) (b : ℕ) := rfl
  have hmax : ((max a b : Fin m) : ℕ) = max (a : ℕ) (b : ℕ) := rfl
  rw [hmin, hmax] at ht
  have hna : (t : ℕ) ≠ (a : ℕ) := fun h ↦ hta (Fin.ext h)
  have hnb : (t : ℕ) ≠ (b : ℕ) := fun h ↦ htb (Fin.ext h)
  simp only [Fin.lt_def]
  omega

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- For distinct vertices `u ≠ v` in a distinct-endpoint grid representation `R`, the pairwise
symmetric difference `vertexSymmDiff G u v` is at most `manhattanDist R u v - 2`. -/
theorem vertexSymmDiff_le_sub_two (R : IntervalGridRepr G) {u v : Fin n} (huv : u ≠ v) :
    vertexSymmDiff G u v ≤ manhattanDist R u v - 2 := by
  let Il : Finset (Fin (2 * n)) :=
    Finset.Ioo (min (R.left u) (R.left v)) (max (R.left u) (R.left v))
  let Ir : Finset (Fin (2 * n)) :=
    Finset.Ioo (min (R.right u) (R.right v)) (max (R.right u) (R.right v))
  let S : Finset (Fin (2 * n)) := Il ∪ Ir
  let F : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ R.left w ∈ S ∨ R.right w ∈ S
  have hsub : distinguishingSet G u v ⊆ (F : Set (Fin n)) := by
    intro w hw
    rw [mem_distinguishingSet] at hw
    rcases hw with ⟨hwu, hwv, hdist⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ w, ?_⟩
    by_contra hnot
    have hnot_l : R.left w ∉ Ir := fun h ↦ hnot (Or.inl (Finset.mem_union_right _ h))
    have hnot_r : R.right w ∉ Il := fun h ↦ hnot (Or.inr (Finset.mem_union_left _ h))
    have h1 := (lt_iff_lt_of_notMem_Ioo_min_max (R.left_ne_right u w).symm
      (R.left_ne_right v w).symm hnot_r).2
    have h2 := (lt_iff_lt_of_notMem_Ioo_min_max (R.left_ne_right w u)
      (R.left_ne_right w v) hnot_l).1
    have hadj_iff : G.Adj u w ↔ G.Adj v w := by
      rw [R.adj_iff u w hwu.symm, R.adj_iff v w hwv.symm, h1, h2]
    tauto
  have hcard_Il : #Il = horizDist R u v - 1 := by
    rw [card_Ioo_min_max, horizDist_def]
  have hcard_Ir : #Ir = vertDist R u v - 1 := by
    rw [card_Ioo_min_max, vertDist_def]
  have h1 := one_le_horizDist_of_ne R huv
  have h2 := one_le_vertDist_of_ne R huv
  calc vertexSymmDiff G u v
      ≤ (F : Set (Fin n)).ncard := by
        rw [vertexSymmDiff_def]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = #F := Set.ncard_coe_finset F
    _ ≤ #S := R.card_filter_left_mem_or_right_mem_le S
    _ ≤ #Il + #Ir := Finset.card_union_le Il Ir
    _ = (horizDist R u v - 1) + (vertDist R u v - 1) := by rw [hcard_Il, hcard_Ir]
    _ = manhattanDist R u v - 2 := by rw [manhattanDist_def]; omega

/-- If two distinct vertices `u ≠ v` lie at Manhattan distance `k` in `R : IntervalGridRepr G`,
then their pairwise symmetric difference `vertexSymmDiff G u v` is at most `k - 2`. -/
theorem vertexSymmDiff_le_manhattanDist_sub_two (R : IntervalGridRepr G) {u v : Fin n}
    (huv : u ≠ v) {k : ℕ} (hk : manhattanDist R u v = k) :
    vertexSymmDiff G u v ≤ k - 2 :=
  hk ▸ vertexSymmDiff_le_sub_two R huv

end SymmDiffBound

/-! ### 3. Width-`5` Grid Stripes, Marginal Blocks, and Functionality at Most `8` -/

section BoundedFunctionality

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The width-`5` **grid block** `((R.left v).val / 5, (R.right v).val / 5)` containing vertex `v`
in the `[0, 2n) × [0, 2n)` endpoint grid. -/
@[expose] def gridBlock (R : IntervalGridRepr G) (v : Fin n) : ℕ × ℕ :=
  ((R.left v).1 / 5, (R.right v).1 / 5)

lemma gridBlock_def (R : IntervalGridRepr G) (v : Fin n) :
    gridBlock R v = ((R.left v).1 / 5, (R.right v).1 / 5) := rfl

@[simp] lemma gridBlock_fst (R : IntervalGridRepr G) (v : Fin n) :
    (gridBlock R v).1 = (R.left v).1 / 5 := rfl

@[simp] lemma gridBlock_snd (R : IntervalGridRepr G) (v : Fin n) :
    (gridBlock R v).2 = (R.right v).1 / 5 := rfl

/-- A vertex `x` is **top-marginal** in its vertical width-`5` stripe if no vertex in the same
vertical stripe lies in a strictly higher horizontal stripe. -/
@[expose] def IsTopMarginal (R : IntervalGridRepr G) (x : Fin n) : Prop :=
  ∀ y : Fin n, (R.left y).1 / 5 = (R.left x).1 / 5 → (R.right y).1 / 5 ≤ (R.right x).1 / 5

lemma isTopMarginal_def (R : IntervalGridRepr G) (x : Fin n) :
    IsTopMarginal R x =
      ∀ y : Fin n, (R.left y).1 / 5 = (R.left x).1 / 5 → (R.right y).1 / 5 ≤ (R.right x).1 / 5 :=
  rfl

@[simp, grind =] lemma isTopMarginal_iff {R : IntervalGridRepr G} {x : Fin n} :
    IsTopMarginal R x ↔
      ∀ y : Fin n, (R.left y).1 / 5 = (R.left x).1 / 5 → (R.right y).1 / 5 ≤ (R.right x).1 / 5 :=
  Iff.rfl

/-- Decidability of `IsTopMarginal`. -/
instance instDecidablePredIsTopMarginal (R : IntervalGridRepr G) :
    DecidablePred (IsTopMarginal R) :=
  fun x ↦ inferInstanceAs
    (Decidable (∀ y : Fin n, (R.left y).1 / 5 = (R.left x).1 / 5 →
      (R.right y).1 / 5 ≤ (R.right x).1 / 5))

/-- A vertex `x` is **left-marginal** in its horizontal width-`5` stripe if no vertex in the same
horizontal stripe lies in a strictly smaller vertical stripe. -/
@[expose] def IsLeftMarginal (R : IntervalGridRepr G) (x : Fin n) : Prop :=
  ∀ z : Fin n, (R.right z).1 / 5 = (R.right x).1 / 5 → (R.left x).1 / 5 ≤ (R.left z).1 / 5

lemma isLeftMarginal_def (R : IntervalGridRepr G) (x : Fin n) :
    IsLeftMarginal R x =
      ∀ z : Fin n, (R.right z).1 / 5 = (R.right x).1 / 5 → (R.left x).1 / 5 ≤ (R.left z).1 / 5 :=
  rfl

@[simp, grind =] lemma isLeftMarginal_iff {R : IntervalGridRepr G} {x : Fin n} :
    IsLeftMarginal R x ↔
      ∀ z : Fin n, (R.right z).1 / 5 = (R.right x).1 / 5 → (R.left x).1 / 5 ≤ (R.left z).1 / 5 :=
  Iff.rfl

/-- Decidability of `IsLeftMarginal`. -/
instance instDecidablePredIsLeftMarginal (R : IntervalGridRepr G) :
    DecidablePred (IsLeftMarginal R) :=
  fun x ↦ inferInstanceAs
    (Decidable (∀ z : Fin n, (R.right z).1 / 5 = (R.right x).1 / 5 →
      (R.left x).1 / 5 ≤ (R.left z).1 / 5))

/-- A vertex `x` occupies a **marginal block** if it is top-marginal in its vertical stripe or
left-marginal in its horizontal stripe. -/
@[expose] def IsMarginal (R : IntervalGridRepr G) (x : Fin n) : Prop :=
  IsTopMarginal R x ∨ IsLeftMarginal R x

lemma isMarginal_def (R : IntervalGridRepr G) (x : Fin n) :
    IsMarginal R x = (IsTopMarginal R x ∨ IsLeftMarginal R x) := rfl

@[simp, grind =] lemma isMarginal_iff {R : IntervalGridRepr G} {x : Fin n} :
    IsMarginal R x ↔ IsTopMarginal R x ∨ IsLeftMarginal R x := Iff.rfl

/-- Decidability of `IsMarginal`. -/
instance instDecidablePredIsMarginal (R : IntervalGridRepr G) :
    DecidablePred (IsMarginal R) :=
  fun x ↦ inferInstanceAs (Decidable (IsTopMarginal R x ∨ IsLeftMarginal R x))

/-- If `y` lies strictly above `x` (`R.right x < R.right y`) at horizontal distance at most `d` and
`z` lies strictly to the left of `x` (`R.left z < R.left x`) at vertical distance at most `d`, then
`x` is a function of `y`, `z`, and the at most `2 * (d - 1)` vertices with an endpoint strictly
between the left endpoints of `x, y` or the right endpoints of `x, z`, giving
`vertexFunctionality G x ≤ 2 * d`. -/
theorem vertexFunctionality_le_two_mul (R : IntervalGridRepr G) {x y z : Fin n} {d : ℕ}
    (hry : R.right x < R.right y) (hlz : R.left z < R.left x)
    (hxy : horizDist R x y ≤ d) (hxz : vertDist R x z ≤ d) :
    vertexFunctionality G x ≤ 2 * d := by
  have hyx : y ≠ x := fun h ↦ (h ▸ hry).false
  have hzx : z ≠ x := fun h ↦ (h ▸ hlz).false
  have hd1 : 1 ≤ d := (one_le_horizDist_of_ne R hyx.symm).trans hxy
  let Iv : Finset (Fin (2 * n)) :=
    Finset.Ioo (min (R.left x) (R.left y)) (max (R.left x) (R.left y))
  let Ih : Finset (Fin (2 * n)) :=
    Finset.Ioo (min (R.right x) (R.right z)) (max (R.right x) (R.right z))
  let I : Finset (Fin (2 * n)) := Iv ∪ Ih
  let W : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ R.left w ∈ I ∨ R.right w ∈ I
  let F : Finset (Fin n) := ({y, z} ∪ W).erase x
  let S : Set (Fin n) := (F : Set (Fin n))
  have hxS : x ∉ S := by simp [S, F]
  have hyS : y ∈ S := by simp [S, F, hyx]
  have hzS : z ∈ S := by simp [S, F, hzx]
  have hadj_char : ∀ v : Fin n, v ≠ x → v ∉ S → (G.Adj x v ↔ G.Adj y v ∧ G.Adj z v) := by
    intro v hvx hvS
    have hnot : v ∉ ({y, z} : Finset (Fin n)) ∪ W := fun h ↦
      hvS (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvx, h⟩))
    have hvy : v ≠ y := fun h ↦ hnot (Finset.mem_union_left _ (by simp [h]))
    have hvz : v ≠ z := fun h ↦ hnot (Finset.mem_union_left _ (by simp [h]))
    have hvW : ¬ (R.left v ∈ I ∨ R.right v ∈ I) := fun h ↦
      hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩))
    have hnot_rv : R.right v ∉ Iv := fun h ↦ hvW (Or.inr (Finset.mem_union_left _ h))
    have hnot_lv : R.left v ∉ Ih := fun h ↦ hvW (Or.inl (Finset.mem_union_right _ h))
    have h1 := (lt_iff_lt_of_notMem_Ioo_min_max (R.left_ne_right x v).symm
      (R.left_ne_right y v).symm hnot_rv).2
    have h2 := (lt_iff_lt_of_notMem_Ioo_min_max (R.left_ne_right v x)
      (R.left_ne_right v z) hnot_lv).1
    rw [R.adj_iff x v hvx.symm, R.adj_iff y v hvy.symm, R.adj_iff z v hvz.symm]
    refine ⟨fun ⟨hlx_rv, hlv_rx⟩ ↦ ⟨⟨h1.mp hlx_rv, hlv_rx.trans hry⟩,
      ⟨hlz.trans hlx_rv, h2.mp hlv_rx⟩⟩,
      fun ⟨⟨hly_rv, _⟩, ⟨_, hlv_rz⟩⟩ ↦ ⟨h1.mpr hly_rv, h2.mpr hlv_rz⟩⟩
  have hfun : IsVertexFunctionOfSet G x S := by
    refine ⟨hxS, fun v₁ v₂ hv₁x hv₁S hv₂x hv₂S hs ↦ ?_⟩
    rw [hadj_char v₁ hv₁x hv₁S, hadj_char v₂ hv₂x hv₂S]
    have hy_eq : G.Adj y v₁ ↔ G.Adj y v₂ := by rw [adj_comm, hs y hyS, adj_comm]
    have hz_eq : G.Adj z v₁ ↔ G.Adj z v₂ := by rw [adj_comm, hs z hzS, adj_comm]
    rw [hy_eq, hz_eq]
  have hcard_Iv : #Iv ≤ d - 1 := by
    rw [card_Ioo_min_max]; rw [horizDist_def] at hxy; omega
  have hcard_Ih : #Ih ≤ d - 1 := by
    rw [card_Ioo_min_max]; rw [vertDist_def] at hxz; omega
  have hcard_W : #W ≤ 2 * (d - 1) := by
    calc #W ≤ #I := R.card_filter_left_mem_or_right_mem_le I
      _ ≤ #Iv + #Ih := Finset.card_union_le Iv Ih
      _ ≤ (d - 1) + (d - 1) := Nat.add_le_add hcard_Iv hcard_Ih
      _ = 2 * (d - 1) := by omega
  have hcard_yz : #({y, z} : Finset (Fin n)) ≤ 2 := Finset.card_le_two
  calc vertexFunctionality G x
      ≤ S.ncard := hfun.vertexFunctionality_le
    _ = #F := Set.ncard_coe_finset F
    _ ≤ #({y, z} ∪ W) := Finset.card_erase_le
    _ ≤ #({y, z} : Finset (Fin n)) + #W := Finset.card_union_le _ _
    _ ≤ 2 + 2 * (d - 1) := Nat.add_le_add hcard_yz hcard_W
    _ = 2 * d := by omega

private lemma card_le_of_injOn_lt {S : Finset (Fin n)} {f : Fin n → ℕ} {m : ℕ}
    (hinj : Set.InjOn f (S : Set (Fin n))) (hlt : ∀ x ∈ S, f x < m) : #S ≤ m := by
  have hsub : S.image f ⊆ Finset.range m := fun _ hs ↦
    let ⟨x, hx, heq⟩ := Finset.mem_image.mp hs; Finset.mem_range.mpr (heq ▸ hlt x hx)
  exact (Finset.card_image_of_injOn hinj).symm.trans_le
    ((Finset.card_le_card hsub).trans_eq (Finset.card_range m))

private lemma card_topMarginal_le (R : IntervalGridRepr G)
    (hinj : Function.Injective (gridBlock R)) :
    #(Finset.univ.filter fun x : Fin n ↦ IsTopMarginal R x) ≤ (2 * n + 4) / 5 :=
  card_le_of_injOn_lt (f := fun x ↦ (R.left x).1 / 5)
    (fun _ hx₁ _ hx₂ hfeq ↦ hinj (Prod.ext hfeq (le_antisymm
      ((Finset.mem_filter.mp hx₂).2 _ hfeq) ((Finset.mem_filter.mp hx₁).2 _ hfeq.symm))))
    (fun x _ ↦ by have := (R.left x).isLt; omega)

private lemma card_leftMarginal_le (R : IntervalGridRepr G)
    (hinj : Function.Injective (gridBlock R)) :
    #(Finset.univ.filter fun x : Fin n ↦ IsLeftMarginal R x) ≤ (2 * n + 4) / 5 :=
  card_le_of_injOn_lt (f := fun x ↦ (R.right x).1 / 5)
    (fun _ hx₁ _ hx₂ hgeq ↦ hinj (Prod.ext (le_antisymm
      ((Finset.mem_filter.mp hx₁).2 _ hgeq.symm) ((Finset.mem_filter.mp hx₂).2 _ hgeq)) hgeq))
    (fun x _ ↦ by have := (R.right x).isLt; omega)

/-- Every nonempty finite interval graph on `Fin n` with grid representation `R` contains a vertex
of vertex functionality at most `8`. -/
theorem exists_vertexFunctionality_le_eight (R : IntervalGridRepr G) (hn : 0 < n) :
    ∃ x : Fin n, vertexFunctionality G x ≤ 8 := by
  by_cases hn8 : n ≤ 8
  · refine ⟨⟨0, hn⟩, ?_⟩
    have hle := vertexFunctionality_le_natCard_sub_one G ⟨0, hn⟩
    rw [Nat.card_fin] at hle
    omega
  · by_cases hinj : Function.Injective (gridBlock R)
    · let T : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ IsTopMarginal R x
      let L : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ IsLeftMarginal R x
      have hcard_lt : #(T ∪ L) < n := by
        have hT : #T ≤ (2 * n + 4) / 5 := card_topMarginal_le R hinj
        have hL : #L ≤ (2 * n + 4) / 5 := card_leftMarginal_le R hinj
        have hTL : #(T ∪ L) ≤ #T + #L := Finset.card_union_le T L
        omega
      have hne : (Finset.univ \ (T ∪ L)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have heq : T ∪ L = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hemp
        rw [heq, Finset.card_fin] at hcard_lt
        exact lt_irrefl n hcard_lt
      obtain ⟨x, hx⟩ := hne
      have hx_not_T : ¬ IsTopMarginal R x := fun h ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))
      have hx_not_L : ¬ IsLeftMarginal R x := fun h ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))
      rw [isTopMarginal_iff] at hx_not_T; push Not at hx_not_T
      rw [isLeftMarginal_iff] at hx_not_L; push Not at hx_not_L
      obtain ⟨y, hy_stripe, hy_gt⟩ := hx_not_T
      obtain ⟨z, hz_stripe, hz_lt⟩ := hx_not_L
      have hry : R.right x < R.right y := by rw [Fin.lt_def]; omega
      have hlz : R.left z < R.left x := by rw [Fin.lt_def]; omega
      have hxy : horizDist R x y ≤ 4 := by rw [horizDist_def]; omega
      have hxz : vertDist R x z ≤ 4 := by rw [vertDist_def]; omega
      exact ⟨x, vertexFunctionality_le_two_mul R (d := 4) hry hlz hxy hxz⟩
    · rw [Function.not_injective_iff] at hinj
      obtain ⟨u, v, hblk, huv⟩ := hinj
      have hh : horizDist R u v ≤ 4 := by
        have h1 : (R.left u).1 / 5 = (R.left v).1 / 5 := congrArg Prod.fst hblk
        rw [horizDist_def]; omega
      have hv : vertDist R u v ≤ 4 := by
        have h2 : (R.right u).1 / 5 = (R.right v).1 / 5 := congrArg Prod.snd hblk
        rw [vertDist_def]; omega
      have hman : manhattanDist R u v ≤ 8 := by rw [manhattanDist_def]; omega
      have hsd : vertexSymmDiff G u v ≤ 6 := by
        have hle := vertexSymmDiff_le_sub_two R huv; omega
      have hfun := vertexFunctionality_le_vertexSymmDiff_add_one (G := G) huv
      exact ⟨u, by omega⟩

/-- Every finite closed-interval graph has functionality at most `8`. -/
theorem isIntervalGraph_functionality_le_eight {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsClosedIntervalGraph G) : functionality G ≤ 8 := by
  refine functionality_le_iff.mpr fun s hs ↦ ?_
  have : Nonempty s := hs.to_subtype
  let e : s ≃ Fin (Nat.card s) := Finite.equivFin s
  let H : SimpleGraph (Fin (Nat.card s)) := (G.induce s).comap e.symm
  let iso : G.induce s ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change (G.induce s).Adj (e.symm (e a)) (e.symm (e b)) ↔ (G.induce s).Adj a b
        rw [e.symm_apply_apply, e.symm_apply_apply] }
  have hH : IsClosedIntervalGraph H :=
    (PaperLib.SimpleGraph.Iso.isClosedIntervalGraph_iff iso).mp (hG.induce s)
  obtain ⟨R⟩ := hH.exists_intervalGridRepr
  have hn : 0 < Nat.card s := Nat.card_pos
  obtain ⟨x, hx⟩ := exists_vertexFunctionality_le_eight R hn
  refine ⟨e.symm x, ?_⟩
  rw [← PaperLib.SimpleGraph.Iso.vertexFunctionality_eq iso (e.symm x)]
  have he : iso (e.symm x) = x := e.apply_symm_apply x
  rwa [he]

/-- Every finite one-dimensional box intersection graph has functionality at most `8`. -/
theorem isBoxIntersectionGraph_one_functionality_le_eight {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsBoxIntersectionGraph G 1) : functionality G ≤ 8 :=
  isIntervalGraph_functionality_le_eight
    (isClosedIntervalGraph_iff_isBoxIntersectionGraph_one.mpr hG)

/-- The class of closed-interval graphs has bounded functionality. -/
theorem hasBoundedFunctionality_intervalGraphClass :
    PaperLib.SimpleGraph.GraphClass.HasBoundedFunctionality closedIntervalGraphClass := by
  rw [PaperLib.SimpleGraph.GraphClass.hasBoundedFunctionality_def]
  exact ⟨8, fun _ _ G hG ↦
    isIntervalGraph_functionality_le_eight ((closedIntervalGraphClass_apply G).mp hG)⟩

/-- The class of one-dimensional box intersection graphs has bounded functionality. -/
theorem hasBoundedFunctionality_boxIntersectionClass_one :
    PaperLib.SimpleGraph.GraphClass.HasBoundedFunctionality (boxIntersectionClass 1) := by
  rw [← closedIntervalGraphClass_eq_boxIntersectionClass_one]
  exact hasBoundedFunctionality_intervalGraphClass

/-- Every path graph `pathGraph n` is a closed-interval graph, realized by the closed unit
intervals `[v, v + 1]` for `v : Fin n`. -/
theorem isIntervalGraph_pathGraph (n : ℕ) : IsClosedIntervalGraph (pathGraph n) := by
  rw [isClosedIntervalGraph_iff_le]
  refine ⟨fun v ↦ (v : ℝ), fun v ↦ (v : ℝ) + 1, fun v ↦ by linarith, fun u v huv ↦ ?_⟩
  rw [pathGraph_adj]
  have hne : (u : ℕ) ≠ (v : ℕ) := fun h ↦ huv (Fin.ext h)
  have hcast₁ : ((u : ℝ) ≤ (v : ℝ) + 1) ↔ (u : ℕ) ≤ (v : ℕ) + 1 := by exact_mod_cast Iff.rfl
  have hcast₂ : ((v : ℝ) ≤ (u : ℝ) + 1) ↔ (v : ℕ) ≤ (u : ℕ) + 1 := by exact_mod_cast Iff.rfl
  rw [hcast₁, hcast₂]
  omega

/-- Concrete non-vacuity witness in the `9 ≤ n` regime: `pathGraph 10` is a connected `10`-vertex
closed-interval graph of functionality `1` (in particular at most `8`). -/
theorem functionality_pathGraph_ten :
    IsClosedIntervalGraph (pathGraph 10) ∧ functionality (pathGraph 10) = 1 := by
  refine ⟨isIntervalGraph_pathGraph 10, le_antisymm ?_ ?_⟩
  · refine functionality_le_iff.mpr fun s ⟨v₀, hv₀⟩ ↦ ?_
    classical
    let S : Finset (Fin 10) := s.toFinite.toFinset
    have hSne : S.Nonempty := ⟨v₀, (Set.Finite.mem_toFinset _).mpr hv₀⟩
    let m : Fin 10 := S.min' hSne
    have hm_s : m ∈ s := (Set.Finite.mem_toFinset _).mp (Finset.min'_mem S hSne)
    have hsub : Set.Subsingleton (((pathGraph 10).induce s).neighborSet ⟨m, hm_s⟩) := by
      intro ⟨w₁, hw₁s⟩ hadj₁ ⟨w₂, hw₂s⟩ hadj₂
      have hw₁_ge : (m : ℕ) ≤ (w₁ : ℕ) :=
        Finset.min'_le S w₁ ((Set.Finite.mem_toFinset _).mpr hw₁s)
      have hw₂_ge : (m : ℕ) ≤ (w₂ : ℕ) :=
        Finset.min'_le S w₂ ((Set.Finite.mem_toFinset _).mpr hw₂s)
      change (pathGraph 10).Adj m w₁ at hadj₁
      change (pathGraph 10).Adj m w₂ at hadj₂
      have h₁ : (m : ℕ) + 1 = (w₁ : ℕ) ∨ (w₁ : ℕ) + 1 = (m : ℕ) := pathGraph_adj.mp hadj₁
      have h₂ : (m : ℕ) + 1 = (w₂ : ℕ) ∨ (w₂ : ℕ) + 1 = (m : ℕ) := pathGraph_adj.mp hadj₂
      exact Subtype.ext (Fin.ext (by dsimp only; omega))
    exact ⟨⟨m, hm_s⟩, (isVertexFunctionOfSet_neighborSet ((pathGraph 10).induce s)
      ⟨m, hm_s⟩).vertexFunctionality_le.trans (Set.ncard_le_one_iff_subsingleton.mpr hsub)⟩
  · obtain ⟨y, hy⟩ := exists_vertexFunctionality_le_functionality (pathGraph 10)
    have hne0 : vertexFunctionality (pathGraph 10) y ≠ 0 := fun h0 ↦ by
      obtain ⟨k, hk0, x, hx⟩ :
          ∃ k, k = 0 ∧ ∃ x : Fin k → Fin 10, IsVertexFunctionOf (pathGraph 10) y x :=
        ⟨vertexFunctionality (pathGraph 10) y, h0,
          exists_isVertexFunctionOf_vertexFunctionality (pathGraph 10) y⟩
      subst hk0
      obtain ⟨_, hund⟩ := isVertexFunctionOf_iff_forall_undistinguished.mp hx
      let z₁ : Fin 10 := if y = 0 then 1 else ⟨(y : ℕ) - 1, by omega⟩
      let z₂ : Fin 10 := if (y : ℕ) ≤ 4 then 9 else 0
      have hadj₁ : (pathGraph 10).Adj y z₁ := by
        rw [pathGraph_adj]
        dsimp only [z₁]
        split_ifs with hy0
        · subst hy0; left; rfl
        · have hpos : 0 < (y : ℕ) := Nat.pos_of_ne_zero fun h ↦ hy0 (Fin.ext h)
          right; dsimp; omega
      have hz₁y : z₁ ≠ y := ((pathGraph 10).ne_of_adj hadj₁).symm
      have hz₂y : z₂ ≠ y := by
        dsimp only [z₂]
        split_ifs <;> exact Fin.ne_of_val_ne (by dsimp; omega)
      have hnadj₂ : ¬ (pathGraph 10).Adj y z₂ := by
        rw [pathGraph_adj]; dsimp only [z₂]; split_ifs <;> omega
      exact hnadj₂ ((hund z₁ z₂ hz₁y (fun i ↦ i.elim0) hz₂y (fun i ↦ i.elim0)
        (fun i ↦ i.elim0)).mp hadj₁)
    omega

end BoundedFunctionality

end Papers.arxiv_2301_09493
