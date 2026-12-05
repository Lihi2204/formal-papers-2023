module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Tomon, "Coloring lines and Delaunay
   graphs with respect to boxes", arXiv:2301.10129, https://arxiv.org/abs/2301.10129, DOI:
   https://doi.org/10.1002/rsa.21193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10129.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Order.Extension.Linear

/-!
# Point Posets, Chromatic–Independence Bounds, and Non-Vacuity Benchmarks

This module develops the coordinatewise point-poset and chromatic–independence infrastructure
for István Tomon's *Coloring lines and Delaunay graphs with respect to boxes*
(`main.tex`), together with non-vacuity benchmarks on concrete
lines in $\mathbb{R}^3$ and box configurations in $\mathbb{R}^2$:

1. **Coordinatewise point posets, Hasse containment, and Dushnik–Miller order dimension**:
   `PointPoset`, `PointPoset.equiv`, `PointPoset.hasseCopyBoxDelaunayGraph`,
   `PointPoset.hasse_isContained_boxDelaunayGraph`, `HasOrderDimensionLE`, and
   `hasOrderDimensionLE_pointPoset`.
2. **Chromatic–independence inequalities**:
   `exists_chromaticNumber_eq_coe`, `card_le_chromaticNumber_mul_indepNum`,
   `le_chromaticNumber_of_indepNum`, `exists_chromaticNumber_eq_coe_and_le_of_indepNum`, and
   `ceil_div_le_chromaticNumber_of_indepNum`.
3. **Concrete geometric benchmarks**:
   `benchmarkLineFamily3D`, `cliqueFree_lineIntersectionGraph_benchmarkLineFamily3D`,
   `two_le_chromaticNumber_benchmarkLineFamily3D`, `unitSquareCorners`,
   `boxDelaunayGraph_unitSquareCorners_outcomes`, and
   `free_completeBipartiteGraph_two_unitSquareHorizontalBoxes`.

## Main declarations

- `PointPoset`, `PointPoset.equiv`, `PointPoset.hasseCopyBoxDelaunayGraph`,
  `PointPoset.hasse_isContained_boxDelaunayGraph`, `HasOrderDimensionLE`,
  `hasOrderDimensionLE_pointPoset`.
- `exists_chromaticNumber_eq_coe`, `card_le_chromaticNumber_mul_indepNum`,
  `le_chromaticNumber_of_indepNum`, `exists_chromaticNumber_eq_coe_and_le_of_indepNum`,
  `ceil_div_le_chromaticNumber_of_indepNum`.
- `benchmarkLineFamily3D`, `cliqueFree_lineIntersectionGraph_benchmarkLineFamily3D`,
  `two_le_chromaticNumber_benchmarkLineFamily3D`, `unitSquareCorners`,
  `boxDelaunayGraph_unitSquareCorners_outcomes`,
  `free_completeBipartiteGraph_two_unitSquareHorizontalBoxes`.

## Source correspondence

- `main.tex` (`arXiv:2301.10129`), Section 1.1:
  `exists_chromaticNumber_eq_coe`, `card_le_chromaticNumber_mul_indepNum`,
  `le_chromaticNumber_of_indepNum`, `exists_chromaticNumber_eq_coe_and_le_of_indepNum`,
  `ceil_div_le_chromaticNumber_of_indepNum`.
- `main.tex` (`arXiv:2301.10129`), Section 5.3 (Delaunay graphs
  and posets): `PointPoset`, `PointPoset.hasseCopyBoxDelaunayGraph`,
  `PointPoset.hasse_isContained_boxDelaunayGraph`, `HasOrderDimensionLE`,
  `hasOrderDimensionLE_pointPoset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_10129

open Finset
open scoped SimpleGraph

/-! ### 1. Coordinatewise Point Posets, Hasse Containment, and Poset Dimension -/

/-- Wrapper equipping a finite point set `P : Finset (EuclideanSpace ℝ (Fin d))` with its
coordinatewise partial order `x ≼ y ↔ ∀ i, x i ≤ y i`. -/
@[ext]
structure PointPoset {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) where
  /-- Construct a `PointPoset P` element from a subtype element of `P`. -/
  ofMem ::
  /-- Underlying point in the subtype `P`. -/
  toSubtype : P

namespace PointPoset

/-- Canonical equivalence between `PointPoset P` and the subtype `P`. -/
def equiv {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) : PointPoset P ≃ P where
  toFun x := x.toSubtype
  invFun y := ⟨y⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (x : PointPoset P) :
    equiv P x = x.toSubtype := rfl

@[simp, grind =]
theorem equiv_symm_apply {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (y : P) :
    (equiv P).symm y = ⟨y⟩ := rfl

/-- Finite vertex instance on `PointPoset P`. -/
instance instFintype {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) : Fintype (PointPoset P) :=
  Fintype.ofEquiv P (equiv P).symm

@[simp, grind =]
theorem card_pointPoset {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    Fintype.card (PointPoset P) = P.card := by
  rw [Fintype.card_congr (equiv P), Fintype.card_coe]

/-- Coordinatewise partial order on `PointPoset P`: `x ≤ y` iff every coordinate of `x` is at most
the corresponding coordinate of `y`. -/
instance instPartialOrder {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    PartialOrder (PointPoset P) where
  le x y := ∀ i : Fin d,
    (x.toSubtype : EuclideanSpace ℝ (Fin d)) i ≤ (y.toSubtype : EuclideanSpace ℝ (Fin d)) i
  le_refl _ _ := le_rfl
  le_trans _ _ _ hxy hyz i := (hxy i).trans (hyz i)
  le_antisymm x y hxy hyx := by
    apply PointPoset.ext
    apply Subtype.ext
    ext i
    exact le_antisymm (hxy i) (hyx i)

/-- Coordinatewise order characterization on `PointPoset P`. -/
theorem le_iff {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))} {x y : PointPoset P} :
    x ≤ y ↔ ∀ i : Fin d,
      (x.toSubtype : EuclideanSpace ℝ (Fin d)) i ≤ (y.toSubtype : EuclideanSpace ℝ (Fin d)) i :=
  Iff.rfl

private lemma adj_boxDelaunayGraph_of_covBy {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    {u v : PointPoset P} (hcov : u ⋖ v) :
    (boxDelaunayGraph P).Adj u.toSubtype v.toSubtype := by
  rw [boxDelaunayGraph_adj_iff_span]
  refine ⟨fun h ↦ hcov.1.ne (PointPoset.ext h), ?_⟩
  apply Set.Subset.antisymm
  · rintro z ⟨hzB, hzP⟩
    let w : PointPoset P := ⟨⟨z, hzP⟩⟩
    have huw : u ≤ w := fun i ↦ by
      have hle : (u.toSubtype : EuclideanSpace ℝ (Fin d)) i ≤
          (v.toSubtype : EuclideanSpace ℝ (Fin d)) i := hcov.1.le i
      simpa [min_eq_left hle] using (hzB i).1
    have hwv : w ≤ v := fun i ↦ by
      have hle : (u.toSubtype : EuclideanSpace ℝ (Fin d)) i ≤
          (v.toSubtype : EuclideanSpace ℝ (Fin d)) i := hcov.1.le i
      simpa [max_eq_right hle] using (hzB i).2
    by_cases hwu : w = u
    · left
      exact congr_arg (fun p : PointPoset P ↦ (p.toSubtype : EuclideanSpace ℝ (Fin d))) hwu
    · by_cases hwv' : w = v
      · right
        exact congr_arg (fun p : PointPoset P ↦ (p.toSubtype : EuclideanSpace ℝ (Fin d))) hwv'
      · exact (hcov.2 (lt_of_le_of_ne huw (Ne.symm hwu)) (lt_of_le_of_ne hwv hwv')).elim
  · rintro z (rfl | rfl)
    · exact ⟨SetLike.mem_coe.mpr (AxisBox.left_mem_span _ _), u.toSubtype.2⟩
    · exact ⟨SetLike.mem_coe.mpr (AxisBox.right_mem_span _ _), v.toSubtype.2⟩

/-- The Hasse diagram of `PointPoset P` embeds as a spanning subgraph copy into
`boxDelaunayGraph P`: whenever `u ⋖ v` in `PointPoset P`, `AxisBox.span u v` meets `P` in
precisely `{u, v}`. -/
def hasseCopyBoxDelaunayGraph {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    SimpleGraph.Copy (SimpleGraph.hasse (PointPoset P)) (boxDelaunayGraph P) where
  toHom :=
    { toFun x := x.toSubtype
      map_rel' := by
        rintro u v (huv | hvu)
        · exact adj_boxDelaunayGraph_of_covBy huv
        · exact (adj_boxDelaunayGraph_of_covBy hvu).symm }
  injective' _ _ h := PointPoset.ext h

@[simp, grind =]
theorem hasseCopyBoxDelaunayGraph_apply {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (x : PointPoset P) :
    hasseCopyBoxDelaunayGraph P x = x.toSubtype := rfl

/-- The Hasse diagram of `PointPoset P` is contained as a subgraph in `boxDelaunayGraph P`. -/
theorem hasse_isContained_boxDelaunayGraph {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    SimpleGraph.hasse (PointPoset P) ⊑ boxDelaunayGraph P :=
  (hasseCopyBoxDelaunayGraph P).isContained

end PointPoset

/-- A partial order `P` has Dushnik–Miller order dimension at most `d` if the order relation on `P`
is the intersection of `d` linear order relations `L i` on `P`. -/
def HasOrderDimensionLE (P : Type*) [PartialOrder P] (d : ℕ) : Prop :=
  ∃ L : Fin d → P → P → Prop,
    (∀ i : Fin d, IsLinearOrder P (L i)) ∧
    ∀ x y : P, x ≤ y ↔ ∀ i : Fin d, L i x y

/-- Definitional expansion of `HasOrderDimensionLE`. -/
theorem hasOrderDimensionLE_def (P : Type*) [PartialOrder P] (d : ℕ) :
    HasOrderDimensionLE P d ↔
      ∃ L : Fin d → P → P → Prop,
        (∀ i : Fin d, IsLinearOrder P (L i)) ∧
        ∀ x y : P, x ≤ y ↔ ∀ i : Fin d, L i x y := Iff.rfl

/-- Every coordinatewise point poset `PointPoset P` in `ℝᵈ` has Dushnik–Miller order dimension at
most `d`, witnessed by extending each partial order `Rᵢ u v := u ≤ v ∨ uᵢ < vᵢ` via Szpilrajn's
theorem (`extend_partialOrder`). -/
theorem hasOrderDimensionLE_pointPoset {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) :
    HasOrderDimensionLE (PointPoset P) d := by
  let R : Fin d → PointPoset P → PointPoset P → Prop := fun i u v ↦
    u ≤ v ∨ (u.toSubtype : EuclideanSpace ℝ (Fin d)) i < (v.toSubtype : EuclideanSpace ℝ (Fin d)) i
  have hPO : ∀ i : Fin d, IsPartialOrder (PointPoset P) (R i) := fun i ↦
    { refl := fun u ↦ Or.inl le_rfl
      trans := by
        rintro u v w (huv | huv) (hvw | hvw)
        · exact Or.inl (huv.trans hvw)
        · exact Or.inr ((huv i).trans_lt hvw)
        · exact Or.inr (huv.trans_le (hvw i))
        · exact Or.inr (huv.trans hvw)
      antisymm := by
        rintro u v (huv | huv) (hvu | hvu)
        · exact le_antisymm huv hvu
        · exact (lt_irrefl _ ((huv i).trans_lt hvu)).elim
        · exact (lt_irrefl _ (huv.trans_le (hvu i))).elim
        · exact (lt_irrefl _ (huv.trans hvu)).elim }
  have hext : ∀ i : Fin d, ∃ s : PointPoset P → PointPoset P → Prop,
      IsLinearOrder (PointPoset P) s ∧ R i ≤ s := fun i ↦ by
    have := hPO i
    exact extend_partialOrder (R i)
  choose L hLlin hRL using hext
  refine ⟨L, hLlin, fun x y ↦ ⟨fun hxy i ↦ hRL i x y (Or.inl hxy), fun hL i ↦ ?_⟩⟩
  by_contra! hlt
  have hyx : L i y x := hRL i y x (Or.inr hlt)
  have hxy_eq : x = y := by
    have := hLlin i
    exact antisymm (hL i) hyx
  subst hxy_eq
  exact lt_irrefl _ hlt

/-! ### 2. Chromatic–Independence Bounds -/

/-- Every simple graph on a finite vertex type has finite chromatic number realized by some natural
number `k : ℕ`. -/
theorem exists_chromaticNumber_eq_coe {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, G.chromaticNumber = k := by
  cases nonempty_fintype V
  have hne : G.chromaticNumber ≠ ⊤ :=
    SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V, G.colorable_of_fintype⟩
  lift G.chromaticNumber to ℕ using hne with k
  exact ⟨k, rfl⟩

/-- For any finite simple graph `G` on `V`, `|V| ≤ χ(G) * α(G)` in `ℕ∞`. -/
theorem card_le_chromaticNumber_mul_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V : ℕ∞) ≤ G.chromaticNumber * (G.indepNum : ℕ∞) := by
  classical
  obtain ⟨k, hk⟩ := exists_chromaticNumber_eq_coe G
  have hcol : G.Colorable k := SimpleGraph.chromaticNumber_le_iff_colorable.mp hk.le
  obtain ⟨C⟩ := hcol
  have hfib : ∀ i : Fin k, #(univ.filter fun v : V ↦ C v = i) ≤ G.indepNum := by
    intro i
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    intro u hu v hv _ hadj
    rw [mem_coe, mem_filter] at hu hv
    exact C.valid hadj (hu.2.trans hv.2.symm)
  have hcard : Fintype.card V ≤ k * G.indepNum := by
    calc Fintype.card V
        = ∑ i : Fin k, #(univ.filter fun v : V ↦ C v = i) := by
          rw [← card_univ, card_eq_sum_card_fiberwise (f := C) (t := univ) (fun _ _ ↦ mem_univ _)]
      _ ≤ ∑ _i : Fin k, G.indepNum := Finset.sum_le_sum fun i _ ↦ hfib i
      _ = k * G.indepNum := by simp
  rw [hk, ← Nat.cast_mul]
  exact Nat.cast_le.mpr hcard

/-- If `(k - 1) * G.indepNum < Fintype.card V`, then `(k : ℕ∞) ≤ G.chromaticNumber`. -/
theorem le_chromaticNumber_of_indepNum {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : (k - 1) * G.indepNum < Fintype.card V) :
    (k : ℕ∞) ≤ G.chromaticNumber := by
  obtain ⟨m, hm⟩ := exists_chromaticNumber_eq_coe G
  have hmul : Fintype.card V ≤ m * G.indepNum := by
    have h' := card_le_chromaticNumber_mul_indepNum G
    rw [hm, ← Nat.cast_mul, Nat.cast_le] at h'
    exact h'
  have hlt : (k - 1) * G.indepNum < m * G.indepNum := h.trans_le hmul
  have hkm : k - 1 < m := Nat.lt_of_mul_lt_mul_right hlt
  rw [hm, Nat.cast_le]
  omega

/-- Real-valued ratio version: if `0 < Fintype.card V` and `b * α(G) ≤ |V|`, then
`∃ k : ℕ, G.chromaticNumber = k ∧ b ≤ k`. -/
theorem exists_chromaticNumber_eq_coe_and_le_of_indepNum {V : Type*} [Fintype V]
    {G : SimpleGraph V} {b : ℝ} (hV : 0 < Fintype.card V)
    (hb : b * (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ)) :
    ∃ k : ℕ, G.chromaticNumber = k ∧ b ≤ (k : ℝ) := by
  obtain ⟨k, hk⟩ := exists_chromaticNumber_eq_coe G
  refine ⟨k, hk, ?_⟩
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp hV
  have hindep_pos : 0 < G.indepNum := by
    have h1 : ({v₀} : Finset V).card ≤ G.indepNum :=
      SimpleGraph.IsIndepSet.card_le_indepNum (t := {v₀}) (by simp)
    simp only [card_singleton] at h1
    omega
  have hmul : (Fintype.card V : ℝ) ≤ (k : ℝ) * (G.indepNum : ℝ) := by
    have h' := card_le_chromaticNumber_mul_indepNum G
    rw [hk, ← Nat.cast_mul, Nat.cast_le] at h'
    exact_mod_cast h'
  exact le_of_mul_le_mul_right (hb.trans hmul) (Nat.cast_pos.mpr hindep_pos)

/-- Ceiling version: if `0 < Fintype.card V` and `b * α(G) ≤ |V|`, then
`(⌈b⌉₊ : ℕ∞) ≤ G.chromaticNumber`. -/
theorem ceil_div_le_chromaticNumber_of_indepNum {V : Type*} [Fintype V]
    {G : SimpleGraph V} {b : ℝ} (hV : 0 < Fintype.card V)
    (hb : b * (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ)) :
    (⌈b⌉₊ : ℕ∞) ≤ G.chromaticNumber := by
  obtain ⟨k, hk, hbk⟩ := exists_chromaticNumber_eq_coe_and_le_of_indepNum hV hb
  rw [hk, Nat.cast_le]
  exact Nat.ceil_le.mpr hbk

/-! ### 3. Concrete Geometric Non-Vacuity Benchmarks -/

section Benchmarks

/-- The `x`-axis in `ℝ³` as a `1`-dimensional affine subspace. -/
noncomputable def xAxisLine3D : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  AffineSubspace.mk' 0 (ℝ ∙ EuclideanSpace.single 0 (1 : ℝ))

/-- The `y`-axis in `ℝ³` as a `1`-dimensional affine subspace. -/
noncomputable def yAxisLine3D : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  AffineSubspace.mk' 0 (ℝ ∙ EuclideanSpace.single 1 (1 : ℝ))

/-- A skew affine line `(0, 0, 1) + ℝ · (1, 1, 0)` in `ℝ³` disjoint from both coordinate axes. -/
noncomputable def skewLine3D : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  AffineSubspace.mk' (EuclideanSpace.single 2 (1 : ℝ))
    (ℝ ∙ (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)))

private lemma xAxisLine3D_ne_yAxisLine3D : xAxisLine3D ≠ yAxisLine3D := by
  intro h
  have hmem : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ xAxisLine3D := by
    rw [xAxisLine3D, AffineSubspace.mem_mk']
    simp
  rw [h, yAxisLine3D, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero,
    Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
  simp at h0

private lemma skewLine3D_disjoint_xAxisLine3D :
    ((skewLine3D : Set (EuclideanSpace ℝ (Fin 3))) ∩
      (xAxisLine3D : Set (EuclideanSpace ℝ (Fin 3)))) = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, SetLike.mem_coe, skewLine3D, xAxisLine3D,
    AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub, sub_zero,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  have h2a := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) ha
  have h2b := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hb
  simp at h2a h2b
  linarith

private lemma skewLine3D_disjoint_yAxisLine3D :
    ((skewLine3D : Set (EuclideanSpace ℝ (Fin 3))) ∩
      (yAxisLine3D : Set (EuclideanSpace ℝ (Fin 3)))) = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, SetLike.mem_coe, skewLine3D, yAxisLine3D,
    AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub, sub_zero,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  have h2a := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) ha
  have h2b := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hb
  simp at h2a h2b
  linarith

private lemma skewLine3D_ne_xAxisLine3D : skewLine3D ≠ xAxisLine3D := by
  intro h
  have hmem : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
      ((skewLine3D : Set _) ∩ (xAxisLine3D : Set _)) := by
    refine ⟨?_, ?_⟩
    · exact AffineSubspace.self_mem_mk' _ _
    · rw [← h]; exact AffineSubspace.self_mem_mk' _ _
  rw [skewLine3D_disjoint_xAxisLine3D] at hmem
  exact hmem

private lemma skewLine3D_ne_yAxisLine3D : skewLine3D ≠ yAxisLine3D := by
  intro h
  have hmem : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
      ((skewLine3D : Set _) ∩ (yAxisLine3D : Set _)) := by
    refine ⟨?_, ?_⟩
    · exact AffineSubspace.self_mem_mk' _ _
    · rw [← h]; exact AffineSubspace.self_mem_mk' _ _
  rw [skewLine3D_disjoint_yAxisLine3D] at hmem
  exact hmem

/-- Concrete 3-element family of genuine lines in `ℝ³`: the `x`-axis, the `y`-axis (meeting at
`0`), and a skew line at height `z = 1`. -/
noncomputable def benchmarkLineFamily3D : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :=
  Finset.cons skewLine3D
    (Finset.cons xAxisLine3D {yAxisLine3D} (by simp [xAxisLine3D_ne_yAxisLine3D]))
    (by simp [skewLine3D_ne_xAxisLine3D, skewLine3D_ne_yAxisLine3D])

/-- `benchmarkLineFamily3D` consists of `3` genuine `1`-dimensional affine lines in `ℝ³` whose
intersection graph is triangle-free. -/
theorem cliqueFree_lineIntersectionGraph_benchmarkLineFamily3D :
    benchmarkLineFamily3D.card = 3 ∧
      (∀ ℓ ∈ benchmarkLineFamily3D, Module.finrank ℝ ℓ.direction = 1) ∧
      (lineIntersectionGraph benchmarkLineFamily3D).CliqueFree 3 := by
  refine ⟨by simp [benchmarkLineFamily3D], ?_, ?_⟩
  · intro ℓ hℓ
    simp only [benchmarkLineFamily3D, mem_cons, mem_singleton] at hℓ
    rcases hℓ with rfl | rfl | rfl
    · rw [skewLine3D, AffineSubspace.direction_mk']
      refine finrank_span_singleton fun h0 ↦ ?_
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
      simp at this
    · rw [xAxisLine3D, AffineSubspace.direction_mk']
      refine finrank_span_singleton fun h0 ↦ ?_
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
      simp at this
    · rw [yAxisLine3D, AffineSubspace.direction_mk']
      refine finrank_span_singleton fun h0 ↦ ?_
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
      simp at this
  · classical
    intro s ⟨hclique, hcard⟩
    have hsub : s ⊆ Finset.univ := Finset.subset_univ s
    have huniv : (Finset.univ : Finset benchmarkLineFamily3D).card = 3 := by
      rw [Finset.card_univ, Fintype.card_coe]
      simp only [benchmarkLineFamily3D, Finset.card_cons, Finset.card_singleton]
    have hs_eq : s = Finset.univ := Finset.eq_of_subset_of_card_le hsub (by omega)
    let ℓs : benchmarkLineFamily3D := ⟨skewLine3D, by simp [benchmarkLineFamily3D]⟩
    let ℓx : benchmarkLineFamily3D := ⟨xAxisLine3D, by simp [benchmarkLineFamily3D]⟩
    have hne : ℓs ≠ ℓx := fun h ↦ skewLine3D_ne_xAxisLine3D (congr_arg Subtype.val h)
    have hadj : (lineIntersectionGraph benchmarkLineFamily3D).Adj ℓs ℓx :=
      hclique (by simp [hs_eq]) (by simp [hs_eq]) hne
    rcases hadj with ⟨_, p, hp⟩
    rw [skewLine3D_disjoint_xAxisLine3D] at hp
    exact hp

/-- `lineIntersectionGraph benchmarkLineFamily3D` has chromatic number at least `2` (since the `x`-
and `y`-axes intersect at the origin). -/
theorem two_le_chromaticNumber_benchmarkLineFamily3D :
    (2 : ℕ∞) ≤ (lineIntersectionGraph benchmarkLineFamily3D).chromaticNumber := by
  let ℓx : benchmarkLineFamily3D := ⟨xAxisLine3D, by simp [benchmarkLineFamily3D]⟩
  let ℓy : benchmarkLineFamily3D := ⟨yAxisLine3D, by simp [benchmarkLineFamily3D]⟩
  have hadj : (lineIntersectionGraph benchmarkLineFamily3D).Adj ℓx ℓy := by
    refine ⟨fun h ↦ xAxisLine3D_ne_yAxisLine3D (congr_arg Subtype.val h), 0, ?_, ?_⟩
    · exact AffineSubspace.self_mem_mk' _ _
    · exact AffineSubspace.self_mem_mk' _ _
  let f : Fin 2 → benchmarkLineFamily3D := ![ℓx, ℓy]
  refine SimpleGraph.le_chromaticNumber_of_pairwise_adj (by simp) f ?_
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hadj
  · exact hadj.symm
  · exact (hij rfl).elim

/-- Lower-left corner `(0, 0)` of the unit square in `ℝ²`. -/
noncomputable def unitCorner00 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]

/-- Lower-right corner `(1, 0)` of the unit square in `ℝ²`. -/
noncomputable def unitCorner10 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Upper-left corner `(0, 1)` of the unit square in `ℝ²`. -/
noncomputable def unitCorner01 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Upper-right corner `(1, 1)` of the unit square in `ℝ²`. -/
noncomputable def unitCorner11 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

private lemma unitCorners_pairwise_ne :
    unitCorner00 ≠ unitCorner10 ∧ unitCorner00 ≠ unitCorner01 ∧ unitCorner00 ≠ unitCorner11 ∧
    unitCorner10 ≠ unitCorner01 ∧ unitCorner10 ≠ unitCorner11 ∧ unitCorner01 ≠ unitCorner11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [unitCorner00, unitCorner10] at this
  · have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [unitCorner00, unitCorner01] at this
  · have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [unitCorner00, unitCorner11] at this
  · have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [unitCorner10, unitCorner01] at this
  · have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [unitCorner10, unitCorner11] at this
  · have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [unitCorner01, unitCorner11] at this

/-- The four corners `{(0, 0), (1, 0), (0, 1), (1, 1)}` of the unit square in `ℝ²`. -/
noncomputable def unitSquareCorners : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.cons unitCorner00
    (Finset.cons unitCorner10
      (Finset.cons unitCorner01 {unitCorner11} (by simp [unitCorners_pairwise_ne.2.2.2.2.2]))
      (by simp [unitCorners_pairwise_ne.2.2.2.1, unitCorners_pairwise_ne.2.2.2.2.1]))
    (by simp [unitCorners_pairwise_ne.1, unitCorners_pairwise_ne.2.1,
      unitCorners_pairwise_ne.2.2.1])

/-- Benchmark verification on `unitSquareCorners`: `(0, 0)` and `(1, 0)` are adjacent in
`boxDelaunayGraph unitSquareCorners` (positive outcome), whereas opposite corners `(0, 0)` and
`(1, 1)` are not adjacent because every enclosing box also contains `(1, 0)` (negative outcome). -/
theorem boxDelaunayGraph_unitSquareCorners_outcomes :
    let q00 : unitSquareCorners := ⟨unitCorner00, by simp [unitSquareCorners]⟩
    let q10 : unitSquareCorners := ⟨unitCorner10, by simp [unitSquareCorners]⟩
    let q11 : unitSquareCorners := ⟨unitCorner11, by simp [unitSquareCorners]⟩
    (boxDelaunayGraph unitSquareCorners).Adj q00 q10 ∧
      ¬ (boxDelaunayGraph unitSquareCorners).Adj q00 q11 := by
  dsimp only
  let q00 : unitSquareCorners := ⟨unitCorner00, by simp [unitSquareCorners]⟩
  let q10 : unitSquareCorners := ⟨unitCorner10, by simp [unitSquareCorners]⟩
  let q11 : unitSquareCorners := ⟨unitCorner11, by simp [unitSquareCorners]⟩
  refine ⟨?_, ?_⟩
  · rw [boxDelaunayGraph_adj_iff_span]
    refine ⟨fun h ↦ unitCorners_pairwise_ne.1 (congr_arg Subtype.val h), ?_⟩
    apply Set.Subset.antisymm
    · rintro z ⟨hzB, hzP⟩
      simp only [unitSquareCorners, mem_coe, mem_cons, mem_singleton] at hzP
      rcases hzP with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have h1 := (hzB 1).2
        norm_num [unitCorner00, unitCorner10, unitCorner01] at h1
      · have h1 := (hzB 1).2
        norm_num [unitCorner00, unitCorner10, unitCorner11] at h1
    · rintro z (rfl | rfl)
      · exact ⟨SetLike.mem_coe.mpr (AxisBox.left_mem_span _ _), q00.2⟩
      · exact ⟨SetLike.mem_coe.mpr (AxisBox.right_mem_span _ _), q10.2⟩
  · rw [boxDelaunayGraph_adj_iff_span]
    rintro ⟨_, hspan⟩
    have hmem : unitCorner10 ∈
        (AxisBox.span unitCorner00 unitCorner11 : Set (EuclideanSpace ℝ (Fin 2))) ∩
          (unitSquareCorners : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine ⟨fun i ↦ ?_, q10.2⟩
      fin_cases i <;> norm_num [unitCorner00, unitCorner10, unitCorner11]
    rw [hspan] at hmem
    rcases hmem with h0 | h1
    · exact unitCorners_pairwise_ne.1 h0.symm
    · exact unitCorners_pairwise_ne.2.2.2.2.1 h1

/-- Two disjoint horizontal boxes `[0, 1] × [0, 0]` and `[0, 1] × [1, 1]` on `unitSquareCorners`
yield a `K_{2,2}`-free `boxIncidenceGraph` of positive average degree. -/
theorem free_completeBipartiteGraph_two_unitSquareHorizontalBoxes :
    let B₀ : AxisBox 2 := AxisBox.span unitCorner00 unitCorner10
    let B₁ : AxisBox 2 := AxisBox.span unitCorner01 unitCorner11
    ∃ hne : B₀ ≠ B₁,
      let ℬ : Finset (AxisBox 2) := Finset.cons B₀ {B₁} (by simp [hne])
      (completeBipartiteGraph (Fin 2) (Fin 2)).Free (boxIncidenceGraph unitSquareCorners ℬ) ∧
        0 < avgDegree (boxIncidenceGraph unitSquareCorners ℬ) := by
  let B₀ : AxisBox 2 := AxisBox.span unitCorner00 unitCorner10
  let B₁ : AxisBox 2 := AxisBox.span unitCorner01 unitCorner11
  have hne : B₀ ≠ B₁ := by
    intro h
    have h1 := congr_arg (fun B : AxisBox 2 ↦ B.lower 1) h
    norm_num [B₀, B₁, unitCorner00, unitCorner10, unitCorner01, unitCorner11] at h1
  refine ⟨hne, ?_, ?_⟩
  · let ℬ : Finset (AxisBox 2) := Finset.cons B₀ {B₁} (by simp [hne])
    rw [free_completeBipartiteGraph_two_pointSetIncidenceGraph_iff]
    intro p₁ _ p₂ _ _ F₁ hF₁ F₂ hF₂ hF ⟨hp₁F₁, hp₁F₂, _, _⟩
    have hdisj : ∀ x : EuclideanSpace ℝ (Fin 2), ¬ (x ∈ B₀ ∧ x ∈ B₁) := by
      rintro x ⟨hx0, hx1⟩
      have h0 := (hx0 1).2
      have h1 := (hx1 1).1
      norm_num [B₀, B₁, unitCorner00, unitCorner10, unitCorner01, unitCorner11] at h0 h1
      linarith
    simp only [mem_cons, mem_singleton] at hF₁ hF₂
    rcases hF₁ with rfl | rfl <;> rcases hF₂ with rfl | rfl
    · exact hF rfl
    · exact hdisj p₁ ⟨hp₁F₁, hp₁F₂⟩
    · exact hdisj p₁ ⟨hp₁F₂, hp₁F₁⟩
    · exact hF rfl
  · classical
    let ℬ : Finset (AxisBox 2) := Finset.cons B₀ {B₁} (by simp [hne])
    let G := boxIncidenceGraph unitSquareCorners ℬ
    rw [avgDegree_def]
    have hV : (0 : ℝ) < Fintype.card (unitSquareCorners ⊕ ℬ) := by
      have h6 : Fintype.card (unitSquareCorners ⊕ ℬ) = 6 := by
        rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
        simp only [unitSquareCorners, ℬ, Finset.card_cons, Finset.card_singleton]
      rw [h6]
      norm_num
    have hE : 0 < G.edgeFinset.card := by
      refine Finset.card_pos.mpr ⟨s(.inl ⟨unitCorner00, by simp [unitSquareCorners]⟩,
        .inr ⟨B₀, by simp [ℬ]⟩), ?_⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact AxisBox.left_mem_span _ _
    have hE' : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by positivity
    exact div_pos hE' hV

end Benchmarks

end Papers.arxiv_2301_10129
