module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandi Klavžar and Eva Zmazek,
   "Strong Edge Geodetic Problem on Complete Multipartite Graphs and some Extremal Graphs for the
   Problem", arXiv:2312.11199 (v1), https://arxiv.org/abs/2312.11199v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeodeticCover

/-!
# Strong Edge Geodetic Number of Cartesian Products of Paths and Complete Graphs

Exact determination of the strong edge geodetic number $\mathrm{sg_e}(P_n \mathbin{\square} K_m)$
for all $m \ge 3$ and $n \ge 2$ on the canonical Cartesian product carrier
`pathGraph n □ completeGraph (Fin m)`. We establish the exact graph metric and horizontal geodesic
structure of $P_n \mathbin{\square} K_m$, prove that every geodesic traversing a vertical
(cross-layer) edge traverses no other vertical edge and connects the corresponding $P_n$-layers,
construct explicit strong edge geodetic sets $U_1, U_2, U_3$ across the three remainder regimes of
$n - \lfloor \sqrt{n} \rfloor^2$, prove matching sharp lower bounds from the pairwise layer-product
inequality, deduce the literature correction $\mathrm{sg_e}(P_2 \mathbin{\square} K_m) = 2m - 1 \ne
2m - 2$ and the square-path specialization $\mathrm{sg_e}(P_{k^2} \mathbin{\square} K_m) = mk$, and
record concrete benchmark evaluations.

## Main declarations (all in `namespace Papers.arxiv_2312_11199`)

* **Metric, horizontal walks, and cross-layer geodesics**:
  `pathGraphGeodesic`, `length_pathGraphGeodesic`, `sub_le_length_walk_pathGraph`,
  `isGeodesic_pathGraphGeodesic`, `mem_edges_walk_pathGraph_of_le_of_lt`,
  `mem_edges_pathGraphGeodesic_of_le_of_lt`, `edist_pathGraph_boxProd_completeGraph`,
  `dist_pathGraph_boxProd_completeGraph`, `length_walk_pathGraph_boxProd_completeGraph_ge`,
  `vertical_edge_unique_of_isGeodesic_pathGraph_boxProd_completeGraph`,
  `pathBoxHorizWalk`, `pathBoxHorizWalk_def`, `length_pathBoxHorizWalk`,
  `isGeodesic_pathBoxHorizWalk`, `mem_edges_pathBoxHorizWalk_of_le_of_lt`,
  `pathBoxCrossWalk`, `pathBoxCrossWalk_def`, `length_pathBoxCrossWalk`,
  `isGeodesic_pathBoxCrossWalk`, `vertical_mem_edges_pathBoxCrossWalk`,
  `horiz_left_mem_edges_pathBoxCrossWalk`.
* **Upper-bound strong edge geodetic witness sets**:
  `isStrongEdgeGeodeticSet_pathGraph_boxProd_completeGraph_sq`,
  `isStrongEdgeGeodeticSet_pathGraph_boxProd_completeGraph_add_le`,
  `isStrongEdgeGeodeticSet_pathGraph_boxProd_completeGraph_add_gt`.
* **Layer-product inequality and exact evaluations**:
  `layer_card_mul_ge`, `strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_eq_sq`,
  `strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_add_le`,
  `strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_add_gt`,
  `strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph`,
  `strongEdgeGeodeticNum_pathGraph_two_boxProd_completeGraph`,
  `strongEdgeGeodeticNum_pathGraph_two_boxProd_completeGraph_ne`,
  `strongEdgeGeodeticNum_pathGraph_sq_boxProd_completeGraph`.
* **Concrete benchmark evaluations**:
  `strongEdgeGeodeticNum_pathGraph_two_boxProd_completeGraph_three`,
  `strongEdgeGeodeticNum_pathGraph_three_boxProd_completeGraph_three`,
  `strongEdgeGeodeticNum_pathGraph_four_boxProd_completeGraph_three`,
  `strongEdgeGeodeticNum_pathGraph_sixteen_boxProd_completeGraph_four`,
  `strongEdgeGeodeticNum_pathGraph_nineteen_boxProd_completeGraph_four`,
  `strongEdgeGeodeticNum_pathGraph_twentyTwo_boxProd_completeGraph_four`.

## Source correspondence

`main.tex`, Section 3 second part (`\label{sec:largest}`,
lines 417–673):
* $P_n$-layer structure and single cross-layer edge property of shortest paths in
  $P_n \mathbin{\square} K_m$ (line 432): `pathGraphGeodesic`,
  `edist_pathGraph_boxProd_completeGraph`, `dist_pathGraph_boxProd_completeGraph`,
  `vertical_edge_unique_of_isGeodesic_pathGraph_boxProd_completeGraph`, `pathBoxHorizWalk`,
  `pathBoxCrossWalk`, `isGeodesic_pathBoxCrossWalk`.
* Upper-bound constructions $U_1, U_2, U_3$ and path assignments $\widehat{U_1}, \widehat{U_2},
  \widehat{U_3}$ (lines 434–633): `isStrongEdgeGeodeticSet_pathGraph_boxProd_completeGraph_sq`,
  `isStrongEdgeGeodeticSet_pathGraph_boxProd_completeGraph_add_le`,
  `isStrongEdgeGeodeticSet_pathGraph_boxProd_completeGraph_add_gt`.
* Sharpness via cross-layer product bounds (lines 635–666): `layer_card_mul_ge`.
* `\label{thm:path-by-complete}` (lines 419–429):
  `strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_eq_sq`,
  `strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_add_le`,
  `strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_add_gt`,
  `strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph`.
* Correction $\mathrm{sg_e}(P_2 \mathbin{\square} K_m) = 2m - 1 \ne 2m - 2$ to Xavier, Mathew,
  Theresal, and Varghese (2020) (lines 149, 369, 417):
  `strongEdgeGeodeticNum_pathGraph_two_boxProd_completeGraph`,
  `strongEdgeGeodeticNum_pathGraph_two_boxProd_completeGraph_ne`.
* Unlabelled corollary on $\mathrm{sg_e}(P_{k^2} \mathbin{\square} K_m) = mk$ (lines 670–672):
  `strongEdgeGeodeticNum_pathGraph_sq_boxProd_completeGraph`.
* Concrete figure and small-order instances (`\label{fig:some-paths-1}` at $n = 16$,
  `\label{fig:some-paths-2}` at $n = 19$, `\label{fig:some-paths-3}` at $n = 22$):
  `strongEdgeGeodeticNum_pathGraph_two_boxProd_completeGraph_three`,
  `strongEdgeGeodeticNum_pathGraph_three_boxProd_completeGraph_three`,
  `strongEdgeGeodeticNum_pathGraph_four_boxProd_completeGraph_three`,
  `strongEdgeGeodeticNum_pathGraph_sixteen_boxProd_completeGraph_four`,
  `strongEdgeGeodeticNum_pathGraph_nineteen_boxProd_completeGraph_four`,
  `strongEdgeGeodeticNum_pathGraph_twentyTwo_boxProd_completeGraph_four`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2312_11199

open SimpleGraph

/-! ### 1. Metric, Horizontal Walks, and Cross-Layer Geodesics in $P_n \mathbin{\square} K_m$ -/

section BoxProdMetricAndGeodesics

/-- Explicit shortest walk between `x₁` and `x₂` in `SimpleGraph.pathGraph n`, stepping
monotonically along consecutive indices of `Fin n`. -/
def pathGraphGeodesic {n : ℕ} (x₁ x₂ : Fin n) : (pathGraph n).Walk x₁ x₂ :=
  if h : x₁ < x₂ then
    have hlt : x₁.1 < x₂.1 := h
    Walk.cons (pathGraph_adj.mpr (Or.inl rfl)) (pathGraphGeodesic ⟨x₁.1 + 1, by omega⟩ x₂)
  else if h' : x₂ < x₁ then
    have hgt : x₂.1 < x₁.1 := h'
    Walk.cons (pathGraph_adj.mpr (Or.inr (Nat.sub_add_cancel (by omega))))
      (pathGraphGeodesic ⟨x₁.1 - 1, by omega⟩ x₂)
  else
    Walk.nil.copy rfl (le_antisymm (not_lt.mp h') (not_lt.mp h))
termination_by max x₁.1 x₂.1 - min x₁.1 x₂.1
decreasing_by all_goals omega

/-- The length of `pathGraphGeodesic x₁ x₂` equals `max x₁.1 x₂.1 - min x₁.1 x₂.1`. -/
@[simp]
theorem length_pathGraphGeodesic {n : ℕ} (x₁ x₂ : Fin n) :
    (pathGraphGeodesic x₁ x₂).length = max x₁.1 x₂.1 - min x₁.1 x₂.1 := by
  rw [pathGraphGeodesic]
  split_ifs with h h'
  · have hlt : x₁.1 < x₂.1 := h
    rw [Walk.length_cons, length_pathGraphGeodesic ⟨x₁.1 + 1, by omega⟩ x₂]; dsimp; omega
  · have hgt : x₂.1 < x₁.1 := h'
    rw [Walk.length_cons, length_pathGraphGeodesic ⟨x₁.1 - 1, by omega⟩ x₂]; dsimp; omega
  · simp [congrArg Fin.val (le_antisymm (not_lt.mp h') (not_lt.mp h))]
termination_by max x₁.1 x₂.1 - min x₁.1 x₂.1
decreasing_by all_goals omega

/-- Every walk between `x₁` and `x₂` in `pathGraph n` has length at least
`max x₁.1 x₂.1 - min x₁.1 x₂.1`. -/
theorem sub_le_length_walk_pathGraph {n : ℕ} {x₁ x₂ : Fin n} (w : (pathGraph n).Walk x₁ x₂) :
    max x₁.1 x₂.1 - min x₁.1 x₂.1 ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj q ih => have := pathGraph_adj.mp hadj; rw [Walk.length_cons]; omega

private lemma edist_pathGraph_eq_sub {n : ℕ} (x₁ x₂ : Fin n) :
    (pathGraph n).edist x₁ x₂ = ((max x₁.1 x₂.1 - min x₁.1 x₂.1 : ℕ) : ℕ∞) := by
  refine le_antisymm ((edist_le (pathGraphGeodesic x₁ x₂)).trans_eq (by simp)) ?_
  rw [edist_eq_sInf]
  exact le_sInf fun _ ⟨w, hw⟩ ↦ hw ▸ Nat.cast_le.mpr (sub_le_length_walk_pathGraph w)

/-- `pathGraphGeodesic x₁ x₂` is a geodesic walk in `pathGraph n`. -/
theorem isGeodesic_pathGraphGeodesic {n : ℕ} (x₁ x₂ : Fin n) :
    (pathGraphGeodesic x₁ x₂).IsGeodesic := by
  rw [Walk.isGeodesic_iff, length_pathGraphGeodesic, SimpleGraph.dist, edist_pathGraph_eq_sub,
    ENat.toNat_natCast]

/-- Every walk between `x₁` and `x₂` in `pathGraph n` traverses every intermediate edge
`s(⟨t, _⟩, ⟨t + 1, _⟩)` for `min x₁.1 x₂.1 ≤ t < max x₁.1 x₂.1`. -/
theorem mem_edges_walk_pathGraph_of_le_of_lt {n : ℕ} {x₁ x₂ : Fin n}
    (w : (pathGraph n).Walk x₁ x₂) {t : ℕ} (ht₁ : min x₁.1 x₂.1 ≤ t)
    (ht₂ : t < max x₁.1 x₂.1) :
    s((⟨t, by have := x₁.isLt; have := x₂.isLt; omega⟩ : Fin n),
      ⟨t + 1, by have := x₁.isLt; have := x₂.isLt; omega⟩) ∈ w.edges := by
  let a : Fin n := ⟨t, by have := x₁.isLt; have := x₂.isLt; omega⟩
  let b : Fin n := ⟨t + 1, by have := x₁.isLt; have := x₂.isLt; omega⟩
  let d : (hasse (Fin n)).Dart := ⟨(a, b), pathGraph_adj.mpr (Or.inl rfl)⟩
  rcases le_total x₁ x₂ with hle | hge
  · exact List.mem_map_of_mem <| Walk.mem_darts_hasse_of_ge_of_le_of_le (Fin n) w (d := d)
      (by change x₁.1 ≤ t; change x₁.1 ≤ x₂.1 at hle; omega) (by change t ≤ t + 1; omega)
      (by change t + 1 ≤ x₂.1; change x₁.1 ≤ x₂.1 at hle; omega)
  · have hmem : s(a, b) ∈ w.reverse.edges := List.mem_map_of_mem <|
      Walk.mem_darts_hasse_of_ge_of_le_of_le (Fin n) w.reverse (d := d)
        (by change x₂.1 ≤ t; change x₂.1 ≤ x₁.1 at hge; omega) (by change t ≤ t + 1; omega)
        (by change t + 1 ≤ x₁.1; change x₂.1 ≤ x₁.1 at hge; omega)
    rwa [Walk.edges_reverse, List.mem_reverse] at hmem

/-- `pathGraphGeodesic x₁ x₂` traverses every intermediate edge `s(⟨t, _⟩, ⟨t + 1, _⟩)` for
`min x₁.1 x₂.1 ≤ t < max x₁.1 x₂.1`. -/
theorem mem_edges_pathGraphGeodesic_of_le_of_lt {n : ℕ} (x₁ x₂ : Fin n) {t : ℕ}
    (ht₁ : min x₁.1 x₂.1 ≤ t) (ht₂ : t < max x₁.1 x₂.1) :
    s((⟨t, by have := x₁.isLt; have := x₂.isLt; omega⟩ : Fin n),
      ⟨t + 1, by have := x₁.isLt; have := x₂.isLt; omega⟩) ∈
      (pathGraphGeodesic x₁ x₂).edges :=
  mem_edges_walk_pathGraph_of_le_of_lt (pathGraphGeodesic x₁ x₂) ht₁ ht₂

private def vertEdgeList {m n : ℕ} :
    ∀ {u v : Fin n × Fin m},
      (pathGraph n □ completeGraph (Fin m)).Walk u v → List (Fin n × Sym2 (Fin m))
  | _, _, .nil => []
  | a, _, .cons (v := b) _ q =>
    if a.1 = b.1 then (a.1, s(a.2, b.2)) :: vertEdgeList q else vertEdgeList q

private lemma mem_vertEdgeList_iff {m n : ℕ} {u v : Fin n × Fin m}
    (w : (pathGraph n □ completeGraph (Fin m)).Walk u v) {x : Fin n} {y₁ y₂ : Fin m}
    (hy : y₁ ≠ y₂) : (x, s(y₁, y₂)) ∈ vertEdgeList w ↔ s((x, y₁), (x, y₂)) ∈ w.edges := by
  induction w with
  | nil => simp [vertEdgeList]
  | @cons a b c hadj q ih =>
    simp only [vertEdgeList, Walk.edges_cons, List.mem_cons]
    split_ifs with hab
    · simp only [List.mem_cons, Prod.mk.injEq, ih]
      refine or_congr_left ⟨fun ⟨hx, hs⟩ ↦ ?_, fun hs ↦ ?_⟩
      · subst hx; rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [Prod.ext_iff, hab.symm]
        · rw [Sym2.eq_swap]; simp [Prod.ext_iff, hab.symm]
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, Sym2.eq_swap⟩
    · refine ⟨fun h ↦ Or.inr (ih.mp h), fun h ↦ h.elim (fun hs ↦ ?_) ih.mpr⟩
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (hab rfl).elim

private lemma sub_add_length_vertEdgeList_le {m n : ℕ} {u v : Fin n × Fin m}
    (w : (pathGraph n □ completeGraph (Fin m)).Walk u v) :
    (max u.1.1 v.1.1 - min u.1.1 v.1.1) + (vertEdgeList w).length ≤ w.length := by
  induction w with
  | nil => simp [vertEdgeList]
  | @cons a b c hadj q ih =>
    simp only [vertEdgeList, Walk.length_cons]
    split_ifs with hab
    · simp only [List.length_cons, hab]; omega
    · rcases boxProd_adj.mp hadj with ⟨hpath, _⟩ | ⟨_, hfst⟩
      · have := pathGraph_adj.mp hpath; omega
      · exact (hab hfst).elim

private lemma snd_eq_of_vertEdgeList_eq_nil {m n : ℕ} {u v : Fin n × Fin m}
    (w : (pathGraph n □ completeGraph (Fin m)).Walk u v) (hnil : vertEdgeList w = []) :
    u.2 = v.2 := by
  induction w with
  | nil => rfl
  | @cons a b c hadj q ih =>
    simp only [vertEdgeList] at hnil; split_ifs at hnil with hab
    rcases boxProd_adj.mp hadj with ⟨_, hsnd⟩ | ⟨_, hfst⟩
    · exact hsnd.trans (ih hnil)
    · exact (hab hfst).elim

private lemma sym2_snd_eq_of_vertEdgeList_singleton {m n : ℕ} {u v : Fin n × Fin m}
    (w : (pathGraph n □ completeGraph (Fin m)).Walk u v) {x : Fin n} {e : Sym2 (Fin m)}
    (hsing : vertEdgeList w = [(x, e)]) : s(u.2, v.2) = e := by
  induction w with
  | nil => simp [vertEdgeList] at hsing
  | @cons a b c hadj q ih =>
    simp only [vertEdgeList] at hsing; split_ifs at hsing with hab
    · simp only [List.cons.injEq, Prod.mk.injEq] at hsing
      rcases hsing with ⟨⟨_, rfl⟩, hnil⟩; rw [snd_eq_of_vertEdgeList_eq_nil q hnil]
    · rcases boxProd_adj.mp hadj with ⟨_, hsnd⟩ | ⟨_, hfst⟩
      · rw [hsnd]; exact ih hsing
      · exact (hab hfst).elim

/-- Every walk between `(x₁, y₁)` and `(x₂, y₂)` in `pathGraph n □ completeGraph (Fin m)` has
length at least `(max x₁.1 x₂.1 - min x₁.1 x₂.1) + if y₁ = y₂ then 0 else 1`. -/
theorem length_walk_pathGraph_boxProd_completeGraph_ge {m n : ℕ} {x₁ x₂ : Fin n} {y₁ y₂ : Fin m}
    (w : (pathGraph n □ completeGraph (Fin m)).Walk (x₁, y₁) (x₂, y₂)) :
    (max x₁.1 x₂.1 - min x₁.1 x₂.1) + (if y₁ = y₂ then 0 else 1) ≤ w.length := by
  have hle := sub_add_length_vertEdgeList_le w; dsimp at hle
  split_ifs with hy
  · omega
  · have hpos : 1 ≤ (vertEdgeList w).length :=
      List.length_pos_iff.mpr fun hnil ↦ hy (snd_eq_of_vertEdgeList_eq_nil w hnil)
    omega

/-- Exact extended distance in `pathGraph n □ completeGraph (Fin m)`. -/
theorem edist_pathGraph_boxProd_completeGraph {m n : ℕ} (x₁ x₂ : Fin n) (y₁ y₂ : Fin m) :
    (pathGraph n □ completeGraph (Fin m)).edist (x₁, y₁) (x₂, y₂) =
      ((max x₁.1 x₂.1 - min x₁.1 x₂.1 : ℕ) : ℕ∞) + if y₁ = y₂ then 0 else 1 := by
  rw [edist_boxProd, edist_pathGraph_eq_sub, completeGraph_eq_top, edist_top]

/-- Exact natural-number distance in `pathGraph n □ completeGraph (Fin m)`. -/
@[local simp]
theorem dist_pathGraph_boxProd_completeGraph {m n : ℕ} (x₁ x₂ : Fin n) (y₁ y₂ : Fin m) :
    (pathGraph n □ completeGraph (Fin m)).dist (x₁, y₁) (x₂, y₂) =
      (max x₁.1 x₂.1 - min x₁.1 x₂.1) + if y₁ = y₂ then 0 else 1 := by
  rw [SimpleGraph.dist, edist_pathGraph_boxProd_completeGraph]; split_ifs <;> norm_cast

/-- In `pathGraph n □ completeGraph (Fin m)`, if a geodesic walk `p` between `u` and `v` traverses
a vertical edge `s((x, y₁), (x, y₂))` (`y₁ ≠ y₂`), then the layer pair `{u.2, v.2}` equals
`{y₁, y₂}` and `p` traverses no other vertical edge. -/
theorem vertical_edge_unique_of_isGeodesic_pathGraph_boxProd_completeGraph {m n : ℕ}
    {u v : Fin n × Fin m} {p : (pathGraph n □ completeGraph (Fin m)).Walk u v}
    (hp : p.IsGeodesic) {x : Fin n} {y₁ y₂ : Fin m} (hy : y₁ ≠ y₂)
    (he : s((x, y₁), (x, y₂)) ∈ p.edges) :
    ({u.2, v.2} : Set (Fin m)) = {y₁, y₂} ∧
      ∀ (x' : Fin n) (y₁' y₂' : Fin m), y₁' ≠ y₂' →
        s((x', y₁'), (x', y₂')) ∈ p.edges → x' = x ∧ s(y₁', y₂') = s(y₁, y₂) := by
  have hmem : (x, s(y₁, y₂)) ∈ vertEdgeList p := (mem_vertEdgeList_iff p hy).mpr he
  have hpos : 1 ≤ (vertEdgeList p).length := List.length_pos_of_mem hmem
  have hplen : p.length = (max u.1.1 v.1.1 - min u.1.1 v.1.1) + if u.2 = v.2 then 0 else 1 := by
    rw [Walk.isGeodesic_iff.mp hp, dist_pathGraph_boxProd_completeGraph]
  have hle := sub_add_length_vertEdgeList_le p
  have huv_ne : u.2 ≠ v.2 := fun huv ↦ by simp [huv] at hplen; omega
  have hlen1 : (vertEdgeList p).length = 1 := by simp [huv_ne] at hplen; omega
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hlen1
  rw [hz, List.mem_singleton] at hmem; subst hmem
  have hsym : s(u.2, v.2) = s(y₁, y₂) := sym2_snd_eq_of_vertEdgeList_singleton p hz
  refine ⟨?_, fun x' y₁' y₂' hy' he' ↦ ?_⟩
  · rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Set.pair_comm]
  · have hmem' : (x', s(y₁', y₂')) ∈ vertEdgeList p := (mem_vertEdgeList_iff p hy').mpr he'
    rwa [hz, List.mem_singleton, Prod.mk.injEq] at hmem'

/-- Canonical horizontal geodesic walk between `(x₁, y)` and `(x₂, y)` inside the `y`-th
`pathGraph n`-layer of `pathGraph n □ completeGraph (Fin m)`. -/
def pathBoxHorizWalk {m n : ℕ} (x₁ x₂ : Fin n) (y : Fin m) :
    (pathGraph n □ completeGraph (Fin m)).Walk (x₁, y) (x₂, y) :=
  (pathGraphGeodesic x₁ x₂).boxProdLeft (completeGraph (Fin m)) y

/-- Definitional expansion of `Papers.arxiv_2312_11199.pathBoxHorizWalk`. -/
theorem pathBoxHorizWalk_def {m n : ℕ} (x₁ x₂ : Fin n) (y : Fin m) :
    pathBoxHorizWalk x₁ x₂ y =
      (pathGraphGeodesic x₁ x₂).boxProdLeft (completeGraph (Fin m)) y := by rfl

/-- Length of `Papers.arxiv_2312_11199.pathBoxHorizWalk`. -/
@[simp]
theorem length_pathBoxHorizWalk {m n : ℕ} (x₁ x₂ : Fin n) (y : Fin m) :
    (pathBoxHorizWalk x₁ x₂ y).length = max x₁.1 x₂.1 - min x₁.1 x₂.1 :=
  (Walk.length_map ((pathGraph n).boxProdLeft (completeGraph (Fin m)) y).toHom
    (pathGraphGeodesic x₁ x₂)).trans (length_pathGraphGeodesic x₁ x₂)

/-- `pathBoxHorizWalk x₁ x₂ y` is a geodesic in `pathGraph n □ completeGraph (Fin m)`. -/
theorem isGeodesic_pathBoxHorizWalk {m n : ℕ} (x₁ x₂ : Fin n) (y : Fin m) :
    (pathBoxHorizWalk x₁ x₂ y).IsGeodesic := by simp [Walk.isGeodesic_iff]

/-- `pathBoxHorizWalk x₁ x₂ y` traverses every horizontal edge `s((⟨t, _⟩, y), (⟨t + 1, _⟩, y))`
for `min x₁.1 x₂.1 ≤ t < max x₁.1 x₂.1`. -/
theorem mem_edges_pathBoxHorizWalk_of_le_of_lt {m n : ℕ} (x₁ x₂ : Fin n) (y : Fin m) {t : ℕ}
    (ht₁ : min x₁.1 x₂.1 ≤ t) (ht₂ : t < max x₁.1 x₂.1) :
    s(((⟨t, by have := x₁.isLt; have := x₂.isLt; omega⟩ : Fin n), y),
      ((⟨t + 1, by have := x₁.isLt; have := x₂.isLt; omega⟩ : Fin n), y)) ∈
      (pathBoxHorizWalk x₁ x₂ y).edges := by
  have hmem := List.mem_map_of_mem
    (f := Sym2.map ((pathGraph n).boxProdLeft (completeGraph (Fin m)) y).toHom)
    (mem_edges_pathGraphGeodesic_of_le_of_lt x₁ x₂ ht₁ ht₂)
  rwa [← Walk.edges_map] at hmem

/-- Canonical three-segment walk `(x₁, y₁) ⇝ (x, y₁) — (x, y₂) ⇝ (x₂, y₂)` in
`pathGraph n □ completeGraph (Fin m)` for `y₁ ≠ y₂`, crossing between layers `y₁` and `y₂` at
coordinate `x`. -/
def pathBoxCrossWalk {m n : ℕ} (x₁ x x₂ : Fin n) {y₁ y₂ : Fin m} (hy : y₁ ≠ y₂) :
    (pathGraph n □ completeGraph (Fin m)).Walk (x₁, y₁) (x₂, y₂) :=
  (pathBoxHorizWalk x₁ x y₁).append
    (Walk.cons (boxProd_adj_right.mpr hy) (pathBoxHorizWalk x x₂ y₂))

/-- Definitional expansion of `Papers.arxiv_2312_11199.pathBoxCrossWalk`. -/
theorem pathBoxCrossWalk_def {m n : ℕ} (x₁ x x₂ : Fin n) {y₁ y₂ : Fin m} (hy : y₁ ≠ y₂) :
    pathBoxCrossWalk x₁ x x₂ hy =
      (pathBoxHorizWalk x₁ x y₁).append
        (Walk.cons (boxProd_adj_right.mpr hy) (pathBoxHorizWalk x x₂ y₂)) := by rfl

/-- When `x` lies between `x₁` and `x₂` (`min x₁.1 x₂.1 ≤ x.1 ≤ max x₁.1 x₂.1`), the walk
`pathBoxCrossWalk x₁ x x₂ hy` has length `(max x₁.1 x₂.1 - min x₁.1 x₂.1) + 1`. -/
theorem length_pathBoxCrossWalk {m n : ℕ} {x₁ x x₂ : Fin n} {y₁ y₂ : Fin m} (hy : y₁ ≠ y₂)
    (hx₁ : min x₁.1 x₂.1 ≤ x.1) (hx₂ : x.1 ≤ max x₁.1 x₂.1) :
    (pathBoxCrossWalk x₁ x x₂ hy).length = (max x₁.1 x₂.1 - min x₁.1 x₂.1) + 1 := by
  rw [pathBoxCrossWalk_def, Walk.length_append, Walk.length_cons, length_pathBoxHorizWalk,
    length_pathBoxHorizWalk]; omega

/-- When `min x₁.1 x₂.1 ≤ x.1 ≤ max x₁.1 x₂.1` and `y₁ ≠ y₂`, `pathBoxCrossWalk x₁ x x₂ hy` is a
geodesic in `pathGraph n □ completeGraph (Fin m)`. -/
theorem isGeodesic_pathBoxCrossWalk {m n : ℕ} {x₁ x x₂ : Fin n} {y₁ y₂ : Fin m} (hy : y₁ ≠ y₂)
    (hx₁ : min x₁.1 x₂.1 ≤ x.1) (hx₂ : x.1 ≤ max x₁.1 x₂.1) :
    (pathBoxCrossWalk x₁ x x₂ hy).IsGeodesic := by
  rw [Walk.isGeodesic_iff, length_pathBoxCrossWalk hy hx₁ hx₂,
    dist_pathGraph_boxProd_completeGraph]; simp [hy]

/-- `pathBoxCrossWalk x₁ x x₂ hy` traverses the vertical edge `s((x, y₁), (x, y₂))`. -/
theorem vertical_mem_edges_pathBoxCrossWalk {m n : ℕ} (x₁ x x₂ : Fin n) {y₁ y₂ : Fin m}
    (hy : y₁ ≠ y₂) : s((x, y₁), (x, y₂)) ∈ (pathBoxCrossWalk x₁ x x₂ hy).edges := by
  rw [pathBoxCrossWalk_def, Walk.edges_append, Walk.edges_cons]; simp

/-- `pathBoxCrossWalk x₁ x x₂ hy` traverses every horizontal edge in layer `y₁` between `x₁` and
`x`. -/
theorem horiz_left_mem_edges_pathBoxCrossWalk {m n : ℕ} (x₁ x x₂ : Fin n) {y₁ y₂ : Fin m}
    (hy : y₁ ≠ y₂) {t : ℕ} (ht₁ : min x₁.1 x.1 ≤ t) (ht₂ : t < max x₁.1 x.1) :
    s(((⟨t, by have := x₁.isLt; have := x.isLt; omega⟩ : Fin n), y₁),
      ((⟨t + 1, by have := x₁.isLt; have := x.isLt; omega⟩ : Fin n), y₁)) ∈
      (pathBoxCrossWalk x₁ x x₂ hy).edges := by
  rw [pathBoxCrossWalk_def, Walk.edges_append, List.mem_append]
  exact Or.inl (mem_edges_pathBoxHorizWalk_of_le_of_lt x₁ x y₁ ht₁ ht₂)

end BoxProdMetricAndGeodesics

/-! ### 2. Upper-Bound Witness Sets $U_1, U_2, U_3$ and Geodesic Coverings -/

section UpperBounds

private lemma one_le_sq_of_one_le {i : ℕ} (hi : 1 ≤ i) : 1 ≤ i ^ 2 := by nlinarith

private lemma sq_sub_one_lt_sq {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) : i ^ 2 - 1 < k ^ 2 := by
  have := one_le_sq_of_one_le hi; have := Nat.pow_le_pow_left hik 2; omega

private lemma sqrt_sq_sub_one_add_one {i : ℕ} (hi : 1 ≤ i) : Nat.sqrt (i ^ 2 - 1 + 1) = i := by
  have := one_le_sq_of_one_le hi; rw [show i ^ 2 - 1 + 1 = i ^ 2 by omega, Nat.sqrt_eq']

private def layerLexRel {m n : ℕ} (u v : Fin n × Fin m) : Prop :=
  u.2 < v.2 ∨ u.2 = v.2 ∧ u.1 < v.1

private lemma layerLexRel_asymm {m n : ℕ} {u v : Fin n × Fin m} (h : layerLexRel u v) :
    ¬ layerLexRel v u := by
  rcases h with hlt | ⟨heq, hlt⟩
  · rintro (hgt | ⟨heq', _⟩)
    · exact lt_asymm hlt hgt
    · exact ne_of_lt hlt heq'.symm
  · rintro (hgt | ⟨_, hgt⟩)
    · exact ne_of_gt hgt heq
    · exact lt_asymm hlt hgt

private def isSqCoord (k x : ℕ) : Prop :=
  1 ≤ Nat.sqrt (x + 1) ∧ Nat.sqrt (x + 1) ≤ k ∧ x + 1 = Nat.sqrt (x + 1) ^ 2

private lemma isSqCoord_iff_exists {k x : ℕ} :
    isSqCoord k x ↔ ∃ i : Fin k, x = (i.1 + 1) ^ 2 - 1 := by
  refine ⟨fun ⟨h1, hk, heq⟩ ↦ ⟨⟨Nat.sqrt (x + 1) - 1, by omega⟩, ?_⟩, fun ⟨i, hx⟩ ↦ ?_⟩
  · dsimp; rw [show Nat.sqrt (x + 1) - 1 + 1 = Nat.sqrt (x + 1) by omega]; omega
  · have := one_le_sq_of_one_le (by omega : 1 ≤ i.1 + 1)
    have hx1 : x + 1 = (i.1 + 1) ^ 2 := by omega
    have hsq : Nat.sqrt (x + 1) = i.1 + 1 := by rw [hx1, Nat.sqrt_eq']
    exact ⟨by omega, by have := i.isLt; omega, by rw [hsq, hx1]⟩

private lemma isSqCoord_sq_sub_one {k i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ k) :
    isSqCoord k (i ^ 2 - 1) := by
  have := one_le_sq_of_one_le hi₁; have hsq := sqrt_sq_sub_one_add_one hi₁
  exact ⟨by omega, by omega, by rw [hsq]; omega⟩

private lemma le_sq_sub_one_of_isSqCoord {k x : ℕ} (hx : isSqCoord k x) : x ≤ k ^ 2 - 1 := by
  rcases hx with ⟨_, hk, heq⟩; have := Nat.pow_le_pow_left hk 2; omega

private def u1VertIdx (a b : ℕ) : ℕ :=
  let i₁ := Nat.sqrt (a + 1)
  let i₂ := Nat.sqrt (b + 1)
  if i₁ = i₂ then i₁ ^ 2 - 1
  else if i₁ < i₂ then (i₂ - 1) ^ 2 + i₁ - 1
  else i₁ * (i₁ - 1) + i₂ - 1

private lemma u1VertIdx_bounds {k a b : ℕ} (ha : isSqCoord k a) (hb : isSqCoord k b) :
    min a b ≤ u1VertIdx a b ∧ u1VertIdx a b ≤ max a b ∧ u1VertIdx a b < k ^ 2 := by
  rcases ha with ⟨ha1, hak, haeq⟩; rcases hb with ⟨hb1, hbk, hbeq⟩
  dsimp only [u1VertIdx]; split_ifs with heq hlt
  · rw [← heq] at hbeq; have := Nat.pow_le_pow_left hak 2; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨j, hj⟩ : ∃ j, Nat.sqrt (b + 1) = j + 1 := ⟨Nat.sqrt (b + 1) - 1, by omega⟩
    have hle1 : Nat.sqrt (a + 1) ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hle2 : j ^ 2 + Nat.sqrt (a + 1) + 1 ≤ (j + 1) ^ 2 := by nlinarith
    have hlt_k : (j + 1) ^ 2 ≤ k ^ 2 := hj ▸ Nat.pow_le_pow_left hbk 2
    rw [hj] at hbeq ⊢; simp only [Nat.add_sub_cancel]; exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨j, hj⟩ : ∃ j, Nat.sqrt (a + 1) = j + 1 := ⟨Nat.sqrt (a + 1) - 1, by omega⟩
    have hle1 : Nat.sqrt (b + 1) ^ 2 ≤ (j + 1) * j := by
      nlinarith [Nat.pow_le_pow_left (by omega : Nat.sqrt (b + 1) ≤ j) 2]
    have hle2 : (j + 1) * j + Nat.sqrt (b + 1) + 1 ≤ (j + 1) ^ 2 := by nlinarith
    have hlt_k : (j + 1) ^ 2 ≤ k ^ 2 := hj ▸ Nat.pow_le_pow_left hak 2
    rw [hj] at haeq ⊢; simp only [Nat.add_sub_cancel]; exact ⟨by omega, by omega, by omega⟩

private lemma exists_u1VertIdx_eq {k x : ℕ} (hx : x < k ^ 2) :
    ∃ a b : ℕ, isSqCoord k a ∧ isSqCoord k b ∧ a < k ^ 2 ∧ b < k ^ 2 ∧ u1VertIdx a b = x := by
  let q := Nat.sqrt x
  have hq_le : q ^ 2 ≤ x := Nat.sqrt_le' x
  have hx_lt : x < (q + 1) ^ 2 := Nat.lt_succ_sqrt' x
  have hq_lt_k : q < k := (Nat.sqrt_lt').mpr hx
  let i := q + 1
  have hi1 : 1 ≤ i := by omega
  have hik : i ≤ k := by omega
  by_cases htop : x = i ^ 2 - 1
  · refine ⟨i ^ 2 - 1, i ^ 2 - 1, isSqCoord_sq_sub_one hi1 hik, isSqCoord_sq_sub_one hi1 hik,
      sq_sub_one_lt_sq hi1 hik, sq_sub_one_lt_sq hi1 hik, ?_⟩
    simp [u1VertIdx, sqrt_sq_sub_one_add_one hi1, htop]
  · by_cases hmid : x < i * (i - 1)
    · let l := x - q ^ 2 + 1
      have hl1 : 1 ≤ l := by omega
      have hli : l < i := by
        have : q ^ 2 + q = (q + 1) * q := by ring
        have : x < (q + 1) * q := by simpa [i] using hmid
        change l < q + 1; omega
      refine ⟨l ^ 2 - 1, i ^ 2 - 1, isSqCoord_sq_sub_one hl1 (by omega),
        isSqCoord_sq_sub_one hi1 hik, sq_sub_one_lt_sq hl1 (by omega),
        sq_sub_one_lt_sq hi1 hik, ?_⟩
      simp only [u1VertIdx, sqrt_sq_sub_one_add_one hl1, sqrt_sq_sub_one_add_one hi1,
        ne_of_lt hli, ↓reduceIte, hli]; change q ^ 2 + l - 1 = x; omega
    · let l := x - (q + 1) * q + 1
      have hmid' : (q + 1) * q ≤ x := by simpa [i] using hmid
      have hl1 : 1 ≤ l := by omega
      have hli : l < i := by
        have : (q + 1) * q + q + 1 = (q + 1) ^ 2 := by ring
        have : x ≠ (q + 1) ^ 2 - 1 := htop
        change l < q + 1; omega
      refine ⟨i ^ 2 - 1, l ^ 2 - 1, isSqCoord_sq_sub_one hi1 hik,
        isSqCoord_sq_sub_one hl1 (by omega), sq_sub_one_lt_sq hi1 hik,
        sq_sub_one_lt_sq hl1 (by omega), ?_⟩
      simp only [u1VertIdx, sqrt_sq_sub_one_add_one hi1, sqrt_sq_sub_one_add_one hl1,
        ne_of_gt hli, not_lt_of_gt hli, ↓reduceIte]; change (q + 1) * q + l - 1 = x; omega

private def horizCopyWalk {m n : ℕ} (u v : Fin n × Fin m) (hy : u.2 = v.2) :
    (pathGraph n □ completeGraph (Fin m)).Walk u v :=
  (pathBoxHorizWalk u.1 v.1 u.2).copy rfl (Prod.ext rfl hy)

private lemma isGeodesic_horizCopyWalk {m n : ℕ} (u v : Fin n × Fin m) (hy : u.2 = v.2) :
    (horizCopyWalk u v hy).IsGeodesic := by
  rcases u with ⟨x₁, y₁⟩; rcases v with ⟨x₂, y₂⟩; dsimp at hy; subst hy
  exact isGeodesic_pathBoxHorizWalk x₁ x₂ y₁

private def u1CrossWalk {m n : ℕ} (k : ℕ) (hkn : k ^ 2 ≤ n) (u v : Fin n × Fin m)
    (hy : u.2 < v.2) (hsq_uv : isSqCoord k u.1.1 ∧ isSqCoord k v.1.1) :
    (pathGraph n □ completeGraph (Fin m)).Walk u v :=
  have hbds := u1VertIdx_bounds hsq_uv.1 hsq_uv.2
  pathBoxCrossWalk u.1 ⟨u1VertIdx u.1.1 v.1.1, by omega⟩ v.1 (ne_of_lt hy)

private lemma isGeodesic_u1CrossWalk {m n : ℕ} (k : ℕ) (hkn : k ^ 2 ≤ n) (u v : Fin n × Fin m)
    (hy : u.2 < v.2) (hsq_uv : isSqCoord k u.1.1 ∧ isSqCoord k v.1.1) :
    (u1CrossWalk k hkn u v hy hsq_uv).IsGeodesic := by
  have hbds := u1VertIdx_bounds hsq_uv.1 hsq_uv.2
  exact isGeodesic_pathBoxCrossWalk (ne_of_lt hy) hbds.1 hbds.2.1

private lemma exists_u1CrossWalk_mem_edges {m n k : ℕ} (hkn : k ^ 2 ≤ n) {x : Fin n}
    (hxk : x.1 < k ^ 2) {y₁ y₂ : Fin m} (hy : y₁ < y₂) :
    ∃ (a b : Fin n) (hsq_uv : isSqCoord k a.1 ∧ isSqCoord k b.1),
      s((x, y₁), (x, y₂)) ∈ (u1CrossWalk k hkn (a, y₁) (b, y₂) hy hsq_uv).edges := by
  obtain ⟨a, b, ha, hb, ha_lt, hb_lt, hmid⟩ := exists_u1VertIdx_eq hxk
  let a' : Fin n := ⟨a, by omega⟩
  let b' : Fin n := ⟨b, by omega⟩
  refine ⟨a', b', ⟨ha, hb⟩, ?_⟩
  unfold u1CrossWalk; dsimp only
  have hxmid : (⟨u1VertIdx a'.1 b'.1, by
      have := u1VertIdx_bounds ha hb; dsimp [a', b']; omega⟩ : Fin n) = x := Fin.ext hmid
  rw [hxmid]; exact vertical_mem_edges_pathBoxCrossWalk a' x b' (ne_of_lt hy)

private def tailCrossWalk {m n : ℕ} (base r : ℕ) (hbr : base + r ≤ n) (u v : Fin n × Fin m)
    (hy : u.2 < v.2) (htail : isSqCoord r u.1.1 ∧ v.1.1 = n - 1) :
    (pathGraph n □ completeGraph (Fin m)).Walk u v :=
  have hi_le : Nat.sqrt (u.1.1 + 1) ≤ r := htail.1.2.1
  have hi_pos : 1 ≤ Nat.sqrt (u.1.1 + 1) := htail.1.1
  pathBoxCrossWalk u.1 ⟨base + Nat.sqrt (u.1.1 + 1) - 1, by omega⟩ v.1 (ne_of_lt hy)

private lemma isGeodesic_tailCrossWalk {m n base r k : ℕ} (hrk : r ≤ k) (hkbase : k ^ 2 ≤ base)
    (hbr : base + r ≤ n) {u v : Fin n × Fin m} (hy : u.2 < v.2)
    (htail : isSqCoord r u.1.1 ∧ v.1.1 = n - 1) :
    (tailCrossWalk base r hbr u v hy htail).IsGeodesic := by
  have huk : isSqCoord k u.1.1 := ⟨htail.1.1, le_trans htail.1.2.1 hrk, htail.1.2.2⟩
  have hu_le : u.1.1 ≤ k ^ 2 - 1 := le_sq_sub_one_of_isSqCoord huk
  have hi1 : 1 ≤ Nat.sqrt (u.1.1 + 1) := htail.1.1
  have hir : Nat.sqrt (u.1.1 + 1) ≤ r := htail.1.2.1
  exact isGeodesic_pathBoxCrossWalk (ne_of_lt hy) (by dsimp; omega) (by dsimp; omega)

private lemma mem_edgeSet_horiz_or_vert {m n : ℕ} {e : Sym2 (Fin n × Fin m)}
    (he : e ∈ (pathGraph n □ completeGraph (Fin m)).edgeSet) :
    (∃ (t : ℕ) (ht : t + 1 < n) (y : Fin m),
      e = s((⟨t, Nat.lt_of_succ_lt ht⟩, y), (⟨t + 1, ht⟩, y))) ∨
      ∃ (x : Fin n) (y₁ y₂ : Fin m), y₁ < y₂ ∧ e = s((x, y₁), (x, y₂)) := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases boxProd_adj.mp ((pathGraph n □ completeGraph (Fin m)).mem_edgeSet.mp he) with
      ⟨hpath, hy⟩ | ⟨hy_adj, hx⟩
    · refine Or.inl ?_
      rcases pathGraph_adj.mp hpath with huv | hvu
      · exact ⟨u.1.1, huv ▸ v.1.isLt, u.2,
          congrArg (s(u, ·)) (Prod.ext (Fin.ext huv.symm) hy.symm)⟩
      · refine ⟨v.1.1, hvu ▸ u.1.isLt, u.2, ?_⟩
        rw [Sym2.eq_swap]; congr 1
        · exact Prod.ext rfl hy.symm
        · exact Prod.ext (Fin.ext hvu.symm) rfl
    · refine Or.inr ?_
      rcases lt_or_gt_of_ne (hy_adj : u.2 ≠ v.2) with hlt | hgt
      · exact ⟨u.1, u.2, v.2, hlt, congrArg (s(u, ·)) (Prod.ext hx.symm rfl)⟩
      · refine ⟨u.1, v.2, u.2, hgt, ?_⟩
        rw [Sym2.eq_swap]; exact congrArg (s(·, u)) (Prod.ext hx.symm rfl)

private lemma isStrongEdgeGeodeticSet_of_layerLex {m n : ℕ} {X : Set (Fin n × Fin m)}
    (F : ∀ u v : Fin n × Fin m, layerLexRel u v →
      Option ((pathGraph n □ completeGraph (Fin m)).Walk u v))
    (hgeo : ∀ u v hrel p, F u v hrel = some p → u ∈ X ∧ v ∈ X ∧ p.IsGeodesic)
    (hhoriz : ∀ (t : ℕ) (ht : t + 1 < n) (y : Fin m),
      ∃ u v hrel p, F u v hrel = some p ∧
        s((⟨t, Nat.lt_of_succ_lt ht⟩, y), (⟨t + 1, ht⟩, y)) ∈ p.edges)
    (hvert : ∀ (x : Fin n) (y₁ y₂ : Fin m), y₁ < y₂ →
      ∃ u v hrel p, F u v hrel = some p ∧ s((x, y₁), (x, y₂)) ∈ p.edges) :
    (pathGraph n □ completeGraph (Fin m)).IsStrongEdgeGeodeticSet X := by
  refine isStrongEdgeGeodeticSet_iff.mpr
    ⟨asymmWalkAssign layerLexRel (fun _ _ ↦ layerLexRel_asymm) F, ?_⟩
  rw [isStrongEdgeGeodeticAssign_asymmWalkAssign]
  exact ⟨hgeo, fun _ he ↦ (mem_edgeSet_horiz_or_vert he).elim
    (fun ⟨t, ht, y, heq⟩ ↦ heq ▸ hhoriz t ht y)
    (fun ⟨x, y₁, y₂, hy, heq⟩ ↦ heq ▸ hvert x y₁ y₂ hy)⟩

private noncomputable def sqAssignF {m n k : ℕ} (hkn : k ^ 2 ≤ n) (u v : Fin n × Fin m)
    (hrel : layerLexRel u v) : Option ((pathGraph n □ completeGraph (Fin m)).Walk u v) := by
  classical
  exact if hy : u.2 < v.2 then
    if hsq_uv : isSqCoord k u.1.1 ∧ isSqCoord k v.1.1 then
      some (u1CrossWalk k hkn u v hy hsq_uv)
    else none
  else if u.1.1 = 0 ∧ v.1.1 = k ^ 2 - 1 then
    some (horizCopyWalk u v (hrel.resolve_left hy).1)
  else none

private noncomputable def addLeAssignF {m n k h : ℕ} (heq : n = k ^ 2 + h)
    (u v : Fin n × Fin m) (hrel : layerLexRel u v) :
    Option ((pathGraph n □ completeGraph (Fin m)).Walk u v) := by
  classical
  have hkn : k ^ 2 ≤ n := by omega
  exact if hy : u.2 < v.2 then
    if hsq_uv : isSqCoord k u.1.1 ∧ isSqCoord k v.1.1 then
      some (u1CrossWalk k hkn u v hy hsq_uv)
    else if htail : isSqCoord h u.1.1 ∧ v.1.1 = n - 1 then
      some (tailCrossWalk (k ^ 2) h (by omega) u v hy htail)
    else none
  else if u.2.1 = 0 then
    if 2 ≤ k ∧ u.1.1 = 0 ∧ v.1.1 = k ^ 2 - 1 then
      some (horizCopyWalk u v (hrel.resolve_left hy).1)
    else none
  else if u.1.1 = 0 ∧ v.1.1 = n - 1 then
    some (horizCopyWalk u v (hrel.resolve_left hy).1)
  else none

private noncomputable def addGtAssignF {m n k h : ℕ} (hh₁ : k + 1 ≤ h) (heq : n = k ^ 2 + h)
    (u v : Fin n × Fin m) (hrel : layerLexRel u v) :
    Option ((pathGraph n □ completeGraph (Fin m)).Walk u v) := by
  classical
  have hkn : k ^ 2 ≤ n := by omega
  have hkk : k * (k + 1) = k ^ 2 + k := by ring
  exact if hy : u.2 < v.2 then
    if hsq_uv : isSqCoord k u.1.1 ∧ isSqCoord k v.1.1 then
      some (u1CrossWalk k hkn u v hy hsq_uv)
    else if hmid_uv : isSqCoord k u.1.1 ∧ v.1.1 = n - 1 then
      some (tailCrossWalk (k ^ 2) k (by omega) u v hy hmid_uv)
    else if hhi_uv : u.1.1 = n - 1 ∧ isSqCoord (h - k) v.1.1 then
      have hi_le : Nat.sqrt (v.1.1 + 1) ≤ h - k := hhi_uv.2.2.1
      have hi_pos : 1 ≤ Nat.sqrt (v.1.1 + 1) := hhi_uv.2.1
      some (pathBoxCrossWalk u.1 ⟨k * (k + 1) + Nat.sqrt (v.1.1 + 1) - 1, by omega⟩ v.1
        (ne_of_lt hy))
    else none
  else if u.1.1 = 0 ∧ v.1.1 = n - 1 then
    some (horizCopyWalk u v (hrel.resolve_left hy).1)
  else none

/-- **Case 1 ($n = k^2$, $2 \le n$)**: the square-grid vertex set
$U_1 = \{(i^2 - 1, y) \mid 1 \le i \le k,\, y \in \mathrm{Fin}\, m\}$ is a strong edge geodetic
set of `pathGraph n □ completeGraph (Fin m)`. -/
theorem isStrongEdgeGeodeticSet_pathGraph_boxProd_completeGraph_sq {m n k : ℕ}
    (hn : 2 ≤ n) (hsq : n = k ^ 2) :
    (pathGraph n □ completeGraph (Fin m)).IsStrongEdgeGeodeticSet
      {p : Fin n × Fin m | ∃ i : Fin k, p.1.1 = (i.1 + 1) ^ 2 - 1} := by
  have hk2 : 2 ≤ k := by nlinarith
  have hkn : k ^ 2 ≤ n := by omega
  refine isStrongEdgeGeodeticSet_of_layerLex (sqAssignF hkn)
    (fun u v hrel p hp ↦ ?_) (fun t ht y ↦ ?_) (fun x y₁ y₂ hy ↦ ?_)
  · unfold sqAssignF at hp; split_ifs at hp with hy hsq_uv hu0
    · cases Option.some.inj hp
      exact ⟨isSqCoord_iff_exists.mp hsq_uv.1, isSqCoord_iff_exists.mp hsq_uv.2,
        isGeodesic_u1CrossWalk k hkn u v hy hsq_uv⟩
    · cases Option.some.inj hp
      exact ⟨isSqCoord_iff_exists.mp (hu0.1 ▸ isSqCoord_sq_sub_one (i := 1) le_rfl (by omega)),
        isSqCoord_iff_exists.mp (hu0.2 ▸ isSqCoord_sq_sub_one (by omega) le_rfl),
        isGeodesic_horizCopyWalk u v (hrel.resolve_left hy).1⟩
  · let u : Fin n × Fin m := (⟨0, by omega⟩, y)
    let v : Fin n × Fin m := (⟨k ^ 2 - 1, by omega⟩, y)
    refine ⟨u, v, Or.inr ⟨rfl, by change 0 < k ^ 2 - 1; omega⟩, horizCopyWalk u v rfl,
      by simp [sqAssignF, u, v], ?_⟩
    simpa [horizCopyWalk, u, v] using mem_edges_pathBoxHorizWalk_of_le_of_lt u.1 v.1 y
      (t := t) (by dsimp [u, v]; omega) (by dsimp [u, v]; omega)
  · obtain ⟨a, b, hsq_uv, hmem⟩ := exists_u1CrossWalk_mem_edges hkn (x := x) (by omega) hy
    exact ⟨(a, y₁), (b, y₂), Or.inl hy, u1CrossWalk k hkn (a, y₁) (b, y₂) hy hsq_uv,
      by simp [sqAssignF, hy, hsq_uv], hmem⟩

/-- **Case 2 ($n = k^2 + h$, $1 \le h \le k$, $3 \le m$)**: the vertex set
$U_2 = U_1 \cup \{(n - 1, y) \mid 0 < y\}$ is a strong edge geodetic set of
`pathGraph n □ completeGraph (Fin m)`. -/
theorem isStrongEdgeGeodeticSet_pathGraph_boxProd_completeGraph_add_le {m n k h : ℕ}
    (hm : 3 ≤ m) (hh₁ : 1 ≤ h) (hh₂ : h ≤ k) (heq : n = k ^ 2 + h) :
    (pathGraph n □ completeGraph (Fin m)).IsStrongEdgeGeodeticSet
      ({p : Fin n × Fin m | ∃ i : Fin k, p.1.1 = (i.1 + 1) ^ 2 - 1} ∪
        {p : Fin n × Fin m | p.1.1 = n - 1 ∧ 0 < p.2.1}) := by
  have hk1 : 1 ≤ k := le_trans hh₁ hh₂
  have hk_pos : 1 ≤ k ^ 2 := one_le_sq_of_one_le hk1
  have hkn : k ^ 2 ≤ n := by omega
  refine isStrongEdgeGeodeticSet_of_layerLex (addLeAssignF (k := k) (h := h) heq)
    (fun u v hrel p hp ↦ ?_) (fun t ht y ↦ ?_) (fun x y₁ y₂ hy ↦ ?_)
  · unfold addLeAssignF at hp; split_ifs at hp with hy hsq_uv htail hy0 hk2 hend
    · cases Option.some.inj hp
      exact ⟨Or.inl (isSqCoord_iff_exists.mp hsq_uv.1),
        Or.inl (isSqCoord_iff_exists.mp hsq_uv.2), isGeodesic_u1CrossWalk k hkn u v hy hsq_uv⟩
    · cases Option.some.inj hp
      have huk : isSqCoord k u.1.1 := ⟨htail.1.1, le_trans htail.1.2.1 hh₂, htail.1.2.2⟩
      exact ⟨Or.inl (isSqCoord_iff_exists.mp huk),
        Or.inr ⟨htail.2, Nat.lt_of_le_of_lt (Nat.zero_le _) hy⟩,
        isGeodesic_tailCrossWalk hh₂ le_rfl (by omega) hy htail⟩
    · cases Option.some.inj hp
      exact ⟨Or.inl (isSqCoord_iff_exists.mp (hk2.2.1 ▸ isSqCoord_sq_sub_one (i := 1) le_rfl hk1)),
        Or.inl (isSqCoord_iff_exists.mp (hk2.2.2 ▸ isSqCoord_sq_sub_one (by omega) le_rfl)),
        isGeodesic_horizCopyWalk u v (hrel.resolve_left hy).1⟩
    · cases Option.some.inj hp
      have hy_eq : u.2 = v.2 := (hrel.resolve_left hy).1
      exact ⟨Or.inl (isSqCoord_iff_exists.mp (hend.1 ▸ isSqCoord_sq_sub_one (i := 1) le_rfl hk1)),
        Or.inr ⟨hend.2, by rw [← hy_eq]; omega⟩, isGeodesic_horizCopyWalk u v hy_eq⟩
  · by_cases hy0 : y.1 = 0
    · by_cases htk : t < k ^ 2 - 1
      · have hk2 : 2 ≤ k := by
          by_contra! hk_lt
          have hk_eq : k = 1 := by omega
          simp [hk_eq] at htk
        let u : Fin n × Fin m := (⟨0, by omega⟩, y)
        let v : Fin n × Fin m := (⟨k ^ 2 - 1, by omega⟩, y)
        refine ⟨u, v, Or.inr ⟨rfl, by change 0 < k ^ 2 - 1; nlinarith⟩, horizCopyWalk u v rfl,
          by simp [addLeAssignF, u, v, hy0, hk2], ?_⟩
        simpa [horizCopyWalk, u, v] using mem_edges_pathBoxHorizWalk_of_le_of_lt u.1 v.1 y
          (t := t) (by dsimp [u, v]; omega) (by dsimp [u, v]; omega)
      · have hle_hk : h ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hh₂ 2
        let y₂ : Fin m := ⟨1, by omega⟩
        have hy_lt : y < y₂ := by change y.1 < 1; omega
        let u : Fin n × Fin m := (⟨h ^ 2 - 1, by omega⟩, y)
        let v : Fin n × Fin m := (⟨n - 1, by omega⟩, y₂)
        have htail : isSqCoord h u.1.1 ∧ v.1.1 = n - 1 := ⟨isSqCoord_sq_sub_one hh₁ le_rfl, rfl⟩
        have hvn_not_sq : ¬ isSqCoord k (n - 1) := fun hc ↦ by
          have := le_sq_sub_one_of_isSqCoord hc; omega
        have hsq_h := sqrt_sq_sub_one_add_one hh₁
        refine ⟨u, v, Or.inl hy_lt, tailCrossWalk (k ^ 2) h (by omega) u v hy_lt htail,
          by simp [addLeAssignF, u, v, hy_lt, hvn_not_sq, htail.1], ?_⟩
        unfold tailCrossWalk
        exact horiz_left_mem_edges_pathBoxCrossWalk u.1 _ v.1 (ne_of_lt hy_lt) (t := t)
          (by dsimp [u]; rw [hsq_h]; omega) (by dsimp [u]; rw [hsq_h]; omega)
    · let u : Fin n × Fin m := (⟨0, by omega⟩, y)
      let v : Fin n × Fin m := (⟨n - 1, by omega⟩, y)
      refine ⟨u, v, Or.inr ⟨rfl, by change 0 < n - 1; omega⟩, horizCopyWalk u v rfl,
        by simp [addLeAssignF, u, v, hy0], ?_⟩
      simpa [horizCopyWalk, u, v] using mem_edges_pathBoxHorizWalk_of_le_of_lt u.1 v.1 y
        (t := t) (by dsimp [u, v]; omega) (by dsimp [u, v]; omega)
  · by_cases hxk : x.1 < k ^ 2
    · obtain ⟨a, b, hsq_uv, hmem⟩ := exists_u1CrossWalk_mem_edges hkn hxk hy
      exact ⟨(a, y₁), (b, y₂), Or.inl hy, u1CrossWalk k hkn (a, y₁) (b, y₂) hy hsq_uv,
        by simp [addLeAssignF, hy, hsq_uv], hmem⟩
    · have hx_lt_n : x.1 < n := x.isLt
      let i := x.1 - k ^ 2 + 1
      have hi1 : 1 ≤ i := by omega
      have hih : i ≤ h := by omega
      let u : Fin n × Fin m := (⟨i ^ 2 - 1, by
        have := sq_sub_one_lt_sq hi1 (le_trans hih hh₂); omega⟩, y₁)
      let v : Fin n × Fin m := (⟨n - 1, by omega⟩, y₂)
      have htail : isSqCoord h u.1.1 ∧ v.1.1 = n - 1 := ⟨isSqCoord_sq_sub_one hi1 hih, rfl⟩
      have hvn_not_sq : ¬ isSqCoord k (n - 1) := fun hc ↦ by
        have := le_sq_sub_one_of_isSqCoord hc; omega
      have hsq_i := sqrt_sq_sub_one_add_one hi1
      refine ⟨u, v, Or.inl hy, tailCrossWalk (k ^ 2) h (by omega) u v hy htail,
        by simp [addLeAssignF, u, v, hy, hvn_not_sq, htail.1], ?_⟩
      unfold tailCrossWalk; dsimp only
      have hxmid : (⟨k ^ 2 + Nat.sqrt (u.1.1 + 1) - 1, by
          dsimp [u]; rw [hsq_i]; omega⟩ : Fin n) = x := by
        ext; dsimp [u]; rw [hsq_i]; omega
      rw [hxmid]; exact vertical_mem_edges_pathBoxCrossWalk u.1 x v.1 (ne_of_lt hy)

/-- **Case 3 ($n = k^2 + h$, $k + 1 \le h \le 2k$)**: the vertex set
$U_3 = U_1 \cup \{(n - 1, y) \mid y \in \mathrm{Fin}\, m\}$ is a strong edge geodetic set of
`pathGraph n □ completeGraph (Fin m)`. -/
theorem isStrongEdgeGeodeticSet_pathGraph_boxProd_completeGraph_add_gt {m n k h : ℕ}
    (hh₁ : k + 1 ≤ h) (hh₂ : h ≤ 2 * k) (heq : n = k ^ 2 + h) :
    (pathGraph n □ completeGraph (Fin m)).IsStrongEdgeGeodeticSet
      ({p : Fin n × Fin m | ∃ i : Fin k, p.1.1 = (i.1 + 1) ^ 2 - 1} ∪
        {p : Fin n × Fin m | p.1.1 = n - 1}) := by
  have hk1 : 1 ≤ k := by omega
  have hkn : k ^ 2 ≤ n := by omega
  have hkk : k * (k + 1) = k ^ 2 + k := by ring
  refine isStrongEdgeGeodeticSet_of_layerLex (addGtAssignF hh₁ heq)
    (fun u v hrel p hp ↦ ?_) (fun t ht y ↦ ?_) (fun x y₁ y₂ hy ↦ ?_)
  · unfold addGtAssignF at hp; split_ifs at hp with hy hsq_uv hmid_uv hhi_uv hend
    · cases Option.some.inj hp
      exact ⟨Or.inl (isSqCoord_iff_exists.mp hsq_uv.1),
        Or.inl (isSqCoord_iff_exists.mp hsq_uv.2), isGeodesic_u1CrossWalk k hkn u v hy hsq_uv⟩
    · cases Option.some.inj hp
      exact ⟨Or.inl (isSqCoord_iff_exists.mp hmid_uv.1), Or.inr hmid_uv.2,
        isGeodesic_tailCrossWalk le_rfl le_rfl (by omega) hy hmid_uv⟩
    · cases Option.some.inj hp
      rcases hhi_uv with ⟨hun, ⟨hi1, hihk, hveq⟩⟩
      have hvk : isSqCoord k v.1.1 := ⟨hi1, by omega, hveq⟩
      have hv_le : v.1.1 ≤ k ^ 2 - 1 := le_sq_sub_one_of_isSqCoord hvk
      exact ⟨Or.inr hun, Or.inl (isSqCoord_iff_exists.mp hvk),
        isGeodesic_pathBoxCrossWalk (ne_of_lt hy) (by dsimp; omega) (by dsimp; omega)⟩
    · cases Option.some.inj hp
      exact ⟨Or.inl (isSqCoord_iff_exists.mp (hend.1 ▸ isSqCoord_sq_sub_one (i := 1) le_rfl hk1)),
        Or.inr hend.2, isGeodesic_horizCopyWalk u v (hrel.resolve_left hy).1⟩
  · let u : Fin n × Fin m := (⟨0, by omega⟩, y)
    let v : Fin n × Fin m := (⟨n - 1, by omega⟩, y)
    refine ⟨u, v, Or.inr ⟨rfl, by change 0 < n - 1; omega⟩, horizCopyWalk u v rfl,
      by simp [addGtAssignF, u, v], ?_⟩
    simpa [horizCopyWalk, u, v] using mem_edges_pathBoxHorizWalk_of_le_of_lt u.1 v.1 y
      (t := t) (by dsimp [u, v]; omega) (by dsimp [u, v]; omega)
  · have hn_not_sq : ¬ isSqCoord k (n - 1) := fun hc ↦ by
      have := le_sq_sub_one_of_isSqCoord hc; omega
    have hx_lt_n : x.1 < n := x.isLt
    by_cases hxk : x.1 < k ^ 2
    · obtain ⟨a, b, hsq_uv, hmem⟩ := exists_u1CrossWalk_mem_edges hkn hxk hy
      exact ⟨(a, y₁), (b, y₂), Or.inl hy, u1CrossWalk k hkn (a, y₁) (b, y₂) hy hsq_uv,
        by simp [addGtAssignF, hy, hsq_uv], hmem⟩
    · by_cases hxmid_k : x.1 < k ^ 2 + k
      · let i := x.1 - k ^ 2 + 1
        have hi1 : 1 ≤ i := by omega
        have hik : i ≤ k := by omega
        let u : Fin n × Fin m := (⟨i ^ 2 - 1, by have := sq_sub_one_lt_sq hi1 hik; omega⟩, y₁)
        let v : Fin n × Fin m := (⟨n - 1, by omega⟩, y₂)
        have hmid_uv : isSqCoord k u.1.1 ∧ v.1.1 = n - 1 := ⟨isSqCoord_sq_sub_one hi1 hik, rfl⟩
        have hsq_i := sqrt_sq_sub_one_add_one hi1
        refine ⟨u, v, Or.inl hy, tailCrossWalk (k ^ 2) k (by omega) u v hy hmid_uv,
          by simp [addGtAssignF, u, v, hy, hn_not_sq, hmid_uv.1], ?_⟩
        unfold tailCrossWalk; dsimp only
        have hxmid : (⟨k ^ 2 + Nat.sqrt (u.1.1 + 1) - 1, by
            dsimp [u]; rw [hsq_i]; omega⟩ : Fin n) = x := by
          ext; dsimp [u]; rw [hsq_i]; omega
        rw [hxmid]; exact vertical_mem_edges_pathBoxCrossWalk u.1 x v.1 (ne_of_lt hy)
      · let i := x.1 - (k ^ 2 + k) + 1
        have hi1 : 1 ≤ i := by omega
        have hihk : i ≤ h - k := by omega
        have hik : i ≤ k := by omega
        let u : Fin n × Fin m := (⟨n - 1, by omega⟩, y₁)
        let v : Fin n × Fin m := (⟨i ^ 2 - 1, by have := sq_sub_one_lt_sq hi1 hik; omega⟩, y₂)
        have hvi : isSqCoord (h - k) (i ^ 2 - 1) := isSqCoord_sq_sub_one hi1 hihk
        have hvi_ne : i ^ 2 - 1 ≠ n - 1 := by have := sq_sub_one_lt_sq hi1 hik; omega
        have hsq_i := sqrt_sq_sub_one_add_one hi1
        let xmid : Fin n := ⟨k * (k + 1) + Nat.sqrt (v.1.1 + 1) - 1, by
          dsimp [v]; rw [hsq_i]; omega⟩
        have hxmid : xmid = x := by ext; dsimp [xmid, v]; rw [hsq_i]; omega
        refine ⟨u, v, Or.inl hy, pathBoxCrossWalk u.1 xmid v.1 (ne_of_lt hy),
          by simp [addGtAssignF, u, v, hy, hn_not_sq, hvi_ne, hvi, xmid], ?_⟩
        rw [hxmid]; exact vertical_mem_edges_pathBoxCrossWalk u.1 x v.1 (ne_of_lt hy)

private def sqCoordFinset (n k : ℕ) (hk : k ^ 2 ≤ n) : Finset (Fin n) :=
  Finset.univ.map
    ⟨fun i : Fin k ↦ ⟨(i.1 + 1) ^ 2 - 1,
        lt_of_lt_of_le (sq_sub_one_lt_sq (by omega : 1 ≤ i.1 + 1) (by omega)) hk⟩,
      fun i₁ i₂ heq ↦ by
        have hv := congrArg Fin.val heq; dsimp at hv
        have := one_le_sq_of_one_le (by omega : 1 ≤ i₁.1 + 1)
        have := one_le_sq_of_one_le (by omega : 1 ≤ i₂.1 + 1)
        have hinj : i₁.1 + 1 = i₂.1 + 1 := by
          have := congrArg Nat.sqrt (show (i₁.1 + 1) ^ 2 = (i₂.1 + 1) ^ 2 by omega)
          rwa [Nat.sqrt_eq', Nat.sqrt_eq'] at this
        exact Fin.ext (by omega)⟩

private lemma card_sqCoordFinset {n k : ℕ} (hk : k ^ 2 ≤ n) :
    (sqCoordFinset n k hk).card = k := by simp [sqCoordFinset]

private lemma mem_sqCoordFinset_iff {n k : ℕ} (hk : k ^ 2 ≤ n) {x : Fin n} :
    x ∈ sqCoordFinset n k hk ↔ ∃ i : Fin k, x.1 = (i.1 + 1) ^ 2 - 1 := by
  simp only [sqCoordFinset, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

private lemma notMem_sqCoordFinset_pred {n k : ℕ} (hk : k ^ 2 ≤ n) (hlt : k ^ 2 < n) :
    (⟨n - 1, by omega⟩ : Fin n) ∉ sqCoordFinset n k hk := by
  rw [mem_sqCoordFinset_iff]; rintro ⟨i, hi⟩
  have := sq_sub_one_lt_sq (by omega : 1 ≤ i.1 + 1) (by omega : i.1 + 1 ≤ k)
  dsimp at hi; omega

end UpperBounds

/-! ### 3. Layer-Product Inequality and Sharp Lower Bounds -/

section LowerBounds

/-- **Layer-product inequality**: for any strong edge geodetic finset `U` of
`pathGraph n □ completeGraph (Fin m)` and any two distinct layers `y₁ ≠ y₂` in `Fin m`, the
product of the layer intersection sizes is at least `n`. -/
theorem layer_card_mul_ge {m n : ℕ} {U : Finset (Fin n × Fin m)}
    (hU : (pathGraph n □ completeGraph (Fin m)).IsStrongEdgeGeodeticSet (U : Set (Fin n × Fin m)))
    {y₁ y₂ : Fin m} (hy : y₁ ≠ y₂) :
    n ≤ #{x : Fin n | (x, y₁) ∈ U} * #{x : Fin n | (x, y₂) ∈ U} := by
  classical
  obtain ⟨P, hP⟩ := isStrongEdgeGeodeticSet_iff.mp hU
  let A₁ : Finset (Fin n) := {x : Fin n | (x, y₁) ∈ U}
  let A₂ : Finset (Fin n) := {x : Fin n | (x, y₂) ∈ U}
  have hex : ∀ x : Fin n, ∃ ab : Fin n × Fin n, ab ∈ A₁ ×ˢ A₂ ∧
      ∃ q : (pathGraph n □ completeGraph (Fin m)).Walk (ab.1, y₁) (ab.2, y₂),
        P (ab.1, y₁) (ab.2, y₂) = some q ∧ s((x, y₁), (x, y₂)) ∈ q.edges := by
    intro x
    obtain ⟨u, v, p, hp, hep⟩ := hP.exists_mem_edges
      ((pathGraph n □ completeGraph (Fin m)).mem_edgeSet.mpr (boxProd_adj_right (a := x).mpr hy))
    have huU : u ∈ U := Finset.mem_coe.mp (hP.mem_left hp)
    have hvU : v ∈ U := Finset.mem_coe.mp (hP.mem_right hp)
    have huniq := vertical_edge_unique_of_isGeodesic_pathGraph_boxProd_completeGraph
      (hP.isGeodesic hp) hy hep
    rcases u with ⟨u₁, u₂⟩; rcases v with ⟨v₁, v₂⟩
    have hy_mem : u₂ ∈ ({y₁, y₂} : Set (Fin m)) := huniq.1 ▸ Set.mem_insert u₂ _
    rcases hy_mem with hu_y1 | hu_y2
    · have hu2 : u₂ = y₁ := hu_y1; subst hu2
      have hv_mem : y₂ ∈ ({u₂, v₂} : Set (Fin m)) :=
        huniq.1.symm ▸ Set.mem_insert_of_mem u₂ (Set.mem_singleton y₂)
      rcases hv_mem with hy2_eq | hv2
      · exact (hy hy2_eq.symm).elim
      · have hv2' : v₂ = y₂ := hv2.symm; subst hv2'
        exact ⟨(u₁, v₁), Finset.mem_product.mpr ⟨by simpa [A₁] using huU, by simpa [A₂] using hvU⟩,
          p, hp, hep⟩
    · have hu2 : u₂ = y₂ := Set.mem_singleton_iff.mp hu_y2; subst hu2
      have hv_mem : y₁ ∈ ({u₂, v₂} : Set (Fin m)) := huniq.1.symm ▸ Set.mem_insert y₁ _
      rcases hv_mem with hy1_eq | hv2
      · exact (hy hy1_eq).elim
      · have hv2' : v₂ = y₁ := hv2.symm; subst hv2'
        have hp_rev : P (v₁, v₂) (u₁, u₂) = some p.reverse := by
          rw [hP.symm_map (u₁, u₂) (v₁, v₂), hp, Option.map_some]
        have hep_rev : s((x, v₂), (x, u₂)) ∈ p.reverse.edges := by
          rwa [Walk.edges_reverse, List.mem_reverse]
        exact ⟨(v₁, u₁), Finset.mem_product.mpr ⟨by simpa [A₁] using hvU, by simpa [A₂] using huU⟩,
          p.reverse, hp_rev, hep_rev⟩
  let f : Fin n → Fin n × Fin n := fun x ↦ Classical.choose (hex x)
  have hsame : ∀ {x₁ x₂ : Fin n} {ab₁ ab₂ : Fin n × Fin n}, ab₁ = ab₂ →
      ∀ (q₁ : (pathGraph n □ completeGraph (Fin m)).Walk (ab₁.1, y₁) (ab₁.2, y₂))
        (q₂ : (pathGraph n □ completeGraph (Fin m)).Walk (ab₂.1, y₁) (ab₂.2, y₂)),
        P (ab₁.1, y₁) (ab₁.2, y₂) = some q₁ → P (ab₂.1, y₁) (ab₂.2, y₂) = some q₂ →
        s((x₁, y₁), (x₁, y₂)) ∈ q₁.edges → s((x₂, y₁), (x₂, y₂)) ∈ q₂.edges → x₁ = x₂ := by
    rintro x₁ x₂ ab _ rfl q₁ q₂ hq₁ hq₂ he₁ he₂
    rw [hq₂] at hq₁; cases Option.some.inj hq₁
    exact ((vertical_edge_unique_of_isGeodesic_pathGraph_boxProd_completeGraph
      (hP.isGeodesic hq₂) hy he₂).2 x₁ y₁ y₂ hy he₁).1
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n))) f
    (fun x _ ↦ (Classical.choose_spec (hex x)).1)
    (fun x₁ _ x₂ _ hfx ↦
      let ⟨_, q₁, hq₁, he₁⟩ := Classical.choose_spec (hex x₁)
      let ⟨_, q₂, hq₂, he₂⟩ := Classical.choose_spec (hex x₂)
      hsame hfx q₁ q₂ hq₁ hq₂ he₁ he₂)
  simpa [A₁, A₂, Finset.card_product] using hcard

private lemma card_eq_sum_layer_card {m n : ℕ} (U : Finset (Fin n × Fin m)) :
    U.card = ∑ y : Fin m, #{x : Fin n | (x, y) ∈ U} := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
    (t := (Finset.univ : Finset (Fin m))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.card_bij (fun p _ ↦ p.1)
    (fun p hp ↦ by rcases Finset.mem_filter.mp hp with ⟨hpU, rfl⟩; simpa using hpU)
    (fun p₁ hp₁ p₂ hp₂ h1 ↦ Prod.ext h1
      ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
    (fun x hx ↦ ⟨(x, y), Finset.mem_filter.mpr ⟨by simpa using hx, rfl⟩, rfl⟩)

private lemma card_ge_of_min_layer {m n t target : ℕ} {U : Finset (Fin n × Fin m)}
    (hall_ge : target ≤ m * t)
    (hbelow : ∀ (y₀ : Fin m) (l : ℕ), 1 ≤ l → l ≤ t → #{x : Fin n | (x, y₀) ∈ U} = t - l →
      ∃ b : ℕ, (∀ y : Fin m, y ≠ y₀ → b ≤ #{x : Fin n | (x, y) ∈ U}) ∧
        target ≤ (t - l) + (m - 1) * b) : target ≤ U.card := by
  rw [card_eq_sum_layer_card U]
  by_cases hall : ∀ y : Fin m, t ≤ #{x : Fin n | (x, y) ∈ U}
  · refine hall_ge.trans ?_
    simpa [smul_eq_mul] using
      Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin m)) _ _ fun y _ ↦ hall y
  · push Not at hall; obtain ⟨y₀, hy₀⟩ := hall
    obtain ⟨b, hb, htarget⟩ :=
      hbelow y₀ (t - #{x : Fin n | (x, y₀) ∈ U}) (by omega) (Nat.sub_le _ _) (by omega)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₀)]
    have hcard : (Finset.univ.erase y₀).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_fin]
    have hsum : (m - 1) * b ≤ ∑ y ∈ Finset.univ.erase y₀, #{x : Fin n | (x, y) ∈ U} := by
      rw [← hcard, ← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun y hy ↦ hb y (Finset.ne_of_mem_erase hy)
    omega

private lemma card_ge_mul_of_eq_sq {m n k : ℕ} (hm : 3 ≤ m) {U : Finset (Fin n × Fin m)}
    (hU : (pathGraph n □ completeGraph (Fin m)).IsStrongEdgeGeodeticSet (U : Set (Fin n × Fin m)))
    (hsq : n = k ^ 2) : m * k ≤ U.card :=
  card_ge_of_min_layer (t := k) le_rfl fun y₀ l hl1 hlk hy₀ ↦
    ⟨k + l, fun y hy ↦ by
      have hprod : k ^ 2 ≤ (k - l) * #{x : Fin n | (x, y) ∈ U} := by
        rw [← hsq, ← hy₀]; exact layer_card_mul_ge hU hy.symm
      by_contra! hlt
      have hmul := Nat.mul_le_mul_left (k - l) (by omega : #{x : Fin n | (x, y) ∈ U} ≤ k + l - 1)
      zify [hlk, show 1 ≤ k + l by omega] at hprod hmul; nlinarith,
    by zify [hlk, show 1 ≤ m by omega]; nlinarith⟩

private lemma card_ge_of_add_le {m n k h : ℕ} (hm : 3 ≤ m) (hh₁ : 1 ≤ h)
    {U : Finset (Fin n × Fin m)}
    (hU : (pathGraph n □ completeGraph (Fin m)).IsStrongEdgeGeodeticSet (U : Set (Fin n × Fin m)))
    (heq : n = k ^ 2 + h) : m * k + (m - 1) ≤ U.card :=
  card_ge_of_min_layer (t := k + 1) (by rw [mul_add, mul_one]; omega) fun y₀ l hl1 hlk hy₀ ↦
    ⟨k + l, fun y hy ↦ by
      have hprod : k ^ 2 + h ≤ (k + 1 - l) * #{x : Fin n | (x, y) ∈ U} := by
        rw [← heq, ← hy₀]; exact layer_card_mul_ge hU hy.symm
      by_contra! hlt
      have hmul := Nat.mul_le_mul_left (k + 1 - l)
        (by omega : #{x : Fin n | (x, y) ∈ U} ≤ k + l - 1)
      zify [hlk, show 1 ≤ k + l by omega] at hprod hmul; nlinarith [sq_nonneg ((l : ℤ) - 1)],
    by zify [hlk, show 1 ≤ m by omega]; nlinarith⟩

private lemma card_ge_of_add_gt {m n k h : ℕ} (hm : 3 ≤ m) (hh₁ : k + 1 ≤ h)
    {U : Finset (Fin n × Fin m)}
    (hU : (pathGraph n □ completeGraph (Fin m)).IsStrongEdgeGeodeticSet (U : Set (Fin n × Fin m)))
    (heq : n = k ^ 2 + h) : m * k + m ≤ U.card :=
  card_ge_of_min_layer (t := k + 1) (by rw [mul_add, mul_one]) fun y₀ l hl1 hlk hy₀ ↦
    ⟨k + l + 1, fun y hy ↦ by
      have hprod : k ^ 2 + h ≤ (k + 1 - l) * #{x : Fin n | (x, y) ∈ U} := by
        rw [← heq, ← hy₀]; exact layer_card_mul_ge hU hy.symm
      by_contra! hlt
      have hmul := Nat.mul_le_mul_left (k + 1 - l) (by omega : #{x : Fin n | (x, y) ∈ U} ≤ k + l)
      zify [hlk] at hprod hmul
      nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ l) (by omega : (0 : ℤ) ≤ (l : ℤ) - 1)],
    by zify [hlk, show 1 ≤ m by omega]; nlinarith⟩

end LowerBounds

/-! ### 4. Exact Evaluations of $\mathrm{sg_e}(P_n \mathbin{\square} K_m)$ and Consequences -/

section MainTheorems

/-- For $m \ge 3$, $n \ge 2$, and $n = k^2$, the strong edge geodetic number of
`pathGraph n □ completeGraph (Fin m)` equals `m * k`. -/
theorem strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_eq_sq {m n k : ℕ}
    (hm : 3 ≤ m) (hn : 2 ≤ n) (hsq : n = k ^ 2) :
    (pathGraph n □ completeGraph (Fin m)).strongEdgeGeodeticNum = m * k := by
  rw [strongEdgeGeodeticNum_eq_iff]
  refine ⟨?_, fun U hU ↦ card_ge_mul_of_eq_sq hm hU hsq⟩
  let U₁ : Finset (Fin n × Fin m) :=
    sqCoordFinset n k (by omega) ×ˢ (Finset.univ : Finset (Fin m))
  refine ⟨U₁, ?_, by simp [U₁, card_sqCoordFinset, mul_comm]⟩
  have hcoe : (U₁ : Set (Fin n × Fin m)) =
      {p : Fin n × Fin m | ∃ i : Fin k, p.1.1 = (i.1 + 1) ^ 2 - 1} := by
    ext p; simp [U₁, mem_sqCoordFinset_iff]
  rw [hcoe]; exact isStrongEdgeGeodeticSet_pathGraph_boxProd_completeGraph_sq hn hsq

/-- For $m \ge 3$, $n \ge 2$, and $n = k^2 + h$ with $1 \le h \le k$, the strong edge geodetic
number of `pathGraph n □ completeGraph (Fin m)` equals `m * k + (m - 1)`. -/
theorem strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_add_le {m n k h : ℕ}
    (hm : 3 ≤ m) (hn : 2 ≤ n) (hh₁ : 1 ≤ h) (hh₂ : h ≤ k) (heq : n = k ^ 2 + h) :
    (pathGraph n □ completeGraph (Fin m)).strongEdgeGeodeticNum = m * k + (m - 1) := by
  rw [strongEdgeGeodeticNum_eq_iff]
  refine ⟨?_, fun U hU ↦ card_ge_of_add_le hm hh₁ hU heq⟩
  let x_end : Fin n := ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) Nat.one_pos⟩
  let y_zero : Fin m := ⟨0, by omega⟩
  have hy_zero_val : y_zero.1 = 0 := rfl
  let S₁ : Finset (Fin n × Fin m) :=
    sqCoordFinset n k (by omega) ×ˢ (Finset.univ : Finset (Fin m))
  let S₂ : Finset (Fin n × Fin m) :=
    ({x_end} : Finset (Fin n)) ×ˢ (Finset.univ.erase y_zero)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    have hx1 : p.1 ∈ sqCoordFinset n k (by omega) := (Finset.mem_product.mp hp1).1
    rw [Finset.mem_singleton.mp (Finset.mem_product.mp hp2).1] at hx1
    exact notMem_sqCoordFinset_pred (by omega) (by omega) hx1
  refine ⟨S₁ ∪ S₂, ?_, ?_⟩
  · have hcoe : ((S₁ ∪ S₂ : Finset (Fin n × Fin m)) : Set (Fin n × Fin m)) =
        ({p : Fin n × Fin m | ∃ i : Fin k, p.1.1 = (i.1 + 1) ^ 2 - 1} ∪
          {p : Fin n × Fin m | p.1.1 = n - 1 ∧ 0 < p.2.1}) := by
      ext p
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, S₁, S₂, Finset.mem_product,
        mem_sqCoordFinset_iff, Finset.mem_univ, and_true, Finset.mem_singleton, Finset.mem_erase,
        Fin.ext_iff, Set.mem_ofPred_eq, x_end]
      exact or_congr_right (and_congr_right fun _ ↦
        ⟨fun hne ↦ by omega, fun hpos ↦ by omega⟩)
    rw [hcoe]; exact isStrongEdgeGeodeticSet_pathGraph_boxProd_completeGraph_add_le hm hh₁ hh₂ heq
  · rw [Finset.card_union_of_disjoint hdisj]
    simp [S₁, S₂, card_sqCoordFinset, Finset.card_erase_of_mem, mul_comm]

/-- For $m \ge 3$, $n \ge 2$, and $n = k^2 + h$ with $k + 1 \le h \le 2k$, the strong edge geodetic
number of `pathGraph n □ completeGraph (Fin m)` equals `m * k + m`. -/
theorem strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_add_gt {m n k h : ℕ}
    (hm : 3 ≤ m) (hn : 2 ≤ n) (hh₁ : k + 1 ≤ h) (hh₂ : h ≤ 2 * k) (heq : n = k ^ 2 + h) :
    (pathGraph n □ completeGraph (Fin m)).strongEdgeGeodeticNum = m * k + m := by
  rw [strongEdgeGeodeticNum_eq_iff]
  refine ⟨?_, fun U hU ↦ card_ge_of_add_gt hm hh₁ hU heq⟩
  let x_end : Fin n := ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) Nat.one_pos⟩
  let S : Finset (Fin n) := insert x_end (sqCoordFinset n k (by omega))
  let U₃ : Finset (Fin n × Fin m) := S ×ˢ (Finset.univ : Finset (Fin m))
  refine ⟨U₃, ?_, ?_⟩
  · have hcoe : (U₃ : Set (Fin n × Fin m)) =
        ({p : Fin n × Fin m | ∃ i : Fin k, p.1.1 = (i.1 + 1) ^ 2 - 1} ∪
          {p : Fin n × Fin m | p.1.1 = n - 1}) := by
      ext p
      simp only [U₃, S, Finset.mem_coe, Finset.mem_product, Finset.mem_insert,
        mem_sqCoordFinset_iff, Finset.mem_univ, and_true, Fin.ext_iff, Set.mem_union,
        Set.mem_ofPred_eq, x_end, or_comm]
    rw [hcoe]; exact isStrongEdgeGeodeticSet_pathGraph_boxProd_completeGraph_add_gt hh₁ hh₂ heq
  · have hnotMem : x_end ∉ sqCoordFinset n k (by omega) :=
      notMem_sqCoordFinset_pred (by omega) (by omega)
    simp only [U₃, S, Finset.card_product, Finset.card_insert_of_notMem hnotMem,
      card_sqCoordFinset, Finset.card_fin]
    ring

/-- Unified closed-form formula for $\mathrm{sg_e}(P_n \mathbin{\square} K_m)$ for all $m \ge 3$
and $n \ge 2$ in terms of $k = \lfloor \sqrt{n} \rfloor$ and $h = n - k^2$. -/
theorem strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph {m n : ℕ}
    (hm : 3 ≤ m) (hn : 2 ≤ n) :
    (pathGraph n □ completeGraph (Fin m)).strongEdgeGeodeticNum =
      let k := Nat.sqrt n
      let h := n - k ^ 2
      if h = 0 then m * k
      else if h ≤ k then m * k + (m - 1)
      else m * k + m := by
  dsimp only
  set k := Nat.sqrt n
  set h := n - k ^ 2
  have hk_le : k ^ 2 ≤ n := Nat.sqrt_le' n
  have hn_lt : n < (k + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have heq : n = k ^ 2 + h := by omega
  have hh_hi : h ≤ 2 * k := by nlinarith
  split_ifs with hh0 hhk
  · exact strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_eq_sq hm hn (by omega)
  · exact strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_add_le hm hn (by omega) hhk heq
  · exact strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_add_gt hm hn (by omega) hh_hi heq

/-- For every $m \ge 3$, $\mathrm{sg_e}(P_2 \mathbin{\square} K_m) = 2m - 1$. -/
theorem strongEdgeGeodeticNum_pathGraph_two_boxProd_completeGraph {m : ℕ} (hm : 3 ≤ m) :
    (pathGraph 2 □ completeGraph (Fin m)).strongEdgeGeodeticNum = 2 * m - 1 := by
  have heval := strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_add_le hm
    (n := 2) (k := 1) (h := 1) (by decide) le_rfl le_rfl rfl
  omega

/-- For every $m \ge 3$, $\mathrm{sg_e}(P_2 \mathbin{\square} K_m) \ne 2m - 2$ (refuting the claim
of Xavier, Mathew, Theresal, and Varghese (2020)). -/
theorem strongEdgeGeodeticNum_pathGraph_two_boxProd_completeGraph_ne {m : ℕ} (hm : 3 ≤ m) :
    (pathGraph 2 □ completeGraph (Fin m)).strongEdgeGeodeticNum ≠ 2 * m - 2 := by
  rw [strongEdgeGeodeticNum_pathGraph_two_boxProd_completeGraph hm]; omega

/-- For every $k \ge 2$ and $m \ge 3$, $\mathrm{sg_e}(P_{k^2} \mathbin{\square} K_m) = mk$. -/
theorem strongEdgeGeodeticNum_pathGraph_sq_boxProd_completeGraph {k m : ℕ}
    (hk : 2 ≤ k) (hm : 3 ≤ m) :
    (pathGraph (k ^ 2) □ completeGraph (Fin m)).strongEdgeGeodeticNum = m * k :=
  strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_eq_sq hm (by nlinarith) rfl

end MainTheorems

/-! ### 5. Concrete Intended-Domain Benchmarks -/

section Benchmarks

/-- $\mathrm{sg_e}(P_2 \mathbin{\square} K_3) = 5$. -/
theorem strongEdgeGeodeticNum_pathGraph_two_boxProd_completeGraph_three :
    (pathGraph 2 □ completeGraph (Fin 3)).strongEdgeGeodeticNum = 5 := by
  rw [strongEdgeGeodeticNum_pathGraph_two_boxProd_completeGraph (by decide)]

/-- $\mathrm{sg_e}(P_3 \mathbin{\square} K_3) = 6$. -/
theorem strongEdgeGeodeticNum_pathGraph_three_boxProd_completeGraph_three :
    (pathGraph 3 □ completeGraph (Fin 3)).strongEdgeGeodeticNum = 6 :=
  strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_add_gt
    (m := 3) (n := 3) (k := 1) (h := 2) (by decide) (by decide) le_rfl le_rfl rfl

/-- $\mathrm{sg_e}(P_4 \mathbin{\square} K_3) = 6$. -/
theorem strongEdgeGeodeticNum_pathGraph_four_boxProd_completeGraph_three :
    (pathGraph 4 □ completeGraph (Fin 3)).strongEdgeGeodeticNum = 6 :=
  strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_eq_sq
    (m := 3) (n := 4) (k := 2) (by decide) (by decide) rfl

/-- $\mathrm{sg_e}(P_{16} \mathbin{\square} K_4) = 16$ ($n = 4^2$, $m = 4$). -/
theorem strongEdgeGeodeticNum_pathGraph_sixteen_boxProd_completeGraph_four :
    (pathGraph 16 □ completeGraph (Fin 4)).strongEdgeGeodeticNum = 16 :=
  strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_eq_sq
    (m := 4) (n := 16) (k := 4) (by decide) (by decide) rfl

/-- $\mathrm{sg_e}(P_{19} \mathbin{\square} K_4) = 19$ ($n = 4^2 + 3$, $m = 4$). -/
theorem strongEdgeGeodeticNum_pathGraph_nineteen_boxProd_completeGraph_four :
    (pathGraph 19 □ completeGraph (Fin 4)).strongEdgeGeodeticNum = 19 :=
  strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_add_le
    (m := 4) (n := 19) (k := 4) (h := 3) (by decide) (by decide) (by decide) (by decide) rfl

/-- $\mathrm{sg_e}(P_{22} \mathbin{\square} K_4) = 20$ ($n = 4^2 + 6$, $m = 4$). -/
theorem strongEdgeGeodeticNum_pathGraph_twentyTwo_boxProd_completeGraph_four :
    (pathGraph 22 □ completeGraph (Fin 4)).strongEdgeGeodeticNum = 20 :=
  strongEdgeGeodeticNum_pathGraph_boxProd_completeGraph_of_add_gt
    (m := 4) (n := 22) (k := 4) (h := 6) (by decide) (by decide) (by decide) (by decide) rfl

end Benchmarks

end Papers.arxiv_2312_11199
