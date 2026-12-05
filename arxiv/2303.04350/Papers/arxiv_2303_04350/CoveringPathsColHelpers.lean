module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04350.CoveringPathsGP

import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Collinear Case of Lemma 2 (`arXiv:2303.04350`)

This module proves `covering_path_23_collinear` (`main.tex:278-283`), completing **Lemma 2** when
the interior point set `P' = (P.erase l).erase r` contains three or more collinear points, with
the same `m + 1 ≤ |P| - 2`, `lineInterHull (P.erase r)`, `x`-sandwiching, and penultimate-vertex
invariants as `covering_path_23_gp`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Prefix Hull Path and Algebraic Collinearity Helpers -/

section CollinearHelpers

/-- Prefix polygonal path `ch 0 → ch 1 → ... → ch t` along an upper or lower hull chain `ch`. -/
def hullPrefixPath {k : ℕ} (ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (ht : t ≤ k) : PolygonalPath t :=
  ⟨fun i ↦ ch ⟨i.1, by omega⟩⟩

/-- Vertices of `hullPrefixPath`. -/
@[simp]
theorem hullPrefixPath_verts {k : ℕ} (ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (ht : t ≤ k) (i : Fin (t + 1)) :
    (hullPrefixPath ch t ht).verts i = ch ⟨i.1, by omega⟩ := by rfl

/-- Start point of `hullPrefixPath`. -/
@[simp]
theorem hullPrefixPath_startPt {k : ℕ} (ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (ht : t ≤ k) : (hullPrefixPath ch t ht).startPt = ch 0 := by
  rw [PolygonalPath.startPt_eq]; rfl

/-- End point of `hullPrefixPath`. -/
@[simp]
theorem hullPrefixPath_endPt {k : ℕ} (ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (ht : t ≤ k) : (hullPrefixPath ch t ht).endPt = ch ⟨t, by omega⟩ := by
  rw [PolygonalPath.endPt_eq]; rfl

/-- A prefix path along a strictly `x`-increasing chain is noncrossing. -/
theorem isNoncrossing_hullPrefixPath {k : ℕ} {ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)}
    (hmono : StrictMono (fun i ↦ (ch i) 0)) (t : ℕ) (ht : t ≤ k) :
    (hullPrefixPath ch t ht).IsNoncrossing :=
  isNoncrossing_of_strictMono_linear (hullPrefixPath ch t ht)
    (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
    (fun _ _ hij ↦ hmono (Fin.mk_lt_mk.mpr hij))

/-- Point set of `hullPrefixPath ch t ht` is the union of `{ch 0}` and segments `ch j` to
`ch (j + 1)` for `j < t`. -/
theorem pointSet_hullPrefixPath_subset {k : ℕ} (ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2))
    (t : ℕ) (ht : t ≤ k) (z : EuclideanSpace ℝ (Fin 2))
    (hz : z ∈ (hullPrefixPath ch t ht).pointSet) :
    z = ch 0 ∨ ∃ j : Fin t, z ∈ segment ℝ (ch ⟨j.1, by omega⟩) (ch ⟨j.1 + 1, by omega⟩) := by
  rw [PolygonalPath.mem_pointSet_iff] at hz
  rcases hz with ⟨i, rfl⟩ | ⟨j, hj⟩
  · by_cases hi0 : i.1 = 0
    · left; exact congrArg ch (Fin.ext hi0)
    · right; refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
      have hEq : (⟨i.1 - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨i.1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hEq]; exact right_mem_segment ℝ _ _
  · exact Or.inr ⟨j, hj⟩

/-- Every vertex of `hullPrefixPath ch t ht` equals `ch ⟨i, _⟩` for some `i ≤ t`. -/
theorem range_verts_hullPrefixPath {k : ℕ} (ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2))
    (t : ℕ) (ht : t ≤ k) :
    Set.range (hullPrefixPath ch t ht).verts =
      {z | ∃ i : Fin (t + 1), z = ch ⟨i.1, by omega⟩} := by
  ext z; simp only [Set.mem_range, Set.mem_ofPred_eq, hullPrefixPath]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- For a 4-cap `a 0 < b 0 < c 0 < d 0` with `slope c d < slope b c < slope a b`,
`x = lineInter a b c d` satisfies `b 0 < x 0 < c 0`, `b ∈ openSegment ℝ a x`, and
`c ∈ openSegment ℝ x d`. -/
theorem lineInter_four_cap {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (hs1 : slope b c < slope a b) (hs2 : slope c d < slope b c) :
    let x := lineInter a b c d
    b 0 < x 0 ∧ x 0 < c 0 ∧ b ∈ openSegment ℝ a x ∧ c ∈ openSegment ℝ x d := by
  have hsl_neg : ∀ u v : EuclideanSpace ℝ (Fin 2), slope (reflectY u) (reflectY v) = -slope u v :=
    fun u v ↦ by
      simp only [slope_eq, reflectY_apply_zero, reflectY_apply_one]
      rw [show -v 1 - -u 1 = -(v 1 - u 1) by ring, neg_div]
  obtain ⟨h1, h2, h3, h4⟩ := lineInter_four_cup (a := reflectY a) (b := reflectY b)
    (c := reflectY c) (d := reflectY d) (by simpa using hab) (by simpa using hbc)
    (by simpa using hcd) (by rw [hsl_neg, hsl_neg]; linarith) (by rw [hsl_neg, hsl_neg]; linarith)
  rw [← reflectY_lineInter] at h1 h2 h3 h4
  have hmap_op : ∀ u v z, z ∈ openSegment ℝ u v →
      reflectY z ∈ openSegment ℝ (reflectY u) (reflectY v) := by
    rintro u v z ⟨s, t, hs, ht, hst, rfl⟩
    exact ⟨s, t, hs, ht, hst, by simp [map_add, map_smul]⟩
  refine ⟨by simpa using h1, by simpa using h2, ?_, ?_⟩
  · simpa using hmap_op _ _ _ h3
  · simpa using hmap_op _ _ _ h4

/-- If `orient2 u v a = 0` and `orient2 u v b = 0` with `u 0 ≠ v 0` and `a 0 < b 0`, then
`orient2 a b q` is a positive scalar multiple of `orient2 u v q` (when `u 0 < v 0`). -/
theorem orient2_collinear_scale {u v a b q : EuclideanSpace ℝ (Fin 2)}
    (_huv : u 0 ≠ v 0) (ha : orient2 u v a = 0) (hb : orient2 u v b = 0) :
    (v 0 - u 0) * orient2 a b q = (b 0 - a 0) * orient2 u v q := by
  simp only [orient2_eq] at ha hb ⊢
  linear_combination (q 0 - b 0) * ha - (q 0 - a 0) * hb

/-- In a cap `ch : Fin (k + 1) → ℝ²`, slopes are strictly decreasing: for `i < j`,
`slope (ch j) (ch (j + 1)) < slope (ch i) (ch (i + 1))`. -/
theorem cap_slope_antitone {k : ℕ} {ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)}
    (hcap : IsCapSeq ch) {i j : ℕ} (hij : i < j) (hjk : j + 1 ≤ k) :
    slope (ch ⟨j, by omega⟩) (ch ⟨j + 1, by omega⟩) <
      slope (ch ⟨i, by omega⟩) (ch ⟨i + 1, by omega⟩) := by
  induction j with
  | zero => omega
  | succ n ih =>
    by_cases hin : i = n
    · subst hin; exact hcap.slope_lt i (by omega)
    · exact (hcap.slope_lt n (by omega)).trans (ih (by omega) (by omega))

/-- For any cap `ch : Fin (k + 1) → ℝ²` and `t + 1 < j ≤ k`, `ch j` lies strictly below the
line `ℓ(ch t, ch (t + 1))`. -/
theorem cap_orient2_neg_right {k : ℕ} {ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)}
    (hcap : IsCapSeq ch) (t j : ℕ) (htj : t + 1 < j) (hjk : j ≤ k) :
    orient2 (ch ⟨t, by omega⟩) (ch ⟨t + 1, by omega⟩) (ch ⟨j, by omega⟩) < 0 := by
  have hlt : slope (ch ⟨t + 1, by omega⟩) (ch ⟨j, by omega⟩) <
      slope (ch ⟨t, by omega⟩) (ch ⟨t + 1, by omega⟩) := by
    induction j with
    | zero => omega
    | succ n ih =>
      by_cases htn : t + 1 = n
      · subst htn; exact hcap.slope_lt t (by omega)
      · have h1 := ih (by omega) (by omega)
        have h2 := cap_slope_antitone hcap (i := t) (j := n) (by omega) (by omega)
        have d0 : 0 < (ch ⟨t + 1, by omega⟩) 0 - (ch ⟨t, by omega⟩) 0 :=
          sub_pos.mpr (hcap.strictMono_x (Fin.mk_lt_mk.mpr (by omega)))
        have d1 : 0 < (ch ⟨n, by omega⟩) 0 - (ch ⟨t + 1, by omega⟩) 0 :=
          sub_pos.mpr (hcap.strictMono_x (Fin.mk_lt_mk.mpr (by omega)))
        have d2 : 0 < (ch ⟨n + 1, by omega⟩) 0 - (ch ⟨n, by omega⟩) 0 :=
          sub_pos.mpr (hcap.strictMono_x (Fin.mk_lt_mk.mpr (by omega)))
        have d3 : 0 < (ch ⟨n + 1, by omega⟩) 0 - (ch ⟨t + 1, by omega⟩) 0 :=
          sub_pos.mpr (hcap.strictMono_x (Fin.mk_lt_mk.mpr (by omega)))
        simp only [slope_eq] at h1 h2 ⊢
        rw [div_lt_div_iff₀ d1 d0] at h1; rw [div_lt_div_iff₀ d2 d0] at h2
        exact (div_lt_div_iff₀ d3 d0).mpr (by nlinarith)
  exact (orient2_neg_iff_slope_lt (hcap.strictMono_x (Fin.mk_lt_mk.mpr (by omega)))
    (hcap.strictMono_x (Fin.mk_lt_mk.mpr (by omega)))).mpr hlt

end CollinearHelpers

/-! ### Collinear Case Subcase Builders -/

section CollinearSubcases

private lemma collinear_ab_x_bounds {P : Finset (EuclideanSpace ℝ (Fin 2))} (hdx : DistinctX P)
    {l r a mid b : EuclideanSpace ℝ (Fin 2)} (hlP : l ∈ P) (hrP : r ∈ P)
    (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0)
    (haP' : a ∈ (P.erase l).erase r) (hbP' : b ∈ (P.erase l).erase r)
    (ham : a 0 < mid 0) (hmb : mid 0 < b 0) :
    (∀ q ∈ (P.erase l).erase r, l 0 < q 0 ∧ q 0 < r 0) ∧
      a 0 < b 0 ∧ a ≠ b ∧ l 0 < a 0 ∧ b 0 < r 0 := by
  have hP'_sub : (P.erase l).erase r ⊆ P :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hq_lr : ∀ q ∈ (P.erase l).erase r, l 0 < q 0 ∧ q 0 < r 0 := fun q hq ↦
    ⟨lt_of_le_of_ne (hlmin q (hP'_sub hq))
      (hdx.ne_x (hP'_sub hq) hlP (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1).symm,
     lt_of_le_of_ne (hrmax q (hP'_sub hq))
      (hdx.ne_x (hP'_sub hq) hrP (Finset.mem_erase.mp hq).1)⟩
  have hab : a 0 < b 0 := ham.trans hmb
  exact ⟨hq_lr, hab, fun h ↦ hab.ne (congrArg (· 0) h), (hq_lr a haP').1, (hq_lr b hbP').2⟩

private lemma cast_vert_ne_endpoints {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (δraw : PolygonalPath n₁) {l r : EuclideanSpace ℝ (Fin 2)}
    (hnc : (δraw.cast h).IsNoncrossing) (hs : (δraw.cast h).verts 0 = l)
    (he : (δraw.cast h).verts (Fin.last n₂) = r) {i : Fin (n₂ + 1)}
    (hi0 : i ≠ 0) (hil : i ≠ Fin.last n₂) :
    (δraw.cast h).verts i ≠ l ∧ (δraw.cast h).verts i ≠ r ∧
      (δraw.cast h).verts i ∈ Set.range δraw.verts := by
  have hinj := (PolygonalPath.isNoncrossing_iff _).mp hnc |>.1
  exact ⟨fun hx ↦ hi0 (hinj (hx.trans hs.symm)),
    fun hx ↦ hil (hinj (hx.trans he.symm)),
    by rw [← PolygonalPath.range_verts_cast h]; exact ⟨i, rfl⟩⟩

/-- **Collinear Case (i)** (`main.tex:280`): `orient2 a b l ≤ 0` and `0 ≤ orient2 a b r` with
`a 0 < mid 0 < b 0` collinear in `P'` and every `q ∈ P'` on `ℓ(a, b)` in `[a 0, b 0]`. -/
theorem collinear_case_opposite {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdx : DistinctX P) {l r a mid b : EuclideanSpace ℝ (Fin 2)}
    (hlP : l ∈ P) (hrP : r ∈ P) (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0)
    (haP' : a ∈ (P.erase l).erase r) (hmidP' : mid ∈ (P.erase l).erase r)
    (hbP' : b ∈ (P.erase l).erase r)
    (ham : a 0 < mid 0) (hmb : mid 0 < b 0) (hmid_on : orient2 a b mid = 0)
    (hcol_ab : ∀ q ∈ (P.erase l).erase r, orient2 a b q = 0 → a 0 ≤ q 0 ∧ q 0 ≤ b 0)
    (hl_le : orient2 a b l ≤ 0) (hr_ge : 0 ≤ orient2 a b r) :
    ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
      2 ≤ m ∧ m + 1 ≤ P.card - 2 ∧
      δ.IsNoncrossing ∧ δ.Covers P ∧ δ.startPt = l ∧ δ.endPt = r ∧
      δ.pointSet ⊆ vStrip (l 0) (r 0) ∧
      (∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → δ.verts i ∈ lineInterHull (P.erase r)) ∧
      (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
        ∃ q₁ ∈ (P.erase l).erase r, ∃ q₂ ∈ (P.erase l).erase r,
          q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
      δ.verts (Fin.last m).castSucc ∈ P.erase r := by
  classical
  let P' := (P.erase l).erase r
  have hP'_sub_er : P' ⊆ P.erase r := fun q hq ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2⟩
  obtain ⟨hq_lr, hab, hab_ne, hla, hbr⟩ :=
    collinear_ab_x_bounds hdx hlP hrP hlmin hrmax haP' hbP' ham hmb
  have hl_er : l ∈ P.erase r := Finset.mem_erase.mpr
    ⟨fun h ↦ (hla.trans (hab.trans hbr)).ne (congrArg (· 0) h), hlP⟩
  have hP'_card : P'.card + 2 = P.card := by
    have h1 : (P.erase r).card + 1 = P.card := Finset.card_erase_add_one hrP
    have h2 : ((P.erase r).erase l).card + 1 = (P.erase r).card := Finset.card_erase_add_one hl_er
    have hcomm : P' = (P.erase r).erase l := Finset.erase_right_comm
    rw [hcomm]; omega
  let P1 := P'.filter (fun q ↦ orient2 a b q < 0)
  let P2 := P'.filter (fun q ↦ 0 < orient2 a b q)
  have hdisj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun q h1 h2 ↦
    by linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hcard_le : P1.card + P2.card + 3 ≤ P'.card := by
    have hsub : P1 ∪ P2 ⊆ P' \ {a, mid, b} := by
      intro q hq
      have hqP' : q ∈ P' := by
        rcases Finset.mem_union.mp hq with h | h <;> exact (Finset.mem_filter.mp h).1
      refine Finset.mem_sdiff.mpr ⟨hqP', ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases Finset.mem_union.mp hq with h | h
      · have hlt := (Finset.mem_filter.mp h).2
        exact ⟨fun e ↦ by rw [e, orient2_self_outer] at hlt; exact lt_irrefl 0 hlt,
          fun e ↦ by rw [e] at hlt; linarith,
          fun e ↦ by rw [e, orient2_self_right] at hlt; exact lt_irrefl 0 hlt⟩
      · have hgt := (Finset.mem_filter.mp h).2
        exact ⟨fun e ↦ by rw [e, orient2_self_outer] at hgt; exact lt_irrefl 0 hgt,
          fun e ↦ by rw [e] at hgt; linarith,
          fun e ↦ by rw [e, orient2_self_right] at hgt; exact lt_irrefl 0 hgt⟩
    have htri_sub : ({a, mid, b} : Finset _) ⊆ P' := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have htri_card : ({a, mid, b} : Finset _).card = 3 := by
      have ham_ne : a ≠ mid := fun h ↦ ham.ne (congrArg (· 0) h)
      have hmb_ne : mid ≠ b := fun h ↦ hmb.ne (congrArg (· 0) h)
      simp [Finset.card_insert_of_notMem, ham_ne, hab_ne, hmb_ne]
    have hsd : (P' \ {a, mid, b}).card + 3 = P'.card := by
      have h := Finset.card_sdiff_add_card_eq_card htri_sub; rwa [htri_card] at h
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle; omega
  let C1 : Set (EuclideanSpace ℝ (Fin 2)) := vStrip (l 0) (r 0) ∩ belowHalfplane a b
  let C2 : Set (EuclideanSpace ℝ (Fin 2)) := vStrip (l 0) (r 0) ∩ aboveHalfplane a b
  have hC1_conv : Convex ℝ C1 := (convex_vStrip _ _).inter (convex_belowHalfplane _ _)
  have hC1_closed : IsClosed C1 := (isClosed_vStrip _ _).inter (isClosed_belowHalfplane _ _)
  have hC2_conv : Convex ℝ C2 := (convex_vStrip _ _).inter (convex_aboveHalfplane _ _)
  have hC2_closed : IsClosed C2 := (isClosed_vStrip _ _).inter (isClosed_aboveHalfplane _ _)
  have hP1_int : (P1 : Set _) ⊆ interior C1 := by
    intro q hq; obtain ⟨hqP', hlt⟩ := Finset.mem_filter.mp hq
    let U := {w : EuclideanSpace ℝ (Fin 2) | l 0 < w 0} ∩ {w | w 0 < r 0} ∩
      {w | lineFunc a b w < lineFunc a b a}
    have hUo : IsOpen U :=
      ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
        (isOpen_lt (lineFunc a b).continuous_of_finiteDimensional continuous_const)
    refine mem_interior.mpr ⟨U, fun w hw ↦ ?_, hUo, ⟨⟨(hq_lr q hqP').1, (hq_lr q hqP').2⟩, ?_⟩⟩
    · rcases hw with ⟨⟨w1, w2⟩, w3⟩
      refine ⟨⟨le_of_lt w1, le_of_lt w2⟩, ?_⟩
      rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w3]
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hlt; linarith
  have hP2_int : (P2 : Set _) ⊆ interior C2 := by
    intro q hq; obtain ⟨hqP', hgt⟩ := Finset.mem_filter.mp hq
    let U := {w : EuclideanSpace ℝ (Fin 2) | l 0 < w 0} ∩ {w | w 0 < r 0} ∩
      {w | lineFunc a b a < lineFunc a b w}
    have hUo : IsOpen U :=
      ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
        (isOpen_lt continuous_const (lineFunc a b).continuous_of_finiteDimensional)
    refine mem_interior.mpr ⟨U, fun w hw ↦ ?_, hUo, ⟨⟨(hq_lr q hqP').1, (hq_lr q hqP').2⟩, ?_⟩⟩
    · rcases hw with ⟨⟨w1, w2⟩, w3⟩
      refine ⟨⟨le_of_lt w1, le_of_lt w2⟩, ?_⟩
      rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w3]
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hgt; linarith
  have hl_fr : l ∈ frontier C1 :=
    mem_frontier_of_closed_ge hC1_closed (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
      (c := l 0) ⟨⟨le_rfl, (hla.trans (hab.trans hbr)).le⟩, hl_le⟩
      (fun z hz ↦ Set.mem_ofPred_eq.mpr hz.1.1) rfl ⟨mkPt 1 0, by simp⟩
  have ha_fr : a ∈ frontier C1 :=
    mem_frontier_of_closed_le hC1_closed (L := lineFunc a b) (c := lineFunc a b a)
      ⟨⟨hla.le, (hab.trans hbr).le⟩, by rw [mem_belowHalfplane_iff, orient2_self_outer]⟩
      (fun z hz ↦ by
        have h := hz.2; rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      rfl (exists_lineFunc_pos hab_ne)
  have hb_fr : b ∈ frontier C2 :=
    mem_frontier_of_closed_ge hC2_closed (L := lineFunc a b) (c := lineFunc a b a)
      ⟨⟨(hla.trans hab).le, hbr.le⟩, by rw [mem_aboveHalfplane_iff, orient2_self_right]⟩
      (fun z hz ↦ by
        have h := hz.2; rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      (by have h := orient2_self_right a b; rw [orient2_eq_lineFunc_sub] at h; linarith)
      (exists_lineFunc_pos hab_ne)
  have hr_fr : r ∈ frontier C2 :=
    mem_frontier_of_closed_le hC2_closed (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
      (c := r 0) ⟨⟨(hla.trans (hab.trans hbr)).le, le_rfl⟩, hr_ge⟩
      (fun z hz ↦ Set.mem_ofPred_eq.mpr hz.1.2) rfl ⟨mkPt 1 0, by simp⟩
  obtain ⟨δ1, hδ1_nc, hδ1_sp, hδ1_s, hδ1_e, hδ1_cl, hδ1_rel⟩ :=
    convex_lemma_general hC1_conv P1 hP1_int hl_fr ha_fr (fun h ↦ hla.ne (congrArg (· 0) h))
  obtain ⟨δ2, hδ2_nc, hδ2_sp, hδ2_s, hδ2_e, hδ2_cl, hδ2_rel⟩ :=
    convex_lemma_general hC2_conv P2 hP2_int hb_fr hr_fr (fun h ↦ hbr.ne (congrArg (· 0) h))
  have hδ1_sub : δ1.pointSet ⊆ C1 := hC1_closed.closure_eq ▸ hδ1_cl
  have hδ2_sub : δ2.pointSet ⊆ C2 := hC2_closed.closure_eq ▸ hδ2_cl
  have hδ1_ri := relInterior_subset_interior_union_openSegment hδ1_s hδ1_e hδ1_rel
  have hδ2_ri := relInterior_subset_interior_union_openSegment hδ2_s hδ2_e hδ2_rel
  let δe := PolygonalPath.edgePath a b
  have hδe_nc : δe.IsNoncrossing := PolygonalPath.isNoncrossing_edgePath_iff.mpr hab_ne
  have h1e_inter : δ1.pointSet ∩ δe.pointSet ⊆ {a} := by
    rw [PolygonalPath.pointSet_edgePath]
    intro z ⟨hz1, hze⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hzl : z ≠ l :=
      fun h ↦ by linarith [(x_bounds_of_mem_segment hab.le hze).1, congrArg (· 0) h]
    rcases hδ1_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
        ⟨hz1, hδ1_s.symm ▸ hzl, hδ1_e.symm ▸ hne⟩) with hint | hop
    · linarith [interior_belowHalfplane_neg hab_ne
          (interior_mono (fun w (hw : w ∈ C1) ↦ hw.2) hint),
        orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hze]
    · linarith [(x_lt_of_mem_openSegment hla hop).2, (x_bounds_of_mem_segment hab.le hze).1]
  let δ1e := δ1.concat δe
  have h1e_join : δ1.endPt = δe.startPt := by rw [hδ1_e, PolygonalPath.edgePath_startPt]
  have hδ1e_nc : δ1e.IsNoncrossing := hδ1_nc.concat hδe_nc h1e_join (by rw [hδ1_e]; exact h1e_inter)
  have h1e2_inter : δ1e.pointSet ∩ δ2.pointSet ⊆ {b} := by
    rw [PolygonalPath.pointSet_concat _ _ h1e_join, PolygonalPath.pointSet_edgePath]
    intro z ⟨hz1e, hz2⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hzr : z ≠ r := fun h ↦ by
      rw [h] at hz1e
      rcases hz1e with hz1 | hze
      · by_cases hrl : r = l
        · linarith [congrArg (· 0) hrl]
        · by_cases hra : r = a
          · linarith [congrArg (· 0) hra]
          · rcases hδ1_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
                ⟨hz1, hδ1_s.symm ▸ hrl, hδ1_e.symm ▸ hra⟩) with hint | hop
            · linarith [(interior_vStrip_bounds
                (interior_mono (fun w (hw : w ∈ C1) ↦ hw.1) hint)).2]
            · linarith [(x_lt_of_mem_openSegment hla hop).2]
      · linarith [(x_bounds_of_mem_segment hab.le hze).2]
    have hz2_ri := hδ2_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
      ⟨hz2, hδ2_s.symm ▸ hne, hδ2_e.symm ▸ hzr⟩)
    rcases hz1e with hz1 | hze
    · rcases hz2_ri with hint | hop
      · linarith [interior_aboveHalfplane_pos hab_ne
            (interior_mono (fun w (hw : w ∈ C2) ↦ hw.2) hint),
          mem_belowHalfplane_iff.mp (hδ1_sub hz1).2]
      · have hzx_gt : b 0 < z 0 := (x_lt_of_mem_openSegment hbr hop).1
        have hzl : z ≠ l := fun h ↦ by linarith [congrArg (· 0) h]
        have hza : z ≠ a := fun h ↦ by linarith [congrArg (· 0) h]
        rcases hδ1_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
            ⟨hz1, hδ1_s.symm ▸ hzl, hδ1_e.symm ▸ hza⟩) with hint1 | hop1
        · linarith [interior_belowHalfplane_neg hab_ne
              (interior_mono (fun w (hw : w ∈ C1) ↦ hw.2) hint1),
            mem_aboveHalfplane_iff.mp (hδ2_sub hz2).2]
        · linarith [(x_lt_of_mem_openSegment hla hop1).2]
    · rcases hz2_ri with hint | hop
      · linarith [interior_aboveHalfplane_pos hab_ne
            (interior_mono (fun w (hw : w ∈ C2) ↦ hw.2) hint),
          orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hze]
      · linarith [(x_lt_of_mem_openSegment hbr hop).1, (x_bounds_of_mem_segment hab.le hze).2]
  let δraw := δ1e.concat δ2
  have hraw_join : δ1e.endPt = δ2.startPt := by
    rw [PolygonalPath.concat_endPt _ _ h1e_join, PolygonalPath.edgePath_endPt, hδ2_s]
  have hraw_nc : δraw.IsNoncrossing := hδ1e_nc.concat hδ2_nc hraw_join (by
    rw [PolygonalPath.concat_endPt _ _ h1e_join, PolygonalPath.edgePath_endPt]; exact h1e2_inter)
  let m : ℕ := P1.card + P2.card + 2
  have hm_eq : P1.card + 1 + 1 + (P2.card + 1) = m + 1 := by omega
  let δ : PolygonalPath (m + 1) := δraw.cast hm_eq
  refine ⟨m, δ, by omega, by omega, hraw_nc.cast hm_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PolygonalPath.covers_iff, PolygonalPath.pointSet_cast,
      PolygonalPath.pointSet_concat _ _ hraw_join, PolygonalPath.pointSet_concat _ _ h1e_join,
      PolygonalPath.pointSet_edgePath]
    intro q hqP
    by_cases hql : q = l
    · subst hql
      exact Or.inl (Or.inl (by rw [← hδ1_s,
        PolygonalPath.startPt_eq]; exact δ1.vert_mem_pointSet 0))
    · by_cases hqr : q = r
      · subst hqr
        exact Or.inr (by rw [← hδ2_e, PolygonalPath.endPt_eq]; exact δ2.vert_mem_pointSet _)
      · have hqP' : q ∈ P' := Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hql, hqP⟩⟩
        rcases lt_trichotomy (orient2 a b q) 0 with hlt | h0 | hgt
        · have hq1 : q ∈ P1 := Finset.mem_filter.mpr ⟨hqP', hlt⟩
          exact Or.inl (Or.inl ((PolygonalPath.covers_iff _ _).mp hδ1_sp.covers (by simp [hq1])))
        · have hb := hcol_ab q hqP' h0
          exact Or.inl (Or.inr (mem_segment_of_orient2_zero hb.1 hb.2 hab h0))
        · have hq2 : q ∈ P2 := Finset.mem_filter.mpr ⟨hqP', hgt⟩
          exact Or.inr ((PolygonalPath.covers_iff _ _).mp hδ2_sp.covers (by simp [hq2]))
  · rw [PolygonalPath.cast_startPt, PolygonalPath.concat_startPt, PolygonalPath.concat_startPt,
      hδ1_s]
  · rw [PolygonalPath.cast_endPt, PolygonalPath.concat_endPt _ _ hraw_join, hδ2_e]
  · rw [PolygonalPath.pointSet_cast, PolygonalPath.pointSet_concat _ _ hraw_join,
      PolygonalPath.pointSet_concat _ _ h1e_join, PolygonalPath.pointSet_edgePath]
    exact Set.union_subset (Set.union_subset (fun z hz ↦ (hδ1_sub hz).1)
      ((convex_vStrip (l 0) (r 0)).segment_subset ⟨hla.le, (hab.trans hbr).le⟩
        ⟨(hla.trans hab).le, hbr.le⟩)) (fun z hz ↦ (hδ2_sub hz).1)
  · intro i hil
    have hinj := ((PolygonalPath.isNoncrossing_iff _).mp (hraw_nc.cast hm_eq)).1
    have hend_eq : δ.verts (Fin.last (m + 1)) = r := by
      rw [← PolygonalPath.endPt_eq, PolygonalPath.cast_endPt,
        PolygonalPath.concat_endPt _ _ hraw_join, hδ2_e]
    have hne_r : δ.verts i ≠ r := fun h ↦ hil (hinj (h.trans hend_eq.symm))
    have hmem_range : δ.verts i ∈ Set.range δraw.verts := by
      rw [← PolygonalPath.range_verts_cast hm_eq]; exact ⟨i, rfl⟩
    rw [PolygonalPath.range_verts_concat _ _ hraw_join,
      PolygonalPath.range_verts_concat _ _ h1e_join, PolygonalPath.range_verts_edgePath,
      (PolygonalPath.isSpanning_iff _ _).mp hδ1_sp,
      (PolygonalPath.isSpanning_iff _ _).mp hδ2_sp] at hmem_range
    rcases hmem_range with (h1 | he) | h2
    · simp only [Finset.mem_coe, Finset.mem_insert] at h1
      rcases h1 with h | h | h
      · exact h ▸ subset_lineInterHull _ hl_er
      · exact h ▸ subset_lineInterHull _ (hP'_sub_er haP')
      · exact subset_lineInterHull _ (hP'_sub_er (Finset.mem_filter.mp h).1)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with h | h
      · exact h ▸ subset_lineInterHull _ (hP'_sub_er haP')
      · exact h ▸ subset_lineInterHull _ (hP'_sub_er hbP')
    · simp only [Finset.mem_coe, Finset.mem_insert] at h2
      rcases h2 with h | h | h
      · exact h ▸ subset_lineInterHull _ (hP'_sub_er hbP')
      · exact (hne_r h).elim
      · exact subset_lineInterHull _ (hP'_sub_er (Finset.mem_filter.mp h).1)
  · intro i hi0 hil
    have hst_eq : δ.verts 0 = l := by
      rw [← PolygonalPath.startPt_eq, PolygonalPath.cast_startPt, PolygonalPath.concat_startPt,
        PolygonalPath.concat_startPt, hδ1_s]
    have hend_eq : δ.verts (Fin.last (m + 1)) = r := by
      rw [← PolygonalPath.endPt_eq, PolygonalPath.cast_endPt,
        PolygonalPath.concat_endPt _ _ hraw_join, hδ2_e]
    obtain ⟨hne_l, hne_r, hmem_range⟩ :=
      cast_vert_ne_endpoints hm_eq δraw (hraw_nc.cast hm_eq) hst_eq hend_eq hi0 hil
    rw [PolygonalPath.range_verts_concat _ _ hraw_join,
      PolygonalPath.range_verts_concat _ _ h1e_join, PolygonalPath.range_verts_edgePath,
      (PolygonalPath.isSpanning_iff _ _).mp hδ1_sp,
      (PolygonalPath.isSpanning_iff _ _).mp hδ2_sp] at hmem_range
    have hqP' : δ.verts i ∈ P' := by
      rcases hmem_range with (h1 | he) | h2
      · simp only [Finset.mem_coe, Finset.mem_insert] at h1
        rcases h1 with h | h | h
        · exact (hne_l h).elim
        · exact h ▸ haP'
        · exact (Finset.mem_filter.mp h).1
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with h | h
        · exact h ▸ haP'
        · exact h ▸ hbP'
      · simp only [Finset.mem_coe, Finset.mem_insert] at h2
        rcases h2 with h | h | h
        · exact h ▸ hbP'
        · exact (hne_r h).elim
        · exact (Finset.mem_filter.mp h).1
    exact ⟨δ.verts i, hqP', δ.verts i, hqP', le_rfl, le_rfl⟩
  · have h2 : δ.verts (Fin.last m).castSucc = δ2.verts (Fin.last P2.card).castSucc := by
      have hc0 := (concat_verts_second_penult δ1e δ2 hraw_join).2
      rw [PolygonalPath.cast_verts]
      have hcast : Fin.cast (by omega : m + 1 + 1 = P1.card + 1 + 1 + (P2.card + 1) + 1)
          (Fin.last m).castSucc = (Fin.last (P1.card + 1 + 1 + P2.card)).castSucc :=
        Fin.ext (by simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_last]; omega)
      rw [hcast]; exact hc0
    rw [h2]
    rcases Finset.mem_insert.mp (spanning_second_and_penult hδ2_nc hδ2_sp hδ2_s hδ2_e).2 with
      h | h
    · exact hP'_sub_er (h ▸ hbP')
    · exact hP'_sub_er (Finset.mem_filter.mp h).1

/-- **Collinear Case (ii.0)**: both `l, r` strictly below `ℓ(a, b)` and NO point of `P'` lies
strictly above `ℓ(a, b)`. Split `belowHalfplane a b` vertically at `x = a 0`. -/
theorem collinear_case_no_above {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdx : DistinctX P) {l r a mid b : EuclideanSpace ℝ (Fin 2)}
    (hlP : l ∈ P) (hrP : r ∈ P) (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0)
    (haP' : a ∈ (P.erase l).erase r) (hmidP' : mid ∈ (P.erase l).erase r)
    (hbP' : b ∈ (P.erase l).erase r)
    (ham : a 0 < mid 0) (hmb : mid 0 < b 0) (hmid_on : orient2 a b mid = 0)
    (hcol_ab : ∀ q ∈ (P.erase l).erase r, orient2 a b q = 0 → a 0 ≤ q 0 ∧ q 0 ≤ b 0)
    (hl_lt : orient2 a b l < 0) (hr_lt : orient2 a b r < 0)
    (hno_ab : ∀ q ∈ (P.erase l).erase r, orient2 a b q ≤ 0) :
    ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
      2 ≤ m ∧ m + 1 ≤ P.card - 2 ∧
      δ.IsNoncrossing ∧ δ.Covers P ∧ δ.startPt = l ∧ δ.endPt = r ∧
      δ.pointSet ⊆ vStrip (l 0) (r 0) ∧
      (∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → δ.verts i ∈ lineInterHull (P.erase r)) ∧
      (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
        ∃ q₁ ∈ (P.erase l).erase r, ∃ q₂ ∈ (P.erase l).erase r,
          q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
      δ.verts (Fin.last m).castSucc ∈ P.erase r := by
  classical
  let P' := (P.erase l).erase r
  have hP'_sub : P' ⊆ P := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hP'_sub_er : P' ⊆ P.erase r := fun q hq ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2⟩
  obtain ⟨hq_lr, hab, hab_ne, hla, hbr⟩ :=
    collinear_ab_x_bounds hdx hlP hrP hlmin hrmax haP' hbP' ham hmb
  have hl_er : l ∈ P.erase r := Finset.mem_erase.mpr
    ⟨fun h ↦ (hla.trans (hab.trans hbr)).ne (congrArg (· 0) h), hlP⟩
  have hP'_card : P'.card + 2 = P.card := by
    have h1 : (P.erase r).card + 1 = P.card := Finset.card_erase_add_one hrP
    have h2 : ((P.erase r).erase l).card + 1 = (P.erase r).card := Finset.card_erase_add_one hl_er
    have hcomm : P' = (P.erase r).erase l := Finset.erase_right_comm
    rw [hcomm]; omega
  let P1 := P'.filter (fun q ↦ orient2 a b q < 0 ∧ q 0 < a 0)
  let P2 := P'.filter (fun q ↦ orient2 a b q < 0 ∧ a 0 < q 0)
  have hdisj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun q h1 h2 ↦
    by linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
  have hcard_le : P1.card + P2.card + 3 ≤ P'.card := by
    have hsub : P1 ∪ P2 ⊆ P' \ {a, mid, b} := by
      intro q hq
      have hqP' : q ∈ P' := by
        rcases Finset.mem_union.mp hq with h | h <;> exact (Finset.mem_filter.mp h).1
      have hlt : orient2 a b q < 0 := by
        rcases Finset.mem_union.mp hq with h | h <;> exact (Finset.mem_filter.mp h).2.1
      refine Finset.mem_sdiff.mpr ⟨hqP', ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e ↦ by rw [e, orient2_self_outer] at hlt; exact lt_irrefl 0 hlt,
        fun e ↦ by rw [e] at hlt; linarith,
        fun e ↦ by rw [e, orient2_self_right] at hlt; exact lt_irrefl 0 hlt⟩
    have htri_sub : ({a, mid, b} : Finset _) ⊆ P' := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have htri_card : ({a, mid, b} : Finset _).card = 3 := by
      have ham_ne : a ≠ mid := fun h ↦ ham.ne (congrArg (· 0) h)
      have hmb_ne : mid ≠ b := fun h ↦ hmb.ne (congrArg (· 0) h)
      simp [Finset.card_insert_of_notMem, ham_ne, hab_ne, hmb_ne]
    have hsd : (P' \ {a, mid, b}).card + 3 = P'.card := by
      have h := Finset.card_sdiff_add_card_eq_card htri_sub; rwa [htri_card] at h
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle; omega
  let C1 : Set (EuclideanSpace ℝ (Fin 2)) := vStrip (l 0) (a 0) ∩ belowHalfplane a b
  let C2 : Set (EuclideanSpace ℝ (Fin 2)) := vStrip (a 0) (r 0) ∩ belowHalfplane a b
  have hC1_conv : Convex ℝ C1 := (convex_vStrip _ _).inter (convex_belowHalfplane _ _)
  have hC1_closed : IsClosed C1 := (isClosed_vStrip _ _).inter (isClosed_belowHalfplane _ _)
  have hC2_conv : Convex ℝ C2 := (convex_vStrip _ _).inter (convex_belowHalfplane _ _)
  have hC2_closed : IsClosed C2 := (isClosed_vStrip _ _).inter (isClosed_belowHalfplane _ _)
  have hP1_int : (P1 : Set _) ⊆ interior C1 := by
    intro q hq; obtain ⟨hqP', hlt, hqa⟩ := Finset.mem_filter.mp hq
    let U := {w : EuclideanSpace ℝ (Fin 2) | l 0 < w 0} ∩ {w | w 0 < a 0} ∩
      {w | lineFunc a b w < lineFunc a b a}
    have hUo : IsOpen U :=
      ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
        (isOpen_lt (lineFunc a b).continuous_of_finiteDimensional continuous_const)
    refine mem_interior.mpr ⟨U, fun w hw ↦ ?_, hUo, ⟨⟨(hq_lr q hqP').1, hqa⟩, ?_⟩⟩
    · rcases hw with ⟨⟨w1, w2⟩, w3⟩
      refine ⟨⟨le_of_lt w1, le_of_lt w2⟩, ?_⟩
      rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w3]
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hlt; linarith
  have hP2_int : (P2 : Set _) ⊆ interior C2 := by
    intro q hq; obtain ⟨hqP', hlt, hqa⟩ := Finset.mem_filter.mp hq
    let U := {w : EuclideanSpace ℝ (Fin 2) | a 0 < w 0} ∩ {w | w 0 < r 0} ∩
      {w | lineFunc a b w < lineFunc a b a}
    have hUo : IsOpen U :=
      ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
        (isOpen_lt (lineFunc a b).continuous_of_finiteDimensional continuous_const)
    refine mem_interior.mpr ⟨U, fun w hw ↦ ?_, hUo, ⟨⟨hqa, (hq_lr q hqP').2⟩, ?_⟩⟩
    · rcases hw with ⟨⟨w1, w2⟩, w3⟩
      refine ⟨⟨le_of_lt w1, le_of_lt w2⟩, ?_⟩
      rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w3]
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hlt; linarith
  have hl_fr : l ∈ frontier C1 :=
    mem_frontier_of_closed_ge hC1_closed (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
      (c := l 0) ⟨⟨le_rfl, hla.le⟩, hl_lt.le⟩ (fun z hz ↦ Set.mem_ofPred_eq.mpr hz.1.1)
      rfl ⟨mkPt 1 0, by simp⟩
  have ha_fr : a ∈ frontier C1 :=
    mem_frontier_of_closed_le hC1_closed (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
      (c := a 0) ⟨⟨hla.le, le_rfl⟩, by rw [mem_belowHalfplane_iff, orient2_self_outer]⟩
      (fun z hz ↦ Set.mem_ofPred_eq.mpr hz.1.2) rfl ⟨mkPt 1 0, by simp⟩
  have hb_fr : b ∈ frontier C2 :=
    mem_frontier_of_closed_le hC2_closed (L := lineFunc a b) (c := lineFunc a b a)
      ⟨⟨hab.le, hbr.le⟩, by rw [mem_belowHalfplane_iff, orient2_self_right]⟩
      (fun z hz ↦ by
        have h := hz.2; rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      (by have h := orient2_self_right a b; rw [orient2_eq_lineFunc_sub] at h; linarith)
      (exists_lineFunc_pos hab_ne)
  have hr_fr : r ∈ frontier C2 :=
    mem_frontier_of_closed_le hC2_closed (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
      (c := r 0) ⟨⟨(hab.trans hbr).le, le_rfl⟩, hr_lt.le⟩
      (fun z hz ↦ Set.mem_ofPred_eq.mpr hz.1.2) rfl ⟨mkPt 1 0, by simp⟩
  obtain ⟨δ1, hδ1_nc, hδ1_sp, hδ1_s, hδ1_e, hδ1_cl, hδ1_rel⟩ :=
    convex_lemma_general hC1_conv P1 hP1_int hl_fr ha_fr (fun h ↦ hla.ne (congrArg (· 0) h))
  obtain ⟨δ2, hδ2_nc, hδ2_sp, hδ2_s, hδ2_e, hδ2_cl, hδ2_rel⟩ :=
    convex_lemma_general hC2_conv P2 hP2_int hb_fr hr_fr (fun h ↦ hbr.ne (congrArg (· 0) h))
  have hδ1_sub : δ1.pointSet ⊆ C1 := hC1_closed.closure_eq ▸ hδ1_cl
  have hδ2_sub : δ2.pointSet ⊆ C2 := hC2_closed.closure_eq ▸ hδ2_cl
  have hδ1_ri := relInterior_subset_interior_union_openSegment hδ1_s hδ1_e hδ1_rel
  have hδ2_ri := relInterior_subset_interior_union_openSegment hδ2_s hδ2_e hδ2_rel
  let δe := PolygonalPath.edgePath a b
  have hδe_nc : δe.IsNoncrossing := PolygonalPath.isNoncrossing_edgePath_iff.mpr hab_ne
  have h1e_inter : δ1.pointSet ∩ δe.pointSet ⊆ {a} := by
    rw [PolygonalPath.pointSet_edgePath]
    intro z ⟨hz1, hze⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hzl : z ≠ l :=
      fun h ↦ by linarith [(x_bounds_of_mem_segment hab.le hze).1, congrArg (· 0) h]
    rcases hδ1_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
        ⟨hz1, hδ1_s.symm ▸ hzl, hδ1_e.symm ▸ hne⟩) with hint | hop
    · linarith [(interior_vStrip_bounds (interior_mono (fun w (hw : w ∈ C1) ↦ hw.1) hint)).2,
        (x_bounds_of_mem_segment hab.le hze).1]
    · linarith [(x_lt_of_mem_openSegment hla hop).2, (x_bounds_of_mem_segment hab.le hze).1]
  let δ1e := δ1.concat δe
  have h1e_join : δ1.endPt = δe.startPt := by rw [hδ1_e, PolygonalPath.edgePath_startPt]
  have hδ1e_nc : δ1e.IsNoncrossing := hδ1_nc.concat hδe_nc h1e_join (by rw [hδ1_e]; exact h1e_inter)
  have h1e2_inter : δ1e.pointSet ∩ δ2.pointSet ⊆ {b} := by
    rw [PolygonalPath.pointSet_concat _ _ h1e_join, PolygonalPath.pointSet_edgePath]
    intro z ⟨hz1e, hz2⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hzr : z ≠ r := fun h ↦ by
      rw [h] at hz1e
      rcases hz1e with hz1 | hze
      · linarith [(hδ1_sub hz1).1.2]
      · linarith [(x_bounds_of_mem_segment hab.le hze).2]
    have hstrict : a 0 < z 0 ∧ orient2 a b z < 0 := by
      rcases hδ2_ri ((PolygonalPath.mem_relInterior_iff _ _).mpr
          ⟨hz2, hδ2_s.symm ▸ hne, hδ2_e.symm ▸ hzr⟩) with hint | hop
      · exact ⟨(interior_vStrip_bounds (interior_mono (fun w (hw : w ∈ C2) ↦ hw.1) hint)).1,
          interior_belowHalfplane_neg hab_ne (interior_mono (fun w (hw : w ∈ C2) ↦ hw.2) hint)⟩
      · exact ⟨hab.trans (x_lt_of_mem_openSegment hbr hop).1,
          orient2_neg_of_mem_openSegment (orient2_self_right a b).le hr_lt hop⟩
    rcases hz1e with hz1 | hze
    · linarith [(hδ1_sub hz1).1.2, hstrict.1]
    · have h0 := orient2_eq_zero_of_mem_segment (orient2_self_outer _ _)
        (orient2_self_right _ _) hze
      linarith [h0, hstrict.2]
  let δraw := δ1e.concat δ2
  have hraw_join : δ1e.endPt = δ2.startPt := by
    rw [PolygonalPath.concat_endPt _ _ h1e_join, PolygonalPath.edgePath_endPt, hδ2_s]
  have hraw_nc : δraw.IsNoncrossing := hδ1e_nc.concat hδ2_nc hraw_join (by
    rw [PolygonalPath.concat_endPt _ _ h1e_join, PolygonalPath.edgePath_endPt]; exact h1e2_inter)
  let m : ℕ := P1.card + P2.card + 2
  have hm_eq : P1.card + 1 + 1 + (P2.card + 1) = m + 1 := by omega
  let δ : PolygonalPath (m + 1) := δraw.cast hm_eq
  refine ⟨m, δ, by omega, by omega, hraw_nc.cast hm_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PolygonalPath.covers_iff, PolygonalPath.pointSet_cast,
      PolygonalPath.pointSet_concat _ _ hraw_join, PolygonalPath.pointSet_concat _ _ h1e_join,
      PolygonalPath.pointSet_edgePath]
    intro q hqP
    by_cases hql : q = l
    · subst hql
      exact Or.inl (Or.inl (by rw [← hδ1_s,
        PolygonalPath.startPt_eq]; exact δ1.vert_mem_pointSet 0))
    · by_cases hqr : q = r
      · subst hqr
        exact Or.inr (by rw [← hδ2_e, PolygonalPath.endPt_eq]; exact δ2.vert_mem_pointSet _)
      · have hqP' : q ∈ P' := Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hql, hqP⟩⟩
        rcases eq_or_lt_of_le (hno_ab q hqP') with h0 | hlt
        · have hb := hcol_ab q hqP' h0
          exact Or.inl (Or.inr (mem_segment_of_orient2_zero hb.1 hb.2 hab h0))
        · have hne_a : q ≠ a := fun h ↦ by rw [h, orient2_self_outer] at hlt; exact lt_irrefl 0 hlt
          rcases lt_or_gt_of_ne ((hdx.subset hP'_sub).ne_x hqP' haP' hne_a) with hqa | hqa
          · have hq1 : q ∈ P1 := Finset.mem_filter.mpr ⟨hqP', hlt, hqa⟩
            exact Or.inl (Or.inl ((PolygonalPath.covers_iff _ _).mp hδ1_sp.covers (by simp [hq1])))
          · have hq2 : q ∈ P2 := Finset.mem_filter.mpr ⟨hqP', hlt, hqa⟩
            exact Or.inr ((PolygonalPath.covers_iff _ _).mp hδ2_sp.covers (by simp [hq2]))
  · rw [PolygonalPath.cast_startPt, PolygonalPath.concat_startPt, PolygonalPath.concat_startPt,
      hδ1_s]
  · rw [PolygonalPath.cast_endPt, PolygonalPath.concat_endPt _ _ hraw_join, hδ2_e]
  · rw [PolygonalPath.pointSet_cast, PolygonalPath.pointSet_concat _ _ hraw_join,
      PolygonalPath.pointSet_concat _ _ h1e_join, PolygonalPath.pointSet_edgePath]
    exact Set.union_subset (Set.union_subset
      (fun z hz ↦ ⟨(hδ1_sub hz).1.1, (hδ1_sub hz).1.2.trans (hab.trans hbr).le⟩)
      ((convex_vStrip (l 0) (r 0)).segment_subset ⟨hla.le, (hab.trans hbr).le⟩
        ⟨(hla.trans hab).le, hbr.le⟩))
      (fun z hz ↦ ⟨hla.le.trans (hδ2_sub hz).1.1, (hδ2_sub hz).1.2⟩)
  · intro i hil
    have hinj := ((PolygonalPath.isNoncrossing_iff _).mp (hraw_nc.cast hm_eq)).1
    have hend_eq : δ.verts (Fin.last (m + 1)) = r := by
      rw [← PolygonalPath.endPt_eq, PolygonalPath.cast_endPt,
        PolygonalPath.concat_endPt _ _ hraw_join, hδ2_e]
    have hne_r : δ.verts i ≠ r := fun h ↦ hil (hinj (h.trans hend_eq.symm))
    have hmem_range : δ.verts i ∈ Set.range δraw.verts := by
      rw [← PolygonalPath.range_verts_cast hm_eq]; exact ⟨i, rfl⟩
    rw [PolygonalPath.range_verts_concat _ _ hraw_join,
      PolygonalPath.range_verts_concat _ _ h1e_join, PolygonalPath.range_verts_edgePath,
      (PolygonalPath.isSpanning_iff _ _).mp hδ1_sp,
      (PolygonalPath.isSpanning_iff _ _).mp hδ2_sp] at hmem_range
    rcases hmem_range with (h1 | he) | h2
    · simp only [Finset.mem_coe, Finset.mem_insert] at h1
      rcases h1 with h | h | h
      · exact h ▸ subset_lineInterHull _ hl_er
      · exact h ▸ subset_lineInterHull _ (hP'_sub_er haP')
      · exact subset_lineInterHull _ (hP'_sub_er (Finset.mem_filter.mp h).1)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with h | h
      · exact h ▸ subset_lineInterHull _ (hP'_sub_er haP')
      · exact h ▸ subset_lineInterHull _ (hP'_sub_er hbP')
    · simp only [Finset.mem_coe, Finset.mem_insert] at h2
      rcases h2 with h | h | h
      · exact h ▸ subset_lineInterHull _ (hP'_sub_er hbP')
      · exact (hne_r h).elim
      · exact subset_lineInterHull _ (hP'_sub_er (Finset.mem_filter.mp h).1)
  · intro i hi0 hil
    have hst_eq : δ.verts 0 = l := by
      rw [← PolygonalPath.startPt_eq, PolygonalPath.cast_startPt, PolygonalPath.concat_startPt,
        PolygonalPath.concat_startPt, hδ1_s]
    have hend_eq : δ.verts (Fin.last (m + 1)) = r := by
      rw [← PolygonalPath.endPt_eq, PolygonalPath.cast_endPt,
        PolygonalPath.concat_endPt _ _ hraw_join, hδ2_e]
    obtain ⟨hne_l, hne_r, hmem_range⟩ :=
      cast_vert_ne_endpoints hm_eq δraw (hraw_nc.cast hm_eq) hst_eq hend_eq hi0 hil
    rw [PolygonalPath.range_verts_concat _ _ hraw_join,
      PolygonalPath.range_verts_concat _ _ h1e_join, PolygonalPath.range_verts_edgePath,
      (PolygonalPath.isSpanning_iff _ _).mp hδ1_sp,
      (PolygonalPath.isSpanning_iff _ _).mp hδ2_sp] at hmem_range
    have hqP' : δ.verts i ∈ P' := by
      rcases hmem_range with (h1 | he) | h2
      · simp only [Finset.mem_coe, Finset.mem_insert] at h1
        rcases h1 with h | h | h
        · exact (hne_l h).elim
        · exact h ▸ haP'
        · exact (Finset.mem_filter.mp h).1
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with h | h
        · exact h ▸ haP'
        · exact h ▸ hbP'
      · simp only [Finset.mem_coe, Finset.mem_insert] at h2
        rcases h2 with h | h | h
        · exact h ▸ hbP'
        · exact (hne_r h).elim
        · exact (Finset.mem_filter.mp h).1
    exact ⟨δ.verts i, hqP', δ.verts i, hqP', le_rfl, le_rfl⟩
  · have h2 : δ.verts (Fin.last m).castSucc = δ2.verts (Fin.last P2.card).castSucc := by
      have hc0 := (concat_verts_second_penult δ1e δ2 hraw_join).2
      rw [PolygonalPath.cast_verts]
      have hcast : Fin.cast (by omega : m + 1 + 1 = P1.card + 1 + 1 + (P2.card + 1) + 1)
          (Fin.last m).castSucc = (Fin.last (P1.card + 1 + 1 + P2.card)).castSucc :=
        Fin.ext (by simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_last]; omega)
      rw [hcast]; exact hc0
    rw [h2]
    rcases Finset.mem_insert.mp (spanning_second_and_penult hδ2_nc hδ2_sp hδ2_s hδ2_e).2 with
      h | h
    · exact hP'_sub_er (h ▸ hbP')
    · exact hP'_sub_er (Finset.mem_filter.mp h).1

/-- **Collinear Case (ii.1a)** (`main.tex:283`): upper-hull edge `(p₀, x)` crosses strictly above
`ℓ(a, b)` with `orient2 p₀ x a < 0`. Constructs `δ_l ⊕ (p₀, x) ⊕ δ_up ⊕ (a, b) ⊕ δ_down` whose
vertices all lie in `P` and whose second and penultimate vertices both lie in `P'`. -/
theorem collinear_case_hull_cross {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdx : DistinctX P) {l r a mid b : EuclideanSpace ℝ (Fin 2)}
    (hlP : l ∈ P) (hrP : r ∈ P) (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0)
    (haP' : a ∈ (P.erase l).erase r) (hmidP' : mid ∈ (P.erase l).erase r)
    (hbP' : b ∈ (P.erase l).erase r)
    (ham : a 0 < mid 0) (hmb : mid 0 < b 0) (hmid_on : orient2 a b mid = 0)
    (hcol_ab : ∀ q ∈ (P.erase l).erase r, orient2 a b q = 0 → a 0 ≤ q 0 ∧ q 0 ≤ b 0)
    (hl_lt : orient2 a b l < 0) (hr_lt : orient2 a b r < 0)
    {k : ℕ} {ch : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)}
    (hch0 : ch 0 = l) (hchlast : ch (Fin.last k) = r) (hchP : ∀ i, ch i ∈ P)
    (hch_mono : StrictMono (fun i ↦ (ch i) 0)) (hch_cap : IsCapSeq ch)
    (hch_below : ∀ (i : Fin k) (q : EuclideanSpace ℝ (Fin 2)), q ∈ P →
      orient2 (ch i.castSucc) (ch i.succ) q ≤ 0)
    (hch_col : ∀ (i : Fin k) (q : EuclideanSpace ℝ (Fin 2)), q ∈ P →
      orient2 (ch i.castSucc) (ch i.succ) q = 0 →
      (ch i.castSucc) 0 ≤ q 0 ∧ q 0 ≤ (ch i.succ) 0)
    {i1 : ℕ} (hi1_pos : 1 ≤ i1) (hi1_lt : i1 < k)
    (hprev_lt : ∀ j : ℕ, (hj : j < i1) → orient2 a b (ch ⟨j, by omega⟩) < 0)
    (hx_ab : 0 < orient2 a b (ch ⟨i1, by omega⟩))
    (ha_bel_edge : orient2 (ch ⟨i1 - 1, by omega⟩) (ch ⟨i1, by omega⟩) a < 0) :
    ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
      2 ≤ m ∧ m + 1 ≤ P.card - 2 ∧
      δ.IsNoncrossing ∧ δ.Covers P ∧ δ.startPt = l ∧ δ.endPt = r ∧
      δ.pointSet ⊆ vStrip (l 0) (r 0) ∧
      (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
        δ.verts i ∈ lineInterHull ((P.erase l).erase r) ∧
        ∃ q₁ ∈ (P.erase l).erase r, ∃ q₂ ∈ (P.erase l).erase r,
          q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
      δ.verts ⟨1, by omega⟩ ∈ (P.erase l).erase r ∧
      δ.verts (Fin.last m).castSucc ∈ (P.erase l).erase r := by
  classical
  let P' := (P.erase l).erase r
  have hP'_sub : P' ⊆ P := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  obtain ⟨hq_lr, hab, hab_ne, hla, hbr⟩ :=
    collinear_ab_x_bounds hdx hlP hrP hlmin hrmax haP' hbP' ham hmb
  let p0 := ch ⟨i1 - 1, by omega⟩
  let x := ch ⟨i1, by omega⟩
  have hp0_lt_x : p0 0 < x 0 := hch_mono (Fin.mk_lt_mk.mpr (by omega))
  have hp0x_ne : p0 ≠ x := fun h ↦ hp0_lt_x.ne (congrArg (· 0) h)
  have hp0_lt_ab : orient2 a b p0 < 0 := hprev_lt (i1 - 1) (by omega)
  have hx_ab' : 0 < orient2 a b x := hx_ab
  have hx_P' : x ∈ P' := Finset.mem_erase.mpr
    ⟨fun h ↦ by rw [h] at hx_ab'; linarith,
     Finset.mem_erase.mpr ⟨fun h ↦ by rw [h] at hx_ab'; linarith, hchP _⟩⟩
  have hch_inner_P' : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hjk : j < k) → ch ⟨j, by omega⟩ ∈ P' := by
    intro j hj1 hjk
    have hgt : l 0 < (ch ⟨j, by omega⟩) 0 :=
      hch0 ▸ hch_mono (show (0 : Fin (k + 1)) < ⟨j, by omega⟩ from by rw [Fin.lt_def]; simp; omega)
    have hlt : (ch ⟨j, by omega⟩) 0 < r 0 :=
      hchlast ▸ hch_mono (show (⟨j, by omega⟩ : Fin (k + 1)) < Fin.last k from by
        rw [Fin.lt_def]; simp; omega)
    exact Finset.mem_erase.mpr ⟨fun h ↦ hlt.ne (congrArg (· 0) h),
      Finset.mem_erase.mpr ⟨fun h ↦ hgt.ne' (congrArg (· 0) h), hchP _⟩⟩
  -- Key convexity & separation facts:
  -- `segment ℝ p0 x ∩ segment ℝ a b = ∅` because `orient2 p0 x a < 0` and `orient2 p0 x b ≤ 0`!
  have hb_bel_edge : orient2 p0 x b ≤ 0 := by
    have h := hch_below ⟨i1 - 1, by omega⟩ b (hP'_sub hbP')
    have e0 : ch (⟨i1 - 1, by omega⟩ : Fin k).castSucc = p0 := rfl
    have e1 : ch (⟨i1 - 1, by omega⟩ : Fin k).succ = x := by congr 1; exact Fin.ext (by simp; omega)
    rwa [e0, e1] at h
  have hseg_ab_neg_p0x : ∀ z ∈ segment ℝ a b, orient2 p0 x z < 0 := by
    rintro z ⟨s, t, hs, ht, hst, rfl⟩
    rw [orient2_eq_lineFunc_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have ha_lf : lineFunc p0 x a < lineFunc p0 x p0 := by
      have h := ha_bel_edge; rw [orient2_eq_lineFunc_sub] at h; linarith
    have hb_lf : lineFunc p0 x b ≤ lineFunc p0 x p0 := by
      have h := hb_bel_edge; rw [orient2_eq_lineFunc_sub] at h; linarith
    by_cases hs0 : s = 0
    · subst hs0; have ht1 : t = 1 := by linarith
      subst ht1
      have hcr : orient2 p0 x b < orient2 p0 x a := by
        have hdiff : orient2 p0 x b - orient2 p0 x a = -(orient2 a b x - orient2 a b p0) := by
          simp only [orient2_eq]; ring
        linarith
      have hlt_b : orient2 p0 x b < 0 := by linarith
      rw [orient2_eq_lineFunc_sub] at hlt_b; linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have hcomb : s * lineFunc p0 x a + t * lineFunc p0 x b <
          s * lineFunc p0 x p0 + t * lineFunc p0 x p0 :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ha_lf hs_pos)
          (mul_le_mul_of_nonneg_left hb_lf ht)
      linarith [show s * lineFunc p0 x p0 + t * lineFunc p0 x p0 = lineFunc p0 x p0 by
        linear_combination lineFunc p0 x p0 * hst]
  have hP'_card : P'.card + 2 = P.card := by
    have hl_er : l ∈ P.erase r := Finset.mem_erase.mpr
      ⟨fun h ↦ (hla.trans (hab.trans hbr)).ne (congrArg (· 0) h), hlP⟩
    have h1 : (P.erase r).card + 1 = P.card := Finset.card_erase_add_one hrP
    have h2 : ((P.erase r).erase l).card + 1 = (P.erase r).card := Finset.card_erase_add_one hl_er
    have hcomm : P' = (P.erase r).erase l := Finset.erase_right_comm
    rw [hcomm]; omega
  -- Define convex regions `C_up` and `C_down`.
  let C_up : Set (EuclideanSpace ℝ (Fin 2)) :=
    vStrip (l 0) (r 0) ∩ aboveHalfplane a b ∩ belowHalfplane p0 x
  let H_hull : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋂ (t : Fin i1), belowHalfplane (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩)
  let C_down : Set (EuclideanSpace ℝ (Fin 2)) :=
    vStrip (l 0) (r 0) ∩ belowHalfplane a b ∩ H_hull
  have hCup_conv : Convex ℝ C_up :=
    ((convex_vStrip _ _).inter (convex_aboveHalfplane _ _)).inter (convex_belowHalfplane _ _)
  have hCup_closed : IsClosed C_up :=
    ((isClosed_vStrip _ _).inter (isClosed_aboveHalfplane _ _)).inter (isClosed_belowHalfplane _ _)
  have hH_conv : Convex ℝ H_hull := convex_iInter fun _ ↦ convex_belowHalfplane _ _
  have hH_closed : IsClosed H_hull := isClosed_iInter fun _ ↦ isClosed_belowHalfplane _ _
  have hCdown_conv : Convex ℝ C_down :=
    ((convex_vStrip _ _).inter (convex_belowHalfplane _ _)).inter hH_conv
  have hCdown_closed : IsClosed C_down :=
    ((isClosed_vStrip _ _).inter (isClosed_belowHalfplane _ _)).inter hH_closed
  -- Point subsets `P_up`, `P_down`:
  let P_up := P'.filter (fun q ↦ 0 < orient2 a b q ∧ orient2 p0 x q < 0)
  let P_down := P'.filter (fun q ↦ orient2 a b q < 0 ∧
    ∀ t : Fin i1, orient2 (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) q < 0)
  have hdisj : Disjoint P_up P_down := Finset.disjoint_left.mpr fun q h1 h2 ↦
    by linarith [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.1]
  have hcard_le : P_up.card + P_down.card + i1 + 3 ≤ P'.card := by
    let Excl : Finset (EuclideanSpace ℝ (Fin 2)) :=
      (Finset.Icc 1 (i1 - 1)).image (fun j ↦ if hj : j ≤ k then ch ⟨j, by omega⟩ else a) ∪
        {x, a, mid, b}
    have hExcl_sub : Excl ⊆ P' := by
      intro q hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
        have hj' := Finset.mem_Icc.mp hj
        simp only [show j ≤ k by omega, ↓reduceDIte]
        exact hch_inner_P' j hj'.1 (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl | rfl <;> assumption
    have hExcl_disj : Disjoint ((Finset.Icc 1 (i1 - 1)).image
        (fun j ↦ if hj : j ≤ k then ch ⟨j, by omega⟩ else a)) {x, a, mid, b} := by
      refine Finset.disjoint_left.mpr fun q h1 h2 ↦ ?_
      rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
      have hj' := Finset.mem_Icc.mp hj
      simp only [show j ≤ k by omega, ↓reduceDIte] at h2
      have hlt := hprev_lt j (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h | h | h | h
      · rw [h] at hlt; linarith
      · rw [h, orient2_self_outer] at hlt; exact lt_irrefl 0 hlt
      · rw [h] at hlt; linarith
      · rw [h, orient2_self_right] at hlt; exact lt_irrefl 0 hlt
    have hExcl_card : Excl.card = i1 + 3 := by
      rw [Finset.card_union_of_disjoint hExcl_disj]
      have hcard1 : ((Finset.Icc 1 (i1 - 1)).image
          (fun j ↦ if hj : j ≤ k then ch ⟨j, by omega⟩ else a)).card = i1 - 1 := by
        rw [Finset.card_image_of_injOn]
        · rw [Nat.card_Icc]; omega
        · intro j₁ hj₁ j₂ hj₂ hEq
          have h1 := Finset.mem_Icc.mp hj₁; have h2 := Finset.mem_Icc.mp hj₂
          simp only [show j₁ ≤ k by omega, show j₂ ≤ k by omega, ↓reduceDIte] at hEq
          have hinj := hch_mono.injective (congrArg (· 0) hEq)
          exact congrArg Fin.val hinj
      have hcard2 : ({x, a, mid, b} : Finset _).card = 4 := by
        have hxa : x ≠ a :=
          fun h ↦ by rw [h, orient2_self_outer] at hx_ab'; exact lt_irrefl 0 hx_ab'
        have hxm : x ≠ mid := fun h ↦ by rw [h] at hx_ab'; linarith
        have hxb : x ≠ b :=
          fun h ↦ by rw [h, orient2_self_right] at hx_ab'; exact lt_irrefl 0 hx_ab'
        have ham_ne : a ≠ mid := fun h ↦ ham.ne (congrArg (· 0) h)
        have hmb_ne : mid ≠ b := fun h ↦ hmb.ne (congrArg (· 0) h)
        simp [Finset.card_insert_of_notMem, hxa, hxm, hxb, ham_ne, hab_ne, hmb_ne]
      omega
    have hsub : P_up ∪ P_down ⊆ P' \ Excl := by
      intro q hq
      have hqP' : q ∈ P' := by
        rcases Finset.mem_union.mp hq with h | h <;> exact (Finset.mem_filter.mp h).1
      refine Finset.mem_sdiff.mpr ⟨hqP', fun hE ↦ ?_⟩
      rcases Finset.mem_union.mp hE with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
        have hj' := Finset.mem_Icc.mp hj
        simp only [show j ≤ k by omega, ↓reduceDIte] at hq
        rcases Finset.mem_union.mp hq with h | h
        · linarith [(Finset.mem_filter.mp h).2.1, hprev_lt j (by omega)]
        · have hlt := (Finset.mem_filter.mp h).2.2 ⟨j - 1, by omega⟩
          have e1 : (⟨j - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨j, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [e1, orient2_self_right] at hlt; exact lt_irrefl 0 hlt
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl | rfl
        · rcases Finset.mem_union.mp hq with h | h
          · have := (Finset.mem_filter.mp h).2.2; rw [orient2_self_right] at this
            exact lt_irrefl 0 this
          · linarith [(Finset.mem_filter.mp h).2.1]
        · rcases Finset.mem_union.mp hq with h | h
          · have := (Finset.mem_filter.mp h).2.1; rw [orient2_self_outer] at this
            exact lt_irrefl 0 this
          · have := (Finset.mem_filter.mp h).2.1; rw [orient2_self_outer] at this
            exact lt_irrefl 0 this
        · rcases Finset.mem_union.mp hq with h | h
          · linarith [(Finset.mem_filter.mp h).2.1]
          · linarith [(Finset.mem_filter.mp h).2.1]
        · rcases Finset.mem_union.mp hq with h | h
          · have := (Finset.mem_filter.mp h).2.1; rw [orient2_self_right] at this
            exact lt_irrefl 0 this
          · have := (Finset.mem_filter.mp h).2.1; rw [orient2_self_right] at this
            exact lt_irrefl 0 this
    have hsd : (P' \ Excl).card + Excl.card = P'.card :=
      Finset.card_sdiff_add_card_eq_card hExcl_sub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle; omega
  have hPup_int : (P_up : Set _) ⊆ interior C_up := by
    intro q hq; obtain ⟨hqP', hqab, hqp0x⟩ := Finset.mem_filter.mp hq
    let U := {w : EuclideanSpace ℝ (Fin 2) | l 0 < w 0} ∩ {w | w 0 < r 0} ∩
      {w | lineFunc a b a < lineFunc a b w} ∩ {w | lineFunc p0 x w < lineFunc p0 x p0}
    have hUo : IsOpen U :=
      (((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
        (isOpen_lt continuous_const (lineFunc a b).continuous_of_finiteDimensional)).inter
        (isOpen_lt (lineFunc p0 x).continuous_of_finiteDimensional continuous_const)
    refine mem_interior.mpr ⟨U, fun w hw ↦ ?_, hUo,
      ⟨⟨⟨(hq_lr q hqP').1, (hq_lr q hqP').2⟩, ?_⟩, ?_⟩⟩
    · rcases hw with ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩
      refine ⟨⟨⟨le_of_lt w1, le_of_lt w2⟩, ?_⟩, ?_⟩
      · rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w3]
      · rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w4]
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hqab; linarith
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hqp0x; linarith
  have hPdown_int : (P_down : Set _) ⊆ interior C_down := by
    intro q hq; obtain ⟨hqP', hqab, hqhull⟩ := Finset.mem_filter.mp hq
    let U := {w : EuclideanSpace ℝ (Fin 2) | l 0 < w 0} ∩ {w | w 0 < r 0} ∩
      {w | lineFunc a b w < lineFunc a b a} ∩
      ⋂ (t : Fin i1), {w | lineFunc (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) w <
        lineFunc (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) (ch ⟨t.1, by omega⟩)}
    have hUo : IsOpen U :=
      (((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).inter
        (isOpen_lt (lineFunc a b).continuous_of_finiteDimensional continuous_const)).inter
        (isOpen_iInter_of_finite fun t ↦
          isOpen_lt (lineFunc _ _).continuous_of_finiteDimensional continuous_const)
    refine mem_interior.mpr ⟨U, fun w hw ↦ ?_, hUo,
      ⟨⟨⟨(hq_lr q hqP').1, (hq_lr q hqP').2⟩, ?_⟩, Set.mem_iInter.mpr fun t ↦ ?_⟩⟩
    · rcases hw with ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩
      refine ⟨⟨⟨le_of_lt w1, le_of_lt w2⟩, ?_⟩, Set.mem_iInter.mpr fun t ↦ ?_⟩
      · rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp w3]
      · have wt := Set.mem_iInter.mp w4 t
        rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub]; linarith [Set.mem_ofPred_eq.mp wt]
    · rw [Set.mem_ofPred_eq]; rw [orient2_eq_lineFunc_sub] at hqab; linarith
    · rw [Set.mem_ofPred_eq]; have ht := hqhull t; rw [orient2_eq_lineFunc_sub] at ht; linarith
  have hx_fr_up : x ∈ frontier C_up :=
    mem_frontier_of_closed_le hCup_closed (L := lineFunc p0 x) (c := lineFunc p0 x p0)
      ⟨⟨⟨(hq_lr x hx_P').1.le, (hq_lr x hx_P').2.le⟩, hx_ab.le⟩,
        by rw [mem_belowHalfplane_iff, orient2_self_right]⟩
      (fun z hz ↦ by
        have h := hz.2; rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      (by have h := orient2_self_right p0 x; rw [orient2_eq_lineFunc_sub] at h; linarith)
      (exists_lineFunc_pos hp0x_ne)
  have ha_fr_up : a ∈ frontier C_up :=
    mem_frontier_of_closed_ge hCup_closed (L := lineFunc a b) (c := lineFunc a b a)
      ⟨⟨⟨hla.le, (hab.trans hbr).le⟩, by rw [mem_aboveHalfplane_iff, orient2_self_outer]⟩,
        ha_bel_edge.le⟩
      (fun z hz ↦ by
        have h := hz.1.2; rw [mem_aboveHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      rfl (exists_lineFunc_pos hab_ne)
  have hb_fr_down : b ∈ frontier C_down :=
    mem_frontier_of_closed_le hCdown_closed (L := lineFunc a b) (c := lineFunc a b a)
      ⟨⟨⟨(hla.trans hab).le, hbr.le⟩, by rw [mem_belowHalfplane_iff, orient2_self_right]⟩,
        Set.mem_iInter.mpr fun t ↦ hch_below ⟨t.1, by omega⟩ b (hP'_sub hbP')⟩
      (fun z hz ↦ by
        have h := hz.1.2; rw [mem_belowHalfplane_iff, orient2_eq_lineFunc_sub] at h
        exact Set.mem_ofPred_eq.mpr (by linarith))
      (by have h := orient2_self_right a b; rw [orient2_eq_lineFunc_sub] at h; linarith)
      (exists_lineFunc_pos hab_ne)
  have hr_fr_down : r ∈ frontier C_down :=
    mem_frontier_of_closed_le hCdown_closed (L := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
      (c := r 0)
      ⟨⟨⟨(hla.trans (hab.trans hbr)).le, le_rfl⟩, hr_lt.le⟩,
        Set.mem_iInter.mpr fun t ↦ hch_below ⟨t.1, by omega⟩ r hrP⟩
      (fun z hz ↦ Set.mem_ofPred_eq.mpr hz.1.1.2) rfl ⟨mkPt 1 0, by simp⟩
  obtain ⟨δ_up, hup_nc, hup_sp, hup_s, hup_e, hup_cl, hup_rel⟩ :=
    convex_lemma_general hCup_conv P_up hPup_int hx_fr_up ha_fr_up
      (fun h ↦ by rw [h, orient2_self_outer] at hx_ab'; exact lt_irrefl 0 hx_ab')
  obtain ⟨δ_dn, hdn_nc, hdn_sp, hdn_s, hdn_e, hdn_cl, hdn_rel⟩ :=
    convex_lemma_general hCdown_conv P_down hPdown_int hb_fr_down hr_fr_down
      (fun h ↦ hbr.ne (congrArg (· 0) h))
  have hup_sub : δ_up.pointSet ⊆ C_up := hCup_closed.closure_eq ▸ hup_cl
  have hdn_sub : δ_dn.pointSet ⊆ C_down := hCdown_closed.closure_eq ▸ hdn_cl
  have hup_ri := relInterior_subset_interior_union_openSegment hup_s hup_e hup_rel
  have hdn_ri := relInterior_subset_interior_union_openSegment hdn_s hdn_e hdn_rel
  -- Prefix path `δ_l : PolygonalPath (i1 - 1)` + edge `(p0, x)`:
  let δl := hullPrefixPath ch (i1 - 1) (by omega)
  let δpx := PolygonalPath.edgePath p0 x
  let δab := PolygonalPath.edgePath a b
  have hδl_nc : δl.IsNoncrossing := isNoncrossing_hullPrefixPath hch_mono (i1 - 1) (by omega)
  have hδl_lt_ab : ∀ z ∈ δl.pointSet, orient2 a b z < 0 := by
    intro z hz
    rcases pointSet_hullPrefixPath_subset ch (i1 - 1) (by omega) z hz with rfl | ⟨j, hseg⟩
    · exact hch0.symm ▸ hl_lt
    · rcases hseg with ⟨s, t, hs, ht, hst, rfl⟩
      have h1 : lineFunc a b (ch ⟨j.1, by omega⟩) < lineFunc a b a := by
        have h := hprev_lt j.1 (by omega); rw [orient2_eq_lineFunc_sub] at h; linarith
      have h2 : lineFunc a b (ch ⟨j.1 + 1, by omega⟩) < lineFunc a b a := by
        have h := hprev_lt (j.1 + 1) (by omega); rw [orient2_eq_lineFunc_sub] at h; linarith
      rw [orient2_eq_lineFunc_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rcases eq_or_lt_of_le hs with rfl | hs'
      · have ht1 : t = 1 := by linarith
        subst ht1; linarith
      · have hcomb := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hs')
          (mul_le_mul_of_nonneg_left h2.le ht)
        linarith [show s * lineFunc a b a + t * lineFunc a b a = lineFunc a b a by
          linear_combination lineFunc a b a * hst]
  have hδl_x_le : ∀ z ∈ δl.pointSet, z 0 ≤ p0 0 := by
    intro z hz
    rcases pointSet_hullPrefixPath_subset ch (i1 - 1) (by omega) z hz with rfl | ⟨j, hseg⟩
    · exact hch_mono.monotone (show (0 : Fin (k + 1)) ≤ ⟨i1 - 1, by omega⟩ from by
        rw [Fin.le_def]; simp)
    · exact (x_bounds_of_mem_segment (hch_mono (Fin.mk_lt_mk.mpr (by omega))).le hseg).2.trans
        (hch_mono.monotone (Fin.mk_le_mk.mpr (by omega)))
  have hl_px_inter : δl.pointSet ∩ δpx.pointSet ⊆ {p0} := by
    rw [PolygonalPath.pointSet_edgePath]
    intro z ⟨hzl, hzpx⟩
    have hx_le : z 0 ≤ p0 0 := hδl_x_le z hzl
    have hx_ge : p0 0 ≤ z 0 := (x_bounds_of_mem_segment hp0_lt_x.le hzpx).1
    have hzx : z 0 = p0 0 := le_antisymm hx_le hx_ge
    rcases hzpx with ⟨s, t, hs, ht, hst, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hzx
    have ht0 : t = 0 := by
      have hmul : t * (x 0 - p0 0) = 0 := by linear_combination hzx - p0 0 * hst
      exact (mul_eq_zero.mp hmul).resolve_right (sub_pos.mpr hp0_lt_x).ne'
    have hs1 : s = 1 := by linarith
    simp [hs1, ht0]
  let δ1 := δl.concat δpx
  have h1_join : δl.endPt = δpx.startPt := by
    rw [hullPrefixPath_endPt, PolygonalPath.edgePath_startPt]
  have hδ1_nc : δ1.IsNoncrossing := hδl_nc.concat (PolygonalPath.isNoncrossing_edgePath_iff.mpr
    hp0x_ne) h1_join (by rw [hullPrefixPath_endPt]; exact hl_px_inter)
  -- `δ_up.relInterior` has STRICT `0 < orient2 a b z` AND `orient2 p0 x z < 0`!
  have hup_ri_strict : ∀ z ∈ δ_up.relInterior, 0 < orient2 a b z ∧ orient2 p0 x z < 0 := by
    intro z hz
    rcases hup_ri hz with hint | hop
    · exact ⟨interior_aboveHalfplane_pos hab_ne
          (interior_mono (fun w (hw : w ∈ C_up) ↦ hw.1.2) hint),
        interior_belowHalfplane_neg hp0x_ne
          (interior_mono (fun w (hw : w ∈ C_up) ↦ hw.2) hint)⟩
    · exact ⟨orient2_pos_of_mem_openSegment (orient2_self_outer a b).ge hx_ab
          (openSegment_symm ℝ x a ▸ hop),
        orient2_neg_of_mem_openSegment (orient2_self_right p0 x).le ha_bel_edge hop⟩
  have h1_up_inter : δ1.pointSet ∩ δ_up.pointSet ⊆ {x} := by
    rw [PolygonalPath.pointSet_concat _ _ h1_join, PolygonalPath.pointSet_edgePath]
    intro z ⟨hz1, hzup⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hza : z ≠ a := fun h ↦ by
      rw [h] at hz1
      rcases hz1 with hzl | hzpx
      · have := hδl_lt_ab a hzl; rw [orient2_self_outer] at this; exact lt_irrefl 0 this
      · linarith [orient2_eq_zero_of_mem_segment (orient2_self_outer _ _)
          (orient2_self_right _ _) hzpx]
    have hst := hup_ri_strict z ((PolygonalPath.mem_relInterior_iff _ _).mpr
      ⟨hzup, hup_s.symm ▸ hne, hup_e.symm ▸ hza⟩)
    rcases hz1 with hzl | hzpx
    · linarith [hδl_lt_ab z hzl, hst.1]
    · linarith [orient2_eq_zero_of_mem_segment (orient2_self_outer _ _)
        (orient2_self_right _ _) hzpx, hst.2]
  let δ2 := δ1.concat δ_up
  have h2_join : δ1.endPt = δ_up.startPt := by
    rw [PolygonalPath.concat_endPt _ _ h1_join, PolygonalPath.edgePath_endPt, hup_s]
  have hδ2_nc : δ2.IsNoncrossing := hδ1_nc.concat hup_nc h2_join (by
    rw [PolygonalPath.concat_endPt _ _ h1_join, PolygonalPath.edgePath_endPt]; exact h1_up_inter)
  have h2_ab_inter : δ2.pointSet ∩ δab.pointSet ⊆ {a} := by
    rw [PolygonalPath.pointSet_concat _ _ h2_join, PolygonalPath.pointSet_concat _ _ h1_join,
      PolygonalPath.pointSet_edgePath, PolygonalPath.pointSet_edgePath]
    intro z ⟨hz2, hzab⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hz_ab0 := orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _)
      hzab
    rcases hz2 with (hzl | hzpx) | hzup
    · linarith [hδl_lt_ab z hzl]
    · linarith [orient2_eq_zero_of_mem_segment (orient2_self_outer _ _)
        (orient2_self_right _ _) hzpx, hseg_ab_neg_p0x z hzab]
    · have hzx : z ≠ x := fun h ↦ by linarith [h ▸ hz_ab0]
      linarith [(hup_ri_strict z ((PolygonalPath.mem_relInterior_iff _ _).mpr
        ⟨hzup, hup_s.symm ▸ hzx, hup_e.symm ▸ hne⟩)).1]
  let δ3 := δ2.concat δab
  have h3_join : δ2.endPt = δab.startPt := by
    rw [PolygonalPath.concat_endPt _ _ h2_join, hup_e, PolygonalPath.edgePath_startPt]
  have hδ3_nc : δ3.IsNoncrossing := hδ2_nc.concat (PolygonalPath.isNoncrossing_edgePath_iff.mpr
    hab_ne) h3_join (by rw [PolygonalPath.concat_endPt _ _ h2_join, hup_e]; exact h2_ab_inter)
  -- `δ_dn.relInterior` has STRICT `orient2 a b z < 0` AND `∀ t : Fin i1, orient2 (ch t) (ch (t+1))
  -- z < 0`!
  have hdn_ri_strict : ∀ z ∈ δ_dn.relInterior, orient2 a b z < 0 ∧
      ∀ t : Fin i1, orient2 (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) z < 0 := by
    intro z hz
    rcases hdn_ri hz with hint | hop
    · refine ⟨interior_belowHalfplane_neg hab_ne
          (interior_mono (fun w (hw : w ∈ C_down) ↦ hw.1.2) hint),
        fun t ↦ interior_belowHalfplane_neg
          (fun h ↦ (hch_mono (Fin.mk_lt_mk.mpr (by omega : t.1 < t.1 + 1))).ne (congrArg (· 0) h))
          (interior_mono (fun w (hw : w ∈ C_down) ↦ Set.mem_iInter.mp hw.2 t) hint)⟩
    · refine ⟨orient2_neg_of_mem_openSegment (orient2_self_right a b).le hr_lt hop, fun t ↦ ?_⟩
      have hb_le : orient2 (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) b ≤ 0 :=
        hch_below ⟨t.1, by omega⟩ b (hP'_sub hbP')
      have hr_neg : orient2 (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) r < 0 := by
        have h := cap_orient2_neg_right hch_cap t.1 k (by omega) le_rfl
        have hk_eq : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
        rwa [hk_eq, hchlast] at h
      exact orient2_neg_of_mem_openSegment hb_le hr_neg hop
  have h3_dn_inter : δ3.pointSet ∩ δ_dn.pointSet ⊆ {b} := by
    rw [PolygonalPath.pointSet_concat _ _ h3_join, PolygonalPath.pointSet_concat _ _ h2_join,
      PolygonalPath.pointSet_concat _ _ h1_join, PolygonalPath.pointSet_edgePath,
      PolygonalPath.pointSet_edgePath]
    intro z ⟨hz3, hzdn⟩
    by_contra hne; rw [Set.mem_singleton_iff] at hne
    have hzr : z ≠ r := fun h ↦ by
      rw [h] at hz3
      rcases hz3 with ((hzl | hzpx) | hzup) | hzab
      · have := hδl_x_le r hzl
        have hlt : p0 0 < r 0 :=
          hchlast ▸ hch_mono (show (⟨i1 - 1, by omega⟩ : Fin (k + 1)) < Fin.last k from by
            rw [Fin.lt_def]; simp; omega)
        linarith
      · have := (x_bounds_of_mem_segment hp0_lt_x.le hzpx).2
        have hlt : x 0 < r 0 :=
          hchlast ▸ hch_mono (show (⟨i1, by omega⟩ : Fin (k + 1)) < Fin.last k from by
            rw [Fin.lt_def]; simp; omega)
        linarith
      · have hup_ab : 0 ≤ orient2 a b r := (hup_sub hzup).1.2
        linarith
      · linarith [(x_bounds_of_mem_segment hab.le hzab).2]
    have hst := hdn_ri_strict z ((PolygonalPath.mem_relInterior_iff _ _).mpr
      ⟨hzdn, hdn_s.symm ▸ hne, hdn_e.symm ▸ hzr⟩)
    rcases hz3 with ((hzl | hzpx) | hzup) | hzab
    · rcases pointSet_hullPrefixPath_subset ch (i1 - 1) (by omega) z hzl with rfl | ⟨j, hseg⟩
      · have h0 := hst.2 ⟨0, by omega⟩
        rw [show ch ⟨0, by omega⟩ = ch 0 from rfl, orient2_self_outer] at h0
        exact lt_irrefl 0 h0
      · linarith [orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _)
          hseg, hst.2 ⟨j.1, by omega⟩]
    · have h0 := orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _)
        hzpx
      have hlt := hst.2 ⟨i1 - 1, by omega⟩
      have e1 : (⟨i1 - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨i1, by omega⟩ := Fin.ext (by simp; omega)
      rw [e1] at hlt; linarith
    · have hup_ab : 0 ≤ orient2 a b z := (hup_sub hzup).1.2
      linarith [hup_ab, hst.1]
    · linarith [orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _)
        hzab, hst.1]
  let δraw := δ3.concat δ_dn
  have hraw_join : δ3.endPt = δ_dn.startPt := by
    rw [PolygonalPath.concat_endPt _ _ h3_join, PolygonalPath.edgePath_endPt, hdn_s]
  have hraw_nc : δraw.IsNoncrossing := hδ3_nc.concat hdn_nc hraw_join (by
    rw [PolygonalPath.concat_endPt _ _ h3_join, PolygonalPath.edgePath_endPt]; exact h3_dn_inter)
  let m : ℕ := i1 + P_up.card + P_down.card + 2
  have hm_eq : i1 - 1 + 1 + (P_up.card + 1) + 1 + (P_down.card + 1) = m + 1 := by omega
  let δ : PolygonalPath (m + 1) := δraw.cast hm_eq
  refine ⟨m, δ, by omega, by omega, hraw_nc.cast hm_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PolygonalPath.covers_iff, PolygonalPath.pointSet_cast,
      PolygonalPath.pointSet_concat _ _ hraw_join, PolygonalPath.pointSet_concat _ _ h3_join,
      PolygonalPath.pointSet_concat _ _ h2_join, PolygonalPath.pointSet_concat _ _ h1_join,
      PolygonalPath.pointSet_edgePath, PolygonalPath.pointSet_edgePath]
    intro q hqP
    by_cases hql : q = l
    · subst hql
      exact Or.inl (Or.inl (Or.inl (Or.inl (by
        rw [← hch0, ← hullPrefixPath_startPt ch (i1 - 1) (by omega), PolygonalPath.startPt_eq]
        exact δl.vert_mem_pointSet 0))))
    · by_cases hqr : q = r
      · subst hqr
        exact Or.inr (by rw [← hdn_e, PolygonalPath.endPt_eq]; exact δ_dn.vert_mem_pointSet _)
      · have hqP' : q ∈ P' := Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hql, hqP⟩⟩
        rcases lt_trichotomy (orient2 a b q) 0 with hlt | h0 | hgt
        · by_cases hall : ∀ t : Fin i1,
              orient2 (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) q < 0
          · have hqdn : q ∈ P_down := Finset.mem_filter.mpr ⟨hqP', hlt, hall⟩
            exact Or.inr ((PolygonalPath.covers_iff _ _).mp hdn_sp.covers (by simp [hqdn]))
          · push Not at hall
            rcases hall with ⟨t, ht_ge⟩
            have ht_le : orient2 (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) q ≤ 0 :=
              hch_below ⟨t.1, by omega⟩ q hqP
            have ht0 : orient2 (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) q = 0 :=
              le_antisymm ht_le ht_ge
            have hbx := hch_col ⟨t.1, by omega⟩ q hqP ht0
            have hseg : q ∈ segment ℝ (ch ⟨t.1, by omega⟩) (ch ⟨t.1 + 1, by omega⟩) :=
              mem_segment_of_orient2_zero hbx.1 hbx.2
                (hch_mono (Fin.mk_lt_mk.mpr (by omega))) ht0
            by_cases ht_last : t.1 = i1 - 1
            · have e0 : (⟨t.1, by omega⟩ : Fin (k + 1)) = ⟨i1 - 1, by omega⟩ := Fin.ext ht_last
              have e1 : (⟨t.1 + 1, by omega⟩ : Fin (k + 1)) = ⟨i1, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [e0, e1] at hseg
              exact Or.inl (Or.inl (Or.inl (Or.inr hseg)))
            · refine Or.inl (Or.inl (Or.inl (Or.inl ((PolygonalPath.mem_pointSet_iff _ _).mpr
                (Or.inr ⟨⟨t.1, by omega⟩, hseg⟩)))))
        · have hb := hcol_ab q hqP' h0
          exact Or.inl (Or.inr (mem_segment_of_orient2_zero hb.1 hb.2 hab h0))
        · have hle : orient2 p0 x q ≤ 0 := by
            have h := hch_below ⟨i1 - 1, by omega⟩ q hqP
            have e0 : ch (⟨i1 - 1, by omega⟩ : Fin k).castSucc = p0 := rfl
            have e1 : ch (⟨i1 - 1, by omega⟩ : Fin k).succ = x := by
              congr 1; exact Fin.ext (by simp; omega)
            rwa [e0, e1] at h
          rcases eq_or_lt_of_le hle with hpx0 | hpx_lt
          · have hbx := hch_col ⟨i1 - 1, by omega⟩ q hqP (by
              have e0 : ch (⟨i1 - 1, by omega⟩ : Fin k).castSucc = p0 := rfl
              have e1 : ch (⟨i1 - 1, by omega⟩ : Fin k).succ = x := by
                congr 1; exact Fin.ext (by simp; omega)
              rwa [e0, e1])
            have e0 : ch (⟨i1 - 1, by omega⟩ : Fin k).castSucc = p0 := rfl
            have e1 : ch (⟨i1 - 1, by omega⟩ : Fin k).succ = x := by
              congr 1; exact Fin.ext (by simp; omega)
            rw [e0, e1] at hbx
            exact Or.inl (Or.inl (Or.inl (Or.inr
              (mem_segment_of_orient2_zero hbx.1 hbx.2 hp0_lt_x hpx0))))
          · have hqup : q ∈ P_up := Finset.mem_filter.mpr ⟨hqP', hgt, hpx_lt⟩
            exact Or.inl (Or.inl (Or.inr
              ((PolygonalPath.covers_iff _ _).mp hup_sp.covers (by simp [hqup]))))
  · rw [PolygonalPath.cast_startPt, PolygonalPath.concat_startPt, PolygonalPath.concat_startPt,
      PolygonalPath.concat_startPt, PolygonalPath.concat_startPt, hullPrefixPath_startPt, hch0]
  · rw [PolygonalPath.cast_endPt, PolygonalPath.concat_endPt _ _ hraw_join, hdn_e]
  · rw [PolygonalPath.pointSet_cast, PolygonalPath.pointSet_concat _ _ hraw_join,
      PolygonalPath.pointSet_concat _ _ h3_join, PolygonalPath.pointSet_concat _ _ h2_join,
      PolygonalPath.pointSet_concat _ _ h1_join, PolygonalPath.pointSet_edgePath,
      PolygonalPath.pointSet_edgePath]
    refine Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_)
      (fun z hz ↦ (hup_sub hz).1.1))
      ((convex_vStrip (l 0) (r 0)).segment_subset ⟨hla.le, (hab.trans hbr).le⟩
        ⟨(hla.trans hab).le, hbr.le⟩))
      (fun z hz ↦ (hdn_sub hz).1.1)
    · intro z hz
      rcases pointSet_hullPrefixPath_subset ch (i1 - 1) (by omega) z hz with rfl | ⟨j, hseg⟩
      · exact ⟨hlmin _ (hchP _), hrmax _ (hchP _)⟩
      · exact (convex_vStrip (l 0) (r 0)).segment_subset ⟨hlmin _ (hchP _), hrmax _ (hchP _)⟩
          ⟨hlmin _ (hchP _), hrmax _ (hchP _)⟩ hseg
    · exact (convex_vStrip (l 0) (r 0)).segment_subset ⟨hlmin _ (hchP _), hrmax _ (hchP _)⟩
        ⟨hlmin _ (hchP _), hrmax _ (hchP _)⟩
  · intro i hi0 hil
    have hst_eq : δ.verts 0 = l := by
      rw [← PolygonalPath.startPt_eq, PolygonalPath.cast_startPt, PolygonalPath.concat_startPt,
        PolygonalPath.concat_startPt, PolygonalPath.concat_startPt, PolygonalPath.concat_startPt,
        hullPrefixPath_startPt, hch0]
    have hend_eq : δ.verts (Fin.last (m + 1)) = r := by
      rw [← PolygonalPath.endPt_eq, PolygonalPath.cast_endPt,
        PolygonalPath.concat_endPt _ _ hraw_join, hdn_e]
    obtain ⟨hne_l, hne_r, hmem_range⟩ :=
      cast_vert_ne_endpoints hm_eq δraw (hraw_nc.cast hm_eq) hst_eq hend_eq hi0 hil
    rw [PolygonalPath.range_verts_concat _ _ hraw_join,
      PolygonalPath.range_verts_concat _ _ h3_join,
      PolygonalPath.range_verts_concat _ _ h2_join,
      PolygonalPath.range_verts_concat _ _ h1_join,
      range_verts_hullPrefixPath, PolygonalPath.range_verts_edgePath,
      PolygonalPath.range_verts_edgePath, (PolygonalPath.isSpanning_iff _ _).mp hup_sp,
      (PolygonalPath.isSpanning_iff _ _).mp hdn_sp] at hmem_range
    have hqP' : δ.verts i ∈ P' := by
      rcases hmem_range with (((h0 | hpx) | hup) | hab') | hdn
      · rcases h0 with ⟨j, hj⟩
        by_cases hj0 : j.1 = 0
        · exact (hne_l (by rw [hj]; convert hch0 using 2; exact Fin.ext (by simp [hj0]))).elim
        · rw [hj]; exact hch_inner_P' j.1 (by omega) (by omega)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpx
        rcases hpx with h | h
        · by_cases hi1_1 : i1 = 1
          · exact (hne_l (by rw [h]; convert hch0 using 2; exact Fin.ext (by simp [hi1_1]))).elim
          · rw [h]; exact hch_inner_P' (i1 - 1) (by omega) (by omega)
        · exact h ▸ hx_P'
      · simp only [Finset.mem_coe, Finset.mem_insert] at hup
        rcases hup with h | h | h
        · exact h ▸ hx_P'
        · exact h ▸ haP'
        · exact (Finset.mem_filter.mp h).1
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hab'
        rcases hab' with h | h
        · exact h ▸ haP'
        · exact h ▸ hbP'
      · simp only [Finset.mem_coe, Finset.mem_insert] at hdn
        rcases hdn with h | h | h
        · exact h ▸ hbP'
        · exact (hne_r h).elim
        · exact (Finset.mem_filter.mp h).1
    exact ⟨subset_lineInterHull P' hqP', δ.verts i, hqP', δ.verts i, hqP', le_rfl, le_rfl⟩
  · -- Vertex `1` of `δ` is `ch ⟨1, _⟩ ∈ P'`.
    have h1 : δ.verts ⟨1, by omega⟩ = ch ⟨1, by omega⟩ := by
      rw [PolygonalPath.cast_verts]
      have hc3 := PolygonalPath.concat_verts_le δ3 δ_dn
        (Fin.cast (congrArg (· + 1) hm_eq.symm) (⟨1, by omega⟩ : Fin (m + 2))) (by simp)
      have hc2 := PolygonalPath.concat_verts_le δ2 δab ⟨1, by omega⟩ (by simp; omega)
      have hc1 := PolygonalPath.concat_verts_le δ1 δ_up ⟨1, by omega⟩ (by simp)
      have hcast1 : δraw.verts (Fin.cast (congrArg (· + 1) hm_eq.symm) ⟨1, by omega⟩) =
          δ1.verts ⟨1, by omega⟩ := by
        rw [hc3]
        convert hc2.trans hc1
        simp
      rw [hcast1]
      by_cases hi1_1 : i1 = 1
      · have hge := PolygonalPath.concat_verts_ge δl δpx h1_join ⟨1, by omega⟩ (by simp; omega)
        rw [hge]
        have e1 : (⟨1 - (i1 - 1), by omega⟩ : Fin 2) = Fin.last 1 := Fin.ext (by simp; omega)
        rw [e1, ← PolygonalPath.endPt_eq, PolygonalPath.edgePath_endPt]
        exact congrArg ch (Fin.ext hi1_1)
      · have hle := PolygonalPath.concat_verts_le δl δpx ⟨1, by omega⟩ (by simp; omega)
        rw [hle]; rfl
    rw [h1]; exact hch_inner_P' 1 le_rfl (by omega)
  · have h2 : δ.verts (Fin.last m).castSucc = δ_dn.verts (Fin.last P_down.card).castSucc := by
      rw [PolygonalPath.cast_verts]
      have hge := PolygonalPath.concat_verts_ge δ3 δ_dn hraw_join
        (Fin.cast (by omega) (Fin.last m).castSucc)
        (by simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_last]; omega)
      rw [hge]
      congr 1
      exact Fin.ext (by simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_last]; omega)
    rw [h2]
    rcases Finset.mem_insert.mp (spanning_second_and_penult hdn_nc hdn_sp hdn_s hdn_e).2 with
      h | h
    · exact h ▸ hbP'
    · exact (Finset.mem_filter.mp h).1

end CollinearSubcases

end Papers.arxiv_2303_04350
