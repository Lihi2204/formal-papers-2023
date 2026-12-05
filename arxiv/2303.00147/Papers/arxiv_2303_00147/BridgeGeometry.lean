module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PolygonGeometry
public import Papers.arxiv_2303_00147.PathRadial

import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge-Edge, Balanced Line-Split, and Visibility-Apex Geometry (Section 4.2)

Provides the algebraic and convex-geometric primitives underlying Lemma `lem:distinct-paths` and
Lemma `lem:nongen` of Eppstein (2023):

* `exists_supporting_dir_of_mem_hullVertices`: strict half-plane direction at a hull vertex.
* `exists_balanced_line_split_generalPosition` and `exists_balanced_line_split_few_collinear`:
  splitting `S.erase p` across a line `L` through `p ∈ hullVertices S` with no points of
  `S.erase p` on `L`.
* `bridgeHeight`, `bridgeCross`, and `exists_bridge_edge`: existence of the supporting bridge
  edge `(a_far, a_near, b_near, b_far)` across `L` maximizing the crossing height `bridgeHeight`.
* `exists_apex_hullVertex_seeing_segment`: finding a vertex `q ∈ hullVertices X` strictly on the
  left of a segment `u v` disjoint from `convexHull ℝ X` with
  `convexHull ℝ {u, v, q} ∩ convexHull ℝ X = {q}`.
* `pathTrace` and `isNoncrossingPathSeq_append_trace`: trace-disjoint path concatenation lemma.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Supporting Direction and Balanced Line Splits at a Hull Vertex -/

/-- For any hull vertex `p ∈ hullVertices S` of a point set with `2 ≤ S.card`, there exists a
point `b ≠ p` such that `0 < orient2D p b q` for every `q ∈ S.erase p`. -/
theorem exists_supporting_dir_of_mem_hullVertices
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ hullVertices S) (hS2 : 2 ≤ S.card) :
    ∃ b : EuclideanSpace ℝ (Fin 2), p ≠ b ∧ ∀ q ∈ S.erase p, 0 < orient2D p b q := by
  classical
  obtain ⟨f, hf⟩ := exists_strict_linear_sep_of_mem_hullVertices hp
  let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let c0 : ℝ := f e0
  let c1 : ℝ := f e1
  let b : EuclideanSpace ℝ (Fin 2) := p + !₂[-c1, c0]
  have hfor : ∀ q : EuclideanSpace ℝ (Fin 2), orient2D p b q = f p - f q := by
    intro q
    have hq_decomp : q - p = (q 0 - p 0) • e0 + (q 1 - p 1) • e1 :=
      eq_of_coord_eq (by simp [e0, e1]) (by simp [e0, e1])
    have hfq : f q - f p = c0 * (q 0 - p 0) + c1 * (q 1 - p 1) := by
      rw [← map_sub, hq_decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [c0, c1]; ring
    rw [orient2D_eq]
    have hb0 : b 0 - p 0 = -c1 := by simp [b]
    have hb1 : b 1 - p 1 = c0 := by simp [b]
    rw [hb0, hb1]; linarith
  have hpos : ∀ q ∈ S.erase p, 0 < orient2D p b q := by
    intro q hq
    obtain ⟨hne, hqS⟩ := Finset.mem_erase.mp hq
    rw [hfor q]; linarith [hf q hqS hne]
  have hne_er : (S.erase p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_hullVertices_iff.mp hp).1]; omega
  obtain ⟨q₀, hq₀⟩ := hne_er
  have hpb : p ≠ b := fun h ↦ by
    have h0 := hpos q₀ hq₀
    rw [← h, orient2D_self_left] at h0; exact lt_irrefl 0 h0
  exact ⟨b, hpb, hpos⟩

/-- Exact determinant identity connecting `orient2D u v w` with
`(cutFunc, orient2D)` coordinates. -/
theorem orient2D_mul_norm_sq_eq_cutFunc_det (p b : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (u v w : EuclideanSpace ℝ (Fin 2)) :
    ((b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2) * orient2D u v w =
      (cutFunc p b p s v - cutFunc p b p s u) * (orient2D p b w - orient2D p b u) -
      (orient2D p b v - orient2D p b u) * (cutFunc p b p s w - cutFunc p b p s u) := by
  rw [cutFunc_eq, cutFunc_eq, cutFunc_eq, lineProj_eq, lineProj_eq, lineProj_eq, lineProj_eq]
  rw [orient2D_eq, orient2D_eq, orient2D_eq, orient2D_eq]
  ring

/-- Helper: given a finite set `T` in the upper half-plane `0 < orient2D p b` and a threshold
slope `s`, `cutFunc p b p s u < 0 ↔ raySlope p b p u < s` and
`0 < cutFunc p b p s u ↔ s < raySlope p b p u`. -/
theorem cutFunc_sign_iff_raySlope {p b u : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hu : 0 < orient2D p b u) :
    (cutFunc p b p s u < 0 ↔ raySlope p b p u < s) ∧
    (0 < cutFunc p b p s u ↔ s < raySlope p b p u) := by
  have hmul : cutFunc p b p s u = orient2D p b u * (raySlope p b p u - s) := by
    rw [cutFunc_eq, raySlope_eq]; field_simp [hu.ne']
  rw [hmul]
  constructor
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith

/-- Two distinct points in `0 < orient2D p b` with the same `raySlope p b p` are collinear with
`p`. -/
theorem orient2D_zero_of_raySlope_eq {p b u v : EuclideanSpace ℝ (Fin 2)} (hpb : p ≠ b)
    (hu : 0 < orient2D p b u) (hv : 0 < orient2D p b v)
    (heq : raySlope p b p u = raySlope p b p v) : orient2D p u v = 0 := by
  have hD : 0 < (b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2 := by
    by_contra hle; push Not at hle
    exact hpb (eq_of_coord_eq (by nlinarith [sq_nonneg (b 0 - p 0), sq_nonneg (b 1 - p 1)])
      (by nlinarith [sq_nonneg (b 0 - p 0), sq_nonneg (b 1 - p 1)])).symm
  have hrel := orient2D_eq_raySlope_sub (a := p) (b := b) (p := p) (u := u) (v := v)
    (orient2D_self_outer p b) hu.ne' hv.ne'
  rw [heq, sub_self, mul_zero] at hrel
  exact (mul_eq_zero.mp hrel).resolve_left hD.ne'

/-- **Balanced line split in general position** (for `lem:distinct-paths`): Given a finite set `S`
in general position (`2 ≤ S.card`) and `p ∈ hullVertices S`, there exist `b ≠ p` and `s : ℝ`
partitioning `S.erase p` into `A` (`cutFunc < 0`) and `B` (`0 < cutFunc`) with
`A.card = (S.card - 1) / 2` and `B.card = S.card - 1 - (S.card - 1) / 2`. -/
theorem exists_balanced_line_split_generalPosition
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS2 : 2 ≤ S.card)
    (hgp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → orient2D a b c ≠ 0)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ hullVertices S) :
    ∃ (b : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (A B : Finset (EuclideanSpace ℝ (Fin 2))),
      p ≠ b ∧ (∀ q ∈ S.erase p, 0 < orient2D p b q) ∧
      A ∪ B = S.erase p ∧ Disjoint A B ∧
      A.card = (S.card - 1) / 2 ∧ B.card = S.card - 1 - (S.card - 1) / 2 ∧
      (∀ u ∈ A, cutFunc p b p s u < 0) ∧ (∀ v ∈ B, 0 < cutFunc p b p s v) := by
  classical
  obtain ⟨b, hpb, hpos⟩ := exists_supporting_dir_of_mem_hullVertices hp hS2
  let T := S.erase p
  have hT_card : T.card = S.card - 1 := Finset.card_erase_of_mem (mem_hullVertices_iff.mp hp).1
  have hpS : p ∈ S := (mem_hullVertices_iff.mp hp).1
  have hinj : Set.InjOn (raySlope p b p) (T : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro u hu v hv heq
    by_contra huv
    have hu' := Finset.mem_erase.mp (Finset.mem_coe.mp hu)
    have hv' := Finset.mem_erase.mp (Finset.mem_coe.mp hv)
    exact hgp p hpS u hu'.2 v hv'.2 hu'.1.symm huv hv'.1.symm
      (orient2D_zero_of_raySlope_eq hpb (hpos u (Finset.mem_coe.mp hu))
        (hpos v (Finset.mem_coe.mp hv)) heq)
  let sl : Finset ℝ := T.image (raySlope p b p)
  have hsl_card : sl.card = T.card := Finset.card_image_of_injOn hinj
  let sorted : List ℝ := sl.sort (· ≤ ·)
  have hsorted_len : sorted.length = T.card := by
    rw [Finset.length_sort, hsl_card]
  have hsorted_lt : ∀ (i j : ℕ) (hi : i < sorted.length) (hj : j < sorted.length),
      i < j → sorted[i] < sorted[j] := by
    intro i j hi hj hij
    have hle : sorted[i] ≤ sorted[j] :=
      List.pairwise_iff_getElem.mp (Finset.pairwise_sort sl (· ≤ ·)) i j hi hj hij
    have hne : sorted[i] ≠ sorted[j] := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp h; omega
    exact lt_of_le_of_ne hle hne
  let k := (S.card - 1) / 2
  have hk_lt : k < sorted.length := by rw [hsorted_len, hT_card]; omega
  -- Choose `s` strictly between `sorted[k - 1]` and `sorted[k]` (or `sorted[0] - 1` if `k = 0`).
  let s : ℝ := if hk0 : k = 0 then sorted[0]'(by omega) - 1
    else (sorted[k - 1]'(by omega) + sorted[k]'hk_lt) / 2
  let A := T.filter (fun u ↦ raySlope p b p u < s)
  let B := T.filter (fun u ↦ s < raySlope p b p u)
  have hno_eq : ∀ u ∈ T, raySlope p b p u ≠ s := by
    intro u hu heq
    have hmem : raySlope p b p u ∈ sorted :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ hu)
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem
    rw [heq] at hi_eq
    dsimp only [s] at hi_eq
    split_ifs at hi_eq with hk0
    · by_cases hi0 : i = 0
      · subst hi0; linarith
      · linarith [hsorted_lt 0 i (by omega) hi (by omega)]
    · by_cases hilt : i < k
      · rcases eq_or_lt_of_le (show i ≤ k - 1 by omega) with rfl | hlt'
        · linarith [hsorted_lt (k - 1) k (by omega) hk_lt (by omega)]
        · linarith [hsorted_lt i (k - 1) hi (by omega) hlt',
            hsorted_lt (k - 1) k (by omega) hk_lt (by omega)]
      · rcases eq_or_lt_of_le (show k ≤ i by omega) with rfl | hlt'
        · linarith [hsorted_lt (k - 1) k (by omega) hk_lt (by omega)]
        · linarith [hsorted_lt k i hk_lt hi hlt',
            hsorted_lt (k - 1) k (by omega) hk_lt (by omega)]
  have hAB_un : A ∪ B = T := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter, A, B]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hu
      rcases lt_or_gt_of_ne (hno_eq u hu) with hlt | hgt
      · exact Or.inl ⟨hu, hlt⟩
      · exact Or.inr ⟨hu, hgt⟩
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hA_card : A.card = k := by
    have himg : A.image (raySlope p b p) = (sorted.take k).toFinset := by
      ext r; simp only [Finset.mem_image, Finset.mem_filter, A, List.mem_toFinset]
      constructor
      · rintro ⟨u, ⟨huT, hlt⟩, rfl⟩
        have hmem : raySlope p b p u ∈ sorted :=
          (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ huT)
        obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem
        have hik : i < k := by
          by_contra hge; push Not at hge
          dsimp only [s] at hlt
          split_ifs at hlt with hk0
          · rcases eq_or_lt_of_le (show 0 ≤ i by omega) with rfl | h0
            · linarith
            · linarith [hsorted_lt 0 i (by omega) hi h0]
          · rcases eq_or_lt_of_le hge with rfl | hgt
            · linarith [hsorted_lt (k - 1) k (by omega) hk_lt (by omega)]
            · linarith [hsorted_lt (k - 1) k (by omega) hk_lt (by omega),
                hsorted_lt k i hk_lt hi hgt]
        rw [← hi_eq]
        exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by rw [List.getElem_take]⟩
      · intro hr
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
        rw [List.length_take] at hi; rw [List.getElem_take]
        have hi_lt : i < sorted.length := by omega
        have hmem_sl : sorted[i]'hi_lt ∈ sl := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi_lt)
        obtain ⟨u, huT, hu_eq⟩ := Finset.mem_image.mp hmem_sl
        refine ⟨u, ⟨huT, ?_⟩, hu_eq⟩
        rw [hu_eq]; dsimp only [s]
        have hk0 : k ≠ 0 := by omega
        simp only [hk0, ↓reduceDIte]
        rcases eq_or_lt_of_le (show i ≤ k - 1 by omega) with rfl | hlt'
        · linarith [hsorted_lt (k - 1) k (by omega) hk_lt (by omega)]
        · linarith [hsorted_lt i (k - 1) hi_lt (by omega) hlt',
            hsorted_lt (k - 1) k (by omega) hk_lt (by omega)]
    have hcard1 : (A.image (raySlope p b p)).card = A.card :=
      Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    rw [← hcard1, himg, List.toFinset_card_of_nodup
      ((Finset.sort_nodup sl (· ≤ ·)).sublist (List.take_sublist k sorted)),
      List.length_take, min_eq_left (by omega)]
  have hB_card : B.card = S.card - 1 - k := by
    have := Finset.card_union_of_disjoint hAB_disj
    rw [hAB_un, hT_card, hA_card] at this; omega
  exact ⟨b, s, A, B, hpb, hpos, hAB_un, hAB_disj, hA_card, hB_card,
    fun u hu ↦ (cutFunc_sign_iff_raySlope (hpos u (by
      change u ∈ T; rw [← hAB_un]; exact Finset.mem_union_left _ hu))).1.mpr
      (Finset.mem_filter.mp hu).2,
    fun v hv ↦ (cutFunc_sign_iff_raySlope (hpos v (by
      change v ∈ T; rw [← hAB_un]; exact Finset.mem_union_right _ hv))).2.mpr
      (Finset.mem_filter.mp hv).2⟩

/-- **Balanced line split with few collinear points** (for `lem:nongen`): If at most `m` points
of `S` lie on any line (`m < S.card`, `2 ≤ S.card`) and `p ∈ hullVertices S`, there exist `b ≠ p`
and `s : ℝ` partitioning `S.erase p` into `A` (`cutFunc < 0`) and `B` (`0 < cutFunc`) with
`min A.card B.card ≥ (S.card - m) / 2`. -/
theorem exists_balanced_line_split_few_collinear
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS2 : 2 ≤ S.card) {m : ℕ}
    (hcol : ∀ a b : EuclideanSpace ℝ (Fin 2), a ≠ b →
      (S.filter (fun x ↦ orient2D a b x = 0)).card ≤ m)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ hullVertices S) :
    ∃ (b : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (A B : Finset (EuclideanSpace ℝ (Fin 2))),
      p ≠ b ∧ (∀ q ∈ S.erase p, 0 < orient2D p b q) ∧
      A ∪ B = S.erase p ∧ Disjoint A B ∧
      (S.card - m) / 2 ≤ A.card ∧ (S.card - m) / 2 ≤ B.card ∧
      (∀ u ∈ A, cutFunc p b p s u < 0) ∧ (∀ v ∈ B, 0 < cutFunc p b p s v) := by
  classical
  obtain ⟨b, hpb, hpos⟩ := exists_supporting_dir_of_mem_hullVertices hp hS2
  let T := S.erase p
  have hpS : p ∈ S := (mem_hullVertices_iff.mp hp).1
  have hT_card : T.card = S.card - 1 := Finset.card_erase_of_mem hpS
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  let sl : Finset ℝ := T.image (raySlope p b p)
  have hsl_ne : sl.Nonempty := hT_ne.image _
  -- Every single slope fiber `{u ∈ T | raySlope p b p u = r}` has cardinality `≤ m - 1`.
  have hfiber_le : ∀ r : ℝ, (T.filter (fun u ↦ raySlope p b p u = r)).card + 1 ≤ m := by
    intro r
    by_cases hne : (T.filter (fun u ↦ raySlope p b p u = r)).Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      obtain ⟨hu₀T, hu₀r⟩ := Finset.mem_filter.mp hu₀
      have hpu₀ : p ≠ u₀ := (Finset.mem_erase.mp hu₀T).1.symm
      have hsub : insert p (T.filter (fun u ↦ raySlope p b p u = r)) ⊆
          S.filter (fun x ↦ orient2D p u₀ x = 0) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with hxp | hx'
        · rw [hxp]; exact Finset.mem_filter.mpr ⟨hpS, orient2D_self_outer p u₀⟩
        · obtain ⟨hxT, hxr⟩ := Finset.mem_filter.mp hx'
          refine Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hxT, ?_⟩
          exact orient2D_zero_of_raySlope_eq hpb (hpos u₀ hu₀T) (hpos x hxT) (hu₀r.trans hxr.symm)
      have hp_not : p ∉ T.filter (fun u ↦ raySlope p b p u = r) := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have hle := (Finset.card_le_card hsub).trans (hcol p u₀ hpu₀)
      rw [Finset.card_insert_of_notMem hp_not] at hle; exact hle
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty, zero_add]
      obtain ⟨u₀, hu₀T⟩ := hT_ne
      have h2 : 2 ≤ (S.filter (fun x ↦ orient2D p u₀ x = 0)).card := by
        have hsub : ({p, u₀} : Finset _) ⊆ S.filter (fun x ↦ orient2D p u₀ x = 0) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hxp | hxu
          · rw [hxp]; exact Finset.mem_filter.mpr ⟨hpS, orient2D_self_outer p u₀⟩
          · rw [hxu]
            exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hu₀T, orient2D_self_right p u₀⟩
        exact (Finset.card_pair (Finset.mem_erase.mp hu₀T).1.symm).symm.trans_le
          (Finset.card_le_card hsub)
      have := hcol p u₀ (Finset.mem_erase.mp hu₀T).1.symm; omega
  -- Pick `s₀ ∈ sl` minimizing `s₀` among those with `|{u ∈ T | raySlope u ≤ s₀}| ≥ (S.card - 1)/2`.
  let Big := sl.filter (fun r ↦ (S.card - 1) / 2 ≤ (T.filter (fun u ↦ raySlope p b p u ≤ r)).card)
  have hBig_ne : Big.Nonempty := by
    let smax := sl.max' hsl_ne
    refine ⟨smax, Finset.mem_filter.mpr ⟨Finset.max'_mem sl hsl_ne, ?_⟩⟩
    have hall : T.filter (fun u ↦ raySlope p b p u ≤ smax) = T :=
      Finset.filter_true_of_mem fun u hu ↦ Finset.le_max' sl _ (Finset.mem_image_of_mem _ hu)
    rw [hall, hT_card]; omega
  let s₀ := Big.min' hBig_ne
  have hs₀_mem : s₀ ∈ sl := (Finset.mem_filter.mp (Finset.min'_mem Big hBig_ne)).1
  have hs₀_ge : (S.card - 1) / 2 ≤ (T.filter (fun u ↦ raySlope p b p u ≤ s₀)).card :=
    (Finset.mem_filter.mp (Finset.min'_mem Big hBig_ne)).2
  let Tlt := T.filter (fun u ↦ raySlope p b p u < s₀)
  let Teq := T.filter (fun u ↦ raySlope p b p u = s₀)
  let Tgt := T.filter (fun u ↦ s₀ < raySlope p b p u)
  have hpart : Tlt.card + Teq.card + Tgt.card = S.card - 1 := by
    have hd1 : Disjoint Tlt Teq := Finset.disjoint_left.mpr fun u h1 h2 ↦
      ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint (Tlt ∪ Teq) Tgt := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      have hgt := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · linarith [(Finset.mem_filter.mp h).2]
      · linarith [(Finset.mem_filter.mp h).2]
    have hun : (Tlt ∪ Teq) ∪ Tgt = T := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Tlt, Teq, Tgt]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hu
        rcases lt_trichotomy (raySlope p b p u) s₀ with h | h | h
        · exact Or.inl (Or.inl ⟨hu, h⟩)
        · exact Or.inl (Or.inr ⟨hu, h⟩)
        · exact Or.inr ⟨hu, h⟩
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hun, hT_card]
  have hle_eq : Tlt.card + Teq.card = (T.filter (fun u ↦ raySlope p b p u ≤ s₀)).card := by
    have hd1 : Disjoint Tlt Teq := Finset.disjoint_left.mpr fun u h1 h2 ↦
      ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hd1]; congr 1; ext u
    simp only [Finset.mem_union, Finset.mem_filter, Tlt, Teq, le_iff_lt_or_eq]; tauto
  have hTlt_le : Tlt.card ≤ (S.card - 1) / 2 := by
    by_cases hne : (sl.filter (fun r ↦ r < s₀)).Nonempty
    · let sprev := (sl.filter (fun r ↦ r < s₀)).max' hne
      have hsprev_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
      have hnotBig : sprev ∉ Big := fun h ↦
        not_le.mpr hsprev_mem.2 (Finset.min'_le Big sprev h)
      have hcard_eq : Tlt = T.filter (fun u ↦ raySlope p b p u ≤ sprev) := by
        ext u; simp only [Finset.mem_filter, Tlt]
        refine and_congr_right fun hu ↦ ⟨fun hlt ↦ Finset.le_max' _ _
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hu, hlt⟩),
          fun hle ↦ lt_of_le_of_lt hle hsprev_mem.2⟩
      rw [hcard_eq]
      by_contra hgt; push Not at hgt
      exact hnotBig (Finset.mem_filter.mpr ⟨hsprev_mem.1, hgt.le⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : Tlt = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
        have hm := Finset.mem_filter.mp hu
        have hmem_f : raySlope p b p u ∈ sl.filter (fun r ↦ r < s₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem (raySlope p b p) hm.1, hm.2⟩
        rw [hne] at hmem_f; exact Finset.notMem_empty _ hmem_f
      rw [h0, Finset.card_empty]; omega
  have hTeq_le : Teq.card + 1 ≤ m := hfiber_le s₀
  -- Choose cut just BEFORE `s₀` if `Tlt.card ≥ Tgt.card`, else just AFTER `s₀`!
  by_cases hge_side : Tgt.card ≤ Tlt.card
  · -- Cut strictly between `max {r ∈ sl | r < s₀}` (or `s₀ - 1`) and `s₀`.
    let s : ℝ := if hne : (sl.filter (fun r ↦ r < s₀)).Nonempty then
        ((sl.filter (fun r ↦ r < s₀)).max' hne + s₀) / 2
      else s₀ - 1
    have hs_lt : s < s₀ := by
      dsimp only [s]; split_ifs with hne
      · have := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2; linarith
      · linarith
    have hs_gt : ∀ u ∈ Tlt, raySlope p b p u < s := by
      intro u hu
      have hm := Finset.mem_filter.mp hu
      have hne : (sl.filter (fun r ↦ r < s₀)).Nonempty :=
        ⟨raySlope p b p u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hm.1, hm.2⟩⟩
      dsimp only [s]; simp only [hne, ↓reduceDIte]
      have hle := Finset.le_max' (sl.filter (fun r ↦ r < s₀)) _
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hm.1, hm.2⟩)
      have hlt := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      linarith
    refine ⟨b, s, Tlt, Teq ∪ Tgt, hpb, hpos, ?_, ?_, by omega, ?_, ?_, ?_⟩
    · ext u; simp only [Finset.mem_union, Finset.mem_filter, Tlt, Teq, Tgt]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu
        rcases lt_trichotomy (raySlope p b p u) s₀ with h | h | h
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr (Or.inl ⟨hu, h⟩)
        · exact Or.inr (Or.inr ⟨hu, h⟩)
    · exact Finset.disjoint_left.mpr fun u h1 h2 ↦ by
        have hlt := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with h | h <;> linarith [(Finset.mem_filter.mp h).2]
    · have hd : Disjoint Teq Tgt := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      rw [Finset.card_union_of_disjoint hd]; omega
    · intro u hu
      exact (cutFunc_sign_iff_raySlope (hpos u (Finset.mem_filter.mp hu).1)).1.mpr (hs_gt u hu)
    · intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · exact (cutFunc_sign_iff_raySlope (hpos v (Finset.mem_filter.mp h).1)).2.mpr
          (by rw [(Finset.mem_filter.mp h).2]; exact hs_lt)
      · exact (cutFunc_sign_iff_raySlope (hpos v (Finset.mem_filter.mp h).1)).2.mpr
          (lt_trans hs_lt (Finset.mem_filter.mp h).2)
  · -- Cut strictly between `s₀` and `min {r ∈ sl | s₀ < r}` (or `s₀ + 1`).
    let s : ℝ := if hne : (sl.filter (fun r ↦ s₀ < r)).Nonempty then
        (s₀ + (sl.filter (fun r ↦ s₀ < r)).min' hne) / 2
      else s₀ + 1
    have hs_gt : s₀ < s := by
      dsimp only [s]; split_ifs with hne
      · have := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2; linarith
      · linarith
    have hs_lt : ∀ v ∈ Tgt, s < raySlope p b p v := by
      intro v hv
      have hm := Finset.mem_filter.mp hv
      have hne : (sl.filter (fun r ↦ s₀ < r)).Nonempty :=
        ⟨raySlope p b p v, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hm.1, hm.2⟩⟩
      dsimp only [s]; simp only [hne, ↓reduceDIte]
      have hle := Finset.min'_le (sl.filter (fun r ↦ s₀ < r)) _
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hm.1, hm.2⟩)
      have hgt := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      linarith
    refine ⟨b, s, Tlt ∪ Teq, Tgt, hpb, hpos, ?_, ?_, ?_, by omega, ?_, ?_⟩
    · ext u; simp only [Finset.mem_union, Finset.mem_filter, Tlt, Teq, Tgt]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hu
        rcases lt_trichotomy (raySlope p b p u) s₀ with h | h | h
        · exact Or.inl (Or.inl ⟨hu, h⟩)
        · exact Or.inl (Or.inr ⟨hu, h⟩)
        · exact Or.inr ⟨hu, h⟩
    · exact Finset.disjoint_left.mpr fun u h1 h2 ↦ by
        have hgt := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h <;> linarith [(Finset.mem_filter.mp h).2]
    · have hd : Disjoint Tlt Teq := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      rw [Finset.card_union_of_disjoint hd]; omega
    · intro u hu
      rcases Finset.mem_union.mp hu with h | h
      · exact (cutFunc_sign_iff_raySlope (hpos u (Finset.mem_filter.mp h).1)).1.mpr
          (lt_trans (Finset.mem_filter.mp h).2 hs_gt)
      · exact (cutFunc_sign_iff_raySlope (hpos u (Finset.mem_filter.mp h).1)).1.mpr
          (by rw [(Finset.mem_filter.mp h).2]; exact hs_gt)
    · intro v hv
      exact (cutFunc_sign_iff_raySlope (hpos v (Finset.mem_filter.mp hv).1)).2.mpr (hs_lt v hv)

/-! ### 2. Crossing-Height Maximizer and Supporting Bridge Edge -/

/-- Crossing height of the segment `u v` along the separating line `cutFunc p b p s = 0`. -/
noncomputable def bridgeHeight (p b : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (cutFunc p b p s v * orient2D p b u - cutFunc p b p s u * orient2D p b v) /
    (cutFunc p b p s v - cutFunc p b p s u)

/-- Formula for `bridgeHeight`. -/
theorem bridgeHeight_eq (p b : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    bridgeHeight p b s u v =
      (cutFunc p b p s v * orient2D p b u - cutFunc p b p s u * orient2D p b v) /
        (cutFunc p b p s v - cutFunc p b p s u) := by
  unfold bridgeHeight; rfl

/-- The intersection point of segment `u v` with the separating line `cutFunc p b p s = 0`. -/
noncomputable def bridgeCross (p b : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (cutFunc p b p s v / (cutFunc p b p s v - cutFunc p b p s u)) • u +
  ((-cutFunc p b p s u) / (cutFunc p b p s v - cutFunc p b p s u)) • v

/-- Properties of `bridgeCross`: it lies in `openSegment ℝ u v`, has `cutFunc = 0`, and has
`orient2D p b = bridgeHeight`. -/
theorem bridgeCross_props {p b u v : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hu : cutFunc p b p s u < 0) (hv : 0 < cutFunc p b p s v) :
    bridgeCross p b s u v ∈ openSegment ℝ u v ∧
    cutFunc p b p s (bridgeCross p b s u v) = 0 ∧
    orient2D p b (bridgeCross p b s u v) = bridgeHeight p b s u v := by
  have hden : 0 < cutFunc p b p s v - cutFunc p b p s u := by linarith
  have hsum : cutFunc p b p s v / (cutFunc p b p s v - cutFunc p b p s u) +
      (-cutFunc p b p s u) / (cutFunc p b p s v - cutFunc p b p s u) = 1 := by
    field_simp [hden.ne']; ring
  refine ⟨⟨_, _, div_pos hv hden, div_pos (by linarith) hden, hsum, rfl⟩, ?_, ?_⟩
  · unfold bridgeCross
    rw [cutFunc_combo p b p s u v hsum]
    field_simp [hden.ne']; ring
  · unfold bridgeCross bridgeHeight
    rw [orient2D_combo p b u v hsum]
    field_simp [hden.ne']; ring

/-- Exact identity relating `bridgeHeight w v - bridgeHeight u v` to `orient2D u v w`. -/
theorem bridgeHeight_sub_left {p b u v w : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hu : cutFunc p b p s u < 0) (hv : 0 < cutFunc p b p s v) (hw : cutFunc p b p s w < 0) :
    (cutFunc p b p s v - cutFunc p b p s w) * (cutFunc p b p s v - cutFunc p b p s u) *
      (bridgeHeight p b s w v - bridgeHeight p b s u v) =
    cutFunc p b p s v * ((b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2) * orient2D u v w := by
  have hd1 : cutFunc p b p s v - cutFunc p b p s w ≠ 0 := by linarith
  have hd2 : cutFunc p b p s v - cutFunc p b p s u ≠ 0 := by linarith
  conv_rhs => rw [mul_assoc, orient2D_mul_norm_sq_eq_cutFunc_det p b s u v w]
  unfold bridgeHeight; field_simp [hd1, hd2]; ring

/-- Exact identity relating `bridgeHeight u w - bridgeHeight u v` to `orient2D u v w`. -/
theorem bridgeHeight_sub_right {p b u v w : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hu : cutFunc p b p s u < 0) (hv : 0 < cutFunc p b p s v) (hw : 0 < cutFunc p b p s w) :
    (cutFunc p b p s w - cutFunc p b p s u) * (cutFunc p b p s v - cutFunc p b p s u) *
      (bridgeHeight p b s u w - bridgeHeight p b s u v) =
    (-cutFunc p b p s u) * ((b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2) * orient2D u v w := by
  have hd1 : cutFunc p b p s w - cutFunc p b p s u ≠ 0 := by linarith
  have hd2 : cutFunc p b p s v - cutFunc p b p s u ≠ 0 := by linarith
  conv_rhs => rw [mul_assoc, orient2D_mul_norm_sq_eq_cutFunc_det p b s u v w]
  unfold bridgeHeight; field_simp [hd1, hd2]; ring

/-- `orient2D u v p < 0` whenever `cutFunc u < 0 < cutFunc v` and `0 < orient2D p b u, v`. -/
theorem orient2D_bridge_p_neg {p b u v : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hpb : p ≠ b)
    (huy : 0 < orient2D p b u) (hvy : 0 < orient2D p b v)
    (huc : cutFunc p b p s u < 0) (hvc : 0 < cutFunc p b p s v) :
    orient2D u v p < 0 := by
  have hD : 0 < (b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2 := by
    by_contra hle; push Not at hle
    exact hpb (eq_of_coord_eq (by nlinarith [sq_nonneg (b 0 - p 0), sq_nonneg (b 1 - p 1)])
      (by nlinarith [sq_nonneg (b 0 - p 0), sq_nonneg (b 1 - p 1)])).symm
  have hdet := orient2D_mul_norm_sq_eq_cutFunc_det p b s u v p
  have hcp : cutFunc p b p s p = 0 := by rw [cutFunc_eq, orient2D_self_outer]; ring
  have hyp : orient2D p b p = 0 := orient2D_self_outer p b
  rw [hcp, hyp] at hdet
  have hneg : (cutFunc p b p s v - cutFunc p b p s u) * (0 - orient2D p b u) -
      (orient2D p b v - orient2D p b u) * (0 - cutFunc p b p s u) < 0 := by
    have : (cutFunc p b p s v - cutFunc p b p s u) * (0 - orient2D p b u) -
        (orient2D p b v - orient2D p b u) * (0 - cutFunc p b p s u) =
        -(cutFunc p b p s v * orient2D p b u + (-cutFunc p b p s u) * orient2D p b v) := by ring
    rw [this]; nlinarith
  nlinarith

/-- For any two bridge pairs `(u, v)` and `(u', v')`, `orient2D u' v' (bridgeCross u v)` has the
exact sign of `bridgeHeight u v - bridgeHeight u' v'`. -/
theorem orient2D_bridgeCross_eq {p b u v u' v' : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hu : cutFunc p b p s u < 0) (hv : 0 < cutFunc p b p s v)
    (hu' : cutFunc p b p s u' < 0) (hv' : 0 < cutFunc p b p s v') :
    ((b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2) * orient2D u' v' (bridgeCross p b s u v) =
      (cutFunc p b p s v' - cutFunc p b p s u') *
        (bridgeHeight p b s u v - bridgeHeight p b s u' v') := by
  have ⟨_, hc0, hy⟩ := bridgeCross_props hu hv
  have hdet := orient2D_mul_norm_sq_eq_cutFunc_det p b s u' v' (bridgeCross p b s u v)
  rw [hc0, hy] at hdet
  have hd' : cutFunc p b p s v' - cutFunc p b p s u' ≠ 0 := by linarith
  rw [hdet]; unfold bridgeHeight; field_simp [hd']; ring

/-- **Supporting Bridge Edge Existence**: For nonempty `A', B'` with `cutFunc < 0` on `A'`,
`0 < cutFunc` on `B'`, and `0 < orient2D p b` on `A' ∪ B'`, there exist extreme endpoints
`a_far, a_near ∈ A'` and `b_near, b_far ∈ B'` on the unique supporting bridge line `e` maximizing
`bridgeHeight`, such that:
1. `orient2D a_far b_far w ≤ 0` for ALL `w ∈ insert p (A' ∪ B')`,
2. `a_far, b_far ∈ hullVertices (insert p (A' ∪ B'))`,
3. `E_A = {u ∈ A' | orient2D a_far b_far u = 0}` has `cutFunc` in `[cutFunc a_far, cutFunc a_near]`
   and `E_B = {v ∈ B' | orient2D a_far b_far v = 0}` has `cutFunc` in
   `[cutFunc b_near, cutFunc b_far]`,
4. `bridgeHeight a_far b_far` is maximal over `A' × B'`, and every `(u, v) ∈ E_A × E_B` attains
   the same `bridgeHeight` and `bridgeCross`. -/
theorem exists_bridge_edge {p b : EuclideanSpace ℝ (Fin 2)} (hpb : p ≠ b) (s : ℝ)
    {A' B' : Finset (EuclideanSpace ℝ (Fin 2))} (hA_ne : A'.Nonempty) (hB_ne : B'.Nonempty)
    (hAy : ∀ u ∈ A', 0 < orient2D p b u) (hBy : ∀ v ∈ B', 0 < orient2D p b v)
    (hAc : ∀ u ∈ A', cutFunc p b p s u < 0) (hBc : ∀ v ∈ B', 0 < cutFunc p b p s v) :
    ∃ a_far a_near b_near b_far : EuclideanSpace ℝ (Fin 2),
      a_far ∈ A' ∧ a_near ∈ A' ∧ b_near ∈ B' ∧ b_far ∈ B' ∧
      a_far ≠ b_far ∧ a_near ≠ b_near ∧
      orient2D a_far b_far a_near = 0 ∧ orient2D a_far b_far b_near = 0 ∧
      (∀ w ∈ insert p (A' ∪ B'), orient2D a_far b_far w ≤ 0) ∧
      a_far ∈ hullVertices (insert p (A' ∪ B')) ∧
      b_far ∈ hullVertices (insert p (A' ∪ B')) ∧
      (∀ u ∈ A', orient2D a_far b_far u = 0 →
        cutFunc p b p s a_far ≤ cutFunc p b p s u ∧
        cutFunc p b p s u ≤ cutFunc p b p s a_near) ∧
      (∀ v ∈ B', orient2D a_far b_far v = 0 →
        cutFunc p b p s b_near ≤ cutFunc p b p s v ∧
        cutFunc p b p s v ≤ cutFunc p b p s b_far) ∧
      (∀ u ∈ A', ∀ v ∈ B', bridgeHeight p b s u v ≤ bridgeHeight p b s a_far b_far) := by
  classical
  have hD : 0 < (b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2 := by
    by_contra hle; push Not at hle
    exact hpb (eq_of_coord_eq (by nlinarith [sq_nonneg (b 0 - p 0), sq_nonneg (b 1 - p 1)])
      (by nlinarith [sq_nonneg (b 0 - p 0), sq_nonneg (b 1 - p 1)])).symm
  obtain ⟨⟨u₀, v₀⟩, huv₀_mem, huv₀_max⟩ :=
    (A' ×ˢ B').exists_max_image (fun x ↦ bridgeHeight p b s x.1 x.2) (hA_ne.product hB_ne)
  obtain ⟨hu₀, hv₀⟩ := Finset.mem_product.mp huv₀_mem
  have hsupp₀ : ∀ w ∈ insert p (A' ∪ B'), orient2D u₀ v₀ w ≤ 0 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact (orient2D_bridge_p_neg hpb (hAy u₀ hu₀) (hBy v₀ hv₀) (hAc u₀ hu₀) (hBc v₀ hv₀)).le
    · rcases Finset.mem_union.mp hw' with hwA | hwB
      · have hle := huv₀_max (w, v₀) (Finset.mem_product.mpr ⟨hwA, hv₀⟩)
        have hid := bridgeHeight_sub_left (hAc u₀ hu₀) (hBc v₀ hv₀) (hAc w hwA)
        have hpos : 0 < (cutFunc p b p s v₀ - cutFunc p b p s w) *
            (cutFunc p b p s v₀ - cutFunc p b p s u₀) :=
          mul_pos (by linarith [hBc v₀ hv₀, hAc w hwA]) (by linarith [hBc v₀ hv₀, hAc u₀ hu₀])
        have hpos2 : 0 < cutFunc p b p s v₀ * ((b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2) :=
          mul_pos (hBc v₀ hv₀) hD
        nlinarith
      · have hle := huv₀_max (u₀, w) (Finset.mem_product.mpr ⟨hu₀, hwB⟩)
        have hid := bridgeHeight_sub_right (hAc u₀ hu₀) (hBc v₀ hv₀) (hBc w hwB)
        have hpos : 0 < (cutFunc p b p s w - cutFunc p b p s u₀) *
            (cutFunc p b p s v₀ - cutFunc p b p s u₀) :=
          mul_pos (by linarith [hBc w hwB, hAc u₀ hu₀]) (by linarith [hBc v₀ hv₀, hAc u₀ hu₀])
        have hpos2 : 0 < (-cutFunc p b p s u₀) * ((b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2) :=
          mul_pos (by linarith [hAc u₀ hu₀]) hD
        nlinarith
  let EA := A'.filter (fun u ↦ orient2D u₀ v₀ u = 0)
  let EB := B'.filter (fun v ↦ orient2D u₀ v₀ v = 0)
  have hEA_ne : EA.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, orient2D_self_outer u₀ v₀⟩⟩
  have hEB_ne : EB.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, orient2D_self_right u₀ v₀⟩⟩
  obtain ⟨a_far, haf_m, haf_min⟩ := EA.exists_min_image (cutFunc p b p s) hEA_ne
  obtain ⟨a_near, han_m, han_max⟩ := EA.exists_max_image (cutFunc p b p s) hEA_ne
  obtain ⟨b_near, hbn_m, hbn_min⟩ := EB.exists_min_image (cutFunc p b p s) hEB_ne
  obtain ⟨b_far, hbf_m, hbf_max⟩ := EB.exists_max_image (cutFunc p b p s) hEB_ne
  obtain ⟨hafA, haf0⟩ := Finset.mem_filter.mp haf_m
  obtain ⟨hanA, han0⟩ := Finset.mem_filter.mp han_m
  obtain ⟨hbnB, hbn0⟩ := Finset.mem_filter.mp hbn_m
  obtain ⟨hbfB, hbf0⟩ := Finset.mem_filter.mp hbf_m
  have hu₀v₀_ne : u₀ ≠ v₀ := fun h ↦ by linarith [hAc u₀ hu₀, h ▸ hBc v₀ hv₀]
  have haf_bf_ne : a_far ≠ b_far := fun h ↦ by linarith [hAc a_far hafA, h ▸ hBc b_far hbfB]
  have han_bn_ne : a_near ≠ b_near := fun h ↦ by linarith [hAc a_near hanA, h ▸ hBc b_near hbnB]
  -- `orient2D a_far b_far w` is a positive scalar multiple of `orient2D u₀ v₀ w`!
  have hscale : ∀ w : EuclideanSpace ℝ (Fin 2),
      (cutFunc p b p s v₀ - cutFunc p b p s u₀) * orient2D a_far b_far w =
      (cutFunc p b p s b_far - cutFunc p b p s a_far) * orient2D u₀ v₀ w := by
    intro w
    have hdet1 := orient2D_mul_norm_sq_eq_cutFunc_det p b s u₀ v₀ a_far
    have hdet2 := orient2D_mul_norm_sq_eq_cutFunc_det p b s u₀ v₀ b_far
    have hdet3 := orient2D_mul_norm_sq_eq_cutFunc_det p b s u₀ v₀ w
    have hdet4 := orient2D_mul_norm_sq_eq_cutFunc_det p b s a_far b_far w
    rw [haf0, mul_zero] at hdet1
    rw [hbf0, mul_zero] at hdet2
    have heq : ((b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2) *
        ((cutFunc p b p s v₀ - cutFunc p b p s u₀) * orient2D a_far b_far w -
         (cutFunc p b p s b_far - cutFunc p b p s a_far) * orient2D u₀ v₀ w) = 0 := by
      have h1 : (cutFunc p b p s v₀ - cutFunc p b p s u₀) *
          (((b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2) * orient2D a_far b_far w) -
          (cutFunc p b p s b_far - cutFunc p b p s a_far) *
          (((b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2) * orient2D u₀ v₀ w) = 0 := by
        rw [hdet4, hdet3]
        linear_combination (cutFunc p b p s w - cutFunc p b p s b_far) * hdet1.symm -
          (cutFunc p b p s w - cutFunc p b p s a_far) * hdet2.symm
      linarith
    have := (mul_eq_zero.mp heq).resolve_left hD.ne'; linarith
  have hc_pos1 : 0 < cutFunc p b p s v₀ - cutFunc p b p s u₀ := by
    linarith [hAc u₀ hu₀, hBc v₀ hv₀]
  have hc_pos2 : 0 < cutFunc p b p s b_far - cutFunc p b p s a_far := by
    linarith [hAc a_far hafA, hBc b_far hbfB]
  have hzero_iff : ∀ w, orient2D a_far b_far w = 0 ↔ orient2D u₀ v₀ w = 0 := by
    intro w; have hs := hscale w; constructor <;> intro h <;> nlinarith
  have hsupp : ∀ w ∈ insert p (A' ∪ B'), orient2D a_far b_far w ≤ 0 := by
    intro w hw; have := hscale w; have := hsupp₀ w hw; nlinarith
  -- Height of `(a_far, b_far)` equals height of `(u₀, v₀)`.
  have hheight_eq : bridgeHeight p b s a_far b_far = bridgeHeight p b s u₀ v₀ := by
    have h1 := bridgeHeight_sub_left (hAc u₀ hu₀) (hBc v₀ hv₀) (hAc a_far hafA)
    rw [haf0, mul_zero] at h1
    have hha : bridgeHeight p b s a_far v₀ = bridgeHeight p b s u₀ v₀ := by
      have hden : (cutFunc p b p s v₀ - cutFunc p b p s a_far) *
          (cutFunc p b p s v₀ - cutFunc p b p s u₀) ≠ 0 :=
        mul_ne_zero (by linarith [hBc v₀ hv₀, hAc a_far hafA]) hc_pos1.ne'
      linarith [(mul_eq_zero.mp h1).resolve_left hden]
    have h2 := bridgeHeight_sub_right (hAc a_far hafA) (hBc v₀ hv₀) (hBc b_far hbfB)
    have hor_av : orient2D a_far v₀ b_far = 0 := by
      have hdet := orient2D_mul_norm_sq_eq_cutFunc_det p b s a_far v₀ b_far
      have hdet1 := orient2D_mul_norm_sq_eq_cutFunc_det p b s u₀ v₀ a_far
      have hdet2 := orient2D_mul_norm_sq_eq_cutFunc_det p b s u₀ v₀ b_far
      rw [haf0, mul_zero] at hdet1; rw [hbf0, mul_zero] at hdet2
      have hmul : (cutFunc p b p s v₀ - cutFunc p b p s u₀) *
          (((b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2) * orient2D a_far v₀ b_far) = 0 := by
        rw [hdet]
        linear_combination (cutFunc p b p s b_far - cutFunc p b p s v₀) * hdet1.symm -
          (cutFunc p b p s a_far - cutFunc p b p s v₀) * hdet2.symm
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc_pos1.ne')).resolve_left hD.ne'
    rw [hor_av, mul_zero] at h2
    have hden2 : (cutFunc p b p s b_far - cutFunc p b p s a_far) *
        (cutFunc p b p s v₀ - cutFunc p b p s a_far) ≠ 0 :=
      mul_ne_zero hc_pos2.ne' (by linarith [hBc v₀ hv₀, hAc a_far hafA])
    have hhb : bridgeHeight p b s a_far b_far = bridgeHeight p b s a_far v₀ := by
      linarith [(mul_eq_zero.mp h2).resolve_left hden2]
    exact hhb.trans hha
  -- Along the line `a_far → b_far`, `lineProj a_far b_far` is positively proportional to `cutFunc`.
  have hproj_cut : ∀ w : EuclideanSpace ℝ (Fin 2), orient2D a_far b_far w = 0 →
      (cutFunc p b p s b_far - cutFunc p b p s a_far) *
        (lineProj a_far b_far w - lineProj a_far b_far a_far) =
      ((b_far 0 - a_far 0) ^ 2 + (b_far 1 - a_far 1) ^ 2) *
        (cutFunc p b p s w - cutFunc p b p s a_far) := by
    intro w hw0
    have hcut_lin : cutFunc p b p s w - cutFunc p b p s a_far =
        ((b 0 - p 0) - s * (-(b 1 - p 1))) * (w 0 - a_far 0) +
        ((b 1 - p 1) - s * (b 0 - p 0)) * (w 1 - a_far 1) := by
      simp only [cutFunc_eq, lineProj_eq, orient2D_eq]; ring
    have hcut_ab : cutFunc p b p s b_far - cutFunc p b p s a_far =
        ((b 0 - p 0) - s * (-(b 1 - p 1))) * (b_far 0 - a_far 0) +
        ((b 1 - p 1) - s * (b 0 - p 0)) * (b_far 1 - a_far 1) := by
      simp only [cutFunc_eq, lineProj_eq, orient2D_eq]; ring
    rw [hcut_lin, hcut_ab, lineProj_eq, lineProj_eq]
    rw [orient2D_eq] at hw0
    linear_combination
      (((b 0 - p 0) + s * (b 1 - p 1)) * (b_far 1 - a_far 1) -
        ((b 1 - p 1) - s * (b 0 - p 0)) * (b_far 0 - a_far 0)) * hw0
  have hDab : 0 < (b_far 0 - a_far 0) ^ 2 + (b_far 1 - a_far 1) ^ 2 := by
    by_contra hle; push Not at hle
    exact haf_bf_ne (eq_of_coord_eq
      (by nlinarith [sq_nonneg (b_far 0 - a_far 0), sq_nonneg (b_far 1 - a_far 1)])
      (by nlinarith [sq_nonneg (b_far 0 - a_far 0), sq_nonneg (b_far 1 - a_far 1)])).symm
  have haf_hv : a_far ∈ hullVertices (insert p (A' ∪ B')) := by
    refine mem_hullVertices_of_orient2D_min_lineProj_extreme haf_bf_ne.symm
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ hafA)) (orient2D_self_right b_far a_far)
      (fun w hw ↦ by rw [orient2D_swap_ab]; linarith [hsupp w hw])
      (Or.inr fun w hw hw0 ↦ ?_)
    rw [orient2D_swap_ab, neg_eq_zero] at hw0
    have hw_cut : cutFunc p b p s a_far ≤ cutFunc p b p s w := by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exfalso; linarith [orient2D_bridge_p_neg hpb (hAy a_far hafA) (hBy b_far hbfB)
          (hAc a_far hafA) (hBc b_far hbfB)]
      · rcases Finset.mem_union.mp hw' with hwA | hwB
        · exact haf_min w (Finset.mem_filter.mpr ⟨hwA, (hzero_iff w).mp hw0⟩)
        · linarith [hAc a_far hafA, hBc w hwB]
    have hpc := hproj_cut w hw0
    have hflip : ∀ z, lineProj b_far a_far z = -lineProj a_far b_far z +
        ((b_far 0 - a_far 0) ^ 2 + (b_far 1 - a_far 1) ^ 2) := by
      intro z; rw [lineProj_eq, lineProj_eq]; ring
    rw [hflip w, hflip a_far]; nlinarith
  have hbf_hv : b_far ∈ hullVertices (insert p (A' ∪ B')) := by
    refine mem_hullVertices_of_orient2D_min_lineProj_extreme haf_bf_ne.symm
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ hbfB)) (orient2D_self_outer b_far a_far)
      (fun w hw ↦ by rw [orient2D_swap_ab]; linarith [hsupp w hw])
      (Or.inl fun w hw hw0 ↦ ?_)
    rw [orient2D_swap_ab, neg_eq_zero] at hw0
    have hw_cut : cutFunc p b p s w ≤ cutFunc p b p s b_far := by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exfalso; linarith [orient2D_bridge_p_neg hpb (hAy a_far hafA) (hBy b_far hbfB)
          (hAc a_far hafA) (hBc b_far hbfB)]
      · rcases Finset.mem_union.mp hw' with hwA | hwB
        · linarith [hAc w hwA, hBc b_far hbfB]
        · exact hbf_max w (Finset.mem_filter.mpr ⟨hwB, (hzero_iff w).mp hw0⟩)
    have hpc_w := hproj_cut w hw0
    have hpc_b := hproj_cut b_far (orient2D_self_right a_far b_far)
    have hflip : ∀ z, lineProj b_far a_far z = -lineProj a_far b_far z +
        ((b_far 0 - a_far 0) ^ 2 + (b_far 1 - a_far 1) ^ 2) := by
      intro z; rw [lineProj_eq, lineProj_eq]; ring
    rw [hflip w, hflip b_far]; nlinarith
  refine ⟨a_far, a_near, b_near, b_far, hafA, hanA, hbnB, hbfB, haf_bf_ne, han_bn_ne,
    (hzero_iff a_near).mpr han0, (hzero_iff b_near).mpr hbn0, hsupp, haf_hv, hbf_hv,
    fun u huA hu0 ↦ ⟨haf_min u (Finset.mem_filter.mpr ⟨huA, (hzero_iff u).mp hu0⟩),
      han_max u (Finset.mem_filter.mpr ⟨huA, (hzero_iff u).mp hu0⟩)⟩,
    fun v hvB hv0 ↦ ⟨hbn_min v (Finset.mem_filter.mpr ⟨hvB, (hzero_iff v).mp hv0⟩),
      hbf_max v (Finset.mem_filter.mpr ⟨hvB, (hzero_iff v).mp hv0⟩)⟩,
    fun u huA v hvB ↦ ?_⟩
  rw [hheight_eq]; exact huv₀_max (u, v) (Finset.mem_product.mpr ⟨huA, hvB⟩)

/-! ### 3. Direct Visibility-Apex Lemma (`exists_apex_hullVertex_seeing_segment`) -/

/-- **Visibility-Apex Lemma** (25-line replacement for triangulation in `lem:nongen` Case 3):
Given a finite set `X`, distinct points `u, v` whose closed segment `segment ℝ u v` is disjoint
from `convexHull ℝ X`, such that every point of `convexHull ℝ X` on the line `u → v` lies strictly
to the `u`-side (`lineProj u v z < 0`) and some point of `X` lies strictly to the left
(`0 < orient2D u v x`), there exists a hull vertex `q ∈ hullVertices X` with `0 < orient2D u v q`
and `convexHull ℝ {u, v, q} ∩ convexHull ℝ X = {q}`. -/
theorem exists_apex_hullVertex_seeing_segment
    {X : Finset (EuclideanSpace ℝ (Fin 2))} {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v)
    (hleft_only : ∀ z ∈ convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 2))),
      orient2D u v z = 0 → lineProj u v z < 0)
    (hpos_ex : ∃ x ∈ X, 0 < orient2D u v x) :
    ∃ q ∈ hullVertices X, 0 < orient2D u v q ∧
      convexHull ℝ ({u, v, q} : Set (EuclideanSpace ℝ (Fin 2))) ∩
        convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 2))) = {q} := by
  classical
  have hD : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    by_contra hle; push Not at hle
    exact huv (eq_of_coord_eq (by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)])
      (by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)])).symm
  let Xpos := X.filter (fun x ↦ 0 < orient2D u v x)
  have hXpos_ne : Xpos.Nonempty := by
    obtain ⟨x, hxX, hxpos⟩ := hpos_ex
    exact ⟨x, Finset.mem_filter.mpr ⟨hxX, hxpos⟩⟩
  -- Pick `q ∈ Xpos` maximizing `raySlope u v u x`, breaking ties by minimizing `orient2D u v x`.
  obtain ⟨q₀, hq₀_m, hq₀_max⟩ := Xpos.exists_max_image (raySlope u v u) hXpos_ne
  let Best := Xpos.filter (fun x ↦ raySlope u v u x = raySlope u v u q₀)
  have hBest_ne : Best.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨hq₀_m, rfl⟩⟩
  obtain ⟨q, hq_m, hq_min⟩ := Best.exists_min_image (orient2D u v) hBest_ne
  obtain ⟨hq_posm, hq_sl⟩ := Finset.mem_filter.mp hq_m
  obtain ⟨hqX, hq_pos⟩ := Finset.mem_filter.mp hq_posm
  have hq_max : ∀ x ∈ Xpos, raySlope u v u x ≤ raySlope u v u q := fun x hx ↦
    (hq₀_max x hx).trans_eq hq_sl.symm
  have huq_ne : u ≠ q :=
    fun h ↦ by rw [← h, orient2D_self_outer] at hq_pos; exact lt_irrefl 0 hq_pos
  -- Show `0 ≤ orient2D u q x` for ALL `x ∈ X`, and STRICTLY `0 < orient2D u q w` when `orient2D u v
  -- w ≤ 0`!
  have h_le_X : ∀ x ∈ X, 0 ≤ orient2D u q x ∧
      (orient2D u v x ≤ 0 → 0 < orient2D u q x) ∧
      (orient2D u q x = 0 → orient2D u v q ≤ orient2D u v x) := by
    intro x hxX
    by_cases hxp : 0 < orient2D u v x
    · have hrel := orient2D_eq_raySlope_sub (a := u) (b := v) (p := u) (u := q) (v := x)
        (orient2D_self_outer u v) hq_pos.ne' hxp.ne'
      have hsl := hq_max x (Finset.mem_filter.mpr ⟨hxX, hxp⟩)
      have hge : 0 ≤ orient2D u q x := by nlinarith [mul_pos hq_pos hxp]
      refine ⟨hge, fun hle ↦ by linarith, fun h0 ↦ ?_⟩
      rw [h0, mul_zero] at hrel
      have hsl_eq : raySlope u v u x = raySlope u v u q₀ := by
        have : raySlope u v u q - raySlope u v u x = 0 :=
          (mul_eq_zero.mp hrel.symm).resolve_left (mul_pos hq_pos hxp).ne'
        linarith
      exact hq_min x (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxX, hxp⟩, hsl_eq⟩)
    · push Not at hxp
      -- Segment `q x ⊆ convexHull ℝ X` crosses `{orient2D u v = 0}` at `p₀` with `lineProj u v p₀ <
      -- 0`!
      have hden : 0 < orient2D u v q - orient2D u v x := by linarith
      let t₁ : ℝ := (-orient2D u v x) / (orient2D u v q - orient2D u v x)
      let t₂ : ℝ := orient2D u v q / (orient2D u v q - orient2D u v x)
      have ht₁ : 0 ≤ t₁ := div_nonneg (by linarith) hden.le
      have ht₂ : 0 ≤ t₂ := div_nonneg hq_pos.le hden.le
      have hsum : t₁ + t₂ = 1 := by dsimp only [t₁, t₂]; field_simp [hden.ne']; ring
      let p₀ := t₁ • q + t₂ • x
      have hp₀_ch : p₀ ∈ convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 2))) :=
        convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hqX))
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr hxX)) ht₁ ht₂ hsum
      have hp₀_or : orient2D u v p₀ = 0 := by
        dsimp only [p₀]; rw [orient2D_combo u v q x hsum]; dsimp only [t₁, t₂]
        field_simp [hden.ne']; ring
      have hp₀_proj : lineProj u v p₀ < 0 := hleft_only p₀ hp₀_ch hp₀_or
      have hid : (orient2D u v q - orient2D u v x) * lineProj u v p₀ =
          -(orient2D u v x * (lineProj u v q - lineProj u v u)) +
            orient2D u v q * (lineProj u v x - lineProj u v u) := by
        dsimp only [p₀]; rw [lineProj_combo u v q x hsum]; dsimp only [t₁, t₂]
        have hpu : lineProj u v u = 0 := by rw [lineProj_eq]; ring
        rw [hpu]; field_simp [hden.ne']; ring
      have hdet : ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * orient2D u q x =
          orient2D u v x * (lineProj u v q - lineProj u v u) -
          orient2D u v q * (lineProj u v x - lineProj u v u) := by
        rw [lineProj_eq, lineProj_eq, lineProj_eq, orient2D_eq, orient2D_eq, orient2D_eq]; ring
      have hpos_uqx : 0 < orient2D u q x := by nlinarith
      exact ⟨hpos_uqx.le, fun _ ↦ hpos_uqx, fun h0 ↦ by linarith⟩
  -- Along the line `u → q`, `lineProj u q` is positively proportional to `orient2D u v`.
  have hproj_or : ∀ x : EuclideanSpace ℝ (Fin 2), orient2D u q x = 0 →
      orient2D u v q * lineProj u q x =
      ((q 0 - u 0) ^ 2 + (q 1 - u 1) ^ 2) * orient2D u v x := by
    intro x hx0
    rw [lineProj_eq, orient2D_eq, orient2D_eq]; rw [orient2D_eq] at hx0
    linear_combination -(((v 0 - u 0) * (q 0 - u 0) + (v 1 - u 1) * (q 1 - u 1)) * hx0)
  have hDuq : 0 < (q 0 - u 0) ^ 2 + (q 1 - u 1) ^ 2 := by
    by_contra hle; push Not at hle
    exact huq_ne (eq_of_coord_eq (by nlinarith [sq_nonneg (q 0 - u 0), sq_nonneg (q 1 - u 1)])
      (by nlinarith [sq_nonneg (q 0 - u 0), sq_nonneg (q 1 - u 1)])).symm
  have hq_hv : q ∈ hullVertices X := by
    refine mem_hullVertices_of_orient2D_min_lineProj_extreme huq_ne hqX (orient2D_self_right u q)
      (fun x hx ↦ (h_le_X x hx).1) (Or.inl fun x hx hx0 ↦ ?_)
    have h1 := hproj_or x hx0
    have h2 := hproj_or q (orient2D_self_right u q)
    have h3 := (h_le_X x hx).2.2 hx0
    nlinarith
  refine ⟨q, hq_hv, hq_pos, ?_⟩
  ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz_tri, hz_ch⟩
    -- On `convexHull X`, `0 < orient2D u q z ∨ (orient2D u q z = 0 ∧ lineProj u q q ≤ lineProj u q
    -- z)`.
    have hz_X : 0 < orient2D u q z ∨
        (orient2D u q z = 0 ∧ lineProj u q q ≤ lineProj u q z) :=
      convexHull_min (fun x hx ↦ by
        have hxX := Finset.mem_coe.mp hx
        rcases eq_or_lt_of_le (h_le_X x hxX).1 with h0 | hpos
        · refine Or.inr ⟨h0.symm, ?_⟩
          have h1 := hproj_or x h0.symm
          have h2 := hproj_or q (orient2D_self_right u q)
          have h3 := (h_le_X x hxX).2.2 h0.symm
          nlinarith
        · exact Or.inl hpos)
        (convex_orient2D_nonneg_lineProj_ge u q (lineProj u q q)) hz_ch
    -- On `convexHull {u, v, q}`, `orient2D u q z ≤ 0` (and if `= 0`, `lineProj u q z ≤ lineProj u q
    -- q`).
    have hz_T : orient2D u q z < 0 ∨
        (orient2D u q z = 0 ∧ lineProj u q z ≤ lineProj u q q) := by
      have hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin 2) |
          orient2D u q w < 0 ∨ (orient2D u q w = 0 ∧ lineProj u q w ≤ lineProj u q q)} := by
        intro x hx y hy a b ha hb hsum
        have hor := orient2D_combo u q x y hsum
        have hpr := lineProj_combo u q x y hsum
        have hx_le : orient2D u q x ≤ 0 := by rcases hx with h | ⟨h, _⟩ <;> linarith
        have hy_le : orient2D u q y ≤ 0 := by rcases hy with h | ⟨h, _⟩ <;> linarith
        rcases lt_or_eq_of_le (show orient2D u q (a • x + b • y) ≤ 0 by nlinarith) with hlt | h0
        · exact Or.inl hlt
        · right; refine ⟨h0, ?_⟩
          have ha0 : a * orient2D u q x = 0 := by nlinarith
          have hb0 : b * orient2D u q y = 0 := by nlinarith
          have h1 : a * lineProj u q x ≤ a * lineProj u q q := by
            rcases eq_or_lt_of_le ha with rfl | hapos
            · simp
            · have := (mul_eq_zero.mp ha0).resolve_left hapos.ne'
              rcases hx with h | ⟨_, hle⟩
              · linarith
              · nlinarith
          have h2 : b * lineProj u q y ≤ b * lineProj u q q := by
            rcases eq_or_lt_of_le hb with rfl | hbpos
            · simp
            · have := (mul_eq_zero.mp hb0).resolve_left hbpos.ne'
              rcases hy with h | ⟨_, hle⟩
              · linarith
              · nlinarith
          have habp : a * lineProj u q q + b * lineProj u q q = lineProj u q q := by
            linear_combination lineProj u q q * hsum
          linarith
      refine convexHull_min (fun x hx ↦ ?_) hconv hz_tri
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxu | hxv | hxq
      · rw [hxu]; refine Or.inr ⟨orient2D_self_outer u q, ?_⟩
        have h1 : lineProj u q u = 0 := by rw [lineProj_eq]; ring
        have h2 : lineProj u q q = (q 0 - u 0) ^ 2 + (q 1 - u 1) ^ 2 := by rw [lineProj_eq]; ring
        linarith
      · rw [hxv]; exact Or.inl (by rw [orient2D_swap_bc]; linarith)
      · rw [hxq]; exact Or.inr ⟨orient2D_self_right u q, le_rfl⟩
    rcases hz_X with h1 | ⟨h1, hge⟩ <;> rcases hz_T with h2 | ⟨h2, hle⟩
    · linarith
    · linarith
    · linarith
    · exact eq_of_orient2D_zero_of_lineProj_eq huq_ne h1 (orient2D_self_right u q)
        (le_antisymm hle hge)
  · rintro rfl
    exact ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (Finset.mem_coe.mpr hqX)⟩

/-! ### 4. Path Trace and Trace-Disjoint Concatenation -/

/-- The geometric trace of a path sequence `l`: union of its vertices and closed edge segments. -/
def pathTrace (l : List (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z ∈ l ∨ ∃ (i : ℕ) (hi : i + 1 < l.length), z ∈ segment ℝ l[i] l[i + 1]}

/-- Membership characterization for `pathTrace`. -/
theorem mem_pathTrace_iff {l : List (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ pathTrace l ↔
      z ∈ l ∨ ∃ (i : ℕ) (hi : i + 1 < l.length), z ∈ segment ℝ l[i] l[i + 1] := Iff.rfl

/-- Every path sequence with vertices in `A` has `pathTrace l ⊆ convexHull ℝ A`. -/
theorem pathTrace_subset_convexHull {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (hmem : ∀ x ∈ l, x ∈ A) :
    pathTrace l ⊆ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro z hz
  rcases mem_pathTrace_iff.mp hz with hzl | ⟨i, hi, hseg⟩
  · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (hmem z hzl))
  · exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hmem _ (List.getElem_mem (by omega)))))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hmem _ (List.getElem_mem hi)))) hseg

/-- Trace of a concatenation `l₁ ++ l₂` equals `pathTrace l₁ ∪ segment u v ∪ pathTrace l₂`. -/
theorem pathTrace_append_subset {l₁ l₂ : List (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2)} (hlast : l₁.getLast? = some u) (hhead : l₂.head? = some v) :
    pathTrace (l₁ ++ l₂) ⊆ pathTrace l₁ ∪ segment ℝ u v ∪ pathTrace l₂ := by
  intro z hz
  rcases mem_pathTrace_iff.mp hz with hzl | ⟨i, hi, hseg⟩
  · rcases List.mem_append.mp hzl with h1 | h2
    · exact Or.inl (Or.inl (mem_pathTrace_iff.mpr (Or.inl h1)))
    · exact Or.inr (mem_pathTrace_iff.mpr (Or.inl h2))
  · rw [List.length_append] at hi
    by_cases h1 : i + 1 < l₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left h1] at hseg
      exact Or.inl (Or.inl (mem_pathTrace_iff.mpr (Or.inr ⟨i, h1, hseg⟩)))
    · by_cases h2 : i + 1 = l₁.length
      · have hne1 : l₁ ≠ [] := by intro h; simp [h] at h2
        have hne2 : l₂ ≠ [] := by intro h; simp [h] at hhead
        have hu : (l₁ ++ l₂)[i]'(by rw [List.length_append]; omega) = u := by
          rw [List.getElem_append_left (by omega)]
          have hl := List.getLast?_eq_some_getLast hne1
          rw [hlast, Option.some.injEq, List.getLast_eq_getElem] at hl
          rw [hl]; congr 1; omega
        have hv : (l₁ ++ l₂)[i + 1]'(by rw [List.length_append]; omega) = v := by
          rw [List.getElem_append_right (by omega)]
          have hh := List.head?_eq_some_head hne2
          rw [hhead, Option.some.injEq, List.head_eq_getElem] at hh
          rw [hh]; congr 1; omega
        rw [hu, hv] at hseg
        exact Or.inl (Or.inr hseg)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hseg
        have hi2 : (i - l₁.length) + 1 < l₂.length := by omega
        have hget : l₂[(i - l₁.length) + 1]'hi2 = l₂[i + 1 - l₁.length]'(by omega) := by
          congr 1; omega
        refine Or.inr (mem_pathTrace_iff.mpr (Or.inr ⟨i - l₁.length, hi2, ?_⟩))
        rw [hget]; exact hseg

/-- **Trace-Disjoint Path Bridge Concatenation**: If `l₁` is a non-crossing path on `S₁` ending at
`u`, `l₂` is a non-crossing path on `S₂` starting at `v`, `pathTrace l₁` is disjoint from
`convexHull ℝ S₂`, `segment ℝ u v ∩ pathTrace l₁ ⊆ {u}`, `segment ℝ u v ∩ convexHull ℝ S₂ ⊆ {v}`,
and `S₁` is disjoint from `convexHull ℝ S₂` (with `S₁ ⊆ pathTrace l₁` when `l₁` is Hamiltonian, or
more generally `Disjoint (S₁ : Set _) (convexHull ℝ S₂)` and `segment u v` avoids `S₁ \ {u}`), then
`l₁ ++ l₂` is a non-crossing path on `S₁ ∪ S₂`. -/
theorem isNoncrossingPathSeq_append_trace {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    {l₁ l₂ : List (EuclideanSpace ℝ (Fin 2))} {u v : EuclideanSpace ℝ (Fin 2)}
    (hl₁ : IsNoncrossingPathSeq S₁ l₁) (hl₂ : IsNoncrossingPathSeq S₂ l₂)
    (hS₁_sub : ∀ x ∈ S₁, x ∈ l₁)
    (hlast : l₁.getLast? = some u) (hhead : l₂.head? = some v)
    (hdisj : Disjoint (pathTrace l₁) (convexHull ℝ (S₂ : Set (EuclideanSpace ℝ (Fin 2)))))
    (hseg1 : segment ℝ u v ∩ pathTrace l₁ ⊆ {u})
    (hseg2 : segment ℝ u v ∩ convexHull ℝ (S₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {v}) :
    IsNoncrossingPathSeq (S₁ ∪ S₂) (l₁ ++ l₂) := by
  rcases isNoncrossingPathSeq_iff.mp hl₁ with ⟨hnd₁, hmem₁, hopen₁, hnc₁⟩
  rcases isNoncrossingPathSeq_iff.mp hl₂ with ⟨hnd₂, hmem₂, hopen₂, hnc₂⟩
  have hne₁ : l₁ ≠ [] := by intro h; simp [h] at hlast
  have hne₂ : l₂ ≠ [] := by intro h; simp [h] at hhead
  have hu_in_l₁ : u ∈ l₁ := by
    have h := List.getLast?_eq_some_getLast hne₁; rw [hlast, Option.some.injEq] at h
    rw [h]; exact List.getLast_mem hne₁
  have hv_in_l₂ : v ∈ l₂ := by
    have h := List.head?_eq_some_head hne₂; rw [hhead, Option.some.injEq] at h
    rw [h]; exact List.head_mem hne₂
  have huv_ne : u ≠ v := fun h ↦ Set.disjoint_left.mp hdisj
    (mem_pathTrace_iff.mpr (Or.inl hu_in_l₁))
    (subset_convexHull ℝ _ (Finset.mem_coe.mpr (h ▸ hmem₂ v hv_in_l₂)))
  have hS₁_trace : (S₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ pathTrace l₁ := fun x hx ↦
    mem_pathTrace_iff.mpr (Or.inl (hS₁_sub x (Finset.mem_coe.mp hx)))
  have hS₂_ch : (S₂ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ (S₂ : Set (EuclideanSpace ℝ (Fin 2))) := subset_convexHull ℝ _
  have htr₂_ch : pathTrace l₂ ⊆ convexHull ℝ (S₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    pathTrace_subset_convexHull hmem₂
  have hbridge_eq : ∀ (i : ℕ) (hi : i + 1 < (l₁ ++ l₂).length), i + 1 = l₁.length →
      (l₁ ++ l₂)[i]'(by omega) = u ∧ (l₁ ++ l₂)[i + 1]'hi = v := by
    intro i hi hmid
    constructor
    · rw [List.getElem_append_left (by omega)]
      have hl := List.getLast?_eq_some_getLast hne₁
      rw [hlast, Option.some.injEq, List.getLast_eq_getElem] at hl
      rw [hl]; congr 1; omega
    · rw [List.getElem_append_right (by omega)]
      have hh := List.head?_eq_some_head hne₂
      rw [hhead, Option.some.injEq, List.head_eq_getElem] at hh
      rw [hh]; congr 1; omega
  rw [isNoncrossingPathSeq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hnd₁, hnd₂, fun a ha b hb hab ↦ Set.disjoint_left.mp hdisj
      (mem_pathTrace_iff.mpr (Or.inl ha)) (hS₂_ch (Finset.mem_coe.mpr (hab ▸ hmem₂ b hb)))⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Finset.mem_union_left _ (hmem₁ x h)
    · exact Finset.mem_union_right _ (hmem₂ x h)
  · intro i hi
    rw [Set.disjoint_left]; intro z hz hzS
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hzS) with hz1 | hz2
    · by_cases h1 : i + 1 < l₁.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1] at hz
        exact Set.disjoint_left.mp (hopen₁ i h1) hz (Finset.mem_coe.mpr hz1)
      · by_cases hmid : i + 1 = l₁.length
        · obtain ⟨hu, hv⟩ := hbridge_eq i hi hmid
          rw [hu, hv] at hz
          have hzu : z = u := Set.mem_singleton_iff.mp
            (hseg1 ⟨openSegment_subset_segment _ _ _ hz, hS₁_trace (Finset.mem_coe.mpr hz1)⟩)
          exact left_notMem_openSegment_of_ne huv_ne (hzu ▸ hz)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hz
          have hi2 : (i - l₁.length) + 1 < l₂.length := by rw [List.length_append] at hi; omega
          have hget : l₂[(i - l₁.length) + 1]'hi2 = l₂[i + 1 - l₁.length]'(by omega) := by
            congr 1; omega
          have hseg : z ∈ pathTrace l₂ :=
            mem_pathTrace_iff.mpr (Or.inr ⟨i - l₁.length, hi2,
              by rw [hget]; exact openSegment_subset_segment _ _ _ hz⟩)
          exact Set.disjoint_left.mp hdisj (hS₁_trace (Finset.mem_coe.mpr hz1)) (htr₂_ch hseg)
    · by_cases h1 : i + 1 < l₁.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1] at hz
        exact Set.disjoint_left.mp hdisj
          (mem_pathTrace_iff.mpr (Or.inr ⟨i, h1, openSegment_subset_segment _ _ _ hz⟩))
          (hS₂_ch (Finset.mem_coe.mpr hz2))
      · by_cases hmid : i + 1 = l₁.length
        · obtain ⟨hu, hv⟩ := hbridge_eq i hi hmid
          rw [hu, hv] at hz
          have hzv : z = v := Set.mem_singleton_iff.mp
            (hseg2 ⟨openSegment_subset_segment _ _ _ hz, hS₂_ch (Finset.mem_coe.mpr hz2)⟩)
          exact right_notMem_openSegment_of_ne huv_ne (hzv ▸ hz)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hz
          have hi2 : (i - l₁.length) + 1 < l₂.length := by rw [List.length_append] at hi; omega
          have hget : l₂[(i - l₁.length) + 1]'hi2 = l₂[i + 1 - l₁.length]'(by omega) := by
            congr 1; omega
          have hz' : z ∈ openSegment ℝ l₂[i - l₁.length] l₂[(i - l₁.length) + 1] := by
            rw [hget]; exact hz
          exact Set.disjoint_left.mp (hopen₂ (i - l₁.length) hi2) hz' (Finset.mem_coe.mpr hz2)
  · -- Pairwise `SegmentsNoncrossing` on `l₁ ++ l₂`.
    have hcase_lt : ∀ (i j : ℕ) (hi : i + 1 < (l₁ ++ l₂).length) (hj : j + 1 < (l₁ ++ l₂).length),
        i < j → SegmentsNoncrossing (l₁ ++ l₂)[i] (l₁ ++ l₂)[i + 1]
          (l₁ ++ l₂)[j] (l₁ ++ l₂)[j + 1] := by
      intro i j hi hj hij
      by_cases hj1 : j + 1 < l₁.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by omega), List.getElem_append_left hj1]
        exact hnc₁ i j (by omega) hj1 (by omega)
      · by_cases hjmid : j + 1 = l₁.length
        · -- `i` in `l₁`, `j` is the bridge `(u, v)`.
          have hi1 : i + 1 < l₁.length := by omega
          obtain ⟨hu, hv⟩ := hbridge_eq j hj hjmid
          rw [List.getElem_append_left (by omega), List.getElem_append_left hi1, hu, hv]
          rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
          have hzu : z = u := Set.mem_singleton_iff.mp
            (hseg1 ⟨hz2, mem_pathTrace_iff.mpr (Or.inr ⟨i, hi1, hz1⟩)⟩)
          rw [hzu] at hz1 ⊢
          rcases mem_segment_iff_open_or_end.mp hz1 with hopen | h1 | h2
          · exact False.elim (Set.disjoint_left.mp (hopen₁ i hi1) hopen
              (Finset.mem_coe.mpr (hmem₁ u hu_in_l₁)))
          · exact ⟨Or.inl h1, Or.inl rfl⟩
          · exact ⟨Or.inr h2, Or.inl rfl⟩
        · -- `j` is in `l₂`.
          have hj2 : (j - l₁.length) + 1 < l₂.length := by rw [List.length_append] at hj; omega
          have hgetj : l₂[(j - l₁.length) + 1]'hj2 = l₂[j + 1 - l₁.length]'(by omega) := by
            congr 1; omega
          by_cases hi1 : i + 1 < l₁.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1,
              List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
            have hz2' : z ∈ pathTrace l₂ := mem_pathTrace_iff.mpr
              (Or.inr ⟨j - l₁.length, hj2, by rw [hgetj]; exact hz2⟩)
            exact False.elim (Set.disjoint_left.mp hdisj
              (mem_pathTrace_iff.mpr (Or.inr ⟨i, hi1, hz1⟩)) (htr₂_ch hz2'))
          · by_cases himid : i + 1 = l₁.length
            · obtain ⟨hu, hv⟩ := hbridge_eq i hi himid
              rw [hu, hv, List.getElem_append_right (by omega),
                List.getElem_append_right (by omega)]
              rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
              have hz2' : z ∈ segment ℝ l₂[j - l₁.length] l₂[(j - l₁.length) + 1] := by
                rw [hgetj]; exact hz2
              have hzv : z = v := Set.mem_singleton_iff.mp
                (hseg2 ⟨hz1, htr₂_ch (mem_pathTrace_iff.mpr (Or.inr ⟨j - l₁.length, hj2, hz2'⟩))⟩)
              rw [hzv] at hz2' ⊢
              rcases mem_segment_iff_open_or_end.mp hz2' with hopen | h1 | h2
              · exact False.elim (Set.disjoint_left.mp (hopen₂ (j - l₁.length) hj2) hopen
                  (Finset.mem_coe.mpr (hmem₂ v hv_in_l₂)))
              · exact ⟨Or.inr rfl, Or.inl h1⟩
              · exact ⟨Or.inr rfl, Or.inr (h2.trans hgetj)⟩
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hi2 : (i - l₁.length) + 1 < l₂.length := by
                rw [List.length_append] at hi; omega
              have hgeti : l₂[(i - l₁.length) + 1]'hi2 = l₂[i + 1 - l₁.length]'(by omega) := by
                congr 1; omega
              have hbase := hnc₂ (i - l₁.length) (j - l₁.length) hi2 hj2 (by omega)
              rw [hgeti, hgetj] at hbase
              exact hbase
    intro i j hi hj hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hcase_lt i j hi hj hlt
    · exact (hcase_lt j i hj hi hgt).symm

end Papers.arxiv_2303_00147
