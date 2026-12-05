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
public import Papers.arxiv_2303_04350.CoveringPathsCollinear

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noncrossing Covering Paths and Cycles (`arXiv:2303.04350`, Section 2)

This module assembles the main covering-path and covering-cycle results of Section 2 of
Ahmad Biniaz, *"Improved Bounds for Covering Paths and Trees in the Plane"* (`arXiv:2303.04350`):

* `covering_path_23_core` and `covering_path_23_lemma` (**Lemma 2**): any set
  of at least 23 points with distinct `x`-coordinates admits a noncrossing covering path with
  `|P| - 2` edges inside the vertical strip between its leftmost and rightmost points.
* `covering_path_22_cor` (**Corollary 1**): any set of at least 22 points with
  lexicographically leftmost point `l` admits a noncrossing covering path with `|Q| - 2` edges
  starting at `l` in `{z | l 0 ≤ z 0}`.
* `covering_path_bound` and `coveringPathNumber_le` (**Theorem 1**): every
  planar `n`-point set admits a noncrossing covering path with at most `⌈21n/22⌉ - 1` edges, so
  `π(n) ≤ (1 - 1/22) n`.
* `covering_cycle_bound` and `covering_cycle_one_counterexample` (**Corollary 2**): every planar
  `n`-point set (`n ≥ 2`) admits a noncrossing covering cycle
  with at most `⌈21n/22⌉ + 1` edges, whereas for `n = 1` every simple polygon has at least 3 edges.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Lemma 2 and Corollary 1 -/

section Lemma2AndCor1

/-- Combined core form of **Lemma 2 (`\label{27-lemma}`, `main.tex:196-285`)** retaining the
`lineInterHull`, `x`-sandwiching, and penultimate-vertex invariants for downstream use in
Corollary 1, Theorem 1, and Corollary 2. -/
theorem covering_path_23_core {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdx : DistinctX P) (hcard : 23 ≤ P.card)
    {l r : EuclideanSpace ℝ (Fin 2)} (hlP : l ∈ P) (hrP : r ∈ P)
    (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0) :
    ∃ (m : ℕ) (δ : PolygonalPath (m + 1)),
      2 ≤ m ∧ m + 1 ≤ P.card - 2 ∧
      δ.IsNoncrossing ∧ δ.Covers P ∧ δ.startPt = l ∧ δ.endPt = r ∧
      δ.pointSet ⊆ vStrip (l 0) (r 0) ∧
      (∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → δ.verts i ∈ lineInterHull (P.erase r)) ∧
      (∀ i : Fin (m + 2), i ≠ 0 → i ≠ Fin.last (m + 1) →
        ∃ q₁ ∈ (P.erase l).erase r, ∃ q₂ ∈ (P.erase l).erase r,
          q₁ 0 ≤ (δ.verts i) 0 ∧ (δ.verts i) 0 ≤ q₂ 0) ∧
      δ.verts (Fin.last m).castSucc ∈ P.erase r := by
  by_cases hgen : InGeneralPosition ((P.erase l).erase r)
  · exact covering_path_23_gp hdx hcard hlP hrP hlmin hrmax hgen
  · exact covering_path_23_collinear hdx hcard hlP hrP hlmin hrmax hgen

/-- **Lemma 2 (`\label{27-lemma}`, `main.tex:196-199`)**:
Let `P` be a set of at least `23` points in the plane with distinct `x`-coordinates, with leftmost
point `l` and rightmost point `r`. Then there exists a noncrossing covering path for `P` with
`|P| - 2` edges contained in the vertical strip `vStrip (l 0) (r 0)` with endpoints `l` and `r`. -/
theorem covering_path_23_lemma {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdx : DistinctX P) (hcard : 23 ≤ P.card)
    {l r : EuclideanSpace ℝ (Fin 2)} (hlP : l ∈ P) (hrP : r ∈ P)
    (hlmin : ∀ q ∈ P, l 0 ≤ q 0) (hrmax : ∀ q ∈ P, q 0 ≤ r 0) :
    ∃ δ : PolygonalPath (P.card - 2),
      δ.IsNoncrossing ∧ δ.Covers P ∧ δ.startPt = l ∧ δ.endPt = r ∧
      δ.pointSet ⊆ vStrip (l 0) (r 0) := by
  obtain ⟨m, δ, _, hlen, hnc, hcov, hs, he, hsub, _, _, _⟩ :=
    covering_path_23_core hdx hcard hlP hrP hlmin hrmax
  obtain ⟨δ', hnc', hs', he', hpts'⟩ :=
    PolygonalPath.exists_subdivide_eq (by omega : 1 ≤ m + 1) hlen δ hnc
  refine ⟨δ', hnc', ?_, hs'.trans hs, he'.trans he, hpts' ▸ hsub⟩
  rw [PolygonalPath.covers_iff, hpts']
  exact (PolygonalPath.covers_iff _ _).mp hcov

/-- Choosing a small negative rotation angle `θ ∈ (-π/2, 0)` that separates `x`-coordinates on a
finite set `Q`, makes a lexicographically leftmost point `l ∈ Q` strictly leftmost, and preserves
`w 0 < l 0` on every point `w ∈ lineInterHull Q`. -/
private lemma exists_small_neg_rot2 {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : EuclideanSpace ℝ (Fin 2)} (hlQ : l ∈ Q)
    (hlmin : ∀ q ∈ Q, l 0 ≤ q 0 ∧ (q 0 = l 0 → l 1 ≤ q 1)) :
    ∃ θ : ℝ,
      DistinctX (Q.image (rot2 θ)) ∧
      (∀ q ∈ Q, (rot2 θ l) 0 ≤ (rot2 θ q) 0) ∧
      (∀ w ∈ lineInterHull Q, w 0 < l 0 → (rot2 θ w) 0 < (rot2 θ l) 0) := by
  classical
  -- Build a finite set `F` of positive lower-bound ratios `(p 0 - q 0) / (1 + |p 1 - q 1|)`.
  let S : Finset (EuclideanSpace ℝ (Fin 2)) :=
    Q ∪ (finite_lineInterHull Q).toFinset
  have hQ_sub_S : Q ⊆ S := Finset.subset_union_left
  have hH_sub_S : ∀ w ∈ lineInterHull Q, w ∈ S := fun w hw ↦
    Finset.mem_union_right _ ((finite_lineInterHull Q).mem_toFinset.mpr hw)
  let pairs : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (S ×ˢ S).filter (fun pq ↦ pq.1 0 < pq.2 0)
  let ratios : Finset ℝ :=
    pairs.image (fun pq ↦ (pq.2 0 - pq.1 0) / (1 + |pq.2 1 - pq.1 1|))
  have hpos_rat : ∀ r ∈ insert (1 : ℝ) ratios, 0 < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact one_pos
    · rcases Finset.mem_image.mp hr with ⟨pq, hpq, rfl⟩
      have hlt : pq.1 0 < pq.2 0 := (Finset.mem_filter.mp hpq).2
      exact div_pos (sub_pos.mpr hlt) (by positivity)
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    Finset.exists_min_image (insert (1 : ℝ) ratios) id (Finset.insert_nonempty _ _)
  have hr₀_pos : 0 < r₀ := hpos_rat r₀ hr₀_mem
  -- Take `t = r₀ / 2 > 0` and `θ = -Real.arctan t ∈ (-π/2, 0)`.
  let t : ℝ := r₀ / 2
  have ht_pos : 0 < t := half_pos hr₀_pos
  have ht_lt_r₀ : t < r₀ := half_lt_self hr₀_pos
  let θ : ℝ := -Real.arctan t
  have hcos_pos : 0 < Real.cos θ := by
    rw [show θ = -Real.arctan t from rfl, Real.cos_neg]
    exact Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
  have hsin_eq : -Real.sin θ = t * Real.cos θ := by
    rw [show θ = -Real.arctan t from rfl, Real.sin_neg, neg_neg, Real.cos_neg]
    have htan : Real.tan (Real.arctan t) = t := Real.tan_arctan t
    rw [Real.tan_eq_sin_div_cos] at htan
    have hc : Real.cos (Real.arctan t) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan t,
        Real.arctan_lt_pi_div_two t⟩).ne'
    exact (div_eq_iff hc).mp htan
  have hrot_x : ∀ p : EuclideanSpace ℝ (Fin 2), (rot2 θ p) 0 = Real.cos θ * (p 0 + t * p 1) := by
    intro p
    rw [rot2_apply_zero]
    linear_combination p 1 * hsin_eq
  -- Strict preservation of `a 0 < b 0` for all `a, b ∈ S`.
  have hpres : ∀ a ∈ S, ∀ b ∈ S, a 0 < b 0 → (rot2 θ a) 0 < (rot2 θ b) 0 := by
    intro a ha b hb hab
    rw [hrot_x, hrot_x]
    refine mul_lt_mul_of_pos_left ?_ hcos_pos
    have hpair : (a, b) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    have hrat_mem : (b 0 - a 0) / (1 + |b 1 - a 1|) ∈ insert (1 : ℝ) ratios :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a, b), hpair, rfl⟩)
    have hr_le : r₀ ≤ (b 0 - a 0) / (1 + |b 1 - a 1|) := hr₀_min _ hrat_mem
    have hden_pos : 0 < 1 + |b 1 - a 1| := by positivity
    have h1 : t * (1 + |b 1 - a 1|) < b 0 - a 0 := by
      have := mul_lt_mul_of_pos_right (ht_lt_r₀.trans_le hr_le) hden_pos
      rwa [div_mul_cancel₀ _ hden_pos.ne'] at this
    have h2 : t * (a 1 - b 1) ≤ t * |b 1 - a 1| := by
      refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
      calc a 1 - b 1 ≤ |a 1 - b 1| := le_abs_self _
        _ = |b 1 - a 1| := abs_sub_comm _ _
    linarith
  refine ⟨θ, ?_, ?_, ?_⟩
  · rw [distinctX_iff]
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h ↦ huv (congrArg (rot2 θ) h)
    rcases lt_trichotomy (a 0) (b 0) with hlt | heq | hgt
    · exact (hpres a (hQ_sub_S ha) b (hQ_sub_S hb) hlt).ne
    · have hy : a 1 ≠ b 1 := fun h1 ↦ hab (pt_ext heq h1)
      rw [hrot_x, hrot_x, heq]
      intro hEq
      have h1 := mul_left_cancel₀ hcos_pos.ne' hEq
      have h2 : t * a 1 = t * b 1 := by linarith
      exact hy (mul_left_cancel₀ ht_pos.ne' h2)
    · exact (hpres b (hQ_sub_S hb) a (hQ_sub_S ha) hgt).ne'
  · intro q hq
    rcases eq_or_lt_of_le (hlmin q hq).1 with heq | hlt
    · rw [hrot_x, hrot_x, heq]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left ((hlmin q hq).2 heq.symm) ht_pos.le) _)
        hcos_pos.le
    · exact (hpres l (hQ_sub_S hlQ) q (hQ_sub_S hq) hlt).le
  · intro w hw hlt
    exact hpres w (hH_sub_S w hw) l (hQ_sub_S hlQ) hlt

/-- **Corollary 1 (`\label{26-cor}`, `main.tex:289-298`)**:
Let `Q` be a set of at least `22` points in the plane and let `l ∈ Q` be its lexicographically
leftmost point (`∀ q ∈ Q, l 0 ≤ q 0 ∧ (q 0 = l 0 → l 1 ≤ q 1)`). Then there exists a noncrossing
covering path for `Q` with `|Q| - 2` edges lying in `{z | l 0 ≤ z 0}` with `l` as its starting
endpoint. -/
theorem covering_path_22_cor {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcard : 22 ≤ Q.card) {l : EuclideanSpace ℝ (Fin 2)} (hlQ : l ∈ Q)
    (hlmin : ∀ q ∈ Q, l 0 ≤ q 0 ∧ (q 0 = l 0 → l 1 ≤ q 1)) :
    ∃ δ : PolygonalPath (Q.card - 2),
      δ.IsNoncrossing ∧ δ.Covers Q ∧ δ.startPt = l ∧
      δ.pointSet ⊆ {z : EuclideanSpace ℝ (Fin 2) | l 0 ≤ z 0} := by
  classical
  obtain ⟨θ, hdx_rot, hlmin_rot, hpres_hull⟩ := exists_small_neg_rot2 hlQ hlmin
  let Qr := Q.image (rot2 θ)
  have hQr_card : Qr.card = Q.card := Finset.card_image_of_injective _ (rot2 θ).injective
  have hQr_ne : Qr.Nonempty := ⟨rot2 θ l, Finset.mem_image_of_mem _ hlQ⟩
  obtain ⟨rmax, hrmax_mem, hrmax_ge⟩ := Finset.exists_max_image Qr (fun q ↦ q 0) hQr_ne
  let xr : ℝ := rmax 0 + 1
  -- Pick `Y` so `r_rot = mkPt xr Y` is non-collinear with every pair of distinct points in `Qr`.
  let badY : Finset ℝ :=
    (Qr ×ˢ Qr).image (fun ab ↦ ab.1 1 + (ab.2 1 - ab.1 1) * (xr - ab.1 0) / (ab.2 0 - ab.1 0))
  have hinf : ((Set.univ : Set ℝ) \ (badY : Set ℝ)).Infinite :=
    Set.infinite_univ.sdiff badY.finite_toSet
  obtain ⟨Y, _, hY_not_bad⟩ := hinf.nonempty
  let r_rot : EuclideanSpace ℝ (Fin 2) := mkPt xr Y
  have hr_gt : ∀ q ∈ Qr, q 0 < r_rot 0 := fun q hq ↦ by
    have := hrmax_ge q hq
    simp only [r_rot, mkPt_zero, xr]; linarith
  have hr_notQr : r_rot ∉ Qr := fun h ↦ (hr_gt r_rot h).false
  have hr_noncol : ∀ a ∈ Qr, ∀ b ∈ Qr, a ≠ b → orient2 a b r_rot ≠ 0 := by
    intro a ha b hb hab hor
    have hdx_ab : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr (hdx_rot.ne_x ha hb hab).symm
    rw [orient2_eq] at hor
    simp only [r_rot, mkPt_zero, mkPt_one] at hor
    have hY_eq : Y = a 1 + (b 1 - a 1) * (xr - a 0) / (b 0 - a 0) := by
      have : (b 0 - a 0) * (Y - a 1) = (b 1 - a 1) * (xr - a 0) := by linarith
      have hdiv : Y - a 1 = (b 1 - a 1) * (xr - a 0) / (b 0 - a 0) :=
        (eq_div_iff hdx_ab).mpr (by linarith)
      linarith
    exact hY_not_bad (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hY_eq.symm⟩))
  let Pr := insert r_rot Qr
  have hPr_card : Pr.card = Q.card + 1 := by
    rw [Finset.card_insert_of_notMem hr_notQr, hQr_card]
  have hPr_dx : DistinctX Pr := by
    rw [distinctX_iff]
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · exact (hr_gt b hb').ne'
    · exact (hr_gt a ha').ne
    · exact hdx_rot.ne_x ha' hb' hab
  have hl_Pr : rot2 θ l ∈ Pr := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hlQ)
  have hr_Pr : r_rot ∈ Pr := Finset.mem_insert_self _ _
  have hlmin_Pr : ∀ q ∈ Pr, (rot2 θ l) 0 ≤ q 0 := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact (hr_gt (rot2 θ l) (Finset.mem_image_of_mem _ hlQ)).le
    · rcases Finset.mem_image.mp hq' with ⟨w, hw, rfl⟩
      exact hlmin_rot w hw
  have hrmax_Pr : ∀ q ∈ Pr, q 0 ≤ r_rot 0 := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact le_rfl
    · exact (hr_gt q hq').le
  obtain ⟨m, δ', hm2, hlen', hnc', hcov', hs', he', hsub', hhull', _, hpen'⟩ :=
    covering_path_23_core hPr_dx (by omega : 23 ≤ Pr.card) hl_Pr hr_Pr hlmin_Pr hrmax_Pr
  have hPr_er : Pr.erase r_rot = Qr := Finset.erase_insert hr_notQr
  rw [hPr_er] at hhull' hpen'
  -- Drop the final edge `u → r_rot` to obtain `δ_init` covering `Qr` with `m ≤ Q.card - 2` edges.
  let δ_init : PolygonalPath m := δ'.init
  have hinit_nc : δ_init.IsNoncrossing := hnc'.init
  have hinit_cov : δ_init.Covers Qr := by
    rw [PolygonalPath.covers_iff]
    intro q hq
    have hq_pts : q ∈ δ'.pointSet :=
      (PolygonalPath.covers_iff _ _).mp hcov' (Finset.mem_insert_of_mem hq)
    rw [PolygonalPath.pointSet_init_union_last] at hq_pts
    rcases hq_pts with h1 | h2
    · exact h1
    · by_cases hqu : q = δ'.init.endPt
      · rw [hqu, PolygonalPath.endPt_eq]; exact PolygonalPath.vert_mem_pointSet _ _
      · exfalso
        have huQr : δ'.init.endPt ∈ Qr := by simpa [PolygonalPath.init_endPt] using hpen'
        have hor0 : orient2 δ'.init.endPt q r_rot = 0 := by
          rw [he'] at h2
          have h0 := orient2_eq_zero_of_mem_segment (orient2_self_outer δ'.init.endPt r_rot)
            (orient2_self_right δ'.init.endPt r_rot) h2
          rw [orient2_eq] at h0 ⊢; linarith
        exact hr_noncol δ'.init.endPt huQr q hq (Ne.symm hqu) hor0
  -- Rotate `δ_init` back by `-θ`.
  let invRot := (rot2 θ).symm
  let δ_back : PolygonalPath m := δ_init.map invRot
  have hback_nc : δ_back.IsNoncrossing :=
    hinit_nc.map_affine invRot.toAffineEquiv.toAffineMap invRot.injective
  have hback_start : δ_back.startPt = l := by
    simp only [δ_back, δ_init, PolygonalPath.map_startPt, PolygonalPath.init_startPt, hs', invRot]
    exact (rot2 θ).symm_apply_apply l
  have hback_cov : δ_back.Covers Q := by
    have hps : δ_back.pointSet = invRot '' δ_init.pointSet :=
      PolygonalPath.pointSet_map_affine invRot.toAffineEquiv.toAffineMap δ_init
    rw [PolygonalPath.covers_iff, hps]
    intro q hq
    exact ⟨rot2 θ q, (PolygonalPath.covers_iff _ _).mp hinit_cov (Finset.mem_image_of_mem _ hq),
      (rot2 θ).symm_apply_apply q⟩
  have hback_right : δ_back.pointSet ⊆ {z : EuclideanSpace ℝ (Fin 2) | l 0 ≤ z 0} := by
    have hverts_ge : ∀ i : Fin (m + 1), l 0 ≤ (δ_back.verts i) 0 := by
      intro i
      have hi_ne : i.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last i).ne
      have hv_hull : δ'.verts i.castSucc ∈ lineInterHull Qr := hhull' i.castSucc hi_ne
      rw [← image_rot2_lineInterHull θ Q] at hv_hull
      rcases hv_hull with ⟨w, hw_hull, hweq⟩
      have hv_eq : δ_back.verts i = w := by
        simp only [δ_back, δ_init, PolygonalPath.map_verts, PolygonalPath.init_verts, invRot]
        rw [← hweq, (rot2 θ).symm_apply_apply]
      rw [hv_eq]
      by_contra hlt; push Not at hlt
      have hrot_lt : (rot2 θ w) 0 < (rot2 θ l) 0 := hpres_hull w hw_hull hlt
      have hv_mem : δ'.verts i.castSucc ∈ δ'.pointSet := PolygonalPath.vert_mem_pointSet _ _
      have hv_strip := mem_vStrip_iff.mp (hsub' hv_mem)
      linarith [hweq ▸ hv_strip.1]
    intro z hz
    rw [PolygonalPath.mem_pointSet_iff] at hz
    rcases hz with ⟨i, rfl⟩ | ⟨i, hseg⟩
    · exact hverts_ge i
    · rcases hseg with ⟨s, t, hs, ht, hst, rfl⟩
      change l 0 ≤ (s • δ_back.verts i.castSucc + t • δ_back.verts i.succ) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : s * l 0 ≤ s * (δ_back.verts i.castSucc) 0 :=
        mul_le_mul_of_nonneg_left (hverts_ge i.castSucc) hs
      have h2 : t * l 0 ≤ t * (δ_back.verts i.succ) 0 :=
        mul_le_mul_of_nonneg_left (hverts_ge i.succ) ht
      linarith [show s * l 0 + t * l 0 = l 0 by rw [← add_mul, hst, one_mul]]
  -- Subdivide `δ_back` from `m` edges to exact `Q.card - 2` edges.
  obtain ⟨δ_fin, hfin_nc, hfin_s, _, hfin_pts⟩ :=
    PolygonalPath.exists_subdivide_eq (by omega : 1 ≤ m) (by omega : m ≤ Q.card - 2) δ_back hback_nc
  refine ⟨δ_fin, hfin_nc, ?_, hfin_s.trans hback_start, hfin_pts ▸ hback_right⟩
  rw [PolygonalPath.covers_iff, hfin_pts]
  exact (PolygonalPath.covers_iff _ _).mp hback_cov

end Lemma2AndCor1

/-! ### Strip Decomposition, Theorem 1, and Corollary 2 -/

section Theorem1AndCor2

/-- Exact value of `⌈(21 * n : ℝ) / 22⌉₊` in terms of `q = n / 22` and `r = n % 22`. -/
private lemma ceil_21_div_22_eq (n : ℕ) :
    ⌈(21 * (n : ℝ)) / 22⌉₊ = 21 * (n / 22) + n % 22 := by
  have hdiv : n = 22 * (n / 22) + n % 22 := (Nat.div_add_mod n 22).symm
  have hmod : n % 22 < 22 := Nat.mod_lt n (by norm_num)
  by_cases hr0 : n % 22 = 0
  · have hEq : (21 * (n : ℝ)) / 22 = ((21 * (n / 22) : ℕ) : ℝ) := by
      have hn : (n : ℝ) = 22 * ((n / 22 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n = 22 * (n / 22))
      rw [hn]; push_cast; ring
    rw [hEq, Nat.ceil_natCast, hr0, add_zero]
  · refine le_antisymm ?_ ?_
    · rw [Nat.ceil_le]
      have hn : (n : ℝ) = 22 * ((n / 22 : ℕ) : ℝ) + ((n % 22 : ℕ) : ℝ) := by exact_mod_cast hdiv
      rw [hn]; push_cast; linarith
    · by_contra hlt; push Not at hlt
      have hle : ⌈(21 * (n : ℝ)) / 22⌉₊ ≤ 21 * (n / 22) + n % 22 - 1 := by omega
      have h1 : (21 * (n : ℝ)) / 22 ≤ ((21 * (n / 22) + n % 22 - 1 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hle)
      have hn : (n : ℝ) = 22 * ((n / 22 : ℕ) : ℝ) + ((n % 22 : ℕ) : ℝ) := by exact_mod_cast hdiv
      have h2 : ((21 * (n / 22) + n % 22 - 1 : ℕ) : ℝ) =
          21 * ((n / 22 : ℕ) : ℝ) + ((n % 22 : ℕ) : ℝ) - 1 := by
        have hpos : 1 ≤ 21 * (n / 22) + n % 22 := by omega
        rw [Nat.cast_sub hpos]; push_cast; rfl
      have hmod' : ((n % 22 : ℕ) : ℝ) < 22 := by exact_mod_cast hmod
      rw [hn, h2] at h1
      linarith

/-- Helper: given a strictly `x`-increasing sequence `v : Fin n → ℝ²` and `q : ℕ` with
`22 * q < n`, constructs a noncrossing path from `v 0` to `v ⟨22 * q, _⟩` with `21 * q` edges
covering `{v i | i.1 ≤ 22 * q}`, contained in `vStrip ((v 0) 0) ((v ⟨22 * q, _⟩) 0)`, such that
every vertex other than vertex `0` has `x`-coordinate strictly larger than `(v 0) 0`, and every
vertex other than the last has `x`-coordinate strictly smaller than `(v ⟨22 * q, _⟩) 0`. -/
private lemma strip_prefix_path {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 2))
    (hv : StrictMono (fun i ↦ (v i) 0)) :
    ∀ (q : ℕ) (hq : 22 * q < n),
      ∃ δ : PolygonalPath (21 * q),
        δ.IsNoncrossing ∧
        (∀ i : Fin n, i.1 ≤ 22 * q → v i ∈ δ.pointSet) ∧
        δ.startPt = v ⟨0, by omega⟩ ∧
        δ.endPt = v ⟨22 * q, hq⟩ ∧
        δ.pointSet ⊆ vStrip ((v ⟨0, by omega⟩) 0) ((v ⟨22 * q, hq⟩) 0) ∧
        (∀ j : Fin (21 * q + 1), j ≠ 0 → (v ⟨0, by omega⟩) 0 < (δ.verts j) 0) ∧
        (∀ j : Fin (21 * q + 1), j ≠ Fin.last (21 * q) →
          (δ.verts j) 0 < (v ⟨22 * q, hq⟩) 0) := by
  classical
  intro q
  induction q with
  | zero =>
    intro hq
    refine ⟨PolygonalPath.singletonPath (v ⟨0, hq⟩), PolygonalPath.isNoncrossing_singletonPath _,
      ?_, by simp, by simp, ?_, ?_, ?_⟩
    · intro i hi
      have hi0 : i = ⟨0, hq⟩ := Fin.ext (by simp only; omega)
      rw [hi0, PolygonalPath.pointSet_singletonPath]; exact Set.mem_singleton _
    · rw [PolygonalPath.pointSet_singletonPath, Set.singleton_subset_iff, mem_vStrip_iff]
      exact ⟨le_rfl, le_rfl⟩
    · intro j hj; exfalso; exact hj (Fin.ext (by have := j.2; simp only [Fin.val_zero]; omega))
    · intro j hj; exfalso; exact hj (Fin.ext (by have := j.2; simp only [Fin.val_last]; omega))
  | succ q ih =>
    intro hq
    have hq_prev : 22 * q < n := by omega
    obtain ⟨δ₁, hnc₁, hcov₁, hs₁, he₁, hsub₁, hgt₁, hlt₁⟩ := ih hq_prev
    -- Build the `23`-point strip `S = {v (22*q + k) | k ∈ Fin 23}`.
    let f : Fin 23 → EuclideanSpace ℝ (Fin 2) := fun k ↦ v ⟨22 * q + k.1, by omega⟩
    have hf_mono : StrictMono (fun k ↦ (f k) 0) := fun a b hab ↦
      hv (Fin.mk_lt_mk.mpr (by omega))
    have hf_inj : Function.Injective f := fun a b hEq ↦ by
      rcases lt_trichotomy a b with h | rfl | h
      · exact ((hf_mono h).ne (congrArg (· 0) hEq)).elim
      · rfl
      · exact ((hf_mono h).ne' (congrArg (· 0) hEq)).elim
    let S : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image f
    have hS_card : S.card = 23 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hS_dx : DistinctX S := by
      rw [distinctX_iff]
      intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨ia, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨ib, _, rfl⟩
      rcases lt_trichotomy ia ib with h | rfl | h
      · exact (hf_mono h).ne
      · exact (hab rfl).elim
      · exact (hf_mono h).ne'
    let ls := f 0
    let rs := f (Fin.last 22)
    have hls_eq : ls = v ⟨22 * q, hq_prev⟩ :=
      congrArg v (Fin.ext (by simp only [Fin.val_zero]; omega))
    have hrs_eq : rs = v ⟨22 * (q + 1), hq⟩ :=
      congrArg v (Fin.ext (by simp only [Fin.val_last]; omega))
    have hlsS : ls ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    have hrsS : rs ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.last 22))
    have hlminS : ∀ p ∈ S, ls 0 ≤ p 0 := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
      exact hf_mono.monotone (Fin.zero_le k)
    have hrmaxS : ∀ p ∈ S, p 0 ≤ rs 0 := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
      exact hf_mono.monotone (Fin.le_last k)
    obtain ⟨m₂, δ₂_raw, hm₂, hlen₂, hnc₂_raw, hcov₂_raw, hs₂_raw, he₂_raw, hsub₂_raw, _, hsand₂,
      _⟩ :=
      covering_path_23_core hS_dx (by omega : 23 ≤ S.card) hlsS hrsS hlminS hrmaxS
    -- Subdivide `δ₂_raw` from `m₂ + 1` to exact `21` edges, keeping strict `x`-bounds!
    have hraw_gt : ∀ j : Fin (m₂ + 2), j ≠ 0 → ls 0 < (δ₂_raw.verts j) 0 := by
      intro j hj0
      by_cases hjl : j = Fin.last (m₂ + 1)
      · rw [hjl, ← PolygonalPath.endPt_eq, he₂_raw]
        exact hf_mono (by decide : (0 : Fin 23) < Fin.last 22)
      · obtain ⟨q₁, hq₁, _, _, hle₁, _⟩ := hsand₂ j hj0 hjl
        have hq₁S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _) hq₁
        have hq₁_ne : q₁ ≠ ls := (Finset.mem_erase.mp (Finset.mem_erase.mp hq₁).2).1
        exact (lt_of_le_of_ne (hlminS q₁ hq₁S) (hS_dx.ne_x hlsS hq₁S hq₁_ne.symm)).trans_le hle₁
    have hraw_lt : ∀ j : Fin (m₂ + 2), j ≠ Fin.last (m₂ + 1) → (δ₂_raw.verts j) 0 < rs 0 := by
      intro j hjl
      by_cases hj0 : j = 0
      · rw [hj0, ← PolygonalPath.startPt_eq, hs₂_raw]
        exact hf_mono (by decide : (0 : Fin 23) < Fin.last 22)
      · obtain ⟨_, _, q₂, hq₂, _, hle₂⟩ := hsand₂ j hj0 hjl
        have hq₂S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _) hq₂
        have hq₂_ne : q₂ ≠ rs := (Finset.mem_erase.mp hq₂).1
        exact hle₂.trans_lt (lt_of_le_of_ne (hrmaxS q₂ hq₂S) (hS_dx.ne_x hq₂S hrsS hq₂_ne))
    -- Note: subdividing `δ₂_raw` only adds midpoints of existing edges, preserving strict
    -- `x`-bounds!
    -- Even better: show `δ₂_raw.pointSet ⊆ {z | ls 0 ≤ z 0 ∧ z 0 ≤ rs 0}` and `δ₂_raw.relInterior`
    -- lies in `{z | ls 0 < z 0 ∧ z 0 < rs 0}`, which transfers verbatim through `pointSet`
    -- equality!
    have hraw_rel_bounds : ∀ z ∈ δ₂_raw.pointSet, (z ≠ ls → ls 0 < z 0) ∧ (z ≠ rs →
      z 0 < rs 0) := by
      intro z hz
      rw [PolygonalPath.mem_pointSet_iff] at hz
      constructor
      · intro hzls
        rcases hz with ⟨j, rfl⟩ | ⟨j, hseg⟩
        · exact hraw_gt j (fun hj0 ↦ hzls (by rw [hj0, ← PolygonalPath.startPt_eq, hs₂_raw]))
        · have h1 : ls 0 ≤ (δ₂_raw.verts j.castSucc) 0 :=
            (mem_vStrip_iff.mp (hsub₂_raw (PolygonalPath.vert_mem_pointSet _ _))).1
          have h2 : ls 0 < (δ₂_raw.verts j.succ) 0 := hraw_gt j.succ (Fin.succ_ne_zero j)
          rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          by_cases hb0 : b = 0
          · subst hb0
            have ha1 : a = 1 := by linarith
            subst ha1
            have hj0 : j.castSucc ≠ 0 := fun h ↦ hzls (by
              simp [h, ← PolygonalPath.startPt_eq, hs₂_raw])
            have := hraw_gt j.castSucc hj0
            linarith
          · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
            have hm1 : a * ls 0 ≤ a * (δ₂_raw.verts j.castSucc) 0 :=
              mul_le_mul_of_nonneg_left h1 ha
            have hm2 : b * ls 0 < b * (δ₂_raw.verts j.succ) 0 :=
              mul_lt_mul_of_pos_left h2 hb_pos
            linarith [show a * ls 0 + b * ls 0 = ls 0 by rw [← add_mul, hab, one_mul]]
      · intro hzrs
        rcases hz with ⟨j, rfl⟩ | ⟨j, hseg⟩
        · exact hraw_lt j (fun hjl ↦ hzrs (by rw [hjl, ← PolygonalPath.endPt_eq, he₂_raw]))
        · have h1 : (δ₂_raw.verts j.castSucc) 0 < rs 0 :=
          hraw_lt j.castSucc (Fin.castSucc_lt_last j).ne
          have h2 : (δ₂_raw.verts j.succ) 0 ≤ rs 0 :=
            (mem_vStrip_iff.mp (hsub₂_raw (PolygonalPath.vert_mem_pointSet _ _))).2
          rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          by_cases ha0 : a = 0
          · subst ha0
            have hb1 : b = 1 := by linarith
            subst hb1
            have hjl : j.succ ≠ Fin.last (m₂ + 1) := fun h ↦ hzrs (by
              simp [h, ← PolygonalPath.endPt_eq, he₂_raw])
            have := hraw_lt j.succ hjl
            linarith
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have hm1 : a * (δ₂_raw.verts j.castSucc) 0 < a * rs 0 :=
              mul_lt_mul_of_pos_left h1 ha_pos
            have hm2 : b * (δ₂_raw.verts j.succ) 0 ≤ b * rs 0 :=
              mul_le_mul_of_nonneg_left h2 hb
            linarith [show a * rs 0 + b * rs 0 = rs 0 by rw [← add_mul, hab, one_mul]]
    have hlen21 : m₂ + 1 ≤ 21 := by omega
    obtain ⟨δ₂, hnc₂, hs₂, he₂, hpts₂⟩ :=
      PolygonalPath.exists_subdivide_eq (by omega : 1 ≤ m₂ + 1) hlen21 δ₂_raw hnc₂_raw
    have hjoin : δ₁.endPt = δ₂.startPt := by rw [he₁, hs₂, hs₂_raw, hls_eq]
    have hsub₂ : δ₂.pointSet ⊆ vStrip (ls 0) (rs 0) := hpts₂ ▸ hsub₂_raw
    -- Intersection of `δ₁.pointSet` and `δ₂.pointSet` is `{ls}`.
    have hinter : δ₁.pointSet ∩ δ₂.pointSet = {δ₁.endPt} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz₁, hz₂⟩
        have h1 : z 0 ≤ ls 0 := by rw [hls_eq]; exact (mem_vStrip_iff.mp (hsub₁ hz₁)).2
        have h2 : z ≠ ls → ls 0 < z 0 := (hraw_rel_bounds z (hpts₂ ▸ hz₂)).1
        by_contra hne
        rw [he₁, ← hls_eq] at hne
        linarith [h2 hne]
      · rintro rfl
        exact ⟨PolygonalPath.endPt_eq δ₁ ▸ PolygonalPath.vert_mem_pointSet _ _,
          hjoin ▸ PolygonalPath.startPt_eq δ₂ ▸ PolygonalPath.vert_mem_pointSet _ _⟩
    let δ := (δ₁.concat δ₂).cast (by omega : 21 * q + 21 = 21 * (q + 1))
    refine ⟨δ, (hnc₁.concat hnc₂ hjoin hinter.subset).cast _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [show δ.pointSet = δ₁.pointSet ∪ δ₂.pointSet by
        simp only [δ, PolygonalPath.pointSet_cast, PolygonalPath.pointSet_concat _ _ hjoin]]
      by_cases hi1 : i.1 ≤ 22 * q
      · exact Or.inl (hcov₁ i hi1)
      · right
        rw [hpts₂]
        have hk : i.1 - 22 * q < 23 := by omega
        have hv_eq : v i = f ⟨i.1 - 22 * q, hk⟩ := congrArg v (Fin.ext (by dsimp only; omega))
        rw [hv_eq]
        exact (PolygonalPath.covers_iff _ _).mp hcov₂_raw
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · simp only [δ, PolygonalPath.cast_startPt, PolygonalPath.concat_startPt, hs₁]
    · simp only [δ, PolygonalPath.cast_endPt, PolygonalPath.concat_endPt _ _ hjoin,
        he₂, he₂_raw, hrs_eq]
    · intro z hz
      rw [show δ.pointSet = δ₁.pointSet ∪ δ₂.pointSet by
        simp only [δ, PolygonalPath.pointSet_cast, PolygonalPath.pointSet_concat _ _ hjoin]] at hz
      have h0_le : (v ⟨0, by omega⟩) 0 ≤ ls 0 := by
        rw [hls_eq]; exact hv.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hls_le_rs : ls 0 ≤ rs 0 := by
        rw [hls_eq, hrs_eq]; exact hv.monotone (Fin.mk_le_mk.mpr (by omega))
      rw [mem_vStrip_iff]
      rcases hz with hz₁ | hz₂
      · have h1 := mem_vStrip_iff.mp (hsub₁ hz₁)
        rw [← hls_eq] at h1
        exact ⟨h1.1, h1.2.trans (hrs_eq ▸ hls_le_rs)⟩
      · have h2 := mem_vStrip_iff.mp (hsub₂ hz₂)
        exact ⟨h0_le.trans h2.1, hrs_eq ▸ h2.2⟩
    · intro j hj0
      set j' : Fin (21 * q + 21 + 1) := Fin.cast (by omega) j
      have hj'_val : j'.1 = j.1 := Fin.val_cast _ j
      have hv_cast : δ.verts j = (δ₁.concat δ₂).verts j' := PolygonalPath.cast_verts _ _ j
      rw [hv_cast]
      by_cases hle : j.1 ≤ 21 * q
      · rw [PolygonalPath.concat_verts_le _ _ j' (by omega)]
        have hj0' : (⟨j'.1, by omega⟩ : Fin (21 * q + 1)) ≠ 0 := fun h ↦
          hj0 (Fin.ext (by have := congrArg Fin.val h; simp only [Fin.val_zero] at this ⊢; omega))
        exact hgt₁ _ hj0'
      · rw [PolygonalPath.concat_verts_ge _ _ hjoin j' (by omega)]
        have hj2 : (⟨j'.1 - 21 * q, by omega⟩ : Fin 22) ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
        have hne_ls : δ₂.verts ⟨j'.1 - 21 * q, by omega⟩ ≠ ls := fun hEq ↦ by
          have h0 : δ₂.verts 0 = ls := (PolygonalPath.startPt_eq δ₂).symm.trans (hs₂.trans hs₂_raw)
          exact hj2 (((PolygonalPath.isNoncrossing_iff _).mp hnc₂).1 (hEq.trans h0.symm))
        have h0_le : (v ⟨0, by omega⟩) 0 ≤ ls 0 := by
          rw [hls_eq]; exact hv.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
        exact h0_le.trans_lt
          ((hraw_rel_bounds _ (hpts₂ ▸ PolygonalPath.vert_mem_pointSet _ _)).1 hne_ls)
    · intro j hjl
      set j' : Fin (21 * q + 21 + 1) := Fin.cast (by omega) j
      have hj'_val : j'.1 = j.1 := Fin.val_cast _ j
      have hv_cast : δ.verts j = (δ₁.concat δ₂).verts j' := PolygonalPath.cast_verts _ _ j
      rw [hv_cast]
      by_cases hle : j.1 ≤ 21 * q
      · rw [PolygonalPath.concat_verts_le _ _ j' (by omega)]
        have hls_lt : ls 0 < rs 0 := hf_mono (by decide : (0 : Fin 23) < Fin.last 22)
        have h1 : (δ₁.verts ⟨j'.1, by omega⟩) 0 ≤ ls 0 := by
          rw [hls_eq]
          exact (mem_vStrip_iff.mp (hsub₁ (PolygonalPath.vert_mem_pointSet _ _))).2
        exact hrs_eq ▸ h1.trans_lt hls_lt
      · rw [PolygonalPath.concat_verts_ge _ _ hjoin j' (by omega)]
        have hjl2 : (⟨j'.1 - 21 * q, by omega⟩ : Fin 22) ≠ Fin.last 21 := fun h ↦ by
          have := congrArg Fin.val h
          simp only [Fin.val_last] at this
          exact hjl (Fin.ext (by simp only [Fin.val_last]; omega))
        have hne_rs : δ₂.verts ⟨j'.1 - 21 * q, by omega⟩ ≠ rs := fun hEq ↦ by
          have h1 : δ₂.verts (Fin.last 21) = rs :=
            (PolygonalPath.endPt_eq δ₂).symm.trans (he₂.trans he₂_raw)
          exact hjl2 (((PolygonalPath.isNoncrossing_iff _).mp hnc₂).1 (hEq.trans h1.symm))
        exact hrs_eq ▸
          (hraw_rel_bounds _ (hpts₂ ▸ PolygonalPath.vert_mem_pointSet _ _)).2 hne_rs

/-- An `x`-monotone polygonal path along a strictly `x`-increasing sequence
`w : Fin (m + 1) → ℝ²`. -/
private lemma xMonotone_chain_path {m : ℕ} (w : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hw : StrictMono (fun i ↦ (w i) 0)) :
    ∃ δ : PolygonalPath m,
      δ.IsNoncrossing ∧ δ.startPt = w 0 ∧ δ.endPt = w (Fin.last m) ∧
      (∀ i : Fin (m + 1), w i ∈ δ.pointSet) ∧
      δ.pointSet ⊆ vStrip ((w 0) 0) ((w (Fin.last m)) 0) ∧
      (∀ i : Fin (m + 1), δ.verts i = w i) := by
  let δ : PolygonalPath m := ⟨w⟩
  have hnc : δ.IsNoncrossing :=
    isNoncrossing_of_strictMono_linear δ (EuclideanSpace.proj (0 : Fin 2)).toLinearMap hw
  refine ⟨δ, hnc, PolygonalPath.startPt_eq δ, PolygonalPath.endPt_eq δ,
    fun i ↦ PolygonalPath.vert_mem_pointSet δ i, ?_, fun _ ↦ rfl⟩
  intro z hz
  rw [PolygonalPath.mem_pointSet_iff] at hz
  rw [mem_vStrip_iff]
  rcases hz with ⟨i, rfl⟩ | ⟨i, hseg⟩
  · exact ⟨hw.monotone (Fin.zero_le i), hw.monotone (Fin.le_last i)⟩
  · have h1 := x_bounds_of_mem_segment (hw Fin.castSucc_lt_succ).le hseg
    exact ⟨(hw.monotone (Fin.zero_le _)).trans h1.1, h1.2.trans (hw.monotone (Fin.le_last _))⟩

/-- **Theorem 1 (`\label{path-thr}`, `main.tex:301-326`)**:
Every finite set `P` of `n = P.card` points in the plane admits a noncrossing covering path with
at most `⌈21n/22⌉ - 1` edges. -/
theorem covering_path_bound (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ m ≤ ⌈(21 * (P.card : ℝ)) / 22⌉₊ - 1,
      ∃ δ : PolygonalPath m, δ.IsNoncrossing ∧ δ.Covers P := by
  classical
  by_cases h0 : P.card = 0
  · refine ⟨0, Nat.zero_le _, PolygonalPath.singletonPath (mkPt 0 0),
      PolygonalPath.isNoncrossing_singletonPath _, ?_⟩
    rw [Finset.card_eq_zero.mp h0, PolygonalPath.covers_iff]; simp
  obtain ⟨θ, hdx_rot⟩ := exists_rot2_distinctX P
  let Pr := P.image (rot2 θ)
  have hcard_eq : Pr.card = P.card := Finset.card_image_of_injective _ (rot2 θ).injective
  suffices hrot : ∃ m ≤ ⌈(21 * (Pr.card : ℝ)) / 22⌉₊ - 1,
      ∃ δ : PolygonalPath m, δ.IsNoncrossing ∧ δ.Covers Pr by
    obtain ⟨m, hm, δ, hnc, hcov⟩ := hrot
    let inv := (rot2 θ).symm
    have hps : (δ.map inv).pointSet = inv '' δ.pointSet :=
      PolygonalPath.pointSet_map_affine inv.toAffineEquiv.toAffineMap δ
    refine ⟨m, hcard_eq ▸ hm, δ.map inv,
      hnc.map_affine inv.toAffineEquiv.toAffineMap inv.injective, ?_⟩
    rw [PolygonalPath.covers_iff, hps]
    intro p hp
    exact ⟨rot2 θ p, (PolygonalPath.covers_iff _ _).mp hcov (Finset.mem_image_of_mem _ hp),
      (rot2 θ).symm_apply_apply p⟩
  -- Sort `Pr` strictly by `x`-coordinate.
  let leX : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Bool :=
    fun a b ↦ decide (a 0 ≤ b 0)
  let L := Pr.toList.mergeSort leX
  have hperm : L.Perm Pr.toList := List.mergeSort_perm Pr.toList leX
  have hL_len : L.length = Pr.card := hperm.length_eq.trans Pr.length_toList
  let v : Fin Pr.card → EuclideanSpace ℝ (Fin 2) := fun i ↦ L.get (Fin.cast hL_len.symm i)
  have hv_mem : ∀ i : Fin Pr.card, v i ∈ Pr := fun i ↦
    Finset.mem_toList.mp (hperm.mem_iff.mp (List.get_mem L _))
  have hv_mono : StrictMono (fun i ↦ (v i) 0) := by
    intro i j hij
    have hsorted : L.Pairwise (fun a b ↦ leX a b = true) :=
      List.pairwise_mergeSort (le := leX)
        (fun a b c h1 h2 ↦ decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
        (fun a b ↦ by
          rcases le_total (a 0) (b 0) with h | h
          · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
          · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h)))
        Pr.toList
    have hle : (v i) 0 ≤ (v j) 0 :=
      of_decide_eq_true (List.pairwise_iff_get.mp hsorted _ _ hij)
    have hnodup : L.Nodup := hperm.nodup_iff.mpr Pr.nodup_toList
    have hne : v i ≠ v j := fun hEq ↦ hij.ne (Fin.cast_injective hL_len.symm
      ((List.nodup_iff_injective_get.mp hnodup) hEq))
    exact lt_of_le_of_ne hle (hdx_rot.2.ne_x (hv_mem i) (hv_mem j) hne)
  have hv_surj : ∀ p ∈ Pr, ∃ i : Fin Pr.card, v i = p := by
    intro p hp
    have hmemL : p ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr hp)
    rcases List.mem_iff_get.mp hmemL with ⟨k, hk⟩
    exact ⟨Fin.cast hL_len k, by simpa [v] using hk⟩
  let n := Pr.card
  have hn_pos : 1 ≤ n := by omega
  let q := n / 22
  let r := n % 22
  have hceil : ⌈(21 * (n : ℝ)) / 22⌉₊ = 21 * q + r := ceil_21_div_22_eq n
  by_cases hr0 : r = 0
  · -- `n = 22 * q` (`q ≥ 1`): `q - 1` strips (`21*(q-1)` edges) + last 22 via Cor 1 (`20` edges).
    have hq_pos : 1 ≤ q := by omega
    have hq_lt : 22 * (q - 1) < n := by omega
    obtain ⟨δ₁, hnc₁, hcov₁, _, he₁, hsub₁, _, hlt₁⟩ := strip_prefix_path v hv_mono (q - 1) hq_lt
    let f : Fin 22 → EuclideanSpace ℝ (Fin 2) := fun k ↦ v ⟨22 * (q - 1) + k.1, by omega⟩
    have hf_mono : StrictMono (fun k ↦ (f k) 0) := fun a b hab ↦
      hv_mono (Fin.mk_lt_mk.mpr (by omega))
    have hf_inj : Function.Injective f := fun a b hEq ↦ by
      rcases lt_trichotomy a b with h | rfl | h
      · exact ((hf_mono h).ne (congrArg (· 0) hEq)).elim
      · rfl
      · exact ((hf_mono h).ne' (congrArg (· 0) hEq)).elim
    let Qlast : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image f
    have hQ_card : Qlast.card = 22 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    let llast := f 0
    have hllast_eq : llast = v ⟨22 * (q - 1), hq_lt⟩ := by simp [llast, f]
    have hllast_mem : llast ∈ Qlast := Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    have hlmin_Q : ∀ p ∈ Qlast, llast 0 ≤ p 0 ∧ (p 0 = llast 0 → llast 1 ≤ p 1) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
      refine ⟨hf_mono.monotone (Fin.zero_le k), fun hEq ↦ ?_⟩
      have hk0 : k = 0 := by
        by_contra hne
        exact (hf_mono (Fin.pos_of_ne_zero hne)).ne' hEq
      rw [hk0]
    obtain ⟨δ₂_raw, hnc₂_raw, hcov₂_raw, hs₂_raw, hright₂_raw⟩ :=
      covering_path_22_cor (by omega : 22 ≤ Qlast.card) hllast_mem hlmin_Q
    have hδ₁_lt : ∀ z ∈ δ₁.pointSet, z ≠ llast → z 0 < llast 0 := by
      intro z hz hzne
      rw [PolygonalPath.mem_pointSet_iff] at hz
      rcases hz with ⟨j, rfl⟩ | ⟨j, hseg⟩
      · exact hllast_eq ▸ hlt₁ j (fun hjl ↦ hzne (by rw [hjl, ← PolygonalPath.endPt_eq, he₁,
        hllast_eq]))
      · have h1 : (δ₁.verts j.castSucc) 0 < llast 0 :=
          hllast_eq ▸ hlt₁ j.castSucc (Fin.castSucc_lt_last j).ne
        have h2 : (δ₁.verts j.succ) 0 ≤ llast 0 :=
          hllast_eq ▸ (mem_vStrip_iff.mp (hsub₁ (PolygonalPath.vert_mem_pointSet _ _))).2
        rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases ha0 : a = 0
        · subst ha0
          have hb1 : b = 1 := by linarith
          subst hb1
          have hjl : j.succ ≠ Fin.last (21 * (q - 1)) := fun h ↦
            hzne (by simp [h, ← PolygonalPath.endPt_eq, he₁, hllast_eq])
          have := hllast_eq ▸ hlt₁ j.succ hjl
          linarith
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hm1 : a * (δ₁.verts j.castSucc) 0 < a * llast 0 :=
            mul_lt_mul_of_pos_left h1 ha_pos
          have hm2 : b * (δ₁.verts j.succ) 0 ≤ b * llast 0 :=
            mul_le_mul_of_nonneg_left h2 hb
          linarith [show a * llast 0 + b * llast 0 = llast 0 by rw [← add_mul, hab, one_mul]]
    have hjoin : δ₁.endPt = δ₂_raw.startPt := by rw [he₁, hs₂_raw, hllast_eq]
    have hinter : δ₁.pointSet ∩ δ₂_raw.pointSet = {δ₁.endPt} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz₁, hz₂⟩
        by_contra hne
        rw [he₁, ← hllast_eq] at hne
        have hlt := hδ₁_lt z hz₁ hne
        have hge : llast 0 ≤ z 0 := hright₂_raw hz₂
        linarith
      · rintro rfl
        exact ⟨PolygonalPath.endPt_eq _ ▸ PolygonalPath.vert_mem_pointSet _ _,
          hjoin ▸ PolygonalPath.startPt_eq _ ▸ PolygonalPath.vert_mem_pointSet _ _⟩
    let δ := δ₁.concat δ₂_raw
    refine ⟨21 * (q - 1) + (Qlast.card - 2), by rw [hQ_card, hceil, hr0]; omega,
      δ, hnc₁.concat hnc₂_raw hjoin hinter.subset, ?_⟩
    rw [PolygonalPath.covers_iff, PolygonalPath.pointSet_concat _ _ hjoin]
    intro p hp
    obtain ⟨i, rfl⟩ := hv_surj p hp
    by_cases hi : i.1 ≤ 22 * (q - 1)
    · exact Or.inl (hcov₁ i hi)
    · right
      have hk : i.1 - 22 * (q - 1) < 22 := by omega
      have hv_eq : v i = f ⟨i.1 - 22 * (q - 1), hk⟩ := congrArg v (Fin.ext (by dsimp only; omega))
      rw [hv_eq]
      exact (PolygonalPath.covers_iff _ _).mp hcov₂_raw
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · -- `1 ≤ r < 22`: `q` strips (`21*q` edges) + `x`-monotone tail on `r` points (`r - 1` edges).
    have hq_lt : 22 * q < n := by omega
    obtain ⟨δ₁, hnc₁, hcov₁, _, he₁, hsub₁, _, hlt₁⟩ := strip_prefix_path v hv_mono q hq_lt
    let w : Fin r → EuclideanSpace ℝ (Fin 2) := fun k ↦ v ⟨22 * q + k.1, by omega⟩
    have hw_mono : StrictMono (fun k ↦ (w k) 0) := fun a b hab ↦
      hv_mono (Fin.mk_lt_mk.mpr (by omega))
    let w' : Fin ((r - 1) + 1) → EuclideanSpace ℝ (Fin 2) := fun k ↦ w (Fin.cast (by omega) k)
    have hw'_mono : StrictMono (fun k ↦ (w' k) 0) := fun a b hab ↦ hw_mono (by simpa using hab)
    obtain ⟨δ₂, hnc₂, hs₂, _, hcov₂, hsub₂, _⟩ := xMonotone_chain_path w' hw'_mono
    have hjoin : δ₁.endPt = δ₂.startPt := by
      rw [he₁, hs₂]
      exact congrArg v (Fin.ext (by simp only [Fin.val_cast, Fin.val_zero]; omega))
    have hδ₁_lt : ∀ z ∈ δ₁.pointSet, z ≠ δ₁.endPt → z 0 < (δ₁.endPt) 0 := by
      intro z hz hzne
      rw [he₁] at hzne ⊢
      rw [PolygonalPath.mem_pointSet_iff] at hz
      rcases hz with ⟨j, rfl⟩ | ⟨j, hseg⟩
      · exact hlt₁ j (fun hjl ↦ hzne (by rw [hjl, ← PolygonalPath.endPt_eq, he₁]))
      · have h1 : (δ₁.verts j.castSucc) 0 < (v ⟨22 * q, hq_lt⟩) 0 :=
          hlt₁ j.castSucc (Fin.castSucc_lt_last j).ne
        have h2 : (δ₁.verts j.succ) 0 ≤ (v ⟨22 * q, hq_lt⟩) 0 :=
          (mem_vStrip_iff.mp (hsub₁ (PolygonalPath.vert_mem_pointSet _ _))).2
        rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases ha0 : a = 0
        · subst ha0
          have hb1 : b = 1 := by linarith
          subst hb1
          have hjl : j.succ ≠ Fin.last (21 * q) := fun h ↦
            hzne (by simp [h, ← PolygonalPath.endPt_eq, he₁])
          have := hlt₁ j.succ hjl
          linarith
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hm1 : a * (δ₁.verts j.castSucc) 0 < a * (v ⟨22 * q, hq_lt⟩) 0 :=
            mul_lt_mul_of_pos_left h1 ha_pos
          have hm2 : b * (δ₁.verts j.succ) 0 ≤ b * (v ⟨22 * q, hq_lt⟩) 0 :=
            mul_le_mul_of_nonneg_left h2 hb
          linarith [show a * (v ⟨22 * q, hq_lt⟩) 0 + b * (v ⟨22 * q, hq_lt⟩) 0 =
            (v ⟨22 * q, hq_lt⟩) 0 by rw [← add_mul, hab, one_mul]]
    have hinter : δ₁.pointSet ∩ δ₂.pointSet = {δ₁.endPt} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz₁, hz₂⟩
        by_contra hne
        have hlt := hδ₁_lt z hz₁ hne
        have hge : (w' 0) 0 ≤ z 0 := (mem_vStrip_iff.mp (hsub₂ hz₂)).1
        have hw0_eq : w' 0 = δ₁.endPt := by rw [← hs₂, ← hjoin]
        linarith [hw0_eq ▸ hge]
      · rintro rfl
        exact ⟨PolygonalPath.endPt_eq _ ▸ PolygonalPath.vert_mem_pointSet _ _,
          hjoin ▸ PolygonalPath.startPt_eq _ ▸ PolygonalPath.vert_mem_pointSet _ _⟩
    let δ := δ₁.concat δ₂
    refine ⟨21 * q + (r - 1), by rw [hceil]; omega, δ, hnc₁.concat hnc₂ hjoin hinter.subset, ?_⟩
    rw [PolygonalPath.covers_iff, PolygonalPath.pointSet_concat _ _ hjoin]
    intro p hp
    obtain ⟨i, rfl⟩ := hv_surj p hp
    by_cases hi : i.1 ≤ 22 * q
    · exact Or.inl (hcov₁ i hi)
    · right
      have hk : i.1 - 22 * q < (r - 1) + 1 := by omega
      have hv_eq : v i = w' ⟨i.1 - 22 * q, hk⟩ :=
        congrArg v (Fin.ext (by simp only [Fin.val_cast]; omega))
      rw [hv_eq]
      exact hcov₂ ⟨i.1 - 22 * q, hk⟩

/-- **Theorem 1 (asymptotic form, `main.tex:304`)**:
`π(n) ≤ (1 - 1/22) n` for all `n : ℕ`. -/
theorem coveringPathNumber_le (n : ℕ) :
    (coveringPathNumber n : ℝ) ≤ (1 - 1 / 22 : ℝ) * (n : ℝ) := by
  have hle : coveringPathNumber n ≤ ⌈(21 * (n : ℝ)) / 22⌉₊ - 1 :=
    coveringPathNumber_le_of_forall fun P hP ↦ by
      rw [← hP]; exact covering_path_bound P
  have hle' : (coveringPathNumber n : ℝ) ≤ ((⌈(21 * (n : ℝ)) / 22⌉₊ - 1 : ℕ) : ℝ) := by
    exact_mod_cast hle
  refine hle'.trans ?_
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < (21 * (n : ℝ)) / 22 := by positivity
    have hceil_pos : 1 ≤ ⌈(21 * (n : ℝ)) / 22⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have := (Nat.ceil_eq_zero.mp h0)
      linarith)
    have hlt : ((⌈(21 * (n : ℝ)) / 22⌉₊ - 1 : ℕ) : ℝ) < (21 * (n : ℝ)) / 22 := by
      have hsub : ((⌈(21 * (n : ℝ)) / 22⌉₊ - 1 : ℕ) : ℝ) = (⌈(21 * (n : ℝ)) / 22⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hceil_pos]; simp
      rw [hsub]
      by_contra hge; push Not at hge
      have hceil_le : ⌈(21 * (n : ℝ)) / 22⌉₊ ≤ ⌈(21 * (n : ℝ)) / 22⌉₊ - 1 := by
        rw [Nat.ceil_le]; linarith
      omega
    linarith

/-- Closing a noncrossing path `δ : PolygonalPath m` (`2 ≤ m`) whose internal vertices all lie
strictly below `ℓ(δ.startPt, δ.endPt)` with the single edge `δ.endPt → δ.startPt` produces a
simple `(m + 1)`-gon containing `δ.pointSet` in its boundary. -/
private lemma path_to_simple_polygon_one_close {m : ℕ} (hm : 2 ≤ m)
    {δ : PolygonalPath m} (hnc : δ.IsNoncrossing)
    (hbelow : ∀ i : Fin (m + 1), i ≠ 0 → i ≠ Fin.last m →
      orient2 δ.startPt δ.endPt (δ.verts i) < 0) :
    ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) (m + 1),
      poly.IsSimple ℝ ∧ δ.pointSet ⊆ poly.boundary ℝ := by
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) (m + 1) := ⟨δ.verts⟩
  have hinj : Function.Injective δ.verts := ((PolygonalPath.isNoncrossing_iff _).mp hnc).1
  have hnc_seg := ((PolygonalPath.isNoncrossing_iff _).mp hnc).2
  have h0_eq : δ.verts 0 = δ.startPt := (PolygonalPath.startPt_eq δ).symm
  have hl_eq : δ.verts (Fin.last m) = δ.endPt := (PolygonalPath.endPt_eq δ).symm
  have hrot_ne : ∀ i : Fin (m + 1), i ≠ finRotate (m + 1) i := by
    intro i hEq
    revert hEq
    refine Fin.lastCases (fun hEq ↦ ?_) (fun k hEq ↦ ?_) i
    · rw [finRotate_last] at hEq
      have := congrArg Fin.val hEq; simp [Fin.val_last] at this; omega
    · rw [Fin.finRotate_castSucc] at hEq
      have := congrArg Fin.val hEq; simp at this
  have hedge_eq : ∀ i : Fin (m + 1),
      poly.edgeSet ℝ i = segment ℝ (δ.verts i) (δ.verts (finRotate (m + 1) i)) := fun i ↦ by
    change affineSegment ℝ (δ.verts i) (δ.verts (finRotate (m + 1) i)) = _
    exact affineSegment_eq_segment ℝ _ _
  have hsimple : poly.IsSimple ℝ := by
    refine ⟨fun i ↦ fun hEq ↦ hrot_ne i (hinj hEq), fun i j x hij hxi hxj ↦ ?_⟩
    rw [hedge_eq] at hxi hxj
    -- Helper when the second index is `Fin.last m` and the first is `a.castSucc`.
    have hlast_case : ∀ (a : Fin m),
        x ∈ segment ℝ (δ.verts a.castSucc) (δ.verts a.succ) →
        x ∈ segment ℝ δ.endPt δ.startPt →
        (Fin.last m = finRotate (m + 1) a.castSucc ∧ x = δ.verts (Fin.last m)) ∨
        (a.castSucc = finRotate (m + 1) (Fin.last m) ∧ x = δ.verts a.castSucc) := by
      intro a hxa hxl
      have hor_x : orient2 δ.startPt δ.endPt x = 0 :=
        orient2_eq_zero_of_mem_segment (orient2_self_right _ _) (orient2_self_outer _ _) hxl
      by_cases ha0 : a.1 = 0
      · have ha_cs0 : a.castSucc = 0 := Fin.ext ha0
        have ha1_ne0 : a.succ ≠ 0 := Fin.succ_ne_zero a
        have ha1_nel : a.succ ≠ Fin.last m := fun h ↦ by
          have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
        have hor1 : orient2 δ.startPt δ.endPt (δ.verts a.succ) < 0 :=
          hbelow _ ha1_ne0 ha1_nel
        have hx_eq : x = δ.startPt := by
          by_contra hxne
          by_cases hx1 : x = δ.verts a.succ
          · rw [hx1] at hor_x; linarith
          · have hopen : x ∈ openSegment ℝ δ.startPt (δ.verts a.succ) := by
              rw [ha_cs0, h0_eq] at hxa
              have hne_s : δ.startPt ≠ δ.verts a.succ := fun h ↦ by
                rw [← h, orient2_self_outer] at hor1; exact lt_irrefl 0 hor1
              rw [openSegment_eq_segment_sdiff hne_s]
              exact ⟨hxa, by simp [hxne, hx1]⟩
            have hneg := orient2_neg_of_mem_openSegment
              (le_of_eq (orient2_self_outer δ.startPt δ.endPt)) hor1 hopen
            linarith
        refine Or.inr ⟨by rw [finRotate_last, ha_cs0], ?_⟩
        rw [ha_cs0, h0_eq]; exact hx_eq
      · by_cases hal : a.succ = Fin.last m
        · have ha_ne0 : a.castSucc ≠ 0 := fun h ↦ ha0 (by
            have := congrArg Fin.val h; simpa using this)
          have ha_nel : a.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last a).ne
          have hor0 : orient2 δ.startPt δ.endPt (δ.verts a.castSucc) < 0 :=
            hbelow _ ha_ne0 ha_nel
          have hx_eq : x = δ.endPt := by
            by_contra hxne
            by_cases hx0 : x = δ.verts a.castSucc
            · rw [hx0] at hor_x; linarith
            · have hopen : x ∈ openSegment ℝ δ.endPt (δ.verts a.castSucc) := by
                rw [hal, hl_eq, segment_symm] at hxa
                have hne_end : δ.endPt ≠ δ.verts a.castSucc := fun h ↦ by
                  rw [← h, orient2_self_right] at hor0; exact lt_irrefl 0 hor0
                rw [openSegment_eq_segment_sdiff hne_end]
                exact ⟨hxa, by simp [hxne, hx0]⟩
              have hneg := orient2_neg_of_mem_openSegment
                (le_of_eq (orient2_self_right δ.startPt δ.endPt)) hor0 hopen
              linarith
          refine Or.inl ⟨by rw [Fin.finRotate_castSucc, hal], ?_⟩
          rw [hl_eq]; exact hx_eq
        · -- Neither endpoint of edge `a` is `0` or `Fin.last m`: whole segment lies strictly below!
          exfalso
          have ha_ne0 : a.castSucc ≠ 0 := fun h ↦ ha0 (by
            have := congrArg Fin.val h; simpa using this)
          have hor0 := hbelow _ ha_ne0 (Fin.castSucc_lt_last a).ne
          have hor1 := hbelow _ (Fin.succ_ne_zero a) hal
          rcases hxa with ⟨s, t, hs, ht, hst, rfl⟩
          rw [orient2_eq_lineFunc_sub, map_add, map_smul, map_smul, smul_eq_mul,
            smul_eq_mul] at hor_x
          rw [orient2_eq_lineFunc_sub] at hor0 hor1
          have hcomb : s * lineFunc δ.startPt δ.endPt (δ.verts a.castSucc) +
              t * lineFunc δ.startPt δ.endPt (δ.verts a.succ) -
              lineFunc δ.startPt δ.endPt δ.startPt =
              s * (lineFunc δ.startPt δ.endPt (δ.verts a.castSucc) -
                lineFunc δ.startPt δ.endPt δ.startPt) +
              t * (lineFunc δ.startPt δ.endPt (δ.verts a.succ) -
                lineFunc δ.startPt δ.endPt δ.startPt) := by
            linear_combination lineFunc δ.startPt δ.endPt δ.startPt * hst
          by_cases hs0 : s = 0
          · subst hs0
            have ht1 : t = 1 := by linarith
            subst ht1
            linarith [hor1, hor_x, hcomb]
          · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
            nlinarith [mul_neg_of_pos_of_neg hs_pos hor0, mul_nonpos_of_nonneg_of_nonpos ht hor1.le]
    -- Dispatch on whether `i` or `j` is `Fin.last m`.
    refine Fin.lastCases (fun hij hxi hxj ↦ ?_) (fun a hij hxi hxj ↦ ?_) i hij hxi hxj
    · refine Fin.lastCases (fun hij _ _ ↦ (hij rfl).elim) (fun b _ hxi hxj ↦ ?_) j hij hxi hxj
      rw [finRotate_last, hl_eq, h0_eq] at hxi
      rw [Fin.finRotate_castSucc] at hxj
      rcases hlast_case b hxj hxi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
    · refine Fin.lastCases (fun _ hxi hxj ↦ ?_) (fun b hij hxi hxj ↦ ?_) j hij hxi hxj
      · rw [Fin.finRotate_castSucc] at hxi
        rw [finRotate_last, hl_eq, h0_eq] at hxj
        exact hlast_case a hxi hxj
      · rw [Fin.finRotate_castSucc] at hxi hxj
        have hab : a ≠ b := fun h ↦ hij (congrArg Fin.castSucc h)
        have hmem := (segmentsNoncrossing_iff ..).mp (hnc_seg a b hab) ⟨hxi, hxj⟩
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        rcases hmem with ⟨h1 | h1, h2 | h2⟩
        · exact (hab (Fin.castSucc_injective _ (hinj (h1.symm.trans h2)))).elim
        · have heq : a.castSucc = b.succ := hinj (h1.symm.trans h2)
          exact Or.inr ⟨by rw [Fin.finRotate_castSucc, heq], h1⟩
        · have heq : b.castSucc = a.succ := hinj (h2.symm.trans h1)
          exact Or.inl ⟨by rw [Fin.finRotate_castSucc, heq], h2⟩
        · exact (hab (Fin.succ_injective _ (hinj (h1.symm.trans h2)))).elim
  refine ⟨poly, hsimple, ?_⟩
  intro z hz
  rw [PolygonalPath.mem_pointSet_iff] at hz
  rcases hz with ⟨i, rfl⟩ | ⟨i, hseg⟩
  · exact Polygon.apply_mem_boundary ℝ poly i
  · rw [Polygon.boundary, Set.mem_iUnion]
    refine ⟨i.castSucc, ?_⟩
    rw [hedge_eq, Fin.finRotate_castSucc]
    exact hseg

/-- **Corollary 2 (`\label{cycle-cor}`, `main.tex:330-337`)**:
Every finite planar point set `P` of cardinality `n ≥ 2` admits a noncrossing covering cycle
(simple polygon whose boundary covers `P`) with at most `⌈21n/22⌉ + 1` edges. -/
theorem covering_cycle_bound {P : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : 2 ≤ P.card) :
    ∃ m ≤ ⌈(21 * (P.card : ℝ)) / 22⌉₊ + 1,
      ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) m, IsCoveringCycle poly P := by
  classical
  obtain ⟨θ, hdx_rot⟩ := exists_rot2_distinctX P
  let Pr := P.image (rot2 θ)
  have hcard_eq : Pr.card = P.card := Finset.card_image_of_injective _ (rot2 θ).injective
  suffices hrot : ∃ m ≤ ⌈(21 * (Pr.card : ℝ)) / 22⌉₊ + 1,
      ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) m, IsCoveringCycle poly Pr by
    obtain ⟨m, hm, poly, hcyc⟩ := hrot
    let inv := (rot2 θ).symm
    refine ⟨m, hcard_eq ▸ hm, poly.map inv.toAffineEquiv.toAffineMap, ?_⟩
    rw [isCoveringCycle_iff] at hcyc ⊢
    refine ⟨hcyc.1.map inv.injective, ?_⟩
    rw [Polygon.boundary_map]
    intro p hp
    exact ⟨rot2 θ p, hcyc.2 (Finset.mem_image_of_mem _ hp), (rot2 θ).symm_apply_apply p⟩
  -- Sort `Pr` strictly by `x`-coordinate.
  let leX : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Bool :=
    fun a b ↦ decide (a 0 ≤ b 0)
  let L := Pr.toList.mergeSort leX
  have hperm : L.Perm Pr.toList := List.mergeSort_perm Pr.toList leX
  have hL_len : L.length = Pr.card := hperm.length_eq.trans Pr.length_toList
  let v : Fin Pr.card → EuclideanSpace ℝ (Fin 2) := fun i ↦ L.get (Fin.cast hL_len.symm i)
  have hv_mem : ∀ i : Fin Pr.card, v i ∈ Pr := fun i ↦
    Finset.mem_toList.mp (hperm.mem_iff.mp (List.get_mem L _))
  have hv_mono : StrictMono (fun i ↦ (v i) 0) := by
    intro i j hij
    have hsorted : L.Pairwise (fun a b ↦ leX a b = true) :=
      List.pairwise_mergeSort (le := leX)
        (fun a b c h1 h2 ↦ decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
        (fun a b ↦ by
          rcases le_total (a 0) (b 0) with h | h
          · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
          · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h)))
        Pr.toList
    have hle : (v i) 0 ≤ (v j) 0 :=
      of_decide_eq_true (List.pairwise_iff_get.mp hsorted _ _ hij)
    have hnodup : L.Nodup := hperm.nodup_iff.mpr Pr.nodup_toList
    have hne : v i ≠ v j := fun hEq ↦ hij.ne (Fin.cast_injective hL_len.symm
      ((List.nodup_iff_injective_get.mp hnodup) hEq))
    exact lt_of_le_of_ne hle (hdx_rot.2.ne_x (hv_mem i) (hv_mem j) hne)
  have hv_surj : ∀ p ∈ Pr, ∃ i : Fin Pr.card, v i = p := by
    intro p hp
    have hmemL : p ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr hp)
    rcases List.mem_iff_get.mp hmemL with ⟨k, hk⟩
    exact ⟨Fin.cast hL_len k, by simpa [v] using hk⟩
  let n := Pr.card
  have hn2 : 2 ≤ n := by omega
  let q := n / 22
  let r := n % 22
  have hceil : ⌈(21 * (n : ℝ)) / 22⌉₊ = 21 * q + r := ceil_21_div_22_eq n
  -- Helper: given a finite set `F` of points with `x`-coordinate `> a 0`, choose `Y` so `mkPt x_top
  -- Y`
  -- satisfies `orient2 a (mkPt x_top Y) w < 0` for all `w ∈ F`.
  have exists_high_Y : ∀ (a : EuclideanSpace ℝ (Fin 2)) (x_top : ℝ)
      (F : Finset (EuclideanSpace ℝ (Fin 2))),
      (∀ w ∈ F, a 0 < w 0) →
      ∃ Y : ℝ, ∀ w ∈ F, orient2 a (mkPt x_top Y) w < 0 := by
    intro a x_top F hgt
    let B : Finset ℝ :=
      insert 0 (F.image (fun w ↦ a 1 + (w 1 - a 1) * (x_top - a 0) / (w 0 - a 0)))
    obtain ⟨M, _, hM⟩ := Finset.exists_max_image B id (Finset.insert_nonempty _ _)
    refine ⟨M + 1, fun w hw ↦ ?_⟩
    have hd : 0 < w 0 - a 0 := sub_pos.mpr (hgt w hw)
    have hle : a 1 + (w 1 - a 1) * (x_top - a 0) / (w 0 - a 0) ≤ M :=
      hM _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw))
    have h1 : (w 1 - a 1) * (x_top - a 0) / (w 0 - a 0) < (M + 1) - a 1 := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 hd
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    rw [orient2_eq, mkPt_zero, mkPt_one]
    linarith
  by_cases hr0 : r = 0
  · -- `n = 22 * q` (`q ≥ 1`): attach dummy apex `p_top = mkPt (x_R + 1) Y` to last 22 points!
    have hq_pos : 1 ≤ q := by omega
    have hq_lt : 22 * (q - 1) < n := by omega
    obtain ⟨δ₁, hnc₁, hcov₁, hs₁, he₁, hsub₁, hgt₁, hlt₁⟩ :=
      strip_prefix_path v hv_mono (q - 1) hq_lt
    let f : Fin 22 → EuclideanSpace ℝ (Fin 2) := fun k ↦ v ⟨22 * (q - 1) + k.1, by omega⟩
    have hf_mono : StrictMono (fun k ↦ (f k) 0) := fun a b hab ↦
      hv_mono (Fin.mk_lt_mk.mpr (by omega))
    have hf_inj : Function.Injective f := fun a b hEq ↦ by
      rcases lt_trichotomy a b with h | rfl | h
      · exact ((hf_mono h).ne (congrArg (· 0) hEq)).elim
      · rfl
      · exact ((hf_mono h).ne' (congrArg (· 0) hEq)).elim
    let Qlast : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image f
    have hQ_card : Qlast.card = 22 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    let v0 := v ⟨0, by omega⟩
    let llast := f 0
    have hllast_eq : llast = v ⟨22 * (q - 1), hq_lt⟩ := by simp [llast, f]
    let x_top : ℝ := (f (Fin.last 21)) 0 + 1
    -- Finite set of all candidate interior vertices strictly right of `v0`:
    let F : Finset (EuclideanSpace ℝ (Fin 2)) :=
      ((Finset.univ.image δ₁.verts) ∪ (finite_lineInterHull Qlast).toFinset).filter
        (fun w ↦ v0 0 < w 0)
    obtain ⟨Y, hY⟩ := exists_high_Y v0 x_top F (fun w hw ↦ (Finset.mem_filter.mp hw).2)
    let p_top : EuclideanSpace ℝ (Fin 2) := mkPt x_top Y
    have hp_gt : ∀ w ∈ Qlast, w 0 < p_top 0 := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
      have hle := hf_mono.monotone (Fin.le_last k)
      simp only [p_top, mkPt_zero, x_top]; linarith
    have hp_notQ : p_top ∉ Qlast := fun h ↦ (hp_gt p_top h).false
    let Plast := insert p_top Qlast
    have hPlast_card : Plast.card = 23 := by
      rw [Finset.card_insert_of_notMem hp_notQ, hQ_card]
    have hPlast_dx : DistinctX Plast := by
      rw [distinctX_iff]
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact (hp_gt b hb').ne'
      · exact (hp_gt a ha').ne
      · rcases Finset.mem_image.mp ha' with ⟨ia, _, rfl⟩
        rcases Finset.mem_image.mp hb' with ⟨ib, _, rfl⟩
        rcases lt_trichotomy ia ib with h | rfl | h
        · exact (hf_mono h).ne
        · exact (hab rfl).elim
        · exact (hf_mono h).ne'
    have hllast_Plast : llast ∈ Plast :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
    have hp_Plast : p_top ∈ Plast := Finset.mem_insert_self _ _
    have hlmin_Plast : ∀ w ∈ Plast, llast 0 ≤ w 0 := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact (hp_gt llast (Finset.mem_image_of_mem _ (Finset.mem_univ 0))).le
      · rcases Finset.mem_image.mp hw' with ⟨k, _, rfl⟩
        exact hf_mono.monotone (Fin.zero_le k)
    have hrmax_Plast : ∀ w ∈ Plast, w 0 ≤ p_top 0 := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact le_rfl
      · exact (hp_gt w hw').le
    obtain ⟨m₂, δ₂, hm₂, hlen₂, hnc₂, hcov₂, hs₂, he₂, hsub₂, hhull₂, hsand₂, _⟩ :=
      covering_path_23_core hPlast_dx (by omega : 23 ≤ Plast.card) hllast_Plast hp_Plast
        hlmin_Plast hrmax_Plast
    have hPlast_er : Plast.erase p_top = Qlast := Finset.erase_insert hp_notQ
    rw [hPlast_er] at hhull₂
    have hjoin : δ₁.endPt = δ₂.startPt := by rw [he₁, hs₂, hllast_eq]
    have hδ₁_lt : ∀ z ∈ δ₁.pointSet, z ≠ llast → z 0 < llast 0 := by
      intro z hz hzne
      rw [PolygonalPath.mem_pointSet_iff] at hz
      rcases hz with ⟨j, rfl⟩ | ⟨j, hseg⟩
      · exact hllast_eq ▸ hlt₁ j (fun hjl ↦ hzne (by rw [hjl, ← PolygonalPath.endPt_eq, he₁,
        hllast_eq]))
      · have h1 : (δ₁.verts j.castSucc) 0 < llast 0 :=
          hllast_eq ▸ hlt₁ j.castSucc (Fin.castSucc_lt_last j).ne
        have h2 : (δ₁.verts j.succ) 0 ≤ llast 0 :=
          hllast_eq ▸ (mem_vStrip_iff.mp (hsub₁ (PolygonalPath.vert_mem_pointSet _ _))).2
        rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases ha0 : a = 0
        · subst ha0
          have hb1 : b = 1 := by linarith
          subst hb1
          have hjl : j.succ ≠ Fin.last (21 * (q - 1)) := fun h ↦
            hzne (by simp [h, ← PolygonalPath.endPt_eq, he₁, hllast_eq])
          have := hllast_eq ▸ hlt₁ j.succ hjl
          linarith
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hm1 : a * (δ₁.verts j.castSucc) 0 < a * llast 0 :=
            mul_lt_mul_of_pos_left h1 ha_pos
          have hm2 : b * (δ₁.verts j.succ) 0 ≤ b * llast 0 :=
            mul_le_mul_of_nonneg_left h2 hb
          linarith [show a * llast 0 + b * llast 0 = llast 0 by rw [← add_mul, hab, one_mul]]
    have hinter : δ₁.pointSet ∩ δ₂.pointSet = {δ₁.endPt} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz₁, hz₂⟩
        by_contra hne
        rw [he₁, ← hllast_eq] at hne
        linarith [hδ₁_lt z hz₁ hne, (mem_vStrip_iff.mp (hsub₂ hz₂)).1]
      · rintro rfl
        exact ⟨PolygonalPath.endPt_eq _ ▸ PolygonalPath.vert_mem_pointSet _ _,
          hjoin ▸ PolygonalPath.startPt_eq _ ▸ PolygonalPath.vert_mem_pointSet _ _⟩
    let δ := δ₁.concat δ₂
    have hδ_nc : δ.IsNoncrossing := hnc₁.concat hnc₂ hjoin hinter.subset
    have hδ_s : δ.startPt = v0 := by rw [PolygonalPath.concat_startPt, hs₁]
    have hδ_e : δ.endPt = p_top := by rw [PolygonalPath.concat_endPt _ _ hjoin, he₂]
    -- Every interior vertex of `δ` lies strictly below `ℓ(v0, p_top)`!
    have hbelow : ∀ i : Fin (21 * (q - 1) + (m₂ + 1) + 1),
        i ≠ 0 → i ≠ Fin.last (21 * (q - 1) + (m₂ + 1)) →
        orient2 δ.startPt δ.endPt (δ.verts i) < 0 := by
      intro i hi0 hil
      rw [hδ_s, hδ_e]
      by_cases hle : i.1 ≤ 21 * (q - 1)
      · rw [PolygonalPath.concat_verts_le _ _ _ hle]
        have hi0' : (⟨i.1, by omega⟩ : Fin (21 * (q - 1) + 1)) ≠ 0 := fun h ↦
          hi0 (Fin.ext (by have := congrArg Fin.val h; simpa using this))
        have hgt := hgt₁ ⟨i.1, by omega⟩ hi0'
        exact hY _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hgt⟩)
      · rw [PolygonalPath.concat_verts_ge _ _ hjoin _ (by omega)]
        let j : Fin (m₂ + 2) := ⟨i.1 - 21 * (q - 1), by omega⟩
        have hjl : j ≠ Fin.last (m₂ + 1) := fun h ↦ by
          have := congrArg Fin.val h; simp [j, Fin.val_last] at this
          exact hil (Fin.ext (by simp [Fin.val_last]; omega))
        have hj_hull : δ₂.verts j ∈ lineInterHull Qlast := hhull₂ j hjl
        have hj_gt : v0 0 < (δ₂.verts j) 0 := by
          have hj0 : j ≠ 0 := fun h ↦ by
            have := congrArg Fin.val h; simp [j] at this; omega
          obtain ⟨q₁, hq₁, _, _, hq₁_le, _⟩ := hsand₂ j hj0 hjl
          have hq₁Q : q₁ ∈ Qlast := by
            rw [← hPlast_er]
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq₁).1,
              Finset.mem_of_mem_erase (Finset.mem_erase.mp hq₁).2⟩
          have hq₁_ne : q₁ ≠ llast := (Finset.mem_erase.mp (Finset.mem_erase.mp hq₁).2).1
          have hllast_lt_q₁ : llast 0 < q₁ 0 :=
            lt_of_le_of_ne (hlmin_Plast q₁ (Finset.mem_insert_of_mem hq₁Q))
              (hPlast_dx.ne_x hllast_Plast (Finset.mem_insert_of_mem hq₁Q) hq₁_ne.symm)
          have hv0_le : v0 0 ≤ llast 0 := by
            rw [hllast_eq]; exact hv_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
          exact (hv0_le.trans_lt hllast_lt_q₁).trans_le hq₁_le
        exact hY _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          ((finite_lineInterHull Qlast).mem_toFinset.mpr hj_hull), hj_gt⟩)
    obtain ⟨poly, hsimp, hsub_bd⟩ :=
      path_to_simple_polygon_one_close (by omega : 2 ≤ 21 * (q - 1) + (m₂ + 1)) hδ_nc hbelow
    refine ⟨21 * (q - 1) + (m₂ + 1) + 1,
      by rw [hPlast_card] at hlen₂; rw [hceil, hr0]; omega, poly, ?_⟩
    rw [isCoveringCycle_iff]
    refine ⟨hsimp, fun p hp ↦ hsub_bd ?_⟩
    rw [PolygonalPath.pointSet_concat _ _ hjoin]
    obtain ⟨i, rfl⟩ := hv_surj p hp
    by_cases hi : i.1 ≤ 22 * (q - 1)
    · exact Or.inl (hcov₁ i hi)
    · right
      have hk : i.1 - 22 * (q - 1) < 22 := by omega
      have hv_eq : v i = f ⟨i.1 - 22 * (q - 1), hk⟩ := congrArg v (Fin.ext (by dsimp only; omega))
      rw [hv_eq]
      exact (PolygonalPath.covers_iff _ _).mp hcov₂
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · -- `1 ≤ r < 22`: build `δ` from `v 0` to `v (last)` (`E = 21*q + r - 1 ≥ 1` edges),
    -- append `edgePath (v last) p_top` at `x_mid = ((v 0) 0 + (v last) 0) / 2`, close `p_top → v
    -- 0`!
    have hq_lt : 22 * q < n := by omega
    obtain ⟨δ₁, hnc₁, hcov₁, hs₁, he₁, hsub₁, hgt₁, hlt₁⟩ := strip_prefix_path v hv_mono q hq_lt
    let w : Fin r → EuclideanSpace ℝ (Fin 2) := fun k ↦ v ⟨22 * q + k.1, by omega⟩
    have hw_mono : StrictMono (fun k ↦ (w k) 0) := fun a b hab ↦
      hv_mono (Fin.mk_lt_mk.mpr (by omega))
    let w' : Fin ((r - 1) + 1) → EuclideanSpace ℝ (Fin 2) := fun k ↦ w (Fin.cast (by omega) k)
    have hw'_mono : StrictMono (fun k ↦ (w' k) 0) := fun a b hab ↦ hw_mono (by simpa using hab)
    obtain ⟨δ₂, hnc₂, hs₂, he₂, hcov₂, hsub₂, hverts₂⟩ := xMonotone_chain_path w' hw'_mono
    have hjoin : δ₁.endPt = δ₂.startPt := by
      rw [he₁, hs₂]
      exact congrArg v (Fin.ext (by simp only [Fin.val_cast, Fin.val_zero]; omega))
    have hδ₁_lt : ∀ z ∈ δ₁.pointSet, z ≠ δ₁.endPt → z 0 < (δ₁.endPt) 0 := by
      intro z hz hzne
      rw [he₁] at hzne ⊢
      rw [PolygonalPath.mem_pointSet_iff] at hz
      rcases hz with ⟨j, rfl⟩ | ⟨j, hseg⟩
      · exact hlt₁ j (fun hjl ↦ hzne (by rw [hjl, ← PolygonalPath.endPt_eq, he₁]))
      · have h1 : (δ₁.verts j.castSucc) 0 < (v ⟨22 * q, hq_lt⟩) 0 :=
          hlt₁ j.castSucc (Fin.castSucc_lt_last j).ne
        have h2 : (δ₁.verts j.succ) 0 ≤ (v ⟨22 * q, hq_lt⟩) 0 :=
          (mem_vStrip_iff.mp (hsub₁ (PolygonalPath.vert_mem_pointSet _ _))).2
        rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases ha0 : a = 0
        · subst ha0
          have hb1 : b = 1 := by linarith
          subst hb1
          have hjl : j.succ ≠ Fin.last (21 * q) := fun h ↦
            hzne (by simp [h, ← PolygonalPath.endPt_eq, he₁])
          have := hlt₁ j.succ hjl
          linarith
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hm1 : a * (δ₁.verts j.castSucc) 0 < a * (v ⟨22 * q, hq_lt⟩) 0 :=
            mul_lt_mul_of_pos_left h1 ha_pos
          have hm2 : b * (δ₁.verts j.succ) 0 ≤ b * (v ⟨22 * q, hq_lt⟩) 0 :=
            mul_le_mul_of_nonneg_left h2 hb
          linarith [show a * (v ⟨22 * q, hq_lt⟩) 0 + b * (v ⟨22 * q, hq_lt⟩) 0 =
            (v ⟨22 * q, hq_lt⟩) 0 by rw [← add_mul, hab, one_mul]]
    have hinter : δ₁.pointSet ∩ δ₂.pointSet = {δ₁.endPt} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz₁, hz₂⟩
        by_contra hne
        have hlt := hδ₁_lt z hz₁ hne
        have hge : (w' 0) 0 ≤ z 0 := (mem_vStrip_iff.mp (hsub₂ hz₂)).1
        have hw0_eq : w' 0 = δ₁.endPt := by rw [← hs₂, ← hjoin]
        linarith [hw0_eq ▸ hge]
      · rintro rfl
        exact ⟨PolygonalPath.endPt_eq _ ▸ PolygonalPath.vert_mem_pointSet _ _,
          hjoin ▸ PolygonalPath.startPt_eq _ ▸ PolygonalPath.vert_mem_pointSet _ _⟩
    let E := 21 * q + (r - 1)
    have hE_pos : 1 ≤ E := by omega
    let δ : PolygonalPath E := δ₁.concat δ₂
    have hδ_nc : δ.IsNoncrossing := hnc₁.concat hnc₂ hjoin hinter.subset
    let v0 := v ⟨0, by omega⟩
    let vlast := v ⟨n - 1, by omega⟩
    have hδ_s : δ.startPt = v0 := by rw [PolygonalPath.concat_startPt, hs₁]
    have hδ_e : δ.endPt = vlast := by
      rw [PolygonalPath.concat_endPt _ _ hjoin, he₂]
      exact congrArg v (Fin.ext (by simp only [Fin.val_cast, Fin.val_last]; omega))
    have hδ_gt : ∀ i : Fin (E + 1), i ≠ 0 → v0 0 < (δ.verts i) 0 := by
      intro i hi0
      by_cases hle : i.1 ≤ 21 * q
      · rw [PolygonalPath.concat_verts_le _ _ _ hle]
        exact hgt₁ ⟨i.1, by omega⟩ (fun h ↦ hi0 (Fin.ext (by
          have hval := congrArg Fin.val h; simpa using hval)))
      · rw [PolygonalPath.concat_verts_ge _ _ hjoin _ (by omega), hverts₂]
        simp only [w', w, v0]
        exact hv_mono (Fin.mk_lt_mk.mpr (by simp; omega))
    have hδ_lt : ∀ i : Fin (E + 1), i ≠ Fin.last E → (δ.verts i) 0 < vlast 0 := by
      intro i hil
      by_cases hle : i.1 ≤ 21 * q
      · rw [PolygonalPath.concat_verts_le _ _ _ hle]
        have h1 : (δ₁.verts ⟨i.1, by omega⟩) 0 ≤ (v ⟨22 * q, hq_lt⟩) 0 :=
          (mem_vStrip_iff.mp (hsub₁ (PolygonalPath.vert_mem_pointSet _ _))).2
        by_cases hr1 : r = 1
        · have hi_ne : (⟨i.1, by omega⟩ : Fin (21 * q + 1)) ≠ Fin.last (21 * q) := fun h ↦ by
            have := congrArg Fin.val h; simp [Fin.val_last] at this
            exact hil (Fin.ext (by simp [Fin.val_last]; omega))
          have hlast_eq : v ⟨22 * q, hq_lt⟩ = vlast :=
            congrArg v (Fin.ext (by dsimp only; omega))
          exact hlast_eq ▸ hlt₁ _ hi_ne
        · have hlt_v : (v ⟨22 * q, hq_lt⟩) 0 < vlast 0 := hv_mono (Fin.mk_lt_mk.mpr (by omega))
          exact h1.trans_lt hlt_v
      · rw [PolygonalPath.concat_verts_ge _ _ hjoin _ (by omega), hverts₂]
        simp only [w', w, vlast]
        exact hv_mono (Fin.mk_lt_mk.mpr (by
          have : i.1 < E := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h ↦
            hil (Fin.ext (by simp only [Fin.val_last]; exact h)))
          simp; omega))
    -- Pick apex `p_top = mkPt x_mid Y` strictly above all rays from `v0` and `vlast` to vertices of
    -- `δ`.
    let x_mid : ℝ := (v0 0 + vlast 0) / 2
    let F1 : Finset (EuclideanSpace ℝ (Fin 2)) :=
      (Finset.univ.filter (fun i : Fin (E + 1) ↦ i ≠ 0)).image δ.verts
    let F2 : Finset (EuclideanSpace ℝ (Fin 2)) :=
      (Finset.univ.filter (fun i : Fin (E + 1) ↦ i ≠ Fin.last E)).image δ.verts
    obtain ⟨Y1, hY1⟩ := exists_high_Y v0 x_mid F1 (by
      intro u hu; rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      exact hδ_gt i (Finset.mem_filter.mp hi).2)
    -- For `vlast`: want `orient2 (mkPt x_mid Y) vlast u < 0`, i.e., `orient2 vlast (mkPt x_mid Y) u
    -- > 0`,
    -- equivalently `orient2 (reflectX vlast) (mkPt (-x_mid) Y) (reflectX u) < 0`!
    obtain ⟨Y2, hY2⟩ := exists_high_Y (reflectX vlast) (-x_mid) (F2.image reflectX) (by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
      simp only [reflectX_apply_zero]
      linarith [hδ_lt i (Finset.mem_filter.mp hi).2])
    let Y : ℝ := max Y1 Y2
    let p_top : EuclideanSpace ℝ (Fin 2) := mkPt x_mid Y
    have hbelow_v0 : ∀ i : Fin (E + 1), i ≠ 0 → orient2 v0 p_top (δ.verts i) < 0 := by
      intro i hi0
      have h1 := hY1 (δ.verts i)
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩))
      have hgt := hδ_gt i hi0
      have hY_ge : Y1 ≤ Y := le_max_left _ _
      rw [orient2_eq, mkPt_zero, mkPt_one] at h1 ⊢
      nlinarith
    have hbelow_vlast : ∀ i : Fin (E + 1), i ≠ Fin.last E →
      orient2 p_top vlast (δ.verts i) < 0 := by
      intro i hil
      have h2 := hY2 (reflectX (δ.verts i)) (Finset.mem_image_of_mem _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil⟩)))
      have hlt := hδ_lt i hil
      have hY_ge : Y2 ≤ Y := le_max_right _ _
      rw [orient2_eq, mkPt_zero, mkPt_one, reflectX_apply_zero, reflectX_apply_one,
        reflectX_apply_zero, reflectX_apply_one] at h2
      rw [orient2_eq, mkPt_zero, mkPt_one]
      nlinarith
    -- Append `edgePath vlast p_top` to `δ`, giving a noncrossing path `δ'` of length `E + 1 ≥ 2`.
    have hvlast_ne_top : vlast ≠ p_top := fun hEq ↦ by
      have h0 : vlast 0 = x_mid := by simpa [p_top] using congrArg (· 0) hEq
      have hv0_lt : v0 0 < vlast 0 := hv_mono (Fin.mk_lt_mk.mpr (by omega))
      dsimp only [x_mid] at h0; linarith
    have hjoin_top : δ.endPt = (PolygonalPath.edgePath vlast p_top).startPt := by
      rw [hδ_e, PolygonalPath.edgePath_startPt]
    have hinter_top : δ.pointSet ∩ (PolygonalPath.edgePath vlast p_top).pointSet = {δ.endPt} := by
      rw [PolygonalPath.pointSet_edgePath, hδ_e]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hzδ, hzseg⟩
        have hor_z : orient2 p_top vlast z = 0 :=
          orient2_eq_zero_of_mem_segment (orient2_self_right _ _) (orient2_self_outer _ _) hzseg
        by_contra hzne
        rw [PolygonalPath.mem_pointSet_iff] at hzδ
        rcases hzδ with ⟨i, rfl⟩ | ⟨i, hseg⟩
        · have hil : i ≠ Fin.last E := fun h ↦ hzne (by rw [h, ← PolygonalPath.endPt_eq, hδ_e])
          linarith [hbelow_vlast i hil]
        · have hor0 : orient2 p_top vlast (δ.verts i.castSucc) < 0 :=
            hbelow_vlast i.castSucc (Fin.castSucc_lt_last i).ne
          have hor1 : orient2 p_top vlast (δ.verts i.succ) ≤ 0 := by
            by_cases h1 : i.succ = Fin.last E
            · rw [h1, ← PolygonalPath.endPt_eq, hδ_e, orient2_self_right]
            · exact (hbelow_vlast i.succ h1).le
          by_cases hz1 : z = δ.verts i.succ
          · rw [hz1] at hor_z hzne
            have h1 : i.succ ≠ Fin.last E := fun h ↦
              hzne (by rw [h, ← PolygonalPath.endPt_eq, hδ_e])
            linarith [hbelow_vlast i.succ h1]
          · by_cases hz0 : z = δ.verts i.castSucc
            · rw [hz0] at hor_z; linarith
            · have hne_ab : δ.verts i.castSucc ≠ δ.verts i.succ := fun h ↦
                Fin.castSucc_lt_succ.ne (((PolygonalPath.isNoncrossing_iff _).mp hδ_nc).1 h)
              have hopen : z ∈ openSegment ℝ (δ.verts i.succ) (δ.verts i.castSucc) := by
                rw [openSegment_eq_segment_sdiff hne_ab.symm]
                exact ⟨segment_symm ℝ (δ.verts i.castSucc) (δ.verts i.succ) ▸ hseg,
                  by simp [hz0, hz1]⟩
              have hneg := orient2_neg_of_mem_openSegment hor1 hor0 hopen
              linarith
      · rintro rfl
        exact ⟨hδ_e ▸ PolygonalPath.endPt_eq _ ▸ PolygonalPath.vert_mem_pointSet _ _,
          left_mem_segment ℝ _ _⟩
    let δ' : PolygonalPath (E + 1) := δ.concat (PolygonalPath.edgePath vlast p_top)
    have hδ'_nc : δ'.IsNoncrossing :=
      hδ_nc.concat (PolygonalPath.isNoncrossing_edgePath_iff.mpr hvlast_ne_top)
        hjoin_top hinter_top.subset
    have hδ'_s : δ'.startPt = v0 := by rw [PolygonalPath.concat_startPt, hδ_s]
    have hδ'_e : δ'.endPt = p_top := by
      rw [PolygonalPath.concat_endPt _ _ hjoin_top, PolygonalPath.edgePath_endPt]
    have hbelow' : ∀ i : Fin (E + 1 + 1), i ≠ 0 → i ≠ Fin.last (E + 1) →
        orient2 δ'.startPt δ'.endPt (δ'.verts i) < 0 := by
      intro i hi0 hil
      rw [hδ'_s, hδ'_e]
      have hle : i.1 ≤ E := by
        have := i.2
        have hne : i.1 ≠ E + 1 := fun h ↦ hil (Fin.ext (by simp only [Fin.val_last]; exact h))
        omega
      rw [PolygonalPath.concat_verts_le _ _ _ hle]
      exact hbelow_v0 ⟨i.1, by omega⟩
        (fun h ↦ hi0 (Fin.ext (by have := congrArg Fin.val h; simpa using this)))
    obtain ⟨poly, hsimp, hsub_bd⟩ :=
      path_to_simple_polygon_one_close (by omega : 2 ≤ E + 1) hδ'_nc hbelow'
    refine ⟨E + 1 + 1, by rw [hceil]; omega, poly, ?_⟩
    rw [isCoveringCycle_iff]
    refine ⟨hsimp, fun p hp ↦ hsub_bd ?_⟩
    rw [PolygonalPath.pointSet_concat _ _ hjoin_top]
    left
    rw [PolygonalPath.pointSet_concat _ _ hjoin]
    obtain ⟨i, rfl⟩ := hv_surj p hp
    by_cases hi : i.1 ≤ 22 * q
    · exact Or.inl (hcov₁ i hi)
    · right
      have hk : i.1 - 22 * q < (r - 1) + 1 := by omega
      have hv_eq : v i = w' ⟨i.1 - 22 * q, hk⟩ :=
        congrArg v (Fin.ext (by simp only [Fin.val_cast]; omega))
      rw [hv_eq]
      exact hcov₂ ⟨i.1 - 22 * q, hk⟩

/-- **Boundary counterexample for Corollary 2 (`n = 1`)**:
For a single point `P = {p}`, `⌈21 * 1 / 22⌉₊ + 1 = 2`, whereas every simple polygon whose boundary
contains `p` has at least `3` vertices (`Polygon.IsSimple.three_le`). -/
theorem covering_cycle_one_counterexample (p : EuclideanSpace ℝ (Fin 2)) :
    ¬∃ m ≤ ⌈(21 * (({p} : Finset (EuclideanSpace ℝ (Fin 2))).card : ℝ)) / 22⌉₊ + 1,
      ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) m, IsCoveringCycle poly {p} := by
  rintro ⟨m, hm, poly, hcyc⟩
  rw [isCoveringCycle_iff] at hcyc
  have hceil : ⌈(21 * (({p} : Finset (EuclideanSpace ℝ (Fin 2))).card : ℝ)) / 22⌉₊ = 1 := by
    rw [Finset.card_singleton, Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [hceil] at hm
  by_cases hm0 : m = 0
  · subst hm0
    have hp_mem : p ∈ poly.boundary ℝ := hcyc.2 (Finset.mem_singleton_self p)
    rw [Polygon.boundary, Set.mem_iUnion] at hp_mem
    rcases hp_mem with ⟨i, _⟩
    exact i.elim0
  · have : NeZero m := ⟨hm0⟩
    have h3 : 3 ≤ m := hcyc.1.three_le
    omega

end Theorem1AndCor2

end Papers.arxiv_2303_04350
