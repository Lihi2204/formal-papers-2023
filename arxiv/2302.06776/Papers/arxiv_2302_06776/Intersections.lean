module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kerem Geva, Matthew J. Katz, Joseph S. B.
   Mitchell, Eli Packer, "Minimum-link $C$-Oriented Paths Visiting a Sequence of Regions in the
   Plane", arXiv:2302.06776, https://arxiv.org/abs/2302.06776. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06776.IntervalOps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Intersections of `PT`, `ψ`, and `Δ` Regions with Target Segments

This module implements exact `O(1)` closed-form intersections of `PT(a, c)`, `ψ(a, c_a, c_j)`,
and `Δ_a` with a target segment `e'`, proves their exact set equalities, proves `.lo`-unimodality
when mapped across a sorted `IntervalList`, and wraps them in linear-time `TimeM ℕ` primitives
`mapPtListM`, `mapPsiListM`, and `deltaIntersectM`.

## Main definitions

* `ptIntersect`, `psiIntersect`: Exact `O(1)` intersections of `PT(iv, c)` and `ψ(iv, c_a, c_j)`
  with `e'`.
* `mapPtListM`, `mapPsiListM`, `deltaIntersectM`: Linear-time `TimeM ℕ` interval-list operators.

## Main results

* `optToSet_ptIntersect`, `optToSet_psiIntersect`: Exact geometric soundness and completeness.
* `mapPtListM_spec`, `mapPsiListM_spec`, `deltaIntersectM_spec`: Exact union equality and linear
  tick bounds in `TimeM ℕ`.
-/

public section

namespace Papers.arxiv_2302_06776

open Cslib.Algorithms.Lean

variable {C : OrientationSet}

/-- Helper: any vector collinear with a unit vector `u` equals `(dot2 u v) • u`. -/
private theorem plane_decomp_of_det2_eq_zero {u v : Plane} (hu : ‖u‖ = 1)
    (hdet : det2 u v = 0) : v = (dot2 u v) • u := by
  by_cases hv0 : v = 0
  · subst hv0
    have h0 : dot2 u 0 = 0 := by rw [← zero_smul ℝ u, dot2_smul_right, zero_mul]
    rw [h0, zero_smul]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
    let w := (‖v‖⁻¹) • v
    have hw1 : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnv), inv_mul_cancel₀ (ne_of_gt hnv)]
    have hdetw : det2 u w = 0 := by dsimp only [w]; rw [det2_smul_right, hdet, mul_zero]
    rcases eq_or_eq_neg_of_det2_eq_zero hu hw1 hdetw with heq | heq
    · have hv : v = ‖v‖ • u := by
        calc v = ‖v‖ • w := (smul_inv_smul₀ (ne_of_gt hnv) v).symm
          _ = ‖v‖ • u := by rw [heq]
      conv_rhs => rw [hv]
      rw [dot2_smul_right, dot2_self_of_norm_one hu, mul_one]; exact hv
    · have hv : v = (-‖v‖) • u := by
        calc v = ‖v‖ • w := (smul_inv_smul₀ (ne_of_gt hnv) v).symm
          _ = (-‖v‖) • u := by rw [heq, smul_neg, neg_smul]
      conv_rhs => rw [hv]
      rw [dot2_smul_right, dot2_self_of_norm_one hu, mul_one]; exact hv

/-- Helper: affine expression for `det2 (e'.point u - e.base) w`. -/
private theorem det2_point_sub_right (e e' : OrientedSegment C) (w : Plane) (u : ℝ) :
    det2 (e'.point u - e.base) w = det2 (e'.base - e.base) w + u * det2 e'.dir w := by
  have hsub : e'.point u - e.base = (e'.base - e.base) + u • e'.dir := by
    simp only [OrientedSegment.point_eq_add_smul]; abel
  rw [hsub, det2_add_left, det2_smul_left]

/-- Helper: affine expression for `det2 w (e'.point u - e.base)`. -/
private theorem det2_point_sub_left (e e' : OrientedSegment C) (w : Plane) (u : ℝ) :
    det2 w (e'.point u - e.base) = det2 w (e'.base - e.base) + u * det2 w e'.dir := by
  have hsub : e'.point u - e.base = (e'.base - e.base) + u • e'.dir := by
    simp only [OrientedSegment.point_eq_add_smul]; abel
  rw [hsub, det2_add_right, det2_smul_right]

/-- Helper: affine expression for `dot2 w (e'.point u - e.base)`. -/
private theorem dot2_point_sub_left (e e' : OrientedSegment C) (w : Plane) (u : ℝ) :
    dot2 w (e'.point u - e.base) = dot2 w (e'.base - e.base) + u * dot2 w e'.dir := by
  have hsub : e'.point u - e.base = (e'.base - e.base) + u • e'.dir := by
    simp only [OrientedSegment.point_eq_add_smul]; abel
  rw [hsub, dot2_add_right, dot2_smul_right]

/-- Helper: monotonicity of `if a < 0 then max 0 (- (k * f iv + c) / a) else 0` when `f` is
monotone along `iv₁.hi < iv₂.lo`. -/
private theorem mono_linear_lo {L : ℝ} (a k c : ℝ) (f : SubInterval L → ℝ)
    (hf : ∀ x y : SubInterval L, x.hi < y.lo → f x ≤ f y) :
    (∀ x y : SubInterval L, x.hi < y.lo →
      (if a < 0 then max 0 (-(k * f x + c) / a) else 0) ≤
      (if a < 0 then max 0 (-(k * f y + c) / a) else 0)) ∨
    (∀ x y : SubInterval L, x.hi < y.lo →
      (if a < 0 then max 0 (-(k * f y + c) / a) else 0) ≤
      (if a < 0 then max 0 (-(k * f x + c) / a) else 0)) := by
  by_cases ha : a < 0
  · have hpos : 0 < -a := by linarith
    by_cases hk : 0 ≤ k
    · left
      intro x y hxy
      simp only [ha, ↓reduceIte]
      apply max_le_max_left 0
      have h1 : -(k * f x + c) / a = (k * f x + c) / (-a) := by rw [div_neg, neg_div]
      have h2 : -(k * f y + c) / a = (k * f y + c) / (-a) := by rw [div_neg, neg_div]
      rw [h1, h2]
      exact div_le_div_of_nonneg_right (by nlinarith [hf x y hxy]) (le_of_lt hpos)
    · right
      intro x y hxy
      simp only [ha, ↓reduceIte]
      apply max_le_max_left 0
      have h1 : -(k * f x + c) / a = (k * f x + c) / (-a) := by rw [div_neg, neg_div]
      have h2 : -(k * f y + c) / a = (k * f y + c) / (-a) := by rw [div_neg, neg_div]
      rw [h1, h2]
      exact div_le_div_of_nonneg_right (by nlinarith [hf x y hxy]) (le_of_lt hpos)
  · left; intro _ _ _; simp [ha]

/-! ### Exact `O(1)` intersection `ptIntersect` for `PT(iv, c) ∩ e'` -/

/-- Exact closed-form intersection of `PT(iv, c)` with a target segment `e'`. -/
public noncomputable def ptIntersect (e e' : OrientedSegment C) (iv : SubInterval e.len)
    (c : Plane) : Option (SubInterval e'.len) :=
  let D := det2 e.dir c
  let _ := Classical.propDecidable (D ≠ 0)
  let _ := Classical.propDecidable (c = e.dir)
  if D ≠ 0 then
    let t₁ := det2 e'.dir c / D
    let t₀ := det2 (e'.base - e.base) c / D
    let s₁ := det2 e.dir e'.dir / D
    let s₀ := det2 e.dir (e'.base - e.base) / D
    let o_s := intersectLinear e'.len e'.len_nonneg (-s₁) (-s₀)
    let o_lo := intersectLinear e'.len e'.len_nonneg (-t₁) (iv.lo - t₀)
    let o_hi := intersectLinear e'.len e'.len_nonneg t₁ (t₀ - iv.hi)
    intersectOption o_s (intersectOption o_lo o_hi)
  else
    let d₁ := det2 e.dir e'.dir
    let d₀ := det2 e.dir (e'.base - e.base)
    let o_line := intersectOption
      (intersectLinear e'.len e'.len_nonneg d₁ d₀)
      (intersectLinear e'.len e'.len_nonneg (-d₁) (-d₀))
    let y₁ := dot2 e.dir e'.dir
    let y₀ := dot2 e.dir (e'.base - e.base)
    let o_ray :=
      if c = e.dir then
        intersectLinear e'.len e'.len_nonneg (-y₁) (iv.lo - y₀)
      else
        intersectLinear e'.len e'.len_nonneg y₁ (y₀ - iv.hi)
    intersectOption o_line o_ray

/-- Exact geometric soundness and completeness of `ptIntersect`:
`optToSet e' (ptIntersect e e' iv c) = PT (iv.toSet e) c ∩ e'.toSet`. -/
public theorem optToSet_ptIntersect (e e' : OrientedSegment C) (iv : SubInterval e.len)
    {c : Plane} (hc : c ∈ C.dirs) :
    optToSet e' (ptIntersect e e' iv c) = PT (iv.toSet e) c ∩ e'.toSet := by
  ext p
  simp only [Set.mem_inter_iff, mem_PT_iff, SubInterval.mem_toSet_iff, e'.mem_toSet_iff]
  unfold ptIntersect
  dsimp only
  split_ifs with hD hceq
  · rw [optToSet_intersectOption, optToSet_intersectOption]
    simp only [Set.mem_inter_iff, mem_optToSet_intersectLinear]
    constructor
    · rintro ⟨⟨u, hu, rfl, hs⟩, ⟨u₁, _, heq1, hlo⟩, ⟨u₂, _, heq2, hhi⟩⟩
      have h1 : u = u₁ := e'.point_injective heq1
      have h2 : u = u₂ := e'.point_injective heq2
      subst h1; subst h2
      let t := det2 (e'.point u - e.base) c / det2 e.dir c
      let s := det2 e.dir (e'.point u - e.base) / det2 e.dir c
      have ht_eq : t = det2 (e'.base - e.base) c / det2 e.dir c +
          u * (det2 e'.dir c / det2 e.dir c) := by
        dsimp only [t]; rw [det2_point_sub_right, add_div, mul_div_assoc]
      have hs_eq : s = det2 e.dir (e'.base - e.base) / det2 e.dir c +
          u * (det2 e.dir e'.dir / det2 e.dir c) := by
        dsimp only [s]; rw [det2_point_sub_left, add_div, mul_div_assoc]
      have hcr := cramer_plane hD (e'.point u - e.base)
      refine ⟨⟨e.point t, ⟨t, ⟨by linarith, by linarith⟩, rfl⟩, s, by linarith, ?_⟩,
        ⟨u, hu, rfl⟩⟩
      have hpe : e'.point u = e.base + (e'.point u - e.base) := by abel
      rw [hpe, hcr]; simp only [OrientedSegment.point_eq_add_smul]; abel
    · rintro ⟨⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, s, hs, hp⟩, ⟨u, hu, rfl⟩⟩
      have hsub : e'.point u - e.base = t • e.dir + s • c := by
        rw [hp]; simp only [OrientedSegment.point_eq_add_smul]; abel
      have ht_val : det2 (e'.base - e.base) c / det2 e.dir c +
          u * (det2 e'.dir c / det2 e.dir c) = t := by
        have h1 : det2 (e'.point u - e.base) c = t * det2 e.dir c := by
          rw [hsub, det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero]
        rw [← mul_div_assoc, ← add_div, ← det2_point_sub_right, h1, mul_div_cancel_right₀ _ hD]
      have hs_val : det2 e.dir (e'.base - e.base) / det2 e.dir c +
          u * (det2 e.dir e'.dir / det2 e.dir c) = s := by
        have h1 : det2 e.dir (e'.point u - e.base) = s * det2 e.dir c := by
          rw [hsub, det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add]
        rw [← mul_div_assoc, ← add_div, ← det2_point_sub_left, h1, mul_div_cancel_right₀ _ hD]
      exact ⟨⟨u, hu, rfl, by linarith⟩, ⟨u, hu, rfl, by linarith⟩, ⟨u, hu, rfl, by linarith⟩⟩
  · push Not at hD
    rw [optToSet_intersectOption, optToSet_intersectOption]
    simp only [Set.mem_inter_iff, mem_optToSet_intersectLinear]
    constructor
    · rintro ⟨⟨⟨u, hu, rfl, hd1⟩, ⟨u₁, _, heq1, hd2⟩⟩, ⟨u₂, _, heq2, hray⟩⟩
      have h1 : u = u₁ := e'.point_injective heq1
      have h2 : u = u₂ := e'.point_injective heq2
      subst h1; subst h2
      have hdet0 : det2 e.dir (e'.point u - e.base) = 0 := by
        rw [det2_point_sub_left]; linarith
      have hy : iv.lo ≤ dot2 e.dir (e'.point u - e.base) := by
        rw [dot2_point_sub_left]; linarith
      have hdecomp := plane_decomp_of_det2_eq_zero (C.unit_mem e.dir e.dir_mem) hdet0
      let y := dot2 e.dir (e'.point u - e.base)
      refine ⟨⟨e.point iv.lo, ⟨iv.lo, ⟨le_rfl, iv.lo_le_hi⟩, rfl⟩, y - iv.lo, by linarith, ?_⟩,
        ⟨u, hu, rfl⟩⟩
      rw [hceq]
      have hpe : e'.point u = e.base + y • e.dir := by
        have : e'.point u = e.base + (e'.point u - e.base) := by abel
        rw [this, hdecomp]
      rw [hpe]; simp only [OrientedSegment.point_eq_add_smul, sub_smul]; abel
    · rintro ⟨⟨_, ⟨t, ⟨ht1, _⟩, rfl⟩, s, hs, hp⟩, ⟨u, hu, rfl⟩⟩
      have hsub : e'.point u - e.base = (t + s) • e.dir := by
        rw [hp, hceq]; simp only [OrientedSegment.point_eq_add_smul, add_smul]; abel
      have hdet0 : det2 e.dir (e'.point u - e.base) = 0 := by
        rw [hsub, det2_smul_right, det2_self, mul_zero]
      have hdot : dot2 e.dir (e'.point u - e.base) = t + s := by
        rw [hsub, dot2_smul_right, dot2_self_of_norm_one (C.unit_mem e.dir e.dir_mem), mul_one]
      rw [det2_point_sub_left] at hdet0
      rw [dot2_point_sub_left] at hdot
      exact ⟨⟨⟨u, hu, rfl, by linarith⟩, ⟨u, hu, rfl, by linarith⟩⟩, ⟨u, hu, rfl, by linarith⟩⟩
  · push Not at hD
    have hcneg : c = -e.dir :=
      (eq_or_eq_neg_of_det2_eq_zero (C.unit_mem e.dir e.dir_mem) (C.unit_mem c hc) hD).resolve_left
        hceq
    rw [optToSet_intersectOption, optToSet_intersectOption]
    simp only [Set.mem_inter_iff, mem_optToSet_intersectLinear]
    constructor
    · rintro ⟨⟨⟨u, hu, rfl, hd1⟩, ⟨u₁, _, heq1, hd2⟩⟩, ⟨u₂, _, heq2, hray⟩⟩
      have h1 : u = u₁ := e'.point_injective heq1
      have h2 : u = u₂ := e'.point_injective heq2
      subst h1; subst h2
      have hdet0 : det2 e.dir (e'.point u - e.base) = 0 := by
        rw [det2_point_sub_left]; linarith
      have hy : dot2 e.dir (e'.point u - e.base) ≤ iv.hi := by
        rw [dot2_point_sub_left]; linarith
      have hdecomp := plane_decomp_of_det2_eq_zero (C.unit_mem e.dir e.dir_mem) hdet0
      let y := dot2 e.dir (e'.point u - e.base)
      refine ⟨⟨e.point iv.hi, ⟨iv.hi, ⟨iv.lo_le_hi, le_rfl⟩, rfl⟩, iv.hi - y, by linarith, ?_⟩,
        ⟨u, hu, rfl⟩⟩
      rw [hcneg]
      have hpe : e'.point u = e.base + y • e.dir := by
        have : e'.point u = e.base + (e'.point u - e.base) := by abel
        rw [this, hdecomp]
      rw [hpe]; simp only [OrientedSegment.point_eq_add_smul, smul_neg, sub_smul]; abel
    · rintro ⟨⟨_, ⟨t, ⟨_, ht2⟩, rfl⟩, s, hs, hp⟩, ⟨u, hu, rfl⟩⟩
      have hsub : e'.point u - e.base = (t - s) • e.dir := by
        rw [hp, hcneg]; simp only [OrientedSegment.point_eq_add_smul, smul_neg, sub_smul]; abel
      have hdet0 : det2 e.dir (e'.point u - e.base) = 0 := by
        rw [hsub, det2_smul_right, det2_self, mul_zero]
      have hdot : dot2 e.dir (e'.point u - e.base) = t - s := by
        rw [hsub, dot2_smul_right, dot2_self_of_norm_one (C.unit_mem e.dir e.dir_mem), mul_one]
      rw [det2_point_sub_left] at hdet0
      rw [dot2_point_sub_left] at hdot
      exact ⟨⟨⟨u, hu, rfl, by linarith⟩, ⟨u, hu, rfl, by linarith⟩⟩, ⟨u, hu, rfl, by linarith⟩⟩

/-- Mapping `ptIntersect` over a sorted `IntervalList` yields a `.lo`-unimodal list. -/
public theorem mapPt_unimodal (e e' : OrientedSegment C) (il : IntervalList e.len) (c : Plane) :
    IsUnimodalLo (il.list.filterMap fun iv ↦ ptIntersect e e' iv c) := by
  classical
  let D := det2 e.dir c
  by_cases hD : D ≠ 0
  · let t₁ := det2 e'.dir c / D
    let t₀ := det2 (e'.base - e.base) c / D
    let s₁ := det2 e.dir e'.dir / D
    let s₀ := det2 e.dir (e'.base - e.base) / D
    let c₀ := if -s₁ < 0 then max 0 (-(-s₀) / (-s₁)) else 0
    let g₁ (iv : SubInterval e.len) := if -t₁ < 0 then max 0 (-(1 * iv.lo + (-t₀)) / (-t₁)) else 0
    let g₂ (iv : SubInterval e.len) := if t₁ < 0 then max 0 (-((-1) * iv.hi + t₀) / t₁) else 0
    apply unimodalLo_of_max_two_monotone il _ c₀ g₁ g₂
    · exact mono_linear_lo (-t₁) 1 (-t₀) SubInterval.lo fun x y h ↦ le_trans x.lo_le_hi (le_of_lt h)
    · exact mono_linear_lo t₁ (-1) t₀ SubInterval.hi fun x y h ↦ le_trans (le_of_lt h) y.lo_le_hi
    · intro a iv hfa
      unfold ptIntersect at hfa
      dsimp only at hfa
      have hD' : det2 e.dir c ≠ 0 := hD
      rw [ite_eq_left_of_eq_true _ _ (eq_true hD')] at hfa
      obtain ⟨iv_s, iv_lh, hs, hlh, hlo1⟩ := intersectOption_lo hfa
      obtain ⟨iv_l, iv_h, hl, hh, hlo2⟩ := intersectOption_lo hlh
      rw [hlo1, hlo2, intersectLinear_lo hs, intersectLinear_lo hl, intersectLinear_lo hh]
      simp only [c₀, g₁, g₂, t₁, t₀, s₁, s₀, D, one_mul, neg_one_mul]
      congr 2; ring_nf
  · let d₁ := det2 e.dir e'.dir
    let d₀ := det2 e.dir (e'.base - e.base)
    let c₀ := max (if d₁ < 0 then max 0 (-d₀ / d₁) else 0)
      (if -d₁ < 0 then max 0 (-(-d₀) / (-d₁)) else 0)
    let y₁ := dot2 e.dir e'.dir
    let y₀ := dot2 e.dir (e'.base - e.base)
    by_cases hceq : c = e.dir
    · let g₁ (iv : SubInterval e.len) :=
        if -y₁ < 0 then max 0 (-(1 * iv.lo + (-y₀)) / (-y₁)) else 0
      apply unimodalLo_of_max_two_monotone il _ c₀ g₁ (fun _ ↦ 0)
      · exact mono_linear_lo (-y₁) 1 (-y₀) SubInterval.lo fun x y h ↦
          le_trans x.lo_le_hi (le_of_lt h)
      · exact Or.inl fun _ _ _ ↦ le_rfl
      · intro a iv hfa
        unfold ptIntersect at hfa
        dsimp only at hfa
        have hD' : ¬ det2 e.dir c ≠ 0 := hD
        rw [ite_eq_right_of_eq_false _ _ (eq_false hD'),
          ite_eq_left_of_eq_true _ _ (eq_true hceq)] at hfa
        obtain ⟨iv_line, iv_ray, hline, hray, hlo1⟩ := intersectOption_lo hfa
        obtain ⟨iv_d1, iv_d2, hd1, hd2, hlo_line⟩ := intersectOption_lo hline
        rw [hlo1, hlo_line, intersectLinear_lo hd1, intersectLinear_lo hd2, intersectLinear_lo hray]
        have hg1_nonneg : 0 ≤ g₁ a := by
          dsimp only [g₁]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
        have hmax0 : max (g₁ a) 0 = g₁ a := max_eq_left hg1_nonneg
        rw [hmax0]
        simp only [c₀, g₁, d₁, d₀, y₁, y₀, one_mul]
        congr 2
    · let g₁ (iv : SubInterval e.len) :=
        if y₁ < 0 then max 0 (-((-1) * iv.hi + y₀) / y₁) else 0
      apply unimodalLo_of_max_two_monotone il _ c₀ g₁ (fun _ ↦ 0)
      · exact mono_linear_lo y₁ (-1) y₀ SubInterval.hi fun x y h ↦
          le_trans (le_of_lt h) y.lo_le_hi
      · exact Or.inl fun _ _ _ ↦ le_rfl
      · intro a iv hfa
        unfold ptIntersect at hfa
        dsimp only at hfa
        have hD' : ¬ det2 e.dir c ≠ 0 := hD
        rw [ite_eq_right_of_eq_false _ _ (eq_false hD'),
          ite_eq_right_of_eq_false _ _ (eq_false hceq)] at hfa
        obtain ⟨iv_line, iv_ray, hline, hray, hlo1⟩ := intersectOption_lo hfa
        obtain ⟨iv_d1, iv_d2, hd1, hd2, hlo_line⟩ := intersectOption_lo hline
        rw [hlo1, hlo_line, intersectLinear_lo hd1, intersectLinear_lo hd2, intersectLinear_lo hray]
        have hg1_nonneg : 0 ≤ g₁ a := by
          dsimp only [g₁]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
        have hmax0 : max (g₁ a) 0 = g₁ a := max_eq_left hg1_nonneg
        rw [hmax0]
        simp only [c₀, g₁, d₁, d₀, y₁, y₀, neg_one_mul]
        congr 2; ring_nf

/-- Linear-time `TimeM ℕ` computation of `PT (il.unionSet e) c ∩ e'.toSet` as an `IntervalList`. -/
public noncomputable def mapPtListM (e e' : OrientedSegment C) (il : IntervalList e.len)
    (c : Plane) : TimeM ℕ (IntervalList e'.len) := do
  TimeM.tick (il.card + 1)
  let raw := il.list.filterMap fun iv ↦ ptIntersect e e' iv c
  unimodalToIntervalListM raw (mapPt_unimodal e e' il c)

/-- Correctness, cardinality bound, and linear tick bound for `mapPtListM`. -/
public theorem mapPtListM_spec (e e' : OrientedSegment C) (il : IntervalList e.len)
    {c : Plane} (hc : c ∈ C.dirs) :
    (mapPtListM e e' il c).ret.unionSet e' = PT (il.unionSet e) c ∩ e'.toSet ∧
    (mapPtListM e e' il c).ret.card ≤ il.card ∧
    (mapPtListM e e' il c).time ≤ 4 * il.card + 4 := by
  let raw := il.list.filterMap fun iv ↦ ptIntersect e e' iv c
  have hraw_len : raw.length ≤ il.list.length := List.length_filterMap_le _ _
  have hspec := unimodalToIntervalListM_spec e' raw (mapPt_unimodal e e' il c)
  unfold mapPtListM
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  refine ⟨?_, ?_, ?_⟩
  · rw [hspec.1]
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_PT_iff, IntervalList.mem_unionSet_iff,
      List.mem_filterMap, exists_prop, raw]
    constructor
    · rintro ⟨iv', ⟨iv, hiv, hpt⟩, hp'⟩
      have hmem : p ∈ optToSet e' (ptIntersect e e' iv c) := by
        rw [hpt, optToSet_some]; exact hp'
      rw [optToSet_ptIntersect e e' iv hc, Set.mem_inter_iff, mem_PT_iff] at hmem
      obtain ⟨⟨q, hqiv, t, ht, hp⟩, hpe'⟩ := hmem
      exact ⟨⟨q, ⟨iv, hiv, hqiv⟩, t, ht, hp⟩, hpe'⟩
    · rintro ⟨⟨q, ⟨iv, hiv, hqiv⟩, t, ht, hp⟩, hpe'⟩
      have hmem : p ∈ PT (iv.toSet e) c ∩ e'.toSet :=
        ⟨mem_PT_iff.2 ⟨q, hqiv, t, ht, hp⟩, hpe'⟩
      rw [← optToSet_ptIntersect e e' iv hc] at hmem
      obtain ⟨iv', hpt, hp'⟩ := (mem_optToSet_iff e' _).1 hmem
      exact ⟨iv', ⟨iv, hiv, hpt⟩, hp'⟩
  · exact le_trans hspec.2.1 hraw_len
  · have ht := hspec.2.2
    change (il.list.length + 1) + (unimodalToIntervalListM raw _).time ≤ 4 * il.list.length + 4
    omega

/-! ### Exact `O(1)` intersection `psiIntersect` for `ψ(iv, c_a, c_j) ∩ e'` -/

/-- Exact closed-form intersection of `ψ(iv, c_a, c_j)` with a target segment `e'`. -/
public noncomputable def psiIntersect (e e' : OrientedSegment C) (iv : SubInterval e.len)
    (c_a c_j : Plane) : Option (SubInterval e'.len) :=
  let D := det2 c_a c_j
  let _ := Classical.propDecidable (D ≠ 0)
  let _ := Classical.propDecidable (c_a = c_j)
  if D ≠ 0 then
    let a₁ := det2 e.dir c_j / D
    let a₂ := det2 c_a e.dir / D
    let b₁₁ := det2 e'.dir c_j / D
    let b₁₀ := det2 (e'.base - e.base) c_j / D
    let b₂₁ := det2 c_a e'.dir / D
    let b₂₀ := det2 c_a (e'.base - e.base) / D
    let _ := Classical.propDecidable (0 ≤ a₁)
    let _ := Classical.propDecidable (0 ≤ a₂)
    let _ := Classical.propDecidable (a₁ < 0 ∧ 0 < a₂)
    let _ := Classical.propDecidable (a₂ < 0 ∧ 0 < a₁)
    let k₁ := if 0 ≤ a₁ then a₁ * iv.lo else a₁ * iv.hi
    let k₂ := if 0 ≤ a₂ then a₂ * iv.lo else a₂ * iv.hi
    let o₁ := intersectLinear e'.len e'.len_nonneg (-b₁₁) (k₁ - b₁₀)
    let o₂ := intersectLinear e'.len e'.len_nonneg (-b₂₁) (k₂ - b₂₀)
    let o₃ :=
      if a₁ < 0 ∧ 0 < a₂ then
        intersectLinear e'.len e'.len_nonneg (a₁ * b₂₁ - a₂ * b₁₁) (a₁ * b₂₀ - a₂ * b₁₀)
      else
        some (SubInterval.full e'.len_nonneg)
    let o₄ :=
      if a₂ < 0 ∧ 0 < a₁ then
        intersectLinear e'.len e'.len_nonneg (a₂ * b₁₁ - a₁ * b₂₁) (a₂ * b₁₀ - a₁ * b₂₀)
      else
        some (SubInterval.full e'.len_nonneg)
    intersectOption (intersectOption o₃ o₄) (intersectOption o₁ o₂)
  else if c_a = c_j then
    ptIntersect e e' iv c_j
  else
    let D' := det2 e.dir c_j
    let _ := Classical.propDecidable (D' ≠ 0)
    if D' ≠ 0 then
      let t₁ := det2 e'.dir c_j / D'
      let t₀ := det2 (e'.base - e.base) c_j / D'
      let o_lo := intersectLinear e'.len e'.len_nonneg (-t₁) (iv.lo - t₀)
      let o_hi := intersectLinear e'.len e'.len_nonneg t₁ (t₀ - iv.hi)
      intersectOption o_lo o_hi
    else
      let d₁ := det2 e.dir e'.dir
      let d₀ := det2 e.dir (e'.base - e.base)
      intersectOption
        (intersectLinear e'.len e'.len_nonneg d₁ d₀)
        (intersectLinear e'.len e'.len_nonneg (-d₁) (-d₀))

/-- Exact geometric soundness and completeness of `psiIntersect`:
`optToSet e' (psiIntersect e e' iv c_a c_j) = psi (iv.toSet e) c_a c_j ∩ e'.toSet`. -/
public theorem optToSet_psiIntersect (e e' : OrientedSegment C) (iv : SubInterval e.len)
    {c_a c_j : Plane} (hca : c_a ∈ C.dirs) (hcj : c_j ∈ C.dirs) :
    optToSet e' (psiIntersect e e' iv c_a c_j) = psi (iv.toSet e) c_a c_j ∩ e'.toSet := by
  ext p
  unfold psiIntersect
  dsimp only
  by_cases hD : det2 c_a c_j ≠ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hD)]
    rw [optToSet_intersectOption, optToSet_intersectOption, optToSet_intersectOption]
    simp only [Set.mem_inter_iff, mem_psi_iff, SubInterval.mem_toSet_iff, e'.mem_toSet_iff]
    let a₁ := det2 e.dir c_j / det2 c_a c_j
    let a₂ := det2 c_a e.dir / det2 c_a c_j
    let b₁₁ := det2 e'.dir c_j / det2 c_a c_j
    let b₁₀ := det2 (e'.base - e.base) c_j / det2 c_a c_j
    let b₂₁ := det2 c_a e'.dir / det2 c_a c_j
    let b₂₀ := det2 c_a (e'.base - e.base) / det2 c_a c_j
    have hfm_equiv : ∀ u : ℝ,
        (∃ t ∈ Set.Icc iv.lo iv.hi, ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ 0 ≤ s₂ ∧
          e'.point u = e.point t + s₁ • c_a + s₂ • c_j) ↔
        (∃ t ∈ Set.Icc iv.lo iv.hi, a₁ * t ≤ b₁₁ * u + b₁₀ ∧ a₂ * t ≤ b₂₁ * u + b₂₀) := by
      intro u
      constructor
      · rintro ⟨t, ht, s₁, s₂, hs1, hs2, hpu⟩
        have hsub : e'.point u - e.point t = s₁ • c_a + s₂ • c_j := by rw [hpu]; abel
        have h1 : det2 (e'.point u - e.point t) c_j = s₁ * det2 c_a c_j := by
          rw [hsub, det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero, add_zero]
        have h2 : det2 c_a (e'.point u - e.point t) = s₂ * det2 c_a c_j := by
          rw [hsub, det2_add_right, det2_smul_right, det2_smul_right, det2_self, mul_zero, zero_add]
        have he1 : b₁₁ * u + b₁₀ - a₁ * t = s₁ := by
          have hs' : e'.point u - e.point t = (e'.point u - e.base) - t • e.dir := by
            simp only [OrientedSegment.point_eq_add_smul]; abel
          have hd' : det2 (e'.point u - e.point t) c_j =
              det2 (e'.base - e.base) c_j + u * det2 e'.dir c_j - t * det2 e.dir c_j := by
            rw [hs', det2_sub_left, det2_smul_left, det2_point_sub_right]
          dsimp only [b₁₁, b₁₀, a₁]
          field_simp [hD]
          linear_combination -hd' + h1
        have he2 : b₂₁ * u + b₂₀ - a₂ * t = s₂ := by
          have hs' : e'.point u - e.point t = (e'.point u - e.base) - t • e.dir := by
            simp only [OrientedSegment.point_eq_add_smul]; abel
          have hd' : det2 c_a (e'.point u - e.point t) =
              det2 c_a (e'.base - e.base) + u * det2 c_a e'.dir - t * det2 c_a e.dir := by
            rw [hs', det2_sub_right, det2_smul_right, det2_point_sub_left]
          dsimp only [b₂₁, b₂₀, a₂]
          field_simp [hD]
          linear_combination -hd' + h2
        exact ⟨t, ht, by linarith, by linarith⟩
      · rintro ⟨t, ht, h1, h2⟩
        let s₁ := b₁₁ * u + b₁₀ - a₁ * t
        let s₂ := b₂₁ * u + b₂₀ - a₂ * t
        have hs1 : 0 ≤ s₁ := by dsimp only [s₁]; linarith
        have hs2 : 0 ≤ s₂ := by dsimp only [s₂]; linarith
        have hcr := cramer_plane hD (e'.point u - e.point t)
        have hs' : e'.point u - e.point t = (e'.point u - e.base) - t • e.dir := by
          simp only [OrientedSegment.point_eq_add_smul]; abel
        have hs1_eq : det2 (e'.point u - e.point t) c_j / det2 c_a c_j = s₁ := by
          rw [hs', det2_sub_left, det2_smul_left, det2_point_sub_right]
          dsimp only [s₁, b₁₁, b₁₀, a₁]; ring
        have hs2_eq : det2 c_a (e'.point u - e.point t) / det2 c_a c_j = s₂ := by
          rw [hs', det2_sub_right, det2_smul_right, det2_point_sub_left]
          dsimp only [s₂, b₂₁, b₂₀, a₂]; ring
        refine ⟨t, ht, s₁, s₂, hs1, hs2, ?_⟩
        rw [hs1_eq, hs2_eq] at hcr
        calc e'.point u = e.point t + (e'.point u - e.point t) := by abel
          _ = e.point t + (s₁ • c_a + s₂ • c_j) := by rw [hcr]
          _ = e.point t + s₁ • c_a + s₂ • c_j := by abel
    have hopt3 : ∀ u ∈ Set.Icc (0 : ℝ) e'.len,
        e'.point u ∈ optToSet e'
          (@ite _ (a₁ < 0 ∧ 0 < a₂) (Classical.propDecidable _)
            (intersectLinear e'.len e'.len_nonneg (a₁ * b₂₁ - a₂ * b₁₁) (a₁ * b₂₀ - a₂ * b₁₀))
            (some (SubInterval.full e'.len_nonneg))) ↔
        (if a₁ < 0 ∧ 0 < a₂ then a₁ * (b₂₁ * u + b₂₀) ≤ a₂ * (b₁₁ * u + b₁₀) else True) := by
      intro u hu
      by_cases h3 : a₁ < 0 ∧ 0 < a₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3), ite_eq_left_of_eq_true _ _ (eq_true h3),
          mem_optToSet_intersectLinear]
        constructor
        · rintro ⟨u', _, heq, hle⟩
          have := e'.point_injective heq; subst this; linarith
        · intro hle
          exact ⟨u, hu, rfl, by linarith⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h3),
          optToSet_some, SubInterval.full_toSet, e'.mem_toSet_iff]
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨u, hu, rfl⟩⟩
    have hopt4 : ∀ u ∈ Set.Icc (0 : ℝ) e'.len,
        e'.point u ∈ optToSet e'
          (@ite _ (a₂ < 0 ∧ 0 < a₁) (Classical.propDecidable _)
            (intersectLinear e'.len e'.len_nonneg (a₂ * b₁₁ - a₁ * b₂₁) (a₂ * b₁₀ - a₁ * b₂₀))
            (some (SubInterval.full e'.len_nonneg))) ↔
        (if a₂ < 0 ∧ 0 < a₁ then a₂ * (b₁₁ * u + b₁₀) ≤ a₁ * (b₂₁ * u + b₂₀) else True) := by
      intro u hu
      by_cases h4 : a₂ < 0 ∧ 0 < a₁
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h4), ite_eq_left_of_eq_true _ _ (eq_true h4),
          mem_optToSet_intersectLinear]
        constructor
        · rintro ⟨u', _, heq, hle⟩
          have := e'.point_injective heq; subst this; linarith
        · intro hle
          exact ⟨u, hu, rfl, by linarith⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h4), ite_eq_right_of_eq_false _ _ (eq_false h4),
          optToSet_some, SubInterval.full_toSet, e'.mem_toSet_iff]
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨u, hu, rfl⟩⟩
    constructor
    · rintro ⟨⟨h3, h4⟩, h1, h2⟩
      obtain ⟨u, hu, rfl, h1le⟩ := (mem_optToSet_intersectLinear e' _ _).1 h1
      obtain ⟨u₂, _, heq2, h2le⟩ := (mem_optToSet_intersectLinear e' _ _).1 h2
      have := e'.point_injective heq2; subst this
      have h3' := (hopt3 u hu).1 h3
      have h4' := (hopt4 u hu).1 h4
      have h1' : (if 0 ≤ a₁ then a₁ * iv.lo ≤ b₁₁ * u + b₁₀ else a₁ * iv.hi ≤ b₁₁ * u + b₁₀) := by
        split_ifs at h1le ⊢ <;> linarith
      have h2' : (if 0 ≤ a₂ then a₂ * iv.lo ≤ b₂₁ * u + b₂₀ else a₂ * iv.hi ≤ b₂₁ * u + b₂₀) := by
        split_ifs at h2le ⊢ <;> linarith
      obtain ⟨t, ht, s₁, s₂, hs1, hs2, hpu⟩ :=
        (hfm_equiv u).2 ((exists_mem_Icc_two_linear iv.lo_le_hi).2 ⟨h1', h2', h3', h4'⟩)
      exact ⟨⟨e.point t, ⟨t, ht, rfl⟩, s₁, s₂, hs1, hs2, hpu⟩, ⟨u, hu, rfl⟩⟩
    · rintro ⟨⟨_, ⟨t, ht, rfl⟩, s₁, s₂, hs1, hs2, hp⟩, ⟨u, hu, rfl⟩⟩
      have hfm := (exists_mem_Icc_two_linear iv.lo_le_hi).1
        ((hfm_equiv u).1 ⟨t, ht, s₁, s₂, hs1, hs2, hp⟩)
      refine ⟨⟨(hopt3 u hu).2 hfm.2.2.1, (hopt4 u hu).2 hfm.2.2.2⟩,
        (mem_optToSet_intersectLinear e' _ _).2 ⟨u, hu, rfl, ?_⟩,
        (mem_optToSet_intersectLinear e' _ _).2 ⟨u, hu, rfl, ?_⟩⟩
      · have h1 := hfm.1; split_ifs at h1 ⊢ <;> linarith
      · have h2 := hfm.2.1; split_ifs at h2 ⊢ <;> linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hD)]
    by_cases hceq : c_a = c_j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hceq)]
      rw [optToSet_ptIntersect e e' iv hcj, hceq]
      simp only [Set.mem_inter_iff, mem_PT_iff, mem_psi_iff]
      constructor
      · rintro ⟨⟨q, hq, t, ht, hp⟩, hpe'⟩
        exact ⟨⟨q, hq, t, 0, ht, le_rfl, by simp [hp]⟩, hpe'⟩
      · rintro ⟨⟨q, hq, t₁, t₂, ht1, ht2, hp⟩, hpe'⟩
        exact ⟨⟨q, hq, t₁ + t₂, add_nonneg ht1 ht2, by rw [hp, add_smul, add_assoc]⟩, hpe'⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hceq)]
      push Not at hD
      have hca_neg : c_a = -c_j :=
        neg_eq_iff_eq_neg.1
          ((eq_or_eq_neg_of_det2_eq_zero (C.unit_mem c_a hca) (C.unit_mem c_j hcj) hD).resolve_left
            (Ne.symm hceq)).symm
      by_cases hD' : det2 e.dir c_j ≠ 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hD')]
        rw [optToSet_intersectOption]
        simp only [Set.mem_inter_iff, mem_optToSet_intersectLinear, mem_psi_iff,
          SubInterval.mem_toSet_iff, e'.mem_toSet_iff]
        constructor
        · rintro ⟨⟨u, hu, rfl, hlo⟩, ⟨u₂, _, heq2, hhi⟩⟩
          have := e'.point_injective heq2; subst this
          let t := det2 (e'.point u - e.base) c_j / det2 e.dir c_j
          let s := det2 e.dir (e'.point u - e.base) / det2 e.dir c_j
          have ht_eq : t = det2 (e'.base - e.base) c_j / det2 e.dir c_j +
              u * (det2 e'.dir c_j / det2 e.dir c_j) := by
            dsimp only [t]; rw [det2_point_sub_right, add_div, mul_div_assoc]
          have hcr := cramer_plane hD' (e'.point u - e.base)
          have hpe : e'.point u = e.point t + s • c_j := by
            have : e'.point u = e.base + (e'.point u - e.base) := by abel
            rw [this, hcr]; simp only [OrientedSegment.point_eq_add_smul]; abel
          refine ⟨⟨e.point t, ⟨t, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩, ⟨u, hu, rfl⟩⟩
          by_cases hs : 0 ≤ s
          · exact ⟨0, s, le_rfl, hs, by simp [hpe]⟩
          · exact ⟨-s, 0, by linarith, le_rfl, by rw [hca_neg, hpe]; simp⟩
        · rintro ⟨⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, s₁, s₂, _, _, hp⟩, ⟨u, hu, rfl⟩⟩
          have hsub : e'.point u - e.base = t • e.dir + (s₂ - s₁) • c_j := by
            rw [hp, hca_neg]; simp only [OrientedSegment.point_eq_add_smul, smul_neg,
              sub_smul]; abel
          have ht_val : det2 (e'.base - e.base) c_j / det2 e.dir c_j +
              u * (det2 e'.dir c_j / det2 e.dir c_j) = t := by
            have h1 : det2 (e'.point u - e.base) c_j = t * det2 e.dir c_j := by
              rw [hsub, det2_add_left, det2_smul_left, det2_smul_left, det2_self, mul_zero,
                add_zero]
            rw [← mul_div_assoc, ← add_div, ← det2_point_sub_right, h1, mul_div_cancel_right₀ _ hD']
          exact ⟨⟨u, hu, rfl, by linarith⟩, ⟨u, hu, rfl, by linarith⟩⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hD')]
        push Not at hD'
        have hcj_par := eq_or_eq_neg_of_det2_eq_zero (C.unit_mem e.dir e.dir_mem)
          (C.unit_mem c_j hcj) hD'
        rw [optToSet_intersectOption]
        simp only [Set.mem_inter_iff, mem_optToSet_intersectLinear, mem_psi_iff,
          SubInterval.mem_toSet_iff, e'.mem_toSet_iff]
        constructor
        · rintro ⟨⟨u, hu, rfl, hd1⟩, ⟨u₂, _, heq2, hd2⟩⟩
          have := e'.point_injective heq2; subst this
          have hdet0 : det2 e.dir (e'.point u - e.base) = 0 := by
            rw [det2_point_sub_left]; linarith
          have hdecomp := plane_decomp_of_det2_eq_zero (C.unit_mem e.dir e.dir_mem) hdet0
          let y := dot2 e.dir (e'.point u - e.base)
          have hpe : e'.point u = e.point iv.lo + (y - iv.lo) • e.dir := by
            have : e'.point u = e.base + (e'.point u - e.base) := by abel
            rw [this, hdecomp]; simp only [OrientedSegment.point_eq_add_smul, sub_smul]; abel
          refine ⟨⟨e.point iv.lo, ⟨iv.lo, ⟨le_rfl, iv.lo_le_hi⟩, rfl⟩, ?_⟩, ⟨u, hu, rfl⟩⟩
          rcases hcj_par with hcj_eq | hcj_neg
          · by_cases hy : iv.lo ≤ y
            · exact ⟨0, y - iv.lo, le_rfl, by linarith, by rw [hcj_eq, hpe]; simp⟩
            · exact ⟨iv.lo - y, 0, by linarith, le_rfl, by
                rw [hca_neg, hcj_eq, hpe]; simp [smul_neg, sub_smul]⟩
          · by_cases hy : y ≤ iv.lo
            · exact ⟨0, iv.lo - y, le_rfl, by linarith, by
                rw [hcj_neg, hpe]; simp [smul_neg, sub_smul]⟩
            · exact ⟨y - iv.lo, 0, by linarith, le_rfl, by
                have hca_eq : c_a = e.dir := by rw [hca_neg, hcj_neg, neg_neg]
                rw [hca_eq, hpe]; simp⟩
        · rintro ⟨⟨_, ⟨t, _, rfl⟩, s₁, s₂, _, _, hp⟩, ⟨u, hu, rfl⟩⟩
          have hdet_cj : det2 e.dir c_j = 0 := hD'
          have hdet_ca : det2 e.dir c_a = 0 := by rw [hca_neg, det2_neg_right, hdet_cj, neg_zero]
          have hdet0 : det2 e.dir (e'.point u - e.base) = 0 := by
            have hsub : e'.point u - e.base = t • e.dir + s₁ • c_a + s₂ • c_j := by
              rw [hp]; simp only [OrientedSegment.point_eq_add_smul]; abel
            rw [hsub, det2_add_right, det2_add_right, det2_smul_right, det2_smul_right,
              det2_smul_right, det2_self, hdet_ca, hdet_cj]
            ring
          rw [det2_point_sub_left] at hdet0
          exact ⟨⟨u, hu, rfl, by linarith⟩, ⟨u, hu, rfl, by linarith⟩⟩

/-- Mapping `psiIntersect` over a sorted `IntervalList` yields a `.lo`-unimodal list. -/
public theorem mapPsi_unimodal (e e' : OrientedSegment C) (il : IntervalList e.len)
    (c_a c_j : Plane) :
    IsUnimodalLo (il.list.filterMap fun iv ↦ psiIntersect e e' iv c_a c_j) := by
  classical
  let D := det2 c_a c_j
  by_cases hD : D ≠ 0
  · let a₁ := det2 e.dir c_j / D
    let a₂ := det2 c_a e.dir / D
    let b₁₁ := det2 e'.dir c_j / D
    let b₁₀ := det2 (e'.base - e.base) c_j / D
    let b₂₁ := det2 c_a e'.dir / D
    let b₂₀ := det2 c_a (e'.base - e.base) / D
    let c₃ := if a₁ < 0 ∧ 0 < a₂ then
        (if a₁ * b₂₁ - a₂ * b₁₁ < 0 then max 0 (-(a₁ * b₂₀ - a₂ * b₁₀) / (a₁ * b₂₁ - a₂ * b₁₁))
          else 0)
      else 0
    let c₄ := if a₂ < 0 ∧ 0 < a₁ then
        (if a₂ * b₁₁ - a₁ * b₂₁ < 0 then max 0 (-(a₂ * b₁₀ - a₁ * b₂₀) / (a₂ * b₁₁ - a₁ * b₂₁))
          else 0)
      else 0
    let c₀ := max c₃ c₄
    let f₁ (iv : SubInterval e.len) := if 0 ≤ a₁ then iv.lo else iv.hi
    let f₂ (iv : SubInterval e.len) := if 0 ≤ a₂ then iv.lo else iv.hi
    let g₁ (iv : SubInterval e.len) :=
      if -b₁₁ < 0 then max 0 (-(a₁ * f₁ iv + (-b₁₀)) / (-b₁₁)) else 0
    let g₂ (iv : SubInterval e.len) :=
      if -b₂₁ < 0 then max 0 (-(a₂ * f₂ iv + (-b₂₀)) / (-b₂₁)) else 0
    apply unimodalLo_of_max_two_monotone il _ c₀ g₁ g₂
    · exact mono_linear_lo (-b₁₁) a₁ (-b₁₀) f₁ fun x y h ↦ by
        dsimp only [f₁]; split_ifs
        · exact le_trans x.lo_le_hi (le_of_lt h)
        · exact le_trans (le_of_lt h) y.lo_le_hi
    · exact mono_linear_lo (-b₂₁) a₂ (-b₂₀) f₂ fun x y h ↦ by
        dsimp only [f₂]; split_ifs
        · exact le_trans x.lo_le_hi (le_of_lt h)
        · exact le_trans (le_of_lt h) y.lo_le_hi
    · intro a iv hfa
      unfold psiIntersect at hfa
      dsimp only at hfa
      have hD' : det2 c_a c_j ≠ 0 := hD
      rw [ite_eq_left_of_eq_true _ _ (eq_true hD')] at hfa
      obtain ⟨iv34, iv12, h34, h12, hlo0⟩ := intersectOption_lo hfa
      obtain ⟨iv3, iv4, h3, h4, hlo34⟩ := intersectOption_lo h34
      obtain ⟨iv1, iv2, h1, h2, hlo12⟩ := intersectOption_lo h12
      have hiv3 : iv3.lo = c₃ := by
        dsimp only [c₃]
        by_cases hc : a₁ < 0 ∧ 0 < a₂
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h3
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          exact intersectLinear_lo h3
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h3
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
          injection h3 with h3'
          rw [← h3', SubInterval.full_lo]
      have hiv4 : iv4.lo = c₄ := by
        dsimp only [c₄]
        by_cases hc : a₂ < 0 ∧ 0 < a₁
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h4
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          exact intersectLinear_lo h4
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h4
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
          injection h4 with h4'
          rw [← h4', SubInterval.full_lo]
      rw [hlo0, hlo34, hlo12, hiv3, hiv4, intersectLinear_lo h1, intersectLinear_lo h2]
      have h1eq : (if -b₁₁ < 0 then max 0 (-((if 0 ≤ a₁ then a₁ * a.lo else a₁ * a.hi) - b₁₀) /
          -b₁₁) else 0) = g₁ a := by
        dsimp only [g₁, f₁]; split_ifs <;> ring_nf
      have h2eq : (if -b₂₁ < 0 then max 0 (-((if 0 ≤ a₂ then a₂ * a.lo else a₂ * a.hi) - b₂₀) /
          -b₂₁) else 0) = g₂ a := by
        dsimp only [g₂, f₂]; split_ifs <;> ring_nf
      exact congrArg (max c₀) (congrArg₂ max h1eq h2eq)
  · by_cases hceq : c_a = c_j
    · have hfn : (fun iv ↦ psiIntersect e e' iv c_a c_j) = fun iv ↦ ptIntersect e e' iv c_j := by
        funext iv; unfold psiIntersect; dsimp only
        have hD' : ¬ det2 c_a c_j ≠ 0 := hD
        rw [ite_eq_right_of_eq_false _ _ (eq_false hD'),
          ite_eq_left_of_eq_true _ _ (eq_true hceq)]
      rw [hfn]
      exact mapPt_unimodal e e' il c_j
    · by_cases hD' : det2 e.dir c_j ≠ 0
      · let t₁ := det2 e'.dir c_j / det2 e.dir c_j
        let t₀ := det2 (e'.base - e.base) c_j / det2 e.dir c_j
        let g₁ (iv : SubInterval e.len) :=
          if -t₁ < 0 then max 0 (-(1 * iv.lo + (-t₀)) / (-t₁)) else 0
        let g₂ (iv : SubInterval e.len) :=
          if t₁ < 0 then max 0 (-((-1) * iv.hi + t₀) / t₁) else 0
        apply unimodalLo_of_max_two_monotone il _ 0 g₁ g₂
        · exact mono_linear_lo (-t₁) 1 (-t₀) SubInterval.lo fun x y h ↦
            le_trans x.lo_le_hi (le_of_lt h)
        · exact mono_linear_lo t₁ (-1) t₀ SubInterval.hi fun x y h ↦
            le_trans (le_of_lt h) y.lo_le_hi
        · intro a iv hfa
          unfold psiIntersect at hfa
          dsimp only at hfa
          have hD0 : ¬ det2 c_a c_j ≠ 0 := hD
          rw [ite_eq_right_of_eq_false _ _ (eq_false hD0),
            ite_eq_right_of_eq_false _ _ (eq_false hceq),
            ite_eq_left_of_eq_true _ _ (eq_true hD')] at hfa
          obtain ⟨iv1, iv2, h1, h2, hlo⟩ := intersectOption_lo hfa
          rw [hlo, intersectLinear_lo h1, intersectLinear_lo h2]
          have h1nn : 0 ≤ g₁ a := by
            dsimp only [g₁]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
          have h2nn : 0 ≤ g₂ a := by
            dsimp only [g₂]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
          rw [max_eq_right (le_trans h1nn (le_max_left _ _))]
          simp only [g₁, g₂, t₁, t₀, one_mul, neg_one_mul]
          congr 1; ring_nf
      · let d₁ := det2 e.dir e'.dir
        let d₀ := det2 e.dir (e'.base - e.base)
        let c₀ := max (if d₁ < 0 then max 0 (-d₀ / d₁) else 0)
          (if -d₁ < 0 then max 0 (-(-d₀) / (-d₁)) else 0)
        apply unimodalLo_of_max_two_monotone il _ c₀ (fun _ ↦ 0) (fun _ ↦ 0)
          (Or.inl fun _ _ _ ↦ le_rfl) (Or.inl fun _ _ _ ↦ le_rfl)
        intro a iv hfa
        unfold psiIntersect at hfa
        dsimp only at hfa
        have hD0 : ¬ det2 c_a c_j ≠ 0 := hD
        rw [ite_eq_right_of_eq_false _ _ (eq_false hD0),
          ite_eq_right_of_eq_false _ _ (eq_false hceq),
          ite_eq_right_of_eq_false _ _ (eq_false hD')] at hfa
        obtain ⟨iv1, iv2, h1, h2, hlo⟩ := intersectOption_lo hfa
        rw [hlo, intersectLinear_lo h1, intersectLinear_lo h2]
        have hc0nn : 0 ≤ c₀ := by
          apply le_trans _ (le_max_left _ _); split_ifs <;> [exact le_max_left _ _; exact le_rfl]
        rw [max_self, max_eq_left hc0nn]

/-- Linear-time `TimeM ℕ` computation of `psi (il.unionSet e) c_a c_j ∩ e'.toSet` as an
`IntervalList`. -/
public noncomputable def mapPsiListM (e e' : OrientedSegment C) (il : IntervalList e.len)
    (c_a c_j : Plane) : TimeM ℕ (IntervalList e'.len) := do
  TimeM.tick (il.card + 1)
  let raw := il.list.filterMap fun iv ↦ psiIntersect e e' iv c_a c_j
  unimodalToIntervalListM raw (mapPsi_unimodal e e' il c_a c_j)

/-- Correctness, cardinality bound, and linear tick bound for `mapPsiListM`. -/
public theorem mapPsiListM_spec (e e' : OrientedSegment C) (il : IntervalList e.len)
    {c_a c_j : Plane} (hca : c_a ∈ C.dirs) (hcj : c_j ∈ C.dirs) :
    (mapPsiListM e e' il c_a c_j).ret.unionSet e' =
      psi (il.unionSet e) c_a c_j ∩ e'.toSet ∧
    (mapPsiListM e e' il c_a c_j).ret.card ≤ il.card ∧
    (mapPsiListM e e' il c_a c_j).time ≤ 4 * il.card + 4 := by
  let raw := il.list.filterMap fun iv ↦ psiIntersect e e' iv c_a c_j
  have hraw_len : raw.length ≤ il.list.length := List.length_filterMap_le _ _
  have hspec := unimodalToIntervalListM_spec e' raw (mapPsi_unimodal e e' il c_a c_j)
  unfold mapPsiListM
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  refine ⟨?_, ?_, ?_⟩
  · rw [hspec.1]
    ext p
    simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_psi_iff, IntervalList.mem_unionSet_iff,
      List.mem_filterMap, exists_prop, raw]
    constructor
    · rintro ⟨iv', ⟨iv, hiv, hpsi⟩, hp'⟩
      have hmem : p ∈ optToSet e' (psiIntersect e e' iv c_a c_j) := by
        rw [hpsi, optToSet_some]; exact hp'
      rw [optToSet_psiIntersect e e' iv hca hcj, Set.mem_inter_iff, mem_psi_iff] at hmem
      obtain ⟨⟨q, hqiv, t₁, t₂, ht1, ht2, hp⟩, hpe'⟩ := hmem
      exact ⟨⟨q, ⟨iv, hiv, hqiv⟩, t₁, t₂, ht1, ht2, hp⟩, hpe'⟩
    · rintro ⟨⟨q, ⟨iv, hiv, hqiv⟩, t₁, t₂, ht1, ht2, hp⟩, hpe'⟩
      have hmem : p ∈ psi (iv.toSet e) c_a c_j ∩ e'.toSet :=
        ⟨mem_psi_iff.2 ⟨q, hqiv, t₁, t₂, ht1, ht2, hp⟩, hpe'⟩
      rw [← optToSet_psiIntersect e e' iv hca hcj] at hmem
      obtain ⟨iv', hpsi, hp'⟩ := (mem_optToSet_iff e' _).1 hmem
      exact ⟨iv', ⟨iv, hiv, hpsi⟩, hp'⟩
  · exact le_trans hspec.2.1 hraw_len
  · have ht := hspec.2.2
    change (il.list.length + 1) + (unimodalToIntervalListM raw _).time ≤ 4 * il.list.length + 4
    omega

/-- Linear-time `TimeM ℕ` computation of `deltaRegion C (il.unionSet e) c_a ∩ e'.toSet`. -/
public noncomputable def deltaIntersectM (e e' : OrientedSegment C) (il : IntervalList e.len)
    (c_a : Plane) : TimeM ℕ (IntervalList e'.len) := do
  let left ← mapPsiListM e e' il c_a (C.cwNext (-c_a))
  let right ← mapPsiListM e e' il c_a (C.cwPrev (-c_a))
  mergeSortedM left right

/-- Correctness and linear tick bound for `deltaIntersectM`. -/
public theorem deltaIntersectM_spec (e e' : OrientedSegment C) (il : IntervalList e.len)
    {c_a : Plane} (hca : c_a ∈ C.dirs) :
    (deltaIntersectM e e' il c_a).ret.unionSet e' =
      deltaRegion C (il.unionSet e) c_a ∩ e'.toSet ∧
    (deltaIntersectM e e' il c_a).time ≤ 12 * il.card + 10 := by
  have hL := mapPsiListM_spec e e' il hca (C.cwNext_mem (-c_a))
  have hR := mapPsiListM_spec e e' il hca (C.cwPrev_mem (-c_a))
  let mL := mapPsiListM e e' il c_a (C.cwNext (-c_a))
  let mR := mapPsiListM e e' il c_a (C.cwPrev (-c_a))
  have hM := mergeSortedM_spec e' mL.ret mR.ret
  unfold deltaIntersectM
  simp only [TimeM.ret_bind, TimeM.time_bind]
  refine ⟨?_, ?_⟩
  · rw [hM.1, hL.1, hR.1]
    ext p
    simp only [Set.mem_union, Set.mem_inter_iff, mem_deltaRegion_iff]
    tauto
  · have h1 : mL.ret.list.length ≤ il.list.length := hL.2.1
    have h2 : mR.ret.list.length ≤ il.list.length := hR.2.1
    have ht1 : mL.time ≤ 4 * il.list.length + 4 := hL.2.2
    have ht2 : mR.time ≤ 4 * il.list.length + 4 := hR.2.2
    have htm : (mergeSortedM mL.ret mR.ret).time =
        2 * (mL.ret.list.length + mR.ret.list.length) + 2 := hM.2
    change mL.time + (mR.time + (mergeSortedM mL.ret mR.ret).time) ≤ 12 * il.list.length + 10
    omega

end Papers.arxiv_2302_06776
