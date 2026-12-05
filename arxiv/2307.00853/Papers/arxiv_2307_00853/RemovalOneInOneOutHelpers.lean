module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "Short Flip Sequences to Untangle Segments in the Plane", arXiv:2307.00853,
   https://arxiv.org/abs/2307.00853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00853.RemovalTwoHelpers

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.4: One Point Inside and One Point Outside a Convex (Removal Choice)

This module formalizes:
1. Shared triangle-exit, hull-line, cotangent-angle ordering, and Golden-Lemma preservation helpers.
2. **Lemma 3.6 (`lem:1Inside1OutsideR`)**: untangling a single segment incident to the outside point
   `q` when all crossings lie on `s` in at most `t * n` flips (leaving all remaining crossings, if
   any, on `s(q, q')`), plus a `Q_pts`-protected form for independent processing in Phase 3.
3. **Theorem 3.7 (`thm:1Inside1OutsideR`)**: untangling any valid multigraph on `P = C ∪ {q, q'}`
   (`q ∉ convexHull ℝ C`, `q' ∈ convexHull ℝ C`) in at most
   `d n + (δ(q) * δ(q') + 2 * δ(q) + δ(q')) * n ≤ d n + 4 * t² * n` flips using removal choice.
-/

public section

namespace Papers.arxiv_2307_00853

/-! ### Unified Triangle-Exit, Line-Crossing, and Preservation Helpers -/

/-- Unified triangle-exit lemma: if `S₁` is crossing-free, `s(a, b) ∈ S₁` maximizes the crossing
parameter `tStar` along `s(q, p)` with `xStar = (1 - tStar) • q + tStar • p = (1 - uStar) • a +
uStar • b`, and `s(u, v) ∈ S₁.erase s(a, b)` has neither endpoint (other than `p, a`) inside
`convexHull ℝ {p, a, xStar}`, then `s(p, a)` does not cross `s(u, v)`. -/
theorem not_segCross_triangle_exit {q p a b u v : Point}
    {S₁ : Multiset (Sym2 Point)} (hcfS₁ : CrossingFree S₁)
    (hs_mem : s(a, b) ∈ S₁) (huv_mem : s(u, v) ∈ S₁.erase s(a, b))
    {tStar uStar : ℝ} (ht0 : 0 < tStar) (ht1 : tStar < 1) (hu0 : 0 < uStar) (hu1 : uStar < 1)
    (hx_eq : (1 - tStar) • q + tStar • p = (1 - uStar) • a + uStar • b)
    (hcr_star : ProperCross q p a b)
    (hmax : ∀ r ∈ S₁, ∀ c d : Point, r = s(c, d) →
      ∀ t u' : ℝ, 0 < t → t < 1 → 0 < u' → u' < 1 →
        (1 - t) • q + t • p = (1 - u') • c + u' • d → t ≤ tStar)
    (hu_out : u ≠ p → u ≠ a → u ∉ convexHull ℝ ({p, a, (1 - tStar) • q + tStar • p} : Set Point))
    (hv_out : v ≠ p → v ≠ a → v ∉ convexHull ℝ ({p, a, (1 - tStar) • q + tStar • p} : Set Point)) :
    ¬ SegCross s(p, a) s(u, v) := by
  intro hcr_r
  have hrS₁ : s(u, v) ∈ S₁ := Multiset.mem_of_mem_erase huv_mem
  have hcr_uv : ProperCross p a u v := (segCross_mk ..).mp hcr_r
  have hno_star : ¬ SegCross s(u, v) s(a, b) := crossingFree_iff.mp hcfS₁ _ hrS₁ _ hs_mem
  have hu_ne_p : u ≠ p := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := u) (by simp) (by simp) hcr_r
  have hu_ne_a : u ≠ a := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := u) (by simp) (by simp) hcr_r
  have hv_ne_p : v ≠ p := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := v) (by simp) (by simp) hcr_r
  have hv_ne_a : v ≠ a := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := v) (by simp) (by simp) hcr_r
  set xStar : Point := (1 - tStar) • q + tStar • p
  have hxStar_eq : xStar = (1 - uStar) • a + uStar • b := hx_eq
  have hxStar_pa_ne : orient p a xStar ≠ 0 := by
    intro hz
    have h1 : orient p a xStar = (1 - tStar) * orient p a q := by
      dsimp only [xStar]; rw [orient_affine_comb, orient_self_left]; ring
    have hq0 : orient p a q = 0 :=
      (mul_eq_zero.mp (h1.symm.trans hz)).resolve_left (by linarith)
    have hqp : orient q p a = 0 := by rw [orient_cycle, orient_cycle]; exact hq0
    have := hcr_star.left_lt; rw [hqp, zero_mul] at this; exact lt_irrefl 0 this
  have hor_p_ne : orient u v p ≠ 0 := fun h0 ↦ by
    have := hcr_uv.right_lt; rw [h0, zero_mul] at this; exact lt_irrefl 0 this
  have hor_a_ne : orient u v a ≠ 0 := fun h0 ↦ by
    have := hcr_uv.right_lt; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  obtain ⟨β, γ, hβ0, hβ1, hγ0, hγ1, hx0_eq⟩ := hcr_uv.exists_inter_params
  set x₀ : Point := (1 - β) • p + β • a
  have hx₀_pa : orient p a x₀ = 0 := by
    dsimp only [x₀]; rw [orient_affine_comb, orient_self_left, orient_self_right]; ring
  have hx0_uv : orient u v x₀ = 0 := by
    rw [hx0_eq, orient_affine_comb, orient_self_left, orient_self_right]; ring
  have hx0_tri : x₀ ∈ convexHull ℝ ({p, a, xStar} : Set Point) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by linarith) hβ0.le (by ring)
  have hy_in_open_uv : ∀ y : Point, orient u v y = 0 →
      y ∈ convexHull ℝ ({p, a, xStar} : Set Point) →
      0 < orient p a y * orient p a xStar →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ y = (1 - δ) • u + δ • v := by
    intro y hy_uv hy_tri hy_same
    have hstep_cd : ∀ c d : Point, s(c, d) = s(u, v) →
        0 < orient p a d * orient p a y →
        orient p a c * orient p a d < 0 →
        ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ y = (1 - δ) • c + δ • d := by
      intro c d hcd_eq hsame_dy hmul_cd
      have hc_ne_d : c ≠ d := fun h ↦ by
        subst h; nlinarith [sq_nonneg (orient p a c)]
      have hy_cd : orient c d y = 0 := by
        rcases Sym2.eq_iff.mp hcd_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hy_uv
        · rw [orient_swap_left]; linarith
      have hx0_cd : orient c d x₀ = 0 := by
        rcases Sym2.eq_iff.mp hcd_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx0_uv
        · rw [orient_swap_left]; linarith
      have hx0_ne_d : x₀ ≠ d := fun h ↦ by
        rw [h] at hx₀_pa; rw [hx₀_pa, mul_zero] at hmul_cd; linarith
      have hd_ne0 : orient p a d ≠ 0 := fun h ↦ by rw [h, mul_zero] at hmul_cd; linarith
      set r_par := orient p a y / orient p a d
      have hr_pos : 0 < r_par := by
        dsimp only [r_par]
        rw [div_pos_iff]
        rcases lt_or_gt_of_ne hd_ne0 with hd_neg | hd_pos
        · exact Or.inr ⟨by nlinarith, hd_neg⟩
        · exact Or.inl ⟨by nlinarith, hd_pos⟩
      have hy_comb : y = (1 - r_par) • x₀ + r_par • d := by
        have hor_x0_d : orient x₀ d y = 0 := by
          obtain ⟨t0, ht0'⟩ := exists_affine_param_of_orient_eq_zero hc_ne_d hx0_cd
          obtain ⟨ty, hty'⟩ := exists_affine_param_of_orient_eq_zero hc_ne_d hy_cd
          rw [ht0', hty', orient_eq]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        obtain ⟨s, hs⟩ := exists_affine_param_of_orient_eq_zero hx0_ne_d hor_x0_d
        have hs_val : s = r_par := by
          have hor := congrArg (fun pt ↦ orient p a pt) hs
          rw [orient_affine_comb, hx₀_pa, mul_zero, zero_add] at hor
          exact eq_div_of_mul_eq hd_ne0 hor.symm
        rwa [← hs_val]
      by_cases hr1 : r_par < 1
      · have hx0_cd_comb : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ x₀ = (1 - δ₀) • c + δ₀ • d := by
          rcases Sym2.eq_iff.mp hcd_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨γ, hγ0, hγ1, hx0_eq⟩
          · refine ⟨1 - γ, by linarith, by linarith, ?_⟩
            rw [hx0_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        obtain ⟨δ₀, hδ₀0, hδ₀1, hx0_δ⟩ := hx0_cd_comb
        set δ' := (1 - r_par) * δ₀ + r_par
        refine ⟨δ', add_pos (mul_pos (by linarith) hδ₀0) hr_pos, ?_, ?_⟩
        · have := mul_lt_of_lt_one_right (show 0 < 1 - r_par by linarith) hδ₀1
          dsimp only [δ']; linarith
        · rw [hy_comb, hx0_δ]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · push Not at hr1
        exfalso
        set μ := 1 / r_par
        have hμ0 : 0 ≤ μ := by positivity
        have hμ1 : μ ≤ 1 := div_le_one_of_le₀ hr1 hr_pos.le
        have hd_eq : d = (1 - μ) • x₀ + μ • y := by
          rw [hy_comb]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp only [μ]; field_simp [hr_pos.ne']; ring
        have hd_tri : d ∈ convexHull ℝ ({p, a, xStar} : Set Point) := by
          rw [hd_eq]
          exact convex_convexHull ℝ _ hx0_tri hy_tri (by linarith) hμ0 (by ring)
        rcases Sym2.eq_iff.mp hcd_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv_out hv_ne_p hv_ne_a hd_tri
        · exact hu_out hu_ne_p hu_ne_a hd_tri
    have hy_ne0 : orient p a y ≠ 0 := fun h ↦ by rw [h, zero_mul] at hy_same; linarith
    have hu_ne0 : orient p a u ≠ 0 := fun h ↦ by
      have := hcr_uv.left_lt; rw [h, zero_mul] at this; exact lt_irrefl 0 this
    rcases lt_or_gt_of_ne (mul_ne_zero hu_ne0 hy_ne0) with hneg | hpos
    · exact hstep_cd u v rfl
        (by nlinarith [hcr_uv.left_lt, mul_self_pos.mpr hy_ne0]) hcr_uv.left_lt
    · obtain ⟨δ, hδ0, hδ1, hyeq⟩ :=
        hstep_cd v u Sym2.eq_swap hpos (by rw [mul_comm]; exact hcr_uv.left_lt)
      refine ⟨1 - δ, by linarith, by linarith, ?_⟩
      rw [hyeq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hcontra_star : ∀ δ u' : ℝ, 0 < δ → δ < 1 → 0 < u' → u' < 1 →
      (1 - δ) • u + δ • v = (1 - u') • a + u' • b → False := by
    intro δ u' hδ0 hδ1 hu'0 hu'1 heq
    apply hno_star; rw [segCross_mk]
    exact properCross_of_inter_params hδ0 hδ1 hu'0 hu'1 heq hor_a_ne
  by_cases hor_xStar : orient u v xStar = 0
  · obtain ⟨δ, hδ0, hδ1, hx_uv⟩ := hy_in_open_uv xStar hor_xStar
      (subset_convexHull ℝ _ (by simp)) (mul_self_pos.mpr hxStar_pa_ne)
    exact hcontra_star δ uStar hδ0 hδ1 hu0 hu1 (hx_uv.symm.trans hxStar_eq)
  have hcut : ∀ (w₁ : Point), orient u v w₁ * orient u v xStar < 0 →
      w₁ = a ∨ w₁ = p → False := by
    intro w₁ hmul_w hwhich
    set α := (-orient u v w₁) / (orient u v xStar - orient u v w₁)
    have hden_ne : orient u v xStar - orient u v w₁ ≠ 0 := fun h0 ↦ by
      have heq : orient u v xStar = orient u v w₁ := sub_eq_zero.mp h0
      rw [heq] at hmul_w; nlinarith [sq_nonneg (orient u v w₁)]
    have hα0 : 0 < α := by
      dsimp only [α]
      rcases lt_or_gt_of_ne (show orient u v w₁ ≠ 0 from fun h ↦ by
          rw [h, zero_mul] at hmul_w; exact lt_irrefl 0 hmul_w) with h1 | h1
      · exact div_pos (by linarith) (by nlinarith)
      · exact div_pos_of_neg_of_neg (by linarith) (by nlinarith)
    have hα1 : α < 1 := by
      dsimp only [α]
      rcases lt_or_gt_of_ne (show orient u v w₁ ≠ 0 from fun h ↦ by
          rw [h, zero_mul] at hmul_w; exact lt_irrefl 0 hmul_w) with h1 | h1
      · exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
      · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
    set y : Point := (1 - α) • w₁ + α • xStar
    have hy_uv : orient u v y = 0 := by
      dsimp only [y]; rw [orient_affine_comb]; dsimp only [α]; field_simp [hden_ne]; ring
    have hy_pa : orient p a y = α * orient p a xStar := by
      rcases hwhich with rfl | rfl
      · dsimp only [y]; rw [orient_affine_comb, orient_self_right]; ring
      · dsimp only [y]; rw [orient_affine_comb, orient_self_left]; ring
    have hy_tri : y ∈ convexHull ℝ ({p, a, xStar} : Set Point) := by
      rcases hwhich with rfl | rfl <;>
        exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (by linarith) hα0.le (by ring)
    have hy_same : 0 < orient p a y * orient p a xStar := by
      rw [hy_pa, mul_assoc]; exact mul_pos hα0 (mul_self_pos.mpr hxStar_pa_ne)
    obtain ⟨δ, hδ0, hδ1, hy_uv_eq⟩ := hy_in_open_uv y hy_uv hy_tri hy_same
    rcases hwhich with rfl | rfl
    · set u' := α * uStar
      have hu'0 : 0 < u' := mul_pos hα0 hu0
      have hu'1 : u' < 1 := (mul_lt_of_lt_one_right hα0 hu1).trans hα1
      refine hcontra_star δ u' hδ0 hδ1 hu'0 hu'1 ?_
      rw [← hy_uv_eq]; dsimp only [y]; rw [hxStar_eq]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · set tNew := (1 - α) + α * tStar
      have htNew0 : 0 < tNew := add_pos (by linarith) (mul_pos hα0 ht0)
      have htNew1 : tNew < 1 := by
        have := mul_lt_of_lt_one_right hα0 ht1; dsimp only [tNew]; linarith
      have hy_qp : (1 - tNew) • q + tNew • w₁ = (1 - δ) • u + δ • v := by
        rw [← hy_uv_eq]; dsimp only [y, xStar, tNew]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hle := hmax s(u, v) hrS₁ u v rfl tNew δ htNew0 htNew1 hδ0 hδ1 hy_qp
      have hgt : tStar < tNew := by
        have : 0 < (1 - α) * (1 - tStar) := mul_pos (by linarith) (by linarith)
        dsimp only [tNew]; nlinarith
      linarith
  rcases lt_or_gt_of_ne (mul_ne_zero hor_a_ne hor_xStar) with hneg | hpos
  · exact hcut a hneg (Or.inl rfl)
  · exact hcut p (by nlinarith [hcr_uv.right_lt, mul_self_pos.mpr hor_xStar]) (Or.inr rfl)

/-- Any vertex `w ∈ C \ {c₁, c₂}` cannot lie in `convexHull ℝ {c₁, c₂, z}` when `c₁, c₂ ∈ C` and
`z ∈ convexHull ℝ C` with `z ≠ w`. -/
theorem notMem_tri_of_convex_and_hull_pt {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {c₁ c₂ z w : Point}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hz : z ∈ convexHull ℝ (C : Set Point))
    (hwC : w ∈ C) (hwc₁ : w ≠ c₁) (hwc₂ : w ≠ c₂) (hwz : w ≠ z) :
    w ∉ convexHull ℝ ({c₁, c₂, z} : Set Point) := by
  classical
  intro hw_tri
  have hfin : ({c₁, c₂, z} : Set Point) = (({c₁, c₂, z} : Finset Point) : Set Point) := by simp
  rw [hfin, Finset.convexHull_eq] at hw_tri
  obtain ⟨f, hf0, hfsum, hcm⟩ := hw_tri
  -- Decompose `w = f z • z + ∑ y ∈ ({c₁, c₂, z} : Finset Point).erase z, f y • y`!
  have hz_mem : z ∈ ({c₁, c₂, z} : Finset Point) := by simp
  set α := f z
  have hα0 : 0 ≤ α := hf0 z hz_mem
  have hα_le1 : α ≤ 1 := by
    have := Finset.single_le_sum (fun y hy ↦ hf0 y hy) hz_mem; linarith
  have hrest_sum : ∑ y ∈ ({c₁, c₂, z} : Finset Point).erase z, f y = 1 - α := by
    have := Finset.add_sum_erase ({c₁, c₂, z} : Finset Point) f hz_mem; linarith
  have hsub_er : ((({c₁, c₂, z} : Finset Point).erase z : Finset Point) : Set Point) ⊆
      (C : Set Point) \ {w} := by
    intro y hy
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy.2 with rfl | rfl | rfl
    · exact ⟨Finset.mem_coe.mpr hc₁, hwc₁.symm⟩
    · exact ⟨Finset.mem_coe.mpr hc₂, hwc₂.symm⟩
    · exact absurd rfl hy.1
  by_cases hα1 : α = 1
  · exfalso; apply hwz
    have hother : ∀ y ∈ ({c₁, c₂, z} : Finset Point).erase z, f y = 0 := by
      intro y hy
      have hle := Finset.single_le_sum (fun x hx ↦ hf0 x (Finset.mem_of_mem_erase hx)) hy
      linarith [hf0 y (Finset.mem_of_mem_erase hy)]
    rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hfsum,
      ← Finset.add_sum_erase ({c₁, c₂, z} : Finset Point) (fun y ↦ f y • id y) hz_mem]
    have h0 : ∑ y ∈ ({c₁, c₂, z} : Finset Point).erase z, f y • id y = 0 :=
      Finset.sum_eq_zero (fun y hy ↦ by rw [hother y hy, zero_smul])
    change f z = 1 at hα1
    rw [h0, add_zero, id, hα1, one_smul]
  · have hrest_pos : 0 < 1 - α := by
      have : α < 1 := lt_of_le_of_ne hα_le1 hα1; linarith
    set m := (({c₁, c₂, z} : Finset Point).erase z).centerMass (fun y ↦ f y / (1 - α)) id
    have hm_hull : m ∈ convexHull ℝ ((C : Set Point) \ {w}) := by
      have hm1 : m ∈ convexHull ℝ
          ((({c₁, c₂, z} : Finset Point).erase z : Finset Point) : Set Point) := by
        rw [Finset.convexHull_eq]
        refine ⟨fun y ↦ f y / (1 - α), fun y hy ↦ div_nonneg
          (hf0 y (Finset.mem_of_mem_erase hy)) hrest_pos.le, ?_, rfl⟩
        rw [← Finset.sum_div, hrest_sum, div_self hrest_pos.ne']
      exact convexHull_mono hsub_er hm1
    have hw_split : w = α • z + (1 - α) • m := by
      rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hfsum,
        ← Finset.add_sum_erase ({c₁, c₂, z} : Finset Point) (fun y ↦ f y • id y) hz_mem]
      have hsum1 : ∑ y ∈ ({c₁, c₂, z} : Finset Point).erase z, f y / (1 - α) = 1 := by
        rw [← Finset.sum_div, hrest_sum, div_self hrest_pos.ne']
      have hm_eq : m = ∑ y ∈ ({c₁, c₂, z} : Finset Point).erase z, (f y / (1 - α)) • y :=
        Finset.centerMass_eq_of_sum_1 _ _ hsum1
      rw [hm_eq, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun y _ ↦ ?_)
      rw [smul_smul, mul_div_cancel₀ _ hrest_pos.ne']; rfl
    by_cases hα0' : α = 0
    · rw [hα0', zero_smul, sub_zero, one_smul, zero_add] at hw_split
      exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv w hwC) (hw_split ▸ hm_hull)
    · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα0')
      exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hwC hz hwz.symm hm_hull
        ⟨α, 1 - α, hα_pos, hrest_pos, by ring, hw_split.symm⟩

/-- Point `b` itself cannot lie in `convexHull ℝ {p, a, xStar}` when
`xStar = (1 - uStar) • a + uStar • b` (`0 < uStar < 1`) and `orient p a xStar ≠ 0`. -/
theorem notMem_tri_other_endpoint {p a b xStar : Point} {uStar : ℝ}
    (hu0 : 0 < uStar) (hu1 : uStar < 1)
    (hx_eq : xStar = (1 - uStar) • a + uStar • b) (hpa_x : orient p a xStar ≠ 0) :
    b ∉ convexHull ℝ ({p, a, xStar} : Set Point) := by
  intro hb_tri
  have hpab_ne : orient p a b ≠ 0 := fun h0 ↦ by
    have : orient p a xStar = 0 := by rw [hx_eq, orient_affine_comb, orient_self_right, h0]; ring
    exact hpa_x this
  have hbound : ∀ z ∈ convexHull ℝ ({p, a, xStar} : Set Point),
      orient p a z / orient p a b ≤ uStar := by
    let S_half : Set Point := {z : Point | orient p a z / orient p a b ≤ uStar}
    have hconv_half : Convex ℝ S_half := by
      intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
      change orient p a x / orient p a b ≤ uStar at hx
      change orient p a y / orient p a b ≤ uStar at hy
      change orient p a (c₁ • x + c₂ • y) / orient p a b ≤ uStar
      rw [orient_comb₂ _ _ _ _ hsum, add_div, mul_div_assoc, mul_div_assoc]
      have h1 := mul_le_mul_of_nonneg_left hx hc₁
      have h2 := mul_le_mul_of_nonneg_left hy hc₂
      nlinarith
    apply convexHull_min _ hconv_half
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    change orient p a z / orient p a b ≤ uStar
    rcases hz with rfl | rfl | rfl
    · rw [orient_self_left, zero_div]; exact hu0.le
    · rw [orient_self_right, zero_div]; exact hu0.le
    · rw [hx_eq, orient_affine_comb, orient_self_right, mul_zero, zero_add,
        mul_div_cancel_right₀ _ hpab_ne]
  have hle := hbound b hb_tri
  rw [div_self hpab_ne] at hle
  linarith

/-- If `C` is convex, `q' ∈ convexHull ℝ C` (`q' ∉ C`), `p₂, p₃ ∈ C` (`p₂ ≠ p₃`), and `a, b ∈
insert q' C` satisfy `¬ SegCross s(p₂, p₃) s(a, b)`, then `lineThrough p₂ p₃` does not cross
`s(a, b)`. -/
theorem not_lineCross_of_crossingFree_insert_in {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q' p₂ p₃ a b : Point}
    (hq'_in : q' ∈ convexHull ℝ (C : Set Point)) (hq'_notC : q' ∉ C)
    (hp₂ : p₂ ∈ C) (hp₃ : p₃ ∈ C) (hp₂₃ : p₂ ≠ p₃)
    (ha : a ∈ insert q' C) (hb : b ∈ insert q' C)
    (hno : ¬ SegCross s(p₂, p₃) s(a, b)) :
    ¬ LineCrossSeg (lineThrough p₂ p₃) s(a, b) := by
  intro hlc
  rw [lineCrossSeg_lineThrough_iff hp₂₃] at hlc
  set γ := (-orient p₂ p₃ a) / (orient p₂ p₃ b - orient p₂ p₃ a)
  have hden_ne : orient p₂ p₃ b - orient p₂ p₃ a ≠ 0 := fun h0 ↦ by
    have heq : orient p₂ p₃ b = orient p₂ p₃ a := sub_eq_zero.mp h0
    rw [heq] at hlc; nlinarith [sq_nonneg (orient p₂ p₃ a)]
  have hγ0 : 0 < γ := by
    dsimp only [γ]
    rcases lt_or_gt_of_ne (show orient p₂ p₃ a ≠ 0 from fun h ↦ by
        rw [h, zero_mul] at hlc; exact lt_irrefl 0 hlc) with h1 | h1
    · exact div_pos (by linarith) (by nlinarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by nlinarith)
  have hγ1 : γ < 1 := by
    dsimp only [γ]
    rcases lt_or_gt_of_ne (show orient p₂ p₃ a ≠ 0 from fun h ↦ by
        rw [h, zero_mul] at hlc; exact lt_irrefl 0 hlc) with h1 | h1
    · exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
    · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
  set m : Point := (1 - γ) • a + γ • b
  have hm_or : orient p₂ p₃ m = 0 := by
    dsimp only [m]; rw [orient_affine_comb]; dsimp only [γ]; field_simp [hden_ne]; ring
  obtain ⟨t, ht_eq⟩ := exists_affine_param_of_orient_eq_zero hp₂₃ hm_or
  have ha_hull : a ∈ convexHull ℝ (C : Set Point) := by
    rcases Finset.mem_insert.mp ha with rfl | haC
    · exact hq'_in
    · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr haC)
  have hb_hull : b ∈ convexHull ℝ (C : Set Point) := by
    rcases Finset.mem_insert.mp hb with rfl | hbC
    · exact hq'_in
    · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hbC)
  have hm_hull : m ∈ convexHull ℝ (C : Set Point) :=
    convex_convexHull ℝ _ ha_hull hb_hull (by linarith) hγ0.le (by ring)
  have ha_ne_p₂ : a ≠ p₂ := fun h ↦ by
    subst h; rw [orient_self_left, zero_mul] at hlc; exact lt_irrefl 0 hlc
  have hb_ne_p₂ : b ≠ p₂ := fun h ↦ by
    subst h; rw [orient_self_left, mul_zero] at hlc; exact lt_irrefl 0 hlc
  have ha_ne_p₃ : a ≠ p₃ := fun h ↦ by
    subst h; rw [orient_self_right, zero_mul] at hlc; exact lt_irrefl 0 hlc
  have hb_ne_p₃ : b ≠ p₃ := fun h ↦ by
    subst h; rw [orient_self_right, mul_zero] at hlc; exact lt_irrefl 0 hlc
  have hm_ne_x : ∀ x ∈ C, a ≠ x → b ≠ x → m ≠ x := by
    intro x hxC hax hbx hmx
    rcases Finset.mem_insert.mp ha with rfl | haC <;>
      rcases Finset.mem_insert.mp hb with rfl | hbC
    · exact hden_ne (sub_self _)
    · exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hxC hq'_in
        (fun h ↦ hq'_notC (h ▸ hxC))
        (subset_convexHull ℝ ((C : Set Point) \ {x}) ⟨Finset.mem_coe.mpr hbC, hbx⟩)
        ⟨1 - γ, γ, by linarith, hγ0, by ring, hmx⟩
    · exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hxC hq'_in
        (fun h ↦ hq'_notC (h ▸ hxC))
        (subset_convexHull ℝ ((C : Set Point) \ {x}) ⟨Finset.mem_coe.mpr haC, hax⟩)
        ⟨γ, 1 - γ, hγ0, by linarith, by ring, by
          rw [← hmx]; dsimp only [m]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩
    · have hm_sub : m ∈ convexHull ℝ ((C : Set Point) \ {x}) :=
        convex_convexHull ℝ _
          (subset_convexHull ℝ ((C : Set Point) \ {x}) ⟨Finset.mem_coe.mpr haC, hax⟩)
          (subset_convexHull ℝ ((C : Set Point) \ {x}) ⟨Finset.mem_coe.mpr hbC, hbx⟩)
          (by linarith) hγ0.le (by ring)
      exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv x hxC) (hmx ▸ hm_sub)
  by_cases ht0 : t ≤ 0
  · have ht_neg : t < 0 := lt_of_le_of_ne ht0 (fun h ↦ by
      rw [h, sub_zero, one_smul, zero_smul, add_zero] at ht_eq
      exact hm_ne_x p₂ hp₂ ha_ne_p₂ hb_ne_p₂ ht_eq)
    have hden : 0 < 1 - t := by linarith
    have hp₂_seg : p₂ ∈ openSegment ℝ m p₃ :=
      ⟨1 / (1 - t), (-t) / (1 - t), div_pos one_pos hden, div_pos (by linarith) hden,
        by field_simp [hden.ne']; ring, by
        rw [ht_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hden.ne']; ring⟩
    exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hp₂ hm_hull
      (hm_ne_x p₂ hp₂ ha_ne_p₂ hb_ne_p₂)
      (subset_convexHull ℝ ((C : Set Point) \ {p₂}) ⟨Finset.mem_coe.mpr hp₃, hp₂₃.symm⟩) hp₂_seg
  · push Not at ht0
    by_cases ht1 : t < 1
    · apply hno; rw [segCross_mk]
      exact properCross_of_inter_params ht0 ht1 hγ0 hγ1 ht_eq.symm
        (fun h ↦ by rw [h, zero_mul] at hlc; exact lt_irrefl 0 hlc)
    · push Not at ht1
      have ht_gt : 1 < t := lt_of_le_of_ne ht1 (fun h ↦ by
        rw [← h, sub_self, zero_smul, one_smul, zero_add] at ht_eq
        exact hm_ne_x p₃ hp₃ ha_ne_p₃ hb_ne_p₃ ht_eq)
      have hp₃_seg : p₃ ∈ openSegment ℝ m p₂ :=
        ⟨1 / t, (t - 1) / t, div_pos one_pos (by linarith), div_pos (by linarith) (by linarith),
          by field_simp [(show t ≠ 0 by linarith)]; ring, by
          rw [ht_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [(show t ≠ 0 by linarith)]; ring⟩
      exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hp₃ hm_hull
        (hm_ne_x p₃ hp₃ ha_ne_p₃ hb_ne_p₃)
        (subset_convexHull ℝ ((C : Set Point) \ {p₃}) ⟨Finset.mem_coe.mpr hp₂, hp₂₃⟩) hp₃_seg

/-- Golden-Lemma preservation: any flip sequence on `insert q' C` (`q' ∈ convexHull ℝ C`, `C`
convex) preserves non-crossing with every segment `s(q, w)` (`q ∉ convexHull ℝ C`, `w ∈ C`). -/
theorem ReachableR.preserve_not_segCross_outside {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q q' : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point)) (hq'_in : q' ∈ convexHull ℝ (C : Set Point))
    {Q_pts : Finset Point} (hQsub : Q_pts ⊆ C)
    {P' : Finset Point} (hP'sub : P' ⊆ insert q' C)
    {Pred : Multiset (Sym2 Point) → Prop} {S : Multiset (Sym2 Point)} {k : ℕ}
    (hv : IsValidMultigraph P' S)
    (hno : ∀ w ∈ Q_pts, ∀ r ∈ S, ¬ SegCross s(q, w) r)
    (h : ReachableR Pred S k) :
    ReachableR (fun W ↦ Pred W ∧ IsValidMultigraph P' W ∧
      ∀ w ∈ Q_pts, ∀ r ∈ W, ¬ SegCross s(q, w) r) S k := by
  induction h with
  | done hP => exact ReachableR.done ⟨hP, hv, hno⟩
  | @step S R s₁ s₂ k hS hcr _ ih =>
    refine ReachableR.step hS hcr (fun t₁ t₂ hf ↦ ?_)
    have hv' : IsValidMultigraph P' (t₁ ::ₘ t₂ ::ₘ R) :=
      hf.validMultigraph (hS ▸ hv)
    have hno' : ∀ w ∈ Q_pts, ∀ r ∈ t₁ ::ₘ t₂ ::ₘ R, ¬ SegCross s(q, w) r := by
      intro w hw r hr
      have hno₁ : ¬ SegCross s(q, w) s₁ := hno w hw s₁ (by rw [hS]; simp)
      have hno₂ : ¬ SegCross s(q, w) s₂ := hno w hw s₂ (by rw [hS]; simp)
      have hnot_int : ∀ a b c d : Point, s₁ = s(a, b) → s₂ = s(c, d) →
          ∀ x ∈ s(q, w), x ∉ interior (convexHull ℝ ({a, b, c, d} : Set Point)) := by
        intro a b c d h1 h2 x hx hint
        have hmem_hull : ∀ y : Point, y ∈ P' → y ∈ convexHull ℝ (C : Set Point) := fun y hy ↦ by
          rcases Finset.mem_insert.mp (hP'sub hy) with rfl | hyC
          · exact hq'_in
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hyC)
        have hsub : convexHull ℝ ({a, b, c, d} : Set Point) ⊆ convexHull ℝ (C : Set Point) := by
          apply convexHull_min _ (convex_convexHull ℝ _)
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact hmem_hull z (hv.mem_endpoints (s := s₁) (by rw [hS]; simp) (by rw [h1]; simp))
          · exact hmem_hull z (hv.mem_endpoints (s := s₁) (by rw [hS]; simp) (by rw [h1]; simp))
          · exact hmem_hull z (hv.mem_endpoints (s := s₂) (by rw [hS]; simp) (by rw [h2]; simp))
          · exact hmem_hull z (hv.mem_endpoints (s := s₂) (by rw [hS]; simp) (by rw [h2]; simp))
        have hintC : x ∈ interior (convexHull ℝ (C : Set Point)) := interior_mono hsub hint
        simp only [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact hq_out (interior_subset hintC)
        · exact notMem_interior_convexHull_of_isInConvexPosition hconv Set.Subset.rfl
            (hQsub hw) hintC
      have ⟨ht₁, ht₂⟩ := hf.not_segCross_of_not_mem_interior hno₁ hno₂ hnot_int
      rcases Multiset.mem_cons.mp hr with rfl | hr'
      · exact ht₁
      · rcases Multiset.mem_cons.mp hr' with rfl | hrR
        · exact ht₂
        · exact hno w hw r (by
            rw [hS]
            exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hrR))
    exact ih t₁ t₂ hf hv' hno'

/-- Cotangent-angle monotonicity across a `s(q, p) × s(q', r)` crossing: `p` and `r` lie on the
same strict side of `lineThrough q q'`, and `cot_q(r) < cot_q(p)`. -/
theorem cot_q_lt_of_properCross {q q' p r : Point} (hcr : ProperCross q p q' r)
    {sgn : ℝ} (hp_pos : 0 < sgn * orient q q' p) :
    0 < sgn * orient q q' r ∧
    inner ℝ (q' - q) (r - q) / (sgn * orient q q' r) <
      inner ℝ (q' - q) (p - q) / (sgn * orient q q' p) := by
  obtain ⟨t, u, ht0, ht1, hu0, hu1, hm_eq⟩ := hcr.exists_inter_params
  have h1 := congrArg (orient q q') hm_eq
  rw [orient_affine_comb, orient_affine_comb, orient_self_left, orient_self_right] at h1
  have hr_pos : 0 < sgn * orient q q' r := by
    have h2 : t * (sgn * orient q q' p) = u * (sgn * orient q q' r) := by
      linear_combination sgn * h1
    have hpos : 0 < u * (sgn * orient q q' r) := by rw [← h2]; exact mul_pos ht0 hp_pos
    exact pos_of_mul_pos_right hpos hu0.le
  refine ⟨hr_pos, ?_⟩
  have h2 := congrArg (orient q p) hm_eq
  rw [orient_affine_comb, orient_affine_comb, orient_self_left, orient_self_right] at h2
  have hqpr_pos : 0 < sgn * orient q p r := by
    have hswap : orient q p q' = -orient q q' p := orient_swap_right q q' p
    have h3 : u * (sgn * orient q p r) = (1 - u) * (sgn * orient q q' p) := by
      linear_combination -sgn * h2 - (1 - u) * sgn * hswap
    have hpos : 0 < u * (sgn * orient q p r) := by rw [h3]; exact mul_pos (by linarith) hp_pos
    exact pos_of_mul_pos_right hpos hu0.le
  have hqq' : q ≠ q' := fun h ↦ by
    subst h; rw [orient_self_fst, mul_zero] at hp_pos; exact lt_irrefl 0 hp_pos
  have hnorm_pos : 0 < (q' 0 - q 0) ^ 2 + (q' 1 - q 1) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : q' 0 - q 0 = 0 := by nlinarith [sq_nonneg (q' 0 - q 0), sq_nonneg (q' 1 - q 1)]
    have h1' : q' 1 - q 1 = 0 := by nlinarith [sq_nonneg (q' 0 - q 0), sq_nonneg (q' 1 - q 1)]
    have heq : q' = q := by
      ext i
      fin_cases i
      · exact sub_eq_zero.mp h0
      · exact sub_eq_zero.mp h1'
    exact hqq' heq.symm
  have hid : inner ℝ (q' - q) (p - q) * orient q q' r -
      inner ℝ (q' - q) (r - q) * orient q q' p =
      ((q' 0 - q 0) ^ 2 + (q' 1 - q 1) ^ 2) * orient q p r := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two, orient_eq, orient_eq, orient_eq]
    simp only [star_trivial, PiLp.sub_apply]
    ring
  rw [div_lt_div_iff₀ hr_pos hp_pos]
  have hmul : inner ℝ (q' - q) (p - q) * (sgn * orient q q' r) -
      inner ℝ (q' - q) (r - q) * (sgn * orient q q' p) =
      ((q' 0 - q 0) ^ 2 + (q' 1 - q 1) ^ 2) * (sgn * orient q p r) := by
    linear_combination sgn * hid
  have hpos := mul_pos hnorm_pos hqpr_pos
  linarith

end Papers.arxiv_2307_00853
