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

public import Papers.arxiv_2307_00853.RemovalConvex

import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removal Choice with One Extra Point (Section 3.2)

This file formalizes Section 3.2 of da Fonseca–Gerard–Rivier (`arXiv:2307.00853`):

* **Lemma 3.2 (`lem:farthestFirst`)**: Adding one segment `s(q, p₁)` (`p₁ ∈ C`, `q` anywhere in
  the plane) to a crossing-free convex multiset `S` of `n` segments can be untangled in at most `n`
  removal-choice flips, together with a strong reusable `ReachableR` version
  (`farthestFirst_reachableR`) that preserves crossing-freeness against protected `q`-incident
  segments.
* **Theorem 3.3 (`thm:1InsideOutsideR`)**: Every valid multigraph on `C ∪ {q}` with `C` in convex
  position and crossing-free `CC`-segments can be untangled in at most `t * n` removal-choice
  flips, where `t = tSegCount {q} S` and `n = S.card`.

## Main results

* `Papers.arxiv_2307_00853.farthestFirst_flip_step`
* `Papers.arxiv_2307_00853.farthestFirst_reachableR`
* `Papers.arxiv_2307_00853.lem_farthestFirst` (Lemma 3.2 / `lem:farthestFirst`)
* `Papers.arxiv_2307_00853.thm_1InsideOutsideR` (Theorem 3.3 / `thm:1InsideOutsideR`)
-/

public section

namespace Papers.arxiv_2307_00853

open scoped RealInnerProductSpace

/-! ### Lemma 3.2 (`lem:farthestFirst`): Farthest-First Removal Choice -/

/-- Core geometric step of **Lemma 3.2 (`lem:farthestFirst`)**:
Given `C` in convex position, `p₁, p₂, p₃ ∈ C`, and a crossing-free `CC`-multiset `S` containing
`s(p₂, p₃)` which crosses `s(q, p₁)` at the maximum parameter `t* ∈ (0, 1)` along `q → p₁` among
all segments of `S` crossing `s(q, p₁)`:
1. no segment `r ∈ S` crosses `lineThrough p₁ p₂` (and hence none crosses `s(p₁, p₂)`);
2. `q` and `p₃` lie strictly on the same side of `lineThrough p₁ p₂`. -/
theorem farthestFirst_flip_step {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q p₁ p₂ p₃ : Point}
    (hp₁ : p₁ ∈ C) (hp₂ : p₂ ∈ C) (hp₃ : p₃ ∈ C)
    {S : Multiset (Sym2 Point)} (hvS : IsValidMultigraph C S) (hcfS : CrossingFree S)
    (hs_mem : s(p₂, p₃) ∈ S)
    {tStar uStar : ℝ} (ht0 : 0 < tStar) (ht1 : tStar < 1) (hu0 : 0 < uStar) (hu1 : uStar < 1)
    (hx_eq : (1 - tStar) • q + tStar • p₁ = (1 - uStar) • p₂ + uStar • p₃)
    (hcr_star : ProperCross q p₁ p₂ p₃)
    (hmax : ∀ r ∈ S, ∀ a b : Point, r = s(a, b) →
      ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
        (1 - t) • q + t • p₁ = (1 - u) • a + u • b → t ≤ tStar) :
    (∀ r ∈ S, ¬ LineCrossSeg (lineThrough p₁ p₂) r) ∧
      0 < orient p₁ p₂ q * orient p₁ p₂ p₃ := by
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by
    subst h; have := hcr_star.left_lt; rw [orient_self_right, zero_mul] at this
    exact lt_irrefl 0 this
  have hmain_pos : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → 0 < sgn * orient q p₁ p₂ →
      (∀ r ∈ S, ¬ LineCrossSeg (lineThrough p₁ p₂) r) ∧
      0 < orient p₁ p₂ q * orient p₁ p₂ p₃ := by
    intro sgn hsgn hpos_sgn
    have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> ring
    have hsne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
    have hq_p₁_p₃ : sgn * orient q p₁ p₃ < 0 := by
      have hmul : (sgn * orient q p₁ p₂) * (sgn * orient q p₁ p₃) < 0 := by
        calc (sgn * orient q p₁ p₂) * (sgn * orient q p₁ p₃)
            = (sgn * sgn) * (orient q p₁ p₂ * orient q p₁ p₃) := by ring
          _ = orient q p₁ p₂ * orient q p₁ p₃ := by rw [hsq, one_mul]
          _ < 0 := hcr_star.left_lt
      nlinarith
    have h_p₂_p₃_q : sgn * orient p₂ p₃ q < 0 := by
      rcases hsgn with rfl | rfl
      · have hq := hcr_star.quad_orients_of_pos (by linarith)
        linarith [hq.2.1]
      · have hq := hcr_star.swap_right.quad_orients_of_pos (by linarith)
        have heq : orient p₃ p₂ q = -orient p₂ p₃ q := orient_swap_left p₂ p₃ q
        linarith [hq.2.1]
    have h_p₂_p₃_p₁ : 0 < sgn * orient p₂ p₃ p₁ := by
      have hmul : (sgn * orient p₂ p₃ q) * (sgn * orient p₂ p₃ p₁) < 0 := by
        calc (sgn * orient p₂ p₃ q) * (sgn * orient p₂ p₃ p₁)
            = (sgn * sgn) * (orient p₂ p₃ q * orient p₂ p₃ p₁) := by ring
          _ = orient p₂ p₃ q * orient p₂ p₃ p₁ := by rw [hsq, one_mul]
          _ < 0 := hcr_star.right_lt
      nlinarith
    have h_p₁_p₂_p₃ : 0 < sgn * orient p₁ p₂ p₃ := by
      have heq : orient p₁ p₂ p₃ = orient p₂ p₃ p₁ := by simp only [orient_eq]; ring
      rw [heq]; exact h_p₂_p₃_p₁
    have h_p₁_p₂_q : 0 < sgn * orient p₁ p₂ q := by
      have heq : orient p₁ p₂ q = orient q p₁ p₂ := by simp only [orient_eq]; ring
      rw [heq]; exact hpos_sgn
    have hsame_sign : 0 < orient p₁ p₂ q * orient p₁ p₂ p₃ := by
      have hmul : 0 < (sgn * orient p₁ p₂ q) * (sgn * orient p₁ p₂ p₃) :=
        mul_pos h_p₁_p₂_q h_p₁_p₂_p₃
      calc 0 < (sgn * orient p₁ p₂ q) * (sgn * orient p₁ p₂ p₃) := hmul
        _ = (sgn * sgn) * (orient p₁ p₂ q * orient p₁ p₂ p₃) := by ring
        _ = orient p₁ p₂ q * orient p₁ p₂ p₃ := by rw [hsq, one_mul]
    refine ⟨fun r hrS hlc ↦ ?_, hsame_sign⟩
    induction r using Sym2.ind with | _ u₀ v₀ =>
    have hu₀C : u₀ ∈ C := hvS.mem_endpoints hrS (by simp)
    have hv₀C : v₀ ∈ C := hvS.mem_endpoints hrS (by simp)
    have hcr_r : SegCross s(p₁, p₂) s(u₀, v₀) :=
      (lineCrossSeg_lineThrough_iff_segCross_of_convex hconv hvS.generalPosition
        hp₁ hp₂ hu₀C hv₀C hp₁₂).mp hlc
    have hlc_mul : orient p₁ p₂ u₀ * orient p₁ p₂ v₀ < 0 :=
      (lineCrossSeg_lineThrough_iff hp₁₂ u₀ v₀).mp hlc
    have hcontra_uv : ∀ u v : Point, s(u, v) ∈ S → u ∈ C → v ∈ C →
        ProperCross p₁ p₂ u v →
        sgn * orient p₁ p₂ u < 0 → 0 < sgn * orient p₁ p₂ v → False := by
      intro u v huvS huC hvC hcr_uv hu_neg hv_pos
      have hno_star : ¬ SegCross s(u, v) s(p₂, p₃) :=
        crossingFree_iff.mp hcfS s(u, v) huvS s(p₂, p₃) hs_mem
      have hu_ne_p₁ : u ≠ p₁ := fun h ↦ by
        subst h; rw [orient_self_left, mul_zero] at hu_neg; linarith
      have hu_ne_p₂ : u ≠ p₂ := fun h ↦ by
        subst h; rw [orient_self_right, mul_zero] at hu_neg; linarith
      have hu_ne_p₃ : u ≠ p₃ := fun h ↦ by subst h; linarith
      have hv_ne_p₁ : v ≠ p₁ := fun h ↦ by
        subst h; rw [orient_self_left, mul_zero] at hv_pos; linarith
      have hv_ne_p₂ : v ≠ p₂ := fun h ↦ by
        subst h; rw [orient_self_right, mul_zero] at hv_pos; linarith
      have hp₂_ne_p₃ : p₂ ≠ p₃ := fun h ↦ by
        subst h; rw [orient_self_fst, mul_zero] at h_p₂_p₃_p₁; linarith
      have huv_p₁_pos : 0 < sgn * orient u v p₁ := by
        rcases hsgn with rfl | rfl
        · have hq := hcr_uv.swap_right.quad_orients_of_pos (by linarith)
          have heq : orient v u p₁ = -orient u v p₁ := orient_swap_left u v p₁
          linarith [hq.2.1]
        · have hq := hcr_uv.quad_orients_of_pos (by linarith)
          linarith [hq.2.1]
      have huv_p₂_neg : sgn * orient u v p₂ < 0 := by
        rcases hsgn with rfl | rfl
        · have hq := hcr_uv.swap_right.quad_orients_of_pos (by linarith)
          have heq : orient v u p₂ = -orient u v p₂ := orient_swap_left u v p₂
          linarith [hq.2.2]
        · have hq := hcr_uv.quad_orients_of_pos (by linarith)
          linarith [hq.2.2]
      have hp₂p₃_u_pos : 0 < sgn * orient p₂ p₃ u := by
        have hne0 := orient_ne_zero_of_inAffineGeneralPosition hvS.generalPosition
          (Finset.mem_coe.mpr hp₂) (Finset.mem_coe.mpr hp₃) (Finset.mem_coe.mpr huC)
          hp₂_ne_p₃ hu_ne_p₂.symm hu_ne_p₃.symm
        by_contra hle; push Not at hle
        have hu_p₂p₃_neg : sgn * orient p₂ p₃ u < 0 := by
          rcases lt_or_gt_of_ne (mul_ne_zero hsne hne0) with h | h <;> linarith
        have hp₂_in : p₂ ∈ convexHull ℝ ({p₁, u, p₃} : Set Point) := by
          rcases hsgn with rfl | rfl
          · have h1 : 0 < orient p₂ u p₃ := by
              have heq : orient p₂ u p₃ = -orient p₂ p₃ u := orient_swap_right p₂ p₃ u
              linarith
            have h2 : 0 < orient p₁ p₂ p₃ := by linarith
            have h3 : 0 < orient p₁ u p₂ := by rw [orient_swap_right]; linarith
            have htot : 0 < orient p₁ u p₃ := by
              have := orient_bary_sum p₁ u p₃ p₂; linarith
            exact mem_convexHull_triple_of_orient_nonneg htot h1.le h2.le h3.le
          · have h1 : 0 < orient p₂ u p₁ := by
              have heq : orient p₂ u p₁ = orient p₁ p₂ u := by simp only [orient_eq]; ring
              linarith
            have h2 : 0 < orient p₃ p₂ p₁ := by
              have heq : orient p₃ p₂ p₁ = -orient p₁ p₂ p₃ := by simp only [orient_eq]; ring
              linarith
            have h3 : 0 < orient p₃ u p₂ := by
              have heq : orient p₃ u p₂ = orient p₂ p₃ u := by simp only [orient_eq]; ring
              linarith
            have htot : 0 < orient p₃ u p₁ := by
              have := orient_bary_sum p₃ u p₁ p₂; linarith
            have hm := mem_convexHull_triple_of_orient_nonneg htot h1.le h2.le h3.le
            have hset : ({p₃, u, p₁} : Set Point) = {p₁, u, p₃} := by
              ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rwa [hset] at hm
        have hsub : ({p₁, u, p₃} : Set Point) ⊆ (C : Set Point) \ {p₂} := by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          refine ⟨?_, ?_⟩
          · rcases hx with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
          · simp only [Set.mem_singleton_iff]
            rcases hx with rfl | rfl | rfl
            · exact hp₁₂
            · exact hu_ne_p₂
            · exact hp₂_ne_p₃.symm
        exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv p₂ hp₂)
          (convexHull_mono hsub hp₂_in)
      set xStar : Point := (1 - tStar) • q + tStar • p₁
      by_cases hx_ge : 0 ≤ sgn * orient u v xStar
      · have huv_p₃_pos : 0 < sgn * orient u v p₃ := by
          have hlin : orient u v xStar = (1 - uStar) * orient u v p₂ + uStar * orient u v p₃ := by
            rw [hx_eq, orient_affine_comb]
          have hlin' : sgn * orient u v xStar =
              (1 - uStar) * (sgn * orient u v p₂) + uStar * (sgn * orient u v p₃) := by
            rw [hlin]; ring
          have h1 : (1 - uStar) * (sgn * orient u v p₂) < 0 :=
            mul_neg_of_pos_of_neg (by linarith) huv_p₂_neg
          have h2 : 0 < uStar * (sgn * orient u v p₃) := by linarith
          exact pos_of_mul_pos_right h2 hu0.le
        have hv_ne_p₃ : v ≠ p₃ := fun h ↦ by
          subst h; rw [orient_self_right, mul_zero] at huv_p₃_pos; linarith
        have hp₂p₃_v_neg : sgn * orient p₂ p₃ v < 0 := by
          have hne0 := orient_ne_zero_of_inAffineGeneralPosition hvS.generalPosition
            (Finset.mem_coe.mpr hp₂) (Finset.mem_coe.mpr hp₃) (Finset.mem_coe.mpr hvC)
            hp₂_ne_p₃ hv_ne_p₂.symm hv_ne_p₃.symm
          by_contra hge; push Not at hge
          have hv_pos' : 0 < sgn * orient p₂ p₃ v := by
            rcases lt_or_gt_of_ne (mul_ne_zero hsne hne0) with h | h <;> linarith
          have hv_in : v ∈ convexHull ℝ ({u, p₂, p₃} : Set Point) := by
            rcases hsgn with rfl | rfl
            · have htot : 0 < orient u p₂ p₃ := by
                have heq : orient u p₂ p₃ = orient p₂ p₃ u := by simp only [orient_eq]; ring
                linarith
              have h1 : 0 < orient v p₂ p₃ := by
                have heq : orient v p₂ p₃ = orient p₂ p₃ v := by simp only [orient_eq]; ring
                linarith
              have h2 : 0 < orient u v p₃ := by linarith
              have h3 : 0 < orient u p₂ v := by rw [orient_swap_right]; linarith
              exact mem_convexHull_triple_of_orient_nonneg htot h1.le h2.le h3.le
            · have htot : 0 < orient p₃ p₂ u := by
                have heq : orient p₃ p₂ u = -orient p₂ p₃ u := orient_swap_left p₂ p₃ u
                linarith
              have h1 : 0 < orient v p₂ u := by
                have heq : orient v p₂ u = orient u v p₂ := by simp only [orient_eq]; ring
                linarith
              have h2 : 0 < orient p₃ v u := by
                have heq : orient p₃ v u = -orient u v p₃ := by simp only [orient_eq]; ring
                linarith
              have h3 : 0 < orient p₃ p₂ v := by
                have heq : orient p₃ p₂ v = -orient p₂ p₃ v := orient_swap_left p₂ p₃ v
                linarith
              have hm := mem_convexHull_triple_of_orient_nonneg htot h1.le h2.le h3.le
              have hset : ({p₃, p₂, u} : Set Point) = {u, p₂, p₃} := by
                ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              rwa [hset] at hm
          have hsub : ({u, p₂, p₃} : Set Point) ⊆ (C : Set Point) \ {v} := by
            intro x hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            refine ⟨?_, ?_⟩
            · rcases hx with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
            · simp only [Set.mem_singleton_iff]
              rcases hx with rfl | rfl | rfl
              · exact fun h ↦ by subst h; linarith
              · exact hv_ne_p₂.symm
              · exact hv_ne_p₃.symm
          exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv v hvC)
            (convexHull_mono hsub hv_in)
        apply hno_star
        rw [segCross_mk, properCross_iff]
        refine ⟨?_, ?_⟩
        · have hmul : (sgn * orient u v p₂) * (sgn * orient u v p₃) < 0 := by nlinarith
          have heq : (sgn * orient u v p₂) * (sgn * orient u v p₃) =
              (sgn * sgn) * (orient u v p₂ * orient u v p₃) := by ring
          rw [heq, hsq, one_mul] at hmul; exact hmul
        · have hmul : (sgn * orient p₂ p₃ u) * (sgn * orient p₂ p₃ v) < 0 := by nlinarith
          have heq : (sgn * orient p₂ p₃ u) * (sgn * orient p₂ p₃ v) =
              (sgn * sgn) * (orient p₂ p₃ u * orient p₂ p₃ v) := by ring
          rw [heq, hsq, one_mul] at hmul; exact hmul
      · push Not at hx_ge
        set α := (-(sgn * orient u v xStar)) / (sgn * orient u v p₁ - sgn * orient u v xStar)
        have hden : 0 < sgn * orient u v p₁ - sgn * orient u v xStar := by linarith
        have hα0 : 0 < α := div_pos (by linarith) hden
        have hα1 : α < 1 := (div_lt_one hden).mpr (by linarith)
        set y : Point := (1 - α) • xStar + α • p₁
        have hy_uv : orient u v y = 0 := by
          set ax := sgn * orient u v xStar
          set ap := sgn * orient u v p₁
          have h1 : sgn * orient u v y = (1 - α) * ax + α * ap := by
            dsimp only [y, ax, ap]; rw [orient_affine_comb]; ring
          have h2 : (1 - α) * ax + α * ap = 0 := by
            have hα_def : α = (-ax) / (ap - ax) := rfl
            rw [hα_def]
            have hden' : ap - ax ≠ 0 := hden.ne'
            field_simp [hden']; ring
          exact (mul_eq_zero.mp (h1.trans h2)).resolve_left hsne
        have hy_p₁p₂ : sgn * orient p₁ p₂ y = (1 - α) * uStar * (sgn * orient p₁ p₂ p₃) := by
          dsimp only [y]
          rw [orient_affine_comb, orient_self_left, mul_zero, add_zero]
          rw [hx_eq, orient_affine_comb, orient_self_right, mul_zero, zero_add]
          ring
        have hy_pos : 0 < sgn * orient p₁ p₂ y := by
          rw [hy_p₁p₂]
          have h1 : 0 < 1 - α := by linarith
          positivity
        obtain ⟨β, γ, hβ0, hβ1, hγ0, hγ1, hx0_eq⟩ := hcr_uv.exists_inter_params
        set x₀ : Point := (1 - β) • p₁ + β • p₂
        have hx0_uv : x₀ = (1 - γ) • u + γ • v := hx0_eq
        have hx0_p₁p₂ : orient p₁ p₂ x₀ = 0 := by
          dsimp only [x₀]; rw [orient_affine_comb, orient_self_left, orient_self_right]; ring
        have huv_ne : u ≠ v := fun h ↦ by subst h; linarith
        have hx0_ne_v : x₀ ≠ v := fun h ↦ by
          rw [← h, hx0_p₁p₂, mul_zero] at hv_pos; linarith
        have hy_on_line : ∀ z : Point, orient u v z = 0 →
            z = (1 - (sgn * orient p₁ p₂ z) / (sgn * orient p₁ p₂ v)) • x₀ +
              ((sgn * orient p₁ p₂ z) / (sgn * orient p₁ p₂ v)) • v := by
          intro z hz
          have hz_mem : z ∈ lineThrough u v := (mem_lineThrough_iff_orient_eq_zero huv_ne).mpr hz
          have hx0_mem : x₀ ∈ lineThrough u v := by
            rw [mem_lineThrough_iff_orient_eq_zero huv_ne, hx0_uv, orient_affine_comb,
              orient_self_left, orient_self_right]; ring
          have hv_mem : v ∈ lineThrough u v :=
            (mem_lineThrough_iff_orient_eq_zero huv_ne).mpr (orient_self_right u v)
          have hdir : ∃ s : ℝ, z - x₀ = s • (v - x₀) := by
            have h1 : z -ᵥ x₀ ∈ (lineThrough u v).direction :=
              AffineSubspace.vsub_mem_direction hz_mem hx0_mem
            have h2 : v -ᵥ x₀ ∈ (lineThrough u v).direction :=
              AffineSubspace.vsub_mem_direction hv_mem hx0_mem
            have hspan : Submodule.span ℝ {v -ᵥ x₀} = (lineThrough u v).direction := by
              apply Submodule.eq_of_le_of_finrank_eq
              · rw [Submodule.span_singleton_le_iff_mem]; exact h2
              · rw [finrank_span_singleton (vsub_ne_zero.mpr hx0_ne_v.symm),
                  (isLine_iff.mp (isLine_lineThrough huv_ne)).1]
            rw [← hspan, Submodule.mem_span_singleton] at h1
            obtain ⟨s, hs⟩ := h1
            exact ⟨s, hs.symm⟩
          obtain ⟨s, hs⟩ := hdir
          have hz_eq : z = (1 - s) • x₀ + s • v := by
            ext i
            have hi := congrArg (fun p : Point ↦ p i) hs
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply] at hi ⊢
            linarith
          have hs_val : s = (sgn * orient p₁ p₂ z) / (sgn * orient p₁ p₂ v) := by
            have hor := congrArg (fun p ↦ sgn * orient p₁ p₂ p) hz_eq
            rw [orient_affine_comb, hx0_p₁p₂, mul_zero, zero_add] at hor
            have hmul : sgn * orient p₁ p₂ z = s * (sgn * orient p₁ p₂ v) := by linarith
            exact eq_div_of_mul_eq hv_pos.ne' hmul.symm
          rw [← hs_val]; exact hz_eq
        set ry := (sgn * orient p₁ p₂ y) / (sgn * orient p₁ p₂ v)
        have hry_pos : 0 < ry := div_pos hy_pos hv_pos
        have hy_comb : y = (1 - ry) • x₀ + ry • v := hy_on_line y hy_uv
        by_cases hry1 : ry < 1
        · have hy_uv_comb : y = (1 - ((1 - ry) * γ + ry)) • u + ((1 - ry) * γ + ry) • v := by
            rw [hy_comb, hx0_uv]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hy_qp₁_comb : y = (1 - ((1 - α) * tStar + α)) • q + ((1 - α) * tStar + α) • p₁ := by
            dsimp only [y, xStar]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          set tNew := (1 - α) * tStar + α
          set uNew := (1 - ry) * γ + ry
          have htNew0 : 0 < tNew := add_pos (mul_pos (by linarith) ht0) hα0
          have htNew1 : tNew < 1 := by
            have h1 : (1 - α) * tStar < 1 - α := mul_lt_of_lt_one_right (by linarith) ht1
            dsimp only [tNew]; linarith
          have huNew0 : 0 < uNew := add_pos (mul_pos (by linarith) hγ0) hry_pos
          have huNew1 : uNew < 1 := by
            have h1 : (1 - ry) * γ < 1 - ry := mul_lt_of_lt_one_right (by linarith) hγ1
            dsimp only [uNew]; linarith
          have hle_star : tNew ≤ tStar :=
            hmax s(u, v) huvS u v rfl tNew uNew htNew0 htNew1 huNew0 huNew1
              (hy_qp₁_comb.symm.trans hy_uv_comb)
          have : tStar < tNew := by
            have h1 : 0 < α * (1 - tStar) := mul_pos hα0 (by linarith)
            dsimp only [tNew]; linarith
          linarith
        · push Not at hry1
          have hv_ne_p₃ : v ≠ p₃ := by
            intro hvp₃
            have hlt : sgn * orient p₁ p₂ y < sgn * orient p₁ p₂ p₃ := by
              rw [hy_p₁p₂]
              have hprod : (1 - α) * uStar < 1 :=
                (mul_lt_of_lt_one_right (by linarith) hu1).trans (by linarith)
              exact mul_lt_of_lt_one_left h_p₁_p₂_p₃ hprod
            have hge : sgn * orient p₁ p₂ p₃ ≤ sgn * orient p₁ p₂ y := by
              rw [← hvp₃]
              exact (one_le_div hv_pos).mp hry1
            linarith
          set μ := 1 / ry
          have hμ0 : 0 ≤ μ := by positivity
          have hμ1 : μ ≤ 1 := div_le_one_of_le₀ hry1 hry_pos.le
          have hv_eq : v = (1 - μ) • x₀ + μ • y := by
            rw [hy_comb]
            ext i
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            dsimp only [μ]
            field_simp [hry_pos.ne']; ring
          have hx0_hull : x₀ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) :=
            convex_convexHull ℝ _
              (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
              (by linarith) hβ0.le (by ring)
          have hxStar_hull : xStar ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := by
            rw [hx_eq]
            exact convex_convexHull ℝ _
              (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
              (by linarith) hu0.le (by ring)
          have hy_hull : y ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) :=
            convex_convexHull ℝ _ hxStar_hull (subset_convexHull ℝ _ (by simp))
              (by linarith) hα0.le (by ring)
          have hv_hull : v ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := by
            rw [hv_eq]
            exact convex_convexHull ℝ _ hx0_hull hy_hull
              (by linarith) hμ0 (by ring)
          have hsub : ({p₁, p₂, p₃} : Set Point) ⊆ (C : Set Point) \ {v} := by
            intro x hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            refine ⟨?_, ?_⟩
            · rcases hx with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
            · simp only [Set.mem_singleton_iff]
              rcases hx with rfl | rfl | rfl
              · exact hv_ne_p₁.symm
              · exact hv_ne_p₂.symm
              · exact hv_ne_p₃.symm
          exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv v hvC)
            (convexHull_mono hsub hv_hull)
    have hmul_sgn : (sgn * orient p₁ p₂ u₀) * (sgn * orient p₁ p₂ v₀) < 0 := by
      calc (sgn * orient p₁ p₂ u₀) * (sgn * orient p₁ p₂ v₀)
          = (sgn * sgn) * (orient p₁ p₂ u₀ * orient p₁ p₂ v₀) := by ring
        _ = orient p₁ p₂ u₀ * orient p₁ p₂ v₀ := by rw [hsq, one_mul]
        _ < 0 := hlc_mul
    rcases lt_or_gt_of_ne (show sgn * orient p₁ p₂ u₀ ≠ 0 from fun h0 ↦ by
        rw [h0, zero_mul] at hmul_sgn; exact lt_irrefl 0 hmul_sgn) with hu_neg | hu_pos
    · exact hcontra_uv u₀ v₀ hrS hu₀C hv₀C ((segCross_mk ..).mp hcr_r) hu_neg (by nlinarith)
    · rw [Sym2.eq_swap (a := u₀) (b := v₀)] at hrS hcr_r
      exact hcontra_uv v₀ u₀ hrS hv₀C hu₀C ((segCross_mk ..).mp hcr_r) (by nlinarith) hu_pos
  have hor_ne : orient q p₁ p₂ ≠ 0 := fun h0 ↦ by
    have := hcr_star.left_lt; rw [h0, zero_mul] at this; exact lt_irrefl 0 this
  rcases lt_or_gt_of_ne hor_ne with hneg | hpos
  · exact hmain_pos (-1) (Or.inr rfl) (by linarith)
  · exact hmain_pos 1 (Or.inl rfl) (by linarith)

/-- Strong reusable `ReachableR` version of **Lemma 3.2 (`lem:farthestFirst`)**:
Untangling `s(q, p₁) ::ₘ S` (where `S` is a crossing-free `CC`-multiset and `C` is in convex
position) takes at most `S.card` removal-choice flips, yields a crossing-free `s(q, p') ::ₘ S'`
with `p' ∈ C`, `IsValidMultigraph C S'`, `S'.card = S.card`, and preserves crossing-freeness
against every protected `q`-incident segment `s(q, r)` (`r ∈ Q_pts`). -/
theorem farthestFirst_reachableR {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q : Point}
    (hgen : EuclideanSpace.InAffineGeneralPosition ((insert q C : Finset Point) : Set Point))
    (Q_pts : Finset Point) (hQsub : Q_pts ⊆ C) :
    ∀ (m : ℕ) (S : Multiset (Sym2 Point)) (p₁ : Point),
      S.card ≤ m → p₁ ∈ C → q ≠ p₁ →
      IsValidMultigraph C S → CrossingFree S →
      (∀ r ∈ Q_pts, ∀ s ∈ S, ¬ SegCross s(q, r) s) →
      ReachableR
        (fun W ↦ ∃ (p' : Point) (S' : Multiset (Sym2 Point)),
          W = s(q, p') ::ₘ S' ∧ p' ∈ C ∧ q ≠ p' ∧
          IsValidMultigraph C S' ∧ S'.card = S.card ∧ CrossingFree S' ∧
          (∀ s ∈ S', ¬ SegCross s(q, p') s) ∧
          (∀ r ∈ Q_pts, ∀ s ∈ S', ¬ SegCross s(q, r) s))
        (s(q, p₁) ::ₘ S) m := by
  classical
  intro m
  induction m with
  | zero =>
    intro S p₁ hcard hp₁ hqp₁ hvS hcfS hQ
    have hS0 : S = 0 := Multiset.card_eq_zero.mp (by omega)
    subst hS0
    exact ReachableR.done ⟨p₁, 0, rfl, hp₁, hqp₁, hvS, rfl, hcfS,
      fun _ hs ↦ absurd hs (Multiset.notMem_zero _),
      fun _ _ _ hs ↦ absurd hs (Multiset.notMem_zero _)⟩
  | succ m ih =>
    intro S p₁ hcard hp₁ hqp₁ hvS hcfS hQ
    by_cases hcf_q : ∀ s ∈ S, ¬ SegCross s(q, p₁) s
    · exact ReachableR.done ⟨p₁, S, rfl, hp₁, hqp₁, hvS, rfl, hcfS, hcf_q, hQ⟩
    · push Not at hcf_q
      let crossFinset : Finset (Sym2 Point) :=
        S.toFinset.filter (fun s ↦ SegCross s(q, p₁) s)
      have hne_cf : crossFinset.Nonempty := by
        obtain ⟨s, hsS, hcr⟩ := hcf_q
        exact ⟨s, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hsS, hcr⟩⟩
      let param (s : Sym2 Point) : ℝ :=
        if h : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ a b : Point, s = s(a, b) ∧
            ∃ u : ℝ, 0 < u ∧ u < 1 ∧ (1 - t) • q + t • p₁ = (1 - u) • a + u • b then
          h.choose
        else 0
      have hparam_spec : ∀ s ∈ crossFinset,
          0 < param s ∧ param s < 1 ∧ ∃ a b : Point, s = s(a, b) ∧
            ∃ u : ℝ, 0 < u ∧ u < 1 ∧
              (1 - param s) • q + param s • p₁ = (1 - u) • a + u • b := by
        intro s hs
        have hcr : SegCross s(q, p₁) s := (Finset.mem_filter.mp hs).2
        have hex : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ a b : Point, s = s(a, b) ∧
            ∃ u : ℝ, 0 < u ∧ u < 1 ∧ (1 - t) • q + t • p₁ = (1 - u) • a + u • b := by
          induction s using Sym2.ind with | _ a b =>
          obtain ⟨t, u, ht0, ht1, hu0, hu1, hxeq⟩ := ((segCross_mk ..).mp hcr).exists_inter_params
          exact ⟨t, ht0, ht1, a, b, rfl, u, hu0, hu1, hxeq⟩
        dsimp only [param]
        split_ifs
        exact hex.choose_spec
      have hparam_uniq : ∀ {s : Sym2 Point} {a b : Point}, s = s(a, b) →
          SegCross s(q, p₁) s →
          ∀ {t₁ u₁ t₂ u₂ : ℝ},
            (1 - t₁) • q + t₁ • p₁ = (1 - u₁) • a + u₁ • b →
            (1 - t₂) • q + t₂ • p₁ = (1 - u₂) • a + u₂ • b →
            t₁ = t₂ := by
        intro s a b hs hcr t₁ u₁ t₂ u₂ h1 h2
        rw [hs] at hcr
        have hcr' : ProperCross q p₁ a b := (segCross_mk ..).mp hcr
        have hden : orient a b p₁ - orient a b q ≠ 0 := by
          intro h0
          have heq : orient a b p₁ = orient a b q := sub_eq_zero.mp h0
          have hlt := hcr'.right_lt
          rw [heq] at hlt
          nlinarith [sq_nonneg (orient a b q)]
        have hlin1 : (1 - t₁) * orient a b q + t₁ * orient a b p₁ = 0 := by
          have := congrArg (fun x ↦ orient a b x) h1
          rw [orient_affine_comb, orient_affine_comb, orient_self_left, orient_self_right] at this
          linarith
        have hlin2 : (1 - t₂) * orient a b q + t₂ * orient a b p₁ = 0 := by
          have := congrArg (fun x ↦ orient a b x) h2
          rw [orient_affine_comb, orient_affine_comb, orient_self_left, orient_self_right] at this
          linarith
        have : (t₁ - t₂) * (orient a b p₁ - orient a b q) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hden)
      obtain ⟨sStar, hsStar_cf, hsStar_max⟩ := Finset.exists_max_image crossFinset param hne_cf
      have hsStar_S : sStar ∈ S := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hsStar_cf).1
      have hcr_star_seg : SegCross s(q, p₁) sStar := (Finset.mem_filter.mp hsStar_cf).2
      obtain ⟨ht0, ht1, p₂, p₃, hsStar_eq, uStar, hu0, hu1, hx_eq⟩ := hparam_spec sStar hsStar_cf
      set tStar := param sStar
      subst hsStar_eq
      have hp₂ : p₂ ∈ C := hvS.mem_endpoints hsStar_S (by simp)
      have hp₃ : p₃ ∈ C := hvS.mem_endpoints hsStar_S (by simp)
      have hcr_star : ProperCross q p₁ p₂ p₃ := (segCross_mk ..).mp hcr_star_seg
      have hmax_all : ∀ r ∈ S, ∀ a b : Point, r = s(a, b) →
          ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
            (1 - t) • q + t • p₁ = (1 - u) • a + u • b → t ≤ tStar := by
        intro r hrS a b hr_eq t u ht0' ht1' hu0' hu1' hxeq'
        have hnc : orient q p₁ a ≠ 0 := by
          intro h0
          have ha_in : a ∈ ((insert q C : Finset Point) : Set Point) :=
            Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (hvS.mem_endpoints hrS (by rw [hr_eq]; simp)))
          have hp₁_in : p₁ ∈ ((insert q C : Finset Point) : Set Point) :=
            Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp₁)
          have hq_in : q ∈ ((insert q C : Finset Point) : Set Point) :=
            Finset.mem_coe.mpr (Finset.mem_insert_self q C)
          have ha_eq : a = q ∨ a = p₁ := by
            by_contra hne; push Not at hne
            exact orient_ne_zero_of_inAffineGeneralPosition hgen hq_in hp₁_in ha_in
              hqp₁ hne.1.symm hne.2.symm h0
          have hb_in : b ∈ ((insert q C : Finset Point) : Set Point) :=
            Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (hvS.mem_endpoints hrS (by rw [hr_eq]; simp)))
          have hab_ne : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hr_eq ▸ hvS.not_isDiag hrS)
          have hqb : orient q p₁ b = 0 := by
            have h1 := congrArg (fun x ↦ orient q p₁ x) hxeq'
            rw [orient_affine_comb, orient_affine_comb, orient_self_left,
              orient_self_right, h0] at h1
            have : u * orient q p₁ b = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left hu0'.ne'
          have hb_eq : b = q ∨ b = p₁ := by
            by_contra hne; push Not at hne
            exact orient_ne_zero_of_inAffineGeneralPosition hgen hq_in hp₁_in hb_in
              hqp₁ hne.1.symm hne.2.symm hqb
          have hs_eq : s(a, b) = s(q, p₁) := by
            rcases ha_eq with rfl | rfl <;> rcases hb_eq with rfl | rfl
            · exact absurd rfl hab_ne
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hab_ne
          rw [hr_eq, hs_eq] at hrS
          exact crossingFree_iff.mp hcfS s(q, p₁) hrS s(p₂, p₃) hsStar_S hcr_star_seg
        have hcr_r : SegCross s(q, p₁) r := by
          rw [hr_eq, segCross_mk]
          exact properCross_of_inter_params ht0' ht1' hu0' hu1' hxeq' hnc
        have hr_cf : r ∈ crossFinset :=
          Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hrS, hcr_r⟩
        obtain ⟨_, _, a', b', hr_eq', u'', _, _, hxeq''⟩ := hparam_spec r hr_cf
        have heq_t : t = param r := by
          have hab_eq : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) :=
            Sym2.eq_iff.mp (hr_eq'.symm.trans hr_eq)
          rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hparam_uniq hr_eq hcr_r hxeq' hxeq''
          · refine hparam_uniq hr_eq hcr_r hxeq' (u₂ := 1 - u'') ?_
            rw [hxeq'']; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [heq_t]
        exact hsStar_max r hr_cf
      set R := S.erase s(p₂, p₃)
      have hS_eq : S = s(p₂, p₃) ::ₘ R := (Multiset.cons_erase hsStar_S).symm
      have hR_card : R.card ≤ m := by
        have h1 : S.card = R.card + 1 := by rw [hS_eq, Multiset.card_cons]
        omega
      have hStep_eq : s(q, p₁) ::ₘ S = s(q, p₁) ::ₘ s(p₂, p₃) ::ₘ R := by rw [hS_eq]
      refine ReachableR.step hStep_eq hcr_star_seg (fun t₁ t₂ hf ↦ ?_)
      have hbranch : ∀ (pa pb : Point) (u' : ℝ),
          (pa = p₂ ∧ pb = p₃ ∧ u' = uStar) ∨ (pa = p₃ ∧ pb = p₂ ∧ u' = 1 - uStar) →
          ({t₁, t₂} : Multiset (Sym2 Point)) = {s(p₁, pa), s(q, pb)} →
          ReachableR
            (fun W ↦ ∃ (p' : Point) (S' : Multiset (Sym2 Point)),
              W = s(q, p') ::ₘ S' ∧ p' ∈ C ∧ q ≠ p' ∧
              IsValidMultigraph C S' ∧ S'.card = S.card ∧ CrossingFree S' ∧
              (∀ s ∈ S', ¬ SegCross s(q, p') s) ∧
              (∀ r ∈ Q_pts, ∀ s ∈ S', ¬ SegCross s(q, r) s))
            (t₁ ::ₘ t₂ ::ₘ R) m := by
        intro pa pb u' hpab hout
        have hpa : pa ∈ C := by rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
        have hpb : pb ∈ C := by rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
        have hcr_ab : ProperCross q p₁ pa pb := by
          rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · exact hcr_star
          · exact hcr_star.swap_right
        have h_ab_mem : s(pa, pb) ∈ S := by
          rcases hpab with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · exact hsStar_S
          · rwa [Sym2.eq_swap]
        have hu'0 : 0 < u' := by rcases hpab with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith
        have hu'1 : u' < 1 := by rcases hpab with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith
        have hx'_eq : (1 - tStar) • q + tStar • p₁ = (1 - u') • pa + u' • pb := by
          rcases hpab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact hx_eq
          · rw [hx_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        obtain ⟨hno_line, hsame_qb⟩ := farthestFirst_flip_step hconv hp₁ hpa hpb
          hvS hcfS h_ab_mem ht0 ht1 hu'0 hu'1 hx'_eq hcr_ab hmax_all
        have hpa_ne : p₁ ≠ pa := fun h ↦ by
          subst h; have := hcr_ab.left_lt; rw [orient_self_right, zero_mul] at this
          exact lt_irrefl 0 this
        have hqpb_ne : q ≠ pb := fun h ↦ by
          subst h; have := hcr_ab.left_lt; rw [orient_self_left, mul_zero] at this
          exact lt_irrefl 0 this
        have hW_rew : t₁ ::ₘ t₂ ::ₘ R = s(q, pb) ::ₘ s(p₁, pa) ::ₘ R := by
          have hpair_eq :
              (t₁ ::ₘ t₂ ::ₘ 0 : Multiset (Sym2 Point)) = s(q, pb) ::ₘ s(p₁, pa) ::ₘ 0 := by
            have h1 : (t₁ ::ₘ t₂ ::ₘ 0 : Multiset (Sym2 Point)) = s(p₁, pa) ::ₘ s(q, pb) ::ₘ 0 :=
              hout
            rw [h1, Multiset.cons_swap]
          calc t₁ ::ₘ t₂ ::ₘ R = (t₁ ::ₘ t₂ ::ₘ 0) + R := by simp
            _ = (s(q, pb) ::ₘ s(p₁, pa) ::ₘ 0) + R := by rw [hpair_eq]
            _ = s(q, pb) ::ₘ s(p₁, pa) ::ₘ R := by simp
        rw [hW_rew]
        have hQ_new : ∀ r ∈ Q_pts, ∀ s ∈ s(p₁, pa) ::ₘ R, ¬ SegCross s(q, r) s := by
          intro r hrQ s hs
          rcases Multiset.mem_cons.mp hs with rfl | hsR
          · have hno_s := hQ r hrQ s(p₂, p₃) hsStar_S
            have hboth := not_segCross_flip_q_cc hconv hp₁ hp₂ hp₃ (hQsub hrQ) hf hno_s
            have hmem : s(p₁, pa) ∈ ({t₁, t₂} : Multiset (Sym2 Point)) := by rw [hout]; simp
            simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
            rcases hmem with h1 | h2
            · rw [h1]; exact hboth.1
            · rw [h2]; exact hboth.2
          · exact hQ r hrQ s (by rw [hS_eq]; exact Multiset.mem_cons_of_mem hsR)
        let sgn : ℝ := if 0 < orient p₁ pa q then 1 else -1
        have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
        let v : Point := sgn • edgeNormal p₁ pa
        have hv_ne : v ≠ 0 := smul_ne_zero hsgn_ne (edgeNormal_ne_zero hpa_ne)
        let c : ℝ := inner ℝ v p₁
        have hval : ∀ x : Point, inner ℝ v x - c = sgn * orient p₁ pa x := fun x ↦ by
          dsimp only [v, c]
          rw [real_inner_smul_left, real_inner_smul_left, ← mul_sub, inner_edgeNormal]
        have hq_gt : c < inner ℝ v q := by
          have h1 := hval q
          have hq_ne : orient p₁ pa q ≠ 0 := fun h0 ↦ by
            rw [h0, zero_mul] at hsame_qb; exact lt_irrefl 0 hsame_qb
          have hpos : 0 < sgn * orient p₁ pa q := by
            dsimp only [sgn]
            split_ifs with hp
            · linarith
            · rcases lt_or_gt_of_ne hq_ne with hneg | hpos'
              · linarith
              · exact absurd hpos' hp
          linarith
        have hpb_gt : c < inner ℝ v pb := by
          have h1 := hval pb
          have hsq : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> ring
          have hq_pos : 0 < sgn * orient p₁ pa q := by linarith [hval q]
          have hmul : 0 < (sgn * orient p₁ pa q) * (sgn * orient p₁ pa pb) := by
            calc 0 < orient p₁ pa q * orient p₁ pa pb := hsame_qb
              _ = (sgn * sgn) * (orient p₁ pa q * orient p₁ pa pb) := by rw [hsq, one_mul]
              _ = (sgn * orient p₁ pa q) * (sgn * orient p₁ pa pb) := by ring
          nlinarith
        have hp₁_eq : inner ℝ v p₁ = c := rfl
        have hpa_eq : inner ℝ v pa = c := by
          have h1 := hval pa; rw [orient_self_right, mul_zero] at h1; linarith
        let R₁ := R.filter (fun s ↦ ∀ x ∈ s, inner ℝ v x ≤ c)
        let R₂ := R.filter (fun s ↦ ¬ ∀ x ∈ s, inner ℝ v x ≤ c)
        have hR_split : R = R₁ + R₂ := (Multiset.filter_add_not _ R).symm
        let P₁ := (insert q C).filter (fun x ↦ inner ℝ v x ≤ c)
        let P₂ := (insert q C).filter (fun x ↦ c ≤ inner ℝ v x)
        have hind : IndepSubsets P₁ P₂ :=
          indepSubsets_of_line hv_ne c
            (fun x hx ↦ (Finset.mem_filter.mp hx).2)
            (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        have hR₁_sub : R₁ ≤ S :=
          (Multiset.filter_le _ R).trans (by rw [hS_eq]; exact Multiset.le_cons_self _ _)
        have hR₂_sub : R₂ ≤ S :=
          (Multiset.filter_le _ R).trans (by rw [hS_eq]; exact Multiset.le_cons_self _ _)
        have hR₂_card : R₂.card ≤ m :=
          (Multiset.card_le_card (Multiset.filter_le _ R)).trans hR_card
        have hvR₂ : IsValidMultigraph C R₂ := by
          rw [isValidMultigraph_iff]
          exact ⟨hvS.generalPosition, fun s hs ↦
            ⟨hvS.not_isDiag (Multiset.mem_of_le hR₂_sub hs),
              fun x hx ↦ hvS.mem_endpoints (Multiset.mem_of_le hR₂_sub hs) hx⟩⟩
        have hcfR₂ : CrossingFree R₂ := by
          rw [crossingFree_iff]
          exact fun a ha b hb ↦ crossingFree_iff.mp hcfS a
            (Multiset.mem_of_le hR₂_sub ha) b (Multiset.mem_of_le hR₂_sub hb)
        have hQR₂ : ∀ r ∈ Q_pts, ∀ s ∈ R₂, ¬ SegCross s(q, r) s := fun r hr s hs ↦
          hQ r hr s (Multiset.mem_of_le hR₂_sub hs)
        have hR₂_P₂ : IsValidMultigraph P₂ (s(q, pb) ::ₘ R₂) := by
          rw [isValidMultigraph_iff]
          refine ⟨hgen.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)), fun s hs ↦ ?_⟩
          rcases Multiset.mem_cons.mp hs with rfl | hsR₂
          · refine ⟨Sym2.mk_isDiag_iff.not.mpr hqpb_ne, fun x hx ↦ ?_⟩
            simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self x C, hq_gt.le⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hpb, hpb_gt.le⟩
          · have hsS : s ∈ S := Multiset.mem_of_le hR₂_sub hsR₂
            refine ⟨hvS.not_isDiag hsS, fun x hx ↦ ?_⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (hvS.mem_endpoints hsS hx), ?_⟩
            have hnotle := (Multiset.mem_filter.mp hsR₂).2
            push Not at hnotle
            obtain ⟨y, hys, hygt⟩ := hnotle
            induction s using Sym2.ind with | _ a' b' =>
            have hno_lc := hno_line s(a', b') hsS
            rw [lineCrossSeg_lineThrough_iff hpa_ne] at hno_lc
            have hsq : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> ring
            have hnonneg : 0 ≤ (inner ℝ v a' - c) * (inner ℝ v b' - c) := by
              rw [hval a', hval b']
              have : (sgn * orient p₁ pa a') * (sgn * orient p₁ pa b') =
                  orient p₁ pa a' * orient p₁ pa b' := by
                calc (sgn * orient p₁ pa a') * (sgn * orient p₁ pa b')
                    = (sgn * sgn) * (orient p₁ pa a' * orient p₁ pa b') := by ring
                  _ = orient p₁ pa a' * orient p₁ pa b' := by rw [hsq, one_mul]
              rw [this]; exact not_lt.mp hno_lc
            simp only [Sym2.mem_iff] at hx hys
            rcases hys with rfl | rfl <;> rcases hx with rfl | rfl <;> nlinarith
        have hR₁_P₁ : IsValidMultigraph P₁ (s(p₁, pa) ::ₘ R₁) := by
          rw [isValidMultigraph_iff]
          refine ⟨hgen.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)), fun s hs ↦ ?_⟩
          rcases Multiset.mem_cons.mp hs with rfl | hsR₁
          · refine ⟨Sym2.mk_isDiag_iff.not.mpr hpa_ne, fun x hx ↦ ?_⟩
            simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hp₁, hp₁_eq.le⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hpa, hpa_eq.le⟩
          · have hsS : s ∈ S := Multiset.mem_of_le hR₁_sub hsR₁
            exact ⟨hvS.not_isDiag hsS, fun x hx ↦
              Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (hvS.mem_endpoints hsS hx),
                (Multiset.mem_filter.mp hsR₁).2 x hx⟩⟩
        have hR₁_C : IsValidMultigraph C (s(p₁, pa) ::ₘ R₁) := by
          rw [isValidMultigraph_iff]
          refine ⟨hvS.generalPosition, fun s hs ↦ ?_⟩
          rcases Multiset.mem_cons.mp hs with rfl | hsR₁
          · exact ⟨Sym2.mk_isDiag_iff.not.mpr hpa_ne, fun x hx ↦ by
              simp only [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption⟩
          · have hsS := Multiset.mem_of_le hR₁_sub hsR₁
            exact ⟨hvS.not_isDiag hsS, fun x hx ↦ hvS.mem_endpoints hsS hx⟩
        have hcfR₁ : CrossingFree (s(p₁, pa) ::ₘ R₁) := by
          rw [crossingFree_iff]
          intro a ha b hb
          rcases Multiset.mem_cons.mp ha with rfl | ha' <;>
            rcases Multiset.mem_cons.mp hb with rfl | hb'
          · exact not_segCross_self _
          · have hbS := Multiset.mem_of_le hR₁_sub hb'
            induction b using Sym2.ind with | _ u v =>
            exact fun hcr ↦ hno_line s(u, v) hbS
              ((lineCrossSeg_lineThrough_iff_segCross_of_convex hconv hvS.generalPosition
                hp₁ hpa (hvS.mem_endpoints hbS (by simp)) (hvS.mem_endpoints hbS (by simp))
                hpa_ne).mpr hcr)
          · have haS := Multiset.mem_of_le hR₁_sub ha'
            induction a using Sym2.ind with | _ u v =>
            exact fun hcr ↦ hno_line s(u, v) haS
              ((lineCrossSeg_lineThrough_iff_segCross_of_convex hconv hvS.generalPosition
                hp₁ hpa (hvS.mem_endpoints haS (by simp)) (hvS.mem_endpoints haS (by simp))
                hpa_ne).mpr hcr.symm)
          · exact crossingFree_iff.mp hcfS a (Multiset.mem_of_le hR₁_sub ha')
              b (Multiset.mem_of_le hR₁_sub hb')
        have hIH := ((ih R₂ pb hR₂_card hpb hqpb_ne hvR₂ hcfR₂ hQR₂).and_valid hR₂_P₂).add_right
          (U := s(p₁, pa) ::ₘ R₁)
        have hrew2 : (s(q, pb) ::ₘ R₂) + (s(p₁, pa) ::ₘ R₁) = s(q, pb) ::ₘ s(p₁, pa) ::ₘ R := by
          rw [Multiset.cons_add, Multiset.add_cons, hR_split, add_comm R₂ R₁]
        rw [hrew2] at hIH
        refine hIH.mono_pred (fun W hW ↦ ?_)
        rcases hW with ⟨W₂, rfl,
          ⟨p', R₂', rfl, hp'C, hqp', hvR₂', hcardR₂', hcfR₂', hqcfR₂', hQR₂'⟩, hvW₂_P₂⟩
        refine ⟨p', R₂' + (s(p₁, pa) ::ₘ R₁), Multiset.cons_add _ _ _, hp'C, hqp',
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [isValidMultigraph_iff]
          refine ⟨hvS.generalPosition, fun s hs ↦ ?_⟩
          rcases Multiset.mem_add.mp hs with h1 | h2
          · exact ⟨hvR₂'.not_isDiag h1, fun x hx ↦ hvR₂'.mem_endpoints h1 hx⟩
          · exact ⟨hR₁_C.not_isDiag h2, fun x hx ↦ hR₁_C.mem_endpoints h2 hx⟩
        · rw [Multiset.card_add, Multiset.card_cons, hcardR₂', hS_eq, Multiset.card_cons,
            hR_split, Multiset.card_add]
          omega
        · have hvR₂'_P₂ : IsValidMultigraph P₂ R₂' := by
            rw [isValidMultigraph_iff]
            exact ⟨hvW₂_P₂.generalPosition, fun s hs ↦
              ⟨hvW₂_P₂.not_isDiag (Multiset.mem_cons_of_mem hs),
                fun x hx ↦ hvW₂_P₂.mem_endpoints (Multiset.mem_cons_of_mem hs) hx⟩⟩
          exact crossingFree_add_of_indep hind.symm hvR₂'_P₂ hR₁_P₁ hcfR₂' hcfR₁
        · intro s hs
          rcases Multiset.mem_add.mp hs with h1 | h2
          · exact hqcfR₂' s h1
          · exact hind.symm.not_segCross hvW₂_P₂ hR₁_P₁ (Multiset.mem_cons_self _ _) h2
        · intro r hrQ s hs
          rcases Multiset.mem_add.mp hs with h1 | h2
          · exact hQR₂' r hrQ s h1
          · rcases Multiset.mem_cons.mp h2 with rfl | h2R₁
            · exact hQ_new r hrQ s(p₁, pa) (Multiset.mem_cons_self _ _)
            · exact hQ_new r hrQ s
                (Multiset.mem_cons_of_mem (Multiset.mem_of_le (Multiset.filter_le _ _) h2R₁))
      have hswap_pair : ∀ x y : Sym2 Point, ({x, y} : Multiset (Sym2 Point)) = {y, x} :=
        fun x y ↦ by simp only [Multiset.insert_eq_cons]; exact Multiset.cons_swap x y 0
      rcases isFlipOutcome_pair_eq hf with h1 | h2
      · exact hbranch p₃ p₂ (1 - uStar) (Or.inr ⟨rfl, rfl, rfl⟩) (by rw [h1, hswap_pair])
      · exact hbranch p₂ p₃ uStar (Or.inl ⟨rfl, rfl, rfl⟩) (by rw [h2, hswap_pair])

/-- **Lemma 3.2 (`lem:farthestFirst`)**: Adding a single segment `s(q, p₁)` (`p₁ ∈ C`, `q`
anywhere in the plane) to a crossing-free convex multiset `S` of `n` segments can be untangled in
at most `n = S.card` flips using only removal choice. -/
theorem lem_farthestFirst {C : Finset Point} (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q p₁ : Point}
    (hgen : EuclideanSpace.InAffineGeneralPosition ((insert q C : Finset Point) : Set Point))
    (hp₁ : p₁ ∈ C) (hqp₁ : q ≠ p₁)
    {S : Multiset (Sym2 Point)} (hvS : IsValidMultigraph C S) (hcfS : CrossingFree S) :
    UntangleR (s(q, p₁) ::ₘ S) S.card := by
  refine (farthestFirst_reachableR hconv hgen ∅ (Finset.empty_subset C) S.card S p₁ le_rfl hp₁ hqp₁
    hvS hcfS (fun _ h ↦ absurd h (Finset.notMem_empty _))).mono_pred (fun W hW ↦ ?_)
  rcases hW with ⟨p', S', rfl, _, _, _, _, hcf', hqcf', _⟩
  rw [crossingFree_iff]
  intro a ha b hb
  rcases Multiset.mem_cons.mp ha with rfl | ha' <;> rcases Multiset.mem_cons.mp hb with rfl | hb'
  · exact not_segCross_self _
  · exact hqcf' b hb'
  · exact fun hc ↦ hqcf' a ha' hc.symm
  · exact crossingFree_iff.mp hcf' a ha' b hb'

/-! ### Theorem 3.3 (`thm:1InsideOutsideR`): One Extra Point Inside or Outside a Convex -/

/-- **Theorem 3.3 (`thm:1InsideOutsideR`)**: Given a valid multigraph `(P, S)` with `P = C ∪ {q}`,
`C` in convex position, and no crossing pair of `CC`-segments, there exists a removal-choice
untangle sequence of length at most `t * n` (`t = tSegCount {q} S`, `n = S.card`). -/
theorem thm_1InsideOutsideR {C : Finset Point} (hconv : EuclideanGeometry.IsInConvexPosition C)
    {q : Point} {P : Finset Point} (hP : P = C ∪ {q})
    {S : Multiset (Sym2 Point)} (hv : IsValidMultigraph P S)
    (hcfCC : CrossingFree (S.filter (fun s ↦ q ∉ s))) :
    UntangleR S (tSegCount {q} S * S.card) := by
  classical
  have hP_ins : P = insert q C := by rw [hP, Finset.union_comm, Finset.singleton_union]
  have hgen : EuclideanSpace.InAffineGeneralPosition ((insert q C : Finset Point) : Set Point) :=
    hP_ins ▸ hv.generalPosition
  let S_T := S.filter (fun s ↦ q ∈ s)
  let S_CC := S.filter (fun s ↦ q ∉ s)
  have hS_split : S = S_T + S_CC := (Multiset.filter_add_not _ S).symm
  have hST_card : S_T.card = tSegCount {q} S := by
    rw [tSegCount_singleton, vertexDegree_eq_card_filter]
  have hSCC_le : S_CC.card ≤ S.card := Multiset.card_le_card (Multiset.filter_le _ S)
  have hvCC : IsValidMultigraph C S_CC := by
    rw [isValidMultigraph_iff]
    refine ⟨hgen.subset (Finset.coe_subset.mpr (Finset.subset_insert q C)), fun s hs ↦ ?_⟩
    have hsS := (Multiset.mem_filter.mp hs).1
    have hnq := (Multiset.mem_filter.mp hs).2
    refine ⟨hv.not_isDiag hsS, fun x hx ↦ ?_⟩
    have hxP : x ∈ insert q C := hP_ins ▸ hv.mem_endpoints hsS hx
    rcases Finset.mem_insert.mp hxP with rfl | hxC
    · exact absurd hx hnq
    · exact hxC
  have hloop : ∀ (L D M : Multiset (Sym2 Point)),
      (∀ s ∈ L, ∃ p ∈ C, q ≠ p ∧ s = s(q, p)) →
      (∀ s ∈ D, ∃ r ∈ C, q ≠ r ∧ s = s(q, r)) →
      IsValidMultigraph C M → CrossingFree M →
      (∀ d ∈ D, ∀ s ∈ M, ¬ SegCross d s) →
      UntangleR (L + D + M) (L.card * M.card) := by
    intro L
    induction L using Multiset.induction_on with
    | empty =>
      intro D M _ hD _ hcfM hDM
      rw [Multiset.zero_add, Multiset.card_zero, zero_mul]
      refine ReachableR.done ?_
      rw [crossingFree_iff]
      intro a ha b hb
      rcases Multiset.mem_add.mp ha with haD | haM <;> rcases Multiset.mem_add.mp hb with hbD | hbM
      · obtain ⟨r₁, _, _, rfl⟩ := hD a haD
        obtain ⟨r₂, _, _, rfl⟩ := hD b hbD
        exact not_segCross_of_shared_endpoint (p := q) (by simp) (by simp)
      · exact hDM a haD b hbM
      · exact fun hc ↦ hDM b hbD a haM hc.symm
      · exact crossingFree_iff.mp hcfM a haM b hbM
    | @cons s L' ih =>
      intro D M hL hD hvM hcfM hDM
      obtain ⟨p₁, hp₁C, hqp₁, rfl⟩ := hL s (Multiset.mem_cons_self _ _)
      have hL' : ∀ x ∈ L', ∃ p ∈ C, q ≠ p ∧ x = s(q, p) := fun x hx ↦
        hL x (Multiset.mem_cons_of_mem hx)
      let Q_pts : Finset Point := C.filter (fun r ↦ s(q, r) ∈ D)
      have hQsub : Q_pts ⊆ C := Finset.filter_subset _ C
      have hQM : ∀ r ∈ Q_pts, ∀ x ∈ M, ¬ SegCross s(q, r) x := fun r hr x hx ↦
        hDM s(q, r) (Finset.mem_filter.mp hr).2 x hx
      have hstep := (farthestFirst_reachableR hconv hgen Q_pts hQsub M.card M p₁ le_rfl hp₁C hqp₁
        hvM hcfM hQM).add_right (U := L' + D)
      have hrew : (s(q, p₁) ::ₘ M) + (L' + D) = (s(q, p₁) ::ₘ L') + D + M := by
        simp [add_assoc, add_comm, add_left_comm]
      rw [hrew] at hstep
      have hcard_eq : (s(q, p₁) ::ₘ L').card * M.card = M.card + L'.card * M.card := by
        rw [Multiset.card_cons]; ring
      rw [hcard_eq]
      refine hstep.trans (fun W hW ↦ ?_)
      rcases hW with ⟨W₀, rfl, ⟨p', M', rfl, hp'C, hqp', hvM', hcardM', hcfM', hqcfM', hQM'⟩⟩
      have hrew' : (s(q, p') ::ₘ M') + (L' + D) = L' + (s(q, p') ::ₘ D) + M' := by
        simp [add_assoc, add_comm, add_left_comm]
      rw [hrew', ← hcardM']
      refine ih (s(q, p') ::ₘ D) M' hL' (fun x hx ↦ ?_) hvM' hcfM' (fun d hd x hx ↦ ?_)
      · rcases Multiset.mem_cons.mp hx with rfl | hxD
        · exact ⟨p', hp'C, hqp', rfl⟩
        · exact hD x hxD
      · rcases Multiset.mem_cons.mp hd with rfl | hdD
        · exact hqcfM' x hx
        · obtain ⟨r, hrC, _, rfl⟩ := hD d hdD
          exact hQM' r (Finset.mem_filter.mpr ⟨hrC, hdD⟩) x hx
  have hST_form : ∀ s ∈ S_T, ∃ p ∈ C, q ≠ p ∧ s = s(q, p) := by
    intro s hs
    have hsS := (Multiset.mem_filter.mp hs).1
    have hqs := (Multiset.mem_filter.mp hs).2
    induction s using Sym2.ind with | _ a b =>
    simp only [Sym2.mem_iff] at hqs
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hv.not_isDiag hsS)
    rcases hqs with rfl | rfl
    · have hbP : b ∈ insert q C := hP_ins ▸ hv.mem_endpoints hsS (by simp)
      rcases Finset.mem_insert.mp hbP with rfl | hbC
      · exact absurd rfl hab
      · exact ⟨b, hbC, hab, rfl⟩
    · have haP : a ∈ insert q C := hP_ins ▸ hv.mem_endpoints hsS (by simp)
      rcases Finset.mem_insert.mp haP with rfl | haC
      · exact absurd rfl hab
      · exact ⟨a, haC, hab.symm, Sym2.eq_swap⟩
  have hres := hloop S_T 0 S_CC hST_form (fun _ h ↦ absurd h (Multiset.notMem_zero _))
    hvCC hcfCC (fun _ h ↦ absurd h (Multiset.notMem_zero _))
  rw [add_zero, ← hS_split, hST_card] at hres
  exact hres.mono_budget (Nat.mul_le_mul_left _ hSCC_le)

end Papers.arxiv_2307_00853
