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

public import Papers.arxiv_2307_00853.RemovalOnePoint

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Two-Point Removal Helpers (`TTI` and `TTO`)

This module establishes:
1. Elementary line/crossing parameter helpers (`exists_affine_param_of_orient_eq_zero`,
   `properCross_of_inter_params`, `orient_eq_zero_of_orient_eq_zero_two`).
2. `not_segCross_flip_q_any`: universal `q`-incident segment protection across any flip involving
   another segment incident to `q` (used in Theorems 3.4 and 3.7).
3. `notMem_openSegment_convexHull_of_isInConvexPosition`: extreme-point open-segment barrier.
4. `not_segCross_new_cc_of_farthest_outside`: triangle exit lemma for `CC`-flips with two points
   outside `convexHull ℝ C`.
5. `exists_sep_TTO` and `isUncrossable_TT_of_TTO`: strict Hahn-Banach separation and `s(q, q')`
   uncrossability in the `TTO` case.
6. `isUncrossable_CTO_of_TTI`, `not_lineCross_CC_of_CTI`, `not_neg_param_of_TTI`, and
   `linePotential_zero_of_max_TTI`: canonical `T`-splitter machinery for the `TTI` case.
-/

public section

namespace Papers.arxiv_2307_00853

/-! ### Elementary Affine Parameter and Crossing Helpers -/

/-- If `a ≠ b` and `orient a b m = 0`, then `m` is an affine combination `(1 - t) • a + t • b`. -/
theorem exists_affine_param_of_orient_eq_zero {a b m : Point} (hab : a ≠ b)
    (hm : orient a b m = 0) : ∃ t : ℝ, m = (1 - t) • a + t • b := by
  have hm_mem : m ∈ lineThrough a b := (mem_lineThrough_iff_orient_eq_zero hab).mpr hm
  have ha_mem : a ∈ lineThrough a b :=
    (mem_lineThrough_iff_orient_eq_zero hab).mpr (orient_self_left a b)
  have hb_mem : b ∈ lineThrough a b :=
    (mem_lineThrough_iff_orient_eq_zero hab).mpr (orient_self_right a b)
  have h1 : m -ᵥ a ∈ (lineThrough a b).direction := AffineSubspace.vsub_mem_direction hm_mem ha_mem
  have h2 : b -ᵥ a ∈ (lineThrough a b).direction := AffineSubspace.vsub_mem_direction hb_mem ha_mem
  have hspan : Submodule.span ℝ {b -ᵥ a} = (lineThrough a b).direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]; exact h2
    · rw [finrank_span_singleton (vsub_ne_zero.mpr hab.symm),
        (isLine_iff.mp (isLine_lineThrough hab)).1]
  rw [← hspan, Submodule.mem_span_singleton] at h1
  obtain ⟨t, ht⟩ := h1
  refine ⟨t, ?_⟩
  ext i
  have hi := congrArg (fun pt : Point ↦ pt i) ht
  simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply] at hi ⊢
  linarith

/-- If `orient a b p = 0` and `orient a b q = 0` with `a ≠ b`, then `orient p q a = 0`. -/
theorem orient_eq_zero_of_mem_line {a b p q : Point} (hab : a ≠ b)
    (hp : orient a b p = 0) (hq : orient a b q = 0) : orient p q a = 0 := by
  obtain ⟨tp, rfl⟩ := exists_affine_param_of_orient_eq_zero hab hp
  obtain ⟨tq, rfl⟩ := exists_affine_param_of_orient_eq_zero hab hq
  rw [orient_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Two non-degenerate segments in an affine-general-position point set whose open segments meet
at an interior point properly cross (provided they are not identical). -/
theorem segCross_of_inter_params_gen {P : Set Point}
    (hgen : EuclideanSpace.InAffineGeneralPosition P)
    {a b c d : Point} (haP : a ∈ P) (hbP : b ∈ P) (hcP : c ∈ P) (hdP : d ∈ P)
    (hab : a ≠ b) (hcd : c ≠ d) (hne : s(a, b) ≠ s(c, d))
    {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (heq : (1 - t) • a + t • b = (1 - u) • c + u • d) :
    SegCross s(a, b) s(c, d) := by
  have hdistinct : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    have hno_eq : ∀ x y z w : Point, x ∈ P → y ∈ P → z ∈ P → w ∈ P →
        x ≠ y → z ≠ w → s(x, y) ≠ s(z, w) →
        ∀ t' u' : ℝ, 0 < t' → t' < 1 → 0 < u' → u' < 1 →
          (1 - t') • x + t' • y = (1 - u') • z + u' • w → x ≠ z := by
      intro x y z w hxP hyP hzP hwP hxy hzw hneq t' u' ht'0 _ hu'0 _ heq' hxz
      subst hxz
      have hyw : y ≠ w := fun h ↦ by subst h; exact hneq rfl
      have hor : orient x y w = 0 := by
        have h1 := congrArg (fun pt ↦ orient x y pt) heq'
        rw [orient_affine_comb, orient_affine_comb, orient_self_left, orient_self_right] at h1
        exact (mul_eq_zero.mp (by linarith)).resolve_left hu'0.ne'
      exact orient_ne_zero_of_inAffineGeneralPosition hgen hxP hyP hwP hxy hzw hyw hor
    refine ⟨hno_eq a b c d haP hbP hcP hdP hab hcd hne t u ht0 ht1 hu0 hu1 heq,
      hno_eq a b d c haP hbP hdP hcP hab hcd.symm (by rwa [Sym2.eq_swap (a := d)]) t (1 - u)
        ht0 ht1 (by linarith) (by linarith) (by
          rw [heq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring),
      hno_eq b a c d hbP haP hcP hdP hab.symm hcd (by rwa [Sym2.eq_swap (a := b)]) (1 - t) u
        (by linarith) (by linarith) hu0 hu1 (by
          rw [← heq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring),
      hno_eq b a d c hbP haP hdP hcP hab.symm hcd.symm
        (by rwa [Sym2.eq_swap (a := b), Sym2.eq_swap (a := d)]) (1 - t) (1 - u)
        (by linarith) (by linarith) (by linarith) (by linarith) (by
          have h1 : (1 - (1 - t)) • b + (1 - t) • a = (1 - t) • a + t • b := by
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [h1, heq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)⟩
  rw [segCross_mk]
  exact properCross_of_inter_params ht0 ht1 hu0 hu1 heq
    (orient_ne_zero_of_inAffineGeneralPosition hgen haP hbP hcP hab hdistinct.1 hdistinct.2.2.1)

/-! ### Universal `q`-Incident Protection and Convexity Helpers -/

/-- Universal `q`-incident flip protection: if `s(q, p)` and `s(u, v)` properly cross and `s(q, w)`
does not cross `s(u, v)`, then `s(q, w)` crosses neither segment of `{s(q, u), s(p, v)}` nor
`{s(q, v), s(p, u)}`. -/
theorem not_segCross_flip_q_any {q p u v w : Point}
    (hcr : ProperCross q p u v) (hno : ¬ SegCross s(q, w) s(u, v))
    {t₁ t₂ : Sym2 Point} (hf : IsFlipOutcome s(q, p) s(u, v) t₁ t₂) :
    ¬ SegCross s(q, w) t₁ ∧ ¬ SegCross s(q, w) t₂ := by
  have haux : ∀ a b : Point, ProperCross q p a b → ¬ SegCross s(q, w) s(a, b) →
      ¬ SegCross s(q, w) s(q, a) ∧ ¬ SegCross s(q, w) s(p, b) := by
    intro a b hcab hnoab
    refine ⟨not_segCross_of_shared_endpoint (p := q) (by simp) (by simp), fun hcross ↦ hnoab ?_⟩
    have hcr' : ProperCross q w p b := (segCross_mk ..).mp hcross
    obtain ⟨t, α, ht0, ht1, hα0, hα1, hx_eq⟩ := hcab.exists_inter_params
    obtain ⟨γ, β, hγ0, hγ1, hβ0, hβ1, hz_eq⟩ := hcr'.exists_inter_params
    set D : ℝ := (1 - β) * (1 - t) + t
    have hD_pos : 0 < D := by
      have h1 : 0 < (1 - β) * (1 - t) := mul_pos (by linarith) (by linarith)
      dsimp only [D]; linarith
    have hD_eq : (1 - β) + t * β = D := by dsimp only [D]; ring
    set s₁ : ℝ := t * γ / D
    set s₂ : ℝ := ((1 - β) * α + t * β) / D
    have hs₁0 : 0 < s₁ := div_pos (mul_pos ht0 hγ0) hD_pos
    have hs₁1 : s₁ < 1 := by
      rw [div_lt_one hD_pos]
      have h1 : t * γ < t := mul_lt_of_lt_one_right ht0 hγ1
      have h2 : 0 < (1 - β) * (1 - t) := mul_pos (by linarith) (by linarith)
      dsimp only [D]; linarith
    have hs₂0 : 0 < s₂ := div_pos (add_pos (mul_pos (by linarith) hα0) (mul_pos ht0 hβ0)) hD_pos
    have hs₂1 : s₂ < 1 := by
      rw [div_lt_one hD_pos, ← hD_eq]
      have h1 : (1 - β) * α < 1 - β := mul_lt_of_lt_one_right (by linarith) hα1
      linarith
    have hm_eq : (1 - s₁) • q + s₁ • w = (1 - s₂) • a + s₂ • b := by
      have hlin : ((1 - β) * (1 - t)) • q + t • ((1 - γ) • q + γ • w) =
          (1 - β) • ((1 - α) • a + α • b) + (t * β) • b := by
        rw [← hx_eq, hz_eq]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      ext i
      have hi := congrArg (fun pt : Point ↦ pt i) hlin
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      dsimp only [s₁, s₂]
      have hne : D ≠ 0 := hD_pos.ne'
      field_simp [hne]
      have hsub1 : D - t * γ = (1 - β) * (1 - t) + t * (1 - γ) := by dsimp only [D]; ring
      have hsub2 : D - ((1 - β) * α + t * β) = (1 - β) * (1 - α) := by dsimp only [D]; ring
      linear_combination hi + hsub1 * q i - hsub2 * a i
    have hqw_a_ne : orient q w a ≠ 0 := by
      intro h0
      have hmb : orient q w ((1 - s₂) • a + s₂ • b) = 0 := by
        rw [← hm_eq, orient_affine_comb, orient_self_left, orient_self_right]; ring
      rw [orient_affine_comb, h0, mul_zero, zero_add] at hmb
      have hqb0 : orient q w b = 0 := (mul_eq_zero.mp hmb).resolve_left hs₂0.ne'
      have := hcr'.left_lt
      rw [hqb0, mul_zero] at this
      exact lt_irrefl 0 this
    exact (segCross_mk ..).mpr
      (properCross_of_inter_params hs₁0 hs₁1 hs₂0 hs₂1 hm_eq hqw_a_ne)
  have hswap : ∀ x y : Sym2 Point, ({t₁, t₂} : Multiset (Sym2 Point)) = {x, y} →
      (t₁ = x ∧ t₂ = y) ∨ (t₁ = y ∧ t₂ = x) := by
    intro x y hEq
    have hEq' : t₁ ::ₘ {t₂} = x ::ₘ {y} := hEq
    have ht₁ : t₁ ∈ (x ::ₘ {y} : Multiset (Sym2 Point)) := by rw [← hEq']; simp
    rcases Multiset.mem_cons.mp ht₁ with rfl | ht₁'
    · left; refine ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right t₁).mp hEq')⟩
    · right
      have ht₁y : t₁ = y := Multiset.mem_singleton.mp ht₁'
      subst ht₁y
      have hEq'' : t₁ ::ₘ {t₂} = t₁ ::ₘ {x} := hEq'.trans (Multiset.pair_comm x t₁)
      exact ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right t₁).mp hEq'')⟩
  rcases isFlipOutcome_pair_eq hf with h1 | h2
  · have hpair := haux u v hcr hno
    rcases hswap s(q, u) s(p, v) h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpair
    · exact ⟨hpair.2, hpair.1⟩
  · have hno' : ¬ SegCross s(q, w) s(v, u) := by rwa [Sym2.eq_swap (a := v) (b := u)]
    have hpair := haux v u hcr.swap_right hno'
    rcases hswap s(q, v) s(p, u) h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpair
    · exact ⟨hpair.2, hpair.1⟩

/-- If `C` is in convex position, `x ∈ C`, `z ∈ convexHull ℝ C` with `z ≠ x`, and
`m ∈ convexHull ℝ (C \ {x})`, then `x` cannot lie in `openSegment ℝ z m`. -/
theorem notMem_openSegment_convexHull_of_isInConvexPosition {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {x z m : Point}
    (hx : x ∈ C) (hz : z ∈ convexHull ℝ (C : Set Point)) (hzx : z ≠ x)
    (hm : m ∈ convexHull ℝ ((C : Set Point) \ {x})) :
    x ∉ openSegment ℝ z m := by
  classical
  intro hx_seg
  obtain ⟨α, β, hα0, hβ0, hαβ, hxm⟩ := hx_seg
  -- Write `z` as a finite convex combination `∑ c ∈ C, w c • c` via `Finset.convexHull_eq`!
  rw [Finset.convexHull_eq] at hz
  obtain ⟨w, hw0, hwsum, hz_cm⟩ := hz
  set wx := w x
  have hwx_lt1 : wx < 1 := by
    have hle : wx ≤ 1 := by
      have := Finset.single_le_sum (fun p hp ↦ hw0 p hp) hx
      linarith
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso; apply hzx
      have hother : ∀ p ∈ C, p ≠ x → w p = 0 := by
        intro p hp hpx
        have hsum_er : ∑ y ∈ C.erase x, w y = 0 := by
          have := Finset.add_sum_erase C w hx
          linarith
        have hle_p : w p ≤ ∑ y ∈ C.erase x, w y :=
          Finset.single_le_sum (fun y hy ↦ hw0 y (Finset.mem_of_mem_erase hy))
            (Finset.mem_erase.mpr ⟨hpx, hp⟩)
        linarith [hw0 p hp]
      rw [← hz_cm, Finset.centerMass_eq_of_sum_1 _ _ hwsum]
      rw [← Finset.add_sum_erase C (fun p ↦ w p • id p) hx]
      have hz0 : ∑ y ∈ C.erase x, w y • id y = 0 :=
        Finset.sum_eq_zero (fun y hy ↦ by
          rw [hother y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy), zero_smul])
      change w x = 1 at heq
      rw [hz0, add_zero, id, heq, one_smul]
  have hrest_pos : 0 < 1 - wx := by linarith
  have hrest_sum : ∑ y ∈ C.erase x, w y = 1 - wx := by
    have := Finset.add_sum_erase C w hx; linarith
  -- Normalize the `C.erase x` part of `z` into a point `z' ∈ convexHull ℝ (C \ {x})`!
  set z' : Point := (C.erase x).centerMass (fun y ↦ w y / (1 - wx)) id
  have hz'_hull : z' ∈ convexHull ℝ ((C : Set Point) \ {x}) := by
    have hcoe : ((C.erase x : Finset Point) : Set Point) = (C : Set Point) \ {x} := by
      ext y; simp [Set.mem_sdiff]
    rw [← hcoe, Finset.convexHull_eq]
    refine ⟨fun y ↦ w y / (1 - wx), fun y hy ↦ div_nonneg (hw0 y (Finset.mem_of_mem_erase hy))
      hrest_pos.le, ?_, rfl⟩
    rw [← Finset.sum_div, hrest_sum, div_self hrest_pos.ne']
  have hz_split : z = wx • x + (1 - wx) • z' := by
    rw [← hz_cm, Finset.centerMass_eq_of_sum_1 _ _ hwsum,
      ← Finset.add_sum_erase C (fun p ↦ w p • id p) hx]
    have hsum1 : ∑ y ∈ C.erase x, w y / (1 - wx) = 1 := by
      rw [← Finset.sum_div, hrest_sum, div_self hrest_pos.ne']
    have hz'_eq : z' = ∑ y ∈ C.erase x, (w y / (1 - wx)) • y :=
      Finset.centerMass_eq_of_sum_1 _ _ hsum1
    rw [hz'_eq, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    rw [smul_smul, mul_div_cancel₀ _ hrest_pos.ne']; rfl
  have hden_pos : 0 < 1 - α * wx := by
    have h1 : α * wx < α * 1 := mul_lt_mul_of_pos_left hwx_lt1 hα0
    linarith
  set w₁ : ℝ := (α * (1 - wx)) / (1 - α * wx)
  set w₂ : ℝ := β / (1 - α * wx)
  have hw₁ : 0 ≤ w₁ := div_nonneg (mul_nonneg hα0.le hrest_pos.le) hden_pos.le
  have hw₂ : 0 ≤ w₂ := div_nonneg hβ0.le hden_pos.le
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]; field_simp [hden_pos.ne']; linarith
  have hx_comb : x = w₁ • z' + w₂ • m := by
    have h1 : x = (α * wx) • x + (α * (1 - wx)) • z' + β • m := by
      conv_lhs => rw [← hxm, hz_split]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    ext i
    have hi := congrArg (fun pt : Point ↦ pt i) h1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    dsimp only [w₁, w₂]; field_simp [hden_pos.ne']; linarith
  have hx_hull : x ∈ convexHull ℝ ((C : Set Point) \ {x}) := by
    have h := convex_convexHull ℝ ((C : Set Point) \ {x}) hz'_hull hm hw₁ hw₂ hw_sum
    rwa [← hx_comb] at h
  exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv x hx) hx_hull

/-- Triangle exit lemma for `CC`-flips with outside points: if `C` is in convex position,
`q, q' ∉ convexHull ℝ C`, `S₁` is a crossing-free valid multigraph on `C ∪ {q, q'}`, and
`s(p₂, p₃) ∈ S₁` (`p₂, p₃ ∈ C`) maximizes the crossing parameter `tStar` along `s(q, p₁)` among all
segments of `S₁`, then `s(p₁, p₂)` crosses zero segments of `S₁.erase s(p₂, p₃)`. -/
theorem not_segCross_new_cc_of_farthest_outside {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q q' p₁ p₂ p₃ : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point)) (hq'_out : q' ∉ convexHull ℝ (C : Set Point))
    (hp₁ : p₁ ∈ C) (hp₂ : p₂ ∈ C) (hp₃ : p₃ ∈ C)
    {P : Finset Point} (hP : P = insert q (insert q' C))
    {S₁ : Multiset (Sym2 Point)} (hvS₁ : IsValidMultigraph P S₁) (hcfS₁ : CrossingFree S₁)
    (hs_mem : s(p₂, p₃) ∈ S₁)
    {tStar uStar : ℝ} (ht0 : 0 < tStar) (ht1 : tStar < 1) (hu0 : 0 < uStar) (hu1 : uStar < 1)
    (hx_eq : (1 - tStar) • q + tStar • p₁ = (1 - uStar) • p₂ + uStar • p₃)
    (hcr_star : ProperCross q p₁ p₂ p₃)
    (hmax : ∀ r ∈ S₁, ∀ a b : Point, r = s(a, b) →
      ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
        (1 - t) • q + t • p₁ = (1 - u) • a + u • b → t ≤ tStar) :
    ∀ r ∈ S₁.erase s(p₂, p₃), ¬ SegCross s(p₁, p₂) r := by
  intro r hr hcr_r
  have hrS₁ : r ∈ S₁ := Multiset.mem_of_mem_erase hr
  induction r using Sym2.ind with | _ u v =>
  have hcr_uv : ProperCross p₁ p₂ u v := (segCross_mk ..).mp hcr_r
  have hno_star : ¬ SegCross s(u, v) s(p₂, p₃) := crossingFree_iff.mp hcfS₁ _ hrS₁ _ hs_mem
  have hu_ne_p₁ : u ≠ p₁ := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := u) (by simp) (by simp) hcr_r
  have hu_ne_p₂ : u ≠ p₂ := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := u) (by simp) (by simp) hcr_r
  have hv_ne_p₁ : v ≠ p₁ := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := v) (by simp) (by simp) hcr_r
  have hv_ne_p₂ : v ≠ p₂ := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := v) (by simp) (by simp) hcr_r
  set xStar : Point := (1 - tStar) • q + tStar • p₁
  have hxStar_eq : xStar = (1 - uStar) • p₂ + uStar • p₃ := hx_eq
  have hxStar_p₁p₂_ne : orient p₁ p₂ xStar ≠ 0 := by
    intro hz
    have h1 : orient p₁ p₂ xStar = (1 - tStar) * orient p₁ p₂ q := by
      dsimp only [xStar]; rw [orient_affine_comb, orient_self_left]; ring
    have hq0 : orient p₁ p₂ q = 0 := (mul_eq_zero.mp (h1.symm.trans hz)).resolve_left (by linarith)
    have hqp : orient q p₁ p₂ = 0 := by rw [orient_cycle, orient_cycle]; exact hq0
    have := hcr_star.left_lt; rw [hqp, zero_mul] at this; exact lt_irrefl 0 this
  have hnot_mem_tri : ∀ w ∈ P, w ≠ p₁ → w ≠ p₂ →
    w ∉ convexHull ℝ ({p₁, p₂, xStar} : Set Point) := by
    intro w hwP hwp₁ hwp₂ hw_tri
    have hxStar_hull : xStar ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := by
      rw [hxStar_eq]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (by linarith) hu0.le (by ring)
    have htri_sub : convexHull ℝ ({p₁, p₂, xStar} : Set Point) ⊆
        convexHull ℝ ({p₁, p₂, p₃} : Set Point) := by
      apply convexHull_min _ (convex_convexHull ℝ _)
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (by simp)
      · exact subset_convexHull ℝ _ (by simp)
      · exact hxStar_hull
    have hw_hull3 : w ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := htri_sub hw_tri
    have hsub3 : ({p₁, p₂, p₃} : Set Point) ⊆ (C : Set Point) := by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
    have hw_C_hull : w ∈ convexHull ℝ (C : Set Point) := convexHull_mono hsub3 hw_hull3
    rw [hP] at hwP
    rcases Finset.mem_insert.mp hwP with rfl | hwP'
    · exact hq_out hw_C_hull
    · rcases Finset.mem_insert.mp hwP' with rfl | hwC
      · exact hq'_out hw_C_hull
      · by_cases hwp₃ : w = p₃
        · subst hwp₃
          have hp₁₂₃_ne : orient p₁ p₂ w ≠ 0 := by
            intro h0
            have h1 : orient p₁ p₂ xStar = 0 := by
              rw [hxStar_eq, orient_affine_comb, orient_self_right, h0]; ring
            exact hxStar_p₁p₂_ne h1
          have hbound : ∀ z ∈ convexHull ℝ ({p₁, p₂, xStar} : Set Point),
              orient p₁ p₂ z / orient p₁ p₂ w ≤ uStar := by
            let S_half : Set Point := {z : Point | orient p₁ p₂ z / orient p₁ p₂ w ≤ uStar}
            have hconv_half : Convex ℝ S_half := by
              intro a ha b hb c₁ c₂ hc₁ hc₂ hsum
              change orient p₁ p₂ a / orient p₁ p₂ w ≤ uStar at ha
              change orient p₁ p₂ b / orient p₁ p₂ w ≤ uStar at hb
              change orient p₁ p₂ (c₁ • a + c₂ • b) / orient p₁ p₂ w ≤ uStar
              rw [orient_comb₂ _ _ _ _ hsum, add_div, mul_div_assoc, mul_div_assoc]
              have h1 := mul_le_mul_of_nonneg_left ha hc₁
              have h2 := mul_le_mul_of_nonneg_left hb hc₂
              nlinarith
            apply convexHull_min _ hconv_half
            intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            change orient p₁ p₂ z / orient p₁ p₂ w ≤ uStar
            rcases hz with rfl | rfl | rfl
            · rw [orient_self_left, zero_div]; exact hu0.le
            · rw [orient_self_right, zero_div]; exact hu0.le
            · rw [hxStar_eq, orient_affine_comb, orient_self_right, mul_zero, zero_add,
                mul_div_cancel_right₀ _ hp₁₂₃_ne]
          have hle := hbound w hw_tri
          rw [div_self hp₁₂₃_ne] at hle
          linarith
        · have hsub_w : ({p₁, p₂, p₃} : Set Point) ⊆ (C : Set Point) \ {w} := by
            intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            refine ⟨?_, ?_⟩
            · rcases hz with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
            · simp only [Set.mem_singleton_iff]
              rcases hz with rfl | rfl | rfl
              · exact hwp₁.symm
              · exact hwp₂.symm
              · exact Ne.symm hwp₃
          exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv w hwC)
            (convexHull_mono hsub_w hw_hull3)
  have hu_memP : u ∈ P := hvS₁.mem_endpoints hrS₁ (by simp)
  have hv_memP : v ∈ P := hvS₁.mem_endpoints hrS₁ (by simp)
  have hor_p₁_ne : orient u v p₁ ≠ 0 := fun h0 ↦ by
    have := hcr_uv.right_lt; rw [h0, zero_mul] at this; exact lt_irrefl 0 this
  have hor_p₂_ne : orient u v p₂ ≠ 0 := fun h0 ↦ by
    have := hcr_uv.right_lt; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  obtain ⟨β, γ, hβ0, hβ1, hγ0, hγ1, hx0_eq⟩ := hcr_uv.exists_inter_params
  set x₀ : Point := (1 - β) • p₁ + β • p₂
  have hx₀_p₁p₂ : orient p₁ p₂ x₀ = 0 := by
    dsimp only [x₀]; rw [orient_affine_comb, orient_self_left, orient_self_right]; ring
  have hx0_uv : orient u v x₀ = 0 := by
    rw [hx0_eq, orient_affine_comb, orient_self_left, orient_self_right]; ring
  have hx0_tri : x₀ ∈ convexHull ℝ ({p₁, p₂, xStar} : Set Point) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by linarith) hβ0.le (by ring)
  -- Helper: any point `y ∈ convexHull {p₁, p₂, xStar}` on `lineThrough u v` with `orient p₁ p₂ y`
  -- having the same sign as `orient p₁ p₂ xStar` must lie in `openSegment u v` (otherwise one
  -- endpoint of `s(u, v)` falls in `convexHull {p₁, p₂, xStar}`, contradicting `hnot_mem_tri`)!
  have hy_in_open_uv : ∀ y : Point, orient u v y = 0 →
      y ∈ convexHull ℝ ({p₁, p₂, xStar} : Set Point) →
      0 < orient p₁ p₂ y * orient p₁ p₂ xStar →
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ y = (1 - δ) • u + δ • v := by
    intro y hy_uv hy_tri hy_same
    have hstep_ab : ∀ a b : Point, s(a, b) = s(u, v) →
        0 < orient p₁ p₂ b * orient p₁ p₂ y →
        orient p₁ p₂ a * orient p₁ p₂ b < 0 →
        ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ y = (1 - δ) • a + δ • b := by
      intro a b hab_eq hsame_by hmul_ab
      have ha_ne_b : a ≠ b := fun h ↦ by
        subst h; nlinarith [sq_nonneg (orient p₁ p₂ a)]
      have hy_ab : orient a b y = 0 := by
        rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hy_uv
        · rw [orient_swap_left]; linarith
      have hx0_ab : orient a b x₀ = 0 := by
        rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx0_uv
        · rw [orient_swap_left]; linarith
      have hx0_ne_b : x₀ ≠ b := fun h ↦ by
        rw [h] at hx₀_p₁p₂; rw [hx₀_p₁p₂, mul_zero] at hmul_ab; linarith
      have hb_ne0 : orient p₁ p₂ b ≠ 0 := fun h ↦ by rw [h, mul_zero] at hmul_ab; linarith
      set r_par := orient p₁ p₂ y / orient p₁ p₂ b
      have hr_pos : 0 < r_par := by
        dsimp only [r_par]
        rw [div_pos_iff]
        rcases lt_or_gt_of_ne hb_ne0 with hb_neg | hb_pos
        · exact Or.inr ⟨by nlinarith, hb_neg⟩
        · exact Or.inl ⟨by nlinarith, hb_pos⟩
      have hy_comb : y = (1 - r_par) • x₀ + r_par • b := by
        have hor_x0_b : orient x₀ b y = 0 := by
          have h1 := orient_eq_zero_of_mem_line ha_ne_b hx0_ab hy_ab
          -- Actually use `orient_eq_zero_of_mem_line` directly on `x₀, b, y` via `a, b`!
          obtain ⟨t0, ht0'⟩ := exists_affine_param_of_orient_eq_zero ha_ne_b hx0_ab
          obtain ⟨ty, hty'⟩ := exists_affine_param_of_orient_eq_zero ha_ne_b hy_ab
          rw [ht0', hty', orient_eq]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        obtain ⟨s, hs⟩ := exists_affine_param_of_orient_eq_zero hx0_ne_b hor_x0_b
        have hs_val : s = r_par := by
          have hor := congrArg (fun pt ↦ orient p₁ p₂ pt) hs
          rw [orient_affine_comb, hx₀_p₁p₂, mul_zero, zero_add] at hor
          exact eq_div_of_mul_eq hb_ne0 hor.symm
        rwa [← hs_val]
      by_cases hr1 : r_par < 1
      · have hx0_ab_comb : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ x₀ = (1 - δ₀) • a + δ₀ • b := by
          rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨γ, hγ0, hγ1, hx0_eq⟩
          · refine ⟨1 - γ, by linarith, by linarith, ?_⟩
            rw [hx0_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        obtain ⟨δ₀, hδ₀0, hδ₀1, hx0_δ⟩ := hx0_ab_comb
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
        have hb_eq : b = (1 - μ) • x₀ + μ • y := by
          rw [hy_comb]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp only [μ]; field_simp [hr_pos.ne']; ring
        have hb_tri : b ∈ convexHull ℝ ({p₁, p₂, xStar} : Set Point) := by
          rw [hb_eq]
          exact convex_convexHull ℝ _ hx0_tri hy_tri (by linarith) hμ0 (by ring)
        have hbP : b ∈ P := by
          rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hbp₁ : b ≠ p₁ := by
          rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hbp₂ : b ≠ p₂ := by
          rcases Sym2.eq_iff.mp hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        exact hnot_mem_tri b hbP hbp₁ hbp₂ hb_tri
    have hy_ne0 : orient p₁ p₂ y ≠ 0 := fun h ↦ by rw [h, zero_mul] at hy_same; linarith
    have hu_ne0 : orient p₁ p₂ u ≠ 0 := fun h ↦ by
      have := hcr_uv.left_lt; rw [h, zero_mul] at this; exact lt_irrefl 0 this
    rcases lt_or_gt_of_ne (mul_ne_zero hu_ne0 hy_ne0) with hneg | hpos
    · exact hstep_ab u v rfl (by nlinarith [hcr_uv.left_lt, mul_self_pos.mpr hy_ne0]) hcr_uv.left_lt
    · obtain ⟨δ, hδ0, hδ1, hyeq⟩ :=
        hstep_ab v u Sym2.eq_swap hpos (by rw [mul_comm]; exact hcr_uv.left_lt)
      refine ⟨1 - δ, by linarith, by linarith, ?_⟩
      rw [hyeq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  -- Helper: if `y ∈ openSegment u v` equals `(1 - u') • p₂ + u' • p₃`, derive `SegCross s(u, v)
  -- s(p₂, p₃)`!
  have hcontra_star : ∀ δ u' : ℝ, 0 < δ → δ < 1 → 0 < u' → u' < 1 →
      (1 - δ) • u + δ • v = (1 - u') • p₂ + u' • p₃ → False := by
    intro δ u' hδ0 hδ1 hu'0 hu'1 heq
    apply hno_star; rw [segCross_mk]
    exact properCross_of_inter_params hδ0 hδ1 hu'0 hu'1 heq hor_p₂_ne
  -- Case 0: `orient u v xStar = 0` → `xStar ∈ openSegment u v` → contradicts `hno_star`!
  by_cases hor_xStar : orient u v xStar = 0
  · obtain ⟨δ, hδ0, hδ1, hx_uv⟩ := hy_in_open_uv xStar hor_xStar
      (subset_convexHull ℝ _ (by simp)) (mul_self_pos.mpr hxStar_p₁p₂_ne)
    exact hcontra_star δ uStar hδ0 hδ1 hu0 hu1 (hx_uv.symm.trans hxStar_eq)
  -- Otherwise `orient u v xStar ≠ 0`, so it has opposite sign to `orient u v p₂` or `orient u v
  -- p₁`!
  have hcut : ∀ (w₁ : Point), orient u v w₁ * orient u v xStar < 0 →
      w₁ = p₂ ∨ w₁ = p₁ → False := by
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
    have hy_p₁p₂ : orient p₁ p₂ y = α * orient p₁ p₂ xStar := by
      rcases hwhich with rfl | rfl
      · dsimp only [y]; rw [orient_affine_comb, orient_self_right]; ring
      · dsimp only [y]; rw [orient_affine_comb, orient_self_left]; ring
    have hy_tri : y ∈ convexHull ℝ ({p₁, p₂, xStar} : Set Point) := by
      rcases hwhich with rfl | rfl <;>
        exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (by linarith) hα0.le (by ring)
    have hy_same : 0 < orient p₁ p₂ y * orient p₁ p₂ xStar := by
      rw [hy_p₁p₂, mul_assoc]; exact mul_pos hα0 (mul_self_pos.mpr hxStar_p₁p₂_ne)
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
      have hy_qp1 : (1 - tNew) • q + tNew • w₁ = (1 - δ) • u + δ • v := by
        rw [← hy_uv_eq]; dsimp only [y, xStar, tNew]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hle := hmax s(u, v) hrS₁ u v rfl tNew δ htNew0 htNew1 hδ0 hδ1 hy_qp1
      have hgt : tStar < tNew := by
        have : 0 < (1 - α) * (1 - tStar) := mul_pos (by linarith) (by linarith)
        dsimp only [tNew]; nlinarith
      linarith
  rcases lt_or_gt_of_ne (mul_ne_zero hor_p₂_ne hor_xStar) with hneg | hpos
  · exact hcut p₂ hneg (Or.inl rfl)
  · exact hcut p₁ (by nlinarith [hcr_uv.right_lt, mul_self_pos.mpr hor_xStar]) (Or.inr rfl)

/-! ### Hahn-Banach Separation and Uncrossability in the `TTO` Case -/

/-- In the `TTO` case `Disjoint (segment ℝ q q') (convexHull ℝ C)` with `q ≠ q'`, there exist
a nonzero normal `v` and threshold `c` strictly separating `{q, q'}` from `C` with distinct values
on `q` and `q'`. -/
theorem exists_sep_TTO {C : Finset Point} {q q' : Point} (hqq' : q ≠ q')
    (hdisj : Disjoint (segment ℝ q q') (convexHull ℝ (C : Set Point))) :
    ∃ v : Point, v ≠ 0 ∧ ∃ c : ℝ,
      c < inner ℝ v q ∧ c < inner ℝ v q' ∧ inner ℝ v q ≠ inner ℝ v q' ∧
      ∀ p ∈ C, inner ℝ v p < c := by
  have hseg_eq : segment ℝ q q' = convexHull ℝ ({q, q'} : Set Point) :=
    (convexHull_pair q q').symm
  have hcomp_seg : IsCompact (segment ℝ q q') := by
    rw [hseg_eq]
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite ({q, q'} : Set Point))
  have hconv_seg : Convex ℝ (segment ℝ q q') := convex_segment q q'
  have hcomp_C : IsCompact (convexHull ℝ (C : Set Point)) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) C.finite_toSet
  have hclosed_C : IsClosed (convexHull ℝ (C : Set Point)) := hcomp_C.isClosed
  have hconv_C : Convex ℝ (convexHull ℝ (C : Set Point)) := convex_convexHull ℝ _
  obtain ⟨f, u, v_sep, hfu_seg, huv_sep, hfu_C⟩ :=
    geometric_hahn_banach_compact_closed hconv_seg hcomp_seg hconv_C hclosed_C hdisj
  -- `f x < u < v_sep < f y` for `x ∈ segment ℝ q q'` and `y ∈ convexHull ℝ C`, so negate!
  let v₀ : Point := -((InnerProductSpace.toDual ℝ Point).symm f)
  set c : ℝ := -u
  have hv₀_eq : ∀ x : Point, inner ℝ v₀ x = -f x := fun x ↦ by
    simp [v₀, inner_neg_left, InnerProductSpace.toDual_symm_apply]
  have hq_gt : c < inner ℝ v₀ q := by
    rw [hv₀_eq]; linarith [hfu_seg q (left_mem_segment ℝ q q')]
  have hq'_gt : c < inner ℝ v₀ q' := by
    rw [hv₀_eq]; linarith [hfu_seg q' (right_mem_segment ℝ q q')]
  have hC_lt : ∀ p ∈ C, inner ℝ v₀ p < c := fun p hp ↦ by
    rw [hv₀_eq]; linarith [hfu_C p (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp)), huv_sep]
  by_cases hne : inner ℝ v₀ q ≠ inner ℝ v₀ q'
  · have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
      rw [h, inner_zero_left, inner_zero_left] at hne; exact hne rfl
    exact ⟨v₀, hv₀_ne, c, hq_gt, hq'_gt, hne, hC_lt⟩
  · push Not at hne
    set w : Point := q' - q
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hqq'.symm
    have hw_sq : 0 < inner ℝ w w := real_inner_self_pos.mpr hw_ne
    let M : ℝ := 1 + |inner ℝ w q| + |inner ℝ w q'| + C.sum (fun p ↦ |inner ℝ w p|)
    have hM_pos : 0 < M := by
      have h1 : 0 ≤ |inner ℝ w q| := abs_nonneg _
      have h2 : 0 ≤ |inner ℝ w q'| := abs_nonneg _
      have h3 : 0 ≤ C.sum (fun p ↦ |inner ℝ w p|) := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
      dsimp only [M]; linarith
    have hmargin : ∃ δ : ℝ, 0 < δ ∧ δ < inner ℝ v₀ q - c ∧ δ < inner ℝ v₀ q' - c ∧
        ∀ p ∈ C, δ < c - inner ℝ v₀ p := by
      rcases C.eq_empty_or_nonempty with rfl | hneC
      · refine ⟨min (inner ℝ v₀ q - c) (inner ℝ v₀ q' - c) / 2, ?_, ?_, ?_, ?_⟩
        · have : 0 < min (inner ℝ v₀ q - c) (inner ℝ v₀ q' - c) :=
            lt_min (by linarith) (by linarith)
          linarith
        · exact (half_lt_self (lt_min (by linarith) (by linarith))).trans_le (min_le_left _ _)
        · exact (half_lt_self (lt_min (by linarith) (by linarith))).trans_le (min_le_right _ _)
        · intro p hp; exact absurd hp (Finset.notMem_empty _)
      · obtain ⟨p₀, hp₀, hp₀_min⟩ := C.exists_min_image (fun p ↦ c - inner ℝ v₀ p) hneC
        set m := min (min (inner ℝ v₀ q - c) (inner ℝ v₀ q' - c)) (c - inner ℝ v₀ p₀)
        have hm_pos : 0 < m :=
          lt_min (lt_min (by linarith) (by linarith)) (by linarith [hC_lt p₀ hp₀])
        refine ⟨m / 2, by linarith, ?_, ?_, fun p hp ↦ ?_⟩
        · exact (half_lt_self hm_pos).trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · exact (half_lt_self hm_pos).trans_le ((min_le_left _ _).trans (min_le_right _ _))
        · exact (half_lt_self hm_pos).trans_le ((min_le_right _ _).trans (hp₀_min p hp))
    obtain ⟨δ, hδ0, hδq, hδq', hδC⟩ := hmargin
    set ε : ℝ := δ / M
    have hε0 : 0 < ε := div_pos hδ0 hM_pos
    set v : Point := v₀ + ε • w
    have hinner_v : ∀ x : Point, inner ℝ v x = inner ℝ v₀ x + ε * inner ℝ w x := fun x ↦ by
      dsimp only [v]; rw [inner_add_left, real_inner_smul_left]
    have hv_diff : inner ℝ v q' - inner ℝ v q = ε * inner ℝ w w := by
      rw [hinner_v q', hinner_v q, ← hne]
      have h1 : inner ℝ w q' - inner ℝ w q = inner ℝ w w := by rw [← inner_sub_right]
      linear_combination ε * h1
    have hv_q_ne : inner ℝ v q ≠ inner ℝ v q' := fun h ↦ by
      have h0 : ε * inner ℝ w w = 0 := by linarith
      exact (mul_pos hε0 hw_sq).ne' h0
    have hv_ne : v ≠ 0 := fun h ↦ by
      rw [h, inner_zero_left, inner_zero_left] at hv_q_ne; exact hv_q_ne rfl
    have habs_le : ∀ x : Point, |inner ℝ w x| ≤ M → |ε * inner ℝ w x| ≤ δ := fun x hx ↦ by
      rw [abs_mul, abs_of_pos hε0]
      calc ε * |inner ℝ w x| ≤ ε * M := mul_le_mul_of_nonneg_left hx hε0.le
        _ = δ := div_mul_cancel₀ δ hM_pos.ne'
    have hq_ok : c < inner ℝ v q := by
      rw [hinner_v]
      have hM_q : |inner ℝ w q| ≤ M := by
        have h2 : 0 ≤ |inner ℝ w q'| := abs_nonneg _
        have h3 : 0 ≤ C.sum (fun p ↦ |inner ℝ w p|) := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
        dsimp only [M]; linarith
      have := (abs_le.mp (habs_le q hM_q)).1
      linarith
    have hq'_ok : c < inner ℝ v q' := by
      rw [hinner_v]
      have hM_q' : |inner ℝ w q'| ≤ M := by
        have h1 : 0 ≤ |inner ℝ w q| := abs_nonneg _
        have h3 : 0 ≤ C.sum (fun p ↦ |inner ℝ w p|) := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
        dsimp only [M]; linarith
      have := (abs_le.mp (habs_le q' hM_q')).1
      linarith
    have hC_ok : ∀ p ∈ C, inner ℝ v p < c := by
      intro p hp
      rw [hinner_v]
      have hM_p : |inner ℝ w p| ≤ M := by
        have h1 : 0 ≤ |inner ℝ w q| := abs_nonneg _
        have h2 : 0 ≤ |inner ℝ w q'| := abs_nonneg _
        have h3 : |inner ℝ w p| ≤ C.sum (fun x ↦ |inner ℝ w x|) :=
          Finset.single_le_sum (f := fun x ↦ |inner ℝ w x|) (fun _ _ ↦ abs_nonneg _) hp
        dsimp only [M]; linarith
      have := (abs_le.mp (habs_le p hM_p)).2
      linarith [hδC p hp]
    exact ⟨v, hv_ne, c, hq_ok, hq'_ok, hv_q_ne, hC_ok⟩

/-- In the `TTO` case `Disjoint (openSegment ℝ q q') (convexHull ℝ C)`, the segment `s(q, q')` is
uncrossable in `C ∪ {q, q'}`. -/
theorem isUncrossable_TT_of_TTO {C : Finset Point} {q q' : Point}
    {P : Finset Point} (hP : P = insert q (insert q' C))
    (hdisj : Disjoint (openSegment ℝ q q') (convexHull ℝ (C : Set Point))) :
    IsUncrossable P s(q, q') := by
  rw [isUncrossable_iff]
  intro a ha b hb hcr
  have ha_ne_q : a ≠ q := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := a) (by simp) (by simp) hcr
  have ha_ne_q' : a ≠ q' := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := a) (by simp) (by simp) hcr
  have hb_ne_q : b ≠ q := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := b) (by simp) (by simp) hcr
  have hb_ne_q' : b ≠ q' := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := b) (by simp) (by simp) hcr
  have haC : a ∈ C := by
    rw [hP] at ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact absurd rfl ha_ne_q
    · rcases Finset.mem_insert.mp ha' with rfl | haC
      · exact absurd rfl ha_ne_q'
      · exact haC
  have hbC : b ∈ C := by
    rw [hP] at hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hb_ne_q
    · rcases Finset.mem_insert.mp hb' with rfl | hbC
      · exact absurd rfl hb_ne_q'
      · exact hbC
  obtain ⟨t, u, ht0, ht1, hu0, hu1, hx_eq⟩ := ((segCross_mk ..).mp hcr).exists_inter_params
  set x : Point := (1 - t) • q + t • q'
  have hx_open : x ∈ openSegment ℝ q q' := ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
  have hx_hull : x ∈ convexHull ℝ (C : Set Point) := by
    rw [hx_eq]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr haC))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hbC)) (by linarith) hu0.le (by ring)
  exact Set.disjoint_left.mp hdisj hx_open hx_hull

/-! ### `TTI` Case: Uncrossable `CTO'`-Segments and `T`-Splitters -/

/-- In the `TTI` case `(openSegment ℝ q q' ∩ convexHull ℝ C).Nonempty`, every `CTO'`-segment
`s(q, x)` (`x ∈ C`, `Disjoint (openSegment ℝ q x) (convexHull ℝ C)`) is uncrossable in
`C ∪ {q, q'}`. -/
theorem isUncrossable_CTO_of_TTI {C : Finset Point} {q q' x : Point}
    {P : Finset Point} (hP : P = insert q (insert q' C))
    (hTTI : (openSegment ℝ q q' ∩ convexHull ℝ (C : Set Point)).Nonempty)
    (hdisj : Disjoint (openSegment ℝ q x) (convexHull ℝ (C : Set Point))) :
    IsUncrossable P s(q, x) := by
  obtain ⟨c, hc_open, hc_hull⟩ := hTTI
  obtain ⟨γ₁, γ₂, hγ₁0, hγ₂0, hγsum, hc_eq⟩ := hc_open
  rw [isUncrossable_iff]
  intro a ha b hb hcr
  have ha_ne_q : a ≠ q := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := a) (by simp) (by simp) hcr
  have hb_ne_q : b ≠ q := fun h ↦ by
    subst h; exact not_segCross_of_shared_endpoint (p := b) (by simp) (by simp) hcr
  have ha_mem : a = q' ∨ a ∈ C := by
    rw [hP] at ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact absurd rfl ha_ne_q
    · exact Finset.mem_insert.mp ha'
  have hb_mem : b = q' ∨ b ∈ C := by
    rw [hP] at hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hb_ne_q
    · exact Finset.mem_insert.mp hb'
  obtain ⟨t, u, ht0, ht1, hu0, hu1, hz_eq⟩ := ((segCross_mk ..).mp hcr).exists_inter_params
  set z : Point := (1 - t) • q + t • x
  have hcontra_q' : ∀ y ∈ C, ∀ s : ℝ, 0 < s → s < 1 → z = (1 - s) • q' + s • y → False := by
    intro y hyC s hs0 hs1 hz_q'y
    set D : ℝ := (1 - s) + γ₂ * s
    have hD_pos : 0 < D := add_pos (by linarith) (mul_pos hγ₂0 hs0)
    have hD_eq : (γ₂ * (1 - t) + (1 - s) * γ₁) + γ₂ * t = D := by
      dsimp only [D]; linear_combination (1 - s) * hγsum
    set wq : ℝ := (γ₂ * (1 - t) + (1 - s) * γ₁) / D
    set wx : ℝ := (γ₂ * t) / D
    set wc : ℝ := (1 - s) / D
    set wy : ℝ := (γ₂ * s) / D
    have hwq0 : 0 < wq :=
      div_pos (add_pos (mul_pos hγ₂0 (by linarith)) (mul_pos (by linarith) hγ₁0)) hD_pos
    have hwx0 : 0 < wx := div_pos (mul_pos hγ₂0 ht0) hD_pos
    have hwc0 : 0 ≤ wc := div_nonneg (by linarith) hD_pos.le
    have hwy0 : 0 ≤ wy := div_nonneg (mul_nonneg hγ₂0.le hs0.le) hD_pos.le
    have hsum1 : wq + wx = 1 := by dsimp only [wq, wx]; field_simp [hD_pos.ne']; linarith
    have hsum2 : wc + wy = 1 := by
      dsimp only [wc, wy]; field_simp [hD_pos.ne']; dsimp only [D]; ring
    have hm_eq : wq • q + wx • x = wc • c + wy • y := by
      have hlin : (γ₂ * (1 - t) + (1 - s) * γ₁) • q + (γ₂ * t) • x =
          (1 - s) • (γ₁ • q + γ₂ • q') + (γ₂ * s) • y := by
        have h1 : γ₂ • z = γ₂ • ((1 - s) • q' + s • y) := congrArg (γ₂ • ·) hz_q'y
        ext i
        have hi := congrArg (fun pt : Point ↦ pt i) h1
        simp only [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      rw [hc_eq] at hlin
      ext i
      have hi := congrArg (fun pt : Point ↦ pt i) hlin
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      dsimp only [wq, wx, wc, wy]; field_simp [hD_pos.ne']; linarith
    have hm_open : wq • q + wx • x ∈ openSegment ℝ q x := ⟨wq, wx, hwq0, hwx0, hsum1, rfl⟩
    have hm_hull : wq • q + wx • x ∈ convexHull ℝ (C : Set Point) := by
      rw [hm_eq]
      exact convex_convexHull ℝ _ hc_hull (subset_convexHull ℝ _ (Finset.mem_coe.mpr hyC))
        hwc0 hwy0 hsum2
    exact Set.disjoint_left.mp hdisj hm_open hm_hull
  rcases ha_mem with rfl | haC <;> rcases hb_mem with rfl | hbC
  · have := ((segCross_mk ..).mp hcr).right_lt
    rw [orient_self_fst, zero_mul] at this; exact lt_irrefl 0 this
  · exact hcontra_q' b hbC u hu0 hu1 hz_eq
  · refine hcontra_q' a haC (1 - u) (by linarith) (by linarith) ?_
    rw [hz_eq]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · have hz_open : z ∈ openSegment ℝ q x := ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    have hz_hull : z ∈ convexHull ℝ (C : Set Point) := by
      rw [hz_eq]
      exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr haC))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hbC)) (by linarith) hu0.le (by ring)
    exact Set.disjoint_left.mp hdisj hz_open hz_hull

/-- If `q ∉ convexHull ℝ C`, `C` is in convex position, `x ∈ C`, `s(q, x)` is a `CTI'`-segment
(`(openSegment ℝ q x ∩ convexHull ℝ C).Nonempty`), and a `CC`-segment `s(u, v)` (`u, v ∈ C`)
does not cross `s(q, x)`, then `lineThrough q x` does not cross `s(u, v)`. -/
theorem not_lineCross_CC_of_CTI {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q x u v : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point)) (hxC : x ∈ C)
    (hCTI : (openSegment ℝ q x ∩ convexHull ℝ (C : Set Point)).Nonempty)
    (huC : u ∈ C) (hvC : v ∈ C) (hno : ¬ SegCross s(q, x) s(u, v)) :
    ¬ LineCrossSeg (lineThrough q x) s(u, v) := by
  intro hlc
  have hqx_ne : q ≠ x := fun h ↦ by
    subst h; exact hq_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hxC))
  rw [lineCrossSeg_lineThrough_iff hqx_ne] at hlc
  set γ := (-orient q x u) / (orient q x v - orient q x u)
  have hden_ne : orient q x v - orient q x u ≠ 0 := fun h0 ↦ by
    have heq : orient q x v = orient q x u := sub_eq_zero.mp h0
    rw [heq] at hlc; nlinarith [sq_nonneg (orient q x u)]
  have hγ0 : 0 < γ := by
    dsimp only [γ]
    rcases lt_or_gt_of_ne (show orient q x u ≠ 0 from fun h ↦ by
        rw [h, zero_mul] at hlc; exact lt_irrefl 0 hlc) with h1 | h1
    · exact div_pos (by linarith) (by nlinarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by nlinarith)
  have hγ1 : γ < 1 := by
    dsimp only [γ]
    rcases lt_or_gt_of_ne (show orient q x u ≠ 0 from fun h ↦ by
        rw [h, zero_mul] at hlc; exact lt_irrefl 0 hlc) with h1 | h1
    · exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
    · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
  set m : Point := (1 - γ) • u + γ • v
  have hm_qx : orient q x m = 0 := by
    dsimp only [m]; rw [orient_affine_comb]; dsimp only [γ]; field_simp [hden_ne]; ring
  obtain ⟨t, ht_eq⟩ := exists_affine_param_of_orient_eq_zero hqx_ne hm_qx
  obtain ⟨z, ⟨α₁, α₂, hα₁0, hα₂0, hαsum, hz_eq⟩, hz_hull⟩ := hCTI
  have hu_ne_x : u ≠ x := fun h ↦ by
    subst h; rw [orient_self_right, zero_mul] at hlc; exact lt_irrefl 0 hlc
  have hv_ne_x : v ≠ x := fun h ↦ by
    subst h; rw [orient_self_right, mul_zero] at hlc; exact lt_irrefl 0 hlc
  have hm_hull_sub : m ∈ convexHull ℝ ((C : Set Point) \ {x}) :=
    convex_convexHull ℝ _
      (subset_convexHull ℝ ((C : Set Point) \ {x}) ⟨Finset.mem_coe.mpr huC, hu_ne_x⟩)
      (subset_convexHull ℝ ((C : Set Point) \ {x}) ⟨Finset.mem_coe.mpr hvC, hv_ne_x⟩)
      (by linarith) hγ0.le (by ring)
  have hm_hull : m ∈ convexHull ℝ (C : Set Point) :=
    convexHull_mono Set.sdiff_subset hm_hull_sub
  by_cases ht0 : t ≤ 0
  · have hden : 0 < α₂ - t := by linarith
    set w₁ := α₂ / (α₂ - t)
    set w₂ := (-t) / (α₂ - t)
    have hq_comb : q = w₁ • m + w₂ • z := by
      rw [ht_eq, ← hz_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [w₁, w₂]; field_simp [hden.ne']
      linear_combination (t * q i) * hαsum
    exact hq_out (by
      rw [hq_comb]
      exact convex_convexHull ℝ _ hm_hull hz_hull (div_nonneg hα₂0.le hden.le)
        (div_nonneg (by linarith) hden.le) (by dsimp only [w₁, w₂]; field_simp [hden.ne']; ring))
  · push Not at ht0
    by_cases ht1 : t < 1
    · apply hno; rw [segCross_mk]
      exact properCross_of_inter_params ht0 ht1 hγ0 hγ1 ht_eq.symm
        (fun h ↦ by rw [h, zero_mul] at hlc; exact lt_irrefl 0 hlc)
    · push Not at ht1
      by_cases hteq1 : t = 1
      · rw [hteq1, sub_self, zero_smul, one_smul, zero_add] at ht_eq
        rw [ht_eq] at hm_hull_sub
        exact (EuclideanGeometry.isInConvexPosition_iff.mp hconv x hxC) hm_hull_sub
      · have ht_gt1 : 1 < t := lt_of_le_of_ne ht1 (Ne.symm hteq1)
        have hzx : z ≠ x := by
          intro h; rw [← hz_eq] at h
          have h2 : α₁ • (q - x) = 0 := by
            ext i; have hi := congrArg (fun pt : Point ↦ pt i) h
            simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
              smul_eq_mul] at hi ⊢
            linear_combination hi - x i * hαsum
          rcases smul_eq_zero.mp h2 with h0 | h0
          · linarith
          · exact hqx_ne (sub_eq_zero.mp h0)
        have hden : 0 < t - α₂ := by linarith
        set w₁ := (t - 1) / (t - α₂)
        set w₂ := (1 - α₂) / (t - α₂)
        have hx_seg : x ∈ openSegment ℝ z m := by
          refine ⟨w₁, w₂, div_pos (by linarith) hden, div_pos (by linarith) hden, ?_, ?_⟩
          · dsimp only [w₁, w₂]; field_simp [hden.ne']; ring
          · rw [← hz_eq, ht_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            dsimp only [w₁, w₂]; field_simp [hden.ne']
            linear_combination ((t - 1) * q i) * hαsum
        exact notMem_openSegment_convexHull_of_isInConvexPosition hconv hxC hz_hull hzx
          hm_hull_sub hx_seg

/-- Algebraic contradiction in `TTI'`: if `(openSegment ℝ q q' ∩ convexHull ℝ C).Nonempty`,
`q ∉ convexHull ℝ C`, `x, y ∈ C`, and `m ∈ openSegment q' y` lies on `lineThrough q x` at
parameter `t ≤ 0` (`m = (1 - t) q + t x`), we derive `q ∈ convexHull ℝ C`, contradiction! -/
theorem not_neg_param_of_TTI {C : Finset Point} {q q' x y : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point)) (hxC : x ∈ C) (hyC : y ∈ C)
    (hTTI : (openSegment ℝ q q' ∩ convexHull ℝ (C : Set Point)).Nonempty)
    {t β : ℝ} (ht : t ≤ 0) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hm_eq : (1 - t) • q + t • x = (1 - β) • q' + β • y) : False := by
  obtain ⟨c, ⟨γ₁, γ₂, hγ₁0, hγ₂0, hγsum, hc_eq⟩, hc_hull⟩ := hTTI
  set D : ℝ := γ₂ * (1 - t) + (1 - β) * γ₁
  have hD_pos : 0 < D := add_pos (mul_pos hγ₂0 (by linarith)) (mul_pos (by linarith) hγ₁0)
  have hsum : (1 - β) + γ₂ * β + (-γ₂ * t) = D := by
    dsimp only [D]; linear_combination -(1 - β) * hγsum
  set wc : ℝ := (1 - β) / D
  set wy : ℝ := (γ₂ * β) / D
  set wx : ℝ := (-γ₂ * t) / D
  have hwc0 : 0 ≤ wc := div_nonneg (by linarith) hD_pos.le
  have hwy0 : 0 ≤ wy := div_nonneg (mul_nonneg hγ₂0.le hβ0.le) hD_pos.le
  have hwx0 : 0 ≤ wx := div_nonneg (by nlinarith) hD_pos.le
  have hwyx_pos : 0 < wy + wx :=
    add_pos_of_pos_of_nonneg (div_pos (mul_pos hγ₂0 hβ0) hD_pos) hwx0
  have hq_comb : q = wc • c + (wy + wx) •
      ((wy / (wy + wx)) • y + (wx / (wy + wx)) • x) := by
    have hlin : D • q = (1 - β) • c + (γ₂ * β) • y + (-γ₂ * t) • x := by
      rw [← hc_eq]
      have h1 := congrArg (γ₂ • ·) hm_eq
      ext i; have hi := congrArg (fun pt : Point ↦ pt i) h1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      dsimp only [D]; linarith
    ext i; have hi := congrArg (fun pt : Point ↦ pt i) hlin
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    have hne1 : wy + wx ≠ 0 := hwyx_pos.ne'
    have hne2 : D ≠ 0 := hD_pos.ne'
    have hrhs : (wy + wx) * (wy / (wy + wx) * y i + wx / (wy + wx) * x i) =
        wy * y i + wx * x i := by field_simp [hne1]
    rw [hrhs]
    dsimp only [wc, wy, wx]; field_simp [hne2]; linarith
  have hyx_hull : (wy / (wy + wx)) • y + (wx / (wy + wx)) • x ∈ convexHull ℝ (C : Set Point) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hyC))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hxC))
      (div_nonneg hwy0 hwyx_pos.le) (div_nonneg hwx0 hwyx_pos.le)
      (by field_simp [hwyx_pos.ne'])
  have hq_hull : q ∈ convexHull ℝ (C : Set Point) := by
    rw [hq_comb]
    exact convex_convexHull ℝ _ hc_hull hyx_hull hwc0 hwyx_pos.le
      (by dsimp only [wc, wy, wx]; field_simp [hD_pos.ne']; linarith)
  exact hq_out hq_hull

/-- **Canonical `T`-Splitter in `TTI'`**: Given a crossing-free valid multigraph `S₁` on
`C ∪ {q, q'}` with no `CTO'`-segments and no `s(q, q')`, if `s_max = s(q_a, x_max) ∈ S₁`
(`q_a ∈ {q, q'}`, `x_max ∈ C`) maximizes `sgn * orient q q' x > 0` among all `CT`-segments of `S₁`
on the `sgn`-side of `lineThrough q q'`, then `lineThrough q_a x_max` crosses zero segments of
`S₁` (`linePotential (lineThrough q_a x_max) S₁ = 0`). -/
theorem linePotential_zero_of_max_TTI {C : Finset Point}
    (hconv : EuclideanGeometry.IsInConvexPosition C) {q q' q_a x_max : Point}
    (hq_out : q ∉ convexHull ℝ (C : Set Point)) (hq'_out : q' ∉ convexHull ℝ (C : Set Point))
    (hTTI : (openSegment ℝ q q' ∩ convexHull ℝ (C : Set Point)).Nonempty)
    {P : Finset Point} (hP : P = insert q (insert q' C))
    {S₁ : Multiset (Sym2 Point)} (hvS₁ : IsValidMultigraph P S₁) (hcfS₁ : CrossingFree S₁)
    (hno_TT : s(q, q') ∉ S₁)
    (hno_CTO : ∀ s ∈ S₁, ∀ qa ∈ ({q, q'} : Finset Point), ∀ x ∈ C, s = s(qa, x) →
      (openSegment ℝ qa x ∩ convexHull ℝ (C : Set Point)).Nonempty)
    (hqa_mem : q_a = q ∨ q_a = q') (hx_maxC : x_max ∈ C)
    (hs_max_mem : s(q_a, x_max) ∈ S₁)
    (sgn : ℝ)
    (hx_max_pos : 0 < sgn * orient q q' x_max)
    (hmax : ∀ s ∈ S₁, ∀ qa ∈ ({q, q'} : Finset Point), ∀ y ∈ C, s = s(qa, y) →
      0 < sgn * orient q q' y → sgn * orient q q' y ≤ sgn * orient q q' x_max) :
    linePotential (lineThrough q_a x_max) S₁ = 0 := by
  classical
  -- Note `q ≠ q'` follows from `hx_max_pos`!
  have hqq' : q ≠ q' := fun h ↦ by
    subst h; rw [orient_self_fst, mul_zero] at hx_max_pos; exact lt_irrefl 0 hx_max_pos
  rw [linePotential_eq_zero_iff]
  intro r hrS₁ hlc
  have hqa_out : q_a ∉ convexHull ℝ (C : Set Point) := by
    rcases hqa_mem with rfl | rfl <;> assumption
  have hqa_ne_x : q_a ≠ x_max := fun h ↦ by
    subst h; exact hqa_out (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx_maxC))
  have hCTI_max : (openSegment ℝ q_a x_max ∩ convexHull ℝ (C : Set Point)).Nonempty :=
    hno_CTO s(q_a,
      x_max) hs_max_mem q_a (by rcases hqa_mem with rfl | rfl <;> simp) x_max hx_maxC rfl
  induction r using Sym2.ind with | _ a b =>
  have hno_cr : ¬ SegCross s(q_a, x_max) s(a, b) := crossingFree_iff.mp hcfS₁ _ hs_max_mem _ hrS₁
  have ha_ne_qa : a ≠ q_a := fun h ↦ by
    subst h; rw [lineCrossSeg_lineThrough_iff hqa_ne_x, orient_self_left, zero_mul] at hlc
    exact lt_irrefl 0 hlc
  have hb_ne_qa : b ≠ q_a := fun h ↦ by
    subst h; rw [lineCrossSeg_lineThrough_iff hqa_ne_x, orient_self_left, mul_zero] at hlc
    exact lt_irrefl 0 hlc
  set q_b : Point := if q_a = q then q' else q
  set sgn' : ℝ := if q_a = q then sgn else -sgn
  have hqa_qb_TTI : (openSegment ℝ q_a q_b ∩ convexHull ℝ (C : Set Point)).Nonempty := by
    rcases hqa_mem with h1 | h2
    · dsimp only [q_b]; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn), h1]; exact hTTI
    · dsimp only [q_b]
      have hne : q_a ≠ q := h2 ▸ hqq'.symm
      rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hne), h2, openSegment_symm]; exact hTTI
  have hor_ab_eq : ∀ z : Point, sgn' * orient q_a q_b z = sgn * orient q q' z := by
    intro z
    rcases hqa_mem with h1 | h2
    · dsimp only [q_b, sgn']
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
        h1]
    · dsimp only [q_b, sgn']
      have hne : q_a ≠ q := h2 ▸ hqq'.symm
      rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hne),
        ite_eq_right_iff.mpr (fun he ↦ absurd he hne), h2, orient_swap_left]
      ring
  have hmem_split : ∀ p ∈ P, p ≠ q_a → p = q_b ∨ p ∈ C := by
    intro p hp hne
    rw [hP] at hp
    rcases hqa_mem with h1 | h2
    · dsimp only [q_b]; rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact absurd h1.symm hne
      · exact Finset.mem_insert.mp hp'
    · dsimp only [q_b]
      have hne' : q_a ≠ q := h2 ▸ hqq'.symm
      rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hne')]
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp hp' with rfl | hpC
        · exact absurd h2.symm hne
        · exact Or.inr hpC
  have ha_sp := hmem_split a (hvS₁.mem_endpoints hrS₁ (by simp)) ha_ne_qa
  have hb_sp := hmem_split b (hvS₁.mem_endpoints hrS₁ (by simp)) hb_ne_qa
  have hcontra_qb : ∀ y ∈ C, s(q_b, y) ∈ S₁ → LineCrossSeg (lineThrough q_a x_max) s(q_b, y) →
      ¬ SegCross s(q_a, x_max) s(q_b, y) → False := by
    intro y hyC hqby_S₁ hlc' hno'
    rw [lineCrossSeg_lineThrough_iff hqa_ne_x] at hlc'
    set β := (-orient q_a x_max q_b) / (orient q_a x_max y - orient q_a x_max q_b)
    have hden_ne : orient q_a x_max y - orient q_a x_max q_b ≠ 0 := fun h0 ↦ by
      have heq : orient q_a x_max y = orient q_a x_max q_b := sub_eq_zero.mp h0
      rw [heq] at hlc'; nlinarith [sq_nonneg (orient q_a x_max q_b)]
    have hβ0 : 0 < β := by
      dsimp only [β]
      rcases lt_or_gt_of_ne (show orient q_a x_max q_b ≠ 0 from fun h ↦ by
          rw [h, zero_mul] at hlc'; exact lt_irrefl 0 hlc') with h1 | h1
      · exact div_pos (by linarith) (by nlinarith)
      · exact div_pos_of_neg_of_neg (by linarith) (by nlinarith)
    have hβ1 : β < 1 := by
      dsimp only [β]
      rcases lt_or_gt_of_ne (show orient q_a x_max q_b ≠ 0 from fun h ↦ by
          rw [h, zero_mul] at hlc'; exact lt_irrefl 0 hlc') with h1 | h1
      · exact (div_lt_one (by nlinarith)).mpr (by nlinarith)
      · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
    set m : Point := (1 - β) • q_b + β • y
    have hm_or : orient q_a x_max m = 0 := by
      dsimp only [m]; rw [orient_affine_comb]; dsimp only [β]; field_simp [hden_ne]; ring
    obtain ⟨t, ht_eq⟩ := exists_affine_param_of_orient_eq_zero hqa_ne_x hm_or
    by_cases ht0 : t ≤ 0
    · exact not_neg_param_of_TTI hqa_out hx_maxC hyC hqa_qb_TTI ht0 hβ0 hβ1 ht_eq.symm
    · push Not at ht0
      by_cases ht1 : t < 1
      · apply hno'; rw [segCross_mk]
        exact properCross_of_inter_params ht0 ht1 hβ0 hβ1 ht_eq.symm
          (fun h ↦ by rw [h, zero_mul] at hlc'; exact lt_irrefl 0 hlc')
      · push Not at ht1
        have hm_or1 : sgn' * orient q_a q_b m = t * (sgn' * orient q_a q_b x_max) := by
          rw [ht_eq, orient_affine_comb, orient_self_left]; ring
        have hm_or2 : sgn' * orient q_a q_b m = β * (sgn' * orient q_a q_b y) := by
          dsimp only [m]; rw [orient_affine_comb, orient_self_right]; ring
        rw [hor_ab_eq x_max] at hm_or1
        rw [hor_ab_eq y] at hm_or2
        have hy_gt : sgn * orient q q' x_max < sgn * orient q q' y := by
          have h1 : sgn * orient q q' x_max ≤ t * (sgn * orient q q' x_max) :=
            le_mul_of_one_le_left hx_max_pos.le ht1
          have h2 : β * (sgn * orient q q' y) = t * (sgn * orient q q' x_max) :=
            hm_or2.symm.trans hm_or1
          have hy_pos : 0 < sgn * orient q q' y := by
            have : 0 < β * (sgn * orient q q' y) := by linarith
            exact pos_of_mul_pos_right this hβ0.le
          have h3 : β * (sgn * orient q q' y) < sgn * orient q q' y :=
            mul_lt_of_lt_one_left hy_pos hβ1
          linarith
        have hqb_in : q_b ∈ ({q, q'} : Finset Point) := by
          dsimp only [q_b]; split_ifs <;> simp
        have hle := hmax s(q_b, y) hqby_S₁ q_b hqb_in y hyC rfl (by linarith)
        linarith
  rcases ha_sp with rfl | haC <;> rcases hb_sp with rfl | hbC
  · rw [lineCrossSeg_lineThrough_iff hqa_ne_x] at hlc
    nlinarith [sq_nonneg (orient q_a x_max q_b)]
  · exact hcontra_qb b hbC hrS₁ hlc hno_cr
  · rw [Sym2.eq_swap (a := a) (b := q_b)] at hrS₁ hlc hno_cr
    exact hcontra_qb a haC hrS₁ hlc hno_cr
  · exact not_lineCross_CC_of_CTI hconv hqa_out hx_maxC hCTI_max haC hbC hno_cr hlc

end Papers.arxiv_2307_00853
